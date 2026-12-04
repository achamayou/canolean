#!/usr/bin/env bash
set -euo pipefail

: "${AENEAS_HOME:?Set AENEAS_HOME to the existing pinned Aeneas checkout}"
root="$(cd "$(dirname "$0")/.." && pwd)"
expected_aeneas=b434e6e83413c88a359dd15a2068885ccc4744c2
expected_charon=d8d7ce8db0d39b017f79d139ecf838134e22c14e
test "$(git -C "$AENEAS_HOME" rev-parse HEAD)" = "$expected_aeneas"
test "$(git -C "$AENEAS_HOME/charon" rev-parse HEAD)" = "$expected_charon"

export PATH="$HOME/.cargo/bin:$PATH"
export RUSTUP_TOOLCHAIN=nightly-2026-11-25
export CARGO_NET_OFFLINE=true
export CARGO_TARGET_DIR="$root/target/charon"
cd "$root"
mkdir -p proofs/llbc proofs/generated proofs/build/Canolean
"$AENEAS_HOME/charon/bin/charon" cargo --preset=aeneas --sysroot default \
  --start-from canolean::ranked_core::emit \
  --start-from canolean::layout_core::verified \
  --start-from canolean::layout_core::cover_verified \
  --dest-file proofs/llbc/canonical_core.llbc -- --lib
"$AENEAS_HOME/bin/aeneas" -backend lean -dest proofs/generated \
  -use-lean-modules false -loops-to-rec -no-progress-bar -warnings-as-errors \
  proofs/llbc/canonical_core.llbc
if grep -nE '\b(axiom|sorry|admit)\b' proofs/generated/CanonicalCore.lean \
    proofs/CoreProofs.lean proofs/RankBridge.lean proofs/Conformance.lean \
    proofs/RankedProofs.lean proofs/RankedOptimality.lean proofs/RankedEmitter.lean \
    proofs/LayoutRules.lean proofs/LayoutProofs.lean proofs/CoverProofs.lean \
    proofs/CertifiedEmitter.lean; then
  echo "Generated semantics contain an unproved declaration" >&2
  exit 1
fi
{
  printf 'aeneas %s\ncharon %s\n' "$expected_aeneas" "$expected_charon"
  rustc --version
  sha256sum Canolean/CanonicalLeanSource.lean src/canonical_core.rs src/ranked_core.rs src/ranked.rs \
    src/layout_core.rs proofs/llbc/canonical_core.llbc proofs/generated/CanonicalCore.lean
  (cd "$AENEAS_HOME" && sha256sum bin/aeneas charon/bin/charon)
} > proofs/generated/provenance.txt

backend_paths="$(cd "$AENEAS_HOME/backends/lean" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$root/proofs/build:$root/proofs/generated:$backend_paths"
lean -DwarningAsError=true -o proofs/build/Canolean/CanonicalLeanSource.olean Canolean/CanonicalLeanSource.lean
cd proofs
lean -o generated/CanonicalCore.olean generated/CanonicalCore.lean
lean -DwarningAsError=true -o build/LayoutRules.olean LayoutRules.lean
lean -DwarningAsError=true -o build/CoreProofs.olean CoreProofs.lean
lean -DwarningAsError=true -o build/RankBridge.olean RankBridge.lean
lean -DwarningAsError=true -o build/Conformance.olean Conformance.lean
lean -DwarningAsError=true -o build/RankedProofs.olean RankedProofs.lean
lean -DwarningAsError=true -o build/RankedOptimality.olean RankedOptimality.lean
lean -DwarningAsError=true -o build/RankedEmitter.olean RankedEmitter.lean
lean -DwarningAsError=true -o build/LayoutProofs.olean LayoutProofs.lean
lean -DwarningAsError=true -o build/CoverProofs.olean CoverProofs.lean
lean -DwarningAsError=true -o build/CertifiedEmitter.olean CertifiedEmitter.lean

proof_modules=(
  Canolean.CanonicalLeanSource
  CanonicalCore
  LayoutRules
  CoreProofs
  RankBridge
  Conformance
  RankedProofs
  RankedOptimality
  RankedEmitter
  LayoutProofs
  CoverProofs
  CertifiedEmitter
)
for mod in "${proof_modules[@]}"; do
  leanchecker "$mod"
done

lean --stdin <<'EOF'
import Lean.Util.CollectAxioms
import CertifiedEmitter

open Lean

private def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

private def targetModules : Array Name := #[
  `Canolean.CanonicalLeanSource,
  `CanonicalCore,
  `LayoutRules,
  `CoreProofs,
  `RankBridge,
  `Conformance,
  `RankedProofs,
  `RankedOptimality,
  `RankedEmitter,
  `LayoutProofs,
  `CoverProofs,
  `CertifiedEmitter
]

private def requiredTheorems : Array Name := #[
  `CanonicalProof.certified_emitter_canonical,
  `CanonicalProof.certified_repaired_emitter_canonical,
  `CanonicalProof.Layout.verified_sound,
  `CanonicalProof.Ranked.ranked_emitter_canonical
]

def auditProofs : CoreM Unit := do
  let env ← getEnv
  let mut targetIdxs : Std.HashSet Nat := {}
  for mod in targetModules do
    match env.getModuleIdx? mod with
    | some idx => targetIdxs := targetIdxs.insert idx.toNat
    | none => throwError "axiom gate: module `{mod}` not found in environment"
  for thm in requiredTheorems do
    if !env.contains thm then
      throwError "axiom gate: required theorem `{thm}` not found in environment"
  let mut audited : Nat := 0
  let mut violations : Array (Name × Array Name) := #[]
  for (declName, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? declName then
      if targetIdxs.contains idx.toNat then
        audited := audited + 1
        let axs ← Lean.collectAxioms declName
        let bad := axs.filter (fun ax => !allowedAxioms.contains ax)
        if !bad.isEmpty then
          violations := violations.push (declName, bad)
  if audited == 0 then
    throwError "axiom gate: no declarations audited"
  if !violations.isEmpty then
    let lines := violations.map (fun (n, axs) => s!"  {n}: {axs.toList}")
    throwError "axiom gate failed; disallowed axioms found:\n{String.intercalate "\n" lines.toList}"
  IO.println s!"axiom gate: audited {audited} declaration(s) across {targetModules.size} proof module(s); all within {allowedAxioms.toList}."

#eval auditProofs
EOF

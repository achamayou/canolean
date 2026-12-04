//! Verso documentation comment extension (`doc.verso` / `doc.verso.module`).
//!
//! Lean's Verso parser (`Lean.Doc.Parser.BlockCtxt.forDocString`) computes
//! `baseColumn = min(openCol, closeCol, minContentIndent(interior lines))`
//! and `docStartPosition` on the opening line when content begins there.
//!
//! By default (`VersoExtension::new()`), when every candidate layout places a
//! Verso comment at a fixed column `target_col`, the extension re-indents the
//! comment verbatim for `target_col` (falling back to Lean's
//! `Lean.Doc.Parser.versoDocumentToString` only when verbatim re-indentation
//! cannot preserve the AST at `target_col`), and verifies fail-closed via Lean
//! reparse at `target_col` that the exact `versoCommentBody` syntax tree is
//! preserved. Indented multi-line results are pinned to `target_col` via
//! `layout_core::Guard::ColIs`, which is checked by `layout_core::verified`
//! and proved sound in `proofs/LayoutProofs.lean`.
//!
//! When a comment's column is not fixed across candidate layouts (or in
//! [`VersoExtension::verbatim`] mode), the extension falls back to checking
//! column-invariance directly:
//! 1. Single-line Verso comment (`baseColumn = openCol`, relative offsets),
//! 2. Multi-line comment with blank opening line and at least one column-0
//!    subsequent line (including `-/`, so `baseColumn = 0`), or
//! 3. Multi-line comment with at least one column-0 subsequent line whose
//!    opening-line content starts a plain paragraph or header.

use crate::ext::{Extension, ExtensionContext, NodeView, OpaqueFormat};
use crate::{Error, ErrorKind, Result};

/// Opaque-node extension supporting Verso documentation comments.
#[derive(Clone, Copy, Debug, Default)]
pub struct VersoExtension {
    verbatim_only: bool,
}

impl VersoExtension {
    /// Creates the default Verso extension (re-indents verbatim for the target
    /// column, falling back to `versoDocumentToString` only when needed, with
    /// fail-closed AST verification).
    pub const fn new() -> Self {
        Self {
            verbatim_only: false,
        }
    }

    /// Creates a verbatim-only Verso extension that never rewrites comment
    /// interiors and refuses column-sensitive multi-line indented comments.
    pub const fn verbatim() -> Self {
        Self {
            verbatim_only: true,
        }
    }
}

fn verso_opener(node: NodeView<'_>) -> Option<&'static str> {
    let opener = if node.is("Lean.Parser.Command.docComment") {
        "/--"
    } else if node.is("Lean.Parser.Command.moduleDoc") {
        "/-!"
    } else {
        return None;
    };
    if node.child_count() != 2 {
        return None;
    }
    let open = node.child(0)?;
    let body = node.child(1)?;
    if open.atom() == Some(opener) && body.is("Lean.Parser.Command.versoCommentBody") {
        Some(opener)
    } else {
        None
    }
}

fn has_parse_failure(body: NodeView<'_>) -> bool {
    body.child(0)
        .is_none_or(|doc| doc.is("Lean.Doc.Parser.parseFailure"))
}

/// Minimum leading-space indentation of all non-empty lines after the first `\n`.
fn min_indent_after_first_newline(rest: &str) -> Option<usize> {
    rest.split('\n')
        .filter_map(|line| {
            let trimmed = line.trim_start_matches(' ');
            (!trimmed.is_empty()).then_some(line.len() - trimmed.len())
        })
        .min()
}

/// Whether the first block parsed inside `versoCommentBody` is a `para` or `header`.
fn first_block_is_para_or_header(body: NodeView<'_>) -> bool {
    // `versoCommentBody` has children `[document, "-/"]`; `document` is
    // `Lean.Doc.Parser.document` wrapping a `null` list of blocks.
    let Some(doc) = body.child(0) else {
        return false;
    };
    if doc.is("Lean.Doc.Parser.parseFailure") {
        return false;
    }
    let first = if doc.is("null") {
        doc.child(0)
    } else {
        doc.child(0).and_then(|list| {
            if list.is("null") {
                list.child(0)
            } else {
                Some(list)
            }
        })
    };
    first.is_some_and(|block| {
        block.is("Lean.Doc.Parser.Block.para") || block.is("Lean.Doc.Parser.Block.header")
    })
}

/// Whether the opening-line text (after `/--` or `/-!` and spaces) could start
/// a column-saving Verso block opener rather than a paragraph or `#` header.
fn starts_with_column_sensitive_opener(trimmed: &str) -> bool {
    let Some(first) = trimmed.bytes().next() else {
        return false;
    };
    matches!(
        first,
        b'`' | b':' | b'%' | b'{' | b'>' | b'[' | b'-' | b'*' | b'+' | b'0'..=b'9'
    )
}

/// Returns `Ok(())` iff `text` is column-invariant under Lean's Verso parser.
fn check_column_invariant(body: NodeView<'_>, text: &str) -> Result<()> {
    if has_parse_failure(body) {
        return Err(Error::new(
            ErrorKind::Unsupported,
            "verso extension: Verso documentation comment contains a parse failure",
        ));
    }
    let Some((first_line, rest)) = text.split_once('\n') else {
        // Case 1: single-line Verso comment.
        return Ok(());
    };
    let after_opener = first_line
        .strip_prefix("/--")
        .or_else(|| first_line.strip_prefix("/-!"))
        .ok_or_else(|| {
            Error::new(
                ErrorKind::Unsupported,
                "verso extension: unexpected documentation delimiter",
            )
        })?;
    let min_after = min_indent_after_first_newline(rest);
    if min_after != Some(0) {
        return Err(Error::new(
            ErrorKind::Unsupported,
            "verso extension: multi-line indented Verso documentation comment is column-sensitive",
        ));
    }
    let trimmed_first = after_opener.trim_start_matches(' ');
    if trimmed_first.is_empty() {
        // Case 2: blank opening line and column-0 interior line.
        return Ok(());
    }
    // Case 3: opening-line paragraph or header with column-0 interior line.
    if !starts_with_column_sensitive_opener(trimmed_first) && first_block_is_para_or_header(body) {
        return Ok(());
    }
    Err(Error::new(
        ErrorKind::Unsupported,
        "verso extension: multi-line Verso documentation comment with opening-line block content is column-sensitive",
    ))
}

impl Extension for VersoExtension {
    fn name(&self) -> &'static str {
        "verso"
    }

    fn opaque_token(&self, node: NodeView<'_>) -> Option<&'static str> {
        verso_opener(node)
    }

    fn format_opaque(
        &self,
        node: NodeView<'_>,
        text: &str,
        source_col: usize,
        target_col: Option<usize>,
        ctx: &mut ExtensionContext<'_>,
    ) -> Result<Option<OpaqueFormat>> {
        if self.verbatim_only {
            return Ok(None);
        }
        let Some(opener) = verso_opener(node) else {
            return Ok(None);
        };
        let Some(body) = node.child(1) else {
            return Err(Error::new(
                ErrorKind::Unsupported,
                "verso extension: malformed Verso documentation node",
            ));
        };
        if has_parse_failure(body) {
            return Err(Error::new(
                ErrorKind::Unsupported,
                "verso extension: Verso documentation comment contains a parse failure",
            ));
        }
        let Some(col) = target_col else {
            return Ok(None);
        };
        let formatted = ctx.format_verso(opener, text, source_col, col)?;
        let pin_column = check_column_invariant(body, &formatted).is_err();
        Ok(Some(OpaqueFormat {
            text: formatted,
            pin_column,
        }))
    }

    fn verify_opaque(
        &self,
        node: NodeView<'_>,
        text: &str,
        pinned_col: Option<usize>,
    ) -> Result<()> {
        let Some(body) = node.child(1) else {
            return Err(Error::new(
                ErrorKind::Unsupported,
                "verso extension: malformed Verso documentation node",
            ));
        };
        if has_parse_failure(body) {
            return Err(Error::new(
                ErrorKind::Unsupported,
                "verso extension: Verso documentation comment contains a parse failure",
            ));
        }
        if pinned_col.is_some() {
            return Ok(());
        }
        check_column_invariant(body, text)
    }

    fn handles_documentation(&self, node: NodeView<'_>, kind: &str, opener: &str) -> bool {
        node.is(kind) && verso_opener(node) == Some(opener)
    }
}

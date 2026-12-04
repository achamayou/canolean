//! Pluggable opaque-node extensions for Canolean's driver.
//!
//! Extensions plug into the untrusted driver layer (`frontend`, `layout`,
//! `obligations`) without modifying the verified core (`canonical_core`,
//! `ranked_core`, `layout_core`) or `Canolean/CanonicalLeanSource.lean`.
//!
//! Each extension recognizes syntax nodes that should be treated as single
//! verbatim opaque items and verifies that every layout allowed by Canolean's
//! rules preserves Lean's parse of those nodes.

pub mod verso;

use crate::Result;
use crate::frontend::{Frontend, Syntax};
use std::sync::Arc;

pub use verso::VersoExtension;

/// Controlled frontend capabilities exposed to extensions during opaque-node
/// formatting.
pub struct ExtensionContext<'a> {
    frontend: &'a mut Frontend,
}

impl<'a> ExtensionContext<'a> {
    pub(crate) fn new(frontend: &'a mut Frontend) -> Self {
        Self { frontend }
    }

    /// Re-indents a Verso documentation comment (`docComment` or `moduleDoc`)
    /// verbatim for `target_col` via the pinned Lean frontend (falling back to
    /// `versoDocumentToString` only when verbatim re-indentation cannot
    /// preserve the AST at `target_col`), and verifies fail-closed that
    /// reparsing at `target_col` preserves the exact Verso syntax tree.
    pub fn format_verso(
        &mut self,
        opener: &str,
        raw: &str,
        source_col: usize,
        target_col: usize,
    ) -> Result<String> {
        self.frontend
            .format_verso(opener, raw, source_col, target_col)
    }
}

/// Replacement text returned by [`Extension::format_opaque`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpaqueFormat {
    /// Formatted text for the opaque node.
    pub text: String,
    /// When `true`, preserving Lean's parse requires the node to remain at
    /// `target_col` in every candidate layout (enforced via `layout_core::Guard::ColIs`).
    pub pin_column: bool,
}

/// Read-only view over a parsed Lean syntax node exposed to extensions.
#[derive(Clone, Copy)]
pub struct NodeView<'a>(&'a Syntax);

impl<'a> NodeView<'a> {
    pub(crate) fn new(syntax: &'a Syntax) -> Self {
        Self(syntax)
    }

    /// Whether this node has the given Lean syntax kind.
    pub fn is(&self, expected: &str) -> bool {
        self.0.is(expected)
    }

    /// The syntax kind name, if this is an interior node.
    pub fn kind(&self) -> Option<String> {
        match self.0 {
            Syntax::Node { kind, .. } => Some(kind.to_string()),
            _ => None,
        }
    }

    /// The atom text, if this is an atom leaf.
    pub fn atom(&self) -> Option<&'a str> {
        match self.0 {
            Syntax::Atom(text) => Some(text.as_str()),
            _ => None,
        }
    }

    /// Number of direct children, if this is an interior node.
    pub fn child_count(&self) -> usize {
        match self.0 {
            Syntax::Node { children, .. } => children.len(),
            _ => 0,
        }
    }

    /// Direct child at `index`, if present.
    pub fn child(&self, index: usize) -> Option<NodeView<'a>> {
        match self.0 {
            Syntax::Node { children, .. } => children.get(index).map(NodeView),
            _ => None,
        }
    }
}

/// Extension hook for handling opaque syntax nodes in Canolean's driver.
pub trait Extension: Send + Sync {
    /// Stable short identifier (e.g. `"verso"`).
    fn name(&self) -> &'static str;

    /// If this extension owns `node`, returns the leading token text (e.g.
    /// `"/--"` or `"/-!"`) that represents the collapsed opaque node in
    /// Lean's grammar.
    fn opaque_token(&self, node: NodeView<'_>) -> Option<&'static str>;

    /// Optionally reformats an opaque node for the layout's column.
    ///
    /// `source_col` is the 0-based Unicode scalar column where `node` began in
    /// the input. `target_col` is `Some(col)` when every candidate layout
    /// starts `node` at exact column `col`, or `None` when its column varies.
    ///
    /// Returning `Ok(None)` keeps `text` verbatim, subject to [`Self::verify_opaque`].
    fn format_opaque(
        &self,
        node: NodeView<'_>,
        text: &str,
        source_col: usize,
        target_col: Option<usize>,
        ctx: &mut ExtensionContext<'_>,
    ) -> Result<Option<OpaqueFormat>> {
        let _ = (node, text, source_col, target_col, ctx);
        Ok(None)
    }

    /// Verifies that keeping `text` as an opaque item preserves Lean's parse in
    /// every candidate layout. `pinned_col` is `Some(col)` when
    /// [`Self::format_opaque`] pinned the item to exact column `col`, or `None`
    /// when the item's column is unconstrained. Returning `Err` refuses the module.
    fn verify_opaque(
        &self,
        node: NodeView<'_>,
        text: &str,
        pinned_col: Option<usize>,
    ) -> Result<()>;

    /// Whether this extension handles `node` as a documentation node of
    /// syntax `kind` opening with `opener`.
    fn handles_documentation(&self, node: NodeView<'_>, kind: &str, opener: &str) -> bool {
        let _ = (node, kind, opener);
        false
    }
}

/// Ordered collection of active extensions attached to a [`crate::Formatter`].
#[derive(Clone, Default)]
pub struct Extensions {
    list: Vec<Arc<dyn Extension>>,
}

impl Extensions {
    /// An empty extension set (default core-only Canolean behavior).
    pub fn new() -> Self {
        Self { list: Vec::new() }
    }

    /// Appends an extension and returns the updated set.
    pub fn with(mut self, extension: impl Extension + 'static) -> Self {
        self.push(Arc::new(extension));
        self
    }

    /// Appends a shared extension handle.
    pub fn push(&mut self, extension: Arc<dyn Extension>) {
        if !self
            .list
            .iter()
            .any(|existing| existing.name() == extension.name())
        {
            self.list.push(extension);
        }
    }

    /// Looks up a built-in extension by CLI name (e.g. `"verso"`).
    pub fn builtin(name: &str) -> Option<Arc<dyn Extension>> {
        match name {
            "verso" => Some(Arc::new(VersoExtension::default())),
            _ => None,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.list.is_empty()
    }

    pub(crate) fn opaque_token(&self, stx: &Syntax) -> Option<&'static str> {
        if self.list.is_empty() {
            return None;
        }
        let view = NodeView::new(stx);
        self.list.iter().find_map(|ext| ext.opaque_token(view))
    }

    pub(crate) fn format_opaque(
        &self,
        stx: &Syntax,
        text: &str,
        source_col: usize,
        target_col: Option<usize>,
        ctx: &mut ExtensionContext<'_>,
    ) -> Result<Option<OpaqueFormat>> {
        let view = NodeView::new(stx);
        for ext in &self.list {
            if ext.opaque_token(view).is_some() {
                return ext.format_opaque(view, text, source_col, target_col, ctx);
            }
        }
        Ok(None)
    }

    pub(crate) fn verify_opaque(
        &self,
        stx: &Syntax,
        text: &str,
        pinned_col: Option<usize>,
    ) -> Result<()> {
        let view = NodeView::new(stx);
        for ext in &self.list {
            if ext.opaque_token(view).is_some() {
                return ext.verify_opaque(view, text, pinned_col);
            }
        }
        Ok(())
    }

    pub(crate) fn handles_documentation(&self, stx: &Syntax, kind: &str, opener: &str) -> bool {
        if self.list.is_empty() {
            return false;
        }
        let view = NodeView::new(stx);
        self.list
            .iter()
            .any(|ext| ext.handles_documentation(view, kind, opener))
    }
}

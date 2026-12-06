module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.CliqueWidthCheck

/-!
# Equation Lemmas for Clique-Width Verifier Helpers

Public equation lemmas for `CwHarmlessSet*`, `cwPostorder`, `cwTokCode`, and `cwVertexIdx`
exported outside `CliqueWidthCheck.lean`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph

/-- Equation lemma for `CwHarmlessSetInstance.thresholdOf`. -/
theorem CwHarmlessSetInstance.thresholdOf_def {c : ℕ} (x : CwHarmlessSetInstance c)
    (v : x.expr.Vertex) :
    x.thresholdOf v = x.thresholds.getD (cwVertexIdx x.expr v) 0 := rfl

/-- Equation lemma for `CwHarmlessSet`. -/
theorem CwHarmlessSet_def (c : ℕ) :
    CwHarmlessSet c =
      {x | CwIrredundant x.expr ∧ x.ValidThresholds ∧
        HasHarmlessSet x.expr.graph x.thresholdOf x.k} :=
  rfl

/-- Equation lemma for `cwPostorder` on `.empty`. -/
theorem cwPostorder_empty {c : ℕ} : cwPostorder (.empty : CwExpr c) = [.empty] := rfl

/-- Equation lemma for `cwPostorder` on `.vertex`. -/
theorem cwPostorder_vertex {c : ℕ} (l : Fin c) : cwPostorder (.vertex l) = [.vertex l] := rfl

/-- Equation lemma for `cwPostorder` on `.union`. -/
theorem cwPostorder_union {c : ℕ} (e₁ e₂ : CwExpr c) :
    cwPostorder (.union e₁ e₂) = cwPostorder e₁ ++ cwPostorder e₂ ++ [.union] := rfl

/-- Equation lemma for `cwPostorder` on `.join`. -/
theorem cwPostorder_join {c : ℕ} (s d : Fin c) (h : s ≠ d) (e : CwExpr c) :
    cwPostorder (.join s d h e) = cwPostorder e ++ [.join s d] := rfl

/-- Equation lemma for `cwPostorder` on `.relabel`. -/
theorem cwPostorder_relabel {c : ℕ} (s d : Fin c) (h : s ≠ d) (e : CwExpr c) :
    cwPostorder (.relabel s d h e) = cwPostorder e ++ [.relabel s d] := rfl

/-- Equation lemma for `cwTokCode` on `.empty`. -/
theorem cwTokCode_empty {c : ℕ} : cwTokCode (.empty : CwTok c) = (0, 0, 0) := rfl

/-- Equation lemma for `cwTokCode` on `.vertex`. -/
theorem cwTokCode_vertex {c : ℕ} (l : Fin c) : cwTokCode (.vertex l) = (1, l.val, 0) := rfl

/-- Equation lemma for `cwTokCode` on `.union`. -/
theorem cwTokCode_union {c : ℕ} : cwTokCode (.union : CwTok c) = (2, 0, 0) := rfl

/-- Equation lemma for `cwTokCode` on `.join`. -/
theorem cwTokCode_join {c : ℕ} (s d : Fin c) :
    cwTokCode (.join s d) = (3, s.val, d.val) := rfl

/-- Equation lemma for `cwTokCode` on `.relabel`. -/
theorem cwTokCode_relabel {c : ℕ} (s d : Fin c) :
    cwTokCode (.relabel s d) = (4, s.val, d.val) := rfl

/-- Equation lemma for `cwVertexIdx` on `.vertex`. -/
theorem cwVertexIdx_vertex {c : ℕ} (l : Fin c) (v : (CwExpr.vertex l).Vertex) :
    cwVertexIdx (.vertex l) v = 0 := rfl

/-- Equation lemma for `cwVertexIdx` on `.union (.inl u)`. -/
theorem cwVertexIdx_union_inl {c : ℕ} (e₁ e₂ : CwExpr c) (u : e₁.Vertex) :
    cwVertexIdx (.union e₁ e₂) (.inl u) = cwVertexIdx e₁ u := rfl

/-- Equation lemma for `cwVertexIdx` on `.union (.inr v)`. -/
theorem cwVertexIdx_union_inr {c : ℕ} (e₁ e₂ : CwExpr c) (v : e₂.Vertex) :
    cwVertexIdx (.union e₁ e₂) (.inr v) = cwVertexCount e₁ + cwVertexIdx e₂ v := rfl

/-- Equation lemma for `cwVertexIdx` on `.join`. -/
theorem cwVertexIdx_join {c : ℕ} (s d : Fin c) (h : s ≠ d) (e : CwExpr c) (v : e.Vertex) :
    cwVertexIdx (.join s d h e) v = cwVertexIdx e v := rfl

/-- Equation lemma for `cwVertexIdx` on `.relabel`. -/
theorem cwVertexIdx_relabel {c : ℕ} (s d : Fin c) (h : s ≠ d) (e : CwExpr c) (v : e.Vertex) :
    cwVertexIdx (.relabel s d h e) v = cwVertexIdx e v := rfl

end Papers.arxiv_2111_06267

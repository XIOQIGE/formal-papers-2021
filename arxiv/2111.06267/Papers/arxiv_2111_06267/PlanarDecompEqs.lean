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

public import Papers.arxiv_2111_06267.PlanarDecomp

/-!
# Equation Lemmas for Planar Decomposition Bitmask Helpers

Public equation lemmas for bitmask and separator-enumeration helpers exported outside
`PlanarDecomp.lean`.
-/

public section

namespace Papers.arxiv_2111_06267

/-- Equation lemma for `maskOr`. -/
theorem maskOr_def (n : ℕ) (a b : List Bool) :
    maskOr n a b = (List.range n).map fun i ↦ a.getD i false || b.getD i false := rfl

/-- Equation lemma for `maskDiff`. -/
theorem maskDiff_def (n : ℕ) (a b : List Bool) :
    maskDiff n a b = (List.range n).map fun i ↦ a.getD i false && !b.getD i false := rfl

/-- Equation lemma for `maskCount`. -/
theorem maskCount_def (n : ℕ) (m : List Bool) :
    maskCount n m = ((List.range n).filter fun i ↦ m.getD i false).length := rfl

/-- Equation lemma for `firstTrue`. -/
theorem firstTrue_def (n : ℕ) (m : List Bool) :
    firstTrue n m =
      (List.range n).foldl (fun acc i ↦ if acc < n then acc else if m.getD i false then i else acc)
        n := rfl

/-- Equation lemma for `maskSetBit`. -/
theorem maskSetBit_def (n : ℕ) (m : List Bool) (idx : ℕ) :
    maskSetBit n m idx = (List.range n).map fun i ↦ m.getD i false || decide (i = idx) := rfl

/-- Equation lemma for `maskClearBit`. -/
theorem maskClearBit_def (n : ℕ) (m : List Bool) (idx : ℕ) :
    maskClearBit n m idx = (List.range n).map fun i ↦ m.getD i false && !decide (i = idx) := rfl

/-- Equation lemma for `touchesMask`. -/
theorem touchesMask_def (n : ℕ) (adj : List (List Bool)) (c a : List Bool) :
    touchesMask n adj c a =
      (List.range n).any fun u ↦
        c.getD u false && (List.range n).any fun v ↦ a.getD v false && adjAt adj u v := rfl

/-- Equation lemma for `tripleExtendStep`. -/
theorem tripleExtendStep_def (n budget : ℕ) (sMask : List Bool)
    (acc : List (List Bool × List Bool)) (i : ℕ) :
    tripleExtendStep n budget sMask acc i =
      if sMask.getD i false then
        (acc.flatMap fun p ↦ [(maskSetBit n p.1 i, p.2), (p.1, maskSetBit n p.2 i), p]).take
          budget
      else acc := rfl

end Papers.arxiv_2111_06267

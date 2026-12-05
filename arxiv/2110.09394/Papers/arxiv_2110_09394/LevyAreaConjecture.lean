module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2110_09394.LatticeWalks

/-!
# Lévy's Signed-Area Distribution Conjecture (`OuvryPolychronakos.tex:406-410`)

Formal statement of the continuum signed-area scaling conjecture from Ouvry--Polychronakos
(*Signed area enumeration for lattice walks*, `arXiv:2110.09394v3`,
`OuvryPolychronakos.tex:406-410`):

* `levyAreaDistributionConjecture`: for every `α > 0`,
  `2 n C_{2n}(⌊α n⌋) / binom(2n, n)^2 → π / cosh^2(α π)` as `n → ∞`, formalized purely as a `Prop`
  definition without introducing any axiom.
-/

public section

namespace Papers.arxiv_2110_09394

open scoped Topology

/-- **Lévy signed-area distribution conjecture (`OuvryPolychronakos.tex:406-410`)**:
for every `α > 0`, the rescaled probability distribution of closed square-lattice walks of length
`2 * n` enclosing signed area `⌊α * n⌋` converges to `π / cosh^2(α * π)`. -/
def levyAreaDistributionConjecture : Prop :=
  ∀ α : ℝ, 0 < α →
    Filter.Tendsto
      (fun n : ℕ ↦
        (2 * (n : ℝ) * (squareAreaCount (2 * n) ⌊α * (n : ℝ)⌋ : ℝ)) /
          (((2 * n).choose n : ℝ) ^ 2))
      Filter.atTop (𝓝 (Real.pi / Real.cosh (α * Real.pi) ^ 2))

/-- Definitional characterization of `levyAreaDistributionConjecture`. -/
theorem levyAreaDistributionConjecture_def :
    levyAreaDistributionConjecture ↔
      ∀ α : ℝ, 0 < α →
        Filter.Tendsto
          (fun n : ℕ ↦
            (2 * (n : ℝ) * (squareAreaCount (2 * n) ⌊α * (n : ℝ)⌋ : ℝ)) /
              (((2 * n).choose n : ℝ) ^ 2))
          Filter.atTop (𝓝 (Real.pi / Real.cosh (α * Real.pi) ^ 2)) := by
  rfl

end Papers.arxiv_2110_09394

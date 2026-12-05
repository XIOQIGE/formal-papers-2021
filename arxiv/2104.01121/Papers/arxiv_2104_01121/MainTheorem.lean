module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, Yurii
   Lyubarskii, "Irregular Gabor frames of Cauchy kernels", arXiv:2104.01121,
   https://arxiv.org/abs/2104.01121, DOI: https://doi.org/10.1016/j.acha.2021.11.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01121.Necessity
public import Papers.arxiv_2104_01121.PaleyWienerSamplingWitnesses
public import Papers.arxiv_2104_01121.Sufficiency

/-!
# Main Theorem and Asymmetry Remark for Irregular Gabor Frames of Cauchy Kernels

This module assembles the headline equivalence of Belov, Kulikov, and Lyubarskii
(*Irregular Gabor frames of Cauchy kernels*, `arXiv:2104.01121v2`, `main.tex` lines 198–202 and
335–336), constructs regular and genuinely irregular Cauchy Gabor frame witnesses, and formalizes
the Remark on essential non-symmetry in `(Λ, M)`.

## Main declarations

- Headline equivalence (`Papers.arxiv_2104_01121`):
  `isCauchyGaborFrame_iff_locallyFinite_and_sampling`, `main_theorem`.
- Regular and irregular frame witnesses (`Papers.arxiv_2104_01121`):
  `isCauchyGaborFrame_regular_lattice`, `isCauchyGaborFrame_irregular_sin_and_scaled_int`.
- Essential `(Λ, M)` non-symmetry witness (`Papers.arxiv_2104_01121`):
  `asymLambda0`, `asymM0`, `isCauchyGaborFrame_asymM0_asymLambda0`,
  `not_isCauchyGaborFrame_asymLambda0_asymM0`, `cauchyGaborFrame_asymmetry_witness`.

## Source correspondence

From `main.tex` (`arXiv:2104.01121v2`):
- Main Theorem (`main.tex` lines 198–202):
  `isCauchyGaborFrame_iff_locallyFinite_and_sampling`, `main_theorem`.
- Remark on non-symmetry with respect to `Λ` and `M` (`main.tex` lines 335–336):
  `asymLambda0`, `asymM0`, `isCauchyGaborFrame_asymM0_asymLambda0`,
  `not_isCauchyGaborFrame_asymLambda0_asymM0`, `cauchyGaborFrame_asymmetry_witness`.

## Formalization Notes

See `README.md#formalization-notes` for the omitted `2π i` Cauchy residue prefactor in
displayed equation `` of `main.tex` (lines 231–241), which rescales frame bounds
uniformly by `(2π)²` without affecting the characterization.
-/

public section
noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2104_01121

/-! ### 1. Main Theorem (`main.tex`, lines 198–202) -/

/-- **Main Theorem** (Belov–Kulikov–Lyubarskii, `main.tex` lines 198–202):
Let `M, Λ ⊆ ℝ` and `w ∈ ℂ` with `w.re ≠ 0`. The irregular Gabor system
`𝒢(Λ, M) = {e^{-2π i μ t} / (t - λ - i w) : λ ∈ Λ, μ ∈ M}` is a frame in `L²(ℝ)` if and only if:
1. `M` is a locally finite frequency set (`IsLocallyFiniteFreqSet M`), and
2. `Λ` is a sampling set for `PW_{[0, β(M)]}` (`IsPaleyWienerSamplingSet (maxGap M) Λ`). -/
theorem isCauchyGaborFrame_iff_locallyFinite_and_sampling {w : ℂ} (hw : w.re ≠ 0)
    (M Λ : Set ℝ) :
    (IsLocallyFiniteFreqSet M ∧ IsPaleyWienerSamplingSet (maxGap M) Λ) ↔
      IsCauchyGaborFrame w hw Λ M :=
  ⟨fun ⟨hM, hΛ⟩ ↦ isCauchyGaborFrame_of_locallyFinite_and_sampling hw hM hΛ,
   fun hframe ↦ locallyFinite_and_sampling_of_isCauchyGaborFrame hw hframe⟩

/-- Alias for `isCauchyGaborFrame_iff_locallyFinite_and_sampling` matching the numbering of the
Main Theorem in `arXiv:2104.01121v2`. -/
theorem main_theorem {w : ℂ} (hw : w.re ≠ 0) (M Λ : Set ℝ) :
    (IsLocallyFiniteFreqSet M ∧ IsPaleyWienerSamplingSet (maxGap M) Λ) ↔
      IsCauchyGaborFrame w hw Λ M :=
  isCauchyGaborFrame_iff_locallyFinite_and_sampling hw M Λ

/-! ### 2. Regular and Irregular Cauchy Gabor Frame Witnesses -/

/-- Critical-density regular lattice witness: for every `w ∈ ℂ` with `w.re ≠ 0` and every `β > 0`,
`M = β ℤ` and `Λ = β⁻¹ ℤ` generate a Cauchy Gabor frame `𝒢(β⁻¹ ℤ, β ℤ)` in `L²(ℝ)`. -/
theorem isCauchyGaborFrame_regular_lattice {w : ℂ} (hw : w.re ≠ 0) {β : ℝ} (hβ : 0 < β) :
    IsCauchyGaborFrame w hw
      (Set.range fun k : ℤ ↦ (k : ℝ) / β)
      (Set.range fun n : ℤ ↦ β * (n : ℝ)) := by
  refine isCauchyGaborFrame_of_locallyFinite_and_sampling hw
    (isLocallyFiniteFreqSet_range_mul_int hβ) ?_
  rw [maxGap_range_mul_int hβ]
  exact ⟨β, β, isPaleyWienerSamplingSetWith_inv_mul_int hβ⟩

/-- Genuinely irregular frequency-set witness: for every `w ∈ ℂ` with `w.re ≠ 0`, the perturbed
frequency set `M = {n + (1 / 4) sin n : n ∈ ℤ}` paired with `Λ = (3 / 2)⁻¹ ℤ` generates an
irregular Cauchy Gabor frame in `L²(ℝ)`. -/
theorem isCauchyGaborFrame_irregular_sin_and_scaled_int {w : ℂ} (hw : w.re ≠ 0) :
    IsCauchyGaborFrame w hw
      (Set.range fun k : ℤ ↦ (k : ℝ) / (3 / 2 : ℝ))
      (Set.range fun n : ℤ ↦ (n : ℝ) + (1 / 4 : ℝ) * Real.sin (n : ℝ)) := by
  have hM := isLocallyFiniteFreqSet_range_add_quarter_sin
  have hgap : maxGap (Set.range fun n : ℤ ↦ (n : ℝ) + (1 / 4 : ℝ) * Real.sin (n : ℝ)) ≤ 3 / 2 :=
    maxGap_range_add_quarter_sin_le
  have hsamp : IsPaleyWienerSamplingSetWith (3 / 2 : ℝ)
      (Set.range fun k : ℤ ↦ (k : ℝ) / (3 / 2 : ℝ)) (3 / 2 : ℝ) (3 / 2 : ℝ) :=
    isPaleyWienerSamplingSetWith_inv_mul_int (by norm_num : (0 : ℝ) < 3 / 2)
  exact isCauchyGaborFrame_of_locallyFinite_and_sampling hw hM
    ⟨3 / 2, 3 / 2, hsamp.mono_bandwidth hM.maxGap_pos hgap⟩

/-! ### 3. Essential Non-Symmetry in `(Λ, M)` (`main.tex`, lines 335–336) -/

/-- Canonical integer lattice `Λ₀ = ℤ ⊆ ℝ` used to witness non-symmetry in `(Λ, M)`. -/
def asymLambda0 : Set ℝ := Set.range (Int.cast : ℤ → ℝ)

/-- Punctured half-integer lattice `M₀ = (2⁻¹ ℤ) \ {0, 1 / 2} ⊆ ℝ` used to witness non-symmetry
in `(Λ, M)`. -/
def asymM0 : Set ℝ := (Set.range fun k : ℤ ↦ (k : ℝ) / 2) \ {0, (1 / 2 : ℝ)}

/-- With `Λ = M₀ = (2⁻¹ ℤ) \ {0, 1 / 2}` (time shifts) and `M = Λ₀ = ℤ` (frequency shifts),
`𝒢(M₀, Λ₀)` is a Cauchy Gabor frame in `L²(ℝ)` for every `w` with `w.re ≠ 0`, because
`maxGap ℤ = 1` and `M₀` is sampling for `PW_{[0, 1]}`. -/
theorem isCauchyGaborFrame_asymM0_asymLambda0 {w : ℂ} (hw : w.re ≠ 0) :
    IsCauchyGaborFrame w hw asymM0 asymLambda0 := by
  refine isCauchyGaborFrame_of_locallyFinite_and_sampling hw
    isLocallyFiniteFreqSet_range_int ?_
  rw [asymLambda0, maxGap_range_int]
  exact ⟨1 - 2 / Real.pi, 2, isPaleyWienerSamplingSetWith_halfInt_diff_zero_half⟩

/-- Swapping the roles of `Λ₀` and `M₀` destroys the frame property: `𝒢(Λ₀, M₀)` is NOT a Cauchy
Gabor frame in `L²(ℝ)` for any `w` with `w.re ≠ 0`, because `maxGap M₀ = 3 / 2` while `Λ₀ = ℤ` is
not a sampling set for `PW_{[0, 3 / 2]}`. -/
theorem not_isCauchyGaborFrame_asymLambda0_asymM0 {w : ℂ} (hw : w.re ≠ 0) :
    ¬ IsCauchyGaborFrame w hw asymLambda0 asymM0 := by
  intro hframe
  obtain ⟨_, hsamp⟩ := locallyFinite_and_sampling_of_isCauchyGaborFrame hw hframe
  rw [asymM0, maxGap_halfInt_diff_zero_half] at hsamp
  exact not_isPaleyWienerSamplingSet_range_int_three_halves hsamp

/-- **Remark** (`main.tex` lines 335–336): The frame property for `𝒢(Λ, M)` is essentially
non-symmetric with respect to `Λ` and `M`. For every `w ∈ ℂ` with `w.re ≠ 0`, `𝒢(M₀, Λ₀)` is a
frame in `L²(ℝ)` whereas `𝒢(Λ₀, M₀)` is not. -/
theorem cauchyGaborFrame_asymmetry_witness {w : ℂ} (hw : w.re ≠ 0) :
    IsCauchyGaborFrame w hw asymM0 asymLambda0 ∧
      ¬ IsCauchyGaborFrame w hw asymLambda0 asymM0 :=
  ⟨isCauchyGaborFrame_asymM0_asymLambda0 hw, not_isCauchyGaborFrame_asymLambda0_asymM0 hw⟩

end Papers.arxiv_2104_01121

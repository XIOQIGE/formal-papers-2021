module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "On
   foundational discretization barriers in STFT phase retrieval", arXiv:2111.02227,
   https://arxiv.org/abs/2111.02227, DOI: https://doi.org/10.1007/s00041-022-09935-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02227.ConjugateSpectrogram

import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Real-Valued Discretization Barriers and the Alaifari–Wellershoff Gaussian Example

Section 1.1, Section 3.3, and Section 4.1 results on real-valued STFT phase-retrieval
discretization barriers for `arXiv:2111.02227`:

1. **Real-valued Fourier transforms from Hermitian shift sequences (`\label{prop:r_v}`)**:
   expressing zero-order finite fractional synthesis via `Gabor.translateLp`
   (`finsuppFractionalSynthesis_zero_order`), proving the core unconditional-series Hermitian
   Fourier-reality theorem (`isRealValuedLp_fourier_of_hermitian_hasSum`), and specializing it
   to finitely supported sequences `c₀₀(ℤ) ∩ ℓ²_H(ℤ)`
   (`isRealValuedLp_fourier_of_hermitian_finsupp`) and Bessel sequences with `ℓ²_H(ℤ)` coefficients
   (`isRealValuedLp_fourier_of_hermitian_bessel`,
   `exists_isRealValuedLp_fourier_of_hermitian_bessel`).
2. **Main real-valued lattice non-uniqueness theorem (`\label{thm:main_R_valued}` & Section 1.1)**:
   identifying `finsuppFractionalSynthesis s (π / 2)` as `R ∘ 𝓕 ∘ V_s^0 ∘ 𝓕`
   (`finsuppFractionalSynthesis_pi_div_two_eq`), constructing non-phase-equivalent real-valued pairs
   `f₁, f₂ ∈ L²(ℝ, ℝ)` (`f₁ ≠ ± f₂`) with identical spectrograms on any invertible real lattice
   whose rows are `ℚ`-linearly dependent (`exists_realValued_same_spectrogram_of_row_rat_dep`,
   `not_isRealValuedSignRetrievalPair_of_row_rat_dep`), specializing to `GL (Fin 2) ℚ` and
   rectangular lattices `rectLattice α β`, and witnessing the line 245 typographical slip
   (`not_not_lpPhaseEquiv_self`, `not_not_lpPhaseEquiv_gaussianWindowLp`).
3. **Alaifari–Wellershoff Gaussian `cosh`/`sinh` example (Section 4.1)**:
   defining the unnormalized Gaussian `unnormalizedGaussian` / `unnormalizedGaussianLp`, the
   two-point Hermitian non-collinear coefficient sequence `alaifariCoeff β`, and the explicit
   exponentially modulated Gaussian functions `alaifariF1` / `alaifariF2` (`alaifariF1Lp` /
   `alaifariF2Lp`), verifying their exact `L²` synthesis in
   `shiftInvariantSubspaceLp (1 / (2 * β))`, failure of global phase equivalence
   (`not_lpPhaseEquiv_alaifari`), real-valuedness of their Fourier transforms
   (`isRealValuedLp_fourier_alaifari`), and spectrogram equality on the parallel lines `ℝ × β ℤ`
   and rectangular lattices (`norm_stft_gaussianWindow_alaifari_eq`).

## Main declarations

- **Hermitian shift synthesis & Fourier reality (`Papers.arxiv_2111_02227`)**:
  `finsuppFractionalSynthesis_zero_order`, `finsuppFractionalSynthesis_zero_order_mem_subspace`,
  `isRealValuedLp_fourier_of_hermitian_hasSum`, `isRealValuedLp_fourier_of_hermitian_finsupp`,
  `isRealValuedLp_fourier_of_hermitian_bessel`,
  `exists_isRealValuedLp_fourier_of_hermitian_bessel`.
- **Real-valued lattice barriers (`Papers.arxiv_2111_02227`)**:
  `finsuppFractionalSynthesis_pi_div_two_eq`, `exists_realValued_same_spectrogram_of_row_rat_dep`,
  `not_isRealValuedSignRetrievalPair_of_row_rat_dep`,
  `exists_realValued_same_spectrogram_gl2_rat`, `not_isRealValuedSignRetrievalPair_gl2_rat`,
  `exists_realValued_same_spectrogram_rectLattice`,
  `not_isRealValuedSignRetrievalPair_rectLattice`, `not_not_lpPhaseEquiv_self`,
  `not_not_lpPhaseEquiv_gaussianWindowLp`.
- **Alaifari–Wellershoff Gaussian example (`Papers.arxiv_2111_02227`)**:
  `unnormalizedGaussian`, `unnormalizedGaussian_def`, `unnormalizedGaussian_apply`,
  `unnormalizedGaussian_eq_smul_gaussianWindow`, `memLp_two_unnormalizedGaussian`,
  `unnormalizedGaussianLp`, `unnormalizedGaussianLp_def`, `coeFn_unnormalizedGaussianLp`,
  `unnormalizedGaussianLp_eq_smul_gaussianWindowLp`, `unnormalizedGaussianLp_ne_zero`,
  `reflectLp_unnormalizedGaussianLp`, `fourierTransform_unnormalizedGaussianLp`,
  `isRealValuedLp_unnormalizedGaussianLp`, `alaifariCoeff`, `alaifariCoeff_def`,
  `alaifariCoeff_apply`, `alaifariCoeff_eq_smul_twoPointNonCollinearFinsupp`,
  `alaifariCoeff_isNonCollinearL2Seq`, `alaifariCoeff_isHermitianL2Seq`, `alaifariF1`,
  `alaifariF1_def`, `alaifariF1_apply`, `alaifariF2`, `alaifariF2_def`, `alaifariF2_apply`,
  `alaifariF1_eq_translateFun`, `alaifariF2_eq_translateFun`, `memLp_two_alaifariF1`,
  `memLp_two_alaifariF2`, `alaifariF1Lp`, `alaifariF1Lp_def`, `coeFn_alaifariF1Lp`,
  `alaifariF2Lp`, `alaifariF2Lp_def`, `coeFn_alaifariF2Lp`,
  `alaifariF1Lp_eq_finsuppFractionalSynthesis`, `alaifariF2Lp_eq_finsuppFractionalSynthesis`,
  `shiftInvariantSubspaceLp_unnormalizedGaussianLp_eq`,
  `alaifariF1Lp_mem_shiftInvariantSubspaceLp`, `alaifariF2Lp_mem_shiftInvariantSubspaceLp`,
  `alaifariF1Lp_mem_gaussianWindow_subspace`, `alaifariF2Lp_mem_gaussianWindow_subspace`,
  `not_lpPhaseEquiv_alaifari`, `isRealValuedLp_fourier_alaifari`,
  `norm_stft_gaussianWindow_alaifari_eq`, `norm_stft_gaussianWindow_alaifari_parallelLines_eq`,
  `not_isStftUniquenessPair_gaussianWindow_parallelLines_alaifari`,
  `not_isStftUniquenessPair_gaussianWindow_rectLattice_alaifari`.

## Source correspondence

From `main.tex`:
- Section 1.1 (lines 237–251) & Section 3.3 (lines 733–781, `\label{thm:main_R_valued}`):
  `finsuppFractionalSynthesis_pi_div_two_eq`, `exists_realValued_same_spectrogram_of_row_rat_dep`,
  `not_isRealValuedSignRetrievalPair_of_row_rat_dep`,
  `exists_realValued_same_spectrogram_gl2_rat`, `not_isRealValuedSignRetrievalPair_gl2_rat`,
  `exists_realValued_same_spectrogram_rectLattice`,
  `not_isRealValuedSignRetrievalPair_rectLattice`, `not_not_lpPhaseEquiv_self`,
  `not_not_lpPhaseEquiv_gaussianWindowLp`.
- Section 3.3 (lines 713–729, `\label{prop:r_v}`):
  `finsuppFractionalSynthesis_zero_order`, `finsuppFractionalSynthesis_zero_order_mem_subspace`,
  `isRealValuedLp_fourier_of_hermitian_hasSum`, `isRealValuedLp_fourier_of_hermitian_finsupp`,
  `isRealValuedLp_fourier_of_hermitian_bessel`,
  `exists_isRealValuedLp_fourier_of_hermitian_bessel`.
- Section 4.1 (lines 788–806):
  `unnormalizedGaussian`, `unnormalizedGaussianLp`, `alaifariCoeff`, `alaifariF1`, `alaifariF2`,
  `alaifariF1Lp`, `alaifariF2Lp`, `alaifariF1Lp_eq_finsuppFractionalSynthesis`,
  `alaifariF2Lp_eq_finsuppFractionalSynthesis`, `alaifariF1Lp_mem_shiftInvariantSubspaceLp`,
  `alaifariF2Lp_mem_shiftInvariantSubspaceLp`, `not_lpPhaseEquiv_alaifari`,
  `isRealValuedLp_fourier_alaifari`, `norm_stft_gaussianWindow_alaifari_eq`,
  `norm_stft_gaussianWindow_alaifari_parallelLines_eq`,
  `not_isStftUniquenessPair_gaussianWindow_parallelLines_alaifari`,
  `not_isStftUniquenessPair_gaussianWindow_rectLattice_alaifari`.

## Formalization notes

In `main.tex` (Section 4.1, lines 800–801), the displayed formula
for `c_{-1}` and `c_1` prints `\frac{\pi}{4b^2}` using `b` in place of the step parameter
`\beta` appearing in `f_1`, `f_2`, `\mathbb{R} \times \beta\mathbb{Z}`, and
`\mathcal{V}_{1/(2\beta)}(\varphi)` on lines 790–797; `alaifariCoeff` uses `\beta` throughout.

In `main.tex` (Section 1.1, line 245), Theorem 1.4
statement of the real-valued lattice theorem writes `$f_1 \nsim f_1$` instead of `$f_1 \nsim f_2$`;
global phase equivalence is reflexive, so `¬ Gabor.LpPhaseEquiv f₁ f₁` fails for every
`f₁ ∈ L²(ℝ, ℂ)` (`not_not_lpPhaseEquiv_self`, `not_not_lpPhaseEquiv_gaussianWindowLp`).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2111_02227

/-! ### 1. Hermitian shift synthesis and Fourier real-valuedness (`\label{prop:r_v}`) -/

/-- At fractional order `θ = 0`, finite fractional-shift synthesis reduces to discrete spatial
translate synthesis `c.sum fun k ck ↦ ck • Gabor.translateLp (s * k) u`. -/
theorem finsuppFractionalSynthesis_zero_order (s : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) (c : ℤ →₀ ℂ) :
    finsuppFractionalSynthesis s 0 u c =
      c.sum fun k ck ↦ ck • Gabor.translateLp (s * k) u := by
  simp only [finsuppFractionalSynthesis_def, Gabor.fractionalFourierShift_zero_order]

/-- Every zero-order finite shift synthesis lies in the shift-invariant subspace
`Gabor.shiftInvariantSubspaceLp s u`. -/
theorem finsuppFractionalSynthesis_zero_order_mem_subspace (s : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) (c : ℤ →₀ ℂ) :
    finsuppFractionalSynthesis s 0 u c ∈ Gabor.shiftInvariantSubspaceLp s u := by
  rw [← Gabor.fractionalShiftInvariantSubspace_zero_order]
  exact finsuppFractionalSynthesis_mem_subspace s 0 u c

/-- Core `HasSum` Fourier-reality theorem: if `𝓕 u` is almost everywhere real-valued and
`c : ℤ → ℂ` satisfies the Hermitian condition `c k = star (c (-k))`, then any unconditional
`L²`-synthesis `h = ∑' k, c k • T_{s k} u` has an almost everywhere real-valued Fourier transform
`𝓕 h`. -/
theorem isRealValuedLp_fourier_of_hermitian_hasSum (s : ℝ)
    {u h : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : Gabor.IsRealValuedLp (Lp.fourierTransformₗᵢ ℝ ℂ u))
    {c : ℤ → ℂ} (hc : ∀ k : ℤ, c k = star (c (-k)))
    (hh : HasSum (fun k : ℤ ↦ c k • Gabor.translateLp (s * k) u) h) :
    Gabor.IsRealValuedLp (Lp.fourierTransformₗᵢ ℝ ℂ h) := by
  rw [Gabor.isRealValuedLp_iff_star_eq_self] at hu ⊢
  let F : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  have hF_sum :
      HasSum (fun k : ℤ ↦ c k • Gabor.modulateLp (-(s * k)) (Lp.fourierTransformₗᵢ ℝ ℂ u))
        (Lp.fourierTransformₗᵢ ℝ ℂ h) := by
    have hm := hh.map F F.continuous
    refine hm.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, F, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, map_smul, Gabor.fourierTransform_translateLp]
  let S : Lp ℂ 2 (volume : Measure ℝ) →+ Lp ℂ 2 (volume : Measure ℝ) :=
    ⟨⟨star, star_zero _⟩, star_add⟩
  have hS_sum :
      HasSum (fun k : ℤ ↦ star (c k) • Gabor.modulateLp (s * k) (Lp.fourierTransformₗᵢ ℝ ℂ u))
        (star (Lp.fourierTransformₗᵢ ℝ ℂ h)) := by
    have hm := hF_sum.map S continuous_star
    refine hm.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, S, ZeroHom.coe_mk, AddMonoidHom.coe_mk,
      star_smul, Gabor.star_modulateLp, neg_neg, hu]
  have hneg :
      HasSum (fun k : ℤ ↦ c k • Gabor.modulateLp (-(s * k)) (Lp.fourierTransformₗᵢ ℝ ℂ u))
        (star (Lp.fourierTransformₗᵢ ℝ ℂ h)) := by
    rw [← (Equiv.neg ℤ).hasSum_iff]
    refine hS_sum.congr_fun fun k ↦ ?_
    have hk : star (c k) = c (-k) := by
      simpa only [neg_neg] using (hc (-k)).symm
    simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg, mul_neg, neg_neg, hk]
  exact hneg.unique hF_sum

/-- Finitely supported Hermitian synthesis: if `𝓕 u` is almost everywhere real-valued and
`c ∈ ℓ²_H(ℤ) ∩ c₀₀(ℤ)`, then the Fourier transform of `finsuppFractionalSynthesis s 0 u c` is
almost everywhere real-valued. -/
theorem isRealValuedLp_fourier_of_hermitian_finsupp (s : ℝ)
    {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu : Gabor.IsRealValuedLp (Lp.fourierTransformₗᵢ ℝ ℂ u))
    {c : ℤ →₀ ℂ} (hc : IsHermitianL2Seq c) :
    Gabor.IsRealValuedLp
      (Lp.fourierTransformₗᵢ ℝ ℂ (finsuppFractionalSynthesis s 0 u c)) := by
  have hh : HasSum (fun k : ℤ ↦ c k • Gabor.translateLp (s * k) u)
      (finsuppFractionalSynthesis s 0 u c) := by
    simpa only [Gabor.fractionalFourierShift_zero_order] using
      finsuppFractionalSynthesis_hasSum s 0 u c
  exact isRealValuedLp_fourier_of_hermitian_hasSum s hu (isHermitianL2Seq_iff.mp hc).2 hh

/-- Existential Bessel-sequence Hermitian synthesis: if `𝓕 u` is almost everywhere real-valued and
`{T_{s k} u}_{k ∈ ℤ}` is a Bessel sequence in `L²(ℝ, ℂ)`, then every `c ∈ ℓ²_H(ℤ)`
unconditionally synthesizes an element `h ∈ V_s(u)` whose Fourier transform `𝓕 h` is almost
everywhere real-valued. -/
theorem exists_isRealValuedLp_fourier_of_hermitian_bessel (s : ℝ)
    {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hu_real : Gabor.IsRealValuedLp (Lp.fourierTransformₗᵢ ℝ ℂ u))
    (hu_bes : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      Summable fun k : ℤ ↦ ‖⟪f, Gabor.translateLp (s * k) u⟫_ℂ‖ ^ 2)
    {c : ℤ → ℂ} (hc : IsHermitianL2Seq c) :
    ∃ h ∈ Gabor.shiftInvariantSubspaceLp s u,
      HasSum (fun k : ℤ ↦ c k • Gabor.translateLp (s * k) u) h ∧
      Gabor.IsRealValuedLp (Lp.fourierTransformₗᵢ ℝ ℂ h) := by
  have hu_bes' : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      Summable fun k : ℤ ↦ ‖⟪f, Gabor.fractionalFourierShift (s * k) 0 u⟫_ℂ‖ ^ 2 := by
    simpa only [Gabor.fractionalFourierShift_zero_order] using hu_bes
  obtain ⟨h, hh_mem, hh_sum⟩ :=
    fractionalShift_unconditional_convergence u s 0 hu_bes' hc.summable_sq
  rw [Gabor.fractionalShiftInvariantSubspace_zero_order] at hh_mem
  have hh_sum' : HasSum (fun k : ℤ ↦ c k • Gabor.translateLp (s * k) u) h := by
    simpa only [Gabor.fractionalFourierShift_zero_order] using hh_sum
  exact ⟨h, hh_mem, hh_sum', isRealValuedLp_fourier_of_hermitian_hasSum s hu_real
    (isHermitianL2Seq_iff.mp hc).2 hh_sum'⟩

/-- Bessel-sequence Hermitian synthesis: if `𝓕 u` is almost everywhere real-valued,
`{T_{s k} u}_{k ∈ ℤ}` is a Bessel sequence in `L²(ℝ, ℂ)`, `c ∈ ℓ²_H(ℤ)`, and `h` is the
unconditional synthesis `∑' k, c k • T_{s k} u`, then `h ∈ V_s(u)` and `𝓕 h` is almost everywhere
real-valued. -/
theorem isRealValuedLp_fourier_of_hermitian_bessel (s : ℝ)
    {u h : Lp ℂ 2 (volume : Measure ℝ)}
    (hu_real : Gabor.IsRealValuedLp (Lp.fourierTransformₗᵢ ℝ ℂ u))
    (hu_bes : ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      Summable fun k : ℤ ↦ ‖⟪f, Gabor.translateLp (s * k) u⟫_ℂ‖ ^ 2)
    {c : ℤ → ℂ} (hc : IsHermitianL2Seq c)
    (hh : HasSum (fun k : ℤ ↦ c k • Gabor.translateLp (s * k) u) h) :
    h ∈ Gabor.shiftInvariantSubspaceLp s u ∧
      Gabor.IsRealValuedLp (Lp.fourierTransformₗᵢ ℝ ℂ h) := by
  obtain ⟨h', hh'_mem, hh'_sum, hh'_real⟩ :=
    exists_isRealValuedLp_fourier_of_hermitian_bessel s hu_real hu_bes hc
  rw [hh.unique hh'_sum]
  exact ⟨hh'_mem, hh'_real⟩

/-! ### 2. Real-valued lattice non-uniqueness (`\label{thm:main_R_valued}` & Section 1.1) -/

/-- Order-`π / 2` finite fractional synthesis expressed via spatial reflection and the `L²` Fourier
transform of the zero-order translate synthesis of `𝓕 v`. -/
theorem finsuppFractionalSynthesis_pi_div_two_eq (s : ℝ)
    (v : Lp ℂ 2 (volume : Measure ℝ)) (c : ℤ →₀ ℂ) :
    finsuppFractionalSynthesis s (Real.pi / 2) v c =
      Gabor.reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ
        (finsuppFractionalSynthesis s 0 (Lp.fourierTransformₗᵢ ℝ ℂ v) c)) := by
  have hterm : ∀ k : ℤ,
      Gabor.fractionalFourierShift (s * k) (Real.pi / 2) v =
        Gabor.reflectLp (Lp.fourierTransformₗᵢ ℝ ℂ
          (Gabor.translateLp (s * k) (Lp.fourierTransformₗᵢ ℝ ℂ v))) := fun k ↦ by
    rw [Gabor.fractionalFourierShift_apply, Gabor.fractionalFourier_pi_div_two,
      Gabor.fractionalFourier_neg_pi_div_two, Gabor.fourierInv_eq_reflectLp_fourierTransform]
  rw [finsuppFractionalSynthesis_def, finsuppFractionalSynthesis_zero_order, Finsupp.sum,
    Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, hterm k]

/-- **Main real-valued lattice non-uniqueness theorem**: for every almost everywhere real-valued
window `g ∈ L²(ℝ, ℝ)` and every invertible real matrix `L ∈ GL₂(ℝ)` whose two rows are each
`ℚ`-linearly dependent, there exist two almost everywhere real-valued signals `f₁, f₂ ∈ L²(ℝ, ℝ)`
with `¬ Gabor.LpPhaseEquiv f₁ f₂` (hence `f₁ ≠ f₂` and `f₁ ≠ -f₂`) whose spectrograms with respect
to `g` agree pointwise and as image sets on `latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ)`. -/
theorem exists_realValued_same_spectrogram_of_row_rat_dep
    (g : Lp ℂ 2 (volume : Measure ℝ)) (hg : Gabor.IsRealValuedLp g)
    (L : GL (Fin 2) ℝ)
    (hrow0 : ¬ LinearIndependent ℚ
      ![(L : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (L : Matrix (Fin 2) (Fin 2) ℝ) 0 1])
    (hrow1 : ¬ LinearIndependent ℚ
      ![(L : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (L : Matrix (Fin 2) (Fin 2) ℝ) 1 1]) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ),
      Gabor.IsRealValuedLp f₁ ∧ Gabor.IsRealValuedLp f₂ ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ ∧ f₁ ≠ f₂ ∧ f₁ ≠ -f₂ ∧
      (∀ p ∈ latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ),
        ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖) ∧
      (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₁ p.1 p.2‖) ''
          latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ) =
        (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₂ p.1 p.2‖) ''
          latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ) := by
  by_cases hg0 : g = 0
  · subst hg0
    have hne : ¬ Gabor.LpPhaseEquiv (0 : Lp ℂ 2 (volume : Measure ℝ)) Gabor.gaussianWindowLp := by
      rw [Gabor.lpPhaseEquiv_iff]
      rintro ⟨θ, hθ⟩
      rcases smul_eq_zero.mp hθ.symm with hexp | hg_zero
      · exact Complex.exp_ne_zero _ hexp
      · exact Gabor.gaussianWindowLp_ne_zero hg_zero
    have hneq : (0 : Lp ℂ 2 (volume : Measure ℝ)) ≠ Gabor.gaussianWindowLp ∧
        (0 : Lp ℂ 2 (volume : Measure ℝ)) ≠ -Gabor.gaussianWindowLp := by
      simpa only [lpPhaseEquiv_iff_eq_or_eq_neg_of_isRealValuedLp Gabor.isRealValuedLp_zero
        Gabor.isRealValuedLp_gaussianWindowLp, not_or] using hne
    have hspec : ∀ p ∈ latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ),
        ‖Gabor.stft (0 : Lp ℂ 2 (volume : Measure ℝ)) 0 p.1 p.2‖ =
          ‖Gabor.stft (0 : Lp ℂ 2 (volume : Measure ℝ)) Gabor.gaussianWindowLp p.1 p.2‖ :=
      fun p _ ↦ by rw [Gabor.stft_zero_left, Gabor.stft_zero_left]
    exact ⟨0, Gabor.gaussianWindowLp, Gabor.isRealValuedLp_zero,
      Gabor.isRealValuedLp_gaussianWindowLp, hne, hneq.1, hneq.2, hspec,
      Set.image_congr hspec⟩
  · obtain ⟨α, β, hα, _hβ, hL_sub⟩ := exists_rectLattice_superset_of_row_rat_dep L hrow0 hrow1
    let s : ℝ := 1 / |α|
    have hs : 0 < s := div_pos zero_lt_one (abs_pos.mpr hα)
    let c : ℤ →₀ ℂ := twoPointNonCollinearFinsupp
    let f₁ : Lp ℂ 2 (volume : Measure ℝ) :=
      finsuppFractionalSynthesis s (Real.pi / 2) (Gabor.reflectLp g) c
    let f₂ : Lp ℂ 2 (volume : Measure ℝ) :=
      finsuppFractionalSynthesis s (Real.pi / 2) (Gabor.reflectLp g) (conjFinsupp c)
    have hFu_real : Gabor.IsRealValuedLp
        (Lp.fourierTransformₗᵢ ℝ ℂ (Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.reflectLp g))) := by
      rw [Gabor.fourierTransform_fourierTransform_eq_reflectLp, Gabor.reflectLp_reflectLp]
      exact hg
    have hf₁_real : Gabor.IsRealValuedLp f₁ := by
      dsimp only [f₁]
      rw [finsuppFractionalSynthesis_pi_div_two_eq, Gabor.isRealValuedLp_reflectLp_iff]
      exact isRealValuedLp_fourier_of_hermitian_finsupp s hFu_real
        twoPointNonCollinearFinsupp_isHermitianL2Seq
    have hf₂_real : Gabor.IsRealValuedLp f₂ := by
      dsimp only [f₂]
      rw [finsuppFractionalSynthesis_pi_div_two_eq, Gabor.isRealValuedLp_reflectLp_iff]
      exact isRealValuedLp_fourier_of_hermitian_finsupp s hFu_real
        (isHermitianL2Seq_conjFinsupp_iff.mpr twoPointNonCollinearFinsupp_isHermitianL2Seq)
    have hrg : Gabor.reflectLp g ≠ 0 := fun h ↦
      hg0 (Gabor.reflectLp.injective (by simpa only [map_zero] using h))
    have hne : ¬ Gabor.LpPhaseEquiv f₁ f₂ :=
      not_lpPhaseEquiv_finsuppFractionalSynthesis hrg hs (Real.pi / 2)
        twoPointNonCollinearFinsupp_isNonCollinearL2Seq
    have hneq : f₁ ≠ f₂ ∧ f₁ ≠ -f₂ := by
      simpa only [lpPhaseEquiv_iff_eq_or_eq_neg_of_isRealValuedLp hf₁_real hf₂_real, not_or] using
        hne
    have hpar := (parallelLines_spectr_eq_finsupp g hs (Real.pi / 2) c).1
    have hsub_par : latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ) ⊆
        parallelLines (Real.pi / 2) (1 / s) := by
      have hα_eq : |α| = 1 / s := by simp [s]
      rw [← hα_eq]
      exact hL_sub.trans (rectLattice_subset_parallelLines_pi_div_two α β)
    have hspec : ∀ p ∈ latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ),
        ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖ :=
      fun p hp ↦ hpar p (hsub_par hp)
    exact ⟨f₁, f₂, hf₁_real, hf₂_real, hne, hneq.1, hneq.2, hspec, Set.image_congr hspec⟩

/-- Failure of real-valued sign retrieval on any lattice `L ∈ GL₂(ℝ)` with `ℚ`-linearly
dependent rows, for every real-valued window `g ∈ L²(ℝ, ℝ)`. -/
theorem not_isRealValuedSignRetrievalPair_of_row_rat_dep
    (g : Lp ℂ 2 (volume : Measure ℝ)) (hg : Gabor.IsRealValuedLp g)
    (L : GL (Fin 2) ℝ)
    (hrow0 : ¬ LinearIndependent ℚ
      ![(L : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (L : Matrix (Fin 2) (Fin 2) ℝ) 0 1])
    (hrow1 : ¬ LinearIndependent ℚ
      ![(L : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (L : Matrix (Fin 2) (Fin 2) ℝ) 1 1]) :
    ¬ IsRealValuedSignRetrievalPair g (latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro hpair
  rw [isRealValuedSignRetrievalPair_iff] at hpair
  obtain ⟨f₁, f₂, hf₁, hf₂, _, hne1, hne2, hspec, _⟩ :=
    exists_realValued_same_spectrogram_of_row_rat_dep g hg L hrow0 hrow1
  rcases hpair f₁ f₂ hf₁ hf₂ hspec with h1 | h2
  · exact hne1 h1
  · exact hne2 h2

/-- Real-valued lattice non-uniqueness for rational invertible matrices `M ∈ GL₂(ℚ)`. -/
theorem exists_realValued_same_spectrogram_gl2_rat
    (g : Lp ℂ 2 (volume : Measure ℝ)) (hg : Gabor.IsRealValuedLp g)
    (M : GL (Fin 2) ℚ) :
    let L : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) M
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ),
      Gabor.IsRealValuedLp f₁ ∧ Gabor.IsRealValuedLp f₂ ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ ∧ f₁ ≠ f₂ ∧ f₁ ≠ -f₂ ∧
      (∀ p ∈ latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ),
        ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖) ∧
      (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₁ p.1 p.2‖) ''
          latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ) =
        (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₂ p.1 p.2‖) ''
          latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro L
  have hrows := row_rat_dep_of_gl2_rat M
  exact exists_realValued_same_spectrogram_of_row_rat_dep g hg L hrows.1 hrows.2

/-- Failure of real-valued sign retrieval on any rational lattice `M ∈ GL₂(ℚ)` for every
real-valued window `g ∈ L²(ℝ, ℝ)`. -/
theorem not_isRealValuedSignRetrievalPair_gl2_rat
    (g : Lp ℂ 2 (volume : Measure ℝ)) (hg : Gabor.IsRealValuedLp g)
    (M : GL (Fin 2) ℚ) :
    let L : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) M
    ¬ IsRealValuedSignRetrievalPair g (latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro L
  have hrows := row_rat_dep_of_gl2_rat M
  exact not_isRealValuedSignRetrievalPair_of_row_rat_dep g hg L hrows.1 hrows.2

/-- Real-valued lattice non-uniqueness on any non-degenerate rectangular lattice
`rectLattice α β` (`α ≠ 0`, `β ≠ 0`) for every real-valued window `g ∈ L²(ℝ, ℝ)`. -/
theorem exists_realValued_same_spectrogram_rectLattice
    (g : Lp ℂ 2 (volume : Measure ℝ)) (hg : Gabor.IsRealValuedLp g)
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ∃ f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ),
      Gabor.IsRealValuedLp f₁ ∧ Gabor.IsRealValuedLp f₂ ∧
      ¬ Gabor.LpPhaseEquiv f₁ f₂ ∧ f₁ ≠ f₂ ∧ f₁ ≠ -f₂ ∧
      (∀ p ∈ rectLattice α β,
        ‖Gabor.stft g f₁ p.1 p.2‖ = ‖Gabor.stft g f₂ p.1 p.2‖) ∧
      (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₁ p.1 p.2‖) '' rectLattice α β =
        (fun p : ℝ × ℝ ↦ ‖Gabor.stft g f₂ p.1 p.2‖) '' rectLattice α β := by
  let L : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![α, β])
      (by simpa [Matrix.det_fin_two] using mul_ne_zero hα hβ)
  have hdiag := exists_rectLattice_superset_of_diag_gl2 hα hβ
  have hrect : rectLattice α β = latticeSet (L : Matrix (Fin 2) (Fin 2) ℝ) :=
    rectLattice_eq_latticeSet_diag α β
  rw [hrect]
  exact exists_realValued_same_spectrogram_of_row_rat_dep g hg L hdiag.1 hdiag.2.1

/-- Failure of real-valued sign retrieval on any non-degenerate rectangular lattice
`rectLattice α β` (`α ≠ 0`, `β ≠ 0`) for every real-valued window `g ∈ L²(ℝ, ℝ)`. -/
theorem not_isRealValuedSignRetrievalPair_rectLattice
    (g : Lp ℂ 2 (volume : Measure ℝ)) (hg : Gabor.IsRealValuedLp g)
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    ¬ IsRealValuedSignRetrievalPair g (rectLattice α β) := by
  intro hpair
  rw [isRealValuedSignRetrievalPair_iff] at hpair
  obtain ⟨f₁, f₂, hf₁, hf₂, _, hne1, hne2, hspec, _⟩ :=
    exists_realValued_same_spectrogram_rectLattice g hg hα hβ
  rcases hpair f₁ f₂ hf₁ hf₂ hspec with h1 | h2
  · exact hne1 h1
  · exact hne2 h2

/-- Global phase equivalence is reflexive on `L²(ℝ, ℂ)`, so `¬ Gabor.LpPhaseEquiv f₁ f₁` never
holds for any `f₁ ∈ L²(ℝ, ℂ)`. -/
theorem not_not_lpPhaseEquiv_self (f₁ : Lp ℂ 2 (volume : Measure ℝ)) :
    ¬ ¬ Gabor.LpPhaseEquiv f₁ f₁ :=
  not_not.mpr (Gabor.lpPhaseEquiv_refl f₁)

/-- Concrete real-valued witness showing `Gabor.IsRealValuedLp Gabor.gaussianWindowLp` and
`¬ ¬ Gabor.LpPhaseEquiv Gabor.gaussianWindowLp Gabor.gaussianWindowLp`. -/
theorem not_not_lpPhaseEquiv_gaussianWindowLp :
    Gabor.IsRealValuedLp Gabor.gaussianWindowLp ∧
      ¬ ¬ Gabor.LpPhaseEquiv Gabor.gaussianWindowLp Gabor.gaussianWindowLp :=
  ⟨Gabor.isRealValuedLp_gaussianWindowLp, not_not_lpPhaseEquiv_self Gabor.gaussianWindowLp⟩

/-! ### 3. Alaifari–Wellershoff Gaussian `cosh`/`sinh` example (Section 4.1) -/

/-- Unnormalized centered Gaussian `φ(t) = exp (-π t²)`. -/
def unnormalizedGaussian (t : ℝ) : ℂ :=
  Complex.exp (-(Real.pi * (t : ℂ) ^ 2))

/-- Definitional unfolding of `unnormalizedGaussian`. -/
theorem unnormalizedGaussian_def (t : ℝ) :
    unnormalizedGaussian t = Complex.exp (-(Real.pi * (t : ℂ) ^ 2)) := by rfl

/-- Pointwise evaluation of `unnormalizedGaussian`. -/
@[simp, grind =]
theorem unnormalizedGaussian_apply (t : ℝ) :
    unnormalizedGaussian t = Complex.exp (-(Real.pi * (t : ℂ) ^ 2)) := by rfl

/-- `unnormalizedGaussian` is the `2^{-1/4}` scalar multiple of `Gabor.gaussianWindow`. -/
theorem unnormalizedGaussian_eq_smul_gaussianWindow :
    unnormalizedGaussian =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ • Gabor.gaussianWindow := by
  funext t
  have h2_ne : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _).ne'
  simp only [Pi.smul_apply, smul_eq_mul, unnormalizedGaussian_apply, Gabor.gaussianWindow_apply]
  rw [← mul_assoc, inv_mul_cancel₀ h2_ne, one_mul]
  congr 1
  push_cast
  ring

/-- The unnormalized Gaussian `φ(t) = exp (-π t²)` belongs to `L²(ℝ, ℂ)`. -/
theorem memLp_two_unnormalizedGaussian :
    MemLp unnormalizedGaussian 2 (volume : Measure ℝ) := by
  rw [unnormalizedGaussian_eq_smul_gaussianWindow]
  exact Gabor.memLp_two_gaussianWindow.const_smul _

/-- The unnormalized Gaussian `φ(t) = exp (-π t²)` as an element of `L²(ℝ, ℂ)`. -/
def unnormalizedGaussianLp : Lp ℂ 2 (volume : Measure ℝ) :=
  memLp_two_unnormalizedGaussian.toLp unnormalizedGaussian

/-- Definitional unfolding of `unnormalizedGaussianLp`. -/
theorem unnormalizedGaussianLp_def :
    unnormalizedGaussianLp = memLp_two_unnormalizedGaussian.toLp unnormalizedGaussian := by rfl

/-- Almost-everywhere representative of `unnormalizedGaussianLp`. -/
theorem coeFn_unnormalizedGaussianLp :
    (⇑unnormalizedGaussianLp : ℝ → ℂ) =ᵐ[volume] unnormalizedGaussian :=
  memLp_two_unnormalizedGaussian.coeFn_toLp

/-- `unnormalizedGaussianLp` equals `2^{-1/4} • Gabor.gaussianWindowLp` in `L²(ℝ, ℂ)`. -/
theorem unnormalizedGaussianLp_eq_smul_gaussianWindowLp :
    unnormalizedGaussianLp =
      (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ • Gabor.gaussianWindowLp := by
  apply Lp.ext
  filter_upwards [coeFn_unnormalizedGaussianLp,
    Lp.coeFn_smul ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹) Gabor.gaussianWindowLp,
    Gabor.coeFn_gaussianWindowLp] with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3,
    congrFun unnormalizedGaussian_eq_smul_gaussianWindow t, Pi.smul_apply, smul_eq_mul]

/-- `unnormalizedGaussianLp` is nonzero in `L²(ℝ, ℂ)`. -/
theorem unnormalizedGaussianLp_ne_zero : unnormalizedGaussianLp ≠ 0 := by
  have h2_ne : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _).ne')
  rw [unnormalizedGaussianLp_eq_smul_gaussianWindowLp]
  exact smul_ne_zero h2_ne Gabor.gaussianWindowLp_ne_zero

/-- `unnormalizedGaussianLp` is fixed by spatial reflection `Gabor.reflectLp`. -/
theorem reflectLp_unnormalizedGaussianLp :
    Gabor.reflectLp unnormalizedGaussianLp = unnormalizedGaussianLp := by
  rw [unnormalizedGaussianLp_eq_smul_gaussianWindowLp, map_smul,
    Gabor.reflectLp_gaussianWindowLp]

/-- `unnormalizedGaussianLp` is fixed by the `L²` Fourier transform. -/
theorem fourierTransform_unnormalizedGaussianLp :
    Lp.fourierTransformₗᵢ ℝ ℂ unnormalizedGaussianLp = unnormalizedGaussianLp := by
  rw [unnormalizedGaussianLp_eq_smul_gaussianWindowLp, map_smul,
    ← Gabor.fractionalFourier_pi_div_two, Gabor.fractionalFourier_gaussianWindowLp]

/-- `unnormalizedGaussianLp` is almost everywhere real-valued. -/
theorem isRealValuedLp_unnormalizedGaussianLp :
    Gabor.IsRealValuedLp unnormalizedGaussianLp := by
  rw [unnormalizedGaussianLp_eq_smul_gaussianWindowLp, ← Complex.ofReal_inv]
  exact Gabor.isRealValuedLp_gaussianWindowLp.smul_ofReal _

/-- Alaifari–Wellershoff two-point coefficient sequence `c : ℤ →₀ ℂ` supported on `{-1, 1}` with
`c (-1) = ((1 - i) / 2) * exp (π / (4 β²))` and `c 1 = ((1 + i) / 2) * exp (π / (4 β²))`. -/
def alaifariCoeff (β : ℝ) : ℤ →₀ ℂ :=
  Finsupp.single (-1 : ℤ)
      ((1 - Complex.I) / 2 * Complex.exp ((Real.pi / (4 * β ^ 2) : ℝ) : ℂ)) +
    Finsupp.single (1 : ℤ)
      ((1 + Complex.I) / 2 * Complex.exp ((Real.pi / (4 * β ^ 2) : ℝ) : ℂ))

/-- Definitional unfolding of `alaifariCoeff`. -/
theorem alaifariCoeff_def (β : ℝ) :
    alaifariCoeff β =
      Finsupp.single (-1 : ℤ)
          ((1 - Complex.I) / 2 * Complex.exp ((Real.pi / (4 * β ^ 2) : ℝ) : ℂ)) +
        Finsupp.single (1 : ℤ)
          ((1 + Complex.I) / 2 * Complex.exp ((Real.pi / (4 * β ^ 2) : ℝ) : ℂ)) := by rfl

/-- Coordinate evaluation of `alaifariCoeff`. -/
@[simp, grind =]
theorem alaifariCoeff_apply (β : ℝ) (k : ℤ) :
    alaifariCoeff β k =
      (if k = -1 then
        (1 - Complex.I) / 2 * Complex.exp ((Real.pi : ℂ) / (4 * (β : ℂ) ^ 2)) else 0) +
      (if k = 1 then
        (1 + Complex.I) / 2 * Complex.exp ((Real.pi : ℂ) / (4 * (β : ℂ) ^ 2)) else 0) := by
  simp only [alaifariCoeff_def, Finsupp.add_apply, Finsupp.single_apply, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
  congr 1 <;> split_ifs <;> simp_all

/-- `alaifariCoeff β` is a positive real scalar multiple of `twoPointNonCollinearFinsupp`. -/
theorem alaifariCoeff_eq_smul_twoPointNonCollinearFinsupp (β : ℝ) :
    alaifariCoeff β =
      (2⁻¹ * Real.exp (Real.pi / (4 * β ^ 2)) : ℝ) • twoPointNonCollinearFinsupp := by
  ext k
  simp only [alaifariCoeff_apply, Finsupp.coe_smul, Pi.smul_apply, Complex.real_smul,
    twoPointNonCollinearFinsupp_apply, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_ofNat, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_pow]
  split_ifs <;> ring

/-- `alaifariCoeff β` belongs to the non-collinear space `ℓ²_O(ℤ)`. -/
theorem alaifariCoeff_isNonCollinearL2Seq (β : ℝ) :
    IsNonCollinearL2Seq (alaifariCoeff β) := by
  rw [alaifariCoeff_eq_smul_twoPointNonCollinearFinsupp]
  simpa only [Finsupp.coe_smul] using
    twoPointNonCollinearFinsupp_isNonCollinearL2Seq.smul_pos (by positivity)

/-- `alaifariCoeff β` belongs to the Hermitian subspace `ℓ²_H(ℤ)`. -/
theorem alaifariCoeff_isHermitianL2Seq (β : ℝ) :
    IsHermitianL2Seq (alaifariCoeff β) := by
  rw [alaifariCoeff_eq_smul_twoPointNonCollinearFinsupp]
  simpa only [Finsupp.coe_smul] using
    twoPointNonCollinearFinsupp_isHermitianL2Seq.smul_real _

/-- First Alaifari–Wellershoff signal
`f₁(t) = exp (-π t²) (cosh (π t / β) + i sinh (π t / β))`. -/
def alaifariF1 (β t : ℝ) : ℂ :=
  unnormalizedGaussian t *
    (Complex.cosh ((Real.pi * t / β : ℝ) : ℂ) +
      Complex.I * Complex.sinh ((Real.pi * t / β : ℝ) : ℂ))

/-- Definitional unfolding of `alaifariF1`. -/
theorem alaifariF1_def (β t : ℝ) :
    alaifariF1 β t =
      unnormalizedGaussian t *
        (Complex.cosh ((Real.pi * t / β : ℝ) : ℂ) +
          Complex.I * Complex.sinh ((Real.pi * t / β : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `alaifariF1`. -/
@[simp, grind =]
theorem alaifariF1_apply (β t : ℝ) :
    alaifariF1 β t =
      Complex.exp (-(Real.pi * (t : ℂ) ^ 2)) *
        (Complex.cosh ((Real.pi : ℂ) * (t : ℂ) / (β : ℂ)) +
          Complex.I * Complex.sinh ((Real.pi : ℂ) * (t : ℂ) / (β : ℂ))) := by
  simp only [alaifariF1_def, unnormalizedGaussian_apply, Complex.ofReal_div, Complex.ofReal_mul]

/-- Second Alaifari–Wellershoff signal
`f₂(t) = exp (-π t²) (cosh (π t / β) - i sinh (π t / β))`. -/
def alaifariF2 (β t : ℝ) : ℂ :=
  unnormalizedGaussian t *
    (Complex.cosh ((Real.pi * t / β : ℝ) : ℂ) -
      Complex.I * Complex.sinh ((Real.pi * t / β : ℝ) : ℂ))

/-- Definitional unfolding of `alaifariF2`. -/
theorem alaifariF2_def (β t : ℝ) :
    alaifariF2 β t =
      unnormalizedGaussian t *
        (Complex.cosh ((Real.pi * t / β : ℝ) : ℂ) -
          Complex.I * Complex.sinh ((Real.pi * t / β : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `alaifariF2`. -/
@[simp, grind =]
theorem alaifariF2_apply (β t : ℝ) :
    alaifariF2 β t =
      Complex.exp (-(Real.pi * (t : ℂ) ^ 2)) *
        (Complex.cosh ((Real.pi : ℂ) * (t : ℂ) / (β : ℂ)) -
          Complex.I * Complex.sinh ((Real.pi : ℂ) * (t : ℂ) / (β : ℂ))) := by
  simp only [alaifariF2_def, unnormalizedGaussian_apply, Complex.ofReal_div, Complex.ofReal_mul]

private lemma alaifari_exp_neg {β : ℝ} (hβ : β ≠ 0) (t : ℝ) :
    Complex.exp ((Real.pi / (4 * β ^ 2) : ℝ) : ℂ) *
        Gabor.translateFun (-(1 / (2 * β))) unnormalizedGaussian t =
      unnormalizedGaussian t * Complex.exp (-((Real.pi * t / β : ℝ) : ℂ)) := by
  simp only [Gabor.translateFun_apply, unnormalizedGaussian_apply, ← Complex.exp_add]
  congr 1
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  push_cast
  field_simp [hβc]
  ring

private lemma alaifari_exp_pos {β : ℝ} (hβ : β ≠ 0) (t : ℝ) :
    Complex.exp ((Real.pi / (4 * β ^ 2) : ℝ) : ℂ) *
        Gabor.translateFun (1 / (2 * β)) unnormalizedGaussian t =
      unnormalizedGaussian t * Complex.exp ((Real.pi * t / β : ℝ) : ℂ) := by
  simp only [Gabor.translateFun_apply, unnormalizedGaussian_apply, ← Complex.exp_add]
  congr 1
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  push_cast
  field_simp [hβc]
  ring

private lemma conjFinsupp_alaifariCoeff_neg_one (β : ℝ) :
    conjFinsupp (alaifariCoeff β) (-1) =
      (1 + Complex.I) / 2 * Complex.exp ((Real.pi / (4 * β ^ 2) : ℝ) : ℂ) := by
  rw [conjFinsupp_apply, alaifariCoeff_apply]
  simp only [↓reduceIte, show (-1 : ℤ) ≠ 1 by omega, add_zero, star_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_exp, Complex.star_def, Complex.conj_ofReal, map_div₀, map_sub, map_one,
    Complex.conj_I, sub_neg_eq_add, mul_comm]

private lemma conjFinsupp_alaifariCoeff_one (β : ℝ) :
    conjFinsupp (alaifariCoeff β) 1 =
      (1 - Complex.I) / 2 * Complex.exp ((Real.pi / (4 * β ^ 2) : ℝ) : ℂ) := by
  rw [conjFinsupp_apply, alaifariCoeff_apply]
  simp only [show (1 : ℤ) ≠ -1 by omega, ↓reduceIte, zero_add, star_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_exp, Complex.star_def, Complex.conj_ofReal, map_div₀, map_add, map_one,
    Complex.conj_I, ← sub_eq_add_neg, mul_comm]

/-- Pointwise two-translate identity for `alaifariF1` (`β ≠ 0`). -/
theorem alaifariF1_eq_translateFun {β : ℝ} (hβ : β ≠ 0) (t : ℝ) :
    alaifariF1 β t =
      alaifariCoeff β (-1) *
          Gabor.translateFun (-(1 / (2 * β))) unnormalizedGaussian t +
        alaifariCoeff β 1 *
          Gabor.translateFun (1 / (2 * β)) unnormalizedGaussian t := by
  have hc_neg : alaifariCoeff β (-1) =
      (1 - Complex.I) / 2 * Complex.exp ((Real.pi / (4 * β ^ 2) : ℝ) : ℂ) := by
    simp [alaifariCoeff_apply]
  have hc_pos : alaifariCoeff β 1 =
      (1 + Complex.I) / 2 * Complex.exp ((Real.pi / (4 * β ^ 2) : ℝ) : ℂ) := by
    simp [alaifariCoeff_apply]
  rw [hc_neg, hc_pos, mul_assoc, mul_assoc, alaifari_exp_neg hβ t, alaifari_exp_pos hβ t,
    alaifariF1_def, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Real.cosh_eq, Real.sinh_eq]
  push_cast
  ring

/-- Pointwise two-translate identity for `alaifariF2` (`β ≠ 0`) with conjugate coefficients
`conjFinsupp (alaifariCoeff β)`. -/
theorem alaifariF2_eq_translateFun {β : ℝ} (hβ : β ≠ 0) (t : ℝ) :
    alaifariF2 β t =
      conjFinsupp (alaifariCoeff β) (-1) *
          Gabor.translateFun (-(1 / (2 * β))) unnormalizedGaussian t +
        conjFinsupp (alaifariCoeff β) 1 *
          Gabor.translateFun (1 / (2 * β)) unnormalizedGaussian t := by
  rw [conjFinsupp_alaifariCoeff_neg_one, conjFinsupp_alaifariCoeff_one, mul_assoc, mul_assoc,
    alaifari_exp_neg hβ t, alaifari_exp_pos hβ t, alaifariF2_def, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Real.cosh_eq, Real.sinh_eq]
  push_cast
  ring

private lemma finsuppFractionalSynthesis_zero_twoPoint (s : ℝ)
    (u : Lp ℂ 2 (volume : Measure ℝ)) (c : ℤ →₀ ℂ)
    (hsupp : c.support ⊆ ({-1, 1} : Finset ℤ)) :
    finsuppFractionalSynthesis s 0 u c =
      c (-1) • Gabor.translateLp (-s) u + c 1 • Gabor.translateLp s u := by
  rw [finsuppFractionalSynthesis_zero_order, Finsupp.sum]
  rw [Finset.sum_subset hsupp (fun k _ hk ↦ by
    rw [Finsupp.notMem_support_iff.mp hk, zero_smul])]
  rw [Finset.sum_pair (by omega)]
  simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]

private lemma alaifariCoeff_support_subset (β : ℝ) :
    (alaifariCoeff β).support ⊆ ({-1, 1} : Finset ℤ) := by
  intro k hk
  rw [Finsupp.mem_support_iff] at hk
  by_contra hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  apply hk
  simp [alaifariCoeff_apply, hnot.1, hnot.2]

private lemma conjFinsupp_alaifariCoeff_support_subset (β : ℝ) :
    (conjFinsupp (alaifariCoeff β)).support ⊆ ({-1, 1} : Finset ℤ) := by
  intro k hk
  rw [Finsupp.mem_support_iff, conjFinsupp_apply, star_ne_zero] at hk
  exact alaifariCoeff_support_subset β (Finsupp.mem_support_iff.mpr hk)

private lemma coeFn_finsupp_twoPoint_zero (s : ℝ) (c : ℤ →₀ ℂ)
    (hsupp : c.support ⊆ ({-1, 1} : Finset ℤ)) :
    (⇑(finsuppFractionalSynthesis s 0 unnormalizedGaussianLp c) : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦
        c (-1) * Gabor.translateFun (-s) unnormalizedGaussian t +
          c 1 * Gabor.translateFun s unnormalizedGaussian t := by
  rw [finsuppFractionalSynthesis_zero_twoPoint s unnormalizedGaussianLp c hsupp]
  filter_upwards [Lp.coeFn_add (c (-1) • Gabor.translateLp (-s) unnormalizedGaussianLp)
      (c 1 • Gabor.translateLp s unnormalizedGaussianLp),
    Lp.coeFn_smul (c (-1)) (Gabor.translateLp (-s) unnormalizedGaussianLp),
    Lp.coeFn_smul (c 1) (Gabor.translateLp s unnormalizedGaussianLp),
    Gabor.coeFn_translateLp_toLp (-s) memLp_two_unnormalizedGaussian,
    Gabor.coeFn_translateLp_toLp s memLp_two_unnormalizedGaussian] with t hadd hs1 hs2 ht1 ht2
  rw [← unnormalizedGaussianLp_def] at ht1 ht2
  rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ht1, ht2]

private lemma coeFn_finsupp_alaifariF1 {β : ℝ} (hβ : β ≠ 0) :
    (⇑(finsuppFractionalSynthesis (1 / (2 * β)) 0 unnormalizedGaussianLp
        (alaifariCoeff β)) : ℝ → ℂ) =ᵐ[volume] alaifariF1 β :=
  (coeFn_finsupp_twoPoint_zero (1 / (2 * β)) (alaifariCoeff β)
    (alaifariCoeff_support_subset β)).trans (.of_forall fun t ↦
      (alaifariF1_eq_translateFun hβ t).symm)

private lemma coeFn_finsupp_alaifariF2 {β : ℝ} (hβ : β ≠ 0) :
    (⇑(finsuppFractionalSynthesis (1 / (2 * β)) 0 unnormalizedGaussianLp
        (conjFinsupp (alaifariCoeff β))) : ℝ → ℂ) =ᵐ[volume] alaifariF2 β :=
  (coeFn_finsupp_twoPoint_zero (1 / (2 * β)) (conjFinsupp (alaifariCoeff β))
    (conjFinsupp_alaifariCoeff_support_subset β)).trans (.of_forall fun t ↦
      (alaifariF2_eq_translateFun hβ t).symm)

/-- `alaifariF1 β` belongs to `L²(ℝ, ℂ)` for every `β ≠ 0`. -/
theorem memLp_two_alaifariF1 {β : ℝ} (hβ : β ≠ 0) :
    MemLp (alaifariF1 β) 2 (volume : Measure ℝ) :=
  (Lp.memLp _).ae_eq (coeFn_finsupp_alaifariF1 hβ)

/-- `alaifariF2 β` belongs to `L²(ℝ, ℂ)` for every `β ≠ 0`. -/
theorem memLp_two_alaifariF2 {β : ℝ} (hβ : β ≠ 0) :
    MemLp (alaifariF2 β) 2 (volume : Measure ℝ) :=
  (Lp.memLp _).ae_eq (coeFn_finsupp_alaifariF2 hβ)

/-- First Alaifari–Wellershoff signal `alaifariF1 β` as an element of `L²(ℝ, ℂ)` (`β ≠ 0`). -/
def alaifariF1Lp {β : ℝ} (hβ : β ≠ 0) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_alaifariF1 hβ).toLp (alaifariF1 β)

/-- Definitional unfolding of `alaifariF1Lp`. -/
theorem alaifariF1Lp_def {β : ℝ} (hβ : β ≠ 0) :
    alaifariF1Lp hβ = (memLp_two_alaifariF1 hβ).toLp (alaifariF1 β) := by rfl

/-- Almost-everywhere representative of `alaifariF1Lp`. -/
theorem coeFn_alaifariF1Lp {β : ℝ} (hβ : β ≠ 0) :
    (⇑(alaifariF1Lp hβ) : ℝ → ℂ) =ᵐ[volume] alaifariF1 β :=
  (memLp_two_alaifariF1 hβ).coeFn_toLp

/-- Second Alaifari–Wellershoff signal `alaifariF2 β` as an element of `L²(ℝ, ℂ)` (`β ≠ 0`). -/
def alaifariF2Lp {β : ℝ} (hβ : β ≠ 0) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_two_alaifariF2 hβ).toLp (alaifariF2 β)

/-- Definitional unfolding of `alaifariF2Lp`. -/
theorem alaifariF2Lp_def {β : ℝ} (hβ : β ≠ 0) :
    alaifariF2Lp hβ = (memLp_two_alaifariF2 hβ).toLp (alaifariF2 β) := by rfl

/-- Almost-everywhere representative of `alaifariF2Lp`. -/
theorem coeFn_alaifariF2Lp {β : ℝ} (hβ : β ≠ 0) :
    (⇑(alaifariF2Lp hβ) : ℝ → ℂ) =ᵐ[volume] alaifariF2 β :=
  (memLp_two_alaifariF2 hβ).coeFn_toLp

/-- Exact `L²` synthesis identity for `alaifariF1Lp hβ`. -/
theorem alaifariF1Lp_eq_finsuppFractionalSynthesis {β : ℝ} (hβ : β ≠ 0) :
    alaifariF1Lp hβ =
      finsuppFractionalSynthesis (1 / (2 * β)) 0 unnormalizedGaussianLp (alaifariCoeff β) :=
  Lp.ext ((coeFn_alaifariF1Lp hβ).trans (coeFn_finsupp_alaifariF1 hβ).symm)

/-- Exact `L²` synthesis identity for `alaifariF2Lp hβ`. -/
theorem alaifariF2Lp_eq_finsuppFractionalSynthesis {β : ℝ} (hβ : β ≠ 0) :
    alaifariF2Lp hβ =
      finsuppFractionalSynthesis (1 / (2 * β)) 0 unnormalizedGaussianLp
        (conjFinsupp (alaifariCoeff β)) :=
  Lp.ext ((coeFn_alaifariF2Lp hβ).trans (coeFn_finsupp_alaifariF2 hβ).symm)

/-- For every `s : ℝ`, `unnormalizedGaussianLp` and `Gabor.gaussianWindowLp` generate the same
shift-invariant subspace `Gabor.shiftInvariantSubspaceLp s`. -/
theorem shiftInvariantSubspaceLp_unnormalizedGaussianLp_eq (s : ℝ) :
    Gabor.shiftInvariantSubspaceLp s unnormalizedGaussianLp =
      Gabor.shiftInvariantSubspaceLp s Gabor.gaussianWindowLp := by
  let κ : ℂ := (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹
  have hκ_ne : κ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos zero_lt_two _).ne')
  have hspan_eq :
      Submodule.span ℂ (Set.range fun k : ℤ ↦ Gabor.translateLp (s * k) unnormalizedGaussianLp) =
        Submodule.span ℂ
          (Set.range fun k : ℤ ↦ Gabor.translateLp (s * k) Gabor.gaussianWindowLp) := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [unnormalizedGaussianLp_eq_smul_gaussianWindowLp, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      dsimp only
      have hgw : Gabor.gaussianWindowLp = κ⁻¹ • unnormalizedGaussianLp := by
        rw [unnormalizedGaussianLp_eq_smul_gaussianWindowLp, smul_smul, inv_mul_cancel₀ hκ_ne,
          one_smul]
      rw [hgw, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  rw [Gabor.shiftInvariantSubspaceLp_def, Gabor.shiftInvariantSubspaceLp_def, hspan_eq]

/-- `alaifariF1Lp hβ` belongs to `shiftInvariantSubspaceLp (1 / (2 * β)) unnormalizedGaussianLp`. -/
theorem alaifariF1Lp_mem_shiftInvariantSubspaceLp {β : ℝ} (hβ : β ≠ 0) :
    alaifariF1Lp hβ ∈ Gabor.shiftInvariantSubspaceLp (1 / (2 * β)) unnormalizedGaussianLp := by
  rw [alaifariF1Lp_eq_finsuppFractionalSynthesis]
  exact finsuppFractionalSynthesis_zero_order_mem_subspace (1 / (2 * β)) unnormalizedGaussianLp
    (alaifariCoeff β)

/-- `alaifariF2Lp hβ` belongs to `shiftInvariantSubspaceLp (1 / (2 * β)) unnormalizedGaussianLp`. -/
theorem alaifariF2Lp_mem_shiftInvariantSubspaceLp {β : ℝ} (hβ : β ≠ 0) :
    alaifariF2Lp hβ ∈ Gabor.shiftInvariantSubspaceLp (1 / (2 * β)) unnormalizedGaussianLp := by
  rw [alaifariF2Lp_eq_finsuppFractionalSynthesis]
  exact finsuppFractionalSynthesis_zero_order_mem_subspace (1 / (2 * β)) unnormalizedGaussianLp
    (conjFinsupp (alaifariCoeff β))

/-- `alaifariF1Lp hβ` belongs to `shiftInvariantSubspaceLp (1 / (2 * β)) gaussianWindowLp`. -/
theorem alaifariF1Lp_mem_gaussianWindow_subspace {β : ℝ} (hβ : β ≠ 0) :
    alaifariF1Lp hβ ∈ Gabor.shiftInvariantSubspaceLp (1 / (2 * β)) Gabor.gaussianWindowLp := by
  rw [← shiftInvariantSubspaceLp_unnormalizedGaussianLp_eq]
  exact alaifariF1Lp_mem_shiftInvariantSubspaceLp hβ

/-- `alaifariF2Lp hβ` belongs to `shiftInvariantSubspaceLp (1 / (2 * β)) gaussianWindowLp`. -/
theorem alaifariF2Lp_mem_gaussianWindow_subspace {β : ℝ} (hβ : β ≠ 0) :
    alaifariF2Lp hβ ∈ Gabor.shiftInvariantSubspaceLp (1 / (2 * β)) Gabor.gaussianWindowLp := by
  rw [← shiftInvariantSubspaceLp_unnormalizedGaussianLp_eq]
  exact alaifariF2Lp_mem_shiftInvariantSubspaceLp hβ

/-- The Alaifari–Wellershoff pair `alaifariF1Lp hβ` and `alaifariF2Lp hβ` are not globally
phase-equivalent for any `β ≠ 0`. -/
theorem not_lpPhaseEquiv_alaifari {β : ℝ} (hβ : β ≠ 0) :
    ¬ Gabor.LpPhaseEquiv (alaifariF1Lp hβ) (alaifariF2Lp hβ) := by
  rw [alaifariF1Lp_eq_finsuppFractionalSynthesis, alaifariF2Lp_eq_finsuppFractionalSynthesis]
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · let s' : ℝ := 1 / (2 * (-β))
    have hs' : 0 < s' := by
      dsimp only [s']
      have : 0 < -β := neg_pos.mpr hneg
      positivity
    let c' : ℤ →₀ ℂ := conjFinsupp (alaifariCoeff β)
    have hconj_swap_neg : c' (-1) = alaifariCoeff β 1 := by
      dsimp only [c']
      rw [conjFinsupp_alaifariCoeff_neg_one]
      simp [alaifariCoeff_apply]
    have hconj_swap_pos : c' 1 = alaifariCoeff β (-1) := by
      dsimp only [c']
      rw [conjFinsupp_alaifariCoeff_one]
      simp [alaifariCoeff_apply]
    have hs'_eq : s' = -(1 / (2 * β)) := by
      dsimp only [s']
      field_simp [hβ]
    have hf1_eq :
        finsuppFractionalSynthesis (1 / (2 * β)) 0 unnormalizedGaussianLp (alaifariCoeff β) =
          finsuppFractionalSynthesis s' 0 unnormalizedGaussianLp c' := by
      rw [finsuppFractionalSynthesis_zero_twoPoint _ _ _ (alaifariCoeff_support_subset β),
        finsuppFractionalSynthesis_zero_twoPoint _ _ _ (conjFinsupp_alaifariCoeff_support_subset β),
        hconj_swap_neg, hconj_swap_pos, hs'_eq, neg_neg, add_comm]
    have hf2_eq :
        finsuppFractionalSynthesis (1 / (2 * β)) 0 unnormalizedGaussianLp
            (conjFinsupp (alaifariCoeff β)) =
          finsuppFractionalSynthesis s' 0 unnormalizedGaussianLp (conjFinsupp c') := by
      rw [finsuppFractionalSynthesis_zero_twoPoint _ _ _
          (conjFinsupp_alaifariCoeff_support_subset β),
        finsuppFractionalSynthesis_zero_twoPoint _ _ _
          (by simpa only [c', conjFinsupp_conjFinsupp] using alaifariCoeff_support_subset β),
        show conjFinsupp c' = alaifariCoeff β from conjFinsupp_conjFinsupp _,
        show c' (-1) = alaifariCoeff β 1 from hconj_swap_neg,
        show c' 1 = alaifariCoeff β (-1) from hconj_swap_pos,
        hs'_eq, neg_neg, add_comm]
    rw [hf1_eq, hf2_eq]
    exact not_lpPhaseEquiv_finsuppFractionalSynthesis unnormalizedGaussianLp_ne_zero hs' 0
      (isNonCollinearL2Seq_conjFinsupp_iff.mpr (alaifariCoeff_isNonCollinearL2Seq β))
  · have hs : 0 < 1 / (2 * β) := by positivity
    exact not_lpPhaseEquiv_finsuppFractionalSynthesis unnormalizedGaussianLp_ne_zero hs 0
      (alaifariCoeff_isNonCollinearL2Seq β)

/-- Both Alaifari–Wellershoff signals `alaifariF1Lp hβ` and `alaifariF2Lp hβ` have almost
everywhere real-valued `L²` Fourier transforms. -/
theorem isRealValuedLp_fourier_alaifari {β : ℝ} (hβ : β ≠ 0) :
    Gabor.IsRealValuedLp (Lp.fourierTransformₗᵢ ℝ ℂ (alaifariF1Lp hβ)) ∧
      Gabor.IsRealValuedLp (Lp.fourierTransformₗᵢ ℝ ℂ (alaifariF2Lp hβ)) := by
  have hu : Gabor.IsRealValuedLp (Lp.fourierTransformₗᵢ ℝ ℂ unnormalizedGaussianLp) := by
    rw [fourierTransform_unnormalizedGaussianLp]
    exact isRealValuedLp_unnormalizedGaussianLp
  rw [alaifariF1Lp_eq_finsuppFractionalSynthesis, alaifariF2Lp_eq_finsuppFractionalSynthesis]
  exact ⟨isRealValuedLp_fourier_of_hermitian_finsupp (1 / (2 * β)) hu
      (alaifariCoeff_isHermitianL2Seq β),
    isRealValuedLp_fourier_of_hermitian_finsupp (1 / (2 * β)) hu
      (isHermitianL2Seq_conjFinsupp_iff.mpr (alaifariCoeff_isHermitianL2Seq β))⟩

private lemma star_inner_timeFreqShiftLp_translateLp_reflectLp
    (A : Lp ℂ 2 (volume : Measure ℝ)) (x ω τ : ℝ) :
    star ⟪Gabor.timeFreqShiftLp x ω A, Gabor.translateLp τ (Gabor.reflectLp A)⟫_ℂ =
      Complex.exp (2 * Real.pi * Complex.I * x * ω + 2 * Real.pi * Complex.I * τ * ω) *
        ⟪Gabor.timeFreqShiftLp x ω A, Gabor.translateLp τ (Gabor.reflectLp A)⟫_ℂ := by
  have hconj : star ⟪Gabor.timeFreqShiftLp x ω A, Gabor.translateLp τ (Gabor.reflectLp A)⟫_ℂ =
      ⟪Gabor.translateLp τ (Gabor.reflectLp A), Gabor.timeFreqShiftLp x ω A⟫_ℂ := by
    simpa only [starRingEnd_apply] using
      inner_conj_symm (𝕜 := ℂ) (Gabor.translateLp τ (Gabor.reflectLp A))
        (Gabor.timeFreqShiftLp x ω A)
  have hrefl1 : Gabor.reflectLp (Gabor.translateLp τ (Gabor.reflectLp A)) =
      Gabor.translateLp (-τ) A := by
    rw [Gabor.translateLp_reflectLp, Gabor.reflectLp_reflectLp]
  have hrefl2 : Gabor.reflectLp (Gabor.timeFreqShiftLp x ω A) =
      Gabor.timeFreqShiftLp (-x) (-ω) (Gabor.reflectLp A) := by
    have h := Gabor.timeFreqShiftLp_reflectLp (-x) (-ω) A
    simpa only [neg_neg] using h.symm
  have hmod2 : Gabor.modulateLp ω (Gabor.timeFreqShiftLp (-x) (-ω) (Gabor.reflectLp A)) =
      Gabor.translateLp (-x) (Gabor.reflectLp A) := by
    rw [Gabor.timeFreqShiftLp_apply, ← Gabor.modulateLp_add, add_neg_cancel, Gabor.modulateLp_zero]
  have htr1 : Gabor.translateLp (x + τ) (Gabor.modulateLp ω (Gabor.translateLp (-τ) A)) =
      Complex.exp (-2 * Real.pi * Complex.I * (x + τ) * ω) •
        Gabor.timeFreqShiftLp x ω A := by
    rw [Gabor.translateLp_modulateLp_comm, Gabor.timeFreqShiftLp_apply,
      Gabor.timeFreqShiftLp_apply, ← Gabor.translateLp_add, add_neg_cancel_right]
    push_cast
    rfl
  have htr2 : Gabor.translateLp (x + τ) (Gabor.translateLp (-x) (Gabor.reflectLp A)) =
      Gabor.translateLp τ (Gabor.reflectLp A) := by
    rw [← Gabor.translateLp_add, add_neg_cancel_comm]
  rw [hconj, ← Gabor.reflectLp.inner_map_map, hrefl1, hrefl2,
    ← (Gabor.modulateLp ω).inner_map_map, hmod2,
    ← (Gabor.translateLp (x + τ)).inner_map_map, htr1, htr2, inner_smul_left,
    starRingEnd_apply, Complex.star_def, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_add, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma exp_two_pi_I_alaifari_pos {β : ℝ} (hβ : β ≠ 0) (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (1 / (2 * β) : ℝ) * ((n : ℝ) * β : ℝ)) =
      (-1 : ℂ) ^ n := by
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((1 / (2 * β) : ℝ) : ℂ) *
      (((n : ℝ) * β : ℝ) : ℂ) = (n : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    field_simp [hβc]
  rw [hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma exp_two_pi_I_alaifari_neg {β : ℝ} (hβ : β ≠ 0) (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (-(1 / (2 * β)) : ℝ) * ((n : ℝ) * β : ℝ)) =
      (-1 : ℂ) ^ n := by
  have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((-(1 / (2 * β)) : ℝ) : ℂ) *
      (((n : ℝ) * β : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    field_simp [hβc]
  rw [hexp, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_neg, ← inv_zpow, inv_neg, inv_one]

/-- Exact spectrogram equality for the Alaifari–Wellershoff Gaussian pair on the parallel lines
`ℝ × β ℤ` (`∀ (x : ℝ) (n : ℤ)`). -/
theorem norm_stft_gaussianWindow_alaifari_eq {β : ℝ} (hβ : β ≠ 0) (x : ℝ) (n : ℤ) :
    ‖Gabor.stft Gabor.gaussianWindowLp (alaifariF1Lp hβ) x (n * β)‖ =
      ‖Gabor.stft Gabor.gaussianWindowLp (alaifariF2Lp hβ) x (n * β)‖ := by
  let g := Gabor.gaussianWindowLp
  let s : ℝ := 1 / (2 * β)
  let ω : ℝ := (n : ℝ) * β
  let c : ℤ →₀ ℂ := alaifariCoeff β
  let I_neg : ℂ := ⟪Gabor.timeFreqShiftLp x ω g, Gabor.translateLp (-s) unnormalizedGaussianLp⟫_ℂ
  let I_pos : ℂ := ⟪Gabor.timeFreqShiftLp x ω g, Gabor.translateLp s unnormalizedGaussianLp⟫_ℂ
  have hf1_eq : alaifariF1Lp hβ =
      c (-1) • Gabor.translateLp (-s) unnormalizedGaussianLp +
        c 1 • Gabor.translateLp s unnormalizedGaussianLp := by
    rw [alaifariF1Lp_eq_finsuppFractionalSynthesis]
    exact finsuppFractionalSynthesis_zero_twoPoint s unnormalizedGaussianLp c
      (alaifariCoeff_support_subset β)
  have hf2_eq : alaifariF2Lp hβ =
      star (c (-1)) • Gabor.translateLp (-s) unnormalizedGaussianLp +
        star (c 1) • Gabor.translateLp s unnormalizedGaussianLp := by
    rw [alaifariF2Lp_eq_finsuppFractionalSynthesis]
    simpa only [conjFinsupp_apply] using
      finsuppFractionalSynthesis_zero_twoPoint s unnormalizedGaussianLp (conjFinsupp c)
        (conjFinsupp_alaifariCoeff_support_subset β)
  have hstft1 : Gabor.stft g (alaifariF1Lp hβ) x ω = c (-1) * I_neg + c 1 * I_pos := by
    rw [hf1_eq, Gabor.stft_add_right, Gabor.stft_smul_right, Gabor.stft_smul_right,
      Gabor.stft_apply, Gabor.stft_apply]
  have hstft2 : Gabor.stft g (alaifariF2Lp hβ) x ω =
      star (c (-1)) * I_neg + star (c 1) * I_pos := by
    rw [hf2_eq, Gabor.stft_add_right, Gabor.stft_smul_right, Gabor.stft_smul_right,
      Gabor.stft_apply, Gabor.stft_apply]
  let κ : ℂ := (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ)⁻¹
  have hκ_star : star κ = κ := by
    simp only [κ, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have hstar_inner : ∀ τ : ℝ,
      star ⟪Gabor.timeFreqShiftLp x ω g, Gabor.translateLp τ unnormalizedGaussianLp⟫_ℂ =
        Complex.exp (2 * Real.pi * Complex.I * x * ω + 2 * Real.pi * Complex.I * τ * ω) *
          ⟪Gabor.timeFreqShiftLp x ω g, Gabor.translateLp τ unnormalizedGaussianLp⟫_ℂ := fun τ ↦ by
    have hun : unnormalizedGaussianLp = κ • Gabor.reflectLp g := by
      rw [unnormalizedGaussianLp_eq_smul_gaussianWindowLp, Gabor.reflectLp_gaussianWindowLp]
    rw [hun, map_smul, inner_smul_right, star_mul, hκ_star,
      star_inner_timeFreqShiftLp_translateLp_reflectLp g x ω τ]
    ring
  have hI_neg : star I_neg =
      (Complex.exp (2 * Real.pi * Complex.I * x * ω) * (-1 : ℂ) ^ n) * I_neg := by
    dsimp only [I_neg]
    rw [hstar_inner (-s), Complex.exp_add, show (-s : ℝ) = -(1 / (2 * β)) from rfl,
      exp_two_pi_I_alaifari_neg hβ n]
  have hI_pos : star I_pos =
      (Complex.exp (2 * Real.pi * Complex.I * x * ω) * (-1 : ℂ) ^ n) * I_pos := by
    dsimp only [I_pos]
    rw [hstar_inner s, Complex.exp_add, show s = 1 / (2 * β) from rfl,
      exp_two_pi_I_alaifari_pos hβ n]
  have hconj_eq : star (Gabor.stft g (alaifariF2Lp hβ) x ω) =
      (Complex.exp (2 * Real.pi * Complex.I * x * ω) * (-1 : ℂ) ^ n) *
        Gabor.stft g (alaifariF1Lp hβ) x ω := by
    rw [hstft2, hstft1, star_add, star_mul, star_mul, star_star, star_star, hI_neg, hI_pos]
    ring
  have hnorm := congrArg norm hconj_eq
  have hunit : ‖Complex.exp (2 * Real.pi * Complex.I * x * ω) * (-1 : ℂ) ^ n‖ = 1 := by
    rw [norm_mul,
      show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ω : ℂ) =
        ((2 * Real.pi * x * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, norm_zpow, norm_neg, norm_one, one_zpow, mul_one]
  rw [norm_star, norm_mul, hunit, one_mul] at hnorm
  exact hnorm.symm

/-- Parallel-lines spectrogram equality for the Alaifari–Wellershoff Gaussian pair on
`parallelLines 0 β = ℝ × β ℤ` (`β ≠ 0`). -/
theorem norm_stft_gaussianWindow_alaifari_parallelLines_eq {β : ℝ} (hβ : β ≠ 0) :
    (∀ p ∈ parallelLines 0 β,
      ‖Gabor.stft Gabor.gaussianWindowLp (alaifariF1Lp hβ) p.1 p.2‖ =
        ‖Gabor.stft Gabor.gaussianWindowLp (alaifariF2Lp hβ) p.1 p.2‖) ∧
      (fun p : ℝ × ℝ ↦ ‖Gabor.stft Gabor.gaussianWindowLp (alaifariF1Lp hβ) p.1 p.2‖) ''
          parallelLines 0 β =
        (fun p : ℝ × ℝ ↦ ‖Gabor.stft Gabor.gaussianWindowLp (alaifariF2Lp hβ) p.1 p.2‖) ''
          parallelLines 0 β := by
  have hpt : ∀ p ∈ parallelLines 0 β,
      ‖Gabor.stft Gabor.gaussianWindowLp (alaifariF1Lp hβ) p.1 p.2‖ =
        ‖Gabor.stft Gabor.gaussianWindowLp (alaifariF2Lp hβ) p.1 p.2‖ := by
    rintro p hp
    rw [mem_parallelLines_iff] at hp
    obtain ⟨x, n, rfl⟩ := hp
    simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, sub_zero, zero_add]
    exact norm_stft_gaussianWindow_alaifari_eq hβ x n
  exact ⟨hpt, Set.image_congr hpt⟩

/-- The Alaifari–Wellershoff pair witnesses that `(Gabor.gaussianWindowLp, parallelLines 0 β)` is
never an STFT uniqueness pair for any `β ≠ 0`. -/
theorem not_isStftUniquenessPair_gaussianWindow_parallelLines_alaifari {β : ℝ} (hβ : β ≠ 0) :
    ¬ IsStftUniquenessPair Gabor.gaussianWindowLp (parallelLines 0 β) :=
  (not_isStftUniquenessPair_of_same_spectrogram
    (norm_stft_gaussianWindow_alaifari_parallelLines_eq hβ).1
    (not_lpPhaseEquiv_alaifari hβ)).1

/-- The Alaifari–Wellershoff pair witnesses that `(Gabor.gaussianWindowLp, rectLattice α β)` is
never an STFT uniqueness pair for any `α : ℝ` and `β ≠ 0`. -/
theorem not_isStftUniquenessPair_gaussianWindow_rectLattice_alaifari (α : ℝ) {β : ℝ}
    (hβ : β ≠ 0) :
    ¬ IsStftUniquenessPair Gabor.gaussianWindowLp (rectLattice α β) := by
  intro huniq
  apply not_isStftUniquenessPair_gaussianWindow_parallelLines_alaifari hβ
  refine huniq.mono ?_
  rintro p hp
  rw [mem_rectLattice_iff] at hp
  obtain ⟨m, n, rfl⟩ := hp
  rw [mem_parallelLines_iff]
  refine ⟨α * m, n, ?_⟩
  simp only [Real.cos_zero, mul_one, Real.sin_zero, mul_zero, sub_zero, zero_add, mul_comm β]

end Papers.arxiv_2111_02227

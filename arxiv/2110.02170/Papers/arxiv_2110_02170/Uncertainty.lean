module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Younus Bhat, Aamir Hamid Dar,
   "Uncertainty Principles for Quaternion Linear Canonical S Transform", arXiv:2110.02170 (v1),
   https://arxiv.org/abs/2110.02170. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LinearCanonicalTransform.QuaternionTwoSided
public import PaperLib.Analysis.LinearCanonicalTransform.QuaternionUncertainty
public import Papers.arxiv_2110_02170.Defs

import PaperLib.Analysis.Fourier.HankelTransform

/-!
# Uncertainty Principles for the Quaternion Linear Canonical S-Transform

This module formalizes Section 4 of Bhat and Dar,
*Uncertainty Principles for Quaternion Linear Canonical S-Transform* (`arXiv:2110.02170v1`),
establishing Lemma 4.1 (eq. 4.1), Theorem 4.2 (Heisenberg-type uncertainty inequality, eq. 4.2),
Theorem 4.3 (logarithmic uncertainty principle, eq. 4.12), and Remark 4.1, together with sharp
counterexamples for the source's omitted matrix-parameter dependencies.

## Main declarations

* `Papers.arxiv_2110_02170.windowedSliceSchwartz`,
  `Papers.arxiv_2110_02170.windowedSliceSchwartz_apply`,
  `Papers.arxiv_2110_02170.qLCST_eq_twoSidedQLCT_windowedSliceSchwartz`,
  `Papers.arxiv_2110_02170.twoSidedQLCTInv_qLCST_schwartz`: Schwartz windowed slices and
  pointwise Q-LCST inversion on `𝓢(ℝ², ℍ)`.
* `Papers.arxiv_2110_02170.ae_memLp_qLCST_two`,
  `Papers.arxiv_2110_02170.qLCSTInvSliceL2`,
  `Papers.arxiv_2110_02170.qLCSTInvSliceL2_of_memLp`,
  `Papers.arxiv_2110_02170.qLCSTInvSliceL2_of_not_memLp`,
  `Papers.arxiv_2110_02170.qLCSTInvSliceL2_ae_eq_twoSidedQLCTInv`,
  `Papers.arxiv_2110_02170.weighted_norm_sq_qLCSTInvSliceL2`,
  `Papers.arxiv_2110_02170.weighted_norm_sq_twoSidedQLCTInv_qLCST`,
  `Papers.arxiv_2110_02170.weighted_norm_sq_twoSidedQLCTInv_qLCST_schwartz`,
  `Papers.arxiv_2110_02170.log_weighted_norm_sq_twoSidedQLCTInv_qLCST`: Lemma 4.1 (eq. 4.1) in
  unitary `L²`, integral `twoSidedQLCTInv`, Schwartz, and logarithmic-weight forms.
* `Papers.arxiv_2110_02170.heisenberg_qLCST`,
  `Papers.arxiv_2110_02170.heisenberg_qLCST_iterated`,
  `Papers.arxiv_2110_02170.integrable_coord_sq_mul_norm_qLCST_sq_prod`,
  `Papers.arxiv_2110_02170.heisenberg_qLCST_schwartz`,
  `Papers.arxiv_2110_02170.heisenberg_qLCST_no_matrix_independent_const`: Theorem 4.2 (eq. 4.2)
  with `n_s = |B_s|` (`B_s = M₁ 0 1` for `s = 0`, `M₂ 0 1` for `s = 1`), unconditional Schwartz
  specialization, and a counterexample refuting any matrix-independent positive constant `n_s`.
* `Papers.arxiv_2110_02170.integrable_log_norm_mul_norm_qLCST_sq_prod`,
  `Papers.arxiv_2110_02170.logarithmic_uncertainty_qLCST`,
  `Papers.arxiv_2110_02170.logarithmic_uncertainty_qLCST_paper_const`,
  `Papers.arxiv_2110_02170.logarithmic_uncertainty_qLCST_normalized`,
  `Papers.arxiv_2110_02170.logarithmic_uncertainty_qLCST_normalized_paper_const`,
  `Papers.arxiv_2110_02170.logarithmic_uncertainty_qLCST_lt_paper_const_example`: Theorem 4.3
  (eq. 4.12), Remark 4.1, validity of the literal constant `Γ'(1/2)/Γ(1/2) - ln 2` when
  `1 / 4 ≤ min |M₁ 0 1| |M₂ 0 1|`, and a genuine Schwartz counterexample for small `|B_s|`.

## Source correspondence

Corresponds to `main.tex`, Section 4:
* Lemma 4.1, eq. (4.1): `weighted_norm_sq_qLCSTInvSliceL2`,
  `weighted_norm_sq_twoSidedQLCTInv_qLCST`, `weighted_norm_sq_twoSidedQLCTInv_qLCST_schwartz`.
* Theorem 4.2, eqs. (4.2)–(4.11): `heisenberg_qLCST_iterated`, `heisenberg_qLCST`,
  `integrable_coord_sq_mul_norm_qLCST_sq_prod`, `heisenberg_qLCST_schwartz`,
  `heisenberg_qLCST_no_matrix_independent_const`.
* Theorem 4.3, eqs. (4.12)–(4.16): `integrable_log_norm_mul_norm_qLCST_sq_prod`,
  `log_weighted_norm_sq_twoSidedQLCTInv_qLCST`, `logarithmic_uncertainty_qLCST`,
  `logarithmic_uncertainty_qLCST_paper_const`,
  `logarithmic_uncertainty_qLCST_lt_paper_const_example`.
* Remark 4.1: `logarithmic_uncertainty_qLCST_normalized`,
  `logarithmic_uncertainty_qLCST_normalized_paper_const`.

## Formalization Notes

* Theorem 4.2 (eqs. 4.2–4.11): `main.tex` writes an undefined constant `n_s` in `(4.2)`–`(4.11)`
  inherited from its cited QLCT reference; the sharp directional constant is `n_s = |B_s|`
  (`|M₁ 0 1|` for `s = 0`, `|M₂ 0 1|` for `s = 1`), and no matrix-independent positive constant
  can hold across `SL(2, ℝ)` (`heisenberg_qLCST_no_matrix_independent_const`).
* Theorem 4.3 (eq. 4.12) and Remark 4.1: `main.tex` states the constant
  `𝒟 = Γ'(1/2) / Γ(1/2) - ln 2`, omitting the frequency-scaling term `ln min(|B₁|, |B₂|)`. The
  sharp constant is `Γ'(1/2) / Γ(1/2) + ln 2 + ln min(|M₁ 0 1|, |M₂ 0 1|)`
  (`logarithmic_uncertainty_qLCST`); the literal constant `Γ'(1/2) / Γ(1/2) - ln 2` holds when
  `1 / 4 ≤ min |M₁ 0 1| |M₂ 0 1|` (`logarithmic_uncertainty_qLCST_paper_const`) and fails for
  small `|M_s 0 1|` (`logarithmic_uncertainty_qLCST_lt_paper_const_example`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_02170

open MeasureTheory Quaternion Filter Set
open scoped Quaternion Topology SchwartzMap ENNReal RealInnerProductSpace FourierTransform LineDeriv

/-! ### 1. Schwartz windowed slices and pointwise Q-LCST inversion -/

private lemma hasTemperateGrowth_const_sub (u : EuclideanSpace ℝ (Fin 2)) :
    Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin 2) ↦ u - x) :=
  (Function.HasTemperateGrowth.const u).sub Function.HasTemperateGrowth.id

private lemma upper_bound_const_sub (u : EuclideanSpace ℝ (Fin 2)) :
    ∃ k C, ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ C * (1 + ‖u - x‖) ^ k := by
  refine ⟨1, 1 + ‖u‖, fun x ↦ ?_⟩
  have htri : ‖x‖ ≤ ‖u‖ + ‖u - x‖ := by
    simpa [sub_sub_cancel] using norm_sub_le u (u - x)
  rw [pow_one]
  nlinarith [norm_nonneg u, norm_nonneg (u - x)]

private def starQuatCLM : ℍ →L[ℝ] ℍ :=
  LinearMap.mkContinuous { toFun := star, map_add' := star_add, map_smul' := star_smul } 1
    fun q ↦ by simp

private def starSubSchwartz (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (u : EuclideanSpace ℝ (Fin 2)) : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  SchwartzMap.compCLM ℝ (hasTemperateGrowth_const_sub u) (upper_bound_const_sub u)
    (ψ.postcompCLM starQuatCLM)

private lemma starSubSchwartz_apply (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (u x : EuclideanSpace ℝ (Fin 2)) :
    starSubSchwartz ψ u x = star (ψ (u - x)) := by
  change ((ψ.postcompCLM starQuatCLM) ∘ fun y ↦ u - y) x = _
  rfl

/-- The windowed Schwartz slice `x ↦ f x * star (ψ (u - x))` associated with Schwartz signal `f`,
Schwartz window `ψ`, and translation parameter `u ∈ ℝ²`. -/
def windowedSliceSchwartz (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (u : EuclideanSpace ℝ (Fin 2)) : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℍ)
    (starSubSchwartz ψ u).hasTemperateGrowth f

/-- Pointwise evaluation of `windowedSliceSchwartz`. -/
@[simp] theorem windowedSliceSchwartz_apply (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (u x : EuclideanSpace ℝ (Fin 2)) :
    windowedSliceSchwartz f ψ u x = f x * star (ψ (u - x)) := by
  simp only [windowedSliceSchwartz, SchwartzMap.bilinLeftCLM_apply,
    ContinuousLinearMap.mul_apply', starSubSchwartz_apply]

/-- For Schwartz `f` and `ψ`, the Q-LCST slice `w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w`
coincides with `twoSidedQLCT M₁ M₂ h₁ h₂ (windowedSliceSchwartz f ψ u) w`. -/
theorem qLCST_eq_twoSidedQLCT_windowedSliceSchwartz
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ) (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) (u w : EuclideanSpace ℝ (Fin 2)) :
    qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w =
      twoSidedQLCT M₁ M₂ h₁ h₂ (windowedSliceSchwartz f ψ u) w :=
  qLCST_eq_twoSidedQLCT (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w

/-- Pointwise Q-LCST inversion on `𝓢(EuclideanSpace ℝ (Fin 2), ℍ)` without auxiliary integrability
hypotheses on the transform slice. -/
theorem twoSidedQLCTInv_qLCST_schwartz {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) (u x : EuclideanSpace ℝ (Fin 2)) :
    twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x =
      f x * star (ψ (u - x)) := by
  have hslice : qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u =
      twoSidedQLCT M₁ M₂ h₁ h₂ (windowedSliceSchwartz f ψ u) :=
    funext (qLCST_eq_twoSidedQLCT_windowedSliceSchwartz M₁ M₂ h₁ h₂ f ψ u)
  rw [hslice, twoSidedQLCTInv_twoSidedQLCT_schwartz h₁ h₂ (windowedSliceSchwartz f ψ u) x,
    windowedSliceSchwartz_apply]

/-! ### 2. Convolution energy helpers and Lemma 4.1 (eq. 4.1) -/

private lemma integrable_mul_norm_sub_sq_prod {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {η : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hφ : Integrable φ volume) (hη : MemLp η 2 volume) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      φ p.2 * ‖η (p.1 - p.2)‖ ^ 2) (volume.prod volume) := by
  have hmul : Integrable (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖η q.1‖ ^ 2 * φ q.2) (volume.prod volume) :=
    (hη.integrable_norm_pow two_ne_zero).mul_prod hφ
  have hcomp := ((measurePreserving_sub_prod volume volume).integrable_comp
    hmul.aestronglyMeasurable).mpr hmul
  exact hcomp.congr (Eventually.of_forall fun p ↦ by dsimp only [Function.comp_apply]; ring)

private lemma integral_mul_norm_sub_sq {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {η : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hφ : Integrable φ volume) (hη : MemLp η 2 volume) :
    (∫ u : EuclideanSpace ℝ (Fin 2), ∫ x : EuclideanSpace ℝ (Fin 2),
        φ x * ‖η (u - x)‖ ^ 2) =
      windowEnergy η * ∫ x : EuclideanSpace ℝ (Fin 2), φ x := by
  have hprod := integrable_mul_norm_sub_sq_prod hφ hη
  rw [integral_integral_swap hprod]
  have hinner (x : EuclideanSpace ℝ (Fin 2)) :
      (∫ u : EuclideanSpace ℝ (Fin 2), φ x * ‖η (u - x)‖ ^ 2) = windowEnergy η * φ x := by
    rw [integral_const_mul, integral_sub_right_eq_self (fun y ↦ ‖η y‖ ^ 2),
      windowEnergy_def, mul_comm]
  simp_rw [hinner]
  exact integral_const_mul (windowEnergy η) φ

private lemma ae_memLp_windowed_slice {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) :
    ∀ᵐ u : EuclideanSpace ℝ (Fin 2) ∂volume,
      MemLp (fun x ↦ f x * star (ψ (u - x))) 2 volume := by
  have hprod := integrable_mul_norm_sub_sq_prod (hf.integrable_norm_pow two_ne_zero) hψ
  have hae := ((integrable_prod_iff hprod.aestronglyMeasurable).mp hprod).1
  refine hae.mono fun u hu ↦ ?_
  have hm : AEStronglyMeasurable (fun x ↦ f x * star (ψ (u - x))) volume :=
    hf.aestronglyMeasurable.mul
      ((hψ.comp_measurePreserving
        (Measure.measurePreserving_sub_left volume u)).aestronglyMeasurable.star)
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine hu.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul, Quaternion.norm_star, mul_pow]

/-- For any `f, ψ ∈ L²(ℝ², ℍ)` and `M₁ 0 1 ≠ 0`, `M₂ 0 1 ≠ 0`, the frequency slice
`w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w` belongs to `L²(ℝ², ℍ)` for almost every
`u ∈ ℝ²`. -/
theorem ae_memLp_qLCST_two {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) :
    ∀ᵐ u : EuclideanSpace ℝ (Fin 2) ∂volume,
      MemLp (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) 2 volume := by
  refine (ae_memLp_windowed_slice hf hψ).mono fun u hu ↦ ?_
  have hslice : qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u =
      twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * star (ψ (u - x))) :=
    funext (qLCST_eq_twoSidedQLCT (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u)
  rw [hslice]
  exact memLp_twoSidedQLCT_two h₁ h₂ (integrable_mul_star_sub_of_memLp hf hψ u) hu

private lemma plancherel_qLCST_aux {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) :
    Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
        ∫ w : EuclideanSpace ℝ (Fin 2), ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) volume ∧
      (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
          ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) =
        windowEnergy ψ * ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 := by
  have hprod := integrable_mul_norm_sub_sq_prod (hf.integrable_norm_pow two_ne_zero) hψ
  have hint_u : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 * ‖ψ (u - x)‖ ^ 2) volume :=
    hprod.integral_prod_left
  have hae_eq : (fun u : EuclideanSpace ℝ (Fin 2) ↦
        ∫ w : EuclideanSpace ℝ (Fin 2),
          ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) =ᵐ[volume]
      fun u ↦ ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 * ‖ψ (u - x)‖ ^ 2 := by
    refine (ae_memLp_windowed_slice hf hψ).mono fun u hu ↦ ?_
    dsimp only
    have hslice : qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u =
        twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * star (ψ (u - x))) :=
      funext (qLCST_eq_twoSidedQLCT (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u)
    rw [hslice, integral_norm_twoSidedQLCT_sq h₁ h₂ (integrable_mul_star_sub_of_memLp hf hψ u) hu]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_mul, Quaternion.norm_star, mul_pow]
  refine ⟨hint_u.congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq, integral_mul_norm_sub_sq (hf.integrable_norm_pow two_ne_zero) hψ]

/-- The `L²` inverse-QLCT slice `(twoSidedQLCTL2 M₁ M₂ h₁ h₂).symm (S_{ψ,M₁,M₂}[f](u, ·))` at
translation `u`, defined whenever `w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w` lies in
`L²(ℝ², ℍ)` (which holds for almost every `u` when `f, ψ ∈ L²(ℝ², ℍ)`), and `0` otherwise. -/
def qLCSTInvSliceL2 {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f ψ : EuclideanSpace ℝ (Fin 2) → ℍ) (u : EuclideanSpace ℝ (Fin 2)) :
    Lp ℍ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact if hQ : MemLp (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) 2 volume then
    (twoSidedQLCTL2 M₁ M₂ h₁ h₂).symm (hQ.toLp (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u))
  else 0

/-- Evaluation of `qLCSTInvSliceL2` when the frequency slice lies in `L²(ℝ², ℍ)`. -/
theorem qLCSTInvSliceL2_of_memLp {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ} {u : EuclideanSpace ℝ (Fin 2)}
    (hQ : MemLp (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) 2 volume) :
    qLCSTInvSliceL2 h₁ h₂ f ψ u =
      (twoSidedQLCTL2 M₁ M₂ h₁ h₂).symm (hQ.toLp (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u)) := by
  simp only [qLCSTInvSliceL2, hQ, ↓reduceDIte]

/-- Evaluation of `qLCSTInvSliceL2` to `0` when the frequency slice is not in `L²(ℝ², ℍ)`. -/
theorem qLCSTInvSliceL2_of_not_memLp {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ} {u : EuclideanSpace ℝ (Fin 2)}
    (hQ : ¬ MemLp (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) 2 volume) :
    qLCSTInvSliceL2 h₁ h₂ f ψ u = 0 := by
  simp only [qLCSTInvSliceL2, hQ, ↓reduceDIte]

/-- Whenever `w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w` lies in `L¹(ℝ², ℍ) ∩ L²(ℝ², ℍ)`, the
unitary `L²` inverse `qLCSTInvSliceL2` agrees almost everywhere with the integral inverse
`twoSidedQLCTInv`. -/
theorem qLCSTInvSliceL2_ae_eq_twoSidedQLCTInv {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    {u : EuclideanSpace ℝ (Fin 2)}
    (hInt : Integrable (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) volume)
    (hMem : MemLp (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) 2 volume) :
    ⇑(qLCSTInvSliceL2 h₁ h₂ f ψ u) =ᵐ[volume]
      twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) := by
  rw [qLCSTInvSliceL2_of_memLp h₁ h₂ hMem]
  exact coeFn_twoSidedQLCTL2_symm_toLp h₁ h₂ hInt hMem

private lemma ae_coeFn_qLCSTInvSliceL2 {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume) :
    ∀ᵐ u : EuclideanSpace ℝ (Fin 2) ∂volume,
      ⇑(qLCSTInvSliceL2 h₁ h₂ f ψ u) =ᵐ[volume] fun x ↦ f x * star (ψ (u - x)) := by
  refine (ae_memLp_windowed_slice hf hψ).mono fun u hu ↦ ?_
  have hslice : qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u =
      twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * star (ψ (u - x))) :=
    funext (qLCST_eq_twoSidedQLCT (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u)
  have hMem : MemLp (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) 2 volume :=
    hslice ▸ memLp_twoSidedQLCT_two h₁ h₂ (integrable_mul_star_sub_of_memLp hf hψ u) hu
  rw [qLCSTInvSliceL2_of_memLp h₁ h₂ hMem]
  have htoLp : hMem.toLp (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) =
      twoSidedQLCTL2 M₁ M₂ h₁ h₂ (hu.toLp (fun x ↦ f x * star (ψ (u - x)))) := by
    ext1
    filter_upwards [hMem.coeFn_toLp,
      coeFn_twoSidedQLCTL2_toLp h₁ h₂ (integrable_mul_star_sub_of_memLp hf hψ u) hu]
      with w hw1 hw2
    rw [hw1, hw2, hslice]
  rw [htoLp, LinearIsometryEquiv.symm_apply_apply]
  exact hu.coeFn_toLp

/-- **Coordinate second-moment identity (`L²` unitary-inverse form)**: for any `f, ψ ∈ L²(ℝ², ℍ)`
with finite spatial second coordinate moment `∫ x, x_s² ‖f x‖² < ∞`, the integrated coordinate
moment of the inverse-QLCT slice equals `windowEnergy ψ * ∫ x, x_s² ‖f x‖²`. -/
theorem weighted_norm_sq_qLCSTInvSliceL2 {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) (s : Fin 2)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume)
    (hx : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖f x‖ ^ 2) volume) :
    windowEnergy ψ * (∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2) =
      ∫ u : EuclideanSpace ℝ (Fin 2), ∫ x : EuclideanSpace ℝ (Fin 2),
        x s ^ 2 * ‖qLCSTInvSliceL2 h₁ h₂ f ψ u x‖ ^ 2 := by
  rw [← integral_mul_norm_sub_sq hx hψ]
  refine integral_congr_ae ((ae_coeFn_qLCSTInvSliceL2 h₁ h₂ hf hψ).mono fun u hu ↦ ?_)
  exact integral_congr_ae (hu.mono fun x hux ↦ by
    dsimp only; rw [hux, norm_mul, Quaternion.norm_star, mul_pow, mul_assoc])

/-- **Coordinate second-moment identity (`twoSidedQLCTInv` integral-inverse form)**: when almost
every frequency slice `w ↦ qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w` is integrable, the coordinate
second moment of `twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u)` integrated
over `u` equals `windowEnergy ψ * ∫ x, x_s² ‖f x‖²`. -/
theorem weighted_norm_sq_twoSidedQLCTInv_qLCST {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) (s : Fin 2)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume)
    (hx : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖f x‖ ^ 2) volume)
    (hInt : ∀ᵐ u : EuclideanSpace ℝ (Fin 2) ∂volume,
      Integrable (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) volume) :
    windowEnergy ψ * (∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2) =
      ∫ u : EuclideanSpace ℝ (Fin 2), ∫ x : EuclideanSpace ℝ (Fin 2),
        x s ^ 2 *
          ‖twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x‖ ^ 2 := by
  rw [← integral_mul_norm_sub_sq hx hψ]
  refine integral_congr_ae (hInt.mono fun u hu ↦ ?_)
  exact integral_congr_ae ((twoSidedQLCTInv_qLCST_ae h₁ h₂ hf hψ u hu).mono fun x hux ↦ by
    dsimp only; rw [hux, norm_mul, Quaternion.norm_star, mul_pow, mul_assoc])

private lemma integrable_coord_sq_mul_norm_sq_schwartz
    (s : Fin 2) (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖f x‖ ^ 2) volume := by
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
    SchwartzMap.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ (E := ℍ)).flip
      (EuclideanSpace.proj s).hasTemperateGrowth f
  refine ((g.memLp 2 volume).integrable_norm_pow two_ne_zero).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [g]
  simp only [SchwartzMap.bilinLeftCLM_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rfl

/-- **Coordinate second-moment identity on Schwartz signals and windows**: holds unconditionally
with no extra slice-`L¹` or moment hypotheses. -/
theorem weighted_norm_sq_twoSidedQLCTInv_qLCST_schwartz
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) (s : Fin 2)
    (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    windowEnergy ψ * (∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2) =
      ∫ u : EuclideanSpace ℝ (Fin 2), ∫ x : EuclideanSpace ℝ (Fin 2),
        x s ^ 2 *
          ‖twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x‖ ^ 2 := by
  refine weighted_norm_sq_twoSidedQLCTInv_qLCST h₁ h₂ s (f.memLp 2 volume) (ψ.memLp 2 volume)
    (integrable_coord_sq_mul_norm_sq_schwartz s f) (Eventually.of_forall fun u ↦ ?_)
  have hslice : qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u =
      twoSidedQLCTSchwartz M₁ M₂ h₁ h₂ (windowedSliceSchwartz f ψ u) := by
    funext w; rw [qLCST_eq_twoSidedQLCT_windowedSliceSchwartz, twoSidedQLCTSchwartz_apply]
  rw [hslice]
  exact (twoSidedQLCTSchwartz M₁ M₂ h₁ h₂ (windowedSliceSchwartz f ψ u)).integrable

/-- **Logarithmic-weight moment identity** on `𝓢(EuclideanSpace ℝ (Fin 2), ℍ)`:
`windowEnergy ψ * ∫ x, Real.log ‖x‖ * ‖f x‖² = ∫ u, ∫ x, Real.log ‖x‖ * ‖twoSidedQLCTInv ...‖²`.
-/
theorem log_weighted_norm_sq_twoSidedQLCTInv_qLCST
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    windowEnergy ψ * (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) =
      ∫ u : EuclideanSpace ℝ (Fin 2), ∫ x : EuclideanSpace ℝ (Fin 2),
        Real.log ‖x‖ *
          ‖twoSidedQLCTInv M₁ M₂ h₁ h₂ (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x‖ ^ 2 := by
  rw [← integral_mul_norm_sub_sq (integrable_log_norm_mul_norm_sq_quat f) (ψ.memLp 2 volume)]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [twoSidedQLCTInv_qLCST_schwartz h₁ h₂ f ψ u x, norm_mul,
      Quaternion.norm_star, mul_pow, mul_assoc])

/-! ### 3. Theorem 4.2: Heisenberg uncertainty principle for the Q-LCST (eq. 4.2) -/

private lemma integral_sqrt_mul_sqrt_le {A W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hA_nn : ∀ u, 0 ≤ A u) (hW_nn : ∀ u, 0 ≤ W u)
    (hA : Integrable A volume) (hW : Integrable W volume) :
    Integrable (fun u ↦ Real.sqrt (A u) * Real.sqrt (W u)) volume ∧
      (∫ u, Real.sqrt (A u) * Real.sqrt (W u)) ≤
        Real.sqrt (∫ u, A u) * Real.sqrt (∫ u, W u) := by
  let a : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ Real.sqrt (A u)
  let b : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ Real.sqrt (W u)
  have ha_meas : AEStronglyMeasurable a volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hA.aestronglyMeasurable
  have hb_meas : AEStronglyMeasurable b volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hW.aestronglyMeasurable
  have ha_sq : (fun u ↦ a u ^ 2) = A := funext fun u ↦ Real.sq_sqrt (hA_nn u)
  have hb_sq : (fun u ↦ b u ^ 2) = W := funext fun u ↦ Real.sq_sqrt (hW_nn u)
  have ha_mem : MemLp a 2 volume :=
    (memLp_two_iff_integrable_sq ha_meas).mpr (ha_sq ▸ hA)
  have hb_mem : MemLp b 2 volume :=
    (memLp_two_iff_integrable_sq hb_meas).mpr (hb_sq ▸ hW)
  have hint_ab : Integrable (fun u ↦ a u * b u) volume := by
    refine (hA.add hW).mono' (ha_meas.mul hb_meas) (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (a u - b u), Real.sq_sqrt (hA_nn u), Real.sq_sqrt (hW_nn u)]
  have hof2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have ha_r : MemLp a (ENNReal.ofReal 2) volume := by rw [hof2]; exact ha_mem
  have hb_r : MemLp b (ENNReal.ofReal 2) volume := by rw [hof2]; exact hb_mem
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two ha_r hb_r
  have hnorm_ab : (∫ u, ‖a u‖ * ‖b u‖) = ∫ u, a u * b u :=
    integral_congr_ae (Eventually.of_forall fun u ↦ by
      dsimp only [a, b]
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)])
  have hnorm_a : (∫ u, ‖a u‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ u, A u) := by
    rw [← Real.sqrt_eq_rpow]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by
      dsimp only [a]
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (hA_nn u)])
  have hnorm_b : (∫ u, ‖b u‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ u, W u) := by
    rw [← Real.sqrt_eq_rpow]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by
      dsimp only [b]
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (hW_nn u)])
  rw [hnorm_ab, hnorm_a, hnorm_b] at hcs
  exact ⟨hint_ab, hcs⟩

/-- **Heisenberg inequality for the Q-LCST (iterated-integral form)**: for `M₁, M₂ ∈ SL(2, ℝ)`
with `M₁ 0 1 ≠ 0` and `M₂ 0 1 ≠ 0`, coordinate index `s : Fin 2`, and `f, ψ ∈ L²(ℝ², ℍ)` with
finite spatial and Q-LCST frequency second moments, directional Heisenberg uncertainty holds with
the sharp directional matrix parameter `|B_s|` (`B_s = M₁ 0 1` for `s = 0`, `B_s = M₂ 0 1` for
`s = 1`). -/
theorem heisenberg_qLCST_iterated {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) (s : Fin 2)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume)
    (hx : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖f x‖ ^ 2) volume)
    (hw : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.2 s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2) (volume.prod volume)) :
    let B := if s = 0 then M₁ 0 1 else M₂ 0 1
    (|B| * Real.sqrt (windowEnergy ψ) / 2) * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ≤
      Real.sqrt (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
          w s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) *
        Real.sqrt (∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2) := by
  intro B
  let A : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
    ∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖qLCSTInvSliceL2 h₁ h₂ f ψ u x‖ ^ 2
  let W : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
    ∫ w : EuclideanSpace ℝ (Fin 2), w s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2
  let M : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
    ∫ w : EuclideanSpace ℝ (Fin 2), ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2
  have hprod_x := integrable_mul_norm_sub_sq_prod hx hψ
  have hae_A_eq : A =ᵐ[volume] fun u ↦
      ∫ x : EuclideanSpace ℝ (Fin 2), (x s ^ 2 * ‖f x‖ ^ 2) * ‖ψ (u - x)‖ ^ 2 := by
    refine (ae_coeFn_qLCSTInvSliceL2 h₁ h₂ hf hψ).mono fun u hu ↦ ?_
    dsimp only [A]
    refine integral_congr_ae (hu.mono fun x hux ↦ ?_)
    dsimp only
    rw [hux, norm_mul, Quaternion.norm_star, mul_pow, mul_assoc]
  have hA_int : Integrable A volume := hprod_x.integral_prod_left.congr hae_A_eq.symm
  have hW_int : Integrable W volume := hw.integral_prod_left
  obtain ⟨hM_int, hM_val⟩ := plancherel_qLCST_aux h₁ h₂ hf hψ
  have hae_x_slice := ((integrable_prod_iff hprod_x.aestronglyMeasurable).mp hprod_x).1
  have hae_w_slice := ((integrable_prod_iff hw.aestronglyMeasurable).mp hw).1
  have hae_step : (fun u ↦ (|B| / 2) * M u) ≤ᵐ[volume]
      fun u ↦ Real.sqrt (A u) * Real.sqrt (W u) := by
    filter_upwards [ae_memLp_windowed_slice hf hψ, ae_coeFn_qLCSTInvSliceL2 h₁ h₂ hf hψ,
      hae_x_slice, hae_w_slice] with u hu2 hinv hux huw
    dsimp only [M, A, W]
    have hslice : qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u =
        twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * star (ψ (u - x))) :=
      funext (qLCST_eq_twoSidedQLCT (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u)
    have hf₁_u := integrable_mul_star_sub_of_memLp hf hψ u
    have hux' : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        x s ^ 2 * ‖f x * star (ψ (u - x))‖ ^ 2) volume := by
      refine hux.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [norm_mul, Quaternion.norm_star, mul_pow, mul_assoc]
    have huw' : Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦
        w s ^ 2 * ‖twoSidedQLCT M₁ M₂ h₁ h₂ (fun x ↦ f x * star (ψ (u - x))) w‖ ^ 2) volume := by
      rwa [← hslice]
    have hheis := sqrt_heisenberg_twoSidedQLCT h₁ h₂ s hf₁_u hu2 hux' huw'
    have hpl := integral_norm_twoSidedQLCT_sq h₁ h₂ hf₁_u hu2
    have hA_u : ∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖qLCSTInvSliceL2 h₁ h₂ f ψ u x‖ ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x * star (ψ (u - x))‖ ^ 2 :=
      integral_congr_ae (hinv.mono fun x h ↦ by dsimp only; rw [h])
    rw [hslice, hpl, hA_u]
    exact hheis
  obtain ⟨hint_cs, hcs⟩ := integral_sqrt_mul_sqrt_le
    (fun _ ↦ integral_nonneg fun _ ↦ by positivity)
    (fun _ ↦ integral_nonneg fun _ ↦ by positivity) hA_int hW_int
  have hint_step := integral_mono_ae (hM_int.const_mul (|B| / 2)) hint_cs hae_step
  rw [integral_const_mul] at hint_step
  have h48 : (|B| / 2) * (windowEnergy ψ * ∫ x, ‖f x‖ ^ 2) ≤
      Real.sqrt (windowEnergy ψ * ∫ x, x s ^ 2 * ‖f x‖ ^ 2) * Real.sqrt (∫ u, W u) := by
    rw [← hM_val, weighted_norm_sq_qLCSTInvSliceL2 h₁ h₂ s hf hψ hx]
    exact hint_step.trans hcs
  rw [Real.sqrt_mul (windowEnergy_nonneg ψ)] at h48
  by_cases hΛ : windowEnergy ψ = 0
  · rw [hΛ, Real.sqrt_zero, mul_zero, zero_div, zero_mul]
    positivity
  · have hΛ_pos : 0 < windowEnergy ψ := lt_of_le_of_ne (windowEnergy_nonneg ψ) (Ne.symm hΛ)
    have hsqrt_pos : 0 < Real.sqrt (windowEnergy ψ) := Real.sqrt_pos.mpr hΛ_pos
    have h49 : Real.sqrt (windowEnergy ψ) *
        ((|B| * Real.sqrt (windowEnergy ψ) / 2) * ∫ x, ‖f x‖ ^ 2) ≤
        Real.sqrt (windowEnergy ψ) *
          (Real.sqrt (∫ u, W u) * Real.sqrt (∫ x, x s ^ 2 * ‖f x‖ ^ 2)) := by
      have hlhs : Real.sqrt (windowEnergy ψ) *
          ((|B| * Real.sqrt (windowEnergy ψ) / 2) * ∫ x, ‖f x‖ ^ 2) =
          (|B| / 2) * (windowEnergy ψ * ∫ x, ‖f x‖ ^ 2) := by
        calc Real.sqrt (windowEnergy ψ) *
              ((|B| * Real.sqrt (windowEnergy ψ) / 2) * ∫ x, ‖f x‖ ^ 2)
            = (|B| / 2) * (Real.sqrt (windowEnergy ψ) ^ 2 * ∫ x, ‖f x‖ ^ 2) := by ring
          _ = (|B| / 2) * (windowEnergy ψ * ∫ x, ‖f x‖ ^ 2) := by
              rw [Real.sq_sqrt hΛ_pos.le]
      rw [hlhs]
      exact h48.trans_eq (by ring)
    exact le_of_mul_le_mul_left h49 hsqrt_pos

/-- **Heisenberg inequality for the Q-LCST (product-measure form)**: equivalent joint-integral
statement on `ℝ² × ℝ²`. -/
theorem heisenberg_qLCST {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) (s : Fin 2)
    {f ψ : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hf : MemLp f 2 volume) (hψ : MemLp ψ 2 volume)
    (hx : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x s ^ 2 * ‖f x‖ ^ 2) volume)
    (hw : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.2 s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2) (volume.prod volume)) :
    let B := if s = 0 then M₁ 0 1 else M₂ 0 1
    (|B| * Real.sqrt (windowEnergy ψ) / 2) * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ≤
      Real.sqrt (∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          p.2 s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2) *
        Real.sqrt (∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2) := by
  intro B
  rw [Measure.volume_eq_prod, integral_prod _ hw]
  exact heisenberg_qLCST_iterated h₁ h₂ s hf hψ hx hw

/-! ### 4. Joint Schwartz moment integrability and Theorem 4.3 (eq. 4.12) -/

private def coeRealCLM : ℝ →L[ℝ] ℍ :=
  LinearMap.mkContinuous (Algebra.linearMap ℝ ℍ) 1 fun r ↦ by simp [Algebra.linearMap_apply]

private def quadPhaseDeriv (a : ℝ) (i : Fin 2) (q : ℍ)
    (x v : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  coeRealCLM (-Real.sin (a * x i ^ 2) * (2 * a * x i * v i)) +
    (Real.cos (a * x i ^ 2) * (2 * a * x i * v i)) • q

private lemma hasDerivAt_exp_quad_line (a : ℝ) (i : Fin 2) (q : ℍ)
    (hq : ∀ θ : ℝ, NormedSpace.exp (θ • q) = ↑(Real.cos θ) + Real.sin θ • q)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((a * (x + t • v) i ^ 2) • q))
      (quadPhaseDeriv a i q x v) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ x i + t * v i) (v i) 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (x i)).add ((hasDerivAt_id (0 : ℝ)).mul_const (v i))
    rw [zero_add, one_mul] at h
    exact h
  have hθ : HasDerivAt (fun t : ℝ ↦ a * (x i + t * v i) ^ 2) (2 * a * x i * v i) 0 := by
    have hsq := (hlin.mul hlin).const_mul a
    refine (hsq.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_)).congr_deriv ?_
    · dsimp only [Pi.mul_apply]; ring
    · ring
  have hcos := coeRealCLM.hasFDerivAt.comp_hasDerivAt 0
    ((Real.hasDerivAt_cos (a * (x i + 0 * v i) ^ 2)).comp 0 hθ)
  have hsin := ((Real.hasDerivAt_sin (a * (x i + 0 * v i) ^ 2)).comp 0 hθ).smul_const q
  have hsum := hcos.add hsin
  simp only [zero_mul, add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply, Function.comp_apply]
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hq]
  rfl

private lemma norm_quadPhaseDeriv_le (a : ℝ) (i : Fin 2) {q : ℍ} (hqn : ‖q‖ = 1)
    (x v : EuclideanSpace ℝ (Fin 2)) (hv : |v i| ≤ 1) :
    ‖quadPhaseDeriv a i q x v‖ ≤ 4 * |a| * |x i| := by
  have h2p : |(2 : ℝ)| = 2 := by norm_num
  have h1 : ‖coeRealCLM (-Real.sin (a * x i ^ 2) * (2 * a * x i * v i))‖ ≤
      2 * |a| * |x i| := by
    change ‖((-Real.sin (a * x i ^ 2) * (2 * a * x i * v i) : ℝ) : ℍ)‖ ≤ _
    rw [norm_coe, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul, abs_mul, h2p]
    have hs := Real.abs_sin_le_one (a * x i ^ 2)
    calc |Real.sin (a * x i ^ 2)| * (2 * |a| * |x i| * |v i|)
        ≤ 1 * (2 * |a| * |x i| * 1) := by gcongr
      _ = 2 * |a| * |x i| := by ring
  have h2 : ‖(Real.cos (a * x i ^ 2) * (2 * a * x i * v i)) • q‖ ≤ 2 * |a| * |x i| := by
    rw [norm_smul, hqn, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, h2p]
    have hc := Real.abs_cos_le_one (a * x i ^ 2)
    calc |Real.cos (a * x i ^ 2)| * (2 * |a| * |x i| * |v i|)
        ≤ 1 * (2 * |a| * |x i| * 1) := by gcongr
      _ = 2 * |a| * |x i| := by ring
  exact (norm_add_le _ _).trans (by linarith)

private lemma hasDerivAt_schwartz_line (g : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (v x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ g (x + t • v)) ((∂_{v} g) x) 0 := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    have h := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
    rw [zero_add, one_smul] at h
    exact h
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hf := (g.hasFDerivAt (x + (0 : ℝ) • v)).comp_hasDerivAt 0 hcurve
  rw [zero_smul, add_zero] at hf
  exact hf

private lemma sq_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

private lemma integral_coord_sq_twoSidedQFT_eq (s : Fin 2)
    {h dh : EuclideanSpace ℝ (Fin 2) → ℍ}
    (hh₁ : Integrable h volume) (hh₂ : MemLp h 2 volume) (hdh₂ : MemLp dh 2 volume)
    (hderiv : ∀ x, HasDerivAt (fun t : ℝ ↦ h (x + t • EuclideanSpace.single s (1 : ℝ))) (dh x) 0) :
    (2 * Real.pi) ^ 2 *
        (∫ ξ : EuclideanSpace ℝ (Fin 2), ξ s ^ 2 * ‖twoSidedQFT h ξ‖ ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖dh x‖ ^ 2 := by
  have hinner (ξ : EuclideanSpace ℝ (Fin 2)) :
      ⟪ξ, (EuclideanSpace.single s (1 : ℝ) : EuclideanSpace ℝ (Fin 2))⟫ = ξ s := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases s <;> simp
  have hP := integral_norm_sq_eq_four_pi_sq_mul_integral_inner_sq_fourier
    (splitPlusCLM.integrable_comp hh₁) (splitPlusCLM.comp_memLp' hh₂)
    (splitPlusCLM.comp_memLp' hdh₂)
    (fun x ↦ splitPlusCLM.hasFDerivAt.comp_hasDerivAt 0 (hderiv x))
  have hM := integral_norm_sq_eq_four_pi_sq_mul_integral_inner_sq_fourier
    (splitMinusCLM.integrable_comp hh₁) (splitMinusCLM.comp_memLp' hh₂)
    (splitMinusCLM.comp_memLp' hdh₂)
    (fun x ↦ splitMinusCLM.hasFDerivAt.comp_hasDerivAt 0 (hderiv x))
  have hPint := integrable_inner_sq_mul_norm_fourier_sq_of_hasDerivAt_line
    (splitPlusCLM.integrable_comp hh₁) (splitPlusCLM.comp_memLp' hh₂)
    (splitPlusCLM.comp_memLp' hdh₂)
    (fun x ↦ splitPlusCLM.hasFDerivAt.comp_hasDerivAt 0 (hderiv x))
  have hMint := integrable_inner_sq_mul_norm_fourier_sq_of_hasDerivAt_line
    (splitMinusCLM.integrable_comp hh₁) (splitMinusCLM.comp_memLp' hh₂)
    (splitMinusCLM.comp_memLp' hdh₂)
    (fun x ↦ splitMinusCLM.hasFDerivAt.comp_hasDerivAt 0 (hderiv x))
  have hPr_int : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ⟪reflectSnd ξ, (EuclideanSpace.single s (1 : ℝ) : EuclideanSpace ℝ (Fin 2))⟫ ^ 2 *
        ‖𝓕 (fun x ↦ splitPlusCLM (h x)) (reflectSnd ξ)‖ ^ 2) volume :=
    (measurePreserving_reflectSnd.integrable_comp_emb
      reflectSnd.toHomeomorph.measurableEmbedding).mpr hPint
  have hPr_val : (∫ η, ⟪η, (EuclideanSpace.single s (1 : ℝ) : EuclideanSpace ℝ (Fin 2))⟫ ^ 2 *
        ‖𝓕 (fun x ↦ splitPlusCLM (h x)) η‖ ^ 2) =
      ∫ ξ, ⟪reflectSnd ξ, (EuclideanSpace.single s (1 : ℝ) : EuclideanSpace ℝ (Fin 2))⟫ ^ 2 *
        ‖𝓕 (fun x ↦ splitPlusCLM (h x)) (reflectSnd ξ)‖ ^ 2 :=
    (measurePreserving_reflectSnd.integral_comp
      reflectSnd.toHomeomorph.measurableEmbedding _).symm
  have hξ_sum : (∫ ξ : EuclideanSpace ℝ (Fin 2), ξ s ^ 2 * ‖twoSidedQFT h ξ‖ ^ 2) =
      (∫ η, ⟪η, (EuclideanSpace.single s (1 : ℝ) : EuclideanSpace ℝ (Fin 2))⟫ ^ 2 *
          ‖𝓕 (fun x ↦ splitPlusCLM (h x)) η‖ ^ 2) +
        ∫ ξ, ⟪ξ, (EuclideanSpace.single s (1 : ℝ) : EuclideanSpace ℝ (Fin 2))⟫ ^ 2 *
          ‖𝓕 (fun x ↦ splitMinusCLM (h x)) ξ‖ ^ 2 := by
    rw [hPr_val, ← integral_add hPr_int hMint]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hrefl : ⟪reflectSnd ξ,
        (EuclideanSpace.single s (1 : ℝ) : EuclideanSpace ℝ (Fin 2))⟫ ^ 2 = ξ s ^ 2 := by
      rw [hinner]; fin_cases s <;> simp
    rw [hrefl, hinner, norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (twoSidedQFT h ξ),
      splitPlusCLM_twoSidedQFT hh₁ ξ, splitMinusCLM_twoSidedQFT hh₁ ξ, mul_add]
  have hx_sum : (∫ x : EuclideanSpace ℝ (Fin 2), ‖dh x‖ ^ 2) =
      (∫ x, ‖(⇑splitPlusCLM ∘ dh) x‖ ^ 2) + ∫ x, ‖(⇑splitMinusCLM ∘ dh) x‖ ^ 2 := by
    rw [← integral_add ((splitPlusCLM.comp_memLp' hdh₂).integrable_norm_pow two_ne_zero)
      ((splitMinusCLM.comp_memLp' hdh₂).integrable_norm_pow two_ne_zero)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦
      norm_sq_eq_norm_splitPlus_sq_add_norm_splitMinus_sq (dh x))
  rw [hξ_sum, hx_sum, mul_add, ← hP, ← hM]

private lemma continuous_exp_quad_quat (a : ℝ) (i : Fin 2) (q : ℍ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ NormedSpace.exp ((a * x i ^ 2) • q)) :=
  (continuous_iff_continuousAt.mpr fun z ↦
    (NormedSpace.exp_analytic (𝕂 := ℝ) z).continuousAt).comp
    ((continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).pow 2)).smul
      continuous_const)

private lemma continuous_quadPhaseDeriv (a : ℝ) (i : Fin 2) (q : ℍ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ quadPhaseDeriv a i q x v) := by
  have hx : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i
  have hθ : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ a * x i ^ 2) :=
    continuous_const.mul (hx.pow 2)
  have hlin : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * a * x i * v i) :=
    (continuous_const.mul hx).mul continuous_const
  exact (coeRealCLM.continuous.comp ((Real.continuous_sin.comp hθ).neg.mul hlin)).add
    (((Real.continuous_cos.comp hθ).mul hlin).smul continuous_const)

/-- **Joint frequency second-moment integrability** of `qLCST` on `𝓢(EuclideanSpace ℝ (Fin 2), ℍ)`
for non-degenerate `M₁, M₂ ∈ SL(2, ℝ)` (`M₁ 0 1 ≠ 0`, `M₂ 0 1 ≠ 0`). -/
theorem integrable_coord_sq_mul_norm_qLCST_sq_prod
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) (s : Fin 2)
    (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.2 s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2) (volume.prod volume) := by
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single s (1 : ℝ)
  have hv (i : Fin 2) : |v i| ≤ 1 := by fin_cases s <;> fin_cases i <;> simp [v]
  let α₁ : ℝ := M₁ 0 0 / (2 * M₁ 0 1)
  let α₂ : ℝ := M₂ 0 0 / (2 * M₂ 0 1)
  let B : ℝ := if s = 0 then M₁ 0 1 else M₂ 0 1
  let df : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) := ∂_{v} f
  let dψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) := ∂_{-v} ψ
  have hm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        p.2 s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) s).comp continuous_snd).pow 2 |>.mul
      ((continuous_qLCST_of_memLp M₁ M₂ h₁ h₂ (f.memLp 2 volume) (ψ.memLp 2 volume)).norm.pow
        2)).aestronglyMeasurable
  rw [integrable_prod_iff hm]
  refine ⟨Eventually.of_forall fun u ↦ ?_, ?_⟩
  · have hslice : (fun w ↦ w s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) =
        fun w ↦ w s ^ 2 *
          ‖twoSidedQLCTSchwartz M₁ M₂ h₁ h₂ (windowedSliceSchwartz f ψ u) w‖ ^ 2 := by
      funext w
      rw [qLCST_eq_twoSidedQLCT_windowedSliceSchwartz, twoSidedQLCTSchwartz_apply]
    rw [hslice]
    exact integrable_coord_sq_mul_norm_sq_schwartz s
      (twoSidedQLCTSchwartz M₁ M₂ h₁ h₂ (windowedSliceSchwartz f ψ u))
  · let dom : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
      4 * B ^ 2 *
        ((4 * |α₁|) ^ 2 * (∫ x, (x 0 ^ 2 * ‖f x‖ ^ 2) * ‖ψ (u - x)‖ ^ 2) +
          (4 * |α₂|) ^ 2 * (∫ x, (x 1 ^ 2 * ‖f x‖ ^ 2) * ‖ψ (u - x)‖ ^ 2) +
          (∫ x, ‖df x‖ ^ 2 * ‖ψ (u - x)‖ ^ 2) +
          (∫ x, ‖f x‖ ^ 2 * ‖dψ (u - x)‖ ^ 2))
    have hdom_int : Integrable dom volume :=
      ((((integrable_mul_norm_sub_sq_prod (integrable_coord_sq_mul_norm_sq_schwartz 0 f)
            (ψ.memLp 2 volume)).integral_prod_left.const_mul ((4 * |α₁|) ^ 2)).add
        ((integrable_mul_norm_sub_sq_prod (integrable_coord_sq_mul_norm_sq_schwartz 1 f)
            (ψ.memLp 2 volume)).integral_prod_left.const_mul ((4 * |α₂|) ^ 2))).add
        ((integrable_mul_norm_sub_sq_prod ((df.memLp 2 volume).integrable_norm_pow two_ne_zero)
            (ψ.memLp 2 volume)).integral_prod_left)).add
        ((integrable_mul_norm_sub_sq_prod ((f.memLp 2 volume).integrable_norm_pow two_ne_zero)
            (dψ.memLp 2 volume)).integral_prod_left) |>.const_mul (4 * B ^ 2)
    have hmeas_u : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin 2) ↦
        ∫ w : EuclideanSpace ℝ (Fin 2),
          ‖w s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2‖) volume :=
      hm.norm.integral_prod_right'
    refine hdom_int.mono' hmeas_u (Eventually.of_forall fun u ↦ ?_)
    have hnn_u : 0 ≤ ∫ w : EuclideanSpace ℝ (Fin 2),
        ‖w s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2‖ :=
      integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn_u, integral_congr_ae (Eventually.of_forall fun w ↦
      Real.norm_of_nonneg (by positivity :
        0 ≤ w s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2))]
    let F := windowedSliceSchwartz f ψ u
    let h := qlctInnerChirp M₁ M₂ h₁ h₂ F
    let e₁ : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ NormedSpace.exp ((α₁ * x 0 ^ 2) • quatI)
    let e₂ : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ NormedSpace.exp ((α₂ * x 1 ^ 2) • quatJ)
    let de₁ : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ quadPhaseDeriv α₁ 0 quatI x v
    let de₂ : EuclideanSpace ℝ (Fin 2) → ℍ := fun x ↦ quadPhaseDeriv α₂ 1 quatJ x v
    let dp : EuclideanSpace ℝ (Fin 2) → ℍ :=
      fun x ↦ df x * star (ψ (u - x)) + f x * star (dψ (u - x))
    let dh : EuclideanSpace ℝ (Fin 2) → ℍ :=
      fun x ↦ (de₁ x * F x + e₁ x * dp x) * e₂ x + (e₁ x * F x) * de₂ x
    have hc_e₁ : Continuous e₁ := continuous_exp_quad_quat α₁ 0 quatI
    have hc_e₂ : Continuous e₂ := continuous_exp_quad_quat α₂ 1 quatJ
    have hc_h : Continuous h := by
      have heq : h = fun x ↦ e₁ x * F x * e₂ x := funext (qlctInnerChirp_def M₁ M₂ h₁ h₂ F)
      rw [heq]
      exact (hc_e₁.mul F.continuous).mul hc_e₂
    have hh₁ : Integrable h volume :=
      F.integrable.norm.mono' hc_h.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [norm_qlctInnerChirp])
    have hh₂ : MemLp h 2 volume :=
      (F.memLp 2 volume).norm.mono' hc_h.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [norm_qlctInnerChirp])
    have hdh_cont : Continuous dh := by
      have hc_dp : Continuous dp :=
        (df.continuous.mul (starSubSchwartz ψ u).continuous).add
          (f.continuous.mul (starSubSchwartz dψ u).continuous)
      exact (((continuous_quadPhaseDeriv α₁ 0 quatI v).mul F.continuous).add
        (hc_e₁.mul hc_dp)).mul hc_e₂ |>.add
        ((hc_e₁.mul F.continuous).mul (continuous_quadPhaseDeriv α₂ 1 quatJ v))
    have hdh_bound (x : EuclideanSpace ℝ (Fin 2)) :
        ‖dh x‖ ^ 2 ≤ 4 *
          ((4 * |α₁|) ^ 2 * ((x 0 ^ 2 * ‖f x‖ ^ 2) * ‖ψ (u - x)‖ ^ 2) +
            (4 * |α₂|) ^ 2 * ((x 1 ^ 2 * ‖f x‖ ^ 2) * ‖ψ (u - x)‖ ^ 2) +
            ‖df x‖ ^ 2 * ‖ψ (u - x)‖ ^ 2 +
            ‖f x‖ ^ 2 * ‖dψ (u - x)‖ ^ 2) := by
      have htri : ‖dh x‖ ≤
          (4 * |α₁| * |x 0| * ‖f x‖ * ‖ψ (u - x)‖) +
            (4 * |α₂| * |x 1| * ‖f x‖ * ‖ψ (u - x)‖) +
            (‖df x‖ * ‖ψ (u - x)‖) + (‖f x‖ * ‖dψ (u - x)‖) := by
        have he₁_n : ‖e₁ x‖ = 1 := norm_exp_smul_quatI _
        have he₂_n : ‖e₂ x‖ = 1 := norm_exp_smul_quatJ _
        have hF_n : ‖F x‖ = ‖f x‖ * ‖ψ (u - x)‖ := by
          rw [windowedSliceSchwartz_apply, norm_mul, Quaternion.norm_star]
        have hde₁ := norm_quadPhaseDeriv_le α₁ 0 norm_quatI x v (hv 0)
        have hde₂ := norm_quadPhaseDeriv_le α₂ 1 norm_quatJ x v (hv 1)
        calc ‖dh x‖
            ≤ ‖(de₁ x * F x + e₁ x * dp x) * e₂ x‖ + ‖(e₁ x * F x) * de₂ x‖ :=
              norm_add_le _ _
          _ ≤ (‖de₁ x‖ * ‖F x‖ + ‖e₁ x‖ * (‖df x‖ * ‖ψ (u - x)‖ + ‖f x‖ * ‖dψ (u - x)‖)) *
                ‖e₂ x‖ + ‖e₁ x‖ * ‖F x‖ * ‖de₂ x‖ := by
              rw [norm_mul, norm_mul, norm_mul]
              gcongr
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul]
              gcongr
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul, Quaternion.norm_star, Quaternion.norm_star]
          _ = ‖de₁ x‖ * (‖f x‖ * ‖ψ (u - x)‖) + (‖df x‖ * ‖ψ (u - x)‖ + ‖f x‖ * ‖dψ (u - x)‖) +
                (‖f x‖ * ‖ψ (u - x)‖) * ‖de₂ x‖ := by
              rw [he₁_n, he₂_n, hF_n]; ring
          _ ≤ (4 * |α₁| * |x 0|) * (‖f x‖ * ‖ψ (u - x)‖) +
                (‖df x‖ * ‖ψ (u - x)‖ + ‖f x‖ * ‖dψ (u - x)‖) +
                (‖f x‖ * ‖ψ (u - x)‖) * (4 * |α₂| * |x 1|) := by gcongr
          _ = _ := by ring
      refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ((sq_add_four_le _ _ _ _).trans_eq ?_)
      simp only [mul_pow, sq_abs]
      ring
    have hb_int {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : Integrable φ volume)
        (hφ_nn : ∀ x, 0 ≤ φ x) {η : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)} :
        Integrable (fun x ↦ φ x * ‖η (u - x)‖ ^ 2) volume := by
      refine (hφ.mul_const (SchwartzMap.seminorm ℝ 0 0 η ^ 2)).mono'
        (hφ.aestronglyMeasurable.mul
          (((η.continuous.comp (continuous_const.sub continuous_id)).norm.pow
            2).aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hφ_nn x) (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (hφ_nn x)
      simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 η (u - x)
    have i0 := (hb_int (integrable_coord_sq_mul_norm_sq_schwartz 0 f)
      (fun _ ↦ by positivity) (η := ψ)).const_mul ((4 * |α₁|) ^ 2)
    have i1 := (hb_int (integrable_coord_sq_mul_norm_sq_schwartz 1 f)
      (fun _ ↦ by positivity) (η := ψ)).const_mul ((4 * |α₂|) ^ 2)
    have i2 := hb_int ((df.memLp 2 volume).integrable_norm_pow two_ne_zero)
      (fun _ ↦ sq_nonneg _) (η := ψ)
    have i3 := hb_int ((f.memLp 2 volume).integrable_norm_pow two_ne_zero)
      (fun _ ↦ sq_nonneg _) (η := dψ)
    have hMaj_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        4 * ((4 * |α₁|) ^ 2 * ((x 0 ^ 2 * ‖f x‖ ^ 2) * ‖ψ (u - x)‖ ^ 2) +
          (4 * |α₂|) ^ 2 * ((x 1 ^ 2 * ‖f x‖ ^ 2) * ‖ψ (u - x)‖ ^ 2) +
          ‖df x‖ ^ 2 * ‖ψ (u - x)‖ ^ 2 +
          ‖f x‖ ^ 2 * ‖dψ (u - x)‖ ^ 2)) volume :=
      (((i0.add i1).add i2).add i3).const_mul 4
    have hdh_sq_int : Integrable (fun x ↦ ‖dh x‖ ^ 2) volume :=
      hMaj_int.mono' (hdh_cont.aestronglyMeasurable.norm.pow 2)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdh_bound x)
    have hdh₂ : MemLp dh 2 volume :=
      (memLp_two_iff_integrable_sq_norm hdh_cont.aestronglyMeasurable).mpr hdh_sq_int
    have hderiv (x : EuclideanSpace ℝ (Fin 2)) :
        HasDerivAt (fun t : ℝ ↦ h (x + t • v)) (dh x) 0 := by
      have he₁ := hasDerivAt_exp_quad_line α₁ 0 quatI exp_smul_quatI x v
      have he₂ := hasDerivAt_exp_quad_line α₂ 1 quatJ exp_smul_quatJ x v
      have hfd := hasDerivAt_schwartz_line f v x
      have hψd_raw := hasDerivAt_schwartz_line ψ (-v) (u - x)
      have hψd : HasDerivAt (fun t : ℝ ↦ star (ψ (u - (x + t • v)))) (star (dψ (u - x))) 0 := by
        have hc := starQuatCLM.hasFDerivAt.comp_hasDerivAt 0 hψd_raw
        refine hc.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
        dsimp only [Function.comp_apply]
        congr 2
        rw [smul_neg]
        abel
      have hFd : HasDerivAt (fun t : ℝ ↦ F (x + t • v)) (dp x) 0 := by
        refine (hfd.mul hψd).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
          |>.congr_deriv ?_
        · exact windowedSliceSchwartz_apply f ψ u (x + t • v)
        · simp [dp, df]
      refine ((he₁.mul hFd).mul he₂).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ qlctInnerChirp_def M₁ M₂ h₁ h₂ F (x + t • v))
        |>.congr_deriv ?_
      simp [dh, e₁, e₂, de₁, de₂]
    have hqft_eq := integral_coord_sq_twoSidedQFT_eq s hh₁ hh₂ hdh₂ hderiv
    let σ := qlctScaleEquiv M₁ M₂ h₁ h₂
    let c : ℝ := 1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))
    have hsc_coord (w : EuclideanSpace ℝ (Fin 2)) :
        w s = 2 * Real.pi * B * σ w s := by
      fin_cases s <;> dsimp [B, σ] <;>
        simp only [qlctScaleEquiv_apply_zero, qlctScaleEquiv_apply_one]
      · field_simp [h₁]
      · field_simp [h₂]
    have hpt (w : EuclideanSpace ℝ (Fin 2)) :
        w s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2 =
          ((2 * Real.pi * B) ^ 2 * c ^ 2) * (σ w s ^ 2 * ‖twoSidedQFT h (σ w)‖ ^ 2) := by
      rw [qLCST_eq_twoSidedQLCT_windowedSliceSchwartz,
        twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT h₁ h₂ F w, norm_qlctOuterChirp,
        Function.comp_apply, hsc_coord w]
      dsimp only [c, h, F]
      ring
    have hpre : (1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))) ^ 2 *
        ((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|)) = 1 := by
      rw [one_div, inv_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀]
      positivity
    have hw_eq : (∫ w : EuclideanSpace ℝ (Fin 2),
          w s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) =
        B ^ 2 * ∫ x, ‖dh x‖ ^ 2 := by
      rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
        integral_comp_qlctScaleEquiv h₁ h₂ (fun ξ ↦ ξ s ^ 2 * ‖twoSidedQFT h ξ‖ ^ 2),
        smul_eq_mul]
      have hcan : ((2 * Real.pi * B) ^ 2 * c ^ 2) *
          ((2 * Real.pi) ^ 2 * (|M₁ 0 1| * |M₂ 0 1|) *
            ∫ ξ, ξ s ^ 2 * ‖twoSidedQFT h ξ‖ ^ 2) =
          B ^ 2 * ((2 * Real.pi) ^ 2 * ∫ ξ, ξ s ^ 2 * ‖twoSidedQFT h ξ‖ ^ 2) := by
        dsimp only [c]
        linear_combination (B ^ 2 * (2 * Real.pi) ^ 2 *
          (∫ ξ, ξ s ^ 2 * ‖twoSidedQFT h ξ‖ ^ 2)) * hpre
      rw [hcan, hqft_eq]
    rw [hw_eq]
    have hint_le := integral_mono hdh_sq_int hMaj_int hdh_bound
    dsimp only [dom]
    have hMaj_eq : (∫ x : EuclideanSpace ℝ (Fin 2),
        4 * ((4 * |α₁|) ^ 2 * ((x 0 ^ 2 * ‖f x‖ ^ 2) * ‖ψ (u - x)‖ ^ 2) +
          (4 * |α₂|) ^ 2 * ((x 1 ^ 2 * ‖f x‖ ^ 2) * ‖ψ (u - x)‖ ^ 2) +
          ‖df x‖ ^ 2 * ‖ψ (u - x)‖ ^ 2 +
          ‖f x‖ ^ 2 * ‖dψ (u - x)‖ ^ 2)) =
        4 * ((4 * |α₁|) ^ 2 * (∫ x, (x 0 ^ 2 * ‖f x‖ ^ 2) * ‖ψ (u - x)‖ ^ 2) +
          (4 * |α₂|) ^ 2 * (∫ x, (x 1 ^ 2 * ‖f x‖ ^ 2) * ‖ψ (u - x)‖ ^ 2) +
          (∫ x, ‖df x‖ ^ 2 * ‖ψ (u - x)‖ ^ 2) +
          (∫ x, ‖f x‖ ^ 2 * ‖dψ (u - x)‖ ^ 2)) := by
      have s1 := integral_add ((i0.add i1).add i2) i3
      have s2 := integral_add (i0.add i1) i2
      have s3 := integral_add i0 i1
      dsimp only [Pi.add_apply] at s1 s2 s3
      rw [integral_const_mul, s1, s2, s3, integral_const_mul, integral_const_mul]
    have hmul_le := mul_le_mul_of_nonneg_left hint_le (sq_nonneg B)
    rw [hMaj_eq] at hmul_le
    linarith

/-- **Unconditional Schwartz specialization of `heisenberg_qLCST_iterated`**: requires no separate
spatial or frequency second-moment hypotheses. -/
theorem heisenberg_qLCST_schwartz {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0) (s : Fin 2)
    (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    let B := if s = 0 then M₁ 0 1 else M₂ 0 1
    (|B| * Real.sqrt (windowEnergy ψ) / 2) * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ≤
      Real.sqrt (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
          w s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) *
        Real.sqrt (∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2) :=
  heisenberg_qLCST_iterated h₁ h₂ s (f.memLp 2 volume) (ψ.memLp 2 volume)
    (integrable_coord_sq_mul_norm_sq_schwartz s f)
    (integrable_coord_sq_mul_norm_qLCST_sq_prod h₁ h₂ s f ψ)

private lemma integrable_indicator_ball_abs_log_norm :
    Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
      (fun w ↦ |Real.log ‖w‖|)) volume := by
  rw [integrable_polar_euclideanFinTwo_iff]
  have hdom : IntegrableOn
      ((Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi).indicator (fun _ : ℝ × ℝ ↦ (2 : ℝ)))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    have hfin : volume (Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
    exact ((integrableOn_const hfin).integrable_indicator
      (measurableSet_Ioo.prod measurableSet_Ioo)).integrableOn
  have hm : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ p.1 • (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        (fun w ↦ |Real.log ‖w‖|) (polarVec2D p.1 p.2))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) := by
    have hind : Measurable ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        (fun w ↦ |Real.log ‖w‖|)) :=
      (continuous_abs.measurable.comp
        (Real.measurable_log.comp continuous_norm.measurable)).indicator measurableSet_ball
    exact (measurable_fst.smul (hind.comp continuous_polarVec2D.measurable)).aestronglyMeasurable
  refine hdom.mono' hm ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
  have hr : 0 < p.1 := hp.1
  rw [smul_eq_mul]
  by_cases hr1 : p.1 < 1
  · have hmem_ball : polarVec2D p.1 p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_polarVec2D_of_nonneg hr.le]
      exact hr1
    have hmem_Ioo : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hr, hr1⟩, hp.2⟩
    rw [Set.indicator_of_mem hmem_ball, Set.indicator_of_mem hmem_Ioo,
      norm_polarVec2D_of_nonneg hr.le, Real.norm_of_nonneg (by positivity),
      abs_of_neg (Real.log_neg hr hr1), ← Real.log_inv]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
    have hmul := mul_le_mul_of_nonneg_left hlog hr.le
    rw [mul_sub, mul_inv_cancel₀ hr.ne', mul_one] at hmul
    linarith
  · have hnot_ball : polarVec2D p.1 p.2 ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_polarVec2D_of_nonneg hr.le]
      exact hr1
    have hnot_Ioo : p ∉ Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hr1 h.1.2
    rw [Set.indicator_of_notMem hnot_ball, Set.indicator_of_notMem hnot_Ioo, mul_zero, norm_zero]

/-- **Joint logarithmic frequency-moment integrability** of `qLCST` on
`𝓢(EuclideanSpace ℝ (Fin 2), ℍ)` for `M₁ 0 1 ≠ 0`, `M₂ 0 1 ≠ 0`. -/
theorem integrable_log_norm_mul_norm_qLCST_sq_prod
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log ‖p.2‖ * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2)
      (volume.prod volume) := by
  let c₀ : ℝ := 1 / (2 * Real.pi * Real.sqrt (|M₁ 0 1| * |M₂ 0 1|))
  let U : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦
    (c₀ ^ 2 * ∫ x, ‖f x‖) * ∫ x, ‖f x‖ * ‖ψ (u - x)‖ ^ 2
  have hU_int : Integrable U volume :=
    (integrable_mul_norm_sub_sq_prod f.integrable.norm
      (ψ.memLp 2 volume)).integral_prod_left.const_mul (c₀ ^ 2 * ∫ x, ‖f x‖)
  have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.2 0 ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2 +
        p.2 1 ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2 +
        U p.1 * (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
          (fun w ↦ |Real.log ‖w‖|) p.2) (volume.prod volume) :=
    ((integrable_coord_sq_mul_norm_qLCST_sq_prod h₁ h₂ 0 f ψ).add
      (integrable_coord_sq_mul_norm_qLCST_sq_prod h₁ h₂ 1 f ψ)).add
      (hU_int.mul_prod integrable_indicator_ball_abs_log_norm)
  have hm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        Real.log ‖p.2‖ * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((Real.measurable_log.comp (continuous_norm.comp continuous_snd).measurable).mul
      (((continuous_qLCST_of_memLp M₁ M₂ h₁ h₂ (f.memLp 2 volume) (ψ.memLp 2 volume)).norm.pow
        2).measurable)).aestronglyMeasurable
  refine hdom.mono' hm (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  have hU_nn : 0 ≤ U p.1 := mul_nonneg (mul_nonneg (sq_nonneg _)
    (integral_nonneg fun _ ↦ norm_nonneg _)) (integral_nonneg fun _ ↦ by positivity)
  have hind_nn : 0 ≤ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
      (fun w ↦ |Real.log ‖w‖|) p.2 :=
    Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) p.2
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hw0 : p.2 = 0
  · rw [show |Real.log ‖p.2‖| = 0 by rw [hw0, norm_zero, Real.log_zero, abs_zero], zero_mul]
    have hnn0 : 0 ≤ p.2 0 ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2 +
        p.2 1 ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2 := by positivity
    linarith [mul_nonneg hU_nn hind_nn]
  by_cases hw1 : ‖p.2‖ < 1
  · have hmem : p.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hw1
    rw [Set.indicator_of_mem hmem]
    have hq_le : ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ≤
        c₀ * ∫ x, ‖f x‖ * ‖ψ (p.1 - x)‖ := by
      rw [qLCST_eq_twoSidedQLCT]
      refine (norm_twoSidedQLCT_le M₁ M₂ h₁ h₂ _ p.2).trans_eq ?_
      dsimp only [c₀]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [norm_mul, Quaternion.norm_star])
    have hw_int : Integrable (fun x ↦ ‖f x‖ * ‖ψ (p.1 - x)‖ ^ 2) volume := by
      refine (f.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 ψ ^ 2)).mono'
        (f.integrable.norm.aestronglyMeasurable.mul
          (((ψ.continuous.comp (continuous_const.sub continuous_id)).norm.pow
            2).aestronglyMeasurable))
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (norm_nonneg _)
      simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 0 0 ψ (p.1 - x)
    have hcs := (integral_sqrt_mul_sqrt_le (fun x ↦ norm_nonneg (f x))
      (fun x ↦ mul_nonneg (norm_nonneg (f x)) (sq_nonneg _)) f.integrable.norm hw_int).2
    have hcs_eq : (∫ x, Real.sqrt ‖f x‖ * Real.sqrt (‖f x‖ * ‖ψ (p.1 - x)‖ ^ 2)) =
        ∫ x, ‖f x‖ * ‖ψ (p.1 - x)‖ := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), ← mul_assoc,
        Real.mul_self_sqrt (norm_nonneg _)]
    rw [hcs_eq] at hcs
    have hsq_le : ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2 ≤ U p.1 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hq_le 2
      have h2 := pow_le_pow_left₀ (integral_nonneg fun _ ↦ by positivity) hcs 2
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ norm_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)] at h2
      calc ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2
          ≤ c₀ ^ 2 * (∫ x, ‖f x‖ * ‖ψ (p.1 - x)‖) ^ 2 := by rw [← mul_pow]; exact h1
        _ ≤ c₀ ^ 2 * ((∫ x, ‖f x‖) * ∫ x, ‖f x‖ * ‖ψ (p.1 - x)‖ ^ 2) := by gcongr
        _ = U p.1 := by dsimp only [U]; ring
    have hmul_le : |Real.log ‖p.2‖| * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2 ≤
        U p.1 * |Real.log ‖p.2‖| := by
      rw [mul_comm (U p.1)]
      exact mul_le_mul_of_nonneg_left hsq_le (abs_nonneg _)
    have hnn0 : 0 ≤ p.2 0 ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2 +
        p.2 1 ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖ ^ 2 := by positivity
    linarith
  · have hw_ge : 1 ≤ ‖p.2‖ := le_of_not_gt hw1
    have hlog_le : |Real.log ‖p.2‖| ≤ p.2 0 ^ 2 + p.2 1 ^ 2 := by
      rw [abs_of_nonneg (Real.log_nonneg hw_ge)]
      have h1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos hw_ge)
      have h2 : ‖p.2‖ - 1 ≤ ‖p.2‖ ^ 2 := by nlinarith
      have h3 : ‖p.2‖ ^ 2 = p.2 0 ^ 2 + p.2 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
      linarith
    have hmul_le := mul_le_mul_of_nonneg_right hlog_le
      (sq_nonneg ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f p.1 p.2‖)
    rw [add_mul] at hmul_le
    linarith [mul_nonneg hU_nn hind_nn]

/-- **Repaired logarithmic uncertainty principle for the Q-LCST**: for `M₁, M₂ ∈ SL(2, ℝ)` with
`M₁ 0 1 ≠ 0` and `M₂ 0 1 ≠ 0` and `f, ψ ∈ 𝓢(ℝ², ℍ)`, logarithmic uncertainty holds with the
sharp matrix-dependent constant `Γ'(1/2)/Γ(1/2) + ln 2 + ln min(|M₁ 0 1|, |M₂ 0 1|)`. -/
theorem logarithmic_uncertainty_qLCST {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) + Real.log 2 +
          Real.log (min |M₁ 0 1| |M₂ 0 1|)) *
        windowEnergy ψ * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ≤
      (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
          Real.log ‖w‖ * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) +
        windowEnergy ψ * (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) := by
  let D : ℝ := deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) + Real.log 2 +
    Real.log (min |M₁ 0 1| |M₂ 0 1|)
  obtain ⟨hM_int, hM_val⟩ := plancherel_qLCST_aux h₁ h₂ (f.memLp 2 volume) (ψ.memLp 2 volume)
  have hW_int : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      ∫ w : EuclideanSpace ℝ (Fin 2),
        Real.log ‖w‖ * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) volume :=
    (integrable_log_norm_mul_norm_qLCST_sq_prod h₁ h₂ f ψ).integral_prod_left
  have hX_raw := (integrable_mul_norm_sub_sq_prod (integrable_log_norm_mul_norm_sq_quat f)
    (ψ.memLp 2 volume)).integral_prod_left
  have hX_eq (u : EuclideanSpace ℝ (Fin 2)) :
      (∫ x : EuclideanSpace ℝ (Fin 2),
          Real.log ‖x‖ * ‖twoSidedQLCTInv M₁ M₂ h₁ h₂
            (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x‖ ^ 2) =
        ∫ x : EuclideanSpace ℝ (Fin 2), (Real.log ‖x‖ * ‖f x‖ ^ 2) * ‖ψ (u - x)‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [twoSidedQLCTInv_qLCST_schwartz h₁ h₂ f ψ u x, norm_mul,
        Quaternion.norm_star, mul_pow, mul_assoc])
  have hX_int : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      ∫ x : EuclideanSpace ℝ (Fin 2),
        Real.log ‖x‖ * ‖twoSidedQLCTInv M₁ M₂ h₁ h₂
          (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x‖ ^ 2) volume :=
    hX_raw.congr (Eventually.of_forall fun u ↦ (hX_eq u).symm)
  have hpt_u (u : EuclideanSpace ℝ (Fin 2)) :
      D * (∫ w : EuclideanSpace ℝ (Fin 2), ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) ≤
        (∫ w : EuclideanSpace ℝ (Fin 2),
            Real.log ‖w‖ * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) +
          ∫ x : EuclideanSpace ℝ (Fin 2),
            Real.log ‖x‖ * ‖twoSidedQLCTInv M₁ M₂ h₁ h₂
              (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x‖ ^ 2 := by
    let F := windowedSliceSchwartz f ψ u
    have hbeck := beckner_logarithmic_uncertainty_twoSidedQLCT h₁ h₂ F
    have hpl := integral_norm_twoSidedQLCT_sq h₁ h₂ F.integrable (F.memLp 2 volume)
    have hslice : qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u = twoSidedQLCT M₁ M₂ h₁ h₂ F :=
      funext (qLCST_eq_twoSidedQLCT_windowedSliceSchwartz M₁ M₂ h₁ h₂ f ψ u)
    have hinv_x : (∫ x : EuclideanSpace ℝ (Fin 2),
          Real.log ‖x‖ * ‖twoSidedQLCTInv M₁ M₂ h₁ h₂
            (qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u) x‖ ^ 2) =
        ∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖F x‖ ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [F]; rw [twoSidedQLCTInv_qLCST_schwartz h₁ h₂ f ψ u x,
          windowedSliceSchwartz_apply])
    rw [hinv_x, hslice, hpl]; linarith
  have hint := integral_mono (hM_int.const_mul D) (hW_int.add hX_int) hpt_u
  dsimp only [Pi.add_apply] at hint
  rw [integral_const_mul, hM_val, integral_add hW_int hX_int,
    ← log_weighted_norm_sq_twoSidedQLCTInv_qLCST h₁ h₂ f ψ] at hint
  linarith

/-- **Literal-constant regime for the logarithmic uncertainty principle**: when
`1 / 4 ≤ min |M₁ 0 1| |M₂ 0 1|` (in particular for
`M₁ = M₂ = Matrix.SpecialLinearGroup.fourierMatrix`, where `|B₁| = |B₂| = 1`), logarithmic
uncertainty holds with `Γ'(1/2) / Γ(1/2) - ln 2`. -/
theorem logarithmic_uncertainty_qLCST_paper_const
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hB : 1 / 4 ≤ min |M₁ 0 1| |M₂ 0 1|)
    (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) :
    let h₁ : M₁ 0 1 ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hB) (min_le_left _ _))
    let h₂ : M₂ 0 1 ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hB) (min_le_right _ _))
    (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log 2) *
        windowEnergy ψ * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) ≤
      (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
          Real.log ‖w‖ * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) +
        windowEnergy ψ * (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) := by
  intro h₁ h₂
  have hlog : Real.log (1 / 4) ≤ Real.log (min |M₁ 0 1| |M₂ 0 1|) :=
    Real.log_le_log (by positivity) hB
  have hlog4 : Real.log (1 / 4) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  have hconst : deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log 2 ≤
      deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) + Real.log 2 +
        Real.log (min |M₁ 0 1| |M₂ 0 1|) := by linarith
  have hprod_nn : 0 ≤ windowEnergy ψ * ∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2 :=
    mul_nonneg (windowEnergy_nonneg ψ) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hle : (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log 2) *
        windowEnergy ψ * (∫ x, ‖f x‖ ^ 2) ≤
      (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) + Real.log 2 +
          Real.log (min |M₁ 0 1| |M₂ 0 1|)) *
        windowEnergy ψ * (∫ x, ‖f x‖ ^ 2) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hconst hprod_nn
  exact hle.trans (logarithmic_uncertainty_qLCST h₁ h₂ f ψ)

/-- **Normalized logarithmic uncertainty inequality**: logarithmic uncertainty inequality for
`L²`-normalized signals `∫ x, ‖f x‖² = 1` with the sharp matrix-dependent constant. -/
theorem logarithmic_uncertainty_qLCST_normalized
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
    (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (hnorm : (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) = 1) :
    (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) + Real.log 2 +
          Real.log (min |M₁ 0 1| |M₂ 0 1|)) * windowEnergy ψ ≤
      (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
          Real.log ‖w‖ * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) +
        windowEnergy ψ * (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) := by
  simpa [hnorm] using logarithmic_uncertainty_qLCST h₁ h₂ f ψ

/-- **Normalized logarithmic uncertainty inequality (literal constant)**: specialization of
`logarithmic_uncertainty_qLCST_paper_const` to `L²`-normalized signals when
`1 / 4 ≤ min |M₁ 0 1| |M₂ 0 1|`. -/
theorem logarithmic_uncertainty_qLCST_normalized_paper_const
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ}
    (hB : 1 / 4 ≤ min |M₁ 0 1| |M₂ 0 1|)
    (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ))
    (hnorm : (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) = 1) :
    let h₁ : M₁ 0 1 ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hB) (min_le_left _ _))
    let h₂ : M₂ 0 1 ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hB) (min_le_right _ _))
    (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log 2) * windowEnergy ψ ≤
      (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
          Real.log ‖w‖ * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) +
        windowEnergy ψ * (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) := by
  intro h₁ h₂
  simpa [hnorm] using logarithmic_uncertainty_qLCST_paper_const hB f ψ

/-! ### 5. Genuine Schwartz counterexamples for omitted matrix parameters -/

private def sl2AntidiagMat (b : ℝ) (hb : b ≠ 0) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 1 => b | 1, 0 => -b⁻¹ | _, _ => 0, by rw [Matrix.det_fin_two]; simp [hb]⟩

private lemma sl2AntidiagMat_zero_zero (b : ℝ) (hb : b ≠ 0) :
    sl2AntidiagMat b hb 0 0 = 0 := rfl
private lemma sl2AntidiagMat_zero_one (b : ℝ) (hb : b ≠ 0) :
    sl2AntidiagMat b hb 0 1 = b := rfl
private lemma sl2AntidiagMat_one_one (b : ℝ) (hb : b ≠ 0) :
    sl2AntidiagMat b hb 1 1 = 0 := rfl

private lemma norm_qLCST_sl2AntidiagMat {b : ℝ} (hb_pos : 0 < b)
    (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)) (u w : EuclideanSpace ℝ (Fin 2)) :
    let M := sl2AntidiagMat b hb_pos.ne'
    let hM : M 0 1 ≠ 0 := by rw [sl2AntidiagMat_zero_one]; exact hb_pos.ne'
    let FM := Matrix.SpecialLinearGroup.fourierMatrix
    let hF0 : FM 0 1 ≠ 0 := by simp [FM]
    ‖qLCST (fun t _ ↦ ψ t) M M hM hM f u w‖ =
      b⁻¹ * ‖qLCST (fun t _ ↦ ψ t) FM FM hF0 hF0 f u (b⁻¹ • w)‖ := by
  intro M hM FM hF0
  let F := windowedSliceSchwartz f ψ u
  have hinM : qlctInnerChirp M M hM hM F = F := by
    funext x; simp [qlctInnerChirp_def, M, sl2AntidiagMat_zero_zero]
  have hinF : qlctInnerChirp FM FM hF0 hF0 F = F := by
    funext x; simp [qlctInnerChirp_def, FM]
  have hsc : qlctScaleEquiv M M hM hM w = qlctScaleEquiv FM FM hF0 hF0 (b⁻¹ • w) := by
    ext i; fin_cases i <;>
      simp [M, FM, sl2AntidiagMat_zero_one, div_eq_inv_mul, mul_assoc, mul_left_comm]
  rw [qLCST_eq_twoSidedQLCT_windowedSliceSchwartz, qLCST_eq_twoSidedQLCT_windowedSliceSchwartz,
    twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT hM hM F w,
    twoSidedQLCT_eq_qlctOuterChirp_twoSidedQFT hF0 hF0 F (b⁻¹ • w),
    norm_qlctOuterChirp, norm_qlctOuterChirp, Function.comp_apply, Function.comp_apply,
    hinM, hinF, hsc, sl2AntidiagMat_zero_one, abs_of_pos hb_pos, Real.sqrt_mul_self hb_pos.le]
  simp only [FM, Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one, abs_one, mul_one,
    Real.sqrt_one]
  field_simp [hb_pos.ne', Real.two_pi_pos.ne']

private def stdGaussianQuat : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (Real.pi : ℂ))
    (by simpa using Real.pi_pos)).postcompCLM (coeRealCLM.comp Complex.reCLM)

private lemma stdGaussianQuat_apply (x : EuclideanSpace ℝ (Fin 2)) :
    stdGaussianQuat x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ) := by
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos)
  change ((g x).re : ℍ) = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℍ)
  congr 1; rw [SchwartzMap.gaussian_apply]
  have hre : -(Real.pi : ℂ) * ((‖x‖ : ℂ) ^ 2) = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hre, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma integral_stdGaussianQuat :
    ∫ t : EuclideanSpace ℝ (Fin 2), stdGaussianQuat t = 1 := by
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos)
  have hg_int : ∫ t : EuclideanSpace ℝ (Fin 2), g t = 1 := by
    have h := GaussianFourier.integral_cexp_neg_mul_sq_norm
      (V := EuclideanSpace ℝ (Fin 2)) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    have hdiv : (Real.pi : ℂ) / (Real.pi : ℂ) = 1 :=
      div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [hfin, hdiv] at h
    simpa [g, SchwartzMap.gaussian_apply] using h
  have hcomm := (coeRealCLM.comp Complex.reCLM).integral_comp_comm (g.integrable (μ := volume))
  change ∫ t, (coeRealCLM.comp Complex.reCLM) (g t) = 1
  rw [hcomm, hg_int]; simp [coeRealCLM, Algebra.linearMap_apply]

private lemma windowEnergy_stdGaussianQuat :
    windowEnergy stdGaussianQuat = 1 / 2 := by
  let g : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 2)) (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos)
  have hnorm (t : EuclideanSpace ℝ (Fin 2)) : ‖stdGaussianQuat t‖ = ‖g t‖ := by
    rw [stdGaussianQuat_apply, norm_coe, Real.norm_of_nonneg (Real.exp_pos _).le,
      SchwartzMap.gaussian_apply, Complex.norm_exp]
    have hre : (-(Real.pi : ℂ) * ((‖t‖ : ℂ) ^ 2)).re = -Real.pi * ‖t‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]
  have hge : (∫ t : EuclideanSpace ℝ (Fin 2), ‖stdGaussianQuat t‖ ^ 2) =
      ∫ t : EuclideanSpace ℝ (Fin 2), ‖g t‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only; rw [hnorm t])
  rw [windowEnergy_def, hge]; dsimp only [g]
  rw [SchwartzMap.integral_norm_gaussian_sq Real.pi_pos]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hdiv : Real.pi / (2 * Real.pi) = 1 / 2 := by field_simp [Real.pi_ne_zero]
  rw [hfin, hdiv]; norm_num

private def normGaussianQuat : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ) :=
  Real.sqrt 2 • stdGaussianQuat

private lemma integral_norm_normGaussianQuat_sq :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖normGaussianQuat x‖ ^ 2 = 1 := by
  have hpt (x : EuclideanSpace ℝ (Fin 2)) :
      ‖normGaussianQuat x‖ ^ 2 = 2 * ‖stdGaussianQuat x‖ ^ 2 := by
    change ‖Real.sqrt 2 • stdGaussianQuat x‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, Real.sq_sqrt zero_le_two]
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_const_mul,
    ← windowEnergy_def, windowEnergy_stdGaussianQuat]; norm_num

private lemma integral_comp_inv_smul_finTwo {b : ℝ} (hb_pos : 0 < b)
    (G : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∫ w : EuclideanSpace ℝ (Fin 2), G (b⁻¹ • w)) =
      b ^ 2 * ∫ η : EuclideanSpace ℝ (Fin 2), G η := by
  rw [Measure.integral_comp_smul volume G b⁻¹]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [hfin, inv_pow, inv_inv, abs_of_pos (pow_pos hb_pos 2), smul_eq_mul]

/-- **Sharpness counterexample for the directional Heisenberg constant**: no positive constant
`c > 0` independent of `M₁, M₂ ∈ SL(2, ℝ)` can replace `|B_s|` in the Q-LCST Heisenberg
inequality. For every `c > 0` and `s : Fin 2`, there exist non-degenerate `M₁, M₂ ∈ SL(2, ℝ)` and
normalized Schwartz `f, ψ` (`∫ ψ = 1`, `0 < windowEnergy ψ`, `∫ ‖f‖² = 1`) violating the
inequality with constant `c`. -/
theorem heisenberg_qLCST_no_matrix_independent_const {c : ℝ} (hc : 0 < c) (s : Fin 2) :
    ∃ (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
      (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)),
        (∫ t : EuclideanSpace ℝ (Fin 2), ψ t) = 1 ∧
        0 < windowEnergy ψ ∧
        (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) = 1 ∧
        Real.sqrt (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
            w s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) *
          Real.sqrt (∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2) <
          (c * Real.sqrt (windowEnergy ψ) / 2) *
            (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) := by
  let FM := Matrix.SpecialLinearGroup.fourierMatrix
  have hF0 : FM 0 1 ≠ 0 := by simp [FM]
  let f := normGaussianQuat
  let ψ := stdGaussianQuat
  let I₀ : ℝ := ∫ u : EuclideanSpace ℝ (Fin 2), ∫ η : EuclideanSpace ℝ (Fin 2),
    η s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) FM FM hF0 hF0 f u η‖ ^ 2
  let X₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), x s ^ 2 * ‖f x‖ ^ 2
  let K₀ : ℝ := Real.sqrt I₀ * Real.sqrt X₀
  have hΛ : windowEnergy ψ = 1 / 2 := windowEnergy_stdGaussianQuat
  have hΛ_pos : 0 < windowEnergy ψ := by rw [hΛ]; norm_num
  let target : ℝ := c * Real.sqrt (windowEnergy ψ) / 2
  have htarget_pos : 0 < target := by dsimp [target]; positivity
  let b : ℝ := (target / 2) / (K₀ + 1)
  have hb_pos : 0 < b := by dsimp [b]; positivity
  let M := sl2AntidiagMat b hb_pos.ne'
  have hM : M 0 1 ≠ 0 := by rw [sl2AntidiagMat_zero_one]; exact hb_pos.ne'
  refine ⟨M, M, hM, hM, f, ψ, integral_stdGaussianQuat, hΛ_pos,
    integral_norm_normGaussianQuat_sq, ?_⟩
  have hscale_u (u : EuclideanSpace ℝ (Fin 2)) :
      (∫ w : EuclideanSpace ℝ (Fin 2), w s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M M hM hM f u w‖ ^ 2) =
        b ^ 2 * ∫ η : EuclideanSpace ℝ (Fin 2),
          η s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) FM FM hF0 hF0 f u η‖ ^ 2 := by
    have hpt (w : EuclideanSpace ℝ (Fin 2)) :
        w s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M M hM hM f u w‖ ^ 2 =
          (b⁻¹ • w) s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) FM FM hF0 hF0 f u (b⁻¹ • w)‖ ^ 2 := by
      rw [norm_qLCST_sl2AntidiagMat hb_pos f ψ u w, PiLp.smul_apply, smul_eq_mul,
        mul_pow, mul_pow]; ring
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_comp_inv_smul_finTwo hb_pos
      (fun η ↦ η s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) FM FM hF0 hF0 f u η‖ ^ 2)]
  have hI_scale : (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
        w s ^ 2 * ‖qLCST (fun t _ ↦ ψ t) M M hM hM f u w‖ ^ 2) = b ^ 2 * I₀ := by
    simp_rw [hscale_u]; exact integral_const_mul (b ^ 2) _
  rw [hI_scale, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb_pos.le,
    integral_norm_normGaussianQuat_sq, mul_one]
  change b * Real.sqrt I₀ * Real.sqrt X₀ < target
  have hle : b * K₀ ≤ b * (K₀ + 1) := by nlinarith
  have hval : b * (K₀ + 1) = target / 2 := div_mul_cancel₀ (target / 2) (by positivity)
  linarith [show b * Real.sqrt I₀ * Real.sqrt X₀ = b * K₀ by ring]

/-- **Genuine Schwartz counterexample refuting the logarithmic uncertainty inequality without
`ln min(|B₁|, |B₂|)`**: there exist non-degenerate `M₁, M₂ ∈ SL(2, ℝ)` and normalized Schwartz
signal and window `f, ψ` (`∫ ψ = 1`, `0 < windowEnergy ψ`, `∫ ‖f‖² = 1`) for which the
logarithmic uncertainty sum is strictly smaller than
`(Γ'(1/2)/Γ(1/2) - ln 2) * windowEnergy ψ * ∫ ‖f‖²`. -/
theorem logarithmic_uncertainty_qLCST_lt_paper_const_example :
    ∃ (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ)
      (h₁ : M₁ 0 1 ≠ 0) (h₂ : M₂ 0 1 ≠ 0)
      (f ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℍ)),
        (∫ t : EuclideanSpace ℝ (Fin 2), ψ t) = 1 ∧
        0 < windowEnergy ψ ∧
        (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) = 1 ∧
        (∫ u : EuclideanSpace ℝ (Fin 2), ∫ w : EuclideanSpace ℝ (Fin 2),
            Real.log ‖w‖ * ‖qLCST (fun t _ ↦ ψ t) M₁ M₂ h₁ h₂ f u w‖ ^ 2) +
          windowEnergy ψ * (∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2) <
        (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log 2) *
          windowEnergy ψ * (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) := by
  let FM := Matrix.SpecialLinearGroup.fourierMatrix
  have hF0 : FM 0 1 ≠ 0 := by simp [FM]
  let f := normGaussianQuat
  let ψ := stdGaussianQuat
  have hΛ : windowEnergy ψ = 1 / 2 := windowEnergy_stdGaussianQuat
  have hΛ_pos : 0 < windowEnergy ψ := by rw [hΛ]; norm_num
  have hf_norm : (∫ x : EuclideanSpace ℝ (Fin 2), ‖f x‖ ^ 2) = 1 :=
    integral_norm_normGaussianQuat_sq
  let L₀ : ℝ := ∫ u : EuclideanSpace ℝ (Fin 2), ∫ η : EuclideanSpace ℝ (Fin 2),
    Real.log ‖η‖ * ‖qLCST (fun t _ ↦ ψ t) FM FM hF0 hF0 f u η‖ ^ 2
  let X_log : ℝ := windowEnergy ψ * ∫ x : EuclideanSpace ℝ (Fin 2), Real.log ‖x‖ * ‖f x‖ ^ 2
  let D_paper : ℝ := deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log 2
  let t : ℝ := (D_paper * windowEnergy ψ - L₀ - X_log - 1) / windowEnergy ψ
  let b : ℝ := Real.exp t
  have hb_pos : 0 < b := Real.exp_pos t
  let M := sl2AntidiagMat b hb_pos.ne'
  have hM : M 0 1 ≠ 0 := by rw [sl2AntidiagMat_zero_one]; exact hb_pos.ne'
  refine ⟨M, M, hM, hM, f, ψ, integral_stdGaussianQuat, hΛ_pos, hf_norm, ?_⟩
  have hzero_ae : ∀ᵐ w : EuclideanSpace ℝ (Fin 2) ∂volume, w ≠ 0 := by
    rw [ae_iff]; simp only [Classical.not_not]; exact measure_singleton 0
  have hscale_u (u : EuclideanSpace ℝ (Fin 2)) :
      (∫ w : EuclideanSpace ℝ (Fin 2),
          Real.log ‖w‖ * ‖qLCST (fun t _ ↦ ψ t) M M hM hM f u w‖ ^ 2) =
        Real.log b *
            (∫ η : EuclideanSpace ℝ (Fin 2), ‖qLCST (fun t _ ↦ ψ t) FM FM hF0 hF0 f u η‖ ^ 2) +
          ∫ η : EuclideanSpace ℝ (Fin 2),
            Real.log ‖η‖ * ‖qLCST (fun t _ ↦ ψ t) FM FM hF0 hF0 f u η‖ ^ 2 := by
    let QF := qLCST (fun t _ ↦ ψ t) FM FM hF0 hF0 f u
    have hQF_sch : QF = twoSidedQLCTSchwartz FM FM hF0 hF0 (windowedSliceSchwartz f ψ u) := by
      funext η; dsimp only [QF]
      rw [qLCST_eq_twoSidedQLCT_windowedSliceSchwartz, twoSidedQLCTSchwartz_apply]
    have hQF_sq : Integrable (fun η ↦ ‖QF η‖ ^ 2) volume := by
      rw [hQF_sch]
      exact ((twoSidedQLCTSchwartz FM FM hF0 hF0
        (windowedSliceSchwartz f ψ u)).memLp 2 volume).integrable_norm_pow two_ne_zero
    have hQF_log : Integrable (fun η ↦ Real.log ‖η‖ * ‖QF η‖ ^ 2) volume := by
      rw [hQF_sch]; exact integrable_log_norm_mul_norm_sq_quat _
    have hae : (fun w : EuclideanSpace ℝ (Fin 2) ↦
          Real.log ‖w‖ * ‖qLCST (fun t _ ↦ ψ t) M M hM hM f u w‖ ^ 2) =ᵐ[volume]
        fun w ↦ (Real.log b * b⁻¹ ^ 2) * ‖QF (b⁻¹ • w)‖ ^ 2 +
          b⁻¹ ^ 2 * (Real.log ‖b⁻¹ • w‖ * ‖QF (b⁻¹ • w)‖ ^ 2) := by
      refine hzero_ae.mono fun w hw0 ↦ ?_
      dsimp only [QF]
      have hnw : ‖w‖ = b * ‖b⁻¹ • w‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), ← mul_assoc,
          mul_inv_cancel₀ hb_pos.ne', one_mul]
      have hnb_ne : ‖b⁻¹ • w‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (smul_ne_zero (inv_ne_zero hb_pos.ne') hw0)
      rw [norm_qLCST_sl2AntidiagMat hb_pos f ψ u w, mul_pow, hnw,
        Real.log_mul hb_pos.ne' hnb_ne]; ring
    have i1 := (hQF_sq.comp_smul (inv_ne_zero hb_pos.ne')).const_mul (Real.log b * b⁻¹ ^ 2)
    have i2 := (hQF_log.comp_smul (inv_ne_zero hb_pos.ne')).const_mul (b⁻¹ ^ 2)
    rw [integral_congr_ae hae, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_comp_inv_smul_finTwo hb_pos (fun η ↦ ‖QF η‖ ^ 2),
      integral_comp_inv_smul_finTwo hb_pos (fun η ↦ Real.log ‖η‖ * ‖QF η‖ ^ 2)]
    have hcan : b⁻¹ ^ 2 * b ^ 2 = 1 := by field_simp [hb_pos.ne']
    linear_combination (Real.log b * (∫ η, ‖QF η‖ ^ 2) +
      ∫ η, Real.log ‖η‖ * ‖QF η‖ ^ 2) * hcan
  obtain ⟨hM_int, hM_val⟩ := plancherel_qLCST_aux hF0 hF0 (f.memLp 2 volume) (ψ.memLp 2 volume)
  have hL_int : Integrable (fun u : EuclideanSpace ℝ (Fin 2) ↦
      ∫ η : EuclideanSpace ℝ (Fin 2),
        Real.log ‖η‖ * ‖qLCST (fun t _ ↦ ψ t) FM FM hF0 hF0 f u η‖ ^ 2) volume :=
    (integrable_log_norm_mul_norm_qLCST_sq_prod hF0 hF0 f ψ).integral_prod_left
  simp_rw [hscale_u]
  rw [integral_add (hM_int.const_mul (Real.log b)) hL_int, integral_const_mul, hM_val, hf_norm,
    mul_one, mul_one]
  change Real.log (Real.exp t) * windowEnergy ψ + L₀ + X_log < D_paper * windowEnergy ψ
  rw [Real.log_exp]
  have ht_mul : t * windowEnergy ψ = D_paper * windowEnergy ψ - L₀ - X_log - 1 :=
    div_mul_cancel₀ _ hΛ_pos.ne'
  linarith

end Papers.arxiv_2110_02170

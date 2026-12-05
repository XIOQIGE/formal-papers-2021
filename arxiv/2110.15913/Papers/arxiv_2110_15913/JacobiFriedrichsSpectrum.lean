module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15913.AbstractDonoghue
public import Papers.arxiv_2110_15913.JacobiBoundary
public import Papers.arxiv_2110_15913.JacobiTable1Limits

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Discrete Eigenbases, Friedrichs Spectra, and Strict Positivity of Jacobi Operators

This module constructs unitary weight-flipping isometries (`jacobiFlipRightIso`,
`jacobiFlipLeftIso`, `jacobiFlipBothIso`) on `jacobiHilbert α β`, transports the orthonormal Jacobi
polynomial `HilbertBasis` across all four Table 1 quasi-rational eigensolution families, and deduces
under standard Lean axioms:

1. **Exact discrete Friedrichs spectra and lower bounds in the two-limit-circle case**
   (`α, β ∈ (-1, 1)`):
   - Strict positivity `(jacobiMinOp α β).HasLowerBound ε` (`ε > 0`) and `0 ∈ ρ(T_{0,0,α,β})` across
     all five Krein–von Neumann parameter regimes of `(6.18)` (`main.tex` lines 1212–1235).
   - `0 ∈ σ(T_{F,α,β})` and non-strict-positivity of `jacobiMinOp α β` across all four remaining
     cases `α, β ∈ [0, 1)` (`main.tex` lines 1239–1242).
2. **Exact discrete Friedrichs spectra in the one-limit-point case** (`α ∉ (-1, 1)`, `β ∈ (-1, 1)`):
   all six eigenvalue formulas `(I)`–`(VI)` in `(6.27)`–`(6.32)` (`main.tex` lines 1274–1352), valid
   for all `α ∈ (-∞, -1] ∪ [1, ∞)` including integer `α`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Polynomial Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LinearPMap NNReal Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Monotonicity of Lower Bounds and Weight-Multiplier Isometries -/

/-- Any lower bound of an extension `B` is inherited by any restriction `A ≤ B`. -/
theorem hasLowerBound_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →ₗ.[ℂ] H} (hAB : A ≤ B) {γ : ℝ} (hB : B.HasLowerBound γ) :
    A.HasLowerBound γ := fun x ↦ by
  have hx := hB ⟨(x : H), hAB.1 x.2⟩
  rwa [← hAB.2 (x := x) (y := ⟨(x : H), hAB.1 x.2⟩) rfl] at hx

private lemma zero_mem_resolventSet_of_lb_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hlb : A.HasLowerBound ε) : (0 : ℂ) ∈ A.resolventSet :=
  hA.mem_resolventSet_of_norm_le hε fun x ↦ by
    rw [norm_sub_rev]; simpa using hlb.mul_norm_le_norm_sub_smul 0 x

private lemma contDiffOn_one_add_cpow (c : ℂ) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ c) (Set.Ioo (-1) 1) := fun t ht ↦
  let f : ℝ → ℂ := fun s ↦ ((1 + s : ℝ) : ℂ)
  have hf : ContDiffAt ℝ 2 f t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t
      (contDiff_const.add contDiff_id).contDiffAt
  have hcp : ContDiffAt ℝ 2 (fun z : ℂ ↦ z ^ c) (f t) :=
    (analyticAt_id.cpow analyticAt_const
      (Complex.ofReal_mem_slitPlane.mpr (by linarith [ht.1]))).contDiffAt.restrict_scalars ℝ
  (hcp.comp t hf).contDiffWithinAt

private lemma contDiffOn_one_sub_cpow (c : ℂ) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ c) (Set.Ioo (-1) 1) := fun t ht ↦
  let f : ℝ → ℂ := fun s ↦ ((1 - s : ℝ) : ℂ)
  have hf : ContDiffAt ℝ 2 f t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t
      (contDiff_const.sub contDiff_id).contDiffAt
  have hcp : ContDiffAt ℝ 2 (fun z : ℂ ↦ z ^ c) (f t) :=
    (analyticAt_id.cpow analyticAt_const
      (Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr ht.2))).contDiffAt.restrict_scalars ℝ
  (hcp.comp t hf).contDiffWithinAt

private lemma contDiffOn_poly_ofReal_one (α β : ℝ) (n : ℕ) :
    ContDiffOn ℝ 1 (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t)) (Set.Ioo (-1) 1) :=
  ((Complex.ofRealCLM.contDiff.comp (by
    simpa [Polynomial.aeval_def] using
      (jacobiPoly ℝ α β n).contDiff_aeval (𝕜 := ℝ) 2)).contDiffOn).of_le one_le_two

private lemma aestronglyMeasurable_jacobi_iff (α β : ℝ) {u : ℝ → ℂ} :
    AEStronglyMeasurable u (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)) ↔
      AEStronglyMeasurable u
        (volume.restrict (openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal))) := by
  constructor <;> rintro ⟨g, hg, hae⟩ <;> refine ⟨g, hg, ?_⟩
  · rwa [← ae_slMeasure_eq (jacobiHyp2_1 α β)]
  · rwa [ae_slMeasure_eq (jacobiHyp2_1 α β)]

private lemma ae_jacobi_change {α₁ β₁ α₂ β₂ : ℝ} {f g : ℝ → ℂ}
    (hf : f =ᵐ[slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α₁ β₁)] g) :
    f =ᵐ[slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α₂ β₂)] g := by
  change ∀ᶠ x in ae _, _
  rwa [ae_slMeasure_eq (jacobiHyp2_1 α₂ β₂), ← ae_slMeasure_eq (jacobiHyp2_1 α₁ β₁)]

private lemma norm_sq_lp_two {μ : Measure ℝ} (w : Lp ℂ 2 μ) :
    ‖w‖ ^ 2 = ∫ x, ‖(w : ℝ → ℂ) x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  have hw : ((‖w‖ ^ 2 : ℝ) : ℂ) = ⟪w, w⟫_ℂ := by
    rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w]; rfl
  trans ∫ x, ((‖(w : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂μ
  · rw [hw, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((w : ℝ → ℂ) x)]; rfl
  · exact integral_ofReal

private lemma memLp_and_norm_sq_mul_jacobiWeight {α₁ β₁ α₂ β₂ : ℝ} {m : ℝ → ℂ}
    (hm_cont : ContinuousOn m (Set.Ioo (-1) 1))
    (hm_sq : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, jacobiR α₂ β₂ x * ‖m x‖ ^ 2 = jacobiR α₁ β₁ x)
    (u : jacobiHilbert α₁ β₁) :
    ∃ hmem : MemLp (fun x ↦ m x * u x) 2
        (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α₂ β₂)),
      ‖hmem.toLp (fun x ↦ m x * u x)‖ = ‖u‖ := by
  have hoo := openInterval_coe_coe (-1) 1
  let μ₀ := volume.restrict (openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal))
  let μ₁ := slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α₁ β₁)
  let μ₂ := slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α₂ β₂)
  have hr₁ : AEMeasurable (fun x ↦ ENNReal.ofReal (jacobiR α₁ β₁ x)) μ₀ :=
    (jacobiHyp2_1 α₁ β₁).aestronglyMeasurable_r.aemeasurable.ennreal_ofReal
  have hr₂ : AEMeasurable (fun x ↦ ENNReal.ofReal (jacobiR α₂ β₂ x)) μ₀ :=
    (jacobiHyp2_1 α₂ β₂).aestronglyMeasurable_r.aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ x ∂μ₀, ENNReal.ofReal (jacobiR α₁ β₁ x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hlt₂ : ∀ᵐ x ∂μ₀, ENNReal.ofReal (jacobiR α₂ β₂ x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hu_m : AEStronglyMeasurable (u : ℝ → ℂ) μ₀ :=
    (aestronglyMeasurable_jacobi_iff α₁ β₁).mp (Lp.aestronglyMeasurable u)
  have hm_m : AEStronglyMeasurable m μ₀ :=
    (hoo ▸ hm_cont).aestronglyMeasurable
      (MeasurableSet.openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal))
  have hprod_m : AEStronglyMeasurable (fun x ↦ m x * u x) μ₂ :=
    (aestronglyMeasurable_jacobi_iff α₂ β₂).mpr (hm_m.mul hu_m)
  have hu_int : Integrable (fun x ↦ ‖(u : ℝ → ℂ) x‖ ^ 2) μ₁ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hu_int₀ : Integrable (fun x ↦ jacobiR α₁ β₁ x * ‖(u : ℝ → ℂ) x‖ ^ 2) μ₀ := by
    have h1 := (integrable_withDensity_iff_integrable_smul₀' hr₁ hlt).mp hu_int
    refine h1.congr ?_
    filter_upwards [(jacobiHyp2_1 α₁ β₁).ae_r_pos] with x hrx
    rw [smul_eq_mul, ENNReal.toReal_ofReal hrx.le]
  have hae_eq : (fun x ↦ (ENNReal.ofReal (jacobiR α₂ β₂ x)).toReal • ‖m x * u x‖ ^ 2) =ᵐ[μ₀]
      fun x ↦ jacobiR α₁ β₁ x * ‖(u : ℝ → ℂ) x‖ ^ 2 := by
    dsimp only [μ₀]; rw [hoo]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [ENNReal.toReal_ofReal (jacobiR_pos α₂ β₂ hx).le, smul_eq_mul, norm_mul, mul_pow,
      ← mul_assoc, hm_sq x hx]
  have hprod_int : Integrable (fun x ↦ ‖m x * u x‖ ^ 2) μ₂ :=
    (integrable_withDensity_iff_integrable_smul₀' hr₂ hlt₂).mpr (hu_int₀.congr hae_eq.symm)
  have hmem : MemLp (fun x ↦ m x * u x) 2 μ₂ :=
    (memLp_two_iff_integrable_sq_norm hprod_m).mpr hprod_int
  refine ⟨hmem, ?_⟩
  have hsq_eq : ‖hmem.toLp (fun x ↦ m x * u x)‖ ^ 2 = ‖u‖ ^ 2 := by
    have hn₂ := norm_sq_lp_two (hmem.toLp (fun x ↦ m x * u x))
    have hn₁ := norm_sq_lp_two u
    have hc₂ : (fun x ↦ ‖(hmem.toLp (fun x ↦ m x * u x) : ℝ → ℂ) x‖ ^ 2) =ᵐ[μ₂]
        fun x ↦ ‖m x * u x‖ ^ 2 := by
      filter_upwards [hmem.coeFn_toLp] with x hx using by rw [hx]
    have hm_r₁ : Measurable (fun x : ℝ ↦ ENNReal.ofReal (jacobiR α₁ β₁ x)) := by
      rw [jacobiR_def]; fun_prop
    have hm_r₂ : Measurable (fun x : ℝ ↦ ENNReal.ofReal (jacobiR α₂ β₂ x)) := by
      rw [jacobiR_def]; fun_prop
    have hlhs : ∫ x, ‖m x * (u : ℝ → ℂ) x‖ ^ 2 ∂μ₂ =
        ∫ x, (ENNReal.ofReal (jacobiR α₂ β₂ x)).toReal • ‖m x * (u : ℝ → ℂ) x‖ ^ 2 ∂μ₀ := by
      let f : ℝ → ℝ := fun x ↦ ‖m x * (u : ℝ → ℂ) x‖ ^ 2
      change ∫ x, f x ∂slMeasure _ _ _ = ∫ x, _ • f x ∂μ₀
      rw [slMeasure_def, integral_withDensity_eq_integral_toReal_smul hm_r₂ hlt₂]
    have hrhs : ∫ x, ‖(u : ℝ → ℂ) x‖ ^ 2 ∂μ₁ =
        ∫ x, (ENNReal.ofReal (jacobiR α₁ β₁ x)).toReal • ‖(u : ℝ → ℂ) x‖ ^ 2 ∂μ₀ := by
      let f : ℝ → ℝ := fun x ↦ ‖(u : ℝ → ℂ) x‖ ^ 2
      change ∫ x, f x ∂slMeasure _ _ _ = ∫ x, _ • f x ∂μ₀
      rw [slMeasure_def, integral_withDensity_eq_integral_toReal_smul hm_r₁ hlt]
    rw [hn₂, hn₁, integral_congr_ae hc₂, hlhs, hrhs]
    refine integral_congr_ae (hae_eq.trans ?_)
    dsimp only [μ₀]; rw [hoo]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [ENNReal.toReal_ofReal (jacobiR_pos α₁ β₁ hx).le, smul_eq_mul]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq_eq

private noncomputable def jacobiWeightMulEquiv {α₁ β₁ α₂ β₂ : ℝ} (m minv : ℝ → ℂ)
    (hm : ContinuousOn m (Set.Ioo (-1) 1)) (hminv : ContinuousOn minv (Set.Ioo (-1) 1))
    (hsq₁ : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, jacobiR α₂ β₂ x * ‖m x‖ ^ 2 = jacobiR α₁ β₁ x)
    (hsq₂ : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, jacobiR α₁ β₁ x * ‖minv x‖ ^ 2 = jacobiR α₂ β₂ x)
    (hinv₁ : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, minv x * m x = 1)
    (hinv₂ : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, m x * minv x = 1) :
    jacobiHilbert α₁ β₁ ≃ₗᵢ[ℂ] jacobiHilbert α₂ β₂ where
  toFun u := (memLp_and_norm_sq_mul_jacobiWeight hm hsq₁ u).choose.toLp (fun x ↦ m x * u x)
  invFun v := (memLp_and_norm_sq_mul_jacobiWeight hminv hsq₂ v).choose.toLp (fun x ↦ minv x * v x)
  map_add' u₁ u₂ := by
    apply Lp.ext
    filter_upwards [(memLp_and_norm_sq_mul_jacobiWeight hm hsq₁ (u₁ + u₂)).choose.coeFn_toLp,
      Lp.coeFn_add ((memLp_and_norm_sq_mul_jacobiWeight hm hsq₁ u₁).choose.toLp _)
        ((memLp_and_norm_sq_mul_jacobiWeight hm hsq₁ u₂).choose.toLp _),
      (memLp_and_norm_sq_mul_jacobiWeight hm hsq₁ u₁).choose.coeFn_toLp,
      (memLp_and_norm_sq_mul_jacobiWeight hm hsq₁ u₂).choose.coeFn_toLp,
      ae_jacobi_change (Lp.coeFn_add u₁ u₂)]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(memLp_and_norm_sq_mul_jacobiWeight hm hsq₁ (c • u)).choose.coeFn_toLp,
      Lp.coeFn_smul c ((memLp_and_norm_sq_mul_jacobiWeight hm hsq₁ u).choose.toLp _),
      (memLp_and_norm_sq_mul_jacobiWeight hm hsq₁ u).choose.coeFn_toLp,
      ae_jacobi_change (Lp.coeFn_smul c u)]
      with x h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, Pi.smul_apply, smul_eq_mul]
    ring
  left_inv u := by
    apply Lp.ext
    let Tu := (memLp_and_norm_sq_mul_jacobiWeight hm hsq₁ u).choose.toLp (fun x ↦ m x * u x)
    have hTu : (Tu : ℝ → ℂ) =ᵐ[slMeasure (-1) 1 (jacobiR α₁ β₁)] fun x ↦ m x * u x :=
      ae_jacobi_change (memLp_and_norm_sq_mul_jacobiWeight hm hsq₁ u).choose.coeFn_toLp
    have hoo : ∀ᵐ x ∂slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α₁ β₁),
        x ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [ae_slMeasure_eq (jacobiHyp2_1 α₁ β₁), openInterval_coe_coe]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [(memLp_and_norm_sq_mul_jacobiWeight hminv hsq₂ Tu).choose.coeFn_toLp, hTu, hoo]
      with x h1 h2 hx
    rw [h1, h2, ← mul_assoc, hinv₁ x hx, one_mul]
  right_inv v := by
    apply Lp.ext
    let Sv := (memLp_and_norm_sq_mul_jacobiWeight hminv hsq₂ v).choose.toLp (fun x ↦ minv x * v x)
    have hSv : (Sv : ℝ → ℂ) =ᵐ[slMeasure (-1) 1 (jacobiR α₂ β₂)] fun x ↦ minv x * v x :=
      ae_jacobi_change (memLp_and_norm_sq_mul_jacobiWeight hminv hsq₂ v).choose.coeFn_toLp
    have hoo : ∀ᵐ x ∂slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α₂ β₂),
        x ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [ae_slMeasure_eq (jacobiHyp2_1 α₂ β₂), openInterval_coe_coe]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [(memLp_and_norm_sq_mul_jacobiWeight hm hsq₁ Sv).choose.coeFn_toLp, hSv, hoo]
      with x h1 h2 hx
    rw [h1, h2, ← mul_assoc, hinv₂ x hx, one_mul]
  norm_map' u := (memLp_and_norm_sq_mul_jacobiWeight hm hsq₁ u).choose_spec

private lemma coeFn_jacobiWeightMulEquiv {α₁ β₁ α₂ β₂ : ℝ} (m minv : ℝ → ℂ)
    (hm : ContinuousOn m (Set.Ioo (-1) 1)) (hminv : ContinuousOn minv (Set.Ioo (-1) 1))
    (hsq₁ : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, jacobiR α₂ β₂ x * ‖m x‖ ^ 2 = jacobiR α₁ β₁ x)
    (hsq₂ : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, jacobiR α₁ β₁ x * ‖minv x‖ ^ 2 = jacobiR α₂ β₂ x)
    (hinv₁ : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, minv x * m x = 1)
    (hinv₂ : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, m x * minv x = 1) (u : jacobiHilbert α₁ β₁) :
    (jacobiWeightMulEquiv m minv hm hminv hsq₁ hsq₂ hinv₁ hinv₂ u : ℝ → ℂ) =ᵐ[
        slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α₂ β₂)]
      fun x ↦ m x * u x :=
  (memLp_and_norm_sq_mul_jacobiWeight hm hsq₁ u).choose.coeFn_toLp

private lemma continuousOn_one_sub_cpow_Ioo (q : ℝ) :
    ContinuousOn (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ (q : ℂ)) (Set.Ioo (-1) 1) :=
  ContinuousOn.congr (f := fun x : ℝ ↦ (((1 - x) ^ q : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn
      ((continuous_const.sub continuous_id).continuousOn.rpow_const fun _
        (hx : _ ∈ Set.Ioo (-1 : ℝ) 1) ↦ Or.inl (sub_pos.mpr hx.2).ne'))
    fun _ hx ↦ (Complex.ofReal_cpow (sub_pos.mpr hx.2).le q).symm

private lemma continuousOn_one_add_cpow_Ioo (q : ℝ) :
    ContinuousOn (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (q : ℂ)) (Set.Ioo (-1) 1) :=
  ContinuousOn.congr (f := fun x : ℝ ↦ (((1 + x) ^ q : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp_continuousOn
      ((continuous_const.add continuous_id).continuousOn.rpow_const fun t
        (ht : t ∈ Set.Ioo (-1 : ℝ) 1) ↦ Or.inl (by change 1 + t ≠ 0; linarith [ht.1])))
    fun _ hx ↦ (Complex.ofReal_cpow (by linarith [hx.1]) q).symm

/-- Unitary weight-flipping isometry `L²(r_{-α,β}) ≃ₗᵢ[ℂ] L²(r_{α,β})` multiplying by
`(1 - x)^{-α}`. -/
def jacobiFlipRightIso (α β : ℝ) : jacobiHilbert (-α) β ≃ₗᵢ[ℂ] jacobiHilbert α β :=
  jacobiWeightMulEquiv
    (fun x ↦ ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)))
    (fun x ↦ ((1 - x : ℝ) : ℂ) ^ (α : ℂ))
    (by simpa only [Complex.ofReal_neg] using continuousOn_one_sub_cpow_Ioo (-α))
    (continuousOn_one_sub_cpow_Ioo α)
    (fun x hx ↦ by
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      rw [jacobiR_apply, jacobiR_apply, show ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) =
          (((1 - x) ^ (-α) : ℝ) : ℂ) by rw [Complex.ofReal_cpow h1x.le, Complex.ofReal_neg],
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos h1x _).le,
        ← Real.rpow_natCast ((1 - x) ^ (-α)) 2, ← Real.rpow_mul h1x.le,
        show (1 - x) ^ α * (1 + x) ^ β * (1 - x) ^ (-α * (2 : ℕ)) =
          ((1 - x) ^ α * (1 - x) ^ (-α * 2)) * (1 + x) ^ β by push_cast; ring,
        ← Real.rpow_add h1x]
      congr 2; ring)
    (fun x hx ↦ by
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      rw [jacobiR_apply, jacobiR_apply, show ((1 - x : ℝ) : ℂ) ^ (α : ℂ) =
          (((1 - x) ^ α : ℝ) : ℂ) by rw [Complex.ofReal_cpow h1x.le],
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos h1x _).le,
        ← Real.rpow_natCast ((1 - x) ^ α) 2, ← Real.rpow_mul h1x.le,
        show (1 - x) ^ (-α) * (1 + x) ^ β * (1 - x) ^ (α * (2 : ℕ)) =
          ((1 - x) ^ (-α) * (1 - x) ^ (α * 2)) * (1 + x) ^ β by push_cast; ring,
        ← Real.rpow_add h1x]
      congr 2; ring)
    (fun x hx ↦ by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'),
        add_neg_cancel, Complex.cpow_zero])
    (fun x hx ↦ by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hx.2).ne'),
        neg_add_cancel, Complex.cpow_zero])

/-- Pointwise a.e. action of `jacobiFlipRightIso α β`. -/
theorem coeFn_jacobiFlipRightIso (α β : ℝ) (u : jacobiHilbert (-α) β) :
    (jacobiFlipRightIso α β u : ℝ → ℂ) =ᵐ[slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
        (jacobiR α β)] fun x ↦ ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) * u x := by
  dsimp only [jacobiFlipRightIso]
  exact coeFn_jacobiWeightMulEquiv _ _ _ _ _ _ _ _ u

/-- Unitary weight-flipping isometry `L²(r_{α,-β}) ≃ₗᵢ[ℂ] L²(r_{α,β})` multiplying by
`(1 + x)^{-β}`. -/
def jacobiFlipLeftIso (α β : ℝ) : jacobiHilbert α (-β) ≃ₗᵢ[ℂ] jacobiHilbert α β :=
  jacobiWeightMulEquiv
    (fun x ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)))
    (fun x ↦ ((1 + x : ℝ) : ℂ) ^ (β : ℂ))
    (by simpa only [Complex.ofReal_neg] using continuousOn_one_add_cpow_Ioo (-β))
    (continuousOn_one_add_cpow_Ioo β)
    (fun x hx ↦ by
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      rw [jacobiR_apply, jacobiR_apply, show ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) =
          (((1 + x) ^ (-β) : ℝ) : ℂ) by rw [Complex.ofReal_cpow hx1.le, Complex.ofReal_neg],
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx1 _).le,
        ← Real.rpow_natCast ((1 + x) ^ (-β)) 2, ← Real.rpow_mul hx1.le, mul_assoc,
        ← Real.rpow_add hx1]
      congr 2; push_cast; ring)
    (fun x hx ↦ by
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      rw [jacobiR_apply, jacobiR_apply, show ((1 + x : ℝ) : ℂ) ^ (β : ℂ) =
          (((1 + x) ^ β : ℝ) : ℂ) by rw [Complex.ofReal_cpow hx1.le],
        Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx1 _).le,
        ← Real.rpow_natCast ((1 + x) ^ β) 2, ← Real.rpow_mul hx1.le, mul_assoc,
        ← Real.rpow_add hx1]
      congr 2; push_cast; ring)
    (fun x hx ↦ by
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx1.ne'),
        add_neg_cancel, Complex.cpow_zero])
    (fun x hx ↦ by
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx1.ne'),
        neg_add_cancel, Complex.cpow_zero])

/-- Pointwise a.e. action of `jacobiFlipLeftIso α β`. -/
theorem coeFn_jacobiFlipLeftIso (α β : ℝ) (u : jacobiHilbert α (-β)) :
    (jacobiFlipLeftIso α β u : ℝ → ℂ) =ᵐ[slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
        (jacobiR α β)] fun x ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * u x := by
  dsimp only [jacobiFlipLeftIso]
  exact coeFn_jacobiWeightMulEquiv _ _ _ _ _ _ _ _ u

/-! ### 2. The Four Table 1 Orthonormal `HilbertBasis` Families in `jacobiMaxOp` -/

private lemma tendsto_abs_quadratic_atTop (B C : ℝ) :
    Tendsto (fun n : ℕ ↦ |(n : ℝ) * ((n : ℝ) + B) + C|) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  let N : ℕ := ⌈max 1 (|B| + |C| + max M 0 + 1)⌉₊
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnN : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hN1 : (1 : ℝ) ≤ n := (le_max_left 1 _).trans ((Nat.le_ceil _).trans hnN)
  have hNM : |B| + |C| + max M 0 + 1 ≤ n :=
    (le_max_right 1 _).trans ((Nat.le_ceil _).trans hnN)
  have hB : -|B| ≤ B := neg_abs_le B
  have hC : -|C| ≤ C := neg_abs_le C
  have hge : max M 0 ≤ (n : ℝ) * ((n : ℝ) + B) + C := by
    have hnb : max M 0 + |C| + 1 ≤ (n : ℝ) + B := by linarith
    have hprod : 1 * (max M 0 + |C| + 1) ≤ (n : ℝ) * ((n : ℝ) + B) :=
      mul_le_mul hN1 hnb (by positivity) (by linarith)
    linarith
  exact (le_max_left M 0).trans (hge.trans (le_abs_self _))

private lemma smul_mem_jacobiMaxOp_eig {α β : ℝ} {b p : jacobiHilbert α β} {c : ℂ} {lam : ℝ}
    (hsmul : b = c • p) (hdom : p ∈ (jacobiMaxOp α β).domain)
    (heig : ∀ h : p ∈ (jacobiMaxOp α β).domain, jacobiMaxOp α β ⟨p, h⟩ = (lam : ℂ) • p) :
    ∃ hb : b ∈ (jacobiMaxOp α β).domain, jacobiMaxOp α β ⟨b, hb⟩ = (lam : ℂ) • b := by
  have hb : b ∈ (jacobiMaxOp α β).domain := hsmul ▸ Submodule.smul_mem _ _ hdom
  refine ⟨hb, ?_⟩
  have hsub : (⟨b, hb⟩ : (jacobiMaxOp α β).domain) = c • ⟨p, hdom⟩ := Subtype.ext hsmul
  rw [hsub, LinearPMap.map_smul, heig hdom, smul_comm, ← hsmul]

/-- First Table 1 `HilbertBasis` (`-1 < α`, `-1 < β`): scalar multiples of `P_n^{α,β}` in
`dom(jacobiMaxOp α β)` with eigenvalues `n(n + 1 + α + β)`. -/
theorem exists_hilbertBasis_table1_first {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∃ (b : HilbertBasis ℕ ℂ (jacobiHilbert α β)) (c : ℕ → ℂ),
      (∀ n, b n = c n • (mem_jacobiMaxOp_table1_first hα hβ n).choose.toLp _) ∧
      (∀ n, ∃ hb : b n ∈ (jacobiMaxOp α β).domain,
        jacobiMaxOp α β ⟨b n, hb⟩ = (((n : ℝ) * ((n : ℝ) + 1 + α + β) : ℝ) : ℂ) • b n) := by
  let b := jacobiHilbertBasis hα hβ
  let c : ℕ → ℂ := fun n ↦ (((Real.sqrt (Polynomial.jacobiNormSq α β n))⁻¹ : ℝ) : ℂ)
  have hsmul : ∀ n, b n = c n • (mem_jacobiMaxOp_table1_first hα hβ n).choose.toLp _ := fun n ↦ by
    apply Lp.ext
    filter_upwards [coeFn_jacobiHilbertBasis hα hβ n,
      Lp.coeFn_smul (c n) ((mem_jacobiMaxOp_table1_first hα hβ n).choose.toLp _),
      (mem_jacobiMaxOp_table1_first hα hβ n).choose.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Polynomial.orthonormalJacobiPoly_def,
      Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul]
  refine ⟨b, c, hsmul, fun n ↦ ?_⟩
  obtain ⟨hdom_p, heig_p⟩ := (mem_jacobiMaxOp_table1_first hα hβ n).choose_spec
  exact smul_mem_jacobiMaxOp_eig (hsmul n) hdom_p heig_p

/-- Second Table 1 `HilbertBasis` (`α < 1`, `-1 < β`): scalar multiples of
`(1 - x)^{-α} P_n^{-α,β}` in `dom(jacobiMaxOp α β)` with eigenvalues `(n - α)(n + 1 + β)`. -/
theorem exists_hilbertBasis_table1_second {α β : ℝ} (hα : α < 1) (hβ : -1 < β) :
    ∃ (b : HilbertBasis ℕ ℂ (jacobiHilbert α β)) (c : ℕ → ℂ),
      (∀ n, b n = c n • (mem_jacobiMaxOp_table1_second hα hβ n).choose.toLp _) ∧
      (∀ n, ∃ hb : b n ∈ (jacobiMaxOp α β).domain,
        jacobiMaxOp α β ⟨b n, hb⟩ = ((((n : ℝ) - α) * ((n : ℝ) + 1 + β) : ℝ) : ℂ) • b n) := by
  have hmα : -1 < -α := by linarith
  let b₀ := jacobiHilbertBasis hmα hβ
  let b : HilbertBasis ℕ ℂ (jacobiHilbert α β) :=
    HilbertBasis.ofRepr ((jacobiFlipRightIso α β).symm.trans b₀.repr)
  let c : ℕ → ℂ := fun n ↦ (((Real.sqrt (Polynomial.jacobiNormSq (-α) β n))⁻¹ : ℝ) : ℂ)
  have hb_apply : ∀ n, b n = jacobiFlipRightIso α β (b₀ n) := fun n ↦
    b.repr.injective ((b.repr_self n).trans ((b₀.repr_self n).symm.trans
      (congrArg b₀.repr (LinearIsometryEquiv.symm_apply_apply _ _).symm)))
  have hsmul : ∀ n, b n = c n • (mem_jacobiMaxOp_table1_second hα hβ n).choose.toLp _ := fun n ↦ by
    rw [hb_apply n]; apply Lp.ext
    have hb₀_ae : (b₀ n : ℝ → ℂ) =ᵐ[slMeasure (-1) 1 (jacobiR α β)]
        fun x : ℝ ↦ (((Polynomial.orthonormalJacobiPoly (-α) β n).eval x : ℝ) : ℂ) :=
      ae_jacobi_change (coeFn_jacobiHilbertBasis hmα hβ n)
    filter_upwards [coeFn_jacobiFlipRightIso α β (b₀ n), hb₀_ae,
      Lp.coeFn_smul (c n) ((mem_jacobiMaxOp_table1_second hα hβ n).choose.toLp _),
      (mem_jacobiMaxOp_table1_second hα hβ n).choose.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4, Polynomial.orthonormalJacobiPoly_def,
      Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul]
    ring
  refine ⟨b, c, hsmul, fun n ↦ ?_⟩
  obtain ⟨hdom_p, heig_p⟩ := (mem_jacobiMaxOp_table1_second hα hβ n).choose_spec
  exact smul_mem_jacobiMaxOp_eig (hsmul n) hdom_p fun h ↦ by
    rw [heig_p h]; congr 2; ring

/-- Third Table 1 `HilbertBasis` (`-1 < α`, `β < 1`): scalar multiples of
`(1 + x)^{-β} P_n^{α,-β}` in `dom(jacobiMaxOp α β)` with eigenvalues `(n - β)(n + 1 + α)`. -/
theorem exists_hilbertBasis_table1_third {α β : ℝ} (hα : -1 < α) (hβ : β < 1) :
    ∃ (b : HilbertBasis ℕ ℂ (jacobiHilbert α β)) (c : ℕ → ℂ),
      (∀ n, b n = c n • (mem_jacobiMaxOp_table1_third hα hβ n).choose.toLp _) ∧
      (∀ n, ∃ hb : b n ∈ (jacobiMaxOp α β).domain,
        jacobiMaxOp α β ⟨b n, hb⟩ = ((((n : ℝ) - β) * ((n : ℝ) + 1 + α) : ℝ) : ℂ) • b n) := by
  have hmβ : -1 < -β := by linarith
  let b₀ := jacobiHilbertBasis hα hmβ
  let b : HilbertBasis ℕ ℂ (jacobiHilbert α β) :=
    HilbertBasis.ofRepr ((jacobiFlipLeftIso α β).symm.trans b₀.repr)
  let c : ℕ → ℂ := fun n ↦ (((Real.sqrt (Polynomial.jacobiNormSq α (-β) n))⁻¹ : ℝ) : ℂ)
  have hb_apply : ∀ n, b n = jacobiFlipLeftIso α β (b₀ n) := fun n ↦
    b.repr.injective ((b.repr_self n).trans ((b₀.repr_self n).symm.trans
      (congrArg b₀.repr (LinearIsometryEquiv.symm_apply_apply _ _).symm)))
  have hsmul : ∀ n, b n = c n • (mem_jacobiMaxOp_table1_third hα hβ n).choose.toLp _ := fun n ↦ by
    rw [hb_apply n]; apply Lp.ext
    have hb₀_ae : (b₀ n : ℝ → ℂ) =ᵐ[slMeasure (-1) 1 (jacobiR α β)]
        fun x : ℝ ↦ (((Polynomial.orthonormalJacobiPoly α (-β) n).eval x : ℝ) : ℂ) :=
      ae_jacobi_change (coeFn_jacobiHilbertBasis hα hmβ n)
    filter_upwards [coeFn_jacobiFlipLeftIso α β (b₀ n), hb₀_ae,
      Lp.coeFn_smul (c n) ((mem_jacobiMaxOp_table1_third hα hβ n).choose.toLp _),
      (mem_jacobiMaxOp_table1_third hα hβ n).choose.coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, h3, Pi.smul_apply, smul_eq_mul, h4, Polynomial.orthonormalJacobiPoly_def,
      Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul]
    ring
  refine ⟨b, c, hsmul, fun n ↦ ?_⟩
  obtain ⟨hdom_p, heig_p⟩ := (mem_jacobiMaxOp_table1_third hα hβ n).choose_spec
  exact smul_mem_jacobiMaxOp_eig (hsmul n) hdom_p fun h ↦ by
    rw [heig_p h]; congr 2; ring

/-- Fourth Table 1 `HilbertBasis` (`α < 1`, `β < 1`): scalar multiples of
`(1 - x)^{-α} (1 + x)^{-β} P_n^{-α,-β}` in `dom(jacobiMaxOp α β)` with eigenvalues
`(n - α - β)(n + 1)`. -/
theorem exists_hilbertBasis_table1_fourth {α β : ℝ} (hα : α < 1) (hβ : β < 1) :
    ∃ (b : HilbertBasis ℕ ℂ (jacobiHilbert α β)) (c : ℕ → ℂ),
      (∀ n, b n = c n • (mem_jacobiMaxOp_table1_fourth hα hβ n).choose.toLp _) ∧
      (∀ n, ∃ hb : b n ∈ (jacobiMaxOp α β).domain,
        jacobiMaxOp α β ⟨b n, hb⟩ = ((((n : ℝ) - α - β) * ((n : ℝ) + 1) : ℝ) : ℂ) • b n) := by
  have hmα : -1 < -α := by linarith
  have hmβ : -1 < -β := by linarith
  let b₀ := jacobiHilbertBasis hmα hmβ
  let iso := (jacobiFlipLeftIso (-α) β).trans (jacobiFlipRightIso α β)
  let b : HilbertBasis ℕ ℂ (jacobiHilbert α β) := HilbertBasis.ofRepr (iso.symm.trans b₀.repr)
  let c : ℕ → ℂ := fun n ↦ (((Real.sqrt (Polynomial.jacobiNormSq (-α) (-β) n))⁻¹ : ℝ) : ℂ)
  have hb_apply : ∀ n, b n = jacobiFlipRightIso α β (jacobiFlipLeftIso (-α) β (b₀ n)) := fun n ↦
    b.repr.injective ((b.repr_self n).trans ((b₀.repr_self n).symm.trans
      (congrArg b₀.repr (LinearIsometryEquiv.symm_apply_apply iso (b₀ n)).symm)))
  have hsmul : ∀ n, b n = c n • (mem_jacobiMaxOp_table1_fourth hα hβ n).choose.toLp _ := fun n ↦ by
    rw [hb_apply n]; apply Lp.ext
    have hb₀_ae : (b₀ n : ℝ → ℂ) =ᵐ[slMeasure (-1) 1 (jacobiR α β)]
        fun x : ℝ ↦ (((Polynomial.orthonormalJacobiPoly (-α) (-β) n).eval x : ℝ) : ℂ) :=
      ae_jacobi_change (coeFn_jacobiHilbertBasis hmα hmβ n)
    have hL_ae : (jacobiFlipLeftIso (-α) β (b₀ n) : ℝ → ℂ) =ᵐ[slMeasure (-1) 1 (jacobiR α β)]
        fun x ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * (b₀ n : ℝ → ℂ) x :=
      ae_jacobi_change (coeFn_jacobiFlipLeftIso (-α) β (b₀ n))
    filter_upwards [coeFn_jacobiFlipRightIso α β (jacobiFlipLeftIso (-α) β (b₀ n)), hL_ae, hb₀_ae,
      Lp.coeFn_smul (c n) ((mem_jacobiMaxOp_table1_fourth hα hβ n).choose.toLp _),
      (mem_jacobiMaxOp_table1_fourth hα hβ n).choose.coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul, h5, Polynomial.orthonormalJacobiPoly_def,
      Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_mul]
    ring
  refine ⟨b, c, hsmul, fun n ↦ ?_⟩
  obtain ⟨hdom_p, heig_p⟩ := (mem_jacobiMaxOp_table1_fourth hα hβ n).choose_spec
  exact smul_mem_jacobiMaxOp_eig (hsmul n) hdom_p fun h ↦ by
    rw [heig_p h]; congr 2; ring

/-! ### 3. Two-Limit-Circle Friedrichs Spectra, Strict Positivity, and `0 ∈ σ(T_F)` -/

/-- **Exact spectrum and lower-bound equivalence of `T_{0,0,α,β} = T_{F,α,β}` across all
`α, β ∈ (-1, 1)`**:
1. For `α, β ∈ [0, 1)`: `σ(T_{0,0}) = { n(n + 1 + α + β) }`, hence `0 ∈ σ(T_{0,0})` and
   `jacobiMinOp α β` is nonnegative (`HasLowerBound 0`) but NOT strictly positive
   (`∀ ε > 0, ¬ (jacobiMinOp α β).HasLowerBound ε`).
2. For `α ∈ (-1, 0), β ∈ [0, 1)`: `σ(T_{0,0}) = { (n - α)(n + 1 + β) }`,
   `(jacobiMinOp α β).HasLowerBound ((-α) * (1 + β))` (`> 0`), and `0 ∈ ρ(T_{0,0})`.
3. For `α ∈ [0, 1), β ∈ (-1, 0)`: `σ(T_{0,0}) = { (n - β)(n + 1 + α) }`,
   `(jacobiMinOp α β).HasLowerBound ((-β) * (1 + α))` (`> 0`), and `0 ∈ ρ(T_{0,0})`.
4. For `α, β ∈ (-1, 0)`: `σ(T_{0,0}) = { (n - α - β)(n + 1) }`,
   `(jacobiMinOp α β).HasLowerBound (-(α + β))` (`> 0`), and `0 ∈ ρ(T_{0,0})`. -/
theorem jacobiTwoLC_friedrichs_spectrum_and_positivity {α β : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (hβ : β ∈ Set.Ioo (-1) 1) :
    let T₀ := slSepExt (jacobiHyp2_1 α β) (jacobiTwoLCFrame1 hα hβ) (jacobiTwoLCFrame2 hα hβ) 0 0
    (0 ≤ α ∧ 0 ≤ β →
      T₀.spectrum = Set.range (fun n : ℕ ↦ (((n : ℝ) * ((n : ℝ) + 1 + α + β) : ℝ) : ℂ)) ∧
      (0 : ℂ) ∈ T₀.spectrum ∧
      ∀ ε : ℝ, 0 < ε → ¬ (jacobiMinOp α β).HasLowerBound ε) ∧
    (α < 0 ∧ 0 ≤ β →
      T₀.spectrum = Set.range (fun n : ℕ ↦ ((((n : ℝ) - α) * ((n : ℝ) + 1 + β) : ℝ) : ℂ)) ∧
      0 < (-α) * (1 + β) ∧ (jacobiMinOp α β).HasLowerBound ((-α) * (1 + β)) ∧
      (0 : ℂ) ∈ T₀.resolventSet) ∧
    (0 ≤ α ∧ β < 0 →
      T₀.spectrum = Set.range (fun n : ℕ ↦ ((((n : ℝ) - β) * ((n : ℝ) + 1 + α) : ℝ) : ℂ)) ∧
      0 < (-β) * (1 + α) ∧ (jacobiMinOp α β).HasLowerBound ((-β) * (1 + α)) ∧
      (0 : ℂ) ∈ T₀.resolventSet) ∧
    (α < 0 ∧ β < 0 →
      T₀.spectrum = Set.range (fun n : ℕ ↦ ((((n : ℝ) - α - β) * ((n : ℝ) + 1) : ℝ) : ℂ)) ∧
      0 < -(α + β) ∧ (jacobiMinOp α β).HasLowerBound (-(α + β)) ∧
      (0 : ℂ) ∈ T₀.resolventSet) := by
  intro T₀
  let h := jacobiHyp2_1 α β
  let v₁ := jacobiTwoLCFrame1 hα hβ
  let v₂ := jacobiTwoLCFrame2 hα hβ
  have hv := isRealSLBoundaryFrame_jacobiTwoLCFrame hα hβ
  have hT₀_sa : IsSelfAdjoint T₀ := isSelfAdjoint_slSepExt hv.1 0 0
  have hmin_le : jacobiMinOp α β ≤ T₀ := slMinOp_le_slSepExt hv.1 0 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hα0, hβ0⟩
    obtain ⟨b, c, hsmul, heig⟩ := exists_hilbertBasis_table1_first hα.1 hβ.1
    have hb_T₀ : ∀ n, b n ∈ T₀.domain := fun n ↦ by
      let hmem := (mem_jacobiMaxOp_table1_first hα.1 hβ.1 n).choose
      obtain ⟨hdom_p, _⟩ := (mem_jacobiMaxOp_table1_first hα.1 hβ.1 n).choose_spec
      have hp_T₀ : (hmem.toLp _) ∈ T₀.domain := by
        refine (mem_slSepExt_zero_domain_of_mem h v₁ v₂ ⟨hmem.toLp _, hdom_p⟩).mpr ⟨?_, ?_⟩
        · exact ((bcValLeft_jacobiTwoLCFrame_limits_and_wronskTilde hα hβ ⟨_, hdom_p⟩).1
            (contDiffOn_poly_ofReal_one α β n) hmem.coeFn_toLp.symm).1.trans (by
              rw [jacobiWronskTildeNeg_table1_first α hβ.1 n,
                ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hβ0.not_gt])
        · exact ((bcValRight_jacobiTwoLCFrame_limits_and_wronskTilde hα hβ ⟨_, hdom_p⟩).1
            (contDiffOn_poly_ofReal_one α β n) hmem.coeFn_toLp.symm).1.trans (by
              rw [jacobiWronskTildePos_table1_first hα.1 β n,
                ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hα0.not_gt])
      rw [hsmul n]; exact Submodule.smul_mem _ _ hp_T₀
    have hb_eig : ∀ n, T₀ ⟨b n, hb_T₀ n⟩ =
        (((n : ℝ) * ((n : ℝ) + 1 + α + β) : ℝ) : ℂ) • b n := fun n ↦ by
      rw [slSepExt_apply_eq h v₁ v₂ 0 0 ⟨b n, hb_T₀ n⟩]
      exact (heig n).choose_spec
    have hlim : Tendsto (fun n : ℕ ↦ |(n : ℝ) * ((n : ℝ) + 1 + α + β)|) atTop atTop :=
      (tendsto_abs_quadratic_atTop (1 + α + β) 0).congr fun n ↦ by simp [add_assoc]
    obtain ⟨hspec, hlb_iff⟩ := spectrum_eq_range_of_hilbertBasis hT₀_sa b _ hb_T₀ hb_eig hlim
    refine ⟨hspec, hspec ▸ ⟨0, by simp⟩, fun ε hε hmin_ε ↦ ?_⟩
    have hTF_eq := jacobiMinOp_friedrichsExtension_eq_slSepExt_zero hα hβ hmin_ε hε.le
    have hTF_lb : T₀.HasLowerBound ε := by
      dsimp only [T₀]; rw [← hTF_eq]
      exact LinearPMap.hasLowerBound_friedrichsExtension (jacobiMinOp α β)
        (dense_slMinOp_domain h) (slMinOp_isFormalAdjoint h) hmin_ε
    have h0_le := (hlb_iff ε).mp hTF_lb 0
    simp only [Nat.cast_zero, zero_mul] at h0_le
    linarith
  · rintro ⟨hα_neg, hβ0⟩
    obtain ⟨b, c, hsmul, heig⟩ := exists_hilbertBasis_table1_second hα.2 hβ.1
    have hb_T₀ : ∀ n, b n ∈ T₀.domain := fun n ↦ by
      let hmem := (mem_jacobiMaxOp_table1_second hα.2 hβ.1 n).choose
      obtain ⟨hdom_p, _⟩ := (mem_jacobiMaxOp_table1_second hα.2 hβ.1 n).choose_spec
      have hc1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval t)) (Set.Ioo (-1) 1) :=
        ((contDiffOn_one_sub_cpow (-(α : ℂ))).of_le one_le_two).mul
          (contDiffOn_poly_ofReal_one (-α) β n)
      have hp_T₀ : (hmem.toLp _) ∈ T₀.domain := by
        refine (mem_slSepExt_zero_domain_of_mem h v₁ v₂ ⟨hmem.toLp _, hdom_p⟩).mpr ⟨?_, ?_⟩
        · exact ((bcValLeft_jacobiTwoLCFrame_limits_and_wronskTilde hα hβ ⟨_, hdom_p⟩).1
            hc1 hmem.coeFn_toLp.symm).1.trans (by
              rw [jacobiWronskTildeNeg_table1_second α hβ.1 n,
                ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hβ0.not_gt])
        · exact ((bcValRight_jacobiTwoLCFrame_limits_and_wronskTilde hα hβ ⟨_, hdom_p⟩).1
            hc1 hmem.coeFn_toLp.symm).1.trans (by
              rw [jacobiWronskTildePos_table1_second hα β n,
                ite_eq_left_iff.mpr fun hle ↦ absurd hα_neg.le hle])
      rw [hsmul n]; exact Submodule.smul_mem _ _ hp_T₀
    have hb_eig : ∀ n, T₀ ⟨b n, hb_T₀ n⟩ =
        ((((n : ℝ) - α) * ((n : ℝ) + 1 + β) : ℝ) : ℂ) • b n := fun n ↦ by
      rw [slSepExt_apply_eq h v₁ v₂ 0 0 ⟨b n, hb_T₀ n⟩]; exact (heig n).choose_spec
    have hlim : Tendsto (fun n : ℕ ↦ |((n : ℝ) - α) * ((n : ℝ) + 1 + β)|) atTop atTop :=
      (tendsto_abs_quadratic_atTop (1 - α + β) (-α * (1 + β))).congr fun n ↦ by
        congr 1; ring
    obtain ⟨hspec, hlb_iff⟩ := spectrum_eq_range_of_hilbertBasis hT₀_sa b _ hb_T₀ hb_eig hlim
    have hpos : 0 < (-α) * (1 + β) := mul_pos (by linarith) (by linarith [hβ.1])
    have hT₀_lb : T₀.HasLowerBound ((-α) * (1 + β)) := (hlb_iff _).mpr fun n ↦ by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [hβ.1]
    exact ⟨hspec, hpos, hasLowerBound_of_le hmin_le hT₀_lb,
      zero_mem_resolventSet_of_lb_pos hT₀_sa hpos hT₀_lb⟩
  · rintro ⟨hα0, hβ_neg⟩
    obtain ⟨b, c, hsmul, heig⟩ := exists_hilbertBasis_table1_third hα.1 hβ.2
    have hb_T₀ : ∀ n, b n ∈ T₀.domain := fun n ↦ by
      let hmem := (mem_jacobiMaxOp_table1_third hα.1 hβ.2 n).choose
      obtain ⟨hdom_p, _⟩ := (mem_jacobiMaxOp_table1_third hα.1 hβ.2 n).choose_spec
      have hc1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval t)) (Set.Ioo (-1) 1) :=
        ((contDiffOn_one_add_cpow (-(β : ℂ))).of_le one_le_two).mul
          (contDiffOn_poly_ofReal_one α (-β) n)
      have hp_T₀ : (hmem.toLp _) ∈ T₀.domain := by
        refine (mem_slSepExt_zero_domain_of_mem h v₁ v₂ ⟨hmem.toLp _, hdom_p⟩).mpr ⟨?_, ?_⟩
        · exact ((bcValLeft_jacobiTwoLCFrame_limits_and_wronskTilde hα hβ ⟨_, hdom_p⟩).1
            hc1 hmem.coeFn_toLp.symm).1.trans (by
              rw [jacobiWronskTildeNeg_table1_third α hβ n,
                ite_eq_left_iff.mpr fun hle ↦ absurd hβ_neg.le hle])
        · exact ((bcValRight_jacobiTwoLCFrame_limits_and_wronskTilde hα hβ ⟨_, hdom_p⟩).1
            hc1 hmem.coeFn_toLp.symm).1.trans (by
              rw [jacobiWronskTildePos_table1_third hα.1 β n,
                ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hα0.not_gt])
      rw [hsmul n]; exact Submodule.smul_mem _ _ hp_T₀
    have hb_eig : ∀ n, T₀ ⟨b n, hb_T₀ n⟩ =
        ((((n : ℝ) - β) * ((n : ℝ) + 1 + α) : ℝ) : ℂ) • b n := fun n ↦ by
      rw [slSepExt_apply_eq h v₁ v₂ 0 0 ⟨b n, hb_T₀ n⟩]; exact (heig n).choose_spec
    have hlim : Tendsto (fun n : ℕ ↦ |((n : ℝ) - β) * ((n : ℝ) + 1 + α)|) atTop atTop :=
      (tendsto_abs_quadratic_atTop (1 + α - β) (-β * (1 + α))).congr fun n ↦ by
        congr 1; ring
    obtain ⟨hspec, hlb_iff⟩ := spectrum_eq_range_of_hilbertBasis hT₀_sa b _ hb_T₀ hb_eig hlim
    have hpos : 0 < (-β) * (1 + α) := mul_pos (by linarith) (by linarith [hα.1])
    have hT₀_lb : T₀.HasLowerBound ((-β) * (1 + α)) := (hlb_iff _).mpr fun n ↦ by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [hα.1]
    exact ⟨hspec, hpos, hasLowerBound_of_le hmin_le hT₀_lb,
      zero_mem_resolventSet_of_lb_pos hT₀_sa hpos hT₀_lb⟩
  · rintro ⟨hα_neg, hβ_neg⟩
    obtain ⟨b, c, hsmul, heig⟩ := exists_hilbertBasis_table1_fourth hα.2 hβ.2
    have hb_T₀ : ∀ n, b n ∈ T₀.domain := fun n ↦ by
      let hmem := (mem_jacobiMaxOp_table1_fourth hα.2 hβ.2 n).choose
      obtain ⟨hdom_p, _⟩ := (mem_jacobiMaxOp_table1_fourth hα.2 hβ.2 n).choose_spec
      have hc1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
          ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)) (Set.Ioo (-1) 1) :=
        ((((contDiffOn_one_sub_cpow (-(α : ℂ))).mul
          (contDiffOn_one_add_cpow (-(β : ℂ)))).of_le one_le_two)).mul
          (contDiffOn_poly_ofReal_one (-α) (-β) n)
      have hp_T₀ : (hmem.toLp _) ∈ T₀.domain := by
        refine (mem_slSepExt_zero_domain_of_mem h v₁ v₂ ⟨hmem.toLp _, hdom_p⟩).mpr ⟨?_, ?_⟩
        · exact ((bcValLeft_jacobiTwoLCFrame_limits_and_wronskTilde hα hβ ⟨_, hdom_p⟩).1
            hc1 hmem.coeFn_toLp.symm).1.trans (by
              rw [jacobiWronskTildeNeg_table1_fourth α hβ n,
                ite_eq_left_iff.mpr fun hle ↦ absurd hβ_neg.le hle])
        · exact ((bcValRight_jacobiTwoLCFrame_limits_and_wronskTilde hα hβ ⟨_, hdom_p⟩).1
            hc1 hmem.coeFn_toLp.symm).1.trans (by
              rw [jacobiWronskTildePos_table1_fourth hα β n,
                ite_eq_left_iff.mpr fun hle ↦ absurd hα_neg.le hle])
      rw [hsmul n]; exact Submodule.smul_mem _ _ hp_T₀
    have hb_eig : ∀ n, T₀ ⟨b n, hb_T₀ n⟩ =
        ((((n : ℝ) - α - β) * ((n : ℝ) + 1) : ℝ) : ℂ) • b n := fun n ↦ by
      rw [slSepExt_apply_eq h v₁ v₂ 0 0 ⟨b n, hb_T₀ n⟩]; exact (heig n).choose_spec
    have hlim : Tendsto (fun n : ℕ ↦ |((n : ℝ) - α - β) * ((n : ℝ) + 1)|) atTop atTop :=
      (tendsto_abs_quadratic_atTop (1 - α - β) (-(α + β))).congr fun n ↦ by
        congr 1; ring
    obtain ⟨hspec, hlb_iff⟩ := spectrum_eq_range_of_hilbertBasis hT₀_sa b _ hb_T₀ hb_eig hlim
    have hpos : 0 < -(α + β) := by linarith
    have hT₀_lb : T₀.HasLowerBound (-(α + β)) := (hlb_iff _).mpr fun n ↦ by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    exact ⟨hspec, hpos, hasLowerBound_of_le hmin_le hT₀_lb,
      zero_mem_resolventSet_of_lb_pos hT₀_sa hpos hT₀_lb⟩

/-! ### 4. One-Limit-Point Friedrichs Spectra `(I)`–`(VI)` (`(6.27)`–`(6.32)`) -/

/-- **Exact discrete spectra of `T_{0,α,β} = T_{F,α,β}` across all six one-limit-point regimes
`(I)`–`(VI)` in `(6.27)`–`(6.32)` (`α ∈ (-∞, -1] ∪ [1, ∞)`, `β ∈ (-1, 1)`)**:
- `(I)`: `1 ≤ α ∧ β < 0` ⟹ `σ(T_{F,α,β}) = { (n - β)(n + 1 + α) }`.
- `(II)` & `(III)`: `1 ≤ α ∧ 0 ≤ β` ⟹ `σ(T_{F,α,β}) = { n(n + 1 + α + β) }`.
- `(IV)`: `α ≤ -1 ∧ β < 0` ⟹ `σ(T_{F,α,β}) = { (n - α - β)(n + 1) }`.
- `(V)` & `(VI)`: `α ≤ -1 ∧ 0 ≤ β` ⟹ `σ(T_{F,α,β}) = { (n - α)(n + 1 + β) }`. -/
theorem jacobiOneLC_friedrichs_spectra {α β : ℝ} (hα : α ≤ -1 ∨ 1 ≤ α)
    (hβ : β ∈ Set.Ioo (-1) 1) :
    let T₀ := slOneLCExt (jacobiHyp2_1 α β) (jacobiOneLCFrame1 α hβ) (jacobiOneLCFrame2 α hβ) 0
    (1 ≤ α ∧ β < 0 →
      T₀.spectrum = Set.range (fun n : ℕ ↦ ((((n : ℝ) - β) * ((n : ℝ) + 1 + α) : ℝ) : ℂ))) ∧
    (1 ≤ α ∧ 0 ≤ β →
      T₀.spectrum = Set.range (fun n : ℕ ↦ (((n : ℝ) * ((n : ℝ) + 1 + α + β) : ℝ) : ℂ))) ∧
    (α ≤ -1 ∧ β < 0 →
      T₀.spectrum = Set.range (fun n : ℕ ↦ ((((n : ℝ) - α - β) * ((n : ℝ) + 1) : ℝ) : ℂ))) ∧
    (α ≤ -1 ∧ 0 ≤ β →
      T₀.spectrum = Set.range (fun n : ℕ ↦ ((((n : ℝ) - α) * ((n : ℝ) + 1 + β) : ℝ) : ℂ))) := by
  intro T₀
  let h := jacobiHyp2_1 α β
  let v₁ := jacobiOneLCFrame1 α hβ
  let v₂ := jacobiOneLCFrame2 α hβ
  have hα_not : α ∉ Set.Ioo (-1) 1 := by
    rcases hα with hle | hge
    · exact fun hm ↦ by linarith [hm.1]
    · exact fun hm ↦ by linarith [hm.2]
  have hLP := (isLimitPointAtRight_jacobi_iff α β).mpr hα_not
  have hv := isRealSLLeftBoundaryFrame_jacobiOneLCFrame α hβ
  have hT₀_sa : IsSelfAdjoint T₀ := isSelfAdjoint_slOneLCExt hLP hv.1 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hα1, hβ_neg⟩
    have hα_gt : -1 < α := by linarith
    obtain ⟨b, _, hsmul, heig⟩ := exists_hilbertBasis_table1_third hα_gt hβ.2
    have hb_T₀ : ∀ n, b n ∈ T₀.domain := fun n ↦ by
      let hmem := (mem_jacobiMaxOp_table1_third hα_gt hβ.2 n).choose
      obtain ⟨hdom_p, _⟩ := (mem_jacobiMaxOp_table1_third hα_gt hβ.2 n).choose_spec
      have hc1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval t)) (Set.Ioo (-1) 1) :=
        ((contDiffOn_one_add_cpow (-(β : ℂ))).of_le one_le_two).mul
          (contDiffOn_poly_ofReal_one α (-β) n)
      have hp_T₀ : (hmem.toLp _) ∈ T₀.domain := by
        refine (mem_slOneLCExt_zero_domain_of_mem h v₁ v₂ ⟨hmem.toLp _, hdom_p⟩).mpr ?_
        exact ((bcValLeft_jacobiOneLCFrame_limits_and_wronskTilde α hβ ⟨_, hdom_p⟩).1
          hc1 hmem.coeFn_toLp.symm).1.trans (by
            rw [jacobiWronskTildeNeg_table1_third α hβ n,
              ite_eq_left_iff.mpr fun hle ↦ absurd hβ_neg.le hle])
      rw [hsmul n]; exact Submodule.smul_mem _ _ hp_T₀
    have hb_eig : ∀ n, T₀ ⟨b n, hb_T₀ n⟩ =
        ((((n : ℝ) - β) * ((n : ℝ) + 1 + α) : ℝ) : ℂ) • b n := fun n ↦ by
      rw [slOneLCExt_apply_eq h v₁ v₂ 0 ⟨b n, hb_T₀ n⟩]; exact (heig n).choose_spec
    have hlim : Tendsto (fun n : ℕ ↦ |((n : ℝ) - β) * ((n : ℝ) + 1 + α)|) atTop atTop :=
      (tendsto_abs_quadratic_atTop (1 + α - β) (-β * (1 + α))).congr fun n ↦ by congr 1; ring
    exact (spectrum_eq_range_of_hilbertBasis hT₀_sa b _ hb_T₀ hb_eig hlim).1
  · rintro ⟨hα1, hβ0⟩
    have hα_gt : -1 < α := by linarith
    obtain ⟨b, _, hsmul, heig⟩ := exists_hilbertBasis_table1_first hα_gt hβ.1
    have hb_T₀ : ∀ n, b n ∈ T₀.domain := fun n ↦ by
      let hmem := (mem_jacobiMaxOp_table1_first hα_gt hβ.1 n).choose
      obtain ⟨hdom_p, _⟩ := (mem_jacobiMaxOp_table1_first hα_gt hβ.1 n).choose_spec
      have hc1 : ContDiffOn ℝ 1
          (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t)) (Set.Ioo (-1) 1) :=
        contDiffOn_poly_ofReal_one α β n
      have hp_T₀ : (hmem.toLp _) ∈ T₀.domain := by
        refine (mem_slOneLCExt_zero_domain_of_mem h v₁ v₂ ⟨hmem.toLp _, hdom_p⟩).mpr ?_
        exact ((bcValLeft_jacobiOneLCFrame_limits_and_wronskTilde α hβ ⟨_, hdom_p⟩).1
          hc1 hmem.coeFn_toLp.symm).1.trans (by
            rw [jacobiWronskTildeNeg_table1_first α hβ.1 n,
              ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hβ0.not_gt])
      rw [hsmul n]; exact Submodule.smul_mem _ _ hp_T₀
    have hb_eig : ∀ n, T₀ ⟨b n, hb_T₀ n⟩ =
        (((n : ℝ) * ((n : ℝ) + 1 + α + β) : ℝ) : ℂ) • b n := fun n ↦ by
      rw [slOneLCExt_apply_eq h v₁ v₂ 0 ⟨b n, hb_T₀ n⟩]; exact (heig n).choose_spec
    have hlim : Tendsto (fun n : ℕ ↦ |(n : ℝ) * ((n : ℝ) + 1 + α + β)|) atTop atTop :=
      (tendsto_abs_quadratic_atTop (1 + α + β) 0).congr fun n ↦ by simp [add_assoc]
    exact (spectrum_eq_range_of_hilbertBasis hT₀_sa b _ hb_T₀ hb_eig hlim).1
  · rintro ⟨hα_le, hβ_neg⟩
    have hα_lt : α < 1 := by linarith
    obtain ⟨b, _, hsmul, heig⟩ := exists_hilbertBasis_table1_fourth hα_lt hβ.2
    have hb_T₀ : ∀ n, b n ∈ T₀.domain := fun n ↦ by
      let hmem := (mem_jacobiMaxOp_table1_fourth hα_lt hβ.2 n).choose
      obtain ⟨hdom_p, _⟩ := (mem_jacobiMaxOp_table1_fourth hα_lt hβ.2 n).choose_spec
      have hc1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
          ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)) (Set.Ioo (-1) 1) :=
        (((contDiffOn_one_sub_cpow (-(α : ℂ))).mul
          (contDiffOn_one_add_cpow (-(β : ℂ)))).of_le one_le_two).mul
          (contDiffOn_poly_ofReal_one (-α) (-β) n)
      have hp_T₀ : (hmem.toLp _) ∈ T₀.domain := by
        refine (mem_slOneLCExt_zero_domain_of_mem h v₁ v₂ ⟨hmem.toLp _, hdom_p⟩).mpr ?_
        exact ((bcValLeft_jacobiOneLCFrame_limits_and_wronskTilde α hβ ⟨_, hdom_p⟩).1
          hc1 hmem.coeFn_toLp.symm).1.trans (by
            rw [jacobiWronskTildeNeg_table1_fourth α hβ n,
              ite_eq_left_iff.mpr fun hle ↦ absurd hβ_neg.le hle])
      rw [hsmul n]; exact Submodule.smul_mem _ _ hp_T₀
    have hb_eig : ∀ n, T₀ ⟨b n, hb_T₀ n⟩ =
        ((((n : ℝ) - α - β) * ((n : ℝ) + 1) : ℝ) : ℂ) • b n := fun n ↦ by
      rw [slOneLCExt_apply_eq h v₁ v₂ 0 ⟨b n, hb_T₀ n⟩]; exact (heig n).choose_spec
    have hlim : Tendsto (fun n : ℕ ↦ |((n : ℝ) - α - β) * ((n : ℝ) + 1)|) atTop atTop :=
      (tendsto_abs_quadratic_atTop (1 - α - β) (-(α + β))).congr fun n ↦ by congr 1; ring
    exact (spectrum_eq_range_of_hilbertBasis hT₀_sa b _ hb_T₀ hb_eig hlim).1
  · rintro ⟨hα_le, hβ0⟩
    have hα_lt : α < 1 := by linarith
    obtain ⟨b, _, hsmul, heig⟩ := exists_hilbertBasis_table1_second hα_lt hβ.1
    have hb_T₀ : ∀ n, b n ∈ T₀.domain := fun n ↦ by
      let hmem := (mem_jacobiMaxOp_table1_second hα_lt hβ.1 n).choose
      obtain ⟨hdom_p, _⟩ := (mem_jacobiMaxOp_table1_second hα_lt hβ.1 n).choose_spec
      have hc1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval t)) (Set.Ioo (-1) 1) :=
        ((contDiffOn_one_sub_cpow (-(α : ℂ))).of_le one_le_two).mul
          (contDiffOn_poly_ofReal_one (-α) β n)
      have hp_T₀ : (hmem.toLp _) ∈ T₀.domain := by
        refine (mem_slOneLCExt_zero_domain_of_mem h v₁ v₂ ⟨hmem.toLp _, hdom_p⟩).mpr ?_
        exact ((bcValLeft_jacobiOneLCFrame_limits_and_wronskTilde α hβ ⟨_, hdom_p⟩).1
          hc1 hmem.coeFn_toLp.symm).1.trans (by
            rw [jacobiWronskTildeNeg_table1_second α hβ.1 n,
              ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hβ0.not_gt])
      rw [hsmul n]; exact Submodule.smul_mem _ _ hp_T₀
    have hb_eig : ∀ n, T₀ ⟨b n, hb_T₀ n⟩ =
        ((((n : ℝ) - α) * ((n : ℝ) + 1 + β) : ℝ) : ℂ) • b n := fun n ↦ by
      rw [slOneLCExt_apply_eq h v₁ v₂ 0 ⟨b n, hb_T₀ n⟩]; exact (heig n).choose_spec
    have hlim : Tendsto (fun n : ℕ ↦ |((n : ℝ) - α) * ((n : ℝ) + 1 + β)|) atTop atTop :=
      (tendsto_abs_quadratic_atTop (1 - α + β) (-α * (1 + β))).congr fun n ↦ by congr 1; ring
    exact (spectrum_eq_range_of_hilbertBasis hT₀_sa b _ hb_T₀ hb_eig hlim).1

end Papers.arxiv_2110_15913

end

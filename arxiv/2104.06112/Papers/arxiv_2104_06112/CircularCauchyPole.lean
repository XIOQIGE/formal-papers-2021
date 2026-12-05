module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06112.CircularCauchyKL
public import Papers.arxiv_2104_06112.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic

/-!
# Lower-Half-Plane Pole and Infinite Second Moment of the Unclamped Circular One-Step Estimator

This module formalizes the finite-sample second-moment divergence of the unclamped circular
one-step estimator `circularOneStepEstimator` (`W_n = φ_α(Z_n)`) in Section 5 of
`arXiv:2104.06112v2` under standard Lean axioms:

* Defines the concrete upper-half-plane chart parameter `poleChartParam` (`α = 4i / 5`) and the
  standard Cayley generator `stdCayleyGen` on `stdCayleyDomain = {z : ℂ | -3 / 4 < Im z}`, and
  proves `isQuasiArithmeticGenerator_stdCayleyGen` and `hasExpMoment_stdCayleyGen`, showing that
  every generator and exponential-moment hypothesis of Section 1.1 and Theorems 4.1, 4.2, 5.2,
  and 5.3 is satisfied.
* Proves unconditionally for every even sample size `2 * m` (`m ≥ 1`) that when `X̃_k` are i.i.d.
  with law `circularCauchyMeasure 0`, the one-step update `Z_{2m}` crosses into the lower
  half-plane and hits the simple pole `conj α = -4i / 5` of `φ_α` transversely on a codimension-2
  submanifold inside the support of the sample law, causing the second moment
  `∫⁻ ω, ‖circularOneStepEstimator ... (2 * m) ω - 0‖ₑ ^ 2 ∂P = ⊤`
  (`lintegral_norm_sq_circularOneStepEstimator_eq_top`) and hence
  `¬ MemLp (circularOneStepEstimator ...) 2 P` (`not_memLp_two_circularOneStepEstimator`).

Consequently, Theorem 5.3 (`\label{Var-CR-cc}`) requires clamping `Z_n` to the closed upper
half-plane prior to applying `φ_α`, as formalized by `clampedCircularOneStep`.

## Main declarations

* `Papers.«arxiv-2104.06112».poleChartParam`
* `Papers.«arxiv-2104.06112».stdCayleyDomain`
* `Papers.«arxiv-2104.06112».stdCayleyGen`
* `Papers.«arxiv-2104.06112».isQuasiArithmeticGenerator_stdCayleyGen`
* `Papers.«arxiv-2104.06112».hasExpMoment_stdCayleyGen`
* `Papers.«arxiv-2104.06112».lintegral_norm_sq_circularOneStepEstimator_eq_top`
* `Papers.«arxiv-2104.06112».not_memLp_two_circularOneStepEstimator`

## Source correspondence & formalization notes

* Section 5 (`2-LDP-GM-revision.tex`, lines 432, 451–453): unclamped `W_n = φ_α(Z_n)` versus
  clamped `Ŵ_n` (`clampedCircularOneStep`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real

/-! ### Section 1: Concrete chart parameter and admissible Cayley generator -/

/-- Upper-half-plane Möbius chart parameter `α = 4i / 5 ∈ ℍ` (with simple pole at
`conj α = -4i / 5`). -/
noncomputable def poleChartParam : ℍ := ⟨(4 / 5 : ℝ) * Complex.I, by simp⟩

@[simp]
theorem coe_poleChartParam : ((poleChartParam : ℍ) : ℂ) = (4 / 5 : ℝ) * Complex.I := by rfl

@[simp]
theorem poleChartParam_re : poleChartParam.re = 0 := by
  rw [← UpperHalfPlane.coe_re, coe_poleChartParam]; simp

@[simp]
theorem poleChartParam_im : poleChartParam.im = 4 / 5 := by
  rw [← UpperHalfPlane.coe_im, coe_poleChartParam]; simp

/-- Open half-plane domain `{z ∈ ℂ | -3 / 4 < Im z}` containing `ℍ̄` and avoiding the pole `-i`
of `stdCayleyGen`. -/
def stdCayleyDomain : Set ℂ := {z : ℂ | -(3 / 4 : ℝ) < z.im}

@[simp]
theorem mem_stdCayleyDomain_iff {z : ℂ} : z ∈ stdCayleyDomain ↔ -(3 / 4 : ℝ) < z.im := by rfl

/-- Standard Cayley generator `f(z) = (z - i) / (z + i) = cayleyKernel z UpperHalfPlane.I`. -/
noncomputable def stdCayleyGen (z : ℂ) : ℂ := cayleyKernel z UpperHalfPlane.I

@[simp]
theorem stdCayleyGen_apply (z : ℂ) : stdCayleyGen z = cayleyKernel z UpperHalfPlane.I := by rfl

private theorem stdCayleyGen_eq_mobiusToDisc : stdCayleyGen = mobiusToDisc UpperHalfPlane.I := by
  ext z; simp

private theorem ne_conj_I_of_mem_stdCayleyDomain {z : ℂ} (hz : z ∈ stdCayleyDomain) :
    z ≠ starRingEnd ℂ (UpperHalfPlane.I : ℂ) := by
  intro h
  have hz_im : -(3 / 4 : ℝ) < z.im := mem_stdCayleyDomain_iff.mp hz
  have hI : (starRingEnd ℂ (UpperHalfPlane.I : ℂ)).im = -1 := by
    have hc : ((UpperHalfPlane.I : ℍ) : ℂ) = Complex.I := rfl
    rw [hc, Complex.conj_I, Complex.neg_im, Complex.I_im]
  rw [h, hI] at hz_im; norm_num at hz_im

/-- `(stdCayleyDomain, stdCayleyGen)` satisfies all quasi-arithmetic generator conditions of
Section 1.1 with excluded lower-half-plane point `α = -i / 2`. -/
theorem isQuasiArithmeticGenerator_stdCayleyGen :
    IsQuasiArithmeticGenerator (-(1 / 2 : ℝ) * Complex.I) stdCayleyDomain stdCayleyGen where
  im_nonpos := by simp
  isOpen_domain := isOpen_lt continuous_const Complex.continuous_im
  isPreconnected_domain := by
    refine (?_ : Convex ℝ stdCayleyDomain).isPreconnected
    intro x hx y hy a b ha hb hab
    rw [mem_stdCayleyDomain_iff] at hx hy ⊢
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; linarith
    · linarith [mul_lt_mul_of_pos_left hx ha_pos, mul_le_mul_of_nonneg_left hy.le hb]
  subset_domain := fun z hz ↦ by
    rw [mem_closedUHPSlit_iff] at hz; rw [mem_stdCayleyDomain_iff]; linarith [hz.1]
  differentiableOn := by
    rw [stdCayleyGen_eq_mobiusToDisc]
    exact fun z hz ↦ (hasDerivAt_mobiusToDisc UpperHalfPlane.I
      (ne_conj_I_of_mem_stdCayleyDomain hz)).differentiableAt.differentiableWithinAt
  injOn := by
    rw [stdCayleyGen_eq_mobiusToDisc]
    intro z₁ hz₁ z₂ hz₂ h
    have h1 := mobiusFromDisc_mobiusToDisc UpperHalfPlane.I (ne_conj_I_of_mem_stdCayleyDomain hz₁)
    have h2 := mobiusFromDisc_mobiusToDisc UpperHalfPlane.I (ne_conj_I_of_mem_stdCayleyDomain hz₂)
    rw [h] at h1; exact h1.symm.trans h2
  convex_image := by
    have himg : stdCayleyGen '' closedUHPSlit (-(1 / 2 : ℝ) * Complex.I) =
        Metric.closedBall (0 : ℂ) 1 \ {1} := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_closedUHPSlit_iff] at hz
        have hle : ‖stdCayleyGen z‖ ≤ 1 := by
          rw [stdCayleyGen_apply, ← mobiusToDisc_eq_cayleyKernel]
          exact norm_mobiusToDisc_le_one UpperHalfPlane.I (mem_closedUHP_iff.mpr hz.1)
        have hne1 : stdCayleyGen z ≠ 1 := by
          intro h1
          have hzne : z ≠ starRingEnd ℂ (UpperHalfPlane.I : ℂ) :=
            ne_conj_I_of_mem_stdCayleyDomain (by rw [mem_stdCayleyDomain_iff]; linarith [hz.1])
          have hm := mobiusFromDisc_mobiusToDisc UpperHalfPlane.I hzne
          rw [mobiusToDisc_eq_cayleyKernel, ← stdCayleyGen_apply, h1,
            mobiusFromDisc_apply, sub_self, div_zero] at hm
          subst hm; simp [cayleyKernel_apply] at h1; norm_num at h1
        exact ⟨by simpa using hle, hne1⟩
      · rintro ⟨hw_ball, hw_ne1⟩
        have hw_le : ‖w‖ ≤ 1 := by simpa using hw_ball
        let z : ℂ := mobiusFromDisc UpperHalfPlane.I w
        have hz_im : 0 ≤ z.im := by
          dsimp [z]; rw [im_mobiusFromDisc UpperHalfPlane.I hw_ne1, UpperHalfPlane.I_im, one_mul]
          have : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
          positivity
        have hz_ne : z ≠ -(1 / 2 : ℝ) * Complex.I := fun h ↦ by
          rw [h] at hz_im; simp at hz_im; linarith
        refine ⟨z, mem_closedUHPSlit_iff.mpr ⟨hz_im, hz_ne⟩, ?_⟩
        rw [stdCayleyGen_apply, ← mobiusToDisc_eq_cayleyKernel]
        exact mobiusToDisc_mobiusFromDisc UpperHalfPlane.I hw_ne1
    rw [himg]; intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨convex_closedBall (0 : ℂ) 1 hw₁.1 hw₂.1 ha hb hab, fun h1 ↦ ?_⟩
    have h1_eq : (a • w₁ + b • w₂).re = 1 := by rw [h1]; simp
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h1_eq
    have hre_lt : ∀ w : ℂ, w ∈ Metric.closedBall (0 : ℂ) 1 \ {1} → w.re < 1 := by
      intro w ⟨hwb, hwn⟩
      have hwl : ‖w‖ ≤ 1 := by simpa using hwb
      have hsq : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
        have hns : Complex.normSq w ≤ 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg w]
        rw [Complex.normSq_apply] at hns; nlinarith
      rcases ((le_abs_self _).trans ((Complex.abs_re_le_norm w).trans hwl)).eq_or_lt with hre1 | h
      · exfalso; apply hwn
        have him0 : w.im = 0 := by nlinarith
        apply Complex.ext <;> simp [hre1, him0]
      · exact h
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; linarith [hre_lt w₂ hw₂]
    · linarith [mul_le_of_le_one_right hb (hre_lt w₂ hw₂).le,
        mul_lt_of_lt_one_right ha_pos (hre_lt w₁ hw₁)]
  tendsto_sub_mul_zero := by
    let α₀ : ℂ := -(1 / 2 : ℝ) * Complex.I
    have hα_mem : α₀ ∈ stdCayleyDomain := by
      dsimp [α₀]; rw [mem_stdCayleyDomain_iff]; simp; norm_num
    have hdiff := (hasDerivAt_mobiusToDisc UpperHalfPlane.I
      (ne_conj_I_of_mem_stdCayleyDomain hα_mem)).continuousAt
    rw [← stdCayleyGen_eq_mobiusToDisc] at hdiff
    have hcont : ContinuousAt (fun z : ℂ ↦ (z - α₀) * stdCayleyGen z) α₀ :=
      (continuousAt_id.sub continuousAt_const).mul hdiff
    have hval : (α₀ - α₀) * stdCayleyGen α₀ = 0 := by simp
    rw [← hval]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  tendsto_div_norm_atTop := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_top : Tendsto (fun z : ℂ ↦ ‖z‖)
        (Filter.cocompact ℂ ⊓ 𝓟 (closedUHPSlit (-(1 / 2 : ℝ) * Complex.I))) atTop :=
      (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
    have hinv0 := tendsto_inv_atTop_zero.comp hnorm_top
    refine squeeze_zero' (Filter.Eventually.of_forall fun z ↦ norm_nonneg _) ?_ hinv0
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    have hz_uhp : z ∈ closedUHP := mem_closedUHP_iff.mpr (mem_closedUHPSlit_iff.mp hz).1
    have hle : ‖stdCayleyGen z‖ ≤ 1 := by
      rw [stdCayleyGen_apply, ← mobiusToDisc_eq_cayleyKernel]
      exact norm_mobiusToDisc_le_one UpperHalfPlane.I hz_uhp
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg z)) hle

/-- `stdCayleyGen` satisfies `HasExpMoment θ stdCayleyGen` for every `θ ∈ ℍ` since
`‖stdCayleyGen x‖ = 1` for all `x ∈ ℝ`. -/
theorem hasExpMoment_stdCayleyGen (θ : ℍ) : HasExpMoment θ stdCayleyGen := by
  rw [hasExpMoment_iff]; refine ⟨1, one_pos, ?_⟩
  have hconst : (fun x : ℝ ↦ Real.exp (1 * ‖stdCayleyGen (x : ℂ)‖)) = fun _ ↦ Real.exp 1 := by
    ext x; simp [stdCayleyGen_apply, norm_cayleyKernel_ofReal]
  rw [hconst]; exact integrable_const _

/-! ### Section 2: Smooth formula near `baseTuple`, pole hit, and invertible 2×2 Jacobian -/

private theorem genInv_stdCayleyGen_of_mem_openUnitDisc {w : ℂ} (hw : w ∈ openUnitDisc) :
    genInv stdCayleyDomain stdCayleyGen w = mobiusFromDisc UpperHalfPlane.I w := by
  have hz_mem : mobiusFromDisc UpperHalfPlane.I w ∈ stdCayleyDomain := by
    rw [mem_stdCayleyDomain_iff, ← coe_mobiusFromDiscUHP UpperHalfPlane.I hw,
      UpperHalfPlane.coe_im]
    linarith [(mobiusFromDiscUHP UpperHalfPlane.I hw).im_pos]
  have hfz : stdCayleyGen (mobiusFromDisc UpperHalfPlane.I w) = w := by
    rw [stdCayleyGen_apply, ← mobiusToDisc_eq_cayleyKernel,
      ← coe_mobiusFromDiscUHP UpperHalfPlane.I hw]
    exact mobiusToDisc_mobiusFromDiscUHP UpperHalfPlane.I hw
  conv_lhs => rw [← hfz]
  exact genInv_apply_image isQuasiArithmeticGenerator_stdCayleyGen.injOn hz_mem

private noncomputable def smoothY {n : ℕ} (x : Fin n → ℝ) : ℂ :=
  mobiusFromDisc UpperHalfPlane.I (sampleGenMean stdCayleyGen x)

private noncomputable def smoothZ {n : ℕ} (x : Fin n → ℝ) : ℂ :=
  oneStepFrom x (smoothY x)

private theorem quasiArithTuple_eq_smoothY_of_mem_openUnitDisc {n : ℕ} {x : Fin n → ℝ}
    (hx : sampleGenMean stdCayleyGen x ∈ openUnitDisc) :
    quasiArithTuple stdCayleyDomain stdCayleyGen x = smoothY x := by
  rw [quasiArithTuple_apply]; exact genInv_stdCayleyGen_of_mem_openUnitDisc hx

private theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] (m : ℕ) (g : ℕ → M) :
    ∑ j : Fin (2 * m), g j.1 = ∑ r ∈ Finset.range m, (g (2 * r) + g (2 * r + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcast : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [Finset.sum_range_succ]
    let e : Fin ((2 * m + 1) + 1) ≃ Fin (2 * (m + 1)) := finCongr hcast.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp [e, ih, add_assoc]

private def baseTuple (m : ℕ) : Fin (2 * m) → ℝ := fun j ↦ if Even j.1 then 2 else -2

private theorem stdCayleyGen_two : stdCayleyGen (2 : ℂ) = (3 - 4 * Complex.I) / 5 := by
  rw [stdCayleyGen_apply, cayleyKernel_apply]
  have hI : ((UpperHalfPlane.I : ℍ) : ℂ) = Complex.I := rfl
  rw [hI, Complex.conj_I, sub_neg_eq_add]
  apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num

private theorem stdCayleyGen_neg_two : stdCayleyGen (-2 : ℂ) = (3 + 4 * Complex.I) / 5 := by
  rw [stdCayleyGen_apply, cayleyKernel_apply]
  have hI : ((UpperHalfPlane.I : ℍ) : ℂ) = Complex.I := rfl
  rw [hI, Complex.conj_I, sub_neg_eq_add]
  apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num

private theorem sampleGenMean_baseTuple {m : ℕ} (hm : 1 ≤ m) :
    sampleGenMean stdCayleyGen (baseTuple m) = (3 / 5 : ℂ) := by
  rw [sampleGenMean_apply]
  let g : ℕ → ℝ := fun k ↦ if Even k then 2 else -2
  have hsum := sum_fin_two_mul m (fun k ↦ stdCayleyGen (g k : ℂ))
  change ((2 * m : ℕ) : ℂ)⁻¹ * ∑ j : Fin (2 * m), stdCayleyGen (g j.1 : ℂ) = _
  rw [hsum]
  have heven : ∀ r : ℕ, Even (2 * r) := fun r ↦ ⟨r, by ring⟩
  have hodd : ∀ r : ℕ, ¬ Even (2 * r + 1) := by intro r ⟨k, hk⟩; omega
  dsimp only [g]
  simp only [heven, ↓reduceIte, hodd, Complex.ofReal_ofNat, Complex.ofReal_neg]
  rw [stdCayleyGen_two, stdCayleyGen_neg_two]
  have hpair : (3 - 4 * Complex.I) / 5 + (3 + 4 * Complex.I) / 5 = (6 / 5 : ℂ) := by ring
  rw [hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hm_ne]; ring

private theorem smoothY_baseTuple {m : ℕ} (hm : 1 ≤ m) :
    smoothY (baseTuple m) = 4 * Complex.I := by
  dsimp [smoothY]; rw [sampleGenMean_baseTuple hm, mobiusFromDisc_apply]
  have hI : ((UpperHalfPlane.I : ℍ) : ℂ) = Complex.I := rfl
  rw [hI, Complex.conj_I]
  apply Complex.ext
  · simp [Complex.div_re, Complex.normSq_apply]
  · simp [Complex.div_im, Complex.normSq_apply]; norm_num

private theorem rawCayley_two_fourI : rawCayley 2 (4 * Complex.I) = (-3 - 4 * Complex.I) / 5 := by
  rw [rawCayley_apply]
  apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num

private theorem rawCayley_neg_two_fourI :
    rawCayley (-2) (4 * Complex.I) = (-3 + 4 * Complex.I) / 5 := by
  rw [rawCayley_apply]
  apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num

private theorem smoothZ_baseTuple {m : ℕ} (hm : 1 ≤ m) :
    smoothZ (baseTuple m) = -(4 / 5 : ℝ) * Complex.I := by
  dsimp [smoothZ]; rw [smoothY_baseTuple hm, oneStepFrom_apply]
  let g : ℕ → ℝ := fun k ↦ if Even k then 2 else -2
  have hsum := sum_fin_two_mul m (fun k ↦ rawCayley (g k) (4 * Complex.I))
  change 4 * Complex.I + 2 * ↑(4 * Complex.I).im * Complex.I / ((2 * m : ℕ) : ℂ) *
    ∑ j : Fin (2 * m), rawCayley (g j.1) (4 * Complex.I) = _
  rw [hsum]
  have heven : ∀ r : ℕ, Even (2 * r) := fun r ↦ ⟨r, by ring⟩
  have hodd : ∀ r : ℕ, ¬ Even (2 * r + 1) := by intro r ⟨k, hk⟩; omega
  dsimp only [g]
  simp only [heven, ↓reduceIte, hodd, rawCayley_two_fourI, rawCayley_neg_two_fourI]
  have hpair : (-3 - 4 * Complex.I) / 5 + (-3 + 4 * Complex.I) / 5 = (-6 / 5 : ℂ) := by ring
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have him : (4 * Complex.I).im = 4 := by simp
  rw [hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul, him]
  push_cast; field_simp [hm_ne]; ring

private theorem contDiffAt_complex_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℂ} {x : E} {k : WithTop ℕ∞}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) (hg0 : g x ≠ 0) :
    ContDiffAt ℝ k (fun y ↦ f y / g y) x := by
  simpa [div_eq_mul_inv] using hf.mul ((contDiffAt_inv ℝ hg0).comp x hg)

private theorem contDiff_stdCayleyGen_ofReal :
    ContDiff ℝ ⊤ (fun r : ℝ ↦ stdCayleyGen (r : ℂ)) := by
  rw [contDiff_iff_contDiffAt]; intro r
  have hI : ((UpperHalfPlane.I : ℍ) : ℂ) = Complex.I := rfl
  have hfun : (fun s : ℝ ↦ stdCayleyGen (s : ℂ)) =
      fun s : ℝ ↦ ((Complex.ofRealCLM s) - Complex.I) / ((Complex.ofRealCLM s) + Complex.I) := by
    ext s; rw [stdCayleyGen_apply, cayleyKernel_apply, hI, Complex.conj_I, sub_neg_eq_add]; rfl
  rw [hfun]
  refine contDiffAt_complex_div
    (Complex.ofRealCLM.contDiff.contDiffAt.sub contDiffAt_const)
    (Complex.ofRealCLM.contDiff.contDiffAt.add contDiffAt_const) fun h ↦ ?_
  have := congrArg Complex.im h; simp at this

private theorem contDiff_sampleGenMean_stdCayleyGen {n : ℕ} :
    ContDiff ℝ ⊤ (sampleGenMean stdCayleyGen : (Fin n → ℝ) → ℂ) := by
  rw [contDiff_iff_contDiffAt]; intro x
  rw [funext (sampleGenMean_apply stdCayleyGen)]
  refine contDiffAt_const.mul (ContDiffAt.sum fun j _ ↦ ?_)
  exact (contDiff_stdCayleyGen_ofReal.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff).contDiffAt

private theorem continuous_sampleGenMean_stdCayleyGen {n : ℕ} :
    Continuous (sampleGenMean stdCayleyGen : (Fin n → ℝ) → ℂ) :=
  contDiff_sampleGenMean_stdCayleyGen.continuous

private theorem contDiffAt_smoothZ_of_mem_openUnitDisc {n : ℕ} {x : Fin n → ℝ}
    (hx : sampleGenMean stdCayleyGen x ∈ openUnitDisc) :
    ContDiffAt ℝ ⊤ smoothZ x := by
  have hmean : ContDiffAt ℝ ⊤ (sampleGenMean stdCayleyGen) x :=
    contDiff_sampleGenMean_stdCayleyGen.contDiffAt
  have hw1 : 1 - sampleGenMean stdCayleyGen x ≠ 0 := by
    have hlt : ‖sampleGenMean stdCayleyGen x‖ < 1 := mem_openUnitDisc_iff.mp hx
    intro h0; rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl _ hlt
  have hY : ContDiffAt ℝ ⊤ smoothY x := by
    have hfun : (smoothY : (Fin n → ℝ) → ℂ) = fun y ↦
        ((UpperHalfPlane.I : ℂ) -
          starRingEnd ℂ (UpperHalfPlane.I : ℂ) * sampleGenMean stdCayleyGen y) /
          (1 - sampleGenMean stdCayleyGen y) := by
      ext y; dsimp only [smoothY]; rw [mobiusFromDisc_apply]
    rw [hfun]
    exact contDiffAt_complex_div (contDiffAt_const.sub (contDiffAt_const.mul hmean))
      (contDiffAt_const.sub hmean) hw1
  have hY_im_pos : 0 < (smoothY x).im := by
    dsimp [smoothY]; rw [← coe_mobiusFromDiscUHP UpperHalfPlane.I hx, UpperHalfPlane.coe_im]
    exact (mobiusFromDiscUHP UpperHalfPlane.I hx).im_pos
  have hconjY : ContDiffAt ℝ ⊤ (fun y : Fin n → ℝ ↦ starRingEnd ℂ (smoothY y)) x :=
    (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt).comp x hY
  have himY : ContDiffAt ℝ ⊤ (fun y : Fin n → ℝ ↦ Complex.ofRealCLM (Complex.imCLM (smoothY y)))
      x := ((Complex.ofRealCLM.comp Complex.imCLM).contDiff.contDiffAt).comp x hY
  have hraw : ∀ j : Fin n,
      ContDiffAt ℝ ⊤ (fun y : Fin n → ℝ ↦ rawCayley (y j) (smoothY y)) x := by
    intro j
    have hj : ContDiffAt ℝ ⊤ (fun y : Fin n → ℝ ↦ Complex.ofRealCLM (y j)) x :=
      (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)).contDiff.contDiffAt
    have hden_ne : (x j : ℂ) - starRingEnd ℂ (smoothY x) ≠ 0 := fun h0 ↦ by
      have him0 := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.conj_im, zero_sub, neg_neg,
        Complex.zero_im] at him0
      linarith
    have hraw_eq : (fun y : Fin n → ℝ ↦ rawCayley (y j) (smoothY y)) = fun y ↦
        (Complex.ofRealCLM (y j) - smoothY y) /
          (Complex.ofRealCLM (y j) - starRingEnd ℂ (smoothY y)) := by
      ext y; rw [rawCayley_apply]; rfl
    rw [hraw_eq]; exact contDiffAt_complex_div (hj.sub hY) (hj.sub hconjY) hden_ne
  have hZ_eq : (smoothZ : (Fin n → ℝ) → ℂ) = fun y ↦
      smoothY y +
        (2 * Complex.ofRealCLM (Complex.imCLM (smoothY y)) * Complex.I * ((n : ℂ)⁻¹)) *
          ∑ j : Fin n, rawCayley (y j) (smoothY y) := by
    ext y; dsimp [smoothZ]; rw [oneStepFrom_apply, div_eq_mul_inv]
  rw [hZ_eq]
  exact hY.add (((contDiffAt_const.mul himY).mul contDiffAt_const).mul contDiffAt_const |>.mul
    (ContDiffAt.sum fun j _ ↦ hraw j))

private abbrev TailSpace (m : ℕ) : Type := {j : Fin (2 * m) // 2 ≤ j.1} → ℝ

private def mergeCLM (m : ℕ) : (TailSpace m × (ℝ × ℝ)) →L[ℝ] (Fin (2 * m) → ℝ) :=
  ContinuousLinearMap.pi fun j : Fin (2 * m) ↦
    if h2 : 2 ≤ j.1 then
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : {i : Fin (2 * m) // 2 ≤ i.1} ↦ ℝ)
        ⟨j, h2⟩).comp (ContinuousLinearMap.fst ℝ (TailSpace m) (ℝ × ℝ))
    else if j.1 = 0 then
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (TailSpace m) (ℝ × ℝ))
    else
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (TailSpace m) (ℝ × ℝ))

private theorem mergeCLM_apply (m : ℕ) (p : TailSpace m × (ℝ × ℝ)) (j : Fin (2 * m)) :
    mergeCLM m p j =
      if h2 : 2 ≤ j.1 then p.1 ⟨j, h2⟩ else if j.1 = 0 then p.2.1 else p.2.2 := by
  simp only [mergeCLM, ContinuousLinearMap.pi_apply]; split_ifs <;> rfl

private def baseTail (m : ℕ) : TailSpace m := fun i ↦ baseTuple m i.1

private theorem mergeCLM_base {m : ℕ} (_hm : 1 ≤ m) :
    mergeCLM m (baseTail m, (2, -2)) = baseTuple m := by
  ext j; rw [mergeCLM_apply]; split_ifs with h2 h0
  · rfl
  · simp [baseTuple, h0]
  · have hj1 : j.1 = 1 := by omega
    have hnot : ¬ Even (1 : ℕ) := by decide
    simp [baseTuple, hj1, hnot]

private noncomputable def poleResidual (m : ℕ) (p : TailSpace m × (ℝ × ℝ)) : ℂ :=
  smoothZ (mergeCLM m p) - starRingEnd ℂ (poleChartParam : ℂ)

private theorem poleResidual_base {m : ℕ} (hm : 1 ≤ m) :
    poleResidual m (baseTail m, (2, -2)) = 0 := by
  dsimp [poleResidual]
  rw [mergeCLM_base hm, smoothZ_baseTuple hm, coe_poleChartParam, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private theorem contDiffAt_poleResidual_base {m : ℕ} (hm : 1 ≤ m) :
    ContDiffAt ℝ ⊤ (poleResidual m) (baseTail m, (2, -2)) := by
  have hmem : sampleGenMean stdCayleyGen (mergeCLM m (baseTail m, (2, -2))) ∈ openUnitDisc := by
    rw [mergeCLM_base hm, sampleGenMean_baseTuple hm, mem_openUnitDisc_iff]; norm_num
  exact ((contDiffAt_smoothZ_of_mem_openUnitDisc hmem).comp (baseTail m, (2, -2))
    (mergeCLM m).contDiff.contDiffAt).sub contDiffAt_const

private theorem hasDerivAt_complex_div_real {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hg0 : g t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ f s / g s) ((f' * g t - f t * g') / g t ^ 2) t := by
  have hinv : HasDerivAt (fun s : ℝ ↦ (g s)⁻¹) (-(g' / g t ^ 2)) t := by
    simpa [Function.comp_def, smul_eq_mul, div_eq_mul_inv] using (hasDerivAt_inv hg0).scomp t hg
  have hmul : HasDerivAt (fun s : ℝ ↦ f s * (g s)⁻¹)
      (f' * (g t)⁻¹ + f t * -(g' / g t ^ 2)) t := hf.mul hinv
  have hderiv : f' * (g t)⁻¹ + f t * -(g' / g t ^ 2) = (f' * g t - f t * g') / g t ^ 2 := by
    field_simp [hg0]; ring
  simpa only [div_eq_mul_inv] using hmul.congr_deriv hderiv

private theorem hasDerivAt_ofReal_complex (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h0 : (fun h : ℝ ↦ ((t + h : ℝ) : ℂ) - (t : ℂ) - h • (1 : ℂ)) = fun _ ↦ 0 := by
    ext h; simp [Complex.real_smul]
  rw [h0]; exact Asymptotics.isLittleO_zero _ _

private theorem hasDerivAt_stdCayleyGen_line (a c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ stdCayleyGen ((a + c * t : ℝ) : ℂ))
      ((2 * Complex.I * (c : ℂ)) / ((a : ℂ) + Complex.I) ^ 2) 0 := by
  have hI : ((UpperHalfPlane.I : ℍ) : ℂ) = Complex.I := rfl
  have hfun : (fun t : ℝ ↦ stdCayleyGen ((a + c * t : ℝ) : ℂ)) =
      fun t : ℝ ↦ (((a : ℂ) + (c : ℂ) * (t : ℂ)) - Complex.I) /
        (((a : ℂ) + (c : ℂ) * (t : ℂ)) + Complex.I) := by
    ext t; rw [stdCayleyGen_apply, cayleyKernel_apply, hI, Complex.conj_I, sub_neg_eq_add]
    push_cast; rfl
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℝ ↦ (a : ℂ) + (c : ℂ) * (t : ℂ)) (c : ℂ) 0 := by
    simpa using ((hasDerivAt_ofReal_complex 0).const_mul (c : ℂ)).const_add (a : ℂ)
  have hden0 : ((a : ℂ) + (c : ℂ) * ((0 : ℝ) : ℂ)) + Complex.I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this
  refine (hasDerivAt_complex_div_real (hlin.sub_const Complex.I)
    (hlin.add_const Complex.I) hden0).congr_deriv ?_
  simp only [Complex.ofReal_zero, mul_zero, add_zero]; ring

private theorem directional_deriv_poleResidual {m : ℕ} (hm : 1 ≤ m) (c₀ c₁ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ poleResidual m (baseTail m, (2 + c₀ * t, -2 + c₁ * t)))
      (let w' : ℂ := ((2 * m : ℕ) : ℂ)⁻¹ *
          ((2 * Complex.I * (c₀ : ℂ)) / ((2 : ℂ) + Complex.I) ^ 2 +
            (2 * Complex.I * (c₁ : ℂ)) / ((-2 : ℂ) + Complex.I) ^ 2)
       let Y' : ℂ := (25 / 2 : ℂ) * Complex.I * w'
       let R' : ℂ := ((2 * m : ℕ) : ℂ)⁻¹ *
          ((c₀ : ℂ) * (8 - 6 * Complex.I) / 25 + (c₁ : ℂ) * (-8 - 6 * Complex.I) / 25) +
          (Complex.I / 5) * Y' + (Complex.I / 25) * starRingEnd ℂ Y'
       Y' + 2 * (Y'.im : ℂ) * Complex.I * (-3 / 5 : ℂ) + 8 * Complex.I * R') 0 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let γ : ℝ → Fin (2 * m) → ℝ := fun t ↦ mergeCLM m (baseTail m, (2 + c₀ * t, -2 + c₁ * t))
  have hγ0 : γ 0 = baseTuple m := by
    simpa [γ] using mergeCLM_base hm
  have hmean_eq : ∀ t : ℝ, sampleGenMean stdCayleyGen (γ t) =
      ((2 * m : ℕ) : ℂ)⁻¹ *
        ((stdCayleyGen ((2 + c₀ * t : ℝ) : ℂ) + stdCayleyGen ((-2 + c₁ * t : ℝ) : ℂ)) +
          ((m - 1 : ℕ) : ℂ) * (stdCayleyGen (2 : ℂ) + stdCayleyGen (-2 : ℂ))) := by
    intro t
    rw [sampleGenMean_apply]
    congr 1
    have hsum := sum_fin_two_mul m (fun k ↦
      stdCayleyGen (γ t ⟨k % (2 * m), Nat.mod_lt _ (by omega)⟩ : ℂ))
    have hlhs : ∑ j : Fin (2 * m), stdCayleyGen (γ t j : ℂ) =
        ∑ j : Fin (2 * m), stdCayleyGen (γ t ⟨j.1 % (2 * m), Nat.mod_lt _ (by omega)⟩ : ℂ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Nat.mod_eq_of_lt j.2]
    rw [hlhs, hsum]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1)]
    have h0_even : γ t ⟨0 % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩ = 2 + c₀ * t := by
      simp [γ, mergeCLM_apply]
    have h0_odd : γ t ⟨1 % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩ = -2 + c₁ * t := by
      have h1lt : 1 < 2 * (k + 1) := by omega
      simp [γ, mergeCLM_apply, Nat.mod_eq_of_lt h1lt]
    have htail : ∑ r ∈ Finset.Ico 1 (k + 1),
        (stdCayleyGen (γ t ⟨(2 * r) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩ : ℂ) +
          stdCayleyGen (γ t ⟨(2 * r + 1) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩ : ℂ)) =
        ((k : ℕ) : ℂ) * (stdCayleyGen (2 : ℂ) + stdCayleyGen (-2 : ℂ)) := by
      have hcongr : ∀ r ∈ Finset.Ico 1 (k + 1),
          stdCayleyGen (γ t ⟨(2 * r) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩ : ℂ) +
            stdCayleyGen (γ t ⟨(2 * r + 1) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩ : ℂ) =
          stdCayleyGen (2 : ℂ) + stdCayleyGen (-2 : ℂ) := by
        intro r hr
        rw [Finset.mem_Ico] at hr
        have hlt1 : 2 * r < 2 * (k + 1) := by omega
        have hlt2 : 2 * r + 1 < 2 * (k + 1) := by omega
        have hge1 : 2 ≤ 2 * r := by omega
        have hge2 : 2 ≤ 2 * r + 1 := by omega
        have hev : Even (2 * r) := ⟨r, by ring⟩
        have hod : ¬ Even (2 * r + 1) := by intro ⟨q, hq⟩; omega
        simp [γ, mergeCLM_apply, baseTail, baseTuple, Nat.mod_eq_of_lt hlt1,
          Nat.mod_eq_of_lt hlt2, hge1, hge2, hev, hod]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico,
        Nat.add_sub_cancel, nsmul_eq_mul]
    rw [h0_even, h0_odd, htail, Nat.succ_sub_one]
  let w' : ℂ := ((2 * m : ℕ) : ℂ)⁻¹ *
    ((2 * Complex.I * (c₀ : ℂ)) / ((2 : ℂ) + Complex.I) ^ 2 +
      (2 * Complex.I * (c₁ : ℂ)) / ((-2 : ℂ) + Complex.I) ^ 2)
  have hw_deriv : HasDerivAt (fun t : ℝ ↦ sampleGenMean stdCayleyGen (γ t)) w' 0 := by
    have hfun := funext hmean_eq
    rw [hfun]
    have hd0 := hasDerivAt_stdCayleyGen_line 2 c₀
    have hd1 := hasDerivAt_stdCayleyGen_line (-2) c₁
    simpa [w'] using ((hd0.add hd1).add_const _).const_mul (((2 * m : ℕ) : ℂ)⁻¹)
  have hw0 : sampleGenMean stdCayleyGen (γ 0) = (3 / 5 : ℂ) := by
    rw [hγ0, sampleGenMean_baseTuple hm]
  let Y' : ℂ := (25 / 2 : ℂ) * Complex.I * w'
  have hY_deriv : HasDerivAt (fun t : ℝ ↦ smoothY (γ t)) Y' 0 := by
    have hI : ((UpperHalfPlane.I : ℍ) : ℂ) = Complex.I := rfl
    have hfun : (fun t : ℝ ↦ smoothY (γ t)) = fun t ↦
        (Complex.I + Complex.I * sampleGenMean stdCayleyGen (γ t)) /
          (1 - sampleGenMean stdCayleyGen (γ t)) := by
      ext t
      dsimp [smoothY]
      rw [mobiusFromDisc_apply, hI, Complex.conj_I, neg_mul, sub_neg_eq_add]
    rw [hfun]
    have hden0 : 1 - sampleGenMean stdCayleyGen (γ 0) ≠ 0 := by
      rw [hw0]; norm_num
    have hq := hasDerivAt_complex_div_real
      ((hw_deriv.const_mul Complex.I).const_add Complex.I)
      ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).sub hw_deriv) hden0
    refine hq.congr_deriv ?_
    dsimp only [Pi.sub_apply]
    rw [hw0]
    dsimp [Y']
    have hinv_den : (((1 : ℂ) - 3 / 5) ^ 2)⁻¹ = (25 / 4 : ℂ) := by norm_num
    rw [div_eq_mul_inv, hinv_den]
    ring
  have hY0 : smoothY (γ 0) = 4 * Complex.I := by
    rw [hγ0, smoothY_baseTuple hm]
  have hconjY_deriv : HasDerivAt (fun t : ℝ ↦ starRingEnd ℂ (smoothY (γ t)))
      (starRingEnd ℂ Y') 0 := by
    simpa [Function.comp_def] using
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hY_deriv)
  have himY_deriv : HasDerivAt (fun t : ℝ ↦ ((smoothY (γ t)).im : ℂ)) (Y'.im : ℂ) 0 := by
    simpa [Function.comp_def] using
      ((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt.comp_hasDerivAt 0 hY_deriv)
  have hraw_line : ∀ a c : ℝ, a = 2 ∨ a = -2 →
      HasDerivAt (fun t : ℝ ↦ rawCayley (a + c * t) (smoothY (γ t)))
        ((((c : ℂ) - Y') * ((a : ℂ) + 4 * Complex.I) -
          ((a : ℂ) - 4 * Complex.I) * ((c : ℂ) - starRingEnd ℂ Y')) /
          ((a : ℂ) + 4 * Complex.I) ^ 2) 0 := by
    intro a c _
    have hraw_eq : (fun t : ℝ ↦ rawCayley (a + c * t) (smoothY (γ t))) =
        fun t : ℝ ↦
          (((a + c * t : ℝ) : ℂ) - smoothY (γ t)) /
            (((a + c * t : ℝ) : ℂ) - starRingEnd ℂ (smoothY (γ t))) := by
      ext t
      exact rawCayley_apply _ _
    rw [hraw_eq]
    have hlin : HasDerivAt (fun t : ℝ ↦ ((a + c * t : ℝ) : ℂ)) (c : ℂ) 0 := by
      have h1 : (fun t : ℝ ↦ ((a + c * t : ℝ) : ℂ)) =
          fun t : ℝ ↦ (a : ℂ) + (c : ℂ) * (t : ℂ) := by ext t; push_cast; rfl
      rw [h1]
      simpa using ((hasDerivAt_ofReal_complex 0).const_mul (c : ℂ)).const_add (a : ℂ)
    have hden0 : (((a + c * 0 : ℝ) : ℂ) - starRingEnd ℂ (smoothY (γ 0))) ≠ 0 := by
      rw [hY0]; intro h0; have him0 := congrArg Complex.im h0; simp at him0
    have hq := hasDerivAt_complex_div_real (hlin.sub hY_deriv) (hlin.sub hconjY_deriv) hden0
    refine hq.congr_deriv ?_
    dsimp only [Pi.sub_apply]; rw [hY0]
    simp only [mul_zero, add_zero, map_mul, Complex.conj_ofNat, Complex.conj_I, mul_neg,
      sub_neg_eq_add]
  have hR_eq : ∀ t : ℝ,
      ((2 * m : ℕ) : ℂ)⁻¹ * ∑ j : Fin (2 * m), rawCayley (γ t j) (smoothY (γ t)) =
      ((2 * m : ℕ) : ℂ)⁻¹ *
        ((rawCayley (2 + c₀ * t) (smoothY (γ t)) + rawCayley (-2 + c₁ * t) (smoothY (γ t))) +
          ((m - 1 : ℕ) : ℂ) *
            (rawCayley 2 (smoothY (γ t)) + rawCayley (-2) (smoothY (γ t)))) := by
    intro t; congr 1
    have hsum := sum_fin_two_mul m
      (fun k ↦ rawCayley (γ t ⟨k % (2 * m), Nat.mod_lt _ (by omega)⟩) (smoothY (γ t)))
    have hlhs : ∑ j : Fin (2 * m), rawCayley (γ t j) (smoothY (γ t)) =
        ∑ j : Fin (2 * m), rawCayley (γ t ⟨j.1 % (2 * m), Nat.mod_lt _ (by omega)⟩)
          (smoothY (γ t)) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [Nat.mod_eq_of_lt j.2]
    rw [hlhs, hsum]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < k + 1)]
    have h0_even : γ t ⟨0 % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩ = 2 + c₀ * t := by
      simp [γ, mergeCLM_apply]
    have h0_odd : γ t ⟨1 % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩ = -2 + c₁ * t := by
      simp [γ, mergeCLM_apply, Nat.mod_eq_of_lt (by omega : 1 < 2 * (k + 1))]
    have htail : ∑ r ∈ Finset.Ico 1 (k + 1),
        (rawCayley (γ t ⟨(2 * r) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩) (smoothY (γ t)) +
          rawCayley (γ t ⟨(2 * r + 1) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩)
            (smoothY (γ t))) =
        ((k : ℕ) : ℂ) * (rawCayley 2 (smoothY (γ t)) + rawCayley (-2) (smoothY (γ t))) := by
      have hcongr : ∀ r ∈ Finset.Ico 1 (k + 1),
          rawCayley (γ t ⟨(2 * r) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩) (smoothY (γ t)) +
            rawCayley (γ t ⟨(2 * r + 1) % (2 * (k + 1)), Nat.mod_lt _ (by omega)⟩)
              (smoothY (γ t)) =
          rawCayley 2 (smoothY (γ t)) + rawCayley (-2) (smoothY (γ t)) := by
        intro r hr; rw [Finset.mem_Ico] at hr
        have hlt1 : 2 * r < 2 * (k + 1) := by omega
        have hlt2 : 2 * r + 1 < 2 * (k + 1) := by omega
        have hge1 : 2 ≤ 2 * r := by omega
        have hge2 : 2 ≤ 2 * r + 1 := by omega
        have hev : Even (2 * r) := ⟨r, by ring⟩
        have hod : ¬ Even (2 * r + 1) := by intro ⟨q, hq⟩; omega
        simp [γ, mergeCLM_apply, baseTail, baseTuple, Nat.mod_eq_of_lt hlt1,
          Nat.mod_eq_of_lt hlt2, hge1, hge2, hev, hod]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico,
        Nat.add_sub_cancel, nsmul_eq_mul]
    rw [h0_even, h0_odd, htail, Nat.succ_sub_one]
  let R' : ℂ := ((2 * m : ℕ) : ℂ)⁻¹ *
      ((c₀ : ℂ) * (8 - 6 * Complex.I) / 25 + (c₁ : ℂ) * (-8 - 6 * Complex.I) / 25) +
      (Complex.I / 5) * Y' + (Complex.I / 25) * starRingEnd ℂ Y'
  have hR_deriv : HasDerivAt
      (fun t : ℝ ↦ ((2 * m : ℕ) : ℂ)⁻¹ * ∑ j : Fin (2 * m), rawCayley (γ t j) (smoothY (γ t)))
      R' 0 := by
    rw [funext hR_eq]
    have hd_c0 := hraw_line 2 c₀ (Or.inl rfl)
    have hd_c1 := hraw_line (-2) c₁ (Or.inr rfl)
    have hd_00 : HasDerivAt (fun t : ℝ ↦ rawCayley 2 (smoothY (γ t)))
        (((((0 : ℝ) : ℂ) - Y') * (((2 : ℝ) : ℂ) + 4 * Complex.I) -
          (((2 : ℝ) : ℂ) - 4 * Complex.I) * (((0 : ℝ) : ℂ) - starRingEnd ℂ Y')) /
          (((2 : ℝ) : ℂ) + 4 * Complex.I) ^ 2) 0 :=
      (hraw_line 2 0 (Or.inl rfl)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp)
    have hd_01 : HasDerivAt (fun t : ℝ ↦ rawCayley (-2) (smoothY (γ t)))
        (((((0 : ℝ) : ℂ) - Y') * (((-2 : ℝ) : ℂ) + 4 * Complex.I) -
          (((-2 : ℝ) : ℂ) - 4 * Complex.I) * (((0 : ℝ) : ℂ) - starRingEnd ℂ Y')) /
          (((-2 : ℝ) : ℂ) + 4 * Complex.I) ^ 2) 0 :=
      (hraw_line (-2) 0 (Or.inr rfl)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp)
    have hcomb :=
      (((hd_c0.add hd_c1).add ((hd_00.add hd_01).const_mul ((m - 1 : ℕ) : ℂ)))).const_mul
        (((2 * m : ℕ) : ℂ)⁻¹)
    refine hcomb.congr_deriv ?_
    dsimp [R']
    have hcast_m : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    rw [hcast_m, Nat.cast_mul, Nat.cast_ofNat]
    have hinv_p : (((2 : ℂ) + 4 * Complex.I) ^ 2)⁻¹ = (-3 - 4 * Complex.I) / 100 :=
      inv_eq_of_mul_eq_one_right (by apply Complex.ext <;> simp [sq] <;> norm_num)
    have hinv_m : (((-2 : ℂ) + 4 * Complex.I) ^ 2)⁻¹ = (-3 + 4 * Complex.I) / 100 :=
      inv_eq_of_mul_eq_one_right (by apply Complex.ext <;> simp [sq] <;> norm_num)
    simp only [Complex.ofReal_ofNat, Complex.ofReal_neg, div_eq_mul_inv (a := _ - _),
      hinv_p, hinv_m]
    field_simp [hm_ne]
    apply Complex.ext <;> simp <;> ring
  have hR0 : ((2 * m : ℕ) : ℂ)⁻¹ * ∑ j : Fin (2 * m), rawCayley (γ 0 j) (smoothY (γ 0)) =
      (-3 / 5 : ℂ) := by
    rw [hγ0, smoothY_baseTuple hm]
    let g : ℕ → ℝ := fun k ↦ if Even k then 2 else -2
    have hsum := sum_fin_two_mul m (fun k ↦ rawCayley (g k) (4 * Complex.I))
    have heven : ∀ r : ℕ, Even (2 * r) := fun r ↦ ⟨r, by ring⟩
    have hodd : ∀ r : ℕ, ¬ Even (2 * r + 1) := by intro r ⟨q, hq⟩; omega
    change ((2 * m : ℕ) : ℂ)⁻¹ * ∑ j : Fin (2 * m), rawCayley (g j.1) (4 * Complex.I) = _
    rw [hsum]; dsimp only [g]
    simp only [heven, ↓reduceIte, hodd, rawCayley_two_fourI, rawCayley_neg_two_fourI]
    have hpair : (-3 - 4 * Complex.I) / 5 + (-3 + 4 * Complex.I) / 5 = (-6 / 5 : ℂ) := by ring
    rw [hpair, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; field_simp [hm_ne]; ring
  have hres_eq : (fun t : ℝ ↦ poleResidual m (baseTail m, (2 + c₀ * t, -2 + c₁ * t))) =
      fun t : ℝ ↦ smoothY (γ t) +
        (2 * ((smoothY (γ t)).im : ℂ) * Complex.I) *
          (((2 * m : ℕ) : ℂ)⁻¹ * ∑ j : Fin (2 * m), rawCayley (γ t j) (smoothY (γ t))) -
        starRingEnd ℂ (poleChartParam : ℂ) := by
    ext t; dsimp [poleResidual, smoothZ, γ]; rw [oneStepFrom_apply]; ring
  rw [hres_eq]
  have hcoef_deriv : HasDerivAt (fun t : ℝ ↦ 2 * ((smoothY (γ t)).im : ℂ) * Complex.I)
      (2 * (Y'.im : ℂ) * Complex.I) 0 := (himY_deriv.const_mul 2).mul_const Complex.I
  refine ((hY_deriv.add (hcoef_deriv.mul hR_deriv)).sub_const
    (starRingEnd ℂ (poleChartParam : ℂ))).congr_deriv ?_
  rw [hR0, hY0]
  have him4 : (4 * Complex.I).im = 4 := by simp
  rw [him4]; dsimp [Y', w', R']; ring

private theorem isInvertible_of_diag_basis (L : (ℝ × ℝ) →L[ℝ] ℂ) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h11 : L (1, 1) = (a : ℂ)) (h1m : L (1, -1) = (b : ℂ) * Complex.I) :
    L.IsInvertible := by
  have hL_apply : ∀ u : ℝ × ℝ,
      L u = (((u.1 + u.2) / 2 * a : ℝ) : ℂ) + (((u.1 - u.2) / 2 * b : ℝ) : ℂ) * Complex.I := by
    intro ⟨u₀, u₁⟩
    have hdecomp : ((u₀, u₁) : ℝ × ℝ) =
        ((u₀ + u₁) / 2) • ((1, 1) : ℝ × ℝ) + ((u₀ - u₁) / 2) • ((1, -1) : ℝ × ℝ) := by
      ext <;> simp <;> ring
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, h11, h1m]; simp [Complex.real_smul]; ring
  let M : ℂ →L[ℝ] (ℝ × ℝ) :=
    (a⁻¹ • Complex.reCLM + b⁻¹ • Complex.imCLM).prod
      (a⁻¹ • Complex.reCLM - b⁻¹ • Complex.imCLM)
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := M) ?_ ?_
  · ext z : 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [hL_apply (M z)]; dsimp [M]
    apply Complex.ext <;> simp <;> field_simp [ha, hb]
  · refine ContinuousLinearMap.ext fun ⟨u₀, u₁⟩ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    dsimp [M]; rw [hL_apply (u₀, u₁)]
    ext <;> simp <;> field_simp [ha, hb] <;> ring

private theorem isInvertible_fderiv_poleResidual_inr {m : ℕ} (hm : 1 ≤ m) :
    ((fderiv ℝ (poleResidual m) (baseTail m, (2, -2))) ∘L
      ContinuousLinearMap.inr ℝ (TailSpace m) (ℝ × ℝ)).IsInvertible := by
  have hm_ne_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let p₀ : TailSpace m × (ℝ × ℝ) := (baseTail m, (2, -2))
  have hstrict : HasStrictFDerivAt (poleResidual m) (fderiv ℝ (poleResidual m) p₀) p₀ :=
    ((contDiffAt_poleResidual_base hm).of_le (by simp)).hasStrictFDerivAt_fderiv one_ne_zero
  let L : (ℝ × ℝ) →L[ℝ] ℂ :=
    (fderiv ℝ (poleResidual m) p₀) ∘L ContinuousLinearMap.inr ℝ (TailSpace m) (ℝ × ℝ)
  have hdir : ∀ c₀ c₁ : ℝ,
      HasDerivAt (fun t : ℝ ↦ poleResidual m (baseTail m, (2 + c₀ * t, -2 + c₁ * t)))
        (L (c₀, c₁)) 0 := by
    intro c₀ c₁
    have h0 : HasDerivAt (fun t : ℝ ↦ 2 + c₀ * t) c₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c₀).const_add 2
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 + c₁ * t) c₁ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c₁).const_add (-2)
    have hcurve := (hasDerivAt_const (0 : ℝ) (baseTail m)).prodMk (h0.prodMk h1)
    have hfderiv0 : HasFDerivAt (poleResidual m) (fderiv ℝ (poleResidual m) p₀)
        (baseTail m, (2 + c₀ * 0, -2 + c₁ * 0)) := by
      simpa [p₀] using hstrict.hasFDerivAt
    have hcomp := hfderiv0.comp_hasDerivAt 0 hcurve
    simpa [Function.comp_def, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      using hcomp
  have h2I : ((2 : ℂ) + Complex.I) ^ 2 = 3 + 4 * Complex.I := by
    apply Complex.ext <;> simp [sq] <;> norm_num
  have hm2I : ((-2 : ℂ) + Complex.I) ^ 2 = 3 - 4 * Complex.I := by
    apply Complex.ext <;> simp [sq] <;> norm_num
  have hm_c : ((2 * m : ℕ) : ℂ) = 2 * (m : ℂ) := by push_cast; rfl
  have h11 : L (1, 1) = ((117 / (25 * (m : ℝ)) : ℝ) : ℂ) := by
    rw [(hdir 1 1).unique (directional_deriv_poleResidual hm 1 1)]
    have hsum_w : (2 * Complex.I * (1 : ℂ)) / (3 + 4 * Complex.I) +
        (2 * Complex.I * (1 : ℂ)) / (3 - 4 * Complex.I) = (12 / 25 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
        norm_num
    dsimp only
    rw [Complex.ofReal_one, h2I, hm2I, hsum_w, hm_c]
    have hw_val : (2 * (m : ℂ))⁻¹ * ((12 / 25 : ℂ) * Complex.I) =
        ((6 / (25 * (m : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; field_simp [hm_ne_c]; ring
    rw [hw_val]
    have hY_val : (25 / 2 : ℂ) * Complex.I * (((6 / (25 * (m : ℝ)) : ℝ) : ℂ) * Complex.I) =
        ((-3 / (m : ℝ) : ℝ) : ℂ) := by
      push_cast; field_simp [hm_ne_c]; ring_nf; rw [Complex.I_sq]; norm_num
    rw [hY_val]
    simp only [Complex.ofReal_im, Complex.ofReal_zero, Complex.conj_ofReal]
    push_cast; field_simp [hm_ne_c]; ring_nf; rw [Complex.I_sq]; norm_num
  have h1m : L (1, -1) = ((-(84 / (25 * (m : ℝ))) : ℝ) : ℂ) * Complex.I := by
    rw [(hdir 1 (-1)).unique (directional_deriv_poleResidual hm 1 (-1))]
    have hdiff_w : (2 * Complex.I * (1 : ℂ)) / (3 + 4 * Complex.I) +
        (2 * Complex.I * ((-1 : ℝ) : ℂ)) / (3 - 4 * Complex.I) = (16 / 25 : ℂ) := by
      apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
        norm_num
    dsimp only
    rw [Complex.ofReal_one, h2I, hm2I, hdiff_w, hm_c]
    have hw_val : (2 * (m : ℂ))⁻¹ * (16 / 25 : ℂ) = ((8 / (25 * (m : ℝ)) : ℝ) : ℂ) := by
      push_cast; field_simp [hm_ne_c]; ring
    rw [hw_val]
    have hY_val : (25 / 2 : ℂ) * Complex.I * ((8 / (25 * (m : ℝ)) : ℝ) : ℂ) =
        ((4 / (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; field_simp [hm_ne_c]; ring
    rw [hY_val]
    have him_val : (((4 / (m : ℝ) : ℝ) : ℂ) * Complex.I).im = 4 / (m : ℝ) := by simp
    have hconj_val : starRingEnd ℂ (((4 / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        -((4 / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
    rw [him_val, hconj_val]
    push_cast; field_simp [hm_ne_c]; ring_nf; rw [Complex.I_sq]; norm_num
  exact isInvertible_of_diag_basis L (by positivity) (neg_ne_zero.mpr (by positivity)) h11 h1m

/-! ### Section 3: 2D `lintegral = ⊤` via dyadic square annuli -/

private theorem volume_closedBall_prod_real (c : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (4 * r ^ 2) := by
  rw [← closedBall_prod_same c.1 c.2 r, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_closedBall, Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private theorem lintegral_inv_sq_ball_eq_top (c : ℝ × ℝ) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    {g : ℝ × ℝ → ℝ≥0∞}
    (hg : ∀ u ∈ Metric.ball c δ, u ≠ c → ENNReal.ofReal (C / ‖u - c‖ ^ 2) ≤ g u) :
    ∫⁻ u in Metric.ball c δ, g u ∂volume = ⊤ := by
  let R : ℝ := δ / 2
  have hR : 0 < R := half_pos hδ
  let A : ℕ → Set (ℝ × ℝ) := fun k ↦
    Metric.closedBall c (R / 2 ^ k) \ Metric.closedBall c (R / 2 ^ (k + 1))
  have hA_meas : ∀ k : ℕ, MeasurableSet (A k) := fun k ↦
    measurableSet_closedBall.diff measurableSet_closedBall
  have hA_sub : ∀ k : ℕ, A k ⊆ Metric.ball c δ := fun k u hu ↦ by
    have hle : R / 2 ^ k ≤ R := div_le_self hR.le (one_le_pow₀ (by norm_num))
    exact Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hu.1).trans_lt (hle.trans_lt (half_lt_self hδ)))
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
    have hlt_disj : ∀ {i j : ℕ}, i < j → Disjoint (A i) (A j) := fun hij ↦
      Set.disjoint_left.mpr fun u hui huj ↦ hui.2
        (Metric.closedBall_subset_closedBall
          (div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ (by norm_num) hij))
          huj.1)
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt_disj h
    · exact (hlt_disj h).symm
  have hA_vol : ∀ k : ℕ, volume (A k) = ENNReal.ofReal (3 * R ^ 2 / 4 ^ k) := by
    intro k
    have hr1 : 0 ≤ R / 2 ^ k := by positivity
    have hr2 : 0 ≤ R / 2 ^ (k + 1) := by positivity
    have hsub : Metric.closedBall c (R / 2 ^ (k + 1)) ⊆ Metric.closedBall c (R / 2 ^ k) :=
      Metric.closedBall_subset_closedBall (div_le_div_of_nonneg_left hR.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)))
    have hfin : volume (Metric.closedBall c (R / 2 ^ (k + 1))) ≠ ⊤ := by
      rw [volume_closedBall_prod_real c hr2]; exact ENNReal.ofReal_ne_top
    rw [measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet hfin,
      volume_closedBall_prod_real c hr1, volume_closedBall_prod_real c hr2,
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4, pow_succ]; field_simp; ring
  have hA_lbd : ∀ k : ℕ, ENNReal.ofReal (3 * C) ≤ ∫⁻ u in A k, g u ∂volume := by
    intro k
    have hk_pt : ∀ u ∈ A k, ENNReal.ofReal (C * 4 ^ k / R ^ 2) ≤ g u := by
      intro u hu
      have hdist_le : ‖u - c‖ ≤ R / 2 ^ k := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hu.1
      have hdist_gt : R / 2 ^ (k + 1) < ‖u - c‖ := by simpa [dist_eq_norm, not_le] using hu.2
      have hne : u ≠ c := fun h0 ↦ by
        subst h0; simp only [sub_self, norm_zero] at hdist_gt
        linarith [show (0 : ℝ) < R / 2 ^ (k + 1) by positivity]
      have hnorm_pos : 0 < ‖u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hsq_le : ‖u - c‖ ^ 2 ≤ R ^ 2 / 4 ^ k := by
        have h1 : ‖u - c‖ ^ 2 ≤ (R / 2 ^ k) ^ 2 := pow_le_pow_left₀ hnorm_pos.le hdist_le 2
        have hpow4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rwa [div_pow, hpow4] at h1
      have hdiv : C * 4 ^ k / R ^ 2 ≤ C / ‖u - c‖ ^ 2 := by
        have h1 := div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hnorm_pos) hsq_le
        rwa [show C / (R ^ 2 / 4 ^ k) = C * 4 ^ k / R ^ 2 by field_simp [hR.ne']] at h1
      exact (ENNReal.ofReal_le_ofReal hdiv).trans (hg u (hA_sub k hu) hne)
    calc
      ENNReal.ofReal (3 * C)
        = ENNReal.ofReal (C * 4 ^ k / R ^ 2) * ENNReal.ofReal (3 * R ^ 2 / 4 ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hR.ne']
      _ = ENNReal.ofReal (C * 4 ^ k / R ^ 2) * volume (A k) := by rw [hA_vol k]
      _ = ∫⁻ _u in A k, ENNReal.ofReal (C * 4 ^ k / R ^ 2) ∂volume := by simp
      _ ≤ ∫⁻ u in A k, g u ∂volume :=
          lintegral_mono_ae ((ae_restrict_mem (hA_meas k)).mono hk_pt)
  by_contra hne_top
  have hlt_top : ∫⁻ u in Metric.ball c δ, g u ∂volume < ⊤ := lt_top_iff_ne_top.mpr hne_top
  have hc_ne0 : ENNReal.ofReal (3 * C) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hbound : ∀ K : ℕ, (K : ℝ≥0∞) * ENNReal.ofReal (3 * C) ≤
      ∫⁻ u in Metric.ball c δ, g u ∂volume := fun K ↦ by
    have hpdisj : (↑(Finset.range K) : Set ℕ).PairwiseDisjoint A :=
      fun i _ j _ hij ↦ hA_disj hij
    calc
      (K : ℝ≥0∞) * ENNReal.ofReal (3 * C)
        = ∑ _k ∈ Finset.range K, ENNReal.ofReal (3 * C) := by simp
      _ ≤ ∑ k ∈ Finset.range K, ∫⁻ u in A k, g u ∂volume := Finset.sum_le_sum fun k _ ↦ hA_lbd k
      _ = ∫⁻ u in ⋃ k ∈ Finset.range K, A k, g u ∂volume :=
          (lintegral_biUnion_finset hpdisj (fun k _ ↦ hA_meas k) g).symm
      _ ≤ ∫⁻ u in Metric.ball c δ, g u ∂volume :=
          lintegral_mono_set (iUnion₂_subset fun k _ ↦ hA_sub k)
  have hdiv_top : Tendsto (fun K : ℕ ↦ (K : ℝ≥0∞) * ENNReal.ofReal (3 * C)) atTop (𝓝 ⊤) := by
    rw [← ENNReal.top_mul hc_ne0]
    exact ENNReal.Tendsto.mul_const ENNReal.tendsto_nat_nhds_top (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨K, hK⟩ := (hdiv_top.eventually (Ioi_mem_nhds hlt_top)).exists
  exact not_lt_of_ge (hbound K) hK

/-! ### Section 4: Unconditional finite-sample pole theorem for `circularOneStepEstimator` -/

private def headTwoEquiv {m : ℕ} (hm : 1 ≤ m) : Fin 2 ≃ {j : Fin (2 * m) // ¬ 2 ≤ j.1} where
  toFun k := ⟨⟨k.1, by omega⟩, by dsimp; omega⟩
  invFun j := ⟨j.1.1, by have := j.2; omega⟩
  left_inv k := by ext; rfl
  right_inv j := by ext; rfl

private noncomputable def splitMeasurableEquiv {m : ℕ} (hm : 1 ≤ m) :
    (TailSpace m × (ℝ × ℝ)) ≃ᵐ (Fin (2 * m) → ℝ) :=
  (MeasurableEquiv.refl (TailSpace m)).prodCongr
    (MeasurableEquiv.finTwoArrow.symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (headTwoEquiv hm)))
    |>.trans (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * m) ↦ ℝ)
      (fun j : Fin (2 * m) ↦ 2 ≤ j.1)).symm

private theorem splitMeasurableEquiv_apply {m : ℕ} (hm : 1 ≤ m)
    (p : TailSpace m × (ℝ × ℝ)) :
    splitMeasurableEquiv hm p = mergeCLM m p := by
  let v : Fin 2 → ℝ := MeasurableEquiv.finTwoArrow.symm p.2
  have hv : MeasurableEquiv.finTwoArrow v = p.2 := MeasurableEquiv.apply_symm_apply _ _
  have hv0 : v 0 = p.2.1 := (Prod.ext_iff.mp hv).1
  have hv1 : v 1 = p.2.2 := (Prod.ext_iff.mp hv).2
  let eHead := MeasurableEquiv.finTwoArrow.symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (headTwoEquiv hm))
  let e₁ := (MeasurableEquiv.refl (TailSpace m)).prodCongr eHead
  let ePi := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (2 * m) ↦ ℝ)
    (fun j : Fin (2 * m) ↦ 2 ≤ j.1)
  change (e₁.trans ePi.symm) p = mergeCLM m p
  rw [MeasurableEquiv.trans_apply, ePi.symm_apply_eq]
  have he1_fst : (e₁ p).1 = p.1 := rfl
  have he1_snd : (e₁ p).2 =
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (headTwoEquiv hm) v := by
    change eHead p.2 = _; rw [MeasurableEquiv.trans_apply]
  refine Prod.ext ?_ ?_
  · rw [he1_fst]; ext ⟨j, hj⟩
    change p.1 ⟨j, hj⟩ = mergeCLM m p j
    rw [mergeCLM_apply]; simp [hj]
  · rw [he1_snd]; ext ⟨⟨_ | _ | j, hj_lt⟩, hj⟩
    · change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (headTwoEquiv hm) v (headTwoEquiv hm 0) =
        mergeCLM m p ⟨0, hj_lt⟩
      rw [MeasurableEquiv.piCongrLeft_apply_apply, hv0, mergeCLM_apply]; simp
    · change MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (headTwoEquiv hm) v (headTwoEquiv hm 1) =
        mergeCLM m p ⟨1, hj_lt⟩
      rw [MeasurableEquiv.piCongrLeft_apply_apply, hv1, mergeCLM_apply]; simp
    · exfalso; dsimp at hj; omega

private theorem measurePreserving_splitMeasurableEquiv {m : ℕ} (hm : 1 ≤ m) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    MeasurePreserving (splitMeasurableEquiv hm)
      ((Measure.pi fun _ : {j : Fin (2 * m) // 2 ≤ j.1} ↦ μ).prod (μ.prod μ))
      (Measure.pi fun _ : Fin (2 * m) ↦ μ) := by
  have hp1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
      (μ.prod μ) (Measure.pi fun _ : Fin 2 ↦ μ) :=
    (MeasureTheory.measurePreserving_finTwoArrow μ).symm
  have hp2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : {j : Fin (2 * m) // ¬ 2 ≤ j.1} ↦ ℝ) (headTwoEquiv hm))
      (Measure.pi fun _ : Fin 2 ↦ μ)
      (Measure.pi fun _ : {j : Fin (2 * m) // ¬ 2 ≤ j.1} ↦ μ) :=
    MeasureTheory.measurePreserving_piCongrLeft
      (μ := fun _ : {j : Fin (2 * m) // ¬ 2 ≤ j.1} ↦ μ) (headTwoEquiv hm)
  have hprod := (MeasurePreserving.id
    (Measure.pi fun _ : {j : Fin (2 * m) // 2 ≤ j.1} ↦ μ)).prod (hp2.comp hp1)
  have hpi := (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin (2 * m) ↦ μ) (fun j : Fin (2 * m) ↦ 2 ≤ j.1)).symm
  exact hpi.comp hprod

private theorem cauchyUHP_measure_Ioo_pos (θ : ℍ) {a b : ℝ} (hab : a < b) :
    0 < cauchyUHP θ (Set.Ioo a b) := by
  rw [cauchyUHP_eq_withDensity θ, withDensity_apply _ measurableSet_Ioo]
  let M : ℝ := max (|a - θ.re|) (|b - θ.re|)
  let c₀ : ℝ := Real.pi⁻¹ * θ.im * (M ^ 2 + θ.im ^ 2)⁻¹
  have : 0 < θ.im := θ.im_pos
  have hc0_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hlbd : ∀ x ∈ Set.Ioo a b, ENNReal.ofReal c₀ ≤ cauchyUHPPDF θ x := by
    intro x hx
    rw [cauchyUHPPDF_apply]; refine ENNReal.ofReal_le_ofReal ?_
    rw [cauchyUHPPDFReal_apply]; dsimp [c₀]
    have habs : |x - θ.re| ≤ M := by
      rw [abs_le]
      have h1 : |a - θ.re| ≤ M := le_max_left _ _
      have h2 : |b - θ.re| ≤ M := le_max_right _ _
      rw [abs_le] at h1 h2
      constructor <;> linarith [hx.1, hx.2, h1.1, h2.2]
    have hsq : (x - θ.re) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (by linarith [hsq])) (by positivity)
  have hvol_pos : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  calc
    0 < ENNReal.ofReal c₀ * volume (Set.Ioo a b) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc0_pos).ne' hvol_pos.ne'
    _ = ∫⁻ _x in Set.Ioo a b, ENNReal.ofReal c₀ ∂volume := by simp
    _ ≤ ∫⁻ x in Set.Ioo a b, cauchyUHPPDF θ x ∂volume :=
      lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono hlbd)

/-- Unconditional finite-sample pole theorem: for every probability space `(Ω, P)`,
independent sequence `Xtilde : ℕ → Ω → ℝ` with `HasLaw (Xtilde k) (circularCauchyMeasure 0) P`,
and every `m ≥ 1`, the unclamped circular one-step estimator `W_{2m}` has infinite second
moment (`∫⁻ ω, ‖W_{2m}(ω) - 0‖ₑ ^ 2 ∂P = ⊤`). -/
theorem lintegral_norm_sq_circularOneStepEstimator_eq_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Xtilde : ℕ → Ω → ℝ} (hIndep : iIndepFun Xtilde P)
    (hLaw : ∀ k : ℕ, HasLaw (Xtilde k) (circularCauchyMeasure 0) P)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ ω, ‖circularOneStepEstimator poleChartParam stdCayleyDomain stdCayleyGen Xtilde
        (2 * m) ω - 0‖ₑ ^ 2 ∂P = ⊤ := by
  have : IsProbabilityMeasure (circularCauchyMeasure 0) :=
    isProbabilityMeasure_circularCauchyMeasure (by simp)
  have : IsProbabilityMeasure P := (hLaw 0).isProbabilityMeasure
  let X : ℕ → Ω → ℝ := fun k ω ↦ circularToRealObs poleChartParam (Xtilde k ω)
  have hw0_mem : (0 : ℂ) ∈ openUnitDisc := by simp
  have hmob0 : mobiusFromDiscUHP poleChartParam hw0_mem = poleChartParam := by
    ext; rw [coe_mobiusFromDiscUHP, mobiusFromDisc_apply]; simp
  have hX_law : ∀ k : ℕ, HasLaw (X k) (cauchyUHP poleChartParam) P := fun k ↦ by
    have h := hasLaw_circularToRealObs poleChartParam hw0_mem (hLaw k); rwa [hmob0] at h
  have hX_fin_indep : iIndepFun (fun j : Fin (2 * m) ↦ X j.1) P :=
    ProbabilityTheory.Kernel.iIndepFun.comp (hIndep.precomp Fin.val_injective)
      (fun _ ↦ circularToRealObs poleChartParam)
      (fun _ ↦ measurable_circularToRealObs poleChartParam)
  have htuple_law : HasLaw (fun ω (j : Fin (2 * m)) ↦ X j ω)
      (Measure.pi fun _ : Fin (2 * m) ↦ cauchyUHP poleChartParam) P :=
    hX_fin_indep.hasLaw_pi (fun j ↦ hX_law j.1)
  let p₀ : TailSpace m × (ℝ × ℝ) := (baseTail m, (2, -2))
  have hstrict : HasStrictFDerivAt (poleResidual m) (fderiv ℝ (poleResidual m) p₀) p₀ :=
    ((contDiffAt_poleResidual_base hm).of_le (by simp)).hasStrictFDerivAt_fderiv one_ne_zero
  have hinv := isInvertible_fderiv_poleResidual_inr hm
  let uStar : TailSpace m → ℝ × ℝ := hstrict.implicitFunctionOfProdDomain hinv
  have huStar_tend : Tendsto uStar (𝓝 (baseTail m)) (𝓝 (2, -2)) :=
    hstrict.tendsto_implicitFunctionOfProdDomain hinv
  have hev_iff : ∀ᶠ p in 𝓝 p₀, poleResidual m p = 0 ↔ uStar p.1 = p.2 := by
    simpa [uStar, p₀, poleResidual_base hm] using
      hstrict.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  obtain ⟨K_lip, s_lip, hs_lip_nhds, hLip⟩ := hstrict.exists_lipschitzOnWith
  have hmean_nhds : {p : TailSpace m × (ℝ × ℝ) |
      sampleGenMean stdCayleyGen (mergeCLM m p) ∈ openUnitDisc} ∈ 𝓝 p₀ := by
    have hset : {p : TailSpace m × (ℝ × ℝ) |
        sampleGenMean stdCayleyGen (mergeCLM m p) ∈ openUnitDisc} =
        {p : TailSpace m × (ℝ × ℝ) | ‖sampleGenMean stdCayleyGen (mergeCLM m p)‖ < 1} := by
      ext p; simp [mem_openUnitDisc_iff]
    rw [hset]; refine IsOpen.mem_nhds ?_ ?_
    · exact isOpen_lt
        (continuous_norm.comp
          (continuous_sampleGenMean_stdCayleyGen.comp (mergeCLM m).continuous))
        continuous_const
    · change ‖sampleGenMean stdCayleyGen (mergeCLM m p₀)‖ < 1
      rw [mergeCLM_base hm, sampleGenMean_baseTuple hm]; norm_num
  have hnum_nhds : {p : TailSpace m × (ℝ × ℝ) |
      (4 / 5 : ℝ) ≤ ‖smoothZ (mergeCLM m p) - (poleChartParam : ℂ)‖} ∈ 𝓝 p₀ := by
    have hZ_eq : (fun p : TailSpace m × (ℝ × ℝ) ↦
        smoothZ (mergeCLM m p) - (poleChartParam : ℂ)) =
        fun p ↦ poleResidual m p + starRingEnd ℂ (poleChartParam : ℂ) - (poleChartParam : ℂ) := by
      ext p; dsimp [poleResidual]; ring
    have hcontZ : ContinuousAt (fun p : TailSpace m × (ℝ × ℝ) ↦
        ‖smoothZ (mergeCLM m p) - (poleChartParam : ℂ)‖) p₀ := by
      rw [show (fun p : TailSpace m × (ℝ × ℝ) ↦ ‖smoothZ (mergeCLM m p) - (poleChartParam : ℂ)‖) =
        fun p ↦ ‖(fun q ↦ smoothZ (mergeCLM m q) - (poleChartParam : ℂ)) p‖ from rfl, hZ_eq]
      exact (((contDiffAt_poleResidual_base hm).add contDiffAt_const).sub
        contDiffAt_const).continuousAt.norm
    have hval0 : ‖smoothZ (mergeCLM m p₀) - (poleChartParam : ℂ)‖ = 8 / 5 := by
      simp only [p₀, mergeCLM_base hm, smoothZ_baseTuple hm, coe_poleChartParam]
      have h : (-(4 / 5 : ℝ) : ℂ) * Complex.I - ((4 / 5 : ℝ) : ℂ) * Complex.I =
          ((-8 / 5 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; norm_num
    exact hcontZ.eventually (Ici_mem_nhds (by dsimp only; rw [hval0]; norm_num))
  have hall_nhds : (s_lip ∩ {p | poleResidual m p = 0 ↔ uStar p.1 = p.2} ∩
      {p | sampleGenMean stdCayleyGen (mergeCLM m p) ∈ openUnitDisc} ∩
      {p | (4 / 5 : ℝ) ≤ ‖smoothZ (mergeCLM m p) - (poleChartParam : ℂ)‖}) ∈ 𝓝 p₀ :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hs_lip_nhds hev_iff) hmean_nhds)
      hnum_nhds
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hall_nhds
  let δ₂ : ℝ := r₀ / 2
  have hδ₂_pos : 0 < δ₂ := half_pos hr₀_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (huStar_tend (Metric.ball_mem_nhds _ hδ₂_pos))
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  let Lpos : ℝ := (K_lip : ℝ) + 1
  have : 0 < Lpos := by dsimp [Lpos]; positivity
  let Uset : Set (TailSpace m × (ℝ × ℝ)) :=
    Metric.ball (baseTail m) δ ×ˢ Metric.ball (2, -2) r₀
  have hU_open : IsOpen Uset := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hU_sub : Uset ⊆ Metric.ball p₀ r₀ := fun ⟨x', u⟩ ⟨hx', hu⟩ ↦ by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le hx' ((min_le_right _ _).trans (half_le_self hr₀_pos.le))) hu
  let ψ : (TailSpace m × (ℝ × ℝ)) → ℝ≥0∞ :=
    Uset.indicator fun p ↦ ‖mobiusToDisc poleChartParam (smoothZ (mergeCLM m p))‖ₑ ^ 2
  have hψ_meas : Measurable ψ := by
    refine Measurable.indicator ?_ hU_open.measurableSet
    have hm_mean : Measurable (fun p : TailSpace m × (ℝ × ℝ) ↦
        sampleGenMean stdCayleyGen (mergeCLM m p)) :=
      (continuous_sampleGenMean_stdCayleyGen.comp (mergeCLM m).continuous).measurable
    have hmeas_Y : Measurable (fun p : TailSpace m × (ℝ × ℝ) ↦ smoothY (mergeCLM m p)) := by
      have h : (fun p : TailSpace m × (ℝ × ℝ) ↦ smoothY (mergeCLM m p)) = fun p ↦
          ((UpperHalfPlane.I : ℂ) -
            starRingEnd ℂ (UpperHalfPlane.I : ℂ) * sampleGenMean stdCayleyGen (mergeCLM m p)) /
            (1 - sampleGenMean stdCayleyGen (mergeCLM m p)) := by
        ext p; dsimp only [smoothY]; rw [mobiusFromDisc_apply]
      rw [h]; fun_prop
    have hmeas_Z : Measurable (fun p : TailSpace m × (ℝ × ℝ) ↦ smoothZ (mergeCLM m p)) := by
      have h : (fun p : TailSpace m × (ℝ × ℝ) ↦ smoothZ (mergeCLM m p)) = fun p ↦
          smoothY (mergeCLM m p) +
            (2 * ((smoothY (mergeCLM m p)).im : ℂ) * Complex.I / ((2 * m : ℕ) : ℂ)) *
              ∑ j : Fin (2 * m),
                (((mergeCLM m p j : ℂ) - smoothY (mergeCLM m p)) /
                  ((mergeCLM m p j : ℂ) - starRingEnd ℂ (smoothY (mergeCLM m p)))) := by
        ext p; dsimp [smoothZ]; rw [oneStepFrom_apply]; simp only [rawCayley_apply]
      rw [h]
      refine hmeas_Y.add (((((Complex.continuous_ofReal.comp
        Complex.continuous_im).measurable.comp hmeas_Y).const_mul 2).mul_const
          Complex.I).div_const _ |>.mul (Finset.measurable_sum _ fun j _ ↦ ?_))
      have hj : Measurable (fun p : TailSpace m × (ℝ × ℝ) ↦ (mergeCLM m p j : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          ((continuous_apply j).comp (mergeCLM m).continuous).measurable
      exact (hj.sub hmeas_Y).div (hj.sub (Complex.continuous_conj.measurable.comp hmeas_Y))
    have hmeas_mob : Measurable (fun p : TailSpace m × (ℝ × ℝ) ↦
        mobiusToDisc poleChartParam (smoothZ (mergeCLM m p))) := by
      have h : (fun p : TailSpace m × (ℝ × ℝ) ↦
          mobiusToDisc poleChartParam (smoothZ (mergeCLM m p))) = fun p ↦
          (smoothZ (mergeCLM m p) - (poleChartParam : ℂ)) /
            (smoothZ (mergeCLM m p) - starRingEnd ℂ (poleChartParam : ℂ)) :=
        funext fun _ ↦ mobiusToDisc_apply _ _
      rw [h]; exact (hmeas_Z.sub measurable_const).div (hmeas_Z.sub measurable_const)
    exact (hmeas_mob.eNorm).pow_const 2
  let Φ : (Fin (2 * m) → ℝ) → ℝ≥0∞ := ψ ∘ (splitMeasurableEquiv hm).symm
  have hΦ_meas : Measurable Φ := hψ_meas.comp (splitMeasurableEquiv hm).symm.measurable
  have hΦ_le : ∀ ω : Ω, Φ (fun j : Fin (2 * m) ↦ X j ω) ≤
      ‖circularOneStepEstimator poleChartParam stdCayleyDomain stdCayleyGen Xtilde
        (2 * m) ω - 0‖ₑ ^ 2 := by
    intro ω
    let x : Fin (2 * m) → ℝ := fun j ↦ X j ω
    let p : TailSpace m × (ℝ × ℝ) := (splitMeasurableEquiv hm).symm x
    have hp_eq : mergeCLM m p = x := by
      rw [← splitMeasurableEquiv_apply hm p, MeasurableEquiv.apply_symm_apply]
    change ψ p ≤ _
    by_cases hpU : p ∈ Uset
    · have hp_props := hr₀_sub (hU_sub hpU)
      have hmean_in : sampleGenMean stdCayleyGen x ∈ openUnitDisc := by
        rw [← hp_eq]; exact hp_props.1.2
      have hY_eq : quasiArithEstimator stdCayleyDomain stdCayleyGen X (2 * m) ω = smoothY x := by
        rw [quasiArithEstimator_apply, ← sampleGenMean_apply, ← quasiArithTuple_apply,
          quasiArithTuple_eq_smoothY_of_mem_openUnitDisc hmean_in]
      dsimp only [ψ]
      rw [Set.indicator_of_mem hpU, hp_eq, circularOneStepEstimator_apply, sub_zero,
        show (fun k ω' ↦ circularToRealObs poleChartParam (Xtilde k ω')) = X from rfl,
        oneStepEstimator_apply, hY_eq]
      rfl
    · simp [ψ, hpU]
  suffices htop : ∫⁻ x : Fin (2 * m) → ℝ, Φ x
      ∂(Measure.pi fun _ : Fin (2 * m) ↦ cauchyUHP poleChartParam) = ⊤ by
    have h1 : ∫⁻ ω, Φ (fun j : Fin (2 * m) ↦ X j ω) ∂P = ⊤ := by
      rw [htuple_law.lintegral_comp hΦ_meas.aemeasurable, htop]
    exact top_unique (h1 ▸ lintegral_mono hΦ_le)
  let μ₀ : Measure ℝ := cauchyUHP poleChartParam
  have : IsProbabilityMeasure μ₀ := by dsimp [μ₀]; infer_instance
  let μTail : Measure (TailSpace m) :=
    Measure.pi fun _ : {j : Fin (2 * m) // 2 ≤ j.1} ↦ μ₀
  have : IsProbabilityMeasure μTail := by dsimp [μTail]; infer_instance
  have hmp := measurePreserving_splitMeasurableEquiv hm μ₀
  have hpull : ∫⁻ x : Fin (2 * m) → ℝ, Φ x ∂(Measure.pi fun _ : Fin (2 * m) ↦ μ₀) =
      ∫⁻ p : TailSpace m × (ℝ × ℝ), ψ p ∂(μTail.prod (μ₀.prod μ₀)) := by
    rw [← hmp.lintegral_comp_emb (splitMeasurableEquiv hm).measurableEmbedding]
    simp [Φ, μTail]
  rw [hpull, MeasureTheory.lintegral_prod ψ hψ_meas.aemeasurable]
  let c_pdf : ℝ := Real.pi⁻¹ * (4 / 5) * ((2 + r₀) ^ 2 + (4 / 5) ^ 2)⁻¹
  have hc_pdf_pos : 0 < c_pdf := by dsimp [c_pdf]; positivity
  have hpdf_lbd : ∀ t : ℝ, |t| ≤ 2 + r₀ →
      ENNReal.ofReal c_pdf ≤ cauchyUHPPDF poleChartParam t := by
    intro t ht
    rw [cauchyUHPPDF_apply]; refine ENNReal.ofReal_le_ofReal ?_
    rw [cauchyUHPPDFReal_apply, poleChartParam_re, poleChartParam_im, sub_zero]; dsimp [c_pdf]
    have hsq : t ^ 2 ≤ (2 + r₀) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (by linarith [hsq])) (by positivity)
  have hmeas_pdf : Measurable (cauchyUHPPDF poleChartParam) := by
    rw [funext (cauchyUHPPDF_apply poleChartParam)]
    exact (continuous_cauchyUHPPDFReal poleChartParam).measurable.ennreal_ofReal
  have hprod_pdf : μ₀.prod μ₀ =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun u : ℝ × ℝ ↦ cauchyUHPPDF poleChartParam u.1 * cauchyUHPPDF poleChartParam u.2) := by
    dsimp [μ₀]
    rw [cauchyUHP_eq_withDensity, MeasureTheory.prod_withDensity hmeas_pdf hmeas_pdf,
      ← Measure.volume_eq_prod]
  have hinner_top : ∀ x' ∈ Metric.ball (baseTail m) δ,
      ∫⁻ u : ℝ × ℝ, ψ (x', u) ∂(μ₀.prod μ₀) = ⊤ := by
    intro x' hx'
    let c : ℝ × ℝ := uStar x'
    have hc_ball : c ∈ Metric.ball (2, -2) δ₂ :=
      hδ₁_sub (Metric.ball_subset_ball (min_le_left _ _) hx')
    have hsub_u : Metric.ball c δ₂ ⊆ Metric.ball (2, -2) r₀ := fun u hu ↦ by
      rw [Metric.mem_ball] at hu hc_ball ⊢
      have htri := dist_triangle u c (2, -2)
      dsimp [δ₂] at hu hc_ball; linarith
    have hpt_ball : ∀ u ∈ Metric.ball c δ₂, u ≠ c →
        ENNReal.ofReal (((4 / 5) / Lpos) ^ 2 / ‖u - c‖ ^ 2) ≤ ψ (x', u) := by
      intro u hu hne
      have hpU : (x', u) ∈ Uset := ⟨hx', hsub_u hu⟩
      have hcU : (x', c) ∈ Uset :=
        ⟨hx', Metric.ball_subset_ball (half_le_self hr₀_pos.le) hc_ball⟩
      have hp_props := hr₀_sub (hU_sub hpU)
      have hc_props := hr₀_sub (hU_sub hcU)
      have hc_zero : poleResidual m (x', c) = 0 := hc_props.1.1.2.mpr rfl
      have hp_ne_zero : poleResidual m (x', u) ≠ 0 := fun h0 ↦ hne (hp_props.1.1.2.mp h0).symm
      have hlip_le := hLip.norm_sub_le hp_props.1.1.1 hc_props.1.1.1
      have hnorm_prod : ‖(x', u) - (x', c)‖ = ‖u - c‖ := by
        rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
          max_eq_right (norm_nonneg _)]
      rw [hc_zero, sub_zero, hnorm_prod] at hlip_le
      have hres_pos : 0 < ‖poleResidual m (x', u)‖ := norm_pos_iff.mpr hp_ne_zero
      have hres_le : ‖poleResidual m (x', u)‖ ≤ Lpos * ‖u - c‖ := by
        dsimp [Lpos]; nlinarith [hlip_le, norm_nonneg (u - c)]
      have hmob_sq : ((4 / 5) / Lpos) ^ 2 / ‖u - c‖ ^ 2 ≤
          ‖mobiusToDisc poleChartParam (smoothZ (mergeCLM m (x', u)))‖ ^ 2 := by
        rw [mobiusToDisc_apply, norm_div]
        change ((4 / 5) / Lpos) ^ 2 / ‖u - c‖ ^ 2 ≤
          (‖smoothZ (mergeCLM m (x', u)) - (poleChartParam : ℂ)‖ /
            ‖poleResidual m (x', u)‖) ^ 2
        have h1 : (4 / 5) / (Lpos * ‖u - c‖) ≤
            ‖smoothZ (mergeCLM m (x', u)) - (poleChartParam : ℂ)‖ /
              ‖poleResidual m (x', u)‖ :=
          (div_le_div_of_nonneg_left (by norm_num) hres_pos hres_le).trans
            (div_le_div_of_nonneg_right hp_props.2 hres_pos.le)
        rw [← show ((4 / 5) / (Lpos * ‖u - c‖)) ^ 2 = ((4 / 5) / Lpos) ^ 2 / ‖u - c‖ ^ 2 by ring]
        exact pow_le_pow_left₀ (by positivity) h1 2
      dsimp only [ψ]; rw [Set.indicator_of_mem hpU]
      have henorm_sq : ∀ z : ℂ, ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z ↦ by
        rw [ENNReal.ofReal_pow (norm_nonneg z) 2]; congr 1
        change (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      rw [henorm_sq]; exact ENNReal.ofReal_le_ofReal hmob_sq
    have hvol_top : ∫⁻ u in Metric.ball c δ₂, ψ (x', u) ∂volume = ⊤ :=
      lintegral_inv_sq_ball_eq_top c hδ₂_pos (by positivity) hpt_ball
    rw [hprod_pdf]
    have hrest_le : ENNReal.ofReal (c_pdf ^ 2) * ∫⁻ u in Metric.ball c δ₂, ψ (x', u) ∂volume ≤
        ∫⁻ u : ℝ × ℝ, ψ (x', u) ∂((volume : Measure (ℝ × ℝ)).withDensity
          (fun u : ℝ × ℝ ↦
            cauchyUHPPDF poleChartParam u.1 * cauchyUHPPDF poleChartParam u.2)) := by
      have hmeas_w : Measurable (fun u : ℝ × ℝ ↦
          cauchyUHPPDF poleChartParam u.1 * cauchyUHPPDF poleChartParam u.2) :=
        (hmeas_pdf.comp measurable_fst).mul (hmeas_pdf.comp measurable_snd)
      have hψ_sec : Measurable (fun u : ℝ × ℝ ↦ ψ (x', u)) :=
        hψ_meas.comp (measurable_const.prodMk measurable_id')
      rw [lintegral_withDensity_eq_lintegral_mul₀ hmeas_w.aemeasurable hψ_sec.aemeasurable,
        ← lintegral_const_mul _ hψ_sec]
      refine (setLIntegral_le_lintegral (Metric.ball c δ₂) _).trans' ?_
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_ball).mono fun u hu ↦ ?_)
      have hu_r0 : u ∈ Metric.ball (2, -2) r₀ := hsub_u hu
      rw [Metric.mem_ball, Prod.dist_eq] at hu_r0
      have hu1 : |u.1| ≤ 2 + r₀ := by
        have h1 : |u.1 - 2| < r₀ := (le_max_left _ _).trans_lt hu_r0
        rw [abs_lt] at h1; rw [abs_le]; constructor <;> linarith
      have hu2 : |u.2| ≤ 2 + r₀ := by
        have h2 : |u.2 - (-2)| < r₀ := (le_max_right _ _).trans_lt hu_r0
        rw [abs_lt] at h2; rw [abs_le]; constructor <;> linarith
      have hd_prod : ENNReal.ofReal (c_pdf ^ 2) ≤
          cauchyUHPPDF poleChartParam u.1 * cauchyUHPPDF poleChartParam u.2 := by
        rw [sq, ENNReal.ofReal_mul hc_pdf_pos.le]
        exact mul_le_mul' (hpdf_lbd u.1 hu1) (hpdf_lbd u.2 hu2)
      exact mul_le_mul' hd_prod le_rfl
    rw [hvol_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hrest_le
    exact top_unique hrest_le
  let Stail : Set (TailSpace m) :=
    Set.pi Set.univ fun i : {j : Fin (2 * m) // 2 ≤ j.1} ↦
      Set.Ioo (baseTail m i - δ / 2) (baseTail m i + δ / 2)
  have hStail_meas : MeasurableSet Stail :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hStail_sub : Stail ⊆ Metric.ball (baseTail m) δ := by
    intro x' hx'
    rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
    intro i
    have hi := hx' i (mem_univ i)
    rw [mem_Ioo] at hi
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hStail_pos : 0 < μTail Stail := by
    dsimp [μTail, Stail]
    rw [Measure.pi_pi]
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    exact (cauchyUHP_measure_Ioo_pos poleChartParam (by linarith)).ne'
  have houter : ⊤ ≤ ∫⁻ x' : TailSpace m, (∫⁻ u : ℝ × ℝ, ψ (x', u) ∂(μ₀.prod μ₀)) ∂μTail := by
    calc
      (⊤ : ℝ≥0∞)
        = ⊤ * μTail Stail := (ENNReal.top_mul hStail_pos.ne').symm
      _ = ∫⁻ _x' in Stail, (⊤ : ℝ≥0∞) ∂μTail := by simp
      _ ≤ ∫⁻ x' in Stail, (∫⁻ u : ℝ × ℝ, ψ (x', u) ∂(μ₀.prod μ₀)) ∂μTail :=
          lintegral_mono_ae ((ae_restrict_mem hStail_meas).mono fun x' hx' ↦
            (hinner_top x' (hStail_sub hx')).ge)
      _ ≤ ∫⁻ x' : TailSpace m, (∫⁻ u : ℝ × ℝ, ψ (x', u) ∂(μ₀.prod μ₀)) ∂μTail :=
          setLIntegral_le_lintegral Stail _
  exact top_unique houter

/-- Corollary of `lintegral_norm_sq_circularOneStepEstimator_eq_top`: for every even sample size
`2 * m` (`m ≥ 1`), the unclamped circular one-step estimator fails to belong to `L²(P)` under
`circularCauchyMeasure 0`. -/
theorem not_memLp_two_circularOneStepEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Xtilde : ℕ → Ω → ℝ} (hIndep : iIndepFun Xtilde P)
    (hLaw : ∀ k : ℕ, HasLaw (Xtilde k) (circularCauchyMeasure 0) P)
    {m : ℕ} (hm : 1 ≤ m) :
    ¬ MemLp (fun ω ↦
        circularOneStepEstimator poleChartParam stdCayleyDomain stdCayleyGen Xtilde (2 * m) ω)
      2 P := by
  intro hmem
  have hlt := hmem.eLpNorm_lt_top
  rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hmem.aestronglyMeasurable, ENNReal.toReal_ofNat] at hlt
  have htop := lintegral_norm_sq_circularOneStepEstimator_eq_top hIndep hLaw hm
  have heq : (fun ω : Ω ↦
      ‖circularOneStepEstimator poleChartParam stdCayleyDomain stdCayleyGen Xtilde (2 * m) ω‖ₑ ^
        (2 : ℝ)) =
      fun ω : Ω ↦
        ‖circularOneStepEstimator poleChartParam stdCayleyDomain stdCayleyGen Xtilde (2 * m) ω -
          0‖ₑ ^ 2 := by
    ext ω
    simp [ENNReal.rpow_ofNat]
  rw [heq, htop] at hlt
  norm_num at hlt

end Papers.arxiv_2104_06112

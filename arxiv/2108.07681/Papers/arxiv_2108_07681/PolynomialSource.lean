module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tuan Nguyen, Nguyen Anh Tuan, Chao
   Yang, "Global well-posedness for fractional Sobolev-Galpern type equations",
   arXiv:2108.07681, https://arxiv.org/abs/2108.07681, DOI:
   https://doi.org/10.3934/dcds.2021206. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07681.MildOperators
public import Papers.arxiv_2108_07681.DirichletEmbeddings
public import Papers.arxiv_2108_07681.CaputoEnergy

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Global Well-Posedness for the Time-Fractional Equation with Polynomial Source

Formalizes Section 4.1 of Nguyen–Tuan–Yang (`arXiv:2108.07681v1`) for the polynomial Nemytskii
nonlinearity $H(u) = |u|^{p - 1} u$ ($p > 2$) on a bounded open domain
$\Omega \subset \mathbb{R}^d$ ($d \ge 2$).

Includes:
* the elementary derivative and Mean Value Theorem Lipschitz bound for $H$;
* spectral Hölder interpolation on $D^\nu(\Omega)$ and an explicit scaling disproof
  (`disproof_lemma4_1_literal`) of the flipped regularity inequality claimed in Lemma 4.1
  (`main.tex:834-837`);
* the sharp repaired nonlinear Lipschitz estimate `lemma4_1_polynomial_lipschitz_sharp` (covering
  both the subcritical regime $p(d - 2\nu) \le d + 2 - 2\nu$ and the critical 2D case
  $d = 2, \nu = 1$) and the paper-form corollary `lemma4_1_polynomial_lipschitz_repaired`;
* the weighted space $\mathbb{X}(\sigma, M, \nu)$ (`WeightedSpaceX`) and a disproof
  (`disproof_def4_2_not_banach`) of the Banach-space and strict-inequality claims in
  Definition 4.2 and Remark 4.1 (`main.tex:859-870`);
* small-data global well-posedness (`theorem4_4_polynomial_global_existence`,
  `theorem4_4_polynomial_global_existence_on`, `theorem4_4_polynomial_global_existence_repaired`,
  `polynomial_uniqueness_in_X`) and non-vacuity witnesses (`unitBall_polynomial_witness`) on
  $B(0, 1) \subset \mathbb{R}^2$ and $\mathbb{R}^3$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2108_07681

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open TauCeti
open scoped ENNReal InnerProductSpace Real RealInnerProductSpace Topology

/-! ### Section 1: Polynomial Nemytskii Source $(H_1)$ -/

section ScalarNonlinearity

/-- Scalar polynomial Nemytskii nonlinearity $H(u) = |u|^{p - 1} u$ from hypothesis $(H_1)$. -/
def polySource (p u : ℝ) : ℝ := |u| ^ (p - 1) * u

/-- Pointwise evaluation of `polySource`. -/
@[simp]
theorem polySource_apply (p u : ℝ) : polySource p u = |u| ^ (p - 1) * u :=
  polySource.eq_1 p u

/-- Definitional unfolding of `polySource`. -/
theorem polySource_def (p : ℝ) : polySource p = fun u ↦ |u| ^ (p - 1) * u :=
  funext (polySource_apply p)

/-- `polySource p` vanishes at zero. -/
theorem polySource_zero (p : ℝ) : polySource p 0 = 0 := by simp

/-- Absolute value identity `|polySource p u| = |u| ^ p` for `0 < p`. -/
theorem abs_polySource {p : ℝ} (hp : 0 < p) (u : ℝ) : |polySource p u| = |u| ^ p := by
  by_cases hu : u = 0
  · subst hu; simp [Real.zero_rpow hp.ne']
  · rw [polySource_apply, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _),
      ← Real.rpow_add_one (abs_pos.mpr hu).ne', sub_add_cancel]

/-- Continuity of $u \mapsto |u|^{p - 1} u$ on $\mathbb{R}$ for $p \ge 1$. -/
theorem continuous_polySource {p : ℝ} (hp : 1 ≤ p) : Continuous (polySource p) := by
  rw [polySource_def]
  exact (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp)).mul continuous_id

/-- Derivative of $x \mapsto |x|^{p - 1} x$ on $\mathbb{R}$ for $p > 1$ is $p |x|^{p - 1}$. -/
theorem hasDerivAt_polySource {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (polySource p) (p * |x| ^ (p - 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (((Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hx).ne')).comp x
        (hasDerivAt_neg x)).neg.congr_of_eventuallyEq ?_).congr_deriv
      (by rw [abs_of_neg hx]; ring)
    filter_upwards [Iio_mem_nhds hx] with y (hy : y < 0)
    rw [polySource_apply, abs_of_neg hy,
      show (-y) ^ (p - 1) * y = -((-y) ^ (p - 1) * (-y)) by ring,
      ← Real.rpow_add_one (neg_pos.mpr hy).ne', sub_add_cancel]; rfl
  · rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero, hasDerivAt_iff_tendsto_slope,
      slope_fun_def]
    have h0 := (continuous_abs.rpow_const fun _ ↦
      Or.inr (sub_nonneg.mpr hp.le)).continuousAt.tendsto (x := (0 : ℝ))
    rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne'] at h0
    refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    rw [vsub_eq_sub, sub_zero, polySource_zero, sub_zero, polySource_apply, smul_eq_mul,
      mul_left_comm, inv_mul_cancel₀ hy, mul_one]
  · refine ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq ?_).congr_deriv
      (by rw [abs_of_pos hx])
    filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
    rw [polySource_apply, abs_of_pos hy, ← Real.rpow_add_one hy.ne', sub_add_cancel]

/-- Sharp elementary Mean Value Theorem Lipschitz bound for `polySource`: for $1 < p$ and any
$a, b \in \mathbb{R}$,
`||a|^{p-1} a - |b|^{p-1} b| ≤ p * (|a|^{p-1} + |b|^{p-1}) * |a - b|`. -/
theorem abs_polySource_sub_le {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    |polySource p a - polySource p b| ≤ p * (|a| ^ (p - 1) + |b| ^ (p - 1)) * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (polySource p a), add_comm (|a| ^ (p - 1)), abs_sub_comm a b]
    exact this b a (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (polySource p)
      (fun x ↦ p * |x| ^ (p - 1)) hlt (continuous_polySource hp.le).continuousOn
      fun x _ ↦ hasDerivAt_polySource hp x
    have hdiff : polySource p b - polySource p a = p * |c| ^ (p - 1) * (b - a) := by
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope; linarith
    have hc_abs : |c| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [neg_le_abs a, le_max_left |a| |b|, hc.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, hc.2]⟩
    have hpow_c : |c| ^ (p - 1) ≤ |a| ^ (p - 1) + |b| ^ (p - 1) := by
      refine (Real.rpow_le_rpow (abs_nonneg c) hc_abs (sub_nonneg.mpr hp.le)).trans ?_
      rcases le_total |a| |b| with h | h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg a) (p - 1)]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg b) (p - 1)]
    rw [abs_sub_comm (polySource p a), abs_sub_comm a b, hdiff, abs_mul,
      abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg c) _)),
      abs_of_pos (sub_pos.mpr hlt)]
    gcongr

end ScalarNonlinearity

/-! ### Section 2: Spectral Interpolation and Disproof of Literal Lemma 4.1 -/

section DisproofLemma41

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Spectral Hölder interpolation on the Dirichlet Hilbert scale: for $0 \le \nu \le 1$ and
$u \in D^1(\Omega)$, $\|u\|_{D^\nu(\Omega)}^2 \le \|u\|_{L^2(\Omega)}^{2(1-\nu)}
\|u\|_{D^1(\Omega)}^{2\nu}$. -/
theorem norm_dScale_interp_le (S : DirichletSpectrum Ω) {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (u : DScale S 1) :
    ‖dScaleIncl S hν1 u‖ ^ 2 ≤ (‖dScaleToLp S zero_le_one u‖ ^ 2) ^ (1 - ν) * (‖u‖ ^ 2) ^ ν := by
  rcases eq_or_lt_of_le hν0 with rfl | hν_pos
  · rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm, dScaleIncl_val, zero_div,
      S.basis.hilbertScaleNorm_zero_exp, dScaleToLp_apply, sub_zero, Real.rpow_one,
      Real.rpow_zero, mul_one]
  rcases eq_or_lt_of_le hν1 with rfl | hν_lt1
  · rw [HilbertBasis.HilbertScale.ext (dScaleIncl_val _ _ _), sub_self, Real.rpow_zero, one_mul,
      Real.rpow_one]
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν_lt1
  have hpq : (1 / (1 - ν)).HolderConjugate (1 / ν) :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_div h1ν).mpr (by linarith), by simp⟩
  let c : ℕ → ℝ := fun k ↦ S.basis.repr u.val k
  have hkap (k : ℕ) : 0 ≤ S.kappa k := (S.kappa_all_pos k).le
  have hsum0 : Summable fun k ↦ (c k) ^ 2 := by
    simpa only [c, S.basis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
      S.basis.summable_norm_sq_inner u.val
  have hsum1 : Summable fun k ↦ S.kappa k * (c k) ^ 2 := by
    simpa only [c, show 2 * ((1 : ℝ) / 2) = 1 by ring, Real.rpow_one] using
      (HilbertBasis.memHilbertScale_def _ _ _ _).mp u.mem
  have hsumν : Summable fun k ↦ S.kappa k ^ ν * (c k) ^ 2 := by
    simpa only [c, dScaleIncl_val, show 2 * (ν / 2) = ν by ring] using
      (HilbertBasis.memHilbertScale_def _ _ _ _).mp (dScaleIncl S hν1 u).mem
  have ht0 : ∑' k : ℕ, (c k) ^ 2 = ‖dScaleToLp S zero_le_one u‖ ^ 2 := by
    rw [dScaleToLp_apply, ← S.basis.tsum_norm_sq_inner u.val]
    exact tsum_congr fun k ↦ by simp [c, S.basis.repr_apply_apply]
  have ht1 : ∑' k : ℕ, S.kappa k * (c k) ^ 2 = ‖u‖ ^ 2 := by
    rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm, S.basis.hilbertScaleNorm_sq hkap]
    simp [c]
  have htν : ∑' k : ℕ, S.kappa k ^ ν * (c k) ^ 2 = ‖dScaleIncl S hν1 u‖ ^ 2 := by
    rw [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm, S.basis.hilbertScaleNorm_sq hkap,
      dScaleIncl_val]; simp [c, show 2 * (ν / 2) = ν by ring]
  have hterm (k : ℕ) :
      S.kappa k ^ ν * (c k) ^ 2 = ((c k) ^ 2) ^ (1 - ν) * (S.kappa k * (c k) ^ 2) ^ ν := by
    rw [Real.mul_rpow (hkap k) (sq_nonneg _)]
    by_cases hck : (c k) ^ 2 = 0
    · simp [hck, Real.zero_rpow hν_pos.ne']
    · rw [mul_left_comm, ← Real.rpow_add (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hck)),
        sub_add_cancel, Real.rpow_one]
  rw [← htν]; refine le_of_tendsto hsumν.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range N) hpq
    (f := fun k ↦ ((c k) ^ 2) ^ (1 - ν)) (g := fun k ↦ (S.kappa k * (c k) ^ 2) ^ ν)
    (fun _ _ ↦ by positivity) (fun k _ ↦ Real.rpow_nonneg (mul_nonneg (hkap k) (sq_nonneg _)) _)
  simp_rw [← Real.rpow_mul (sq_nonneg _), ← Real.rpow_mul (mul_nonneg (hkap _) (sq_nonneg _)),
    mul_one_div_cancel h1ν.ne', mul_one_div_cancel hν_pos.ne', Real.rpow_one, one_div_one_div]
    at hhold
  refine (Finset.sum_congr rfl fun k _ ↦ hterm k).trans_le (hhold.trans (mul_le_mul
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (ht0 ▸ hsum0.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) h1ν.le)
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hkap _) (sq_nonneg _))
      (ht1 ▸ hsum1.sum_le_tsum _ fun _ _ ↦ mul_nonneg (hkap _) (sq_nonneg _)) hν0)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hkap _) (sq_nonneg _)) _)
    (Real.rpow_nonneg (sq_nonneg _) _)))

private lemma scaledBump_support_subset (a r : ℝ) (hr : 0 < r) :
    Function.support (fun x : EuclideanSpace ℝ (Fin 2) ↦ a * unitBallBump 2 (r • x)) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) * r⁻¹) := fun x hx ↦ by
  rw [mem_closedBall_zero_iff]; by_contra! hlt; apply hx; dsimp only
  rw [(unitBallBump 2).zero_of_le_dist (by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le, unitBallBump_rOut]
    exact (show (1 / 2 : ℝ) = r * ((1 / 2 : ℝ) * r⁻¹) by field_simp [hr.ne']).trans_le
      (mul_le_mul_of_nonneg_left hlt.le hr.le)), mul_zero]

private lemma closedBall_inv_subset_unitBall {r : ℝ} (hr : 1 ≤ r) :
    closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) * r⁻¹) ⊆
      (unitBallOpen 2 : Set (EuclideanSpace ℝ (Fin 2))) := fun x hx ↦ by
  rw [mem_closedBall_zero_iff] at hx; rw [unitBallOpen_eq, mem_ball_zero_iff]
  linarith [inv_le_one_of_one_le₀ hr]

private noncomputable def scaledBumpTest (a r : ℝ) (hr : 1 ≤ r) :
    TestFunction (unitBallOpen 2) ℝ ⊤ where
  toFun x := a * unitBallBump 2 (r • x)
  contDiff' :=
    contDiff_const.mul (((unitBallBump 2).contDiff (n := ⊤)).comp (contDiff_const_smul r))
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (scaledBump_support_subset a r (zero_lt_one.trans_le hr))
  tsupport_subset' := (closure_minimal (scaledBump_support_subset a r
    (zero_lt_one.trans_le hr)) isClosed_closedBall).trans (closedBall_inv_subset_unitBall hr)

private noncomputable def scaledBumpDOne (S : DirichletSpectrum (unitBallOpen 2)) (a r : ℝ)
    (hr : 1 ≤ r) : DScale S 1 :=
  (dOneEquivW1p0 S).symm ⟨W1p.ofTestFunctionₗ volume (unitBallOpen 2) 2 (scaledBumpTest a r hr),
    W1p.ofTestFunctionₗ_mem_w1p0Submodule (scaledBumpTest a r hr)⟩

private lemma scaledBumpDOne_val_ae (S : DirichletSpectrum (unitBallOpen 2)) (a r : ℝ)
    (hr : 1 ≤ r) : ((scaledBumpDOne S a r hr).val : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitBallOpen 2 : Set (EuclideanSpace ℝ (Fin 2)))]
      fun x ↦ a * unitBallBump 2 (r • x) :=
  (value_dOneEquivW1p0_symm S _).symm ▸ W1p.value_ofTestFunctionₗ_ae (scaledBumpTest a r hr)

private lemma setIntegral_polyScaleFun_pow (n k : ℕ) (hk : 1 ≤ k) :
    ∫ x in (unitBallOpen 2 : Set (EuclideanSpace ℝ (Fin 2))),
        ((8 : ℝ) ^ n * unitBallBump 2 ((16 : ℝ) ^ n • x)) ^ k =
      ((8 : ℝ) ^ k / 256) ^ n * ∫ x : EuclideanSpace ℝ (Fin 2), (unitBallBump 2 x) ^ k := by
  have hcompl : ∀ x ∉ (unitBallOpen 2 : Set (EuclideanSpace ℝ (Fin 2))),
      ((8 : ℝ) ^ n * unitBallBump 2 ((16 : ℝ) ^ n • x)) ^ k = 0 := fun x hx ↦ by
    rw [Function.notMem_support.mp fun hm ↦ hx (closedBall_inv_subset_unitBall
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 16))
      (scaledBump_support_subset _ _ (by positivity) hm)), zero_pow (by omega)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    show (fun x ↦ ((8 : ℝ) ^ n * unitBallBump 2 ((16 : ℝ) ^ n • x)) ^ k) =
      fun x ↦ ((8 : ℝ) ^ n) ^ k * (unitBallBump 2 ((16 : ℝ) ^ n • x)) ^ k from
        funext fun x ↦ mul_pow _ _ _, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun x ↦ (unitBallBump 2 x) ^ k)
      ((16 : ℝ) ^ n) (hR := by positivity), finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  congr 1; rw [← pow_mul, mul_comm n k, pow_mul, show ((16 : ℝ) ^ n) ^ 2 = (256 : ℝ) ^ n by
    rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num, ← inv_pow, ← mul_pow, ← div_eq_mul_inv]

private lemma polyScale_d1_sq (S : DirichletSpectrum (unitBallOpen 2)) (n : ℕ) :
    ‖scaledBumpDOne S ((8 : ℝ) ^ n) ((16 : ℝ) ^ n) (one_le_pow₀ (by norm_num))‖ ^ 2 =
      (64 : ℝ) ^ n * ∫ x : EuclideanSpace ℝ (Fin 2),
        ‖gradient (unitBallBump 2 : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2 := by
  let a : ℝ := (8 : ℝ) ^ n; let c : ℝ := (16 : ℝ) ^ n; let hr : 1 ≤ c := one_le_pow₀ (by norm_num)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ a * unitBallBump 2 (c • x)
  let w : W1p0 volume (unitBallOpen 2) 2 :=
    ⟨W1p.ofTestFunctionₗ volume (unitBallOpen 2) 2 (scaledBumpTest a c hr),
      W1p.ofTestFunctionₗ_mem_w1p0Submodule (scaledBumpTest a c hr)⟩
  have hw_eq : ∫ x in (unitBallOpen 2 : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪(W1p.gradient (w : W1p volume (unitBallOpen 2) 2)) x,
        (W1p.gradient (w : W1p volume (unitBallOpen 2) 2)) x⟫ =
      ∫ x in (unitBallOpen 2 : Set (EuclideanSpace ℝ (Fin 2))), ‖gradient f x‖ ^ 2 := by
    change ∫ x in _, ⟪(W1p.gradient (W1p.ofTestFunctionₗ volume (unitBallOpen 2) 2
        (scaledBumpTest a c hr))) x, _⟫ = _
    rw [W1p.gradient_ofTestFunctionₗ]
    exact integral_congr_ae ((gradientTestFunctionLp_apply_ae (mu := volume) 2
      (scaledBumpTest a c hr)).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, real_inner_self_eq_norm_sq]; rfl)
  rw [show ‖scaledBumpDOne S a c hr‖ = ‖W1p.gradient (w : W1p volume (unitBallOpen 2) 2)‖ by
      simpa [scaledBumpDOne] using norm_dOneEquivW1p0_symm S w,
    ← real_inner_self_eq_norm_sq, L2.inner_def, hw_eq]
  have hcompl : ∀ x ∉ (unitBallOpen 2 : Set (EuclideanSpace ℝ (Fin 2))),
      ‖gradient f x‖ ^ 2 = 0 := fun x hx ↦ by
    rw [(Filter.EventuallyEq.gradient_eq (Filter.eventually_of_mem
      (isClosed_closedBall.isOpen_compl.mem_nhds fun hm ↦
        hx (closedBall_inv_subset_unitBall hr hm))
      fun _ hy ↦ Classical.not_not.mp fun hne ↦ hy (scaledBump_support_subset a c (by positivity)
        hne))).trans (gradient_const x 0), norm_zero, sq, mul_zero]
  have hnorm_pt (x : EuclideanSpace ℝ (Fin 2)) : ‖gradient f x‖ ^ 2 = (a * c) ^ 2 *
      ‖gradient (unitBallBump 2 : EuclideanSpace ℝ (Fin 2) → ℝ) (c • x)‖ ^ 2 := by
    have hfd := ((((unitBallBump 2).contDiff (n := 1)).differentiable (by simp)
      |>.differentiableAt.hasFDerivAt (x := c • x)).comp x
      (c • ContinuousLinearMap.id ℝ _).hasFDerivAt).const_smul a |>.fderiv
    rw [TauCeti.norm_gradient_eq_norm_fderiv, show fderiv ℝ f x = _ from hfd,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, smul_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), ← TauCeti.norm_gradient_eq_norm_fderiv, mul_pow]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  simp_rw [hnorm_pt, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg volume
      (fun x ↦ ‖gradient (unitBallBump 2 : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) c
      (hR := by positivity), finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  congr 1; dsimp only [a, c]; rw [mul_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one,
    ← pow_mul, mul_comm n 2, pow_mul]; norm_num

private lemma polyScale_dQuarter_bound (S : DirichletSpectrum (unitBallOpen 2)) (n : ℕ) :
    ‖dScaleIncl S (by norm_num : (1 / 4 : ℝ) ≤ 1)
        (scaledBumpDOne S ((8 : ℝ) ^ n) ((16 : ℝ) ^ n) (one_le_pow₀ (by norm_num)))‖ ^ 2 ≤
      (∫ x : EuclideanSpace ℝ (Fin 2), (unitBallBump 2 x) ^ 2) ^ (3 / 4 : ℝ) *
        (∫ x : EuclideanSpace ℝ (Fin 2),
          ‖gradient (unitBallBump 2 : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) ^ (1 / 4 : ℝ) := by
  let u := scaledBumpDOne S ((8 : ℝ) ^ n) ((16 : ℝ) ^ n) (one_le_pow₀ (by norm_num))
  have hl2 : ‖dScaleToLp S zero_le_one u‖ ^ 2 =
      (4⁻¹ : ℝ) ^ n * ∫ x : EuclideanSpace ℝ (Fin 2), (unitBallBump 2 x) ^ 2 := by
    rw [dScaleToLp_apply, ← real_inner_self_eq_norm_sq, L2.inner_def,
      integral_congr_ae (g := fun x ↦ ((8 : ℝ) ^ n * unitBallBump 2 ((16 : ℝ) ^ n • x)) ^ 2)
        ((scaledBumpDOne_val_ae S _ _ _).mono fun x hx ↦ by
          dsimp only at hx ⊢; rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]),
      setIntegral_polyScaleFun_pow n 2 (by norm_num)]; norm_num
  have hinterp := norm_dScale_interp_le S (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) ≤ 1) u
  rw [hl2, polyScale_d1_sq, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num,
    Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)] at hinterp
  have hpow : ((4⁻¹ : ℝ) ^ n) ^ (3 / 4 : ℝ) * ((64 : ℝ) ^ n) ^ (1 / 4 : ℝ) = 1 := by
    rw [show (64 : ℝ) ^ n = ((4 : ℝ) ^ n) ^ (3 : ℕ) by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 4 : ℝ) = 3 / 4 by norm_num,
      ← Real.mul_rpow (by positivity) (by positivity), ← mul_pow,
      inv_mul_cancel₀ (by norm_num), one_pow, Real.one_rpow]
  refine hinterp.trans_eq ?_; rw [mul_assoc, mul_left_comm ((∫ x, (unitBallBump 2 x) ^ 2) ^ _),
    ← mul_assoc _ (((64 : ℝ) ^ n) ^ _), hpow, one_mul]

private lemma bump_cube_integral_pos :
    0 < ∫ x : EuclideanSpace ℝ (Fin 2), (unitBallBump 2 x) ^ 3 := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (unitBallBump 2 x) ^ 3) :=
    ((unitBallBump 2).continuous.pow 3).integrable_of_hasCompactSupport
      ((unitBallBump 2).hasCompactSupport.comp_left (zero_pow three_ne_zero))
  refine lt_of_lt_of_le (b := ∫ x in ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4), (1 : ℝ)) (by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
      measure_ball_lt_top.ne) ?_
  exact (setIntegral_mono_on (integrableOn_const (by simp [measure_ball_lt_top.ne]))
    hint.integrableOn measurableSet_ball fun x hx ↦ by
      rw [(unitBallBump 2).one_of_mem_closedBall
        (unitBallBump_rIn 2 ▸ ball_subset_closedBall hx), one_pow]).trans
    (setIntegral_le_integral hint (Eventually.of_forall fun x ↦
      pow_nonneg ((unitBallBump 2).nonneg' x) 3))

private lemma polyScale_pairing_eq (S : DirichletSpectrum (unitBallOpen 2)) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (unitBallOpen 2 : Set (EuclideanSpace ℝ (Fin 2))),
      polySource 3 ((scaledBumpDOne S ((8 : ℝ) ^ n) ((16 : ℝ) ^ n)
        (one_le_pow₀ (by norm_num))).val x) *
        (dScaleIncl S (by norm_num : (3 / 4 : ℝ) ≤ 1) (scaledBumpDOne S 1 1 le_rfl)).val x =
      (2 : ℝ) ^ n * ∫ x : EuclideanSpace ℝ (Fin 2), (unitBallBump 2 x) ^ 3 := by
  have hv_ae : ((dScaleIncl S (by norm_num : (3 / 4 : ℝ) ≤ 1)
      (scaledBumpDOne S 1 1 le_rfl)).val : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitBallOpen 2 : Set (EuclideanSpace ℝ (Fin 2)))] ⇑(unitBallBump 2) :=
    (dScaleIncl_val _ _ _).symm ▸ (scaledBumpDOne_val_ae S 1 1 le_rfl).mono fun x hx ↦ by
      dsimp only at hx; simpa using hx
  refine ((integral_congr_ae ?_).trans (setIntegral_polyScaleFun_pow n 3 (by norm_num))).trans
    (by rw [show (8 : ℝ) ^ 3 / 256 = 2 by norm_num])
  filter_upwards [scaledBumpDOne_val_ae S ((8 : ℝ) ^ n) ((16 : ℝ) ^ n)
    (one_le_pow₀ (by norm_num)), hv_ae] with x hux hvx
  rw [hux, hvx, polySource_apply]
  by_cases hx : x ∈ Function.support
      (fun y ↦ (8 : ℝ) ^ n * unitBallBump 2 ((16 : ℝ) ^ n • y))
  · have hmem := mem_closedBall_zero_iff.mp (scaledBump_support_subset _ _ (by positivity) hx)
    have h16 : (16⁻¹ : ℝ) ^ n ≤ 16⁻¹ := (pow_le_pow_of_le_one (by positivity)
      (by norm_num : (16⁻¹ : ℝ) ≤ 1) hn).trans_eq (pow_one _)
    have hball : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (unitBallBump 2).rIn := by
      rw [unitBallBump_rIn, mem_closedBall_zero_iff, ← inv_pow] at *; linarith
    rw [(unitBallBump 2).one_of_mem_closedBall hball, mul_one,
      show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs]; ring
  · rw [Function.notMem_support.mp hx]; simp

/-- Pairing form of the explicit disproof of literal Lemma 4.1 (`main.tex:834-837`) at
$d = 2$, $p = 3$, $\nu = 1/4$, $\Omega = B(0, 1)$: there is no $C_2$ bounding
$|\int_\Omega |u|^2 u v| \le C_2 \|u\|_{D^{1/4}}^3 \|v\|_{D^{3/4}}$ even for smooth
$u \in D^1(\Omega)$. -/
theorem disproof_lemma4_1_literal_pairing (S : DirichletSpectrum (unitBallOpen 2)) :
    ¬ ∃ C₂ : ℝ, ∀ (u : DScale S 1) (v : DScale S (3 / 4)),
      |∫ x in (unitBallOpen 2 : Set (EuclideanSpace ℝ (Fin 2))),
        polySource 3 (u.val x) * v.val x| ≤
        C₂ * ‖dScaleIncl S (by norm_num : (1 / 4 : ℝ) ≤ 1) u‖ ^ 3 * ‖v‖ := by
  rintro ⟨C₂, hbound⟩
  let v₀ : DScale S (3 / 4) :=
    dScaleIncl S (by norm_num : (3 / 4 : ℝ) ≤ 1) (scaledBumpDOne S 1 1 le_rfl)
  let I₃ : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), (unitBallBump 2 x) ^ 3
  let M : ℝ := ((∫ x : EuclideanSpace ℝ (Fin 2), (unitBallBump 2 x) ^ 2) ^ (3 / 4 : ℝ) *
    (∫ x : EuclideanSpace ℝ (Fin 2),
      ‖gradient (unitBallBump 2 : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ ^ 2) ^ (1 / 4 : ℝ)) ^
    (3 / 2 : ℝ)
  have hI₃_pos : 0 < I₃ := bump_cube_integral_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (max C₂ 0 * M * ‖v₀‖ / I₃); let n : ℕ := N + 1
  have hpair := hbound
    (scaledBumpDOne S ((8 : ℝ) ^ n) ((16 : ℝ) ^ n) (one_le_pow₀ (by norm_num))) v₀
  rw [polyScale_pairing_eq S (Nat.succ_le_succ (Nat.zero_le N)),
    abs_of_pos (mul_pos (by positivity) hI₃_pos)] at hpair
  have hu_norm : ‖dScaleIncl S (by norm_num : (1 / 4 : ℝ) ≤ 1)
      (scaledBumpDOne S ((8 : ℝ) ^ n) ((16 : ℝ) ^ n) (one_le_pow₀ (by norm_num)))‖ ^ 3 ≤ M := by
    have h1 := Real.rpow_le_rpow (sq_nonneg _) (polyScale_dQuarter_bound S n)
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
      show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at h1
  have hrhs_le : C₂ * _ * ‖v₀‖ ≤ max C₂ 0 * M * ‖v₀‖ := mul_le_mul_of_nonneg_right
    (mul_le_mul (le_max_left C₂ 0) hu_norm (by positivity) (le_max_right C₂ 0)) (norm_nonneg _)
  have h2n : ((n : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hN1 : (N : ℝ) < (n : ℝ) := by exact_mod_cast Nat.lt_succ_self N
  have hlhs_gt : max C₂ 0 * M * ‖v₀‖ < (2 : ℝ) ^ n * I₃ := (div_lt_iff₀ hI₃_pos).mp (by linarith)
  dsimp only [n] at hlhs_gt; rw [Nat.succ_eq_add_one] at hpair; linarith

/-- Explicit disproof of the literal Lemma 4.1 (`main.tex:834-837`): at $d = 2$, $p = 3$,
$\nu = 1/4$, $\Omega = B(0, 1)$, the literal upper bound
$0 < \nu < \min\{1, (d + 2 - 2(p-1)d)/(2 - 4(p-1))\}$ holds, yet there is no constant $C_2$
bounding $\|H(u)\|_{D^{\nu - 1}(\Omega)} \le C_2 \|u\|_{D^\nu(\Omega)}^3$ even over smooth
$u \in D^1(\Omega)$. -/
theorem disproof_lemma4_1_literal (S : DirichletSpectrum (unitBallOpen 2)) :
    (2 ≤ (2 : ℕ) ∧ (2 : ℝ) < 3 ∧ 0 < (1 / 4 : ℝ) ∧
      (1 / 4 : ℝ) < min 1 (((2 : ℝ) + 2 - 2 * (3 - 1) * 2) / (2 - 4 * (3 - 1)))) ∧
    ¬ ∃ C₂ : ℝ, ∀ (u : DScale S 1) (w : DNegScale S (1 - 1 / 4)),
      (∀ v : DScale S (1 - 1 / 4),
        w v = ∫ x in (unitBallOpen 2 : Set (EuclideanSpace ℝ (Fin 2))),
          polySource 3 (u.val x) * v.val x) →
      ‖w‖ ≤ C₂ * ‖dScaleIncl S (by norm_num : (1 / 4 : ℝ) ≤ 1) u‖ ^ 3 := by
  refine ⟨⟨le_rfl, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨C₂, hbound⟩; apply disproof_lemma4_1_literal_pairing S; refine ⟨C₂, fun u v ↦ ?_⟩
  let μ := volume.restrict (unitBallOpen 2 : Set (EuclideanSpace ℝ (Fin 2)))
  have h1 : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
  have h6 := (lemma6_2_pos S (isBounded_unitBallOpen 2) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) ≤ 6) (fun h ↦ absurd h (by norm_num))).1 u
  have hmem : MemLp (fun x ↦ polySource 3 (u.val x)) 2 μ := by
    have hpow : ∫⁻ x, ‖polySource 3 (u.val x)‖ₑ ^ (2 : ℝ) ∂μ ≤ ∫⁻ x, ‖u.val x‖ₑ ^ (6 : ℝ) ∂μ :=
      lintegral_mono fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_polySource (by norm_num),
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), ← ENNReal.rpow_mul,
          show (3 : ℝ) * 2 = 6 by norm_num]
    have hfin : ∫⁻ x, ‖u.val x‖ₑ ^ (6 : ℝ) ∂μ < ⊤ := by
      have hl6 := h6.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) h6.aestronglyMeasurable,
        ENNReal.toReal_ofReal (by norm_num)] at hl6
      by_contra! htop; rw [top_le_iff.mp htop, ENNReal.top_rpow_of_pos (by norm_num)] at hl6
      exact hl6.false
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp)
      ((continuous_polySource (by norm_num : (1 : ℝ) ≤ 3)).comp_aestronglyMeasurable
        h6.aestronglyMeasurable), ENNReal.toReal_ofNat]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hpow.trans_lt hfin).ne
  let w : DNegScale S (1 - 1 / 4) := lpTwoToDNegScale S (by norm_num) (hmem.toLp _)
  have hw_eq (z : DScale S (1 - 1 / 4)) : w z =
      ∫ x in (unitBallOpen 2 : Set (EuclideanSpace ℝ (Fin 2))),
        polySource 3 (u.val x) * z.val x := (lpTwoToDNegScale_apply_eq_setIntegral _ _ _ _).trans
    (integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by
      change (hmem.toLp _) x * z.val x = _; rw [hx]))
  let v' : DScale S (1 - 1 / 4) := ⟨v.val, by rw [h1]; exact v.mem⟩
  have hv'_norm : ‖v'‖ = ‖v‖ := by
    simp only [HilbertBasis.HilbertScale.norm_eq_hilbertScaleNorm, v', h1]
  rw [← Real.norm_eq_abs, ← hw_eq v']
  exact (w.le_opNorm v').trans (hv'_norm ▸ mul_le_mul_of_nonneg_right (hbound u w hw_eq)
    (norm_nonneg v'))

end DisproofLemma41

/-! ### Section 3: Sharp Repaired Lemma 4.1 on $D^\nu(\Omega) \to D^{\nu - 1}(\Omega)$ -/

section RepairedLemma41

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Optimal dual Lebesgue exponent $q = \frac{2d}{d + 2 - 2\nu}$ for $L^q(\Omega) \hookrightarrow
D^{\nu - 1}(\Omega) = D^{-(1 - \nu)}(\Omega)$. -/
def polyDualExp (d : ℕ) (ν : ℝ) : ℝ := 2 * (d : ℝ) / ((d : ℝ) + 2 - 2 * ν)

/-- Definitional unfolding of `polyDualExp`. -/
theorem polyDualExp_def (d : ℕ) (ν : ℝ) :
    polyDualExp d ν = 2 * (d : ℝ) / ((d : ℝ) + 2 - 2 * ν) := polyDualExp.eq_1 d ν

private lemma polyDualExp_gt_one {d : ℕ} (hd : 2 ≤ d) {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) :
    1 < polyDualExp d ν := by
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  rw [polyDualExp_def, one_lt_div (by linarith)]; linarith

private lemma polyDualExp_neg_crit {d : ℕ} {ν : ℝ} :
    2 * (1 - ν) < (d : ℝ) → 2 * (d : ℝ) / ((d : ℝ) + 2 * (1 - ν)) ≤ polyDualExp d ν :=
  fun _ ↦ by rw [polyDualExp_def, show (d : ℝ) + 2 * (1 - ν) = (d : ℝ) + 2 - 2 * ν by ring]

private lemma polySobolev_crit_of_sharp {d : ℕ} {ν p : ℝ}
    (hreg : 2 * ν < (d : ℝ) → p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν) :
    2 * ν < (d : ℝ) → p * polyDualExp d ν ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * ν) := fun hνd ↦ by
  rw [polyDualExp_def, show p * (2 * (d : ℝ) / ((d : ℝ) + 2 - 2 * ν)) =
      (2 * (d : ℝ) * p) / ((d : ℝ) + 2 - 2 * ν) by ring,
    div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [hreg hνd]

private lemma eLpNorm_poly_mul_le {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p q : ℝ}
    (hp1 : 1 < p) (hq1 : 1 < q) {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hg : AEStronglyMeasurable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    eLpNorm (fun x ↦ |f x| ^ (p - 1) * |g x|) (ENNReal.ofReal q)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
      (eLpNorm f (ENNReal.ofReal (p * q))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) ^ (p - 1) *
        eLpNorm g (ENNReal.ofReal (p * q))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hp_pos : 0 < p := zero_lt_one.trans hp1; have hq_pos : 0 < q := zero_lt_one.trans hq1
  have hr_pos : 0 < p * q := mul_pos hp_pos hq_pos; have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hmeas : AEStronglyMeasurable (fun x ↦ |f x| ^ (p - 1) * |g x|) μ :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hp_sub.le).comp_aestronglyMeasurable hf).mul
      (continuous_abs.comp_aestronglyMeasurable hg)
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    ((Real.holderConjugate_iff_eq_conjExponent hp1).mpr rfl).symm
    (f := fun x ↦ ‖f x‖ₑ ^ ((p - 1) * q)) (g := fun x ↦ ‖g x‖ₑ ^ q)
    (hf.eNorm.pow_const _) (hg.eNorm.pow_const _)
  simp_rw [← ENNReal.rpow_mul, show ((p - 1) * q) * (p / (p - 1)) = p * q by
    field_simp [hp_sub.ne'], mul_comm q p] at hhold
  have hrpow := ENNReal.rpow_le_rpow hhold (show (0 : ℝ) ≤ 1 / q by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (1 / (p / (p - 1))) * (1 / q) = (1 / (p * q)) * (p - 1) by
      field_simp [hp_sub.ne', hp_pos.ne', hq_pos.ne'],
    show (1 / p) * (1 / q) = 1 / (p * q) by ring, ENNReal.rpow_mul,
    ← ENNReal.toReal_ofReal hr_pos.le,
    ← eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
      ENNReal.ofReal_ne_top hf,
    ← eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr_pos).ne'
      ENNReal.ofReal_ne_top hg] at hrpow
  refine le_trans (le_of_eq ?_) hrpow
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hq_pos.le]
  congr 1; refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_sub.le, ← Real.eNorm_eq_ofReal_abs,
    ← Real.eNorm_eq_ofReal_abs, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul]; rfl

private lemma eLpNorm_polySource_sub_le (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d)
    {ν p : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hp1 : 1 < p)
    (hreg : 2 * ν < (d : ℝ) → p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : DScale S ν,
      eLpNorm (fun x ↦ polySource p (u.val x) - polySource p (v.val x))
          (ENNReal.ofReal (polyDualExp d ν))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
        ENNReal.ofReal (C * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖u - v‖) := by
  let q : ℝ := polyDualExp d ν; have hq1 : 1 < q := polyDualExp_gt_one hd hν0 hν1
  have hr1 : 1 ≤ p * q := (one_lt_mul hp1.le hq1).le
  have _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq1.le⟩
  have _ : Fact (1 ≤ ENNReal.ofReal (p * q)) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr1⟩
  let emb := dScaleToLpQCLM S hΩ_bdd hν0.le hr1 (polySobolev_crit_of_sharp hreg)
  let K : ℝ := ‖emb‖ + 1; have hK_pos : 0 < K := by positivity
  refine ⟨p * K ^ p, by positivity, fun u v ↦ ?_⟩
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hw_ae := ((continuous_polySource hp1.le).comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable (u.val : Lp ℝ 2 μ))).sub
    ((continuous_polySource hp1.le).comp_aestronglyMeasurable (Lp.aestronglyMeasurable v.val))
  have hpt : ∀ᵐ x ∂μ, ‖polySource p (u.val x) - polySource p (v.val x)‖ ≤
      p * (|u.val x| ^ (p - 1) * |(u - v).val x| + |v.val x| ^ (p - 1) * |(u - v).val x|) := by
    filter_upwards [Lp.coeFn_sub u.val v.val] with x hx
    rw [Real.norm_eq_abs, HilbertBasis.HilbertScale.val_sub, hx, Pi.sub_apply]
    exact (abs_polySource_sub_le hp1 _ _).trans_eq (by ring)
  have hbd (y : DScale S ν) : eLpNorm (y.val : EuclideanSpace ℝ (Fin d) → ℝ)
      (ENNReal.ofReal (p * q)) μ ≤ ENNReal.ofReal (K * ‖y‖) := by
    rw [← eLpNorm_congr_ae (dScaleToLpQCLM_ae S hΩ_bdd hν0.le hr1
        (polySobolev_crit_of_sharp hreg) y),
      ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (emb y)), ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal ((emb.le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg emb]) (norm_nonneg y)))
  have hterm (z : DScale S ν) :
      eLpNorm (fun x ↦ |z.val x| ^ (p - 1) * |(u - v).val x|) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (K ^ p * ‖z‖ ^ (p - 1) * ‖u - v‖) := by
    refine (eLpNorm_poly_mul_le hp1 hq1 (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _)).trans ((mul_le_mul' (ENNReal.rpow_le_rpow (hbd z)
        (sub_nonneg.mpr hp1.le)) (hbd (u - v))).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hp1.le),
      ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hK_pos.le (norm_nonneg z),
      show K ^ (p - 1) * ‖z‖ ^ (p - 1) * (K * ‖u - v‖) =
        (K ^ (p - 1) * K) * ‖z‖ ^ (p - 1) * ‖u - v‖ by ring,
      ← Real.rpow_add_one hK_pos.ne', sub_add_cancel]
  have hsmul := eLpNorm_const_smul (p : ℝ) ((fun x ↦ |u.val x| ^ (p - 1) * |(u - v).val x|) +
    (fun x ↦ |v.val x| ^ (p - 1) * |(u - v).val x|)) (ENNReal.ofReal q) μ
  rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (zero_lt_one.trans hp1)] at hsmul
  refine ((eLpNorm_mono_ae_real hw_ae hpt).trans hsmul.le).trans ?_
  refine (mul_le_mul_of_nonneg_left ((eLpNorm_add_le Fact.out).trans
    (add_le_add (hterm u) (hterm v))) (by positivity)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private lemma memLp_polySource (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d)
    {ν p : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hp1 : 1 < p)
    (hreg : 2 * ν < (d : ℝ) → p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν) (u : DScale S ν) :
    MemLp (fun x ↦ polySource p (u.val x)) (ENNReal.ofReal (polyDualExp d ν))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  obtain ⟨_, _, hbd⟩ := eLpNorm_polySource_sub_le S hΩ_bdd hd hν0 hν1 hp1 hreg
  have hzero : (fun x ↦ polySource p (u.val x) - polySource p ((0 : DScale S ν).val x)) =ᵐ[μ]
      fun x ↦ polySource p (u.val x) := (Lp.coeFn_zero ℝ 2 μ).mono fun x hx ↦ by
    change polySource p (u.val x) - polySource p ((0 : Lp ℝ 2 μ) x) = _
    rw [hx, Pi.zero_apply, polySource_zero, sub_zero]
  rw [MemLp, ← eLpNorm_congr_ae hzero]; exact lt_of_le_of_lt (hbd u 0) ENNReal.ofReal_lt_top

/-- Lift of the polynomial Nemytskii nonlinearity $H(u) = |u|^{p - 1} u$ into
$D^{\nu - 1}(\Omega) = D^{-(1 - \nu)}(\Omega)$ for $d \ge 2$, $0 < \nu \le 1$, $p > 1$, and
$p(d - 2\nu) \le d + 2 - 2\nu$ whenever $2\nu < d$. -/
def polySourceDNeg (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d)
    {ν p : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hp1 : 1 < p)
    (hreg : 2 * ν < (d : ℝ) → p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν)
    (u : DScale S ν) : DNegScale S (1 - ν) :=
  have hq1 : 1 < polyDualExp d ν := polyDualExp_gt_one hd hν0 hν1
  have _ : Fact (1 ≤ ENNReal.ofReal (polyDualExp d ν)) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hq1.le⟩
  lpToDNegScale S hΩ_bdd (sub_nonneg.mpr hν1) hq1 polyDualExp_neg_crit
    ((memLp_polySource S hΩ_bdd hd hν0 hν1 hp1 hreg u).toLp _)

section PolyDNegAPI

variable (S : DirichletSpectrum Ω) (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (hd : 2 ≤ d) {ν p : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hp1 : 1 < p)
  (hreg : 2 * ν < (d : ℝ) → p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν)

/-- Integral pairing formula for `polySourceDNeg`:
`polySourceDNeg ... u w = ∫ x in Ω, polySource p (u.val x) * w.val x`. -/
theorem polySourceDNeg_apply (u : DScale S ν) (w : DScale S (1 - ν)) :
    polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg u w =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), polySource p (u.val x) * w.val x := by
  rw [polySourceDNeg.eq_1, lpToDNegScale_apply_eq_setIntegral]
  exact integral_congr_ae ((memLp_polySource S hΩ_bdd hd hν0 hν1 hp1 hreg u).coeFn_toLp.mono
    fun x hx ↦ by dsimp only; rw [hx])

/-- `polySourceDNeg` vanishes at zero. -/
@[simp]
theorem polySourceDNeg_zero : polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg 0 = 0 := by
  ext w; rw [polySourceDNeg_apply, zero_apply]
  refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ))
    ((Lp.coeFn_zero ℝ 2 (volume.restrict _)).mono fun x hx ↦ ?_)).trans (by simp)
  dsimp only
  rw [HilbertBasis.HilbertScale.val_zero, hx, Pi.zero_apply, polySource_zero, zero_mul]

/-- **Sharp Repaired Lemma 4.1**: for $d \ge 2$, $0 < \nu \le 1$, $p > 1$, and
$p(d - 2\nu) \le d + 2 - 2\nu$ whenever $2\nu < d$ (including both the subcritical repaired regime
and the critical 2D case $d = 2, \nu = 1$ for all $p > 1$), there exists $\mathscr{C}_2 > 0$ such
that $\|H(u) - H(v)\|_{D^{\nu - 1}(\Omega)} \le \mathscr{C}_2
(\|u\|_{D^\nu(\Omega)}^{p - 1} + \|v\|_{D^\nu(\Omega)}^{p - 1}) \|u - v\|_{D^\nu(\Omega)}$
for all $u, v \in D^\nu(\Omega)$. -/
theorem lemma4_1_polynomial_lipschitz_sharp :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u v : DScale S ν,
      ‖polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg u -
          polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg v‖ ≤
        C₂ * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖u - v‖ := by
  let q : ℝ := polyDualExp d ν; have hq1 : 1 < q := polyDualExp_gt_one hd hν0 hν1
  have _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq1.le⟩
  obtain ⟨C_neg, hC_neg_pos, hneg_bd⟩ :=
    norm_lpToDNegScale_le S hΩ_bdd (sub_nonneg.mpr hν1) hq1 polyDualExp_neg_crit
  obtain ⟨C_lp, hC_lp_pos, hlp_bd⟩ := eLpNorm_polySource_sub_le S hΩ_bdd hd hν0 hν1 hp1 hreg
  refine ⟨C_neg * C_lp, mul_pos hC_neg_pos hC_lp_pos, fun u v ↦ ?_⟩
  let mem := memLp_polySource S hΩ_bdd hd hν0 hν1 hp1 hreg
  let fu := (mem u).toLp _; let fv := (mem v).toLp _
  have h2 : ‖fu - fv‖ ≤ C_lp * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖u - v‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (by
      filter_upwards [Lp.coeFn_sub fu fv, (mem u).coeFn_toLp, (mem v).coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3])]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlp_bd u v)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  rw [show polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg u -
      polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg v =
    lpToDNegScale S hΩ_bdd (sub_nonneg.mpr hν1) hq1 polyDualExp_neg_crit (fu - fv) by
      rw [map_sub, polySourceDNeg.eq_1, polySourceDNeg.eq_1]]
  exact ((hneg_bd (fu - fv)).trans
    (mul_le_mul_of_nonneg_left h2 hC_neg_pos.le)).trans_eq (by ring)

/-- Continuity of `polySourceDNeg` from $D^\nu(\Omega)$ to $D^{\nu - 1}(\Omega)$. -/
theorem continuous_polySourceDNeg :
    Continuous (polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg) := by
  obtain ⟨C₂, _, hbd⟩ := lemma4_1_polynomial_lipschitz_sharp S hΩ_bdd hd hν0 hν1 hp1 hreg
  refine continuous_iff_continuousAt.mpr fun u₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa only [sub_self, norm_zero, mul_zero] using ((by fun_prop : Continuous
      (fun u : DScale S ν ↦ C₂ * ((‖u₀‖ + 1) ^ (p - 1) + ‖u₀‖ ^ (p - 1)) *
        ‖u - u₀‖)).continuousAt (x := u₀)).tendsto)
  filter_upwards [Metric.ball_mem_nhds u₀ one_pos] with u hu
  have hu_le : ‖u‖ ≤ ‖u₀‖ + 1 := by
    linarith [norm_add_le (u - u₀) u₀, show ‖(u - u₀) + u₀‖ = ‖u‖ by rw [sub_add_cancel],
      dist_eq_norm u u₀ ▸ Metric.mem_ball.mp hu]
  exact (hbd u u₀).trans (by gcongr)

end PolyDNegAPI

private lemma norm_polySourceDNeg_le_of_lip {S : DirichletSpectrum Ω}
    {hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))} {hd : 2 ≤ d}
    {ν p C₂ : ℝ} {hν0 : 0 < ν} {hν1 : ν ≤ 1} (hp1 : 1 < p)
    {hreg : 2 * ν < (d : ℝ) → p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν}
    (hlip : ∀ u v : DScale S ν, ‖polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg u -
        polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg v‖ ≤
      C₂ * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖u - v‖)
    (u : DScale S ν) : ‖polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg u‖ ≤ C₂ * ‖u‖ ^ p := by
  have h0 := hlip u 0
  rw [polySourceDNeg_zero, sub_zero, sub_zero, norm_zero,
    Real.zero_rpow (sub_pos.mpr hp1).ne', add_zero, mul_assoc] at h0
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hup
  · simpa [← hu0, Real.zero_rpow (sub_pos.mpr hp1).ne',
      Real.zero_rpow (zero_lt_one.trans hp1).ne'] using h0
  · exact h0.trans_eq (by rw [← Real.rpow_add_one hup.ne', sub_add_cancel])

/-- Implication from the paper's repaired lower bound on $\nu$ to the sharp asymmetric Hölder
condition $p(d - 2\nu) \le d + 2 - 2\nu$. -/
theorem poly_sharp_of_repaired_nu_ge {d : ℕ} {ν p : ℝ} (hp2 : 2 < p) (hνd : 2 * ν < (d : ℝ))
    (hrep : ((d : ℝ) + 2 - 2 * (p - 1) * (d : ℝ)) / (2 - 4 * (p - 1)) ≤ ν) :
    p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν := by
  rw [show ((d : ℝ) + 2 - 2 * (p - 1) * (d : ℝ)) / (2 - 4 * (p - 1)) =
      ((2 * p - 3) * (d : ℝ) - 2) / (2 * (2 * p - 3)) by
        rw [div_eq_div_iff (by linarith) (by linarith)]; ring, div_le_iff₀ (by linarith)] at hrep
  have hprod : (2 * p - 3) * ((d : ℝ) - 2 * ν) ≤ 2 := by linarith
  linarith [le_trans (le_mul_of_one_le_left (sub_nonneg.mpr hνd.le) (by linarith : 1 ≤ 2 * p - 3))
    hprod, show 2 * (p * ((d : ℝ) - 2 * ν)) =
      (2 * p - 3) * ((d : ℝ) - 2 * ν) + 3 * ((d : ℝ) - 2 * ν) by ring]

/-- **Repaired Lemma 4.1** (`main.tex:834-842` with the corrected lower bound on $\nu$): for
$d \ge 2$, $p > 2$, $0 < \nu \le 1$, $2\nu < d$, and
$\frac{d + 2 - 2(p - 1) d}{2 - 4(p - 1)} \le \nu$, the polynomial Nemytskii map $H$ is locally
Lipschitz from $D^\nu(\Omega)$ to $D^{\nu - 1}(\Omega)$. -/
theorem lemma4_1_polynomial_lipschitz_repaired (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d)
    {ν p : ℝ} (hp2 : 2 < p) (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hνd : 2 * ν < (d : ℝ))
    (hrep : ((d : ℝ) + 2 - 2 * (p - 1) * (d : ℝ)) / (2 - 4 * (p - 1)) ≤ ν) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u v : DScale S ν,
      ‖polySourceDNeg S hΩ_bdd hd hν0 hν1 (by linarith)
            (fun _ ↦ poly_sharp_of_repaired_nu_ge hp2 hνd hrep) u -
          polySourceDNeg S hΩ_bdd hd hν0 hν1 (by linarith)
            (fun _ ↦ poly_sharp_of_repaired_nu_ge hp2 hνd hrep) v‖ ≤
        C₂ * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖u - v‖ :=
  lemma4_1_polynomial_lipschitz_sharp S hΩ_bdd hd hν0 hν1 (by linarith)
    (fun _ ↦ poly_sharp_of_repaired_nu_ge hp2 hνd hrep)

end RepairedLemma41

/-!
### Section 4: Weighted Space $\mathbb{X}(\sigma, M, \nu)$ and Disproof of Def. 4.2 / Rem. 4.1
-/

section WeightedSpaceX

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Repaired weighted ball $\mathbb{X}(\sigma, M, \nu)$ on $[0, T]$ (closed inequality $\le M$):
curves $w \in C([0, T]; D^\nu(\Omega))$ with $w(0) = u_0$ and
$t^\sigma \|w(t)\|_{D^\nu(\Omega)} \le M$ for all $t \in (0, T]$. -/
def WeightedSpaceX (S : DirichletSpectrum Ω) (T σ M : ℝ) {ν : ℝ} (u₀ : DScale S ν) :
    Set (ℝ → DScale S ν) :=
  {w | ContinuousOn w (Set.Icc 0 T) ∧ w 0 = u₀ ∧ ∀ t ∈ Set.Ioc (0 : ℝ) T, t ^ σ * ‖w t‖ ≤ M}

/-- Membership unfolding for `WeightedSpaceX`. -/
theorem mem_weightedSpaceX_iff (S : DirichletSpectrum Ω) (T σ M : ℝ) {ν : ℝ}
    (u₀ : DScale S ν) (w : ℝ → DScale S ν) :
    w ∈ WeightedSpaceX S T σ M u₀ ↔
      ContinuousOn w (Set.Icc 0 T) ∧ w 0 = u₀ ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) T, t ^ σ * ‖w t‖ ≤ M := by
  rw [WeightedSpaceX.eq_1]; rfl

/-- Continuity on `[0, T]` of elements of `WeightedSpaceX`. -/
theorem WeightedSpaceX.continuousOn {S : DirichletSpectrum Ω} {T σ M ν : ℝ} {u₀ : DScale S ν}
    {w : ℝ → DScale S ν} (hw : w ∈ WeightedSpaceX S T σ M u₀) : ContinuousOn w (Set.Icc 0 T) :=
  ((mem_weightedSpaceX_iff S T σ M u₀ w).mp hw).1

/-- Initial value at `0` for elements of `WeightedSpaceX`. -/
theorem WeightedSpaceX.at_zero {S : DirichletSpectrum Ω} {T σ M ν : ℝ} {u₀ : DScale S ν}
    {w : ℝ → DScale S ν} (hw : w ∈ WeightedSpaceX S T σ M u₀) : w 0 = u₀ :=
  ((mem_weightedSpaceX_iff S T σ M u₀ w).mp hw).2.1

/-- Pointwise weighted bound on `(0, T]` for elements of `WeightedSpaceX`. -/
theorem WeightedSpaceX.weighted_bound {S : DirichletSpectrum Ω} {T σ M ν : ℝ} {u₀ : DScale S ν}
    {w : ℝ → DScale S ν} (hw : w ∈ WeightedSpaceX S T σ M u₀) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) T) : t ^ σ * ‖w t‖ ≤ M :=
  ((mem_weightedSpaceX_iff S T σ M u₀ w).mp hw).2.2 t ht

/-- Literal Definition 4.2 (`main.tex:862`) with strict inequality `< M`. -/
def IsStrictWeightedSpaceX (S : DirichletSpectrum Ω) (T σ M : ℝ) {ν : ℝ} (u₀ : DScale S ν)
    (w : ℝ → DScale S ν) : Prop :=
  ContinuousOn w (Set.Icc 0 T) ∧ w 0 = u₀ ∧
    sSup ((fun t : ℝ ↦ t ^ σ * ‖w t‖) '' Set.Ioc 0 T) < M

/-- Definitional unfolding of `IsStrictWeightedSpaceX`. -/
theorem isStrictWeightedSpaceX_def (S : DirichletSpectrum Ω) (T σ M : ℝ) {ν : ℝ}
    (u₀ : DScale S ν) (w : ℝ → DScale S ν) :
    IsStrictWeightedSpaceX S T σ M u₀ w ↔
      ContinuousOn w (Set.Icc 0 T) ∧ w 0 = u₀ ∧
        sSup ((fun t : ℝ ↦ t ^ σ * ‖w t‖) '' Set.Ioc 0 T) < M := by
  rw [IsStrictWeightedSpaceX.eq_1]

/-- **Disproof of literal Definition 4.2 and Remark 4.1** (`main.tex:859-870`):
for any $T, \sigma, M > 0$,
1. at $u_0 = 0$, `IsStrictWeightedSpaceX` is not closed under uniform convergence on $[0, T]$,
   hence is not a Banach space;
2. for any $u_0 \ne 0$, neither `IsStrictWeightedSpaceX` nor `WeightedSpaceX` contains `0`, so
   neither is a vector subspace of $C([0, T]; D^\nu(\Omega))$. -/
theorem disproof_def4_2_not_banach (S : DirichletSpectrum Ω) {T σ M ν : ℝ} (hT : 0 < T)
    (hσ : 0 < σ) (hM : 0 < M) :
    (∃ (wₙ : ℕ → ℝ → DScale S ν) (w : ℝ → DScale S ν),
      (∀ n, IsStrictWeightedSpaceX S T σ M (0 : DScale S ν) (wₙ n)) ∧
      TendstoUniformlyOn wₙ w atTop (Set.Icc 0 T) ∧
      ¬ IsStrictWeightedSpaceX S T σ M (0 : DScale S ν) w) ∧
    (∀ u₀ : DScale S ν, u₀ ≠ 0 →
      ¬ IsStrictWeightedSpaceX S T σ M u₀ 0 ∧
      (0 : ℝ → DScale S ν) ∉ WeightedSpaceX S T σ M u₀) := by
  refine ⟨?_, fun u₀ hu₀ ↦ ⟨fun h ↦ hu₀ ((isStrictWeightedSpaceX_def S T σ M u₀ 0).mp h).2.1.symm,
    fun h ↦ hu₀ ((mem_weightedSpaceX_iff S T σ M u₀ 0).mp h).2.1.symm⟩⟩
  let c : ℝ := M / T ^ (σ + 1); have hc_pos : 0 < c := div_pos hM (Real.rpow_pos_of_pos hT _)
  let w : ℝ → DScale S ν := fun t ↦ (c * t) • dScaleONB S ν 0
  let wₙ : ℕ → ℝ → DScale S ν := fun n t ↦ (1 - 1 / ((n : ℝ) + 2)) • w t
  have hw_norm {t : ℝ} (ht : 0 ≤ t) : ‖w t‖ = c * t := by
    simp [w, norm_smul, Real.norm_of_nonneg (mul_nonneg hc_pos.le ht), norm_dScaleONB]
  have hw_eq {t : ℝ} (ht : 0 < t) : t ^ σ * ‖w t‖ = c * t ^ (σ + 1) := by
    rw [hw_norm ht.le, mul_left_comm, ← Real.rpow_add_one ht.ne']
  have hw_bd {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) T) : t ^ σ * ‖w t‖ ≤ M := by
    rw [hw_eq ht.1]; exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2
      (by positivity)) hc_pos.le).trans_eq (div_mul_cancel₀ M (Real.rpow_pos_of_pos hT _).ne')
  refine ⟨wₙ, w, fun n ↦ (isStrictWeightedSpaceX_def _ _ _ _ _ _).mpr ?_, ?_, fun hw ↦ ?_⟩
  · have hn2 : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) := sub_nonneg.mpr (div_le_one_of_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
    have hsup : sSup ((fun t : ℝ ↦ t ^ σ * ‖wₙ n t‖) '' Set.Ioc 0 T) ≤
        (1 - 1 / ((n : ℝ) + 2)) * M := csSup_le ⟨_, ⟨T, ⟨hT, le_rfl⟩, rfl⟩⟩ (by
      rintro _ ⟨t, ht, rfl⟩; dsimp only
      rw [show wₙ n t = (1 - 1 / ((n : ℝ) + 2)) • w t from rfl, norm_smul,
        Real.norm_of_nonneg hn2, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hw_bd ht) hn2)
    exact ⟨(by fun_prop : Continuous (wₙ n)).continuousOn, by simp [wₙ, w],
      hsup.trans_lt (by nlinarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])⟩
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (show Tendsto
        (fun n : ℕ ↦ (1 / ((n : ℝ) + 2)) * (c * T)) atTop (𝓝 0) by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two,
        zero_mul] using ((tendsto_one_div_add_atTop_nhds_zero_nat).comp
          (tendsto_add_atTop_nat 1)).mul_const (c * T)) ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ lt_of_le_of_lt ?_ (by
      have h := hN n hn; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h)⟩
    rw [dist_eq_norm, show w t - wₙ n t = (1 / ((n : ℝ) + 2)) • w t by
      dsimp only [wₙ]; rw [sub_smul, one_smul]; abel, norm_smul,
      Real.norm_of_nonneg (by positivity), hw_norm ht.1]; gcongr; exact ht.2
  · have hT_eq : T ^ σ * ‖w T‖ = M := by
      rw [hw_eq hT]; exact div_mul_cancel₀ M (Real.rpow_pos_of_pos hT (σ + 1)).ne'
    have hle_sup : T ^ σ * ‖w T‖ ≤ sSup ((fun t : ℝ ↦ t ^ σ * ‖w t‖) '' Set.Ioc 0 T) :=
      le_csSup ⟨M, by rintro _ ⟨t, ht, rfl⟩; exact hw_bd ht⟩ ⟨T, ⟨hT, le_rfl⟩, rfl⟩
    linarith [((isStrictWeightedSpaceX_def _ _ _ _ _ _).mp hw).2.2, hT_eq]

end WeightedSpaceX

/-! ### Section 5: Theorem 4.3 — Global Well-Posedness for the Polynomial Source -/

section Theorem44

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma integrableOn_sub_rpow_norm_mul {E : Type*} [NormedAddCommGroup E]
    {α T t B : ℝ} (hα0 : 0 < α) (ht0 : 0 ≤ t) (htT : t ≤ T) {g : ℝ → E}
    (hm : AEStronglyMeasurable g (volume.restrict (Set.Icc 0 T)))
    (hB : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖g τ‖ ≤ B) :
    IntegrableOn (fun τ ↦ (t - τ) ^ (α - 1) * ‖g τ‖) (Set.Ioo 0 t) := by
  have hrp : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (α - 1)) (Set.Ioo 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0).mp (by
      simpa only [sub_sub_cancel] using (intervalIntegral.intervalIntegrable_rpow'
        (a := t - 0) (b := t - t) (by linarith : -1 < α - 1)).comp_sub_left t)
  refine (hrp.const_mul B).mono' (hrp.1.mul (hm.norm.mono_measure (Measure.restrict_mono
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right htT)) le_rfl)))
    ((ae_restrict_mem measurableSet_Ioo).mono fun τ hτ ↦ ?_)
  have hr := Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) (α - 1)
  rw [Real.norm_of_nonneg (mul_nonneg hr (norm_nonneg _)), mul_comm]
  exact mul_le_mul_of_nonneg_right (hB τ ⟨hτ.1.le, hτ.2.le.trans htT⟩) hr

private lemma integral_sub_rpow_mul_rpow_gen {α β t : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β)
    (ht : 0 < t) :
    IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (α - 1) * τ ^ (β - 1)) volume 0 t ∧
    ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * τ ^ (β - 1) =
      t ^ (α + β - 1) * ProbabilityTheory.beta β α := by
  refine ⟨(TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (p := 0) (q := t)
      (α := β - 1) (β := α - 1) (by linarith) (by linarith)).congr fun τ hτ ↦ ?_, ?_⟩
  · rw [uIoc_of_le ht.le] at hτ
    rw [sub_zero, abs_of_pos hτ.1, abs_of_nonpos (sub_nonpos.mpr hτ.2), neg_sub, mul_comm]
  · have hcomp := intervalIntegral.integral_comp_mul_right
      (fun s : ℝ ↦ s ^ (β - 1) * (1 - s) ^ (α - 1)) (a := 0) (b := t) (c := t⁻¹)
      (inv_ne_zero ht.ne')
    rw [zero_mul, mul_inv_cancel₀ ht.ne', inv_inv, smul_eq_mul,
      TauCeti.integral_rpow_mul_one_sub_rpow hβ0 hα0] at hcomp
    calc ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * τ ^ (β - 1)
        = t ^ (α + β - 2) * ∫ τ in (0 : ℝ)..t, (τ * t⁻¹) ^ (β - 1) * (1 - τ * t⁻¹) ^ (α - 1) := by
          rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht.le,
            intervalIntegral.integral_of_le ht.le]
          refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
          rw [Real.mul_rpow hτ.1.le (inv_nonneg.mpr ht.le),
            show 1 - τ * t⁻¹ = (t - τ) * t⁻¹ by field_simp [ht.ne'],
            Real.mul_rpow (sub_nonneg.mpr hτ.2) (inv_nonneg.mpr ht.le)]
          simp_rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_sub]
          rw [show t ^ (α + β - 2) * (τ ^ (β - 1) * t ^ (1 - β) *
              ((t - τ) ^ (α - 1) * t ^ (1 - α))) = (t ^ (α + β - 2) *
              (t ^ (1 - β) * t ^ (1 - α))) * ((t - τ) ^ (α - 1) * τ ^ (β - 1)) by ring,
            ← Real.rpow_add ht, ← Real.rpow_add ht,
            show α + β - 2 + (1 - β + (1 - α)) = 0 by ring, Real.rpow_zero, one_mul]
      _ = t ^ (α + β - 1) * ProbabilityTheory.beta β α := by
          rw [hcomp, ← mul_assoc, ← Real.rpow_add_one ht.ne',
            show α + β - 2 + 1 = α + β - 1 by ring]

private lemma norm_duhamelOpR_sub_rpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) {ν μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) (hsum : ν + μ ≤ 2)
    {T B₁ B₂ t β K : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (hβ0 : 0 < β) {g₁ g₂ : ℝ → DNegScale S μ}
    (hm₁ : AEStronglyMeasurable g₁ (volume.restrict (Set.Icc 0 T)))
    (hB₁ : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖g₁ τ‖ ≤ B₁)
    (hm₂ : AEStronglyMeasurable g₂ (volume.restrict (Set.Icc 0 T)))
    (hB₂ : ∀ τ ∈ Set.Icc (0 : ℝ) T, ‖g₂ τ‖ ≤ B₂)
    (hdiff : ∀ τ ∈ Set.Ioo (0 : ℝ) t, ‖g₁ τ - g₂ τ‖ ≤ K * τ ^ (β - 1)) :
    ‖duhamelOpR hα0 hα1 S hν hμ hsum g₁ t - duhamelOpR hα0 hα1 S hν hμ hsum g₂ t‖ ≤
      opRBound α * K * ProbabilityTheory.beta β α * t ^ (α + β - 1) := by
  obtain ⟨hii, heq⟩ := integral_sub_rpow_mul_rpow_gen hα0 hβ0 ht0
  have hint : ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * ‖g₁ τ - g₂ τ‖ ≤
      K * (t ^ (α + β - 1) * ProbabilityTheory.beta β α) := by
    rw [intervalIntegral.integral_of_le ht0.le, integral_Ioc_eq_integral_Ioo]
    refine (setIntegral_mono_on (integrableOn_sub_rpow_norm_mul hα0 ht0.le htT (hm₁.sub hm₂)
        fun τ hτ ↦ (norm_sub_le _ _).trans (add_le_add (hB₁ τ hτ) (hB₂ τ hτ)))
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp hii).const_mul K)
      measurableSet_Ioo fun τ hτ ↦ (mul_le_mul_of_nonneg_left (hdiff τ hτ)
        (Real.rpow_nonneg (sub_nonneg.mpr hτ.2.le) (α - 1))).trans_eq (by ring)).trans_eq ?_
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht0.le, heq]
  exact ((norm_duhamelOpR_sub_le hα0 hα1 S hν hμ hsum ht0.le htT hm₁ hB₁ hm₂ hB₂).trans
    (mul_le_mul_of_nonneg_left hint (opRBound_pos α).le)).trans_eq (by ring)

private lemma polySourceDNeg_cont_bounded {S : DirichletSpectrum Ω}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d)
    {ν p : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hp1 : 1 < p)
    (hreg : 2 * ν < (d : ℝ) → p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν)
    {T : ℝ} {w : ℝ → DScale S ν} (hw : ContinuousOn w (Set.Icc 0 T)) :
    AEStronglyMeasurable (fun τ ↦ polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg (w τ))
      (volume.restrict (Set.Icc 0 T)) ∧
    ∃ B : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) T,
      ‖polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg (w τ)‖ ≤ B :=
  let hc := (continuous_polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg).comp_continuousOn hw
  let ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hc.norm
  ⟨hc.aestronglyMeasurable measurableSet_Icc, B, fun τ hτ ↦ hB ⟨τ, hτ, rfl⟩⟩

/-- Mild solution predicate on `[0, T]` for the time-fractional Sobolev–Galpern equation with
polynomial source $H(u) = |u|^{p - 1} u$. -/
def IsPolyMildSolution {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d) {ν p : ℝ} (hν0 : 0 < ν)
    (hν1 : ν ≤ 1) (hp1 : 1 < p)
    (hreg : 2 * ν < (d : ℝ) → p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν)
    (T : ℝ) (u₀ : DScale S ν) (u : ℝ → DScale S ν) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
    u t = opS hα0 hα1 S hν0.le t u₀ + duhamelOpR hα0 hα1 S hν0.le (sub_nonneg.mpr hν1)
      (by linarith) (fun τ ↦ polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg (u τ)) t

/-- Definitional unfolding of `IsPolyMildSolution`. -/
theorem isPolyMildSolution_def {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d) {ν p : ℝ} (hν0 : 0 < ν)
    (hν1 : ν ≤ 1) (hp1 : 1 < p)
    (hreg : 2 * ν < (d : ℝ) → p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν)
    (T : ℝ) (u₀ : DScale S ν) (u : ℝ → DScale S ν) :
    IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg T u₀ u ↔
      ContinuousOn u (Set.Icc 0 T) ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
        u t = opS hα0 hα1 S hν0.le t u₀ + duhamelOpR hα0 hα1 S hν0.le (sub_nonneg.mpr hν1)
          (by linarith) (fun τ ↦ polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg (u τ)) t := by
  rw [IsPolyMildSolution.eq_1]

section PolyMildDot

variable {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1} {S : DirichletSpectrum Ω}
  {hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))} {hd : 2 ≤ d} {ν p : ℝ}
  {hν0 : 0 < ν} {hν1 : ν ≤ 1} {hp1 : 1 < p}
  {hreg : 2 * ν < (d : ℝ) → p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν}

/-- Continuity on `[0, T]` of any polynomial mild solution. -/
theorem IsPolyMildSolution.continuousOn {T : ℝ} {u₀ : DScale S ν} {u : ℝ → DScale S ν}
    (hu : IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg T u₀ u) :
    ContinuousOn u (Set.Icc 0 T) := ((isPolyMildSolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hu).1

/-- Mild integral equation satisfied on `[0, T]` by any polynomial mild solution. -/
theorem IsPolyMildSolution.mild_eq {T : ℝ} {u₀ : DScale S ν} {u : ℝ → DScale S ν}
    (hu : IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg T u₀ u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    u t = opS hα0 hα1 S hν0.le t u₀ + duhamelOpR hα0 hα1 S hν0.le (sub_nonneg.mpr hν1)
      (by linarith) (fun τ ↦ polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg (u τ)) t :=
  ((isPolyMildSolution_def _ _ _ _ _ _ _ _ _ _ _ _).mp hu).2 t ht

/-- Initial condition `u 0 = u₀` for any polynomial mild solution on `[0, T]` with `0 ≤ T`. -/
theorem IsPolyMildSolution.at_zero {T : ℝ} (hT : 0 ≤ T) {u₀ : DScale S ν} {u : ℝ → DScale S ν}
    (hu : IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg T u₀ u) : u 0 = u₀ := by
  simpa only [opS_zero, ContinuousLinearMap.id_apply, duhamelOpR_zero, add_zero] using
    hu.mild_eq ⟨le_rfl, hT⟩

/-- Restriction of a polynomial mild solution from `[0, T₂]` to `[0, T₁]` for `T₁ ≤ T₂`. -/
theorem IsPolyMildSolution.mono {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) {u₀ : DScale S ν} {u : ℝ → DScale S ν}
    (hu : IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg T₂ u₀ u) :
    IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg T₁ u₀ u :=
  (isPolyMildSolution_def _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨hu.continuousOn.mono (Icc_subset_Icc_right hT),
      fun _ ht ↦ hu.mild_eq (Icc_subset_Icc_right hT ht)⟩

end PolyMildDot

/-- Picard iteration sequence for the polynomial source problem (`n = 0` corresponds to
$w_1(t) = \mathscr{S}(t) u_0$). -/
def polyPicard {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d) {ν p : ℝ} (hν0 : 0 < ν)
    (hν1 : ν ≤ 1) (hp1 : 1 < p)
    (hreg : 2 * ν < (d : ℝ) → p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν)
    (u₀ : DScale S ν) : ℕ → ℝ → DScale S ν
  | 0, t => opS hα0 hα1 S hν0.le t u₀
  | n + 1, t => opS hα0 hα1 S hν0.le t u₀ +
      duhamelOpR hα0 hα1 S hν0.le (sub_nonneg.mpr hν1) (by linarith)
        (fun τ ↦ polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg
          (polyPicard hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg u₀ n τ)) t

section PolyPicardUniq

variable {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
  (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd : 2 ≤ d) {ν p : ℝ} (hν0 : 0 < ν)
  (hν1 : ν ≤ 1) (hp1 : 1 < p)
  (hreg : 2 * ν < (d : ℝ) → p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν)

@[simp]
theorem polyPicard_zero_iter (u₀ : DScale S ν) (t : ℝ) :
    polyPicard hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg u₀ 0 t = opS hα0 hα1 S hν0.le t u₀ :=
  polyPicard.eq_1 _ _ _ _ _ _ _ _ _ _ _

theorem polyPicard_succ (u₀ : DScale S ν) (n : ℕ) (t : ℝ) :
    polyPicard hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg u₀ (n + 1) t =
      opS hα0 hα1 S hν0.le t u₀ + duhamelOpR hα0 hα1 S hν0.le (sub_nonneg.mpr hν1) (by linarith)
        (fun τ ↦ polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg
          (polyPicard hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg u₀ n τ)) t :=
  polyPicard.eq_2 _ _ _ _ _ _ _ _ _ _ _ _

@[simp]
theorem polyPicard_at_zero (u₀ : DScale S ν) (n : ℕ) :
    polyPicard hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg u₀ n 0 = u₀ := by
  cases n with | zero => simp | succ n => simp [polyPicard_succ]

/-- Continuity of the Picard sequence `polyPicard` on `[0, T]` for all $n \in \mathbb{N}$. -/
theorem continuousOn_polyPicard (u₀ : DScale S ν) {T : ℝ} (n : ℕ) :
    ContinuousOn (polyPicard hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg u₀ n) (Set.Icc 0 T) := by
  induction n with
  | zero => exact ((continuous_opS_apply hα0 hα1 S hν0.le u₀).continuousOn).congr fun t _ ↦
      polyPicard_zero_iter _ _ _ _ _ _ _ _ _ _ _
  | succ n ih =>
    obtain ⟨hm, B, hB⟩ := polySourceDNeg_cont_bounded hΩ_bdd hd hν0 hν1 hp1 hreg ih
    exact (((continuous_opS_apply hα0 hα1 S hν0.le u₀).continuousOn).add
      (continuousOn_duhamelOpR hα0 hα1 S hν0.le (sub_nonneg.mpr hν1) (by linarith) hm hB)).congr
        fun t _ ↦ polyPicard_succ _ _ _ _ _ _ _ _ _ _ _ _

/-- **Unconditional uniqueness** of polynomial mild solutions on $[0, T]$ via
`fractional_gronwall_linfty`. -/
theorem polynomial_uniqueness_on {T : ℝ} (hT : 0 < T) {u₀ : DScale S ν} {u v : ℝ → DScale S ν}
    (hu : IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg T u₀ u)
    (hv : IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg T u₀ v) :
    Set.EqOn u v (Set.Icc 0 T) := by
  let H := polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg
  obtain ⟨C₂, hC₂_pos, hlip⟩ := lemma4_1_polynomial_lipschitz_sharp S hΩ_bdd hd hν0 hν1 hp1 hreg
  obtain ⟨hmu, _, hBu⟩ := polySourceDNeg_cont_bounded hΩ_bdd hd hν0 hν1 hp1 hreg hu.continuousOn
  obtain ⟨hmv, _, hBv⟩ := polySourceDNeg_cont_bounded hΩ_bdd hd hν0 hν1 hp1 hreg hv.continuousOn
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.continuousOn
  let M := max (max Mu Mv) 0; let L := max (opRBound α * C₂ * (2 * M ^ (p - 1))) 1
  have hL_pos : 0 < L := by positivity
  let w : ℝ → ℝ := fun t ↦ ‖u t - v t‖
  have hw_cont : ContinuousOn w (Set.Icc 0 T) := (hu.continuousOn.sub hv.continuousOn).norm
  obtain ⟨Bw, hBw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  have hw_mem : MemLp w ∞ (volume.restrict (Set.Ioc 0 T)) := memLp_top_of_bound
    ((hw_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) Bw
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hBw t (Ioc_subset_Icc_self ht))
  have hineq : ∀ t ∈ Set.Ioc (0 : ℝ) T,
      w t ≤ L * ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * w τ := fun t ht ↦ by
    have hmono : (∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * ‖H (u τ) - H (v τ)‖) ≤
        (C₂ * (2 * M ^ (p - 1))) * ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * w τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1.le
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr
          (integrableOn_sub_rpow_norm_mul (E := DNegScale S (1 - ν)) hα0 ht.1.le ht.2
            (hmu.sub hmv) fun τ hτ ↦ (norm_sub_le _ _).trans (add_le_add (hBu τ hτ) (hBv τ hτ))))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mpr (IntegrableOn.congr_fun
          ((integrableOn_sub_rpow_norm_mul (E := ℝ) hα0 ht.1.le ht.2
            (hw_cont.aestronglyMeasurable measurableSet_Icc) hBw).const_mul _)
          (fun _ _ ↦ by dsimp only [w]; rw [Real.norm_of_nonneg (norm_nonneg _)])
          measurableSet_Ioo)) fun τ hτ ↦ ?_
      have hMp {z : ℝ → DScale S ν} {Mz : ℝ} (hz : ∀ s ∈ Set.Icc 0 T, ‖z s‖ ≤ Mz)
          (hMz : Mz ≤ M) : ‖z τ‖ ^ (p - 1) ≤ M ^ (p - 1) := Real.rpow_le_rpow (norm_nonneg _)
        ((hz τ ⟨hτ.1, hτ.2.trans ht.2⟩).trans hMz) (sub_nonneg.mpr hp1.le)
      refine (mul_le_mul_of_nonneg_left ((hlip (u τ) (v τ)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((add_le_add (hMp hMu ((le_max_left _ _).trans
          (le_max_left _ _))) (hMp hMv ((le_max_right _ _).trans (le_max_left _ _)))).trans_eq
            (two_mul _).symm) hC₂_pos.le) (norm_nonneg _)))
        (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _)).trans_eq (by ring)
    have hduh := norm_duhamelOpR_sub_le hα0 hα1 S hν0.le (sub_nonneg.mpr hν1) (by linarith)
      ht.1.le ht.2 hmu hBu hmv hBv
    rw [show duhamelOpR hα0 hα1 S hν0.le (sub_nonneg.mpr hν1) (by linarith) (fun τ ↦ H (u τ)) t
        - duhamelOpR hα0 hα1 S hν0.le (sub_nonneg.mpr hν1) (by linarith) (fun τ ↦ H (v τ)) t
      = u t - v t by rw [hu.mild_eq (Ioc_subset_Icc_self ht),
        hv.mild_eq (Ioc_subset_Icc_self ht)]; abel] at hduh
    exact (hduh.trans ((mul_le_mul_of_nonneg_left hmono (opRBound_pos α).le).trans_eq
      (by ring))).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (intervalIntegral.integral_nonneg ht.1.le fun τ hτ ↦
          mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) _) (norm_nonneg _)))
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hu.at_zero hT.le, hv.at_zero hT.le]
  · refine sub_eq_zero.mp (norm_le_zero_iff.mp (by
      by_contra! hwt
      let ml := Real.mittagLeffler α 1 (L * Real.Gamma α * t ^ α)
      have hmax : 0 < max ml 1 := zero_lt_one.trans_le (le_max_right _ _)
      have hgron := fractional_gronwall_linfty hα0 hα1 (m := w t / (2 * max ml 1))
        (div_pos hwt (by positivity)) hL_pos hT hw_mem
        (fun s hs ↦ (hineq s hs).trans (le_add_of_nonneg_left (by positivity))) t ⟨ht_pos, ht.2⟩
      have hml : w t / (2 * max ml 1) * ml ≤ w t / 2 :=
        ((mul_le_mul_of_nonneg_left ((div_le_one hmax).mpr (le_max_left _ _))
          (by linarith : 0 ≤ w t / 2)).trans_eq (mul_one _)).trans_eq' (by ring)
      linarith))

/-- Uniqueness inside `WeightedSpaceX` for Theorem 4.3 (`main.tex:871-873`). -/
theorem polynomial_uniqueness_in_X {T σ M : ℝ} (hT : 0 < T) {u₀ : DScale S ν}
    {u v : ℝ → DScale S ν} (huX : u ∈ WeightedSpaceX S T σ M u₀)
    (hvX : v ∈ WeightedSpaceX S T σ M u₀)
    (hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, u t = opS hα0 hα1 S hν0.le t u₀ +
      duhamelOpR hα0 hα1 S hν0.le (sub_nonneg.mpr hν1) (by linarith)
        (fun τ ↦ polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg (u τ)) t)
    (hv_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, v t = opS hα0 hα1 S hν0.le t u₀ +
      duhamelOpR hα0 hα1 S hν0.le (sub_nonneg.mpr hν1) (by linarith)
        (fun τ ↦ polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg (v τ)) t) :
    Set.EqOn u v (Set.Icc 0 T) :=
  polynomial_uniqueness_on hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg hT
    ((isPolyMildSolution_def _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨WeightedSpaceX.continuousOn huX, hu_eq⟩)
    ((isPolyMildSolution_def _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨WeightedSpaceX.continuousOn hvX, hv_eq⟩)

end PolyPicardUniq

private lemma poly_rpow_weighted_bounds {α μ M p τ : ℝ} (hM : 0 ≤ M) (hp1 : 1 < p)
    (hμ : μ = 1 / (p - 1)) (hτ : 0 < τ) {E : Type*} [NormedAddCommGroup E] {w : E}
    (hw : τ ^ (α * μ) * ‖w‖ ≤ M) :
    ‖w‖ ^ p ≤ M ^ p * τ ^ ((1 - p * (α * μ)) - 1) ∧
      ‖w‖ ^ (p - 1) ≤ M ^ (p - 1) * τ ^ ((1 - α) - 1) := by
  have hw_le : ‖w‖ ≤ M * τ ^ (-(α * μ)) := (Real.rpow_neg hτ.le (α * μ)).symm ▸
    (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hτ _)).mpr (by rw [mul_comm]; exact hw)
  refine ⟨(Real.rpow_le_rpow (norm_nonneg _) hw_le (by linarith)).trans_eq ?_,
      (Real.rpow_le_rpow (norm_nonneg _) hw_le (sub_nonneg.mpr hp1.le)).trans_eq ?_⟩
  · rw [Real.mul_rpow hM (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le]; congr 2; ring
  · rw [Real.mul_rpow hM (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le]; congr 2
    subst hμ; field_simp [show p - 1 ≠ 0 by linarith]; ring

/-- **Theorem 4.3 (finite-time $[0, T]$ form with $T$-independent smallness threshold)**:
for $0 < \alpha < 1$, $p > 2$, $p/(p - 1) < \alpha^{-1}$, $d \ge 2$, $0 < \nu \le 1$, and
$p(d - 2\nu) \le d + 2 - 2\nu$ whenever $2\nu < d$, there exists $\delta > 0$ (independent of $T$)
such that for $\|u_0\|_{D^\nu(\Omega)} \le \delta$ and $T > 0$, there is a unique mild solution in
$\mathbb{X}(\frac{\alpha}{p - 1}, 2 C_1 \|u_0\|_{D^\nu(\Omega)}, \nu)$. -/
theorem theorem4_4_polynomial_global_existence_on {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd : 2 ≤ d) {ν p : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hp2 : 2 < p)
    (hreg : 2 * ν < (d : ℝ) → p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν)
    (hαp : p / (p - 1) < α⁻¹) :
    ∃ δ > 0, ∀ {u₀ : DScale S ν}, ‖u₀‖ ≤ δ → ∀ {T : ℝ}, 0 < T →
      ∃ u : ℝ → DScale S ν,
        IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 (by linarith) hreg T u₀ u ∧
        u ∈ WeightedSpaceX S T (α / (p - 1)) (2 * opSBound α S * ‖u₀‖) u₀ ∧
        ∀ v : ℝ → DScale S ν,
          IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 (by linarith) hreg T u₀ v →
          v ∈ WeightedSpaceX S T (α / (p - 1)) (2 * opSBound α S * ‖u₀‖) u₀ →
          Set.EqOn v u (Set.Icc 0 T) := by
  have hp1 : 1 < p := by linarith
  let H := polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg
  let R_op := duhamelOpR hα0 hα1 S hν0.le (sub_nonneg.mpr hν1) (by linarith)
  obtain ⟨C₂, hC₂_pos, hlip⟩ := lemma4_1_polynomial_lipschitz_sharp S hΩ_bdd hd hν0 hν1 hp1 hreg
  let μ := 1 / (p - 1); have hμ0 : 0 < μ := by dsimp only [μ]; positivity
  have hμ1 : μ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hσ_eq : α * μ = α / (p - 1) := by dsimp only [μ]; ring
  have hβ1_pos : 0 < 1 - p * (α * μ) := by
    have h1 := mul_lt_mul_of_pos_right hαp hα0; rw [inv_mul_cancel₀ hα0.ne'] at h1
    linarith [show p / (p - 1) * α = p * (α * μ) by dsimp only [μ]; ring]
  have hβ2_pos : 0 < 1 - α := sub_pos.mpr hα1
  let B₁ := ProbabilityTheory.beta (1 - p * (α * μ)) α
  let B₂ := ProbabilityTheory.beta (1 - α) α; let C₁ := opSBound α S
  have hC₁_pos : 0 < C₁ := opSBound_pos α S
  let A₁ := opRBound α * C₂ * B₁ * (2 * C₁) ^ p
  let A₂ := 2 * opRBound α * C₂ * B₂ * (2 * C₁) ^ (p - 1)
  have hA₁_pos : 0 < A₁ := by positivity [opRBound_pos α, ProbabilityTheory.beta_pos hβ1_pos hα0]
  have hA₂_pos : 0 < A₂ := by positivity [opRBound_pos α, ProbabilityTheory.beta_pos hβ2_pos hα0]
  let K := max (A₁ / C₁) (2 * A₂)
  have hK_pos : 0 < K := lt_of_lt_of_le (div_pos hA₁_pos hC₁_pos) (le_max_left _ _)
  let δ := (K + 1)⁻¹; have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  have hδ_pow : δ ^ (p - 1) ≤ K⁻¹ := ((Real.rpow_le_rpow_of_exponent_ge hδ_pos
    (inv_le_one_of_one_le₀ (by linarith)) (by linarith : 1 ≤ p - 1)).trans_eq
    (Real.rpow_one _)).trans (inv_anti₀ hK_pos (by linarith))
  have hsmall1 : A₁ * δ ^ (p - 1) ≤ C₁ := by
    have h1 := mul_le_mul (le_max_left (A₁ / C₁) (2 * A₂)) hδ_pow (by positivity) hK_pos.le
    rwa [mul_inv_cancel₀ hK_pos.ne', div_mul_eq_mul_div, div_le_one hC₁_pos] at h1
  have hsmall2 : A₂ * δ ^ (p - 1) ≤ 1 / 2 := by
    have h1 := mul_le_mul (le_max_right (A₁ / C₁) (2 * A₂)) hδ_pow (by positivity) hK_pos.le
    rw [mul_inv_cancel₀ hK_pos.ne'] at h1; linarith
  refine ⟨δ, hδ_pos, fun {u₀} hu₀ {T} hT ↦ ?_⟩
  let M := 2 * C₁ * ‖u₀‖; have hM_nn : 0 ≤ M := by positivity
  let w := polyPicard hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg u₀
  have hpow_le := Real.rpow_le_rpow (norm_nonneg _) hu₀ (sub_nonneg.mpr hp1.le)
  have hA₁M : opRBound α * C₂ * B₁ * M ^ p ≤ C₁ * ‖u₀‖ := by
    rcases eq_or_lt_of_le (norm_nonneg u₀) with hu0 | hu0
    · simp [M, ← hu0, Real.zero_rpow (zero_lt_one.trans hp1).ne']
    · rw [show opRBound α * C₂ * B₁ * M ^ p = A₁ * ‖u₀‖ ^ (p - 1) * ‖u₀‖ by
        dsimp only [A₁, M]; rw [Real.mul_rpow (by positivity) (norm_nonneg _),
          show ‖u₀‖ ^ p = ‖u₀‖ ^ (p - 1) * ‖u₀‖ by
            rw [← Real.rpow_add_one hu0.ne', sub_add_cancel]]; ring]
      gcongr; exact (mul_le_mul_of_nonneg_left hpow_le hA₁_pos.le).trans hsmall1
  have hA₂M : 2 * opRBound α * C₂ * B₂ * M ^ (p - 1) ≤ 1 / 2 := by
    rw [show 2 * opRBound α * C₂ * B₂ * M ^ (p - 1) = A₂ * ‖u₀‖ ^ (p - 1) by
      dsimp only [A₂, M]; rw [Real.mul_rpow (by positivity) (norm_nonneg _)]; ring]
    exact (mul_le_mul_of_nonneg_left hpow_le hA₂_pos.le).trans hsmall2
  have hw_cont : ∀ n : ℕ, ContinuousOn (w n) (Set.Icc 0 T) :=
    continuousOn_polyPicard hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg u₀
  have hpsb (n : ℕ) := polySourceDNeg_cont_bounded hΩ_bdd hd hν0 hν1 hp1 hreg (hw_cont n)
  have hmul_pow {t : ℝ} (ht : 0 < t) (a : ℝ) : t ^ (α * μ) * (a * t ^ (-α * μ)) = a := by
    rw [neg_mul, mul_left_comm, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, mul_one]
  have hw_X : ∀ n : ℕ, w n ∈ WeightedSpaceX S T (α * μ) M u₀ := fun n ↦
    (mem_weightedSpaceX_iff _ _ _ _ _ _).mpr ⟨hw_cont n, polyPicard_at_zero _ _ _ _ _ _ _ _ _ _ _,
      by induction n with
      | zero =>
        intro t ht; dsimp only [w]; rw [polyPicard_zero_iter]
        have hs := (mul_le_mul_of_nonneg_left (norm_opS_rpow_le hα0 hα1 S hν0.le hμ0.le hμ1
          ht.1 u₀) (Real.rpow_nonneg ht.1.le (α * μ))).trans_eq
            (by rw [mul_right_comm, hmul_pow ht.1])
        exact hs.trans (by dsimp only [M]; linarith [mul_nonneg hC₁_pos.le (norm_nonneg u₀)])
      | succ n ih =>
        intro t ht; dsimp only [w]; rw [polyPicard_succ]
        obtain ⟨hm, B, hB⟩ := hpsb n
        have hz : duhamelOpR hα0 hα1 S hν0.le (sub_nonneg.mpr hν1) (by linarith)
            (fun _ ↦ (0 : DNegScale S (1 - ν))) t = 0 := by
          rw [duhamelOpR_def]; simp only [map_zero, intervalIntegral.integral_zero]
        have hduh := norm_duhamelOpR_sub_rpow_le hα0 hα1 S hν0.le (sub_nonneg.mpr hν1)
          (by linarith) ht.1 ht.2 hβ1_pos hm hB
          (aestronglyMeasurable_const (b := (0 : DNegScale S (1 - ν)))) (B₂ := 0)
          (fun _ _ ↦ norm_zero.le) (K := C₂ * M ^ p) fun τ hτ ↦ by
            rw [sub_zero]; exact (norm_polySourceDNeg_le_of_lip hp1 hlip (w n τ)).trans
              ((mul_le_mul_of_nonneg_left (poly_rpow_weighted_bounds hM_nn hp1 rfl hτ.1
                (ih τ ⟨hτ.1, hτ.2.le.trans ht.2⟩)).1 hC₂_pos.le).trans_eq (by ring))
        rw [hz, sub_zero, show α + (1 - p * (α * μ)) - 1 = -(α * μ) by
          dsimp only [μ]; field_simp [show p - 1 ≠ 0 by linarith]; ring] at hduh
        have hs := (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
          (norm_opS_rpow_le hα0 hα1 S hν0.le hμ0.le hμ1 ht.1 u₀) hduh))
          (Real.rpow_nonneg ht.1.le (α * μ))).trans_eq (by
            rw [show C₁ * t ^ (-α * μ) * ‖u₀‖ + opRBound α * (C₂ * M ^ p) * B₁ * t ^ (-(α * μ))
                = (C₁ * ‖u₀‖ + opRBound α * C₂ * B₁ * M ^ p) * t ^ (-α * μ) by
              rw [neg_mul]; ring, hmul_pow ht.1])
        exact hs.trans (by dsimp only [M]; linarith [hA₁M])⟩
  obtain ⟨U₀, hU₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn ((hw_cont 1).sub (hw_cont 0)).norm
  have hU₀' (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : ‖w 1 t - w 0 t‖ ≤ U₀ := by
    simpa only [norm_norm, Pi.sub_apply] using hU₀ t ht
  have hU₀_nn : 0 ≤ U₀ := (norm_nonneg _).trans (hU₀' 0 ⟨le_rfl, hT.le⟩)
  have hdiff_bd : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖w (n + 1) t - w n t‖ ≤ (1 / 2 : ℝ) ^ n * U₀ := fun n ↦ by
    induction n with
    | zero => intro t ht; simpa only [pow_zero, one_mul, zero_add] using hU₀' t ht
    | succ n ih =>
      intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [w, polyPicard_at_zero, sub_self, norm_zero]; positivity
      · obtain ⟨hm1, B₁', hB₁'⟩ := hpsb (n + 1); obtain ⟨hm0, B₀', hB₀'⟩ := hpsb n
        have hduh := norm_duhamelOpR_sub_rpow_le hα0 hα1 S hν0.le (sub_nonneg.mpr hν1)
          (by linarith) ht_pos ht.2 hβ2_pos hm1 hB₁' hm0 hB₀'
          (K := 2 * C₂ * M ^ (p - 1) * ((1 / 2 : ℝ) ^ n * U₀)) fun τ hτ ↦ by
            have hsum_bd : ‖w (n + 1) τ‖ ^ (p - 1) + ‖w n τ‖ ^ (p - 1) ≤
                2 * M ^ (p - 1) * τ ^ ((1 - α) - 1) := (add_le_add
              (poly_rpow_weighted_bounds hM_nn hp1 rfl hτ.1 (WeightedSpaceX.weighted_bound
                (hw_X (n + 1)) ⟨hτ.1, hτ.2.le.trans ht.2⟩)).2
              (poly_rpow_weighted_bounds hM_nn hp1 rfl hτ.1 (WeightedSpaceX.weighted_bound
                (hw_X n) ⟨hτ.1, hτ.2.le.trans ht.2⟩)).2).trans_eq (by ring)
            exact (hlip (w (n + 1) τ) (w n τ)).trans ((mul_le_mul (mul_le_mul_of_nonneg_left
              hsum_bd hC₂_pos.le) (ih τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩) (norm_nonneg _)
              (mul_nonneg hC₂_pos.le (by have := hτ.1.le; positivity))).trans_eq (by ring))
        rw [show R_op (fun τ ↦ H (w (n + 1) τ)) t - R_op (fun τ ↦ H (w n τ)) t =
            w (n + 2) t - w (n + 1) t by
              dsimp only [w]; rw [polyPicard_succ, polyPicard_succ]; abel,
          show α + (1 - α) - 1 = 0 by ring, Real.rpow_zero, mul_one] at hduh
        exact (hduh.trans ((mul_le_mul_of_nonneg_right hA₂M (mul_nonneg (pow_nonneg
          (by norm_num : (0 : ℝ) ≤ 1 / 2) n) hU₀_nn)).trans_eq'
            (by dsimp only [B₂]; ring))).trans_eq (by rw [pow_succ']; ring)
  have : CompleteSpace (DScale S ν) := completeSpace_dScale S hν0.le
  have hdist_geom (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (n : ℕ) :
      dist (w n t) (w (n + 1) t) ≤ (2 * U₀) / 2 / 2 ^ n := by
    rw [dist_eq_norm, norm_sub_rev]
    exact (hdiff_bd n t ht).trans_eq (by rw [one_div, inv_pow]; ring)
  let u : ℝ → DScale S ν := fun t ↦ limUnder atTop (fun n ↦ w n t)
  have hu_lim (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : Tendsto (fun n ↦ w n t) atTop (𝓝 (u t)) :=
    (cauchySeq_of_le_geometric_two (hdist_geom t ht)).tendsto_limUnder
  have hu_dist (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (n : ℕ) :
      dist (w n t) (u t) ≤ (2 * U₀) / 2 ^ n :=
    dist_le_of_le_geometric_two_of_tendsto (hdist_geom t ht) (hu_lim t ht) n
  have hu_unif : TendstoUniformlyOn w u atTop (Set.Icc 0 T) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul (2 * U₀)) ε hε
      exact eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ((dist_comm (u t) (w n t)).trans_le
        (hu_dist t ht n)).trans_lt (by
          have hN' := hN n hn
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), inv_pow,
            ← div_eq_mul_inv] at hN')⟩
  have hu_cont : ContinuousOn u (Set.Icc 0 T) :=
    hu_unif.continuousOn (Eventually.of_forall hw_cont).frequently
  have hu_X : u ∈ WeightedSpaceX S T (α / (p - 1)) (2 * C₁ * ‖u₀‖) u₀ :=
    (mem_weightedSpaceX_iff _ _ _ _ _ _).mpr ⟨hu_cont,
      tendsto_nhds_unique (hu_lim 0 ⟨le_rfl, hT.le⟩)
        (by simpa only [w, polyPicard_at_zero] using tendsto_const_nhds), fun t ht ↦
      hσ_eq ▸ le_of_tendsto (tendsto_const_nhds.mul (hu_lim t (Ioc_subset_Icc_self ht)).norm)
        (Eventually.of_forall fun n ↦ WeightedSpaceX.weighted_bound (hw_X n) ht)⟩
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hwn_bd (n : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) T) : ‖w n τ‖ ≤ max Mu 0 + 2 * U₀ :=
    ((norm_add_le (u τ) (w n τ - u τ)).trans' (by simp)).trans (add_le_add
      ((hMu τ hτ).trans (le_max_left _ _)) ((dist_eq_norm (w n τ) (u τ) ▸ hu_dist τ hτ n).trans
        (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))))
  have hu_sol : IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg T u₀ u := by
    refine (isPolyMildSolution_def _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hu_cont, fun t ht ↦ ?_⟩
    have hduh := tendsto_duhamelOpR_of_dominated hα0 hα1 S hν0.le (sub_nonneg.mpr hν1)
      (by linarith) (fun n ↦ (hpsb n).1) (B := C₂ * (max Mu 0 + 2 * U₀) ^ p) (fun n τ hτ ↦
        (norm_polySourceDNeg_le_of_lip hp1 hlip (w n τ)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hwn_bd n τ hτ) (by linarith)) hC₂_pos.le))
      (fun τ hτ ↦ ((continuous_polySourceDNeg S hΩ_bdd hd hν0 hν1 hp1 hreg).continuousAt
        (x := u τ)).tendsto.comp (hu_lim τ hτ)) ht
    exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hu_lim t ht))
      (by simpa only [w, polyPicard_succ] using hduh.const_add (opS hα0 hα1 S hν0.le t u₀))
  exact ⟨u, hu_sol, hu_X, fun v hv _ ↦
    polynomial_uniqueness_on hα0 hα1 S hΩ_bdd hd hν0 hν1 hp1 hreg hT hv hu_sol⟩

/-- **Theorem 4.3 (global $[0, \infty)$ form)**: under the sharp hypotheses of Theorem 4.3, there
exists $\delta > 0$ such that for every $\|u_0\|_{D^\nu(\Omega)} \le \delta$, there is a global
solution $u : [0, \infty) \to D^\nu(\Omega)$ solving the mild integral equation and belonging to
$\mathbb{X}(\frac{\alpha}{p - 1}, 2 C_1 \|u_0\|, \nu)$ on every $[0, T]$, uniquely. -/
theorem theorem4_4_polynomial_global_existence {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd : 2 ≤ d) {ν p : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hp2 : 2 < p)
    (hreg : 2 * ν < (d : ℝ) → p * ((d : ℝ) - 2 * ν) ≤ (d : ℝ) + 2 - 2 * ν)
    (hαp : p / (p - 1) < α⁻¹) :
    ∃ δ > 0, ∀ {u₀ : DScale S ν}, ‖u₀‖ ≤ δ →
      ∃ u : ℝ → DScale S ν,
        (∀ {T : ℝ}, 0 < T →
          IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 (by linarith) hreg T u₀ u ∧
          u ∈ WeightedSpaceX S T (α / (p - 1)) (2 * opSBound α S * ‖u₀‖) u₀) ∧
        (∀ {T : ℝ} {v : ℝ → DScale S ν}, 0 < T →
          IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 (by linarith) hreg T u₀ v →
          v ∈ WeightedSpaceX S T (α / (p - 1)) (2 * opSBound α S * ‖u₀‖) u₀ →
          Set.EqOn v u (Set.Icc 0 T)) := by
  obtain ⟨δ, hδ_pos, hex⟩ :=
    theorem4_4_polynomial_global_existence_on hα0 hα1 S hΩ_bdd hd hν0 hν1 hp2 hreg hαp
  refine ⟨δ, hδ_pos, fun {u₀} hu₀ ↦ ?_⟩
  let wₙ : ℕ → ℝ → DScale S ν := fun n ↦ (hex hu₀ (by positivity : 0 < (n : ℝ) + 1)).choose
  have hspec (n : ℕ) := (hex hu₀ (by positivity : 0 < (n : ℝ) + 1)).choose_spec
  let u : ℝ → DScale S ν := fun t ↦ wₙ (Nat.floor (max t 0)) t
  have hu_eq {T : ℝ} (_ : 0 < T) : Set.EqOn u (wₙ (Nat.floor T)) (Set.Icc 0 T) := fun t ht ↦ by
    change wₙ (Nat.floor (max t 0)) t = wₙ (Nat.floor T) t; rw [max_eq_left ht.1]
    exact polynomial_uniqueness_on hα0 hα1 S hΩ_bdd hd hν0 hν1 (by linarith) hreg
      (by positivity : 0 < (Nat.floor t : ℝ) + 1) (hspec _).1
      ((hspec _).1.mono (by exact_mod_cast Nat.succ_le_succ (Nat.floor_mono ht.2)))
      ⟨ht.1, (Nat.lt_floor_add_one t).le⟩
  have hu_sol {T : ℝ} (hT : 0 < T) :
      IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 (by linarith) hreg T u₀ u ∧
      u ∈ WeightedSpaceX S T (α / (p - 1)) (2 * opSBound α S * ‖u₀‖) u₀ := by
    set N := Nat.floor T; have hTN : T ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one T).le
    have heq := hu_eq hT
    have hcont : ContinuousOn u (Set.Icc 0 T) := ((hspec N).1.mono hTN).continuousOn.congr heq
    refine ⟨(isPolyMildSolution_def _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨hcont, fun t ht ↦ ?_⟩,
      (mem_weightedSpaceX_iff _ _ _ _ _ _).mpr ⟨hcont,
        heq ⟨le_rfl, hT.le⟩ ▸ WeightedSpaceX.at_zero (hspec N).2.1, fun t ht ↦
        heq (Ioc_subset_Icc_self ht) ▸
          WeightedSpaceX.weighted_bound (hspec N).2.1 ⟨ht.1, ht.2.trans hTN⟩⟩⟩
    have hm := (hspec N).1.mild_eq (Icc_subset_Icc_right hTN ht)
    change wₙ N t = _ at hm; rw [heq ht, hm]; congr 1
    rw [duhamelOpR_def, duhamelOpR_def]
    exact intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le ht.1] at hτ; rw [heq ⟨hτ.1, hτ.2.trans ht.2⟩]
  exact ⟨u, fun {T} hT ↦ hu_sol hT, fun {T v} hT hv _ ↦
    polynomial_uniqueness_on hα0 hα1 S hΩ_bdd hd hν0 hν1 (by linarith) hreg hT hv (hu_sol hT).1⟩

/-- **Theorem 4.3 (paper's repaired subcritical form)**: global well-posedness under the repaired
lower bound $\frac{d + 2 - 2(p - 1) d}{2 - 4(p - 1)} \le \nu \le 1$ when $2\nu < d$. -/
theorem theorem4_4_polynomial_global_existence_repaired {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd : 2 ≤ d) {ν p : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hνd : 2 * ν < (d : ℝ)) (hp2 : 2 < p)
    (hrep : ((d : ℝ) + 2 - 2 * (p - 1) * (d : ℝ)) / (2 - 4 * (p - 1)) ≤ ν)
    (hαp : p / (p - 1) < α⁻¹) :
    ∃ δ > 0, ∀ {u₀ : DScale S ν}, ‖u₀‖ ≤ δ →
      ∃ u : ℝ → DScale S ν,
        (∀ {T : ℝ}, 0 < T →
          IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 (by linarith)
            (fun _ ↦ poly_sharp_of_repaired_nu_ge hp2 hνd hrep) T u₀ u ∧
          u ∈ WeightedSpaceX S T (α / (p - 1)) (2 * opSBound α S * ‖u₀‖) u₀) ∧
        (∀ {T : ℝ} {v : ℝ → DScale S ν}, 0 < T →
          IsPolyMildSolution hα0 hα1 S hΩ_bdd hd hν0 hν1 (by linarith)
            (fun _ ↦ poly_sharp_of_repaired_nu_ge hp2 hνd hrep) T u₀ v →
          v ∈ WeightedSpaceX S T (α / (p - 1)) (2 * opSBound α S * ‖u₀‖) u₀ →
          Set.EqOn v u (Set.Icc 0 T)) :=
  theorem4_4_polynomial_global_existence hα0 hα1 S hΩ_bdd hd hν0 hν1 hp2
    (fun _ ↦ poly_sharp_of_repaired_nu_ge hp2 hνd hrep) hαp

end Theorem44

/-! ### Section 6: Non-Vacuity Witnesses on Unit Balls in $\mathbb{R}^2$ and $\mathbb{R}^3$ -/

section Witnesses

private lemma witness_nonzero_smul {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {S : DirichletSpectrum Ω} {ν : ℝ} {ψ : DScale S ν} (hψ : ψ ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u₀ : DScale S ν, u₀ ≠ 0 ∧ ‖u₀‖ ≤ δ := by
  have hψ_norm : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  refine ⟨(δ / (2 * ‖ψ‖)) • ψ, smul_ne_zero (by positivity) hψ, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, mul_comm 2 ‖ψ‖,
    ← div_div, mul_div_cancel_right₀ _ hψ_norm.ne']; linarith

/-- Non-vacuity witness on $B(0, 1) \subset \mathbb{R}^2$ in the critical 2D regime:
$\nu = 1$, $p = 3$, $\alpha = 1/2$, with nonzero small initial datum $u_0 = c \cdot \psi \ne 0$
constructed from `bumpDScaleOne S` and global mild solution $u \ne 0$. -/
theorem unitBall_polynomial_witness_2d (S : DirichletSpectrum (unitBallOpen 2)) :
    ∃ u₀ : DScale S 1, u₀ ≠ 0 ∧ ∃ u : ℝ → DScale S 1,
      (∀ {T : ℝ}, 0 < T →
        IsPolyMildSolution (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          S (isBounded_unitBallOpen 2) le_rfl (by norm_num : (0 : ℝ) < 1) le_rfl
          (by norm_num : (1 : ℝ) < 3) (fun h ↦ absurd h (by norm_num)) T u₀ u ∧
        u ∈ WeightedSpaceX S T ((1 / 2 : ℝ) / (3 - 1)) (2 * opSBound (1 / 2) S * ‖u₀‖) u₀) ∧
      u ≠ 0 := by
  obtain ⟨δ, hδ, hex⟩ := theorem4_4_polynomial_global_existence
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) S (isBounded_unitBallOpen 2)
    le_rfl (by norm_num : (0 : ℝ) < 1) le_rfl (by norm_num : (2 : ℝ) < 3)
    (fun h ↦ absurd h (by norm_num)) (by norm_num : (3 : ℝ) / (3 - 1) < (1 / 2 : ℝ)⁻¹)
  obtain ⟨u₀, hu₀_ne, hu₀_norm⟩ := witness_nonzero_smul (bumpDScaleOne_ne_zero S) hδ
  obtain ⟨u, hu_sol, _⟩ := hex hu₀_norm
  exact ⟨u₀, hu₀_ne, u, hu_sol, fun hz ↦ hu₀_ne <| by
    simpa [hz] using ((hu_sol zero_lt_one).1.at_zero zero_le_one).symm⟩

/-- Non-vacuity witness on $B(0, 1) \subset \mathbb{R}^3$ in the subcritical repaired regime:
$\nu = 11/12$, $p = 9/4$, $\alpha = 1/3$ (satisfying $5/6 \le 11/12 < 3/2$ and $9/5 < 3$), with
nonzero small initial datum $u_0 \in D^{11/12}(B(0, 1))$ and global mild solution $u \ne 0$. -/
theorem unitBall_polynomial_witness_3d (S : DirichletSpectrum (unitBallOpen 3)) :
    ∃ u₀ : DScale S (11 / 12), u₀ ≠ 0 ∧ ∃ u : ℝ → DScale S (11 / 12),
      (∀ {T : ℝ}, 0 < T →
        IsPolyMildSolution (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          S (isBounded_unitBallOpen 3) (by norm_num) (by norm_num : (0 : ℝ) < 11 / 12)
          (by norm_num : (11 / 12 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 9 / 4)
          (fun _ ↦ by norm_num) T u₀ u ∧
        u ∈ WeightedSpaceX S T ((1 / 3 : ℝ) / (9 / 4 - 1)) (2 * opSBound (1 / 3) S * ‖u₀‖) u₀) ∧
      u ≠ 0 := by
  obtain ⟨δ, hδ, hex⟩ := theorem4_4_polynomial_global_existence_repaired
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1) S (isBounded_unitBallOpen 3)
    (by norm_num) (by norm_num : (0 : ℝ) < 11 / 12) (by norm_num : (11 / 12 : ℝ) ≤ 1)
    (by norm_num : 2 * (11 / 12 : ℝ) < (3 : ℕ)) (by norm_num : (2 : ℝ) < 9 / 4)
    (by norm_num) (by norm_num : (9 / 4 : ℝ) / (9 / 4 - 1) < (1 / 3 : ℝ)⁻¹)
  let ψ : DScale S (11 / 12) := dScaleIncl S (by norm_num : (11 / 12 : ℝ) ≤ 1) (bumpDScaleOne S)
  have hψ_ne : ψ ≠ 0 := fun hz ↦ bumpDScaleOne_ne_zero S (HilbertBasis.HilbertScale.ext (by
    simpa only [ψ, dScaleIncl_val, HilbertBasis.HilbertScale.val_zero] using
      congrArg HilbertBasis.HilbertScale.val hz))
  obtain ⟨u₀, hu₀_ne, hu₀_norm⟩ := witness_nonzero_smul hψ_ne hδ
  obtain ⟨u, hu_sol, _⟩ := hex hu₀_norm
  exact ⟨u₀, hu₀_ne, u, hu_sol, fun hz ↦ hu₀_ne <| by
    simpa [hz] using ((hu_sol zero_lt_one).1.at_zero zero_le_one).symm⟩

/-- Combined non-vacuity witness on unit balls in $\mathbb{R}^2$ (critical 2D) and
$\mathbb{R}^3$ (subcritical repaired). -/
theorem unitBall_polynomial_witness
    (S₂ : DirichletSpectrum (unitBallOpen 2)) (S₃ : DirichletSpectrum (unitBallOpen 3)) :
    (∃ u₀ : DScale S₂ 1, u₀ ≠ 0 ∧ ∃ u : ℝ → DScale S₂ 1,
      (∀ {T : ℝ}, 0 < T →
        IsPolyMildSolution (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          S₂ (isBounded_unitBallOpen 2) le_rfl (by norm_num : (0 : ℝ) < 1) le_rfl
          (by norm_num : (1 : ℝ) < 3) (fun h ↦ absurd h (by norm_num)) T u₀ u ∧
        u ∈ WeightedSpaceX S₂ T ((1 / 2 : ℝ) / (3 - 1)) (2 * opSBound (1 / 2) S₂ * ‖u₀‖) u₀) ∧
      u ≠ 0) ∧
    (∃ u₀ : DScale S₃ (11 / 12), u₀ ≠ 0 ∧ ∃ u : ℝ → DScale S₃ (11 / 12),
      (∀ {T : ℝ}, 0 < T →
        IsPolyMildSolution (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          S₃ (isBounded_unitBallOpen 3) (by norm_num) (by norm_num : (0 : ℝ) < 11 / 12)
          (by norm_num : (11 / 12 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 9 / 4)
          (fun _ ↦ by norm_num) T u₀ u ∧
        u ∈ WeightedSpaceX S₃ T ((1 / 3 : ℝ) / (9 / 4 - 1))
          (2 * opSBound (1 / 3) S₃ * ‖u₀‖) u₀) ∧
      u ≠ 0) :=
  ⟨unitBall_polynomial_witness_2d S₂, unitBall_polynomial_witness_3d S₃⟩

end Witnesses

end Papers.arxiv_2108_07681

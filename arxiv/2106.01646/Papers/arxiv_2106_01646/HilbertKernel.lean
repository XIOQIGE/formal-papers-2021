module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2106_01646.ModifiedHilbertWave

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Continuous Embeddings `H^1 -> H^{1/2}` and Log-Tan Kernel Representation

Continuous embeddings `H^1_{0,} \hookrightarrow H^{1/2}_{0,}` and
`H^1_{,0} \hookrightarrow H^{1/2}_{,0}`, interpolation bounds, and the Section 3 log-tan integral
representation of `\langle \partial_t u, \mathcal{H}_T z \rangle_{(0, T)}` (`arXiv:2106.01646v1`).
-/

public section
noncomputable section
open MeasureTheory Set Filter intervalIntegral
open scoped Real InnerProductSpace Interval Topology

namespace Papers.arxiv_2106_01646

section Embeddings

private lemma volterraL2_eq_clm {T : ℝ} (hT : 0 < T) (w : L2Interval T) :
    volterraL2 hT w = volterraIntCLM hT w := Lp.ext_iff.mpr <| (coeFn_volterraL2 hT w).mp <|
  (coeFn_volterraIntCLM hT w).mono fun _ h2 h1 ↦ h1.trans h2.symm
private lemma backwardVolterraL2_eq_clm {T : ℝ} (hT : 0 < T) (w : L2Interval T) :
    backwardVolterraL2 hT w = backwardVolterraIntCLM hT w := Lp.ext_iff.mpr <|
  (coeFn_backwardVolterraL2 hT w).mp <| (coeFn_backwardVolterraIntCLM hT w).mono fun _ h2 h1 ↦
    h1.trans h2.symm
private lemma half_interp_bound {a v b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a ^ 2 ≤ v * b)
    (hv : v ≤ c * b) : a ≤ Real.sqrt c * b := by
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg c) hb)).2
  rw [mul_pow, Real.sq_sqrt hc]; nlinarith

/-- Continuous embedding `H^1_{0,}(0, T) \hookrightarrow H^{1/2}_{0,}(0, T)`. -/
def h1LeftZeroToHHalf {T : ℝ} (hT : 0 < T) : H1LeftZero hT →L[ℝ] HHalfLeftZero hT :=
  (HHalfLeftZero.halfOrderIso (hT := hT)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (modifiedHilbert hT).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L halfInvCosCLM hT ∘L
    (H1LeftZero.timeDeriv (hT := hT)).toContinuousLinearEquiv.toContinuousLinearMap
@[simp] theorem h1LeftZeroToHHalf_halfVal {T : ℝ} (hT : 0 < T) (u : H1LeftZero hT) :
    (h1LeftZeroToHHalf hT u).halfVal =
      (modifiedHilbert hT).symm (halfInvCosCLM hT u.derivVal) := by simp [h1LeftZeroToHHalf]
@[simp] theorem h1LeftZeroToHHalf_val {T : ℝ} (hT : 0 < T) (u : H1LeftZero hT) :
    (h1LeftZeroToHHalf hT u).val = u.val := by
  rw [(h1LeftZeroToHHalf hT u).val_eq, h1LeftZeroToHHalf_halfVal,
    halfInvSinCLM_modifiedHilbert_symm_halfInvCosCLM, ← u.val_eq]

/-- Interpolation `‖u‖_{H^{1/2}_{0,}(0, T)}^2 \le ‖u‖_{L^2(0, T)} ‖u‖_{H^1_{0,}(0, T)}`. -/
theorem norm_sq_hHalfLeftZero_le_mul_h1 {T : ℝ} (hT : 0 < T) (u : H1LeftZero hT) :
    ‖h1LeftZeroToHHalf hT u‖ ^ 2 ≤ ‖u.val‖ * ‖u‖ := by
  suffices ‖h1LeftZeroToHHalf hT u‖ ^ 2 =
      ⟪(halfIntSinBasis hT).repr u.val, (halfIntCosBasis hT).repr u.derivVal⟫_ℝ from
    this ▸ (real_inner_le_norm _ _).trans_eq (by rw [(halfIntSinBasis hT).repr.norm_map,
      (halfIntCosBasis hT).repr.norm_map, H1LeftZero.norm_eq])
  rw [HHalfLeftZero.norm_eq, h1LeftZeroToHHalf_halfVal,
    (hasSum_sq_halfIntSinBasis_repr hT _).tsum_eq.symm, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_; simp only [RCLike.inner_apply, conj_trivial,
    halfIntSinBasis_repr_modifiedHilbert_symm, halfIntCosBasis_repr_halfInvCosCLM,
    u.val_eq.trans (volterraL2_eq_clm hT _), halfIntSinBasis_repr_volterraIntCLM, mul_pow,
    inv_pow, Real.sq_sqrt (halfIntFreq_pos hT k).le]; ring

/-- Embedding bound `‖u‖_{H^{1/2}_{0,}(0, T)} \le \sqrt{2 T / \pi} ‖u‖_{H^1_{0,}(0, T)}`. -/
theorem norm_h1LeftZeroToHHalf_le {T : ℝ} (hT : 0 < T) (u : H1LeftZero hT) :
    ‖h1LeftZeroToHHalf hT u‖ ≤ Real.sqrt (2 * T / π) * ‖u‖ :=
  half_interp_bound (norm_nonneg u) (by positivity) (norm_sq_hHalfLeftZero_le_mul_h1 hT u) <| by
    rw [u.val_eq, volterraL2_eq_clm hT u.derivVal, ← opNorm_volterraIntCLM hT]
    exact ((volterraIntCLM hT).le_opNorm u.derivVal).trans_eq (by rw [H1LeftZero.norm_eq])

/-- Continuous embedding `H^1_{,0}(0, T) \hookrightarrow H^{1/2}_{,0}(0, T)`. -/
def h1RightZeroToHHalf {T : ℝ} (hT : 0 < T) : H1RightZero hT →L[ℝ] HHalfRightZero hT :=
  (HHalfRightZero.halfOrderIso (hT := hT)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (modifiedHilbert hT).toContinuousLinearEquiv.toContinuousLinearMap ∘L (-halfInvSinCLM hT) ∘L
    (H1RightZero.timeDeriv (hT := hT)).toContinuousLinearEquiv.toContinuousLinearMap
@[simp] theorem h1RightZeroToHHalf_halfVal {T : ℝ} (hT : 0 < T) (u : H1RightZero hT) :
    (h1RightZeroToHHalf hT u).halfVal = -modifiedHilbert hT (halfInvSinCLM hT u.derivVal) := by
  change ((HHalfRightZero.halfOrderIso (hT := hT)).symm (modifiedHilbert hT ((-halfInvSinCLM hT)
    (H1RightZero.timeDeriv (hT := hT) u)))).halfVal = _
  rw [HHalfRightZero.halfOrderIso_symm_halfVal, neg_apply, map_neg, H1RightZero.timeDeriv_apply]
@[simp] theorem h1RightZeroToHHalf_val {T : ℝ} (hT : 0 < T) (u : H1RightZero hT) :
    (h1RightZeroToHHalf hT u).val = u.val := by
  rw [(h1RightZeroToHHalf hT u).val_eq, h1RightZeroToHHalf_halfVal, u.val_eq,
    backwardVolterraL2_eq_clm hT u.derivVal]; apply (halfIntCosBasis hT).repr.injective; ext k
  rw [halfIntCosBasis_repr_halfInvCosCLM, map_neg, lp.coeFn_neg, Pi.neg_apply,
    halfIntCosBasis_repr_modifiedHilbert, halfIntSinBasis_repr_halfInvSinCLM,
    halfIntCosBasis_repr_backwardVolterraIntCLM, mul_neg, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt (halfIntFreq_pos hT k).le]; ring

/-- Interpolation `‖u‖_{H^{1/2}_{,0}(0, T)}^2 \le ‖u‖_{L^2(0, T)} ‖u‖_{H^1_{,0}(0, T)}`. -/
theorem norm_sq_hHalfRightZero_le_mul_h1 {T : ℝ} (hT : 0 < T) (u : H1RightZero hT) :
    ‖h1RightZeroToHHalf hT u‖ ^ 2 ≤ ‖u.val‖ * ‖u‖ := by
  suffices ‖h1RightZeroToHHalf hT u‖ ^ 2 =
      ⟪-(halfIntCosBasis hT).repr u.val, (halfIntSinBasis hT).repr u.derivVal⟫_ℝ from
    this ▸ (real_inner_le_norm _ _).trans_eq (by rw [norm_neg, (halfIntCosBasis hT).repr.norm_map,
      (halfIntSinBasis hT).repr.norm_map, H1RightZero.norm_eq])
  rw [HHalfRightZero.norm_eq, h1RightZeroToHHalf_halfVal,
    (hasSum_sq_halfIntCosBasis_repr hT _).tsum_eq.symm, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_; simp only [RCLike.inner_apply, conj_trivial, map_neg,
    lp.coeFn_neg, Pi.neg_apply, halfIntCosBasis_repr_modifiedHilbert,
    halfIntSinBasis_repr_halfInvSinCLM, u.val_eq.trans (backwardVolterraL2_eq_clm hT _),
    halfIntCosBasis_repr_backwardVolterraIntCLM, neg_sq, mul_pow, inv_pow,
    Real.sq_sqrt (halfIntFreq_pos hT k).le]; ring

/-- Embedding bound `‖u‖_{H^{1/2}_{,0}(0, T)} \le \sqrt{2 T / \pi} ‖u‖_{H^1_{,0}(0, T)}`. -/
theorem norm_h1RightZeroToHHalf_le {T : ℝ} (hT : 0 < T) (u : H1RightZero hT) :
    ‖h1RightZeroToHHalf hT u‖ ≤ Real.sqrt (2 * T / π) * ‖u‖ :=
  half_interp_bound (norm_nonneg u) (by positivity) (norm_sq_hHalfRightZero_le_mul_h1 hT u) <| by
    rw [u.val_eq, backwardVolterraL2_eq_clm hT u.derivVal, ← opNorm_backwardVolterraIntCLM hT]
    exact ((backwardVolterraIntCLM hT).le_opNorm u.derivVal).trans_eq
      (by rw [H1RightZero.norm_eq])

/-- Continuous product embedding `H^1_{0,}(\Sigma) \hookrightarrow H^{1/2}_{0,}(\Sigma)`. -/
def h1LeftZeroSigmaToHHalf {T : ℝ} (hT : 0 < T) :
    H1LeftZeroSigma hT →L[ℝ] HHalfLeftZeroSigma hT :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    ((h1LeftZeroToHHalf hT).prodMap (h1LeftZeroToHHalf hT)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap
@[simp] theorem h1LeftZeroSigmaToHHalf_fst {T : ℝ} (hT : 0 < T) (u : H1LeftZeroSigma hT) :
    WithLp.fst (h1LeftZeroSigmaToHHalf hT u) = h1LeftZeroToHHalf hT (WithLp.fst u) := by
  rw [h1LeftZeroSigmaToHHalf]; rfl
@[simp] theorem h1LeftZeroSigmaToHHalf_snd {T : ℝ} (hT : 0 < T) (u : H1LeftZeroSigma hT) :
    WithLp.snd (h1LeftZeroSigmaToHHalf hT u) = h1LeftZeroToHHalf hT (WithLp.snd u) := by
  rw [h1LeftZeroSigmaToHHalf]; rfl

/-- Continuous product embedding `H^1_{,0}(\Sigma) \hookrightarrow H^{1/2}_{,0}(\Sigma)`. -/
def h1RightZeroSigmaToHHalf {T : ℝ} (hT : 0 < T) :
    H1RightZeroSigma hT →L[ℝ] HHalfRightZeroSigma hT :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    ((h1RightZeroToHHalf hT).prodMap (h1RightZeroToHHalf hT)) ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap
@[simp] theorem h1RightZeroSigmaToHHalf_fst {T : ℝ} (hT : 0 < T) (u : H1RightZeroSigma hT) :
    WithLp.fst (h1RightZeroSigmaToHHalf hT u) = h1RightZeroToHHalf hT (WithLp.fst u) := by
  rw [h1RightZeroSigmaToHHalf]; rfl
@[simp] theorem h1RightZeroSigmaToHHalf_snd {T : ℝ} (hT : 0 < T) (u : H1RightZeroSigma hT) :
    WithLp.snd (h1RightZeroSigmaToHHalf hT u) = h1RightZeroToHHalf hT (WithLp.snd u) := by
  rw [h1RightZeroSigmaToHHalf]; rfl

end Embeddings

section LogTanKernel

/-- Logarithmic-tangent integral kernel for
`\langle \partial_t u, \mathcal{H}_T z \rangle_{(0, T)}`. -/
def hilbertLogTanKernel (T t s : ℝ) : ℝ := -(1 / π) *
  Real.log (Real.tan (π * (s + t) / (4 * T)) * Real.tan (π * |t - s| / (4 * T)))
/-- Definitional expansion of `hilbertLogTanKernel`. -/
theorem hilbertLogTanKernel_def (T t s : ℝ) : hilbertLogTanKernel T t s = -(1 / π) *
    Real.log (Real.tan (π * (s + t) / (4 * T)) * Real.tan (π * |t - s| / (4 * T))) := by
  rw [hilbertLogTanKernel]
/-- Symmetry `K_T(t, s) = K_T(s, t)` of the logarithmic-tangent kernel. -/
theorem hilbertLogTanKernel_symm (T t s : ℝ) :
    hilbertLogTanKernel T t s = hilbertLogTanKernel T s t := by
  simp only [hilbertLogTanKernel_def, add_comm s t, abs_sub_comm t s]

/-- Strict positivity `K_T(t, s) > 0` for distinct `t, s \in (0, T)`. -/
theorem hilbertLogTanKernel_pos {T t s : ℝ} (hT : 0 < T) (ht : t ∈ Set.Ioo 0 T)
    (hs : s ∈ Set.Ioo 0 T) (hne : t ≠ s) : 0 < hilbertLogTanKernel T t s := by
  set α := π * (s + t) / (4 * T); set β := π * |t - s| / (4 * T)
  have hsum : s + t + |t - s| < 2 * T := by
    rcases abs_cases (t - s) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [ht.2, hs.2]
  have hαβ : α + β < π / 2 := by
    dsimp [α, β]; rw [← add_div, ← mul_add]
    exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])
  have hα : 0 < α := div_pos (mul_pos Real.pi_pos (by linarith [ht.1, hs.1])) (by positivity)
  have hβ : 0 < β := by have := abs_pos.mpr (sub_ne_zero.mpr hne); positivity
  have htβ := Real.tan_pos_of_pos_of_lt_pi_div_two hβ (by linarith)
  have htan_lt : Real.tan α < (Real.tan β)⁻¹ := Real.tan_pi_div_two_sub β ▸
    Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  rw [hilbertLogTanKernel_def]; exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity))
    (Real.log_neg (mul_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hα (by linarith)) htβ)
      ((mul_lt_mul_of_pos_right htan_lt htβ).trans_eq (inv_mul_cancel₀ htβ.ne')))

open Real (cos log sin sqrt tan)

private lemma halfIntCosFun_eq (T : ℝ) (k : ℕ) (t : ℝ) :
    halfIntCosFun T k t = sqrt (2 / T) * cos (halfIntFreq T k * t) := by
  let ω := halfIntFreq T k; let c := sqrt (2 / T)
  let s x := halfIntSinFun T k x - c * sin (ω * x)
  let g x := halfIntCosFun T k x - c * cos (ω * x)
  have hs x : HasDerivAt s (ω * g x) x := ((hasDerivAt_halfIntSinFun T k x).sub
    (((hasDerivAt_id x).const_mul ω).sin.const_mul c)).congr_deriv (by dsimp [g]; ring)
  have hg x : HasDerivAt g (-(ω * s x)) x := ((hasDerivAt_halfIntCosFun T k x).sub
    (((hasDerivAt_id x).const_mul ω).cos.const_mul c)).congr_deriv (by dsimp [s]; ring)
  have hL x : HasDerivAt (fun y : ℝ ↦ s y ^ 2 + g y ^ 2) 0 x :=
    (((hs x).fun_pow 2).add ((hg x).fun_pow 2)).congr_deriv (by ring)
  have h0 : s t ^ 2 + g t ^ 2 = 0 := (is_const_of_deriv_eq_zero
    (fun x ↦ (hL x).differentiableAt) (fun x ↦ (hL x).deriv) t 0).trans (by simp [s, g, c])
  exact sub_eq_zero.mp (by nlinarith [sq_nonneg (s t), sq_nonneg (g t)])
private lemma abs_halfIntCosFun_le (T : ℝ) (k : ℕ) (t : ℝ) :
    |halfIntCosFun T k t| ≤ sqrt (2 / T) := by
  rw [halfIntCosFun_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)
private lemma summable_odd_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c : ℝ) :
    Summable (fun k : ℕ ↦ c * r ^ (2 * k + 1)) :=
  ((summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left (c * r)).congr
    fun k ↦ by rw [pow_add, pow_one, pow_mul]; ring
private lemma quad_cos_bounds {x θ : ℝ} (hx : |x| < 1) :
    0 < 1 + 2 * x * cos θ + x ^ 2 ∧ 0 < 1 - 2 * x * cos θ + x ^ 2 := by
  have hab : |2 * x * cos θ| ≤ 2 * |x| := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one θ)
  have h1 : 0 < (1 - |x|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hx)
  exact ⟨h1.trans_le (by nlinarith [sq_abs x, neg_le_of_abs_le hab]),
    h1.trans_le (by nlinarith [sq_abs x, le_of_abs_le hab])⟩
private noncomputable def poissonLog (r θ : ℝ) : ℝ :=
  log ((1 + 2 * r * cos θ + r ^ 2) / (1 - 2 * r * cos θ + r ^ 2))
private lemma hasSum_oddCos_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasSum (fun k : ℕ ↦ r ^ (2 * k + 1) * cos ((2 * (k : ℝ) + 1) * θ) / (2 * (k : ℝ) + 1))
      ((1 / 4 : ℝ) * poissonLog r θ) := by
  let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz : ‖z‖ < 1 := by simpa [z, abs_of_nonneg hr0] using hr1
  have hodd : HasSum (fun k : ℕ ↦ 2 * z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℂ))
      (Complex.log (1 + z) - Complex.log (1 - z)) := by
    have hsub := (Complex.hasSum_taylorSeries_neg_log hz).sub
      (Complex.hasSum_taylorSeries_neg_log (norm_neg z ▸ hz))
    rw [sub_neg_eq_add, sub_neg_eq_add, add_comm, ← sub_eq_add_neg] at hsub
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun _ _ h ↦ by dsimp at h; omega
    refine ((hinj.hasSum_iff fun n hn ↦ ?_).mpr hsub).congr_fun fun k ↦ ?_
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, pow_mul, pow_mul, neg_sq, sub_self]
      · exact (hn ⟨m, rfl⟩).elim
    · rw [Function.comp_apply, (odd_two_mul_add_one k).neg_pow]; ring
  have hns_p : ‖1 + z‖ ^ 2 = 1 + 2 * r * cos θ + r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  have hns_m : ‖1 - z‖ ^ 2 = 1 - 2 * r * cos θ + r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
  have hbd := quad_cos_bounds (θ := θ) (abs_lt.mpr ⟨by linarith, hr1⟩)
  have hrhs : Complex.reCLM (Complex.log (1 + z) - Complex.log (1 - z)) =
      (1 / 2 : ℝ) * poissonLog r θ := by
    dsimp only [Complex.reCLM_apply, poissonLog]
    rw [Complex.sub_re, Complex.log_re, Complex.log_re, ← hns_p, ← hns_m,
      Real.log_div (hns_p ▸ hbd.1).ne' (hns_m ▸ hbd.2).ne', Real.log_pow, Real.log_pow]
    push_cast; ring
  have hre := (Complex.reCLM.hasSum hodd).mul_left (1 / 2 : ℝ); rw [hrhs] at hre
  refine (hre.congr_fun fun k ↦ ?_).trans_eq (by ring); dsimp only [Complex.reCLM_apply]
  rw [show (2 : ℂ) * z ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℂ) = (((2 * r ^ (2 * k + 1) : ℝ) : ℂ) *
      Complex.exp (((2 * (k : ℝ) + 1) * θ : ℝ) * Complex.I)) / ((2 * (k : ℝ) + 1 : ℝ) : ℂ) by
      dsimp only [z]; rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]; push_cast; ring,
    Complex.div_ofReal_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring
private noncomputable def radialLogKernel (T r t s : ℝ) : ℝ := (1 / (2 * π)) *
  (poissonLog r (π * |t - s| / (2 * T)) + poissonLog r (π * (t + s) / (2 * T)))
private lemma hasSum_radialLogKernel {T r : ℝ} (hT : 0 < T) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (t s : ℝ) : HasSum (fun k : ℕ ↦ r ^ (2 * k + 1) * (halfIntFreq T k)⁻¹ *
      halfIntCosFun T k t * halfIntCosFun T k s) (radialLogKernel T r t s) := by
  let α := π * (t - s) / (2 * T); let β := π * (t + s) / (2 * T)
  have hcos_abs : cos (π * |t - s| / (2 * T)) = cos α := by
    rcases abs_cases (t - s) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, show π * -(t - s) / (2 * T) = -α by dsimp [α]; ring, Real.cos_neg]
  have hrk : (2 / π) * ((1 / 4 : ℝ) * poissonLog r α) +
      (2 / π) * ((1 / 4 : ℝ) * poissonLog r β) = radialLogKernel T r t s := by
    dsimp only [radialLogKernel, poissonLog]; rw [hcos_abs]; ring
  refine (hrk ▸ ((hasSum_oddCos_div hr0 hr1 α).mul_left (2 / π)).add
    ((hasSum_oddCos_div hr0 hr1 β).mul_left (2 / π))).congr_fun fun k ↦ (?_ : _ = _).symm
  have h2 : cos (halfIntFreq T k * t) * cos (halfIntFreq T k * s) =
      (cos ((2 * (k : ℝ) + 1) * α) + cos ((2 * (k : ℝ) + 1) * β)) / 2 := by
    have h := Real.two_mul_cos_mul_cos (halfIntFreq T k * t) (halfIntFreq T k * s)
    rw [show halfIntFreq T k * t - halfIntFreq T k * s = (2 * (k : ℝ) + 1) * α by
        dsimp [α]; rw [halfIntFreq_def]; ring,
      show halfIntFreq T k * t + halfIntFreq T k * s = (2 * (k : ℝ) + 1) * β by
        dsimp [β]; rw [halfIntFreq_def]; ring] at h; linarith
  rw [halfIntCosFun_eq, halfIntCosFun_eq, mul_assoc (r ^ _ * _), mul_mul_mul_comm (sqrt (2 / T)),
    Real.mul_self_sqrt (by positivity), h2, halfIntFreq_def, inv_div]
  ring_nf; field_simp [hT.ne', Real.pi_ne_zero]
private lemma intervalIntegrable_iff_Ioo {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} :
    IntervalIntegrable f volume 0 T ↔ IntegrableOn f (Ioo 0 T) volume := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT, IntegrableOn,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; rfl
private lemma lp_abs_intervalIntegrable {T : ℝ} (hT : 0 < T) (u : L2Interval T) :
    IntervalIntegrable (fun t : ℝ ↦ |(u : ℝ → ℝ) t|) volume 0 T := by
  rw [intervalIntegrable_iff_Ioo hT.le, IntegrableOn]
  have : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  exact ((Lp.memLp u).integrable one_le_two).norm
private lemma lp_aemeas_uIoc {T : ℝ} (hT : 0 < T) (u : L2Interval T) :
    AEStronglyMeasurable (u : ℝ → ℝ) (volume.restrict (Ι 0 T)) := by
  rw [uIoc_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact Lp.aestronglyMeasurable u
private lemma radialLogKernel_inner_hasSum {T r : ℝ} (hT : 0 < T) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (g : L2Interval T) (t : ℝ) :
    HasSum (fun k : ℕ ↦ r ^ (2 * k + 1) * (halfIntFreq T k)⁻¹ * (halfIntCosBasis hT).repr g k *
      halfIntCosFun T k t) (∫ s in (0 : ℝ)..T, radialLogKernel T r t s * (g : ℝ → ℝ) s) := by
  have hk_bd (k : ℕ) (s : ℝ) : |r ^ (2 * k + 1) * (halfIntFreq T k)⁻¹ * halfIntCosFun T k t *
      halfIntCosFun T k s| ≤ (4 / π) * r ^ (2 * k + 1) := by
    have h1 := inv_halfIntFreq_le hT k; have h2 := abs_halfIntCosFun_le T k t
    have h3 := abs_halfIntCosFun_le T k s; have hrp := pow_nonneg hr0 (2 * k + 1)
    simp only [abs_mul, abs_of_nonneg hrp, abs_of_pos (inv_pos.mpr (halfIntFreq_pos hT k))]
    calc _ ≤ r ^ (2 * k + 1) * (2 * T / π) * sqrt (2 / T) * sqrt (2 / T) := by gcongr
      _ = (4 / π) * r ^ (2 * k + 1) := by
        rw [mul_assoc (r ^ _ * _), Real.mul_self_sqrt (by positivity)]
        field_simp [hT.ne', Real.pi_ne_zero]; ring
  have hk_cont (k : ℕ) : Continuous fun s ↦
      r ^ (2 * k + 1) * (halfIntFreq T k)⁻¹ * halfIntCosFun T k t * halfIntCosFun T k s := by
    fun_prop
  refine (intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k s ↦ ((4 / π) * r ^ (2 * k + 1)) * |(g : ℝ → ℝ) s|)
    (fun k ↦ (hk_cont k).aestronglyMeasurable.fun_mul (lp_aemeas_uIoc hT g))
    (fun k ↦ Eventually.of_forall fun s _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hk_bd k s) (abs_nonneg _))
    (Eventually.of_forall fun _ _ ↦ (summable_odd_pow hr0 hr1 _).mul_right _) (by
      simpa only [tsum_mul_right] using
        (lp_abs_intervalIntegrable hT g).const_mul (∑' k : ℕ, (4 / π) * r ^ (2 * k + 1)))
    (Eventually.of_forall fun s _ ↦ (hasSum_radialLogKernel hT hr0 hr1 t s).mul_right _)
    ).congr_fun fun k ↦ ?_
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul, mul_comm (halfIntCosFun T k _),
    ← halfIntCosBasis_repr_apply hT g k]
private lemma integral_radialLogKernel_eq_tsum {T r : ℝ} (hT : 0 < T) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f g : L2Interval T) : ∑' k : ℕ, r ^ (2 * k + 1) * (halfIntFreq T k)⁻¹ *
      ((halfIntCosBasis hT).repr f k * (halfIntCosBasis hT).repr g k) = ∫ t in (0 : ℝ)..T,
      (f : ℝ → ℝ) t * ∫ s in (0 : ℝ)..T, radialLogKernel T r t s * (g : ℝ → ℝ) s := by
  let M : ℝ := (2 * T / π) * sqrt (2 / T) * ‖g‖
  have hcont (k : ℕ) : Continuous fun t ↦
      r ^ (2 * k + 1) * (halfIntFreq T k)⁻¹ * (halfIntCosBasis hT).repr g k *
        halfIntCosFun T k t := by fun_prop
  have houter := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k t ↦ (M * r ^ (2 * k + 1)) * |(f : ℝ → ℝ) t|)
    (fun k ↦ (lp_aemeas_uIoc hT f).fun_mul (hcont k).aestronglyMeasurable)
    (fun k ↦ Eventually.of_forall fun t _ ↦ by
      have hg_k : |(halfIntCosBasis hT).repr g k| ≤ ‖g‖ := by
        simpa [Real.norm_eq_abs, (halfIntCosBasis hT).repr.norm_map] using
          lp.norm_apply_le_norm (by simp) ((halfIntCosBasis hT).repr g) k
      have h1 := inv_halfIntFreq_le hT k; have h2 := abs_halfIntCosFun_le T k t
      have hrp := pow_nonneg hr0 (2 * k + 1)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hrp,
        abs_of_pos (inv_pos.mpr (halfIntFreq_pos hT k)), mul_comm |(f : ℝ → ℝ) t|]
      exact mul_le_mul_of_nonneg_right ((by gcongr : r ^ (2 * k + 1) * (halfIntFreq T k)⁻¹ *
        |(halfIntCosBasis hT).repr g k| * |halfIntCosFun T k t| ≤ r ^ (2 * k + 1) * (2 * T / π) *
        ‖g‖ * sqrt (2 / T)).trans_eq (by dsimp only [M]; ring)) (abs_nonneg _))
    (Eventually.of_forall fun _ _ ↦ (summable_odd_pow hr0 hr1 M).mul_right _) (by
      simpa only [tsum_mul_right] using
        (lp_abs_intervalIntegrable hT f).const_mul (∑' k : ℕ, M * r ^ (2 * k + 1)))
    (Eventually.of_forall fun t _ ↦ (radialLogKernel_inner_hasSum hT hr0 hr1 g t).mul_left _)
  symm; refine houter.tsum_eq.symm.trans (tsum_congr fun k ↦ ?_)
  simp_rw [mul_comm ((f : ℝ → ℝ) _), mul_assoc, intervalIntegral.integral_const_mul,
    mul_comm (halfIntCosFun T k _), ← halfIntCosBasis_repr_apply hT f k]; ring
private lemma abs_log_poisson_ratio_le {r θ δ : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1) (hδ : 0 < δ)
    (hsin : δ ≤ sin (θ / 2)) (hcos : δ ≤ cos (θ / 2)) :
    |poissonLog r θ| ≤ 2 * |log (2 * δ ^ 2)| + 2 * log 4 := by
  dsimp only [poissonLog]
  have hcos_b : |2 * r * cos θ| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (by linarith)]
    nlinarith [Real.abs_cos_le_one θ]
  have hdbl := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hdbl
  have hA_lo : 2 * δ ^ 2 ≤ 1 + 2 * r * cos θ + r ^ 2 := by
    have := pow_le_pow_left₀ hδ.le hcos 2; nlinarith [sq_nonneg (1 - r), sq_nonneg (cos (θ / 2))]
  have hB_lo : 2 * δ ^ 2 ≤ 1 - 2 * r * cos θ + r ^ 2 := by
    have := pow_le_pow_left₀ hδ.le hsin 2
    nlinarith [sq_nonneg (1 - r), sq_nonneg (sin (θ / 2)), Real.sin_sq_add_cos_sq (θ / 2)]
  have ha : 0 < 2 * δ ^ 2 := by positivity
  have h4 : 0 < log 4 := Real.log_pos (by norm_num)
  have hlog_bd (X : ℝ) (h1 : 2 * δ ^ 2 ≤ X) (h2 : X ≤ 4) :
      |log X| ≤ |log (2 * δ ^ 2)| + log 4 := by
    rcases le_or_gt 1 X with hX | hX
    · rw [abs_of_nonneg (Real.log_nonneg hX)]
      exact (Real.log_le_log (by positivity) h2).trans (le_add_of_nonneg_left (abs_nonneg _))
    · rw [abs_of_neg (Real.log_neg (ha.trans_le h1) hX)]
      linarith [Real.log_le_log ha h1, neg_le_abs (log (2 * δ ^ 2))]
  rw [Real.log_div (ha.trans_le hA_lo).ne' (ha.trans_le hB_lo).ne']
  exact (abs_sub _ _).trans <| by
    linarith [hlog_bd _ hA_lo (by nlinarith [le_of_abs_le hcos_b]),
      hlog_bd _ hB_lo (by nlinarith [neg_le_of_abs_le hcos_b])]
private lemma sin_cos_half_ge_of_bounds {T u δ : ℝ} (hT : 0 < T) (hδ : 0 ≤ δ) (hu1 : δ ≤ u)
    (hu2 : u ≤ 2 * T - δ) : δ / (2 * T) ≤ sin (π * u / (4 * T)) ∧
      δ / (2 * T) ≤ cos (π * u / (4 * T)) := by
  have h1 : 0 ≤ π * u / (4 * T) := by have := hδ.trans hu1; positivity
  have h2 : π * u / (4 * T) ≤ π / 2 := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith : u ≤ 2 * T) Real.pi_pos.le) (by positivity)).trans_eq
    (by field_simp [hT.ne']; ring)
  refine ⟨((div_le_div_of_nonneg_right hu1 (by positivity)).trans_eq
    (by field_simp [hT.ne', Real.pi_ne_zero]; ring)).trans (Real.mul_le_sin h1 h2), ?_⟩
  rw [← Real.sin_pi_div_two_sub]; exact ((div_le_div_of_nonneg_right (by linarith : δ ≤ 2 * T - u)
    (by positivity)).trans_eq (by field_simp [hT.ne', Real.pi_ne_zero]; ring)).trans
    (Real.mul_le_sin (by linarith) (by linarith))
private lemma abs_radialLogKernel_le {T r t s : ℝ} (hT : 0 < T) (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (ht : t ∈ Ioo 0 T) (hs : s ∈ Ioo 0 T) (hne : t ≠ s) : |radialLogKernel T r t s| ≤
      (1 / (2 * π)) * (8 * |log (|t - s|)| + 4 * |log (2 * T ^ 2)| + 4 * log 4) := by
  have hts_pos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hts_le_T : |t - s| ≤ T :=
    abs_sub_le_iff.mpr ⟨by linarith [ht.2, hs.1], by linarith [hs.2, ht.1]⟩
  have hts_sum : |t - s| ≤ t + s ∧ t + s ≤ 2 * T - |t - s| := by
    rcases abs_cases (t - s) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      exact ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hdiv x : π * x / (2 * T) / 2 = π * x / (4 * T) := by ring
  have hsc1 := sin_cos_half_ge_of_bounds hT hts_pos.le le_rfl (by linarith)
  have hsc2 := sin_cos_half_ge_of_bounds hT hts_pos.le hts_sum.1 hts_sum.2
  have hb1 := abs_log_poisson_ratio_le hr0 hr1 (by positivity : 0 < |t - s| / (2 * T))
    (hdiv _ ▸ hsc1.1) (hdiv _ ▸ hsc1.2)
  have hb2 := abs_log_poisson_ratio_le hr0 hr1 (by positivity : 0 < |t - s| / (2 * T))
    (hdiv _ ▸ hsc2.1) (hdiv _ ▸ hsc2.2)
  have hlog : |log (2 * (|t - s| / (2 * T)) ^ 2)| ≤ 2 * |log (|t - s|)| + |log (2 * T ^ 2)| := by
    rw [show 2 * (|t - s| / (2 * T)) ^ 2 = |t - s| ^ 2 / (2 * T ^ 2) by ring,
      Real.log_div (sq_pos_of_pos hts_pos).ne' (by positivity), Real.log_pow]
    push_cast; exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_pos two_pos])
  dsimp only [radialLogKernel]; rw [abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (by positivity)
private lemma memLp_one_add_abs_log_sub {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ioo 0 T) :
    MemLp (fun s : ℝ ↦ 1 + |log (|t - s|)|) 2 (volume.restrict (Ioo 0 T)) ∧
      ∫ s in Ioo 0 T, (1 + |log (|t - s|)|) ^ 2 ≤
        2 * (T * (1 + (log T) ^ 2) + 32 * ∫ u in (0 : ℝ)..T, u ^ (-(1 / 2 : ℝ))) := by
  let p : ℝ := -(1 / 2 : ℝ)
  have hb (a b : ℝ) : IntervalIntegrable (fun x : ℝ ↦ x ^ p) volume a b :=
    intervalIntegrable_rpow' (by norm_num)
  have hi_l : IntervalIntegrable (fun s : ℝ ↦ |t - s| ^ p) volume 0 t :=
    ((by simpa using ((hb 0 t).comp_sub_left t).symm : IntervalIntegrable
      (fun x ↦ (t - x) ^ p) volume 0 t).congr fun _ hs ↦ by
        rw [uIoc_of_le ht.1.le] at hs; rw [abs_of_nonneg (sub_nonneg.mpr hs.2)])
  have hi_r : IntervalIntegrable (fun s : ℝ ↦ |t - s| ^ p) volume t T :=
    ((by simpa using (hb 0 (T - t)).comp_sub_right t : IntervalIntegrable
      (fun x ↦ (x - t) ^ p) volume t T).congr fun _ hs ↦ by
        rw [uIoc_of_le ht.2.le] at hs; rw [abs_of_nonpos (sub_nonpos.mpr hs.1.le), neg_sub])
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] fun u : ℝ ↦ u ^ p := (ae_restrict_iff'
    measurableSet_Ioc).mpr (Eventually.of_forall fun _ hu ↦ Real.rpow_nonneg hu.1.le _)
  have h_rpow_bd : ∫ s in (0 : ℝ)..T, |t - s| ^ p ≤ 2 * ∫ u in (0 : ℝ)..T, u ^ p := by
    have hl : ∫ s in (0 : ℝ)..t, |t - s| ^ p = ∫ u in (0 : ℝ)..t, u ^ p :=
      (integral_congr (g := fun s ↦ (t - s) ^ p) fun s hs ↦ by
        rw [uIcc_of_le ht.1.le] at hs; rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]).trans
        (by rw [integral_comp_sub_left (fun u : ℝ ↦ u ^ p) t, sub_self, sub_zero])
    have hr : ∫ s in t..T, |t - s| ^ p = ∫ u in (0 : ℝ)..(T - t), u ^ p :=
      (integral_congr (g := fun s ↦ (s - t) ^ p) fun s hs ↦ by
        rw [uIcc_of_le ht.2.le] at hs; rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]).trans
        (by rw [integral_comp_sub_right (fun u : ℝ ↦ u ^ p) t, sub_self])
    rw [← integral_add_adjacent_intervals hi_l hi_r, hl, hr]
    linarith [integral_mono_interval le_rfl ht.1.le ht.2.le hnn (hb 0 T),
      integral_mono_interval le_rfl (sub_nonneg.mpr ht.2.le) (by linarith [ht.1]) hnn (hb 0 T)]
  have hmeas : Measurable (fun s : ℝ ↦ 1 + |log (|t - s|)|) := measurable_const.add
    (continuous_abs.measurable.comp (Real.measurable_log.comp
      (continuous_abs.comp (continuous_const.sub continuous_id)).measurable))
  have hpt_sq (s : ℝ) (hs : s ∈ Ioo 0 T) : (1 + |log (|t - s|)|) ^ 2 ≤
      2 * (1 + (log T) ^ 2) + 32 * |t - s| ^ p := by
    have hsq1 : (1 + |log (|t - s|)|) ^ 2 ≤ 2 * (1 + (log (|t - s|)) ^ 2) := by
      nlinarith [sq_nonneg (1 - |log (|t - s|)|), sq_abs (log (|t - s|))]
    rcases eq_or_ne t s with rfl | hne
    · simp [p]; linarith [sq_nonneg (log T)]
    have hu0 : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have huT : |t - s| < T :=
      abs_sub_lt_iff.mpr ⟨by linarith [ht.2, hs.1], by linarith [hs.2, ht.1]⟩
    rcases le_or_gt (|t - s|) 1 with hu1 | hu1
    · have hle : |log (|t - s|)| ≤ 4 * |t - s| ^ (-(1 / 4 : ℝ)) := by
        rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1), ← Real.log_inv]
        exact (Real.log_le_rpow_div (inv_nonneg.mpr hu0.le) (by norm_num : (0 : ℝ) < 1 / 4)
          ).trans_eq (by rw [Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le]; ring)
      have hpow : (4 * |t - s| ^ (-(1 / 4 : ℝ))) ^ 2 = 16 * |t - s| ^ p := by
        rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hu0.le]; norm_num [p]
      rw [← sq_abs (log (|t - s|))] at hsq1
      linarith [pow_le_pow_left₀ (abs_nonneg _) hle 2, sq_nonneg (log T)]
    · linarith [pow_le_pow_left₀ (Real.log_nonneg hu1.le) (Real.log_le_log hu0 huT.le) 2,
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (Real.rpow_nonneg hu0.le p)]
  have hc : IntegrableOn (fun _ : ℝ ↦ 2 * (1 + (log T) ^ 2)) (Ioo 0 T) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hrpow : IntegrableOn (fun s : ℝ ↦ 32 * |t - s| ^ p) (Ioo 0 T) volume :=
    (intervalIntegrable_iff_Ioo hT.le).mp ((hi_l.trans hi_r).const_mul 32)
  have hi_sq : Integrable (fun s : ℝ ↦ (1 + |log (|t - s|)|) ^ 2) (volume.restrict (Ioo 0 T)) :=
    (hc.add hrpow).mono' (hmeas.pow_const 2).aestronglyMeasurable (ae_restrict_of_forall_mem
      measurableSet_Ioo fun s hs ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_sq s hs)
  refine ⟨(memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).mpr hi_sq, ?_⟩
  have hmono := setIntegral_mono_on hi_sq (hc.add hrpow) measurableSet_Ioo hpt_sq
  simp only [Pi.add_apply] at hmono
  rw [MeasureTheory.integral_add hc hrpow, MeasureTheory.integral_const_mul 32 _,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hT.le, sub_zero,
    (show ∫ s in Ioo 0 T, |t - s| ^ p = ∫ s in (0 : ℝ)..T, |t - s| ^ p by
      rw [integral_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc])] at hmono; linarith
private lemma tendsto_radialSeq :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))
    ).div_atTop (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
private lemma tendsto_radialLogKernel {T t s : ℝ} (hT : 0 < T) (ht : t ∈ Ioo 0 T)
    (hs : s ∈ Ioo 0 T) (hne : t ≠ s) :
    Tendsto (fun n : ℕ ↦ radialLogKernel T (1 - 1 / ((n : ℝ) + 2)) t s) atTop
      (𝓝 (hilbertLogTanKernel T t s)) := by
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hterm {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) π) :
      Tendsto (fun n : ℕ ↦ poissonLog (r n) θ) atTop (𝓝 (-2 * log (tan (θ / 2)))) := by
    have hs_pos : 0 < sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
      (by linarith [hθ.2, Real.pi_pos])
    have hc_pos : 0 < cos (θ / 2) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have hdbl := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hdbl
    have hnum : 4 * cos (θ / 2) ^ 2 = 1 + 2 * 1 * cos θ + (1 : ℝ) ^ 2 := by linarith
    have hden : 4 * sin (θ / 2) ^ 2 = 1 - 2 * 1 * cos θ + (1 : ℝ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    have hlg : log ((4 * cos (θ / 2) ^ 2) / (4 * sin (θ / 2) ^ 2)) = -2 * log (tan (θ / 2)) := by
      rw [show (4 * cos (θ / 2) ^ 2) / (4 * sin (θ / 2) ^ 2) = (tan (θ / 2)) ^ (-2 : ℤ) by
        rw [Real.tan_eq_sin_div_cos, zpow_neg, zpow_two]; field_simp [hs_pos.ne', hc_pos.ne'],
        Real.log_zpow]; ring
    refine hlg ▸ (Real.continuousAt_log (by positivity)).tendsto.comp
      (Tendsto.div (hnum ▸ (tendsto_const_nhds.add ((tendsto_radialSeq.const_mul 2).mul_const
        _)).add (tendsto_radialSeq.pow 2)) (hden ▸ (tendsto_const_nhds.sub
        ((tendsto_radialSeq.const_mul 2).mul_const _)).add (tendsto_radialSeq.pow 2))
        (by positivity))
  have hts_pos : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hts_lt : |t - s| < 2 * T :=
    abs_sub_lt_iff.mpr ⟨by linarith [ht.2, hs.1], by linarith [hs.2, ht.1]⟩
  have hθ {x} (hx0 : 0 < x) (hxT : x < 2 * T) : π * x / (2 * T) ∈ Ioo (0 : ℝ) π :=
    ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])⟩
  have htan {x} (hx0 : 0 < x) (hxT : x < 2 * T) : 0 < tan (π * x / (4 * T)) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos]))
  have hlim_eq : (1 / (2 * π)) * (-2 * log (tan ((π * |t - s| / (2 * T)) / 2)) +
      -2 * log (tan ((π * (t + s) / (2 * T)) / 2))) = hilbertLogTanKernel T t s := by
    rw [show π * |t - s| / (2 * T) / 2 = π * |t - s| / (4 * T) by ring,
      show π * (t + s) / (2 * T) / 2 = π * (s + t) / (4 * T) by ring, hilbertLogTanKernel_def,
      Real.log_mul (htan (by linarith [ht.1, hs.1]) (by linarith [ht.2, hs.2])).ne'
        (htan hts_pos hts_lt).ne']; ring
  exact hlim_eq ▸ ((hterm (hθ hts_pos hts_lt)).add
    (hterm (hθ (by linarith [ht.1, hs.1]) (by linarith [ht.2, hs.2])))).const_mul (1 / (2 * π))

/-- Logarithmic-tangent integral representation of
`\langle \partial_t u, \mathcal{H}_T z \rangle_{(0, T)}` for `u, z \in H^1_{0,}(0, T)`. -/
theorem inner_deriv_modifiedHilbert_eq_log_tan_integral {T : ℝ} (hT : 0 < T)
    (u z : H1LeftZero hT) :
    timeDerivHHalfInterval hT (h1LeftZeroToHHalf hT u)
        (modifiedHilbertHHalfInterval hT (h1LeftZeroToHHalf hT z)) =
      ∫ t in (0 : ℝ)..T, (u.derivVal : ℝ → ℝ) t *
        ∫ s in (0 : ℝ)..T, hilbertLogTanKernel T t s * (z.derivVal : ℝ → ℝ) s := by
  let f := u.derivVal; let g := z.derivVal
  let cf := (halfIntCosBasis hT).repr f; let cg := (halfIntCosBasis hT).repr g
  have hlhs : timeDerivHHalfInterval hT (h1LeftZeroToHHalf hT u) (modifiedHilbertHHalfInterval hT
      (h1LeftZeroToHHalf hT z)) = ∑' k : ℕ, (halfIntFreq T k)⁻¹ * (cf k * cg k) := by
    rw [timeDerivHHalfInterval_apply, (modifiedHilbertHHalfInterval hT).inner_map_map,
      HHalfLeftZero.inner_eq, h1LeftZeroToHHalf_halfVal, h1LeftZeroToHHalf_halfVal,
      (modifiedHilbert hT).symm.inner_map_map, ← (halfIntCosBasis hT).repr.inner_map_map,
      lp.inner_eq_tsum]; refine tsum_congr fun k ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, halfIntCosBasis_repr_halfInvCosCLM]
    rw [← mul_assoc, mul_right_comm ((sqrt (halfIntFreq T k))⁻¹), mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (halfIntFreq_pos hT k).le]; ring
  rw [hlhs]; let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr_bounds (n : ℕ) : 1 / 2 ≤ r n ∧ r n < 1 := ⟨by
    have := one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n] :
      (2 : ℝ) ≤ (n : ℝ) + 2); dsimp [r]; linarith, sub_lt_self 1 (by positivity)⟩
  have hlhs_lim : Tendsto (fun n : ℕ ↦ ∑' k : ℕ, (r n) ^ (2 * k + 1) * (halfIntFreq T k)⁻¹ *
      (cf k * cg k)) atTop (𝓝 (∑' k : ℕ, (halfIntFreq T k)⁻¹ * (cf k * cg k))) := by
    refine tendsto_tsum_of_dominated_convergence ((((hasSum_sq_halfIntCosBasis_repr hT f
      ).summable.add (hasSum_sq_halfIntCosBasis_repr hT g).summable).div_const 2).mul_left
      (2 * T / π)) (fun k ↦ by simpa using ((tendsto_radialSeq.pow (2 * k + 1)).mul_const
      ((halfIntFreq T k)⁻¹ * (cf k * cg k))).congr fun n ↦ by ring)
      (Eventually.of_forall fun n k ↦ ?_)
    have hrn := hr_bounds n; have hω := halfIntFreq_pos hT k
    have hfg : |cf k * cg k| ≤ (cf k ^ 2 + cg k ^ 2) / 2 := abs_le.mpr
      ⟨by nlinarith [sq_nonneg (cf k + cg k)], by nlinarith [sq_nonneg (cf k - cg k)]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by linarith [hrn.1]) _),
      abs_of_pos (inv_pos.mpr hω)]
    exact (mul_le_mul (mul_le_mul (pow_le_one₀ (by linarith [hrn.1]) hrn.2.le)
      (inv_halfIntFreq_le hT k) (inv_pos.mpr hω).le zero_le_one) hfg
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  let A := 4 * |log (2 * T ^ 2)| + 4 * log 4; let C_T := (8 + A) / (2 * π)
  let K_dom t s := C_T * (1 + |log (|t - s|)|)
  have hA_nn : 0 ≤ A := by have := Real.log_pos (by norm_num : (1 : ℝ) < 4); positivity
  have hK_dom_bound (n : ℕ) {t} (ht : t ∈ Ioo 0 T) {s} (hs : s ∈ Ioo 0 T) (hne : t ≠ s) :
      |radialLogKernel T (r n) t s| ≤ K_dom t s := by
    refine (abs_radialLogKernel_le hT (hr_bounds n).1 (hr_bounds n).2 ht hs hne).trans ?_
    dsimp only [K_dom, C_T]; rw [one_div_mul_eq_div, div_mul_eq_mul_div]; gcongr
    dsimp [A]; nlinarith [abs_nonneg (log (|t - s|))]
  let M₀ := 2 * (T * (1 + (log T) ^ 2) + 32 * ∫ u in (0 : ℝ)..T, u ^ (-(1 / 2 : ℝ)))
  have hM0_const : 0 ≤ M₀ := mul_nonneg two_pos.le (add_nonneg
    (mul_nonneg hT.le (by positivity))
    (mul_nonneg (by norm_num) (integral_nonneg hT.le fun u hu ↦ Real.rpow_nonneg hu.1 _)))
  let M_T := C_T * sqrt M₀ * ‖g‖; have hMT_nn : 0 ≤ M_T := by positivity
  have hK_lp {t} (ht : t ∈ Ioo 0 T) := (memLp_one_add_abs_log_sub hT ht).1.const_mul C_T
  have hgi_Ioo {t} (ht : t ∈ Ioo 0 T) := (hK_lp ht).integrable_mul (Lp.memLp g).norm
  have hae_Ioo (t : ℝ) : ∀ᵐ s ∂volume, s ∈ Ι 0 T → s ∈ Ioo 0 T ∧ t ≠ s := by
    rw [uIoc_of_le hT.le]; filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t),
      compl_mem_ae_iff.mpr (measure_singleton T)] with s hsne hsT hsIoc
    exact ⟨⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hsT⟩, fun h ↦ hsne h.symm⟩
  have hkr_cont (n : ℕ) (t : ℝ) : Continuous (fun s : ℝ ↦ radialLogKernel T (r n) t s) := by
    have hbd θ := quad_cos_bounds (x := r n) (θ := θ)
      (abs_lt.mpr ⟨by linarith [(hr_bounds n).1], (hr_bounds n).2⟩)
    refine continuous_const.mul (Continuous.add ?_ ?_) <;> exact Continuous.log
      (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ (hbd _).2.ne')
      fun _ ↦ div_ne_zero (hbd _).1.ne' (hbd _).2.ne'
  have hinner_tendsto {t} (ht : t ∈ Ioo 0 T) :
      Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..T, radialLogKernel T (r n) t s * (g : ℝ → ℝ) s)
        atTop (𝓝 (∫ s in (0 : ℝ)..T, hilbertLogTanKernel T t s * (g : ℝ → ℝ) s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ K_dom t s * |(g : ℝ → ℝ) s|)
      (Eventually.of_forall fun n ↦ (hkr_cont n t).aestronglyMeasurable.fun_mul
        (lp_aemeas_uIoc hT g))
      (Eventually.of_forall fun n ↦ ?_) ((intervalIntegrable_iff_Ioo hT.le).mpr (hgi_Ioo ht)) ?_
    · filter_upwards [hae_Ioo t] with s hs hsIoc; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hK_dom_bound n ht (hs hsIoc).1 (hs hsIoc).2) (abs_nonneg _)
    · filter_upwards [hae_Ioo t] with s hs hsIoc
      exact (tendsto_radialLogKernel hT ht (hs hsIoc).1 (hs hsIoc).2).mul_const _
  have hinner_bd (n : ℕ) {t} (ht : t ∈ Ioo 0 T) :
      |∫ s in (0 : ℝ)..T, radialLogKernel T (r n) t s * (g : ℝ → ℝ) s| ≤ M_T := by
    have hpt : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
        ‖radialLogKernel T (r n) t s * (g : ℝ → ℝ) s‖ ≤ K_dom t s * |(g : ℝ → ℝ) s| := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))] with s hs hst
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hK_dom_bound n ht hs (Ne.symm hst)) (abs_nonneg _)
    have hcs :=
      TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hK_lp ht) (Lp.memLp g).norm
    simp_rw [Real.norm_eq_abs, sq_abs] at hcs
    rw [integral_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_of_norm_le (hgi_Ioo ht) hpt).trans
      (abs_le_of_sq_le_sq' ?_ hMT_nn).2
    dsimp only [M_T]; rw [mul_pow, mul_pow, Real.sq_sqrt hM0_const]
    refine (hcs.trans_eq (by rw [norm_sq_l2Interval])).trans (mul_le_mul_of_nonneg_right ?_
      (sq_nonneg _))
    simp_rw [mul_pow]; rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (memLp_one_add_abs_log_sub hT ht).2 (sq_nonneg _)
  have houter_tendsto : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..T, (f : ℝ → ℝ) t *
      ∫ s in (0 : ℝ)..T, radialLogKernel T (r n) t s * (g : ℝ → ℝ) s) atTop
      (𝓝 (∫ t in (0 : ℝ)..T, (f : ℝ → ℝ) t *
        ∫ s in (0 : ℝ)..T, hilbertLogTanKernel T t s * (g : ℝ → ℝ) s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ M_T * |(f : ℝ → ℝ) t|)
      (Eventually.of_forall fun n ↦ (lp_aemeas_uIoc hT f).fun_mul
        (aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ Finset.aestronglyMeasurable_fun_sum _
          fun k _ ↦ ((continuous_halfIntCosFun T k).const_mul _).aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ (radialLogKernel_inner_hasSum hT
            (by linarith [(hr_bounds n).1]) (hr_bounds n).2 g t).tendsto_sum_nat)))
      (Eventually.of_forall fun n ↦ ?_) ((lp_abs_intervalIntegrable hT f).const_mul M_T) ?_
    · filter_upwards [hae_Ioo 0] with t ht htIoc
      rw [Real.norm_eq_abs, abs_mul, mul_comm M_T]
      exact mul_le_mul_of_nonneg_left (hinner_bd n (ht htIoc).1) (abs_nonneg _)
    · filter_upwards [hae_Ioo 0] with t ht htIoc
      exact (hinner_tendsto (ht htIoc).1).const_mul _
  rw [show (fun n : ℕ ↦ ∑' k : ℕ, (r n) ^ (2 * k + 1) * (halfIntFreq T k)⁻¹ * (cf k * cg k)) =
      fun n : ℕ ↦ ∫ t in (0 : ℝ)..T, (f : ℝ → ℝ) t *
        ∫ s in (0 : ℝ)..T, radialLogKernel T (r n) t s * (g : ℝ → ℝ) s from funext fun n ↦
      integral_radialLogKernel_eq_tsum hT (by linarith [(hr_bounds n).1]) (hr_bounds n).2 f g]
    at hlhs_lim
  exact tendsto_nhds_unique hlhs_lim houter_tendsto

end LogTanKernel
end Papers.arxiv_2106_01646

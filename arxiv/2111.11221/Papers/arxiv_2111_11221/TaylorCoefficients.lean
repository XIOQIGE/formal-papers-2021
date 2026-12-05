module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swaine Chen, Nico Temme, "A distribution
   function from population genetics statistics using Stirling numbers of the first kind:
   Asymptotics, inversion and numerical evaluation", arXiv:2111.11221,
   https://arxiv.org/abs/2111.11221, DOI: https://doi.org/10.1090/mcom/3711. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_11221.ContourRemainder

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Saddle-Point Taylor Coefficients and Parameter Analyticity

Local Taylor expansions, explicit saddle-point coefficient formulas, and parameter analyticity
in $\tau$ for Section 5 and Proposition 4.1 of Swaine L. Chen and Nico M. Temme
(`arXiv:2111.11221v1`), under standard Lean axioms.

## Source correspondence

* `SumAsy02-Rev.tex`, ``,
  ``–``, `` (`arXiv:2111.11221v1`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_11221

open Filter Topology

/-! ### Taylor coefficients and local power series around `t_0` -/

/-- Taylor coefficient `z_k = z^{(k)}(t_0) / k!` of `temmeZComplex n m` (``). -/
def temmeZCoeff (n m k : ℕ) : ℂ :=
  iteratedDeriv k (temmeZComplex n m) (saddlePointT0 n m : ℂ) / (k.factorial : ℂ)

theorem temmeZCoeff_def (n m k : ℕ) : temmeZCoeff n m k =
    iteratedDeriv k (temmeZComplex n m) (saddlePointT0 n m : ℂ) / (k.factorial : ℂ) := by rfl

/-- Taylor coefficient `f_k = f^{(k)}(t_0) / k!` of `temmeF n m θ` (``). -/
def temmeFCoeff (n m : ℕ) (θ : ℝ) (k : ℕ) : ℂ :=
  iteratedDeriv k (temmeF n m θ) (saddlePointT0 n m : ℂ) / (k.factorial : ℂ)

theorem temmeFCoeff_def (n m : ℕ) (θ : ℝ) (k : ℕ) : temmeFCoeff n m θ k =
    iteratedDeriv k (temmeF n m θ) (saddlePointT0 n m : ℂ) / (k.factorial : ℂ) := by rfl

/-- Taylor coefficient `g_k = g^{(k)}(t_0) / k!` of `temmeG n m θ` (``). -/
def temmeGCoeff (n m : ℕ) (θ : ℝ) (k : ℕ) : ℂ :=
  iteratedDeriv k (temmeG n m θ) (saddlePointT0 n m : ℂ) / (k.factorial : ℂ)

theorem temmeGCoeff_def (n m : ℕ) (θ : ℝ) (k : ℕ) : temmeGCoeff n m θ k =
    iteratedDeriv k (temmeG n m θ) (saddlePointT0 n m : ℂ) / (k.factorial : ℂ) := by rfl

private lemma analyticAt_iteratedDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {f : 𝕜 → 𝕜} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) (k : ℕ) :
    AnalyticAt 𝕜 (iteratedDeriv k f) x := by
  rw [iteratedDeriv_eq_iterate]; exact hf.iterated_deriv k

private lemma hasDerivAt_iteratedDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {f : 𝕜 → 𝕜} {x : 𝕜} (hf : AnalyticAt 𝕜 f x) (k : ℕ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]; exact (analyticAt_iteratedDeriv hf k).differentiableAt.hasDerivAt

private lemma analyticAt_eventually_hasSum_taylor {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [CharZero 𝕜] {f : 𝕜 → 𝕜} {c : 𝕜} (hf : AnalyticAt 𝕜 f c) :
    ∀ᶠ x in 𝓝 c,
      HasSum (fun k : ℕ ↦ (iteratedDeriv k f c / (k.factorial : 𝕜)) * (x - c) ^ k) (f x) := by
  obtain ⟨r, hr⟩ := hf.hasFPowerSeriesAt
  have h0 : Tendsto (fun x : 𝕜 ↦ x - c) (𝓝 c) (𝓝 0) := by
    simpa [sub_self] using (tendsto_id.sub tendsto_const_nhds : Tendsto _ (𝓝 c) (𝓝 (c - c)))
  filter_upwards [h0.eventually (Metric.eball_mem_nhds 0 hr.r_pos)] with x hx
  simpa only [add_sub_cancel, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
    hr.hasSum hx

private lemma analyticAt_eventuallyEq_iteratedDeriv_ofReal {f : ℂ → ℂ} {g : ℝ → ℝ} {t₀ : ℝ}
    (hf : AnalyticAt ℂ f (t₀ : ℂ)) (heq : ∀ᶠ t : ℝ in 𝓝 t₀, f (t : ℂ) = (g t : ℂ)) (k : ℕ) :
    ∀ᶠ t : ℝ in 𝓝 t₀, iteratedDeriv k f (t : ℂ) = ((iteratedDeriv k g t : ℝ) : ℂ) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using heq
  | succ k ih =>
    have hdiff := Complex.continuous_ofReal.continuousAt.tendsto.eventually
      ((analyticAt_iteratedDeriv hf k).eventually_analyticAt.mono fun _ h ↦ h.differentiableAt)
    filter_upwards [hdiff, ih.eventually_nhds] with t hdt hteq
    have h2 := hdt.hasDerivAt.comp_ofReal.congr_of_eventuallyEq (Filter.EventuallyEq.symm hteq)
    have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h2).deriv
    have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h2).deriv
    change deriv (iteratedDeriv k g) t = _ at hre
    change deriv (fun _ : ℝ ↦ (0 : ℝ)) t = _ at him
    rw [deriv_const] at him; rw [iteratedDeriv_succ, iteratedDeriv_succ]
    exact Complex.ext hre.symm (by simpa using him.symm)

private lemma analyticAt_temmeZOfT {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (temmeZOfT n m) t := by
  refine (analyticOnNhd_temmeZComplex n m (t : ℂ)
    (ofReal_mem_temmeDomain hm hmn ht.le)).re_ofReal.congr ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  rw [temmeZComplex_ofReal hm hmn hs.le, Complex.ofReal_re]

private lemma analyticAt_phi (n m : ℕ) {z : ℝ} (hz : 0 < z) : AnalyticAt ℝ (phi n m) z := by
  have han : AnalyticAt ℝ (fun w : ℝ ↦
      (∑ k ∈ Finset.range n, Real.log (w + 1 + (k : ℝ))) - (m : ℝ) * Real.log w) z :=
    (Finset.analyticAt_fun_sum _ fun k _ ↦
      ((analyticAt_id.add analyticAt_const).add analyticAt_const).log (by dsimp; positivity)).sub
      (analyticAt_const.mul (analyticAt_id.log hz))
  refine han.congr ?_
  filter_upwards [Ioi_mem_nhds hz] with w hw; exact (phi_eq_sum_log n m hw).symm

private lemma analyticAt_chi (n m : ℕ) {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ (chi n m) t := by
  rw [show chi n m = fun s : ℝ ↦ (n : ℝ) * Real.log (s + 1) - (m : ℝ) * Real.log s from
    funext (chi_def n m)]
  exact (analyticAt_const.mul ((analyticAt_id.add analyticAt_const).log (by dsimp; linarith))).sub
    (analyticAt_const.mul (analyticAt_id.log ht))

private lemma iteratedDeriv_inv_sub {c w : ℂ} (hw : w ≠ c) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ ↦ (t - c)⁻¹) w =
      (-1 : ℂ) ^ k * (k.factorial : ℂ) / (w - c) ^ (k + 1) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    have hev : iteratedDeriv k (fun t ↦ (t - c)⁻¹) =ᶠ[𝓝 w]
        fun y ↦ (-1 : ℂ) ^ k * (k.factorial : ℂ) * ((y - c) ^ (k + 1))⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hw] with y hy; simpa [div_eq_mul_inv] using ih hy
    have hd := (((((hasDerivAt_id w).sub_const c).fun_pow (k + 1)).fun_inv
      (pow_ne_zero _ (sub_ne_zero.mpr hw))).const_mul ((-1 : ℂ) ^ k * (k.factorial : ℂ))).deriv
    simp only [id_eq, mul_one] at hd
    rw [iteratedDeriv_succ, hev.deriv_eq, hd, pow_succ, Nat.factorial_succ]
    have hwc : w - c ≠ 0 := sub_ne_zero.mpr hw; push_cast; field_simp; ring

/-- Zeroth Taylor coefficient `z_0 = temmeZCoeff n m 0 = saddlePointZ0 n m`. -/
@[simp]
theorem temmeZCoeff_zero {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    temmeZCoeff n m 0 = (saddlePointZ0 n m : ℂ) := by
  rw [temmeZCoeff_def, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    temmeZComplex_ofReal hm hmn (saddlePointT0_pos hm hmn).le, temmeZOfT_saddlePointT0 hm hmn]

/-- Local convergent power series `z(t) - z_0 = ∑_{k ≥ 1} z_k (t - t_0)^k` around `t_0`
(``). -/
theorem hasSum_temmeZComplex_sub {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ∀ᶠ t : ℂ in 𝓝 (saddlePointT0 n m : ℂ),
      HasSum (fun k : ℕ ↦
        temmeZCoeff n m (k + 1) * (t - (saddlePointT0 n m : ℂ)) ^ (k + 1))
        (temmeZComplex n m t - (saddlePointZ0 n m : ℂ)) := by
  filter_upwards [analyticAt_eventually_hasSum_taylor (analyticOnNhd_temmeZComplex n m
    (saddlePointT0 n m : ℂ) (ofReal_mem_temmeDomain hm hmn (saddlePointT0_pos hm hmn).le))]
    with t ht
  simpa only [Finset.sum_range_one, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_zero, mul_one, temmeZComplex_ofReal hm hmn (saddlePointT0_pos hm hmn).le,
    temmeZOfT_saddlePointT0 hm hmn, add_comm 1, temmeZCoeff_def] using
    (hasSum_nat_add_iff' 1).mpr ht

/-- Real-valuedness of `temmeZCoeff n m k` (`z_k ∈ ℝ`) for `1 ≤ m < n`. -/
theorem temmeZCoeff_eq_ofReal {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (k : ℕ) :
    temmeZCoeff n m k =
      ((iteratedDeriv k (temmeZOfT n m) (saddlePointT0 n m) / (k.factorial : ℝ) : ℝ) : ℂ) := by
  have ht₀ := saddlePointT0_pos hm hmn
  rw [temmeZCoeff_def, (analyticAt_eventuallyEq_iteratedDeriv_ofReal
    (analyticOnNhd_temmeZComplex n m _ (ofReal_mem_temmeDomain hm hmn ht₀.le))
    (Filter.Eventually.mono (Ioi_mem_nhds ht₀) fun _ ht ↦ temmeZComplex_ofReal hm hmn ht.le)
    k).self_of_nhds]; push_cast; rfl

/-- Vanishing imaginary part `(temmeZCoeff n m k).im = 0` for `1 ≤ m < n`. -/
theorem temmeZCoeff_im_zero {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (k : ℕ) :
    (temmeZCoeff n m k).im = 0 := by rw [temmeZCoeff_eq_ofReal hm hmn k, Complex.ofReal_im]

private lemma tsum_taylor_shift_two_div_sq {F : ℝ → ℝ} {c : ℝ}
    (hF : AnalyticAt ℝ F c) (hd : deriv F c = 0) :
    ∀ᶠ x : ℝ in 𝓝 c, x ≠ c →
      (∑' k : ℕ, (iteratedDeriv (k + 2) F c / ((k + 2).factorial : ℝ)) * (x - c) ^ k) =
        (F x - F c) / (x - c) ^ 2 := by
  filter_upwards [analyticAt_eventually_hasSum_taylor hF] with x hx hne
  have hs := (hasSum_nat_add_iff' 2).mpr hx
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_zero, iteratedDeriv_one, hd, zero_div, zero_mul, add_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one] at hs
  rw [div_eq_inv_mul]
  refine ((hs.mul_left (((x - c) ^ 2)⁻¹)).congr_fun fun k ↦ ?_).tsum_eq
  field_simp [sub_ne_zero.mpr hne]; rw [pow_add]; ring

private lemma div_abs_eq_of_sign_eq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : Real.sign a = Real.sign b) : a / |a| = b / |b| := by
  have hsign : ∀ u : ℝ, u ≠ 0 → u / |u| = Real.sign u := fun u hu ↦ by
    rcases lt_or_gt_of_ne hu with h | h
    · rw [Real.sign_of_neg h, abs_of_neg h, div_neg, div_self hu]
    · rw [Real.sign_of_pos h, abs_of_pos h, div_self hu]
  rw [hsign a ha, hsign b hb, hs]

private lemma temmeZOfT_ne_saddlePointZ0 {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {s : ℝ}
    (hs : 0 < s) (hne : s ≠ saddlePointT0 n m) : temmeZOfT n m s ≠ saddlePointZ0 n m := fun h ↦
  hne <| by
    have := congrArg (temmeTOfZ n m) h
    rwa [temmeTOfZ_temmeZOfT hm hmn hs, temmeTOfZ_saddlePointZ0 hm hmn] at this

/-- Local square-root Taylor series identity (``) linking
`(z - z_0) √(∑ φ^{(k+2)}(z_0)/(k+2)! (z - z_0)^k)` to
`(t - t_0) √(∑ χ^{(k+2)}(t_0)/(k+2)! (t - t_0)^k)` near `t_0`. -/
theorem temmeZ_sqrt_series_relation {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ∀ᶠ t : ℝ in 𝓝 (saddlePointT0 n m), 0 < t ∧
      (temmeZOfT n m t - saddlePointZ0 n m) * Real.sqrt
          (∑' k : ℕ, (iteratedDeriv (k + 2) (phi n m) (saddlePointZ0 n m) /
            ((k + 2).factorial : ℝ)) * (temmeZOfT n m t - saddlePointZ0 n m) ^ k) =
        (t - saddlePointT0 n m) * Real.sqrt
          (∑' k : ℕ, (iteratedDeriv (k + 2) (chi n m) (saddlePointT0 n m) /
            ((k + 2).factorial : ℝ)) * (t - saddlePointT0 n m) ^ k) := by
  set t₀ := saddlePointT0 n m; set z₀ := saddlePointZ0 n m; have ht₀ := saddlePointT0_pos hm hmn
  have hz_phi := (show Tendsto (temmeZOfT n m) (𝓝 t₀) (𝓝 z₀) by
    simpa [t₀, z₀, temmeZOfT_saddlePointT0 hm hmn] using
      (analyticAt_temmeZOfT hm hmn ht₀).continuousAt.tendsto).eventually
    (tsum_taylor_shift_two_div_sq
      (analyticAt_phi n m (saddlePointZ0_pos hm hmn)) (deriv_phi_saddlePointZ0 hm hmn))
  have hchi_t :=
    tsum_taylor_shift_two_div_sq (analyticAt_chi n m ht₀) (deriv_chi_saddlePointT0 hm hmn)
  filter_upwards [Ioi_mem_nhds ht₀, hz_phi, hchi_t] with t ht hphi_eq hchi_eq
  refine ⟨ht, ?_⟩; set z := temmeZOfT n m t
  rcases eq_or_ne t t₀ with rfl | hne
  · simp [z, z₀, t₀, temmeZOfT_saddlePointT0 hm hmn]
  have hz_ne : z ≠ z₀ := temmeZOfT_ne_saddlePointZ0 hm hmn ht hne
  have hχ_nonneg : 0 ≤ chi n m t - chi n m t₀ := by
    rw [← phi_temmeZOfT_sub_eq hm hmn ht]
    exact sub_nonneg.mpr (phi_saddlePointZ0_le hm hmn (temmeZOfT_pos hm hmn ht))
  rw [hphi_eq hz_ne, hchi_eq hne, phi_temmeZOfT_sub_eq hm hmn ht,
    Real.sqrt_div hχ_nonneg, Real.sqrt_div hχ_nonneg, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs]
  have hratio := div_abs_eq_of_sign_eq (sub_ne_zero.mpr hz_ne) (sub_ne_zero.mpr hne)
    (sign_temmeZOfT_sub_eq hm hmn ht)
  rw [← mul_div_assoc, ← div_mul_eq_mul_div, hratio, div_mul_eq_mul_div, mul_div_assoc]

/-- Analyticity of `temmeF n m θ` at `t_0` when `θ ≠ z_0`. -/
theorem analyticAt_temmeF {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ}
    (hne : θ ≠ saddlePointZ0 n m) : AnalyticAt ℂ (temmeF n m θ) (saddlePointT0 n m : ℂ) := by
  have han_z := analyticOnNhd_temmeZComplex n m (saddlePointT0 n m : ℂ)
    (ofReal_mem_temmeDomain hm hmn (saddlePointT0_pos hm hmn).le)
  rw [show temmeF n m θ =
    fun t : ℂ ↦ deriv (temmeZComplex n m) t / (temmeZComplex n m t - (θ : ℂ)) from
      funext (temmeF_def n m θ)]
  refine han_z.deriv.div (han_z.sub analyticAt_const) ?_
  rw [temmeZComplex_ofReal hm hmn (saddlePointT0_pos hm hmn).le, temmeZOfT_saddlePointT0 hm hmn,
    sub_ne_zero]
  exact (Complex.ofReal_injective.ne hne).symm

/-- Local convergent power series `f(t) = ∑ f_k (t - t_0)^k` around `t_0` when `θ ≠ z_0`. -/
theorem hasSum_temmeF {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ}
    (hne : θ ≠ saddlePointZ0 n m) :
    ∀ᶠ t : ℂ in 𝓝 (saddlePointT0 n m : ℂ),
      HasSum (fun k : ℕ ↦ temmeFCoeff n m θ k * (t - (saddlePointT0 n m : ℂ)) ^ k)
        (temmeF n m θ t) := by
  simpa only [temmeFCoeff_def] using
    analyticAt_eventually_hasSum_taylor (analyticAt_temmeF hm hmn hne)

/-- Local convergent power series `g(t) = ∑ g_k (t - t_0)^k` around `t_0` for all `θ > 0`. -/
theorem hasSum_temmeG {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ t : ℂ in 𝓝 (saddlePointT0 n m : ℂ),
      HasSum (fun k : ℕ ↦ temmeGCoeff n m θ k * (t - (saddlePointT0 n m : ℂ)) ^ k)
        (temmeG n m θ t) := by
  simpa only [temmeGCoeff_def] using analyticAt_eventually_hasSum_taylor
    (analyticOnNhd_temmeG hm hmn hθ (saddlePointT0 n m : ℂ)
      (ofReal_mem_temmeGDomain hm hmn hθ (saddlePointT0_pos hm hmn).le))

/-- Coefficient relation `g_k = f_k - (-1)^k / (t_0 - τ)^{k+1}` (``) for
`1 ≤ m < n`, `θ > 0`, and `θ ≠ z_0`. -/
theorem temmeGCoeff_eq_temmeFCoeff_sub {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ} (hθ : 0 < θ)
    (hne : θ ≠ saddlePointZ0 n m) (k : ℕ) :
    temmeGCoeff n m θ k =
      temmeFCoeff n m θ k -
        (-1 : ℂ) ^ k / ((saddlePointT0 n m : ℂ) - (tauParam n m θ : ℂ)) ^ (k + 1) := by
  set t₀ := saddlePointT0 n m; set τ := tauParam n m θ
  have ht₀_ne : (t₀ : ℂ) ≠ (τ : ℂ) := fun heq ↦ hne <| by
    have := congrArg (temmeZOfT n m) (Complex.ofReal_inj.mp heq).symm
    rwa [show τ = temmeTOfZ n m θ from tauParam_def n m θ, temmeZOfT_temmeTOfZ hm hmn hθ,
      temmeZOfT_saddlePointT0 hm hmn] at this
  have hev : temmeG n m θ =ᶠ[𝓝 (t₀ : ℂ)] fun t : ℂ ↦ temmeF n m θ t - (t - (τ : ℂ))⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds ht₀_ne] with t ht; rw [temmeG_of_ne n m θ ht, one_div]
  have hpole : AnalyticAt ℂ (fun t : ℂ ↦ (t - (τ : ℂ))⁻¹) (t₀ : ℂ) :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr ht₀_ne)
  rw [temmeGCoeff_def, hev.iteratedDeriv_eq k,
    iteratedDeriv_fun_sub (analyticAt_temmeF hm hmn hne).contDiffAt hpole.contDiffAt,
    iteratedDeriv_inv_sub ht₀_ne k, temmeFCoeff_def, sub_div]
  congr 1; field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]

/-! ### Explicit formulas for `z_1, z_2`, `f_0, f_1, f_2`, and `G_0(t_0), G_1(t_0), G_2(t_0)` -/

/-- Explicit formula `z_1 = √(χ''(t_0) / φ''(z_0))` (``). -/
theorem temmeZCoeff_one_eq {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (temmeZCoeff n m 1).re =
      Real.sqrt (iteratedDeriv 2 (chi n m) (saddlePointT0 n m) /
        iteratedDeriv 2 (phi n m) (saddlePointZ0 n m)) := by
  rw [temmeZCoeff_def, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one,
    deriv_temmeZComplex_ofReal hm hmn (saddlePointT0_pos hm hmn),
    (hasDerivAt_temmeZOfT_saddlePointT0 hm hmn).deriv, Complex.ofReal_re]

/-- Explicit formula `z_2 = (χ'''(t_0) - z_1^3 φ'''(z_0)) / (6 z_1 φ''(z_0))`
(``). -/
theorem temmeZCoeff_two_eq {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    (temmeZCoeff n m 2).re =
      (iteratedDeriv 3 (chi n m) (saddlePointT0 n m) -
        (temmeZCoeff n m 1).re ^ 3 * iteratedDeriv 3 (phi n m) (saddlePointZ0 n m)) /
        (6 * (temmeZCoeff n m 1).re * iteratedDeriv 2 (phi n m) (saddlePointZ0 n m)) := by
  set t₀ := saddlePointT0 n m; set z₀ := saddlePointZ0 n m; set z := temmeZOfT n m
  have ht₀ := saddlePointT0_pos hm hmn; have hz_an := analyticAt_temmeZOfT hm hmn ht₀
  have hphi_an := analyticAt_phi n m (saddlePointZ0_pos hm hmn)
  have hzt₀ := temmeZOfT_saddlePointT0 hm hmn
  have hphi_near : ∀ᶠ t : ℝ in 𝓝 t₀, AnalyticAt ℝ (phi n m) (z t) :=
    (show Tendsto z (𝓝 t₀) (𝓝 z₀) by simpa [hzt₀] using hz_an.continuousAt.tendsto).eventually
      hphi_an.eventually_analyticAt
  have hd1 : (deriv (fun s ↦ phi n m (z s))) =ᶠ[𝓝 t₀]
      fun t ↦ deriv (phi n m) (z t) * deriv z t := by
    filter_upwards [hphi_near, hz_an.eventually_analyticAt] with t hpt hzt
    exact (hpt.differentiableAt.hasDerivAt.comp t hzt.differentiableAt.hasDerivAt).deriv
  have hd2_near : (iteratedDeriv 2 (fun s ↦ phi n m (z s))) =ᶠ[𝓝 t₀]
      fun t ↦ iteratedDeriv 2 (phi n m) (z t) * (deriv z t) ^ 2 +
        deriv (phi n m) (z t) * iteratedDeriv 2 z t := by
    filter_upwards [hphi_near, hz_an.eventually_analyticAt, hd1.eventually_nhds] with t hpt hzt h1
    have hp1 : HasDerivAt (fun x ↦ deriv (phi n m) (z x))
        (iteratedDeriv 2 (phi n m) (z t) * deriv z t) t := by
      simpa only [iteratedDeriv_one, Function.comp_def] using
        (hasDerivAt_iteratedDeriv hpt 1).comp t hzt.differentiableAt.hasDerivAt
    have hz1 : HasDerivAt (fun x ↦ deriv z x) (iteratedDeriv 2 z t) t := by
      simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hzt 1
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
      Filter.EventuallyEq.deriv_eq h1, (hp1.fun_mul hz1).deriv]; ring
  have hd3_comp : iteratedDeriv 3 (fun s ↦ phi n m (z s)) t₀ =
      iteratedDeriv 3 (phi n m) z₀ * (deriv z t₀) ^ 3 +
        3 * iteratedDeriv 2 (phi n m) z₀ * deriv z t₀ * iteratedDeriv 2 z t₀ := by
    dsimp only [z, z₀, t₀]
    have hz1 : HasDerivAt (fun s ↦ deriv (temmeZOfT n m) s)
        (iteratedDeriv 2 (temmeZOfT n m) (saddlePointT0 n m)) (saddlePointT0 n m) := by
      simpa only [iteratedDeriv_one] using hasDerivAt_iteratedDeriv hz_an 1
    have hp2 : HasDerivAt (fun s ↦ iteratedDeriv 2 (phi n m) (temmeZOfT n m s))
        (iteratedDeriv 3 (phi n m) (saddlePointZ0 n m) *
          deriv (temmeZOfT n m) (saddlePointT0 n m)) (saddlePointT0 n m) := by
      simpa only [Function.comp_def, hzt₀] using
        (hasDerivAt_iteratedDeriv (hzt₀ ▸ hphi_an) 2).comp (saddlePointT0 n m)
          hz_an.differentiableAt.hasDerivAt
    have hp1 : HasDerivAt (fun s ↦ deriv (phi n m) (temmeZOfT n m s))
        (iteratedDeriv 2 (phi n m) (saddlePointZ0 n m) *
          deriv (temmeZOfT n m) (saddlePointT0 n m)) (saddlePointT0 n m) := by
      simpa only [iteratedDeriv_one, Function.comp_def, hzt₀] using
        (hasDerivAt_iteratedDeriv (hzt₀ ▸ hphi_an) 1).comp (saddlePointT0 n m)
          hz_an.differentiableAt.hasDerivAt
    have hd := ((hp2.fun_mul (hz1.fun_pow 2)).fun_add
      (hp1.fun_mul (hasDerivAt_iteratedDeriv hz_an 2))).deriv
    rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hd2_near]
    dsimp only [z, t₀]; rw [hd, hzt₀, deriv_phi_saddlePointZ0 hm hmn]; ring
  have hd3_chi : iteratedDeriv 3 (fun s ↦ phi n m (z s)) t₀ = iteratedDeriv 3 (chi n m) t₀ := by
    have hev : (fun s ↦ phi n m (z s)) =ᶠ[𝓝 t₀] fun s ↦ chi n m s + (phi n m z₀ - chi n m t₀) :=
      by filter_upwards [Ioi_mem_nhds ht₀] with s hs; linarith [phi_temmeZOfT_sub_eq hm hmn hs]
    rw [hev.iteratedDeriv_eq 3, iteratedDeriv_fun_add (analyticAt_chi n m ht₀).contDiffAt
      contDiffAt_const, iteratedDeriv_const, ite_eq_right (by decide), add_zero]
  have hz1_eq : deriv z t₀ = (temmeZCoeff n m 1).re := by
    rw [temmeZCoeff_eq_ofReal hm hmn 1, Complex.ofReal_re, iteratedDeriv_one]
    dsimp only [z, t₀]; norm_num
  have hz2_eq : iteratedDeriv 2 z t₀ = 2 * (temmeZCoeff n m 2).re := by
    rw [temmeZCoeff_eq_ofReal hm hmn 2, Complex.ofReal_re, Nat.factorial_two]
    dsimp only [z, t₀]; push_cast; ring
  have hden : 6 * (temmeZCoeff n m 1).re * iteratedDeriv 2 (phi n m) z₀ ≠ 0 := by
    have h1 := Real.sqrt_pos.mpr (div_pos (iteratedDeriv_two_chi_saddlePointT0_pos hm hmn).2
      (iteratedDeriv_two_phi_saddlePointZ0_pos hm hmn))
    have hphi2 := iteratedDeriv_two_phi_saddlePointZ0_pos hm hmn
    rw [← temmeZCoeff_one_eq hm hmn] at h1; positivity
  have hrel : iteratedDeriv 3 (chi n m) t₀ = iteratedDeriv 3 (phi n m) z₀ *
      (temmeZCoeff n m 1).re ^ 3 + 6 * (temmeZCoeff n m 1).re * iteratedDeriv 2 (phi n m) z₀ *
        (temmeZCoeff n m 2).re := by rw [← hd3_chi, hd3_comp, hz1_eq, hz2_eq]; ring
  rw [eq_div_iff hden, hrel]; ring

/-- Explicit formulas for `f_0, f_1, f_2` (``) in terms of
`z_0, θ, z_1, z_2, z_3`. -/
theorem temmeFCoeff_zero_one_two {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ}
    (hne : θ ≠ saddlePointZ0 n m) :
    let z₀ := (saddlePointZ0 n m : ℂ)
    let z₁ := temmeZCoeff n m 1
    let z₂ := temmeZCoeff n m 2
    let z₃ := temmeZCoeff n m 3
    temmeFCoeff n m θ 0 = z₁ / (z₀ - (θ : ℂ)) ∧
      temmeFCoeff n m θ 1 = (2 * z₂ * z₀ - 2 * z₂ * (θ : ℂ) - z₁ ^ 2) / ((θ : ℂ) - z₀) ^ 2 ∧
      temmeFCoeff n m θ 2 =
        (6 * z₃ * z₀ * (θ : ℂ) + 3 * z₁ * z₂ * z₀ - 3 * z₁ * z₂ * (θ : ℂ) - z₁ ^ 3 -
          3 * z₃ * z₀ ^ 2 - 3 * z₃ * (θ : ℂ) ^ 2) / ((θ : ℂ) - z₀) ^ 3 := by
  set t₀ := saddlePointT0 n m; have ht₀ := saddlePointT0_pos hm hmn
  have han_z := analyticOnNhd_temmeZComplex n m (t₀ : ℂ) (ofReal_mem_temmeDomain hm hmn ht₀.le)
  have hz₀_val : temmeZComplex n m (t₀ : ℂ) = (saddlePointZ0 n m : ℂ) := by
    rw [temmeZComplex_ofReal hm hmn ht₀.le, temmeZOfT_saddlePointT0 hm hmn]
  have hne_rev : (θ : ℂ) - (saddlePointZ0 n m : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne hne)
  have hne_zθ : (saddlePointZ0 n m : ℂ) - (θ : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_injective.ne hne).symm
  have hprod_eq : (fun t : ℂ ↦ (temmeZComplex n m t - (θ : ℂ)) * temmeF n m θ t) =ᶠ[𝓝 (t₀ : ℂ)]
      deriv (temmeZComplex n m) := by
    filter_upwards [(han_z.sub analyticAt_const).continuousAt.eventually_ne
      (by simpa [hz₀_val] using hne_zθ)] with t ht
    have ht' : temmeZComplex n m t - (θ : ℂ) ≠ 0 := ht; rw [temmeF_def, mul_div_cancel₀ _ ht']
  have hid (k : ℕ) : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ) *
      iteratedDeriv i (fun t ↦ temmeZComplex n m t - (θ : ℂ)) (t₀ : ℂ) *
        iteratedDeriv (k - i) (temmeF n m θ) (t₀ : ℂ)) =
      ((k + 1).factorial : ℂ) * temmeZCoeff n m (k + 1) := by
    rw [← iteratedDeriv_fun_mul (han_z.fun_sub analyticAt_const).contDiffAt
        (analyticAt_temmeF hm hmn hne).contDiffAt, hprod_eq.iteratedDeriv_eq k,
      ← iteratedDeriv_succ', temmeZCoeff_def,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero)]
  have hsub0 : iteratedDeriv 0 (fun t ↦ temmeZComplex n m t - (θ : ℂ)) (t₀ : ℂ) =
      (saddlePointZ0 n m : ℂ) - (θ : ℂ) := by simp [hz₀_val]
  have hsub_d {j : ℕ} (hj : 1 ≤ j) : iteratedDeriv j (fun t ↦ temmeZComplex n m t - (θ : ℂ))
      (t₀ : ℂ) = (j.factorial : ℂ) * temmeZCoeff n m j := by
    rw [iteratedDeriv_fun_sub han_z.contDiffAt contDiffAt_const, iteratedDeriv_const,
      ite_eq_right (by omega), sub_zero, temmeZCoeff_def,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr j.factorial_ne_zero)]
  have hf_d (j : ℕ) : iteratedDeriv j (temmeF n m θ) (t₀ : ℂ) =
      (j.factorial : ℂ) * temmeFCoeff n m θ j := by
    rw [temmeFCoeff_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr j.factorial_ne_zero)]
  have h0 := hid 0; have h1 := hid 1; have h2 := hid 2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.choose_zero_right, Nat.choose_self, Nat.choose_one_right, Nat.cast_one, one_mul,
    Nat.sub_zero, Nat.sub_self, show (2 - 1 : ℕ) = 1 by rfl, hsub0, hf_d,
    hsub_d (le_refl 1), hsub_d (by omega : 1 ≤ 2)] at h0 h1 h2
  norm_num [Nat.factorial] at h0 h1 h2
  refine ⟨by rw [eq_div_iff hne_zθ]; linear_combination h0,
    by rw [eq_div_iff (pow_ne_zero 2 hne_rev)]
       linear_combination ((saddlePointZ0 n m : ℂ) - (θ : ℂ)) * h1 - temmeZCoeff n m 1 * h0,
    ?_⟩
  rw [eq_div_iff (pow_ne_zero 3 hne_rev)]; apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  linear_combination -((saddlePointZ0 n m : ℂ) - (θ : ℂ)) ^ 2 * h2 +
    2 * temmeZCoeff n m 1 * ((saddlePointZ0 n m : ℂ) - (θ : ℂ)) * h1 -
    (-2 * temmeZCoeff n m 2 * ((saddlePointZ0 n m : ℂ) - (θ : ℂ)) +
      2 * temmeZCoeff n m 1 ^ 2) * h0

private lemma iteratedDeriv_sub_mul {H : ℂ → ℂ} {c : ℂ} (hH : AnalyticAt ℂ H c) (m : ℕ) :
    iteratedDeriv (m + 1) (fun w : ℂ ↦ (w - c) * H w) c =
      ((m + 1 : ℕ) : ℂ) * iteratedDeriv m H c := by
  have hlin : ∀ i : ℕ, iteratedDeriv i (fun w : ℂ ↦ w - c) c = if i = 1 then 1 else 0 :=
    fun i ↦ by rcases i with _ | _ | i <;> simp [iteratedDeriv_succ']
  rw [iteratedDeriv_fun_mul
      (show AnalyticAt ℂ (fun w : ℂ ↦ w - c) c from analyticAt_id.sub analyticAt_const).contDiffAt
      hH.contDiffAt, Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))
      fun i _ hi ↦ by simp [hlin i, hi], hlin 1, ite_eq_left rfl, Nat.add_sub_cancel,
    Nat.choose_one_right, mul_one]

private lemma iteratedDeriv_sub_mul_div_factorial {H : ℂ → ℂ} {c : ℂ} (hH : AnalyticAt ℂ H c)
    (m : ℕ) : iteratedDeriv (m + 1) (fun w : ℂ ↦ (w - c) * H w) c / ((m + 1).factorial : ℂ) =
      iteratedDeriv m H c / (m.factorial : ℂ) := by
  rw [iteratedDeriv_sub_mul hH m, Nat.factorial_succ]; push_cast
  field_simp [Nat.cast_ne_zero.mpr m.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)]

private lemma iteratedDeriv_dslope_div_factorial {F : ℂ → ℂ} {c : ℂ} (hF : AnalyticAt ℂ F c)
    (j : ℕ) : iteratedDeriv j (dslope F c) c / (j.factorial : ℂ) =
      iteratedDeriv (j + 1) F c / ((j + 1).factorial : ℂ) := by
  rw [← iteratedDeriv_sub_mul_div_factorial (hF.dslope c) j]
  have hmul : (fun w : ℂ ↦ (w - c) * dslope F c w) = fun w : ℂ ↦ F w - F c :=
    funext fun w ↦ by simpa [smul_eq_mul] using sub_smul_dslope F c w
  rw [hmul, iteratedDeriv_fun_sub hF.contDiffAt contDiffAt_const, iteratedDeriv_const,
    ite_eq_right (Nat.succ_ne_zero j), sub_zero]

private lemma temmeCoeffG_succ_iteratedDeriv_div_factorial {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {θ : ℝ} (hθ : 0 < θ) (k j : ℕ) : let t₀ := (saddlePointT0 n m : ℂ)
    iteratedDeriv j (temmeCoeffG n m θ (k + 1)) t₀ / (j.factorial : ℂ) =
      -((j + 1 : ℂ) * (t₀ * (t₀ + 1) * (iteratedDeriv (j + 2) (temmeCoeffG n m θ k) t₀ /
          ((j + 2).factorial : ℂ)) + (1 + 2 * t₀) * (iteratedDeriv (j + 1) (temmeCoeffG n m θ k)
          t₀ / ((j + 1).factorial : ℂ)) +
        if j = 0 then 0 else iteratedDeriv j (temmeCoeffG n m θ k) t₀ / (j.factorial : ℂ))) := by
  set t₀ := (saddlePointT0 n m : ℂ)
  have ht₀_mem := ofReal_mem_temmeGDomain hm hmn hθ (saddlePointT0_pos hm hmn).le
  have han_G := analyticOnNhd_temmeCoeffG hm hmn hθ k t₀ ht₀_mem
  have han_H := analyticOnNhd_temmeCoeffH hm hmn hθ k t₀ ht₀_mem
  have hquad : (fun w : ℂ ↦ w * (1 + w) * temmeCoeffH n m θ k w) =
      (fun w : ℂ ↦ (t₀ * (t₀ + 1)) * temmeCoeffH n m θ k w) +
        (fun w : ℂ ↦ (1 + 2 * t₀) * ((w - t₀) * temmeCoeffH n m θ k w)) +
        (fun w : ℂ ↦ (w - t₀) * ((w - t₀) * temmeCoeffH n m θ k w)) := by
    funext w; simp only [Pi.add_apply]; ring
  have han_id : AnalyticAt ℂ (fun w : ℂ ↦ w - t₀) t₀ := analyticAt_id.fun_sub analyticAt_const
  have han_lin := han_id.fun_mul han_H
  rw [show temmeCoeffG n m θ (k + 1) =
    fun t ↦ -deriv (fun w ↦ w * (1 + w) * temmeCoeffH n m θ k w) t from
      funext (temmeCoeffG_succ n m θ k)]
  simp_rw [iteratedDeriv_fun_neg]
  rw [← iteratedDeriv_succ', hquad,
    iteratedDeriv_add ((analyticAt_const.fun_mul han_H).add
      (analyticAt_const.fun_mul han_lin)).contDiffAt (han_id.fun_mul han_lin).contDiffAt,
    iteratedDeriv_add (analyticAt_const.fun_mul han_H).contDiffAt
      (analyticAt_const.fun_mul han_lin).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have hstep1 := (temmeCoeffH_def n m θ k).symm ▸ iteratedDeriv_dslope_div_factorial han_G (j + 1)
  have hstep2 := (iteratedDeriv_sub_mul_div_factorial han_H j).trans
    ((temmeCoeffH_def n m θ k).symm ▸ iteratedDeriv_dslope_div_factorial han_G j)
  have hstep3 : iteratedDeriv (j + 1) (fun w ↦ (w - t₀) * ((w - t₀) * temmeCoeffH n m θ k w)) t₀ /
        ((j + 1).factorial : ℂ) =
      if j = 0 then 0 else iteratedDeriv j (temmeCoeffG n m θ k) t₀ / (j.factorial : ℂ) := by
    rw [iteratedDeriv_sub_mul_div_factorial han_lin j]
    rcases j with _ | j
    · simp [iteratedDeriv_zero, sub_self]
    · rw [ite_eq_right (Nat.succ_ne_zero j), iteratedDeriv_sub_mul_div_factorial han_H j,
        temmeCoeffH_def]; exact iteratedDeriv_dslope_div_factorial han_G j
  rw [← hstep1, ← hstep2, ← hstep3, Nat.factorial_succ]; push_cast
  field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero,
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)]

/-- Explicit saddle-point formulas for `G_0(t_0)`, `G_1(t_0)`, and `G_2(t_0)`
(``) valid for all `θ > 0` (including `θ = z_0`). -/
theorem temmeCoeffG_at_saddlePointT0_zero_one_two {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {θ : ℝ} (hθ : 0 < θ) :
    let t₀ := (saddlePointT0 n m : ℂ)
    let g₀ := temmeGCoeff n m θ 0
    let g₁ := temmeGCoeff n m θ 1
    let g₂ := temmeGCoeff n m θ 2
    let g₃ := temmeGCoeff n m θ 3
    let g₄ := temmeGCoeff n m θ 4
    temmeCoeffG n m θ 0 t₀ = g₀ ∧
      temmeCoeffG n m θ 1 t₀ = -(1 + 2 * t₀) * g₁ - t₀ * (t₀ + 1) * g₂ ∧
      temmeCoeffG n m θ 2 t₀ =
        2 * (1 + 2 * t₀) * g₁ + (2 + 11 * t₀ + 11 * t₀ ^ 2) * g₂ +
          5 * t₀ * (t₀ + 1) * (1 + 2 * t₀) * g₃ + 3 * t₀ ^ 2 * (t₀ + 1) ^ 2 * g₄ := by
  have h := temmeCoeffG_succ_iteratedDeriv_div_factorial hm hmn hθ
  have h10 := h 0 0; have h11 := h 0 1; have h12 := h 0 2; have h20 := h 1 0
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    temmeCoeffG_zero, ← temmeGCoeff_def] at h10 h11 h12 h20
  norm_num at h10 h11 h12 h20
  exact ⟨by rw [temmeGCoeff_def, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    temmeCoeffG_zero], by rw [h10]; ring, by rw [h20, h11, h12]; ring⟩

/-! ### Analyticity in `τ` across `τ = t_0` and `τ`-derivative of `G_0(t_0)` -/

/-- Parameterized desingularized integrand `g(t; τ) = (d/dt dslope z τ t) / dslope z τ t`
indexed directly by `τ : ℂ`. -/
def temmeGByTau (n m : ℕ) (τ t : ℂ) : ℂ :=
  deriv (dslope (temmeZComplex n m) τ) t / dslope (temmeZComplex n m) τ t

theorem temmeGByTau_def (n m : ℕ) (τ t : ℂ) : temmeGByTau n m τ t =
    deriv (dslope (temmeZComplex n m) τ) t / dslope (temmeZComplex n m) τ t := by rfl

/-- Taylor coefficient `g_k(τ) = (∂_t^k g(t; τ))|_{t = t_0} / k!` as a function of `τ : ℂ`. -/
def temmeGCoeffByTau (n m k : ℕ) (τ : ℂ) : ℂ :=
  iteratedDeriv k (temmeGByTau n m τ) (saddlePointT0 n m : ℂ) / (k.factorial : ℂ)

theorem temmeGCoeffByTau_def (n m k : ℕ) (τ : ℂ) : temmeGCoeffByTau n m k τ =
    iteratedDeriv k (temmeGByTau n m τ) (saddlePointT0 n m : ℂ) / (k.factorial : ℂ) := by rfl

/-- Agreement `temmeGByTau n m (tauParam n m θ : ℂ) t = temmeG n m θ t`
on `temmeGDomain n m θ`. -/
theorem temmeGByTau_eq_temmeG {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ} (hθ : 0 < θ)
    {t : ℂ} (ht : t ∈ temmeGDomain n m θ) :
    temmeGByTau n m (tauParam n m θ : ℂ) t = temmeG n m θ t :=
  (temmeG_eq_logDeriv_dslope hm hmn hθ ht).symm

/-- Coefficient agreement `temmeGCoeffByTau n m k (tauParam n m θ : ℂ) = temmeGCoeff n m θ k`. -/
theorem temmeGCoeffByTau_tauParam {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {θ : ℝ} (hθ : 0 < θ)
    (k : ℕ) :
    temmeGCoeffByTau n m k (tauParam n m θ : ℂ) = temmeGCoeff n m θ k := by
  have hev : temmeGByTau n m (tauParam n m θ : ℂ) =ᶠ[𝓝 (saddlePointT0 n m : ℂ)] temmeG n m θ := by
    filter_upwards [(isOpen_temmeGDomain n m θ).mem_nhds
      (ofReal_mem_temmeGDomain hm hmn hθ (saddlePointT0_pos hm hmn).le)] with t ht
    exact temmeGByTau_eq_temmeG hm hmn hθ ht
  rw [temmeGCoeffByTau_def, temmeGCoeff_def, hev.iteratedDeriv_eq k]

private lemma dslope_eq_circleIntegral {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (Metric.closedBall c r)) {τ t : ℂ}
    (hτ : τ ∈ Metric.ball c r) (ht : t ∈ Metric.ball c r) :
    dslope f τ t =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ w in C(c, r), (w - t)⁻¹ * (f w / (w - τ)) := by
  have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
  rcases eq_or_ne t τ with rfl | hne
  · have hcongr : Set.EqOn (fun w : ℂ ↦ (w - t)⁻¹ * (f w / (w - t)))
        (fun w : ℂ ↦ (1 / (w - t) ^ 2) • f w) (Metric.sphere c r) := fun w _ ↦ by
      dsimp only; rw [smul_eq_mul, one_div, sq, mul_inv]; ring
    rw [dslope_same, circleIntegral.integral_congr hr.le hcongr,
      hf.circleIntegral_one_div_sub_pow_smul 1 hτ, iteratedDeriv_one, Nat.factorial_one,
      Nat.cast_one, div_one, smul_eq_mul, inv_mul_cancel_left₀ hpi]
  · rw [dslope_of_ne _ hne, slope_def_field]
    have hcongr : Set.EqOn (fun w : ℂ ↦ (w - t)⁻¹ * (f w / (w - τ)))
        (fun w : ℂ ↦ (t - τ)⁻¹ * ((w - t)⁻¹ • f w - (w - τ)⁻¹ • f w)) (Metric.sphere c r) :=
      fun w hw ↦ by
        dsimp only [smul_eq_mul]
        have := sub_ne_zero.mpr (ne_of_mem_of_not_mem hw (ne_of_lt ht))
        have := sub_ne_zero.mpr (ne_of_mem_of_not_mem hw (ne_of_lt hτ))
        have := sub_ne_zero.mpr hne; field_simp; ring
    have mk_int : ∀ u ∈ Metric.ball c r, CircleIntegrable (fun w : ℂ ↦ (w - u)⁻¹ • f w) c r :=
      fun u hu ↦ ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun w hw ↦
        sub_ne_zero.mpr (ne_of_mem_of_not_mem hw (ne_of_lt hu))).smul
        (hf.continuousOn.mono Metric.sphere_subset_closedBall)).circleIntegrable hr.le
    rw [circleIntegral.integral_congr hr.le hcongr, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub (mk_int t ht) (mk_int τ hτ),
      hf.circleIntegral_sub_inv_smul ht, hf.circleIntegral_sub_inv_smul hτ,
      smul_eq_mul, smul_eq_mul]; field_simp

private lemma analyticAt_iteratedDeriv_dslope_temmeZComplex {n m : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) (j : ℕ) : AnalyticAt ℂ
      (fun τ : ℂ ↦ iteratedDeriv j (dslope (temmeZComplex n m) τ) (saddlePointT0 n m : ℂ))
      (saddlePointT0 n m : ℂ) := by
  set t₀ := (saddlePointT0 n m : ℂ)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp (isOpen_temmeDomain n m) t₀
    (ofReal_mem_temmeDomain hm hmn (saddlePointT0_pos hm hmn).le)
  set r : NNReal := ⟨r₀ / 2, (half_pos hr₀).le⟩; have hr : (0 : ℝ) < r := half_pos hr₀
  have hz_diff : DifferentiableOn ℂ (temmeZComplex n m) (Metric.closedBall t₀ r) :=
    fun w hw ↦ (analyticOnNhd_temmeZComplex n m w
      ((Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball hw)).differentiableWithinAt
  have hz_sph : ContinuousOn (temmeZComplex n m) (Metric.sphere t₀ r) :=
    hz_diff.continuousOn.mono Metric.sphere_subset_closedBall
  have hinv_sph : ∀ u ∈ Metric.ball t₀ r,
      ContinuousOn (fun w : ℂ ↦ (w - u)⁻¹) (Metric.sphere t₀ r) := fun u hu ↦
    ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun w hw ↦
      sub_ne_zero.mpr (ne_of_mem_of_not_mem hw (ne_of_lt hu))
  let gj : ℂ → ℂ := fun w ↦ (w - t₀)⁻¹ ^ j * ((w - t₀)⁻¹ * temmeZComplex n m w)
  have hgj_int : CircleIntegrable gj t₀ r :=
    (((hinv_sph t₀ (Metric.mem_ball_self hr)).pow j).mul
      ((hinv_sph t₀ (Metric.mem_ball_self hr)).mul hz_sph)).circleIntegrable hr.le
  have han_rhs : AnalyticAt ℂ (fun τ : ℂ ↦ (j.factorial : ℂ) *
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ w in C(t₀, r), (w - τ)⁻¹ * gj w)) t₀ := by
    simpa only [smul_eq_mul] using analyticAt_const.fun_mul
      ((hasFPowerSeriesOn_cauchy_integral hgj_int (by exact_mod_cast hr)).analyticAt_of_mem
        (Metric.mem_eball_self (ENNReal.coe_pos.mpr (by exact_mod_cast hr))))
  refine han_rhs.congr ?_; filter_upwards [Metric.ball_mem_nhds t₀ hr] with τ hτ
  have hft_int : CircleIntegrable (fun w : ℂ ↦ temmeZComplex n m w / (w - τ)) t₀ r := by
    simpa only [div_eq_mul_inv] using (hz_sph.fun_mul (hinv_sph τ hτ)).circleIntegrable hr.le
  have hev_t : dslope (temmeZComplex n m) τ =ᶠ[𝓝 t₀] fun t : ℂ ↦
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ w in C(t₀, r), (w - t)⁻¹ * (temmeZComplex n m w / (w - τ)) :=
    Filter.Eventually.mono (Metric.ball_mem_nhds t₀ hr) fun t ht ↦
      dslope_eq_circleIntegral hr hz_diff hτ ht
  have hfact := (hasFPowerSeriesOn_cauchy_integral hft_int
    (by exact_mod_cast hr : 0 < r)).factorial_smul 1 j
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfact
  simp only [nsmul_eq_mul, smul_eq_mul, cauchyPowerSeries_apply] at hfact
  rw [hev_t.iteratedDeriv_eq j, ← hfact]
  refine congrArg _ (congrArg _ (circleIntegral.integral_congr hr.le fun w _ ↦ ?_))
  dsimp only [gj]; rw [one_div]; ring

private lemma analyticAt_iteratedDeriv_logDeriv {A : ℂ → ℂ → ℂ} {t₀ τ₀ : ℂ}
    (hA_an : ∀ᶠ τ : ℂ in 𝓝 τ₀, AnalyticAt ℂ (A τ) t₀)
    (hA_coeff : ∀ j : ℕ, AnalyticAt ℂ (fun τ : ℂ ↦ iteratedDeriv j (A τ) t₀) τ₀)
    (hA0 : A τ₀ t₀ ≠ 0) : ∀ k : ℕ,
      AnalyticAt ℂ (fun τ : ℂ ↦ iteratedDeriv k (fun t ↦ deriv (A τ) t / A τ t) t₀) τ₀ := by
  let G : ℂ → ℂ → ℂ := fun τ t ↦ deriv (A τ) t / A τ t
  let H : ℕ → ℂ → ℂ := fun j τ ↦ iteratedDeriv j (A τ) t₀
  have hH0_ne : H 0 τ₀ ≠ 0 := by simpa [H] using hA0
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hrhs_an : AnalyticAt ℂ (fun τ : ℂ ↦
        (H (k + 1) τ - ∑ i ∈ Finset.range k,
          (k.choose i : ℂ) * iteratedDeriv i (G τ) t₀ * H (k - i) τ) / H 0 τ) τ₀ :=
      ((hA_coeff (k + 1)).sub (Finset.analyticAt_fun_sum _ fun i hi ↦
        (analyticAt_const.mul (ih i (Finset.mem_range.mp hi))).mul (hA_coeff (k - i)))).div
        (hA_coeff 0) hH0_ne
    refine hrhs_an.congr ?_
    filter_upwards [hA_an, (hA_coeff 0).continuousAt.eventually_ne hH0_ne] with τ hA_τ hτ_ne
    have hA0_ne : A τ t₀ ≠ 0 := by simpa [H] using hτ_ne
    have hprod : (G τ * A τ) =ᶠ[𝓝 t₀] deriv (A τ) := by
      filter_upwards [hA_τ.continuousAt.eventually_ne hA0_ne] with t ht
      exact div_mul_cancel₀ _ ht
    have hGτ : AnalyticAt ℂ (G τ) t₀ := hA_τ.deriv.div hA_τ hA0_ne
    have hleib := iteratedDeriv_mul hGτ.contDiffAt hA_τ.contDiffAt (n := k)
    rw [hprod.iteratedDeriv_eq k, ← iteratedDeriv_succ', Finset.sum_range_succ,
      Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self] at hleib
    dsimp only [H]; rw [iteratedDeriv_zero] at hleib ⊢; field_simp; linear_combination hleib

private lemma analyticAt_temmeGCoeffByTau_saddlePointT0 {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ∀ k : ℕ, AnalyticAt ℂ (temmeGCoeffByTau n m k) (saddlePointT0 n m : ℂ) := by
  set t₀ := (saddlePointT0 n m : ℂ); have ht₀ := saddlePointT0_pos hm hmn
  have han_z := analyticOnNhd_temmeZComplex n m t₀ (ofReal_mem_temmeDomain hm hmn ht₀.le)
  have hA0 : dslope (temmeZComplex n m) t₀ t₀ ≠ 0 := by
    rw [dslope_same, deriv_temmeZComplex_ofReal hm hmn ht₀]
    exact Complex.ofReal_ne_zero.mpr (deriv_temmeZOfT_pos hm hmn ht₀).ne'
  have hraw := analyticAt_iteratedDeriv_logDeriv (Eventually.of_forall fun τ ↦ han_z.dslope τ)
    (analyticAt_iteratedDeriv_dslope_temmeZComplex hm hmn) hA0
  exact fun k ↦ ((hraw k).div analyticAt_const (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).congr
    (Eventually.of_forall fun τ ↦ (temmeGCoeffByTau_def n m k τ).symm)

private lemma analyticAt_temmeGCoeffByTau_ne {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hne : τ₀ ≠ saddlePointT0 n m) :
    ∀ k : ℕ, AnalyticAt ℂ (temmeGCoeffByTau n m k) (τ₀ : ℂ) := by
  set t₀ := (saddlePointT0 n m : ℂ); have ht₀ := saddlePointT0_pos hm hmn
  have han_z_t₀ := analyticOnNhd_temmeZComplex n m t₀ (ofReal_mem_temmeDomain hm hmn ht₀.le)
  have han_z_τ₀ := analyticOnNhd_temmeZComplex n m (τ₀ : ℂ) (ofReal_mem_temmeDomain hm hmn hτ₀.le)
  have ht₀_ne : t₀ ≠ (τ₀ : ℂ) := Complex.ofReal_injective.ne hne.symm
  have hz_ne : temmeZComplex n m t₀ - temmeZComplex n m (τ₀ : ℂ) ≠ 0 := by
    rw [temmeZComplex_ofReal hm hmn ht₀.le, temmeZComplex_ofReal hm hmn hτ₀.le,
      temmeZOfT_saddlePointT0 hm hmn, sub_ne_zero]
    exact Complex.ofReal_injective.ne (temmeZOfT_ne_saddlePointZ0 hm hmn hτ₀ hne).symm
  let A : ℂ → ℂ → ℂ := fun τ t ↦ temmeZComplex n m t - temmeZComplex n m τ
  have hA_coeff : ∀ j : ℕ, AnalyticAt ℂ (fun τ : ℂ ↦ iteratedDeriv j (A τ) t₀) (τ₀ : ℂ) := by
    rintro (_ | j)
    · exact analyticAt_const.sub han_z_τ₀
    · simp only [A, iteratedDeriv_fun_sub han_z_t₀.contDiffAt contDiffAt_const,
        iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero j), sub_zero]; exact analyticAt_const
  have hF_an := analyticAt_iteratedDeriv_logDeriv
    (Eventually.of_forall fun τ ↦ han_z_t₀.fun_sub analyticAt_const) hA_coeff hz_ne
  intro k
  have hsplit : AnalyticAt ℂ (fun τ : ℂ ↦ (iteratedDeriv k (fun t ↦ deriv (A τ) t / A τ t) t₀ -
      (-1 : ℂ) ^ k * (k.factorial : ℂ) / (t₀ - τ) ^ (k + 1)) / (k.factorial : ℂ)) (τ₀ : ℂ) :=
    ((hF_an k).sub (analyticAt_const.div ((analyticAt_const.sub analyticAt_id).pow (k + 1))
      (pow_ne_zero _ (sub_ne_zero.mpr ht₀_ne)))).div analyticAt_const
      (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  refine hsplit.congr ?_; filter_upwards [isOpen_ne.mem_nhds ht₀_ne.symm,
    (analyticAt_const.sub han_z_τ₀).continuousAt.eventually_ne hz_ne] with τ hτ_ne hsub_z
  have hsub_z' : temmeZComplex n m t₀ - temmeZComplex n m τ ≠ 0 := hsub_z
  have hG_eq : temmeGByTau n m τ =ᶠ[𝓝 t₀] fun t : ℂ ↦ deriv (A τ) t / A τ t - (t - τ)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hτ_ne.symm, han_z_t₀.eventually_analyticAt,
      (han_z_t₀.sub analyticAt_const).continuousAt.eventually_ne hsub_z']
      with t ht_τ ht_an hzt_ne
    have hzt' : A τ t ≠ 0 := hzt_ne
    have hmul : ∀ w : ℂ, (w - τ) * dslope (temmeZComplex n m) τ w = A τ w := fun w ↦ by
      simpa [A, smul_eq_mul] using sub_smul_dslope (temmeZComplex n m) τ w
    have hds_ne : dslope (temmeZComplex n m) τ t ≠ 0 :=
      right_ne_zero_of_mul ((hmul t).symm ▸ hzt')
    have hder := (((hasDerivAt_id t).sub_const τ).mul (ht_an.dslope τ).differentiableAt.hasDerivAt
      |>.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ (hmul w).symm)).deriv
    simp only [id_eq, one_mul] at hder; rw [temmeGByTau_def, hder, ← hmul t]
    have htτ : t - τ ≠ 0 := sub_ne_zero.mpr ht_τ; field_simp; ring
  have hFτ_an : AnalyticAt ℂ (fun t ↦ deriv (A τ) t / A τ t) t₀ :=
    (han_z_t₀.fun_sub analyticAt_const).deriv.div (han_z_t₀.fun_sub analyticAt_const) hsub_z'
  have hpole_an : AnalyticAt ℂ (fun t : ℂ ↦ (t - τ)⁻¹) t₀ :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hτ_ne.symm)
  rw [temmeGCoeffByTau_def, hG_eq.iteratedDeriv_eq k,
    iteratedDeriv_fun_sub hFτ_an.contDiffAt hpole_an.contDiffAt,
    iteratedDeriv_inv_sub hτ_ne.symm k]

/-- Complex analyticity in `τ` of `temmeGCoeffByTau n m k` at every `τ₀ > 0` (including the
removable singularity `τ₀ = t_0`). -/
theorem analyticAt_temmeGCoeffByTau_of_pos {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (k : ℕ) : AnalyticAt ℂ (temmeGCoeffByTau n m k) (τ₀ : ℂ) := by
  by_cases hne : τ₀ = saddlePointT0 n m
  · subst hne; exact analyticAt_temmeGCoeffByTau_saddlePointT0 hm hmn k
  · exact analyticAt_temmeGCoeffByTau_ne hm hmn hτ₀ hne k

/-- Convergent power series `g_k(τ) = ∑_{j ≥ 0} g_{j,k} (τ - t_0)^j` around `τ = t_0`
(``). -/
theorem hasSum_temmeGCoeffByTau_saddlePointT0 {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (k : ℕ) :
    ∀ᶠ τ : ℂ in 𝓝 (saddlePointT0 n m : ℂ), HasSum (fun j : ℕ ↦
      (iteratedDeriv j (temmeGCoeffByTau n m k) (saddlePointT0 n m : ℂ) / (j.factorial : ℂ)) *
        (τ - (saddlePointT0 n m : ℂ)) ^ j) (temmeGCoeffByTau n m k τ) :=
  analyticAt_eventually_hasSum_taylor
    (analyticAt_temmeGCoeffByTau_of_pos hm hmn (saddlePointT0_pos hm hmn) k)

/-- The saddle-point coefficient `G_k(t_0)` viewed as a real function of `τ > 0` via
`θ = temmeZOfT n m τ`. -/
def tauG (n m k : ℕ) (τ : ℝ) : ℝ :=
  (temmeCoeffG n m (temmeZOfT n m τ) k (saddlePointT0 n m : ℂ)).re

theorem tauG_def (n m k : ℕ) (τ : ℝ) : tauG n m k τ =
    (temmeCoeffG n m (temmeZOfT n m τ) k (saddlePointT0 n m : ℂ)).re := by rfl

/-- Identification `tauG n m 0 τ = (temmeGCoeffByTau n m 0 (τ : ℂ)).re` for all `τ > 0`. -/
theorem tauG_zero_eq {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {τ : ℝ} (hτ : 0 < τ) :
    tauG n m 0 τ = (temmeGCoeffByTau n m 0 (τ : ℂ)).re := by
  have hcoeff := temmeGCoeffByTau_tauParam hm hmn (temmeZOfT_pos hm hmn hτ) 0
  rw [tauParam_def, temmeTOfZ_temmeZOfT hm hmn hτ, temmeGCoeff_def, iteratedDeriv_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, ← temmeCoeffG_zero] at hcoeff
  rw [tauG_def, ← hcoeff]

/-- Differentiability of `τ ↦ tauG n m 0 τ` at every `τ > 0` (including `τ = t_0`). -/
theorem differentiableAt_tauG_zero {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {τ : ℝ} (hτ : 0 < τ) :
    DifferentiableAt ℝ (tauG n m 0) τ := by
  have hd : DifferentiableAt ℝ (fun s : ℝ ↦ (temmeGCoeffByTau n m 0 (s : ℂ)).re) τ :=
    (analyticAt_temmeGCoeffByTau_of_pos hm hmn hτ 0).differentiableAt.hasDerivAt
      |>.real_of_complex.differentiableAt
  exact hd.congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds hτ) fun _ hs ↦ tauG_zero_eq hm hmn hs)

/-- Off-saddle derivative formula for `τ ↦ G_0(t_0)(τ)` (``):
`d/dτ G_0(t_0)(τ) = z_1 z'(τ) / (z_0 - z(τ))^2 - 1 / (t_0 - τ)^2` for `τ > 0`, `τ ≠ t_0`. -/
theorem deriv_tauG_zero_of_ne {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) {τ : ℝ} (hτ : 0 < τ)
    (hne : τ ≠ saddlePointT0 n m) :
    deriv (tauG n m 0) τ =
      (temmeZCoeff n m 1).re * deriv (temmeZOfT n m) τ /
          (saddlePointZ0 n m - temmeZOfT n m τ) ^ 2 -
        1 / (saddlePointT0 n m - τ) ^ 2 := by
  set t₀ := saddlePointT0 n m; set z₀ := saddlePointZ0 n m; set c := (temmeZCoeff n m 1).re
  have hformula : (tauG n m 0) =ᶠ[𝓝 τ] fun s : ℝ ↦ c * (z₀ - temmeZOfT n m s)⁻¹ - (t₀ - s)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hτ, isOpen_ne.mem_nhds hne] with s hs hs_ne
    have hfg := temmeF_and_temmeG_saddlePointT0 hm hmn (temmeZOfT_pos hm hmn hs)
      (temmeZOfT_ne_saddlePointZ0 hm hmn hs hs_ne)
    rw [tauG_def, temmeCoeffG_zero, hfg.2, hfg.1, tauParam_def, temmeTOfZ_temmeZOfT hm hmn hs,
      ← temmeZCoeff_one_eq hm hmn]; simp only [Complex.sub_re, Complex.ofReal_re, one_div]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re, mul_comm]
  have hz_ne : z₀ - temmeZOfT n m τ ≠ 0 :=
    sub_ne_zero.mpr (temmeZOfT_ne_saddlePointZ0 hm hmn hτ hne).symm
  have hd_z := (hasDerivAt_temmeZOfT_of_ne hm hmn hτ hne).differentiableAt.hasDerivAt
  have hsub1 : HasDerivAt (fun s : ℝ ↦ z₀ - temmeZOfT n m s) (-deriv (temmeZOfT n m) τ) τ := by
    simpa using (hasDerivAt_const τ z₀).fun_sub hd_z
  have hsub2 : HasDerivAt (fun s : ℝ ↦ t₀ - s) (-1 : ℝ) τ := by
    simpa using (hasDerivAt_const τ t₀).fun_sub (hasDerivAt_id τ)
  have hd1 := (hsub1.inv hz_ne).const_mul c
  have hd2 := hsub2.inv (sub_ne_zero.mpr hne.symm)
  simp only [Pi.inv_def] at hd1 hd2
  rw [Filter.EventuallyEq.deriv_eq hformula, (hd1.fun_sub hd2).deriv]; ring

end Papers.arxiv_2111_11221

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

public import Papers.arxiv_2108_07681.DirichletScale
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Hilbert-Space Caputo–Volterra Energy Inequality and Unit-Ball Bump Profile

Proves the fundamental Hilbert-space energy inequality for the Riemann–Liouville Volterra integral
operator $y(t) = y_0 + I_{0^+}^\alpha \psi(t)$ of order $\alpha \in (0, 1)$, used for a priori
estimates and non-dissipativity arguments in `arXiv:2108.07681v1`, together with a smooth
compactly supported $D^1(\Omega)$ profile on the open unit ball $\Omega = B(0, 1) \subset
\mathbb{R}^d$. All results use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_07681.caputoDeriv_half_norm_sq_le`: Caputo quadratic chain rule inequality
  ${}^C D_{0^+}^\alpha (\frac{1}{2} \|u\|^2)(t) \le \langle {}^C D_{0^+}^\alpha u(t), u(t)
  \rangle$ for $C^1$ Hilbert-space curves with $u(0) = 0$.
* `Papers.arxiv_2108_07681.caputo_volterra_energy_ineq`: Volterra quadratic energy inequality
  $\frac{1}{2}(\|y(T)\|^2 - \|y_0\|^2) \le \frac{1}{\Gamma(\alpha)} \int_0^T (T - t)^{\alpha - 1}
  \langle \psi(t), y(t) \rangle\,\mathrm{d}t$.
* `Papers.arxiv_2108_07681.caputo_volterra_energy_nonpos`: coercivity consequence
  $\|y(T)\| \le \|y_0\|$ when $\langle \psi(t), y(t) \rangle \le 0$ on $[0, T]$.
* `Papers.arxiv_2108_07681.unitBallOpen`, `Papers.arxiv_2108_07681.unitBallBump`,
  `Papers.arxiv_2108_07681.bumpW1p0`, `Papers.arxiv_2108_07681.bumpDScaleOne`: the open unit
  ball $\Omega = B(0, 1) \subset \mathbb{R}^d$ and an explicit nonzero smooth element in
  $W_0^{1,2}(\Omega) \simeq D^1(\Omega)$.
-/

public noncomputable section

namespace Papers.arxiv_2108_07681

open Bornology Filter MeasureTheory Set TopologicalSpace
open TauCeti
open scoped Distributions InnerProductSpace RealInnerProductSpace Topology

/-! ### Section 1: Caputo Quadratic Chain Rule Inequality -/

section QuadraticChainRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma hasDerivAt_half_norm_sq {u : ℝ → H} {u' : H} {s : ℝ} (hu : HasDerivAt u u' s) :
    HasDerivAt (fun t ↦ ‖u t‖ ^ 2 / 2) ⟪u', u s⟫_ℝ s := by
  have h := hu.norm_sq.div_const 2
  refine h.congr_deriv ?_
  rw [mul_div_cancel_left₀ _ two_ne_zero, real_inner_comm]

private lemma integrableOn_sub_rpow_mul {α T : ℝ} (hα0 : 0 < α)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    IntegrableOn (fun t : ℝ ↦ (T - t) ^ (α - 1) * g t) (Ioo 0 T) := by
  have hrl := ContinuousOn.riemannLiouvilleIntegrable (α := α) (a := 0) (x := T) hα0 hg
  rw [riemannLiouvilleIntegrable_iff] at hrl
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  exact IntegrableOn.congr_fun (hrl.const_mul (Real.Gamma α)) (fun t _ ↦ by
    rw [smul_eq_mul]
    calc Real.Gamma α * ((T - t) ^ (α - 1) / Real.Gamma α * g t)
        = (Real.Gamma α / Real.Gamma α) * ((T - t) ^ (α - 1) * g t) := by ring
      _ = (T - t) ^ (α - 1) * g t := by rw [div_self hG_pos.ne', one_mul]) measurableSet_Ioo

/-- **Caputo quadratic chain rule inequality**: for $0 < \alpha < 1$, $t > 0$, and any $C^1$ curve
$u : \mathbb{R} \to H$ into a real Hilbert space with $u(0) = 0$,
$${}^C D_{0^+}^\alpha \left(\frac{1}{2}\|u\|^2\right)(t) \le
\left\langle {}^C D_{0^+}^\alpha u(t), u(t) \right\rangle.$$ -/
theorem caputoDeriv_half_norm_sq_le [CompleteSpace H] {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) {u : ℝ → H} (hu : ContDiff ℝ 1 u) (hu0 : u 0 = 0) :
    MeasureTheory.caputoDeriv α 0 (fun s ↦ ‖u s‖ ^ 2 / 2) t ≤
      ⟪MeasureTheory.caputoDeriv α 0 u t, u t⟫_ℝ := by
  have hu_diff : Differentiable ℝ u := (contDiff_one_iff_deriv.mp hu).1
  have hu'_cont : Continuous (deriv u) := (contDiff_one_iff_deriv.mp hu).2
  have hu_cont : Continuous u := hu.continuous
  let f : ℝ → ℝ := fun s ↦ ‖u s‖ ^ 2 / 2
  let g : ℝ → ℝ := fun s ↦ ‖u t - u s‖ ^ 2 / 2
  have hf_hd : ∀ s, HasDerivAt f ⟪deriv u s, u s⟫_ℝ s :=
    fun s ↦ hasDerivAt_half_norm_sq (hu_diff s).hasDerivAt
  have hg_hd : ∀ s, HasDerivAt g (-⟪deriv u s, u t - u s⟫_ℝ) s := by
    intro s
    have hd_sub : HasDerivAt (fun x ↦ u t - u x) (-deriv u s) s := by
      have hsub := (hasDerivAt_const s (u t)).sub (hu_diff s).hasDerivAt
      simpa only [Pi.sub_def, zero_sub] using hsub
    simpa [g, inner_neg_left] using hasDerivAt_half_norm_sq hd_sub
  have hderiv_rel : ∀ s, ⟪deriv u s, u t⟫_ℝ - deriv f s = -deriv g s := by
    intro s
    rw [(hf_hd s).deriv, (hg_hd s).deriv, inner_sub_right]
    ring
  have hG_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hu_int : RiemannLiouvilleIntegrable (1 - α) 0 (deriv u) t :=
    ContinuousOn.riemannLiouvilleIntegrable (by linarith) hu'_cont.continuousOn
  have hinner_eq : ⟪caputoDeriv α 0 u t, u t⟫_ℝ =
      ∫ s in Ioo 0 t, ((t - s) ^ (-α) / Real.Gamma (1 - α)) * ⟪deriv u s, u t⟫_ℝ := by
    rw [real_inner_comm, ← innerSL_apply_apply ℝ (u t), caputoDeriv_def,
      riemannLiouvilleIntegral_def]
    have hint : Integrable
        (fun s ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv u s)
        (volume.restrict (Ioo 0 t)) := hu_int
    rw [← (innerSL ℝ (u t)).integral_comp_comm hint]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [map_smul, innerSL_apply_apply, real_inner_comm, smul_eq_mul,
      show (1 : ℝ) - α - 1 = -α by ring]
  have hf_eq : caputoDeriv α 0 f t =
      ∫ s in Ioo 0 t, ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv f s := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring]
  have h_int1 : IntegrableOn
      (fun s ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * ⟪deriv u s, u t⟫_ℝ) (Ioo 0 t) := by
    have hc : ContinuousOn (fun s ↦ ⟪deriv u s, u t⟫_ℝ) (Icc 0 t) :=
      (hu'_cont.inner continuous_const).continuousOn
    simpa [smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring] using
      ContinuousOn.riemannLiouvilleIntegrable (α := 1 - α) (a := 0) (x := t) (by linarith) hc
  have h_int2 : IntegrableOn
      (fun s ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * deriv f s) (Ioo 0 t) := by
    have hc : ContinuousOn (deriv f) (Icc 0 t) := by
      have h_eq : deriv f = fun s ↦ ⟪deriv u s, u s⟫_ℝ := funext fun s ↦ (hf_hd s).deriv
      rw [h_eq]
      exact (hu'_cont.inner hu_cont).continuousOn
    simpa [smul_eq_mul, show (1 : ℝ) - α - 1 = -α by ring] using
      ContinuousOn.riemannLiouvilleIntegrable (α := 1 - α) (a := 0) (x := t) (by linarith) hc
  let h : ℝ → ℝ := fun s ↦ (t - s) ^ (-α) * (-deriv g s)
  have hdiff_eq : ⟪caputoDeriv α 0 u t, u t⟫_ℝ - caputoDeriv α 0 f t =
      (Real.Gamma (1 - α))⁻¹ * ∫ s in Ioo 0 t, h s := by
    rw [hinner_eq, hf_eq, ← integral_sub h_int1 h_int2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [← mul_sub, hderiv_rel s, div_eq_inv_mul]
    dsimp only [h]
    ring
  rw [← sub_nonneg, hdiff_eq]
  refine mul_nonneg (inv_nonneg.mpr hG_pos.le) ?_
  have hh_int : IntegrableOn h (Ioo 0 t) := by
    have hc : ContinuousOn (fun s ↦ -deriv g s) (Icc 0 t) := by
      have h_eq : (fun s ↦ -deriv g s) = fun s ↦ ⟪deriv u s, u t - u s⟫_ℝ :=
        funext fun s ↦ by rw [(hg_hd s).deriv, neg_neg]
      rw [h_eq]
      exact (hu'_cont.inner (continuous_const.sub hu_cont)).continuousOn
    simpa only [h, show (1 : ℝ) - α - 1 = -α by ring] using
      integrableOn_sub_rpow_mul (α := 1 - α) (by linarith) hc
  let φ : ℝ → ℝ := fun s ↦ (t - s) ^ (-α) * g s
  have hφ_lower : ∀ b ∈ Ioo 0 t, -φ b ≤ ∫ s in Ioo 0 b, h s := by
    intro b hb
    have hts_pos : ∀ s ∈ Icc 0 b, 0 < t - s := fun s hs ↦ sub_pos.mpr (hs.2.trans_lt hb.2)
    have hφ_hd : ∀ s ∈ uIcc 0 b,
        HasDerivAt φ (α * (t - s) ^ (-α - 1) * g s + (t - s) ^ (-α) * deriv g s) s := by
      intro s hs
      rw [uIcc_of_le hb.1.le] at hs
      have hpow : HasDerivAt (fun x ↦ (t - x) ^ (-α)) (α * (t - s) ^ (-α - 1)) s := by
        have hsub : HasDerivAt (fun x ↦ t - x) (-1 : ℝ) s := by
          have hs0 := (hasDerivAt_const s t).sub (hasDerivAt_id' s)
          simpa only [Pi.sub_def, zero_sub] using hs0
        refine (hsub.rpow_const (p := -α) (Or.inl (hts_pos s hs).ne')).congr_deriv ?_
        ring
      have hmul := hpow.mul (hg_hd s)
      rw [← (hg_hd s).deriv] at hmul
      exact hmul
    have hg_cont : Continuous g := ((continuous_const.sub hu_cont).norm.pow 2).div_const 2
    have hderiv_g_cont : Continuous (deriv g) := by
      have h_eq : deriv g = fun s ↦ -⟪deriv u s, u t - u s⟫_ℝ :=
        funext fun s ↦ (hg_hd s).deriv
      rw [h_eq]
      exact (hu'_cont.inner (continuous_const.sub hu_cont)).neg
    have hpow1_cont : ContinuousOn (fun s ↦ (t - s) ^ (-α - 1)) (Icc 0 b) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (hts_pos s hs).ne'
    have hpow0_cont : ContinuousOn (fun s ↦ (t - s) ^ (-α)) (Icc 0 b) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun s hs ↦ Or.inl (hts_pos s hs).ne'
    have hi1 : IntervalIntegrable (fun s ↦ α * (t - s) ^ (-α - 1) * g s) volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb.1.le]
      exact (((continuousOn_const.mul hpow1_cont).mul hg_cont.continuousOn)).integrableOn_Icc
    have hi2 : IntervalIntegrable (fun s ↦ (t - s) ^ (-α) * deriv g s) volume 0 b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb.1.le]
      exact (hpow0_cont.mul hderiv_g_cont.continuousOn).integrableOn_Icc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_hd (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    have hh_eq : ∫ s in Ioo 0 b, h s = -∫ s in (0 : ℝ)..b, (t - s) ^ (-α) * deriv g s := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.1.le,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [h]
      ring
    have hi1_nonneg : 0 ≤ ∫ s in (0 : ℝ)..b, α * (t - s) ^ (-α - 1) * g s := by
      refine intervalIntegral.integral_nonneg hb.1.le fun s hs ↦ ?_
      have hts : 0 ≤ t - s := (hts_pos s hs).le
      have hg_nn : 0 ≤ g s := div_nonneg (sq_nonneg _) zero_le_two
      positivity
    have hφ0_nonneg : 0 ≤ φ 0 := by
      dsimp only [φ, g]
      rw [hu0, sub_zero]
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (div_nonneg (sq_nonneg _) zero_le_two)
    linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'_cont.continuousOn
  have hφ_upper : ∀ b ∈ Ioo 0 t, φ b ≤ (M ^ 2 / 2) * (t - b) ^ (2 - α) := by
    intro b hb
    have hmvt : ‖u t - u b‖ ≤ M * ‖t - b‖ :=
      (convex_Icc 0 t).norm_image_sub_le_of_norm_deriv_le
        (fun x _ ↦ hu_diff x) (fun x hx ↦ hM x hx) (Ioo_subset_Icc_self hb) ⟨ht.le, le_rfl⟩
    have htb : 0 < t - b := sub_pos.mpr hb.2
    rw [Real.norm_eq_abs, abs_of_pos htb] at hmvt
    have hg_le : g b ≤ (M ^ 2 / 2) * (t - b) ^ (2 : ℝ) := by
      dsimp only [g]
      have hsq : ‖u t - u b‖ ^ 2 ≤ (M * (t - b)) ^ 2 := by gcongr
      calc ‖u t - u b‖ ^ 2 / 2
          ≤ (M * (t - b)) ^ 2 / 2 := by gcongr
        _ = (M ^ 2 / 2) * (t - b) ^ (2 : ℝ) := by simp only [Real.rpow_two]; ring
    calc φ b
        = (t - b) ^ (-α) * g b := rfl
      _ ≤ (t - b) ^ (-α) * ((M ^ 2 / 2) * (t - b) ^ (2 : ℝ)) := by gcongr
      _ = (M ^ 2 / 2) * ((t - b) ^ (-α) * (t - b) ^ (2 : ℝ)) := by ring
      _ = (M ^ 2 / 2) * (t - b) ^ (2 - α) := by
          rw [← Real.rpow_add htb, show -α + (2 : ℝ) = 2 - α by ring]
  let bseq : ℕ → ℝ := fun k ↦ t - t / ((k : ℝ) + 2)
  have hb_mem : ∀ k : ℕ, bseq k ∈ Ioo 0 t := by
    intro k
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_pos : 0 < t / ((k : ℝ) + 2) := by positivity
    have hdiv_lt : t / ((k : ℝ) + 2) < t := div_lt_self ht hk2
    exact ⟨sub_pos.mpr hdiv_lt, sub_lt_self t hdiv_pos⟩
  have hε_tendsto : Tendsto (fun k : ℕ ↦ t / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 2)
  have hb_tendsto : Tendsto bseq atTop (𝓝 t) := by
    simpa [bseq] using tendsto_const_nhds.sub hε_tendsto
  have hupper_tendsto : Tendsto (fun k : ℕ ↦ -((M ^ 2 / 2) * (t - bseq k) ^ (2 - α)))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun k : ℕ ↦ t - bseq k) atTop (𝓝 0) := by
      simpa [bseq] using hε_tendsto
    have hrpow : Tendsto (fun k : ℕ ↦ (t - bseq k) ^ (2 - α)) atTop (𝓝 ((0 : ℝ) ^ (2 - α))) :=
      hsub.rpow_const (Or.inr (by linarith))
    rw [Real.zero_rpow (by linarith)] at hrpow
    simpa using (tendsto_const_nhds.mul hrpow).neg
  have hint_tendsto : Tendsto (fun k : ℕ ↦ ∫ s in Ioo 0 (bseq k), h s) atTop
      (𝓝 (∫ s in Ioo 0 t, h s)) := by
    let μ : Measure ℝ := volume.restrict (Ioo 0 t)
    have heq : ∀ k : ℕ, ∫ s in Ioo 0 (bseq k), h s =
        ∫ s, (Ioo 0 (bseq k)).indicator h s ∂μ := by
      intro k
      have hsub : Ioo 0 (bseq k) ⊆ Ioo 0 t := Ioo_subset_Ioo_right (hb_mem k).2.le
      rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict_of_subset hsub]
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖h s‖)
      (fun k ↦ (hh_int.aestronglyMeasurable.indicator measurableSet_Ioo))
      hh_int.norm (fun k ↦ ae_of_all _ fun s ↦ ?_) ?_
    · by_cases hs : s ∈ Ioo 0 (bseq k)
      · simp [hs]
      · simp [hs]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hev : ∀ᶠ k in atTop, s < bseq k := hb_tendsto.eventually (lt_mem_nhds hs.2)
      refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
      exact (indicator_of_mem (show s ∈ Ioo 0 (bseq k) from ⟨hs.1, hk⟩) h).symm
  have hle_seq : ∀ k : ℕ, -((M ^ 2 / 2) * (t - bseq k) ^ (2 - α)) ≤
      ∫ s in Ioo 0 (bseq k), h s :=
    fun k ↦ (neg_le_neg (hφ_upper (bseq k) (hb_mem k))).trans (hφ_lower (bseq k) (hb_mem k))
  exact le_of_tendsto_of_tendsto' hupper_tendsto hint_tendsto hle_seq

end QuadraticChainRule

/-! ### Section 2: Causal Mollification and Volterra Energy Inequality -/

section VolterraEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def causalBump (n : ℕ) : ContDiffBump (1 / (2 * ((n : ℝ) + 1))) where
  rIn := 1 / (4 * ((n : ℝ) + 1))
  rOut := 1 / (2 * ((n : ℝ) + 1))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_div_lt_one_div (by positivity) (by positivity)]
    linarith

private def causalMollifier (n : ℕ) : ℝ → ℝ :=
  (causalBump n).normed volume

private lemma causalMollifier_support (n : ℕ) :
    Function.support (causalMollifier n) = Ioo 0 (1 / ((n : ℝ) + 1)) := by
  dsimp only [causalMollifier]
  rw [(causalBump n).support_normed_eq, Real.ball_eq_Ioo]
  dsimp only [causalBump]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  congr 1 <;> field_simp <;> ring

private lemma causalMollifier_eq_zero_of_nonpos {n : ℕ} {x : ℝ} (hx : x ≤ 0) :
    causalMollifier n x = 0 := by
  rw [← Function.notMem_support, causalMollifier_support n]
  exact fun h ↦ not_le_of_gt h.1 hx

private lemma causalMollifier_nonneg (n : ℕ) (x : ℝ) : 0 ≤ causalMollifier n x :=
  (causalBump n).nonneg_normed x

private lemma causalMollifier_contDiff (n : ℕ) : ContDiff ℝ 1 (causalMollifier n) :=
  (causalBump n).contDiff_normed

private def mollifiedSource (T : ℝ) (ψ : ℝ → H) (n : ℕ) (t : ℝ) : H :=
  ∫ s in Ioc 0 T, causalMollifier n (t - s) • ψ s

private lemma mollifiedSource_eq_zero_of_nonpos {T : ℝ} {ψ : ℝ → H} (n : ℕ) {t : ℝ}
    (ht : t ≤ 0) : mollifiedSource T ψ n t = 0 := by
  dsimp only [mollifiedSource]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
  rw [causalMollifier_eq_zero_of_nonpos (by linarith [hs.1]), zero_smul]

private lemma mollifiedSource_norm_le {T M : ℝ} (hT : 0 < T) {ψ : ℝ → H}
    (hψ : ContinuousOn ψ (Icc 0 T)) (hM : ∀ s ∈ Icc 0 T, ‖ψ s‖ ≤ M) (n : ℕ) (t : ℝ) :
    ‖mollifiedSource T ψ n t‖ ≤ M := by
  have hM_nn : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0 ⟨le_rfl, hT.le⟩)
  have hρ_cont : Continuous (causalMollifier n) := (causalBump n).continuous_normed
  have hint_rhs : IntegrableOn (fun s ↦ causalMollifier n (t - s) * M) (Ioc 0 T) := by
    have hc : Continuous fun s ↦ causalMollifier n (t - s) * M :=
      (hρ_cont.comp (continuous_const.sub continuous_id)).mul continuous_const
    exact hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnorm_le : ‖mollifiedSource T ψ n t‖ ≤ ∫ s in Ioc 0 T, causalMollifier n (t - s) * M := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on ?_ hint_rhs measurableSet_Ioc fun s hs ↦ ?_
    · exact ((hρ_cont.comp (continuous_const.sub continuous_id)).continuousOn.smul
        hψ).norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (causalMollifier_nonneg n _)]
      exact mul_le_mul_of_nonneg_left (hM s (Ioc_subset_Icc_self hs))
        (causalMollifier_nonneg n _)
  refine hnorm_le.trans ?_
  have hcomp : ∫ s in Ioc 0 T, causalMollifier n (t - s) * M =
      M * ∫ u in Ioc (t - T) t, causalMollifier n u := by
    rw [integral_mul_const, mul_comm, ← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_comp_sub_left (causalMollifier n) t, sub_zero,
      intervalIntegral.integral_of_le (by linarith)]
  rw [hcomp]
  have hle1 : ∫ u in Ioc (t - T) t, causalMollifier n u ≤ 1 := by
    calc ∫ u in Ioc (t - T) t, causalMollifier n u
        ≤ ∫ u, causalMollifier n u :=
          setIntegral_le_integral (causalBump n).integrable_normed
            (Eventually.of_forall (causalMollifier_nonneg n))
      _ = 1 := (causalBump n).integral_normed
  exact (mul_le_mul_of_nonneg_left hle1 hM_nn).trans (by rw [mul_one])

private lemma mollifiedSource_contDiff_and_deriv_bound {T M : ℝ} (hT : 0 < T) {ψ : ℝ → H}
    (hψ : ContinuousOn ψ (Icc 0 T)) (hM : ∀ s ∈ Icc 0 T, ‖ψ s‖ ≤ M) (n : ℕ) :
    ContDiff ℝ 1 (mollifiedSource T ψ n) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖deriv (mollifiedSource T ψ n) t‖ ≤ C := by
  have hρ_cd : ContDiff ℝ 1 (causalMollifier n) := causalMollifier_contDiff n
  have hρ_cont : Continuous (causalMollifier n) := hρ_cd.continuous
  have hρ_diff : Differentiable ℝ (causalMollifier n) := (contDiff_one_iff_deriv.mp hρ_cd).1
  have hρ'_cont : Continuous (deriv (causalMollifier n)) := (contDiff_one_iff_deriv.mp hρ_cd).2
  have hρ'_cpt : HasCompactSupport (deriv (causalMollifier n)) :=
    (causalBump n).hasCompactSupport_normed.deriv
  obtain ⟨K, hK⟩ := hρ'_cont.bounded_above_of_compact_support hρ'_cpt
  have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hM_nn : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0 ⟨le_rfl, hT.le⟩)
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let F : ℝ → ℝ → H := fun t s ↦ causalMollifier n (t - s) • ψ s
  let F' : ℝ → ℝ → H := fun t s ↦ deriv (causalMollifier n) (t - s) • ψ s
  have hF_meas : ∀ t, AEStronglyMeasurable (F t) μ := fun t ↦
    ((hρ_cont.comp (continuous_const.sub continuous_id)).continuousOn.smul hψ).mono
      Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc
  have hF'_meas : ∀ t, AEStronglyMeasurable (F' t) μ := fun t ↦
    ((hρ'_cont.comp (continuous_const.sub continuous_id)).continuousOn.smul hψ).mono
      Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc
  have hbound_int : Integrable (fun _ : ℝ ↦ K * M) μ := by
    change IntegrableOn (fun _ : ℝ ↦ K * M) (Ioc 0 T)
    exact integrableOn_const (by simp)
  have hF_hd : ∀ t₀, HasDerivAt (mollifiedSource T ψ n) (∫ s, F' t₀ s ∂μ) t₀ := by
    intro t₀
    have hF_int : Integrable (F t₀) μ := by
      change IntegrableOn (F t₀) (Ioc 0 T)
      exact (((hρ_cont.comp (continuous_const.sub continuous_id)).continuousOn.smul
        hψ).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have h_bound : ∀ᵐ s ∂μ, ∀ t ∈ (univ : Set ℝ), ‖F' t s‖ ≤ K * M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs t _
      rw [norm_smul]
      exact mul_le_mul (hK _) (hM s (Ioc_subset_Icc_self hs)) (norm_nonneg _) hK_nn
    have h_diff : ∀ᵐ s ∂μ, ∀ t ∈ (univ : Set ℝ), HasDerivAt (F · s) (F' t s) t := by
      refine ae_of_all _ fun s t _ ↦ ?_
      have hsub : HasDerivAt (fun x ↦ x - s) 1 t := by
        simpa using (hasDerivAt_id' t).sub_const s
      have hcomp := ((hρ_diff (t - s)).hasDerivAt.comp t hsub).smul_const (ψ s)
      simpa [F, F', mul_one] using hcomp
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
      (Eventually.of_forall hF_meas) hF_int (hF'_meas t₀) h_bound hbound_int h_diff).2
  have hderiv_eq : deriv (mollifiedSource T ψ n) = fun t ↦ ∫ s, F' t s ∂μ :=
    funext fun t ↦ (hF_hd t).deriv
  have hderiv_cont : Continuous (deriv (mollifiedSource T ψ n)) := by
    rw [hderiv_eq, continuous_iff_continuousAt]
    intro t₀
    refine continuousAt_of_dominated (Eventually.of_forall hF'_meas) ?_ hbound_int ?_
    · refine Eventually.of_forall fun t ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [norm_smul]
      exact mul_le_mul (hK _) (hM s (Ioc_subset_Icc_self hs)) (norm_nonneg _) hK_nn
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      exact ((hρ'_cont.comp
        (continuous_id.sub continuous_const)).smul continuous_const).continuousAt
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hF_hd t).differentiableAt, hderiv_cont⟩,
    T * (K * M), by positivity, fun t ↦ ?_⟩
  rw [hderiv_eq]
  have hle_int : ‖∫ s, F' t s ∂μ‖ ≤ ∫ _ : ℝ, K * M ∂μ := by
    refine norm_integral_le_of_norm_le hbound_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_smul]
    exact mul_le_mul (hK _) (hM s (Ioc_subset_Icc_self hs)) (norm_nonneg _) hK_nn
  refine hle_int.trans_eq ?_
  change ∫ _ in Ioc 0 T, K * M = T * (K * M)
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT.le, sub_zero]

private lemma mollifiedSource_tendsto [CompleteSpace H] {T : ℝ} (hT : 0 < T) {ψ : ℝ → H}
    (hψ : ContinuousOn ψ (Icc 0 T)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    Tendsto (fun n ↦ mollifiedSource T ψ n t) atTop (𝓝 (ψ t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hc : ContinuousAt ψ t := hψ.continuousAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ_pos ht.1)
  refine ⟨N, fun n hn ↦ ?_⟩
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  have hr_le : r ≤ 1 / ((N : ℝ) + 1) := by
    dsimp only [r]
    gcongr
  have hr_lt_δ : r < δ := hr_le.trans_lt (hN.trans_le (min_le_left _ _))
  have hr_lt_t : r < t := hr_le.trans_lt (hN.trans_le (min_le_right _ _))
  have hρ_cont : Continuous (causalMollifier n) := (causalBump n).continuous_normed
  have hmem_Icc : ∀ u ∈ Icc 0 r, t - u ∈ Icc 0 T := fun u hu ↦
    ⟨by linarith [hu.2, hr_lt_t], by linarith [hu.1, ht.2]⟩
  have hIoc_eq : mollifiedSource T ψ n t = ∫ u in Ioc 0 r, causalMollifier n u • ψ (t - u) := by
    dsimp only [mollifiedSource]
    rw [← intervalIntegral.integral_of_le hT.le]
    have hcongr : ∫ s in (0 : ℝ)..T, causalMollifier n (t - s) • ψ s =
        ∫ s in (0 : ℝ)..T, causalMollifier n (t - s) • ψ (t - (t - s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [sub_sub_cancel]
    rw [hcongr,
      intervalIntegral.integral_comp_sub_left (fun u ↦ causalMollifier n u • ψ (t - u)) t,
      sub_zero, intervalIntegral.integral_of_le (by linarith [ht.2])]
    have hsub : Ioc 0 r ⊆ Ioc (t - T) t := Ioc_subset_Ioc (by linarith [ht.2]) hr_lt_t.le
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1
    ext u
    by_cases hu : u ∈ Ioc 0 r
    · simp [hu, hsub hu]
    · have hzero : causalMollifier n u = 0 := by
        rw [← Function.notMem_support, causalMollifier_support n]
        exact fun h ↦ hu ⟨h.1, h.2.le⟩
      simp [hu, hzero]
  have hint1 : ∫ u in Ioc 0 r, causalMollifier n u = 1 := by
    calc ∫ u in Ioc 0 r, causalMollifier n u
        = ∫ u, causalMollifier n u := by
          refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
          rw [← Function.notMem_support, causalMollifier_support n]
          exact fun h ↦ hu ⟨h.1, h.2.le⟩
      _ = 1 := (causalBump n).integral_normed
  have hconst_eq : ψ t = ∫ u in Ioc 0 r, causalMollifier n u • ψ t := by
    rw [integral_smul_const, hint1, one_smul]
  have hi1 : IntegrableOn (fun u ↦ causalMollifier n u • ψ (t - u)) (Ioc 0 r) := by
    have hcont : ContinuousOn (fun u ↦ causalMollifier n u • ψ (t - u)) (Icc 0 r) :=
      hρ_cont.continuousOn.smul (hψ.comp (continuousOn_const.sub continuousOn_id) hmem_Icc)
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun u ↦ causalMollifier n u • ψ t) (Ioc 0 r) :=
    (hρ_cont.continuousOn.smul continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdiff_eq : mollifiedSource T ψ n t - ψ t =
      ∫ u in Ioc 0 r, causalMollifier n u • (ψ (t - u) - ψ t) := by
    rw [hIoc_eq]
    nth_rw 1 [hconst_eq]
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rw [smul_sub]
  have hbound : IntegrableOn (fun u ↦ causalMollifier n u * (ε / 2)) (Ioc 0 r) :=
    (hρ_cont.continuousOn.mul continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [dist_eq_norm, hdiff_eq]
  calc ‖∫ u in Ioc 0 r, causalMollifier n u • (ψ (t - u) - ψ t)‖
      ≤ ∫ u in Ioc 0 r, causalMollifier n u * (ε / 2) := by
        refine norm_integral_le_of_norm_le hbound ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (causalMollifier_nonneg n u)]
        refine mul_le_mul_of_nonneg_left ?_ (causalMollifier_nonneg n u)
        have hdist : dist (t - u) t < δ := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hu.1]
          exact hu.2.trans_lt hr_lt_δ
        simpa only [dist_eq_norm] using (hδ hdist).le
    _ = ε / 2 := by rw [integral_mul_const, hint1, one_mul]
    _ < ε := half_lt_self hε

private def mollifiedState (α T : ℝ) (ψ : ℝ → H) (n : ℕ) (t : ℝ) : H :=
  MeasureTheory.riemannLiouvilleIntegral α 0 (mollifiedSource T ψ n) t

private def extendedState (α T : ℝ) (ψ : ℝ → H) (n : ℕ) (t : ℝ) : H :=
  (Real.Gamma α)⁻¹ • ∫ u in Ioc 0 T, u ^ (α - 1) • mollifiedSource T ψ n (t - u)

private lemma extendedState_eq_mollifiedState {α T : ℝ} (hα0 : 0 < α)
    (hT : 0 < T) {ψ : ℝ → H} (hψ : ContinuousOn ψ (Icc 0 T)) (n : ℕ) :
    EqOn (mollifiedState α T ψ n) (extendedState α T ψ n) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
  have hM_nn : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0 ⟨le_rfl, hT.le⟩)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [mollifiedState, riemannLiouvilleIntegral_same, extendedState]
    have hzero : ∫ u in Ioc 0 T, u ^ (α - 1) • mollifiedSource T ψ n (0 - u) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      rw [mollifiedSource_eq_zero_of_nonpos n (by linarith [hu.1]), smul_zero]
    rw [hzero, smul_zero]
  · have hψn_cont : Continuous (mollifiedSource T ψ n) :=
      (mollifiedSource_contDiff_and_deriv_bound hT hψ hM n).1.continuous
    have hI_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1) • mollifiedSource T ψ n (t - u))
        volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      have hdom : IntegrableOn (fun u : ℝ ↦ M * u ^ (α - 1)) (Ioc 0 T) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul M)
      have hpow : ContinuousOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioc 0 T) :=
        ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl hu.1.ne'
      have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (α - 1) • mollifiedSource T ψ n (t - u))
          (Ioc 0 T) :=
        hpow.smul (hψn_cont.comp (continuous_const.sub continuous_id)).continuousOn
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu.1 _), mul_comm M]
      exact mul_le_mul_of_nonneg_left (mollifiedSource_norm_le hT hψ hM n _)
        (Real.rpow_pos_of_pos hu.1 _).le
    have hI1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1) • mollifiedSource T ψ n (t - u))
        volume 0 t :=
      hI_int.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht.2)
    have hI2 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1) • mollifiedSource T ψ n (t - u))
        volume t T :=
      hI_int.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le hT.le]; exact Icc_subset_Icc_left ht.1)
    have hsplit : ∫ u in (0 : ℝ)..T, u ^ (α - 1) • mollifiedSource T ψ n (t - u) =
        ∫ u in (0 : ℝ)..t, u ^ (α - 1) • mollifiedSource T ψ n (t - u) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
      have hzero : ∫ u in t..T, u ^ (α - 1) • mollifiedSource T ψ n (t - u) = 0 := by
        rw [intervalIntegral.integral_of_le ht.2]
        refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
        rw [mollifiedSource_eq_zero_of_nonpos n (by linarith [hu.1]), smul_zero]
      rw [hzero, add_zero]
    dsimp only [mollifiedState, extendedState]
    rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1]
    have hpull : ∫ s in (0 : ℝ)..t, ((t - s) ^ (α - 1) / Real.Gamma α) • mollifiedSource T ψ n s =
        (Real.Gamma α)⁻¹ • ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) • mollifiedSource T ψ n s := by
      rw [← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [smul_smul, div_eq_inv_mul, mul_comm]
    have hcongr : ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) • mollifiedSource T ψ n s =
        ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) • mollifiedSource T ψ n (t - (t - s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by rw [sub_sub_cancel]
    rw [hpull, hcongr, intervalIntegral.integral_comp_sub_left
      (fun u ↦ u ^ (α - 1) • mollifiedSource T ψ n (t - u)) t, sub_self, sub_zero,
      ← intervalIntegral.integral_of_le hT.le, hsplit]

private lemma extendedState_contDiff {α T : ℝ} (hα0 : 0 < α) (hT : 0 < T)
    {ψ : ℝ → H} (hψ : ContinuousOn ψ (Icc 0 T)) (n : ℕ) :
    ContDiff ℝ 1 (extendedState α T ψ n) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
  obtain ⟨hψn_cd, C, hC_nn, hC⟩ := mollifiedSource_contDiff_and_deriv_bound hT hψ hM n
  have hψn_cont : Continuous (mollifiedSource T ψ n) := hψn_cd.continuous
  have hψn_diff : Differentiable ℝ (mollifiedSource T ψ n) :=
    (contDiff_one_iff_deriv.mp hψn_cd).1
  have hψn'_cont : Continuous (deriv (mollifiedSource T ψ n)) :=
    (contDiff_one_iff_deriv.mp hψn_cd).2
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  let G : ℝ → ℝ → H := fun t u ↦ u ^ (α - 1) • mollifiedSource T ψ n (t - u)
  let G' : ℝ → ℝ → H := fun t u ↦ u ^ (α - 1) • deriv (mollifiedSource T ψ n) (t - u)
  have hpow_cont : ContinuousOn (fun u : ℝ ↦ u ^ (α - 1)) (Ioc 0 T) :=
    ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl hu.1.ne'
  have hG_meas : ∀ t, AEStronglyMeasurable (G t) μ := fun t ↦
    (hpow_cont.smul (hψn_cont.comp (continuous_const.sub continuous_id)).continuousOn
      ).aestronglyMeasurable measurableSet_Ioc
  have hG'_meas : ∀ t, AEStronglyMeasurable (G' t) μ := fun t ↦
    (hpow_cont.smul (hψn'_cont.comp (continuous_const.sub continuous_id)).continuousOn
      ).aestronglyMeasurable measurableSet_Ioc
  have hbound_int : Integrable (fun u : ℝ ↦ C * u ^ (α - 1)) μ := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ C * u ^ (α - 1)) volume 0 T :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp h0
  have hdom_int : Integrable (fun u : ℝ ↦ M * u ^ (α - 1)) μ := by
    have h0 : IntervalIntegrable (fun u : ℝ ↦ M * u ^ (α - 1)) volume 0 T :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul M
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp h0
  have hG_hd : ∀ t₀, HasDerivAt (fun t ↦ ∫ u, G t u ∂μ) (∫ u, G' t₀ u ∂μ) t₀ := by
    intro t₀
    have hG_int : Integrable (G t₀) μ := by
      refine hdom_int.mono' (hG_meas t₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu.1 _), mul_comm M]
      exact mul_le_mul_of_nonneg_left (mollifiedSource_norm_le hT hψ hM n _)
        (Real.rpow_pos_of_pos hu.1 _).le
    have h_bound : ∀ᵐ u ∂μ, ∀ t ∈ (univ : Set ℝ), ‖G' t u‖ ≤ C * u ^ (α - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu t _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu.1 _), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC _) (Real.rpow_pos_of_pos hu.1 _).le
    have h_diff : ∀ᵐ u ∂μ, ∀ t ∈ (univ : Set ℝ), HasDerivAt (G · u) (G' t u) t := by
      refine ae_of_all _ fun u t _ ↦ ?_
      have hsub : HasDerivAt (fun x ↦ x - u) 1 t := by
        simpa using (hasDerivAt_id' t).sub_const u
      have hcomp : HasDerivAt (fun x ↦ u ^ (α - 1) • mollifiedSource T ψ n (x - u))
          (u ^ (α - 1) • ((1 : ℝ) • deriv (mollifiedSource T ψ n) (t - u))) t :=
        ((hψn_diff (t - u)).hasDerivAt.scomp t hsub).const_smul (u ^ (α - 1))
      simpa only [G, G', one_smul] using hcomp
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
      (Eventually.of_forall hG_meas) hG_int (hG'_meas t₀) h_bound hbound_int h_diff).2
  have hderiv_cont : Continuous (fun t ↦ ∫ u, G' t u ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    refine continuousAt_of_dominated (Eventually.of_forall hG'_meas) ?_ hbound_int ?_
    · refine Eventually.of_forall fun t ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu.1 _), mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC _) (Real.rpow_pos_of_pos hu.1 _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u _
      exact (continuous_const.smul
        (hψn'_cont.comp (continuous_id.sub continuous_const))).continuousAt
  have hcd_int : ContDiff ℝ 1 (fun t ↦ ∫ u, G t u ∂μ) := by
    have hderiv_eq : deriv (fun t ↦ ∫ u, G t u ∂μ) = fun t ↦ ∫ u, G' t u ∂μ :=
      funext fun t ↦ (hG_hd t).deriv
    rw [contDiff_one_iff_deriv, hderiv_eq]
    exact ⟨fun t ↦ (hG_hd t).differentiableAt, hderiv_cont⟩
  exact hcd_int.const_smul (Real.Gamma α)⁻¹

private lemma caputo_volterra_energy_ineq_zero [CompleteSpace H] {α T : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hT : 0 < T) {ψ : ℝ → H} (hψ : ContinuousOn ψ (Icc 0 T)) :
    let z : ℝ → H := fun t ↦ MeasureTheory.riemannLiouvilleIntegral α 0 ψ t
    ‖z T‖ ^ 2 / 2 ≤
      (Real.Gamma α)⁻¹ * ∫ t in (0 : ℝ)..T, (T - t) ^ (α - 1) * ⟪ψ t, z t⟫_ℝ := by
  intro z
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
  have hM_nn : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0 ⟨le_rfl, hT.le⟩)
  have hGα_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hGα1_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  let B : ℝ := M * T ^ α / Real.Gamma (α + 1)
  have hB_nn : 0 ≤ B := by positivity
  have h_approx_ineq : ∀ n : ℕ, ‖mollifiedState α T ψ n T‖ ^ 2 / 2 ≤
      (Real.Gamma α)⁻¹ * ∫ t in Ioo 0 T,
        (T - t) ^ (α - 1) * ⟪mollifiedSource T ψ n t, mollifiedState α T ψ n t⟫_ℝ := by
    intro n
    let ψn := mollifiedSource T ψ n
    let zn := mollifiedState α T ψ n
    let wn := extendedState α T ψ n
    have hψn_cd := (mollifiedSource_contDiff_and_deriv_bound hT hψ hM n).1
    have hψn_cont : Continuous ψn := hψn_cd.continuous
    have heq : EqOn zn wn (Icc 0 T) := extendedState_eq_mollifiedState hα0 hT hψ n
    have hwn_cd : ContDiff ℝ 1 wn := extendedState_contDiff hα0 hT hψ n
    have hzn_cd : ContDiffOn ℝ 1 zn (Icc 0 T) := hwn_cd.contDiffOn.congr heq
    have hzn0 : zn 0 = 0 := riemannLiouvilleIntegral_same α 0 ψn
    have hwn0 : wn 0 = 0 := by rw [← heq ⟨le_rfl, hT.le⟩, hzn0]
    have hcap_wn : ∀ t ∈ Ioo 0 T, caputoDeriv α 0 wn t = ψn t := by
      intro t ht
      have hrl1 : riemannLiouvilleDeriv α 0 zn t = ψn t :=
        riemannLiouvilleDeriv_riemannLiouvilleIntegral hα0 hα1 hψn_cont.continuousOn ht
      have hrl2 : riemannLiouvilleDeriv α 0 zn t = caputoDeriv α 0 zn t := by
        rw [riemannLiouvilleDeriv_eq_caputoDeriv_add hα1 hzn_cd ht, hzn0, smul_zero, add_zero]
      have hcap_eq : caputoDeriv α 0 wn t = caputoDeriv α 0 zn t := by
        rw [caputoDeriv_def, caputoDeriv_def]
        refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
        have hnhds : wn =ᶠ[𝓝 s] zn := Filter.mem_of_superset
          (Ioo_mem_nhds hs.1 (hs.2.trans ht.2)) fun x hx ↦ (heq (Ioo_subset_Icc_self hx)).symm
        exact hnhds.deriv_eq
      rw [hcap_eq, ← hrl2, hrl1]
    have hwn_cont : Continuous wn := hwn_cd.continuous
    have hf_cd : ContDiff ℝ 1 (fun s ↦ ‖wn s‖ ^ 2 / 2) := by
      have hwn_diff := (contDiff_one_iff_deriv.mp hwn_cd).1
      have hwn'_cont := (contDiff_one_iff_deriv.mp hwn_cd).2
      have hfd : ∀ s, HasDerivAt (fun x ↦ ‖wn x‖ ^ 2 / 2) ⟪deriv wn s, wn s⟫_ℝ s :=
        fun s ↦ hasDerivAt_half_norm_sq (hwn_diff s).hasDerivAt
      rw [contDiff_one_iff_deriv]
      refine ⟨fun s ↦ (hfd s).differentiableAt, ?_⟩
      have hdeq : deriv (fun x ↦ ‖wn x‖ ^ 2 / 2) = fun s ↦ ⟪deriv wn s, wn s⟫_ℝ :=
        funext fun s ↦ (hfd s).deriv
      rw [hdeq]
      exact hwn'_cont.inner hwn_cont
    have hftc : riemannLiouvilleIntegral α 0
        (caputoDeriv α 0 (fun s ↦ ‖wn s‖ ^ 2 / 2)) T = ‖zn T‖ ^ 2 / 2 := by
      rw [riemannLiouvilleIntegral_caputoDeriv hα0 hα1 hf_cd.contDiffOn ⟨hT.le, le_rfl⟩,
        hwn0, norm_zero, zero_pow two_ne_zero, zero_div, sub_zero, heq ⟨hT.le, le_rfl⟩]
    have hint_lhs : RiemannLiouvilleIntegrable α 0
        (caputoDeriv α 0 (fun s ↦ ‖wn s‖ ^ 2 / 2)) T := by
      have hc : ContinuousOn (caputoDeriv α 0 (fun s ↦ ‖wn s‖ ^ 2 / 2)) (Icc 0 T) := by
        have hfc : Continuous (deriv (fun s ↦ ‖wn s‖ ^ 2 / 2)) :=
          (contDiff_one_iff_deriv.mp hf_cd).2
        exact continuousOn_riemannLiouvilleIntegral (by linarith) hT.le hfc.continuousOn
      exact ContinuousOn.riemannLiouvilleIntegrable hα0 hc
    have hint_rhs : RiemannLiouvilleIntegrable α 0 (fun t ↦ ⟪ψn t, zn t⟫_ℝ) T := by
      have hzn_cont : ContinuousOn zn (Icc 0 T) := hzn_cd.continuousOn
      exact ContinuousOn.riemannLiouvilleIntegrable hα0 (hψn_cont.continuousOn.inner hzn_cont)
    have hmono := riemannLiouvilleIntegral_mono_on hα0 hint_lhs hint_rhs fun t ht ↦ by
      have hpt := caputoDeriv_half_norm_sq_le hα0 hα1 ht.1 hwn_cd hwn0
      rw [hcap_wn t ht, ← heq (Ioo_subset_Icc_self ht)] at hpt
      exact hpt
    rw [hftc, riemannLiouvilleIntegral_def] at hmono
    refine hmono.trans_eq ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [smul_eq_mul, div_eq_inv_mul]
    ring
  have hzn_bound : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ‖mollifiedState α T ψ n t‖ ≤ B := by
    intro n t ht
    have hnorm := norm_riemannLiouvilleIntegral_le hα0 ht.1 (f := mollifiedSource T ψ n)
      (fun s _ ↦ mollifiedSource_norm_le hT hψ hM n s)
    rw [sub_zero] at hnorm
    have hrpow : t ^ α ≤ T ^ α := Real.rpow_le_rpow ht.1 ht.2 hα0.le
    refine hnorm.trans ?_
    dsimp only [B]
    gcongr
  have hzn_tendsto : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ mollifiedState α T ψ n t) atTop (𝓝 (z t)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [mollifiedState, z]
    · have hdom : IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * M) (Ioo 0 t) := by
        simpa [smul_eq_mul] using
          ContinuousOn.riemannLiouvilleIntegrable (E := ℝ) hα0 (a := 0) (x := t)
            (f := fun _ ↦ M) continuousOn_const
      dsimp only [mollifiedState, z]
      simp_rw [riemannLiouvilleIntegral_def]
      refine tendsto_integral_of_dominated_convergence
        (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * M) (fun n ↦ ?_) hdom (fun n ↦ ?_) ?_
      · have hψn_cont := (mollifiedSource_contDiff_and_deriv_bound hT hψ hM n).1.continuous
        have hpow0 : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (α - 1)) (Ioo 0 t) :=
          ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun s hs ↦ Or.inl (sub_pos.mpr hs.2).ne'
        have hc : ContinuousOn (fun s ↦
            ((t - s) ^ (α - 1) / Real.Gamma α) • mollifiedSource T ψ n s) (Ioo 0 t) :=
          (hpow0.div_const _).smul hψn_cont.continuousOn
        exact hc.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts : 0 < t - s := sub_pos.mpr hs.2
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hts _),
          abs_of_pos hGα_pos]
        exact mul_le_mul_of_nonneg_left (mollifiedSource_norm_le hT hψ hM n s) (by positivity)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts_mem : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
        exact tendsto_const_nhds.smul (mollifiedSource_tendsto hT hψ hts_mem)
  have hnorm_tendsto : Tendsto (fun n ↦ ‖mollifiedState α T ψ n T‖ ^ 2 / 2) atTop
      (𝓝 (‖z T‖ ^ 2 / 2)) :=
    (((hzn_tendsto T ⟨hT.le, le_rfl⟩).norm).pow 2).div_const 2
  have hint_tendsto : Tendsto (fun n ↦ (Real.Gamma α)⁻¹ * ∫ t in Ioo 0 T,
      (T - t) ^ (α - 1) * ⟪mollifiedSource T ψ n t, mollifiedState α T ψ n t⟫_ℝ) atTop
      (𝓝 ((Real.Gamma α)⁻¹ * ∫ t in Ioo 0 T, (T - t) ^ (α - 1) * ⟪ψ t, z t⟫_ℝ)) := by
    refine tendsto_const_nhds.mul ?_
    have hdom : IntegrableOn (fun t : ℝ ↦ (T - t) ^ (α - 1) * (M * B)) (Ioo 0 T) := by
      have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume 0 T :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have h1 : IntervalIntegrable (fun t : ℝ ↦ (T - t) ^ (α - 1)) volume 0 T := by
        simpa [sub_self] using (h0.comp_sub_left T).symm
      exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp h1).mul_const (M * B)
    refine tendsto_integral_of_dominated_convergence (fun t : ℝ ↦ (T - t) ^ (α - 1) * (M * B))
      (fun n ↦ ?_) hdom (fun n ↦ ?_) ?_
    · have hψn_cont := (mollifiedSource_contDiff_and_deriv_bound hT hψ hM n).1.continuous
      have hzn_cont : ContinuousOn (mollifiedState α T ψ n) (Ioo 0 T) :=
        (continuousOn_riemannLiouvilleIntegral hα0 hT.le hψn_cont.continuousOn).mono
          Ioo_subset_Icc_self
      have hpow : ContinuousOn (fun t : ℝ ↦ (T - t) ^ (α - 1)) (Ioo 0 T) :=
        ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun t ht ↦ Or.inl (sub_pos.mpr ht.2).ne'
      have hc : ContinuousOn (fun t ↦ (T - t) ^ (α - 1) *
          ⟪mollifiedSource T ψ n t, mollifiedState α T ψ n t⟫_ℝ) (Ioo 0 T) :=
        hpow.mul (hψn_cont.continuousOn.inner hzn_cont)
      exact hc.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hTt : 0 < T - t := sub_pos.mpr ht.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hTt _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hTt _).le
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
        (mollifiedSource_norm_le hT hψ hM n t) (hzn_bound n t (Ioo_subset_Icc_self ht))
        (norm_nonneg _) hM_nn)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact tendsto_const_nhds.mul
        ((mollifiedSource_tendsto hT hψ ht).inner (hzn_tendsto t (Ioo_subset_Icc_self ht)))
  have hle_Ioo := le_of_tendsto_of_tendsto' hnorm_tendsto hint_tendsto h_approx_ineq
  refine hle_Ioo.trans_eq ?_
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]

/-- **Hilbert-space Caputo–Volterra quadratic energy inequality**: for $0 < \alpha < 1$, $T \ge 0$,
$y_0 \in H$, and $\psi : \mathbb{R} \to H$ continuous on $[0, T]$, let
$y(t) := y_0 + (I_{0^+}^\alpha \psi)(t)$. Then
$$\frac{1}{2}\big(\|y(T)\|^2 - \|y_0\|^2\big) \le
\frac{1}{\Gamma(\alpha)} \int_0^T (T - t)^{\alpha - 1}
\langle \psi(t), y(t) \rangle\,\mathrm{d}t.$$ -/
theorem caputo_volterra_energy_ineq [CompleteSpace H] {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 ≤ T) (y₀ : H) {ψ : ℝ → H} (hψ : ContinuousOn ψ (Set.Icc 0 T)) :
    let y : ℝ → H := fun t ↦ y₀ + MeasureTheory.riemannLiouvilleIntegral α 0 ψ t
    (‖y T‖ ^ 2 - ‖y₀‖ ^ 2) / 2 ≤
      (Real.Gamma α)⁻¹ * ∫ t in (0 : ℝ)..T, (T - t) ^ (α - 1) * ⟪ψ t, y t⟫_ℝ := by
  intro y
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · simp [y]
  · let z : ℝ → H := fun t ↦ riemannLiouvilleIntegral α 0 ψ t
    have hz_energy := caputo_volterra_energy_ineq_zero hα0 hα1 hT_pos hψ
    have hz_cont : ContinuousOn z (Icc 0 T) :=
      continuousOn_riemannLiouvilleIntegral hα0 hT hψ
    have hint_y₀ : IntervalIntegrable (fun t ↦ (T - t) ^ (α - 1) * ⟪ψ t, y₀⟫_ℝ) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr
        (integrableOn_sub_rpow_mul hα0 (hψ.inner continuousOn_const))
    have hint_z : IntervalIntegrable (fun t ↦ (T - t) ^ (α - 1) * ⟪ψ t, z t⟫_ℝ) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mpr
        (integrableOn_sub_rpow_mul hα0 (hψ.inner hz_cont))
    have hcross : (Real.Gamma α)⁻¹ * ∫ t in (0 : ℝ)..T, (T - t) ^ (α - 1) * ⟪ψ t, y₀⟫_ℝ =
        ⟪y₀, z T⟫_ℝ := by
      have hint_rl : Integrable (fun t ↦ ((T - t) ^ (α - 1) / Real.Gamma α) • ψ t)
          (volume.restrict (Ioo 0 T)) :=
        ContinuousOn.riemannLiouvilleIntegrable hα0 hψ
      have hcomm := (innerSL ℝ y₀).integral_comp_comm hint_rl
      rw [← riemannLiouvilleIntegral_def] at hcomm
      rw [innerSL_apply_apply] at hcomm
      rw [← hcomm, intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [map_smul, innerSL_apply_apply, real_inner_comm (ψ t) y₀, smul_eq_mul, div_eq_inv_mul]
      ring
    have hrhs : (Real.Gamma α)⁻¹ * ∫ t in (0 : ℝ)..T, (T - t) ^ (α - 1) * ⟪ψ t, y t⟫_ℝ =
        ⟪y₀, z T⟫_ℝ +
          (Real.Gamma α)⁻¹ * ∫ t in (0 : ℝ)..T, (T - t) ^ (α - 1) * ⟪ψ t, z t⟫_ℝ := by
      have hsplit : ∫ t in (0 : ℝ)..T, (T - t) ^ (α - 1) * ⟪ψ t, y t⟫_ℝ =
          (∫ t in (0 : ℝ)..T, (T - t) ^ (α - 1) * ⟪ψ t, y₀⟫_ℝ) +
            ∫ t in (0 : ℝ)..T, (T - t) ^ (α - 1) * ⟪ψ t, z t⟫_ℝ := by
        rw [← intervalIntegral.integral_add hint_y₀ hint_z]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [y, z]
        rw [inner_add_right, mul_add]
      rw [hsplit, mul_add, hcross]
    have hlhs : (‖y T‖ ^ 2 - ‖y₀‖ ^ 2) / 2 = ⟪y₀, z T⟫_ℝ + ‖z T‖ ^ 2 / 2 := by
      dsimp only [y, z]
      rw [norm_add_sq_real]
      ring
    rw [hlhs, hrhs]
    linarith

/-- **Non-positive Volterra coercivity**: under the hypotheses of `caputo_volterra_energy_ineq`, if
$\langle \psi(t), y_0 + (I_{0^+}^\alpha \psi)(t) \rangle \le 0$ for all $t \in [0, T]$, then
$\|y_0 + (I_{0^+}^\alpha \psi)(T)\| \le \|y_0\|$. -/
theorem caputo_volterra_energy_nonpos [CompleteSpace H] {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hT : 0 ≤ T) (y₀ : H) {ψ : ℝ → H} (hψ : ContinuousOn ψ (Set.Icc 0 T))
    (hneg : ∀ t ∈ Set.Icc 0 T,
      ⟪ψ t, y₀ + MeasureTheory.riemannLiouvilleIntegral α 0 ψ t⟫_ℝ ≤ 0) :
    ‖y₀ + MeasureTheory.riemannLiouvilleIntegral α 0 ψ T‖ ≤ ‖y₀‖ := by
  have hineq := caputo_volterra_energy_ineq hα0 hα1 hT y₀ hψ
  dsimp only at hineq
  have hint_nonpos : ∫ t in (0 : ℝ)..T, (T - t) ^ (α - 1) *
      ⟪ψ t, y₀ + riemannLiouvilleIntegral α 0 ψ t⟫_ℝ ≤ 0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hT fun t ht ↦ ?_
    have hpow : 0 ≤ (T - t) ^ (α - 1) := Real.rpow_nonneg (sub_nonneg.mpr ht.2) _
    have hle := hneg t ht
    nlinarith
  have hG_nn : 0 ≤ (Real.Gamma α)⁻¹ := inv_nonneg.mpr (Real.Gamma_pos_of_pos hα0).le
  have hrhs_nonpos : (Real.Gamma α)⁻¹ * ∫ t in (0 : ℝ)..T, (T - t) ^ (α - 1) *
      ⟪ψ t, y₀ + riemannLiouvilleIntegral α 0 ψ t⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hG_nn hint_nonpos
  have hsq : ‖y₀ + riemannLiouvilleIntegral α 0 ψ T‖ ^ 2 ≤ ‖y₀‖ ^ 2 := by linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end VolterraEnergy

/-! ### Section 3: Open Unit Ball Domain and Smooth Nonzero `D¹(Ω)` Bump Profile -/

section UnitBallProfile

/-- The open unit ball $\Omega = B(0, 1) \subset \mathbb{R}^d$. -/
def unitBallOpen (d : ℕ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Set coercion of `unitBallOpen`. -/
@[simp]
theorem unitBallOpen_eq (d : ℕ) :
    (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball 0 1 := by
  rfl

/-- The open unit ball `unitBallOpen d` is bounded. -/
theorem isBounded_unitBallOpen (d : ℕ) :
    IsBounded (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))) :=
  Metric.isBounded_ball

/-- The open unit ball `unitBallOpen d` is nonempty (containing $0$). -/
theorem nonempty_unitBallOpen (d : ℕ) :
    (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

/-- Smooth radial bump function on $\mathbb{R}^d$ equal to $1$ on $\overline{B}(0, 1/4)$ and
supported inside $B(0, 1/2) \subset B(0, 1)$. -/
def unitBallBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Inner radius of `unitBallBump d`. -/
@[simp]
theorem unitBallBump_rIn (d : ℕ) : (unitBallBump d).rIn = 1 / 4 := by
  rfl

/-- Outer radius of `unitBallBump d`. -/
@[simp]
theorem unitBallBump_rOut (d : ℕ) : (unitBallBump d).rOut = 1 / 2 := by
  rfl

private def unitBallBumpTest (d : ℕ) : 𝓓(unitBallOpen d, ℝ) where
  toFun := unitBallBump d
  contDiff' := (unitBallBump d).contDiff
  hasCompactSupport' := (unitBallBump d).hasCompactSupport
  tsupport_subset' := by
    rw [(unitBallBump d).tsupport_eq, unitBallOpen_eq, unitBallBump_rOut]
    exact Metric.closedBall_subset_ball (by norm_num)

/-- The smooth bump profile viewed in $W_0^{1,2}(B(0, 1))$. -/
def bumpW1p0 (d : ℕ) : W1p0 volume (unitBallOpen d) 2 :=
  ⟨W1p.ofTestFunctionₗ volume (unitBallOpen d) 2 (unitBallBumpTest d),
    W1p.ofTestFunctionₗ_mem_w1p0Submodule (unitBallBumpTest d)⟩

private lemma value_bumpW1p0_ae (d : ℕ) :
    W1p.value ((bumpW1p0 d : W1p0 volume (unitBallOpen d) 2) :
        W1p volume (unitBallOpen d) 2) =ᵐ[volume.restrict
          (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d)))]
      ⇑(unitBallBump d) :=
  W1p.value_ofTestFunctionₗ_ae (unitBallBumpTest d)

/-- The $L^2(B(0, 1))$ value of `bumpW1p0 d` is nonzero. -/
theorem value_bumpW1p0_ne_zero (d : ℕ) :
    W1p.value ((bumpW1p0 d : W1p0 volume (unitBallOpen d) 2) :
      W1p volume (unitBallOpen d) 2) ≠ 0 := by
  intro hzero
  have hae0 : W1p.value ((bumpW1p0 d : W1p0 volume (unitBallOpen d) 2) :
      W1p volume (unitBallOpen d) 2) =ᵐ[volume.restrict
        (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    rw [hzero]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))))
  have hbump_ae : ∀ᵐ x ∂volume.restrict (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))),
      unitBallBump d x = 0 :=
    (value_bumpW1p0_ae d).symm.trans hae0
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4) ⊆
      (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [unitBallOpen_eq]
    exact Metric.ball_subset_ball (by norm_num)
  have hmeas_pos : 0 < (volume.restrict (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) := by
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hsub]
    exact Metric.measure_ball_pos volume 0 (by norm_num)
  have hnull : (volume.restrict (unitBallOpen d : Set (EuclideanSpace ℝ (Fin d))))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hbump_ae)
    have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (unitBallBump d).rIn := by
      rw [unitBallBump_rIn]
      exact Metric.ball_subset_closedBall hx
    simp [(unitBallBump d).one_of_mem_closedBall hmem]
  exact hmeas_pos.ne' hnull

/-- Smooth nonzero element of $D^1(B(0, 1))$ obtained from `bumpW1p0 d` via
`dOneEquivW1p0`. -/
def bumpDScaleOne {d : ℕ} (S : DirichletSpectrum (unitBallOpen d)) : DScale S 1 :=
  (dOneEquivW1p0 S).symm (bumpW1p0 d)

/-- Definitional equation for `bumpDScaleOne`. -/
theorem bumpDScaleOne_def {d : ℕ} (S : DirichletSpectrum (unitBallOpen d)) :
    bumpDScaleOne S = (dOneEquivW1p0 S).symm (bumpW1p0 d) := by
  rfl

/-- The smooth bump profile `bumpDScaleOne S` is nonzero in $D^1(B(0, 1))$. -/
theorem bumpDScaleOne_ne_zero {d : ℕ} (S : DirichletSpectrum (unitBallOpen d)) :
    bumpDScaleOne S ≠ 0 := by
  intro hzero
  have hval := congrArg HilbertBasis.HilbertScale.val hzero
  rw [bumpDScaleOne_def, value_dOneEquivW1p0_symm, HilbertBasis.HilbertScale.val_zero] at hval
  exact value_bumpW1p0_ne_zero d hval

/-- Strictly positive $D^1(B(0, 1))$ norm of `bumpDScaleOne S`. -/
theorem norm_bumpDScaleOne_pos {d : ℕ} (S : DirichletSpectrum (unitBallOpen d)) :
    0 < ‖bumpDScaleOne S‖ :=
  norm_pos_iff.mpr (bumpDScaleOne_ne_zero S)

end UnitBallProfile

end Papers.arxiv_2108_07681

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Hang Xiao, "Generalized
   Continuation Newton Methods and the Trust-Region Updating Strategy for the Underdetermined
   System", arXiv:2103.05829, https://arxiv.org/abs/2103.05829, DOI:
   https://doi.org/10.1007/s10915-021-01566-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2103_05829.Algorithm

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Local Iterate Convergence and Unbounded Time-Step Growth

Local Lipschitz majorants, square-system zero uniqueness, ball trapping, local iterate convergence
to `xHat ∈ B_δ(xStar)` (`m ≤ n`) and `xStar` (`m = n`), trajectory refresh-cycle growth `Δt_k → ∞`,
and combined convergence + `Δt_k → ∞` for `exactJacIter`, `updjk1Iter`, and `alg1LiteralIter` from
Section 3 of Xin-long Luo and Hang Xiao, *Generalized Continuation Newton Methods and the
Trust-Region Updating Strategy for the Underdetermined System* (`arXiv:2103.05829`), under standard
Lean axioms.

## Main declarations

* Majorant & uniqueness: `norm_F_sub_le_of_lipschitzOn_closedBall`, `eq_xStar_of_zero_square`.
* Trapping: `exactJacIter_local_trapping`, `updjk1Iter_local_trapping`.
* General (`m ≤ n`) & square (`m = n`) local convergence and `Δt_k → ∞` (with `ContDiff ℝ 1`):
  `exactJacIter_local_convergence{,_square,_and_dt_atTop,_and_dt_atTop_square}`,
  `updjk1Iter_local_convergence{,_square,_and_dt_atTop,_and_dt_atTop_square}`,
  `alg1LiteralIter_local_convergence{,_square,_and_dt_atTop,_and_dt_atTop_square}`,
  `*_of_contDiff` (all in `Papers.«arxiv-2103.05829»`).
* Cycle unboundedness: `exactJacIter_tendsto_dt_atTop_of_tendsto_zero`,
  `updjk1Iter_tendsto_dt_atTop_of_tendsto_zero`.

## Source correspondence

`ptctrunle_R1.tex` (Section 3, lines 943--1171): `\label{NBXAST}`,
`\label{INJACUPB}`, `\label{EKSK}`, `\label{EK1EKNS}`, `\label{LEMCONL}`, `\label{LEMTSTI}`,
`\label{SKUPB}`, `\label{ESTRHOEN}`, `\label{UNESTRHOEN}`, `\label{ROHKNAP}`.

## Formalization notes

When `m < n`, trajectories from `x0 ∈ B_r(xStar)` converge to `xHat ∈ B_δ(xStar)` on the zero
manifold rather than `xStar`; for `m = n` they converge to `xStar`. Cycle growth uses
`TrustRegionThresholds.Balanced` (`1 ≤ γ_1 * γ_2`), whereas in `B_r(xStar)` immediate
enlargement holds for all `TrustRegionThresholds.Admissible`; for `alg1LiteralIter`, hitting
`F(x_k) = 0` halts the loop. See `Counterexamples.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_05829

open Filter
open scoped Topology

section LocalLipschitzAndUniqueness

/-- On `closedBall xStar δ`, `L`-Lipschitz `fderiv ℝ F` gives `(‖fderiv ℝ F xStar‖+2*L*δ+1)`-
Lipschitz `F`. -/
theorem norm_F_sub_le_of_lipschitzOn_closedBall {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} {δ L : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
    (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.closedBall xStar δ) (hy : y ∈ Metric.closedBall xStar δ) :
    ‖F x - F y‖ ≤ (‖fderiv ℝ F xStar‖ + 2 * L * δ + 1) * ‖x - y‖ := by
  have htay := norm_F_sub_F_sub_fderiv_le_of_lipschitzOn (convex_closedBall xStar δ)
    hF_diff hL hLip hy hx (Metric.mem_closedBall_self hδ)
  have hy_rad : ‖y - xStar‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy
  have hx_rad : ‖x - xStar‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
  have hxy : ‖x - y‖ ≤ 2 * δ := by
    rw [show x - y = (x - xStar) - (y - xStar) by abel]; exact (norm_sub_le _ _).trans (by linarith)
  have htri : ‖F x - F y‖ ≤
      ‖fderiv ℝ F xStar (x - y)‖ + ‖F x - F y - fderiv ℝ F xStar (x - y)‖ := by
    simpa [sub_add_cancel] using
      norm_add_le (fderiv ℝ F xStar (x - y)) (F x - F y - fderiv ℝ F xStar (x - y))
  have h2 := mul_le_mul_of_nonneg_left (by linarith : ‖y - xStar‖ + (1 / 2) * ‖x - y‖ ≤ 2 * δ) hL
  have hquad : L * (‖y - xStar‖ * ‖x - y‖ + (1 / 2) * ‖x - y‖ ^ 2) ≤
      (2 * L * δ + 1) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
  exact (htri.trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
    (htay.trans hquad))).trans_eq (by ring)

/-- Local zero uniqueness for `m = n`: any zero `xHat ∈ closedBall xStar δ` with
`L * ‖xHat - xStar‖ < 2 * cσ` equals `xStar`. -/
theorem eq_xStar_of_zero_square {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ}
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hc : 0 < cσ) (hF_zero : F xStar = 0)
    (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
    (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    (hσStar : cσ ≤ rowMinSingularValue (fderiv ℝ F xStar))
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat : xHat ∈ Metric.closedBall xStar δ)
    (hclose : L * ‖xHat - xStar‖ < 2 * cσ) (hF_hat : F xHat = 0) : xHat = xStar := by
  let JStar := fderiv ℝ F xStar; let e := xHat - xStar
  have hcoerc : cσ * ‖e‖ ≤ ‖JStar e‖ := by
    have hmp := norm_clmMoorePenrose_apply_le hc hσStar (JStar e)
    rw [clmMoorePenrose_apply_self_of_bijective
      (bijective_of_rowMinSingularValue_ge_square hc hσStar) e] at hmp
    exact (le_inv_mul_iff₀ hc).mp hmp
  have hxStar_add : xStar + e ∈ Metric.closedBall xStar δ := by
    simpa [e, add_sub_cancel] using hxHat
  have htay := norm_sub_fderiv_self_le_of_lipschitzOn (convex_closedBall xStar δ) hF_diff hL hLip
    (Metric.mem_closedBall_self hδ) hxStar_add
  have hrew : F (xStar + e) - F xStar - fderiv ℝ F xStar e = -(JStar e) := by
    rw [add_sub_cancel xStar xHat, hF_hat, hF_zero, sub_zero, zero_sub]
  rw [hrew, norm_neg] at htay; by_contra hne
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hcomb : cσ * ‖e‖ ≤ ((1 / 2) * (L * ‖e‖)) * ‖e‖ := hcoerc.trans (htay.trans_eq (by ring))
  linarith [le_of_mul_le_mul_right hcomb he_pos]

private lemma eq_xStar_of_mem_min_closedBall {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} (hδ : 0 < δ) (hL : 0 < L) (hc : 0 < cσ)
    (hF_zero : F xStar = 0) (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
    (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    (hσ : ∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x))
    {xHat : EuclideanSpace ℝ (Fin n)}
    (hxHat : xHat ∈ Metric.closedBall xStar (min δ (cσ / L))) (hF_hat : F xHat = 0) :
    xHat = xStar := by
  have hrad : ‖xHat - xStar‖ ≤ min δ (cσ / L) := by
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hxHat
  have hle : L * ‖xHat - xStar‖ ≤ cσ := (mul_le_mul_of_nonneg_left
    (hrad.trans (min_le_right _ _)) hL.le).trans_eq (mul_div_cancel₀ cσ hL.ne')
  exact eq_xStar_of_zero_square hδ.le hL.le hc hF_zero hF_diff hLip
    (hσ xStar (Metric.mem_closedBall_self hδ.le))
    (Metric.closedBall_subset_closedBall (min_le_left _ _) hxHat) (by linarith) hF_hat

end LocalLipschitzAndUniqueness

section LocalTrapping

private lemma dt_div_one_add_le_one {dt : ℝ} (hdt : 0 ≤ dt) : dt / (1 + dt) ≤ 1 := by
  rw [div_le_one (by linarith)]; linarith

private lemma etaA_le_of_abs_one_sub_le {th : TrustRegionThresholds} (hth : th.Admissible)
    {ρ : ℝ} (h : |1 - ρ| ≤ th.eta1) : th.etaA ≤ ρ := by
  linarith [le_abs_self (1 - ρ), hth.etaA_add_eta1_lt_one]

private lemma norm_gcnmStep_le_inv_mul_norm {m n : ℕ} {dt cσ : ℝ} (hdt : 0 ≤ dt) (hc : 0 < cσ)
    {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hσ : cσ ≤ rowMinSingularValue J) (Fx : EuclideanSpace ℝ (Fin m)) :
    ‖gcnmStep dt J Fx‖ ≤ cσ⁻¹ * ‖Fx‖ := by
  have h1dt : 0 < 1 + dt := by linarith
  have hrew : (dt / (cσ * (1 + dt))) * ‖Fx‖ = (dt / (1 + dt)) * (cσ⁻¹ * ‖Fx‖) := by
    field_simp [hc.ne', h1dt.ne']
  exact (norm_gcnmStep_le hdt hc hσ Fx).trans (hrew.trans_le
    ((mul_le_mul_of_nonneg_right (dt_div_one_add_le_one hdt) (by positivity)).trans_eq (one_mul _)))

private lemma tendsto_geom_mul_atTop {γ dt0 : ℝ} (hγ : 1 < γ) (hdt0 : 0 < dt0) :
    Tendsto (fun k : ℕ ↦ γ ^ k * dt0) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hγ).atTop_mul_const hdt0

private lemma exists_zero_limit_of_trapped {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} {δ L δ₁ C α : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hδ₁_le : δ₁ ≤ δ) (hC : 0 ≤ C) (hα : 0 < α)
    (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
    (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx_δ₁ : ∀ k, x k ∈ Metric.closedBall xStar δ₁)
    (hstep : ∀ k, ‖x (k + 1) - x k‖ ≤ C * (‖F (x k)‖ - ‖F (x (k + 1))‖))
    (hdec : ∀ k, α * ‖F (x k)‖ ≤ ‖F (x k)‖ - ‖F (x (k + 1))‖) :
    (∀ k, ‖x k - x 0‖ ≤ C * ‖F (x 0)‖) ∧ Tendsto (fun k ↦ ‖F (x k)‖) atTop (𝓝 0) ∧
    ∃ xHat ∈ Metric.closedBall xStar δ₁, F xHat = 0 ∧
      ‖xHat - x 0‖ ≤ C * ‖F (x 0)‖ ∧ Tendsto x atTop (𝓝 xHat) := by
  have htele : ∀ N, ∑ k ∈ Finset.range N, (‖F (x k)‖ - ‖F (x (k + 1))‖) =
      ‖F (x 0)‖ - ‖F (x N)‖ := fun N ↦ by
    induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_step : ∀ N, ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ≤ C * ‖F (x 0)‖ := fun N ↦
    (Finset.sum_le_sum fun k _ ↦ hstep k).trans ((Finset.mul_sum _ _ _).symm.trans_le (by
      rw [htele N]; exact mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) hC))
  have hinit_le : ∀ k, ‖x k - x 0‖ ≤ C * ‖F (x 0)‖ := fun N ↦ (by
    induction N with | zero => simp | succ N ih =>
      rw [Finset.sum_range_succ, show x (N + 1) - x 0 = (x (N + 1) - x N) + (x N - x 0) by abel]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ih |>.trans_eq (add_comm _ _)) :
    ‖x N - x 0‖ ≤ ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖).trans (hsum_step N)
  have hsum_dist : Summable (fun k ↦ dist (x k) (x (k + 1))) :=
    (summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hsum_step).congr fun k ↦ by
      rw [dist_comm, dist_eq_norm]
  obtain ⟨xHat, hxHat_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dist)
  have hres_zero : Tendsto (fun k ↦ ‖F (x k)‖) atTop (𝓝 0) := by
    have hs : Summable (fun k ↦ α * ‖F (x k)‖) := summable_of_sum_range_le (c := ‖F (x 0)‖)
      (fun _ ↦ mul_nonneg hα.le (norm_nonneg _)) fun N ↦ (Finset.sum_le_sum fun k _ ↦ hdec k).trans
        ((htele N).trans_le (sub_le_self _ (norm_nonneg _)))
    simpa [inv_mul_cancel_left₀ hα.ne'] using hs.tendsto_atTop_zero.const_mul α⁻¹
  have hxHat_δ₁ : xHat ∈ Metric.closedBall xStar δ₁ :=
    Metric.isClosed_closedBall.mem_of_tendsto hxHat_lim (Eventually.of_forall hx_δ₁)
  have hsub_δ := Metric.closedBall_subset_closedBall (x := xStar) hδ₁_le
  have hF_hat : F xHat = 0 := by
    have hsub : Tendsto (fun k ↦ ‖F (x k) - F xHat‖) atTop (𝓝 0) := squeeze_zero
      (fun _ ↦ norm_nonneg _) (fun k ↦ norm_F_sub_le_of_lipschitzOn_closedBall hδ.le hL hF_diff
        hLip (hsub_δ (hx_δ₁ k)) (hsub_δ hxHat_δ₁))
      (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hxHat_lim).const_mul _))
    exact norm_eq_zero.mp <| tendsto_nhds_unique (tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ by rw [Real.norm_eq_abs]; exact abs_norm_sub_norm_le _ _) hsub) hres_zero
  exact ⟨hinit_le, hres_zero, xHat, hxHat_δ₁, hF_hat,
    le_of_tendsto' ((hxHat_lim.sub_const (x 0)).norm) hinit_le, hxHat_lim⟩

private lemma local_trapping_core {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} {th : TrustRegionThresholds}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hc : 0 < cσ) (hth : th.Admissible) (hF_zero : F xStar = 0)
    (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
    (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    (hσ : ∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x))
    {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ δ) :
    ∃ r > 0, r ≤ δ₁ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (dt : ℕ → ℝ)
        (jac : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (acc : ℕ → Bool),
        x 0 = x0 → dt 0 = th.dt0 → acc 0 = true → (∀ k, 0 < dt k) →
        (∀ k, ∃ l ≤ k, jac k = fderiv ℝ F (x l)) →
        (∀ k, cσ ≤ rowMinSingularValue (jac k) →
          ‖x (k + 1) - x k‖ ≤ (th.etaA * cσ)⁻¹ * (‖F (x k)‖ - ‖F (x (k + 1))‖)) →
        (∀ k, ‖F (x k)‖ ≤ ‖F x0‖) →
        (∀ k, (F (x k) = 0 → x (k + 1) = x k ∧ dt (k + 1) = th.gamma1 * dt k ∧
            acc (k + 1) = true) ∧
          (F (x k) ≠ 0 → |1 - effectiveTrustRatio F (x k) (dt k) (jac k)| ≤ th.eta1 →
            x (k + 1) = x k + gcnmStep (dt k) (jac k) (F (x k)) ∧
            dt (k + 1) = th.gamma1 * dt k ∧ acc (k + 1) = true)) →
        (∀ k, x k ∈ Metric.closedBall xStar δ₁) ∧
        (∀ k, ‖x k - x0‖ ≤ (th.etaA * cσ)⁻¹ * ‖F x0‖) ∧
        (∀ k, acc k = true) ∧ (∀ k, dt k = th.gamma1 ^ k * th.dt0) ∧
        Tendsto dt atTop atTop ∧ Tendsto (fun k ↦ ‖F (x k)‖) atTop (𝓝 0) ∧
        ∃ xHat ∈ Metric.closedBall xStar δ₁, F xHat = 0 ∧
          ‖xHat - x0‖ ≤ (th.etaA * cσ)⁻¹ * ‖F x0‖ ∧ Tendsto x atTop (𝓝 xHat) := by
  have hetaA := hth.etaA_pos; have heta1 := hth.eta1_pos
  let M := ‖fderiv ℝ F xStar‖ + 2 * L * δ + 1; let Cs := (th.etaA * cσ)⁻¹ * M
  let Ct := cσ⁻¹ * M; let Cr := ((L + 1) / cσ) * (2 * (th.etaA * cσ)⁻¹ + 1 / (2 * cσ)) * M
  have hM : 0 < M := by positivity
  have hCs : 0 < Cs := by positivity
  have hCt : 0 < Ct := by positivity
  have hCr : 0 < Cr := by positivity
  let r := min (min (δ₁ / 4) ((δ₁ / 4) / Cs)) (min ((δ₁ / 2) / Ct) (th.eta1 / Cr))
  have hr_pos : 0 < r := by positivity
  have hr_q : r ≤ δ₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hr_s : Cs * r ≤ δ₁ / 4 := (mul_le_mul_of_nonneg_left
    ((min_le_left _ _).trans (min_le_right _ _)) hCs.le).trans_eq (mul_div_cancel₀ _ hCs.ne')
  have hr_t : Ct * r ≤ δ₁ / 2 := (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_left _ _)) hCt.le).trans_eq (mul_div_cancel₀ _ hCt.ne')
  have hr_r : Cr * r ≤ th.eta1 := (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_right _ _)) hCr.le).trans_eq (mul_div_cancel₀ _ hCr.ne')
  refine ⟨r, hr_pos, by linarith,
    fun x0 hx0 x dt jac acc hx0_eq hdt0_eq hacc0_eq hdt_pos hjac hstep hF_init hgood ↦ ?_⟩
  have hx0_rad : ‖x0 - xStar‖ ≤ r := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx0
  have hFx0_le : ‖F x0‖ ≤ M * r := by
    have h0 := norm_F_sub_le_of_lipschitzOn_closedBall hδ.le hL hF_diff hLip
      (Metric.closedBall_subset_closedBall (by linarith) hx0) (Metric.mem_closedBall_self hδ.le)
    rw [hF_zero, sub_zero] at h0; exact h0.trans (mul_le_mul_of_nonneg_left hx0_rad hM.le)
  have htrap_p : ∀ k, ∀ j ≤ k, ‖x j - x0‖ ≤ (th.etaA * cσ)⁻¹ * (‖F x0‖ - ‖F (x j)‖) ∧
      x j ∈ Metric.closedBall xStar (δ₁ / 2) := fun k ↦ by
    induction k with
    | zero => intro j hj; obtain rfl := Nat.le_zero.mp hj; refine ⟨by simp [hx0_eq],
        Metric.mem_closedBall.mpr (by rw [hx0_eq, dist_eq_norm]; linarith)⟩
    | succ k ih =>
      intro j hj; rcases Nat.of_le_succ hj with hjk | rfl
      · exact ih j hjk
      · obtain ⟨l, hlk, hjl⟩ := hjac k
        have hxl_U : x l ∈ Metric.closedBall xStar δ :=
          Metric.mem_closedBall.mpr (by linarith [Metric.mem_closedBall.mp (ih l hlk).2])
        have htele : ‖x (k + 1) - x0‖ ≤ (th.etaA * cσ)⁻¹ * (‖F x0‖ - ‖F (x (k + 1))‖) := by
          rw [show x (k + 1) - x0 = (x (k + 1) - x k) + (x k - x0) by abel]
          exact ((norm_add_le _ _).trans
            (add_le_add (hstep k (hjl ▸ hσ _ hxl_U)) (ih k le_rfl).1)).trans_eq (by ring)
        have hd0 : ‖x (k + 1) - x0‖ ≤ δ₁ / 4 := (htele.trans (mul_le_mul_of_nonneg_left
          (sub_le_self _ (norm_nonneg _)) (by positivity))).trans ((mul_le_mul_of_nonneg_left
          hFx0_le (by positivity)).trans (by simpa [Cs, mul_assoc] using hr_s))
        refine ⟨htele, Metric.mem_closedBall.mpr ?_⟩
        rw [dist_eq_norm, show x (k + 1) - xStar = (x (k + 1) - x0) + (x0 - xStar) by abel]
        exact (norm_add_le _ _).trans (by linarith)
  have htrap := fun k ↦ htrap_p k k le_rfl
  have hx_δ₁ : ∀ k, x k ∈ Metric.closedBall xStar δ₁ :=
    fun k ↦ Metric.closedBall_subset_closedBall (by linarith) (htrap k).2
  have hx_U : ∀ k, x k ∈ Metric.closedBall xStar δ :=
    fun k ↦ Metric.closedBall_subset_closedBall hδ₁_le (hx_δ₁ k)
  have hσ_j : ∀ k, cσ ≤ rowMinSingularValue (jac k) := fun k ↦ by
    obtain ⟨l, _, hjl⟩ := hjac k; exact hjl ▸ hσ _ (hx_U l)
  have hdist0 : ∀ k, ‖x k - x0‖ ≤ (th.etaA * cσ)⁻¹ * (M * r) := fun k ↦
    ((htrap k).1.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _))
      (by positivity))).trans (mul_le_mul_of_nonneg_left hFx0_le (by positivity))
  have hrho : ∀ k, F (x k) ≠ 0 → |1 - effectiveTrustRatio F (x k) (dt k) (jac k)| ≤ th.eta1 := by
    intro k hFk; obtain ⟨l, _, hjl⟩ := hjac k
    have hFk_le : ‖F (x k)‖ ≤ M * r := (hF_init k).trans hFx0_le
    have hs_le : ‖gcnmStep (dt k) (jac k) (F (x k))‖ ≤ δ₁ / 2 :=
      (norm_gcnmStep_le_inv_mul_norm (hdt_pos k).le hc (hσ_j k) _).trans
        ((mul_le_mul_of_nonneg_left hFk_le (by positivity)).trans
          (by simpa [Ct, mul_assoc] using hr_t))
    have htrial_U : x k + gcnmStep (dt k) (jac k) (F (x k)) ∈ Metric.closedBall xStar δ := by
      have hxh : ‖x k - xStar‖ ≤ δ₁ / 2 := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp (htrap k).2
      rw [Metric.mem_closedBall, dist_eq_norm, show x k + gcnmStep (dt k) (jac k) (F (x k)) -
          xStar = (x k - xStar) + gcnmStep (dt k) (jac k) (F (x k)) by abel]
      exact (norm_add_le _ _).trans (by linarith)
    have hkl : ‖x k - x l‖ ≤ 2 * (th.etaA * cσ)⁻¹ * (M * r) := by
      rw [show x k - x l = (x k - x0) - (x l - x0) by abel]
      exact ((norm_sub_le _ _).trans (add_le_add (hdist0 k) (hdist0 l))).trans_eq (by ring)
    have habs := abs_one_sub_effectiveTrustRatio_le (convex_closedBall xStar δ) hF_diff hL hLip hc
      (hσ_j k) (hdt_pos k) hFk (hx_U k) htrial_U (hx_U l) hjl
    have hfr := dt_div_one_add_le_one (hdt_pos k).le; have hLl : L ≤ L + 1 := by linarith
    have hnn : 0 ≤ ‖x k - x l‖ + (1 / (2 * cσ)) * (dt k / (1 + dt k)) * ‖F (x k)‖ :=
      add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity)
        (div_nonneg (hdt_pos k).le (by linarith [hdt_pos k]))) (norm_nonneg _))
    calc |1 - effectiveTrustRatio F (x k) (dt k) (jac k)|
        ≤ (L / cσ) * (‖x k - x l‖ + (1 / (2 * cσ)) * (dt k / (1 + dt k)) * ‖F (x k)‖) := habs
      _ ≤ ((L + 1) / cσ) * (2 * (th.etaA * cσ)⁻¹ * (M * r) + (1 / (2 * cσ)) * 1 * (M * r)) := by
          gcongr
      _ = Cr * r := by dsimp only [Cr]; ring
      _ ≤ th.eta1 := hr_r
  have hsp : ∀ k, acc k = true ∧ dt (k + 1) = th.gamma1 * dt k := fun k ↦
    ⟨by cases k with | zero => exact hacc0_eq | succ j =>
      by_cases h0 : F (x j) = 0
      · exact ((hgood j).1 h0).2.2
      · exact ((hgood j).2 h0 (hrho j h0)).2.2,
     by by_cases h0 : F (x k) = 0
        · exact ((hgood k).1 h0).2.1
        · exact ((hgood k).2 h0 (hrho k h0)).2.1⟩
  have hdt_eq : ∀ k, dt k = th.gamma1 ^ k * th.dt0 := fun k ↦ by
    induction k with
    | zero => simpa using hdt0_eq
    | succ k ih => rw [(hsp k).2, ih, pow_succ', mul_assoc]
  have hdec : ∀ k, (th.etaA * (th.dt0 / (1 + th.dt0))) * ‖F (x k)‖ ≤
      ‖F (x k)‖ - ‖F (x (k + 1))‖ := fun k ↦ by
    by_cases h0 : F (x k) = 0
    · rw [((hgood k).1 h0).1]; simp [h0]
    · rw [((hgood k).2 h0 (hrho k h0)).1]
      have hge := etaA_le_of_abs_one_sub_le hth (hrho k h0)
      have hdtk : th.dt0 ≤ dt k :=
        hdt_eq k ▸ le_mul_of_one_le_left hth.dt0_pos.le (one_le_pow₀ hth.gamma1_gt_one.le)
      rw [effectiveTrustRatio_eq_trustRatio F (x k) (hdt_pos k).le hc (hσ_j k),
        trustRatio_def] at hge
      have hdp : 0 < (dt k / (1 + dt k)) * ‖F (x k)‖ :=
        mul_pos (div_pos (hdt_pos k) (by linarith [hdt_pos k])) (norm_pos_iff.mpr h0)
      have hmon : th.dt0 / (1 + th.dt0) ≤ dt k / (1 + dt k) := by
        rw [div_le_div_iff₀ (by linarith [hth.dt0_pos]) (by linarith [hdt_pos k])]; linarith
      exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmon (norm_nonneg (F (x k))))
        hetaA.le).trans ((le_div_iff₀ hdp).mp hge)).trans_eq' (by ring)
  obtain ⟨hx_in, hres, xHat, hxH, hFh, hxHi, hxHl⟩ := exists_zero_limit_of_trapped hδ hL hδ₁_le
    (C := (th.etaA * cσ)⁻¹) (α := th.etaA * (th.dt0 / (1 + th.dt0))) (by positivity)
    (mul_pos hetaA (div_pos hth.dt0_pos (by linarith [hth.dt0_pos])))
    hF_diff hLip hx_δ₁ (fun k ↦ hstep k (hσ_j k)) hdec
  rw [hx0_eq] at hx_in hxHi
  exact ⟨hx_δ₁, hx_in, fun k ↦ (hsp k).1, hdt_eq,
    by simpa only [← hdt_eq] using tendsto_geom_mul_atTop hth.gamma1_gt_one hth.dt0_pos,
    hres, xHat, hxH, hFh, hxHi, hxHl⟩

/-- Packaged local neighborhood theorem for `exactJacIter`. -/
theorem exactJacIter_local_trapping {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} {th : TrustRegionThresholds}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hc : 0 < cσ) (hth : th.Admissible) (hF_zero : F xStar = 0)
    (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
    (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    (hσ : ∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x))
    {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ δ) :
    ∃ r > 0, r ≤ δ₁ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      (∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ₁) ∧
      (∀ k, ‖(exactJacIter F (fderiv ℝ F) th x0 k).x - x0‖ ≤ (th.etaA * cσ)⁻¹ * ‖F x0‖) ∧
      (∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).accepted = true) ∧
      (∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).dt = th.gamma1 ^ k * th.dt0) ∧
      Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).dt) atTop atTop ∧
      Tendsto (fun k ↦ ‖F (exactJacIter F (fderiv ℝ F) th x0 k).x‖) atTop (𝓝 0) ∧
      ∃ xHat ∈ Metric.closedBall xStar δ₁, F xHat = 0 ∧
        ‖xHat - x0‖ ≤ (th.etaA * cσ)⁻¹ * ‖F x0‖ ∧
        Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat) := by
  obtain ⟨r, hr, hle, hc0⟩ :=
    local_trapping_core hδ hL hc hth hF_zero hF_diff hLip hσ hδ₁_pos hδ₁_le
  refine ⟨r, hr, hle, fun x0 hx0 ↦ hc0 x0 hx0 _ _ _ _ (by simp) (by simp) (by simp)
    (exactJacIter_dt_pos F (fderiv ℝ F) hth x0) (fun k ↦ ⟨k, le_rfl, rfl⟩)
    (fun k hσk ↦ by
      rw [exactJacIter_succ]
      exact norm_exactJacStep_sub_le _ _ hth (exactJacIter_dt_pos _ _ hth x0 k) hc hσk)
    (norm_exactJacIter_x_le_init F (fderiv ℝ F) hth x0) fun k ↦ ?_⟩
  rw [exactJacIter_succ, exactJacStep_def]
  refine ⟨fun h0 ↦ by rw [ite_eq_left h0]; exact
      ⟨rfl, updateDt_of_le th _ 1 (by simp [hth.eta1_pos.le]), rfl⟩, fun h0 hle ↦ ?_⟩
  rw [ite_eq_right h0]; dsimp only; rw [ite_eq_left (etaA_le_of_abs_one_sub_le hth hle)]
  exact ⟨rfl, updateDt_of_le th _ _ hle, rfl⟩

/-- Packaged local neighborhood theorem for `updjk1Iter`. -/
theorem updjk1Iter_local_trapping {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} {th : TrustRegionThresholds}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hc : 0 < cσ) (hth : th.Admissible) (hF_zero : F xStar = 0)
    (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
    (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    (hσ : ∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x))
    {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le : δ₁ ≤ δ) :
    ∃ r > 0, r ≤ δ₁ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      (∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ₁) ∧
      (∀ k, ‖(updjk1Iter F (fderiv ℝ F) th x0 k).x - x0‖ ≤ (th.etaA * cσ)⁻¹ * ‖F x0‖) ∧
      (∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).accepted = true) ∧
      (∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).dt = th.gamma1 ^ k * th.dt0) ∧
      Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).dt) atTop atTop ∧
      Tendsto (fun k ↦ ‖F (updjk1Iter F (fderiv ℝ F) th x0 k).x‖) atTop (𝓝 0) ∧
      ∃ xHat ∈ Metric.closedBall xStar δ₁, F xHat = 0 ∧
        ‖xHat - x0‖ ≤ (th.etaA * cσ)⁻¹ * ‖F x0‖ ∧
        Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat) := by
  obtain ⟨r, hr, hle, hc0⟩ :=
    local_trapping_core hδ hL hc hth hF_zero hF_diff hLip hσ hδ₁_pos hδ₁_le
  refine ⟨r, hr, hle, fun x0 hx0 ↦ hc0 x0 hx0 _ _ _ _ (by simp) (by simp) (by simp)
    (updjk1Iter_dt_pos F (fderiv ℝ F) hth x0) (updjk1Iter_exists_jac_eq F (fderiv ℝ F) th x0)
    (fun k hσk ↦ by
      rw [updjk1Iter_succ]
      exact norm_updjk1Step_sub_le _ _ hth (updjk1Iter_dt_pos _ _ hth x0 k) hc hσk)
    (norm_updjk1Iter_x_le_init F (fderiv ℝ F) hth x0) fun k ↦ ?_⟩
  rw [updjk1Iter_succ, updjk1Step_def]
  refine ⟨fun h0 ↦ by rw [ite_eq_left h0]; exact
      ⟨rfl, updateDt_of_le th _ 1 (by simp [hth.eta1_pos.le]), rfl⟩, fun h0 hle ↦ ?_⟩
  rw [ite_eq_right h0]; dsimp only; rw [ite_eq_left (etaA_le_of_abs_one_sub_le hth hle)]
  exact ⟨rfl, updateDt_of_le th _ _ hle, rfl⟩

end LocalTrapping

private lemma alg1Literal_from_updjk1 {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {th : TrustRegionThresholds} (hth : th.Admissible) {x0 : EuclideanSpace ℝ (Fin n)}
    (hacc : ∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).accepted = true)
    (hdt : Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).dt) atTop atTop) :
    (∀ k, (alg1LiteralIter F (fderiv ℝ F) th x0 k).x = (updjk1Iter F (fderiv ℝ F) th x0 k).x) ∧
    ((∀ k, F (alg1LiteralIter F (fderiv ℝ F) th x0 k).x ≠ 0) →
      Tendsto (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) th x0 k).dt) atTop atTop) := by
  have heq := alg1LiteralIter_x_eq_updjk1Iter_x_of_forall_accepted F (fderiv ℝ F) hth x0
    fun j _ ↦ hacc (j + 1)
  refine ⟨heq, fun hne ↦ ?_⟩
  have hdt_eq : ∀ k, (alg1LiteralIter F (fderiv ℝ F) th x0 k).dt =
      (updjk1Iter F (fderiv ℝ F) th x0 k).dt := fun k ↦
    (alg1LiteralIter_eq_updjk1Iter_of_accepted_before F (fderiv ℝ F) hth x0 k
      (fun j _ ↦ heq j ▸ hne j) (fun j _ ↦ hacc (j + 1))).2.1
  simpa only [hdt_eq] using hdt

section GeneralConvergence
variable {m n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {xStar : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} {th : TrustRegionThresholds}
  (hδ : 0 < δ) (hL : 0 < L) (hc : 0 < cσ) (hth : th.Admissible) (hF_zero : F xStar = 0)
  (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
  (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
    ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
  (hσ : ∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x))
include hδ hL hc hth hF_zero hLip hσ
section WithDiff
include hF_diff
/-- Local iterate convergence for `exactJacIter` in the general underdetermined case `m ≤ n`. -/
theorem exactJacIter_local_convergence : ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
    ∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
      (∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ) ∧
      Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat) :=
  let ⟨r, hr, hle, h⟩ :=
    exactJacIter_local_trapping hδ hL.le hc hth hF_zero hF_diff hLip hσ hδ le_rfl
  ⟨r, hr, hle, fun x0 hx0 ↦
    let ⟨hx, _, _, _, _, _, xHat, hxH, hF, _, hl⟩ := h x0 hx0; ⟨xHat, hxH, hF, hx, hl⟩⟩
/-- Local iterate convergence for `updjk1Iter` in the general underdetermined case `m ≤ n`. -/
theorem updjk1Iter_local_convergence : ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
    ∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
      (∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ) ∧
      Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat) :=
  let ⟨r, hr, hle, h⟩ := updjk1Iter_local_trapping hδ hL.le hc hth hF_zero hF_diff hLip hσ hδ le_rfl
  ⟨r, hr, hle, fun x0 hx0 ↦
    let ⟨hx, _, _, _, _, _, xHat, hxH, hF, _, hl⟩ := h x0 hx0; ⟨xHat, hxH, hF, hx, hl⟩⟩
/-- Local iterate convergence for `alg1LiteralIter` in the general underdetermined case `m ≤ n`. -/
theorem alg1LiteralIter_local_convergence : ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
    ∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
      (∀ k, (alg1LiteralIter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ) ∧
      Tendsto (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat) :=
  let ⟨r, hr, hle, h⟩ := updjk1Iter_local_trapping hδ hL.le hc hth hF_zero hF_diff hLip hσ hδ le_rfl
  ⟨r, hr, hle, fun x0 hx0 ↦
    let ⟨hx, _, hacc, _, hdt, _, xHat, hxH, hF, _, hl⟩ := h x0 hx0
    let heq := (alg1Literal_from_updjk1 hth hacc hdt).1
    ⟨xHat, hxH, hF, fun k ↦ (heq k).symm ▸ hx k, by simpa only [heq] using hl⟩⟩
/-- Local iterate convergence and `Δt_k → ∞` for `exactJacIter` in the general case `m ≤ n`. -/
theorem exactJacIter_local_convergence_and_dt_atTop :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      (∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
        Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat)) ∧
      Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).dt) atTop atTop :=
  let ⟨r, hr, hle, h⟩ :=
    exactJacIter_local_trapping hδ hL.le hc hth hF_zero hF_diff hLip hσ hδ le_rfl
  ⟨r, hr, hle, fun x0 hx0 ↦
    let ⟨_, _, _, _, hdt, _, xHat, hxH, hF, _, hl⟩ := h x0 hx0; ⟨⟨xHat, hxH, hF, hl⟩, hdt⟩⟩
/-- Local iterate convergence and `Δt_k → ∞` for `updjk1Iter` in the general case `m ≤ n`. -/
theorem updjk1Iter_local_convergence_and_dt_atTop :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      (∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
        Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat)) ∧
      Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).dt) atTop atTop :=
  let ⟨r, hr, hle, h⟩ := updjk1Iter_local_trapping hδ hL.le hc hth hF_zero hF_diff hLip hσ hδ le_rfl
  ⟨r, hr, hle, fun x0 hx0 ↦
    let ⟨_, _, _, _, hdt, _, xHat, hxH, hF, _, hl⟩ := h x0 hx0; ⟨⟨xHat, hxH, hF, hl⟩, hdt⟩⟩
/-- Local iterate convergence and non-terminating `Δt_k → ∞` for `alg1LiteralIter` (`m ≤ n`). -/
theorem alg1LiteralIter_local_convergence_and_dt_atTop :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      (∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
        Tendsto (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat)) ∧
      ((∀ k, F (alg1LiteralIter F (fderiv ℝ F) th x0 k).x ≠ 0) →
        Tendsto (fun k ↦ (alg1LiteralIter F (fderiv ℝ F) th x0 k).dt) atTop atTop) :=
  let ⟨r, hr, hle, h⟩ := updjk1Iter_local_trapping hδ hL.le hc hth hF_zero hF_diff hLip hσ hδ le_rfl
  ⟨r, hr, hle, fun x0 hx0 ↦
    let ⟨_, _, hacc, _, hdt, _, xHat, hxH, hF, _, hl⟩ := h x0 hx0
    let ⟨heq, hdtA⟩ := alg1Literal_from_updjk1 hth hacc hdt
    ⟨⟨xHat, hxH, hF, by simpa only [heq] using hl⟩, hdtA⟩⟩
end WithDiff
/-- `ContDiff ℝ 1 F` specialization of `exactJacIter_local_convergence` (`m ≤ n`). -/
theorem exactJacIter_local_convergence_of_contDiff (hFc : ContDiff ℝ 1 F) : ∃ r > 0, r ≤ δ ∧
    ∀ x0 ∈ Metric.closedBall xStar r, ∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
      (∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ) ∧
      Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat) :=
  exactJacIter_local_convergence hδ hL hc hth hF_zero (fun x _ ↦ hFc.differentiable_one x) hLip hσ
/-- `ContDiff ℝ 1 F` specialization of `updjk1Iter_local_convergence` (`m ≤ n`). -/
theorem updjk1Iter_local_convergence_of_contDiff (hFc : ContDiff ℝ 1 F) : ∃ r > 0, r ≤ δ ∧
    ∀ x0 ∈ Metric.closedBall xStar r, ∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
      (∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ) ∧
      Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat) :=
  updjk1Iter_local_convergence hδ hL hc hth hF_zero (fun x _ ↦ hFc.differentiable_one x) hLip hσ
/-- `ContDiff ℝ 1 F` specialization of `exactJacIter_local_convergence_and_dt_atTop` (`m ≤ n`). -/
theorem exactJacIter_local_convergence_and_dt_atTop_of_contDiff (hFc : ContDiff ℝ 1 F) :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      (∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
        Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat)) ∧
      Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).dt) atTop atTop :=
  exactJacIter_local_convergence_and_dt_atTop hδ hL hc hth hF_zero
    (fun x _ ↦ hFc.differentiable_one x) hLip hσ
/-- `ContDiff ℝ 1 F` specialization of `updjk1Iter_local_convergence_and_dt_atTop` (`m ≤ n`). -/
theorem updjk1Iter_local_convergence_and_dt_atTop_of_contDiff (hFc : ContDiff ℝ 1 F) :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xStar r,
      (∃ xHat ∈ Metric.closedBall xStar δ, F xHat = 0 ∧
        Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).x) atTop (𝓝 xHat)) ∧
      Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).dt) atTop atTop :=
  updjk1Iter_local_convergence_and_dt_atTop hδ hL hc hth hF_zero
    (fun x _ ↦ hFc.differentiable_one x) hLip hσ
end GeneralConvergence

section SquareConvergence
variable {n : ℕ} {Fs : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {xs : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} {th : TrustRegionThresholds}
  (hδ : 0 < δ) (hL : 0 < L) (hc : 0 < cσ) (hth : th.Admissible) (hFs_zero : Fs xs = 0)
  (hFs_diff : ∀ x ∈ Metric.closedBall xs δ, DifferentiableAt ℝ Fs x)
  (hLips : ∀ x ∈ Metric.closedBall xs δ, ∀ y ∈ Metric.closedBall xs δ,
    ‖fderiv ℝ Fs x - fderiv ℝ Fs y‖ ≤ L * ‖x - y‖)
  (hσs : ∀ x ∈ Metric.closedBall xs δ, cσ ≤ rowMinSingularValue (fderiv ℝ Fs x))
include hδ hL hc hth hFs_zero hLips hσs
section WithDiff
include hFs_diff
/-- Local convergence to `xStar` and `Δt_k → ∞` for `exactJacIter` in the square case `m = n`. -/
theorem exactJacIter_local_convergence_and_dt_atTop_square :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
      (∀ k, (exactJacIter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
      Tendsto (fun k ↦ (exactJacIter Fs (fderiv ℝ Fs) th x0 k).x) atTop (𝓝 xs) ∧
      Tendsto (fun k ↦ (exactJacIter Fs (fderiv ℝ Fs) th x0 k).dt) atTop atTop :=
  let hδ₁ : min δ (cσ / L) ≤ δ := min_le_left _ _
  let ⟨r, hr, hle, h⟩ := exactJacIter_local_trapping hδ hL.le hc hth hFs_zero hFs_diff hLips hσs
    (lt_min hδ (div_pos hc hL)) hδ₁
  ⟨r, hr, hle.trans hδ₁, fun x0 hx0 ↦
    let ⟨hx, _, _, _, hdt, _, _, hxH, hF, _, hl⟩ := h x0 hx0
    ⟨fun k ↦ Metric.closedBall_subset_closedBall hδ₁ (hx k),
      eq_xStar_of_mem_min_closedBall hδ hL hc hFs_zero hFs_diff hLips hσs hxH hF ▸ hl, hdt⟩⟩
/-- Local convergence to `xStar` and `Δt_k → ∞` for `updjk1Iter` in the square case `m = n`. -/
theorem updjk1Iter_local_convergence_and_dt_atTop_square :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
      (∀ k, (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
      Tendsto (fun k ↦ (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).x) atTop (𝓝 xs) ∧
      Tendsto (fun k ↦ (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).dt) atTop atTop :=
  let hδ₁ : min δ (cσ / L) ≤ δ := min_le_left _ _
  let ⟨r, hr, hle, h⟩ := updjk1Iter_local_trapping hδ hL.le hc hth hFs_zero hFs_diff hLips hσs
    (lt_min hδ (div_pos hc hL)) hδ₁
  ⟨r, hr, hle.trans hδ₁, fun x0 hx0 ↦
    let ⟨hx, _, _, _, hdt, _, _, hxH, hF, _, hl⟩ := h x0 hx0
    ⟨fun k ↦ Metric.closedBall_subset_closedBall hδ₁ (hx k),
      eq_xStar_of_mem_min_closedBall hδ hL hc hFs_zero hFs_diff hLips hσs hxH hF ▸ hl, hdt⟩⟩
/-- Local iterate convergence to `xStar` for `exactJacIter` in the square case `m = n`. -/
theorem exactJacIter_local_convergence_square : ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
    (∀ k, (exactJacIter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
    Tendsto (fun k ↦ (exactJacIter Fs (fderiv ℝ Fs) th x0 k).x) atTop (𝓝 xs) :=
  let ⟨r, hr, hle, h⟩ :=
    exactJacIter_local_convergence_and_dt_atTop_square hδ hL hc hth hFs_zero hFs_diff hLips hσs
  ⟨r, hr, hle, fun x0 hx0 ↦ ⟨(h x0 hx0).1, (h x0 hx0).2.1⟩⟩
/-- Local iterate convergence to `xStar` for `updjk1Iter` in the square case `m = n`. -/
theorem updjk1Iter_local_convergence_square : ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
    (∀ k, (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
    Tendsto (fun k ↦ (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).x) atTop (𝓝 xs) :=
  let ⟨r, hr, hle, h⟩ :=
    updjk1Iter_local_convergence_and_dt_atTop_square hδ hL hc hth hFs_zero hFs_diff hLips hσs
  ⟨r, hr, hle, fun x0 hx0 ↦ ⟨(h x0 hx0).1, (h x0 hx0).2.1⟩⟩
/-- Local convergence to `xStar` and non-terminating `Δt_k → ∞` for `alg1LiteralIter` (`m = n`). -/
theorem alg1LiteralIter_local_convergence_and_dt_atTop_square :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
      (∀ k, (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
      Tendsto (fun k ↦ (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).x) atTop (𝓝 xs) ∧
      ((∀ k, Fs (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).x ≠ 0) →
        Tendsto (fun k ↦ (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).dt) atTop atTop) :=
  let hδ₁ : min δ (cσ / L) ≤ δ := min_le_left _ _
  let ⟨r, hr, hle, h⟩ := updjk1Iter_local_trapping hδ hL.le hc hth hFs_zero hFs_diff hLips hσs
    (lt_min hδ (div_pos hc hL)) hδ₁
  ⟨r, hr, hle.trans hδ₁, fun x0 hx0 ↦
    let ⟨hx, _, hacc, _, hdt, _, _, hxH, hF, _, hl⟩ := h x0 hx0
    let ⟨heq, hdtA⟩ := alg1Literal_from_updjk1 hth hacc hdt
    let hxH_eq := eq_xStar_of_mem_min_closedBall hδ hL hc hFs_zero hFs_diff hLips hσs hxH hF
    ⟨fun k ↦ by simpa only [heq k] using Metric.closedBall_subset_closedBall hδ₁ (hx k),
      by simpa only [heq, hxH_eq] using hl, hdtA⟩⟩
/-- Local iterate convergence to `xStar` for `alg1LiteralIter` in the square case `m = n`. -/
theorem alg1LiteralIter_local_convergence_square : ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
    (∀ k, (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
    Tendsto (fun k ↦ (alg1LiteralIter Fs (fderiv ℝ Fs) th x0 k).x) atTop (𝓝 xs) :=
  let ⟨r, hr, hle, h⟩ :=
    alg1LiteralIter_local_convergence_and_dt_atTop_square hδ hL hc hth hFs_zero hFs_diff hLips hσs
  ⟨r, hr, hle, fun x0 hx0 ↦ ⟨(h x0 hx0).1, (h x0 hx0).2.1⟩⟩
end WithDiff
/-- `ContDiff ℝ 1 Fs` specialization of `exactJacIter_local_convergence_square` (`m = n`). -/
theorem exactJacIter_local_convergence_square_of_contDiff (hFc : ContDiff ℝ 1 Fs) : ∃ r > 0,
    r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
      (∀ k, (exactJacIter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
      Tendsto (fun k ↦ (exactJacIter Fs (fderiv ℝ Fs) th x0 k).x) atTop (𝓝 xs) :=
  exactJacIter_local_convergence_square hδ hL hc hth hFs_zero
    (fun x _ ↦ hFc.differentiable_one x) hLips hσs
/-- `ContDiff ℝ 1 Fs` specialization of `updjk1Iter_local_convergence_square` (`m = n`). -/
theorem updjk1Iter_local_convergence_square_of_contDiff (hFc : ContDiff ℝ 1 Fs) : ∃ r > 0,
    r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
      (∀ k, (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
      Tendsto (fun k ↦ (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).x) atTop (𝓝 xs) :=
  updjk1Iter_local_convergence_square hδ hL hc hth hFs_zero
    (fun x _ ↦ hFc.differentiable_one x) hLips hσs
/-- `ContDiff ℝ 1 Fs` specialization of `exactJacIter_local_convergence_and_dt_atTop_square`. -/
theorem exactJacIter_local_convergence_and_dt_atTop_square_of_contDiff (hFc : ContDiff ℝ 1 Fs) :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
      (∀ k, (exactJacIter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
      Tendsto (fun k ↦ (exactJacIter Fs (fderiv ℝ Fs) th x0 k).x) atTop (𝓝 xs) ∧
      Tendsto (fun k ↦ (exactJacIter Fs (fderiv ℝ Fs) th x0 k).dt) atTop atTop :=
  exactJacIter_local_convergence_and_dt_atTop_square hδ hL hc hth hFs_zero
    (fun x _ ↦ hFc.differentiable_one x) hLips hσs
/-- `ContDiff ℝ 1 Fs` specialization of `updjk1Iter_local_convergence_and_dt_atTop_square`. -/
theorem updjk1Iter_local_convergence_and_dt_atTop_square_of_contDiff (hFc : ContDiff ℝ 1 Fs) :
    ∃ r > 0, r ≤ δ ∧ ∀ x0 ∈ Metric.closedBall xs r,
      (∀ k, (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).x ∈ Metric.closedBall xs δ) ∧
      Tendsto (fun k ↦ (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).x) atTop (𝓝 xs) ∧
      Tendsto (fun k ↦ (updjk1Iter Fs (fderiv ℝ Fs) th x0 k).dt) atTop atTop :=
  updjk1Iter_local_convergence_and_dt_atTop_square hδ hL hc hth hFs_zero
    (fun x _ ↦ hFc.differentiable_one x) hLips hσs
end SquareConvergence

section TrajectoryTimeStepGrowth

private lemma dt_pow_of_forall_lt {d : ℕ → ℝ} {γ : ℝ} {k m : ℕ}
    (hrun : ∀ s < m, d (k + s + 1) = γ * d (k + s)) : d (k + m) = γ ^ m * d k := by
  induction m with | zero => simp | succ m ih =>
    rw [Nat.add_succ, hrun m (Nat.lt_succ_self m),
      ih (fun s hs ↦ hrun s (hs.trans (Nat.lt_succ_self m))), pow_succ', mul_assoc]

private lemma tendsto_dt_atTop_of_eventually_gamma1_mul {d : ℕ → ℝ} {γ : ℝ} (hγ : 1 < γ)
    (hd_pos : ∀ k, 0 < d k) {K : ℕ} (hstep : ∀ k ≥ K, d (k + 1) = γ * d k) :
    Tendsto d atTop atTop :=
  (tendsto_add_atTop_iff_nat K).mp <| by
    have hpow : ∀ m, d (K + m) = γ ^ m * d K :=
      fun m ↦ dt_pow_of_forall_lt (d := d) fun s _ ↦ hstep (K + s) (Nat.le_add_right K s)
    simpa only [Nat.add_comm, hpow] using tendsto_geom_mul_atTop hγ (hd_pos K)

private lemma tendsto_dt_atTop_of_refresh_cycles {th : TrustRegionThresholds} (hth : th.Balanced)
    {d : ℕ → ℝ} (hd_pos : ∀ k, 0 < d k) {P : ℕ → Prop} (K : ℕ)
    (hdichot : ∀ j, d (j + 1) = th.gamma1 * d j ∨ (th.gamma2 * d j ≤ d (j + 1) ∧ P (j + 1)))
    (hfresh_two : ∀ k ≥ K, P k →
      d (k + 1) = th.gamma1 * d k ∧ d (k + 2) = th.gamma1 * d (k + 1)) :
    Tendsto d atTop atTop := by
  have hadm := hth.admissible
  by_cases hall : ∀ j ≥ K, d (j + 1) = th.gamma1 * d j
  · exact tendsto_dt_atTop_of_eventually_gamma1_mul hadm.gamma1_gt_one hd_pos hall
  · push Not at hall; obtain ⟨j₀, hj₀K, hj₀_ne⟩ := hall
    let k₀ := j₀ + 1; have hk₀_fresh : P k₀ := ((hdichot j₀).resolve_left hj₀_ne).2
    have hcycle : ∀ m k, K ≤ k → P k → th.gamma1 ^ (m / 3) * d k ≤ d (k + m) := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro k hk hfresh
        by_cases hrun : ∀ s < m, d (k + s + 1) = th.gamma1 * d (k + s)
        · rw [dt_pow_of_forall_lt (d := d) hrun]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hadm.gamma1_gt_one.le (Nat.div_le_self m 3)) (hd_pos k).le
        · push Not at hrun
          classical
          let t := Nat.find hrun; have ht_lt : t < m := (Nat.find_spec hrun).1
          have ht_ne : d (k + t + 1) ≠ th.gamma1 * d (k + t) := (Nat.find_spec hrun).2
          have ht_before : ∀ s < t, d (k + s + 1) = th.gamma1 * d (k + s) :=
            fun s hs ↦ not_not.mp (fun hne ↦ Nat.find_min hrun hs ⟨hs.trans ht_lt, hne⟩)
          obtain ⟨hd1, hd2⟩ := hfresh_two k hk hfresh
          have ht_ge_two : 2 ≤ t := by
            by_contra hlt2; interval_cases t
            · exact ht_ne (by simpa using hd1)
            · exact ht_ne (by simpa [Nat.add_assoc] using hd2)
          obtain ⟨hdt_t1, hfresh_t1⟩ := (hdichot (k + t)).resolve_left ht_ne
          have hdt_base : th.gamma1 ^ (t - 1) * d k ≤ d (k + t + 1) := by
            have hpow_split : th.gamma1 ^ t = th.gamma1 * th.gamma1 ^ (t - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ t), pow_succ']
            exact ((le_mul_of_one_le_left (mul_nonneg (pow_nonneg
              (by linarith [hadm.gamma1_gt_one]) _) (hd_pos k).le)
              hth.one_le_gamma1_mul_gamma2).trans_eq
              (by rw [dt_pow_of_forall_lt (d := d) ht_before, hpow_split]; ring)).trans hdt_t1
          have hih := ih (m - (t + 1)) (by omega) (k + t + 1) (by omega) hfresh_t1
          rw [show k + t + 1 + (m - (t + 1)) = k + m by omega] at hih
          exact ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hadm.gamma1_gt_one.le
            (by omega : m / 3 ≤ (m - (t + 1)) / 3 + (t - 1))) (hd_pos k).le).trans_eq
            (by rw [pow_add, mul_assoc])).trans ((mul_le_mul_of_nonneg_left hdt_base
              (pow_nonneg (by linarith [hadm.gamma1_gt_one]) _)).trans hih)
    have hdiv3 : Tendsto (fun m : ℕ ↦ m / 3) atTop atTop :=
      tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨3 * b, fun m hm ↦ by omega⟩
    have hlow : Tendsto (fun m : ℕ ↦ th.gamma1 ^ (m / 3) * d k₀) atTop atTop :=
      (tendsto_geom_mul_atTop hadm.gamma1_gt_one (hd_pos k₀)).comp hdiv3
    exact (tendsto_add_atTop_iff_nat k₀).mp (tendsto_atTop_mono
      (fun m ↦ (hcycle m k₀ (by omega) hk₀_fresh).trans_eq (by rw [Nat.add_comm])) hlow)

/-- Trajectory-level unbounded time-step growth for `exactJacIter`. -/
theorem exactJacIter_tendsto_dt_atTop_of_tendsto_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar x0 : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} {th : TrustRegionThresholds}
    (hL : 0 ≤ L) (hc : 0 < cσ) (hth : th.Admissible)
    (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
    (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    (hσ : ∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x))
    (hx_mem : ∀ k, (exactJacIter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ)
    (htrial_mem : ∀ k, F (exactJacIter F (fderiv ℝ F) th x0 k).x ≠ 0 →
      (exactJacIter F (fderiv ℝ F) th x0 k).x +
        gcnmStep (exactJacIter F (fderiv ℝ F) th x0 k).dt
          (fderiv ℝ F (exactJacIter F (fderiv ℝ F) th x0 k).x)
          (F (exactJacIter F (fderiv ℝ F) th x0 k).x) ∈ Metric.closedBall xStar δ)
    (hF_tendsto : Tendsto (fun k ↦ ‖F (exactJacIter F (fderiv ℝ F) th x0 k).x‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (exactJacIter F (fderiv ℝ F) th x0 k).dt) atTop atTop := by
  let it := exactJacIter F (fderiv ℝ F) th x0; let C := (L + 1) / (2 * cσ ^ 2)
  have hC_pos : 0 < C := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hF_tendsto (Iio_mem_nhds (div_pos hth.eta1_pos hC_pos)))
  refine tendsto_dt_atTop_of_eventually_gamma1_mul hth.gamma1_gt_one
    (exactJacIter_dt_pos F (fderiv ℝ F) hth x0) (K := K) fun k hk ↦ ?_
  rw [exactJacIter_succ, exactJacStep_def]
  by_cases h0 : F (it k).x = 0
  · rw [ite_eq_left h0]; exact updateDt_of_le th _ 1 (by simp [hth.eta1_pos.le])
  · rw [ite_eq_right h0]; dsimp only
    have hdt_pos := exactJacIter_dt_pos F (fderiv ℝ F) hth x0 k
    have habs := abs_one_sub_effectiveTrustRatio_self_le (convex_closedBall xStar δ)
      hF_diff hL hLip hc (hσ _ (hx_mem k)) hdt_pos h0 (hx_mem k) (htrial_mem k h0)
    have hfr := dt_div_one_add_le_one hdt_pos.le; have hLl : L ≤ L + 1 := by linarith
    have hle : |1 - effectiveTrustRatio F (it k).x (it k).dt (fderiv ℝ F (it k).x)| ≤ th.eta1 :=
      calc |1 - effectiveTrustRatio F (it k).x (it k).dt (fderiv ℝ F (it k).x)|
          ≤ (L / (2 * cσ ^ 2)) * ((it k).dt / (1 + (it k).dt)) * ‖F (it k).x‖ := habs
        _ ≤ ((L + 1) / (2 * cσ ^ 2)) * 1 * ‖F (it k).x‖ := by gcongr
        _ = C * ‖F (it k).x‖ := by dsimp only [C]; ring
        _ ≤ th.eta1 := (mul_le_mul_of_nonneg_left (hK k hk).le hC_pos.le).trans_eq
            (mul_div_cancel₀ _ hC_pos.ne')
    split_ifs <;> exact updateDt_of_le th _ _ hle

/-- Trajectory-level refresh-cycle unbounded time-step growth for `updjk1Iter` under
`th.Balanced`. -/
theorem updjk1Iter_tendsto_dt_atTop_of_tendsto_zero {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar x0 : EuclideanSpace ℝ (Fin n)} {δ L cσ : ℝ} {th : TrustRegionThresholds}
    (hL : 0 ≤ L) (hc : 0 < cσ) (hth : th.Balanced)
    (hF_diff : ∀ x ∈ Metric.closedBall xStar δ, DifferentiableAt ℝ F x)
    (hLip : ∀ x ∈ Metric.closedBall xStar δ, ∀ y ∈ Metric.closedBall xStar δ,
      ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    (hσ : ∀ x ∈ Metric.closedBall xStar δ, cσ ≤ rowMinSingularValue (fderiv ℝ F x))
    (hx_mem : ∀ k, (updjk1Iter F (fderiv ℝ F) th x0 k).x ∈ Metric.closedBall xStar δ)
    (htrial_mem : ∀ k, F (updjk1Iter F (fderiv ℝ F) th x0 k).x ≠ 0 →
      (updjk1Iter F (fderiv ℝ F) th x0 k).x +
        gcnmStep (updjk1Iter F (fderiv ℝ F) th x0 k).dt (updjk1Iter F (fderiv ℝ F) th x0 k).jac
          (F (updjk1Iter F (fderiv ℝ F) th x0 k).x) ∈ Metric.closedBall xStar δ)
    (hF_tendsto : Tendsto (fun k ↦ ‖F (updjk1Iter F (fderiv ℝ F) th x0 k).x‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (updjk1Iter F (fderiv ℝ F) th x0 k).dt) atTop atTop := by
  have hadm := hth.admissible; let it := updjk1Iter F (fderiv ℝ F) th x0
  have hitS := updjk1Iter_succ F (fderiv ℝ F) th x0
  let C := (3 * (L + 1)) / (2 * cσ ^ 2); have hC_pos : 0 < C := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hF_tendsto (Iio_mem_nhds (div_pos hadm.eta1_pos hC_pos)))
  have hstep_eta1 : ∀ k j, K ≤ k → (it j).jac = fderiv ℝ F (it k).x →
      ‖(it j).x - (it k).x‖ ≤ cσ⁻¹ * ‖F (it k).x‖ → ‖F (it j).x‖ ≤ ‖F (it k).x‖ →
      F (it j).x ≠ 0 → |1 - effectiveTrustRatio F (it j).x (it j).dt (it j).jac| ≤ th.eta1 := by
    intro k j hk hjac hdx hdF h0j
    have hdt_pos := updjk1Iter_dt_pos F (fderiv ℝ F) hadm x0 j
    have habs := abs_one_sub_effectiveTrustRatio_le (convex_closedBall xStar δ) hF_diff hL hLip hc
      (hjac ▸ hσ _ (hx_mem k)) hdt_pos h0j (hx_mem j) (htrial_mem j h0j) (hx_mem k) hjac
    have hfr := dt_div_one_add_le_one hdt_pos.le; have hLl : L ≤ L + 1 := by linarith
    calc |1 - effectiveTrustRatio F (it j).x (it j).dt (it j).jac|
        ≤ (L / cσ) * (‖(it j).x - (it k).x‖ +
            (1 / (2 * cσ)) * ((it j).dt / (1 + (it j).dt)) * ‖F (it j).x‖) := habs
      _ ≤ (L / cσ) * (cσ⁻¹ * ‖F (it k).x‖ + (1 / (2 * cσ)) * 1 * ‖F (it k).x‖) := by gcongr
      _ = ((3 * L) / (2 * cσ ^ 2)) * ‖F (it k).x‖ := by field_simp [hc.ne']; ring
      _ ≤ C * ‖F (it k).x‖ := by dsimp only [C]; gcongr
      _ ≤ th.eta1 := (mul_le_mul_of_nonneg_left (hK k hk).le hC_pos.le).trans_eq
          (mul_div_cancel₀ th.eta1 hC_pos.ne')
  refine tendsto_dt_atTop_of_refresh_cycles hth (updjk1Iter_dt_pos F (fderiv ℝ F) hadm x0)
    (P := fun k ↦ (it k).jac = fderiv ℝ F (it k).x) K (fun j ↦ ?_) (fun k hk hfresh ↦ ?_)
  · dsimp only [it]; rw [hitS j, updjk1Step_def]
    by_cases h0 : F (it j).x = 0
    · left; rw [ite_eq_left h0]; exact updateDt_of_le th _ 1 (by simp [hadm.eta1_pos.le])
    · rw [ite_eq_right h0]; dsimp only
      by_cases hle : |1 - effectiveTrustRatio F (it j).x (it j).dt (it j).jac| ≤ th.eta1
      · left; split_ifs <;> exact updateDt_of_le th _ _ hle
      · right; have hdt_nn := (updjk1Iter_dt_pos F (fderiv ℝ F) hadm x0 j).le
        split_ifs <;> exact ⟨gamma2_mul_le_updateDt hadm hdt_nn _,
          by rw [updjk1NextJac_def, ite_eq_right hle]⟩
  · have hstep1 : (it (k + 1)).dt = th.gamma1 * (it k).dt ∧
        (it (k + 1)).jac = fderiv ℝ F (it k).x ∧
        ‖(it (k + 1)).x - (it k).x‖ ≤ cσ⁻¹ * ‖F (it k).x‖ := by
      dsimp only [it]; rw [hitS k, updjk1Step_def]
      by_cases h0 : F (it k).x = 0
      · rw [ite_eq_left h0]; exact ⟨updateDt_of_le th _ 1 (by simp [hadm.eta1_pos.le]), hfresh,
          by rw [sub_self, norm_zero]; positivity⟩
      · rw [ite_eq_right h0]; dsimp only
        have hle1 := hstep_eta1 k k hk hfresh (by rw [sub_self, norm_zero]; positivity) le_rfl h0
        rw [ite_eq_left (etaA_le_of_abs_one_sub_le hadm hle1)]
        refine ⟨updateDt_of_le th _ _ hle1, by rw [updjk1NextJac_def, ite_eq_left hle1, hfresh], ?_⟩
        dsimp only; rw [add_sub_cancel_left]
        exact norm_gcnmStep_le_inv_mul_norm (updjk1Iter_dt_pos F (fderiv ℝ F) hadm x0 k).le hc
          (hfresh ▸ hσ _ (hx_mem k)) _
    refine ⟨hstep1.1, ?_⟩
    rw [show updjk1Iter F (fderiv ℝ F) th x0 (k + 2) =
        updjk1Step F (fderiv ℝ F) th (it (k + 1)) from hitS (k + 1), updjk1Step_def]
    by_cases h01 : F (it (k + 1)).x = 0
    · rw [ite_eq_left h01]; exact updateDt_of_le th _ 1 (by simp [hadm.eta1_pos.le])
    · rw [ite_eq_right h01]; dsimp only
      have hle2 := hstep_eta1 k (k + 1) hk hstep1.2.1 hstep1.2.2
        (norm_updjk1Iter_x_antitone F (fderiv ℝ F) hadm x0 (Nat.le_succ k)) h01
      split_ifs <;> exact updateDt_of_le th _ _ hle2

end TrajectoryTimeStepGrowth

end Papers.arxiv_2103_05829

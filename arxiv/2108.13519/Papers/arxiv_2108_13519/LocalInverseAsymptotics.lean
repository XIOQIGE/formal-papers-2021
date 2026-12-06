module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "Infinite Compositions
   and Complex Dynamics; Generalizing Schr\"{o}der and Abel Functions", arXiv:2108.13519,
   https://arxiv.org/abs/2108.13519. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Complex.Conformal.NormalFamilies

/-!
# Quantitative Local Inverse Asymptotics Under Bounded Logarithmic Reciprocal

This module establishes quantitative local-inverse existence, uniqueness, and error bounds
for entire functions `f : ℂ → ℂ` satisfying `‖f w‖ ≤ b * ‖deriv f w‖` at large modulus.
Given `2 * R + 8 * b + 1 ≤ ‖u‖`, `f u ≠ 0`, and `‖δ‖ ≤ 1 / 16`, we construct the unique
local preimage `w_star` of `f u / (1 + δ)` near `u` and prove both the tight bound
`‖w_star - u‖ ≤ 2 * ‖f u / deriv f u‖ * ‖δ‖` and the uniform bound
`‖w_star - u‖ ≤ 2 * b * ‖δ‖`. These estimates justify the local-inverse error step
`f⁻¹(f(u) / (1 + δ)) - u = O(δ)` in the asymptotic Abel equation and the Good Asymptotics
Theorem.

All results are proved under standard Lean axioms.

## Main declarations

* `exists_local_inv_div_one_add_tight_bound`: tight
  $2 \lvert f(u) / f'(u) \rvert \lvert \delta \rvert$ existence and uniqueness bound for local
  preimages of $f(u)/(1+\delta)$.
* `exists_local_inv_div_one_add_bound`: uniform $2b \lvert \delta \rvert$ local preimage bound.
* `local_inv_on_closedBall_sub_bound`, `local_inv_branch_sub_bound`,
  `local_right_inv_branch_sub_bound`: quantitative and neighborhood error bounds for left- and
  right-inverse branches of $f$.

## Source correspondence

* `main.tex`, Section 3, lines 276–290: local-inverse Taylor
  estimate for $f^{-1}(f(u)/(e^{-\beta s} + 1)) - u$ supporting Theorem 3.2 and Theorem 3.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_13519

open Filter Metric Set Topology

private lemma differentiableAt_div_deriv_and_norm_le
    {f : ℂ → ℂ} {b R : ℝ} {A : Set ℂ} {u w : ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b)
    (hbound : ∀ ζ ∈ A, R ≤ ‖ζ‖ → ‖f ζ‖ ≤ b * ‖deriv f ζ‖)
    (hfu : f u ≠ 0) (hwA : w ∈ A) (hw : R ≤ ‖w‖) :
    DifferentiableAt ℂ (fun ζ ↦ f ζ / deriv f ζ) w ∧ ‖f w / deriv f w‖ ≤ b := by
  have hdf : Differentiable ℂ (deriv f) := fun z ↦ (hf.analyticAt z).deriv.differentiableAt
  by_cases hfw : f w ≠ 0
  · have h_le : ‖f w‖ ≤ b * ‖deriv f w‖ := hbound w hwA hw
    have hdfw : deriv f w ≠ 0 := by
      intro h0
      rw [h0, norm_zero, mul_zero] at h_le
      exact (norm_pos_iff.mpr hfw).not_ge h_le
    refine ⟨(hf w).div (hdf w) hdfw, ?_⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hdfw)]
    exact h_le
  · push Not at hfw
    refine ⟨?_, ?_⟩
    · have h_an_univ : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
      have h_not_ev_zero : ¬ ∀ᶠ z in 𝓝 w, f z = 0 := by
        intro h_ev
        have h_eq : EqOn f 0 univ :=
          h_an_univ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            isPreconnected_univ (mem_univ w) h_ev
        exact hfu (h_eq (mem_univ u))
      obtain ⟨k, g, hg, hgw, hfg⟩ :=
        ((hf.analyticAt w).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr h_not_ev_zero
      have hk : k ≠ 0 := by
        intro hk0
        have hw_eq : f w = (w - w) ^ k • g w := hfg.self_of_nhds
        rw [hfw, hk0, pow_zero, one_smul] at hw_eq
        exact hgw hw_eq.symm
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hfg' : f =ᶠ[𝓝 w] fun z ↦ (z - w) ^ (m + 1) * g z := by
        filter_upwards [hfg] with z hz
        simpa [smul_eq_mul] using hz
      have h_ev_an : ∀ᶠ z in 𝓝 w, AnalyticAt ℂ g z := hg.eventually_analyticAt
      have h_deriv_eq : ∀ᶠ z in 𝓝 w,
          deriv f z = (z - w) ^ m * (((m + 1 : ℕ) : ℂ) * g z + (z - w) * deriv g z) := by
        filter_upwards [hfg'.eventually_nhds, h_ev_an] with z hz hgz
        rw [Filter.EventuallyEq.deriv_eq hz]
        have hd1 : HasDerivAt (fun ζ : ℂ ↦ (ζ - w) ^ (m + 1))
            (((m + 1 : ℕ) : ℂ) * (z - w) ^ (m + 1 - 1) * 1) z :=
          ((hasDerivAt_id z).sub_const w).pow (m + 1)
        have hd2 : HasDerivAt g (deriv g z) z := hgz.differentiableAt.hasDerivAt
        have hd_prod : HasDerivAt (fun ζ : ℂ ↦ (ζ - w) ^ (m + 1) * g ζ)
            ((((m + 1 : ℕ) : ℂ) * (z - w) ^ (m + 1 - 1) * 1) * g z +
              (z - w) ^ (m + 1) * deriv g z) z := hd1.mul hd2
        rw [hd_prod.deriv]
        simp only [Nat.add_sub_cancel]
        ring
      have h_quot_eq : (fun ζ ↦ f ζ / deriv f ζ) =ᶠ[𝓝 w]
          fun z ↦ ((z - w) * g z) / (((m + 1 : ℕ) : ℂ) * g z + (z - w) * deriv g z) := by
        filter_upwards [hfg', h_deriv_eq] with z hfz hdz
        by_cases hzw : z = w
        · subst hzw
          simp [hfw]
        · rw [hfz, hdz]
          have hpow_ne : (z - w) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hzw)
          have hnum : (z - w) ^ (m + 1) * g z = (z - w) ^ m * ((z - w) * g z) := by ring
          rw [hnum, mul_div_mul_left _ _ hpow_ne]
      have h_num_diff : DifferentiableAt ℂ (fun z ↦ (z - w) * g z) w :=
        (differentiableAt_id.sub (differentiableAt_const w)).mul hg.differentiableAt
      have h_den_diff : DifferentiableAt ℂ
          (fun z ↦ ((m + 1 : ℕ) : ℂ) * g z + (z - w) * deriv g z) w :=
        (hg.differentiableAt.const_mul _).add
          ((differentiableAt_id.sub (differentiableAt_const w)).mul hg.deriv.differentiableAt)
      have h_den_ne : ((m + 1 : ℕ) : ℂ) * g w + (w - w) * deriv g w ≠ 0 := by
        rw [sub_self, zero_mul, add_zero]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) hgw
      exact (h_num_diff.div h_den_diff h_den_ne).congr_of_eventuallyEq h_quot_eq
    · simp [hfw, hb.le]

private lemma norm_deriv_div_deriv_le_on
    {f : ℂ → ℂ} {b R r_A : ℝ} {A : Set ℂ} {u w : ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hrA : 0 < r_A)
    (hbound : ∀ ζ ∈ A, R ≤ ‖ζ‖ → ‖f ζ‖ ≤ b * ‖deriv f ζ‖)
    (hu_norm : R + r_A ≤ ‖u‖) (hu_ball : ball u r_A ⊆ A) (hfu : f u ≠ 0)
    (hw : w ∈ ball u (r_A / 3)) :
    ‖deriv (fun ζ ↦ f ζ / deriv f ζ) w‖ ≤ 3 * b / r_A := by
  let U : Set ℂ := ball u r_A
  have hU_ge_R : ∀ ζ ∈ U, R ≤ ‖ζ‖ := fun ζ hζ ↦ by
    rw [mem_ball, dist_eq_norm] at hζ
    have htri : ‖u‖ ≤ ‖ζ‖ + ‖u - ζ‖ := norm_le_norm_add_norm_sub' u ζ
    rw [norm_sub_rev] at htri
    linarith
  have hU_diff : DifferentiableOn ℂ (fun ζ ↦ f ζ / deriv f ζ) U := fun ζ hζ ↦
    (differentiableAt_div_deriv_and_norm_le hf hb hbound hfu (hu_ball hζ)
      (hU_ge_R ζ hζ)).1.differentiableWithinAt
  have hr : 0 < r_A / 3 := by positivity
  have hsub : closedBall u (2 * (r_A / 3)) ⊆ U :=
    closedBall_subset_ball (by linarith)
  have hM : ∀ ζ ∈ closedBall u (2 * (r_A / 3)), ‖f ζ / deriv f ζ‖ ≤ b := fun ζ hζ ↦
    (differentiableAt_div_deriv_and_norm_le hf hb hbound hfu (hu_ball (hsub hζ))
      (hU_ge_R ζ (hsub hζ))).2
  have h_cauchy : ‖deriv (fun ζ ↦ f ζ / deriv f ζ) w‖ ≤ b / (r_A / 3) :=
    TauCeti.norm_deriv_le_of_forall_mem_closedBall_two_mul_norm_le hU_diff hr hsub hM hw
  exact h_cauchy.trans_eq (by ring)

private lemma deriv_ne_zero_and_log_second_deriv_bound_on
    {f : ℂ → ℂ} {b R r_A : ℝ} {A : Set ℂ} {u w : ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hrA : 0 < r_A)
    (hbound : ∀ ζ ∈ A, R ≤ ‖ζ‖ → ‖f ζ‖ ≤ b * ‖deriv f ζ‖)
    (hu_norm : R + r_A ≤ ‖u‖) (hu_ball : ball u r_A ⊆ A) (hfu : f u ≠ 0)
    (hw : w ∈ closedBall u ((1 / (8 * max 1 (6 * b / r_A))) * ‖f u / deriv f u‖)) :
    deriv f w ≠ 0 ∧
      ‖deriv (deriv f) w / deriv f w‖ ≤
        ((16 / 15) * (1 + 3 * b / r_A)) / ‖f u / deriv f u‖ := by
  have hu_mem_A : u ∈ A := hu_ball (mem_ball_self hrA)
  have hu_ge_R : R ≤ ‖u‖ := by linarith
  have h_le_u : ‖f u‖ ≤ b * ‖deriv f u‖ := hbound u hu_mem_A hu_ge_R
  have hdfu : deriv f u ≠ 0 := by
    intro h0
    rw [h0, norm_zero, mul_zero] at h_le_u
    exact (norm_pos_iff.mpr hfu).not_ge h_le_u
  set g_u : ℂ := f u / deriv f u
  have hgu_pos : 0 < ‖g_u‖ := norm_pos_iff.mpr (div_ne_zero hfu hdfu)
  have hgu_le_b : ‖g_u‖ ≤ b :=
    (differentiableAt_div_deriv_and_norm_le hf hb hbound hfu hu_mem_A hu_ge_R).2
  set K : ℝ := 3 * b / r_A
  have hK_pos : 0 < K := by positivity
  set c₀ : ℝ := 1 / (8 * max 1 (2 * K))
  have hc₀_le : c₀ ≤ 1 / (16 * K) := by
    dsimp only [c₀]
    rw [one_div, one_div, inv_le_inv₀ (by positivity) (by positivity)]
    calc
      16 * K = 8 * (2 * K) := by ring
      _ ≤ 8 * max 1 (2 * K) := mul_le_mul_of_nonneg_left (le_max_right 1 (2 * K)) (by norm_num)
  have hc₀_b : c₀ * b ≤ r_A / 48 := by
    calc
      c₀ * b ≤ (1 / (16 * K)) * b := mul_le_mul_of_nonneg_right hc₀_le hb.le
      _ = r_A / 48 := by dsimp only [K]; field_simp [hb.ne', hrA.ne']; ring
  have hw_ball : w ∈ ball u (r_A / 3) := by
    rw [mem_ball]
    rw [mem_closedBall] at hw
    have hc₀_gu : c₀ * ‖g_u‖ ≤ c₀ * b :=
      mul_le_mul_of_nonneg_left hgu_le_b (by positivity)
    have hK_eq : 2 * K = 6 * b / r_A := by dsimp only [K]; ring
    rw [← hK_eq] at hw
    linarith
  have hu_ball3 : u ∈ ball u (r_A / 3) := mem_ball_self (by positivity)
  let q : ℂ → ℂ := fun ζ ↦ f ζ / deriv f ζ
  have hq_diff_ball : ∀ ζ ∈ ball u (r_A / 3), DifferentiableAt ℂ q ζ := by
    intro ζ hζ
    have hζ_mem_rA : ζ ∈ ball u r_A := ball_subset_ball (by linarith) hζ
    rw [mem_ball, dist_eq_norm] at hζ_mem_rA
    have htri : ‖u‖ ≤ ‖ζ‖ + ‖u - ζ‖ := norm_le_norm_add_norm_sub' u ζ
    rw [norm_sub_rev] at htri
    have hζ_ge_R : R ≤ ‖ζ‖ := by linarith
    exact (differentiableAt_div_deriv_and_norm_le hf hb hbound hfu
      (hu_ball (by rwa [mem_ball, dist_eq_norm])) hζ_ge_R).1
  have hq_deriv_ball : ∀ ζ ∈ ball u (r_A / 3), ‖deriv q ζ‖ ≤ K := fun ζ hζ ↦
    norm_deriv_div_deriv_le_on hf hb hrA hbound hu_norm hu_ball hfu hζ
  have hq_diff_norm : ‖q w - g_u‖ ≤ K * ‖w - u‖ :=
    (convex_ball u (r_A / 3)).norm_image_sub_le_of_norm_deriv_le
      hq_diff_ball hq_deriv_ball hu_ball3 hw_ball
  rw [mem_closedBall, dist_eq_norm] at hw
  have hK_eq : 2 * K = 6 * b / r_A := by dsimp only [K]; ring
  rw [← hK_eq] at hw
  have hKc₀ : K * c₀ ≤ 1 / 16 := by
    calc
      K * c₀ ≤ K * (1 / (16 * K)) := mul_le_mul_of_nonneg_left hc₀_le hK_pos.le
      _ = 1 / 16 := by field_simp [hK_pos.ne']
  have hqw_lower : (15 / 16) * ‖g_u‖ ≤ ‖q w‖ := by
    have htri : ‖g_u‖ ≤ ‖q w‖ + ‖q w - g_u‖ := by
      have h1 : ‖g_u‖ ≤ ‖q w‖ + ‖g_u - q w‖ := norm_le_norm_add_norm_sub' g_u (q w)
      rwa [norm_sub_rev] at h1
    have h1 : K * ‖w - u‖ ≤ K * (c₀ * ‖g_u‖) := mul_le_mul_of_nonneg_left hw hK_pos.le
    have h2 : K * (c₀ * ‖g_u‖) ≤ (1 / 16) * ‖g_u‖ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hKc₀ hgu_pos.le
    linarith
  have hqw_pos : 0 < ‖q w‖ := by linarith
  have hqw_ne : q w ≠ 0 := norm_ne_zero_iff.mp hqw_pos.ne'
  have hdfw : deriv f w ≠ 0 := by
    intro h0
    apply hqw_ne
    simp [q, h0]
  refine ⟨hdfw, ?_⟩
  have hdf : Differentiable ℂ (deriv f) := fun z ↦ (hf.analyticAt z).deriv.differentiableAt
  have h_deriv_q : deriv q w = 1 - q w * (deriv (deriv f) w / deriv f w) := by
    have hd1 : HasDerivAt f (deriv f w) w := (hf w).hasDerivAt
    have hd2 : HasDerivAt (deriv f) (deriv (deriv f) w) w := (hdf w).hasDerivAt
    have hd_div := (hd1.div hd2 hdfw).deriv
    change deriv q w = _ at hd_div
    rw [hd_div]
    simp only [q]
    field_simp [hdfw]
  have h_dq_le : ‖deriv q w‖ ≤ K := hq_deriv_ball w hw_ball
  have h_prod_le : ‖q w * (deriv (deriv f) w / deriv f w)‖ ≤ 1 + K := by
    have h_eq : q w * (deriv (deriv f) w / deriv f w) = 1 - deriv q w := by
      rw [h_deriv_q]
      ring
    rw [h_eq]
    calc
      ‖1 - deriv q w‖ ≤ ‖(1 : ℂ)‖ + ‖deriv q w‖ := norm_sub_le 1 (deriv q w)
      _ ≤ 1 + K := by simpa using h_dq_le
  rw [norm_mul] at h_prod_le
  have h_div_le : ‖deriv (deriv f) w / deriv f w‖ ≤ (1 + K) / ‖q w‖ :=
    (le_div_iff₀' hqw_pos).mpr h_prod_le
  have h_frac_le : (1 + K) / ‖q w‖ ≤ ((16 / 15) * (1 + K)) / ‖g_u‖ := by
    rw [div_le_div_iff₀ hqw_pos hgu_pos]
    nlinarith
  exact h_div_le.trans h_frac_le

private lemma norm_one_sub_deriv_div_le_quarter_on
    {f : ℂ → ℂ} {b R r_A : ℝ} {A : Set ℂ} {u w : ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hrA : 0 < r_A)
    (hbound : ∀ ζ ∈ A, R ≤ ‖ζ‖ → ‖f ζ‖ ≤ b * ‖deriv f ζ‖)
    (hu_norm : R + r_A ≤ ‖u‖) (hu_ball : ball u r_A ⊆ A) (hfu : f u ≠ 0)
    (hw : w ∈ closedBall u ((1 / (8 * max 1 (6 * b / r_A))) * ‖f u / deriv f u‖)) :
    ‖1 - deriv f w / deriv f u‖ ≤ 1 / 4 := by
  set g_u : ℂ := f u / deriv f u
  have hdfu : deriv f u ≠ 0 :=
    (deriv_ne_zero_and_log_second_deriv_bound_on hf hb hrA hbound hu_norm hu_ball hfu
      (mem_closedBall_self (by positivity))).1
  have hgu_ne : ‖g_u‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (div_ne_zero hfu hdfu)
  have hdf : Differentiable ℂ (deriv f) := fun z ↦ (hf.analyticAt z).deriv.differentiableAt
  let z : ℝ → ℂ := fun t ↦ u + t • (w - u)
  let γ : ℝ → ℂ := fun t ↦ deriv f (z t) / deriv f u - 1
  let γ' : ℝ → ℂ := fun t ↦ (w - u) * (deriv (deriv f) (z t) / deriv f u)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (γ' t) t := by
    intro t
    have hz_deriv : HasDerivAt z (w - u) t := by
      have h := ((hasDerivAt_id t).smul_const (w - u)).const_add u
      rwa [one_smul] at h
    have hF_deriv : HasDerivAt (fun ζ : ℂ ↦ deriv f ζ / deriv f u - 1)
        (deriv (deriv f) (z t) / deriv f u) (z t) :=
      (((hdf (z t)).hasDerivAt.div_const (deriv f u)).sub_const 1)
    simpa [γ, γ', Function.comp_def, smul_eq_mul] using hF_deriv.scomp t hz_deriv
  have hγ_cont : ContinuousOn γ (Icc 0 1) := fun t _ ↦
    (hγ_deriv t).continuousAt.continuousWithinAt
  have hγ_right : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt γ (γ' t) (Ici t) t := fun t _ ↦
    (hγ_deriv t).hasDerivWithinAt
  have hγ0 : ‖γ 0‖ ≤ 0 := by
    simp [γ, z, div_self hdfu]
  rw [mem_closedBall, dist_eq_norm] at hw
  set K : ℝ := 3 * b / r_A
  have hK_pos : 0 < K := by positivity
  set c₀ : ℝ := 1 / (8 * max 1 (2 * K))
  have hc₀_bound : c₀ * ((16 / 15) * (1 + K)) ≤ 1 / 5 := by
    rcases le_or_gt (2 * K) 1 with hK_le | hK_gt
    · have hmax : max 1 (2 * K) = 1 := max_eq_left hK_le
      dsimp only [c₀]
      rw [hmax]
      linarith
    · have hmax : max 1 (2 * K) = 2 * K := max_eq_right hK_gt.le
      have h1K : 1 / K < 2 := (div_lt_iff₀ hK_pos).mpr (by linarith)
      calc
        c₀ * ((16 / 15) * (1 + K))
          = (1 / (8 * (2 * K))) * ((16 / 15) * (1 + K)) := by dsimp only [c₀]; rw [hmax]
        _ = (1 / K + 1) / 15 := by field_simp [hK_pos.ne']; norm_num
        _ ≤ (2 + 1) / 15 := by linarith
        _ = 1 / 5 := by norm_num
  have hγ'_bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖γ' t‖ ≤ (1 / 5) * ‖γ t‖ + 1 / 5 := by
    intro t ht
    have hK_eq : 2 * K = 6 * b / r_A := by dsimp only [K]; ring
    have hw' : ‖w - u‖ ≤ c₀ * ‖g_u‖ := by
      dsimp only [c₀]; rw [hK_eq]; exact hw
    have hzt_mem : z t ∈ closedBall u ((1 / (8 * max 1 (6 * b / r_A))) * ‖g_u‖) := by
      rw [mem_closedBall, dist_eq_norm]
      have hsub : z t - u = t • (w - u) := add_sub_cancel_left u _
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, ← hK_eq]
      change t * ‖w - u‖ ≤ c₀ * ‖g_u‖
      calc
        t * ‖w - u‖ ≤ 1 * (c₀ * ‖g_u‖) :=
          mul_le_mul ht.2.le hw' (norm_nonneg _) zero_le_one
        _ = c₀ * ‖g_u‖ := one_mul _
    obtain ⟨hdf_zt, hlog2⟩ :=
      deriv_ne_zero_and_log_second_deriv_bound_on hf hb hrA hbound hu_norm hu_ball hfu hzt_mem
    have h_alg : γ' t = (w - u) * (deriv (deriv f) (z t) / deriv f (z t)) * (γ t + 1) := by
      simp only [γ', γ]
      rw [sub_add_cancel]
      field_simp [hdf_zt, hdfu]
    rw [h_alg, norm_mul, norm_mul]
    have h1 : ‖w - u‖ * ‖deriv (deriv f) (z t) / deriv f (z t)‖ ≤ 1 / 5 := by
      calc
        ‖w - u‖ * ‖deriv (deriv f) (z t) / deriv f (z t)‖
          ≤ (c₀ * ‖g_u‖) * (((16 / 15) * (1 + K)) / ‖g_u‖) :=
            mul_le_mul hw' hlog2 (norm_nonneg _) (by positivity)
        _ = c₀ * ((16 / 15) * (1 + K)) := by field_simp [hgu_ne]
        _ ≤ 1 / 5 := hc₀_bound
    have h2 : ‖γ t + 1‖ ≤ ‖γ t‖ + 1 := by
      simpa using norm_add_le (γ t) 1
    calc
      ‖w - u‖ * ‖deriv (deriv f) (z t) / deriv f (z t)‖ * ‖γ t + 1‖
        ≤ (1 / 5) * (‖γ t‖ + 1) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
      _ = (1 / 5) * ‖γ t‖ + 1 / 5 := by ring
  have h_gronwall : ‖γ 1‖ ≤ gronwallBound 0 (1 / 5) (1 / 5) (1 - 0) :=
    norm_le_gronwallBound_of_norm_deriv_right_le hγ_cont hγ_right hγ0 hγ'_bound 1
      ⟨by norm_num, le_rfl⟩
  have hexp : Real.exp (1 / 5) - 1 ≤ 1 / 4 := by
    have h1 : (-(1 / 5 : ℝ)) + 1 ≤ Real.exp (-(1 / 5 : ℝ)) := Real.add_one_le_exp _
    have h2 : (4 / 5 : ℝ) * Real.exp (1 / 5) ≤ Real.exp (-(1 / 5)) * Real.exp (1 / 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  have h_gb_eq : gronwallBound 0 (1 / 5) (1 / 5) (1 - 0) = Real.exp (1 / 5) - 1 := by
    have h_val := congr_fun
      (gronwallBound_of_K_ne_0 (δ := 0) (K := 1 / 5) (ε := 1 / 5) (by norm_num)) (1 - 0)
    rw [h_val]
    ring_nf
  have hγ1_eq : ‖1 - deriv f w / deriv f u‖ = ‖γ 1‖ := by
    have hz1 : z 1 = w := by
      dsimp [z]
      ring
    dsimp only [γ]
    rw [hz1, ← norm_neg]
    congr 1
    ring
  rw [hγ1_eq]
  exact h_gronwall.trans (h_gb_eq.le.trans hexp)

/-- Localized tight quantitative local-inverse existence and uniqueness under
`‖f w‖ ≤ b * ‖deriv f w‖` on a region `A` containing `ball u r_A` with `R + r_A ≤ ‖u‖`,
establishing `‖w_star - u‖ ≤ 2 * ‖f u / deriv f u‖ * ‖δ‖` as well as uniqueness on
`closedBall u ((1 / (8 * max 1 (6 * b / r_A))) * ‖f u / deriv f u‖)` for
`‖δ‖ ≤ min (1 / 16) (r_A / (96 * b))`. -/
theorem exists_local_inv_div_one_add_tight_bound_on
    {f : ℂ → ℂ} {b R r_A : ℝ} {A : Set ℂ} {u δ : ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hrA : 0 < r_A)
    (hbound : ∀ w ∈ A, R ≤ ‖w‖ → ‖f w‖ ≤ b * ‖deriv f w‖)
    (hu_norm : R + r_A ≤ ‖u‖) (hu_ball : ball u r_A ⊆ A)
    (hfu : f u ≠ 0) (hδ : ‖δ‖ ≤ min (1 / 16) (r_A / (96 * b))) :
    deriv f u ≠ 0 ∧
      ∃ w_star : ℂ, ‖w_star - u‖ ≤ 2 * ‖f u / deriv f u‖ * ‖δ‖ ∧
        f w_star = f u / (1 + δ) ∧
        ∀ w' ∈ closedBall u ((1 / (8 * max 1 (6 * b / r_A))) * ‖f u / deriv f u‖),
          f w' = f u / (1 + δ) → w' = w_star := by
  set g_u : ℂ := f u / deriv f u
  have hdfu : deriv f u ≠ 0 :=
    (deriv_ne_zero_and_log_second_deriv_bound_on hf hb hrA hbound hu_norm hu_ball hfu
      (mem_closedBall_self (by positivity))).1
  refine ⟨hdfu, ?_⟩
  let r_B : ℝ := 2 * ‖g_u‖ * ‖δ‖
  let r₀ : ℝ := (1 / (8 * max 1 (6 * b / r_A))) * ‖g_u‖
  let B : Set ℂ := closedBall u r_B
  let B₀ : Set ℂ := closedBall u r₀
  have hδ_16 : ‖δ‖ ≤ 1 / 16 := hδ.trans (min_le_left _ _)
  have hδ_half_c₀ : ‖δ‖ ≤ 1 / (16 * max 1 (6 * b / r_A)) := by
    rcases le_or_gt (6 * b / r_A) 1 with h_le | h_gt
    · rw [max_eq_left h_le, mul_one]
      exact hδ_16
    · rw [max_eq_right h_gt.le]
      have h_eq : 1 / (16 * (6 * b / r_A)) = r_A / (96 * b) := by
        field_simp [hb.ne', hrA.ne']; ring
      rw [h_eq]
      exact hδ.trans (min_le_right _ _)
  have hr_le : r_B ≤ r₀ := by
    dsimp [r_B, r₀]
    calc
      2 * ‖g_u‖ * ‖δ‖ ≤ 2 * ‖g_u‖ * (1 / (16 * max 1 (6 * b / r_A))) :=
        mul_le_mul_of_nonneg_left hδ_half_c₀ (by positivity)
      _ = (1 / (8 * max 1 (6 * b / r_A))) * ‖g_u‖ := by ring
  have hB_sub : B ⊆ B₀ := closedBall_subset_closedBall hr_le
  let T : ℂ → ℂ := fun w ↦ w - (f w - f u / (1 + δ)) / deriv f u
  have hT_diff : ∀ w : ℂ, DifferentiableAt ℂ T w := fun w ↦
    differentiableAt_id.sub (((hf w).sub (differentiableAt_const _)).div_const _)
  have hT_deriv_norm : ∀ w ∈ B₀, ‖deriv T w‖₊ ≤ (1 / 4 : NNReal) := by
    intro w hw
    have hd : HasDerivAt T (1 - deriv f w / deriv f u) w := by
      have hd_sub : HasDerivAt (fun ζ ↦ f ζ - f u / (1 + δ)) (deriv f w) w :=
        (hf w).hasDerivAt.sub_const _
      exact (hasDerivAt_id w).sub (hd_sub.div_const (deriv f u))
    rw [← NNReal.coe_le_coe, coe_nnNorm, hd.deriv]
    exact norm_one_sub_deriv_div_le_quarter_on hf hb hrA hbound hu_norm hu_ball hfu hw
  have hT_lip_B₀ : LipschitzOnWith (1 / 4 : NNReal) T B₀ :=
    (convex_closedBall u r₀).lipschitzOnWith_of_nnNorm_deriv_le
      (fun w _ ↦ hT_diff w) hT_deriv_norm
  have hT_lip_B : LipschitzOnWith (1 / 4 : NNReal) T B := hT_lip_B₀.mono hB_sub
  have h1δ_norm : 15 / 16 ≤ ‖1 + δ‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 + δ‖ + ‖1 - (1 + δ)‖ :=
      norm_le_norm_add_norm_sub' (1 : ℂ) (1 + δ)
    have hsub : (1 : ℂ) - (1 + δ) = -δ := by ring
    rw [norm_one, hsub, norm_neg] at htri
    linarith
  have h1δ_pos : 0 < ‖1 + δ‖ := by linarith
  have h1δ_ne : 1 + δ ≠ 0 := norm_ne_zero_iff.mp h1δ_pos.ne'
  have hTu_sub : ‖T u - u‖ ≤ (16 / 15) * ‖g_u‖ * ‖δ‖ := by
    have h_eq : T u - u = -g_u * (δ / (1 + δ)) := by
      simp only [T, g_u]
      field_simp [hdfu, h1δ_ne]
      ring
    rw [h_eq, norm_mul, norm_neg, norm_div (a := δ)]
    have h_div : ‖δ‖ / ‖1 + δ‖ ≤ (16 / 15) * ‖δ‖ := by
      rw [div_le_iff₀ h1δ_pos]
      nlinarith [norm_nonneg δ]
    calc
      ‖g_u‖ * (‖δ‖ / ‖1 + δ‖) ≤ ‖g_u‖ * ((16 / 15) * ‖δ‖) :=
        mul_le_mul_of_nonneg_left h_div (norm_nonneg g_u)
      _ = (16 / 15) * ‖g_u‖ * ‖δ‖ := by ring
  have hT_maps : MapsTo T B B := by
    intro w hw
    have hu_mem : u ∈ B := mem_closedBall_self (by positivity)
    have h_dist := hT_lip_B.dist_le_mul w hw u hu_mem
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    rw [dist_eq_norm, dist_eq_norm] at h_dist
    have h_coef : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by norm_num
    rw [h_coef] at h_dist
    have htri : ‖T w - u‖ ≤ ‖T w - T u‖ + ‖T u - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h_prod_nn : 0 ≤ ‖g_u‖ * ‖δ‖ := mul_nonneg (norm_nonneg g_u) (norm_nonneg δ)
    dsimp [r_B] at hw ⊢
    linarith
  have hB_comp : IsComplete B := isClosed_closedBall.isComplete
  have hu_mem : u ∈ B := mem_closedBall_self (by positivity)
  have hT_contr : ContractingWith (1 / 4 : NNReal) (hT_maps.restrict T B B) :=
    ⟨by norm_num, hT_maps.lipschitzOnWith_iff_restrict.mp hT_lip_B⟩
  obtain ⟨w_star, hw_mem, hw_fix, -⟩ :=
    hT_contr.exists_fixedPoint' hB_comp hT_maps hu_mem (edist_ne_top u (T u))
  have hfw_star : f w_star = f u / (1 + δ) := by
    have hfix : T w_star = w_star := hw_fix
    dsimp [T] at hfix
    have hzero : (f w_star - f u / (1 + δ)) / deriv f u = 0 := sub_eq_self.mp hfix
    rcases div_eq_zero_iff.mp hzero with hsub | h0
    · exact sub_eq_zero.mp hsub
    · exact absurd h0 hdfu
  rw [mem_closedBall, dist_eq_norm] at hw_mem
  refine ⟨w_star, hw_mem, hfw_star, ?_⟩
  intro w' hw' hfw'
  have hw_star_B₀ : w_star ∈ B₀ :=
    hB_sub (mem_closedBall.mpr (by simpa [dist_eq_norm] using hw_mem))
  have hTw' : T w' = w' := by simp [T, hfw']
  have hTw_star : T w_star = w_star := hw_fix
  have h_lip := hT_lip_B₀.dist_le_mul w' hw' w_star hw_star_B₀
  rw [hTw', hTw_star] at h_lip
  have h_coef : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by norm_num
  rw [h_coef] at h_lip
  have hd_zero : dist w' w_star = 0 := le_antisymm (by linarith) dist_nonneg
  exact dist_eq_zero.mp hd_zero

/-- Localized quantitative local-inverse existence, uniqueness, and `2 * b * ‖δ‖` error bound
under `‖f w‖ ≤ b * ‖deriv f w‖` on a region `A` containing `ball u r_A` with `R + r_A ≤ ‖u‖`. -/
theorem exists_local_inv_div_one_add_bound_on
    {f : ℂ → ℂ} {b R r_A : ℝ} {A : Set ℂ} {u δ : ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hrA : 0 < r_A)
    (hbound : ∀ w ∈ A, R ≤ ‖w‖ → ‖f w‖ ≤ b * ‖deriv f w‖)
    (hu_norm : R + r_A ≤ ‖u‖) (hu_ball : ball u r_A ⊆ A)
    (hfu : f u ≠ 0) (hδ : ‖δ‖ ≤ min (1 / 16) (r_A / (96 * b))) :
    deriv f u ≠ 0 ∧
      ∃ w_star : ℂ, ‖w_star - u‖ ≤ 2 * b * ‖δ‖ ∧
        f w_star = f u / (1 + δ) ∧
        ∀ w' ∈ closedBall u (2 * ‖f u / deriv f u‖ * ‖δ‖),
          f w' = f u / (1 + δ) → w' = w_star := by
  obtain ⟨hdfu, w_star, hw_tight, hfw_star, huniq⟩ :=
    exists_local_inv_div_one_add_tight_bound_on hf hb hrA hbound hu_norm hu_ball hfu hδ
  have hgu_le_b : ‖f u / deriv f u‖ ≤ b :=
    (differentiableAt_div_deriv_and_norm_le hf hb hbound hfu
      (hu_ball (mem_ball_self hrA)) (by linarith)).2
  have hw_bound : ‖w_star - u‖ ≤ 2 * b * ‖δ‖ := by
    calc
      ‖w_star - u‖ ≤ 2 * ‖f u / deriv f u‖ * ‖δ‖ := hw_tight
      _ ≤ 2 * b * ‖δ‖ := by nlinarith [norm_nonneg δ]
  refine ⟨hdfu, w_star, hw_bound, hfw_star, ?_⟩
  intro w' hw' hfw'
  have hδ_half_c₀ : ‖δ‖ ≤ 1 / (16 * max 1 (6 * b / r_A)) := by
    rcases le_or_gt (6 * b / r_A) 1 with h_le | h_gt
    · rw [max_eq_left h_le, mul_one]; exact hδ.trans (min_le_left _ _)
    · rw [max_eq_right h_gt.le, show 1 / (16 * (6 * b / r_A)) = r_A / (96 * b) by
        field_simp [hb.ne', hrA.ne']; ring]
      exact hδ.trans (min_le_right _ _)
  have hr_sub : 2 * ‖f u / deriv f u‖ * ‖δ‖ ≤
      (1 / (8 * max 1 (6 * b / r_A))) * ‖f u / deriv f u‖ := by
    calc
      2 * ‖f u / deriv f u‖ * ‖δ‖
        ≤ 2 * ‖f u / deriv f u‖ * (1 / (16 * max 1 (6 * b / r_A))) :=
          mul_le_mul_of_nonneg_left hδ_half_c₀ (by positivity)
      _ = (1 / (8 * max 1 (6 * b / r_A))) * ‖f u / deriv f u‖ := by ring
  exact huniq w' (closedBall_subset_closedBall hr_sub hw') hfw'

/-- Localized pointwise quantitative bound for any map `g : ℂ → ℂ` acting as a left-inverse of
`f` on `closedBall u (2 * b * ‖δ‖)`, under `‖f w‖ ≤ b * ‖deriv f w‖` on `A`. -/
theorem local_inv_on_closedBall_sub_bound_on
    {f g : ℂ → ℂ} {b R r_A : ℝ} {A : Set ℂ} {u δ : ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hrA : 0 < r_A)
    (hbound : ∀ w ∈ A, R ≤ ‖w‖ → ‖f w‖ ≤ b * ‖deriv f w‖)
    (hu_norm : R + r_A ≤ ‖u‖) (hu_ball : ball u r_A ⊆ A)
    (hfu : f u ≠ 0) (hδ : ‖δ‖ ≤ min (1 / 16) (r_A / (96 * b)))
    (hg : ∀ z ∈ closedBall u (2 * b * ‖δ‖), g (f z) = z) :
    f (g (f u / (1 + δ))) = f u / (1 + δ) ∧ ‖g (f u / (1 + δ)) - u‖ ≤ 2 * b * ‖δ‖ := by
  obtain ⟨_, w_star, hw_norm, hfw_star, _⟩ :=
    exists_local_inv_div_one_add_bound_on hf hb hrA hbound hu_norm hu_ball hfu hδ
  have hw_mem : w_star ∈ closedBall u (2 * b * ‖δ‖) := by
    rwa [mem_closedBall, dist_eq_norm]
  have hgw : g (f u / (1 + δ)) = w_star := by
    rw [← hfw_star, hg w_star hw_mem]
  rw [hgw]
  exact ⟨hfw_star, hw_norm⟩

/-- Tight quantitative local-inverse existence and uniqueness under `‖f w‖ ≤ b * ‖deriv f w‖`,
establishing the local preimage bound `‖w_star - u‖ ≤ 2 * ‖f u / deriv f u‖ * ‖δ‖` as well as
uniqueness on `closedBall u ((1 / 8) * ‖f u / deriv f u‖)`. -/
theorem exists_local_inv_div_one_add_tight_bound
    {f : ℂ → ℂ} {b R : ℝ} {u δ : ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ w : ℂ, R ≤ ‖w‖ → ‖f w‖ ≤ b * ‖deriv f w‖)
    (hu_norm : 2 * R + 8 * b + 1 ≤ ‖u‖) (hfu : f u ≠ 0) (hδ : ‖δ‖ ≤ 1 / 16) :
    deriv f u ≠ 0 ∧
      ∃ w_star : ℂ, ‖w_star - u‖ ≤ 2 * ‖f u / deriv f u‖ * ‖δ‖ ∧
        f w_star = f u / (1 + δ) ∧
        ∀ w' ∈ closedBall u ((1 / 8) * ‖f u / deriv f u‖),
          f w' = f u / (1 + δ) → w' = w_star := by
  have hu6 : R + 6 * b ≤ ‖u‖ := by linarith
  have hball : ball u (6 * b) ⊆ {w : ℂ | R ≤ ‖w‖} := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw
    have htri : ‖u‖ ≤ ‖w‖ + ‖u - w‖ := norm_le_norm_add_norm_sub' u w
    rw [norm_sub_rev] at htri
    change R ≤ ‖w‖
    linarith
  have hmin : min (1 / 16) (6 * b / (96 * b)) = 1 / 16 := by
    rw [show 6 * b / (96 * b) = 1 / 16 by field_simp [hb.ne']; norm_num, min_self]
  have hmax : max 1 (6 * b / (6 * b)) = 1 := by
    rw [div_self (by positivity), max_self]
  simpa only [hmax, mul_one] using exists_local_inv_div_one_add_tight_bound_on
    (A := {w : ℂ | R ≤ ‖w‖}) hf hb (by positivity) (fun w hw _ ↦ hbound w hw)
    hu6 hball hfu (by rw [hmin]; exact hδ)

/-- Quantitative local-inverse existence, uniqueness, and `2 * b * ‖δ‖` error bound for an
entire function `f : ℂ → ℂ` satisfying `‖f w‖ ≤ b * ‖deriv f w‖` for `R ≤ ‖w‖`. -/
theorem exists_local_inv_div_one_add_bound
    {f : ℂ → ℂ} {b R : ℝ} {u δ : ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ w : ℂ, R ≤ ‖w‖ → ‖f w‖ ≤ b * ‖deriv f w‖)
    (hu_norm : 2 * R + 8 * b + 1 ≤ ‖u‖) (hfu : f u ≠ 0) (hδ : ‖δ‖ ≤ 1 / 16) :
    deriv f u ≠ 0 ∧
      ∃ w_star : ℂ, ‖w_star - u‖ ≤ 2 * b * ‖δ‖ ∧
        f w_star = f u / (1 + δ) ∧
        ∀ w' ∈ closedBall u (2 * ‖f u / deriv f u‖ * ‖δ‖),
          f w' = f u / (1 + δ) → w' = w_star := by
  have hu6 : R + 6 * b ≤ ‖u‖ := by linarith
  have hball : ball u (6 * b) ⊆ {w : ℂ | R ≤ ‖w‖} := fun w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw
    have htri : ‖u‖ ≤ ‖w‖ + ‖u - w‖ := norm_le_norm_add_norm_sub' u w
    rw [norm_sub_rev] at htri
    change R ≤ ‖w‖
    linarith
  have hmin : min (1 / 16) (6 * b / (96 * b)) = 1 / 16 := by
    rw [show 6 * b / (96 * b) = 1 / 16 by field_simp [hb.ne']; norm_num, min_self]
  exact exists_local_inv_div_one_add_bound_on (A := {w : ℂ | R ≤ ‖w‖})
    hf hb (by positivity) (fun w hw _ ↦ hbound w hw) hu6 hball hfu (by rw [hmin]; exact hδ)

/-- Pointwise quantitative bound for any map `g : ℂ → ℂ` acting as a left-inverse of `f` on
`closedBall u (2 * b * ‖δ‖)`, suitable when both `u` and `δ` vary along an asymptotic path. -/
theorem local_inv_on_closedBall_sub_bound
    {f g : ℂ → ℂ} {b R : ℝ} {u δ : ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ w : ℂ, R ≤ ‖w‖ → ‖f w‖ ≤ b * ‖deriv f w‖)
    (hu_norm : 2 * R + 8 * b + 1 ≤ ‖u‖) (hfu : f u ≠ 0) (hδ : ‖δ‖ ≤ 1 / 16)
    (hg : ∀ z ∈ closedBall u (2 * b * ‖δ‖), g (f z) = z) :
    f (g (f u / (1 + δ))) = f u / (1 + δ) ∧ ‖g (f u / (1 + δ)) - u‖ ≤ 2 * b * ‖δ‖ := by
  obtain ⟨_, w_star, hw_norm, hfw_star, _⟩ :=
    exists_local_inv_div_one_add_bound hf hb hR hbound hu_norm hfu hδ
  have hw_mem : w_star ∈ closedBall u (2 * b * ‖δ‖) := by
    rwa [mem_closedBall, dist_eq_norm]
  have hgw : g (f u / (1 + δ)) = w_star := by
    rw [← hfw_star, hg w_star hw_mem]
  rw [hgw]
  exact ⟨hfw_star, hw_norm⟩

/-- Local left-inverse branch error bound: if `g (f z) = z` near `u`, then for sufficiently
small `δ` we have `f (g (f u / (1 + δ))) = f u / (1 + δ)` and
`‖g (f u / (1 + δ)) - u‖ ≤ 2 * b * ‖δ‖`. -/
theorem local_inv_branch_sub_bound
    {f g : ℂ → ℂ} {b R : ℝ} {u : ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ w : ℂ, R ≤ ‖w‖ → ‖f w‖ ≤ b * ‖deriv f w‖)
    (hu_norm : 2 * R + 8 * b + 1 ≤ ‖u‖) (hfu : f u ≠ 0)
    (hg : ∀ᶠ z in 𝓝 u, g (f z) = z) :
    ∀ᶠ δ in 𝓝 (0 : ℂ),
      f (g (f u / (1 + δ))) = f u / (1 + δ) ∧ ‖g (f u / (1 + δ)) - u‖ ≤ 2 * b * ‖δ‖ := by
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp hg
  have h_small : ∀ᶠ δ in 𝓝 (0 : ℂ), ‖δ‖ ≤ 1 / 16 ∧ 2 * b * ‖δ‖ < ε := by
    have h1 : ∀ᶠ δ in 𝓝 (0 : ℂ), dist δ 0 < min (1 / 16) (ε / (2 * b)) :=
      Metric.ball_mem_nhds 0 (lt_min (by norm_num) (div_pos hε_pos (by positivity)))
    filter_upwards [h1] with δ hδ
    rw [dist_zero_right] at hδ
    refine ⟨(lt_of_lt_of_le hδ (min_le_left _ _)).le, ?_⟩
    have hlt : ‖δ‖ < ε / (2 * b) := lt_of_lt_of_le hδ (min_le_right _ _)
    rwa [lt_div_iff₀' (by positivity)] at hlt
  filter_upwards [h_small] with δ ⟨hδ_le, hδ_lt⟩
  apply local_inv_on_closedBall_sub_bound hf hb hR hbound hu_norm hfu hδ_le
  intro z hz
  rw [mem_closedBall] at hz
  exact hε (lt_of_le_of_lt hz hδ_lt)

/-- Continuous local right-inverse branch error bound: if `g (f u) = u`, `g` is continuous at
`f u`, and `f (g y) = y` near `f u`, then for sufficiently small `δ` we have
`f (g (f u / (1 + δ))) = f u / (1 + δ)` and `‖g (f u / (1 + δ)) - u‖ ≤ 2 * b * ‖δ‖`. -/
theorem local_right_inv_branch_sub_bound
    {f g : ℂ → ℂ} {b R : ℝ} {u : ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ w : ℂ, R ≤ ‖w‖ → ‖f w‖ ≤ b * ‖deriv f w‖)
    (hu_norm : 2 * R + 8 * b + 1 ≤ ‖u‖) (hfu : f u ≠ 0)
    (hgu : g (f u) = u) (hg_cont : ContinuousAt g (f u))
    (hg_right : ∀ᶠ y in 𝓝 (f u), f (g y) = y) :
    ∀ᶠ δ in 𝓝 (0 : ℂ),
      f (g (f u / (1 + δ))) = f u / (1 + δ) ∧ ‖g (f u / (1 + δ)) - u‖ ≤ 2 * b * ‖δ‖ := by
  have hdfu : deriv f u ≠ 0 :=
    (exists_local_inv_div_one_add_tight_bound hf hb hR hbound hu_norm hfu
      (by norm_num : ‖(0 : ℂ)‖ ≤ 1 / 16)).1
  have hr₀_pos : 0 < (1 / 8) * ‖f u / deriv f u‖ := by
    have hne : f u / deriv f u ≠ 0 := div_ne_zero hfu hdfu
    exact mul_pos (by norm_num) (norm_pos_iff.mpr hne)
  have h_tendsto_div : Tendsto (fun δ : ℂ ↦ f u / (1 + δ)) (𝓝 0) (𝓝 (f u)) := by
    have h_add : ContinuousAt (fun δ : ℂ ↦ 1 + δ) 0 :=
      continuousAt_const.add continuousAt_id
    have h_div : ContinuousAt (fun δ : ℂ ↦ f u / (1 + δ)) 0 :=
      continuousAt_const.div h_add (by norm_num)
    simpa using h_div.tendsto
  have h_tendsto_g : Tendsto (fun δ : ℂ ↦ g (f u / (1 + δ))) (𝓝 0) (𝓝 u) := by
    simpa only [hgu, Function.comp_def] using hg_cont.tendsto.comp h_tendsto_div
  have h_ev_in_ball : ∀ᶠ δ in 𝓝 (0 : ℂ),
      g (f u / (1 + δ)) ∈ closedBall u ((1 / 8) * ‖f u / deriv f u‖) :=
    h_tendsto_g.eventually (closedBall_mem_nhds u hr₀_pos)
  have h_ev_right : ∀ᶠ δ in 𝓝 (0 : ℂ), f (g (f u / (1 + δ))) = f u / (1 + δ) :=
    h_tendsto_div.eventually hg_right
  have h_ev_small : ∀ᶠ δ in 𝓝 (0 : ℂ), ‖δ‖ ≤ 1 / 16 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 16)] with δ hδ
    rw [mem_ball, dist_zero_right] at hδ
    exact hδ.le
  filter_upwards [h_ev_small, h_ev_in_ball, h_ev_right] with δ hδ h_in h_fg
  obtain ⟨_, w_star, hw_tight, _, huniq⟩ :=
    exists_local_inv_div_one_add_tight_bound hf hb hR hbound hu_norm hfu hδ
  have hg_eq : g (f u / (1 + δ)) = w_star := huniq _ h_in h_fg
  have hu_ge_R : R ≤ ‖u‖ := by linarith
  have hgu_le_b : ‖f u / deriv f u‖ ≤ b :=
    (differentiableAt_div_deriv_and_norm_le (A := {w : ℂ | R ≤ ‖w‖}) hf hb
      (fun w hw _ ↦ hbound w hw) hfu hu_ge_R hu_ge_R).2
  refine ⟨h_fg, ?_⟩
  rw [hg_eq]
  calc
    ‖w_star - u‖ ≤ 2 * ‖f u / deriv f u‖ * ‖δ‖ := hw_tight
    _ ≤ 2 * b * ‖δ‖ := by nlinarith [norm_nonneg δ]

end Papers.arxiv_2108_13519

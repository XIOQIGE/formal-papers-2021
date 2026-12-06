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

public import Papers.arxiv_2108_13519.ModifiedAbel
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Papers.arxiv_2108_13519.InfiniteComposition
import Papers.arxiv_2108_13519.LocalInverseAsymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The Asymptotic Abel Equation

This module formalizes the asymptotic theory of the logistic modified Abel function $F_\beta$ for
entire functions $f : \mathbb{C} \to \mathbb{C}$ satisfying the logarithmic-reciprocal bound
$|f(u)| \le b |f'(u)|$ at large modulus.

Starting from the quantitative local-inverse bound on disks of radius $\|\delta\| \le 1/16$, we
extend local preimage existence and linear error bounds to perturbations $\|\delta\| \le r$
with $r < 1$ by factoring $1 + \delta = (1 + \delta_{\mathrm{step}})^N$. For
$\mathrm{Re}(\beta) > 0$, we prove that $F_\beta$ is uniformly bounded on the half-plane
$\{s \in \mathbb{C} \mid \mathrm{Re}(\beta s) \le \frac{1}{2}\mathrm{Re}(\beta)\}$, deducing that
divergence $\|F_\beta(s)\| \to \infty$ forces $\mathrm{Re}(\beta s) > \frac{1}{2}\mathrm{Re}(\beta)$
and $\|e^{-\beta s}\| \le e^{-\mathrm{Re}(\beta)/2} < 1$. This yields the asymptotic Abel equation
$f^{-1}(F_\beta(s + 1)) - F_\beta(s) = O(e^{-\beta s})$ in both preimage and left-inverse branch
forms, together with the $n$-step iterated preimage relation
$f^{\circ -n}(F_\beta(s + n)) - F_\beta(s) = O(e^{-\beta s})$ and a concrete non-vacuity
instantiation on $f = \exp$ and $g = \log$ along the positive real ray. All results are proved
under standard Lean axioms.

## Main declarations

* `exists_local_inv_div_one_add_of_norm_le_lt_one`: quantitative local preimage existence and
  $O(\|\delta\|)$ error bound extended from $\|\delta\| \le 1/16$ to any $\|\delta\| \le r < 1$.
* `filter_preimage_and_inv_of_norm_le_lt_one`, `filter_inv_of_norm_le_sixteenth`: general
  filter-level preimage and left-inverse $O(\delta)$ lemmas for $y = f(u)/(1 + \delta)$.
* `logisticAbel_bounded_on_halfPlane_le`: uniform boundedness of `logisticAbel beta f` on
  `{s : ℂ | (beta * s).re ≤ (1 / 2) * beta.re}`.
* `logisticAbel_asymptotic_preimage_isBigO`, `logisticAbel_asymptotic_inv_isBigO`,
  `logisticAbel_exists_radius_asymptotic_inv_isBigO`: asymptotic Abel equation
  $f^{-1}(F_\beta(s + 1)) - F_\beta(s) = O(e^{-\beta s})$ in preimage and left-inverse forms.
* `logisticAbelIterError`, `logisticAbelIterError_isBigO`: $n$-step iterated preimage error
  $v_n(s) = g^{[n]}(F_\beta(s + n)) - F_\beta(s)$ and its $O(e^{-\beta s})$ bound.
* `logisticAbel_exp_real_ray_asymptotic_inv_isBigO`: concrete non-vacuity instantiation on
  `f = Complex.exp`, `g = Complex.log`, and `beta = 1` along `x → +∞` in `ℝ`.

## Source correspondence

* `main.tex`, Section 3, lines 266–302: Theorem 3.2 (asymptotic Abel
  equation, lines 266–290) and $n$-step iterated preimage series $v_n$ (lines 296–302).

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Metric Set Topology

namespace Papers.arxiv_2108_13519

/-! ### Quantitative Local Preimage Bound for `‖δ‖ ≤ r < 1` and Entire Coercivity -/

private lemma tendsto_norm_atTop_and_eventually_ne_zero_of_entire
    {α : Type*} {f : ℂ → ℂ} {u : α → ℂ} {l : Filter α}
    (hf : Differentiable ℂ f) (hfu : Tendsto (fun x ↦ ‖f (u x)‖) l atTop) :
    Tendsto (fun x ↦ ‖u x‖) l atTop ∧ ∀ᶠ x in l, f (u x) ≠ 0 := by
  refine ⟨tendsto_atTop.mpr fun M ↦ ?_, ?_⟩
  · obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    filter_upwards [hfu.eventually_gt_atTop B] with x hx
    by_contra hle
    push Not at hle
    have hmem : u x ∈ closedBall (0 : ℂ) M := by
      simpa [mem_closedBall, dist_zero_right] using hle.le
    exact (hB (u x) hmem).not_gt hx
  · filter_upwards [hfu.eventually_gt_atTop 0] with x hx
    exact norm_pos_iff.mp hx

private lemma iter_local_inv_step
    {f : ℂ → ℂ} {b R : ℝ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ w : ℂ, R ≤ ‖w‖ → ‖f w‖ ≤ b * ‖deriv f w‖)
    {N : ℕ} {u δ_step : ℂ}
    (hu_norm : 2 * R + 8 * b + 1 + 2 * b * (N : ℝ) ≤ ‖u‖)
    (hfu : f u ≠ 0) (hδ_step : ‖δ_step‖ ≤ 1 / 16) :
    ∀ k ≤ N, ∃ w_k : ℂ,
      f w_k = f u / (1 + δ_step) ^ k ∧
      ‖w_k - u‖ ≤ (k : ℝ) * (2 * b * ‖δ_step‖) := by
  intro k hk
  induction k with
  | zero =>
    exact ⟨u, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨w_k, hfw_k, hdist_k⟩ := ih (Nat.le_of_succ_le hk)
    have h1δ_pos : 0 < ‖1 + δ_step‖ := by
      have htri : ‖(1 : ℂ)‖ ≤ ‖1 + δ_step‖ + ‖1 - (1 + δ_step)‖ :=
        norm_le_norm_add_norm_sub' (1 : ℂ) (1 + δ_step)
      have hsub : (1 : ℂ) - (1 + δ_step) = -δ_step := by ring
      rw [norm_one, hsub, norm_neg] at htri
      linarith
    have h1δ_ne : 1 + δ_step ≠ 0 := norm_ne_zero_iff.mp h1δ_pos.ne'
    have hfw_ne : f w_k ≠ 0 := by
      rw [hfw_k]
      exact div_ne_zero hfu (pow_ne_zero k h1δ_ne)
    have hwk_norm : 2 * R + 8 * b + 1 ≤ ‖w_k‖ := by
      have htri : ‖u‖ ≤ ‖w_k‖ + ‖u - w_k‖ := norm_le_norm_add_norm_sub' u w_k
      rw [norm_sub_rev] at htri
      have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_succ_le hk)
      have hstep_le_one : ‖δ_step‖ ≤ 1 := by linarith
      have hdist_le : (k : ℝ) * (2 * b * ‖δ_step‖) ≤ 2 * b * (N : ℝ) := by
        calc (k : ℝ) * (2 * b * ‖δ_step‖)
          _ ≤ (N : ℝ) * (2 * b * 1) := by
            refine mul_le_mul hk_le ?_ (by positivity) (by positivity)
            nlinarith
          _ = 2 * b * (N : ℝ) := by ring
      linarith
    obtain ⟨_, w_next, hw_next_dist, hfw_next, _⟩ :=
      exists_local_inv_div_one_add_bound hf hb hR hbound hwk_norm hfw_ne hδ_step
    refine ⟨w_next, ?_, ?_⟩
    · rw [hfw_next, hfw_k, div_div, pow_succ]
    · calc ‖w_next - u‖
        _ ≤ ‖w_next - w_k‖ + ‖w_k - u‖ := norm_sub_le_norm_sub_add_norm_sub w_next w_k u
        _ ≤ 2 * b * ‖δ_step‖ + (k : ℝ) * (2 * b * ‖δ_step‖) := add_le_add hw_next_dist hdist_k
        _ = ((k + 1 : ℕ) : ℝ) * (2 * b * ‖δ_step‖) := by push_cast; ring

/-- Quantitative local preimage existence and linear error bound for perturbations `‖δ‖ ≤ r` with
`r < 1`: for any entire function `f` satisfying `‖f w‖ ≤ b * ‖deriv f w‖` at modulus `≥ R`, there
exist `C > 0` and `M > 0` such that whenever `M ≤ ‖u‖`, `f u ≠ 0`, and `‖δ‖ ≤ r`, the value
`f u / (1 + δ)` admits a preimage `w_star` within distance `C * ‖δ‖` of `u`. -/
theorem exists_local_inv_div_one_add_of_norm_le_lt_one
    {f : ℂ → ℂ} {b R r : ℝ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ w : ℂ, R ≤ ‖w‖ → ‖f w‖ ≤ b * ‖deriv f w‖)
    (hr : r < 1) :
    ∃ C > 0, ∃ M > 0, ∀ {u δ : ℂ}, M ≤ ‖u‖ → f u ≠ 0 → ‖δ‖ ≤ r →
      ∃ w_star : ℂ, f w_star = f u / (1 + δ) ∧ ‖w_star - u‖ ≤ C * ‖δ‖ := by
  let r' : ℝ := max r 0
  have hr'_nonneg : 0 ≤ r' := le_max_right r 0
  have hr'_lt : r' < 1 := max_lt hr zero_lt_one
  have h1r'_pos : 0 < 1 - r' := sub_pos.mpr hr'_lt
  let K_r : ℝ := r' * (1 - r')⁻¹ / 2 + 1
  have hKr_pos : 0 < K_r := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (32 * (K_r * r'))
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N₀)
  let C : ℝ := 4 * b * K_r
  let M : ℝ := 2 * R + 8 * b + 1 + 2 * b * (N : ℝ)
  refine ⟨C, by positivity, M, by positivity, ?_⟩
  intro u δ hu hfu hδ
  have hδ_r' : ‖δ‖ ≤ r' := hδ.trans (le_max_left r 0)
  have hδ_lt_one : ‖δ‖ < 1 := lt_of_le_of_lt hδ_r' hr'_lt
  have h1δ_pos : 0 < ‖1 + δ‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 + δ‖ + ‖1 - (1 + δ)‖ :=
      norm_le_norm_add_norm_sub' (1 : ℂ) (1 + δ)
    have hsub : (1 : ℂ) - (1 + δ) = -δ := by ring
    rw [norm_one, hsub, norm_neg] at htri
    linarith
  have h1δ_ne : 1 + δ ≠ 0 := norm_ne_zero_iff.mp h1δ_pos.ne'
  let L : ℂ := Complex.log (1 + δ)
  have hexp_L : Complex.exp L = 1 + δ := Complex.exp_log h1δ_ne
  have hL_norm : ‖L‖ ≤ K_r * ‖δ‖ := by
    have hlog := Complex.norm_log_one_add_le hδ_lt_one
    have hinv_le : (1 - ‖δ‖)⁻¹ ≤ (1 - r')⁻¹ :=
      inv_anti₀ h1r'_pos (sub_le_sub_left hδ_r' 1)
    have hsq : ‖δ‖ ^ 2 * (1 - ‖δ‖)⁻¹ / 2 ≤ (r' * (1 - r')⁻¹ / 2) * ‖δ‖ := by
      have h1 : ‖δ‖ * (1 - ‖δ‖)⁻¹ ≤ r' * (1 - r')⁻¹ :=
        mul_le_mul hδ_r' hinv_le (inv_nonneg.mpr (sub_pos.mpr hδ_lt_one).le) hr'_nonneg
      calc ‖δ‖ ^ 2 * (1 - ‖δ‖)⁻¹ / 2
        _ = (‖δ‖ * (1 - ‖δ‖)⁻¹) * ‖δ‖ / 2 := by ring
        _ ≤ (r' * (1 - r')⁻¹) * ‖δ‖ / 2 := by
          nlinarith [norm_nonneg δ]
        _ = (r' * (1 - r')⁻¹ / 2) * ‖δ‖ := by ring
    calc ‖L‖
      _ ≤ ‖δ‖ ^ 2 * (1 - ‖δ‖)⁻¹ / 2 + ‖δ‖ := hlog
      _ ≤ (r' * (1 - r')⁻¹ / 2) * ‖δ‖ + ‖δ‖ := add_le_add hsq le_rfl
      _ = K_r * ‖δ‖ := by ring
  let z_step : ℂ := L / (N : ℂ)
  have hz_step_norm : ‖z_step‖ ≤ (K_r / (N : ℝ)) * ‖δ‖ := by
    rw [norm_div, Complex.norm_natCast]
    calc ‖L‖ / (N : ℝ)
      _ ≤ (K_r * ‖δ‖) / (N : ℝ) := div_le_div_of_nonneg_right hL_norm hN_pos.le
      _ = (K_r / (N : ℝ)) * ‖δ‖ := by ring
  have hz_step_small : ‖z_step‖ ≤ 1 / 32 := by
    have hN_gt : 32 * (K_r * r') < (N : ℝ) :=
      lt_trans hN₀ (by exact_mod_cast Nat.lt_succ_self N₀)
    have h1 : (K_r / (N : ℝ)) * ‖δ‖ ≤ (K_r * r') / (N : ℝ) := by
      calc (K_r / (N : ℝ)) * ‖δ‖
        _ ≤ (K_r / (N : ℝ)) * r' := mul_le_mul_of_nonneg_left hδ_r' (by positivity)
        _ = (K_r * r') / (N : ℝ) := by ring
    have h2 : (K_r * r') / (N : ℝ) ≤ 1 / 32 := by rw [div_le_iff₀ hN_pos]; linarith
    exact hz_step_norm.trans (h1.trans h2)
  let δ_step : ℂ := Complex.exp z_step - 1
  have hδ_step_le_two : ‖δ_step‖ ≤ 2 * ‖z_step‖ :=
    Complex.norm_exp_sub_one_le (hz_step_small.trans (by norm_num))
  have hδ_step_16 : ‖δ_step‖ ≤ 1 / 16 := by linarith
  have hpow_eq : (1 + δ_step) ^ N = 1 + δ := by
    have h1 : 1 + δ_step = Complex.exp z_step := by simp [δ_step]
    rw [h1, ← Complex.exp_nat_mul, mul_div_cancel₀ L hN_ne, hexp_L]
  obtain ⟨w_star, hfw_star, hw_dist⟩ :=
    iter_local_inv_step hf hb hR hbound hu hfu hδ_step_16 N le_rfl
  rw [hpow_eq] at hfw_star
  refine ⟨w_star, hfw_star, ?_⟩
  calc ‖w_star - u‖
    _ ≤ (N : ℝ) * (2 * b * ‖δ_step‖) := hw_dist
    _ ≤ (N : ℝ) * (2 * b * (2 * ((K_r / (N : ℝ)) * ‖δ‖))) := by
      have hstep_bound : ‖δ_step‖ ≤ 2 * ((K_r / (N : ℝ)) * ‖δ‖) :=
        hδ_step_le_two.trans (mul_le_mul_of_nonneg_left hz_step_norm (by norm_num))
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hstep_bound (by positivity)) hN_pos.le
    _ = C * ‖δ‖ := by dsimp [C]; field_simp [hN_pos.ne']; ring

/-- Uniform filter-level local preimage and left-inverse `O(δ)` lemma for perturbations
`‖δ x‖ ≤ r` with `r < 1`, assuming `y x = f (u x) / (1 + δ x)` and `‖f (u x)‖ → +∞`. -/
theorem filter_preimage_and_inv_of_norm_le_lt_one
    {f : ℂ → ℂ} {b R r : ℝ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ w : ℂ, R ≤ ‖w‖ → ‖f w‖ ≤ b * ‖deriv f w‖)
    (hr : r < 1) :
    ∃ C > 0, ∀ {α : Type*} {l : Filter α} {u y δ : α → ℂ},
      (∀ᶠ x in l, y x = f (u x) / (1 + δ x)) →
      Tendsto (fun x ↦ ‖f (u x)‖) l atTop →
      (∀ᶠ x in l, ‖δ x‖ ≤ r) →
      (∃ w : α → ℂ, (∀ᶠ x in l, f (w x) = y x) ∧ (fun x ↦ w x - u x) =O[l] δ) ∧
      (∀ {g : ℂ → ℂ},
        (∀ᶠ x in l, ∀ z ∈ closedBall (u x) (C * ‖δ x‖), g (f z) = z) →
        (∀ᶠ x in l, f (g (y x)) = y x) ∧ (fun x ↦ g (y x) - u x) =O[l] δ) := by
  obtain ⟨C, hC_pos, M, _, hinv⟩ :=
    exists_local_inv_div_one_add_of_norm_le_lt_one hf hb hR hbound hr
  refine ⟨C, hC_pos, ?_⟩
  intro α l u y δ hy hfu hδ
  obtain ⟨hu_inf, hf_ne⟩ := tendsto_norm_atTop_and_eventually_ne_zero_of_entire hf hfu
  classical
  let P : α → Prop := fun x ↦ M ≤ ‖u x‖ ∧ f (u x) ≠ 0 ∧ ‖δ x‖ ≤ r
  let w : α → ℂ := fun x ↦ if hx : P x then (hinv hx.1 hx.2.1 hx.2.2).choose else u x
  have hP_ev : ∀ᶠ x in l, P x := by
    filter_upwards [hu_inf.eventually_ge_atTop M, hf_ne, hδ] with x hM hne hδx
    exact ⟨hM, hne, hδx⟩
  have hw_ev : ∀ᶠ x in l, f (w x) = y x ∧ ‖w x - u x‖ ≤ C * ‖δ x‖ := by
    filter_upwards [hP_ev, hy] with x hx hyx
    have hspec := (hinv hx.1 hx.2.1 hx.2.2).choose_spec
    simp only [w, hx, ↓reduceDIte, hyx]
    exact hspec
  refine ⟨⟨w, hw_ev.mono fun _ h ↦ h.1, isBigO_iff.mpr ⟨C, hw_ev.mono fun _ h ↦ h.2⟩⟩, ?_⟩
  intro g hg
  have hg_ev : ∀ᶠ x in l, f (g (y x)) = y x ∧ ‖g (y x) - u x‖ ≤ C * ‖δ x‖ := by
    filter_upwards [hw_ev, hg] with x ⟨hfw, hw_dist⟩ hgx
    have hw_mem : w x ∈ closedBall (u x) (C * ‖δ x‖) := by rwa [mem_closedBall, dist_eq_norm]
    have hgw : g (y x) = w x := by rw [← hfw, hgx (w x) hw_mem]
    rw [hgw]
    exact ⟨hfw, hw_dist⟩
  exact ⟨hg_ev.mono fun _ h ↦ h.1, isBigO_iff.mpr ⟨C, hg_ev.mono fun _ h ↦ h.2⟩⟩

/-- Quantitative filter-level left-inverse `O(δ)` bound with explicit `2 * b` radius when
`‖δ x‖ ≤ 1 / 16` eventually and `y x = f (u x) / (1 + δ x)`. -/
theorem filter_inv_of_norm_le_sixteenth
    {α : Type*} {f g : ℂ → ℂ} {b R : ℝ} {l : Filter α} {u y δ : α → ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ w : ℂ, R ≤ ‖w‖ → ‖f w‖ ≤ b * ‖deriv f w‖)
    (hy : ∀ᶠ x in l, y x = f (u x) / (1 + δ x))
    (hfu : Tendsto (fun x ↦ ‖f (u x)‖) l atTop)
    (hδ : ∀ᶠ x in l, ‖δ x‖ ≤ 1 / 16)
    (hg : ∀ᶠ x in l, ∀ z ∈ closedBall (u x) (2 * b * ‖δ x‖), g (f z) = z) :
    (∀ᶠ x in l, f (g (y x)) = y x) ∧ (fun x ↦ g (y x) - u x) =O[l] δ := by
  obtain ⟨hu_inf, hf_ne⟩ := tendsto_norm_atTop_and_eventually_ne_zero_of_entire hf hfu
  have hboth : ∀ᶠ x in l, f (g (y x)) = y x ∧ ‖g (y x) - u x‖ ≤ 2 * b * ‖δ x‖ := by
    filter_upwards [hy, hu_inf.eventually_ge_atTop (2 * R + 8 * b + 1), hf_ne, hδ, hg] with
      x hyx hu_norm hne hδx hgx
    rw [hyx]
    exact local_inv_on_closedBall_sub_bound hf hb hR hbound hu_norm hne hδx hgx
  exact ⟨hboth.mono fun _ h ↦ h.1, isBigO_iff.mpr ⟨2 * b, hboth.mono fun _ h ↦ h.2⟩⟩

/-! ### Boundedness on Left Half-Planes and the Asymptotic Abel Equation -/

private lemma finite_omegaCompParam_bounded
    {S : Set ℂ} {H : ℕ → ℂ → ℂ → ℂ}
    (hstep : ∀ j, ∀ R ≥ 0, ∃ R' ≥ 0, ∀ s ∈ S, ∀ z : ℂ, ‖z‖ ≤ R → ‖H j s z‖ ≤ R') :
    ∀ n : ℕ, ∃ B ≥ 0, ∀ s ∈ S, ‖omegaCompParam H n s 0‖ ≤ B := by
  intro n
  induction n generalizing H with
  | zero =>
    exact ⟨0, le_rfl, fun s _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨B₁, hB₁_nn, hB₁⟩ := ih (fun j ↦ hstep (j + 1))
    obtain ⟨B₂, hB₂_nn, hB₂⟩ := hstep 0 B₁ hB₁_nn
    refine ⟨B₂, hB₂_nn, fun s hs ↦ ?_⟩
    rw [omegaCompParam_succ]
    exact hB₂ s hs _ (hB₁ s hs)

/-- For `0 < beta.re` and any entire function `f`, `logisticAbel beta f` is uniformly bounded on
the closed half-plane `{s : ℂ | (beta * s).re ≤ (1 / 2) * beta.re}`. -/
theorem logisticAbel_bounded_on_halfPlane_le
    {beta : ℂ} {f : ℂ → ℂ} (hbeta : 0 < beta.re) (hf : Differentiable ℂ f) :
    ∃ B : ℝ, ∀ s : ℂ, (beta * s).re ≤ (1 / 2) * beta.re → ‖logisticAbel beta f s‖ ≤ B := by
  let S : Set ℂ := {s : ℂ | (beta * s).re ≤ (1 / 2) * beta.re}
  let c : ℝ := (1 / 2) * beta.re
  have hc_pos : 0 < c := by positivity
  have hexp_lt_one : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc_pos)
  have h1_sub_pos : 0 < 1 - Real.exp (-c) := sub_pos.mpr hexp_lt_one
  let q : ℝ := Real.exp (-beta.re)
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt_one : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hbeta)
  let w_bound : ℕ → ℝ := fun j ↦ (1 - Real.exp (-c))⁻¹ * Real.exp (-c) * q ^ j
  have hw_sum : Summable w_bound :=
    (summable_geometric_of_lt_one hq_nn hq_lt_one).mul_left _
  have hw_le : ∀ j : ℕ, ∀ s ∈ S,
      Complex.exp (-beta * (s - (j + 1 : ℕ))) + 1 ≠ 0 ∧
        ‖logisticWeight beta (s - (j + 1 : ℕ))‖ ≤ w_bound j := by
    intro j s hs
    have hs_re : (beta * s).re ≤ c := hs
    let w : ℂ := -beta * (s - (j + 1 : ℕ))
    have hw_re : w.re = ((j : ℝ) + 1) * beta.re - (beta * s).re := by
      have halg : -beta * (s - ((j + 1 : ℕ) : ℂ)) =
          ((j : ℝ) + 1 : ℝ) * beta - beta * s := by push_cast; ring
      change (-beta * (s - ((j + 1 : ℕ) : ℂ))).re = _
      rw [halg]
      simp [Complex.sub_re]
    have hw_ge : c + (j : ℝ) * beta.re ≤ w.re := by
      dsimp [c] at hs_re ⊢
      linarith
    have hw_ge_c : c ≤ w.re := by
      have hj_nn : 0 ≤ (j : ℝ) * beta.re := by positivity
      linarith
    have hexp_neg_le : Real.exp (-w.re) ≤ Real.exp (-c) :=
      Real.exp_le_exp.mpr (neg_le_neg hw_ge_c)
    have hden_lower : Real.exp w.re * (1 - Real.exp (-c)) ≤ ‖Complex.exp w + 1‖ := by
      have htri : ‖Complex.exp w‖ ≤ ‖Complex.exp w + 1‖ + 1 := by
        simpa using norm_sub_le (Complex.exp w + 1) 1
      rw [Complex.norm_exp] at htri
      have hprod : Real.exp w.re * (1 - Real.exp (-w.re)) = Real.exp w.re - 1 := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hmono : Real.exp w.re * (1 - Real.exp (-c)) ≤
          Real.exp w.re * (1 - Real.exp (-w.re)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left hexp_neg_le 1) (Real.exp_pos _).le
      linarith
    have hden_pos : 0 < Real.exp w.re * (1 - Real.exp (-c)) :=
      mul_pos (Real.exp_pos _) h1_sub_pos
    have hden_ne : Complex.exp w + 1 ≠ 0 :=
      norm_ne_zero_iff.mp (lt_of_lt_of_le hden_pos hden_lower).ne'
    refine ⟨hden_ne, ?_⟩
    rw [logisticWeight_apply, norm_div, norm_one]
    have hexp_q : Real.exp (-w.re) ≤ Real.exp (-c) * q ^ j := by
      have hneg : -w.re ≤ -c + (j : ℕ) * (-beta.re) := by linarith
      calc Real.exp (-w.re)
        _ ≤ Real.exp (-c + (j : ℕ) * (-beta.re)) := Real.exp_le_exp.mpr hneg
        _ = Real.exp (-c) * Real.exp ((j : ℕ) * (-beta.re)) := Real.exp_add _ _
        _ = Real.exp (-c) * q ^ j := by rw [Real.exp_nat_mul]
    calc 1 / ‖Complex.exp w + 1‖
      _ ≤ 1 / (Real.exp w.re * (1 - Real.exp (-c))) :=
        one_div_le_one_div_of_le hden_pos hden_lower
      _ = (1 - Real.exp (-c))⁻¹ * Real.exp (-w.re) := by
        rw [Real.exp_neg w.re]
        field_simp [h1_sub_pos.ne', (Real.exp_pos w.re).ne']
      _ ≤ (1 - Real.exp (-c))⁻¹ * (Real.exp (-c) * q ^ j) :=
        mul_le_mul_of_nonneg_left hexp_q (inv_nonneg.mpr h1_sub_pos.le)
      _ = w_bound j := by ring
  have hH_diff : ∀ j, DifferentiableOn ℂ
      (fun p : ℂ × ℂ ↦ abelTerm (logisticWeight beta) f j p.1 p.2) (S ×ˢ Set.univ) := by
    intro j
    simp_rw [abelTerm_apply]
    have hgj : DifferentiableOn ℂ (fun s : ℂ ↦ logisticWeight beta (s - (j + 1 : ℕ))) S := by
      have heq : (fun s : ℂ ↦ logisticWeight beta (s - (j + 1 : ℕ))) =
          fun s : ℂ ↦ (Complex.exp (-beta * (s - (j + 1 : ℕ))) + 1)⁻¹ := by
        ext s; simp [logisticWeight_apply]
      rw [heq]
      intro s hs
      have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.exp (-beta * (z - (j + 1 : ℕ))) + 1) s :=
        ((Complex.differentiable_exp.comp
          ((differentiable_id.sub_const ((j + 1 : ℕ) : ℂ)).const_mul (-beta))).add_const 1) s
      exact (h1.inv (hw_le j s hs).1).differentiableWithinAt
    exact (hgj.comp (differentiableOn_fst (s := S ×ˢ Set.univ)) fun _ hp ↦ (mem_prod.mp hp).1).mul
      (hf.comp differentiable_snd).differentiableOn
  have hH_sum : ∀ N ⊆ (Set.univ : Set ℂ), IsCompact N →
      ∃ M : ℕ → ℝ, Summable M ∧ ∀ j, ∀ s ∈ S, ∀ z ∈ N,
        ‖abelTerm (logisticWeight beta) f j s z - 0‖ ≤ M j := by
    intro N _ hN_comp
    obtain ⟨Cf, hCf⟩ := hN_comp.exists_bound_of_continuousOn hf.continuous.continuousOn
    let Cf' : ℝ := max Cf 0
    refine ⟨fun j ↦ w_bound j * Cf', hw_sum.mul_right Cf', ?_⟩
    intro j s hs z hz
    have hwb_nn : 0 ≤ w_bound j := (norm_nonneg _).trans (hw_le j s hs).2
    rw [sub_zero, abelTerm_apply, norm_mul]
    exact mul_le_mul (hw_le j s hs).2 ((hCf z hz).trans (le_max_left Cf 0))
      (norm_nonneg _) hwb_nn
  have hH_rel : ∀ j, ∀ K ⊆ (Set.univ : Set ℂ), IsCompact K →
      ∃ K' ⊆ (Set.univ : Set ℂ), IsCompact K' ∧
        ∀ s ∈ S, ∀ w ∈ K, abelTerm (logisticWeight beta) f j s w ∈ K' := by
    intro j K _ hK_comp
    obtain ⟨Cf, hCf⟩ := hK_comp.exists_bound_of_continuousOn hf.continuous.continuousOn
    let R_j : ℝ := w_bound j * max Cf 0
    refine ⟨closedBall 0 R_j, subset_univ _, isCompact_closedBall 0 R_j, ?_⟩
    intro s hs z hz
    rw [mem_closedBall, dist_zero_right, abelTerm_apply, norm_mul]
    have hwb_nn : 0 ≤ w_bound j := (norm_nonneg _).trans (hw_le j s hs).2
    exact mul_le_mul (hw_le j s hs).2 ((hCf z hz).trans (le_max_left Cf 0))
      (norm_nonneg _) hwb_nn
  obtain ⟨hunif, _, _⟩ := infiniteComposition_tendstoUniformlyOn_of_relCompact
    isOpen_univ (mem_univ (0 : ℂ)) hH_diff (fun _ ↦ mapsTo_univ _ _) hH_sum hH_rel
  have hunif_zero := hunif {0} (subset_univ _) isCompact_singleton
  rw [Metric.tendstoUniformlyOn_iff] at hunif_zero
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hunif_zero 1 zero_lt_one)
  have hstep_bdd : ∀ j, ∀ R ≥ 0, ∃ R' ≥ 0, ∀ s ∈ S, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖abelTerm (logisticWeight beta) f j s z‖ ≤ R' := by
    intro j R _
    obtain ⟨Cf, hCf⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    let R' : ℝ := w_bound j * max Cf 0
    have hwb_nn : 0 ≤ w_bound j := by positivity
    refine ⟨R', mul_nonneg hwb_nn (le_max_right Cf 0), ?_⟩
    intro s hs z hz
    rw [abelTerm_apply, norm_mul]
    have hz_mem : z ∈ closedBall (0 : ℂ) R := by simpa [mem_closedBall, dist_zero_right] using hz
    exact mul_le_mul (hw_le j s hs).2 ((hCf z hz_mem).trans (le_max_left Cf 0))
      (norm_nonneg _) hwb_nn
  obtain ⟨B₀, _, hB₀⟩ := finite_omegaCompParam_bounded hstep_bdd n₀
  refine ⟨B₀ + 1, fun s hs ↦ ?_⟩
  have hdist : dist (logisticAbel beta f s)
      (omegaCompParam (abelTerm (logisticWeight beta) f) n₀ s 0) < 1 := by
    simpa [logisticAbel_def, modifiedAbel_def] using
      hn₀ n₀ le_rfl (s, 0) ⟨hs, mem_singleton 0⟩
  have htri : ‖logisticAbel beta f s‖ ≤
      ‖omegaCompParam (abelTerm (logisticWeight beta) f) n₀ s 0‖ +
        dist (logisticAbel beta f s)
          (omegaCompParam (abelTerm (logisticWeight beta) f) n₀ s 0) := by
    rw [dist_eq_norm]
    linarith [norm_sub_rev (omegaCompParam (abelTerm (logisticWeight beta) f) n₀ s 0)
      (logisticAbel beta f s),
      norm_le_norm_add_norm_sub' (logisticAbel beta f s)
        (omegaCompParam (abelTerm (logisticWeight beta) f) n₀ s 0)]
  linarith [hB₀ s hs]

/-- Along any filter where `‖logisticAbel beta f s‖ → +∞` with `0 < beta.re` and entire `f`, we
eventually have `(1 / 2) * beta.re < (beta * s).re`. -/
theorem logisticAbel_eventually_re_gt_of_tendsto_norm_atTop
    {beta : ℂ} {f : ℂ → ℂ} {l : Filter ℂ}
    (hbeta : 0 < beta.re) (hf : Differentiable ℂ f)
    (hF : Tendsto (fun s ↦ ‖logisticAbel beta f s‖) l atTop) :
    ∀ᶠ s in l, (1 / 2) * beta.re < (beta * s).re := by
  obtain ⟨B, hB⟩ := logisticAbel_bounded_on_halfPlane_le hbeta hf
  filter_upwards [hF.eventually_gt_atTop B] with s hs
  by_contra hle
  push Not at hle
  exact (hB s hle).not_gt hs

/-- Asymptotic Abel equation in preimage form: for an entire function `f` satisfying
`‖f u‖ ≤ b * ‖deriv f u‖` at large modulus and `0 < beta.re`, along any filter `l` where
`s + 1 ∈ logisticAbelDomain beta` eventually and `‖f (logisticAbel beta f s)‖ → +∞`, both
`‖logisticAbel beta f s‖ → +∞` and `0 < (beta * s).re` hold automatically and there exists a
preimage family `w : ℂ → ℂ` with `f (w s) = logisticAbel beta f (s + 1)` eventually and
`w s - logisticAbel beta f s = O(exp (-beta * s))`. -/
theorem logisticAbel_asymptotic_preimage_isBigO
    {beta : ℂ} {f : ℂ → ℂ} {b R : ℝ} {l : Filter ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ u : ℂ, R ≤ ‖u‖ → ‖f u‖ ≤ b * ‖deriv f u‖)
    (hbeta : 0 < beta.re)
    (hdom : ∀ᶠ s in l, s + 1 ∈ logisticAbelDomain beta)
    (hfF : Tendsto (fun s ↦ ‖f (logisticAbel beta f s)‖) l atTop) :
    Tendsto (fun s ↦ ‖logisticAbel beta f s‖) l atTop ∧
      (∀ᶠ s in l, 0 < (beta * s).re) ∧
      ∃ w : ℂ → ℂ,
        (∀ᶠ s in l, f (w s) = logisticAbel beta f (s + 1)) ∧
        (fun s ↦ w s - logisticAbel beta f s) =O[l] (fun s ↦ Complex.exp (-beta * s)) := by
  obtain ⟨hF_inf, _⟩ := tendsto_norm_atTop_and_eventually_ne_zero_of_entire hf hfF
  have hre_gt : ∀ᶠ s in l, (1 / 2) * beta.re < (beta * s).re :=
    logisticAbel_eventually_re_gt_of_tendsto_norm_atTop hbeta hf hF_inf
  have hre_pos : ∀ᶠ s in l, 0 < (beta * s).re := hre_gt.mono fun _ hs ↦ by linarith
  have hr_lt : Real.exp (-(1 / 2) * beta.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨_, _, hgen⟩ := filter_preimage_and_inv_of_norm_le_lt_one hf hb hR hbound hr_lt
  have hy : ∀ᶠ s in l, logisticAbel beta f (s + 1) =
      f (logisticAbel beta f s) / (1 + Complex.exp (-beta * s)) :=
    hdom.mono fun s hs ↦ by
      rw [logisticAbel_functional_eq hbeta hf hs, add_comm 1 (Complex.exp (-beta * s))]
  have hδ : ∀ᶠ s in l, ‖Complex.exp (-beta * s)‖ ≤ Real.exp (-(1 / 2) * beta.re) :=
    hre_gt.mono fun s hs ↦ by
      rw [Complex.norm_exp, show (-beta * s).re = -(beta * s).re by simp]
      exact Real.exp_le_exp.mpr (by linarith)
  exact ⟨hF_inf, hre_pos, (hgen hy hfF hδ).1⟩

/-- General left-inverse form of the asymptotic Abel equation: there exists a radius multiplier
`C_rad > 0` (depending only on `beta`, `b`, and `R`) such that for any filter `l` with
`s + 1 ∈ logisticAbelDomain beta` eventually, `‖f (logisticAbel beta f s)‖ → +∞`, and any map `g`
acting as a left-inverse of `f` on `closedBall (logisticAbel beta f s) (C_rad * ‖exp(-beta * s)‖)`,
we have `f (g (logisticAbel beta f (s + 1))) = logisticAbel beta f (s + 1)` eventually and
`g (logisticAbel beta f (s + 1)) - logisticAbel beta f s = O(exp (-beta * s))`. -/
theorem logisticAbel_exists_radius_asymptotic_inv_isBigO
    {beta : ℂ} {f : ℂ → ℂ} {b R : ℝ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ u : ℂ, R ≤ ‖u‖ → ‖f u‖ ≤ b * ‖deriv f u‖)
    (hbeta : 0 < beta.re) :
    ∃ C_rad > 0, ∀ {g : ℂ → ℂ} {l : Filter ℂ},
      (∀ᶠ s in l, s + 1 ∈ logisticAbelDomain beta) →
      Tendsto (fun s ↦ ‖f (logisticAbel beta f s)‖) l atTop →
      (∀ᶠ s in l,
        ∀ z ∈ closedBall (logisticAbel beta f s) (C_rad * ‖Complex.exp (-beta * s)‖),
          g (f z) = z) →
      (∀ᶠ s in l, f (g (logisticAbel beta f (s + 1))) = logisticAbel beta f (s + 1)) ∧
        (fun s ↦ g (logisticAbel beta f (s + 1)) - logisticAbel beta f s) =O[l]
          (fun s ↦ Complex.exp (-beta * s)) := by
  have hr_lt : Real.exp (-(1 / 2) * beta.re) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨C, hC_pos, hgen⟩ := filter_preimage_and_inv_of_norm_le_lt_one hf hb hR hbound hr_lt
  refine ⟨C, hC_pos, ?_⟩
  intro g l hdom hfF hg
  obtain ⟨hF_inf, _⟩ := tendsto_norm_atTop_and_eventually_ne_zero_of_entire hf hfF
  have hre_gt : ∀ᶠ s in l, (1 / 2) * beta.re < (beta * s).re :=
    logisticAbel_eventually_re_gt_of_tendsto_norm_atTop hbeta hf hF_inf
  have hy : ∀ᶠ s in l, logisticAbel beta f (s + 1) =
      f (logisticAbel beta f s) / (1 + Complex.exp (-beta * s)) :=
    hdom.mono fun s hs ↦ by
      rw [logisticAbel_functional_eq hbeta hf hs, add_comm 1 (Complex.exp (-beta * s))]
  have hδ : ∀ᶠ s in l, ‖Complex.exp (-beta * s)‖ ≤ Real.exp (-(1 / 2) * beta.re) :=
    hre_gt.mono fun s hs ↦ by
      rw [Complex.norm_exp, show (-beta * s).re = -(beta * s).re by simp]
      exact Real.exp_le_exp.mpr (by linarith)
  exact (hgen hy hfF hδ).2 hg

/-- Asymptotic Abel equation in left-inverse branch form with explicit `2 * b` radius when
`(beta * s).re → +∞`: if `g` is a left-inverse of `f` on
`closedBall (logisticAbel beta f s) (2 * b * ‖exp(-beta * s)‖)`, then
`f (g (logisticAbel beta f (s + 1))) = logisticAbel beta f (s + 1)` eventually and
`g (logisticAbel beta f (s + 1)) - logisticAbel beta f s = O(exp (-beta * s))`. -/
theorem logisticAbel_asymptotic_inv_isBigO
    {beta : ℂ} {f g : ℂ → ℂ} {b R : ℝ} {l : Filter ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hR : 0 < R)
    (hbound : ∀ u : ℂ, R ≤ ‖u‖ → ‖f u‖ ≤ b * ‖deriv f u‖)
    (hbeta : 0 < beta.re)
    (hdom : ∀ᶠ s in l, s + 1 ∈ logisticAbelDomain beta)
    (hre : Tendsto (fun s ↦ (beta * s).re) l atTop)
    (hfF : Tendsto (fun s ↦ ‖f (logisticAbel beta f s)‖) l atTop)
    (hg : ∀ᶠ s in l,
      ∀ z ∈ closedBall (logisticAbel beta f s) (2 * b * ‖Complex.exp (-beta * s)‖),
        g (f z) = z) :
    (∀ᶠ s in l, f (g (logisticAbel beta f (s + 1))) = logisticAbel beta f (s + 1)) ∧
      (fun s ↦ g (logisticAbel beta f (s + 1)) - logisticAbel beta f s) =O[l]
        (fun s ↦ Complex.exp (-beta * s)) := by
  have hy : ∀ᶠ s in l, logisticAbel beta f (s + 1) =
      f (logisticAbel beta f s) / (1 + Complex.exp (-beta * s)) :=
    hdom.mono fun s hs ↦ by
      rw [logisticAbel_functional_eq hbeta hf hs, add_comm 1 (Complex.exp (-beta * s))]
  have hδ_16 : ∀ᶠ s in l, ‖Complex.exp (-beta * s)‖ ≤ 1 / 16 := by
    filter_upwards [hre.eventually_ge_atTop (Real.log 16)] with s hs
    rw [Complex.norm_exp]
    have hneg : (-beta * s).re ≤ -Real.log 16 := by
      have h1 : (-beta * s).re = -(beta * s).re := by simp
      linarith
    calc Real.exp ((-beta * s).re)
      _ ≤ Real.exp (-Real.log 16) := Real.exp_le_exp.mpr hneg
      _ = (Real.exp (Real.log 16))⁻¹ := Real.exp_neg _
      _ = 1 / 16 := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 16)]; ring
  exact filter_inv_of_norm_le_sixteenth hf hb hR hbound hy hfF hδ_16 hg

/-! ### Iterated Preimage Error Series $v_n(s) = g^{[n]}(F_\beta(s + n)) - F_\beta(s)$ -/

/-- Iterated preimage discrepancy
`v_n(s) = g^[n] (logisticAbel beta f (s + n)) - logisticAbel beta f s` measuring the deviation
between `n`-fold inverse orbits and unit shifts of `logisticAbel`. -/
noncomputable def logisticAbelIterError (beta : ℂ) (f g : ℂ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  g^[n] (logisticAbel beta f (s + (n : ℕ))) - logisticAbel beta f s

theorem logisticAbelIterError_def (beta : ℂ) (f g : ℂ → ℂ) (n : ℕ) (s : ℂ) :
    logisticAbelIterError beta f g n s =
      g^[n] (logisticAbel beta f (s + (n : ℕ))) - logisticAbel beta f s := by
  unfold logisticAbelIterError; rfl

@[simp]
theorem logisticAbelIterError_zero (beta : ℂ) (f g : ℂ → ℂ) (s : ℂ) :
    logisticAbelIterError beta f g 0 s = 0 := by
  simp [logisticAbelIterError_def]

/-- Additive decomposition `F_beta(s) + v_n(s) = g^[n](F_beta(s + n))`. -/
theorem logisticAbel_add_iterError (beta : ℂ) (f g : ℂ → ℂ) (n : ℕ) (s : ℂ) :
    logisticAbel beta f s + logisticAbelIterError beta f g n s =
      g^[n] (logisticAbel beta f (s + (n : ℕ))) := by
  rw [logisticAbelIterError_def]
  ring

/-- Inductive `O(exp (-beta * s))` estimate for the `n`-step iterated preimage error
`logisticAbelIterError beta f g n` whenever `g` is Lipschitz on an asymptotic region `A` containing
the intermediate shifted values and each single-step error along `s + k` (`k < n`) is
`O(exp (-beta * s))`. -/
theorem logisticAbelIterError_isBigO
    {beta : ℂ} {f g : ℂ → ℂ} {K : NNReal} {A : Set ℂ} {l : Filter ℂ} (n : ℕ)
    (hg_lip : LipschitzOnWith K g A)
    (hmem : ∀ k m : ℕ, 1 ≤ k → k + m ≤ n →
      ∀ᶠ s in l, g^[m] (logisticAbel beta f (s + (k + m : ℕ))) ∈ A)
    (hstep : ∀ k < n,
      (fun s ↦ g (logisticAbel beta f (s + (k + 1 : ℕ))) -
        logisticAbel beta f (s + (k : ℕ))) =O[l] (fun s ↦ Complex.exp (-beta * s))) :
    logisticAbelIterError beta f g n =O[l] (fun s ↦ Complex.exp (-beta * s)) := by
  induction n generalizing l with
  | zero =>
    rw [isBigO_iff]
    exact ⟨0, Eventually.of_forall fun s ↦ by simp⟩
  | succ n ih =>
    let l' : Filter ℂ := Filter.map (fun s : ℂ ↦ s + 1) l
    have hmem' : ∀ k m : ℕ, 1 ≤ k → k + m ≤ n →
        ∀ᶠ s' in l', g^[m] (logisticAbel beta f (s' + (k + m : ℕ))) ∈ A := by
      intro k m hk hkm
      rw [eventually_map]
      filter_upwards [hmem (k + 1) m (by omega) (by omega)] with s hs
      have hshift : s + 1 + ((k + m : ℕ) : ℂ) = s + (((k + 1 + m : ℕ) : ℂ)) := by
        push_cast; ring
      rwa [hshift]
    have hstep' : ∀ k < n,
        (fun s' ↦ g (logisticAbel beta f (s' + (k + 1 : ℕ))) -
          logisticAbel beta f (s' + (k : ℕ))) =O[l'] (fun s' ↦ Complex.exp (-beta * s')) := by
      intro k hk
      obtain ⟨C_k, hC_k⟩ := isBigO_iff.mp (hstep (k + 1) (by omega))
      rw [isBigO_iff]
      refine ⟨|C_k| * Real.exp beta.re, ?_⟩
      rw [eventually_map]
      filter_upwards [hC_k] with s hs
      have h1 : s + 1 + ((k + 1 : ℕ) : ℂ) = s + ((k + 1 + 1 : ℕ) : ℂ) := by push_cast; ring
      have h2 : s + 1 + ((k : ℕ) : ℂ) = s + ((k + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [h1, h2]
      have hexp_eq : ‖Complex.exp (-beta * s)‖ =
          Real.exp beta.re * ‖Complex.exp (-beta * (s + 1))‖ := by
        rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
        congr 1
        have halg : -beta * s = beta + (-beta * (s + 1)) := by ring
        have hre := congr_arg Complex.re halg
        simpa [Complex.add_re] using hre
      calc ‖g (logisticAbel beta f (s + ((k + 1 + 1 : ℕ) : ℂ))) -
            logisticAbel beta f (s + ((k + 1 : ℕ) : ℂ))‖
        _ ≤ C_k * ‖Complex.exp (-beta * s)‖ := hs
        _ ≤ |C_k| * ‖Complex.exp (-beta * s)‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self C_k) (norm_nonneg _)
        _ = (|C_k| * Real.exp beta.re) * ‖Complex.exp (-beta * (s + 1))‖ := by
          rw [hexp_eq]; ring
    have h_ih := ih hmem' hstep'
    obtain ⟨C_n, hC_n⟩ := isBigO_iff.mp h_ih
    rw [eventually_map] at hC_n
    obtain ⟨C_0, hC_0⟩ := isBigO_iff.mp (hstep 0 (Nat.zero_lt_succ n))
    rw [isBigO_iff]
    refine ⟨(K : ℝ) * (|C_n| * Real.exp (-beta.re)) + |C_0|, ?_⟩
    filter_upwards [hC_n, hC_0, hmem 1 n le_rfl (by omega), hmem 1 0 le_rfl (by omega)] with
      s hsn hs0 hxA hyA
    have hx_eq : s + ((1 + n : ℕ) : ℂ) = s + 1 + (n : ℕ) := by push_cast; ring
    have hy_eq : s + ((1 + 0 : ℕ) : ℂ) = s + 1 := by push_cast; ring
    rw [hx_eq] at hxA
    rw [hy_eq] at hyA
    have hsplit : logisticAbelIterError beta f g (n + 1) s =
        (g (g^[n] (logisticAbel beta f (s + 1 + (n : ℕ)))) - g (logisticAbel beta f (s + 1))) +
          (g (logisticAbel beta f (s + ((0 + 1 : ℕ) : ℂ))) -
            logisticAbel beta f (s + ((0 : ℕ) : ℂ))) := by
      rw [logisticAbelIterError_def, Function.iterate_succ_apply']
      have harg1 : s + ((n + 1 : ℕ) : ℂ) = s + 1 + (n : ℕ) := by push_cast; ring
      have harg2 : s + ((0 + 1 : ℕ) : ℂ) = s + 1 := by push_cast; ring
      have harg3 : s + ((0 : ℕ) : ℂ) = s := by simp
      rw [harg1, harg2, harg3]
      ring
    have hlip_step :
        ‖g (g^[n] (logisticAbel beta f (s + 1 + (n : ℕ)))) - g (logisticAbel beta f (s + 1))‖ ≤
          (K : ℝ) * ‖logisticAbelIterError beta f g n (s + 1)‖ := by
      simpa [dist_eq_norm, logisticAbelIterError_def] using
        hg_lip.dist_le_mul _ hxA _ hyA
    have hexp_shift : ‖Complex.exp (-beta * (s + 1))‖ =
        Real.exp (-beta.re) * ‖Complex.exp (-beta * s)‖ := by
      rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
      congr 1
      have halg : -beta * (s + 1) = -beta + (-beta * s) := by ring
      have hre := congr_arg Complex.re halg
      simpa [Complex.add_re] using hre
    have hterm1 :
        ‖g (g^[n] (logisticAbel beta f (s + 1 + (n : ℕ)))) - g (logisticAbel beta f (s + 1))‖ ≤
          (K : ℝ) * (|C_n| * Real.exp (-beta.re)) * ‖Complex.exp (-beta * s)‖ := by
      have h1 : ‖logisticAbelIterError beta f g n (s + 1)‖ ≤
          |C_n| * ‖Complex.exp (-beta * (s + 1))‖ :=
        hsn.trans (mul_le_mul_of_nonneg_right (le_abs_self C_n) (norm_nonneg _))
      calc ‖g (g^[n] (logisticAbel beta f (s + 1 + (n : ℕ)))) - g (logisticAbel beta f (s + 1))‖
        _ ≤ (K : ℝ) * (|C_n| * ‖Complex.exp (-beta * (s + 1))‖) :=
          hlip_step.trans (mul_le_mul_of_nonneg_left h1 K.coe_nonneg)
        _ = (K : ℝ) * (|C_n| * Real.exp (-beta.re)) * ‖Complex.exp (-beta * s)‖ := by
          rw [hexp_shift]; ring
    have hterm2 :
        ‖g (logisticAbel beta f (s + ((0 + 1 : ℕ) : ℂ))) -
            logisticAbel beta f (s + ((0 : ℕ) : ℂ))‖ ≤
          |C_0| * ‖Complex.exp (-beta * s)‖ :=
      hs0.trans (mul_le_mul_of_nonneg_right (le_abs_self C_0) (norm_nonneg _))
    rw [hsplit]
    calc ‖(g (g^[n] (logisticAbel beta f (s + 1 + (n : ℕ)))) - g (logisticAbel beta f (s + 1))) +
          (g (logisticAbel beta f (s + ((0 + 1 : ℕ) : ℂ))) -
            logisticAbel beta f (s + ((0 : ℕ) : ℂ)))‖
      _ ≤ ‖g (g^[n] (logisticAbel beta f (s + 1 + (n : ℕ)))) - g (logisticAbel beta f (s + 1))‖ +
            ‖g (logisticAbel beta f (s + ((0 + 1 : ℕ) : ℂ))) -
              logisticAbel beta f (s + ((0 : ℕ) : ℂ))‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * (|C_n| * Real.exp (-beta.re)) * ‖Complex.exp (-beta * s)‖ +
            |C_0| * ‖Complex.exp (-beta * s)‖ := add_le_add hterm1 hterm2
      _ = ((K : ℝ) * (|C_n| * Real.exp (-beta.re)) + |C_0|) * ‖Complex.exp (-beta * s)‖ := by ring

/-! ### Concrete Non-Vacuity Instantiation on `Complex.exp` and `Complex.log` -/

private lemma exp_neg_le_half {x : ℝ} (hx : 1 ≤ x) : Real.exp (-x) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hmul : 2 * Real.exp (-1) ≤ Real.exp 1 * Real.exp (-1) :=
    mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith [Real.exp_le_exp.mpr (show -x ≤ -1 by linarith)]

private noncomputable def realLogisticExpTerm (j : ℕ) (x y : ℝ) : ℝ :=
  Real.exp y / (Real.exp (-(x - (j + 1 : ℕ))) + 1)

private lemma ofReal_omegaCompParam_realLogisticExpTerm (n : ℕ) (x : ℝ) :
    ((omegaCompParam (fun j ↦ realLogisticExpTerm j) n x 0 : ℝ) : ℂ) =
      omegaCompParam (abelTerm (logisticWeight 1) Complex.exp) n (x : ℂ) 0 := by
  have hgen : ∀ (m : ℕ) (k : ℕ),
      ((omegaCompParam (fun j ↦ realLogisticExpTerm (k + j)) m x 0 : ℝ) : ℂ) =
        omegaCompParam (fun j ↦ abelTerm (logisticWeight 1) Complex.exp (k + j)) m (x : ℂ) 0 := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [omegaCompParam_succ, omegaCompParam_succ, Nat.add_zero]
      have hshift1 : (fun j ↦ realLogisticExpTerm (k + (j + 1))) =
          fun j ↦ realLogisticExpTerm (k + 1 + j) := by ext j u v; congr 1; omega
      have hshift2 : (fun j ↦ abelTerm (logisticWeight 1) Complex.exp (k + (j + 1))) =
          fun j ↦ abelTerm (logisticWeight 1) Complex.exp (k + 1 + j) := by
        ext j u v; congr 1; omega
      rw [hshift1, hshift2, ← ih (k + 1)]
      have harg : ((-(x - (k + 1 : ℕ)) : ℝ) : ℂ) = -(1 : ℂ) * ((x : ℂ) - (k + 1 : ℕ)) := by
        push_cast; ring
      simp only [realLogisticExpTerm, abelTerm_apply, logisticWeight_apply]
      rw [Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_exp, harg, div_eq_inv_mul, one_div]
  simpa using hgen n 0

private lemma omegaCompParam_realLogisticExpTerm_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ omegaCompParam (fun j ↦ realLogisticExpTerm j) n x 0 := by
  cases n with
  | zero => simp
  | succ n => rw [omegaCompParam_succ]; dsimp [realLogisticExpTerm]; positivity

private lemma ofReal_mem_logisticAbelDomain_one (x : ℝ) :
    (x : ℂ) ∈ logisticAbelDomain 1 := by
  rw [mem_logisticAbelDomain_iff]
  intro j k heq
  have him := congr_arg Complex.im heq
  have hlhs : ((1 : ℂ) * ((x : ℂ) - (j + 1 : ℕ))).im = 0 := by simp
  have hrhs : ((2 * (k : ℂ) + 1) * Real.pi * Complex.I).im = (2 * (k : ℝ) + 1) * Real.pi := by
    have hcast : (2 * (k : ℂ) + 1) * (Real.pi : ℂ) * Complex.I =
        (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hcast, Complex.mul_I_im]; simp
  rw [hlhs, hrhs] at him
  rcases mul_eq_zero.mp him.symm with hodd | hpi
  · have hk_int : (2 * k + 1 : ℤ) = 0 := by exact_mod_cast hodd
    omega
  · exact Real.pi_ne_zero hpi

private lemma logisticAbel_one_exp_ofReal_im_and_re_nonneg (x : ℝ) :
    (logisticAbel 1 Complex.exp (x : ℂ)).im = 0 ∧
      0 ≤ (logisticAbel 1 Complex.exp (x : ℂ)).re := by
  have hunif := logisticAbel_tendstoLocallyUniformlyOn (by simp : 0 < (1 : ℂ).re)
    Complex.differentiable_exp
  have hlim : Tendsto
      (fun n ↦ omegaCompParam (abelTerm (logisticWeight 1) Complex.exp) n (x : ℂ) 0)
      atTop (𝓝 (logisticAbel 1 Complex.exp (x : ℂ))) :=
    hunif.tendsto_at (a := ((x : ℂ), (0 : ℂ))) ⟨ofReal_mem_logisticAbelDomain_one x, mem_univ 0⟩
  have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hlim
  have him_zero :
      (fun n ↦ (omegaCompParam (abelTerm (logisticWeight 1) Complex.exp) n (x : ℂ) 0).im) =
        fun _ ↦ (0 : ℝ) := by
    ext n; rw [← ofReal_omegaCompParam_realLogisticExpTerm, Complex.ofReal_im]
  rw [Function.comp_def, him_zero] at him_lim
  have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hlim
  refine ⟨tendsto_nhds_unique him_lim tendsto_const_nhds,
    ge_of_tendsto' hre_lim fun n ↦ ?_⟩
  change 0 ≤ (omegaCompParam (abelTerm (logisticWeight 1) Complex.exp) n (x : ℂ) 0).re
  rw [← ofReal_omegaCompParam_realLogisticExpTerm, Complex.ofReal_re]
  exact omegaCompParam_realLogisticExpTerm_nonneg n x

private lemma logisticAbel_one_exp_re_tendsto_atTop :
    Tendsto (fun x : ℝ ↦ (logisticAbel 1 Complex.exp (x : ℂ)).re) atTop atTop := by
  let a : ℝ → ℝ := fun x ↦ (logisticAbel 1 Complex.exp (x : ℂ)).re
  have ha_ofReal : ∀ x : ℝ, logisticAbel 1 Complex.exp (x : ℂ) = (a x : ℂ) := fun x ↦
    Complex.ext (by simp [a]) (by simp [(logisticAbel_one_exp_ofReal_im_and_re_nonneg x).1])
  have ha_nn : ∀ x : ℝ, 0 ≤ a x := fun x ↦ (logisticAbel_one_exp_ofReal_im_and_re_nonneg x).2
  have ha_step : ∀ x : ℝ, 1 ≤ x → a x + 1 / 2 ≤ a (x + 1) := by
    intro x hx
    have hcast : (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
    have hdom : (x : ℂ) + 1 ∈ logisticAbelDomain 1 := by
      rw [hcast]; exact ofReal_mem_logisticAbelDomain_one (x + 1)
    have hfeq := logisticAbel_functional_eq (by simp : 0 < (1 : ℂ).re)
      Complex.differentiable_exp hdom
    rw [hcast, ha_ofReal (x + 1), ha_ofReal x] at hfeq
    have hden_eq : Complex.exp (-(1 : ℂ) * (x : ℂ)) + 1 = ((Real.exp (-x) + 1 : ℝ) : ℂ) := by
      simp [Complex.ofReal_exp]
    rw [← Complex.ofReal_exp, hden_eq, ← Complex.ofReal_div] at hfeq
    have ha_eq : a (x + 1) = Real.exp (a x) / (Real.exp (-x) + 1) :=
      Complex.ofReal_injective hfeq
    have hden_le : Real.exp (-x) + 1 ≤ 3 / 2 := by linarith [exp_neg_le_half hx]
    have hden_pos : 0 < Real.exp (-x) + 1 := by positivity
    have hquad_exp : (1 + a x / 2) ^ 2 ≤ Real.exp (a x) := by
      have h1 : 1 + a x / 2 ≤ Real.exp (a x / 2) := by linarith [Real.add_one_le_exp (a x / 2)]
      calc (1 + a x / 2) ^ 2
        _ = (1 + a x / 2) * (1 + a x / 2) := sq _
        _ ≤ Real.exp (a x / 2) * Real.exp (a x / 2) :=
          mul_le_mul h1 h1 (by linarith [ha_nn x]) (Real.exp_pos _).le
        _ = Real.exp (a x) := by rw [← Real.exp_add]; ring_nf
    have hquad_alg : (3 / 2) * (a x + 1 / 2) ≤ (1 + a x / 2) ^ 2 := by
      nlinarith [sq_nonneg ((a x - 1) / 2)]
    rw [ha_eq, le_div_iff₀ hden_pos]
    exact (by nlinarith [ha_nn x] : (a x + 1 / 2) * (Real.exp (-x) + 1) ≤
      (3 / 2) * (a x + 1 / 2)).trans (hquad_alg.trans hquad_exp)
  have ha_iter : ∀ (m : ℕ) {t : ℝ}, 1 ≤ t → a t + (m : ℝ) / 2 ≤ a (t + m) := by
    intro m
    induction m with
    | zero => intro t _; simp
    | succ m ih =>
      intro t ht
      have h1 := ih ht
      have h2 := ha_step (t + m) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hadd : t + (m : ℝ) + 1 = t + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hadd] at h2
      have hstep_lhs : a t + ((m + 1 : ℕ) : ℝ) / 2 = (a t + (m : ℝ) / 2) + 1 / 2 := by
        push_cast; ring
      linarith
  refine tendsto_atTop.mpr fun M ↦ ?_
  filter_upwards [eventually_ge_atTop (max 1 (2 * M + 2))] with x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxM : 2 * M + 2 ≤ x := (le_max_right _ _).trans hx
  let k : ℕ := ⌊x - 1⌋₊
  have hk_le : (k : ℝ) ≤ x - 1 := Nat.floor_le (by linarith)
  have hk_gt : x - 1 < (k : ℝ) + 1 := Nat.lt_floor_add_one (x - 1)
  let t : ℝ := x - k
  have ht1 : 1 ≤ t := by dsimp [t]; linarith
  have hbound_x : a t + (k : ℝ) / 2 ≤ a x := by
    have h := ha_iter k ht1
    rwa [show t + (k : ℝ) = x from sub_add_cancel x k] at h
  linarith [ha_nn t]

/-- Non-vacuity witness on `f = Complex.exp`, `g = Complex.log`, and `beta = 1` along the positive
real ray `l = Filter.map (↑ : ℝ → ℂ) atTop`: the filter `l` is `NeBot`, `logisticAbel 1 Complex.exp`
takes real nonnegative values tending to `+∞` along `ℝ`, and `logisticAbel_asymptotic_inv_isBigO`
yields `exp (log (logisticAbel 1 exp (x + 1))) = logisticAbel 1 exp (x + 1)` eventually together
with `log (logisticAbel 1 exp (x + 1)) - logisticAbel 1 exp x = O(exp (-x))` as `x → +∞`. -/
theorem logisticAbel_exp_real_ray_asymptotic_inv_isBigO :
    let l : Filter ℂ := Filter.map (fun x : ℝ ↦ (x : ℂ)) atTop
    l.NeBot ∧
      Tendsto (fun x : ℝ ↦ (logisticAbel 1 Complex.exp (x : ℂ)).re) atTop atTop ∧
      (∀ᶠ s in l,
        Complex.exp (Complex.log (logisticAbel 1 Complex.exp (s + 1))) =
          logisticAbel 1 Complex.exp (s + 1)) ∧
      (fun s ↦ Complex.log (logisticAbel 1 Complex.exp (s + 1)) -
        logisticAbel 1 Complex.exp s) =O[l] (fun s ↦ Complex.exp (-1 * s)) := by
  intro l
  have hl_neBot : l.NeBot := Filter.map_neBot
  have ha_top := logisticAbel_one_exp_re_tendsto_atTop
  have hbound_exp : ∀ u : ℂ, (1 : ℝ) ≤ ‖u‖ → ‖Complex.exp u‖ ≤ 1 * ‖deriv Complex.exp u‖ :=
    fun u _ ↦ by rw [Complex.deriv_exp, one_mul]
  have hdom : ∀ᶠ s in l, s + 1 ∈ logisticAbelDomain 1 := by
    rw [eventually_map]
    refine Eventually.of_forall fun x ↦ ?_
    have hcast : (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]; exact ofReal_mem_logisticAbelDomain_one (x + 1)
  have hre : Tendsto (fun s ↦ ((1 : ℂ) * s).re) l atTop := by
    rw [tendsto_map'_iff]
    exact tendsto_id.congr fun x ↦ by simp
  have hfF : Tendsto (fun s ↦ ‖Complex.exp (logisticAbel 1 Complex.exp s)‖) l atTop := by
    rw [tendsto_map'_iff]
    have heq : (fun x : ℝ ↦ ‖Complex.exp (logisticAbel 1 Complex.exp (x : ℂ))‖) =
        fun x : ℝ ↦ Real.exp ((logisticAbel 1 Complex.exp (x : ℂ)).re) :=
      funext fun _ ↦ Complex.norm_exp _
    rw [Function.comp_def, heq]
    exact Real.tendsto_exp_atTop.comp ha_top
  have hg : ∀ᶠ s in l,
      ∀ z ∈ closedBall (logisticAbel 1 Complex.exp s) (2 * 1 * ‖Complex.exp (-(1 : ℂ) * s)‖),
        Complex.log (Complex.exp z) = z := by
    rw [eventually_map]
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hrad : 2 * 1 * ‖Complex.exp (-(1 : ℂ) * (x : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, show (-(1 : ℂ) * (x : ℂ)).re = -x by simp]
      linarith [exp_neg_le_half hx]
    have him_center : (logisticAbel 1 Complex.exp (x : ℂ)).im = 0 :=
      (logisticAbel_one_exp_ofReal_im_and_re_nonneg x).1
    have him_abs : |z.im| ≤ 1 := by
      calc |z.im|
        _ = |(z - logisticAbel 1 Complex.exp (x : ℂ)).im| := by simp [him_center]
        _ ≤ ‖z - logisticAbel 1 Complex.exp (x : ℂ)‖ := Complex.abs_im_le_norm _
        _ ≤ 2 * 1 * ‖Complex.exp (-(1 : ℂ) * (x : ℂ))‖ := hz
        _ ≤ 1 := hrad
    exact Complex.log_exp (by linarith [(abs_le.mp him_abs).1, Real.pi_gt_three])
      (by linarith [(abs_le.mp him_abs).2, Real.pi_gt_three])
  obtain ⟨hev_eq, hbigO⟩ := logisticAbel_asymptotic_inv_isBigO
    Complex.differentiable_exp zero_lt_one zero_lt_one hbound_exp
    (by simp : 0 < (1 : ℂ).re) hdom hre hfF hg
  exact ⟨hl_neBot, ha_top, hev_eq, hbigO⟩

end Papers.arxiv_2108_13519

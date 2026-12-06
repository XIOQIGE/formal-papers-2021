module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Son Doan, Peter E. Kloeden,
   "Attractors of Caputo fractional differential equations with triangular vector fields",
   arXiv:2108.11715 (v1), https://arxiv.org/abs/2108.11715. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11715.Defs
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
public import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator

import PaperLib.Probability.Distributions.MittagLeffler
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Volterra Integral Theory, Variation of Constants, Comparison, and Scalar Well-Posedness

This module establishes the analytical foundations for singular Volterra integral equations
associated with Caputo fractional differential equations of order $\alpha \in (0, 1)$:

1. **Bielecki-norm stability, uniqueness, and Picard existence**: quantitative exponential-weight
   stability, uniqueness on $[0, T]$, and global existence and uniqueness on $[0, \infty)$ for
   Banach-space singular Volterra equations and non-autonomous scalar Caputo equations with
   locally-in-time Lipschitz nonlinearities.
2. **Variation of constants formula** (Cong & Tuan, Lemma 3.1): explicit Prabhakar / Mittag-Leffler
   representation for linear scalar Volterra equations and sign preservation of the Prabhakar
   integral kernel for $\gamma \ge 0$.
3. **Non-intersection / comparison theorem and barriers** (Cong & Tuan, Theorem 4.1): lower bound
   by $E_\alpha(-L t^\alpha)(\eta_2 - \eta_1)$ and constant upper/lower invariant barriers.
4. **Global well-posedness for non-autonomous $c(t) f(x)$ and autonomous $C^1$ dissipative scalar
   Caputo FDEs**: a priori bounds, global existence and uniqueness, strict monotonicity and
   continuity in initial data, the solution operator `scalarSol` (and backward extension
   `scalarSolFull`), shift equivariance, and bijectivity on intervals between steady states.

All results are proved under standard Lean axioms.

## Source correspondence

- Section 2 (`AttractorFDE_Revision.tex`):
  global existence, uniqueness, monotonicity, continuity, and steady-state intervals for scalar
  $C^1$ dissipative Caputo FDEs (`scalarSol`, `scalarSolFull`, `scalarSol_strictMono_init`,
  `scalarSol_continuous_init`, `scalarSol_bijOn_Icc_of_steady`, `scalarSol_shift`,
  `scalarSol_lower_bound_steady`).
- Section 3 (`AttractorFDE_Revision.tex`):
  non-autonomous scalar factor equations ${}^C D^\alpha_{0+} x(t) = c(t) f(x(t))$
  (`existsUnique_nonAutonomous_dissipative`, `nonAutonomous_a_priori_bound`,
  `nonAutonomous_strictMono_init`, `nonAutonomous_continuous_init`, `nonAutonomous_lower_bound`).
- Section 5 (`AttractorFDE_Revision.tex`):
  well-posedness of globally Lipschitz Banach-space forcing Volterra integral equations Eq.
  \eqref{SVIE} (`existsUnique_isForcingVolterraSol_of_lipschitz`, `volterra_bielecki_dist_le`).
-/

public section

namespace Papers.arxiv_2108_11715

open MeasureTheory Set Filter Topology

/-! ### Part 1: Bielecki-Norm Stability, Uniqueness, and Picard Existence -/

private lemma exists_bielecki_beta {α L : ℝ} (hα : 0 < α) (hL : 0 ≤ L) :
    ∃ β > (0 : ℝ), L / β ^ α ≤ 1 / 2 := by
  refine ⟨(2 * L + 1) ^ (1 / α), Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hα.ne', Real.rpow_one,
    div_le_div_iff₀ (by linarith) two_pos]
  linarith

private lemma integral_exp_neg_mul_rpow_div_Gamma {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-β * r) * (r ^ (α - 1) / Real.Gamma α)) (Ioi 0) ∧
      (∫ r in Ioi (0 : ℝ), Real.exp (-β * r) * (r ^ (α - 1) / Real.Gamma α)) = (β ^ α)⁻¹ := by
  have hw : |(0 : ℝ)| < β ^ α := by simpa using Real.rpow_pos_of_pos hβ α
  have hint := Real.integrableOn_exp_neg_mul_rpow_mul_mittagLeffler hα hα hβ hw
  have hval := Real.integral_exp_neg_mul_rpow_mul_mittagLeffler hα hα hβ hw
  have hfn : (fun r : ℝ ↦ Real.exp (-β * r) * (r ^ (α - 1) * Real.mittagLeffler α α (0 * r ^ α))) =
      fun r : ℝ ↦ Real.exp (-β * r) * (r ^ (α - 1) / Real.Gamma α) := by
    ext r; rw [zero_mul, Real.mittagLeffler_zero, div_eq_mul_inv]
  rw [hfn] at hint hval
  exact ⟨hint, by rw [hval, sub_self, Real.rpow_zero, sub_zero, one_div]⟩

private lemma bielecki_riemannLiouville_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α β t C : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 ≤ t) (hC : 0 ≤ C)
    {φ : ℝ → E} (hφ_int : RiemannLiouvilleIntegrable α 0 φ t)
    (hφ_bd : ∀ s ∈ Ioo 0 t, Real.exp (-β * s) * ‖φ s‖ ≤ C) :
    Real.exp (-β * t) * ‖riemannLiouvilleIntegral α 0 φ t‖ ≤ C / β ^ α := by
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have ⟨hker_int, hker_val⟩ := integral_exp_neg_mul_rpow_div_Gamma hα hβ
  have hnorm_eq : ∀ s ∈ Ioo 0 t,
      ‖((t - s) ^ (α - 1) / Real.Gamma α) • φ s‖ =
        ((t - s) ^ (α - 1) / Real.Gamma α) * ‖φ s‖ := fun s hs ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hΓ]
  have hnorm_int : IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * ‖φ s‖)
      (Ioo 0 t) :=
    IntegrableOn.congr_fun (riemannLiouvilleIntegrable_iff.mp hφ_int).norm hnorm_eq
      measurableSet_Ioo
  have h1 : ‖riemannLiouvilleIntegral α 0 φ t‖ ≤
      ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * ‖φ s‖ := by
    rw [riemannLiouvilleIntegral_def]
    exact (norm_integral_le_integral_norm _).trans_eq
      (setIntegral_congr_fun measurableSet_Ioo hnorm_eq)
  have hexp_split : ∀ s, Real.exp (-β * t) * (((t - s) ^ (α - 1) / Real.Gamma α) * ‖φ s‖) =
      Real.exp (-β * (t - s)) * ((t - s) ^ (α - 1) / Real.Gamma α) *
        (Real.exp (-β * s) * ‖φ s‖) := fun s ↦ by
    have h : Real.exp (-β * t) = Real.exp (-β * (t - s)) * Real.exp (-β * s) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h]; ring
  have hsub_int : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-β * (t - s)) * ((t - s) ^ (α - 1) / Real.Gamma α)) (Ioo 0 t) := by
    have hIv : IntervalIntegrable
        (fun r : ℝ ↦ Real.exp (-β * r) * (r ^ (α - 1) / Real.Gamma α)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr (hker_int.mono_set Ioo_subset_Ioi_self)
    have hIv' := (hIv.comp_sub_left t).symm
    simp only [sub_self, sub_zero] at hIv'
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hIv'
  have h3 : (∫ s in Ioo 0 t, Real.exp (-β * (t - s)) * ((t - s) ^ (α - 1) / Real.Gamma α) *
        (Real.exp (-β * s) * ‖φ s‖)) ≤
      ∫ s in Ioo 0 t, Real.exp (-β * (t - s)) * ((t - s) ^ (α - 1) / Real.Gamma α) * C := by
    refine setIntegral_mono_on
      (IntegrableOn.congr_fun (hnorm_int.const_mul (Real.exp (-β * t))) (fun s _ ↦ hexp_split s)
        measurableSet_Ioo)
      (hsub_int.mul_const C) measurableSet_Ioo fun s hs ↦
      mul_le_mul_of_nonneg_left (hφ_bd s hs)
        (mul_nonneg (Real.exp_pos _).le
          (div_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le hΓ.le))
  have h4 : (∫ s in Ioo 0 t, Real.exp (-β * (t - s)) * ((t - s) ^ (α - 1) / Real.Gamma α)) =
      ∫ r in Ioo 0 t, Real.exp (-β * r) * (r ^ (α - 1) / Real.Gamma α) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_comp_sub_left
        (fun r : ℝ ↦ Real.exp (-β * r) * (r ^ (α - 1) / Real.Gamma α)) t,
      sub_self, sub_zero]
  have h5 : (∫ r in Ioo 0 t, Real.exp (-β * r) * (r ^ (α - 1) / Real.Gamma α)) ≤ (β ^ α)⁻¹ := by
    rw [← hker_val]
    refine setIntegral_mono_set hker_int ?_ (Eventually.of_forall Ioo_subset_Ioi_self)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.rpow_pos_of_pos hr _).le hΓ.le)
  calc Real.exp (-β * t) * ‖riemannLiouvilleIntegral α 0 φ t‖
      ≤ Real.exp (-β * t) * ∫ s in Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * ‖φ s‖ :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = ∫ s in Ioo 0 t, Real.exp (-β * (t - s)) * ((t - s) ^ (α - 1) / Real.Gamma α) *
          (Real.exp (-β * s) * ‖φ s‖) := by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ hexp_split s
    _ ≤ (∫ s in Ioo 0 t, Real.exp (-β * (t - s)) * ((t - s) ^ (α - 1) / Real.Gamma α)) * C := by
        rwa [← integral_mul_const]
    _ ≤ (β ^ α)⁻¹ * C := mul_le_mul_of_nonneg_right (h4 ▸ h5) hC
    _ = C / β ^ α := by rw [div_eq_mul_inv, mul_comm]

/-- Quantitative Bielecki-norm stability estimate on $[0, T]$ for non-autonomous Banach-space
singular Volterra integral equations with $L$-Lipschitz nonlinearity. -/
theorem volterra_bielecki_dist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T L β M : ℝ} {G : ℝ → E → E} {f₁ f₂ x y : ℝ → E}
    (hα : 0 < α) (hT : 0 ≤ T) (hL : 0 ≤ L) (hβ : 0 < β) (hLβ : L / β ^ α ≤ 1 / 2)
    (hLip : ∀ t ∈ Icc 0 T, ∀ u v, ‖G t u - G t v‖ ≤ L * ‖u - v‖)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hGx : ContinuousOn (fun s ↦ G s (x s)) (Icc 0 T))
    (hGy : ContinuousOn (fun s ↦ G s (y s)) (Icc 0 T))
    (hx : ∀ t ∈ Icc 0 T, x t = f₁ t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s)) t)
    (hy : ∀ t ∈ Icc 0 T, y t = f₂ t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (y s)) t)
    (hM : ∀ t ∈ Icc 0 T, ‖f₁ t - f₂ t‖ ≤ M) :
    ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ 2 * Real.exp (β * T) * M := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-β * t) * ‖x t - y t‖
  have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hx_cont.sub hy_cont).norm
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hψ_cont
  set S : ℝ := ψ t₀
  have hS_nonneg : 0 ≤ S := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hT⟩)
  have hGx_int := (hGx.mono (Icc_subset_Icc_right ht₀_mem.2)).riemannLiouvilleIntegrable hα
  have hGy_int := (hGy.mono (Icc_subset_Icc_right ht₀_mem.2)).riemannLiouvilleIntegrable hα
  have hsub : x t₀ - y t₀ = (f₁ t₀ - f₂ t₀) +
      riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s) - G s (y s)) t₀ := by
    rw [hx t₀ ht₀_mem, hy t₀ ht₀_mem]
    have hrl := riemannLiouvilleIntegral_sub hGx_int hGy_int
    change riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s) - G s (y s)) t₀ = _ at hrl
    rw [hrl]; abel
  have hbd_int := bielecki_riemannLiouville_bound hα hβ ht₀_mem.1 (mul_nonneg hL hS_nonneg)
    (hGx_int.sub hGy_int) fun s hs ↦ by
      have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht₀_mem.2⟩
      calc Real.exp (-β * s) * ‖G s (x s) - G s (y s)‖
          ≤ Real.exp (-β * s) * (L * ‖x s - y s‖) :=
            mul_le_mul_of_nonneg_left (hLip s hs_mem _ _) (Real.exp_pos _).le
        _ = L * ψ s := by simp only [ψ]; ring
        _ ≤ L * S := mul_le_mul_of_nonneg_left (ht₀_max hs_mem) hL
  have hexp_le : Real.exp (-β * t₀) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht₀_mem.1])
  have hS_le : S ≤ M + (1 / 2) * S := by
    calc S ≤ Real.exp (-β * t₀) * (‖f₁ t₀ - f₂ t₀‖ +
            ‖riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s) - G s (y s)) t₀‖) := by
            simp only [S, ψ, hsub]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le
      _ ≤ 1 * M + (L * S) / β ^ α := by
            rw [mul_add]
            exact add_le_add (mul_le_mul hexp_le (hM t₀ ht₀_mem) (norm_nonneg _) zero_le_one)
              hbd_int
      _ = M + (L / β ^ α) * S := by ring
      _ ≤ M + (1 / 2) * S := by gcongr
  have hS_bd : S ≤ 2 * M := by linarith
  intro t ht
  have hmul := mul_le_mul_of_nonneg_left ((ht₀_max ht).trans hS_bd) (Real.exp_pos (β * t)).le
  rw [← mul_assoc, ← Real.exp_add, show β * t + -β * t = 0 by ring, Real.exp_zero, one_mul] at hmul
  calc ‖x t - y t‖ ≤ Real.exp (β * t) * (2 * M) := hmul
    _ ≤ Real.exp (β * T) * (2 * M) := by gcongr; exact ht.2
    _ = 2 * Real.exp (β * T) * M := by ring

/-- Uniqueness on $[0, T]$ for non-autonomous Banach-space singular Volterra integral equations
with $L$-Lipschitz nonlinearity. -/
theorem volterra_unique_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α T L : ℝ} {G : ℝ → E → E} {f x y : ℝ → E}
    (hα : 0 < α) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hLip : ∀ t ∈ Icc 0 T, ∀ u v, ‖G t u - G t v‖ ≤ L * ‖u - v‖)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hGx : ContinuousOn (fun s ↦ G s (x s)) (Icc 0 T))
    (hGy : ContinuousOn (fun s ↦ G s (y s)) (Icc 0 T))
    (hx : ∀ t ∈ Icc 0 T, x t = f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s)) t)
    (hy : ∀ t ∈ Icc 0 T, y t = f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (y s)) t) :
    ∀ t ∈ Icc 0 T, x t = y t := by
  obtain ⟨β, hβ_pos, hLβ⟩ := exists_bielecki_beta hα hL
  have hdist := volterra_bielecki_dist_le hα hT hL hβ_pos hLβ hLip hx_cont hy_cont hGx hGy hx hy
    (M := 0) (fun _ _ ↦ by simp)
  intro t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hdist t ht))

private lemma exists_volterra_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α T L : ℝ} {G : ℝ → E → E} {f : ℝ → E}
    (hα : 0 < α) (hT : 0 ≤ T) (hL : 0 ≤ L)
    (hf : ContinuousOn f (Icc 0 T))
    (hG_cont : ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ))
    (hLip : ∀ t ∈ Icc 0 T, ∀ u v, ‖G t u - G t v‖ ≤ L * ‖u - v‖) :
    ∃ x : ℝ → E, ContinuousOn x (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, x t = f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s)) t := by
  let u : ℕ → ℝ → E := Nat.rec f
    (fun _ prev t ↦ f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (prev s)) t)
  have hG_comp : ∀ {v : ℝ → E}, ContinuousOn v (Icc 0 T) →
      ContinuousOn (fun s ↦ G s (v s)) (Icc 0 T) := fun hv ↦
    hG_cont.comp (continuousOn_id.prodMk hv) (fun s hs ↦ ⟨hs, trivial⟩)
  have hu_cont : ∀ n, ContinuousOn (u n) (Icc 0 T) := by
    intro n; induction n with
    | zero => exact hf
    | succ n ih => exact hf.add (continuousOn_riemannLiouvilleIntegral hα hT (hG_comp ih))
  obtain ⟨β, hβ_pos, hLβ⟩ := exists_bielecki_beta hα hL
  have hψ0_cont : ContinuousOn (fun t ↦ Real.exp (-β * t) * ‖u 1 t - u 0 t‖) (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((hu_cont 1).sub (hu_cont 0)).norm
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ0_cont
  set C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hstep : ∀ n, ∀ t ∈ Icc 0 T,
      Real.exp (-β * t) * ‖u (n + 1) t - u n t‖ ≤ (1 / 2) ^ n * C := by
    intro n; induction n with
    | zero =>
      intro t ht
      have h1 : Real.exp (-β * t) * ‖u 1 t - u 0 t‖ ≤ C₀ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC₀ t ht)
      rw [pow_zero, one_mul, zero_add]
      exact h1.trans (le_max_left C₀ 0)
    | succ n ih =>
      intro t ht
      have hG1 := ((hG_comp (hu_cont (n + 1))).mono
        (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα
      have hG0 := ((hG_comp (hu_cont n)).mono
        (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα
      have hdiff : u (n + 2) t - u (n + 1) t =
          riemannLiouvilleIntegral α 0 (fun s ↦ G s (u (n + 1) s) - G s (u n s)) t := by
        change (f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (u (n + 1) s)) t) -
          (f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (u n s)) t) = _
        rw [add_sub_add_left_eq_sub, ← riemannLiouvilleIntegral_sub hG1 hG0]; rfl
      rw [hdiff]
      have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ n * C := mul_nonneg (pow_nonneg (by positivity) n) hC_nn
      have hbd := bielecki_riemannLiouville_bound hα hβ_pos ht.1 (mul_nonneg hL hpow_nn)
        (hG1.sub hG0) fun s hs ↦ by
          have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
          calc Real.exp (-β * s) * ‖G s (u (n + 1) s) - G s (u n s)‖
              ≤ L * (Real.exp (-β * s) * ‖u (n + 1) s - u n s‖) := by
                have := mul_le_mul_of_nonneg_left (hLip s hs_mem (u (n + 1) s) (u n s))
                  (Real.exp_pos (-β * s)).le
                linarith
            _ ≤ L * ((1 / 2) ^ n * C) := mul_le_mul_of_nonneg_left (ih s hs_mem) hL
      calc Real.exp (-β * t) *
              ‖riemannLiouvilleIntegral α 0 (fun s ↦ G s (u (n + 1) s) - G s (u n s)) t‖
          ≤ (L * ((1 / 2) ^ n * C)) / β ^ α := hbd
        _ = (L / β ^ α) * ((1 / 2) ^ n * C) := by ring
        _ ≤ (1 / 2) * ((1 / 2) ^ n * C) := mul_le_mul_of_nonneg_right hLβ hpow_nn
        _ = (1 / 2) ^ (n + 1) * C := by rw [pow_succ']; ring
  set K : ℝ := Real.exp (β * T) * C
  have hK_nn : 0 ≤ K := mul_nonneg (Real.exp_pos _).le hC_nn
  have hstep_norm : ∀ n, ∀ t ∈ Icc 0 T, dist (u n t) (u (n + 1) t) ≤ K * (1 / 2) ^ n := by
    intro n t ht
    rw [dist_comm, dist_eq_norm]
    have h2 := mul_le_mul_of_nonneg_left (hstep n t ht) (Real.exp_pos (β * t)).le
    rw [← mul_assoc, ← Real.exp_add, show β * t + -β * t = 0 by ring, Real.exp_zero, one_mul] at h2
    calc ‖u (n + 1) t - u n t‖ ≤ Real.exp (β * t) * ((1 / 2) ^ n * C) := h2
      _ ≤ Real.exp (β * T) * ((1 / 2) ^ n * C) := by gcongr; exact ht.2
      _ = K * (1 / 2) ^ n := by simp only [K]; ring
  have hconv : ∀ t ∈ Icc 0 T, ∃ l : E, Tendsto (fun n ↦ u n t) atTop (𝓝 l) := fun t ht ↦
    cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1 / 2) K (by norm_num) fun n ↦ hstep_norm n t ht)
  classical
  let x : ℝ → E := fun t ↦ if ht : t ∈ Icc 0 T then (hconv t ht).choose else 0
  have hx_tendsto : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ u n t) atTop (𝓝 (x t)) := fun t ht ↦ by
    simp only [x]; split_ifs; exact (hconv t ht).choose_spec
  have hx_dist : ∀ n, ∀ t ∈ Icc 0 T, dist (u n t) (x t) ≤ 2 * K * (1 / 2) ^ n := by
    intro n t ht
    have h1 := dist_le_of_le_geometric_of_tendsto (1 / 2) K (by norm_num)
      (fun m ↦ hstep_norm m t ht) (hx_tendsto t ht) n
    norm_num at h1; linarith
  have hunif : TendstoUniformlyOn u x atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hpow : Tendsto (fun n : ℕ ↦ 2 * K * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (2 * K)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
    rw [dist_comm]
    have hεn : 2 * K * (1 / 2 : ℝ) ^ n < ε := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1
    exact (hx_dist n t ht).trans_lt hεn
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    hunif.continuousOn (Eventually.of_forall hu_cont).frequently
  refine ⟨x, hx_cont, fun t ht ↦ ?_⟩
  have hGx_int := ((hG_comp hx_cont).mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα
  have hlim_rhs : Tendsto (fun n ↦ u (n + 1) t) atTop
      (𝓝 (f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s)) t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow : Tendsto (fun n : ℕ ↦
        (L * (2 * K * (1 / 2 : ℝ) ^ n)) * t ^ α / Real.Gamma (α + 1)) atTop (𝓝 0) := by
      simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (2 * K)).const_mul L).mul_const (t ^ α)).div_const
        (Real.Gamma (α + 1))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hGn_int := ((hG_comp (hu_cont n)).mono
      (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα
    rw [dist_eq_norm]
    have hdiff : u (n + 1) t - (f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s)) t) =
        riemannLiouvilleIntegral α 0 (fun s ↦ G s (u n s) - G s (x s)) t := by
      change (f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (u n s)) t) -
        (f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s)) t) = _
      rw [add_sub_add_left_eq_sub, ← riemannLiouvilleIntegral_sub hGn_int hGx_int]; rfl
    rw [hdiff]
    have hnorm_bd : ‖riemannLiouvilleIntegral α 0 (fun s ↦ G s (u n s) - G s (x s)) t‖ ≤
        (L * (2 * K * (1 / 2) ^ n)) * t ^ α / Real.Gamma (α + 1) := by
      simpa only [sub_zero] using norm_riemannLiouvilleIntegral_le hα ht.1 fun s hs ↦ by
        have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        exact (hLip s hs_mem _ _).trans
          (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hx_dist n s hs_mem) hL)
    have hΓ1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hεn : (L * (2 * K * (1 / 2 : ℝ) ^ n)) * t ^ α / Real.Gamma (α + 1) < ε := by
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hL
        (by positivity)) (Real.rpow_nonneg ht.1 _)) hΓ1.le)] at h1
      exact h1
    exact hnorm_bd.trans_lt hεn
  exact tendsto_nhds_unique ((hx_tendsto t ht).comp (tendsto_add_atTop_nat 1)) hlim_rhs

private lemma existsUnique_volterra_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {α : ℝ} {G : ℝ → E → E} {f : ℝ → E}
    (hα : 0 < α) (hf : ContinuousOn f (Ici 0))
    (hG_cont : ContinuousOn (Function.uncurry G) (Ici 0 ×ˢ univ))
    (hLip : ∀ T ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ u v, ‖G t u - G t v‖ ≤ L * ‖u - v‖) :
    ∃ x : ℝ → E,
      (ContinuousOn x (Ici 0) ∧
        ∀ t ≥ (0 : ℝ), x t = f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s)) t) ∧
      ∀ y : ℝ → E,
        (ContinuousOn y (Ici 0) ∧
          ∀ t ≥ (0 : ℝ), y t = f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (y s)) t) →
        ∀ t ≥ (0 : ℝ), y t = x t := by
  have hloc : ∀ n : ℕ, ∃ x : ℝ → E, ContinuousOn x (Icc 0 (n : ℝ)) ∧
      ∀ t ∈ Icc 0 (n : ℝ), x t = f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s)) t := by
    intro n
    obtain ⟨L, hL, hLip_n⟩ := hLip n (Nat.cast_nonneg n)
    exact exists_volterra_on_Icc hα (Nat.cast_nonneg n) hL (hf.mono Icc_subset_Ici_self)
      (hG_cont.mono (prod_mono Icc_subset_Ici_self subset_rfl)) hLip_n
  classical
  let sol : ℕ → ℝ → E := fun n ↦ (hloc n).choose
  have hsol_cont : ∀ n : ℕ, ContinuousOn (sol n) (Icc 0 (n : ℝ)) := fun n ↦ (hloc n).choose_spec.1
  have hsol_eq : ∀ n : ℕ, ∀ t ∈ Icc 0 (n : ℝ),
      sol n t = f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (sol n s)) t :=
    fun n ↦ (hloc n).choose_spec.2
  have hG_comp : ∀ {T : ℝ} {v : ℝ → E}, ContinuousOn v (Icc 0 T) →
      ContinuousOn (fun s ↦ G s (v s)) (Icc 0 T) := fun hv ↦
    hG_cont.comp (continuousOn_id.prodMk hv) (fun s hs ↦ ⟨hs.1, trivial⟩)
  have hagree : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc 0 (m : ℝ), sol m t = sol n t := by
    intro m n hmn
    obtain ⟨L, hL, hLip_m⟩ := hLip m (Nat.cast_nonneg m)
    have hsub : Icc (0 : ℝ) m ⊆ Icc 0 n := Icc_subset_Icc_right (Nat.cast_le.mpr hmn)
    exact volterra_unique_on_Icc hα (Nat.cast_nonneg m) hL hLip_m (hsol_cont m)
      ((hsol_cont n).mono hsub) (hG_comp (hsol_cont m)) (hG_comp ((hsol_cont n).mono hsub))
      (hsol_eq m) (fun t ht ↦ hsol_eq n t (hsub ht))
  let x : ℝ → E := fun t ↦ sol (Nat.ceil (max t 0) + 1) t
  have hx_eqOn : ∀ N : ℕ, EqOn x (sol N) (Icc 0 (N : ℝ)) := by
    intro N t ht
    simp only [x, max_eq_left ht.1]
    have ht_le : t ≤ ((Nat.ceil t + 1 : ℕ) : ℝ) := (Nat.le_ceil t).trans (by push_cast; linarith)
    rcases le_total (Nat.ceil t + 1) N with hMN | hNM
    · exact hagree _ N hMN t ⟨ht.1, ht_le⟩
    · exact (hagree N _ hNM t ht).symm
  have hx_cont : ContinuousOn x (Ici 0) := by
    intro t ht
    set N : ℕ := Nat.ceil t + 1
    have ht_lt : t < (N : ℝ) := by have := Nat.le_ceil t; push_cast [N]; linarith
    have hnhds : Icc (0 : ℝ) N ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Iio (N : ℝ), isOpen_Iio, ht_lt, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩
    exact ((hsol_cont N t ⟨ht, ht_lt.le⟩).congr (hx_eqOn N)
      (hx_eqOn N ⟨ht, ht_lt.le⟩)).mono_of_mem_nhdsWithin hnhds
  have hx_eq : ∀ t ≥ (0 : ℝ),
      x t = f t + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s)) t := by
    intro t ht
    set N : ℕ := Nat.ceil t + 1
    have ht_le : t ≤ (N : ℝ) := (Nat.le_ceil t).trans (by push_cast [N]; linarith)
    rw [hx_eqOn N ⟨ht, ht_le⟩, hsol_eq N t ⟨ht, ht_le⟩]
    congr 1
    exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      rw [hx_eqOn N ⟨hs.1.le, hs.2.le.trans ht_le⟩]
  refine ⟨x, ⟨hx_cont, hx_eq⟩, fun y ⟨hy_cont, hy_eq⟩ t ht ↦ ?_⟩
  obtain ⟨L, hL, hLip_t⟩ := hLip t ht
  exact volterra_unique_on_Icc hα ht hL hLip_t
    (hy_cont.mono Icc_subset_Ici_self) (hx_cont.mono Icc_subset_Ici_self)
    (hG_comp (hy_cont.mono Icc_subset_Ici_self)) (hG_comp (hx_cont.mono Icc_subset_Ici_self))
    (fun s hs ↦ hy_eq s hs.1) (fun s hs ↦ hx_eq s hs.1) t ⟨ht, le_rfl⟩

/-- Global existence and uniqueness on $[0, \infty)$ for the Banach-space forcing Volterra
integral equation Eq. \eqref{SVIE} with globally Lipschitz nonlinearity $g$ and continuous forcing
$f$. -/
theorem existsUnique_isForcingVolterraSol_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α : ℝ} {g : E → E} {f : ℝ → E}
    (hα : α ∈ Ioo 0 1) (hf : ContinuousOn f (Ici 0))
    (hg : ∃ L ≥ (0 : ℝ), ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) :
    ∃ x : ℝ → E, IsForcingVolterraSol α g f x ∧
      ∀ y, IsForcingVolterraSol α g f y → ∀ t ≥ (0 : ℝ), y t = x t := by
  obtain ⟨L, hL, hLip⟩ := hg
  have hg_cont : Continuous g := Metric.continuous_iff.mpr fun u ε hε ↦
    ⟨ε / (L + 1), by positivity, fun v hv ↦ by
      rw [dist_eq_norm] at hv ⊢
      calc ‖g v - g u‖ ≤ L * ‖v - u‖ := hLip v u
        _ ≤ (L + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hv (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)⟩
  obtain ⟨x, hx, huniq⟩ := existsUnique_volterra_global hα.1 hf (G := fun (_ : ℝ) (u : E) ↦ g u)
    (hg_cont.comp continuous_snd).continuousOn (fun _ _ ↦ ⟨L, hL, fun _ _ u v ↦ hLip u v⟩)
  exact ⟨x, isForcingVolterraSol_iff.mpr hx, fun y hy ↦ huniq y (isForcingVolterraSol_iff.mp hy)⟩

/-- Global existence and uniqueness on $[0, \infty)$ for non-autonomous scalar Caputo FDEs with
continuous vector field $G(t, u)$ that is locally-in-time uniformly Lipschitz in $u$. -/
theorem existsUnique_isNonAutonomousCaputoSol_of_lipschitz {α x₀ : ℝ} {G : ℝ → ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hG_cont : ContinuousOn (Function.uncurry G) (Ici 0 ×ˢ univ))
    (hLip : ∀ T ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ u v, |G t u - G t v| ≤ L * |u - v|) :
    ∃ x : ℝ → ℝ, IsNonAutonomousCaputoSol α G x₀ x ∧
      ∀ y, IsNonAutonomousCaputoSol α G x₀ y → ∀ t ≥ (0 : ℝ), y t = x t := by
  obtain ⟨x, hx, huniq⟩ := existsUnique_volterra_global hα.1 (f := fun _ ↦ x₀) continuousOn_const
    hG_cont fun T hT ↦ by
      obtain ⟨L, hL, h⟩ := hLip T hT
      exact ⟨L, hL, fun t ht u v ↦ by simpa [Real.norm_eq_abs] using h t ht u v⟩
  exact ⟨x, isNonAutonomousCaputoSol_iff.mpr hx,
    fun y hy ↦ huniq y (isNonAutonomousCaputoSol_iff.mp hy)⟩

/-! ### Part 2: Variation of Constants Formula (Cong & Tuan, Lemma 3.1) -/

/-- Explicit integral representation of the Mittag-Leffler Prabhakar integral
$\mathbf{E}_{\alpha, \alpha, -\gamma, 0+}^1 h(t)$. -/
theorem prabhakarIntegral_mittagLeffler_eq (α γ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    prabhakarIntegral α α (-γ) 1 0 h t =
      ∫ s in Ioo 0 t,
        ((t - s) ^ (α - 1) * Real.mittagLeffler α α (-γ * (t - s) ^ α)) * h s := by
  simp only [prabhakarIntegral_def, Real.prabhakarKernel_def, Real.prabhakar_one_gamma, smul_eq_mul]

/-- Nonnegativity of the Prabhakar integral $\mathbf{E}_{\alpha, \alpha, -\gamma, 0+}^1 h(t)$ when
$\alpha \in (0, 1)$, $\gamma \ge 0$, and $h \ge 0$ on $(0, t)$. -/
theorem prabhakarIntegral_mittagLeffler_nonneg {α γ t : ℝ} {h : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hγ : 0 ≤ γ) (hh : ∀ s ∈ Ioo 0 t, 0 ≤ h s) :
    0 ≤ prabhakarIntegral α α (-γ) 1 0 h t := by
  rw [prabhakarIntegral_mittagLeffler_eq]
  refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
  have hts : 0 < t - s := sub_pos.mpr hs.2
  have hml : 0 ≤ Real.mittagLeffler α α (-γ * (t - s) ^ α) := by
    rw [neg_mul]
    exact ProbabilityTheory.mittagLeffler_neg_nonneg ⟨hα.1, hα.2.le⟩
      (mul_nonneg hγ (Real.rpow_nonneg hts.le α))
  exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hts _).le hml) (hh s hs)

/-- Nonpositivity of the Prabhakar integral $\mathbf{E}_{\alpha, \alpha, -\gamma, 0+}^1 h(t)$ when
$\alpha \in (0, 1)$, $\gamma \ge 0$, and $h \le 0$ on $(0, t)$. -/
theorem prabhakarIntegral_mittagLeffler_nonpos {α γ t : ℝ} {h : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hγ : 0 ≤ γ) (hh : ∀ s ∈ Ioo 0 t, h s ≤ 0) :
    prabhakarIntegral α α (-γ) 1 0 h t ≤ 0 := by
  have hneg := prabhakarIntegral_mittagLeffler_nonneg hα hγ (h := -h) (t := t)
    (fun s hs ↦ neg_nonneg.mpr (hh s hs))
  rw [prabhakarIntegral_neg] at hneg; linarith

/-- Variation of constants formula (Cong & Tuan, Lemma 3.1) for the linear scalar Volterra integral
equation $y(t) = \zeta + I^\alpha_{0+}(-\gamma y + h)(t)$ on $[0, T]$. -/
theorem variation_of_constants {α γ ζ T : ℝ} {y h : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hT : 0 ≤ T)
    (hy_cont : ContinuousOn y (Icc 0 T)) (hh_cont : ContinuousOn h (Icc 0 T))
    (hy : ∀ t ∈ Icc 0 T,
      y t = ζ + riemannLiouvilleIntegral α 0 (fun s ↦ -γ * y s + h s) t) :
    ∀ t ∈ Icc 0 T,
      y t = Real.mittagLefflerOne α (-γ * t ^ α) * ζ +
        prabhakarIntegral α α (-γ) 1 0 h t := by
  let v : ℝ → ℝ := fun t ↦
    Real.mittagLefflerOne α (-γ * t ^ α) * ζ + prabhakarIntegral α α (-γ) 1 0 h t
  have hE_cont : ContinuousOn (fun t : ℝ ↦ Real.mittagLefflerOne α (-γ * t ^ α)) (Icc 0 T) :=
    ((Real.contDiff_mittagLefflerOne hα.1).continuous.comp
      (continuous_const.mul (Real.continuous_rpow_const hα.1.le))).continuousOn
  have hP_cont : ContinuousOn (prabhakarIntegral α α (-γ) 1 0 h) (Icc 0 T) :=
    continuousOn_prabhakarIntegral hα.1 hα.1 hT hh_cont
  have hv_cont : ContinuousOn v (Icc 0 T) := (hE_cont.mul continuousOn_const).add hP_cont
  have hv_eq : ∀ t ∈ Icc 0 T,
      v t = ζ + riemannLiouvilleIntegral α 0 (fun s ↦ -γ * v s + h s) t := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | ht_pos
    · subst h0
      simp only [v, Real.zero_rpow hα.1.ne', mul_zero, Real.mittagLefflerOne_zero, one_mul,
        prabhakarIntegral_same, add_zero, riemannLiouvilleIntegral_same]
    · have hE_int := (hE_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα.1
      have hP_int := (hP_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα.1
      have hh_int := (hh_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα.1
      have hsplit : riemannLiouvilleIntegral α 0 (fun s ↦ -γ * v s + h s) t =
          (-γ * ζ) * riemannLiouvilleIntegral α 0
            (fun s ↦ Real.mittagLefflerOne α (-γ * s ^ α)) t +
          (-γ) * riemannLiouvilleIntegral α 0 (prabhakarIntegral α α (-γ) 1 0 h) t +
          riemannLiouvilleIntegral α 0 h t := by
        have hfun : (fun s ↦ -γ * v s + h s) =
            (((-γ * ζ) • fun s ↦ Real.mittagLefflerOne α (-γ * s ^ α)) +
              ((-γ) • prabhakarIntegral α α (-γ) 1 0 h)) + h := by
          ext s; simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hfun, riemannLiouvilleIntegral_add ((hE_int.smul _).add (hP_int.smul _)) hh_int,
          riemannLiouvilleIntegral_add (hE_int.smul _) (hP_int.smul _),
          riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_const_smul]
        simp only [smul_eq_mul]
      have hterm1 : (-γ * ζ) * riemannLiouvilleIntegral α 0
            (fun s ↦ Real.mittagLefflerOne α (-γ * s ^ α)) t =
          Real.mittagLefflerOne α (-γ * t ^ α) * ζ - ζ := by
        have hcongr : riemannLiouvilleIntegral α 0
            (fun s ↦ Real.mittagLefflerOne α (-γ * s ^ α)) t =
            prabhakarIntegral α α (-γ) 0 0 (fun s ↦ Real.prabhakarKernel α 1 (-γ) 1 (s - 0)) t := by
          rw [prabhakarIntegral_zero_gamma]
          refine riemannLiouvilleIntegral_congr fun s _ ↦ by
            simp only [sub_zero, Real.prabhakarKernel_def, sub_self, Real.rpow_zero, one_mul,
              Real.prabhakar_one_gamma, Real.mittagLefflerOne_def]
        rw [hcongr, prabhakarIntegral_prabhakarKernel_sub hα.1 hα.1 zero_lt_one ht_pos,
          zero_add, sub_zero, Real.prabhakarKernel_def, add_sub_cancel_right,
          Real.prabhakar_one_gamma]
        have hshift := Real.mul_mittagLeffler_add_left hα.1 1 (-γ * t ^ α)
        rw [Real.Gamma_one, inv_one, ← Real.mittagLefflerOne_def] at hshift
        rw [show (-γ * ζ) * (t ^ α * Real.mittagLeffler α (α + 1) (-γ * t ^ α)) =
          ζ * ((-γ * t ^ α) * Real.mittagLeffler α (α + 1) (-γ * t ^ α)) by ring, hshift]
        ring
      have hterm2 : (-γ) * riemannLiouvilleIntegral α 0 (prabhakarIntegral α α (-γ) 1 0 h) t +
            riemannLiouvilleIntegral α 0 h t = prabhakarIntegral α α (-γ) 1 0 h t := by
        have hsemi : riemannLiouvilleIntegral α 0 (prabhakarIntegral α α (-γ) 1 0 h) t =
            prabhakarIntegral α (α + α) (-γ) 1 0 h t := by
          rw [← prabhakarIntegral_zero_gamma α α (-γ) 0 (prabhakarIntegral α α (-γ) 1 0 h) t,
            prabhakarIntegral_prabhakarIntegral hα.1 hα.1 hα.1 hh_cont ht, zero_add]
        rw [hsemi, prabhakarIntegral_def, riemannLiouvilleIntegral_def, prabhakarIntegral_def]
        have hint1 : IntegrableOn
            (fun s ↦ (-γ) * (Real.prabhakarKernel α (α + α) (-γ) 1 (t - s) * h s)) (Ioo 0 t) := by
          have h0 : IntegrableOn
              (fun s ↦ Real.prabhakarKernel α (α + α) (-γ) 1 (t - s) * h s) (Ioo 0 t) := by
            simpa only [smul_eq_mul] using
              integrableOn_prabhakarKernel_smul_of_continuousOn (ω := -γ) (γ := 1)
                hα.1 (add_pos hα.1 hα.1) (hh_cont.mono (Icc_subset_Icc_right ht.2))
          exact h0.const_mul (-γ)
        have hint2 : IntegrableOn
            (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * h s) (Ioo 0 t) := by
          simpa only [riemannLiouvilleIntegrable_iff, smul_eq_mul] using hh_int
        simp only [smul_eq_mul]
        rw [← integral_const_mul, ← integral_add hint1 hint2]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        set r : ℝ := t - s
        have hr : 0 < r := sub_pos.mpr hs.2
        have hker : (-γ) * Real.prabhakarKernel α (α + α) (-γ) 1 r +
            r ^ (α - 1) / Real.Gamma α = Real.prabhakarKernel α α (-γ) 1 r := by
          simp only [Real.prabhakarKernel_def, Real.prabhakar_one_gamma]
          have hpow : r ^ (α + α - 1) = r ^ (α - 1) * r ^ α := by
            rw [← Real.rpow_add hr]; congr 1; ring
          have hshift := Real.mul_mittagLeffler_add_left hα.1 α (-γ * r ^ α)
          rw [hpow, div_eq_mul_inv,
            show (-γ) * (r ^ (α - 1) * r ^ α * Real.mittagLeffler α (α + α) (-γ * r ^ α)) +
              r ^ (α - 1) * (Real.Gamma α)⁻¹ =
              r ^ (α - 1) * ((-γ * r ^ α) * Real.mittagLeffler α (α + α) (-γ * r ^ α) +
                (Real.Gamma α)⁻¹) by ring, hshift]
          ring
        rw [← hker]; ring
      rw [hsplit, hterm1, add_assoc, hterm2]; simp only [v]; ring
  exact volterra_unique_on_Icc hα.1 hT (abs_nonneg γ)
    (G := fun s u ↦ -γ * u + h s) (f := fun _ ↦ ζ)
    (fun s _ u₁ u₂ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show -γ * u₁ + h s - (-γ * u₂ + h s) = -γ * (u₁ - u₂) by ring, abs_mul, abs_neg])
    hy_cont hv_cont ((continuousOn_const.mul hy_cont).add hh_cont)
    ((continuousOn_const.mul hv_cont).add hh_cont) hy hv_eq

/-! ### Part 3: Cong & Tuan Comparison Theorem (Theorem 4.1) and Barriers -/

/-- Cong & Tuan comparison lower bound (Theorem 4.1): if $x_1, x_2$ solve the same non-autonomous
scalar Volterra integral equation on $[0, T]$ with $\eta_1 < \eta_2$ and one-sided Lipschitz
bound $G(s, x_2(s)) - G(s, x_1(s)) \ge -L (x_2(s) - x_1(s))$ whenever $x_1(s) \le x_2(s)$, then
$x_2(t) - x_1(t) \ge E_\alpha(-L t^\alpha)(\eta_2 - \eta_1)$ for all $t \in [0, T]$. -/
theorem volterra_comparison_lower_bound {α T L η₁ η₂ : ℝ} {G : ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hT : 0 ≤ T) (hL : 0 ≤ L) (hη : η₁ < η₂)
    (hx₁_cont : ContinuousOn x₁ (Icc 0 T)) (hx₂_cont : ContinuousOn x₂ (Icc 0 T))
    (hGx₁ : ContinuousOn (fun s ↦ G s (x₁ s)) (Icc 0 T))
    (hGx₂ : ContinuousOn (fun s ↦ G s (x₂ s)) (Icc 0 T))
    (hx₁ : ∀ t ∈ Icc 0 T, x₁ t = η₁ + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x₁ s)) t)
    (hx₂ : ∀ t ∈ Icc 0 T, x₂ t = η₂ + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x₂ s)) t)
    (hLip : ∀ s ∈ Icc 0 T, x₁ s ≤ x₂ s → -L * (x₂ s - x₁ s) ≤ G s (x₂ s) - G s (x₁ s)) :
    ∀ t ∈ Icc 0 T, Real.mittagLefflerOne α (-L * t ^ α) * (η₂ - η₁) ≤ x₂ t - x₁ t := by
  let w : ℝ → ℝ := fun t ↦ x₂ t - x₁ t
  let h : ℝ → ℝ := fun s ↦ G s (x₂ s) - G s (x₁ s) + L * w s
  have hw_cont : ContinuousOn w (Icc 0 T) := hx₂_cont.sub hx₁_cont
  have hh_cont : ContinuousOn h (Icc 0 T) := (hGx₂.sub hGx₁).add (continuousOn_const.mul hw_cont)
  have hw_eq : ∀ t ∈ Icc 0 T,
      w t = (η₂ - η₁) + riemannLiouvilleIntegral α 0 (fun s ↦ -L * w s + h s) t := by
    intro t ht
    have h1 := (hGx₁.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα.1
    have h2 := (hGx₂.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα.1
    have hfun : (fun s ↦ -L * w s + h s) = (fun s ↦ G s (x₂ s)) - (fun s ↦ G s (x₁ s)) := by
      ext s; simp only [h, w, Pi.sub_apply]; ring
    rw [hfun, riemannLiouvilleIntegral_sub h2 h1]; simp only [w, hx₁ t ht, hx₂ t ht]; ring
  have hvoc := variation_of_constants hα hT hw_cont hh_cont hw_eq
  have hpos_all : ∀ t ∈ Icc 0 T, 0 < w t := by
    by_contra hneg; push Not at hneg
    set S : Set ℝ := {t ∈ Icc 0 T | w t ≤ 0}
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    have hS_closed : IsClosed S :=
      hw_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set t₀ : ℝ := sInf S
    have ht₀ : t₀ ∈ S := hS_closed.csInf_mem hneg hS_bdd
    have hP := prabhakarIntegral_mittagLeffler_nonneg hα hL (h := h) (t := t₀) fun s hs ↦ by
      have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht₀.1.2⟩
      have hws : 0 < w s := by
        by_contra hle; exact not_le.mpr hs.2 (csInf_le hS_bdd ⟨hs_Icc, not_lt.mp hle⟩)
      have := hLip s hs_Icc (by simp only [w] at hws; linarith)
      simp only [h, w]; linarith
    have hE : 0 < Real.mittagLefflerOne α (-L * t₀ ^ α) := by
      rw [neg_mul]; exact mittagLefflerOne_neg_pos hα.1 hα.2
        (mul_nonneg hL (Real.rpow_nonneg ht₀.1.1 α))
    have := hvoc t₀ ht₀.1
    linarith [ht₀.2, mul_pos hE (sub_pos.mpr hη)]
  intro t ht
  change _ ≤ w t
  rw [hvoc t ht]
  have hP := prabhakarIntegral_mittagLeffler_nonneg hα hL (h := h) (t := t) fun s hs ↦ by
    have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have := hLip s hs_Icc (by have := hpos_all s hs_Icc; simp only [w] at this; linarith)
    simp only [h, w]; linarith
  linarith

/-- Strict non-intersection corollary of `volterra_comparison_lower_bound`. -/
theorem volterra_comparison_strict {α T L η₁ η₂ : ℝ} {G : ℝ → ℝ → ℝ} {x₁ x₂ : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hT : 0 ≤ T) (hL : 0 ≤ L) (hη : η₁ < η₂)
    (hx₁_cont : ContinuousOn x₁ (Icc 0 T)) (hx₂_cont : ContinuousOn x₂ (Icc 0 T))
    (hGx₁ : ContinuousOn (fun s ↦ G s (x₁ s)) (Icc 0 T))
    (hGx₂ : ContinuousOn (fun s ↦ G s (x₂ s)) (Icc 0 T))
    (hx₁ : ∀ t ∈ Icc 0 T, x₁ t = η₁ + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x₁ s)) t)
    (hx₂ : ∀ t ∈ Icc 0 T, x₂ t = η₂ + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x₂ s)) t)
    (hLip : ∀ s ∈ Icc 0 T, x₁ s ≤ x₂ s → -L * (x₂ s - x₁ s) ≤ G s (x₂ s) - G s (x₁ s)) :
    ∀ t ∈ Icc 0 T, x₁ t < x₂ t := fun t ht ↦ by
  have hbd := volterra_comparison_lower_bound hα hT hL hη hx₁_cont hx₂_cont hGx₁ hGx₂ hx₁ hx₂
    hLip t ht
  have hE : 0 < Real.mittagLefflerOne α (-L * t ^ α) := by
    rw [neg_mul]; exact mittagLefflerOne_neg_pos hα.1 hα.2 (mul_nonneg hL (Real.rpow_nonneg ht.1 α))
  linarith [mul_pos hE (sub_pos.mpr hη)]

/-- Constant upper barrier for scalar Volterra equations: if $\eta \le M$, $G(s, M) \le 0$, and
$|G(s, x(s)) - G(s, M)| \le L |x(s) - M|$ on $[0, T]$, then $x(t) \le M$ on $[0, T]$. -/
theorem volterra_upper_barrier {α T L η M : ℝ} {G : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hT : 0 ≤ T) (hL : 0 ≤ L) (hη : η ≤ M)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hGx : ContinuousOn (fun s ↦ G s (x s)) (Icc 0 T))
    (hx : ∀ t ∈ Icc 0 T, x t = η + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s)) t)
    (hGM : ∀ s ∈ Icc 0 T, G s M ≤ 0)
    (hLip : ∀ s ∈ Icc 0 T, |G s (x s) - G s M| ≤ L * |x s - M|) :
    ∀ t ∈ Icc 0 T, x t ≤ M := by
  let w : ℝ → ℝ := fun t ↦ M - x t
  let h : ℝ → ℝ := fun s ↦ -G s (x s) + L * (M - x s)
  let z : ℝ → ℝ := fun t ↦ max (x t - M) 0
  have hw_cont : ContinuousOn w (Icc 0 T) := continuousOn_const.sub hx_cont
  have hh_cont : ContinuousOn h (Icc 0 T) :=
    hGx.neg.add (continuousOn_const.mul (continuousOn_const.sub hx_cont))
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    ContinuousOn.sup (hx_cont.sub continuousOn_const) continuousOn_const
  have hw_eq : ∀ t ∈ Icc 0 T,
      w t = (M - η) + riemannLiouvilleIntegral α 0 (fun s ↦ -L * w s + h s) t := fun t ht ↦ by
    have hfun : (fun s ↦ -L * w s + h s) = -(fun s ↦ G s (x s)) := by
      ext s; simp only [w, h, Pi.neg_apply]; ring
    rw [hfun, riemannLiouvilleIntegral_neg]; simp only [w, hx t ht]; ring
  have hvoc := variation_of_constants hα hT hw_cont hh_cont hw_eq
  have hh_lb : ∀ s ∈ Icc 0 T, 0 ≤ h s + 2 * L * z s := fun s hs ↦ by
    have hl := (abs_le.mp (hLip s hs)).2
    have hgm := hGM s hs
    by_cases hle : x s ≤ M
    · rw [abs_of_nonpos (by linarith)] at hl
      simp only [h, z, max_eq_right (by linarith : x s - M ≤ 0)]; linarith
    · push Not at hle
      rw [abs_of_pos (by linarith)] at hl
      simp only [h, z, max_eq_left (by linarith : 0 ≤ x s - M)]; linarith
  have hz_le_P : ∀ t ∈ Icc 0 T, z t ≤ 2 * L * prabhakarIntegral α α (-L) 1 0 z t := fun t ht ↦ by
    have hsum := prabhakarIntegral_mittagLeffler_nonneg hα hL (t := t)
      (h := fun s ↦ h s + 2 * L * z s) (fun s hs ↦ hh_lb s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    have hint_h := integrableOn_prabhakarKernel_smul_of_continuousOn (ω := -L) (γ := 1)
      hα.1 hα.1 (hh_cont.mono (Icc_subset_Icc_right ht.2))
    have hint_z := integrableOn_prabhakarKernel_smul_of_continuousOn (ω := -L) (γ := 1)
      hα.1 hα.1 (hz_cont.mono (Icc_subset_Icc_right ht.2))
    have hint_2Lz : IntegrableOn
        (fun u ↦ Real.prabhakarKernel α α (-L) 1 (t - u) • ((2 * L) • z) u) (Ioo 0 t) := by
      have h1 : IntegrableOn
          ((2 * L) • fun u ↦ Real.prabhakarKernel α α (-L) 1 (t - u) • z u) (Ioo 0 t) :=
        hint_z.smul (2 * L)
      refine h1.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hadd : prabhakarIntegral α α (-L) 1 0 (fun s ↦ h s + 2 * L * z s) t =
        prabhakarIntegral α α (-L) 1 0 h t + 2 * L * prabhakarIntegral α α (-L) 1 0 z t := by
      have : (fun s ↦ h s + 2 * L * z s) = h + (2 * L) • z := by
        ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [this, prabhakarIntegral_add hint_h hint_2Lz, prabhakarIntegral_const_smul, smul_eq_mul]
    rw [hadd] at hsum
    have hE_nn : 0 ≤ Real.mittagLefflerOne α (-L * t ^ α) * (M - η) := by
      refine mul_nonneg ?_ (sub_nonneg.mpr hη)
      rw [neg_mul]
      exact (mittagLefflerOne_neg_pos hα.1 hα.2 (mul_nonneg hL (Real.rpow_nonneg ht.1 α))).le
    have hP_nn := prabhakarIntegral_mittagLeffler_nonneg hα hL (t := t) (h := z)
      (fun _ _ ↦ le_max_right _ _)
    have hw_eq' := hvoc t ht
    exact max_le (by simp only [w] at hw_eq'; linarith) (by positivity)
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((Real.contDiff_mittagLeffler hα.1 α).continuous.comp
      (continuous_const.mul (Real.continuous_rpow_const hα.1.le))).continuousOn (s := Icc 0 T))
  set K : ℝ := max K₀ 0
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα.1
  set C : ℝ := 2 * L * K * Real.Gamma α
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hL) (le_max_right _ _))
    hΓ.le
  have hz_le_RL : ∀ t ∈ Icc 0 T, z t ≤ C * riemannLiouvilleIntegral α 0 z t := fun t ht ↦ by
    have hP_le : prabhakarIntegral α α (-L) 1 0 z t ≤
        K * Real.Gamma α * riemannLiouvilleIntegral α 0 z t := by
      rw [prabhakarIntegral_mittagLeffler_eq, riemannLiouvilleIntegral_def, ← integral_const_mul]
      have hint_l : IntegrableOn
          (fun s ↦ ((t - s) ^ (α - 1) * Real.mittagLeffler α α (-L * (t - s) ^ α)) * z s)
          (Ioo 0 t) := by
        simpa only [Real.prabhakarKernel_def, Real.prabhakar_one_gamma, smul_eq_mul] using
          integrableOn_prabhakarKernel_smul_of_continuousOn (ρ := α) (μ := α) (ω := -L) (γ := 1)
            hα.1 hα.1 (hz_cont.mono (Icc_subset_Icc_right ht.2))
      have hint_r : IntegrableOn
          (fun s ↦ K * Real.Gamma α * (((t - s) ^ (α - 1) / Real.Gamma α) * z s)) (Ioo 0 t) := by
        have h0 : IntegrableOn (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * z s) (Ioo 0 t) := by
          simpa only [riemannLiouvilleIntegrable_iff, smul_eq_mul] using
            (hz_cont.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα.1
        exact h0.const_mul (K * Real.Gamma α)
      simp only [smul_eq_mul]
      refine setIntegral_mono_on hint_l hint_r measurableSet_Ioo fun s hs ↦ ?_
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hml_le : Real.mittagLeffler α α (-L * (t - s) ^ α) ≤ K :=
        (le_abs_self _).trans ((hK₀ (t - s) ⟨hts.le, by linarith [hs.1, ht.2]⟩).trans
          (le_max_left K₀ 0))
      rw [show K * Real.Gamma α * ((t - s) ^ (α - 1) / Real.Gamma α * z s) =
        ((t - s) ^ (α - 1) * K) * z s by field_simp]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hml_le (Real.rpow_pos_of_pos hts _).le) (le_max_right _ _)
    calc z t ≤ 2 * L * prabhakarIntegral α α (-L) 1 0 z t := hz_le_P t ht
      _ ≤ 2 * L * (K * Real.Gamma α * riemannLiouvilleIntegral α 0 z t) :=
          mul_le_mul_of_nonneg_left hP_le (by positivity)
      _ = C * riemannLiouvilleIntegral α 0 z t := by simp only [C]; ring
  obtain ⟨β, hβ_pos, hCβ⟩ := exists_bielecki_beta hα.1 hC_nn
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-β * t) * z t
  have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hz_cont
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hψ_cont
  set S : ℝ := ψ t₀
  have hS_nn : 0 ≤ S := mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
  have hRL_bd : Real.exp (-β * t₀) * riemannLiouvilleIntegral α 0 z t₀ ≤ S / β ^ α := by
    have h1 := bielecki_riemannLiouville_bound hα.1 hβ_pos ht₀_mem.1 hS_nn
      ((hz_cont.mono (Icc_subset_Icc_right ht₀_mem.2)).riemannLiouvilleIntegrable hα.1)
      fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact ht₀_max ⟨hs.1.le, hs.2.le.trans ht₀_mem.2⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg
      (riemannLiouvilleIntegral_nonneg hα.1 (fun _ _ ↦ le_max_right _ _))] at h1
  have hS_zero : S ≤ 0 := by
    have h1 : S ≤ (1 / 2) * S := calc
      S = Real.exp (-β * t₀) * z t₀ := rfl
      _ ≤ Real.exp (-β * t₀) * (C * riemannLiouvilleIntegral α 0 z t₀) :=
          mul_le_mul_of_nonneg_left (hz_le_RL t₀ ht₀_mem) (Real.exp_pos _).le
      _ = C * (Real.exp (-β * t₀) * riemannLiouvilleIntegral α 0 z t₀) := by ring
      _ ≤ C * (S / β ^ α) := mul_le_mul_of_nonneg_left hRL_bd hC_nn
      _ = (C / β ^ α) * S := by ring
      _ ≤ (1 / 2) * S := mul_le_mul_of_nonneg_right hCβ hS_nn
    linarith
  intro t ht
  have hz0 : z t ≤ 0 := nonpos_of_mul_nonpos_right ((ht₀_max ht).trans hS_zero) (Real.exp_pos _)
  linarith [le_max_left (x t - M) 0]

/-- Constant lower barrier for scalar Volterra equations: if $M \le \eta$, $0 \le G(s, M)$, and
$|G(s, x(s)) - G(s, M)| \le L |x(s) - M|$ on $[0, T]$, then $M \le x(t)$ on $[0, T]$. -/
theorem volterra_lower_barrier {α T L η M : ℝ} {G : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hT : 0 ≤ T) (hL : 0 ≤ L) (hη : M ≤ η)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hGx : ContinuousOn (fun s ↦ G s (x s)) (Icc 0 T))
    (hx : ∀ t ∈ Icc 0 T, x t = η + riemannLiouvilleIntegral α 0 (fun s ↦ G s (x s)) t)
    (hGM : ∀ s ∈ Icc 0 T, 0 ≤ G s M)
    (hLip : ∀ s ∈ Icc 0 T, |G s (x s) - G s M| ≤ L * |x s - M|) :
    ∀ t ∈ Icc 0 T, M ≤ x t := by
  have hup := volterra_upper_barrier hα hT hL (neg_le_neg hη)
    (G := fun s u ↦ -G s (-u)) (x := fun t ↦ -x t) hx_cont.neg (by simpa using hGx.neg)
    (fun t ht ↦ by
      have : (fun s ↦ -G s (- -x s)) = -(fun s ↦ G s (x s)) := by ext s; simp
      rw [this, riemannLiouvilleIntegral_neg, hx t ht]; ring)
    (fun s hs ↦ by simpa using neg_nonpos.mpr (hGM s hs))
    (fun s hs ↦ by simpa only [neg_neg, neg_sub_neg, abs_sub_comm] using hLip s hs)
  intro t ht; linarith [hup t ht]

/-! ### Part 4: Non-Autonomous `c(s) * f(u)` and Autonomous $C^1$ Dissipative Scalar FDEs -/

private lemma exists_lipschitz_on_Icc_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ L ≥ (0 : ℝ), ∀ u ∈ Icc (-R) R, ∀ v ∈ Icc (-R) R, |f u - f v| ≤ L * |u - v| := by
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.continuous_deriv le_rfl).continuousOn (s := Icc (-R) R))
  refine ⟨max L₀ 0, le_max_right _ _, fun u hu v hv ↦ ?_⟩
  simpa [Real.norm_eq_abs] using (convex_Icc (-R) R).norm_image_sub_le_of_norm_deriv_le
    (fun w _ ↦ (hf.differentiable one_ne_zero).differentiableAt)
    (fun w hw ↦ (hL₀ w hw).trans (le_max_left L₀ 0)) hv hu

private def clampFun (R u : ℝ) : ℝ := max (-R) (min R u)

private lemma clampFun_mem {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : clampFun R u ∈ Icc (-R) R :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampFun_eq {R u : ℝ} (hu : |u| ≤ R) : clampFun R u = u := by
  have h1 := abs_le.mp hu
  simp only [clampFun, min_eq_right h1.2, max_eq_right h1.1]

private lemma continuous_clampFun (R : ℝ) : Continuous (clampFun R) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_clampFun_sub_le (R u v : ℝ) : |clampFun R u - clampFun R v| ≤ |u - v| := by
  have hmax : ∀ a b : ℝ, |max (-R) a - max (-R) b| ≤ |a - b| := fun a b ↦ by
    rcases le_total (-R) a with ha | ha <;> rcases le_total (-R) b with hb | hb <;>
      simp only [max_eq_left, max_eq_right, ha, hb, sub_self, abs_zero, abs_nonneg, le_rfl]
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hmin : |min R u - min R v| ≤ |u - v| := by
    rcases le_total R u with hu | hu <;> rcases le_total R v with hv | hv <;>
      simp only [min_eq_left, min_eq_right, hu, hv, sub_self, abs_zero, abs_nonneg, le_rfl]
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  exact (hmax (min R u) (min R v)).trans hmin

private lemma exists_clamped_lipschitz_on_Icc {c f : ℝ → ℝ} {T R : ℝ}
    (hf : ContDiff ℝ 1 f) (hc : ContinuousOn c (Icc 0 T)) (hR : 0 ≤ R) :
    ∃ L ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ u v,
      ‖c t * f (clampFun R u) - c t * f (clampFun R v)‖ ≤ L * ‖u - v‖ := by
  obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨Lf, hLf, hLip_f⟩ := exists_lipschitz_on_Icc_of_contDiff hf R
  set M : ℝ := max Mc 0
  refine ⟨M * Lf, mul_nonneg (le_max_right _ _) hLf, fun t ht u v ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul]
  have hct : |c t| ≤ M := by
    simpa [Real.norm_eq_abs, M] using (hMc t ht).trans (le_max_left Mc 0)
  calc |c t| * |f (clampFun R u) - f (clampFun R v)|
      ≤ M * (Lf * |clampFun R u - clampFun R v|) :=
        mul_le_mul hct (hLip_f _ (clampFun_mem hR u) _ (clampFun_mem hR v))
          (abs_nonneg _) (le_max_right _ _)
    _ ≤ M * (Lf * |u - v|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (abs_clampFun_sub_le R u v) hLf) (le_max_right _ _)
    _ = (M * Lf) * |u - v| := by ring

private lemma dissipative_sign_at_bound {f : ℝ → ℝ} {a b B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdiss : ∀ u : ℝ, f u * u ≤ a - b * u ^ 2)
    (hB : Real.sqrt (a / b) ≤ B) :
    f B ≤ 0 ∧ 0 ≤ f (-B) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos ha hb)) hB
  have hB_sq : a / b ≤ B ^ 2 := by
    rw [← Real.sq_sqrt (div_pos ha hb).le]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg (a / b)]) hB
  have hle0 : a - b * B ^ 2 ≤ 0 := by have := (div_le_iff₀ hb).mp hB_sq; linarith
  refine ⟨nonpos_of_mul_nonpos_left ((hdiss B).trans hle0) hB_pos, ?_⟩
  have h2 := hdiss (-B); rw [neg_sq] at h2; nlinarith

/-- A priori bound for any solution of the non-autonomous dissipative scalar Caputo FDE
${}^C D^\alpha_{0+} x(t) = c(t) f(x(t))$ with $c(t) \ge 0$ and $f(u) u \le a - b u^2$. -/
theorem nonAutonomous_a_priori_bound {α a b η : ℝ} {c f x : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hf : ContDiff ℝ 1 f)
    (ha : 0 < a) (hb : 0 < b) (hdiss : ∀ u : ℝ, f u * u ≤ a - b * u ^ 2)
    (hc_cont : ContinuousOn c (Ici 0)) (hc_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ c s)
    (hx : IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η x) :
    ∀ t ≥ (0 : ℝ), |x t| ≤ max |η| (Real.sqrt (a / b)) := by
  rw [isNonAutonomousCaputoSol_iff] at hx
  set B : ℝ := max |η| (Real.sqrt (a / b))
  obtain ⟨hfB_le, hfnegB_ge⟩ := dissipative_sign_at_bound ha hb hdiss (le_max_right |η| _)
  intro T hT
  have hx_Icc : ContinuousOn x (Icc 0 T) := hx.1.mono Icc_subset_Ici_self
  have hc_Icc : ContinuousOn c (Icc 0 T) := hc_cont.mono Icc_subset_Ici_self
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_Icc
  set R : ℝ := max (max Rx B) 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  have hBR : |B| ≤ R := by
    rw [abs_of_nonneg (le_trans (Real.sqrt_nonneg _) (le_max_right _ _))]
    exact (le_max_right Rx B).trans (le_max_left (max Rx B) 0)
  obtain ⟨L, hL, hLip⟩ := exists_clamped_lipschitz_on_Icc hf hc_Icc hR_nn
  have hLip_pt : ∀ (m : ℝ), |m| ≤ R →
      ∀ s ∈ Icc 0 T, |c s * f (x s) - c s * f m| ≤ L * |x s - m| := fun m hm s hs ↦ by
    have hxs : |x s| ≤ R := by
      simpa [Real.norm_eq_abs, R] using
        (hRx s hs).trans ((le_max_left Rx B).trans (le_max_left (max Rx B) 0))
    simpa [Real.norm_eq_abs, clampFun_eq hxs, clampFun_eq hm] using hLip s hs (x s) m
  have hGx : ContinuousOn (fun s ↦ c s * f (x s)) (Icc 0 T) :=
    hc_Icc.mul (hf.continuous.comp_continuousOn hx_Icc)
  have hup := volterra_upper_barrier (G := fun s u ↦ c s * f u) (M := B) hα hT hL
    ((le_abs_self η).trans (le_max_left _ _)) hx_Icc hGx (fun s hs ↦ hx.2 s hs.1)
    (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (hc_nonneg s hs.1) hfB_le)
    (hLip_pt B hBR) T ⟨hT, le_rfl⟩
  have hlo := volterra_lower_barrier (G := fun s u ↦ c s * f u) (M := -B) hα hT hL
    (neg_le.mp ((neg_le_abs η).trans (le_max_left _ _))) hx_Icc hGx (fun s hs ↦ hx.2 s hs.1)
    (fun s hs ↦ mul_nonneg (hc_nonneg s hs.1) hfnegB_ge)
    (hLip_pt (-B) (by rwa [abs_neg])) T ⟨hT, le_rfl⟩
  exact abs_le.mpr ⟨hlo, hup⟩

/-- Global existence and uniqueness on $[0, \infty)$ for the non-autonomous scalar $C^1$
dissipative Caputo FDE ${}^C D^\alpha_{0+} x(t) = c(t) f(x(t))$ with $c \ge 0$ continuous on
$[0, \infty)$. -/
theorem existsUnique_nonAutonomous_dissipative {α η : ℝ} {c f : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hf : ContDiff ℝ 1 f) (hdiss : IsDissipativeScalar f)
    (hc_cont : ContinuousOn c (Ici 0)) (hc_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ c s) :
    ∃ x : ℝ → ℝ, IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η x ∧
      ∀ y, IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η y → ∀ t ≥ (0 : ℝ), y t = x t := by
  obtain ⟨a, ha, b, hb, hd⟩ := isDissipativeScalar_iff.mp hdiss
  set B : ℝ := max |η| (Real.sqrt (a / b))
  set R : ℝ := B + 1
  have hB_nn : 0 ≤ B := le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
  have hR_nn : 0 ≤ R := by linarith
  have hfc_cont : Continuous (fun u ↦ f (clampFun R u)) :=
    hf.continuous.comp (continuous_clampFun R)
  have hGc_cont : ContinuousOn (Function.uncurry (fun s u ↦ c s * f (clampFun R u)))
      (Ici 0 ×ˢ univ) :=
    (hc_cont.comp continuousOn_fst (fun p (hp : p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) ↦ hp.1)).mul
      (hfc_cont.comp continuous_snd).continuousOn
  have hGc_lip : ∀ T ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ),
      ∀ t ∈ Icc 0 T, ∀ u v, |c t * f (clampFun R u) - c t * f (clampFun R v)| ≤ L * |u - v| := by
    intro T _
    obtain ⟨L, hL, h⟩ := exists_clamped_lipschitz_on_Icc hf (hc_cont.mono Icc_subset_Ici_self) hR_nn
    exact ⟨L, hL, fun t ht u v ↦ by simpa [Real.norm_eq_abs] using h t ht u v⟩
  obtain ⟨x, hx, _⟩ :=
    existsUnique_isNonAutonomousCaputoSol_of_lipschitz hα hGc_cont hGc_lip (x₀ := η)
  rw [isNonAutonomousCaputoSol_iff] at hx
  obtain ⟨hfB_le, hfnegB_ge⟩ := dissipative_sign_at_bound ha hb hd (le_max_right |η| _)
  have hclB : clampFun R B = B := clampFun_eq (by rw [abs_of_nonneg hB_nn]; linarith)
  have hclnegB : clampFun R (-B) = -B :=
    clampFun_eq (by rw [abs_neg, abs_of_nonneg hB_nn]; linarith)
  have hx_bd : ∀ t ≥ (0 : ℝ), |x t| ≤ B := fun T hT ↦ by
    obtain ⟨L, hL, hLip_T⟩ := hGc_lip T hT
    have hx_Icc : ContinuousOn x (Icc 0 T) := hx.1.mono Icc_subset_Ici_self
    have hGx : ContinuousOn (fun s ↦ c s * f (clampFun R (x s))) (Icc 0 T) :=
      (hc_cont.mono Icc_subset_Ici_self).mul (hfc_cont.comp_continuousOn hx_Icc)
    have hup := volterra_upper_barrier (G := fun s u ↦ c s * f (clampFun R u)) (M := B) hα hT hL
      ((le_abs_self η).trans (le_max_left _ _)) hx_Icc hGx (fun s hs ↦ hx.2 s hs.1)
      (fun s hs ↦ by rw [hclB]; exact mul_nonpos_of_nonneg_of_nonpos (hc_nonneg s hs.1) hfB_le)
      (fun s hs ↦ hLip_T s hs (x s) B) T ⟨hT, le_rfl⟩
    have hlo := volterra_lower_barrier (G := fun s u ↦ c s * f (clampFun R u)) (M := -B) hα hT hL
      (neg_le.mp ((neg_le_abs η).trans (le_max_left _ _))) hx_Icc hGx (fun s hs ↦ hx.2 s hs.1)
      (fun s hs ↦ by rw [hclnegB]; exact mul_nonneg (hc_nonneg s hs.1) hfnegB_ge)
      (fun s hs ↦ hLip_T s hs (x s) (-B)) T ⟨hT, le_rfl⟩
    exact abs_le.mpr ⟨hlo, hup⟩
  have hx_sol_raw : ContinuousOn x (Ici 0) ∧
      ∀ t ≥ (0 : ℝ), x t = η + riemannLiouvilleIntegral α 0 (fun s ↦ c s * f (x s)) t := by
    refine ⟨hx.1, fun t ht ↦ ?_⟩
    rw [hx.2 t ht]; congr 1
    exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      rw [clampFun_eq ((hx_bd s hs.1.le).trans (by linarith))]
  refine ⟨x, isNonAutonomousCaputoSol_iff.mpr hx_sol_raw, fun y hy T hT ↦ ?_⟩
  rw [isNonAutonomousCaputoSol_iff] at hy
  have hx_Icc : ContinuousOn x (Icc 0 T) := hx_sol_raw.1.mono Icc_subset_Ici_self
  have hy_Icc : ContinuousOn y (Icc 0 T) := hy.1.mono Icc_subset_Ici_self
  have hc_Icc : ContinuousOn c (Icc 0 T) := hc_cont.mono Icc_subset_Ici_self
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_Icc
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_Icc
  set R' : ℝ := max (max Rx Ry) 0
  obtain ⟨L', hL', hcl'_lip⟩ := exists_clamped_lipschitz_on_Icc hf hc_Icc (le_max_right _ _)
  have hfcl_cont := hf.continuous.comp (continuous_clampFun R')
  exact volterra_unique_on_Icc hα.1 hT hL' hcl'_lip hy_Icc hx_Icc
    (hc_Icc.mul (hfcl_cont.comp_continuousOn hy_Icc))
    (hc_Icc.mul (hfcl_cont.comp_continuousOn hx_Icc))
    (fun t ht ↦ by
      rw [hy.2 t ht.1]; congr 1
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      have hys : |y s| ≤ R' := by
        simpa [Real.norm_eq_abs, R'] using (hRy s ⟨hs.1.le, hs.2.le.trans ht.2⟩).trans
          ((le_max_right Rx Ry).trans (le_max_left (max Rx Ry) 0))
      rw [clampFun_eq hys])
    (fun t ht ↦ by
      rw [hx_sol_raw.2 t ht.1]; congr 1
      refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
      have hxs : |x s| ≤ R' := by
        simpa [Real.norm_eq_abs, R'] using (hRx s ⟨hs.1.le, hs.2.le.trans ht.2⟩).trans
          ((le_max_left Rx Ry).trans (le_max_left (max Rx Ry) 0))
      rw [clampFun_eq hxs])
    T ⟨hT, le_rfl⟩

/-- Constant solution at a zero $f(x_*) = 0$ for the non-autonomous equation
${}^C D^\alpha_{0+} x(t) = c(t) f(x(t))$. -/
theorem nonAutonomous_const_of_zero {α xstar : ℝ} {c f : ℝ → ℝ} (hx : f xstar = 0) :
    IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) xstar (fun _ ↦ xstar) := by
  rw [isNonAutonomousCaputoSol_iff]
  refine ⟨continuousOn_const, fun t _ ↦ ?_⟩
  simp only [hx, mul_zero]
  change xstar = xstar + riemannLiouvilleIntegral α 0 (0 : ℝ → ℝ) t
  rw [riemannLiouvilleIntegral_zero, add_zero]

/-- Strict monotonicity in initial data for non-autonomous scalar $C^1$ Caputo FDEs. -/
theorem nonAutonomous_strictMono_init {α η₁ η₂ : ℝ} {c f x₁ x₂ : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hf : ContDiff ℝ 1 f) (hc_cont : ContinuousOn c (Ici 0))
    (hη : η₁ < η₂)
    (hx₁ : IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η₁ x₁)
    (hx₂ : IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η₂ x₂) :
    ∀ t ≥ (0 : ℝ), x₁ t < x₂ t := fun T hT ↦ by
  rw [isNonAutonomousCaputoSol_iff] at hx₁ hx₂
  have hx₁_Icc : ContinuousOn x₁ (Icc 0 T) := hx₁.1.mono Icc_subset_Ici_self
  have hx₂_Icc : ContinuousOn x₂ (Icc 0 T) := hx₂.1.mono Icc_subset_Ici_self
  have hc_Icc : ContinuousOn c (Icc 0 T) := hc_cont.mono Icc_subset_Ici_self
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hx₁_Icc
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hx₂_Icc
  set R : ℝ := max (max R₁ R₂) 0
  obtain ⟨L, hL, hLip⟩ := exists_clamped_lipschitz_on_Icc hf hc_Icc (le_max_right _ _)
  refine volterra_comparison_strict (G := fun s u ↦ c s * f u) hα hT hL hη hx₁_Icc hx₂_Icc
    (hc_Icc.mul (hf.continuous.comp_continuousOn hx₁_Icc))
    (hc_Icc.mul (hf.continuous.comp_continuousOn hx₂_Icc))
    (fun s hs ↦ hx₁.2 s hs.1) (fun s hs ↦ hx₂.2 s hs.1) (fun s hs hle ↦ ?_) T ⟨hT, le_rfl⟩
  have hs1 : |x₁ s| ≤ R := by
    simpa [Real.norm_eq_abs, R] using
      (hR₁ s hs).trans ((le_max_left R₁ R₂).trans (le_max_left (max R₁ R₂) 0))
  have hs2 : |x₂ s| ≤ R := by
    simpa [Real.norm_eq_abs, R] using
      (hR₂ s hs).trans ((le_max_right R₁ R₂).trans (le_max_left (max R₁ R₂) 0))
  have habs := hLip s hs (x₂ s) (x₁ s)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, clampFun_eq hs2, clampFun_eq hs1,
    abs_of_nonneg (sub_nonneg.mpr hle)] at habs
  linarith [(abs_le.mp habs).1]

/-- Continuous dependence on initial data for non-autonomous scalar $C^1$ dissipative Caputo FDEs.
-/
theorem nonAutonomous_continuous_init {α : ℝ} {c f : ℝ → ℝ} {X : ℝ → ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hf : ContDiff ℝ 1 f) (hdiss : IsDissipativeScalar f)
    (hc_cont : ContinuousOn c (Ici 0)) (hc_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ c s)
    (hX : ∀ η, IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η (X η)) :
    ∀ t ≥ (0 : ℝ), Continuous (fun η ↦ X η t) := by
  obtain ⟨a, ha, b, hb, hd⟩ := isDissipativeScalar_iff.mp hdiss
  intro T hT
  rw [continuous_iff_continuousAt]
  intro η₀
  set R : ℝ := max (|η₀| + 1) (Real.sqrt (a / b))
  have hR_nn : 0 ≤ R := le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
  have hc_Icc : ContinuousOn c (Icc 0 T) := hc_cont.mono Icc_subset_Ici_self
  obtain ⟨L, hL, hcl_lip⟩ := exists_clamped_lipschitz_on_Icc hf hc_Icc hR_nn
  obtain ⟨β, hβ_pos, hLβ⟩ := exists_bielecki_beta hα.1 hL
  have hcl_cont := hf.continuous.comp (continuous_clampFun R)
  have hX_cl : ∀ η, |η - η₀| ≤ 1 → ∀ t ∈ Icc 0 T,
      X η t = η + riemannLiouvilleIntegral α 0 (fun s ↦ c s * f (clampFun R (X η s))) t := by
    intro η hη t ht
    rw [(isNonAutonomousCaputoSol_iff.mp (hX η)).2 t ht.1]; congr 1
    exact riemannLiouvilleIntegral_congr fun s hs ↦ by
      have hη_le : |η| ≤ |η₀| + 1 := by have := abs_sub_abs_le_abs_sub η η₀; linarith
      rw [clampFun_eq ((nonAutonomous_a_priori_bound hα hf ha hb hd hc_cont hc_nonneg
        (hX η) s hs.1.le).trans (max_le_max_right _ hη_le))]
  rw [Metric.continuousAt_iff]
  intro ε hε
  set K : ℝ := 2 * Real.exp (β * T)
  refine ⟨min 1 (ε / (K + 1)), lt_min zero_lt_one (by positivity), fun η hη ↦ ?_⟩
  rw [Real.dist_eq] at hη ⊢
  have hXη_cont : ContinuousOn (X η) (Icc 0 T) :=
    (isNonAutonomousCaputoSol_iff.mp (hX η)).1.mono Icc_subset_Ici_self
  have hXη₀_cont : ContinuousOn (X η₀) (Icc 0 T) :=
    (isNonAutonomousCaputoSol_iff.mp (hX η₀)).1.mono Icc_subset_Ici_self
  have hdist := volterra_bielecki_dist_le hα.1 hT hL hβ_pos hLβ hcl_lip
    hXη_cont hXη₀_cont
    (hc_Icc.mul (hcl_cont.comp_continuousOn hXη_cont))
    (hc_Icc.mul (hcl_cont.comp_continuousOn hXη₀_cont))
    (hX_cl η (hη.le.trans (min_le_left _ _))) (hX_cl η₀ (by simp))
    (M := |η - η₀|) (fun _ _ ↦ by simp [Real.norm_eq_abs]) T ⟨hT, le_rfl⟩
  rw [Real.norm_eq_abs] at hdist
  have hη2 : |η - η₀| < ε / (K + 1) := lt_of_lt_of_le hη (min_le_right _ _)
  calc |X η T - X η₀ T| ≤ K * |η - η₀| := hdist
    _ ≤ (K + 1) * |η - η₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hη2 (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Global Mittag-Leffler lower bound on separation between two bounded solutions of a
non-autonomous scalar $C^1$ Caputo FDE with globally bounded multiplier $c$. -/
theorem nonAutonomous_lower_bound {α η₁ η₂ R : ℝ} {c f x₁ x₂ : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hf : ContDiff ℝ 1 f) (hc_cont : ContinuousOn c (Ici 0))
    (hc_bd : ∃ M ≥ (0 : ℝ), ∀ s ≥ (0 : ℝ), |c s| ≤ M)
    (hx₁ : IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η₁ x₁)
    (hx₂ : IsNonAutonomousCaputoSol α (fun s u ↦ c s * f u) η₂ x₂)
    (hbd₁ : ∀ t ≥ (0 : ℝ), |x₁ t| ≤ R) (hbd₂ : ∀ t ≥ (0 : ℝ), |x₂ t| ≤ R) :
    ∃ L > (0 : ℝ), ∀ t ≥ (0 : ℝ),
      Real.mittagLefflerOne α (-L * t ^ α) * |η₂ - η₁| ≤ |x₂ t - x₁ t| := by
  rw [isNonAutonomousCaputoSol_iff] at hx₁ hx₂
  obtain ⟨M, hM, hcM⟩ := hc_bd
  obtain ⟨Lf, hLf, hLip_f⟩ := exists_lipschitz_on_Icc_of_contDiff hf R
  refine ⟨M * Lf + 1, by positivity, fun T hT ↦ ?_⟩
  set L : ℝ := M * Lf + 1
  have hlip_pair : ∀ (y₁ y₂ : ℝ → ℝ),
      (∀ s ≥ (0 : ℝ), |y₁ s| ≤ R) → (∀ s ≥ (0 : ℝ), |y₂ s| ≤ R) →
      ∀ s ∈ Icc 0 T, y₁ s ≤ y₂ s →
        -L * (y₂ s - y₁ s) ≤ c s * f (y₂ s) - c s * f (y₁ s) := fun y₁ y₂ hy₁ hy₂ s hs hle ↦ by
    have habs : |c s * f (y₂ s) - c s * f (y₁ s)| ≤ L * (y₂ s - y₁ s) := by
      rw [← mul_sub, abs_mul]
      calc |c s| * |f (y₂ s) - f (y₁ s)|
          ≤ M * (Lf * |y₂ s - y₁ s|) :=
            mul_le_mul (hcM s hs.1)
              (hLip_f _ (abs_le.mp (hy₂ s hs.1)) _ (abs_le.mp (hy₁ s hs.1))) (abs_nonneg _) hM
        _ ≤ L * (y₂ s - y₁ s) := by
            rw [abs_of_nonneg (sub_nonneg.mpr hle)]; nlinarith [sub_nonneg.mpr hle]
    linarith [(abs_le.mp habs).1]
  have hx₁_Icc : ContinuousOn x₁ (Icc 0 T) := hx₁.1.mono Icc_subset_Ici_self
  have hx₂_Icc : ContinuousOn x₂ (Icc 0 T) := hx₂.1.mono Icc_subset_Ici_self
  have hc_Icc : ContinuousOn c (Icc 0 T) := hc_cont.mono Icc_subset_Ici_self
  rcases lt_trichotomy η₁ η₂ with hlt | heq | hgt
  · have h := volterra_comparison_lower_bound (G := fun s u ↦ c s * f u) hα hT (by positivity) hlt
      hx₁_Icc hx₂_Icc (hc_Icc.mul (hf.continuous.comp_continuousOn hx₁_Icc))
      (hc_Icc.mul (hf.continuous.comp_continuousOn hx₂_Icc))
      (fun s hs ↦ hx₁.2 s hs.1) (fun s hs ↦ hx₂.2 s hs.1)
      (hlip_pair x₁ x₂ hbd₁ hbd₂) T ⟨hT, le_rfl⟩
    rw [abs_of_pos (sub_pos.mpr hlt)]; exact h.trans (le_abs_self _)
  · simp [heq]
  · have h := volterra_comparison_lower_bound (G := fun s u ↦ c s * f u) hα hT (by positivity) hgt
      hx₂_Icc hx₁_Icc (hc_Icc.mul (hf.continuous.comp_continuousOn hx₂_Icc))
      (hc_Icc.mul (hf.continuous.comp_continuousOn hx₁_Icc))
      (fun s hs ↦ hx₂.2 s hs.1) (fun s hs ↦ hx₁.2 s hs.1)
      (hlip_pair x₂ x₁ hbd₂ hbd₁) T ⟨hT, le_rfl⟩
    rw [abs_sub_comm η₂ η₁, abs_of_pos (sub_pos.mpr hgt), abs_sub_comm (x₂ T) (x₁ T)]
    exact h.trans (le_abs_self _)

/-! ### Autonomous Scalar $C^1$ Dissipative Solution Operator -/

private lemma isCaputoVolterraSol_iff_nonAutonomous {α η : ℝ} {g x : ℝ → ℝ} :
    IsCaputoVolterraSol α g η x ↔ IsNonAutonomousCaputoSol α (fun _ u ↦ 1 * g u) η x := by
  simp only [isCaputoVolterraSol_iff, isNonAutonomousCaputoSol_iff, one_mul, Function.comp_def]

/-- Solution operator $(t, \eta) \mapsto \varphi(t, \eta)$ for the autonomous scalar $C^1$
dissipative Caputo FDE ${}^C D^\alpha_{0+} x(t) = g(x(t))$, $x(0) = \eta$. Outside the
well-posedness domain it defaults to $\eta$. -/
noncomputable def scalarSol (α : ℝ) (g : ℝ → ℝ) (t η : ℝ) : ℝ :=
  @dite _ (α ∈ Ioo 0 1 ∧ ContDiff ℝ 1 g ∧ IsDissipativeScalar g) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_nonAutonomous_dissipative h.1 h.2.1 h.2.2
      (c := fun _ ↦ 1) continuousOn_const (fun _ _ ↦ zero_le_one) (η := η)).choose t)
    (fun _ ↦ η)

/-- For $\alpha \in (0, 1)$ and $C^1$ dissipative $g$, $t \mapsto \mathrm{scalarSol}\,\alpha\,g\,t$
applied to $\eta$ is a global Caputo Volterra solution with initial value $\eta$. -/
theorem isCaputoVolterraSol_scalarSol {α : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g) (η : ℝ) :
    IsCaputoVolterraSol α g η (fun t ↦ scalarSol α g t η) := by
  have hcond : α ∈ Ioo 0 1 ∧ ContDiff ℝ 1 g ∧ IsDissipativeScalar g := ⟨hα, hg, hdiss⟩
  rw [isCaputoVolterraSol_iff_nonAutonomous]
  have hfn : (fun t ↦ scalarSol α g t η) =
      (existsUnique_nonAutonomous_dissipative hα hg hdiss
        (c := fun _ ↦ 1) continuousOn_const (fun _ _ ↦ zero_le_one) (η := η)).choose := by
    ext t; simp only [scalarSol]; split_ifs; rfl
  rw [hfn]
  exact (existsUnique_nonAutonomous_dissipative hα hg hdiss
    (c := fun _ ↦ 1) continuousOn_const (fun _ _ ↦ zero_le_one) (η := η)).choose_spec.1

/-- Uniqueness of autonomous scalar Caputo Volterra solutions: any solution agrees with
`scalarSol α g · η` on $[0, \infty)$. -/
theorem scalarSol_unique {α η : ℝ} {g x : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g)
    (hx : IsCaputoVolterraSol α g η x) :
    ∀ t ≥ (0 : ℝ), x t = scalarSol α g t η := by
  have hcond : α ∈ Ioo 0 1 ∧ ContDiff ℝ 1 g ∧ IsDissipativeScalar g := ⟨hα, hg, hdiss⟩
  have huniq := (existsUnique_nonAutonomous_dissipative hα hg hdiss
    (c := fun _ ↦ 1) continuousOn_const (fun _ _ ↦ zero_le_one) (η := η)).choose_spec.2
  intro t ht
  simp only [scalarSol]; split_ifs
  exact huniq x (isCaputoVolterraSol_iff_nonAutonomous.mp hx) t ht

/-- Initial condition `scalarSol α g 0 η = η`. -/
@[simp]
theorem scalarSol_zero (α : ℝ) (g : ℝ → ℝ) (η : ℝ) :
    scalarSol α g 0 η = η := by
  simp only [scalarSol]
  split_ifs with h
  · exact (existsUnique_nonAutonomous_dissipative h.1 h.2.1 h.2.2
      (c := fun _ ↦ 1) continuousOn_const (fun _ _ ↦ zero_le_one) (η := η)).choose_spec.1.at_zero
  · rfl

/-- Steady states are fixed by `scalarSol`: if $g(x_*) = 0$ then $\varphi(t, x_*) = x_*$ for all
$t \ge 0$. -/
theorem scalarSol_of_zero {α xstar : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g)
    (hx : g xstar = 0) :
    ∀ t ≥ (0 : ℝ), scalarSol α g t xstar = xstar := fun t ht ↦
  (scalarSol_unique hα hg hdiss
    (isCaputoVolterraSol_iff_nonAutonomous.mpr
      (nonAutonomous_const_of_zero (c := fun _ ↦ 1) hx)) t ht).symm

/-- Strict monotonicity of `scalarSol α g t` in the initial value $\eta$ for all $t \ge 0$. -/
theorem scalarSol_strictMono_init {α : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g) :
    ∀ t ≥ (0 : ℝ), StrictMono (scalarSol α g t) := fun t ht η₁ η₂ hη ↦
  nonAutonomous_strictMono_init hα hg continuousOn_const hη
    (isCaputoVolterraSol_iff_nonAutonomous.mp (isCaputoVolterraSol_scalarSol hα hg hdiss η₁))
    (isCaputoVolterraSol_iff_nonAutonomous.mp (isCaputoVolterraSol_scalarSol hα hg hdiss η₂)) t ht

/-- Continuity of `scalarSol α g t` in the initial value $\eta$ for all $t \ge 0$. -/
theorem scalarSol_continuous_init {α : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g) :
    ∀ t ≥ (0 : ℝ), Continuous (scalarSol α g t) :=
  nonAutonomous_continuous_init hα hg hdiss continuousOn_const (fun _ _ ↦ zero_le_one)
    (X := fun η t ↦ scalarSol α g t η) fun η ↦
      isCaputoVolterraSol_iff_nonAutonomous.mp (isCaputoVolterraSol_scalarSol hα hg hdiss η)

/-- Translation invariance of the scalar dissipativity condition (H1) for continuous $g$. -/
theorem isDissipativeScalar_shift {g : ℝ → ℝ} (hg : Continuous g)
    (hdiss : IsDissipativeScalar g) (c : ℝ) :
    IsDissipativeScalar (fun x ↦ g (x + c)) := by
  obtain ⟨a, ha, b, hb, hd⟩ := isDissipativeScalar_iff.mp hdiss
  rw [isDissipativeScalar_iff]
  set R : ℝ := max (2 * |c| + 1) (Real.sqrt (a / b) + |c| + 1)
  have hcont : Continuous (fun x : ℝ ↦ g (x + c) * x + (b / 8) * x ^ 2) :=
    ((hg.comp (continuous_id.add continuous_const)).mul continuous_id).add
      (continuous_const.mul (continuous_pow 2))
  obtain ⟨A₀, hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (-R) R))
  refine ⟨max (a / 2) A₀ + 1, by positivity, b / 8, by positivity, fun x ↦ ?_⟩
  by_cases hx : |x| ≤ R
  · have h1 : g (x + c) * x + (b / 8) * x ^ 2 ≤ A₀ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hA₀ x (abs_le.mp hx))
    linarith [le_max_right (a / 2) A₀]
  · push Not at hx
    have hx1 : 2 * |c| + 1 < |x| := lt_of_le_of_lt (le_max_left _ _) hx
    have hx2 : Real.sqrt (a / b) + |c| + 1 < |x| := lt_of_le_of_lt (le_max_right _ _) hx
    have htri : |x| - |c| ≤ |x + c| := by
      have := abs_sub_abs_le_abs_sub x (-c); rwa [sub_neg_eq_add, abs_neg] at this
    have hxc_lb : |x| / 2 ≤ |x + c| := by linarith
    have hxc_ne : x + c ≠ 0 := abs_pos.mp (by linarith [abs_nonneg c])
    have hsq_pos : 0 < x ^ 2 - c ^ 2 := by
      have h1 : |c| < |x| := by linarith [abs_nonneg c]
      exact sub_pos.mpr (sq_lt_sq.mpr h1)
    have hratio : 1 / 2 < x / (x + c) := by
      have hid : x / (x + c) - 1 / 2 = (x ^ 2 - c ^ 2) / (2 * (x + c) ^ 2) := by
        field_simp; ring
      linarith [div_pos hsq_pos (mul_pos two_pos (sq_pos_of_ne_zero hxc_ne))]
    have hxc_sq_gt : a / b < (x + c) ^ 2 := by
      have h2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (a / b)])
        (by linarith : Real.sqrt (a / b) < |x + c|)
      rwa [Real.sq_sqrt (div_pos ha hb).le, sq_abs] at h2
    have hneg_rhs : a - b * (x + c) ^ 2 < 0 := by have := (div_lt_iff₀ hb).mp hxc_sq_gt; linarith
    have h1 : g (x + c) * x ≤ (a - b * (x + c) ^ 2) * (x / (x + c)) := by
      rw [show g (x + c) * x = (g (x + c) * (x + c)) * (x / (x + c)) by field_simp]
      exact mul_le_mul_of_nonneg_right (hd (x + c)) (by linarith)
    have h2 : (a - b * (x + c) ^ 2) * (x / (x + c)) ≤ (a - b * (x + c) ^ 2) * (1 / 2) :=
      mul_le_mul_of_nonpos_left hratio.le hneg_rhs.le
    have h3 : x ^ 2 / 4 ≤ (x + c) ^ 2 := by
      have h4 := sq_le_sq' (by linarith [abs_nonneg x, abs_nonneg (x + c)]) hxc_lb
      rw [div_pow, sq_abs, sq_abs] at h4; linarith
    nlinarith [le_max_left (a / 2) A₀]

/-- Translation equivariance (Proposition 2.3, Step 1): for $f(x) = g(x + c)$,
$\varphi_g(t, \eta) = c + \varphi_f(t, \eta - c)$ for all $t \ge 0$. -/
theorem scalarSol_shift {α c η : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g) :
    ∀ t ≥ (0 : ℝ), scalarSol α g t η = c + scalarSol α (fun x ↦ g (x + c)) t (η - c) := by
  let f : ℝ → ℝ := fun x ↦ g (x + c)
  have hf_cd : ContDiff ℝ 1 f := hg.comp (contDiff_id.add contDiff_const)
  have hsol_f := isCaputoVolterraSol_iff.mp <|
    isCaputoVolterraSol_scalarSol hα hf_cd (isDissipativeScalar_shift hg.continuous hdiss c) (η - c)
  have hx_sol : IsCaputoVolterraSol α g η (fun t ↦ c + scalarSol α f t (η - c)) := by
    rw [isCaputoVolterraSol_iff]
    refine ⟨continuousOn_const.add hsol_f.1, fun t ht ↦ ?_⟩
    have hcomp : g ∘ (fun s ↦ c + scalarSol α f s (η - c)) =
        f ∘ (fun s ↦ scalarSol α f s (η - c)) := by
      ext s; simp only [Function.comp_apply, f, add_comm]
    rw [hcomp, hsol_f.2 t ht]; ring
  exact fun t ht ↦ (scalarSol_unique hα hg hdiss hx_sol t ht).symm

/-- Invariance of closed intervals between steady states: if $g(u) = g(v) = 0$ and $u \le v$,
then $\eta \in [u, v]$ implies $\varphi(t, \eta) \in [u, v]$ for all $t \ge 0$. -/
theorem scalarSol_mem_Icc_of_steady {α u v η : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g)
    (hu : g u = 0) (hv : g v = 0) (hη : η ∈ Icc u v) :
    ∀ t ≥ (0 : ℝ), scalarSol α g t η ∈ Icc u v := fun t ht ↦
  ⟨by simpa only [scalarSol_of_zero hα hg hdiss hu t ht] using
      (scalarSol_strictMono_init hα hg hdiss t ht).monotone hη.1,
   by simpa only [scalarSol_of_zero hα hg hdiss hv t ht] using
      (scalarSol_strictMono_init hα hg hdiss t ht).monotone hη.2⟩

/-- Bijectivity of `scalarSol α g t` on a closed interval $[u, v]$ between steady states. -/
theorem scalarSol_bijOn_Icc_of_steady {α u v : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g)
    (hu : g u = 0) (hv : g v = 0) (huv : u ≤ v) :
    ∀ t ≥ (0 : ℝ), Set.BijOn (scalarSol α g t) (Icc u v) (Icc u v) := fun t ht ↦ by
  refine ⟨fun η hη ↦ scalarSol_mem_Icc_of_steady hα hg hdiss hu hv hη t ht,
    (scalarSol_strictMono_init hα hg hdiss t ht).injective.injOn, ?_⟩
  have hivt := intermediate_value_Icc huv (scalarSol_continuous_init hα hg hdiss t ht).continuousOn
  rwa [scalarSol_of_zero hα hg hdiss hu t ht, scalarSol_of_zero hα hg hdiss hv t ht] at hivt

/-- Bijectivity of `scalarSol α g t` on an open interval $(u, v)$ between steady states. -/
theorem scalarSol_bijOn_Ioo_of_steady {α u v : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g)
    (hu : g u = 0) (hv : g v = 0) (huv : u ≤ v) :
    ∀ t ≥ (0 : ℝ), Set.BijOn (scalarSol α g t) (Ioo u v) (Ioo u v) := fun t ht ↦ by
  have hst := scalarSol_strictMono_init hα hg hdiss t ht
  have hbij := scalarSol_bijOn_Icc_of_steady hα hg hdiss hu hv huv t ht
  refine ⟨fun η hη ↦ ⟨by simpa only [scalarSol_of_zero hα hg hdiss hu t ht] using hst hη.1,
    by simpa only [scalarSol_of_zero hα hg hdiss hv t ht] using hst hη.2⟩,
    hst.injective.injOn, fun y hy ↦ ?_⟩
  obtain ⟨ζ, hζ_mem, hζ_eq⟩ := hbij.2.2 (Ioo_subset_Icc_self hy)
  have hne_u : ζ ≠ u := fun h ↦ by
    rw [h, scalarSol_of_zero hα hg hdiss hu t ht] at hζ_eq; linarith [hy.1]
  have hne_v : ζ ≠ v := fun h ↦ by
    rw [h, scalarSol_of_zero hα hg hdiss hv t ht] at hζ_eq; linarith [hy.2]
  exact ⟨ζ, ⟨lt_of_le_of_ne hζ_mem.1 hne_u.symm, lt_of_le_of_ne hζ_mem.2 hne_v⟩, hζ_eq⟩

/-- Lower Mittag-Leffler bound on the distance from a steady state $g(x_*) = 0$. -/
theorem scalarSol_lower_bound_steady {α xstar η : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g)
    (hx : g xstar = 0) :
    ∃ L > (0 : ℝ), ∀ t ≥ (0 : ℝ),
      Real.mittagLefflerOne α (-L * t ^ α) * |η - xstar| ≤ |scalarSol α g t η - xstar| := by
  obtain ⟨a, ha, b, hb, hd⟩ := isDissipativeScalar_iff.mp hdiss
  have hsol' := isCaputoVolterraSol_iff_nonAutonomous.mp
    (isCaputoVolterraSol_scalarSol hα hg hdiss η)
  set R : ℝ := max (max |η| (Real.sqrt (a / b))) |xstar|
  exact nonAutonomous_lower_bound hα hg continuousOn_const
    ⟨1, zero_le_one, fun _ _ ↦ by norm_num⟩ (nonAutonomous_const_of_zero hx) hsol'
    (fun _ _ ↦ le_max_right _ _)
    (fun t ht ↦ (nonAutonomous_a_priori_bound hα hg ha hb hd continuousOn_const
      (fun _ _ ↦ zero_le_one) hsol' t ht).trans (le_max_left _ _))

/-- Backward-extended solution map on $\mathbb{R} \times \mathbb{R}$: for $t \ge 0$ it equals
`scalarSol α g t η`, and for $t < 0$ it selects the preimage $\zeta$ satisfying
`scalarSol α g (-t) ζ = η` when one exists (defaulting to $\eta$ otherwise). -/
noncomputable def scalarSolFull (α : ℝ) (g : ℝ → ℝ) (t η : ℝ) : ℝ :=
  if 0 ≤ t then scalarSol α g t η
  else @dite _ (∃ ζ, scalarSol α g (-t) ζ = η) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ η)

/-- For $t \ge 0$, `scalarSolFull α g t η` coincides with `scalarSol α g t η`. -/
@[simp]
theorem scalarSolFull_of_nonneg (α : ℝ) (g : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) (η : ℝ) :
    scalarSolFull α g t η = scalarSol α g t η := by
  simp [scalarSolFull, ht]

/-- Backward inversion on an open interval $(u, v)$ between steady states: for $t \le 0$ and
$\eta \in (u, v)$, $\zeta = \mathrm{scalarSolFull}\,\alpha\,g\,t\,\eta$ lies in $(u, v)$ and is
the unique real number satisfying $\mathrm{scalarSol}\,\alpha\,g\,(-t)\,\zeta = \eta$. -/
theorem scalarSol_neg_scalarSolFull {α u v η t : ℝ} {g : ℝ → ℝ}
    (hα : α ∈ Ioo 0 1) (hg : ContDiff ℝ 1 g) (hdiss : IsDissipativeScalar g)
    (hu : g u = 0) (hv : g v = 0) (huv : u < v) (hη : η ∈ Ioo u v) (ht : t ≤ 0) :
    scalarSolFull α g t η ∈ Ioo u v ∧
      scalarSol α g (-t) (scalarSolFull α g t η) = η ∧
      ∀ ζ : ℝ, scalarSol α g (-t) ζ = η → ζ = scalarSolFull α g t η := by
  have hst := scalarSol_strictMono_init hα hg hdiss (-t) (neg_nonneg.mpr ht)
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [neg_zero, scalarSolFull_of_nonneg α g le_rfl, scalarSol_zero]
    refine ⟨hη, scalarSol_zero α g η, fun ζ hζ ↦ ?_⟩
    rwa [scalarSol_zero] at hζ
  · have hbij := scalarSol_bijOn_Ioo_of_steady hα hg hdiss hu hv huv.le (-t) (neg_nonneg.mpr ht)
    obtain ⟨ζ₀, hζ₀_mem, hζ₀_eq⟩ := hbij.2.2 hη
    have hex : ∃ ζ, scalarSol α g (-t) ζ = η := ⟨ζ₀, hζ₀_eq⟩
    have hval : scalarSolFull α g t η = hex.choose := by
      simp only [scalarSolFull]
      split_ifs with h1
      · exact absurd h1 (not_le.mpr hlt)
      · rfl
    have heq_η : scalarSol α g (-t) (scalarSolFull α g t η) = η := by
      rw [hval]; exact hex.choose_spec
    have hchoose_eq : scalarSolFull α g t η = ζ₀ := hst.injective (heq_η.trans hζ₀_eq.symm)
    exact ⟨hchoose_eq ▸ hζ₀_mem, heq_η, fun ζ hζ ↦ hst.injective (hζ.trans heq_η.symm)⟩

end Papers.arxiv_2108_11715

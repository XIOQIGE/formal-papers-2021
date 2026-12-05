module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06108.ControlTrajectories

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Carathéodory Trajectory Existence, Dissipative Truncation, and Grönwall Stability

This module establishes initial-state and control-perturbation Grönwall stability bounds,
short-time radius estimates, $L^2$ control density, global Carathéodory trajectory existence on
complete normed spaces under state-Lipschitz vector fields, global Carathéodory trajectory
existence on complete real Hilbert spaces under local Lipschitz regularity and one-sided
dissipative drift growth, and the canonical open-loop trajectory selector `controlTrajectory`
under standard Lean axioms for Section 2 and Section 7 of Oster, Sallandt, and Schneider
(`arXiv:2104.06108`).

## Main declarations

* `Papers.arxiv_2104_06108.norm_sub_le_of_admissibleControlTrajOn_same_control`,
  `Papers.arxiv_2104_06108.norm_sub_le_of_control_perturbation`,
  `Papers.arxiv_2104_06108.IsAdmissibleControlTrajOn.norm_sub_init_le`:
  Grönwall initial-state, control-perturbation, and short-time radius bounds.
* `Papers.arxiv_2104_06108.exists_admissibleControlTrajOn_univ`:
  global Carathéodory trajectory existence under state-Lipschitz vector fields.
* `Papers.arxiv_2104_06108.IsAdmissibleControlTrajOn.one_add_norm_sq_le_of_dissipative`,
  `Papers.arxiv_2104_06108.exists_admissibleControlTrajOn_univ_of_dissipative`:
  a priori Hilbert-space energy Grönwall bound and global Carathéodory existence under local
  Lipschitz regularity and dissipative growth $\langle y, f(t, y)\rangle \le C(1 + \|y\|^2)$.
* `Papers.arxiv_2104_06108.controlTrajectory`,
  `Papers.arxiv_2104_06108.controlTrajectory_spec`,
  `Papers.arxiv_2104_06108.controlTrajectory_eq_of_isAdmissibleControlTrajOn`:
  canonical open-loop trajectory map and its state-Lipschitz and dissipative specifications.

## Source correspondence

* `main.tex` (`arXiv:2104.06108`):
  - `\label{eq:rhs}` and line 391 (lines 384–392, 404) — `exists_admissibleControlTrajOn_univ`,
    `controlTrajectory`, `controlTrajectory_spec`, `IsAdmissibleControlTrajOn.norm_sub_init_le`.
  - Section 7.2 (`\label{subsec:burgers}`, lines 1142–1148, Allen–Cahn cubic drift) —
    `exists_admissibleControlTrajOn_univ_of_dissipative`,
    `exists_admissibleControlTrajOn_allenCahn_euclidean_fin2`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_06108

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Grönwall Stability, Short-Time Radius Bounds, and $L^2$ Control Density -/

section GronwallAndDensity

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Initial-state Grönwall Lipschitz stability** under the same $L^2$ control. -/
theorem norm_sub_le_of_admissibleControlTrajOn_same_control
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω₁ Ω₂ : Set E}
    {t₀ t₁ L_f L_g : ℝ} {x₁ x₂ : E} {u : ℝ → U} {y₁ y₂ : ℝ → E}
    (hy₁ : IsAdmissibleControlTrajOn f g Ω₁ t₀ t₁ x₁ u y₁)
    (hy₂ : IsAdmissibleControlTrajOn f g Ω₂ t₀ t₁ x₂ u y₂) (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g)
    (hlip_f : ∀ t ∈ Icc t₀ t₁, ∀ z₁ ∈ Ω₁, ∀ z₂ ∈ Ω₂, ‖f t z₁ - f t z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hlip_g : ∀ t ∈ Icc t₀ t₁, ∀ z₁ ∈ Ω₁, ∀ z₂ ∈ Ω₂, ‖g t z₁ - g t z₂‖ ≤ L_g * ‖z₁ - z₂‖) :
    ∀ t ∈ Icc t₀ t₁,
      ‖y₁ t - y₂ t‖ ≤ Real.exp (∫ s in t₀..t, (L_f + L_g * ‖u s‖)) * ‖x₁ - x₂‖ := by
  have hpt : ∀ s ∈ Icc t₀ t₁,
      ‖controlAffineRHS f g s (y₁ s) (u s) - controlAffineRHS f g s (y₂ s) (u s)‖ ≤
        (L_f + L_g * ‖u s‖) * ‖y₁ s - y₂ s‖ + 0 := fun s hs ↦ by
    rw [add_zero]
    exact norm_controlAffineRHS_sub_same_control_le
      (hlip_f s hs _ (hy₁.mem_domain s hs) _ (hy₂.mem_domain s hs))
      (hlip_g s hs _ (hy₁.mem_domain s hs) _ (hy₂.mem_domain s hs))
  intro t ht
  have hle := hy₁.norm_sub_le_of_rhs_lip hy₂
    (integrableOn_affine_norm_control hy₁.memLp_control L_f L_g) (fun _ _ ↦ by positivity)
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun _ _ ↦ le_rfl) hpt t ht
  simpa only [intervalIntegral.integral_zero, add_zero] using hle

/-- **Control-perturbation Grönwall bound** under the same initial state $x$. -/
theorem norm_sub_le_of_control_perturbation
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω₁ Ω₂ : Set E}
    {t₀ t₁ L_f L_g M_g : ℝ} {x : E} {u₁ u₂ : ℝ → U} {y₁ y₂ : ℝ → E}
    (hy₁ : IsAdmissibleControlTrajOn f g Ω₁ t₀ t₁ x u₁ y₁)
    (hy₂ : IsAdmissibleControlTrajOn f g Ω₂ t₀ t₁ x u₂ y₂)
    (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g) (hMg : 0 ≤ M_g)
    (hlip_f : ∀ t ∈ Icc t₀ t₁, ∀ z₁ ∈ Ω₁, ∀ z₂ ∈ Ω₂, ‖f t z₁ - f t z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hlip_g : ∀ t ∈ Icc t₀ t₁, ∀ z₁ ∈ Ω₁, ∀ z₂ ∈ Ω₂, ‖g t z₁ - g t z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hbdd_g : ∀ s ∈ Icc t₀ t₁, ‖g s (y₂ s)‖ ≤ M_g) :
    ∀ t ∈ Icc t₀ t₁,
      ‖y₁ t - y₂ t‖ ≤ Real.exp (∫ s in t₀..t, (L_f + L_g * ‖u₁ s‖)) *
        (M_g * ∫ s in t₀..t₁, ‖u₁ s - u₂ s‖) := by
  have hu_sub_int : IntegrableOn (fun s ↦ ‖u₁ s - u₂ s‖) (Icc t₀ t₁) volume :=
    integrableOn_norm_of_memLp_two (hy₁.memLp_control.sub hy₂.memLp_control)
  have hpt : ∀ s ∈ Icc t₀ t₁,
      ‖controlAffineRHS f g s (y₁ s) (u₁ s) - controlAffineRHS f g s (y₂ s) (u₂ s)‖ ≤
        (L_f + L_g * ‖u₁ s‖) * ‖y₁ s - y₂ s‖ + M_g * ‖u₁ s - u₂ s‖ := fun s hs ↦ by
    have hsplit : controlAffineRHS f g s (y₁ s) (u₁ s) - controlAffineRHS f g s (y₂ s) (u₂ s) =
        (controlAffineRHS f g s (y₁ s) (u₁ s) - controlAffineRHS f g s (y₂ s) (u₁ s)) +
          g s (y₂ s) (u₁ s - u₂ s) := by simp only [controlAffineRHS_apply, map_sub]; abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_controlAffineRHS_sub_same_control_le
        (hlip_f s hs _ (hy₁.mem_domain s hs) _ (hy₂.mem_domain s hs))
        (hlip_g s hs _ (hy₁.mem_domain s hs) _ (hy₂.mem_domain s hs)))
      (((g s (y₂ s)).le_opNorm (u₁ s - u₂ s)).trans
        (mul_le_mul_of_nonneg_right (hbdd_g s hs) (norm_nonneg _))))
  intro t ht
  have hle := hy₁.norm_sub_le_of_rhs_lip hy₂
    (integrableOn_affine_norm_control hy₁.memLp_control L_f L_g) (fun _ _ ↦ by positivity)
    (hu_sub_int.const_mul M_g) (fun _ _ ↦ by positivity) hpt t ht
  have hmono : (∫ s in t₀..t, M_g * ‖u₁ s - u₂ s‖) ≤ M_g * ∫ s in t₀..t₁, ‖u₁ s - u₂ s‖ := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hy₁.le).mpr hu_sub_int)) hMg
  rw [sub_self, norm_zero, zero_add] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hmono (Real.exp_nonneg _))

/-- Direct short-time trajectory excursion bound $\|y(t) - x\| \le M_f (t_1 - t_0) +
M_g \int_{t_0}^{t_1} \|u(s)\|\,ds$ when `f` and `g` are bounded along `y`. -/
theorem IsAdmissibleControlTrajOn.norm_sub_init_le_of_bound
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {t₀ t₁ M_f M_g : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}
    (hy : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y)
    (hMf : 0 ≤ M_f) (hMg : 0 ≤ M_g)
    (hf_bdd : ∀ s ∈ Icc t₀ t₁, ‖f s (y s)‖ ≤ M_f)
    (hg_bdd : ∀ s ∈ Icc t₀ t₁, ‖g s (y s)‖ ≤ M_g) :
    ∀ t ∈ Icc t₀ t₁, ‖y t - x‖ ≤ M_f * (t₁ - t₀) + M_g * ∫ s in t₀..t₁, ‖u s‖ := by
  intro t ht
  have hu_int : IntervalIntegrable (fun s ↦ ‖u s‖) volume t₀ t₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy.le).mpr
      (integrableOn_norm_of_memLp_two hy.memLp_control)
  have hsub_int : IntervalIntegrable (fun s ↦ M_f + M_g * ‖u s‖) volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_affine_norm_control hy.memLp_control M_f M_g).mono_set
        (Icc_subset_Icc_right ht.2))
  have hdiff : y t - x = ∫ s in t₀..t, controlAffineRHS f g s (y s) (u s) := by
    rw [hy.eq_add_integral t ht, add_sub_cancel_left]
  have hpt : ∀ᵐ s, s ∈ Ioc t₀ t → ‖controlAffineRHS f g s (y s) (u s)‖ ≤ M_f + M_g * ‖u s‖ :=
    Filter.Eventually.of_forall fun s hs ↦ by
      have hs' : s ∈ Icc t₀ t₁ := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [controlAffineRHS_apply]
      exact (norm_add_le _ _).trans (add_le_add (hf_bdd s hs')
        (((g s (y s)).le_opNorm (u s)).trans
          (mul_le_mul_of_nonneg_right (hg_bdd s hs') (norm_nonneg _))))
  have hu_t : IntervalIntegrable (fun s ↦ ‖u s‖) volume t₀ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_norm_of_memLp_two hy.memLp_control).mono_set (Icc_subset_Icc_right ht.2))
  have hu_mono : (∫ s in t₀..t, ‖u s‖) ≤ ∫ s in t₀..t₁, ‖u s‖ :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hu_int
  calc ‖y t - x‖ = ‖∫ s in t₀..t, controlAffineRHS f g s (y s) (u s)‖ := by rw [hdiff]
    _ ≤ ∫ s in t₀..t, (M_f + M_g * ‖u s‖) :=
        intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt hsub_int
    _ = M_f * (t - t₀) + M_g * ∫ s in t₀..t, ‖u s‖ := by
        rw [intervalIntegral.integral_add intervalIntegrable_const (hu_t.const_mul M_g),
          intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀),
          intervalIntegral.integral_const_mul]
    _ ≤ M_f * (t₁ - t₀) + M_g * ∫ s in t₀..t₁, ‖u s‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 t₀) hMf)
          (mul_le_mul_of_nonneg_left hu_mono hMg)

/-- **Short-time Grönwall radius bound** controlling $\|y(t) - x\|$ solely in terms of
$t_1 - t_0$, $\int_{t_0}^{t_1} \|u(s)\|\,ds$, Lipschitz constants on $\Omega$, and bounds at $x$. -/
theorem IsAdmissibleControlTrajOn.norm_sub_init_le
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {t₀ t₁ L_f L_g M_f M_g : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}
    (hy : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y)
    (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g) (hMf : 0 ≤ M_f) (hMg : 0 ≤ M_g)
    (hlip_f : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ Ω, ‖f s z - f s x‖ ≤ L_f * ‖z - x‖)
    (hlip_g : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ Ω, ‖g s z - g s x‖ ≤ L_g * ‖z - x‖)
    (hf_init : ∀ s ∈ Icc t₀ t₁, ‖f s x‖ ≤ M_f)
    (hg_init : ∀ s ∈ Icc t₀ t₁, ‖g s x‖ ≤ M_g) :
    ∀ t ∈ Icc t₀ t₁, ‖y t - x‖ ≤
      Real.exp (L_f * (t₁ - t₀) + L_g * ∫ s in t₀..t₁, ‖u s‖) *
        (M_f * (t₁ - t₀) + M_g * ∫ s in t₀..t₁, ‖u s‖) := by
  let k : ℝ → ℝ := fun s ↦ L_f + L_g * ‖u s‖
  let rem : ℝ → ℝ := fun s ↦ M_f + M_g * ‖u s‖
  have hu_int : IntegrableOn (fun s ↦ ‖u s‖) (Icc t₀ t₁) volume :=
    integrableOn_norm_of_memLp_two hy.memLp_control
  have hk_int : IntegrableOn k (Icc t₀ t₁) volume :=
    integrableOn_affine_norm_control hy.memLp_control L_f L_g
  have hrem_int : IntegrableOn rem (Icc t₀ t₁) volume :=
    integrableOn_affine_norm_control hy.memLp_control M_f M_g
  have hφ_cont : ContinuousOn (fun s ↦ ‖y s - x‖) (Icc t₀ t₁) :=
    (hy.continuousOn.sub continuousOn_const).norm
  obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  have hkφ_int : IntegrableOn (fun s ↦ k s * ‖y s - x‖) (Icc t₀ t₁) volume := by
    refine (hk_int.norm.mul_const (max My 0)).mono'
      (hk_int.aestronglyMeasurable.mul (hφ_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hMy s hs).trans (le_max_left My 0)) (norm_nonneg _)
  have hu_ii : IntervalIntegrable (fun s ↦ ‖u s‖) volume t₀ t₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy.le).mpr hu_int
  have hrem_ii : IntervalIntegrable rem volume t₀ t₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hy.le).mpr hrem_int
  have hrem_eval : (∫ s in t₀..t₁, rem s) = M_f * (t₁ - t₀) + M_g * ∫ s in t₀..t₁, ‖u s‖ := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hu_ii.const_mul M_g),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (t₁ - t₀),
      intervalIntegral.integral_const_mul]
  have hk_eval : (∫ s in t₀..t₁, k s) = L_f * (t₁ - t₀) + L_g * ∫ s in t₀..t₁, ‖u s‖ := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hu_ii.const_mul L_g),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (t₁ - t₀),
      intervalIntegral.integral_const_mul]
  let C : ℝ := ∫ s in t₀..t₁, rem s
  have hgr : ∀ r ∈ Icc t₀ t₁, ‖y r - x‖ ≤ C + ∫ s in t₀..r, k s * ‖y s - x‖ := by
    intro r hr
    have hkφ_ir : IntervalIntegrable (fun s ↦ k s * ‖y s - x‖) volume t₀ r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hkφ_int.mono_set (Icc_subset_Icc_right hr.2))
    have hrem_ir : IntervalIntegrable rem volume t₀ r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hrem_int.mono_set (Icc_subset_Icc_right hr.2))
    have hpt_ae : ∀ᵐ s, s ∈ Ioc t₀ r →
        ‖controlAffineRHS f g s (y s) (u s)‖ ≤ k s * ‖y s - x‖ + rem s :=
      Filter.Eventually.of_forall fun s hs ↦ by
        have hs₁ : s ∈ Icc t₀ t₁ := ⟨hs.1.le, hs.2.trans hr.2⟩
        have hsplit : controlAffineRHS f g s (y s) (u s) =
            (controlAffineRHS f g s (y s) (u s) - controlAffineRHS f g s x (u s)) +
              controlAffineRHS f g s x (u s) := by abel
        have h1 : ‖controlAffineRHS f g s (y s) (u s) - controlAffineRHS f g s x (u s)‖ ≤
            k s * ‖y s - x‖ :=
          norm_controlAffineRHS_sub_same_control_le (hlip_f s hs₁ _ (hy.mem_domain s hs₁))
            (hlip_g s hs₁ _ (hy.mem_domain s hs₁))
        have h2 : ‖controlAffineRHS f g s x (u s)‖ ≤ rem s := by
          rw [controlAffineRHS_apply]
          exact (norm_add_le _ _).trans (add_le_add (hf_init s hs₁)
            (((g s x).le_opNorm (u s)).trans
              (mul_le_mul_of_nonneg_right (hg_init s hs₁) (norm_nonneg _))))
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have hdiff : y r - x = ∫ s in t₀..r, controlAffineRHS f g s (y s) (u s) := by
      rw [hy.eq_add_integral r hr, add_sub_cancel_left]
    have hrem_mono : (∫ s in t₀..r, rem s) ≤ C :=
      intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
        (Filter.Eventually.of_forall fun s ↦ by dsimp only [rem]; positivity) hrem_ii
    calc ‖y r - x‖ = ‖∫ s in t₀..r, controlAffineRHS f g s (y s) (u s)‖ := by rw [hdiff]
      _ ≤ ∫ s in t₀..r, (k s * ‖y s - x‖ + rem s) :=
          intervalIntegral.norm_integral_le_of_norm_le hr.1 hpt_ae (hkφ_ir.add hrem_ir)
      _ = (∫ s in t₀..r, rem s) + ∫ s in t₀..r, k s * ‖y s - x‖ := by
          rw [intervalIntegral.integral_add hkφ_ir hrem_ir, add_comm]
      _ ≤ C + ∫ s in t₀..r, k s * ‖y s - x‖ := add_le_add hrem_mono le_rfl
  intro t ht
  have hle := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hφ_cont hk_int
    (Filter.Eventually.of_forall fun s ↦ by dsimp only [k]; positivity) hgr t ht
  have hk_mono : (∫ s in t₀..t, k s) ≤ ∫ s in t₀..t₁, k s :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Filter.Eventually.of_forall fun s ↦ by dsimp only [k]; positivity)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hy.le).mpr hk_int)
  have hC_nn : 0 ≤ C :=
    intervalIntegral.integral_nonneg hy.le fun s _ ↦ by dsimp only [rem]; positivity
  calc ‖y t - x‖ ≤ C * Real.exp (∫ s in t₀..t, k s) := hle
    _ ≤ C * Real.exp (∫ s in t₀..t₁, k s) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk_mono) hC_nn
    _ = Real.exp (L_f * (t₁ - t₀) + L_g * ∫ s in t₀..t₁, ‖u s‖) *
          (M_f * (t₁ - t₀) + M_g * ∫ s in t₀..t₁, ‖u s‖) := by
        rw [show C = ∫ s in t₀..t₁, rem s from rfl, hrem_eval, hk_eval, mul_comm]

omit [NormedSpace ℝ U] in
/-- Cauchy–Schwarz bound $\int_{t_0}^{t_1} \|v(s)\|\,ds \le
\sqrt{t_1 - t_0}\,\sqrt{\int_{[t_0, t_1]} \|v(s)\|^2\,ds}$ for $v \in L^2(t_0, t_1; U)$. -/
theorem integral_norm_control_le_sqrt_mul_sqrt_integral_sq
    {t₀ t₁ : ℝ} {v : ℝ → U} (ht : t₀ ≤ t₁) (hv : MemLp v 2 (volume.restrict (Icc t₀ t₁))) :
    (∫ s in t₀..t₁, ‖v s‖) ≤ Real.sqrt (t₁ - t₀) * Real.sqrt (∫ s in Icc t₀ t₁, ‖v s‖ ^ 2) := by
  have hv_int : IntegrableOn (fun s ↦ ‖v s‖) (Icc t₀ t₁) volume :=
    integrableOn_norm_of_memLp_two hv
  have hv2_int : IntegrableOn (fun s ↦ ‖v s‖ ^ 2) (Icc t₀ t₁) volume :=
    hv.integrable_norm_pow (by norm_num)
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
  set A : ℝ := Real.sqrt (t₁ - t₀)
  set B : ℝ := Real.sqrt (∫ s in Icc t₀ t₁, ‖v s‖ ^ 2)
  have hA_sq : A ^ 2 = t₁ - t₀ := Real.sq_sqrt (sub_nonneg.mpr ht)
  have hB_sq : B ^ 2 = ∫ s in Icc t₀ t₁, ‖v s‖ ^ 2 :=
    Real.sq_sqrt (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)
  rcases ht.eq_or_lt with rfl | hlt
  · simp [A, Icc_self]
  by_cases hB0 : B = 0
  · have hsq0 : ∫ s in Icc t₀ t₁, ‖v s‖ ^ 2 = 0 := by nlinarith [hB_sq, hB0]
    have hae0 : (fun s ↦ ‖v s‖ ^ 2) =ᵐ[volume.restrict (Icc t₀ t₁)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hv2_int).mp hsq0
    have hv0 : (fun s ↦ ‖v s‖) =ᵐ[volume.restrict (Icc t₀ t₁)] fun _ ↦ (0 : ℝ) :=
      hae0.mono fun s hs ↦ sq_eq_zero_iff.mp hs
    rw [integral_congr_ae hv0, integral_zero, hB0, mul_zero]
  · have hA_pos : 0 < A := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hB_pos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
    have hsum_int : IntegrableOn (fun s ↦ B / A + (A / B) * ‖v s‖ ^ 2) (Icc t₀ t₁) volume :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        (hv2_int.const_mul (A / B))).congr_fun (fun _ _ ↦ rfl) measurableSet_Icc
    have hmono : (∫ s in Icc t₀ t₁, ‖v s‖) ≤
        ∫ s in Icc t₀ t₁, (B / A + (A / B) * ‖v s‖ ^ 2) / 2 := by
      refine setIntegral_mono_on hv_int (hsum_int.div_const 2) measurableSet_Icc fun s _ ↦ ?_
      rw [le_div_iff₀ two_pos]
      have hdiv : 2 * ‖v s‖ * (A * B) ≤ B ^ 2 + A ^ 2 * ‖v s‖ ^ 2 := by
        nlinarith [sq_nonneg (B - A * ‖v s‖)]
      calc ‖v s‖ * 2 = (2 * ‖v s‖ * (A * B)) / (A * B) := by field_simp [hA_pos.ne', hB_pos.ne']
        _ ≤ (B ^ 2 + A ^ 2 * ‖v s‖ ^ 2) / (A * B) :=
            div_le_div_of_nonneg_right hdiv (mul_pos hA_pos hB_pos).le
        _ = B / A + (A / B) * ‖v s‖ ^ 2 := by field_simp [hA_pos.ne', hB_pos.ne']
    have heval : (∫ s in Icc t₀ t₁, (B / A + (A / B) * ‖v s‖ ^ 2) / 2) = A * B := by
      have h1 : IntegrableOn (fun _ : ℝ ↦ B / A) (Icc t₀ t₁) volume :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hadd := integral_add h1 (hv2_int.const_mul (A / B))
      change (∫ s in Icc t₀ t₁, (B / A + (A / B) * ‖v s‖ ^ 2)) = _ at hadd
      rw [integral_div, hadd, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlt.le), integral_const_mul, mul_comm (t₁ - t₀),
        ← hA_sq, ← hB_sq]
      field_simp [hA_pos.ne', hB_pos.ne']; ring
    exact hmono.trans_eq heval

/-- Density of globally continuous controls $v \in C(\mathbb{R}, U)$ in $L^2(t_0, t_1; U)$. -/
theorem exists_continuous_control_integral_norm_sq_sub_le {t₀ t₁ ε : ℝ} {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁))) (hε : 0 < ε) :
    ∃ v : ℝ → U, Continuous v ∧ MemLp v 2 (volume.restrict (Icc t₀ t₁)) ∧
      (∫ s in Icc t₀ t₁, ‖u s - v s‖ ^ 2) ≤ ε := by
  have hu_ind : MemLp ((Icc t₀ t₁).indicator u) (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]
    exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hu
  obtain ⟨v, hv_int, hv_mem⟩ :=
    hu_ind.exists_boundedContinuous_integral_rpow_sub_le zero_lt_two hε
  have hv_mem_icc : MemLp (v : ℝ → U) 2 (volume.restrict (Icc t₀ t₁)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact hv_mem.mono_measure Measure.restrict_le_self
  refine ⟨v, v.continuous, hv_mem_icc, ?_⟩
  have hdiff_mem : MemLp (fun s ↦ (Icc t₀ t₁).indicator u s - v s) 2 volume := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact hu_ind.sub hv_mem
  have hdiff_int : Integrable (fun s ↦ ‖(Icc t₀ t₁).indicator u s - v s‖ ^ (2 : ℝ)) volume := by
    simpa only [Real.rpow_two] using hdiff_mem.integrable_norm_pow (by norm_num)
  calc (∫ s in Icc t₀ t₁, ‖u s - v s‖ ^ 2)
    _ = ∫ s in Icc t₀ t₁, ‖(Icc t₀ t₁).indicator u s - v s‖ ^ (2 : ℝ) :=
        setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by
          rw [indicator_of_mem hs, Real.rpow_two]
    _ ≤ ∫ s, ‖(Icc t₀ t₁).indicator u s - v s‖ ^ (2 : ℝ) :=
        setIntegral_le_integral hdiff_int (Filter.Eventually.of_forall fun _ ↦ by positivity)
    _ ≤ ε := hv_int

end GronwallAndDensity

/-! ### 2. Global Carathéodory Existence under State-Lipschitz Vector Fields -/

section StateLipschitzExistence

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Carathéodory global existence on `Set.univ`** for $L^2$ controls under continuous,
state-Lipschitz `f` and `g`. -/
theorem exists_admissibleControlTrajOn_univ {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {t₀ t₁ L_f L_g : ℝ} (ht : t₀ ≤ t₁) (x : E) {u : ℝ → U}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hf_lip : ∀ t ∈ Icc t₀ t₁, ∀ y₁ y₂, ‖f t y₁ - f t y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hg_lip : ∀ t ∈ Icc t₀ t₁, ∀ y₁ y₂, ‖g t y₁ - g t y₂‖ ≤ L_g * ‖y₁ - y₂‖)
    (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁))) :
    ∃ y : ℝ → E, IsAdmissibleControlTrajOn f g Set.univ t₀ t₁ x u y := by
  let F : ℝ → E → E := fun s z ↦ controlAffineRHS f g s z (u s)
  let k : ℝ → ℝ := fun s ↦ max L_f 0 + max L_g 0 * ‖u s‖
  have hf0_cont : ContinuousOn (fun s ↦ f s 0) (Icc t₀ t₁) :=
    (hf_cont.comp (Continuous.prodMk_left 0)).continuousOn
  have hg0_cont : ContinuousOn (fun s ↦ g s 0) (Icc t₀ t₁) :=
    (hg_cont.comp (Continuous.prodMk_left 0)).continuousOn
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg0_cont
  have hF_meas : ∀ z : E, AEStronglyMeasurable (fun s ↦ F s z) (volume.restrict (Icc t₀ t₁)) :=
    fun z ↦ by
      have hadd := (hf_cont.comp (Continuous.prodMk_left z)).aestronglyMeasurable.add
        ((ContinuousLinearMap.id ℝ (U →L[ℝ] E)).aestronglyMeasurable_comp₂
          (hg_cont.comp (Continuous.prodMk_left z)).aestronglyMeasurable hu.aestronglyMeasurable)
      exact hadd.congr
        (Filter.Eventually.of_forall fun s ↦ (controlAffineRHS_apply f g s z (u s)).symm)
  have hF0_int : IntegrableOn (fun s ↦ F s 0) (Icc t₀ t₁) volume := by
    have hg0u_int : IntegrableOn (fun s ↦ g s 0 (u s)) (Icc t₀ t₁) volume := by
      refine ((integrableOn_norm_of_memLp_two hu).const_mul (max M₀ 0)).mono'
        ((ContinuousLinearMap.id ℝ (U →L[ℝ] E)).aestronglyMeasurable_comp₂
          (hg0_cont.aestronglyMeasurable measurableSet_Icc) hu.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact ((g s 0).le_opNorm (u s)).trans
        (mul_le_mul_of_nonneg_right ((hM₀ s hs).trans (le_max_left M₀ 0)) (norm_nonneg _))
    exact (hf0_cont.integrableOn_Icc.add hg0u_int).congr_fun
      (fun s _ ↦ (controlAffineRHS_apply f g s 0 (u s)).symm) measurableSet_Icc
  have hode : ODE.IsCaratheodoryLipschitzOn F t₀ t₁ k := by
    rw [ODE.isCaratheodoryLipschitzOn_iff]
    refine ⟨ht, integrableOn_affine_norm_control hu (max L_f 0) (max L_g 0),
      Filter.Eventually.of_forall fun _ ↦ by positivity, hF_meas, hF0_int, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs z₁ z₂
    exact norm_controlAffineRHS_sub_same_control_le
      ((hf_lip s hs z₁ z₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      ((hg_lip s hs z₁ z₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  exact ⟨hode.forwardSol x, isAdmissibleControlTrajOn_iff.mpr
    ⟨ht, hode.continuousOn_forwardSol x, fun _ _ ↦ mem_univ _,
      hu, hode.integrableOn_comp (hode.continuousOn_forwardSol x),
      hode.forwardSol_eq_add_intervalIntegral x⟩⟩

end StateLipschitzExistence

/-! ### 3. Global Carathéodory Existence under One-Sided Dissipative Growth -/

section DissipativeExistence

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **A priori Hilbert-space energy Grönwall bound** under one-sided dissipative drift growth
$\langle y(s), f(s, y(s))\rangle_{\mathbb{R}} \le C_f (1 + \|y(s)\|^2)$ and linear control growth
$\|g(s, y(s))\| \le C_g (1 + \|y(s)\|)$. -/
theorem IsAdmissibleControlTrajOn.one_add_norm_sq_le_of_dissipative
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {t₀ t₁ C_f C_g : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E}
    (hy : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u y)
    (hCf : 0 ≤ C_f) (hCg : 0 ≤ C_g)
    (hdiss : ∀ s ∈ Icc t₀ t₁, ⟪y s, f s (y s)⟫_ℝ ≤ C_f * (1 + ‖y s‖ ^ 2))
    (hg_lin : ∀ s ∈ Icc t₀ t₁, ‖g s (y s)‖ ≤ C_g * (1 + ‖y s‖)) :
    ∀ t ∈ Icc t₀ t₁,
      1 + ‖y t‖ ^ 2 ≤
        (1 + ‖x‖ ^ 2) * Real.exp (∫ s in t₀..t, (2 * C_f + 4 * C_g * ‖u s‖)) := by
  let φ : ℝ → ℝ := fun s ↦ 1 + ⟪y s, y s⟫_ℝ
  let k : ℝ → ℝ := fun s ↦ 2 * C_f + 4 * C_g * ‖u s‖
  have hφ_eq : ∀ s, φ s = 1 + ‖y s‖ ^ 2 := fun s ↦ by simp [φ]
  have hφ_cont : ContinuousOn φ (Icc t₀ t₁) := by
    have hcont : ContinuousOn (fun s ↦ 1 + ‖y s‖ ^ 2) (Icc t₀ t₁) :=
      continuousOn_const.add (hy.continuousOn.norm.pow 2)
    exact hcont.congr fun s _ ↦ hφ_eq s
  have hk_int : IntegrableOn k (Icc t₀ t₁) volume :=
    integrableOn_affine_norm_control hy.memLp_control (2 * C_f) (4 * C_g)
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  have hkφ_int : IntegrableOn (fun s ↦ k s * φ s) (Icc t₀ t₁) volume := by
    refine (hk_int.norm.mul_const (max Mφ 0)).mono'
      (hk_int.aestronglyMeasurable.mul (hφ_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hMφ s hs).trans (le_max_left Mφ 0)) (norm_nonneg _)
  have hgr : ∀ r ∈ Icc t₀ t₁, φ r ≤ (1 + ‖x‖ ^ 2) + ∫ s in t₀..r, k s * φ s := by
    intro r hr
    have hy_r := hy.restrict_left hr.1 hr.2
    have hψ_smooth : ContDiff ℝ 1 (fun q : E × E ↦ 1 + ⟪q.1, q.2⟫_ℝ) :=
      contDiff_const.add contDiff_inner
    have hφ_ac : AbsolutelyContinuousOnInterval φ t₀ r :=
      (hy_r.absolutelyContinuousOnInterval.prodMk
        hy_r.absolutelyContinuousOnInterval).comp_of_contDiffAt
        (φ := fun q : E × E ↦ 1 + ⟪q.1, q.2⟫_ℝ) fun _ _ ↦ hψ_smooth.contDiffAt
    have hkφ_ir : IntervalIntegrable (fun s ↦ k s * φ s) volume t₀ r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hkφ_int.mono_set (Icc_subset_Icc_right hr.2))
    have hderiv_le : ∀ᵐ s ∂volume.restrict (Icc t₀ r), deriv φ s ≤ k s * φ s := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hy_r.ae_hasDerivAt] with s hys hsr
      have hs₁ : s ∈ Icc t₀ t₁ := ⟨hsr.1, hsr.2.trans hr.2⟩
      set V := controlAffineRHS f g s (y s) (u s)
      have hdφ : HasDerivAt φ (2 * ⟪y s, V⟫_ℝ) s := by
        have hd_in := ((hys hsr).inner ℝ (hys hsr)).const_add 1
        exact hd_in.congr_deriv (by rw [real_inner_comm V (y s)]; ring)
      have hgu : ⟪y s, g s (y s) (u s)⟫_ℝ ≤ 2 * C_g * ‖u s‖ * (1 + ‖y s‖ ^ 2) := by
        have h1 : ⟪y s, g s (y s) (u s)⟫_ℝ ≤ ‖y s‖ * (‖g s (y s)‖ * ‖u s‖) :=
          (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((g s (y s)).le_opNorm (u s)) (norm_nonneg _))
        have h2 : ‖y s‖ * (‖g s (y s)‖ * ‖u s‖) ≤ C_g * ‖u s‖ * (‖y s‖ + ‖y s‖ ^ 2) := by
          have hmul := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hg_lin s hs₁) (norm_nonneg (u s))) (norm_nonneg (y s))
          linarith [show ‖y s‖ * (C_g * (1 + ‖y s‖) * ‖u s‖) =
            C_g * ‖u s‖ * (‖y s‖ + ‖y s‖ ^ 2) by ring]
        have h3 : ‖y s‖ + ‖y s‖ ^ 2 ≤ 2 * (1 + ‖y s‖ ^ 2) := by
          nlinarith [sq_nonneg (‖y s‖ - 1)]
        have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hCg (norm_nonneg (u s)))
        linarith
      have hV_eq : ⟪y s, V⟫_ℝ = ⟪y s, f s (y s)⟫_ℝ + ⟪y s, g s (y s) (u s)⟫_ℝ := by
        dsimp only [V]; rw [controlAffineRHS_apply, inner_add_right]
      rw [hdφ.deriv, hV_eq, hφ_eq s]
      dsimp only [k]
      linarith [hdiss s hs₁]
    have hsub_le : φ r - φ t₀ ≤ ∫ s in t₀..r, k s * φ s := by
      rw [← hφ_ac.integral_deriv_eq_sub]
      exact intervalIntegral.integral_mono_ae_restrict hr.1 hφ_ac.intervalIntegrable_deriv
        hkφ_ir hderiv_le
    have hφ0 : φ t₀ = 1 + ‖x‖ ^ 2 := by rw [hφ_eq t₀, hy.init_eq]
    linarith
  intro t ht
  rw [← hφ_eq t]
  exact ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hφ_cont hk_int
    (Filter.Eventually.of_forall fun s ↦ by dsimp only [k]; positivity) hgr t ht

/-- **Global Carathéodory existence under local Lipschitz regularity, one-sided dissipative drift,
and linear control growth** on any complete real Hilbert space. -/
theorem exists_admissibleControlTrajOn_univ_of_dissipative_linear_control
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {t₀ t₁ C_f C_g : ℝ}
    (ht : t₀ ≤ t₁) (x : E) {u : ℝ → U}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hlip_f : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ t₁,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R,
        ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_g : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ t₁,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R,
        ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hdiss_f : ∀ t ∈ Icc t₀ t₁, ∀ z : E, ⟪z, f t z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_lin : ∀ t ∈ Icc t₀ t₁, ∀ z : E, ‖g t z‖ ≤ C_g * (1 + ‖z‖))
    (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁))) :
    ∃ y : ℝ → E, IsAdmissibleControlTrajOn f g Set.univ t₀ t₁ x u y := by
  set Cf' : ℝ := max C_f 0
  set Cg' : ℝ := max C_g 0
  have hCf'0 : 0 ≤ Cf' := le_max_right C_f 0
  have hCg'0 : 0 ≤ Cg' := le_max_right C_g 0
  let k : ℝ → ℝ := fun s ↦ 4 * Cf' + 4 * Cg' * ‖u s‖
  have hk_int : IntegrableOn k (Icc t₀ t₁) volume :=
    integrableOn_affine_norm_control hu (4 * Cf') (4 * Cg')
  set M_sq : ℝ := (1 + ‖x‖ ^ 2) * Real.exp (∫ s in t₀..t₁, k s)
  set R : ℝ := max 1 (Real.sqrt M_sq)
  have hR1 : 1 ≤ R := le_max_left 1 _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  let ρ : E → E := TauCeti.radialRetraction R
  let fR : ℝ → E → E := fun t z ↦ f t (ρ z)
  let gR : ℝ → E → (U →L[ℝ] E) := fun t z ↦ g t (ρ z)
  have hρ_lip : LipschitzWith 2 ρ := TauCeti.lipschitzWith_radialRetraction hR0
  have hfR_cont : Continuous (Function.uncurry fR) :=
    hf_cont.comp (continuous_fst.prodMk (hρ_lip.continuous.comp continuous_snd))
  have hgR_cont : Continuous (Function.uncurry gR) :=
    hg_cont.comp (continuous_fst.prodMk (hρ_lip.continuous.comp continuous_snd))
  obtain ⟨Lf, hLf0, hLf⟩ := hlip_f R
  obtain ⟨Lg, hLg0, hLg⟩ := hlip_g R
  have hfR_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ z₂, ‖fR t z₁ - fR t z₂‖ ≤ (2 * Lf) * ‖z₁ - z₂‖ := by
    intro t htm z₁ z₂
    calc ‖f t (ρ z₁) - f t (ρ z₂)‖
      _ ≤ Lf * ‖ρ z₁ - ρ z₂‖ := hLf t htm _ (TauCeti.radialRetraction_mem_closedBall hR0 z₁)
            _ (TauCeti.radialRetraction_mem_closedBall hR0 z₂)
      _ ≤ Lf * ((2 : ℝ≥0) * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left (hρ_lip.norm_sub_le z₁ z₂) hLf0
      _ = (2 * Lf) * ‖z₁ - z₂‖ := by push_cast; ring
  have hgR_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ z₂, ‖gR t z₁ - gR t z₂‖ ≤ (2 * Lg) * ‖z₁ - z₂‖ := by
    intro t htm z₁ z₂
    calc ‖g t (ρ z₁) - g t (ρ z₂)‖
      _ ≤ Lg * ‖ρ z₁ - ρ z₂‖ := hLg t htm _ (TauCeti.radialRetraction_mem_closedBall hR0 z₁)
            _ (TauCeti.radialRetraction_mem_closedBall hR0 z₂)
      _ ≤ Lg * ((2 : ℝ≥0) * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left (hρ_lip.norm_sub_le z₁ z₂) hLg0
      _ = (2 * Lg) * ‖z₁ - z₂‖ := by push_cast; ring
  obtain ⟨y, hy⟩ := exists_admissibleControlTrajOn_univ ht x hfR_cont hgR_cont hfR_lip hgR_lip hu
  have hdiss_fR : ∀ s ∈ Icc t₀ t₁, ⟪y s, fR s (y s)⟫_ℝ ≤ (2 * Cf') * (1 + ‖y s‖ ^ 2) := by
    intro s hs
    set z := y s
    by_cases hzR : ‖z‖ ≤ R
    · have hρz : ρ z = z := TauCeti.radialRetraction_of_norm_le hzR
      dsimp only [fR]; rw [hρz]
      have h1 : C_f * (1 + ‖z‖ ^ 2) ≤ Cf' * (1 + ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left C_f 0) (by positivity)
      nlinarith [hdiss_f s hs z, h1, hCf'0, sq_nonneg ‖z‖]
    · have hRz : R ≤ ‖z‖ := le_of_not_ge hzR
      have hR_pos : 0 < R := zero_lt_one.trans_le hR1
      have hz_pos : 0 < ‖z‖ := hR_pos.trans_le hRz
      have hdiv_pos : 0 < R / ‖z‖ := div_pos hR_pos hz_pos
      have hρz : ρ z = (R / ‖z‖) • z := TauCeti.radialRetraction_of_le_norm hRz
      have hρ_norm : ‖ρ z‖ = R := by
        rw [TauCeti.norm_radialRetraction hR0 z, min_eq_right hRz]
      have hscaled : (R / ‖z‖) * ⟪z, fR s z⟫_ℝ ≤ Cf' * (1 + R ^ 2) := by
        have heq : (R / ‖z‖) * ⟪z, fR s z⟫_ℝ = ⟪ρ z, f s (ρ z)⟫_ℝ := by
          dsimp only [fR]; rw [← real_inner_smul_left, ← hρz]
        rw [heq]
        exact (hdiss_f s hs (ρ z)).trans (by
          rw [hρ_norm]; exact mul_le_mul_of_nonneg_right (le_max_left C_f 0) (by positivity))
      have hdom : Cf' * (1 + R ^ 2) ≤ (R / ‖z‖) * ((2 * Cf') * (1 + ‖z‖ ^ 2)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hz_pos]
        have hpoly : (1 + R ^ 2) * ‖z‖ ≤ R * (2 * (1 + ‖z‖ ^ 2)) := by
          nlinarith [mul_nonneg (mul_nonneg hR0 hz_pos.le) (sub_nonneg.mpr hRz),
            mul_nonneg hz_pos.le (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hR1
              (hR1.trans hRz)))]
        nlinarith [mul_le_mul_of_nonneg_left hpoly hCf'0]
      exact (mul_le_mul_iff_right₀ hdiv_pos).mp (hscaled.trans hdom)
  have hgR_lin : ∀ s ∈ Icc t₀ t₁, ‖gR s (y s)‖ ≤ Cg' * (1 + ‖y s‖) := by
    intro s hs
    have hnorm_le : ‖ρ (y s)‖ ≤ ‖y s‖ := by
      rw [TauCeti.norm_radialRetraction hR0]; exact min_le_left _ _
    calc ‖g s (ρ (y s))‖ ≤ C_g * (1 + ‖ρ (y s)‖) := hg_lin s hs (ρ (y s))
      _ ≤ Cg' * (1 + ‖ρ (y s)‖) := mul_le_mul_of_nonneg_right (le_max_left C_g 0) (by positivity)
      _ ≤ Cg' * (1 + ‖y s‖) := mul_le_mul_of_nonneg_left (by linarith) hCg'0
  have henergy := hy.one_add_norm_sq_le_of_dissipative (by positivity) hCg'0 hdiss_fR hgR_lin
  have hy_in_ball : ∀ s ∈ Icc t₀ t₁, ‖y s‖ ≤ R := by
    intro s hs
    have hk_mono : (∫ τ in t₀..s, k τ) ≤ ∫ τ in t₀..t₁, k τ :=
      intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Filter.Eventually.of_forall fun τ ↦ by
          change (0 : ℝ) ≤ 4 * Cf' + 4 * Cg' * ‖u τ‖; positivity)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hk_int)
    have h1 : 1 + ‖y s‖ ^ 2 ≤ M_sq := by
      have he := henergy s hs
      have hkeq : (fun τ ↦ 2 * (2 * Cf') + 4 * Cg' * ‖u τ‖) = k := by ext τ; dsimp only [k]; ring
      rw [hkeq] at he
      exact he.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk_mono) (by positivity))
    have hsq : ‖y s‖ ^ 2 ≤ M_sq := by linarith
    calc ‖y s‖ = Real.sqrt (‖y s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt M_sq := Real.sqrt_le_sqrt hsq
      _ ≤ R := le_max_right 1 _
  have hrhs_eq : ∀ s ∈ Icc t₀ t₁,
      controlAffineRHS fR gR s (y s) (u s) = controlAffineRHS f g s (y s) (u s) := fun s hs ↦ by
    have hρy : ρ (y s) = y s := TauCeti.radialRetraction_of_norm_le (hy_in_ball s hs)
    simp only [controlAffineRHS_apply, fR, gR, hρy]
  refine ⟨y, isAdmissibleControlTrajOn_iff.mpr ⟨ht, hy.continuousOn, fun _ _ ↦ mem_univ _,
    hy.memLp_control, hy.integrableOn_rhs.congr_fun hrhs_eq measurableSet_Icc, fun t htm ↦ ?_⟩⟩
  rw [hy.eq_add_integral t htm]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le htm.1] at hs
  exact hrhs_eq s ⟨hs.1, hs.2.trans htm.2⟩

/-- **Global Carathéodory existence under local Lipschitz regularity, one-sided dissipative drift
$\langle z, f(t, z)\rangle_{\mathbb{R}} \le C_f (1 + \|z\|^2)$, and bounded control operator
$\|g(t, z)\| \le C_g$** on any complete real Hilbert space. -/
theorem exists_admissibleControlTrajOn_univ_of_dissipative
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {t₀ t₁ C_f C_g : ℝ}
    (ht : t₀ ≤ t₁) (x : E) {u : ℝ → U}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hlip_f : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ t₁,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R,
        ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_g : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ t₁,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R,
        ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hdiss_f : ∀ t ∈ Icc t₀ t₁, ∀ z : E, ⟪z, f t z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_bdd : ∀ t ∈ Icc t₀ t₁, ∀ z : E, ‖g t z‖ ≤ C_g)
    (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁))) :
    ∃ y : ℝ → E, IsAdmissibleControlTrajOn f g Set.univ t₀ t₁ x u y :=
  exists_admissibleControlTrajOn_univ_of_dissipative_linear_control (C_g := max C_g 0)
    ht x hf_cont hg_cont hlip_f hlip_g hdiss_f
    (fun t htm z ↦ by
      have h1 : ‖g t z‖ ≤ max C_g 0 := (hg_bdd t htm z).trans (le_max_left C_g 0)
      nlinarith [h1, le_max_right C_g 0, norm_nonneg z]) hu

end DissipativeExistence

/-! ### 4. Canonical Open-Loop Trajectory Selector `controlTrajectory` -/

section ControlTrajectory

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Canonical open-loop state trajectory on $[t_0, t_1]$ starting from $x$ under control $u$. -/
noncomputable def controlTrajectory (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (t₀ t₁ : ℝ) (x : E) (u : ℝ → U) : ℝ → E := by
  classical
  exact if h : ∃ y, IsAdmissibleControlTrajOn f g Set.univ t₀ t₁ x u y then
    Set.IccExtend h.choose_spec.le (fun t : Set.Icc t₀ t₁ ↦ h.choose t)
  else Function.const ℝ x

/-- Definitional unfolding of `controlTrajectory`. -/
theorem controlTrajectory_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (t₀ t₁ : ℝ) (x : E) (u : ℝ → U) :
    controlTrajectory f g t₀ t₁ x u =
      @dite _ (∃ y, IsAdmissibleControlTrajOn f g Set.univ t₀ t₁ x u y)
        (Classical.propDecidable _)
        (fun h ↦ Set.IccExtend h.choose_spec.le (fun t : Set.Icc t₀ t₁ ↦ h.choose t))
        (fun _ ↦ Function.const ℝ x) := by rfl

/-- Whenever an admissible trajectory exists on `Set.univ`, `controlTrajectory` is admissible
on $[t_0, t_1]$. -/
theorem isAdmissibleControlTrajOn_controlTrajectory_of_exists
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {t₀ t₁ : ℝ} {x : E} {u : ℝ → U}
    (hex : ∃ y, IsAdmissibleControlTrajOn f g Set.univ t₀ t₁ x u y) :
    IsAdmissibleControlTrajOn f g Set.univ t₀ t₁ x u (controlTrajectory f g t₀ t₁ x u) := by
  rw [controlTrajectory_def]
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec.congr_traj_on fun t ht ↦
    (Set.IccExtend_of_mem hex.choose_spec.le (fun s : Icc t₀ t₁ ↦ hex.choose s) ht).symm

@[simp, grind =]
theorem controlTrajectory_init (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (t₀ t₁ : ℝ) (x : E) (u : ℝ → U) :
    controlTrajectory f g t₀ t₁ x u t₀ = x := by
  by_cases hex : ∃ y, IsAdmissibleControlTrajOn f g Set.univ t₀ t₁ x u y
  · exact (isAdmissibleControlTrajOn_controlTrajectory_of_exists hex).init_eq
  · rw [controlTrajectory_def]
    simp only [hex, ↓reduceDIte, Function.const_apply]

/-- Specification of `controlTrajectory` under continuous, state-Lipschitz `f` and `g`. -/
theorem isAdmissibleControlTrajOn_controlTrajectory [CompleteSpace E]
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {t₀ t₁ L_f L_g : ℝ}
    (ht : t₀ ≤ t₁) (x : E) {u : ℝ → U}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hf_lip : ∀ t ∈ Icc t₀ t₁, ∀ y₁ y₂, ‖f t y₁ - f t y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hg_lip : ∀ t ∈ Icc t₀ t₁, ∀ y₁ y₂, ‖g t y₁ - g t y₂‖ ≤ L_g * ‖y₁ - y₂‖)
    (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁))) :
    IsAdmissibleControlTrajOn f g Set.univ t₀ t₁ x u (controlTrajectory f g t₀ t₁ x u) :=
  isAdmissibleControlTrajOn_controlTrajectory_of_exists
    (exists_admissibleControlTrajOn_univ ht x hf_cont hg_cont hf_lip hg_lip hu)

/-- Alias for `isAdmissibleControlTrajOn_controlTrajectory`. -/
theorem controlTrajectory_spec [CompleteSpace E]
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {t₀ t₁ L_f L_g : ℝ}
    (ht : t₀ ≤ t₁) (x : E) {u : ℝ → U}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hf_lip : ∀ t ∈ Icc t₀ t₁, ∀ y₁ y₂, ‖f t y₁ - f t y₂‖ ≤ L_f * ‖y₁ - y₂‖)
    (hg_lip : ∀ t ∈ Icc t₀ t₁, ∀ y₁ y₂, ‖g t y₁ - g t y₂‖ ≤ L_g * ‖y₁ - y₂‖)
    (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁))) :
    IsAdmissibleControlTrajOn f g Set.univ t₀ t₁ x u (controlTrajectory f g t₀ t₁ x u) :=
  isAdmissibleControlTrajOn_controlTrajectory ht x hf_cont hg_cont hf_lip hg_lip hu

/-- Any admissible trajectory on $[t_0, t_1]$ under state-Lipschitz `f, g` agrees on $[t_0, t_1]$
with `controlTrajectory` for any a.e.-equal control. -/
theorem IsAdmissibleControlTrajOn.eq_on_controlTrajectory [CompleteSpace E]
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {t₀ t₁ L_f L_g : ℝ} {x : E} {u₁ u₂ : ℝ → U} {y : ℝ → E}
    (hy : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u₁ y)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hf_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hg_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ z₂, ‖g t z₁ - g t z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hu : u₁ =ᵐ[volume.restrict (Icc t₀ t₁)] u₂) :
    EqOn y (controlTrajectory f g t₀ t₁ x u₂) (Icc t₀ t₁) := by
  have hadm₂ := isAdmissibleControlTrajOn_controlTrajectory hy.le x hf_cont hg_cont hf_lip hg_lip
    (hy.memLp_control.ae_eq hu)
  exact hy.eq_on_of_locallyLipschitz hadm₂ hu
    (fun _ ↦ ⟨max L_f 0, le_max_right _ _, fun t ht z₁ _ z₂ _ ↦
      (hf_lip t ht z₁ z₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩)
    (fun _ ↦ ⟨max L_g 0, le_max_right _ _, fun t ht z₁ _ z₂ _ ↦
      (hg_lip t ht z₁ z₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩)

/-- Symmetric form of `IsAdmissibleControlTrajOn.eq_on_controlTrajectory`. -/
theorem controlTrajectory_eq_of_isAdmissibleControlTrajOn [CompleteSpace E]
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {t₀ t₁ L_f L_g : ℝ} {x : E} {u₁ u₂ : ℝ → U} {y : ℝ → E}
    (hy : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u₁ y)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hf_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hg_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ z₂, ‖g t z₁ - g t z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hu : u₁ =ᵐ[volume.restrict (Icc t₀ t₁)] u₂) :
    EqOn (controlTrajectory f g t₀ t₁ x u₂) y (Icc t₀ t₁) :=
  (hy.eq_on_controlTrajectory hf_cont hg_cont hf_lip hg_lip hu).symm

/-- Almost-everywhere invariance of `controlTrajectory` under continuous, state-Lipschitz `f, g`. -/
theorem controlTrajectory_congr_ae [CompleteSpace E]
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {t₀ t₁ L_f L_g : ℝ}
    (ht : t₀ ≤ t₁) (x : E) {u₁ u₂ : ℝ → U}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hf_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ z₂, ‖f t z₁ - f t z₂‖ ≤ L_f * ‖z₁ - z₂‖)
    (hg_lip : ∀ t ∈ Icc t₀ t₁, ∀ z₁ z₂, ‖g t z₁ - g t z₂‖ ≤ L_g * ‖z₁ - z₂‖)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Icc t₀ t₁)))
    (hu : u₁ =ᵐ[volume.restrict (Icc t₀ t₁)] u₂) :
    controlTrajectory f g t₀ t₁ x u₁ = controlTrajectory f g t₀ t₁ x u₂ := by
  have hex₁ := exists_admissibleControlTrajOn_univ ht x hf_cont hg_cont hf_lip hg_lip hu₁
  have hex₂ := exists_admissibleControlTrajOn_univ ht x hf_cont hg_cont hf_lip hg_lip
    (hu₁.ae_eq hu)
  have heq_on : EqOn hex₁.choose hex₂.choose (Icc t₀ t₁) :=
    hex₁.choose_spec.eq_on_of_locallyLipschitz hex₂.choose_spec hu
      (fun _ ↦ ⟨max L_f 0, le_max_right _ _, fun t htm z₁ _ z₂ _ ↦
        (hf_lip t htm z₁ z₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩)
      (fun _ ↦ ⟨max L_g 0, le_max_right _ _, fun t htm z₁ _ z₂ _ ↦
        (hg_lip t htm z₁ z₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩)
  ext s
  rw [controlTrajectory_def, controlTrajectory_def]
  simp only [hex₁, hex₂, ↓reduceDIte]
  exact heq_on (Set.projIcc t₀ t₁ ht s).2

end ControlTrajectory

section DissipativeControlTrajectory

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Specification of `controlTrajectory` under local Lipschitz regularity, one-sided dissipative
drift, and bounded control operator. -/
theorem isAdmissibleControlTrajOn_controlTrajectory_of_dissipative
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {t₀ t₁ C_f C_g : ℝ}
    (ht : t₀ ≤ t₁) (x : E) {u : ℝ → U}
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hlip_f : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ t₁,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R,
        ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_g : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ t₁,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R,
        ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hdiss_f : ∀ t ∈ Icc t₀ t₁, ∀ z : E, ⟪z, f t z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_bdd : ∀ t ∈ Icc t₀ t₁, ∀ z : E, ‖g t z‖ ≤ C_g)
    (hu : MemLp u 2 (volume.restrict (Icc t₀ t₁))) :
    IsAdmissibleControlTrajOn f g Set.univ t₀ t₁ x u (controlTrajectory f g t₀ t₁ x u) :=
  isAdmissibleControlTrajOn_controlTrajectory_of_exists
    (exists_admissibleControlTrajOn_univ_of_dissipative ht x hf_cont hg_cont hlip_f hlip_g
      hdiss_f hg_bdd hu)

/-- Uniqueness agreement with `controlTrajectory` on $[t_0, t_1]$ under local Lipschitz regularity,
one-sided dissipative drift, and bounded control operator. -/
theorem IsAdmissibleControlTrajOn.eq_on_controlTrajectory_of_dissipative
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
    {t₀ t₁ C_f C_g : ℝ} {x : E} {u₁ u₂ : ℝ → U} {y : ℝ → E}
    (hy : IsAdmissibleControlTrajOn f g Ω t₀ t₁ x u₁ y)
    (hf_cont : Continuous (Function.uncurry f)) (hg_cont : Continuous (Function.uncurry g))
    (hlip_f : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ t₁,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R,
        ‖f t z₁ - f t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hlip_g : ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc t₀ t₁,
      ∀ z₁ ∈ Metric.closedBall (0 : E) R, ∀ z₂ ∈ Metric.closedBall (0 : E) R,
        ‖g t z₁ - g t z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hdiss_f : ∀ t ∈ Icc t₀ t₁, ∀ z : E, ⟪z, f t z⟫_ℝ ≤ C_f * (1 + ‖z‖ ^ 2))
    (hg_bdd : ∀ t ∈ Icc t₀ t₁, ∀ z : E, ‖g t z‖ ≤ C_g)
    (hu : u₁ =ᵐ[volume.restrict (Icc t₀ t₁)] u₂) :
    EqOn y (controlTrajectory f g t₀ t₁ x u₂) (Icc t₀ t₁) :=
  hy.eq_on_of_locallyLipschitz
    (isAdmissibleControlTrajOn_controlTrajectory_of_dissipative hy.le x hf_cont hg_cont
      hlip_f hlip_g hdiss_f hg_bdd (hy.memLp_control.ae_eq hu))
    hu hlip_f hlip_g

end DissipativeControlTrajectory

/-! ### 5. Domain-Authentic Cubic Allen–Cahn Existence Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Global Carathéodory trajectory existence on `EuclideanSpace ℝ (Fin 2)` over $[0, 1]$ for the
non-globally-Lipschitz cubic reaction drift $f(t, y)_i = y_i - y_i^3$ and identity control map. -/
theorem exists_admissibleControlTrajOn_allenCahn_euclidean_fin2
    (x : EuclideanSpace ℝ (Fin 2)) {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hu : MemLp u 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 2),
      IsAdmissibleControlTrajOn
        (fun _ (z : EuclideanSpace ℝ (Fin 2)) ↦
          WithLp.toLp 2 (fun i : Fin 2 ↦ z i - z i ^ 3))
        (fun _ _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        Set.univ 0 1 x u y := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let f : ℝ → E2 → E2 := fun _ z ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ z i - z i ^ 3)
  let g : ℝ → E2 → (E2 →L[ℝ] E2) := fun _ _ ↦ ContinuousLinearMap.id ℝ E2
  have hf_cont : Continuous (Function.uncurry f) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦
        ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).sub
        (((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).pow 3))
  refine exists_admissibleControlTrajOn_univ_of_dissipative (C_f := 1) (C_g := 1)
    zero_le_one x hf_cont continuous_const ?_ ?_ ?_ ?_ hu
  · intro R
    set R0 := max R 0
    refine ⟨1 + 3 * R0 ^ 2, by positivity, fun _ _ z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    have hcoord : ∀ i : Fin 2, |(f 0 z₁) i - (f 0 z₂) i| ≤ (1 + 3 * R0 ^ 2) * |z₁ i - z₂ i| := by
      intro i
      have h1 : |z₁ i| ≤ R0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z₁ i).trans
        ((mem_closedBall_zero_iff.mp hz₁).trans (le_max_left R 0))
      have h2 : |z₂ i| ≤ R0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z₂ i).trans
        ((mem_closedBall_zero_iff.mp hz₂).trans (le_max_left R 0))
      have hfac : (f 0 z₁) i - (f 0 z₂) i =
          (z₁ i - z₂ i) * (1 - (z₁ i ^ 2 + z₁ i * z₂ i + z₂ i ^ 2)) := by
        change (z₁ i - z₁ i ^ 3) - (z₂ i - z₂ i ^ 3) = _; ring
      have htri : |1 - (z₁ i ^ 2 + z₁ i * z₂ i + z₂ i ^ 2)| ≤ 1 + 3 * R0 ^ 2 := by
        have hsq1 : z₁ i ^ 2 ≤ R0 ^ 2 := by nlinarith [abs_le.mp h1, le_max_right R 0]
        have hsq2 : z₂ i ^ 2 ≤ R0 ^ 2 := by nlinarith [abs_le.mp h2, le_max_right R 0]
        have hprod : |z₁ i * z₂ i| ≤ R0 ^ 2 := by
          rw [abs_mul]; nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (le_max_right R 0)]
        rw [abs_le] at hprod ⊢
        constructor <;> nlinarith [sq_nonneg (z₁ i), sq_nonneg (z₂ i)]
      rw [hfac, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right htri (abs_nonneg _)
    have hnsq : ‖f 0 z₁ - f 0 z₂‖ ^ 2 ≤ ((1 + 3 * R0 ^ 2) * ‖z₁ - z₂‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Real.norm_eq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hnsq
  · exact fun _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩
  · intro _ _ z
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin 2, (z i - z i ^ 3) * z i ≤ ∑ i : Fin 2, ‖z i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (z i ^ 2)]
    linarith
  · intro _ _ _; exact ContinuousLinearMap.norm_id_le

end Witnesses

end Papers.arxiv_2104_06108

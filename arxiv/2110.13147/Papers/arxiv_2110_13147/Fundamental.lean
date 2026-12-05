module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Diethelm, Hoang The Tuan, "Upper and
   lower estimates for the separation of solutions to fractional differential equations",
   arXiv:2110.13147, https://arxiv.org/abs/2110.13147, DOI:
   https://doi.org/10.1007/s13540-021-00007-x. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13147.Defs

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.UniformSpace.UniformApproximation
import Papers.arxiv_2110_13147.LinearVariation

/-!
# Fundamental Existence, Uniqueness, and Non-Intersection Results

Formalizes global existence, uniqueness, non-intersection, and strict order preservation for
solutions to scalar Caputo fractional initial value problems of order $\alpha \in (0, 1]$ on
intervals $J = [0, T]$ ($T > 0$) or $J = [0, \infty)$ under continuity and Lipschitz assumptions.

## Main declarations

- `Papers.arxiv_2110_13147.caputoIVPSol_unique_Icc`: uniqueness on compact $[0, T]$ via the
  fractional Gronwall inequality.
- `Papers.arxiv_2110_13147.caputoIVPSol_unique`: uniqueness on any admissible $J$.
- `Papers.arxiv_2110_13147.caputoIVPSol_exists_Icc`: existence on compact $[0, T]$ via
  Bielecki-weighted Picard iteration.
- `Papers.arxiv_2110_13147.caputoIVPSol_exists`: existence on any admissible $J$ (including
  $J = [0, \infty)$ by pasting compact solutions).
- `Papers.arxiv_2110_13147.caputoIVPSol_lt_of_lt`: strict monotonicity with respect to initial
  conditions ($x_{10} < x_{20} \implies x_1(t) < x_2(t)$ on $J$).
- `Papers.arxiv_2110_13147.caputoIVPSol_ne_of_ne`: non-intersection of distinct trajectories
  ($x_{10} \neq x_{20} \implies x_1(t) \neq x_2(t)$ on $J$).
- `Papers.arxiv_2110_13147.thm_fundamental`: combined fundamental theorem (parts (i)–(iii)).

## Source correspondence

- `arXiv:2110.13147` (`Diethelm-Tuan-arxiv.tex`): Theorem 2.1 (`\label{thm:fundamental}`,
  parts (i)–(iii)) and Lipschitz condition (2.1).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2110_13147

open Filter MeasureTheory Set
open scoped Topology

/-! ### Uniqueness via Fractional Gronwall -/

/-- Uniqueness of continuous Caputo IVP solutions on a compact interval $[0, T]$ ($T > 0$) under
continuity and Lipschitz continuity of $f$. -/
theorem caputoIVPSol_unique_Icc {α T : ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {x₀ : ℝ} {x y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 < T)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ))
    (hL_cont : ContinuousOn L (Icc 0 T))
    (hLip : ∀ t ∈ Icc 0 T, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    (hx : IsCaputoIVPSol α (Icc 0 T) f x₀ x) (hy : IsCaputoIVPSol α (Icc 0 T) f x₀ y) :
    EqOn x y (Icc 0 T) := by
  obtain ⟨hx_cont, hx_volt⟩ :=
    (isCaputoIVPSol_iff_volterra hα0 hα1 (isSolInterval_Icc hT) hf).mp hx
  obtain ⟨hy_cont, hy_volt⟩ :=
    (isCaputoIVPSol_iff_volterra hα0 hα1 (isSolInterval_Icc hT) hf).mp hy
  let w : ℝ → ℝ := fun s ↦ |x s - y s|
  have hw_cont : ContinuousOn w (Icc 0 T) := (hx_cont.sub hy_cont).abs
  have hw_nn : ∀ s ∈ Ioc 0 T, 0 ≤ w s := fun _ _ ↦ abs_nonneg _
  have hw_int : IntervalIntegrable w volume 0 T := hw_cont.intervalIntegrable_of_Icc hT.le
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  let M : ℝ := max 0 (lStar L T)
  have hM_nn : 0 ≤ M := le_max_left 0 _
  have hstep : ∀ r ∈ Ioc 0 T,
      w r ≤ 0 * r ^ ((1 : ℝ) - 1) +
        (M / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * w s := by
    intro r hr
    have hr_Icc : r ∈ Icc 0 T := Ioc_subset_Icc_self hr
    have hsub_r : Icc 0 r ⊆ Icc 0 T := Icc_subset_Icc_right hr.2
    have hfx_cont : ContinuousOn (fun s ↦ f s (x s)) (Icc 0 r) :=
      (hf.comp (continuousOn_id.prodMk hx_cont) fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub_r
    have hfy_cont : ContinuousOn (fun s ↦ f s (y s)) (Icc 0 r) :=
      (hf.comp (continuousOn_id.prodMk hy_cont) fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub_r
    have hdiff_eq : x r - y r =
        riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s) - f s (y s)) r := by
      have hsub := riemannLiouvilleIntegral_sub (hfx_cont.riemannLiouvilleIntegrable hα0)
        (hfy_cont.riemannLiouvilleIntegrable hα0)
      rw [hx_volt r hr_Icc, hy_volt r hr_Icc]
      change x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s)) r -
          (x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (y s)) r) =
        riemannLiouvilleIntegral α 0 ((fun s ↦ f s (x s)) - (fun s ↦ f s (y s))) r
      rw [hsub]
      ring
    have hbd : |riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s) - f s (y s)) r| ≤
        (M / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * w s := by
      rw [riemannLiouvilleIntegral_def, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_lhs : IntegrableOn (fun s ↦ ‖((r - s) ^ (α - 1) / Real.Gamma α) •
          (f s (x s) - f s (y s))‖) (Ioo 0 r) :=
        (riemannLiouvilleIntegrable_iff.mp
          ((hfx_cont.sub hfy_cont).riemannLiouvilleIntegrable hα0)).norm
      have hint_w : IntegrableOn (fun s ↦ (M / Real.Gamma α) * ((r - s) ^ (α - 1) * w s))
          (Ioo 0 r) := by
        have hw_r := (hw_cont.mono hsub_r).riemannLiouvilleIntegrable hα0
        rw [riemannLiouvilleIntegrable_iff] at hw_r
        have hpull : (fun s ↦ (M / Real.Gamma α) * ((r - s) ^ (α - 1) * w s)) =
            fun s ↦ M * (((r - s) ^ (α - 1) / Real.Gamma α) • w s) := by
          ext s; rw [smul_eq_mul]; ring
        rw [hpull]
        exact hw_r.const_mul M
      calc ∫ s in Ioo 0 r, ‖((r - s) ^ (α - 1) / Real.Gamma α) • (f s (x s) - f s (y s))‖
          ≤ ∫ s in Ioo 0 r, (M / Real.Gamma α) * ((r - s) ^ (α - 1) * w s) := by
            refine setIntegral_mono_on hint_lhs hint_w measurableSet_Ioo fun s hs ↦ ?_
            have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans hr.2⟩
            rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
              abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hG_pos]
            have hLip_s : |f s (x s) - f s (y s)| ≤ M * w s := by
              have h1 := hLip s hs_Icc (x s) (y s)
              have h2 : L s ≤ M := (le_lStar hT.le hL_cont hs_Icc).trans (le_max_right 0 _)
              exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
            calc (r - s) ^ (α - 1) / Real.Gamma α * |f s (x s) - f s (y s)|
                ≤ (r - s) ^ (α - 1) / Real.Gamma α * (M * w s) :=
                  mul_le_mul_of_nonneg_left hLip_s
                    (div_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le hG_pos.le)
              _ = M / Real.Gamma α * ((r - s) ^ (α - 1) * w s) := by ring
        _ = (M / Real.Gamma α) * ∫ s in (0 : ℝ)..r, (r - s) ^ (α - 1) * w s := by
            rw [integral_const_mul, intervalIntegral.integral_of_le hr.1.le,
              integral_Ioc_eq_integral_Ioo]
    simpa [w, hdiff_eq] using hbd
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [hx.eval_zero, hy.eval_zero]
  · have hgron := MeasureTheory.fractional_gronwall_rpow_mittagLeffler hα0 one_pos le_rfl
      hw_nn hw_int (fun _ _ ↦ div_nonneg hM_nn hG_pos.le)
      (fun _ _ _ _ _ ↦ le_rfl) hstep ⟨ht_pos, ht.2⟩ (w := M / Real.Gamma α) le_rfl
    have hw_le0 : w t ≤ 0 := by simpa using hgron
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hw_le0)

/-- Uniqueness of continuous Caputo IVP solutions on any admissible interval $J = [0, T]$ ($T > 0$)
or $J = [0, \infty)$. -/
theorem caputoIVPSol_unique {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {x₀ : ℝ}
    {x y : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    (hx : IsCaputoIVPSol α J f x₀ x) (hy : IsCaputoIVPSol α J f x₀ y) :
    EqOn x y J := by
  rw [isSolInterval_def] at hJ
  rcases hJ with ⟨T, hT, rfl⟩ | rfl
  · exact caputoIVPSol_unique_Icc hα0 hα1 hT hf hL_cont hLip hx hy
  · intro t ht
    let b : ℝ := max 1 t
    have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left 1 t)
    have hsub : Icc 0 b ⊆ Ici 0 := fun _ hs ↦ hs.1
    have huniq := caputoIVPSol_unique_Icc hα0 hα1 hb_pos
      (hf.mono (prod_mono hsub Subset.rfl)) (hL_cont.mono hsub)
      (fun s hs u v ↦ hLip s (hsub hs) u v) (hx.mono hsub) (hy.mono hsub)
    exact huniq ⟨ht, le_max_right 1 t⟩

/-! ### Existence via Bielecki-Weighted Picard Iteration -/

private noncomputable def picardSeq (α : ℝ) (f : ℝ → ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ x₀
  | n + 1 => fun t ↦ x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (picardSeq α f x₀ n s)) t

private lemma continuousOn_picardSeq {α T : ℝ} {f : ℝ → ℝ → ℝ} {x₀ : ℝ}
    (hα0 : 0 < α) (hT : 0 ≤ T)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ)) :
    ∀ n : ℕ, ContinuousOn (picardSeq α f x₀ n) (Icc 0 T)
  | 0 => continuousOn_const
  | n + 1 => by
      have ih := continuousOn_picardSeq (x₀ := x₀) hα0 hT hf n
      have hcomp : ContinuousOn (fun s ↦ f s (picardSeq α f x₀ n s)) (Icc 0 T) :=
        hf.comp (continuousOn_id.prodMk ih) fun s hs ↦ ⟨hs, mem_univ _⟩
      exact continuousOn_const.add (continuousOn_riemannLiouvilleIntegral hα0 hT hcomp)

private lemma bielecki_kernel_bound {α T M δ γ t : ℝ} (hα0 : 0 < α) (_hT : 0 < T)
    (ht : t ∈ Icc 0 T) (hM : 0 < M) (hδ : δ = (α / (4 * (M / Real.Gamma α))) ^ (1 / α))
    (hγ_pos : 0 < γ) (hγ_tail : (M / Real.Gamma α) * (T ^ α / α) * Real.exp (-γ * δ) ≤ 1 / 4) :
    (M / Real.Gamma α) *
        ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)) ≤ 1 / 2 := by
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  let K : ℝ := M / Real.Gamma α
  have hK_pos : 0 < K := div_pos hM hG_pos
  have hδ_pos : 0 < δ := by rw [hδ]; positivity
  have hδ_pow : K * (δ ^ α / α) = 1 / 4 := by
    rw [hδ, ← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
    dsimp only [K]
    field_simp [hM.ne', hG_pos.ne', hα0.ne']
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simp
  · have hint_exp : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)))
        (Ioo 0 t) := by
      refine (Real.integrableOn_sub_rpow_Ioo hα0 t).mono' ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioo
        have hts : t - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
        have hc1 : ContinuousWithinAt (fun u ↦ (t - u) ^ (α - 1)) (Ioo 0 t) s :=
          ((continuousAt_const.sub continuousAt_id).rpow_const (.inl hts)).continuousWithinAt
        have hc2 : ContinuousWithinAt (fun u ↦ Real.exp (-γ * (t - u))) (Ioo 0 t) s :=
          by fun_prop
        exact hc1.mul hc2
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts_pos : 0 < t - s := sub_pos.mpr hs.2
        have hexp_le : Real.exp (-γ * (t - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hts_pos _), abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hts_pos _).le hexp_le
    have hIoo_le : ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)) ≤ 1 / (2 * K) := by
      rcases le_or_gt t δ with htδ | hδt
      · have h1 : ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)) ≤
            ∫ s in Ioo 0 t, (t - s) ^ (α - 1) := by
          refine setIntegral_mono_on hint_exp (Real.integrableOn_sub_rpow_Ioo hα0 t)
            measurableSet_Ioo fun s hs ↦ ?_
          have hts_pos : 0 < t - s := sub_pos.mpr hs.2
          exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hts_pos _).le
            (Real.exp_le_one_iff.mpr (by nlinarith))
        have h2 : ∫ s in Ioo 0 t, (t - s) ^ (α - 1) = t ^ α / α :=
          Real.integral_sub_rpow_Ioo hα0 ht_pos.le
        have h3 : t ^ α / α ≤ δ ^ α / α :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow ht_pos.le htδ hα0.le) hα0.le
        have h4 : K * (1 / (2 * K)) = 1 / 2 := by field_simp [hK_pos.ne']
        have h5 : δ ^ α / α = 1 / (4 * K) := by
          have := hδ_pow
          field_simp [hK_pos.ne'] at this ⊢
          linarith
        linarith [show 1 / (4 * K) ≤ 1 / (2 * K) by
          exact one_div_le_one_div_of_le (by positivity) (by linarith)]
      · have h_ii1 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)))
            volume 0 (t - δ) :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr
            (hint_exp.mono_set (Ioo_subset_Ioo_right (by linarith)))
        have h_ii2 : IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)))
            volume (t - δ) t :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : t - δ ≤ t)).mpr
            (hint_exp.mono_set (Ioo_subset_Ioo_left (by linarith)))
        have hsplit : ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)) =
            (∫ s in Ioo 0 (t - δ), (t - s) ^ (α - 1) * Real.exp (-γ * (t - s))) +
              ∫ s in Ioo (t - δ) t, (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le,
            ← intervalIntegral.integral_add_adjacent_intervals h_ii1 h_ii2,
            intervalIntegral.integral_of_le (by linarith),
            intervalIntegral.integral_of_le (by linarith : t - δ ≤ t),
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        have hpart1 : ∫ s in Ioo 0 (t - δ), (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)) ≤
            1 / (4 * K) := by
          have hint1 : IntegrableOn (fun s ↦ (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)))
              (Ioo 0 (t - δ)) := hint_exp.mono_set (Ioo_subset_Ioo_right (by linarith))
          have hint_r : IntegrableOn (fun s ↦ Real.exp (-γ * δ) * (t - s) ^ (α - 1))
              (Ioo 0 (t - δ)) :=
            ((Real.integrableOn_sub_rpow_Ioo hα0 t).mono_set
              (Ioo_subset_Ioo_right (by linarith))).const_mul _
          have h1 : ∫ s in Ioo 0 (t - δ), (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)) ≤
              ∫ s in Ioo 0 (t - δ), Real.exp (-γ * δ) * (t - s) ^ (α - 1) := by
            refine setIntegral_mono_on hint1 hint_r measurableSet_Ioo fun s hs ↦ ?_
            have hts_ge : δ < t - s := by linarith [hs.2]
            have hexp_bd : Real.exp (-γ * (t - s)) ≤ Real.exp (-γ * δ) :=
              Real.exp_le_exp.mpr (by nlinarith)
            rw [mul_comm (Real.exp (-γ * δ))]
            exact mul_le_mul_of_nonneg_left hexp_bd (Real.rpow_pos_of_pos (by linarith) _).le
          have h2 : ∫ s in Ioo 0 (t - δ), Real.exp (-γ * δ) * (t - s) ^ (α - 1) =
              Real.exp (-γ * δ) * ∫ s in Ioo 0 (t - δ), (t - s) ^ (α - 1) :=
            integral_const_mul _ _
          have h3 : ∫ s in Ioo 0 (t - δ), (t - s) ^ (α - 1) ≤
              ∫ s in Ioo 0 t, (t - s) ^ (α - 1) := by
            refine setIntegral_mono_set (Real.integrableOn_sub_rpow_Ioo hα0 t) ?_
              (Eventually.of_forall (Ioo_subset_Ioo_right (by linarith)))
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            exact (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
          have h4 : ∫ s in Ioo 0 t, (t - s) ^ (α - 1) = t ^ α / α :=
            Real.integral_sub_rpow_Ioo hα0 ht_pos.le
          have h5 : t ^ α / α ≤ T ^ α / α :=
            div_le_div_of_nonneg_right (Real.rpow_le_rpow ht_pos.le ht.2 hα0.le) hα0.le
          have h6 : Real.exp (-γ * δ) * (T ^ α / α) ≤ 1 / (4 * K) := by
            rw [le_div_iff₀ (by positivity)]
            linarith [show K * (T ^ α / α) * Real.exp (-γ * δ) ≤ 1 / 4 from hγ_tail]
          calc ∫ s in Ioo 0 (t - δ), (t - s) ^ (α - 1) * Real.exp (-γ * (t - s))
              ≤ Real.exp (-γ * δ) * ∫ s in Ioo 0 (t - δ), (t - s) ^ (α - 1) := h1.trans_eq h2
            _ ≤ Real.exp (-γ * δ) * (t ^ α / α) :=
                mul_le_mul_of_nonneg_left (h3.trans_eq h4) (Real.exp_pos _).le
            _ ≤ Real.exp (-γ * δ) * (T ^ α / α) :=
                mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
            _ ≤ 1 / (4 * K) := h6
        have hpart2 : ∫ s in Ioo (t - δ) t, (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)) ≤
            1 / (4 * K) := by
          have hint2 : IntegrableOn (fun s ↦ (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)))
              (Ioo (t - δ) t) := hint_exp.mono_set (Ioo_subset_Ioo_left (by linarith))
          have hint_r2 : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (α - 1)) (Ioo (t - δ) t) :=
            (Real.integrableOn_sub_rpow_Ioo hα0 t).mono_set (Ioo_subset_Ioo_left (by linarith))
          have h1 : ∫ s in Ioo (t - δ) t, (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)) ≤
              ∫ s in Ioo (t - δ) t, (t - s) ^ (α - 1) := by
            refine setIntegral_mono_on hint2 hint_r2 measurableSet_Ioo fun s hs ↦ ?_
            have hts_pos : 0 < t - s := sub_pos.mpr hs.2
            exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hts_pos _).le
              (Real.exp_le_one_iff.mpr (by nlinarith))
          have hcomp : ∫ s in Ioo (t - δ) t, (t - s) ^ (α - 1) =
              ∫ u in (0 : ℝ)..δ, u ^ (α - 1) := by
            rw [← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le (by linarith : t - δ ≤ t)]
            have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 1)) t
              (a := t - δ) (b := t)
            simpa using hsub
          have heval : ∫ u in (0 : ℝ)..δ, u ^ (α - 1) = δ ^ α / α := by
            rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel,
              Real.zero_rpow hα0.ne', sub_zero]
          have h5 : δ ^ α / α = 1 / (4 * K) := by
            have := hδ_pow
            field_simp [hK_pos.ne'] at this ⊢
            linarith
          exact h1.trans_eq (hcomp.trans (heval.trans h5))
        calc ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (-γ * (t - s))
            = (∫ s in Ioo 0 (t - δ), (t - s) ^ (α - 1) * Real.exp (-γ * (t - s))) +
                ∫ s in Ioo (t - δ) t, (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)) := hsplit
          _ ≤ 1 / (4 * K) + 1 / (4 * K) := add_le_add hpart1 hpart2
          _ = 1 / (2 * K) := by field_simp [hK_pos.ne']; ring
    calc K * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (-γ * (t - s))
        ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hIoo_le hK_pos.le
      _ = 1 / 2 := by field_simp [hK_pos.ne']

/-- Existence of a continuous Caputo IVP solution on any compact interval $[0, T]$ ($T > 0$) via
Bielecki-weighted Picard iteration. -/
theorem caputoIVPSol_exists_Icc {α T : ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hT : 0 < T) (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ))
    (hL_cont : ContinuousOn L (Icc 0 T))
    (hLip : ∀ t ∈ Icc 0 T, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, IsCaputoIVPSol α (Icc 0 T) f x₀ x := by
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  let M : ℝ := max 1 (lStar L T)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let K : ℝ := M / Real.Gamma α
  have hK_pos : 0 < K := div_pos hM_pos hG_pos
  let δ : ℝ := (α / (4 * K)) ^ (1 / α)
  have hδ_pos : 0 < δ := by positivity
  let A : ℝ := K * (T ^ α / α)
  have hA_pos : 0 < A := by positivity
  let γ : ℝ := max 1 (Real.log (4 * A + 1) / δ)
  have hγ_pos : 0 < γ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hγ_tail : K * (T ^ α / α) * Real.exp (-γ * δ) ≤ 1 / 4 := by
    have hlog : Real.log (4 * A + 1) ≤ γ * δ := by
      have h1 : Real.log (4 * A + 1) / δ ≤ γ := le_max_right 1 _
      exact (div_le_iff₀ hδ_pos).mp h1
    have hexp_ge : 4 * A + 1 ≤ Real.exp (γ * δ) :=
      calc 4 * A + 1 = Real.exp (Real.log (4 * A + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (γ * δ) := Real.exp_le_exp.mpr hlog
    rw [show (-γ * δ) = -(γ * δ) by ring, Real.exp_neg]
    change A * (Real.exp (γ * δ))⁻¹ ≤ 1 / 4
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  let u : ℕ → ℝ → ℝ := picardSeq α f x₀
  have hu_cont : ∀ n : ℕ, ContinuousOn (u n) (Icc 0 T) :=
    continuousOn_picardSeq hα0 hT.le hf
  have hdiff1_cont : ContinuousOn (fun t ↦ Real.exp (-γ * t) * |u 1 t - u 0 t|) (Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul ((hu_cont 1).sub (hu_cont 0)).abs
  obtain ⟨B₀, hB₀_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hdiff1_cont
  let B : ℝ := max 0 B₀
  have hB_nn : 0 ≤ B := le_max_left 0 B₀
  have hB_base : ∀ t ∈ Icc 0 T, Real.exp (-γ * t) * |u 1 t - u 0 t| ≤ B := fun t ht ↦ by
    have h := hB₀_bd t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))] at h
    exact h.trans (le_max_right 0 B₀)
  have hcontract : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      Real.exp (-γ * t) * |u (n + 1) t - u n t| ≤ (1 / 2 : ℝ) ^ n * B := by
    intro n
    induction n with
    | zero =>
        intro t ht
        simpa using hB_base t ht
    | succ n ih =>
        intro t ht
        have hstep_n : u (n + 2) t - u (n + 1) t =
            riemannLiouvilleIntegral α 0 (fun s ↦ f s (u (n + 1) s) - f s (u n s)) t := by
          have hf1 : ContinuousOn (fun s ↦ f s (u (n + 1) s)) (Icc 0 t) :=
            (hf.comp (continuousOn_id.prodMk (hu_cont (n + 1))) fun s hs ↦ ⟨hs, mem_univ _⟩).mono
              (Icc_subset_Icc_right ht.2)
          have hf0 : ContinuousOn (fun s ↦ f s (u n s)) (Icc 0 t) :=
            (hf.comp (continuousOn_id.prodMk (hu_cont n)) fun s hs ↦ ⟨hs, mem_univ _⟩).mono
              (Icc_subset_Icc_right ht.2)
          have hsub := riemannLiouvilleIntegral_sub (hf1.riemannLiouvilleIntegrable hα0)
            (hf0.riemannLiouvilleIntegrable hα0)
          change (x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (u (n + 1) s)) t) -
            (x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (u n s)) t) = _
          have hsub' : riemannLiouvilleIntegral α 0 (fun s ↦ f s (u (n + 1) s) - f s (u n s)) t =
              riemannLiouvilleIntegral α 0 (fun s ↦ f s (u (n + 1) s)) t -
                riemannLiouvilleIntegral α 0 (fun s ↦ f s (u n s)) t := hsub
          linarith
        have hker_int : IntegrableOn (fun s ↦ (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)))
            (Ioo 0 t) := by
          rcases ht.1.eq_or_lt with rfl | ht_pos
          · simp
          · refine (Real.integrableOn_sub_rpow_Ioo hα0 t).mono' ?_ ?_
            · refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioo
              have hts : t - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
              have hc1 : ContinuousWithinAt (fun v ↦ (t - v) ^ (α - 1)) (Ioo 0 t) s :=
                ((continuousAt_const.sub continuousAt_id).rpow_const (.inl hts)).continuousWithinAt
              have hc2 : ContinuousWithinAt (fun v ↦ Real.exp (-γ * (t - v))) (Ioo 0 t) s :=
                by fun_prop
              exact hc1.mul hc2
            · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              rw [Real.norm_eq_abs, abs_mul,
                abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos (Real.exp_pos _)]
              exact mul_le_of_le_one_right
                (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le
                (Real.exp_le_one_iff.mpr (by nlinarith [sub_pos.mpr hs.2]))
        have hbd_int : |u (n + 2) t - u (n + 1) t| ≤
            Real.exp (γ * t) * ((1 / 2 : ℝ) ^ n * B) *
              (K * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (-γ * (t - s))) := by
          rcases ht.1.eq_or_lt with rfl | ht_pos
          · rw [hstep_n, riemannLiouvilleIntegral_same, abs_zero]
            simp
          · have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
            have hfdiff : ContinuousOn (fun s ↦ f s (u (n + 1) s) - f s (u n s)) (Icc 0 t) :=
              ((hf.comp (continuousOn_id.prodMk (hu_cont (n + 1))) fun s hs ↦ ⟨hs, mem_univ _⟩).sub
                (hf.comp (continuousOn_id.prodMk (hu_cont n)) fun s hs ↦ ⟨hs, mem_univ _⟩)).mono
                  hsub_t
            have hint1 : IntegrableOn (fun s ↦ ‖((t - s) ^ (α - 1) / Real.Gamma α) •
                (f s (u (n + 1) s) - f s (u n s))‖) (Ioo 0 t) :=
              (riemannLiouvilleIntegrable_iff.mp
                (hfdiff.riemannLiouvilleIntegrable hα0)).norm
            have hint2 : IntegrableOn (fun s ↦
                Real.exp (γ * t) * ((1 / 2 : ℝ) ^ n * B) * K *
                  ((t - s) ^ (α - 1) * Real.exp (-γ * (t - s)))) (Ioo 0 t) :=
              hker_int.const_mul _
            rw [hstep_n, riemannLiouvilleIntegral_def, ← Real.norm_eq_abs]
            refine (norm_integral_le_integral_norm _).trans ?_
            have hmono : ∫ s in Ioo 0 t,
                  ‖((t - s) ^ (α - 1) / Real.Gamma α) •
                    (f s (u (n + 1) s) - f s (u n s))‖ ≤
                ∫ s in Ioo 0 t, Real.exp (γ * t) * ((1 / 2 : ℝ) ^ n * B) * K *
                  ((t - s) ^ (α - 1) * Real.exp (-γ * (t - s))) := by
              refine setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun s hs ↦ ?_
              have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
              rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
                abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hG_pos]
              have hLip_s : |f s (u (n + 1) s) - f s (u n s)| ≤ M * |u (n + 1) s - u n s| :=
                (hLip s hs_Icc _ _).trans (mul_le_mul_of_nonneg_right
                  ((le_lStar hT.le hL_cont hs_Icc).trans (le_max_right 1 _)) (abs_nonneg _))
              have hu_s : |u (n + 1) s - u n s| ≤ Real.exp (γ * s) * ((1 / 2 : ℝ) ^ n * B) := by
                have ihs := ih s hs_Icc
                have hpos_e : 0 < Real.exp (γ * s) := Real.exp_pos _
                calc |u (n + 1) s - u n s|
                    = Real.exp (γ * s) * (Real.exp (-γ * s) * |u (n + 1) s - u n s|) := by
                      rw [← mul_assoc, ← Real.exp_add, show γ * s + -γ * s = 0 by ring,
                        Real.exp_zero, one_mul]
                  _ ≤ Real.exp (γ * s) * ((1 / 2 : ℝ) ^ n * B) :=
                      mul_le_mul_of_nonneg_left ihs hpos_e.le
              have hexp_split : Real.exp (γ * s) = Real.exp (γ * t) * Real.exp (-γ * (t - s)) := by
                rw [← Real.exp_add]; congr 1; ring
              have hcoef_nn : 0 ≤ (t - s) ^ (α - 1) / Real.Gamma α :=
                div_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le hG_pos.le
              calc (t - s) ^ (α - 1) / Real.Gamma α * |f s (u (n + 1) s) - f s (u n s)|
                  ≤ (t - s) ^ (α - 1) / Real.Gamma α * (M * |u (n + 1) s - u n s|) :=
                    mul_le_mul_of_nonneg_left hLip_s hcoef_nn
                _ ≤ (t - s) ^ (α - 1) / Real.Gamma α *
                      (M * (Real.exp (γ * s) * ((1 / 2 : ℝ) ^ n * B))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_s hM_pos.le) hcoef_nn
                _ = Real.exp (γ * t) * ((1 / 2 : ℝ) ^ n * B) * K *
                      ((t - s) ^ (α - 1) * Real.exp (-γ * (t - s))) := by
                    rw [hexp_split]; dsimp only [K]; ring
            refine hmono.trans_eq ?_
            rw [integral_const_mul]
            ring
        have hker := bielecki_kernel_bound hα0 hT ht hM_pos rfl hγ_pos hγ_tail
        have heq_neg : Real.exp (-γ * t) * Real.exp (γ * t) = 1 := by
          rw [← Real.exp_add, show -γ * t + γ * t = 0 by ring, Real.exp_zero]
        calc Real.exp (-γ * t) * |u (n + 2) t - u (n + 1) t|
            ≤ Real.exp (-γ * t) * (Real.exp (γ * t) * ((1 / 2 : ℝ) ^ n * B) *
                (K * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (-γ * (t - s)))) :=
              mul_le_mul_of_nonneg_left hbd_int (Real.exp_pos _).le
          _ = (Real.exp (-γ * t) * Real.exp (γ * t)) * ((1 / 2 : ℝ) ^ n * B) *
                (K * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (-γ * (t - s))) := by ring
          _ = ((1 / 2 : ℝ) ^ n * B) *
                (K * ∫ s in Ioo 0 t, (t - s) ^ (α - 1) * Real.exp (-γ * (t - s))) := by
              rw [heq_neg, one_mul]
          _ ≤ ((1 / 2 : ℝ) ^ n * B) * (1 / 2) :=
              mul_le_mul_of_nonneg_left hker (by positivity)
          _ = (1 / 2 : ℝ) ^ (n + 1) * B := by rw [pow_succ]; ring
  let C_unif : ℝ := Real.exp (γ * T) * B
  have hC_nn : 0 ≤ C_unif := by positivity
  have hstep_unif : ∀ n : ℕ, ∀ t ∈ Icc 0 T, |u (n + 1) t - u n t| ≤ C_unif * (1 / 2 : ℝ) ^ n := by
    intro n t ht
    have h1 := hcontract n t ht
    have h2 : Real.exp (γ * t) ≤ Real.exp (γ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hγ_pos.le)
    calc |u (n + 1) t - u n t|
        = Real.exp (γ * t) * (Real.exp (-γ * t) * |u (n + 1) t - u n t|) := by
          rw [← mul_assoc, ← Real.exp_add, show γ * t + -γ * t = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ Real.exp (γ * T) * ((1 / 2 : ℝ) ^ n * B) :=
          mul_le_mul h2 h1 (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (Real.exp_pos _).le
      _ = C_unif * (1 / 2 : ℝ) ^ n := by ring
  have htele : ∀ d n : ℕ, ∀ t ∈ Icc 0 T,
      |u (n + d) t - u n t| ≤ 2 * C_unif * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ d) := by
    intro d
    induction d with
    | zero =>
        intro n t _
        simp
    | succ d ih =>
        intro n t ht
        have htri : |u (n + (d + 1)) t - u n t| ≤
            |u (n + d + 1) t - u (n + d) t| + |u (n + d) t - u n t| := by
          simpa [Nat.add_assoc, sub_eq_add_neg] using
            abs_sub_le (u (n + (d + 1)) t) (u (n + d) t) (u n t)
        have h1 := hstep_unif (n + d) t ht
        have h2 := ih n t ht
        calc |u (n + (d + 1)) t - u n t|
            ≤ C_unif * (1 / 2 : ℝ) ^ (n + d) +
                2 * C_unif * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ d) :=
              htri.trans (add_le_add h1 h2)
          _ = 2 * C_unif * (1 / 2 : ℝ) ^ n * (1 - (1 / 2 : ℝ) ^ (d + 1)) := by
              rw [pow_add, pow_succ]; ring
  let x : ℝ → ℝ := fun t ↦ limUnder atTop (fun n ↦ u n t)
  have hx_tendsto : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ u n t) atTop (𝓝 (x t)) := fun t ht ↦ by
    have hcauchy : CauchySeq (fun n ↦ u n t) :=
      cauchySeq_of_le_geometric (1 / 2 : ℝ) C_unif (by norm_num) fun n ↦ by
        simpa [Real.dist_eq, abs_sub_comm] using hstep_unif n t ht
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)
  have hx_err : ∀ n : ℕ, ∀ t ∈ Icc 0 T, |x t - u n t| ≤ 2 * C_unif * (1 / 2 : ℝ) ^ n := by
    intro n t ht
    have hlim : Tendsto (fun m ↦ |u m t - u n t|) atTop (𝓝 |x t - u n t|) :=
      ((hx_tendsto t ht).sub_const (u n t)).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 := htele d n t ht
    have h2 : 0 ≤ (1 / 2 : ℝ) ^ d := by positivity
    nlinarith [mul_nonneg (show 0 ≤ 2 * C_unif * (1 / 2 : ℝ) ^ n by positivity) h2]
  have hx_unif : TendstoUniformlyOn u x atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ ↦ 2 * C_unif * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * C_unif)
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    filter_upwards [eventually_ge_atTop N] with n hn t ht
    rw [Real.dist_eq]
    have h1 : |x t - u n t| ≤ 2 * C_unif * (1 / 2 : ℝ) ^ n := hx_err n t ht
    have h2 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have h3 : 2 * C_unif * (1 / 2 : ℝ) ^ N < ε := hN N le_rfl
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * C_unif by positivity)]
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    hx_unif.continuousOn (Eventually.of_forall hu_cont).frequently
  refine ⟨x, (isCaputoIVPSol_iff_volterra hα0 hα1 (isSolInterval_Icc hT) hf).mpr ⟨hx_cont, ?_⟩⟩
  intro t ht
  apply eq_of_abs_sub_nonpos
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      2 * C_unif * (1 / 2 : ℝ) ^ (n + 1) +
        K * (T ^ α / α) * (2 * C_unif * (1 / 2 : ℝ) ^ n)) atTop (𝓝 0) := by
    have htend0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
    have h1 : Tendsto (fun n : ℕ ↦ 2 * C_unif * (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
      simpa [mul_zero] using ((htend0.comp (tendsto_add_atTop_nat 1)).const_mul (2 * C_unif))
    have h2 : Tendsto (fun n : ℕ ↦ K * (T ^ α / α) * (2 * C_unif * (1 / 2 : ℝ) ^ n))
        atTop (𝓝 0) := by
      simpa [mul_zero] using ((htend0.const_mul (2 * C_unif)).const_mul (K * (T ^ α / α)))
    simpa using h1.add h2
  refine ge_of_tendsto hlim_rhs (Eventually.of_forall fun n ↦ ?_)
  have hsub_t : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hfx_cont : ContinuousOn (fun s ↦ f s (x s)) (Icc 0 t) :=
    (hf.comp (continuousOn_id.prodMk hx_cont) fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub_t
  have hfu_cont : ContinuousOn (fun s ↦ f s (u n s)) (Icc 0 t) :=
    (hf.comp (continuousOn_id.prodMk (hu_cont n)) fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub_t
  have htri : |x t - (x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s)) t)| ≤
      |x t - u (n + 1) t| +
        |u (n + 1) t - (x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s)) t)| := by
    simpa [sub_eq_add_neg] using abs_sub_le (x t) (u (n + 1) t)
      (x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s)) t)
  have hrl_err : |u (n + 1) t - (x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s)) t)| ≤
      K * (T ^ α / α) * (2 * C_unif * (1 / 2 : ℝ) ^ n) := by
    have hsub_rl := riemannLiouvilleIntegral_sub (hfu_cont.riemannLiouvilleIntegrable hα0)
      (hfx_cont.riemannLiouvilleIntegrable hα0)
    have heq_diff : u (n + 1) t - (x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s)) t) =
        riemannLiouvilleIntegral α 0 (fun s ↦ f s (u n s) - f s (x s)) t := by
      change (x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (u n s)) t) -
          (x₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s)) t) =
        riemannLiouvilleIntegral α 0 ((fun s ↦ f s (u n s)) - (fun s ↦ f s (x s))) t
      rw [hsub_rl]
      ring
    rw [heq_diff]
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [riemannLiouvilleIntegral_same, abs_zero]; positivity
    · rw [riemannLiouvilleIntegral_def, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_l : IntegrableOn (fun s ↦ ‖((t - s) ^ (α - 1) / Real.Gamma α) •
          (f s (u n s) - f s (x s))‖) (Ioo 0 t) :=
        (riemannLiouvilleIntegrable_iff.mp
          ((hfu_cont.sub hfx_cont).riemannLiouvilleIntegrable hα0)).norm
      have hint_r : IntegrableOn (fun s ↦ (K * (2 * C_unif * (1 / 2 : ℝ) ^ n)) *
          (t - s) ^ (α - 1)) (Ioo 0 t) :=
        (Real.integrableOn_sub_rpow_Ioo hα0 t).const_mul _
      have hmono : ∫ s in Ioo 0 t,
            ‖((t - s) ^ (α - 1) / Real.Gamma α) • (f s (u n s) - f s (x s))‖ ≤
          ∫ s in Ioo 0 t, (K * (2 * C_unif * (1 / 2 : ℝ) ^ n)) * (t - s) ^ (α - 1) := by
        refine setIntegral_mono_on hint_l hint_r measurableSet_Ioo fun s hs ↦ ?_
        have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _), abs_of_pos hG_pos]
        have hLip_s : |f s (u n s) - f s (x s)| ≤ M * |u n s - x s| :=
          (hLip s hs_Icc _ _).trans (mul_le_mul_of_nonneg_right
            ((le_lStar hT.le hL_cont hs_Icc).trans (le_max_right 1 _)) (abs_nonneg _))
        have herr_s : |u n s - x s| ≤ 2 * C_unif * (1 / 2 : ℝ) ^ n := by
          rw [abs_sub_comm]; exact hx_err n s hs_Icc
        calc (t - s) ^ (α - 1) / Real.Gamma α * |f s (u n s) - f s (x s)|
            ≤ (t - s) ^ (α - 1) / Real.Gamma α * (M * (2 * C_unif * (1 / 2 : ℝ) ^ n)) :=
              mul_le_mul_of_nonneg_left
                (hLip_s.trans (mul_le_mul_of_nonneg_left herr_s hM_pos.le))
                (div_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).le hG_pos.le)
          _ = K * (2 * C_unif * (1 / 2 : ℝ) ^ n) * (t - s) ^ (α - 1) := by
              dsimp only [K]; ring
      have heval : ∫ s in Ioo 0 t, (K * (2 * C_unif * (1 / 2 : ℝ) ^ n)) * (t - s) ^ (α - 1) =
          K * (t ^ α / α) * (2 * C_unif * (1 / 2 : ℝ) ^ n) := by
        rw [integral_const_mul, Real.integral_sub_rpow_Ioo hα0 ht_pos.le]
        ring
      have hpow_le : t ^ α / α ≤ T ^ α / α :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow ht_pos.le ht.2 hα0.le) hα0.le
      calc ∫ s in Ioo 0 t, _
          ≤ K * (t ^ α / α) * (2 * C_unif * (1 / 2 : ℝ) ^ n) := hmono.trans_eq heval
        _ ≤ K * (T ^ α / α) * (2 * C_unif * (1 / 2 : ℝ) ^ n) := by
            gcongr
  exact htri.trans (add_le_add (hx_err (n + 1) t ht) hrl_err)

/-- Global existence of a continuous Caputo IVP solution on any admissible interval $J = [0, T]$
($T > 0$) or $J = [0, \infty)$. -/
theorem caputoIVPSol_exists {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, IsCaputoIVPSol α J f x₀ x := by
  classical
  rw [isSolInterval_def] at hJ
  rcases hJ with ⟨T, hT, rfl⟩ | rfl
  · exact caputoIVPSol_exists_Icc hα0 hα1 hT hf hL_cont hLip x₀
  · have hloc : ∀ b : ℝ, 0 < b → ∃ x : ℝ → ℝ, IsCaputoIVPSol α (Icc 0 b) f x₀ x := by
      intro b hb
      have hsub : Icc 0 b ⊆ Ici 0 := fun _ hs ↦ hs.1
      exact caputoIVPSol_exists_Icc hα0 hα1 hb (hf.mono (prod_mono hsub Subset.rfl))
        (hL_cont.mono hsub) (fun s hs u v ↦ hLip s (hsub hs) u v) x₀
    let x : ℝ → ℝ := fun t ↦
      if t < 0 then 0 else Classical.choose (hloc (max 1 (t + 1)) (by positivity)) t
    have hx_agree : ∀ b : ℝ, (hb : 0 < b) →
        EqOn x (Classical.choose (hloc b hb)) (Icc 0 b) := by
      intro b hb t ht
      have hnot : ¬ t < 0 := not_lt.mpr ht.1
      dsimp only [x]
      simp only [hnot, ↓reduceIte]
      let b' : ℝ := max b (max 1 (t + 1))
      have hb' : 0 < b' := lt_of_lt_of_le hb (le_max_left _ _)
      have hsol' := Classical.choose_spec (hloc b' hb')
      have hsol_t := Classical.choose_spec (hloc (max 1 (t + 1)) (by positivity))
      have hsol_b := Classical.choose_spec (hloc b hb)
      have hsub1 : Icc 0 (max 1 (t + 1)) ⊆ Icc 0 b' := Icc_subset_Icc_right (le_max_right _ _)
      have hsub2 : Icc 0 b ⊆ Icc 0 b' := Icc_subset_Icc_right (le_max_left _ _)
      have hsub1_Ici : Icc 0 (max 1 (t + 1)) ⊆ Ici 0 := fun _ hs ↦ hs.1
      have hsub2_Ici : Icc 0 b ⊆ Ici 0 := fun _ hs ↦ hs.1
      have heq1 := caputoIVPSol_unique_Icc hα0 hα1 (by positivity)
        (hf.mono (prod_mono hsub1_Ici Subset.rfl)) (hL_cont.mono hsub1_Ici)
        (fun s hs u v ↦ hLip s (hsub1_Ici hs) u v) (hsol'.mono hsub1) hsol_t
      have heq2 := caputoIVPSol_unique_Icc hα0 hα1 hb
        (hf.mono (prod_mono hsub2_Ici Subset.rfl)) (hL_cont.mono hsub2_Ici)
        (fun s hs u v ↦ hLip s (hsub2_Ici hs) u v) (hsol'.mono hsub2) hsol_b
      have ht_le : t ≤ max 1 (t + 1) :=
        (le_add_of_nonneg_right zero_le_one).trans (le_max_right 1 (t + 1))
      rw [← heq1 ⟨ht.1, ht_le⟩, heq2 ht]
    have hx_cont : ContinuousOn x (Ici 0) := by
      intro t ht
      have hagree := hx_agree (t + 1) (by linarith [mem_Ici.mp ht])
      have hsol := Classical.choose_spec (hloc (t + 1) (by linarith [mem_Ici.mp ht]))
      have hcw : ContinuousWithinAt x (Icc 0 (t + 1)) t :=
        (hsol.continuousOn.congr hagree) t ⟨ht, by linarith⟩
      have hnhds : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t := by
        refine mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (lt_add_one t), ?_⟩
        intro s hs
        exact ⟨hs.2, hs.1.le⟩
      exact hcw.mono_left (nhdsWithin_le_iff.mpr hnhds)
    refine ⟨x, (isCaputoIVPSol_iff_volterra hα0 hα1 isSolInterval_Ici hf).mpr ⟨hx_cont, ?_⟩⟩
    intro t ht
    have hb : 0 < t + 1 := by linarith [mem_Ici.mp ht]
    have hagree := hx_agree (t + 1) hb
    have hsol := Classical.choose_spec (hloc (t + 1) hb)
    have hsub : Icc 0 (t + 1) ⊆ Ici 0 := fun _ hs ↦ hs.1
    have hvolt := ((isCaputoIVPSol_iff_volterra hα0 hα1 (isSolInterval_Icc hb)
      (hf.mono (prod_mono hsub Subset.rfl))).mp hsol).2 t ⟨ht, by linarith⟩
    have hcongr : riemannLiouvilleIntegral α 0 (fun s ↦ f s (x s)) t =
        riemannLiouvilleIntegral α 0 (fun s ↦ f s (Classical.choose (hloc (t + 1) hb) s)) t :=
      riemannLiouvilleIntegral_congr fun s hs ↦ by
        rw [hagree ⟨hs.1.le, hs.2.le.trans (by linarith)⟩]
    rw [hagree ⟨ht, by linarith⟩, hvolt, hcongr]

/-! ### Non-Intersection and Strict Order Preservation -/

/-- Strict order preservation between solutions: if $x_{10} < x_{20}$, then $x_1(t) < x_2(t)$
for all $t \in J$. -/
theorem caputoIVPSol_lt_of_lt {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    {x₁₀ x₂₀ : ℝ} {x₁ x₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    (hx₁ : IsCaputoIVPSol α J f x₁₀ x₁) (hx₂ : IsCaputoIVPSol α J f x₂₀ x₂)
    (hlt : x₁₀ < x₂₀) :
    ∀ t ∈ J, x₁ t < x₂ t := by
  intro t ht
  by_contra hle
  push Not at hle
  have ht0 : 0 ≤ t := hJ.nonneg_of_mem ht
  have hsub_t : Icc 0 t ⊆ J := hJ.Icc_subset_of_mem ht
  let u : ℝ → ℝ := fun s ↦ x₂ s - x₁ s
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    (hx₂.continuousOn.sub hx₁.continuousOn).mono hsub_t
  let S : Set ℝ := Icc 0 t ∩ u ⁻¹' Iic 0
  have hS_closed : IsClosed S :=
    hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨t, ⟨ht0, le_rfl⟩, sub_nonpos.mpr hle⟩
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  let tStar : ℝ := sInf S
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htStar_pos : 0 < tStar := by
    refine lt_of_le_of_ne htStar_mem.1.1 fun h0 ↦ ?_
    have h0_mem : (0 : ℝ) ∈ S := h0 ▸ htStar_mem
    have hu0 : u 0 ≤ 0 := h0_mem.2
    have : u 0 = x₂₀ - x₁₀ := by simp [u, hx₁.eval_zero, hx₂.eval_zero]
    linarith
  have hsub_star : Icc 0 tStar ⊆ J := (Icc_subset_Icc_right htStar_mem.1.2).trans hsub_t
  have hu_star_cont : ContinuousOn u (Icc 0 tStar) :=
    hu_cont.mono (Icc_subset_Icc_right htStar_mem.1.2)
  have hu_nn : ∀ s ∈ Icc 0 tStar, 0 ≤ u s := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | hs_lt
    · by_contra hneg
      push Not at hneg
      obtain ⟨δ, hδ_pos, hδ_bd⟩ := Metric.continuousWithinAt_iff.mp
        (hu_star_cont tStar ⟨htStar_pos.le, le_rfl⟩) (-u tStar) (neg_pos.mpr hneg)
      let r : ℝ := max 0 (tStar - min (tStar / 2) (δ / 2))
      have hr_lt : r < tStar := by
        refine max_lt htStar_pos ?_
        have h1 : 0 < min (tStar / 2) (δ / 2) := lt_min (by positivity) (by positivity)
        linarith
      have hr_Icc : r ∈ Icc 0 tStar := ⟨le_max_left _ _, hr_lt.le⟩
      have hr_dist : dist r tStar < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]
        have h1 : tStar - min (tStar / 2) (δ / 2) ≤ r := le_max_right _ _
        linarith [min_le_right (tStar / 2) (δ / 2)]
      have h_neg_r : u r < 0 := by
        have hdist := hδ_bd hr_Icc hr_dist
        rw [Real.dist_eq] at hdist
        linarith [le_abs_self (u r - u tStar)]
      have hr_not : r ∉ S := fun hrS ↦ (not_le_of_gt hr_lt) (csInf_le hS_bdd hrS)
      exact hr_not ⟨⟨hr_Icc.1, hr_lt.le.trans htStar_mem.1.2⟩, h_neg_r.le⟩
    · have hs_not : s ∉ S := fun hsS ↦ (not_le_of_gt hs_lt) (csInf_le hS_bdd hsS)
      have hs_Icc : s ∈ Icc 0 t := ⟨hs.1, hs_lt.le.trans htStar_mem.1.2⟩
      have hnot_le : ¬ u s ≤ 0 := fun hle' ↦ hs_not ⟨hs_Icc, hle'⟩
      linarith
  let c : ℝ := -lStar L tStar
  let g : ℝ → ℝ := fun s ↦ (f s (x₂ s) - f s (x₁ s)) - c * u s
  have hg_cont : ContinuousOn g (Icc 0 tStar) := by
    have hf1 : ContinuousOn (fun s ↦ f s (x₂ s)) (Icc 0 tStar) :=
      (hf.comp (continuousOn_id.prodMk hx₂.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩).mono
        hsub_star
    have hf2 : ContinuousOn (fun s ↦ f s (x₁ s)) (Icc 0 tStar) :=
      (hf.comp (continuousOn_id.prodMk hx₁.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩).mono
        hsub_star
    exact (hf1.sub hf2).sub (continuousOn_const.mul hu_star_cont)
  have hvolt₁ := (isCaputoIVPSol_iff_volterra hα0 hα1 (isSolInterval_Icc htStar_pos)
    (hf.mono (prod_mono hsub_star Subset.rfl))).mp (hx₁.mono hsub_star)
  have hvolt₂ := (isCaputoIVPSol_iff_volterra hα0 hα1 (isSolInterval_Icc htStar_pos)
    (hf.mono (prod_mono hsub_star Subset.rfl))).mp (hx₂.mono hsub_star)
  have heq : ∀ s ∈ Icc 0 tStar, u s = (x₂₀ - x₁₀) + c * riemannLiouvilleIntegral α 0 u s +
      riemannLiouvilleIntegral α 0 g s := by
    intro s hs
    have hsub_s : Icc 0 s ⊆ Icc 0 tStar := Icc_subset_Icc_right hs.2
    have hf1_s : ContinuousOn (fun r ↦ f r (x₂ r)) (Icc 0 s) :=
      (hf.comp (continuousOn_id.prodMk hx₂.continuousOn) fun r hr ↦ ⟨hr, mem_univ _⟩).mono
        (hsub_s.trans hsub_star)
    have hf2_s : ContinuousOn (fun r ↦ f r (x₁ r)) (Icc 0 s) :=
      (hf.comp (continuousOn_id.prodMk hx₁.continuousOn) fun r hr ↦ ⟨hr, mem_univ _⟩).mono
        (hsub_s.trans hsub_star)
    have hu_s : ContinuousOn u (Icc 0 s) := hu_star_cont.mono hsub_s
    have hadd := riemannLiouvilleIntegral_add
      ((hu_s.const_smul c).riemannLiouvilleIntegrable hα0)
      ((hg_cont.mono hsub_s).riemannLiouvilleIntegrable hα0)
    have hsmul := riemannLiouvilleIntegral_const_smul α 0 c u s
    have hsub := riemannLiouvilleIntegral_sub (hf1_s.riemannLiouvilleIntegrable hα0)
      (hf2_s.riemannLiouvilleIntegrable hα0)
    have hcongr : riemannLiouvilleIntegral α 0 (c • u + g) s =
        riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₂ r) - f r (x₁ r)) s :=
      riemannLiouvilleIntegral_congr fun r _ ↦ by
        simp [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsub' : riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₂ r) - f r (x₁ r)) s =
        riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₂ r)) s -
          riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₁ r)) s := hsub
    dsimp only [u]
    rw [hvolt₂.2 s hs, hvolt₁.2 s hs]
    simp only [smul_eq_mul] at hsmul
    have hsum : riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₂ r)) s -
        riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₁ r)) s =
        c * riemannLiouvilleIntegral α 0 u s + riemannLiouvilleIntegral α 0 g s := by
      rw [← hsub', ← hcongr, hadd, hsmul]
    change x₂₀ + riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₂ r)) s -
        (x₁₀ + riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₁ r)) s) =
      x₂₀ - x₁₀ + c * riemannLiouvilleIntegral α 0 u s + riemannLiouvilleIntegral α 0 g s
    linarith [hsum]
  have hg_nn : ∀ s ∈ Icc 0 tStar, 0 ≤ g s := fun s hs ↦ by
    have hLip_s : |f s (x₂ s) - f s (x₁ s)| ≤ (-c) * u s := by
      have h1 := hLip s (hsub_star hs) (x₂ s) (x₁ s)
      rw [show x₂ s - x₁ s = u s from rfl, abs_of_nonneg (hu_nn s hs)] at h1
      have h2 : L s ≤ lStar L tStar :=
        le_lStar htStar_pos.le (hL_cont.mono hsub_star) hs
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [h2]) (hu_nn s hs))
    dsimp only [g]
    linarith [(abs_le.mp hLip_s).1]
  have hlower := volterra_linear_ge_homogeneous hα0 hα1 htStar_pos.le hu_star_cont hg_cont heq hg_nn
    tStar ⟨htStar_pos.le, le_rfl⟩
  have hpos_rhs : 0 < (x₂₀ - x₁₀) * Real.mittagLefflerOne α (c * tStar ^ α) :=
    mul_pos (sub_pos.mpr hlt) (mittagLefflerOne_pos_of_le_one hα0 hα1 _)
  have hu_star_le : u tStar ≤ 0 := htStar_mem.2
  linarith

/-- Non-intersection of solutions with distinct initial conditions: if $x_{10} \neq x_{20}$,
then $x_1(t) \neq x_2(t)$ for all $t \in J$. -/
theorem caputoIVPSol_ne_of_ne {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    {x₁₀ x₂₀ : ℝ} {x₁ x₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    (hx₁ : IsCaputoIVPSol α J f x₁₀ x₁) (hx₂ : IsCaputoIVPSol α J f x₂₀ x₂)
    (hne : x₁₀ ≠ x₂₀) :
    ∀ t ∈ J, x₁ t ≠ x₂ t := by
  intro t ht
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (caputoIVPSol_lt_of_lt hα0 hα1 hJ hf hL_cont hLip hx₁ hx₂ hlt t ht).ne
  · exact (caputoIVPSol_lt_of_lt hα0 hα1 hJ hf hL_cont hLip hx₂ hx₁ hgt t ht).ne'

/-- Combined fundamental theorem for scalar Caputo initial value problems of order
$\alpha \in (0, 1]$ on $J = [0, T]$ or $J = [0, \infty)$: existence and uniqueness on $J$ for both
initial values, non-intersection of distinct trajectories, and strict order preservation. -/
theorem thm_fundamental {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    {x₁₀ x₂₀ : ℝ} (hne : x₁₀ ≠ x₂₀) :
    ((∃ x₁ : ℝ → ℝ, IsCaputoIVPSol α J f x₁₀ x₁) ∧
      (∀ x₁ y₁ : ℝ → ℝ, IsCaputoIVPSol α J f x₁₀ x₁ → IsCaputoIVPSol α J f x₁₀ y₁ →
        EqOn x₁ y₁ J)) ∧
    ((∃ x₂ : ℝ → ℝ, IsCaputoIVPSol α J f x₂₀ x₂) ∧
      (∀ x₂ y₂ : ℝ → ℝ, IsCaputoIVPSol α J f x₂₀ x₂ → IsCaputoIVPSol α J f x₂₀ y₂ →
        EqOn x₂ y₂ J)) ∧
    (∀ x₁ x₂ : ℝ → ℝ, IsCaputoIVPSol α J f x₁₀ x₁ → IsCaputoIVPSol α J f x₂₀ x₂ →
      (∀ t ∈ J, x₁ t ≠ x₂ t) ∧ (x₁₀ < x₂₀ → ∀ t ∈ J, x₁ t < x₂ t)) := by
  refine ⟨⟨caputoIVPSol_exists hα0 hα1 hJ hf hL_cont hLip x₁₀,
      fun x₁ y₁ hx₁ hy₁ ↦ caputoIVPSol_unique hα0 hα1 hJ hf hL_cont hLip hx₁ hy₁⟩,
    ⟨caputoIVPSol_exists hα0 hα1 hJ hf hL_cont hLip x₂₀,
      fun x₂ y₂ hx₂ hy₂ ↦ caputoIVPSol_unique hα0 hα1 hJ hf hL_cont hLip hx₂ hy₂⟩,
    fun x₁ x₂ hx₁ hx₂ ↦
      ⟨caputoIVPSol_ne_of_ne hα0 hα1 hJ hf hL_cont hLip hx₁ hx₂ hne,
        fun hlt ↦ caputoIVPSol_lt_of_lt hα0 hα1 hJ hf hL_cont hLip hx₁ hx₂ hlt⟩⟩

end Papers.arxiv_2110_13147

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Kirane, Ahmad Z. Fino, Sebti
   Kerbal, "Nonexistence of global positive solutions for p-Laplacian equations with non-linear
   memory", arXiv:2110.00729, https://arxiv.org/abs/2110.00729. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00729.CriticalMemory

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2110_00729.CapacityEstimates
import Papers.arxiv_2110_00729.CriticalMemoryShell
import Papers.arxiv_2110_00729.Preliminaries
import Papers.arxiv_2110_00729.SpatialCapacityDensity
import Papers.arxiv_2110_00729.TestCutoffs
import Papers.arxiv_2110_00729.WeakSolution

/-!
# Subcritical and Critical-$q_c$ Global Nonexistence

This module proves global nonexistence of nontrivial Carathéodory weak solutions (and hence weak
solutions of (1.1)) in the remaining regimes of Theorem 1.1 (`\label{theo2}`) and Remark 1.3
(`\label{condition2}`) from Kirane–Fino–Kerbal (`arXiv:2110.00729v1`) under standard Lean axioms:

1. The subcritical and super-dimensional regime (`caratheodoryWeakSolution_ae_zero_of_subcritical`):
   either $p \ge d / (1 - \gamma)$ (all $q > \max\{1, p - 1\}$), or $p < d / (1 - \gamma)$ and
   $q < \max\{(p - 1) / \gamma, q_c(d, p, \gamma)\}$.
2. The critical-$q_c$ regime (`caratheodoryWeakSolution_ae_zero_of_criticalQc`):
   $p < d / (1 - \gamma)$ and $(p - 1) / \gamma < q = q_c(d, p, \gamma)$.

## Main declarations

* `Papers.arxiv_2110_00729.caratheodoryWeakSolution_ae_zero_of_subcritical`
* `Papers.arxiv_2110_00729.caratheodoryWeakSolution_ae_zero_of_criticalQc`

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`):
  Theorem 1.1 (`\label{theo2}`, `\label{C0}`), Remark 1.3 (`\label{condition2}`),
  Section 3 (`main.tex:554–629`, `\label{2000}`, `\label{newweaksolution5}`, `\label{2001}`,
  `\label{conditioninfini}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00729

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

section SubcriticalAndCriticalQc

private lemma tendsto_const_add_nat_atTop (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c + (n : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge (b - c)
  exact ⟨N, fun n hn ↦ by linarith [show (N : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hn]⟩

private lemma paperTildePhi_le_one_of_nonneg_time {d : ℕ} {B T k η : ℝ}
    (hT : 0 < T) (hk : 0 ≤ k) (hη : 0 ≤ η)
    {z : ℝ × EuclideanSpace ℝ (Fin d)} (hz : 0 ≤ z.1) :
    paperTildePhi B T k η z ≤ 1 := by
  rw [paperTildePhi_apply]
  have h1 : paperSpatialProfile B z.2 ^ k ≤ 1 :=
    Real.rpow_le_one (paperSpatialProfile_nonneg B z.2) (paperSpatialProfile_le_one B z.2) hk
  have h2 : timeCutoffPower T η z.1 ≤ 1 := timeCutoffPower_le_one hT hη hz
  exact (mul_le_mul_of_nonneg_right h1 (timeCutoffPower_nonneg T η z.1)).trans
    (by simpa only [one_mul] using h2)

private lemma paperTildePhi_nonneg {d : ℕ} (B T k η : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    0 ≤ paperTildePhi B T k η z := by
  rw [paperTildePhi_apply]
  exact mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) k)
    (timeCutoffPower_nonneg T η z.1)

/-- **Subcritical and super-dimensional nonexistence**: for $d \ge 1$, $p > 1$,
$q > \max\{1, p - 1\}$, $0 < \gamma < 1$, $c_3 > 0$, and either
($p < d / (1 - \gamma)$ and $q < \max\{(p - 1)/\gamma, q_c(d, p, \gamma)\}$) or
$d / (1 - \gamma) \le p$, any global Carathéodory weak solution for a flux satisfying (1.10)
vanishes almost everywhere on $(0, \infty) \times \mathbb{R}^d$. -/
theorem caratheodoryWeakSolution_ae_zero_of_subcritical {d : ℕ} {p q γ c₃ : ℝ}
    (hd : 1 ≤ d) (hp : 1 < p) (hq : max 1 (p - 1) < q) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc₃ : 0 < c₃)
    (hsub :
      (p < (d : ℝ) / (1 - γ) ∧ q < max ((p - 1) / γ) (criticalExponentQc d p γ)) ∨
        (d : ℝ) / (1 - γ) ≤ p)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hAc : IsCaratheodoryFlux d A) (hAp : IsFluxPowerCoercive d p c₃ A)
    (hu : IsGlobalCaratheodoryWeakSolution d p q γ A u₀ u) :
    u =ᵐ[volume.restrict (Set.Ioi 0 ×ˢ Set.univ)] 0 := by
  set δ := 1 - γ
  have hδ0 : 0 < δ := sub_pos.mpr hγ1
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have h1δ : 1 - δ = γ := by dsimp [δ]; ring
  have hsub' :
      (p < (d : ℝ) / δ ∧ q < max ((p - 1) / (1 - δ)) (criticalExponentQc d p (1 - δ))) ∨
        (d : ℝ) / δ ≤ p := by
    simpa [δ, h1δ] using hsub
  obtain ⟨θ, hθ0, hexp1, hexp2⟩ :=
    exists_theta_pos_scalingExp_neg_of_subcritical hd hδ0 hδ1 hp hq hsub'
  obtain ⟨k, η, C, hk2, hη, hC, hbd⟩ :=
    capacity_subcritical_bound (d := d) hp hq hγ0 hγ1 hc₃
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 1 < q := lt_of_le_of_lt (le_max_left 1 (p - 1)) hq
  have hqp : p - 1 < q := lt_of_le_of_lt (le_max_right 1 (p - 1)) hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq_sub1 : 0 < q - 1 := sub_pos.mpr hq1
  have hqp_pos : 0 < q - p + 1 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hη_pos : 0 < η := by linarith
  have he3_lt1 : 2 * (p - 1) / (p * q) < 1 := by
    rw [div_lt_one (mul_pos hp0 hq0)]
    rcases le_or_gt 2 p with hp2 | hp2 <;> nlinarith
  have he3_den : 0 < 1 - 2 * (p - 1) / (p * q) := sub_pos.mpr he3_lt1
  let e₁ : ℝ := scalingExp1 d q δ θ
  let e₂ : ℝ := scalingExp2 d p q δ θ
  let e₃ : ℝ := (((q - 1) / q) * e₁ * ((p - 1) / p) +
    ((q - p + 1) / q) * e₂ * (1 / p)) / (1 - 2 * (p - 1) / (p * q))
  have he₃_neg : e₃ < 0 := by
    have hnum : ((q - 1) / q) * e₁ * ((p - 1) / p) + ((q - p + 1) / q) * e₂ * (1 / p) < 0 := by
      have ht1 : ((q - 1) / q) * e₁ * ((p - 1) / p) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos hq_sub1 hq0) hexp1)
          (div_pos hp1 hp0)
      have ht2 : ((q - p + 1) / q) * e₂ * (1 / p) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (div_pos hqp_pos hq0) hexp2)
          (one_div_pos.mpr hp0)
      linarith
    exact div_neg_of_neg_of_pos hnum he3_den
  have hu_nn_global : ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ), 0 ≤ u z :=
    ae_nonneg_iUnion_of_global fun T hT ↦ (hu T hT).2.2.2.2.1
  have hu_int_loc : ∀ {T₀ B₀ : ℝ}, 0 < T₀ → 0 < B₀ →
      IntegrableOn (fun z ↦ u z ^ q) (Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀) volume := by
    intro T₀ B₀ hT₀ hB₀
    exact (integrableOn_rpow_of_memLocalSpaceTimeLp (B := B₀) hq0 le_rfl (hu T₀ hT₀).2.1
      (hu T₀ hT₀).2.2.2.2.1).mono_set
      (Set.prod_mono Set.Subset.rfl (Metric.ball_subset_ball (by linarith)))
  refine ae_zero_of_forall_box_integral_zero hq0 hu_int_loc hu_nn_global fun {T₀ B₀} hT₀ hB₀ ↦ ?_
  let c_base : ℝ := max (max 1 (2 * T₀)) (B₀ ^ (1 / θ))
  let T_seq : ℕ → ℝ := fun n ↦ c_base + (n : ℝ)
  have hT_tend : Tendsto T_seq atTop atTop := tendsto_const_add_nat_atTop c_base
  have hbound_n : ∀ n : ℕ, (1 / 2 : ℝ) ^ η * ∫ z in Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀, u z ^ q ≤
      C * (T_seq n ^ e₁ + T_seq n ^ e₂ + T_seq n ^ e₃) := by
    intro n
    set Tn := T_seq n
    have hTn_2T0 : 2 * T₀ ≤ Tn := by
      have h1 : 2 * T₀ ≤ c_base := (le_max_right 1 (2 * T₀)).trans (le_max_left _ _)
      have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      dsimp [Tn, T_seq]; linarith
    have hTn_pos : 0 < Tn := by linarith
    have hB0_le : B₀ ≤ Tn ^ θ := by
      have h1 : B₀ ^ (1 / θ) ≤ Tn := by
        have hcb : B₀ ^ (1 / θ) ≤ c_base := le_max_right _ _
        have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        dsimp [Tn, T_seq]; linarith
      calc B₀ = (B₀ ^ (1 / θ)) ^ θ := by
            rw [← Real.rpow_mul hB₀.le, one_div_mul_cancel hθ0.ne', Real.rpow_one]
        _ ≤ Tn ^ θ := Real.rpow_le_rpow (Real.rpow_nonneg hB₀.le _) h1 hθ0.le
    have hBn_pos : 0 < Tn ^ θ := Real.rpow_pos_of_pos hTn_pos θ
    have hbox := box_rpow_le_localizedCylinder_tildePhi hT₀ hB₀ hTn_2T0 hB0_le hq0 hk_pos hη_pos
      (hu Tn hTn_pos).2.1 (hu Tn hTn_pos).2.2.2.2.1
    have hcap := hbd hBn_pos hTn_pos hAc hAp (hu Tn hTn_pos)
    have hS1 : capacityFactorOne d q (1 - γ) (Tn ^ θ) Tn = Tn ^ (((q - 1) / q) * e₁) := by
      dsimp only [e₁]; exact capacityFactorOne_rpow d hq1 δ θ hTn_pos
    have hS2 : capacityFactorTwo d p q (1 - γ) (Tn ^ θ) Tn = Tn ^ (((q - p + 1) / q) * e₂) := by
      dsimp only [e₂]; exact capacityFactorTwo_rpow d hqp δ θ hTn_pos hq0.ne'
    have hterm1 : capacityFactorOne d q (1 - γ) (Tn ^ θ) Tn ^ (q / (q - 1)) = Tn ^ e₁ := by
      rw [hS1, ← Real.rpow_mul hTn_pos.le,
        show ((q - 1) / q * e₁) * (q / (q - 1)) = e₁ by field_simp [hq0.ne', hq_sub1.ne']]
    have hterm2 : capacityFactorTwo d p q (1 - γ) (Tn ^ θ) Tn ^ (q / (q - p + 1)) = Tn ^ e₂ := by
      rw [hS2, ← Real.rpow_mul hTn_pos.le,
        show ((q - p + 1) / q * e₂) * (q / (q - p + 1)) = e₂ by field_simp [hq0.ne', hqp_pos.ne']]
    have hterm3 : (capacityFactorOne d q (1 - γ) (Tn ^ θ) Tn ^ ((p - 1) / p) *
          capacityFactorTwo d p q (1 - γ) (Tn ^ θ) Tn ^ (1 / p)) ^
          (1 / (1 - 2 * (p - 1) / (p * q))) = Tn ^ e₃ := by
      rw [hS1, hS2, ← Real.rpow_mul hTn_pos.le, ← Real.rpow_mul hTn_pos.le,
        ← Real.rpow_add hTn_pos, ← Real.rpow_mul hTn_pos.le]
      congr 1
      dsimp only [e₃]
      ring
    rw [hterm1, hterm2, hterm3] at hcap
    exact hbox.trans hcap
  have ht1 : Tendsto (fun n : ℕ ↦ T_seq n ^ e₁) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_neg] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -e₁)).comp hT_tend)
  have ht2 : Tendsto (fun n : ℕ ↦ T_seq n ^ e₂) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_neg] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -e₂)).comp hT_tend)
  have ht3 : Tendsto (fun n : ℕ ↦ T_seq n ^ e₃) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_neg] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -e₃)).comp hT_tend)
  have hrhs_tend : Tendsto (fun n : ℕ ↦ C * (T_seq n ^ e₁ + T_seq n ^ e₂ + T_seq n ^ e₃))
      atTop (𝓝 0) := by
    simpa [add_zero, mul_zero] using tendsto_const_nhds.mul ((ht1.add ht2).add ht3)
  have hlhs_le : (1 / 2 : ℝ) ^ η * ∫ z in Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀, u z ^ q ≤ 0 :=
    ge_of_tendsto hrhs_tend (Eventually.of_forall hbound_n)
  have hbox_nn : 0 ≤ ∫ z in Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀, u z ^ q := by
    refine integral_nonneg_of_ae ?_
    have hsub : Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀ ⊆
        (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
      Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _)
    have hu_nn_box : ∀ᵐ z ∂volume.restrict (Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀), 0 ≤ u z :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hu_nn_global
    filter_upwards [hu_nn_box] with z huz
    exact Real.rpow_nonneg huz q
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ η := Real.rpow_pos_of_pos (by norm_num) η
  have hlhs_eq : (1 / 2 : ℝ) ^ η * ∫ z in Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀, u z ^ q = 0 :=
    le_antisymm hlhs_le (mul_nonneg hhalf_pos.le hbox_nn)
  exact (mul_eq_zero.mp hlhs_eq).resolve_left hhalf_pos.ne'

private lemma integrableOn_criticalQc_global {d : ℕ} {p q γ c₃ : ℝ}
    (hd : 1 ≤ d) (hp : 1 < p) (hq : max 1 (p - 1) < q) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc₃ : 0 < c₃) (hp_lt : p < (d : ℝ) / (1 - γ)) (hq_div : (p - 1) / γ < q)
    (hq_eq : q = criticalExponentQc d p γ)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hAc : IsCaratheodoryFlux d A) (hAp : IsFluxPowerCoercive d p c₃ A)
    (hu : IsGlobalCaratheodoryWeakSolution d p q γ A u₀ u) :
    IntegrableOn (fun z ↦ u z ^ q) (Set.Ioi 0 ×ˢ Set.univ) volume := by
  set δ := 1 - γ
  have hδ0 : 0 < δ := sub_pos.mpr hγ1
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have h1δ : 1 - δ = γ := by dsimp [δ]; ring
  have hq1 : 1 < q := lt_of_le_of_lt (le_max_left 1 (p - 1)) hq
  have hqp : p - 1 < q := lt_of_le_of_lt (le_max_right 1 (p - 1)) hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hqc1 : 1 < criticalExponentQc d p (1 - δ) := by simpa [h1δ, ← hq_eq] using hq1
  have hqc_div : (p - 1) / (1 - δ) < criticalExponentQc d p (1 - δ) := by
    simpa [h1δ, ← hq_eq] using hq_div
  obtain ⟨_, hθ0, hse1, hse2⟩ := scalingExp_eq_zero_at_criticalExponentQc hd hδ0 hδ1 hp
    (by simpa [δ] using hp_lt) hqc1 hqc_div
  let θ₀ : ℝ := criticalTheta0 d p δ
  have hse1' : scalingExp1 d q δ θ₀ = 0 := by simpa [hq_eq, h1δ, θ₀] using hse1
  have hse2' : scalingExp2 d p q δ θ₀ = 0 := by simpa [hq_eq, h1δ, θ₀] using hse2
  obtain ⟨k, η, C, hk2, hη, hC, hbd⟩ :=
    capacity_subcritical_bound (d := d) hp hq hγ0 hγ1 hc₃
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hη_pos : 0 < η := by linarith
  have hu_nn_global : ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ), 0 ≤ u z :=
    ae_nonneg_iUnion_of_global fun T hT ↦ (hu T hT).2.2.2.2.1
  let a : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let b : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ θ₀
  have ha_mono : Monotone a := fun _ _ h ↦ by dsimp only [a]; gcongr
  have hb_mono : Monotone b := fun _ _ h ↦
    Real.rpow_le_rpow (by positivity) (by gcongr) hθ0.le
  have hb_tend : Tendsto b atTop atTop :=
    (tendsto_rpow_atTop hθ0).comp (by
      simpa only [add_comm] using tendsto_const_add_nat_atTop 1)
  have hunion : (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) =
      ⋃ n : ℕ, Set.Ioo 0 (a n) ×ˢ Metric.ball 0 (b n) := by
    ext ⟨t, x⟩
    simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true, Set.mem_iUnion, Set.mem_Ioo,
      Metric.mem_ball, dist_zero_right]
    constructor
    · intro ht0
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt t
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_atTop.mp hb_tend (‖x‖ + 1))
      refine ⟨max N₁ N₂, ⟨ht0, ?_⟩, ?_⟩
      · have hle : (N₁ : ℝ) ≤ (max N₁ N₂ : ℕ) := by exact_mod_cast le_max_left N₁ N₂
        dsimp only [a]; linarith
      · exact lt_of_lt_of_le (by linarith : ‖x‖ < ‖x‖ + 1) (hN₂ _ (le_max_right N₁ N₂))
    · rintro ⟨_, ⟨ht0, _⟩, _⟩
      exact ht0
  rw [hunion]
  let M : ℝ := (3 * C) / (1 / 2 : ℝ) ^ η
  refine integrableOn_rpow_iUnion_of_uniform_bound (M := M) ha_mono hb_mono ?_ ?_ ?_
  · intro n
    let T_n : ℝ := 2 * a n
    let B_n : ℝ := T_n ^ θ₀
    have hT_n : 0 < T_n := by dsimp only [T_n, a]; positivity
    have hb_le : b n ≤ B_n :=
      Real.rpow_le_rpow (by positivity) (by dsimp only [T_n, a]; linarith) hθ0.le
    have hsub : Set.Ioo 0 (a n) ×ˢ Metric.ball 0 (b n) ⊆ localizedCylinder d T_n B_n := by
      refine Set.prod_mono (Set.Ioo_subset_Ioo_right (by dsimp only [T_n, a]; linarith)) ?_
      rw [openBall2B_def]
      exact Metric.ball_subset_ball (by linarith [hb_le, Real.rpow_nonneg hT_n.le θ₀])
    exact (integrableOn_rpow_of_memLocalSpaceTimeLp (B := B_n) hq0 le_rfl (hu T_n hT_n).2.1
      (hu T_n hT_n).2.2.2.2.1).mono_set hsub
  · refine ae_mono (Measure.restrict_mono ?_ le_rfl) hu_nn_global
    rw [← hunion]
  · intro n
    let T_n : ℝ := 2 * a n
    let B_n : ℝ := T_n ^ θ₀
    have ha_pos : 0 < a n := by dsimp only [a]; positivity
    have hb_pos : 0 < b n := by dsimp only [b]; positivity
    have hT_n : 0 < T_n := by dsimp only [T_n]; positivity
    have hB_n : 0 < B_n := Real.rpow_pos_of_pos hT_n θ₀
    have hb_le : b n ≤ B_n :=
      Real.rpow_le_rpow ha_pos.le (by dsimp only [T_n]; linarith) hθ0.le
    have hbox := box_rpow_le_localizedCylinder_tildePhi ha_pos hb_pos le_rfl hb_le
      hq0 hk_pos hη_pos (hu T_n hT_n).2.1 (hu T_n hT_n).2.2.2.2.1
    have hcap := hbd hB_n hT_n hAc hAp (hu T_n hT_n)
    have hS1 : capacityFactorOne d q (1 - γ) B_n T_n = 1 := by
      rw [show 1 - γ = δ by rfl, show B_n = T_n ^ θ₀ by rfl,
        capacityFactorOne_rpow d hq1 δ θ₀ hT_n, hse1', mul_zero, Real.rpow_zero]
    have hS2 : capacityFactorTwo d p q (1 - γ) B_n T_n = 1 := by
      rw [show 1 - γ = δ by rfl, show B_n = T_n ^ θ₀ by rfl,
        capacityFactorTwo_rpow d hqp δ θ₀ hT_n hq0.ne', hse2', mul_zero, Real.rpow_zero]
    rw [hS1, hS2, Real.one_rpow, Real.one_rpow, Real.one_rpow, Real.one_rpow, mul_one,
      Real.one_rpow] at hcap
    have hle : (1 / 2 : ℝ) ^ η * ∫ z in Set.Ioo 0 (a n) ×ˢ Metric.ball 0 (b n), u z ^ q ≤
        3 * C := by
      calc (1 / 2 : ℝ) ^ η * ∫ z in Set.Ioo 0 (a n) ×ˢ Metric.ball 0 (b n), u z ^ q
          ≤ ∫ z in localizedCylinder d T_n B_n,
              u z ^ q * paperTildePhi B_n T_n (k : ℝ) η z := hbox
        _ ≤ C * (1 + 1 + 1) := hcap
        _ = 3 * C := by ring
    have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ η := Real.rpow_pos_of_pos (by norm_num) η
    dsimp only [M]
    rwa [le_div_iff₀' hhalf_pos]

/-- **Critical-$q_c$ nonexistence**: for $d \ge 1$, $p > 1$, $q > \max\{1, p - 1\}$,
$0 < \gamma < 1$, $c_3 > 0$, $p < d / (1 - \gamma)$, and $(p - 1)/\gamma < q = q_c(d, p, \gamma)$,
any global Carathéodory weak solution for a flux satisfying (1.10) vanishes almost everywhere on
$(0, \infty) \times \mathbb{R}^d$. -/
theorem caratheodoryWeakSolution_ae_zero_of_criticalQc {d : ℕ} {p q γ c₃ : ℝ}
    (hd : 1 ≤ d) (hp : 1 < p) (hq : max 1 (p - 1) < q) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc₃ : 0 < c₃) (hp_lt : p < (d : ℝ) / (1 - γ)) (hq_div : (p - 1) / γ < q)
    (hq_eq : q = criticalExponentQc d p γ)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hAc : IsCaratheodoryFlux d A) (hAp : IsFluxPowerCoercive d p c₃ A)
    (hu : IsGlobalCaratheodoryWeakSolution d p q γ A u₀ u) :
    u =ᵐ[volume.restrict (Set.Ioi 0 ×ˢ Set.univ)] 0 := by
  set δ := 1 - γ
  have hδ0 : 0 < δ := sub_pos.mpr hγ1
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have h1δ : 1 - δ = γ := by dsimp [δ]; ring
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 1 < q := lt_of_le_of_lt (le_max_left 1 (p - 1)) hq
  have hqp : p - 1 < q := lt_of_le_of_lt (le_max_right 1 (p - 1)) hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq_sub1 : 0 < q - 1 := sub_pos.mpr hq1
  have hqc1 : 1 < criticalExponentQc d p (1 - δ) := by simpa [h1δ, ← hq_eq] using hq1
  have hqc_div : (p - 1) / (1 - δ) < criticalExponentQc d p (1 - δ) := by
    simpa [h1δ, ← hq_eq] using hq_div
  obtain ⟨_, hθ0, hse1, hse2⟩ := scalingExp_eq_zero_at_criticalExponentQc hd hδ0 hδ1 hp
    (by simpa [δ] using hp_lt) hqc1 hqc_div
  let θ : ℝ := criticalTheta0 d p δ
  have hse1' : scalingExp1 d q δ θ = 0 := by simpa [hq_eq, h1δ, θ] using hse1
  have hse2' : scalingExp2 d p q δ θ = 0 := by simpa [hq_eq, h1δ, θ] using hse2
  have hint_global : IntegrableOn (fun z ↦ u z ^ q) (Set.Ioi 0 ×ˢ Set.univ) volume :=
    integrableOn_criticalQc_global hd hp hq hγ0 hγ1 hc₃ hp_lt hq_div hq_eq hAc hAp hu
  let D : ℝ := ∫ z in Set.Ioi 0 ×ˢ Set.univ, u z ^ q
  have hu_nn_global : ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ), 0 ≤ u z :=
    ae_nonneg_iUnion_of_global fun T hT ↦ (hu T hT).2.2.2.2.1
  have hD_nn : 0 ≤ D := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu_nn_global] with z huz
    exact Real.rpow_nonneg huz q
  have hu_int_loc : ∀ {T₀ B₀ : ℝ}, 0 < T₀ → 0 < B₀ →
      IntegrableOn (fun z ↦ u z ^ q) (Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀) volume := by
    intro T₀ B₀ hT₀ hB₀
    exact (integrableOn_rpow_of_memLocalSpaceTimeLp (B := B₀) hq0 le_rfl (hu T₀ hT₀).2.1
      (hu T₀ hT₀).2.2.2.2.1).mono_set
      (Set.prod_mono Set.Subset.rfl (Metric.ball_subset_ball (by linarith)))
  obtain ⟨α, k, η, C, hα0, hα1, hk2, hη, hC, hbd⟩ :=
    capacity_critical_qc_bound (d := d) hp hq hγ0 hγ1 hc₃
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hη_pos : 0 < η := by linarith
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ η := Real.rpow_pos_of_pos (by norm_num) η
  refine ae_zero_of_forall_box_integral_zero hq0 hu_int_loc hu_nn_global fun {T₀ B₀} hT₀ hB₀ ↦ ?_
  let S_univ : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioi 0 ×ˢ Set.univ
  have hSu_m : MeasurableSet S_univ := measurableSet_Ioi.prod MeasurableSet.univ
  have hR_bound : ∀ R : ℝ, 1 ≤ R →
      (1 / 2 : ℝ) ^ η * ∫ z in Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀, u z ^ q ≤
        C * R ^ (-(d : ℝ) * θ) := by
    intro R hR1
    have hR0 : 0 < R := zero_lt_one.trans_le hR1
    let c_T : ℝ := max (2 * T₀) (B₀ ^ (1 / θ) * R)
    let T_seq : ℕ → ℝ := fun n ↦ c_T + (n : ℝ)
    let B_seq : ℕ → ℝ := fun n ↦ R ^ (-θ) * T_seq n ^ θ
    have hT_tend : Tendsto T_seq atTop atTop := tendsto_const_add_nat_atTop c_T
    have hB_tend : Tendsto B_seq atTop atTop :=
      ((tendsto_rpow_atTop hθ0).comp hT_tend).const_mul_atTop (Real.rpow_pos_of_pos hR0 _)
    let Y_Δ : ℕ → ℝ := fun n ↦
      ∫ z in Set.Ioo 0 (T_seq n) ×ˢ annulusB d (B_seq n),
        u z ^ q * paperTildePhi (B_seq n) (T_seq n) (k : ℝ) η z
    let S1_R : ℝ := R ^ (-(((d : ℝ) * (q - 1) / q) * θ))
    let S2_R : ℝ := R ^ (-(((d : ℝ) * (q - p + 1) / q - p) * θ))
    have hYΔ_eq : ∀ n : ℕ, Y_Δ n = ∫ z in S_univ,
        (Set.Ioo 0 (T_seq n) ×ˢ annulusB d (B_seq n)).indicator
          (fun z ↦ u z ^ q * paperTildePhi (B_seq n) (T_seq n) (k : ℝ) η z) z := by
      intro n
      have hEm : MeasurableSet (Set.Ioo 0 (T_seq n) ×ˢ annulusB d (B_seq n)) :=
        measurableSet_Ioo.prod (measurableSet_annulusB d (B_seq n))
      have hsub : Set.Ioo 0 (T_seq n) ×ˢ annulusB d (B_seq n) ⊆ S_univ :=
        Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _)
      rw [MeasureTheory.setIntegral_indicator hEm, Set.inter_eq_self_of_subset_right hsub]
    have hYΔ_tend : Tendsto Y_Δ atTop (𝓝 0) := by
      rw [show Y_Δ = fun n ↦ ∫ z in S_univ,
          (Set.Ioo 0 (T_seq n) ×ˢ annulusB d (B_seq n)).indicator
            (fun z ↦ u z ^ q * paperTildePhi (B_seq n) (T_seq n) (k : ℝ) η z) z from
        funext hYΔ_eq]
      have hlim : Tendsto (fun n ↦ ∫ z in S_univ,
          (Set.Ioo 0 (T_seq n) ×ˢ annulusB d (B_seq n)).indicator
            (fun z ↦ u z ^ q * paperTildePhi (B_seq n) (T_seq n) (k : ℝ) η z) z)
          atTop (𝓝 (∫ _ in S_univ, (0 : ℝ))) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun z ↦ ‖u z ^ q‖)
          ?_ hint_global.norm ?_ ?_
        · intro n
          have hcont : Continuous (paperTildePhi (d := d) (B_seq n) (T_seq n) (k : ℝ) η) :=
            (((contDiff_paperSpatialProfile (B_seq n) (n := 1)).continuous.comp
              continuous_snd).rpow_const fun _ ↦ Or.inr hk_pos.le).mul
              ((continuous_timeCutoffPower (T_seq n) hη_pos).comp continuous_fst)
          exact (hint_global.aestronglyMeasurable.mul
            hcont.aestronglyMeasurable).indicator
            (measurableSet_Ioo.prod (measurableSet_annulusB d (B_seq n)))
        · intro n
          have hTn_pos : 0 < T_seq n := by
            have h1 : 2 * T₀ ≤ c_T := le_max_left _ _
            have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            dsimp only [T_seq]; linarith
          filter_upwards [ae_restrict_mem hSu_m, hu_nn_global] with z hz huz
          by_cases hzm : z ∈ Set.Ioo 0 (T_seq n) ×ˢ annulusB d (B_seq n)
          · rw [Set.indicator_of_mem hzm, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg huz q),
              abs_of_nonneg (paperTildePhi_nonneg _ _ _ _ _), Real.norm_of_nonneg
              (Real.rpow_nonneg huz q)]
            exact mul_le_of_le_one_right (Real.rpow_nonneg huz q)
              (paperTildePhi_le_one_of_nonneg_time hTn_pos hk_pos.le hη_pos.le hz.1.le)
          · rw [Set.indicator_of_notMem hzm, norm_zero]
            exact norm_nonneg _
        · refine Eventually.of_forall fun z ↦ ?_
          obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hB_tend (‖z.2‖ + 1))
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          have hnot : z ∉ Set.Ioo 0 (T_seq n) ×ˢ annulusB d (B_seq n) := by
            intro hz
            rw [Set.mem_prod, mem_annulusB_iff] at hz
            have h1 := hN n hn
            linarith [hz.2.1]
          rw [Set.indicator_of_notMem hnot]
      simpa only [integral_zero] using hlim
    have hstep_n : ∀ n : ℕ, (1 / 2 : ℝ) ^ η * ∫ z in Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀, u z ^ q ≤
        C * (R ^ (-(d : ℝ) * θ) + Y_Δ n ^ ((p - 1) / q) * S2_R +
          D ^ (((α + 1) / q) * ((p - 1) / p)) * Y_Δ n ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
            S1_R ^ ((p - 1) / p) * S2_R ^ (1 / p)) := by
      intro n
      set Tn := T_seq n
      set Bn := B_seq n
      have hTn_2T0 : 2 * T₀ ≤ Tn := by
        have h1 : 2 * T₀ ≤ c_T := le_max_left _ _
        have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        dsimp only [Tn, T_seq]; linarith
      have hTn_pos : 0 < Tn := by linarith
      have hB0_le : B₀ ≤ Bn := by
        have h1 : B₀ ^ (1 / θ) * R ≤ Tn := by
          have hcb : B₀ ^ (1 / θ) * R ≤ c_T := le_max_right _ _
          have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          dsimp only [Tn, T_seq]; linarith
        have hpow : B₀ * R ^ θ ≤ Tn ^ θ := by
          have h1' := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hB₀.le _) hR0.le) h1 hθ0.le
          rw [Real.mul_rpow (Real.rpow_nonneg hB₀.le _) hR0.le, ← Real.rpow_mul hB₀.le,
            one_div_mul_cancel hθ0.ne', Real.rpow_one] at h1'
          exact h1'
        have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hR0.le (-θ))
        rw [← mul_assoc, mul_comm (R ^ (-θ)) B₀, mul_assoc, ← Real.rpow_add hR0, neg_add_cancel,
          Real.rpow_zero, mul_one] at hmul
        exact hmul
      have hBn_pos : 0 < Bn :=
        mul_pos (Real.rpow_pos_of_pos hR0 _) (Real.rpow_pos_of_pos hTn_pos _)
      have hbox := box_rpow_le_localizedCylinder_tildePhi hT₀ hB₀ hTn_2T0 hB0_le hq0 hk_pos hη_pos
        (hu Tn hTn_pos).2.1 (hu Tn hTn_pos).2.2.2.2.1
      have hcap := hbd hBn_pos hTn_pos hAc hAp (hu Tn hTn_pos)
      have hS1 : capacityFactorOne d q (1 - γ) Bn Tn = S1_R := by
        dsimp only [S1_R]
        rw [show 1 - γ = δ by rfl, show Bn = R ^ (-θ) * Tn ^ θ by rfl,
          capacityFactorOne_mul_rpow d hq1 δ θ hR0 hTn_pos, hse1', mul_zero,
          Real.rpow_zero, mul_one]
      have hS2 : capacityFactorTwo d p q (1 - γ) Bn Tn = S2_R := by
        dsimp only [S2_R]
        rw [show 1 - γ = δ by rfl, show Bn = R ^ (-θ) * Tn ^ θ by rfl,
          capacityFactorTwo_mul_rpow d hqp δ θ hR0 hTn_pos hq0.ne', hse2', mul_zero,
          Real.rpow_zero, mul_one]
      have hS1_pow : S1_R ^ (q / (q - 1)) = R ^ (-(d : ℝ) * θ) := by
        dsimp only [S1_R]
        rw [← Real.rpow_mul hR0.le]
        congr 1
        field_simp [hq0.ne', hq_sub1.ne']
      let Y := ∫ z in localizedCylinder d Tn Bn, u z ^ q * paperTildePhi Bn Tn (k : ℝ) η z
      have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d Tn Bn), 0 ≤ u z :=
        ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d Tn Bn) le_rfl)
          (hu Tn hTn_pos).2.2.2.2.1
      have hY_nn : 0 ≤ Y := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [hu_nn_cyl] with z huz
        exact mul_nonneg (Real.rpow_nonneg huz q) (paperTildePhi_nonneg _ _ _ _ _)
      have hY_le_D : Y ≤ D := by
        have hcyl_sub : localizedCylinder d Tn Bn ⊆ S_univ :=
          Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _)
        have hq_int_cyl : IntegrableOn (fun z ↦ u z ^ q) (localizedCylinder d Tn Bn) volume :=
          hint_global.mono_set hcyl_sub
        have htilde_cont : Continuous (paperTildePhi (d := d) Bn Tn (k : ℝ) η) :=
          (((contDiff_paperSpatialProfile Bn (n := 1)).continuous.comp
            continuous_snd).rpow_const fun _ ↦ Or.inr hk_pos.le).mul
            ((continuous_timeCutoffPower Tn hη_pos).comp continuous_fst)
        have hprod_int : IntegrableOn (fun z ↦ u z ^ q * paperTildePhi Bn Tn (k : ℝ) η z)
            (localizedCylinder d Tn Bn) volume :=
          integrableOn_mul_continuousOn_Icc_closedBall hq_int_cyl htilde_cont.continuousOn
        have hstep1 : Y ≤ ∫ z in localizedCylinder d Tn Bn, u z ^ q := by
          refine integral_mono_ae hprod_int hq_int_cyl ?_
          filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d Tn Bn),
            hu_nn_cyl] with z hz huz
          exact mul_le_of_le_one_right (Real.rpow_nonneg huz q)
            (paperTildePhi_le_one_of_nonneg_time hTn_pos hk_pos.le hη_pos.le hz.1.1.le)
        have huq_nn_global : 0 ≤ᵐ[volume.restrict S_univ] fun z ↦ u z ^ q :=
          hu_nn_global.mono fun _ huz ↦ Real.rpow_nonneg huz q
        exact hstep1.trans
          (setIntegral_mono_set hint_global huq_nn_global hcyl_sub.eventuallySubset)
      have hY_pow : Y ^ (((α + 1) / q) * ((p - 1) / p)) ≤
          D ^ (((α + 1) / q) * ((p - 1) / p)) :=
        Real.rpow_le_rpow hY_nn hY_le_D
          (mul_nonneg (div_nonneg (by linarith) hq0.le) (div_nonneg hp1.le hp0.le))
      have hYΔ_nn : 0 ≤ Y_Δ n := by
        refine integral_nonneg_of_ae ?_
        have hsub : Set.Ioo 0 Tn ×ˢ annulusB d Bn ⊆ localizedCylinder d Tn Bn :=
          Set.prod_mono Set.Subset.rfl (annulusB_subset_openBall2B d Bn)
        filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hu_nn_cyl] with z huz
        exact mul_nonneg (Real.rpow_nonneg huz q) (paperTildePhi_nonneg _ _ _ _ _)
      have hS1_nn : 0 ≤ S1_R := Real.rpow_nonneg hR0.le _
      have hS2_nn : 0 ≤ S2_R := Real.rpow_nonneg hR0.le _
      change Y ≤ _ at hcap
      rw [hS1, hS2, hS1_pow] at hcap
      refine hbox.trans (hcap.trans ?_)
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hY_pow (Real.rpow_nonneg hYΔ_nn _))
          (Real.rpow_nonneg hS1_nn _))
        (Real.rpow_nonneg hS2_nn _)
    have he_exp1 : 0 < (p - 1) / q := div_pos hp1 hq0
    have he_exp2 : 0 < ((1 - α) * (p - 1) / q) * (1 / p) :=
      mul_pos (div_pos (mul_pos (by linarith) hp1) hq0) (one_div_pos.mpr hp0)
    have hc_rhs : Continuous (fun y : ℝ ↦
        C * (R ^ (-(d : ℝ) * θ) + y ^ ((p - 1) / q) * S2_R +
          D ^ (((α + 1) / q) * ((p - 1) / p)) * y ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
            S1_R ^ ((p - 1) / p) * S2_R ^ (1 / p))) :=
      continuous_const.mul ((continuous_const.add
        ((continuous_id.rpow_const fun _ ↦ Or.inr he_exp1.le).mul continuous_const)).add
        (((continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr he_exp2.le)).mul
          continuous_const).mul continuous_const))
    have hy0_rhs : C * (R ^ (-(d : ℝ) * θ) + (0 : ℝ) ^ ((p - 1) / q) * S2_R +
        D ^ (((α + 1) / q) * ((p - 1) / p)) * (0 : ℝ) ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
          S1_R ^ ((p - 1) / p) * S2_R ^ (1 / p)) = C * R ^ (-(d : ℝ) * θ) := by
      rw [Real.zero_rpow he_exp1.ne', Real.zero_rpow he_exp2.ne', zero_mul, mul_zero, zero_mul,
        zero_mul, add_zero, add_zero]
    have hrhs_tend : Tendsto (fun n : ℕ ↦
        C * (R ^ (-(d : ℝ) * θ) + Y_Δ n ^ ((p - 1) / q) * S2_R +
          D ^ (((α + 1) / q) * ((p - 1) / p)) * Y_Δ n ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
            S1_R ^ ((p - 1) / p) * S2_R ^ (1 / p))) atTop (𝓝 (C * R ^ (-(d : ℝ) * θ))) := by
      simpa only [Function.comp_def, hy0_rhs] using hc_rhs.continuousAt.tendsto.comp hYΔ_tend
    exact ge_of_tendsto hrhs_tend (Eventually.of_forall hstep_n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdθ_pos : 0 < (d : ℝ) * θ := mul_pos hd_pos hθ0
  have hR_tend : Tendsto (fun m : ℕ ↦ C * ((m : ℝ) + 1) ^ (-(d : ℝ) * θ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun R : ℝ ↦ R ^ (-(d : ℝ) * θ)) atTop (𝓝 0) := by
      simpa [neg_mul] using tendsto_rpow_neg_atTop hdθ_pos
    have hnat : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop := by
      simpa only [add_comm] using tendsto_const_add_nat_atTop 1
    simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul (ht.comp hnat)
  have hlhs_le : (1 / 2 : ℝ) ^ η * ∫ z in Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀, u z ^ q ≤ 0 :=
    ge_of_tendsto hR_tend (Eventually.of_forall fun m ↦
      hR_bound ((m : ℝ) + 1) (by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]))
  have hbox_nn : 0 ≤ ∫ z in Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀, u z ^ q := by
    refine integral_nonneg_of_ae ?_
    have hsub : Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀ ⊆
        (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
      Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _)
    have hu_nn_box : ∀ᵐ z ∂volume.restrict (Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀), 0 ≤ u z :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hu_nn_global
    filter_upwards [hu_nn_box] with z huz
    exact Real.rpow_nonneg huz q
  have hlhs_eq : (1 / 2 : ℝ) ^ η * ∫ z in Set.Ioo 0 T₀ ×ˢ Metric.ball 0 B₀, u z ^ q = 0 :=
    le_antisymm hlhs_le (mul_nonneg hhalf_pos.le hbox_nn)
  exact (mul_eq_zero.mp hlhs_eq).resolve_left hhalf_pos.ne'

end SubcriticalAndCriticalQc

end Papers.arxiv_2110_00729

end

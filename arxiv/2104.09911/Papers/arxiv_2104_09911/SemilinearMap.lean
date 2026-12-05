/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Angulo Pava, Ramón G. Plaza,
   "Instability theory of kink and anti-kink profiles for the sine-Gordon equation on Josephson
   tricrystal boundaries", arXiv:2104.09911, https://arxiv.org/abs/2104.09911. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalEvolution.SemilinearBlowUp
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Semilinear Mild Well-Posedness, `C²` Data-to-Solution Map, and HPW82 Instability Bootstrap

Banach-space semilinear evolution infrastructure supporting Theorem `\ref{well3}`,
Theorem `\ref{trimain}`, and Theorem `\ref{0antimain}` of Angulo Pava & Plaza (`arXiv:2104.09911`):

1. **Global mild well-posedness**: `exists_semilinear_mild_solution_global` solves
   `u(t) = S(t) u₀ + ∫₀ᵗ S(t - s) F(u(s)) ds` on `[0, T]` for every `T ≥ 0` and globally Lipschitz
   `F : X → X` via `k`-fold Picard contraction, and `semilinearMildSolutionMap` packages the
   unique global mild trajectory `Ψ ↦ w(Ψ) ∈ C([0, T₀], X)`.
2. **`C²` regularity of the data-to-solution map**: `contDiff_semilinearMildSolutionMap` proves
   that if `F : X → X` is globally Lipschitz and `C²`, then `Ψ ↦ w(Ψ) : X → C([0, T₀], X)` is
   `ContDiff ℝ 2` via `ContDiffAt.to_localInverse` and Neumann-series invertibility of Volterra
   linearizations `1 - Duh ∘ DF(w₀)`.
3. **Perturbation and equilibrium transfer**: `isSemilinearMildSolutionOn_of_generator_eq_vadd`
   lifts `S_lin`-mild solutions with `S_lin.generator = B +ᵥ S_free.generator` to `S_free`-mild
   solutions, and `isSemilinearMildSolutionOn_add_equilibrium` shifts stationary solutions `Υ`.
4. **HPW82 nonlinear instability bootstrap**: `hpw82_nonlinear_instability_of_duhamel_sq` proves
   orbital instability from a growing eigenmode `S_lin(t) e₊ = e^{μ t} e₊`, sharp semigroup growth
   bound `‖S_lin(t)‖ ≤ M₀ e^{μ t}`, and quadratic remainder bound `‖R(w)‖ ≤ C_R ‖w‖²`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti.Semigroups
open scoped NNReal Topology

namespace Papers.arxiv_2104_09911

section GlobalWellPosedness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private def clampIcc (T : ℝ) (hT : 0 ≤ T) (s : ℝ) : Icc (0 : ℝ) T :=
  ⟨min (max s 0) T, le_min (le_max_right s 0) hT, min_le_right _ _⟩

private lemma continuous_clampIcc (T : ℝ) (hT : 0 ≤ T) : Continuous (clampIcc T hT) :=
  ((continuous_id.max continuous_const).min continuous_const).subtype_mk _

private lemma clampIcc_of_mem {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    clampIcc T hT s = ⟨s, hs⟩ :=
  Subtype.ext (by simp only [clampIcc, max_eq_left hs.1, min_eq_left hs.2])

omit [NormedSpace ℝ X] in
private lemma completeSpace_continuousMap_Icc (T : ℝ) (hT : 0 ≤ T) :
    CompleteSpace C(Icc (0 : ℝ) T, X) := by
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  rw [completeSpace_iff_isComplete_range
    (ContinuousMap.isUniformInducing_equivBoundedOfCompact (Icc (0 : ℝ) T) X)]
  rw [(ContinuousMap.equivBoundedOfCompact (Icc (0 : ℝ) T) X).range_eq_univ]
  exact isComplete_univ

private def duhamelPicardStep (S : StronglyContinuousSemigroup X) (F : X → X)
    (hF : Continuous F) (u₀ : X) (T : ℝ) (hT : 0 ≤ T) :
    C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X) := fun g ↦
  ⟨fun t ↦ S.duhamel (fun s ↦ F (g (clampIcc T hT s))) u₀ t.1,
    ((S.continuousOn_duhamel (hF.comp (g.continuous.comp (continuous_clampIcc T hT))).continuousOn
      u₀).mono Icc_subset_Ici_self).comp_continuous continuous_subtype_val fun t ↦ t.2⟩

private lemma duhamelPicardStep_apply (S : StronglyContinuousSemigroup X) (F : X → X)
    (hF : Continuous F) (u₀ : X) (T : ℝ) (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T, X))
    (t : Icc (0 : ℝ) T) :
    duhamelPicardStep S F hF u₀ T hT g t =
      S.duhamel (fun s ↦ F (g (clampIcc T hT s))) u₀ t.1 :=
  rfl

private lemma integrableOn_Ioc_semigroup {S : StronglyContinuousSemigroup X} {f : ℝ → X}
    {T t : ℝ} (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (f s)) (Ioc 0 t) volume :=
  ((S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
    (hf.mono (Icc_subset_Icc_right ht.2))).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self

private lemma integral_Ioc_pow_eq {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∫ s in Ioc (0 : ℝ) t, s ^ n = t ^ (n + 1) / (n + 1 : ℝ) := by
  rw [← intervalIntegral.integral_of_le ht, integral_pow, zero_pow (Nat.succ_ne_zero n),
    sub_zero]

private lemma norm_iterate_duhamelPicardStep_sub_le (S : StronglyContinuousSemigroup X)
    {F : X → X} {L : ℝ} (hL : 0 ≤ L) (hFlip : ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF : Continuous F) (u₀ : X) {T : ℝ} (hT : 0 ≤ T) {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (g₁ g₂ : C(Icc (0 : ℝ) T, X)) (n : ℕ) (t : Icc (0 : ℝ) T) :
    let CS := M * Real.exp (max ω 0 * T)
    ‖(duhamelPicardStep S F hF u₀ T hT)^[n] g₁ t -
        (duhamelPicardStep S F hF u₀ T hT)^[n] g₂ t‖ ≤
      ((CS * L * t.1) ^ n / (Nat.factorial n : ℝ)) * dist g₁ g₂ := by
  dsimp only
  set CS : ℝ := M * Real.exp (max ω 0 * T)
  have hCS : 0 ≤ CS := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  have hS_le : ∀ r : ℝ, 0 ≤ r → r ≤ T → ‖S.realOperator r‖ ≤ CS := fun r hr0 hrT ↦
    hb.norm_le_mul_exp_max_zero_mul_of_le hr0 hrT
  induction n generalizing t with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_mul, ← dist_eq_norm] using ContinuousMap.dist_apply_le_dist t
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      duhamelPicardStep_apply, duhamelPicardStep_apply, S.duhamel_apply, S.duhamel_apply,
      add_sub_add_left_eq_sub]
    have hcont₁ : ContinuousOn (fun s ↦ F (((duhamelPicardStep S F hF u₀ T hT)^[n] g₁)
        (clampIcc T hT s))) (Icc 0 T) :=
      (hF.comp (((duhamelPicardStep S F hF u₀ T hT)^[n] g₁).continuous.comp
        (continuous_clampIcc T hT))).continuousOn
    have hcont₂ : ContinuousOn (fun s ↦ F (((duhamelPicardStep S F hF u₀ T hT)^[n] g₂)
        (clampIcc T hT s))) (Icc 0 T) :=
      (hF.comp (((duhamelPicardStep S F hF u₀ T hT)^[n] g₂).continuous.comp
        (continuous_clampIcc T hT))).continuousOn
    rw [← integral_sub (integrableOn_Ioc_semigroup hcont₁ t.2)
      (integrableOn_Ioc_semigroup hcont₂ t.2),
      setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ (map_sub _ _ _).symm]
    have hint_l : IntegrableOn (fun s ↦ ‖S.realOperator (t.1 - s)
        (F (((duhamelPicardStep S F hF u₀ T hT)^[n] g₁) (clampIcc T hT s)) -
          F (((duhamelPicardStep S F hF u₀ T hT)^[n] g₂) (clampIcc T hT s)))‖)
        (Ioc 0 t.1) volume :=
      (integrableOn_Ioc_semigroup (hcont₁.sub hcont₂) t.2).norm
    have hint_r : IntegrableOn
        (fun s ↦ ((CS * L) ^ (n + 1) / (Nat.factorial n : ℝ) * dist g₁ g₂) * s ^ n)
        (Ioc 0 t.1) volume :=
      (Continuous.integrableOn_Ioc (f := fun s : ℝ ↦ s ^ n) (by fun_prop)).const_mul _
    calc ‖∫ s in Ioc 0 t.1, S.realOperator (t.1 - s)
          (F (((duhamelPicardStep S F hF u₀ T hT)^[n] g₁) (clampIcc T hT s)) -
            F (((duhamelPicardStep S F hF u₀ T hT)^[n] g₂) (clampIcc T hT s)))‖
        ≤ ∫ s in Ioc 0 t.1, ‖S.realOperator (t.1 - s)
          (F (((duhamelPicardStep S F hF u₀ T hT)^[n] g₁) (clampIcc T hT s)) -
            F (((duhamelPicardStep S F hF u₀ T hT)^[n] g₂) (clampIcc T hT s)))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 t.1,
            ((CS * L) ^ (n + 1) / (Nat.factorial n : ℝ) * dist g₁ g₂) * s ^ n := by
          refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun s hs ↦ ?_
          have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
          have hStep := ih ⟨s, hsIcc⟩
          rw [clampIcc_of_mem hT hsIcc]
          have hS : ‖S.realOperator (t.1 - s)‖ ≤ CS :=
            hS_le (t.1 - s) (sub_nonneg.mpr hs.2) (by linarith [hs.1, t.2.2])
          have hFdiff := hFlip (((duhamelPicardStep S F hF u₀ T hT)^[n] g₁) ⟨s, hsIcc⟩)
            (((duhamelPicardStep S F hF u₀ T hT)^[n] g₂) ⟨s, hsIcc⟩)
          calc ‖S.realOperator (t.1 - s) _‖
              ≤ ‖S.realOperator (t.1 - s)‖ * ‖F _ - F _‖ := (S.realOperator _).le_opNorm _
            _ ≤ CS * (L * (((CS * L * s) ^ n / (Nat.factorial n : ℝ)) * dist g₁ g₂)) :=
                mul_le_mul hS (hFdiff.trans (mul_le_mul_of_nonneg_left hStep hL))
                  (norm_nonneg _) hCS
            _ = ((CS * L) ^ (n + 1) / (Nat.factorial n : ℝ) * dist g₁ g₂) * s ^ n := by
                rw [mul_pow, pow_succ']; ring
      _ = ((CS * L) ^ (n + 1) / (Nat.factorial n : ℝ) * dist g₁ g₂) *
            (t.1 ^ (n + 1) / (n + 1 : ℝ)) := by
          rw [integral_const_mul, integral_Ioc_pow_eq t.2.1 n]
      _ = ((CS * L * t.1) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * dist g₁ g₂ := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow]
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          field_simp [hn1, hfn]
          ring

/-- **Global semilinear mild existence**: if `S` is a strongly continuous semigroup on a real
Banach space `X` and `F : X → X` is globally Lipschitz, then for every `u₀ : X` and every `T ≥ 0`
there exists a unique `u ∈ C([0, T], X)` satisfying `IsSemilinearMildSolutionOn S F u₀ T u`. -/
theorem exists_semilinear_mild_solution_global (S : StronglyContinuousSemigroup X) {F : X → X}
    {L : ℝ} (hL : 0 ≤ L) (hFlip : ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖) (u₀ : X) {T : ℝ}
    (hT : 0 ≤ T) :
    ∃ u : ℝ → X, FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T u := by
  classical
  have hF : Continuous F :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hFlip x y).continuous
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  set CS : ℝ := M * Real.exp (max ω 0 * T)
  have hCS : 0 ≤ CS := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  obtain ⟨n, hn⟩ :=
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (CS * L * T)).eventually_lt_const
      (by norm_num : (0 : ℝ) < 1 / 2)).exists
  have : CompleteSpace C(Icc (0 : ℝ) T, X) := completeSpace_continuousMap_Icc T hT
  have : Nonempty C(Icc (0 : ℝ) T, X) := ⟨ContinuousMap.const _ u₀⟩
  set Φ := duhamelPicardStep S F hF u₀ T hT
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (Φ^[n]) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
      ContinuousMap.dist_le (mul_nonneg (by positivity) dist_nonneg)]
    intro t
    have hpt := norm_iterate_duhamelPicardStep_sub_le S hL hFlip hF u₀ hT hb g₁ g₂ n t
    have ht_le : (CS * L * t.1) ^ n / (Nat.factorial n : ℝ) ≤
        (CS * L * T) ^ n / (Nat.factorial n : ℝ) := by
      gcongr
      · exact mul_nonneg (mul_nonneg hCS hL) t.2.1
      · exact t.2.2
    rw [← dist_eq_norm] at hpt
    exact hpt.trans (mul_le_mul_of_nonneg_right (ht_le.trans hn.le) dist_nonneg)
  set g_fix := hcontr.fixedPoint (Φ^[n])
  have hg_fix : Φ g_fix = g_fix := hcontr.isFixedPt_fixedPoint_iterate.eq
  refine ⟨fun s ↦ g_fix (clampIcc T hT s), ?_⟩
  rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
  refine ⟨(g_fix.continuous.comp (continuous_clampIcc T hT)).continuousOn, fun t ht ↦ ?_⟩
  have hpt : g_fix ⟨t, ht⟩ = Φ g_fix ⟨t, ht⟩ := by rw [hg_fix]
  rw [clampIcc_of_mem hT ht, hpt, duhamelPicardStep_apply,
    S.duhamel_eq_add_intervalIntegral _ u₀ ht.1]

/-- Canonical global mild solution `w(u₀) ∈ C([0, T], X)` for a strongly continuous semigroup `S`
and a globally Lipschitz nonlinearity `F : X → X`. -/
def semilinearMildSolutionMap (S : StronglyContinuousSemigroup X) {F : X → X}
    {L : ℝ} (hL : 0 ≤ L) (hFlip : ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖)
    {T : ℝ} (hT : 0 ≤ T) (u₀ : X) : C(Icc (0 : ℝ) T, X) :=
  let u := Classical.choose (exists_semilinear_mild_solution_global S hL hFlip u₀ hT)
  let hu := Classical.choose_spec (exists_semilinear_mild_solution_global S hL hFlip u₀ hT)
  ⟨fun t ↦ u t.1, hu.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩

theorem semilinearMildSolutionMap_isMild (S : StronglyContinuousSemigroup X) {F : X → X}
    {L : ℝ} (hL : 0 ≤ L) (hFlip : ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖)
    {T : ℝ} (hT : 0 ≤ T) (u₀ : X) :
    ∃ u : ℝ → X, FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T u ∧
      ∀ t : Icc (0 : ℝ) T, semilinearMildSolutionMap S hL hFlip hT u₀ t = u t.1 :=
  ⟨Classical.choose (exists_semilinear_mild_solution_global S hL hFlip u₀ hT),
    Classical.choose_spec (exists_semilinear_mild_solution_global S hL hFlip u₀ hT),
    fun _ ↦ rfl⟩

theorem semilinearMildSolutionMap_eq_of_isMild (S : StronglyContinuousSemigroup X) {F : X → X}
    {L : ℝ} (hL : 0 ≤ L) (hFlip : ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖)
    {T : ℝ} (hT : 0 ≤ T) {u₀ : X} {v : ℝ → X}
    (hv : FractionalEvolution.IsSemilinearMildSolutionOn S F u₀ T v) :
    ∀ t : Icc (0 : ℝ) T, semilinearMildSolutionMap S hL hFlip hT u₀ t = v t.1 := by
  have hF_ball : ∀ r : ℝ, 0 ≤ r → ∃ L' : ℝ, 0 ≤ L' ∧
      ∀ x y : X, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ L' * ‖x - y‖ :=
    fun _ _ ↦ ⟨L, hL, fun x y _ _ ↦ hFlip x y⟩
  obtain ⟨u, hu, hu_eq⟩ := semilinearMildSolutionMap_isMild S hL hFlip hT u₀
  have heq := FractionalEvolution.unique_semilinear_mild_solution hT hF_ball hu hv
  intro t
  rw [hu_eq t]
  exact heq t.2

end GlobalWellPosedness

/-! ### 2. `C²` Regularity of Nemytskii Composition and the Data-to-Solution Map -/

section DataSolutionC2

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
private lemma uniform_cont_along_compact {α Z : Type*} [TopologicalSpace α] [CompactSpace α]
    [MetricSpace Z] (g : X → Z) (hg : Continuous g) (w : C(α, X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : α, ∀ z : X, dist z (w t) < δ → dist (g z) (g (w t)) < ε := by
  have hcov : ∀ t : α, ∃ r : ℝ, 0 < r ∧
      ∀ y : X, dist y (w t) < 2 * r → dist (g y) (g (w t)) < ε / 2 := fun t ↦ by
    obtain ⟨r', hr', hy⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := w t)) (ε / 2)
      (half_pos hε)
    exact ⟨r' / 2, half_pos hr', fun y hy' ↦ hy (by linarith)⟩
  choose r hr_pos hr_ball using hcov
  have hcomp : IsCompact (range w) := isCompact_range w.continuous
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun t : α ↦ ball (w t) (r t))
    (fun _ ↦ isOpen_ball) fun y ⟨t, ht⟩ ↦ mem_iUnion.mpr ⟨t, ht ▸ mem_ball_self (hr_pos t)⟩
  rcases s.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, zero_lt_one, fun t z _ ↦ ?_⟩
    exfalso
    have hmem : w t ∈ (⋃ i ∈ (∅ : Finset α), ball (w i) (r i)) := hs (mem_range_self t)
    simp at hmem
  refine ⟨s.inf' hne r, (Finset.lt_inf'_iff hne).mpr fun t _ ↦ hr_pos t, fun t z hz ↦ ?_⟩
  obtain ⟨t₀, ht₀, hwt₀⟩ : ∃ t₀ ∈ s, w t ∈ ball (w t₀) (r t₀) := by
    have hmem : w t ∈ ⋃ i ∈ s, ball (w i) (r i) := hs (mem_range_self t)
    simpa only [mem_iUnion, exists_prop] using hmem
  have hr_le : s.inf' hne r ≤ r t₀ := Finset.inf'_le r ht₀
  have hz_t₀ : dist z (w t₀) < 2 * r t₀ :=
    (dist_triangle z (w t) (w t₀)).trans_lt (by linarith [mem_ball.mp hwt₀])
  have hw_t₀ : dist (w t) (w t₀) < 2 * r t₀ := by linarith [mem_ball.mp hwt₀, hr_pos t₀]
  calc dist (g z) (g (w t))
      ≤ dist (g z) (g (w t₀)) + dist (g (w t₀)) (g (w t)) := dist_triangle _ _ _
    _ = dist (g z) (g (w t₀)) + dist (g (w t)) (g (w t₀)) := by rw [dist_comm (g (w t₀))]
    _ < ε / 2 + ε / 2 := add_lt_add (hr_ball t₀ z hz_t₀) (hr_ball t₀ (w t) hw_t₀)
    _ = ε := add_halves ε

private def pointwiseCLM {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (A : C(α, X →L[ℝ] X)) : C(α, X) →L[ℝ] C(α, X) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ⟨fun t ↦ A t (h t),
        isBoundedBilinearMap_apply.continuous.comp₂ A.continuous h.continuous⟩
      map_add' := fun h₁ h₂ ↦ by ext t; simp
      map_smul' := fun r h ↦ by ext t; simp }
    ‖A‖ fun h ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      intro t
      exact ((A t).le_opNorm (h t)).trans
        (mul_le_mul (A.norm_coe_le_norm t) (h.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg _))

private lemma pointwiseCLM_apply {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (A : C(α, X →L[ℝ] X)) (h : C(α, X)) (t : α) :
    pointwiseCLM A h t = A t (h t) :=
  rfl

private lemma norm_pointwiseCLM_le {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (A : C(α, X →L[ℝ] X)) : ‖pointwiseCLM A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _

private lemma pointwiseCLM_add {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (A B : C(α, X →L[ℝ] X)) : pointwiseCLM (A + B) = pointwiseCLM A + pointwiseCLM B := by
  ext h t; simp [pointwiseCLM_apply]

private lemma pointwiseCLM_smul {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (r : ℝ) (A : C(α, X →L[ℝ] X)) : pointwiseCLM (r • A) = r • pointwiseCLM A := by
  ext h t; simp [pointwiseCLM_apply]

private def pointwiseCLMLinear {α : Type*} [TopologicalSpace α] [CompactSpace α] :
    C(α, X →L[ℝ] X) →L[ℝ] (C(α, X) →L[ℝ] C(α, X)) :=
  LinearMap.mkContinuous
    { toFun := pointwiseCLM
      map_add' := pointwiseCLM_add
      map_smul' := pointwiseCLM_smul }
    1 fun A ↦ by
      change ‖pointwiseCLM A‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact norm_pointwiseCLM_le A

private lemma pointwiseCLMLinear_apply {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (A : C(α, X →L[ℝ] X)) : pointwiseCLMLinear A = pointwiseCLM A :=
  rfl

private def nemytskii {α : Type*} [TopologicalSpace α]
    (F : X → X) (hF : Continuous F) (w : C(α, X)) : C(α, X) :=
  ⟨fun t ↦ F (w t), hF.comp w.continuous⟩

omit [NormedSpace ℝ X] in
private lemma nemytskii_apply {α : Type*} [TopologicalSpace α]
    (F : X → X) (hF : Continuous F) (w : C(α, X)) (t : α) :
    nemytskii F hF w t = F (w t) :=
  rfl

private def nemytskiiDeriv {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (F : X → X) (hF1 : Continuous (fderiv ℝ F)) (w : C(α, X)) : C(α, X) →L[ℝ] C(α, X) :=
  pointwiseCLM ⟨fun t ↦ fderiv ℝ F (w t), hF1.comp w.continuous⟩

private lemma nemytskiiDeriv_apply {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (F : X → X) (hF1 : Continuous (fderiv ℝ F)) (w h : C(α, X)) (t : α) :
    nemytskiiDeriv F hF1 w h t = fderiv ℝ F (w t) (h t) :=
  rfl

private def nemytskiiSecondDeriv {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (F : X → X) (hF2 : Continuous (fderiv ℝ (fderiv ℝ F))) (w : C(α, X)) :
    C(α, X) →L[ℝ] (C(α, X) →L[ℝ] C(α, X)) :=
  let M : C(α, X →L[ℝ] (X →L[ℝ] X)) := ⟨fun t ↦ fderiv ℝ (fderiv ℝ F) (w t), hF2.comp w.continuous⟩
  pointwiseCLMLinear.comp
    (LinearMap.mkContinuous
      ({ toFun := fun h ↦ ⟨fun t ↦ M t (h t),
            isBoundedBilinearMap_apply.continuous.comp₂ M.continuous h.continuous⟩
         map_add' := fun h₁ h₂ ↦ by
           ext t x
           simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, map_add, _root_.add_apply]
         map_smul' := fun r h ↦ by
           ext t x
           simp only [RingHom.id_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply, map_smul,
             _root_.smul_apply] } : C(α, X) →ₗ[ℝ] C(α, X →L[ℝ] X))
      ‖M‖ fun h ↦ by
        rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        intro t
        exact ((M t).le_opNorm (h t)).trans
          (mul_le_mul (M.norm_coe_le_norm t) (h.norm_coe_le_norm t)
            (norm_nonneg _) (norm_nonneg _)))

private lemma nemytskiiSecondDeriv_apply {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (F : X → X) (hF2 : Continuous (fderiv ℝ (fderiv ℝ F))) (w h₁ h₂ : C(α, X)) (t : α) :
    (nemytskiiSecondDeriv F hF2 w h₁) h₂ t = fderiv ℝ (fderiv ℝ F) (w t) (h₁ t) (h₂ t) := by
  simp only [nemytskiiSecondDeriv, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk, pointwiseCLMLinear_apply, pointwiseCLM_apply,
    ContinuousMap.coe_mk]

private lemma hasFDerivAt_nemytskii_and_deriv {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (F : X → X) (hF : ContDiff ℝ 2 F) (hF1_cd : ContDiff ℝ 1 (fderiv ℝ F)) (w : C(α, X)) :
    HasFDerivAt (nemytskii (α := α) F hF.continuous)
        (nemytskiiDeriv (α := α) F (hF.continuous_fderiv (by norm_num)) w) w ∧
      HasFDerivAt (nemytskiiDeriv (α := α) F (hF.continuous_fderiv (by norm_num)))
        (nemytskiiSecondDeriv (α := α) F (hF1_cd.continuous_fderiv one_ne_zero) w) w := by
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF1_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have hF1_diff : Differentiable ℝ (fderiv ℝ F) := hF1_cd.differentiable one_ne_zero
  have hF2_cont : Continuous (fderiv ℝ (fderiv ℝ F)) := hF1_cd.continuous_fderiv one_ne_zero
  refine ⟨?_, ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hball⟩ := uniform_cont_along_compact (fderiv ℝ F) hF1_cont w hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun h hh ↦ ?_⟩
    rw [ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg h))]
    intro t
    have hh_t : ‖h t‖ < δ :=
      (h.norm_coe_le_norm t).trans_lt (by simpa only [dist_zero_right] using hh)
    have hmem_wt : w t + h t ∈ ball (w t) δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hh_t
    have hmvt : ‖F (w t + h t) - F (w t) - fderiv ℝ F (w t) ((w t + h t) - w t)‖ ≤
        c * ‖(w t + h t) - w t‖ :=
      (convex_ball (w t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f := F) (f' := fderiv ℝ F) (φ := fderiv ℝ F (w t))
        (fun z _ ↦ (hF_diff z).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz ↦ by
          rw [mem_ball, dist_eq_norm] at hz
          rw [← dist_eq_norm]
          exact (hball t z (by rw [dist_eq_norm]; exact hz)).le)
        (mem_ball_self hδ) hmem_wt
    have heq : (nemytskii F hF.continuous (w + h) - nemytskii F hF.continuous w -
        nemytskiiDeriv F hF1_cont w h) t =
        F (w t + h t) - F (w t) - fderiv ℝ F (w t) ((w t + h t) - w t) := by
      rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, nemytskii_apply, nemytskii_apply,
        nemytskiiDeriv_apply, ContinuousMap.add_apply, add_sub_cancel_left]
    rw [heq]
    exact hmvt.trans (by
      rw [add_sub_cancel_left]
      exact mul_le_mul_of_nonneg_left (h.norm_coe_le_norm t) hc.le)
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ, hδ, hball⟩ := uniform_cont_along_compact (fderiv ℝ (fderiv ℝ F)) hF2_cont w hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun h₁ hh₁ ↦ ?_⟩
    rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg hc.le (norm_nonneg h₁))]
    intro h₂
    rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hc.le (norm_nonneg h₁)) (norm_nonneg h₂))]
    intro t
    have hh_t : ‖h₁ t‖ < δ :=
      (h₁.norm_coe_le_norm t).trans_lt (by simpa only [dist_zero_right] using hh₁)
    have hmem_wt : w t + h₁ t ∈ ball (w t) δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hh_t
    have hmvt : ‖fderiv ℝ F (w t + h₁ t) - fderiv ℝ F (w t) -
          fderiv ℝ (fderiv ℝ F) (w t) ((w t + h₁ t) - w t)‖ ≤
        c * ‖(w t + h₁ t) - w t‖ :=
      (convex_ball (w t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f := fderiv ℝ F) (f' := fderiv ℝ (fderiv ℝ F)) (φ := fderiv ℝ (fderiv ℝ F) (w t))
        (fun z _ ↦ (hF1_diff z).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz ↦ by
          rw [mem_ball, dist_eq_norm] at hz
          rw [← dist_eq_norm]
          exact (hball t z (by rw [dist_eq_norm]; exact hz)).le)
        (mem_ball_self hδ) hmem_wt
    have heq : ((nemytskiiDeriv F hF1_cont (w + h₁) - nemytskiiDeriv F hF1_cont w -
        nemytskiiSecondDeriv F hF2_cont w h₁) h₂) t =
        (fderiv ℝ F (w t + h₁ t) - fderiv ℝ F (w t) -
          (fderiv ℝ (fderiv ℝ F) (w t)) ((w t + h₁ t) - w t)) (h₂ t) := by
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousMap.sub_apply,
        nemytskiiDeriv_apply, nemytskiiSecondDeriv_apply, ContinuousMap.add_apply,
        add_sub_cancel_left]
    rw [heq]
    calc ‖(fderiv ℝ F (w t + h₁ t) - fderiv ℝ F (w t) -
            (fderiv ℝ (fderiv ℝ F) (w t)) ((w t + h₁ t) - w t)) (h₂ t)‖
        ≤ ‖fderiv ℝ F (w t + h₁ t) - fderiv ℝ F (w t) -
            (fderiv ℝ (fderiv ℝ F) (w t)) ((w t + h₁ t) - w t)‖ * ‖h₂ t‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (c * ‖(w t + h₁ t) - w t‖) * ‖h₂ t‖ :=
          mul_le_mul_of_nonneg_right hmvt (norm_nonneg _)
      _ ≤ c * ‖h₁‖ * ‖h₂‖ := by
          rw [add_sub_cancel_left]
          calc c * ‖h₁ t‖ * ‖h₂ t‖
              = c * (‖h₁ t‖ * ‖h₂ t‖) := mul_assoc _ _ _
            _ ≤ c * (‖h₁‖ * ‖h₂‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (h₁.norm_coe_le_norm t) (h₂.norm_coe_le_norm t)
                    (norm_nonneg _) (norm_nonneg _)) hc.le
            _ = c * ‖h₁‖ * ‖h₂‖ := (mul_assoc _ _ _).symm

private theorem contDiff_nemytskii_of_contDiff {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (F : X → X) (hF : ContDiff ℝ 2 F) : ContDiff ℝ 2 (nemytskii (α := α) F hF.continuous) := by
  have hF1_cd : ContDiff ℝ 1 (fderiv ℝ F) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) F from hF)).2.2
  have hF2_cont : Continuous (fderiv ℝ (fderiv ℝ F)) := hF1_cd.continuous_fderiv one_ne_zero
  suffices h : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1)
      (nemytskii (α := α) F hF.continuous) from h
  rw [contDiff_succ_iff_hasFDerivAt (n := 1)]
  refine ⟨nemytskiiDeriv (α := α) F (hF.continuous_fderiv (by norm_num)), ?_,
    fun w ↦ (hasFDerivAt_nemytskii_and_deriv F hF hF1_cd w).1⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl,
    contDiff_succ_iff_hasFDerivAt (n := 0)]
  refine ⟨nemytskiiSecondDeriv (α := α) F hF2_cont, ?_,
    fun w ↦ (hasFDerivAt_nemytskii_and_deriv F hF hF1_cd w).2⟩
  rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero, continuous_iff_continuousAt]
  intro w
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    uniform_cont_along_compact (fderiv ℝ (fderiv ℝ F)) hF2_cont w (half_pos hε)
  refine ⟨δ, hδ, fun w' hw' ↦ ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun h₁ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (half_pos hε).le (norm_nonneg h₁))
    fun h₂ ↦ ?_
  rw [ContinuousMap.norm_le _
    (mul_nonneg (mul_nonneg (half_pos hε).le (norm_nonneg h₁)) (norm_nonneg h₂))]
  intro t
  have heq : ((nemytskiiSecondDeriv F hF2_cont w' - nemytskiiSecondDeriv F hF2_cont w) h₁ h₂) t =
      (fderiv ℝ (fderiv ℝ F) (w' t) - fderiv ℝ (fderiv ℝ F) (w t)) (h₁ t) (h₂ t) := by
    rw [_root_.sub_apply, _root_.sub_apply, ContinuousMap.sub_apply,
      nemytskiiSecondDeriv_apply, nemytskiiSecondDeriv_apply, _root_.sub_apply,
      _root_.sub_apply]
  have hdist : dist (w' t) (w t) < δ := (ContinuousMap.dist_apply_le_dist t).trans_lt hw'
  have h2_lt : ‖fderiv ℝ (fderiv ℝ F) (w' t) - fderiv ℝ (fderiv ℝ F) (w t)‖ ≤ ε / 2 := by
    rw [← dist_eq_norm]
    exact (hball t (w' t) hdist).le
  rw [heq]
  calc ‖(fderiv ℝ (fderiv ℝ F) (w' t) - fderiv ℝ (fderiv ℝ F) (w t)) (h₁ t) (h₂ t)‖
      ≤ ‖(fderiv ℝ (fderiv ℝ F) (w' t) - fderiv ℝ (fderiv ℝ F) (w t)) (h₁ t)‖ * ‖h₂ t‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ F) (w' t) - fderiv ℝ (fderiv ℝ F) (w t)‖ * ‖h₁ t‖) * ‖h₂ t‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ (ε / 2 * ‖h₁‖) * ‖h₂‖ :=
        mul_le_mul (mul_le_mul h2_lt (h₁.norm_coe_le_norm t) (norm_nonneg _) (half_pos hε).le)
          (h₂.norm_coe_le_norm t) (norm_nonneg _)
          (mul_nonneg (half_pos hε).le (norm_nonneg h₁))

end DataSolutionC2

section BanachIFT

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private def semigroupOrbitCLM (S : StronglyContinuousSemigroup X) (T : ℝ) (_hT : 0 ≤ T) :
    X →L[ℝ] C(Icc (0 : ℝ) T, X) :=
  let ωM := S.existsGrowthBound
  let CS := ωM.choose_spec.choose * Real.exp (max ωM.choose 0 * T)
  LinearMap.mkContinuous
    { toFun := fun Ψ ↦
        ⟨fun t ↦ S.realOperator t.1 Ψ,
          (S.continuous_realOperator_apply Ψ).comp continuous_subtype_val⟩
      map_add' := fun Ψ₁ Ψ₂ ↦ by ext t; simp [map_add]
      map_smul' := fun r Ψ ↦ by ext t; simp [map_smul] }
    CS fun Ψ ↦ by
      have hCS : 0 ≤ CS := mul_nonneg (zero_le_one.trans ωM.choose_spec.choose_spec.one_le)
        (Real.exp_nonneg _)
      rw [ContinuousMap.norm_le _ (mul_nonneg hCS (norm_nonneg Ψ))]
      intro t
      exact ((S.realOperator t.1).le_opNorm Ψ).trans
        (mul_le_mul_of_nonneg_right
          (ωM.choose_spec.choose_spec.norm_le_mul_exp_max_zero_mul_of_le t.2.1 t.2.2)
          (norm_nonneg Ψ))

private lemma semigroupOrbitCLM_apply (S : StronglyContinuousSemigroup X) (T : ℝ) (hT : 0 ≤ T)
    (Ψ : X) (t : Icc (0 : ℝ) T) :
    semigroupOrbitCLM S T hT Ψ t = S.realOperator t.1 Ψ :=
  rfl

private def duhamelLinearCLM (S : StronglyContinuousSemigroup X) (T : ℝ) (hT : 0 ≤ T) :
    C(Icc (0 : ℝ) T, X) →L[ℝ] C(Icc (0 : ℝ) T, X) :=
  let ωM := S.existsGrowthBound
  let CS := ωM.choose_spec.choose * Real.exp (max ωM.choose 0 * T)
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ⟨fun t ↦ S.duhamel (fun s ↦ g (clampIcc T hT s)) 0 t.1,
          ((S.continuousOn_duhamel (g.continuous.comp (continuous_clampIcc T hT)).continuousOn
            0).mono Icc_subset_Ici_self).comp_continuous continuous_subtype_val fun t ↦ t.2⟩
      map_add' := fun g₁ g₂ ↦ by
        ext t
        have hc₁ : ContinuousOn (fun s ↦ g₁ (clampIcc T hT s)) (Ici 0) :=
          (g₁.continuous.comp (continuous_clampIcc T hT)).continuousOn
        have hc₂ : ContinuousOn (fun s ↦ g₂ (clampIcc T hT s)) (Ici 0) :=
          (g₂.continuous.comp (continuous_clampIcc T hT)).continuousOn
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        have hadd := S.duhamel_add hc₁ hc₂ 0 0 t.1
        rw [add_zero] at hadd
        exact hadd
      map_smul' := fun r g ↦ by
        ext t
        simp only [RingHom.id_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply]
        have hsm := S.duhamel_smul r (fun s ↦ g (clampIcc T hT s)) 0 t.1
        rw [smul_zero] at hsm
        exact hsm }
    (CS * T) fun g ↦ by
      have hCS : 0 ≤ CS := mul_nonneg (zero_le_one.trans ωM.choose_spec.choose_spec.one_le)
        (Real.exp_nonneg _)
      rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg hCS hT) (norm_nonneg g))]
      intro t
      change ‖S.duhamel (fun s ↦ g (clampIcc T hT s)) 0 t.1‖ ≤ _
      rw [S.duhamel_apply, map_zero, zero_add]
      have hpt : ∀ s ∈ Ioc 0 t.1,
          ‖S.realOperator (t.1 - s) (g (clampIcc T hT s))‖ ≤ CS * ‖g‖ := fun s hs ↦
        ((S.realOperator _).le_opNorm _).trans
          (mul_le_mul
            (ωM.choose_spec.choose_spec.norm_le_mul_exp_max_zero_mul_of_le
              (sub_nonneg.mpr hs.2) (by linarith [hs.1, t.2.2]))
            (g.norm_coe_le_norm _) (norm_nonneg _) hCS)
      have hbd := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume)) hpt
      rw [Real.volume_real_Ioc_of_le t.2.1, sub_zero] at hbd
      exact hbd.trans (by
        calc CS * ‖g‖ * t.1 ≤ CS * ‖g‖ * T :=
              mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg hCS (norm_nonneg g))
          _ = CS * T * ‖g‖ := by ring)

private lemma duhamelLinearCLM_apply (S : StronglyContinuousSemigroup X) (T : ℝ) (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T) :
    duhamelLinearCLM S T hT g t = S.duhamel (fun s ↦ g (clampIcc T hT s)) 0 t.1 :=
  rfl

private lemma norm_pow_volterra_le (S : StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    {ω M : ℝ} (hb : S.HasGrowthBound ω M) (A : C(Icc (0 : ℝ) T, X →L[ℝ] X))
    (n : ℕ) (h : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T) :
    let V : C(Icc (0 : ℝ) T, X) →L[ℝ] C(Icc (0 : ℝ) T, X) :=
      (duhamelLinearCLM S T hT).comp (pointwiseCLM A)
    let CS := M * Real.exp (max ω 0 * T)
    ‖(V ^ n) h t‖ ≤ ((CS * ‖A‖ * t.1) ^ n / (Nat.factorial n : ℝ)) * ‖h‖ := by
  dsimp only
  set V := (duhamelLinearCLM S T hT).comp (pointwiseCLM A)
  set CS : ℝ := M * Real.exp (max ω 0 * T)
  have hCS : 0 ≤ CS := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  induction n generalizing t with
  | zero =>
    simpa only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul] using h.norm_coe_le_norm t
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change ‖duhamelLinearCLM S T hT (pointwiseCLM A ((V ^ n) h)) t‖ ≤ _
    rw [duhamelLinearCLM_apply, S.duhamel_apply, map_zero, zero_add]
    have hcont : ContinuousOn (fun s ↦ (pointwiseCLM A ((V ^ n) h)) (clampIcc T hT s))
        (Icc 0 T) :=
      ((pointwiseCLM A ((V ^ n) h)).continuous.comp (continuous_clampIcc T hT)).continuousOn
    have hint_l : IntegrableOn (fun s ↦ ‖S.realOperator (t.1 - s)
        ((pointwiseCLM A ((V ^ n) h)) (clampIcc T hT s))‖) (Ioc 0 t.1) volume :=
      (integrableOn_Ioc_semigroup hcont t.2).norm
    have hint_r : IntegrableOn
        (fun s ↦ ((CS * ‖A‖) ^ (n + 1) / (Nat.factorial n : ℝ) * ‖h‖) * s ^ n)
        (Ioc 0 t.1) volume :=
      (Continuous.integrableOn_Ioc (f := fun s : ℝ ↦ s ^ n) (by fun_prop)).const_mul _
    calc ‖∫ s in Ioc 0 t.1, S.realOperator (t.1 - s)
          ((pointwiseCLM A ((V ^ n) h)) (clampIcc T hT s))‖
        ≤ ∫ s in Ioc 0 t.1, ‖S.realOperator (t.1 - s)
          ((pointwiseCLM A ((V ^ n) h)) (clampIcc T hT s))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc 0 t.1,
            ((CS * ‖A‖) ^ (n + 1) / (Nat.factorial n : ℝ) * ‖h‖) * s ^ n := by
          refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun s hs ↦ ?_
          have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
          rw [clampIcc_of_mem hT hsIcc, pointwiseCLM_apply]
          have hS : ‖S.realOperator (t.1 - s)‖ ≤ CS :=
            hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2) (by linarith [hs.1, t.2.2])
          have hA : ‖A ⟨s, hsIcc⟩ ((V ^ n) h ⟨s, hsIcc⟩)‖ ≤
              ‖A‖ * (((CS * ‖A‖ * s) ^ n / (Nat.factorial n : ℝ)) * ‖h‖) :=
            ((A ⟨s, hsIcc⟩).le_opNorm _).trans
              (mul_le_mul (A.norm_coe_le_norm _) (ih ⟨s, hsIcc⟩) (norm_nonneg _) (norm_nonneg _))
          calc ‖S.realOperator (t.1 - s) _‖
              ≤ ‖S.realOperator (t.1 - s)‖ * ‖A ⟨s, hsIcc⟩ ((V ^ n) h ⟨s, hsIcc⟩)‖ :=
                (S.realOperator _).le_opNorm _
            _ ≤ CS * (‖A‖ * (((CS * ‖A‖ * s) ^ n / (Nat.factorial n : ℝ)) * ‖h‖)) :=
                mul_le_mul hS hA (norm_nonneg _) hCS
            _ = ((CS * ‖A‖) ^ (n + 1) / (Nat.factorial n : ℝ) * ‖h‖) * s ^ n := by
                rw [mul_pow, pow_succ']; ring
      _ = ((CS * ‖A‖) ^ (n + 1) / (Nat.factorial n : ℝ) * ‖h‖) *
            (t.1 ^ (n + 1) / (n + 1 : ℝ)) := by
          rw [integral_const_mul, integral_Ioc_pow_eq t.2.1 n]
      _ = ((CS * ‖A‖ * t.1) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) * ‖h‖ := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow]
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          field_simp [hn1, hfn]
          ring

private def volterraOneSubEquiv (S : StronglyContinuousSemigroup X) {T : ℝ} (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, X →L[ℝ] X)) :
    C(Icc (0 : ℝ) T, X) ≃L[ℝ] C(Icc (0 : ℝ) T, X) :=
  let V : C(Icc (0 : ℝ) T, X) →L[ℝ] C(Icc (0 : ℝ) T, X) :=
    (duhamelLinearCLM S T hT).comp (pointwiseCLM A)
  have : CompleteSpace C(Icc (0 : ℝ) T, X) := completeSpace_continuousMap_Icc T hT
  have hsum : Summable fun n : ℕ ↦ V ^ n := by
    obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
    set CS : ℝ := M * Real.exp (max ω 0 * T)
    have hCS : 0 ≤ CS := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (CS * ‖A‖ * T)) fun n ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    rw [ContinuousMap.norm_le _ (mul_nonneg (by positivity) (norm_nonneg h))]
    intro t
    have hpt := norm_pow_volterra_le S hT hb A n h t
    have ht_le : (CS * ‖A‖ * t.1) ^ n / (Nat.factorial n : ℝ) ≤
        (CS * ‖A‖ * T) ^ n / (Nat.factorial n : ℝ) := by
      gcongr
      · exact mul_nonneg (mul_nonneg hCS (norm_nonneg _)) t.2.1
      · exact t.2.2
    exact hpt.trans (mul_le_mul_of_nonneg_right ht_le (norm_nonneg h))
  let U : C(Icc (0 : ℝ) T, X) →L[ℝ] C(Icc (0 : ℝ) T, X) := ∑' n : ℕ, V ^ n
  have hVU : V * U = U - 1 := by
    have h1 : V * U = ∑' n : ℕ, V * V ^ n := (hsum.tsum_mul_left V).symm
    have h2 : (∑' n : ℕ, V ^ (n + 1)) = U - 1 := by
      have h0 : U = 1 + ∑' n : ℕ, V ^ (n + 1) := by
        simpa only [pow_zero] using hsum.tsum_eq_zero_add
      exact eq_sub_of_add_eq' h0.symm
    exact h1.trans (by simp only [← pow_succ']; exact h2)
  have hUV : U * V = U - 1 := by
    have h1 : U * V = ∑' n : ℕ, V ^ n * V := (hsum.tsum_mul_right V).symm
    have h2 : (∑' n : ℕ, V ^ (n + 1)) = U - 1 := by
      have h0 : U = 1 + ∑' n : ℕ, V ^ (n + 1) := by
        simpa only [pow_zero] using hsum.tsum_eq_zero_add
      exact eq_sub_of_add_eq' h0.symm
    exact h1.trans (by simp only [← pow_succ]; exact h2)
  { toLinearMap := (1 - V).toLinearMap
    invFun := U
    left_inv := fun g ↦ by
      change (U * (1 - V)) g = g
      rw [mul_sub, mul_one, hUV, sub_sub_cancel, one_apply_eq_self]
    right_inv := fun g ↦ by
      change ((1 - V) * U) g = g
      rw [sub_mul, one_mul, hVU, sub_sub_cancel, one_apply_eq_self]
    continuous_toFun := (1 - V).continuous
    continuous_invFun := U.continuous }

/-- **`C²` data-to-solution regularity**: if `F : X → X` is globally Lipschitz and `ContDiff ℝ 2 F`,
then for any `T ≥ 0` the global mild solution map `semilinearMildSolutionMap S hL hFlip hT` from
`X` to `C([0, T], X)` is of class `C²` (`ContDiff ℝ 2`). -/
theorem contDiff_semilinearMildSolutionMap (S : StronglyContinuousSemigroup X) {F : X → X}
    {L : ℝ} (hL : 0 ≤ L) (hFlip : ∀ x y : X, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hF_cd : ContDiff ℝ 2 F) {T : ℝ} (hT : 0 ≤ T) :
    ContDiff ℝ 2 (semilinearMildSolutionMap S hL hFlip hT) := by
  let E := C(Icc (0 : ℝ) T, X)
  let LS := semigroupOrbitCLM S T hT
  let Duh := duhamelLinearCLM S T hT
  let Nem := nemytskii (α := Icc (0 : ℝ) T) F hF_cd.continuous
  let H : X × E → X × E := fun p ↦ (p.1, p.2 - LS p.1 - Duh (Nem p.2))
  have hNem_cd : ContDiff ℝ 2 Nem := contDiff_nemytskii_of_contDiff F hF_cd
  have hH_cd : ContDiff ℝ 2 H :=
    contDiff_fst.prodMk
      ((contDiff_snd.sub (LS.contDiff.comp contDiff_fst)).sub
        (Duh.contDiff.comp (hNem_cd.comp contDiff_snd)))
  rw [contDiff_iff_contDiffAt]
  intro Ψ₀
  set w₀ : E := semilinearMildSolutionMap S hL hFlip hT Ψ₀
  have hF1_cd : ContDiff ℝ 1 (fderiv ℝ F) :=
    (contDiff_succ_iff_fderiv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) F from hF_cd)).2.2
  have hF1_cont : Continuous (fderiv ℝ F) := hF_cd.continuous_fderiv (by norm_num)
  let A : C(Icc (0 : ℝ) T, X →L[ℝ] X) :=
    ⟨fun t ↦ fderiv ℝ F (w₀ t), hF1_cont.comp w₀.continuous⟩
  let E_eqv : E ≃L[ℝ] E := volterraOneSubEquiv S hT A
  let DF : E →L[ℝ] E := (E_eqv : E →L[ℝ] E)
  let DF_inv : E →L[ℝ] E := (E_eqv.symm : E →L[ℝ] E)
  have hDF_eq : DF = ContinuousLinearMap.id ℝ E - Duh.comp (nemytskiiDeriv F hF1_cont w₀) := by
    ext g t
    change ((1 - (duhamelLinearCLM S T hT).comp (pointwiseCLM A)) g) t = _
    simp only [_root_.sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousMap.sub_apply]
    rfl
  let D_cle : (X × E) ≃L[ℝ] (X × E) :=
    { toFun := fun q ↦ (q.1, DF q.2 - LS q.1)
      map_add' := fun q₁ q₂ ↦ by simp [map_add]; abel
      map_smul' := fun r q ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, Prod.smul_mk,
          Prod.mk.injEq, true_and]
        rw [smul_sub]
      invFun := fun q ↦ (q.1, DF_inv (q.2 + LS q.1))
      left_inv := fun q ↦ by
        simp only [DF, DF_inv, ContinuousLinearEquiv.coe_coe, sub_add_cancel,
          E_eqv.symm_apply_apply]
      right_inv := fun q ↦ by
        simp only [DF, DF_inv, ContinuousLinearEquiv.coe_coe, E_eqv.apply_symm_apply,
          add_sub_cancel_right]
      continuous_toFun := continuous_fst.prodMk ((DF.continuous.comp continuous_snd).sub
        (LS.continuous.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk (DF_inv.continuous.comp
        (continuous_snd.add (LS.continuous.comp continuous_fst))) }
  have hH_deriv : HasFDerivAt H (D_cle : (X × E) →L[ℝ] (X × E)) (Ψ₀, w₀) := by
    have h1 : HasFDerivAt (fun p : X × E ↦ p.1) (ContinuousLinearMap.fst ℝ X E) (Ψ₀, w₀) :=
      (ContinuousLinearMap.fst ℝ X E).hasFDerivAt
    have h2a : HasFDerivAt (fun p : X × E ↦ p.2 - LS p.1)
        (ContinuousLinearMap.snd ℝ X E - LS.comp (ContinuousLinearMap.fst ℝ X E)) (Ψ₀, w₀) :=
      (ContinuousLinearMap.snd ℝ X E).hasFDerivAt.sub
        (LS.hasFDerivAt.comp (Ψ₀, w₀) (ContinuousLinearMap.fst ℝ X E).hasFDerivAt)
    have hNem_at : HasFDerivAt Nem (nemytskiiDeriv F hF1_cont w₀) w₀ :=
      (hasFDerivAt_nemytskii_and_deriv F hF_cd hF1_cd w₀).1
    have h2b : HasFDerivAt (fun p : X × E ↦ Duh (Nem p.2))
        ((Duh.comp (nemytskiiDeriv F hF1_cont w₀)).comp (ContinuousLinearMap.snd ℝ X E))
        (Ψ₀, w₀) :=
      HasFDerivAt.comp (f := fun p : X × E ↦ Nem p.2) (g := Duh)
        (g' := Duh) (f' := (nemytskiiDeriv F hF1_cont w₀).comp (ContinuousLinearMap.snd ℝ X E))
        (Ψ₀, w₀) (ContinuousLinearMap.hasFDerivAt Duh)
        (HasFDerivAt.comp (f := fun p : X × E ↦ p.2) (g := Nem)
          (g' := nemytskiiDeriv F hF1_cont w₀) (f' := ContinuousLinearMap.snd ℝ X E)
          (Ψ₀, w₀) hNem_at (ContinuousLinearMap.snd ℝ X E).hasFDerivAt)
    have htot := h1.prodMk (h2a.sub h2b)
    refine htot.congr_fderiv (ContinuousLinearMap.ext fun p ↦ Prod.ext rfl ?_)
    ext t
    change (p.2 - LS p.1 - Duh ((nemytskiiDeriv F hF1_cont w₀) p.2)) t = (DF p.2 - LS p.1) t
    rw [hDF_eq]
    simp only [_root_.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
    abel_nf
  have hHw₀ : H (Ψ₀, w₀) = (Ψ₀, 0) := by
    refine Prod.ext rfl ?_
    obtain ⟨u, hu, hu_eq⟩ := semilinearMildSolutionMap_isMild S hL hFlip hT Ψ₀
    ext t
    change w₀ t - LS Ψ₀ t - Duh (Nem w₀) t = 0
    rw [sub_eq_zero, sub_eq_iff_eq_add]
    have hwt : w₀ t = u t.1 := hu_eq t
    rw [hwt, hu.eq_integral t.2, add_comm, intervalIntegral.integral_of_le t.2.1]
    change (∫ s in Ioc 0 t.1, S.realOperator (t.1 - s) (F (u s))) + S.realOperator t.1 Ψ₀ =
      S.duhamel (fun s ↦ Nem w₀ (clampIcc T hT s)) 0 t.1 + S.realOperator t.1 Ψ₀
    rw [S.duhamel_apply, map_zero, zero_add]
    refine congrArg (fun x ↦ x + S.realOperator t.1 Ψ₀)
      (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
    have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
    rw [clampIcc_of_mem hT hsIcc, nemytskii_apply, hu_eq ⟨s, hsIcc⟩]
  have hH_at : ContDiffAt ℝ 2 H (Ψ₀, w₀) := hH_cd.contDiffAt
  let inv : (X × E) → (X × E) := hH_at.localInverse hH_deriv (by norm_num)
  have hcd_loc : ContDiffAt ℝ 2 inv (Ψ₀, (0 : E)) := by
    simpa only [hHw₀] using hH_at.to_localInverse hH_deriv (by norm_num)
  have hinv_cd : ContDiffAt ℝ 2 (fun Ψ : X ↦ (inv (Ψ, (0 : E))).2) Ψ₀ :=
    contDiffAt_snd.comp _ (hcd_loc.comp Ψ₀ (contDiffAt_id.prodMk contDiffAt_const))
  have hright : ∀ᶠ p in 𝓝 (Ψ₀, (0 : E)), H (inv p) = p := by
    dsimp only [inv, ContDiffAt.localInverse]
    simpa only [hHw₀] using
      (hH_at.hasStrictFDerivAt hH_deriv (by norm_num)).eventually_right_inverse
  have hev_eq : (fun Ψ : X ↦ (inv (Ψ, (0 : E))).2) =ᶠ[𝓝 Ψ₀]
      semilinearMildSolutionMap S hL hFlip hT := by
    have hcont0 : Continuous (fun Ψ : X ↦ (Ψ, (0 : E))) :=
      continuous_id.prodMk continuous_const
    filter_upwards [(hcont0.continuousAt (x := Ψ₀)).eventually hright] with Ψ hΨ
    have hfst : (inv (Ψ, (0 : E))).1 = Ψ := congrArg Prod.fst hΨ
    have hsnd : (inv (Ψ, (0 : E))).2 - LS (inv (Ψ, (0 : E))).1 - Duh (Nem (inv (Ψ, (0 : E))).2) =
        0 := congrArg Prod.snd hΨ
    rw [hfst, sub_eq_zero] at hsnd
    let v := (inv (Ψ, (0 : E))).2
    have hv_mild : FractionalEvolution.IsSemilinearMildSolutionOn S F Ψ T
        (fun s ↦ v (clampIcc T hT s)) := by
      rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
      refine ⟨(v.continuous.comp (continuous_clampIcc T hT)).continuousOn, fun t ht ↦ ?_⟩
      have hpt : v ⟨t, ht⟩ - LS Ψ ⟨t, ht⟩ = Duh (Nem v) ⟨t, ht⟩ :=
        congrArg (fun g : E ↦ g ⟨t, ht⟩) hsnd
      rw [sub_eq_iff_eq_add] at hpt
      rw [clampIcc_of_mem hT ht, hpt, intervalIntegral.integral_of_le ht.1]
      change S.duhamel (fun s ↦ Nem v (clampIcc T hT s)) 0 t + S.realOperator t Ψ =
        S.realOperator t Ψ + ∫ s in Ioc 0 t, S.realOperator (t - s) (F (v (clampIcc T hT s)))
      rw [S.duhamel_apply, map_zero, zero_add, add_comm]
      refine congrArg (fun x ↦ S.realOperator t Ψ + x)
        (setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_)
      have hsIcc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [clampIcc_of_mem hT hsIcc, nemytskii_apply]
    ext t
    rw [(semilinearMildSolutionMap_eq_of_isMild S hL hFlip hT hv_mild t), clampIcc_of_mem hT t.2]
  exact hinv_cd.congr_of_eventuallyEq hev_eq.symm

end BanachIFT

/-! ### 3. Bounded-Perturbation / Equilibrium Transfer and HPW82 Instability Bootstrap -/

section TransferAndHPW82

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- If `S_lin` and `S_free` are strongly continuous semigroups with
`S_lin.generator = (B : X →ₗ[ℝ] X) +ᵥ S_free.generator`, then every `S_lin`-mild solution of
`R` is also an `S_free`-mild solution of `B + R` on `[0, T]`. -/
theorem isSemilinearMildSolutionOn_of_generator_eq_vadd
    {S_lin S_free : StronglyContinuousSemigroup X} {B : X →L[ℝ] X}
    (hgen : S_lin.generator = (B : X →ₗ[ℝ] X) +ᵥ S_free.generator)
    {R : X → X} (hR : Continuous R) {z₀ : X} {T : ℝ} (hT : 0 ≤ T) {z : ℝ → X}
    (hz : FractionalEvolution.IsSemilinearMildSolutionOn S_lin R z₀ T z) :
    FractionalEvolution.IsSemilinearMildSolutionOn S_free (fun w ↦ B w + R w) z₀ T z := by
  let f_ext : ℝ → X := fun s ↦ R (z (clampIcc T hT s))
  have hf_ext_cont : ContinuousOn f_ext (Ici 0) :=
    (hR.comp_continuousOn
      (hz.continuousOn.comp (continuous_subtype_val.comp (continuous_clampIcc T hT)).continuousOn
        fun _ _ ↦ (clampIcc T hT _).2)).mono (subset_univ _)
  let u_ext : ℝ → X := S_lin.duhamel f_ext z₀
  have hu_eq : ∀ s ∈ Icc 0 T, u_ext s = z s := fun s hs ↦ by
    rw [hz.eq_integral hs]
    dsimp only [u_ext]
    rw [S_lin.duhamel_eq_add_intervalIntegral _ _ hs.1]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs.1] at hr
    have hr_mem : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans hs.2⟩
    dsimp only [f_ext]
    rw [clampIcc_of_mem hT hr_mem]
  have hm_lin := S_lin.isInhomogeneousMildSolution_duhamel hf_ext_cont z₀
  have hm_free : IsInhomogeneousMildSolution S_free.generator
      (fun s ↦ B (u_ext s) + f_ext s) z₀ u_ext := by
    rw [isInhomogeneousMildSolution_iff]
    refine ⟨inferInstance, (B.continuous.comp_continuousOn hm_lin.continuousOn).add hf_ext_cont,
      hm_lin.continuousOn, hm_lin.apply_zero, fun t ht ↦ ?_⟩
    have hdom_lin := hm_lin.integral_mem_domain ht
    have hdom_free : (∫ s in Ioc 0 t, u_ext s) ∈ S_free.generator.domain := by
      rwa [← show S_lin.generator.domain = S_free.generator.domain by
        rw [hgen, LinearPMap.vadd_domain]]
    have hvadd : S_lin.generator ⟨∫ s in Ioc 0 t, u_ext s, hdom_lin⟩ =
        B (∫ s in Ioc 0 t, u_ext s) + S_free.generator ⟨∫ s in Ioc 0 t, u_ext s, hdom_free⟩ := by
      have aux : ∀ {A₁ A₂ : X →ₗ.[ℝ] X} (h : A₁ = A₂) {x} (hx₁ : x ∈ A₁.domain)
          (hx₂ : x ∈ A₂.domain), A₁ ⟨x, hx₁⟩ = A₂ ⟨x, hx₂⟩ := fun h _ _ _ ↦ by subst h; rfl
      exact aux hgen hdom_lin (by rw [LinearPMap.vadd_domain]; exact hdom_free)
    have hu_int : IntegrableOn u_ext (Ioc 0 t) volume :=
      ((hm_lin.continuousOn.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hf_int : IntegrableOn f_ext (Ioc 0 t) volume :=
      ((hf_ext_cont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self
    have hB_int : IntegrableOn (fun s ↦ B (u_ext s)) (Ioc 0 t) volume :=
      B.continuous.comp_continuousOn (hm_lin.continuousOn.mono Icc_subset_Ici_self)
        |>.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
    have hmap := hm_lin.map_integral_eq ht
    rw [hvadd, ← B.integral_comp_comm hu_int] at hmap
    refine ⟨hdom_free, ?_⟩
    rw [integral_add hB_int hf_int]
    have hsub : S_free.generator ⟨∫ s in Ioc 0 t, u_ext s, hdom_free⟩ =
        (u_ext t - z₀ - ∫ s in Ioc 0 t, f_ext s) - ∫ s in Ioc 0 t, B (u_ext s) :=
      eq_sub_of_add_eq' hmap
    rw [hsub]
    abel
  rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
  refine ⟨hz.continuousOn, fun t ht ↦ ?_⟩
  have hdu := hm_free.eq_duhamel ht.1
  rw [hu_eq t ht] at hdu
  rw [hdu, S_free.duhamel_eq_add_intervalIntegral _ z₀ ht.1]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  have hs_mem : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  dsimp only [f_ext]
  rw [clampIcc_of_mem hT hs_mem, hu_eq s hs_mem]

/-- Shifting a perturbed mild solution around an equilibrium `Υ ∈ D(S.generator)` satisfying
`S.generator Υ + F Υ = 0` gives an unperturbed mild solution `w(t) = Υ + z(t)`. -/
theorem isSemilinearMildSolutionOn_add_equilibrium
    {S : StronglyContinuousSemigroup X} {F : X → X} (hF : Continuous F)
    {Υ : X} (hΥ : Υ ∈ S.generator.domain) (hstat : S.generator ⟨Υ, hΥ⟩ + F Υ = 0)
    {z₀ : X} {T : ℝ} (_hT : 0 ≤ T) {z : ℝ → X}
    (hz : FractionalEvolution.IsSemilinearMildSolutionOn S (fun w ↦ F (Υ + w) - F Υ) z₀ T z) :
    FractionalEvolution.IsSemilinearMildSolutionOn S F (Υ + z₀) T (fun t ↦ Υ + z t) := by
  have hstat' : S.generator ⟨Υ, hΥ⟩ = -F Υ := eq_neg_of_add_eq_zero_left hstat
  have hm_stat : IsInhomogeneousMildSolution S.generator (fun _ : ℝ ↦ F Υ) Υ (fun _ : ℝ ↦ Υ) := by
    rw [isInhomogeneousMildSolution_iff]
    refine ⟨inferInstance, continuousOn_const, continuousOn_const, rfl, fun t ht ↦ ?_⟩
    have hint_u : ∫ _s in Ioc (0 : ℝ) t, Υ = t • Υ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero]
    have hint_f : ∫ _s in Ioc (0 : ℝ) t, F Υ = t • F Υ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le ht, sub_zero]
    have hmem : (t • Υ) ∈ S.generator.domain := S.generator.domain.smul_mem t hΥ
    have hmem' : (∫ _s in Ioc (0 : ℝ) t, Υ) ∈ S.generator.domain := hint_u.symm ▸ hmem
    refine ⟨hmem', ?_⟩
    have hmk : (⟨∫ _s in Ioc (0 : ℝ) t, Υ, hmem'⟩ : S.generator.domain) = t • ⟨Υ, hΥ⟩ :=
      Subtype.ext hint_u
    rw [hmk, S.generator.map_smul, hstat', sub_self, zero_sub, hint_f, smul_neg]
  have hΥ_eq : ∀ t : ℝ, 0 ≤ t →
      Υ = S.realOperator t Υ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F Υ) := fun t ht ↦ by
    have hdu := hm_stat.eq_duhamel ht
    rwa [S.duhamel_eq_add_intervalIntegral _ Υ ht] at hdu
  rw [FractionalEvolution.isSemilinearMildSolutionOn_iff]
  refine ⟨continuousOn_const.add hz.continuousOn, fun t ht ↦ ?_⟩
  have hlin₁ : ContinuousOn (fun s ↦ S.realOperator (t - s) (F Υ)) (uIcc 0 t) :=
    S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      continuousOn_const
  have hlin₂ : ContinuousOn (fun s ↦ S.realOperator (t - s) (F (Υ + z s) - F Υ)) (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
      (((hF.comp_continuousOn (continuousOn_const.add hz.continuousOn)).sub continuousOn_const).mono
        (Icc_subset_Icc_right ht.2))
  calc Υ + z t
      = (S.realOperator t Υ + ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F Υ)) +
          (S.realOperator t z₀ +
            ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (Υ + z s) - F Υ)) := by
          rw [← hΥ_eq t ht.1, ← hz.eq_integral ht]
    _ = (S.realOperator t Υ + S.realOperator t z₀) +
          ((∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F Υ)) +
            ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (Υ + z s) - F Υ)) := by abel
    _ = S.realOperator t (Υ + z₀) +
          ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (F (Υ + z s)) := by
          rw [← map_add, ← intervalIntegral.integral_add hlin₁.intervalIntegrable
            hlin₂.intervalIntegrable]
          congr 1
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [← map_add, add_sub_cancel]

/-- **HPW82 nonlinear instability bootstrap**: if `S_lin` admits a growing eigenmode
`S_lin(t) e₊ = e^{μ t} e₊` (`e₊ ≠ 0`, `μ > 0`), sharp growth bound `‖S_lin(t)‖ ≤ M₀ e^{μ t}`
(`0 < M₀`), and `R : X → X` is globally Lipschitz and quadratically bounded `‖R w‖ ≤ C_R ‖w‖²`,
then the perturbed mild equation `z' = A_lin z + R(z)` is nonlinearly unstable at `0`. -/
theorem hpw82_nonlinear_instability_of_duhamel_sq (S_lin : StronglyContinuousSemigroup X)
    {R : X → X} {LR CR μ M₀ : ℝ} (hLR : 0 ≤ LR)
    (hRlip : ∀ x y : X, ‖R x - R y‖ ≤ LR * ‖x - y‖)
    (hCR : 0 ≤ CR) (hR_sq : ∀ w : X, ‖R w‖ ≤ CR * ‖w‖ ^ 2)
    (hμ : 0 < μ) (hM₀ : 0 < M₀)
    (hS_bound : ∀ t : ℝ, 0 ≤ t → ‖S_lin.realOperator t‖ ≤ M₀ * Real.exp (μ * t))
    {e_pos : X} (he_ne : e_pos ≠ 0)
    (he_orb : ∀ t : ℝ, 0 ≤ t → S_lin.realOperator t e_pos = Real.exp (μ * t) • e_pos) :
    ∃ ε > 0, ∀ δ > 0, ∃ z₀ : X, ∃ T > 0, ∃ t₀ ∈ Icc 0 T, ∃ z : ℝ → X,
      ‖z₀‖ < δ ∧ FractionalEvolution.IsSemilinearMildSolutionOn S_lin R z₀ T z ∧ ε < ‖z t₀‖ := by
  have hen : 0 < ‖e_pos‖ := norm_pos_iff.mpr he_ne
  set r₀ : ℝ := μ / (16 * M₀ * CR + 1)
  have hr₀ : 0 < r₀ := div_pos hμ (by positivity)
  refine ⟨r₀ / 2, half_pos hr₀, fun δ hδ ↦ ?_⟩
  set θ : ℝ := min (δ / (2 * ‖e_pos‖)) (r₀ / (2 * ‖e_pos‖))
  have hθ : 0 < θ := lt_min (div_pos hδ (by positivity)) (div_pos hr₀ (by positivity))
  set z₀ : X := θ • e_pos
  have hz₀_norm : ‖z₀‖ = θ * ‖e_pos‖ := by rw [norm_smul, Real.norm_of_nonneg hθ.le]
  have hz₀_lt_δ : ‖z₀‖ < δ := by
    rw [hz₀_norm]
    have h1 : θ * ‖e_pos‖ ≤ (δ / (2 * ‖e_pos‖)) * ‖e_pos‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hen.le
    have h2 : (δ / (2 * ‖e_pos‖)) * ‖e_pos‖ = δ / 2 := by field_simp [hen.ne']
    linarith
  have hθ_r₀ : θ * ‖e_pos‖ ≤ r₀ / 2 := by
    have h1 : θ * ‖e_pos‖ ≤ (r₀ / (2 * ‖e_pos‖)) * ‖e_pos‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hen.le
    have h2 : (r₀ / (2 * ‖e_pos‖)) * ‖e_pos‖ = r₀ / 2 := by field_simp [hen.ne']
    linarith
  have hratio : 1 < r₀ / (θ * ‖e_pos‖) := by
    rw [one_lt_div (mul_pos hθ hen)]
    linarith
  set T : ℝ := Real.log (r₀ / (θ * ‖e_pos‖)) / μ
  have hT : 0 < T := div_pos (Real.log_pos hratio) hμ
  have hexpT : θ * ‖e_pos‖ * Real.exp (μ * T) = r₀ := by
    rw [show μ * T = Real.log (r₀ / (θ * ‖e_pos‖)) by dsimp only [T]; field_simp [hμ.ne'],
      Real.exp_log (div_pos hr₀ (mul_pos hθ hen))]
    field_simp [(mul_pos hθ hen).ne']
  obtain ⟨z, hz_mild⟩ := exists_semilinear_mild_solution_global S_lin hLR hRlip z₀ hT.le
  have hR_cont : Continuous R :=
    (LipschitzWith.of_dist_le_mul (K := ⟨LR, hLR⟩) fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact hRlip x y).continuous
  have hz_rem : ∀ t ∈ Icc 0 T,
      (∀ s ∈ Icc 0 t, ‖z s‖ ≤ 2 * (θ * ‖e_pos‖ * Real.exp (μ * s))) →
      ‖z t - Real.exp (μ * t) • z₀‖ ≤ (1 / 4) * (θ * ‖e_pos‖ * Real.exp (μ * t)) := by
    intro t ht hboot
    have hS_z₀ : S_lin.realOperator t z₀ = Real.exp (μ * t) • z₀ := by
      dsimp only [z₀]
      rw [map_smul, he_orb t ht.1, smul_comm]
    rw [hz_mild.eq_integral ht, hS_z₀, add_sub_cancel_left,
      intervalIntegral.integral_of_le ht.1]
    have hcont : ContinuousOn (fun s ↦ S_lin.realOperator (t - s) (R (z s))) (Icc 0 t) :=
      S_lin.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        ((hR_cont.comp_continuousOn hz_mild.continuousOn).mono (Icc_subset_Icc_right ht.2))
    have hint_l : IntegrableOn (fun s ↦ ‖S_lin.realOperator (t - s) (R (z s))‖) (Ioc 0 t)
        volume :=
      (hcont.norm.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hint_r : IntegrableOn (fun s ↦
        (4 * M₀ * CR * (θ * ‖e_pos‖) ^ 2 * Real.exp (μ * t)) * Real.exp (μ * s))
        (Ioc 0 t) volume :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).integrableOn_Ioc
    have hexp_int : ∫ s in Ioc (0 : ℝ) t, Real.exp (μ * s) = (Real.exp (μ * t) - 1) / μ := by
      rw [← intervalIntegral.integral_of_le ht.1]
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun r : ℝ ↦ Real.exp (μ * r) / μ) (Real.exp (μ * s)) s := fun s _ ↦ by
        have hd := (((hasDerivAt_id s).const_mul μ).exp).div_const μ
        refine hd.congr_deriv ?_; simp only [id_eq]; field_simp [hμ.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t),
        mul_zero, Real.exp_zero, sub_div]
    have hbound : ‖∫ s in Ioc 0 t, S_lin.realOperator (t - s) (R (z s))‖ ≤
        (4 * M₀ * CR * (θ * ‖e_pos‖) ^ 2 * Real.exp (μ * t)) * (Real.exp (μ * t) / μ) := by
      calc ‖∫ s in Ioc 0 t, S_lin.realOperator (t - s) (R (z s))‖
          ≤ ∫ s in Ioc 0 t, ‖S_lin.realOperator (t - s) (R (z s))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s in Ioc 0 t,
              (4 * M₀ * CR * (θ * ‖e_pos‖) ^ 2 * Real.exp (μ * t)) * Real.exp (μ * s) := by
            refine setIntegral_mono_on hint_l hint_r measurableSet_Ioc fun s hs ↦ ?_
            have hs_icc : s ∈ Icc 0 t := Ioc_subset_Icc_self hs
            have hzs := hboot s hs_icc
            have hS : ‖S_lin.realOperator (t - s)‖ ≤ M₀ * Real.exp (μ * (t - s)) :=
              hS_bound (t - s) (sub_nonneg.mpr hs.2)
            have hR_val : ‖R (z s)‖ ≤ CR * (2 * (θ * ‖e_pos‖ * Real.exp (μ * s))) ^ 2 :=
              (hR_sq (z s)).trans
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hzs 2) hCR)
            have hexp_eq : Real.exp (μ * (t - s)) * Real.exp (μ * s) ^ 2 =
                Real.exp (μ * t) * Real.exp (μ * s) := by
              rw [sq, ← mul_assoc, ← Real.exp_add]
              congr 1
              ring_nf
            calc ‖S_lin.realOperator (t - s) (R (z s))‖
                ≤ ‖S_lin.realOperator (t - s)‖ * ‖R (z s)‖ := (S_lin.realOperator _).le_opNorm _
              _ ≤ (M₀ * Real.exp (μ * (t - s))) *
                    (CR * (2 * (θ * ‖e_pos‖ * Real.exp (μ * s))) ^ 2) :=
                  mul_le_mul hS hR_val (norm_nonneg _) (by positivity)
              _ = (4 * M₀ * CR * (θ * ‖e_pos‖) ^ 2) *
                    (Real.exp (μ * (t - s)) * Real.exp (μ * s) ^ 2) := by ring
              _ = (4 * M₀ * CR * (θ * ‖e_pos‖) ^ 2 * Real.exp (μ * t)) * Real.exp (μ * s) := by
                  rw [hexp_eq]; ring
        _ = (4 * M₀ * CR * (θ * ‖e_pos‖) ^ 2 * Real.exp (μ * t)) *
              ((Real.exp (μ * t) - 1) / μ) := by rw [integral_const_mul, hexp_int]
        _ ≤ (4 * M₀ * CR * (θ * ‖e_pos‖) ^ 2 * Real.exp (μ * t)) * (Real.exp (μ * t) / μ) := by
            gcongr
            linarith
    have hr_le : θ * ‖e_pos‖ * Real.exp (μ * t) ≤ r₀ := by
      rw [← hexpT]
      gcongr
      exact ht.2
    have hcoeff : 4 * M₀ * CR * (θ * ‖e_pos‖ * Real.exp (μ * t)) / μ ≤ 1 / 4 := by
      have hstep : 4 * M₀ * CR * (θ * ‖e_pos‖ * Real.exp (μ * t)) / μ ≤ 4 * M₀ * CR * r₀ / μ := by
        gcongr
      refine hstep.trans ?_
      have hr0_eq : 4 * M₀ * CR * r₀ / μ = (4 * M₀ * CR) / (16 * M₀ * CR + 1) := by
        dsimp only [r₀]
        field_simp [hμ.ne']
      rw [hr0_eq, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      linarith
    calc ‖∫ s in Ioc 0 t, S_lin.realOperator (t - s) (R (z s))‖
        ≤ (4 * M₀ * CR * (θ * ‖e_pos‖) ^ 2 * Real.exp (μ * t)) * (Real.exp (μ * t) / μ) :=
          hbound
      _ = (4 * M₀ * CR * (θ * ‖e_pos‖ * Real.exp (μ * t)) / μ) *
            (θ * ‖e_pos‖ * Real.exp (μ * t)) := by ring
      _ ≤ (1 / 4) * (θ * ‖e_pos‖ * Real.exp (μ * t)) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
  let A : Set ℝ := {t ∈ Icc 0 T | 2 * (θ * ‖e_pos‖ * Real.exp (μ * t)) ≤ ‖z t‖}
  have hA_bdd : BddBelow A := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hA_empty : A = ∅ := by
    by_contra hne
    have hA_nonempty : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
    have hA_closed : IsClosed A := by
      have hcont_l : ContinuousOn (fun t ↦ 2 * (θ * ‖e_pos‖ * Real.exp (μ * t))) (Icc 0 T) :=
        (continuous_const.mul (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
      have hcont_r : ContinuousOn (fun t ↦ ‖z t‖) (Icc 0 T) := hz_mild.continuousOn.norm
      have heqA : A = {t ∈ Icc 0 T |
          (fun p : ℝ × ℝ ↦ p.1 ≤ p.2) ((fun t ↦ 2 * (θ * ‖e_pos‖ * Real.exp (μ * t))) t, ‖z t‖)} :=
        rfl
      exact (hcont_l.prodMk hcont_r).preimage_isClosed_of_isClosed isClosed_Icc
        OrderClosedTopology.isClosed_le'
    set t_star := sInf A
    have ht_star_mem : t_star ∈ A := hA_closed.csInf_mem hA_nonempty hA_bdd
    have ht_star_icc : t_star ∈ Icc 0 T := ht_star_mem.1
    have h0_not : (0 : ℝ) ∉ A := fun h0 ↦ by
      have hle0 := h0.2
      rw [hz_mild.apply_zero hT.le, hz₀_norm, mul_zero, Real.exp_zero, mul_one] at hle0
      have hpos_tn : 0 < θ * ‖e_pos‖ := mul_pos hθ hen
      linarith
    have ht_star_pos : 0 < t_star := lt_of_le_of_ne ht_star_icc.1 fun h0 ↦ h0_not (h0 ▸ ht_star_mem)
    have hboot : ∀ s ∈ Icc 0 t_star, ‖z s‖ ≤ 2 * (θ * ‖e_pos‖ * Real.exp (μ * s)) := by
      intro s hs
      rcases hs.2.eq_or_lt with rfl | hs_lt
      · have htend : Tendsto (fun r ↦ 2 * (θ * ‖e_pos‖ * Real.exp (μ * r)) - ‖z r‖)
            (𝓝[<] t_star) (𝓝 (2 * (θ * ‖e_pos‖ * Real.exp (μ * t_star)) - ‖z t_star‖)) := by
          have hc : ContinuousWithinAt
              (fun r ↦ 2 * (θ * ‖e_pos‖ * Real.exp (μ * r)) - ‖z r‖) (Icc 0 T) t_star :=
            ((continuous_const.mul (continuous_const.mul
              (Real.continuous_exp.comp
                (continuous_const.mul continuous_id)))).continuousWithinAt.sub
              (hz_mild.continuousOn t_star ht_star_icc).norm)
          rw [← nhdsWithin_Ioo_eq_nhdsLT ht_star_pos]
          refine hc.tendsto.mono_left (nhdsWithin_mono t_star fun r hr ↦ ?_)
          exact ⟨hr.1.le, hr.2.le.trans ht_star_icc.2⟩
        have hev : ∀ᶠ r in 𝓝[<] t_star,
            0 ≤ 2 * (θ * ‖e_pos‖ * Real.exp (μ * r)) - ‖z r‖ := by
          filter_upwards [Ioo_mem_nhdsLT ht_star_pos] with r hr
          have hr_not : r ∉ A := fun hrA ↦ (csInf_le hA_bdd hrA).not_gt hr.2
          have hr_icc : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.le.trans ht_star_icc.2⟩
          have hr_le : ‖z r‖ ≤ 2 * (θ * ‖e_pos‖ * Real.exp (μ * r)) :=
            le_of_not_ge fun hge ↦ hr_not ⟨hr_icc, hge⟩
          linarith
        have hnonneg : 0 ≤ 2 * (θ * ‖e_pos‖ * Real.exp (μ * t_star)) - ‖z t_star‖ :=
          ge_of_tendsto htend hev
        linarith
      · have hs_not : s ∉ A := fun hsA ↦ (csInf_le hA_bdd hsA).not_gt hs_lt
        have hs_icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht_star_icc.2⟩
        exact le_of_not_ge fun hge ↦ hs_not ⟨hs_icc, hge⟩
    have hrem := hz_rem t_star ht_star_icc hboot
    have hz_orb : ‖Real.exp (μ * t_star) • z₀‖ = θ * ‖e_pos‖ * Real.exp (μ * t_star) := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hz₀_norm]; ring
    have hz_le : ‖z t_star‖ ≤ (5 / 4) * (θ * ‖e_pos‖ * Real.exp (μ * t_star)) := by
      have htri : ‖z t_star‖ ≤
          ‖Real.exp (μ * t_star) • z₀‖ + ‖z t_star - Real.exp (μ * t_star) • z₀‖ :=
        norm_le_insert' _ _
      linarith
    have hcontra := ht_star_mem.2
    have hpos_term : 0 < θ * ‖e_pos‖ * Real.exp (μ * t_star) := by positivity
    linarith
  have hbootT : ∀ s ∈ Icc 0 T, ‖z s‖ ≤ 2 * (θ * ‖e_pos‖ * Real.exp (μ * s)) := fun s hs ↦ by
    by_contra hnot
    push Not at hnot
    have hsA : s ∈ A := ⟨hs, hnot.le⟩
    rw [hA_empty] at hsA
    exact hsA
  have hremT := hz_rem T (right_mem_Icc.mpr hT.le) hbootT
  have hz_orbT : ‖Real.exp (μ * T) • z₀‖ = r₀ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hz₀_norm, mul_comm, hexpT]
  rw [hexpT] at hremT
  have hrev : ‖Real.exp (μ * T) • z₀‖ - ‖z T‖ ≤ ‖z T - Real.exp (μ * T) • z₀‖ :=
    (norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _)
  refine ⟨z₀, T, hT, T, right_mem_Icc.mpr hT.le, z, hz₀_lt_δ, hz_mild, ?_⟩
  linarith

end TransferAndHPW82

end Papers.arxiv_2104_09911

end

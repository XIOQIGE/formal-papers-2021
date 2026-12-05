module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.NearestNeighborLLN
public import Papers.arxiv_2109_06958.UpperBoundHelpers

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Chernoff and Conditional Concentration over Rectangle Partitions

This module provides reusable probabilistic concentration tools for Section 5 (`lem:OPT-better` and
`lem:ITP-tight`) of Mathieu and Zhou (`arXiv:2109.06958`):

## Main results

- `chernoff_binomial_measure_le`: two-sided exponential Chernoff bound for empirical counts of a
  measurable event under an `n`-fold product probability measure.
- `rect_family_counts_concentrate_aas`: simultaneous a.a.s. `(1 ± δ)` count concentration across
  `O(√n)` rectangles of area `Ω(n⁻¹/²)` inside `[0, 1]²` (proving `fact:eventE` and the Karp-grid
  count event).
- `expect_tspCost_rect_stretch_bounds`: bi-Lipschitz comparison of expected optimal TSP cost in an
  arbitrary rectangle `R` against a fixed reference rectangle `[0, 1] × [0, h₀]`.
- `sum_tspCost_congruent_rects_aas`: two-sided a.a.s. concentration of the total optimal TSP cost
  summed over `O(√n)` pairwise disjoint congruent rectangles inside `[0, 1]²` around
  `β * √(w * h) * ∑_j √|V ∩ R_j|`.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2109_06958

section PartitionChernoff

/-! ### 1. Product-measure helpers and Chernoff bound -/

theorem measure_finset_sum_apply_pc {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem exp_le_one_add_add_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + t ^ 2 := by
  have hlo : expNegPoly 4 t ≤ Real.exp (-t) := (expNegPoly_bounds 2).1 t ht0
  have hpoly_eq : expNegPoly 4 t = 1 - t + t ^ 2 / 2 - t ^ 3 / 6 := by
    rw [expNegPoly_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    ring
  rw [hpoly_eq] at hlo
  have hpoly_pos : 0 < 1 - t + t ^ 2 / 2 - t ^ 3 / 6 := by
    nlinarith [sq_nonneg t, sq_nonneg (1 - t)]
  have hprod : 1 ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6) * (1 + t + t ^ 2) := by
    have hrem : (1 - t + t ^ 2 / 2 - t ^ 3 / 6) * (1 + t + t ^ 2) - 1 =
        t ^ 2 * (1 / 2 - 2 * t / 3 + t ^ 2 / 3 - t ^ 3 / 6) := by ring
    have hinner : 0 ≤ 1 / 2 - 2 * t / 3 + t ^ 2 / 3 - t ^ 3 / 6 := by nlinarith [sq_nonneg t]
    nlinarith [sq_nonneg t]
  have hmul : (1 - t + t ^ 2 / 2 - t ^ 3 / 6) * Real.exp t ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hlo (Real.exp_pos t).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos t).ne'] at h1
    exact h1
  nlinarith

private theorem exp_neg_le_one_sub_add_half_sq {t : ℝ} (ht0 : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have hhi : Real.exp (-t) ≤ expNegPoly 3 t := (expNegPoly_bounds 1).2 t ht0
  have hpoly_eq : expNegPoly 3 t = 1 - t + t ^ 2 / 2 := by
    rw [expNegPoly_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    ring
  rwa [hpoly_eq] at hhi

private theorem integral_exp_count_pi {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A)
    (s : ℝ) (n : ℕ) :
    ∫ x : Fin n → α,
        Real.exp (s * ((@Finset.filter (Fin n) (fun i ↦ x i ∈ A)
          (Classical.decPred _) Finset.univ).card : ℝ))
        ∂Measure.pi (fun _ : Fin n ↦ ν) =
      (1 + ν.real A * (Real.exp s - 1)) ^ n := by
  classical
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0
    have hcard_split : ∀ (a : α) (y : Fin n → α),
        ((Finset.univ.filter (fun i : Fin (n + 1) ↦ e.symm (a, y) i ∈ A)).card : ℝ) =
          (if a ∈ A then (1 : ℝ) else 0) +
            ((Finset.univ.filter (fun j : Fin n ↦ y j ∈ A)).card : ℝ) := by
      intro a y
      have h0 : e.symm (a, y) 0 = a := by simp [e]
      have hsucc : ∀ j : Fin n, e.symm (a, y) j.succ = y j := fun j ↦ by simp [e]
      have hsum : ((Finset.univ.filter (fun i : Fin (n + 1) ↦ e.symm (a, y) i ∈ A)).card : ℝ) =
          ∑ i : Fin (n + 1), if e.symm (a, y) i ∈ A then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      have hsum2 : ((Finset.univ.filter (fun j : Fin n ↦ y j ∈ A)).card : ℝ) =
          ∑ j : Fin n, if y j ∈ A then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      rw [hsum, hsum2, Fin.sum_univ_succ, h0]
      simp [hsucc]
    have hstep :
        (∫ x : Fin (n + 1) → α,
            Real.exp (s * ((Finset.univ.filter (fun i : Fin (n + 1) ↦ x i ∈ A)).card : ℝ))
            ∂Measure.pi (fun _ : Fin (n + 1) ↦ ν)) =
        ∫ q : α × (Fin n → α),
            Real.exp (s * if q.1 ∈ A then (1 : ℝ) else 0) *
            Real.exp (s * ((Finset.univ.filter (fun j : Fin n ↦ q.2 j ∈ A)).card : ℝ))
            ∂(ν.prod (Measure.pi (fun _ : Fin n ↦ ν))) := by
      rw [← hmp.symm.integral_comp e.symm.measurableEmbedding]
      refine integral_congr_ae (Eventually.of_forall fun ⟨a, y⟩ ↦ ?_)
      change Real.exp
          (s * ((Finset.univ.filter (fun i : Fin (n + 1) ↦ e.symm (a, y) i ∈ A)).card : ℝ)) =
        Real.exp (s * if a ∈ A then (1 : ℝ) else 0) *
        Real.exp (s * ((Finset.univ.filter (fun j : Fin n ↦ y j ∈ A)).card : ℝ))
      rw [hcard_split a y, mul_add, Real.exp_add]
    rw [hstep, MeasureTheory.integral_prod_mul
      (f := fun a : α ↦ Real.exp (s * if a ∈ A then (1 : ℝ) else 0))
      (g := fun y : Fin n → α ↦
        Real.exp (s * ((Finset.univ.filter (fun j : Fin n ↦ y j ∈ A)).card : ℝ))),
      ih, pow_succ']
    congr 1
    have hfun : (fun a : α ↦ Real.exp (s * if a ∈ A then (1 : ℝ) else 0)) =
        fun a ↦ 1 + A.indicator (fun _ ↦ Real.exp s - 1) a := by
      funext a
      by_cases ha : a ∈ A
      · simp [ha]
      · simp [ha]
    rw [hfun, integral_add (integrable_const _) ((integrable_const _).indicator hA),
      integral_const, probReal_univ, one_smul, integral_indicator_const _ hA, smul_eq_mul]

/-- Two-sided exponential Chernoff bound for empirical counts of a measurable event `A` under an
`n`-fold product probability measure (`0 < δ ≤ 1 / 2`). -/
theorem chernoff_binomial_measure_le {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A)
    (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (Measure.pi (fun _ : Fin n ↦ ν)).real
      { x : Fin n → α | δ * ν.real A * (n : ℝ) ≤
        |((@Finset.filter (Fin n) (fun i ↦ x i ∈ A)
          (Classical.decPred _) Finset.univ).card : ℝ) - ν.real A * (n : ℝ)| } ≤
      2 * Real.exp (-(δ ^ 2 / 4) * ν.real A * (n : ℝ)) := by
  classical
  set Q : Measure (Fin n → α) := Measure.pi (fun _ : Fin n ↦ ν)
  have : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  set p : ℝ := ν.real A
  have hp_nn : 0 ≤ p := measureReal_nonneg
  let cnt : (Fin n → α) → ℝ := fun x ↦
    ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ A)).card : ℝ)
  have hcnt_meas : Measurable cnt := by
    have heq : cnt = fun x ↦ ∑ i : Fin n, A.indicator (fun _ ↦ (1 : ℝ)) (x i) := by
      funext x
      dsimp only [cnt]
      rw [← Finset.sum_boole]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : x i ∈ A <;> simp [Set.indicator, hi]
    rw [heq]
    exact Finset.measurable_sum _ fun i _ ↦
      (measurable_const.indicator hA).comp (measurable_pi_apply i)
  have hmarkov : ∀ (s t : ℝ) (S : Set (Fin n → α)), MeasurableSet S →
      (∀ x ∈ S, t ≤ Real.exp (s * cnt x)) → 0 < t →
      Q.real S ≤ (1 + p * (Real.exp s - 1)) ^ n / t := by
    intro s t S hS hle ht
    have hint_exp : Integrable (fun x ↦ Real.exp (s * cnt x)) Q := by
      have hbd : ∀ x, ‖Real.exp (s * cnt x)‖ ≤ Real.exp (|s| * (n : ℝ)) := fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        apply Real.exp_le_exp.mpr
        have hc_le : cnt x ≤ (n : ℝ) := by
          dsimp only [cnt]
          have h1 : (Finset.univ.filter (fun i : Fin n ↦ x i ∈ A)).card ≤ n :=
            (Finset.card_filter_le _ _).trans (by simp)
          exact_mod_cast h1
        have hc_nn : 0 ≤ cnt x := Nat.cast_nonneg _
        have h1 : s * cnt x ≤ |s| * cnt x := mul_le_mul_of_nonneg_right (le_abs_self s) hc_nn
        have h2 : |s| * cnt x ≤ |s| * (n : ℝ) := mul_le_mul_of_nonneg_left hc_le (abs_nonneg s)
        linarith
      exact Integrable.of_bound (Real.continuous_exp.measurable.comp
        (measurable_const.mul hcnt_meas)).aestronglyMeasurable (Real.exp (|s| * (n : ℝ)))
        (Eventually.of_forall hbd)
    have hmono : (∫ x, S.indicator (fun _ ↦ t) x ∂Q) ≤ ∫ x, Real.exp (s * cnt x) ∂Q := by
      refine integral_mono ((integrable_const t).indicator hS) hint_exp fun x ↦ ?_
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]; exact hle x hx
      · rw [Set.indicator_of_notMem hx]; exact (Real.exp_pos _).le
    rw [integral_indicator_const _ hS, smul_eq_mul, integral_exp_count_pi ν hA s n] at hmono
    exact (le_div_iff₀ ht).mpr hmono
  let S_hi : Set (Fin n → α) := { x | (1 + δ) * p * (n : ℝ) ≤ cnt x }
  let S_lo : Set (Fin n → α) := { x | cnt x ≤ (1 - δ) * p * (n : ℝ) }
  have hShi_meas : MeasurableSet S_hi := measurableSet_le measurable_const hcnt_meas
  have hSlo_meas : MeasurableSet S_lo := measurableSet_le hcnt_meas measurable_const
  have hhi_bd : Q.real S_hi ≤ Real.exp (-(δ ^ 2 / 4) * p * (n : ℝ)) := by
    set s := δ / 2
    have hs0 : 0 ≤ s := by dsimp only [s]; linarith
    have hs1 : s ≤ 1 / 2 := by dsimp only [s]; linarith
    have h1 := hmarkov s (Real.exp (s * ((1 + δ) * p * (n : ℝ)))) S_hi hShi_meas
      (fun x hx ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs0)) (Real.exp_pos _)
    have hexp_s : Real.exp s - 1 ≤ s + s ^ 2 := by linarith [exp_le_one_add_add_sq hs0 hs1]
    have hbase : 1 + p * (Real.exp s - 1) ≤ Real.exp (p * (s + s ^ 2)) := by
      have h2 : 1 + p * (Real.exp s - 1) ≤ 1 + p * (s + s ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hexp_s hp_nn]
      exact h2.trans (by linarith [Real.add_one_le_exp (p * (s + s ^ 2))])
    have hbase_nn : 0 ≤ 1 + p * (Real.exp s - 1) := by
      have : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs0]
      positivity
    have hpow : (1 + p * (Real.exp s - 1)) ^ n ≤ Real.exp ((n : ℝ) * (p * (s + s ^ 2))) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ hbase_nn hbase n
    calc Q.real S_hi
        ≤ (1 + p * (Real.exp s - 1)) ^ n / Real.exp (s * ((1 + δ) * p * (n : ℝ))) := h1
      _ ≤ Real.exp ((n : ℝ) * (p * (s + s ^ 2))) / Real.exp (s * ((1 + δ) * p * (n : ℝ))) :=
          div_le_div_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * (p * (s + s ^ 2)) - s * ((1 + δ) * p * (n : ℝ))) :=
          (Real.exp_sub _ _).symm
      _ = Real.exp (-(δ ^ 2 / 4) * p * (n : ℝ)) := by
          congr 1; dsimp only [s]; ring
  have hlo_bd : Q.real S_lo ≤ Real.exp (-(δ ^ 2 / 4) * p * (n : ℝ)) := by
    set s := δ / 2
    have hs0 : 0 ≤ s := by dsimp only [s]; linarith
    have h1 := hmarkov (-s) (Real.exp (-s * ((1 - δ) * p * (n : ℝ)))) S_lo hSlo_meas
      (fun x hx ↦ by
        have hx' : cnt x ≤ (1 - δ) * p * (n : ℝ) := hx
        exact Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _)
    have hexp_ns : Real.exp (-s) - 1 ≤ -s + s ^ 2 / 2 := by
      linarith [exp_neg_le_one_sub_add_half_sq hs0]
    have hbase : 1 + p * (Real.exp (-s) - 1) ≤ Real.exp (p * (-s + s ^ 2 / 2)) := by
      have h2 : 1 + p * (Real.exp (-s) - 1) ≤ 1 + p * (-s + s ^ 2 / 2) := by
        linarith [mul_le_mul_of_nonneg_left hexp_ns hp_nn]
      exact h2.trans (by linarith [Real.add_one_le_exp (p * (-s + s ^ 2 / 2))])
    have hbase_nn : 0 ≤ 1 + p * (Real.exp (-s) - 1) := by
      have hp1 : p ≤ 1 := measureReal_le_one ν A
      have he_nn : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
      nlinarith
    have hpow :
        (1 + p * (Real.exp (-s) - 1)) ^ n ≤ Real.exp ((n : ℝ) * (p * (-s + s ^ 2 / 2))) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ hbase_nn hbase n
    calc Q.real S_lo
        ≤ (1 + p * (Real.exp (-s) - 1)) ^ n / Real.exp (-s * ((1 - δ) * p * (n : ℝ))) := h1
      _ ≤ Real.exp ((n : ℝ) * (p * (-s + s ^ 2 / 2))) /
            Real.exp (-s * ((1 - δ) * p * (n : ℝ))) :=
          div_le_div_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * (p * (-s + s ^ 2 / 2)) - -s * ((1 - δ) * p * (n : ℝ))) :=
          (Real.exp_sub _ _).symm
      _ ≤ Real.exp (-(δ ^ 2 / 4) * p * (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hnn : 0 ≤ δ ^ 2 * p * (n : ℝ) := by positivity
          dsimp only [s]; linarith
  have hsub : { x : Fin n → α | δ * p * (n : ℝ) ≤ |cnt x - p * (n : ℝ)| } ⊆ S_hi ∪ S_lo := by
    intro x hx
    rw [Set.mem_ofPred_eq, le_abs] at hx
    rcases hx with h1 | h2
    · exact Or.inl (show (1 + δ) * p * (n : ℝ) ≤ cnt x by linarith)
    · exact Or.inr (show cnt x ≤ (1 - δ) * p * (n : ℝ) by linarith)
  have hunion : Q.real (S_hi ∪ S_lo) ≤ Q.real S_hi + Q.real S_lo :=
    measureReal_union_le S_hi S_lo
  have hmono : Q.real { x : Fin n → α | δ * p * (n : ℝ) ≤ |cnt x - p * (n : ℝ)| } ≤
      Q.real (S_hi ∪ S_lo) := measureReal_mono hsub (measure_ne_top Q _)
  linarith

private theorem sample_fin_law_pc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare) (n : ℕ) :
    AEMeasurable (fun ω (i : Fin n) ↦ X i.val ω) P ∧
    P.map (fun ω (i : Fin n) ↦ X i.val ω) =
      Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare) := by
  rw [isUniformIID_iff] at hX
  obtain ⟨_, hInd, hLaw⟩ := hX
  have hmeas : ∀ i : Fin n, AEMeasurable (fun ω ↦ X i.val ω) P := fun i ↦ (hLaw i.val).aemeasurable
  have hmap : P.map (fun ω (i : Fin n) ↦ X i.val ω) =
      Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare) := by
    have hInd_fin : iIndepFun (fun (i : Fin n) ω ↦ X i.val ω) P :=
      hInd.precomp Fin.val_injective
    rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hInd_fin]
    congr 1; funext i
    exact (hLaw i.val).map_eq
  exact ⟨aemeasurable_pi_iff.mpr hmeas, hmap⟩

/-- Pulling back a measurable predicate on `Fin n → Plane` along `fun ω i ↦ X i.val ω` yields a
null-measurable set in `Ω` with the same probability under `P` as under `Measure.pi`. -/
theorem nullMeasurableSet_fin_pullback {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare) (n : ℕ)
    {S : Set (Fin n → Plane)} (hS : MeasurableSet S) :
    NullMeasurableSet ((fun ω (i : Fin n) ↦ X i.val ω) ⁻¹' S) P ∧
    P.real ((fun ω (i : Fin n) ↦ X i.val ω) ⁻¹' S) =
      (Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)).real S := by
  obtain ⟨haem, hmap⟩ := sample_fin_law_pc hX n
  have hnull : NullMeasurableSet ((fun ω (i : Fin n) ↦ X i.val ω) ⁻¹' S) P := by
    refine ((haem.measurable_mk hS).nullMeasurableSet).congr ?_
    filter_upwards [haem.ae_eq_mk] with ω hω
    change (haem.mk _ ω ∈ S) ↔ ((fun i : Fin n ↦ X i.val ω) ∈ S)
    rw [hω]
  have hmeas : P ((fun ω (i : Fin n) ↦ X i.val ω) ⁻¹' S) =
      (Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)) S := by
    rw [← hmap, Measure.map_apply_of_aemeasurable haem hS]
  exact ⟨hnull, by simp only [measureReal_def, hmeas]⟩

/-- Simultaneous a.a.s. `(1 ± δ)` count concentration across `O(√n)` rectangles of area `Ω(n⁻¹/²)`
inside `[0, 1]²`, together with null-measurability of the event sequence. -/
theorem rect_family_counts_concentrate_aas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare)
    (K : ℕ → ℕ) (R : (n : ℕ) → Fin (K n) → Rect)
    {C_K c_A δ : ℝ} (hCK : 0 < C_K) (hcA : 0 < c_A) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hK_le : ∀ᶠ n in atTop, (K n : ℝ) ≤ C_K * Real.sqrt (n : ℝ))
    (hR_sub : ∀ᶠ n in atTop, ∀ j : Fin (K n), (R n j).halfOpen ⊆ unitSquare)
    (hR_area : ∀ᶠ n in atTop, ∀ j : Fin (K n), c_A / Real.sqrt (n : ℝ) ≤ (R n j).area) :
    EventAAS P (fun n ↦ { ω |
      ∀ j : Fin (K n),
        (1 - δ) * (R n j).area * (n : ℝ) <
          ((@Finset.filter Plane (fun p ↦ p ∈ (R n j).halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)).card : ℝ) ∧
        ((@Finset.filter Plane (fun p ↦ p ∈ (R n j).halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)).card : ℝ) <
          (1 + δ) * (R n j).area * (n : ℝ) }) ∧
    (∀ n, NullMeasurableSet { ω |
      ∀ j : Fin (K n),
        (1 - δ) * (R n j).area * (n : ℝ) <
          ((@Finset.filter Plane (fun p ↦ p ∈ (R n j).halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)).card : ℝ) ∧
        ((@Finset.filter Plane (fun p ↦ p ∈ (R n j).halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)).card : ℝ) <
          (1 + δ) * (R n j).area * (n : ℝ) } P) := by
  classical
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  have : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  let goodFin (n : ℕ) : Set (Fin n → Plane) :=
    { x | ∀ j : Fin (K n),
      |((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ) -
        (R n j).area * (n : ℝ)| < δ * (R n j).area * (n : ℝ) }
  have hgoodFin_meas : ∀ n, MeasurableSet (goodFin n) := by
    intro n
    have heq : goodFin n = ⋂ j : Fin (K n),
        { x : Fin n → Plane |
          |((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ) -
            (R n j).area * (n : ℝ)| < δ * (R n j).area * (n : ℝ) } := by
      ext x; simp [goodFin]
    rw [heq]
    refine MeasurableSet.iInter fun j ↦ ?_
    have hcnt : Measurable (fun x : Fin n → Plane ↦
        ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ)) := by
      have hf : (fun x : Fin n → Plane ↦
          ((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ)) =
          fun x ↦ ∑ i : Fin n, (R n j).halfOpen.indicator (fun _ ↦ (1 : ℝ)) (x i) := by
        funext x; rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : x i ∈ (R n j).halfOpen <;> simp [Set.indicator, hi]
      rw [hf]
      exact Finset.measurable_sum _ fun i _ ↦
        (measurable_const.indicator (R n j).measurableSet_halfOpen).comp (measurable_pi_apply i)
    exact measurableSet_lt (continuous_abs.measurable.comp (hcnt.sub measurable_const))
      measurable_const
  let target (n : ℕ) : Set Ω := { ω |
    ∀ j : Fin (K n),
      (1 - δ) * (R n j).area * (n : ℝ) <
        (((sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen)).card : ℝ) ∧
      (((sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen)).card : ℝ) <
        (1 + δ) * (R n j).area * (n : ℝ) }
  have hae_eq : ∀ n, ((fun ω (i : Fin n) ↦ X i.val ω) ⁻¹' goodFin n) =ᵐ[P] target n := by
    intro n
    filter_upwards [ae_injective_sample hX n] with ω hinj
    have hcard_eq : ∀ j : Fin (K n),
        ((sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen)).card =
          (Finset.univ.filter (fun i : Fin n ↦ X i.val ω ∈ (R n j).halfOpen)).card := fun j ↦ by
      have himg : (sampleFinset X n ω).filter (fun p ↦ p ∈ (R n j).halfOpen) =
          (Finset.univ.filter (fun i : Fin n ↦ X i.val ω ∈ (R n j).halfOpen)).image
            (fun i : Fin n ↦ X i.val ω) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          sampleFinset_eq_image_fin]
        constructor
        · rintro ⟨⟨i, rfl⟩, hp⟩; exact ⟨i, hp, rfl⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
      rw [himg, Finset.card_image_of_injective _ hinj]
    simp only [Set.mem_preimage, goodFin, target, Set.mem_ofPred_eq]
    refine forall_congr' fun j ↦ ?_
    rw [hcard_eq j, abs_lt]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hnull : ∀ n, NullMeasurableSet (target n) P := fun n ↦
    (nullMeasurableSet_fin_pullback hX n (hgoodFin_meas n)).1.congr (hae_eq n)
  refine ⟨?_, hnull⟩
  rw [eventAAS_iff]
  set c_exp : ℝ := (δ ^ 2 / 4) * c_A
  have hcexp_pos : 0 < c_exp := by dsimp only [c_exp]; positivity
  have htail_lim : Tendsto (fun n : ℕ ↦
      1 - (2 * C_K * Real.sqrt (n : ℝ)) * Real.exp (-c_exp * Real.sqrt (n : ℝ)))
      atTop (𝓝 1) := by
    have hzero : Tendsto (fun n : ℕ ↦
        (2 * C_K * Real.sqrt (n : ℝ)) * Real.exp (-c_exp * Real.sqrt (n : ℝ)))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (show Tendsto (fun n : ℕ ↦
          4 * C_K / (c_exp ^ 2 * Real.sqrt (n : ℝ))) atTop (𝓝 0) from by
        have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        have hmul := hinv.const_mul (4 * C_K / c_exp ^ 2)
        rw [mul_zero] at hmul
        refine hmul.congr fun n ↦ by ring)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp_ge :
          (c_exp * Real.sqrt (n : ℝ)) ^ 2 / 2 ≤ Real.exp (c_exp * Real.sqrt (n : ℝ)) := by
        have h1 := Real.sum_le_exp_of_nonneg (show 0 ≤ c_exp * Real.sqrt (n : ℝ) by positivity) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at h1
        linarith [show 0 ≤ c_exp * Real.sqrt (n : ℝ) by positivity]
      have hinv_exp : Real.exp (-c_exp * Real.sqrt (n : ℝ)) ≤
          2 / (c_exp * Real.sqrt (n : ℝ)) ^ 2 := by
        rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos (c_exp * Real.sqrt (n : ℝ))).le
        have hmul := inv_mul_cancel₀ (Real.exp_pos (c_exp * Real.sqrt (n : ℝ))).ne'
        have h2 : (c_exp * Real.sqrt (n : ℝ)) ^ 2 / 2 *
            (Real.exp (c_exp * Real.sqrt (n : ℝ)))⁻¹ ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hexp_ge
            (inv_nonneg.mpr (Real.exp_pos (c_exp * Real.sqrt (n : ℝ))).le)
          rwa [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
        linarith
      calc 2 * C_K * Real.sqrt (n : ℝ) * Real.exp (-c_exp * Real.sqrt (n : ℝ))
          ≤ 2 * C_K * Real.sqrt (n : ℝ) * (2 / (c_exp * Real.sqrt (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hinv_exp (by positivity)
        _ = 4 * C_K / (c_exp ^ 2 * Real.sqrt (n : ℝ)) := by
            field_simp [hcexp_pos.ne', hsq_pos.ne']; ring
    simpa using tendsto_const_nhds.sub hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htail_lim tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ measureReal_le_one P (target n))
  filter_upwards [hK_le, hR_sub, hR_area, eventually_ge_atTop 1] with n hKn hsub harea hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hP_eq : P.real (target n) =
      (Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)).real (goodFin n) := by
    have h1 : P (target n) = P ((fun ω (i : Fin n) ↦ X i.val ω) ⁻¹' goodFin n) :=
      (measure_congr (hae_eq n)).symm
    rw [measureReal_def, h1, ← measureReal_def]
    exact (nullMeasurableSet_fin_pullback hX n (hgoodFin_meas n)).2
  rw [hP_eq]
  set Q : Measure (Fin n → Plane) := Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare)
  have : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  have hcompl : 1 - Q.real (goodFin n) = Q.real (goodFin n)ᶜ := by
    rw [probReal_compl_eq_one_sub (hgoodFin_meas n)]
  have hbad_sub : (goodFin n)ᶜ ⊆ ⋃ j : Fin (K n),
      { x : Fin n → Plane | δ * (R n j).area * (n : ℝ) ≤
        |((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ) -
          (R n j).area * (n : ℝ)| } := by
    intro x hx
    simp only [Set.mem_compl_iff, goodFin, Set.mem_ofPred_eq, not_forall, not_lt] at hx
    obtain ⟨j, hj⟩ := hx
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  have hbad_le : Q.real (goodFin n)ᶜ ≤
      ∑ j : Fin (K n), Q.real
        { x : Fin n → Plane | δ * (R n j).area * (n : ℝ) ≤
          |((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ) -
            (R n j).area * (n : ℝ)| } := by
    have h1 : Q.real (goodFin n)ᶜ ≤ Q.real (⋃ j ∈ (Finset.univ : Finset (Fin (K n))),
        { x : Fin n → Plane | δ * (R n j).area * (n : ℝ) ≤
          |((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ) -
            (R n j).area * (n : ℝ)| }) := by
      refine measureReal_mono (fun x hx ↦ ?_) (measure_ne_top Q _)
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hbad_sub hx)
      exact Set.mem_biUnion (Finset.mem_univ j) hj
    exact h1.trans (measureReal_biUnion_finset_le _ _)
  have hterm_le : ∀ j : Fin (K n),
      Q.real { x : Fin n → Plane | δ * (R n j).area * (n : ℝ) ≤
          |((Finset.univ.filter (fun i : Fin n ↦ x i ∈ (R n j).halfOpen)).card : ℝ) -
            (R n j).area * (n : ℝ)| } ≤
        2 * Real.exp (-c_exp * Real.sqrt (n : ℝ)) := by
    intro j
    have harea_eq : (uniformMeasure unitSquare).real (R n j).halfOpen = (R n j).area := by
      rw [measureReal_def, uniformMeasure_unitSquare,
        Measure.restrict_apply (R n j).measurableSet_halfOpen,
        Set.inter_eq_left.mpr (hsub j), (R n j).volume_halfOpen,
        ENNReal.toReal_ofReal (by rw [Rect.area_eq]; exact mul_nonneg (R n j).hw (R n j).hh)]
    have hch := chernoff_binomial_measure_le (uniformMeasure unitSquare)
      (R n j).measurableSet_halfOpen n hδ0 hδ1
    rw [harea_eq] at hch
    refine hch.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have h1 : c_A * Real.sqrt (n : ℝ) ≤ (R n j).area * (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      have ha := harea j
      calc c_A * Real.sqrt (n : ℝ)
          = (c_A / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
            field_simp [hsq_pos.ne']
        _ = (c_A / Real.sqrt (n : ℝ)) * (n : ℝ) := by rw [hsq]
        _ ≤ (R n j).area * (n : ℝ) := mul_le_mul_of_nonneg_right ha (le_of_lt hn_pos)
    dsimp only [c_exp]
    nlinarith [sq_nonneg δ]
  have hsum_bd : Q.real (goodFin n)ᶜ ≤
      (2 * C_K * Real.sqrt (n : ℝ)) * Real.exp (-c_exp * Real.sqrt (n : ℝ)) := by
    calc Q.real (goodFin n)ᶜ
        ≤ ∑ _j : Fin (K n), (2 * Real.exp (-c_exp * Real.sqrt (n : ℝ))) :=
          hbad_le.trans (Finset.sum_le_sum fun j _ ↦ hterm_le j)
      _ = (K n : ℝ) * (2 * Real.exp (-c_exp * Real.sqrt (n : ℝ))) := by simp
      _ ≤ (C_K * Real.sqrt (n : ℝ)) * (2 * Real.exp (-c_exp * Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hKn (by positivity)
      _ = (2 * C_K * Real.sqrt (n : ℝ)) * Real.exp (-c_exp * Real.sqrt (n : ℝ)) := by ring
  linarith

/-! ### 2. Bi-Lipschitz scaling of expected rectangular TSP cost -/

/-- `uniformMeasure R.halfOpen` equals `uniformMeasure R.toSet` for any rectangle. -/
theorem uniformMeasure_rect_halfOpen_eq_toSet (R : Rect) :
    uniformMeasure R.halfOpen = uniformMeasure R.toSet := by
  have hae : (R.halfOpen : Set Plane) =ᵐ[volume] R.toSet := by
    rw [MeasureTheory.ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr R.halfOpen_subset_toSet, measure_empty], ?_⟩
    rw [measure_sdiff R.halfOpen_subset_toSet R.measurableSet_halfOpen.nullMeasurableSet
      (by rw [R.volume_halfOpen]; exact ENNReal.ofReal_ne_top),
      R.volume_toSet, R.volume_halfOpen, tsub_self]
  rw [uniformMeasure_eq, uniformMeasure_eq, R.volume_halfOpen, R.volume_toSet,
    Measure.restrict_congr_set hae]

/-- Bi-Lipschitz scaling comparison of expected optimal TSP cost in an arbitrary rectangle `R`
against the fixed reference rectangle `[0, 1] × [0, h₀]`. -/
theorem expect_tspCost_rect_stretch_bounds {R : Rect} (hw : 0 < R.w) (hh : 0 < R.h)
    {h₀ : ℝ} (hh₀ : 0 < h₀) (r : ℕ) :
    let R₀ : Rect := ⟨0, 1, 0, h₀, zero_le_one, le_of_lt hh₀⟩
    let γ : ℝ := R.w * h₀ / R.h
    R.w * min 1 (1 / γ) *
        (∫ x : Fin r → Plane, tspCostFin r x
          ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure R₀.toSet)) ≤
      (∫ x : Fin r → Plane, tspCostFin r x
        ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure R.halfOpen)) ∧
    (∫ x : Fin r → Plane, tspCostFin r x
      ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure R.halfOpen)) ≤
      R.w * max 1 (1 / γ) *
        (∫ x : Fin r → Plane, tspCostFin r x
          ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure R₀.toSet)) := by
  intro R₀ γ
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  let φ : Plane → Plane := fun p ↦
    WithLp.toLp 2 ![(p 0 - R.x0) / R.w, (p 1 - R.y0) * (h₀ / R.h)]
  let ψ : Plane → Plane := fun q ↦
    WithLp.toLp 2 ![R.x0 + q 0 * R.w, R.y0 + q 1 * (R.h / h₀)]
  have hφ_meas : Measurable φ := by
    have h0 : Measurable (fun p : Plane ↦ (p 0 - R.x0) / R.w) :=
      (((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).sub measurable_const).div_const _
    have h1 : Measurable (fun p : Plane ↦ (p 1 - R.y0) * (h₀ / R.h)) :=
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.measurable).sub measurable_const).mul_const _
    exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> simpa using ‹_›)
  have hφψ : ∀ q : Plane, φ (ψ q) = q := fun q ↦ by
    ext i; fin_cases i
    · change ((R.x0 + q 0 * R.w) - R.x0) / R.w = q 0
      field_simp [hw.ne']; ring
    · change ((R.y0 + q 1 * (R.h / h₀)) - R.y0) * (h₀ / R.h) = q 1
      field_simp [hh.ne', hh₀.ne']; ring
  have hψφ : ∀ p : Plane, ψ (φ p) = p := fun p ↦ by
    ext i; fin_cases i
    · change R.x0 + ((p 0 - R.x0) / R.w) * R.w = p 0
      field_simp [hw.ne']; ring
    · change R.y0 + ((p 1 - R.y0) * (h₀ / R.h)) * (R.h / h₀) = p 1
      field_simp [hh.ne', hh₀.ne']; ring
  have hφ_pre : φ ⁻¹' R₀.toSet = R.toSet := by
    ext p
    simp only [Set.mem_preimage, Rect.mem_toSet_iff, R₀, zero_add, Set.mem_Icc]
    have h0 : φ p 0 = (p 0 - R.x0) / R.w := rfl
    have h1 : φ p 1 = (p 1 - R.y0) * (h₀ / R.h) := rfl
    rw [h0, h1]
    constructor
    · rintro ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩
      refine ⟨⟨by have := (le_div_iff₀ hw).mp ha0; linarith,
          by have := (div_le_iff₀ hw).mp ha1; linarith⟩,
        ⟨by nlinarith [div_pos hh₀ hh], ?_⟩⟩
      have hdiv : (p 1 - R.y0) * (h₀ / R.h) / (h₀ / R.h) ≤ h₀ / (h₀ / R.h) :=
        div_le_div_of_nonneg_right hb1 (by positivity)
      have hl : (p 1 - R.y0) * (h₀ / R.h) / (h₀ / R.h) = p 1 - R.y0 :=
        mul_div_cancel_right₀ _ (div_pos hh₀ hh).ne'
      have hr : h₀ / (h₀ / R.h) = R.h := by field_simp [hh₀.ne', hh.ne']
      linarith
    · rintro ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩
      refine ⟨⟨div_nonneg (by linarith) (le_of_lt hw),
          (div_le_iff₀ hw).mpr (by linarith)⟩,
        ⟨mul_nonneg (by linarith) (by positivity), ?_⟩⟩
      have h2 := mul_le_mul_of_nonneg_right (show p 1 - R.y0 ≤ R.h by linarith)
        (show 0 ≤ h₀ / R.h by positivity)
      have hr : R.h * (h₀ / R.h) = h₀ := by field_simp [hh.ne']
      linarith
  have hmap_u : Measure.map φ (uniformMeasure R.toSet) = uniformMeasure R₀.toSet := by
    let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
    have mp_e := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
    have hvol_map : Measure.map φ volume = ENNReal.ofReal (R.w * R.h / h₀) • volume := by
      let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v ↦
        ![(v 0 - R.x0) / R.w, (v 1 - R.y0) * (h₀ / R.h)]
      have hg_eq : φ = e.symm ∘ g ∘ e := by
        funext p; ext i; fin_cases i <;> rfl
      have hg_vol : Measure.map g volume = ENNReal.ofReal (R.w * R.h / h₀) • volume := by
        have hprod : Measure.map g (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) =
            ENNReal.ofReal (R.w * R.h / h₀) •
              (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) := by
          have hg0 : Measure.map (fun t : ℝ ↦ (t - R.x0) / R.w) volume =
              ENNReal.ofReal R.w • (volume : Measure ℝ) := by
            have hfn : (fun t : ℝ ↦ (t - R.x0) / R.w) =
                (fun u ↦ (1 / R.w) * u) ∘ (fun t ↦ t + (-R.x0)) := by
              funext t; simp; ring
            have hm1 : Measurable (fun u : ℝ ↦ (1 / R.w) * u) :=
              measurable_const.mul measurable_id
            have hm2 : Measurable (fun t : ℝ ↦ t + (-R.x0)) :=
              measurable_id.add measurable_const
            rw [hfn, ← Measure.map_map hm1 hm2,
              MeasureTheory.map_add_right_eq_self (volume : Measure ℝ) (-R.x0),
              Real.map_volume_mul_left (by positivity)]
            simp [abs_of_pos hw]
          have hg1 : Measure.map (fun t : ℝ ↦ (t - R.y0) * (h₀ / R.h)) volume =
              ENNReal.ofReal (R.h / h₀) • (volume : Measure ℝ) := by
            have hfn : (fun t : ℝ ↦ (t - R.y0) * (h₀ / R.h)) =
                (fun u ↦ (h₀ / R.h) * u) ∘ (fun t ↦ t + (-R.y0)) := by
              funext t; simp; ring
            have hm1 : Measurable (fun u : ℝ ↦ (h₀ / R.h) * u) :=
              measurable_const.mul measurable_id
            have hm2 : Measurable (fun t : ℝ ↦ t + (-R.y0)) :=
              measurable_id.add measurable_const
            rw [hfn, ← Measure.map_map hm1 hm2,
              MeasureTheory.map_add_right_eq_self (volume : Measure ℝ) (-R.y0),
              Real.map_volume_mul_left (by positivity)]
            rw [inv_div, abs_of_pos (div_pos hh hh₀)]
          have hg_meas : Measurable g :=
            measurable_pi_iff.mpr fun i ↦ by
              fin_cases i
              · exact ((measurable_pi_apply 0).sub measurable_const).div_const _
              · exact ((measurable_pi_apply 1).sub measurable_const).mul_const _
          set cVol : ℝ≥0∞ := ENNReal.ofReal (R.w * R.h / h₀)
          have hc0 : cVol ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          have hctop : cVol ≠ ∞ := ENNReal.ofReal_ne_top
          have hpi_eq : Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ)) =
              cVol⁻¹ • Measure.map g (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) := by
            refine Measure.pi_eq fun s hs ↦ ?_
            rw [smul_apply, smul_eq_mul, Measure.map_apply hg_meas (MeasurableSet.univ_pi hs)]
            have hpre : g ⁻¹' Set.univ.pi s =
                Set.univ.pi (fun i : Fin 2 ↦
                  if i = 0 then (fun t : ℝ ↦ (t - R.x0) / R.w) ⁻¹' (s 0)
                  else (fun t : ℝ ↦ (t - R.y0) * (h₀ / R.h)) ⁻¹' (s 1)) := by
              ext v
              simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
                Fin.forall_fin_two]
              rfl
            rw [hpre, Measure.pi_pi]
            simp only [Fin.prod_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
            have h0m : volume ((fun t : ℝ ↦ (t - R.x0) / R.w) ⁻¹' s 0) =
                ENNReal.ofReal R.w * volume (s 0) := by
              have h := congrArg (fun m : Measure ℝ ↦ m (s 0)) hg0
              have hm0 : Measurable (fun t : ℝ ↦ (t - R.x0) / R.w) :=
                (measurable_id.sub measurable_const).div_const _
              rw [Measure.map_apply hm0 (hs 0), smul_apply, smul_eq_mul] at h
              exact h
            have h1m : volume ((fun t : ℝ ↦ (t - R.y0) * (h₀ / R.h)) ⁻¹' s 1) =
                ENNReal.ofReal (R.h / h₀) * volume (s 1) := by
              have h := congrArg (fun m : Measure ℝ ↦ m (s 1)) hg1
              have hm1 : Measurable (fun t : ℝ ↦ (t - R.y0) * (h₀ / R.h)) :=
                (measurable_id.sub measurable_const).mul_const _
              rw [Measure.map_apply hm1 (hs 1), smul_apply, smul_eq_mul] at h
              exact h
            rw [h0m, h1m]
            have hc_fac : ENNReal.ofReal R.w * ENNReal.ofReal (R.h / h₀) = cVol := by
              rw [← ENNReal.ofReal_mul (le_of_lt hw)]
              congr 1; ring
            calc cVol⁻¹ * (ENNReal.ofReal R.w * volume (s 0) *
                    (ENNReal.ofReal (R.h / h₀) * volume (s 1)))
                = (cVol⁻¹ * (ENNReal.ofReal R.w * ENNReal.ofReal (R.h / h₀))) *
                    (volume (s 0) * volume (s 1)) := by ring
              _ = (cVol⁻¹ * cVol) * (volume (s 0) * volume (s 1)) := by rw [hc_fac]
              _ = volume (s 0) * volume (s 1) := by rw [ENNReal.inv_mul_cancel hc0 hctop, one_mul]
          calc Measure.map g (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
              = (cVol * cVol⁻¹) •
                  Measure.map g (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) := by
                rw [ENNReal.mul_inv_cancel hc0 hctop, one_smul]
            _ = cVol • (cVol⁻¹ • Measure.map g (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))) :=
                mul_smul _ _ _
            _ = cVol • Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ)) := by rw [← hpi_eq]
        exact hprod
      rw [hg_eq, ← Measure.map_map e.symm.measurable (by
        have hg_m : Measurable g := measurable_pi_iff.mpr fun i ↦ by
          fin_cases i
          · exact ((measurable_pi_apply 0).sub measurable_const).div_const _
          · exact ((measurable_pi_apply 1).sub measurable_const).mul_const _
        exact hg_m.comp e.measurable), ← Measure.map_map (by
          exact measurable_pi_iff.mpr fun i ↦ by
            fin_cases i
            · exact ((measurable_pi_apply 0).sub measurable_const).div_const _
            · exact ((measurable_pi_apply 1).sub measurable_const).mul_const _) e.measurable,
        mp_e.map_eq, hg_vol, Measure.map_smul, mp_e.symm.map_eq]
      exact e.symm.measurable.aemeasurable
    ext B hB
    rw [Measure.map_apply hφ_meas hB, uniformMeasure_eq, uniformMeasure_eq, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.restrict_apply (hφ_meas hB), Measure.restrict_apply hB]
    have hpre_inter : φ ⁻¹' (B ∩ R₀.toSet) = φ ⁻¹' B ∩ R.toSet := by
      rw [Set.preimage_inter, hφ_pre]
    have h1 := congrArg (fun m : Measure Plane ↦ m (B ∩ R₀.toSet)) hvol_map
    rw [Measure.map_apply hφ_meas (hB.inter R₀.measurableSet_toSet), hpre_inter,
      smul_apply, smul_eq_mul] at h1
    rw [h1, R.volume_toSet, R₀.volume_toSet, Rect.area_eq, Rect.area_eq]
    simp only [R₀, one_mul]
    have hc_eq : ENNReal.ofReal (R.w * R.h) =
        ENNReal.ofReal (R.w * R.h / h₀) * ENNReal.ofReal h₀ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hh₀.ne']
    have h0_ne : ENNReal.ofReal (R.w * R.h / h₀) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have htop_ne : ENNReal.ofReal (R.w * R.h / h₀) ≠ ∞ := ENNReal.ofReal_ne_top
    rw [hc_eq, ENNReal.mul_inv (Or.inl h0_ne) (Or.inl htop_ne)]
    calc (ENNReal.ofReal (R.w * R.h / h₀))⁻¹ * (ENNReal.ofReal h₀)⁻¹ *
            (ENNReal.ofReal (R.w * R.h / h₀) * volume (B ∩ R₀.toSet))
        = ((ENNReal.ofReal (R.w * R.h / h₀))⁻¹ * ENNReal.ofReal (R.w * R.h / h₀)) *
            ((ENNReal.ofReal h₀)⁻¹ * volume (B ∩ R₀.toSet)) := by ring
      _ = (ENNReal.ofReal h₀)⁻¹ * volume (B ∩ R₀.toSet) := by
          rw [ENNReal.inv_mul_cancel h0_ne htop_ne, one_mul]
  have hlip_map : ∀ {f : Plane → Plane} {L : ℝ}, 0 ≤ L →
      (∀ p q : Plane, dist (f p) (f q) ≤ L * dist p q) →
      ∀ (x : Fin r → Plane), tspCostFin r (fun i ↦ f (x i)) ≤ L * tspCostFin r x := by
    intro f L hL hlip x
    classical
    rw [tspCostFin_eq, tspCostFin_eq]
    have himg : Finset.univ.image (fun i : Fin r ↦ f (x i)) =
        (Finset.univ.image x).image f := by
      ext q; simp [Finset.mem_image]
    rw [himg]
    obtain ⟨t, ht, hct⟩ := exists_optimal_tspTour (Finset.univ.image x)
    have hcov : ∀ q ∈ (Finset.univ.image x).image f, q ∈ t.map f := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact List.mem_map.mpr ⟨p, ((isTSPTour_iff.mp ht).2 p).2 hp, rfl⟩
    have hpath_le : ∀ l : List Plane, pathCost (l.map f) ≤ L * pathCost l := by
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
        cases as with
        | nil => simp
        | cons b bs =>
          simp only [List.map_cons, pathCost_cons_cons] at ih ⊢
          linarith [hlip a b]
    have hcyc_le : cycleCost (t.map f) ≤ L * cycleCost t := by
      cases t with
      | nil => simp
      | cons a as =>
        cases as with
        | nil => simp
        | cons b bs =>
          simp only [List.map_cons, cycleCost_cons_cons]
          have h1 := hpath_le ((a :: b :: bs) ++ [a])
          simpa only [List.map_append, List.map_cons, List.map_nil] using h1
    exact (tspCost_le_cycleCost_of_subset hcov).trans (hcyc_le.trans (by rw [hct]))
  have hdist_φ : ∀ p q : Plane, dist (φ p) (φ q) ≤ max 1 γ / R.w * dist p q := by
    intro p q
    have hsq : dist (φ p) (φ q) ^ 2 ≤ (max 1 γ / R.w * dist p q) ^ 2 := by
      have hL : dist (φ p) (φ q) ^ 2 =
          ((p 0 - q 0) / R.w) ^ 2 + ((p 1 - q 1) * (h₀ / R.h)) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have h0 : φ p 0 - φ q 0 = (p 0 - q 0) / R.w := by
          change (p 0 - R.x0) / R.w - (q 0 - R.x0) / R.w = _; ring
        have h1 : φ p 1 - φ q 1 = (p 1 - q 1) * (h₀ / R.h) := by
          change (p 1 - R.y0) * (h₀ / R.h) - (q 1 - R.y0) * (h₀ / R.h) = _; ring
        rw [h0, h1]
      have hR : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h1_le : (1 : ℝ) ^ 2 ≤ max 1 γ ^ 2 :=
        sq_le_sq' (by linarith [le_max_left (1 : ℝ) γ]) (le_max_left 1 γ)
      have hγ_le : γ ^ 2 ≤ max 1 γ ^ 2 :=
        sq_le_sq' (by linarith [le_max_right (1 : ℝ) γ]) (le_max_right 1 γ)
      have hrew : ((p 1 - q 1) * (h₀ / R.h)) ^ 2 = (γ / R.w) ^ 2 * (p 1 - q 1) ^ 2 := by
        dsimp only [γ]; field_simp [hw.ne', hh.ne']
      rw [hL, hrew, mul_pow, hR]
      have hrhs_eq : (max 1 γ / R.w) ^ 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) =
          (1 / R.w ^ 2) * (max 1 γ ^ 2 * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)) := by ring
      have hlhs_eq : ((p 0 - q 0) / R.w) ^ 2 + (γ / R.w) ^ 2 * (p 1 - q 1) ^ 2 =
          (1 / R.w ^ 2) * ((p 0 - q 0) ^ 2 + γ ^ 2 * (p 1 - q 1) ^ 2) := by ring
      rw [hrhs_eq, hlhs_eq]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]) (by positivity)
    have hrhs_nn : 0 ≤ max 1 γ / R.w * dist p q :=
      mul_nonneg (div_nonneg (le_trans zero_le_one (le_max_left 1 γ)) (le_of_lt hw)) dist_nonneg
    nlinarith [sq_nonneg (dist (φ p) (φ q) - max 1 γ / R.w * dist p q),
      dist_nonneg (x := φ p) (y := φ q)]
  have hdist_ψ : ∀ p q : Plane, dist (ψ p) (ψ q) ≤ R.w * max 1 (1 / γ) * dist p q := by
    intro p q
    have hsq : dist (ψ p) (ψ q) ^ 2 ≤ (R.w * max 1 (1 / γ) * dist p q) ^ 2 := by
      have hL : dist (ψ p) (ψ q) ^ 2 =
          ((p 0 - q 0) * R.w) ^ 2 + ((p 1 - q 1) * (R.h / h₀)) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have h0 : ψ p 0 - ψ q 0 = (p 0 - q 0) * R.w := by
          change (R.x0 + p 0 * R.w) - (R.x0 + q 0 * R.w) = _; ring
        have h1 : ψ p 1 - ψ q 1 = (p 1 - q 1) * (R.h / h₀) := by
          change (R.y0 + p 1 * (R.h / h₀)) - (R.y0 + q 1 * (R.h / h₀)) = _; ring
        rw [h0, h1]
      have hR : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h1γ_nn : 0 ≤ 1 / γ := by positivity
      have h1_le : (1 : ℝ) ^ 2 ≤ max 1 (1 / γ) ^ 2 :=
        sq_le_sq' (by linarith [le_max_left (1 : ℝ) (1 / γ)]) (le_max_left 1 (1 / γ))
      have hγ_le : (1 / γ) ^ 2 ≤ max 1 (1 / γ) ^ 2 :=
        sq_le_sq' (by linarith [le_max_right (1 : ℝ) (1 / γ)]) (le_max_right 1 (1 / γ))
      have hrew : R.h / h₀ = R.w * (1 / γ) := by
        dsimp only [γ]; field_simp [hw.ne', hh.ne', hh₀.ne']
      rw [hL, hrew, show (R.w * max 1 (1 / γ) * dist p q) ^ 2 =
        R.w ^ 2 * max 1 (1 / γ) ^ 2 * dist p q ^ 2 by ring, hR]
      have hlhs : ((p 0 - q 0) * R.w) ^ 2 + ((p 1 - q 1) * (R.w * (1 / γ))) ^ 2 =
          R.w ^ 2 * ((p 0 - q 0) ^ 2 + (1 / γ) ^ 2 * (p 1 - q 1) ^ 2) := by ring
      rw [hlhs, mul_assoc (R.w ^ 2)]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [h1_le, hγ_le, sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]) (sq_nonneg R.w)
    have hrhs_nn : 0 ≤ R.w * max 1 (1 / γ) * dist p q :=
      mul_nonneg (mul_nonneg (le_of_lt hw) (le_trans zero_le_one (le_max_left 1 (1 / γ))))
        dist_nonneg
    nlinarith [sq_nonneg (dist (ψ p) (ψ q) - R.w * max 1 (1 / γ) * dist p q),
      dist_nonneg (x := ψ p) (y := ψ q)]
  have hmin_eq : R.w * min 1 (1 / γ) = (max 1 γ / R.w)⁻¹ := by
    by_cases h1 : (1 : ℝ) ≤ γ
    · rw [max_eq_right h1, min_eq_right ((div_le_one hγ_pos).mpr h1)]
      field_simp [hw.ne', hγ_pos.ne']
    · push Not at h1
      rw [max_eq_left (le_of_lt h1), min_eq_left (le_of_lt ((one_lt_div hγ_pos).mpr h1))]
      field_simp [hw.ne']
  have hpt_lo : ∀ x : Fin r → Plane,
      R.w * min 1 (1 / γ) * tspCostFin r (fun i ↦ φ (x i)) ≤ tspCostFin r x := by
    intro x
    have h1 := hlip_map (div_nonneg (le_trans zero_le_one (le_max_left 1 γ)) (le_of_lt hw))
      hdist_φ x
    have hpos : 0 < max 1 γ / R.w := div_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 γ)) hw
    rw [hmin_eq, inv_mul_le_iff₀ hpos]
    exact h1
  have hpt_hi : ∀ x : Fin r → Plane,
      tspCostFin r x ≤ R.w * max 1 (1 / γ) * tspCostFin r (fun i ↦ φ (x i)) := by
    intro x
    have h1 := hlip_map (mul_nonneg (le_of_lt hw) (le_trans zero_le_one (le_max_left 1 (1 / γ))))
      hdist_ψ (fun i ↦ φ (x i))
    simpa only [hψφ] using h1
  have hprobR : IsProbabilityMeasure (uniformMeasure R.toSet) :=
    isProbabilityMeasure_uniformMeasure
      (by rw [R.volume_toSet, Rect.area_eq]; exact (ENNReal.ofReal_pos.mpr (mul_pos hw hh)).ne')
      (by rw [R.volume_toSet]; exact ENNReal.ofReal_ne_top)
  have hprobR0 : IsProbabilityMeasure (uniformMeasure R₀.toSet) :=
    isProbabilityMeasure_uniformMeasure
      (by rw [R₀.volume_toSet, Rect.area_eq]; simp [R₀, (ENNReal.ofReal_pos.mpr hh₀).ne'])
      (by rw [R₀.volume_toSet]; exact ENNReal.ofReal_ne_top)
  have hmap_pi : Measure.map (fun (x : Fin r → Plane) (i : Fin r) ↦ φ (x i))
      (Measure.pi (fun _ : Fin r ↦ uniformMeasure R.toSet)) =
      Measure.pi (fun _ : Fin r ↦ uniformMeasure R₀.toSet) := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    have hm : Measurable (fun (x : Fin r → Plane) (i : Fin r) ↦ φ (x i)) :=
      measurable_pi_iff.mpr fun i ↦ hφ_meas.comp (measurable_pi_apply i)
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : (fun (x : Fin r → Plane) (i : Fin r) ↦ φ (x i)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i ↦ φ ⁻¹' s i) := by
      ext x; simp [Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← hmap_u, Measure.map_apply hφ_meas (hs i)]
  have hint_eq :
      (∫ x : Fin r → Plane, tspCostFin r (fun i ↦ φ (x i))
          ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure R.toSet)) =
      ∫ y : Fin r → Plane, tspCostFin r y
          ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure R₀.toSet) := by
    have hm : Measurable (fun (x : Fin r → Plane) (i : Fin r) ↦ φ (x i)) :=
      measurable_pi_iff.mpr fun i ↦ hφ_meas.comp (measurable_pi_apply i)
    rw [← hmap_pi, integral_map hm.aemeasurable (measurable_tspCostFin r).aestronglyMeasurable]
  have hint_R : Integrable (tspCostFin r)
      (Measure.pi (fun _ : Fin r ↦ uniformMeasure R.toSet)) := by
    set B : ℝ := 3 * Real.sqrt (R.w * R.h * (r : ℝ)) + 3 * R.w + 3 * R.h
    refine Integrable.of_bound (measurable_tspCostFin r).aestronglyMeasurable B ?_
    have hae : ∀ᵐ x : Fin r → Plane ∂Measure.pi (fun _ : Fin r ↦ uniformMeasure R.toSet),
        ∀ i : Fin r, x i ∈ R.toSet := by
      refine ae_all_iff.mpr fun i ↦ ?_
      have h1 : ∀ᵐ p : Plane ∂uniformMeasure R.toSet, p ∈ R.toSet := by
        rw [ae_iff]; change uniformMeasure R.toSet R.toSetᶜ = 0
        rw [uniformMeasure_eq, smul_apply, Measure.restrict_apply R.measurableSet_toSet.compl]
        simp
      exact (measurePreserving_eval (fun _ : Fin r ↦ uniformMeasure R.toSet)
        i).quasiMeasurePreserving.ae h1
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (tspCostFin_nonneg r x), tspCostFin_eq]
    have hle := tspCost_rect_le (R := R) (S := Finset.univ.image x) (fun p hp ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp; exact hx i)
    have hcard : ((Finset.univ.image x).card : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (Finset.card_image_le.trans (by simp))
    have hsq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ R.w * R.h))
    dsimp only [B]; linarith
  have hint_φ : Integrable (fun x : Fin r → Plane ↦ tspCostFin r (fun i ↦ φ (x i)))
      (Measure.pi (fun _ : Fin r ↦ uniformMeasure R.toSet)) := by
    have hm : Measurable (fun (x : Fin r → Plane) (i : Fin r) ↦ φ (x i)) :=
      measurable_pi_iff.mpr fun i ↦ hφ_meas.comp (measurable_pi_apply i)
    refine Integrable.mono' (hint_R.const_mul (max 1 γ / R.w))
      ((measurable_tspCostFin r).comp hm).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (tspCostFin_nonneg r _)]
    exact hlip_map (div_nonneg (le_trans zero_le_one (le_max_left 1 γ)) (le_of_lt hw)) hdist_φ x
  rw [uniformMeasure_rect_halfOpen_eq_toSet R]
  constructor
  · have h1 := integral_mono (hint_φ.const_mul (R.w * min 1 (1 / γ))) hint_R hpt_lo
    rwa [integral_const_mul, hint_eq] at h1
  · have h1 := integral_mono hint_R (hint_φ.const_mul (R.w * max 1 (1 / γ))) hpt_hi
    rwa [integral_const_mul, hint_eq] at h1

/-! ### 3. Multinomial mixture expansion and disjoint-block Chebyshev -/

theorem measure_pi_finset_mixture {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (w : ι → ℝ≥0∞) (μ : ι → Measure α) [∀ j, IsProbabilityMeasure (μ j)]
    [IsProbabilityMeasure (∑ j : ι, w j • μ j)] (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ ∑ j : ι, w j • μ j) =
      ∑ c : Fin n → ι, (∏ i : Fin n, w (c i)) • Measure.pi (fun i : Fin n ↦ μ (c i)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [measure_finset_sum_apply_pc]
  simp_rw [smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin n) (j : ι) ↦ w j * μ j (s i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [measure_finset_sum_apply_pc]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_apply, smul_eq_mul]

theorem disjoint_block_chebyshev {n K : ℕ} (μ : Fin n → Measure Plane)
    [∀ i, IsProbabilityMeasure (μ i)] (c : Fin n → Fin (K + 1))
    (f : Fin K → (Fin n → Plane) → ℝ) {B t : ℝ} (hB : 0 ≤ B) (ht : 0 < t)
    (hf_meas : ∀ j, Measurable (f j))
    (hf_bd : ∀ j x, 0 ≤ f j x ∧ f j x ≤ B)
    (hf_dep : ∀ j x y, (∀ i, c i = j.castSucc → x i = y i) → f j x = f j y) :
    (Measure.pi μ).real
      { x : Fin n → Plane | t ≤ |∑ j : Fin K, (f j x - ∫ y, f j y ∂Measure.pi μ)| } ≤
      (K : ℝ) * B ^ 2 / t ^ 2 := by
  classical
  set Q : Measure (Fin n → Plane) := Measure.pi μ
  have : IsProbabilityMeasure Q := by dsimp only [Q]; infer_instance
  let g : Fin K → (Fin n → Plane) → ℝ := fun j x ↦ f j x - ∫ y, f j y ∂Q
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦ (hf_meas j).sub measurable_const
  have hmean_bd : ∀ j, 0 ≤ ∫ y, f j y ∂Q ∧ ∫ y, f j y ∂Q ≤ B := fun j ↦ by
    have hint_f : Integrable (f j) Q :=
      Integrable.of_bound (hf_meas j).aestronglyMeasurable B
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hf_bd j x).1]; exact (hf_bd j x).2)
    refine ⟨integral_nonneg fun x ↦ (hf_bd j x).1, ?_⟩
    have h1 := integral_mono hint_f (integrable_const B) (fun x ↦ (hf_bd j x).2)
    simpa [integral_const, probReal_univ] using h1
  have hg_bd : ∀ j x, |g j x| ≤ B := fun j x ↦ by
    rw [abs_le]
    exact ⟨by linarith [(hf_bd j x).1, (hmean_bd j).2],
      by linarith [(hf_bd j x).2, (hmean_bd j).1]⟩
  have hg_int : ∀ j, Integrable (g j) Q := fun j ↦
    Integrable.of_bound (hg_meas j).aestronglyMeasurable B
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_bd j x)
  have hg_zero : ∀ j, ∫ x, g j x ∂Q = 0 := fun j ↦ by
    have hint_f : Integrable (f j) Q :=
      Integrable.of_bound (hf_meas j).aestronglyMeasurable B
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hf_bd j x).1]; exact (hf_bd j x).2)
    dsimp only [g]
    rw [integral_sub hint_f (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hcross : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ∫ x, g j₁ x * g j₂ x ∂Q = 0 := by
    intro j₁ j₂ hne
    let P : Fin n → Prop := fun i ↦ c i = j₁.castSucc
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ Plane) P
    have hmp := measurePreserving_piEquivPiSubtypeProd (μ := μ) P
    let g₁ : ({ i : Fin n // P i } → Plane) → ℝ := fun u ↦ g j₁ (e.symm (u, fun _ ↦ 0))
    let g₂ : ({ i : Fin n // ¬ P i } → Plane) → ℝ := fun v ↦ g j₂ (e.symm (fun _ ↦ 0, v))
    have hfac1 : ∀ (u : { i : Fin n // P i } → Plane) (v : { i : Fin n // ¬ P i } → Plane),
        g j₁ (e.symm (u, v)) = g₁ u := fun u v ↦ by
      dsimp only [g₁, g]
      congr 1
      refine hf_dep j₁ _ _ fun i hi ↦ ?_
      have hiP : P i := hi
      change (Equiv.piEquivPiSubtypeProd P (fun _ ↦ Plane)).symm (u, v) i =
        (Equiv.piEquivPiSubtypeProd P (fun _ ↦ Plane)).symm (u, fun _ ↦ 0) i
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, hiP]
    have hfac2 : ∀ (u : { i : Fin n // P i } → Plane) (v : { i : Fin n // ¬ P i } → Plane),
        g j₂ (e.symm (u, v)) = g₂ v := fun u v ↦ by
      dsimp only [g₂, g]
      congr 1
      refine hf_dep j₂ _ _ fun i hi ↦ ?_
      have hnotP : ¬ P i := fun hP ↦ hne (Fin.castSucc_inj.mp (hP.symm.trans hi))
      change (Equiv.piEquivPiSubtypeProd P (fun _ ↦ Plane)).symm (u, v) i =
        (Equiv.piEquivPiSubtypeProd P (fun _ ↦ Plane)).symm (fun _ ↦ 0, v) i
      simp [Equiv.piEquivPiSubtypeProd_symm_apply, hnotP]
    have hprod_eq : ∫ x, g j₁ x * g j₂ x ∂Q =
        (∫ u, g₁ u ∂Measure.pi (fun i : { i // P i } ↦ μ i.val)) *
        (∫ v, g₂ v ∂Measure.pi (fun i : { i // ¬ P i } ↦ μ i.val)) := by
      rw [← hmp.symm.integral_comp e.symm.measurableEmbedding]
      have heq : (fun q : ({ i // P i } → Plane) × ({ i // ¬ P i } → Plane) ↦
            g j₁ (e.symm q) * g j₂ (e.symm q)) = fun q ↦ g₁ q.1 * g₂ q.2 := by
        funext ⟨u, v⟩; rw [hfac1 u v, hfac2 u v]
      rw [heq, MeasureTheory.integral_prod_mul (f := g₁) (g := g₂)]
    have hg1_zero : ∫ u, g₁ u ∂Measure.pi (fun i : { i // P i } ↦ μ i.val) = 0 := by
      have h1 : ∫ x, g j₁ x ∂Q =
          (∫ u, g₁ u ∂Measure.pi (fun i : { i // P i } ↦ μ i.val)) *
          (∫ _v : { i // ¬ P i } → Plane, (1 : ℝ)
            ∂Measure.pi (fun i : { i // ¬ P i } ↦ μ i.val)) := by
        rw [← hmp.symm.integral_comp e.symm.measurableEmbedding]
        have heq : (fun q : ({ i // P i } → Plane) × ({ i // ¬ P i } → Plane) ↦ g j₁ (e.symm q)) =
            fun q ↦ g₁ q.1 * (1 : ℝ) := by
          funext ⟨u, v⟩; rw [hfac1 u v, mul_one]
        rw [heq, MeasureTheory.integral_prod_mul (f := g₁) (g := fun _ ↦ (1 : ℝ))]
      rw [hg_zero j₁, integral_const, probReal_univ, one_smul, mul_one] at h1
      exact h1.symm
    rw [hprod_eq, hg1_zero, zero_mul]
  have hint_prod : ∀ j₁ j₂ : Fin K, Integrable (fun x ↦ g j₁ x * g j₂ x) Q := fun j₁ j₂ ↦
    Integrable.of_bound ((hg_meas j₁).mul (hg_meas j₂)).aestronglyMeasurable (B ^ 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hg_bd j₁ x) (hg_bd j₂ x) (abs_nonneg _) hB)
  have hint_sum : ∀ (s : Finset (Fin K)) (F : Fin K → (Fin n → Plane) → ℝ),
      (∀ i ∈ s, Integrable (F i) Q) →
      Integrable (fun x ↦ ∑ i ∈ s, F i x) Q ∧
      (∫ x, ∑ i ∈ s, F i x ∂Q) = ∑ i ∈ s, ∫ x, F i x ∂Q := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha_int : Integrable (F a) Q := hF a (Finset.mem_insert_self a s)
      have hs_int := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
      have hfn : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
        funext x; exact Finset.sum_insert ha
      rw [hfn, Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int.1, by rw [integral_add ha_int hs_int.1, hs_int.2]⟩
  have hL2_le : ∫ x, (∑ j : Fin K, g j x) ^ 2 ∂Q ≤ (K : ℝ) * B ^ 2 := by
    have hexp : (fun x ↦ (∑ j : Fin K, g j x) ^ 2) =
        fun x ↦ ∑ j₁ : Fin K, ∑ j₂ : Fin K, g j₁ x * g j₂ x := by
      funext x; rw [sq, Finset.sum_mul_sum]
    have hinner_int : ∀ j₁ : Fin K,
        Integrable (fun x ↦ ∑ j₂ : Fin K, g j₁ x * g j₂ x) Q ∧
        (∫ x, ∑ j₂ : Fin K, g j₁ x * g j₂ x ∂Q) = ∑ j₂ : Fin K, ∫ x, g j₁ x * g j₂ x ∂Q :=
      fun j₁ ↦ hint_sum Finset.univ (fun j₂ x ↦ g j₁ x * g j₂ x) fun j₂ _ ↦ hint_prod j₁ j₂
    rw [hexp, (hint_sum Finset.univ (fun j₁ x ↦ ∑ j₂ : Fin K, g j₁ x * g j₂ x)
      fun j₁ _ ↦ (hinner_int j₁).1).2]
    have hinner : ∀ j₁ : Fin K,
        (∫ x, ∑ j₂ : Fin K, g j₁ x * g j₂ x ∂Q) = ∫ x, g j₁ x * g j₁ x ∂Q := fun j₁ ↦ by
      rw [(hinner_int j₁).2]
      exact Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ hcross j₁ j₂ hne.symm) (by simp)
    simp_rw [hinner]
    have hdiag : ∀ j : Fin K, ∫ x, g j x * g j x ∂Q ≤ B ^ 2 := fun j ↦ by
      have h1 := integral_mono (hint_prod j j) (integrable_const (B ^ 2)) fun x ↦ by
        have habs := hg_bd j x
        rw [← sq, ← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (g j x)]) habs
      simpa [integral_const, probReal_univ] using h1
    calc ∑ j : Fin K, ∫ x, g j x * g j x ∂Q
        ≤ ∑ _j : Fin K, B ^ 2 := Finset.sum_le_sum fun j _ ↦ hdiag j
      _ = (K : ℝ) * B ^ 2 := by simp
  set S : Set (Fin n → Plane) := { x | t ≤ |∑ j : Fin K, g j x| }
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (Finset.measurable_sum _ fun j _ ↦ hg_meas j))
  have hint_sq : Integrable (fun x ↦ (∑ j : Fin K, g j x) ^ 2) Q := by
    have hexp : (fun x ↦ (∑ j : Fin K, g j x) ^ 2) =
        fun x ↦ ∑ j₁ : Fin K, ∑ j₂ : Fin K, g j₁ x * g j₂ x := by
      funext x; rw [sq, Finset.sum_mul_sum]
    rw [hexp]
    exact (hint_sum Finset.univ (fun j₁ x ↦ ∑ j₂ : Fin K, g j₁ x * g j₂ x) fun j₁ _ ↦
      (hint_sum Finset.univ (fun j₂ x ↦ g j₁ x * g j₂ x) fun j₂ _ ↦ hint_prod j₁ j₂).1).1
  have hmarkov : (∫ x, S.indicator (fun _ ↦ t ^ 2) x ∂Q) ≤ ∫ x, (∑ j : Fin K, g j x) ^ 2 ∂Q := by
    refine integral_mono ((integrable_const (t ^ 2)).indicator hS_meas) hint_sq fun x ↦ ?_
    by_cases hx : x ∈ S
    · have hx' : t ≤ |∑ j : Fin K, g j x| := hx
      rw [Set.indicator_of_mem hx, ← sq_abs (∑ j : Fin K, g j x)]
      exact sq_le_sq' (by linarith [abs_nonneg (∑ j : Fin K, g j x)]) hx'
    · rw [Set.indicator_of_notMem hx]
      exact sq_nonneg _
  rw [integral_indicator_const _ hS_meas, smul_eq_mul] at hmarkov
  exact (le_div_iff₀ (sq_pos_of_pos ht)).mpr (hmarkov.trans hL2_le)


end PartitionChernoff

end Papers.arxiv_2109_06958

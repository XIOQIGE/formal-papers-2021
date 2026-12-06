module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami, and
   Sai Sandeep, "Conditional Dichotomy of Boolean Ordered Promise CSPs", lipics-icalp-2021-37,
   DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.37. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2021_37.Shapley
public import Mathlib.Analysis.Calculus.Deriv.Basic
import CslibFrontier.Foundations.BooleanAnalysis.MargulisRusso
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `p`-Biased Analysis, Lemma 10, `p`-Biased Hypercontractivity, and Talagrand's Inequality

Provides the `p`-biased analytical machinery for Section 3:
- `biasedProb` (`P_p(f)`), `criticalProb` (`p_c(f)`), and `thresholdInterval` (`T_ε(f)`,
  Definition 11).
- `poincare_bernoulli`: the `p`-biased Poincaré inequality `P_p(f)(1 - P_p(f)) ≤ p(1 - p) P_p'(f)`.
- `lemma10`: O'Donnell Exercise 8.29(e) (with the sharp hypothesis `ν ≤ 1 / 2`) together with
  `lemma10_counterexample` showing that `ν = 3 / 5` violates the inequality for the 1-bit dictator
  when `ν ≤ 1 / 2` is omitted.
- `pNoiseOp`, `(2, 4)`-hypercontractivity for the `p`-biased noise operator, `{0, 1}`-duality, and
  the `p`-biased Talagrand inequality used to prove Kalai's theorem (Theorem 12) unconditionally.
-/

namespace Papers.lipics_icalp_2021_37

open Finset Cslib.BitString
open scoped BigOperators

public section

/-- The `p`-biased acceptance probability `P_p(f) = 𝔼_{x ~ μ_p}[f(x)]` (Section 3). -/
@[expose] noncomputable def biasedProb {n : ℕ} (f : (Fin n → Bool) → Bool) (p : ℝ) : ℝ :=
  bernoulliAverage p fun x => bitVal ℝ (f x)

/-- Semantic characterization of `biasedProb`. -/
theorem biasedProb_eq_bernoulliAverage {n : ℕ} (f : (Fin n → Bool) → Bool) (p : ℝ) :
    biasedProb f p = bernoulliAverage p fun x => bitVal ℝ (f x) :=
  rfl

theorem biasedProb_continuous {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Continuous (biasedProb f) := by
  unfold biasedProb bernoulliAverage bernoulliWeight
  have hsum : ∀ S : Finset (Fin n → Bool),
      Continuous (fun p : ℝ =>
        ∑ x ∈ S, (∏ i : Fin n, if x i then p else 1 - p) * bitVal ℝ (f x)) := by
    intro S
    refine Finset.induction_on S (by simpa using continuous_const) fun a s ha ih => ?_
    simp_rw [Finset.sum_insert ha]
    refine Continuous.add ?_ ih
    have hprod : ∀ T : Finset (Fin n),
        Continuous (fun p : ℝ => ∏ i ∈ T, if a i then p else 1 - p) := by
      intro T
      refine Finset.induction_on T (by simpa using continuous_const) fun b t hb iht => ?_
      simp_rw [Finset.prod_insert hb]
      refine Continuous.mul ?_ iht
      cases a b
      · simp only [Bool.false_eq_true, ite_false]
        exact continuous_const.sub continuous_id
      · simp only [ite_true]
        exact continuous_id
    exact (hprod Finset.univ).mul continuous_const
  exact hsum Finset.univ

theorem biasedProb_zero {n : ℕ} (f : (Fin n → Bool) → Bool) :
    biasedProb f 0 = bitVal ℝ (f fun _ => false) := by
  unfold biasedProb
  simpa using bernoulliAverage_zero (fun x : Fin n → Bool => bitVal ℝ (f x))

theorem biasedProb_one {n : ℕ} (f : (Fin n → Bool) → Bool) :
    biasedProb f 1 = bitVal ℝ (f fun _ => true) := by
  unfold biasedProb
  have h := bernoulliAverage_one_sub 0 (fun x : Fin n → Bool => bitVal ℝ (f x))
  rw [sub_zero, bernoulliAverage_zero] at h
  simpa using h

theorem biasedProb_mem_Icc {n : ℕ} (f : (Fin n → Bool) → Bool) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : biasedProb f p ∈ Set.Icc 0 1 := by
  unfold biasedProb
  constructor
  · simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0 hp1
      (f := fun _ => (0 : ℝ)) (g := fun x => bitVal ℝ (f x))
      fun x => by cases f x <;> simp
  · simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0 hp1
      (f := fun x => bitVal ℝ (f x)) (g := fun _ => (1 : ℝ))
      fun x => by cases f x <;> simp

theorem biasedProb_hasDerivAt {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f) (p : ℝ) :
    HasDerivAt (biasedProb f) (∑ i : Fin n, pivotalProb f i p) p := by
  refine (hasDerivAt_bernoulliAverage_bitVal_of_monotone hf p).congr_deriv ?_
  refine sum_congr rfl fun i _ => ?_
  rw [pivotalProb_eq_bernoulliAverage]
  congr 1
  funext x
  have hle : f (Function.update x i false) ≤ f (Function.update x i true) :=
    hf (Function.update_mono (by decide))
  revert hle
  cases f (Function.update x i false) <;> cases f (Function.update x i true) <;> simp

theorem biasedProb_monoOn {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f) :
    MonotoneOn (biasedProb f) (Set.Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (biasedProb_continuous f).continuousOn
    (fun p _ => (biasedProb_hasDerivAt hf p).differentiableAt.differentiableWithinAt) ?_
  intro p hp
  rw [interior_Icc] at hp
  rw [(biasedProb_hasDerivAt hf p).deriv]
  refine sum_nonneg fun i _ => ?_
  rw [pivotalProb_eq_bernoulliAverage]
  simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp.1.le hp.2.le
    (f := fun _ => (0 : ℝ)) fun x => by split_ifs <;> norm_num

theorem biasedProb_strictMonoOn {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    (hnc : ∃ x y, f x ≠ f y) : StrictMonoOn (biasedProb f) (Set.Icc 0 1) :=
  strictMonoOn_bernoulliAverage_bitVal_of_monotone hf hnc

/-- For a non-constant monotone `f`, `f (fun _ => false) = false` and `f (fun _ => true) = true`. -/
theorem eval_const_of_monotone_nonconst {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    (hnc : ∃ x y, f x ≠ f y) :
    f (fun _ => false) = false ∧ f (fun _ => true) = true := by
  obtain ⟨x, y, hxy⟩ := hnc
  constructor
  · by_contra h
    have htrue : f (fun _ => false) = true := Bool.eq_true_of_not_eq_false h
    have hxle : true ≤ f x := htrue ▸ hf fun _ => Bool.false_le _
    have hyle : true ≤ f y := htrue ▸ hf fun _ => Bool.false_le _
    have hx : f x = true := by
      cases hfx : f x
      · rw [hfx] at hxle; exact absurd hxle (by decide)
      · rfl
    have hy : f y = true := by
      cases hfy : f y
      · rw [hfy] at hyle; exact absurd hyle (by decide)
      · rfl
    exact hxy (hx.trans hy.symm)
  · by_contra h
    have hfalse : f (fun _ => true) = false := Bool.eq_false_of_not_eq_true h
    have hxle : f x ≤ false := hfalse ▸ hf fun _ => Bool.le_true _
    have hyle : f y ≤ false := hfalse ▸ hf fun _ => Bool.le_true _
    have hx : f x = false := by
      cases hfx : f x
      · rfl
      · rw [hfx] at hxle; exact absurd hxle (by decide)
    have hy : f y = false := by
      cases hfy : f y
      · rfl
      · rw [hfy] at hyle; exact absurd hyle (by decide)
    exact hxy (hx.trans hy.symm)

/-- For a non-constant monotone Boolean function `f` and any `t ∈ [0, 1]`, there is a unique
`p ∈ [0, 1]` with `P_p(f) = t`. -/
theorem existsUnique_biasedProb_eq {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    (hnc : ∃ x y, f x ≠ f y) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ∃! p : ℝ, p ∈ Set.Icc 0 1 ∧ biasedProb f p = t := by
  have ⟨h0, h1⟩ := eval_const_of_monotone_nonconst hf hnc
  have hb0 : biasedProb f 0 = 0 := by rw [biasedProb_zero, h0]; simp
  have hb1 : biasedProb f 1 = 1 := by rw [biasedProb_one, h1]; simp
  have hivt := intermediate_value_Icc (zero_le_one (α := ℝ)) (biasedProb_continuous f).continuousOn
  have ht' : t ∈ Set.Icc (biasedProb f 0) (biasedProb f 1) := by rwa [hb0, hb1]
  obtain ⟨p, hpIcc, hpt⟩ := hivt ht'
  refine ⟨p, ⟨hpIcc, hpt⟩, fun q ⟨hqIcc, hqt⟩ => ?_⟩
  exact (biasedProb_strictMonoOn hf hnc).injOn hqIcc hpIcc (hqt.trans hpt.symm)

/-- Inverse of `p ↦ P_p(f)` on `[0, 1]`: returns the unique `p ∈ [0, 1]` with `P_p(f) = t` when
one exists, and `0` otherwise. -/
noncomputable def invBiasedProb {n : ℕ} (f : (Fin n → Bool) → Bool) (t : ℝ) : ℝ :=
  @dite _ _ (Classical.propDecidable _) (fun h : ∃ p ∈ Set.Icc (0 : ℝ) 1, biasedProb f p = t =>
    h.choose) (fun _ => 0)

theorem invBiasedProb_spec {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    (hnc : ∃ x y, f x ≠ f y) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    invBiasedProb f t ∈ Set.Icc 0 1 ∧ biasedProb f (invBiasedProb f t) = t := by
  have hex : ∃ p ∈ Set.Icc (0 : ℝ) 1, biasedProb f p = t := by
    obtain ⟨p, hp, _⟩ := existsUnique_biasedProb_eq hf hnc ht
    exact ⟨p, hp⟩
  simp only [invBiasedProb, dite_eq_left hex]
  exact hex.choose_spec

theorem invBiasedProb_eq_of_biasedProb_eq {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    (hnc : ∃ x y, f x ≠ f y) {p t : ℝ} (hp : p ∈ Set.Icc 0 1) (hpt : biasedProb f p = t) :
    invBiasedProb f t = p := by
  have ht : t ∈ Set.Icc 0 1 := hpt ▸ biasedProb_mem_Icc f hp.1 hp.2
  have hspec := invBiasedProb_spec hf hnc ht
  exact (biasedProb_strictMonoOn hf hnc).injOn hspec.1 hp (hspec.2.trans hpt.symm)

/-- The critical probability `p_c(f)` of a monotone Boolean function `f` (Section 3): the unique
`p ∈ [0, 1]` with `P_p(f) = 1 / 2`. -/
@[expose] noncomputable def criticalProb {n : ℕ} (f : (Fin n → Bool) → Bool) : ℝ :=
  invBiasedProb f (1 / 2)

/-- Characterization of `criticalProb f` via `invBiasedProb`. -/
theorem criticalProb_eq_invBiasedProb {n : ℕ} (f : (Fin n → Bool) → Bool) :
    criticalProb f = invBiasedProb f (1 / 2) :=
  rfl

/-- **Definition 11.** The `ε`-threshold interval `T_ε(f) = p_2 - p_1`, where `P_{p_1}(f) = ε`
and `P_{p_2}(f) = 1 - ε`. -/
@[expose] noncomputable def thresholdInterval {n : ℕ} (f : (Fin n → Bool) → Bool) (ε : ℝ) : ℝ :=
  invBiasedProb f (1 - ε) - invBiasedProb f ε

/-! ### `p`-biased Poincaré inequality and Lemma 10 -/

/-- Cauchy–Schwarz for `bernoulliAverage`: `(𝔼_p[g])^2 ≤ 𝔼_p[g^2]` for `0 ≤ p ≤ 1`. -/
theorem sq_bernoulliAverage_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : (ι → Bool) → ℝ) :
    bernoulliAverage p g ^ 2 ≤ bernoulliAverage p fun x => g x ^ 2 := by
  have hnn : 0 ≤ bernoulliAverage p fun x => (g x - bernoulliAverage p g) ^ 2 := by
    simpa only [bernoulliAverage_const] using
      bernoulliAverage_mono hp0 hp1 (f := fun _ => (0 : ℝ)) fun x => sq_nonneg _
  have hexp : bernoulliAverage p (fun x => (g x - bernoulliAverage p g) ^ 2) =
      bernoulliAverage p (fun x => g x ^ 2) - bernoulliAverage p g ^ 2 := by
    have h1 : (fun x => (g x - bernoulliAverage p g) ^ 2) =
        fun x => g x ^ 2 - 2 * bernoulliAverage p g * g x + bernoulliAverage p g ^ 2 := by
      funext x; ring
    rw [h1, bernoulliAverage_add, bernoulliAverage_sub, bernoulliAverage_const_mul,
      bernoulliAverage_const]
    ring
  linarith

/-- **`p`-biased Poincaré inequality** for monotone Boolean functions:
`P_p(f)(1 - P_p(f)) ≤ p(1 - p) ∑_i Pr_p[i pivotal]`. -/
theorem poincare_bernoulli {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    biasedProb f p * (1 - biasedProb f p) ≤
      p * (1 - p) * ∑ i : Fin n, pivotalProb f i p := by
  induction n with
  | zero =>
    have hconst : ∀ x : Fin 0 → Bool, f x = f (fun i => i.elim0) := fun x =>
      congrArg f (funext fun i => i.elim0)
    have hval : biasedProb f p = bitVal ℝ (f fun i => i.elim0) := by
      unfold biasedProb
      simp_rw [hconst]
      exact bernoulliAverage_const p _
    rw [hval]
    cases f (fun i => i.elim0) <;> simp
  | succ m ih =>
    let f0 : (Fin m → Bool) → Bool := fun y => f (Fin.cons false y)
    let f1 : (Fin m → Bool) → Bool := fun y => f (Fin.cons true y)
    have hf0 : Monotone f0 := fun x y hxy => hf (by
      intro i; refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simpa using hxy j)
    have hf1 : Monotone f1 := fun x y hxy => hf (by
      intro i; refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simpa using hxy j)
    have hcons_prob : biasedProb f p = (1 - p) * biasedProb f0 p + p * biasedProb f1 p := by
      unfold biasedProb
      exact bernoulliAverage_cons p (fun x => bitVal ℝ (f x))
    -- Variance decomposition: `μ(1 - μ) = (1-p) μ₀(1-μ₀) + p μ₁(1-μ₁) + p(1-p)(μ₁ - μ₀)^2`.
    have hvar : biasedProb f p * (1 - biasedProb f p) =
        (1 - p) * (biasedProb f0 p * (1 - biasedProb f0 p)) +
        p * (biasedProb f1 p * (1 - biasedProb f1 p)) +
        p * (1 - p) * (biasedProb f1 p - biasedProb f0 p) ^ 2 := by
      rw [hcons_prob]; ring
    -- Coordinate `0` contribution: `(μ₁ - μ₀)^2 ≤ pivotalProb f 0 p`.
    have h0_le : (biasedProb f1 p - biasedProb f0 p) ^ 2 ≤ pivotalProb f 0 p := by
      have hdiff : biasedProb f1 p - biasedProb f0 p =
          bernoulliAverage p fun y => bitVal ℝ (f1 y) - bitVal ℝ (f0 y) := by
        unfold biasedProb; rw [bernoulliAverage_sub]
      rw [hdiff]
      have hcs := sq_bernoulliAverage_le hp0 hp1 (fun y => bitVal ℝ (f1 y) - bitVal ℝ (f0 y))
      have hsq_eq : (fun y : Fin m → Bool => (bitVal ℝ (f1 y) - bitVal ℝ (f0 y)) ^ 2) =
          fun y => if f0 y = false ∧ f1 y = true then (1 : ℝ) else 0 := by
        funext y
        have hle : f0 y ≤ f1 y := hf fun i =>
          Fin.cases (by simp only [Fin.cons_zero]; exact Bool.false_le _) (fun _ => le_rfl) i
        revert hle
        cases f0 y <;> cases f1 y <;> simp
      have hpiv0 : pivotalProb f 0 p =
          bernoulliAverage p fun y => if f0 y = false ∧ f1 y = true then (1 : ℝ) else 0 := by
        rw [pivotalProb_eq_bernoulliAverage]
        rw [bernoulliAverage_cons]
        have hu0 : ∀ (b : Bool) (y : Fin m → Bool),
            Function.update (Fin.cons b y : Fin (m + 1) → Bool) 0 false =
              (Fin.cons false y : Fin (m + 1) → Bool) := fun b y => by
          funext i; refine Fin.cases (by simp) (fun j => by simp) i
        have hu1 : ∀ (b : Bool) (y : Fin m → Bool),
            Function.update (Fin.cons b y : Fin (m + 1) → Bool) 0 true =
              (Fin.cons true y : Fin (m + 1) → Bool) := fun b y => by
          funext i; refine Fin.cases (by simp) (fun j => by simp) i
        simp only [hu0, hu1, f0, f1]
        ring
      rw [hsq_eq] at hcs
      rw [hpiv0]
      exact hcs
    -- Tail coordinates `i.succ`: `pivotalProb f i.succ p = (1-p) piv(f0, i) + p piv(f1, i)`.
    have htail : ∀ j : Fin m, pivotalProb f j.succ p =
        (1 - p) * pivotalProb f0 j p + p * pivotalProb f1 j p := fun j => by
      simp only [pivotalProb_eq_bernoulliAverage]
      rw [bernoulliAverage_cons]
      have hu : ∀ (b c : Bool) (y : Fin m → Bool),
          Function.update (Fin.cons b y : Fin (m + 1) → Bool) j.succ c =
            (Fin.cons b (Function.update y j c) : Fin (m + 1) → Bool) :=
        fun b c y => by
          funext i
          refine Fin.cases (by rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; simp)
            (fun k => by by_cases hk : k = j <;> simp [hk]) i
      simp only [hu, f0, f1]
    have hih0 := ih hf0
    have hih1 := ih hf1
    rw [Fin.sum_univ_succ]
    simp_rw [htail, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hp1_nn : 0 ≤ 1 - p := sub_nonneg.2 hp1
    have hprod_nn : 0 ≤ p * (1 - p) := mul_nonneg hp0 hp1_nn
    nlinarith

/-- **Lemma 10** (O'Donnell Exercise 8.29(e), with sharp hypothesis `ν ≤ 1 / 2`):
Let `f` be a non-constant monotone Boolean function with critical probability `p_c ≤ 1 / 2`.
Let `0 < ν ≤ 1 / 2` and `p₁ = p_c / (2 ν)^2`. If `p₁ ≤ 1 / 2`, then `P_{p₁}(f) ≥ 1 - ν`. -/
theorem lemma10 {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    (hnc : ∃ x y, f x ≠ f y) {ν : ℝ} (hν0 : 0 < ν) (hνhalf : ν ≤ 1 / 2)
    (hpc_le : criticalProb f ≤ 1 / 2) (hp1_le : criticalProb f / (2 * ν) ^ 2 ≤ 1 / 2) :
    1 - ν ≤ biasedProb f (criticalProb f / (2 * ν) ^ 2) := by
  set pc := criticalProb f
  set p1 := pc / (2 * ν) ^ 2
  have hspec := invBiasedProb_spec hf hnc (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  have hpc_Icc : pc ∈ Set.Icc 0 1 := hspec.1
  have hpc_val : biasedProb f pc = 1 / 2 := hspec.2
  have ⟨hf0, hf1⟩ := eval_const_of_monotone_nonconst hf hnc
  have hb0 : biasedProb f 0 = 0 := by rw [biasedProb_zero, hf0]; simp
  have hb1 : biasedProb f 1 = 1 := by rw [biasedProb_one, hf1]; simp
  have hpc_pos : 0 < pc := by
    by_contra h
    have h0 : pc = 0 := le_antisymm (not_lt.1 h) hpc_Icc.1
    rw [h0, hb0] at hpc_val
    norm_num at hpc_val
  have hpc_le_p1 : pc ≤ p1 := by
    have h4 : (2 * ν) ^ 2 ≤ 1 := by nlinarith
    have h4pos : 0 < (2 * ν) ^ 2 := by positivity
    rw [le_div_iff₀ h4pos]
    nlinarith
  have hp1_Icc : p1 ∈ Set.Icc 0 1 := ⟨hpc_pos.le.trans hpc_le_p1, hp1_le.trans (by norm_num)⟩
  -- For all `q ∈ [pc, p1]`, we have `0 < q < 1` and `0 < biasedProb f q < 1`.
  have hopen : ∀ q ∈ Set.Icc pc p1,
      0 < q ∧ q < 1 ∧ 0 < biasedProb f q ∧ biasedProb f q < 1 := fun q hq => by
    have hq0 : 0 < q := hpc_pos.trans_le hq.1
    have hq1 : q < 1 := hq.2.trans_lt (hp1_le.trans_lt (by norm_num))
    have hqIcc : q ∈ Set.Icc 0 1 := ⟨hq0.le, hq1.le⟩
    have hlt0 : biasedProb f 0 < biasedProb f q :=
      biasedProb_strictMonoOn hf hnc (by norm_num) hqIcc hq0
    have hlt1 : biasedProb f q < biasedProb f 1 :=
      biasedProb_strictMonoOn hf hnc hqIcc (by norm_num) hq1
    rw [hb0] at hlt0; rw [hb1] at hlt1
    exact ⟨hq0, hq1, hlt0, hlt1⟩
  -- Define `Φ(q) = log(P_q(f) / (1 - P_q(f))) - log(q / (1 - q))` and show `Φ' ≥ 0` on `[pc, p1]`.
  let Φ : ℝ → ℝ := fun q =>
    Real.log (biasedProb f q) - Real.log (1 - biasedProb f q) -
      (Real.log q - Real.log (1 - q))
  have hΦ_deriv : ∀ q ∈ Set.Icc pc p1,
      HasDerivAt Φ
        ((∑ i : Fin n, pivotalProb f i q) / (biasedProb f q * (1 - biasedProb f q)) -
          1 / (q * (1 - q))) q := fun q hq => by
    obtain ⟨hq0, hq1, hP0, hP1⟩ := hopen q hq
    have h1q : 1 - q ≠ 0 := by linarith
    have h1P : 1 - biasedProb f q ≠ 0 := by linarith
    have hdP := biasedProb_hasDerivAt hf q
    have h1 : HasDerivAt (fun x => Real.log (biasedProb f x))
        ((∑ i : Fin n, pivotalProb f i q) / biasedProb f q) q :=
      hdP.log hP0.ne'
    have h2 : HasDerivAt (fun x => Real.log (1 - biasedProb f x))
        (-(∑ i : Fin n, pivotalProb f i q) / (1 - biasedProb f q)) q := by
      simpa using (hdP.const_sub 1).log h1P
    have h3 : HasDerivAt Real.log q⁻¹ q := Real.hasDerivAt_log hq0.ne'
    have h4 : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - q)) q := by
      simpa using ((hasDerivAt_id q).const_sub 1).log h1q
    convert (h1.sub h2).sub (h3.sub h4) using 1
    field_simp
    ring
  have hΦ_mono : MonotoneOn Φ (Set.Icc pc p1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc pc p1)
      (fun q hq => (hΦ_deriv q hq).continuousAt.continuousWithinAt)
      (fun q hq => (hΦ_deriv q (interior_subset hq)).differentiableAt.differentiableWithinAt) ?_
    intro q hq
    have hqIcc : q ∈ Set.Icc pc p1 := interior_subset hq
    obtain ⟨hq0, hq1, hP0, hP1⟩ := hopen q hqIcc
    rw [(hΦ_deriv q hqIcc).deriv]
    have hpoinc := poincare_bernoulli hf hq0.le hq1.le
    have hd1 : 0 < biasedProb f q * (1 - biasedProb f q) := mul_pos hP0 (by linarith)
    have hd2 : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
    rw [sub_nonneg, div_le_div_iff₀ hd2 hd1]
    linarith
  have hle_Φ : Φ pc ≤ Φ p1 := hΦ_mono ⟨le_rfl, hpc_le_p1⟩ ⟨hpc_le_p1, le_rfl⟩ hpc_le_p1
  -- Exponentiate `Φ pc ≤ Φ p1`.
  obtain ⟨hp10, hp11, hP10, hP11⟩ := hopen p1 ⟨hpc_le_p1, le_rfl⟩
  have hlog_lhs : Φ pc = Real.log ((1 - pc) / pc) := by
    simp only [Φ, hpc_val]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, sub_self, zero_sub, neg_sub, ← Real.log_div (by linarith) hpc_pos.ne']
  have hlog_rhs : Φ p1 = Real.log (biasedProb f p1 * (1 - p1) / ((1 - biasedProb f p1) * p1)) := by
    have ha : Real.log (biasedProb f p1) - Real.log (1 - biasedProb f p1) =
        Real.log (biasedProb f p1 / (1 - biasedProb f p1)) :=
      (Real.log_div hP10.ne' (by linarith)).symm
    have hb : Real.log p1 - Real.log (1 - p1) = Real.log (p1 / (1 - p1)) :=
      (Real.log_div hp10.ne' (by linarith)).symm
    simp only [Φ, ha, hb]
    rw [← Real.log_div (div_pos hP10 (by linarith)).ne' (div_pos hp10 (by linarith)).ne']
    congr 1
    field_simp
  rw [hlog_lhs, hlog_rhs] at hle_Φ
  have hratio : (1 - pc) / pc ≤ biasedProb f p1 * (1 - p1) / ((1 - biasedProb f p1) * p1) := by
    have h1 : 0 < (1 - pc) / pc := div_pos (by linarith) hpc_pos
    have h2 : 0 < biasedProb f p1 * (1 - p1) / ((1 - biasedProb f p1) * p1) :=
      div_pos (mul_pos hP10 (by linarith)) (mul_pos (by linarith) hp10)
    rwa [← Real.log_le_log_iff h1 h2]
  -- Deduce `P_{p1}(f) / (1 - P_{p1}(f)) ≥ p1 / pc = 1 / (4 ν^2) ≥ (1 - ν) / ν`.
  have hstep1 : p1 / pc ≤ biasedProb f p1 / (1 - biasedProb f p1) := by
    have h1m : 1 - p1 ≤ 1 - pc := by linarith
    have h1m_pos : 0 < 1 - p1 := by linarith
    have h1P_pos : 0 < 1 - biasedProb f p1 := by linarith
    rw [div_le_div_iff₀ hpc_pos (mul_pos h1P_pos hp10)] at hratio
    rw [div_le_div_iff₀ hpc_pos h1P_pos]
    have hmul : (1 - p1) * ((1 - biasedProb f p1) * p1) ≤
        (1 - pc) * ((1 - biasedProb f p1) * p1) :=
      mul_le_mul_of_nonneg_right h1m (mul_pos h1P_pos hp10).le
    have : p1 * (1 - biasedProb f p1) * (1 - p1) ≤ biasedProb f p1 * pc * (1 - p1) := by
      linarith
    exact le_of_mul_le_mul_right this h1m_pos
  have hstep2 : (1 - ν) / ν ≤ p1 / pc := by
    have h4 : p1 / pc = 1 / (4 * ν ^ 2) := by
      simp only [p1]
      field_simp
      ring
    rw [h4, div_le_div_iff₀ hν0 (by positivity)]
    nlinarith [sq_nonneg (2 * ν - 1)]
  have hstep3 : (1 - ν) / ν ≤ biasedProb f p1 / (1 - biasedProb f p1) := hstep2.trans hstep1
  rw [div_le_div_iff₀ hν0 (by linarith)] at hstep3
  nlinarith

/-- **Counterexample to Lemma 10 without `ν ≤ 1 / 2`**: for the 1-bit dictator `f(x) = x₀`,
`p_c(f) = 1 / 2`, and `ν = 3 / 5 > 0`, we have `p₁ = p_c / (2 ν)^2 = 25 / 72 ≤ 1 / 2`, yet
`P_{p₁}(f) = 25 / 72 < 2 / 5 = 1 - ν`. -/
theorem lemma10_counterexample :
    ∃ (f : (Fin 1 → Bool) → Bool) (ν : ℝ),
      Monotone f ∧ (∃ x y, f x ≠ f y) ∧ 0 < ν ∧
      criticalProb f ≤ 1 / 2 ∧
      criticalProb f / (2 * ν) ^ 2 ≤ 1 / 2 ∧
      biasedProb f (criticalProb f / (2 * ν) ^ 2) < 1 - ν := by
  have hdict : ∀ p : ℝ, biasedProb (fun x : Fin 1 → Bool => x 0) p = p := fun p => by
    unfold biasedProb
    rw [bernoulliAverage_cons]
    simp [bernoulliAverage_const]
  have hmono : Monotone (fun x : Fin 1 → Bool => x 0) := fun _ _ h => h 0
  have hnc : ∃ x y : Fin 1 → Bool, x 0 ≠ y 0 := ⟨fun _ => false, fun _ => true, by decide⟩
  have hpc : criticalProb (fun x : Fin 1 → Bool => x 0) = 1 / 2 :=
    invBiasedProb_eq_of_biasedProb_eq hmono hnc (by norm_num) (hdict (1 / 2))
  refine ⟨fun x => x 0, 3 / 5, hmono, hnc, by norm_num, ?_, ?_, ?_⟩
  · rw [hpc]
  · rw [hpc]; norm_num
  · rw [hpc, hdict]; norm_num

/-! ### `p`-biased Fourier basis, `(2, 4)`-hypercontractivity, and Talagrand's inequality -/

/-- The single-bit `p`-biased orthonormal character `φ_p(b)` with `𝔼_p[φ_p] = 0` and
`𝔼_p[φ_p^2] = 1`. -/
noncomputable def pChar (p : ℝ) (b : Bool) : ℝ :=
  (bitVal ℝ b - p) / Real.sqrt (p * (1 - p))

theorem pChar_expect {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * pChar p false + p * pChar p true = 0 := by
  unfold pChar
  have hs : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hp0 (by linarith))).ne'
  simp only [bitVal_false, bitVal_true]
  field_simp
  ring

theorem pChar_sq_expect {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * pChar p false ^ 2 + p * pChar p true ^ 2 = 1 := by
  unfold pChar
  have hprod : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hs : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hprod.le
  simp only [bitVal_false, bitVal_true, div_pow, hs]
  field_simp
  ring

/-- The single-bit `p`-biased noise kernel `K_{p, ρ}(b, c)`. -/
@[expose] noncomputable def pNoiseKernel (p ρ : ℝ) (b c : Bool) : ℝ :=
  (if b = c then ρ else 0) + (1 - ρ) * (if c then p else 1 - p)

/-- The `p`-biased noise operator `T_ρ^{(p)}` on `(Fin n → Bool) → ℝ`. -/
noncomputable def pNoiseOp {n : ℕ} (p ρ : ℝ) (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin n → Bool, (∏ i : Fin n, pNoiseKernel p ρ (x i) (y i)) * g y

/-- Symmetry of the single-bit kernel weighted by `Bern(p)`:
`w_p(b) K_{p,ρ}(b, c) = w_p(c) K_{p,ρ}(c, b)`. -/
private theorem pNoiseKernel_symm (p ρ : ℝ) (b c : Bool) :
    (if b then p else 1 - p) * pNoiseKernel p ρ b c =
      (if c then p else 1 - p) * pNoiseKernel p ρ c b := by
  cases b <;> cases c <;> simp [pNoiseKernel] <;> ring

/-- Self-adjointness of `pNoiseOp` with respect to `bernoulliAverage p`. -/
theorem pNoiseOp_selfAdjoint {n : ℕ} (p ρ : ℝ) (f g : (Fin n → Bool) → ℝ) :
    bernoulliAverage p (fun x => f x * pNoiseOp p ρ g x) =
      bernoulliAverage p (fun x => pNoiseOp p ρ f x * g x) := by
  unfold bernoulliAverage pNoiseOp bernoulliWeight
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp_rw [sum_mul, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hprod : (∏ i : Fin n, if x i then p else 1 - p) *
        (∏ i : Fin n, pNoiseKernel p ρ (x i) (y i)) =
      (∏ i : Fin n, if y i then p else 1 - p) *
        (∏ i : Fin n, pNoiseKernel p ρ (y i) (x i)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => pNoiseKernel_symm p ρ (x i) (y i)
  calc (∏ i, if x i then p else 1 - p) * (f x * ((∏ i, pNoiseKernel p ρ (x i) (y i)) * g y))
      = ((∏ i, if x i then p else 1 - p) * ∏ i, pNoiseKernel p ρ (x i) (y i)) * (f x * g y) := by
          ring
    _ = ((∏ i, if y i then p else 1 - p) * ∏ i, pNoiseKernel p ρ (y i) (x i)) * (f x * g y) := by
          rw [hprod]
    _ = (∏ i, if y i then p else 1 - p) * ((∏ i, pNoiseKernel p ρ (y i) (x i)) * f x * g y) := by
          ring

/-- Action of the 1-bit kernel on constants and `pChar`. -/
private theorem pNoiseKernel_one (p ρ : ℝ) (b : Bool) :
    pNoiseKernel p ρ b false + pNoiseKernel p ρ b true = 1 := by
  cases b <;> simp [pNoiseKernel] <;> ring

private theorem pNoiseKernel_pChar {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ) (b : Bool) :
    pNoiseKernel p ρ b false * pChar p false + pNoiseKernel p ρ b true * pChar p true =
      ρ * pChar p b := by
  have hs : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hp0 (by linarith))).ne'
  cases b <;> simp only [pNoiseKernel, pChar, bitVal_false, bitVal_true, Bool.false_eq_true,
    Bool.true_eq_false, ite_true, ite_false] <;> field_simp <;> ring

private theorem pNoiseKernel_term3_aux {s p a b : ℝ} (hs1 : s ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    (Real.sqrt s / 16) * (1 - 2 * p) * (a * b * b ^ 2) ≤ a ^ 2 * b ^ 2 + b ^ 4 / 2 := by
  have h12p : |1 - 2 * p| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hsqrt_le : Real.sqrt s ≤ 1 := Real.sqrt_le_one.2 hs1
  have hsqrt_nn : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have hle_ab : |a| * |b| ≤ (a ^ 2 + b ^ 2) / 2 := by
    have h1 : 0 ≤ (|a| - |b|) ^ 2 := sq_nonneg _
    have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith
  have h1 : (Real.sqrt s / 16) * (1 - 2 * p) * (a * b * b ^ 2) ≤
      |(Real.sqrt s / 16) * (1 - 2 * p) * (a * b * b ^ 2)| := le_abs_self _
  have h2 : |(Real.sqrt s / 16) * (1 - 2 * p) * (a * b * b ^ 2)| =
      (Real.sqrt s / 16) * |1 - 2 * p| * (|a| * |b| * b ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg hsqrt_nn (by norm_num)), abs_of_nonneg (sq_nonneg b)]
  have h3 : (Real.sqrt s / 16) * |1 - 2 * p| ≤ 1 / 16 := by
    calc (Real.sqrt s / 16) * |1 - 2 * p| ≤ (Real.sqrt s / 16) * 1 :=
          mul_le_mul_of_nonneg_left h12p (div_nonneg hsqrt_nn (by norm_num))
      _ ≤ 1 / 16 := by linarith
  have h4 : |a| * |b| * b ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 * b ^ 2 :=
    mul_le_mul_of_nonneg_right hle_ab (sq_nonneg b)
  have h5 : (Real.sqrt s / 16) * |1 - 2 * p| * (|a| * |b| * b ^ 2) ≤
      (1 / 16) * ((a ^ 2 + b ^ 2) / 2 * b ^ 2) :=
    mul_le_mul h3 h4 (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _))
      (by norm_num)
  have hab : 0 ≤ a ^ 2 * b ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg b)
  have hb4 : 0 ≤ b ^ 4 := by
    have : b ^ 4 = (b ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  linarith

/-- 1-bit `(2, 4)`-hypercontractivity for the `p`-biased noise kernel with
`ρ = √(√(p(1 - p))) / 4`. -/
private theorem pNoiseKernel_two_four_onebit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (u0 u1 : ℝ) :
    let s := Real.sqrt (p * (1 - p))
    let ρ := Real.sqrt s / 4
    let v0 := pNoiseKernel p ρ false false * u0 + pNoiseKernel p ρ false true * u1
    let v1 := pNoiseKernel p ρ true false * u0 + pNoiseKernel p ρ true true * u1
    (1 - p) * v0 ^ 4 + p * v1 ^ 4 ≤ ((1 - p) * u0 ^ 2 + p * u1 ^ 2) ^ 2 := by
  intro s ρ v0 v1
  have hprod : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.2 hprod
  have hs_sq : s ^ 2 = p * (1 - p) := Real.sq_sqrt hprod.le
  have hs_le : s ≤ 1 / 2 := by
    have hq : p * (1 - p) ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, hq⟩
  have hρ_nn : 0 ≤ ρ := by positivity
  have hρ_sq : ρ ^ 2 = s / 16 := by
    simp only [ρ, div_pow, Real.sq_sqrt hs_pos.le]; ring
  have hρ_pow4 : ρ ^ 4 = p * (1 - p) / 256 := by
    calc ρ ^ 4 = (ρ ^ 2) ^ 2 := by ring
      _ = (s / 16) ^ 2 := by rw [hρ_sq]
      _ = s ^ 2 / 256 := by ring
      _ = p * (1 - p) / 256 := by rw [hs_sq]
  -- Orthonormal coordinates `a = 𝔼[u]`, `b = s (u1 - u0)`: `u0 = a + b φ(0)`, `u1 = a + b φ(1)`.
  let a := (1 - p) * u0 + p * u1
  let b := s * (u1 - u0)
  have hu0 : u0 = a + b * pChar p false := by
    simp only [a, b, pChar, bitVal_false]
    field_simp [hs_pos.ne']; ring
  have hu1 : u1 = a + b * pChar p true := by
    simp only [a, b, pChar, bitVal_true]
    field_simp [hs_pos.ne']; ring
  have hv0 : v0 = a + ρ * b * pChar p false := by
    dsimp only [v0]
    rw [hu0, hu1]
    have h1 := pNoiseKernel_one p ρ false
    have h2 := pNoiseKernel_pChar hp0 hp1 ρ false
    linear_combination a * h1 + b * h2
  have hv1 : v1 = a + ρ * b * pChar p true := by
    dsimp only [v1]
    rw [hu0, hu1]
    have h1 := pNoiseKernel_one p ρ true
    have h2 := pNoiseKernel_pChar hp0 hp1 ρ true
    linear_combination a * h1 + b * h2
  have hEu2 : (1 - p) * u0 ^ 2 + p * u1 ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hu0, hu1]
    have he1 := pChar_expect hp0 hp1
    have he2 := pChar_sq_expect hp0 hp1
    linear_combination 2 * a * b * he1 + b ^ 2 * he2
  -- Expand `𝔼[(a + ρ b φ)^4]` using moments of `φ`.
  have hφ3 : (1 - p) * pChar p false ^ 3 + p * pChar p true ^ 3 = (1 - 2 * p) / s := by
    simp only [pChar, bitVal_false, bitVal_true, div_pow]
    have hs3 : s ^ 3 = p * (1 - p) * s := by calc s ^ 3 = s ^ 2 * s := by ring
      _ = p * (1 - p) * s := by rw [hs_sq]
    change (1 - p) * ((0 - p) ^ 3 / s ^ 3) + p * ((1 - p) ^ 3 / s ^ 3) = (1 - 2 * p) / s
    rw [hs3]
    field_simp [hp0.ne', (show 1 - p ≠ 0 by linarith), hs_pos.ne']
    ring
  have hφ4 : (1 - p) * pChar p false ^ 4 + p * pChar p true ^ 4 =
      (p ^ 3 + (1 - p) ^ 3) / (p * (1 - p)) := by
    simp only [pChar, bitVal_false, bitVal_true, div_pow]
    have hs4 : s ^ 4 = (p * (1 - p)) ^ 2 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (p * (1 - p)) ^ 2 := by rw [hs_sq]
    change (1 - p) * ((0 - p) ^ 4 / s ^ 4) + p * ((1 - p) ^ 4 / s ^ 4) =
      (p ^ 3 + (1 - p) ^ 3) / (p * (1 - p))
    rw [hs4]
    field_simp [hp0.ne', (show 1 - p ≠ 0 by linarith)]
    ring
  have hexpand : (1 - p) * v0 ^ 4 + p * v1 ^ 4 =
      a ^ 4 + 6 * ρ ^ 2 * a ^ 2 * b ^ 2 +
        4 * ρ ^ 3 * a * b ^ 3 * ((1 - 2 * p) / s) +
        ρ ^ 4 * b ^ 4 * ((p ^ 3 + (1 - p) ^ 3) / (p * (1 - p))) := by
    rw [hv0, hv1]
    have he1 := pChar_expect hp0 hp1
    have he2 := pChar_sq_expect hp0 hp1
    linear_combination 4 * a ^ 3 * ρ * b * he1 + 6 * a ^ 2 * ρ ^ 2 * b ^ 2 * he2 +
      4 * a * ρ ^ 3 * b ^ 3 * hφ3 + ρ ^ 4 * b ^ 4 * hφ4
  rw [hexpand, hEu2]
  -- Bound the three error terms purely algebraically.
  have hterm2 : 6 * ρ ^ 2 * a ^ 2 * b ^ 2 ≤ a ^ 2 * b ^ 2 := by
    rw [hρ_sq]
    have hc : 6 * (s / 16) ≤ 1 := by linarith
    have hab : 0 ≤ a ^ 2 * b ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg b)
    calc 6 * (s / 16) * a ^ 2 * b ^ 2 = (6 * (s / 16)) * (a ^ 2 * b ^ 2) := by ring
      _ ≤ 1 * (a ^ 2 * b ^ 2) := mul_le_mul_of_nonneg_right hc hab
      _ = a ^ 2 * b ^ 2 := one_mul _
  have hterm3 : 4 * ρ ^ 3 * a * b ^ 3 * ((1 - 2 * p) / s) ≤ a ^ 2 * b ^ 2 + b ^ 4 / 2 := by
    have hρ3s : 4 * ρ ^ 3 / s = Real.sqrt s / 16 := by
      have : ρ ^ 3 = ρ ^ 2 * ρ := by ring
      rw [this, hρ_sq]
      simp only [ρ]
      field_simp [hs_pos.ne']
    have hre : 4 * ρ ^ 3 * a * b ^ 3 * ((1 - 2 * p) / s) =
        (Real.sqrt s / 16) * (1 - 2 * p) * (a * b * b ^ 2) := by
      calc 4 * ρ ^ 3 * a * b ^ 3 * ((1 - 2 * p) / s)
          = (4 * ρ ^ 3 / s) * (1 - 2 * p) * (a * b * b ^ 2) := by ring
        _ = (Real.sqrt s / 16) * (1 - 2 * p) * (a * b * b ^ 2) := by rw [hρ3s]
    rw [hre]
    exact pNoiseKernel_term3_aux (hs_le.trans (by norm_num)) hp0 hp1
  have hterm4 : ρ ^ 4 * b ^ 4 * ((p ^ 3 + (1 - p) ^ 3) / (p * (1 - p))) ≤ b ^ 4 / 2 := by
    rw [hρ_pow4]
    have hnum : p ^ 3 + (1 - p) ^ 3 ≤ 1 := by nlinarith
    have heq : p * (1 - p) / 256 * b ^ 4 * ((p ^ 3 + (1 - p) ^ 3) / (p * (1 - p))) =
        (p ^ 3 + (1 - p) ^ 3) / 256 * b ^ 4 := by
      field_simp [hprod.ne']
    rw [heq]
    have hb4 : 0 ≤ b ^ 4 := by positivity
    calc (p ^ 3 + (1 - p) ^ 3) / 256 * b ^ 4 ≤ (1 / 256) * b ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith) hb4
      _ ≤ b ^ 4 / 2 := by linarith
  have hsq_exp : (a ^ 2 + b ^ 2) ^ 2 = a ^ 4 + 2 * a ^ 2 * b ^ 2 + b ^ 4 := by ring
  linarith

/-- Splitting a sum over `Fin (m + 1) → Bool` by the head bit `false` vs `true`. -/
private theorem sum_fin_succ_bool {m : ℕ} (F : (Fin (m + 1) → Bool) → ℝ) :
    ∑ x : Fin (m + 1) → Bool, F x =
      (∑ y : Fin m → Bool, F (Fin.cons false y)) + ∑ y : Fin m → Bool, F (Fin.cons true y) := by
  let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
    Fin.consEquiv (fun _ : Fin (m + 1) => Bool)
  rw [← Fintype.sum_equiv e (fun p => F (e p)) F (fun _ => rfl), Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  rfl

/-- **`p`-biased `(2, 4)`-hypercontractivity** on `{0, 1}^n`:
for `0 < p < 1` and `ρ = √(√(p(1 - p))) / 4`,
`√(𝔼_p[(T_ρ^{(p)} g)^4]) ≤ 𝔼_p[g^2]`. -/
theorem pNoiseOp_l4_le_l2 {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin n → Bool) → ℝ) :
    let ρ := Real.sqrt (Real.sqrt (p * (1 - p))) / 4
    Real.sqrt (bernoulliAverage p fun x => pNoiseOp p ρ g x ^ 4) ≤
      bernoulliAverage p fun x => g x ^ 2 := by
  intro ρ
  induction n with
  | zero =>
    have hT : ∀ x : Fin 0 → Bool, pNoiseOp p ρ g x = g (fun i => i.elim0) := fun x => by
      unfold pNoiseOp
      rw [Fintype.sum_unique]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      exact congrArg g (funext fun i => i.elim0)
    have hg : ∀ x : Fin 0 → Bool, g x = g (fun i => i.elim0) := fun x =>
      congrArg g (funext fun i => i.elim0)
    simp_rw [hT, hg, bernoulliAverage_const]
    have h4 : g (fun i => i.elim0) ^ 4 = (g (fun i => i.elim0) ^ 2) ^ 2 := by ring
    rw [h4, Real.sqrt_sq (sq_nonneg _)]
  | succ m ih =>
    let g0 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons false y)
    let g1 : (Fin m → Bool) → ℝ := fun y => g (Fin.cons true y)
    let u0 : (Fin m → Bool) → ℝ := pNoiseOp p ρ g0
    let u1 : (Fin m → Bool) → ℝ := pNoiseOp p ρ g1
    -- Split `pNoiseOp` on `Fin (m + 1)` into coordinate `0` and tail `Fin m`.
    have hsplit_op : ∀ (b : Bool) (y : Fin m → Bool),
        pNoiseOp p ρ g (Fin.cons b y) =
          pNoiseKernel p ρ b false * u0 y + pNoiseKernel p ρ b true * u1 y := fun b y => by
      dsimp only [u0, u1, g0, g1]
      unfold pNoiseOp
      rw [sum_fin_succ_bool]
      simp_rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc, ← mul_sum]
    have hLHS : bernoulliAverage p (fun x => pNoiseOp p ρ g x ^ 4) ≤
        bernoulliAverage p (fun y => ((1 - p) * u0 y ^ 2 + p * u1 y ^ 2) ^ 2) := by
      rw [bernoulliAverage_cons]
      simp_rw [hsplit_op]
      have hlin : (1 - p) * bernoulliAverage p (fun y =>
              (pNoiseKernel p ρ false false * u0 y + pNoiseKernel p ρ false true * u1 y) ^ 4) +
            p * bernoulliAverage p (fun y =>
              (pNoiseKernel p ρ true false * u0 y + pNoiseKernel p ρ true true * u1 y) ^ 4) =
          bernoulliAverage p fun y =>
            (1 - p) * (pNoiseKernel p ρ false false * u0 y +
              pNoiseKernel p ρ false true * u1 y) ^ 4 +
            p * (pNoiseKernel p ρ true false * u0 y +
              pNoiseKernel p ρ true true * u1 y) ^ 4 := by
        rw [bernoulliAverage_add, bernoulliAverage_const_mul, bernoulliAverage_const_mul]
      rw [hlin]
      refine bernoulliAverage_mono hp0.le hp1.le fun y => ?_
      exact pNoiseKernel_two_four_onebit hp0 hp1 (u0 y) (u1 y)
    -- Apply Cauchy–Schwarz to `𝔼_p[u0^2 * u1^2] ≤ √(𝔼_p[u0^4]) * √(𝔼_p[u1^4])`.
    have hcs_u : bernoulliAverage p (fun y => u0 y ^ 2 * u1 y ^ 2) ≤
        Real.sqrt (bernoulliAverage p fun y => u0 y ^ 4) *
          Real.sqrt (bernoulliAverage p fun y => u1 y ^ 4) := by
      have ha_nn : 0 ≤ bernoulliAverage p fun y => u0 y ^ 4 := by
        simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1.le
          (f := fun _ => (0 : ℝ)) fun _ => by positivity
      have hb_nn : 0 ≤ bernoulliAverage p fun y => u1 y ^ 4 := by
        simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1.le
          (f := fun _ => (0 : ℝ)) fun _ => by positivity
      have hdisc : ∀ t : ℝ, 0 ≤ t ^ 2 * (bernoulliAverage p fun y => u0 y ^ 4) -
          2 * t * (bernoulliAverage p fun y => u0 y ^ 2 * u1 y ^ 2) +
          (bernoulliAverage p fun y => u1 y ^ 4) := fun t => by
        have hnn : 0 ≤ bernoulliAverage p fun y => (t * u0 y ^ 2 - u1 y ^ 2) ^ 2 := by
          simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1.le
            (f := fun _ => (0 : ℝ)) fun _ => sq_nonneg _
        have hexp : (fun y : Fin m → Bool => (t * u0 y ^ 2 - u1 y ^ 2) ^ 2) =
            fun y => t ^ 2 * u0 y ^ 4 - 2 * t * (u0 y ^ 2 * u1 y ^ 2) + u1 y ^ 4 := by
          funext y; ring
        rw [hexp, bernoulliAverage_add, bernoulliAverage_sub, bernoulliAverage_const_mul,
          bernoulliAverage_const_mul] at hnn
        exact hnn
      set A := bernoulliAverage p fun y => u0 y ^ 4
      set B := bernoulliAverage p fun y => u1 y ^ 4
      set C := bernoulliAverage p fun y => u0 y ^ 2 * u1 y ^ 2
      have hC_nn : 0 ≤ C := by
        simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1.le
          (f := fun _ => (0 : ℝ)) fun y => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have hsq : C ^ 2 ≤ A * B := by
        rcases ha_nn.eq_or_lt with hA0 | hApos
        · have hC0 : C = 0 := by
            by_contra hCne
            have h := hdisc (B / C + 1)
            rw [← hA0, mul_zero, zero_sub] at h
            have hCpos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hCne)
            have : 2 * (B / C + 1) * C = 2 * B + 2 * C := by field_simp [hCpos.ne']
            linarith
          rw [hC0, ← hA0]; norm_num
        · have h := hdisc (C / A)
          have : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
            field_simp [hApos.ne']; ring
          rw [this] at h
          have : C ^ 2 / A ≤ B := by linarith
          rwa [div_le_iff₀ hApos, mul_comm] at this
      calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC_nn).symm
        _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul ha_nn B
    have hMink : bernoulliAverage p (fun y => ((1 - p) * u0 y ^ 2 + p * u1 y ^ 2) ^ 2) ≤
        ((1 - p) * Real.sqrt (bernoulliAverage p fun y => u0 y ^ 4) +
          p * Real.sqrt (bernoulliAverage p fun y => u1 y ^ 4)) ^ 2 := by
      have hexp : (fun y : Fin m → Bool => ((1 - p) * u0 y ^ 2 + p * u1 y ^ 2) ^ 2) =
          fun y => (1 - p) ^ 2 * u0 y ^ 4 + 2 * p * (1 - p) * (u0 y ^ 2 * u1 y ^ 2) +
            p ^ 2 * u1 y ^ 4 := by
        funext y; ring
      rw [hexp, bernoulliAverage_add, bernoulliAverage_add, bernoulliAverage_const_mul,
        bernoulliAverage_const_mul, bernoulliAverage_const_mul]
      have ha_nn : 0 ≤ bernoulliAverage p fun y => u0 y ^ 4 := by
        simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1.le
          (f := fun _ => (0 : ℝ)) fun _ => by positivity
      have hb_nn : 0 ≤ bernoulliAverage p fun y => u1 y ^ 4 := by
        simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1.le
          (f := fun _ => (0 : ℝ)) fun _ => by positivity
      have hsqA := Real.sq_sqrt ha_nn
      have hsqB := Real.sq_sqrt hb_nn
      have hprod_nn : 0 ≤ 2 * p * (1 - p) := by nlinarith
      nlinarith
    have hcomb := hLHS.trans hMink
    have hRHS_nn : 0 ≤ (1 - p) * Real.sqrt (bernoulliAverage p fun y => u0 y ^ 4) +
        p * Real.sqrt (bernoulliAverage p fun y => u1 y ^ 4) := by
      have : 0 ≤ 1 - p := by linarith
      positivity
    calc Real.sqrt (bernoulliAverage p fun x => pNoiseOp p ρ g x ^ 4)
        ≤ (1 - p) * Real.sqrt (bernoulliAverage p fun y => u0 y ^ 4) +
            p * Real.sqrt (bernoulliAverage p fun y => u1 y ^ 4) := by
          rw [← Real.sqrt_sq hRHS_nn]
          exact Real.sqrt_le_sqrt hcomb
      _ ≤ (1 - p) * (bernoulliAverage p fun y => g0 y ^ 2) +
            p * (bernoulliAverage p fun y => g1 y ^ 2) := by
          have h1 : 0 ≤ 1 - p := by linarith
          nlinarith [ih g0, ih g1]
      _ = bernoulliAverage p fun x => g x ^ 2 :=
            (bernoulliAverage_cons p fun x => g x ^ 2).symm

/-- **Duality for `{0, 1}`-valued functions**: if `d : (Fin n → Bool) → ℝ` takes values in `{0, 1}`,
then for `0 < p < 1` and `ρ = √(√(p(1 - p))) / 4`,
`𝔼_p[(T_ρ^{(p)} d)^2] ≤ 𝔼_p[d] * √(𝔼_p[d])`. -/
theorem bernoulliAverage_sq_pNoiseOp_le_of_zero_one {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {d : (Fin n → Bool) → ℝ} (hd : ∀ x, d x = 0 ∨ d x = 1) :
    let ρ := Real.sqrt (Real.sqrt (p * (1 - p))) / 4
    bernoulliAverage p (fun x => pNoiseOp p ρ d x ^ 2) ≤
      bernoulliAverage p d * Real.sqrt (bernoulliAverage p d) := by
  intro ρ
  let h : (Fin n → Bool) → ℝ := pNoiseOp p ρ d
  set E := bernoulliAverage p d
  set M := bernoulliAverage p fun x => h x ^ 2
  have hd_nn : ∀ x, 0 ≤ d x := fun x => by rcases hd x with h0 | h1 <;> linarith
  have hd_sq : ∀ x, d x ^ 2 = d x := fun x => by rcases hd x with hx | hx <;> simp [hx]
  have hE_nn : 0 ≤ E := by
    simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1.le
      (f := fun _ => (0 : ℝ)) hd_nn
  have hM_nn : 0 ≤ M := by
    simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1.le
      (f := fun _ => (0 : ℝ)) fun _ => sq_nonneg _
  -- General Cauchy–Schwarz helper for `bernoulliAverage`.
  have hCS : ∀ u v : (Fin n → Bool) → ℝ,
      bernoulliAverage p (fun x => u x * v x) ^ 2 ≤
        bernoulliAverage p (fun x => u x ^ 2) * bernoulliAverage p (fun x => v x ^ 2) := by
    intro u v
    have hA_nn : 0 ≤ bernoulliAverage p fun x => u x ^ 2 := by
      simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1.le
        (f := fun _ => (0 : ℝ)) fun _ => sq_nonneg _
    have hdisc : ∀ t : ℝ, 0 ≤ t ^ 2 * (bernoulliAverage p fun x => u x ^ 2) -
        2 * t * (bernoulliAverage p fun x => u x * v x) +
        (bernoulliAverage p fun x => v x ^ 2) := fun t => by
      have hnn : 0 ≤ bernoulliAverage p fun x => (t * u x - v x) ^ 2 := by
        simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1.le
          (f := fun _ => (0 : ℝ)) fun _ => sq_nonneg _
      have hexp : (fun x : Fin n → Bool => (t * u x - v x) ^ 2) =
          fun x => t ^ 2 * u x ^ 2 - 2 * t * (u x * v x) + v x ^ 2 := by funext x; ring
      rw [hexp, bernoulliAverage_add, bernoulliAverage_sub, bernoulliAverage_const_mul,
        bernoulliAverage_const_mul] at hnn
      exact hnn
    set A := bernoulliAverage p fun x => u x ^ 2
    set B := bernoulliAverage p fun x => v x ^ 2
    set C := bernoulliAverage p fun x => u x * v x
    rcases hA_nn.eq_or_lt with hA0 | hApos
    · have hC0 : C = 0 := by
        by_contra hCne
        have h1 := hdisc ((B + 1) / (2 * C))
        rw [← hA0, mul_zero, zero_sub] at h1
        have h2 : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hCne]
        linarith
      rw [hC0, ← hA0]; norm_num
    · have h1 := hdisc (C / A)
      have h2 : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [h2] at h1
      have : C ^ 2 / A ≤ B := by linarith
      rwa [div_le_iff₀ hApos, mul_comm] at this
  -- By self-adjointness, `M = 𝔼[h * T_ρ d] = 𝔼[d * T_ρ h]`.
  have hM_eq : M = bernoulliAverage p fun x => d x * pNoiseOp p ρ h x := by
    have h1 : M = bernoulliAverage p fun x => h x * pNoiseOp p ρ d x := by
      simp only [M, h, sq]
    rw [h1, pNoiseOp_selfAdjoint]
    congr 1; funext x; ring
  let X := pNoiseOp p ρ h
  -- Step 1: `M^2 = (𝔼[d * (d * X)])^2 ≤ E * 𝔼[d * X^2]`.
  have hstep1 : M ^ 2 ≤ E * bernoulliAverage p fun x => d x * X x ^ 2 := by
    have hrewrite : M = bernoulliAverage p fun x => d x * (d x * X x) := by
      rw [hM_eq]; congr 1; funext x
      rw [← mul_assoc, ← sq, hd_sq x]
    rw [hrewrite]
    have h1 := hCS d (fun x => d x * X x)
    have h2 : (fun x => (d x * X x) ^ 2) = fun x => d x * X x ^ 2 := by
      funext x; rw [mul_pow, hd_sq]
    have h3 : (fun x => d x ^ 2) = d := funext hd_sq
    rwa [h2, h3] at h1
  -- Step 2: `(𝔼[d * X^2])^2 ≤ E * 𝔼[X^4]`.
  have hstep2 : (bernoulliAverage p fun x => d x * X x ^ 2) ^ 2 ≤
      E * bernoulliAverage p fun x => X x ^ 4 := by
    have h1 := hCS d (fun x => X x ^ 2)
    have h2 : (fun x => d x ^ 2) = d := funext hd_sq
    have h3 : (fun x => (X x ^ 2) ^ 2) = fun x => X x ^ 4 := by funext x; ring
    rwa [h2, h3] at h1
  -- Step 3: `𝔼[X^4] ≤ M^2` by `(2, 4)`-hypercontractivity applied to `h`.
  have hstep3 : bernoulliAverage p (fun x => X x ^ 4) ≤ M ^ 2 := by
    have hhc := pNoiseOp_l4_le_l2 hp0 hp1 h
    have hX4_nn : 0 ≤ bernoulliAverage p fun x => X x ^ 4 := by
      simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1.le
        (f := fun _ => (0 : ℝ)) fun _ => by positivity
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hhc 2
    rwa [Real.sq_sqrt hX4_nn] at hsq
  -- Combine: `M^4 ≤ E^2 * (𝔼[d * X^2])^2 ≤ E^3 * M^2`, so `M^2 ≤ E^3`.
  have hM4 : M ^ 4 ≤ E ^ 3 * M ^ 2 := by
    have hdx2_nn : 0 ≤ bernoulliAverage p fun x => d x * X x ^ 2 := by
      simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1.le
        (f := fun _ => (0 : ℝ)) fun x => mul_nonneg (hd_nn x) (sq_nonneg _)
    calc M ^ 4 = (M ^ 2) ^ 2 := by ring
      _ ≤ (E * bernoulliAverage p fun x => d x * X x ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg M) hstep1 2
      _ = E ^ 2 * (bernoulliAverage p fun x => d x * X x ^ 2) ^ 2 := by ring
      _ ≤ E ^ 2 * (E * bernoulliAverage p fun x => X x ^ 4) := by
            gcongr
      _ ≤ E ^ 2 * (E * M ^ 2) := by
            gcongr
      _ = E ^ 3 * M ^ 2 := by ring
  have hM2 : M ^ 2 ≤ E ^ 3 := by
    rcases hM_nn.eq_or_lt with hM0 | hMpos
    · rw [← hM0, sq, mul_zero]; exact pow_nonneg hE_nn 3
    · have hM2pos : 0 < M ^ 2 := sq_pos_of_pos hMpos
      have : M ^ 2 * M ^ 2 ≤ E ^ 3 * M ^ 2 := by linarith [hM4]
      exact le_of_mul_le_mul_right this hM2pos
  have hRHS_nn : 0 ≤ E * Real.sqrt E := mul_nonneg hE_nn (Real.sqrt_nonneg E)
  have hRHS_sq : (E * Real.sqrt E) ^ 2 = E ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hE_nn]; ring
  rw [← Real.sqrt_sq hM_nn, ← Real.sqrt_sq hRHS_nn, hRHS_sq]
  exact Real.sqrt_le_sqrt hM2

/-! ### `p`-biased Fourier expansion and Talagrand's inequality -/

/-- The `p`-biased Fourier coefficient `f̂^{(p)}(S) = 𝔼_p[g(x) ∏_{i ∈ S} φ_p(x_i)]`. -/
noncomputable def pFourierCoeff {n : ℕ} (p : ℝ) (g : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) : ℝ :=
  bernoulliAverage p fun x => g x * ∏ i ∈ S, pChar p (x i)

/-- Product of `p`-biased characters has expectation `1` if `S = T` and `0` otherwise. -/
private theorem pChar_prod_orthonormal {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (S T : Finset (Fin n)) :
    bernoulliAverage p (fun x => (∏ i ∈ S, pChar p (x i)) * (∏ i ∈ T, pChar p (x i))) =
      if S = T then 1 else 0 := by
  have hprod_id : ∀ x : Fin n → Bool,
      (∏ i ∈ S, pChar p (x i)) * (∏ i ∈ T, pChar p (x i)) =
        ∏ i : Fin n,
          (if i ∈ S then pChar p (x i) else 1) * (if i ∈ T then pChar p (x i) else 1) := by
    intro x
    rw [prod_mul_distrib, ← prod_filter_mul_prod_filter_not univ (fun i => i ∈ S),
      ← prod_filter_mul_prod_filter_not univ (fun i => i ∈ T)]
    have hS : univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
    have hT : univ.filter (fun i : Fin n => i ∈ T) = T := by ext i; simp
    rw [prod_congr rfl (g := fun i => pChar p (x i)) (fun i hi => ite_eq_left (mem_filter.1 hi).2),
      prod_congr rfl (g := fun _ => 1) (fun i hi => ite_eq_right (mem_filter.1 hi).2),
      prod_congr rfl (g := fun i => pChar p (x i)) (fun i hi => ite_eq_left (mem_filter.1 hi).2),
      prod_congr rfl (g := fun _ => 1) (fun i hi => ite_eq_right (mem_filter.1 hi).2),
      prod_const_one, prod_const_one, mul_one, mul_one, hS, hT]
  simp_rw [hprod_id]
  rw [bernoulliAverage_prod (g := fun i b =>
    (if i ∈ S then pChar p b else 1) * (if i ∈ T then pChar p b else 1))]
  by_cases hST : S = T
  · subst hST
    rw [ite_eq_left rfl]
    refine prod_eq_one fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [hi, ite_true]
      simpa only [sq] using pChar_sq_expect hp0 hp1
    · simp only [hi, ite_false, mul_one]; ring
  · rw [ite_eq_right hST]
    have hex : ∃ i : Fin n, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra h
      push Not at h
      apply hST
      ext i
      exact ⟨(h i).1, fun hiT => by_contra fun hiS => (h i).2 hiS hiT⟩
    obtain ⟨i, hi⟩ := hex
    refine prod_eq_zero (mem_univ i) ?_
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2, ite_true, ite_false, mul_one]
      exact pChar_expect hp0 hp1
    · simp only [h1, h2, ite_true, ite_false, one_mul]
      exact pChar_expect hp0 hp1

/-- `p`-biased Fourier inversion: `g(x) = ∑ S, ĝ^{(p)}(S) ∏_{i ∈ S} φ_p(x_i)`. -/
theorem pFourier_expansion {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    g x = ∑ S : Finset (Fin n), pFourierCoeff p g S * ∏ i ∈ S, pChar p (x i) := by
  -- Expand `∑ S, (∑ y, w(y) g(y) χ_S(y)) χ_S(x) = ∑ y, w(y) g(y) (∑ S, χ_S(y) χ_S(x))`.
  unfold pFourierCoeff bernoulliAverage
  simp_rw [sum_mul]
  rw [Finset.sum_comm]
  have hdelta : ∀ y : Fin n → Bool,
      ∑ S : Finset (Fin n), bernoulliWeight p y * g y * (∏ i ∈ S, pChar p (y i)) *
          (∏ i ∈ S, pChar p (x i)) =
      if y = x then g x else 0 := fun y => by
    have hfactor : ∀ S : Finset (Fin n),
        bernoulliWeight p y * g y * (∏ i ∈ S, pChar p (y i)) * (∏ i ∈ S, pChar p (x i)) =
        bernoulliWeight p y * g y * ∏ i ∈ S, (pChar p (y i) * pChar p (x i)) := fun S => by
      rw [prod_mul_distrib]; ring
    simp_rw [hfactor, ← mul_sum]
    have hprod_sum : ∑ S : Finset (Fin n), ∏ i ∈ S, (pChar p (y i) * pChar p (x i)) =
        ∏ i : Fin n, (1 + pChar p (y i) * pChar p (x i)) := by
      exact (Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
        (f := fun i => pChar p (y i) * pChar p (x i))).symm
    rw [hprod_sum]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl]
      have h1 : bernoulliWeight p y * ∏ i : Fin n, (1 + pChar p (y i) * pChar p (y i)) = 1 := by
        unfold bernoulliWeight
        rw [← prod_mul_distrib]
        refine prod_eq_one fun i _ => ?_
        have hs : Real.sqrt (p * (1 - p)) * Real.sqrt (p * (1 - p)) = p * (1 - p) :=
          Real.mul_self_sqrt (mul_pos hp0 (by linarith)).le
        cases y i <;> simp only [pChar, bitVal_false, bitVal_true, Bool.false_eq_true, ite_true,
          ite_false]
        · have : (0 - p) / Real.sqrt (p * (1 - p)) * ((0 - p) / Real.sqrt (p * (1 - p))) =
              p ^ 2 / (p * (1 - p)) := by rw [div_mul_div_comm, hs]; ring
          rw [this]; field_simp [hp0.ne', (show 1 - p ≠ 0 by linarith)]; ring
        · have : (1 - p) / Real.sqrt (p * (1 - p)) * ((1 - p) / Real.sqrt (p * (1 - p))) =
              (1 - p) ^ 2 / (p * (1 - p)) := by rw [div_mul_div_comm, hs]; ring
          rw [this]; field_simp [hp0.ne', (show 1 - p ≠ 0 by linarith)]; ring
      calc bernoulliWeight p y * g y * ∏ i, (1 + pChar p (y i) * pChar p (y i))
          = (bernoulliWeight p y * ∏ i, (1 + pChar p (y i) * pChar p (y i))) * g y := by ring
        _ = g y := by rw [h1, one_mul]
    · rw [ite_eq_right hyx]
      have hex : ∃ i : Fin n, y i ≠ x i := by
        by_contra h; push Not at h; exact hyx (funext h)
      obtain ⟨i, hi⟩ := hex
      have hzero : ∏ j : Fin n, (1 + pChar p (y j) * pChar p (x j)) = 0 := by
        refine prod_eq_zero (mem_univ i) ?_
        have hs : Real.sqrt (p * (1 - p)) * Real.sqrt (p * (1 - p)) = p * (1 - p) :=
          Real.mul_self_sqrt (mul_pos hp0 (by linarith)).le
        cases hyi : y i <;> cases hxi : x i
        · exact absurd (hyi.trans hxi.symm) hi
        · simp only [pChar, bitVal_false, bitVal_true]
          rw [div_mul_div_comm, hs]
          field_simp [hp0.ne', (show 1 - p ≠ 0 by linarith)]; ring
        · simp only [pChar, bitVal_false, bitVal_true]
          rw [div_mul_div_comm, hs]
          field_simp [hp0.ne', (show 1 - p ≠ 0 by linarith)]; ring
        · exact absurd (hyi.trans hxi.symm) hi
      rw [hzero, mul_zero]
  simp_rw [← mul_assoc, hdelta]
  rw [Finset.sum_ite_eq' univ x (fun _ => g x)]
  simp

/-- `p`-biased Parseval's identity: `𝔼_p[g^2] = ∑ S, ĝ^{(p)}(S)^2`. -/
theorem pFourier_parseval {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : (Fin n → Bool) → ℝ) :
    bernoulliAverage p (fun x => g x ^ 2) = ∑ S : Finset (Fin n), pFourierCoeff p g S ^ 2 := by
  have h1 : bernoulliAverage p (fun x => g x ^ 2) =
      bernoulliAverage p (fun x => g x * ∑ S, pFourierCoeff p g S * ∏ i ∈ S, pChar p (x i)) := by
    congr 1; funext x; rw [← pFourier_expansion hp0 hp1 g x, sq]
  rw [h1]
  simp_rw [mul_sum]
  rw [bernoulliAverage_sum]
  refine sum_congr rfl fun S _ => ?_
  have h2 : (fun x => g x * (pFourierCoeff p g S * ∏ i ∈ S, pChar p (x i))) =
      fun x => pFourierCoeff p g S * (g x * ∏ i ∈ S, pChar p (x i)) := by funext x; ring
  rw [h2, bernoulliAverage_const_mul, ← pFourierCoeff, sq]

/-- `p`-biased variance equals the sum of squared non-empty Fourier coefficients. -/
theorem pFourier_variance {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (Fin n → Bool) → Bool) :
    biasedProb f p * (1 - biasedProb f p) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
        pFourierCoeff p (fun x => bitVal ℝ (f x)) S ^ 2 := by
  let g : (Fin n → Bool) → ℝ := fun x => bitVal ℝ (f x)
  have hg2 : (fun x => g x ^ 2) = g := by funext x; cases hfx : f x <;> simp [g, hfx]
  have hpars := pFourier_parseval hp0 hp1 g
  rw [hg2] at hpars
  have hempty : pFourierCoeff p g ∅ = biasedProb f p := by
    simp [pFourierCoeff, biasedProb, g]
  rw [← add_sum_erase _ _ (mem_univ ∅), hempty] at hpars
  change biasedProb f p * (1 - biasedProb f p) = _
  change biasedProb f p = _ at hpars
  linarith

/-- Action of `pNoiseOp` on `p`-biased Fourier coefficients:
`(T_ρ^{(p)} g)^ (S) = ρ ^ |S| * ĝ^{(p)}(S)`. -/
theorem pFourierCoeff_pNoiseOp {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ρ : ℝ) (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :
    pFourierCoeff p (pNoiseOp p ρ g) S = ρ ^ S.card * pFourierCoeff p g S := by
  unfold pFourierCoeff
  have hTχ : ∀ x : Fin n → Bool,
      pNoiseOp p ρ (fun y => ∏ i ∈ S, pChar p (y i)) x = ρ ^ S.card * ∏ i ∈ S, pChar p (x i) := by
    intro x
    unfold pNoiseOp
    have hprod_sum : ∑ y : Fin n → Bool,
          (∏ i : Fin n, pNoiseKernel p ρ (x i) (y i)) * (∏ i ∈ S, pChar p (y i)) =
        ∏ i : Fin n, ∑ c : Bool, pNoiseKernel p ρ (x i) c * (if i ∈ S then pChar p c else 1) := by
      rw [Fintype.prod_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [prod_mul_distrib]
      congr 1
      rw [← prod_filter_mul_prod_filter_not univ (fun i => i ∈ S)]
      have hS : univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
      rw [prod_congr rfl (g := fun i => pChar p (y i))
          (fun i hi => ite_eq_left (mem_filter.1 hi).2),
        prod_congr rfl (g := fun _ => 1) (fun i hi => ite_eq_right (mem_filter.1 hi).2),
        prod_const_one, mul_one, hS]
    rw [hprod_sum]
    have hfactor : ∀ i : Fin n,
        ∑ c : Bool, pNoiseKernel p ρ (x i) c * (if i ∈ S then pChar p c else 1) =
          if i ∈ S then ρ * pChar p (x i) else 1 := fun i => by
      rw [Fintype.sum_bool]
      by_cases hi : i ∈ S
      · simp only [hi, ite_true]
        rw [add_comm]
        exact pNoiseKernel_pChar hp0 hp1 ρ (x i)
      · simp only [hi, ite_false, mul_one]
        rw [add_comm]
        exact pNoiseKernel_one p ρ (x i)
    simp_rw [hfactor]
    rw [← prod_filter_mul_prod_filter_not univ (fun i => i ∈ S)]
    have hS : univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
    rw [prod_congr rfl (g := fun i => ρ * pChar p (x i))
        (fun i hi => ite_eq_left (mem_filter.1 hi).2),
      prod_congr rfl (g := fun _ => 1) (fun i hi => ite_eq_right (mem_filter.1 hi).2),
      prod_const_one, mul_one, hS, prod_mul_distrib, prod_const]
  have hmul : (fun x => g x * pNoiseOp p ρ (fun y => ∏ i ∈ S, pChar p (y i)) x) =
      fun x => ρ ^ S.card * (g x * ∏ i ∈ S, pChar p (x i)) := by
    funext x; rw [hTχ x]; ring
  rw [← pNoiseOp_selfAdjoint, hmul, bernoulliAverage_const_mul]

/-- Fourier coefficient of the discrete derivative `d_i(x) = f(x^{i ↦ 1}) - f(x^{i ↦ 0})` at `S`
with `i ∉ S` equals `f̂^{(p)}(insert i S) / √(p(1 - p))`. -/
theorem pFourierCoeff_pivotal {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : (Fin n → Bool) → Bool) (i : Fin n) {S : Finset (Fin n)} (hi : i ∉ S) :
    pFourierCoeff p (fun x => bitVal ℝ (f x)) (insert i S) =
      Real.sqrt (p * (1 - p)) *
        pFourierCoeff p (fun x =>
          bitVal ℝ (f (Function.update x i true)) -
            bitVal ℝ (f (Function.update x i false))) S := by
  let g : (Fin n → Bool) → ℝ := fun x => bitVal ℝ (f x)
  let d : (Fin n → Bool) → ℝ := fun x =>
    g (Function.update x i true) - g (Function.update x i false)
  let χS : (Fin n → Bool) → ℝ := fun x => ∏ j ∈ S, pChar p (x j)
  have hχS_upd : ∀ (x : Fin n → Bool) (b : Bool), χS (Function.update x i b) = χS x := fun x b =>
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (fun h => hi (by rwa [← h]))]
  have hd_upd : ∀ (x : Fin n → Bool) (b : Bool), d (Function.update x i b) = d x := fun x b => by
    simp [d, Function.update_idem]
  have hprod_ins : ∀ x : Fin n → Bool,
      ∏ j ∈ insert i S, pChar p (x j) = pChar p (x i) * χS x := fun x => prod_insert hi
  unfold pFourierCoeff
  simp_rw [hprod_ins]
  -- Pair `x^{i ↦ false}` and `x^{i ↦ true}` via `sum_update_false_add_update_true`.
  have h1 := sum_update_false_add_update_true i fun x =>
    bernoulliWeight p x * (g x * (pChar p (x i) * χS x))
  have h2 := sum_update_false_add_update_true i fun x =>
    bernoulliWeight p x * (Real.sqrt (p * (1 - p)) * (d x * χS x))
  have hw (x : Fin n → Bool) :
      bernoulliWeight p (Function.update x i false) =
        (1 - p) * ∏ j ∈ univ.erase i, (if x j then p else 1 - p) ∧
      bernoulliWeight p (Function.update x i true) =
        p * ∏ j ∈ univ.erase i, (if x j then p else 1 - p) := by
    constructor
    · rw [bernoulliWeight, ← mul_prod_erase univ _ (mem_univ i), Function.update_self]
      simp only [Bool.false_eq_true, ite_false]
      congr 1; exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    · rw [bernoulliWeight, ← mul_prod_erase univ _ (mem_univ i), Function.update_self]
      simp only [ite_true]
      congr 1; exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have hpt : ∀ x : Fin n → Bool,
      bernoulliWeight p (Function.update x i false) *
          (g (Function.update x i false) * (pChar p (Function.update x i false i) *
            χS (Function.update x i false))) +
        bernoulliWeight p (Function.update x i true) *
          (g (Function.update x i true) * (pChar p (Function.update x i true i) *
            χS (Function.update x i true))) =
      bernoulliWeight p (Function.update x i false) *
          (Real.sqrt (p * (1 - p)) * (d (Function.update x i false) *
            χS (Function.update x i false))) +
        bernoulliWeight p (Function.update x i true) *
          (Real.sqrt (p * (1 - p)) * (d (Function.update x i true) *
            χS (Function.update x i true))) := fun x => by
    rw [(hw x).1, (hw x).2, hχS_upd, hχS_upd, hd_upd, hd_upd, Function.update_self,
      Function.update_self]
    simp only [d, pChar, bitVal_false, bitVal_true]
    have hprod : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    have hs : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hprod.le
    have hsne : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.2 hprod).ne'
    field_simp [hsne]
    rw [hs]
    ring
  have hsum_eq : ∑ x : Fin n → Bool,
      (bernoulliWeight p (Function.update x i false) *
          (g (Function.update x i false) * (pChar p (Function.update x i false i) *
            χS (Function.update x i false))) +
        bernoulliWeight p (Function.update x i true) *
          (g (Function.update x i true) * (pChar p (Function.update x i true i) *
            χS (Function.update x i true)))) =
      ∑ x : Fin n → Bool,
      (bernoulliWeight p (Function.update x i false) *
          (Real.sqrt (p * (1 - p)) * (d (Function.update x i false) *
            χS (Function.update x i false))) +
        bernoulliWeight p (Function.update x i true) *
          (Real.sqrt (p * (1 - p)) * (d (Function.update x i true) *
            χS (Function.update x i true)))) :=
    sum_congr rfl fun x _ => hpt x
  rw [← bernoulliAverage_const_mul]
  unfold bernoulliAverage
  simp only [g, d, χS] at h1 h2 hsum_eq ⊢
  linarith

/-- **`p`-biased Talagrand inequality** (in the bounded-pivotal form needed for Kalai's theorem):
for any monotone `f : (Fin n → Bool) → Bool`, `0 < p < 1`, `ρ = √(√(p(1 - p))) / 4`, and
`0 < η < 1` such that `pivotalProb f i p ≤ η` for all `i`,
`P_p(f)(1 - P_p(f)) ≤ p(1 - p) (4 log(1 / ρ²) / log(1 / η) + √(√η)) ∑_i pivotalProb f i p`. -/
theorem talagrand_bernoulli {n : ℕ} {f : (Fin n → Bool) → Bool} (hf : Monotone f)
    {p η : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hη0 : 0 < η) (hη1 : η < 1)
    (hpiv : ∀ i : Fin n, pivotalProb f i p ≤ η) :
    let ρ := Real.sqrt (Real.sqrt (p * (1 - p))) / 4
    biasedProb f p * (1 - biasedProb f p) ≤
      p * (1 - p) * (4 * Real.log (1 / ρ ^ 2) / Real.log (1 / η) + Real.sqrt (Real.sqrt η)) *
        ∑ i : Fin n, pivotalProb f i p := by
  intro ρ
  let g : (Fin n → Bool) → ℝ := fun x => bitVal ℝ (f x)
  have hprod_pos : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt1 : ρ < 1 := by
    have hs : Real.sqrt (p * (1 - p)) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
    have hss : Real.sqrt (Real.sqrt (p * (1 - p))) ≤ 1 := Real.sqrt_le_one.2 hs
    dsimp only [ρ]; linarith
  have hρ2_pos : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
  have hρ2_lt1 : ρ ^ 2 < 1 := by nlinarith
  -- Step 1: Bound `∑_{S ∋ i} ρ^{2(|S|-1)} f̂(S)^2 ≤ p(1-p) piv_i √(piv_i)` for each `i`.
  have hcoord_low : ∀ i : Fin n,
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          ρ ^ (2 * (S.card - 1)) * pFourierCoeff p g S ^ 2 ≤
        p * (1 - p) * (pivotalProb f i p * Real.sqrt (pivotalProb f i p)) := fun i => by
    let d : (Fin n → Bool) → ℝ := fun x =>
      bitVal ℝ (f (Function.update x i true)) - bitVal ℝ (f (Function.update x i false))
    have hd01 : ∀ x, d x = 0 ∨ d x = 1 := fun x => by
      have hle : f (Function.update x i false) ≤ f (Function.update x i true) :=
        hf (Function.update_mono (by decide))
      cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true)
      · simp [d, h0, h1]
      · simp [d, h0, h1]
      · rw [h0, h1] at hle; exact absurd hle (by decide)
      · simp [d, h0, h1]
    have hEd : bernoulliAverage p d = pivotalProb f i p := by
      rw [pivotalProb_eq_bernoulliAverage]
      congr 1; funext x
      have hle : f (Function.update x i false) ≤ f (Function.update x i true) :=
        hf (Function.update_mono (by decide))
      cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true)
      · simp [d, h0, h1]
      · simp [d, h0, h1]
      · rw [h0, h1] at hle; exact absurd hle (by decide)
      · simp [d, h0, h1]
    have hdual := bernoulliAverage_sq_pNoiseOp_le_of_zero_one hp0 hp1 hd01
    change bernoulliAverage p (fun x => pNoiseOp p ρ d x ^ 2) ≤
      bernoulliAverage p d * Real.sqrt (bernoulliAverage p d) at hdual
    rw [hEd, pFourier_parseval hp0 hp1] at hdual
    simp_rw [pFourierCoeff_pNoiseOp hp0 hp1 ρ d] at hdual
    have hsum_ge : ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
          (ρ ^ T.card * pFourierCoeff p d T) ^ 2 ≤
        ∑ T : Finset (Fin n), (ρ ^ T.card * pFourierCoeff p d T) ^ 2 :=
      sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          ρ ^ (2 * (S.card - 1)) * pFourierCoeff p g S ^ 2 =
        p * (1 - p) * ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
          (ρ ^ T.card * pFourierCoeff p d T) ^ 2 := by
      rw [mul_sum]
      refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
      · intro S hS; simp [mem_filter]
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : i ∈ S₁ := (mem_filter.1 hS₁).2
        have h2 : i ∈ S₂ := (mem_filter.1 hS₂).2
        rw [← insert_erase h1, ← insert_erase h2, heq]
      · intro T hT
        have hiT : i ∉ T := (mem_filter.1 hT).2
        exact ⟨insert i T, mem_filter.2 ⟨mem_univ _, mem_insert_self i T⟩, erase_insert hiT⟩
      · intro S hS
        have hiS : i ∈ S := (mem_filter.1 hS).2
        have hcard : (S.erase i).card = S.card - 1 := card_erase_of_mem hiS
        have hins : insert i (S.erase i) = S := insert_erase hiS
        have hfc := pFourierCoeff_pivotal hp0 hp1 f i (notMem_erase i S)
        rw [hins] at hfc
        change ρ ^ (2 * (S.card - 1)) * pFourierCoeff p g S ^ 2 = _
        rw [hfc, hcard, mul_pow, mul_pow, Real.sq_sqrt hprod_pos.le, ← pow_mul, mul_comm 2]
        ring
    rw [hbij]
    exact mul_le_mul_of_nonneg_left (hsum_ge.trans hdual) hprod_pos.le
  -- Step 2: Also `∑_{S ∋ i} f̂(S)^2 = p(1 - p) * pivotalProb f i p`.
  have hcoord_tot : ∀ i : Fin n,
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          pFourierCoeff p g S ^ 2 ≤ p * (1 - p) * pivotalProb f i p := fun i => by
    let d : (Fin n → Bool) → ℝ := fun x =>
      bitVal ℝ (f (Function.update x i true)) - bitVal ℝ (f (Function.update x i false))
    have hd_sq : ∀ x, d x ^ 2 = d x := fun x => by
      have hle : f (Function.update x i false) ≤ f (Function.update x i true) :=
        hf (Function.update_mono (by decide))
      cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true)
      · simp [d, h0, h1]
      · simp [d, h0, h1]
      · rw [h0, h1] at hle; exact absurd hle (by decide)
      · simp [d, h0, h1]
    have hEd : bernoulliAverage p d = pivotalProb f i p := by
      rw [pivotalProb_eq_bernoulliAverage]
      congr 1; funext x
      have hle : f (Function.update x i false) ≤ f (Function.update x i true) :=
        hf (Function.update_mono (by decide))
      cases h0 : f (Function.update x i false) <;> cases h1 : f (Function.update x i true)
      · simp [d, h0, h1]
      · simp [d, h0, h1]
      · rw [h0, h1] at hle; exact absurd hle (by decide)
      · simp [d, h0, h1]
    have hpars := pFourier_parseval hp0 hp1 d
    simp_rw [hd_sq] at hpars
    rw [hEd] at hpars
    have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          pFourierCoeff p g S ^ 2 =
        p * (1 - p) * ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∉ T),
          pFourierCoeff p d T ^ 2 := by
      rw [mul_sum]
      refine Finset.sum_bij (fun S _ => S.erase i) (fun _ _ => by simp)
        (fun S₁ h₁ S₂ h₂ heq => by
          rw [← insert_erase (mem_filter.1 h₁).2, ← insert_erase (mem_filter.1 h₂).2, heq])
        (fun T hT => ⟨insert i T, mem_filter.2 ⟨mem_univ _, mem_insert_self i T⟩,
          erase_insert (mem_filter.1 hT).2⟩)
        (fun S hS => by
          have hfc := pFourierCoeff_pivotal hp0 hp1 f i (notMem_erase i S)
          rw [insert_erase (mem_filter.1 hS).2] at hfc
          change pFourierCoeff p g S ^ 2 = _
          rw [hfc, mul_pow, Real.sq_sqrt hprod_pos.le])
    rw [hbij, hpars]
    exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) hprod_pos.le
  -- Step 3: For `A = (√(√η))⁻¹ > 1` and every `m ≥ 1`, `1 / m ≤ log(1/ρ²) / log A + A ρ^{2(m-1)}`.
  set A : ℝ := (Real.sqrt (Real.sqrt η))⁻¹
  have hsη_pos : 0 < Real.sqrt (Real.sqrt η) := by positivity
  have hsη1_lt1 : Real.sqrt η < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hη0.le hη1
  have hsη_lt1 : Real.sqrt (Real.sqrt η) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (Real.sqrt_nonneg η) hsη1_lt1
  have hA_gt1 : 1 < A := one_lt_inv_iff₀.2 ⟨hsη_pos, hsη_lt1⟩
  have hlogA : Real.log A = Real.log (1 / η) / 4 := by
    have h1 : A ^ 4 = 1 / η := by
      simp only [A, inv_pow]
      have : (Real.sqrt (Real.sqrt η)) ^ 4 = η := by
        calc (Real.sqrt (Real.sqrt η)) ^ 4 = ((Real.sqrt (Real.sqrt η)) ^ 2) ^ 2 := by ring
          _ = (Real.sqrt η) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg η)]
          _ = η := Real.sq_sqrt hη0.le
      rw [this, one_div]
    have h2 : 4 * Real.log A = Real.log (1 / η) := by
      rw [← h1, Real.log_pow]; ring
    linarith
  have hlogA_pos : 0 < Real.log A := Real.log_pos hA_gt1
  have hlogρ_pos : 0 < Real.log (1 / ρ ^ 2) := Real.log_pos (one_lt_one_div hρ2_pos hρ2_lt1)
  have hinv_m : ∀ m : ℕ, 1 ≤ m →
      (1 : ℝ) / (m : ℝ) ≤ Real.log (1 / ρ ^ 2) / Real.log A + A * ρ ^ (2 * (m - 1)) := by
    intro m hm
    by_cases hbig : A ≤ (1 / ρ ^ 2) ^ (m - 1)
    · have hlog : Real.log A ≤ (m - 1 : ℝ) * Real.log (1 / ρ ^ 2) := by
        have := Real.log_le_log (by positivity) hbig
        rw [Real.log_pow, Nat.cast_sub hm, Nat.cast_one] at this
        exact this
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have h1 : Real.log A ≤ (m : ℝ) * Real.log (1 / ρ ^ 2) := by nlinarith
      have h2 : (1 : ℝ) / (m : ℝ) ≤ Real.log (1 / ρ ^ 2) / Real.log A := by
        rw [div_le_div_iff₀ hm_pos hlogA_pos]; linarith
      have h3 : 0 ≤ A * ρ ^ (2 * (m - 1)) := by positivity
      linarith
    · push Not at hbig
      have hprod1 : (1 / ρ ^ 2) ^ (m - 1) * ρ ^ (2 * (m - 1)) = 1 := by
        rw [one_div, inv_pow, ← pow_mul, mul_comm 2, inv_mul_cancel₀ (by positivity)]
      have hge1 : 1 ≤ A * ρ ^ (2 * (m - 1)) := by
        have : (1 / ρ ^ 2) ^ (m - 1) * ρ ^ (2 * (m - 1)) ≤ A * ρ ^ (2 * (m - 1)) :=
          mul_le_mul_of_nonneg_right hbig.le (by positivity)
        linarith
      have hm1 : (1 : ℝ) / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) (by positivity)
      have hpos : 0 ≤ Real.log (1 / ρ ^ 2) / Real.log A := by positivity
      linarith
  -- Step 4: Combine over all `S ≠ ∅` and all coordinates `i`.
  rw [pFourier_variance hp0 hp1 f]
  have hvar_sum : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, pFourierCoeff p g S ^ 2 =
      ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
        (1 / (S.card : ℝ)) * pFourierCoeff p g S ^ 2 := by
    have hswap : ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          (1 / (S.card : ℝ)) * pFourierCoeff p g S ^ 2 =
        ∑ S : Finset (Fin n), (S.card : ℝ) * ((1 / (S.card : ℝ)) * pFourierCoeff p g S ^ 2) := by
      simp_rw [sum_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    rw [hswap, ← add_sum_erase _ _ (mem_univ ∅)]
    simp only [card_empty, Nat.cast_zero, zero_mul, zero_add]
    refine sum_congr rfl fun S hS => ?_
    have hne : S ≠ ∅ := (mem_erase.1 hS).1
    have hpos : (S.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (card_pos.2 (nonempty_iff_ne_empty.2 hne)).ne'
    field_simp [hpos]
  rw [hvar_sum]
  have hterm : ∀ i : Fin n,
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          (1 / (S.card : ℝ)) * pFourierCoeff p g S ^ 2 ≤
        p * (1 - p) * (4 * Real.log (1 / ρ ^ 2) / Real.log (1 / η) + Real.sqrt (Real.sqrt η)) *
          pivotalProb f i p := fun i => by
    have h1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          (1 / (S.card : ℝ)) * pFourierCoeff p g S ^ 2 ≤
        (Real.log (1 / ρ ^ 2) / Real.log A) *
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), pFourierCoeff p g S ^ 2) +
        A * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          ρ ^ (2 * (S.card - 1)) * pFourierCoeff p g S ^ 2) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun S hS => ?_
      have hiS : i ∈ S := (mem_filter.1 hS).2
      have hcard : 1 ≤ S.card := card_pos.2 ⟨i, hiS⟩
      have hbound := hinv_m S.card hcard
      have hsq_nn : 0 ≤ pFourierCoeff p g S ^ 2 := sq_nonneg _
      nlinarith
    have h2 := hcoord_tot i
    have h3 := hcoord_low i
    have hpiv_nn : 0 ≤ pivotalProb f i p := by
      rw [pivotalProb_eq_bernoulliAverage]
      simpa only [bernoulliAverage_const] using bernoulliAverage_mono hp0.le hp1.le
        (f := fun _ => (0 : ℝ)) fun _ => by split_ifs <;> norm_num
    have hsqrt_le : A * Real.sqrt (pivotalProb f i p) ≤ Real.sqrt (Real.sqrt η) := by
      have h1 : Real.sqrt (pivotalProb f i p) ≤ Real.sqrt η := Real.sqrt_le_sqrt (hpiv i)
      have h2 : A * Real.sqrt η = Real.sqrt (Real.sqrt η) := by
        simp only [A]
        have hmul : Real.sqrt η = Real.sqrt (Real.sqrt η) * Real.sqrt (Real.sqrt η) :=
          (Real.mul_self_sqrt (Real.sqrt_nonneg η)).symm
        conv_lhs => arg 2; rw [hmul]
        rw [← mul_assoc, inv_mul_cancel₀ hsη_pos.ne', one_mul]
      calc A * Real.sqrt (pivotalProb f i p) ≤ A * Real.sqrt η :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Real.sqrt (Real.sqrt η) := h2
    have h4 : Real.log (1 / ρ ^ 2) / Real.log A =
        4 * Real.log (1 / ρ ^ 2) / Real.log (1 / η) := by
      rw [hlogA]
      have hlogη : 0 < Real.log (1 / η) := Real.log_pos (one_lt_one_div hη0 hη1)
      field_simp [hlogη.ne']
    have hlog_nn : 0 ≤ Real.log (1 / ρ ^ 2) / Real.log A := by positivity
    have hA_nn : 0 ≤ A := by positivity
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
            (1 / (S.card : ℝ)) * pFourierCoeff p g S ^ 2
        ≤ (Real.log (1 / ρ ^ 2) / Real.log A) * (p * (1 - p) * pivotalProb f i p) +
            A * (p * (1 - p) * (pivotalProb f i p * Real.sqrt (pivotalProb f i p))) := by
          linarith [mul_le_mul_of_nonneg_left h2 hlog_nn, mul_le_mul_of_nonneg_left h3 hA_nn]
      _ = p * (1 - p) * ((4 * Real.log (1 / ρ ^ 2) / Real.log (1 / η)) +
            A * Real.sqrt (pivotalProb f i p)) * pivotalProb f i p := by
          rw [h4]; ring
      _ ≤ p * (1 - p) * (4 * Real.log (1 / ρ ^ 2) / Real.log (1 / η) +
            Real.sqrt (Real.sqrt η)) * pivotalProb f i p := by
          gcongr
  calc ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S),
          (1 / (S.card : ℝ)) * pFourierCoeff p g S ^ 2
      ≤ ∑ i : Fin n, p * (1 - p) *
          (4 * Real.log (1 / ρ ^ 2) / Real.log (1 / η) + Real.sqrt (Real.sqrt η)) *
          pivotalProb f i p := sum_le_sum fun i _ => hterm i
    _ = p * (1 - p) * (4 * Real.log (1 / ρ ^ 2) / Real.log (1 / η) + Real.sqrt (Real.sqrt η)) *
          ∑ i : Fin n, pivotalProb f i p := (mul_sum _ _ _).symm

end

end Papers.lipics_icalp_2021_37

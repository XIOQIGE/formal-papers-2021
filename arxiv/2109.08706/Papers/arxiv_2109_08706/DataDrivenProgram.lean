module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Dario Paccagnan, Maximilian
   Schiffer, Marco Pavone, "Online Traffic Routing: Deterministic Limits and Data-driven
   Enhancements", arXiv:2109.08706 (v1), https://arxiv.org/abs/2109.08706. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2109_08706.OfflineLearning
public import Papers.arxiv_2109_08706.ScenarioProgram

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Topology.Order.Compact

/-!
# Data-Driven Offline Routing as Scenario Convex Optimization Programs
Formalizes under standard Lean axioms the hyperplane coordinate reduction and scalarization of the
offline routing linear programs from `arXiv:2109.08706v1` into `ScenarioConvexProgram` instances.

## Main declarations
* `Papers.arxiv_2109_08706.instMeasurableSpaceTypedInputSequence` and
  `Papers.arxiv_2109_08706.timeDepConstraintProfile`: Borel measurability and invariance.
* `Papers.arxiv_2109_08706.IsReducedSimplex`, `Papers.arxiv_2109_08706.liftReducedSimplex`,
  `Papers.arxiv_2109_08706.projectSimplex`: hyperplane coordinate reduction.
* `Papers.arxiv_2109_08706.timeIndepScenarioProgram`,
  `Papers.arxiv_2109_08706.timeIndepCompactScenarioProgram`,
  `Papers.arxiv_2109_08706.timeDepScenarioProgram`, and
  `Papers.arxiv_2109_08706.timeDepCompactScenarioProgram`: scenario convex program reductions.

## Source correspondence
* Section 4.3 (`\label{eq:OPT-Obj-offline}`--`\label{eq:OPTcon4-offline}`) and Section 4.4
  (`\label{data-driven-online-alg}`, `\label{cor:scenario-cor}` proof lines 446--448, lines
  460--462): hyperplane reduction and scalarization into `\label{eq:classic-scenario}`.

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2109_08706
open Finset MeasureTheory
/-! ### Section 1: Canonical `Convexity.StdSimplex` Bridges -/
private lemma mem_range_stdSimplex_iff {M : ℕ} {f : Fin M → ℝ} :
    f ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin M) ↦ (w.weights : Fin M → ℝ)) ↔
      (∀ a, 0 ≤ f a) ∧ ∑ a, f a = 1 := by rw [Convexity.StdSimplex.range_toFun_comp_weights]; simp
theorem isSimplexPolicy_iff_mem_stdSimplex {T M : ℕ} {p : TimeIndepPolicy T M} :
    IsSimplexPolicy p ↔ ∀ t : Fin T,
      p t ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin M) ↦ (w.weights : Fin M → ℝ)) := by
  simp only [isSimplexPolicy_iff, mem_range_stdSimplex_iff, forall_and]
theorem isTimeDepSimplexPolicy_iff_mem_stdSimplex {q T M : ℕ} {P : TimeDepPolicy q T M} :
    IsTimeDepSimplexPolicy P ↔ ∀ (j : Fin q) (t : Fin T),
      P j t ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin M) ↦ (w.weights : Fin M → ℝ)) := by
  simp only [isTimeDepSimplexPolicy_iff, mem_range_stdSimplex_iff, forall_and]
/-! ### Section 2: `MeasurableSpace` on `TypedInputSequence T n` & Finite-Profile Factorization -/
/-- Subtype Borel measurable space on `TypedInputSequence T n`. -/
instance instMeasurableSpaceTypedInputSequence {T n : ℕ} :
    MeasurableSpace (TypedInputSequence T n) :=
  .comap (fun I : TypedInputSequence T n ↦ (I.typeIdx, I.arrivalTime)) inferInstance
@[fun_prop] theorem measurable_typeIdx {T n : ℕ} :
    Measurable (TypedInputSequence.typeIdx : TypedInputSequence T n → Fin n → Fin T) :=
  measurable_fst.comp (comap_measurable _)
@[fun_prop] theorem measurable_arrivalTime {T n : ℕ} :
    Measurable (TypedInputSequence.arrivalTime : TypedInputSequence T n → Fin n → ℝ) :=
  measurable_snd.comp (comap_measurable _)
/-- Incoming measurability characterization for `TypedInputSequence T n`. -/
theorem measurable_toTypedInputSequence_iff {α : Type*} [MeasurableSpace α] {T n : ℕ}
    {f : α → TypedInputSequence T n} :
    Measurable f ↔ Measurable (fun a ↦ ((f a).typeIdx, (f a).arrivalTime)) := by
  rw [measurable_iff_comap_le, measurable_iff_comap_le]
  change MeasurableSpace.comap f
    (MeasurableSpace.comap (fun I : TypedInputSequence T n ↦ (I.typeIdx, I.arrivalTime))
      Prod.instMeasurableSpace) ≤ _ ↔ _
  rw [MeasurableSpace.comap_comp]
  rfl
private lemma measurable_decide {α : Type*} [MeasurableSpace α] {p : α → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) : Measurable (fun x ↦ decide (p x)) := by
  rw [show (fun x ↦ decide (p x)) = fun x ↦ if x ∈ {x | p x} then true else false
    from funext fun _ ↦ by simp]; exact Measurable.ite hp measurable_const measurable_const
/-- Measurability of the finite combinatorial profile `otrConstraintProfile S`. -/
@[fun_prop] theorem measurable_otrConstraintProfile {M T n : ℕ} (S : ParallelNetwork M) :
    Measurable (otrConstraintProfile S :
      TypedInputSequence T n → (Fin n → Fin T) × (Fin M → Fin n → Fin n → Bool)) := by
  rw [show (otrConstraintProfile S : TypedInputSequence T n → _) = fun I ↦ (I.typeIdx, fun a l i ↦
    decide (I.arrivalTime i ≤ I.arrivalTime l ∧
      I.arrivalTime l ≤ I.arrivalTime i + S.travelTime a))
    from funext fun I ↦ by simp [otrConstraintProfile_def, Set.mem_Icc]]
  have hτ (k : Fin n) : Measurable (fun I : TypedInputSequence T n ↦ I.arrivalTime k) :=
    (measurable_pi_apply k).comp measurable_arrivalTime
  exact measurable_typeIdx.prodMk <| Measurable.of_eval fun a ↦ Measurable.of_eval fun l ↦
    Measurable.of_eval fun i ↦ measurable_decide <| (measurableSet_le (hτ i) (hτ l)).inter
      (measurableSet_le (hτ l) ((hτ i).add measurable_const))
/-- Borel measurability of `TimePartition.intervalOf`. -/
@[fun_prop] theorem measurable_intervalOf {q : ℕ} [NeZero q] (P_time : TimePartition q) :
    Measurable P_time.intervalOf := by
  let decode (b : Fin q → Bool) : Fin q := if h : (Finset.univ.filter fun j ↦ b j = true).Nonempty
    then (Finset.univ.filter fun j ↦ b j = true).max' h else ⟨0, NeZero.pos q⟩
  rw [show P_time.intervalOf = decode ∘ fun τ j ↦ decide (τ ∈ Set.Ici (P_time.breakpoint j))
    from funext fun τ ↦ by rw [TimePartition.intervalOf_def]; simp [decode, Set.mem_Ici]]
  exact (measurable_of_countable decode).comp <|
    Measurable.of_eval fun _ ↦ measurable_decide measurableSet_Ici
section TimeDepProfile
variable {M q T n : ℕ} [NeZero q] (S : ParallelNetwork M) (P_time : TimePartition q)
/-- Extended finite combinatorial profile `(otrConstraintProfile S I, intervalIdx)`. -/
noncomputable def timeDepConstraintProfile (I : TypedInputSequence T n) :
    ((Fin n → Fin T) × (Fin M → Fin n → Fin n → Bool)) × (Fin n → Fin q) :=
  (otrConstraintProfile S I, fun i ↦ P_time.intervalOf (I.arrivalTime i))
theorem timeDepConstraintProfile_def (I : TypedInputSequence T n) : timeDepConstraintProfile S
    P_time I = (otrConstraintProfile S I, fun i ↦ P_time.intervalOf (I.arrivalTime i)) := by rfl
@[simp, grind =] theorem timeDepConstraintProfile_fst (I : TypedInputSequence T n) :
    (timeDepConstraintProfile S P_time I).1 = otrConstraintProfile S I := by rfl
@[simp, grind =] theorem timeDepConstraintProfile_snd (I : TypedInputSequence T n) (i : Fin n) :
    (timeDepConstraintProfile S P_time I).2 i = P_time.intervalOf (I.arrivalTime i) := by rfl
@[fun_prop] theorem measurable_timeDepConstraintProfile :
    Measurable (timeDepConstraintProfile S P_time : TypedInputSequence T n →
      ((Fin n → Fin T) × (Fin M → Fin n → Fin n → Bool)) × (Fin n → Fin q)) :=
  (measurable_otrConstraintProfile S).prodMk <| Measurable.of_eval fun i ↦
    (measurable_intervalOf P_time).comp ((measurable_pi_apply i).comp measurable_arrivalTime)
end TimeDepProfile
private lemma otr_win_iff {M T n : ℕ} {S : ParallelNetwork M} {I₁ I₂ : TypedInputSequence T n}
    (h : otrConstraintProfile S I₁ = otrConstraintProfile S I₂) (a : Fin M) (l i : Fin n) :
    I₁.arrivalTime l ∈ Set.Icc (I₁.arrivalTime i) (I₁.arrivalTime i + S.travelTime a) ↔
      I₂.arrivalTime l ∈ Set.Icc (I₂.arrivalTime i) (I₂.arrivalTime i + S.travelTime a) := by
  have hb := congr_fun (congr_fun (congr_fun (congr_arg Prod.snd h) a) l) i
  rwa [otrConstraintProfile_snd, otrConstraintProfile_snd, decide_eq_decide] at hb
private lemma otr_type_eq {M T n : ℕ} {S : ParallelNetwork M} {I₁ I₂ : TypedInputSequence T n}
    (h : otrConstraintProfile S I₁ = otrConstraintProfile S I₂) : I₁.typeIdx = I₂.typeIdx := by
  rw [← otrConstraintProfile_fst S I₁, h, otrConstraintProfile_fst]
private lemma td_iv_eq {M q T n : ℕ} [NeZero q] {S : ParallelNetwork M} {Pt : TimePartition q}
    {I₁ I₂ : TypedInputSequence T n}
    (h : timeDepConstraintProfile S Pt I₁ = timeDepConstraintProfile S Pt I₂) (i : Fin n) :
    Pt.intervalOf (I₁.arrivalTime i) = Pt.intervalOf (I₂.arrivalTime i) := by
  rw [← timeDepConstraintProfile_snd S Pt I₁ i, h, timeDepConstraintProfile_snd]
/-- Equal time-dependent profiles induce equal time-dependent policy travel costs. -/
theorem timeDepCost_eq_of_timeDepConstraintProfile_eq {M q T n : ℕ} [NeZero q]
    {S : ParallelNetwork M} (Θ : VotMenu T) {P_time : TimePartition q} (P : TimeDepPolicy q T M)
    {I₁ I₂ : TypedInputSequence T n}
    (h : timeDepConstraintProfile S P_time I₁ = timeDepConstraintProfile S P_time I₂) :
    timeDepCost S Θ P_time P I₁ = timeDepCost S Θ P_time P I₂ := by
  rw [timeDepCost_def, timeDepCost_def]; refine Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [td_iv_eq h i, otr_type_eq (congr_arg Prod.fst h)]
theorem isTimeDepInstanceFeasible_iff_of_timeDepConstraintProfile_eq {M q T n : ℕ} [NeZero q]
    {S : ParallelNetwork M} (Θ : VotMenu T) {P_time : TimePartition q}
    {I₁ I₂ : TypedInputSequence T n}
    (h : timeDepConstraintProfile S P_time I₁ = timeDepConstraintProfile S P_time I₂)
    (P : TimeDepPolicy q T M) (α : ℝ) : IsTimeDepInstanceFeasible S Θ P_time I₁ P α ↔
      IsTimeDepInstanceFeasible S Θ P_time I₂ P α := by
  have hotr : otrConstraintProfile S I₁ = otrConstraintProfile S I₂ := congr_arg Prod.fst h
  rw [isTimeDepInstanceFeasible_iff, isTimeDepInstanceFeasible_iff,
    timeDepCost_eq_of_timeDepConstraintProfile_eq Θ P h,
    optFracCost_eq_of_otrConstraintProfile_eq Θ hotr]
  exact and_congr_right fun _ ↦ forall₂_congr fun a l ↦ by
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ if_congr (otr_win_iff hotr a l i)
      (by rw [td_iv_eq h i, otr_type_eq hotr]) (rfl : (0 : ℝ) = 0)]
private lemma measurable_of_factorsThrough {α Ξ : Type*} [MeasurableSpace α] [MeasurableSpace Ξ]
    [Countable Ξ] [MeasurableSingletonClass Ξ] {prof : α → Ξ} (hprof : Measurable prof)
    {g : α → ℝ} (hinv : ∀ {x₁ x₂}, prof x₁ = prof x₂ → g x₁ = g x₂) : Measurable g := by
  classical let gBar (ξ : Ξ) : ℝ := if h : ∃ x, prof x = ξ then g h.choose else 0
  rw [show g = gBar ∘ prof from funext fun x ↦ by
    have hex : ∃ x', prof x' = prof x := ⟨x, rfl⟩
    simpa [gBar, hex] using hinv hex.choose_spec.symm]
  exact (measurable_of_countable gBar).comp hprof
@[fun_prop] theorem measurable_optFracCost_toInputSequence {M T n : ℕ} (S : ParallelNetwork M)
    (Θ : VotMenu T) :
    Measurable (fun I : TypedInputSequence T n ↦ optFracCost S (I.toInputSequence Θ)) :=
  measurable_of_factorsThrough (measurable_otrConstraintProfile S)
    (optFracCost_eq_of_otrConstraintProfile_eq Θ)
@[fun_prop] theorem measurable_timeIndepCost {M T n : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
    (p : TimeIndepPolicy T M) :
    Measurable (fun I : TypedInputSequence T n ↦ timeIndepCost S Θ p I) :=
  measurable_of_factorsThrough (measurable_otrConstraintProfile S)
    (timeIndepCost_eq_of_otrConstraintProfile_eq Θ p)
@[fun_prop] theorem measurable_timeDepCost {M q T n : ℕ} [NeZero q] (S : ParallelNetwork M)
    (Θ : VotMenu T) (P_time : TimePartition q) (P : TimeDepPolicy q T M) :
    Measurable (fun I : TypedInputSequence T n ↦ timeDepCost S Θ P_time P I) :=
  measurable_of_factorsThrough (measurable_timeDepConstraintProfile S P_time)
    (timeDepCost_eq_of_timeDepConstraintProfile_eq Θ P)
/-! ### Section 3: Reduced-Simplex Affine Bijection & Scalarized Constraint Residual -/
/-- Extracts the epigraph competitive-ratio coordinate `α = π_{last}` from `Fin (d + 1) → ℝ`. -/
def extractAlpha {d : ℕ} (π : Fin (d + 1) → ℝ) : ℝ := π (Fin.last d)
theorem extractAlpha_def {d : ℕ} (π : Fin (d + 1) → ℝ) : extractAlpha π = π (Fin.last d) := by rfl
section SimplexDefs
variable {r M : ℕ}
/-- Extracts the `r × (M - 1)` reduced policy coordinates from `π : Fin (r * (M - 1) + 1) → ℝ`. -/
def extractReduced (π : Fin (r * (M - 1) + 1) → ℝ) : Fin r → Fin (M - 1) → ℝ :=
  fun u b ↦ π (Fin.castSucc (finProdFinEquiv (u, b)))
theorem extractReduced_def (π : Fin (r * (M - 1) + 1) → ℝ) :
    extractReduced π = fun u b ↦ π (Fin.castSucc (finProdFinEquiv (u, b))) := by rfl
@[simp, grind =] theorem extractReduced_apply (π : Fin (r * (M - 1) + 1) → ℝ) (u : Fin r)
    (b : Fin (M - 1)) : extractReduced π u b = π (Fin.castSucc (finProdFinEquiv (u, b))) := by rfl
private def packReduced (y : Fin r → Fin (M - 1) → ℝ) (α : ℝ) : Fin (r * (M - 1) + 1) → ℝ :=
  Fin.lastCases α fun k ↦ y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
private lemma extractReduced_packReduced (y : Fin r → Fin (M - 1) → ℝ) (α : ℝ) :
    extractReduced (packReduced y α) = y := by
  ext u b; simp only [extractReduced_apply, packReduced, Fin.lastCases_castSucc,
    Equiv.symm_apply_apply]
private lemma extractAlpha_packReduced (y : Fin r → Fin (M - 1) → ℝ) (α : ℝ) :
    extractAlpha (packReduced y α) = α := by simp [extractAlpha_def, packReduced]
private lemma packReduced_extract (π : Fin (r * (M - 1) + 1) → ℝ) :
    packReduced (extractReduced π) (extractAlpha π) = π := by
  ext k; refine Fin.lastCases (by simp [packReduced, extractAlpha_def]) (fun i ↦ ?_) k
  obtain ⟨⟨u, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [packReduced, Fin.lastCases_castSucc, Equiv.symm_apply_apply, extractReduced_apply]
/-- Reduced-simplex membership on `r` blocks of `M - 1` nonnegative coordinates with sum `≤ 1`. -/
def IsReducedSimplex (y : Fin r → Fin (M - 1) → ℝ) : Prop :=
  (∀ u b, 0 ≤ y u b) ∧ ∀ u, ∑ b : Fin (M - 1), y u b ≤ 1
theorem isReducedSimplex_def (y : Fin r → Fin (M - 1) → ℝ) :
    IsReducedSimplex y = ((∀ u b, 0 ≤ y u b) ∧ ∀ u, ∑ b : Fin (M - 1), y u b ≤ 1) := by rfl
theorem isReducedSimplex_iff {y : Fin r → Fin (M - 1) → ℝ} :
    IsReducedSimplex y ↔ (∀ u b, 0 ≤ y u b) ∧ ∀ u, ∑ b : Fin (M - 1), y u b ≤ 1 := by rfl
/-- Projection of an indexed `Fin M` policy onto its first `M - 1` coordinates. -/
def projectSimplex (p : Fin r → Fin M → ℝ) : Fin r → Fin (M - 1) → ℝ :=
  fun u b ↦ p u ⟨b.val, by omega⟩
theorem projectSimplex_def (p : Fin r → Fin M → ℝ) :
    projectSimplex p = fun u b ↦ p u ⟨b.val, by omega⟩ := by rfl
@[simp, grind =] theorem projectSimplex_apply (p : Fin r → Fin M → ℝ) (u : Fin r)
    (b : Fin (M - 1)) : projectSimplex p u b = p u ⟨b.val, by omega⟩ := by rfl
/-- Affine reconstruction of full `Fin M` probability vectors from `M - 1` coordinates. -/
def liftReducedSimplex (y : Fin r → Fin (M - 1) → ℝ) : Fin r → Fin M → ℝ :=
  fun u a ↦ if h : a.val < M - 1 then y u ⟨a.val, h⟩ else 1 - ∑ b : Fin (M - 1), y u b
theorem liftReducedSimplex_def (y : Fin r → Fin (M - 1) → ℝ) : liftReducedSimplex y =
    fun u a ↦ if h : a.val < M - 1 then y u ⟨a.val, h⟩ else 1 - ∑ b : Fin (M - 1), y u b := by rfl
@[simp, grind =] theorem liftReducedSimplex_apply (y : Fin r → Fin (M - 1) → ℝ) (u : Fin r)
    (a : Fin M) : liftReducedSimplex y u a =
      if h : a.val < M - 1 then y u ⟨a.val, h⟩ else 1 - ∑ b : Fin (M - 1), y u b := by rfl
/-- `liftReducedSimplex` preserves affine combinations whenever `c₁ + c₂ = 1`. -/
theorem liftReducedSimplex_affine (y₁ y₂ : Fin r → Fin (M - 1) → ℝ) {c₁ c₂ : ℝ}
    (hc : c₁ + c₂ = 1) : liftReducedSimplex (c₁ • y₁ + c₂ • y₂) =
      c₁ • liftReducedSimplex y₁ + c₂ • liftReducedSimplex y₂ := by
  ext u a; simp only [liftReducedSimplex_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> [rfl; (rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith)]
@[simp] theorem projectSimplex_liftReducedSimplex (y : Fin r → Fin (M - 1) → ℝ) :
    projectSimplex (liftReducedSimplex y) = y := by ext u b; simp [b.isLt]
/-- Right-inverse identity `liftReducedSimplex (projectSimplex p) = p` on unit-sum slices. -/
theorem liftReducedSimplex_projectSimplex [NeZero M] {p : Fin r → Fin M → ℝ}
    (hsum : ∀ u, ∑ a, p u a = 1) : liftReducedSimplex (projectSimplex p) = p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  ext u a; simp only [liftReducedSimplex_apply, projectSimplex_apply]; split_ifs with ha
  · rfl
  · have hlast : a = Fin.last m := Fin.ext (by simp only [Fin.val_last]; have := a.isLt; omega)
    have hsplit := Fin.sum_univ_castSucc (p u)
    rw [hsum u, ← hlast] at hsplit; exact (eq_sub_of_add_eq' hsplit.symm).symm
@[simp] theorem isSimplexPolicy_liftReducedSimplex_iff [NeZero M] {y : Fin r → Fin (M - 1) → ℝ} :
    IsSimplexPolicy (liftReducedSimplex y) ↔ IsReducedSimplex y := by
  rw [isSimplexPolicy_iff, isReducedSimplex_iff]
  refine ⟨fun ⟨hnonneg, _⟩ ↦ ⟨fun u b ↦ by simpa [b.isLt] using hnonneg u ⟨b.val, by omega⟩,
    fun u ↦ ?_⟩, fun ⟨hnonneg, hle⟩ ↦ ⟨fun u a ↦ ?_, fun u ↦ ?_⟩⟩
  · have hlast := hnonneg u ⟨M - 1, Nat.sub_lt (NeZero.pos M) Nat.one_pos⟩
    simp only [liftReducedSimplex_apply, lt_irrefl, ↓reduceDIte] at hlast; linarith
  · simp only [liftReducedSimplex_apply]; split_ifs with ha <;>
      [exact hnonneg u ⟨a.val, ha⟩; linarith [hle u]]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
    rw [Fin.sum_univ_castSucc, show (∑ b : Fin m, liftReducedSimplex y u b.castSucc) =
      ∑ b : Fin m, y u b from Finset.sum_congr rfl fun b _ ↦ by simp [b.isLt]]; simp [Fin.last]
theorem mem_stdSimplex_liftReducedSimplex_iff [NeZero M] {y : Fin r → Fin (M - 1) → ℝ} :
    (∀ u, liftReducedSimplex y u ∈
        Set.range (fun w : Convexity.StdSimplex ℝ (Fin M) ↦ (w.weights : Fin M → ℝ))) ↔
      IsReducedSimplex y := by
  rw [← isSimplexPolicy_iff_mem_stdSimplex, isSimplexPolicy_liftReducedSimplex_iff]
end SimplexDefs
section Residual
variable {M T n r : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
  (idx : TypedInputSequence T n → Fin n → Fin r)
private noncomputable def crRes (I : TypedInputSequence T n) (p : Fin r → Fin M → ℝ) (α : ℝ) :
    ℝ := (∑ i, ∑ a, p (idx I i) a * Θ.vot (I.typeIdx i) * S.travelTime a) -
    α * optFracCost S (I.toInputSequence Θ)
private noncomputable def capRes (I : TypedInputSequence T n) (p : Fin r → Fin M → ℝ)
    (al : Fin M × Fin n) : ℝ :=
  (∑ i, (if I.arrivalTime al.2 ∈ Set.Icc (I.arrivalTime i) (I.arrivalTime i + S.travelTime al.1)
    then (1 : ℝ) else 0) * p (idx I i) al.1) - (S.capacity al.1 : ℝ)
private noncomputable def indexedResidual (p : Fin r → Fin M → ℝ) (α : ℝ)
    (I : TypedInputSequence T n) : ℝ :=
  if h : (Finset.univ : Finset (Fin M × Fin n)).Nonempty then
    max (crRes S Θ idx I p α) (Finset.univ.sup' h (capRes S idx I p)) else crRes S Θ idx I p α
private lemma indexedResidual_le_iff (p : Fin r → Fin M → ℝ) (α : ℝ)
    (I : TypedInputSequence T n) {B : ℝ} : indexedResidual S Θ idx p α I ≤ B ↔
      crRes S Θ idx I p α ≤ B ∧ ∀ (a : Fin M) (l : Fin n), capRes S idx I p (a, l) ≤ B := by
  dsimp only [indexedResidual]; split_ifs with hne
  · rw [max_le_iff, Finset.sup'_le_iff]
    exact and_congr_right fun _ ↦ ⟨fun h a l ↦ h (a, l) (Finset.mem_univ _),
      fun h ⟨a, l⟩ _ ↦ h a l⟩
  · exact ⟨fun h ↦ ⟨h, fun a l ↦ False.elim (hne ⟨(a, l), Finset.mem_univ _⟩)⟩, fun h ↦ h.1⟩
private lemma indexedResidual_congr (p : Fin r → Fin M → ℝ) (α : ℝ)
    {I₁ I₂ : TypedInputSequence T n} (htype : I₁.typeIdx = I₂.typeIdx)
    (hidx : ∀ i, idx I₁ i = idx I₂ i)
    (hopt : optFracCost S (I₁.toInputSequence Θ) = optFracCost S (I₂.toInputSequence Θ))
    (hwin : ∀ (a : Fin M) (l i : Fin n),
      (I₁.arrivalTime l ∈ Set.Icc (I₁.arrivalTime i) (I₁.arrivalTime i + S.travelTime a) ↔
        I₂.arrivalTime l ∈ Set.Icc (I₂.arrivalTime i) (I₂.arrivalTime i + S.travelTime a))) :
    indexedResidual S Θ idx p α I₁ = indexedResidual S Θ idx p α I₂ := by
  have hcr : crRes S Θ idx I₁ p α = crRes S Θ idx I₂ p α := by
    dsimp only [crRes]; rw [hopt]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [hidx i, htype]
  have hcap : capRes S idx I₁ p = capRes S idx I₂ p := by
    funext ⟨a, l⟩; dsimp only [capRes]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [if_congr (hwin a l i) rfl rfl, hidx i]
  dsimp only [indexedResidual]; rw [hcr, hcap]
end Residual
@[fun_prop] private lemma continuous_liftCoord {r M : ℕ} (u : Fin r) (a : Fin M) :
    Continuous (fun π : Fin (r * (M - 1) + 1) → ℝ ↦
      liftReducedSimplex (extractReduced π) u a) := by
  simp only [liftReducedSimplex_apply, extractReduced_apply]; split_ifs <;> fun_prop
private lemma cont_convex_indexedResidual {M T n r : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
    (idx : TypedInputSequence T n → Fin n → Fin r) (I : TypedInputSequence T n) :
    Continuous (fun π : Fin (r * (M - 1) + 1) → ℝ ↦
        indexedResidual S Θ idx (liftReducedSimplex (extractReduced π)) (extractAlpha π) I) ∧
      ConvexOn ℝ Set.univ (fun π : Fin (r * (M - 1) + 1) → ℝ ↦
        indexedResidual S Θ idx (liftReducedSimplex (extractReduced π)) (extractAlpha π) I) := by
  let g (π : Fin (r * (M - 1) + 1) → ℝ) :=
    crRes S Θ idx I (liftReducedSimplex (extractReduced π)) (extractAlpha π)
  let h (al : Fin M × Fin n) (π : Fin (r * (M - 1) + 1) → ℝ) :=
    capRes S idx I (liftReducedSimplex (extractReduced π)) al
  have hg : Continuous g := by simp only [g, crRes, extractAlpha_def]; fun_prop
  have hh (al : Fin M × Fin n) : Continuous (h al) := by dsimp only [h, capRes]; fun_prop
  have hcont : Continuous (fun π ↦
      indexedResidual S Θ idx (liftReducedSimplex (extractReduced π)) (extractAlpha π) I) := by
    dsimp only [indexedResidual]; split_ifs with hne
    · simpa only [Finset.sup'_apply] using hg.max (Continuous.finset_sup' hne fun al _ ↦ hh al)
    · exact hg
  refine ⟨hcont, convex_univ, fun π₁ _ π₂ _ c₁ c₂ hc₁ hc₂ hc ↦ ?_⟩
  dsimp only; rw [smul_eq_mul, smul_eq_mul, indexedResidual_le_iff]
  have h1 := (indexedResidual_le_iff S Θ idx (liftReducedSimplex (extractReduced π₁))
    (extractAlpha π₁) I).mp le_rfl
  have h2 := (indexedResidual_le_iff S Θ idx (liftReducedSimplex (extractReduced π₂))
    (extractAlpha π₂) I).mp le_rfl
  have hlift (u : Fin r) (a : Fin M) :
      liftReducedSimplex (extractReduced (c₁ • π₁ + c₂ • π₂)) u a =
        c₁ * liftReducedSimplex (extractReduced π₁) u a +
        c₂ * liftReducedSimplex (extractReduced π₂) u a :=
    congr_fun (congr_fun (liftReducedSimplex_affine _ _ hc) u) a
  have hg_aff : g (c₁ • π₁ + c₂ • π₂) = c₁ * g π₁ + c₂ * g π₂ := by
    simp only [g, crRes, hlift, extractAlpha_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]; ring
  refine ⟨by change g _ ≤ _; nlinarith [h1.1, h2.1], fun a l ↦ ?_⟩
  have hh_aff : h (a, l) (c₁ • π₁ + c₂ • π₂) = c₁ * h (a, l) π₁ + c₂ * h (a, l) π₂ := by
    simp only [h, capRes, hlift, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, mul_left_comm]
    linear_combination (S.capacity a : ℝ) * hc
  change h (a, l) _ ≤ _; nlinarith [h1.2 a l, h2.2 a l]
private lemma isClosed_isReducedSimplex_extractReduced {r M : ℕ} :
    IsClosed {π : Fin (r * (M - 1) + 1) → ℝ | IsReducedSimplex (extractReduced π)} := by
  have heq : {π : Fin (r * (M - 1) + 1) → ℝ | IsReducedSimplex (extractReduced π)} =
      (⋂ (u : Fin r) (b : Fin (M - 1)), {π | 0 ≤ extractReduced π u b}) ∩
        ⋂ u : Fin r, {π | ∑ b : Fin (M - 1), extractReduced π u b ≤ 1} := by
    ext π; simp [isReducedSimplex_iff]
  exact heq ▸ (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (by simp only [extractReduced_apply]; fun_prop)).inter
    (isClosed_iInter fun _ ↦
      isClosed_le (by simp only [extractReduced_apply]; fun_prop) continuous_const)
private noncomputable def mkIndexedProgram {M T n r : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
    (idx : TypedInputSequence T n → Fin n → Fin r) (S_α : Set ℝ) (hS_cl : IsClosed S_α)
    (hS_cv : Convex ℝ S_α) (hmeas : ∀ π : Fin (r * (M - 1) + 1) → ℝ, Measurable fun I ↦
      indexedResidual S Θ idx (liftReducedSimplex (extractReduced π)) (extractAlpha π) I) :
    ScenarioConvexProgram (r * (M - 1) + 1) (TypedInputSequence T n) :=
  have hcv : Convex ℝ {π : Fin (r * (M - 1) + 1) → ℝ |
      IsReducedSimplex (extractReduced π) ∧ extractAlpha π ∈ S_α} :=
    fun π₁ h₁ π₂ h₂ c₁ c₂ hc₁ hc₂ hsum ↦ ⟨⟨fun u b ↦ add_nonneg (mul_nonneg hc₁ (h₁.1.1 u b))
      (mul_nonneg hc₂ (h₂.1.1 u b)), fun u ↦ by
        change ∑ b, (c₁ * extractReduced π₁ u b + c₂ * extractReduced π₂ u b) ≤ 1
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        nlinarith [h₁.1.2 u, h₂.1.2 u]⟩,
      by simpa only [extractAlpha_def, Pi.add_apply, Pi.smul_apply] using
        hS_cv h₁.2 h₂.2 hc₁ hc₂ hsum⟩
  { domain := {π | IsReducedSimplex (extractReduced π) ∧ extractAlpha π ∈ S_α}
    domain_closed := isClosed_isReducedSimplex_extractReduced.inter
      (hS_cl.preimage (continuous_apply (Fin.last _)))
    domain_convex := hcv, cost := Pi.single (Fin.last (r * (M - 1))) 1
    constraint π I :=
      indexedResidual S Θ idx (liftReducedSimplex (extractReduced π)) (extractAlpha π) I
    constraint_continuous I := (cont_convex_indexedResidual S Θ idx I).1
    constraint_convex I :=
      (cont_convex_indexedResidual S Θ idx I).2.subset (Set.subset_univ _) hcv
    constraint_measurable := hmeas }
private lemma mem_sampleFeasibleSet_mkIndexedProgram {M T n r K : ℕ} (S : ParallelNetwork M)
    (Θ : VotMenu T) (idx : TypedInputSequence T n → Fin n → Fin r) (S_α : Set ℝ)
    (hcl : IsClosed S_α) (hcv : Convex ℝ S_α) (hmeas) (ω : Fin K → TypedInputSequence T n)
    (π : Fin (r * (M - 1) + 1) → ℝ) :
    π ∈ sampleFeasibleSet (mkIndexedProgram S Θ idx S_α hcl hcv hmeas) ω ↔
      (IsReducedSimplex (extractReduced π) ∧ ∀ k,
        (mkIndexedProgram S Θ idx S_α hcl hcv hmeas).constraint π (ω k) ≤ 0) ∧
      extractAlpha π ∈ S_α := by
  simp only [mem_subsampleFeasibleSet_iff, mkIndexedProgram, Set.mem_ofPred_eq,
    Finset.mem_univ, forall_true_left]; tauto
private lemma isCompact_reducedDomain_Icc {r M : ℕ} (αMax : ℝ) :
    IsCompact {π : Fin (r * (M - 1) + 1) → ℝ |
      IsReducedSimplex (extractReduced π) ∧ extractAlpha π ∈ Set.Icc 1 αMax} := by
  refine (isCompact_univ_pi (s := Fin.lastCases (motive := fun _ ↦ Set ℝ) (Set.Icc 1 αMax)
      fun _ ↦ Set.Icc 0 1) fun k ↦ ?_).of_isClosed_subset
    (isClosed_isReducedSimplex_extractReduced.inter
      (isClosed_Icc.preimage (continuous_apply (Fin.last _)))) fun π ⟨hred, hα⟩ k _ ↦ ?_
  · refine Fin.lastCases ?_ (fun _ ↦ ?_) k <;> simpa using isCompact_Icc
  rw [isReducedSimplex_iff] at hred
  refine Fin.lastCases (by simpa [extractAlpha_def] using hα) (fun i ↦ ?_) k
  simp only [Fin.lastCases_castSucc]; obtain ⟨⟨u, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact ⟨hred.1 u b, (Finset.single_le_sum (fun b' _ ↦ hred.1 u b')
    (Finset.mem_univ b)).trans (hred.2 u)⟩
private lemma csInf_epigraph_eq {d : ℕ} {Pol : Type*} {F : Set (Fin (d + 1) → ℝ)}
    {Feas : Pol → ℝ → Prop} {αMax : ℝ} (extP : (Fin (d + 1) → ℝ) → Pol)
    (packP : Pol → ℝ → Fin (d + 1) → ℝ) (hF : ∀ π, π ∈ F ↔ Feas (extP π) (extractAlpha π) ∧
      extractAlpha π ∈ Set.Icc 1 αMax) (hbdd : ∀ p α, Feas p α → 1 ≤ α)
    (hopt : ∀ p₀ α₀, Feas p₀ α₀ → ∃ pS, Feas pS (sInf {α | ∃ p, Feas p α}) ∧
      extP (packP pS (sInf {α | ∃ p, Feas p α})) = pS ∧
      extractAlpha (packP pS (sInf {α | ∃ p, Feas p α})) = sInf {α | ∃ p, Feas p α})
    (hne : F.Nonempty) : sInf ((dotProduct (Pi.single (Fin.last d) (1 : ℝ))) '' F) =
      sInf {α | ∃ p, Feas p α} := by
  rcases hne with ⟨π₀, hπ₀⟩; rw [hF] at hπ₀
  have hb : BddBelow {α | ∃ p, Feas p α} := ⟨1, fun _ ⟨p, hp⟩ ↦ hbdd p _ hp⟩
  rcases hopt _ _ hπ₀.1 with ⟨pS, hpS, hext, hα⟩
  refine IsLeast.csInf_eq ⟨⟨packP pS (sInf {α | ∃ p, Feas p α}),
    by rw [hF, hext, hα]; exact ⟨hpS, hbdd _ _ hpS, (csInf_le hb ⟨_, hπ₀.1⟩).trans hπ₀.2.2⟩,
    by simpa [extractAlpha_def] using hα⟩, by
      rintro _ ⟨π, hπ, rfl⟩; simpa [extractAlpha_def] using csInf_le hb ⟨_, ((hF π).mp hπ).1⟩⟩
/-! ### Section 4: Concrete Time-Independent & Time-Dependent `ScenarioConvexProgram`s -/
/-- Reconstructs a time-independent routing policy from `π : Fin (T * (M - 1) + 1) → ℝ`. -/
def extractTimeIndepPolicy {T M : ℕ} (π : Fin (T * (M - 1) + 1) → ℝ) : TimeIndepPolicy T M :=
  liftReducedSimplex (extractReduced π)
theorem extractTimeIndepPolicy_def {T M : ℕ} (π : Fin (T * (M - 1) + 1) → ℝ) :
    extractTimeIndepPolicy π = liftReducedSimplex (extractReduced π) := by rfl
/-- Packs a time-independent routing policy `p` and epigraph scalar `α`. -/
def packTimeIndepPolicy {T M : ℕ} (p : TimeIndepPolicy T M) (α : ℝ) :
    Fin (T * (M - 1) + 1) → ℝ := packReduced (projectSimplex p) α
theorem packTimeIndepPolicy_def {T M : ℕ} (p : TimeIndepPolicy T M) (α : ℝ) :
    packTimeIndepPolicy p α = Fin.lastCases α fun k ↦
      projectSimplex p (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl
@[simp] theorem extractAlpha_packTimeIndepPolicy {T M : ℕ} (p : TimeIndepPolicy T M) (α : ℝ) :
    extractAlpha (packTimeIndepPolicy p α) = α := by exact extractAlpha_packReduced _ α
theorem extractTimeIndepPolicy_packTimeIndepPolicy {T M : ℕ} [NeZero M] {p : TimeIndepPolicy T M}
    (hp : IsSimplexPolicy p) (α : ℝ) : extractTimeIndepPolicy (packTimeIndepPolicy p α) = p := by
  rw [extractTimeIndepPolicy_def, show extractReduced (packTimeIndepPolicy p α) = projectSimplex p
    from extractReduced_packReduced _ α]
  exact liftReducedSimplex_projectSimplex (isSimplexPolicy_iff.mp hp).2
@[simp] theorem packTimeIndepPolicy_extract {T M : ℕ} (π : Fin (T * (M - 1) + 1) → ℝ) :
    packTimeIndepPolicy (extractTimeIndepPolicy π) (extractAlpha π) = π := by
  change packReduced (projectSimplex (liftReducedSimplex (extractReduced π))) (extractAlpha π) = π
  rw [projectSimplex_liftReducedSimplex, packReduced_extract]
private lemma indexedResidual_timeIndep_eq {M T n : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
    (p : Fin T → Fin M → ℝ) (α : ℝ) {I₁ I₂ : TypedInputSequence T n}
    (h : otrConstraintProfile S I₁ = otrConstraintProfile S I₂) :
    indexedResidual S Θ (·.typeIdx ·) p α I₁ = indexedResidual S Θ (·.typeIdx ·) p α I₂ :=
  indexedResidual_congr S Θ _ _ _ (otr_type_eq h) (congr_fun (otr_type_eq h))
    (optFracCost_eq_of_otrConstraintProfile_eq Θ h) (otr_win_iff h)
section TimeIndep
variable {T M : ℕ} (S : ParallelNetwork M) (Θ : VotMenu T)
/-- Scenario convex program representation of the time-independent offline LP. -/
noncomputable def timeIndepScenarioProgram (n : ℕ) :
    ScenarioConvexProgram (T * (M - 1) + 1) (TypedInputSequence T n) :=
  mkIndexedProgram S Θ (·.typeIdx ·) (Set.Ici 1) isClosed_Ici (convex_Ici 1) fun _ ↦
    measurable_of_factorsThrough (measurable_otrConstraintProfile S)
      (indexedResidual_timeIndep_eq S Θ _ _)
/-- Compact-domain scenario convex program for the time-independent offline LP on `[1, αMax]`. -/
noncomputable def timeIndepCompactScenarioProgram (n : ℕ) (αMax : ℝ) :
    ScenarioConvexProgram (T * (M - 1) + 1) (TypedInputSequence T n) :=
  mkIndexedProgram S Θ (·.typeIdx ·) (Set.Icc 1 αMax) isClosed_Icc (convex_Icc 1 αMax) fun _ ↦
    measurable_of_factorsThrough (measurable_otrConstraintProfile S)
      (indexedResidual_timeIndep_eq S Θ _ _)
@[simp] theorem dotProduct_cost_timeIndepScenarioProgram (n : ℕ) (π : Fin (T * (M - 1) + 1) → ℝ) :
    dotProduct (timeIndepScenarioProgram S Θ n).cost π = extractAlpha π := by
  simp [timeIndepScenarioProgram, mkIndexedProgram, extractAlpha_def]
@[simp] theorem dotProduct_cost_timeIndepCompactScenarioProgram (n : ℕ) (αMax : ℝ)
    (π : Fin (T * (M - 1) + 1) → ℝ) :
    dotProduct (timeIndepCompactScenarioProgram S Θ n αMax).cost π = extractAlpha π := by
  simp [timeIndepCompactScenarioProgram, mkIndexedProgram, extractAlpha_def]
@[simp] theorem constraint_timeIndepScenarioProgram_le_zero_iff {n : ℕ}
    (π : Fin (T * (M - 1) + 1) → ℝ) (I : TypedInputSequence T n) :
    (timeIndepScenarioProgram S Θ n).constraint π I ≤ 0 ↔
      IsTimeIndepInstanceFeasible S Θ I (extractTimeIndepPolicy π) (extractAlpha π) := by
  change indexedResidual S Θ (·.typeIdx ·) (extractTimeIndepPolicy π) (extractAlpha π) I ≤ 0 ↔ _
  simp only [indexedResidual_le_iff, crRes, capRes, sub_nonpos, ite_mul, one_mul, zero_mul,
    isTimeIndepInstanceFeasible_iff, timeIndepCost_def]
@[simp] theorem constraint_timeIndepCompactScenarioProgram_le_zero_iff {n : ℕ} (αMax : ℝ)
    (π : Fin (T * (M - 1) + 1) → ℝ) (I : TypedInputSequence T n) :
    (timeIndepCompactScenarioProgram S Θ n αMax).constraint π I ≤ 0 ↔
      IsTimeIndepInstanceFeasible S Θ I (extractTimeIndepPolicy π) (extractAlpha π) :=
  constraint_timeIndepScenarioProgram_le_zero_iff S Θ π I
/-- Violation risk of `timeIndepScenarioProgram`. -/
theorem scenarioRisk_timeIndepScenarioProgram_eq {n : ℕ} (ℙ : Measure (TypedInputSequence T n))
    (π : Fin (T * (M - 1) + 1) → ℝ) : scenarioRisk (timeIndepScenarioProgram S Θ n) ℙ π =
      ℙ.real {I | ¬ IsTimeIndepInstanceFeasible S Θ I (extractTimeIndepPolicy π)
        (extractAlpha π)} := by rw [scenarioRisk_def]; congr 1; ext I; simp [← not_le]
theorem scenarioRisk_timeIndepCompactScenarioProgram_eq {n : ℕ} (αMax : ℝ)
    (ℙ : Measure (TypedInputSequence T n)) (π : Fin (T * (M - 1) + 1) → ℝ) :
    scenarioRisk (timeIndepCompactScenarioProgram S Θ n αMax) ℙ π =
      ℙ.real {I | ¬ IsTimeIndepInstanceFeasible S Θ I (extractTimeIndepPolicy π)
        (extractAlpha π)} := by rw [scenarioRisk_def]; congr 1; ext I; simp [← not_le]
theorem constraint_timeIndepScenarioProgram_eq_of_otrConstraintProfile_eq {n : ℕ}
    (π : Fin (T * (M - 1) + 1) → ℝ) {I₁ I₂ : TypedInputSequence T n}
    (h : otrConstraintProfile S I₁ = otrConstraintProfile S I₂) :
    (timeIndepScenarioProgram S Θ n).constraint π I₁ =
      (timeIndepScenarioProgram S Θ n).constraint π I₂ := indexedResidual_timeIndep_eq S Θ _ _ h
theorem constraint_timeIndepCompactScenarioProgram_eq_of_otrConstraintProfile_eq {n : ℕ}
    (αMax : ℝ) (π : Fin (T * (M - 1) + 1) → ℝ) {I₁ I₂ : TypedInputSequence T n}
    (h : otrConstraintProfile S I₁ = otrConstraintProfile S I₂) :
    (timeIndepCompactScenarioProgram S Θ n αMax).constraint π I₁ =
      (timeIndepCompactScenarioProgram S Θ n αMax).constraint π I₂ :=
  indexedResidual_timeIndep_eq S Θ _ _ h
/-- Compactness of `(timeIndepCompactScenarioProgram S Θ n αMax).domain`. -/
theorem isCompact_domain_timeIndepCompactScenarioProgram (n : ℕ) (αMax : ℝ) :
    IsCompact (timeIndepCompactScenarioProgram S Θ n αMax).domain := isCompact_reducedDomain_Icc _
theorem mem_sampleFeasibleSet_timeIndepScenarioProgram_iff [NeZero M] {n K : ℕ}
    (ω : Fin K → TypedInputSequence T n) (π : Fin (T * (M - 1) + 1) → ℝ) :
    π ∈ sampleFeasibleSet (timeIndepScenarioProgram S Θ n) ω ↔
      IsTimeIndepLPFeasible S Θ ω (extractTimeIndepPolicy π) (extractAlpha π) ∧
        1 ≤ extractAlpha π := by
  simpa only [timeIndepScenarioProgram, mem_sampleFeasibleSet_mkIndexedProgram, Set.mem_Ici,
    isTimeIndepLPFeasible_iff, extractTimeIndepPolicy_def, isSimplexPolicy_liftReducedSimplex_iff]
    using and_congr_left' (and_congr_right' <| forall_congr' fun k ↦
      constraint_timeIndepScenarioProgram_le_zero_iff S Θ π (ω k))
theorem mem_sampleFeasibleSet_timeIndepScenarioProgram_iff_of_pos [NeZero M] {n K : ℕ}
    {ω : Fin K → TypedInputSequence T n} (hK : 0 < K) (hn : 0 < n)
    (π : Fin (T * (M - 1) + 1) → ℝ) : π ∈ sampleFeasibleSet (timeIndepScenarioProgram S Θ n) ω ↔
      IsTimeIndepLPFeasible S Θ ω (extractTimeIndepPolicy π) (extractAlpha π) := by
  rw [mem_sampleFeasibleSet_timeIndepScenarioProgram_iff]
  exact ⟨And.left, fun hLP ↦ ⟨hLP, one_le_of_isTimeIndepInstanceFeasible hn
    (isTimeIndepLPFeasible_iff.mp hLP).1 ((isTimeIndepLPFeasible_iff.mp hLP).2 ⟨0, hK⟩)⟩⟩
theorem mem_sampleFeasibleSet_timeIndepCompactScenarioProgram_iff [NeZero M] {n K : ℕ} (αMax : ℝ)
    (ω : Fin K → TypedInputSequence T n) (π : Fin (T * (M - 1) + 1) → ℝ) :
    π ∈ sampleFeasibleSet (timeIndepCompactScenarioProgram S Θ n αMax) ω ↔
      IsTimeIndepLPFeasible S Θ ω (extractTimeIndepPolicy π) (extractAlpha π) ∧
        extractAlpha π ∈ Set.Icc 1 αMax := by
  simpa only [timeIndepCompactScenarioProgram, mem_sampleFeasibleSet_mkIndexedProgram,
    isTimeIndepLPFeasible_iff, extractTimeIndepPolicy_def, isSimplexPolicy_liftReducedSimplex_iff]
    using and_congr_left' (and_congr_right' <| forall_congr' fun k ↦
      constraint_timeIndepCompactScenarioProgram_le_zero_iff S Θ αMax π (ω k))
private lemma isTimeIndepLPFeasible_constArc_of_le_capacity [NeZero M] {n K : ℕ}
    (ω : Fin K → TypedInputSequence T n) {a : Fin M} (ha : n ≤ S.capacity a) :
    IsTimeIndepLPFeasible S Θ ω (constArcPolicy a) (S.travelTime a / S.travelTime 0) ∧
      1 ≤ S.travelTime a / S.travelTime 0 := by
  have hm : 0 < M := NeZero.pos M; have h0 : (0 : Fin M) = ⟨0, hm⟩ := Fin.ext (by simp)
  have ht0 : 0 < S.travelTime 0 := S.travelTime_pos 0
  refine ⟨isTimeIndepLPFeasible_iff.mpr ⟨isSimplexPolicy_constArcPolicy a, fun k ↦ ?_⟩,
    (one_le_div ht0).mpr (h0 ▸ S.travelTime_zero_le hm a)⟩
  have hcap (b : Fin M) (l : Fin n) : (∑ i, if (ω k).arrivalTime l ∈
      Set.Icc ((ω k).arrivalTime i) ((ω k).arrivalTime i + S.travelTime b)
      then constArcPolicy a ((ω k).typeIdx i) b else 0) ≤ S.capacity b := by
    by_cases hba : b = a
    · subst hba; simp only [constArcPolicy_apply, ↓reduceIte]
      exact (Finset.sum_le_card_nsmul _ _ 1 fun _ _ ↦ by split_ifs <;> norm_num).trans
        (by simpa using (Nat.cast_le.mpr ha : (n : ℝ) ≤ S.capacity b))
    · simp [hba]
  have hsimp := isSimplexPolicy_iff.mp (isSimplexPolicy_constArcPolicy (T := T) a)
  have hx := (isFeasibleFractional_iff S ((ω k).toInputSequence Θ)
    (timeIndepMatrix (constArcPolicy a) (ω k))).mpr
    ⟨fun _ ↦ by simpa only [timeIndepMatrix_apply] using hsimp.2 _,
      fun _ _ ↦ by simpa only [timeIndepMatrix_apply] using hsimp.1 _ _,
      fun b l ↦ by simpa using hcap b l⟩
  have hlow : S.travelTime 0 * ∑ i, ((ω k).toInputSequence Θ).valueOfTime i ≤
      optFracCost S ((ω k).toInputSequence Θ) :=
    h0 ▸ (le_optFracCost_iff ((isFractionalFeasible_iff _ _).mpr ⟨_, hx⟩)).mpr fun _ hx' ↦
      hx'.travelTime_zero_mul_sum_le_matrixCost hm
  rw [isTimeIndepInstanceFeasible_iff]; refine ⟨?_, hcap⟩
  rw [show timeIndepCost S Θ (constArcPolicy a) (ω k) = (S.travelTime a / S.travelTime 0) *
    (S.travelTime 0 * ∑ i, ((ω k).toInputSequence Θ).valueOfTime i) by
      simp [timeIndepCost_def, constArcPolicy_apply, Finset.mul_sum, mul_comm]
      field_simp [ht0.ne']]
  exact mul_le_mul_of_nonneg_left hlow (div_nonneg (S.travelTime_nonneg a) ht0.le)
/-- Slack nonemptiness of `sampleFeasibleSet` for `timeIndepCompactScenarioProgram`. -/
theorem sampleFeasibleSet_timeIndepCompactScenarioProgram_nonempty_of_slack [NeZero M] {n K : ℕ}
    (αMax : ℝ) (ω : Fin K → TypedInputSequence T n)
    (hslack : ∃ a : Fin M, n ≤ S.capacity a ∧ S.travelTime a / S.travelTime 0 ≤ αMax) :
    (sampleFeasibleSet (timeIndepCompactScenarioProgram S Θ n αMax) ω).Nonempty := by
  rcases hslack with ⟨a, ha_cap, ha_rat⟩
  rcases isTimeIndepLPFeasible_constArc_of_le_capacity S Θ ω ha_cap with ⟨hLP, h1le⟩
  refine ⟨packTimeIndepPolicy (constArcPolicy a) (S.travelTime a / S.travelTime 0), ?_⟩
  rw [mem_sampleFeasibleSet_timeIndepCompactScenarioProgram_iff,
    extractTimeIndepPolicy_packTimeIndepPolicy (isSimplexPolicy_constArcPolicy a),
    extractAlpha_packTimeIndepPolicy]; exact ⟨hLP, h1le, ha_rat⟩
end TimeIndep
/-- Optimal value identity for `timeIndepCompactScenarioProgram` when `0 < K` and `0 < n`. -/
theorem sInf_sampleFeasibleSet_timeIndepCompactScenarioProgram_eq {T M n K : ℕ} [NeZero M]
    {S : ParallelNetwork M} {Θ : VotMenu T} {αMax : ℝ} {ω : Fin K → TypedInputSequence T n}
    (hK : 0 < K) (hn : 0 < n)
    (hne : (sampleFeasibleSet (timeIndepCompactScenarioProgram S Θ n αMax) ω).Nonempty) :
    sInf ((dotProduct (timeIndepCompactScenarioProgram S Θ n αMax).cost) ''
      sampleFeasibleSet (timeIndepCompactScenarioProgram S Θ n αMax) ω) =
      timeIndepOptAlpha S Θ ω := by
  rw [timeIndepOptAlpha_def]
  exact csInf_epigraph_eq extractTimeIndepPolicy packTimeIndepPolicy
    (mem_sampleFeasibleSet_timeIndepCompactScenarioProgram_iff S Θ αMax ω)
    (fun _ _ h ↦ one_le_of_isTimeIndepInstanceFeasible hn (isTimeIndepLPFeasible_iff.mp h).1
      ((isTimeIndepLPFeasible_iff.mp h).2 ⟨0, hK⟩)) (fun p₀ α₀ h₀ ↦
      let ⟨pS, hpS⟩ := exists_opt_timeIndepLP ⟨p₀, α₀, h₀⟩
      ⟨pS, timeIndepOptAlpha_def S Θ ω ▸ hpS,
        extractTimeIndepPolicy_packTimeIndepPolicy (isTimeIndepLPFeasible_iff.mp hpS).1 _,
        extractAlpha_packTimeIndepPolicy _ _⟩) hne
/-- Reconstructs a time-dependent routing policy from `π : Fin (q * T * (M - 1) + 1) → ℝ`. -/
def extractTimeDepPolicy {q T M : ℕ} (π : Fin (q * T * (M - 1) + 1) → ℝ) : TimeDepPolicy q T M :=
  fun j t ↦ liftReducedSimplex (extractReduced π) (finProdFinEquiv (j, t))
theorem extractTimeDepPolicy_def {q T M : ℕ} (π : Fin (q * T * (M - 1) + 1) → ℝ) :
    extractTimeDepPolicy π =
      fun j t ↦ liftReducedSimplex (extractReduced π) (finProdFinEquiv (j, t)) := by rfl
/-- Packs a time-dependent routing policy `P` and epigraph scalar `α`. -/
def packTimeDepPolicy {q T M : ℕ} (P : TimeDepPolicy q T M) (α : ℝ) :
    Fin (q * T * (M - 1) + 1) → ℝ :=
  packReduced (projectSimplex fun u ↦ P (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2) α
theorem packTimeDepPolicy_def {q T M : ℕ} (P : TimeDepPolicy q T M) (α : ℝ) :
    packTimeDepPolicy P α = Fin.lastCases α fun k ↦
      let ub := finProdFinEquiv.symm k; let jt := finProdFinEquiv.symm ub.1
      projectSimplex (P jt.1) jt.2 ub.2 := by rfl
@[simp] theorem extractAlpha_packTimeDepPolicy {q T M : ℕ} (P : TimeDepPolicy q T M) (α : ℝ) :
    extractAlpha (packTimeDepPolicy P α) = α := by exact extractAlpha_packReduced _ α
theorem extractTimeDepPolicy_packTimeDepPolicy {q T M : ℕ} [NeZero M] {P : TimeDepPolicy q T M}
    (hP : IsTimeDepSimplexPolicy P) (α : ℝ) :
    extractTimeDepPolicy (packTimeDepPolicy P α) = P := by
  rw [extractTimeDepPolicy_def, packTimeDepPolicy, extractReduced_packReduced,
    liftReducedSimplex_projectSimplex fun _ ↦ (isTimeDepSimplexPolicy_iff.mp hP).2 _ _]
  ext j t a; simp only [Equiv.symm_apply_apply]
@[simp] theorem packTimeDepPolicy_extract {q T M : ℕ} (π : Fin (q * T * (M - 1) + 1) → ℝ) :
    packTimeDepPolicy (extractTimeDepPolicy π) (extractAlpha π) = π := by
  have heq : (fun u ↦ extractTimeDepPolicy π (finProdFinEquiv.symm u).1
      (finProdFinEquiv.symm u).2) = liftReducedSimplex (extractReduced π) := by
    ext u a; simp only [extractTimeDepPolicy_def, Prod.mk.eta, Equiv.apply_symm_apply]
  change packReduced (projectSimplex _) (extractAlpha π) = π
  rw [heq, projectSimplex_liftReducedSimplex, packReduced_extract]
private lemma isTimeDepSimplexPolicy_extractTimeDepPolicy_iff {q T M : ℕ} [NeZero M]
    {π : Fin (q * T * (M - 1) + 1) → ℝ} :
    IsTimeDepSimplexPolicy (extractTimeDepPolicy π) ↔ IsReducedSimplex (extractReduced π) := by
  rw [isTimeDepSimplexPolicy_iff, ← isSimplexPolicy_liftReducedSimplex_iff, isSimplexPolicy_iff]
  exact and_congr
    ⟨fun h u a ↦ by obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective u; exact h j t a,
      fun h j t a ↦ h (finProdFinEquiv (j, t)) a⟩
    ⟨fun h u ↦ by obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective u; exact h j t,
      fun h j t ↦ h (finProdFinEquiv (j, t))⟩
private noncomputable def tdIdx {q T n : ℕ} [NeZero q] (P_time : TimePartition q)
    (I : TypedInputSequence T n) (i : Fin n) : Fin (q * T) :=
  finProdFinEquiv (P_time.intervalOf (I.arrivalTime i), I.typeIdx i)
private lemma indexedResidual_timeDep_eq {M q T n : ℕ} [NeZero q] (S : ParallelNetwork M)
    (Θ : VotMenu T) (P_time : TimePartition q) (p : Fin (q * T) → Fin M → ℝ) (α : ℝ)
    {I₁ I₂ : TypedInputSequence T n}
    (h : timeDepConstraintProfile S P_time I₁ = timeDepConstraintProfile S P_time I₂) :
    indexedResidual S Θ (tdIdx P_time) p α I₁ = indexedResidual S Θ (tdIdx P_time) p α I₂ :=
  have hotr : otrConstraintProfile S I₁ = otrConstraintProfile S I₂ := congr_arg Prod.fst h
  indexedResidual_congr S Θ _ _ _ (otr_type_eq hotr)
    (fun i ↦ by simp only [tdIdx, td_iv_eq h i, otr_type_eq hotr])
    (optFracCost_eq_of_otrConstraintProfile_eq Θ hotr) (otr_win_iff hotr)
section TimeDep
variable {q T M : ℕ} [NeZero q] (S : ParallelNetwork M) (Θ : VotMenu T) (P_time : TimePartition q)
/-- Scenario convex program representation of the time-dependent offline LP. -/
noncomputable def timeDepScenarioProgram (n : ℕ) :
    ScenarioConvexProgram (q * T * (M - 1) + 1) (TypedInputSequence T n) :=
  mkIndexedProgram S Θ (tdIdx P_time) (Set.Ici 1) isClosed_Ici (convex_Ici 1) fun _ ↦
    measurable_of_factorsThrough (measurable_timeDepConstraintProfile S P_time)
      (indexedResidual_timeDep_eq S Θ P_time _ _)
/-- Compact-domain scenario convex program for the time-dependent offline LP on `[1, αMax]`. -/
noncomputable def timeDepCompactScenarioProgram (n : ℕ) (αMax : ℝ) :
    ScenarioConvexProgram (q * T * (M - 1) + 1) (TypedInputSequence T n) :=
  mkIndexedProgram S Θ (tdIdx P_time) (Set.Icc 1 αMax) isClosed_Icc (convex_Icc 1 αMax) fun _ ↦
    measurable_of_factorsThrough (measurable_timeDepConstraintProfile S P_time)
      (indexedResidual_timeDep_eq S Θ P_time _ _)
@[simp] theorem dotProduct_cost_timeDepScenarioProgram (n : ℕ)
    (π : Fin (q * T * (M - 1) + 1) → ℝ) :
    dotProduct (timeDepScenarioProgram S Θ P_time n).cost π = extractAlpha π := by
  simp [timeDepScenarioProgram, mkIndexedProgram, extractAlpha_def]
@[simp] theorem dotProduct_cost_timeDepCompactScenarioProgram (n : ℕ) (αMax : ℝ)
    (π : Fin (q * T * (M - 1) + 1) → ℝ) :
    dotProduct (timeDepCompactScenarioProgram S Θ P_time n αMax).cost π = extractAlpha π := by
  simp [timeDepCompactScenarioProgram, mkIndexedProgram, extractAlpha_def]
@[simp] theorem constraint_timeDepScenarioProgram_le_zero_iff {n : ℕ}
    (π : Fin (q * T * (M - 1) + 1) → ℝ) (I : TypedInputSequence T n) :
    (timeDepScenarioProgram S Θ P_time n).constraint π I ≤ 0 ↔
      IsTimeDepInstanceFeasible S Θ P_time I (extractTimeDepPolicy π) (extractAlpha π) := by
  change indexedResidual S Θ (tdIdx P_time) (liftReducedSimplex (extractReduced π))
    (extractAlpha π) I ≤ 0 ↔ _
  simp only [indexedResidual_le_iff, crRes, capRes, sub_nonpos, ite_mul, one_mul, zero_mul,
    isTimeDepInstanceFeasible_iff, timeDepCost_def]; rfl
@[simp] theorem constraint_timeDepCompactScenarioProgram_le_zero_iff {n : ℕ} (αMax : ℝ)
    (π : Fin (q * T * (M - 1) + 1) → ℝ) (I : TypedInputSequence T n) :
    (timeDepCompactScenarioProgram S Θ P_time n αMax).constraint π I ≤ 0 ↔
      IsTimeDepInstanceFeasible S Θ P_time I (extractTimeDepPolicy π) (extractAlpha π) :=
  constraint_timeDepScenarioProgram_le_zero_iff S Θ P_time π I
/-- Violation risk of `timeDepScenarioProgram`. -/
theorem scenarioRisk_timeDepScenarioProgram_eq {n : ℕ} (ℙ : Measure (TypedInputSequence T n))
    (π : Fin (q * T * (M - 1) + 1) → ℝ) : scenarioRisk (timeDepScenarioProgram S Θ P_time n) ℙ π =
      ℙ.real {I | ¬ IsTimeDepInstanceFeasible S Θ P_time I (extractTimeDepPolicy π)
        (extractAlpha π)} := by rw [scenarioRisk_def]; congr 1; ext I; simp [← not_le]
theorem scenarioRisk_timeDepCompactScenarioProgram_eq {n : ℕ} (αMax : ℝ)
    (ℙ : Measure (TypedInputSequence T n)) (π : Fin (q * T * (M - 1) + 1) → ℝ) :
    scenarioRisk (timeDepCompactScenarioProgram S Θ P_time n αMax) ℙ π =
      ℙ.real {I | ¬ IsTimeDepInstanceFeasible S Θ P_time I (extractTimeDepPolicy π)
        (extractAlpha π)} := by rw [scenarioRisk_def]; congr 1; ext I; simp [← not_le]
theorem constraint_timeDepScenarioProgram_eq_of_timeDepConstraintProfile_eq {n : ℕ}
    (π : Fin (q * T * (M - 1) + 1) → ℝ) {I₁ I₂ : TypedInputSequence T n}
    (h : timeDepConstraintProfile S P_time I₁ = timeDepConstraintProfile S P_time I₂) :
    (timeDepScenarioProgram S Θ P_time n).constraint π I₁ =
      (timeDepScenarioProgram S Θ P_time n).constraint π I₂ :=
  indexedResidual_timeDep_eq S Θ P_time _ _ h
theorem constraint_timeDepCompactScenarioProgram_eq_of_timeDepConstraintProfile_eq {n : ℕ}
    (αMax : ℝ) (π : Fin (q * T * (M - 1) + 1) → ℝ) {I₁ I₂ : TypedInputSequence T n}
    (h : timeDepConstraintProfile S P_time I₁ = timeDepConstraintProfile S P_time I₂) :
    (timeDepCompactScenarioProgram S Θ P_time n αMax).constraint π I₁ =
      (timeDepCompactScenarioProgram S Θ P_time n αMax).constraint π I₂ :=
  indexedResidual_timeDep_eq S Θ P_time _ _ h
/-- Compactness of `(timeDepCompactScenarioProgram S Θ P_time n αMax).domain`. -/
theorem isCompact_domain_timeDepCompactScenarioProgram (n : ℕ) (αMax : ℝ) :
    IsCompact (timeDepCompactScenarioProgram S Θ P_time n αMax).domain :=
  isCompact_reducedDomain_Icc _
theorem mem_sampleFeasibleSet_timeDepScenarioProgram_iff [NeZero M] {n K : ℕ}
    (ω : Fin K → TypedInputSequence T n) (π : Fin (q * T * (M - 1) + 1) → ℝ) :
    π ∈ sampleFeasibleSet (timeDepScenarioProgram S Θ P_time n) ω ↔
      IsTimeDepLPFeasible S Θ P_time ω (extractTimeDepPolicy π) (extractAlpha π) ∧
        1 ≤ extractAlpha π := by
  simpa only [timeDepScenarioProgram, mem_sampleFeasibleSet_mkIndexedProgram, Set.mem_Ici,
    isTimeDepLPFeasible_iff, isTimeDepSimplexPolicy_extractTimeDepPolicy_iff]
    using and_congr_left' (and_congr_right' <| forall_congr' fun k ↦
      constraint_timeDepScenarioProgram_le_zero_iff S Θ P_time π (ω k))
theorem mem_sampleFeasibleSet_timeDepScenarioProgram_iff_of_pos [NeZero M] {n K : ℕ}
    {ω : Fin K → TypedInputSequence T n} (hK : 0 < K) (hn : 0 < n)
    (π : Fin (q * T * (M - 1) + 1) → ℝ) :
    π ∈ sampleFeasibleSet (timeDepScenarioProgram S Θ P_time n) ω ↔
      IsTimeDepLPFeasible S Θ P_time ω (extractTimeDepPolicy π) (extractAlpha π) := by
  rw [mem_sampleFeasibleSet_timeDepScenarioProgram_iff]
  exact ⟨And.left, fun hLP ↦ ⟨hLP, one_le_of_isTimeDepInstanceFeasible hn
    (isTimeDepLPFeasible_iff.mp hLP).1 ((isTimeDepLPFeasible_iff.mp hLP).2 ⟨0, hK⟩)⟩⟩
theorem mem_sampleFeasibleSet_timeDepCompactScenarioProgram_iff [NeZero M] {n K : ℕ} (αMax : ℝ)
    (ω : Fin K → TypedInputSequence T n) (π : Fin (q * T * (M - 1) + 1) → ℝ) :
    π ∈ sampleFeasibleSet (timeDepCompactScenarioProgram S Θ P_time n αMax) ω ↔
      IsTimeDepLPFeasible S Θ P_time ω (extractTimeDepPolicy π) (extractAlpha π) ∧
        extractAlpha π ∈ Set.Icc 1 αMax := by
  simpa only [timeDepCompactScenarioProgram, mem_sampleFeasibleSet_mkIndexedProgram,
    isTimeDepLPFeasible_iff, isTimeDepSimplexPolicy_extractTimeDepPolicy_iff]
    using and_congr_left' (and_congr_right' <| forall_congr' fun k ↦
      constraint_timeDepCompactScenarioProgram_le_zero_iff S Θ P_time αMax π (ω k))
/-- Slack nonemptiness of `sampleFeasibleSet` for `timeDepCompactScenarioProgram`. -/
theorem sampleFeasibleSet_timeDepCompactScenarioProgram_nonempty_of_slack [NeZero M] {n K : ℕ}
    (αMax : ℝ) (ω : Fin K → TypedInputSequence T n)
    (hslack : ∃ a : Fin M, n ≤ S.capacity a ∧ S.travelTime a / S.travelTime 0 ≤ αMax) :
    (sampleFeasibleSet (timeDepCompactScenarioProgram S Θ P_time n αMax) ω).Nonempty := by
  rcases hslack with ⟨a, ha_cap, ha_rat⟩
  rcases isTimeIndepLPFeasible_constArc_of_le_capacity S Θ ω ha_cap with ⟨hLP, h1le⟩
  have hTD := (isTimeDepLPFeasible_embedTimeIndep_iff S Θ P_time ω _ _).mpr hLP
  refine ⟨packTimeDepPolicy (embedTimeIndep q (constArcPolicy a))
    (S.travelTime a / S.travelTime 0), ?_⟩
  rw [mem_sampleFeasibleSet_timeDepCompactScenarioProgram_iff,
    extractTimeDepPolicy_packTimeDepPolicy ((isTimeDepSimplexPolicy_embedTimeIndep _).mpr
      (isSimplexPolicy_constArcPolicy a)), extractAlpha_packTimeDepPolicy]
  exact ⟨hTD, h1le, ha_rat⟩
end TimeDep
/-- Optimal value identity for `timeDepCompactScenarioProgram` when `0 < K` and `0 < n`. -/
theorem sInf_sampleFeasibleSet_timeDepCompactScenarioProgram_eq {q T M n K : ℕ} [NeZero M]
    [NeZero q] {S : ParallelNetwork M} {Θ : VotMenu T} {P_time : TimePartition q} {αMax : ℝ}
    {ω : Fin K → TypedInputSequence T n} (hK : 0 < K) (hn : 0 < n)
    (hne : (sampleFeasibleSet (timeDepCompactScenarioProgram S Θ P_time n αMax) ω).Nonempty) :
    sInf ((dotProduct (timeDepCompactScenarioProgram S Θ P_time n αMax).cost) ''
      sampleFeasibleSet (timeDepCompactScenarioProgram S Θ P_time n αMax) ω) =
      timeDepOptAlpha S Θ P_time ω := by
  rw [timeDepOptAlpha_def]
  exact csInf_epigraph_eq extractTimeDepPolicy packTimeDepPolicy
    (mem_sampleFeasibleSet_timeDepCompactScenarioProgram_iff S Θ P_time αMax ω)
    (fun _ _ h ↦ one_le_of_isTimeDepInstanceFeasible hn (isTimeDepLPFeasible_iff.mp h).1
      ((isTimeDepLPFeasible_iff.mp h).2 ⟨0, hK⟩)) (fun P₀ α₀ h₀ ↦
      let ⟨PS, hPS⟩ := exists_opt_timeDepLP ⟨P₀, α₀, h₀⟩
      ⟨PS, timeDepOptAlpha_def S Θ P_time ω ▸ hPS,
        extractTimeDepPolicy_packTimeDepPolicy (isTimeDepLPFeasible_iff.mp hPS).1 _,
        extractAlpha_packTimeDepPolicy _ _⟩) hne
end Papers.arxiv_2109_08706

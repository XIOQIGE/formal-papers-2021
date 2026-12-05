module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Tractable Fragments of Maximum Nash Welfare

This module formalizes Section 2 (Preliminaries) of Garg, Husić, Murhekar, and Végh,
*Tractable Fragments of the Maximum Nash Welfare Problem* (`arXiv:2112.10199`, `main.tex:151-182`),
building directly on the canonical indivisible fair-division carriers
`Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation`,
`Cslib.GameTheory.FairDivision.Indivisible.MonotoneValuation`, and
`Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation`.

## Main definitions

* `Papers.arxiv_2112_10199.WeightedInstance`: an indivisible-goods instance `(N, M, V, η)`
  with normalized monotone valuations and strictly positive agent entitlements `η_i > 0`.
* `Papers.arxiv_2112_10199.IsAdditive`, `IsKAry`, `IsKValued`, `IsKValuable`, `IsIdentical`:
  the instance classes of Definition 1 (`def:instancetype`, `main.tex:155-165`).
* `Papers.arxiv_2112_10199.nashWelfare`, `IsMNW`, `IsApproxMNW`: weighted geometric mean
  Nash welfare, MNW optimality, and multiplicative `α`-approximation (`main.tex:174-177`).
* `Papers.arxiv_2112_10199.pMeanWelfare`: symmetric `p`-mean welfare (`main.tex:374-375`).
* `Papers.arxiv_2112_10199.IsWwEF1`: weak weighted envy-freeness up to one good
  (`main.tex:179-181`).
* `Papers.arxiv_2112_10199.StepM`: transparent step-counting wrapper recording elementary
  Real-RAM arithmetic, comparison, and list-scan operations executed by an algorithm.

## Main results

* `nashWelfare_nonneg`, `nashWelfare_pos_iff`, `nashWelfare_mono`, `nashWelfare_scale_weights`:
  core structural and scale-invariance properties of weighted Nash welfare.
* `nashWelfare_le_iff_log_sum_le`: equivalence between maximizing positive weighted Nash welfare
  and maximizing the weighted log-utility sum `∑ i, η i * log (v_i(x_i))`.
* `exists_isMNW`: every instance with `0 < n` admits a Maximum Nash Welfare complete allocation.
* `IsKValued.isKAry`: every `k`-valued instance is `k`-ary (`main.tex:166`).
-/

public section

namespace Papers.arxiv_2112_10199

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Transparent operation-counting monad for Real-RAM algorithms -/

/-- Result of a step-counted algorithm: an output value together with the exact count of
elementary arithmetic, comparison, and scan operations performed to produce it. -/
@[ext]
structure StepM (α : Type*) where
  /-- The computed output value. -/
  val : α
  /-- Number of elementary operations performed. -/
  steps : ℕ

namespace StepM

/-- Pure computation with zero additional steps. -/
@[expose] def pure {α : Type*} (a : α) : StepM α := ⟨a, 0⟩

/-- Sequential composition accumulating step counts. -/
@[expose] def bind {α β : Type*} (m : StepM α) (f : α → StepM β) : StepM β :=
  let r := f m.val
  ⟨r.val, m.steps + r.steps⟩

/-- Charge `k` elementary operations to a computation. -/
@[expose] def tick {α : Type*} (k : ℕ) (a : α) : StepM α := ⟨a, k⟩

/-- Add `k` elementary operations to an existing `StepM` computation. -/
@[expose] def addSteps {α : Type*} (k : ℕ) (m : StepM α) : StepM α :=
  ⟨m.val, m.steps + k⟩

instance : Monad StepM where
  pure := StepM.pure
  bind := StepM.bind

@[simp] theorem pure_val {α : Type*} (a : α) : (StepM.pure a).val = a := rfl
@[simp] theorem pure_steps {α : Type*} (a : α) : (StepM.pure a).steps = 0 := rfl
@[simp] theorem bind_val {α β : Type*} (m : StepM α) (f : α → StepM β) :
    (m.bind f).val = (f m.val).val := rfl
@[simp] theorem bind_steps {α β : Type*} (m : StepM α) (f : α → StepM β) :
    (m.bind f).steps = m.steps + (f m.val).steps := rfl
@[simp] theorem tick_val {α : Type*} (k : ℕ) (a : α) : (StepM.tick k a).val = a := rfl
@[simp] theorem tick_steps {α : Type*} (k : ℕ) (a : α) : (StepM.tick k a).steps = k := rfl
@[simp] theorem addSteps_val {α : Type*} (k : ℕ) (m : StepM α) :
    (StepM.addSteps k m).val = m.val := rfl
@[simp] theorem addSteps_steps {α : Type*} (k : ℕ) (m : StepM α) :
    (StepM.addSteps k m).steps = m.steps + k := rfl

/-- Step-counted left fold over a list, charging `1` step per list cell plus each step's cost. -/
@[expose] def foldlM {α β : Type*} (f : β → α → StepM β) : β → List α → StepM β
  | acc, [] => StepM.tick 1 acc
  | acc, a :: rest =>
    let r := f acc a
    let r' := foldlM f r.val rest
    ⟨r'.val, 1 + r.steps + r'.steps⟩

/-- Base equation for `foldlM` on the empty list. -/
@[simp] theorem foldlM_nil {α β : Type*} (f : β → α → StepM β) (acc : β) :
    foldlM f acc [] = StepM.tick 1 acc := rfl

/-- Step equation for `foldlM` on a cons list. -/
@[simp] theorem foldlM_cons {α β : Type*} (f : β → α → StepM β) (acc : β)
    (a : α) (rest : List α) :
    foldlM f acc (a :: rest) =
      ⟨(foldlM f (f acc a).val rest).val,
        1 + (f acc a).steps + (foldlM f (f acc a).val rest).steps⟩ := rfl

/-- The value computed by `foldlM` equals `List.foldl` of the underlying step function. -/
theorem foldlM_val {α β : Type*} (f : β → α → StepM β) (acc : β) (l : List α) :
    (foldlM f acc l).val = l.foldl (fun b a => (f b a).val) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons a rest ih =>
    simp only [foldlM, List.foldl_cons]
    exact ih (f acc a).val

/-- If every step of `foldlM` costs at most `c`, then `foldlM` costs at most
`l.length * (c + 1) + 1`. -/
theorem foldlM_steps_le {α β : Type*} (f : β → α → StepM β) (c : ℕ)
    (hc : ∀ b a, (f b a).steps ≤ c) (acc : β) (l : List α) :
    (foldlM f acc l).steps ≤ l.length * (c + 1) + 1 := by
  induction l generalizing acc with
  | nil => simp [foldlM]
  | cons a rest ih =>
    simp only [foldlM, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := hc acc a
    have h2 := ih (f acc a).val
    omega

/-- Step-counted map over a list. -/
@[expose] def mapM {α β : Type*} (f : α → StepM β) : List α → StepM (List β)
  | [] => StepM.tick 1 []
  | a :: rest =>
    let r := f a
    let r' := mapM f rest
    ⟨r.val :: r'.val, 1 + r.steps + r'.steps⟩

/-- The value computed by `mapM` equals `List.map` of the underlying function. -/
theorem mapM_val {α β : Type*} (f : α → StepM β) (l : List α) :
    (mapM f l).val = l.map (fun a => (f a).val) := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [mapM, List.map_cons, ih]

/-- If every call to `f` costs at most `c`, then `mapM` costs at most `l.length * (c + 1) + 1`. -/
theorem mapM_steps_le {α β : Type*} (f : α → StepM β) (c : ℕ)
    (hc : ∀ a, (f a).steps ≤ c) (l : List α) :
    (mapM f l).steps ≤ l.length * (c + 1) + 1 := by
  induction l with
  | nil => simp [mapM]
  | cons a rest ih =>
    simp only [mapM, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := hc a
    omega

end StepM

/-! ### Problem instances and instance classes (Section 2, Definition 1) -/

/-- An instance `(N, M, V, η)` of the Maximum Nash Welfare problem with `n` asymmetric agents
and `m` indivisible goods (`main.tex:153`). Valuations are normalized (`val i ∅ = 0`) and monotone,
and agent entitlements `η i` are strictly positive. -/
structure WeightedInstance (n m : ℕ) where
  /-- Monotone bundle valuations `v_i : 2^M → ℝ`. -/
  val : MonotoneValuation n m ℝ
  /-- Normalization: every agent values the empty bundle at `0`. -/
  val_empty : ∀ i : Fin n, val.val i ∅ = 0
  /-- Strictly positive agent weights (entitlements) `η_i > 0`. -/
  η : Fin n → ℝ
  /-- Positivity of agent weights. -/
  η_pos : ∀ i : Fin n, 0 < η i

namespace WeightedInstance

variable {n m : ℕ} (I : WeightedInstance n m)

/-- Every bundle has nonnegative value under a normalized monotone valuation. -/
theorem val_nonneg (i : Fin n) (S : Finset (Fin m)) : 0 ≤ I.val.val i S := by
  rw [← I.val_empty i]
  exact I.val.mono i (Finset.empty_subset S)

/-- Sum of all agent weights `∑ i, η i`. -/
@[expose] def totalWeight : ℝ := ∑ i : Fin n, I.η i

/-- The total weight is nonnegative. -/
theorem totalWeight_nonneg : 0 ≤ I.totalWeight :=
  Finset.sum_nonneg fun i _ => (I.η_pos i).le

/-- When `0 < n`, the total weight `∑ i, η i` is strictly positive. -/
theorem totalWeight_pos (hn : 0 < n) : 0 < I.totalWeight := by
  unfold totalWeight
  exact Finset.sum_pos (fun i _ => I.η_pos i)
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)

/-- Two instances with pointwise equal weights have the same total weight. -/
theorem totalWeight_congr {I₁ I₂ : WeightedInstance n m} (h : ∀ i, I₁.η i = I₂.η i) :
    I₁.totalWeight = I₂.totalWeight :=
  Finset.sum_congr rfl fun i _ => h i

/-- Singleton valuation `v_{ij} = v_i({j})` (`main.tex:153`). -/
@[expose] def singleVal (i : Fin n) (j : Fin m) : ℝ := I.val.val i {j}

/-- Singleton valuations are nonnegative. -/
theorem singleVal_nonneg (i : Fin n) (j : Fin m) : 0 ≤ I.singleVal i j :=
  I.val_nonneg i {j}

/-- Build a `WeightedInstance` from a nonnegative additive valuation profile `W` and positive
weights `η`. -/
noncomputable def ofAdditive (W : AdditiveValuation n m ℝ) (η : Fin n → ℝ) (hη : ∀ i, 0 < η i) :
    WeightedInstance n m where
  val := W.toMonotoneValuation
  val_empty i := by simp [AdditiveValuation.toMonotoneValuation]
  η := η
  η_pos := hη

@[simp] theorem ofAdditive_val (W : AdditiveValuation n m ℝ) (η : Fin n → ℝ)
    (hη : ∀ i, 0 < η i) (i : Fin n) (S : Finset (Fin m)) :
    (ofAdditive W η hη).val.val i S = ∑ j ∈ S, W.weight i j := by
  simp [ofAdditive, AdditiveValuation.toMonotoneValuation, AdditiveValuation.bundleVal]

@[simp] theorem ofAdditive_η (W : AdditiveValuation n m ℝ) (η : Fin n → ℝ)
    (hη : ∀ i, 0 < η i) (i : Fin n) :
    (ofAdditive W η hη).η i = η i := by
  simp [ofAdditive]

/-- Singleton valuation of `ofAdditive` equals the underlying item weight. -/
@[simp] theorem ofAdditive_singleVal (W : AdditiveValuation n m ℝ) (η : Fin n → ℝ)
    (hη : ∀ i, 0 < η i) (i : Fin n) (j : Fin m) :
    (ofAdditive W η hη).singleVal i j = W.weight i j := by
  simp [singleVal]

/-- Build a `WeightedInstance` for identical nonnegative additive valuations `u : Fin m → ℝ`. -/
noncomputable def ofIdentical (u : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) (η : Fin n → ℝ)
    (hη : ∀ i, 0 < η i) : WeightedInstance n m :=
  ofAdditive ⟨fun _ j => u j, fun _ j => hu j⟩ η hη

@[simp] theorem ofIdentical_val (u : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) (η : Fin n → ℝ)
    (hη : ∀ i, 0 < η i) (i : Fin n) (S : Finset (Fin m)) :
    (ofIdentical u hu η hη).val.val i S = ∑ j ∈ S, u j := by
  simp [ofIdentical]

@[simp] theorem ofIdentical_η (u : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) (η : Fin n → ℝ)
    (hη : ∀ i, 0 < η i) (i : Fin n) :
    (ofIdentical u hu η hη).η i = η i := by
  simp [ofIdentical]

/-- Singleton valuation of `ofIdentical` equals the common good value `u j`. -/
@[simp] theorem ofIdentical_singleVal (u : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) (η : Fin n → ℝ)
    (hη : ∀ i, 0 < η i) (i : Fin n) (j : Fin m) :
    (ofIdentical u hu η hη).singleVal i j = u j := by
  simp [ofIdentical]

/-- Total weight of `ofIdentical` equals `∑ i, η i`. -/
@[simp] theorem ofIdentical_totalWeight (u : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) (η : Fin n → ℝ)
    (hη : ∀ i, 0 < η i) :
    (ofIdentical u hu η hη).totalWeight = ∑ i : Fin n, η i := by
  simp [totalWeight, ofIdentical]

/-! #### Instance types (Definition 1, `def:instancetype`, `main.tex:155-165`) -/

/-- An instance is *additive* if `v_i(S) = ∑ j ∈ S, v_{ij}` for all `i` and `S`
(`def:instancetype` (1)). -/
@[expose] def IsAdditive : Prop :=
  ∀ (i : Fin n) (S : Finset (Fin m)), I.val.val i S = ∑ j ∈ S, I.singleVal i j

/-- Under an additive valuation, a 2-element bundle is valued at the sum of its singletons. -/
theorem IsAdditive.val_pair {I : WeightedInstance n m} (hadd : I.IsAdditive)
    (i : Fin n) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    I.val.val i {j₁, j₂} = I.val.val i {j₁} + I.val.val i {j₂} := by
  rw [hadd i {j₁, j₂}, Finset.sum_pair hne]; rfl

/-- An instance has *identical valuations* if all agents share the same valuation function. -/
@[expose] def IsIdentical : Prop :=
  ∀ (i₁ i₂ : Fin n) (S : Finset (Fin m)), I.val.val i₁ S = I.val.val i₂ S

/-- Under identical valuations, all agents assign the same singleton value to every good. -/
theorem IsIdentical.singleVal {I : WeightedInstance n m} (hid : I.IsIdentical)
    (i₁ i₂ : Fin n) (j : Fin m) : I.singleVal i₁ j = I.singleVal i₂ j :=
  hid i₁ i₂ {j}

/-- An instance is *`k`-ary* if it is additive and every agent takes at most `k` distinct singleton
values (`def:instancetype` (3)). -/
@[expose] def IsKAry (k : ℕ) : Prop :=
  I.IsAdditive ∧ ∀ i : Fin n,
    (Finset.univ.image fun j : Fin m => I.singleVal i j).card ≤ k

/-- An instance is *`k`-valued* if it is additive and there exists a set `U ⊆ ℕ` of size at most
`k` containing all singleton values `v_{ij}` (`def:instancetype` (4)). -/
@[expose] def IsKValued (k : ℕ) : Prop :=
  I.IsAdditive ∧ ∃ U : Finset ℕ, U.card ≤ k ∧
    ∀ (i : Fin n) (j : Fin m), ∃ a ∈ U, I.singleVal i j = (a : ℝ)

/-- An instance is *`k`-valuable* if every agent `i` has a subset `T_i ⊆ M` of size at most `k`
such that `v_i(S) = v_i(S ∩ T_i)` for every `S ⊆ M` (`def:instancetype` (5)). -/
@[expose] def IsKValuable (k : ℕ) : Prop :=
  ∀ i : Fin n, ∃ T : Finset (Fin m), T.card ≤ k ∧
    ∀ S : Finset (Fin m), I.val.val i S = I.val.val i (S ∩ T)

/-- Every `k`-valued instance is `k`-ary (`main.tex:166`). -/
theorem IsKValued.isKAry {I : WeightedInstance n m} {k : ℕ} (h : I.IsKValued k) :
    I.IsKAry k := by
  classical
  obtain ⟨hadd, U, hUcard, hU⟩ := h
  refine ⟨hadd, fun i => ?_⟩
  have hsub : (Finset.univ.image fun j : Fin m => I.singleVal i j) ⊆
      U.image (fun a : ℕ => (a : ℝ)) := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a, haU, haeq⟩ := hU i j
    exact Finset.mem_image.mpr ⟨a, haU, haeq.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hUcard)

/-- `ofAdditive` produces an additive instance. -/
theorem isAdditive_ofAdditive (W : AdditiveValuation n m ℝ) (η : Fin n → ℝ) (hη : ∀ i, 0 < η i) :
    (ofAdditive W η hη).IsAdditive := by
  intro i S
  simp [ofAdditive, singleVal, AdditiveValuation.toMonotoneValuation,
    AdditiveValuation.bundleVal]

/-- `ofIdentical` produces an additive and identical instance. -/
theorem isAdditive_ofIdentical (u : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) (η : Fin n → ℝ)
    (hη : ∀ i, 0 < η i) : (ofIdentical u hu η hη).IsAdditive :=
  isAdditive_ofAdditive _ η hη

/-- `ofIdentical` has identical valuations across all agents. -/
theorem isIdentical_ofIdentical (u : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) (η : Fin n → ℝ)
    (hη : ∀ i, 0 < η i) : (ofIdentical u hu η hη).IsIdentical :=
  fun _ _ _ => rfl

/-! #### Pareto-optimality, Nash welfare, and wwEF1 (`main.tex:171-181`) -/

/-- Pareto optimality of an allocation (reusing `MonotoneValuation.IsParetoOptimal`). -/
abbrev IsParetoOptimal (x : BundleAllocation n m) : Prop :=
  I.val.IsParetoOptimal x

/-- Weighted Nash welfare of an allocation `x`:
`NW(x) = (∏ i, v_i(x_i)^{η_i})^(1 / ∑ i, η_i)` (`main.tex:176`), defined as `0` when `n = 0`. -/
noncomputable def nashWelfare (x : BundleAllocation n m) : ℝ :=
  if _ : 0 < n then
    (∏ i : Fin n, (I.val.val i (x.bundle i)) ^ (I.η i)) ^ (1 / I.totalWeight)
  else
    0

/-- Explicit formula for `I.nashWelfare x` when `0 < n`. -/
theorem nashWelfare_eq_of_pos (hn : 0 < n) (x : BundleAllocation n m) :
    I.nashWelfare x =
      (∏ i : Fin n, (I.val.val i (x.bundle i)) ^ (I.η i)) ^ (1 / I.totalWeight) := by
  unfold nashWelfare
  rw [dite_eq_left hn]

/-- When `n = 0`, `I.nashWelfare x = 0`. -/
theorem nashWelfare_eq_zero_of_not_pos (hn : ¬ 0 < n) (x : BundleAllocation n m) :
    I.nashWelfare x = 0 := by
  unfold nashWelfare
  rw [dite_eq_right hn]

/-- Weighted Nash welfare is always nonnegative. -/
theorem nashWelfare_nonneg (x : BundleAllocation n m) : 0 ≤ I.nashWelfare x := by
  unfold nashWelfare
  split_ifs with hn
  · exact Real.rpow_nonneg
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (I.val_nonneg i _) _) _
  · exact le_rfl

/-- Weighted Nash welfare is strictly positive iff `0 < n` and every agent receives strictly
positive utility. -/
theorem nashWelfare_pos_iff (x : BundleAllocation n m) :
    0 < I.nashWelfare x ↔ 0 < n ∧ ∀ i : Fin n, 0 < I.val.val i (x.bundle i) := by
  unfold nashWelfare
  split_ifs with hn
  · constructor
    · intro hpos
      refine ⟨hn, fun i => ?_⟩
      by_contra hle
      push Not at hle
      have h0 : I.val.val i (x.bundle i) = 0 := le_antisymm hle (I.val_nonneg i _)
      have hprod0 : ∏ k : Fin n, (I.val.val k (x.bundle k)) ^ (I.η k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [h0, Real.zero_rpow (I.η_pos i).ne'])
      have htw : (1 / I.totalWeight) ≠ 0 := by
        have := I.totalWeight_pos hn; positivity
      rw [hprod0, Real.zero_rpow htw] at hpos
      exact lt_irrefl 0 hpos
    · rintro ⟨_, hpos⟩
      exact Real.rpow_pos_of_pos
        (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hpos i) _) _
  · constructor
    · intro h; exact absurd h (lt_irrefl 0)
    · rintro ⟨h, _⟩; exact absurd h hn

/-- If any agent receives zero utility, then `NW(x) = 0`. -/
theorem nashWelfare_eq_zero_of_exists_zero {x : BundleAllocation n m}
    (h : ∃ i : Fin n, I.val.val i (x.bundle i) = 0) : I.nashWelfare x = 0 := by
  by_contra hne
  have hpos : 0 < I.nashWelfare x := lt_of_le_of_ne (I.nashWelfare_nonneg x) (Ne.symm hne)
  obtain ⟨_, hall⟩ := (I.nashWelfare_pos_iff x).mp hpos
  obtain ⟨i, hi⟩ := h
  exact (hall i).ne' hi

/-- Product of `rpow`s of nonnegative reals equals `rpow` of the product. -/
theorem finset_prod_rpow_eq {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (c : ℝ) :
    (∏ i ∈ s, f i) ^ c = ∏ i ∈ s, (f i) ^ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Real Bernoulli's inequality: for `x > -1` and `1 ≤ r`, `1 + r * x ≤ (1 + x) ^ r`. -/
theorem one_add_mul_le_rpow {x r : ℝ} (hx : -1 < x) (hr : 1 ≤ r) :
    1 + r * x ≤ (1 + x) ^ r := by
  have hx0 : 0 < 1 + x := by linarith
  have hr0 : 0 < r := by linarith
  by_cases h1 : 1 + r * x ≤ 0
  · exact h1.trans (Real.rpow_nonneg hx0.le r)
  · push Not at h1
    have hlog : Real.log (1 + r * x) ≤ r * Real.log (1 + x) := by
      have ha := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hx0)
      have hb := Real.log_le_sub_one_of_pos (div_pos h1 hx0)
      rw [Real.log_div one_ne_zero hx0.ne', Real.log_one, zero_sub] at ha
      rw [Real.log_div h1.ne' hx0.ne'] at hb
      have hcomb : (1 - 1 / r) * (-Real.log (1 + x)) +
          (1 / r) * (Real.log (1 + r * x) - Real.log (1 + x)) ≤
          (1 - 1 / r) * (1 / (1 + x) - 1) +
          (1 / r) * ((1 + r * x) / (1 + x) - 1) := by
        have h1r : 0 ≤ 1 - 1 / r := by
          rw [sub_nonneg, div_le_one hr0]; exact hr
        have hinv : 0 ≤ 1 / r := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left ha h1r) (mul_le_mul_of_nonneg_left hb hinv)
      have hrhs : (1 - 1 / r) * (1 / (1 + x) - 1) +
          (1 / r) * ((1 + r * x) / (1 + x) - 1) = 0 := by
        field_simp [hr0.ne', hx0.ne']
        ring
      have hlhs : (1 - 1 / r) * (-Real.log (1 + x)) +
          (1 / r) * (Real.log (1 + r * x) - Real.log (1 + x)) =
          (Real.log (1 + r * x) - r * Real.log (1 + x)) / r := by
        field_simp [hr0.ne']
        ring
      rw [hlhs, hrhs, div_nonpos_iff] at hcomb
      rcases hcomb with ⟨hnum, _⟩ | ⟨_, hneg⟩
      · linarith
      · linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log h1, mul_comm r (Real.log (1 + x)), ← Real.rpow_def_of_pos hx0] at hexp
    exact hexp

/-- Complete a partial allocation `x` by assigning all unallocated goods to agent `i₀`. -/
def completeByGiving {n m : ℕ} (x : BundleAllocation n m) (i₀ : Fin n) :
    BundleAllocation n m where
  bundle i := if i = i₀ then x.bundle i₀ ∪ (Finset.univ \ x.allocatedGoods) else x.bundle i
  pairwiseDisjoint a b hab := by
    dsimp only
    have hdisj_rem : ∀ k : Fin n, Disjoint (Finset.univ \ x.allocatedGoods) (x.bundle k) := by
      intro k
      refine Finset.disjoint_left.mpr fun g hg hk => ?_
      exact (Finset.mem_sdiff.mp hg).2 (BundleAllocation.mem_allocatedGoods.mpr ⟨k, hk⟩)
    by_cases ha : a = i₀ <;> by_cases hb : b = i₀
    · exact absurd (ha.trans hb.symm) hab
    · rw [ite_eq_left ha, ite_eq_right hb]
      exact Finset.disjoint_union_left.mpr ⟨ha ▸ x.pairwiseDisjoint hab, hdisj_rem b⟩
    · rw [ite_eq_right ha, ite_eq_left hb]
      exact Finset.disjoint_union_right.mpr ⟨hb ▸ x.pairwiseDisjoint hab, (hdisj_rem a).symm⟩
    · rw [ite_eq_right ha, ite_eq_right hb]
      exact x.pairwiseDisjoint hab

/-- `completeByGiving` always produces a complete allocation. -/
theorem isComplete_completeByGiving {n m : ℕ} (x : BundleAllocation n m) (i₀ : Fin n) :
    (completeByGiving x i₀).IsComplete := by
  intro g
  by_cases hg : g ∈ x.allocatedGoods
  · obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.mp hg
    refine ⟨i, ?_⟩
    simp only [completeByGiving]
    split_ifs with h
    · exact Finset.mem_union_left _ (h ▸ hi)
    · exact hi
  · refine ⟨i₀, ?_⟩
    simp only [completeByGiving, ↓reduceIte]
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hg⟩)

/-- Every agent's bundle in `completeByGiving x i₀` contains its original bundle in `x`. -/
theorem subset_completeByGiving {n m : ℕ} (x : BundleAllocation n m) (i₀ i : Fin n) :
    x.bundle i ⊆ (completeByGiving x i₀).bundle i := by
  simp only [completeByGiving]
  split_ifs with h
  · exact h ▸ Finset.subset_union_left
  · exact Finset.Subset.rfl

/-- Monotonicity of Nash welfare in individual agent utilities. -/
theorem nashWelfare_mono {x y : BundleAllocation n m}
    (h : ∀ i : Fin n, I.val.val i (x.bundle i) ≤ I.val.val i (y.bundle i)) :
    I.nashWelfare x ≤ I.nashWelfare y := by
  unfold nashWelfare
  split_ifs with hn
  · apply Real.rpow_le_rpow
    · exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (I.val_nonneg i _) _
    · have hle : ∀ s : Finset (Fin n),
          ∏ i ∈ s, (I.val.val i (x.bundle i)) ^ (I.η i) ≤
            ∏ i ∈ s, (I.val.val i (y.bundle i)) ^ (I.η i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul
            (Real.rpow_le_rpow (I.val_nonneg a _) (h a) (I.η_pos a).le)
            ih
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (I.val_nonneg i _) _)
            (Real.rpow_nonneg (I.val_nonneg a _) _)
      exact hle Finset.univ
    · have := I.totalWeight_pos hn; positivity
  · exact le_rfl

/-- Completing a partial allocation by giving remaining goods to `i₀` never decreases Nash
welfare. -/
theorem nashWelfare_le_completeByGiving (x : BundleAllocation n m) (i₀ : Fin n) :
    I.nashWelfare x ≤ I.nashWelfare (completeByGiving x i₀) :=
  I.nashWelfare_mono fun i => I.val.mono i (subset_completeByGiving x i₀ i)

/-- Scaling homogeneity + monotonicity of Nash welfare: if `0 ≤ c` and
`c * v_i(x_i) ≤ v_i(y_i)` for every agent `i`, then `c * NW(x) ≤ NW(y)`. -/
theorem mul_nashWelfare_le_of_mul_val_le {c : ℝ} (hc : 0 ≤ c) {x y : BundleAllocation n m}
    (h : ∀ i : Fin n, c * I.val.val i (x.bundle i) ≤ I.val.val i (y.bundle i)) :
    c * I.nashWelfare x ≤ I.nashWelfare y := by
  by_cases hn : 0 < n
  · rcases hc.eq_or_lt with rfl | hcpos
    · simpa using I.nashWelfare_nonneg y
    · have htw_pos := I.totalWeight_pos hn
      have h1 : ∀ i : Fin n,
          (c * I.val.val i (x.bundle i)) ^ (I.η i) ≤
            (I.val.val i (y.bundle i)) ^ (I.η i) := fun i =>
        Real.rpow_le_rpow (mul_nonneg hc (I.val_nonneg i _)) (h i) (I.η_pos i).le
      have hprod_le : ∏ i : Fin n, (c * I.val.val i (x.bundle i)) ^ (I.η i) ≤
          ∏ i : Fin n, (I.val.val i (y.bundle i)) ^ (I.η i) := by
        have hsub : ∀ s : Finset (Fin n),
            ∏ i ∈ s, (c * I.val.val i (x.bundle i)) ^ (I.η i) ≤
              ∏ i ∈ s, (I.val.val i (y.bundle i)) ^ (I.η i) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (h1 a) ih
              (Finset.prod_nonneg fun i _ =>
                Real.rpow_nonneg (mul_nonneg hc (I.val_nonneg i _)) _)
              (Real.rpow_nonneg (I.val_nonneg a _) _)
        exact hsub Finset.univ
      have hfactor : ∏ i : Fin n, (c * I.val.val i (x.bundle i)) ^ (I.η i) =
          c ^ I.totalWeight * ∏ i : Fin n, (I.val.val i (x.bundle i)) ^ (I.η i) := by
        have hsplit : ∀ i : Fin n,
            (c * I.val.val i (x.bundle i)) ^ (I.η i) =
              c ^ (I.η i) * (I.val.val i (x.bundle i)) ^ (I.η i) := fun i =>
          Real.mul_rpow hc (I.val_nonneg i _)
        simp_rw [hsplit, Finset.prod_mul_distrib]
        congr 1
        unfold totalWeight
        exact (Real.rpow_sum_of_pos hcpos I.η Finset.univ).symm
      rw [hfactor] at hprod_le
      have hrpow_le := Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg hc _)
          (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (I.val_nonneg i _) _))
        hprod_le (by positivity : 0 ≤ 1 / I.totalWeight)
      rw [Real.mul_rpow (Real.rpow_nonneg hc _)
          (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (I.val_nonneg i _) _),
        ← Real.rpow_mul hc, mul_one_div_cancel htw_pos.ne', Real.rpow_one] at hrpow_le
      unfold nashWelfare
      rw [dite_eq_left hn, dite_eq_left hn]
      exact hrpow_le
  · unfold nashWelfare
    rw [dite_eq_right hn, dite_eq_right hn, mul_zero]

/-- `NW(x)` raised to `totalWeight` equals the weighted product `∏ i, v_i(x_i)^{η_i}`. -/
theorem nashWelfare_rpow_totalWeight (hn : 0 < n) (x : BundleAllocation n m) :
    (I.nashWelfare x) ^ I.totalWeight =
      ∏ i : Fin n, (I.val.val i (x.bundle i)) ^ (I.η i) := by
  have htw : I.totalWeight ≠ 0 := (I.totalWeight_pos hn).ne'
  unfold nashWelfare
  rw [dite_eq_left hn, ← Real.rpow_mul
    (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (I.val_nonneg i _) _)]
  rw [one_div_mul_cancel htw, Real.rpow_one]

/-- Logarithm of positive Nash welfare equals the normalized weighted log-utility sum. -/
theorem log_nashWelfare (hn : 0 < n) {x : BundleAllocation n m}
    (hpos : ∀ i : Fin n, 0 < I.val.val i (x.bundle i)) :
    Real.log (I.nashWelfare x) =
      (∑ i : Fin n, I.η i * Real.log (I.val.val i (x.bundle i))) / I.totalWeight := by
  have hnw : 0 < I.nashWelfare x := (I.nashWelfare_pos_iff x).mpr ⟨hn, hpos⟩
  have htw : I.totalWeight ≠ 0 := (I.totalWeight_pos hn).ne'
  have h1 : I.totalWeight * Real.log (I.nashWelfare x) =
      ∑ i : Fin n, I.η i * Real.log (I.val.val i (x.bundle i)) := by
    rw [← Real.log_rpow hnw, I.nashWelfare_rpow_totalWeight hn x,
      Real.log_prod fun i _ => (Real.rpow_pos_of_pos (hpos i) _).ne']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_rpow (hpos i)]
  exact eq_div_of_mul_eq htw (mul_comm (Real.log (I.nashWelfare x)) I.totalWeight ▸ h1)

/-- For positive-utility allocations, `NW(x) ≤ NW(y)` iff
`∑ i, η i * log (v_i(x_i)) ≤ ∑ i, η i * log (v_i(y_i))`. -/
theorem nashWelfare_le_iff_log_sum_le (hn : 0 < n) {x y : BundleAllocation n m}
    (hx : ∀ i, 0 < I.val.val i (x.bundle i)) (hy : ∀ i, 0 < I.val.val i (y.bundle i)) :
    I.nashWelfare x ≤ I.nashWelfare y ↔
      ∑ i : Fin n, I.η i * Real.log (I.val.val i (x.bundle i)) ≤
        ∑ i : Fin n, I.η i * Real.log (I.val.val i (y.bundle i)) := by
  have hnx := (I.nashWelfare_pos_iff x).mpr ⟨hn, hx⟩
  have hny := (I.nashWelfare_pos_iff y).mpr ⟨hn, hy⟩
  rw [← Real.log_le_log_iff hnx hny, I.log_nashWelfare hn hx, I.log_nashWelfare hn hy,
    div_le_div_iff_of_pos_right (I.totalWeight_pos hn)]

/-- For positive-utility allocations, `NW(x) < NW(y)` iff
`∑ i, η i * log (v_i(x_i)) < ∑ i, η i * log (v_i(y_i))`. -/
theorem nashWelfare_lt_iff_log_sum_lt (hn : 0 < n) {x y : BundleAllocation n m}
    (hx : ∀ i, 0 < I.val.val i (x.bundle i)) (hy : ∀ i, 0 < I.val.val i (y.bundle i)) :
    I.nashWelfare x < I.nashWelfare y ↔
      ∑ i : Fin n, I.η i * Real.log (I.val.val i (x.bundle i)) <
        ∑ i : Fin n, I.η i * Real.log (I.val.val i (y.bundle i)) := by
  have hnx := (I.nashWelfare_pos_iff x).mpr ⟨hn, hx⟩
  have hny := (I.nashWelfare_pos_iff y).mpr ⟨hn, hy⟩
  rw [← Real.log_lt_log_iff hnx hny, I.log_nashWelfare hn hx, I.log_nashWelfare hn hy,
    div_lt_div_iff_of_pos_right (I.totalWeight_pos hn)]

/-- Uniform positive scaling of agent weights leaves Nash welfare unchanged (`main.tex:177`). -/
theorem nashWelfare_scale_weights {c : ℝ} (hc : 0 < c) (x : BundleAllocation n m) :
    (WeightedInstance.mk I.val I.val_empty (fun i => c * I.η i)
      (fun i => mul_pos hc (I.η_pos i))).nashWelfare x = I.nashWelfare x := by
  unfold nashWelfare
  split_ifs with hn
  · have htw_pos : 0 < I.totalWeight := I.totalWeight_pos hn
    have htw_eq : (WeightedInstance.mk I.val I.val_empty (fun i => c * I.η i)
        (fun i => mul_pos hc (I.η_pos i))).totalWeight = c * I.totalWeight := by
      simp only [totalWeight, ← Finset.mul_sum]
    rw [htw_eq]
    have hprod : ∏ i : Fin n, (I.val.val i (x.bundle i)) ^ (c * I.η i) =
        (∏ i : Fin n, (I.val.val i (x.bundle i)) ^ (I.η i)) ^ c := by
      rw [finset_prod_rpow_eq _ _ (fun i _ => Real.rpow_nonneg (I.val_nonneg i _) _)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.rpow_mul (I.val_nonneg i _), mul_comm]
    rw [hprod, ← Real.rpow_mul
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (I.val_nonneg i _) _)]
    congr 1
    field_simp [hc.ne', htw_pos.ne']
  · rfl

/-- An allocation `x` is a Maximum Nash Welfare (MNW) allocation if it is complete and maximizes
`I.nashWelfare` over all complete allocations (`main.tex:177`). -/
@[expose] def IsMNW (x : BundleAllocation n m) : Prop :=
  x.IsComplete ∧ ∀ y : BundleAllocation n m, y.IsComplete → I.nashWelfare y ≤ I.nashWelfare x

/-- An allocation `x` is an `α`-approximate MNW allocation if it is complete and satisfies
`NW(x) ≥ α * NW(y)` for every complete allocation `y` (`main.tex:177`). -/
@[expose] def IsApproxMNW (α : ℝ) (x : BundleAllocation n m) : Prop :=
  x.IsComplete ∧ ∀ y : BundleAllocation n m, y.IsComplete → α * I.nashWelfare y ≤ I.nashWelfare x

/-- Every instance with `0 < n` admits an MNW complete allocation. -/
theorem exists_isMNW (hn : 0 < n) : ∃ x : BundleAllocation n m, I.IsMNW x := by
  classical
  have hne : (BundleAllocation.completeAllocations n m).Nonempty :=
    ⟨BundleAllocation.ofAssignment fun _ => ⟨0, hn⟩,
      BundleAllocation.mem_completeAllocations_iff.mpr
        (BundleAllocation.isComplete_ofAssignment _)⟩
  obtain ⟨x, hxmem, hxmax⟩ :=
    Finset.exists_max_image (BundleAllocation.completeAllocations n m) I.nashWelfare hne
  exact ⟨x, BundleAllocation.mem_completeAllocations_iff.mp hxmem,
    fun y hy => hxmax y (BundleAllocation.mem_completeAllocations_iff.mpr hy)⟩

/-- For an identical-valuation instance, permuting agent bundles via `σ` preserves Nash welfare
provided weights are also permuted accordingly. -/
theorem nashWelfare_relabel_identical {I : WeightedInstance n m} (hid : I.IsIdentical)
    (x : BundleAllocation n m) (σ : Equiv.Perm (Fin n)) :
    (WeightedInstance.mk I.val I.val_empty (fun i => I.η (σ i))
      (fun i => I.η_pos (σ i))).nashWelfare (x.relabel σ) = I.nashWelfare x := by
  unfold nashWelfare
  split_ifs with hn
  · have htw : (WeightedInstance.mk I.val I.val_empty (fun i => I.η (σ i))
        (fun i => I.η_pos (σ i))).totalWeight = I.totalWeight := by
      simp only [totalWeight]
      exact Equiv.sum_comp σ I.η
    rw [htw]
    congr 1
    have hprod : ∏ i : Fin n, (I.val.val i (x.bundle (σ i))) ^ (I.η (σ i)) =
        ∏ i : Fin n, (I.val.val (σ i) (x.bundle (σ i))) ^ (I.η (σ i)) :=
      Finset.prod_congr rfl fun i _ => by rw [hid i (σ i)]
    change (∏ i : Fin n, (I.val.val i (x.bundle (σ i))) ^ (I.η (σ i))) =
      ∏ i : Fin n, (I.val.val i (x.bundle i)) ^ (I.η i)
    rw [hprod]
    exact Equiv.prod_comp σ (fun i => (I.val.val i (x.bundle i)) ^ (I.η i))
  · rfl

/-- Symmetric `p`-mean welfare `M_p(x) = ((1/n) * ∑ i, v_i(x_i)^p)^(1/p)` for `p ≠ 0`
(returning `0` when `p < 0` and some agent has zero utility, or when `n = 0`), and symmetric
Nash welfare at `p = 0` (`main.tex:374-375`). -/
@[expose] noncomputable def pMeanWelfare (p : ℝ) (x : BundleAllocation n m) : ℝ :=
  if _ : 0 < n then
    if p = 0 then
      (WeightedInstance.mk I.val I.val_empty (fun _ => 1) (fun _ => zero_lt_one)).nashWelfare x
    else if p < 0 ∧ ∃ i : Fin n, I.val.val i (x.bundle i) = 0 then
      0
    else
      ((1 / (n : ℝ)) * ∑ i : Fin n, (I.val.val i (x.bundle i)) ^ p) ^ (1 / p)
  else
    0

/-- `p`-mean welfare is always nonnegative. -/
theorem pMeanWelfare_nonneg (p : ℝ) (x : BundleAllocation n m) :
    0 ≤ I.pMeanWelfare p x := by
  unfold pMeanWelfare
  split_ifs with hn hp0 hzero
  · exact WeightedInstance.nashWelfare_nonneg _ x
  · exact le_rfl
  · apply Real.rpow_nonneg
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (I.val_nonneg i _) p
  · exact le_rfl

/-- At `p = 0` with `0 < n`, `p`-mean welfare equals symmetric Nash welfare. -/
theorem pMeanWelfare_zero (hn : 0 < n) (x : BundleAllocation n m) :
    I.pMeanWelfare 0 x =
      (WeightedInstance.mk I.val I.val_empty
        (fun _ => 1) (fun _ => zero_lt_one)).nashWelfare x := by
  unfold pMeanWelfare
  rw [dite_eq_left hn, ite_eq_left rfl]

/-- When `n = 0`, `p`-mean welfare is `0`. -/
theorem pMeanWelfare_of_not_pos (hn : ¬ 0 < n) (p : ℝ) (x : BundleAllocation n m) :
    I.pMeanWelfare p x = 0 := by
  unfold pMeanWelfare
  rw [dite_eq_right hn]

/-- When `0 < n`, `p < 0`, and some agent has zero utility, `p`-mean welfare is `0`. -/
theorem pMeanWelfare_of_neg_zero (hn : 0 < n) {p : ℝ} (hp : p < 0) {x : BundleAllocation n m}
    (hz : ∃ i : Fin n, I.val.val i (x.bundle i) = 0) :
    I.pMeanWelfare p x = 0 := by
  unfold pMeanWelfare
  rw [dite_eq_left hn, ite_eq_right hp.ne, ite_eq_left ⟨hp, hz⟩]

/-- Formula for `p`-mean welfare when `0 < n`, `p ≠ 0`, and it is not the case that `p < 0` with
a zero-utility agent. -/
theorem pMeanWelfare_of_ne_zero (hn : 0 < n) {p : ℝ} (hp0 : p ≠ 0) {x : BundleAllocation n m}
    (hno : ¬ (p < 0 ∧ ∃ i : Fin n, I.val.val i (x.bundle i) = 0)) :
    I.pMeanWelfare p x =
      ((1 / (n : ℝ)) * ∑ i : Fin n, (I.val.val i (x.bundle i)) ^ p) ^ (1 / p) := by
  unfold pMeanWelfare
  rw [dite_eq_left hn, ite_eq_right hp0, ite_eq_right hno]

/-- If every agent has strictly positive utility and `0 < n`, then `0 < I.pMeanWelfare p x`. -/
theorem pMeanWelfare_pos_of_val_pos (hn : 0 < n) (p : ℝ) {x : BundleAllocation n m}
    (hpos : ∀ i : Fin n, 0 < I.val.val i (x.bundle i)) :
    0 < I.pMeanWelfare p x := by
  by_cases hp0 : p = 0
  · subst hp0
    rw [I.pMeanWelfare_zero hn]
    exact (WeightedInstance.nashWelfare_pos_iff _ _).mpr ⟨hn, hpos⟩
  · rw [I.pMeanWelfare_of_ne_zero hn hp0 (fun ⟨_, i, hi⟩ => (hpos i).ne' hi)]
    apply Real.rpow_pos_of_pos
    apply mul_pos (by positivity)
    exact Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hpos i) p)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)

/-- Two instances and allocations with identical per-agent utilities have equal `p`-mean welfare. -/
theorem pMeanWelfare_congr (p : ℝ) {I₁ I₂ : WeightedInstance n m}
    {x₁ x₂ : BundleAllocation n m}
    (h : ∀ i : Fin n, I₁.val.val i (x₁.bundle i) = I₂.val.val i (x₂.bundle i)) :
    I₁.pMeanWelfare p x₁ = I₂.pMeanWelfare p x₂ := by
  by_cases hn : 0 < n
  · by_cases hp0 : p = 0
    · subst hp0
      rw [I₁.pMeanWelfare_zero hn, I₂.pMeanWelfare_zero hn]
      simp only [nashWelfare, dite_eq_left hn, totalWeight]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [h i]
    · by_cases hz : p < 0 ∧ ∃ i : Fin n, I₁.val.val i (x₁.bundle i) = 0
      · rw [I₁.pMeanWelfare_of_neg_zero hn hz.1 hz.2,
          I₂.pMeanWelfare_of_neg_zero hn hz.1 (hz.2.imp fun i hi => (h i).symm.trans hi)]
      · have hz2 : ¬ (p < 0 ∧ ∃ i : Fin n, I₂.val.val i (x₂.bundle i) = 0) := fun ⟨hp, i, hi⟩ =>
          hz ⟨hp, i, (h i).trans hi⟩
        rw [I₁.pMeanWelfare_of_ne_zero hn hp0 hz, I₂.pMeanWelfare_of_ne_zero hn hp0 hz2]
        congr 2; exact Finset.sum_congr rfl fun i _ => by rw [h i]
  · rw [I₁.pMeanWelfare_of_not_pos hn, I₂.pMeanWelfare_of_not_pos hn]

/-- Weak weighted envy-freeness up to one good (`wwEF1`, `main.tex:179-180`): for all agents `i`
and `h`, either `h`'s bundle is empty or there exists a good `j ∈ x.bundle h` such that
`v_i(x_i) / η_i ≥ v_i(x_h) / η_h - v_{ij} / min(η_i, η_h)`. -/
@[expose] def IsWwEF1 (x : BundleAllocation n m) : Prop :=
  ∀ i h : Fin n, x.bundle h = ∅ ∨
    ∃ j ∈ x.bundle h,
      I.val.val i (x.bundle i) / I.η i ≥
        I.val.val i (x.bundle h) / I.η h - I.singleVal i j / min (I.η i) (I.η h)

/-- Agent `i` wwEF1-envies agent `h` under allocation `x` if `x_h` is nonempty and for every
good `j ∈ x_h`, `v_i(x_i) / η_i < v_i(x_h) / η_h - v_{ij} / min(η_i, η_h)`. -/
@[expose] def WwEF1Envies (x : BundleAllocation n m) (i h : Fin n) : Prop :=
  (x.bundle h).Nonempty ∧
    ∀ j ∈ x.bundle h,
      I.val.val i (x.bundle i) / I.η i <
        I.val.val i (x.bundle h) / I.η h - I.singleVal i j / min (I.η i) (I.η h)

/-- `IsWwEF1` holds iff no agent `i` wwEF1-envies any agent `h`. -/
theorem isWwEF1_iff_no_envy (x : BundleAllocation n m) :
    I.IsWwEF1 x ↔ ∀ i h : Fin n, ¬ I.WwEF1Envies x i h := by
  unfold IsWwEF1 WwEF1Envies
  constructor
  · intro hw i h ⟨hne, hlt⟩
    rcases hw i h with hemp | ⟨j, hj, hge⟩
    · exact hne.ne_empty hemp
    · linarith [hlt j hj]
  · intro hno i h
    by_cases hemp : x.bundle h = ∅
    · exact Or.inl hemp
    · right
      have hne : (x.bundle h).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      by_contra hnone
      push Not at hnone
      exact hno i h ⟨hne, hnone⟩

end WeightedInstance

end Papers.arxiv_2112_10199

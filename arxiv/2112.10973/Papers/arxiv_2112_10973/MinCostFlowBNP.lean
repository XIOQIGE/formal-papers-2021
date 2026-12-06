module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yosuke Mizutani, Annie Staker, Blair D.
   Sullivan, "Minimizing Congestion for Balanced Dominators", arXiv:2112.10973,
   https://arxiv.org/abs/2112.10973, DOI: https://doi.org/10.1145/3534678.3539371. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2112_10973.CompactKernel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorems `thm:runtime-bnp` & `thm:prt-layer-analysis`: Min-Cost Flow `SBA` and `Prt-Layer`

Formalizes the `SBA` (Square-Balanced Assignment) convex min-cost flow reduction and executable
`O(|L| |U|^3)` solver underlying Theorems `thm:runtime-bnp` (`main.tex:769-775`) and
`thm:prt-layer-analysis` (`main.tex:890-914`) of *Minimizing Congestion for Balanced Dominators*
(`arXiv:2112.10973`) unconditionally under standard Lean axioms:

1. **Square-Balanced Assignment (`SBA`)**: assigns each item `v : U` to an allowed bin
   `u ∈ allowed v ⊆ L` with initial loads `initSize : L → ℕ` to minimize
   `∑ u : L, (initSize u + |f⁻¹(u)|)^2`.
2. **Convex Min-Cost Flow Reduction**: constructs `sbaNetwork inst : CostNetwork (SBANode U L) ℤ`
   with unit-capacity marginal-cost slot arcs `2 * initSize u + 2 * j + 1`, proves exact flow-cost
   correspondence with `sbaSquareSum`, and derives global optimality of any assignment without
   improving exchange paths via
   `Cslib.Algorithms.Lean.MaxFlow.CostNetwork.isMinCost_of_compSlackness`.
3. **Executable `O(|L| |U|^3)` Solver `solveSBA`**: inserts items one by one, finding a minimum-load
   reachable bin in the exchange graph via bounded-depth BFS (`|assigned|` relaxation rounds) and
   augmenting along the parent chain, maintaining the no-improving-path invariant and executing in
   at most `5 * |L| * |U|^3` elementary steps.
-/

public section

namespace Papers.arxiv_2112_10973

open Finset SimpleGraph Cslib.Algorithms.Lean.MaxFlow

/-! ### Square-Balanced Assignment (`SBA`) and Convex Min-Cost Flow Optimality -/

section SBAMinCostFlow

/-- An instance of **Square-Balanced Assignment (`SBA`)** (`main.tex:774-775`):
assign each item `v : U` to an allowed bin `u ∈ allowed v` with initial bin sizes `initSize` to
minimize `∑ u : L, (initSize u + |{v | f v = u}|)^2`. -/
@[ext]
structure SBAInstance (U L : Type*) where
  /-- Initial (already-assigned) size of each bin `u : L`. -/
  initSize : L → ℕ
  /-- Nonempty set of viable bins `C(v) ⊆ L` for each item `v : U`. -/
  allowed : U → Finset L
  /-- Every item has at least one viable bin. -/
  allowed_nonempty : ∀ v : U, (allowed v).Nonempty

/-- A valid assignment for an `SBAInstance`. -/
def IsValidSBAAssign {U L : Type*} (inst : SBAInstance U L) (f : U → L) : Prop :=
  ∀ v : U, f v ∈ inst.allowed v

/-- Characterization of `IsValidSBAAssign`. -/
theorem isValidSBAAssign_iff {U L : Type*} {inst : SBAInstance U L} {f : U → L} :
    IsValidSBAAssign inst f ↔ ∀ v : U, f v ∈ inst.allowed v := by
  rfl

/-- Number of items assigned to bin `u` by `f`. -/
def sbaBinCount {U L : Type*} [Fintype U] [DecidableEq L] (f : U → L) (u : L) : ℕ :=
  (Finset.univ.filter fun v ↦ f v = u).card

/-- Formula for `sbaBinCount`. -/
theorem sbaBinCount_eq_card {U L : Type*} [Fintype U] [DecidableEq L] (f : U → L) (u : L) :
    sbaBinCount f u = (Finset.univ.filter fun v ↦ f v = u).card := by
  rfl

/-- Total load `initSize u + sbaBinCount f u` of bin `u`. -/
def sbaBinLoad {U L : Type*} [Fintype U] [DecidableEq L] (inst : SBAInstance U L)
    (f : U → L) (u : L) : ℕ :=
  inst.initSize u + sbaBinCount f u

/-- Formula for `sbaBinLoad`. -/
theorem sbaBinLoad_eq_add {U L : Type*} [Fintype U] [DecidableEq L] (inst : SBAInstance U L)
    (f : U → L) (u : L) :
    sbaBinLoad inst f u = inst.initSize u + sbaBinCount f u := by
  rfl

/-- Square-sum objective `∑ u : L, (initSize u + |f⁻¹(u)|)^2` for `SBA`. -/
def sbaSquareSum {U L : Type*} [Fintype U] [Fintype L] [DecidableEq L]
    (inst : SBAInstance U L) (f : U → L) : ℕ :=
  ∑ u : L, (sbaBinLoad inst f u) ^ 2

/-- Sum formula for `sbaSquareSum`. -/
theorem sbaSquareSum_eq_sum {U L : Type*} [Fintype U] [Fintype L] [DecidableEq L]
    (inst : SBAInstance U L) (f : U → L) :
    sbaSquareSum inst f = ∑ u : L, (sbaBinLoad inst f u) ^ 2 := by
  rfl

/-- Optimality predicate for `SBA`. -/
def IsOptimalSBA {U L : Type*} [Fintype U] [Fintype L] [DecidableEq L]
    (inst : SBAInstance U L) (f : U → L) : Prop :=
  IsValidSBAAssign inst f ∧ ∀ g : U → L, IsValidSBAAssign inst g →
    sbaSquareSum inst f ≤ sbaSquareSum inst g

/-- Characterization of `IsOptimalSBA`. -/
theorem isOptimalSBA_iff {U L : Type*} [Fintype U] [Fintype L] [DecidableEq L]
    {inst : SBAInstance U L} {f : U → L} :
    IsOptimalSBA inst f ↔
      IsValidSBAAssign inst f ∧ ∀ g : U → L, IsValidSBAAssign inst g →
        sbaSquareSum inst f ≤ sbaSquareSum inst g := by
  rfl

/-- Telescoping quadratic marginal-cost identity:
`∑ j ∈ range k, (2 * s + 2 * j + 1) = (s + k)^2 - s^2` (written additively in `ℕ`). -/
private theorem sum_range_marginal_cost (s k : ℕ) :
    (∑ j ∈ Finset.range k, (2 * s + 2 * j + 1)) + s ^ 2 = (s + k) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [show (s + (k + 1)) ^ 2 = (s + k) ^ 2 + (2 * s + 2 * k + 1) by ring]

/-- Node type of the min-cost flow network for `SBA`: source, sink, items `U`, bins `L`, and
unit-capacity convex-cost slot vertices `(u, j)` for `u : L, j : Fin |U|`. -/
inductive SBANode (U L : Type*) [Fintype U]
  /-- Global source with supply `|U|`. -/
  | source
  /-- Global sink with demand `-|U|`. -/
  | sink
  /-- Item vertex for `v : U`. -/
  | item (v : U)
  /-- Bin vertex for `u : L`. -/
  | bin (u : L)
  /-- Marginal-cost slot `(u, j)` carrying the `(j + 1)`-th unit of flow out of bin `u`. -/
  | slot (u : L) (j : Fin (Fintype.card U))
  deriving DecidableEq

/-- Equivalence decomposing `SBANode U L` into finite disjoint summands. -/
def sbaNodeEquiv (U L : Type*) [Fintype U] :
    SBANode U L ≃ Bool ⊕ U ⊕ L ⊕ (L × Fin (Fintype.card U)) where
  toFun
    | .source => Sum.inl false
    | .sink => Sum.inl true
    | .item v => Sum.inr (Sum.inl v)
    | .bin u => Sum.inr (Sum.inr (Sum.inl u))
    | .slot u j => Sum.inr (Sum.inr (Sum.inr (u, j)))
  invFun
    | Sum.inl false => .source
    | Sum.inl true => .sink
    | Sum.inr (Sum.inl v) => .item v
    | Sum.inr (Sum.inr (Sum.inl u)) => .bin u
    | Sum.inr (Sum.inr (Sum.inr (u, j))) => .slot u j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (_ | _) | _ | _ | ⟨_, _⟩ <;> rfl

instance instFintypeSBANode (U L : Type*) [Fintype U] [Fintype L] : Fintype (SBANode U L) :=
  Fintype.ofEquiv _ (sbaNodeEquiv U L).symm

/-- The convex-cost `CostNetwork` for an `SBAInstance` (`main.tex:774-775`). -/
def sbaNetwork {U L : Type*} [Fintype U] [DecidableEq L]
    (inst : SBAInstance U L) : CostNetwork (SBANode U L) ℤ where
  cap
    | .source, .item _ => 1
    | .item v, .bin u => if u ∈ inst.allowed v then 1 else 0
    | .bin u, .slot u' _ => if u = u' then 1 else 0
    | .slot _ _, .sink => 1
    | _, _ => 0
  cost
    | .bin u, .slot u' j => if u = u' then 2 * (inst.initSize u : ℤ) + 2 * (j.1 : ℤ) + 1 else 0
    | _, _ => 0
  balance
    | .source => (Fintype.card U : ℤ)
    | .sink => -(Fintype.card U : ℤ)
    | _ => 0

private theorem sum_sbaNode {U L : Type*} [Fintype U] [Fintype L] {M : Type*} [AddCommMonoid M]
    (f : SBANode U L → M) :
    (∑ x : SBANode U L, f x) =
      f .source + f .sink + (∑ v : U, f (.item v)) + (∑ u : L, f (.bin u)) +
        ∑ u : L, ∑ j : Fin (Fintype.card U), f (.slot u j) := by
  have heq := Equiv.sum_comp (sbaNodeEquiv U L).symm f
  rw [← heq]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type, sbaNodeEquiv,
    Equiv.coe_fn_symm_mk]
  rw [add_comm (f .sink), ← add_assoc, ← add_assoc]

private theorem sum_fin_lt_eq {n m : ℕ} (hle : m ≤ n) :
    ∑ j : Fin n, ((if j.1 < m then 1 else 0 : ℕ) : ℤ) = (m : ℤ) := by
  have hnat : ∑ j : Fin n, (if j.1 < m then 1 else 0) = m := by
    rw [Finset.sum_boole, Nat.cast_id]
    have hEq : (Finset.univ.filter fun j : Fin n ↦ j.1 < m) =
        (Finset.range m).attach.image
          fun j ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hle⟩ := by
      ext ⟨k, hk⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, Finset.mem_range, Fin.mk.injEq]
      exact ⟨fun h ↦ ⟨k, h, rfl⟩, fun ⟨_, h, heq⟩ ↦ heq ▸ h⟩
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  exact_mod_cast hnat

/-- Canonical feasible flow on `sbaNetwork inst` induced by a valid assignment `f : U → L`,
saturating the cheapest `sbaBinCount f u` slots at every bin `u`. -/
def flowOfSBAAssign {U L : Type*} [Fintype U] [Fintype L] [DecidableEq L]
    (inst : SBAInstance U L) (f : U → L) (hf : IsValidSBAAssign inst f) :
    (sbaNetwork inst).Flow where
  toFun
    | .source, .item _ => 1
    | .item v, .bin u => if f v = u then 1 else 0
    | .bin u, .slot u' j => if u = u' ∧ j.1 < sbaBinCount f u then 1 else 0
    | .slot u j, .sink => if j.1 < sbaBinCount f u then 1 else 0
    | _, _ => 0
  le_cap x y := by
    cases x <;> cases y <;> simp only [sbaNetwork] <;> try exact Nat.zero_le _
    · exact le_rfl
    · split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1 ▸ hf _) h2
      · exact Nat.zero_le _
      · exact le_rfl
    · split_ifs with h1 h2
      · exact le_rfl
      · exact absurd h1.1 h2
      · exact Nat.zero_le _
      · exact le_rfl
    · split_ifs <;> omega
  balance_eq x := by
    cases x with
    | source =>
      rw [sum_sbaNode, sum_sbaNode]
      simp [sbaNetwork]
    | sink =>
      rw [sum_sbaNode, sum_sbaNode]
      have hslots : ∑ u : L, ∑ j : Fin (Fintype.card U),
          ((if j.1 < sbaBinCount f u then 1 else 0 : ℕ) : ℤ) = (Fintype.card U : ℤ) := by
        have hinner : ∀ u : L,
            ∑ j : Fin (Fintype.card U), ((if j.1 < sbaBinCount f u then 1 else 0 : ℕ) : ℤ) =
              (sbaBinCount f u : ℤ) :=
          fun u ↦ sum_fin_lt_eq ((Finset.card_filter_le _ _).trans (by simp))
        simp only [hinner]
        have htot : ∑ u : L, sbaBinCount f u = Fintype.card U := by
          unfold sbaBinCount
          have hpart := Finset.card_eq_sum_card_fiberwise
            (s := (Finset.univ : Finset U)) (t := (Finset.univ : Finset L)) (f := f)
            (fun _ _ ↦ Finset.mem_univ _)
          simpa using hpart.symm
        exact_mod_cast htot
      simp only [sbaNetwork, Nat.cast_zero, Finset.sum_const_zero, zero_add, add_zero]
      rw [hslots]; ring
    | item v =>
      rw [sum_sbaNode, sum_sbaNode]
      simp [sbaNetwork]
    | bin u =>
      rw [sum_sbaNode, sum_sbaNode]
      have hout : ∑ u' : L, ∑ j : Fin (Fintype.card U),
          ((if u = u' ∧ j.1 < sbaBinCount f u then 1 else 0 : ℕ) : ℤ) =
            (sbaBinCount f u : ℤ) := by
        have hcollapse : (∑ u' : L, ∑ j : Fin (Fintype.card U),
            ((if u = u' ∧ j.1 < sbaBinCount f u then 1 else 0 : ℕ) : ℤ)) =
            ∑ j : Fin (Fintype.card U), ((if j.1 < sbaBinCount f u then 1 else 0 : ℕ) : ℤ) := by
          rw [Finset.sum_eq_single u]
          · simp
          · intro u' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ u) h
        rw [hcollapse]
        exact sum_fin_lt_eq ((Finset.card_filter_le _ _).trans (by simp))
      have hin : ∑ v : U, ((if f v = u then 1 else 0 : ℕ) : ℤ) = (sbaBinCount f u : ℤ) := by
        unfold sbaBinCount
        have hnat : ∑ v : U, (if f v = u then 1 else 0) =
            (Finset.univ.filter fun v ↦ f v = u).card := by
          simp [Finset.sum_boole]
        exact_mod_cast hnat
      simp only [sbaNetwork, Nat.cast_zero, Finset.sum_const_zero, zero_add, add_zero]
      rw [hout, hin]; ring
    | slot u j =>
      rw [sum_sbaNode, sum_sbaNode]
      simp only [sbaNetwork, Nat.cast_zero, Finset.sum_const_zero, add_zero, zero_add]
      have hin : ∑ u' : L, ((if u' = u ∧ j.1 < sbaBinCount f u' then 1 else 0 : ℕ) : ℤ) =
          ((if j.1 < sbaBinCount f u then 1 else 0 : ℕ) : ℤ) := by
        rw [Finset.sum_eq_single u]
        · simp
        · intro u' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ u) h
      rw [hin]; ring

/-- Exact cost identity between `flowOfSBAAssign` and `sbaSquareSum`. -/
theorem totalCost_flowOfSBAAssign {U L : Type*} [Fintype U] [Fintype L] [DecidableEq L]
    (inst : SBAInstance U L) (f : U → L) (hf : IsValidSBAAssign inst f) :
    (flowOfSBAAssign inst f hf).totalCost + ∑ u : L, (inst.initSize u : ℤ) ^ 2 =
      (sbaSquareSum inst f : ℤ) := by
  unfold CostNetwork.Flow.totalCost sbaSquareSum sbaBinLoad
  rw [sum_sbaNode]
  have hzero_nonbin :
      (∑ y : SBANode U L,
        flowOfSBAAssign inst f hf .source y • (sbaNetwork inst).cost .source y) = 0 ∧
      (∑ y : SBANode U L,
        flowOfSBAAssign inst f hf .sink y • (sbaNetwork inst).cost .sink y) = 0 ∧
      (∑ v : U, ∑ y : SBANode U L, flowOfSBAAssign inst f hf (.item v) y •
        (sbaNetwork inst).cost (.item v) y) = 0 ∧
      (∑ u : L, ∑ j : Fin (Fintype.card U), ∑ y : SBANode U L,
        flowOfSBAAssign inst f hf (.slot u j) y • (sbaNetwork inst).cost (.slot u j) y) = 0 := by
    refine ⟨by simp [sbaNetwork], by simp [sbaNetwork], ?_, ?_⟩
    · refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      cases y <;> simp [sbaNetwork]
    · refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun y _ ↦ ?_
      cases y <;> simp [sbaNetwork]
  rw [hzero_nonbin.1, hzero_nonbin.2.1, hzero_nonbin.2.2.1, hzero_nonbin.2.2.2]
  simp only [zero_add, add_zero]
  rw [← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sum_sbaNode]
  have hbin_other :
      flowOfSBAAssign inst f hf (.bin u) .source • (sbaNetwork inst).cost (.bin u) .source = 0 ∧
      flowOfSBAAssign inst f hf (.bin u) .sink • (sbaNetwork inst).cost (.bin u) .sink = 0 ∧
      (∑ v : U, flowOfSBAAssign inst f hf (.bin u) (.item v) •
        (sbaNetwork inst).cost (.bin u) (.item v)) = 0 ∧
      (∑ u' : L, flowOfSBAAssign inst f hf (.bin u) (.bin u') •
        (sbaNetwork inst).cost (.bin u) (.bin u')) = 0 := by
    simp [sbaNetwork]
  rw [hbin_other.1, hbin_other.2.1, hbin_other.2.2.1, hbin_other.2.2.2]
  simp only [zero_add]
  have hcollapse : (∑ u' : L, ∑ j : Fin (Fintype.card U),
      flowOfSBAAssign inst f hf (.bin u) (.slot u' j) •
        (sbaNetwork inst).cost (.bin u) (.slot u' j)) =
      ∑ j : Fin (Fintype.card U),
        if j.1 < sbaBinCount f u then 2 * (inst.initSize u : ℤ) + 2 * (j.1 : ℤ) + 1 else 0 := by
    rw [Finset.sum_eq_single u]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [flowOfSBAAssign, sbaNetwork, true_and, ↓reduceIte]
      split_ifs <;> simp
    · intro u' _ hne
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [sbaNetwork, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ u) h
  rw [hcollapse]
  have hle : sbaBinCount f u ≤ Fintype.card U := (Finset.card_filter_le _ _).trans (by simp)
  have hrange : (∑ j : Fin (Fintype.card U),
      if j.1 < sbaBinCount f u then 2 * (inst.initSize u : ℤ) + 2 * (j.1 : ℤ) + 1 else 0) =
      ∑ j ∈ Finset.range (sbaBinCount f u),
        (2 * (inst.initSize u : ℤ) + 2 * (j : ℤ) + 1) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun j : Fin (Fintype.card U) ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun a _ b _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hrange]
  have hnat := sum_range_marginal_cost (inst.initSize u) (sbaBinCount f u)
  have hZ : ((∑ j ∈ Finset.range (sbaBinCount f u),
      (2 * inst.initSize u + 2 * j + 1) + inst.initSize u ^ 2 : ℕ) : ℤ) =
      (((inst.initSize u + sbaBinCount f u) ^ 2 : ℕ) : ℤ) := congrArg Nat.cast hnat
  push_cast at hZ ⊢
  exact hZ

/-! ### Exchange-Graph Optimality Criterion via `CostNetwork.isMinCost_of_compSlackness` -/

/-- Exchange-graph adjacency for a partial assignment `cur : U → Option L`:
bin `u₁` has an arc to bin `u₂` iff some item `v` currently in `u₁` is allowed in `u₂`. -/
def ExchangeAdj {U L : Type*} (inst : SBAInstance U L) (cur : U → Option L)
    (u₁ u₂ : L) : Prop :=
  ∃ v : U, cur v = some u₁ ∧ u₂ ∈ inst.allowed v

/-- Directed reachability in the exchange graph of `cur`. -/
inductive ExchangeReach {U L : Type*} (inst : SBAInstance U L) (cur : U → Option L) :
    L → L → Prop
  /-- Zero-length path at `u`. -/
  | refl (u : L) : ExchangeReach inst cur u u
  /-- Prepend an exchange arc `(x, y)` to `y ⇝ z`. -/
  | step {x y z : L} (hadj : ExchangeAdj inst cur x y) (hrest : ExchangeReach inst cur y z) :
      ExchangeReach inst cur x z

theorem ExchangeReach.trans {U L : Type*} {inst : SBAInstance U L} {cur : U → Option L}
    {x y z : L} (h1 : ExchangeReach inst cur x y) (h2 : ExchangeReach inst cur y z) :
    ExchangeReach inst cur x z := by
  induction h1 with
  | refl => exact h2
  | step hadj _ ih => exact .step hadj (ih h2)

/-- Bin count of a partial assignment `cur : U → Option L`. -/
def partialBinCount {U L : Type*} [Fintype U] [DecidableEq L]
    (cur : U → Option L) (u : L) : ℕ :=
  (Finset.univ.filter fun v ↦ cur v = some u).card

/-- Bin load `initSize u + partialBinCount cur u`. -/
def partialBinLoad {U L : Type*} [Fintype U] [DecidableEq L] (inst : SBAInstance U L)
    (cur : U → Option L) (u : L) : ℕ :=
  inst.initSize u + partialBinCount cur u

/-- The **no-improving-exchange-path** invariant: whenever bin `u₁` holds at least one item and
can reach bin `u₂` in the exchange graph, `load u₁ ≤ load u₂ + 1`. -/
def NoImprovingExchangePath {U L : Type*} [Fintype U] [DecidableEq L]
    (inst : SBAInstance U L) (cur : U → Option L) : Prop :=
  ∀ u₁ u₂ : L, 0 < partialBinCount cur u₁ → ExchangeReach inst cur u₁ u₂ →
    partialBinLoad inst cur u₁ ≤ partialBinLoad inst cur u₂ + 1

/-- **Complementary slackness optimality theorem for `SBA`**:
any valid full assignment `f : U → L` satisfying `NoImprovingExchangePath` admits complementary
slackness potentials on `sbaNetwork inst`, hence is globally optimal for `SBA` by
`Cslib.Algorithms.Lean.MaxFlow.CostNetwork.isMinCost_of_compSlackness`. -/
theorem isOptimalSBA_of_noImprovingExchangePath {U L : Type*} [Fintype U] [Fintype L]
    [DecidableEq L] (inst : SBAInstance U L) (f : U → L)
    (hf : IsValidSBAAssign inst f)
    (hno : NoImprovingExchangePath inst (fun v ↦ some (f v))) :
    IsOptimalSBA inst f := by
  classical
  let cur : U → Option L := fun v ↦ some (f v)
  have hcnt_eq : ∀ u : L, partialBinCount cur u = sbaBinCount f u := fun u ↦ by
    unfold partialBinCount sbaBinCount cur
    congr 1; ext v; simp
  have hload_eq : ∀ u : L, partialBinLoad inst cur u = sbaBinLoad inst f u := fun u ↦ by
    unfold partialBinLoad sbaBinLoad; rw [hcnt_eq]
  let R : L → Finset L := fun u ↦
    Finset.univ.filter fun u' ↦ 0 < sbaBinCount f u' ∧ ExchangeReach inst cur u' u
  let p : L → ℤ := fun u ↦
    if h : (R u).Nonempty then
      2 * (((R u).sup' h (sbaBinLoad inst f) : ℕ) : ℤ) - 1
    else 0
  let pMin : ℤ := Finset.univ.fold min 0 (fun v : U ↦ -p (f v))
  let π : SBANode U L → ℤ
    | .source => pMin
    | .sink => 0
    | .item v => -p (f v)
    | .bin u => -p u
    | .slot _ _ => 0
  have hp_mono : ∀ u₁ u₂ : L, ExchangeAdj inst cur u₁ u₂ → p u₁ ≤ p u₂ := by
    intro u₁ u₂ hadj
    have hsub : R u₁ ⊆ R u₂ := by
      intro u' hu'
      rw [Finset.mem_filter] at hu' ⊢
      exact ⟨Finset.mem_univ _, hu'.2.1, hu'.2.2.trans (.step hadj (.refl u₂))⟩
    by_cases h1 : (R u₁).Nonempty <;> by_cases h2 : (R u₂).Nonempty
    · simp only [p, h1, h2, ↓reduceDIte]
      have hsup : (R u₁).sup' h1 (sbaBinLoad inst f) ≤ (R u₂).sup' h2 (sbaBinLoad inst f) :=
        Finset.sup'_le h1 _ fun u' hu' ↦ Finset.le_sup' (sbaBinLoad inst f) (hsub hu')
      omega
    · exact absurd (h1.mono hsub) h2
    · simp only [p, h1, h2, ↓reduceDIte]
      obtain ⟨u', hu'⟩ := h2
      have hpos : 0 < sbaBinLoad inst f u' := by
        have hc := (Finset.mem_filter.mp hu').2.1
        unfold sbaBinLoad; omega
      have hsup : 1 ≤ (R u₂).sup' ⟨u', hu'⟩ (sbaBinLoad inst f) :=
        hpos.trans_le (Finset.le_sup' (sbaBinLoad inst f) hu')
      omega
    · simp only [p, h1, h2, ↓reduceDIte, le_refl]
  have hp_ge : ∀ u : L, 0 < sbaBinCount f u → 2 * (sbaBinLoad inst f u : ℤ) - 1 ≤ p u := by
    intro u hpos
    have hmem : u ∈ R u := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos, .refl u⟩
    have hne : (R u).Nonempty := ⟨u, hmem⟩
    simp only [p, hne, ↓reduceDIte]
    have hle : sbaBinLoad inst f u ≤ (R u).sup' hne (sbaBinLoad inst f) :=
      Finset.le_sup' (sbaBinLoad inst f) hmem
    omega
  have hp_le : ∀ u : L, p u ≤ 2 * (sbaBinLoad inst f u : ℤ) + 1 := by
    intro u
    by_cases hne : (R u).Nonempty
    · simp only [p, hne, ↓reduceDIte]
      obtain ⟨u', hu', hmax⟩ := Finset.exists_mem_eq_sup' hne (sbaBinLoad inst f)
      rw [hmax]
      have hspec := (Finset.mem_filter.mp hu').2
      have hinv := hno u' u (by rw [hcnt_eq]; exact hspec.1) hspec.2
      rw [hload_eq, hload_eq] at hinv
      omega
    · simp only [p, hne, ↓reduceDIte]; omega
  have hpMin_le : ∀ v : U, pMin ≤ -p (f v) := by
    intro v
    have hfold : ∀ (s : Finset U) (b : ℤ), ∀ v ∈ s, s.fold min b (fun w ↦ -p (f w)) ≤ -p (f v) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _ hv; simp at hv
      | insert a s ha ih =>
        intro b v hv
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hv with rfl | hvs
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih b v hvs)
    exact hfold Finset.univ 0 v (Finset.mem_univ v)
  have hcs : (sbaNetwork inst).CompSlackness (flowOfSBAAssign inst f hf) π := by
    refine ⟨?_, ?_⟩
    · intro x y hlt
      rcases x with _ | _ | v | u | ⟨u, j⟩ <;> rcases y with _ | _ | v' | u' | ⟨u', j'⟩ <;>
        simp only [flowOfSBAAssign, sbaNetwork] at hlt ⊢
      all_goals try omega
      · by_cases hfv : f v = u' <;> by_cases hall : u' ∈ inst.allowed v
        · simp [hfv, hall] at hlt
        · simp [hfv, hall] at hlt
        · simp only [π, zero_add]
          have hadj : ExchangeAdj inst cur (f v) u' := ⟨v, rfl, hall⟩
          have := hp_mono (f v) u' hadj; omega
        · simp [hfv, hall] at hlt
      · by_cases hu : u = u' <;> by_cases hj : j'.1 < sbaBinCount f u
        · subst hu; simp [hj] at hlt
        · subst hu
          simp only [π, ↓reduceIte, sub_zero]
          have hge : sbaBinCount f u ≤ j'.1 := by omega
          have := hp_le u; unfold sbaBinLoad at this; omega
        · simp [hu, hj] at hlt
        · simp [hu, hj] at hlt
      · simp only [π, zero_add, sub_zero, le_refl]
    · intro x y hpos
      rcases x with _ | _ | v | u | ⟨u, j⟩ <;> rcases y with _ | _ | v' | u' | ⟨u', j'⟩ <;>
        simp only [flowOfSBAAssign, sbaNetwork] at hpos ⊢
      all_goals try omega
      · simp only [π, zero_add]
        have := hpMin_le v'; omega
      · by_cases hfv : f v = u'
        · subst hfv; simp [π]
        · simp [hfv] at hpos
      · by_cases hu : u = u' <;> by_cases hj : j'.1 < sbaBinCount f u
        · subst hu
          simp only [π, ↓reduceIte, sub_zero]
          have hcnt_pos : 0 < sbaBinCount f u := by omega
          have := hp_ge u hcnt_pos; unfold sbaBinLoad at this; omega
        · subst hu; simp [hj] at hpos
        · simp [hu, hj] at hpos
        · simp [hu, hj] at hpos
      · simp only [π, zero_add, sub_zero, le_refl]
  have hmin : (flowOfSBAAssign inst f hf).IsMinCost :=
    CostNetwork.isMinCost_of_compSlackness hcs
  refine ⟨hf, fun g hg ↦ ?_⟩
  have hle_cost := hmin (flowOfSBAAssign inst g hg)
  have hcf := totalCost_flowOfSBAAssign inst f hf
  have hcg := totalCost_flowOfSBAAssign inst g hg
  have hZ : (sbaSquareSum inst f : ℤ) ≤ (sbaSquareSum inst g : ℤ) := by linarith
  exact Int.ofNat_le.mp hZ

end SBAMinCostFlow

/-! ### Executable `O(|L| |U|^3)` Solver for `SBA` -/

section SolveSBA

/-- Parent-forest entry from exchange-graph BFS: `(depth, parentBinAndItem)`. -/
private abbrev ReachMap (U L : Type*) := L → Option (ℕ × Option (L × U))

/-- Relax all allowed bins of a single already-assigned item `w` during BFS round `r`. -/
private def bfsRelaxBins {U L : Type*} [DecidableEq L] (r : ℕ) (x : L) (w : U) :
    List L → ReachMap U L → Costed (ReachMap U L)
  | [], reach => Costed.pure reach
  | y :: ys, reach =>
    let reach' := match reach y with
      | none => Function.update reach y (some (r + 1, some (x, w)))
      | some _ => reach
    (Costed.tick 1 reach').bind fun rm ↦ bfsRelaxBins r x w ys rm

/-- One relaxation round scanning all currently assigned items `assigned`. -/
private def bfsRound {U L : Type*} [LinearOrder L] (inst : SBAInstance U L)
    (cur : U → Option L) (r : ℕ) : List U → ReachMap U L → Costed (ReachMap U L)
  | [], reach => Costed.pure reach
  | w :: ws, reach =>
    match cur w with
    | none => (Costed.tick 1 reach).bind fun rm ↦ bfsRound inst cur r ws rm
    | some x =>
      match reach x with
      | some (d, _) =>
        if d ≤ r then
          ((Costed.tick 1 reach).bind fun rm ↦
            bfsRelaxBins r x w ((inst.allowed w).sort (· ≤ ·)) rm).bind fun rm' ↦
              bfsRound inst cur r ws rm'
        else
          (Costed.tick 1 reach).bind fun rm ↦ bfsRound inst cur r ws rm
      | none => (Costed.tick 1 reach).bind fun rm ↦ bfsRound inst cur r ws rm

/-- Run `rounds` relaxation rounds (`r = 0, 1, ..., rounds - 1`) of exchange-graph BFS. -/
private def bfsLoop {U L : Type*} [LinearOrder L] (inst : SBAInstance U L)
    (cur : U → Option L) (assigned : List U) : ℕ → ℕ → ReachMap U L → Costed (ReachMap U L)
  | 0, _, reach => Costed.pure reach
  | rem + 1, r, reach =>
    (bfsRound inst cur r assigned reach).bind fun rm ↦ bfsLoop inst cur assigned rem (r + 1) rm

/-- Pick a reached bin minimizing `partialBinLoad inst cur u`, scanning a list of bins. -/
private def pickMinLoadBin {U L : Type*} [Fintype U] [DecidableEq L]
    (inst : SBAInstance U L) (cur : U → Option L) (reach : ReachMap U L) :
    List L → L → Costed L
  | [], best => Costed.pure best
  | u :: us, best =>
    let best' :=
      if (reach u).isSome ∧ partialBinLoad inst cur u < partialBinLoad inst cur best then
        u
      else best
    (Costed.tick 1 best').bind fun b ↦ pickMinLoadBin inst cur reach us b

/-- Augment `cur` along the parent chain of `reach` from `u` back to `inst.allowed v`, assigning
`v` at the base of the chain. -/
private def augmentPath {U L : Type*} [DecidableEq U] (reach : ReachMap U L) (v : U) :
    ℕ → L → (U → Option L) → Costed (U → Option L)
  | 0, u, cur => Costed.tick 1 (Function.update cur v (some u))
  | fuel + 1, u, cur =>
    match reach u with
    | some (_, some (x, w)) =>
      (Costed.tick 1 (Function.update cur w (some u))).bind fun cur' ↦
        augmentPath reach v fuel x cur'
    | _ => Costed.tick 1 (Function.update cur v (some u))

/-- Insert one new item `v` into `cur` (already defined on `assigned`) by finding a minimum-load
reachable bin in the exchange graph and augmenting along its parent chain. -/
private def sbaInsertOne {U L : Type*} [Fintype U] [Fintype L] [DecidableEq U] [LinearOrder L]
    (inst : SBAInstance U L) (v : U) (assigned : List U) (cur : U → Option L) :
    Costed (U → Option L) :=
  let reach0 : ReachMap U L := fun u ↦ if u ∈ inst.allowed v then some (0, none) else none
  let fallback : L := (inst.allowed v).min' (inst.allowed_nonempty v)
  ((Costed.tick (Fintype.card L) reach0).bind fun rm0 ↦
    bfsLoop inst cur assigned assigned.length 0 rm0).bind fun reach ↦
      (pickMinLoadBin inst cur reach ((Finset.univ : Finset L).sort (· ≤ ·)) fallback).bind
        fun uStar ↦ augmentPath reach v assigned.length uStar cur

/-- Iteratively insert items from `remaining` into `cur`. -/
private def sbaInsertLoop {U L : Type*} [Fintype U] [Fintype L] [DecidableEq U] [LinearOrder L]
    (inst : SBAInstance U L) : List U → List U → (U → Option L) → Costed (U → Option L)
  | [], _, cur => Costed.pure cur
  | v :: vs, assigned, cur =>
    (sbaInsertOne inst v assigned cur).bind fun cur' ↦
      sbaInsertLoop inst vs (v :: assigned) cur'

/-- **Executable `O(|L| |U|^3)` solver for Square-Balanced Assignment (`SBA`)** (`main.tex:774-775`,
`890-914`): inserts all items `U` in order, maintaining global min-cost optimality via
exchange-graph augmentation. -/
def solveSBA {U L : Type*} [Fintype U] [Fintype L] [LinearOrder U] [LinearOrder L]
    (inst : SBAInstance U L) : Costed (U → L) :=
  let items := (Finset.univ : Finset U).sort (· ≤ ·)
  (sbaInsertLoop inst items [] (fun _ ↦ none)).bind fun cur ↦
    Costed.pure fun v ↦
      match cur v with
      | some u => u
      | none => (inst.allowed v).min' (inst.allowed_nonempty v)

/-! #### Step-Count Analysis of `solveSBA` -/

private theorem bfsRelaxBins_steps {U L : Type*} [DecidableEq L] (r : ℕ) (x : L) (w : U) :
    ∀ (ys : List L) (reach : ReachMap U L), (bfsRelaxBins r x w ys reach).steps = ys.length
  | [], _ => rfl
  | _ :: ys, reach => by
    simp only [bfsRelaxBins, Costed.steps_bind, Costed.steps_tick, List.length_cons]
    rw [bfsRelaxBins_steps r x w ys]; omega

private theorem bfsRound_steps_le {U L : Type*} [Fintype L] [LinearOrder L]
    (inst : SBAInstance U L) (cur : U → Option L) (r : ℕ) :
    ∀ (ws : List U) (reach : ReachMap U L),
      (bfsRound inst cur r ws reach).steps ≤ ws.length * (Fintype.card L + 1)
  | [], _ => by simp [bfsRound]
  | w :: ws, reach => by
    simp only [bfsRound, List.length_cons]
    cases hcw : cur w with
    | none =>
      simp only [Costed.steps_bind, Costed.steps_tick, Costed.val_tick]
      have ih := bfsRound_steps_le inst cur r ws reach
      nlinarith
    | some x =>
      cases hrx : reach x with
      | none =>
        simp only [hrx, Costed.steps_bind, Costed.steps_tick, Costed.val_tick]
        have ih := bfsRound_steps_le inst cur r ws reach
        nlinarith
      | some dp =>
        rcases dp with ⟨d, _⟩
        simp only [hrx]
        split_ifs
        · simp only [Costed.steps_bind, Costed.steps_tick, Costed.val_tick, Costed.val_bind,
            bfsRelaxBins_steps, Finset.length_sort]
          have hcard : (inst.allowed w).card ≤ Fintype.card L := Finset.card_le_univ _
          have ih := bfsRound_steps_le inst cur r ws
            (bfsRelaxBins r x w ((inst.allowed w).sort (· ≤ ·)) reach).val
          nlinarith
        · simp only [Costed.steps_bind, Costed.steps_tick, Costed.val_tick]
          have ih := bfsRound_steps_le inst cur r ws reach
          nlinarith

private theorem bfsLoop_steps_le {U L : Type*} [Fintype L] [LinearOrder L]
    (inst : SBAInstance U L) (cur : U → Option L) (assigned : List U) :
    ∀ (rem r : ℕ) (reach : ReachMap U L),
      (bfsLoop inst cur assigned rem r reach).steps ≤ rem * assigned.length * (Fintype.card L + 1)
  | 0, _, _ => by simp [bfsLoop]
  | rem + 1, r, reach => by
    simp only [bfsLoop, Costed.steps_bind]
    have h1 := bfsRound_steps_le inst cur r assigned reach
    have h2 := bfsLoop_steps_le inst cur assigned rem (r + 1)
      (bfsRound inst cur r assigned reach).val
    nlinarith

private theorem pickMinLoadBin_steps {U L : Type*} [Fintype U] [DecidableEq L]
    (inst : SBAInstance U L) (cur : U → Option L) (reach : ReachMap U L) :
    ∀ (us : List L) (best : L), (pickMinLoadBin inst cur reach us best).steps = us.length
  | [], _ => rfl
  | _ :: us, best => by
    simp only [pickMinLoadBin, Costed.steps_bind, Costed.steps_tick, List.length_cons]
    rw [pickMinLoadBin_steps inst cur reach us]; omega

private theorem augmentPath_steps_le {U L : Type*} [DecidableEq U]
    (reach : ReachMap U L) (v : U) :
    ∀ (fuel : ℕ) (u : L) (cur : U → Option L),
      (augmentPath reach v fuel u cur).steps ≤ fuel + 1
  | 0, _, _ => by simp [augmentPath]
  | fuel + 1, u, cur => by
    unfold augmentPath
    cases reach u with
    | none => simp
    | some dp =>
      rcases dp with ⟨_, opt⟩
      cases opt with
      | none => simp
      | some xw =>
        simp only [Costed.steps_bind, Costed.steps_tick, Costed.val_tick]
        have ih := augmentPath_steps_le reach v fuel xw.1 (Function.update cur xw.2 (some u))
        omega

private theorem sbaInsertOne_steps_le {U L : Type*} [Fintype U] [Fintype L]
    [DecidableEq U] [LinearOrder L] (inst : SBAInstance U L) (v : U) (assigned : List U)
    (cur : U → Option L) (hlen : assigned.length < Fintype.card U) :
    (sbaInsertOne inst v assigned cur).steps ≤ 5 * Fintype.card L * (Fintype.card U) ^ 2 := by
  have hLpos : 1 ≤ Fintype.card L := by
    obtain ⟨u, _⟩ := inst.allowed_nonempty v
    exact Fintype.card_pos_iff.mpr ⟨u⟩
  have hUpos : 1 ≤ Fintype.card U := by omega
  unfold sbaInsertOne
  simp only [Costed.steps_bind, Costed.steps_tick, Costed.val_tick, Costed.val_bind,
    pickMinLoadBin_steps, Finset.length_sort, Finset.card_univ]
  set reach0 : ReachMap U L := fun u ↦ if u ∈ inst.allowed v then some (0, none) else none
  set reach := (bfsLoop inst cur assigned assigned.length 0 reach0).val
  set uStar := (pickMinLoadBin inst cur reach ((Finset.univ : Finset L).sort (· ≤ ·))
    ((inst.allowed v).min' (inst.allowed_nonempty v))).val
  have h1 := bfsLoop_steps_le inst cur assigned assigned.length 0 reach0
  have h2 := augmentPath_steps_le reach v assigned.length uStar cur
  have hsq : assigned.length * assigned.length ≤ (Fintype.card U) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hlen.le hlen.le
  have hL2 : Fintype.card L + 1 ≤ 2 * Fintype.card L := by omega
  have hbfs : assigned.length * assigned.length * (Fintype.card L + 1) ≤
      2 * Fintype.card L * (Fintype.card U) ^ 2 := by
    calc assigned.length * assigned.length * (Fintype.card L + 1)
        ≤ (Fintype.card U) ^ 2 * (2 * Fintype.card L) := Nat.mul_le_mul hsq hL2
      _ = 2 * Fintype.card L * (Fintype.card U) ^ 2 := by ring
  have hlin : Fintype.card L + Fintype.card L + (assigned.length + 1) ≤
      3 * Fintype.card L * (Fintype.card U) ^ 2 := by
    have hU2 : 1 ≤ (Fintype.card U) ^ 2 := by nlinarith
    have hUle : assigned.length + 1 ≤ Fintype.card U := hlen
    have hUle2 : Fintype.card U ≤ Fintype.card L * (Fintype.card U) ^ 2 := by nlinarith
    nlinarith
  linarith

/-- **Running time of `solveSBA`**: at most `5 * |L| * |U|^3` elementary steps. -/
theorem solveSBA_steps_le {U L : Type*} [Fintype U] [Fintype L] [LinearOrder U] [LinearOrder L]
    (inst : SBAInstance U L) :
    (solveSBA inst).steps ≤ 5 * Fintype.card L * (Fintype.card U) ^ 3 := by
  have hloop : ∀ (rem assigned : List U) (cur : U → Option L),
      rem.length + assigned.length ≤ Fintype.card U →
      (sbaInsertLoop inst rem assigned cur).steps ≤
        rem.length * (5 * Fintype.card L * (Fintype.card U) ^ 2) := by
    intro rem
    induction rem with
    | nil => intro _ _ _; simp [sbaInsertLoop]
    | cons v vs ih =>
      intro assigned cur hlen
      simp only [sbaInsertLoop, Costed.steps_bind, List.length_cons] at hlen ⊢
      have h1 := sbaInsertOne_steps_le inst v assigned cur (by omega)
      have h2 := ih (v :: assigned) (sbaInsertOne inst v assigned cur).val (by simp; omega)
      nlinarith
  unfold solveSBA
  simp only [Costed.steps_bind, Costed.steps_pure, add_zero]
  have h := hloop ((Finset.univ : Finset U).sort (· ≤ ·)) [] (fun _ ↦ none)
    (by simp [Finset.length_sort])
  simp only [Finset.length_sort, Finset.card_univ] at h
  calc (sbaInsertLoop inst ((Finset.univ : Finset U).sort (· ≤ ·)) [] (fun _ ↦ none)).steps
      ≤ Fintype.card U * (5 * Fintype.card L * (Fintype.card U) ^ 2) := h
    _ = 5 * Fintype.card L * (Fintype.card U) ^ 3 := by ring

/-! #### Correctness and Optimality of `solveSBA` -/

/-- Structural validity of a BFS reachability map `reach` relative to `(inst, cur, assigned, v)`
with maximum stored depth at most `rmax`. -/
private def ValidReach {U L : Type*} (inst : SBAInstance U L) (cur : U → Option L)
    (assigned : List U) (v : U) (rmax : ℕ) (reach : ReachMap U L) : Prop :=
  (∀ u ∈ inst.allowed v, reach u = some (0, none)) ∧
  (∀ u d p, reach u = some (d, p) → d ≤ rmax) ∧
  (∀ u d, reach u = some (d, none) → d = 0 ∧ u ∈ inst.allowed v) ∧
  (∀ u d x w, reach u = some (d, some (x, w)) →
    w ∈ assigned ∧ cur w = some x ∧ u ∈ inst.allowed w ∧
      ∃ d' < d, ∃ p, reach x = some (d', p))

private theorem ValidReach.mono_rmax {U L : Type*} {inst : SBAInstance U L} {cur : U → Option L}
    {assigned : List U} {v : U} {r₁ r₂ : ℕ} {reach : ReachMap U L}
    (hr : r₁ ≤ r₂) (h : ValidReach inst cur assigned v r₁ reach) :
    ValidReach inst cur assigned v r₂ reach :=
  ⟨h.1, fun u d p hu ↦ (h.2.1 u d p hu).trans hr, h.2.2.1, h.2.2.2⟩

private theorem validReach_sound {U L : Type*} {inst : SBAInstance U L} {cur : U → Option L}
    {assigned : List U} {v : U} {rmax : ℕ} {reach : ReachMap U L}
    (hval : ValidReach inst cur assigned v rmax reach) :
    ∀ (d : ℕ) (u : L) (p : Option (L × U)), reach u = some (d, p) →
      ∃ u₀ ∈ inst.allowed v, ExchangeReach inst cur u₀ u := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro u p hu
    cases p with
    | none =>
      obtain ⟨_, hmem⟩ := hval.2.2.1 u d hu
      exact ⟨u, hmem, .refl u⟩
    | some xw =>
      rcases xw with ⟨x, w⟩
      obtain ⟨_, hcur, hall, d', hlt, p', hrx⟩ := hval.2.2.2 u d x w hu
      obtain ⟨u₀, hu₀, hreach⟩ := ih d' hlt x p' hrx
      exact ⟨u₀, hu₀, hreach.trans (.step ⟨w, hcur, hall⟩ (.refl u))⟩

private theorem bfsRelaxBins_valid {U L : Type*} [DecidableEq L] {inst : SBAInstance U L}
    {cur : U → Option L} {assigned : List U} {v : U} {r d : ℕ} {x : L} {w : U}
    {p : Option (L × U)} (hw : w ∈ assigned) (hcur : cur w = some x) (hd : d ≤ r) :
    ∀ (ys : List L) (reach : ReachMap U L),
      (∀ y ∈ ys, y ∈ inst.allowed w) →
      reach x = some (d, p) →
      ValidReach inst cur assigned v (r + 1) reach →
      let rm := (bfsRelaxBins r x w ys reach).val
      ValidReach inst cur assigned v (r + 1) rm ∧
        (∀ u e, reach u = some e → rm u = some e) ∧
        (∀ y ∈ ys, ∃ d' ≤ r + 1, ∃ p', rm y = some (d', p'))
  | [], reach, _, _, hval => ⟨hval, fun _ _ h ↦ h, fun _ h ↦ by cases h⟩
  | y :: ys, reach, hall, hrx, hval => by
    let reach1 : ReachMap U L := match reach y with
      | none => Function.update reach y (some (r + 1, some (x, w)))
      | some _ => reach
    have hmon1 : ∀ u e, reach u = some e → reach1 u = some e := by
      intro u e hu
      dsimp only [reach1]
      cases hry : reach y with
      | some _ => exact hu
      | none =>
        have huy : u ≠ y := fun hEq ↦ by rw [hEq, hry] at hu; cases hu
        simp [Function.update, huy, hu]
    have hval1 : ValidReach inst cur assigned v (r + 1) reach1 := by
      refine ⟨fun u hu ↦ hmon1 u _ (hval.1 u hu), ?_, ?_, ?_⟩
      · intro u d1 p1 hu
        dsimp only [reach1] at hu
        cases hry : reach y with
        | some _ => rw [hry] at hu; exact hval.2.1 u d1 p1 hu
        | none =>
          rw [hry] at hu; dsimp only at hu
          by_cases huy : u = y
          · subst huy; rw [Function.update_self] at hu; cases hu; exact le_rfl
          · rw [Function.update_of_ne huy] at hu; exact hval.2.1 u d1 p1 hu
      · intro u d1 hu
        dsimp only [reach1] at hu
        cases hry : reach y with
        | some _ => rw [hry] at hu; exact hval.2.2.1 u d1 hu
        | none =>
          rw [hry] at hu; dsimp only at hu
          by_cases huy : u = y
          · subst huy; rw [Function.update_self] at hu; cases hu
          · rw [Function.update_of_ne huy] at hu; exact hval.2.2.1 u d1 hu
      · intro u d1 x1 w1 hu
        dsimp only [reach1] at hu
        cases hry : reach y with
        | some _ =>
          rw [hry] at hu
          obtain ⟨h1, h2, h3, d', hlt, p', hx1⟩ := hval.2.2.2 u d1 x1 w1 hu
          exact ⟨h1, h2, h3, d', hlt, p', hmon1 x1 _ hx1⟩
        | none =>
          rw [hry] at hu; dsimp only at hu
          by_cases huy : u = y
          · subst huy; rw [Function.update_self] at hu; cases hu
            exact ⟨hw, hcur, hall u List.mem_cons_self, d, by omega, p, hmon1 x _ hrx⟩
          · rw [Function.update_of_ne huy] at hu
            obtain ⟨h1, h2, h3, d', hlt, p', hx1⟩ := hval.2.2.2 u d1 x1 w1 hu
            exact ⟨h1, h2, h3, d', hlt, p', hmon1 x1 _ hx1⟩
    have hy1 : ∃ d' ≤ r + 1, ∃ p', reach1 y = some (d', p') := by
      dsimp only [reach1]
      cases hry : reach y with
      | none => exact ⟨r + 1, le_rfl, some (x, w), by simp [Function.update]⟩
      | some e => exact ⟨e.1, hval.2.1 y e.1 e.2 hry, e.2, hry⟩
    have ih := bfsRelaxBins_valid hw hcur hd ys reach1
      (fun z hz ↦ hall z (List.mem_cons_of_mem y hz)) (hmon1 x _ hrx) hval1
    have hval_eq : (bfsRelaxBins r x w (y :: ys) reach).val =
        (bfsRelaxBins r x w ys reach1).val := by
      simp [bfsRelaxBins, reach1]
    rw [hval_eq]
    refine ⟨ih.1, fun u e hu ↦ ih.2.1 u e (hmon1 u e hu), fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hzs
    · obtain ⟨d', hd', p', hrz⟩ := hy1
      exact ⟨d', hd', p', ih.2.1 z _ hrz⟩
    · exact ih.2.2 z hzs

private theorem bfsRound_valid {U L : Type*} [LinearOrder L] {inst : SBAInstance U L}
    {cur : U → Option L} {assigned : List U} {v : U} {r : ℕ} :
    ∀ (ws : List U) (reach : ReachMap U L),
      (∀ w ∈ ws, w ∈ assigned) →
      ValidReach inst cur assigned v (r + 1) reach →
      let rm := (bfsRound inst cur r ws reach).val
      ValidReach inst cur assigned v (r + 1) rm ∧
        (∀ u e, reach u = some e → rm u = some e) ∧
        (∀ w ∈ ws, ∀ x d p y, cur w = some x → reach x = some (d, p) → d ≤ r →
          y ∈ inst.allowed w → ∃ d' ≤ r + 1, ∃ p', rm y = some (d', p'))
  | [], reach, _, hval => ⟨hval, fun _ _ h ↦ h, fun _ h ↦ by cases h⟩
  | w :: ws, reach, hsub, hval => by
    have hws_sub : ∀ w' ∈ ws, w' ∈ assigned := fun w' hw' ↦ hsub w' (List.mem_cons_of_mem w hw')
    cases hcw : cur w with
    | none =>
      have ih := bfsRound_valid ws reach hws_sub hval
      have hval_eq : (bfsRound inst cur r (w :: ws) reach).val =
          (bfsRound inst cur r ws reach).val := by simp [bfsRound, hcw]
      rw [hval_eq]
      refine ⟨ih.1, ih.2.1, fun w' hw' x d p y hcw' hrx hd hy ↦ ?_⟩
      rcases List.mem_cons.mp hw' with rfl | hmem
      · rw [hcw] at hcw'; cases hcw'
      · exact ih.2.2 w' hmem x d p y hcw' hrx hd hy
    | some x0 =>
      cases hrx0 : reach x0 with
      | none =>
        have ih := bfsRound_valid ws reach hws_sub hval
        have hval_eq : (bfsRound inst cur r (w :: ws) reach).val =
            (bfsRound inst cur r ws reach).val := by simp [bfsRound, hcw, hrx0]
        rw [hval_eq]
        refine ⟨ih.1, ih.2.1, fun w' hw' x d p y hcw' hrx hd hy ↦ ?_⟩
        rcases List.mem_cons.mp hw' with rfl | hmem
        · rw [hcw] at hcw'; cases hcw'; rw [hrx0] at hrx; cases hrx
        · exact ih.2.2 w' hmem x d p y hcw' hrx hd hy
      | some dp0 =>
        rcases dp0 with ⟨d0, p0⟩
        by_cases hd0 : d0 ≤ r
        · have hrel := bfsRelaxBins_valid (hsub w List.mem_cons_self) hcw hd0
            ((inst.allowed w).sort (· ≤ ·)) reach
            (fun y hy ↦ (Finset.mem_sort (· ≤ ·)).mp hy) hrx0 hval
          set reach1 := (bfsRelaxBins r x0 w ((inst.allowed w).sort (· ≤ ·)) reach).val
          have ih := bfsRound_valid ws reach1 hws_sub hrel.1
          have hval_eq : (bfsRound inst cur r (w :: ws) reach).val =
              (bfsRound inst cur r ws reach1).val := by
            simp [bfsRound, hcw, hrx0, hd0, reach1]
          rw [hval_eq]
          refine ⟨ih.1, fun u e hu ↦ ih.2.1 u e (hrel.2.1 u e hu),
            fun w' hw' x d p y hcw' hrx hd hy ↦ ?_⟩
          rcases List.mem_cons.mp hw' with rfl | hmem
          · have hsort : y ∈ (inst.allowed w').sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hy
            obtain ⟨d', hd', p', hry1⟩ := hrel.2.2 y hsort
            exact ⟨d', hd', p', ih.2.1 y _ hry1⟩
          · exact ih.2.2 w' hmem x d p y hcw' (hrel.2.1 x _ hrx) hd hy
        · have ih := bfsRound_valid ws reach hws_sub hval
          have hval_eq : (bfsRound inst cur r (w :: ws) reach).val =
              (bfsRound inst cur r ws reach).val := by simp [bfsRound, hcw, hrx0, hd0]
          rw [hval_eq]
          refine ⟨ih.1, ih.2.1, fun w' hw' x d p y hcw' hrx hd hy ↦ ?_⟩
          rcases List.mem_cons.mp hw' with rfl | hmem
          · rw [hcw] at hcw'; cases hcw'; rw [hrx0] at hrx
            cases hrx; exact absurd hd hd0
          · exact ih.2.2 w' hmem x d p y hcw' hrx hd hy

/-- Directed exchange path recording the list of traversed edge tails. -/
private inductive AssignedPath {U L : Type*} (inst : SBAInstance U L) (cur : U → Option L)
    (assigned : List U) : List L → L → L → Prop
  | nil (u : L) : AssignedPath inst cur assigned [] u u
  | cons {ps : List L} {x y z : L} {w : U}
      (hw : w ∈ assigned) (hcur : cur w = some x) (hy : y ∈ inst.allowed w)
      (hrest : AssignedPath inst cur assigned ps y z) :
      AssignedPath inst cur assigned (x :: ps) x z

private theorem assignedPath_of_exchangeReach {U L : Type*} {inst : SBAInstance U L}
    {cur : U → Option L} {assigned : List U} (hsupp : ∀ w, cur w ≠ none → w ∈ assigned)
    {x y : L} (h : ExchangeReach inst cur x y) :
    ∃ ps, AssignedPath inst cur assigned ps x y := by
  induction h with
  | refl u => exact ⟨[], .nil u⟩
  | step hadj _ ih =>
    obtain ⟨w, hcw, hy⟩ := hadj
    obtain ⟨ps, hps⟩ := ih
    exact ⟨_ :: ps, .cons (hsupp w (by simp [hcw])) hcw hy hps⟩

private theorem assignedPath_suffix_of_mem {U L : Type*} {inst : SBAInstance U L}
    {cur : U → Option L} {assigned : List U} :
    ∀ {ps : List L} {x z a : L}, a ∈ ps → AssignedPath inst cur assigned ps x z →
      ∃ ps₂, (ps.Nodup → ps₂.Nodup) ∧ AssignedPath inst cur assigned ps₂ a z
  | [], _, _, _, ha, _ => by cases ha
  | _ :: ps, x, z, a, ha, .cons hw hcur hy hrest => by
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact ⟨a :: ps, id, .cons hw hcur hy hrest⟩
    · obtain ⟨ps₂, hnd, hp₂⟩ := assignedPath_suffix_of_mem hmem hrest
      exact ⟨ps₂, fun h ↦ hnd (List.nodup_cons.mp h).2, hp₂⟩

private theorem assignedPath_exists_nodup {U L : Type*}
    {inst : SBAInstance U L} {cur : U → Option L} {assigned : List U} {ps : List L} {x z : L}
    (hp : AssignedPath inst cur assigned ps x z) :
    ∃ ps', ps'.Nodup ∧ AssignedPath inst cur assigned ps' x z := by
  classical
  induction hp with
  | nil u => exact ⟨[], List.nodup_nil, .nil u⟩
  | @cons ps x y z w hw hcur hy _ ih =>
    obtain ⟨ps', hnd, hp'⟩ := ih
    by_cases hx : x ∈ ps'
    · obtain ⟨ps₂, hnd₂, hp₂⟩ := assignedPath_suffix_of_mem hx hp'
      exact ⟨ps₂, hnd₂ hnd, hp₂⟩
    · exact ⟨x :: ps', List.nodup_cons.mpr ⟨hx, hnd⟩, .cons hw hcur hy hp'⟩

private theorem assignedPath_mem_filterMap {U L : Type*} {inst : SBAInstance U L}
    {cur : U → Option L} {assigned : List U} {ps : List L} {x z : L}
    (hp : AssignedPath inst cur assigned ps x z) :
    ∀ a ∈ ps, a ∈ assigned.filterMap cur := by
  induction hp with
  | nil _ => intro _ ha; cases ha
  | @cons ps x y z w hw hcur _ _ ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact List.mem_filterMap.mpr ⟨w, hw, hcur⟩
    · exact ih a hmem

private theorem exists_assignedPath_le_length {U L : Type*}
    {inst : SBAInstance U L} {cur : U → Option L} {assigned : List U}
    (hsupp : ∀ w, cur w ≠ none → w ∈ assigned) {x y : L} (h : ExchangeReach inst cur x y) :
    ∃ ps, ps.length ≤ assigned.length ∧ AssignedPath inst cur assigned ps x y := by
  classical
  obtain ⟨ps0, hp0⟩ := assignedPath_of_exchangeReach hsupp h
  obtain ⟨ps, hnd, hp⟩ := assignedPath_exists_nodup hp0
  have hsub : ps.toFinset ⊆ (assigned.filterMap cur).toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (assignedPath_mem_filterMap hp a (List.mem_toFinset.mp ha))
  have hlen : ps.length ≤ assigned.length := by
    calc ps.length = ps.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ (assigned.filterMap cur).toFinset.card := Finset.card_le_card hsub
      _ ≤ (assigned.filterMap cur).length := List.toFinset_card_le _
      _ ≤ assigned.length := List.length_filterMap_le _ _
  exact ⟨ps, hlen, hp⟩

private theorem bfsLoop_valid {U L : Type*} [LinearOrder L] {inst : SBAInstance U L}
    {cur : U → Option L} {assigned : List U} {v : U} :
    ∀ (rem r : ℕ) (reach : ReachMap U L),
      ValidReach inst cur assigned v r reach →
      let rm := (bfsLoop inst cur assigned rem r reach).val
      ValidReach inst cur assigned v (r + rem) rm ∧
        (∀ u e, reach u = some e → rm u = some e) ∧
        (∀ ps x y d p, ps.length ≤ rem → reach x = some (d, p) → d ≤ r →
          AssignedPath inst cur assigned ps x y →
          ∃ d' ≤ r + ps.length, ∃ p', rm y = some (d', p'))
  | 0, r, reach, hval => by
    refine ⟨hval, fun _ _ h ↦ h, fun ps x y d p hlen hrx hd hp ↦ ?_⟩
    cases hp with
    | nil _ => exact ⟨d, hd, p, hrx⟩
    | cons _ _ _ _ => simp at hlen
  | rem + 1, r, reach, hval => by
    have hrnd := bfsRound_valid assigned reach (fun _ h ↦ h) (hval.mono_rmax (Nat.le_succ r))
    set reach1 := (bfsRound inst cur r assigned reach).val
    have ih := bfsLoop_valid rem (r + 1) reach1 hrnd.1
    have hval_eq : (bfsLoop inst cur assigned (rem + 1) r reach).val =
        (bfsLoop inst cur assigned rem (r + 1) reach1).val := by simp [bfsLoop, reach1]
    rw [hval_eq]
    have hrmax : r + 1 + rem = r + (rem + 1) := by omega
    refine ⟨hrmax ▸ ih.1, fun u e hu ↦ ih.2.1 u e (hrnd.2.1 u e hu),
      fun ps x y d p hlen hrx hd hp ↦ ?_⟩
    cases hp with
    | nil _ => exact ⟨d, by omega, p, ih.2.1 x _ (hrnd.2.1 x _ hrx)⟩
    | @cons ps' _ z _ w hw hcur hz hrest =>
      obtain ⟨d1, hd1, p1, hrz1⟩ := hrnd.2.2 w hw x d p z hcur hrx hd hz
      simp only [List.length_cons] at hlen ⊢
      obtain ⟨d', hd', p', hry⟩ := ih.2.2 ps' z y d1 p1 (by omega) hrz1 hd1 hrest
      exact ⟨d', by omega, p', hry⟩

private theorem pickMinLoadBin_spec {U L : Type*} [Fintype U] [DecidableEq L]
    (inst : SBAInstance U L) (cur : U → Option L) (reach : ReachMap U L) :
    ∀ (us : List L) (best : L),
      (reach best).isSome = true →
      let uStar := (pickMinLoadBin inst cur reach us best).val
      (reach uStar).isSome = true ∧
        partialBinLoad inst cur uStar ≤ partialBinLoad inst cur best ∧
        (∀ u ∈ us, (reach u).isSome = true →
          partialBinLoad inst cur uStar ≤ partialBinLoad inst cur u)
  | [], best, hbest => ⟨hbest, le_rfl, fun _ h ↦ by cases h⟩
  | u :: us, best, hbest => by
    let best1 :=
      if (reach u).isSome ∧ partialBinLoad inst cur u < partialBinLoad inst cur best then
        u
      else best
    have hbest1_reach : (reach best1).isSome = true := by
      dsimp only [best1]; split_ifs with h
      · exact h.1
      · exact hbest
    have hbest1_le : partialBinLoad inst cur best1 ≤ partialBinLoad inst cur best := by
      dsimp only [best1]; split_ifs with h
      · exact h.2.le
      · exact le_rfl
    have hbest1_u : (reach u).isSome = true →
        partialBinLoad inst cur best1 ≤ partialBinLoad inst cur u := by
      intro hu
      dsimp only [best1]; split_ifs with h
      · exact le_rfl
      · have hnot : ¬ partialBinLoad inst cur u < partialBinLoad inst cur best :=
          fun hlt ↦ h ⟨hu, hlt⟩
        omega
    have ih := pickMinLoadBin_spec inst cur reach us best1 hbest1_reach
    have hval_eq : (pickMinLoadBin inst cur reach (u :: us) best).val =
        (pickMinLoadBin inst cur reach us best1).val := by simp [pickMinLoadBin, best1]
    rw [hval_eq]
    refine ⟨ih.1, ih.2.1.trans hbest1_le, fun z hz hrz ↦ ?_⟩
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact ih.2.1.trans (hbest1_u hrz)
    · exact ih.2.2 z hmem hrz

private theorem partialBinCount_update_from_none {U L : Type*} [Fintype U]
    [DecidableEq U] [DecidableEq L] {cur : U → Option L} {w : U} {u b : L}
    (hw : cur w = none) :
    (partialBinCount (Function.update cur w (some u)) b : ℤ) =
      (partialBinCount cur b : ℤ) + if b = u then 1 else 0 := by
  unfold partialBinCount
  by_cases hbu : b = u
  · subst hbu
    have hnot : w ∉ Finset.univ.filter fun v ↦ cur v = some b := by simp [hw]
    have hEq : (Finset.univ.filter fun v ↦ Function.update cur w (some b) v = some b) =
        insert w (Finset.univ.filter fun v ↦ cur v = some b) := by
      ext v
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [Function.update, hvw]
    rw [hEq, Finset.card_insert_of_notMem hnot]
    simp
  · have hEq : (Finset.univ.filter fun v ↦ Function.update cur w (some u) v = some b) =
        (Finset.univ.filter fun v ↦ cur v = some b) := by
      ext v
      by_cases hvw : v = w
      · subst hvw; simp [hw, Ne.symm hbu]
      · simp [Function.update, hvw]
    rw [hEq]; simp [hbu]

private theorem partialBinCount_update_from_some {U L : Type*} [Fintype U]
    [DecidableEq U] [DecidableEq L] {cur : U → Option L} {w : U} {x u b : L}
    (hw : cur w = some x) :
    (partialBinCount (Function.update cur w (some u)) b : ℤ) =
      (partialBinCount cur b : ℤ) + (if b = u then 1 else 0) - (if b = x then 1 else 0) := by
  unfold partialBinCount
  by_cases hux : u = x
  · subst hux
    have hupd : Function.update cur w (some u) = cur := by
      funext v; by_cases hvw : v = w
      · subst hvw; simp [hw]
      · simp [Function.update, hvw]
    rw [hupd]; ring
  · by_cases hbu : b = u
    · subst hbu
      have hnot : w ∉ Finset.univ.filter fun v ↦ cur v = some b := by simp [hw, Ne.symm hux]
      have hEq : (Finset.univ.filter fun v ↦ Function.update cur w (some b) v = some b) =
          insert w (Finset.univ.filter fun v ↦ cur v = some b) := by
        ext v; by_cases hvw : v = w
        · subst hvw; simp
        · simp [Function.update, hvw]
      rw [hEq, Finset.card_insert_of_notMem hnot]
      simp [hux]
    · by_cases hbx : b = x
      · subst hbx
        have hmem : w ∈ Finset.univ.filter fun v ↦ cur v = some b := by simp [hw]
        have hEq : (Finset.univ.filter fun v ↦ Function.update cur w (some u) v = some b) =
            (Finset.univ.filter fun v ↦ cur v = some b).erase w := by
          ext v; by_cases hvw : v = w
          · subst hvw; simp [hux]
          · simp [Function.update, hvw]
        rw [hEq, Finset.card_erase_of_mem hmem]
        have hpos : 1 ≤ (Finset.univ.filter fun v ↦ cur v = some b).card :=
          Finset.card_pos.mpr ⟨w, hmem⟩
        simp only [hbu, ↓reduceIte]
        omega
      · have hEq : (Finset.univ.filter fun v ↦ Function.update cur w (some u) v = some b) =
            (Finset.univ.filter fun v ↦ cur v = some b) := by
          ext v; by_cases hvw : v = w
          · subst hvw; simp [hw, Ne.symm hbu, Ne.symm hbx]
          · simp [Function.update, hvw]
        rw [hEq]; simp [hbu, hbx]

private theorem augmentPath_spec {U L : Type*} [Fintype U] [DecidableEq U] [DecidableEq L]
    {inst : SBAInstance U L} {cur0 : U → Option L} {assigned : List U} {v : U} {rmax : ℕ}
    {reach : ReachMap U L} (hval : ValidReach inst cur0 assigned v rmax reach)
    (hv_none : cur0 v = none) (hv_not : v ∉ assigned) :
    ∀ (fuel : ℕ) (u : L) (d : ℕ) (p : Option (L × U)) (cur : U → Option L),
      reach u = some (d, p) → d ≤ fuel →
      cur v = none →
      (∀ w z d' p', cur0 w = some z → reach z = some (d', p') → d' < d → cur w = cur0 w) →
      let cur' := (augmentPath reach v fuel u cur).val
      (∀ b : L, (partialBinCount cur' b : ℤ) =
        (partialBinCount cur b : ℤ) + if b = u then 1 else 0) ∧
      (∃ u₀ ∈ inst.allowed v, cur' v = some u₀ ∧ ExchangeReach inst cur0 u₀ u) ∧
      (∀ w ≠ v, cur' w = cur w ∨
        ∃ a x d' p', cur' w = some a ∧ cur0 w = some x ∧ a ∈ inst.allowed w ∧
          reach x = some (d', p') ∧ d' < d ∧ ExchangeReach inst cur0 a u)
  | 0, u, d, p, cur, hru, hd, hcv, _ => by
    have hd0 : d = 0 := by omega
    subst hd0
    have hp_none : p = none := by
      cases p with
      | none => rfl
      | some xw =>
        obtain ⟨_, _, _, d', hlt, _, _⟩ := hval.2.2.2 u 0 xw.1 xw.2 hru
        omega
    subst hp_none
    have hu_mem : u ∈ inst.allowed v := (hval.2.2.1 u 0 hru).2
    have hval_eq : (augmentPath reach v 0 u cur).val = Function.update cur v (some u) := rfl
    rw [hval_eq]
    refine ⟨fun b ↦ partialBinCount_update_from_none hcv,
      ⟨u, hu_mem, by simp [Function.update], .refl u⟩,
      fun w hw ↦ Or.inl (by simp [Function.update, hw])⟩
  | fuel + 1, u, d, p, cur, hru, hd, hcv, hagree => by
    cases p with
    | none =>
      have hu_mem : u ∈ inst.allowed v := (hval.2.2.1 u d hru).2
      have hval_eq : (augmentPath reach v (fuel + 1) u cur).val =
          Function.update cur v (some u) := by simp [augmentPath, hru]
      rw [hval_eq]
      refine ⟨fun b ↦ partialBinCount_update_from_none hcv,
        ⟨u, hu_mem, by simp [Function.update], .refl u⟩,
        fun w hw ↦ Or.inl (by simp [Function.update, hw])⟩
    | some xw =>
      rcases xw with ⟨x, w0⟩
      obtain ⟨hw0_mem, hcw0, hu_allow, d', hlt, p', hrx⟩ := hval.2.2.2 u d x w0 hru
      have hw0_ne_v : w0 ≠ v := fun hEq ↦ hv_not (hEq ▸ hw0_mem)
      have hcur_w0 : cur w0 = some x := by
        rw [hagree w0 x d' p' hcw0 hrx hlt, hcw0]
      set cur1 := Function.update cur w0 (some u)
      have hcv1 : cur1 v = none := by simp [cur1, Ne.symm hw0_ne_v, hcv]
      have hagree1 : ∀ w z d'' p'', cur0 w = some z → reach z = some (d'', p'') → d'' < d' →
          cur1 w = cur0 w := by
        intro w z d'' p'' hcw hrz hd''
        have hww0 : w ≠ w0 := by
          intro hEq; subst hEq
          rw [hcw0] at hcw; cases hcw
          rw [hrx] at hrz; cases hrz
          omega
        simp only [cur1, Function.update_of_ne hww0]
        exact hagree w z d'' p'' hcw hrz (lt_trans hd'' hlt)
      have ih := augmentPath_spec hval hv_none hv_not fuel x d' p' cur1 hrx (by omega) hcv1 hagree1
      have hval_eq : (augmentPath reach v (fuel + 1) u cur).val =
          (augmentPath reach v fuel x cur1).val := by simp [augmentPath, hru, cur1]
      rw [hval_eq]
      have hadj_xu : ExchangeAdj inst cur0 x u := ⟨w0, hcw0, hu_allow⟩
      refine ⟨fun b ↦ ?_, ?_, ?_⟩
      · have h1 := ih.1 b
        have h2 := partialBinCount_update_from_some (u := u) (b := b) hcur_w0
        linarith
      · obtain ⟨u₀, hu₀, hcv', hreach⟩ := ih.2.1
        exact ⟨u₀, hu₀, hcv', hreach.trans (.step hadj_xu (.refl u))⟩
      · intro w hw_ne_v
        rcases ih.2.2 w hw_ne_v with heq | ⟨a, x1, d1, p1, hcw', hcw0', ha, hrx1, hd1, hreach⟩
        · by_cases hww0 : w = w0
          · subst hww0
            refine Or.inr ⟨u, x, d', p', ?_, hcw0, hu_allow, hrx, hlt, .refl u⟩
            simpa [cur1, Function.update] using heq
          · exact Or.inl (by simpa [cur1, Function.update, hww0] using heq)
        · exact Or.inr ⟨a, x1, d1, p1, hcw', hcw0', ha, hrx1, lt_trans hd1 hlt,
            hreach.trans (.step hadj_xu (.refl u))⟩

/-- Partial-assignment loop invariant maintained across `sbaInsertLoop`. -/
private def PartialInv {U L : Type*} [Fintype U] [DecidableEq L]
    (inst : SBAInstance U L) (assigned : List U) (cur : U → Option L) : Prop :=
  (∀ w, w ∈ assigned ↔ (cur w).isSome = true) ∧
  (∀ w u, cur w = some u → u ∈ inst.allowed w) ∧
  NoImprovingExchangePath inst cur

private theorem sbaInsertOne_preserves_inv {U L : Type*} [Fintype U] [Fintype L]
    [DecidableEq U] [LinearOrder L] {inst : SBAInstance U L} {v : U}
    {assigned : List U} {cur : U → Option L}
    (hv_not : v ∉ assigned) (hinv : PartialInv inst assigned cur) :
    PartialInv inst (v :: assigned) (sbaInsertOne inst v assigned cur).val := by
  have hcv_none : cur v = none := by
    cases h : cur v with
    | none => rfl
    | some u =>
      have : v ∈ assigned := (hinv.1 v).mpr (by simp [h])
      exact absurd this hv_not
  have hsupp : ∀ w, cur w ≠ none → w ∈ assigned := fun w hw ↦
    (hinv.1 w).mpr (Option.isSome_iff_ne_none.mpr hw)
  let reach0 : ReachMap U L := fun u ↦ if u ∈ inst.allowed v then some (0, none) else none
  have hval0 : ValidReach inst cur assigned v 0 reach0 := by
    refine ⟨fun u hu ↦ by simp [reach0, hu], ?_, ?_, ?_⟩
    · intro u d p hu
      dsimp only [reach0] at hu
      split_ifs at hu with h
      cases hu; exact le_rfl
    · intro u d hu
      dsimp only [reach0] at hu
      split_ifs at hu with h
      cases hu; exact ⟨rfl, h⟩
    · intro u d x w hu
      dsimp only [reach0] at hu
      split_ifs at hu; cases hu
  have hbfs := bfsLoop_valid assigned.length 0 reach0 hval0
  set reach := (bfsLoop inst cur assigned assigned.length 0 reach0).val
  have hval_reach : ValidReach inst cur assigned v assigned.length reach := by
    simpa [Nat.zero_add] using hbfs.1
  have hreach_iff : ∀ u : L, (reach u).isSome = true ↔
      ∃ u₀ ∈ inst.allowed v, ExchangeReach inst cur u₀ u := by
    intro u
    constructor
    · intro hs
      cases hru : reach u with
      | none => simp [hru] at hs
      | some dp => exact validReach_sound hval_reach dp.1 u dp.2 hru
    · rintro ⟨u₀, hu₀, hpath⟩
      obtain ⟨ps, hlen, hp⟩ := exists_assignedPath_le_length hsupp hpath
      have hr0 : reach0 u₀ = some (0, none) := by simp [reach0, hu₀]
      obtain ⟨d', _, p', hru⟩ := hbfs.2.2 ps u₀ u 0 none hlen hr0 le_rfl hp
      simp [hru]
  let fallback : L := (inst.allowed v).min' (inst.allowed_nonempty v)
  have hfb_mem : fallback ∈ inst.allowed v := Finset.min'_mem _ _
  have hfb_reach : (reach fallback).isSome = true := by
    rw [hval_reach.1 fallback hfb_mem]; rfl
  have hpick := pickMinLoadBin_spec inst cur reach ((Finset.univ : Finset L).sort (· ≤ ·))
    fallback hfb_reach
  set uStar := (pickMinLoadBin inst cur reach ((Finset.univ : Finset L).sort (· ≤ ·)) fallback).val
  have huStar_min : ∀ u : L, (reach u).isSome = true →
      partialBinLoad inst cur uStar ≤ partialBinLoad inst cur u := fun u hu ↦
    hpick.2.2 u ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ u)) hu
  have huStar_some : ∃ d p, reach uStar = some (d, p) := by
    cases h : reach uStar with
    | none => have h1 := hpick.1; simp [h] at h1
    | some dp => exact ⟨dp.1, dp.2, rfl⟩
  obtain ⟨dStar, pStar, hruStar⟩ := huStar_some
  have hdStar_le : dStar ≤ assigned.length := hval_reach.2.1 uStar dStar pStar hruStar
  have haug := augmentPath_spec hval_reach hcv_none hv_not assigned.length uStar dStar pStar cur
    hruStar hdStar_le hcv_none (fun _ _ _ _ _ _ _ ↦ rfl)
  set cur' := (augmentPath reach v assigned.length uStar cur).val
  have hval_eq : (sbaInsertOne inst v assigned cur).val = cur' := by
    simp [sbaInsertOne, reach0, reach, fallback, uStar, cur']
  rw [hval_eq]
  have hcnt_nat : ∀ b : L, partialBinCount cur' b =
      partialBinCount cur b + if b = uStar then 1 else 0 := by
    intro b
    have hZ := haug.1 b
    split_ifs at hZ ⊢ <;> omega
  have hload_nat : ∀ b : L, partialBinLoad inst cur' b =
      partialBinLoad inst cur b + if b = uStar then 1 else 0 := by
    intro b
    unfold partialBinLoad; rw [hcnt_nat b]; omega
  have hedge : ∀ a b : L, ExchangeAdj inst cur' a b →
      ExchangeAdj inst cur a b ∨ (ExchangeReach inst cur a uStar ∧ (reach b).isSome = true) := by
    rintro a b ⟨w, hcw', hb⟩
    by_cases hwv : w = v
    · subst hwv
      obtain ⟨u₀, hu₀, hcv', hreach⟩ := haug.2.1
      rw [hcv'] at hcw'; cases hcw'
      refine Or.inr ⟨hreach, (hreach_iff b).mpr ⟨b, hb, .refl b⟩⟩
    · rcases haug.2.2 w hwv with heq | ⟨a', x, d', p', hcw'', hcw0, _, hrx, _, hreach⟩
      · rw [heq] at hcw'
        exact Or.inl ⟨w, hcw', hb⟩
      · rw [hcw''] at hcw'; cases hcw'
        refine Or.inr ⟨hreach, ?_⟩
        obtain ⟨u₀, hu₀, hrux⟩ := validReach_sound hval_reach d' x p' hrx
        exact (hreach_iff b).mpr ⟨u₀, hu₀, hrux.trans (.step ⟨w, hcw0, hb⟩ (.refl b))⟩
  have hreach_closed : ∀ x y : L, (reach x).isSome = true → ExchangeReach inst cur' x y →
      (reach y).isSome = true := by
    intro x y hx hpath
    induction hpath with
    | refl _ => exact hx
    | step hadj _ ih =>
      rcases hedge _ _ hadj with hold | ⟨_, hy⟩
      · obtain ⟨u₀, hu₀, hru⟩ := (hreach_iff _).mp hx
        exact ih ((hreach_iff _).mpr ⟨u₀, hu₀, hru.trans (.step hold (.refl _))⟩)
      · exact ih hy
  have hpath_dich : ∀ x y : L, ExchangeReach inst cur' x y →
      ExchangeReach inst cur x y ∨ (ExchangeReach inst cur x uStar ∧ (reach y).isSome = true) := by
    intro x y hpath
    induction hpath with
    | refl u => exact Or.inl (.refl u)
    | @step x1 y1 z1 hadj hrest ih =>
      rcases hedge x1 y1 hadj with hold | ⟨hxu, hy1⟩
      · rcases ih with hrest_old | ⟨hyu, hz⟩
        · exact Or.inl (.step hold hrest_old)
        · exact Or.inr ⟨.step hold hyu, hz⟩
      · exact Or.inr ⟨hxu, hreach_closed y1 z1 hy1 hrest⟩
  refine ⟨?_, ?_, ?_⟩
  · intro w
    by_cases hwv : w = v
    · subst hwv
      obtain ⟨u₀, _, hcv', _⟩ := haug.2.1
      simp [hcv']
    · simp only [List.mem_cons, hwv, false_or]
      rcases haug.2.2 w hwv with heq | ⟨a, x, _, _, hcw', hcw0, _, _, _, _⟩
      · rw [heq]; exact hinv.1 w
      · rw [hcw']; simp only [Option.isSome_some, iff_true]
        exact (hinv.1 w).mpr (by simp [hcw0])
  · intro w u hcw'
    by_cases hwv : w = v
    · subst hwv
      obtain ⟨u₀, hu₀, hcv', _⟩ := haug.2.1
      rw [hcv'] at hcw'; cases hcw'; exact hu₀
    · rcases haug.2.2 w hwv with heq | ⟨a, _, _, _, hcw'', _, ha, _, _, _⟩
      · rw [heq] at hcw'; exact hinv.2.1 w u hcw'
      · rw [hcw''] at hcw'; cases hcw'; exact ha
  · intro u₁ u₂ hpos hpath
    rw [hload_nat u₁, hload_nat u₂]
    rcases hpath_dich u₁ u₂ hpath with hold | ⟨h1u, h2r⟩
    · by_cases h1 : u₁ = uStar
      · subst h1
        have h2r : (reach u₂).isSome = true := by
          obtain ⟨u₀, hu₀, hr0⟩ := (hreach_iff uStar).mp hpick.1
          exact (hreach_iff u₂).mpr ⟨u₀, hu₀, hr0.trans hold⟩
        have hmin := huStar_min u₂ h2r
        split_ifs <;> omega
      · have hpos0 : 0 < partialBinCount cur u₁ := by
          rw [hcnt_nat u₁] at hpos; simp [h1] at hpos; omega
        have hno := hinv.2.2 u₁ u₂ hpos0 hold
        simp only [h1, ↓reduceIte, add_zero]
        split_ifs <;> omega
    · have hmin := huStar_min u₂ h2r
      by_cases h1 : u₁ = uStar
      · subst h1; split_ifs <;> omega
      · have hpos0 : 0 < partialBinCount cur u₁ := by
          rw [hcnt_nat u₁] at hpos; simp [h1] at hpos; omega
        have hno := hinv.2.2 u₁ uStar hpos0 h1u
        simp only [h1, ↓reduceIte, add_zero]
        split_ifs <;> omega

private theorem sbaInsertLoop_preserves_inv {U L : Type*} [Fintype U] [Fintype L]
    [DecidableEq U] [LinearOrder L] {inst : SBAInstance U L} :
    ∀ (rem assigned : List U) (cur : U → Option L),
      rem.Nodup → (∀ v ∈ rem, v ∉ assigned) → PartialInv inst assigned cur →
      PartialInv inst (rem.reverse ++ assigned) (sbaInsertLoop inst rem assigned cur).val
  | [], assigned, cur, _, _, hinv => by simpa [sbaInsertLoop] using hinv
  | v :: vs, assigned, cur, hnd, hdisj, hinv => by
    obtain ⟨hv_not_vs, hvs_nd⟩ := List.nodup_cons.mp hnd
    have hv_not_ass : v ∉ assigned := hdisj v List.mem_cons_self
    have hinv1 := sbaInsertOne_preserves_inv hv_not_ass hinv
    have hdisj1 : ∀ w ∈ vs, w ∉ v :: assigned := by
      intro w hw hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hv_not_vs hw
      · exact hdisj w (List.mem_cons_of_mem v hw) hmem'
    have ih := sbaInsertLoop_preserves_inv vs (v :: assigned)
      (sbaInsertOne inst v assigned cur).val hvs_nd hdisj1 hinv1
    have hval_eq : (sbaInsertLoop inst (v :: vs) assigned cur).val =
        (sbaInsertLoop inst vs (v :: assigned) (sbaInsertOne inst v assigned cur).val).val := rfl
    rw [hval_eq]
    simpa [List.reverse_cons, List.append_assoc] using ih

/-- **Validity of `solveSBA`**: the returned assignment places every item in an allowed bin. -/
theorem solveSBA_valid {U L : Type*} [Fintype U] [Fintype L] [LinearOrder U] [LinearOrder L]
    (inst : SBAInstance U L) :
    IsValidSBAAssign inst (solveSBA inst).val := by
  let items := (Finset.univ : Finset U).sort (· ≤ ·)
  have hinv0 : PartialInv inst [] (fun _ : U ↦ (none : Option L)) :=
    ⟨fun _ ↦ by simp, (fun _ _ h ↦ by cases h), (fun u₁ _ hpos _ ↦ by
      simp [partialBinCount] at hpos)⟩
  have hinv := sbaInsertLoop_preserves_inv items [] (fun _ ↦ none)
    (Finset.sort_nodup _ _) (fun _ _ h ↦ by cases h) hinv0
  set cur := (sbaInsertLoop inst items [] (fun _ ↦ none)).val
  intro v
  have hv_mem : v ∈ items.reverse ++ [] := by
    simp [items, Finset.mem_sort]
  have hsome : (cur v).isSome = true := (hinv.1 v).mp hv_mem
  have hval_eq : (solveSBA inst).val v =
      match cur v with | some u => u | none => (inst.allowed v).min' (inst.allowed_nonempty v) :=
    rfl
  rw [hval_eq]
  cases h : cur v with
  | none => simp [h] at hsome
  | some u => exact hinv.2.1 v u h

/-- **Global optimality of `solveSBA`** (`main.tex:774-775`, `890-914`): `solveSBA inst` computes an
exact minimum-square-sum assignment for `inst`. -/
theorem solveSBA_optimal {U L : Type*} [Fintype U] [Fintype L] [LinearOrder U] [LinearOrder L]
    (inst : SBAInstance U L) :
    IsOptimalSBA inst (solveSBA inst).val := by
  let items := (Finset.univ : Finset U).sort (· ≤ ·)
  have hinv0 : PartialInv inst [] (fun _ : U ↦ (none : Option L)) :=
    ⟨fun _ ↦ by simp, (fun _ _ h ↦ by cases h), (fun u₁ _ hpos _ ↦ by
      simp [partialBinCount] at hpos)⟩
  have hinv := sbaInsertLoop_preserves_inv items [] (fun _ ↦ none)
    (Finset.sort_nodup _ _) (fun _ _ h ↦ by cases h) hinv0
  set cur := (sbaInsertLoop inst items [] (fun _ ↦ none)).val
  have hcur_eq : cur = fun v ↦ some ((solveSBA inst).val v) := by
    funext v
    have hv_mem : v ∈ items.reverse ++ [] := by simp [items, Finset.mem_sort]
    have hsome : (cur v).isSome = true := (hinv.1 v).mp hv_mem
    have hval_eq : (solveSBA inst).val v =
        match cur v with | some u => u | none => (inst.allowed v).min' (inst.allowed_nonempty v) :=
      rfl
    rw [hval_eq]
    cases h : cur v with
    | none => simp [h] at hsome
    | some u => rfl
  have hno : NoImprovingExchangePath inst (fun v ↦ some ((solveSBA inst).val v)) := by
    rw [← hcur_eq]; exact hinv.2.2
  exact isOptimalSBA_of_noImprovingExchangePath inst (solveSBA inst).val (solveSBA_valid inst) hno

end SolveSBA

end Papers.arxiv_2112_10973

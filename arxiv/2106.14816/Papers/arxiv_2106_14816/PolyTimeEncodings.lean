module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Kurt Mehlhorn, Golnoosh Shahkarami, Quentin Vermande, "Nash Social Welfare for 2-value
   Instances", arXiv:2106.14816, https://arxiv.org/abs/2106.14816. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2106_14816.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Turing-Machine Encodings and List-Allocation Primitives

Shared multi-tape Turing-machine encodings (`IntegralInstance`, `encIntegralInstance`,
`BinaryInstance`, `encAlloc`, `encBFSTable`), decoding maps to `AdditiveValuation n m ℤ` and
`BundleAllocation n m`, and polynomial-time list update / degree-counting primitives used by
`PolyTimeBinary`, `PolyTime`, and `Approximation`.
-/

public section

namespace Papers.arxiv_2106_14816

open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM

/-! ### Encodings and Semantic Bridge -/

section Encodings

/-- Encoded input for an integral 2-value NSW instance: `(n, m, p, heavy)` where `n` is the number
of agents, `m` is the number of goods, `p` is the integer heavy valuation, and `heavy` is an
`n × m` Boolean matrix (`heavy[i][g] = true` iff agent `i` values good `g` heavily at `p`). -/
abbrev IntegralInstance := ℕ × ℕ × ℕ × List (List Bool)

/-- Multi-tape Turing-machine encoding for Boolean incidence matrices (`List (List Bool)`). -/
abbrev encHeavyMatrix : List (List Bool) ↪ List Bool :=
  encList (encList encBool)

/-- Multi-tape Turing-machine encoding for `IntegralInstance`: `n` and `m` in unary (since the
explicit valuation matrix has size `Θ(n m)`), `p` in binary (`encNat`), and `heavy` as a framed
list of framed Boolean lists. -/
abbrev encIntegralInstance : IntegralInstance ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encNat encHeavyMatrix))

/-- Multi-tape Turing-machine encoding for good-to-agent assignments (`List (Option ℕ)`). -/
abbrev encAlloc : List (Option ℕ) ↪ List Bool :=
  encList (encOption encUnary)

/-- Multi-tape Turing-machine encoding for Phase 1 inputs `(n, m, heavy)`. -/
abbrev BinaryInstance := ℕ × ℕ × List (List Bool)

/-- Multi-tape Turing-machine encoding for `BinaryInstance`. -/
abbrev encBinaryInstance : BinaryInstance ↪ List Bool :=
  encPair encUnary (encPair encUnary encHeavyMatrix)

/-- Encoding for one entry `Option (dist, predAgent, predGood)` of the BFS table. -/
abbrev encBFSEntry : Option (ℕ × ℕ × ℕ) ↪ List Bool :=
  encOption (encPair encUnary (encPair encUnary encUnary))

/-- Encoding for the BFS parent/distance table `List (Option (ℕ × ℕ × ℕ))`. -/
abbrev encBFSTable : List (Option (ℕ × ℕ × ℕ)) ↪ List Bool :=
  encList encBFSEntry

/-- Any predecessor agent index recorded in a BFS table is bounded by the encoded table length. -/
theorem length_le_encBFSTable_of_mem {tbl : List (Option (ℕ × ℕ × ℕ))} {d u g : ℕ}
    (hmem : some (d, u, g) ∈ tbl) : u ≤ (encBFSTable tbl).length := by
  have h1 := SizedListEncoding.length_elem_le (encA := encBFSEntry) (encL := encBFSTable)
    tbl _ hmem
  simp only [encBFSEntry, encOption_some, List.length_cons, length_encPair,
    encUnary_apply, List.length_replicate] at h1
  omega

/-- Well-formedness predicate on an `IntegralInstance`: at least one agent, `1 ≤ p`, and `heavy` is
an `n × m` matrix. -/
def WellFormedIntegralInstance (inst : IntegralInstance) : Prop :=
  let (n, m, p, heavy) := inst
  0 < n ∧ 1 ≤ p ∧ heavy.length = n ∧ ∀ row ∈ heavy, row.length = m

theorem wellFormedIntegralInstance_iff (n m p : ℕ) (heavy : List (List Bool)) :
    WellFormedIntegralInstance (n, m, p, heavy) ↔
      0 < n ∧ 1 ≤ p ∧ heavy.length = n ∧ ∀ row ∈ heavy, row.length = m := by
  rfl

/-- Boolean entry lookup in a heavy incidence matrix. -/
def heavyEdge (heavy : List (List Bool)) (i g : ℕ) : Bool :=
  (heavy.getD i []).getD g false

theorem heavyEdge_eq (heavy : List (List Bool)) (i g : ℕ) :
    heavyEdge heavy i g = (heavy.getD i []).getD g false := by
  rfl

/-- Decode `(n, m, p, heavy)` into an `AdditiveValuation n m ℤ` with values in `{1, (p : ℤ)}`. -/
def decodeIntegralValuation (n m p : ℕ) (heavy : List (List Bool)) : AdditiveValuation n m ℤ where
  weight i g := if heavyEdge heavy i.1 g.1 then (p : ℤ) else 1
  weight_nonneg i g := by split_ifs <;> omega

theorem decodeIntegralValuation_weight (n m p : ℕ) (heavy : List (List Bool))
    (i : Fin n) (g : Fin m) :
    (decodeIntegralValuation n m p heavy).weight i g =
      if heavyEdge heavy i.1 g.1 then (p : ℤ) else 1 := by
  rfl

theorem decodeIntegralValuation_isTwoValue (n m p : ℕ) (heavy : List (List Bool)) :
    IsTwoValueValuation (decodeIntegralValuation n m p heavy) (p : ℤ) := by
  rw [isTwoValueValuation_iff]
  intro i g
  rw [decodeIntegralValuation_weight]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Decode a good-to-agent assignment list `assign : List (Option ℕ)` into a
`BundleAllocation n m`, placing good `g` in agent `i`'s bundle iff
`assign.getD g.1 none = some i.1`. -/
def decodeAlloc (n m : ℕ) (assign : List (Option ℕ)) : BundleAllocation n m where
  bundle i := Finset.univ.filter fun g : Fin m => assign.getD g.1 none = some i.1
  pairwiseDisjoint i j hij := by
    refine Finset.disjoint_left.2 fun g hi hj => hij ?_
    have h1 := (Finset.mem_filter.1 hi).2
    have h2 := (Finset.mem_filter.1 hj).2
    exact Fin.ext (Option.some.inj (h1.symm.trans h2))

theorem mem_decodeAlloc_bundle {n m : ℕ} {assign : List (Option ℕ)} {i : Fin n} {g : Fin m} :
    g ∈ (decodeAlloc n m assign).bundle i ↔ assign.getD g.1 none = some i.1 := by
  change g ∈ Finset.univ.filter (fun g : Fin m => assign.getD g.1 none = some i.1) ↔ _
  simp

theorem mem_decodeAlloc_allocatedGoods {n m : ℕ} {assign : List (Option ℕ)} {g : Fin m} :
    g ∈ (decodeAlloc n m assign).allocatedGoods ↔
      ∃ i : Fin n, assign.getD g.1 none = some i.1 := by
  simp only [BundleAllocation.mem_allocatedGoods, mem_decodeAlloc_bundle]

/-- Boundedness invariant on assignment lists: exact length `m` and every assigned agent `< n`. -/
structure ValidAssign (n m : ℕ) (assign : List (Option ℕ)) : Prop where
  length_eq : assign.length = m
  mem_lt : ∀ e ∈ assign, ∀ i : ℕ, e = some i → i < n

theorem validAssign_getD_lt {n m : ℕ} {assign : List (Option ℕ)} (hv : ValidAssign n m assign)
    {g i : ℕ} (hg : assign.getD g none = some i) : g < m ∧ i < n := by
  by_cases hlt : g < assign.length
  · rw [List.getD_eq_getElem _ _ hlt] at hg
    exact ⟨hv.1 ▸ hlt, hv.2 _ (List.getElem_mem hlt) i hg⟩
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at hg
    exact absurd hg (by simp)

theorem decodeAlloc_isComplete_iff {n m : ℕ} {assign : List (Option ℕ)}
    (hv : ValidAssign n m assign) :
    (decodeAlloc n m assign).IsComplete ↔ ∀ g < m, (assign.getD g none).isSome = true := by
  constructor
  · intro hcomp g hg
    obtain ⟨i, hi⟩ := hcomp ⟨g, hg⟩
    rw [mem_decodeAlloc_bundle.1 hi]
    rfl
  · intro hall g
    have hs := hall g.1 g.2
    cases hval : assign.getD g.1 none with
    | none => rw [hval] at hs; simp at hs
    | some i =>
      have hi := (validAssign_getD_lt hv hval).2
      exact ⟨⟨i, hi⟩, mem_decodeAlloc_bundle.2 hval⟩

/-- Polynomial-time index update on lists (`xs.set idx v` via `take`/`drop`). -/
def listSet {α : Type} (xs : List α) (idx : ℕ) (v : α) : List α :=
  if idx < xs.length then xs.take idx ++ [v] ++ xs.drop (idx + 1) else xs

theorem listSet_length {α : Type} (xs : List α) (idx : ℕ) (v : α) :
    (listSet xs idx v).length = xs.length := by
  unfold listSet
  split_ifs with h
  · simp [List.length_take, List.length_drop]; omega
  · rfl

theorem listSet_getElem {α : Type} (xs : List α) (idx : ℕ) (v : α) (j : ℕ)
    (hj : j < (listSet xs idx v).length) :
    (listSet xs idx v)[j]'hj =
      if j = idx then v else xs[j]'(listSet_length xs idx v ▸ hj) := by
  have hj' : j < xs.length := listSet_length xs idx v ▸ hj
  by_cases hlt : idx < xs.length
  · have hEq : listSet xs idx v = xs.take idx ++ [v] ++ xs.drop (idx + 1) := by
      simp [listSet, hlt]
    have hidx : (xs.take idx).length = idx := by simp [List.length_take, Nat.min_eq_left hlt.le]
    have hj1 : j < (xs.take idx ++ [v] ++ xs.drop (idx + 1)).length := hEq ▸ hj
    have hlhs : (listSet xs idx v)[j]'hj =
        (xs.take idx ++ [v] ++ xs.drop (idx + 1))[j]'hj1 := by
      simp [hEq]
    rw [hlhs]
    by_cases hji : j = idx
    · subst j
      rw [ite_eq_left rfl, List.getElem_append_left (by simp [hidx]),
        List.getElem_append_right (by rw [hidx])]
      simp [hidx]
    · rw [ite_eq_right hji]
      by_cases hltj : j < idx
      · rw [List.getElem_append_left (by simp [hidx]; omega),
          List.getElem_append_left (by rw [hidx]; exact hltj), List.getElem_take]
      · have hgt : idx < j := by omega
        rw [List.getElem_append_right (by simp [hidx]; omega), List.getElem_drop]
        congr 1; simp [hidx]; omega
  · have hEq : listSet xs idx v = xs := by simp [listSet, hlt]
    have hne : j ≠ idx := by omega
    simp [hEq, hne]

theorem listSet_getD_eq {α : Type} (xs : List α) (idx : ℕ) (v d : α) (h : idx < xs.length) :
    (listSet xs idx v).getD idx d = v := by
  have h' : idx < (listSet xs idx v).length := by rw [listSet_length]; exact h
  rw [List.getD_eq_getElem _ _ h', listSet_getElem]
  simp

theorem listSet_getD_ne {α : Type} (xs : List α) (idx j : ℕ) (v d : α) (hne : j ≠ idx) :
    (listSet xs idx v).getD j d = xs.getD j d := by
  by_cases hj : j < xs.length
  · have hj' : j < (listSet xs idx v).length := by rw [listSet_length]; exact hj
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj, listSet_getElem]
    simp [hne]
  · have hj' : (listSet xs idx v).length ≤ j := by rw [listSet_length]; omega
    rw [List.getD_eq_default _ _ hj', List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]

theorem mem_listSet {α : Type} {xs : List α} {idx : ℕ} {v x : α} (hx : x ∈ listSet xs idx v) :
    x = v ∨ x ∈ xs := by
  unfold listSet at hx
  split_ifs at hx with h
  · simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (h1 | rfl) | h2
    · exact Or.inr (List.mem_of_mem_take h1)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_of_mem_drop h2)
  · exact Or.inr hx

theorem validAssign_listSet {n m : ℕ} {assign : List (Option ℕ)} (hv : ValidAssign n m assign)
    {g u : ℕ} (hu : u < n) : ValidAssign n m (listSet assign g (some u)) := by
  refine ⟨by rw [listSet_length, hv.1], fun e he i hi => ?_⟩
  rcases mem_listSet he with rfl | hmem
  · exact Option.some.inj hi ▸ hu
  · exact hv.2 e hmem i hi

theorem decodeAlloc_listSet_of_mem {n m : ℕ} {assign : List (Option ℕ)}
    (hv : ValidAssign n m assign) {g : Fin m} {v u : Fin n}
    (hg : assign.getD g.1 none = some v.1) :
    decodeAlloc n m (listSet assign g.1 (some u.1)) =
      (decodeAlloc n m assign).transferGood v u g (mem_decodeAlloc_bundle.2 hg) := by
  have hglt : g.1 < assign.length := hv.1 ▸ g.2
  ext i x
  by_cases hiu : i = u
  · subst i
    rw [mem_decodeAlloc_bundle, BundleAllocation.transferGood_bundle_target, Finset.mem_insert,
      mem_decodeAlloc_bundle]
    by_cases hxg : x = g
    · subst x
      rw [listSet_getD_eq assign g.1 (some u.1) none hglt]
      simp
    · rw [listSet_getD_ne assign g.1 x.1 (some u.1) none (fun h => hxg (Fin.ext h))]
      simp [hxg]
  · by_cases hiv : i = v
    · subst i
      rw [mem_decodeAlloc_bundle,
        BundleAllocation.transferGood_bundle_source _ g (mem_decodeAlloc_bundle.2 hg) hiu,
        Finset.mem_sdiff, Finset.mem_singleton, mem_decodeAlloc_bundle]
      by_cases hxg : x = g
      · subst x
        rw [listSet_getD_eq assign g.1 (some u.1) none hglt]
        have huv : u.1 ≠ v.1 := fun h => hiu (Fin.ext h).symm
        simp [huv]
      · rw [listSet_getD_ne assign g.1 x.1 (some u.1) none (fun h => hxg (Fin.ext h))]
        simp [hxg]
    · rw [mem_decodeAlloc_bundle,
        BundleAllocation.transferGood_bundle_other _ g (mem_decodeAlloc_bundle.2 hg) hiu hiv,
        mem_decodeAlloc_bundle]
      by_cases hxg : x = g
      · subst x
        rw [listSet_getD_eq assign g.1 (some u.1) none hglt, hg]
        have hui : u.1 ≠ i.1 := fun h => hiu (Fin.ext h).symm
        have hvi : v.1 ≠ i.1 := fun h => hiv (Fin.ext h).symm
        simp [hui, hvi]
      · rw [listSet_getD_ne assign g.1 x.1 (some u.1) none (fun h => hxg (Fin.ext h))]

theorem decodeAlloc_listSet_of_none {n m : ℕ} {assign : List (Option ℕ)}
    (hv : ValidAssign n m assign) {g : Fin m} {u : Fin n}
    (hg : assign.getD g.1 none = none) :
    decodeAlloc n m (listSet assign g.1 (some u.1)) =
      (decodeAlloc n m assign).giveGood u g
        (by
          rw [mem_decodeAlloc_allocatedGoods]
          rintro ⟨i, hi⟩
          rw [hg] at hi
          simp at hi) := by
  have hglt : g.1 < assign.length := hv.1 ▸ g.2
  have hgn : g ∉ (decodeAlloc n m assign).allocatedGoods := by
    rw [mem_decodeAlloc_allocatedGoods]
    rintro ⟨i, hi⟩
    rw [hg] at hi
    simp at hi
  ext i x
  by_cases hiu : i = u
  · subst i
    rw [mem_decodeAlloc_bundle, BundleAllocation.giveGood_bundle_self, Finset.mem_insert,
      mem_decodeAlloc_bundle]
    by_cases hxg : x = g
    · subst x; rw [listSet_getD_eq assign g.1 (some u.1) none hglt]; simp
    · rw [listSet_getD_ne assign g.1 x.1 (some u.1) none (fun h => hxg (Fin.ext h))]; simp [hxg]
  · rw [mem_decodeAlloc_bundle,
      BundleAllocation.giveGood_bundle_of_ne _ g hgn hiu, mem_decodeAlloc_bundle]
    by_cases hxg : x = g
    · subst x
      rw [listSet_getD_eq assign g.1 (some u.1) none hglt, hg]
      have hui : u.1 ≠ i.1 := fun h => hiu (Fin.ext h).symm
      simp [hui]
    · rw [listSet_getD_ne assign g.1 x.1 (some u.1) none (fun h => hxg (Fin.ext h))]

theorem length_encAlloc_le {assign : List (Option ℕ)} {m B : ℕ}
    (hlen : assign.length ≤ m) (hbd : ∀ e ∈ assign, ∀ i : ℕ, e = some i → i ≤ B) :
    (encAlloc assign).length ≤ m * (2 * (B + 1) + 1) := by
  have helem : ∀ e ∈ assign, (encOption encUnary e).length ≤ B + 1 := by
    intro e he
    cases e with
    | none => simp [encOption_none]
    | some i =>
      have hi := hbd _ he i rfl
      simp only [encOption_some, List.length_cons, encUnary_apply, List.length_replicate]
      omega
  exact (length_encList_le (encOption encUnary) assign helem).trans
    (Nat.mul_le_mul_right _ hlen)

theorem length_encBFSTable_le {tbl : List (Option (ℕ × ℕ × ℕ))} {n B : ℕ}
    (hlen : tbl.length ≤ n)
    (hbd : ∀ e ∈ tbl, ∀ d u g : ℕ, e = some (d, u, g) → d ≤ B ∧ u ≤ B ∧ g ≤ B) :
    (encBFSTable tbl).length ≤ n * (2 * (5 * B + 3) + 1) := by
  have helem : ∀ e ∈ tbl, (encBFSEntry e).length ≤ 5 * B + 3 := by
    intro e he
    cases e with
    | none => simp [encBFSEntry, encOption_none]
    | some x =>
      rcases x with ⟨d, u, g⟩
      obtain ⟨hd, hu, hg⟩ := hbd _ he d u g rfl
      simp only [encBFSEntry, encOption_some, List.length_cons, length_encPair,
        encUnary_apply, List.length_replicate]
      omega
  exact (length_encList_le encBFSEntry tbl helem).trans (Nat.mul_le_mul_right _ hlen)

theorem listSet_polyTime {α γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {xs : γ → List α} {idx : γ → ℕ} {v : γ → α}
    (hxs : ComputableInPolyTime xs encIn (encList encA))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hv : ComputableInPolyTime v encIn encA) :
    ComputableInPolyTime (fun x => listSet (xs x) (idx x) (v x)) encIn (encList encA) := by
  unfold listSet
  refine ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.unary_lt' hidx
      ((ComputableInPolyTime.length_list encA).comp hxs)) ?_ hxs
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listTakeWithInput hxs hidx)
      (ComputableInPolyTime.cons' hv (ComputableInPolyTime.const [])))
    (ComputableInPolyTime.listDropWithInput hxs
      (ComputableInPolyTime.unary_add' hidx (ComputableInPolyTime.const 1)))

theorem heavyEdge_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {heavy : γ → List (List Bool)} {i g : γ → ℕ}
    (hH : ComputableInPolyTime heavy encIn encHeavyMatrix)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => heavyEdge (heavy x) (i x) (g x)) encIn encBool := by
  unfold heavyEdge
  exact ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hH hi []) hg false

/-- Number of goods assigned to agent `i` in assignment list `assign`. -/
def assignDegList (assign : List (Option ℕ)) (i : ℕ) : ℕ :=
  assign.countP fun e => e == some i

theorem assignDegList_polyTime {γ : Type} {encIn : γ ↪ List Bool}
    {assign : γ → List (Option ℕ)} {i : γ → ℕ}
    (ha : ComputableInPolyTime assign encIn encAlloc)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => assignDegList (assign x) (i x)) encIn encUnary := by
  unfold assignDegList
  refine ComputableInPolyTime.countPWithInput ha ?_
  have h1 : ComputableInPolyTime (fun p : γ × Option ℕ => p.2)
      (encPair encIn (encOption encUnary)) (encOption encUnary) :=
    ComputableInPolyTime.snd _ _
  have h2 : ComputableInPolyTime (fun p : γ × Option ℕ => some (i p.1))
      (encPair encIn (encOption encUnary)) (encOption encUnary) :=
    (ComputableInPolyTime.optionSome encUnary).comp (hi.comp (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.beq h1 h2

theorem assignDegList_eq_card_bundle {n m : ℕ} {assign : List (Option ℕ)}
    (hlen : assign.length = m) (i : Fin n) :
    assignDegList assign i.1 = ((decodeAlloc n m assign).bundle i).card := by
  unfold assignDegList
  have h1 : ((decodeAlloc n m assign).bundle i).card =
      (List.finRange m).countP fun g : Fin m => assign.getD g.1 none == some i.1 := by
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1; ext g; simp [mem_decodeAlloc_bundle]
  rw [h1]
  have hmap : assign = (List.finRange m).map fun g : Fin m => assign.getD g.1 none := by
    apply List.ext_getElem (by simp [hlen])
    intro k hk1 hk2
    simp only [List.getElem_map, List.getElem_finRange]
    exact (List.getD_eq_getElem assign none hk1).symm
  conv_lhs => rw [hmap]
  rw [List.countP_map]
  rfl

theorem assignDegList_listSet_transfer {assign : List (Option ℕ)} {g v u : ℕ}
    (hg : g < assign.length) (hcur : assign.getD g none = some v) (hvu : v ≠ u) :
    assignDegList (listSet assign g (some u)) u = assignDegList assign u + 1 ∧
      assignDegList (listSet assign g (some u)) v + 1 = assignDegList assign v ∧
      ∀ w : ℕ, w ≠ u → w ≠ v →
        assignDegList (listSet assign g (some u)) w = assignDegList assign w := by
  have hcount : ∀ w : ℕ,
      assignDegList (listSet assign g (some u)) w =
        (List.range assign.length).countP
          fun k => (listSet assign g (some u)).getD k none == some w := by
    intro w
    unfold assignDegList
    have hmap : listSet assign g (some u) =
        (List.range assign.length).map fun k => (listSet assign g (some u)).getD k none := by
      apply List.ext_getElem (by simp [listSet_length])
      intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range]
      exact (List.getD_eq_getElem _ none hk1).symm
    conv_lhs => rw [hmap]
    rw [List.countP_map]; rfl
  have hcount0 : ∀ w : ℕ,
      assignDegList assign w =
        (List.range assign.length).countP fun k => assign.getD k none == some w := by
    intro w
    unfold assignDegList
    have hmap : assign = (List.range assign.length).map fun k => assign.getD k none := by
      apply List.ext_getElem (by simp)
      intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range]
      exact (List.getD_eq_getElem _ none hk1).symm
    conv_lhs => rw [hmap]
    rw [List.countP_map]; rfl
  have hsplit (f : ℕ → Bool) :
      (List.range assign.length).countP f =
        (List.range g).countP f + (f g).toNat +
          ((List.range assign.length).drop (g + 1)).countP f := by
    have hr : List.range assign.length =
        List.range g ++ [g] ++ (List.range assign.length).drop (g + 1) := by
      have h1 := (List.take_append_drop g (List.range assign.length)).symm
      rw [List.take_range, Nat.min_eq_left hg.le] at h1
      have h2 : (List.range assign.length).drop g =
          g :: (List.range assign.length).drop (g + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hg]), List.getElem_range]
      rw [h2] at h1
      simpa [List.append_assoc] using h1
    conv_lhs => rw [hr]
    simp only [List.countP_append, List.countP_cons, List.countP_nil]
    cases f g <;> simp
  have hpref (w : ℕ) :
      (List.range g).countP (fun k => (listSet assign g (some u)).getD k none == some w) =
        (List.range g).countP (fun k => assign.getD k none == some w) := by
    refine List.countP_congr fun k hk => ?_
    rw [List.mem_range] at hk
    rw [listSet_getD_ne assign g k (some u) none (by omega)]
  have hsuff (w : ℕ) :
      ((List.range assign.length).drop (g + 1)).countP
          (fun k => (listSet assign g (some u)).getD k none == some w) =
        ((List.range assign.length).drop (g + 1)).countP
          (fun k => assign.getD k none == some w) := by
    refine List.countP_congr fun k hk => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hk
    simp only [List.getElem_drop, List.getElem_range]
    rw [listSet_getD_ne assign g (g + 1 + j) (some u) none (by omega)]
  refine ⟨?_, ?_, fun w hwu hwv => ?_⟩
  · rw [hcount, hcount0, hsplit, hsplit, hpref, hsuff, listSet_getD_eq assign g (some u) none hg,
      hcur]
    have hneq : (some v == some u) = false := by simp [hvu]
    simp [hneq]; omega
  · rw [hcount, hcount0, hsplit, hsplit, hpref, hsuff, listSet_getD_eq assign g (some u) none hg,
      hcur]
    have hneq : (some u == some v) = false := by simp [hvu.symm]
    simp [hneq]; omega
  · rw [hcount, hcount0, hsplit, hsplit, hpref, hsuff, listSet_getD_eq assign g (some u) none hg,
      hcur]
    have h1 : (some u == some w) = false := by simp [hwu.symm]
    have h2 : (some v == some w) = false := by simp [hwv.symm]
    simp [h1, h2]

end Encodings

end Papers.arxiv_2106_14816

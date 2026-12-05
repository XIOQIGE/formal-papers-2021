module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Gharib, Fatemeh Afghah, "How UAVs'
   Highly Dynamic 3D Movement Improves Network Security?", arXiv:2105.02608,
   https://arxiv.org/abs/2105.02608. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel

/-!
# Key Storage and Update Strategies for Limited-Capacity UAV Nodes

This module formalizes the three limited-storage key management strategies proposed in Section 3.3
(`main.tex:184-190`) and evaluated in Section 4.3 (`main.tex:274-277`) of `arXiv:2105.02608`:

* **Strategy 1 (`strategy1Update`)**: purge expired keys; store newly met keys until capacity `k`
  is full, then replace a stored key with the closest expiration time (lowest remaining lifetime).
* **Strategy 2 (`strategy2Update`)**: purge expired keys; store newly met keys only when unused
  capacity or an expired slot exists; never evict unexpired keys.
* **Strategy 3 (`strategy3Update`)**: hybrid partitioning of capacity `k = k₁ + k₂` into a
  dynamic Strategy-1 compartment of size `k₁` and a static Strategy-2 compartment of size `k₂`.

## Main results

* Capacity preservation (`strategy1Update_card_le`, `strategy2Update_card_le`,
  `strategy3Update_totalCard_le`) and expiration-cleanliness (`strategy1Update_noExpired`,
  `strategy2Update_noExpired`, `strategy3Update_noExpired`).
* Freshness optimality of Strategy 1 (`strategy1_eviction_maximizes_totalExpiry`,
  `strategy1_eviction_strictly_increases_totalExpiry`): among all single-eviction replacements on a
  full table, evicting a closest-expiry entry maximizes total stored expiration time.
* Non-eviction retention of Strategy 2 (`strategy2Update_retains_unexpired`).
* Hybrid interpolation theorems for Strategy 3 (`strategy3Update_eq_strategy1_of_k2_zero`,
  `strategy3Update_eq_strategy2_of_k1_zero`, `strategy3Update_retains_static_unexpired`).
* Concrete witness with `k = 10`, `k₁ = k₂ = 5`, expiration `100` (`keyStorage_witness_k10`,
  matching `main.tex:276`).
-/

public section

namespace Papers.arxiv_2105_02608

/-- A node's finite public-key table mapping peer identities `V` to optional key expiration times
in `T`, tracked together with its finite active peer set `support`. -/
@[ext]
structure KeyTable (V T : Type*) where
  /-- Expiration time stored for peer `v`, or `none` if no key for `v` is currently stored. -/
  expiry : V → Option T
  /-- Finite set of peers for which a key is currently stored. -/
  support : Finset V
  /-- Exact support invariant: `v ∈ support ↔ (expiry v).isSome`. -/
  mem_support_iff : ∀ v, v ∈ support ↔ (expiry v).isSome

namespace KeyTable

/-- Two key tables with the same expiration map are equal. -/
theorem ext_expiry {V T : Type*} {t₁ t₂ : KeyTable V T} (h : ∀ v, t₁.expiry v = t₂.expiry v) :
    t₁ = t₂ := by
  apply KeyTable.ext
  · funext v; exact h v
  · ext v
    rw [t₁.mem_support_iff, t₂.mem_support_iff, h v]

/-- The empty key table holding no peer keys. -/
def empty {V T : Type*} : KeyTable V T where
  expiry := fun _ ↦ none
  support := ∅
  mem_support_iff := fun _ ↦ by simp

/-- Number of peer keys currently stored in the table. -/
@[expose]
def card {V T : Type*} (tab : KeyTable V T) : ℕ :=
  tab.support.card

@[simp]
theorem card_empty {V T : Type*} : (empty (V := V) (T := T)).card = 0 := by
  simp [card, empty]

/-- Predicate that `tab` holds an unexpired key for peer `v` at current time `now`. -/
@[expose]
def HasValidKey {V T : Type*} [LT T] (tab : KeyTable V T) (v : V) (now : T) : Prop :=
  ∃ exp, tab.expiry v = some exp ∧ now < exp

/-- Predicate that every key stored in `tab` is unexpired at current time `now`. -/
@[expose]
def NoExpired {V T : Type*} [LT T] (tab : KeyTable V T) (now : T) : Prop :=
  ∀ v exp, tab.expiry v = some exp → now < exp

/-- Predicate that `w` is a stored peer whose key has the earliest expiration time (lowest
remaining key lifetime) in `tab` (`main.tex:187`). -/
@[expose]
def IsMinExpiry {V T : Type*} [LE T] (tab : KeyTable V T) (w : V) : Prop :=
  ∃ e_w, tab.expiry w = some e_w ∧ ∀ u e_u, tab.expiry u = some e_u → e_w ≤ e_u

/-- Sum of expiration times of all stored keys in `tab`. -/
def totalExpiry {V T : Type*} [AddCommMonoid T] (tab : KeyTable V T) : T :=
  ∑ v ∈ tab.support, (tab.expiry v).getD 0

/-- Remove all keys expired on or before time `now` (`exp ≤ now`). -/
noncomputable def purgeExpired {V T : Type*} [LinearOrder T] (tab : KeyTable V T) (now : T) :
    KeyTable V T := by
  classical
  exact
    { expiry := fun v ↦
        match tab.expiry v with
        | some e => if now < e then some e else none
        | none => none
      support := tab.support.filter fun v ↦
        match tab.expiry v with
        | some e => now < e
        | none => false
      mem_support_iff := fun v ↦ by
        simp only [Finset.mem_filter, tab.mem_support_iff]
        cases h : tab.expiry v with
        | none => simp
        | some e =>
          by_cases hlt : now < e <;> simp [hlt] }

/-- Insert or refresh peer `v` with expiration time `exp`. -/
def insert {V T : Type*} [DecidableEq V] (tab : KeyTable V T) (v : V) (exp : T) :
    KeyTable V T where
  expiry := fun u ↦ if u = v then some exp else tab.expiry u
  support := Insert.insert v tab.support
  mem_support_iff := fun u ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, tab.mem_support_iff u]

/-- Evict peer `v` from the key table. -/
def erase {V T : Type*} [DecidableEq V] (tab : KeyTable V T) (v : V) : KeyTable V T where
  expiry := fun u ↦ if u = v then none else tab.expiry u
  support := tab.support.erase v
  mem_support_iff := fun u ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, tab.mem_support_iff u]

theorem purgeExpired_support_subset {V T : Type*} [LinearOrder T] (tab : KeyTable V T) (now : T) :
    (tab.purgeExpired now).support ⊆ tab.support := by
  classical
  exact Finset.filter_subset _ _

theorem purgeExpired_card_le {V T : Type*} [LinearOrder T] (tab : KeyTable V T) (now : T) :
    (tab.purgeExpired now).card ≤ tab.card :=
  Finset.card_le_card (tab.purgeExpired_support_subset now)

theorem purgeExpired_noExpired {V T : Type*} [LinearOrder T] (tab : KeyTable V T) (now : T) :
    (tab.purgeExpired now).NoExpired now := by
  classical
  intro v exp hexp
  change (match tab.expiry v with | some e => if now < e then some e else none | none => none) =
      some exp at hexp
  cases h : tab.expiry v with
  | none => simp [h] at hexp
  | some e =>
    rw [h] at hexp
    by_cases hlt : now < e
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at hexp
      rwa [← hexp]
    · simp [hlt] at hexp

theorem purgeExpired_expiry_of_lt {V T : Type*} [LinearOrder T] (tab : KeyTable V T) {now : T}
    {v : V} {e : T} (hv : tab.expiry v = some e) (hlt : now < e) :
    (tab.purgeExpired now).expiry v = some e := by
  classical
  change (match tab.expiry v with | some e' => if now < e' then some e' else none | none => none) =
      some e
  simp [hv, hlt]

theorem purgeExpired_eq_self {V T : Type*} [LinearOrder T] {tab : KeyTable V T} {now : T}
    (h : tab.NoExpired now) : tab.purgeExpired now = tab := by
  apply ext_expiry
  intro v
  classical
  change (match tab.expiry v with | some e => if now < e then some e else none | none => none) =
    tab.expiry v
  cases hv : tab.expiry v with
  | none => rfl
  | some e => simp [h v e hv]

theorem insert_expiry_self {V T : Type*} [DecidableEq V] (tab : KeyTable V T) (v : V) (exp : T) :
    (tab.insert v exp).expiry v = some exp := by
  simp [insert]

theorem insert_expiry_ne {V T : Type*} [DecidableEq V] (tab : KeyTable V T) {u v : V}
    (huv : u ≠ v) (exp : T) : (tab.insert v exp).expiry u = tab.expiry u := by
  simp [insert, huv]

theorem insert_card_of_mem {V T : Type*} [DecidableEq V] (tab : KeyTable V T) {v : V}
    (hv : v ∈ tab.support) (exp : T) : (tab.insert v exp).card = tab.card := by
  simp [card, insert, Finset.insert_eq_of_mem hv]

theorem insert_card_of_notMem {V T : Type*} [DecidableEq V] (tab : KeyTable V T) {v : V}
    (hv : v ∉ tab.support) (exp : T) : (tab.insert v exp).card = tab.card + 1 := by
  simp [card, insert, Finset.card_insert_of_notMem hv]

theorem erase_card_of_mem {V T : Type*} [DecidableEq V] (tab : KeyTable V T) {v : V}
    (hv : v ∈ tab.support) : (tab.erase v).card = tab.card - 1 := by
  simp [card, erase, Finset.card_erase_of_mem hv]

theorem insert_noExpired {V T : Type*} [DecidableEq V] [LT T] {tab : KeyTable V T} {now exp : T}
    (htab : tab.NoExpired now) (hexp : now < exp) (v : V) :
    (tab.insert v exp).NoExpired now := by
  intro u e hu
  by_cases huv : u = v
  · subst huv
    simp only [insert_expiry_self, Option.some.injEq] at hu
    rwa [← hu]
  · rw [insert_expiry_ne tab huv] at hu
    exact htab u e hu

theorem erase_noExpired {V T : Type*} [DecidableEq V] [LT T] {tab : KeyTable V T} {now : T}
    (htab : tab.NoExpired now) (v : V) : (tab.erase v).NoExpired now := by
  intro u e hu
  by_cases huv : u = v
  · subst huv; simp [erase] at hu
  · simp only [erase, huv, ↓reduceIte] at hu
    exact htab u e hu

/-- Every nonempty key table has a stored peer with minimum expiration time (`main.tex:187`). -/
theorem exists_isMinExpiry {V T : Type*} [LinearOrder T] (tab : KeyTable V T)
    (hne : tab.support.Nonempty) : ∃ w, tab.IsMinExpiry w := by
  have hsome : ∀ u ∈ tab.support, ∃ e, tab.expiry u = some e :=
    fun u hu ↦ Option.isSome_iff_exists.mp ((tab.mem_support_iff u).mp hu)
  let f : V → WithTop T := fun u ↦
    match tab.expiry u with
    | some e => (e : WithTop T)
    | none => ⊤
  obtain ⟨w, hw_mem, hw_eq⟩ := Finset.exists_mem_eq_inf' hne f
  obtain ⟨e_w, he_w⟩ := hsome w hw_mem
  refine ⟨w, e_w, he_w, fun u e_u he_u ↦ ?_⟩
  have hu_mem : u ∈ tab.support := (tab.mem_support_iff u).mpr (by simp [he_u])
  have hle : f w ≤ f u := by
    rw [← hw_eq]
    exact Finset.inf'_le f hu_mem
  simp only [f, he_w, he_u] at hle
  exact WithTop.coe_le_coe.mp hle

/-- Canonical minimum-expiry victim choice on a nonempty key table. -/
noncomputable def selectMinExpiry {V T : Type*} [LinearOrder T] (tab : KeyTable V T)
    (hne : tab.support.Nonempty) : V :=
  Classical.choose (tab.exists_isMinExpiry hne)

theorem selectMinExpiry_isMinExpiry {V T : Type*} [LinearOrder T] (tab : KeyTable V T)
    (hne : tab.support.Nonempty) : tab.IsMinExpiry (tab.selectMinExpiry hne) :=
  Classical.choose_spec (tab.exists_isMinExpiry hne)

theorem isMinExpiry_mem_support {V T : Type*} [LE T] {tab : KeyTable V T} {w : V}
    (hw : tab.IsMinExpiry w) : w ∈ tab.support := by
  rcases hw with ⟨e_w, he_w, _⟩
  exact (tab.mem_support_iff w).mpr (by simp [he_w])

theorem totalExpiry_erase_insert {V T : Type*} [DecidableEq V] [AddCommGroup T]
    (tab : KeyTable V T) {u v : V} {e_u : T} (hu : tab.expiry u = some e_u)
    (hv : v ∉ tab.support) (exp : T) :
    ((tab.erase u).insert v exp).totalExpiry = tab.totalExpiry - e_u + exp := by
  have hu_mem : u ∈ tab.support := (tab.mem_support_iff u).mpr (by simp [hu])
  have hv_erase : v ∉ tab.support.erase u := by
    simp only [Finset.mem_erase, not_and]
    exact fun _ ↦ hv
  have h1 : ((tab.erase u).insert v exp).totalExpiry =
      exp + ∑ x ∈ tab.support.erase u, (tab.expiry x).getD 0 := by
    simp only [totalExpiry, insert, erase]
    rw [Finset.sum_insert hv_erase]
    simp only [↓reduceIte, Option.getD_some]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxv : x ≠ v := fun h ↦ hv (h ▸ Finset.mem_of_mem_erase hx)
    have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
    simp [hxv, hxu]
  have h2 : tab.totalExpiry = e_u + ∑ x ∈ tab.support.erase u, (tab.expiry x).getD 0 := by
    simp only [totalExpiry]
    rw [← Finset.add_sum_erase tab.support (fun x ↦ (tab.expiry x).getD 0) hu_mem, hu]
    rfl
  rw [h1, h2]
  abel

end KeyTable

/-! ### Strategy 1: Replace Closest-Expiration Key (`main.tex:187, 276`) -/

/-- **Strategy 1 update (`main.tex:187, 276`)**: purge expired keys; if `v` is already stored,
refresh its expiration; else if space `< k` exists, insert `(v, exp)`; else if `k > 0`, evict a
stored key with minimum expiration time and insert `(v, exp)`. -/
noncomputable def strategy1Update {V T : Type*} [DecidableEq V] [LinearOrder T]
    (k : ℕ) (tab : KeyTable V T) (now : T) (v : V) (exp : T) : KeyTable V T :=
  let p := tab.purgeExpired now
  if hk : k = 0 then
    KeyTable.empty
  else if v ∈ p.support then
    p.insert v exp
  else if hlt : p.card < k then
    p.insert v exp
  else
    have hne : p.support.Nonempty := by
      have hpos : 0 < p.support.card := by
        change 0 < p.card
        omega
      exact Finset.card_pos.mp hpos
    (p.erase (p.selectMinExpiry hne)).insert v exp

/-- Strategy 1 preserves the storage capacity bound `card ≤ k`. -/
theorem strategy1Update_card_le {V T : Type*} [DecidableEq V] [LinearOrder T]
    {k : ℕ} {tab : KeyTable V T} (hcap : tab.card ≤ k) (now : T) (v : V) (exp : T) :
    (strategy1Update k tab now v exp).card ≤ k := by
  simp only [strategy1Update]
  split_ifs with hk hv hlt
  · simp
  · rw [KeyTable.insert_card_of_mem _ hv]
    exact (tab.purgeExpired_card_le now).trans hcap
  · rw [KeyTable.insert_card_of_notMem _ hv]
    omega
  · have hne : (tab.purgeExpired now).support.Nonempty :=
      Finset.card_pos.mp (by change 0 < (tab.purgeExpired now).card; omega)
    let w := (tab.purgeExpired now).selectMinExpiry hne
    have hw_mem : w ∈ (tab.purgeExpired now).support :=
      KeyTable.isMinExpiry_mem_support ((tab.purgeExpired now).selectMinExpiry_isMinExpiry hne)
    have hv_erase : v ∉ ((tab.purgeExpired now).erase w).support := by
      simp only [KeyTable.erase, Finset.mem_erase, not_and]
      exact fun _ ↦ hv
    rw [KeyTable.insert_card_of_notMem _ hv_erase, KeyTable.erase_card_of_mem _ hw_mem]
    have hp_le : (tab.purgeExpired now).card ≤ k := (tab.purgeExpired_card_le now).trans hcap
    have hp_pos : 1 ≤ (tab.purgeExpired now).card := by omega
    omega

/-- Strategy 1 produces a table with no expired keys whenever the newly met key is unexpired
(`now < exp`). -/
theorem strategy1Update_noExpired {V T : Type*} [DecidableEq V] [LinearOrder T]
    (k : ℕ) (tab : KeyTable V T) {now exp : T} (hexp : now < exp) (v : V) :
    (strategy1Update k tab now v exp).NoExpired now := by
  simp only [strategy1Update]
  split_ifs
  · intro u e hu; simp [KeyTable.empty] at hu
  · exact KeyTable.insert_noExpired (tab.purgeExpired_noExpired now) hexp v
  · exact KeyTable.insert_noExpired (tab.purgeExpired_noExpired now) hexp v
  · exact KeyTable.insert_noExpired
      (KeyTable.erase_noExpired (tab.purgeExpired_noExpired now) _) hexp v

/-- Whenever capacity `k > 0` and `now < exp`, Strategy 1 always admits the newly met key
`(v, exp)`. -/
theorem strategy1Update_hasValidKey_self {V T : Type*} [DecidableEq V] [LinearOrder T]
    {k : ℕ} (hk : 0 < k) (tab : KeyTable V T) {now exp : T} (hexp : now < exp) (v : V) :
    (strategy1Update k tab now v exp).HasValidKey v now := by
  simp only [strategy1Update, hk.ne', ↓reduceDIte]
  split_ifs
  · exact ⟨exp, KeyTable.insert_expiry_self _ v exp, hexp⟩
  · exact ⟨exp, KeyTable.insert_expiry_self _ v exp, hexp⟩
  · exact ⟨exp, KeyTable.insert_expiry_self _ v exp, hexp⟩

/-- **Freshness optimality of Strategy 1 (`main.tex:187`)**: on a full table, evicting a
closest-expiration entry `w` maximizes the resulting total expiration time among all possible
single-entry evictions `u`. -/
theorem strategy1_eviction_maximizes_totalExpiry {V T : Type*} [DecidableEq V]
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (tab : KeyTable V T) {w u v : V} {e_u : T}
    (hw : tab.IsMinExpiry w) (hu : tab.expiry u = some e_u)
    (hv : v ∉ tab.support) (exp : T) :
    ((tab.erase u).insert v exp).totalExpiry ≤ ((tab.erase w).insert v exp).totalExpiry := by
  rcases hw with ⟨e_w, he_w, hmin⟩
  rw [tab.totalExpiry_erase_insert hu hv exp, tab.totalExpiry_erase_insert he_w hv exp]
  have hle : e_w ≤ e_u := hmin u e_u hu
  simpa only [add_comm] using add_le_add_right (sub_le_sub_left hle tab.totalExpiry) exp

/-- If the newly arrived key is strictly fresher than the minimum-expiry key `w`, Strategy 1's
eviction strictly increases the total expiration time of the table. -/
theorem strategy1_eviction_strictly_increases_totalExpiry {V T : Type*} [DecidableEq V]
    [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]
    (tab : KeyTable V T) {w v : V} {e_w exp : T}
    (hw : tab.expiry w = some e_w) (hv : v ∉ tab.support) (hlt : e_w < exp) :
    tab.totalExpiry < ((tab.erase w).insert v exp).totalExpiry := by
  rw [tab.totalExpiry_erase_insert hw hv exp]
  have hpos : (0 : T) < exp - e_w := sub_pos.mpr hlt
  have heq : tab.totalExpiry - e_w + exp = tab.totalExpiry + (exp - e_w) := by abel
  rw [heq]
  exact lt_add_of_pos_right tab.totalExpiry hpos

/-! ### Strategy 2: Replace Only Expired Keys (`main.tex:187, 276`) -/

/-- **Strategy 2 update (`main.tex:187, 276`)**: purge expired keys; insert `(v, exp)` iff `v` is
not yet stored and a free (or freshly expired) slot is available; never evict unexpired keys. -/
noncomputable def strategy2Update {V T : Type*} [DecidableEq V] [LinearOrder T]
    (k : ℕ) (tab : KeyTable V T) (now : T) (v : V) (exp : T) : KeyTable V T :=
  let p := tab.purgeExpired now
  if v ∈ p.support then
    p
  else if p.card < k then
    p.insert v exp
  else
    p

/-- Strategy 2 preserves the storage capacity bound `card ≤ k`. -/
theorem strategy2Update_card_le {V T : Type*} [DecidableEq V] [LinearOrder T]
    {k : ℕ} {tab : KeyTable V T} (hcap : tab.card ≤ k) (now : T) (v : V) (exp : T) :
    (strategy2Update k tab now v exp).card ≤ k := by
  simp only [strategy2Update]
  split_ifs with hv hlt
  · exact (tab.purgeExpired_card_le now).trans hcap
  · rw [KeyTable.insert_card_of_notMem _ hv]
    omega
  · exact (tab.purgeExpired_card_le now).trans hcap

/-- Strategy 2 produces a table with no expired keys whenever `now < exp`. -/
theorem strategy2Update_noExpired {V T : Type*} [DecidableEq V] [LinearOrder T]
    (k : ℕ) (tab : KeyTable V T) {now exp : T} (hexp : now < exp) (v : V) :
    (strategy2Update k tab now v exp).NoExpired now := by
  simp only [strategy2Update]
  split_ifs
  · exact tab.purgeExpired_noExpired now
  · exact KeyTable.insert_noExpired (tab.purgeExpired_noExpired now) hexp v
  · exact tab.purgeExpired_noExpired now

/-- **Non-eviction retention of Strategy 2 (`main.tex:187, 276`)**: every unexpired stored key
remains in the table with unchanged expiration time after any meeting event. -/
theorem strategy2Update_retains_unexpired {V T : Type*} [DecidableEq V] [LinearOrder T]
    (k : ℕ) (tab : KeyTable V T) {now : T} {w : V} {e_w : T}
    (hw : tab.expiry w = some e_w) (hlt : now < e_w) (v : V) (exp : T) :
    (strategy2Update k tab now v exp).expiry w = some e_w := by
  have hp_w : (tab.purgeExpired now).expiry w = some e_w :=
    tab.purgeExpired_expiry_of_lt hw hlt
  have hw_mem : w ∈ (tab.purgeExpired now).support :=
    ((tab.purgeExpired now).mem_support_iff w).mpr (by simp [hp_w])
  simp only [strategy2Update]
  split_ifs with hv hcard
  · exact hp_w
  · have hwv : w ≠ v := fun h ↦ hv (h ▸ hw_mem)
    rw [KeyTable.insert_expiry_ne _ hwv, hp_w]
  · exact hp_w

/-! ### Strategy 3: Hybrid Partition `k = k₁ + k₂` (`main.tex:187, 276`) -/

/-- Hybrid key table splitting a UAV's key storage into two disjoint compartments: a dynamic
Strategy-1 compartment (`k₁` slots) and a static Strategy-2 compartment (`k₂` slots,
`k₁ + k₂ = k`, `main.tex:187`). -/
@[ext]
structure HybridKeyTable (V T : Type*) where
  /-- Dynamic compartment updated via Strategy 1 (`k₁` slots). -/
  dynamic : KeyTable V T
  /-- Static compartment updated via Strategy 2 (`k₂` slots). -/
  static : KeyTable V T
  /-- The two compartments store keys for disjoint sets of peers. -/
  disjoint : Disjoint dynamic.support static.support

namespace HybridKeyTable

/-- Empty hybrid key table. -/
def empty {V T : Type*} : HybridKeyTable V T where
  dynamic := KeyTable.empty
  static := KeyTable.empty
  disjoint := Finset.disjoint_empty_left _

/-- Total number of stored keys across both compartments. -/
@[expose]
def totalCard {V T : Type*} (htab : HybridKeyTable V T) : ℕ :=
  htab.dynamic.card + htab.static.card

/-- Predicate that the hybrid table holds an unexpired key for peer `v` at time `now`. -/
@[expose]
def HasValidKey {V T : Type*} [LT T] (htab : HybridKeyTable V T) (v : V) (now : T) : Prop :=
  htab.dynamic.HasValidKey v now ∨ htab.static.HasValidKey v now

end HybridKeyTable

private lemma strategy1Update_support_subset_insert {V T : Type*} [DecidableEq V] [LinearOrder T]
    (k : ℕ) (tab : KeyTable V T) (now : T) (v : V) (exp : T) :
    (strategy1Update k tab now v exp).support ⊆ Insert.insert v (tab.purgeExpired now).support := by
  simp only [strategy1Update]
  split_ifs with hk hv hlt
  · exact Finset.empty_subset _
  · exact Finset.Subset.rfl
  · exact Finset.Subset.rfl
  · intro x hx
    simp only [KeyTable.insert, KeyTable.erase, Finset.mem_insert, Finset.mem_erase] at hx ⊢
    rcases hx with rfl | ⟨_, hmem⟩
    · exact Or.inl rfl
    · exact Or.inr hmem

/-- **Strategy 3 update (`main.tex:187, 276`)**: purge expired keys in both compartments; keep
unexpired static keys untouched; refresh existing dynamic keys; fill the static compartment until
capacity `k₂`; thereafter update the dynamic compartment via Strategy 1 (`k₁` slots). -/
noncomputable def strategy3Update {V T : Type*} [DecidableEq V] [LinearOrder T]
    (k₁ k₂ : ℕ) (htab : HybridKeyTable V T) (now : T) (v : V) (exp : T) : HybridKeyTable V T :=
  let d := htab.dynamic.purgeExpired now
  let s := htab.static.purgeExpired now
  have hdisj : Disjoint d.support s.support :=
    htab.disjoint.mono (htab.dynamic.purgeExpired_support_subset now)
      (htab.static.purgeExpired_support_subset now)
  if hv_s : v ∈ s.support then
    ⟨d, s, hdisj⟩
  else if hv_d : v ∈ d.support then
    ⟨d.insert v exp, s, by
      rw [KeyTable.insert, Finset.disjoint_insert_left]
      exact ⟨hv_s, hdisj⟩⟩
  else if s.card < k₂ then
    ⟨d, s.insert v exp, by
      rw [KeyTable.insert, Finset.disjoint_insert_right]
      exact ⟨hv_d, hdisj⟩⟩
  else
    ⟨strategy1Update k₁ htab.dynamic now v exp, s, by
      refine Finset.disjoint_of_subset_left
        (strategy1Update_support_subset_insert k₁ htab.dynamic now v exp) ?_
      rw [Finset.disjoint_insert_left]
      exact ⟨hv_s, hdisj⟩⟩

/-- Strategy 3 preserves the total capacity bound `totalCard ≤ k₁ + k₂ = k`. -/
theorem strategy3Update_totalCard_le {V T : Type*} [DecidableEq V] [LinearOrder T]
    {k₁ k₂ : ℕ} {htab : HybridKeyTable V T}
    (h1 : htab.dynamic.card ≤ k₁) (h2 : htab.static.card ≤ k₂) (now : T) (v : V) (exp : T) :
    (strategy3Update k₁ k₂ htab now v exp).totalCard ≤ k₁ + k₂ := by
  have hd_le : (htab.dynamic.purgeExpired now).card ≤ k₁ :=
    (htab.dynamic.purgeExpired_card_le now).trans h1
  have hs_le : (htab.static.purgeExpired now).card ≤ k₂ :=
    (htab.static.purgeExpired_card_le now).trans h2
  simp only [strategy3Update, HybridKeyTable.totalCard]
  split_ifs with hvs hvd hsc
  · dsimp only; omega
  · dsimp only; rw [KeyTable.insert_card_of_mem _ hvd]; omega
  · dsimp only; rw [KeyTable.insert_card_of_notMem _ hvs]; omega
  · dsimp only
    have h1' := strategy1Update_card_le h1 now v exp
    omega

/-- Strategy 3 preserves expiration cleanliness across both compartments when `now < exp`. -/
theorem strategy3Update_noExpired {V T : Type*} [DecidableEq V] [LinearOrder T]
    (k₁ k₂ : ℕ) (htab : HybridKeyTable V T) {now exp : T} (hexp : now < exp) (v : V) :
    (strategy3Update k₁ k₂ htab now v exp).dynamic.NoExpired now ∧
    (strategy3Update k₁ k₂ htab now v exp).static.NoExpired now := by
  simp only [strategy3Update]
  split_ifs
  · exact ⟨htab.dynamic.purgeExpired_noExpired now, htab.static.purgeExpired_noExpired now⟩
  · exact ⟨KeyTable.insert_noExpired (htab.dynamic.purgeExpired_noExpired now) hexp v,
      htab.static.purgeExpired_noExpired now⟩
  · exact ⟨htab.dynamic.purgeExpired_noExpired now,
      KeyTable.insert_noExpired (htab.static.purgeExpired_noExpired now) hexp v⟩
  · exact ⟨strategy1Update_noExpired k₁ htab.dynamic hexp v,
      htab.static.purgeExpired_noExpired now⟩

/-- Every unexpired key stored in the static compartment of Strategy 3 is retained unchanged. -/
theorem strategy3Update_retains_static_unexpired {V T : Type*} [DecidableEq V] [LinearOrder T]
    (k₁ k₂ : ℕ) (htab : HybridKeyTable V T) {now : T} {w : V} {e_w : T}
    (hw : htab.static.expiry w = some e_w) (hlt : now < e_w) (v : V) (exp : T) :
    (strategy3Update k₁ k₂ htab now v exp).static.expiry w = some e_w := by
  have hs_w : (htab.static.purgeExpired now).expiry w = some e_w :=
    htab.static.purgeExpired_expiry_of_lt hw hlt
  have hw_mem : w ∈ (htab.static.purgeExpired now).support :=
    ((htab.static.purgeExpired now).mem_support_iff w).mpr (by simp [hs_w])
  simp only [strategy3Update]
  split_ifs with hvs hvd hsc
  · exact hs_w
  · exact hs_w
  · have hwv : w ≠ v := fun h ↦ hvs (h ▸ hw_mem)
    rw [KeyTable.insert_expiry_ne _ hwv, hs_w]
  · exact hs_w

/-- **Hybrid specialization to Strategy 1 (`k₂ = 0`)**: when the static compartment has size `0`,
Strategy 3 agrees identically with Strategy 1 on the dynamic compartment. -/
theorem strategy3Update_eq_strategy1_of_k2_zero {V T : Type*} [DecidableEq V] [LinearOrder T]
    (k₁ : ℕ) (htab : HybridKeyTable V T) (h2 : htab.static.card = 0)
    (hk₁ : 0 < k₁) (now : T) (v : V) (exp : T) :
    (strategy3Update k₁ 0 htab now v exp).dynamic =
      strategy1Update k₁ htab.dynamic now v exp := by
  have hs_empty : (htab.static.purgeExpired now).support = ∅ := by
    have hc : (htab.static.purgeExpired now).card = 0 :=
      Nat.eq_zero_of_le_zero ((htab.static.purgeExpired_card_le now).trans (le_of_eq h2))
    exact Finset.card_eq_zero.mp hc
  have hnot_s : v ∉ (htab.static.purgeExpired now).support := by simp [hs_empty]
  simp only [strategy3Update, hnot_s, ↓reduceDIte, Nat.not_lt_zero, ↓reduceIte]
  split_ifs with hvd
  · simp [strategy1Update, hk₁.ne', hvd]
  · rfl

/-- **Hybrid specialization to Strategy 2 (`k₁ = 0`)**: when the dynamic compartment has size `0`,
Strategy 3 agrees identically with Strategy 2 on the static compartment. -/
theorem strategy3Update_eq_strategy2_of_k1_zero {V T : Type*} [DecidableEq V] [LinearOrder T]
    (k₂ : ℕ) (htab : HybridKeyTable V T) (h1 : htab.dynamic.card = 0)
    (now : T) (v : V) (exp : T) :
    (strategy3Update 0 k₂ htab now v exp).static =
      strategy2Update k₂ htab.static now v exp := by
  have hd_empty : (htab.dynamic.purgeExpired now).support = ∅ := by
    have hc : (htab.dynamic.purgeExpired now).card = 0 :=
      Nat.eq_zero_of_le_zero ((htab.dynamic.purgeExpired_card_le now).trans (le_of_eq h1))
    exact Finset.card_eq_zero.mp hc
  have hnot_d : v ∉ (htab.dynamic.purgeExpired now).support := by simp [hd_empty]
  simp only [strategy3Update, strategy2Update, hnot_d, ↓reduceDIte]
  split_ifs <;> rfl

/-- Concrete non-degenerate witness matching Section 4.3 (`main.tex:276`, `k = 10`, `k₁ = k₂ = 5`,
key lifetime `100`): on a full 10-key table where peer `0` has earliest expiration `10` and peers
`1..9` have expirations `20..100`, meeting peer `10` at time `now = 0` with expiration `100`:
* Strategy 1 evicts peer `0`, admits peer `10`, and preserves capacity `≤ 10`;
* Strategy 2 retains peer `0` and discards peer `10`;
* Strategy 3 (`k₁ = k₂ = 5`) retains all 5 static keys (`5..9`) while admitting peer `10` into
  the dynamic compartment. -/
theorem keyStorage_witness_k10 :
    ∃ (tab : KeyTable ℕ ℕ) (htab : HybridKeyTable ℕ ℕ),
      tab.card = 10 ∧
      htab.dynamic.card = 5 ∧
      htab.static.card = 5 ∧
      (strategy1Update 10 tab 0 10 100).HasValidKey 10 0 ∧
      (strategy1Update 10 tab 0 10 100).card ≤ 10 ∧
      ¬ (strategy2Update 10 tab 0 10 100).HasValidKey 10 0 ∧
      (strategy2Update 10 tab 0 10 100).HasValidKey 0 0 ∧
      (strategy3Update 5 5 htab 0 10 100).HasValidKey 10 0 ∧
      (strategy3Update 5 5 htab 0 10 100).static.HasValidKey 5 0 ∧
      (strategy3Update 5 5 htab 0 10 100).totalCard ≤ 10 := by
  let tab : KeyTable ℕ ℕ :=
    { expiry := fun v ↦ if v < 10 then some (10 * (v + 1)) else none
      support := Finset.range 10
      mem_support_iff := fun v ↦ by
        simp only [Finset.mem_range]
        split_ifs with h <;> simp [h] }
  let dyn : KeyTable ℕ ℕ :=
    { expiry := fun v ↦ if v < 5 then some (10 * (v + 1)) else none
      support := Finset.range 5
      mem_support_iff := fun v ↦ by
        simp only [Finset.mem_range]
        split_ifs with h <;> simp [h] }
  let stat : KeyTable ℕ ℕ :=
    { expiry := fun v ↦ if 5 ≤ v ∧ v < 10 then some (10 * (v + 1)) else none
      support := Finset.Ico 5 10
      mem_support_iff := fun v ↦ by
        simp only [Finset.mem_Ico]
        split_ifs with h <;> simp [h] }
  let htab : HybridKeyTable ℕ ℕ :=
    { dynamic := dyn
      static := stat
      disjoint := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        simp only [dyn, stat, Finset.mem_range, Finset.mem_Ico] at hv1 hv2
        omega }
  have htab_card : tab.card = 10 := by simp [KeyTable.card, tab]
  have hdyn_card : dyn.card = 5 := by simp [KeyTable.card, dyn]
  have hstat_card : stat.card = 5 := by simp [KeyTable.card, stat]
  have hstat_purge_eq : stat.purgeExpired 0 = stat := by
    refine KeyTable.purgeExpired_eq_self fun v e hv ↦ ?_
    simp only [stat] at hv
    split_ifs at hv with h
    simp only [Option.some.injEq] at hv
    omega
  have htab_purge_eq : tab.purgeExpired 0 = tab := by
    refine KeyTable.purgeExpired_eq_self fun v e hv ↦ ?_
    simp only [tab] at hv
    split_ifs at hv with h
    simp only [Option.some.injEq] at hv
    omega
  refine ⟨tab, htab, htab_card, hdyn_card, hstat_card, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact strategy1Update_hasValidKey_self (by decide) tab (by decide) 10
  · exact strategy1Update_card_le (le_of_eq htab_card) 0 10 100
  · intro ⟨e, he, _⟩
    have h10_not : (10 : ℕ) ∉ tab.support := by simp [tab]
    have hcard_not : ¬ tab.card < 10 := by rw [htab_card]; decide
    rw [strategy2Update, htab_purge_eq] at he
    rw [ite_eq_right h10_not, ite_eq_right hcard_not] at he
    simp [tab] at he
  · refine ⟨10, ?_, by decide⟩
    exact strategy2Update_retains_unexpired 10 tab (show tab.expiry 0 = some 10 by simp [tab])
      (by decide) 10 100
  · left
    have h10_not_s : (10 : ℕ) ∉ (htab.static.purgeExpired 0).support := by
      change (10 : ℕ) ∉ (stat.purgeExpired 0).support
      rw [hstat_purge_eq]; simp [stat]
    have h10_not_d : (10 : ℕ) ∉ (htab.dynamic.purgeExpired 0).support := by
      intro hmem
      have hsub := htab.dynamic.purgeExpired_support_subset 0 hmem
      simp [htab, dyn] at hsub
    have hstat_not_lt : ¬ (htab.static.purgeExpired 0).card < 5 := by
      change ¬ (stat.purgeExpired 0).card < 5
      rw [hstat_purge_eq, hstat_card]; decide
    simp only [strategy3Update, h10_not_s, ↓reduceDIte, h10_not_d, hstat_not_lt, ↓reduceIte]
    exact strategy1Update_hasValidKey_self (by decide) htab.dynamic (by decide) 10
  · refine ⟨60, ?_, by decide⟩
    exact strategy3Update_retains_static_unexpired 5 5 htab
      (show htab.static.expiry 5 = some 60 by simp [htab, stat]) (by decide) 10 100
  · exact strategy3Update_totalCard_le (le_of_eq hdyn_card) (le_of_eq hstat_card) 0 10 100

end Papers.arxiv_2105_02608

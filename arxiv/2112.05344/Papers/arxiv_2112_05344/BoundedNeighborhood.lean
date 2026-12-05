module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tzalik Maimon, "Sleeping Model: Local and
   Dynamic Algorithms", arXiv:2112.05344, https://arxiv.org/abs/2112.05344. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_05344.PolynomialColoring
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sleeping Algorithms in Graphs of Bounded Neighborhood Independence (Section 4)

Formalizes Section 4 of Tzalik Maimon, *Sleeping Model: Local and Dynamic Algorithms*
(`arXiv:2112.05344`, lines 217–261):

## Main definitions

* `Papers.arxiv_2112_05344.greedyMaxParents`: greedy independent ruling set of
  `{w ∈ N(v) | μ w < μ v}` selecting candidates in decreasing order of `(μ w, uid w)` (matching
  the prose "greatest among the potential parents" and proof at `main.tex:221,231-233`).
* `Papers.arxiv_2112_05344.bniExecProtocol`: execution phase waking each vertex only at its
  selected `φ`-parents' labels and its own label (`≤ K + 1` awake rounds).
* `Papers.arxiv_2112_05344.bniFullProtocol`: end-to-end sleeping protocol (2 setup rounds to
  learn `G[N(v)]`, followed by `bniExecProtocol`, `≤ K + 3` awake rounds; `≤ K + 2` in KT1).

## Main results

* `Papers.arxiv_2112_05344.exists_phiPath_of_lt` (**Lemma 4.1**, `main.tex:225-234`): every
  `μ`-parent `u` of `v` reaches `v` by a directed `φ`-path with strictly increasing `μ`-labels.
* `Papers.arxiv_2112_05344.min_ruling_set_fails_K3`: counterexample on `K₃` showing the
  typographical `min` formula in `main.tex:221` fails to propagate `s(1)` to vertex `2`.
* `Papers.arxiv_2112_05344.bni_given_orientation_exec` & `bni_given_orientation_full`
  (**Theorem 4.2**, `thm:givenOrient`, `main.tex:238-240`): `≤ K + 1` execution awake rounds and
  `≤ K + 3` end-to-end awake rounds (`L + 2` clock rounds) for any proper `L`-labeling.
* `Papers.arxiv_2112_05344.bni_main` (**Theorem 4.3**, `thm:main`, `main.tex:244-246`):
  using vertex IDs `< C`, solves any O-LOCAL problem in `≤ K + 3` awake rounds (`C + 2` clock
  rounds), yielding **Corollary 4.4** (`bni_const_awake_corollary`, `main.tex:248-250`).
* `Papers.arxiv_2112_05344.bni_linial_tradeoff` (**Corollary 4.5** repaired,
  `main.tex:255-260`): combining Linial's `O(Δ²)`-coloring with `bniFullProtocol` achieves
  `O(K + log* C)` awake rounds and `O(Δ² + log* C)` clock rounds (hence `O(log* C)` awake and
  clock rounds when both `K` and `Δ` are bounded), together with `proper_coloring_clock_lower_bound`
  showing that any coloring-length schedule takes `≥ Δ` clock rounds on `K_{Δ+1}` (`K = 1`).
-/

public section

namespace Papers.arxiv_2112_05344

/-! ### Greedy-Maximum Independent Ruling Set on Smaller-Label Neighbors -/

/-- Greedy independent-set scan on a list of `(key, id)` pairs given a symmetric adjacency
predicate `adj : ℕ → ℕ → Bool`, adding each entry whose `id` is non-adjacent to all previously
selected entries. -/
def greedyIndepScan (adj : ℕ → ℕ → Bool) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | p :: rest =>
    let tailSel := greedyIndepScan adj rest
    if tailSel.all fun w ↦ !adj p.2 w then p.2 :: tailSel else tailSel

/-- Forward (head-first) greedy independent-set scan: processes elements in list order, adding
`p.2` iff it is non-adjacent to all already-accepted elements. -/
def greedyIndepFold (adj : ℕ → ℕ → Bool) : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], acc => acc
  | p :: rest, acc =>
    let acc' := if acc.all fun w ↦ !adj p.2 w then p.2 :: acc else acc
    greedyIndepFold adj rest acc'

private theorem mem_greedyIndepFold_of_mem_acc (adj : ℕ → ℕ → Bool)
    (l : List (ℕ × ℕ)) (acc : List ℕ) {w : ℕ} (hw : w ∈ acc) :
    w ∈ greedyIndepFold adj l acc := by
  induction l generalizing acc with
  | nil => exact hw
  | cons p rest ih =>
    unfold greedyIndepFold
    split_ifs
    · exact ih _ (List.mem_cons_of_mem _ hw)
    · exact ih _ hw

private theorem greedyIndepFold_subset (adj : ℕ → ℕ → Bool)
    (l : List (ℕ × ℕ)) (acc : List ℕ) {w : ℕ} (hw : w ∈ greedyIndepFold adj l acc) :
    w ∈ acc ∨ ∃ p ∈ l, p.2 = w := by
  induction l generalizing acc with
  | nil => exact Or.inl hw
  | cons p rest ih =>
    unfold greedyIndepFold at hw
    split_ifs at hw
    · rcases ih _ hw with h | ⟨q, hq, rfl⟩
      · rcases List.mem_cons.1 h with rfl | hacc
        · exact Or.inr ⟨p, List.mem_cons_self .., rfl⟩
        · exact Or.inl hacc
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, rfl⟩
    · rcases ih _ hw with h | ⟨q, hq, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, rfl⟩

private theorem greedyIndepFold_indep (adj : ℕ → ℕ → Bool)
    (hsym : ∀ a b, adj a b = adj b a)
    (l : List (ℕ × ℕ)) (acc : List ℕ)
    (hacc : ∀ a ∈ acc, ∀ b ∈ acc, a ≠ b → adj a b = false) :
    ∀ a ∈ greedyIndepFold adj l acc, ∀ b ∈ greedyIndepFold adj l acc, a ≠ b → adj a b = false := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons p rest ih =>
    unfold greedyIndepFold
    split_ifs with hall
    · refine ih (p.2 :: acc) fun a ha b hb hne ↦ ?_
      rw [List.all_eq_true] at hall
      rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd rfl hne
      · have := hall b hb'
        simpa using this
      · have := hall a ha'
        rw [hsym]
        simpa using this
      · exact hacc a ha' b hb' hne
    · exact ih acc hacc

private theorem greedyIndepFold_dominates (adj : ℕ → ℕ → Bool)
    (l : List (ℕ × ℕ)) (acc : List ℕ)
    (hsort : l.Pairwise fun p q ↦ q.1 ≤ p.1)
    (hacc_ge : ∀ w ∈ acc, ∀ p ∈ l, ∃ kw, p.1 ≤ kw ∧ (kw, w) ∈ l ∨ True) :
    ∀ p ∈ l, p.2 ∈ greedyIndepFold adj l acc ∨
      ∃ w ∈ greedyIndepFold adj l acc, adj p.2 w = true ∧
        (w ∈ acc ∨ ∃ q ∈ l, q.2 = w ∧ p.1 ≤ q.1) := by
  induction l generalizing acc with
  | nil => intro _ hp; cases hp
  | cons a rest ih =>
    intro p hp
    have hpw := List.pairwise_cons.1 hsort
    rcases List.mem_cons.1 hp with rfl | hp_rest
    · unfold greedyIndepFold
      by_cases hall : (acc.all fun w ↦ !adj p.2 w) = true
      · left
        simp only [hall, ↓reduceIte]
        exact mem_greedyIndepFold_of_mem_acc adj rest (p.2 :: acc) (List.mem_cons_self ..)
      · right
        simp only [hall]
        have hex : ∃ w ∈ acc, adj p.2 w = true := by
          by_contra hnone
          push Not at hnone
          apply hall
          rw [List.all_eq_true]
          intro w hw
          have := hnone w hw
          cases hb : adj p.2 w
          · rfl
          · exact absurd hb this
        obtain ⟨w, hw_acc, hadj⟩ := hex
        exact ⟨w, mem_greedyIndepFold_of_mem_acc adj rest acc hw_acc, hadj, Or.inl hw_acc⟩
    · unfold greedyIndepFold
      split_ifs with hall
      · have hres := ih (a.2 :: acc) hpw.2 (fun _ _ _ _ ↦ ⟨0, Or.inr trivial⟩) p hp_rest
        rcases hres with hmem | ⟨w, hw_mem, hadj, hsrc⟩
        · exact Or.inl hmem
        · refine Or.inr ⟨w, hw_mem, hadj, ?_⟩
          rcases hsrc with hw_cons | ⟨q, hq_rest, rfl, hle⟩
          · rcases List.mem_cons.1 hw_cons with rfl | hw_acc
            · exact Or.inr ⟨a, List.mem_cons_self .., rfl, hpw.1 p hp_rest⟩
            · exact Or.inl hw_acc
          · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq_rest, rfl, hle⟩
      · have hres := ih acc hpw.2 (fun _ _ _ _ ↦ ⟨0, Or.inr trivial⟩) p hp_rest
        rcases hres with hmem | ⟨w, hw_mem, hadj, hsrc⟩
        · exact Or.inl hmem
        · refine Or.inr ⟨w, hw_mem, hadj, ?_⟩
          rcases hsrc with hw_acc | ⟨q, hq_rest, rfl, hle⟩
          · exact Or.inl hw_acc
          · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq_rest, rfl, hle⟩

/-- Comparator ordering `(label, uid)` pairs in decreasing order of `(label, uid)`. -/
def descPairLE (p q : ℕ × ℕ) : Bool :=
  decide (q.1 < p.1 ∨ (q.1 = p.1 ∧ q.2 ≤ p.2))

private theorem descPairLE_trans : ∀ a b c, descPairLE a b = true → descPairLE b c = true →
    descPairLE a c = true := by
  intro a b c hab hbc
  simp only [descPairLE, decide_eq_true_eq] at hab hbc ⊢
  omega

private def pairLex (p q : ℕ × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

private local instance instDecidableRelPairLex : DecidableRel pairLex :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private local instance instIsTransPairLex : IsTrans (ℕ × ℕ) pairLex where
  trans _ _ _ h1 h2 := by unfold pairLex at h1 h2 ⊢; omega

private local instance instAntisymmPairLex : Std.Antisymm pairLex where
  antisymm a b h1 h2 := by
    unfold pairLex at h1 h2
    exact Prod.ext (by omega) (by omega)

private local instance instTotalPairLex : Std.Total pairLex where
  total a b := by unfold pairLex; omega

private theorem descPairLE_total : ∀ a b, (descPairLE a b || descPairLE b a) = true := by
  intro a b
  simp only [Bool.or_eq_true, descPairLE, decide_eq_true_eq]
  omega

/-- Compute the greedy-maximum independent ruling set of smaller-label neighbors locally from
a vertex's own label `myLabel`, the list of its neighbors' `(label, uid)` pairs `nbrs`, and
an adjacency test `adj : ℕ → ℕ → Bool` on neighbor UIDs. -/
def localGreedyParents (myLabel : ℕ) (nbrs : List (ℕ × ℕ)) (adj : ℕ → ℕ → Bool) : Finset ℕ :=
  let cands := (nbrs.filter fun p ↦ decide (p.1 < myLabel)).mergeSort (fun p q ↦ descPairLE p q)
  (greedyIndepFold adj cands []).toFinset

/-- Graph-level greedy-maximum parent set `M(v) ⊆ {w ∈ N(v) | μ w < μ v}` selected by vertex `v`
with respect to proper labeling `μ` and injective vertex identifiers `uid`. -/
def greedyMaxParents {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ uid : V → ℕ) (v : V) : Finset V :=
  let nbrs : List (ℕ × ℕ) :=
    ((G.neighborFinset v).val.map fun w ↦ (μ w, uid w)).sort pairLex
  let adjUID : ℕ → ℕ → Bool := fun a b ↦
    decide (∃ u w : V, uid u = a ∧ uid w = b ∧ G.Adj u w)
  let selUIDs := localGreedyParents (μ v) nbrs adjUID
  (G.neighborFinset v).filter fun w ↦ uid w ∈ selUIDs

private theorem localGreedyParents_props (myLabel : ℕ) (nbrs : List (ℕ × ℕ))
    (adj : ℕ → ℕ → Bool) (hsym : ∀ a b, adj a b = adj b a) :
    (∀ u ∈ localGreedyParents myLabel nbrs adj, ∃ k < myLabel, (k, u) ∈ nbrs) ∧
    (∀ a ∈ localGreedyParents myLabel nbrs adj, ∀ b ∈ localGreedyParents myLabel nbrs adj,
      a ≠ b → adj a b = false) ∧
    (∀ p ∈ nbrs, p.1 < myLabel →
      p.2 ∈ localGreedyParents myLabel nbrs adj ∨
        ∃ w ∈ localGreedyParents myLabel nbrs adj, adj p.2 w = true ∧
          ∃ q ∈ nbrs, q.2 = w ∧ q.1 < myLabel ∧ p.1 ≤ q.1) := by
  let filtered := nbrs.filter fun p ↦ decide (p.1 < myLabel)
  let cands := filtered.mergeSort (fun p q ↦ descPairLE p q)
  have hperm : cands.Perm filtered := List.mergeSort_perm filtered _
  have hsort_bool : cands.Pairwise fun p q ↦ descPairLE p q = true :=
    List.pairwise_mergeSort (le := fun p q ↦ descPairLE p q)
      descPairLE_trans descPairLE_total filtered
  have hsort_fst : cands.Pairwise fun p q ↦ q.1 ≤ p.1 := by
    refine hsort_bool.imp fun {p q} h ↦ ?_
    simp only [descPairLE, decide_eq_true_eq] at h
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    have hu' : u ∈ greedyIndepFold adj cands [] := List.mem_toFinset.1 hu
    rcases greedyIndepFold_subset adj cands [] hu' with hnil | ⟨p, hp_cands, rfl⟩
    · cases hnil
    · have hp_filt : p ∈ filtered := hperm.mem_iff.1 hp_cands
      obtain ⟨hp_nbrs, hp_lt⟩ := List.mem_filter.1 hp_filt
      exact ⟨p.1, of_decide_eq_true hp_lt, hp_nbrs⟩
  · intro a ha b hb hne
    exact greedyIndepFold_indep adj hsym cands [] (fun _ h ↦ by cases h)
      a (List.mem_toFinset.1 ha) b (List.mem_toFinset.1 hb) hne
  · intro p hp hp_lt
    have hp_cands : p ∈ cands :=
      hperm.mem_iff.2 (List.mem_filter.2 ⟨hp, decide_eq_true hp_lt⟩)
    rcases greedyIndepFold_dominates adj cands [] hsort_fst
      (fun _ h ↦ by cases h) p hp_cands with hmem | ⟨w, hw_mem, hadj, hsrc⟩
    · exact Or.inl (List.mem_toFinset.2 hmem)
    · rcases hsrc with hnil | ⟨q, hq_cands, rfl, hle⟩
      · cases hnil
      · have hq_filt : q ∈ filtered := hperm.mem_iff.1 hq_cands
        obtain ⟨hq_nbrs, hq_lt⟩ := List.mem_filter.1 hq_filt
        exact Or.inr ⟨q.2, List.mem_toFinset.2 hw_mem, hadj,
          ⟨q, hq_nbrs, rfl, of_decide_eq_true hq_lt, hle⟩⟩

/-- Every vertex in `greedyMaxParents G μ uid v` is a neighbor of `v` with strictly smaller `μ`. -/
theorem greedyMaxParents_subset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ uid : V → ℕ} (huid : Function.Injective uid) {v w : V}
    (hw : w ∈ greedyMaxParents G μ uid v) :
    G.Adj v w ∧ μ w < μ v := by
  unfold greedyMaxParents at hw
  obtain ⟨hw_nbr, hw_sel⟩ := Finset.mem_filter.1 hw
  refine ⟨(G.mem_neighborFinset v w).1 hw_nbr, ?_⟩
  have hsym : ∀ a b, decide (∃ u z : V, uid u = a ∧ uid z = b ∧ G.Adj u z) =
      decide (∃ u z : V, uid u = b ∧ uid z = a ∧ G.Adj u z) := by
    intro a b
    simp only [decide_eq_decide]
    exact ⟨fun ⟨u, z, hu, hz, h⟩ ↦ ⟨z, u, hz, hu, h.symm⟩,
      fun ⟨u, z, hu, hz, h⟩ ↦ ⟨z, u, hz, hu, h.symm⟩⟩
  obtain ⟨k, hk_lt, hk_mem⟩ := (localGreedyParents_props (μ v) _ _ hsym).1 (uid w) hw_sel
  have hmem_m : (k, uid w) ∈ (G.neighborFinset v).val.map fun z ↦ (μ z, uid z) := by
    rwa [Multiset.mem_sort] at hk_mem
  obtain ⟨z, _, hz_eq⟩ := Multiset.mem_map.1 hmem_m
  have hzw : z = w := huid (congrArg Prod.snd hz_eq)
  have hkz : k = μ w := hzw ▸ (congrArg Prod.fst hz_eq).symm
  exact hkz ▸ hk_lt

/-- `greedyMaxParents G μ uid v` is an independent set in `G`. -/
theorem greedyMaxParents_isIndepSet {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ uid : V → ℕ} (huid : Function.Injective uid) (v : V) :
    G.IsIndepSet (greedyMaxParents G μ uid v : Set V) := by
  intro a ha b hb hne hadj
  unfold greedyMaxParents at ha hb
  have ha_sel := (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
  have hb_sel := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
  have hsym : ∀ x y, decide (∃ u z : V, uid u = x ∧ uid z = y ∧ G.Adj u z) =
      decide (∃ u z : V, uid u = y ∧ uid z = x ∧ G.Adj u z) := by
    intro x y
    simp only [decide_eq_decide]
    exact ⟨fun ⟨u, z, hu, hz, h⟩ ↦ ⟨z, u, hz, hu, h.symm⟩,
      fun ⟨u, z, hu, hz, h⟩ ↦ ⟨z, u, hz, hu, h.symm⟩⟩
  have hfalse := (localGreedyParents_props (μ v) _ _ hsym).2.1
    (uid a) ha_sel (uid b) hb_sel (fun h ↦ hne (huid h))
  have htrue : decide (∃ u z : V, uid u = uid a ∧ uid z = uid b ∧ G.Adj u z) = true :=
    decide_eq_true ⟨a, b, rfl, rfl, hadj⟩
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-- Every vertex has at most `neighborhoodIndependence G` selected parents in `greedyMaxParents`. -/
theorem card_greedyMaxParents_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ uid : V → ℕ} (huid : Function.Injective uid) (v : V) :
    (greedyMaxParents G μ uid v).card ≤ neighborhoodIndependence G :=
  card_le_neighborhoodIndependence G
    (fun _ hw ↦ (greedyMaxParents_subset G huid hw).1)
    (greedyMaxParents_isIndepSet G huid v)

/-- Greedy-maximum dominance property: every `μ`-parent `u` of `v` is either in `greedyMaxParents`
or adjacent to some `w ∈ greedyMaxParents G μ uid v` with `μ u < μ w`. -/
theorem greedyMaxParents_dominates {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ uid : V → ℕ} (hμ : ∀ a b, G.Adj a b → μ a ≠ μ b) (huid : Function.Injective uid)
    {v u : V} (hvu : G.Adj v u) (hult : μ u < μ v) :
    u ∈ greedyMaxParents G μ uid v ∨
      ∃ w ∈ greedyMaxParents G μ uid v, G.Adj w u ∧ μ u < μ w := by
  have hsym : ∀ x y, decide (∃ a b : V, uid a = x ∧ uid b = y ∧ G.Adj a b) =
      decide (∃ a b : V, uid a = y ∧ uid b = x ∧ G.Adj a b) := by
    intro x y
    simp only [decide_eq_decide]
    exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, h.symm⟩,
      fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, h.symm⟩⟩
  have hu_nbr : (μ u, uid u) ∈
      ((G.neighborFinset v).val.map fun z ↦ (μ z, uid z)).sort pairLex := by
    rw [Multiset.mem_sort]
    exact Multiset.mem_map.2 ⟨u, (G.mem_neighborFinset v u).2 hvu, rfl⟩
  rcases (localGreedyParents_props (μ v) _ _ hsym).2.2 (μ u, uid u) hu_nbr hult with
    hmem | ⟨w_id, hw_sel, hadj_b, ⟨q, hq_nbr, rfl, _, hle⟩⟩
  · exact Or.inl (Finset.mem_filter.2 ⟨(G.mem_neighborFinset v u).2 hvu, hmem⟩)
  · have hq_m : q ∈ (G.neighborFinset v).val.map fun z ↦ (μ z, uid z) := by
      rwa [Multiset.mem_sort] at hq_nbr
    obtain ⟨w, hw_nbr, hw_eq⟩ := Multiset.mem_map.1 hq_m
    have hadj_ex : ∃ a b : V, uid a = uid u ∧ uid b = q.2 ∧ G.Adj a b :=
      of_decide_eq_true hadj_b
    obtain ⟨a, b, ha_eq, hb_eq, hab⟩ := hadj_ex
    have hau : a = u := huid ha_eq
    have hbw : b = w := huid (hb_eq.trans (congrArg Prod.snd hw_eq).symm)
    have hwu : G.Adj w u := (hau ▸ hbw ▸ hab).symm
    have hq1 : q.1 = μ w := (congrArg Prod.fst hw_eq).symm
    have hne : μ u ≠ μ w := hμ u w hwu.symm
    have hlt_uw : μ u < μ w := lt_of_le_of_ne (hq1 ▸ hle) hne
    have hw_par : w ∈ greedyMaxParents G μ uid v := by
      refine Finset.mem_filter.2 ⟨hw_nbr, ?_⟩
      have hsnd : q.2 = uid w := (congrArg Prod.snd hw_eq).symm
      rwa [← hsnd]
    exact Or.inr ⟨w, hw_par, hwu, hlt_uw⟩

/-! ### Lemma 4.1: Directed `φ`-Path Propagation -/

/-- **Lemma 4.1 (structural propagation, `arXiv:2112.05344`, main.tex:225–234)**: for every vertex
`v` and neighbor `u` with `μ u < μ v`, there is a directed path from `u` to `v` in the partial
orientation `φ` (`w ↦ greedyMaxParents G μ uid w`) along which `s(u)` propagates to `v`. -/
theorem exists_phiPath_of_lt {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ uid : V → ℕ} (hμ : ∀ a b, G.Adj a b → μ a ≠ μ b) (huid : Function.Injective uid) :
    ∀ {v u : V}, G.Adj v u → μ u < μ v →
      Relation.TransGen (fun a b ↦ a ∈ greedyMaxParents G μ uid b) u v := by
  intro v
  induction hmv : μ v using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    intro u hvu hult
    rcases greedyMaxParents_dominates G hμ huid hvu (hmv.symm ▸ hult) with
      hu_par | ⟨w, hw_par, hwu, hlt_uw⟩
    · exact Relation.TransGen.single hu_par
    · have hwm : μ w < m := hmv ▸ (greedyMaxParents_subset G huid hw_par).2
      have hpath_uw := ih (μ w) hwm rfl hwu hlt_uw
      exact Relation.TransGen.tail hpath_uw hw_par

/-- **Counterexample to the typographical `min` formula in `main.tex:221`**: on `K₃` (`Fin 3`)
with `μ(i) = i`, choosing the *minimum*-label parent for vertex `2` selects `{0}` (blocking `1`
since `0` and `1` are adjacent), so no increasing-label path connects `1` to `2` through the
selected parent `0` (since `μ 0 = 0 < 1 = μ 1`). -/
theorem min_ruling_set_fails_K3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let μ : Fin 3 → ℕ := fun i ↦ i.val
    let minParent : Fin 3 → Finset (Fin 3) := fun v ↦
      if v = 2 then {0} else if v = 1 then {0} else ∅
    (∀ v, ∀ w ∈ minParent v, G.Adj v w ∧ μ w < μ v) ∧
    (∀ v, G.IsIndepSet (minParent v : Set (Fin 3))) ∧
    (∀ v, ∀ u, G.Adj v u → μ u < μ v → u ∈ minParent v ∨ ∃ w ∈ minParent v, G.Adj w u) ∧
    G.Adj (2 : Fin 3) 1 ∧ μ 1 < μ 2 ∧
    ¬ Relation.TransGen (fun a b ↦ a ∈ minParent b) (1 : Fin 3) 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, by decide, by decide, ?_⟩
  · intro v w hw
    fin_cases v <;> fin_cases w <;> simp at hw ⊢
  · intro v a ha b hb hne
    fin_cases v <;> fin_cases a <;> fin_cases b <;> simp at ha hb hne
  · intro v u hvu hlt
    fin_cases v <;> fin_cases u <;> simp at hvu hlt ⊢
  · intro hpath
    have hlast : ∀ a b : Fin 3,
        Relation.TransGen (fun x y ↦ x ∈ if y = 2 then ({0} : Finset (Fin 3))
          else if y = 1 then {0} else ∅) a b → a = 0 := by
      intro a b h
      induction h with
      | single h1 =>
        split_ifs at h1
        · simpa using h1
        · simpa using h1
        · simp at h1
      | tail _ _ ih => exact ih
    have h10 := hlast 1 2 hpath
    exact absurd h10 (by decide)

/-! ### Execution Phase Sleeping Protocol (`≤ K + 1` Awake Rounds) -/

/-- Precomputed local schedule input for the execution phase of Section 4. -/
structure BNIExecInput (I : Type*) where
  /-- Unique vertex identifier. -/
  uid : ℕ
  /-- Vertex label `μ(v)` inducing the acyclic orientation. -/
  label : ℕ
  /-- Vertex's O-LOCAL input. -/
  inp : I
  /-- Labels `{μ w | w ∈ M(v)}` of selected `φ`-parents (`card ≤ K`). -/
  parentLabels : Finset ℕ
  /-- UIDs `{uid w | w ∈ N(v), μ w < μ v}` of all `μ`-parents of `v`. -/
  allParentUIDs : Finset ℕ

/-- Local vertex state for the Section 4 execution phase. -/
structure BNIExecState (I O : Type*) where
  /-- Immutable schedule input. -/
  cfg : BNIExecInput I
  /-- Partial map from vertex UIDs to known O-LOCAL solutions propagated along `φ`. -/
  known : ℕ → Option O
  /-- Vertex's own computed O-LOCAL solution (populated at round `cfg.label`). -/
  decision : Option O

/-- Merge a multiset of partial solution tables into `base` (order-independent when tables agree
on their domains). -/
private noncomputable def mergeTables {O : Type*} (base : ℕ → Option O)
    (msgs : Multiset (ℕ → Option O)) (k : ℕ) : Option O := by
  classical
  exact if (base k).isSome then base k
    else if h : ∃ f ∈ msgs, (f k).isSome then h.choose k
    else none

private theorem mergeTables_of_base {O : Type*} (base : ℕ → Option O)
    (msgs : Multiset (ℕ → Option O)) {k : ℕ} {o : O} (h : base k = some o) :
    mergeTables base msgs k = some o := by
  unfold mergeTables
  simp [h]

private theorem mergeTables_of_mem {O : Type*} (base : ℕ → Option O)
    (msgs : Multiset (ℕ → Option O)) {k : ℕ} {o : O}
    (hagree : ∀ k o₁ o₂, (base k = some o₁ ∨ ∃ f ∈ msgs, f k = some o₁) →
      (base k = some o₂ ∨ ∃ f ∈ msgs, f k = some o₂) → o₁ = o₂)
    (hmem : ∃ f ∈ msgs, f k = some o) :
    mergeTables base msgs k = some o := by
  classical
  unfold mergeTables
  by_cases hb : (base k).isSome
  · simp only [hb, ↓reduceIte]
    cases hbk : base k with
    | none => simp [hbk] at hb
    | some o₁ =>
      congr 1
      exact hagree k o₁ o (Or.inl hbk) (Or.inr hmem)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hex : ∃ f ∈ msgs, (f k).isSome := by
      obtain ⟨f, hf, hfk⟩ := hmem
      exact ⟨f, hf, by simp [hfk]⟩
    simp only [hex, ↓reduceDIte]
    cases hch : hex.choose k with
    | none =>
      have := hex.choose_spec.2
      simp [hch] at this
    | some o₁ =>
      congr 1
      exact hagree k o₁ o (Or.inr ⟨hex.choose, hex.choose_spec.1, hch⟩) (Or.inr hmem)

private theorem mergeTables_sound {O : Type*} (base : ℕ → Option O)
    (msgs : Multiset (ℕ → Option O)) {k : ℕ} {o : O}
    (h : mergeTables base msgs k = some o) :
    base k = some o ∨ ∃ f ∈ msgs, f k = some o := by
  classical
  unfold mergeTables at h
  by_cases hb : (base k).isSome
  · simp only [hb, ↓reduceIte] at h
    exact Or.inl h
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hex : ∃ f ∈ msgs, (f k).isSome
    · simp only [hex, ↓reduceDIte] at h
      exact Or.inr ⟨hex.choose, hex.choose_spec.1, h⟩
    · simp only [hex, ↓reduceDIte] at h
      cases h

/-- Section 4 execution-phase sleeping protocol: vertex `v` wakes only at rounds in
`parentLabels v` (to receive propagated parent solutions) and at round `label v` (to compute `s(v)`
and broadcast its table of known solutions to its `φ`-children). -/
noncomputable def bniExecProtocol {I O : Type*} (rule : I → Multiset O → O) :
    SleepingProtocol (BNIExecInput I) (BNIExecState I O) (ℕ → Option O) O where
  init cfg := { cfg := cfg, known := fun _ ↦ none, decision := none }
  isAwake r s := decide (r ∈ s.cfg.parentLabels ∨ r = s.cfg.label)
  send r s :=
    if r = s.cfg.label then
      let val := rule s.cfg.inp (s.cfg.allParentUIDs.val.filterMap s.known)
      fun k ↦ if k = s.cfg.uid then some val else s.known k
    else
      fun _ ↦ none
  recv r s msgs :=
    if r = s.cfg.label then
      let val := rule s.cfg.inp (s.cfg.allParentUIDs.val.filterMap s.known)
      { s with
        known := fun k ↦ if k = s.cfg.uid then some val else s.known k,
        decision := some val }
    else
      { s with known := mergeTables s.known msgs }
  output s := s.decision.getD (rule s.cfg.inp (s.cfg.allParentUIDs.val.filterMap s.known))

private theorem bniExecProtocol_state_cfg {V I O : Type*} (rule : I → Multiset O → O)
    (G : SimpleGraph V) [G.LocallyFinite] (cfg : V → BNIExecInput I) (r : ℕ) (u : V) :
    ((bniExecProtocol rule).state G cfg r u).cfg = cfg u := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [SleepingProtocol.state_succ]
    set st := (bniExecProtocol rule).state G cfg r u
    split_ifs
    · have hrec : ∀ ms, ((bniExecProtocol rule).recv r st ms).cfg = st.cfg := fun ms ↦ by
        dsimp only [bniExecProtocol]
        split_ifs <;> rfl
      exact (hrec _).trans ih
    · exact ih

/-- Every vertex wakes at most `(cfg u).parentLabels.card + 1` times during `bniExecProtocol`. -/
theorem bniExecProtocol_awakeRounds_le {V I O : Type*} (rule : I → Multiset O → O)
    (G : SimpleGraph V) [G.LocallyFinite] (cfg : V → BNIExecInput I) (R : ℕ) (u : V) :
    (bniExecProtocol rule).awakeRounds G cfg R u ≤ (cfg u).parentLabels.card + 1 := by
  let S : Finset ℕ := insert (cfg u).label (cfg u).parentLabels
  have hle : (bniExecProtocol rule).awakeRounds G cfg R u ≤ S.card := by
    refine SleepingProtocol.awakeRounds_le_card_of_subset _ _ _ _ _ fun r _ haw ↦ ?_
    have hcfg := bniExecProtocol_state_cfg rule G cfg r u
    change decide (r ∈ ((bniExecProtocol rule).state G cfg r u).cfg.parentLabels ∨
      r = ((bniExecProtocol rule).state G cfg r u).cfg.label) = true at haw
    rw [hcfg, decide_eq_true_iff] at haw
    rcases haw with hmem | rfl
    · exact Finset.mem_insert_of_mem hmem
    · exact Finset.mem_insert_self _ _
  exact hle.trans (Finset.card_insert_le _ _)

/-- Build the canonical `BNIExecInput` for vertex `v` from `G`, `μ`, `uid`, and `x`. -/
def mkBNIExecInput {V I : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ uid : V → ℕ) (x : V → I) (v : V) : BNIExecInput I where
  uid := uid v
  label := μ v
  inp := x v
  parentLabels := (greedyMaxParents G μ uid v).image μ
  allParentUIDs := ((G.neighborFinset v).filter fun u ↦ μ u < μ v).image uid

private theorem bniExecProtocol_invariant {V I O : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rule : I → Multiset O → O)
    (μ uid : V → ℕ) (hμ : ∀ a b, G.Adj a b → μ a ≠ μ b) (huid : Function.Injective uid)
    (x : V → I) :
    let sol := evalOLocal rule (orientationOfProperColoring G μ hμ) x
    let cfg := mkBNIExecInput G μ uid x
    ∀ r : ℕ, ∀ v : V,
      let st := (bniExecProtocol rule).state G cfg r v
      (∀ k o, st.known k = some o → ∃ w : V, uid w = k ∧ o = sol w) ∧
      (μ v < r → st.known (uid v) = some (sol v) ∧ st.decision = some (sol v)) ∧
      (∀ w z : V, z ∈ greedyMaxParents G μ uid v →
        (w = z ∨ Relation.TransGen (fun a b ↦ a ∈ greedyMaxParents G μ uid b) w z) →
        μ z < r → st.known (uid w) = some (sol w)) := by
  dsimp only
  set sol := evalOLocal rule (orientationOfProperColoring G μ hμ) x
  set cfg := mkBNIExecInput G μ uid x
  set P := bniExecProtocol rule
  intro r
  induction r with
  | zero =>
    intro v
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ h; cases h
    · intro h; omega
    · intro _ _ _ _ h; omega
  | succ r ih =>
    intro v
    have hcfg_v : (P.state G cfg r v).cfg = cfg v := bniExecProtocol_state_cfg rule G cfg r v
    have h_val_at_label : μ v = r →
        rule (cfg v).inp ((cfg v).allParentUIDs.val.filterMap (P.state G cfg r v).known) =
          sol v := by
      intro hmv
      have hparent_known : ∀ u ∈ (G.neighborFinset v).filter fun u ↦ μ u < μ v,
          (P.state G cfg r v).known (uid u) = some (sol u) := by
        intro u hu
        obtain ⟨hu_nbr, hu_lt⟩ := Finset.mem_filter.1 hu
        have hpath := exists_phiPath_of_lt G hμ huid ((G.mem_neighborFinset v u).1 hu_nbr) hu_lt
        cases hpath with
        | single hpar =>
          exact (ih v).2.2 u u hpar (Or.inl rfl)
            (hmv ▸ (greedyMaxParents_subset G huid hpar).2)
        | @tail z _ hpath_uz hz_par =>
          exact (ih v).2.2 u z hz_par (Or.inr hpath_uz)
            (hmv ▸ (greedyMaxParents_subset G huid hz_par).2)
      have hfm : (cfg v).allParentUIDs.val.filterMap (P.state G cfg r v).known =
          ((G.neighborFinset v).filter fun u ↦ μ u < μ v).val.map sol := by
        change (((G.neighborFinset v).filter fun u ↦ μ u < μ v).image uid).val.filterMap
            (P.state G cfg r v).known = _
        have hinj : Set.InjOn uid (((G.neighborFinset v).filter fun u ↦ μ u < μ v) : Set V) :=
          fun a _ b _ h ↦ huid h
        rw [Finset.image_val_of_injOn hinj, Multiset.filterMap_map]
        have hcongr : ∀ u ∈ ((G.neighborFinset v).filter fun u ↦ μ u < μ v).val,
            (P.state G cfg r v).known (uid u) = some (sol u) := fun u hu ↦ hparent_known u hu
        have hmap_some : Multiset.filterMap ((P.state G cfg r v).known ∘ uid)
            ((G.neighborFinset v).filter fun u ↦ μ u < μ v).val =
            Multiset.filterMap (fun u ↦ some (sol u))
              ((G.neighborFinset v).filter fun u ↦ μ u < μ v).val := by
          have : ∀ (m : Multiset V) (f g : V → Option O), (∀ u ∈ m, f u = g u) →
              m.filterMap f = m.filterMap g := fun m f g hfg ↦ by
            induction m using Quotient.inductionOn with
            | _ l =>
              change Multiset.ofList (l.filterMap f) = Multiset.ofList (l.filterMap g)
              congr 1
              induction l with
              | nil => rfl
              | cons a t iht =>
                rw [List.filterMap_cons, List.filterMap_cons,
                  hfg a (List.mem_cons_self ..),
                  iht fun u hu ↦ hfg u (List.mem_cons_of_mem _ hu)]
          exact this _ _ _ hcongr
        rw [hmap_some]
        exact congrFun (Multiset.filterMap_eq_map sol) _
      rw [hfm]
      exact (evalOLocal_orientationOfProperColoring G rule μ hμ x v).symm
    -- Soundness of messages sent by every neighbor `z` at round `r`
    have hsend_sound : ∀ z : V, ∀ k o, P.send r (P.state G cfg r z) k = some o →
        ∃ w : V, uid w = k ∧ o = sol w := by
      intro z k o hso
      have hcfg_z := bniExecProtocol_state_cfg rule G cfg r z
      change (if r = (P.state G cfg r z).cfg.label then _ else fun _ ↦ none) k = some o at hso
      rw [hcfg_z] at hso
      by_cases hrz : r = (cfg z).label
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hrz)] at hso
        by_cases hkz : k = (cfg z).uid
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hkz)] at hso
          have hso' : rule (cfg z).inp
              ((cfg z).allParentUIDs.val.filterMap (P.state G cfg r z).known) = o :=
            Option.some.inj hso
          refine ⟨z, hkz.symm, ?_⟩
          have hval_z : rule (cfg z).inp
              ((cfg z).allParentUIDs.val.filterMap (P.state G cfg r z).known) = sol z := by
            have hparent_z : ∀ u ∈ (G.neighborFinset z).filter fun u ↦ μ u < μ z,
                (P.state G cfg r z).known (uid u) = some (sol u) := by
              intro u hu
              obtain ⟨hu_nbr, hu_lt⟩ := Finset.mem_filter.1 hu
              have hpath := exists_phiPath_of_lt G hμ huid ((G.mem_neighborFinset z u).1 hu_nbr)
                hu_lt
              cases hpath with
              | single hpar =>
                exact (ih z).2.2 u u hpar (Or.inl rfl)
                  (hrz ▸ (greedyMaxParents_subset G huid hpar).2)
              | @tail y _ hpath_uy hy_par =>
                exact (ih z).2.2 u y hy_par (Or.inr hpath_uy)
                  (hrz ▸ (greedyMaxParents_subset G huid hy_par).2)
            have hfm : (cfg z).allParentUIDs.val.filterMap (P.state G cfg r z).known =
                ((G.neighborFinset z).filter fun u ↦ μ u < μ z).val.map sol := by
              change (((G.neighborFinset z).filter fun u ↦ μ u < μ z).image uid).val.filterMap
                  (P.state G cfg r z).known = _
              have hinj : Set.InjOn uid (((G.neighborFinset z).filter fun u ↦ μ u < μ z) : Set V) :=
                fun a _ b _ h ↦ huid h
              rw [Finset.image_val_of_injOn hinj, Multiset.filterMap_map]
              have hcongr : ∀ (m : Multiset V) (f g : V → Option O), (∀ u ∈ m, f u = g u) →
                  m.filterMap f = m.filterMap g := fun m f g hfg ↦ by
                induction m using Quotient.inductionOn with
                | _ l =>
                  change Multiset.ofList (l.filterMap f) = Multiset.ofList (l.filterMap g)
                  congr 1
                  induction l with
                  | nil => rfl
                  | cons a t iht =>
                    rw [List.filterMap_cons, List.filterMap_cons,
                      hfg a (List.mem_cons_self ..),
                      iht fun u hu ↦ hfg u (List.mem_cons_of_mem _ hu)]
              exact (hcongr _ _ (fun u ↦ some (sol u)) fun u hu ↦ hparent_z u hu).trans
                (congrFun (Multiset.filterMap_eq_map sol) _)
            rw [hfm]
            exact (evalOLocal_orientationOfProperColoring G rule μ hμ x z).symm
          exact hso'.symm.trans hval_z
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hkz)] at hso
          exact (ih z).1 k o hso
      · simp only [hrz, ↓reduceIte] at hso
        cases hso
    rw [SleepingProtocol.state_succ]
    by_cases hrv : r = μ v
    · -- `v` computes its own decision at round `r = μ v`
      have haw : P.isAwake r (P.state G cfg r v) = true := by
        change decide (r ∈ (P.state G cfg r v).cfg.parentLabels ∨
          r = (P.state G cfg r v).cfg.label) = true
        rw [hcfg_v]
        exact decide_eq_true (Or.inr hrv)
      simp only [haw, ↓reduceIte]
      have hrec : ∀ ms, P.recv r (P.state G cfg r v) ms =
          { P.state G cfg r v with
            known := fun k ↦ if k = uid v then some (sol v) else (P.state G cfg r v).known k,
            decision := some (sol v) } := fun ms ↦ by
        change (if r = (P.state G cfg r v).cfg.label then _ else _) = _
        have hcond : r = (P.state G cfg r v).cfg.label := hcfg_v.symm ▸ hrv
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        have hv_eq := h_val_at_label hrv.symm
        change { P.state G cfg r v with
            known := fun k ↦ if k = (P.state G cfg r v).cfg.uid then
              some (rule (P.state G cfg r v).cfg.inp
                ((P.state G cfg r v).cfg.allParentUIDs.val.filterMap (P.state G cfg r v).known))
              else (P.state G cfg r v).known k,
            decision := some (rule (P.state G cfg r v).cfg.inp
              ((P.state G cfg r v).cfg.allParentUIDs.val.filterMap
                (P.state G cfg r v).known)) } = _
        rw [hcfg_v, hv_eq]
        rfl
      rw [hrec]
      refine ⟨?_, ?_, ?_⟩
      · intro k o ho
        dsimp only at ho
        by_cases hkv : k = uid v
        · simp only [hkv, ↓reduceIte, Option.some.injEq] at ho
          exact ⟨v, hkv.symm, ho.symm⟩
        · simp only [hkv, ↓reduceIte] at ho
          exact (ih v).1 k o ho
      · intro _
        exact ⟨by simp, rfl⟩
      · intro w z hz hpath hmz
        dsimp only
        have hz_lt : μ z < r := hrv ▸ (greedyMaxParents_subset G huid hz).2
        by_cases hwv : uid w = uid v
        · have hweq : w = v := huid hwv
          simp only [hweq, ↓reduceIte]
        · simp only [hwv, ↓reduceIte]
          exact (ih v).2.2 w z hz hpath hz_lt
    · -- `r ≠ μ v`: either `v` wakes to listen for a `φ`-parent, or `v` stays asleep
      by_cases haw : P.isAwake r (P.state G cfg r v) = true
      · simp only [haw, ↓reduceIte]
        set msgs := ((G.neighborFinset v).filter fun z ↦ P.isAwake r (P.state G cfg r z)).val.map
          fun z ↦ P.send r (P.state G cfg r z)
        have hrec : P.recv r (P.state G cfg r v) msgs =
            { P.state G cfg r v with known := mergeTables (P.state G cfg r v).known msgs } := by
          change (if r = (P.state G cfg r v).cfg.label then _ else _) = _
          have hcond : r ≠ (P.state G cfg r v).cfg.label := hcfg_v.symm ▸ hrv
          rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
        rw [hrec]
        have hagree : ∀ k o₁ o₂,
            ((P.state G cfg r v).known k = some o₁ ∨ ∃ f ∈ msgs, f k = some o₁) →
            ((P.state G cfg r v).known k = some o₂ ∨ ∃ f ∈ msgs, f k = some o₂) →
            o₁ = o₂ := by
          intro k o₁ o₂ h1 h2
          have hget : ∀ o, ((P.state G cfg r v).known k = some o ∨ ∃ f ∈ msgs, f k = some o) →
              ∃ w : V, uid w = k ∧ o = sol w := by
            rintro o (hb | ⟨f, hf, hfk⟩)
            · exact (ih v).1 k o hb
            · obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hf
              exact hsend_sound z k o hfk
          obtain ⟨w₁, hw₁, rfl⟩ := hget o₁ h1
          obtain ⟨w₂, hw₂, rfl⟩ := hget o₂ h2
          rw [huid (hw₁.trans hw₂.symm)]
        refine ⟨?_, ?_, ?_⟩
        · intro k o ho
          dsimp only at ho
          rcases mergeTables_sound _ _ ho with hb | ⟨f, hf, hfk⟩
          · exact (ih v).1 k o hb
          · obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hf
            exact hsend_sound z k o hfk
        · intro hmv
          have hmv_lt : μ v < r := by omega
          exact ⟨mergeTables_of_base _ _ ((ih v).2.1 hmv_lt).1, ((ih v).2.1 hmv_lt).2⟩
        · intro w z hz hpath hmz
          dsimp only
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hmz) with hlt_z | heq_z
          · exact mergeTables_of_base _ _ ((ih v).2.2 w z hz hpath hlt_z)
          · -- `μ z = r`: `z` is awake and broadcasts `sol w` in round `r`!
            refine mergeTables_of_mem _ _ hagree ?_
            have hz_aw : P.isAwake r (P.state G cfg r z) = true := by
              change decide (r ∈ (P.state G cfg r z).cfg.parentLabels ∨
                r = (P.state G cfg r z).cfg.label) = true
              rw [bniExecProtocol_state_cfg]
              exact decide_eq_true (Or.inr heq_z.symm)
            have hz_in : P.send r (P.state G cfg r z) ∈ msgs := by
              refine Multiset.mem_map.2 ⟨z, Finset.mem_filter.2
                ⟨(G.mem_neighborFinset v z).2 (greedyMaxParents_subset G huid hz).1, hz_aw⟩, rfl⟩
            refine ⟨P.send r (P.state G cfg r z), hz_in, ?_⟩
            have hcfg_z : (P.state G cfg r z).cfg = cfg z :=
              bniExecProtocol_state_cfg rule G cfg r z
            change (if r = (P.state G cfg r z).cfg.label then
              fun k ↦ if k = (P.state G cfg r z).cfg.uid then
                some (rule (P.state G cfg r z).cfg.inp
                  ((P.state G cfg r z).cfg.allParentUIDs.val.filterMap (P.state G cfg r z).known))
              else (P.state G cfg r z).known k
              else fun _ ↦ none) (uid w) = some (sol w)
            rw [hcfg_z]
            have hrz' : r = (cfg z).label := heq_z.symm
            split_ifs
            dsimp only
            rcases hpath with rfl | htrans
            · simp only [cfg, mkBNIExecInput, ↓reduceIte]
              congr 1
              -- `rule ... = sol w` at round `r = μ w`
              have hpw : ∀ u ∈ (G.neighborFinset w).filter fun u ↦ μ u < μ w,
                  (P.state G cfg r w).known (uid u) = some (sol u) := by
                intro u hu
                obtain ⟨hu_nbr, hu_lt⟩ := Finset.mem_filter.1 hu
                have hpt := exists_phiPath_of_lt G hμ huid
                  ((G.mem_neighborFinset w u).1 hu_nbr) hu_lt
                cases hpt with
                | single hpar =>
                  exact (ih w).2.2 u u hpar (Or.inl rfl)
                    (heq_z ▸ (greedyMaxParents_subset G huid hpar).2)
                | @tail y _ hpy hy =>
                  exact (ih w).2.2 u y hy (Or.inr hpy)
                    (heq_z ▸ (greedyMaxParents_subset G huid hy).2)
              have hfm : (((G.neighborFinset w).filter fun u ↦ μ u < μ w).image uid).val.filterMap
                  (P.state G cfg r w).known =
                  ((G.neighborFinset w).filter fun u ↦ μ u < μ w).val.map sol := by
                have hinj : Set.InjOn uid
                    (((G.neighborFinset w).filter fun u ↦ μ u < μ w) : Set V) :=
                  fun a _ b _ h ↦ huid h
                rw [Finset.image_val_of_injOn hinj, Multiset.filterMap_map]
                have hcongr : ∀ (m : Multiset V) (f g : V → Option O), (∀ u ∈ m, f u = g u) →
                    m.filterMap f = m.filterMap g := fun m f g hfg ↦ by
                  induction m using Quotient.inductionOn with
                  | _ l =>
                    change Multiset.ofList (l.filterMap f) = Multiset.ofList (l.filterMap g)
                    congr 1
                    induction l with
                    | nil => rfl
                    | cons a t iht =>
                      rw [List.filterMap_cons, List.filterMap_cons,
                        hfg a (List.mem_cons_self ..),
                        iht fun u hu ↦ hfg u (List.mem_cons_of_mem _ hu)]
                exact (hcongr _ _ (fun u ↦ some (sol u)) fun u hu ↦ hpw u hu).trans
                  (congrFun (Multiset.filterMap_eq_map sol) _)
              rw [hfm]
              exact (evalOLocal_orientationOfProperColoring G rule μ hμ x w).symm
            · -- `w` strictly precedes `z` in `TransGen phiParent`, so `z` already knows `sol w`!
              have hne_wz : uid w ≠ uid z := by
                intro heq
                have hweq : w = z := huid heq
                subst hweq
                have hlt_loop : ∀ a b : V,
                    Relation.TransGen (fun x y ↦ x ∈ greedyMaxParents G μ uid y) a b →
                    μ a < μ b := by
                  intro a b h
                  induction h with
                  | single h1 => exact (greedyMaxParents_subset G huid h1).2
                  | tail _ h2 ih' => exact lt_trans ih' (greedyMaxParents_subset G huid h2).2
                exact lt_irrefl (μ w) (hlt_loop w w htrans)
              simp only [cfg, mkBNIExecInput, hne_wz, ↓reduceIte]
              cases htrans with
              | single hpar =>
                exact (ih z).2.2 w w hpar (Or.inl rfl)
                  (heq_z ▸ (greedyMaxParents_subset G huid hpar).2)
              | @tail y _ hwy hyz =>
                exact (ih z).2.2 w y hyz (Or.inr hwy)
                  (heq_z ▸ (greedyMaxParents_subset G huid hyz).2)
      · -- `v` is asleep at round `r`
        have haw_f : P.isAwake r (P.state G cfg r v) = false := by
          cases hb : P.isAwake r (P.state G cfg r v)
          · rfl
          · exact absurd hb haw
        simp only [haw_f, Bool.false_eq_true, ↓reduceIte]
        refine ⟨(ih v).1, fun hmv ↦ (ih v).2.1 (by omega), fun w z hz hpath hmz ↦ ?_⟩
        have hlt_z : μ z < r := by
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hmz) with hlt | heq
          · exact hlt
          · exfalso
            apply haw
            change decide (r ∈ (P.state G cfg r v).cfg.parentLabels ∨
              r = (P.state G cfg r v).cfg.label) = true
            rw [hcfg_v]
            exact decide_eq_true (Or.inl (Finset.mem_image.2 ⟨z, hz, heq⟩))
        exact (ih v).2.2 w z hz hpath hlt_z

/-- **Theorem 4.2 (execution phase, `thm:givenOrient`, `main.tex:238–240`)**: once each vertex knows
its selected `φ`-parents (`mkBNIExecInput`), `bniExecProtocol` solves any O-LOCAL problem
deterministically in at most `neighborhoodIndependence G + 1` (`K + 1`) awake rounds and `L` clock
rounds (for any proper `L`-labeling `μ`). -/
theorem bni_given_orientation_exec.{u} {I O : Type*} (P : OLocalProblem.{u} I O)
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ uid : V → ℕ} {L : ℕ} (hμ : ∀ a b, G.Adj a b → μ a ≠ μ b) (hμL : ∀ v, μ v < L)
    (huid : Function.Injective uid) (x : V → I) :
    P.Valid G x ((bniExecProtocol P.decide).run G (mkBNIExecInput G μ uid x) L) ∧
    (bniExecProtocol P.decide).awakeComplexity G (mkBNIExecInput G μ uid x) L ≤
      neighborhoodIndependence G + 1 := by
  have hrun : (bniExecProtocol P.decide).run G (mkBNIExecInput G μ uid x) L =
      evalOLocal P.decide (orientationOfProperColoring G μ hμ) x := by
    funext v
    rw [SleepingProtocol.run_eq_output_state]
    have hdec := ((bniExecProtocol_invariant G P.decide μ uid hμ huid x L v).2.1 (hμL v)).2
    change ((bniExecProtocol P.decide).state G _ L v).decision.getD _ = _
    rw [hdec]
    rfl
  rw [hrun]
  refine ⟨P.valid_eval G (orientationOfProperColoring G μ hμ) x, ?_⟩
  rw [SleepingProtocol.awakeComplexity_le_iff]
  intro v
  calc _ ≤ (mkBNIExecInput G μ uid x v).parentLabels.card + 1 :=
        bniExecProtocol_awakeRounds_le P.decide G _ L v
    _ ≤ (greedyMaxParents G μ uid v).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ ≤ neighborhoodIndependence G + 1 :=
        Nat.add_le_add_right (card_greedyMaxParents_le G huid v) 1

/-! ### End-to-End 2-Round Setup + Execution Sleeping Protocol (`≤ K + 3` Awake Rounds) -/

/-- State for the 2-round neighborhood-discovery setup protocol (KT0):
Round 0 discovers neighbor `(μ, uid)` pairs; Round 1 discovers neighbor-of-neighbor `(μ, uid)`
pairs so each vertex locally reconstructs `G[N(v)]` and `mkBNIExecInput`. -/
structure BNISetupState (I : Type*) where
  /-- Own `(μ, uid, inp)`. -/
  ownLabel : ℕ
  /-- Own unique ID. -/
  ownUID : ℕ
  /-- Own O-LOCAL input. -/
  ownInp : I
  /-- Neighbor `(μ, uid)` pairs learned in Round 0. -/
  nbrPairs : List (ℕ × ℕ)
  /-- Edges among neighbors (`(uid₁, uid₂)`) learned in Round 1. -/
  nbrEdges : List (ℕ × ℕ)

private def bniSetupBroadcast (I : Type*) :
    Cslib.Distributed.LocalGraph.BroadcastProtocol (ℕ × ℕ × I) (BNISetupState I)
      (ℕ × List (ℕ × ℕ)) (BNIExecInput I) where
  init p := { ownLabel := p.1, ownUID := p.2.1, ownInp := p.2.2, nbrPairs := [], nbrEdges := [] }
  send r s :=
    if r = 0 then (s.ownLabel, [(s.ownLabel, s.ownUID)])
    else (s.ownUID, s.nbrPairs)
  recv r s msgs :=
    if r = 0 then
      let pairs := (msgs.bind fun m ↦ Multiset.ofList m.2).sort pairLex
      { s with nbrPairs := pairs }
    else
      let edges := (msgs.bind fun m ↦
        Multiset.ofList (m.2.map fun q ↦ (m.1, q.2))).sort pairLex
      { s with nbrEdges := edges }
  output s :=
    let adj : ℕ → ℕ → Bool := fun a b ↦
      decide ((a, b) ∈ s.nbrEdges ∨ (b, a) ∈ s.nbrEdges)
    let selUIDs := localGreedyParents s.ownLabel s.nbrPairs adj
    let parLabels := (s.nbrPairs.filter fun p ↦ decide (p.2 ∈ selUIDs)).map Prod.fst
    let allUIDs := (s.nbrPairs.filter fun p ↦ decide (p.1 < s.ownLabel)).map Prod.snd
    { uid := s.ownUID
      label := s.ownLabel
      inp := s.ownInp
      parentLabels := parLabels.toFinset
      allParentUIDs := allUIDs.toFinset }

/-- 2-round always-awake setup protocol that discovers `G[N(v)]` and outputs `BNIExecInput I`. -/
def bniSetupProtocol (I : Type*) :
    SleepingProtocol (ℕ × ℕ × I) (BNISetupState I) (ℕ × List (ℕ × ℕ)) (BNIExecInput I) :=
  SleepingProtocol.ofBroadcast (bniSetupBroadcast I)

private theorem bniSetupProtocol_run_eq {V I : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (μ uid : V → ℕ) (huid : Function.Injective uid) (x : V → I) (v : V) :
    (bniSetupProtocol I).run G (fun w ↦ (μ w, uid w, x w)) 2 v =
      mkBNIExecInput G μ uid x v := by
  let B := bniSetupBroadcast I
  have hrun_B : (bniSetupProtocol I).run G (fun w ↦ (μ w, uid w, x w)) 2 v =
      B.output (B.state G (fun w ↦ (μ w, uid w, x w)) 2 v) := by
    rw [bniSetupProtocol, SleepingProtocol.ofBroadcast_run]
    rfl
  rw [hrun_B]
  have hst1 : ∀ u : V, B.state G (fun w ↦ (μ w, uid w, x w)) 1 u =
      { ownLabel := μ u
        ownUID := uid u
        ownInp := x u
        nbrPairs := ((G.neighborFinset u).val.map fun w ↦ (μ w, uid w)).sort pairLex
        nbrEdges := [] } := by
    intro u
    rw [Cslib.Distributed.LocalGraph.BroadcastProtocol.state_succ]
    dsimp only [B, bniSetupBroadcast]
    simp only [↓reduceIte]
    congr 1
    have hbind : ∀ s : Multiset V,
        ((s.map fun w ↦ (μ w, [(μ w, uid w)])).bind fun m ↦ Multiset.ofList m.2) =
          s.map fun w ↦ (μ w, uid w) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => rfl
      | cons a t ih =>
        rw [Multiset.map_cons, Multiset.cons_bind, Multiset.map_cons, ih]
        rfl
    exact congrArg (·.sort pairLex) (hbind (G.neighborFinset u).val)
  have hst2 : B.state G (fun w ↦ (μ w, uid w, x w)) 2 v =
      { ownLabel := μ v
        ownUID := uid v
        ownInp := x v
        nbrPairs := ((G.neighborFinset v).val.map fun w ↦ (μ w, uid w)).sort pairLex
        nbrEdges := (((G.neighborFinset v).val.map fun w ↦
            (uid w, ((G.neighborFinset w).val.map fun z ↦ (μ z, uid z)).sort pairLex)).bind
            fun m ↦ Multiset.ofList (m.2.map fun q ↦ (m.1, q.2))).sort pairLex } := by
    rw [Cslib.Distributed.LocalGraph.BroadcastProtocol.state_succ]
    simp_rw [hst1]
    rfl
  rw [hst2]
  set nbrs := ((G.neighborFinset v).val.map fun w ↦ (μ w, uid w)).sort pairLex
  set edges := (((G.neighborFinset v).val.map fun w ↦
      (uid w, ((G.neighborFinset w).val.map fun z ↦ (μ z, uid z)).sort pairLex)).bind
      fun m ↦ Multiset.ofList (m.2.map fun q ↦ (m.1, q.2))).sort pairLex
  -- Show the local adjacency test `adj₁` agrees with the graph adjacency test `adj₂` on all
  -- pairs of UIDs appearing in `nbrs`!
  let adj₁ : ℕ → ℕ → Bool := fun a b ↦ decide ((a, b) ∈ edges ∨ (b, a) ∈ edges)
  let adj₂ : ℕ → ℕ → Bool := fun a b ↦ decide (∃ u w : V, uid u = a ∧ uid w = b ∧ G.Adj u w)
  have hadj_eq : ∀ p ∈ nbrs, ∀ q ∈ nbrs, adj₁ p.2 q.2 = adj₂ p.2 q.2 := by
    intro p hp q hq
    have hp_m : p ∈ (G.neighborFinset v).val.map fun w ↦ (μ w, uid w) := by
      rwa [Multiset.mem_sort] at hp
    have hq_m : q ∈ (G.neighborFinset v).val.map fun w ↦ (μ w, uid w) := by
      rwa [Multiset.mem_sort] at hq
    obtain ⟨u₁, hu₁_nbr, hu₁_eq⟩ := Multiset.mem_map.1 hp_m
    obtain ⟨u₂, hu₂_nbr, hu₂_eq⟩ := Multiset.mem_map.1 hq_m
    have hp2 : p.2 = uid u₁ := (congrArg Prod.snd hu₁_eq).symm
    have hq2 : q.2 = uid u₂ := (congrArg Prod.snd hu₂_eq).symm
    rw [hp2, hq2]
    simp only [adj₁, adj₂, decide_eq_decide]
    constructor
    · rintro (h | h)
      · rw [Multiset.mem_sort, Multiset.mem_bind] at h
        obtain ⟨m, hm_map, hm_mem⟩ := h
        obtain ⟨w, _, rfl⟩ := Multiset.mem_map.1 hm_map
        rw [Multiset.mem_coe, List.mem_map] at hm_mem
        obtain ⟨r, hr_sort, hr_pair⟩ := hm_mem
        have hr_m : r ∈ (G.neighborFinset w).val.map fun z ↦ (μ z, uid z) := by
          rwa [Multiset.mem_sort] at hr_sort
        obtain ⟨z, hz_nbr, hz_eq⟩ := Multiset.mem_map.1 hr_m
        have hwu₁ : uid w = uid u₁ := congrArg Prod.fst hr_pair
        have hzu₂ : uid z = uid u₂ := (congrArg Prod.snd hz_eq).trans (congrArg Prod.snd hr_pair)
        exact ⟨w, z, hwu₁, hzu₂, (G.mem_neighborFinset w z).1 hz_nbr⟩
      · rw [Multiset.mem_sort, Multiset.mem_bind] at h
        obtain ⟨m, hm_map, hm_mem⟩ := h
        obtain ⟨w, _, rfl⟩ := Multiset.mem_map.1 hm_map
        rw [Multiset.mem_coe, List.mem_map] at hm_mem
        obtain ⟨r, hr_sort, hr_pair⟩ := hm_mem
        have hr_m : r ∈ (G.neighborFinset w).val.map fun z ↦ (μ z, uid z) := by
          rwa [Multiset.mem_sort] at hr_sort
        obtain ⟨z, hz_nbr, hz_eq⟩ := Multiset.mem_map.1 hr_m
        have hwu₂ : uid w = uid u₂ := congrArg Prod.fst hr_pair
        have hzu₁ : uid z = uid u₁ := (congrArg Prod.snd hz_eq).trans (congrArg Prod.snd hr_pair)
        exact ⟨z, w, hzu₁, hwu₂, ((G.mem_neighborFinset w z).1 hz_nbr).symm⟩
    · rintro ⟨a, b, ha, hb, hab⟩
      have hau₁ : a = u₁ := huid ha
      have hbu₂ : b = u₂ := huid hb
      subst hau₁; subst hbu₂
      left
      rw [Multiset.mem_sort, Multiset.mem_bind]
      refine ⟨(uid a, ((G.neighborFinset a).val.map fun z ↦ (μ z, uid z)).sort _),
        Multiset.mem_map.2 ⟨a, hu₁_nbr, rfl⟩, ?_⟩
      rw [Multiset.mem_coe, List.mem_map]
      refine ⟨(μ b, uid b), ?_, rfl⟩
      rw [Multiset.mem_sort]
      exact Multiset.mem_map.2 ⟨b, (G.mem_neighborFinset a b).2 hab, rfl⟩
  -- Hence `localGreedyParents (μ v) nbrs adj₁ = localGreedyParents (μ v) nbrs adj₂`
  have hsel_eq : localGreedyParents (μ v) nbrs adj₁ = localGreedyParents (μ v) nbrs adj₂ := by
    unfold localGreedyParents
    set cands := (nbrs.filter fun p ↦ decide (p.1 < μ v)).mergeSort (fun p q ↦ descPairLE p q)
    have hcands_sub : ∀ p ∈ cands, p ∈ nbrs := fun p hp ↦
      (List.mem_filter.1 ((List.mergeSort_perm _ _).mem_iff.1 hp)).1
    have hfold_eq : ∀ (l : List (ℕ × ℕ)) (acc : List ℕ),
        (∀ p ∈ l, p ∈ nbrs) → (∀ w ∈ acc, ∃ q ∈ nbrs, q.2 = w) →
        greedyIndepFold adj₁ l acc = greedyIndepFold adj₂ l acc := by
      intro l
      induction l with
      | nil => intro _ _ _; rfl
      | cons p rest ih =>
        intro acc hl hacc
        unfold greedyIndepFold
        have hp_nbr : p ∈ nbrs := hl p (List.mem_cons_self ..)
        have hall_eq : (acc.all fun w ↦ !adj₁ p.2 w) = (acc.all fun w ↦ !adj₂ p.2 w) := by
          clear ih
          induction acc with
          | nil => rfl
          | cons w t iht =>
            rw [List.all_cons, List.all_cons]
            obtain ⟨q, hq_nbr, rfl⟩ := hacc w (List.mem_cons_self ..)
            rw [hadj_eq p hp_nbr q hq_nbr,
              iht fun z hz ↦ hacc z (List.mem_cons_of_mem _ hz)]
        rw [hall_eq]
        split_ifs
        · refine ih (p.2 :: acc) (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) fun w hw ↦ ?_
          rcases List.mem_cons.1 hw with rfl | hw'
          · exact ⟨p, hp_nbr, rfl⟩
          · exact hacc w hw'
        · exact ih acc (fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)) hacc
    dsimp only
    rw [hfold_eq cands [] hcands_sub (fun _ h ↦ by cases h)]
  -- Conclude equality of all fields of `BNIExecInput`
  dsimp only [B, bniSetupBroadcast, mkBNIExecInput]
  congr 1
  · rw [hsel_eq]
    ext k
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
      Finset.mem_image, greedyMaxParents, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hp_nbr, hp_sel⟩, rfl⟩
      have hp_m : p ∈ (G.neighborFinset v).val.map fun w ↦ (μ w, uid w) := by
        rwa [Multiset.mem_sort] at hp_nbr
      obtain ⟨w, hw_nbr, hw_eq⟩ := Multiset.mem_map.1 hp_m
      have hp1 : p.1 = μ w := (congrArg Prod.fst hw_eq).symm
      have hp2 : p.2 = uid w := (congrArg Prod.snd hw_eq).symm
      exact ⟨w, ⟨hw_nbr, hp2 ▸ hp_sel⟩, hp1.symm⟩
    · rintro ⟨w, ⟨hw_nbr, hw_sel⟩, rfl⟩
      refine ⟨(μ w, uid w), ⟨?_, hw_sel⟩, rfl⟩
      rw [Multiset.mem_sort]
      exact Multiset.mem_map.2 ⟨w, hw_nbr, rfl⟩
  · ext k
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
      Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hp_nbr, hp_lt⟩, rfl⟩
      have hp_m : p ∈ (G.neighborFinset v).val.map fun w ↦ (μ w, uid w) := by
        rwa [Multiset.mem_sort] at hp_nbr
      obtain ⟨w, hw_nbr, hw_eq⟩ := Multiset.mem_map.1 hp_m
      have hp1 : p.1 = μ w := (congrArg Prod.fst hw_eq).symm
      have hp2 : p.2 = uid w := (congrArg Prod.snd hw_eq).symm
      exact ⟨w, ⟨hw_nbr, hp1 ▸ hp_lt⟩, hp2.symm⟩
    · rintro ⟨w, ⟨hw_nbr, hw_lt⟩, rfl⟩
      refine ⟨(μ w, uid w), ⟨?_, hw_lt⟩, rfl⟩
      rw [Multiset.mem_sort]
      exact Multiset.mem_map.2 ⟨w, hw_nbr, rfl⟩

/-- End-to-end Section 4 sleeping protocol (2 setup rounds + execution phase). -/
noncomputable def bniFullProtocol {I O : Type*} (rule : I → Multiset O → O) :=
  (bniSetupProtocol I).seq 2 (bniExecProtocol rule)

/-- **Theorem 4.2 (end-to-end, `thm:givenOrient`, `main.tex:238–240`)**: given a proper
`L`-labeling `μ` and unique IDs `uid`, `bniFullProtocol` solves any O-LOCAL problem
deterministically in `L + 2` clock rounds and at most `neighborhoodIndependence G + 3` (`K + 3`)
awake rounds (`2` setup rounds to discover `G[N(v)]`, plus at most `K + 1` execution rounds). -/
theorem bni_given_orientation_full.{u} {I O : Type*} (P : OLocalProblem.{u} I O)
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {μ uid : V → ℕ} {L : ℕ} (hμ : ∀ a b, G.Adj a b → μ a ≠ μ b) (hμL : ∀ v, μ v < L)
    (huid : Function.Injective uid) (x : V → I) :
    P.Valid G x ((bniFullProtocol P.decide).run G (fun w ↦ (μ w, uid w, x w)) (2 + L)) ∧
    (bniFullProtocol P.decide).awakeComplexity G (fun w ↦ (μ w, uid w, x w)) (2 + L) ≤
      neighborhoodIndependence G + 3 := by
  have hsetup : (bniSetupProtocol I).run G (fun w ↦ (μ w, uid w, x w)) 2 =
      mkBNIExecInput G μ uid x :=
    funext (bniSetupProtocol_run_eq G μ uid huid x)
  have hrun : (bniFullProtocol P.decide).run G (fun w ↦ (μ w, uid w, x w)) (2 + L) =
      (bniExecProtocol P.decide).run G (mkBNIExecInput G μ uid x) L := by
    funext v
    rw [bniFullProtocol, SleepingProtocol.seq_run, hsetup]
  have hexec := bni_given_orientation_exec P G hμ hμL huid x
  refine ⟨hrun ▸ hexec.1, ?_⟩
  have hseq := (bniSetupProtocol I).seq_awakeComplexity_le 2 (bniExecProtocol P.decide)
    G (fun w ↦ (μ w, uid w, x w)) L
  rw [hsetup] at hseq
  have h2 : (bniSetupProtocol I).awakeComplexity G (fun w ↦ (μ w, uid w, x w)) 2 ≤ 2 :=
    SleepingProtocol.awakeComplexity_le_clock _ _ _ _
  have := hexec.2
  change ((bniSetupProtocol I).seq 2 (bniExecProtocol P.decide)).awakeComplexity _ _ _ ≤ _
  omega

/-- **Theorem 4.3 (`thm:main`, `main.tex:244–246`)**: orienting edges by unique vertex IDs
`uid : V → ℕ` (`< C`), any O-LOCAL problem is solved deterministically in `C + 2` clock rounds and
at most `neighborhoodIndependence G + 3` (`K + 3`) awake rounds. -/
theorem bni_main.{u} {I O : Type*} (P : OLocalProblem.{u} I O)
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {uid : V → ℕ} {C : ℕ} (huid : Function.Injective uid) (hC : ∀ v, uid v < C) (x : V → I) :
    let prot := (bniFullProtocol P.decide).comapInput (fun p : ℕ × I ↦ (p.1, p.1, p.2))
    P.Valid G x (prot.run G (fun w ↦ (uid w, x w)) (2 + C)) ∧
    prot.awakeComplexity G (fun w ↦ (uid w, x w)) (2 + C) ≤
      neighborhoodIndependence G + 3 := by
  have hμ : ∀ a b, G.Adj a b → uid a ≠ uid b := fun a b hab heq ↦ hab.ne (huid heq)
  dsimp only
  have hrun : ((bniFullProtocol P.decide).comapInput (fun p : ℕ × I ↦ (p.1, p.1, p.2))).run G
      (fun w ↦ (uid w, x w)) (2 + C) =
      (bniFullProtocol P.decide).run G (fun w ↦ (uid w, uid w, x w)) (2 + C) :=
    funext fun u ↦ SleepingProtocol.comapInput_run _ _ G _ _ u
  rw [hrun, SleepingProtocol.comapInput_awakeComplexity]
  exact bni_given_orientation_full P G hμ hC huid x

/-- **Corollary 4.4 (`main.tex:248–250`)**: on any family of graphs with neighborhood independence
bounded by a constant `K`, any O-LOCAL problem is solved deterministically in constant (`K + 3`)
awake rounds. -/
theorem bni_const_awake_corollary.{u} {I O : Type*} (P : OLocalProblem.{u} I O) (K : ℕ) :
    ∃ A : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {uid : V → ℕ} {C : ℕ}, neighborhoodIndependence G ≤ K →
      Function.Injective uid → (∀ v, uid v < C) → ∀ (x : V → I),
      let prot := (bniFullProtocol P.decide).comapInput (fun p : ℕ × I ↦ (p.1, p.1, p.2))
      P.Valid G x (prot.run G (fun w ↦ (uid w, x w)) (2 + C)) ∧
      prot.awakeComplexity G (fun w ↦ (uid w, x w)) (2 + C) ≤ A := by
  refine ⟨K + 3, fun G _ uid C hK huid hC x ↦ ?_⟩
  have h := bni_main P G huid hC x
  exact ⟨h.1, h.2.trans (Nat.add_le_add_right hK 3)⟩

/-! ### Corollary 4.5: Linial + Section 4 Trade-Off -/

/-- **Corollary 4.5 (repaired from `main.tex:255–260`)**: composing Linial's `O(Δ²)`-coloring
(`2 * log* C + 4` rounds, `576 * (Δ + 1)²` colors) with `bniFullProtocol` solves any O-LOCAL
problem in at most `K + 2 * Nat.logStar C + 7` (`O(K + log* C)`) awake rounds and
`2 * Nat.logStar C + 6 + 576 * (Δ + 1)²` (`O(Δ² + log* C)`) clock rounds. -/
theorem bni_linial_tradeoff.{u} {I O : Type*} (P : OLocalProblem.{u} I O) (Δ C : ℕ) :
    let R_lin := defectiveColoringRounds C
    let L := 576 * (Δ + 1) ^ 2
    let R := R_lin + (2 + L)
    let prot :=
      ((linialColoringProtocol Δ C).comapInput (Prod.fst : ℕ × I → ℕ)).keepInput.seq R_lin
        ((bniFullProtocol P.decide).comapInput fun p : (ℕ × I) × ℕ ↦ (p.2, p.1.1, p.1.2))
    R = 2 * Nat.logStar C + 6 + 576 * (Δ + 1) ^ 2 ∧
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {uid : V → ℕ}, (∀ u, G.degree u ≤ Δ) → Function.Injective uid → (∀ v, uid v < C) →
      ∀ (x : V → I),
        P.Valid G x (prot.run G (fun w ↦ (uid w, x w)) R) ∧
        prot.awakeComplexity G (fun w ↦ (uid w, x w)) R ≤
          neighborhoodIndependence G + 2 * Nat.logStar C + 7 := by
  intro R_lin L R prot
  refine ⟨by change 2 * Nat.logStar C + 4 + (2 + 576 * (Δ + 1) ^ 2) = _; omega,
    fun G _ uid hdeg huid hC x ↦ ?_⟩
  have hprop_uid : ∀ u v, G.Adj u v → uid u ≠ uid v := fun u v huv heq ↦ huv.ne (huid heq)
  have hlin := linialColoring_spec G hdeg hprop_uid hC
  set c := (linialColoringProtocol Δ C).run G uid R_lin
  have hstep1 : (((linialColoringProtocol Δ C).comapInput (Prod.fst : ℕ × I → ℕ)).keepInput).run G
      (fun w ↦ (uid w, x w)) R_lin = fun w ↦ ((uid w, x w), c w) := by
    funext w
    simp [SleepingProtocol.keepInput_run, SleepingProtocol.comapInput_run, Function.comp_def, c]
  have hrun : prot.run G (fun w ↦ (uid w, x w)) R =
      (bniFullProtocol P.decide).run G (fun w ↦ (c w, uid w, x w)) (2 + L) := by
    funext w
    change (((linialColoringProtocol Δ C).comapInput Prod.fst).keepInput.seq R_lin _).run G
      (fun w ↦ (uid w, x w)) (R_lin + (2 + L)) w = _
    rw [SleepingProtocol.seq_run, hstep1, SleepingProtocol.comapInput_run]
    rfl
  have hbni := bni_given_orientation_full P G hlin.1 hlin.2.1 huid x
  refine ⟨hrun ▸ hbni.1, ?_⟩
  have hseq := SleepingProtocol.seq_awakeComplexity_le
    (((linialColoringProtocol Δ C).comapInput (Prod.fst : ℕ × I → ℕ)).keepInput) R_lin
    ((bniFullProtocol P.decide).comapInput fun p : (ℕ × I) × ℕ ↦ (p.2, p.1.1, p.1.2))
    G (fun w ↦ (uid w, x w)) (2 + L)
  rw [hstep1, SleepingProtocol.keepInput_awakeComplexity,
    SleepingProtocol.comapInput_awakeComplexity,
    SleepingProtocol.comapInput_awakeComplexity] at hseq
  have hlin_aw : (linialColoringProtocol Δ C).awakeComplexity G uid R_lin ≤
      2 * Nat.logStar C + 4 := hlin.2.2
  have hbni_aw : (bniFullProtocol P.decide).awakeComplexity G (fun w ↦ (c w, uid w, x w)) (2 + L) ≤
      neighborhoodIndependence G + 3 := hbni.2
  have hseq' : prot.awakeComplexity G (fun w ↦ (uid w, x w)) R ≤
      (linialColoringProtocol Δ C).awakeComplexity G uid R_lin +
        (bniFullProtocol P.decide).awakeComplexity G (fun w ↦ (c w, uid w, x w)) (2 + L) := hseq
  omega

/-- When both neighborhood independence `K` and maximum degree `Δ` are bounded by constants,
`bni_linial_tradeoff` achieves `O(log* C)` awake rounds and `O(log* C)` clock rounds. -/
theorem bni_bounded_degree_logStar_corollary.{u} {I O : Type*}
    (P : OLocalProblem.{u} I O) (K Δ : ℕ) :
    ∃ A B : ℕ, ∀ (C : ℕ), ∃ R : ℕ,
      R ≤ 2 * Nat.logStar C + B ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        {uid : V → ℕ}, neighborhoodIndependence G ≤ K → (∀ u, G.degree u ≤ Δ) →
        Function.Injective uid → (∀ v, uid v < C) → ∀ (x : V → I),
        let prot :=
          ((linialColoringProtocol Δ C).comapInput (Prod.fst : ℕ × I → ℕ)).keepInput.seq
            (defectiveColoringRounds C)
            ((bniFullProtocol P.decide).comapInput fun p : (ℕ × I) × ℕ ↦ (p.2, p.1.1, p.1.2))
        P.Valid G x (prot.run G (fun w ↦ (uid w, x w)) R) ∧
        prot.awakeComplexity G (fun w ↦ (uid w, x w)) R ≤ 2 * Nat.logStar C + A := by
  refine ⟨K + 7, 576 * (Δ + 1) ^ 2 + 6, fun C ↦ ?_⟩
  refine ⟨defectiveColoringRounds C + (2 + 576 * (Δ + 1) ^ 2), ?_, ?_⟩
  · rw [defectiveColoringRounds_eq]; omega
  · intro V _ G _ uid hK hdeg huid hC x
    have h := (bni_linial_tradeoff P Δ C).2 G hdeg huid hC x
    exact ⟨h.1, h.2.trans (by omega)⟩

/-- **Lower bound on coloring-length clock rounds (clarifying Corollary 4.5, `main.tex:255–260`)**:
on the complete graph `K_n` (`n ≥ 2`), `neighborhoodIndependence (⊤ : SimpleGraph (Fin n)) = 1`,
yet any proper `L`-coloring `c : Fin n → ℕ` requires `n ≤ L`, so any orientation-length schedule
spending `≥ L` clock rounds cannot be bounded by `C * (Nat.logStar n + 1)` for any constant `C`. -/
theorem proper_coloring_clock_lower_bound (C : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧
      neighborhoodIndependence (⊤ : SimpleGraph (Fin n)) = 1 ∧
      ∀ (L : ℕ) (c : Fin n → ℕ),
        (∀ u v, (⊤ : SimpleGraph (Fin n)).Adj u v → c u ≠ c v) →
        (∀ u, c u < L) →
        C * (Nat.logStar n + 1) < L := by
  let n := Nat.twoTower (2 * C + 4)
  have hn2 : 2 ≤ n := by
    have : Nat.twoTower 1 = 2 := by simp [Nat.twoTower_succ, Nat.twoTower_zero]
    exact this ▸ Nat.twoTower_monotone (by omega : 1 ≤ 2 * C + 4)
  refine ⟨n, hn2, neighborhoodIndependence_top hn2, fun L c hc hlt ↦ ?_⟩
  have hinj : Function.Injective c := fun a b hab ↦ by
    by_contra hne
    exact hc a b hne hab
  have hcard : n ≤ L := by
    have h1 : (Finset.univ.image c).card = n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsub : Finset.univ.image c ⊆ Finset.range L := by
      intro y hy
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hy
      exact Finset.mem_range.2 (hlt u)
    calc n = (Finset.univ.image c).card := h1.symm
      _ ≤ (Finset.range L).card := Finset.card_le_card hsub
      _ = L := Finset.card_range L
  have hls : Nat.logStar n = 2 * C + 4 := Nat.logStar_twoTower (2 * C + 4)
  have hbig : C * (2 * C + 5) < n := by
    have htw_ge : 2 ^ (2 * C + 4) ≤ n := by
      have h1 : 2 * C + 4 ≤ Nat.twoTower (2 * C + 3) := Nat.lt_twoTower (2 * C + 3)
      have h2 : n = 2 ^ Nat.twoTower (2 * C + 3) := by
        dsimp only [n]
        rw [show 2 * C + 4 = (2 * C + 3) + 1 by omega, Nat.twoTower_succ]
      rw [h2]
      exact Nat.pow_le_pow_right (by omega) h1
    have hpoly : ∀ k : ℕ, k * (2 * k + 5) < 2 ^ (2 * k + 4) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hpow : 2 ^ (2 * (k + 1) + 4) = 4 * 2 ^ (2 * k + 4) := by
          rw [show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by omega, pow_add]
          ring
        have hge16 : 16 ≤ 2 ^ (2 * k + 4) :=
          (by norm_num : 16 = 2 ^ 4) ▸ Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
    exact lt_of_lt_of_le (hpoly C) htw_ge
  rw [hls]
  exact lt_of_lt_of_le hbig hcard

/-- Concrete non-vacuity witness showing the end-to-end Section 4 protocol `bniFullProtocol`
literally spends `K + 3 = 4` awake rounds on a vertex of `K₃` (`K = 1`) — `2` setup rounds plus
`K = 1` parent round plus `1` own-label round. -/
theorem bniFullProtocol_awake_tight_K3 :
    let G : SimpleGraph (Fin 3) := ⊤
    let μ : Fin 3 → ℕ := fun i ↦ i.val
    let uid : Fin 3 → ℕ := fun i ↦ i.val
    let x : Fin 3 → PUnit := fun _ ↦ PUnit.unit
    neighborhoodIndependence G = 1 ∧
    (bniFullProtocol misOLocalProblem.decide).awakeRounds G
        (fun w ↦ (μ w, uid w, x w)) 5 (2 : Fin 3) =
      neighborhoodIndependence G + 3 := by
  dsimp only
  refine ⟨neighborhoodIndependence_top (by omega), ?_⟩
  rw [neighborhoodIndependence_top (by omega)]
  have hsetup : (bniSetupProtocol PUnit).run (⊤ : SimpleGraph (Fin 3))
      (fun w ↦ (w.val, w.val, PUnit.unit)) 2 =
      mkBNIExecInput (⊤ : SimpleGraph (Fin 3)) (fun i ↦ i.val) (fun i ↦ i.val)
        (fun _ ↦ PUnit.unit) :=
    funext (bniSetupProtocol_run_eq (⊤ : SimpleGraph (Fin 3)) _ _ Fin.val_injective _)
  rw [show (5 : ℕ) = 2 + 3 by rfl, bniFullProtocol, SleepingProtocol.seq_awakeRounds, hsetup]
  have h2 : (bniSetupProtocol PUnit).awakeRounds (⊤ : SimpleGraph (Fin 3))
      (fun w ↦ (w.val, w.val, PUnit.unit)) 2 (2 : Fin 3) = 2 := by
    rw [bniSetupProtocol, SleepingProtocol.ofBroadcast_awakeRounds]
  rw [h2]
  -- In `K₃`, vertex `2` selects parent `{1}` (`label = 1`), so it wakes at rounds `1` and `2`
  -- among `{0, 1, 2}`: exactly `2` awake rounds in the execution phase!
  have hpar2 : (mkBNIExecInput (⊤ : SimpleGraph (Fin 3)) (fun i ↦ i.val) (fun i ↦ i.val)
      (fun _ ↦ PUnit.unit) (2 : Fin 3)).parentLabels = {1} := by
    have hdom := greedyMaxParents_dominates (⊤ : SimpleGraph (Fin 3))
      (μ := fun i ↦ i.val) (uid := fun i ↦ i.val)
      (fun a b hab heq ↦ hab (Fin.ext heq)) Fin.val_injective (v := (2 : Fin 3)) (u := (1 : Fin 3))
      (by decide) (by decide)
    have h1_in : (1 : Fin 3) ∈ greedyMaxParents (⊤ : SimpleGraph (Fin 3))
        (fun i ↦ i.val) (fun i ↦ i.val) (2 : Fin 3) := by
      rcases hdom with h | ⟨w, hw, _, hlt⟩
      · exact h
      · have hw_lt := (greedyMaxParents_subset (⊤ : SimpleGraph (Fin 3)) Fin.val_injective hw).2
        omega
    have hcard := card_greedyMaxParents_le (⊤ : SimpleGraph (Fin 3))
      (μ := fun i ↦ i.val) (uid := fun i ↦ i.val) Fin.val_injective (2 : Fin 3)
    rw [neighborhoodIndependence_top (by omega)] at hcard
    have hset : greedyMaxParents (⊤ : SimpleGraph (Fin 3))
        (fun i ↦ i.val) (fun i ↦ i.val) (2 : Fin 3) = {1} := by
      have hsub : ({1} : Finset (Fin 3)) ⊆ greedyMaxParents (⊤ : SimpleGraph (Fin 3))
          (fun i ↦ i.val) (fun i ↦ i.val) (2 : Fin 3) := Finset.singleton_subset_iff.2 h1_in
      exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hcard)).symm
    simp [mkBNIExecInput, hset]
  have haw_exec : (bniExecProtocol misOLocalProblem.decide).awakeRounds (⊤ : SimpleGraph (Fin 3))
      (mkBNIExecInput (⊤ : SimpleGraph (Fin 3)) (fun i ↦ i.val) (fun i ↦ i.val)
        (fun _ ↦ PUnit.unit)) 3 (2 : Fin 3) = 2 := by
    rw [SleepingProtocol.awakeRounds_succ, SleepingProtocol.awakeRounds_succ,
      SleepingProtocol.awakeRounds_succ, SleepingProtocol.awakeRounds_zero]
    have haw : ∀ r, (bniExecProtocol misOLocalProblem.decide).isAwake r
        ((bniExecProtocol misOLocalProblem.decide).state (⊤ : SimpleGraph (Fin 3))
          (mkBNIExecInput (⊤ : SimpleGraph (Fin 3)) (fun i ↦ i.val) (fun i ↦ i.val)
            (fun _ ↦ PUnit.unit)) r (2 : Fin 3)) = decide (r = 1 ∨ r = 2) := fun r ↦ by
      let st := (bniExecProtocol misOLocalProblem.decide).state (⊤ : SimpleGraph (Fin 3))
        (mkBNIExecInput (⊤ : SimpleGraph (Fin 3)) (fun i ↦ i.val) (fun i ↦ i.val)
          (fun _ ↦ PUnit.unit)) r (2 : Fin 3)
      change decide (r ∈ st.cfg.parentLabels ∨ r = st.cfg.label) = _
      have hcfg : st.cfg = mkBNIExecInput (⊤ : SimpleGraph (Fin 3)) (fun i ↦ i.val)
          (fun i ↦ i.val) (fun _ ↦ PUnit.unit) (2 : Fin 3) :=
        bniExecProtocol_state_cfg _ _ _ r (2 : Fin 3)
      rw [hcfg, hpar2]
      simp [mkBNIExecInput]
    rw [haw 0, haw 1, haw 2]
    decide
  omega

end Papers.arxiv_2112_05344

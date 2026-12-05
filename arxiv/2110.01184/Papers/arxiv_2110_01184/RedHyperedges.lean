module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarun Ghosh, Ervin Győri, Judit
   Nagy-György, Addisu Paulos, Chuanqi Xiao, Oscar Zamora, "Book free 3-uniform hypergraphs",
   arXiv:2110.01184v2, https://arxiv.org/abs/2110.01184, DOI:
   https://doi.org/10.1016/j.disc.2023.113828. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01184.Defs
public import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
public import PaperLib.Combinatorics.Hypergraph.Berge
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Red-Rich Hyperedges and Claim 5 for `arxiv-2110.01184`

Upper bound on the number of red-rich hyperedges $H_r = \mathrm{redRichSubhypergraph}(H)$ in a
Berge-$B_k$-free `3`-uniform hypergraph (`main.tex:169-189`, Claim 5):

1. `exists_subset_disjoint_maps_card_ge`: given two maps `e₁, e₂ : V → α` on a finite set `A`
   whose fibers inside `A` each have size at most `2`, there exists `S ⊆ A` with `#A ≤ 2 * #S` on
   which both `e₁` and `e₂` are injective.
2. `two_mul_card_redRich_le_card_redShadow`: double counting red pairs gives
   `2 * #(redRichSubhypergraph H).edges ≤ #(redShadowGraph H).edgeFinset`.
3. `lemma_five_redRich_le` and `lemma_five_redRich_real_le`: if `H` is Berge-$B_k$-free and
   `12 * k < Fintype.card V`, then `8 * #(redRichSubhypergraph H).edges ≤ Fintype.card V ^ 2`, i.e.,
   `(#(redRichSubhypergraph H).edges : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8`.

## Source correspondence

- `main.tex` (`arXiv:2110.01184v2`):
  - `main.tex:169-189` (Claim 5): `exists_subset_disjoint_maps_card_ge`,
    `two_mul_card_redRich_le_card_redShadow`, `lemma_five_redRich_le`, `lemma_five_redRich_real_le`.
-/

public section

open Finset SimpleGraph TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2110_01184

section TwoMatching

private def conflictSet {V α : Type*} [DecidableEq V] [DecidableEq α]
    (A : Finset V) (e₁ e₂ : V → α) (x : V) : Finset V :=
  A.filter fun y ↦ y ≠ x ∧ (e₁ y = e₁ x ∨ e₂ y = e₂ x)

private def matchSet {V α : Type*} [DecidableEq V] [DecidableEq α]
    (A : Finset V) (e : V → α) (x : V) : Finset V :=
  A.filter fun y ↦ y ≠ x ∧ e y = e x

private lemma matchSet_union_matchSet {V α : Type*} [DecidableEq V] [DecidableEq α]
    (A : Finset V) (e₁ e₂ : V → α) (x : V) :
    matchSet A e₁ x ∪ matchSet A e₂ x = conflictSet A e₁ e₂ x := by
  ext y; simp only [mem_union, matchSet, conflictSet, mem_filter]; tauto

private lemma insert_matchSet {V α : Type*} [DecidableEq V] [DecidableEq α]
    {A : Finset V} {e : V → α} {x : V} (hx : x ∈ A) :
    insert x (matchSet A e x) = A.filter fun y ↦ e y = e x := by
  ext y; simp only [mem_insert, matchSet, mem_filter]
  exact ⟨fun h ↦ h.elim (fun hxy ↦ ⟨hxy.symm ▸ hx, congrArg e hxy⟩) (fun ⟨hy, _, he⟩ ↦ ⟨hy, he⟩),
    fun ⟨hy, he⟩ ↦ if h : y = x then Or.inl h else Or.inr ⟨hy, h, he⟩⟩

private lemma card_matchSet_le_one {V α : Type*} [DecidableEq V] [DecidableEq α]
    {A : Finset V} {e : V → α} {x : V} (hx : x ∈ A)
    (h : #(A.filter fun y ↦ e y = e x) ≤ 2) : #(matchSet A e x) ≤ 1 := by
  have hx_not : x ∉ matchSet A e x := by simp [matchSet]
  have hcard : #(insert x (matchSet A e x)) = #(matchSet A e x) + 1 :=
    card_insert_of_notMem hx_not
  rw [insert_matchSet hx] at hcard; omega

private noncomputable def partner {V α : Type*} [DecidableEq V] [DecidableEq α]
    (A : Finset V) (e : V → α) (x : V) : V :=
  if h : (matchSet A e x).Nonempty then h.choose else x

private lemma partner_mem_matchSet {V α : Type*} [DecidableEq V] [DecidableEq α]
    {A : Finset V} {e : V → α} {x : V} (hm : #(matchSet A e x) = 1) :
    partner A e x ∈ matchSet A e x := by
  have hne : (matchSet A e x).Nonempty := card_pos.mp (by omega)
  simp only [partner, hne, ↓reduceDIte]; exact hne.choose_spec

private lemma partner_mem {V α : Type*} [DecidableEq V] [DecidableEq α]
    {A : Finset V} {e : V → α} {x : V} (hm : #(matchSet A e x) = 1) : partner A e x ∈ A :=
  (mem_filter.mp (partner_mem_matchSet hm)).1

private lemma partner_ne {V α : Type*} [DecidableEq V] [DecidableEq α]
    {A : Finset V} {e : V → α} {x : V} (hm : #(matchSet A e x) = 1) : partner A e x ≠ x :=
  (mem_filter.mp (partner_mem_matchSet hm)).2.1

private lemma map_partner {V α : Type*} [DecidableEq V] [DecidableEq α]
    {A : Finset V} {e : V → α} {x : V} (hm : #(matchSet A e x) = 1) :
    e (partner A e x) = e x :=
  (mem_filter.mp (partner_mem_matchSet hm)).2.2

private lemma partner_eq_of_mem {V α : Type*} [DecidableEq V] [DecidableEq α]
    {A : Finset V} {e : V → α} {x y : V} (hm : #(matchSet A e x) = 1)
    (hy : y ∈ A) (hne : y ≠ x) (he : e y = e x) : y = partner A e x :=
  card_le_one.mp hm.le y (mem_filter.mpr ⟨hy, hne, he⟩) (partner A e x) (partner_mem_matchSet hm)

private lemma partner_invol {V α : Type*} [DecidableEq V] [DecidableEq α]
    {A : Finset V} {e : V → α} {x : V} (hx : x ∈ A) (hm : #(matchSet A e x) = 1)
    (hmp : #(matchSet A e (partner A e x)) = 1) : partner A e (partner A e x) = x :=
  (partner_eq_of_mem hmp hx (partner_ne hm).symm (map_partner hm).symm).symm

private lemma map_eq_iff_eq_or_partner {V α : Type*} [DecidableEq V] [DecidableEq α]
    {A : Finset V} {e : V → α} {x y : V} (hm : #(matchSet A e x) = 1) (hy : y ∈ A) :
    e y = e x ↔ y = x ∨ y = partner A e x :=
  ⟨fun he ↦ if h : y = x then Or.inl h else Or.inr (partner_eq_of_mem hm hy h he),
    fun h ↦ h.elim (fun hxy ↦ hxy ▸ rfl) (fun hp ↦ hp ▸ map_partner hm)⟩

private noncomputable def altSeq {V : Type*} (f₁ f₂ : V → V) (x₀ : V) : ℕ → V
  | 0 => x₀
  | n + 1 => if Even n then f₁ (altSeq f₁ f₂ x₀ n) else f₂ (altSeq f₁ f₂ x₀ n)

private lemma altSeq_succ_even {V : Type*} (f₁ f₂ : V → V) (x₀ : V) {n : ℕ} (hn : Even n) :
    altSeq f₁ f₂ x₀ (n + 1) = f₁ (altSeq f₁ f₂ x₀ n) := by simp [altSeq, hn]

private lemma altSeq_succ_odd {V : Type*} (f₁ f₂ : V → V) (x₀ : V) {n : ℕ} (hn : ¬ Even n) :
    altSeq f₁ f₂ x₀ (n + 1) = f₂ (altSeq f₁ f₂ x₀ n) := by simp [altSeq, hn]

private lemma exists_altCycle {V : Type*} {A : Finset V} {f₁ f₂ : V → V} {x₀ : V} (hx₀ : x₀ ∈ A)
    (hf₁_mem : ∀ x ∈ A, f₁ x ∈ A) (hf₂_mem : ∀ x ∈ A, f₂ x ∈ A)
    (hf₁_ne : ∀ x ∈ A, f₁ x ≠ x) (hf₂_ne : ∀ x ∈ A, f₂ x ≠ x)
    (hf₁₂_ne : ∀ x ∈ A, f₁ x ≠ f₂ x)
    (hf₁_invol : ∀ x ∈ A, f₁ (f₁ x) = x) (hf₂_invol : ∀ x ∈ A, f₂ (f₂ x) = x) :
    ∃ t : ℕ, 1 ≤ t ∧
      (∀ a < 2 * t, ∀ b < 2 * t, altSeq f₁ f₂ x₀ a = altSeq f₁ f₂ x₀ b → a = b) ∧
      altSeq f₁ f₂ x₀ (2 * t) = altSeq f₁ f₂ x₀ 0 ∧ ∀ n, altSeq f₁ f₂ x₀ n ∈ A := by
  classical
  let g := altSeq f₁ f₂ x₀
  have hg_even : ∀ n, Even n → g (n + 1) = f₁ (g n) :=
    fun _ hn ↦ altSeq_succ_even f₁ f₂ x₀ hn
  have hg_odd : ∀ n, ¬ Even n → g (n + 1) = f₂ (g n) :=
    fun _ hn ↦ altSeq_succ_odd f₁ f₂ x₀ hn
  have hg_mem : ∀ n, g n ∈ A := by
    intro n; induction n with
    | zero => exact hx₀
    | succ n ih =>
      by_cases hn : Even n
      · rw [hg_even n hn]; exact hf₁_mem _ ih
      · rw [hg_odd n hn]; exact hf₂_mem _ ih
  have hg_ne_succ : ∀ n, g (n + 1) ≠ g n := fun n ↦ by
    by_cases hn : Even n
    · rw [hg_even n hn]; exact hf₁_ne _ (hg_mem n)
    · rw [hg_odd n hn]; exact hf₂_ne _ (hg_mem n)
  have hg_ne_add_two : ∀ n, g (n + 2) ≠ g n := fun n hEq ↦ by
    by_cases hn : Even n
    · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
      have h2 : g (n + 2) = f₂ (f₁ (g n)) := by rw [hg_odd (n + 1) hn1, hg_even n hn]
      exact hf₁₂_ne _ (hg_mem n) (by
        calc f₁ (g n) = f₂ (f₂ (f₁ (g n))) := (hf₂_invol _ (hf₁_mem _ (hg_mem n))).symm
          _ = f₂ (g (n + 2)) := by rw [h2]
          _ = f₂ (g n) := by rw [hEq])
    · have hn1 : Even (n + 1) := by simpa [Nat.even_add_one] using hn
      have h2 : g (n + 2) = f₁ (f₂ (g n)) := by rw [hg_even (n + 1) hn1, hg_odd n hn]
      exact hf₁₂_ne _ (hg_mem n) (by
        calc f₁ (g n) = f₁ (g (n + 2)) := by rw [hEq]
          _ = f₁ (f₁ (f₂ (g n))) := by rw [h2]
          _ = f₂ (g n) := hf₁_invol _ (hf₂_mem _ (hg_mem n)))
  have hex : ∃ j : ℕ, ∃ i < j, g i = g j := by
    have hlt : Fintype.card {x : V // x ∈ A} < Fintype.card (Fin (#A + 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin]; omega
    obtain ⟨a, b, hab, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (#A + 1) ↦ (⟨g k.1, hg_mem k.1⟩ : {x : V // x ∈ A})) hlt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · exact ⟨b.1, a.1, h, congrArg Subtype.val hEq⟩
    · exact ⟨a.1, b.1, h, (congrArg Subtype.val hEq).symm⟩
  let j := Nat.find hex
  obtain ⟨i, hij, hgi⟩ := Nat.find_spec hex
  have hmin : ∀ m < j, ¬ ∃ i' < m, g i' = g m := fun _ hm ↦ Nat.find_min hex hm
  have hpar : Even i ↔ Even j := by
    by_contra hnp
    obtain ⟨j', hj'eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Nat.succ_eq_add_one] at hj'eq
    have hgi' : g i = g (j' + 1) := by rw [← hj'eq]; exact hgi
    have hcontra : j' < j → g (i + 1) = g j' → False := fun hj'lt heq' ↦ by
      rcases eq_or_lt_of_le (by omega : i ≤ j') with rfl | hlt1
      · exact hg_ne_succ i hgi'.symm
      · rcases eq_or_lt_of_le (by omega : i + 1 ≤ j') with rfl | hlt2
        · exact hg_ne_add_two i hgi'.symm
        · exact hmin j' hj'lt ⟨i + 1, hlt2, heq'⟩
    by_cases hi : Even i
    · have hj' : Even j' := by
        have : ¬ Even (j' + 1) := fun hj' ↦ hnp (iff_of_true hi (hj'eq ▸ hj'))
        simpa [Nat.even_add_one] using this
      exact hcontra (by omega) <| by
        calc g (i + 1) = f₁ (g i) := hg_even i hi
          _ = f₁ (g (j' + 1)) := by rw [hgi']
          _ = f₁ (f₁ (g j')) := by rw [hg_even j' hj']
          _ = g j' := hf₁_invol _ (hg_mem j')
    · have hj' : ¬ Even j' := by
        have : Even (j' + 1) := by by_contra h; exact hnp (iff_of_false hi (hj'eq ▸ h))
        simpa [Nat.even_add_one] using this
      exact hcontra (by omega) <| by
        calc g (i + 1) = f₂ (g i) := hg_odd i hi
          _ = f₂ (g (j' + 1)) := by rw [hgi']
          _ = f₂ (f₂ (g j')) := by rw [hg_odd j' hj']
          _ = g j' := hf₂_invol _ (hg_mem j')
  have hi0 : i = 0 := by
    by_contra hi_ne
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi_ne
    obtain ⟨j', hj'eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Nat.succ_eq_add_one] at hj'eq
    have hgi' : g (i' + 1) = g (j' + 1) := by rw [← hj'eq]; exact hgi
    have hp : Even (i' + 1) ↔ Even (j' + 1) := by rw [← hj'eq]; exact hpar
    rw [Nat.even_add_one, Nat.even_add_one, not_iff_not] at hp
    by_cases hi' : Even i'
    · have hj' : Even j' := hp.mp hi'
      exact hmin j' (by omega) ⟨i', by omega, by
        calc g i' = f₁ (f₁ (g i')) := (hf₁_invol _ (hg_mem i')).symm
          _ = f₁ (g (i' + 1)) := by rw [hg_even i' hi']
          _ = f₁ (g (j' + 1)) := by rw [hgi']
          _ = f₁ (f₁ (g j')) := by rw [hg_even j' hj']
          _ = g j' := hf₁_invol _ (hg_mem j')⟩
    · have hj' : ¬ Even j' := fun h ↦ hi' (hp.mpr h)
      exact hmin j' (by omega) ⟨i', by omega, by
        calc g i' = f₂ (f₂ (g i')) := (hf₂_invol _ (hg_mem i')).symm
          _ = f₂ (g (i' + 1)) := by rw [hg_odd i' hi']
          _ = f₂ (g (j' + 1)) := by rw [hgi']
          _ = f₂ (f₂ (g j')) := by rw [hg_odd j' hj']
          _ = g j' := hf₂_invol _ (hg_mem j')⟩
  obtain ⟨t, ht_eq⟩ := hpar.mp (by rw [hi0]; exact ⟨0, rfl⟩)
  have hj2t : j = 2 * t := by omega
  refine ⟨t, by omega, ?_, ?_, hg_mem⟩
  · intro a ha b hb hEq; by_contra hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact hmin b (by omega) ⟨a, h, hEq⟩
    · exact hmin a (by omega) ⟨b, h, hEq.symm⟩
  · exact (by rw [← hj2t, ← hi0]; exact hgi.symm)

/-- Given two maps `e₁, e₂ : V → α` on a finite set `A` such that every fiber of `e₁` or `e₂`
within `A` has cardinality at most `2`, there exists a subset `S ⊆ A` with `#A ≤ 2 * #S` on
which both `e₁` and `e₂` are injective. -/
theorem exists_subset_disjoint_maps_card_ge {V α : Type*} [DecidableEq α]
    (A : Finset V) (e₁ e₂ : V → α)
    (h₁ : ∀ x ∈ A, #(A.filter fun y ↦ e₁ y = e₁ x) ≤ 2)
    (h₂ : ∀ x ∈ A, #(A.filter fun y ↦ e₂ y = e₂ x) ≤ 2) :
    ∃ S ⊆ A, #A ≤ 2 * #S ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → e₁ x ≠ e₁ y ∧ e₂ x ≠ e₂ y := by
  classical
  induction hn : #A using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hA : A = ∅
    · subst hA; exact ⟨∅, Subset.rfl, by simp [← hn], fun _ hx ↦ (notMem_empty _ hx).elim⟩
    · have hAne : A.Nonempty := nonempty_iff_ne_empty.mpr hA
      by_cases hsmall : ∃ x ∈ A, #(conflictSet A e₁ e₂ x) ≤ 1
      · obtain ⟨x, hxA, hN⟩ := hsmall
        let N := conflictSet A e₁ e₂ x; let A' := A \ insert x N
        have hN_le : #N ≤ 1 := hN
        have hins_sub : insert x N ⊆ A := insert_subset_iff.mpr ⟨hxA, filter_subset _ _⟩
        have hcard_ins : #(insert x N) = #N + 1 :=
          card_insert_of_notMem (by simp [N, conflictSet])
        have hcard_sum : #A' + #(insert x N) = #A := card_sdiff_add_card_eq_card hins_sub
        have hsubA : A' ⊆ A := sdiff_subset
        have h₁' : ∀ z ∈ A', #(A'.filter fun y ↦ e₁ y = e₁ z) ≤ 2 := fun z hz ↦
          (card_le_card (filter_subset_filter _ hsubA)).trans (h₁ z (hsubA hz))
        have h₂' : ∀ z ∈ A', #(A'.filter fun y ↦ e₂ y = e₂ z) ≤ 2 := fun z hz ↦
          (card_le_card (filter_subset_filter _ hsubA)).trans (h₂ z (hsubA hz))
        obtain ⟨S', hS'A', hS'card, hS'inj⟩ := ih (#A') (by omega) A' h₁' h₂' rfl
        refine ⟨insert x S', insert_subset_iff.mpr ⟨hxA, hS'A'.trans hsubA⟩, ?_, ?_⟩
        · have hx_notS' : x ∉ S' := fun h ↦ by have := hS'A' h; simp [A'] at this
          rw [card_insert_of_notMem hx_notS']; omega
        · intro u hu v hv huv
          rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
          · exact (huv rfl).elim
          · have hv_notN : v ∉ N := fun h ↦ (mem_sdiff.mp (hS'A' hv')).2 (mem_insert_of_mem h)
            exact ⟨fun h ↦ hv_notN (mem_filter.mpr ⟨hsubA (hS'A' hv'), huv.symm, Or.inl h.symm⟩),
              fun h ↦ hv_notN (mem_filter.mpr ⟨hsubA (hS'A' hv'), huv.symm, Or.inr h.symm⟩)⟩
          · have hu_notN : u ∉ N := fun h ↦ (mem_sdiff.mp (hS'A' hu')).2 (mem_insert_of_mem h)
            exact ⟨fun h ↦ hu_notN (mem_filter.mpr ⟨hsubA (hS'A' hu'), huv, Or.inl h⟩),
              fun h ↦ hu_notN (mem_filter.mpr ⟨hsubA (hS'A' hu'), huv, Or.inr h⟩)⟩
          · exact hS'inj u hu' v hv' huv
      · push Not at hsmall
        have hM_card : ∀ x ∈ A, #(matchSet A e₁ x) = 1 ∧ #(matchSet A e₂ x) = 1 := fun x hx ↦ by
          have hm1 := card_matchSet_le_one hx (h₁ x hx)
          have hm2 := card_matchSet_le_one hx (h₂ x hx)
          have hN := hsmall x hx
          rw [← matchSet_union_matchSet] at hN
          have hu := card_union_le (matchSet A e₁ x) (matchSet A e₂ x)
          omega
        have hM₁_card : ∀ x ∈ A, #(matchSet A e₁ x) = 1 := fun x hx ↦ (hM_card x hx).1
        have hM₂_card : ∀ x ∈ A, #(matchSet A e₂ x) = 1 := fun x hx ↦ (hM_card x hx).2
        have hM_disj : ∀ x ∈ A, Disjoint (matchSet A e₁ x) (matchSet A e₂ x) := fun x hx ↦ by
          by_contra hnd; rw [Finset.disjoint_left] at hnd; push Not at hnd
          obtain ⟨y, hy1, hy2⟩ := hnd
          have hinter : 1 ≤ #(matchSet A e₁ x ∩ matchSet A e₂ x) :=
            card_pos.mpr ⟨y, mem_inter.mpr ⟨hy1, hy2⟩⟩
          have hsum := card_union_add_card_inter (matchSet A e₁ x) (matchSet A e₂ x)
          have hm1 := hM₁_card x hx; have hm2 := hM₂_card x hx; have hN := hsmall x hx
          rw [matchSet_union_matchSet] at hsum; omega
        let f₁ := partner A e₁; let f₂ := partner A e₂
        obtain ⟨x₀, hx₀⟩ := hAne
        have hf₁_mem : ∀ x ∈ A, f₁ x ∈ A := fun x hx ↦ partner_mem (hM₁_card x hx)
        have hf₂_mem : ∀ x ∈ A, f₂ x ∈ A := fun x hx ↦ partner_mem (hM₂_card x hx)
        have hf₁_ne : ∀ x ∈ A, f₁ x ≠ x := fun x hx ↦ partner_ne (hM₁_card x hx)
        have hf₂_ne : ∀ x ∈ A, f₂ x ≠ x := fun x hx ↦ partner_ne (hM₂_card x hx)
        have hf₁₂_ne : ∀ x ∈ A, f₁ x ≠ f₂ x := fun x hx hEq ↦ by
          have h2 : f₂ x ∈ matchSet A e₂ x := partner_mem_matchSet (hM₂_card x hx)
          rw [← hEq] at h2
          exact (Finset.disjoint_left.mp (hM_disj x hx)) (partner_mem_matchSet (hM₁_card x hx)) h2
        have hf₁_invol : ∀ x ∈ A, f₁ (f₁ x) = x := fun x hx ↦
          partner_invol hx (hM₁_card x hx) (hM₁_card _ (hf₁_mem x hx))
        have hf₂_invol : ∀ x ∈ A, f₂ (f₂ x) = x := fun x hx ↦
          partner_invol hx (hM₂_card x hx) (hM₂_card _ (hf₂_mem x hx))
        obtain ⟨t, ht1, hinj, hcyc, hg_mem⟩ :=
          exists_altCycle hx₀ hf₁_mem hf₂_mem hf₁_ne hf₂_ne hf₁₂_ne hf₁_invol hf₂_invol
        let g := altSeq f₁ f₂ x₀
        have hcyc' : g (2 * t) = g 0 := hcyc
        have hg_even : ∀ m, Even m → g (m + 1) = f₁ (g m) :=
          fun _ hm ↦ altSeq_succ_even f₁ f₂ x₀ hm
        have hg_odd : ∀ m, ¬ Even m → g (m + 1) = f₂ (g m) :=
          fun _ hm ↦ altSeq_succ_odd f₁ f₂ x₀ hm
        let C := (range (2 * t)).image g
        let E := (range t).image fun m ↦ g (2 * m)
        have hC_sub : C ⊆ A := fun _ hx ↦ by
          rcases mem_image.mp hx with ⟨k, _, rfl⟩; exact hg_mem k
        have hC_card : #C = 2 * t := by
          rw [card_image_of_injOn, card_range]
          exact fun _ ha _ hb hEq ↦
            hinj _ (mem_range.mp (mem_coe.mp ha)) _ (mem_range.mp (mem_coe.mp hb)) hEq
        have hE_sub_C : E ⊆ C := fun _ hx ↦ by
          rcases mem_image.mp hx with ⟨m, hm, rfl⟩
          exact mem_image_of_mem g (mem_range.mpr (by have := mem_range.mp hm; omega))
        have hE_card : #E = t := by
          rw [card_image_of_injOn, card_range]
          intro a ha b hb hEq
          have ha' := mem_range.mp (mem_coe.mp ha); have hb' := mem_range.mp (mem_coe.mp hb)
          have h2 : 2 * a = 2 * b := hinj (2 * a) (by omega) (2 * b) (by omega) hEq; omega
        have hf₁_C : ∀ x ∈ C, f₁ x ∈ C := fun x hx ↦ by
          rcases mem_image.mp hx with ⟨k, hk, rfl⟩
          have hk' := mem_range.mp hk
          by_cases hev : Even k
          · have hk1 : k + 1 < 2 * t := by obtain ⟨m, rfl⟩ := hev; omega
            rw [← hg_even k hev]; exact mem_image_of_mem g (mem_range.mpr hk1)
          · have hk_ne : k ≠ 0 := fun h0 ↦ hev (h0 ▸ ⟨0, rfl⟩)
            obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
            have hk'ev : Even k' := by simpa [Nat.even_add_one] using hev
            rw [hg_even k' hk'ev, hf₁_invol _ (hg_mem k')]
            exact mem_image_of_mem g (mem_range.mpr (by omega))
        have hf₂_C : ∀ x ∈ C, f₂ x ∈ C := fun x hx ↦ by
          rcases mem_image.mp hx with ⟨k, hk, rfl⟩
          have hk' := mem_range.mp hk
          by_cases hev : Even k
          · by_cases hk0 : k = 0
            · subst hk0
              have hodd : ¬ Even (2 * t - 1) := by rintro ⟨m, hm⟩; omega
              have h2t : g (2 * t) = f₂ (g (2 * t - 1)) := by
                have hs := hg_odd (2 * t - 1) hodd
                rwa [show 2 * t - 1 + 1 = 2 * t by omega] at hs
              have h0 : g 0 = f₂ (g (2 * t - 1)) := hcyc'.symm.trans h2t
              rw [h0, hf₂_invol _ (hg_mem (2 * t - 1))]
              exact mem_image_of_mem g (mem_range.mpr (by omega))
            · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
              have hk'odd : ¬ Even k' := by simpa [Nat.even_add_one] using hev
              rw [hg_odd k' hk'odd, hf₂_invol _ (hg_mem k')]
              exact mem_image_of_mem g (mem_range.mpr (by omega))
          · by_cases hlast : k + 1 < 2 * t
            · rw [← hg_odd k hev]; exact mem_image_of_mem g (mem_range.mpr hlast)
            · have hEq2t : k + 1 = 2 * t := by omega
              rw [← hg_odd k hev, hEq2t, hcyc']
              exact mem_image_of_mem g (mem_range.mpr (by omega))
        have hE_odd_f₁ : ∀ m < t, ∃ r < 2 * t, ¬ Even r ∧ f₁ (g (2 * m)) = g r := fun m hm ↦
          ⟨2 * m + 1, by omega, by simp, (hg_even (2 * m) (even_two_mul m)).symm⟩
        have hE_odd_f₂ : ∀ m < t, ∃ r < 2 * t, ¬ Even r ∧ f₂ (g (2 * m)) = g r := fun m hm ↦ by
          by_cases hm0 : m = 0
          · subst hm0
            have hodd : ¬ Even (2 * t - 1) := by rintro ⟨q, hq⟩; omega
            have h2t : g (2 * t) = f₂ (g (2 * t - 1)) := by
              have hs := hg_odd (2 * t - 1) hodd
              rwa [show 2 * t - 1 + 1 = 2 * t by omega] at hs
            have h0 : g 0 = f₂ (g (2 * t - 1)) := hcyc'.symm.trans h2t
            refine ⟨2 * t - 1, by omega, hodd, ?_⟩
            rw [mul_zero, h0, hf₂_invol _ (hg_mem (2 * t - 1))]
          · have hodd : ¬ Even (2 * m - 1) := by rintro ⟨q, hq⟩; omega
            have hs : g (2 * m) = f₂ (g (2 * m - 1)) := by
              have hs' := hg_odd (2 * m - 1) hodd
              rwa [show 2 * m - 1 + 1 = 2 * m by omega] at hs'
            refine ⟨2 * m - 1, by omega, hodd, ?_⟩
            rw [hs, hf₂_invol _ (hg_mem (2 * m - 1))]
        let A' := A \ C
        have hcard_sum : #A' + #C = #A := card_sdiff_add_card_eq_card hC_sub
        have hsubA : A' ⊆ A := sdiff_subset
        have h₁' : ∀ z ∈ A', #(A'.filter fun y ↦ e₁ y = e₁ z) ≤ 2 := fun z hz ↦
          (card_le_card (filter_subset_filter _ hsubA)).trans (h₁ z (hsubA hz))
        have h₂' : ∀ z ∈ A', #(A'.filter fun y ↦ e₂ y = e₂ z) ≤ 2 := fun z hz ↦
          (card_le_card (filter_subset_filter _ hsubA)).trans (h₂ z (hsubA hz))
        obtain ⟨S', hS'A', hS'card, hS'inj⟩ := ih (#A') (by omega) A' h₁' h₂' rfl
        have hES'_disj : Disjoint E S' := Finset.disjoint_left.mpr fun x hxE hxS' ↦
          (mem_sdiff.mp (hS'A' hxS')).2 (hE_sub_C hxE)
        refine ⟨E ∪ S', union_subset (hE_sub_C.trans hC_sub) (hS'A'.trans hsubA), ?_, ?_⟩
        · rw [card_union_of_disjoint hES'_disj, hE_card]; omega
        · have hcross : ∀ x ∈ E, ∀ y ∈ S', e₁ x ≠ e₁ y ∧ e₂ x ≠ e₂ y := by
            intro x hxE y hyS'
            have hxC := hE_sub_C hxE; have hy_notC := (mem_sdiff.mp (hS'A' hyS')).2
            constructor <;> intro hEq
            · rcases (map_eq_iff_eq_or_partner (hM₁_card x (hC_sub hxC))
                (hsubA (hS'A' hyS'))).mp hEq.symm with rfl | rfl
              · exact hy_notC hxC
              · exact hy_notC (hf₁_C x hxC)
            · rcases (map_eq_iff_eq_or_partner (hM₂_card x (hC_sub hxC))
                (hsubA (hS'A' hyS'))).mp hEq.symm with rfl | rfl
              · exact hy_notC hxC
              · exact hy_notC (hf₂_C x hxC)
          intro x hx y hy hxy
          rcases mem_union.mp hx with hxE | hxS' <;> rcases mem_union.mp hy with hyE | hyS'
          · rcases mem_image.mp hxE with ⟨m₁, hm₁, rfl⟩
            rcases mem_image.mp hyE with ⟨m₂, hm₂, rfl⟩
            have hm₁' := mem_range.mp hm₁; have hm₂' := mem_range.mp hm₂
            constructor <;> intro hEq
            · rcases (map_eq_iff_eq_or_partner (hM₁_card _ (hg_mem (2 * m₁)))
                (hg_mem (2 * m₂))).mp hEq.symm with h_eq | h_par
              · exact hxy h_eq.symm
              · obtain ⟨r, hr_lt, hr_odd, hr_eq⟩ := hE_odd_f₁ m₁ hm₁'
                exact hr_odd ((hinj (2 * m₂) (by omega) r hr_lt (h_par.trans hr_eq)) ▸
                  even_two_mul m₂)
            · rcases (map_eq_iff_eq_or_partner (hM₂_card _ (hg_mem (2 * m₁)))
                (hg_mem (2 * m₂))).mp hEq.symm with h_eq | h_par
              · exact hxy h_eq.symm
              · obtain ⟨r, hr_lt, hr_odd, hr_eq⟩ := hE_odd_f₂ m₁ hm₁'
                exact hr_odd ((hinj (2 * m₂) (by omega) r hr_lt (h_par.trans hr_eq)) ▸
                  even_two_mul m₂)
          · exact hcross x hxE y hyS'
          · exact ⟨(hcross y hyE x hxS').1.symm, (hcross y hyE x hxS').2.symm⟩
          · exact hS'inj x hxS' y hyS' hxy

end TwoMatching

section RedRichBound

/-- Double counting red `2`-subsets inside hyperedges of `redRichSubhypergraph H` gives
`2 * #(redRichSubhypergraph H).edges ≤ #(redShadowGraph H).edgeFinset`. -/
theorem two_mul_card_redRich_le_card_redShadow {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph 3 V) :
    2 * #(redRichSubhypergraph H).edges ≤ #(redShadowGraph H).edgeFinset := by
  let H₁ := redRichSubhypergraph H
  let redPairs : Finset V → Finset (Finset V) := fun e ↦
    (e.powersetCard 2).filter fun p ↦ H.codegree p = 1
  have hcard : ∀ e ∈ H₁.edges, 2 ≤ #(redPairs e) := fun e he ↦
    (mem_redRichSubhypergraph_edges_iff.mp he).2
  have hdisj : (H₁.edges : Set (Finset V)).PairwiseDisjoint redPairs := by
    intro e₁ he₁ e₂ he₂ hne
    refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    have hp₁' := mem_filter.mp hp₁; have hp₂' := mem_filter.mp hp₂
    have he₁H : e₁ ∈ H.edges := (mem_redRichSubhypergraph_edges_iff.mp (mem_coe.mp he₁)).1
    have he₂H : e₂ ∈ H.edges := (mem_redRichSubhypergraph_edges_iff.mp (mem_coe.mp he₂)).1
    have hsub : ({e₁, e₂} : Finset (Finset V)) ⊆ H.edges.filter (p ⊆ ·) := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨he₁H, (mem_powersetCard.mp hp₁'.1).1⟩,
        mem_filter.mpr ⟨he₂H, (mem_powersetCard.mp hp₂'.1).1⟩⟩
    have h2 : 2 ≤ H.codegree p := by
      rw [codegree_def, ← card_pair hne]; exact card_le_card hsub
    have h1 : H.codegree p = 1 := hp₁'.2
    omega
  have hsub : H₁.edges.biUnion redPairs ⊆ (redShadowGraph H).edgeFinset.image Sym2.toFinset := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨e, _, hpe⟩
    have hpe' := mem_filter.mp hpe
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hpe'.1).2
    have hadj : (redShadowGraph H).Adj u v := redShadowGraph_adj.mpr ⟨huv, hpe'.2⟩
    have hs : s(u, v) ∈ (redShadowGraph H).edgeFinset :=
      mem_edgeFinset.mpr ((redShadowGraph H).mem_edgeSet.mpr hadj)
    exact mem_image.mpr ⟨s(u, v), hs, Sym2.toFinset_mk_eq⟩
  calc
    2 * #H₁.edges = ∑ _ ∈ H₁.edges, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ H₁.edges, #(redPairs e) := sum_le_sum hcard
    _ = #(H₁.edges.biUnion redPairs) := (card_biUnion hdisj).symm
    _ ≤ #((redShadowGraph H).edgeFinset.image Sym2.toFinset) := card_le_card hsub
    _ ≤ #(redShadowGraph H).edgeFinset := card_image_le

private noncomputable def uniquePairEdge {V : Type*} [DecidableEq V]
    (H : UniformHypergraph 3 V) (w x : V) : Finset V :=
  if h : (H.edges.filter ({w, x} ⊆ ·)).Nonempty then h.choose else ∅

private lemma uniquePairEdge_spec {V : Type*} [DecidableEq V]
    {H : UniformHypergraph 3 V} {w x : V} (hc : H.codegree {w, x} = 1) :
    uniquePairEdge H w x ∈ H.edges ∧ w ∈ uniquePairEdge H w x ∧ x ∈ uniquePairEdge H w x := by
  have hne : (H.edges.filter ({w, x} ⊆ ·)).Nonempty :=
    card_pos.mp (by rw [← codegree_def]; omega)
  simp only [uniquePairEdge, hne, ↓reduceDIte]
  have hmf := mem_filter.mp hne.choose_spec
  exact ⟨hmf.1, hmf.2 (mem_insert_self _ _), hmf.2 (mem_insert_of_mem (mem_singleton_self _))⟩

/-- In any Berge-$B_k$-free `3`-uniform hypergraph `H` on `V` with `12 * k < Fintype.card V`,
the red-rich subhypergraph satisfies `8 * #(redRichSubhypergraph H).edges ≤ Fintype.card V ^ 2`. -/
theorem lemma_five_redRich_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : UniformHypergraph 3 V) (hfree : H.IsBergeFree (bookGraph k))
    (hn : 12 * k < Fintype.card V) :
    8 * #(redRichSubhypergraph H).edges ≤ Fintype.card V ^ 2 := by
  classical
  by_contra! hgt
  have hshadow : Fintype.card V ^ 2 < 4 * #(redShadowGraph H).edgeFinset := by
    have h2 := two_mul_card_redRich_le_card_redShadow H; omega
  have hshadow_r : (Fintype.card V : ℝ) ^ 2 / 4 < (#(redShadowGraph H).edgeFinset : ℝ) := by
    have hcast : ((Fintype.card V ^ 2 : ℕ) : ℝ) < ((4 * #(redShadowGraph H).edgeFinset : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hshadow
    push_cast at hcast; linarith
  obtain ⟨u, v, huv_adj, hcn_r⟩ := edwards_khadziivanov_nikiforov_edge (redShadowGraph H) hshadow_r
  let cn := (redShadowGraph H).neighborFinset u ∩ (redShadowGraph H).neighborFinset v
  have hcn_gt : 2 * k < #cn := by
    have hnr : ((12 * k : ℕ) : ℝ) < (Fintype.card V : ℝ) := Nat.cast_lt.mpr hn
    push_cast at hnr
    exact Nat.cast_lt.mp (by push_cast; linarith : ((2 * k : ℕ) : ℝ) < (#cn : ℝ))
  rcases redShadowGraph_adj.mp huv_adj with ⟨huv_ne, huv_cd⟩
  obtain ⟨e₀, he₀_eq⟩ := card_eq_one.mp (by rw [← codegree_def]; exact huv_cd :
    #(H.edges.filter ({u, v} ⊆ ·)) = 1)
  rcases mem_filter.mp (he₀_eq ▸ mem_singleton_self e₀) with ⟨he₀, huv_sub⟩
  have hu₀ : u ∈ e₀ := huv_sub (mem_insert_self _ _)
  have hv₀ : v ∈ e₀ := huv_sub (mem_insert_of_mem (mem_singleton_self _))
  have he₀_uniq : ∀ {e : Finset V}, e ∈ H.edges → {u, v} ⊆ e → e = e₀ := fun {e} he hsub ↦ by
    have hmem : e ∈ H.edges.filter ({u, v} ⊆ ·) := mem_filter.mpr ⟨he, hsub⟩
    rw [he₀_eq] at hmem; exact mem_singleton.mp hmem
  have hu_not_cn : u ∉ cn := fun hu ↦
    (redShadowGraph H).loopless.irrefl u ((mem_neighborFinset _ _ _).mp (mem_inter.mp hu).1)
  have hv_not_cn : v ∉ cn := fun hv ↦
    (redShadowGraph H).loopless.irrefl v ((mem_neighborFinset _ _ _).mp (mem_inter.mp hv).2)
  let A := cn \ e₀
  have hA_card : 2 * k ≤ #A := by
    have hinter_sub : cn ∩ e₀ ⊆ e₀ \ {u, v} := fun w hw ↦ by
      rcases mem_inter.mp hw with ⟨hwcn, hwe₀⟩
      refine mem_sdiff.mpr ⟨hwe₀, ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h ↦ hu_not_cn (h ▸ hwcn), fun h ↦ hv_not_cn (h ▸ hwcn)⟩
    have hcard_e₀_sub : #(e₀ \ {u, v}) = 1 := by
      have h1 := card_sdiff_add_card_eq_card huv_sub
      have h2 := H.edge_card e₀ he₀; have h3 := card_pair huv_ne; omega
    have hinter_le : #(cn ∩ e₀) ≤ 1 := (card_le_card hinter_sub).trans hcard_e₀_sub.le
    have hpart : #A + #(cn ∩ e₀) = #cn := card_sdiff_add_card_inter cn e₀
    omega
  let e₁ : V → Finset V := uniquePairEdge H u; let e₂ : V → Finset V := uniquePairEdge H v
  have he₁_spec : ∀ x ∈ A, e₁ x ∈ H.edges ∧ u ∈ e₁ x ∧ x ∈ e₁ x := fun x hx ↦
    uniquePairEdge_spec (redShadowGraph_adj.mp
      ((mem_neighborFinset _ _ _).mp (mem_inter.mp (mem_sdiff.mp hx).1).1)).2
  have he₂_spec : ∀ x ∈ A, e₂ x ∈ H.edges ∧ v ∈ e₂ x ∧ x ∈ e₂ x := fun x hx ↦
    uniquePairEdge_spec (redShadowGraph_adj.mp
      ((mem_neighborFinset _ _ _).mp (mem_inter.mp (mem_sdiff.mp hx).1).2)).2
  have h₁ : ∀ x ∈ A, #(A.filter fun y ↦ e₁ y = e₁ x) ≤ 2 := fun x hx ↦ by
    have hsub : A.filter (fun y ↦ e₁ y = e₁ x) ⊆ (e₁ x).erase u := fun y hy ↦ by
      rcases mem_filter.mp hy with ⟨hyA, hEq⟩
      exact mem_erase.mpr ⟨(redShadowGraph_adj.mp ((mem_neighborFinset _ _ _).mp
        (mem_inter.mp (mem_sdiff.mp hyA).1).1)).1.symm, hEq ▸ (he₁_spec y hyA).2.2⟩
    have hcard_erase : #((e₁ x).erase u) = 2 := by
      rw [card_erase_of_mem (he₁_spec x hx).2.1, H.edge_card _ (he₁_spec x hx).1]
    exact (card_le_card hsub).trans hcard_erase.le
  have h₂ : ∀ x ∈ A, #(A.filter fun y ↦ e₂ y = e₂ x) ≤ 2 := fun x hx ↦ by
    have hsub : A.filter (fun y ↦ e₂ y = e₂ x) ⊆ (e₂ x).erase v := fun y hy ↦ by
      rcases mem_filter.mp hy with ⟨hyA, hEq⟩
      exact mem_erase.mpr ⟨(redShadowGraph_adj.mp ((mem_neighborFinset _ _ _).mp
        (mem_inter.mp (mem_sdiff.mp hyA).1).2)).1.symm, hEq ▸ (he₂_spec y hyA).2.2⟩
    have hcard_erase : #((e₂ x).erase v) = 2 := by
      rw [card_erase_of_mem (he₂_spec x hx).2.1, H.edge_card _ (he₂_spec x hx).1]
    exact (card_le_card hsub).trans hcard_erase.le
  obtain ⟨S, hSA, hScard, hSinj⟩ := exists_subset_disjoint_maps_card_ge A e₁ e₂ h₁ h₂
  obtain ⟨xs, hxsS, hxs_card⟩ := exists_subset_card_eq (by omega : k ≤ #S)
  have hxsA : xs ⊆ A := hxsS.trans hSA
  have hberge : H.ContainsBerge (bookGraph k) := by
    rw [containsBerge_bookGraph_iff]
    refine ⟨u, v, huv_ne, e₀, he₀, hu₀, hv₀, xs, hxs_card,
      fun h ↦ hu_not_cn (mem_sdiff.mp (hxsA h)).1,
      fun h ↦ hv_not_cn (mem_sdiff.mp (hxsA h)).1, e₁, e₂,
      fun x hx ↦ he₁_spec x (hxsA hx), fun x hx ↦ he₂_spec x (hxsA hx), ?_, ?_,
      fun x hx y hy hxy ↦ hSinj x (hxsS hx) y (hxsS hy) hxy⟩
    · intro x hx
      have hxA := hxsA hx
      exact ⟨fun h ↦ (mem_sdiff.mp hxA).2 (h ▸ (he₁_spec x hxA).2.2),
        fun h ↦ (mem_sdiff.mp hxA).2 (h ▸ (he₂_spec x hxA).2.2)⟩
    · intro x hx y hy hEq
      have hxA := hxsA hx; have hyA := hxsA hy
      have hsub : {u, v} ⊆ e₁ x := by
        rw [insert_subset_iff, singleton_subset_iff]
        exact ⟨(he₁_spec x hxA).2.1, hEq ▸ (he₂_spec y hyA).2.1⟩
      exact (mem_sdiff.mp hxA).2 ((he₀_uniq (he₁_spec x hxA).1 hsub) ▸ (he₁_spec x hxA).2.2)
  exact (isBergeFree_bookGraph_iff.mp hfree) hberge

/-- Real-valued form of the red-rich hyperedge bound: if `H` is Berge-$B_k$-free and
`12 * k < Fintype.card V`, then
`(#(redRichSubhypergraph H).edges : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8`. -/
theorem lemma_five_redRich_real_le {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : UniformHypergraph 3 V) (hfree : H.IsBergeFree (bookGraph k))
    (hn : 12 * k < Fintype.card V) :
    (#(redRichSubhypergraph H).edges : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 8 := by
  have h8 : ((8 * #(redRichSubhypergraph H).edges : ℕ) : ℝ) ≤ ((Fintype.card V ^ 2 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (lemma_five_redRich_le H hfree hn)
  push_cast at h8; linarith

end RedRichBound

end Papers.arxiv_2110_01184

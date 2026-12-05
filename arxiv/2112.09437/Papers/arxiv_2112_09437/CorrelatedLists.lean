module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Cholvi, "Detectable Quantum
   Byzantine Agreement for Any Arbitrary Number of Dishonest Parties", arXiv:2112.09437v1,
   https://arxiv.org/abs/2112.09437v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn

/-!
# $Q$-Correlated Sets of Lists and Consistency

Formalizes Section 2 (`sec:semi-correlated`, `main.tex:100-163`) of Vicent Cholvi,
*"Detectable Quantum Byzantine Agreement for Any Arbitrary Number of Dishonest Parties"*
(`arXiv:2112.09437v1`).

## Main definitions

* `Papers.arxiv_2112_09437.IsQCorrelatedLists`: Definition 1 (`main.tex:106-116`) for a family of
  lists of equal length whose entries at every correlated position `k ∈ Q` are pairwise distinct.
* `Papers.arxiv_2112_09437.IsQCorrelated`: fixed-length vector formulation of Definition 1 on
  `P → Fin len → W`.
* `Papers.arxiv_2112_09437.restrictList`: the sublist `L^R` formed by the entries `L k` for
  `k ∈ R` in ascending position order (`main.tex:137`).
* `Papers.arxiv_2112_09437.IsConsistent`: Definition 2 (`def:consistent`, `main.tex:123-134`) for
  a consistent pair `(v, ℒ)`.

## Main results

* `Papers.arxiv_2112_09437.isQCorrelatedLists_ofFn_iff`: equivalence between the list-based and
  fixed-length vector formulations of Definition 1.
* `Papers.arxiv_2112_09437.property1_consistent`: Property 1 (`property1`, `main.tex:140-146`).
* `Papers.arxiv_2112_09437.property2_no_guarantee_deterministic` and
  `Papers.arxiv_2112_09437.property2_no_guarantee_fixed_Q_of_fresh`: deterministic
  indistinguishability formulations of Property 2 (`property2`, `main.tex:151-161`).
* `Papers.arxiv_2112_09437.example_isQCorrelated`,
  `Papers.arxiv_2112_09437.example_not_isQCorrelated`, and
  `Papers.arxiv_2112_09437.example_property1_consistent`: verification of the worked examples
  from `main.tex:120` and `main.tex:149`.
-/

public section

namespace Papers.arxiv_2112_09437

open Finset

/-! ### Definition 1: $Q$-correlated sets of lists -/

section QCorrelated

variable {P W : Type*}

/-- Definition 1 (`main.tex:106-116`): a family of lists `S : P → List W` is `$Q$-correlated`
when all lists have the same length and for any two distinct parties `i ≠ j` and any correlated
position `k ∈ Q` in bounds, `(S i)[k] ≠ (S j)[k]`. -/
def IsQCorrelatedLists (S : P → List W) (Q : Finset ℕ) : Prop :=
  (∀ i j : P, (S i).length = (S j).length) ∧
  (∀ i j : P, i ≠ j → ∀ k ∈ Q, ∀ (hi : k < (S i).length) (hj : k < (S j).length),
    (S i)[k] ≠ (S j)[k])

/-- Fixed-length vector formulation of Definition 1 (`main.tex:106-116`): a family
`S : P → Fin len → W` of equal-length lists over `W` is `$Q$-correlated` if distinct parties hold
distinct values at every correlated position `k ∈ Q`. -/
@[expose]
def IsQCorrelated {len : ℕ} (S : P → Fin len → W) (Q : Finset (Fin len)) : Prop :=
  ∀ ⦃i j : P⦄, i ≠ j → ∀ k ∈ Q, S i k ≠ S j k

/-- Equivalence between `IsQCorrelatedLists` on `List.ofFn` and `IsQCorrelated`. -/
theorem isQCorrelatedLists_ofFn_iff {len : ℕ} (S : P → Fin len → W) (Q : Finset (Fin len)) :
    IsQCorrelatedLists (fun i => List.ofFn (S i)) (Q.map ⟨Fin.val, Fin.val_injective⟩) ↔
      IsQCorrelated S Q := by
  constructor
  · rintro ⟨_, hcorr⟩ i j hij k hk
    have hk' : k.val ∈ Q.map ⟨Fin.val, Fin.val_injective⟩ :=
      mem_map.mpr ⟨k, hk, rfl⟩
    have hi : k.val < (List.ofFn (S i)).length := by simp
    have hj : k.val < (List.ofFn (S j)).length := by simp
    have hne := hcorr i j hij k.val hk' hi hj
    simpa only [List.getElem_ofFn, Fin.eta] using hne
  · intro hcorr
    refine ⟨fun i j => by simp, ?_⟩
    intro i j hij k hk hi hj
    rcases mem_map.mp hk with ⟨k', hk', rfl⟩
    simpa only [List.getElem_ofFn, Function.Embedding.coeFn_mk, Fin.eta] using hcorr hij k' hk'

/-- Shrinking the correlated position set preserves `IsQCorrelated`. -/
theorem IsQCorrelated.mono {len : ℕ} {S : P → Fin len → W} {Q Q' : Finset (Fin len)}
    (hS : IsQCorrelated S Q) (hsub : Q' ⊆ Q) : IsQCorrelated S Q' :=
  fun _ _ hij k hk => hS hij k (hsub hk)

/-- Updating one party's list outside `Q` preserves `IsQCorrelated`. -/
theorem IsQCorrelated.update_outside {len : ℕ} [DecidableEq P] {S : P → Fin len → W}
    {Q : Finset (Fin len)} (hS : IsQCorrelated S Q) (i : P) (f : Fin len → W)
    (hf : ∀ k ∈ Q, f k = S i k) :
    IsQCorrelated (Function.update S i f) Q := by
  intro a b hab k hk
  by_cases ha : a = i
  · subst ha
    have hb : b ≠ a := Ne.symm hab
    simp only [Function.update_self, Function.update_of_ne hb, hf k hk]
    exact hS hab k hk
  · by_cases hb : b = i
    · subst hb
      simp only [Function.update_self, Function.update_of_ne ha, hf k hk]
      exact hS hab k hk
    · simp only [Function.update_of_ne ha, Function.update_of_ne hb]
      exact hS hab k hk

end QCorrelated

/-! ### List restriction $L^R$ -/

section RestrictList

variable {len : ℕ} {W : Type*}

/-- The restricted list `L^R` (`main.tex:137`) consisting of the entries `L k` for `k ∈ R` in
ascending order of position index `k : Fin len`. -/
def restrictList (L : Fin len → W) (R : Finset (Fin len)) : List W :=
  (R.sort (· ≤ ·)).map L

/-- The length of `L^R` equals the cardinality of `R`. -/
@[simp]
theorem restrictList_length (L : Fin len → W) (R : Finset (Fin len)) :
    (restrictList L R).length = R.card := by
  simp [restrictList]

/-- Restricting to the empty position set produces the empty list. -/
@[simp]
theorem restrictList_empty (L : Fin len → W) : restrictList L ∅ = [] := by
  simp [restrictList]

/-- Membership characterization for `restrictList`. -/
theorem mem_restrictList_iff {L : Fin len → W} {R : Finset (Fin len)} {x : W} :
    x ∈ restrictList L R ↔ ∃ k ∈ R, L k = x := by
  simp [restrictList]

/-- Indexing into `restrictList` reads `L` at the corresponding sorted position of `R`. -/
theorem restrictList_getElem (L : Fin len → W) (R : Finset (Fin len)) (t : ℕ)
    (ht : t < (restrictList L R).length) :
    (restrictList L R)[t] =
      L ((R.sort (· ≤ ·))[t]'(by simpa [restrictList] using ht)) := by
  simp [restrictList]

/-- Every index in `R.sort (· ≤ ·)` belongs to `R`. -/
theorem sort_getElem_mem (R : Finset (Fin len)) (t : ℕ) (ht : t < (R.sort (· ≤ ·)).length) :
    (R.sort (· ≤ ·))[t] ∈ R :=
  (mem_sort (r := (· ≤ ·))).mp (List.getElem_mem ht)

/-- If two lists differ at some position in `R`, their restrictions to `R` are distinct. -/
theorem restrictList_ne_of_exists {L₁ L₂ : Fin len → W} {R : Finset (Fin len)}
    (h : ∃ k ∈ R, L₁ k ≠ L₂ k) : restrictList L₁ R ≠ restrictList L₂ R := by
  rcases h with ⟨k, hkR, hne⟩
  intro heq
  have hmem : k ∈ R.sort (· ≤ ·) := (mem_sort (r := (· ≤ ·))).mpr hkR
  rcases List.getElem_of_mem hmem with ⟨t, ht, hkt⟩
  have ht₁ : t < (restrictList L₁ R).length := by simpa [restrictList] using ht
  have ht₂ : t < (restrictList L₂ R).length := by simpa [restrictList] using ht
  have hget : (restrictList L₁ R)[t]'ht₁ = (restrictList L₂ R)[t]'ht₂ := by simp [heq]
  rw [restrictList_getElem, restrictList_getElem, hkt] at hget
  exact hne hget

/-- On a nonempty correlated subset `R ⊆ Q`, the restricted lists `L_i^R` are pairwise distinct
across all parties `i`. -/
theorem restrictList_injective_of_isQCorrelated {P : Type*} {S : P → Fin len → W}
    {Q R : Finset (Fin len)} (hS : IsQCorrelated S Q) (hRQ : R ⊆ Q) (hR : R.Nonempty) :
    Function.Injective (fun i => restrictList (S i) R) := by
  intro i j hij
  by_contra hne
  rcases hR with ⟨k, hkR⟩
  exact restrictList_ne_of_exists ⟨k, hkR, hS hne k (hRQ hkR)⟩ hij

/-- A constant list of value `v` restricted to `R` equals `List.replicate R.card v`. -/
theorem restrictList_eq_replicate_of_const {L : Fin len → W} {R : Finset (Fin len)} {v : W}
    (hL : ∀ k ∈ R, L k = v) :
    restrictList L R = List.replicate R.card v := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro t ht₁ ht₂
    rw [restrictList_getElem, List.getElem_replicate]
    exact hL _ (sort_getElem_mem R t (by simpa [restrictList] using ht₁))

/-- Given position sets `P` and `P'` and a list `L` aligned with `P.sort (· ≤ ·)`, extract the
entries whose positions belong to `P'`. -/
def sublistOnSubset (P P' : Finset (Fin len)) (L : List W) : List W :=
  ((P.sort (· ≤ ·)).zip L).filterMap (fun p => if p.1 ∈ P' then some p.2 else none)

/-- Filtering a sorted `Finset.sort` of `P` to a subset `P' ⊆ P` yields `P'.sort (· ≤ ·)`. -/
private theorem filter_sort_eq_sort {P P' : Finset (Fin len)} (hsub : P' ⊆ P) :
    (P.sort (· ≤ ·)).filter (fun k => decide (k ∈ P')) = P'.sort (· ≤ ·) := by
  have hperm : List.Perm ((P.sort (· ≤ ·)).filter (fun k => decide (k ∈ P')))
      (P'.sort (· ≤ ·)) := by
    refine (List.perm_iff_count.mpr ?_).symm
    intro k
    have hnd1 : ((P.sort (· ≤ ·)).filter (fun k => decide (k ∈ P'))).Nodup :=
      (P.sort_nodup (· ≤ ·)).filter _
    have hnd2 : (P'.sort (· ≤ ·)).Nodup := P'.sort_nodup (· ≤ ·)
    rw [List.Nodup.count hnd2, List.Nodup.count hnd1]
    have hmem : k ∈ (P.sort (· ≤ ·)).filter (fun k => decide (k ∈ P')) ↔ k ∈ P'.sort (· ≤ ·) := by
      simp only [List.mem_filter, mem_sort, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
    simp [hmem]
  exact hperm.eq_of_pairwise' ((P.pairwise_sort (· ≤ ·)).filter _) (P'.pairwise_sort (· ≤ ·))

/-- Helper: `filterMap` on a `zip` with `map f` equals `map f` of `filter`. -/
private theorem filterMap_zip_map {α β : Type*} (l : List α) (f : α → β) (p : α → Bool) :
    (l.zip (l.map f)).filterMap (fun x => if p x.1 then some x.2 else none) =
      (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, List.filter_cons]
    cases hp : p a <;> simp [ih]

/-- Exact sub-restriction identity: whenever `P' ⊆ P`, `sublistOnSubset P P' (restrictList L P)`
recovers `restrictList L P'` identically. -/
theorem sublistOnSubset_restrictList (L : Fin len → W) {P P' : Finset (Fin len)} (hsub : P' ⊆ P) :
    sublistOnSubset P P' (restrictList L P) = restrictList L P' := by
  unfold sublistOnSubset restrictList
  have h := filterMap_zip_map (P.sort (· ≤ ·)) L (fun k => decide (k ∈ P'))
  simp only [decide_eq_true_eq] at h
  rw [h, filter_sort_eq_sort hsub]

/-- Recover the subset of positions in `P` whose corresponding entry in `L` differs from `v`. -/
def filterPosNe [DecidableEq W] (P : Finset (Fin len)) (L : List W) (v : W) :
    Finset (Fin len) :=
  (((P.sort (· ≤ ·)).zip L).filterMap (fun p => if p.2 ≠ v then some p.1 else none)).toFinset

/-- Helper: membership in `filterMap` on `zip l (l.map f)` testing `f k ≠ v`. -/
private theorem mem_filterMap_zip_ne {α β : Type*} [DecidableEq β] (l : List α) (f : α → β)
    (v : β) (k : α) :
    k ∈ (l.zip (l.map f)).filterMap (fun p => if p.2 ≠ v then some p.1 else none) ↔
      k ∈ l ∧ f k ≠ v := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, List.mem_cons]
    by_cases hfa : f a ≠ v
    · rw [ite_eq_left_iff.mpr (fun h => absurd hfa h)]
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hk, hfk⟩)
        · exact ⟨Or.inl rfl, hfa⟩
        · exact ⟨Or.inr hk, hfk⟩
      · rintro ⟨rfl | hk, hfk⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hk, hfk⟩
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hfa)]
      simp only [ih]
      constructor
      · rintro ⟨hk, hfk⟩
        exact ⟨Or.inr hk, hfk⟩
      · rintro ⟨rfl | hk, hfk⟩
        · exact absurd hfk hfa
        · exact ⟨hk, hfk⟩

/-- Exact specification of `filterPosNe` on `restrictList L P`. -/
theorem filterPosNe_restrictList [DecidableEq W] (L : Fin len → W) (P : Finset (Fin len)) (v : W) :
    filterPosNe P (restrictList L P) v = P.filter (fun k => L k ≠ v) := by
  ext k
  simp only [filterPosNe, restrictList, List.mem_toFinset, mem_filterMap_zip_ne, mem_sort,
    mem_filter]

end RestrictList

/-! ### Definition 2: Consistent pairs $(v, \mathcal{L})$ -/

section Consistent

variable {W : Type*}

/-- Definition 2 (`def:consistent`, `main.tex:123-134`): the pair `(v, ℒ)` is *consistent* if:
1. all lists in `ℒ` have the same length,
2. every element of every list in `ℒ` differs from `v`, and
3. every two distinct lists in `ℒ` differ at every position `k`. -/
@[expose]
def IsConsistent (v : W) (ℒ : Finset (List W)) : Prop :=
  (∀ L₁ ∈ ℒ, ∀ L₂ ∈ ℒ, L₁.length = L₂.length) ∧
  (∀ L ∈ ℒ, ∀ x ∈ L, x ≠ v) ∧
  (∀ L₁ ∈ ℒ, ∀ L₂ ∈ ℒ, L₁ ≠ L₂ →
    ∀ (k : ℕ) (h₁ : k < L₁.length) (h₂ : k < L₂.length), L₁[k] ≠ L₂[k])

/-- Computable decidability of `IsConsistent` when `W` has decidable equality. -/
instance instDecidableIsConsistent [DecidableEq W] (v : W) (ℒ : Finset (List W)) :
    Decidable (IsConsistent v ℒ) :=
  inferInstanceAs (Decidable ((∀ L₁ ∈ ℒ, ∀ L₂ ∈ ℒ, L₁.length = L₂.length) ∧
    (∀ L ∈ ℒ, ∀ x ∈ L, x ≠ v) ∧
    (∀ L₁ ∈ ℒ, ∀ L₂ ∈ ℒ, L₁ ≠ L₂ →
      ∀ (k : ℕ) (h₁ : k < L₁.length) (h₂ : k < L₂.length), L₁[k] ≠ L₂[k])))

/-- The empty collection of lists is consistent with every value `v`. -/
@[simp]
theorem isConsistent_empty (v : W) : IsConsistent v (∅ : Finset (List W)) := by
  refine ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _),
    fun _ h => absurd h (notMem_empty _)⟩

/-- A singleton collection `{L}` is consistent with `v` iff `v ∉ L`. -/
theorem isConsistent_singleton_iff (v : W) (L : List W) :
    IsConsistent v ({L} : Finset (List W)) ↔ v ∉ L := by
  constructor
  · rintro ⟨_, hne, _⟩ hv
    exact hne L (mem_singleton_self L) v hv rfl
  · intro hv
    refine ⟨?_, ?_, ?_⟩
    · intro L₁ h₁ L₂ h₂
      rw [mem_singleton.mp h₁, mem_singleton.mp h₂]
    · intro L' hL' x hx hxv
      subst hxv
      exact hv (mem_singleton.mp hL' ▸ hx)
    · intro L₁ h₁ L₂ h₂ hne
      exact absurd (by rw [mem_singleton.mp h₁, mem_singleton.mp h₂]) hne

/-- Consistency is downward closed under taking subsets of `ℒ`. -/
theorem IsConsistent.subset {v : W} {ℒ ℒ' : Finset (List W)}
    (h : IsConsistent v ℒ) (hsub : ℒ' ⊆ ℒ) : IsConsistent v ℒ' :=
  ⟨fun _ h₁ _ h₂ => h.1 _ (hsub h₁) _ (hsub h₂),
   fun _ hL => h.2.1 _ (hsub hL),
   fun _ h₁ _ h₂ => h.2.2 _ (hsub h₁) _ (hsub h₂)⟩

/-- If some list in `ℒ` contains `v`, then `(v, ℒ)` is not consistent. -/
theorem not_isConsistent_of_mem {v : W} {ℒ : Finset (List W)} {L : List W}
    (hL : L ∈ ℒ) (hv : v ∈ L) : ¬ IsConsistent v ℒ :=
  fun h => h.2.1 L hL v hv rfl

/-- Characterization of inserting a list `L` into `ℒ` under `IsConsistent`. -/
theorem isConsistent_insert_of_notMem [DecidableEq W] {v : W} {ℒ : Finset (List W)} {L : List W}
    (hℒ : IsConsistent v ℒ)
    (hlen : ∀ L' ∈ ℒ, L.length = L'.length)
    (hval : ∀ x ∈ L, x ≠ v)
    (hdiff : ∀ L' ∈ ℒ, ∀ (k : ℕ) (h₁ : k < L.length) (h₂ : k < L'.length), L[k] ≠ L'[k]) :
    IsConsistent v (insert L ℒ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L₁ h₁ L₂ h₂
    rcases mem_insert.mp h₁ with rfl | h₁' <;> rcases mem_insert.mp h₂ with rfl | h₂'
    · rfl
    · exact hlen L₂ h₂'
    · exact (hlen L₁ h₁').symm
    · exact hℒ.1 L₁ h₁' L₂ h₂'
  · intro L' hL' x hx
    rcases mem_insert.mp hL' with rfl | hL''
    · exact hval x hx
    · exact hℒ.2.1 L' hL'' x hx
  · intro L₁ h₁ L₂ h₂ hne k hk₁ hk₂
    rcases mem_insert.mp h₁ with rfl | h₁' <;> rcases mem_insert.mp h₂ with rfl | h₂'
    · exact absurd rfl hne
    · exact hdiff L₂ h₂' k hk₁ hk₂
    · exact Ne.symm (hdiff L₁ h₁' k hk₂ hk₁)
    · exact hℒ.2.2 L₁ h₁' L₂ h₂' hne k hk₁ hk₂

end Consistent

/-! ### Property 1 (`property1`, `main.tex:140-146`) -/

section Property1

variable {P W : Type*} [DecidableEq W]

/-- Property 1 (`property1`, `main.tex:140-146`): let `S` be a `$Q$-correlated` family of lists,
`v : W`, `i : P`, and `R ⊆ Q` such that `S i k = v` for every `k ∈ R` (repairing the typographical
`$P$` for `$R$` in `main.tex:142`). Then for any set `J` of parties not containing `i`, the pair
`(v, {S_j^R | j ∈ J})` is consistent. -/
theorem property1_consistent {len : ℕ} {S : P → Fin len → W} {Q R : Finset (Fin len)}
    (hS : IsQCorrelated S Q) (hRQ : R ⊆ Q) {i : P} {v : W}
    (hiR : ∀ k ∈ R, S i k = v) (J : Finset P) (hiJ : i ∉ J) :
    IsConsistent v (J.image (fun j => restrictList (S j) R)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L₁ h₁ L₂ h₂
    rcases mem_image.mp h₁ with ⟨j₁, _, rfl⟩
    rcases mem_image.mp h₂ with ⟨j₂, _, rfl⟩
    simp only [restrictList_length]
  · intro L hL x hx
    rcases mem_image.mp hL with ⟨j, hjJ, rfl⟩
    rcases mem_restrictList_iff.mp hx with ⟨k, hkR, rfl⟩
    have hji : j ≠ i := fun h => hiJ (h ▸ hjJ)
    rw [← hiR k hkR]
    exact hS hji k (hRQ hkR)
  · intro L₁ h₁ L₂ h₂ hne k hk₁ hk₂
    rcases mem_image.mp h₁ with ⟨j₁, _, rfl⟩
    rcases mem_image.mp h₂ with ⟨j₂, _, rfl⟩
    have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
    rw [restrictList_getElem, restrictList_getElem]
    exact hS hjne _ (hRQ (sort_getElem_mem R k (by simpa [restrictList] using hk₁)))

/-- Subset form of Property 1 (`property1`, `main.tex:140-146`): any subset `ℒ` of lists of the
form `L_j^R` (`j ≠ i`) is consistent with `v`. -/
theorem property1_consistent_subset [Fintype P] [DecidableEq P] {len : ℕ}
    {S : P → Fin len → W} {Q R : Finset (Fin len)}
    (hS : IsQCorrelated S Q) (hRQ : R ⊆ Q) {i : P} {v : W}
    (hiR : ∀ k ∈ R, S i k = v) {ℒ : Finset (List W)}
    (hℒ : ℒ ⊆ (univ.erase i).image (fun j => restrictList (S j) R)) :
    IsConsistent v ℒ :=
  (property1_consistent hS hRQ hiR (univ.erase i) (notMem_erase i univ)).subset hℒ

end Property1

/-! ### Property 2 (`property2`, `main.tex:151-161`) -/

section Property2

/-- Property 2 (deterministic indistinguishability, `property2`, `main.tex:151-161`):
given any `$Q$-correlated` family `S`, a hidden party `i`, any value `v : W`, any list set `ℒ`,
and any nonempty position set `R`, there exists a correlated position set `Q' ⊆ Q` and a
`$Q'$-correlated` family `S'` that agrees identically with `S` on every other party `j ≠ i` yet
makes `(v, insert (S'_i)^R ℒ)` inconsistent. Thus, without knowing `S i` and `Q`, no choice of
`ℒ` and nonempty `R` can guarantee consistency. -/
theorem property2_no_guarantee_deterministic {P W : Type*} [DecidableEq W]
    {len : ℕ} {S : P → Fin len → W} {Q : Finset (Fin len)} (hS : IsQCorrelated S Q)
    (i : P) (v : W) (ℒ : Finset (List W)) {R : Finset (Fin len)} (hR : R.Nonempty) :
    ∃ (Q' : Finset (Fin len)) (S' : P → Fin len → W),
      Q' ⊆ Q ∧ IsQCorrelated S' Q' ∧ (∀ j, j ≠ i → S' j = S j) ∧
      ¬ IsConsistent v (insert (restrictList (S' i) R) ℒ) := by
  classical
  rcases hR with ⟨k₀, hk₀⟩
  let Q' : Finset (Fin len) := Q.erase k₀
  let f : Fin len → W := Function.update (S i) k₀ v
  let S' : P → Fin len → W := Function.update S i f
  refine ⟨Q', S', erase_subset k₀ Q, ?_, ?_, ?_⟩
  · refine (hS.mono (erase_subset k₀ Q)).update_outside i f ?_
    intro k hk
    have hne : k ≠ k₀ := (mem_erase.mp hk).1
    simp [f, hne]
  · intro j hj
    simp [S', hj]
  · refine not_isConsistent_of_mem (mem_insert_self _ _) ?_
    refine mem_restrictList_iff.mpr ⟨k₀, hk₀, ?_⟩
    simp [S', f]

/-- Property 2 with fixed known `Q` for a fresh value `v` (`main.tex:118,157`): when
`|P| < |W|` (matching `w ≥ n` with `W = {0, ..., w}`), even if the correlated set `Q` is known
and held fixed, if at some `k₀ ∈ R` the target value `v` does not appear among the known lists
`{S j k₀ | j ≠ i}`, there exists a `$Q$-correlated` completion `S'` agreeing with `S` on all
`j ≠ i` for which `(v, insert (S'_i)^R ℒ)` is inconsistent. -/
theorem property2_no_guarantee_fixed_Q_of_fresh {P W : Type*} [DecidableEq W]
    {len : ℕ} {S : P → Fin len → W} {Q : Finset (Fin len)} (hS : IsQCorrelated S Q)
    (i : P) (v : W) (ℒ : Finset (List W)) {R : Finset (Fin len)}
    {k₀ : Fin len} (hk₀ : k₀ ∈ R) (hfresh : ∀ j, j ≠ i → S j k₀ ≠ v) :
    ∃ S' : P → Fin len → W,
      IsQCorrelated S' Q ∧ (∀ j, j ≠ i → S' j = S j) ∧
      ¬ IsConsistent v (insert (restrictList (S' i) R) ℒ) := by
  classical
  let f : Fin len → W := Function.update (S i) k₀ v
  let S' : P → Fin len → W := Function.update S i f
  refine ⟨S', ?_, ?_, ?_⟩
  · intro a b hab k hk
    by_cases hk0 : k = k₀
    · subst hk0
      by_cases ha : a = i
      · subst ha
        have hb : b ≠ a := Ne.symm hab
        simp only [S', f, Function.update_self, Function.update_of_ne hb]
        exact Ne.symm (hfresh b hb)
      · by_cases hb : b = i
        · subst hb
          simp only [S', f, Function.update_self, Function.update_of_ne ha]
          exact hfresh a ha
        · simp only [S', Function.update_of_ne ha, Function.update_of_ne hb]
          exact hS hab k hk
    · have hf : f k = S i k := by simp [f, hk0]
      by_cases ha : a = i
      · subst ha
        have hb : b ≠ a := Ne.symm hab
        simp only [S', Function.update_self, Function.update_of_ne hb, hf]
        exact hS hab k hk
      · by_cases hb : b = i
        · subst hb
          simp only [S', Function.update_self, Function.update_of_ne ha, hf]
          exact hS hab k hk
        · simp only [S', Function.update_of_ne ha, Function.update_of_ne hb]
          exact hS hab k hk
  · intro j hj
    simp [S', hj]
  · refine not_isConsistent_of_mem (mem_insert_self _ _) ?_
    refine mem_restrictList_iff.mpr ⟨k₀, hk₀, ?_⟩
    simp [S', f]

/-- Counting witness for the cardinality hypothesis `w ≥ n` (`main.tex:118,157`): whenever
`Fintype.card P ≤ w`, for any party `i` and any column `k`, at least two values in
`ZMod (w + 1)` are absent from the other `|P| - 1` lists (so `S i k` is never uniquely determined
by `{S j k | j ≠ i}`). -/
theorem exists_two_unused_values {P : Type*} [Fintype P] {w : ℕ}
    (hw : Fintype.card P ≤ w) (i : P) (col : P → ZMod (w + 1)) :
    ∃ a b : ZMod (w + 1), a ≠ b ∧
      (∀ j, j ≠ i → col j ≠ a) ∧ (∀ j, j ≠ i → col j ≠ b) := by
  classical
  let used : Finset (ZMod (w + 1)) := (univ.erase i).image col
  have hcard_pos : 1 ≤ Fintype.card P := Fintype.card_pos_iff.mpr ⟨i⟩
  have hcard_used : used.card ≤ w - 1 := by
    have h1 : used.card ≤ (univ.erase i).card := card_image_le
    have h2 : (univ.erase i).card = Fintype.card P - 1 := by
      rw [card_erase_of_mem (mem_univ i), card_univ]
    omega
  have hcard_compl : 2 ≤ (univ \ used).card := by
    rw [card_sdiff, inter_univ, card_univ, ZMod.card]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < (univ \ used).card)
  refine ⟨a, b, hab, ?_, ?_⟩
  · intro j hj hja
    have : a ∈ used := mem_image.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, hja⟩
    exact (mem_sdiff.mp ha).2 this
  · intro j hj hjb
    have : b ∈ used := mem_image.mpr ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, hjb⟩
    exact (mem_sdiff.mp hb).2 this

/-- Boundary check for Property 2: when `R = ∅`, `(v, {L_i^∅})` is vacuously consistent for every
`v` and `S`, illustrating why `R.Nonempty` is required in Property 2. -/
theorem property2_empty_vacuous {P W : Type*} {len : ℕ} (S : P → Fin len → W) (i : P) (v : W) :
    IsConsistent v ({restrictList (S i) ∅} : Finset (List W)) := by
  rw [restrictList_empty, isConsistent_singleton_iff]
  simp

end Property2

/-! ### Worked Examples (`main.tex:120` and `main.tex:149`) and Non-Vacuity Witness -/

section Examples

/-- The four 7-element lists over `W = {0, 1, 2, 3}` from the Example in `main.tex:120`.
(Note: `main.tex:120` uses `n = 4` and `w = 3`, with `|W| = 4 = n` rather than `w ≥ n`.) -/
def exampleLists : Fin 4 → Fin 7 → ZMod 4
  | 0, k => ([1, 2, 0, 0, 3, 2, 3] : List (ZMod 4))[k.val]'(by exact k.isLt)
  | 1, k => ([2, 1, 3, 0, 0, 0, 2] : List (ZMod 4))[k.val]'(by exact k.isLt)
  | 2, k => ([0, 3, 1, 3, 1, 1, 0] : List (ZMod 4))[k.val]'(by exact k.isLt)
  | 3, k => ([3, 0, 2, 2, 2, 3, 1] : List (ZMod 4))[k.val]'(by exact k.isLt)

/-- Verification of `main.tex:120` (positive): `exampleLists` is `$Q$-correlated` for
`Q = {1, 2, 3, 5, 6, 7}` (0-indexed `{0, 1, 2, 4, 5, 6}`). -/
theorem example_isQCorrelated :
    IsQCorrelated exampleLists ({0, 1, 2, 4, 5, 6} : Finset (Fin 7)) := by
  unfold IsQCorrelated
  decide

/-- Verification of `main.tex:120` (negative): `exampleLists` is not `$Q$-correlated` for
`Q = {3, 4, 5}` (0-indexed `{2, 3, 4}`), since lists 1 and 2 agree at position 4 (index `3`). -/
theorem example_not_isQCorrelated :
    ¬ IsQCorrelated exampleLists ({2, 3, 4} : Finset (Fin 7)) := by
  intro h
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  have hmem : (3 : Fin 7) ∈ ({2, 3, 4} : Finset (Fin 7)) := by decide
  exact h h01 3 hmem (by simp [exampleLists])

/-- Verification of the Example after Property 1 (`main.tex:149`): for `v = 2`, `L_1`, and
`R = {2, 6}` (0-indexed `{1, 5}`), `(2, {L_j^R | j ≠ 1})` is consistent. -/
theorem example_property1_consistent :
    IsConsistent (2 : ZMod 4)
      ((univ.erase (0 : Fin 4)).image
        (fun j => restrictList (exampleLists j) ({1, 5} : Finset (Fin 7)))) := by
  refine property1_consistent example_isQCorrelated ?_ ?_ (univ.erase 0) (notMem_erase 0 univ)
  · decide
  · intro k hk
    fin_cases k <;> simp_all [exampleLists]

/-- Non-vacuity witness satisfying the standing inequality `w ≥ n` (`n = 4, w = 4`, `|W| = 5`):
a concrete `$Q$-correlated` family with nonempty proper `Q` and a consistent Property 1 pair. -/
theorem exists_isQCorrelated_with_w_ge_n :
    ∃ (Q : Finset (Fin 5)) (S : Fin 4 → Fin 5 → ZMod 5),
      Q.Nonempty ∧ Q ≠ univ ∧ IsQCorrelated S Q ∧
      ∃ (R : Finset (Fin 5)), R ⊆ Q ∧ R.Nonempty ∧
        (∀ k ∈ R, S 0 k = 0) ∧
        IsConsistent (0 : ZMod 5)
          ((univ.erase (0 : Fin 4)).image (fun j => restrictList (S j) R)) := by
  let Q : Finset (Fin 5) := {0, 1, 2, 3}
  let S : Fin 4 → Fin 5 → ZMod 5 := fun i k =>
    if k = 4 then 0 else ((i.val : ZMod 5) + (k.val : ZMod 5))
  have hQ : IsQCorrelated S Q := by
    intro i j hij k hk
    have hk4 : k ≠ 4 := by
      fin_cases k <;> simp_all [Q]
    simp only [S, hk4, ↓reduceIte]
    intro heq
    apply hij
    have heq' : (i.val : ZMod 5) = (j.val : ZMod 5) := add_right_cancel heq
    have hval : i.val % 5 = j.val % 5 := by
      have := congrArg ZMod.val heq'
      simpa [ZMod.val_natCast] using this
    exact Fin.ext (by omega)
  refine ⟨Q, S, ⟨0, by decide⟩, ?_, hQ, {0}, by decide, ⟨0, by decide⟩, ?_, ?_⟩
  · intro h
    have : (4 : Fin 5) ∈ Q := h ▸ mem_univ 4
    exact absurd this (by decide)
  · intro k hk
    have hk0 : k = 0 := mem_singleton.mp hk
    subst hk0
    simp [S]
  · refine property1_consistent hQ (by decide) ?_ (univ.erase 0) (notMem_erase 0 univ)
    intro k hk
    have hk0 : k = 0 := mem_singleton.mp hk
    subst hk0
    simp [S]

end Examples

end Papers.arxiv_2112_09437

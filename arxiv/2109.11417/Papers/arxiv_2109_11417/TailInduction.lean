module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laia Amorós, Oleksandra Gasanova, Laura
   Jakobsson, "A machine learning approach to commutative algebra: Distinguishing table vs
   non-table ideals", arXiv:2109.11417, https://arxiv.org/abs/2109.11417. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11417.FirstVariable

/-!
# Inductive Colon Decomposition of Normal-Form Tables

Inductive colon subtable `Table.tailSubtable`, colon-ideal decomposition, normal-form component
splitting, and simplicial-complex dimension shift (`\label{rem: induction}`) in `MvPolynomial σ K`
(`arXiv:2109.11417v1`, §2.4) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.11417».Table.tailEmb`, `Papers.«arxiv-2109.11417».Table.tailSubtable`:
  deleting column `0` and row `1` while subtracting row `1` from the top row.
- `Papers.«arxiv-2109.11417».Table.colon_labeledIdeal_eq_singleton_sup_tailSubtable`: exact
  colon identity dividing `T.labeledIdeal K vars` by `x₁^{d₁ - α_{1,1}}`.
- `Papers.«arxiv-2109.11417».Table.IsNormalForm.tailSubtable_split`: normal-form splitting into
  one `(s - 1)`-color component plus unconstrained singletons.
- `Papers.«arxiv-2109.11417».Table.IsNormalForm.dimension_tailSubtable_and_colon`: dimension drop
  `s ↦ s - 1` on `S(J)` and `S(J')` (`\label{rem: induction}`).

## Source correspondence

Formalizes `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`)
under standard Lean axioms: §2.4 Remark 2.27 (`\label{rem: induction}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_11417

open MvPolynomial

/-! ### 1. Monomial-ideal decomposition and sum helpers -/

section MonomialHelpers
variable {σ K : Type*} [CommSemiring K]

private lemma sum_fin_succ_filter_lt_succ {s' : ℕ} (k : ℕ) (f : Fin (s' + 1) → ℕ) :
    (∑ u : Fin (s' + 1) with u.1 < k + 1, f u) = f 0 + ∑ i : Fin s' with i.1 < k, f i.succ := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero,
    ite_eq_left (Nat.zero_lt_succ k)]
  exact congrArg (f 0 + ·) (Finset.sum_congr rfl fun i _ ↦ by
    simp only [Fin.val_succ, Nat.add_lt_add_iff_right])

private lemma sum_tail_filter_lt {s : ℕ} (hs : 0 < s) (k : ℕ) (f : Fin s → ℕ) :
    (∑ i : Fin (s - 1) with i.1 < k, f ⟨i.1 + 1, by omega⟩) + f ⟨0, hs⟩ =
      ∑ u : Fin s with u.1 < k + 1, f u := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [add_comm]; exact (sum_fin_succ_filter_lt_succ k f).symm

private lemma sum_filter_lt_one_eq_zero {s : ℕ} (hs : 0 < s) (f : Fin s → ℕ) :
    (∑ u : Fin s with u.1 < 1, f u) = f ⟨0, hs⟩ := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [sum_fin_succ_filter_lt_succ 0 f]; simp

private lemma biSup_cons {α β : Type*} [CompleteLattice β] (x : α) (xs : List α) (f : α → β) :
    (⨆ y ∈ x :: xs, f y) = f x ⊔ ⨆ y ∈ xs, f y :=
  le_antisymm (iSup₂_le fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ le_sup_left)
      fun hy' ↦ (le_iSup₂ (f := fun z (_ : z ∈ xs) ↦ f z) y hy').trans le_sup_right)
    (sup_le (le_iSup₂ (f := fun z (_ : z ∈ x :: xs) ↦ f z) x List.mem_cons_self)
      (iSup₂_le fun y hy ↦ le_iSup₂ (f := fun z (_ : z ∈ x :: xs) ↦ f z) y
        (List.mem_cons_of_mem x hy)))

private lemma support_monomial_one [Nontrivial K] (α : σ →₀ ℕ) :
    (monomial α (1 : K)).support = {α} := by
  classical rw [support_monomial, ite_eq_right one_ne_zero]

/-- Support of every minimal generator of `T.labeledIdeal K vars` lies in `Set.range vars`. -/
theorem support_subset_range_of_mem_minimal_labeledIdeal [Nontrivial K]
    {s n : ℕ} (T : Table s n) (vars : Fin n ↪ σ) {α : σ →₀ ℕ}
    (hα : α ∈ minimalMonomialExponents (T.labeledIdeal K vars)) :
    (α.support : Set σ) ⊆ Set.range vars := by
  rw [T.minimalMonomialExponents_labeledIdeal_eq vars] at hα
  obtain ⟨α₀, _, rfl⟩ := hα; intro v hv
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hv
  by_contra hnot; exact hv (Finsupp.embDomain_of_notMem_range _ _ _ hnot)

/-- Upper-set membership characterization for a singleton labeled table ideal `(X x ^ d)`. -/
theorem mem_monomialUpperSet_singleton_iff [Nontrivial K] {x : σ} {d : ℕ} {β : σ →₀ ℕ} :
    β ∈ monomialUpperSet ((LabeledTable.singleton x d).ideal K) ↔ d ≤ β x := by
  rw [mem_monomialUpperSet_iff, LabeledTable.singleton_ideal, X_pow_eq_monomial,
    show ({monomial (Finsupp.single x d) (1 : K)} : Set (MvPolynomial σ K)) =
      (fun α : σ →₀ ℕ ↦ monomial α (1 : K)) '' {Finsupp.single x d} by simp,
    mem_ideal_span_monomial_image, support_monomial_one]
  simp [Finsupp.single_le_iff]

private lemma mem_minimalMonomialExponents_singleton_eq [Nontrivial K] {x : σ} {d : ℕ}
    {α : σ →₀ ℕ} (hα : α ∈ minimalMonomialExponents ((LabeledTable.singleton x d).ideal K)) :
    α = Finsupp.single x d :=
  (hα.eq_of_le (mem_monomialUpperSet_singleton_iff.mpr (by rw [Finsupp.single_eq_same]))
    (Finsupp.single_le_iff.mpr (mem_monomialUpperSet_singleton_iff.mp hα.prop))).symm

private lemma minimalMonomialExponents_sup_disjoint [Nontrivial K]
    {I₁ I₂ : Ideal (MvPolynomial σ K)} (hI₁ : IsMonomialIdeal I₁) (hI₂ : IsMonomialIdeal I₂)
    {S₁ S₂ : Set σ} (hdisj : Disjoint S₁ S₂)
    (hsub₁ : ∀ α ∈ minimalMonomialExponents I₁, α ≠ 0 ∧ (α.support : Set σ) ⊆ S₁)
    (hsub₂ : ∀ β ∈ minimalMonomialExponents I₂, β ≠ 0 ∧ (β.support : Set σ) ⊆ S₂) :
    minimalMonomialExponents (I₁ ⊔ I₂) =
      minimalMonomialExponents I₁ ∪ minimalMonomialExponents I₂ := by
  ext α; constructor
  · intro hα
    rcases (hI₁.monomial_mem_sup_iff hI₂).mp hα.prop with h1 | h2 <;>
      obtain ⟨β, hβmin, hβα⟩ := exists_minimalMonomialExponents_le ‹_›
    · exact Or.inl ((hα.eq_of_le ((hI₁.monomial_mem_sup_iff hI₂).mpr (Or.inl hβmin.prop)) hβα) ▸
        hβmin)
    · exact Or.inr ((hα.eq_of_le ((hI₁.monomial_mem_sup_iff hI₂).mpr (Or.inr hβmin.prop)) hβα) ▸
        hβmin)
  · have hdir (Ia Ib : Ideal (MvPolynomial σ K)) (hIa : IsMonomialIdeal Ia)
        (hIb : IsMonomialIdeal Ib) (Sa Sb : Set σ) (hd : Disjoint Sa Sb)
        (hsb : ∀ β ∈ minimalMonomialExponents Ib, β ≠ 0 ∧ (β.support : Set σ) ⊆ Sb)
        {γ : σ →₀ ℕ} (hγ : γ ∈ minimalMonomialExponents Ia) (hγS : (γ.support : Set σ) ⊆ Sa) :
        γ ∈ minimalMonomialExponents (Ia ⊔ Ib) := by
      refine ⟨(hIa.monomial_mem_sup_iff hIb).mpr (Or.inl hγ.prop), fun δ hδ hδγ ↦ ?_⟩
      rcases (hIa.monomial_mem_sup_iff hIb).mp hδ with hδa | hδb
      · exact hγ.le_of_le hδa hδγ
      · exfalso; obtain ⟨β, hβmin, hβδ⟩ := exists_minimalMonomialExponents_le hδb
        obtain ⟨hβne, hβS⟩ := hsb β hβmin
        obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hβne
        exact hd.le_bot ⟨hγS ((Finsupp.support_mono (hβδ.trans hδγ)) hv), hβS hv⟩
    rintro (hα | hα)
    · exact hdir I₁ I₂ hI₁ hI₂ S₁ S₂ hdisj hsub₂ hα (hsub₁ α hα).2
    · rw [sup_comm]; exact hdir I₂ I₁ hI₂ hI₁ S₂ S₁ hdisj.symm hsub₁ hα (hsub₂ α hα).2

private lemma mem_minimalMonomialExponents_biSup_singleton [Nontrivial K]
    {isol : List (LabeledTable σ)}
    (hisol : ∀ S ∈ isol, ∃ v d, 0 < d ∧ S = LabeledTable.singleton v d)
    {α : σ →₀ ℕ} (hα : α ∈ minimalMonomialExponents (⨆ S ∈ isol, S.ideal K)) :
    ∃ S ∈ isol, ∃ v d, 0 < d ∧ S = LabeledTable.singleton v d ∧ α = Finsupp.single v d := by
  have hbi : (⨆ S ∈ isol, S.ideal K) =
      Ideal.span ((fun γ : σ →₀ ℕ ↦ monomial γ (1 : K)) ''
        ⋃ S ∈ isol, minimalMonomialExponents (S.ideal K)) := by
    refine le_antisymm (iSup₂_le fun S hS ↦ ?_) (Ideal.span_le.mpr ?_)
    · rw [(S.isMonomialIdeal_ideal K).eq_span_minimalMonomialExponents]
      exact Ideal.span_mono (Set.image_mono (Set.subset_iUnion₂ (s := fun A _ ↦
        minimalMonomialExponents (A.ideal K)) S hS))
    · rintro _ ⟨γ, hγ, rfl⟩; obtain ⟨S, hS, hγS⟩ := Set.mem_iUnion₂.mp hγ
      exact Ideal.mem_iSup_of_mem S (Ideal.mem_iSup_of_mem hS hγS.prop)
  have hmem : monomial α (1 : K) ∈ ⨆ S ∈ isol, S.ideal K := hα.prop
  rw [hbi, mem_ideal_span_monomial_image, support_monomial_one] at hmem
  obtain ⟨δ, hδ, hδα⟩ := hmem α (Finset.mem_singleton_self α)
  obtain ⟨S, hS, hδS⟩ := Set.mem_iUnion₂.mp hδ; obtain ⟨v, d, hd, rfl⟩ := hisol S hS
  have hsingle_mem : Finsupp.single v d ∈ monomialUpperSet (⨆ S ∈ isol, S.ideal K) := by
    refine mem_monomialUpperSet_iff.mpr (Ideal.mem_iSup_of_mem (LabeledTable.singleton v d)
      (Ideal.mem_iSup_of_mem hS ?_))
    rw [LabeledTable.singleton_ideal, ← X_pow_eq_monomial]; exact Ideal.subset_span rfl
  exact ⟨_, hS, v, d, hd, rfl, (hα.eq_of_le hsingle_mem
    ((Finsupp.single_le_iff.mpr (mem_monomialUpperSet_singleton_iff.mp hδS.prop)).trans hδα)).symm⟩

end MonomialHelpers

/-! ### 2. Inductive colon subtable and normal-form splitting (Remark 2.27) -/

namespace Table
section TailSubtable
variable {s n : ℕ}

/-- Tail column embedding `Fin (n - 1) ↪ Fin n` sending `j ↦ j + 1`. -/
def tailEmb (n : ℕ) : Fin (n - 1) ↪ Fin n :=
  ⟨fun j ↦ ⟨j.1 + 1, by omega⟩, fun _ _ h ↦ Fin.ext (Nat.succ.inj (Fin.mk.inj h))⟩

lemma tailEmb_def (n : ℕ) : tailEmb n =
    ⟨fun j ↦ ⟨j.1 + 1, by omega⟩, fun _ _ h ↦ Fin.ext (Nat.succ.inj (Fin.mk.inj h))⟩ := by rfl

@[simp, grind =] lemma tailEmb_apply (n : ℕ) (j : Fin (n - 1)) :
    tailEmb n j = ⟨j.1 + 1, by omega⟩ := by rfl

private def tailSubtableEntry (T : Table s n) (hs : 0 < s) :
    Fin (s - 1 + 1) → Fin (n - 1) → ℕ
  | ⟨0, _⟩, j => T.entry 0 (tailEmb n j) - T.entry ⟨1, Nat.succ_lt_succ hs⟩ (tailEmb n j)
  | ⟨i + 1, _⟩, j => T.entry ⟨i + 2, by omega⟩ (tailEmb n j)

/-- Deleting column `0` and row `1` while subtracting row `1` from top row `d`. -/
def tailSubtable (T : Table s n) (hs : 0 < s) : Table (s - 1) (n - 1) where
  lt_cols := by have := T.lt_cols; omega
  entry := Matrix.of (tailSubtableEntry T hs)
  entry_eq_zero_of_gt u j hj :=
    T.entry_eq_zero_of_gt ⟨u.1 + 1, by omega⟩ (tailEmb n j) (Nat.succ_lt_succ hj)
  col_sum_le j := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    have hsplit := Fin.sum_univ_succ (fun u : Fin (s' + 1) ↦ T.entry u.succ (tailEmb n j))
    have hcol := T.col_sum_le (tailEmb n j)
    rw [Fin.succ_zero_eq_one] at hsplit
    have hcol' : T.entry 1 (tailEmb n j) + ∑ i : Fin s', T.entry i.succ.succ (tailEmb n j) ≤
        T.entry 0 (tailEmb n j) := by rw [← hsplit]; exact hcol
    change (∑ i : Fin s', T.entry ⟨i.1 + 2, by omega⟩ (tailEmb n j)) ≤
      T.entry 0 (tailEmb n j) - T.entry 1 (tailEmb n j)
    have hsum_eq : (∑ i : Fin s', T.entry ⟨i.1 + 2, by omega⟩ (tailEmb n j)) =
        ∑ i : Fin s', T.entry i.succ.succ (tailEmb n j) :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hsum_eq]; omega
  color_sum_eq k := by
    let k' : Fin s := ⟨k.1 + 1, by omega⟩
    let ck : Fin (n - 1) := ⟨k.1, k.2.trans (by have := T.lt_cols; omega)⟩
    have hcol := T.color_sum_eq k'
    rw [show (⟨k'.1, k'.2.trans T.lt_cols⟩ : Fin n) = tailEmb n ck from Fin.ext rfl] at hcol
    have hsplit := sum_tail_filter_lt hs k.1 (fun u : Fin s ↦ T.entry u.succ (tailEmb n ck))
    have hsum2 : (∑ j : Fin (n - 1) with k.1 < j.1, T.entry ⟨k.1 + 2, by omega⟩ (tailEmb n j)) =
        ∑ j : Fin n with k'.1 < j.1, T.entry k'.succ j :=
      Finset.sum_bij (fun j _ ↦ tailEmb n j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hj).2; change k.1 + 1 < j.1 + 1; omega⟩)
        (fun _ _ _ _ h ↦ (tailEmb n).injective h)
        (fun j hj ↦ let hlt := (Finset.mem_filter.mp hj).2
          ⟨⟨j.1 - 1, by have := j.2; change k.1 + 1 < j.1 at hlt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change k.1 + 1 < j.1 at hlt; dsimp; omega⟩,
            Fin.ext (by simp [tailEmb_apply]; change k.1 + 1 < j.1 at hlt; omega)⟩)
        (fun _ _ ↦ rfl)
    have hdiag : (if h : k.1 + 1 < s - 1 then
          T.entry ⟨k.1 + 3, by omega⟩ (tailEmb n ⟨k.1 + 1, h.trans (by have := T.lt_cols; omega)⟩)
        else 0) =
        (if h : k'.1 + 1 < s then
          T.entry ⟨k'.1 + 2, Nat.succ_lt_succ h⟩ ⟨k'.1 + 1, h.trans T.lt_cols⟩ else 0) := by
      by_cases hk1 : k.1 + 1 < s - 1
      · have hk2 : k'.1 + 1 < s := by dsimp [k']; omega
        rw [dite_eq_left hk1, dite_eq_left hk2]; exact congrArg₂ T.entry (Fin.ext rfl) (Fin.ext rfl)
      · have hk2 : ¬ k'.1 + 1 < s := by dsimp [k']; omega
        rw [dite_eq_right hk1, dite_eq_right hk2]
    have h1_le : T.entry ⟨1, Nat.succ_lt_succ hs⟩ (tailEmb n ck) ≤ T.entry 0 (tailEmb n ck) := by
      simpa using (Finset.single_le_sum (f := fun u : Fin s ↦ T.entry u.succ (tailEmb n ck))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hs⟩ : Fin s))).trans
        (T.col_sum_le (tailEmb n ck))
    have hcol' : T.entry 0 (tailEmb n ck) =
        ((∑ i : Fin (s - 1) with i.1 < k.1, T.entry ⟨i.1 + 2, by omega⟩ (tailEmb n ck)) +
          T.entry ⟨1, Nat.succ_lt_succ hs⟩ (tailEmb n ck)) +
          (∑ j : Fin (n - 1) with k.1 < j.1, T.entry ⟨k.1 + 2, by omega⟩ (tailEmb n j)) +
          (if h : k.1 + 1 < s - 1 then
            T.entry ⟨k.1 + 3, by omega⟩ (tailEmb n ⟨k.1 + 1, h.trans (by have := T.lt_cols; omega)⟩)
          else 0) := by
      rw [hcol, hsum2, hdiag, ← hsplit]; rfl
    have heq0 : T.entry 0 (tailEmb n ck) - T.entry ⟨1, Nat.succ_lt_succ hs⟩ (tailEmb n ck) =
        (∑ i : Fin (s - 1) with i.1 < k.1, T.entry ⟨i.1 + 2, by omega⟩ (tailEmb n ck)) +
          (∑ j : Fin (n - 1) with k.1 < j.1, T.entry ⟨k.1 + 2, by omega⟩ (tailEmb n j)) +
          (if h : k.1 + 1 < s - 1 then
            T.entry ⟨k.1 + 3, by omega⟩ (tailEmb n ⟨k.1 + 1, h.trans (by have := T.lt_cols; omega)⟩)
          else 0) := by rw [hcol']; omega
    exact heq0

@[simp, grind =] lemma tailSubtable_entry_zero (T : Table s n) (hs : 0 < s) (j : Fin (n - 1)) :
    (T.tailSubtable hs).entry 0 j =
      T.entry 0 (tailEmb n j) - T.entry ⟨1, Nat.succ_lt_succ hs⟩ (tailEmb n j) := by rfl

@[simp, grind =] lemma tailSubtable_entry_succ (T : Table s n) (hs : 0 < s) (i : Fin (s - 1))
    (j : Fin (n - 1)) :
    (T.tailSubtable hs).entry i.succ j = T.entry ⟨i.1 + 2, by omega⟩ (tailEmb n j) := by rfl

@[grind =] lemma tailSubtable_diagAlpha (T : Table s n) (hs : 0 < s) (i : Fin (s - 1)) :
    (T.tailSubtable hs).diagAlpha i = T.diagAlpha ⟨i.1 + 1, by omega⟩ := by
  rw [diagAlpha_apply, tailSubtable_entry_succ, diagAlpha_apply]; rfl

theorem IsNormalForm.sum_alpha_lt_tailSubtable {T : Table s n} (hT : T.IsNormalForm)
    (hs : 0 < s) (j : Fin (n - 1)) :
    (∑ i : Fin (s - 1), (T.tailSubtable hs).alpha i j) < (T.tailSubtable hs).entry 0 j := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hcol := ((Table.isNormalForm_iff_of_pos hs).mp hT).2.2 (tailEmb n j)
  have hsplit := Fin.sum_univ_succ (fun u : Fin (s' + 1) ↦ T.entry u.succ (tailEmb n j))
  rw [Fin.succ_zero_eq_one] at hsplit
  simp only [alpha_apply] at hcol
  have hcol' : T.entry 1 (tailEmb n j) + ∑ i : Fin s', T.entry i.succ.succ (tailEmb n j) <
      T.entry 0 (tailEmb n j) := by rw [← hsplit]; exact hcol
  simp only [alpha_apply, tailSubtable_entry_zero, tailSubtable_entry_succ]
  have hsum_eq : (∑ i : Fin s', T.entry ⟨i.1 + 2, by omega⟩ (tailEmb n j)) =
      ∑ i : Fin s', T.entry i.succ.succ (tailEmb n j) := Finset.sum_congr rfl fun _ _ ↦ rfl
  have h1_eq : T.entry ⟨1, Nat.succ_lt_succ hs⟩ (tailEmb n j) = T.entry 1 (tailEmb n j) := rfl
  change (∑ i : Fin s', T.entry ⟨i.1 + 2, by omega⟩ (tailEmb n j)) <
    T.entry 0 (tailEmb n j) - T.entry ⟨1, Nat.succ_lt_succ hs⟩ (tailEmb n j)
  rw [hsum_eq, h1_eq]; omega

theorem IsNormalForm.tailSubtable_isProper {T : Table s n} (hT : T.IsNormalForm) (hs : 0 < s) :
    (T.tailSubtable hs).IsProper :=
  isProper_of_sum_alpha_lt _ (hT.sum_alpha_lt_tailSubtable hs)

theorem IsNormalForm.tailSubtable_diagAlpha_ne_zero {T : Table s n} (hT : T.IsNormalForm)
    (hs : 0 < s) (i : Fin (s - 1)) : (T.tailSubtable hs).diagAlpha i ≠ 0 := by
  rw [tailSubtable_diagAlpha]
  exact ((Table.isNormalForm_iff_of_pos hs).mp hT).1 ⟨i.1 + 1, by omega⟩

theorem IsNormalForm.tailSubtable_isNormalForm_of_eq_one {T : Table s n} (hT : T.IsNormalForm)
    (hs1 : s = 1) : (T.tailSubtable (hs1 ▸ Nat.zero_lt_one)).IsNormalForm := by
  subst hs1; rw [isNormalForm_zero_iff]
  exact (hT.tailSubtable_isProper Nat.zero_lt_one).topEntry_pos

private lemma tailSubtable_genExp_embDomain {σ : Type*} (T : Table s n)
    (hs : 0 < s) (vars : Fin n ↪ σ) (q : Fin (s - 1 + 1)) (j : Fin (n - 1)) :
    ((T.tailSubtable hs).genExp q j).embDomain ((tailEmb n).trans vars) =
      (T.genExp ⟨q.1 + 1, by omega⟩ (tailEmb n j)).embDomain vars -
        Finsupp.single (vars ⟨0, hs.trans T.lt_cols⟩)
          (T.entry 0 ⟨0, hs.trans T.lt_cols⟩ - T.diagAlpha ⟨0, hs⟩) := by
  ext v; rw [Finsupp.tsub_apply]
  by_cases hv : v ∈ Set.range vars
  · obtain ⟨t, rfl⟩ := hv; rw [Finsupp.embDomain_apply_self]
    rcases Nat.eq_zero_or_pos t.1 with ht0 | htpos
    · obtain rfl : t = ⟨0, hs.trans T.lt_cols⟩ := Fin.ext ht0
      have hnot : vars ⟨0, hs.trans T.lt_cols⟩ ∉ Set.range ((tailEmb n).trans vars) := by
        rintro ⟨t', ht'⟩; have hval := congrArg Fin.val (vars.injective ht')
        change (tailEmb n t').1 = 0 at hval; rw [tailEmb_apply] at hval; dsimp at hval; omega
      rw [Finsupp.embDomain_of_notMem_range _ _ _ hnot,
        T.genExp_apply_of_lt _ _ _ (Nat.succ_pos q.1),
        ← T.sum_entry_lt_eq_sum_le_of_lt ⟨1, Nat.succ_lt_succ hs⟩ _ Nat.zero_lt_one,
        sum_filter_lt_one_eq_zero hs, ← T.diagAlpha_apply ⟨0, hs⟩,
        Finsupp.single_eq_same, Nat.sub_self]
    · let t' : Fin (n - 1) := ⟨t.1 - 1, by have := t.2; omega⟩
      have ht'_eq : tailEmb n t' = t := Fin.ext (by simp [tailEmb_apply, t']; omega)
      have hne : vars t ≠ vars ⟨0, hs.trans T.lt_cols⟩ :=
        vars.injective.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      have hsingle : Finsupp.single (vars ⟨0, hs.trans T.lt_cols⟩)
          (T.entry 0 ⟨0, hs.trans T.lt_cols⟩ - T.diagAlpha ⟨0, hs⟩)
          (((tailEmb n).trans vars) t') = 0 :=
        Finsupp.single_eq_of_ne (by rw [Function.Embedding.trans_apply, ht'_eq]; exact hne)
      rw [← ht'_eq, show vars (tailEmb n t') = ((tailEmb n).trans vars) t' from rfl,
        Finsupp.embDomain_apply_self, hsingle, Nat.sub_zero, genExp_apply, genExp_apply]
      have hcond : ((tailEmb n t').1 < (⟨q.1 + 1, by omega⟩ : Fin (s + 1)).1 ∨
          tailEmb n t' = tailEmb n j) ↔ (t'.1 < q.1 ∨ t' = j) := by
        rw [(tailEmb n).injective.eq_iff, tailEmb_apply]; dsimp; omega
      by_cases h : t'.1 < q.1 ∨ t' = j
      · rw [ite_eq_left h, ite_eq_left (hcond.mpr h), tailSubtable_entry_zero,
          ← sum_tail_filter_lt hs q.1 (fun u ↦ T.entry u.succ (tailEmb n t'))]
        have hrem : (∑ u : Fin (s - 1) with u.1 < q.1, (T.tailSubtable hs).entry u.succ t') =
            ∑ u : Fin (s - 1) with u.1 < q.1, T.entry ⟨u.1 + 2, by omega⟩ (tailEmb n t') :=
          Finset.sum_congr rfl fun u _ ↦ tailSubtable_entry_succ T hs u t'
        rw [hrem]
        change T.entry 0 (tailEmb n t') - T.entry ⟨1, Nat.succ_lt_succ hs⟩ (tailEmb n t') -
          ∑ u : Fin (s - 1) with u.1 < q.1, T.entry ⟨u.1 + 2, by omega⟩ (tailEmb n t') =
          T.entry 0 (tailEmb n t') - ((∑ u : Fin (s - 1) with u.1 < q.1,
            T.entry ⟨u.1 + 2, by omega⟩ (tailEmb n t')) +
            T.entry ⟨1, Nat.succ_lt_succ hs⟩ (tailEmb n t'))
        omega
      · rw [ite_eq_right h, ite_eq_right (mt hcond.mp h)]
  · have hv' : v ∉ Set.range ((tailEmb n).trans vars) := fun ⟨t, ht⟩ ↦ hv ⟨tailEmb n t, ht⟩
    have hv0 : v ≠ vars ⟨0, hs.trans T.lt_cols⟩ := fun h ↦ hv ⟨_, h.symm⟩
    rw [Finsupp.embDomain_of_notMem_range _ _ _ hv, Finsupp.embDomain_of_notMem_range _ _ _ hv',
      Finsupp.single_eq_of_ne hv0, Nat.sub_zero]

/-- Dividing `T.labeledIdeal K vars` by `x₁^{d₁ - α_{1,1}}` splits off `(x₁^{α_{1,1}})` plus
the shifted `(s - 1, n - 1)`-table ideal
`(T.tailSubtable hs).labeledIdeal K ((tailEmb n).trans vars)`. -/
theorem colon_labeledIdeal_eq_singleton_sup_tailSubtable {σ : Type*} (T : Table s n)
    (hs : 0 < s) (K : Type*) [CommSemiring K] (vars : Fin n ↪ σ) :
    (T.labeledIdeal K vars).colon
        ({(X (vars ⟨0, hs.trans T.lt_cols⟩) : MvPolynomial σ K) ^
          (T.entry 0 ⟨0, hs.trans T.lt_cols⟩ - T.diagAlpha ⟨0, hs⟩)} : Set (MvPolynomial σ K)) =
      (LabeledTable.singleton (vars ⟨0, hs.trans T.lt_cols⟩) (T.diagAlpha ⟨0, hs⟩)).ideal K ⊔
        (T.tailSubtable hs).labeledIdeal K ((tailEmb n).trans vars) := by
  let x₁ := vars ⟨0, hs.trans T.lt_cols⟩; let d₁ := T.entry 0 ⟨0, hs.trans T.lt_cols⟩
  let a₁₁ := T.diagAlpha ⟨0, hs⟩; let γ : σ →₀ ℕ := Finsupp.single x₁ (d₁ - a₁₁)
  let vars' : Fin (n - 1) ↪ σ := (tailEmb n).trans vars
  have hcol : (T.labeledIdeal K vars).colon
      ({(X x₁ : MvPolynomial σ K) ^ (d₁ - a₁₁)} : Set (MvPolynomial σ K)) =
      Ideal.span ((fun α : σ →₀ ℕ ↦ monomial (α - γ) (1 : K)) ''
        (monomialUpperSet (T.labeledIdeal K vars) : Set (σ →₀ ℕ))) := by
    rw [X_pow_eq_monomial]; exact (T.isMonomialIdeal_labeledIdeal K vars).colon_singleton_monomial γ
  have hsing : (LabeledTable.singleton x₁ a₁₁).ideal K =
      Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : K)) '' {Finsupp.single x₁ a₁₁}) := by
    rw [LabeledTable.singleton_ideal, Set.image_singleton, X_pow_eq_monomial]
  rw [hcol, hsing, (T.tailSubtable hs).labeledIdeal_eq_span_monomial K vars',
    ← Ideal.span_union, ← Set.image_union]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨α, hα, rfl⟩
    rcases subsingleton_or_nontrivial K with _ | _
    · change monomial (α - γ) (1 : K) ∈ _
      rw [Subsingleton.elim (monomial (α - γ) (1 : K)) 0]; exact Ideal.zero_mem _
    obtain ⟨⟨⟨r, j⟩, hrj⟩, hle⟩ := (T.mem_monomialUpperSet_labeledIdeal_iff vars).mp hα
    have hsub_le : ∀ v : σ, ((T.genExp r j).embDomain vars - γ) v ≤ (α - γ) v := fun v ↦
      Nat.sub_le_sub_right (hle v) (γ v)
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨q, rfl⟩
    · rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · obtain rfl : j = ⟨0, hs.trans T.lt_cols⟩ := Fin.ext hj0
        refine monomial_one_mem_of_le (α := Finsupp.single x₁ a₁₁) (β := α - γ)
          (le_trans (fun v ↦ ?_) hsub_le) (Ideal.subset_span ⟨_, Or.inl rfl, rfl⟩)
        rw [T.genExp_zero, Finsupp.embDomain_single, Finsupp.tsub_apply]
        by_cases hv : v = vars ⟨0, hs.trans T.lt_cols⟩
        · subst hv; simp only [Finsupp.single_eq_same, γ, x₁, d₁, a₁₁]
          have hle0 := T.diagAlpha_le_topEntry ⟨0, hs⟩; rw [T.diagAlpha_apply] at hle0 ⊢
          dsimp only at hle0 ⊢; omega
        · have h0 : ∀ w : ℕ, Finsupp.single (vars ⟨0, hs.trans T.lt_cols⟩) w v = 0 := fun w ↦
            Finsupp.single_apply_eq_zero.mpr fun h ↦ absurd h hv
          change Finsupp.single (vars ⟨0, hs.trans T.lt_cols⟩) _ v ≤ _
          dsimp only [γ, x₁]; rw [h0, h0, h0]
      · let j' : Fin (n - 1) := ⟨j.1 - 1, by have := j.2; omega⟩
        have hj' : tailEmb n j' = j := Fin.ext (by simp [tailEmb_apply, j']; omega)
        refine monomial_one_mem_of_le
          (α := ((T.tailSubtable hs).genExp 0 j').embDomain vars') (β := α - γ)
          (le_trans (fun v ↦ ?_) hsub_le)
          (Ideal.subset_span ⟨_, Or.inr ⟨⟨(0, j'), Nat.zero_le _⟩, Set.mem_univ _, rfl⟩, rfl⟩)
        rw [genExp_zero, Finsupp.embDomain_single, Finsupp.tsub_apply, genExp_zero,
          Finsupp.embDomain_single, tailSubtable_entry_zero, hj']
        have hne : vars j ≠ x₁ := vars.injective.ne (fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega)
        simp only [vars', Function.Embedding.trans_apply, hj']
        by_cases hv : v = vars j
        · subst hv; rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
          change T.entry 0 j - T.entry ⟨1, Nat.succ_lt_succ hs⟩ j ≤ T.entry 0 j - γ (vars j)
          rw [show γ (vars j) = 0 from
            Finsupp.single_apply_eq_zero.mpr (fun h ↦ absurd h hne), Nat.sub_zero]
          exact Nat.sub_le _ _
        · have h0 : ∀ w : ℕ, Finsupp.single (vars j) w v = 0 := fun w ↦
            Finsupp.single_apply_eq_zero.mpr fun h ↦ absurd h hv
          rw [h0, h0, Nat.zero_sub]
    · have hjpos : 0 < j.1 := Nat.lt_of_lt_of_le (Nat.succ_pos q.1) hrj
      let j' : Fin (n - 1) := ⟨j.1 - 1, by have := j.2; omega⟩
      have hj' : tailEmb n j' = j := Fin.ext (by simp [tailEmb_apply, j']; omega)
      let q' : Fin (s - 1 + 1) := ⟨q.1, by omega⟩
      refine monomial_one_mem_of_le
        (α := ((T.tailSubtable hs).genExp q' j').embDomain vars') (β := α - γ)
        ((le_of_eq ?_).trans hsub_le)
        (Ideal.subset_span ⟨_, Or.inr ⟨⟨(q', j'), by
          change q.1 + 1 ≤ j.1 at hrj; dsimp [q', j']; omega⟩, Set.mem_univ _, rfl⟩, rfl⟩)
      rw [T.tailSubtable_genExp_embDomain hs vars q' j', hj']; rfl
  · rintro _ ⟨β, hβ | hβ, rfl⟩
    · rw [Set.mem_singleton_iff] at hβ; subst hβ
      refine Ideal.subset_span ⟨Finsupp.single x₁ d₁, ?_, ?_⟩
      · change monomial (Finsupp.single x₁ d₁) (1 : K) ∈ T.labeledIdeal K vars
        rw [← X_pow_eq_monomial]
        exact T.X_pow_topEntry_mem_labeledIdeal K vars ⟨0, hs.trans T.lt_cols⟩
      · exact congrArg (fun δ : σ →₀ ℕ ↦ monomial δ (1 : K)) (by
          ext v; simp only [Finsupp.tsub_apply, γ, x₁, d₁, a₁₁]
          by_cases hv : v = vars ⟨0, hs.trans T.lt_cols⟩
          · subst hv; simp only [Finsupp.single_eq_same]
            have hle := T.diagAlpha_le_topEntry ⟨0, hs⟩; rw [T.diagAlpha_apply] at hle ⊢
            dsimp only at hle ⊢; omega
          · have h0 : ∀ w : ℕ, Finsupp.single (vars ⟨0, hs.trans T.lt_cols⟩) w v = 0 := fun w ↦
              Finsupp.single_apply_eq_zero.mpr fun h ↦ absurd h hv
            rw [h0, h0, h0])
    · obtain ⟨⟨⟨q, j'⟩, hqj'⟩, _, rfl⟩ := hβ
      have hq1_le : (⟨q.1 + 1, by omega⟩ : Fin (s + 1)).1 ≤ (tailEmb n j').1 := by
        change q.1 ≤ j'.1 at hqj'; rw [tailEmb_apply]; dsimp; omega
      refine Ideal.subset_span ⟨(T.genExp ⟨q.1 + 1, by omega⟩ (tailEmb n j')).embDomain vars,
        ?_, congrArg (fun δ : σ →₀ ℕ ↦ monomial δ (1 : K))
          (T.tailSubtable_genExp_embDomain hs vars q j').symm⟩
      change monomial _ (1 : K) ∈ T.labeledIdeal K vars
      rw [T.labeledIdeal_eq_span_monomial K vars]
      exact Ideal.subset_span ⟨_, ⟨⟨(⟨q.1 + 1, by omega⟩, tailEmb n j'), hq1_le⟩,
        Set.mem_univ _, rfl⟩, rfl⟩

private lemma isNormalForm_split_aux {σ : Type*} :
    ∀ m s : ℕ, 0 < s → ∀ (T : Table s m) (vars : Fin m ↪ σ),
      (∀ i : Fin s, T.diagAlpha i ≠ 0) →
      (∀ j : Fin m, (∑ i : Fin s, T.alpha i j) < T.entry 0 j) →
      ∃ (L'' : LabeledTable σ) (isol : List (LabeledTable σ)),
        L''.IsNormalForm ∧ L''.s = s ∧ Set.range L''.vars ⊆ Set.range vars ∧
        (∀ k : Fin s, (hk : k.1 < L''.m) → L''.vars ⟨k.1, hk⟩ =
          vars ⟨k.1, k.2.trans T.lt_cols⟩) ∧
        (∀ S ∈ isol, ∃ v d, 0 < d ∧ S = LabeledTable.singleton v d ∧ v ∈ Set.range vars) ∧
        (∀ S ∈ isol, Disjoint (Set.range L''.vars) (Set.range S.vars)) ∧
        isol.Pairwise (fun S₁ S₂ ↦ Disjoint (Set.range S₁.vars) (Set.range S₂.vars)) ∧
        (∀ (K : Type*) [CommSemiring K],
          L''.ideal K ⊔ (⨆ S ∈ isol, S.ideal K) = T.labeledIdeal K vars) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s hs T vars hdiag hlt
    by_cases hzero_col : ∃ j : Fin m, s ≤ j.1 ∧ ∀ i : Fin s, T.alpha i j = 0
    · obtain ⟨j, hj, hzero⟩ := hzero_col
      have hsm := T.succ_lt_cols_of_diagAlpha_ne_zero_of_alpha_eq_zero hs hdiag hj hzero
      let last : Fin m := ⟨m - 1, by omega⟩; let π := Equiv.swap j last
      have hfix : ∀ k : Fin m, k.1 < s → π k = k := fun k hk ↦
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; omega)
          (fun h ↦ by subst h; dsimp [last] at hk; omega)
      let T₀ := T.permuteCols π hfix; let vars₀ := π.toEmbedding.trans vars
      have hzero₀ : ∀ i : Fin s, T₀.alpha i ⟨m - 1, by omega⟩ = 0 := fun i ↦ by
        dsimp only [T₀]; rw [alpha_apply, show (⟨m - 1, by omega⟩ : Fin m) = last from rfl]
        rw [permuteCols_entry, Equiv.swap_apply_right, ← alpha_apply]; exact hzero i
      let T₁ := T₀.dropLastZeroCol hsm hzero₀
      let vars₁ : Fin (m - 1) ↪ σ := (Fin.castLEEmb (by omega : m - 1 ≤ m)).trans vars₀
      have hdiag₁ : ∀ i : Fin s, T₁.diagAlpha i ≠ 0 := fun i ↦ by
        dsimp only [T₁, T₀]; rw [diagAlpha_apply, dropLastZeroCol_entry, permuteCols_entry,
          hfix ⟨i.1, i.2.trans T.lt_cols⟩ i.2, ← diagAlpha_apply]; exact hdiag i
      have hlt₁ : ∀ c : Fin (m - 1), (∑ i : Fin s, T₁.alpha i c) < T₁.entry 0 c := fun c ↦ by
        dsimp only [T₁, T₀]; simp only [alpha_apply, dropLastZeroCol_entry, permuteCols_entry]
        simpa [alpha_apply] using hlt (π ⟨c.1, by omega⟩)
      obtain ⟨L'', isol, hL''nf, hL''s, hsub, hcon, hisol, hdisj, hpw, hid⟩ :=
        ih (m - 1) (by omega) s hs T₁ vars₁ hdiag₁ hlt₁
      let v₀ := vars₀ last; let d₀ := T₀.entry 0 last; let S₀ := LabeledTable.singleton v₀ d₀
      have hd₀_pos : 0 < d₀ :=
        ((T.permuteCols_isProper_iff π hfix).mpr (T.isProper_of_sum_alpha_lt hlt)).topEntry_pos last
      have hv₀_not : v₀ ∉ Set.range vars₁ := fun ⟨c, hc⟩ ↦ by
        have := congrArg Fin.val (vars₀.injective hc); dsimp [last] at this; omega
      refine ⟨L'', S₀ :: isol, hL''nf, hL''s, hsub.trans (fun v ⟨c, hc⟩ ↦ ⟨π ⟨c.1, by omega⟩, hc⟩),
        fun k hk ↦ ?_, ?_, ?_, ?_, fun K _ ↦ ?_⟩
      · rw [hcon k hk]; change vars (π ⟨k.1, by omega⟩) = _; rw [hfix ⟨k.1, by omega⟩ k.2]
      · intro S hS; rcases List.mem_cons.mp hS with rfl | hS
        · exact ⟨v₀, d₀, hd₀_pos, rfl, ⟨π last, rfl⟩⟩
        · obtain ⟨v, d, hd, rfl, c, hc⟩ := hisol S hS
          exact ⟨v, d, hd, rfl, π ⟨c.1, by omega⟩, hc⟩
      · intro S hS; rcases List.mem_cons.mp hS with rfl | hS
        · rw [LabeledTable.range_singleton_vars, Set.disjoint_singleton_right]
          exact fun hmem ↦ hv₀_not (hsub hmem)
        · exact hdisj S hS
      · rw [List.pairwise_cons]; refine ⟨fun S hS ↦ ?_, hpw⟩
        obtain ⟨v, d, _, rfl, hvr⟩ := hisol S hS
        rw [LabeledTable.range_singleton_vars, LabeledTable.range_singleton_vars,
          Set.disjoint_singleton]; rintro rfl; exact hv₀_not hvr
      · rw [biSup_cons, sup_left_comm, hid K, sup_comm]
        exact (T₀.dropLastZeroCol_labeledIdeal_sup_singleton hsm hzero₀ K vars₀).trans
          (T.permuteCols_labeledIdeal K π hfix vars)
    · push Not at hzero_col
      refine ⟨{ s := s, m := m, table := T, vars := vars }, [],
        (LabeledTable.mk_isNormalForm_iff _ _ _ _).mpr ((T.isNormalForm_iff_of_pos hs).mpr
          ⟨hdiag, hzero_col, hlt⟩),
        rfl, Set.Subset.rfl, fun _ _ ↦ rfl, by simp, by simp, .nil, fun K _ ↦ by simp⟩

/-- Normal-form splitting: when `1 < s`, the shifted subtable `T.tailSubtable hs` decomposes
cleanly as a single normal-form component `L''` with `L''.s = s - 1` and shifted constrained
variables `(vars 1, ..., vars (s - 1))`, together with isolated `(0, 1)`-singleton tables on
unconstrained variables. -/
theorem IsNormalForm.tailSubtable_split {σ : Type*} {T : Table s n} (hT : T.IsNormalForm)
    (hs1 : 1 < s) (vars : Fin n ↪ σ) :
    ∃ (L'' : LabeledTable σ) (isol : List (LabeledTable σ)),
      L''.IsNormalForm ∧ L''.s = s - 1 ∧
      Set.range L''.vars ⊆ Set.range ((tailEmb n).trans vars) ∧
      (∀ k : Fin (s - 1), (hk : k.1 < L''.m) → L''.vars ⟨k.1, hk⟩ =
        vars ⟨k.1 + 1, by have := T.lt_cols; omega⟩) ∧
      (∀ S ∈ isol, ∃ v d, 0 < d ∧ S = LabeledTable.singleton v d ∧
        v ∈ Set.range ((tailEmb n).trans vars)) ∧
      (∀ S ∈ isol, Disjoint (Set.range L''.vars) (Set.range S.vars)) ∧
      isol.Pairwise (fun S₁ S₂ ↦ Disjoint (Set.range S₁.vars) (Set.range S₂.vars)) ∧
      (∀ (K : Type*) [CommSemiring K],
        L''.ideal K ⊔ (⨆ S ∈ isol, S.ideal K) =
          (T.tailSubtable (Nat.zero_lt_of_lt hs1)).labeledIdeal K ((tailEmb n).trans vars)) :=
  let hs := Nat.zero_lt_of_lt hs1
  isNormalForm_split_aux (n - 1) (s - 1) (Nat.sub_pos_of_lt hs1) (T.tailSubtable hs)
    ((tailEmb n).trans vars) (hT.tailSubtable_diagAlpha_ne_zero hs)
    (hT.sum_alpha_lt_tailSubtable hs)

/-- Minimal-generator partition for a split normal-form labeled table `L''` and disjoint
singletons `isol`. -/
theorem minimalMonomialExponents_tailSubtable_split {σ K : Type*} [CommSemiring K]
    [Nontrivial K] {L'' : LabeledTable σ} (hL''nf : L''.IsNormalForm) (hL''s : 0 < L''.s)
    {isol : List (LabeledTable σ)}
    (hisol : ∀ S ∈ isol, ∃ v d, 0 < d ∧ S = LabeledTable.singleton v d)
    (hdisj : ∀ S ∈ isol, Disjoint (Set.range L''.vars) (Set.range S.vars)) :
    minimalMonomialExponents (L''.ideal K ⊔ ⨆ S ∈ isol, S.ideal K) =
      minimalMonomialExponents (L''.ideal K) ∪
        minimalMonomialExponents (⨆ S ∈ isol, S.ideal K) ∧
    (∀ v : σ, v ∈ Set.range L''.vars ↔
      ∃ α ∈ minimalMonomialExponents (L''.ideal K ⊔ ⨆ S ∈ isol, S.ideal K),
        1 < α.support.card ∧ v ∈ α.support) ∧
    minimalMonomialExponents (L''.ideal K) =
      {α ∈ minimalMonomialExponents (L''.ideal K ⊔ ⨆ S ∈ isol, S.ideal K) |
        (α.support : Set σ) ⊆ Set.range L''.vars} := by
  have hmin := minimalMonomialExponents_sup_disjoint (L''.isMonomialIdeal_ideal K)
    (isMonomialIdeal_iSup fun S : LabeledTable σ ↦ isMonomialIdeal_iSup fun _ ↦
      S.isMonomialIdeal_ideal K)
    (Set.disjoint_iUnion₂_right.mpr hdisj)
    (fun α hα ↦ ⟨ne_zero_of_mem_minimalMonomialExponents
        ((L''.isProper_iff_ideal_ne_top K).mp hL''nf.isProper) hα,
      support_subset_range_of_mem_minimal_labeledIdeal L''.table L''.vars
        (LabeledTable.ideal_def K L'' ▸ hα)⟩)
    (fun β hβ ↦ by
      obtain ⟨S, hS, v, d, hd, rfl, rfl⟩ := mem_minimalMonomialExponents_biSup_singleton hisol hβ
      refine ⟨by simp [hd.ne'], fun w hw ↦ Set.mem_iUnion₂.mpr ⟨_, hS, ?_⟩⟩
      have hweq : w = v := Finset.mem_singleton.mp
        (Finsupp.support_single_subset (Finset.mem_coe.mp hw))
      rw [hweq, LabeledTable.range_singleton_vars]; rfl)
  have hrange : ∀ v : σ, v ∈ Set.range L''.vars ↔
      ∃ α ∈ minimalMonomialExponents (L''.ideal K ⊔ ⨆ S ∈ isol, S.ideal K),
        1 < α.support.card ∧ v ∈ α.support := fun v ↦ by
    refine ⟨?_, fun ⟨α, hα, hcard, hv⟩ ↦ ?_⟩
    · rintro ⟨k, rfl⟩; have hT'' := LabeledTable.isNormalForm_iff.mp hL''nf
      by_cases hk : k.1 < L''.s
      · obtain ⟨j₀, hj₀, hne⟩ := hT''.exists_last_row_ne_zero hL''s
        let p : TableGenIdx L''.s L''.m := ⟨(⟨L''.s, Nat.lt_succ_self _⟩, j₀), hj₀⟩
        refine ⟨(L''.table.genExp p.1.1 p.1.2).embDomain L''.vars, hmin ▸ Or.inl (by
          rw [LabeledTable.ideal_def]
          exact (hT''.genAlpha_ne_zero_iff_mem_minimalMonomialExponents_labeledIdeal
            (K := K) L''.vars p).mp (by rw [genAlpha_apply]; exact hne)), ?_, ?_⟩
        · rw [Finsupp.support_embDomain, Finset.card_map, hT''.card_support_genExp _ _ hj₀]
          dsimp [p]; omega
        · rw [Finsupp.support_embDomain, Finset.mem_map]
          exact ⟨k, (hT''.support_genExp _ _).symm ▸
            Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩), rfl⟩
      · obtain ⟨i, hi⟩ := ((Table.isNormalForm_iff_of_pos hL''s).mp hT'').2.1 k (not_lt.mp hk)
        let p : TableGenIdx L''.s L''.m :=
          ⟨(i.succ, k), Nat.succ_le_of_lt (i.2.trans_le (not_lt.mp hk))⟩
        refine ⟨(L''.table.genExp p.1.1 p.1.2).embDomain L''.vars, hmin ▸ Or.inl (by
          rw [LabeledTable.ideal_def]
          exact (hT''.genAlpha_ne_zero_iff_mem_minimalMonomialExponents_labeledIdeal
            (K := K) L''.vars p).mp (by rw [genAlpha_apply, ← alpha_apply]; exact hi)), ?_, ?_⟩
        · rw [Finsupp.support_embDomain, Finset.card_map, hT''.card_support_genExp _ _ p.2]
          dsimp [p]; omega
        · rw [Finsupp.support_embDomain, Finset.mem_map]
          exact ⟨k, (hT''.support_genExp _ _).symm ▸
            Finset.mem_union_right _ (Finset.mem_singleton_self k), rfl⟩
    · rw [hmin] at hα; rcases hα with hα | hα
      · exact support_subset_range_of_mem_minimal_labeledIdeal L''.table L''.vars
          (LabeledTable.ideal_def K L'' ▸ hα) hv
      · obtain ⟨_, _, _, _, _, rfl, rfl⟩ := mem_minimalMonomialExponents_biSup_singleton hisol hα
        exact False.elim (not_lt_of_ge (by
          classical exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp))
          hcard)
  refine ⟨hmin, hrange, ?_⟩
  ext α; simp only [Set.mem_sep_iff]; rw [hmin, Set.mem_union]; refine ⟨fun h ↦ ⟨Or.inl h, ?_⟩, ?_⟩
  · exact support_subset_range_of_mem_minimal_labeledIdeal L''.table L''.vars
      (LabeledTable.ideal_def K L'' ▸ h)
  · rintro ⟨h | h, hsub⟩
    · exact h
    · obtain ⟨_, hS, v, d, hd, rfl, rfl⟩ := mem_minimalMonomialExponents_biSup_singleton hisol h
      have hv : v ∈ (Finsupp.single v d).support :=
        Finsupp.mem_support_iff.mpr (by rw [Finsupp.single_eq_same]; exact hd.ne')
      exact False.elim ((hdisj _ hS).le_bot
        ⟨hsub hv, by rw [LabeledTable.range_singleton_vars]; rfl⟩)

theorem IsNormalForm.dimension_tailSubtable_and_colon {σ K : Type*} [CommSemiring K] [Nontrivial K]
    {T : Table s n} (hT : T.IsNormalForm) (hs : 0 < s) (vars : Fin n ↪ σ) :
    (idealSimplicialComplex
      ((T.tailSubtable hs).labeledIdeal K ((tailEmb n).trans vars))).dimension =
      ((s - 1 : ℕ) : WithBot ℕ∞) ∧
    (idealSimplicialComplex ((T.labeledIdeal K vars).colon
      ({(X (vars ⟨0, hs.trans T.lt_cols⟩) : MvPolynomial σ K) ^
        (T.entry 0 ⟨0, hs.trans T.lt_cols⟩ - T.diagAlpha ⟨0, hs⟩)} :
          Set (MvPolynomial σ K)))).dimension = ((s - 1 : ℕ) : WithBot ℕ∞) := by
  let x₁ := vars ⟨0, hs.trans T.lt_cols⟩; let a₁₁ := T.diagAlpha ⟨0, hs⟩
  let vars' := (tailEmb n).trans vars; let T' := T.tailSubtable hs
  let J' := T'.labeledIdeal K vars'
  let J := (T.labeledIdeal K vars).colon
    ({(X x₁ : MvPolynomial σ K) ^ (T.entry 0 ⟨0, hs.trans T.lt_cols⟩ - a₁₁)} :
      Set (MvPolynomial σ K))
  have hJ_eq : J = (LabeledTable.singleton x₁ a₁₁).ideal K ⊔ J' :=
    T.colon_labeledIdeal_eq_singleton_sup_tailSubtable hs K vars
  have hle_s : ∀ F : Finset σ, F ∈ idealSimplicialComplex J' → F.card ≤ s := fun F hF ↦ by
    obtain ⟨_, α, hα, hFsub⟩ :=
      (Papers.arxiv_2109_11417.mem_idealSimplicialComplex_iff (I := J')).mp hF
    obtain ⟨p, hp⟩ := (T'.mem_monomialUpperSet_labeledIdeal_iff vars').mp hα.prop
    cases hα.eq_of_le ((T'.mem_monomialUpperSet_labeledIdeal_iff vars').mpr ⟨p, le_rfl⟩) hp
    have hcard_le : (Finset.univ.filter fun t : Fin (n - 1) ↦ t.1 < p.1.1.1).card ≤ p.1.1.1 :=
      (Finset.card_le_card_of_injOn (fun t ↦ t.1) (fun _ ht ↦ Finset.mem_range.mpr
        (Finset.mem_filter.mp ht).2) (fun _ _ _ _ h ↦ Fin.ext h)).trans (Finset.card_range _).le
    have h1 : F.card ≤ (T'.genExp p.1.1 p.1.2).support.card := (Finset.card_le_card hFsub).trans
      (by rw [Finsupp.support_embDomain, Finset.card_map])
    have h2 := (h1.trans (Finset.card_le_card (T'.support_genExp_subset p.1.1 p.1.2))).trans
      (Finset.card_union_le _ _)
    rw [Finset.card_singleton] at h2; have hps : p.1.1.1 < s - 1 + 1 := p.1.1.2; omega
  have hJ'_dim : (idealSimplicialComplex J').dimension = ((s - 1 : ℕ) : WithBot ℕ∞) := by
    refine le_antisymm (PreAbstractSimplicialComplex.dimension_le_iff.mpr fun F hF ↦ by
      have := hle_s F hF; exact_mod_cast (by omega : F.card - 1 ≤ s - 1)) ?_
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hs) with hs1 | hs1
    · obtain rfl : s = 1 := hs1.symm
      have h0 : ({vars' ⟨0, T'.cols_pos⟩} : Finset σ) ∈ idealSimplicialComplex J' :=
        (T'.mem_idealSimplicialComplex_labeledIdeal_iff vars').mpr
          ⟨{⟨0, T'.cols_pos⟩},
            (hT.tailSubtable_isNormalForm_of_eq_one rfl).singleton_mem_idealSimplicialComplex _,
            by simp⟩
      simpa using PreAbstractSimplicialComplex.le_dimension h0
    · obtain ⟨L'', isol, hL''nf, hL''s, _, _, hisol, hdisj, _, hid⟩ :=
        hT.tailSubtable_split hs1 vars
      have hmin_eq := (minimalMonomialExponents_tailSubtable_split (K := K) hL''nf
        (hL''s ▸ Nat.sub_pos_of_lt hs1)
        (fun S hS ↦ let ⟨v, d, hd, h, _⟩ := hisol S hS; ⟨v, d, hd, h⟩) hdisj).1
      have hsub_cpx : idealSimplicialComplex (L''.ideal K) ≤ idealSimplicialComplex J' :=
          fun F hF ↦ by
        obtain ⟨hFne, α, hα, hsub⟩ :=
          (Papers.arxiv_2109_11417.mem_idealSimplicialComplex_iff (I := L''.ideal K)).mp hF
        have hid' : L''.ideal K ⊔ ⨆ S ∈ isol, S.ideal K = J' := hid K
        exact (Papers.arxiv_2109_11417.mem_idealSimplicialComplex_iff (I := J')).mpr
          ⟨hFne, α, by rw [← hid', hmin_eq]; exact Or.inl hα, hsub⟩
      have hdim := hL''nf.dimension_idealSimplicialComplex (K := K)
      rw [hL''s] at hdim; exact hdim.ge.trans (PreAbstractSimplicialComplex.dimension_mono hsub_cpx)
  have hdisj_x₁ : Disjoint ({x₁} : Set σ) (Set.range vars') := by
    rw [Set.disjoint_singleton_left]; rintro ⟨j', hj'⟩
    have hval := congrArg Fin.val (vars.injective hj')
    change (tailEmb n j').1 = 0 at hval; rw [tailEmb_apply] at hval; dsimp at hval; omega
  have hminJ := minimalMonomialExponents_sup_disjoint
    ((LabeledTable.singleton x₁ a₁₁).isMonomialIdeal_ideal K)
    (T'.isMonomialIdeal_labeledIdeal K vars') hdisj_x₁
    (fun α hα ↦ by
      have ha11_pos : 0 < a₁₁ :=
        Nat.pos_of_ne_zero (((Table.isNormalForm_iff_of_pos hs).mp hT).1 ⟨0, hs⟩)
      have heq := mem_minimalMonomialExponents_singleton_eq hα
      subst heq; exact ⟨by simp [ha11_pos.ne'], by simp [Finsupp.support_single, ha11_pos.ne']⟩)
    (fun β hβ ↦ ⟨ne_zero_of_mem_minimalMonomialExponents
        ((T'.isProper_iff_labeledIdeal_ne_top K vars').mp (hT.tailSubtable_isProper hs)) hβ,
      support_subset_range_of_mem_minimal_labeledIdeal T' vars' hβ⟩)
  refine ⟨hJ'_dim, le_antisymm (PreAbstractSimplicialComplex.dimension_le_iff.mpr fun F hF ↦ ?_) ?_⟩
  · obtain ⟨hFne, α, hα, hFsub⟩ :=
      (Papers.arxiv_2109_11417.mem_idealSimplicialComplex_iff (I := J)).mp hF
    rw [hJ_eq, hminJ] at hα; rcases hα with hαs | hαJ'
    · have heq := mem_minimalMonomialExponents_singleton_eq hαs
      have hc : F.card ≤ 1 := by
        classical
        exact (Finset.card_le_card (hFsub.trans (heq ▸ Finsupp.support_single_subset))).trans
          (by simp)
      exact_mod_cast (by omega : F.card - 1 ≤ s - 1)
    · have hle := hle_s F ((Papers.arxiv_2109_11417.mem_idealSimplicialComplex_iff (I := J')).mpr
        ⟨hFne, α, hαJ', hFsub⟩)
      exact_mod_cast (by omega : F.card - 1 ≤ s - 1)
  · rw [← hJ'_dim]; exact PreAbstractSimplicialComplex.dimension_mono fun F hF ↦ by
      obtain ⟨hFne, α, hα, hsub⟩ :=
        (Papers.arxiv_2109_11417.mem_idealSimplicialComplex_iff (I := J')).mp hF
      exact (Papers.arxiv_2109_11417.mem_idealSimplicialComplex_iff (I := J)).mpr
        ⟨hFne, α, hJ_eq ▸ hminJ ▸ Or.inr hα, hsub⟩

end TailSubtable
end Table

end Papers.arxiv_2109_11417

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

public import Papers.arxiv_2109_11417.NormalForm

/-!
# Reduction of Tables to Normal Form: Constrained-Column Singularity Removal (Rule 4)

Formalization of Appendix A Rule 4 (`shiftColToLast`, `removeConstrainedSingularity`) and proof
that removing a singularity in a constrained column preserves the labeled monomial ideal and
combinatorial socle degree under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.11417».Table.shiftColToLast`: cyclic column shift placing column `c` last.
- `Papers.«arxiv-2109.11417».Table.diagAlpha_eq_sum_gt_add_of_col_singularity`: diagonal sum
  identity at a singular constrained column.
- `Papers.«arxiv-2109.11417».Table.removeConstrainedSingularity`,
  `Papers.«arxiv-2109.11417».Table.removeConstrainedSingularity_labeledIdeal`,
  `Papers.«arxiv-2109.11417».Table.removeConstrainedSingularity_socleDeg`: Rule 4 and invariance
  of the associated monomial ideal and socle degree.

## Source correspondence

Formalizes `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`)
under standard Lean axioms: Appendix A (`\label{reduction}`, Rule 4).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_11417

open MvPolynomial

/-! ### 1. Monomial-span dominance and finite-index sum helpers -/

private lemma span_monomial_le_of_forall_exists_le {ι K : Type*} [CommSemiring K]
    {A B : Set (ι →₀ ℕ)} (h : ∀ β ∈ A, ∃ α ∈ B, α ≤ β) :
    Ideal.span ((fun α : ι →₀ ℕ ↦ monomial α (1 : K)) '' A) ≤
      Ideal.span ((fun α : ι →₀ ℕ ↦ monomial α (1 : K)) '' B) := by
  rw [Ideal.span_le]; rintro _ ⟨β, hβ, rfl⟩; obtain ⟨α, hα, hle⟩ := h β hβ
  exact monomial_one_mem_of_le hle (Ideal.subset_span ⟨α, hα, rfl⟩)

private lemma ideal_eq_of_genExp_dominance {s₁ s₂ n : ℕ} (T₁ : Table s₁ n) (T₂ : Table s₂ n)
    (h₁₂ : ∀ p₁ : TableGenIdx s₁ n, ∃ p₂ : TableGenIdx s₂ n,
      T₂.genExp p₂.1.1 p₂.1.2 ≤ T₁.genExp p₁.1.1 p₁.1.2)
    (h₂₁ : ∀ p₂ : TableGenIdx s₂ n, ∃ p₁ : TableGenIdx s₁ n,
      T₁.genExp p₁.1.1 p₁.1.2 ≤ T₂.genExp p₂.1.1 p₂.1.2)
    (K : Type*) [CommSemiring K] : T₁.ideal K = T₂.ideal K := by
  rw [T₁.ideal_eq_span_monomial K, T₂.ideal_eq_span_monomial K]
  refine le_antisymm (span_monomial_le_of_forall_exists_le ?_)
    (span_monomial_le_of_forall_exists_le ?_)
  · rintro _ ⟨p₁, _, rfl⟩; obtain ⟨p₂, hle⟩ := h₁₂ p₁; exact ⟨_, ⟨p₂, Set.mem_univ _, rfl⟩, hle⟩
  · rintro _ ⟨p₂, _, rfl⟩; obtain ⟨p₁, hle⟩ := h₂₁ p₂; exact ⟨_, ⟨p₁, Set.mem_univ _, rfl⟩, hle⟩

private lemma embDomain_perm_trans_le_iff {n : ℕ} {σ : Type*} (π : Equiv.Perm (Fin n))
    (vars : Fin n ↪ σ) (α β : Fin n →₀ ℕ) :
    α.embDomain (π.toEmbedding.trans vars) ≤ β.embDomain vars ↔ ∀ t : Fin n, α t ≤ β (π t) := by
  refine ⟨fun h t ↦ ?_, fun h v ↦ ?_⟩
  · have ht := h ((π.toEmbedding.trans vars) t); rw [Finsupp.embDomain_apply_self] at ht
    change α t ≤ β.embDomain vars (vars (π t)) at ht; rwa [Finsupp.embDomain_apply_self] at ht
  · by_cases hv : v ∈ Set.range vars
    · obtain ⟨y, rfl⟩ := hv; obtain ⟨t, rfl⟩ := π.surjective y
      change α.embDomain (π.toEmbedding.trans vars) ((π.toEmbedding.trans vars) t) ≤
        β.embDomain vars (vars (π t))
      rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]; exact h t
    · have hv' : v ∉ Set.range (π.toEmbedding.trans vars) := fun ⟨t, ht⟩ ↦ hv ⟨π t, ht⟩
      simp [Finsupp.embDomain_of_notMem_range _ _ _ hv, Finsupp.embDomain_of_notMem_range _ _ _ hv']

private lemma le_embDomain_perm_trans_iff {n : ℕ} {σ : Type*} (π : Equiv.Perm (Fin n))
    (vars : Fin n ↪ σ) (α β : Fin n →₀ ℕ) :
    β.embDomain vars ≤ α.embDomain (π.toEmbedding.trans vars) ↔ ∀ t : Fin n, β (π t) ≤ α t := by
  refine ⟨fun h t ↦ ?_, fun h v ↦ ?_⟩
  · have ht := h ((π.toEmbedding.trans vars) t); rw [Finsupp.embDomain_apply_self] at ht
    change β.embDomain vars (vars (π t)) ≤ α t at ht; rwa [Finsupp.embDomain_apply_self] at ht
  · by_cases hv : v ∈ Set.range vars
    · obtain ⟨y, rfl⟩ := hv; obtain ⟨t, rfl⟩ := π.surjective y
      change β.embDomain vars (vars (π t)) ≤
        α.embDomain (π.toEmbedding.trans vars) ((π.toEmbedding.trans vars) t)
      rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]; exact h t
    · have hv' : v ∉ Set.range (π.toEmbedding.trans vars) := fun ⟨t, ht⟩ ↦ hv ⟨π t, ht⟩
      simp [Finsupp.embDomain_of_notMem_range _ _ _ hv, Finsupp.embDomain_of_notMem_range _ _ _ hv']

private lemma sum_fin_castLE_le {a b : ℕ} (hab : a ≤ b) (f : Fin b → ℕ) :
    (∑ u : Fin a, f ⟨u.1, u.2.trans_le hab⟩) ≤ ∑ u : Fin b, f u := by
  rw [show (∑ u : Fin a, f ⟨u.1, u.2.trans_le hab⟩) =
    ∑ v ∈ Finset.univ.map (Fin.castLEEmb hab), f v by rw [Finset.sum_map]; rfl]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private lemma sum_fin_lt_castLE_eq {a b c : ℕ} (hab : a ≤ b) (hca : c ≤ a) (f : Fin b → ℕ) :
    (∑ u : Fin a with u.1 < c, f ⟨u.1, u.2.trans_le hab⟩) = ∑ v : Fin b with v.1 < c, f v :=
  Finset.sum_bij (fun u _ ↦ (⟨u.1, u.2.trans_le hab⟩ : Fin b))
    (fun u hu ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun v hv ↦ ⟨⟨v.1, (Finset.mem_filter.mp hv).2.trans_le hca⟩,
      by simp [(Finset.mem_filter.mp hv).2], rfl⟩)
    (fun _ _ ↦ rfl)

namespace Table

/-! ### 5. Rule 4: Removing a singularity in a constrained column -/

/-- Cyclic column permutation placing column `c` at `n - 1` and shifting columns `c + 1 .. n - 1`
left by `1`. -/
def shiftColToLast {n : ℕ} (c : Fin n) : Equiv.Perm (Fin n) where
  toFun j := if j.1 < c.1 then j else if h : j.1 + 1 < n then ⟨j.1 + 1, h⟩ else c
  invFun j :=
    if j.1 < c.1 then j
    else if j.1 = c.1 then ⟨n - 1, Nat.sub_lt ((Nat.zero_le c.1).trans_lt c.2) Nat.zero_lt_one⟩
    else ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
  left_inv j := by
    dsimp only; by_cases hjc : j.1 < c.1
    · rw [ite_eq_left hjc, ite_eq_left hjc]
    · rw [ite_eq_right hjc]; by_cases hjn : j.1 + 1 < n
      · rw [dite_eq_left hjn, ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
        rfl
      · rw [dite_eq_right hjn, ite_eq_right (Nat.lt_irrefl c.1), ite_eq_left rfl]
        exact Fin.ext (by dsimp; have := j.2; omega)
  right_inv j := by
    dsimp only; rcases lt_trichotomy j.1 c.1 with h | h | h
    · rw [ite_eq_left h, ite_eq_left h]
    · have hinv : (if j.1 < c.1 then j
          else if j.1 = c.1 then
            ⟨n - 1, Nat.sub_lt ((Nat.zero_le c.1).trans_lt c.2) Nat.zero_lt_one⟩
          else ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) =
          ⟨n - 1, Nat.sub_lt ((Nat.zero_le c.1).trans_lt c.2) Nat.zero_lt_one⟩ := by
        rw [ite_eq_right (by omega), ite_eq_left h]
      rw [hinv, ite_eq_right (by dsimp; have := c.2; omega), dite_eq_right (by dsimp; omega)]
      exact Fin.ext h.symm
    · have hinv : (if j.1 < c.1 then j
          else if j.1 = c.1 then
            ⟨n - 1, Nat.sub_lt ((Nat.zero_le c.1).trans_lt c.2) Nat.zero_lt_one⟩
          else ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) =
          ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ := by
        rw [ite_eq_right (by omega), ite_eq_right h.ne']
      rw [hinv, ite_eq_right (by dsimp; omega), dite_eq_left (by dsimp; have := j.2; omega)]
      exact Fin.ext (by dsimp; omega)

lemma shiftColToLast_apply {n : ℕ} (c j : Fin n) : shiftColToLast c j =
    if j.1 < c.1 then j else if h : j.1 + 1 < n then ⟨j.1 + 1, h⟩ else c := by rfl

private lemma shiftColToLast_symm_apply {n : ℕ} (c j : Fin n) : (shiftColToLast c).symm j =
    if j.1 < c.1 then j
    else if j.1 = c.1 then ⟨n - 1, Nat.sub_lt ((Nat.zero_le c.1).trans_lt c.2) Nat.zero_lt_one⟩
    else ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ := by rfl

lemma shiftColToLast_of_lt {n : ℕ} {c j : Fin n} (hj : j.1 < c.1) :
    shiftColToLast c j = j := by rw [shiftColToLast_apply, ite_eq_left hj]

lemma shiftColToLast_of_ge_of_lt {n : ℕ} {c j : Fin n} (hcj : c.1 ≤ j.1) (hjn : j.1 + 1 < n) :
    shiftColToLast c j = ⟨j.1 + 1, hjn⟩ := by
  rw [shiftColToLast_apply, ite_eq_right (Nat.not_lt.mpr hcj), dite_eq_left hjn]

lemma shiftColToLast_of_not_lt {n : ℕ} {c j : Fin n} (hcj : c.1 ≤ j.1) (hjn : ¬ j.1 + 1 < n) :
    shiftColToLast c j = c := by
  rw [shiftColToLast_apply, ite_eq_right (Nat.not_lt.mpr hcj), dite_eq_right hjn]

lemma shiftColToLast_symm_of_lt {n : ℕ} {c j : Fin n} (hj : j.1 < c.1) :
    (shiftColToLast c).symm j = j := by rw [shiftColToLast_symm_apply, ite_eq_left hj]

lemma shiftColToLast_symm_self {n : ℕ} (c : Fin n) : (shiftColToLast c).symm c =
    ⟨n - 1, Nat.sub_lt ((Nat.zero_le c.1).trans_lt c.2) Nat.zero_lt_one⟩ := by
  rw [shiftColToLast_symm_apply, ite_eq_right (Nat.lt_irrefl c.1), ite_eq_left rfl]

lemma shiftColToLast_symm_of_gt {n : ℕ} {c j : Fin n} (hcj : c.1 < j.1) :
    (shiftColToLast c).symm j = ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ := by
  rw [shiftColToLast_symm_apply, ite_eq_right (Nat.not_lt.mpr hcj.le), ite_eq_right hcj.ne']

private lemma sum_shiftColToLast_gt_of_lt {n : ℕ} (c : Fin n) {m : ℕ} (hm : m + 1 < c.1)
    (f : Fin n → ℕ) :
    (∑ j : Fin n with m < j.1, f (shiftColToLast c j)) = ∑ j : Fin n with m < j.1, f j := by
  refine Finset.sum_equiv (shiftColToLast c) (fun j ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; by_cases hjc : j.1 < c.1
  · rw [shiftColToLast_of_lt hjc]
  · by_cases hjn : j.1 + 1 < n
    · rw [shiftColToLast_of_ge_of_lt (Nat.not_lt.mp hjc) hjn]; dsimp; omega
    · rw [shiftColToLast_of_not_lt (Nat.not_lt.mp hjc) hjn]; omega

private lemma sum_shiftColToLast_ge_lt_pred {n : ℕ} (c : Fin n) {m : ℕ} (hcm : c.1 ≤ m)
    (f : Fin n → ℕ) : (∑ j : Fin n with m ≤ j.1 ∧ j.1 + 1 < n, f (shiftColToLast c j)) =
      ∑ j : Fin n with m < j.1, f j :=
  Finset.sum_bij (fun j _ ↦ shiftColToLast c j)
    (fun j hj ↦ by
      rcases (Finset.mem_filter.mp hj).2 with ⟨hmj, hjn⟩
      rw [shiftColToLast_of_ge_of_lt (hcm.trans hmj) hjn]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (fun _ _ _ _ h ↦ (shiftColToLast c).injective h)
    (fun y hy ↦ by
      have hmy : m < y.1 := (Finset.mem_filter.mp hy).2
      refine ⟨(shiftColToLast c).symm y, ?_, (shiftColToLast c).apply_symm_apply y⟩
      rw [shiftColToLast_symm_of_gt (hcm.trans_lt hmy)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := y.2; omega)
    (fun _ _ ↦ rfl)

/-- When constrained column `i : Fin s` of `T : Table s n` is singular, `α_{i, i}` equals the
horizontal sum in color row `i` plus the next diagonal entry `α_{i + 1, i + 1}`. -/
theorem diagAlpha_eq_sum_gt_add_of_col_singularity {s n : ℕ} (T : Table s n) (i : Fin s)
    (hsing : (∑ u : Fin s, T.alpha u ⟨i.1, i.2.trans T.lt_cols⟩) =
      T.entry 0 ⟨i.1, i.2.trans T.lt_cols⟩) :
    T.diagAlpha i = (∑ j : Fin n with i.1 < j.1, T.entry i.succ j) +
      (if h : i.1 + 1 < s then T.entry ⟨i.1 + 2, Nat.succ_lt_succ h⟩ ⟨i.1 + 1, h.trans T.lt_cols⟩
       else 0) := by
  let ci : Fin n := ⟨i.1, i.2.trans T.lt_cols⟩
  have hcol := T.color_sum_eq i
  have hsum_ci : (∑ u : Fin s, T.alpha u ci) =
      (∑ u : Fin s with u.1 < i.1, T.entry u.succ ci) + T.diagAlpha i := by
    have hsub : (∑ u : Fin s, T.alpha u ci) = ∑ u : Fin s with u.1 ≤ i.1, T.entry u.succ ci := by
      simp only [alpha_apply]; symm
      refine Finset.sum_subset (fun _ _ ↦ Finset.mem_univ _) fun u _ hnot ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact T.entry_eq_zero_of_gt u ci (Nat.lt_of_not_ge hnot)
    rw [hsub, (Finset.add_sum_erase (Finset.univ.filter fun u : Fin s ↦ u.1 ≤ i.1)
        (fun u ↦ T.entry u.succ ci) (by simp : i ∈ _)).symm,
      show (Finset.univ.filter fun u : Fin s ↦ u.1 ≤ i.1).erase i =
        Finset.univ.filter fun u : Fin s ↦ u.1 < i.1 by
        ext u; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          ne_eq, Fin.ext_iff]; omega, diagAlpha_apply]
    change T.entry i.succ ci + _ = _ + T.entry i.succ ci; omega
  change (∑ u : Fin s, T.alpha u ci) = T.entry 0 ci at hsing
  change T.entry 0 ci = (∑ u : Fin s with u.1 < i.1, T.entry u.succ ci) + _ + _ at hcol; omega

private def removeConstrainedSingularityEntry {s n : ℕ} (T : Table s n) (i : Fin s)
    (r : Fin (s - 1 + 1)) (j : Fin n) : ℕ :=
  let π := shiftColToLast (⟨i.1, i.2.trans T.lt_cols⟩ : Fin n)
  have hs : 0 < s := (Nat.zero_le i.1).trans_lt i.2
  if r.1 < i.1 then T.entry ⟨r.1, by omega⟩ (π j)
  else if r.1 = i.1 then
    if i.1 ≤ j.1 ∧ j.1 + 1 < n then
      if i.1 = 0 then T.entry 0 (π j) - T.entry i.succ (π j)
      else T.entry ⟨i.1, by omega⟩ (π j) + T.entry i.succ (π j)
    else T.entry ⟨i.1, by omega⟩ (π j)
  else T.entry ⟨r.1 + 1, by omega⟩ (π j)

private lemma rcse_zero {s n : ℕ} (T : Table s n) (i : Fin s) (j : Fin n) :
    removeConstrainedSingularityEntry T i 0 j =
      if i.1 = 0 ∧ j.1 + 1 < n then
        T.entry 0 (shiftColToLast ⟨i.1, i.2.trans T.lt_cols⟩ j) -
          T.entry i.succ (shiftColToLast ⟨i.1, i.2.trans T.lt_cols⟩ j)
      else T.entry 0 (shiftColToLast ⟨i.1, i.2.trans T.lt_cols⟩ j) := by
  unfold removeConstrainedSingularityEntry; dsimp only
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
  · rw [ite_eq_right (by simp [hi0]), ite_eq_left (by simp [hi0])]
    by_cases hjn : j.1 + 1 < n
    · rw [ite_eq_left ⟨by omega, hjn⟩, ite_eq_left hi0, ite_eq_left ⟨hi0, hjn⟩]
    · rw [ite_eq_right (fun h ↦ hjn h.2), ite_eq_right (fun h ↦ hjn h.2)]
      congr 1; exact Fin.ext hi0
  · rw [ite_eq_left (by simpa using hipos), ite_eq_right fun h ↦ hipos.ne' h.1]; rfl

private lemma rcse_succ_of_lt {s n : ℕ} (T : Table s n) (i : Fin s) {u' : Fin (s - 1)}
    (hu : u'.1 + 1 < i.1) (j : Fin n) :
    removeConstrainedSingularityEntry T i u'.succ j =
      T.entry ⟨u'.1 + 1, by have := i.2; omega⟩
        (shiftColToLast ⟨i.1, i.2.trans T.lt_cols⟩ j) := by
  unfold removeConstrainedSingularityEntry; dsimp only
  rw [ite_eq_left (by simpa using hu)]; rfl

private lemma rcse_succ_of_eq {s n : ℕ} (T : Table s n) (i : Fin s) {u' : Fin (s - 1)}
    (hu : u'.1 + 1 = i.1) (j : Fin n) :
    removeConstrainedSingularityEntry T i u'.succ j =
      if i.1 ≤ j.1 ∧ j.1 + 1 < n then
        T.entry ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (shiftColToLast ⟨i.1, i.2.trans T.lt_cols⟩ j) +
          T.entry i.succ (shiftColToLast ⟨i.1, i.2.trans T.lt_cols⟩ j)
      else
        T.entry ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (shiftColToLast ⟨i.1, i.2.trans T.lt_cols⟩ j) := by
  unfold removeConstrainedSingularityEntry; dsimp only
  rw [ite_eq_right (by dsimp; omega), ite_eq_left (by simpa using hu)]
  by_cases hcond : i.1 ≤ j.1 ∧ j.1 + 1 < n
  · rw [ite_eq_left hcond, ite_eq_right (by omega : i.1 ≠ 0), ite_eq_left hcond]
  · rw [ite_eq_right hcond, ite_eq_right hcond]

private lemma rcse_succ_of_gt {s n : ℕ} (T : Table s n) (i : Fin s) {u' : Fin (s - 1)}
    (hu : i.1 < u'.1 + 1) (j : Fin n) :
    removeConstrainedSingularityEntry T i u'.succ j =
      T.entry ⟨u'.1 + 2, by have := u'.2; have := i.2; omega⟩
        (shiftColToLast ⟨i.1, i.2.trans T.lt_cols⟩ j) := by
  unfold removeConstrainedSingularityEntry; dsimp only
  rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]; rfl

private lemma sum_removeConstrainedSingularityEntry_of_lt {s n : ℕ} (T : Table s n) (i : Fin s)
    {r' : Fin (s - 1 + 1)} (hr' : r'.1 < i.1) (j : Fin n) :
    (∑ u' : Fin (s - 1) with u'.1 < r'.1, removeConstrainedSingularityEntry T i u'.succ j) =
      ∑ u : Fin s with u.1 < r'.1,
        T.entry u.succ (shiftColToLast ⟨i.1, i.2.trans T.lt_cols⟩ j) := by
  have hs : 0 < s := (Nat.zero_le i.1).trans_lt i.2
  rw [show (∑ u' : Fin (s - 1) with u'.1 < r'.1, removeConstrainedSingularityEntry T i u'.succ j) =
      ∑ u' : Fin (s - 1) with u'.1 < r'.1,
        T.entry ⟨u'.1 + 1, by omega⟩ (shiftColToLast ⟨i.1, i.2.trans T.lt_cols⟩ j) from
    Finset.sum_congr rfl fun u' hu' ↦
      rcse_succ_of_lt T i (by have := (Finset.mem_filter.mp hu').2; omega) j]
  exact sum_fin_lt_castLE_eq (by omega) (Nat.le_of_lt_succ r'.2)
    (fun u : Fin s ↦ T.entry u.succ (shiftColToLast ⟨i.1, i.2.trans T.lt_cols⟩ j))

private lemma sum_removeConstrainedSingularityEntry_of_zero {s n : ℕ} (T : Table s n) (i : Fin s)
    (hi0 : i.1 = 0) (r' : Fin (s - 1 + 1)) (j : Fin n) :
    let ci : Fin n := ⟨i.1, i.2.trans T.lt_cols⟩
    let π := shiftColToLast ci
    if j.1 + 1 < n then
      T.entry i.succ (π j) +
        (∑ u' : Fin (s - 1) with u'.1 < r'.1, removeConstrainedSingularityEntry T i u'.succ j) =
        ∑ u : Fin s with u.1 < r'.1 + 1, T.entry u.succ (π j)
    else
      (∑ u' : Fin (s - 1) with u'.1 < r'.1, removeConstrainedSingularityEntry T i u'.succ j) =
        0 := by
  have hs : 0 < s := (Nat.zero_le i.1).trans_lt i.2
  let ci : Fin n := ⟨i.1, i.2.trans T.lt_cols⟩; let π := shiftColToLast ci
  dsimp only; split_ifs with hjn
  · rw [(Finset.add_sum_erase (Finset.univ.filter fun u : Fin s ↦ u.1 < r'.1 + 1)
      (fun u : Fin s ↦ T.entry u.succ (π j)) (by simp [hi0] : i ∈ _)).symm]
    refine congrArg (T.entry i.succ (π j) + ·) (Finset.sum_bij
      (fun u' _ ↦ (⟨u'.1 + 1, by have := u'.2; omega⟩ : Fin s))
      (fun u' hu' ↦ by
        have hlt := (Finset.mem_filter.mp hu').2
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
          Fin.ext_iff]; omega)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj (Fin.mk.inj h)))
      (fun v hv ↦ by
        rcases Finset.mem_erase.mp hv with ⟨hne, hfilt⟩
        have hlt : v.1 < r'.1 + 1 := (Finset.mem_filter.mp hfilt).2
        have hv_pos := Nat.pos_of_ne_zero fun heq ↦ hne (Fin.ext (heq.trans hi0.symm))
        exact ⟨⟨v.1 - 1, by have := v.2; omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩)
      (fun u' _ ↦ rcse_succ_of_gt T i (by omega) j))
  · exact Finset.sum_eq_zero fun u' _ ↦ by
      rw [rcse_succ_of_gt T i (by omega) j,
        show π j = ci from shiftColToLast_of_not_lt (by omega) hjn]
      exact T.entry_eq_zero_of_gt ⟨u'.1 + 1, by have := u'.2; omega⟩ ci (by dsimp [ci]; omega)

private lemma sum_removeConstrainedSingularityEntry_of_pos_of_ge {s n : ℕ} (T : Table s n)
    (i : Fin s) (hi_pos : 0 < i.1) {r' : Fin (s - 1 + 1)} (hr' : i.1 ≤ r'.1) (j : Fin n) :
    let ci : Fin n := ⟨i.1, i.2.trans T.lt_cols⟩
    let π := shiftColToLast ci
    (∑ u' : Fin (s - 1) with u'.1 < r'.1, removeConstrainedSingularityEntry T i u'.succ j) =
      if j.1 + 1 < n then ∑ u : Fin s with u.1 < r'.1 + 1, T.entry u.succ (π j)
      else ∑ u : Fin s with u.1 < i.1, T.entry u.succ ci := by
  have hs : 1 < s := by have := i.2; omega
  let ci : Fin n := ⟨i.1, i.2.trans T.lt_cols⟩; let π := shiftColToLast ci
  dsimp only; split_ifs with hjn
  · let u₀ : Fin (s - 1) := ⟨i.1 - 1, by have := r'.2; omega⟩
    have hsplit_L := (Finset.add_sum_erase (Finset.univ.filter fun u' : Fin (s - 1) ↦ u'.1 < r'.1)
      (fun u' ↦ removeConstrainedSingularityEntry T i u'.succ j)
      (by simp [u₀]; omega : u₀ ∈ _)).symm
    have hu₀_val : removeConstrainedSingularityEntry T i u₀.succ j =
        T.entry ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (π j) + T.entry i.succ (π j) := by
      rw [rcse_succ_of_eq T i (by dsimp [u₀]; omega) j]
      by_cases hij : i.1 ≤ j.1
      · rw [ite_eq_left ⟨hij, hjn⟩]
      · rw [ite_eq_right fun h ↦ hij h.1,
          show π j = j from shiftColToLast_of_lt (c := ci) (by dsimp [ci]; omega),
          T.entry_eq_zero_of_gt i j (by omega), add_zero]
    let v₀ : Fin s := ⟨i.1 - 1, by omega⟩
    have hsplit_R1 := (Finset.add_sum_erase (Finset.univ.filter fun u : Fin s ↦ u.1 < r'.1 + 1)
      (fun u : Fin s ↦ T.entry u.succ (π j)) (by simp [v₀]; omega : v₀ ∈ _)).symm
    have hsplit_R2 := (Finset.add_sum_erase
      ((Finset.univ.filter fun u : Fin s ↦ u.1 < r'.1 + 1).erase v₀)
      (fun u : Fin s ↦ T.entry u.succ (π j)) (by simp [Fin.ext_iff, v₀]; omega : i ∈ _)).symm
    have hrem : (∑ u' ∈ (Finset.univ.filter fun u' : Fin (s - 1) ↦ u'.1 < r'.1).erase u₀,
        removeConstrainedSingularityEntry T i u'.succ j) =
        ∑ u ∈ ((Finset.univ.filter fun u : Fin s ↦ u.1 < r'.1 + 1).erase v₀).erase i,
          T.entry u.succ (π j) :=
      Finset.sum_bij
        (fun u' _ ↦ if u'.1 < i.1 - 1 then (⟨u'.1, by have := u'.2; omega⟩ : Fin s)
          else (⟨u'.1 + 1, by have := u'.2; omega⟩ : Fin s))
        (fun u' hu' ↦ by
          rcases Finset.mem_erase.mp hu' with ⟨hne, hfilt⟩
          have hlt := (Finset.mem_filter.mp hfilt).2
          have hne_val : u'.1 ≠ i.1 - 1 := fun heq ↦ hne (Fin.ext heq)
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            ne_eq, Fin.ext_iff]
          split_ifs <;> dsimp [v₀] <;> omega)
        (fun u₁ hu₁ u₂ hu₂ heq ↦ by
          have h₁ : u₁.1 ≠ i.1 - 1 := fun h ↦ (Finset.mem_erase.mp hu₁).1 (Fin.ext h)
          have h₂ : u₂.1 ≠ i.1 - 1 := fun h ↦ (Finset.mem_erase.mp hu₂).1 (Fin.ext h)
          have hv := congrArg Fin.val heq
          split_ifs at hv <;> dsimp only at hv <;> exact Fin.ext (by omega))
        (fun v hv ↦ by
          rcases Finset.mem_erase.mp hv with ⟨hnei, hv'⟩
          rcases Finset.mem_erase.mp hv' with ⟨hnev₀, hfilt⟩
          have hlt : v.1 < r'.1 + 1 := (Finset.mem_filter.mp hfilt).2
          have hnei_val : v.1 ≠ i.1 := fun h ↦ hnei (Fin.ext h)
          have hnev₀_val : v.1 ≠ i.1 - 1 := fun h ↦ hnev₀ (Fin.ext h)
          by_cases hvlt : v.1 < i.1 - 1
          · exact ⟨⟨v.1, by have := r'.2; omega⟩, by simp [Fin.ext_iff, u₀]; omega, by simp [hvlt]⟩
          · refine ⟨⟨v.1 - 1, by have := v.2; omega⟩, by simp [Fin.ext_iff, u₀]; omega, ?_⟩
            rw [ite_eq_right (by dsimp; omega)]; exact Fin.ext (by dsimp; omega))
        (fun u' hu' ↦ by
          have hne_val : u'.1 ≠ i.1 - 1 := fun h ↦ (Finset.mem_erase.mp hu').1 (Fin.ext h)
          split_ifs with hlt_i
          · exact rcse_succ_of_lt T i (by omega) j
          · exact rcse_succ_of_gt T i (by omega) j)
    rw [hsplit_L, hu₀_val, hrem, hsplit_R1, hsplit_R2,
      show v₀.succ = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ from Fin.ext (by dsimp [v₀]; omega), add_assoc]
  · have hπ : π j = ci := shiftColToLast_of_not_lt (by omega) hjn
    have hsub : (∑ u' : Fin (s - 1) with u'.1 < r'.1,
        removeConstrainedSingularityEntry T i u'.succ j) =
        ∑ u' : Fin (s - 1) with u'.1 < i.1, removeConstrainedSingularityEntry T i u'.succ j :=
      (Finset.sum_subset (fun u' hu' ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu' ⊢; omega) fun u' _ hnot ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rw [rcse_succ_of_gt T i (by omega) j, show shiftColToLast ci j = ci from hπ]
        exact T.entry_eq_zero_of_gt ⟨u'.1 + 1, by have := u'.2; omega⟩ ci
          (by dsimp [ci]; omega)).symm
    rw [hsub, show (∑ u' : Fin (s - 1) with u'.1 < i.1,
        removeConstrainedSingularityEntry T i u'.succ j) =
        ∑ u' : Fin (s - 1) with u'.1 < i.1, T.entry ⟨u'.1 + 1, by omega⟩ ci from
      Finset.sum_congr rfl fun u' hu' ↦ by
        have hlt := (Finset.mem_filter.mp hu').2
        by_cases hlt1 : u'.1 + 1 < i.1
        · rw [rcse_succ_of_lt T i hlt1 j, show shiftColToLast ci j = ci from hπ]
        · have heq1 : u'.1 + 1 = i.1 := by omega
          rw [rcse_succ_of_eq T i heq1 j, ite_eq_right fun h ↦ hjn h.2,
            show shiftColToLast ci j = ci from hπ]; congr 1; exact Fin.ext heq1.symm]
    exact sum_fin_lt_castLE_eq (by omega) (by omega) (fun u : Fin s ↦ T.entry u.succ ci)

/-- Removing a singularity in constrained column `i : Fin s`: shifts column `i` to the end `n - 1`
via `shiftColToLast`, merges color row `i` into row `i - 1` (or subtracts it from the top row
when `i = 0`), and removes color row `i`. -/
def removeConstrainedSingularity {s n : ℕ} (T : Table s n) (i : Fin s)
    (hsing : (∑ u : Fin s, T.alpha u ⟨i.1, i.2.trans T.lt_cols⟩) =
      T.entry 0 ⟨i.1, i.2.trans T.lt_cols⟩) : Table (s - 1) n where
  lt_cols := by have := T.lt_cols; omega
  entry := Matrix.of (removeConstrainedSingularityEntry T i)
  entry_eq_zero_of_gt u' j hj := by
    let ci : Fin n := ⟨i.1, i.2.trans T.lt_cols⟩
    have hjn : j.1 + 1 < n := by have := u'.2; have := T.lt_cols; omega
    dsimp; rcases lt_trichotomy (u'.1 + 1) i.1 with h1 | h2 | h3
    · rw [rcse_succ_of_lt T i h1 j,
        show shiftColToLast ci j = j from shiftColToLast_of_lt (by dsimp [ci]; omega)]
      exact T.entry_eq_zero_of_gt ⟨u'.1, by have := i.2; omega⟩ j hj
    · rw [rcse_succ_of_eq T i h2 j, ite_eq_right (by omega),
        show shiftColToLast ci j = j from shiftColToLast_of_lt (by dsimp [ci]; omega),
        show (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (s + 1)) =
          (⟨u'.1, by have := i.2; omega⟩ : Fin s).succ from Fin.ext h2.symm]
      exact T.entry_eq_zero_of_gt ⟨u'.1, by have := i.2; omega⟩ j hj
    · rw [rcse_succ_of_gt T i h3 j]
      refine T.entry_eq_zero_of_gt ⟨u'.1 + 1, by have := u'.2; have := i.2; omega⟩
        (shiftColToLast ci j) ?_
      by_cases hij : j.1 < i.1
      · rw [shiftColToLast_of_lt (c := ci) (by dsimp [ci]; exact hij)]; dsimp; omega
      · rw [shiftColToLast_of_ge_of_lt (c := ci) (by dsimp [ci]; omega) hjn]; dsimp; omega
  col_sum_le j := by
    dsimp; let ci : Fin n := ⟨i.1, i.2.trans T.lt_cols⟩; let π := shiftColToLast ci
    let r_top : Fin (s - 1 + 1) := ⟨s - 1, Nat.lt_succ_self (s - 1)⟩
    rw [show (∑ u' : Fin (s - 1), removeConstrainedSingularityEntry T i u'.succ j) =
        ∑ u' : Fin (s - 1) with u'.1 < r_top.1, removeConstrainedSingularityEntry T i u'.succ j by
        congr 1; ext u'; simp [r_top], rcse_zero]
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
    · have h0 := sum_removeConstrainedSingularityEntry_of_zero T i hi0 r_top j; dsimp only at h0
      by_cases hjn : j.1 + 1 < n
      · rw [ite_eq_left hjn] at h0; rw [ite_eq_left ⟨hi0, hjn⟩]
        have hle : (∑ u : Fin s with u.1 < r_top.1 + 1, T.entry u.succ (shiftColToLast ci j)) ≤
            T.entry 0 (shiftColToLast ci j) :=
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans (T.col_sum_le _)
        have hsum_eq : (∑ u' : Fin (s - 1) with u'.1 < r_top.1,
            removeConstrainedSingularityEntry T i u'.succ j) =
            (∑ u : Fin s with u.1 < r_top.1 + 1, T.entry u.succ (shiftColToLast ci j)) -
            T.entry i.succ (shiftColToLast ci j) := by
          have h0' : T.entry i.succ (shiftColToLast ci j) +
              ∑ u' : Fin (s - 1) with u'.1 < r_top.1,
                removeConstrainedSingularityEntry T i u'.succ j =
              ∑ u : Fin s with u.1 < r_top.1 + 1, T.entry u.succ (shiftColToLast ci j) := h0
          omega
        change (∑ u' : Fin (s - 1) with u'.1 < r_top.1,
            removeConstrainedSingularityEntry T i u'.succ j) ≤
          T.entry 0 (shiftColToLast ci j) - T.entry i.succ (shiftColToLast ci j)
        rw [hsum_eq]; omega
      · rw [ite_eq_right hjn] at h0; rw [h0]; exact Nat.zero_le _
    · have hpos := sum_removeConstrainedSingularityEntry_of_pos_of_ge T i hi_pos
        (by have := i.2; dsimp [r_top]; omega : i.1 ≤ r_top.1) j
      dsimp only at hpos; rw [ite_eq_right fun h ↦ hi_pos.ne' h.1, hpos]
      split_ifs with hjn
      · exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans (T.col_sum_le (π j))
      · rw [show shiftColToLast ci j = ci from shiftColToLast_of_not_lt (by omega) hjn]
        exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans (T.col_sum_le ci)
  color_sum_eq k' := by
    dsimp; have hs : 1 < s := by have := k'.2; omega
    let ci : Fin n := ⟨i.1, i.2.trans T.lt_cols⟩; let π := shiftColToLast ci
    let last : Fin n := ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩
    let new_ck : Fin n := ⟨k'.1, k'.2.trans (by have := T.lt_cols; omega)⟩
    have hck_lt : new_ck.1 + 1 < n := by have := k'.2; have := T.lt_cols; dsimp [new_ck]; omega
    change removeConstrainedSingularityEntry T i 0 new_ck =
      (∑ u' : Fin (s - 1) with u'.1 < k'.1,
        removeConstrainedSingularityEntry T i u'.succ new_ck) + _ + _
    by_cases hi_le_k : i.1 ≤ k'.1
    · have hπ_ck : shiftColToLast ci new_ck =
          ⟨k'.1 + 1, by have := k'.2; have := T.lt_cols; omega⟩ :=
        shiftColToLast_of_ge_of_lt (by dsimp [ci, new_ck]; omega) hck_lt
      have hhoriz : (∑ j : Fin n with k'.1 < j.1,
          removeConstrainedSingularityEntry T i k'.succ j) =
          ∑ old_j : Fin n with k'.1 + 1 < old_j.1, T.entry ⟨k'.1 + 2, by omega⟩ old_j := by
        have hlast_mem : last ∈ Finset.univ.filter fun j : Fin n ↦ k'.1 < j.1 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, last]
          have := k'.2; have := T.lt_cols; omega
        have hsplit := (Finset.add_sum_erase (Finset.univ.filter fun j : Fin n ↦ k'.1 < j.1)
          (fun j ↦ removeConstrainedSingularityEntry T i k'.succ j) hlast_mem).symm
        have hlast_zero : removeConstrainedSingularityEntry T i k'.succ last = 0 := by
          rw [rcse_succ_of_gt T i (by omega) last, show shiftColToLast ci last = ci from
            shiftColToLast_of_not_lt (by dsimp [ci, last]; have := i.2; have := T.lt_cols; omega)
              (by dsimp [last]; omega)]
          exact T.entry_eq_zero_of_gt ⟨k'.1 + 1, by omega⟩ ci (by dsimp [ci]; omega)
        have herase : (Finset.univ.filter fun j : Fin n ↦ k'.1 < j.1).erase last =
            Finset.univ.filter fun j : Fin n ↦ k'.1 + 1 ≤ j.1 ∧ j.1 + 1 < n := by
          ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            ne_eq, Fin.ext_iff, last]; have := j.2; omega
        rw [hsplit, hlast_zero, zero_add, herase,
          show (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k'.1 + 1 ≤ j.1 ∧ j.1 + 1 < n),
              removeConstrainedSingularityEntry T i k'.succ j) =
              ∑ j : Fin n with k'.1 + 1 ≤ j.1 ∧ j.1 + 1 < n,
                T.entry ⟨k'.1 + 2, by omega⟩ (π j) from
            Finset.sum_congr rfl fun j _ ↦ rcse_succ_of_gt T i (by omega) j]
        exact sum_shiftColToLast_ge_lt_pred ci (by dsimp [ci]; omega) _
      have hnext : (if h : k'.1 + 1 < s - 1 then
          removeConstrainedSingularityEntry T i ⟨k'.1 + 2, Nat.succ_lt_succ h⟩
            ⟨k'.1 + 1, by have := T.lt_cols; omega⟩ else 0) =
          (if h : k'.1 + 2 < s then
            T.entry ⟨k'.1 + 3, Nat.succ_lt_succ h⟩ ⟨k'.1 + 2, h.trans T.lt_cols⟩ else 0) := by
        by_cases hk1 : k'.1 + 1 < s - 1
        · rw [dite_eq_left hk1, dite_eq_left (by omega : k'.1 + 2 < s)]
          change removeConstrainedSingularityEntry T i (⟨k'.1 + 1, hk1⟩ : Fin (s - 1)).succ _ = _
          rw [rcse_succ_of_gt T i (u' := ⟨k'.1 + 1, hk1⟩) (by dsimp; omega),
            show shiftColToLast ci ⟨k'.1 + 1, by have := T.lt_cols; omega⟩ =
              ⟨k'.1 + 2, (by omega : k'.1 + 2 < s).trans T.lt_cols⟩ from
              shiftColToLast_of_ge_of_lt (by dsimp [ci]; omega)
                (by dsimp; have := T.lt_cols; omega)]
        · rw [dite_eq_right hk1, dite_eq_right (by omega : ¬ k'.1 + 2 < s)]
      have hk_eq := T.color_sum_eq ⟨k'.1 + 1, by omega⟩
      change T.entry 0 ⟨k'.1 + 1, by have := k'.2; have := T.lt_cols; omega⟩ =
        (∑ u : Fin s with u.1 < k'.1 + 1,
          T.entry u.succ ⟨k'.1 + 1, by have := k'.2; have := T.lt_cols; omega⟩) +
        (∑ old_j : Fin n with k'.1 + 1 < old_j.1, T.entry ⟨k'.1 + 2, by omega⟩ old_j) +
        (if h : k'.1 + 2 < s then
          T.entry ⟨k'.1 + 3, Nat.succ_lt_succ h⟩ ⟨k'.1 + 2, h.trans T.lt_cols⟩ else 0) at hk_eq
      rw [rcse_zero, hhoriz, hnext]
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
      · rw [ite_eq_left ⟨hi0, hck_lt⟩]
        have hvert0 := sum_removeConstrainedSingularityEntry_of_zero T i hi0
          ⟨k'.1, Nat.lt_succ_of_lt k'.2⟩ new_ck
        dsimp only at hvert0; rw [ite_eq_left hck_lt] at hvert0
        change T.entry i.succ (shiftColToLast ci new_ck) + _ =
          ∑ u : Fin s with u.1 < k'.1 + 1, T.entry u.succ (shiftColToLast ci new_ck) at hvert0
        change T.entry 0 (shiftColToLast ci new_ck) - T.entry i.succ (shiftColToLast ci new_ck) = _
        rw [hπ_ck] at hvert0 ⊢
        have hle_col := (Finset.single_le_sum (f := fun u : Fin s ↦
          T.entry u.succ ⟨k'.1 + 1, by have := k'.2; have := T.lt_cols; omega⟩)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          (T.col_sum_le ⟨k'.1 + 1, by have := k'.2; have := T.lt_cols; omega⟩)
        omega
      · rw [ite_eq_right fun h ↦ hi_pos.ne' h.1]
        have hvert := sum_removeConstrainedSingularityEntry_of_pos_of_ge T i hi_pos
          (r' := ⟨k'.1, Nat.lt_succ_of_lt k'.2⟩) hi_le_k new_ck
        dsimp only at hvert; rw [ite_eq_left hck_lt] at hvert
        change (∑ u' : Fin (s - 1) with u'.1 < k'.1,
          removeConstrainedSingularityEntry T i u'.succ new_ck) =
          ∑ u : Fin s with u.1 < k'.1 + 1, T.entry u.succ (shiftColToLast ci new_ck) at hvert
        change T.entry 0 (shiftColToLast ci new_ck) = _
        rw [hvert, hπ_ck]; exact hk_eq
    · have hi_pos : 0 < i.1 := by omega
      rw [rcse_zero, ite_eq_right fun h ↦ hi_pos.ne' h.1]
      change T.entry 0 (shiftColToLast ci new_ck) = _
      have hvert := sum_removeConstrainedSingularityEntry_of_lt T i
        (r' := ⟨k'.1, Nat.lt_succ_of_lt k'.2⟩) (by dsimp; omega) new_ck
      have hπ_ck : shiftColToLast ci new_ck = new_ck :=
        shiftColToLast_of_lt (by dsimp [new_ck, ci]; omega)
      change (∑ u' : Fin (s - 1) with u'.1 < k'.1,
          removeConstrainedSingularityEntry T i u'.succ new_ck) =
        ∑ u : Fin s with u.1 < k'.1, T.entry u.succ (shiftColToLast ci new_ck) at hvert
      rw [hπ_ck] at hvert ⊢
      by_cases hk_lt : k'.1 < i.1 - 1
      · have hhoriz : (∑ j : Fin n with k'.1 < j.1,
            removeConstrainedSingularityEntry T i k'.succ j) =
            ∑ old_j : Fin n with k'.1 < old_j.1, T.entry ⟨k'.1 + 1, by omega⟩ old_j := by
          rw [show (∑ j : Fin n with k'.1 < j.1, removeConstrainedSingularityEntry T i k'.succ j) =
              ∑ j : Fin n with k'.1 < j.1, T.entry ⟨k'.1 + 1, by omega⟩ (π j) from
            Finset.sum_congr rfl fun j _ ↦ rcse_succ_of_lt T i (by omega) j]
          exact sum_shiftColToLast_gt_of_lt ci (by dsimp [ci]; omega) _
        have hk1 : k'.1 + 1 < s - 1 := by have := i.2; omega
        have hk1s : k'.1 + 1 < s := by omega
        have hnext : removeConstrainedSingularityEntry T i ⟨k'.1 + 2, Nat.succ_lt_succ hk1⟩
            ⟨k'.1 + 1, by have := T.lt_cols; omega⟩ =
            T.entry ⟨k'.1 + 2, Nat.succ_lt_succ hk1s⟩ ⟨k'.1 + 1, hk1s.trans T.lt_cols⟩ := by
          have hπn : shiftColToLast ci ⟨k'.1 + 1, by have := T.lt_cols; omega⟩ =
              ⟨k'.1 + 1, hk1s.trans T.lt_cols⟩ := shiftColToLast_of_lt (by dsimp [ci]; omega)
          change removeConstrainedSingularityEntry T i (⟨k'.1 + 1, hk1⟩ : Fin (s - 1)).succ _ = _
          by_cases hlt2 : k'.1 + 2 < i.1
          · rw [rcse_succ_of_lt T i (u' := ⟨k'.1 + 1, hk1⟩) (by dsimp; omega), hπn]
          · have heq2 : k'.1 + 2 = i.1 := by omega
            rw [rcse_succ_of_eq T i (u' := ⟨k'.1 + 1, hk1⟩) (by dsimp; omega),
              ite_eq_right (by dsimp; omega), hπn]; congr 1; exact Fin.ext heq2.symm
        have hk_eq := T.color_sum_eq ⟨k'.1, by omega⟩; dsimp at hk_eq
        rw [dite_eq_left hk1, hnext, hvert, hhoriz]; rw [dite_eq_left hk1s] at hk_eq; exact hk_eq
      · have hk_eq_i : k'.1 = i.1 - 1 := by omega
        have hlast_mem : last ∈ Finset.univ.filter fun j : Fin n ↦ k'.1 < j.1 := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, last]
          have := k'.2; have := T.lt_cols; omega
        have hsplit_h := (Finset.add_sum_erase (Finset.univ.filter fun j : Fin n ↦ k'.1 < j.1)
          (fun j ↦ removeConstrainedSingularityEntry T i k'.succ j) hlast_mem).symm
        have hlast_val : removeConstrainedSingularityEntry T i k'.succ last =
            T.entry ⟨i.1, Nat.lt_succ_of_lt i.2⟩ ci := by
          rw [rcse_succ_of_eq T i (by omega) last, ite_eq_right (by dsimp [last]; omega),
            show shiftColToLast ci last = ci from shiftColToLast_of_not_lt
              (by dsimp [ci, last]; have := i.2; have := T.lt_cols; omega) (by dsimp [last]; omega)]
        have herase_h : (Finset.univ.filter fun j : Fin n ↦ k'.1 < j.1).erase last =
            Finset.univ.filter fun j : Fin n ↦ i.1 ≤ j.1 ∧ j.1 + 1 < n := by
          ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            ne_eq, Fin.ext_iff, last]; have := j.2; omega
        have hrem_h : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1 ∧ j.1 + 1 < n),
            removeConstrainedSingularityEntry T i k'.succ j) =
            (∑ old_j : Fin n with i.1 < old_j.1, T.entry ⟨i.1, Nat.lt_succ_of_lt i.2⟩ old_j) +
              ∑ old_j : Fin n with i.1 < old_j.1, T.entry i.succ old_j := by
          rw [show (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 ≤ j.1 ∧ j.1 + 1 < n),
              removeConstrainedSingularityEntry T i k'.succ j) =
              ∑ j : Fin n with i.1 ≤ j.1 ∧ j.1 + 1 < n,
                (T.entry ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (π j) + T.entry i.succ (π j)) from
            Finset.sum_congr rfl fun j hj ↦ by
              rw [rcse_succ_of_eq T i (by omega) j, ite_eq_left (Finset.mem_filter.mp hj).2],
            sum_shiftColToLast_ge_lt_pred ci le_rfl
              (fun old_j ↦ T.entry ⟨i.1, Nat.lt_succ_of_lt i.2⟩ old_j + T.entry i.succ old_j),
            Finset.sum_add_distrib]
        have hsplit_old := (Finset.add_sum_erase
          (Finset.univ.filter fun old_j : Fin n ↦ k'.1 < old_j.1)
          (fun old_j ↦ T.entry ⟨i.1, Nat.lt_succ_of_lt i.2⟩ old_j)
          (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, ci]; omega : ci ∈ _)).symm
        have herase_old : (Finset.univ.filter fun old_j : Fin n ↦ k'.1 < old_j.1).erase ci =
            Finset.univ.filter fun old_j : Fin n ↦ i.1 < old_j.1 := by
          ext old_j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            ne_eq, Fin.ext_iff, ci]; omega
        have hnext : (if h : k'.1 + 1 < s - 1 then
            removeConstrainedSingularityEntry T i ⟨k'.1 + 2, Nat.succ_lt_succ h⟩
              ⟨k'.1 + 1, by have := T.lt_cols; omega⟩ else 0) =
            (if h : i.1 + 1 < s then
              T.entry ⟨i.1 + 2, Nat.succ_lt_succ h⟩ ⟨i.1 + 1, h.trans T.lt_cols⟩ else 0) := by
          by_cases hk1 : k'.1 + 1 < s - 1
          · have hi1 : i.1 + 1 < s := by omega
            rw [dite_eq_left hk1, dite_eq_left hi1]
            change removeConstrainedSingularityEntry T i (⟨k'.1 + 1, hk1⟩ : Fin (s - 1)).succ _ = _
            rw [rcse_succ_of_gt T i (u' := ⟨k'.1 + 1, hk1⟩) (by dsimp; omega),
              show shiftColToLast ci ⟨k'.1 + 1, by have := T.lt_cols; omega⟩ =
                ⟨i.1 + 1, hi1.trans T.lt_cols⟩ by
                rw [shiftColToLast_of_ge_of_lt (by dsimp [ci]; omega)
                  (by dsimp; have := T.lt_cols; omega)]; ext; dsimp; omega]
            congr 1; ext; dsimp; omega
          · rw [dite_eq_right hk1, dite_eq_right (by omega : ¬ i.1 + 1 < s)]
        have hmagic := T.diagAlpha_eq_sum_gt_add_of_col_singularity i hsing
        have hk_prev := T.color_sum_eq ⟨k'.1, by omega⟩; dsimp at hk_prev
        rw [dite_eq_left (by omega : k'.1 + 1 < s)] at hk_prev
        have hdiag_eq : T.diagAlpha i =
            T.entry ⟨k'.1 + 2, by omega⟩ ⟨k'.1 + 1, by have := T.lt_cols; omega⟩ := by
          rw [diagAlpha_apply]; congr 1 <;> (ext; dsimp; omega)
        rw [show (⟨k'.1 + 1, by omega⟩ : Fin (s + 1)) = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ from
          Fin.ext (by dsimp; omega), ← hdiag_eq] at hk_prev
        change T.entry 0 new_ck = (∑ u : Fin s with u.1 < k'.1, T.entry u.succ new_ck) + _ + _
          at hk_prev
        rw [hvert, hsplit_h, hlast_val, herase_h, hrem_h, hnext]
        rw [hsplit_old, herase_old] at hk_prev; omega

lemma removeConstrainedSingularity_def {s n : ℕ} (T : Table s n) (i : Fin s)
    (hsing : (∑ u : Fin s, T.alpha u ⟨i.1, i.2.trans T.lt_cols⟩) =
      T.entry 0 ⟨i.1, i.2.trans T.lt_cols⟩) (r : Fin (s - 1 + 1)) (j : Fin n) :
    (T.removeConstrainedSingularity i hsing).entry r j =
      let π := shiftColToLast (⟨i.1, i.2.trans T.lt_cols⟩ : Fin n)
      if r.1 < i.1 then T.entry ⟨r.1, by have := i.2; omega⟩ (π j)
      else if r.1 = i.1 then
        if i.1 ≤ j.1 ∧ j.1 + 1 < n then
          if i.1 = 0 then T.entry 0 (π j) - T.entry i.succ (π j)
          else T.entry ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (π j) + T.entry i.succ (π j)
        else T.entry ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (π j)
      else T.entry ⟨r.1 + 1, by have := i.2; omega⟩ (π j) := by rfl

private lemma removeConstrainedSingularity_res {s n : ℕ} (T : Table s n) (i : Fin s)
    (hsing : (∑ u : Fin s, T.alpha u ⟨i.1, i.2.trans T.lt_cols⟩) =
      T.entry 0 ⟨i.1, i.2.trans T.lt_cols⟩) (r' : Fin (s - 1 + 1)) (j : Fin n) :
    let ci : Fin n := ⟨i.1, i.2.trans T.lt_cols⟩
    let π := shiftColToLast ci
    let T' := T.removeConstrainedSingularity i hsing
    T'.entry 0 j - (∑ u' : Fin (s - 1) with u'.1 < r'.1, T'.entry u'.succ j) =
      if r'.1 < i.1 then T.entry 0 (π j) - ∑ u : Fin s with u.1 < r'.1, T.entry u.succ (π j)
      else if j.1 + 1 < n then
        T.entry 0 (π j) - ∑ u : Fin s with u.1 < r'.1 + 1, T.entry u.succ (π j)
      else T.entry 0 ci - ∑ u : Fin s with u.1 < i.1, T.entry u.succ ci := by
  let ci : Fin n := ⟨i.1, i.2.trans T.lt_cols⟩; dsimp only
  change removeConstrainedSingularityEntry T i 0 j -
    (∑ u' : Fin (s - 1) with u'.1 < r'.1, removeConstrainedSingularityEntry T i u'.succ j) = _
  split_ifs with hr' hjn
  · have hi_pos : 0 < i.1 := (Nat.zero_le r'.1).trans_lt hr'
    rw [rcse_zero, ite_eq_right fun h ↦ hi_pos.ne' h.1,
      sum_removeConstrainedSingularityEntry_of_lt T i hr' j]
  · rw [rcse_zero]; rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
    · have h0 := sum_removeConstrainedSingularityEntry_of_zero T i hi0 r' j
      dsimp only at h0; rw [ite_eq_left hjn] at h0
      rw [ite_eq_left ⟨hi0, hjn⟩, Nat.sub_sub, h0]
    · have hpos := sum_removeConstrainedSingularityEntry_of_pos_of_ge T i hi_pos
        (Nat.not_lt.mp hr') j
      dsimp only at hpos; rw [ite_eq_left hjn] at hpos
      rw [ite_eq_right fun h ↦ hi_pos.ne' h.1, hpos]
  · have hπ : shiftColToLast ci j = ci :=
      shiftColToLast_of_not_lt (by dsimp [ci]; have := i.2; have := T.lt_cols; omega) hjn
    rw [rcse_zero, ite_eq_right fun h ↦ hjn h.2, hπ]
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
    · have h0 := sum_removeConstrainedSingularityEntry_of_zero T i hi0 r' j
      dsimp only at h0; rw [ite_eq_right hjn] at h0
      rw [h0, Finset.sum_eq_zero fun u hu ↦ False.elim (by
        have := (Finset.mem_filter.mp hu).2; omega)]
    · have hpos := sum_removeConstrainedSingularityEntry_of_pos_of_ge T i hi_pos
        (Nat.not_lt.mp hr') j
      dsimp only at hpos; rw [ite_eq_right hjn] at hpos; rw [hpos]

/-- Removing a singularity in constrained column `i` preserves `labeledIdeal` under the cyclic
column relabeling `shiftColToLast ⟨i.1, _⟩`. -/
@[simp, grind =] theorem removeConstrainedSingularity_labeledIdeal {s n : ℕ} {σ : Type*}
    (T : Table s n) (i : Fin s)
    (hsing : (∑ u : Fin s, T.alpha u ⟨i.1, i.2.trans T.lt_cols⟩) =
      T.entry 0 ⟨i.1, i.2.trans T.lt_cols⟩) (K : Type*) [CommSemiring K] (vars : Fin n ↪ σ) :
    (T.removeConstrainedSingularity i hsing).labeledIdeal K
        ((shiftColToLast ⟨i.1, i.2.trans T.lt_cols⟩).toEmbedding.trans vars) =
      T.labeledIdeal K vars := by
  let ci : Fin n := ⟨i.1, i.2.trans T.lt_cols⟩; let π := shiftColToLast ci
  let T' := T.removeConstrainedSingularity i hsing
  let last : Fin n := ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩
  have hs : 0 < s := (Nat.zero_le i.1).trans_lt i.2
  have hπl : π last = ci := shiftColToLast_of_not_lt
    (by dsimp [ci, last]; have := i.2; have := T.lt_cols; omega) (by dsimp [last]; omega)
  have hci_res_zero : ∀ r : Fin (s + 1), i.1 < r.1 →
      T.entry 0 ci - (∑ u : Fin s with u.1 < r.1, T.entry u.succ ci) = 0 := fun r hr ↦ by
    have hsum_all : (∑ u : Fin s with u.1 ≤ ci.1, T.entry u.succ ci) =
        ∑ u : Fin s, T.alpha u ci := by
      simp only [alpha_apply]
      refine Finset.sum_subset (fun _ _ ↦ Finset.mem_univ _) fun u _ hnot ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      exact T.entry_eq_zero_of_gt u ci (Nat.lt_of_not_ge hnot)
    change (∑ u : Fin s, T.alpha u ci) = T.entry 0 ci at hsing
    rw [T.sum_entry_lt_eq_sum_le_of_lt r ci hr, hsum_all, hsing, Nat.sub_self]
  have hgen_lt : ∀ (r' : Fin (s - 1 + 1)) (j t : Fin n), r'.1 < i.1 →
      T'.genExp r' j t = T.genExp ⟨r'.1, by omega⟩ (π j) (π t) := fun r' j t hr' ↦ by
    have ht_iff : t.1 < r'.1 ↔ (π t).1 < r'.1 := by
      by_cases htc : t.1 < i.1
      · rw [shiftColToLast_of_lt (c := ci) htc]
      · refine ⟨fun h ↦ False.elim (htc (h.trans hr')), fun h ↦ False.elim ?_⟩
        by_cases htn : t.1 + 1 < n
        · rw [shiftColToLast_of_ge_of_lt (c := ci) (Nat.not_lt.mp htc) htn] at h; dsimp at h; omega
        · rw [shiftColToLast_of_not_lt (c := ci) (Nat.not_lt.mp htc) htn] at h; dsimp [ci] at h
          omega
    rw [T'.genExp_apply, T.genExp_apply]; simp only [ht_iff, π.injective.eq_iff]
    split_ifs with h
    · have hres := removeConstrainedSingularity_res T i hsing r' t
      dsimp only at hres; rw [ite_eq_left hr'] at hres; exact hres
    · rfl
  have hgen_ge_lt_pred : ∀ (r' : Fin (s - 1 + 1)) (j t : Fin n),
      i.1 ≤ r'.1 → j.1 + 1 < n →
      T'.genExp r' j t = T.genExp ⟨r'.1 + 1, by have := r'.2; omega⟩ (π j) (π t) :=
    fun r' j t hr' hjn ↦ by
      by_cases htn : t.1 + 1 < n
      · have ht_iff : t.1 < r'.1 ↔ (π t).1 < r'.1 + 1 := by
          by_cases htc : t.1 < i.1
          · rw [shiftColToLast_of_lt (c := ci) htc]; omega
          · rw [shiftColToLast_of_ge_of_lt (c := ci) (Nat.not_lt.mp htc) htn]; dsimp; omega
        rw [T'.genExp_apply, T.genExp_apply]; simp only [ht_iff, π.injective.eq_iff]
        split_ifs with h
        · have hres := removeConstrainedSingularity_res T i hsing r' t; dsimp only at hres
          rw [ite_eq_right (Nat.not_lt.mpr hr'), ite_eq_left htn] at hres; exact hres
        · rfl
      · obtain rfl : t = last := Fin.ext (by have := t.2; dsimp [last]; omega)
        rw [T'.genExp_apply_of_not_lt_of_ne r' j last
            (by have := r'.2; have := T.lt_cols; dsimp [last]; omega)
            (fun h ↦ by subst h; dsimp [last] at hjn; omega),
          hπl, T.genExp_apply, ite_eq_left (Or.inl (by dsimp [ci]; omega))]
        exact (hci_res_zero ⟨r'.1 + 1, by have := r'.2; omega⟩ (by dsimp; omega)).symm
  rw [labeledIdeal_eq_span_monomial, labeledIdeal_eq_span_monomial]
  refine le_antisymm (span_monomial_le_of_forall_exists_le ?_)
    (span_monomial_le_of_forall_exists_le ?_)
  · rintro _ ⟨⟨⟨r', j⟩, hr'j⟩, _, rfl⟩; dsimp only at hr'j
    by_cases hr' : r'.1 < i.1
    · have hr'π : r'.1 ≤ (π j).1 := by
        by_cases hjc : j.1 < i.1
        · rw [shiftColToLast_of_lt (c := ci) hjc]; exact hr'j
        · by_cases hjn : j.1 + 1 < n
          · rw [shiftColToLast_of_ge_of_lt (c := ci) (Nat.not_lt.mp hjc) hjn]; dsimp; omega
          · rw [shiftColToLast_of_not_lt (c := ci) (Nat.not_lt.mp hjc) hjn]; dsimp [ci]; omega
      refine ⟨_, ⟨⟨(⟨r'.1, by omega⟩, π j), hr'π⟩, Set.mem_univ _, rfl⟩, ?_⟩
      dsimp only; rw [le_embDomain_perm_trans_iff]; exact fun t ↦ (hgen_lt r' j t hr').symm.le
    · have hi_le : i.1 ≤ r'.1 := Nat.not_lt.mp hr'
      by_cases hjn : j.1 + 1 < n
      · have hr'π : r'.1 + 1 ≤ (π j).1 := by
          rw [shiftColToLast_of_ge_of_lt (c := ci) (hi_le.trans hr'j) hjn]; dsimp; omega
        refine ⟨_, ⟨⟨(⟨r'.1 + 1, by have := r'.2; omega⟩, π j), hr'π⟩, Set.mem_univ _, rfl⟩, ?_⟩
        dsimp only; rw [le_embDomain_perm_trans_iff]
        exact fun t ↦ (hgen_ge_lt_pred r' j t hi_le hjn).symm.le
      · obtain rfl : j = last := Fin.ext (by have := j.2; dsimp [last]; omega)
        let ri : Fin (s + 1) := ⟨i.1, Nat.lt_succ_of_lt i.2⟩
        refine ⟨_, ⟨⟨(ri, ci), le_rfl⟩, Set.mem_univ _, rfl⟩, ?_⟩
        dsimp only; rw [le_embDomain_perm_trans_iff]; intro t
        by_cases htc : t.1 < i.1
        · have hπt : π t = t := shiftColToLast_of_lt htc
          rw [hπt, T.genExp_apply_of_lt ri ci t htc, T'.genExp_apply,
            ite_eq_left (Or.inl (htc.trans_le hi_le))]
          have hres := removeConstrainedSingularity_res T i hsing r' t; dsimp only at hres
          rw [ite_eq_right hr', ite_eq_left (by have := i.2; have := T.lt_cols; omega), hπt]
            at hres
          change _ ≤ T'.entry 0 t - ∑ u' : Fin (s - 1) with u'.1 < r'.1, T'.entry u'.succ t
          rw [hres, T.sum_entry_lt_eq_sum_le_of_lt ⟨r'.1 + 1, by have := r'.2; omega⟩ t
            (by dsimp; omega)]
        · by_cases htn : t.1 + 1 < n
          · have hπt := shiftColToLast_of_ge_of_lt (c := ci) (Nat.not_lt.mp htc) htn
            rw [T.genExp_apply_of_not_lt_of_ne ri ci (π t) (by rw [hπt]; dsimp [ri]; omega)
              (fun h ↦ by have := congrArg Fin.val (hπt.symm.trans h); dsimp [ci] at this; omega)]
            exact Nat.zero_le _
          · obtain rfl : t = last := Fin.ext (by have := t.2; dsimp [last]; omega)
            rw [hπl, T.genExp_apply_self ri ci, T'.genExp_apply_self r' last]
            have hres := removeConstrainedSingularity_res T i hsing r' last; dsimp only at hres
            rw [ite_eq_right hr', ite_eq_right (by dsimp [last]; omega)] at hres
            exact hres.symm.le
  · rintro _ ⟨⟨⟨r, old_j⟩, hroj⟩, _, rfl⟩; dsimp only at hroj
    by_cases hr_lt : r.1 < i.1
    · let r' : Fin (s - 1 + 1) := ⟨r.1, by have := i.2; omega⟩
      have hr'j : r'.1 ≤ (π.symm old_j).1 := by
        by_cases hoj : old_j.1 < i.1
        · rw [shiftColToLast_symm_of_lt (c := ci) hoj]; exact hroj
        · rcases eq_or_lt_of_le (Nat.not_lt.mp hoj) with heq | hgt
          · rw [show old_j = ci from Fin.ext heq.symm, shiftColToLast_symm_self ci]
            dsimp [r']; have := T.lt_cols; omega
          · rw [shiftColToLast_symm_of_gt (c := ci) hgt]; dsimp [r']; omega
      refine ⟨_, ⟨⟨(r', π.symm old_j), hr'j⟩, Set.mem_univ _, rfl⟩, ?_⟩
      dsimp only; rw [embDomain_perm_trans_le_iff]; intro t
      have h := hgen_lt r' (π.symm old_j) t hr_lt
      rw [π.apply_symm_apply, show (⟨r'.1, by omega⟩ : Fin (s + 1)) = r from Fin.ext rfl] at h
      exact h.le
    · rcases eq_or_lt_of_le (Nat.not_lt.mp hr_lt) with hr_eq_val | hr_gt
      · by_cases hoj_eq : old_j = ci
        · subst hoj_eq; obtain rfl : r = ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := Fin.ext hr_eq_val.symm
          let r' : Fin (s - 1 + 1) := ⟨i.1, by have := i.2; omega⟩
          refine ⟨_, ⟨⟨(r', last), by dsimp [r', last]; have := i.2; have := T.lt_cols; omega⟩,
            Set.mem_univ _, rfl⟩, ?_⟩
          dsimp only; rw [embDomain_perm_trans_le_iff]; intro t
          by_cases htc : t.1 < i.1
          · have hπt : π t = t := shiftColToLast_of_lt htc
            rw [hπt, T.genExp_apply_of_lt ⟨i.1, _⟩ ci t htc, T'.genExp_apply,
              ite_eq_left (Or.inl htc)]
            have hres := removeConstrainedSingularity_res T i hsing r' t; dsimp only at hres
            rw [ite_eq_right (Nat.lt_irrefl i.1),
              ite_eq_left (by have := i.2; have := T.lt_cols; omega), hπt] at hres
            change T'.entry 0 t - (∑ u' : Fin (s - 1) with u'.1 < r'.1, T'.entry u'.succ t) ≤ _
            rw [hres, T.sum_entry_lt_eq_sum_le_of_lt ⟨i.1 + 1, by have := i.2; omega⟩ t
              (by dsimp; omega)]
          · by_cases htl : t = last
            · subst htl; rw [hπl, T'.genExp_apply_self r' last, T.genExp_apply_self]
              have hres := removeConstrainedSingularity_res T i hsing r' last; dsimp only at hres
              rw [ite_eq_right (Nat.lt_irrefl i.1), ite_eq_right (by dsimp [last]; omega)] at hres
              exact hres.le
            · rw [T'.genExp_apply_of_not_lt_of_ne r' last t htc htl]; exact Nat.zero_le _
        · have hoj_gt : i.1 < old_j.1 :=
            lt_of_le_of_ne (hr_eq_val.trans_le hroj) (fun h ↦ hoj_eq (Fin.ext h.symm))
          let r' : Fin (s - 1 + 1) := ⟨i.1, by have := i.2; omega⟩; let j' : Fin n := π.symm old_j
          have hj'_val : j' = ⟨old_j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) old_j.2⟩ :=
            shiftColToLast_symm_of_gt (c := ci) hoj_gt
          have hj'n : j'.1 + 1 < n := by rw [hj'_val]; dsimp; have := old_j.2; omega
          have hr'j' : r'.1 ≤ j'.1 := by rw [hj'_val]; dsimp [r']; omega
          refine ⟨_, ⟨⟨(r', j'), hr'j'⟩, Set.mem_univ _, rfl⟩, ?_⟩
          dsimp only; rw [embDomain_perm_trans_le_iff]; intro t
          have h := hgen_ge_lt_pred r' j' t le_rfl hj'n; rw [π.apply_symm_apply] at h; rw [h]
          generalize π t = x
          change T.genExp ⟨i.1 + 1, by have := i.2; omega⟩ old_j x ≤ T.genExp r old_j x
          by_cases hxi : x.1 < i.1
          · rw [T.genExp_apply_of_lt ⟨i.1 + 1, _⟩ old_j x (by dsimp; omega),
              T.genExp_apply_of_lt r old_j x (by omega)]
          · by_cases hxci : x = ci
            · subst hxci; rw [T.genExp_apply, ite_eq_left (Or.inl (by dsimp [ci]; omega)),
                hci_res_zero ⟨i.1 + 1, by have := i.2; omega⟩ (by dsimp; omega)]
              exact Nat.zero_le _
            · by_cases hxoj : x = old_j
              · subst hxoj; rw [T.genExp_apply_self, T.genExp_apply_self]
                exact Nat.sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega)
                  (fun _ _ _ ↦ Nat.zero_le _)) _
              · rw [T.genExp_apply_of_not_lt_of_ne ⟨i.1 + 1, _⟩ old_j x
                  (fun hlt ↦ hxci (Fin.ext (by dsimp at hlt; dsimp [ci]; omega))) hxoj]
                exact Nat.zero_le _
      · have hoj_gt : i.1 < old_j.1 := hr_gt.trans_le hroj
        let r' : Fin (s - 1 + 1) := ⟨r.1 - 1, by have := r.2; omega⟩
        let j' : Fin n := π.symm old_j
        have hj'_val : j' = ⟨old_j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) old_j.2⟩ :=
          shiftColToLast_symm_of_gt (c := ci) hoj_gt
        have hj'n : j'.1 + 1 < n := by rw [hj'_val]; dsimp; have := old_j.2; omega
        have hr'j' : r'.1 ≤ j'.1 := by rw [hj'_val]; dsimp [r']; omega
        refine ⟨_, ⟨⟨(r', j'), hr'j'⟩, Set.mem_univ _, rfl⟩, ?_⟩
        dsimp only; rw [embDomain_perm_trans_le_iff]; intro t
        have h := hgen_ge_lt_pred r' j' t (by dsimp [r']; omega) hj'n
        rw [π.apply_symm_apply, show (⟨r'.1 + 1, by have := r'.2; omega⟩ : Fin (s + 1)) = r from
          Fin.ext (by dsimp [r']; omega)] at h; exact h.le

@[simp, grind =] theorem removeConstrainedSingularity_isProper_iff {s n : ℕ} (T : Table s n)
    (i : Fin s)
    (hsing : (∑ u : Fin s, T.alpha u ⟨i.1, i.2.trans T.lt_cols⟩) =
      T.entry 0 ⟨i.1, i.2.trans T.lt_cols⟩) :
    (T.removeConstrainedSingularity i hsing).IsProper ↔ T.IsProper := by
  let π := shiftColToLast (⟨i.1, i.2.trans T.lt_cols⟩ : Fin n)
  rw [isProper_iff_labeledIdeal_ne_top ℕ _ (π.toEmbedding.trans (.refl (Fin n))),
    isProper_iff_labeledIdeal_ne_top ℕ T (.refl (Fin n)),
    T.removeConstrainedSingularity_labeledIdeal i hsing ℕ (.refl (Fin n))]

@[simp, grind =] theorem removeConstrainedSingularity_socleDeg {s n : ℕ} (T : Table s n)
    (i : Fin s)
    (hsing : (∑ u : Fin s, T.alpha u ⟨i.1, i.2.trans T.lt_cols⟩) =
      T.entry 0 ⟨i.1, i.2.trans T.lt_cols⟩) :
    (T.removeConstrainedSingularity i hsing).socleDeg = T.socleDeg := by
  let ci : Fin n := ⟨i.1, i.2.trans T.lt_cols⟩; let π := shiftColToLast ci
  let T' := T.removeConstrainedSingularity i hsing
  let last : Fin n := ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩
  have hs : 0 < s := (Nat.zero_le i.1).trans_lt i.2; change T'.socleDeg = T.socleDeg
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · obtain rfl : i = ⟨0, hs⟩ := Fin.ext hi0
    have hsplit_T' := (Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ T'.entry 0 j)
      (Finset.mem_univ last)).symm
    have hlast_T' : T'.entry 0 last = T.entry 0 ci := by
      change removeConstrainedSingularityEntry T ⟨0, hs⟩ 0 last = T.entry 0 ci
      rw [rcse_zero, ite_eq_right (by dsimp [last]; omega), show shiftColToLast ci last = ci from
        shiftColToLast_of_not_lt (by dsimp [ci, last]; omega) (by dsimp [last]; omega)]
    have herase : Finset.univ.erase last =
        Finset.univ.filter (fun j : Fin n ↦ 0 ≤ j.1 ∧ j.1 + 1 < n) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
        ne_eq, Fin.ext_iff, last]; have := j.2; omega
    have hrem_T' : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 ≤ j.1 ∧ j.1 + 1 < n),
        T'.entry 0 j) = ∑ old_j : Fin n with 0 < old_j.1,
          (T.entry 0 old_j - T.entry ⟨1, Nat.succ_lt_succ hs⟩ old_j) := by
      rw [show (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 ≤ j.1 ∧ j.1 + 1 < n), T'.entry 0 j) =
          ∑ j : Fin n with 0 ≤ j.1 ∧ j.1 + 1 < n,
            (T.entry 0 (shiftColToLast ci j) -
              T.entry ⟨1, Nat.succ_lt_succ hs⟩ (shiftColToLast ci j)) from
        Finset.sum_congr rfl fun j hj ↦ by
          change removeConstrainedSingularityEntry T ⟨0, hs⟩ 0 j = _
          rw [rcse_zero, ite_eq_left ⟨rfl, (Finset.mem_filter.mp hj).2.2⟩]; rfl]
      exact sum_shiftColToLast_ge_lt_pred ci (m := 0) le_rfl
        (fun old_j ↦ T.entry 0 old_j - T.entry ⟨1, Nat.succ_lt_succ hs⟩ old_j)
    have hadd_sub : (∑ old_j : Fin n with 0 < old_j.1,
          (T.entry 0 old_j - T.entry ⟨1, Nat.succ_lt_succ hs⟩ old_j)) +
        (∑ old_j : Fin n with 0 < old_j.1, T.entry ⟨1, Nat.succ_lt_succ hs⟩ old_j) =
        ∑ old_j : Fin n with 0 < old_j.1, T.entry 0 old_j := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun old_j _ ↦ Nat.sub_add_cancel
        ((Finset.single_le_sum (f := fun u : Fin s ↦ T.entry u.succ old_j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hs⟩ : Fin s))).trans
          (T.col_sum_le old_j))
    have hsplit_T := (Finset.add_sum_erase Finset.univ (fun old_j : Fin n ↦ T.entry 0 old_j)
      (Finset.mem_univ ci)).symm
    have herase_ci : Finset.univ.erase ci =
        Finset.univ.filter (fun old_j : Fin n ↦ 0 < old_j.1) := by
      ext old_j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter,
        true_and, ne_eq, Fin.ext_iff, ci]; omega
    have hcol0 := T.color_sum_eq ⟨0, hs⟩; dsimp at hcol0
    change T.entry 0 ci = (∑ u : Fin s with u.1 < 0, T.entry u.succ ci) + _ + _ at hcol0
    rw [show (∑ u : Fin s with u.1 < 0, T.entry u.succ ci) = 0 by simp, zero_add] at hcol0
    have hfT' : T'.firstDiag =
        if h : 1 < s then T.entry ⟨2, Nat.succ_lt_succ h⟩ ⟨1, h.trans T.lt_cols⟩ else 0 := by
      rw [firstDiag_def]; by_cases hs1 : 1 < s
      · have hs1' : 0 < s - 1 := by omega
        rw [dite_eq_left hs1', dite_eq_left hs1]
        change removeConstrainedSingularityEntry T ⟨0, hs⟩ (⟨0, hs1'⟩ : Fin (s - 1)).succ _ = _
        rw [rcse_succ_of_gt T ⟨0, hs⟩ (u' := ⟨0, hs1'⟩) (by dsimp; omega),
          show shiftColToLast ci ⟨0, hs1'.trans T'.lt_cols⟩ = ⟨1, hs1.trans T.lt_cols⟩ from
            shiftColToLast_of_ge_of_lt (by dsimp [ci]; omega) (by dsimp; have := T.lt_cols; omega)]
      · rw [dite_eq_right (by omega : ¬ 0 < s - 1), dite_eq_right hs1]
    have hmagic := T.diagAlpha_eq_sum_gt_add_of_col_singularity ⟨0, hs⟩ hsing; dsimp at hmagic
    rw [socleDeg_def, socleDeg_def, hsplit_T', hlast_T', herase, hrem_T', hsplit_T, herase_ci,
      hfT', (T.firstDiag_of_pos hs).trans (T.diagAlpha_apply ⟨0, hs⟩).symm, hmagic]; omega
  · have hs_gt : 1 < s := by have := i.2; omega
    have hsum_top : (∑ j : Fin n, T'.entry 0 j) = ∑ j : Fin n, T.entry 0 j := by
      rw [show (∑ j : Fin n, T'.entry 0 j) = ∑ j : Fin n, T.entry 0 (π j) from
        Finset.sum_congr rfl fun j _ ↦ by
          change removeConstrainedSingularityEntry T i 0 j = _
          rw [rcse_zero, ite_eq_right fun h ↦ hi_pos.ne' h.1]]
      exact Equiv.sum_comp π (fun j ↦ T.entry 0 j)
    have hf : T'.firstDiag = T.firstDiag := by
      have hs1' : 0 < s - 1 := by omega
      rw [T'.firstDiag_of_pos hs1', T.firstDiag_of_pos hs]
      change removeConstrainedSingularityEntry T i (⟨0, hs1'⟩ : Fin (s - 1)).succ _ = _
      have hπ0 : shiftColToLast ci ⟨0, hs1'.trans T'.lt_cols⟩ = ⟨0, hs.trans T.lt_cols⟩ :=
        shiftColToLast_of_lt (by dsimp [ci]; omega)
      by_cases hi1 : 1 < i.1
      · rw [rcse_succ_of_lt T i (u' := ⟨0, hs1'⟩) (by dsimp; omega), hπ0]
      · have hi_eq1 : (⟨0, hs1'⟩ : Fin (s - 1)).1 + 1 = i.1 := by dsimp; omega
        rw [rcse_succ_of_eq T i (u' := ⟨0, hs1'⟩) hi_eq1, ite_eq_right (by dsimp; omega), hπ0]
        congr 1; exact Fin.ext hi_eq1.symm
    rw [socleDeg_def, socleDeg_def, hsum_top, hf]

end Table

end Papers.arxiv_2109_11417

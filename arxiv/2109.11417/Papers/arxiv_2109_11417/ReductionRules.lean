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
# Reduction of Tables to Normal Form: Rules 1–3

Formalization of Appendix A Rules 1–3 (`cutAtDiagZero`, `dropLastZeroCol`, and
`removeLastColSingularity`) and their monomial-ideal and socle-degree invariance in
`MvPolynomial σ K` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.11417».Table.cutAtDiagZero`,
  `Papers.«arxiv-2109.11417».Table.cutAtDiagZero_ideal`: Rule 1 (cutting at `α_{i, i} = 0`).
- `Papers.«arxiv-2109.11417».Table.diagAlpha_pred_eq_zero_of_succ_cols_zero`,
  `Papers.«arxiv-2109.11417».Table.dropLastZeroCol`,
  `Papers.«arxiv-2109.11417».Table.dropLastZeroCol_labeledIdeal_sup_singleton`: Rule 2 (splitting
  off an unconstrained zero column as a disjoint `(0, 1)`-singleton component).
- `Papers.«arxiv-2109.11417».Table.removeLastColSingularity`,
  `Papers.«arxiv-2109.11417».Table.removeLastColSingularity_ideal`: Rule 3 (removing a singularity
  in an unconstrained column).

## Source correspondence

Formalizes `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`)
under standard Lean axioms: Appendix A (`\label{reduction}`, Rules 1–3).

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

/-! ### 2. Rule 1: Cutting at a vanishing diagonal entry `α_{i, i} = 0` -/

/-- Cutting at `α_{i, i} = 0`: keeps top row `0` and color rows `1 .. i.1` while erasing the last
`s - i.1` color rows of `T : Table s n`. -/
def cutAtDiagZero {s n : ℕ} (T : Table s n) (i : Fin s) (hdiag : T.diagAlpha i = 0) :
    Table i.1 n where
  lt_cols := i.2.trans T.lt_cols
  entry := Matrix.of fun r j ↦ T.entry ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_succ i.2.le)⟩ j
  entry_eq_zero_of_gt u j hj := T.entry_eq_zero_of_gt ⟨u.1, u.2.trans i.2⟩ j hj
  col_sum_le j :=
    (sum_fin_castLE_le i.2.le fun u : Fin s ↦ T.entry u.succ j).trans (T.col_sum_le j)
  color_sum_eq k := by
    dsimp
    have hvert : (∑ u : Fin i.1 with u.1 < k.1, T.entry ⟨u.1 + 1,
          Nat.lt_of_lt_of_le u.succ.2 (Nat.succ_le_succ i.2.le)⟩
          ⟨k.1, k.2.trans (i.2.trans T.lt_cols)⟩) =
        ∑ u : Fin s with u.1 < k.1, T.entry u.succ ⟨k.1, (k.2.trans i.2).trans T.lt_cols⟩ :=
      sum_fin_lt_castLE_eq i.2.le k.2.le
        (fun u : Fin s ↦ T.entry u.succ ⟨k.1, (k.2.trans i.2).trans T.lt_cols⟩)
    rw [hvert]; have hk_eq := T.color_sum_eq ⟨k.1, k.2.trans i.2⟩; dsimp at hk_eq
    split_ifs with hk
    · rw [dite_eq_left (hk.trans i.2)] at hk_eq; exact hk_eq
    · have hks : k.1 + 1 < s := by omega
      rw [dite_eq_left hks] at hk_eq
      have hzero : T.entry ⟨k.1 + 2, Nat.succ_lt_succ hks⟩ ⟨k.1 + 1, hks.trans T.lt_cols⟩ = 0 := by
        rw [show (⟨k.1 + 2, Nat.succ_lt_succ hks⟩ : Fin (s + 1)) = i.succ from
            Fin.ext (by dsimp; omega),
          show (⟨k.1 + 1, hks.trans T.lt_cols⟩ : Fin n) = ⟨i.1, i.2.trans T.lt_cols⟩ from
            Fin.ext (by dsimp; omega), ← T.diagAlpha_apply i]
        exact hdiag
      rw [hzero, add_zero] at hk_eq; rw [add_zero]; exact hk_eq

lemma cutAtDiagZero_def {s n : ℕ} (T : Table s n) (i : Fin s) (hdiag : T.diagAlpha i = 0) :
    (T.cutAtDiagZero i hdiag).entry = Matrix.of fun r j ↦
      T.entry ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_succ i.2.le)⟩ j := by rfl

@[simp, grind =] lemma cutAtDiagZero_entry {s n : ℕ} (T : Table s n) (i : Fin s)
    (hdiag : T.diagAlpha i = 0) (r : Fin (i.1 + 1)) (j : Fin n) :
    (T.cutAtDiagZero i hdiag).entry r j =
      T.entry ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_succ i.2.le)⟩ j := by rfl

@[simp, grind =] theorem cutAtDiagZero_firstDiag {s n : ℕ} (T : Table s n) (i : Fin s)
    (hdiag : T.diagAlpha i = 0) : (T.cutAtDiagZero i hdiag).firstDiag = T.firstDiag := by
  have hs : 0 < s := (Nat.zero_le i.1).trans_lt i.2
  rw [T.firstDiag_of_pos hs, firstDiag_def]; split_ifs with hi0
  · rfl
  · obtain rfl : i = ⟨0, hs⟩ := Fin.ext (by dsimp; omega); simpa [diagAlpha_apply] using hdiag.symm

@[simp, grind =] theorem cutAtDiagZero_socleDeg {s n : ℕ} (T : Table s n) (i : Fin s)
    (hdiag : T.diagAlpha i = 0) : (T.cutAtDiagZero i hdiag).socleDeg = T.socleDeg := by
  simp [socleDeg_def]

private lemma cutAtDiagZero_genExp_eq {s n : ℕ} (T : Table s n) (i : Fin s)
    (hdiag : T.diagAlpha i = 0) (r : Fin (i.1 + 1)) (j : Fin n) :
    (T.cutAtDiagZero i hdiag).genExp r j =
      T.genExp ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_succ i.2.le)⟩ j := by
  ext t; simp only [genExp_apply, cutAtDiagZero_entry]; split_ifs with h
  · exact congrArg (T.entry 0 t - ·)
      (sum_fin_lt_castLE_eq i.2.le (Nat.le_of_lt_succ r.2) fun u : Fin s ↦ T.entry u.succ t)
  · rfl

/-- Cutting `T` at `α_{i, i} = 0` preserves the associated monomial ideal `K(T)`. -/
@[simp, grind =] theorem cutAtDiagZero_ideal {s n : ℕ} (T : Table s n) (i : Fin s)
    (hdiag : T.diagAlpha i = 0) (K : Type*) [CommSemiring K] :
    (T.cutAtDiagZero i hdiag).ideal K = T.ideal K := by
  refine ideal_eq_of_genExp_dominance (T.cutAtDiagZero i hdiag) T (fun p' ↦ ?_) (fun p ↦ ?_) K
  · refine ⟨⟨(⟨p'.1.1.1, Nat.lt_of_lt_of_le p'.1.1.2 (Nat.succ_le_succ i.2.le)⟩, p'.1.2), p'.2⟩,
      ?_⟩
    rw [T.cutAtDiagZero_genExp_eq i hdiag]
  · rcases p with ⟨⟨r, j⟩, hrj⟩
    by_cases hri : r.1 ≤ i.1
    · refine ⟨⟨(⟨r.1, Nat.lt_succ_of_le hri⟩, j), hrj⟩, ?_⟩
      rw [T.cutAtDiagZero_genExp_eq i hdiag]
    · push Not at hri
      let r₀ : Fin (i.1 + 1) := ⟨i.1, Nat.lt_succ_self i.1⟩
      let j₀ : Fin n := ⟨i.1, i.2.trans T.lt_cols⟩
      refine ⟨⟨(r₀, j₀), le_rfl⟩, fun t ↦ ?_⟩
      rw [T.cutAtDiagZero_genExp_eq i hdiag r₀ j₀]
      let r₀' : Fin (s + 1) := ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      change T.genExp r₀' j₀ t ≤ T.genExp r j t
      by_cases ht : t.1 < i.1
      · rw [T.genExp_apply_of_lt r₀' j₀ t ht, T.genExp_apply_of_lt r j t (ht.trans hri)]
      · by_cases htj : t = j₀
        · subst htj; rw [T.genExp_apply_self r₀' j₀, T.genExp_apply_of_lt r j j₀ hri]
          have hsplit := Finset.add_sum_erase (Finset.univ.filter fun u : Fin s ↦ u.1 ≤ i.1)
            (fun u ↦ T.entry u.succ j₀) (by simp : i ∈ _)
          have herase : (Finset.univ.filter fun u : Fin s ↦ u.1 ≤ i.1).erase i =
              Finset.univ.filter fun u : Fin s ↦ u.1 < i.1 := by
            ext u; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              ne_eq, Fin.ext_iff]; omega
          have hentry : T.entry i.succ j₀ = 0 := by rw [← T.diagAlpha_apply i]; exact hdiag
          rw [herase, hentry, zero_add] at hsplit; rw [← hsplit]
        · rw [T.genExp_apply_of_not_lt_of_ne r₀' j₀ t ht htj]; exact Nat.zero_le _

@[simp, grind =] theorem cutAtDiagZero_labeledIdeal {s n : ℕ} {σ : Type*} (T : Table s n)
    (i : Fin s) (hdiag : T.diagAlpha i = 0) (K : Type*) [CommSemiring K] (vars : Fin n ↪ σ) :
    (T.cutAtDiagZero i hdiag).labeledIdeal K vars = T.labeledIdeal K vars := by
  rw [labeledIdeal_def, labeledIdeal_def, T.cutAtDiagZero_ideal i hdiag K]

@[simp, grind =] theorem cutAtDiagZero_isProper_iff {s n : ℕ} (T : Table s n) (i : Fin s)
    (hdiag : T.diagAlpha i = 0) : (T.cutAtDiagZero i hdiag).IsProper ↔ T.IsProper := by
  rw [isProper_iff_ideal_ne_top ℕ, isProper_iff_ideal_ne_top ℕ, T.cutAtDiagZero_ideal i hdiag ℕ]

/-! ### 3. Rule 2: Splitting off an unconstrained almost-zero column -/

/-- If `0 < s` and every unconstrained column of `T : Table s n` vanishes in the last color row
`s - 1`, then the last diagonal entry `α_{s - 1, s - 1}` vanishes. -/
theorem diagAlpha_pred_eq_zero_of_unconstrained_last_row_zero {s n : ℕ} (T : Table s n) (hs : 0 < s)
    (hzero : ∀ j : Fin n, s ≤ j.1 → T.alpha ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ j = 0) :
    T.diagAlpha ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ = 0 := by
  let k : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
  let ck : Fin n := ⟨k.1, k.2.trans T.lt_cols⟩
  have hcol := T.color_sum_eq k
  have hhoriz : (∑ j : Fin n with k.1 < j.1, T.entry k.succ j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      rw [← T.alpha_apply k j]; exact hzero j (by dsimp [k] at hj'; omega)
  have hdiag_next : (if h : k.1 + 1 < s then
      T.entry ⟨k.1 + 2, Nat.succ_lt_succ h⟩ ⟨k.1 + 1, h.trans T.lt_cols⟩ else 0) = 0 := by
    split_ifs with h <;> [ (dsimp [k] at h; omega); rfl ]
  rw [hhoriz, add_zero, hdiag_next, add_zero] at hcol
  change T.entry 0 ck = ∑ u : Fin s with u.1 < k.1, T.entry u.succ ck at hcol
  have hsplit := (Finset.add_sum_erase Finset.univ (fun u : Fin s ↦ T.entry u.succ ck)
    (Finset.mem_univ k)).symm
  have hle_erase : (∑ u : Fin s with u.1 < k.1, T.entry u.succ ck) ≤
      ∑ u ∈ Finset.univ.erase k, T.entry u.succ ck :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu; simp [Fin.ext_iff, hu.ne])
      fun _ _ _ ↦ Nat.zero_le _
  have hle_top := T.col_sum_le ck; rw [T.diagAlpha_apply k]; change T.entry k.succ ck = 0; omega

/-- When `0 < s` and `n = s + 1`, if the sole unconstrained column `s` has all color entries equal
to `0`, then `T.diagAlpha ⟨s - 1, _⟩ = 0` (a vanishing diagonal occurs). -/
theorem diagAlpha_pred_eq_zero_of_succ_cols_zero {s n : ℕ} (T : Table s n) (hs : 0 < s)
    (hn : n = s + 1) (hzero : ∀ i : Fin s, T.alpha i ⟨s, by omega⟩ = 0) :
    T.diagAlpha ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ = 0 :=
  T.diagAlpha_pred_eq_zero_of_unconstrained_last_row_zero hs fun j hj ↦ by
    rw [show j = ⟨s, by omega⟩ from Fin.ext (by dsimp; have := j.2; omega)]; exact hzero _

/-- Whenever `0 < s`, all diagonal entries of `T` are nonzero, and some unconstrained column `j`
has all color entries equal to `0`, `T` has at least two unconstrained columns (`s + 1 < n`). -/
theorem succ_lt_cols_of_diagAlpha_ne_zero_of_alpha_eq_zero {s n : ℕ} (T : Table s n) (hs : 0 < s)
    (hdiag : ∀ i : Fin s, T.diagAlpha i ≠ 0) {j : Fin n} (hj : s ≤ j.1)
    (hzero : ∀ i : Fin s, T.alpha i j = 0) : s + 1 < n := by
  have hsn : s < n := T.lt_cols; by_contra hnot; have hn : n = s + 1 := by omega
  have hj_eq : j = ⟨s, hsn⟩ := Fin.ext (by dsimp; have := j.2; omega)
  exact hdiag ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
    (T.diagAlpha_pred_eq_zero_of_succ_cols_zero hs hn fun i ↦ hj_eq ▸ hzero i)

/-- Dropping the last unconstrained zero column: given `s + 1 < n` and vanishing color entries
in column `n - 1`, restricts `T : Table s n` to its first `n - 1` columns. -/
def dropLastZeroCol {s n : ℕ} (T : Table s n) (hsn : s + 1 < n)
    (hzero : ∀ i : Fin s, T.alpha i ⟨n - 1, by omega⟩ = 0) : Table s (n - 1) where
  lt_cols := by omega
  entry := Matrix.of fun r j ↦ T.entry r ⟨j.1, by omega⟩
  entry_eq_zero_of_gt i j hj := T.entry_eq_zero_of_gt i ⟨j.1, by omega⟩ hj
  col_sum_le j := T.col_sum_le ⟨j.1, by omega⟩
  color_sum_eq k := by
    dsimp; have hk_eq := T.color_sum_eq k; let last : Fin n := ⟨n - 1, by omega⟩
    have hlast_mem : last ∈ Finset.univ.filter fun j : Fin n ↦ k.1 < j.1 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, last]; have := k.2; omega
    have hsplit := (Finset.add_sum_erase (Finset.univ.filter fun j : Fin n ↦ k.1 < j.1)
      (fun j ↦ T.entry k.succ j) hlast_mem).symm
    rw [← T.alpha_apply k last, hzero k, zero_add] at hsplit
    have hhoriz : (∑ j : Fin (n - 1) with k.1 < j.1, T.entry k.succ ⟨j.1, by omega⟩) =
        ∑ j : Fin n with k.1 < j.1, T.entry k.succ j := by
      rw [hsplit]; refine Finset.sum_bij (fun j _ ↦ (⟨j.1, by omega⟩ : Fin n))
        (fun j hj ↦ Finset.mem_erase.mpr ⟨fun heq ↦ j.2.ne (congrArg Fin.val heq),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j hj ↦ by
          rcases Finset.mem_erase.mp hj with ⟨hne, hfilt⟩
          have hj_ne : j.1 ≠ n - 1 := fun heq ↦ hne (Fin.ext heq)
          exact ⟨⟨j.1, by have := j.2; omega⟩, by simp [(Finset.mem_filter.mp hfilt).2], rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hhoriz]; exact hk_eq

lemma dropLastZeroCol_def {s n : ℕ} (T : Table s n) (hsn : s + 1 < n)
    (hzero : ∀ i : Fin s, T.alpha i ⟨n - 1, by omega⟩ = 0) :
    (T.dropLastZeroCol hsn hzero).entry = Matrix.of fun r j ↦ T.entry r ⟨j.1, by omega⟩ := by rfl

@[simp, grind =] lemma dropLastZeroCol_entry {s n : ℕ} (T : Table s n) (hsn : s + 1 < n)
    (hzero : ∀ i : Fin s, T.alpha i ⟨n - 1, by omega⟩ = 0) (r : Fin (s + 1)) (j : Fin (n - 1)) :
    (T.dropLastZeroCol hsn hzero).entry r j = T.entry r ⟨j.1, by omega⟩ := by rfl

@[simp, grind =] theorem dropLastZeroCol_firstDiag {s n : ℕ} (T : Table s n) (hsn : s + 1 < n)
    (hzero : ∀ i : Fin s, T.alpha i ⟨n - 1, by omega⟩ = 0) :
    (T.dropLastZeroCol hsn hzero).firstDiag = T.firstDiag := by
  simp only [firstDiag_def, dropLastZeroCol_entry]

private lemma embDomain_dropLastZeroCol_genExp {s n : ℕ} {σ : Type*} (T : Table s n)
    (hsn : s + 1 < n) (hzero : ∀ i : Fin s, T.alpha i ⟨n - 1, by omega⟩ = 0)
    (vars : Fin n ↪ σ) (r : Fin (s + 1)) (j : Fin (n - 1)) :
    ((T.dropLastZeroCol hsn hzero).genExp r j).embDomain
        ((Fin.castLEEmb (by omega : n - 1 ≤ n)).trans vars) =
      (T.genExp r ⟨j.1, by omega⟩).embDomain vars := by
  rw [Finsupp.embDomain_trans_apply]
  refine congrArg (Finsupp.embDomain vars) (Finsupp.ext fun t ↦ ?_)
  by_cases ht : t.1 < n - 1
  · let t' : Fin (n - 1) := ⟨t.1, ht⟩
    rw [← (Fin.ext rfl : Fin.castLEEmb (by omega : n - 1 ≤ n) t' = t), Finsupp.embDomain_apply_self]
    simp only [genExp_apply, dropLastZeroCol_entry, t', Fin.ext_iff]; rfl
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨u, hu⟩; exact ht (hu ▸ u.2)),
      T.genExp_apply_of_not_lt_of_ne r ⟨j.1, by omega⟩ t (by have := r.2; omega)
        (fun heq ↦ ht ((congrArg Fin.val heq) ▸ j.2))]

/-- Splitting off the last unconstrained zero column decomposes `T.labeledIdeal K vars` as the
join of `(T.dropLastZeroCol hsn hzero).labeledIdeal` and the `(0, 1)`-singleton ideal on column
`n - 1`. -/
theorem dropLastZeroCol_labeledIdeal_sup_singleton {s n : ℕ} {σ : Type*} (T : Table s n)
    (hsn : s + 1 < n) (hzero : ∀ i : Fin s, T.alpha i ⟨n - 1, by omega⟩ = 0)
    (K : Type*) [CommSemiring K] (vars : Fin n ↪ σ) :
    (T.dropLastZeroCol hsn hzero).labeledIdeal K
        ((Fin.castLEEmb (by omega : n - 1 ≤ n)).trans vars) ⊔
      (LabeledTable.singleton (vars ⟨n - 1, by omega⟩) (T.entry 0 ⟨n - 1, by omega⟩)).ideal K =
      T.labeledIdeal K vars := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hsing : (LabeledTable.singleton (vars last) (T.entry 0 last)).ideal K =
      Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : K)) ''
        {Finsupp.single (vars last) (T.entry 0 last)}) := by
    rw [LabeledTable.singleton_ideal, Set.image_singleton, X_pow_eq_monomial]
  rw [labeledIdeal_eq_span_monomial, labeledIdeal_eq_span_monomial, hsing, ← Ideal.span_union,
    ← Set.image_union]
  refine le_antisymm (span_monomial_le_of_forall_exists_le ?_)
    (span_monomial_le_of_forall_exists_le ?_)
  · rintro _ (⟨p', _, rfl⟩ | hsingle)
    · refine ⟨_, ⟨⟨(p'.1.1, ⟨p'.1.2.1, by omega⟩), p'.2⟩, Set.mem_univ _, rfl⟩, ?_⟩
      dsimp only; rw [T.embDomain_dropLastZeroCol_genExp hsn hzero vars]
    · rw [Set.mem_singleton_iff] at hsingle; subst hsingle
      refine ⟨_, ⟨⟨(0, last), Nat.zero_le _⟩, Set.mem_univ _, rfl⟩, ?_⟩
      dsimp only; rw [T.genExp_zero last, Finsupp.embDomain_single]
  · rintro _ ⟨⟨⟨r, j⟩, hrj⟩, _, rfl⟩
    by_cases hj : j.1 < n - 1
    · refine ⟨_, Or.inl ⟨⟨(r, ⟨j.1, hj⟩), hrj⟩, Set.mem_univ _, rfl⟩, ?_⟩
      dsimp only; rw [T.embDomain_dropLastZeroCol_genExp hsn hzero vars]
    · obtain rfl : j = last := Fin.ext (by dsimp [last]; have := j.2; omega)
      refine ⟨Finsupp.single (vars last) (T.entry 0 last), Or.inr (Set.mem_singleton _), ?_⟩
      dsimp only; rw [Finsupp.single_le_iff, Finsupp.embDomain_apply_self, T.genExp_apply_self,
        Finset.sum_eq_zero fun u _ ↦ by rw [← T.alpha_apply u last]; exact hzero u, Nat.sub_zero]

theorem dropLastZeroCol_isProper {s n : ℕ} (T : Table s n) (hsn : s + 1 < n)
    (hzero : ∀ i : Fin s, T.alpha i ⟨n - 1, by omega⟩ = 0) (hT : T.IsProper) :
    (T.dropLastZeroCol hsn hzero).IsProper := by
  let varsInit : Fin (n - 1) ↪ Fin n := Fin.castLEEmb (by omega : n - 1 ≤ n)
  rw [isProper_iff_labeledIdeal_ne_top ℕ _ varsInit]; intro htop
  have hsup := T.dropLastZeroCol_labeledIdeal_sup_singleton hsn hzero ℕ (.refl (Fin n))
  change (T.dropLastZeroCol hsn hzero).labeledIdeal ℕ varsInit ⊔ _ = _ at hsup
  rw [htop, top_sup_eq, T.labeledIdeal_refl ℕ] at hsup
  exact ((T.isProper_iff_ideal_ne_top ℕ).mp hT) hsup.symm

theorem dropLastZeroCol_socleDeg_add {s n : ℕ} {σ : Type*} (T : Table s n) (hsn : s + 1 < n)
    (hzero : ∀ i : Fin s, T.alpha i ⟨n - 1, by omega⟩ = 0) (hT : T.IsProper) (vars : Fin n ↪ σ) :
    (T.dropLastZeroCol hsn hzero).socleDeg +
      (LabeledTable.singleton (vars ⟨n - 1, by omega⟩)
        (T.entry 0 ⟨n - 1, by omega⟩)).socleDeg = T.socleDeg := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hguard := (T.dropLastZeroCol_isProper hsn hzero hT).firstDiag_add_le_sum_topEntry
  have hlast_pos : 0 < T.entry 0 last := hT.topEntry_pos last
  have hsum_top : (∑ j : Fin n, T.entry 0 j) =
      (∑ j : Fin (n - 1), (T.dropLastZeroCol hsn hzero).entry 0 j) + T.entry 0 last := by
    rw [(Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ T.entry 0 j)
      (Finset.mem_univ last)).symm, add_comm (T.entry 0 last)]
    exact congrArg (· + T.entry 0 last) (Finset.sum_bij (fun j _ ↦ (⟨j.1, by omega⟩ : Fin n))
      (fun j _ ↦ Finset.mem_erase.mpr ⟨fun heq ↦ j.2.ne (congrArg Fin.val heq), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j hj ↦ by
        have hne : j.1 ≠ n - 1 := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
        exact ⟨⟨j.1, by have := j.2; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [LabeledTable.singleton_socleDeg, socleDeg_def, socleDeg_def, hsum_top,
    ← T.dropLastZeroCol_firstDiag hsn hzero]
  change ((∑ j : Fin (n - 1), (T.dropLastZeroCol hsn hzero).entry 0 j) -
    (T.dropLastZeroCol hsn hzero).firstDiag - (n - 1)) + (T.entry 0 last - 1) =
    ((∑ j : Fin (n - 1), (T.dropLastZeroCol hsn hzero).entry 0 j) + T.entry 0 last) -
    (T.dropLastZeroCol hsn hzero).firstDiag - n; omega

/-! ### 4. Rule 3: Removing a singularity in an unconstrained column -/

private def removeLastColSingularityEntry {s n : ℕ} (T : Table s n) (_hs : 0 < s)
    (r : Fin (s - 1 + 1)) (j : Fin n) : ℕ :=
  if s = 1 then if j.1 = 0 then T.entry 0 j - T.firstDiag else T.entry 0 j
  else if r.1 = s - 1 ∧ j.1 = s - 1 then
    T.entry ⟨s - 1, by omega⟩ j + T.diagAlpha ⟨s - 1, by omega⟩
  else T.entry ⟨r.1, by omega⟩ j

private lemma removeLastColSingularityEntry_of_ne_one_of_not {s n : ℕ} (T : Table s n)
    (hs : 0 < s) (hs1 : s ≠ 1) {r : Fin (s - 1 + 1)} {j : Fin n}
    (hne : ¬ (r.1 = s - 1 ∧ j.1 = s - 1)) :
    removeLastColSingularityEntry T hs r j = T.entry ⟨r.1, by omega⟩ j := by
  unfold removeLastColSingularityEntry; rw [ite_eq_right hs1, ite_eq_right hne]

private lemma sum_removeLastColSingularityEntry_lt {s n : ℕ} (T : Table s n) (hs : 0 < s)
    (hs1 : 1 < s) (r : Fin (s - 1 + 1)) (j : Fin n) :
    (∑ u : Fin (s - 1) with u.1 < r.1, removeLastColSingularityEntry T hs u.succ j) =
      if r.1 = s - 1 ∧ j.1 = s - 1 then ∑ u : Fin s, T.entry u.succ j
      else ∑ u : Fin s with u.1 < r.1, T.entry u.succ j := by
  have hs_ne : s ≠ 1 := by omega
  split_ifs with h
  · rcases h with ⟨hr, hj⟩
    rw [show Finset.univ.filter (fun u : Fin (s - 1) ↦ u.1 < r.1) = Finset.univ by ext u; simp [hr]]
    let u₀ : Fin (s - 1) := ⟨s - 2, by omega⟩
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun u : Fin (s - 1) ↦ removeLastColSingularityEntry T hs u.succ j)
      (Finset.mem_univ u₀)).symm
    have hu₀ : removeLastColSingularityEntry T hs u₀.succ j =
        T.entry ⟨s - 1, by omega⟩ j + T.entry ⟨s, Nat.lt_succ_self s⟩ j := by
      unfold removeLastColSingularityEntry
      rw [ite_eq_right hs_ne, ite_eq_left ⟨by dsimp [u₀]; omega, hj⟩, diagAlpha_apply,
        show (⟨s - 1, by omega⟩ : Fin n) = j from Fin.ext hj.symm]
      congr 2; exact Fin.ext (by dsimp; omega)
    have herase : Finset.univ.erase u₀ =
        Finset.univ.filter (fun u : Fin (s - 1) ↦ u.1 < s - 2) := by
      ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
        ne_eq, Fin.ext_iff, u₀]; have := u.2; omega
    have hrem : (∑ u ∈ Finset.univ.filter (fun u : Fin (s - 1) ↦ u.1 < s - 2),
        removeLastColSingularityEntry T hs u.succ j) =
        ∑ u : Fin s with u.1 < s - 2, T.entry u.succ j := by
      rw [show (∑ u ∈ Finset.univ.filter (fun u : Fin (s - 1) ↦ u.1 < s - 2),
          removeLastColSingularityEntry T hs u.succ j) =
          ∑ u : Fin (s - 1) with u.1 < s - 2, T.entry ⟨u.1 + 1, by omega⟩ j from
        Finset.sum_congr rfl fun u hu ↦ by
          have := (Finset.mem_filter.mp hu).2
          exact removeLastColSingularityEntry_of_ne_one_of_not T hs hs_ne (by dsimp; omega)]
      exact sum_fin_lt_castLE_eq (by omega) (by omega) (fun u : Fin s ↦ T.entry u.succ j)
    let v₁ : Fin s := ⟨s - 2, by omega⟩; let v₂ : Fin s := ⟨s - 1, by omega⟩
    have hv₂ := (Finset.add_sum_erase Finset.univ (fun u : Fin s ↦ T.entry u.succ j)
      (Finset.mem_univ v₂)).symm
    have herase₂ : Finset.univ.erase v₂ = Finset.univ.filter (fun u : Fin s ↦ u.1 < s - 1) := by
      ext u; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
        ne_eq, Fin.ext_iff, v₂]; have := u.2; omega
    have hv₁ := (Finset.add_sum_erase (Finset.univ.filter fun u : Fin s ↦ u.1 < s - 1)
      (fun u : Fin s ↦ T.entry u.succ j) (by simp [v₁]; omega : v₁ ∈ _)).symm
    have herase₁ : (Finset.univ.filter fun u : Fin s ↦ u.1 < s - 1).erase v₁ =
        Finset.univ.filter (fun u : Fin s ↦ u.1 < s - 2) := by
      ext u; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        ne_eq, Fin.ext_iff, v₁]; omega
    rw [hsplit, herase, hu₀, hrem, hv₂, herase₂, hv₁, herase₁,
      show v₁.succ = ⟨s - 1, by omega⟩ from Fin.ext (by dsimp [v₁]; omega),
      show v₂.succ = ⟨s, Nat.lt_succ_self s⟩ from Fin.ext (by dsimp [v₂]; omega)]; omega
  · rw [show (∑ u : Fin (s - 1) with u.1 < r.1, removeLastColSingularityEntry T hs u.succ j) =
        ∑ u : Fin (s - 1) with u.1 < r.1, T.entry ⟨u.1 + 1, by omega⟩ j from
      Finset.sum_congr rfl fun u hu ↦ by
        have hlt : u.1 < r.1 := (Finset.mem_filter.mp hu).2
        exact removeLastColSingularityEntry_of_ne_one_of_not T hs hs_ne fun ⟨hu_eq, hj_eq⟩ ↦
          h ⟨by have := r.2; dsimp at hu_eq; omega, hj_eq⟩]
    exact sum_fin_lt_castLE_eq (by omega) (Nat.le_of_lt_succ r.2) (fun u : Fin s ↦ T.entry u.succ j)

/-- Removing a singularity in the last unconstrained column `n - 1`: for `s = 1`, subtracts
`α_{1, 1}` from `d_1` and removes the sole color row; for `s > 1`, adds `α_{s, s}` to
`α_{s - 1, s}` and removes the last color row `s`. -/
def removeLastColSingularity {s n : ℕ} (T : Table s n) (hs : 0 < s)
    (_hsing : (∑ i : Fin s, T.alpha i ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩) =
      T.entry 0 ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩) : Table (s - 1) n where
  lt_cols := by have := T.lt_cols; omega
  entry := Matrix.of (removeLastColSingularityEntry T hs)
  entry_eq_zero_of_gt u j hj := by
    have hs_ne : s ≠ 1 := by have := u.2; omega
    dsimp; rw [removeLastColSingularityEntry_of_ne_one_of_not T hs hs_ne
      (by have := u.2; dsimp; omega)]
    exact T.entry_eq_zero_of_gt ⟨u.1, by omega⟩ j hj
  col_sum_le j := by
    dsimp; by_cases hs1 : s = 1
    · rw [show (Finset.univ : Finset (Fin (s - 1))) = ∅ by ext u; exfalso; have := u.2; omega,
        Finset.sum_empty]; exact Nat.zero_le _
    · let r_top : Fin (s - 1 + 1) := ⟨s - 1, Nat.lt_succ_self (s - 1)⟩
      rw [show (∑ u : Fin (s - 1), removeLastColSingularityEntry T hs u.succ j) =
          ∑ u : Fin (s - 1) with u.1 < r_top.1, removeLastColSingularityEntry T hs u.succ j by
          congr 1; ext u; simp [r_top],
        sum_removeLastColSingularityEntry_lt T hs (by omega) r_top j,
        removeLastColSingularityEntry_of_ne_one_of_not T hs hs1 (by dsimp; omega)]
      split_ifs
      · exact T.col_sum_le j
      · exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans (T.col_sum_le j)
  color_sum_eq k := by
    dsimp; have hs_gt : 1 < s := by have := k.2; omega
    have hs1 : s ≠ 1 := by omega
    let ck : Fin n := ⟨k.1, k.2.trans (by have := T.lt_cols; omega)⟩
    have hvert := sum_removeLastColSingularityEntry_lt T hs hs_gt ⟨k.1, Nat.lt_succ_of_lt k.2⟩ ck
    rw [ite_eq_right (by have := k.2; omega : ¬ (k.1 = s - 1 ∧ ck.1 = s - 1))] at hvert
    change (∑ i : Fin (s - 1) with i.1 < k.1, removeLastColSingularityEntry T hs i.succ ck) =
      ∑ u : Fin s with u.1 < k.1, T.entry u.succ ck at hvert
    change removeLastColSingularityEntry T hs 0 ck = _
    rw [removeLastColSingularityEntry_of_ne_one_of_not T hs hs1 (r := 0) (j := ck)
      (by dsimp; omega), hvert]
    change T.entry 0 ck = _
    have hk_eq := T.color_sum_eq ⟨k.1, by omega⟩; dsimp at hk_eq
    change T.entry 0 ck = (∑ u : Fin s with u.1 < k.1, T.entry u.succ ck) +
      (∑ j : Fin n with k.1 < j.1, T.entry ⟨k.1 + 1, by omega⟩ j) + _ at hk_eq
    by_cases hk_lt : k.1 + 1 < s - 1
    · rw [dite_eq_left hk_lt]; rw [dite_eq_left (by omega : k.1 + 1 < s)] at hk_eq
      rw [show (∑ j : Fin n with k.1 < j.1, removeLastColSingularityEntry T hs k.succ j) =
          ∑ j : Fin n with k.1 < j.1, T.entry ⟨k.1 + 1, by omega⟩ j from
        Finset.sum_congr rfl fun j _ ↦
          removeLastColSingularityEntry_of_ne_one_of_not T hs hs1 (by dsimp; omega),
        removeLastColSingularityEntry_of_ne_one_of_not T hs hs1
          (r := ⟨k.1 + 2, Nat.succ_lt_succ hk_lt⟩)
          (j := ⟨k.1 + 1, by have := T.lt_cols; omega⟩) (by dsimp; omega)]
      exact hk_eq
    · have hk_val : k.1 = s - 2 := by have := k.2; omega
      have hks : k.1 + 1 < s := by omega
      rw [dite_eq_right hk_lt, add_zero]; rw [dite_eq_left hks] at hk_eq
      let c_diag : Fin n := ⟨s - 1, by have := T.lt_cols; omega⟩
      have hc_mem : c_diag ∈ Finset.univ.filter fun j : Fin n ↦ k.1 < j.1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, c_diag]; omega
      have hsplit := (Finset.add_sum_erase (Finset.univ.filter fun j : Fin n ↦ k.1 < j.1)
        (fun j ↦ removeLastColSingularityEntry T hs k.succ j) hc_mem).symm
      have hc_val : removeLastColSingularityEntry T hs k.succ c_diag =
          T.entry ⟨k.1 + 1, by omega⟩ c_diag + T.diagAlpha ⟨s - 1, by omega⟩ := by
        unfold removeLastColSingularityEntry
        rw [ite_eq_right hs1, ite_eq_left ⟨by dsimp; omega, rfl⟩]; congr 2; ext; dsimp; omega
      have hrem : (∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ k.1 < j.1).erase c_diag,
          removeLastColSingularityEntry T hs k.succ j) =
          ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ k.1 < j.1).erase c_diag,
            T.entry ⟨k.1 + 1, by omega⟩ j :=
        Finset.sum_congr rfl fun j hj ↦
          removeLastColSingularityEntry_of_ne_one_of_not T hs hs1 fun h ↦
            (Finset.mem_erase.mp hj).1 (Fin.ext h.2)
      have hsplit_T := (Finset.add_sum_erase (Finset.univ.filter fun j : Fin n ↦ k.1 < j.1)
        (fun j ↦ T.entry ⟨k.1 + 1, by omega⟩ j) hc_mem).symm
      have hdiag_eq : T.diagAlpha ⟨s - 1, by omega⟩ =
          T.entry ⟨k.1 + 2, Nat.succ_lt_succ hks⟩ ⟨k.1 + 1, hks.trans T.lt_cols⟩ := by
        rw [diagAlpha_apply,
          show (⟨s - 1, by omega⟩ : Fin s).succ = ⟨k.1 + 2, Nat.succ_lt_succ hks⟩ from
            Fin.ext (by dsimp; omega),
          show (⟨s - 1, by have := T.lt_cols; omega⟩ : Fin n) = ⟨k.1 + 1, hks.trans T.lt_cols⟩ from
            Fin.ext (by dsimp; omega)]
      rw [hsplit, hc_val, hrem, hdiag_eq]; rw [hsplit_T] at hk_eq; omega

lemma removeLastColSingularity_def {s n : ℕ} (T : Table s n) (hs : 0 < s)
    (hsing : (∑ i : Fin s, T.alpha i ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩) =
      T.entry 0 ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩)
    (r : Fin (s - 1 + 1)) (j : Fin n) :
    (T.removeLastColSingularity hs hsing).entry r j =
      if s = 1 then if j.1 = 0 then T.entry 0 j - T.firstDiag else T.entry 0 j
      else if r.1 = s - 1 ∧ j.1 = s - 1 then
        T.entry ⟨s - 1, by omega⟩ j + T.diagAlpha ⟨s - 1, by omega⟩
      else T.entry ⟨r.1, by omega⟩ j := by rfl

@[simp, grind =] theorem removeLastColSingularity_socleDeg {s n : ℕ} (T : Table s n) (hs : 0 < s)
    (hsing : (∑ i : Fin s, T.alpha i ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩) =
      T.entry 0 ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩) :
    (T.removeLastColSingularity hs hsing).socleDeg = T.socleDeg := by
  let T' := T.removeLastColSingularity hs hsing; change T'.socleDeg = T.socleDeg
  by_cases hs1 : s = 1
  · subst hs1; let c₀ : Fin n := ⟨0, T.cols_pos⟩
    have hfT' : T'.firstDiag = 0 := T'.firstDiag_zero
    have hle : T.firstDiag ≤ T.entry 0 c₀ := T.firstDiag_le_topEntry_zero Nat.zero_lt_one
    have hsplit' := (Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ T'.entry 0 j)
      (Finset.mem_univ c₀)).symm
    have hsplit := (Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ T.entry 0 j)
      (Finset.mem_univ c₀)).symm
    have hc₀ : T'.entry 0 c₀ = T.entry 0 c₀ - T.firstDiag := by
      simp [T', removeLastColSingularity_def, c₀]
    have hrem : (∑ j ∈ Finset.univ.erase c₀, T'.entry 0 j) =
        ∑ j ∈ Finset.univ.erase c₀, T.entry 0 j := Finset.sum_congr rfl fun j hj ↦ by
      simp [T', removeLastColSingularity_def,
        show j.1 ≠ 0 from fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)]
    rw [socleDeg_def, socleDeg_def, hfT', hsplit', hc₀, hrem, hsplit]; omega
  · have hf : T'.firstDiag = T.firstDiag := by
      rw [T'.firstDiag_of_pos (by omega), T.firstDiag_of_pos hs]
      exact removeLastColSingularityEntry_of_ne_one_of_not T hs hs1 (by dsimp; omega)
    rw [socleDeg_def, socleDeg_def,
      show (∑ j : Fin n, T'.entry 0 j) = ∑ j : Fin n, T.entry 0 j from Finset.sum_congr rfl
        fun j _ ↦ removeLastColSingularityEntry_of_ne_one_of_not T hs hs1 (by dsimp; omega), hf]

/-- Removing a singularity in the last unconstrained column preserves `K(T)`. -/
@[simp, grind =] theorem removeLastColSingularity_ideal {s n : ℕ} (T : Table s n) (hs : 0 < s)
    (hsing : (∑ i : Fin s, T.alpha i ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩) =
      T.entry 0 ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩) (K : Type*) [CommSemiring K] :
    (T.removeLastColSingularity hs hsing).ideal K = T.ideal K := by
  let T' := T.removeLastColSingularity hs hsing; change T'.ideal K = T.ideal K
  let last : Fin n := ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩
  have hsing_entry : (∑ u : Fin s, T.entry u.succ last) = T.entry 0 last := by
    simpa [alpha_apply] using hsing
  by_cases hs1 : s = 1
  · subst hs1; let c₀ : Fin n := ⟨0, T.cols_pos⟩
    have hlast_ge : (1 : Fin 2).1 ≤ last.1 := by change 1 ≤ n - 1; have := T.lt_cols; omega
    have hsum_c₀ : (∑ u : Fin 1 with u.1 ≤ 0, T.entry u.succ c₀) = T.entry 1 c₀ := by simp
    have hc₀_entry : T'.entry 0 c₀ = T.entry 0 c₀ - T.entry 1 c₀ := by
      rw [T.removeLastColSingularity_def, T.firstDiag_of_pos Nat.zero_lt_one]; simp [c₀]
    have hgen_c₀ : T'.genExp 0 c₀ = T.genExp 1 last := by
      ext t; rw [T'.genExp_zero c₀, Finsupp.single_apply]
      by_cases htc₀ : t = c₀
      · subst htc₀; rw [ite_eq_left rfl, hc₀_entry, T.genExp_apply_of_lt 1 last c₀ (by simp [c₀])]
        change _ = T.entry 0 c₀ - ∑ u : Fin 1 with u.1 ≤ 0, T.entry u.succ c₀; rw [hsum_c₀]
      · rw [ite_eq_right (Ne.symm htc₀)]
        have ht_nlt : ¬ t.1 < (1 : Fin 2).1 := fun hlt ↦ htc₀ (Fin.ext (by dsimp [c₀]; omega))
        by_cases htl : t = last
        · subst htl; rw [T.genExp_apply_self 1 last,
            show (∑ u : Fin 1 with u.1 < (1 : Fin 2).1, T.entry u.succ last) =
              ∑ u : Fin 1, T.entry u.succ last by simp, hsing_entry, Nat.sub_self]
        · rw [T.genExp_apply_of_not_lt_of_ne 1 last t ht_nlt htl]
    refine ideal_eq_of_genExp_dominance T' T (fun p' ↦ ?_) (fun p ↦ ?_) K
    · rcases p' with ⟨⟨r', j⟩, _⟩; obtain rfl : r' = 0 := Fin.eq_zero r'
      by_cases hjc₀ : j = c₀
      · subst hjc₀; exact ⟨⟨(1, last), hlast_ge⟩, hgen_c₀.symm.le⟩
      · refine ⟨⟨(0, j), Nat.zero_le _⟩, ?_⟩
        have hj0 : j.1 ≠ 0 := fun heq ↦ hjc₀ (Fin.ext heq)
        have hentry : T'.entry 0 j = T.entry 0 j := by
          simp [T', removeLastColSingularity_def, hj0]
        dsimp only; rw [T'.genExp_zero, T.genExp_zero, hentry]
    · rcases p with ⟨⟨r, j⟩, _⟩; rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨u, rfl⟩
      · by_cases hjc₀ : j = c₀
        · subst hjc₀; refine ⟨⟨(0, c₀), Nat.zero_le _⟩, ?_⟩
          dsimp only; rw [T'.genExp_zero, T.genExp_zero]
          exact Finsupp.single_mono (by simp [T', removeLastColSingularity_def, c₀])
        · refine ⟨⟨(0, j), Nat.zero_le _⟩, ?_⟩
          have hj0 : j.1 ≠ 0 := fun heq ↦ hjc₀ (Fin.ext heq)
          have hentry : T'.entry 0 j = T.entry 0 j := by
            simp [T', removeLastColSingularity_def, hj0]
          dsimp only; rw [T'.genExp_zero, T.genExp_zero, hentry]
      · obtain rfl : u = 0 := Fin.eq_zero u
        refine ⟨⟨(0, c₀), Nat.zero_le _⟩, ?_⟩
        dsimp only; rw [T'.genExp_zero, Finsupp.single_le_iff, hc₀_entry,
          T.genExp_apply_of_lt (Fin.succ 0) j c₀ (by simp [c₀])]
        change _ ≤ T.entry 0 c₀ - ∑ v : Fin 1 with v.1 ≤ 0, T.entry v.succ c₀; rw [hsum_c₀]
  · have hs_gt : 1 < s := by omega
    let r_top : Fin (s - 1 + 1) := ⟨s - 1, Nat.lt_succ_self (s - 1)⟩
    let j_diag : Fin n := ⟨s - 1, (Nat.sub_lt hs Nat.zero_lt_one).trans T.lt_cols⟩
    let r_full : Fin (s + 1) := ⟨s, Nat.lt_succ_self s⟩
    have htop_entry : ∀ t : Fin n, T'.entry 0 t = T.entry 0 t := fun t ↦
      removeLastColSingularityEntry_of_ne_one_of_not T hs hs1 (by dsimp; omega)
    have hgen_other : ∀ (r' : Fin (s - 1 + 1)) (j : Fin n),
        r'.1 ≤ j.1 → ¬ (r'.1 = s - 1 ∧ j.1 = s - 1) →
        T'.genExp r' j = T.genExp ⟨r'.1, by omega⟩ j := fun r' j _ hnot ↦ by
      ext t; rw [T'.genExp_apply, T.genExp_apply]
      change (if t.1 < r'.1 ∨ t = j then
          T'.entry 0 t -
            ∑ u : Fin (s - 1) with u.1 < r'.1, removeLastColSingularityEntry T hs u.succ t
        else 0) = if t.1 < r'.1 ∨ t = j then T.entry 0 t - ∑ u : Fin s with u.1 < r'.1,
          T.entry u.succ t else 0
      split_ifs with ht
      · rw [htop_entry t, sum_removeLastColSingularityEntry_lt T hs hs_gt r' t,
          ite_eq_right (by rintro ⟨hr'_eq, ht_eq⟩; rcases ht with _ | rfl <;>
            [omega; exact hnot ⟨hr'_eq, ht_eq⟩])]
      · rfl
    have hgen_diag : T'.genExp r_top j_diag = T.genExp r_full last := by
      ext t; by_cases ht_lt : t.1 < s - 1
      · rw [T'.genExp_apply, ite_eq_left (Or.inl ht_lt), htop_entry t]
        change T.entry 0 t -
          (∑ u : Fin (s - 1) with u.1 < r_top.1, removeLastColSingularityEntry T hs u.succ t) = _
        rw [sum_removeLastColSingularityEntry_lt T hs hs_gt r_top t,
          ite_eq_right (by dsimp [r_top]; omega : ¬ (r_top.1 = s - 1 ∧ t.1 = s - 1)),
          T.genExp_apply_of_lt r_full last t (by dsimp [r_full]; omega),
          ← T.sum_entry_lt_eq_sum_le_of_lt ⟨s - 1, by omega⟩ t ht_lt]
      · by_cases htd : t = j_diag
        · subst htd; rw [T'.genExp_apply_self, htop_entry j_diag,
            T.genExp_apply_of_lt r_full last j_diag (by dsimp [j_diag, r_full]; omega)]
          change T.entry 0 j_diag - (∑ u : Fin (s - 1) with u.1 < r_top.1,
            removeLastColSingularityEntry T hs u.succ j_diag) =
            T.entry 0 j_diag - ∑ u : Fin s with u.1 ≤ j_diag.1, T.entry u.succ j_diag
          rw [sum_removeLastColSingularityEntry_lt T hs hs_gt r_top j_diag, ite_eq_left ⟨rfl, rfl⟩]
          congr 1; symm; congr 1; ext u; simp [j_diag]; omega
        · rw [T'.genExp_apply_of_not_lt_of_ne r_top j_diag t ht_lt htd]
          by_cases htl : t = last
          · subst htl; rw [T.genExp_apply_self r_full last,
              show (∑ u : Fin s with u.1 < r_full.1, T.entry u.succ last) =
                ∑ u : Fin s, T.entry u.succ last by congr 1; ext u; simp [r_full],
              hsing_entry, Nat.sub_self]
          · have ht_ne : t.1 ≠ s - 1 := fun h ↦ htd (Fin.ext h)
            rw [T.genExp_apply_of_not_lt_of_ne r_full last t (by change ¬ t.1 < s; omega) htl]
    refine ideal_eq_of_genExp_dominance T' T (fun p' ↦ ?_) (fun p ↦ ?_) K
    · rcases p' with ⟨⟨r', j⟩, hr'j⟩
      by_cases hcase : r'.1 = s - 1 ∧ j.1 = s - 1
      · obtain rfl : r' = r_top := Fin.ext hcase.1; obtain rfl : j = j_diag := Fin.ext hcase.2
        exact ⟨⟨(r_full, last), by change s ≤ n - 1; have := T.lt_cols; omega⟩, hgen_diag.symm.le⟩
      · exact ⟨⟨(⟨r'.1, by omega⟩, j), hr'j⟩, (hgen_other r' j hr'j hcase).symm.le⟩
    · rcases p with ⟨⟨r, j⟩, hrj⟩
      by_cases hr_lt : r.1 < s
      · let r' : Fin (s - 1 + 1) := ⟨r.1, by omega⟩
        by_cases hcase : r'.1 = s - 1 ∧ j.1 = s - 1
        · refine ⟨⟨(r_top, j_diag), le_rfl⟩, fun t ↦ ?_⟩
          dsimp only; rw [show j = j_diag from Fin.ext hcase.2]
          by_cases ht_lt : t.1 < s - 1
          · rw [hgen_diag, T.genExp_apply_of_lt r_full last t (by dsimp [r_full]; omega),
              T.genExp_apply_of_lt r j_diag t (by dsimp [r'] at hcase; omega)]
          · by_cases htd : t = j_diag
            · subst htd; rw [hgen_diag, T.genExp_apply_of_lt r_full last j_diag
                (by dsimp [j_diag, r_full]; omega), T.genExp_apply_self r j_diag]
              have hle_sum : (∑ u : Fin s with u.1 < r.1, T.entry u.succ j_diag) ≤
                  ∑ u : Fin s with u.1 ≤ j_diag.1, T.entry u.succ j_diag :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ by
                  have hlt := (Finset.mem_filter.mp hu).2
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_univ u, by dsimp [r', j_diag] at hcase ⊢; omega⟩)
                  (fun _ _ _ ↦ Nat.zero_le _)
              omega
            · rw [T'.genExp_apply_of_not_lt_of_ne r_top j_diag t ht_lt htd]; exact Nat.zero_le _
        · refine ⟨⟨(r', j), hrj⟩, ?_⟩
          have h := hgen_other r' j hrj hcase
          rw [show (⟨r'.1, by omega⟩ : Fin (s + 1)) = r from Fin.ext rfl] at h; exact h.le
      · obtain rfl : r = r_full := Fin.ext (by have := r.2; dsimp [r_full]; omega)
        refine ⟨⟨(r_top, j_diag), le_rfl⟩, fun t ↦ ?_⟩; dsimp only; rw [hgen_diag]
        by_cases ht_lt : t.1 < s
        · rw [T.genExp_apply_of_lt r_full last t ht_lt, T.genExp_apply_of_lt r_full j t ht_lt]
        · by_cases htl : t = last
          · subst htl; rw [T.genExp_apply_self r_full last,
              show (∑ u : Fin s with u.1 < r_full.1, T.entry u.succ last) =
                ∑ u : Fin s, T.entry u.succ last by congr 1; ext u; simp [r_full],
              hsing_entry, Nat.sub_self]; exact Nat.zero_le _
          · rw [T.genExp_apply_of_not_lt_of_ne r_full last t ht_lt htl]; exact Nat.zero_le _

@[simp, grind =] theorem removeLastColSingularity_labeledIdeal {s n : ℕ} {σ : Type*}
    (T : Table s n) (hs : 0 < s)
    (hsing : (∑ i : Fin s, T.alpha i ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩) =
      T.entry 0 ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩)
    (K : Type*) [CommSemiring K] (vars : Fin n ↪ σ) :
    (T.removeLastColSingularity hs hsing).labeledIdeal K vars = T.labeledIdeal K vars := by
  rw [labeledIdeal_def, labeledIdeal_def, T.removeLastColSingularity_ideal hs hsing K]

@[simp, grind =] theorem removeLastColSingularity_isProper_iff {s n : ℕ} (T : Table s n)
    (hs : 0 < s)
    (hsing : (∑ i : Fin s, T.alpha i ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩) =
      T.entry 0 ⟨n - 1, Nat.sub_lt T.cols_pos Nat.zero_lt_one⟩) :
    (T.removeLastColSingularity hs hsing).IsProper ↔ T.IsProper := by
  rw [isProper_iff_ideal_ne_top ℕ, isProper_iff_ideal_ne_top ℕ,
    T.removeLastColSingularity_ideal hs hsing ℕ]

end Table

end Papers.arxiv_2109_11417

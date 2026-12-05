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

public import Papers.arxiv_2109_11417.Defs

/-!
# Normal-Form Tables and Minimal Monomial Generators

Normal-form definitions on single, labeled, and generalised tables, exact support formulas for
table generators, and the minimal-generator characterization (`\label{minimalgens}`) in
`MvPolynomial σ K` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.11417».Table.IsNormalForm`,
  `Papers.«arxiv-2109.11417».LabeledTable.IsNormalForm`,
  `Papers.«arxiv-2109.11417».GenTable.IsNormalForm`: normal-form predicates on single, labeled, and
  generalised tables.
- `Papers.«arxiv-2109.11417».Table.IsNormalForm.support_genExp`: exact variable support
  `{t | t.1 < r.1} ∪ {j}` of every generating exponent on a normal-form table (`\label{rmksupp}`).
- `Papers.«arxiv-2109.11417».Table.IsNormalForm.genAlpha_ne_zero_iff_mem_minimalMonomialExponents`,
  `Papers.«arxiv-2109.11417».Table.IsNormalForm.genAlpha_ne_zero_iff_mem_minimalMonomialFinset`:
  equivalence between `α_{r, j} ≠ 0` and minimal-generator membership in `K(T)`
  (`\label{minimalgens}`).

## Source correspondence

Formalizes `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`)
under standard Lean axioms:
- §2.2 (`\label{sec:new_results}`): normal-form definitions on single and generalised tables,
  `\label{rmksupp}` (`Table.IsNormalForm.support_genExp`), and `\label{minimalgens}`
  (`Table.IsNormalForm.genAlpha_ne_zero_iff_mem_minimalMonomialExponents`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_11417

open MvPolynomial

namespace Table
variable {s n : ℕ}

/-- Normal-form predicate on `T : Table s n`: properness plus, for `0 < s`, nonzero diagonals,
no unconstrained almost-zero columns, and strict column-sum bounds `∑ i, α_{i, j} < d_j`. -/
def IsNormalForm (T : Table s n) : Prop :=
  T.IsProper ∧ (0 < s → (∀ i : Fin s, T.diagAlpha i ≠ 0) ∧
    (∀ j : Fin n, s ≤ j.1 → ∃ i : Fin s, T.alpha i j ≠ 0) ∧
    (∀ j : Fin n, (∑ i : Fin s, T.alpha i j) < T.entry 0 j))

lemma isNormalForm_def (T : Table s n) : T.IsNormalForm = (T.IsProper ∧ (0 < s →
    (∀ i : Fin s, T.diagAlpha i ≠ 0) ∧ (∀ j : Fin n, s ≤ j.1 → ∃ i : Fin s, T.alpha i j ≠ 0) ∧
    (∀ j : Fin n, (∑ i : Fin s, T.alpha i j) < T.entry 0 j))) := by rfl

@[grind =] lemma isNormalForm_iff {T : Table s n} : T.IsNormalForm ↔ T.IsProper ∧ (0 < s →
    (∀ i : Fin s, T.diagAlpha i ≠ 0) ∧ (∀ j : Fin n, s ≤ j.1 → ∃ i : Fin s, T.alpha i j ≠ 0) ∧
    (∀ j : Fin n, (∑ i : Fin s, T.alpha i j) < T.entry 0 j)) := by rfl

/-- Every normal-form table is proper. -/
theorem IsNormalForm.isProper {T : Table s n} (hT : T.IsNormalForm) : T.IsProper := hT.1

/-- A `(0, n)`-table is in normal form if and only if all top-row entries are positive. -/
@[simp, grind =] theorem isNormalForm_zero_iff (T : Table 0 n) :
    T.IsNormalForm ↔ ∀ j : Fin n, 0 < T.entry 0 j := by simp [isNormalForm_iff, isProper_zero_iff]

@[grind =] theorem zeroColors_isNormalForm_iff {n : ℕ} (hn : 0 < n) (d : Fin n → ℕ) :
    (Table.zeroColors hn d).IsNormalForm ↔ ∀ j : Fin n, 0 < d j := by
  rw [isNormalForm_zero_iff]; simp

@[grind =] theorem singleton_isNormalForm_iff (d : ℕ) :
    (Table.singleton d).IsNormalForm ↔ 0 < d := by
  rw [singleton_def, zeroColors_isNormalForm_iff]; simp

/-- Strict column-sum bounds `∑ i, α_{i, j} < d_j` imply properness of `T`. -/
theorem isProper_of_sum_alpha_lt (T : Table s n)
    (hlt : ∀ j : Fin n, (∑ i : Fin s, T.alpha i j) < T.entry 0 j) : T.IsProper := by
  rw [isProper_iff]
  intro p hzero; have hj := DFunLike.congr_fun hzero p.1.2
  rw [genExp_apply_self, Finsupp.zero_apply] at hj
  have hsum_le : (∑ u : Fin s with u.1 < p.1.1.1, T.entry u.succ p.1.2) ≤
      ∑ i : Fin s, T.alpha i p.1.2 := by
    simpa [alpha_apply] using
      (Finset.sum_le_univ_sum_of_nonneg fun u : Fin s ↦ Nat.zero_le (T.entry u.succ p.1.2))
  have hcol := hlt p.1.2; omega

/-- For `0 < s`, `T.IsNormalForm` is equivalent to the three positivity and strict-bound conditions
(which automatically imply properness). -/
theorem isNormalForm_iff_of_pos {T : Table s n} (hs : 0 < s) :
    T.IsNormalForm ↔ (∀ i : Fin s, T.diagAlpha i ≠ 0) ∧
      (∀ j : Fin n, s ≤ j.1 → ∃ i : Fin s, T.alpha i j ≠ 0) ∧
      (∀ j : Fin n, (∑ i : Fin s, T.alpha i j) < T.entry 0 j) := by
  rw [isNormalForm_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h hs, fun ⟨h1, h2, h3⟩ ↦
    ⟨T.isProper_of_sum_alpha_lt h3, fun _ ↦ ⟨h1, h2, h3⟩⟩⟩

private lemma perm_fix_of_apply_lt_nf {π : Equiv.Perm (Fin n)}
    (hfix : ∀ i : Fin n, i.1 < s → π i = i) {j : Fin n} (hj : (π j).1 < s) : π j = j :=
  π.injective (hfix (π j) hj)

/-- Permuting unconstrained columns preserves normal form. -/
@[simp, grind =] theorem permuteCols_isNormalForm_iff (T : Table s n) (π : Equiv.Perm (Fin n))
    (hfix : ∀ i : Fin n, i.1 < s → π i = i) :
    (T.permuteCols π hfix).IsNormalForm ↔ T.IsNormalForm := by
  simp only [isNormalForm_iff, permuteCols_isProper_iff]
  refine and_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hdiag : (∀ i : Fin s, (T.permuteCols π hfix).diagAlpha i ≠ 0) ↔
      (∀ i : Fin s, T.diagAlpha i ≠ 0) :=
    forall_congr' fun i ↦ by simp [diagAlpha_apply, hfix ⟨i.1, i.2.trans T.lt_cols⟩ i.2]
  have hunconstr : (∀ j : Fin n, s ≤ j.1 → ∃ i : Fin s, (T.permuteCols π hfix).alpha i j ≠ 0) ↔
      (∀ j : Fin n, s ≤ j.1 → ∃ i : Fin s, T.alpha i j ≠ 0) :=
    ⟨fun h j hj ↦ by
      have hle : s ≤ (π.symm j).1 := by
        by_contra hlt; push Not at hlt
        have heq := hfix (π.symm j) hlt; rw [π.apply_symm_apply] at heq; omega
      simpa [alpha_apply] using h (π.symm j) hle,
    fun h j hj ↦ by
      have hle : s ≤ (π j).1 := by
        by_contra hlt; push Not at hlt; have heq := perm_fix_of_apply_lt_nf hfix hlt; omega
      simpa [alpha_apply] using h (π j) hle⟩
  have hsum : (∀ j : Fin n, (∑ i : Fin s, (T.permuteCols π hfix).alpha i j) <
      (T.permuteCols π hfix).entry 0 j) ↔ (∀ j : Fin n, (∑ i : Fin s, T.alpha i j) < T.entry 0 j) :=
    ⟨fun h j ↦ by simpa [alpha_apply] using h (π.symm j),
      fun h j ↦ by simpa [alpha_apply] using h (π j)⟩
  rw [hdiag, hunconstr, hsum]

/-- On any normal-form table `T`, every partial column sum is strictly bounded by `d_t`. -/
theorem IsNormalForm.sum_lt_topEntry {T : Table s n} (hT : T.IsNormalForm) (r : Fin (s + 1))
    (t : Fin n) : (∑ u : Fin s with u.1 < r.1, T.entry u.succ t) < T.entry 0 t := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hr0 : r = 0 := Fin.eq_zero r; subst hr0; simpa using hT.isProper.topEntry_pos t
  · have hle : (∑ u : Fin s with u.1 < r.1, T.entry u.succ t) ≤ ∑ i : Fin s, T.alpha i t := by
      simpa [alpha_apply] using
        (Finset.sum_le_univ_sum_of_nonneg fun u : Fin s ↦ Nat.zero_le (T.entry u.succ t))
    exact hle.trans_lt (((isNormalForm_iff.mp hT).2 hs).2.2 t)

/-- On a normal-form table `T`, the support of `T.genExp r j` is exactly
`Finset.univ.filter (fun t ↦ t.1 < r.1) ∪ {j}`. -/
theorem IsNormalForm.support_genExp {T : Table s n} (hT : T.IsNormalForm)
    (r : Fin (s + 1)) (j : Fin n) :
    (T.genExp r j).support = Finset.univ.filter (fun t : Fin n ↦ t.1 < r.1) ∪ {j} := by
  ext t; rw [Finsupp.mem_support_iff, genExp_apply, Finset.mem_union, Finset.mem_filter,
    Finset.mem_singleton]
  have hlt := hT.sum_lt_topEntry r t; split_ifs with h
  · exact ⟨fun _ ↦ h.imp (fun ht ↦ ⟨Finset.mem_univ t, ht⟩) id, fun _ ↦ by omega⟩
  · exact ⟨fun h0 ↦ False.elim (h0 rfl), fun hp ↦ False.elim (h (hp.imp (·.2) id))⟩

/-- On a normal-form table `T`, for `r.1 ≤ j.1`, `(T.genExp r j).support.card = r.1 + 1`. -/
theorem IsNormalForm.card_support_genExp {T : Table s n} (hT : T.IsNormalForm)
    (r : Fin (s + 1)) (j : Fin n) (hrj : r.1 ≤ j.1) :
    (T.genExp r j).support.card = r.1 + 1 := by
  rw [hT.support_genExp r j, Finset.card_union_of_disjoint (by simp [Nat.not_lt.mpr hrj]),
    Finset.card_singleton]
  let e : {t : Fin n // t.1 < r.1} ≃ Fin r.1 :=
    ⟨fun t ↦ ⟨t.1.1, t.2⟩, fun k ↦ ⟨⟨k.1, k.2.trans (r.2.trans_le T.lt_cols)⟩, k.2⟩,
      fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
  have hcoe : Fintype.card ↥(Finset.univ.filter fun t : Fin n ↦ t.1 < r.1) =
      Fintype.card {t : Fin n // t.1 < r.1} :=
    Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ by simp)
  have hcard : Fintype.card {t : Fin n // t.1 < r.1} = r.1 :=
    (Fintype.card_congr e).trans (Fintype.card_fin r.1)
  rw [(Fintype.card_coe _).symm.trans (hcoe.trans hcard)]

/-- On a normal-form table `T`, distinct generating indices have distinct supports. -/
theorem IsNormalForm.support_genExp_injective {T : Table s n} (hT : T.IsNormalForm) :
    Function.Injective fun p : TableGenIdx s n ↦ (T.genExp p.1.1 p.1.2).support := by
  rintro ⟨⟨r₁, j₁⟩, hrj₁⟩ ⟨⟨r₂, j₂⟩, hrj₂⟩ hsupp; dsimp only at hsupp
  have hcard := congrArg Finset.card hsupp
  rw [hT.card_support_genExp r₁ j₁ hrj₁, hT.card_support_genExp r₂ j₂ hrj₂] at hcard
  have hr : r₁ = r₂ := Fin.ext (Nat.succ_injective hcard); subst hr
  have hj₁ : j₁ ∈ (T.genExp r₁ j₂).support := by rw [← hsupp, hT.support_genExp r₁ j₁]; simp
  rw [hT.support_genExp r₁ j₂, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hj₁
  exact hj₁.elim (fun h ↦ False.elim ((Nat.not_lt.mpr hrj₁) h.2)) fun h ↦ by subst h; rfl

/-- On a normal-form table `T`, distinct generating indices yield distinct exponent tuples. -/
theorem IsNormalForm.genExp_injective {T : Table s n} (hT : T.IsNormalForm) :
    Function.Injective fun p : TableGenIdx s n ↦ T.genExp p.1.1 p.1.2 :=
  fun _ _ h ↦ hT.support_genExp_injective (congrArg Finsupp.support h)

/-- For `0 < s` in normal form, row `s` has a nonzero entry in some unconstrained column `s ≤ j.1`.
-/
theorem IsNormalForm.exists_last_row_ne_zero {T : Table s n} (hT : T.IsNormalForm) (hs : 0 < s) :
    ∃ j : Fin n, s ≤ j.1 ∧ T.entry ⟨s, Nat.lt_succ_self s⟩ j ≠ 0 := by
  by_contra! hall; let klast : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
  have hcol := T.color_sum_eq klast
  have hsum2 : (∑ j : Fin n with klast.1 < j.1, T.entry klast.succ j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      rw [show klast.succ = ⟨s, Nat.lt_succ_self s⟩ by ext; dsimp [klast]; omega]
      exact hall j (by dsimp [klast] at hj'; omega)
  have hcond : (if h : klast.1 + 1 < s then
      T.entry ⟨klast.1 + 2, Nat.succ_lt_succ h⟩ ⟨klast.1 + 1, h.trans T.lt_cols⟩ else 0) = 0 := by
    split_ifs with h
    · dsimp [klast] at h; omega
    · rfl
  rw [hsum2, add_zero, hcond, add_zero] at hcol
  have hsplit : (∑ i : Fin s, T.entry i.succ ⟨klast.1, klast.2.trans T.lt_cols⟩) = T.diagAlpha klast
      + ∑ i ∈ Finset.univ.erase klast, T.entry i.succ ⟨klast.1, klast.2.trans T.lt_cols⟩ := by
    rw [diagAlpha_apply]; exact (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ klast)).symm
  have hsub : (Finset.univ.filter fun i : Fin s ↦ i.1 < klast.1) ⊆ Finset.univ.erase klast :=
    fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [Fin.ext_iff, hi.ne]
  have hsum_le : (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < klast.1),
        T.entry i.succ ⟨klast.1, klast.2.trans T.lt_cols⟩) ≤
      ∑ i ∈ Finset.univ.erase klast, T.entry i.succ ⟨klast.1, klast.2.trans T.lt_cols⟩ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
  have hcol_le := T.col_sum_le ⟨klast.1, klast.2.trans T.lt_cols⟩
  exact ((isNormalForm_iff.mp hT).2 hs).1 klast (by omega : T.diagAlpha klast = 0)

private lemma sum_entry_lt_succ_erase_eq {T : Table s n} (j : Fin n) {a b : ℕ}
    (hba : b < a) (has : a ≤ s) :
    (∑ u : Fin s with u.1 < b, T.entry u.succ j) + T.entry ⟨a, Nat.lt_succ_of_le has⟩ j ≤
      ∑ u : Fin s with u.1 < a, T.entry u.succ j := by
  let i : Fin s := ⟨a - 1, by omega⟩
  have hmem : i ∈ Finset.univ.filter fun u : Fin s ↦ u.1 < a := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.sub_lt (by omega) Nat.zero_lt_one
  have hsplit := Finset.add_sum_erase (Finset.univ.filter fun u : Fin s ↦ u.1 < a)
    (fun u ↦ T.entry u.succ j) hmem
  have hsub : (Finset.univ.filter fun u : Fin s ↦ u.1 < b) ⊆
      (Finset.univ.filter fun u : Fin s ↦ u.1 < a).erase i :=
    Finset.subset_erase.mpr ⟨fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega, by simp [i]; omega⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ ↦ Nat.zero_le _ : ∀ u ∈ (Finset.univ.filter fun u : Fin s ↦ u.1 < a).erase i,
      _ → 0 ≤ T.entry u.succ j)
  rw [show i.succ = ⟨a, Nat.lt_succ_of_le has⟩ by ext; dsimp [i]; omega] at hsplit; omega

private lemma minimalMonomialExponents_fwd {K : Type*} [CommSemiring K] [Nontrivial K]
    {T : Table s n} (hT : T.IsNormalForm) {r : Fin (s + 1)} {j : Fin n} (hrj : r.1 ≤ j.1)
    (hne : T.entry r j ≠ 0) : T.genExp r j ∈ minimalMonomialExponents (T.ideal K) := by
  rw [mem_minimalMonomialExponents_iff]
  refine ⟨(T.mem_monomialUpperSet_ideal_iff).mpr ⟨⟨(r, j), hrj⟩, le_rfl⟩, fun β hβ hβle ↦ ?_⟩
  obtain ⟨⟨⟨r', j'⟩, hr'j'⟩, hle⟩ := (T.mem_monomialUpperSet_ideal_iff).mp hβ
  have hle_exp := hle.trans hβle
  have hsupp_sub := hT.support_genExp r' j' ▸ hT.support_genExp r j ▸ Finsupp.support_mono hle_exp
  by_cases heq : (r', j') = (r, j)
  · rcases heq with ⟨rfl, rfl⟩; exact hle
  · have hj'_mem : j' ∈ Finset.univ.filter (fun t : Fin n ↦ t.1 < r.1) ∪ {j} :=
      hsupp_sub (by simp)
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hj'_mem
    rcases hj'_mem with ⟨_, hj'lt⟩ | rfl
    · have hcomp := hle_exp j'
      rw [T.genExp_apply_self, T.genExp_apply_of_lt r j j' hj'lt] at hcomp
      have hj's : j'.1 < s := hj'lt.trans_le (Nat.le_of_lt_succ r.2)
      let q : Fin s := ⟨j'.1, hj's⟩
      have hdiag_pos :=
        Nat.pos_of_ne_zero (((isNormalForm_iff.mp hT).2 ((Nat.zero_le j'.1).trans_lt hj's)).1 q)
      have hsub : (Finset.univ.filter fun u : Fin s ↦ u.1 < r'.1) ⊆
          (Finset.univ.filter fun u : Fin s ↦ u.1 ≤ j'.1).erase q :=
        Finset.subset_erase.mpr ⟨fun u hu ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact Nat.le_of_lt ((hu : u.1 < r'.1).trans_le (hr'j' : r'.1 ≤ j'.1)),
          by simp [q, Nat.not_lt.mpr hr'j']⟩
      have hsplit := Finset.add_sum_erase (Finset.univ.filter fun u : Fin s ↦ u.1 ≤ j'.1)
        (fun u ↦ T.entry u.succ j')
        (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact le_rfl :
          q ∈ Finset.univ.filter fun u : Fin s ↦ u.1 ≤ j'.1)
      have hle_rem := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ ↦ Nat.zero_le _ : ∀ u ∈ (Finset.univ.filter fun u : Fin s ↦ u.1 ≤ j'.1).erase q,
          _ → 0 ≤ T.entry u.succ j')
      have hsplit_eq : (∑ u : Fin s with u.1 ≤ j'.1, T.entry u.succ j') = T.diagAlpha q +
          ∑ u ∈ (Finset.univ.filter (fun u : Fin s ↦ u.1 ≤ j'.1)).erase q, T.entry u.succ j' := by
        rw [diagAlpha_apply, show (⟨q.1, q.2.trans T.lt_cols⟩ : Fin n) = j' from Fin.ext rfl]
        exact hsplit.symm
      have htop_ge : ∑ u : Fin s with u.1 ≤ j'.1, T.entry u.succ j' < T.entry 0 j' := by
        have h1 : (∑ u : Fin s with u.1 ≤ j'.1, T.entry u.succ j') ≤ ∑ i : Fin s, T.alpha i j' := by
          simpa [alpha_apply] using
            (Finset.sum_le_univ_sum_of_nonneg fun u : Fin s ↦ Nat.zero_le (T.entry u.succ j'))
        exact h1.trans_lt (((isNormalForm_iff.mp hT).2 ((Nat.zero_le j'.1).trans_lt hj's)).2.2 j')
      have hsum_lt : (∑ u : Fin s with u.1 < r'.1, T.entry u.succ j') <
          ∑ u : Fin s with u.1 ≤ j'.1, T.entry u.succ j' := by rw [hsplit_eq]; omega
      have hlt_lhs : T.entry 0 j' - ∑ u : Fin s with u.1 ≤ j'.1, T.entry u.succ j' <
          T.entry 0 j' - ∑ u : Fin s with u.1 < r'.1, T.entry u.succ j' := by omega
      exact absurd hcomp (not_le_of_gt hlt_lhs)
    · have hr'lt : r'.1 < r.1 := by
        by_contra hr'ge; push Not at hr'ge
        rcases Nat.eq_or_lt_of_le hr'ge with hr'eq | hr'gt
        · exact heq (Prod.ext (Fin.ext hr'eq.symm) rfl)
        · have hr_lt_n := (Nat.lt_of_lt_of_le hr'gt (Nat.le_of_lt_succ r'.2)).trans T.lt_cols
          have hr'_in := hsupp_sub (by simp [hr'gt] : (⟨r.1, hr_lt_n⟩ : Fin n) ∈
            Finset.univ.filter (fun t : Fin n ↦ t.1 < r'.1) ∪ {j'})
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hr'_in
          rcases hr'_in with ⟨_, hcontra⟩ | heqj
          · exact (Nat.lt_irrefl r.1) hcontra
          · have hval : r.1 = j'.1 := congrArg Fin.val heqj; have hr'j'' : r'.1 ≤ j'.1 := hr'j'
            omega
      have hcomp := hle_exp j'; rw [T.genExp_apply_self, T.genExp_apply_self] at hcomp
      have hle_sum := sum_entry_lt_succ_erase_eq (T := T) j' hr'lt (Nat.le_of_lt_succ r.2)
      have hlt_top := (hT.sum_lt_topEntry r j').le
      have hle_sum' : (∑ u : Fin s with u.1 < r'.1, T.entry u.succ j') + T.entry r j' ≤
          ∑ u : Fin s with u.1 < r.1, T.entry u.succ j' := hle_sum
      have hlt_rhs : T.entry 0 j' - ∑ u : Fin s with u.1 < r.1, T.entry u.succ j' <
          T.entry 0 j' - ∑ u : Fin s with u.1 < r'.1, T.entry u.succ j' := by omega
      exact absurd hcomp (not_le_of_gt hlt_rhs)

private lemma minimalMonomialExponents_bwd {K : Type*} [CommSemiring K] [Nontrivial K]
    {T : Table s n} (hT : T.IsNormalForm) {r : Fin (s + 1)} {j : Fin n} (hrj : r.1 ≤ j.1)
    (hmin : T.genExp r j ∈ minimalMonomialExponents (T.ideal K)) : T.entry r j ≠ 0 := by
  intro h0; rcases Nat.eq_or_lt_of_le (Nat.zero_le r.1) with hr0 | hrpos
  · have hr' : r = 0 := Fin.ext hr0.symm; subst hr'; exact (hT.isProper.topEntry_pos j).ne' h0
  · let rprev : Fin (s + 1) := ⟨r.1 - 1, by omega⟩
    have hrprev_le : rprev.1 ≤ j.1 := by dsimp [rprev]; omega
    have hle_exp : T.genExp rprev j ≤ T.genExp r j := fun t ↦ by
      by_cases ht : t.1 < rprev.1
      · rw [T.genExp_apply_of_lt rprev j t ht,
          T.genExp_apply_of_lt r j t (ht.trans (by dsimp [rprev]; omega))]
      · by_cases htj : t = j
        · subst htj; rw [T.genExp_apply_self, T.genExp_apply_self]
          let i : Fin s := ⟨r.1 - 1, by omega⟩
          have hmem_i : i ∈ Finset.univ.filter fun u : Fin s ↦ u.1 < r.1 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Nat.sub_lt hrpos Nat.zero_lt_one
          have hsplit := Finset.add_sum_erase (Finset.univ.filter fun u : Fin s ↦ u.1 < r.1)
            (fun u ↦ T.entry u.succ t) hmem_i
          have herase : (Finset.univ.filter fun u : Fin s ↦ u.1 < r.1).erase i =
              Finset.univ.filter fun u : Fin s ↦ u.1 < rprev.1 := by
            ext u; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨hne, hu⟩ ↦ by
                have hne' : u.1 ≠ r.1 - 1 := fun heq ↦ hne (Fin.ext heq)
                change u.1 < r.1 - 1; omega,
              fun hu ↦ ⟨fun heq ↦ by have := congrArg Fin.val heq; dsimp [i] at this; omega,
                by change u.1 < r.1 - 1 at hu; omega⟩⟩
          have hisucc : i.succ = r := by ext; dsimp [i]; omega
          rw [herase, hisucc, h0, zero_add] at hsplit; rw [hsplit]
        · rw [T.genExp_apply_of_not_lt_of_ne rprev j t ht htj]; exact Nat.zero_le _
    have heq := hmin.eq_of_le
      ((T.mem_monomialUpperSet_ideal_iff).mpr ⟨⟨(rprev, j), hrprev_le⟩, le_rfl⟩) hle_exp
    have hne : (⟨(rprev, j), hrprev_le⟩ : TableGenIdx s n) ≠ ⟨(r, j), hrj⟩ := fun h ↦ by
      have := congrArg (fun p : TableGenIdx s n ↦ p.1.1.1) h; dsimp [rprev] at this; omega
    exact hne (hT.genExp_injective heq)

/-- Over `[CommSemiring K] [Nontrivial K]`, for a normal-form table `T : Table s n` and generating
index `p : TableGenIdx s n`, `T.genAlpha p ≠ 0` holds if and only if `T.genExp p.1.1 p.1.2` belongs
to `minimalMonomialExponents (T.ideal K)`. -/
theorem IsNormalForm.genAlpha_ne_zero_iff_mem_minimalMonomialExponents {K : Type*}
    [CommSemiring K] [Nontrivial K] {T : Table s n} (hT : T.IsNormalForm) (p : TableGenIdx s n) :
    T.genAlpha p ≠ 0 ↔ T.genExp p.1.1 p.1.2 ∈ minimalMonomialExponents (T.ideal K) := by
  rw [genAlpha_apply]
  exact ⟨minimalMonomialExponents_fwd hT p.2, minimalMonomialExponents_bwd hT p.2⟩

/-- Minimal-generator characterization lifted along `vars : Fin n ↪ σ`. -/
theorem IsNormalForm.genAlpha_ne_zero_iff_mem_minimalMonomialExponents_labeledIdeal {K : Type*}
    [CommSemiring K] [Nontrivial K] {σ : Type*} {T : Table s n} (hT : T.IsNormalForm)
    (vars : Fin n ↪ σ) (p : TableGenIdx s n) :
    T.genAlpha p ≠ 0 ↔
      (T.genExp p.1.1 p.1.2).embDomain vars ∈ minimalMonomialExponents (T.labeledIdeal K vars) := by
  have hemb_le (α β : Fin n →₀ ℕ) : α.embDomain vars ≤ β.embDomain vars ↔ α ≤ β :=
    ⟨fun h t ↦ by simpa using h (vars t), fun h v ↦ by
      by_cases hv : v ∈ Set.range vars
      · obtain ⟨t, rfl⟩ := hv; simpa using h t
      · simp [Finsupp.embDomain_of_notMem_range _ _ _ hv]⟩
  rw [hT.genAlpha_ne_zero_iff_mem_minimalMonomialExponents (K := K) p,
    mem_minimalMonomialExponents_iff, mem_minimalMonomialExponents_iff]
  exact ⟨fun hmin ↦ ⟨(T.mem_monomialUpperSet_labeledIdeal_iff vars).mpr ⟨p, le_rfl⟩,
      fun β hβ hβle ↦ let ⟨q, hqβ⟩ := (T.mem_monomialUpperSet_labeledIdeal_iff vars).mp hβ
        ((hemb_le _ _).mpr (hmin.le_of_le ((T.mem_monomialUpperSet_ideal_iff).mpr ⟨q, le_rfl⟩)
          ((hemb_le _ _).mp (hqβ.trans hβle)))).trans hqβ⟩,
    fun hmin ↦ ⟨(T.mem_monomialUpperSet_ideal_iff).mpr ⟨p, le_rfl⟩,
      fun β hβ hβle ↦ let ⟨q, hqβ⟩ := (T.mem_monomialUpperSet_ideal_iff).mp hβ
        ((hemb_le _ _).mp (hmin.le_of_le ((T.mem_monomialUpperSet_labeledIdeal_iff vars).mpr
          ⟨q, le_rfl⟩) ((hemb_le _ _).mpr (hqβ.trans hβle)))).trans hqβ⟩⟩

/-- Finite-variable minimal-generator characterization lifted along `vars : Fin n ↪ σ`. -/
theorem IsNormalForm.genAlpha_ne_zero_iff_mem_minimalMonomialFinset_labeledIdeal {K : Type*}
    [CommSemiring K] [Nontrivial K] {σ : Type*} [Finite σ] {T : Table s n}
    (hT : T.IsNormalForm) (vars : Fin n ↪ σ) (p : TableGenIdx s n) :
    T.genAlpha p ≠ 0 ↔
      (T.genExp p.1.1 p.1.2).embDomain vars ∈ minimalMonomialFinset (T.labeledIdeal K vars) := by
  rw [mem_minimalMonomialFinset_iff]
  exact hT.genAlpha_ne_zero_iff_mem_minimalMonomialExponents_labeledIdeal vars p

/-- Finite-variable minimal-generator characterization for `T.ideal K`. -/
theorem IsNormalForm.genAlpha_ne_zero_iff_mem_minimalMonomialFinset {K : Type*}
    [CommSemiring K] [Nontrivial K] {T : Table s n} (hT : T.IsNormalForm) (p : TableGenIdx s n) :
    T.genAlpha p ≠ 0 ↔ T.genExp p.1.1 p.1.2 ∈ minimalMonomialFinset (T.ideal K) := by
  rw [mem_minimalMonomialFinset_iff]; exact hT.genAlpha_ne_zero_iff_mem_minimalMonomialExponents p

end Table

namespace LabeledTable
variable {σ : Type*}

/-- A labeled table `L : LabeledTable σ` is in normal form if `L.table.IsNormalForm`. -/
def IsNormalForm (L : LabeledTable σ) : Prop := L.table.IsNormalForm

lemma isNormalForm_def (L : LabeledTable σ) : L.IsNormalForm = L.table.IsNormalForm := by rfl

@[grind =] lemma isNormalForm_iff {L : LabeledTable σ} :
    L.IsNormalForm ↔ L.table.IsNormalForm := by rfl

@[simp, grind =] lemma mk_isNormalForm_iff (s m : ℕ) (T : Table s m) (vars : Fin m ↪ σ) :
    ({ s := s, m := m, table := T, vars := vars } : LabeledTable σ).IsNormalForm ↔
      T.IsNormalForm := by rfl

@[simp, grind =] lemma singleton_isNormalForm_iff (v : σ) (d : ℕ) :
    (LabeledTable.singleton v d).IsNormalForm ↔ 0 < d := by
  rw [singleton_def, mk_isNormalForm_iff, Table.singleton_isNormalForm_iff]

/-- Every normal-form labeled table is proper. -/
theorem IsNormalForm.isProper {L : LabeledTable σ} (hL : L.IsNormalForm) : L.IsProper := by
  rw [isProper_iff]; exact Table.IsNormalForm.isProper hL

/-- Atomizing a labeled table preserves normal form across all resulting components. -/
theorem forall_mem_atomize_isNormalForm_iff (L : LabeledTable σ) :
    (∀ A ∈ L.atomize, A.IsNormalForm) ↔ L.IsNormalForm := by
  by_cases hs : L.s = 0
  · rcases L with ⟨s, m, T, vars⟩; dsimp at hs; subst hs
    rw [atomize_of_eq_zero rfl, mk_isNormalForm_iff, T.isNormalForm_zero_iff]; simp [List.mem_ofFn]
  · simp [atomize_of_ne_zero hs]

/-- Unconstrained column permutations preserve normal form of labeled tables. -/
theorem UnconstrainedPermEquiv.isNormalForm_iff {L₁ L₂ : LabeledTable σ}
    (h : L₁.UnconstrainedPermEquiv L₂) : L₁.IsNormalForm ↔ L₂.IsNormalForm := by
  rcases L₁ with ⟨s₁, m₁, T₁, v₁⟩; rcases L₂ with ⟨s₂, m₂, T₂, v₂⟩
  obtain ⟨hs, hm, π, hfix, hentry, _⟩ := unconstrainedPermEquiv_iff.mp h
  dsimp at hs hm π hfix hentry; subst hs; subst hm
  have hT : T₁ = T₂.permuteCols π hfix := Table.ext (Matrix.ext fun r j ↦ by
    simpa using hentry r j)
  rw [mk_isNormalForm_iff, mk_isNormalForm_iff, hT, T₂.permuteCols_isNormalForm_iff π hfix]

end LabeledTable

namespace GenTable
variable {σ : Type*}

/-- A generalised table `G : GenTable σ` is in normal form if every component is in normal form. -/
def IsNormalForm (G : GenTable σ) : Prop := ∀ L ∈ G.components, L.IsNormalForm

lemma isNormalForm_def (G : GenTable σ) :
    G.IsNormalForm = ∀ L ∈ G.components, L.IsNormalForm := by rfl

@[grind =] lemma isNormalForm_iff {G : GenTable σ} :
    G.IsNormalForm ↔ ∀ L ∈ G.components, L.IsNormalForm := by rfl

@[simp, grind =] theorem ofSingle_isNormalForm_iff {s n : ℕ} (T : Table s n) (vars : Fin n ≃ σ) :
    (GenTable.ofSingle T vars).IsNormalForm ↔ T.IsNormalForm := by simp [isNormalForm_iff]

@[simp, grind =] theorem ofTable_isNormalForm_iff {s n : ℕ} (T : Table s n) :
    (GenTable.ofTable T).IsNormalForm ↔ T.IsNormalForm := by
  rw [ofTable_def, ofSingle_isNormalForm_iff]

/-- Every normal-form generalised table is proper. -/
theorem IsNormalForm.isProper {G : GenTable σ} (hG : G.IsNormalForm) : G.IsProper := by
  rw [isProper_iff]; exact fun L hL ↦ (hG L hL).isProper

@[simp, grind =] theorem ofAtomize_isNormalForm_iff (G : GenTable σ) :
    G.ofAtomize.IsNormalForm ↔ G.IsNormalForm := by
  rw [isNormalForm_iff, isNormalForm_iff, ofAtomize_components, atomize_def]
  simp only [List.mem_flatMap]
  exact ⟨fun h L hL ↦ (L.forall_mem_atomize_isNormalForm_iff).mp fun A hA ↦ h A ⟨L, hL, hA⟩,
    fun h A ⟨L, hL, hA⟩ ↦ (L.forall_mem_atomize_isNormalForm_iff).mpr (h L hL) A hA⟩

private lemma multiset_map_eq_of_rel_nf {α β : Type*} {r : α → α → Prop} {s t : Multiset α}
    (h : Multiset.Rel r s t) (f : α → β) (hf : ∀ a b, r a b → f a = f b) : s.map f = t.map f := by
  induction h with | zero => rfl | cons hab _ ih => simp [hf _ _ hab, ih]

/-- Equivalence of generalised tables preserves normal form. -/
theorem Equiv.isNormalForm_iff {G₁ G₂ : GenTable σ} (h : G₁.Equiv G₂) :
    G₁.IsNormalForm ↔ G₂.IsNormalForm := by
  rw [← G₁.ofAtomize_isNormalForm_iff, ← G₂.ofAtomize_isNormalForm_iff, GenTable.isNormalForm_iff,
    GenTable.isNormalForm_iff, ofAtomize_components, ofAtomize_components]
  have hmap := multiset_map_eq_of_rel_nf (equiv_iff.mp h) LabeledTable.IsNormalForm
    fun a b hab ↦ propext hab.isNormalForm_iff
  have hdir {xs ys : List (LabeledTable σ)}
      (heq : (Multiset.ofList xs).map LabeledTable.IsNormalForm =
        (Multiset.ofList ys).map LabeledTable.IsNormalForm)
      (hp : ∀ L ∈ xs, L.IsNormalForm) : ∀ L ∈ ys, L.IsNormalForm := fun L hL ↦ by
    have hL' := Multiset.mem_map_of_mem LabeledTable.IsNormalForm (Multiset.mem_coe.mpr hL)
    rw [← heq, Multiset.mem_map] at hL'
    obtain ⟨L', hL'mem, heq'⟩ := hL'; exact heq' ▸ hp L' (Multiset.mem_coe.mp hL'mem)
  exact ⟨hdir hmap, hdir hmap.symm⟩

end GenTable

end Papers.arxiv_2109_11417

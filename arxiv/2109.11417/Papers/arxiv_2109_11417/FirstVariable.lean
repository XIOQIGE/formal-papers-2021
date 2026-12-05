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

public import Papers.arxiv_2109_11417.SimplicialComplex
public import Papers.arxiv_2109_11417.Reduction

/-!
# Possible First Variables and Uniqueness of the First Constrained Variable

Possible first variables `F(I)`, minimal pure-power degrees `purePowerDeg`, fixed-order table
uniqueness, and uniqueness of the first constrained variable (`\label{lemma: unique first}`) in
`MvPolynomial σ K` (`arXiv:2109.11417v1`, §2.4) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.11417».possibleFirstVars`,
  `Papers.«arxiv-2109.11417».purePowerDeg`: possible first variables `F(I)` and pure-power
  degrees.
- `Papers.«arxiv-2109.11417».Table.IsNormalForm.eq_of_ideal_eq`: fixed-order uniqueness of
  normal-form `(s, n)`-tables generating the same monomial ideal.
- `Papers.«arxiv-2109.11417».Table.IsNormalForm.possibleFirstVars_row_zero_of_lt`,
  `Papers.«arxiv-2109.11417».Table.IsNormalForm.strictMonoOn_topEntry_possibleFirstVars`,
  `Papers.«arxiv-2109.11417».LabeledTable.IsNormalForm.firstVar_eq_of_ideal_eq`,
  `Papers.«arxiv-2109.11417».IsProperTableIdeal.exists_unique_firstVar_of_connected`:
  uniqueness of the first constrained variable (`\label{lemma: unique first}`).

## Source correspondence

Formalizes `arXiv:2109.11417v1` (`main_arxiv2021-09-22.tex`)
under standard Lean axioms: §2.4 (`\label{sec:uniqueness}`), Definition 2.25 (`possibleFirstVars`),
and Lemma 2.26 (`\label{lemma: unique first}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_11417

open MvPolynomial

/-! ### 1. Possible first variables `F(I)` and pure-power degrees -/

section FirstVarDefs
variable {σ K : Type*} [CommSemiring K]

/-- Set `F(I)` of variables having a constant exponent across all non-pure-power minimal
monomial generators of `I`. -/
def possibleFirstVars (I : Ideal (MvPolynomial σ K)) : Set σ :=
  {v : σ | ∃ c : ℕ, ∀ α ∈ minimalMonomialExponents I, 1 < α.support.card → α v = c}

lemma possibleFirstVars_def (I : Ideal (MvPolynomial σ K)) : possibleFirstVars I =
    {v : σ | ∃ c : ℕ, ∀ α ∈ minimalMonomialExponents I, 1 < α.support.card → α v = c} := by
  rfl

@[simp, grind =] lemma mem_possibleFirstVars_iff {I : Ideal (MvPolynomial σ K)} {v : σ} :
    v ∈ possibleFirstVars I ↔
      ∃ c : ℕ, ∀ α ∈ minimalMonomialExponents I, 1 < α.support.card → α v = c := by rfl

/-- Minimal positive exponent `d > 0` with `(X v)^d ∈ I` (`0` if none exists). -/
noncomputable def purePowerDeg (I : Ideal (MvPolynomial σ K)) (v : σ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ (X v : MvPolynomial σ K) ^ d ∈ I}

lemma purePowerDeg_def (I : Ideal (MvPolynomial σ K)) (v : σ) :
    purePowerDeg I v = sInf {d : ℕ | 0 < d ∧ (X v : MvPolynomial σ K) ^ d ∈ I} := by rfl

theorem purePowerDeg_pos_of_isProperTableIdeal {I : Ideal (MvPolynomial σ K)}
    (hI : IsProperTableIdeal I) (v : σ) : 0 < purePowerDeg I v := by
  obtain ⟨d, hd, hmem⟩ := hI.exists_X_pow_mem v
  rw [purePowerDeg_def]
  exact (Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ (X v : MvPolynomial σ K) ^ d ∈ I}) ⟨d, hd, hmem⟩).1

theorem X_pow_purePowerDeg_mem_of_isProperTableIdeal {I : Ideal (MvPolynomial σ K)}
    (hI : IsProperTableIdeal I) (v : σ) : (X v : MvPolynomial σ K) ^ purePowerDeg I v ∈ I := by
  obtain ⟨d, hd, hmem⟩ := hI.exists_X_pow_mem v
  rw [purePowerDeg_def]
  exact (Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ (X v : MvPolynomial σ K) ^ d ∈ I}) ⟨d, hd, hmem⟩).2

theorem single_purePowerDeg_mem_minimalMonomialExponents [Nontrivial K]
    {I : Ideal (MvPolynomial σ K)} (hI : IsProperTableIdeal I) (v : σ) :
    Finsupp.single v (purePowerDeg I v) ∈ minimalMonomialExponents I := by
  obtain ⟨α, ⟨hα, hsupp⟩, huniq⟩ := hI.exists_unique_minimalMonomialExponents_support_singleton v
  have hαpos : 0 < α v :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsupp ▸ Finset.mem_singleton_self v))
  have hα_single : Finsupp.single v (α v) = α := Finsupp.ext fun u ↦ by
    by_cases hu : u = v
    · subst hu; simp
    · rw [Finsupp.single_eq_of_ne hu]
      exact (Finsupp.notMem_support_iff.mp (hsupp.symm ▸ Finset.notMem_singleton.mpr hu)).symm
  obtain ⟨β, hβmin, hβle⟩ := exists_minimalMonomialExponents_le (mem_monomialUpperSet_iff.mpr
    ((X_pow_eq_monomial (R := K)).symm ▸ X_pow_purePowerDeg_mem_of_isProperTableIdeal hI v))
  have hβsupp : β.support = {v} := by
    obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr (ne_zero_of_mem_minimalMonomialExponents
      (isProperTableIdeal_iff_isTableIdeal_and_ne_top.mp hI).2 hβmin)
    have hsub := (Finsupp.support_mono hβle).trans Finsupp.support_single_subset
    exact Finset.Subset.antisymm hsub
      (Finset.singleton_subset_iff.mpr (Finset.mem_singleton.mp (hsub hw) ▸ hw))
  have h1 : purePowerDeg I v ≤ α v := by
    rw [purePowerDeg_def]
    exact Nat.sInf_le ⟨hαpos, by rw [X_pow_eq_monomial, hα_single]; exact hα.prop⟩
  have h2 : α v ≤ purePowerDeg I v := by
    have hle := (huniq β ⟨hβmin, hβsupp⟩ ▸ hβle) v; rwa [Finsupp.single_eq_same] at hle
  rw [le_antisymm h1 h2, hα_single]; exact hα

theorem purePowerDeg_eq_of_single_mem [Nontrivial K] {I : Ideal (MvPolynomial σ K)}
    (hI : IsProperTableIdeal I) {v : σ} {d : ℕ} (hd : 0 < d)
    (hmem : Finsupp.single v d ∈ minimalMonomialExponents I) : purePowerDeg I v = d := by
  have hs1 : (Finsupp.single v (purePowerDeg I v)).support = {v} := by
    simp [(purePowerDeg_pos_of_isProperTableIdeal hI v).ne']
  have hs2 : (Finsupp.single v d).support = {v} := by simp [hd.ne']
  obtain ⟨_, _, huniq⟩ := hI.exists_unique_minimalMonomialExponents_support_singleton v
  simpa using DFunLike.congr_fun ((huniq _ ⟨single_purePowerDeg_mem_minimalMonomialExponents hI v,
    hs1⟩).trans (huniq _ ⟨hmem, hs2⟩).symm) v

end FirstVarDefs

/-! ### 2. Sum-filter helpers and fixed-order uniqueness -/

section SumHelpers

private lemma sum_fin_succ_filter_lt_succ {s' : ℕ} (k : ℕ) (f : Fin (s' + 1) → ℕ) :
    (∑ u : Fin (s' + 1) with u.1 < k + 1, f u) = f 0 + ∑ i : Fin s' with i.1 < k, f i.succ := by
  rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero,
    ite_eq_left (Nat.zero_lt_succ k)]
  exact congrArg (f 0 + ·) (Finset.sum_congr rfl fun i _ ↦ by
    simp only [Fin.val_succ, Nat.add_lt_add_iff_right])

private lemma sum_filter_lt_one_eq_zero {s : ℕ} (hs : 0 < s) (f : Fin s → ℕ) :
    (∑ u : Fin s with u.1 < 1, f u) = f ⟨0, hs⟩ := by
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [sum_fin_succ_filter_lt_succ 0 f]; simp

private lemma sum_filter_lt_add_entry {s : ℕ} (f : Fin s → ℕ) {b : ℕ} (hb : b < s) :
    (∑ u : Fin s with u.1 < b + 1, f u) = f ⟨b, hb⟩ + ∑ u : Fin s with u.1 < b, f u := by
  rw [← (by ext u; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      ne_eq, Fin.ext_iff]; omega :
    (Finset.univ.filter fun u : Fin s ↦ u.1 < b + 1).erase ⟨b, hb⟩ =
      Finset.univ.filter fun u : Fin s ↦ u.1 < b)]
  exact (Finset.add_sum_erase _ f (by simp)).symm

private lemma sum_filter_lt_le_of_le {s : ℕ} (f : Fin s → ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∑ u : Fin s with u.1 < a, f u) ≤ ∑ u : Fin s with u.1 < b, f u :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.trans_le hab⟩)
    (fun _ _ _ ↦ Nat.zero_le _)

end SumHelpers

namespace Table
section PurePowerAndFixedEq
variable {s n : ℕ} {K : Type*} [CommSemiring K] [Nontrivial K]

theorem IsNormalForm.purePowerDeg_labeledIdeal {σ : Type*} {T : Table s n} (hT : T.IsNormalForm)
    (vars : Fin n ↪ σ) (j : Fin n) :
    purePowerDeg (T.labeledIdeal K vars) (vars j) = T.entry 0 j := by
  rw [purePowerDeg_def]
  refine le_antisymm (Nat.sInf_le ⟨hT.isProper.topEntry_pos j,
    T.X_pow_topEntry_mem_labeledIdeal K vars j⟩) (le_csInf ⟨T.entry 0 j,
    hT.isProper.topEntry_pos j, T.X_pow_topEntry_mem_labeledIdeal K vars j⟩ ?_)
  rintro d ⟨_, hmem⟩
  obtain ⟨⟨⟨r, q⟩, hrq⟩, hle⟩ := (T.mem_monomialUpperSet_labeledIdeal_iff vars).mp
    (mem_monomialUpperSet_iff.mpr ((X_pow_eq_monomial (R := K)).symm ▸ hmem))
  have hsupp : ((T.genExp r q).embDomain vars).support ⊆ (Finsupp.single (vars j) d).support :=
    Finsupp.support_mono hle
  rw [Finsupp.support_embDomain] at hsupp
  have hsupp' := hsupp.trans (Finsupp.support_single_subset :
    (Finsupp.single (vars j) d).support ⊆ {vars j})
  obtain rfl : q = j := vars.injective (Finset.mem_singleton.mp
    (hsupp' (Finset.mem_map_of_mem vars (by rw [hT.support_genExp]; simp))))
  obtain rfl : r = 0 := Fin.ext (by
    by_contra hr_pos; change r.1 ≠ 0 at hr_pos
    have hq0 : (⟨0, T.cols_pos⟩ : Fin n) = q := vars.injective (Finset.mem_singleton.mp (hsupp'
      (Finset.mem_map_of_mem vars (by
        rw [hT.support_genExp]
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hr_pos⟩)))))
    have h0 := congrArg Fin.val hq0; change r.1 ≤ q.1 at hrq; dsimp at h0; omega)
  have hle_j := hle (vars q)
  rwa [Finsupp.embDomain_apply_self, genExp_zero, Finsupp.single_eq_same,
    Finsupp.single_eq_same] at hle_j

theorem IsNormalForm.purePowerDeg_ideal {T : Table s n} (hT : T.IsNormalForm) (j : Fin n) :
    purePowerDeg (T.ideal K) j = T.entry 0 j := by
  simpa [T.labeledIdeal_refl K] using hT.purePowerDeg_labeledIdeal (.refl (Fin n)) j

private lemma IsNormalForm.genAlpha_ne_zero_and_genExp_eq_of_ideal_eq {T₁ T₂ : Table s n}
    (h₁ : T₁.IsNormalForm) (h₂ : T₂.IsNormalForm) (hid : T₁.ideal K = T₂.ideal K)
    (p : TableGenIdx s n) :
    (T₁.genAlpha p ≠ 0 ↔ T₂.genAlpha p ≠ 0) ∧
      (T₁.genAlpha p ≠ 0 → T₁.genExp p.1.1 p.1.2 = T₂.genExp p.1.1 p.1.2) := by
  have hdir (Ta Tb : Table s n) (ha : Ta.IsNormalForm) (hb : Tb.IsNormalForm)
      (hab : Ta.ideal K = Tb.ideal K) (p : TableGenIdx s n) (hpa : Ta.genAlpha p ≠ 0) :
      Tb.genAlpha p ≠ 0 ∧ Ta.genExp p.1.1 p.1.2 = Tb.genExp p.1.1 p.1.2 := by
    obtain ⟨q, hqb, hqeq⟩ := hb.mem_minimalMonomialExponents_ideal_iff.mp
      (hab ▸ (ha.genAlpha_ne_zero_iff_mem_minimalMonomialExponents p).mp hpa)
    have hqp : q = p := hb.support_genExp_injective (by
      have hsup := congrArg Finsupp.support hqeq
      simpa only [ha.support_genExp, hb.support_genExp] using hsup)
    subst hqp; exact ⟨hqb, hqeq.symm⟩
  exact ⟨⟨fun h ↦ (hdir T₁ T₂ h₁ h₂ hid p h).1, fun h ↦ (hdir T₂ T₁ h₂ h₁ hid.symm p h).1⟩,
    fun h ↦ (hdir T₁ T₂ h₁ h₂ hid p h).2⟩

private lemma IsNormalForm.entry_succ_eq_of_lt_of_ideal_eq {T₁ T₂ : Table s n}
    (h₁ : T₁.IsNormalForm) (h₂ : T₂.IsNormalForm) (hid : T₁.ideal K = T₂.ideal K)
    (htop : ∀ j : Fin n, T₁.entry 0 j = T₂.entry 0 j) (k : ℕ) (hk : k < s) :
    ∀ j : Fin n, k < j.1 → T₁.entry ⟨k + 1, Nat.succ_lt_succ hk⟩ j =
      T₂.entry ⟨k + 1, Nat.succ_lt_succ hk⟩ j := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro j hkj; let i : Fin s := ⟨k, hk⟩
    have hp := h₁.genAlpha_ne_zero_and_genExp_eq_of_ideal_eq h₂ hid
      ⟨(i.succ, j), Nat.succ_le_of_lt hkj⟩
    by_cases hzero : T₁.entry i.succ j = 0
    · have h2 := not_not.mp ((mt hp.1.mpr) (by rw [genAlpha_apply]; exact not_not.mpr hzero))
      rw [genAlpha_apply] at h2; exact hzero.trans h2.symm
    · have hexp := congrArg (fun α : Fin n →₀ ℕ ↦ α j)
        (hp.2 (by rw [genAlpha_apply]; exact hzero))
      rw [T₁.genExp_apply_self, T₂.genExp_apply_self, htop j] at hexp
      have hs1 := h₁.sum_lt_topEntry i.succ j; have hs2 := h₂.sum_lt_topEntry i.succ j
      rw [htop j] at hs1
      have hrem : (∑ u : Fin s with u.1 < k, T₁.entry u.succ j) =
          ∑ u : Fin s with u.1 < k, T₂.entry u.succ j :=
        Finset.sum_congr rfl fun u hu ↦
          ih u.1 (Finset.mem_filter.mp hu).2 u.2 j ((Finset.mem_filter.mp hu).2.trans hkj)
      change T₂.entry 0 j - ∑ u : Fin s with u.1 < k + 1, T₁.entry u.succ j =
        T₂.entry 0 j - ∑ u : Fin s with u.1 < k + 1, T₂.entry u.succ j at hexp
      change (∑ u : Fin s with u.1 < k + 1, T₁.entry u.succ j) < T₂.entry 0 j at hs1
      change (∑ u : Fin s with u.1 < k + 1, T₂.entry u.succ j) < T₂.entry 0 j at hs2
      rw [sum_filter_lt_add_entry (fun u ↦ T₁.entry u.succ j) hk, hrem] at hexp hs1
      rw [sum_filter_lt_add_entry (fun u ↦ T₂.entry u.succ j) hk] at hexp hs2
      change T₁.entry (⟨k, hk⟩ : Fin s).succ j = T₂.entry (⟨k, hk⟩ : Fin s).succ j; omega

/-- **Fixed-order uniqueness:** two normal-form `(s, n)`-tables generating the exact same monomial
ideal `T₁.ideal K = T₂.ideal K` over `[CommSemiring K] [Nontrivial K]` are entrywise equal. -/
theorem IsNormalForm.eq_of_ideal_eq {T₁ T₂ : Table s n} (h₁ : T₁.IsNormalForm)
    (h₂ : T₂.IsNormalForm) (hid : T₁.ideal K = T₂.ideal K) : T₁ = T₂ := by
  have htop : ∀ j : Fin n, T₁.entry 0 j = T₂.entry 0 j := fun j ↦ by
    rw [← h₁.purePowerDeg_ideal (K := K), ← h₂.purePowerDeg_ideal (K := K), hid]
  have hgt : ∀ (i : Fin s) (j : Fin n), i.1 < j.1 → T₁.entry i.succ j = T₂.entry i.succ j :=
    fun i j hij ↦ h₁.entry_succ_eq_of_lt_of_ideal_eq h₂ hid htop i.1 i.2 j hij
  have hdiag : ∀ (k : ℕ) (hk : k < s), T₁.diagAlpha ⟨k, hk⟩ = T₂.diagAlpha ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero =>
      intro hs; obtain ⟨j₀, hj₀, hne⟩ := h₁.exists_last_row_ne_zero hs
      have h0 := congrArg (fun α : Fin n →₀ ℕ ↦ α ⟨0, hs.trans T₁.lt_cols⟩)
        ((h₁.genAlpha_ne_zero_and_genExp_eq_of_ideal_eq h₂ hid
          ⟨(⟨s, Nat.lt_succ_self s⟩, j₀), hj₀⟩).2 (by rw [genAlpha_apply]; exact hne))
      rw [T₁.genExp_apply_of_lt _ _ _ hs, T₂.genExp_apply_of_lt _ _ _ hs,
        ← T₁.sum_entry_lt_eq_sum_le_of_lt ⟨1, Nat.succ_lt_succ hs⟩ _ Nat.zero_lt_one,
        ← T₂.sum_entry_lt_eq_sum_le_of_lt ⟨1, Nat.succ_lt_succ hs⟩ _ Nat.zero_lt_one,
        sum_filter_lt_one_eq_zero hs, sum_filter_lt_one_eq_zero hs,
        ← T₁.diagAlpha_apply ⟨0, hs⟩, ← T₂.diagAlpha_apply ⟨0, hs⟩,
        htop ⟨0, hs.trans T₁.lt_cols⟩] at h0
      have hl1 := h₁.sum_lt_topEntry ⟨1, Nat.succ_lt_succ hs⟩ ⟨0, hs.trans T₁.lt_cols⟩
      have hl2 := h₂.sum_lt_topEntry ⟨1, Nat.succ_lt_succ hs⟩ ⟨0, hs.trans T₂.lt_cols⟩
      change (∑ u : Fin s with u.1 < 1, T₁.entry u.succ ⟨0, hs.trans T₁.lt_cols⟩) < _ at hl1
      change (∑ u : Fin s with u.1 < 1, T₂.entry u.succ ⟨0, hs.trans T₂.lt_cols⟩) < _ at hl2
      rw [sum_filter_lt_one_eq_zero hs, ← T₁.diagAlpha_apply ⟨0, hs⟩,
        htop ⟨0, hs.trans T₁.lt_cols⟩] at hl1
      rw [sum_filter_lt_one_eq_zero hs, ← T₂.diagAlpha_apply ⟨0, hs⟩] at hl2
      omega
    | succ k _ =>
      intro hk1; have hk := Nat.lt_of_succ_lt hk1
      have hc1 := T₁.color_sum_eq ⟨k, hk⟩; have hc2 := T₂.color_sum_eq ⟨k, hk⟩
      have hd_eq := htop ⟨k, hk.trans T₁.lt_cols⟩
      have hsum_i : (∑ i : Fin s with i.1 < k, T₁.entry i.succ ⟨k, hk.trans T₁.lt_cols⟩) =
          ∑ i : Fin s with i.1 < k, T₂.entry i.succ ⟨k, hk.trans T₁.lt_cols⟩ :=
        Finset.sum_congr rfl fun i hi ↦ hgt i ⟨k, hk.trans T₁.lt_cols⟩ (Finset.mem_filter.mp hi).2
      have hsum_j : (∑ j : Fin n with k < j.1, T₁.entry (⟨k, hk⟩ : Fin s).succ j) =
          ∑ j : Fin n with k < j.1, T₂.entry (⟨k, hk⟩ : Fin s).succ j :=
        Finset.sum_congr rfl fun j hj ↦ hgt ⟨k, hk⟩ j (Finset.mem_filter.mp hj).2
      rw [dite_eq_left (by exact hk1 : (⟨k, hk⟩ : Fin s).1 + 1 < s)] at hc1 hc2
      rw [diagAlpha_apply, diagAlpha_apply]
      change T₁.entry ⟨k + 2, Nat.succ_lt_succ hk1⟩ ⟨k + 1, hk1.trans T₁.lt_cols⟩ =
        T₂.entry ⟨k + 2, Nat.succ_lt_succ hk1⟩ ⟨k + 1, hk1.trans T₁.lt_cols⟩
      dsimp only at hc1 hc2 hsum_i hsum_j; rw [hc1, hc2, hsum_i, hsum_j] at hd_eq; omega
  refine Table.ext (Matrix.ext fun r j ↦ ?_)
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩
  · exact htop j
  · rcases lt_trichotomy j.1 i.1 with hij | hij | hij
    · rw [T₁.entry_eq_zero_of_gt i j hij, T₂.entry_eq_zero_of_gt i j hij]
    · obtain rfl : j = ⟨i.1, i.2.trans T₁.lt_cols⟩ := Fin.ext hij
      rw [← T₁.diagAlpha_apply i, ← T₂.diagAlpha_apply i]; exact hdiag i.1 i.2
    · exact hgt i j hij

end PurePowerAndFixedEq
end Table

/-! ### 3. Uniqueness of the first constrained variable (Lemma 2.26) -/

section LemmaUniqueFirst
variable {σ K : Type*} [CommSemiring K] [Nontrivial K]

theorem Table.mem_possibleFirstVars_labeledIdeal_iff {s n : ℕ} (T : Table s n)
    (vars : Fin n ↪ σ) (j : Fin n) :
    vars j ∈ possibleFirstVars (T.labeledIdeal K vars) ↔ j ∈ possibleFirstVars (T.ideal K) := by
  simp only [mem_possibleFirstVars_iff, T.minimalMonomialExponents_labeledIdeal_eq vars,
    Set.mem_image]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun α hα hcard ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, fun γ ⟨α, hα, hγ⟩ hcard ↦ ?_⟩⟩
  · simpa using hc (α.embDomain vars) ⟨α, hα, rfl⟩
      (by rwa [Finsupp.support_embDomain, Finset.card_map])
  · subst hγ; rw [Finsupp.support_embDomain, Finset.card_map] at hcard; simpa using hc α hα hcard

namespace Table

theorem IsNormalForm.zero_mem_possibleFirstVars {s n : ℕ} {T : Table s n} (hT : T.IsNormalForm)
    (hs : 0 < s) : ⟨0, hs.trans T.lt_cols⟩ ∈ possibleFirstVars (T.ideal K) := by
  refine ⟨T.entry 0 ⟨0, hs.trans T.lt_cols⟩ - T.diagAlpha ⟨0, hs⟩, fun α hα hcard ↦ ?_⟩
  obtain ⟨⟨⟨r, j⟩, hrj⟩, _, rfl⟩ := hT.mem_minimalMonomialExponents_ideal_iff.mp hα
  rw [hT.card_support_genExp r j hrj] at hcard
  have hrpos : 0 < r.1 := by
    by_contra h0; have hr0 : r = 0 := Fin.ext (by omega)
    subst hr0; change 1 < (0 : Fin (s + 1)).1 + 1 at hcard; simp at hcard
  rw [T.genExp_apply_of_lt r j ⟨0, hs.trans T.lt_cols⟩ hrpos,
    ← T.sum_entry_lt_eq_sum_le_of_lt ⟨1, Nat.succ_lt_succ hs⟩ _ Nat.zero_lt_one,
    sum_filter_lt_one_eq_zero hs, ← T.diagAlpha_apply ⟨0, hs⟩]

private lemma IsNormalForm.genExp_apply_eq_of_mem_possibleFirstVars {s n : ℕ} {T : Table s n}
    (hT : T.IsNormalForm) {v : Fin n} (hv : v ∈ possibleFirstVars (T.ideal K))
    {p₁ p₂ : TableGenIdx s n} (hp₁ : T.genAlpha p₁ ≠ 0) (hp₂ : T.genAlpha p₂ ≠ 0)
    (hr₁ : 0 < p₁.1.1.1) (hr₂ : 0 < p₂.1.1.1) :
    T.genExp p₁.1.1 p₁.1.2 v = T.genExp p₂.1.1 p₂.1.2 v := by
  obtain ⟨c, hc⟩ := mem_possibleFirstVars_iff.mp hv
  exact (hc _ ((hT.genAlpha_ne_zero_iff_mem_minimalMonomialExponents p₁).mp hp₁)
    (by rw [hT.card_support_genExp _ _ p₁.2]; omega)).trans
    (hc _ ((hT.genAlpha_ne_zero_iff_mem_minimalMonomialExponents p₂).mp hp₂)
      (by rw [hT.card_support_genExp _ _ p₂.2]; omega)).symm

private lemma IsNormalForm.possibleFirstVars_of_ge {s n : ℕ} {T : Table s n} (hT : T.IsNormalForm)
    (hs : 0 < s) {v : Fin n} (hv : v ∈ possibleFirstVars (T.ideal K)) (hsv : s ≤ v.1) :
    n = s + 1 ∧ v = ⟨s, T.lt_cols⟩ ∧
      ∀ i : Fin s, i.1 + 1 < s → ∀ j : Fin n, i.1 < j.1 → T.alpha i j = 0 := by
  have hunconstr := ((Table.isNormalForm_iff_of_pos hs).mp hT).2.1
  obtain ⟨i₀, hi₀⟩ := hunconstr v hsv
  have hp₀_ne : T.genAlpha ⟨(i₀.succ, v), Nat.succ_le_of_lt (i₀.2.trans_le hsv)⟩ ≠ 0 := by
    rw [genAlpha_apply, ← alpha_apply]; exact hi₀
  have hv_pos : 0 < T.genExp i₀.succ v v :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((hT.support_genExp _ _).symm ▸ by simp))
  have hcol_eq (p : TableGenIdx s n) (hp : T.genAlpha p ≠ 0) (hr : 0 < p.1.1.1) : p.1.2 = v := by
    have hv_mem : v ∈ (T.genExp p.1.1 p.1.2).support := Finsupp.mem_support_iff.mpr
      (((hT.genExp_apply_eq_of_mem_possibleFirstVars (K := K) hv hp hp₀_ne hr
        (Nat.succ_pos _)) ▸ hv_pos).ne')
    rw [hT.support_genExp, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hv_mem
    exact hv_mem.elim (fun h ↦ False.elim (by have := h.2; have := p.1.1.2; omega)) Eq.symm
  have hq_eq : ∀ q : Fin n, s ≤ q.1 → q = v := fun q hsq ↦
    let ⟨iq, hiq⟩ := hunconstr q hsq
    hcol_eq ⟨(iq.succ, q), Nat.succ_le_of_lt (iq.2.trans_le hsq)⟩
      (by rw [genAlpha_apply, ← alpha_apply]; exact hiq) (Nat.succ_pos _)
  have hv_eq : v = ⟨s, T.lt_cols⟩ := (hq_eq ⟨s, T.lt_cols⟩ le_rfl).symm
  have hn_eq : n = s + 1 := by
    by_contra hne; have hlt : s + 1 < n := by have := T.lt_cols; omega
    have hval := congrArg Fin.val ((hq_eq ⟨s + 1, hlt⟩ (Nat.le_succ s)).trans hv_eq)
    dsimp at hval; omega
  refine ⟨hn_eq, hv_eq, fun i his j hij ↦ by_contra fun hne ↦ ?_⟩
  have hj_eq : j = v := hcol_eq ⟨(i.succ, j), Nat.succ_le_of_lt hij⟩
    (by rw [genAlpha_apply, ← alpha_apply]; exact hne) (Nat.succ_pos _)
  rw [hj_eq] at hne hij
  obtain ⟨jlast, hjlast, hlast_ne⟩ := hT.exists_last_row_ne_zero hs
  have hjlast_eq : jlast = v := hq_eq jlast hjlast
  have heq := hT.genExp_apply_eq_of_mem_possibleFirstVars (K := K) hv
    (p₁ := ⟨(i.succ, v), Nat.succ_le_of_lt hij⟩)
    (p₂ := ⟨(⟨s, Nat.lt_succ_self s⟩, jlast), hjlast⟩)
    (by rw [genAlpha_apply, ← alpha_apply]; exact hne) (by rw [genAlpha_apply]; exact hlast_ne)
    (Nat.succ_pos _) hs
  dsimp only at heq; rw [hjlast_eq, T.genExp_apply_self, T.genExp_apply_self] at heq
  have hsplit := sum_filter_lt_add_entry (fun u ↦ T.entry u.succ v) (Nat.sub_lt hs Nat.zero_lt_one)
  have hle := sum_filter_lt_le_of_le (fun u ↦ T.entry u.succ v) (show i.1 + 1 ≤ s - 1 by omega)
  have hpos : 0 < T.entry (⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : Fin s).succ v := by
    rw [show (⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : Fin s).succ = ⟨s, Nat.lt_succ_self s⟩ from
      Fin.ext (by dsimp; omega), ← hjlast_eq]
    exact Nat.pos_of_ne_zero hlast_ne
  have hlt1 := hT.sum_lt_topEntry i.succ v
  have hlt2 := hT.sum_lt_topEntry ⟨s, Nat.lt_succ_self s⟩ v
  have hsum_s : (∑ u : Fin s with u.1 < s, T.entry u.succ v) =
      T.entry (⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : Fin s).succ v +
        ∑ u : Fin s with u.1 < s - 1, T.entry u.succ v := by
    convert hsplit using 2; simp [Nat.sub_add_cancel hs]
  change (∑ u : Fin s with u.1 < i.1 + 1, T.entry u.succ v) < T.entry 0 v at hlt1
  change (∑ u : Fin s with u.1 < s, T.entry u.succ v) < T.entry 0 v at hlt2
  dsimp only [Fin.val_succ, Fin.coe_ofNat_eq_mod] at heq
  rw [hsum_s] at hlt2; change T.entry 0 v - ∑ u : Fin s with u.1 < i.1 + 1, T.entry u.succ v =
    T.entry 0 v - ∑ u : Fin s with u.1 < s, T.entry u.succ v at heq
  rw [hsum_s] at heq; omega

/-- For any normal-form table `T` with `0 < s` and any `v ∈ F(T.ideal K)`, all rows strictly above
`v` (and below `s - 1`) vanish to the right of the diagonal. -/
theorem IsNormalForm.possibleFirstVars_row_zero_of_lt {s n : ℕ} {T : Table s n}
    (hT : T.IsNormalForm) (hs : 0 < s) {v : Fin n} (hv : v ∈ possibleFirstVars (T.ideal K))
    (i : Fin s) (hiv : i.1 < v.1) (his : i.1 + 1 < s) (j : Fin n) (hij : i.1 < j.1) :
    T.alpha i j = 0 := by
  by_cases hsv : s ≤ v.1
  · exact (hT.possibleFirstVars_of_ge (K := K) hs hv hsv).2.2 i his j hij
  · push Not at hsv; obtain ⟨j₀, hj₀, hlast_ne⟩ := hT.exists_last_row_ne_zero hs
    by_contra hne
    have heq := hT.genExp_apply_eq_of_mem_possibleFirstVars (K := K) hv
      (p₁ := ⟨(i.succ, j), Nat.succ_le_of_lt hij⟩) (p₂ := ⟨(⟨s, Nat.lt_succ_self s⟩, j₀), hj₀⟩)
      (by rw [genAlpha_apply, ← alpha_apply]; exact hne) (by rw [genAlpha_apply]; exact hlast_ne)
      (Nat.succ_pos _) hs
    dsimp only at heq
    rw [T.genExp_apply_of_lt ⟨s, Nat.lt_succ_self s⟩ j₀ v hsv,
      ← T.sum_entry_lt_eq_sum_le_of_lt ⟨v.1 + 1, Nat.succ_lt_succ hsv⟩ v
        (show v.1 < (⟨v.1 + 1, Nat.succ_lt_succ hsv⟩ : Fin (s + 1)).1 from Nat.lt_succ_self v.1)]
      at heq
    have hlt2 := hT.sum_lt_topEntry ⟨v.1 + 1, Nat.succ_lt_succ hsv⟩ v
    have hsplit := sum_filter_lt_add_entry (fun u ↦ T.entry u.succ v) hsv
    have hle := sum_filter_lt_le_of_le (fun u ↦ T.entry u.succ v) (show i.1 + 1 ≤ v.1 by omega)
    by_cases hvj : v = j
    · subst hvj; rw [T.genExp_apply_self] at heq
      have hdiag_pos : 0 < T.entry (⟨v.1, hsv⟩ : Fin s).succ v := by
        rw [← T.diagAlpha_apply ⟨v.1, hsv⟩]
        exact Nat.pos_of_ne_zero (((Table.isNormalForm_iff_of_pos hs).mp hT).1 ⟨v.1, hsv⟩)
      have hlt1 := hT.sum_lt_topEntry i.succ v
      change (∑ u : Fin s with u.1 < i.1 + 1, T.entry u.succ v) < T.entry 0 v at hlt1
      change (∑ u : Fin s with u.1 < v.1 + 1, T.entry u.succ v) < T.entry 0 v at hlt2
      change T.entry 0 v - ∑ u : Fin s with u.1 < i.1 + 1, T.entry u.succ v =
        T.entry 0 v - ∑ u : Fin s with u.1 < v.1 + 1, T.entry u.succ v at heq
      rw [hsplit] at hlt2 heq; omega
    · rw [T.genExp_apply_of_not_lt_of_ne i.succ j v (by change ¬ v.1 < i.1 + 1; omega) hvj] at heq
      change (∑ u : Fin s with u.1 < v.1 + 1, T.entry u.succ v) < T.entry 0 v at hlt2
      change 0 = T.entry 0 v - ∑ u : Fin s with u.1 < v.1 + 1, T.entry u.succ v at heq
      rw [hsplit] at hlt2 heq; omega

private lemma IsNormalForm.topEntry_step_lt_of_mem_possibleFirstVars {s n : ℕ} {T : Table s n}
    (hT : T.IsNormalForm) (hs : 0 < s) {v : Fin n} (hv : v ∈ possibleFirstVars (T.ideal K))
    (k : ℕ) (hk : k < v.1) :
    T.entry 0 ⟨k, hk.trans v.2⟩ < T.entry 0 ⟨k + 1, Nat.lt_of_le_of_lt hk v.2⟩ := by
  have hnorm := (Table.isNormalForm_iff_of_pos hs).mp hT
  have hsum1_zero (hks0 : k < s) :
      (∑ i : Fin s with i.1 < k, T.entry i.succ ⟨k, hks0.trans T.lt_cols⟩) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hik := (Finset.mem_filter.mp hi).2; rw [← T.alpha_apply]
      exact hT.possibleFirstVars_row_zero_of_lt (K := K) hs hv i (hik.trans hk) (by omega)
        ⟨k, hks0.trans T.lt_cols⟩ hik
  by_cases hks : k + 1 < s
  · have hks0 := Nat.lt_of_succ_lt hks; have hcol := T.color_sum_eq ⟨k, hks0⟩
    have hsum2 : (∑ j : Fin n with k < j.1, T.entry (⟨k, hks0⟩ : Fin s).succ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [← T.alpha_apply]
        exact hT.possibleFirstVars_row_zero_of_lt (K := K) hs hv ⟨k, hks0⟩ hk hks j
          (Finset.mem_filter.mp hj).2
    rw [hsum1_zero hks0, hsum2, zero_add, zero_add, dite_eq_left hks] at hcol
    have hle : T.entry ⟨k + 2, Nat.succ_lt_succ hks⟩ ⟨k + 1, hks.trans T.lt_cols⟩ ≤
        ∑ i : Fin s, T.alpha i ⟨k + 1, hks.trans T.lt_cols⟩ := by
      simpa [Table.alpha_apply] using Finset.single_le_sum
        (f := fun i : Fin s ↦ T.entry i.succ ⟨k + 1, hks.trans T.lt_cols⟩)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨k + 1, hks⟩ : Fin s))
    exact (hcol ▸ hle).trans_lt (hnorm.2.2 ⟨k + 1, hks.trans T.lt_cols⟩)
  · have hsv : s ≤ v.1 := by by_contra hlt; push Not at hlt; omega
    obtain ⟨_, hv_eq, _⟩ := hT.possibleFirstVars_of_ge (K := K) hs hv hsv
    have hvval := congrArg Fin.val hv_eq; dsimp at hvval
    have hks0 : k < s := by omega
    have hcol := T.color_sum_eq ⟨k, hks0⟩
    have hv_succ : v = ⟨k + 1, Nat.lt_of_le_of_lt hk v.2⟩ := Fin.ext (by dsimp; omega)
    have hsum2 : (∑ j : Fin n with k < j.1, T.entry (⟨k, hks0⟩ : Fin s).succ j) =
        T.entry (⟨k, hks0⟩ : Fin s).succ v := Finset.sum_eq_single v
      (fun j hj hne ↦ False.elim (hne (Fin.ext (by
        have := (Finset.mem_filter.mp hj).2; have := j.2; omega))))
      (fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)))
    rw [hsum1_zero hks0, hsum2, zero_add, dite_eq_right hks, add_zero] at hcol
    have hle : T.entry (⟨k, hks0⟩ : Fin s).succ v ≤ ∑ i : Fin s, T.alpha i v := by
      simpa [Table.alpha_apply] using Finset.single_le_sum
        (f := fun i : Fin s ↦ T.entry i.succ v) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (⟨k, hks0⟩ : Fin s))
    rw [← hv_succ]; exact (hcol ▸ hle).trans_lt (hnorm.2.2 v)

/-- Top-row entries `d_j` are strictly increasing on `possibleFirstVars (T.ideal K)`. -/
theorem IsNormalForm.strictMonoOn_topEntry_possibleFirstVars {s n : ℕ} {T : Table s n}
    (hT : T.IsNormalForm) (hs : 0 < s) :
    StrictMonoOn (fun j : Fin n ↦ T.entry 0 j) (possibleFirstVars (T.ideal K)) := by
  intro w _ v hv (hlt : w.1 < v.1)
  suffices h : ∀ d : ℕ, ∀ w' : Fin n, w'.1 + d = v.1 → d ≠ 0 → T.entry 0 w' < T.entry 0 v from
    h (v.1 - w.1) w (Nat.add_sub_cancel' hlt.le) (by omega)
  intro d; induction d with
  | zero => intro _ _ hd; exact absurd rfl hd
  | succ d ih =>
    intro w' hsum _
    have hstep := hT.topEntry_step_lt_of_mem_possibleFirstVars (K := K) hs hv w'.1 (by omega)
    rcases eq_or_ne d 0 with rfl | hd
    · exact hstep.trans_eq (congrArg (T.entry 0) (Fin.ext (by dsimp; omega)))
    · exact hstep.trans (ih ⟨w'.1 + 1, Nat.lt_of_le_of_lt (by omega) v.2⟩ (by dsimp; omega) hd)

/-- For any normal-form table `T` with `0 < s`, `0` strictly minimizes `d_j` on
`possibleFirstVars (T.ideal K)`. -/
theorem IsNormalForm.topEntry_zero_lt_of_mem_possibleFirstVars {s n : ℕ} {T : Table s n}
    (hT : T.IsNormalForm) (hs : 0 < s) {v : Fin n} (hv : v ∈ possibleFirstVars (T.ideal K)) :
    v = ⟨0, hs.trans T.lt_cols⟩ ∨ T.entry 0 ⟨0, hs.trans T.lt_cols⟩ < T.entry 0 v := by
  by_cases hv0 : v = ⟨0, hs.trans T.lt_cols⟩
  · exact Or.inl hv0
  · exact Or.inr (hT.strictMonoOn_topEntry_possibleFirstVars (K := K) hs
      (hT.zero_mem_possibleFirstVars hs) hv (Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h)))

end Table

namespace LabeledTable

theorem IsNormalForm.firstVar_mem_possibleFirstVars {L : LabeledTable σ} (hL : L.IsNormalForm)
    (hs : 0 < L.s) : L.vars ⟨0, L.table.cols_pos⟩ ∈ possibleFirstVars (L.ideal K) := by
  rw [ideal_def, L.table.mem_possibleFirstVars_labeledIdeal_iff]
  exact (isNormalForm_iff.mp hL).zero_mem_possibleFirstVars hs

theorem IsNormalForm.firstVar_min_purePowerDeg {L : LabeledTable σ} (hL : L.IsNormalForm)
    (hs : 0 < L.s) {v : σ} (hvr : v ∈ Set.range L.vars)
    (hv : v ∈ possibleFirstVars (L.ideal K)) :
    v = L.vars ⟨0, L.table.cols_pos⟩ ∨
      purePowerDeg (L.ideal K) (L.vars ⟨0, L.table.cols_pos⟩) < purePowerDeg (L.ideal K) v := by
  obtain ⟨j, rfl⟩ := hvr; have hT := isNormalForm_iff.mp hL
  rw [ideal_def, L.table.mem_possibleFirstVars_labeledIdeal_iff] at hv
  rcases hT.topEntry_zero_lt_of_mem_possibleFirstVars (K := K) hs hv with rfl | hlt
  · exact Or.inl rfl
  · right; rw [ideal_def, hT.purePowerDeg_labeledIdeal, hT.purePowerDeg_labeledIdeal]; exact hlt

/-- Two normal-form labeled tables with `0 < s` and identical monomial ideals must have the exact
same first constrained variable. -/
theorem IsNormalForm.firstVar_eq_of_ideal_eq {L₁ L₂ : LabeledTable σ} (h₁ : L₁.IsNormalForm)
    (h₂ : L₂.IsNormalForm) (hs₁ : 0 < L₁.s) (hs₂ : 0 < L₂.s) (hid : L₁.ideal K = L₂.ideal K) :
    L₁.vars ⟨0, L₁.table.cols_pos⟩ = L₂.vars ⟨0, L₂.table.cols_pos⟩ := by
  have hrng : Set.range L₁.vars = Set.range L₂.vars := by
    rw [← h₁.idealVertexSet_eq_range (K := K), hid, h₂.idealVertexSet_eq_range (K := K)]
  rcases h₁.firstVar_min_purePowerDeg (K := K) hs₁ (hrng.symm ▸ ⟨_, rfl⟩)
      (hid.symm ▸ h₂.firstVar_mem_possibleFirstVars hs₂) with h | h12
  · exact h.symm
  · rcases h₂.firstVar_min_purePowerDeg (K := K) hs₂ (hrng ▸ ⟨_, rfl⟩)
        (hid ▸ h₁.firstVar_mem_possibleFirstVars hs₁) with h | h21
    · exact h
    · rw [hid] at h12; exact absurd h12 (not_lt_of_gt h21)

end LabeledTable

/-- If `I` is a proper table ideal whose simplicial complex `S(I)` is connected of dimension
`s ≥ 1`, there is a unique variable `v : σ` which can serve as the first constrained variable of a
normal-form table generating `I`. -/
theorem IsProperTableIdeal.exists_unique_firstVar_of_connected {I : Ideal (MvPolynomial σ K)}
    (hI : IsProperTableIdeal I) (hconn : IsIdealComplexConnected I) {s : ℕ} (hs : 1 ≤ s)
    (hdim : (idealSimplicialComplex I).dimension = (s : WithBot ℕ∞)) :
    ∃! v : σ, ∃ L : LabeledTable σ, L.IsNormalForm ∧ 0 < L.s ∧ Set.range L.vars = Set.univ ∧
      L.ideal K = I ∧ L.vars ⟨0, L.table.cols_pos⟩ = v := by
  obtain ⟨G, hG, rfl⟩ := hI.exists_isNormalForm
  obtain ⟨A, _, hAnf, _, huniv, hAideal, hAdim⟩ :=
    hG.exists_atomic_of_connectedComponentCount_eq_one (K := K)
      ((hG.isIdealComplexConnected_iff (K := K)).mp hconn)
  have hAs : A.s = s := by rw [hAdim] at hdim; exact_mod_cast hdim
  refine ⟨A.vars ⟨0, A.table.cols_pos⟩, ⟨A, hAnf, hAs ▸ hs, huniv, hAideal, rfl⟩, ?_⟩
  rintro v ⟨L, hL, hLs, _, hLideal, rfl⟩
  exact LabeledTable.IsNormalForm.firstVar_eq_of_ideal_eq (K := K) hL hAnf hLs (hAs ▸ hs)
    (hLideal.trans hAideal.symm)

end LemmaUniqueFirst

end Papers.arxiv_2109_11417

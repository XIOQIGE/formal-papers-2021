module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "The Relative
   Consistency of the Axiom of Choice Mechanized Using Isabelle/ZF", arXiv:2104.12674,
   https://arxiv.org/abs/2104.12674, DOI: https://doi.org/10.1112/S1461157000000449. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12674.ConstructibleUniverse
public import Mathlib.Logic.Equiv.Nat

/-!
# The Axiom of Choice in `L` (`arxiv-2104.12674`, §9)

This module formalizes Section 9 of Paulson (*"The Relative Consistency of the Axiom of Choice
Mechanized Using Isabelle/ZF"*, `arXiv:2104.12674`):

1. **§9.1 Well-ordering for lists (`rlist`)**: inductive length-lexicographic list ordering
   `IsRlistMem` and `rlist A r` on `zfList A`, three introduction rules (`rlist_len_lt`,
   `rlist_cons_eq`, `rlist_cons_lt`), inversion (`rlist_cases`), linearity (`zfLinearRel_rlist`),
   transitivity (`zfTransRel_rlist`), well-foundedness (`zfWellfoundedOn_rlist`), and
   `zfWellOrd_rlist`.
2. **§9.2 Well-ordering on formulae (`zfEnum`, `IsNatTimesNat`, `cantorPairZF`)**: infinite
   product equipollence (`exists_isZFBijection_prod_self_of_aleph0_le`,
   `exists_isZFBijection_omega_prod_omega`), the pairing assumption `IsNatTimesNat`, an explicit
   bijection witness `cantorPairZF` (`isZFBijection_cantorPairZF`, `exists_isNatTimesNat`), the
   Gödel-numbering map `zfEnum fn`, injectivity (`zfEnum_inj`), measure orderings `zfMeasure`,
   and `zfWellOrd_zfEnum`.
3. **§9.3 Well-ordering on `dPow A`**: lexicographic products `zfRmult`, order-type isomorphisms
   `zfOrdermap`, environment–formula ordering `envFormR`, ordinal codes `envFormMap` and
   `dPowOrd`, least code `dPowLeast`, uniqueness (`dPowOrd_unique`), existence
   (`dPowOrd_dPowLeast`), `dPowR`, and `zfWellOrd_dPow`.
4. **§9.4 Limit case (`rlimit`)**: `L`-rank limit ordering `rlimit` on `lSet i`, linearity
   (`zfLinearRel_rlimit`), transitivity (`zfTransRel_rlimit`), well-foundedness
   (`zfWellfoundedOn_rlimit`), and `zfWellOrd_rlimit`.
5. **§9.5 Transfinite `lR` and `V = L → AC`**: transfinite definition of `lR` via `zfTransrec`,
   zero/successor/limit recursion equations (`lR_zero`, `lR_succ`, `lR_limit`),
   `zfWellOrd_lR`, `exists_wellOrd_lSet`, `VEqualsL`, `vEqualsL_implies_wellOrd`,
   `vEqualsL_implies_satisfiesChoice`, and canonical bridges
   (`vEqualsL_iff_constructibleClass_eq_univ`, `wellOrd_of_constructibleClass_eq_univ`,
   `satisfiesChoice_of_constructibleClass_eq_univ`) to `ZFSet.constructibleClass.{u} = Set.univ`.

## Main declarations

* §9.1: `IsRlistMem`, `rlist`, `rlist_subset_prod`, `pair_mem_rlist_iff`, `mem_rlist_iff`,
  `rlist_len_lt`, `rlist_cons_eq`, `rlist_cons_lt`, `rlist_cases`, `zfLinearRel_rlist`,
  `zfTransRel_rlist`, `zfWellfoundedOn_rlist`, `zfWellOrd_rlist`.
* §9.2: `IsNatTimesNat`, `isNatTimesNat_of_isZFInjection`, `cantorPairZF`,
  `cantorPairZF_isZFInjection`, `isZFBijection_cantorPairZF`, `isNatTimesNat_cantorPairZF`,
  `exists_isNatTimesNat`, `exists_isZFBijection_prod_self_of_aleph0_le`, `card_omega_eq_aleph0`,
  `exists_isZFBijection_omega_prod_omega`, `ZFFormula.enum`, `zfEnum`, `zfEnum_mem_omega`,
  `zfEnum_inj`, `zfMeasure`, `zfWellfoundedOn_zfMeasure`, `zfWellOrd_zfMeasure`,
  `zfWellOrd_zfEnum`.
* §9.3: `zfRmult`, `zfWellOrd_zfRmult`, `zfOrdermap`, `zfOrdermap_isFunc`,
  `zfApply_zfOrdermap_mem`, `orderIso_zfOrdermap`, `envFormR`, `zfWellOrd_envFormR`, `envFormMap`,
  `dPowOrd`, `dPowLeast`, `isOrdinal_dPowLeast`, `dPowOrd_unique`, `dPowOrd_dPowLeast`, `dPowR`,
  `zfWellOrd_dPow`.
* §9.4: `rlimit`, `pair_mem_rlimit_iff`, `zfLinearRel_rlimit`, `zfTransRel_rlimit`,
  `zfWellfoundedOn_rlimit`, `zfWellOrd_rlimit`.
* §9.5: `lR`, `lR_zero`, `lR_succ`, `lR_limit`, `zfWellOrd_lR`, `exists_wellOrd_lSet`,
  `VEqualsL`, `vEqualsL_implies_wellOrd`, `vEqualsL_implies_satisfiesChoice`,
  `vEqualsL_iff_constructibleClass_eq_univ`, `wellOrd_of_constructibleClass_eq_univ`,
  `satisfiesChoice_of_constructibleClass_eq_univ`.

## Source correspondence

* Section 9 (`sec:ac`, `sec:ac-in-l`, `sec:enum`, `paper.tex` lines 3600–3957): §9.1–§9.5.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_12674

open ZFSet

universe u

/-! ### 1. Well-ordering for lists (`rlist`, §9.1) -/

section ListWellOrdering

/-- Inductive relation defining Paulson's shortlex-style list ordering `rlist(A, r)` (`§9.1`). -/
inductive IsRlistMem (A r : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} → Prop
  | len_lt {l' l : ZFSet.{u}} :
      zfLength l' ∈ zfLength l → l' ∈ zfList A → l ∈ zfList A → IsRlistMem A r l' l
  | cons_eq {a l' l : ZFSet.{u}} :
      IsRlistMem A r l' l → a ∈ A → IsRlistMem A r (zfCons a l') (zfCons a l)
  | cons_lt {a' a l' l : ZFSet.{u}} :
      zfLength l' = zfLength l → ZFSet.pair a' a ∈ r →
      l' ∈ zfList A → l ∈ zfList A → a' ∈ A → a ∈ A →
      IsRlistMem A r (zfCons a' l') (zfCons a l)

private lemma isRlistMem_mem_zfList {A r l' l : ZFSet.{u}} (h : IsRlistMem A r l' l) :
    l' ∈ zfList A ∧ l ∈ zfList A := by
  induction h with
  | len_lt _ hl' hl => exact ⟨hl', hl⟩
  | cons_eq _ ha ih =>
    exact ⟨zfCons_mem_zfList_iff.mpr ⟨ha, ih.1⟩, zfCons_mem_zfList_iff.mpr ⟨ha, ih.2⟩⟩
  | cons_lt _ _ hl' hl ha' ha =>
    exact ⟨zfCons_mem_zfList_iff.mpr ⟨ha', hl'⟩, zfCons_mem_zfList_iff.mpr ⟨ha, hl⟩⟩

/-- Set-level lexicographic list ordering `rlist(A, r)` on `zfList A` (`§9.1`). -/
noncomputable def rlist (A r : ZFSet.{u}) : ZFSet.{u} :=
  ((zfList A).prod (zfList A)).sep fun p ↦
    ∃ l' l : ZFSet.{u}, p = ZFSet.pair l' l ∧ IsRlistMem A r l' l

/-- `rlist A r` is a relation on `zfList A` (`§9.1`). -/
theorem rlist_subset_prod (A r : ZFSet.{u}) : rlist A r ⊆ (zfList A).prod (zfList A) :=
  ZFSet.sep_subset

/-- Pair membership characterization for `rlist A r` (`§9.1`). -/
@[simp] theorem pair_mem_rlist_iff {A r l' l : ZFSet.{u}} :
    ZFSet.pair l' l ∈ rlist A r ↔ IsRlistMem A r l' l := by
  rw [rlist, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨_, x, y, heq, hrel⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact hrel
  · intro hrel
    exact ⟨isRlistMem_mem_zfList hrel, l', l, rfl, hrel⟩

/-- Element membership characterization for `rlist A r` (`§9.1`). -/
theorem mem_rlist_iff {A r p : ZFSet.{u}} :
    p ∈ rlist A r ↔ ∃ l' l : ZFSet.{u}, p = ZFSet.pair l' l ∧ IsRlistMem A r l' l := by
  rw [rlist, ZFSet.mem_sep]
  exact ⟨fun h ↦ h.2, fun ⟨l', l, hp, hrel⟩ ↦
    ⟨hp ▸ ZFSet.pair_mem_prod.mpr (isRlistMem_mem_zfList hrel), l', l, hp, hrel⟩⟩

/-- Introduction rule 1 for `rlist`: shorter lists precede longer lists (`§9.1`). -/
theorem rlist_len_lt {A r l' l : ZFSet.{u}} (hlen : zfLength l' ∈ zfLength l)
    (hl' : l' ∈ zfList A) (hl : l ∈ zfList A) :
    ZFSet.pair l' l ∈ rlist A r :=
  pair_mem_rlist_iff.mpr (IsRlistMem.len_lt hlen hl' hl)

/-- Introduction rule 2 for `rlist`: equal heads reduce to the tail relation (`§9.1`). -/
theorem rlist_cons_eq {A r a l' l : ZFSet.{u}} (h : ZFSet.pair l' l ∈ rlist A r) (ha : a ∈ A) :
    ZFSet.pair (zfCons a l') (zfCons a l) ∈ rlist A r :=
  pair_mem_rlist_iff.mpr (IsRlistMem.cons_eq (pair_mem_rlist_iff.mp h) ha)

/-- Introduction rule 3 for `rlist`: equal-length lists compare by head in `r` (`§9.1`). -/
theorem rlist_cons_lt {A r a' a l' l : ZFSet.{u}} (hlen : zfLength l' = zfLength l)
    (haa : ZFSet.pair a' a ∈ r) (hl' : l' ∈ zfList A) (hl : l ∈ zfList A)
    (ha' : a' ∈ A) (ha : a ∈ A) :
    ZFSet.pair (zfCons a' l') (zfCons a l) ∈ rlist A r :=
  pair_mem_rlist_iff.mpr (IsRlistMem.cons_lt hlen haa hl' hl ha' ha)

/-- Inversion lemma for `ZFSet.pair l' l ∈ rlist A r` (`§9.1`). -/
theorem rlist_cases {A r l' l : ZFSet.{u}} (h : ZFSet.pair l' l ∈ rlist A r) :
    (zfLength l' ∈ zfLength l ∧ l' ∈ zfList A ∧ l ∈ zfList A) ∨
    (∃ a l₁' l₁ : ZFSet.{u}, a ∈ A ∧ l' = zfCons a l₁' ∧ l = zfCons a l₁ ∧
      ZFSet.pair l₁' l₁ ∈ rlist A r) ∨
    (∃ a' a l₁' l₁ : ZFSet.{u}, zfLength l₁' = zfLength l₁ ∧ ZFSet.pair a' a ∈ r ∧
      l₁' ∈ zfList A ∧ l₁ ∈ zfList A ∧ a' ∈ A ∧ a ∈ A ∧
      l' = zfCons a' l₁' ∧ l = zfCons a l₁) := by
  cases pair_mem_rlist_iff.mp h with
  | len_lt hlen hl' hl => exact Or.inl ⟨hlen, hl', hl⟩
  | cons_eq h' ha =>
    exact Or.inr (Or.inl ⟨_, _, _, ha, rfl, rfl, pair_mem_rlist_iff.mpr h'⟩)
  | cons_lt hlen haa hl' hl ha' ha =>
    exact Or.inr (Or.inr ⟨_, _, _, _, hlen, haa, hl', hl, ha', ha, rfl, rfl⟩)

private def listLexRel (r : ZFSet.{u}) : List ZFSet.{u} → List ZFSet.{u} → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys =>
      xs.length < ys.length ∨
        (xs.length = ys.length ∧ (ZFSet.pair x y ∈ r ∨ (x = y ∧ listLexRel r xs ys)))

private lemma isRlistMem_length_le {A r l' l : ZFSet.{u}} (h : IsRlistMem A r l' l) :
    (listOfZF l').length ≤ (listOfZF l).length := by
  induction h with
  | len_lt hlen hl' hl =>
    obtain ⟨xs, _, rfl⟩ := mem_zfList_iff_exists_list.mp hl'
    obtain ⟨ys, _, rfl⟩ := mem_zfList_iff_exists_list.mp hl
    rw [zfLength_toZFList, zfLength_toZFList, zfNat_mem_iff_lt] at hlen
    simp only [listOfZF_toZFList]
    exact hlen.le
  | @cons_eq a l' l h' _ ih =>
    obtain ⟨xs, _, rfl⟩ := mem_zfList_iff_exists_list.mp (isRlistMem_mem_zfList h').1
    obtain ⟨ys, _, rfl⟩ := mem_zfList_iff_exists_list.mp (isRlistMem_mem_zfList h').2
    rw [← toZFList_cons, ← toZFList_cons, listOfZF_toZFList, listOfZF_toZFList,
      List.length_cons, List.length_cons]
    rw [listOfZF_toZFList, listOfZF_toZFList] at ih
    exact Nat.succ_le_succ ih
  | @cons_lt a' a l' l hlen _ hl' hl _ _ =>
    obtain ⟨xs, _, rfl⟩ := mem_zfList_iff_exists_list.mp hl'
    obtain ⟨ys, _, rfl⟩ := mem_zfList_iff_exists_list.mp hl
    rw [zfLength_toZFList, zfLength_toZFList, ZFSet.zfNat_inj] at hlen
    rw [← toZFList_cons, ← toZFList_cons, listOfZF_toZFList, listOfZF_toZFList,
      List.length_cons, List.length_cons, hlen]

private lemma pair_toZFList_mem_rlist_iff {A r : ZFSet.{u}} :
    ∀ {xs ys : List ZFSet.{u}}, (∀ x ∈ xs, x ∈ A) → (∀ y ∈ ys, y ∈ A) →
      (ZFSet.pair (toZFList xs) (toZFList ys) ∈ rlist A r ↔ listLexRel r xs ys) := by
  intro xs ys hxs hys
  constructor
  · intro h
    have hrel := pair_mem_rlist_iff.mp h
    suffices ∀ {l' l : ZFSet.{u}}, IsRlistMem A r l' l →
        ∀ xs ys : List ZFSet.{u}, l' = toZFList xs → l = toZFList ys → listLexRel r xs ys from
      this hrel xs ys rfl rfl
    intro l' l hl
    induction hl with
    | len_lt hlen hl' hl =>
      intro xs ys heq1 heq2
      subst heq1 heq2
      rw [zfLength_toZFList, zfLength_toZFList, zfNat_mem_iff_lt] at hlen
      cases xs with
      | nil =>
        cases ys with
        | nil => exact (Nat.lt_irrefl 0 hlen).elim
        | cons _ _ => exact trivial
      | cons x xs =>
        cases ys with
        | nil => exact (Nat.not_lt_zero _ hlen).elim
        | cons y ys => exact Or.inl (Nat.succ_lt_succ_iff.mp hlen)
    | @cons_eq a l' l h' _ ih =>
      intro xs ys heq1 heq2
      obtain ⟨xs₀, _, rfl⟩ := mem_zfList_iff_exists_list.mp (isRlistMem_mem_zfList h').1
      obtain ⟨ys₀, _, rfl⟩ := mem_zfList_iff_exists_list.mp (isRlistMem_mem_zfList h').2
      rw [← toZFList_cons, toZFList_inj] at heq1 heq2
      subst heq1 heq2
      have hlen_le := isRlistMem_length_le h'
      rw [listOfZF_toZFList, listOfZF_toZFList] at hlen_le
      rcases lt_or_eq_of_le hlen_le with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, Or.inr ⟨rfl, ih xs₀ ys₀ rfl rfl⟩⟩
    | @cons_lt a' a l' l hlen haa hl' hl _ _ =>
      intro xs ys heq1 heq2
      obtain ⟨xs₀, _, rfl⟩ := mem_zfList_iff_exists_list.mp hl'
      obtain ⟨ys₀, _, rfl⟩ := mem_zfList_iff_exists_list.mp hl
      rw [← toZFList_cons, toZFList_inj] at heq1 heq2
      subst heq1 heq2
      rw [zfLength_toZFList, zfLength_toZFList, ZFSet.zfNat_inj] at hlen
      exact Or.inr ⟨hlen, Or.inl haa⟩
  · intro hlex
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact hlex.elim
      | cons b bs =>
        refine rlist_len_lt ?_ (toZFList_mem_zfList hxs) (toZFList_mem_zfList hys)
        rw [zfLength_toZFList, zfLength_toZFList, zfNat_mem_iff_lt, List.length_nil,
          List.length_cons]
        exact Nat.zero_lt_succ _
    | cons a as ih =>
      cases ys with
      | nil => exact hlex.elim
      | cons b bs =>
        have haA : a ∈ A := hxs a (by simp)
        have hbA : b ∈ A := hys b (by simp)
        have hasA : ∀ x ∈ as, x ∈ A := fun x hx ↦ hxs x (by simp [hx])
        have hbsA : ∀ y ∈ bs, y ∈ A := fun y hy ↦ hys y (by simp [hy])
        rcases hlex with hlt | ⟨hlen, haa | ⟨rfl, htail⟩⟩
        · refine rlist_len_lt ?_ (toZFList_mem_zfList hxs) (toZFList_mem_zfList hys)
          rw [zfLength_toZFList, zfLength_toZFList, zfNat_mem_iff_lt, List.length_cons,
            List.length_cons]
          exact Nat.succ_lt_succ hlt
        · refine rlist_cons_lt ?_ haa (toZFList_mem_zfList hasA) (toZFList_mem_zfList hbsA)
            haA hbA
          rw [zfLength_toZFList, zfLength_toZFList, hlen]
        · exact rlist_cons_eq (ih hasA hbsA htail) haA

/-- If `r` is linear on `A`, then `rlist A r` is linear on `zfList A` (`§9.1`). -/
theorem zfLinearRel_rlist {A r : ZFSet.{u}} (hlin : zfLinearRel A r) :
    zfLinearRel (zfList A) (rlist A r) := by
  intro l' hl' l hl
  obtain ⟨xs, hxs, rfl⟩ := mem_zfList_iff_exists_list.mp hl'
  obtain ⟨ys, hys, rfl⟩ := mem_zfList_iff_exists_list.mp hl
  clear hl' hl
  rcases lt_trichotomy xs.length ys.length with hlt | hlen | hgt
  · refine Or.inl (rlist_len_lt ?_ (toZFList_mem_zfList hxs) (toZFList_mem_zfList hys))
    rw [zfLength_toZFList, zfLength_toZFList, zfNat_mem_iff_lt]
    exact hlt
  · induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => exact Or.inr (Or.inl rfl)
      | cons _ _ => simp at hlen
    | cons a as ih =>
      cases ys with
      | nil => simp at hlen
      | cons b bs =>
        have haA : a ∈ A := hxs a (by simp)
        have hbA : b ∈ A := hys b (by simp)
        have hasA : ∀ x ∈ as, x ∈ A := fun x hx ↦ hxs x (by simp [hx])
        have hbsA : ∀ y ∈ bs, y ∈ A := fun y hy ↦ hys y (by simp [hy])
        have hlen' : as.length = bs.length := Nat.succ_injective hlen
        have hl'_eq : zfLength (toZFList as) = zfLength (toZFList bs) := by
          rw [zfLength_toZFList, zfLength_toZFList, hlen']
        rcases hlin a haA b hbA with hab | rfl | hba
        · exact Or.inl (rlist_cons_lt hl'_eq hab (toZFList_mem_zfList hasA)
            (toZFList_mem_zfList hbsA) haA hbA)
        · rcases ih hasA bs hbsA hlen' with h1 | heq | h2
          · exact Or.inl (rlist_cons_eq h1 haA)
          · exact Or.inr (Or.inl (by rw [toZFList_cons, toZFList_cons, heq]))
          · exact Or.inr (Or.inr (rlist_cons_eq h2 haA))
        · exact Or.inr (Or.inr (rlist_cons_lt hl'_eq.symm hba (toZFList_mem_zfList hbsA)
            (toZFList_mem_zfList hasA) hbA haA))
  · refine Or.inr (Or.inr (rlist_len_lt ?_ (toZFList_mem_zfList hys)
      (toZFList_mem_zfList hxs)))
    rw [zfLength_toZFList, zfLength_toZFList, zfNat_mem_iff_lt]
    exact hgt

/-- If `r` is transitive on `A`, then `rlist A r` is transitive on `zfList A` (`§9.1`). -/
theorem zfTransRel_rlist {A r : ZFSet.{u}} (htr : zfTransRel A r) :
    zfTransRel (zfList A) (rlist A r) := by
  intro l₁ hl₁ l₂ hl₂ l₃ hl₃ h12 h23
  obtain ⟨xs, hxs, rfl⟩ := mem_zfList_iff_exists_list.mp hl₁
  obtain ⟨ys, hys, rfl⟩ := mem_zfList_iff_exists_list.mp hl₂
  obtain ⟨zs, hzs, rfl⟩ := mem_zfList_iff_exists_list.mp hl₃
  rw [pair_toZFList_mem_rlist_iff hxs hys] at h12
  rw [pair_toZFList_mem_rlist_iff hys hzs] at h23
  rw [pair_toZFList_mem_rlist_iff hxs hzs]
  suffices ∀ xs ys zs : List ZFSet.{u},
      (∀ x ∈ xs, x ∈ A) → (∀ y ∈ ys, y ∈ A) → (∀ z ∈ zs, z ∈ A) →
      listLexRel r xs ys → listLexRel r ys zs → listLexRel r xs zs from
    this xs ys zs hxs hys hzs h12 h23
  intro xs
  induction xs with
  | nil =>
    intro ys zs _ _ _ h12 h23
    cases ys with
    | nil => exact h12.elim
    | cons b bs =>
      cases zs with
      | nil => exact h23.elim
      | cons c cs => exact trivial
  | cons a as ih =>
    intro ys zs hxs hys hzs h12 h23
    cases ys with
    | nil => exact h12.elim
    | cons b bs =>
      cases zs with
      | nil => exact h23.elim
      | cons c cs =>
        have haA : a ∈ A := hxs a (by simp)
        have hbA : b ∈ A := hys b (by simp)
        have hcA : c ∈ A := hzs c (by simp)
        have hasA : ∀ x ∈ as, x ∈ A := fun x hx ↦ hxs x (by simp [hx])
        have hbsA : ∀ y ∈ bs, y ∈ A := fun y hy ↦ hys y (by simp [hy])
        have hcsA : ∀ z ∈ cs, z ∈ A := fun z hz ↦ hzs z (by simp [hz])
        rcases h12 with hlt1 | ⟨heq1, h12'⟩
        · rcases h23 with hlt2 | ⟨heq2, _⟩
          · exact Or.inl (hlt1.trans hlt2)
          · exact Or.inl (heq2 ▸ hlt1)
        · rcases h23 with hlt2 | ⟨heq2, h23'⟩
          · exact Or.inl (heq1 ▸ hlt2)
          · refine Or.inr ⟨heq1.trans heq2, ?_⟩
            rcases h12' with hab | ⟨rfl, htail1⟩
            · rcases h23' with hbc | ⟨rfl, _⟩
              · exact Or.inl (htr a haA b hbA c hcA hab hbc)
              · exact Or.inl hab
            · rcases h23' with hbc | ⟨rfl, htail2⟩
              · exact Or.inl hbc
              · exact Or.inr ⟨rfl, ih bs cs hasA hbsA hcsA htail1 htail2⟩

/-- If `r` is well-founded on `A`, then `rlist A r` is well-founded on `zfList A` (`§9.1`). -/
theorem zfWellfoundedOn_rlist {A r : ZFSet.{u}} (hwf : zfWellfoundedOn A r) :
    zfWellfoundedOn (zfList A) (rlist A r) := by
  rw [zfWellfoundedOn_iff_wellFounded] at hwf ⊢
  refine ⟨fun ⟨l, hl⟩ ↦ ?_⟩
  obtain ⟨xs, hxs, rfl⟩ := mem_zfList_iff_exists_list.mp hl
  suffices ∀ n : ℕ, ∀ xs : List ZFSet.{u}, xs.length = n →
      ∀ hxs : ∀ x ∈ xs, x ∈ A,
      Acc (fun u v : zfList A ↦ ZFSet.pair u.1 v.1 ∈ rlist A r)
        ⟨toZFList xs, toZFList_mem_zfList hxs⟩ from
    this xs.length xs rfl hxs
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs hlen hxs
    cases xs with
    | nil =>
      refine Acc.intro _ fun ⟨l', hl'⟩ hlt ↦ ?_
      obtain ⟨ys, hys, rfl⟩ := mem_zfList_iff_exists_list.mp hl'
      rw [pair_toZFList_mem_rlist_iff hys hxs] at hlt
      cases ys <;> exact hlt.elim
    | cons a as =>
      have haA : a ∈ A := hxs a (by simp)
      have hasA : ∀ x ∈ as, x ∈ A := fun x hx ↦ hxs x (by simp [hx])
      have hlen_as : as.length < n := by rw [← hlen, List.length_cons]; exact Nat.lt_succ_self _
      have hacc_as : Acc (fun u v : zfList A ↦ ZFSet.pair u.1 v.1 ∈ rlist A r)
          ⟨toZFList as, toZFList_mem_zfList hasA⟩ :=
        ih as.length hlen_as as rfl hasA
      suffices ∀ (x : A) (u_bs : zfList A),
          Acc (fun u v : zfList A ↦ ZFSet.pair u.1 v.1 ∈ rlist A r) u_bs →
          ∀ (bs : List ZFSet.{u}), u_bs.1 = toZFList bs → bs.length = as.length →
          ∀ hbs : ∀ y ∈ bs, y ∈ A,
          Acc (fun u v : zfList A ↦ ZFSet.pair u.1 v.1 ∈ rlist A r)
            ⟨toZFList (x.1 :: bs), toZFList_mem_zfList fun z hz ↦
              (List.mem_cons.mp hz).elim (· ▸ x.2) (hbs z)⟩ from
        this ⟨a, haA⟩ ⟨toZFList as, toZFList_mem_zfList hasA⟩ hacc_as as rfl rfl hasA
      intro x
      induction x using hwf.induction with
      | h x ih_hd =>
        intro u_bs hacc_bs
        induction hacc_bs with
        | intro u_bs _ ih_tl =>
          intro bs hubs hbs_len hbs_mem
          refine Acc.intro _ fun ⟨l', hl'⟩ hlt ↦ ?_
          obtain ⟨ys, hys, rfl⟩ := mem_zfList_iff_exists_list.mp hl'
          have hcons_mem : ∀ z ∈ x.1 :: bs, z ∈ A :=
            fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ x.2) (hbs_mem z)
          rw [pair_toZFList_mem_rlist_iff hys hcons_mem] at hlt
          cases ys with
          | nil =>
            refine ih 0 ?_ [] rfl hys
            rw [← hlen, List.length_cons]
            exact Nat.zero_lt_succ _
          | cons b cs =>
            have hbA : b ∈ A := hys b (by simp)
            have hcsA : ∀ z ∈ cs, z ∈ A := fun z hz ↦ hys z (by simp [hz])
            rcases hlt with hcs_lt | ⟨hcs_eq, hba | ⟨rfl, htail⟩⟩
            · refine ih (b :: cs).length ?_ (b :: cs) rfl hys
              rw [← hlen, List.length_cons, List.length_cons, ← hbs_len]
              exact Nat.succ_lt_succ hcs_lt
            · exact ih_hd ⟨b, hbA⟩ hba ⟨toZFList cs, toZFList_mem_zfList hcsA⟩
                (ih cs.length (by rw [hcs_eq, hbs_len]; exact hlen_as) cs rfl hcsA)
                cs rfl (hcs_eq.trans hbs_len) hcsA
            · have htail' : ZFSet.pair (toZFList cs) u_bs.1 ∈ rlist A r := by
                rw [hubs]
                exact (pair_toZFList_mem_rlist_iff hcsA hbs_mem).mpr htail
              exact ih_tl ⟨toZFList cs, toZFList_mem_zfList hcsA⟩ htail'
                cs rfl (hcs_eq.trans hbs_len) hcsA

/-- If `r` well-orders `A`, then `rlist A r` well-orders `zfList A` (`§9.1`). -/
theorem zfWellOrd_rlist {A r : ZFSet.{u}} (hwo : zfWellOrd A r) :
    zfWellOrd (zfList A) (rlist A r) :=
  ⟨zfTransRel_rlist hwo.1, zfLinearRel_rlist hwo.2.1, zfWellfoundedOn_rlist hwo.2.2⟩

end ListWellOrdering

/-! ### 2. Well-ordering on formulae (`zfEnum`, `IsNatTimesNat`, `cantorPairZF`, §9.2) -/

section FormulaWellOrdering

/-- Pairing hypothesis `fn ∈ inj(ω × ω, ω)` (`Nat_Times_Nat`, §9.2). -/
def IsNatTimesNat (fn : ZFSet.{u}) : Prop :=
  ∀ x ∈ ZFSet.omega, ∀ y ∈ ZFSet.omega,
    zfApply fn (ZFSet.pair x y) ∈ ZFSet.omega ∧
    (∀ x' ∈ ZFSet.omega, ∀ y' ∈ ZFSet.omega,
      zfApply fn (ZFSet.pair x y) = zfApply fn (ZFSet.pair x' y') → x = x' ∧ y = y')

/-- Any set-theoretic injection `ω × ω → ω` satisfies `IsNatTimesNat`. -/
theorem isNatTimesNat_of_isZFInjection {fn : ZFSet.{u}}
    (hfn : ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega fn) :
    IsNatTimesNat fn := by
  intro x hx y hy
  have hp : ZFSet.pair x y ∈ ZFSet.omega.prod ZFSet.omega := ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩
  obtain ⟨hmem_fn, hmem_om⟩ := pair_zfApply_mem_of_isFunc hfn.1 hp
  refine ⟨hmem_om, fun x' hx' y' hy' heq ↦ ?_⟩
  have hp' : ZFSet.pair x' y' ∈ ZFSet.omega.prod ZFSet.omega := ZFSet.pair_mem_prod.mpr ⟨hx', hy'⟩
  have hmem_fn' := (pair_zfApply_mem_of_isFunc hfn.1 hp').1
  rw [← heq] at hmem_fn'
  exact ZFSet.pair_inj.mp (hfn.2 _ hp _ hp' _ hmem_fn hmem_fn')

/-- Concrete injection/bijection `ω × ω → ω` encoded as a `ZFSet` function via `Nat.pairEquiv`
(`§9.2`). -/
noncomputable def cantorPairZF : ZFSet.{u} := by
  classical
  exact ZFSet.mkFn (ZFSet.omega.prod ZFSet.omega) fun p ↦
    if h₁ : ∃ m : ℕ, ZFSet.pairFst p = ZFSet.zfNat m then
      if h₂ : ∃ n : ℕ, ZFSet.pairSnd p = ZFSet.zfNat n then
        ZFSet.zfNat (Nat.pairEquiv (Classical.choose h₁, Classical.choose h₂))
      else ∅
    else ∅

/-- Evaluation of `cantorPairZF` on pairs of natural numbers (`§9.2`). -/
@[simp] theorem zfApply_cantorPairZF (m n : ℕ) :
    zfApply cantorPairZF.{u} (ZFSet.pair (ZFSet.zfNat m) (ZFSet.zfNat n)) =
      ZFSet.zfNat.{u} (Nat.pairEquiv (m, n)) := by
  classical
  have hp : ZFSet.pair (ZFSet.zfNat.{u} m) (ZFSet.zfNat n) ∈ ZFSet.omega.prod ZFSet.omega :=
    ZFSet.pair_mem_prod.mpr ⟨ZFSet.zfNat_mem_omega m, ZFSet.zfNat_mem_omega n⟩
  rw [cantorPairZF, zfApply_mkFn hp, ZFSet.pairFst_pair, ZFSet.pairSnd_pair]
  have h₁ : ∃ m' : ℕ, ZFSet.zfNat.{u} m = ZFSet.zfNat m' := ⟨m, rfl⟩
  have h₂ : ∃ n' : ℕ, ZFSet.zfNat.{u} n = ZFSet.zfNat n' := ⟨n, rfl⟩
  simp only [h₁, ↓reduceDIte, h₂]
  have hm : Classical.choose h₁ = m := (ZFSet.zfNat_injective (Classical.choose_spec h₁).symm)
  have hn : Classical.choose h₂ = n := (ZFSet.zfNat_injective (Classical.choose_spec h₂).symm)
  rw [hm, hn]

private lemma isFunc_mkFn_local {A B : ZFSet.{u}} {g : ZFSet.{u} → ZFSet.{u}}
    (hg : ∀ a ∈ A, g a ∈ B) : ZFSet.IsFunc A B (ZFSet.mkFn A g) := by
  refine ⟨fun p hp ↦ ?_, fun a ha ↦ ⟨g a, ZFSet.pair_mem_mkFn_iff.mpr ⟨ha, rfl⟩,
    fun b hb ↦ (ZFSet.pair_mem_mkFn_iff.mp hb).2⟩⟩
  obtain ⟨a, ha, rfl⟩ := ZFSet.mem_mkFn_iff.mp hp
  exact ZFSet.pair_mem_prod.mpr ⟨ha, hg a ha⟩

/-- `cantorPairZF` is a set-theoretic injection from `ω × ω` into `ω`. -/
theorem cantorPairZF_isZFInjection :
    ZFSet.IsZFInjection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega cantorPairZF.{u} := by
  classical
  have hfunc : ZFSet.IsFunc (ZFSet.omega.prod ZFSet.omega) ZFSet.omega cantorPairZF.{u} := by
    rw [cantorPairZF]
    refine isFunc_mkFn_local fun p hp ↦ ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hp
    obtain ⟨m, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
    obtain ⟨n, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
    have h₁ : ∃ m' : ℕ, ZFSet.pairFst (ZFSet.pair (ZFSet.zfNat.{u} m) (ZFSet.zfNat n)) =
        ZFSet.zfNat m' := ⟨m, ZFSet.pairFst_pair _ _⟩
    have h₂ : ∃ n' : ℕ, ZFSet.pairSnd (ZFSet.pair (ZFSet.zfNat.{u} m) (ZFSet.zfNat n)) =
        ZFSet.zfNat n' := ⟨n, ZFSet.pairSnd_pair _ _⟩
    simp only [h₁, ↓reduceDIte, h₂]
    exact ZFSet.zfNat_mem_omega _
  refine ⟨hfunc, fun p₁ hp1 p₂ hp2 b hb1 hb2 ↦ ?_⟩
  obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := ZFSet.mem_prod.mp hp1
  obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := ZFSet.mem_prod.mp hp2
  obtain ⟨m₁, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx₁
  obtain ⟨n₁, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy₁
  obtain ⟨m₂, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx₂
  obtain ⟨n₂, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy₂
  have heq1 : b = ZFSet.zfNat.{u} (Nat.pairEquiv (m₁, n₁)) :=
    (zfFunction_of_isFunc hfunc _ _ _ hb1 (pair_zfApply_mem_of_isFunc hfunc hp1).1).trans
      (zfApply_cantorPairZF.{u} m₁ n₁)
  have heq2 : b = ZFSet.zfNat.{u} (Nat.pairEquiv (m₂, n₂)) :=
    (zfFunction_of_isFunc hfunc _ _ _ hb2 (pair_zfApply_mem_of_isFunc hfunc hp2).1).trans
      (zfApply_cantorPairZF.{u} m₂ n₂)
  have heq := Nat.pairEquiv.injective (ZFSet.zfNat_injective (heq1.symm.trans heq2))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  rfl

/-- `cantorPairZF` satisfies Paulson's `IsNatTimesNat` assumption (`§9.2`). -/
theorem isNatTimesNat_cantorPairZF : IsNatTimesNat cantorPairZF.{u} :=
  isNatTimesNat_of_isZFInjection cantorPairZF_isZFInjection

/-- `cantorPairZF` is a set-theoretic bijection from `ω × ω` onto `ω` (`§9.2`). -/
theorem isZFBijection_cantorPairZF :
    ZFSet.IsZFBijection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega cantorPairZF.{u} := by
  refine ⟨cantorPairZF_isZFInjection.1, cantorPairZF_isZFInjection.2, fun b hb ↦ ?_⟩
  obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hb
  let mn := Nat.pairEquiv.symm k
  have ha : ZFSet.pair (ZFSet.zfNat mn.1) (ZFSet.zfNat mn.2) ∈ ZFSet.omega.prod ZFSet.omega :=
    ZFSet.pair_mem_prod.mpr ⟨ZFSet.zfNat_mem_omega mn.1, ZFSet.zfNat_mem_omega mn.2⟩
  have hmem := (pair_zfApply_mem_of_isFunc cantorPairZF_isZFInjection.1 ha).1
  rw [zfApply_cantorPairZF mn.1 mn.2, Prod.mk.eta, Nat.pairEquiv.apply_symm_apply] at hmem
  exact ⟨_, ha, hmem⟩

/-- Existence of a pairing injection satisfying `IsNatTimesNat` (`§9.2`). -/
theorem exists_isNatTimesNat : ∃ fn : ZFSet.{u}, IsNatTimesNat fn :=
  ⟨cantorPairZF, isNatTimesNat_cantorPairZF⟩

/-- Infinite-cardinal product equipollence `ℵ₀ ≤ |A| → A × A ≈ A`, generalizing Paulson's cited
set-theoretic equipollence (`§9.2`). -/
theorem exists_isZFBijection_prod_self_of_aleph0_le {A : ZFSet.{u}}
    (hinf : Cardinal.aleph0 ≤ A.card) :
    ∃ f : ZFSet.{u}, ZFSet.IsZFBijection (A.prod A) A f := by
  classical
  have hfst : ∀ p : A.prod A, ZFSet.pairFst p.1 ∈ A := fun p ↦ by
    obtain ⟨x, hx, _, _, hp⟩ := ZFSet.mem_prod.mp p.2; rwa [hp, ZFSet.pairFst_pair]
  have hsnd : ∀ p : A.prod A, ZFSet.pairSnd p.1 ∈ A := fun p ↦ by
    obtain ⟨_, _, y, hy, hp⟩ := ZFSet.mem_prod.mp p.2; rwa [hp, ZFSet.pairSnd_pair]
  let eProd : ↥(A.prod A) ≃ ↥A × ↥A :=
    { toFun := fun p ↦ (⟨ZFSet.pairFst p.1, hfst p⟩, ⟨ZFSet.pairSnd p.1, hsnd p⟩)
      invFun := fun q ↦ ⟨ZFSet.pair q.1.1 q.2.1, ZFSet.pair_mem_prod.mpr ⟨q.1.2, q.2.2⟩⟩
      left_inv := fun p ↦ Subtype.ext <| by
        dsimp only
        obtain ⟨x, _, y, _, hp⟩ := ZFSet.mem_prod.mp p.2
        rw [hp, ZFSet.pairFst_pair, ZFSet.pairSnd_pair]
      right_inv := fun q ↦ Prod.ext (Subtype.ext (ZFSet.pairFst_pair _ _))
        (Subtype.ext (ZFSet.pairSnd_pair _ _)) }
  have hcard : Cardinal.mk ↥(A.prod A) = Cardinal.mk ↥A := by
    rw [Cardinal.mk_congr eProd, Cardinal.mk_prod, Cardinal.lift_id,
      ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_mul, Cardinal.mul_eq_self hinf]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let g : ZFSet.{u} → ZFSet.{u} := fun p ↦ if hp : p ∈ A.prod A then (e ⟨p, hp⟩).1 else ∅
  refine ⟨ZFSet.mkFn (A.prod A) g, isFunc_mkFn_local fun p hp ↦ by
    simp only [g, hp, ↓reduceDIte]; exact (e ⟨p, hp⟩).2, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ b hb₁ hb₂
    have he₁ : b = (e ⟨p₁, hp₁⟩).1 := by
      simpa only [g, hp₁, ↓reduceDIte] using (ZFSet.pair_mem_mkFn_iff.mp hb₁).2
    have he₂ : b = (e ⟨p₂, hp₂⟩).1 := by
      simpa only [g, hp₂, ↓reduceDIte] using (ZFSet.pair_mem_mkFn_iff.mp hb₂).2
    exact congrArg Subtype.val (e.injective (Subtype.ext (he₁.symm.trans he₂)))
  · intro b hb
    let x := e.symm ⟨b, hb⟩
    refine ⟨x.1, x.2, ZFSet.pair_mem_mkFn_iff.mpr ⟨x.2, ?_⟩⟩
    simp only [g, x.2, ↓reduceDIte, Subtype.coe_eta]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩).symm

/-- The von Neumann ordinal `ω` has cardinality `ℵ₀` (`§9.2`). -/
theorem card_omega_eq_aleph0 : (ZFSet.omega : ZFSet.{u}).card = Cardinal.aleph0 := by
  classical
  let eNat : ULift.{u + 1, 0} ℕ ≃ ↥(ZFSet.omega : ZFSet.{u}) :=
    { toFun := fun n ↦ ⟨ZFSet.zfNat n.down, ZFSet.zfNat_mem_omega n.down⟩
      invFun := fun x ↦ ULift.up (Classical.choose (ZFSet.mem_omega_iff_exists_zfNat.mp x.2))
      left_inv := fun n ↦ congrArg ULift.up <| ZFSet.zfNat_injective
        (Classical.choose_spec
          (ZFSet.mem_omega_iff_exists_zfNat.mp (ZFSet.zfNat_mem_omega n.down))).symm
      right_inv := fun x ↦ Subtype.ext
        (Classical.choose_spec (ZFSet.mem_omega_iff_exists_zfNat.mp x.2)).symm }
  have hmk := (Cardinal.mk_congr eNat).symm
  rw [ZFSet.cardinalMk_coe_sort, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0,
    ← Cardinal.lift_aleph0.{u + 1, u}] at hmk
  exact Cardinal.lift_inj.mp hmk

/-- Set-theoretic equipollence `ω × ω ≈ ω` (`§9.2`). -/
theorem exists_isZFBijection_omega_prod_omega :
    ∃ f : ZFSet.{u}, ZFSet.IsZFBijection (ZFSet.omega.prod ZFSet.omega) ZFSet.omega f :=
  exists_isZFBijection_prod_self_of_aleph0_le card_omega_eq_aleph0.{u}.symm.le

/-- Structural Gödel-numbering recursion on `ZFFormula` parameterized by `fn` (`§9.2`). -/
noncomputable def ZFFormula.enum (fn : ZFSet.{u}) : ZFFormula → ZFSet.{u}
  | .member x y =>
      zfApply fn (ZFSet.pair (ZFSet.zfNat 0)
        (zfApply fn (ZFSet.pair (ZFSet.zfNat x) (ZFSet.zfNat y))))
  | .equal x y =>
      zfApply fn (ZFSet.pair (ZFSet.zfNat 1)
        (zfApply fn (ZFSet.pair (ZFSet.zfNat x) (ZFSet.zfNat y))))
  | .nand p q =>
      zfApply fn (ZFSet.pair (ZFSet.zfNat 2)
        (zfApply fn (ZFSet.pair (p.enum fn) (q.enum fn))))
  | .forall' p =>
      zfApply fn (ZFSet.pair (ZFSet.zfNat 3) (p.enum fn))

/-- Gödel-numbering enumeration `enum(fn, p)` on internalized formulae (`§9.2`). -/
noncomputable def zfEnum (fn p : ZFSet.{u}) : ZFSet.{u} :=
  (ofZFSet p).enum fn

/-- Enumeration equation for `zfMember` (`§9.2`). -/
@[simp] theorem zfEnum_member {fn x y : ZFSet.{u}}
    (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) :
    zfEnum fn (zfMember x y) =
      zfApply fn (ZFSet.pair ∅ (zfApply fn (ZFSet.pair x y))) := by
  obtain ⟨m, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨n, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  rw [zfEnum, ← ZFFormula.toZFSet_member, ofZFSet_toZFSet, ZFFormula.enum, ZFSet.zfNat_zero]

/-- Enumeration equation for `zfEqual` (`§9.2`). -/
@[simp] theorem zfEnum_equal {fn x y : ZFSet.{u}}
    (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) :
    zfEnum fn (zfEqual x y) =
      zfApply fn (ZFSet.pair (ZFSet.zfNat 1) (zfApply fn (ZFSet.pair x y))) := by
  obtain ⟨m, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨n, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  rw [zfEnum, ← ZFFormula.toZFSet_equal, ofZFSet_toZFSet, ZFFormula.enum]

/-- Enumeration equation for `zfNand` (`§9.2`). -/
@[simp] theorem zfEnum_nand {fn p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfEnum fn (zfNand p q) =
      zfApply fn (ZFSet.pair (ZFSet.zfNat 2)
        (zfApply fn (ZFSet.pair (zfEnum fn p) (zfEnum fn q)))) := by
  obtain ⟨p', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  obtain ⟨q', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hq
  rw [zfEnum, ← ZFFormula.toZFSet_nand, ofZFSet_toZFSet, ZFFormula.enum, zfEnum, zfEnum,
    ofZFSet_toZFSet, ofZFSet_toZFSet]

/-- Enumeration equation for `zfForall` (`§9.2`). -/
@[simp] theorem zfEnum_forall {fn p : ZFSet.{u}} (hp : p ∈ zfFormula) :
    zfEnum fn (zfForall p) =
      zfApply fn (ZFSet.pair (zfSucc (ZFSet.zfNat 2)) (zfEnum fn p)) := by
  obtain ⟨p', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  rw [zfEnum, ← ZFFormula.toZFSet_forall, ofZFSet_toZFSet, ZFFormula.enum, zfEnum,
    ofZFSet_toZFSet, zfSucc_zfNat]

private lemma zfEnum_aux_mem_omega {fn : ZFSet.{u}} (hfn : IsNatTimesNat fn) :
    ∀ q : ZFFormula, q.enum fn ∈ (ZFSet.omega : ZFSet.{u})
  | .member x y =>
    (hfn _ (ZFSet.zfNat_mem_omega 0) _
      (hfn _ (ZFSet.zfNat_mem_omega x) _ (ZFSet.zfNat_mem_omega y)).1).1
  | .equal x y =>
    (hfn _ (ZFSet.zfNat_mem_omega 1) _
      (hfn _ (ZFSet.zfNat_mem_omega x) _ (ZFSet.zfNat_mem_omega y)).1).1
  | .nand p q =>
    (hfn _ (ZFSet.zfNat_mem_omega 2) _
      (hfn _ (zfEnum_aux_mem_omega hfn p) _ (zfEnum_aux_mem_omega hfn q)).1).1
  | .forall' p =>
    (hfn _ (ZFSet.zfNat_mem_omega 3) _ (zfEnum_aux_mem_omega hfn p)).1

/-- Under `IsNatTimesNat fn`, `zfEnum fn p` always lies in `ω` (`§9.2`). -/
theorem zfEnum_mem_omega {fn : ZFSet.{u}} (hfn : IsNatTimesNat fn) (p : ZFSet.{u}) :
    zfEnum fn p ∈ (ZFSet.omega : ZFSet.{u}) :=
  zfEnum_aux_mem_omega hfn (ofZFSet p)

private lemma zfEnum_aux_inj {fn : ZFSet.{u}} (hfn : IsNatTimesNat fn) :
    ∀ p q : ZFFormula, p.enum fn = q.enum fn → p = q := by
  intro p
  induction p with
  | member x y =>
    intro q heq
    have hxy := (hfn _ (ZFSet.zfNat_mem_omega x) _ (ZFSet.zfNat_mem_omega y)).1
    cases q with
    | member x' y' =>
      have hxy' := (hfn _ (ZFSet.zfNat_mem_omega x') _ (ZFSet.zfNat_mem_omega y')).1
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 0) _ hxy).2 _ (ZFSet.zfNat_mem_omega 0) _ hxy' heq
      have h2 := (hfn _ (ZFSet.zfNat_mem_omega x) _ (ZFSet.zfNat_mem_omega y)).2
        _ (ZFSet.zfNat_mem_omega x') _ (ZFSet.zfNat_mem_omega y') h1.2
      rw [ZFSet.zfNat_injective h2.1, ZFSet.zfNat_injective h2.2]
    | equal x' y' =>
      have hxy' := (hfn _ (ZFSet.zfNat_mem_omega x') _ (ZFSet.zfNat_mem_omega y')).1
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 0) _ hxy).2 _ (ZFSet.zfNat_mem_omega 1) _ hxy' heq
      exact (Nat.zero_ne_one (ZFSet.zfNat_injective h1.1)).elim
    | nand p' q' =>
      have hpq' := (hfn _ (zfEnum_aux_mem_omega hfn p') _ (zfEnum_aux_mem_omega hfn q')).1
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 0) _ hxy).2 _ (ZFSet.zfNat_mem_omega 2) _ hpq' heq
      exact (by decide : (0 : ℕ) ≠ 2).elim (ZFSet.zfNat_injective h1.1)
    | forall' p' =>
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 0) _ hxy).2
        _ (ZFSet.zfNat_mem_omega 3) _ (zfEnum_aux_mem_omega hfn p') heq
      exact (by decide : (0 : ℕ) ≠ 3).elim (ZFSet.zfNat_injective h1.1)
  | equal x y =>
    intro q heq
    have hxy := (hfn _ (ZFSet.zfNat_mem_omega x) _ (ZFSet.zfNat_mem_omega y)).1
    cases q with
    | member x' y' =>
      have hxy' := (hfn _ (ZFSet.zfNat_mem_omega x') _ (ZFSet.zfNat_mem_omega y')).1
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 1) _ hxy).2 _ (ZFSet.zfNat_mem_omega 0) _ hxy' heq
      exact (Nat.one_ne_zero (ZFSet.zfNat_injective h1.1)).elim
    | equal x' y' =>
      have hxy' := (hfn _ (ZFSet.zfNat_mem_omega x') _ (ZFSet.zfNat_mem_omega y')).1
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 1) _ hxy).2 _ (ZFSet.zfNat_mem_omega 1) _ hxy' heq
      have h2 := (hfn _ (ZFSet.zfNat_mem_omega x) _ (ZFSet.zfNat_mem_omega y)).2
        _ (ZFSet.zfNat_mem_omega x') _ (ZFSet.zfNat_mem_omega y') h1.2
      rw [ZFSet.zfNat_injective h2.1, ZFSet.zfNat_injective h2.2]
    | nand p' q' =>
      have hpq' := (hfn _ (zfEnum_aux_mem_omega hfn p') _ (zfEnum_aux_mem_omega hfn q')).1
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 1) _ hxy).2 _ (ZFSet.zfNat_mem_omega 2) _ hpq' heq
      exact (by decide : (1 : ℕ) ≠ 2).elim (ZFSet.zfNat_injective h1.1)
    | forall' p' =>
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 1) _ hxy).2
        _ (ZFSet.zfNat_mem_omega 3) _ (zfEnum_aux_mem_omega hfn p') heq
      exact (by decide : (1 : ℕ) ≠ 3).elim (ZFSet.zfNat_injective h1.1)
  | nand p₁ p₂ ih₁ ih₂ =>
    intro q heq
    have hpq := (hfn _ (zfEnum_aux_mem_omega hfn p₁) _ (zfEnum_aux_mem_omega hfn p₂)).1
    cases q with
    | member x' y' =>
      have hxy' := (hfn _ (ZFSet.zfNat_mem_omega x') _ (ZFSet.zfNat_mem_omega y')).1
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 2) _ hpq).2 _ (ZFSet.zfNat_mem_omega 0) _ hxy' heq
      exact (by decide : (2 : ℕ) ≠ 0).elim (ZFSet.zfNat_injective h1.1)
    | equal x' y' =>
      have hxy' := (hfn _ (ZFSet.zfNat_mem_omega x') _ (ZFSet.zfNat_mem_omega y')).1
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 2) _ hpq).2 _ (ZFSet.zfNat_mem_omega 1) _ hxy' heq
      exact (by decide : (2 : ℕ) ≠ 1).elim (ZFSet.zfNat_injective h1.1)
    | nand q₁ q₂ =>
      have hpq' := (hfn _ (zfEnum_aux_mem_omega hfn q₁) _ (zfEnum_aux_mem_omega hfn q₂)).1
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 2) _ hpq).2 _ (ZFSet.zfNat_mem_omega 2) _ hpq' heq
      have h2 := (hfn _ (zfEnum_aux_mem_omega hfn p₁) _ (zfEnum_aux_mem_omega hfn p₂)).2
        _ (zfEnum_aux_mem_omega hfn q₁) _ (zfEnum_aux_mem_omega hfn q₂) h1.2
      rw [ih₁ q₁ h2.1, ih₂ q₂ h2.2]
    | forall' q' =>
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 2) _ hpq).2
        _ (ZFSet.zfNat_mem_omega 3) _ (zfEnum_aux_mem_omega hfn q') heq
      exact (by decide : (2 : ℕ) ≠ 3).elim (ZFSet.zfNat_injective h1.1)
  | forall' p₁ ih =>
    intro q heq
    have hp1 := zfEnum_aux_mem_omega hfn p₁
    cases q with
    | member x' y' =>
      have hxy' := (hfn _ (ZFSet.zfNat_mem_omega x') _ (ZFSet.zfNat_mem_omega y')).1
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 3) _ hp1).2 _ (ZFSet.zfNat_mem_omega 0) _ hxy' heq
      exact (by decide : (3 : ℕ) ≠ 0).elim (ZFSet.zfNat_injective h1.1)
    | equal x' y' =>
      have hxy' := (hfn _ (ZFSet.zfNat_mem_omega x') _ (ZFSet.zfNat_mem_omega y')).1
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 3) _ hp1).2 _ (ZFSet.zfNat_mem_omega 1) _ hxy' heq
      exact (by decide : (3 : ℕ) ≠ 1).elim (ZFSet.zfNat_injective h1.1)
    | nand q₁ q₂ =>
      have hpq' := (hfn _ (zfEnum_aux_mem_omega hfn q₁) _ (zfEnum_aux_mem_omega hfn q₂)).1
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 3) _ hp1).2 _ (ZFSet.zfNat_mem_omega 2) _ hpq' heq
      exact (by decide : (3 : ℕ) ≠ 2).elim (ZFSet.zfNat_injective h1.1)
    | forall' q₁ =>
      have h1 := (hfn _ (ZFSet.zfNat_mem_omega 3) _ hp1).2
        _ (ZFSet.zfNat_mem_omega 3) _ (zfEnum_aux_mem_omega hfn q₁) heq
      rw [ih q₁ h1.2]

/-- `zfEnum fn` is injective on `zfFormula` when `IsNatTimesNat fn` (`§9.2`). -/
theorem zfEnum_inj {fn : ZFSet.{u}} (hfn : IsNatTimesNat fn) :
    ∀ p ∈ zfFormula, ∀ q ∈ zfFormula, zfEnum fn p = zfEnum fn q → p = q := by
  intro p hp q hq heq
  obtain ⟨p', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  obtain ⟨q', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hq
  rw [zfEnum, zfEnum, ofZFSet_toZFSet, ofZFSet_toZFSet] at heq
  rw [zfEnum_aux_inj hfn p' q' heq]

/-- Measure-induced strict ordering `measure(A, m) = {⟨x, y⟩ ∈ A × A | m x ∈ m y}` (`§9.2`,
`§9.3`). -/
def zfMeasure (A : ZFSet.{u}) (m : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  (A.prod A).sep fun p ↦ ∃ x y : ZFSet.{u}, p = ZFSet.pair x y ∧ m x ∈ m y

/-- Pair membership characterization for `zfMeasure A m` (`§9.2`). -/
@[simp] theorem pair_mem_zfMeasure_iff {A x y : ZFSet.{u}} {m : ZFSet.{u} → ZFSet.{u}} :
    ZFSet.pair x y ∈ zfMeasure A m ↔ x ∈ A ∧ y ∈ A ∧ m x ∈ m y := by
  rw [zfMeasure, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨⟨hx, hy⟩, x', y', heq, hlt⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨hx, hy, hlt⟩
  · rintro ⟨hx, hy, hlt⟩
    exact ⟨⟨hx, hy⟩, x, y, rfl, hlt⟩

/-- Any measure relation `zfMeasure A m` is well-founded on `A` by `ZFSet.mem_wf` (`§9.2`). -/
theorem zfWellfoundedOn_zfMeasure (A : ZFSet.{u}) (m : ZFSet.{u} → ZFSet.{u}) :
    zfWellfoundedOn A (zfMeasure A m) := by
  intro X hXne hXA
  obtain ⟨x₀, hx₀⟩ := (ZFSet.eq_empty_or_nonempty X).resolve_left hXne
  obtain ⟨k, ⟨y, hyX, rfl⟩, hmin⟩ := ZFSet.mem_wf.has_min
    {k : ZFSet.{u} | ∃ x ∈ X, k = m x} ⟨m x₀, x₀, hx₀, rfl⟩
  refine ⟨y, hyX, fun ⟨z, hzX, hzy⟩ ↦ ?_⟩
  rw [pair_mem_zfMeasure_iff] at hzy
  exact hmin (m z) ⟨z, hzX, rfl⟩ hzy.2.2

/-- If `m` is an injection from `A` into ordinals, `zfMeasure A m` well-orders `A` (`§9.2`,
`§9.3`). -/
theorem zfWellOrd_zfMeasure {A : ZFSet.{u}} {m : ZFSet.{u} → ZFSet.{u}}
    (hord : ∀ x ∈ A, (m x).IsOrdinal) (hinj : ∀ x ∈ A, ∀ y ∈ A, m x = m y → x = y) :
    zfWellOrd A (zfMeasure A m) := by
  refine ⟨fun x _ y _ z hz hxy hyz ↦ ?_, fun x hx y hy ↦ ?_, zfWellfoundedOn_zfMeasure A m⟩
  · rw [pair_mem_zfMeasure_iff] at hxy hyz ⊢
    exact ⟨hxy.1, hyz.2.1, (hord z hz).isTransitive.mem_trans hxy.2.2 hyz.2.2⟩
  · rcases (hord x hx).mem_trichotomous (hord y hy) with hlt | heq | hgt
    · exact Or.inl (pair_mem_zfMeasure_iff.mpr ⟨hx, hy, hlt⟩)
    · exact Or.inr (Or.inl (hinj x hx y hy heq))
    · exact Or.inr (Or.inr (pair_mem_zfMeasure_iff.mpr ⟨hy, hx, hgt⟩))

/-- Under `IsNatTimesNat fn`, `zfMeasure zfFormula (zfEnum fn)` well-orders `zfFormula` (`§9.2`). -/
theorem zfWellOrd_zfEnum {fn : ZFSet.{u}} (hfn : IsNatTimesNat fn) :
    zfWellOrd zfFormula (zfMeasure zfFormula (zfEnum fn)) :=
  zfWellOrd_zfMeasure (fun p _ ↦ ZFSet.isOrdinal_omega.mem (zfEnum_mem_omega hfn p))
    (zfEnum_inj hfn)

end FormulaWellOrdering

/-! ### 3. Well-ordering on `dPow A` (`§9.3`) -/

section DPowWellOrdering

/-- Lexicographic product relation `rmult(A, r, B, s)` on `A × B` (`§9.3`). -/
def zfRmult (A r B s : ZFSet.{u}) : ZFSet.{u} :=
  ((A.prod B).prod (A.prod B)).sep fun z ↦
    ∃ a' b' a b : ZFSet.{u},
      z = ZFSet.pair (ZFSet.pair a' b') (ZFSet.pair a b) ∧
      (ZFSet.pair a' a ∈ r ∨ (a' = a ∧ ZFSet.pair b' b ∈ s))

/-- Pair membership characterization for `zfRmult A r B s` (`§9.3`). -/
@[simp] theorem pair_mem_zfRmult_iff {A r B s a' b' a b : ZFSet.{u}} :
    ZFSet.pair (ZFSet.pair a' b') (ZFSet.pair a b) ∈ zfRmult A r B s ↔
      a' ∈ A ∧ b' ∈ B ∧ a ∈ A ∧ b ∈ B ∧
      (ZFSet.pair a' a ∈ r ∨ (a' = a ∧ ZFSet.pair b' b ∈ s)) := by
  rw [zfRmult, ZFSet.mem_sep, ZFSet.pair_mem_prod, ZFSet.pair_mem_prod, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨⟨⟨ha', hb'⟩, ha, hb⟩, u', v', u, v, heq, hrel⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.mp heq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h1
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h2
    exact ⟨ha', hb', ha, hb, hrel⟩
  · rintro ⟨ha', hb', ha, hb, hrel⟩
    exact ⟨⟨⟨ha', hb'⟩, ha, hb⟩, a', b', a, b, rfl, hrel⟩

/-- The lexicographic product `zfRmult A r B s` of two well-orderings well-orders `A × B`
(`§9.3`). -/
theorem zfWellOrd_zfRmult {A r B s : ZFSet.{u}} (hA : zfWellOrd A r) (hB : zfWellOrd B s) :
    zfWellOrd (A.prod B) (zfRmult A r B s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h12 h23
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := ZFSet.mem_prod.mp hp₁
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := ZFSet.mem_prod.mp hp₂
    obtain ⟨a₃, ha₃, b₃, hb₃, rfl⟩ := ZFSet.mem_prod.mp hp₃
    rw [pair_mem_zfRmult_iff] at h12 h23 ⊢
    refine ⟨ha₁, hb₁, ha₃, hb₃, ?_⟩
    rcases h12.2.2.2.2 with ha12 | ⟨rfl, hb12⟩
    · rcases h23.2.2.2.2 with ha23 | ⟨rfl, _⟩
      · exact Or.inl (hA.1 a₁ ha₁ a₂ ha₂ a₃ ha₃ ha12 ha23)
      · exact Or.inl ha12
    · rcases h23.2.2.2.2 with ha23 | ⟨rfl, hb23⟩
      · exact Or.inl ha23
      · exact Or.inr ⟨rfl, hB.1 b₁ hb₁ b₂ hb₂ b₃ hb₃ hb12 hb23⟩
  · intro p₁ hp₁ p₂ hp₂
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := ZFSet.mem_prod.mp hp₁
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := ZFSet.mem_prod.mp hp₂
    rcases hA.2.1 a₁ ha₁ a₂ ha₂ with ha12 | rfl | ha21
    · exact Or.inl (pair_mem_zfRmult_iff.mpr ⟨ha₁, hb₁, ha₂, hb₂, Or.inl ha12⟩)
    · rcases hB.2.1 b₁ hb₁ b₂ hb₂ with hb12 | rfl | hb21
      · exact Or.inl (pair_mem_zfRmult_iff.mpr ⟨ha₁, hb₁, ha₁, hb₂, Or.inr ⟨rfl, hb12⟩⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (pair_mem_zfRmult_iff.mpr ⟨ha₁, hb₂, ha₁, hb₁, Or.inr ⟨rfl, hb21⟩⟩))
    · exact Or.inr (Or.inr (pair_mem_zfRmult_iff.mpr ⟨ha₂, hb₂, ha₁, hb₁, Or.inl ha21⟩))
  · rw [zfWellfoundedOn_iff_wellFounded]
    have wfa : WellFounded (fun x y : A ↦ ZFSet.pair x.1 y.1 ∈ r) :=
      zfWellfoundedOn_iff_wellFounded.mp hA.2.2
    have wfb : WellFounded (fun x y : B ↦ ZFSet.pair x.1 y.1 ∈ s) :=
      zfWellfoundedOn_iff_wellFounded.mp hB.2.2
    refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hp
    suffices ∀ (x : A) (y : B),
        Acc (fun u v : A.prod B ↦ ZFSet.pair u.1 v.1 ∈ zfRmult A r B s)
          ⟨ZFSet.pair x.1 y.1, ZFSet.pair_mem_prod.mpr ⟨x.2, y.2⟩⟩ from
      this ⟨a, ha⟩ ⟨b, hb⟩
    intro x
    induction x using wfa.induction with
    | h x ihx =>
      intro y
      induction y using wfb.induction with
      | h y ihy =>
        refine Acc.intro _ fun ⟨q, hq⟩ hlt ↦ ?_
        obtain ⟨a', ha', b', hb', rfl⟩ := ZFSet.mem_prod.mp hq
        rw [pair_mem_zfRmult_iff] at hlt
        rcases hlt.2.2.2.2 with haa | ⟨heq, hbb⟩
        · exact ihx ⟨a', ha'⟩ haa ⟨b', hb'⟩
        · have hsub : (⟨a', ha'⟩ : A) = x := Subtype.ext heq
          rw [Subtype.mk_eq_mk] at hsub
          subst hsub
          exact ihy ⟨b', hb'⟩ hbb

/-- Canonical order-isomorphism `ordermap(A, r)` mapping `(A, r)` onto `zfOrdertype A r` when
`zfWellOrd A r` holds, else `∅` (`§9.3`). -/
noncomputable def zfOrdermap (A r : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ f : ZFSet.{u}, ZFSet.IsZFOrdRelIso f (zfOrdertype A r) A r then
    zfConverse (Classical.choose h)
  else ∅

private lemma exists_zfOrdermap_iso {A r : ZFSet.{u}} (hwo : zfWellOrd A r) :
    ∃ f : ZFSet.{u}, ZFSet.IsZFOrdRelIso f (zfOrdertype A r) A r ∧
      zfOrdermap A r = zfConverse f := by
  classical
  unfold zfOrdermap
  split_ifs with hex
  · exact ⟨Classical.choose hex, Classical.choose_spec hex, rfl⟩
  · exact (hex (exists_isZFOrdRelIso_zfOrdertype hwo)).elim

/-- When `zfWellOrd A r`, `zfOrdermap A r` is a function from `A` to `zfOrdertype A r` (`§9.3`). -/
theorem zfOrdermap_isFunc {A r : ZFSet.{u}} (hwo : zfWellOrd A r) :
    ZFSet.IsFunc A (zfOrdertype A r) (zfOrdermap A r) := by
  obtain ⟨f, hf, hmap⟩ := exists_zfOrdermap_iso hwo
  have hbij := hf.isZFBijection
  rw [hmap]
  refine ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨u, v, rfl, hpf⟩ := mem_zfConverse_iff.mp hp
    obtain ⟨hu, hv⟩ := ZFSet.pair_mem_prod.mp (hf.2.1.1 hpf)
    exact ZFSet.pair_mem_prod.mpr ⟨hv, hu⟩
  · obtain ⟨u, hu, huf⟩ := hf.2.2.1 x hx
    refine ⟨u, pair_mem_zfConverse_iff.mpr huf, fun u' hu' ↦ ?_⟩
    have huf' := pair_mem_zfConverse_iff.mp hu'
    have hu'ord := (ZFSet.pair_mem_prod.mp (hf.2.1.1 huf')).1
    exact hbij.2.1 u' hu'ord u hu x huf' huf

/-- Every image `zfApply (zfOrdermap A r) x` (`x ∈ A`) lies in `zfOrdertype A r` (`§9.3`). -/
theorem zfApply_zfOrdermap_mem {A r x : ZFSet.{u}} (hwo : zfWellOrd A r) (hx : x ∈ A) :
    zfApply (zfOrdermap A r) x ∈ zfOrdertype A r :=
  (pair_zfApply_mem_of_isFunc (zfOrdermap_isFunc hwo) hx).2

/-- `zfOrdermap A r` is an order-isomorphism and injection from `(A, r)` into `zfOrdertype A r`
(`§9.3`). -/
theorem orderIso_zfOrdermap {A r : ZFSet.{u}} (hwo : zfWellOrd A r) :
    (∀ x ∈ A, ∀ y ∈ A,
      (ZFSet.pair x y ∈ r ↔ zfApply (zfOrdermap A r) x ∈ zfApply (zfOrdermap A r) y)) ∧
    (∀ x ∈ A, ∀ y ∈ A,
      zfApply (zfOrdermap A r) x = zfApply (zfOrdermap A r) y → x = y) := by
  obtain ⟨f, hf, hmap⟩ := exists_zfOrdermap_iso hwo
  have hfunc := zfOrdermap_isFunc hwo
  have hmem_f : ∀ {x}, x ∈ A →
      zfApply (zfOrdermap A r) x ∈ zfOrdertype A r ∧
        ZFSet.pair (zfApply (zfOrdermap A r) x) x ∈ f := fun {x} hx ↦ by
    have hp := pair_zfApply_mem_of_isFunc hfunc hx
    rw [hmap, pair_mem_zfConverse_iff] at hp
    rw [hmap]
    exact ⟨hp.2, hp.1⟩
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy heq ↦ ?_⟩
  · obtain ⟨hux, hfx⟩ := hmem_f hx
    obtain ⟨huy, hfy⟩ := hmem_f hy
    exact (hf.2.2.2 _ hux _ huy x hx y hy hfx hfy).symm
  · obtain ⟨hux, hfx⟩ := hmem_f hx
    obtain ⟨_, hfy⟩ := hmem_f hy
    rw [← heq] at hfy
    exact (hf.2.1.2 _ hux).unique hfx hfy

/-- Well-ordering `env_form_r(fn, r, A)` on `zfList A × zfFormula` (`§9.3`). -/
noncomputable def envFormR (fn r A : ZFSet.{u}) : ZFSet.{u} :=
  zfRmult (zfList A) (rlist A r) zfFormula (zfMeasure zfFormula (zfEnum fn))

/-- `envFormR fn r A` well-orders `zfList A × zfFormula` whenever `r` well-orders `A` (`§9.3`). -/
theorem zfWellOrd_envFormR {fn r A : ZFSet.{u}} (hfn : IsNatTimesNat fn) (hwo : zfWellOrd A r) :
    zfWellOrd ((zfList A).prod zfFormula) (envFormR fn r A) :=
  zfWellOrd_zfRmult (zfWellOrd_rlist hwo) (zfWellOrd_zfEnum hfn)

/-- Order-type map `env_form_map(fn, r, A, z)` from `zfList A × zfFormula` to ordinals (`§9.3`).
-/
noncomputable def envFormMap (fn r A z : ZFSet.{u}) : ZFSet.{u} :=
  zfApply (zfOrdermap ((zfList A).prod zfFormula) (envFormR fn r A)) z

/-- `dPowOrd fn r A X k` holds when `k` is the ordinal code of some defining pair `(env, p)` for
`X ∈ dPow A` (`§9.3`). -/
def dPowOrd (fn r A X k : ZFSet.{u}) : Prop :=
  ∃ env ∈ zfList A, ∃ p ∈ zfFormula,
    zfArity p ⊆ zfSucc (zfLength env) ∧
    X = A.sep (fun x ↦ zfSats A p (zfCons x env)) ∧
    envFormMap fn r A (ZFSet.pair env p) = k

/-- Least ordinal `dPowLeast fn r A X` defining `X` (`μ k. dPowOrd fn r A X k`), defaulting to
`∅` (`§9.3`). -/
noncomputable def dPowLeast (fn r A X : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ α : Ordinal.{u}, dPowOrd fn r A X α.toZFSet then
    (sInf {α : Ordinal.{u} | dPowOrd fn r A X α.toZFSet}).toZFSet
  else ∅

/-- `dPowLeast fn r A X` is always a von Neumann ordinal (`§9.3`). -/
theorem isOrdinal_dPowLeast (fn r A X : ZFSet.{u}) : (dPowLeast fn r A X).IsOrdinal := by
  classical
  unfold dPowLeast
  split_ifs
  · exact ZFSet.isOrdinal_toZFSet _
  · exact ZFSet.isOrdinal_empty

/-- An ordinal `k` defines at most one element of `dPow A` (`§9.3`). -/
theorem dPowOrd_unique {fn r A X Y k : ZFSet.{u}} (hfn : IsNatTimesNat fn)
    (hX : dPowOrd fn r A X k) (hY : dPowOrd fn r A Y k) (hwo : zfWellOrd A r) :
    X = Y := by
  obtain ⟨env₁, henv₁, p₁, hp₁, _, rfl, hk₁⟩ := hX
  obtain ⟨env₂, henv₂, p₂, hp₂, _, rfl, hk₂⟩ := hY
  have hinj := (orderIso_zfOrdermap (zfWellOrd_envFormR hfn hwo)).2
  have heq := hinj (ZFSet.pair env₁ p₁) (ZFSet.pair_mem_prod.mpr ⟨henv₁, hp₁⟩)
    (ZFSet.pair env₂ p₂) (ZFSet.pair_mem_prod.mpr ⟨henv₂, hp₂⟩) (hk₁.trans hk₂.symm)
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
  rfl

/-- Every `X ∈ dPow A` is defined by its least ordinal code `dPowLeast fn r A X` (`§9.3`). -/
theorem dPowOrd_dPowLeast {fn r A X : ZFSet.{u}} (hfn : IsNatTimesNat fn)
    (hX : X ∈ dPow A) (hwo : zfWellOrd A r) :
    dPowOrd fn r A X (dPowLeast fn r A X) := by
  classical
  obtain ⟨_, env, henv, p, hp, har, hXeq⟩ := mem_dPow_iff.mp hX
  let k := envFormMap fn r A (ZFSet.pair env p)
  have hk_mem : k ∈ zfOrdertype ((zfList A).prod zfFormula) (envFormR fn r A) :=
    zfApply_zfOrdermap_mem (zfWellOrd_envFormR hfn hwo) (ZFSet.pair_mem_prod.mpr ⟨henv, hp⟩)
  have hk_ord : k.IsOrdinal := (isOrdinal_zfOrdertype _ _).mem hk_mem
  let S : Set Ordinal.{u} := {α : Ordinal.{u} | dPowOrd fn r A X α.toZFSet}
  have hex : S.Nonempty :=
    ⟨k.rank, env, henv, p, hp, har, hXeq, hk_ord.toZFSet_rank_eq.symm ▸ rfl⟩
  have hmem : dPowOrd fn r A X (sInf S).toZFSet := csInf_mem hex
  have hex' : ∃ α : Ordinal.{u}, dPowOrd fn r A X α.toZFSet := hex
  simpa only [dPowLeast, hex', ↓reduceDIte] using hmem

/-- Induced well-ordering `DPow_r(fn, r, A)` on `dPow A` via `dPowLeast` (`§9.3`). -/
noncomputable def dPowR (fn r A : ZFSet.{u}) : ZFSet.{u} :=
  zfMeasure (dPow A) (dPowLeast fn r A)

/-- If `r` well-orders `A` and `IsNatTimesNat fn`, then `dPowR fn r A` well-orders `dPow A`
(`§9.3`). -/
theorem zfWellOrd_dPow {fn r A : ZFSet.{u}} (hfn : IsNatTimesNat fn) (hwo : zfWellOrd A r) :
    zfWellOrd (dPow A) (dPowR fn r A) :=
  zfWellOrd_zfMeasure (fun X _ ↦ isOrdinal_dPowLeast fn r A X) fun _ hX _ hY heq ↦
    dPowOrd_unique hfn (dPowOrd_dPowLeast hfn hX hwo)
      (heq ▸ dPowOrd_dPowLeast hfn hY hwo) hwo

end DPowWellOrdering

/-! ### 4. Limit-stage well-ordering (`rlimit`, §9.4) -/

section LimitWellOrdering

/-- Limit-stage well-ordering `rlimit(i, r)` on `lSet i` using `L`-ranks (`§9.4`). -/
noncomputable def rlimit (i : ZFSet.{u}) (r : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if isLimitOrd i then
    ((lSet i).prod (lSet i)).sep fun z ↦
      ∃ x' x : ZFSet.{u}, z = ZFSet.pair x' x ∧
        (lrank x' ∈ lrank x ∨
          (lrank x' = lrank x ∧ ZFSet.pair x' x ∈ r (zfSucc (lrank x))))
  else ∅

/-- Pair membership characterization for `rlimit i r` when `isLimitOrd i` (`§9.4`). -/
theorem pair_mem_rlimit_iff {i x' x : ZFSet.{u}} {r : ZFSet.{u} → ZFSet.{u}}
    (hi : isLimitOrd i) :
    ZFSet.pair x' x ∈ rlimit i r ↔
      x' ∈ lSet i ∧ x ∈ lSet i ∧
      (lrank x' ∈ lrank x ∨ (lrank x' = lrank x ∧ ZFSet.pair x' x ∈ r (zfSucc (lrank x)))) := by
  classical
  simp only [rlimit, hi, ↓reduceIte, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨⟨hx', hx⟩, u', u, heq, hrel⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp heq
    exact ⟨hx', hx, hrel⟩
  · rintro ⟨hx', hx, hrel⟩
    exact ⟨⟨hx', hx⟩, x', x, rfl, hrel⟩

/-- If `i` is a limit ordinal and `r j` is linear on `lSet j` for every `j ∈ i`, then `rlimit i r`
is linear on `lSet i` (`§9.4`). -/
theorem zfLinearRel_rlimit {i : ZFSet.{u}} {r : ZFSet.{u} → ZFSet.{u}}
    (hi : isLimitOrd i) (hlin : ∀ j ∈ i, zfLinearRel (lSet j) (r j)) :
    zfLinearRel (lSet i) (rlimit i r) := by
  have hi_def := (isLimitOrd_def i).mp hi
  intro x hx y hy
  rcases (isOrdinal_lrank x).mem_trichotomous (isOrdinal_lrank y) with hlt | heq | hgt
  · exact Or.inl ((pair_mem_rlimit_iff hi).mpr ⟨hx, hy, Or.inl hlt⟩)
  · have hrkx_lt : lrank x ∈ i := lrank_lt_of_mem_lSet hi_def.1 hx
    have hs_mem : zfSucc (lrank x) ∈ i := hi_def.2.2 _ hrkx_lt
    have hx_s : x ∈ lSet (zfSucc (lrank x)) :=
      mem_lSet_succ_lrank (mem_lSet_iff_mem_lClass_and_lrank_lt hi_def.1 |>.mp hx).1
    have hy_s : y ∈ lSet (zfSucc (lrank x)) := by
      rw [heq]
      exact mem_lSet_succ_lrank (mem_lSet_iff_mem_lClass_and_lrank_lt hi_def.1 |>.mp hy).1
    rcases hlin _ hs_mem x hx_s y hy_s with hxy | rfl | hyx
    · exact Or.inl ((pair_mem_rlimit_iff hi).mpr ⟨hx, hy, Or.inr ⟨heq, heq ▸ hxy⟩⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((pair_mem_rlimit_iff hi).mpr ⟨hy, hx, Or.inr ⟨heq.symm, hyx⟩⟩))
  · exact Or.inr (Or.inr ((pair_mem_rlimit_iff hi).mpr ⟨hy, hx, Or.inl hgt⟩))

/-- If `i` is a limit ordinal and `r j` is transitive on `lSet j` for every `j ∈ i`, then
`rlimit i r` is transitive on `lSet i` (`§9.4`). -/
theorem zfTransRel_rlimit {i : ZFSet.{u}} {r : ZFSet.{u} → ZFSet.{u}}
    (hi : isLimitOrd i) (htr : ∀ j ∈ i, zfTransRel (lSet j) (r j)) :
    zfTransRel (lSet i) (rlimit i r) := by
  have hi_def := (isLimitOrd_def i).mp hi
  intro x hx y hy z hz hxy hyz
  rw [pair_mem_rlimit_iff hi] at hxy hyz ⊢
  refine ⟨hx, hz, ?_⟩
  rcases hxy.2.2 with h1 | ⟨heq1, h1⟩
  · rcases hyz.2.2 with h2 | ⟨heq2, _⟩
    · exact Or.inl ((isOrdinal_lrank z).isTransitive.mem_trans h1 h2)
    · exact Or.inl (heq2 ▸ h1)
  · rcases hyz.2.2 with h2 | ⟨heq2, h2⟩
    · exact Or.inl (heq1 ▸ h2)
    · have heq13 : lrank x = lrank z := heq1.trans heq2
      refine Or.inr ⟨heq13, ?_⟩
      have hs_mem : zfSucc (lrank z) ∈ i := hi_def.2.2 _ (lrank_lt_of_mem_lSet hi_def.1 hz)
      have hx_s : x ∈ lSet (zfSucc (lrank z)) := by
        rw [← heq13]
        exact mem_lSet_succ_lrank (mem_lSet_iff_mem_lClass_and_lrank_lt hi_def.1 |>.mp hx).1
      have hy_s : y ∈ lSet (zfSucc (lrank z)) := by
        rw [← heq2]
        exact mem_lSet_succ_lrank (mem_lSet_iff_mem_lClass_and_lrank_lt hi_def.1 |>.mp hy).1
      have hz_s : z ∈ lSet (zfSucc (lrank z)) :=
        mem_lSet_succ_lrank (mem_lSet_iff_mem_lClass_and_lrank_lt hi_def.1 |>.mp hz).1
      rw [heq2] at h1
      exact htr _ hs_mem x hx_s y hy_s z hz_s h1 h2

/-- If `i` is a limit ordinal and `r j` is well-founded on `lSet j` for every `j ∈ i`, then
`rlimit i r` is well-founded on `lSet i` (`§9.4`). -/
theorem zfWellfoundedOn_rlimit {i : ZFSet.{u}} {r : ZFSet.{u} → ZFSet.{u}}
    (hi : isLimitOrd i) (hwf : ∀ j ∈ i, zfWellfoundedOn (lSet j) (r j)) :
    zfWellfoundedOn (lSet i) (rlimit i r) := by
  have hi_def := (isLimitOrd_def i).mp hi
  intro X hXne hXsub
  obtain ⟨x₀, hx₀⟩ := (ZFSet.eq_empty_or_nonempty X).resolve_left hXne
  obtain ⟨k₀, ⟨y₀, hy₀X, rfl⟩, hmin_k⟩ := ZFSet.mem_wf.has_min
    {k : ZFSet.{u} | ∃ x ∈ X, k = lrank x} ⟨lrank x₀, x₀, hx₀, rfl⟩
  let k := lrank y₀
  let Y := X.sep fun x ↦ lrank x = k
  have hYne : Y ≠ ∅ := fun h0 ↦
    ZFSet.notMem_empty y₀ (h0 ▸ ZFSet.mem_sep.mpr ⟨hy₀X, rfl⟩)
  have hYsub : Y ⊆ lSet (zfSucc k) := fun x hxY ↦ by
    obtain ⟨hxX, hrx⟩ := ZFSet.mem_sep.mp hxY
    rw [← hrx]
    exact mem_lSet_succ_lrank
      ((mem_lSet_iff_mem_lClass_and_lrank_lt hi_def.1).mp (hXsub hxX)).1
  have hs_mem : zfSucc k ∈ i :=
    hi_def.2.2 k (lrank_lt_of_mem_lSet hi_def.1 (hXsub hy₀X))
  obtain ⟨y, hyY, hmin_y⟩ := hwf (zfSucc k) hs_mem Y hYne hYsub
  obtain ⟨hyX, hry⟩ := ZFSet.mem_sep.mp hyY
  refine ⟨y, hyX, fun ⟨z, hzX, hzy⟩ ↦ ?_⟩
  rw [pair_mem_rlimit_iff hi] at hzy
  rcases hzy.2.2 with hlt | ⟨heq, hrel⟩
  · rw [hry] at hlt
    exact hmin_k (lrank z) ⟨z, hzX, rfl⟩ hlt
  · have hzY : z ∈ Y := ZFSet.mem_sep.mpr ⟨hzX, heq.trans hry⟩
    exact hmin_y ⟨z, hzY, hry ▸ hrel⟩

/-- Limit-stage well-ordering theorem: if `i` is a limit ordinal and `r j` well-orders `lSet j` for
every `j ∈ i`, then `rlimit i r` well-orders `lSet i` (`§9.4`). -/
theorem zfWellOrd_rlimit {i : ZFSet.{u}} {r : ZFSet.{u} → ZFSet.{u}}
    (hi : isLimitOrd i) (hwo : ∀ j ∈ i, zfWellOrd (lSet j) (r j)) :
    zfWellOrd (lSet i) (rlimit i r) :=
  ⟨zfTransRel_rlimit hi fun j hj ↦ (hwo j hj).1,
    zfLinearRel_rlimit hi fun j hj ↦ (hwo j hj).2.1,
    zfWellfoundedOn_rlimit hi fun j hj ↦ (hwo j hj).2.2⟩

end LimitWellOrdering

/-! ### 5. Transfinite definition of `lR` and `V = L → AC` (§9.5) -/

section TransfiniteLAndAC

private lemma zfSucc_inj_of_eq {a b : ZFSet.{u}} (h : zfSucc a = zfSucc b) : a = b := by
  rcases mem_zfSucc_iff.mp (h ▸ mem_zfSucc_iff.mpr (Or.inl rfl)) with rfl | hab
  · rfl
  · rcases mem_zfSucc_iff.mp (h.symm ▸ mem_zfSucc_iff.mpr (Or.inl rfl)) with rfl | hba
    · rfl
    · exact (ZFSet.mem_asymm hab hba).elim

private lemma rlimit_congr {i : ZFSet.{u}} {r₁ r₂ : ZFSet.{u} → ZFSet.{u}}
    (hi : isLimitOrd i) (h : ∀ j ∈ i, r₁ j = r₂ j) : rlimit i r₁ = rlimit i r₂ := by
  ext z
  by_cases hpair : ∃ x' x : ZFSet.{u}, z = ZFSet.pair x' x
  · obtain ⟨x', x, rfl⟩ := hpair
    simp only [pair_mem_rlimit_iff hi]
    refine and_congr_right fun _ ↦ and_congr_right fun hx ↦ or_congr_right (and_congr_right ?_)
    intro _
    have hs : zfSucc (lrank x) ∈ i :=
      ((isLimitOrd_def i).mp hi).2.2 _ (lrank_lt_of_mem_lSet ((isLimitOrd_def i).mp hi).1 hx)
    rw [h _ hs]
  · classical
    simp only [rlimit, hi, ↓reduceIte, ZFSet.mem_sep]
    exact ⟨fun ⟨_, x', x, heq, _⟩ ↦ (hpair ⟨x', x, heq⟩).elim,
      fun ⟨_, x', x, heq, _⟩ ↦ (hpair ⟨x', x, heq⟩).elim⟩

/-- Transfinite well-ordering `L_r(fn, i)` of the constructible stage `lSet i` (`§9.5`). -/
noncomputable def lR (fn i : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact zfTransrec i fun x g ↦
    if x = ∅ then ∅
    else if h : ∃ j : ZFSet.{u}, x = zfSucc j then
      dPowR fn (zfApply g (Classical.choose h)) (lSet (Classical.choose h))
    else rlimit x (fun j ↦ zfApply g j)

/-- Base case `L_r(fn, ∅) = ∅` (`§9.5`). -/
@[simp] theorem lR_zero (fn : ZFSet.{u}) : lR fn ∅ = ∅ := by
  classical
  rw [lR, zfTransrec_eq]
  simp

/-- Successor case `L_r(fn, succ i) = dPowR fn (L_r(fn, i)) (lSet i)` (`§9.5`). -/
theorem lR_succ (fn i : ZFSet.{u}) :
    lR fn (zfSucc i) = dPowR fn (lR fn i) (lSet i) := by
  classical
  have hne : zfSucc i ≠ ∅ := fun h0 ↦
    ZFSet.notMem_empty i (h0 ▸ mem_zfSucc_iff.mpr (Or.inl rfl))
  have hex : ∃ j : ZFSet.{u}, zfSucc i = zfSucc j := ⟨i, rfl⟩
  have hch : Classical.choose hex = i := (zfSucc_inj_of_eq (Classical.choose_spec hex)).symm
  rw [lR, zfTransrec_eq]
  simp only [hne, ↓reduceIte, hex, ↓reduceDIte]
  rw [hch, zfApply_mkFn (mem_zfSucc_iff.mpr (Or.inl rfl))]
  rfl

/-- Limit case `isLimitOrd i → L_r(fn, i) = rlimit i (L_r fn)` (`§9.5`). -/
theorem lR_limit {i : ZFSet.{u}} (fn : ZFSet.{u}) (hi : isLimitOrd i) :
    lR fn i = rlimit i (lR fn) := by
  classical
  have hne : i ≠ ∅ := ((isLimitOrd_def i).mp hi).2.1
  have hnsucc : ¬ ∃ j : ZFSet.{u}, i = zfSucc j := by
    rintro ⟨j, rfl⟩
    exact ZFSet.mem_irrefl (zfSucc j) (((isLimitOrd_def (zfSucc j)).mp hi).2.2 j
      (mem_zfSucc_iff.mpr (Or.inl rfl)))
  rw [lR, zfTransrec_eq]
  simp only [hne, ↓reduceIte, hnsucc, ↓reduceDIte]
  refine rlimit_congr hi fun j hj ↦ ?_
  rw [zfApply_mkFn hj]
  rfl

/-- For every ordinal `i`, `lR fn i` well-orders `lSet i` under `IsNatTimesNat fn` (`§9.5`). -/
theorem zfWellOrd_lR {fn i : ZFSet.{u}} (hfn : IsNatTimesNat fn) (hi : i.IsOrdinal) :
    zfWellOrd (lSet i) (lR fn i) := by
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    by_cases h0 : i = ∅
    · subst h0
      rw [lSet_zero, lR_zero]
      exact ⟨fun x hx ↦ (ZFSet.notMem_empty x hx).elim,
        fun x hx ↦ (ZFSet.notMem_empty x hx).elim,
        fun X hXne hXsub ↦ (hXne (ZFSet.ext fun x ↦
          ⟨fun hx ↦ hXsub hx, fun hx ↦ (ZFSet.notMem_empty x hx).elim⟩)).elim⟩
    · by_cases hlim : isLimitOrd i
      · rw [lR_limit fn hlim]
        exact zfWellOrd_rlimit hlim fun j hj ↦ ih j hj (hi.mem hj)
      · have hsucc : isSuccOrd i := (isSuccOrd_def i).symm ▸ ⟨hi, h0, hlim⟩
        obtain ⟨_, j, hjOrd, rfl⟩ := isSuccOrd_iff_exists_succ.mp hsucc
        rw [lSet_succ hjOrd, lR_succ]
        exact zfWellOrd_dPow hfn (ih j (mem_zfSucc_iff.mpr (Or.inl rfl)) hjOrd)

/-- Every constructible stage `lSet i` (`i.IsOrdinal`) admits a well-ordering (`§9.5`). -/
theorem exists_wellOrd_lSet {i : ZFSet.{u}} (hi : i.IsOrdinal) :
    ∃ r : ZFSet.{u}, zfWellOrd (lSet i) r :=
  ⟨lR cantorPairZF i, zfWellOrd_lR isNatTimesNat_cantorPairZF hi⟩

/-- The axiom `V = L` (`∀ x, x ∈ lClass`, §9.5). -/
def VEqualsL : Prop :=
  ∀ x : ZFSet.{u}, x ∈ lClass

private lemma zfWellOrd_subset {A B r : ZFSet.{u}} (hsub : B ⊆ A) (hwo : zfWellOrd A r) :
    zfWellOrd B (r ∩ B.prod B) := by
  refine ⟨fun x hx y hy z hz hxy hyz ↦ ?_, fun x hx y hy ↦ ?_, fun X hXne hXB ↦ ?_⟩
  · rw [ZFSet.mem_inter] at hxy hyz ⊢
    exact ⟨hwo.1 x (hsub hx) y (hsub hy) z (hsub hz) hxy.1 hyz.1,
      ZFSet.pair_mem_prod.mpr ⟨hx, hz⟩⟩
  · rcases hwo.2.1 x (hsub hx) y (hsub hy) with hxy | rfl | hyx
    · exact Or.inl (ZFSet.mem_inter.mpr ⟨hxy, ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (ZFSet.mem_inter.mpr ⟨hyx, ZFSet.pair_mem_prod.mpr ⟨hy, hx⟩⟩))
  · obtain ⟨y, hyX, hmin⟩ := hwo.2.2 X hXne (hXB.trans hsub)
    exact ⟨y, hyX, fun ⟨z, hzX, hzy⟩ ↦ hmin ⟨z, hzX, (ZFSet.mem_inter.mp hzy).1⟩⟩

/-- Paulson's Theorem `AC` in `V_equals_L`: under `V = L`, every set admits a well-ordering
(`§9.5`). -/
theorem vEqualsL_implies_wellOrd (hVL : VEqualsL.{u}) (x : ZFSet.{u}) :
    ∃ r : ZFSet.{u}, zfWellOrd x r := by
  obtain ⟨i, hi, hxi⟩ := mem_lClass_iff.mp (hVL x)
  obtain ⟨r₀, hwo⟩ := exists_wellOrd_lSet hi
  exact ⟨r₀ ∩ x.prod x, zfWellOrd_subset ((isTransitive_lSet i).subset_of_mem hxi) hwo⟩

/-- Under `V = L`, the universe `Set.univ : ZFClass.{u}` satisfies `ZFClass.SatisfiesChoice`
(`§9.5`). -/
theorem vEqualsL_implies_satisfiesChoice (hVL : VEqualsL.{u}) :
    ZFClass.SatisfiesChoice (Set.univ : ZFClass.{u}) := by
  classical
  intro x _ hx0
  obtain ⟨r, hwo⟩ := vEqualsL_implies_wellOrd hVL (⋃₀ x)
  let g : ZFSet.{u} → ZFSet.{u} := fun a ↦
    if h : ∃ y ∈ a, ¬ ∃ z ∈ a, ZFSet.pair z y ∈ r then Classical.choose h else ∅
  have hg_mem : ∀ a ∈ x, g a ∈ a := by
    intro a hax
    have hane : a ≠ ∅ := fun h0 ↦ hx0 (h0 ▸ hax)
    have hasub : a ⊆ ⋃₀ x := fun y hya ↦ ZFSet.mem_sUnion.mpr ⟨a, hax, hya⟩
    have hex : ∃ y ∈ a, ¬ ∃ z ∈ a, ZFSet.pair z y ∈ r := hwo.2.2 a hane hasub
    simpa only [g, hex, ↓reduceDIte] using (Classical.choose_spec hex).1
  refine ⟨ZFSet.mkFn x g, Set.mem_univ _, isFunc_mkFn_local fun a hax ↦
    ZFSet.mem_sUnion.mpr ⟨a, hax, hg_mem a hax⟩, fun a hax y hyc ↦ ?_⟩
  rw [(ZFSet.pair_mem_mkFn_iff.mp hyc).2]
  exact hg_mem a hax

/-- Equivalence between Paulson's `VEqualsL` and `ZFSet.constructibleClass = Set.univ` (`§9.5`). -/
@[simp] theorem vEqualsL_iff_constructibleClass_eq_univ :
    VEqualsL.{u} ↔ ZFSet.constructibleClass.{u} = Set.univ := by
  rw [VEqualsL, lClass_eq_constructibleClass, Set.eq_univ_iff_forall]

/-- Under `ZFSet.constructibleClass = Set.univ`, every set admits a well-ordering (`§9.5`). -/
theorem wellOrd_of_constructibleClass_eq_univ
    (hVL : ZFSet.constructibleClass.{u} = Set.univ) (x : ZFSet.{u}) :
    ∃ r : ZFSet.{u}, zfWellOrd x r :=
  vEqualsL_implies_wellOrd (vEqualsL_iff_constructibleClass_eq_univ.mpr hVL) x

/-- Under `ZFSet.constructibleClass = Set.univ`, `Set.univ` satisfies Choice (`§9.5`). -/
theorem satisfiesChoice_of_constructibleClass_eq_univ
    (hVL : ZFSet.constructibleClass.{u} = Set.univ) :
    ZFClass.SatisfiesChoice (Set.univ : ZFClass.{u}) :=
  vEqualsL_implies_satisfiesChoice (vEqualsL_iff_constructibleClass_eq_univ.mpr hVL)

end TransfiniteLAndAC

end Papers.arxiv_2104_12674

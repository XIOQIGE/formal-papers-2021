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

public import Papers.arxiv_2104_12674.AbsolutenessBasics

/-!
# Internalized Lists, First-Order Formulae, and Satisfaction (`arxiv-2104.12674`, §5.1–§5.4)

This module formalizes Isabelle/ZF's set-level list and de Bruijn first-order formula encodings,
satisfaction, formula arity, and bound/free-variable renumbering (`§5.1–§5.4`).

## Main declarations

* Set-level lists (`§5.1`, `§7.2`): `zfNil`, `zfCons`, `listFunctor`, `listN`, `zfList`,
  `toZFList`, `listOfZF`, `zfLength`, `zfAppend`, `zfHd'`, `zfTl'`, `zfNth`,
  `zfNth_eq_zfHd'_iterate_zfTl'`.
* First-order formulae (`§5.1`, `§7.2`, `§7.6`): `ZFFormula`, `zfMember`, `zfEqual`, `zfNand`,
  `zfForall`, `zfNeg`, `zfAnd`, `zfOr`, `zfImplies`, `zfIff`, `zfExists`, `formulaFunctor`,
  `formulaN`, `zfFormula`, `ZFFormula.toZFSet`, `zfFormulaEquiv`, `zfDepth`.
* Satisfaction (`§5.2`): `zfBoolOfO`, `zfBoolAnd`, `zfBoolNot`, `zfSatisfies`, `zfSats`,
  `sats_member_iff`, `sats_equal_iff`, `sats_nand_iff`, `sats_forall_iff`, and derived connectives.
* Arity & renaming (`§5.3–§5.4`): `zfArity`, `sats_append_of_arity_le`, `incrVar`, `incrBv`,
  `incrBv1`, `sats_incrBv_append`, `arity_incrBv`, `sats_iterate_incrBv1`.

## Source correspondence

* Section 5.1–5.4 (`sec:defining-l`, `sec:sats`, `sec:renaming`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_12674

open ZFSet

universe u

/-! ### 1. Set-level lists on `ZFSet` -/

section ZFListOps

theorem zfNat_one_eq_singleton_empty : ZFSet.zfNat.{u} 1 = ({(∅ : ZFSet.{u})} : ZFSet.{u}) := by
  ext x
  simp [ZFSet.zfNat_succ, ZFSet.zfNat_zero]

theorem zfNat_mem_iff_lt {m n : ℕ} : ZFSet.zfNat.{u} m ∈ ZFSet.zfNat.{u} n ↔ m < n :=
  ZFSet.zfNat_mem_zfNat_iff

theorem zfNat_subset_iff_le {m n : ℕ} : ZFSet.zfNat.{u} m ⊆ ZFSet.zfNat.{u} n ↔ m ≤ n := by
  refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
  · by_contra hlt
    have hgt : n < m := Nat.lt_of_not_ge hlt
    have hmem : ZFSet.zfNat.{u} n ∈ ZFSet.zfNat.{u} n := h (zfNat_mem_iff_lt.mpr hgt)
    exact ZFSet.mem_irrefl _ hmem
  · obtain ⟨k, hk, rfl⟩ := ZFSet.mem_zfNat_iff.mp hx
    exact zfNat_mem_iff_lt.mpr (lt_of_lt_of_le hk h)

theorem zfNat_max (m n : ℕ) :
    ZFSet.zfNat.{u} (max m n) = ZFSet.zfNat.{u} m ∪ ZFSet.zfNat.{u} n := by
  ext x
  rw [ZFSet.mem_union]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := ZFSet.mem_zfNat_iff.mp hx
    rcases lt_max_iff.mp hk with hm | hn
    · exact Or.inl (zfNat_mem_iff_lt.mpr hm)
    · exact Or.inr (zfNat_mem_iff_lt.mpr hn)
  · rcases hx with hm | hn
    · obtain ⟨k, hk, rfl⟩ := ZFSet.mem_zfNat_iff.mp hm
      exact zfNat_mem_iff_lt.mpr (lt_of_lt_of_le hk (le_max_left m n))
    · obtain ⟨k, hk, rfl⟩ := ZFSet.mem_zfNat_iff.mp hn
      exact zfNat_mem_iff_lt.mpr (lt_of_lt_of_le hk (le_max_right m n))

theorem zfNat_exists_nat_of_mem_omega {n : ZFSet.{u}} (hn : n ∈ ZFSet.omega) :
    ∃ k : ℕ, n = ZFSet.zfNat.{u} k :=
  ZFSet.mem_omega_iff_exists_zfNat.mp hn

/-- Empty list `Nil = Inl(∅)` encoded in `{0} + A × list(A)`. -/
def zfNil : ZFSet.{u} :=
  zfInl ∅

/-- List cons `Cons(a, l) = Inr(⟨a, l⟩)` encoded in `{0} + A × list(A)`. -/
def zfCons (a l : ZFSet.{u}) : ZFSet.{u} :=
  zfInr (ZFSet.pair a l)

theorem zfNil_ne_zfCons (a l : ZFSet.{u}) : zfNil ≠ zfCons a l :=
  zfInl_ne_zfInr ∅ (ZFSet.pair a l)

@[simp] theorem zfCons_inj {a a' l l' : ZFSet.{u}} :
    zfCons a l = zfCons a' l' ↔ a = a' ∧ l = l' := by
  simp [zfCons]

/-- One-step list functor `X ↦ {∅} + A × X`. -/
noncomputable def listFunctor (A X : ZFSet.{u}) : ZFSet.{u} :=
  zfSum ({(∅ : ZFSet.{u})} : ZFSet.{u}) (A.prod X)

@[simp] theorem mem_listFunctor_iff {A X z : ZFSet.{u}} :
    z ∈ listFunctor A X ↔ z = zfNil ∨ ∃ a ∈ A, ∃ l ∈ X, z = zfCons a l := by
  rw [listFunctor, mem_zfSum_iff]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨p, hp, rfl⟩)
    · rw [ZFSet.mem_singleton.mp hu]
      exact Or.inl rfl
    · obtain ⟨a, ha, l, hl, rfl⟩ := ZFSet.mem_prod.mp hp
      exact Or.inr ⟨a, ha, l, hl, rfl⟩
  · rintro (rfl | ⟨a, ha, l, hl, rfl⟩)
    · exact Or.inl ⟨∅, ZFSet.mem_singleton.mpr rfl, rfl⟩
    · exact Or.inr ⟨ZFSet.pair a l, ZFSet.pair_mem_prod.mpr ⟨ha, hl⟩, rfl⟩

/-- Finite iteration `list_N(A, n) = (X ↦ {∅} + A × X)^n(∅)`. -/
noncomputable def listN (A : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => listFunctor A (listN A n)

@[simp] theorem listN_zero (A : ZFSet.{u}) : listN A 0 = ∅ := rfl

@[simp] theorem listN_succ (A : ZFSet.{u}) (n : ℕ) :
    listN A (n + 1) = listFunctor A (listN A n) := rfl

theorem listN_mono {A : ZFSet.{u}} {m n : ℕ} (h : m ≤ n) : listN A m ⊆ listN A n := by
  induction m generalizing n with
  | zero => exact ZFSet.empty_subset _
  | succ m ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le
      (Nat.zero_lt_succ m) h))
    intro z hz
    rcases mem_listFunctor_iff.mp hz with rfl | ⟨a, ha, l, hl, rfl⟩
    · exact mem_listFunctor_iff.mpr (Or.inl rfl)
    · exact mem_listFunctor_iff.mpr (Or.inr ⟨a, ha, l, ih (Nat.le_of_succ_le_succ h) hl, rfl⟩)

/-- Set of finite lists over `A`, `list(A) = ⋃ n : ℕ, listN A n`. -/
noncomputable def zfList (A : ZFSet.{u}) : ZFSet.{u} :=
  ⋃ n : ULift.{u} ℕ, listN A n.down

theorem mem_zfList_iff_exists_listN {A l : ZFSet.{u}} :
    l ∈ zfList A ↔ ∃ n : ℕ, l ∈ listN A n := by
  rw [zfList, ZFSet.mem_iUnion]
  exact ⟨fun ⟨⟨n⟩, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨⟨n⟩, hn⟩⟩

/-- Embed a Lean `List (ZFSet.{u})` as a `ZFSet.{u}` list. -/
def toZFList : List ZFSet.{u} → ZFSet.{u}
  | [] => zfNil
  | a :: xs => zfCons a (toZFList xs)

@[simp] theorem toZFList_nil : toZFList ([] : List ZFSet.{u}) = zfNil := rfl

@[simp] theorem toZFList_cons (a : ZFSet.{u}) (xs : List ZFSet.{u}) :
    toZFList (a :: xs) = zfCons a (toZFList xs) := rfl

theorem toZFList_injective : Function.Injective (toZFList : List ZFSet.{u} → ZFSet.{u}) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => exact (zfNil_ne_zfCons b (toZFList bs) h).elim
  | cons a as ih =>
    cases ys with
    | nil => exact (zfNil_ne_zfCons a (toZFList as) h.symm).elim
    | cons b bs =>
      obtain ⟨rfl, htail⟩ := zfCons_inj.mp h
      rw [ih htail]

@[simp] theorem toZFList_inj {xs ys : List ZFSet.{u}} :
    toZFList xs = toZFList ys ↔ xs = ys :=
  toZFList_injective.eq_iff

theorem toZFList_mem_listN {A : ZFSet.{u}} :
    ∀ (xs : List ZFSet.{u}), (∀ x ∈ xs, x ∈ A) → toZFList xs ∈ listN A (xs.length + 1)
  | [], _ => mem_listFunctor_iff.mpr (Or.inl rfl)
  | a :: xs, h =>
    mem_listFunctor_iff.mpr (Or.inr ⟨a, h a (by simp), toZFList xs,
      toZFList_mem_listN xs (fun x hx ↦ h x (by simp [hx])), rfl⟩)

theorem mem_listN_iff {A l : ZFSet.{u}} :
    ∀ {n : ℕ}, l ∈ listN A n ↔
      ∃ xs : List ZFSet.{u}, (∀ x ∈ xs, x ∈ A) ∧ xs.length < n ∧ l = toZFList xs
  | 0 => ⟨fun h ↦ (ZFSet.notMem_empty l h).elim, fun ⟨_, _, hlt, _⟩ ↦ (Nat.not_lt_zero _ hlt).elim⟩
  | n + 1 => by
    constructor
    · intro h
      rcases mem_listFunctor_iff.mp h with rfl | ⟨a, ha, l', hl', rfl⟩
      · exact ⟨[], by simp, Nat.zero_lt_succ n, rfl⟩
      · obtain ⟨xs, hxs, hlen, rfl⟩ := (mem_listN_iff (n := n)).mp hl'
        exact ⟨a :: xs, fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ ha) (hxs x),
          Nat.succ_lt_succ hlen, rfl⟩
    · rintro ⟨xs, hxs, hlen, rfl⟩
      exact listN_mono hlen (toZFList_mem_listN xs hxs)

theorem mem_zfList_iff_exists_list {A l : ZFSet.{u}} :
    l ∈ zfList A ↔ ∃ xs : List ZFSet.{u}, (∀ x ∈ xs, x ∈ A) ∧ l = toZFList xs := by
  rw [mem_zfList_iff_exists_listN]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨xs, hxs, _, rfl⟩ := mem_listN_iff.mp hn
    exact ⟨xs, hxs, rfl⟩
  · rintro ⟨xs, hxs, rfl⟩
    exact ⟨xs.length + 1, toZFList_mem_listN xs hxs⟩

theorem toZFList_mem_zfList {A : ZFSet.{u}} {xs : List ZFSet.{u}} (h : ∀ x ∈ xs, x ∈ A) :
    toZFList xs ∈ zfList A :=
  mem_zfList_iff_exists_list.mpr ⟨xs, h, rfl⟩

@[simp] theorem zfNil_mem_zfList (A : ZFSet.{u}) : zfNil ∈ zfList A :=
  toZFList_mem_zfList (xs := []) (by simp)

@[simp] theorem zfCons_mem_zfList_iff {A a l : ZFSet.{u}} :
    zfCons a l ∈ zfList A ↔ a ∈ A ∧ l ∈ zfList A := by
  rw [mem_zfList_iff_exists_list, mem_zfList_iff_exists_list]
  constructor
  · rintro ⟨xs, hxs, heq⟩
    cases xs with
    | nil => exact (zfNil_ne_zfCons a l heq.symm).elim
    | cons b bs =>
      obtain ⟨rfl, rfl⟩ := zfCons_inj.mp heq
      exact ⟨hxs a (by simp), bs, fun x hx ↦ hxs x (by simp [hx]), rfl⟩
  · rintro ⟨ha, xs, hxs, rfl⟩
    exact ⟨a :: xs, fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ ha) (hxs x), rfl⟩

theorem zfList_induction {A : ZFSet.{u}} {P : ZFSet.{u} → Prop}
    (hnil : P zfNil) (hcons : ∀ a ∈ A, ∀ l ∈ zfList A, P l → P (zfCons a l)) :
    ∀ l ∈ zfList A, P l := by
  intro l hl
  obtain ⟨xs, hxs, rfl⟩ := mem_zfList_iff_exists_list.mp hl
  clear hl
  induction xs with
  | nil => exact hnil
  | cons a as ih =>
    exact hcons a (hxs a (by simp)) (toZFList as)
      (toZFList_mem_zfList (fun x hx ↦ hxs x (by simp [hx])))
      (ih (fun x hx ↦ hxs x (by simp [hx])))

theorem toZFList_mem {M : ZFClass.{u}} [IsMTrivial M] {xs : List ZFSet.{u}}
    (hxs : ∀ x ∈ xs, x ∈ M) : toZFList xs ∈ M := by
  induction xs with
  | nil => exact pair_mem empty_mem empty_mem
  | cons a as ih =>
    exact pair_mem singleton_empty_mem
      (pair_mem (hxs a (by simp)) (ih fun x hx ↦ hxs x (by simp [hx])))

/-- Recover the underlying `List (ZFSet.{u})` when `l` is `toZFList xs`, defaulting to `[]`. -/
noncomputable def listOfZF (l : ZFSet.{u}) : List ZFSet.{u} := by
  classical
  exact if h : ∃ xs : List ZFSet.{u}, l = toZFList xs then Classical.choose h else []

@[simp] theorem listOfZF_toZFList (xs : List ZFSet.{u}) : listOfZF (toZFList xs) = xs := by
  classical
  have h : ∃ ys : List ZFSet.{u}, toZFList xs = toZFList ys := ⟨xs, rfl⟩
  simp only [listOfZF, h, ↓reduceDIte]
  exact toZFList_injective (Classical.choose_spec h).symm

/-- Length of a `ZFSet` list as a finite von Neumann ordinal (`ZFSet.zfNat`). -/
noncomputable def zfLength (l : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.zfNat (listOfZF l).length

@[simp] theorem zfLength_toZFList (xs : List ZFSet.{u}) :
    zfLength (toZFList xs) = ZFSet.zfNat xs.length := by
  simp [zfLength]

@[simp] theorem zfLength_zfNil : (zfLength.{u} zfNil) = ∅ := by
  simpa using zfLength_toZFList ([] : List ZFSet.{u})

@[simp] theorem zfLength_zfCons (a : ZFSet.{u}) {xs : List ZFSet.{u}} :
    zfLength (zfCons a (toZFList xs)) = zfSucc (zfLength (toZFList xs)) := by
  rw [← toZFList_cons, zfLength_toZFList, zfLength_toZFList, List.length_cons, zfSucc_zfNat]

theorem zfLength_mem_omega (l : ZFSet.{u}) : zfLength l ∈ (ZFSet.omega : ZFSet.{u}) :=
  ZFSet.zfNat_mem_omega _

/-- Concatenation `l₁ @ l₂` of `ZFSet` lists. -/
noncomputable def zfAppend (l₁ l₂ : ZFSet.{u}) : ZFSet.{u} :=
  (listOfZF l₁).foldr zfCons l₂

@[simp] theorem zfAppend_toZFList (xs ys : List ZFSet.{u}) :
    zfAppend (toZFList xs) (toZFList ys) = toZFList (xs ++ ys) := by
  rw [zfAppend, listOfZF_toZFList]
  induction xs with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem zfAppend_zfNil_left (l : ZFSet.{u}) : zfAppend zfNil l = l := by
  rw [zfAppend, ← toZFList_nil, listOfZF_toZFList]; rfl

theorem zfAppend_zfCons_left (a : ZFSet.{u}) (xs : List ZFSet.{u}) (l₂ : ZFSet.{u}) :
    zfAppend (zfCons a (toZFList xs)) l₂ = zfCons a (zfAppend (toZFList xs) l₂) := by
  rw [← toZFList_cons, zfAppend, listOfZF_toZFList, zfAppend, listOfZF_toZFList]
  rfl

theorem zfAppend_mem_zfList {A l₁ l₂ : ZFSet.{u}} (h₁ : l₁ ∈ zfList A) (h₂ : l₂ ∈ zfList A) :
    zfAppend l₁ l₂ ∈ zfList A := by
  obtain ⟨xs, hxs, rfl⟩ := mem_zfList_iff_exists_list.mp h₁
  obtain ⟨ys, hys, rfl⟩ := mem_zfList_iff_exists_list.mp h₂
  rw [zfAppend_toZFList]
  exact toZFList_mem_zfList fun x hx ↦ (List.mem_append.mp hx).elim (hxs x) (hys x)

/-- Extended head `hd'(x)`: `a` if `x = zfCons a l`, else `∅` (`§7.4`). -/
noncomputable def zfHd' (x : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if ∃ a l : ZFSet.{u}, x = zfCons a l then ZFSet.pairFst (ZFSet.pairSnd x) else ∅

/-- Extended tail `tl'(x)`: `l` if `x = zfCons a l`, else `∅` (`§7.4`). -/
noncomputable def zfTl' (x : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if ∃ a l : ZFSet.{u}, x = zfCons a l then ZFSet.pairSnd (ZFSet.pairSnd x) else ∅

@[simp] theorem zfHd'_zfCons (a l : ZFSet.{u}) : zfHd' (zfCons a l) = a := by
  classical
  simp [zfHd', zfCons, zfInr_def]

@[simp] theorem zfTl'_zfCons (a l : ZFSet.{u}) : zfTl' (zfCons a l) = l := by
  classical
  simp [zfTl', zfCons, zfInr_def]

@[simp] theorem zfHd'_zfNil : zfHd' (zfNil : ZFSet.{u}) = ∅ := by
  classical
  have h : ¬ ∃ a l : ZFSet.{u}, (zfNil : ZFSet.{u}) = zfCons a l := fun ⟨a, l, heq⟩ ↦
    zfNil_ne_zfCons a l heq
  simp [zfHd', h]

@[simp] theorem zfTl'_zfNil : zfTl' (zfNil : ZFSet.{u}) = ∅ := by
  classical
  have h : ¬ ∃ a l : ZFSet.{u}, (zfNil : ZFSet.{u}) = zfCons a l := fun ⟨a, l, heq⟩ ↦
    zfNil_ne_zfCons a l heq
  simp [zfTl', h]

@[simp] theorem zfHd'_empty : zfHd' (∅ : ZFSet.{u}) = ∅ := by
  classical
  have h : ¬ ∃ a l : ZFSet.{u}, (∅ : ZFSet.{u}) = zfCons a l := by
    rintro ⟨a, l, heq⟩
    exact ZFSet.pair_ne_empty _ _ heq.symm
  simp [zfHd', h]

@[simp] theorem zfTl'_empty : zfTl' (∅ : ZFSet.{u}) = ∅ := by
  classical
  have h : ¬ ∃ a l : ZFSet.{u}, (∅ : ZFSet.{u}) = zfCons a l := by
    rintro ⟨a, l, heq⟩
    exact ZFSet.pair_ne_empty _ _ heq.symm
  simp [zfTl', h]

/-- `n`-th element lookup `nth(n, l)` (`§5.2`, `§7.4`). -/
noncomputable def zfNth (n l : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if h : ∃ k : ℕ, n = ZFSet.zfNat k then zfHd' (zfTl'^[Classical.choose h] l) else ∅

theorem zfNth_zfNat (k : ℕ) (l : ZFSet.{u}) :
    zfNth (ZFSet.zfNat k) l = zfHd' (zfTl'^[k] l) := by
  classical
  have h : ∃ j : ℕ, ZFSet.zfNat.{u} k = ZFSet.zfNat j := ⟨k, rfl⟩
  simp only [zfNth, h, ↓reduceDIte]
  have hchoose : Classical.choose h = k := (ZFSet.zfNat_injective (Classical.choose_spec h)).symm
  exact congrArg (fun m ↦ zfHd' (zfTl'^[m] l)) hchoose

@[simp] theorem zfNth_zero_zfCons (a l : ZFSet.{u}) : zfNth ∅ (zfCons a l) = a := by
  rw [← ZFSet.zfNat_zero, zfNth_zfNat, Function.iterate_zero_apply, zfHd'_zfCons]

@[simp] theorem zfNth_succ_zfCons (k : ℕ) (a l : ZFSet.{u}) :
    zfNth (zfSucc (ZFSet.zfNat k)) (zfCons a l) = zfNth (ZFSet.zfNat k) l := by
  rw [zfSucc_zfNat, zfNth_zfNat, zfNth_zfNat, Function.iterate_succ_apply, zfTl'_zfCons]

@[simp] theorem zfNth_zfNil (n : ZFSet.{u}) : zfNth n zfNil = ∅ := by
  classical
  by_cases h : ∃ k : ℕ, n = ZFSet.zfNat k
  · obtain ⟨k, rfl⟩ := h
    rw [zfNth_zfNat]
    cases k with
    | zero => simp
    | succ m =>
      rw [Function.iterate_succ_apply, zfTl'_zfNil]
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply, zfTl'_empty, ih]
  · simp [zfNth, h]

theorem zfNth_zfNat_toZFList (k : ℕ) (xs : List ZFSet.{u}) :
    zfNth (ZFSet.zfNat k) (toZFList xs) = xs.getD k ∅ := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons a as => simp
  | succ k ih =>
    cases xs with
    | nil => simp
    | cons a as =>
      rw [toZFList_cons, ← zfSucc_zfNat, zfNth_succ_zfCons, ih as]
      rfl

theorem zfNth_mem_of_lt {A : ZFSet.{u}} {k : ℕ} {xs : List ZFSet.{u}}
    (hxs : ∀ x ∈ xs, x ∈ A) (hk : k < xs.length) :
    zfNth (ZFSet.zfNat k) (toZFList xs) ∈ A := by
  rw [zfNth_zfNat_toZFList]
  have heq : xs.getD k ∅ = xs[k] := by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [heq]
  exact hxs _ (List.getElem_mem hk)

end ZFListOps

/-! ### 2. Internalized first-order formulae (`ZFFormula` and `zfFormula`) -/

section ZFFormulaOps

/-- Inductive mirror of Isabelle/ZF's de Bruijn first-order `formula` datatype (`§5.1`). -/
inductive ZFFormula : Type
  | member (x y : ℕ) : ZFFormula
  | equal (x y : ℕ) : ZFFormula
  | nand (p q : ZFFormula) : ZFFormula
  | forall' (p : ZFFormula) : ZFFormula
  deriving DecidableEq

/-- `Member(x, y)` encoded in `((ω × ω) + (ω × ω)) + (X × X + X)`. -/
def zfMember (x y : ZFSet.{u}) : ZFSet.{u} :=
  zfInl (zfInl (ZFSet.pair x y))

/-- `Equal(x, y)` encoded in `((ω × ω) + (ω × ω)) + (X × X + X)`. -/
def zfEqual (x y : ZFSet.{u}) : ZFSet.{u} :=
  zfInl (zfInr (ZFSet.pair x y))

/-- `Nand(p, q)` encoded in `((ω × ω) + (ω × ω)) + (X × X + X)`. -/
def zfNand (p q : ZFSet.{u}) : ZFSet.{u} :=
  zfInr (zfInl (ZFSet.pair p q))

/-- `Forall(p)` encoded in `((ω × ω) + (ω × ω)) + (X × X + X)`. -/
def zfForall (p : ZFSet.{u}) : ZFSet.{u} :=
  zfInr (zfInr p)

/-- Derived set-level negation `Neg(p) = Nand(p, p)` (`§5.1`). -/
def zfNeg (p : ZFSet.{u}) : ZFSet.{u} := zfNand p p
/-- Derived set-level conjunction `And(p, q)` (`§5.1`). -/
def zfAnd (p q : ZFSet.{u}) : ZFSet.{u} := zfNeg (zfNand p q)
/-- Derived set-level disjunction `Or(p, q)` (`§5.1`). -/
def zfOr (p q : ZFSet.{u}) : ZFSet.{u} := zfNand (zfNeg p) (zfNeg q)
/-- Derived set-level implication `Implies(p, q)` (`§5.1`). -/
def zfImplies (p q : ZFSet.{u}) : ZFSet.{u} := zfNand p (zfNeg q)
/-- Derived set-level biconditional `Iff(p, q)` (`§5.1`). -/
def zfIff (p q : ZFSet.{u}) : ZFSet.{u} := zfAnd (zfImplies p q) (zfImplies q p)
/-- Derived set-level existential quantifier `Exists(p)` (`§5.1`). -/
def zfExists (p : ZFSet.{u}) : ZFSet.{u} := zfNeg (zfForall (zfNeg p))

theorem zfNeg_def (p : ZFSet.{u}) : zfNeg p = zfNand p p := rfl
theorem zfAnd_def (p q : ZFSet.{u}) : zfAnd p q = zfNeg (zfNand p q) := rfl
theorem zfOr_def (p q : ZFSet.{u}) : zfOr p q = zfNand (zfNeg p) (zfNeg q) := rfl
theorem zfImplies_def (p q : ZFSet.{u}) : zfImplies p q = zfNand p (zfNeg q) := rfl
theorem zfIff_def (p q : ZFSet.{u}) : zfIff p q = zfAnd (zfImplies p q) (zfImplies q p) := rfl
theorem zfExists_def (p : ZFSet.{u}) : zfExists p = zfNeg (zfForall (zfNeg p)) := rfl

/-- Syntactic negation on `ZFFormula`. -/
def ZFFormula.neg (p : ZFFormula) : ZFFormula := ZFFormula.nand p p
/-- Syntactic conjunction on `ZFFormula`. -/
def ZFFormula.and (p q : ZFFormula) : ZFFormula := (ZFFormula.nand p q).neg
/-- Syntactic disjunction on `ZFFormula`. -/
def ZFFormula.or (p q : ZFFormula) : ZFFormula := ZFFormula.nand p.neg q.neg
/-- Syntactic implication on `ZFFormula`. -/
def ZFFormula.implies (p q : ZFFormula) : ZFFormula := ZFFormula.nand p q.neg
/-- Syntactic biconditional on `ZFFormula`. -/
def ZFFormula.iff (p q : ZFFormula) : ZFFormula := (p.implies q).and (q.implies p)
/-- Syntactic existential quantifier on `ZFFormula`. -/
def ZFFormula.exists' (p : ZFFormula) : ZFFormula := (ZFFormula.forall' p.neg).neg

theorem ZFFormula.neg_def (p : ZFFormula) : p.neg = ZFFormula.nand p p := rfl
theorem ZFFormula.implies_def (p q : ZFFormula) : p.implies q = ZFFormula.nand p q.neg := rfl

@[simp] theorem zfMember_inj {x y x' y' : ZFSet.{u}} :
    zfMember x y = zfMember x' y' ↔ x = x' ∧ y = y' := by
  simp [zfMember]

@[simp] theorem zfEqual_inj {x y x' y' : ZFSet.{u}} :
    zfEqual x y = zfEqual x' y' ↔ x = x' ∧ y = y' := by
  simp [zfEqual]

@[simp] theorem zfNand_inj {p q p' q' : ZFSet.{u}} :
    zfNand p q = zfNand p' q' ↔ p = p' ∧ q = q' := by
  simp [zfNand]

@[simp] theorem zfForall_inj {p p' : ZFSet.{u}} : zfForall p = zfForall p' ↔ p = p' := by
  simp [zfForall]

theorem zfMember_ne_zfEqual (x y x' y' : ZFSet.{u}) : zfMember x y ≠ zfEqual x' y' := fun h ↦
  zfInl_ne_zfInr _ _ (zfInl_inj.mp h)

theorem zfMember_ne_zfNand (x y p q : ZFSet.{u}) : zfMember x y ≠ zfNand p q :=
  zfInl_ne_zfInr _ _

theorem zfMember_ne_zfForall (x y p : ZFSet.{u}) : zfMember x y ≠ zfForall p :=
  zfInl_ne_zfInr _ _

theorem zfEqual_ne_zfNand (x y p q : ZFSet.{u}) : zfEqual x y ≠ zfNand p q :=
  zfInl_ne_zfInr _ _

theorem zfEqual_ne_zfForall (x y p : ZFSet.{u}) : zfEqual x y ≠ zfForall p :=
  zfInl_ne_zfInr _ _

theorem zfNand_ne_zfForall (p q r : ZFSet.{u}) : zfNand p q ≠ zfForall r := fun h ↦
  zfInl_ne_zfInr _ _ (zfInr_inj.mp h)

/-- One-step formula functor `X ↦ ((ω × ω) + (ω × ω)) + (X × X + X)` (`§7.2`). -/
noncomputable def formulaFunctor (X : ZFSet.{u}) : ZFSet.{u} :=
  zfSum (zfSum (ZFSet.omega.prod ZFSet.omega) (ZFSet.omega.prod ZFSet.omega)) (zfSum (X.prod X) X)

@[simp] theorem mem_formulaFunctor_iff {X z : ZFSet.{u}} :
    z ∈ formulaFunctor X ↔
      (∃ x ∈ ZFSet.omega, ∃ y ∈ ZFSet.omega, z = zfMember x y) ∨
      (∃ x ∈ ZFSet.omega, ∃ y ∈ ZFSet.omega, z = zfEqual x y) ∨
      (∃ p ∈ X, ∃ q ∈ X, z = zfNand p q) ∨
      (∃ p ∈ X, z = zfForall p) := by
  simp only [formulaFunctor, mem_zfSum_iff, ZFSet.mem_prod]
  constructor
  · rintro (⟨u, (⟨v, ⟨x, hx, y, hy, rfl⟩, rfl⟩ | ⟨v, ⟨x, hx, y, hy, rfl⟩, rfl⟩), rfl⟩ |
        ⟨u, (⟨v, ⟨p, hp, q, hq, rfl⟩, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩)
    · exact Or.inl ⟨x, hx, y, hy, rfl⟩
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨p, hp, q, hq, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, hp, rfl⟩))
  · rintro (⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩ | ⟨p, hp, q, hq, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact Or.inl ⟨zfInl (ZFSet.pair x y), Or.inl ⟨ZFSet.pair x y, ⟨x, hx, y, hy, rfl⟩, rfl⟩,
        rfl⟩
    · exact Or.inl ⟨zfInr (ZFSet.pair x y), Or.inr ⟨ZFSet.pair x y, ⟨x, hx, y, hy, rfl⟩, rfl⟩,
        rfl⟩
    · exact Or.inr ⟨zfInl (ZFSet.pair p q), Or.inl ⟨ZFSet.pair p q, ⟨p, hp, q, hq, rfl⟩, rfl⟩,
        rfl⟩
    · exact Or.inr ⟨zfInr p, Or.inr ⟨p, hp, rfl⟩, rfl⟩

/-- Finite iteration `formula_N(n)` (`§7.2`, `§7.6`). -/
noncomputable def formulaN : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => formulaFunctor (formulaN n)

@[simp] theorem formulaN_zero : (formulaN.{u} 0) = ∅ := rfl

@[simp] theorem formulaN_succ (n : ℕ) : formulaN.{u} (n + 1) = formulaFunctor (formulaN n) := rfl

theorem formulaN_mono {m n : ℕ} (h : m ≤ n) : formulaN.{u} m ⊆ formulaN.{u} n := by
  induction m generalizing n with
  | zero => exact ZFSet.empty_subset _
  | succ m ih =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le
      (Nat.zero_lt_succ m) h))
    intro z hz
    rcases mem_formulaFunctor_iff.mp hz with
      ⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩ | ⟨p, hp, q, hq, rfl⟩ | ⟨p, hp, rfl⟩
    · exact mem_formulaFunctor_iff.mpr (Or.inl ⟨x, hx, y, hy, rfl⟩)
    · exact mem_formulaFunctor_iff.mpr (Or.inr (Or.inl ⟨x, hx, y, hy, rfl⟩))
    · exact mem_formulaFunctor_iff.mpr (Or.inr (Or.inr (Or.inl ⟨p, ih (Nat.le_of_succ_le_succ h) hp,
        q, ih (Nat.le_of_succ_le_succ h) hq, rfl⟩)))
    · exact mem_formulaFunctor_iff.mpr (Or.inr (Or.inr (Or.inr ⟨p, ih (Nat.le_of_succ_le_succ h) hp,
        rfl⟩)))

/-- Set `formula = ⋃ n : ℕ, formula_N(n)` of internalized first-order formulae (`§5.1`, `§7.2`). -/
noncomputable def zfFormula : ZFSet.{u} :=
  ⋃ n : ULift.{u} ℕ, formulaN.{u} n.down

theorem mem_zfFormula_iff_exists_formulaN {p : ZFSet.{u}} :
    p ∈ zfFormula ↔ ∃ n : ℕ, p ∈ formulaN.{u} n := by
  rw [zfFormula, ZFSet.mem_iUnion]
  exact ⟨fun ⟨⟨n⟩, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨⟨n⟩, hn⟩⟩

/-- Canonical embedding `ZFFormula → ZFSet.{u}`. -/
noncomputable def ZFFormula.toZFSet : ZFFormula → ZFSet.{u}
  | .member x y => zfMember (ZFSet.zfNat x) (ZFSet.zfNat y)
  | .equal x y => zfEqual (ZFSet.zfNat x) (ZFSet.zfNat y)
  | .nand p q => zfNand p.toZFSet q.toZFSet
  | .forall' p => zfForall p.toZFSet

@[simp] theorem ZFFormula.toZFSet_member (x y : ℕ) :
    (ZFFormula.member x y).toZFSet = zfMember (ZFSet.zfNat.{u} x) (ZFSet.zfNat.{u} y) := rfl
@[simp] theorem ZFFormula.toZFSet_equal (x y : ℕ) :
    (ZFFormula.equal x y).toZFSet = zfEqual (ZFSet.zfNat.{u} x) (ZFSet.zfNat.{u} y) := rfl
@[simp] theorem ZFFormula.toZFSet_nand (p q : ZFFormula) :
    (ZFFormula.nand p q).toZFSet = zfNand p.toZFSet q.toZFSet := rfl
@[simp] theorem ZFFormula.toZFSet_forall (p : ZFFormula) :
    (ZFFormula.forall' p).toZFSet = zfForall p.toZFSet := rfl
@[simp] theorem ZFFormula.toZFSet_neg (p : ZFFormula) :
    p.neg.toZFSet = zfNeg p.toZFSet := rfl
@[simp] theorem ZFFormula.toZFSet_and (p q : ZFFormula) :
    (p.and q).toZFSet = zfAnd (p.toZFSet : ZFSet.{u}) q.toZFSet := by
  simp only [ZFFormula.and, ZFFormula.neg, ZFFormula.toZFSet_nand, zfAnd, zfNeg]
@[simp] theorem ZFFormula.toZFSet_or (p q : ZFFormula) :
    (p.or q).toZFSet = zfOr (p.toZFSet : ZFSet.{u}) q.toZFSet := rfl
@[simp] theorem ZFFormula.toZFSet_implies (p q : ZFFormula) :
    (p.implies q).toZFSet = zfImplies (p.toZFSet : ZFSet.{u}) q.toZFSet := rfl
@[simp] theorem ZFFormula.toZFSet_iff (p q : ZFFormula) :
    (p.iff q).toZFSet = zfIff (p.toZFSet : ZFSet.{u}) q.toZFSet := by
  simp only [ZFFormula.iff, ZFFormula.and, ZFFormula.implies, ZFFormula.neg,
    ZFFormula.toZFSet_nand, zfIff, zfAnd, zfImplies, zfNeg]
@[simp] theorem ZFFormula.toZFSet_exists (p : ZFFormula) :
    p.exists'.toZFSet = zfExists (p.toZFSet : ZFSet.{u}) := by
  simp only [ZFFormula.exists', ZFFormula.neg, ZFFormula.toZFSet_nand, ZFFormula.toZFSet_forall,
    zfExists, zfNeg]

theorem ZFFormula.toZFSet_injective :
    Function.Injective (ZFFormula.toZFSet : ZFFormula → ZFSet.{u}) := by
  intro p q h
  induction p generalizing q with
  | member x y =>
    cases q with
    | member x' y' =>
      obtain ⟨hx, hy⟩ := zfMember_inj.mp h
      rw [ZFSet.zfNat_injective hx, ZFSet.zfNat_injective hy]
    | equal x' y' => exact (zfMember_ne_zfEqual _ _ _ _ h).elim
    | nand p' q' => exact (zfMember_ne_zfNand _ _ _ _ h).elim
    | forall' p' => exact (zfMember_ne_zfForall _ _ _ h).elim
  | equal x y =>
    cases q with
    | member x' y' => exact (zfMember_ne_zfEqual _ _ _ _ h.symm).elim
    | equal x' y' =>
      obtain ⟨hx, hy⟩ := zfEqual_inj.mp h
      rw [ZFSet.zfNat_injective hx, ZFSet.zfNat_injective hy]
    | nand p' q' => exact (zfEqual_ne_zfNand _ _ _ _ h).elim
    | forall' p' => exact (zfEqual_ne_zfForall _ _ _ h).elim
  | nand p₁ p₂ ih₁ ih₂ =>
    cases q with
    | member x' y' => exact (zfMember_ne_zfNand _ _ _ _ h.symm).elim
    | equal x' y' => exact (zfEqual_ne_zfNand _ _ _ _ h.symm).elim
    | nand q₁ q₂ =>
      obtain ⟨h1, h2⟩ := zfNand_inj.mp h
      rw [ih₁ h1, ih₂ h2]
    | forall' q' => exact (zfNand_ne_zfForall _ _ _ h).elim
  | forall' p₁ ih =>
    cases q with
    | member x' y' => exact (zfMember_ne_zfForall _ _ _ h.symm).elim
    | equal x' y' => exact (zfEqual_ne_zfForall _ _ _ h.symm).elim
    | nand q₁ q₂ => exact (zfNand_ne_zfForall _ _ _ h.symm).elim
    | forall' q₁ => rw [ih (zfForall_inj.mp h)]

@[simp] theorem ZFFormula.toZFSet_inj {p q : ZFFormula} :
    ZFFormula.toZFSet.{u} p = ZFFormula.toZFSet.{u} q ↔ p = q :=
  ZFFormula.toZFSet_injective.eq_iff

/-- Structural depth of a formula (`§7.6`). -/
def ZFFormula.depth : ZFFormula → ℕ
  | .member _ _ => 0
  | .equal _ _ => 0
  | .nand p q => max p.depth q.depth + 1
  | .forall' p => p.depth + 1

theorem toZFSet_mem_formulaN_iff :
    ∀ {n : ℕ} {p : ZFFormula}, p.toZFSet ∈ formulaN.{u} n ↔ p.depth < n
  | 0, _ => ⟨fun h ↦ (ZFSet.notMem_empty _ h).elim, fun h ↦ (Nat.not_lt_zero _ h).elim⟩
  | n + 1, p => by
    rw [formulaN_succ, mem_formulaFunctor_iff]
    cases p with
    | member x y =>
      simp [ZFFormula.depth, zfMember_ne_zfEqual, zfMember_ne_zfNand, zfMember_ne_zfForall,
        ZFSet.zfNat_mem_omega]
    | equal x y =>
      simp [ZFFormula.depth, (zfMember_ne_zfEqual _ _ _ _).symm, zfEqual_ne_zfNand,
        zfEqual_ne_zfForall, ZFSet.zfNat_mem_omega]
    | nand p q =>
      constructor
      · rintro (⟨x, _, y, _, h⟩ | ⟨x, _, y, _, h⟩ | ⟨p', hp', q', hq', h⟩ | ⟨p', _, h⟩)
        · exact (zfMember_ne_zfNand _ _ _ _ h.symm).elim
        · exact (zfEqual_ne_zfNand _ _ _ _ h.symm).elim
        · obtain ⟨hpEq, hqEq⟩ := zfNand_inj.mp h
          rw [← hpEq] at hp'; rw [← hqEq] at hq'
          exact Nat.succ_lt_succ (max_lt ((toZFSet_mem_formulaN_iff (n := n)).mp hp')
            ((toZFSet_mem_formulaN_iff (n := n)).mp hq'))
        · exact (zfNand_ne_zfForall _ _ _ h).elim
      · intro h
        rw [ZFFormula.depth, Nat.succ_lt_succ_iff, max_lt_iff] at h
        exact Or.inr (Or.inr (Or.inl ⟨p.toZFSet, toZFSet_mem_formulaN_iff.mpr h.1,
          q.toZFSet, toZFSet_mem_formulaN_iff.mpr h.2, rfl⟩))
    | forall' p =>
      constructor
      · rintro (⟨x, _, y, _, h⟩ | ⟨x, _, y, _, h⟩ | ⟨p', _, q', _, h⟩ | ⟨p', hp', h⟩)
        · exact (zfMember_ne_zfForall _ _ _ h.symm).elim
        · exact (zfEqual_ne_zfForall _ _ _ h.symm).elim
        · exact (zfNand_ne_zfForall _ _ _ h.symm).elim
        · rw [← zfForall_inj.mp h] at hp'
          exact Nat.succ_lt_succ ((toZFSet_mem_formulaN_iff (n := n)).mp hp')
      · intro h
        rw [ZFFormula.depth, Nat.succ_lt_succ_iff] at h
        exact Or.inr (Or.inr (Or.inr ⟨p.toZFSet, toZFSet_mem_formulaN_iff.mpr h, rfl⟩))

theorem mem_formulaN_iff {n : ℕ} {z : ZFSet.{u}} :
    z ∈ formulaN.{u} n ↔ ∃ p : ZFFormula, p.depth < n ∧ z = p.toZFSet := by
  induction n generalizing z with
  | zero =>
    exact ⟨fun h ↦ (ZFSet.notMem_empty _ h).elim, fun ⟨_, h, _⟩ ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    rw [formulaN_succ, mem_formulaFunctor_iff]
    constructor
    · rintro (⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, y, hy, rfl⟩ | ⟨p, hp, q, hq, rfl⟩ | ⟨p, hp, rfl⟩)
      · obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
        obtain ⟨j, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
        exact ⟨.member i j, Nat.zero_lt_succ n, rfl⟩
      · obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
        obtain ⟨j, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
        exact ⟨.equal i j, Nat.zero_lt_succ n, rfl⟩
      · obtain ⟨p', hp', rfl⟩ := ih.mp hp
        obtain ⟨q', hq', rfl⟩ := ih.mp hq
        exact ⟨.nand p' q', Nat.succ_lt_succ (max_lt hp' hq'), rfl⟩
      · obtain ⟨p', hp', rfl⟩ := ih.mp hp
        exact ⟨.forall' p', Nat.succ_lt_succ hp', rfl⟩
    · rintro ⟨p, hp, rfl⟩
      rw [← mem_formulaFunctor_iff]
      exact toZFSet_mem_formulaN_iff.mpr hp

theorem mem_zfFormula_iff_exists_ZFFormula {p : ZFSet.{u}} :
    p ∈ zfFormula ↔ ∃ q : ZFFormula, p = q.toZFSet := by
  rw [mem_zfFormula_iff_exists_formulaN]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨q, _, rfl⟩ := mem_formulaN_iff.mp hn
    exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨q.depth + 1, toZFSet_mem_formulaN_iff.mpr (Nat.lt_succ_self _)⟩

@[simp] theorem ZFFormula.toZFSet_mem_zfFormula (q : ZFFormula) : q.toZFSet ∈ zfFormula.{u} :=
  mem_zfFormula_iff_exists_ZFFormula.mpr ⟨q, rfl⟩

@[simp] theorem zfMember_mem_zfFormula {x y : ZFSet.{u}}
    (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) : zfMember x y ∈ zfFormula := by
  obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨j, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  exact (ZFFormula.member i j).toZFSet_mem_zfFormula

@[simp] theorem zfEqual_mem_zfFormula {x y : ZFSet.{u}}
    (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) : zfEqual x y ∈ zfFormula := by
  obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨j, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  exact (ZFFormula.equal i j).toZFSet_mem_zfFormula

@[simp] theorem zfNand_mem_zfFormula {p q : ZFSet.{u}}
    (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) : zfNand p q ∈ zfFormula := by
  obtain ⟨p', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  obtain ⟨q', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hq
  exact (ZFFormula.nand p' q').toZFSet_mem_zfFormula

@[simp] theorem zfForall_mem_zfFormula {p : ZFSet.{u}} (hp : p ∈ zfFormula) :
    zfForall p ∈ zfFormula := by
  obtain ⟨p', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  exact (ZFFormula.forall' p').toZFSet_mem_zfFormula

@[simp] theorem zfNeg_mem_zfFormula {p : ZFSet.{u}} (hp : p ∈ zfFormula) : zfNeg p ∈ zfFormula :=
  zfNand_mem_zfFormula hp hp
@[simp] theorem zfAnd_mem_zfFormula {p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfAnd p q ∈ zfFormula := zfNeg_mem_zfFormula (zfNand_mem_zfFormula hp hq)
@[simp] theorem zfOr_mem_zfFormula {p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfOr p q ∈ zfFormula := zfNand_mem_zfFormula (zfNeg_mem_zfFormula hp) (zfNeg_mem_zfFormula hq)
@[simp] theorem zfImplies_mem_zfFormula {p q : ZFSet.{u}}
    (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) : zfImplies p q ∈ zfFormula :=
  zfNand_mem_zfFormula hp (zfNeg_mem_zfFormula hq)
@[simp] theorem zfIff_mem_zfFormula {p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfIff p q ∈ zfFormula :=
  zfAnd_mem_zfFormula (zfImplies_mem_zfFormula hp hq) (zfImplies_mem_zfFormula hq hp)
@[simp] theorem zfExists_mem_zfFormula {p : ZFSet.{u}} (hp : p ∈ zfFormula) :
    zfExists p ∈ zfFormula :=
  zfNeg_mem_zfFormula (zfForall_mem_zfFormula (zfNeg_mem_zfFormula hp))

theorem zfFormula_mem_of_mem {M : ZFClass.{u}} [IsMTrivial M] {p : ZFSet.{u}}
    (hp : p ∈ zfFormula) : p ∈ M := by
  obtain ⟨q, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  clear hp
  induction q with
  | member x y =>
    exact pair_mem empty_mem (pair_mem empty_mem (pair_mem (zfNat_mem x) (zfNat_mem y)))
  | equal x y =>
    exact pair_mem empty_mem (pair_mem singleton_empty_mem (pair_mem (zfNat_mem x) (zfNat_mem y)))
  | nand _ _ ih1 ih2 => exact pair_mem singleton_empty_mem (pair_mem empty_mem (pair_mem ih1 ih2))
  | forall' _ ih => exact pair_mem singleton_empty_mem (pair_mem singleton_empty_mem ih)

/-- Decode a set element of `zfFormula` back to `ZFFormula` (defaulting to `member 0 0`). -/
noncomputable def ofZFSet (p : ZFSet.{u}) : ZFFormula := by
  classical
  exact if h : ∃ q : ZFFormula, p = q.toZFSet then Classical.choose h else .member 0 0

@[simp] theorem ofZFSet_toZFSet (q : ZFFormula) : ofZFSet (ZFFormula.toZFSet.{u} q) = q := by
  classical
  have h : ∃ q' : ZFFormula, ZFFormula.toZFSet.{u} q = q'.toZFSet := ⟨q, rfl⟩
  simp only [ofZFSet, h, ↓reduceDIte]
  exact ZFFormula.toZFSet_injective (Classical.choose_spec h).symm

theorem toZFSet_ofZFSet {p : ZFSet.{u}} (hp : p ∈ zfFormula) : (ofZFSet p).toZFSet = p := by
  obtain ⟨q, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  rw [ofZFSet_toZFSet]

/-- Equivalence between `ZFFormula` and the internalized set `zfFormula : ZFSet.{u}`. -/
noncomputable def zfFormulaEquiv : ZFFormula ≃ (zfFormula : Set ZFSet.{u}) where
  toFun q := ⟨q.toZFSet, q.toZFSet_mem_zfFormula⟩
  invFun p := ofZFSet p.1
  left_inv q := ofZFSet_toZFSet q
  right_inv p := Subtype.ext (toZFSet_ofZFSet p.2)

/-- Structural induction on elements of `zfFormula`. -/
theorem zfFormula_induction {P : ZFSet.{u} → Prop}
    (hmem : ∀ x y : ℕ, P (zfMember (ZFSet.zfNat x) (ZFSet.zfNat y)))
    (heq : ∀ x y : ℕ, P (zfEqual (ZFSet.zfNat x) (ZFSet.zfNat y)))
    (hnand : ∀ p ∈ zfFormula, ∀ q ∈ zfFormula, P p → P q → P (zfNand p q))
    (hforall : ∀ p ∈ zfFormula, P p → P (zfForall p)) :
    ∀ p ∈ zfFormula, P p := by
  intro p hp
  obtain ⟨q₀, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  clear hp
  induction q₀ with
  | member x y => exact hmem x y
  | equal x y => exact heq x y
  | nand p q ih1 ih2 =>
    exact hnand p.toZFSet p.toZFSet_mem_zfFormula q.toZFSet q.toZFSet_mem_zfFormula ih1 ih2
  | forall' p ih =>
    exact hforall p.toZFSet p.toZFSet_mem_zfFormula ih

/-- Depth `depth(p)` of an internalized formula as a `ZFSet` natural number (`§7.6`). -/
noncomputable def zfDepth (p : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.zfNat (ofZFSet p).depth

@[simp] theorem zfDepth_member (x y : ZFSet.{u}) (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) :
    zfDepth (zfMember x y) = ∅ := by
  obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨j, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  rw [zfDepth, ← ZFFormula.toZFSet_member, ofZFSet_toZFSet, ZFFormula.depth, ZFSet.zfNat_zero]

@[simp] theorem zfDepth_equal (x y : ZFSet.{u}) (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) :
    zfDepth (zfEqual x y) = ∅ := by
  obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨j, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  rw [zfDepth, ← ZFFormula.toZFSet_equal, ofZFSet_toZFSet, ZFFormula.depth, ZFSet.zfNat_zero]

@[simp] theorem zfDepth_nand {p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfDepth (zfNand p q) = zfSucc (zfDepth p ∪ zfDepth q) := by
  obtain ⟨p', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  obtain ⟨q', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hq
  rw [zfDepth, ← ZFFormula.toZFSet_nand, ofZFSet_toZFSet, ZFFormula.depth, zfDepth, zfDepth,
    ofZFSet_toZFSet, ofZFSet_toZFSet, ← zfNat_max, zfSucc_zfNat]

@[simp] theorem zfDepth_forall {p : ZFSet.{u}} (hp : p ∈ zfFormula) :
    zfDepth (zfForall p) = zfSucc (zfDepth p) := by
  obtain ⟨p', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  rw [zfDepth, ← ZFFormula.toZFSet_forall, ofZFSet_toZFSet, ZFFormula.depth, zfDepth,
    ofZFSet_toZFSet, zfSucc_zfNat]

theorem mem_formulaN_succ_sdiff_formulaN_iff {p : ZFSet.{u}} (hp : p ∈ zfFormula) (n : ℕ) :
    p ∈ formulaN (n + 1) ∧ p ∉ formulaN n ↔ zfDepth p = ZFSet.zfNat n := by
  obtain ⟨q, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  rw [toZFSet_mem_formulaN_iff, toZFSet_mem_formulaN_iff, zfDepth, ofZFSet_toZFSet,
    ZFSet.zfNat_inj]
  omega

end ZFFormulaOps

/-! ### 3. Satisfaction relation (`zfBoolOfO`, `zfSatisfies`, `zfSats`) -/

section Satisfaction

/-- Boolean-to-ordinal coercion `bool_of_o(P) = if P then 1 else 0` (`§5.2`). -/
noncomputable def zfBoolOfO (P : Prop) : ZFSet.{u} := by
  classical
  exact if P then ZFSet.zfNat 1 else ∅

@[simp] theorem zfBoolOfO_eq_one_iff (P : Prop) : zfBoolOfO.{u} P = ZFSet.zfNat.{u} 1 ↔ P := by
  classical
  by_cases h : P
  · simp [zfBoolOfO, h]
  · simp only [zfBoolOfO, h, ↓reduceIte]
    refine ⟨fun heq ↦ (Nat.zero_ne_one (ZFSet.zfNat_injective
      (ZFSet.zfNat_zero.{u}.trans heq))).elim, fun hp ↦ hp.elim⟩

@[simp] theorem zfBoolOfO_mem_two (P : Prop) : zfBoolOfO.{u} P ∈ ZFSet.zfNat.{u} 2 := by
  classical
  by_cases h : P
  · simp [zfBoolOfO, h, zfNat_mem_iff_lt]
  · simp [zfBoolOfO, h, ← ZFSet.zfNat_zero, zfNat_mem_iff_lt]

/-- Conjunction on `{0, 1}` (`a and b`). -/
noncomputable def zfBoolAnd (a b : ZFSet.{u}) : ZFSet.{u} :=
  zfBoolOfO (a = ZFSet.zfNat 1 ∧ b = ZFSet.zfNat 1)

/-- Negation on `{0, 1}` (`not a`). -/
noncomputable def zfBoolNot (a : ZFSet.{u}) : ZFSet.{u} :=
  zfBoolOfO (a ≠ ZFSet.zfNat 1)

@[simp] theorem zfBoolNot_zfBoolAnd_eq_one_iff (a b : ZFSet.{u}) :
    zfBoolNot (zfBoolAnd a b) = ZFSet.zfNat 1 ↔ ¬ (a = ZFSet.zfNat 1 ∧ b = ZFSet.zfNat 1) := by
  simp [zfBoolNot, zfBoolAnd]

private lemma isFunc_mkFn {A B : ZFSet.{u}} {g : ZFSet.{u} → ZFSet.{u}}
    (hg : ∀ x ∈ A, g x ∈ B) : ZFSet.IsFunc A B (ZFSet.mkFn A g) := by
  refine ⟨fun p hp ↦ ?_, fun x hx ↦ ⟨g x, ZFSet.pair_mem_mkFn_iff.mpr ⟨hx, rfl⟩,
    fun y' hy' ↦ (ZFSet.pair_mem_mkFn_iff.mp hy').2⟩⟩
  obtain ⟨x, hx, rfl⟩ := ZFSet.mem_mkFn_iff.mp hp
  exact ZFSet.pair_mem_prod.mpr ⟨hx, hg x hx⟩

private lemma mkFn_ext {A : ZFSet.{u}} {g₁ g₂ : ZFSet.{u} → ZFSet.{u}}
    (h : ∀ x ∈ A, g₁ x = g₂ x) : ZFSet.mkFn A g₁ = ZFSet.mkFn A g₂ := by
  ext p
  rw [ZFSet.mem_mkFn_iff, ZFSet.mem_mkFn_iff]
  exact exists_congr fun x ↦ and_congr_right fun hx ↦ by rw [h x hx]

/-- Structural semantic evaluation of `ZFFormula` on `(A, ∈)` with `ZFSet` environments. -/
noncomputable def ZFFormula.eval (A : ZFSet.{u}) : ZFFormula → ZFSet.{u} → Prop
  | .member x y, env => zfNth (ZFSet.zfNat x) env ∈ zfNth (ZFSet.zfNat y) env
  | .equal x y, env => zfNth (ZFSet.zfNat x) env = zfNth (ZFSet.zfNat y) env
  | .nand p q, env => ¬ (p.eval A env ∧ q.eval A env)
  | .forall' p, env => ∀ a ∈ A, p.eval A (zfCons a env)

@[simp] theorem ZFFormula.eval_member (A : ZFSet.{u}) (x y : ℕ) (env : ZFSet.{u}) :
    (ZFFormula.member x y).eval A env ↔ zfNth (ZFSet.zfNat x) env ∈ zfNth (ZFSet.zfNat y) env :=
  Iff.rfl

@[simp] theorem ZFFormula.eval_equal (A : ZFSet.{u}) (x y : ℕ) (env : ZFSet.{u}) :
    (ZFFormula.equal x y).eval A env ↔ zfNth (ZFSet.zfNat x) env = zfNth (ZFSet.zfNat y) env :=
  Iff.rfl

@[simp] theorem ZFFormula.eval_nand (A : ZFSet.{u}) (p q : ZFFormula) (env : ZFSet.{u}) :
    (ZFFormula.nand p q).eval A env ↔ ¬ (p.eval A env ∧ q.eval A env) :=
  Iff.rfl

@[simp] theorem ZFFormula.eval_forall' (A : ZFSet.{u}) (p : ZFFormula) (env : ZFSet.{u}) :
    (ZFFormula.forall' p).eval A env ↔ ∀ a ∈ A, p.eval A (zfCons a env) :=
  Iff.rfl

/-- Set-level satisfaction map `satisfies(A, p) ∈ list(A) → {0, 1}` (`§5.2`). -/
noncomputable def zfSatisfies (A p : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if p ∈ zfFormula then
    ZFSet.mkFn (zfList A) (fun env ↦ zfBoolOfO ((ofZFSet p).eval A env))
  else ∅

/-- Satisfaction predicate `sats(A, p, env) ↔ satisfies(A, p) ` env = 1` (`§5.2`). -/
def zfSats (A p env : ZFSet.{u}) : Prop :=
  zfApply (zfSatisfies A p) env = ZFSet.zfNat 1

theorem zfSatisfies_isFunc {A p : ZFSet.{u}} (hp : p ∈ zfFormula) :
    ZFSet.IsFunc (zfList A) (ZFSet.zfNat 2) (zfSatisfies A p) := by
  simp only [zfSatisfies, hp, ↓reduceIte]
  exact isFunc_mkFn (fun _ _ ↦ zfBoolOfO_mem_two _)

theorem zfSatisfies_mem_funs {A p : ZFSet.{u}} (hp : p ∈ zfFormula) :
    zfSatisfies A p ∈ (zfList A).funs (ZFSet.zfNat 2) :=
  ZFSet.mem_funs.mpr (zfSatisfies_isFunc hp)

theorem zfSatisfies_member {A : ZFSet.{u}} {x y : ZFSet.{u}}
    (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) :
    zfSatisfies A (zfMember x y) =
      ZFSet.mkFn (zfList A) (fun env ↦ zfBoolOfO (zfNth x env ∈ zfNth y env)) := by
  obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨j, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  rw [← ZFFormula.toZFSet_member]
  simp only [zfSatisfies, ZFFormula.toZFSet_mem_zfFormula, ↓reduceIte, ofZFSet_toZFSet]
  rfl

theorem zfSatisfies_equal {A : ZFSet.{u}} {x y : ZFSet.{u}}
    (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) :
    zfSatisfies A (zfEqual x y) =
      ZFSet.mkFn (zfList A) (fun env ↦ zfBoolOfO (zfNth x env = zfNth y env)) := by
  obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨j, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  rw [← ZFFormula.toZFSet_equal]
  simp only [zfSatisfies, ZFFormula.toZFSet_mem_zfFormula, ↓reduceIte, ofZFSet_toZFSet]
  rfl

private lemma zfBoolOfO_congr {P Q : Prop} (h : P ↔ Q) : zfBoolOfO.{u} P = zfBoolOfO.{u} Q := by
  classical
  by_cases hP : P
  · simp [zfBoolOfO, hP, h.mp hP]
  · simp [zfBoolOfO, hP, (iff_false_left hP).mp h]

theorem zfSatisfies_nand {A p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfSatisfies A (zfNand p q) = ZFSet.mkFn (zfList A) (fun env ↦
      zfBoolNot (zfBoolAnd (zfApply (zfSatisfies A p) env) (zfApply (zfSatisfies A q) env))) := by
  obtain ⟨p', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  obtain ⟨q', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hq
  conv_lhs =>
    rw [← ZFFormula.toZFSet_nand]
    simp only [zfSatisfies, ZFFormula.toZFSet_mem_zfFormula, ↓reduceIte, ofZFSet_toZFSet]
  refine mkFn_ext fun env henv ↦ ?_
  have hpEval : zfApply (zfSatisfies A p'.toZFSet) env = ZFSet.zfNat 1 ↔ p'.eval A env := by
    simp only [zfSatisfies, p'.toZFSet_mem_zfFormula, ↓reduceIte, ofZFSet_toZFSet,
      zfApply_mkFn henv, zfBoolOfO_eq_one_iff]
  have hqEval : zfApply (zfSatisfies A q'.toZFSet) env = ZFSet.zfNat 1 ↔ q'.eval A env := by
    simp only [zfSatisfies, q'.toZFSet_mem_zfFormula, ↓reduceIte, ofZFSet_toZFSet,
      zfApply_mkFn henv, zfBoolOfO_eq_one_iff]
  rw [ZFFormula.eval, zfBoolNot, zfBoolAnd]
  refine zfBoolOfO_congr ?_
  simp only [ne_eq, zfBoolOfO_eq_one_iff]
  exact not_congr (and_congr hpEval.symm hqEval.symm)

theorem zfSatisfies_forall {A p : ZFSet.{u}} (hp : p ∈ zfFormula) :
    zfSatisfies A (zfForall p) = ZFSet.mkFn (zfList A) (fun env ↦
      zfBoolOfO (∀ x ∈ A, zfApply (zfSatisfies A p) (zfCons x env) = ZFSet.zfNat 1)) := by
  obtain ⟨p', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  conv_lhs =>
    rw [← ZFFormula.toZFSet_forall]
    simp only [zfSatisfies, ZFFormula.toZFSet_mem_zfFormula, ↓reduceIte, ofZFSet_toZFSet]
  refine mkFn_ext fun env henv ↦ ?_
  have hiff : (∀ x ∈ A, zfApply (zfSatisfies A p'.toZFSet) (zfCons x env) = ZFSet.zfNat 1) ↔
      (∀ x ∈ A, p'.eval A (zfCons x env)) := forall₂_congr fun x hxA ↦ by
    simp only [zfSatisfies, p'.toZFSet_mem_zfFormula, ↓reduceIte, ofZFSet_toZFSet,
      zfApply_mkFn (zfCons_mem_zfList_iff.mpr ⟨hxA, henv⟩), zfBoolOfO_eq_one_iff]
  rw [ZFFormula.eval]
  exact zfBoolOfO_congr hiff.symm

theorem zfSats_iff_eval {A : ZFSet.{u}} {q : ZFFormula} {env : ZFSet.{u}} (henv : env ∈ zfList A) :
    zfSats A q.toZFSet env ↔ q.eval A env := by
  simp only [zfSats, zfSatisfies, q.toZFSet_mem_zfFormula, ↓reduceIte, ofZFSet_toZFSet,
    zfApply_mkFn henv, zfBoolOfO_eq_one_iff]

@[simp] theorem sats_member_iff {A x y env : ZFSet.{u}} (hx : x ∈ ZFSet.omega)
    (hy : y ∈ ZFSet.omega) (henv : env ∈ zfList A) :
    zfSats A (zfMember x y) env ↔ zfNth x env ∈ zfNth y env := by
  obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨j, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  rw [← ZFFormula.toZFSet_member, zfSats_iff_eval henv, ZFFormula.eval]

@[simp] theorem sats_equal_iff {A x y env : ZFSet.{u}} (hx : x ∈ ZFSet.omega)
    (hy : y ∈ ZFSet.omega) (henv : env ∈ zfList A) :
    zfSats A (zfEqual x y) env ↔ zfNth x env = zfNth y env := by
  obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨j, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  rw [← ZFFormula.toZFSet_equal, zfSats_iff_eval henv, ZFFormula.eval]

@[simp] theorem sats_nand_iff {A p q env : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula)
    (henv : env ∈ zfList A) :
    zfSats A (zfNand p q) env ↔ ¬ (zfSats A p env ∧ zfSats A q env) := by
  obtain ⟨p', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  obtain ⟨q', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hq
  rw [← ZFFormula.toZFSet_nand, zfSats_iff_eval henv, ZFFormula.eval, zfSats_iff_eval henv,
    zfSats_iff_eval henv]

@[simp] theorem sats_forall_iff {A p env : ZFSet.{u}} (hp : p ∈ zfFormula) (henv : env ∈ zfList A) :
    zfSats A (zfForall p) env ↔ ∀ x ∈ A, zfSats A p (zfCons x env) := by
  obtain ⟨p', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  rw [← ZFFormula.toZFSet_forall, zfSats_iff_eval henv, ZFFormula.eval]
  exact forall₂_congr fun x hx ↦ (zfSats_iff_eval (zfCons_mem_zfList_iff.mpr ⟨hx, henv⟩)).symm

@[simp] theorem sats_neg_iff {A p env : ZFSet.{u}} (hp : p ∈ zfFormula) (henv : env ∈ zfList A) :
    zfSats A (zfNeg p) env ↔ ¬ zfSats A p env := by
  rw [zfNeg, sats_nand_iff hp hp henv, and_self]

@[simp] theorem sats_and_iff {A p q env : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula)
    (henv : env ∈ zfList A) :
    zfSats A (zfAnd p q) env ↔ zfSats A p env ∧ zfSats A q env := by
  rw [zfAnd, sats_neg_iff (zfNand_mem_zfFormula hp hq) henv, sats_nand_iff hp hq henv, not_not]

@[simp] theorem sats_or_iff {A p q env : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula)
    (henv : env ∈ zfList A) :
    zfSats A (zfOr p q) env ↔ zfSats A p env ∨ zfSats A q env := by
  rw [zfOr, sats_nand_iff (zfNeg_mem_zfFormula hp) (zfNeg_mem_zfFormula hq) henv,
    sats_neg_iff hp henv, sats_neg_iff hq henv]
  tauto

@[simp] theorem sats_implies_iff {A p q env : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula)
    (henv : env ∈ zfList A) :
    zfSats A (zfImplies p q) env ↔ (zfSats A p env → zfSats A q env) := by
  rw [zfImplies, sats_nand_iff hp (zfNeg_mem_zfFormula hq) henv, sats_neg_iff hq henv]
  tauto

@[simp] theorem sats_iff_iff {A p q env : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula)
    (henv : env ∈ zfList A) :
    zfSats A (zfIff p q) env ↔ (zfSats A p env ↔ zfSats A q env) := by
  rw [zfIff, sats_and_iff (zfImplies_mem_zfFormula hp hq) (zfImplies_mem_zfFormula hq hp) henv,
    sats_implies_iff hp hq henv, sats_implies_iff hq hp henv]
  tauto

@[simp] theorem sats_exists_iff {A p env : ZFSet.{u}} (hp : p ∈ zfFormula) (henv : env ∈ zfList A) :
    zfSats A (zfExists p) env ↔ ∃ x ∈ A, zfSats A p (zfCons x env) := by
  rw [zfExists, sats_neg_iff (zfForall_mem_zfFormula (zfNeg_mem_zfFormula hp)) henv,
    sats_forall_iff (zfNeg_mem_zfFormula hp) henv]
  push Not
  exact exists_congr fun x ↦ and_congr_right fun hx ↦ by
    rw [sats_neg_iff hp (zfCons_mem_zfList_iff.mpr ⟨hx, henv⟩), not_not]

end Satisfaction

/-! ### 4. Arity and variable renumbering (`zfArity`, `incrVar`, `incrBv`, `incrBv1`) -/

section ArityAndRenaming

/-- Arity of a de Bruijn formula (`§5.3`). -/
def ZFFormula.arity : ZFFormula → ℕ
  | .member x y => max (x + 1) (y + 1)
  | .equal x y => max (x + 1) (y + 1)
  | .nand p q => max p.arity q.arity
  | .forall' p => p.arity - 1

@[simp] theorem ZFFormula.arity_member (x y : ℕ) :
    (ZFFormula.member x y).arity = max (x + 1) (y + 1) := rfl

@[simp] theorem ZFFormula.arity_equal (x y : ℕ) :
    (ZFFormula.equal x y).arity = max (x + 1) (y + 1) := rfl

@[simp] theorem ZFFormula.arity_nand (p q : ZFFormula) :
    (ZFFormula.nand p q).arity = max p.arity q.arity := rfl

@[simp] theorem ZFFormula.arity_forall' (p : ZFFormula) :
    (ZFFormula.forall' p).arity = p.arity - 1 := rfl

/-- Set-level formula arity `arity(p) ∈ ω` (`§5.3`). -/
noncomputable def zfArity (p : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.zfNat (ofZFSet p).arity

theorem zfArity_def (p : ZFSet.{u}) : zfArity p = ZFSet.zfNat (ofZFSet p).arity := rfl

theorem zfArity_mem_omega (p : ZFSet.{u}) : zfArity p ∈ (ZFSet.omega : ZFSet.{u}) :=
  ZFSet.zfNat_mem_omega _

@[simp] theorem zfArity_member (x y : ZFSet.{u}) (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) :
    zfArity (zfMember x y) = zfSucc x ∪ zfSucc y := by
  obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨j, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  rw [zfArity, ← ZFFormula.toZFSet_member, ofZFSet_toZFSet, ZFFormula.arity, zfNat_max,
    zfSucc_zfNat, zfSucc_zfNat]

@[simp] theorem zfArity_equal (x y : ZFSet.{u}) (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) :
    zfArity (zfEqual x y) = zfSucc x ∪ zfSucc y := by
  obtain ⟨i, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hx
  obtain ⟨j, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hy
  rw [zfArity, ← ZFFormula.toZFSet_equal, ofZFSet_toZFSet, ZFFormula.arity, zfNat_max,
    zfSucc_zfNat, zfSucc_zfNat]

@[simp] theorem zfArity_nand {p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfArity (zfNand p q) = zfArity p ∪ zfArity q := by
  obtain ⟨p', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  obtain ⟨q', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hq
  rw [zfArity, ← ZFFormula.toZFSet_nand, ofZFSet_toZFSet, ZFFormula.arity, zfArity, zfArity,
    ofZFSet_toZFSet, ofZFSet_toZFSet, zfNat_max]

@[simp] theorem zfArity_forall {p : ZFSet.{u}} (hp : p ∈ zfFormula) :
    zfArity (zfForall p) = ZFSet.zfNat ((ofZFSet p).arity - 1) := by
  obtain ⟨p', rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  rw [zfArity, ← ZFFormula.toZFSet_forall, ofZFSet_toZFSet, ZFFormula.arity, ofZFSet_toZFSet]

@[simp] theorem zfArity_neg {p : ZFSet.{u}} (hp : p ∈ zfFormula) :
    zfArity (zfNeg p) = zfArity p := by
  rw [zfNeg, zfArity_nand hp hp]
  ext x
  simp

@[simp] theorem zfArity_and {p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfArity (zfAnd p q) = zfArity p ∪ zfArity q := by
  rw [zfAnd, zfArity_neg (zfNand_mem_zfFormula hp hq), zfArity_nand hp hq]

private lemma getD_append_of_lt {k : ℕ} (xs ys : List ZFSet.{u}) (hk : k < xs.length) :
    (xs ++ ys).getD k ∅ = xs.getD k ∅ := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

theorem ZFFormula.eval_append_of_arity_le {A : ZFSet.{u}} :
    ∀ {q : ZFFormula} {xs ys : List ZFSet.{u}},
      q.arity ≤ xs.length → (q.eval A (toZFList (xs ++ ys)) ↔ q.eval A (toZFList xs))
  | .member x y, xs, ys, h => by
    rw [ZFFormula.arity, max_le_iff] at h
    simp only [ZFFormula.eval, zfNth_zfNat_toZFList, getD_append_of_lt _ _ h.1,
      getD_append_of_lt _ _ h.2]
  | .equal x y, xs, ys, h => by
    rw [ZFFormula.arity, max_le_iff] at h
    simp only [ZFFormula.eval, zfNth_zfNat_toZFList, getD_append_of_lt _ _ h.1,
      getD_append_of_lt _ _ h.2]
  | .nand p q, xs, ys, h => by
    rw [ZFFormula.arity, max_le_iff] at h
    simp only [ZFFormula.eval, ZFFormula.eval_append_of_arity_le h.1,
      ZFFormula.eval_append_of_arity_le h.2]
  | .forall' p, xs, ys, h => by
    rw [ZFFormula.arity] at h
    simp only [ZFFormula.eval]
    refine forall₂_congr fun a _ ↦ ?_
    rw [← toZFList_cons, ← List.cons_append, ← toZFList_cons]
    exact ZFFormula.eval_append_of_arity_le (xs := a :: xs)
      (by simpa [List.length_cons] using by omega)

/-- Extra-items-ignored theorem for `sats` (`§5.3`). -/
theorem sats_append_of_arity_le {A p env extra : ZFSet.{u}}
    (har : zfArity p ⊆ zfLength env) (hp : p ∈ zfFormula)
    (henv : env ∈ zfList A) (hextra : extra ∈ zfList A) :
    zfSats A p (zfAppend env extra) ↔ zfSats A p env := by
  obtain ⟨q, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  obtain ⟨xs, hxs, rfl⟩ := mem_zfList_iff_exists_list.mp henv
  obtain ⟨ys, hys, rfl⟩ := mem_zfList_iff_exists_list.mp hextra
  rw [zfArity, ofZFSet_toZFSet, zfLength_toZFList, zfNat_subset_iff_le] at har
  rw [zfAppend_toZFList, zfSats_iff_eval (toZFList_mem_zfList fun z hz ↦
      (List.mem_append.mp hz).elim (hxs z) (hys z)),
    zfSats_iff_eval (toZFList_mem_zfList hxs)]
  exact ZFFormula.eval_append_of_arity_le har

/-- Renumber a de Bruijn variable `incr_var(x, nq)` (`§5.4`). -/
def incrVar (x nq : ℕ) : ℕ :=
  if x < nq then x else x + 1

/-- Set-level variable increment `incr_var(x, nq)` on `ZFSet.omega`. -/
noncomputable def zfIncrVar (x nq : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact if x ∈ nq then x else zfSucc x

theorem zfIncrVar_zfNat (x nq : ℕ) :
    zfIncrVar (ZFSet.zfNat.{u} x) (ZFSet.zfNat.{u} nq) = ZFSet.zfNat.{u} (incrVar x nq) := by
  rw [zfIncrVar, incrVar, zfNat_mem_iff_lt]
  split_ifs <;> simp [zfSucc_zfNat]

/-- Renumber bound/free variables in `ZFFormula` at quantifier nesting depth `nq`. -/
def ZFFormula.incrBv : ZFFormula → ℕ → ZFFormula
  | .member x y, nq => .member (incrVar x nq) (incrVar y nq)
  | .equal x y, nq => .equal (incrVar x nq) (incrVar y nq)
  | .nand p q, nq => .nand (p.incrBv nq) (q.incrBv nq)
  | .forall' p, nq => .forall' (p.incrBv (nq + 1))

/-- Set-level `incr_bv(p) ∈ ω → formula` (`§5.4`). -/
noncomputable def incrBv (p : ZFSet.{u}) : ZFSet.{u} := by
  classical
  exact ZFSet.mkFn ZFSet.omega fun n ↦
    if h : ∃ k : ℕ, n = ZFSet.zfNat k then ((ofZFSet p).incrBv (Classical.choose h)).toZFSet
    else ∅

theorem incrBv_isFunc (p : ZFSet.{u}) : ZFSet.IsFunc ZFSet.omega zfFormula (incrBv p) := by
  classical
  refine isFunc_mkFn fun n hn ↦ ?_
  obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hn
  have h : ∃ j : ℕ, ZFSet.zfNat.{u} k = ZFSet.zfNat j := ⟨k, rfl⟩
  simp only [h, ↓reduceDIte]
  exact ZFFormula.toZFSet_mem_zfFormula _

theorem zfApply_incrBv_zfNat (p : ZFSet.{u}) (k : ℕ) :
    zfApply (incrBv p) (ZFSet.zfNat k) = ((ofZFSet p).incrBv k).toZFSet := by
  classical
  rw [incrBv, zfApply_mkFn (ZFSet.zfNat_mem_omega k)]
  have h : ∃ j : ℕ, ZFSet.zfNat.{u} k = ZFSet.zfNat j := ⟨k, rfl⟩
  simp only [h, ↓reduceDIte]
  have hchoose : Classical.choose h = k := (ZFSet.zfNat_injective (Classical.choose_spec h)).symm
  exact congrArg (fun m ↦ (ZFFormula.incrBv (ofZFSet p) m).toZFSet) hchoose

/-- `incr_bv1(p) = incr_bv(p) ` 1` (`§5.4`). -/
noncomputable def incrBv1 (p : ZFSet.{u}) : ZFSet.{u} :=
  zfApply (incrBv p) (ZFSet.zfNat 1)

theorem incrBv1_toZFSet (q : ZFFormula) :
    incrBv1 (ZFFormula.toZFSet.{u} q) = (q.incrBv 1).toZFSet := by
  rw [incrBv1, zfApply_incrBv_zfNat, ofZFSet_toZFSet]

@[simp] theorem incrBv1_mem_zfFormula {p : ZFSet.{u}} : incrBv1 p ∈ zfFormula := by
  rw [incrBv1, zfApply_incrBv_zfNat]
  exact ZFFormula.toZFSet_mem_zfFormula _

private lemma getD_insert_at (m : ℕ) (bvs env : List ZFSet.{u}) (x : ZFSet.{u}) :
    (bvs ++ x :: env).getD (incrVar m bvs.length) ∅ = (bvs ++ env).getD m ∅ := by
  rw [incrVar]
  split_ifs with hm
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hm]
  · have hge : bvs.length ≤ m := Nat.le_of_not_gt hm
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_trans hge (Nat.le_succ m)),
      List.getElem?_append_right hge]
    have hidx : m + 1 - bvs.length = (m - bvs.length) + 1 := by omega
    rw [hidx, List.getElem?_cons_succ]

theorem ZFFormula.eval_incrBv_append {A : ZFSet.{u}} :
    ∀ {q : ZFFormula} (bvs env : List ZFSet.{u}) (x : ZFSet.{u}),
      (q.incrBv bvs.length).eval A (toZFList (bvs ++ x :: env)) ↔
        q.eval A (toZFList (bvs ++ env))
  | .member i j, bvs, env, x => by
    simp only [ZFFormula.incrBv, ZFFormula.eval, zfNth_zfNat_toZFList, getD_insert_at]
  | .equal i j, bvs, env, x => by
    simp only [ZFFormula.incrBv, ZFFormula.eval, zfNth_zfNat_toZFList, getD_insert_at]
  | .nand p q, bvs, env, x => by
    simp only [ZFFormula.incrBv, ZFFormula.eval,
      ZFFormula.eval_incrBv_append bvs env x]
  | .forall' p, bvs, env, x => by
    simp only [ZFFormula.incrBv, ZFFormula.eval]
    refine forall₂_congr fun a _ ↦ ?_
    rw [← toZFList_cons, ← List.cons_append, ← toZFList_cons, ← List.cons_append]
    simpa [List.length_cons] using ZFFormula.eval_incrBv_append (a :: bvs) env x

/-- Renaming theorem (`§5.4`): `sats(A, incr_bv(p) ` length(bvs), bvs @ Cons(x, env))` iff
`sats(A, p, bvs @ env)`. -/
theorem sats_incrBv_append {A p bvs env x : ZFSet.{u}} (hp : p ∈ zfFormula)
    (hbvs : bvs ∈ zfList A) (henv : env ∈ zfList A) (hx : x ∈ A) :
    zfSats A (zfApply (incrBv p) (zfLength bvs)) (zfAppend bvs (zfCons x env)) ↔
      zfSats A p (zfAppend bvs env) := by
  obtain ⟨q, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  obtain ⟨bs, hbs, rfl⟩ := mem_zfList_iff_exists_list.mp hbvs
  obtain ⟨es, hes, rfl⟩ := mem_zfList_iff_exists_list.mp henv
  rw [zfLength_toZFList, zfApply_incrBv_zfNat, ofZFSet_toZFSet,
    ← toZFList_cons, zfAppend_toZFList, zfAppend_toZFList]
  have hmem1 : toZFList (bs ++ x :: es) ∈ zfList A := toZFList_mem_zfList fun z hz ↦ by
    rcases List.mem_append.mp hz with hz1 | hz2
    · exact hbs z hz1
    · exact (List.mem_cons.mp hz2).elim (· ▸ hx) (hes z)
  have hmem2 : toZFList (bs ++ es) ∈ zfList A := toZFList_mem_zfList fun z hz ↦
    (List.mem_append.mp hz).elim (hbs z) (hes z)
  rw [zfSats_iff_eval hmem1, zfSats_iff_eval hmem2]
  exact ZFFormula.eval_incrBv_append bs es x

private lemma arity_incrBv_atom_aux (x y n : ℕ) :
    max (incrVar x n + 1) (incrVar y n + 1) =
      if n < max (x + 1) (y + 1) then max (x + 1) (y + 1) + 1 else max (x + 1) (y + 1) := by
  simp only [incrVar, Nat.max_def]
  by_cases hx : x < n <;> by_cases hy : y < n <;> by_cases hxy : x ≤ y <;>
    simp [hx, hy, hxy] <;> split_ifs <;> omega

private lemma arity_incrBv_nand_aux (a b n : ℕ) :
    max (if n < a then a + 1 else a) (if n < b then b + 1 else b) =
      if n < max a b then max a b + 1 else max a b := by
  simp only [Nat.max_def]
  by_cases ha : n < a <;> by_cases hb : n < b <;> by_cases hab : a ≤ b <;>
    simp [ha, hb, hab] <;> omega

theorem ZFFormula.arity_incrBv :
    ∀ (q : ZFFormula) (n : ℕ),
      (q.incrBv n).arity = if n < q.arity then q.arity + 1 else q.arity
  | .member x y, n => arity_incrBv_atom_aux x y n
  | .equal x y, n => arity_incrBv_atom_aux x y n
  | .nand p q, n => by
    simp only [ZFFormula.incrBv, ZFFormula.arity, ZFFormula.arity_incrBv p n,
      ZFFormula.arity_incrBv q n]
    exact arity_incrBv_nand_aux p.arity q.arity n
  | .forall' p, n => by
    simp only [ZFFormula.incrBv, ZFFormula.arity, ZFFormula.arity_incrBv p (n + 1)]
    by_cases h : n + 1 < p.arity
    · have h' : n < p.arity - 1 := by omega
      simp only [h, ↓reduceIte, h']
      omega
    · have h' : ¬ n < p.arity - 1 := by omega
      simp only [h, ↓reduceIte, h']

/-- Arity under variable renumbering (`§5.4`). -/
theorem arity_incrBv {p n : ZFSet.{u}} (hp : p ∈ zfFormula) (hn : n ∈ ZFSet.omega)
    [Decidable (n ∈ zfArity p)] :
    zfArity (zfApply (incrBv p) n) =
      if n ∈ zfArity p then zfSucc (zfArity p) else zfArity p := by
  obtain ⟨q, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hp
  obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hn
  simp only [zfApply_incrBv_zfNat, zfArity, ofZFSet_toZFSet, ZFFormula.arity_incrBv,
    zfNat_mem_iff_lt]
  split_ifs <;> simp [zfSucc_zfNat]

theorem iterate_incrBv1_mem_zfFormula :
    ∀ (n : ℕ) {p : ZFSet.{u}}, p ∈ zfFormula → incrBv1^[n] p ∈ zfFormula
  | 0, _, hp => hp
  | n + 1, _, hp => by
    rw [Function.iterate_succ_apply']
    exact incrBv1_mem_zfFormula

/-- Repeated `incr_bv1` skips an initial environment segment `bvs` of length `n` (`§5.4`). -/
theorem sats_iterate_incrBv1 {A p bvs x env : ZFSet.{u}} {n : ℕ} (hp : p ∈ zfFormula)
    (hbvs : bvs ∈ zfList A) (hx : x ∈ A) (henv : env ∈ zfList A)
    (hlen : zfLength bvs = ZFSet.zfNat n) :
    zfSats A (incrBv1^[n] p) (zfCons x (zfAppend bvs env)) ↔
      zfSats A p (zfCons x env) := by
  obtain ⟨bs, hbs, rfl⟩ := mem_zfList_iff_exists_list.mp hbvs
  rw [zfLength_toZFList, ZFSet.zfNat_inj] at hlen
  subst hlen
  induction bs with
  | nil => simp [zfAppend_zfNil_left]
  | cons b bs ih =>
    have hbA : b ∈ A := hbs b (by simp)
    have hbsA : ∀ z ∈ bs, z ∈ A := fun z hz ↦ hbs z (by simp [hz])
    have hbsL : toZFList bs ∈ zfList A := toZFList_mem_zfList hbsA
    have happL : zfAppend (toZFList bs) env ∈ zfList A := zfAppend_mem_zfList hbsL henv
    have hxL : toZFList [x] ∈ zfList A := toZFList_mem_zfList fun z hz ↦ by
      simp only [List.mem_singleton] at hz
      exact hz ▸ hx
    have hstep := sats_incrBv_append (A := A) (p := incrBv1^[bs.length] p)
      (bvs := toZFList [x]) (env := zfAppend (toZFList bs) env) (x := b)
      (iterate_incrBv1_mem_zfFormula bs.length hp) hxL happL hbA
    rw [zfLength_toZFList, List.length_singleton, ← incrBv1] at hstep
    rw [List.length_cons, Function.iterate_succ_apply', toZFList_cons, zfAppend_zfCons_left]
    have hlhs : zfCons x (zfCons b (zfAppend (toZFList bs) env)) =
        zfAppend (toZFList [x]) (zfCons b (zfAppend (toZFList bs) env)) := by
      rw [toZFList_cons, zfAppend_zfCons_left, toZFList_nil, zfAppend_zfNil_left]
    have hrhs : zfCons x (zfAppend (toZFList bs) env) =
        zfAppend (toZFList [x]) (zfAppend (toZFList bs) env) := by
      rw [toZFList_cons, zfAppend_zfCons_left, toZFList_nil, zfAppend_zfNil_left]
    rw [hlhs, hstep, ← hrhs]
    exact ih hbsA hbsL

end ArityAndRenaming

end Papers.arxiv_2104_12674

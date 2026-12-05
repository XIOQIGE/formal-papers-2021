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

public import Papers.arxiv_2104_12674.RecursionFormulasInL

/-!
# Datatype, `nth`, `∈`-Closure, and `transrec` Models in `L` (`arxiv-2104.12674`, §7.3–§7.5)

This module proves that Gödel's constructible universe `lClass` satisfies `IsMDatatypes` and
`IsMEclose`, and internalizes all list, formula, indexing, `∈`-closure, and `∈`-recursion
predicates from Sections 7.3–7.5 of Paulson (*"The Relative Consistency of the Axiom of Choice
Mechanized Using Isabelle/ZF"*, `arXiv:2104.12674`):

* **Lists & Formulae (`§7.3`)**: `listIterRep_lClass`, `listNFm`, `listSeqRep_lClass`,
  `memListFm`, `listFm`, `formulaIterRep_lClass`, `formulaNFm`, `formulaSeqRep_lClass`,
  `memFormulaFm`, `formulaFm`.
* **Indexing & `IsMDatatypes lClass` (`§7.3`)**: `nthIterRep_lClass`, `instIsMDatatypesLClass`,
  and `nthFm` with `sats_nthFm_iff` and `isNth_reflection`.
* **`∈`-Closure, `transrec`, & `IsMEclose lClass` (`§7.4–§7.5`)**: `ecloseIterRep_lClass`,
  `memEcloseFm`, `ecloseSeqRep_lClass`, `instIsMEcloseLClass`, `ecloseFm`,
  `transrecReplacement_lClass`, and `isTransrecFm` with `sats_isTransrecFm_iff` and
  `isTransrec_reflection`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_12674

open ZFSet

universe u

/-! ### 1. Local bridges, finite-ordinal equivalence on `Lset`, and shorthands -/

section Helpers

variable {A₀ M : ZFClass.{u}} {A Z a l n p u' v x z : ZFSet.{u}}

private lemma isEmpty_iff' : isEmpty M z ↔ ∀ x ∈ M, x ∉ z := Iff.rfl
private lemma isListN_iff' : isListN M A n Z ↔
    ∃ zero ∈ M, isEmpty M zero ∧ isIterates M (isListFunctor M A) zero n Z := Iff.rfl
private lemma memList_iff' : memList M A l ↔
    ∃ n ∈ M, ∃ listn ∈ M, isFiniteOrdinal M n ∧ isListN M A n listn ∧ l ∈ listn := Iff.rfl
private lemma isList_iff' : isList M A Z ↔ ∀ l ∈ M, l ∈ Z ↔ memList M A l := Iff.rfl
private lemma isFormulaN_iff' : isFormulaN M n Z ↔
    ∃ zero ∈ M, isEmpty M zero ∧ isIterates M (isFormulaFunctor M) zero n Z := Iff.rfl
private lemma memFormula_iff' : memFormula M p ↔
    ∃ n ∈ M, ∃ formn ∈ M, isFiniteOrdinal M n ∧ isFormulaN M n formn ∧ p ∈ formn := Iff.rfl
private lemma isFormula_iff' : isFormula M Z ↔ ∀ p ∈ M, p ∈ Z ↔ memFormula M p := Iff.rfl
private lemma isNth_iff' : isNth M n l Z ↔
    ∃ X ∈ M, isIterates M (isTl M) l n X ∧ isHd M X Z := Iff.rfl
private lemma memEclose_iff' : memEclose M A u' ↔ ∃ n ∈ M, ∃ en ∈ M,
    isFiniteOrdinal M n ∧ isIterates M (isBigUnion M) A n en ∧ u' ∈ en := Iff.rfl
private lemma isEclose_iff' : isEclose M A Z ↔ ∀ u' ∈ M, u' ∈ Z ↔ memEclose M A u' := Iff.rfl
private lemma isTransrec_iff' {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} :
    isTransrec M MH a z ↔ ∃ sa ∈ M, ∃ esa ∈ M, ∃ mesa ∈ M,
      isUpair M a a sa ∧ isEclose M sa esa ∧ isMemrel M esa mesa ∧ isWfrec M MH mesa a z :=
  Iff.rfl

private lemma nM (k : ℕ) : ZFSet.zfNat.{u} k ∈ omega := ZFSet.zfNat_mem_omega k
private lemma sM (n : ℕ) {x : ZFSet.{u}} (hx : x ∈ omega) : shiftVar n x ∈ omega :=
  shiftVar_mem_omega n hx
private lemma shiftVar_zfNat_zero (k : ℕ) : shiftVar k (zfNat.{u} 0) = zfNat.{u} k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shiftVar_succ, ih, zfSucc_zfNat]
private lemma cM {A₀ a e : ZFSet.{u}} (ha : a ∈ A₀) (he : e ∈ zfList A₀) :
    zfCons a e ∈ zfList A₀ := zfCons_mem_zfList_iff.mpr ⟨ha, he⟩
private lemma memF {x y : ZFSet.{u}} (hx : x ∈ omega) (hy : y ∈ omega) :
    zfMember x y ∈ zfFormula := zfMember_mem_zfFormula hx hy
private lemma andF {p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfAnd p q ∈ zfFormula := zfAnd_mem_zfFormula hp hq
private lemma iffF {p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfIff p q ∈ zfFormula := zfIff_mem_zfFormula hp hq
private lemma allF {p : ZFSet.{u}} (hp : p ∈ zfFormula) : zfForall p ∈ zfFormula :=
  zfForall_mem_zfFormula hp
private lemma exF {p : ZFSet.{u}} (hp : p ∈ zfFormula) : zfExists p ∈ zfFormula :=
  zfExists_mem_zfFormula hp
private lemma nth0 {a l : ZFSet.{u}} : zfNth (zfNat 0) (zfCons a l) = a := by
  rw [zfNat_zero, zfNth_cons_zero]
private lemma nthS (i : ℕ) {a l : ZFSet.{u}} :
    zfNth (zfNat (i + 1)) (zfCons a l) = zfNth (zfNat i) l := by
  rw [← zfSucc_zfNat, zfNth_cons_succ (nM i)]
private lemma nth1 {a l : ZFSet.{u}} : zfNth (zfNat 1) (zfCons a l) = zfNth (zfNat 0) l :=
  nthS 0
private lemma nth2 {a l : ZFSet.{u}} : zfNth (zfNat 2) (zfCons a l) = zfNth (zfNat 1) l :=
  nthS 1
private lemma nth3 {a l : ZFSet.{u}} : zfNth (zfNat 3) (zfCons a l) = zfNth (zfNat 2) l :=
  nthS 2
private lemma sh1 {a l x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 1 x) (zfCons a l) = zfNth x l := by
  rw [shiftVar_succ, shiftVar_zero]; exact zfNth_cons_succ hx a l
private lemma shS (n : ℕ) {a l x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar (n + 1) x) (zfCons a l) = zfNth (shiftVar n x) l := by
  rw [shiftVar_succ]; exact zfNth_cons_succ (sM n hx) a l
private lemma sh2 {a l x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 2 x) (zfCons a l) = zfNth (shiftVar 1 x) l := shS 1 hx
private lemma sh3 {a l x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 3 x) (zfCons a l) = zfNth (shiftVar 2 x) l := shS 2 hx
private lemma zfAppend_toZFList_cons (xs : List ZFSet.{u}) (env : ZFSet.{u}) :
    zfAppend (toZFList xs) env = xs.foldr zfCons env := by
  induction xs with
  | nil => simp [zfAppend_zfNil_left]
  | cons a as ih => rw [toZFList_cons, zfAppend_zfCons_left, ih]; rfl
private lemma zfNat_mem_zfLength_cons {A₀ : ZFSet.{u}} {k : ℕ} {xs : List ZFSet.{u}}
    {env : ZFSet.{u}} (henv : env ∈ zfList A₀) (hk : k < xs.length) :
    zfNat.{u} k ∈ zfLength (xs.foldr zfCons env) := by
  obtain ⟨es, _, rfl⟩ := mem_zfList_iff_exists_list.mp henv
  rw [← zfAppend_toZFList_cons, zfAppend_toZFList, zfLength_toZFList, List.length_append,
    zfNat_mem_iff_lt]
  omega
private lemma refl_ex_mem {f : ZFSet.{u} → ZFSet.{u}} {P : ZFSet.{u} → ZFSet.{u} → Prop}
    {Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (h : Reflects (fun x ↦ P x.pairFst x.pairSnd) (fun i x ↦ Q i x.pairFst x.pairSnd)) :
    Reflects (fun x ↦ ∃ z ∈ lClass, z ∈ f x ∧ P x z)
      (fun i x ↦ ∃ z ∈ lSet i, z ∈ f x ∧ Q i x z) :=
  reflects_exists (reflects_and (reflects_id _) h)
private lemma refl_iff_mem {f : ZFSet.{u} → ZFSet.{u}} {P : ZFSet.{u} → ZFSet.{u} → Prop}
    {Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (h : Reflects (fun x ↦ P x.pairFst x.pairSnd) (fun i x ↦ Q i x.pairFst x.pairSnd)) :
    Reflects (fun x ↦ ∀ z ∈ lClass, z ∈ f x ↔ P x z)
      (fun i x ↦ ∀ z ∈ lSet i, z ∈ f x ↔ Q i x z) :=
  reflects_forall (reflects_iff (reflects_id _) h)
private lemma reflects_congr {P₁ P₂ : ZFSet.{u} → Prop} {Q : ZFSet.{u} → ZFSet.{u} → Prop}
    (hiff : ∀ x, P₁ x ↔ P₂ x) (h : Reflects P₂ Q) : Reflects P₁ Q :=
  let ⟨C, hC, hPQ⟩ := h; ⟨C, hC, fun α hα x hx ↦ (hiff x).trans (hPQ α hα x hx)⟩

private lemma mem_coe_iff {A x : ZFSet.{u}} : x ∈ (A : ZFClass.{u}) ↔ x ∈ A := Iff.rfl

private lemma isOrdinal_of_isTransitive {A₀ a : ZFSet.{u}} (hA₀ : A₀.IsTransitive)
    (ha : a ∈ A₀) : isOrdinal (A₀ : ZFClass.{u}) a ↔ a.IsOrdinal := by
  rw [isOrdinal_def, ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  have hsub : ∀ x y : ZFSet.{u}, x ∈ A₀ → (isSubset (A₀ : ZFClass.{u}) x y ↔ x ⊆ y) :=
    fun x y hx ↦ ⟨fun h _ hzx ↦ h _ (hA₀.mem_trans hzx hx) hzx, fun h _ _ hzx ↦ h hzx⟩
  have htr : ∀ x : ZFSet.{u}, x ∈ A₀ → (isTransitiveSet (A₀ : ZFClass.{u}) x ↔ x.IsTransitive) :=
    fun x hx ↦ ⟨fun h z hzx ↦ (hsub z x (hA₀.mem_trans hzx hx)).mp
        (h z (hA₀.mem_trans hzx hx) hzx),
      fun h z hz hzx ↦ (hsub z x hz).mpr (h z hzx)⟩
  refine and_congr (htr a ha) ⟨fun h x hxa ↦ ?_, fun h x _ hxa ↦ ?_⟩
  · exact (htr x (hA₀.mem_trans hxa ha)).mp (h x (hA₀.mem_trans hxa ha) hxa)
  · exact (htr x (hA₀.mem_trans hxa ha)).mpr (h x hxa)

private lemma isLimitOrdinal_imp_isLimitOrd {A₀ a : ZFSet.{u}} (hA₀ : A₀.IsTransitive)
    (ha : a ∈ A₀) (hlim : isLimitOrdinal (A₀ : ZFClass.{u}) a) : isLimitOrd a := by
  refine (isLimitOrd_def a).mpr ⟨(isOrdinal_of_isTransitive hA₀ ha).mp hlim.1, ?_, fun x hxa ↦ ?_⟩
  · intro rfl; exact hlim.2.1 fun x _ hx ↦ ZFSet.notMem_empty x hx
  · obtain ⟨y, hyA, hya, sa, hsaA, hsa, hu⟩ :=
      hlim.2.2 x (hA₀.mem_trans hxa ha) hxa
    have hsa_eq : sa = {x} := ZFSet.ext fun w ↦ by
      rw [ZFSet.mem_singleton]
      exact ⟨fun hws ↦ (hsa.2.2 w (hA₀.mem_trans hws hsaA) hws).elim id id, fun hwx ↦ hwx ▸ hsa.1⟩
    have hy_eq : y = zfSucc x := ZFSet.ext fun w ↦ by
      rw [mem_zfSucc_iff, or_comm]
      exact ⟨fun hwy ↦ ((hu w (hA₀.mem_trans hwy hyA)).mp hwy).imp id
          fun hws ↦ ZFSet.mem_singleton.mp (hsa_eq ▸ hws),
        fun hw ↦ hw.elim (fun hwx ↦
            (hu w (hA₀.mem_trans hwx (hA₀.mem_trans hxa ha))).mpr (.inl hwx))
          fun hwx ↦ (hu w (hwx ▸ hA₀.mem_trans hxa ha)).mpr
            (.inr (hsa_eq ▸ hwx ▸ ZFSet.mem_singleton.mpr rfl))⟩
    exact hy_eq ▸ hya

private lemma isFiniteOrdinal_lSet_iff {j n : ZFSet.{u}} (hj : j.IsOrdinal) (hn : n ∈ lSet j) :
    isFiniteOrdinal (lSet j : ZFClass.{u}) n ↔ n ∈ ZFSet.omega := by
  have hjT := isTransitive_lSet j
  constructor
  · rintro ⟨hord, hnlim, hno⟩
    have hnOrd := (isOrdinal_of_isTransitive hjT hn).mp hord
    by_contra hnot
    have hlim_om : (ZFSet.omega : ZFSet.{u}) ∈ lSet j →
        isLimitOrdinal (lSet j : ZFClass.{u}) ZFSet.omega := fun hom ↦ by
      refine ⟨(isOrdinal_of_isTransitive hjT hom).mpr ZFSet.isOrdinal_omega,
        fun h0 ↦ ZFSet.notMem_empty (∅ : ZFSet.{u}) (by
          have h0m : (∅ : ZFSet.{u}) ∈ ZFSet.omega := ZFSet.zfNat_zero ▸ ZFSet.zfNat_mem_omega 0
          exact (h0 ∅ (hjT.mem_trans h0m hom) h0m).elim), fun x hx hxom ↦ ?_⟩
      obtain ⟨y, hyj, hom_y⟩ := mem_lSet_iff.mp hom
      have hsub_y : zfSucc y ⊆ j := fun z hz ↦
        (mem_zfSucc_iff.mp hz).elim (· ▸ hyj) fun hzy ↦ hj.isTransitive.mem_trans hzy hyj
      have hsing : ({x} : ZFSet.{u}) ∈ lSet j := lSet_mono hsub_y
        ((lSet_succ (hj.mem hyj)).symm ▸ singleton_mem_dPow (subset_of_mem_dPow hom_y hxom))
      obtain ⟨k, rfl⟩ := ZFSet.mem_omega_iff_exists_zfNat.mp hxom
      have hsucc_om : zfSucc (zfNat.{u} k) ∈ ZFSet.omega := by
        rw [zfSucc_zfNat]; exact ZFSet.zfNat_mem_omega (k + 1)
      refine ⟨_, hjT.mem_trans hsucc_om hom, hsucc_om, {zfNat k}, hsing,
        ⟨by simp, by simp, fun _ _ hw ↦ .inl (ZFSet.mem_singleton.mp hw)⟩, fun w _ ↦ ?_⟩
      rw [mem_zfSucc_iff, ZFSet.mem_singleton, or_comm]
    rw [ZFSet.omega_eq_toZFSet_omega0, ← hnOrd.toZFSet_rank_eq, Ordinal.toZFSet_mem_toZFSet_iff,
      not_lt] at hnot
    rcases eq_or_lt_of_le hnot with heq | hgt
    · have hnw : n = ZFSet.omega := by
        rw [← hnOrd.toZFSet_rank_eq, ← heq, ← ZFSet.omega_eq_toZFSet_omega0]
      exact hnlim (hnw ▸ hlim_om (hnw ▸ hn))
    · have hmem : (ZFSet.omega : ZFSet.{u}) ∈ n := by
        rw [ZFSet.omega_eq_toZFSet_omega0, ← hnOrd.toZFSet_rank_eq, Ordinal.toZFSet_mem_toZFSet_iff]
        exact hgt
      have hom := hjT.mem_trans hmem hn
      exact hno ZFSet.omega hom hmem (hlim_om hom)
  · intro hnω
    have hnlt : n.rank < Ordinal.omega0 := ZFSet.rank_omega ▸ ZFSet.rank_lt_of_mem hnω
    refine ⟨(isOrdinal_of_isTransitive hjT hn).mpr (ZFSet.isOrdinal_omega.mem hnω),
      fun hlim ↦ ?_, fun x hx hxn hxlim ↦ ?_⟩
    · have hlim' := isLimitOrdinal_imp_isLimitOrd hjT hn hlim
      exact ((Ordinal.omega0_le_of_isSuccLimit (isLimitOrd_iff_isSuccLimit.mp hlim').2).not_gt
        hnlt).elim
    · have hlim' := isLimitOrdinal_imp_isLimitOrd hjT hx hxlim
      have hxlt : x.rank < Ordinal.omega0 := (ZFSet.rank_lt_of_mem hxn).trans hnlt
      exact ((Ordinal.omega0_le_of_isSuccLimit (isLimitOrd_iff_isSuccLimit.mp hlim').2).not_gt
        hxlt).elim

end Helpers

attribute [local irreducible] zfMember zfEqual zfNand zfForall zfNeg zfAnd zfOr zfImplies zfIff
  zfExists

/-! ### 2. Lists and formulae in `L` (`§7.3`) -/

section ListsAndFormulaeInL

variable {A₀ env A Z l n p : ZFSet.{u}}

/-- Iterated list-functor replacement holds in `lClass` (`IsMDatatypes.listIterRep`). -/
theorem listIterRep_lClass {A : ZFSet.{u}} (hA : A ∈ lClass) :
    iteratesReplacement lClass (isListFunctor lClass A) ∅ := by
  refine iteratesReplacement_lClass (isF := fun M ↦ isListFunctor M A)
    (fun f g ↦ isListFunctor_reflection (fun _ ↦ A) f g) empty_mem [A]
    (fun _ h ↦ (List.mem_singleton.mp h) ▸ hA) (pF := fun k X Y ↦ listFunctorFm (zfNat k) X Y)
    fun j _ hm ↦ ⟨fun k _ _ hx hy ↦ listFunctorFm_mem_zfFormula (nM k) hx hy,
      fun k xs x y hxs hxsm hx hy ↦ ?_⟩
  have he := zfAppend_mem_zfList (toZFList_mem_zfList hxsm) (toZFList_mem_zfList hm)
  rw [sats_listFunctorFm_iff (nM k) hx hy he, ← shiftVar_zfNat_zero k,
    zfNth_shiftVar_append hxs (nM 0) (toZFList [A]), toZFList_cons, nth0]

/-- Internalized finite list stage `list_N_fm(A, n, Z)`. -/
@[irreducible] noncomputable def listNFm (A n Z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (emptyFm (zfNat 0)) (isIteratesFm
    (fun k X Y ↦ listFunctorFm (shiftVar (k + 1) A) X Y) (zfNat 0) (shiftVar 1 n) (shiftVar 1 Z)))

/-- Formula membership for `listNFm`. -/
theorem listNFm_mem_zfFormula (hA : A ∈ omega) (hn : n ∈ omega) (hZ : Z ∈ omega) :
    listNFm A n Z ∈ zfFormula := by
  rw [listNFm]
  exact exF (andF (emptyFm_mem_zfFormula (nM 0)) (isIteratesFm_mem_zfFormula
    (fun k _ _ hx hy ↦ listFunctorFm_mem_zfFormula (sM (k + 1) hA) hx hy)
    (nM 0) (sM 1 hn) (sM 1 hZ)))

/-- Satisfaction equivalence for `listNFm`. -/
theorem sats_listNFm_iff (hA : A ∈ omega) (hn : n ∈ omega) (hZ : Z ∈ omega)
    (henv : env ∈ zfList A₀) :
    zfSats A₀ (listNFm A n Z) env ↔
      isListN (A₀ : ZFClass.{u}) (zfNth A env) (zfNth n env) (zfNth Z env) := by
  rw [listNFm, isListN_iff']
  have hE := emptyFm_mem_zfFormula (nM 0)
  have hI := isIteratesFm_mem_zfFormula
    (fun k _ _ hx hy ↦ listFunctorFm_mem_zfFormula (sM (k + 1) hA) hx hy)
    (nM 0) (sM 1 hn) (sM 1 hZ)
  rw [Iff.comm, sats_exists_iff (andF hE hI) henv]
  refine exists_congr fun zero ↦ and_congr_right fun hz0 ↦ ?_
  have he1 := cM hz0 henv
  have htr : Tracks2 A₀ (zfCons zero env) (isListFunctor (A₀ : ZFClass.{u}) (zfNth A env))
      (fun k X Y ↦ listFunctorFm (shiftVar (k + 1) A) X Y) := by
    refine ⟨fun k _ _ hx hy ↦ listFunctorFm_mem_zfFormula (sM (k + 1) hA) hx hy,
      fun k xs x y hxs hxsm hx hy ↦ ?_⟩
    rw [sats_listFunctorFm_iff (sM (k + 1) hA) hx hy
        (zfAppend_mem_zfList (toZFList_mem_zfList hxsm) he1),
      ← shiftVar_add k 1 A, zfNth_shiftVar_append hxs (sM 1 hA) (zfCons zero env), sh1 hA]
  rw [sats_and_iff hE hI he1, sats_emptyFm_iff (nM 0) he1,
    sats_isIteratesFm_iff htr (nM 0) (sM 1 hn) (sM 1 hZ) he1, nth0, sh1 hn, sh1 hZ]

/-- Reflection theorem for `isListN`. -/
theorem isListN_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isListN lClass (f x) (g x) (h x))
      (fun i x ↦ isListN (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isListN_iff']
  exact reflects_exists (reflects_and (isEmpty_reflection _) (isIterates_reflection
    (isF := fun q M ↦ isListFunctor M (f q))
    (fun k f₁ f₂ ↦ isListFunctor_reflection (fun x ↦ f (k x)) f₁ f₂)
    pairFst pairSnd (fun x ↦ g x.pairFst) (fun x ↦ h x.pairFst)))

/-- Sequence replacement for finite list stages holds in `lClass` (`IsMDatatypes.listSeqRep`). -/
theorem listSeqRep_lClass {A : ZFSet.{u}} (hA : A ∈ lClass) :
    StrongReplacementAx lClass (fun n z ↦ n ∈ ZFSet.omega ∧ isListN lClass A n z) := by
  refine strongReplacement_of_reflects_sats
    (Q := fun i n z ↦ isFiniteOrdinal (lSet i : ZFClass.{u}) n ∧
      isListN (lSet i : ZFClass.{u}) A n z)
    (fun B _ ↦ reflects_congr (fun b ↦ exists_congr fun n ↦ and_congr_right fun hnL ↦
        and_congr_right fun _ ↦ and_congr_left fun _ ↦ (finiteOrdinal_abs hnL).symm)
      (refl_ex_mem (reflects_and (isFiniteOrdinal_reflection pairSnd)
        (isListN_reflection (fun _ ↦ A) pairSnd pairFst))))
    [A] (fun _ h ↦ (List.mem_singleton.mp h) ▸ hA)
    (zfAnd (finiteOrdinalFm (zfNat 0)) (listNFm (zfNat 3) (zfNat 0) (zfNat 1)))
    (andF (finiteOrdinalFm_mem_zfFormula (nM 0))
      (listNFm_mem_zfFormula (nM 3) (nM 0) (nM 1)))
    fun j _ B hBj hAj b hb n hn ↦ ?_
  have hpsj : toZFList [A] ∈ zfList (lSet j) := toZFList_mem_zfList fun w hw ↦ by
    simp only [List.mem_singleton] at hw; exact hw ▸ hAj A (by simp)
  have he4 := cM hn (cM hb (cM hBj hpsj))
  have hlen0 : zfNat.{u} 0 ∈ zfLength (zfCons n (zfCons b (zfCons B (toZFList [A])))) :=
    zfNat_mem_zfLength_cons hpsj (xs := [n, b, B]) (by simp)
  rw [sats_and_iff (finiteOrdinalFm_mem_zfFormula (nM 0))
      (listNFm_mem_zfFormula (nM 3) (nM 0) (nM 1)) he4,
    sats_finiteOrdinalFm_iff hlen0 he4 (isTransitive_lSet j),
    sats_listNFm_iff (nM 3) (nM 0) (nM 1) he4]
  simp only [nth0, nth1, nth2, nth3, toZFList_cons]

/-- Internalized list-membership formula `mem_list_fm(A, l)`. -/
@[irreducible] noncomputable def memListFm (A l : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfAnd (finiteOrdinalFm (zfNat 1))
    (zfAnd (listNFm (shiftVar 2 A) (zfNat 1) (zfNat 0)) (zfMember (shiftVar 2 l) (zfNat 0)))))

/-- Formula membership for `memListFm`. -/
theorem memListFm_mem_zfFormula (hA : A ∈ omega) (hl : l ∈ omega) : memListFm A l ∈ zfFormula := by
  rw [memListFm]
  exact exF (exF (andF (finiteOrdinalFm_mem_zfFormula (nM 1))
    (andF (listNFm_mem_zfFormula (sM 2 hA) (nM 1) (nM 0)) (memF (sM 2 hl) (nM 0)))))

/-- Satisfaction equivalence for `memListFm`. -/
theorem sats_memListFm_iff (hA : A ∈ omega) (hl : l ∈ omega) (henv : env ∈ zfList A₀)
    (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (memListFm A l) env ↔ memList (A₀ : ZFClass.{u}) (zfNth A env) (zfNth l env) := by
  rw [memListFm, memList_iff']
  have hF := finiteOrdinalFm_mem_zfFormula (nM 1)
  have hL := listNFm_mem_zfFormula (sM 2 hA) (nM 1) (nM 0)
  have hM := memF (sM 2 hl) (nM 0)
  rw [Iff.comm, sats_exists_iff (exF (andF hF (andF hL hM))) henv]
  refine exists_congr fun n' ↦ and_congr_right fun hn' ↦ ?_
  rw [sats_exists_iff (andF hF (andF hL hM)) (cM hn' henv)]
  refine exists_congr fun ln ↦ and_congr_right fun hln ↦ ?_
  have he2 := cM hln (cM hn' henv)
  have hlen1 : zfNat.{u} 1 ∈ zfLength (zfCons ln (zfCons n' env)) :=
    zfNat_mem_zfLength_cons henv (xs := [ln, n']) (by simp)
  rw [sats_and_iff hF (andF hL hM) he2, sats_finiteOrdinalFm_iff hlen1 he2 hA₀,
    sats_and_iff hL hM he2, sats_listNFm_iff (sM 2 hA) (nM 1) (nM 0) he2,
    sats_member_iff (sM 2 hl) (nM 0) he2, nth0, nth1, nth0, sh2 hA, sh1 hA, sh2 hl, sh1 hl]

/-- Reflection theorem for `memList`. -/
theorem memList_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ memList lClass (f x) (g x))
      (fun i x ↦ memList (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [memList_iff']
  exact reflects_exists (reflects_exists (reflects_and (isFiniteOrdinal_reflection _)
    (reflects_and (isListN_reflection _ _ _) (reflects_id _))))

/-- Internalized list-set formula `is_list_fm(A, Z)`. -/
@[irreducible] noncomputable def listFm (A Z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 Z)) (memListFm (shiftVar 1 A) (zfNat 0)))

/-- Formula membership for `listFm`. -/
theorem listFm_mem_zfFormula (hA : A ∈ omega) (hZ : Z ∈ omega) : listFm A Z ∈ zfFormula := by
  rw [listFm]; exact allF (iffF (memF (nM 0) (sM 1 hZ)) (memListFm_mem_zfFormula (sM 1 hA) (nM 0)))

/-- Satisfaction equivalence for `listFm`. -/
theorem sats_listFm_iff (hA : A ∈ omega) (hZ : Z ∈ omega) (henv : env ∈ zfList A₀)
    (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (listFm A Z) env ↔ isList (A₀ : ZFClass.{u}) (zfNth A env) (zfNth Z env) := by
  rw [listFm, isList_iff']
  have hM := memF (nM 0) (sM 1 hZ); have hML := memListFm_mem_zfFormula (sM 1 hA) (nM 0)
  rw [Iff.comm, sats_forall_iff (iffF hM hML) henv]
  refine forall₂_congr fun l hl ↦ ?_
  have he1 := cM hl henv
  rw [sats_iff_iff hM hML he1, sats_member_iff (nM 0) (sM 1 hZ) he1,
    sats_memListFm_iff (sM 1 hA) (nM 0) he1 hA₀, nth0, sh1 hZ, sh1 hA]

/-- Reflection theorem for `isList`. -/
theorem isList_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isList lClass (f x) (g x))
      (fun i x ↦ isList (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isList_iff']; exact refl_iff_mem (memList_reflection _ _)

/-- Iterated formula-functor replacement holds in `lClass` (`IsMDatatypes.formulaIterRep`). -/
theorem formulaIterRep_lClass :
    iteratesReplacement.{u} lClass (isFormulaFunctor lClass) ∅ :=
  iteratesReplacement_lClass (isF := isFormulaFunctor) isFormulaFunctor_reflection empty_mem []
    (fun _ h ↦ (List.not_mem_nil h).elim) (pF := fun _ ↦ formulaFunctorFm)
    fun j _ _ ↦ ⟨fun _ _ _ hx hy ↦ formulaFunctorFm_mem_zfFormula hx hy,
      fun _ _ x y _ hxsm hx hy ↦ sats_formulaFunctorFm_iff hx hy
        (by rw [zfAppend_toZFList, List.append_nil]; exact toZFList_mem_zfList hxsm)
        (isTransitive_lSet j)⟩

/-- Internalized finite formula stage `formula_N_fm(n, Z)`. -/
@[irreducible] noncomputable def formulaNFm (n Z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (emptyFm (zfNat 0)) (isIteratesFm
    (fun _ ↦ formulaFunctorFm) (zfNat 0) (shiftVar 1 n) (shiftVar 1 Z)))

/-- Formula membership for `formulaNFm`. -/
theorem formulaNFm_mem_zfFormula (hn : n ∈ omega) (hZ : Z ∈ omega) :
    formulaNFm n Z ∈ zfFormula := by
  rw [formulaNFm]
  exact exF (andF (emptyFm_mem_zfFormula (nM 0)) (isIteratesFm_mem_zfFormula
    (fun _ _ _ hx hy ↦ formulaFunctorFm_mem_zfFormula hx hy) (nM 0) (sM 1 hn) (sM 1 hZ)))

/-- Satisfaction equivalence for `formulaNFm`. -/
theorem sats_formulaNFm_iff (hn : n ∈ omega) (hZ : Z ∈ omega) (henv : env ∈ zfList A₀)
    (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (formulaNFm n Z) env ↔ isFormulaN (A₀ : ZFClass.{u}) (zfNth n env) (zfNth Z env) := by
  rw [formulaNFm, isFormulaN_iff']
  have hE := emptyFm_mem_zfFormula (nM 0)
  have hI := isIteratesFm_mem_zfFormula (fun _ _ _ hx hy ↦ formulaFunctorFm_mem_zfFormula hx hy)
    (nM 0) (sM 1 hn) (sM 1 hZ)
  rw [Iff.comm, sats_exists_iff (andF hE hI) henv]
  refine exists_congr fun zero ↦ and_congr_right fun hz0 ↦ ?_
  have he1 := cM hz0 henv
  have htr : Tracks2 A₀ (zfCons zero env) (isFormulaFunctor (A₀ : ZFClass.{u}))
      (fun _ ↦ formulaFunctorFm) :=
    ⟨fun _ _ _ hx hy ↦ formulaFunctorFm_mem_zfFormula hx hy, fun _ _ _ _ _ hxsm hx hy ↦
      sats_formulaFunctorFm_iff hx hy (zfAppend_mem_zfList (toZFList_mem_zfList hxsm) he1) hA₀⟩
  rw [sats_and_iff hE hI he1, sats_emptyFm_iff (nM 0) he1,
    sats_isIteratesFm_iff htr (nM 0) (sM 1 hn) (sM 1 hZ) he1, nth0, sh1 hn, sh1 hZ]

/-- Reflection theorem for `isFormulaN`. -/
theorem isFormulaN_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isFormulaN lClass (f x) (g x))
      (fun i x ↦ isFormulaN (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isFormulaN_iff']
  exact reflects_exists (reflects_and (isEmpty_reflection _) (isIterates_reflection
    (isF := fun _ M ↦ isFormulaFunctor M) (fun _ ↦ isFormulaFunctor_reflection)
    id pairSnd (fun x ↦ f x.pairFst) (fun x ↦ g x.pairFst)))

/-- Sequence replacement for finite formula stages holds in `lClass` (`IsMDatatypes.formulaSeqRep`).
-/
theorem formulaSeqRep_lClass :
    StrongReplacementAx.{u} lClass (fun n z ↦ n ∈ ZFSet.omega ∧ isFormulaN lClass n z) := by
  refine strongReplacement_of_reflects_sats
    (Q := fun i n z ↦ isFiniteOrdinal (lSet i : ZFClass.{u}) n ∧
      isFormulaN (lSet i : ZFClass.{u}) n z)
    (fun B _ ↦ reflects_congr (fun b ↦ exists_congr fun n ↦ and_congr_right fun hnL ↦
        and_congr_right fun _ ↦ and_congr_left fun _ ↦ (finiteOrdinal_abs hnL).symm)
      (refl_ex_mem (reflects_and (isFiniteOrdinal_reflection pairSnd)
        (isFormulaN_reflection pairSnd pairFst))))
    [] (fun _ h ↦ (List.not_mem_nil h).elim)
    (zfAnd (finiteOrdinalFm (zfNat 0)) (formulaNFm (zfNat 0) (zfNat 1)))
    (andF (finiteOrdinalFm_mem_zfFormula (nM 0)) (formulaNFm_mem_zfFormula (nM 0) (nM 1)))
    fun j _ B hBj _ b hb n hn ↦ ?_
  have hnil : toZFList ([] : List ZFSet.{u}) ∈ zfList (lSet j) :=
    toZFList_mem_zfList fun _ h ↦ (List.not_mem_nil h).elim
  have he3 := cM hn (cM hb (cM hBj hnil))
  have hlen0 : zfNat.{u} 0 ∈ zfLength (zfCons n (zfCons b (zfCons B (toZFList [])))) :=
    zfNat_mem_zfLength_cons hnil (xs := [n, b, B]) (by simp)
  rw [sats_and_iff (finiteOrdinalFm_mem_zfFormula (nM 0)) (formulaNFm_mem_zfFormula (nM 0) (nM 1))
      he3, sats_finiteOrdinalFm_iff hlen0 he3 (isTransitive_lSet j),
    sats_formulaNFm_iff (nM 0) (nM 1) he3 (isTransitive_lSet j)]
  simp only [nth0, nth1]

/-- Internalized formula-membership formula `mem_formula_fm(p)`. -/
@[irreducible] noncomputable def memFormulaFm (p : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfAnd (finiteOrdinalFm (zfNat 1))
    (zfAnd (formulaNFm (zfNat 1) (zfNat 0)) (zfMember (shiftVar 2 p) (zfNat 0)))))

/-- Formula membership for `memFormulaFm`. -/
theorem memFormulaFm_mem_zfFormula (hp : p ∈ omega) : memFormulaFm p ∈ zfFormula := by
  rw [memFormulaFm]
  exact exF (exF (andF (finiteOrdinalFm_mem_zfFormula (nM 1))
    (andF (formulaNFm_mem_zfFormula (nM 1) (nM 0)) (memF (sM 2 hp) (nM 0)))))

/-- Satisfaction equivalence for `memFormulaFm`. -/
theorem sats_memFormulaFm_iff (hp : p ∈ omega) (henv : env ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (memFormulaFm p) env ↔ memFormula (A₀ : ZFClass.{u}) (zfNth p env) := by
  rw [memFormulaFm, memFormula_iff']
  have hF := finiteOrdinalFm_mem_zfFormula (nM 1); have hN := formulaNFm_mem_zfFormula (nM 1) (nM 0)
  have hM := memF (sM 2 hp) (nM 0)
  rw [Iff.comm, sats_exists_iff (exF (andF hF (andF hN hM))) henv]
  refine exists_congr fun n' ↦ and_congr_right fun hn' ↦ ?_
  rw [sats_exists_iff (andF hF (andF hN hM)) (cM hn' henv)]
  refine exists_congr fun fn ↦ and_congr_right fun hfn ↦ ?_
  have he2 := cM hfn (cM hn' henv)
  have hlen1 : zfNat.{u} 1 ∈ zfLength (zfCons fn (zfCons n' env)) :=
    zfNat_mem_zfLength_cons henv (xs := [fn, n']) (by simp)
  rw [sats_and_iff hF (andF hN hM) he2, sats_finiteOrdinalFm_iff hlen1 he2 hA₀,
    sats_and_iff hN hM he2, sats_formulaNFm_iff (nM 1) (nM 0) he2 hA₀,
    sats_member_iff (sM 2 hp) (nM 0) he2, nth0, nth1, nth0, sh2 hp, sh1 hp]

/-- Reflection theorem for `memFormula`. -/
theorem memFormula_reflection (f : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ memFormula lClass (f x))
      (fun i x ↦ memFormula (lSet i : ZFClass.{u}) (f x)) := by
  simp only [memFormula_iff']
  exact reflects_exists (reflects_exists (reflects_and (isFiniteOrdinal_reflection _)
    (reflects_and (isFormulaN_reflection _ _) (reflects_id _))))

/-- Internalized formula-set formula `is_formula_fm(Z)`. -/
@[irreducible] noncomputable def formulaFm (Z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 Z)) (memFormulaFm (zfNat 0)))

/-- Formula membership for `formulaFm`. -/
theorem formulaFm_mem_zfFormula (hZ : Z ∈ omega) : formulaFm Z ∈ zfFormula := by
  rw [formulaFm]; exact allF (iffF (memF (nM 0) (sM 1 hZ)) (memFormulaFm_mem_zfFormula (nM 0)))

/-- Satisfaction equivalence for `formulaFm`. -/
theorem sats_formulaFm_iff (hZ : Z ∈ omega) (henv : env ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (formulaFm Z) env ↔ isFormula (A₀ : ZFClass.{u}) (zfNth Z env) := by
  rw [formulaFm, isFormula_iff']
  have hM := memF (nM 0) (sM 1 hZ); have hMF := memFormulaFm_mem_zfFormula (nM 0)
  rw [Iff.comm, sats_forall_iff (iffF hM hMF) henv]
  refine forall₂_congr fun p hp ↦ ?_
  have he1 := cM hp henv
  rw [sats_iff_iff hM hMF he1, sats_member_iff (nM 0) (sM 1 hZ) he1,
    sats_memFormulaFm_iff (nM 0) he1 hA₀, nth0, sh1 hZ]

/-- Reflection theorem for `isFormula`. -/
theorem isFormula_reflection (f : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isFormula lClass (f x))
      (fun i x ↦ isFormula (lSet i : ZFClass.{u}) (f x)) := by
  simp only [isFormula_iff']; exact refl_iff_mem (memFormula_reflection _)

end ListsAndFormulaeInL

/-! ### 3. List indexing (`nth`), `IsMDatatypes lClass`, `∈`-closure, and `transrec` (§7.3–§7.5) -/

section NthEcloseAndTransrec

variable {A₀ env A Z a l n u' z : ZFSet.{u}}

/-- Iterated tail replacement for `nth` holds in `lClass` (`IsMDatatypes.nthIterRep`). -/
theorem nthIterRep_lClass {l : ZFSet.{u}} (hl : l ∈ lClass) :
    iteratesReplacement lClass (isTl lClass) l :=
  iteratesReplacement_lClass (isF := isTl) isTl_reflection hl []
    (fun _ h ↦ (List.not_mem_nil h).elim) (pF := fun _ ↦ tlFm)
    fun _ _ _ ↦ ⟨fun _ _ _ hx hy ↦ tlFm_mem_zfFormula hx hy,
      fun _ _ x y _ hxsm hx hy ↦ sats_tlFm_iff hx hy
        (by rw [zfAppend_toZFList, List.append_nil]; exact toZFList_mem_zfList hxsm)⟩

/-- Gödel's constructible universe `lClass` satisfies `IsMDatatypes` (`§7.3`). -/
instance instIsMDatatypesLClass : IsMDatatypes (lClass.{u}) where
  listIterRep _ hA := listIterRep_lClass hA
  listSeqRep _ hA := listSeqRep_lClass hA
  formulaIterRep := formulaIterRep_lClass
  formulaSeqRep := formulaSeqRep_lClass
  nthIterRep _ hl := nthIterRep_lClass hl

/-- Internalized list indexing formula `nth_fm(n, l, Z)`. -/
@[irreducible] noncomputable def nthFm (n l Z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (isIteratesFm (fun _ ↦ tlFm) (shiftVar 1 l) (shiftVar 1 n) (zfNat 0))
    (hdFm (zfNat 0) (shiftVar 1 Z)))

/-- Formula membership for `nthFm`. -/
theorem nthFm_mem_zfFormula (hn : n ∈ omega) (hl : l ∈ omega) (hZ : Z ∈ omega) :
    nthFm n l Z ∈ zfFormula := by
  rw [nthFm]
  exact exF (andF (isIteratesFm_mem_zfFormula (fun _ _ _ hx hy ↦ tlFm_mem_zfFormula hx hy)
    (sM 1 hl) (sM 1 hn) (nM 0)) (hdFm_mem_zfFormula (nM 0) (sM 1 hZ)))

/-- Satisfaction equivalence for `nthFm`. -/
theorem sats_nthFm_iff (hn : n ∈ omega) (hl : l ∈ omega) (hZ : Z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (nthFm n l Z) env ↔
      isNth (A₀ : ZFClass.{u}) (zfNth n env) (zfNth l env) (zfNth Z env) := by
  rw [nthFm, isNth_iff']
  have hI := isIteratesFm_mem_zfFormula (fun _ _ _ hx hy ↦ tlFm_mem_zfFormula hx hy)
    (sM 1 hl) (sM 1 hn) (nM 0)
  have hH := hdFm_mem_zfFormula (nM 0) (sM 1 hZ)
  rw [Iff.comm, sats_exists_iff (andF hI hH) henv]
  refine exists_congr fun X ↦ and_congr_right fun hX ↦ ?_
  have he1 := cM hX henv
  have htr : Tracks2 A₀ (zfCons X env) (isTl (A₀ : ZFClass.{u})) (fun _ ↦ tlFm) :=
    ⟨fun _ _ _ hx hy ↦ tlFm_mem_zfFormula hx hy, fun _ _ x y _ hxsm hx hy ↦
      sats_tlFm_iff hx hy (zfAppend_mem_zfList (toZFList_mem_zfList hxsm) he1)⟩
  rw [sats_and_iff hI hH he1, sats_isIteratesFm_iff htr (sM 1 hl) (sM 1 hn) (nM 0) he1,
    sats_hdFm_iff (nM 0) (sM 1 hZ) he1, nth0, sh1 hl, sh1 hn, sh1 hZ]

/-- Reflection theorem for `isNth`. -/
theorem isNth_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isNth lClass (f x) (g x) (h x))
      (fun i x ↦ isNth (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isNth_iff']
  exact reflects_exists (reflects_and (isIterates_reflection (isF := fun _ ↦ isTl)
    (fun _ ↦ isTl_reflection) id (fun x ↦ g x.pairFst) (fun x ↦ f x.pairFst) pairSnd)
    (isHd_reflection _ _))

/-- Iterated union replacement for `eclose` holds in `lClass` (`IsMEclose.ecloseIterRep`). -/
theorem ecloseIterRep_lClass {A : ZFSet.{u}} (hA : A ∈ lClass) :
    iteratesReplacement lClass (isBigUnion lClass) A :=
  iteratesReplacement_lClass (isF := isBigUnion) isBigUnion_reflection hA []
    (fun _ h ↦ (List.not_mem_nil h).elim) (pF := fun _ ↦ bigUnionFm)
    fun _ _ _ ↦ ⟨fun _ _ _ hx hy ↦ bigUnionFm_mem_zfFormula hx hy,
      fun _ _ x y _ hxsm hx hy ↦ sats_bigUnionFm_iff hx hy
        (by rw [zfAppend_toZFList, List.append_nil]; exact toZFList_mem_zfList hxsm)⟩

/-- Internalized `∈`-closure membership formula `mem_eclose_fm(A, u)`. -/
@[irreducible] noncomputable def memEcloseFm (A u' : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfAnd (finiteOrdinalFm (zfNat 1)) (zfAnd
    (isIteratesFm (fun _ ↦ bigUnionFm) (shiftVar 2 A) (zfNat 1) (zfNat 0))
    (zfMember (shiftVar 2 u') (zfNat 0)))))

/-- Formula membership for `memEcloseFm`. -/
theorem memEcloseFm_mem_zfFormula (hA : A ∈ omega) (hu : u' ∈ omega) :
    memEcloseFm A u' ∈ zfFormula := by
  rw [memEcloseFm]
  exact exF (exF (andF (finiteOrdinalFm_mem_zfFormula (nM 1))
    (andF (isIteratesFm_mem_zfFormula (fun _ _ _ hx hy ↦ bigUnionFm_mem_zfFormula hx hy)
      (sM 2 hA) (nM 1) (nM 0)) (memF (sM 2 hu) (nM 0)))))

/-- Satisfaction equivalence for `memEcloseFm`. -/
theorem sats_memEcloseFm_iff (hA : A ∈ omega) (hu : u' ∈ omega) (henv : env ∈ zfList A₀)
    (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (memEcloseFm A u') env ↔
      memEclose (A₀ : ZFClass.{u}) (zfNth A env) (zfNth u' env) := by
  rw [memEcloseFm, memEclose_iff']
  have hF := finiteOrdinalFm_mem_zfFormula (nM 1)
  have hI := isIteratesFm_mem_zfFormula (fun _ _ _ hx hy ↦ bigUnionFm_mem_zfFormula hx hy)
    (sM 2 hA) (nM 1) (nM 0)
  have hM := memF (sM 2 hu) (nM 0)
  rw [Iff.comm, sats_exists_iff (exF (andF hF (andF hI hM))) henv]
  refine exists_congr fun n' ↦ and_congr_right fun hn' ↦ ?_
  rw [sats_exists_iff (andF hF (andF hI hM)) (cM hn' henv)]
  refine exists_congr fun en ↦ and_congr_right fun hen ↦ ?_
  let e2 := zfCons en (zfCons n' env)
  have he2 : e2 ∈ zfList A₀ := cM hen (cM hn' henv)
  have hlen1 : zfNat.{u} 1 ∈ zfLength e2 :=
    zfNat_mem_zfLength_cons henv (xs := [en, n']) (by simp)
  have htr : Tracks2 A₀ e2 (isBigUnion (A₀ : ZFClass.{u})) (fun _ ↦ bigUnionFm) :=
    ⟨fun _ _ _ hx hy ↦ bigUnionFm_mem_zfFormula hx hy, fun _ _ x y _ hxsm hx hy ↦
      sats_bigUnionFm_iff hx hy (zfAppend_mem_zfList (toZFList_mem_zfList hxsm) he2)⟩
  rw [sats_and_iff hF (andF hI hM) he2, sats_finiteOrdinalFm_iff hlen1 he2 hA₀,
    sats_and_iff hI hM he2, sats_isIteratesFm_iff htr (sM 2 hA) (nM 1) (nM 0) he2,
    sats_member_iff (sM 2 hu) (nM 0) he2]
  simp only [e2, nth0, nth1, sh2 hA, sh1 hA, sh2 hu, sh1 hu]

/-- Reflection theorem for `memEclose`. -/
theorem memEclose_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ memEclose lClass (f x) (g x))
      (fun i x ↦ memEclose (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [memEclose_iff']
  exact reflects_exists (reflects_exists (reflects_and (isFiniteOrdinal_reflection _)
    (reflects_and (isIterates_reflection (isF := fun _ ↦ isBigUnion)
      (fun _ ↦ isBigUnion_reflection) id (fun x ↦ f x.pairFst.pairFst)
      (fun x ↦ x.pairFst.pairSnd) pairSnd) (reflects_id _))))

/-- Sequence replacement for finite union stages of `eclose` holds in `lClass`
(`IsMEclose.ecloseSeqRep`). -/
theorem ecloseSeqRep_lClass {A : ZFSet.{u}} (hA : A ∈ lClass) :
    StrongReplacementAx lClass
      (fun n z ↦ n ∈ ZFSet.omega ∧ isIterates lClass (isBigUnion lClass) A n z) := by
  refine strongReplacement_of_reflects_sats
    (Q := fun i n z ↦ isFiniteOrdinal (lSet i : ZFClass.{u}) n ∧
      isIterates (lSet i : ZFClass.{u}) (isBigUnion (lSet i : ZFClass.{u})) A n z)
    (fun B _ ↦ reflects_congr (fun b ↦ exists_congr fun n ↦ and_congr_right fun hnL ↦
        and_congr_right fun _ ↦ and_congr_left fun _ ↦ (finiteOrdinal_abs hnL).symm)
      (refl_ex_mem (reflects_and (isFiniteOrdinal_reflection pairSnd) (isIterates_reflection
        (isF := fun _ ↦ isBigUnion) (fun _ ↦ isBigUnion_reflection) id
        (fun _ ↦ A) pairSnd pairFst))))
    [A] (fun _ h ↦ (List.mem_singleton.mp h) ▸ hA)
    (zfAnd (finiteOrdinalFm (zfNat 0))
      (isIteratesFm (fun _ ↦ bigUnionFm) (zfNat 3) (zfNat 0) (zfNat 1)))
    (andF (finiteOrdinalFm_mem_zfFormula (nM 0)) (isIteratesFm_mem_zfFormula
      (fun _ _ _ hx hy ↦ bigUnionFm_mem_zfFormula hx hy) (nM 3) (nM 0) (nM 1)))
    fun j _ B hBj hAj b hb n hn ↦ ?_
  have hpsj : toZFList [A] ∈ zfList (lSet j) := toZFList_mem_zfList fun w hw ↦ by
    simp only [List.mem_singleton] at hw; exact hw ▸ hAj A (by simp)
  have he4 := cM hn (cM hb (cM hBj hpsj))
  have hlen0 : zfNat.{u} 0 ∈ zfLength (zfCons n (zfCons b (zfCons B (toZFList [A])))) :=
    zfNat_mem_zfLength_cons hpsj (xs := [n, b, B]) (by simp)
  have htr : Tracks2 (lSet j) (zfCons n (zfCons b (zfCons B (toZFList [A]))))
      (isBigUnion (lSet j : ZFClass.{u})) (fun _ ↦ bigUnionFm) :=
    ⟨fun _ _ _ hx hy ↦ bigUnionFm_mem_zfFormula hx hy, fun _ _ x y _ hxsm hx hy ↦
      sats_bigUnionFm_iff hx hy (zfAppend_mem_zfList (toZFList_mem_zfList hxsm) he4)⟩
  rw [sats_and_iff (finiteOrdinalFm_mem_zfFormula (nM 0))
      (isIteratesFm_mem_zfFormula (fun _ _ _ hx hy ↦ bigUnionFm_mem_zfFormula hx hy)
        (nM 3) (nM 0) (nM 1)) he4,
    sats_finiteOrdinalFm_iff hlen0 he4 (isTransitive_lSet j),
    sats_isIteratesFm_iff htr (nM 3) (nM 0) (nM 1) he4]
  simp only [nth0, nth1, nth2, nth3, toZFList_cons]

/-- Gödel's constructible universe `lClass` satisfies `IsMEclose` (`§7.4`). -/
instance instIsMEcloseLClass : IsMEclose (lClass.{u}) where
  ecloseIterRep _ hA := ecloseIterRep_lClass hA
  ecloseSeqRep _ hA := ecloseSeqRep_lClass hA

/-- Internalized `∈`-closure formula `is_eclose_fm(A, Z)`. -/
@[irreducible] noncomputable def ecloseFm (A Z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 Z)) (memEcloseFm (shiftVar 1 A) (zfNat 0)))

/-- Formula membership for `ecloseFm`. -/
theorem ecloseFm_mem_zfFormula (hA : A ∈ omega) (hZ : Z ∈ omega) : ecloseFm A Z ∈ zfFormula := by
  rw [ecloseFm]
  exact allF (iffF (memF (nM 0) (sM 1 hZ)) (memEcloseFm_mem_zfFormula (sM 1 hA) (nM 0)))

/-- Satisfaction equivalence for `ecloseFm`. -/
theorem sats_ecloseFm_iff (hA : A ∈ omega) (hZ : Z ∈ omega) (henv : env ∈ zfList A₀)
    (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (ecloseFm A Z) env ↔ isEclose (A₀ : ZFClass.{u}) (zfNth A env) (zfNth Z env) := by
  rw [ecloseFm, isEclose_iff']
  have hM := memF (nM 0) (sM 1 hZ); have hME := memEcloseFm_mem_zfFormula (sM 1 hA) (nM 0)
  rw [Iff.comm, sats_forall_iff (iffF hM hME) henv]
  refine forall₂_congr fun u' hu' ↦ ?_
  have he1 := cM hu' henv
  rw [sats_iff_iff hM hME he1, sats_member_iff (nM 0) (sM 1 hZ) he1,
    sats_memEcloseFm_iff (sM 1 hA) (nM 0) he1 hA₀, nth0, sh1 hZ, sh1 hA]

/-- Reflection theorem for `isEclose`. -/
theorem isEclose_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isEclose lClass (f x) (g x))
      (fun i x ↦ isEclose (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isEclose_iff']; exact refl_iff_mem (memEclose_reflection _ _)

/-- Generic `transrecReplacement` theorem for any reflected & tracked body `MH` in `lClass`
(`§7.5`). -/
theorem transrecReplacement_lClass
    {MH : ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hRefl : ∀ f₁ f₂ f₃ : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ MH lClass (f₁ x) (f₂ x) (f₃ x))
        (fun i x ↦ MH (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x)))
    {a : ZFSet.{u}} (ha : a ∈ lClass) (ps : List ZFSet.{u}) (hps : ∀ b ∈ ps, b ∈ lClass)
    {pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hpMH : ∀ j : ZFSet.{u}, j.IsOrdinal → (∀ b ∈ ps, b ∈ lSet j) →
      Tracks3 (lSet j) (toZFList ps) (MH (lSet j : ZFClass.{u})) pMH) :
    transrecReplacement lClass (MH lClass) a := by
  have haM := singleton_mem ha
  exact wfrecReplacement_lClass hRefl (zfMemrel_mem (eclose_mem haM)) ps hps hpMH

/-- Internalized `isTransrec` formula using a shifted ternary builder `pMH`. -/
@[irreducible] noncomputable def isTransrecFm
    (pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (a z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfExists (zfAnd (upairFm (shiftVar 3 a) (shiftVar 3 a) (zfNat 2)) (zfAnd
    (ecloseFm (zfNat 2) (zfNat 1)) (zfAnd (memrelFm (zfNat 1) (zfNat 0))
    (isWfrecFm (fun k ↦ pMH (k + 3)) (zfNat 0) (shiftVar 3 a) (shiftVar 3 z)))))))

/-- Formula membership for `isTransrecFm`. -/
theorem isTransrecFm_mem_zfFormula {pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hpMH : ∀ k x y z, x ∈ omega → y ∈ omega → z ∈ omega → pMH k x y z ∈ zfFormula)
    (ha : a ∈ omega) (hz : z ∈ omega) : isTransrecFm pMH a z ∈ zfFormula := by
  rw [isTransrecFm]
  exact exF (exF (exF (andF (upairFm_mem_zfFormula (sM 3 ha) (sM 3 ha) (nM 2)) (andF
    (ecloseFm_mem_zfFormula (nM 2) (nM 1)) (andF (memrelFm_mem_zfFormula (nM 1) (nM 0))
    (isWfrecFm_mem_zfFormula (fun k ↦ hpMH (k + 3)) (nM 0) (sM 3 ha) (sM 3 hz)))))))

/-- Satisfaction equivalence for `isTransrecFm`. -/
theorem sats_isTransrecFm_iff {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (hpMH : Tracks3 A₀ env MH pMH)
    (ha : a ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (isTransrecFm pMH a z) env ↔
      isTransrec (A₀ : ZFClass.{u}) MH (zfNth a env) (zfNth z env) := by
  rw [isTransrecFm, isTransrec_iff']
  have hU := upairFm_mem_zfFormula (sM 3 ha) (sM 3 ha) (nM 2)
  have hE := ecloseFm_mem_zfFormula (nM 2) (nM 1)
  have hM := memrelFm_mem_zfFormula (nM 1) (nM 0)
  have hW := isWfrecFm_mem_zfFormula (fun k ↦ hpMH.1 (k + 3)) (nM 0) (sM 3 ha) (sM 3 hz)
  rw [Iff.comm, sats_exists_iff (exF (exF (andF hU (andF hE (andF hM hW))))) henv]
  refine exists_congr fun sa ↦ and_congr_right fun hsa ↦ ?_
  rw [sats_exists_iff (exF (andF hU (andF hE (andF hM hW)))) (cM hsa henv)]
  refine exists_congr fun esa ↦ and_congr_right fun hesa ↦ ?_
  rw [sats_exists_iff (andF hU (andF hE (andF hM hW))) (cM hesa (cM hsa henv))]
  refine exists_congr fun mesa ↦ and_congr_right fun hmesa ↦ ?_
  let e3 := zfCons mesa (zfCons esa (zfCons sa env))
  have he3 : e3 ∈ zfList A₀ := cM hmesa (cM hesa (cM hsa henv))
  have he3' : e3 = zfAppend (toZFList [mesa, esa, sa]) env :=
    (zfAppend_toZFList_cons [mesa, esa, sa] env).symm
  have hp3 : Tracks3 A₀ e3 MH (fun k ↦ pMH (k + 3)) := by
    rw [he3']; exact tracks3_prepend hpMH (d := 3) (ys := [mesa, esa, sa]) rfl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro w (rfl | rfl | rfl) <;> assumption)
  rw [sats_and_iff hU (andF hE (andF hM hW)) he3,
    sats_upairFm_iff (sM 3 ha) (sM 3 ha) (nM 2) he3, sats_and_iff hE (andF hM hW) he3,
    sats_ecloseFm_iff (nM 2) (nM 1) he3 hA₀, sats_and_iff hM hW he3,
    sats_memrelFm_iff (nM 1) (nM 0) he3,
    sats_isWfrecFm_iff hp3 (nM 0) (sM 3 ha) (sM 3 hz) he3]
  simp only [e3, nth0, nth1, nth2, sh3 ha, sh2 ha, sh1 ha, sh3 hz, sh2 hz, sh1 hz]

/-- Reflection theorem for `isTransrec`. -/
theorem isTransrec_reflection
    {MH : ZFSet.{u} → ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hMH : ∀ k f₁ f₂ f₃ : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ MH (k x) lClass (f₁ x) (f₂ x) (f₃ x))
        (fun i x ↦ MH (k x) (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x)))
    (q a z : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isTransrec lClass (MH (q x) lClass) (a x) (z x))
      (fun i x ↦ isTransrec (lSet i : ZFClass.{u}) (MH (q x) (lSet i : ZFClass.{u}))
        (a x) (z x)) := by
  simp only [isTransrec_iff']
  refine reflects_exists (reflects_exists (reflects_exists (reflects_and
    (isUpair_reflection _ _ _) (reflects_and (isEclose_reflection _ _) (reflects_and
    (isMemrel_reflection _ _) ?_)))))
  exact isWfrec_reflection hMH (fun x ↦ q x.pairFst.pairFst.pairFst) pairSnd
    (fun x ↦ a x.pairFst.pairFst.pairFst) (fun x ↦ z x.pairFst.pairFst.pairFst)

end NthEcloseAndTransrec

end Papers.arxiv_2104_12674

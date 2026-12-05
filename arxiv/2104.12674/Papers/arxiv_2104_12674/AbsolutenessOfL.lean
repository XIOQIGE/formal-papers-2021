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

public import Papers.arxiv_2104_12674.DPowAbsoluteness

/-!
# Absoluteness of Constructibility and `(V = L)^L` (`arxiv-2104.12674`, §8.4)

This module formalizes Section 8.4 of Lawrence C. Paulson, *"The Relative Consistency of the
Axiom of Choice Mechanized Using Isabelle/ZF"* (`arXiv:2104.12674v1`), proved under standard
Lean axioms.

## Main declarations

* **Relativized constructible hierarchy & `IsMConstructible`**: `isLsetBody`, `isLset`,
  `IsMConstructible` (extending `IsMSatisfies`), `instIsMConstructibleUniv`, `dPow'_mem`,
  `dPow'_abs`, `lSetUnion_mem`, `lSetBody_abs`, `lSet_mem`, and `lSet_abs`.
* **Models in `L`**: `lsetBodyFm`, `lsetBodyFm_mem_zfFormula`, `sats_lsetBodyFm_iff`,
  `isLsetBody_reflection`, `lSetUnionRep_lClass`, `lSetTransrecRep_lClass`,
  `instIsMConstructibleLClass`, `dPow'_mem_lClass`, `dPow'_abs_lClass`, `lSet_mem_lClass`,
  and `lSet_abs_lClass`.
* **Relativized `V = L` in `L`**: `constructible`, `mem_lClass_of_constructible`,
  `constructible_iff_mem_lClass_of_ordinal_mem`, `constructible_univ_iff`, `constructible_lClass`,
  `constructible_lClass_iff`, `vEqualsL_rel_lClass`, and `isInnerModel_lClass`.

## Source correspondence

* Section 8.4 (`Absoluteness of Constructibility`, `paper.tex` lines 3526–3598).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12674

open ZFSet

universe u

/-! ### 1. Local shorthands -/

section Helpers

variable {A₀ : ZFSet.{u}}

private lemma nM (k : ℕ) : ZFSet.zfNat.{u} k ∈ omega := ZFSet.zfNat_mem_omega k

private lemma sM (n : ℕ) {x : ZFSet.{u}} (hx : x ∈ omega) : shiftVar n x ∈ omega :=
  shiftVar_mem_omega n hx

private lemma cM {a e : ZFSet.{u}} (ha : a ∈ A₀) (he : e ∈ zfList A₀) :
    zfCons a e ∈ zfList A₀ :=
  zfCons_mem_zfList_iff.mpr ⟨ha, he⟩

private lemma memF {x y : ZFSet.{u}} (hx : x ∈ omega) (hy : y ∈ omega) :
    zfMember x y ∈ zfFormula :=
  zfMember_mem_zfFormula hx hy

private lemma andF {p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfAnd p q ∈ zfFormula :=
  zfAnd_mem_zfFormula hp hq

private lemma iffF {p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfIff p q ∈ zfFormula :=
  zfIff_mem_zfFormula hp hq

private lemma allF {p : ZFSet.{u}} (hp : p ∈ zfFormula) : zfForall p ∈ zfFormula :=
  zfForall_mem_zfFormula hp

private lemma exF {p : ZFSet.{u}} (hp : p ∈ zfFormula) : zfExists p ∈ zfFormula :=
  zfExists_mem_zfFormula hp

private lemma nth0 {a l : ZFSet.{u}} : zfNth (zfNat 0) (zfCons a l) = a := by
  rw [zfNat_zero, zfNth_cons_zero]

private lemma nthS (i : ℕ) {a l : ZFSet.{u}} :
    zfNth (zfNat (i + 1)) (zfCons a l) = zfNth (zfNat i) l := by
  rw [← zfSucc_zfNat, zfNth_cons_succ (nM i)]

private lemma shS (n : ℕ) {a l x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar (n + 1) x) (zfCons a l) = zfNth (shiftVar n x) l := by
  rw [shiftVar_succ]; exact zfNth_cons_succ (sM n hx) a l

private lemma sh1 {a l x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 1 x) (zfCons a l) = zfNth x l :=
  shS 0 hx

private lemma sh2 {a l x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 2 x) (zfCons a l) = zfNth (shiftVar 1 x) l :=
  shS 1 hx

private lemma sh3 {a l x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 3 x) (zfCons a l) = zfNth (shiftVar 2 x) l :=
  shS 2 hx

private lemma sh4 {a l x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 4 x) (zfCons a l) = zfNth (shiftVar 3 x) l :=
  shS 3 hx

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

private lemma univ_separationAx (P : ZFSet.{u} → Prop) :
    SeparationAx (Set.univ : ZFClass.{u}) P := fun z _ ↦
  ⟨z.sep P, Set.mem_univ _, fun _ _ ↦ ZFSet.mem_sep⟩

private lemma univ_strongReplacementAx (P : ZFSet.{u} → ZFSet.{u} → Prop) :
    StrongReplacementAx (Set.univ : ZFClass.{u}) P :=
  strongReplacementAx_of_replacement_of_separation (instIsMBasicUniv.replacement P) fun A _ z _ ↦
    ⟨z.sep (fun b ↦ ∃ x ∈ (Set.univ : ZFClass.{u}), x ∈ A ∧ P x b), Set.mem_univ _,
      fun _ _ ↦ ZFSet.mem_sep⟩

end Helpers

attribute [local irreducible] zfMember zfEqual zfNand zfForall zfNeg zfAnd zfOr zfImplies zfIff
  zfExists

/-! ### 2. Relativized constructible levels and `IsMConstructible` (§8.3–§8.4) -/

section MConstructibleSpec

/-- Relational step body `u = ⋃ y ∈ x, DPow'(f ` y)` for `lSet` recursion (`§8.4`). -/
@[expose] def isLsetBody (M : ZFClass.{u}) (x f u : ZFSet.{u}) : Prop :=
  ∀ z ∈ M, z ∈ u ↔ ∃ y ∈ M, y ∈ x ∧ ∃ fy ∈ M, ∃ dfy ∈ M,
    isFunApply M f y fy ∧ isDPow' M fy dfy ∧ z ∈ dfy

/-- Definitional unfolding of `isLsetBody`. -/
theorem isLsetBody_def (M : ZFClass.{u}) (x f u : ZFSet.{u}) :
    isLsetBody M x f u =
      (∀ z ∈ M, z ∈ u ↔ ∃ y ∈ M, y ∈ x ∧ ∃ fy ∈ M, ∃ dfy ∈ M,
        isFunApply M f y fy ∧ isDPow' M fy dfy ∧ z ∈ dfy) :=
  rfl

/-- Relativized constructible level `is_Lset(M, a, z)` (`§8.4`). -/
@[expose] def isLset (M : ZFClass.{u}) (a z : ZFSet.{u}) : Prop :=
  isTransrec M (isLsetBody M) a z

/-- Definitional unfolding of `isLset`. -/
theorem isLset_def (M : ZFClass.{u}) (a z : ZFSet.{u}) :
    isLset M a z = isTransrec M (isLsetBody M) a z :=
  rfl

/-- Paulson's `M_constructible` locale extending `IsMSatisfies` with the separation and
replacement axioms for `DPow'` and `Lset` (`§8.3–§8.4`). -/
class IsMConstructible (M : ZFClass.{u}) : Prop extends IsMSatisfies M where
  /-- Separation for definable-subset membership `is_DPow_sats(M, A, env, p)`. -/
  dPowSatsSep : ∀ A ∈ M, ∀ env ∈ zfList A, ∀ p ∈ zfFormula,
    SeparationAx M (fun x ↦ isDPowSats M A env p x)
  /-- Replacement for `dPow'` comprehension over `list(A) × formula`. -/
  dPow'Rep : ∀ A ∈ M, StrongReplacementAx M (isDPow'Elem M A)
  /-- Replacement for the indexed union `⋃ y ∈ x, dPow'(f ` y)` in `lSet`. -/
  lSetUnionRep : ∀ f ∈ M, StrongReplacementAx M
    (fun y d ↦ ∃ fy ∈ M, isFunApply M f y fy ∧ isDPow' M fy d)
  /-- Transfinite recursion replacement for `isLsetBody`. -/
  lSetTransrecRep : ∀ i ∈ M, transrecReplacement M (isLsetBody M) i

/-- The ambient universe `Set.univ` satisfies `IsMConstructible`. -/
instance instIsMConstructibleUniv : IsMConstructible (Set.univ : ZFClass.{u}) where
  dPowSatsSep _ _ _ _ _ _ := univ_separationAx _
  dPow'Rep _ _ := univ_strongReplacementAx _
  lSetUnionRep _ _ := univ_strongReplacementAx _
  lSetTransrecRep _ _ := univ_strongReplacementAx _

end MConstructibleSpec

section MConstructibleTheory

variable {M : ZFClass.{u}} [hMC : IsMConstructible M]

/-- Closure of `IsMConstructible` models under `dPow'` (`§8.3`). -/
theorem dPow'_mem {A : ZFSet.{u}} (hA : A ∈ M) : dPow' A ∈ M :=
  dPow'_mem_of_sep_of_rep hA (hMC.dPowSatsSep A hA) (hMC.dPow'Rep A hA)

/-- Absoluteness of `isDPow'` inside `IsMConstructible` models (`§8.3`). -/
@[simp] theorem dPow'_abs {A Z : ZFSet.{u}} (hA : A ∈ M) (hZ : Z ∈ M) :
    isDPow' M A Z ↔ Z = dPow' A :=
  dPow'_abs_of_sep hA hZ (hMC.dPowSatsSep A hA)

/-- Closure of `IsMConstructible` models under the indexed union `⋃ y ∈ x, dPow'(f ` y)`
(`§8.4`). -/
theorem lSetUnion_mem {x f : ZFSet.{u}} (hx : x ∈ M) (hf : f ∈ M) :
    (ZFSet.iUnion fun y : x ↦ dPow' (zfApply f y.1)) ∈ M := by
  let P : ZFSet.{u} → ZFSet.{u} → Prop :=
    fun y d ↦ ∃ fy ∈ M, isFunApply M f y fy ∧ isDPow' M fy d
  have hP : ∀ y ∈ M, ∀ d ∈ M, P y d ↔ d = dPow' (zfApply f y) := by
    intro y hyM d hdM
    constructor
    · rintro ⟨fy, hfyM, hfy, hdp⟩
      rw [funApply_abs hf hyM hfyM] at hfy; subst hfy
      exact (dPow'_abs (funApply_mem hf hyM) hdM).mp hdp
    · intro hd
      have hfyM := funApply_mem hf hyM
      exact ⟨zfApply f y, hfyM, (funApply_abs hf hyM hfyM).mpr rfl,
        (dPow'_abs hfyM hdM).mpr hd⟩
  have huniv : Univalent M x P := fun y hyM _ d₁ hd1 d₂ hd2 h1 h2 ↦
    ((hP y hyM d₁ hd1).mp h1).trans ((hP y hyM d₂ hd2).mp h2).symm
  obtain ⟨Y, hYM, hY⟩ := hMC.lSetUnionRep f hf x hx huniv
  have heq : ZFSet.iUnion (fun y : x ↦ dPow' (zfApply f y.1)) = ⋃₀ Y := by
    ext z
    rw [ZFSet.mem_iUnion, ZFSet.mem_sUnion]
    constructor
    · rintro ⟨⟨y, hyx⟩, hzd⟩
      have hyM := transM hx hyx
      have hdM := dPow'_mem (funApply_mem hf hyM)
      exact ⟨dPow' (zfApply f y),
        (hY _ hdM).mpr ⟨y, hyM, hyx, (hP y hyM _ hdM).mpr rfl⟩, hzd⟩
    · rintro ⟨D, hDY, hzD⟩
      have hDM := transM hYM hDY
      obtain ⟨y, hyM, hyx, hPy⟩ := (hY D hDM).mp hDY
      rw [(hP y hyM D hDM).mp hPy] at hzD
      exact ⟨⟨y, hyx⟩, hzD⟩
  exact heq ▸ sUnion_mem hYM

/-- Absoluteness of `isLsetBody` inside `IsMConstructible` models (`§8.4`). -/
theorem isLsetBody_abs {x f u : ZFSet.{u}} (hx : x ∈ M) (hf : f ∈ M) (hu : u ∈ M) :
    isLsetBody M x f u ↔ u = ZFSet.iUnion fun y : x ↦ dPow' (zfApply f y.1) := by
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_iUnion]
    constructor
    · intro hzu
      obtain ⟨y, _, hyx, fy, hfyM, dfy, hdfyM, hfy, hdp, hzd⟩ := (h z (transM hu hzu)).mp hzu
      have hyM := transM hx hyx
      rw [funApply_abs hf hyM hfyM] at hfy; subst hfy
      rw [dPow'_abs (funApply_mem hf hyM) hdfyM] at hdp; subst hdp
      exact ⟨⟨y, hyx⟩, hzd⟩
    · rintro ⟨⟨y, hyx⟩, hzd⟩
      have hyM := transM hx hyx
      have hfyM := funApply_mem hf hyM
      have hdfyM := dPow'_mem hfyM
      have hzM := transM hdfyM hzd
      exact (h z hzM).mpr ⟨y, hyM, hyx, zfApply f y, hfyM, dPow' (zfApply f y), hdfyM,
        (funApply_abs hf hyM hfyM).mpr rfl, (dPow'_abs hfyM hdfyM).mpr rfl, hzd⟩
  · rintro rfl z hzM
    rw [ZFSet.mem_iUnion]
    constructor
    · rintro ⟨⟨y, hyx⟩, hzd⟩
      have hyM := transM hx hyx
      have hfyM := funApply_mem hf hyM
      have hdfyM := dPow'_mem hfyM
      exact ⟨y, hyM, hyx, zfApply f y, hfyM, dPow' (zfApply f y), hdfyM,
        (funApply_abs hf hyM hfyM).mpr rfl, (dPow'_abs hfyM hdfyM).mpr rfl, hzd⟩
    · rintro ⟨y, _, hyx, fy, hfyM, dfy, hdfyM, hfy, hdp, hzd⟩
      have hyM := transM hx hyx
      rw [funApply_abs hf hyM hfyM] at hfy; subst hfy
      rw [dPow'_abs (funApply_mem hf hyM) hdfyM] at hdp; subst hdp
      exact ⟨⟨y, hyx⟩, hzd⟩

/-- Closure of `IsMConstructible` models under `lSet i` for ordinals `i` (`§8.4`). -/
theorem lSet_mem {i : ZFSet.{u}} (hi : i.IsOrdinal) (hiM : i ∈ M) : lSet i ∈ M := by
  rw [lSet_eq_transrec_dPow']
  exact transrec_mem (hMC.lSetTransrecRep i hiM)
    (fun _ hx _ hf _ hu ↦ isLsetBody_abs hx hf hu) hi hiM
    fun _ hx _ hf _ ↦ lSetUnion_mem hx hf

/-- Absoluteness of `isLset` for ordinals inside `IsMConstructible` models (`§8.4`). -/
@[simp] theorem lSet_abs {i z : ZFSet.{u}} (hi : i.IsOrdinal) (hiM : i ∈ M) (hz : z ∈ M) :
    isLset M i z ↔ z = lSet i := by
  rw [isLset_def, lSet_eq_transrec_dPow']
  exact transrec_abs (hMC.lSetTransrecRep i hiM)
    (fun _ hx _ hf _ hu ↦ isLsetBody_abs hx hf hu) hi hiM hz
    fun _ hx _ hf _ ↦ lSetUnion_mem hx hf

end MConstructibleTheory

/-! ### 3. Internalization of `isLsetBody` and `IsMConstructible lClass` (§8.4) -/

section ConstructibleInL

variable {A₀ e f u x : ZFSet.{u}}

/-- Internalized formula `Lset_body_fm(x, f, u)` (`§8.4`). -/
@[irreducible] noncomputable def lsetBodyFm (x f u : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 u))
    (zfExists (zfAnd (zfMember (zfNat 0) (shiftVar 2 x))
      (zfExists (zfExists (zfAnd (funApplyFm (shiftVar 4 f) (zfNat 2) (zfNat 1))
        (zfAnd (dPow'Fm (zfNat 1) (zfNat 0)) (zfMember (zfNat 3) (zfNat 0)))))))))

/-- Formula membership for `lsetBodyFm`. -/
theorem lsetBodyFm_mem_zfFormula (hx : x ∈ omega) (hf : f ∈ omega) (hu : u ∈ omega) :
    lsetBodyFm x f u ∈ zfFormula := by
  rw [lsetBodyFm]
  exact allF (iffF (memF (nM 0) (sM 1 hu)) (exF (andF (memF (nM 0) (sM 2 hx)) (exF (exF
    (andF (funApplyFm_mem_zfFormula (sM 4 hf) (nM 2) (nM 1))
      (andF (dPow'Fm_mem_zfFormula (nM 1) (nM 0)) (memF (nM 3) (nM 0)))))))))

/-- Satisfaction equivalence for `lsetBodyFm`. -/
theorem sats_lsetBodyFm_iff (hx : x ∈ omega) (hf : f ∈ omega) (hu : u ∈ omega)
    (he : e ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (lsetBodyFm x f u) e ↔
      isLsetBody (A₀ : ZFClass.{u}) (zfNth x e) (zfNth f e) (zfNth u e) := by
  rw [lsetBodyFm, isLsetBody_def]
  have hFA := funApplyFm_mem_zfFormula (sM 4 hf) (nM 2) (nM 1)
  have hDP := dPow'Fm_mem_zfFormula (nM 1) (nM 0)
  have hZM := memF (nM 3) (nM 0)
  have hYM := memF (nM 0) (sM 2 hx)
  have hInner := exF (exF (andF hFA (andF hDP hZM)))
  have hMU := memF (nM 0) (sM 1 hu)
  rw [Iff.comm, sats_forall_iff (iffF hMU (exF (andF hYM hInner))) he]
  refine forall₂_congr fun z hz ↦ ?_
  let e1 := zfCons z e
  have he1 : e1 ∈ zfList A₀ := cM hz he
  rw [sats_iff_iff hMU (exF (andF hYM hInner)) he1,
    sats_member_iff (nM 0) (sM 1 hu) he1, nth0, sh1 hu]
  refine iff_congr Iff.rfl ?_
  rw [Iff.comm, sats_exists_iff (andF hYM hInner) he1]
  refine exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
  let e2 := zfCons y e1
  have he2 : e2 ∈ zfList A₀ := cM hy he1
  rw [sats_and_iff hYM hInner he2, sats_member_iff (nM 0) (sM 2 hx) he2, nth0, sh2 hx, sh1 hx]
  refine and_congr_right fun _ ↦ ?_
  rw [Iff.comm, sats_exists_iff (exF (andF hFA (andF hDP hZM))) he2]
  refine exists_congr fun fy ↦ and_congr_right fun hfy ↦ ?_
  rw [sats_exists_iff (andF hFA (andF hDP hZM)) (cM hfy he2)]
  refine exists_congr fun dfy ↦ and_congr_right fun hdfy ↦ ?_
  let e4 := zfCons dfy (zfCons fy e2)
  have he4 : e4 ∈ zfList A₀ := cM hdfy (cM hfy he2)
  rw [sats_and_iff hFA (andF hDP hZM) he4, sats_and_iff hDP hZM he4,
    sats_funApplyFm_iff (sM 4 hf) (nM 2) (nM 1) he4,
    sats_dPow'Fm_iff (nM 1) (nM 0) he4 hA₀, sats_member_iff (nM 3) (nM 0) he4]
  simp only [e4, e2, e1, nth0, nthS, sh4 hf, sh3 hf, sh2 hf, sh1 hf]

/-- Reflection theorem for `isLsetBody`. -/
theorem isLsetBody_reflection (f₁ f₂ f₃ : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun w ↦ isLsetBody lClass (f₁ w) (f₂ w) (f₃ w))
      (fun i w ↦ isLsetBody (lSet i : ZFClass.{u}) (f₁ w) (f₂ w) (f₃ w)) := by
  simp only [isLsetBody_def]
  exact refl_iff_mem (refl_ex_mem (reflects_exists (reflects_exists (reflects_and
    (isFunApply_reflection _ _ _) (reflects_and (isDPow'_reflection _ _) (reflects_id _))))))

/-- Replacement for the indexed union `⋃ y ∈ x, dPow'(f ` y)` holds in `L` (`§8.4`). -/
theorem lSetUnionRep_lClass {f : ZFSet.{u}} (hf : f ∈ lClass) :
    StrongReplacementAx lClass
      (fun y d ↦ ∃ fy ∈ lClass, isFunApply lClass f y fy ∧ isDPow' lClass fy d) := by
  have hFA := funApplyFm_mem_zfFormula (nM 4) (nM 1) (nM 0)
  have hDP := dPow'Fm_mem_zfFormula (nM 0) (nM 2)
  refine strongReplacement_of_reflects_sats
    (Q := fun i y d ↦ ∃ fy ∈ lSet i, isFunApply (lSet i : ZFClass.{u}) f y fy ∧
      isDPow' (lSet i : ZFClass.{u}) fy d)
    (fun B _ ↦ refl_ex_mem (reflects_exists (reflects_and
      (isFunApply_reflection _ _ _) (isDPow'_reflection _ _))))
    [f] (fun _ hw ↦ (List.mem_singleton.mp hw) ▸ hf)
    (zfExists (zfAnd (funApplyFm (zfNat 4) (zfNat 1) (zfNat 0)) (dPow'Fm (zfNat 0) (zfNat 2))))
    (exF (andF hFA hDP))
    fun j _ B hBj hps d hd y hy ↦ ?_
  have he4 := cM hy (cM hd (cM hBj (toZFList_mem_zfList hps)))
  rw [Iff.comm, sats_exists_iff (andF hFA hDP) he4]
  refine exists_congr fun fy ↦ and_congr_right fun hfy ↦ ?_
  have he5 := cM hfy he4
  rw [sats_and_iff hFA hDP he5, sats_funApplyFm_iff (nM 4) (nM 1) (nM 0) he5,
    sats_dPow'Fm_iff (nM 0) (nM 2) he5 (isTransitive_lSet j)]
  simp only [nth0, nthS, toZFList_cons]

/-- Transfinite recursion replacement for `isLsetBody` holds in `L` (`§8.4`). -/
theorem lSetTransrecRep_lClass {i : ZFSet.{u}} (hi : i ∈ lClass) :
    transrecReplacement lClass (isLsetBody lClass) i := by
  refine transrecReplacement_lClass (MH := isLsetBody) isLsetBody_reflection hi []
    (fun _ h ↦ (List.not_mem_nil h).elim) (pMH := fun _ ↦ lsetBodyFm)
    fun j _ _ ↦ ⟨fun _ _ _ _ hx' hf' hu' ↦ lsetBodyFm_mem_zfFormula hx' hf' hu',
      fun _ _ x' f' u' _ hxsm hx' hf' hu' ↦ ?_⟩
  rw [zfAppend_toZFList, List.append_nil]
  exact sats_lsetBodyFm_iff hx' hf' hu' (toZFList_mem_zfList hxsm) (isTransitive_lSet j)

/-- Gödel's constructible universe `lClass` satisfies `IsMConstructible` (`§8.4`). -/
instance instIsMConstructibleLClass : IsMConstructible (lClass.{u}) where
  dPowSatsSep _ hA _ henv _ hp := dPowSatsSep_lClass hA henv hp
  dPow'Rep _ hA := dPow'Rep_lClass hA
  lSetUnionRep _ hf := lSetUnionRep_lClass hf
  lSetTransrecRep _ hi := lSetTransrecRep_lClass hi

/-- Closure of `lClass` under `dPow'` (`§8.3`). -/
theorem dPow'_mem_lClass {A : ZFSet.{u}} (hA : A ∈ lClass) : dPow' A ∈ lClass :=
  dPow'_mem hA

/-- Absoluteness of `isDPow'` inside `lClass` (`§8.3`). -/
theorem dPow'_abs_lClass {A Z : ZFSet.{u}} (hA : A ∈ lClass) (hZ : Z ∈ lClass) :
    isDPow' lClass A Z ↔ Z = dPow' A :=
  dPow'_abs hA hZ

/-- Closure of `lClass` under `lSet i` for ordinals `i ∈ lClass` (`§8.4`). -/
theorem lSet_mem_lClass {i : ZFSet.{u}} (hi : i.IsOrdinal) (hiL : i ∈ lClass) :
    lSet i ∈ lClass :=
  lSet_mem hi hiL

/-- Absoluteness of `isLset` inside `lClass` (`§8.4`). -/
theorem lSet_abs_lClass {i z : ZFSet.{u}} (hi : i.IsOrdinal) (hiL : i ∈ lClass) (hz : z ∈ lClass) :
    isLset lClass i z ↔ z = lSet i :=
  lSet_abs hi hiL hz

end ConstructibleInL

/-! ### 4. Relativized constructibility and `(V = L)^L` (§8.4) -/

section VEqualsLRel

/-- Paulson's relativized constructibility predicate `constructible(M, x)`:
`∃ i[M]. ∃ Li[M]. ordinal(M, i) ∧ is_Lset(M, i, Li) ∧ x ∈ Li` (`§8.4`). -/
@[expose] def constructible (M : ZFClass.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ i ∈ M, ∃ Li ∈ M, isOrdinal M i ∧ isLset M i Li ∧ x ∈ Li

/-- Definitional unfolding of `constructible`. -/
theorem constructible_def (M : ZFClass.{u}) (x : ZFSet.{u}) :
    constructible M x =
      (∃ i ∈ M, ∃ Li ∈ M, isOrdinal M i ∧ isLset M i Li ∧ x ∈ Li) :=
  rfl

/-- Downward absoluteness: every set constructible inside an `IsMConstructible` model `M` belongs
to the constructible universe `lClass`. -/
theorem mem_lClass_of_constructible {M : ZFClass.{u}} [IsMConstructible M] {x : ZFSet.{u}}
    (hx : constructible M x) : x ∈ lClass := by
  obtain ⟨i, hiM, Li, hLiM, hord, hlset, hxLi⟩ := hx
  have hi : i.IsOrdinal := (ordinal_abs hiM).mp hord
  rw [(lSet_abs hi hiM hLiM).mp hlset] at hxLi
  exact ⟨i, hi, hxLi⟩

/-- Characterization of `constructible M x` in any `IsMConstructible` model containing all
ordinals (`§8.4`). -/
theorem constructible_iff_mem_lClass_of_ordinal_mem {M : ZFClass.{u}} [IsMConstructible M]
    (hord : ∀ i : ZFSet.{u}, i.IsOrdinal → i ∈ M) {x : ZFSet.{u}} :
    constructible M x ↔ x ∈ lClass := by
  refine ⟨mem_lClass_of_constructible, fun hx ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_lClass_iff.mp hx
  have hiM := hord i hi
  have hLiM := lSet_mem hi hiM
  exact ⟨i, hiM, lSet i, hLiM, (ordinal_abs hiM).mpr hi, (lSet_abs hi hiM hLiM).mpr rfl, hxi⟩

/-- In `Set.univ`, `constructible Set.univ x ↔ x ∈ lClass` (`§8.4`). -/
@[simp] theorem constructible_univ_iff {x : ZFSet.{u}} :
    constructible (Set.univ : ZFClass.{u}) x ↔ x ∈ lClass :=
  constructible_iff_mem_lClass_of_ordinal_mem fun _ _ ↦ Set.mem_univ _

/-- Paulson's Main Theorem `(V = L)^L`: every set in `L` is constructible relative to `L` (`§8.4`,
`L(x) ⟹ constructible(L, x)`). -/
theorem constructible_lClass {x : ZFSet.{u}} (hx : x ∈ lClass) : constructible lClass x :=
  (constructible_iff_mem_lClass_of_ordinal_mem fun _ ↦ isOrdinal_mem_lClass).mpr hx

/-- Exact equivalence `constructible lClass x ↔ x ∈ lClass` (`§8.4`). -/
@[simp] theorem constructible_lClass_iff {x : ZFSet.{u}} :
    constructible lClass x ↔ x ∈ lClass :=
  constructible_iff_mem_lClass_of_ordinal_mem fun _ ↦ isOrdinal_mem_lClass

/-- Relativized Axiom of Constructibility `(∀ x, constructible x)^L` (`§8.4`). -/
theorem vEqualsL_rel_lClass : ∀ x ∈ lClass.{u}, constructible lClass x :=
  fun _ hx ↦ constructible_lClass hx

/-- Paulson's class `lClass` is a genuine ZF inner model (`ZFClass.IsInnerModel`) in the
canonical `PaperLib` hierarchy (`§5.9`, `§10`). -/
theorem isInnerModel_lClass : lClass.{u}.IsInnerModel :=
  lClass_eq_constructibleClass.symm ▸ ZFSet.isInnerModel_constructibleClass

end VEqualsLRel

end Papers.arxiv_2104_12674

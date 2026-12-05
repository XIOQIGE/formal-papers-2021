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

public import Papers.arxiv_2104_12674.SatisfiesAbsoluteness

/-!
# Absoluteness of the Definable Powerset `DPow'` (`arxiv-2104.12674`, §8.3)

This module formalizes the second half of Section 8.3 of Lawrence C. Paulson, *"The Relative
Consistency of the Axiom of Choice Mechanized Using Isabelle/ZF"* (`arXiv:2104.12674v1`),
proved under standard Lean axioms.

## Main declarations

* **Comprehension and `DPow'` satisfaction**: `isCollect`, `collect_abs`, `collectFm`,
  `collectFm_mem_zfFormula`, `sats_collectFm_iff`, `isCollect_reflection`, `isDPowSats`,
  `dPowSats_abs`, `dPowSatsFm`, `dPowSatsFm_mem_zfFormula`, `sats_dPowSatsFm_iff`,
  `isDPowSats_reflection`, and `dPowSatsSep_lClass`.
* **Arity-free definable powerset (`isDPow'`)**: `isDPow'Elem`, `isDPow'`, `dPow'_abs_of_sep`,
  `dPow'_mem_of_sep_of_rep`, `dPow'ElemFm`, `dPow'Rep_lClass`, `dPow'Fm`,
  `dPow'Fm_mem_zfFormula`, `sats_dPow'Fm_iff`, and `isDPow'_reflection`.

## Source correspondence

* Section 8.3 (`Absoluteness of the Definable Powerset`, `paper.tex` lines 3480–3541).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_12674

open ZFSet

universe u

/-! ### 1. Local formula and reflection helpers -/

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

end Helpers

attribute [local irreducible] zfMember zfEqual zfNand zfForall zfNeg zfAnd zfOr zfImplies zfIff
  zfExists

/-! ### 2. Relativized comprehension (`isCollect`) and `isDPowSats` (§8.3) -/

section CollectAndDPowSats

variable {A₀ env A p x Z : ZFSet.{u}}

/-- Relativized set comprehension `is_Collect(M, A, P, Z)`: `Z = {x ∈ A | P x}` in `M` (`§8.3`).
-/
@[expose] def isCollect (M : ZFClass.{u}) (A : ZFSet.{u}) (P : ZFSet.{u} → Prop)
    (Z : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, x ∈ Z ↔ x ∈ A ∧ P x

/-- Definitional unfolding of `isCollect`. -/
theorem isCollect_def (M : ZFClass.{u}) (A : ZFSet.{u}) (P : ZFSet.{u} → Prop) (Z : ZFSet.{u}) :
    isCollect M A P Z = ∀ x ∈ M, x ∈ Z ↔ x ∈ A ∧ P x :=
  rfl

/-- Absoluteness of `isCollect` when `P` agrees with `Q` on members of `A` (`§8.3`). -/
theorem collect_abs {M : ZFClass.{u}} [IsMTrivial M] {A Z : ZFSet.{u}}
    {P Q : ZFSet.{u} → Prop} (hA : A ∈ M) (hZ : Z ∈ M)
    (hPQ : ∀ x ∈ M, x ∈ A → (P x ↔ Q x)) :
    isCollect M A P Z ↔ Z = A.sep Q := by
  refine ⟨fun h ↦ ZFSet.ext fun z ↦ ?_, fun h z hzM ↦ ?_⟩
  · rw [ZFSet.mem_sep]
    refine ⟨fun hzZ ↦ ?_, fun ⟨hzA, hQz⟩ ↦ ?_⟩
    · have ⟨hzA, hPz⟩ := (h z (transM hZ hzZ)).mp hzZ
      exact ⟨hzA, (hPQ z (transM hZ hzZ) hzA).mp hPz⟩
    · have hzM := transM hA hzA
      exact (h z hzM).mpr ⟨hzA, (hPQ z hzM hzA).mpr hQz⟩
  · rw [h, ZFSet.mem_sep]
    exact and_congr_right fun hzA ↦ (hPQ z hzM hzA).symm

/-- Internalized comprehension formula `Collect_fm(A, p, Z)` where variable `0` is bound in `p`
(`§8.3`). -/
@[irreducible] noncomputable def collectFm (A p Z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 Z))
    (zfAnd (zfMember (zfNat 0) (shiftVar 1 A)) p))

/-- Formula membership for `collectFm`. -/
theorem collectFm_mem_zfFormula (hA : A ∈ omega) (hp : p ∈ zfFormula) (hZ : Z ∈ omega) :
    collectFm A p Z ∈ zfFormula := by
  rw [collectFm]
  exact allF (iffF (memF (nM 0) (sM 1 hZ)) (andF (memF (nM 0) (sM 1 hA)) hp))

/-- Satisfaction equivalence for `collectFm`. -/
theorem sats_collectFm_iff {P : ZFSet.{u} → Prop} (hA : A ∈ omega) (hp : p ∈ zfFormula)
    (hZ : Z ∈ omega) (henv : env ∈ zfList A₀)
    (hP : ∀ y ∈ A₀, P y ↔ zfSats A₀ p (zfCons y env)) :
    zfSats A₀ (collectFm A p Z) env ↔
      isCollect (A₀ : ZFClass.{u}) (zfNth A env) P (zfNth Z env) := by
  rw [collectFm, isCollect_def]
  have hMZ := memF (nM 0) (sM 1 hZ)
  have hMA := memF (nM 0) (sM 1 hA)
  rw [Iff.comm, sats_forall_iff (iffF hMZ (andF hMA hp)) henv]
  refine forall₂_congr fun y hy ↦ ?_
  have he1 := cM hy henv
  rw [sats_iff_iff hMZ (andF hMA hp) he1, sats_member_iff (nM 0) (sM 1 hZ) he1,
    sats_and_iff hMA hp he1, sats_member_iff (nM 0) (sM 1 hA) he1, ← hP y hy, nth0, sh1 hZ,
    sh1 hA]

/-- Higher-order reflection theorem for `isCollect` (`§8.3`). -/
theorem isCollect_reflection {P : ZFSet.{u} → ZFSet.{u} → Prop}
    {Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} (f g : ZFSet.{u} → ZFSet.{u})
    (hP : Reflects (fun y ↦ P y.pairFst y.pairSnd) (fun i y ↦ Q i y.pairFst y.pairSnd)) :
    Reflects (fun y ↦ isCollect lClass (f y) (P y) (g y))
      (fun i y ↦ isCollect (lSet i : ZFClass.{u}) (f y) (Q i y) (g y)) := by
  simp only [isCollect_def]
  exact refl_iff_mem (reflects_and (reflects_id _) hP)

/-- Relativized `sats(A, p, Cons(x, env))` predicate `is_DPow_sats(M, A, env, p, x)` (`§8.3`). -/
@[expose] def isDPowSats (M : ZFClass.{u}) (A env p x : ZFSet.{u}) : Prop :=
  ∃ sats ∈ M, ∃ c ∈ M, ∃ v ∈ M,
    isSatisfies M A p sats ∧ isCons M x env c ∧ isFunApply M sats c v ∧ isNumber1 M v

/-- Definitional unfolding of `isDPowSats`. -/
theorem isDPowSats_def (M : ZFClass.{u}) (A env p x : ZFSet.{u}) :
    isDPowSats M A env p x =
      (∃ sats ∈ M, ∃ c ∈ M, ∃ v ∈ M,
        isSatisfies M A p sats ∧ isCons M x env c ∧ isFunApply M sats c v ∧ isNumber1 M v) :=
  rfl

/-- Absoluteness of `isDPowSats` inside `IsMSatisfies` models (`§8.3`). -/
@[simp] theorem dPowSats_abs {M : ZFClass.{u}} [IsMSatisfies M] {A env p x : ZFSet.{u}}
    (hA : A ∈ M) (henv : env ∈ M) (hp : p ∈ zfFormula) (hx : x ∈ M) :
    isDPowSats M A env p x ↔ zfSats A p (zfCons x env) := by
  constructor
  · rintro ⟨sats, hsatsM, c, hcM, v, hvM, hs, hc, happ, h1⟩
    rw [satisfies_abs hA hsatsM hp] at hs; subst hs
    rw [cons_abs hcM] at hc; subst hc
    rw [funApply_abs hsatsM hcM hvM] at happ; subst happ
    exact (number1_abs hvM).mp h1
  · intro hsat
    have hsatsM := satisfies_mem hA hp
    have hcM := zfCons_mem hx henv
    have hvM := funApply_mem hsatsM hcM
    exact ⟨_, hsatsM, _, hcM, _, hvM, (satisfies_abs hA hsatsM hp).mpr rfl,
      (cons_abs hcM).mpr rfl, (funApply_abs hsatsM hcM hvM).mpr rfl,
      (number1_abs hvM).mpr hsat⟩

/-- Internalized formula `DPow_sats_fm(A, env, p, x)` (`§8.3`). -/
@[irreducible] noncomputable def dPowSatsFm (A env p x : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfExists
    (zfAnd (satisfiesFm (shiftVar 3 A) (shiftVar 3 p) (zfNat 2))
      (zfAnd (consFm (shiftVar 3 x) (shiftVar 3 env) (zfNat 1))
        (zfAnd (funApplyFm (zfNat 2) (zfNat 1) (zfNat 0)) (number1Fm (zfNat 0)))))))

/-- Formula membership for `dPowSatsFm`. -/
theorem dPowSatsFm_mem_zfFormula (hA : A ∈ omega) (henv : env ∈ omega) (hp : p ∈ omega)
    (hx : x ∈ omega) : dPowSatsFm A env p x ∈ zfFormula := by
  rw [dPowSatsFm]
  exact exF (exF (exF (andF (satisfiesFm_mem_zfFormula (sM 3 hA) (sM 3 hp) (nM 2))
    (andF (consFm_mem_zfFormula (sM 3 hx) (sM 3 henv) (nM 1))
      (andF (funApplyFm_mem_zfFormula (nM 2) (nM 1) (nM 0)) (number1Fm_mem_zfFormula (nM 0)))))))

/-- Satisfaction equivalence for `dPowSatsFm`. -/
theorem sats_dPowSatsFm_iff (hA : A ∈ omega) (henv : env ∈ omega) (hp : p ∈ omega)
    (hx : x ∈ omega) {e : ZFSet.{u}} (he : e ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (dPowSatsFm A env p x) e ↔
      isDPowSats (A₀ : ZFClass.{u}) (zfNth A e) (zfNth env e) (zfNth p e) (zfNth x e) := by
  rw [dPowSatsFm, isDPowSats_def]
  have hS := satisfiesFm_mem_zfFormula (sM 3 hA) (sM 3 hp) (nM 2)
  have hC := consFm_mem_zfFormula (sM 3 hx) (sM 3 henv) (nM 1)
  have hF := funApplyFm_mem_zfFormula (nM 2) (nM 1) (nM 0)
  have hN := number1Fm_mem_zfFormula (nM 0)
  rw [Iff.comm, sats_exists_iff (exF (exF (andF hS (andF hC (andF hF hN))))) he]
  refine exists_congr fun sats ↦ and_congr_right fun hsats ↦ ?_
  rw [sats_exists_iff (exF (andF hS (andF hC (andF hF hN)))) (cM hsats he)]
  refine exists_congr fun c ↦ and_congr_right fun hc ↦ ?_
  rw [sats_exists_iff (andF hS (andF hC (andF hF hN))) (cM hc (cM hsats he))]
  refine exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  have he3 := cM hv (cM hc (cM hsats he))
  rw [sats_and_iff hS (andF hC (andF hF hN)) he3, sats_and_iff hC (andF hF hN) he3,
    sats_and_iff hF hN he3, sats_satisfiesFm_iff (sM 3 hA) (sM 3 hp) (nM 2) he3 hA₀,
    sats_consFm_iff (sM 3 hx) (sM 3 henv) (nM 1) he3,
    sats_funApplyFm_iff (nM 2) (nM 1) (nM 0) he3, sats_number1Fm_iff (nM 0) he3]
  simp only [nth0, nthS, sh3 hA, sh2 hA, sh1 hA, sh3 hp, sh2 hp, sh1 hp, sh3 hx, sh2 hx, sh1 hx,
    sh3 henv, sh2 henv, sh1 henv]

/-- Reflection theorem for `isDPowSats`. -/
theorem isDPowSats_reflection (f₁ f₂ f₃ f₄ : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun y ↦ isDPowSats lClass (f₁ y) (f₂ y) (f₃ y) (f₄ y))
      (fun i y ↦ isDPowSats (lSet i : ZFClass.{u}) (f₁ y) (f₂ y) (f₃ y) (f₄ y)) := by
  simp only [isDPowSats_def]
  exact reflects_exists (reflects_exists (reflects_exists (reflects_and
    (isSatisfies_reflection _ _ _) (reflects_and (isCons_reflection _ _ _)
    (reflects_and (isFunApply_reflection _ _ _) (isNumber1_reflection _))))))

/-- Paulson's `DPow_sats` separation instance in `L` (`§8.3`). -/
theorem dPowSatsSep_lClass {A env p : ZFSet.{u}} (hA : A ∈ lClass) (henv : env ∈ zfList A)
    (hp : p ∈ zfFormula) :
    SeparationAx lClass (fun y ↦ isDPowSats lClass A env p y) := by
  have henvL : env ∈ lClass := transM (zfList_mem hA) henv
  have hpL : p ∈ lClass := zfFormula_mem_of_mem hp
  refine separation_of_reflects_sats (isDPowSats_reflection _ _ _ fun y ↦ y) [A, env, p]
    (fun w hw ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> assumption)
    fun j _ hm ↦ ?_
  refine ⟨dPowSatsFm (zfNat 1) (zfNat 2) (zfNat 3) (zfNat 0),
    dPowSatsFm_mem_zfFormula (nM 1) (nM 2) (nM 3) (nM 0), toZFList [A, env, p],
    toZFList_mem_zfList hm, fun y hy ↦ ?_⟩
  have he : zfCons y (toZFList [A, env, p]) ∈ zfList (lSet j) :=
    cM hy (toZFList_mem_zfList hm)
  rw [sats_dPowSatsFm_iff (nM 1) (nM 2) (nM 3) (nM 0) he (isTransitive_lSet j)]
  simp only [nth0, nthS, toZFList_cons]

end CollectAndDPowSats

/-! ### 3. Relativization, absoluteness, and internalization of `dPow'` (§8.3) -/

section DPowPrimeSection

variable {A₀ A e ep z Z : ZFSet.{u}}

/-- Relativized element-pair relation defining elements of `dPow' A` (`§8.3`). -/
@[expose] def isDPow'Elem (M : ZFClass.{u}) (A ep z : ZFSet.{u}) : Prop :=
  ∃ env ∈ M, ∃ p ∈ M, memList M A env ∧ memFormula M p ∧
    isPair M env p ep ∧ isCollect M A (isDPowSats M A env p) z

/-- Definitional unfolding of `isDPow'Elem`. -/
theorem isDPow'Elem_def (M : ZFClass.{u}) (A ep z : ZFSet.{u}) :
    isDPow'Elem M A ep z =
      (∃ env ∈ M, ∃ p ∈ M, memList M A env ∧ memFormula M p ∧
        isPair M env p ep ∧ isCollect M A (isDPowSats M A env p) z) :=
  rfl

/-- Relativized arity-free definable powerset `is_DPow'(M, A, Z)` (`§8.3`). -/
@[expose] def isDPow' (M : ZFClass.{u}) (A Z : ZFSet.{u}) : Prop :=
  ∀ z ∈ M, z ∈ Z ↔
    ∃ env ∈ M, ∃ p ∈ M, memList M A env ∧ memFormula M p ∧
      isCollect M A (isDPowSats M A env p) z

/-- Definitional unfolding of `isDPow'`. -/
theorem isDPow'_def (M : ZFClass.{u}) (A Z : ZFSet.{u}) :
    isDPow' M A Z =
      (∀ z ∈ M, z ∈ Z ↔
        ∃ env ∈ M, ∃ p ∈ M, memList M A env ∧ memFormula M p ∧
          isCollect M A (isDPowSats M A env p) z) :=
  rfl

/-- Closure of `M` under definable subsets `A.sep (fun x ↦ zfSats A p (zfCons x env))`. -/
theorem dPowSats_sep_mem {M : ZFClass.{u}} [IsMSatisfies M] {A env p : ZFSet.{u}}
    (hA : A ∈ M) (henv : env ∈ zfList A) (hp : p ∈ zfFormula)
    (hsep : SeparationAx M (fun x ↦ isDPowSats M A env p x)) :
    A.sep (fun x ↦ zfSats A p (zfCons x env)) ∈ M := by
  have henvM : env ∈ M := transM (zfList_mem hA) henv
  have heq : A.sep (fun x ↦ zfSats A p (zfCons x env)) =
      A.sep (fun x ↦ isDPowSats M A env p x) := by
    ext x
    rw [ZFSet.mem_sep, ZFSet.mem_sep]
    exact and_congr_right fun hxA ↦ (dPowSats_abs hA henvM hp (transM hA hxA)).symm
  exact heq ▸ sep_mem_of_separationAx hsep hA

private lemma dPow'Elem_iff_of_sep {M : ZFClass.{u}} [IsMSatisfies M] {A ep z : ZFSet.{u}}
    (hA : A ∈ M) (hz : z ∈ M) :
    isDPow'Elem M A ep z ↔
      ∃ env ∈ zfList A, ∃ p ∈ zfFormula, isPair M env p ep ∧
        z = A.sep (fun x ↦ zfSats A p (zfCons x env)) := by
  constructor
  · rintro ⟨env, henvM, p, hpM, hml, hmf, hpair, hcol⟩
    have henv : env ∈ zfList A := (memList_abs hA).mp hml
    have hp : p ∈ zfFormula := memFormula_abs.mp hmf
    have hzeq : z = A.sep (fun x ↦ zfSats A p (zfCons x env)) :=
      (collect_abs hA hz fun x hxM _ ↦ dPowSats_abs hA henvM hp hxM).mp hcol
    exact ⟨env, henv, p, hp, hpair, hzeq⟩
  · rintro ⟨env, henv, p, hp, hpair, hzeq⟩
    have henvM : env ∈ M := transM (zfList_mem hA) henv
    have hpM : p ∈ M := zfFormula_mem_of_mem hp
    exact ⟨env, henvM, p, hpM, (memList_abs hA).mpr henv, memFormula_abs.mpr hp, hpair,
      (collect_abs hA hz fun x hxM _ ↦ dPowSats_abs hA henvM hp hxM).mpr hzeq⟩

/-- Absoluteness of `isDPow'` from separation for `isDPowSats` (`§8.3`). -/
theorem dPow'_abs_of_sep {M : ZFClass.{u}} [IsMSatisfies M] {A Z : ZFSet.{u}}
    (hA : A ∈ M) (hZ : Z ∈ M)
    (hsep : ∀ env ∈ zfList A, ∀ p ∈ zfFormula, SeparationAx M (fun x ↦ isDPowSats M A env p x)) :
    isDPow' M A Z ↔ Z = dPow' A := by
  have hcol_iff : ∀ z ∈ M,
      (∃ env ∈ M, ∃ p ∈ M, memList M A env ∧ memFormula M p ∧
        isCollect M A (isDPowSats M A env p) z) ↔
      (∃ env ∈ zfList A, ∃ p ∈ zfFormula, z = A.sep (fun x ↦ zfSats A p (zfCons x env))) := by
    intro z hzM
    constructor
    · rintro ⟨env, henvM, p, hpM, hml, hmf, hcol⟩
      have henv := (memList_abs hA).mp hml
      have hp := memFormula_abs.mp hmf
      exact ⟨env, henv, p, hp,
        (collect_abs hA hzM fun x hxM _ ↦ dPowSats_abs hA henvM hp hxM).mp hcol⟩
    · rintro ⟨env, henv, p, hp, rfl⟩
      have henvM : env ∈ M := transM (zfList_mem hA) henv
      have hpM : p ∈ M := zfFormula_mem_of_mem (M := M) hp
      exact ⟨env, henvM, p, hpM, (memList_abs hA).mpr henv, memFormula_abs.mpr hp,
        (collect_abs hA hzM fun x hxM _ ↦ dPowSats_abs hA henvM hp hxM).mpr rfl⟩
  have hmem_iff : ∀ z ∈ M, z ∈ dPow' A ↔
      ∃ env ∈ M, ∃ p ∈ M, memList M A env ∧ memFormula M p ∧
        isCollect M A (isDPowSats M A env p) z := by
    intro z hzM
    rw [mem_dPow'_iff, hcol_iff z hzM]
    exact ⟨fun h ↦ h.2, fun ⟨env, henv, p, hp, hz⟩ ↦
      ⟨hz ▸ ZFSet.sep_subset, env, henv, p, hp, hz⟩⟩
  constructor
  · intro h
    ext z
    constructor
    · intro hzZ
      have hzM := transM hZ hzZ
      exact (hmem_iff z hzM).mpr ((h z hzM).mp hzZ)
    · intro hzd
      obtain ⟨_, env, henv, p, hp, rfl⟩ := mem_dPow'_iff.mp hzd
      have hzM := dPowSats_sep_mem hA henv hp (hsep env henv p hp)
      exact (h _ hzM).mpr ((hmem_iff _ hzM).mp hzd)
  · rintro rfl z hzM
    exact hmem_iff z hzM

/-- Closure of `M` under `dPow'` from `dPowSatsSep` and `dPow'Elem` strong replacement (`§8.3`). -/
theorem dPow'_mem_of_sep_of_rep {M : ZFClass.{u}} [IsMSatisfies M] {A : ZFSet.{u}}
    (hA : A ∈ M)
    (hsep : ∀ env ∈ zfList A, ∀ p ∈ zfFormula, SeparationAx M (fun x ↦ isDPowSats M A env p x))
    (hrep : StrongReplacementAx M (isDPow'Elem M A)) :
    dPow' A ∈ M := by
  have hB : (zfList A).prod zfFormula ∈ M := prod_mem (zfList_mem hA) zfFormula_mem
  have huniv : Univalent M ((zfList A).prod zfFormula) (isDPow'Elem M A) := by
    intro ep hepM _ z₁ hz1 z₂ hz2 h1 h2
    obtain ⟨env₁, henv1, p₁, hp1, hpr1, rfl⟩ := (dPow'Elem_iff_of_sep hA hz1).mp h1
    obtain ⟨env₂, henv2, p₂, hp2, hpr2, rfl⟩ := (dPow'Elem_iff_of_sep hA hz2).mp h2
    have hpeq : ZFSet.pair env₁ p₁ = ZFSet.pair env₂ p₂ :=
      ((pair_abs hepM).mp hpr1).symm.trans ((pair_abs hepM).mp hpr2)
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hpeq
    rfl
  obtain ⟨Y, hYM, hY⟩ := hrep ((zfList A).prod zfFormula) hB huniv
  have heq : Y = dPow' A := ZFSet.ext fun z ↦ by
    rw [mem_dPow'_iff]
    constructor
    · intro hzY
      have hzM := transM hYM hzY
      obtain ⟨ep, hepM, _, h1⟩ := (hY z hzM).mp hzY
      obtain ⟨env, henv, p, hp, _, hz_eq⟩ := (dPow'Elem_iff_of_sep hA hzM).mp h1
      exact ⟨hz_eq ▸ ZFSet.sep_subset, env, henv, p, hp, hz_eq⟩
    · rintro ⟨_, env, henv, p, hp, rfl⟩
      have henvM := transM (zfList_mem hA) henv
      have hpM : p ∈ M := zfFormula_mem_of_mem (M := M) hp
      have hepM := pair_mem henvM hpM
      have hzM := dPowSats_sep_mem hA henv hp (hsep env henv p hp)
      exact (hY _ hzM).mpr ⟨ZFSet.pair env p, hepM, ZFSet.pair_mem_prod.mpr ⟨henv, hp⟩,
        (dPow'Elem_iff_of_sep hA hzM).mpr
          ⟨env, henv, p, hp, (pair_abs hepM).mpr rfl, rfl⟩⟩
  exact heq ▸ hYM

/-- Internalized `isDPow'Elem` formula `DPow'_elem_fm(A, ep, z)` (`§8.3`). -/
@[irreducible] noncomputable def dPow'ElemFm (A ep z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfAnd (memListFm (shiftVar 2 A) (zfNat 1))
    (zfAnd (memFormulaFm (zfNat 0))
      (zfAnd (pairFm (zfNat 1) (zfNat 0) (shiftVar 2 ep))
        (collectFm (shiftVar 2 A)
          (dPowSatsFm (shiftVar 3 A) (zfNat 2) (zfNat 1) (zfNat 0))
          (shiftVar 2 z))))))

private lemma dPow'ElemFm_mem_zfFormula (hA : A ∈ omega) (hep : ep ∈ omega) (hz : z ∈ omega) :
    dPow'ElemFm A ep z ∈ zfFormula := by
  rw [dPow'ElemFm]
  exact exF (exF (andF (memListFm_mem_zfFormula (sM 2 hA) (nM 1))
    (andF (memFormulaFm_mem_zfFormula (nM 0))
      (andF (pairFm_mem_zfFormula (nM 1) (nM 0) (sM 2 hep))
        (collectFm_mem_zfFormula (sM 2 hA)
          (dPowSatsFm_mem_zfFormula (sM 3 hA) (nM 2) (nM 1) (nM 0)) (sM 2 hz))))))

private lemma sats_dPow'ElemFm_iff (hA : A ∈ omega) (hep : ep ∈ omega) (hz : z ∈ omega)
    (he : e ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (dPow'ElemFm A ep z) e ↔
      isDPow'Elem (A₀ : ZFClass.{u}) (zfNth A e) (zfNth ep e) (zfNth z e) := by
  rw [dPow'ElemFm, isDPow'Elem_def]
  have hL := memListFm_mem_zfFormula (sM 2 hA) (nM 1)
  have hF := memFormulaFm_mem_zfFormula (nM 0)
  have hP := pairFm_mem_zfFormula (nM 1) (nM 0) (sM 2 hep)
  have hS := dPowSatsFm_mem_zfFormula (sM 3 hA) (nM 2) (nM 1) (nM 0)
  have hC := collectFm_mem_zfFormula (sM 2 hA) hS (sM 2 hz)
  rw [Iff.comm, sats_exists_iff (exF (andF hL (andF hF (andF hP hC)))) he]
  refine exists_congr fun env' ↦ and_congr_right fun henv' ↦ ?_
  rw [sats_exists_iff (andF hL (andF hF (andF hP hC))) (cM henv' he)]
  refine exists_congr fun p' ↦ and_congr_right fun hp' ↦ ?_
  let e2 := zfCons p' (zfCons env' e)
  have he2 : e2 ∈ zfList A₀ := cM hp' (cM henv' he)
  have hCol : zfSats A₀
      (collectFm (shiftVar 2 A) (dPowSatsFm (shiftVar 3 A) (zfNat 2) (zfNat 1) (zfNat 0))
        (shiftVar 2 z)) e2 ↔
      isCollect (A₀ : ZFClass.{u}) (zfNth A e)
        (isDPowSats (A₀ : ZFClass.{u}) (zfNth A e) env' p') (zfNth z e) := by
    have hP_iff : ∀ y ∈ A₀, isDPowSats (A₀ : ZFClass.{u}) (zfNth A e) env' p' y ↔
        zfSats A₀ (dPowSatsFm (shiftVar 3 A) (zfNat 2) (zfNat 1) (zfNat 0)) (zfCons y e2) := by
      intro y hy
      have he3 := cM hy he2
      rw [sats_dPowSatsFm_iff (sM 3 hA) (nM 2) (nM 1) (nM 0) he3 hA₀]
      simp only [e2, nth0, nthS, sh3 hA, sh2 hA, sh1 hA]
    rw [sats_collectFm_iff (sM 2 hA) hS (sM 2 hz) he2 hP_iff]
    simp only [e2, sh2 hA, sh1 hA, sh2 hz, sh1 hz]
  rw [sats_and_iff hL (andF hF (andF hP hC)) he2, sats_and_iff hF (andF hP hC) he2,
    sats_and_iff hP hC he2, sats_memListFm_iff (sM 2 hA) (nM 1) he2 hA₀,
    sats_memFormulaFm_iff (nM 0) he2 hA₀, sats_pairFm_iff (nM 1) (nM 0) (sM 2 hep) he2, hCol]
  simp only [e2, nth0, nthS, sh2 hA, sh1 hA, sh2 hep, sh1 hep]

/-- Strong replacement for `dPow'` comprehension holds in `L` (`§8.3`). -/
theorem dPow'Rep_lClass {A : ZFSet.{u}} (hA : A ∈ lClass) :
    StrongReplacementAx lClass (isDPow'Elem lClass A) := by
  refine strongReplacement_of_reflects_sats
    (Q := fun i ep z ↦ isDPow'Elem (lSet i : ZFClass.{u}) A ep z)
    (fun B _ ↦ refl_ex_mem (reflects_exists (reflects_exists (reflects_and
      (memList_reflection _ _) (reflects_and (memFormula_reflection _) (reflects_and
      (isPair_reflection _ _ _) (isCollect_reflection _ _ (isDPowSats_reflection _ _ _ _))))))))
    [A] (fun _ hw ↦ (List.mem_singleton.mp hw) ▸ hA)
    (dPow'ElemFm (zfNat 3) (zfNat 0) (zfNat 1))
    (dPow'ElemFm_mem_zfFormula (nM 3) (nM 0) (nM 1))
    fun j _ B hBj hps z hz ep hep ↦ ?_
  have he4 := cM hep (cM hz (cM hBj (toZFList_mem_zfList hps)))
  rw [Iff.comm, sats_dPow'ElemFm_iff (nM 3) (nM 0) (nM 1) he4 (isTransitive_lSet j)]
  simp only [nth0, nthS, toZFList_cons]

/-- Internalized formula `DPow'_fm(A, Z)` (`§8.4`). -/
@[irreducible] noncomputable def dPow'Fm (A Z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 Z))
    (zfExists (zfExists (zfAnd (memListFm (shiftVar 3 A) (zfNat 1))
      (zfAnd (memFormulaFm (zfNat 0))
        (collectFm (shiftVar 3 A)
          (dPowSatsFm (shiftVar 4 A) (zfNat 2) (zfNat 1) (zfNat 0))
          (zfNat 2)))))))

/-- Formula membership for `dPow'Fm`. -/
theorem dPow'Fm_mem_zfFormula (hA : A ∈ omega) (hZ : Z ∈ omega) :
    dPow'Fm A Z ∈ zfFormula := by
  rw [dPow'Fm]
  exact allF (iffF (memF (nM 0) (sM 1 hZ)) (exF (exF
    (andF (memListFm_mem_zfFormula (sM 3 hA) (nM 1)) (andF (memFormulaFm_mem_zfFormula (nM 0))
      (collectFm_mem_zfFormula (sM 3 hA)
        (dPowSatsFm_mem_zfFormula (sM 4 hA) (nM 2) (nM 1) (nM 0)) (nM 2)))))))

/-- Satisfaction equivalence for `dPow'Fm`. -/
theorem sats_dPow'Fm_iff (hA : A ∈ omega) (hZ : Z ∈ omega) {e : ZFSet.{u}} (he : e ∈ zfList A₀)
    (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (dPow'Fm A Z) e ↔ isDPow' (A₀ : ZFClass.{u}) (zfNth A e) (zfNth Z e) := by
  rw [dPow'Fm, isDPow'_def]
  have hS := dPowSatsFm_mem_zfFormula (sM 4 hA) (nM 2) (nM 1) (nM 0)
  have hL := memListFm_mem_zfFormula (sM 3 hA) (nM 1)
  have hF := memFormulaFm_mem_zfFormula (nM 0)
  have hC := collectFm_mem_zfFormula (sM 3 hA) hS (nM 2)
  have hMZ := memF (nM 0) (sM 1 hZ)
  rw [Iff.comm, sats_forall_iff (iffF hMZ (exF (exF (andF hL (andF hF hC))))) he]
  refine forall₂_congr fun z hz ↦ ?_
  let e1 := zfCons z e
  have he1 : e1 ∈ zfList A₀ := cM hz he
  rw [sats_iff_iff hMZ (exF (exF (andF hL (andF hF hC)))) he1,
    sats_member_iff (nM 0) (sM 1 hZ) he1, nth0, sh1 hZ]
  refine iff_congr Iff.rfl ?_
  rw [Iff.comm, sats_exists_iff (exF (andF hL (andF hF hC))) he1]
  refine exists_congr fun env' ↦ and_congr_right fun henv' ↦ ?_
  rw [sats_exists_iff (andF hL (andF hF hC)) (cM henv' he1)]
  refine exists_congr fun p' ↦ and_congr_right fun hp' ↦ ?_
  let e3 := zfCons p' (zfCons env' e1)
  have he3 : e3 ∈ zfList A₀ := cM hp' (cM henv' he1)
  have hCol : zfSats A₀
      (collectFm (shiftVar 3 A) (dPowSatsFm (shiftVar 4 A) (zfNat 2) (zfNat 1) (zfNat 0))
        (zfNat 2)) e3 ↔
      isCollect (A₀ : ZFClass.{u}) (zfNth A e)
        (isDPowSats (A₀ : ZFClass.{u}) (zfNth A e) env' p') z := by
    have hP_iff : ∀ y ∈ A₀, isDPowSats (A₀ : ZFClass.{u}) (zfNth A e) env' p' y ↔
        zfSats A₀ (dPowSatsFm (shiftVar 4 A) (zfNat 2) (zfNat 1) (zfNat 0)) (zfCons y e3) := by
      intro y hy
      have he4 := cM hy he3
      rw [sats_dPowSatsFm_iff (sM 4 hA) (nM 2) (nM 1) (nM 0) he4 hA₀]
      simp only [e3, e1, nth0, nthS, sh4 hA, sh3 hA, sh2 hA, sh1 hA]
    rw [sats_collectFm_iff (sM 3 hA) hS (nM 2) he3 hP_iff]
    simp only [e3, e1, nth0, nthS, sh3 hA, sh2 hA, sh1 hA]
  rw [sats_and_iff hL (andF hF hC) he3, sats_and_iff hF hC he3,
    sats_memListFm_iff (sM 3 hA) (nM 1) he3 hA₀, sats_memFormulaFm_iff (nM 0) he3 hA₀, hCol]
  simp only [e3, e1, nth0, nthS, sh3 hA, sh2 hA, sh1 hA]

/-- Reflection theorem for `isDPow'` (`§8.4`). -/
theorem isDPow'_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isDPow' lClass (f x) (g x))
      (fun i x ↦ isDPow' (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isDPow'_def]
  exact refl_iff_mem (reflects_exists (reflects_exists (reflects_and
    (memList_reflection _ _) (reflects_and (memFormula_reflection _)
    (isCollect_reflection _ _ (isDPowSats_reflection _ _ _ _))))))

end DPowPrimeSection

end Papers.arxiv_2104_12674

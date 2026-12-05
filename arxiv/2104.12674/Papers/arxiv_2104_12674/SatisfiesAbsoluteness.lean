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

public import Papers.arxiv_2104_12674.DatatypeModelsInL

/-!
# Absoluteness of `satisfies` and Replacement Instances in `L` (`arxiv-2104.12674`, §8.1–§8.2)

This module formalizes Sections 8.1–8.2 (together with the internalizations of `is_formula_rec`
and `is_satisfies` opening Section 8.3) of Lawrence C. Paulson, *"The Relative Consistency of the
Axiom of Choice Mechanized Using Isabelle/ZF"* (`arXiv:2104.12674v1`), proved under standard Lean
axioms.

## Main declarations

* **Relativized & internalized primitives**: `isBoolOfO`, `boolOfO_abs`, `boolOfOFm`, `isCons`,
  `cons_abs`, `consFm`, `depthFm`, `memberFm`, `equalFm`, `nandFm`, `forallFm`, `formulaCaseFm`,
  `isFormulaRecFm`, with formula-membership, satisfaction-equivalence, and reflection theorems.
* **Functional & relational `satisfies` (`§8.1`)**: `satisfiesA`–`satisfiesD`,
  `zfSatisfies_eq_zfFormulaRec`, `isDepthApply`, `depthApply_abs`, `depthApplyFm`,
  `satisfiesABody`–`satisfiesDBody`, `satisfiesIsA`–`satisfiesIsD`, `satisfiesMH`, `isSatisfies`,
  `IsMSatisfies`, `instIsMSatisfiesUniv`, branch closure/relationality, `satisfies_mem`, and
  `satisfies_abs`.
* **Internalizations & replacements in `L` (`§8.2–§8.3`)**: `satisfiesIsAFm`–`satisfiesIsDFm`,
  `satisfiesMHFm`, `satisfiesARep_lClass`–`satisfiesDRep_lClass`, `satisfiesTransrecRep_lClass`,
  `satisfiesLambdaRep_lClass`, `instIsMSatisfiesLClass`, `satisfies_abs_lClass`, `satisfiesFm`,
  `sats_satisfiesFm_iff`, and `isSatisfies_reflection`.

## Source correspondence

* Sections 8.1–8.2 and the opening of Section 8.3 of `arXiv:2104.12674v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_12674

open ZFSet

universe u

/-! ### 1. Local shorthands, bridges, and shift lemmas -/

section Helpers
variable {A₀ M : ZFClass.{u}} {A a b f g l n p q r x y z : ZFSet.{u}}
private lemma nM (k : ℕ) : ZFSet.zfNat.{u} k ∈ omega := ZFSet.zfNat_mem_omega k
private lemma empM : (∅ : ZFSet.{u}) ∈ omega := zfNat_zero ▸ nM 0
private lemma sM (n : ℕ) {x : ZFSet.{u}} (hx : x ∈ omega) : shiftVar n x ∈ omega :=
  shiftVar_mem_omega n hx
private lemma shiftVar_zfNat_zero (k : ℕ) : shiftVar k (zfNat.{u} 0) = zfNat.{u} k := by
  induction k with | zero => rfl | succ k ih => rw [shiftVar_succ, ih, zfSucc_zfNat]
private lemma shiftVar_zfNat (k m : ℕ) : shiftVar k (zfNat.{u} m) = zfNat.{u} (k + m) := by
  rw [← shiftVar_zfNat_zero m, shiftVar_add, shiftVar_zfNat_zero]
private lemma cM {A₀ a e : ZFSet.{u}} (ha : a ∈ A₀) (he : e ∈ zfList A₀) :
    zfCons a e ∈ zfList A₀ := zfCons_mem_zfList_iff.mpr ⟨ha, he⟩
private lemma andF {p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfAnd p q ∈ zfFormula := zfAnd_mem_zfFormula hp hq
private lemma orF {p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfOr p q ∈ zfFormula := zfOr_mem_zfFormula hp hq
private lemma impF {p q : ZFSet.{u}} (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    zfImplies p q ∈ zfFormula := zfImplies_mem_zfFormula hp hq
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
    zfNth (shiftVar 1 x) (zfCons a l) = zfNth x l := shS 0 hx
private lemma sh2 {a l x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 2 x) (zfCons a l) = zfNth (shiftVar 1 x) l := shS 1 hx
private lemma sh3 {a l x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 3 x) (zfCons a l) = zfNth (shiftVar 2 x) l := shS 2 hx
private lemma sh4 {a l x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 4 x) (zfCons a l) = zfNth (shiftVar 3 x) l := shS 3 hx
private lemma mem_coe_iff {A x : ZFSet.{u}} : x ∈ (A : ZFClass.{u}) ↔ x ∈ A := Iff.rfl
private theorem and_congr_ctx {a b c d : Prop} (h₁ : a ↔ c) (h₂ : c → (b ↔ d)) :
    (a ∧ b) ↔ (c ∧ d) :=
  ⟨fun ⟨ha, hb⟩ ↦ ⟨h₁.mp ha, (h₂ (h₁.mp ha)).mp hb⟩, fun ⟨hc, hd⟩ ↦ ⟨h₁.mpr hc, (h₂ hc).mpr hd⟩⟩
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
    zfNat_mem_iff_lt]; omega
private lemma refl_ex_mem {f : ZFSet.{u} → ZFSet.{u}} {P : ZFSet.{u} → ZFSet.{u} → Prop}
    {Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (h : Reflects (fun x ↦ P x.pairFst x.pairSnd) (fun i x ↦ Q i x.pairFst x.pairSnd)) :
    Reflects (fun x ↦ ∃ z ∈ lClass, z ∈ f x ∧ P x z) (fun i x ↦ ∃ z ∈ lSet i, z ∈ f x ∧ Q i x z) :=
  reflects_exists (reflects_and (reflects_id _) h)
private lemma refl_all_mem {f : ZFSet.{u} → ZFSet.{u}} {P : ZFSet.{u} → ZFSet.{u} → Prop}
    {Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (h : Reflects (fun x ↦ P x.pairFst x.pairSnd) (fun i x ↦ Q i x.pairFst x.pairSnd)) :
    Reflects (fun x ↦ ∀ z ∈ lClass, z ∈ f x → P x z) (fun i x ↦ ∀ z ∈ lSet i, z ∈ f x → Q i x z) :=
  reflects_forall (reflects_implies (reflects_id _) h)
private lemma reflects_congr {P₁ P₂ : ZFSet.{u} → Prop} {Q : ZFSet.{u} → ZFSet.{u} → Prop}
    (hiff : ∀ x, P₁ x ↔ P₂ x) (h : Reflects P₂ Q) : Reflects P₁ Q :=
  let ⟨C, hC, hPQ⟩ := h; ⟨C, hC, fun α hα x hx ↦ (hiff x).trans (hPQ α hα x hx)⟩
private lemma univ_strongReplacementAx (P : ZFSet.{u} → ZFSet.{u} → Prop) :
    StrongReplacementAx (Set.univ : ZFClass.{u}) P :=
  strongReplacementAx_of_replacement_of_separation (instIsMBasicUniv.replacement P) fun A _ z _ ↦
    ⟨z.sep (fun b ↦ ∃ x ∈ (Set.univ : ZFClass.{u}), x ∈ A ∧ P x b), Set.mem_univ _,
      fun _ _ ↦ ZFSet.mem_sep⟩
private lemma strongReplacement_congr {M : ZFClass.{u}} {P₁ P₂ : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : ∀ x ∈ M, ∀ y ∈ M, P₁ x y ↔ P₂ x y) (hrep : StrongReplacementAx M P₁) :
    StrongReplacementAx M P₂ := fun A hA huniv ↦ by
  obtain ⟨Y, hYM, hY⟩ := hrep A hA fun x hx hxA y hy z hz h1 h2 ↦
    huniv x hx hxA y hy z hz ((h x hx y hy).mp h1) ((h x hx z hz).mp h2)
  exact ⟨Y, hYM, fun b hb ↦ (hY b hb).trans
    (exists_congr fun x ↦ and_congr_right fun hx ↦ and_congr_right fun _ ↦ h x hx b hb)⟩
private lemma isDepth_iff' : isDepth M p n ↔ ∃ sn ∈ M, ∃ fn ∈ M, ∃ fsn ∈ M,
    isFormulaN M n fn ∧ p ∉ fn ∧ isSuccessor M n sn ∧ isFormulaN M sn fsn ∧ p ∈ fsn := Iff.rfl
private lemma isMember_iff' : isMember M x y z ↔
    ∃ p ∈ M, ∃ u ∈ M, isPair M x y p ∧ isInl M p u ∧ isInl M u z := Iff.rfl
private lemma isEqual_iff' : isEqual M x y z ↔
    ∃ p ∈ M, ∃ u ∈ M, isPair M x y p ∧ isInr M p u ∧ isInl M u z := Iff.rfl
private lemma isNand_iff' : isNand M p q z ↔
    ∃ pq ∈ M, ∃ u ∈ M, isPair M p q pq ∧ isInl M pq u ∧ isInr M u z := Iff.rfl
private lemma isForall_iff' : isForall M p z ↔ ∃ u ∈ M, isInr M p u ∧ isInr M u z := Iff.rfl
private lemma isFormulaCase_iff' {isA isB isC : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {isD : ZFSet.{u} → ZFSet.{u} → Prop} : isFormulaCase M isA isB isC isD p z ↔
    (∃ x ∈ M, ∃ y ∈ M, isMember M x y p ∧ isA x y z) ∨
    (∃ x ∈ M, ∃ y ∈ M, isEqual M x y p ∧ isB x y z) ∨
    (∃ q ∈ M, ∃ r ∈ M, isNand M q r p ∧ isC q r z) ∨ (∃ q ∈ M, isForall M q p ∧ isD q z) ∨
    ((¬ ∃ x ∈ M, ∃ y ∈ M, isMember M x y p) ∧ (¬ ∃ x ∈ M, ∃ y ∈ M, isEqual M x y p) ∧
     (¬ ∃ q ∈ M, ∃ r ∈ M, isNand M q r p) ∧ (¬ ∃ q ∈ M, isForall M q p) ∧ isEmpty M z) := Iff.rfl
private lemma isFormulaRec_iff' {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} :
    isFormulaRec M MH p z ↔ ∃ dp ∈ M, isFiniteOrdinal M dp ∧ isDepth M p dp ∧
      ∃ sdp ∈ M, isSuccessor M dp sdp ∧ ∃ f ∈ M, isTransrec M MH sdp f ∧ isFunApply M f p z :=
  Iff.rfl
end Helpers

attribute [local irreducible] zfMember zfEqual zfNand zfForall zfNeg zfAnd zfOr zfImplies zfIff
  zfExists
attribute [local congr] and_congr_ctx
attribute [local simp] nM empM sM mem_coe_iff nth0 nthS sh1 sh2 sh3 sh4
  emptyFm_mem_zfFormula sats_emptyFm_iff pairFm_mem_zfFormula sats_pairFm_iff
  successorFm_mem_zfFormula sats_successorFm_iff number1Fm_mem_zfFormula sats_number1Fm_iff
  inlFm_mem_zfFormula sats_inlFm_iff inrFm_mem_zfFormula sats_inrFm_iff funApplyFm_mem_zfFormula
  sats_funApplyFm_iff nthFm_mem_zfFormula sats_nthFm_iff

/-! ### 2. Relativization & internalization of `bool_of_o`, `Cons`, `depth`, constructors,
`formula_case`, and `formula_rec` -/

section BasicFormulaHelpers
variable {A₀ env a l n p q x y z : ZFSet.{u}}
/-- Relativized Boolean-to-ordinal coercion `is_bool_of_o(M, P, z)`. -/
def isBoolOfO (M : ZFClass.{u}) (P : Prop) (z : ZFSet.{u}) : Prop :=
  (P ∧ isNumber1 M z) ∨ (¬ P ∧ isEmpty M z)
private lemma zfBoolOfO_eq_one {P : Prop} (h : P) : zfBoolOfO.{u} P = ZFSet.zfNat.{u} 1 :=
  (zfBoolOfO_eq_one_iff P).mpr h
private lemma zfBoolOfO_eq_empty {P : Prop} (h : ¬ P) : zfBoolOfO.{u} P = ∅ := by
  have h2 := zfBoolOfO_mem_two.{u} P
  rw [← zfSucc_zfNat, mem_zfSucc_iff] at h2
  refine h2.elim (fun h1 ↦ (mt (zfBoolOfO_eq_one_iff P).mp h h1).elim) fun h1 ↦ ?_
  rw [← zfSucc_zfNat, mem_zfSucc_iff, zfNat_zero] at h1
  exact h1.elim id fun hm ↦ (ZFSet.notMem_empty _ hm).elim
/-- Closure of `IsMTrivial` models under `zfBoolOfO`. -/
theorem zfBoolOfO_mem {M : ZFClass.{u}} [IsMTrivial M] (P : Prop) : zfBoolOfO.{u} P ∈ M := by
  by_cases h : P
  · rw [zfBoolOfO_eq_one h]; exact zfNat_mem (M := M) 1
  · rw [zfBoolOfO_eq_empty h]; exact empty_mem (M := M)
/-- Absoluteness of `isBoolOfO` inside `IsMTrivial` models. -/
@[simp] theorem boolOfO_abs {M : ZFClass.{u}} [IsMTrivial M] {P : Prop} {z : ZFSet.{u}}
    (hz : z ∈ M) : isBoolOfO M P z ↔ z = zfBoolOfO P := by
  by_cases h : P
  · rw [zfBoolOfO_eq_one h]; simp [isBoolOfO, h, number1_abs hz]
  · rw [zfBoolOfO_eq_empty h]; simp [isBoolOfO, h, empty_abs hz]
/-- Internalized Boolean-to-ordinal formula `bool_of_o_fm(p, z)`. -/
@[irreducible] noncomputable def boolOfOFm (p z : ZFSet.{u}) : ZFSet.{u} :=
  zfOr (zfAnd p (number1Fm z)) (zfAnd (zfNeg p) (emptyFm z))
/-- Formula membership for `boolOfOFm`. -/
theorem boolOfOFm_mem_zfFormula (hp : p ∈ zfFormula) (hz : z ∈ omega) :
    boolOfOFm p z ∈ zfFormula := by rw [boolOfOFm]; simp (maxDischargeDepth := 32) [hp, hz]
/-- Satisfaction equivalence for `boolOfOFm`. -/
theorem sats_boolOfOFm_iff {P : Prop} (hp : p ∈ zfFormula) (hz : z ∈ omega)
    (henv : env ∈ zfList A₀) (hP : zfSats A₀ p env ↔ P) :
    zfSats A₀ (boolOfOFm p z) env ↔ isBoolOfO (A₀ : ZFClass.{u}) P (zfNth z env) := by
  rw [boolOfOFm, isBoolOfO]; simp +contextual (maxDischargeDepth := 32) [hp, hz, henv, hP]
/-- Reflection theorem for `isBoolOfO`. -/
theorem isBoolOfO_reflection {P : ZFSet.{u} → Prop} {Q : ZFSet.{u} → ZFSet.{u} → Prop}
    (hPQ : Reflects P Q) (f : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isBoolOfO lClass (P x) (f x))
      (fun i x ↦ isBoolOfO (lSet i : ZFClass.{u}) (Q i x) (f x)) :=
  reflects_or (reflects_and hPQ (isNumber1_reflection f))
    (reflects_and (reflects_not hPQ) (isEmpty_reflection f))
/-- Relativized list cons `is_Cons(M, a, l, z)`. -/
def isCons (M : ZFClass.{u}) (a l z : ZFSet.{u}) : Prop :=
  ∃ p ∈ M, isPair M a l p ∧ isInr M p z
/-- Closure of `IsMTrivial` models under `zfCons`. -/
theorem zfCons_mem {M : ZFClass.{u}} [IsMTrivial M] {a l : ZFSet.{u}} (ha : a ∈ M) (hl : l ∈ M) :
    zfCons a l ∈ M := pair_mem singleton_empty_mem (pair_mem ha hl)
/-- Absoluteness of `isCons` inside `IsMTrivial` models. -/
@[simp] theorem cons_abs {M : ZFClass.{u}} [IsMTrivial M] {a l z : ZFSet.{u}} (hz : z ∈ M) :
    isCons M a l z ↔ z = zfCons a l := by
  refine ⟨fun ⟨p, hpM, hp, hr⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [inr_abs hz] at hr; rw [pair_abs hpM] at hp; exact hr.trans (congrArg zfInr hp)
  · subst h; have hpM := (pair_mem_iff.mp hz).2
    exact ⟨_, hpM, (pair_abs hpM).mpr rfl, (inr_abs hz).mpr rfl⟩
/-- Internalized list cons formula `Cons_fm(a, l, z)`. -/
@[irreducible] noncomputable def consFm (a l z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (pairFm (shiftVar 1 a) (shiftVar 1 l) (zfNat 0)) (inrFm (zfNat 0) (shiftVar 1 z)))
/-- Formula membership for `consFm`. -/
theorem consFm_mem_zfFormula (ha : a ∈ omega) (hl : l ∈ omega) (hz : z ∈ omega) :
    consFm a l z ∈ zfFormula := by rw [consFm]; simp (maxDischargeDepth := 32) [ha, hl, hz]
/-- Satisfaction equivalence for `consFm`. -/
theorem sats_consFm_iff (ha : a ∈ omega) (hl : l ∈ omega) (hz : z ∈ omega)
    (henv : env ∈ zfList A₀) : zfSats A₀ (consFm a l z) env ↔
      isCons (A₀ : ZFClass.{u}) (zfNth a env) (zfNth l env) (zfNth z env) := by
  rw [consFm, isCons]; simp +contextual (maxDischargeDepth := 32) [ha, hl, hz, henv]
/-- Reflection theorem for `isCons`. -/
theorem isCons_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isCons lClass (f x) (g x) (h x))
      (fun i x ↦ isCons (lSet i : ZFClass.{u}) (f x) (g x) (h x)) :=
  reflects_exists (reflects_and (isPair_reflection _ _ _) (isInr_reflection _ _))
/-- Internalized formula depth `depth_fm(p, n)`. -/
@[irreducible] noncomputable def depthFm (p n : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfExists (zfAnd (formulaNFm (shiftVar 3 n) (zfNat 1))
    (zfAnd (zfNeg (zfMember (shiftVar 3 p) (zfNat 1)))
    (zfAnd (successorFm (shiftVar 3 n) (zfNat 2))
    (zfAnd (formulaNFm (zfNat 2) (zfNat 0)) (zfMember (shiftVar 3 p) (zfNat 0))))))))
/-- Formula membership for `depthFm`. -/
theorem depthFm_mem_zfFormula (hp : p ∈ omega) (hn : n ∈ omega) : depthFm p n ∈ zfFormula := by
  rw [depthFm]; simp (maxDischargeDepth := 32) [formulaNFm_mem_zfFormula, hp, hn]
/-- Satisfaction equivalence for `depthFm`. -/
theorem sats_depthFm_iff (hp : p ∈ omega) (hn : n ∈ omega) (henv : env ∈ zfList A₀)
    (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (depthFm p n) env ↔ isDepth (A₀ : ZFClass.{u}) (zfNth p env) (zfNth n env) := by
  rw [depthFm, isDepth_iff']; simp +contextual (maxDischargeDepth := 32)
    [formulaNFm_mem_zfFormula, sats_formulaNFm_iff, hp, hn, henv, hA₀]
/-- Reflection theorem for `isDepth`. -/
theorem isDepth_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isDepth lClass (f x) (g x))
      (fun i x ↦ isDepth (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isDepth_iff']
  exact reflects_exists (reflects_exists (reflects_exists (reflects_and
    (isFormulaN_reflection _ _) (reflects_and (reflects_id _) (reflects_and
    (isSuccessor_reflection _ _) (reflects_and (isFormulaN_reflection _ _) (reflects_id _)))))))
/-- Internalized `Member(x, y)` constructor formula `Member_fm(x, y, z)`. -/
@[irreducible] noncomputable def memberFm (x y z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfAnd (pairFm (shiftVar 2 x) (shiftVar 2 y) (zfNat 1))
    (zfAnd (inlFm (zfNat 1) (zfNat 0)) (inlFm (zfNat 0) (shiftVar 2 z)))))
/-- Formula membership for `memberFm`. -/
theorem memberFm_mem_zfFormula (hx : x ∈ omega) (hy : y ∈ omega) (hz : z ∈ omega) :
    memberFm x y z ∈ zfFormula := by rw [memberFm]; simp (maxDischargeDepth := 32) [hx, hy, hz]
/-- Satisfaction equivalence for `memberFm`. -/
theorem sats_memberFm_iff (hx : x ∈ omega) (hy : y ∈ omega) (hz : z ∈ omega)
    (henv : env ∈ zfList A₀) : zfSats A₀ (memberFm x y z) env ↔
      isMember (A₀ : ZFClass.{u}) (zfNth x env) (zfNth y env) (zfNth z env) := by
  rw [memberFm, isMember_iff']; simp +contextual (maxDischargeDepth := 32) [hx, hy, hz, henv]
/-- Reflection theorem for `isMember`. -/
theorem isMember_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isMember lClass (f x) (g x) (h x))
      (fun i x ↦ isMember (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isMember_iff']; exact reflects_exists (reflects_exists (reflects_and
    (isPair_reflection _ _ _) (reflects_and (isInl_reflection _ _) (isInl_reflection _ _))))
/-- Internalized `Equal(x, y)` constructor formula `Equal_fm(x, y, z)`. -/
@[irreducible] noncomputable def equalFm (x y z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfAnd (pairFm (shiftVar 2 x) (shiftVar 2 y) (zfNat 1))
    (zfAnd (inrFm (zfNat 1) (zfNat 0)) (inlFm (zfNat 0) (shiftVar 2 z)))))
/-- Formula membership for `equalFm`. -/
theorem equalFm_mem_zfFormula (hx : x ∈ omega) (hy : y ∈ omega) (hz : z ∈ omega) :
    equalFm x y z ∈ zfFormula := by rw [equalFm]; simp (maxDischargeDepth := 32) [hx, hy, hz]
/-- Satisfaction equivalence for `equalFm`. -/
theorem sats_equalFm_iff (hx : x ∈ omega) (hy : y ∈ omega) (hz : z ∈ omega)
    (henv : env ∈ zfList A₀) : zfSats A₀ (equalFm x y z) env ↔
      isEqual (A₀ : ZFClass.{u}) (zfNth x env) (zfNth y env) (zfNth z env) := by
  rw [equalFm, isEqual_iff']; simp +contextual (maxDischargeDepth := 32) [hx, hy, hz, henv]
/-- Reflection theorem for `isEqual`. -/
theorem isEqual_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isEqual lClass (f x) (g x) (h x))
      (fun i x ↦ isEqual (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isEqual_iff']; exact reflects_exists (reflects_exists (reflects_and
    (isPair_reflection _ _ _) (reflects_and (isInr_reflection _ _) (isInl_reflection _ _))))
/-- Internalized `Nand(p, q)` constructor formula `Nand_fm(p, q, z)`. -/
@[irreducible] noncomputable def nandFm (p q z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfAnd (pairFm (shiftVar 2 p) (shiftVar 2 q) (zfNat 1))
    (zfAnd (inlFm (zfNat 1) (zfNat 0)) (inrFm (zfNat 0) (shiftVar 2 z)))))
/-- Formula membership for `nandFm`. -/
theorem nandFm_mem_zfFormula (hp : p ∈ omega) (hq : q ∈ omega) (hz : z ∈ omega) :
    nandFm p q z ∈ zfFormula := by rw [nandFm]; simp (maxDischargeDepth := 32) [hp, hq, hz]
/-- Satisfaction equivalence for `nandFm`. -/
theorem sats_nandFm_iff (hp : p ∈ omega) (hq : q ∈ omega) (hz : z ∈ omega)
    (henv : env ∈ zfList A₀) : zfSats A₀ (nandFm p q z) env ↔
      isNand (A₀ : ZFClass.{u}) (zfNth p env) (zfNth q env) (zfNth z env) := by
  rw [nandFm, isNand_iff']; simp +contextual (maxDischargeDepth := 32) [hp, hq, hz, henv]
/-- Reflection theorem for `isNand`. -/
theorem isNand_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isNand lClass (f x) (g x) (h x))
      (fun i x ↦ isNand (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isNand_iff']; exact reflects_exists (reflects_exists (reflects_and
    (isPair_reflection _ _ _) (reflects_and (isInl_reflection _ _) (isInr_reflection _ _))))
/-- Internalized `Forall(p)` constructor formula `Forall_fm(p, z)`. -/
@[irreducible] noncomputable def forallFm (p z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (inrFm (shiftVar 1 p) (zfNat 0)) (inrFm (zfNat 0) (shiftVar 1 z)))
/-- Formula membership for `forallFm`. -/
theorem forallFm_mem_zfFormula (hp : p ∈ omega) (hz : z ∈ omega) : forallFm p z ∈ zfFormula := by
  rw [forallFm]; simp (maxDischargeDepth := 32) [hp, hz]
/-- Satisfaction equivalence for `forallFm`. -/
theorem sats_forallFm_iff (hp : p ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (forallFm p z) env ↔ isForall (A₀ : ZFClass.{u}) (zfNth p env) (zfNth z env) := by
  rw [forallFm, isForall_iff']; simp +contextual (maxDischargeDepth := 32) [hp, hz, henv]
/-- Reflection theorem for `isForall`. -/
theorem isForall_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isForall lClass (f x) (g x))
      (fun i x ↦ isForall (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isForall_iff']
  exact reflects_exists (reflects_and (isInr_reflection _ _) (isInr_reflection _ _))
attribute [local simp] boolOfOFm_mem_zfFormula consFm_mem_zfFormula sats_consFm_iff
  depthFm_mem_zfFormula memberFm_mem_zfFormula sats_memberFm_iff equalFm_mem_zfFormula
  sats_equalFm_iff nandFm_mem_zfFormula sats_nandFm_iff forallFm_mem_zfFormula sats_forallFm_iff
/-- Internalized formula case-split `formula_case_fm(pA, pB, pC, pD, p, z)`. -/
@[irreducible] noncomputable def formulaCaseFm
    (pA pB pC : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (pD : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (p z : ZFSet.{u}) : ZFSet.{u} :=
  zfOr (zfExists (zfExists (zfAnd (memberFm (zfNat 1) (zfNat 0) (shiftVar 2 p))
      (pA 2 (zfNat 1) (zfNat 0) (shiftVar 2 z)))))
    (zfOr (zfExists (zfExists (zfAnd (equalFm (zfNat 1) (zfNat 0) (shiftVar 2 p))
        (pB 2 (zfNat 1) (zfNat 0) (shiftVar 2 z)))))
      (zfOr (zfExists (zfExists (zfAnd (nandFm (zfNat 1) (zfNat 0) (shiftVar 2 p))
          (pC 2 (zfNat 1) (zfNat 0) (shiftVar 2 z)))))
        (zfOr (zfExists (zfAnd (forallFm (zfNat 0) (shiftVar 1 p))
            (pD 1 (zfNat 0) (shiftVar 1 z))))
          (zfAnd (zfNeg (zfExists (zfExists (memberFm (zfNat 1) (zfNat 0) (shiftVar 2 p)))))
          (zfAnd (zfNeg (zfExists (zfExists (equalFm (zfNat 1) (zfNat 0) (shiftVar 2 p)))))
          (zfAnd (zfNeg (zfExists (zfExists (nandFm (zfNat 1) (zfNat 0) (shiftVar 2 p)))))
          (zfAnd (zfNeg (zfExists (forallFm (zfNat 0) (shiftVar 1 p)))) (emptyFm z))))))))
/-- Formula membership for `formulaCaseFm`. -/
theorem formulaCaseFm_mem_zfFormula
    {pA pB pC : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {pD : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hpA : ∀ k x y z, x ∈ omega → y ∈ omega → z ∈ omega → pA k x y z ∈ zfFormula)
    (hpB : ∀ k x y z, x ∈ omega → y ∈ omega → z ∈ omega → pB k x y z ∈ zfFormula)
    (hpC : ∀ k x y z, x ∈ omega → y ∈ omega → z ∈ omega → pC k x y z ∈ zfFormula)
    (hpD : ∀ k x z, x ∈ omega → z ∈ omega → pD k x z ∈ zfFormula)
    (hp : p ∈ omega) (hz : z ∈ omega) : formulaCaseFm pA pB pC pD p z ∈ zfFormula := by
  rw [formulaCaseFm]
  simp (maxDischargeDepth := 32) [hpA 2 _ _ _, hpB 2 _ _ _, hpC 2 _ _ _, hpD 1 _ _, hp, hz]
private lemma sats_branch2_iff {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {C : ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {pC : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {pR : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hpCm : ∀ a b c, a ∈ omega → b ∈ omega → c ∈ omega → pC a b c ∈ zfFormula)
    (hpCs : ∀ {e a b c}, a ∈ omega → b ∈ omega → c ∈ omega → e ∈ zfList A₀ →
      (zfSats A₀ (pC a b c) e ↔ C (A₀ : ZFClass.{u}) (zfNth a e) (zfNth b e) (zfNth c e)))
    (hpR : Tracks3 A₀ env R pR) (hp : p ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (zfExists (zfExists (zfAnd (pC (zfNat 1) (zfNat 0) (shiftVar 2 p))
      (pR 2 (zfNat 1) (zfNat 0) (shiftVar 2 z))))) env ↔
      ∃ x ∈ A₀, ∃ y ∈ A₀, C (A₀ : ZFClass.{u}) x y (zfNth p env) ∧ R x y (zfNth z env) := by
  have h1 := hpCm (zfNat 1) (zfNat 0) (shiftVar 2 p) (nM 1) (nM 0) (sM 2 hp)
  have h2 := hpR.1 2 (zfNat 1) (zfNat 0) (shiftVar 2 z) (nM 1) (nM 0) (sM 2 hz)
  rw [Iff.comm, sats_exists_iff (exF (andF h1 h2)) henv]
  refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
  rw [sats_exists_iff (andF h1 h2) (cM hx henv)]
  refine exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
  let e2 := zfCons y (zfCons x env); have he2 : e2 ∈ zfList A₀ := cM hy (cM hx henv)
  have hr := hpR.2 2 [y, x] rfl (fun w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    exact hw.elim (· ▸ hy) (· ▸ hx)) (nM 1) (nM 0) (sM 2 hz)
  rw [zfAppend_toZFList_cons] at hr; dsimp only [List.foldr] at hr
  rw [sats_and_iff h1 h2 he2, hpCs (nM 1) (nM 0) (sM 2 hp) he2, hr]
  simp only [e2, nth0, nthS, sh2 hp, sh1 hp, sh2 hz, sh1 hz]
/-- Satisfaction equivalence for `formulaCaseFm`. -/
theorem sats_formulaCaseFm_iff
    {isA isB isC : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} {isD : ZFSet.{u} → ZFSet.{u} → Prop}
    {pA pB pC : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    {pD : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hpA : Tracks3 A₀ env isA pA) (hpB : Tracks3 A₀ env isB pB) (hpC : Tracks3 A₀ env isC pC)
    (hpD : Tracks2 A₀ env isD pD) (hp : p ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (formulaCaseFm pA pB pC pD p z) env ↔
      isFormulaCase (A₀ : ZFClass.{u}) isA isB isC isD (zfNth p env) (zfNth z env) := by
  rw [formulaCaseFm, isFormulaCase_iff']
  have hA := exF (exF (andF (memberFm_mem_zfFormula (nM 1) (nM 0) (sM 2 hp))
    (hpA.1 2 _ _ _ (nM 1) (nM 0) (sM 2 hz))))
  have hB := exF (exF (andF (equalFm_mem_zfFormula (nM 1) (nM 0) (sM 2 hp))
    (hpB.1 2 _ _ _ (nM 1) (nM 0) (sM 2 hz))))
  have hC := exF (exF (andF (nandFm_mem_zfFormula (nM 1) (nM 0) (sM 2 hp))
    (hpC.1 2 _ _ _ (nM 1) (nM 0) (sM 2 hz))))
  have hD := exF (andF (forallFm_mem_zfFormula (nM 0) (sM 1 hp)) (hpD.1 1 _ _ (nM 0) (sM 1 hz)))
  have hDef : zfAnd (zfNeg (zfExists (zfExists (memberFm (zfNat 1) (zfNat 0) (shiftVar 2 p)))))
      (zfAnd (zfNeg (zfExists (zfExists (equalFm (zfNat 1) (zfNat 0) (shiftVar 2 p)))))
      (zfAnd (zfNeg (zfExists (zfExists (nandFm (zfNat 1) (zfNat 0) (shiftVar 2 p)))))
      (zfAnd (zfNeg (zfExists (forallFm (zfNat 0) (shiftVar 1 p)))) (emptyFm z)))) ∈
      zfFormula := by simp (maxDischargeDepth := 32) [hp, hz]
  rw [sats_or_iff hA (orF hB (orF hC (orF hD hDef))) henv,
    sats_or_iff hB (orF hC (orF hD hDef)) henv, sats_or_iff hC (orF hD hDef) henv,
    sats_or_iff hD hDef henv,
    sats_branch2_iff (C := isMember) (fun _ _ _ ↦ memberFm_mem_zfFormula)
      (fun hx hy hz' he ↦ sats_memberFm_iff hx hy hz' he) hpA hp hz henv,
    sats_branch2_iff (C := isEqual) (fun _ _ _ ↦ equalFm_mem_zfFormula)
      (fun hx hy hz' he ↦ sats_equalFm_iff hx hy hz' he) hpB hp hz henv,
    sats_branch2_iff (C := isNand) (fun _ _ _ ↦ nandFm_mem_zfFormula)
      (fun hx hy hz' he ↦ sats_nandFm_iff hx hy hz' he) hpC hp hz henv]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_)))
  · rw [Iff.comm, sats_exists_iff (andF (forallFm_mem_zfFormula (nM 0) (sM 1 hp))
      (hpD.1 1 _ _ (nM 0) (sM 1 hz))) henv]
    refine exists_congr fun q' ↦ and_congr_right fun hq' ↦ ?_
    have he1 := cM hq' henv
    have hr := hpD.2 1 [q'] rfl (fun w hw ↦ (List.mem_singleton.mp hw) ▸ hq') (nM 0) (sM 1 hz)
    rw [zfAppend_toZFList_cons] at hr; dsimp only [List.foldr] at hr
    rw [sats_and_iff (forallFm_mem_zfFormula (nM 0) (sM 1 hp)) (hpD.1 1 _ _ (nM 0) (sM 1 hz)) he1,
      sats_forallFm_iff (nM 0) (sM 1 hp) he1, hr, nth0, sh1 hp, sh1 hz]
  · simp +contextual (maxDischargeDepth := 32) [hp, hz, henv]
/-- Reflection theorem for `isFormulaCase` with context-dependent branch relations. -/
theorem isFormulaCase_reflection
    {isA isB isC : ZFSet.{u} → ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {isD : ZFSet.{u} → ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hA : ∀ k f₁ f₂ f₃ : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ isA (k x) lClass (f₁ x) (f₂ x) (f₃ x))
        (fun i x ↦ isA (k x) (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x)))
    (hB : ∀ k f₁ f₂ f₃ : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ isB (k x) lClass (f₁ x) (f₂ x) (f₃ x))
        (fun i x ↦ isB (k x) (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x)))
    (hC : ∀ k f₁ f₂ f₃ : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ isC (k x) lClass (f₁ x) (f₂ x) (f₃ x))
        (fun i x ↦ isC (k x) (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x)))
    (hD : ∀ k f₁ f₂ : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ isD (k x) lClass (f₁ x) (f₂ x))
        (fun i x ↦ isD (k x) (lSet i : ZFClass.{u}) (f₁ x) (f₂ x)))
    (q p z : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isFormulaCase lClass (isA (q x) lClass) (isB (q x) lClass)
        (isC (q x) lClass) (isD (q x) lClass) (p x) (z x))
      (fun i x ↦ isFormulaCase (lSet i : ZFClass.{u}) (isA (q x) (lSet i : ZFClass.{u}))
        (isB (q x) (lSet i : ZFClass.{u})) (isC (q x) (lSet i : ZFClass.{u}))
        (isD (q x) (lSet i : ZFClass.{u})) (p x) (z x)) := by
  simp only [isFormulaCase_iff']
  refine reflects_or (reflects_exists (reflects_exists (reflects_and
    (isMember_reflection _ _ _) (hA _ _ _ _)))) (reflects_or (reflects_exists (reflects_exists
    (reflects_and (isEqual_reflection _ _ _) (hB _ _ _ _)))) (reflects_or (reflects_exists
    (reflects_exists (reflects_and (isNand_reflection _ _ _) (hC _ _ _ _)))) (reflects_or
    (reflects_exists (reflects_and (isForall_reflection _ _) (hD _ _ _))) (reflects_and
    (reflects_not (reflects_exists (reflects_exists (isMember_reflection _ _ _)))) (reflects_and
    (reflects_not (reflects_exists (reflects_exists (isEqual_reflection _ _ _)))) (reflects_and
    (reflects_not (reflects_exists (reflects_exists (isNand_reflection _ _ _)))) (reflects_and
    (reflects_not (reflects_exists (isForall_reflection _ _))) (isEmpty_reflection _))))))))
/-- Internalized `isFormulaRec` formula using a shifted ternary builder `pMH`. -/
@[irreducible] noncomputable def isFormulaRecFm
    (pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (p z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (finiteOrdinalFm (zfNat 0)) (zfAnd (depthFm (shiftVar 1 p) (zfNat 0))
    (zfExists (zfAnd (successorFm (zfNat 1) (zfNat 0))
      (zfExists (zfAnd (isTransrecFm (fun k ↦ pMH (k + 3)) (zfNat 1) (zfNat 0))
        (funApplyFm (zfNat 0) (shiftVar 3 p) (shiftVar 3 z))))))))
/-- Formula membership for `isFormulaRecFm`. -/
theorem isFormulaRecFm_mem_zfFormula {pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hpMH : ∀ k x y z, x ∈ omega → y ∈ omega → z ∈ omega → pMH k x y z ∈ zfFormula)
    (hp : p ∈ omega) (hz : z ∈ omega) : isFormulaRecFm pMH p z ∈ zfFormula := by
  rw [isFormulaRecFm]
  exact exF (andF (finiteOrdinalFm_mem_zfFormula (nM 0)) (andF (depthFm_mem_zfFormula (sM 1 hp)
    (nM 0)) (exF (andF (successorFm_mem_zfFormula (nM 1) (nM 0)) (exF (andF
    (isTransrecFm_mem_zfFormula (fun k ↦ hpMH (k + 3)) (nM 1) (nM 0))
    (funApplyFm_mem_zfFormula (nM 0) (sM 3 hp) (sM 3 hz))))))))
/-- Satisfaction equivalence for `isFormulaRecFm`. -/
theorem sats_isFormulaRecFm_iff {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (hpMH : Tracks3 A₀ env MH pMH)
    (hp : p ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (isFormulaRecFm pMH p z) env ↔
      isFormulaRec (A₀ : ZFClass.{u}) MH (zfNth p env) (zfNth z env) := by
  rw [isFormulaRecFm, isFormulaRec_iff']
  have hF := finiteOrdinalFm_mem_zfFormula (nM 0); have hD := depthFm_mem_zfFormula (sM 1 hp) (nM 0)
  have hS := successorFm_mem_zfFormula (nM 1) (nM 0)
  have hT := isTransrecFm_mem_zfFormula (fun k ↦ hpMH.1 (k + 3)) (nM 1) (nM 0)
  have hA := funApplyFm_mem_zfFormula (nM 0) (sM 3 hp) (sM 3 hz)
  rw [Iff.comm, sats_exists_iff (andF hF (andF hD (exF (andF hS (exF (andF hT hA)))))) henv]
  refine exists_congr fun dp ↦ and_congr_right fun hdp ↦ ?_; have he1 := cM hdp henv
  have hlen0 : zfNat.{u} 0 ∈ zfLength (zfCons dp env) :=
    zfNat_mem_zfLength_cons henv (xs := [dp]) (by simp)
  rw [sats_and_iff hF (andF hD (exF (andF hS (exF (andF hT hA))))) he1,
    sats_finiteOrdinalFm_iff hlen0 he1 hA₀, sats_and_iff hD (exF (andF hS (exF (andF hT hA)))) he1,
    sats_depthFm_iff (sM 1 hp) (nM 0) he1 hA₀, nth0, sh1 hp]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Iff.comm, sats_exists_iff (andF hS (exF (andF hT hA))) he1]
  refine exists_congr fun sdp ↦ and_congr_right fun hsdp ↦ ?_; have he2 := cM hsdp he1
  rw [sats_and_iff hS (exF (andF hT hA)) he2, sats_successorFm_iff (nM 1) (nM 0) he2, nth0, nthS,
    nth0]; refine and_congr_right fun _ ↦ ?_; rw [Iff.comm, sats_exists_iff (andF hT hA) he2]
  refine exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
  let e3 := zfCons f (zfCons sdp (zfCons dp env)); have he3 : e3 ∈ zfList A₀ := cM hf he2
  have hp3 : Tracks3 A₀ e3 MH (fun k ↦ pMH (k + 3)) := by
    change Tracks3 A₀ ([f, sdp, dp].foldr zfCons env) MH (fun k ↦ pMH (k + 3))
    rw [← zfAppend_toZFList_cons [f, sdp, dp] env]
    exact tracks3_prepend hpMH (d := 3) (ys := [f, sdp, dp]) rfl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro w (rfl | rfl | rfl) <;> assumption)
  rw [sats_and_iff hT hA he3, sats_isTransrecFm_iff hp3 (nM 1) (nM 0) he3 hA₀,
    sats_funApplyFm_iff (nM 0) (sM 3 hp) (sM 3 hz) he3]
  simp only [e3, nth0, nthS, sh3 hp, sh2 hp, sh1 hp, sh3 hz, sh2 hz, sh1 hz]
/-- Reflection theorem for `isFormulaRec`. -/
theorem isFormulaRec_reflection
    {MH : ZFSet.{u} → ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hMH : ∀ k f₁ f₂ f₃ : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ MH (k x) lClass (f₁ x) (f₂ x) (f₃ x))
        (fun i x ↦ MH (k x) (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x)))
    (q p z : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isFormulaRec lClass (MH (q x) lClass) (p x) (z x))
      (fun i x ↦ isFormulaRec (lSet i : ZFClass.{u}) (MH (q x) (lSet i : ZFClass.{u}))
        (p x) (z x)) := by
  simp only [isFormulaRec_iff']
  exact reflects_exists (reflects_and (isFiniteOrdinal_reflection _) (reflects_and
    (isDepth_reflection _ _) (reflects_exists (reflects_and (isSuccessor_reflection _ _)
    (reflects_exists (reflects_and (isTransrec_reflection hMH
      (fun x ↦ q x.pairFst.pairFst.pairFst) _ _) (isFunApply_reflection _ _ _)))))))
end BasicFormulaHelpers
attribute [local simp] boolOfOFm_mem_zfFormula consFm_mem_zfFormula sats_consFm_iff
  depthFm_mem_zfFormula

/-! ### 3. Functional & relational `satisfies` parameters and `IsMSatisfies` (§8.1) -/

section SatisfiesSpec
variable {A₀ env A h p q rp rq x y z zz : ZFSet.{u}}
/-- `Member` case functional parameter `satisfies_a(A, x, y)`. -/
noncomputable def satisfiesA (A x y : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.mkFn (zfList A) (fun env ↦ zfBoolOfO (zfNth x env ∈ zfNth y env))
/-- `Equal` case functional parameter `satisfies_b(A, x, y)`. -/
noncomputable def satisfiesB (A x y : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.mkFn (zfList A) (fun env ↦ zfBoolOfO (zfNth x env = zfNth y env))
/-- `Nand` case functional parameter `satisfies_c(A, p, q, rp, rq)`. -/
noncomputable def satisfiesC (A _p _q rp rq : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.mkFn (zfList A) (fun env ↦ zfBoolNot (zfBoolAnd (zfApply rp env) (zfApply rq env)))
/-- `Forall` case functional parameter `satisfies_d(A, p, rp)`. -/
noncomputable def satisfiesD (A _p rp : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.mkFn (zfList A) (fun env ↦ zfBoolOfO (∀ x ∈ A, zfApply rp (zfCons x env) = ZFSet.zfNat 1))
/-- Direct identity expressing `zfSatisfies A p` as `zfFormulaRec`. -/
theorem zfSatisfies_eq_zfFormulaRec (A p : ZFSet.{u}) :
    zfSatisfies A p =
      zfFormulaRec (satisfiesA A) (satisfiesB A) (satisfiesC A) (satisfiesD A) p := by
  by_cases hp : p ∈ zfFormula
  · revert p; refine zfFormula_induction ?_ ?_ ?_ ?_
    · intro x y; rw [zfSatisfies_member (nM x) (nM y), zfFormulaRec_member (nM x) (nM y)]; rfl
    · intro x y; rw [zfSatisfies_equal (nM x) (nM y), zfFormulaRec_equal (nM x) (nM y)]; rfl
    · intro p hp q hq ihp ihq; rw [zfSatisfies_nand hp hq, zfFormulaRec_nand hp hq, ihp, ihq]; rfl
    · intro p hp ihp; rw [zfSatisfies_forall hp, zfFormulaRec_forall hp, ihp]; rfl
  · classical
    have h1 : zfSatisfies A p = ∅ := ite_eq_right_iff.mpr fun h ↦ (hp h).elim
    have h2 : zfFormulaRec (satisfiesA A) (satisfiesB A) (satisfiesC A) (satisfiesD A) p = ∅ :=
      ite_eq_right_iff.mpr fun h ↦ (hp h).elim
    exact h1.trans h2.symm
/-- Relativized recursive lookup `rp = h ` succ(depth(p)) ` p`. -/
def isDepthApply (M : ZFClass.{u}) (h p rp : ZFSet.{u}) : Prop :=
  ∃ dp ∈ M, isFiniteOrdinal M dp ∧ isDepth M p dp ∧ ∃ sdp ∈ M, isSuccessor M dp sdp ∧
    ∃ hsp ∈ M, isFunApply M h sdp hsp ∧ isFunApply M hsp p rp
/-- Absoluteness of `isDepthApply` on `zfFormula` inside `IsMEclose` models. -/
@[simp] theorem depthApply_abs {M : ZFClass.{u}} [hME : IsMEclose M] {h p rp : ZFSet.{u}}
    (hh : h ∈ M) (hp : p ∈ zfFormula) (hrp : rp ∈ M) :
    isDepthApply M h p rp ↔ rp = zfApply (zfApply h (zfSucc (zfDepth p))) p := by
  have hpM := zfFormula_mem_of_mem (M := M) hp; have hdpO : zfDepth p ∈ ZFSet.omega := nM _
  have hdpM := transM hME.omegaMem hdpO; have hsdpM := succ_mem hdpM
  have hhspM := funApply_mem hh hsdpM; constructor
  · rintro ⟨_, hdpM', hfin, hd, _, hsdpM', hsucc, _, hhspM', h1, h2⟩
    rw [finiteOrdinal_abs hdpM'] at hfin; rw [depth_abs hp hfin] at hd; subst hd
    rw [successor_abs hdpM hsdpM'] at hsucc; subst hsucc
    rw [funApply_abs hh hsdpM hhspM'] at h1; subst h1; exact (funApply_abs hhspM hpM hrp).mp h2
  · exact fun heq ↦ ⟨_, hdpM, (finiteOrdinal_abs hdpM).mpr hdpO, (depth_abs hp hdpO).mpr rfl,
      _, hsdpM, (successor_abs hdpM hsdpM).mpr rfl, _, hhspM,
      (funApply_abs hh hsdpM hhspM).mpr rfl, (funApply_abs hhspM hpM hrp).mpr heq⟩
/-- Internalized `isDepthApply` formula `depth_apply_fm(h, p, rp)`. -/
@[irreducible] noncomputable def depthApplyFm (h p rp : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (finiteOrdinalFm (zfNat 0)) (zfAnd (depthFm (shiftVar 1 p) (zfNat 0))
    (zfExists (zfAnd (successorFm (zfNat 1) (zfNat 0))
      (zfExists (zfAnd (funApplyFm (shiftVar 3 h) (zfNat 1) (zfNat 0))
        (funApplyFm (zfNat 0) (shiftVar 3 p) (shiftVar 3 rp))))))))
/-- Formula membership for `depthApplyFm`. -/
theorem depthApplyFm_mem_zfFormula (hh : h ∈ omega) (hp : p ∈ omega) (hrp : rp ∈ omega) :
    depthApplyFm h p rp ∈ zfFormula := by
  rw [depthApplyFm]; simp (maxDischargeDepth := 32) [finiteOrdinalFm_mem_zfFormula, hh, hp, hrp]
/-- Satisfaction equivalence for `depthApplyFm`. -/
theorem sats_depthApplyFm_iff (hh : h ∈ omega) (hp : p ∈ omega) (hrp : rp ∈ omega)
    (henv : env ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (depthApplyFm h p rp) env ↔
      isDepthApply (A₀ : ZFClass.{u}) (zfNth h env) (zfNth p env) (zfNth rp env) := by
  rw [depthApplyFm, isDepthApply]
  have hF := finiteOrdinalFm_mem_zfFormula (nM 0); have hD := depthFm_mem_zfFormula (sM 1 hp) (nM 0)
  have hR : zfExists (zfAnd (successorFm (zfNat 1) (zfNat 0)) (zfExists (zfAnd
      (funApplyFm (shiftVar 3 h) (zfNat 1) (zfNat 0))
      (funApplyFm (zfNat 0) (shiftVar 3 p) (shiftVar 3 rp))))) ∈ zfFormula := by
    simp (maxDischargeDepth := 32) [hh, hp, hrp]
  rw [Iff.comm, sats_exists_iff (andF hF (andF hD hR)) henv]
  refine exists_congr fun dp ↦ and_congr_right fun hdp ↦ ?_; have he1 := cM hdp henv
  have hlen0 : zfNat.{u} 0 ∈ zfLength (zfCons dp env) :=
    zfNat_mem_zfLength_cons henv (xs := [dp]) (by simp)
  rw [sats_and_iff hF (andF hD hR) he1, sats_finiteOrdinalFm_iff hlen0 he1 hA₀,
    sats_and_iff hD hR he1, sats_depthFm_iff (sM 1 hp) (nM 0) he1 hA₀, nth0, sh1 hp]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp +contextual (maxDischargeDepth := 32) [hh, hp, hrp, he1]
/-- Reflection theorem for `isDepthApply`. -/
theorem isDepthApply_reflection (f g k : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isDepthApply lClass (f x) (g x) (k x))
      (fun i x ↦ isDepthApply (lSet i : ZFClass.{u}) (f x) (g x) (k x)) :=
  reflects_exists (reflects_and (isFiniteOrdinal_reflection _) (reflects_and
    (isDepth_reflection _ _) (reflects_exists (reflects_and (isSuccessor_reflection _ _)
    (reflects_exists (reflects_and (isFunApply_reflection _ _ _) (isFunApply_reflection _ _ _)))))))
/-- Relational λ-body for `satisfiesA`. -/
def satisfiesABody (M : ZFClass.{u}) (x y env z : ZFSet.{u}) : Prop :=
  isBoolOfO M (∃ nx ∈ M, ∃ ny ∈ M, isNth M x env nx ∧ isNth M y env ny ∧ nx ∈ ny) z
/-- Relational λ-body for `satisfiesB`. -/
def satisfiesBBody (M : ZFClass.{u}) (x y env z : ZFSet.{u}) : Prop :=
  isBoolOfO M (∃ nx ∈ M, ∃ ny ∈ M, isNth M x env nx ∧ isNth M y env ny ∧ nx = ny) z
/-- Relational λ-body for `satisfiesC`. -/
def satisfiesCBody (M : ZFClass.{u}) (h p q env z : ZFSet.{u}) : Prop :=
  isBoolOfO M (¬ (∃ rp ∈ M, ∃ rq ∈ M, ∃ ap ∈ M, ∃ aq ∈ M, isDepthApply M h p rp ∧
    isDepthApply M h q rq ∧ isFunApply M rp env ap ∧ isFunApply M rq env aq ∧
    isNumber1 M ap ∧ isNumber1 M aq)) z
/-- Relational λ-body for `satisfiesD`. -/
def satisfiesDBody (M : ZFClass.{u}) (A h p env z : ZFSet.{u}) : Prop :=
  isBoolOfO M (∀ x ∈ M, x ∈ A → ∃ rp ∈ M, ∃ ce ∈ M, ∃ ap ∈ M,
    isDepthApply M h p rp ∧ isCons M x env ce ∧ isFunApply M rp ce ap ∧ isNumber1 M ap) z
/-- Relativized `satisfies_is_a(M, A, x, y, zz)`. -/
def satisfiesIsA (M : ZFClass.{u}) (A x y zz : ZFSet.{u}) : Prop :=
  ∀ lA ∈ M, isList M A lA → isLambda M lA (satisfiesABody M x y) zz
/-- Relativized `satisfies_is_b(M, A, x, y, zz)`. -/
def satisfiesIsB (M : ZFClass.{u}) (A x y zz : ZFSet.{u}) : Prop :=
  ∀ lA ∈ M, isList M A lA → isLambda M lA (satisfiesBBody M x y) zz
/-- Relativized `satisfies_is_c(M, A, h, p, q, zz)`. -/
def satisfiesIsC (M : ZFClass.{u}) (A h p q zz : ZFSet.{u}) : Prop :=
  ∀ lA ∈ M, isList M A lA → isLambda M lA (satisfiesCBody M h p q) zz
/-- Relativized `satisfies_is_d(M, A, h, p, zz)`. -/
def satisfiesIsD (M : ZFClass.{u}) (A h p zz : ZFSet.{u}) : Prop :=
  ∀ lA ∈ M, isList M A lA → isLambda M lA (satisfiesDBody M A h p) zz
/-- Relativized formula-recursion step `satisfies_MH(M, A, u, f, z)`. -/
def satisfiesMH (M : ZFClass.{u}) (A u f z : ZFSet.{u}) : Prop :=
  isFormulaRecMH M (satisfiesIsA M A) (satisfiesIsB M A) (satisfiesIsC M A) (satisfiesIsD M A) u f z
/-- Relativized satisfaction function `is_satisfies(M, A, p, z)`. -/
def isSatisfies (M : ZFClass.{u}) (A p z : ZFSet.{u}) : Prop :=
  isFormulaRec M (satisfiesMH M A) p z
private lemma satisfiesMH_iff' {M : ZFClass.{u}} {u' f : ZFSet.{u}} :
    satisfiesMH M A u' f z ↔ ∀ fml ∈ M, isFormula M fml → isLambda M fml
      (isFormulaCase M (satisfiesIsA M A) (satisfiesIsB M A)
        (satisfiesIsC M A f) (satisfiesIsD M A f)) z := Iff.rfl
/-- Paulson's `M_satisfies` locale extending `IsMEclose` with the six strong-replacement instances
required for the absoluteness of `satisfies`. -/
class IsMSatisfies (M : ZFClass.{u}) : Prop extends IsMEclose M where
  /-- Strong replacement for the `Member` case λ-abstraction. -/
  satisfiesARep : ∀ A ∈ M, ∀ x ∈ ZFSet.omega, ∀ y ∈ ZFSet.omega, StrongReplacementAx M
    (fun env z ↦ ∃ bo ∈ M, ∃ nx ∈ M, ∃ ny ∈ M, env ∈ zfList A ∧ isNth M x env nx ∧
      isNth M y env ny ∧ isBoolOfO M (nx ∈ ny) bo ∧ isPair M env bo z)
  /-- Strong replacement for the `Equal` case λ-abstraction. -/
  satisfiesBRep : ∀ A ∈ M, ∀ x ∈ ZFSet.omega, ∀ y ∈ ZFSet.omega, StrongReplacementAx M
    (fun env z ↦ ∃ bo ∈ M, ∃ nx ∈ M, ∃ ny ∈ M, env ∈ zfList A ∧ isNth M x env nx ∧
      isNth M y env ny ∧ isBoolOfO M (nx = ny) bo ∧ isPair M env bo z)
  /-- Strong replacement for the `Nand` case λ-abstraction. -/
  satisfiesCRep : ∀ A ∈ M, ∀ h ∈ M, ∀ p ∈ zfFormula, ∀ q ∈ zfFormula, StrongReplacementAx M
    (fun env z ↦ ∃ bo ∈ M, env ∈ zfList A ∧ satisfiesCBody M h p q env bo ∧ isPair M env bo z)
  /-- Strong replacement for the `Forall` case λ-abstraction. -/
  satisfiesDRep : ∀ A ∈ M, ∀ h ∈ M, ∀ p ∈ zfFormula, StrongReplacementAx M
    (fun env z ↦ ∃ bo ∈ M, env ∈ zfList A ∧ satisfiesDBody M A h p env bo ∧ isPair M env bo z)
  /-- Transfinite recursion replacement for `satisfiesMH`. -/
  satisfiesTransrecRep : ∀ A ∈ M, ∀ n ∈ ZFSet.omega, transrecReplacement M (satisfiesMH M A) n
  /-- Strong replacement for the outer λ-abstraction over `zfFormula`. -/
  satisfiesLambdaRep : ∀ A ∈ M, ∀ g ∈ M, StrongReplacementAx M
    (fun x y ↦ memFormula M x ∧ ∃ c ∈ M, isFormulaCase M (satisfiesIsA M A) (satisfiesIsB M A)
      (satisfiesIsC M A g) (satisfiesIsD M A g) x c ∧ isPair M x c y)
/-- The ambient universe `Set.univ` satisfies `IsMSatisfies`. -/
instance instIsMSatisfiesUniv : IsMSatisfies (Set.univ : ZFClass.{u}) where
  satisfiesARep _ _ _ _ _ _ := univ_strongReplacementAx _
  satisfiesBRep _ _ _ _ _ _ := univ_strongReplacementAx _
  satisfiesCRep _ _ _ _ _ _ _ _ := univ_strongReplacementAx _
  satisfiesDRep _ _ _ _ _ _ := univ_strongReplacementAx _
  satisfiesTransrecRep _ _ _ _ := univ_strongReplacementAx _
  satisfiesLambdaRep _ _ _ _ := univ_strongReplacementAx _

end SatisfiesSpec

section MSatisfiesTheory
variable {M : ZFClass.{u}} [hMS : IsMSatisfies M]
private lemma zfBoolOfO_congr' {P Q : Prop} (h : P ↔ Q) : zfBoolOfO.{u} P = zfBoolOfO.{u} Q := by
  by_cases hP : P
  · rw [zfBoolOfO_eq_one hP, zfBoolOfO_eq_one (h.mp hP)]
  · rw [zfBoolOfO_eq_empty hP, zfBoolOfO_eq_empty (mt h.mpr hP)]
private lemma zfBoolNot_zfBoolAnd_eq (a b : ZFSet.{u}) :
    zfBoolNot (zfBoolAnd a b) = zfBoolOfO (¬ (a = ZFSet.zfNat 1 ∧ b = ZFSet.zfNat 1)) := by
  by_cases h : ¬ (a = ZFSet.zfNat 1 ∧ b = ZFSet.zfNat 1)
  · rw [zfBoolOfO_eq_one h]; exact (zfBoolNot_zfBoolAnd_eq_one_iff a b).mpr h
  · rw [zfBoolOfO_eq_empty h]
    have hne : zfBoolNot (zfBoolAnd a b) ≠ ZFSet.zfNat 1 :=
      mt (zfBoolNot_zfBoolAnd_eq_one_iff a b).mp h
    have h2 : zfBoolNot (zfBoolAnd a b) ∈ ZFSet.zfNat 2 := zfBoolOfO_mem_two _
    rw [← zfSucc_zfNat, mem_zfSucc_iff] at h2
    rcases h2 with h1 | h1
    · exact (hne h1).elim
    · rw [← zfSucc_zfNat, mem_zfSucc_iff, zfNat_zero] at h1
      exact h1.elim id fun hm ↦ (ZFSet.notMem_empty _ hm).elim
private lemma eq_zfBoolOfO_congr {z : ZFSet.{u}} {P Q : Prop} (h : P ↔ Q) :
    (z = zfBoolOfO P) ↔ (z = zfBoolOfO Q) := by rw [zfBoolOfO_congr' h]
private lemma zfSucc_zfDepth_mem_omega (p : ZFSet.{u}) : zfSucc (zfDepth p) ∈ ZFSet.omega := by
  have h : zfDepth p = ZFSet.zfNat (ofZFSet p).depth := rfl
  rw [h, zfSucc_zfNat]; exact nM _
private lemma list_lambda_abs {A zz : ZFSet.{u}} {isB : ZFSet.{u} → ZFSet.{u} → Prop}
    {f : ZFSet.{u} → ZFSet.{u}} (hA : A ∈ M) (hzzM : zz ∈ M)
    (hrel : Relation1 M (zfList A) isB f) (hf : ∀ env ∈ M, env ∈ zfList A → f env ∈ M) :
    (∀ lA ∈ M, isList M A lA → isLambda M lA isB zz) ↔ zz = ZFSet.mkFn (zfList A) f := by
  have hlA := zfList_mem hA
  exact (⟨fun h ↦ h (zfList A) hlA ((list_abs hA hlA).mpr rfl),
      fun h _ hlM hl ↦ (list_abs hA hlM).mp hl ▸ h⟩ :
      (∀ lA ∈ M, isList M A lA → isLambda M lA isB zz) ↔ isLambda M (zfList A) isB zz).trans
    (lambda_abs hrel hlA hf hzzM)
private lemma list_lambda_mem {A : ZFSet.{u}} {isB : ZFSet.{u} → ZFSet.{u} → Prop}
    {f : ZFSet.{u} → ZFSet.{u}} (hA : A ∈ M) (hrel : Relation1 M (zfList A) isB f)
    (hf : ∀ env ∈ M, env ∈ zfList A → f env ∈ M)
    (hrep : StrongReplacementAx M
      (fun env z ↦ ∃ bo ∈ M, env ∈ zfList A ∧ isB env bo ∧ isPair M env bo z)) :
    ZFSet.mkFn (zfList A) f ∈ M := by
  refine lambda_mem (strongReplacement_congr (fun env henvM z hzM ↦ ?_) hrep) (zfList_mem hA) hf
  refine ⟨fun ⟨_, hboM, henvL, hb, hp'⟩ ↦ ?_, fun ⟨henvL, hz⟩ ↦ ?_⟩
  · rw [hrel env henvM _ hboM henvL] at hb; subst hb; exact ⟨henvL, (pair_abs hzM).mp hp'⟩
  · have hboM := hf env henvM henvL
    exact ⟨_, hboM, henvL, (hrel env henvM _ hboM henvL).mpr rfl, (pair_abs hzM).mpr hz⟩
private lemma satisfiesABBody_rel1 {A x y : ZFSet.{u}} (hA : A ∈ M) (hx : x ∈ ZFSet.omega)
    (hy : y ∈ ZFSet.omega) (R : ZFSet.{u} → ZFSet.{u} → Prop) :
    Relation1 M (zfList A)
      (fun env z ↦ isBoolOfO M (∃ nx ∈ M, ∃ ny ∈ M, isNth M x env nx ∧ isNth M y env ny ∧
        R nx ny) z) (fun env ↦ zfBoolOfO (R (zfNth x env) (zfNth y env))) := by
  intro env henvM z hzM henvL; dsimp only; rw [boolOfO_abs hzM]
  refine eq_zfBoolOfO_congr ⟨fun ⟨_, hnxM, _, hnyM, hnx, hny, hR⟩ ↦ ?_, fun hR ↦ ?_⟩
  · rw [nth_abs hA hx henvL hnxM] at hnx; rw [nth_abs hA hy henvL hnyM] at hny
    exact hnx ▸ hny ▸ hR
  · have hnxM := zfNth_mem (M := M) hx henvM; have hnyM := zfNth_mem (M := M) hy henvM
    exact ⟨_, hnxM, _, hnyM, (nth_abs hA hx henvL hnxM).mpr rfl,
      (nth_abs hA hy henvL hnyM).mpr rfl, hR⟩
private lemma satisfiesCBody_rel1 {A h p q : ZFSet.{u}} (hh : h ∈ M)
    (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    Relation1 M (zfList A) (satisfiesCBody M h p q)
      (fun env ↦ zfBoolNot (zfBoolAnd
        (zfApply (zfApply (zfApply h (zfSucc (zfDepth p))) p) env)
        (zfApply (zfApply (zfApply h (zfSucc (zfDepth q))) q) env))) := by
  intro env henvM z hzM _; dsimp only; rw [satisfiesCBody, boolOfO_abs hzM, zfBoolNot_zfBoolAnd_eq]
  have hrpM : zfApply (zfApply h (zfSucc (zfDepth p))) p ∈ M :=
    funApply_mem (funApply_mem hh (transM hMS.omegaMem (zfSucc_zfDepth_mem_omega p)))
      (zfFormula_mem_of_mem hp)
  have hrqM : zfApply (zfApply h (zfSucc (zfDepth q))) q ∈ M :=
    funApply_mem (funApply_mem hh (transM hMS.omegaMem (zfSucc_zfDepth_mem_omega q)))
      (zfFormula_mem_of_mem hq)
  have hapM := funApply_mem hrpM henvM; have haqM := funApply_mem hrqM henvM
  refine eq_zfBoolOfO_congr (not_congr ⟨?_, fun ⟨h5, h6⟩ ↦ ⟨_, hrpM, _, hrqM, _, hapM, _, haqM,
    (depthApply_abs hh hp hrpM).mpr rfl, (depthApply_abs hh hq hrqM).mpr rfl,
    (funApply_abs hrpM henvM hapM).mpr rfl, (funApply_abs hrqM henvM haqM).mpr rfl,
    (number1_abs hapM).mpr h5, (number1_abs haqM).mpr h6⟩⟩)
  rintro ⟨_, hrpM', _, hrqM', _, hapM', _, haqM', h1, h2, h3, h4, h5, h6⟩
  rw [depthApply_abs hh hp hrpM'] at h1; subst h1; rw [depthApply_abs hh hq hrqM'] at h2; subst h2
  rw [funApply_abs hrpM henvM hapM'] at h3; subst h3
  rw [funApply_abs hrqM henvM haqM'] at h4; subst h4
  exact ⟨(number1_abs hapM).mp h5, (number1_abs haqM).mp h6⟩
private lemma satisfiesDBody_rel1 {A h p : ZFSet.{u}} (hA : A ∈ M) (hh : h ∈ M)
    (hp : p ∈ zfFormula) :
    Relation1 M (zfList A) (satisfiesDBody M A h p)
      (fun env ↦ zfBoolOfO (∀ x ∈ A,
        zfApply (zfApply (zfApply h (zfSucc (zfDepth p))) p) (zfCons x env) = ZFSet.zfNat 1)) := by
  intro env henvM z hzM _; dsimp only; rw [satisfiesDBody, boolOfO_abs hzM]
  have hrpM : zfApply (zfApply h (zfSucc (zfDepth p))) p ∈ M :=
    funApply_mem (funApply_mem hh (transM hMS.omegaMem (zfSucc_zfDepth_mem_omega p)))
      (zfFormula_mem_of_mem hp)
  refine eq_zfBoolOfO_congr ⟨fun hall x hxA ↦ ?_, fun hall x hxM hxA ↦ ?_⟩
  · have hxM := transM hA hxA
    obtain ⟨_, hrpM', _, hceM', _, hapM', h1, h2, h3, h4⟩ := hall x hxM hxA
    rw [depthApply_abs hh hp hrpM'] at h1; subst h1; rw [cons_abs hceM'] at h2; subst h2
    rw [funApply_abs hrpM (zfCons_mem hxM henvM) hapM'] at h3; subst h3
    exact (number1_abs hapM').mp h4
  · have hceM := zfCons_mem hxM henvM; have hapM := funApply_mem hrpM hceM
    exact ⟨_, hrpM, _, hceM, _, hapM, (depthApply_abs hh hp hrpM).mpr rfl,
      (cons_abs hceM).mpr rfl, (funApply_abs hrpM hceM hapM).mpr rfl,
      (number1_abs hapM).mpr (hall x hxA)⟩
private lemma satisfiesAB_mem_aux {A x y : ZFSet.{u}} (hA : A ∈ M) (hx : x ∈ ZFSet.omega)
    (hy : y ∈ ZFSet.omega) (R : ZFSet.{u} → ZFSet.{u} → Prop)
    (hrep : StrongReplacementAx M (fun env z ↦ ∃ bo ∈ M, ∃ nx ∈ M, ∃ ny ∈ M,
      env ∈ zfList A ∧ isNth M x env nx ∧ isNth M y env ny ∧
      isBoolOfO M (R nx ny) bo ∧ isPair M env bo z)) :
    ZFSet.mkFn (zfList A) (fun env ↦ zfBoolOfO (R (zfNth x env) (zfNth y env))) ∈ M := by
  refine lambda_mem (strongReplacement_congr (fun env henvM z hzM ↦ ?_) hrep) (zfList_mem hA)
    fun _ _ _ ↦ zfBoolOfO_mem _
  refine ⟨?_, fun ⟨henvL, hz⟩ ↦ ?_⟩
  · rintro ⟨_, hboM, _, hnxM, _, hnyM, henvL, hnx, hny, hbo, hp⟩
    rw [nth_abs hA hx henvL hnxM] at hnx; subst hnx; rw [nth_abs hA hy henvL hnyM] at hny; subst hny
    rw [boolOfO_abs hboM] at hbo; subst hbo; exact ⟨henvL, (pair_abs hzM).mp hp⟩
  · have hnxM := zfNth_mem (M := M) hx henvM; have hnyM := zfNth_mem (M := M) hy henvM
    have hboM := zfBoolOfO_mem (M := M) (R (zfNth x env) (zfNth y env))
    exact ⟨_, hboM, _, hnxM, _, hnyM, henvL, (nth_abs hA hx henvL hnxM).mpr rfl,
      (nth_abs hA hy henvL hnyM).mpr rfl, (boolOfO_abs hboM).mpr rfl, (pair_abs hzM).mpr hz⟩
/-- Closure of `IsMSatisfies` models under `satisfiesA`. -/
theorem satisfiesA_mem {A x y : ZFSet.{u}} (hA : A ∈ M) (hx : x ∈ ZFSet.omega)
    (hy : y ∈ ZFSet.omega) : satisfiesA A x y ∈ M :=
  satisfiesAB_mem_aux hA hx hy (· ∈ ·) (hMS.satisfiesARep A hA x hx y hy)
/-- Relational equivalence for `satisfiesIsA` on `ω × ω`. -/
theorem satisfiesA_relation2 {A : ZFSet.{u}} (hA : A ∈ M) :
    Relation2 M ZFSet.omega ZFSet.omega (satisfiesIsA M A) (satisfiesA A) :=
  fun _ _ _ _ _ hzzM hxO hyO ↦ list_lambda_abs hA hzzM
    (satisfiesABBody_rel1 hA hxO hyO (· ∈ ·)) (fun _ _ _ ↦ zfBoolOfO_mem _)
/-- Closure of `IsMSatisfies` models under `satisfiesB`. -/
theorem satisfiesB_mem {A x y : ZFSet.{u}} (hA : A ∈ M) (hx : x ∈ ZFSet.omega)
    (hy : y ∈ ZFSet.omega) : satisfiesB A x y ∈ M :=
  satisfiesAB_mem_aux hA hx hy (· = ·) (hMS.satisfiesBRep A hA x hx y hy)
/-- Relational equivalence for `satisfiesIsB` on `ω × ω`. -/
theorem satisfiesB_relation2 {A : ZFSet.{u}} (hA : A ∈ M) :
    Relation2 M ZFSet.omega ZFSet.omega (satisfiesIsB M A) (satisfiesB A) :=
  fun _ _ _ _ _ hzzM hxO hyO ↦ list_lambda_abs hA hzzM
    (satisfiesABBody_rel1 hA hxO hyO (· = ·)) (fun _ _ _ ↦ zfBoolOfO_mem _)
/-- Closure of `IsMSatisfies` models under `satisfiesC` applied to depth lookups. -/
theorem satisfiesC_mem {A h p q : ZFSet.{u}} (hA : A ∈ M) (hh : h ∈ M)
    (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    satisfiesC A p q (zfApply (zfApply h (zfSucc (zfDepth p))) p)
      (zfApply (zfApply h (zfSucc (zfDepth q))) q) ∈ M :=
  list_lambda_mem hA (satisfiesCBody_rel1 hh hp hq) (fun _ _ _ ↦ zfBoolOfO_mem _)
    (hMS.satisfiesCRep A hA h hh p hp q hq)
/-- Relational equivalence for `satisfiesIsC` on `zfFormula × zfFormula`. -/
theorem satisfiesC_relation2 {A h : ZFSet.{u}} (hA : A ∈ M) (hh : h ∈ M) :
    Relation2 M zfFormula zfFormula (satisfiesIsC M A h)
      (fun p q ↦ satisfiesC A p q (zfApply (zfApply h (zfSucc (zfDepth p))) p)
        (zfApply (zfApply h (zfSucc (zfDepth q))) q)) :=
  fun _ _ _ _ _ hzzM hpF hqF ↦ list_lambda_abs hA hzzM
    (satisfiesCBody_rel1 hh hpF hqF) (fun _ _ _ ↦ zfBoolOfO_mem _)
/-- Closure of `IsMSatisfies` models under `satisfiesD` applied to depth lookups. -/
theorem satisfiesD_mem {A h p : ZFSet.{u}} (hA : A ∈ M) (hh : h ∈ M) (hp : p ∈ zfFormula) :
    satisfiesD A p (zfApply (zfApply h (zfSucc (zfDepth p))) p) ∈ M :=
  list_lambda_mem hA (satisfiesDBody_rel1 hA hh hp) (fun _ _ _ ↦ zfBoolOfO_mem _)
    (hMS.satisfiesDRep A hA h hh p hp)
/-- Relational equivalence for `satisfiesIsD` on `zfFormula`. -/
theorem satisfiesD_relation1 {A h : ZFSet.{u}} (hA : A ∈ M) (hh : h ∈ M) :
    Relation1 M zfFormula (satisfiesIsD M A h)
      (fun p ↦ satisfiesD A p (zfApply (zfApply h (zfSucc (zfDepth p))) p)) :=
  fun _ _ _ hzzM hpF ↦ list_lambda_abs hA hzzM
    (satisfiesDBody_rel1 hA hh hpF) (fun _ _ _ ↦ zfBoolOfO_mem _)
private lemma satisfies_lambdaRep_bridge {A g : ZFSet.{u}} (hA : A ∈ M) (hg : g ∈ M) :
    StrongReplacementAx M (fun x y ↦ x ∈ zfFormula ∧
      y = ZFSet.pair x (formulaRecCase (satisfiesA A) (satisfiesB A) (satisfiesC A)
        (satisfiesD A) g x)) := by
  refine strongReplacement_congr (fun x _ y hyM ↦ ?_) (hMS.satisfiesLambdaRep A hA g hg)
  rw [memFormula_abs]; refine and_congr_right fun hxF ↦ ?_
  have hcase : ∀ c ∈ M, isFormulaCase M (satisfiesIsA M A) (satisfiesIsB M A)
      (satisfiesIsC M A g) (satisfiesIsD M A g) x c ↔
      c = formulaRecCase (satisfiesA A) (satisfiesB A) (satisfiesC A) (satisfiesD A) g x :=
    fun c hcM ↦ formulaCase_abs hxF hcM (satisfiesA_relation2 hA) (satisfiesB_relation2 hA)
      (satisfiesC_relation2 hA hg) (satisfiesD_relation1 hA hg)
  constructor
  · rintro ⟨c, hcM, hfc, hpair⟩; rw [(hcase c hcM).mp hfc] at hpair; exact (pair_abs hyM).mp hpair
  · intro heq
    have hcM : formulaRecCase (satisfiesA A) (satisfiesB A) (satisfiesC A) (satisfiesD A)
        g x ∈ M := by
      have hrc : ∀ u, formulaRecCase (satisfiesA A) (satisfiesB A) (satisfiesC A) (satisfiesD A) g
          u = formulaCase (satisfiesA A) (satisfiesB A)
            (fun u v ↦ satisfiesC A u v (zfApply (zfApply g (zfSucc (zfDepth u))) u)
              (zfApply (zfApply g (zfSucc (zfDepth v))) v))
            (fun u ↦ satisfiesD A u (zfApply (zfApply g (zfSucc (zfDepth u))) u)) u :=
        fun _ ↦ rfl
      obtain ⟨q₀, rfl⟩ := mem_zfFormula_iff_exists_ZFFormula.mp hxF; rw [hrc]; cases q₀ with
      | member i j =>
        rw [ZFFormula.toZFSet_member, formulaCase_member]; exact satisfiesA_mem hA (nM i) (nM j)
      | equal i j =>
        rw [ZFFormula.toZFSet_equal, formulaCase_equal]; exact satisfiesB_mem hA (nM i) (nM j)
      | nand q₁ q₂ =>
        rw [ZFFormula.toZFSet_nand, formulaCase_nand]
        exact satisfiesC_mem hA hg q₁.toZFSet_mem_zfFormula q₂.toZFSet_mem_zfFormula
      | forall' q₁ =>
        rw [ZFFormula.toZFSet_forall, formulaCase_forall]
        exact satisfiesD_mem hA hg q₁.toZFSet_mem_zfFormula
    exact ⟨_, hcM, (hcase _ hcM).mpr rfl, (pair_abs hyM).mpr heq⟩
/-- Closure of `IsMSatisfies` models under `zfSatisfies`. -/
theorem satisfies_mem {A p : ZFSet.{u}} (hA : A ∈ M) (hp : p ∈ zfFormula) :
    zfSatisfies A p ∈ M := by
  rw [zfSatisfies_eq_zfFormulaRec]
  exact formulaRec_mem hp (satisfiesA_relation2 hA) (fun _ hx _ hy ↦ satisfiesA_mem hA hx hy)
    (satisfiesB_relation2 hA) (fun _ hx _ hy ↦ satisfiesB_mem hA hx hy)
    (fun _ hh ↦ satisfiesC_relation2 hA hh) (fun _ hh _ hp' _ hq' ↦ satisfiesC_mem hA hh hp' hq')
    (fun _ hh ↦ satisfiesD_relation1 hA hh) (fun _ hh _ hp' ↦ satisfiesD_mem hA hh hp')
    (hMS.satisfiesTransrecRep A hA _ (zfSucc_zfDepth_mem_omega p))
    (fun _ hg ↦ satisfies_lambdaRep_bridge hA hg)
/-- Absoluteness of `isSatisfies` inside `IsMSatisfies` models. -/
@[simp] theorem satisfies_abs {A p z : ZFSet.{u}} (hA : A ∈ M) (hz : z ∈ M)
    (hp : p ∈ zfFormula) : isSatisfies M A p z ↔ z = zfSatisfies A p := by
  rw [isSatisfies, zfSatisfies_eq_zfFormulaRec]
  exact formulaRec_abs hp hz (satisfiesA_relation2 hA) (fun _ hx _ hy ↦ satisfiesA_mem hA hx hy)
    (satisfiesB_relation2 hA) (fun _ hx _ hy ↦ satisfiesB_mem hA hx hy)
    (fun _ hh ↦ satisfiesC_relation2 hA hh) (fun _ hh _ hp' _ hq' ↦ satisfiesC_mem hA hh hp' hq')
    (fun _ hh ↦ satisfiesD_relation1 hA hh) (fun _ hh _ hp' ↦ satisfiesD_mem hA hh hp')
    (hMS.satisfiesTransrecRep A hA _ (zfSucc_zfDepth_mem_omega p))
    (fun _ hg ↦ satisfies_lambdaRep_bridge hA hg)

end MSatisfiesTheory

/-! ### 4. Internalizations, replacements in `L`, `IsMSatisfies lClass`, and `satisfiesFm`
(§8.2–§8.3) -/

section SatisfiesInL
variable {A₀ env A h p q u' x y z zz : ZFSet.{u}}
private lemma sats_listLambda_iff {isB : ZFSet.{u} → ZFSet.{u} → Prop} {pB : ZFSet.{u}}
    (hA : A ∈ omega) (hz : z ∈ omega) (hpB : pB ∈ zfFormula) (henv : env ∈ zfList A₀)
    (hA₀ : A₀.IsTransitive)
    (hB : ∀ a₀ ∈ A₀, ∀ a₁ ∈ A₀, ∀ a₂ ∈ A₀, ∀ lA ∈ A₀,
      zfSats A₀ pB (zfCons a₀ (zfCons a₁ (zfCons a₂ (zfCons lA env)))) ↔ isB a₁ a₀) :
    zfSats A₀ (zfForall (zfImplies (listFm (shiftVar 1 A) (zfNat 0))
      (lambdaFm pB (zfNat 0) (shiftVar 1 z)))) env ↔
      ∀ lA ∈ A₀, isList (A₀ : ZFClass.{u}) (zfNth A env) lA →
        isLambda (A₀ : ZFClass.{u}) lA isB (zfNth z env) := by
  have hL := listFm_mem_zfFormula (sM 1 hA) (nM 0)
  have hLam := lambdaFm_mem_zfFormula hpB (nM 0) (sM 1 hz)
  rw [sats_forall_iff (impF hL hLam) henv]
  refine forall₂_congr fun lA hlA ↦ ?_; have he1 := cM hlA henv
  rw [sats_implies_iff hL hLam he1, sats_listFm_iff (sM 1 hA) (nM 0) he1 hA₀,
    sats_lambdaFm_iff (isB := isB) hpB (nM 0) (sM 1 hz) he1
      (fun a₀ ha₀ a₁ ha₁ a₂ ha₂ ↦ (hB a₀ ha₀ a₁ ha₁ a₂ ha₂ lA hlA).symm)]
  simp only [nth0, sh1 hA, sh1 hz]
private lemma sats_satisfiesABBody_aux (R : ZFSet.{u} → ZFSet.{u} → Prop)
    {pR : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hpRm : ∀ a b, a ∈ omega → b ∈ omega → pR a b ∈ zfFormula)
    (hpRs : ∀ {e a b}, a ∈ omega → b ∈ omega → e ∈ zfList A₀ →
      (zfSats A₀ (pR a b) e ↔ R (zfNth a e) (zfNth b e)))
    (hx : x ∈ omega) (hy : y ∈ omega) (he : env ∈ omega) (hz : z ∈ omega)
    {e : ZFSet.{u}} (heL : e ∈ zfList A₀) :
    zfSats A₀ (boolOfOFm (zfExists (zfExists
      (zfAnd (nthFm (shiftVar 2 x) (shiftVar 2 env) (zfNat 1))
        (zfAnd (nthFm (shiftVar 2 y) (shiftVar 2 env) (zfNat 0)) (pR (zfNat 1) (zfNat 0)))))) z)
      e ↔ isBoolOfO (A₀ : ZFClass.{u}) (∃ nx ∈ (A₀ : ZFClass.{u}), ∃ ny ∈ (A₀ : ZFClass.{u}),
        isNth (A₀ : ZFClass.{u}) (zfNth x e) (zfNth env e) nx ∧
        isNth (A₀ : ZFClass.{u}) (zfNth y e) (zfNth env e) ny ∧ R nx ny) (zfNth z e) := by
  refine sats_boolOfOFm_iff
    (by simp (maxDischargeDepth := 32) [hpRm _ _, hx, hy, he]) hz heL ?_
  simp +contextual (maxDischargeDepth := 32) [hpRm _ _, hpRs, hx, hy, he, heL]
private lemma satisfiesABBody_refl_aux {R : ZFSet.{u} → ZFSet.{u} → Prop}
    (f₁ f₂ f₃ f₄ : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isBoolOfO lClass (∃ nx ∈ lClass, ∃ ny ∈ lClass,
        isNth lClass (f₁ x) (f₃ x) nx ∧ isNth lClass (f₂ x) (f₃ x) ny ∧ R nx ny) (f₄ x))
      (fun i x ↦ isBoolOfO (lSet i : ZFClass.{u}) (∃ nx ∈ lSet i, ∃ ny ∈ lSet i,
        isNth (lSet i : ZFClass.{u}) (f₁ x) (f₃ x) nx ∧
        isNth (lSet i : ZFClass.{u}) (f₂ x) (f₃ x) ny ∧ R nx ny) (f₄ x)) :=
  isBoolOfO_reflection (reflects_exists (reflects_exists (reflects_and (isNth_reflection _ _ _)
    (reflects_and (isNth_reflection _ _ _) (reflects_id _))))) f₄
/-- Internalized `satisfies_is_a_fm(A, x, y, z)`. -/
@[irreducible] noncomputable def satisfiesIsAFm (A x y z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfImplies (listFm (shiftVar 1 A) (zfNat 0))
    (lambdaFm (boolOfOFm (zfExists (zfExists
      (zfAnd (nthFm (shiftVar 2 (shiftVar 4 x)) (shiftVar 2 (zfNat 1)) (zfNat 1))
        (zfAnd (nthFm (shiftVar 2 (shiftVar 4 y)) (shiftVar 2 (zfNat 1)) (zfNat 0))
          (zfMember (zfNat 1) (zfNat 0)))))) (zfNat 0)) (zfNat 0) (shiftVar 1 z)))
/-- Formula membership for `satisfiesIsAFm`. -/
theorem satisfiesIsAFm_mem_zfFormula (hA : A ∈ omega) (hx : x ∈ omega) (hy : y ∈ omega)
    (hz : z ∈ omega) : satisfiesIsAFm A x y z ∈ zfFormula := by
  rw [satisfiesIsAFm]
  exact allF (impF (listFm_mem_zfFormula (sM 1 hA) (nM 0))
    (lambdaFm_mem_zfFormula (by simp (maxDischargeDepth := 32) [hx, hy]) (nM 0) (sM 1 hz)))
/-- Satisfaction equivalence for `satisfiesIsAFm`. -/
theorem sats_satisfiesIsAFm_iff (hA : A ∈ omega) (hx : x ∈ omega) (hy : y ∈ omega)
    (hz : z ∈ omega) (henv : env ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (satisfiesIsAFm A x y z) env ↔
      satisfiesIsA (A₀ : ZFClass.{u}) (zfNth A env) (zfNth x env) (zfNth y env) (zfNth z env) := by
  rw [satisfiesIsAFm, satisfiesIsA]
  refine sats_listLambda_iff hA hz (by simp (maxDischargeDepth := 32) [hx, hy]) henv hA₀
    fun a₀ ha₀ a₁ ha₁ a₂ ha₂ lA hlA ↦ ?_
  rw [satisfiesABody, sats_satisfiesABBody_aux (· ∈ ·) (fun _ _ ↦ zfMember_mem_zfFormula)
    (fun ha hb he ↦ sats_member_iff ha hb he) (sM 4 hx) (sM 4 hy) (nM 1) (nM 0)
    (cM ha₀ (cM ha₁ (cM ha₂ (cM hlA henv))))]
  simp only [nth0, nthS, sh4 hx, sh3 hx, sh2 hx, sh1 hx, sh4 hy, sh3 hy, sh2 hy, sh1 hy]
/-- Reflection theorem for `satisfiesIsA`. -/
theorem satisfiesIsA_reflection (f₁ f₂ f₃ f₄ : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ satisfiesIsA lClass (f₁ x) (f₂ x) (f₃ x) (f₄ x))
      (fun i x ↦ satisfiesIsA (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x) (f₄ x)) :=
  reflects_forall (reflects_implies (isList_reflection _ _)
    (isLambda_reflection (isB := fun M q e v ↦ satisfiesABody M (f₂ q.pairFst) (f₃ q.pairFst) e v)
      (fun _ _ _ ↦ satisfiesABBody_refl_aux (R := (· ∈ ·)) _ _ _ _) pairSnd (fun x ↦ f₄ x.pairFst)))
/-- Internalized `satisfies_is_b_fm(A, x, y, z)`. -/
@[irreducible] noncomputable def satisfiesIsBFm (A x y z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfImplies (listFm (shiftVar 1 A) (zfNat 0))
    (lambdaFm (boolOfOFm (zfExists (zfExists
      (zfAnd (nthFm (shiftVar 2 (shiftVar 4 x)) (shiftVar 2 (zfNat 1)) (zfNat 1))
        (zfAnd (nthFm (shiftVar 2 (shiftVar 4 y)) (shiftVar 2 (zfNat 1)) (zfNat 0))
          (zfEqual (zfNat 1) (zfNat 0)))))) (zfNat 0)) (zfNat 0) (shiftVar 1 z)))
/-- Formula membership for `satisfiesIsBFm`. -/
theorem satisfiesIsBFm_mem_zfFormula (hA : A ∈ omega) (hx : x ∈ omega) (hy : y ∈ omega)
    (hz : z ∈ omega) : satisfiesIsBFm A x y z ∈ zfFormula := by
  rw [satisfiesIsBFm]
  exact allF (impF (listFm_mem_zfFormula (sM 1 hA) (nM 0))
    (lambdaFm_mem_zfFormula (by simp (maxDischargeDepth := 32) [hx, hy]) (nM 0) (sM 1 hz)))
/-- Satisfaction equivalence for `satisfiesIsBFm`. -/
theorem sats_satisfiesIsBFm_iff (hA : A ∈ omega) (hx : x ∈ omega) (hy : y ∈ omega)
    (hz : z ∈ omega) (henv : env ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (satisfiesIsBFm A x y z) env ↔
      satisfiesIsB (A₀ : ZFClass.{u}) (zfNth A env) (zfNth x env) (zfNth y env) (zfNth z env) := by
  rw [satisfiesIsBFm, satisfiesIsB]
  refine sats_listLambda_iff hA hz (by simp (maxDischargeDepth := 32) [hx, hy]) henv hA₀
    fun a₀ ha₀ a₁ ha₁ a₂ ha₂ lA hlA ↦ ?_
  rw [satisfiesBBody, sats_satisfiesABBody_aux (· = ·) (fun _ _ ↦ zfEqual_mem_zfFormula)
    (fun ha hb he ↦ sats_equal_iff ha hb he) (sM 4 hx) (sM 4 hy) (nM 1) (nM 0)
    (cM ha₀ (cM ha₁ (cM ha₂ (cM hlA henv))))]
  simp only [nth0, nthS, sh4 hx, sh3 hx, sh2 hx, sh1 hx, sh4 hy, sh3 hy, sh2 hy, sh1 hy]
/-- Reflection theorem for `satisfiesIsB`. -/
theorem satisfiesIsB_reflection (f₁ f₂ f₃ f₄ : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ satisfiesIsB lClass (f₁ x) (f₂ x) (f₃ x) (f₄ x))
      (fun i x ↦ satisfiesIsB (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x) (f₄ x)) :=
  reflects_forall (reflects_implies (isList_reflection _ _)
    (isLambda_reflection (isB := fun M q e v ↦ satisfiesBBody M (f₂ q.pairFst) (f₃ q.pairFst) e v)
      (fun _ _ _ ↦ satisfiesABBody_refl_aux (R := (· = ·)) _ _ _ _) pairSnd (fun x ↦ f₄ x.pairFst)))
/-- Internalized body formula for `satisfiesC`. -/
@[irreducible] noncomputable def satisfiesCBodyFm (h p q env z : ZFSet.{u}) : ZFSet.{u} :=
  boolOfOFm (zfNeg (zfExists (zfExists (zfExists (zfExists
    (zfAnd (depthApplyFm (shiftVar 4 h) (shiftVar 4 p) (zfNat 3))
    (zfAnd (depthApplyFm (shiftVar 4 h) (shiftVar 4 q) (zfNat 2))
    (zfAnd (funApplyFm (zfNat 3) (shiftVar 4 env) (zfNat 1))
    (zfAnd (funApplyFm (zfNat 2) (shiftVar 4 env) (zfNat 0))
    (zfAnd (number1Fm (zfNat 1)) (number1Fm (zfNat 0)))))))))))) z
private lemma satisfiesCBodyFm_mem_zfFormula (hh : h ∈ omega) (hp : p ∈ omega) (hq : q ∈ omega)
    (he : env ∈ omega) (hz : z ∈ omega) : satisfiesCBodyFm h p q env z ∈ zfFormula := by
  rw [satisfiesCBodyFm]
  simp (maxDischargeDepth := 32) [depthApplyFm_mem_zfFormula, hh, hp, hq, he, hz]
private lemma sats_satisfiesCBody_aux (hh : h ∈ omega) (hp : p ∈ omega) (hq : q ∈ omega)
    (he : env ∈ omega) (hz : z ∈ omega) {e : ZFSet.{u}} (heL : e ∈ zfList A₀)
    (hA₀ : A₀.IsTransitive) : zfSats A₀ (satisfiesCBodyFm h p q env z) e ↔
      satisfiesCBody (A₀ : ZFClass.{u}) (zfNth h e) (zfNth p e) (zfNth q e)
        (zfNth env e) (zfNth z e) := by
  rw [satisfiesCBodyFm, satisfiesCBody]
  have h1 := depthApplyFm_mem_zfFormula (sM 4 hh) (sM 4 hp) (nM 3)
  have h2 := depthApplyFm_mem_zfFormula (sM 4 hh) (sM 4 hq) (nM 2)
  have h3 := funApplyFm_mem_zfFormula (nM 3) (sM 4 he) (nM 1)
  have h4 := funApplyFm_mem_zfFormula (nM 2) (sM 4 he) (nM 0)
  have h5 := number1Fm_mem_zfFormula (nM 1); have h6 := number1Fm_mem_zfFormula (nM 0)
  have hB := andF h1 (andF h2 (andF h3 (andF h4 (andF h5 h6))))
  refine sats_boolOfOFm_iff (zfNeg_mem_zfFormula (exF (exF (exF (exF hB))))) hz heL ?_
  rw [sats_neg_iff (exF (exF (exF (exF hB)))) heL]; refine not_congr ?_
  rw [Iff.comm, sats_exists_iff (exF (exF (exF hB))) heL]
  refine exists_congr fun rp ↦ and_congr_right fun hrp ↦ ?_
  rw [sats_exists_iff (exF (exF hB)) (cM hrp heL)]
  refine exists_congr fun rq ↦ and_congr_right fun hrq ↦ ?_
  rw [sats_exists_iff (exF hB) (cM hrq (cM hrp heL))]
  refine exists_congr fun ap ↦ and_congr_right fun hap ↦ ?_
  rw [sats_exists_iff hB (cM hap (cM hrq (cM hrp heL)))]
  refine exists_congr fun aq ↦ and_congr_right fun haq ↦ ?_
  have he4 := cM haq (cM hap (cM hrq (cM hrp heL)))
  rw [sats_and_iff h1 (andF h2 (andF h3 (andF h4 (andF h5 h6)))) he4,
    sats_and_iff h2 (andF h3 (andF h4 (andF h5 h6))) he4,
    sats_and_iff h3 (andF h4 (andF h5 h6)) he4, sats_and_iff h4 (andF h5 h6) he4,
    sats_and_iff h5 h6 he4, sats_depthApplyFm_iff (sM 4 hh) (sM 4 hp) (nM 3) he4 hA₀,
    sats_depthApplyFm_iff (sM 4 hh) (sM 4 hq) (nM 2) he4 hA₀,
    sats_funApplyFm_iff (nM 3) (sM 4 he) (nM 1) he4,
    sats_funApplyFm_iff (nM 2) (sM 4 he) (nM 0) he4,
    sats_number1Fm_iff (nM 1) he4, sats_number1Fm_iff (nM 0) he4]
  simp only [nth0, nthS, sh4 hh, sh3 hh, sh2 hh, sh1 hh, sh4 hp, sh3 hp, sh2 hp,
    sh1 hp, sh4 hq, sh3 hq, sh2 hq, sh1 hq, sh4 he, sh3 he, sh2 he, sh1 he]
private lemma satisfiesCBody_reflection (f₁ f₂ f₃ f₄ f₅ : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ satisfiesCBody lClass (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x))
      (fun i x ↦ satisfiesCBody (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x)) :=
  isBoolOfO_reflection (reflects_not (reflects_exists (reflects_exists (reflects_exists
    (reflects_exists (reflects_and (isDepthApply_reflection _ _ _)
    (reflects_and (isDepthApply_reflection _ _ _) (reflects_and (isFunApply_reflection _ _ _)
    (reflects_and (isFunApply_reflection _ _ _) (reflects_and (isNumber1_reflection _)
      (isNumber1_reflection _))))))))))) f₅
/-- Internalized `satisfies_is_c_fm(A, h, p, q, z)`. -/
@[irreducible] noncomputable def satisfiesIsCFm (A h p q z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfImplies (listFm (shiftVar 1 A) (zfNat 0))
    (lambdaFm (satisfiesCBodyFm (shiftVar 4 h) (shiftVar 4 p) (shiftVar 4 q) (zfNat 1) (zfNat 0))
      (zfNat 0) (shiftVar 1 z)))
/-- Formula membership for `satisfiesIsCFm`. -/
theorem satisfiesIsCFm_mem_zfFormula (hA : A ∈ omega) (hh : h ∈ omega) (hp : p ∈ omega)
    (hq : q ∈ omega) (hz : z ∈ omega) : satisfiesIsCFm A h p q z ∈ zfFormula := by
  rw [satisfiesIsCFm]; exact allF (impF (listFm_mem_zfFormula (sM 1 hA) (nM 0))
    (lambdaFm_mem_zfFormula (satisfiesCBodyFm_mem_zfFormula (sM 4 hh) (sM 4 hp) (sM 4 hq) (nM 1)
      (nM 0)) (nM 0) (sM 1 hz)))
/-- Satisfaction equivalence for `satisfiesIsCFm`. -/
theorem sats_satisfiesIsCFm_iff (hA : A ∈ omega) (hh : h ∈ omega) (hp : p ∈ omega)
    (hq : q ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (satisfiesIsCFm A h p q z) env ↔
      satisfiesIsC (A₀ : ZFClass.{u}) (zfNth A env) (zfNth h env) (zfNth p env)
        (zfNth q env) (zfNth z env) := by
  rw [satisfiesIsCFm, satisfiesIsC]
  refine sats_listLambda_iff hA hz
    (satisfiesCBodyFm_mem_zfFormula (sM 4 hh) (sM 4 hp) (sM 4 hq) (nM 1) (nM 0)) henv hA₀
    fun a₀ ha₀ a₁ ha₁ a₂ ha₂ lA hlA ↦ ?_
  rw [sats_satisfiesCBody_aux (sM 4 hh) (sM 4 hp) (sM 4 hq) (nM 1) (nM 0)
    (cM ha₀ (cM ha₁ (cM ha₂ (cM hlA henv)))) hA₀]
  simp only [nth0, nthS, sh4 hh, sh3 hh, sh2 hh, sh1 hh, sh4 hp, sh3 hp, sh2 hp, sh1 hp,
    sh4 hq, sh3 hq, sh2 hq, sh1 hq]
/-- Reflection theorem for `satisfiesIsC`. -/
theorem satisfiesIsC_reflection (f₁ f₂ f₃ f₄ f₅ : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ satisfiesIsC lClass (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x))
      (fun i x ↦ satisfiesIsC (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x)) :=
  reflects_forall (reflects_implies (isList_reflection _ _)
    (isLambda_reflection (isB := fun M q e v ↦
        satisfiesCBody M (f₂ q.pairFst) (f₃ q.pairFst) (f₄ q.pairFst) e v)
      (fun _ _ _ ↦ satisfiesCBody_reflection _ _ _ _ _) pairSnd (fun x ↦ f₅ x.pairFst)))
/-- Internalized body formula for `satisfiesD`. -/
@[irreducible] noncomputable def satisfiesDBodyFm (A h p env z : ZFSet.{u}) : ZFSet.{u} :=
  boolOfOFm (zfForall (zfImplies (zfMember (zfNat 0) (shiftVar 1 A))
    (zfExists (zfExists (zfExists
      (zfAnd (depthApplyFm (shiftVar 4 h) (shiftVar 4 p) (zfNat 2))
      (zfAnd (consFm (zfNat 3) (shiftVar 4 env) (zfNat 1))
      (zfAnd (funApplyFm (zfNat 2) (zfNat 1) (zfNat 0)) (number1Fm (zfNat 0)))))))))) z
private lemma satisfiesDBodyFm_mem_zfFormula (hA : A ∈ omega) (hh : h ∈ omega) (hp : p ∈ omega)
    (he : env ∈ omega) (hz : z ∈ omega) : satisfiesDBodyFm A h p env z ∈ zfFormula := by
  rw [satisfiesDBodyFm]
  simp (maxDischargeDepth := 32) [depthApplyFm_mem_zfFormula, hA, hh, hp, he, hz]
private lemma sats_satisfiesDBody_aux (hA : A ∈ omega) (hh : h ∈ omega) (hp : p ∈ omega)
    (he : env ∈ omega) (hz : z ∈ omega) {e : ZFSet.{u}} (heL : e ∈ zfList A₀)
    (hA₀ : A₀.IsTransitive) : zfSats A₀ (satisfiesDBodyFm A h p env z) e ↔
      satisfiesDBody (A₀ : ZFClass.{u}) (zfNth A e) (zfNth h e) (zfNth p e)
        (zfNth env e) (zfNth z e) := by
  rw [satisfiesDBodyFm, satisfiesDBody]
  refine sats_boolOfOFm_iff
    (by simp (maxDischargeDepth := 32) [depthApplyFm_mem_zfFormula, hA, hh, hp, he]) hz heL ?_
  simp +contextual (maxDischargeDepth := 32)
    [depthApplyFm_mem_zfFormula, sats_depthApplyFm_iff, hA, hh, hp, he, heL, hA₀]
private lemma satisfiesDBody_reflection (f₁ f₂ f₃ f₄ f₅ : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ satisfiesDBody lClass (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x))
      (fun i x ↦ satisfiesDBody (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x)) :=
  isBoolOfO_reflection (refl_all_mem (reflects_exists (reflects_exists (reflects_exists
    (reflects_and (isDepthApply_reflection _ _ _) (reflects_and (isCons_reflection _ _ _)
    (reflects_and (isFunApply_reflection _ _ _) (isNumber1_reflection _)))))))) f₅
/-- Internalized `satisfies_is_d_fm(A, h, p, z)`. -/
@[irreducible] noncomputable def satisfiesIsDFm (A h p z : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfImplies (listFm (shiftVar 1 A) (zfNat 0))
    (lambdaFm (satisfiesDBodyFm (shiftVar 4 A) (shiftVar 4 h) (shiftVar 4 p) (zfNat 1) (zfNat 0))
      (zfNat 0) (shiftVar 1 z)))
/-- Formula membership for `satisfiesIsDFm`. -/
theorem satisfiesIsDFm_mem_zfFormula (hA : A ∈ omega) (hh : h ∈ omega) (hp : p ∈ omega)
    (hz : z ∈ omega) : satisfiesIsDFm A h p z ∈ zfFormula := by
  rw [satisfiesIsDFm]; exact allF (impF (listFm_mem_zfFormula (sM 1 hA) (nM 0))
    (lambdaFm_mem_zfFormula (satisfiesDBodyFm_mem_zfFormula (sM 4 hA) (sM 4 hh) (sM 4 hp) (nM 1)
      (nM 0)) (nM 0) (sM 1 hz)))
/-- Satisfaction equivalence for `satisfiesIsDFm`. -/
theorem sats_satisfiesIsDFm_iff (hA : A ∈ omega) (hh : h ∈ omega) (hp : p ∈ omega)
    (hz : z ∈ omega) (henv : env ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (satisfiesIsDFm A h p z) env ↔
      satisfiesIsD (A₀ : ZFClass.{u}) (zfNth A env) (zfNth h env) (zfNth p env) (zfNth z env) := by
  rw [satisfiesIsDFm, satisfiesIsD]
  refine sats_listLambda_iff hA hz
    (satisfiesDBodyFm_mem_zfFormula (sM 4 hA) (sM 4 hh) (sM 4 hp) (nM 1) (nM 0)) henv hA₀
    fun a₀ ha₀ a₁ ha₁ a₂ ha₂ lA hlA ↦ ?_
  rw [sats_satisfiesDBody_aux (sM 4 hA) (sM 4 hh) (sM 4 hp) (nM 1) (nM 0)
    (cM ha₀ (cM ha₁ (cM ha₂ (cM hlA henv)))) hA₀]
  simp only [nth0, nthS, sh4 hA, sh3 hA, sh2 hA, sh1 hA, sh4 hh, sh3 hh, sh2 hh, sh1 hh,
    sh4 hp, sh3 hp, sh2 hp, sh1 hp]
/-- Reflection theorem for `satisfiesIsD`. -/
theorem satisfiesIsD_reflection (f₁ f₂ f₃ f₄ : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ satisfiesIsD lClass (f₁ x) (f₂ x) (f₃ x) (f₄ x))
      (fun i x ↦ satisfiesIsD (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x) (f₄ x)) :=
  reflects_forall (reflects_implies (isList_reflection _ _)
    (isLambda_reflection (isB := fun M q e v ↦
        satisfiesDBody M (f₁ q.pairFst) (f₂ q.pairFst) (f₃ q.pairFst) e v)
      (fun _ _ _ ↦ satisfiesDBody_reflection _ _ _ _ _) pairSnd (fun x ↦ f₄ x.pairFst)))
private lemma sats_satisfiesCase_iff {A₀ e A' h' : ZFSet.{u}} (he : e ∈ zfList A₀)
    (hA₀ : A₀.IsTransitive) {kA kh : ℕ → ZFSet.{u}}
    (hkAm : ∀ k, kA k ∈ omega) (hkhm : ∀ k, kh k ∈ omega)
    (hkA : ∀ k (xs : List ZFSet.{u}), xs.length = k →
      zfNth (kA k) (zfAppend (toZFList xs) e) = A')
    (hkh : ∀ k (xs : List ZFSet.{u}), xs.length = k →
      zfNth (kh k) (zfAppend (toZFList xs) e) = h') :
    zfSats A₀ (formulaCaseFm
      (fun k x y w ↦ satisfiesIsAFm (kA k) x y w) (fun k x y w ↦ satisfiesIsBFm (kA k) x y w)
      (fun k p q w ↦ satisfiesIsCFm (kA k) (kh k) p q w)
      (fun k p w ↦ satisfiesIsDFm (kA k) (kh k) p w) (zfNat 1) (zfNat 0)) e ↔
      isFormulaCase (A₀ : ZFClass.{u}) (satisfiesIsA (A₀ : ZFClass.{u}) A')
        (satisfiesIsB (A₀ : ZFClass.{u}) A') (satisfiesIsC (A₀ : ZFClass.{u}) A' h')
        (satisfiesIsD (A₀ : ZFClass.{u}) A' h') (zfNth (zfNat 1) e) (zfNth (zfNat 0) e) :=
  sats_formulaCaseFm_iff
    ⟨fun k _ _ _ hx hy hw ↦ satisfiesIsAFm_mem_zfFormula (hkAm k) hx hy hw,
      fun k xs _ _ _ hxs hxsm hx hy hw ↦ by
        rw [sats_satisfiesIsAFm_iff (hkAm k) hx hy hw
          (zfAppend_mem_zfList (toZFList_mem_zfList hxsm) he) hA₀, hkA k xs hxs]⟩
    ⟨fun k _ _ _ hx hy hw ↦ satisfiesIsBFm_mem_zfFormula (hkAm k) hx hy hw,
      fun k xs _ _ _ hxs hxsm hx hy hw ↦ by
        rw [sats_satisfiesIsBFm_iff (hkAm k) hx hy hw
          (zfAppend_mem_zfList (toZFList_mem_zfList hxsm) he) hA₀, hkA k xs hxs]⟩
    ⟨fun k _ _ _ hp hq hw ↦ satisfiesIsCFm_mem_zfFormula (hkAm k) (hkhm k) hp hq hw,
      fun k xs _ _ _ hxs hxsm hp hq hw ↦ by
        rw [sats_satisfiesIsCFm_iff (hkAm k) (hkhm k) hp hq hw
          (zfAppend_mem_zfList (toZFList_mem_zfList hxsm) he) hA₀, hkA k xs hxs, hkh k xs hxs]⟩
    ⟨fun k _ _ hp hw ↦ satisfiesIsDFm_mem_zfFormula (hkAm k) (hkhm k) hp hw,
      fun k xs _ _ hxs hxsm hp hw ↦ by
        rw [sats_satisfiesIsDFm_iff (hkAm k) (hkhm k) hp hw
          (zfAppend_mem_zfList (toZFList_mem_zfList hxsm) he) hA₀, hkA k xs hxs, hkh k xs hxs]⟩
    (nM 1) (nM 0) he
/-- Internalized `satisfies_MH_fm(A, u, f, zz)`. -/
@[irreducible] noncomputable def satisfiesMHFm (A _u f zz : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfImplies (formulaFm (zfNat 0))
    (lambdaFm (formulaCaseFm
      (fun k x y w ↦ satisfiesIsAFm (shiftVar (k + 4) A) x y w)
      (fun k x y w ↦ satisfiesIsBFm (shiftVar (k + 4) A) x y w)
      (fun k p q w ↦ satisfiesIsCFm (shiftVar (k + 4) A) (shiftVar (k + 4) f) p q w)
      (fun k p w ↦ satisfiesIsDFm (shiftVar (k + 4) A) (shiftVar (k + 4) f) p w)
      (zfNat 1) (zfNat 0)) (zfNat 0) (shiftVar 1 zz)))
/-- Formula membership for `satisfiesMHFm`. -/
theorem satisfiesMHFm_mem_zfFormula (hA : A ∈ omega) (hf : h ∈ omega) (hzz : zz ∈ omega) :
    satisfiesMHFm A u' h zz ∈ zfFormula := by
  rw [satisfiesMHFm]
  exact allF (impF (formulaFm_mem_zfFormula (nM 0))
    (lambdaFm_mem_zfFormula (formulaCaseFm_mem_zfFormula
      (fun k _ _ _ hx hy hw ↦ satisfiesIsAFm_mem_zfFormula (sM (k + 4) hA) hx hy hw)
      (fun k _ _ _ hx hy hw ↦ satisfiesIsBFm_mem_zfFormula (sM (k + 4) hA) hx hy hw)
      (fun k _ _ _ hp hq hw ↦ satisfiesIsCFm_mem_zfFormula (sM (k + 4) hA) (sM (k + 4) hf) hp hq hw)
      (fun k _ _ hp hw ↦ satisfiesIsDFm_mem_zfFormula (sM (k + 4) hA) (sM (k + 4) hf) hp hw)
      (nM 1) (nM 0)) (nM 0) (sM 1 hzz)))
/-- Satisfaction equivalence for `satisfiesMHFm`. -/
theorem sats_satisfiesMHFm_iff (hA : A ∈ omega) (hf : h ∈ omega) (hzz : zz ∈ omega)
    (henv : env ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (satisfiesMHFm A u' h zz) env ↔
      satisfiesMH (A₀ : ZFClass.{u}) (zfNth A env) (zfNth u' env) (zfNth h env) (zfNth zz env) := by
  rw [satisfiesMHFm, satisfiesMH_iff']
  have hF := formulaFm_mem_zfFormula (nM 0)
  have hCase := formulaCaseFm_mem_zfFormula
    (fun k _ _ _ hx hy hw ↦ satisfiesIsAFm_mem_zfFormula (sM (k + 4) hA) hx hy hw)
    (fun k _ _ _ hx hy hw ↦ satisfiesIsBFm_mem_zfFormula (sM (k + 4) hA) hx hy hw)
    (fun k _ _ _ hp hq hw ↦ satisfiesIsCFm_mem_zfFormula (sM (k + 4) hA) (sM (k + 4) hf) hp hq hw)
    (fun k _ _ hp hw ↦ satisfiesIsDFm_mem_zfFormula (sM (k + 4) hA) (sM (k + 4) hf) hp hw)
    (nM 1) (nM 0)
  have hLam := lambdaFm_mem_zfFormula hCase (nM 0) (sM 1 hzz)
  rw [Iff.comm, sats_forall_iff (impF hF hLam) henv]
  refine forall₂_congr fun fml hfml ↦ ?_; have he1 := cM hfml henv
  rw [sats_implies_iff hF hLam he1, sats_formulaFm_iff (nM 0) he1 hA₀, nth0]
  refine imp_congr_right fun _ ↦ ?_
  rw [sats_lambdaFm_iff (isB := isFormulaCase (A₀ : ZFClass.{u})
      (satisfiesIsA (A₀ : ZFClass.{u}) (zfNth A env))
      (satisfiesIsB (A₀ : ZFClass.{u}) (zfNth A env))
      (satisfiesIsC (A₀ : ZFClass.{u}) (zfNth A env) (zfNth h env))
      (satisfiesIsD (A₀ : ZFClass.{u}) (zfNth A env) (zfNth h env)))
    hCase (nM 0) (sM 1 hzz) he1 (fun a₀ ha₀ a₁ ha₁ a₂ ha₂ ↦ ?_), nth0, sh1 hzz]
  have he4 := cM ha₀ (cM ha₁ (cM ha₂ he1))
  have hSh : ∀ {v : ZFSet.{u}} (hv : v ∈ omega) (k : ℕ) (xs : List ZFSet.{u}),
      xs.length = k → zfNth (shiftVar (k + 4) v)
        (zfAppend (toZFList xs) (zfCons a₀ (zfCons a₁ (zfCons a₂ (zfCons fml env))))) =
        zfNth v env := by
    intro v hv k xs hxs; rw [← shiftVar_add k 4, zfNth_shiftVar_append hxs (sM 4 hv)]
    simp only [sh4 hv, sh3 hv, sh2 hv, sh1 hv]
  rw [sats_satisfiesCase_iff he4 hA₀ (fun k ↦ sM (k + 4) hA) (fun k ↦ sM (k + 4) hf)
    (hSh hA) (hSh hf)]
  simp only [nth0, nthS]
/-- Reflection theorem for `satisfiesMH`. -/
theorem satisfiesMH_reflection (f₁ f₂ f₃ f₄ : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ satisfiesMH lClass (f₁ x) (f₂ x) (f₃ x) (f₄ x))
      (fun i x ↦ satisfiesMH (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x) (f₄ x)) := by
  simp only [satisfiesMH_iff']
  exact reflects_forall (reflects_implies (isFormula_reflection _)
    (isLambda_reflection (isB := fun M q p c ↦ isFormulaCase M
        (satisfiesIsA M (f₁ q.pairFst)) (satisfiesIsB M (f₁ q.pairFst))
        (satisfiesIsC M (f₁ q.pairFst) (f₃ q.pairFst))
        (satisfiesIsD M (f₁ q.pairFst) (f₃ q.pairFst)) p c)
      (fun q p c ↦ isFormulaCase_reflection
        (isA := fun q' M ↦ satisfiesIsA M (f₁ q'.pairFst))
        (isB := fun q' M ↦ satisfiesIsB M (f₁ q'.pairFst))
        (isC := fun q' M ↦ satisfiesIsC M (f₁ q'.pairFst) (f₃ q'.pairFst))
        (isD := fun q' M ↦ satisfiesIsD M (f₁ q'.pairFst) (f₃ q'.pairFst))
        (fun _ _ _ _ ↦ satisfiesIsA_reflection _ _ _ _)
        (fun _ _ _ _ ↦ satisfiesIsB_reflection _ _ _ _)
        (fun _ _ _ _ ↦ satisfiesIsC_reflection _ _ _ _ _)
        (fun _ _ _ ↦ satisfiesIsD_reflection _ _ _ _) q p c)
      pairSnd (fun x ↦ f₄ x.pairFst)))
private lemma satisfiesABRep_lClass_aux {A x y : ZFSet.{u}} (hA : A ∈ lClass)
    (hx : x ∈ ZFSet.omega) (hy : y ∈ ZFSet.omega) {R : ZFSet.{u} → ZFSet.{u} → Prop}
    {pR : ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hpRm : ∀ a b, a ∈ omega → b ∈ omega → pR a b ∈ zfFormula)
    (hpRs : ∀ {A₀ e a b}, a ∈ omega → b ∈ omega → e ∈ zfList A₀ →
      (zfSats A₀ (pR a b) e ↔ R (zfNth a e) (zfNth b e))) :
    StrongReplacementAx lClass (fun env z ↦ ∃ bo ∈ lClass, ∃ nx ∈ lClass, ∃ ny ∈ lClass,
      env ∈ zfList A ∧ isNth lClass x env nx ∧ isNth lClass y env ny ∧
      isBoolOfO lClass (R nx ny) bo ∧ isPair lClass env bo z) := by
  have hxL := transM (instIsMTrivialLClass.omegaMem) hx
  have hyL := transM (instIsMTrivialLClass.omegaMem) hy
  have h1 := memListFm_mem_zfFormula (nM 6) (nM 3); have h2 := nthFm_mem_zfFormula (nM 7) (nM 3)
    (nM 1); have h3 := nthFm_mem_zfFormula (nM 8) (nM 3) (nM 0)
  have h4 := boolOfOFm_mem_zfFormula (hpRm (zfNat 1) (zfNat 0) (nM 1) (nM 0)) (nM 2)
  have h5 := pairFm_mem_zfFormula (nM 3) (nM 2) (nM 4)
  refine strongReplacement_of_reflects_sats
    (Q := fun i env z ↦ ∃ bo ∈ lSet i, ∃ nx ∈ lSet i, ∃ ny ∈ lSet i,
      memList (lSet i : ZFClass.{u}) A env ∧ isNth (lSet i : ZFClass.{u}) x env nx ∧
      isNth (lSet i : ZFClass.{u}) y env ny ∧ isBoolOfO (lSet i : ZFClass.{u}) (R nx ny) bo ∧
      isPair (lSet i : ZFClass.{u}) env bo z)
    (fun B _ ↦ reflects_congr (fun b ↦ exists_congr fun env ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ exists_congr fun bo ↦ and_congr_right fun _ ↦
        exists_congr fun nx ↦ and_congr_right fun _ ↦ exists_congr fun ny ↦
        and_congr_right fun _ ↦ and_congr_left fun _ ↦ (memList_abs hA).symm)
      (refl_ex_mem (reflects_exists (reflects_exists (reflects_exists
        (reflects_and (memList_reflection _ _) (reflects_and (isNth_reflection _ _ _)
        (reflects_and (isNth_reflection _ _ _) (reflects_and
        (isBoolOfO_reflection (reflects_id _) _) (isPair_reflection _ _ _))))))))))
    [A, x, y] (by simp [hA, hxL, hyL]) (zfExists (zfExists (zfExists
      (zfAnd (memListFm (zfNat 6) (zfNat 3)) (zfAnd (nthFm (zfNat 7) (zfNat 3) (zfNat 1))
      (zfAnd (nthFm (zfNat 8) (zfNat 3) (zfNat 0))
      (zfAnd (boolOfOFm (pR (zfNat 1) (zfNat 0)) (zfNat 2))
        (pairFm (zfNat 3) (zfNat 2) (zfNat 4)))))))))
    (exF (exF (exF (andF h1 (andF h2 (andF h3 (andF h4 h5)))))))
    fun j _ B hBj hps b hb env henv ↦ ?_
  have he3 := cM henv (cM hb (cM hBj (toZFList_mem_zfList hps)))
  rw [Iff.comm, sats_exists_iff (exF (exF (andF h1 (andF h2 (andF h3 (andF h4 h5)))))) he3]
  refine exists_congr fun bo ↦ and_congr_right fun hbo ↦ ?_
  rw [sats_exists_iff (exF (andF h1 (andF h2 (andF h3 (andF h4 h5))))) (cM hbo he3)]
  refine exists_congr fun nx ↦ and_congr_right fun hnx ↦ ?_
  rw [sats_exists_iff (andF h1 (andF h2 (andF h3 (andF h4 h5)))) (cM hnx (cM hbo he3))]
  refine exists_congr fun ny ↦ and_congr_right fun hny ↦ ?_
  have he6 := cM hny (cM hnx (cM hbo he3))
  rw [sats_and_iff h1 (andF h2 (andF h3 (andF h4 h5))) he6,
    sats_and_iff h2 (andF h3 (andF h4 h5)) he6, sats_and_iff h3 (andF h4 h5) he6,
    sats_and_iff h4 h5 he6, sats_memListFm_iff (nM 6) (nM 3) he6 (isTransitive_lSet j),
    sats_nthFm_iff (nM 7) (nM 3) (nM 1) he6, sats_nthFm_iff (nM 8) (nM 3) (nM 0) he6,
    sats_boolOfOFm_iff (hpRm _ _ (nM 1) (nM 0)) (nM 2) he6 (hpRs (nM 1) (nM 0) he6),
    sats_pairFm_iff (nM 3) (nM 2) (nM 4) he6]
  simp only [nth0, nthS, toZFList_cons]
/-- First replacement instance in `L`: `Member` case. -/
theorem satisfiesARep_lClass {A x y : ZFSet.{u}} (hA : A ∈ lClass) (hx : x ∈ ZFSet.omega)
    (hy : y ∈ ZFSet.omega) :
    StrongReplacementAx lClass (fun env z ↦ ∃ bo ∈ lClass, ∃ nx ∈ lClass, ∃ ny ∈ lClass,
      env ∈ zfList A ∧ isNth lClass x env nx ∧ isNth lClass y env ny ∧
      isBoolOfO lClass (nx ∈ ny) bo ∧ isPair lClass env bo z) :=
  satisfiesABRep_lClass_aux hA hx hy (fun _ _ ↦ zfMember_mem_zfFormula)
    (fun ha hb he ↦ sats_member_iff ha hb he)
/-- Second replacement instance in `L`: `Equal` case. -/
theorem satisfiesBRep_lClass {A x y : ZFSet.{u}} (hA : A ∈ lClass) (hx : x ∈ ZFSet.omega)
    (hy : y ∈ ZFSet.omega) :
    StrongReplacementAx lClass (fun env z ↦ ∃ bo ∈ lClass, ∃ nx ∈ lClass, ∃ ny ∈ lClass,
      env ∈ zfList A ∧ isNth lClass x env nx ∧ isNth lClass y env ny ∧
      isBoolOfO lClass (nx = ny) bo ∧ isPair lClass env bo z) :=
  satisfiesABRep_lClass_aux hA hx hy (fun _ _ ↦ zfEqual_mem_zfFormula)
    (fun ha hb he ↦ sats_equal_iff ha hb he)
private lemma satisfiesCDRep_lClass_aux {A : ZFSet.{u}} (hA : A ∈ lClass)
    {body : ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → Prop} (pBody : ZFSet.{u})
    {ps : List ZFSet.{u}} (hpsL : ∀ w ∈ ps, w ∈ lClass) (hpBm : pBody ∈ zfFormula)
    (hrefl : ∀ f₁ f₂ : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ body lClass (f₁ x) (f₂ x))
        (fun i x ↦ body (lSet i : ZFClass.{u}) (f₁ x) (f₂ x)))
    (hsats : ∀ {j B b env bo : ZFSet.{u}},
      zfCons bo (zfCons env (zfCons b (zfCons B (toZFList (A :: ps))))) ∈ zfList (lSet j) →
      (zfSats (lSet j) pBody (zfCons bo (zfCons env (zfCons b (zfCons B (toZFList (A :: ps)))))) ↔
        body (lSet j : ZFClass.{u}) env bo)) :
    StrongReplacementAx lClass (fun env z ↦ ∃ bo ∈ lClass,
      env ∈ zfList A ∧ body lClass env bo ∧ isPair lClass env bo z) := by
  have h1 := memListFm_mem_zfFormula (nM 4) (nM 1)
  have h3 := pairFm_mem_zfFormula (nM 1) (nM 0) (nM 2)
  refine strongReplacement_of_reflects_sats
    (Q := fun i env z ↦ ∃ bo ∈ lSet i, memList (lSet i : ZFClass.{u}) A env ∧
      body (lSet i : ZFClass.{u}) env bo ∧ isPair (lSet i : ZFClass.{u}) env bo z)
    (fun B _ ↦ reflects_congr (fun b ↦ exists_congr fun env ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ exists_congr fun bo ↦ and_congr_right fun _ ↦
        and_congr_left fun _ ↦ (memList_abs hA).symm)
      (refl_ex_mem (reflects_exists (reflects_and (memList_reflection _ _)
        (reflects_and (hrefl _ _) (isPair_reflection _ _ _))))))
    (A :: ps) (fun w hw ↦ (List.mem_cons.mp hw).elim (· ▸ hA) (hpsL w))
    (zfExists (zfAnd (memListFm (zfNat 4) (zfNat 1)) (zfAnd pBody (pairFm (zfNat 1) (zfNat 0)
      (zfNat 2))))) (exF (andF h1 (andF hpBm h3))) fun j _ B hBj hps b hb env henv ↦ ?_
  have he3 := cM henv (cM hb (cM hBj (toZFList_mem_zfList hps)))
  rw [Iff.comm, sats_exists_iff (andF h1 (andF hpBm h3)) he3]
  refine exists_congr fun bo ↦ and_congr_right fun hbo ↦ ?_; have he4 := cM hbo he3
  rw [sats_and_iff h1 (andF hpBm h3) he4, sats_and_iff hpBm h3 he4,
    sats_memListFm_iff (nM 4) (nM 1) he4 (isTransitive_lSet j), hsats he4,
    sats_pairFm_iff (nM 1) (nM 0) (nM 2) he4]
  simp only [nth0, nthS, toZFList_cons]
/-- Third replacement instance in `L`: `Nand` case. -/
theorem satisfiesCRep_lClass {A h p q : ZFSet.{u}} (hA : A ∈ lClass) (hh : h ∈ lClass)
    (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) :
    StrongReplacementAx lClass (fun env z ↦ ∃ bo ∈ lClass,
      env ∈ zfList A ∧ satisfiesCBody lClass h p q env bo ∧ isPair lClass env bo z) := by
  have hpL : p ∈ lClass := zfFormula_mem_of_mem hp; have hqL : q ∈ lClass := zfFormula_mem_of_mem hq
  refine satisfiesCDRep_lClass_aux hA (body := fun M ↦ satisfiesCBody M h p q)
    (satisfiesCBodyFm (zfNat 5) (zfNat 6) (zfNat 7) (zfNat 1) (zfNat 0))
    (ps := [h, p, q]) (by simp [hh, hpL, hqL])
    (satisfiesCBodyFm_mem_zfFormula (nM 5) (nM 6) (nM 7) (nM 1) (nM 0))
    (fun _ _ ↦ satisfiesCBody_reflection _ _ _ _ _) fun {j _ _ _ _} he4 ↦ ?_
  rw [sats_satisfiesCBody_aux (nM 5) (nM 6) (nM 7) (nM 1) (nM 0) he4 (isTransitive_lSet j)]
  simp only [nth0, nthS, toZFList_cons]
/-- Fourth replacement instance in `L`: `Forall` case. -/
theorem satisfiesDRep_lClass {A h p : ZFSet.{u}} (hA : A ∈ lClass) (hh : h ∈ lClass)
    (hp : p ∈ zfFormula) :
    StrongReplacementAx lClass (fun env z ↦ ∃ bo ∈ lClass,
      env ∈ zfList A ∧ satisfiesDBody lClass A h p env bo ∧ isPair lClass env bo z) := by
  have hpL : p ∈ lClass := zfFormula_mem_of_mem hp
  refine satisfiesCDRep_lClass_aux hA (body := fun M ↦ satisfiesDBody M A h p)
    (satisfiesDBodyFm (zfNat 4) (zfNat 5) (zfNat 6) (zfNat 1) (zfNat 0))
    (ps := [h, p]) (by simp [hh, hpL])
    (satisfiesDBodyFm_mem_zfFormula (nM 4) (nM 5) (nM 6) (nM 1) (nM 0))
    (fun _ _ ↦ satisfiesDBody_reflection _ _ _ _ _) fun {j _ _ _ _} he4 ↦ ?_
  rw [sats_satisfiesDBody_aux (nM 4) (nM 5) (nM 6) (nM 1) (nM 0) he4 (isTransitive_lSet j)]
  simp only [nth0, nthS, toZFList_cons]
/-- Fifth replacement instance in `L`: transfinite recursion for `satisfiesMH`. -/
theorem satisfiesTransrecRep_lClass {A n : ZFSet.{u}} (hA : A ∈ lClass) (hn : n ∈ ZFSet.omega) :
    transrecReplacement lClass (satisfiesMH lClass A) n := by
  have hnL : n ∈ lClass := transM (instIsMTrivialLClass.omegaMem) hn
  refine transrecReplacement_lClass (MH := fun M ↦ satisfiesMH M A)
    (fun f₁ f₂ f₃ ↦ satisfiesMH_reflection (fun _ ↦ A) f₁ f₂ f₃) hnL [A] (by simp [hA])
    (pMH := fun k u f zz ↦ satisfiesMHFm (zfNat k) u f zz)
    fun j _ hm ↦ ⟨fun k _ _ _ _ hf hzz ↦ satisfiesMHFm_mem_zfFormula (nM k) hf hzz,
      fun k xs u f zz hxs hxsm _ hf hzz ↦ ?_⟩
  have he := zfAppend_mem_zfList (toZFList_mem_zfList hxsm) (toZFList_mem_zfList hm)
  rw [sats_satisfiesMHFm_iff (nM k) hf hzz he (isTransitive_lSet j), ← shiftVar_zfNat_zero k,
    zfNth_shiftVar_append hxs (nM 0) (toZFList [A]), toZFList_cons, nth0]
/-- Sixth replacement instance in `L`: outer λ-abstraction over `zfFormula`. -/
theorem satisfiesLambdaRep_lClass {A g : ZFSet.{u}} (hA : A ∈ lClass) (hg : g ∈ lClass) :
    StrongReplacementAx lClass (fun x y ↦ memFormula lClass x ∧ ∃ c ∈ lClass,
      isFormulaCase lClass (satisfiesIsA lClass A) (satisfiesIsB lClass A)
        (satisfiesIsC lClass A g) (satisfiesIsD lClass A g) x c ∧ isPair lClass x c y) := by
  let pCase := formulaCaseFm
    (fun k x y w ↦ satisfiesIsAFm (zfNat (k + 4)) x y w)
    (fun k x y w ↦ satisfiesIsBFm (zfNat (k + 4)) x y w)
    (fun k p q w ↦ satisfiesIsCFm (zfNat (k + 4)) (zfNat (k + 5)) p q w)
    (fun k p w ↦ satisfiesIsDFm (zfNat (k + 4)) (zfNat (k + 5)) p w) (zfNat 1) (zfNat 0)
  have h1 := memFormulaFm_mem_zfFormula (nM 0)
  have hCase : pCase ∈ zfFormula := formulaCaseFm_mem_zfFormula
    (fun k _ _ _ hx hy hw ↦ satisfiesIsAFm_mem_zfFormula (nM (k + 4)) hx hy hw)
    (fun k _ _ _ hx hy hw ↦ satisfiesIsBFm_mem_zfFormula (nM (k + 4)) hx hy hw)
    (fun k _ _ _ hp hq hw ↦ satisfiesIsCFm_mem_zfFormula (nM (k + 4)) (nM (k + 5)) hp hq hw)
    (fun k _ _ hp hw ↦ satisfiesIsDFm_mem_zfFormula (nM (k + 4)) (nM (k + 5)) hp hw) (nM 1) (nM 0)
  have hP := pairFm_mem_zfFormula (nM 1) (nM 0) (nM 2)
  refine strongReplacement_of_reflects_sats
    (Q := fun i x y ↦ memFormula (lSet i : ZFClass.{u}) x ∧ ∃ c ∈ lSet i,
      isFormulaCase (lSet i : ZFClass.{u}) (satisfiesIsA (lSet i : ZFClass.{u}) A)
        (satisfiesIsB (lSet i : ZFClass.{u}) A) (satisfiesIsC (lSet i : ZFClass.{u}) A g)
        (satisfiesIsD (lSet i : ZFClass.{u}) A g) x c ∧ isPair (lSet i : ZFClass.{u}) x c y)
    (fun B _ ↦ refl_ex_mem (reflects_and (memFormula_reflection _) (reflects_exists
      (reflects_and (isFormulaCase_reflection
        (isA := fun _ M ↦ satisfiesIsA M A) (isB := fun _ M ↦ satisfiesIsB M A)
        (isC := fun _ M ↦ satisfiesIsC M A g) (isD := fun _ M ↦ satisfiesIsD M A g)
        (fun _ _ _ _ ↦ satisfiesIsA_reflection _ _ _ _)
        (fun _ _ _ _ ↦ satisfiesIsB_reflection _ _ _ _)
        (fun _ _ _ _ ↦ satisfiesIsC_reflection _ _ _ _ _)
        (fun _ _ _ ↦ satisfiesIsD_reflection _ _ _ _) id _ _) (isPair_reflection _ _ _)))))
    [A, g] (by simp [hA, hg]) (zfAnd (memFormulaFm (zfNat 0))
      (zfExists (zfAnd pCase (pairFm (zfNat 1) (zfNat 0) (zfNat 2)))))
    (andF h1 (exF (andF hCase hP))) fun j _ B hBj hps b hb x hx ↦ ?_
  have he3 := cM hx (cM hb (cM hBj (toZFList_mem_zfList hps)))
  rw [sats_and_iff h1 (exF (andF hCase hP)) he3,
    sats_memFormulaFm_iff (nM 0) he3 (isTransitive_lSet j), nth0]
  refine and_congr_right fun _ ↦ ?_; rw [Iff.comm, sats_exists_iff (andF hCase hP) he3]
  refine exists_congr fun c ↦ and_congr_right fun hc ↦ ?_; have he4 := cM hc he3
  rw [sats_and_iff hCase hP he4, sats_satisfiesCase_iff (A' := A) (h' := g) he4
      (isTransitive_lSet j) (fun k ↦ nM (k + 4)) (fun k ↦ nM (k + 5))
      (fun k xs hxs ↦ by
        rw [← shiftVar_zfNat k 4, zfNth_shiftVar_append hxs (nM 4)]
        simp only [nth0, nthS, toZFList_cons])
      (fun k xs hxs ↦ by
        rw [← shiftVar_zfNat k 5, zfNth_shiftVar_append hxs (nM 5)]
        simp only [nth0, nthS, toZFList_cons]),
    sats_pairFm_iff (nM 1) (nM 0) (nM 2) he4]
  simp only [nth0, nthS]
/-- Gödel's constructible universe `lClass` satisfies `IsMSatisfies`. -/
instance instIsMSatisfiesLClass : IsMSatisfies (lClass.{u}) where
  satisfiesARep _ hA _ hx _ hy := satisfiesARep_lClass hA hx hy
  satisfiesBRep _ hA _ hx _ hy := satisfiesBRep_lClass hA hx hy
  satisfiesCRep _ hA _ hh _ hp _ hq := satisfiesCRep_lClass hA hh hp hq
  satisfiesDRep _ hA _ hh _ hp := satisfiesDRep_lClass hA hh hp
  satisfiesTransrecRep _ hA _ hn := satisfiesTransrecRep_lClass hA hn
  satisfiesLambdaRep _ hA _ hg := satisfiesLambdaRep_lClass hA hg
/-- Absoluteness of `satisfies` inside Gödel's constructible universe `L`. -/
theorem satisfies_abs_lClass {A p z : ZFSet.{u}} (hA : A ∈ lClass) (hz : z ∈ lClass)
    (hp : p ∈ zfFormula) : isSatisfies lClass A p z ↔ z = zfSatisfies A p :=
  satisfies_abs hA hz hp
/-- Internalized satisfaction formula `satisfies_fm(A, p, z)`. -/
@[irreducible] noncomputable def satisfiesFm (A p z : ZFSet.{u}) : ZFSet.{u} :=
  isFormulaRecFm (fun k u f zz ↦ satisfiesMHFm (shiftVar k A) u f zz) p z
/-- Formula membership for `satisfiesFm`. -/
theorem satisfiesFm_mem_zfFormula (hA : A ∈ omega) (hp : p ∈ omega) (hz : z ∈ omega) :
    satisfiesFm A p z ∈ zfFormula := by
  rw [satisfiesFm]
  exact isFormulaRecFm_mem_zfFormula
    (fun k _ _ _ _ hf hzz ↦ satisfiesMHFm_mem_zfFormula (sM k hA) hf hzz) hp hz
/-- Satisfaction equivalence for `satisfiesFm`. -/
theorem sats_satisfiesFm_iff (hA : A ∈ omega) (hp : p ∈ omega) (hz : z ∈ omega)
    (henv : env ∈ zfList A₀) (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (satisfiesFm A p z) env ↔
      isSatisfies (A₀ : ZFClass.{u}) (zfNth A env) (zfNth p env) (zfNth z env) := by
  rw [satisfiesFm, isSatisfies]
  have htr : Tracks3 A₀ env (satisfiesMH (A₀ : ZFClass.{u}) (zfNth A env))
      (fun k u f zz ↦ satisfiesMHFm (shiftVar k A) u f zz) :=
    ⟨fun k _ _ _ _ hf hzz ↦ satisfiesMHFm_mem_zfFormula (sM k hA) hf hzz,
      fun k xs u f zz hxs hxsm _ hf hzz ↦ by
        rw [sats_satisfiesMHFm_iff (sM k hA) hf hzz
          (zfAppend_mem_zfList (toZFList_mem_zfList hxsm) henv) hA₀,
          zfNth_shiftVar_append hxs hA env]⟩
  exact sats_isFormulaRecFm_iff htr hp hz henv hA₀
/-- Reflection theorem for `isSatisfies`. -/
theorem isSatisfies_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isSatisfies lClass (f x) (g x) (h x))
      (fun i x ↦ isSatisfies (lSet i : ZFClass.{u}) (f x) (g x) (h x)) :=
  isFormulaRec_reflection (MH := fun A M ↦ satisfiesMH M A)
    (fun k f₁ f₂ f₃ ↦ satisfiesMH_reflection k f₁ f₂ f₃) f g h

end SatisfiesInL

end Papers.arxiv_2104_12674

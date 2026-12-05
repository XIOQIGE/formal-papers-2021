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

public import Papers.arxiv_2104_12674.DatatypeAbsoluteness
public import Papers.arxiv_2104_12674.ReflectionAndComprehension

/-!
# Recursion & Functor Internalizations and Replacement in `L` (`arxiv-2104.12674`, §7)

This module internalizes the core recursion and datatype-functor predicates from Section 7 of
Paulson (*"The Relative Consistency of the Axiom of Choice Mechanized Using Isabelle/ZF"*,
`arXiv:2104.12674`) and derives generic strong-replacement schemata in Gödel's constructible
universe `lClass`:

* **Shift & tracking combinators**: `zfNth_shiftVar_append`, `Tracks2`, `Tracks3`,
  `tracks2_prepend`, `tracks3_prepend`.
* **Functor, list-head/tail, and recursion internalizations**: `listFunctorFm`,
  `formulaFunctorFm`, `hdFm`, `tlFm`, `natCaseFm`, `iteratesMHFm`, `mIsRecfunFm`, `isWfrecFm`,
  `isIteratesFm`, with `sats_*Fm_iff` and `*_reflection`.
* **Generic replacement combinators in `L`**: `strongReplacement_of_reflects_sats`,
  `wfrecReplacement_lClass`, and `iteratesReplacement_lClass`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_12674

open ZFSet

universe u

/-! ### 1. Shift arithmetic, tracking predicates, and local bridges -/

section ShiftAndTracking

private lemma nM (k : ℕ) : ZFSet.zfNat.{u} k ∈ omega := ZFSet.zfNat_mem_omega k
private lemma zfSucc_mem_omega {x : ZFSet.{u}} (hx : x ∈ omega) : zfSucc x ∈ omega := by
  obtain ⟨k, rfl⟩ := mem_omega_iff_exists_zfNat.mp hx; rw [zfSucc_zfNat]; exact nM _

/-- Zero-shift identity `shiftVar 0 x = x`. -/
theorem shiftVar_zero (x : ZFSet.{u}) : shiftVar 0 x = x := rfl

/-- Successor-shift identity `shiftVar (n + 1) x = zfSucc (shiftVar n x)`. -/
theorem shiftVar_succ (n : ℕ) (x : ZFSet.{u}) :
    shiftVar (n + 1) x = zfSucc (shiftVar n x) :=
  Function.iterate_succ_apply' zfSucc n x

/-- Additive composition `shiftVar m (shiftVar n x) = shiftVar (m + n) x`. -/
theorem shiftVar_add (m n : ℕ) (x : ZFSet.{u}) :
    shiftVar m (shiftVar n x) = shiftVar (m + n) x := by
  induction m with
  | zero => simp [shiftVar_zero]
  | succ k ih => rw [shiftVar_succ, ih, Nat.succ_add, shiftVar_succ]

/-- Shifted variable indices stay in `ω`. -/
theorem shiftVar_mem_omega (n : ℕ) {x : ZFSet.{u}} (hx : x ∈ omega) : shiftVar n x ∈ omega := by
  induction n with | zero => exact hx | succ k ih => rw [shiftVar_succ]; exact zfSucc_mem_omega ih

/-- Looking up `shiftVar k v` in an environment prefixed by `k` elements recovers `zfNth v env`.
-/
theorem zfNth_shiftVar_append {k : ℕ} {xs : List ZFSet.{u}} (hlen : xs.length = k)
    {v : ZFSet.{u}} (hv : v ∈ omega) (env : ZFSet.{u}) :
    zfNth (shiftVar k v) (zfAppend (toZFList xs) env) = zfNth v env := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [zfAppend_zfNil_left, shiftVar_zero]
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases xs with
    | nil => simp at hlen
    | cons a as =>
      have hlen' : as.length = k := by simpa using hlen
      rw [shiftVar_succ, toZFList_cons, zfAppend_zfCons_left,
        zfNth_cons_succ (shiftVar_mem_omega k hv), ih hlen']

/-- Binary tracking: `pF k x y` internalizes `F` above environment `env` at any shift `k`. -/
def Tracks2 (A₀ env : ZFSet.{u}) (F : ZFSet.{u} → ZFSet.{u} → Prop)
    (pF : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) : Prop :=
  (∀ k x y, x ∈ omega → y ∈ omega → pF k x y ∈ zfFormula) ∧
  (∀ (k : ℕ) (xs : List ZFSet.{u}) {x y : ZFSet.{u}},
    xs.length = k → (∀ w ∈ xs, w ∈ A₀) → x ∈ omega → y ∈ omega →
    (zfSats A₀ (pF k x y) (zfAppend (toZFList xs) env) ↔
      F (zfNth x (zfAppend (toZFList xs) env)) (zfNth y (zfAppend (toZFList xs) env))))

/-- Ternary tracking: `pR k x y z` internalizes `R` above environment `env` at any shift `k`. -/
def Tracks3 (A₀ env : ZFSet.{u}) (R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop)
    (pR : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) : Prop :=
  (∀ k x y z, x ∈ omega → y ∈ omega → z ∈ omega → pR k x y z ∈ zfFormula) ∧
  (∀ (k : ℕ) (xs : List ZFSet.{u}) {x y z : ZFSet.{u}},
    xs.length = k → (∀ w ∈ xs, w ∈ A₀) → x ∈ omega → y ∈ omega → z ∈ omega →
    (zfSats A₀ (pR k x y z) (zfAppend (toZFList xs) env) ↔
      R (zfNth x (zfAppend (toZFList xs) env)) (zfNth y (zfAppend (toZFList xs) env))
        (zfNth z (zfAppend (toZFList xs) env))))

private lemma zfAppend_toZFList_append {xs ys : List ZFSet.{u}} (env : ZFSet.{u}) :
    zfAppend (toZFList xs) (zfAppend (toZFList ys) env) =
      zfAppend (toZFList (xs ++ ys)) env := by
  induction xs with
  | nil => simp [zfAppend_zfNil_left]
  | cons a as ih =>
    rw [List.cons_append, toZFList_cons, zfAppend_zfCons_left, ih]
    exact (zfAppend_zfCons_left a (as ++ ys) env).symm

/-- Prepending `ys` of length `d` to `env` shifts a `Tracks2` builder by `d`. -/
theorem tracks2_prepend {A₀ env : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u} → Prop}
    {pF : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (h : Tracks2 A₀ env F pF)
    {d : ℕ} {ys : List ZFSet.{u}} (hlen : ys.length = d) (hys : ∀ w ∈ ys, w ∈ A₀) :
    Tracks2 A₀ (zfAppend (toZFList ys) env) F (fun k ↦ pF (k + d)) := by
  refine ⟨fun k x y hx hy ↦ h.1 (k + d) x y hx hy, fun k xs x y hxs hxsm hx hy ↦ ?_⟩
  rw [zfAppend_toZFList_append]
  exact h.2 (k + d) (xs ++ ys) (by simp [hxs, hlen])
    (fun w hw ↦ (List.mem_append.mp hw).elim (hxsm w) (hys w)) hx hy

/-- Prepending `ys` of length `d` to `env` shifts a `Tracks3` builder by `d`. -/
theorem tracks3_prepend {A₀ env : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {pR : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (h : Tracks3 A₀ env R pR)
    {d : ℕ} {ys : List ZFSet.{u}} (hlen : ys.length = d) (hys : ∀ w ∈ ys, w ∈ A₀) :
    Tracks3 A₀ (zfAppend (toZFList ys) env) R (fun k ↦ pR (k + d)) := by
  refine ⟨fun k x y z hx hy hz ↦ h.1 (k + d) x y z hx hy hz, fun k xs x y z hxs hxsm hx hy hz ↦ ?_⟩
  rw [zfAppend_toZFList_append]
  exact h.2 (k + d) (xs ++ ys) (by simp [hxs, hlen])
    (fun w hw ↦ (List.mem_append.mp hw).elim (hxsm w) (hys w)) hx hy hz

/-- Evaluate a `Tracks2` builder at depth `0` above `env`. -/
theorem tracks2_sats {A₀ env : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u} → Prop}
    {pF : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (h : Tracks2 A₀ env F pF)
    {x y : ZFSet.{u}} (hx : x ∈ omega) (hy : y ∈ omega) :
    zfSats A₀ (pF 0 x y) env ↔ F (zfNth x env) (zfNth y env) := by
  simpa [zfAppend_zfNil_left] using h.2 0 [] rfl (by simp) hx hy

/-- Evaluate a `Tracks3` builder at depth `0` above `env`. -/
theorem tracks3_sats {A₀ env : ZFSet.{u}} {R : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {pR : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (h : Tracks3 A₀ env R pR)
    {x y z : ZFSet.{u}} (hx : x ∈ omega) (hy : y ∈ omega) (hz : z ∈ omega) :
    zfSats A₀ (pR 0 x y z) env ↔ R (zfNth x env) (zfNth y env) (zfNth z env) := by
  simpa [zfAppend_zfNil_left] using h.2 0 [] rfl (by simp) hx hy hz

end ShiftAndTracking

section LocalBridges
variable {M : ZFClass.{u}} {A B Z a b f g n p q r v x y z : ZFSet.{u}}
private lemma isEmpty_iff' : isEmpty M z ↔ ∀ x ∈ M, x ∉ z := Iff.rfl
private lemma isUpair_iff' : isUpair M a b z ↔ a ∈ z ∧ b ∈ z ∧ ∀ x ∈ M, x ∈ z → x = a ∨ x = b :=
  Iff.rfl
private lemma isPair_iff' : isPair M a b z ↔
    ∃ x ∈ M, isUpair M a a x ∧ ∃ y ∈ M, isUpair M a b y ∧ isUpair M x y z := Iff.rfl
private lemma isPreImage_iff' : isPreImage M r A z ↔
    ∀ x ∈ M, x ∈ z ↔ ∃ p ∈ M, p ∈ r ∧ ∃ y ∈ M, y ∈ A ∧ isPair M x y p := Iff.rfl
private lemma isRestriction_iff' : isRestriction M r A z ↔
    ∀ p ∈ M, p ∈ z ↔ p ∈ r ∧ ∃ x ∈ M, x ∈ A ∧ ∃ y ∈ M, isPair M x y p := Iff.rfl
private lemma isSuccessor_iff' :
    isSuccessor M a z ↔ ∃ sa ∈ M, isUpair M a a sa ∧ isUnion M a sa z := Iff.rfl
private lemma isNumber1_iff' : isNumber1 M z ↔ ∃ e ∈ M, isEmpty M e ∧ isSuccessor M e z := Iff.rfl
private lemma isInl_iff' : isInl M a z ↔ ∃ e ∈ M, isEmpty M e ∧ isPair M e a z := Iff.rfl
private lemma isInr_iff' : isInr M b z ↔ ∃ o ∈ M, isNumber1 M o ∧ isPair M o b z := Iff.rfl
private lemma isMemrel_iff' : isMemrel M A z ↔
    ∀ p ∈ M, p ∈ z ↔ ∃ x ∈ M, x ∈ A ∧ ∃ y ∈ M, y ∈ A ∧ isPair M x y p ∧ x ∈ y := Iff.rfl
private lemma isFunApply_iff' : isFunApply M f x y ↔
    ∃ xs ∈ M, ∃ fxs ∈ M, isUpair M x x xs ∧ isImage M f xs fxs ∧ isBigUnion M fxs y := Iff.rfl
private lemma isListFunctor_iff' : isListFunctor M A x Z ↔
    ∃ n1 ∈ M, ∃ ax ∈ M, isNumber1 M n1 ∧ isCartProd M A x ax ∧ isSum M n1 ax Z := Iff.rfl
private lemma isFormulaFunctor_iff' : isFormulaFunctor M x Z ↔
    ∃ nat' ∈ M, ∃ nat2 ∈ M, ∃ nat22 ∈ M, ∃ xx ∈ M, ∃ xxx ∈ M,
      isOmega M nat' ∧ isCartProd M nat' nat' nat2 ∧ isSum M nat2 nat2 nat22 ∧
      isCartProd M x x xx ∧ isSum M xx x xxx ∧ isSum M nat22 xxx Z := Iff.rfl
private lemma isHd_iff' : isHd M x z ↔
    (∃ a ∈ M, ∃ l ∈ M, ∃ p ∈ M, isPair M a l p ∧ isInr M p x ∧ z = a) ∨
    ((¬ ∃ a ∈ M, ∃ l ∈ M, ∃ p ∈ M, isPair M a l p ∧ isInr M p x) ∧ isEmpty M z) := Iff.rfl
private lemma isTl_iff' : isTl M x z ↔
    (∃ a ∈ M, ∃ l ∈ M, ∃ p ∈ M, isPair M a l p ∧ isInr M p x ∧ z = l) ∨
    ((¬ ∃ a ∈ M, ∃ l ∈ M, ∃ p ∈ M, isPair M a l p ∧ isInr M p x) ∧ isEmpty M z) := Iff.rfl
private lemma isNatCase_iff' {isB : ZFSet.{u} → ZFSet.{u} → Prop} : isNatCase M a isB n z ↔
    (isEmpty M n → z = a) ∧ (∀ m ∈ M, isSuccessor M m n → isB m z) ∧
    (isEmpty M n ∨ (∃ m ∈ M, isSuccessor M m n) ∨ isEmpty M z) := Iff.rfl
private lemma iteratesMH_iff' {isF : ZFSet.{u} → ZFSet.{u} → Prop} : iteratesMH M isF v n g z ↔
    isNatCase M v (fun m u ↦ ∃ gm ∈ M, isFunApply M g m gm ∧ isF gm u) n z := Iff.rfl
private lemma mIsRecfun_iff' {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} :
    mIsRecfun M MH r a f ↔
      ∀ z ∈ M, z ∈ f ↔ ∃ x ∈ M, ∃ y ∈ M, ∃ xa ∈ M, ∃ sx ∈ M, ∃ r_sx ∈ M, ∃ f_r_sx ∈ M,
        isPair M x y z ∧ isPair M x a xa ∧ isUpair M x x sx ∧ isPreImage M r sx r_sx ∧
        isRestriction M f r_sx f_r_sx ∧ xa ∈ r ∧ MH x f_r_sx y := Iff.rfl
private lemma isWfrec_iff' {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} :
    isWfrec M MH r a z ↔ ∃ f ∈ M, mIsRecfun M MH r a f ∧ MH a f z := Iff.rfl
private lemma isIterates_iff' {isF : ZFSet.{u} → ZFSet.{u} → Prop} : isIterates M isF v n Z ↔
    ∃ sn ∈ M, ∃ msn ∈ M, isSuccessor M n sn ∧ isMemrel M sn msn ∧
      isWfrec M (iteratesMH M isF v) msn n Z := Iff.rfl
end LocalBridges

section Helpers
variable {A₀ a l env p q x y : ZFSet.{u}}
private lemma sM (n : ℕ) (hx : x ∈ omega) : shiftVar n x ∈ omega := shiftVar_mem_omega n hx
private lemma shiftVar_zfNat_zero (k : ℕ) : shiftVar k (zfNat.{u} 0) = zfNat.{u} k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [shiftVar_succ, ih, zfSucc_zfNat]
private lemma cM {a e : ZFSet.{u}} (ha : a ∈ A₀) (he : e ∈ zfList A₀) : zfCons a e ∈ zfList A₀ :=
  zfCons_mem_zfList_iff.mpr ⟨ha, he⟩
private lemma memF (hx : x ∈ omega) (hy : y ∈ omega) : zfMember x y ∈ zfFormula :=
  zfMember_mem_zfFormula hx hy
private lemma eqF (hx : x ∈ omega) (hy : y ∈ omega) : zfEqual x y ∈ zfFormula :=
  zfEqual_mem_zfFormula hx hy
private lemma andF (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) : zfAnd p q ∈ zfFormula :=
  zfAnd_mem_zfFormula hp hq
private lemma orF (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) : zfOr p q ∈ zfFormula :=
  zfOr_mem_zfFormula hp hq
private lemma impF (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) : zfImplies p q ∈ zfFormula :=
  zfImplies_mem_zfFormula hp hq
private lemma iffF (hp : p ∈ zfFormula) (hq : q ∈ zfFormula) : zfIff p q ∈ zfFormula :=
  zfIff_mem_zfFormula hp hq
private lemma allF (hp : p ∈ zfFormula) : zfForall p ∈ zfFormula := zfForall_mem_zfFormula hp
private lemma exF (hp : p ∈ zfFormula) : zfExists p ∈ zfFormula := zfExists_mem_zfFormula hp
private lemma empM : (∅ : ZFSet.{u}) ∈ omega := zfNat_zero ▸ nM 0
private lemma nth0 : zfNth (zfNat 0) (zfCons a l) = a := by rw [zfNat_zero, zfNth_cons_zero]
private lemma nthS (i : ℕ) : zfNth (zfNat (i + 1)) (zfCons a l) = zfNth (zfNat i) l := by
  rw [← zfSucc_zfNat, zfNth_cons_succ (nM i)]
private lemma nth1 : zfNth (zfNat 1) (zfCons a l) = zfNth (zfNat 0) l := nthS 0
private lemma nth2 : zfNth (zfNat 2) (zfCons a l) = zfNth (zfNat 1) l := nthS 1
private lemma nth3 : zfNth (zfNat 3) (zfCons a l) = zfNth (zfNat 2) l := nthS 2
private lemma nth4 : zfNth (zfNat 4) (zfCons a l) = zfNth (zfNat 3) l := nthS 3
private lemma nth5 : zfNth (zfNat 5) (zfCons a l) = zfNth (zfNat 4) l := nthS 4
private lemma nth6 : zfNth (zfNat 6) (zfCons a l) = zfNth (zfNat 5) l := nthS 5
private lemma sh1 {x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar 1 x) (zfCons a l) = zfNth x l := by
  rw [shiftVar_succ, shiftVar_zero]; exact zfNth_cons_succ hx a l
private lemma shS (n : ℕ) {x : ZFSet.{u}} (hx : x ∈ omega) :
    zfNth (shiftVar (n + 1) x) (zfCons a l) = zfNth (shiftVar n x) l := by
  rw [shiftVar_succ]; exact zfNth_cons_succ (sM n hx) a l
private lemma sh2 (hx : x ∈ omega) : zfNth (shiftVar 2 x) (zfCons a l) = zfNth (shiftVar 1 x) l :=
  shS 1 hx
private lemma sh3 (hx : x ∈ omega) : zfNth (shiftVar 3 x) (zfCons a l) = zfNth (shiftVar 2 x) l :=
  shS 2 hx
private lemma sh4 (hx : x ∈ omega) : zfNth (shiftVar 4 x) (zfCons a l) = zfNth (shiftVar 3 x) l :=
  shS 3 hx
private lemma sh5 (hx : x ∈ omega) : zfNth (shiftVar 5 x) (zfCons a l) = zfNth (shiftVar 4 x) l :=
  shS 4 hx
private lemma sh6 (hx : x ∈ omega) : zfNth (shiftVar 6 x) (zfCons a l) = zfNth (shiftVar 5 x) l :=
  shS 5 hx
private lemma sh7 (hx : x ∈ omega) : zfNth (shiftVar 7 x) (zfCons a l) = zfNth (shiftVar 6 x) l :=
  shS 6 hx
private lemma mem_coe_iff : x ∈ (A₀ : ZFClass.{u}) ↔ x ∈ A₀ := Iff.rfl
private theorem and_congr_ctx {a b c d : Prop} (h₁ : a ↔ c) (h₂ : c → (b ↔ d)) :
    (a ∧ b) ↔ (c ∧ d) :=
  ⟨fun ⟨ha, hb⟩ ↦ ⟨h₁.mp ha, (h₂ (h₁.mp ha)).mp hb⟩, fun ⟨hc, hd⟩ ↦ ⟨h₁.mpr hc, (h₂ hc).mpr hd⟩⟩
private lemma refl_ex_mem {f : ZFSet.{u} → ZFSet.{u}} {P : ZFSet.{u} → ZFSet.{u} → Prop}
    {Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (h : Reflects (fun x ↦ P x.pairFst x.pairSnd) (fun i x ↦ Q i x.pairFst x.pairSnd)) :
    Reflects (fun x ↦ ∃ z ∈ lClass, z ∈ f x ∧ P x z)
      (fun i x ↦ ∃ z ∈ lSet i, z ∈ f x ∧ Q i x z) :=
  reflects_exists (reflects_and (reflects_id _) h)
private lemma zfAppend_toZFList_cons (xs : List ZFSet.{u}) (env : ZFSet.{u}) :
    zfAppend (toZFList xs) env = xs.foldr zfCons env := by
  induction xs with
  | nil => simp [zfAppend_zfNil_left]
  | cons a as ih => rw [toZFList_cons, zfAppend_zfCons_left, ih]; rfl
private lemma exists_lSet_of_list_mem_lClass : ∀ {xs : List ZFSet.{u}},
    (∀ a ∈ xs, a ∈ lClass) → ∃ i : ZFSet.{u}, i.IsOrdinal ∧ ∀ a ∈ xs, a ∈ lSet i
  | [], _ => ⟨∅, ZFSet.isOrdinal_empty, fun _ ha ↦ (List.not_mem_nil ha).elim⟩
  | a :: as, h => by
    obtain ⟨i₁, hi₁, ha₁⟩ := mem_lClass_iff.mp (h a (by simp))
    obtain ⟨i₂, hi₂, has⟩ :=
      exists_lSet_of_list_mem_lClass fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    let M := (max i₁.rank i₂.rank).toZFSet
    have h₁ : i₁ ⊆ M := (congrArg (· ⊆ M) hi₁.toZFSet_rank_eq).mp
      (Ordinal.toZFSet_subset_toZFSet_iff.mpr (le_max_left _ _))
    have h₂ : i₂ ⊆ M := (congrArg (· ⊆ M) hi₂.toZFSet_rank_eq).mp
      (Ordinal.toZFSet_subset_toZFSet_iff.mpr (le_max_right _ _))
    exact ⟨M, ZFSet.isOrdinal_toZFSet _, fun b hb ↦ (List.mem_cons.mp hb).elim
      (· ▸ lSet_mono h₁ ha₁) fun hbas ↦ lSet_mono h₂ (has b hbas)⟩
end Helpers

attribute [local irreducible] zfMember zfEqual zfNand zfForall zfNeg zfAnd zfOr zfImplies zfIff
  zfExists
attribute [local congr] and_congr_ctx
attribute [local simp] nM sM empM mem_coe_iff nth0 nth1 nth2 nth3 nth4 nth5 nth6
  sh1 sh2 sh3 sh4 sh5 sh6 sh7 emptyFm_mem_zfFormula sats_emptyFm_iff
  upairFm_mem_zfFormula sats_upairFm_iff pairFm_mem_zfFormula sats_pairFm_iff
  unionFm_mem_zfFormula sats_unionFm_iff bigUnionFm_mem_zfFormula sats_bigUnionFm_iff
  cartprodFm_mem_zfFormula sats_cartprodFm_iff preImageFm_mem_zfFormula sats_preImageFm_iff
  restrictionFm_mem_zfFormula sats_restrictionFm_iff memrelFm_mem_zfFormula sats_memrelFm_iff
  successorFm_mem_zfFormula sats_successorFm_iff number1Fm_mem_zfFormula sats_number1Fm_iff
  inlFm_mem_zfFormula sats_inlFm_iff inrFm_mem_zfFormula sats_inrFm_iff sumFm_mem_zfFormula
  sats_sumFm_iff funApplyFm_mem_zfFormula sats_funApplyFm_iff omegaFm_mem_zfFormula

/-! ### 2. Internalizations for datatype functors, `hd`/`tl`, iteration, and `wfrec` (§7) -/

section DatatypeFormulas

variable {A₀ env A X Z a f g n p r v x y z : ZFSet.{u}}

/-- Internalized list-functor formula `list_functor_fm(A, X, Z)`. -/
@[irreducible] noncomputable def listFunctorFm (A X Z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfAnd (number1Fm (zfNat 1)) (zfAnd
    (cartprodFm (shiftVar 2 A) (shiftVar 2 X) (zfNat 0))
    (sumFm (zfNat 1) (zfNat 0) (shiftVar 2 Z)))))

/-- Formula membership for `listFunctorFm`. -/
theorem listFunctorFm_mem_zfFormula (hA : A ∈ omega) (hX : X ∈ omega) (hZ : Z ∈ omega) :
    listFunctorFm A X Z ∈ zfFormula := by
  rw [listFunctorFm]; simp (maxDischargeDepth := 32) [hA, hX, hZ]

/-- Satisfaction equivalence for `listFunctorFm`. -/
theorem sats_listFunctorFm_iff (hA : A ∈ omega) (hX : X ∈ omega) (hZ : Z ∈ omega)
    (henv : env ∈ zfList A₀) :
    zfSats A₀ (listFunctorFm A X Z) env ↔
      isListFunctor (A₀ : ZFClass.{u}) (zfNth A env) (zfNth X env) (zfNth Z env) := by
  rw [listFunctorFm, isListFunctor_iff']
  simp +contextual (maxDischargeDepth := 32) [hA, hX, hZ, henv]

/-- Reflection theorem for `isListFunctor`. -/
theorem isListFunctor_reflection (f g h : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isListFunctor lClass (f x) (g x) (h x))
      (fun i x ↦ isListFunctor (lSet i : ZFClass.{u}) (f x) (g x) (h x)) := by
  simp only [isListFunctor_iff']
  exact reflects_exists (reflects_exists (reflects_and (isNumber1_reflection _)
    (reflects_and (isCartProd_reflection _ _ _) (isSum_reflection _ _ _))))

/-- Internalized formula-functor formula `formula_functor_fm(X, Z)`. -/
@[irreducible] noncomputable def formulaFunctorFm (X Z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfExists (zfExists (zfExists (zfAnd (omegaFm (zfNat 4)) (zfAnd
    (cartprodFm (zfNat 4) (zfNat 4) (zfNat 3)) (zfAnd (sumFm (zfNat 3) (zfNat 3) (zfNat 2))
    (zfAnd (cartprodFm (shiftVar 5 X) (shiftVar 5 X) (zfNat 1))
    (zfAnd (sumFm (zfNat 1) (shiftVar 5 X) (zfNat 0)) (sumFm (zfNat 2) (zfNat 0) (shiftVar 5 Z))
    )))))))))

/-- Formula membership for `formulaFunctorFm`. -/
theorem formulaFunctorFm_mem_zfFormula (hX : X ∈ omega) (hZ : Z ∈ omega) :
    formulaFunctorFm X Z ∈ zfFormula := by
  rw [formulaFunctorFm]; simp (maxDischargeDepth := 32) [hX, hZ]

/-- Satisfaction equivalence for `formulaFunctorFm`. -/
theorem sats_formulaFunctorFm_iff (hX : X ∈ omega) (hZ : Z ∈ omega) (henv : env ∈ zfList A₀)
    (hA₀ : A₀.IsTransitive) :
    zfSats A₀ (formulaFunctorFm X Z) env ↔
      isFormulaFunctor (A₀ : ZFClass.{u}) (zfNth X env) (zfNth Z env) := by
  rw [formulaFunctorFm, isFormulaFunctor_iff']
  have hOm := omegaFm_mem_zfFormula (nM 4)
  have hB1 := zfAnd_mem_zfFormula (cartprodFm_mem_zfFormula (nM 4) (nM 4) (nM 3))
    (zfAnd_mem_zfFormula (sumFm_mem_zfFormula (nM 3) (nM 3) (nM 2))
    (zfAnd_mem_zfFormula (cartprodFm_mem_zfFormula (sM 5 hX) (sM 5 hX) (nM 1))
    (zfAnd_mem_zfFormula (sumFm_mem_zfFormula (nM 1) (sM 5 hX) (nM 0))
      (sumFm_mem_zfFormula (nM 2) (nM 0) (sM 5 hZ)))))
  have hAll := zfAnd_mem_zfFormula hOm hB1
  refine (sats_exists_rule (exF (exF (exF (exF hAll)))) henv fun nat' h1 ↦
    sats_exists_rule (exF (exF (exF hAll))) (cM h1 henv) fun nat2 h2 ↦
    sats_exists_rule (exF (exF hAll)) (cM h2 (cM h1 henv)) fun nat22 h3 ↦
    sats_exists_rule (exF hAll) (cM h3 (cM h2 (cM h1 henv))) fun xx h4 ↦
    sats_exists_rule hAll (cM h4 (cM h3 (cM h2 (cM h1 henv)))) fun xxx h5 ↦ ?_).symm
  let e5 := zfCons xxx (zfCons xx (zfCons nat22 (zfCons nat2 (zfCons nat' env))))
  have he5 : e5 ∈ zfList A₀ := cM h5 (cM h4 (cM h3 (cM h2 (cM h1 henv))))
  have hlen4 : zfNat.{u} 4 ∈ zfLength e5 := by
    obtain ⟨es, _, rfl⟩ := mem_zfList_iff_exists_list.mp henv
    dsimp only [e5]; rw [← toZFList_cons, ← toZFList_cons, ← toZFList_cons, ← toZFList_cons,
      ← toZFList_cons, zfLength_toZFList, List.length_cons, List.length_cons, List.length_cons,
      List.length_cons, List.length_cons, zfNat_mem_iff_lt]; omega
  rw [sats_and_iff hOm hB1 he5, sats_omegaFm_iff hlen4 he5 hA₀]
  simp +contextual (maxDischargeDepth := 32) [e5, hX, hZ, h1, h2, h3, h4, h5, henv]

/-- Reflection theorem for `isFormulaFunctor`. -/
theorem isFormulaFunctor_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isFormulaFunctor lClass (f x) (g x))
      (fun i x ↦ isFormulaFunctor (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isFormulaFunctor_iff']
  iterate 5 refine reflects_exists ?_
  exact reflects_and (isOmega_reflection _) (reflects_and (isCartProd_reflection _ _ _)
    (reflects_and (isSum_reflection _ _ _) (reflects_and (isCartProd_reflection _ _ _)
    (reflects_and (isSum_reflection _ _ _) (isSum_reflection _ _ _)))))

/-- Auxiliary formula `∃ a l p, pair(a, l, p) ∧ inr(p, x) ∧ z = a`. -/
@[irreducible] noncomputable def hdCaseFm (x z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfExists (zfAnd (pairFm (zfNat 2) (zfNat 1) (zfNat 0))
    (zfAnd (inrFm (zfNat 0) (shiftVar 3 x)) (zfEqual (shiftVar 3 z) (zfNat 2))))))

/-- Auxiliary formula `∃ a l p, pair(a, l, p) ∧ inr(p, x) ∧ z = l`. -/
@[irreducible] noncomputable def tlCaseFm (x z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfExists (zfAnd (pairFm (zfNat 2) (zfNat 1) (zfNat 0))
    (zfAnd (inrFm (zfNat 0) (shiftVar 3 x)) (zfEqual (shiftVar 3 z) (zfNat 1))))))

/-- Auxiliary formula `∃ a l p, pair(a, l, p) ∧ inr(p, x)`. -/
@[irreducible] noncomputable def isConsFm (x : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfExists (zfAnd (pairFm (zfNat 2) (zfNat 1) (zfNat 0))
    (inrFm (zfNat 0) (shiftVar 3 x)))))

private lemma hdCaseFm_mem_zfFormula (hx : x ∈ omega) (hz : z ∈ omega) :
    hdCaseFm x z ∈ zfFormula := by
  rw [hdCaseFm]; simp (maxDischargeDepth := 32) [hx, hz]
private lemma sats_hdCaseFm_iff (hx : x ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (hdCaseFm x z) env ↔ ∃ a ∈ A₀, ∃ l ∈ A₀, ∃ p ∈ A₀,
      isPair (A₀ : ZFClass.{u}) a l p ∧ isInr (A₀ : ZFClass.{u}) p (zfNth x env) ∧
      zfNth z env = a := by rw [hdCaseFm]; simp +contextual (maxDischargeDepth := 32) [hx, hz, henv]
private lemma tlCaseFm_mem_zfFormula (hx : x ∈ omega) (hz : z ∈ omega) :
    tlCaseFm x z ∈ zfFormula := by
  rw [tlCaseFm]; simp (maxDischargeDepth := 32) [hx, hz]
private lemma sats_tlCaseFm_iff (hx : x ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (tlCaseFm x z) env ↔ ∃ a ∈ A₀, ∃ l ∈ A₀, ∃ p ∈ A₀,
      isPair (A₀ : ZFClass.{u}) a l p ∧ isInr (A₀ : ZFClass.{u}) p (zfNth x env) ∧
      zfNth z env = l := by rw [tlCaseFm]; simp +contextual (maxDischargeDepth := 32) [hx, hz, henv]
private lemma isConsFm_mem_zfFormula (hx : x ∈ omega) : isConsFm x ∈ zfFormula := by
  rw [isConsFm]; simp (maxDischargeDepth := 32) [hx]
private lemma sats_isConsFm_iff (hx : x ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (isConsFm x) env ↔ ∃ a ∈ A₀, ∃ l ∈ A₀, ∃ p ∈ A₀,
      isPair (A₀ : ZFClass.{u}) a l p ∧ isInr (A₀ : ZFClass.{u}) p (zfNth x env) := by
  rw [isConsFm]; simp +contextual (maxDischargeDepth := 32) [hx, henv]

attribute [local simp] listFunctorFm_mem_zfFormula sats_listFunctorFm_iff
  formulaFunctorFm_mem_zfFormula hdCaseFm_mem_zfFormula sats_hdCaseFm_iff
  tlCaseFm_mem_zfFormula sats_tlCaseFm_iff isConsFm_mem_zfFormula sats_isConsFm_iff

/-- Internalized extended head `hd_fm(x, z)`. -/
@[irreducible] noncomputable def hdFm (x z : ZFSet.{u}) : ZFSet.{u} :=
  zfOr (hdCaseFm x z) (zfAnd (zfNeg (isConsFm x)) (emptyFm z))

/-- Formula membership for `hdFm`. -/
theorem hdFm_mem_zfFormula (hx : x ∈ omega) (hz : z ∈ omega) : hdFm x z ∈ zfFormula := by
  rw [hdFm]; simp (maxDischargeDepth := 32) [hx, hz]

/-- Satisfaction equivalence for `hdFm`. -/
theorem sats_hdFm_iff (hx : x ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (hdFm x z) env ↔ isHd (A₀ : ZFClass.{u}) (zfNth x env) (zfNth z env) := by
  rw [hdFm, isHd_iff']; simp +contextual (maxDischargeDepth := 32) [hx, hz, henv]

/-- Reflection theorem for `isHd`. -/
theorem isHd_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isHd lClass (f x) (g x))
      (fun i x ↦ isHd (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isHd_iff']
  have hc : ∀ h : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ ∃ a ∈ lClass, ∃ l ∈ lClass, ∃ p ∈ lClass,
        isPair lClass a l p ∧ isInr lClass p (h x))
      (fun i x ↦ ∃ a ∈ lSet i, ∃ l ∈ lSet i, ∃ p ∈ lSet i,
        isPair (lSet i : ZFClass.{u}) a l p ∧ isInr (lSet i : ZFClass.{u}) p (h x)) := by
    intro h; iterate 3 refine reflects_exists ?_
    exact reflects_and (isPair_reflection _ _ _) (isInr_reflection _ _)
  refine reflects_or ?_ (reflects_and (reflects_not (hc f)) (isEmpty_reflection _))
  iterate 3 refine reflects_exists ?_
  exact reflects_and (isPair_reflection _ _ _) (reflects_and (isInr_reflection _ _) (reflects_id _))

/-- Internalized extended tail `tl_fm(x, z)`. -/
@[irreducible] noncomputable def tlFm (x z : ZFSet.{u}) : ZFSet.{u} :=
  zfOr (tlCaseFm x z) (zfAnd (zfNeg (isConsFm x)) (emptyFm z))

/-- Formula membership for `tlFm`. -/
theorem tlFm_mem_zfFormula (hx : x ∈ omega) (hz : z ∈ omega) : tlFm x z ∈ zfFormula := by
  rw [tlFm]; simp (maxDischargeDepth := 32) [hx, hz]

/-- Satisfaction equivalence for `tlFm`. -/
theorem sats_tlFm_iff (hx : x ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (tlFm x z) env ↔ isTl (A₀ : ZFClass.{u}) (zfNth x env) (zfNth z env) := by
  rw [tlFm, isTl_iff']; simp +contextual (maxDischargeDepth := 32) [hx, hz, henv]

/-- Reflection theorem for `isTl`. -/
theorem isTl_reflection (f g : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isTl lClass (f x) (g x))
      (fun i x ↦ isTl (lSet i : ZFClass.{u}) (f x) (g x)) := by
  simp only [isTl_iff']
  have hc : ∀ h : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ ∃ a ∈ lClass, ∃ l ∈ lClass, ∃ p ∈ lClass,
        isPair lClass a l p ∧ isInr lClass p (h x))
      (fun i x ↦ ∃ a ∈ lSet i, ∃ l ∈ lSet i, ∃ p ∈ lSet i,
        isPair (lSet i : ZFClass.{u}) a l p ∧ isInr (lSet i : ZFClass.{u}) p (h x)) := by
    intro h; iterate 3 refine reflects_exists ?_
    exact reflects_and (isPair_reflection _ _ _) (isInr_reflection _ _)
  refine reflects_or ?_ (reflects_and (reflects_not (hc f)) (isEmpty_reflection _))
  iterate 3 refine reflects_exists ?_
  exact reflects_and (isPair_reflection _ _ _) (reflects_and (isInr_reflection _ _) (reflects_id _))

attribute [local simp] hdFm_mem_zfFormula sats_hdFm_iff tlFm_mem_zfFormula sats_tlFm_iff

/-- Internalized natural-number case analysis `nat_case_fm(a, pB, n, z)`. -/
@[irreducible] noncomputable def natCaseFm (a pB n z : ZFSet.{u}) : ZFSet.{u} :=
  zfAnd (zfImplies (emptyFm n) (zfEqual z a)) (zfAnd
    (zfForall (zfImplies (successorFm (zfNat 0) (shiftVar 1 n)) pB))
    (zfOr (emptyFm n) (zfOr (zfExists (successorFm (zfNat 0) (shiftVar 1 n))) (emptyFm z))))

/-- Formula membership for `natCaseFm`. -/
theorem natCaseFm_mem_zfFormula {pB : ZFSet.{u}} (ha : a ∈ omega) (hpB : pB ∈ zfFormula)
    (hn : n ∈ omega) (hz : z ∈ omega) : natCaseFm a pB n z ∈ zfFormula := by
  rw [natCaseFm]; simp (maxDischargeDepth := 32) [ha, hpB, hn, hz]

/-- Satisfaction equivalence for `natCaseFm`. -/
theorem sats_natCaseFm_iff {isB : ZFSet.{u} → ZFSet.{u} → Prop} {pB : ZFSet.{u}}
    (ha : a ∈ omega) (hpB : pB ∈ zfFormula) (hn : n ∈ omega) (hz : z ∈ omega)
    (henv : env ∈ zfList A₀) (hisB : ∀ m ∈ A₀, isB m (zfNth z env) ↔ zfSats A₀ pB (zfCons m env)) :
    zfSats A₀ (natCaseFm a pB n z) env ↔
      isNatCase (A₀ : ZFClass.{u}) (zfNth a env) isB (zfNth n env) (zfNth z env) := by
  rw [natCaseFm, isNatCase_iff']
  have h1 := impF (emptyFm_mem_zfFormula hn) (eqF hz ha)
  have hS := successorFm_mem_zfFormula (nM 0) (sM 1 hn)
  have hAll := allF (impF hS hpB)
  have hOr := orF (emptyFm_mem_zfFormula hn) (orF (exF hS) (emptyFm_mem_zfFormula hz))
  rw [sats_and_iff h1 (andF hAll hOr) henv, sats_implies_iff (emptyFm_mem_zfFormula hn)
    (eqF hz ha) henv, sats_emptyFm_iff hn henv, sats_equal_iff hz ha henv,
    sats_and_iff hAll hOr henv, sats_forall_iff (impF hS hpB) henv,
    sats_or_iff (emptyFm_mem_zfFormula hn) (orF (exF hS) (emptyFm_mem_zfFormula hz)) henv,
    sats_emptyFm_iff hn henv, sats_or_iff (exF hS) (emptyFm_mem_zfFormula hz) henv,
    sats_exists_iff hS henv, sats_emptyFm_iff hz henv]
  simp only [mem_coe_iff]
  refine and_congr Iff.rfl (and_congr ?_ (or_congr Iff.rfl (or_congr ?_ Iff.rfl)))
  · refine forall₂_congr fun m hm ↦ ?_
    rw [sats_implies_iff hS hpB (cM hm henv), sats_successorFm_iff (nM 0) (sM 1 hn) (cM hm henv),
      nth0, sh1 hn, ← hisB m hm]
  · refine exists_congr fun m ↦ and_congr_right fun hm ↦ ?_
    rw [sats_successorFm_iff (nM 0) (sM 1 hn) (cM hm henv), nth0, sh1 hn]

/-- Reflection theorem for `isNatCase` with context-dependent relation `isB`. -/
theorem isNatCase_reflection {isB : ZFSet.{u} → ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hB : ∀ k f g : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ isB (k x) lClass (f x) (g x))
        (fun i x ↦ isB (k x) (lSet i : ZFClass.{u}) (f x) (g x)))
    (q a n z : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isNatCase lClass (a x) (isB (q x) lClass) (n x) (z x))
      (fun i x ↦ isNatCase (lSet i : ZFClass.{u}) (a x)
        (isB (q x) (lSet i : ZFClass.{u})) (n x) (z x)) := by
  simp only [isNatCase_iff']
  exact reflects_and (reflects_implies (isEmpty_reflection _) (reflects_id _))
    (reflects_and (reflects_forall (reflects_implies (isSuccessor_reflection _ _) (hB _ _ _)))
    (reflects_or (isEmpty_reflection _) (reflects_or (reflects_exists
    (isSuccessor_reflection _ _)) (isEmpty_reflection _))))

/-- Internalized `iterates_MH` body using a shifted binary formula builder `pF`. -/
@[irreducible] noncomputable def iteratesMHFm (pF : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (v n g z : ZFSet.{u}) : ZFSet.{u} :=
  natCaseFm v (zfExists (zfAnd (funApplyFm (shiftVar 2 g) (zfNat 1) (zfNat 0))
    (pF 2 (zfNat 0) (shiftVar 2 z)))) n z

/-- Formula membership for `iteratesMHFm`. -/
theorem iteratesMHFm_mem_zfFormula {pF : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hpF : ∀ k x y, x ∈ omega → y ∈ omega → pF k x y ∈ zfFormula)
    (hv : v ∈ omega) (hn : n ∈ omega) (hg : g ∈ omega) (hz : z ∈ omega) :
    iteratesMHFm pF v n g z ∈ zfFormula := by
  rw [iteratesMHFm]
  exact natCaseFm_mem_zfFormula hv (exF (andF (funApplyFm_mem_zfFormula
    (sM 2 hg) (nM 1) (nM 0)) (hpF 2 (zfNat 0) _ (nM 0) (sM 2 hz)))) hn hz

/-- Satisfaction equivalence for `iteratesMHFm`. -/
theorem sats_iteratesMHFm_iff {isF : ZFSet.{u} → ZFSet.{u} → Prop}
    {pF : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (hpF : Tracks2 A₀ env isF pF)
    (hv : v ∈ omega) (hn : n ∈ omega) (hg : g ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (iteratesMHFm pF v n g z) env ↔
      iteratesMH (A₀ : ZFClass.{u}) isF
        (zfNth v env) (zfNth n env) (zfNth g env) (zfNth z env) := by
  rw [iteratesMHFm, iteratesMH_iff']
  have hB : zfExists (zfAnd (funApplyFm (shiftVar 2 g) (zfNat 1) (zfNat 0))
      (pF 2 (zfNat 0) (shiftVar 2 z))) ∈ zfFormula :=
    exF (andF (funApplyFm_mem_zfFormula (sM 2 hg) (nM 1) (nM 0))
      (hpF.1 2 (zfNat 0) _ (nM 0) (sM 2 hz)))
  refine sats_natCaseFm_iff hv hB hn hz henv fun m hm ↦ ?_
  have hFA := funApplyFm_mem_zfFormula (sM 2 hg) (nM 1) (nM 0)
  have hPF := hpF.1 2 (zfNat 0) (shiftVar 2 z) (nM 0) (sM 2 hz)
  rw [Iff.comm, sats_exists_iff (andF hFA hPF) (cM hm henv)]
  refine exists_congr fun gm ↦ and_congr_right fun hgm ↦ ?_
  let e2 := zfCons gm (zfCons m env)
  have he2 : e2 ∈ zfList A₀ := cM hgm (cM hm henv)
  rw [sats_and_iff hFA hPF he2, sats_funApplyFm_iff (sM 2 hg) (nM 1) (nM 0) he2,
    nth0, nth1, nth0, sh2 hg, sh1 hg]
  refine and_congr_right fun _ ↦ ?_
  have he2' : e2 = zfAppend (toZFList [gm, m]) env := (zfAppend_toZFList_cons [gm, m] env).symm
  have htr := hpF.2 2 [gm, m] rfl (fun w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; exact hw.elim (· ▸ hgm) (· ▸ hm))
    (nM 0) (sM 2 hz)
  rw [← he2'] at htr
  rw [htr, nth0, sh2 hz, sh1 hz]

/-- Reflection theorem for `iteratesMH`. -/
theorem iteratesMH_reflection
    {isF : ZFSet.{u} → ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hF : ∀ k f g : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ isF (k x) lClass (f x) (g x))
        (fun i x ↦ isF (k x) (lSet i : ZFClass.{u}) (f x) (g x)))
    (q v n g z : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ iteratesMH lClass (isF (q x) lClass) (v x) (n x) (g x) (z x))
      (fun i x ↦ iteratesMH (lSet i : ZFClass.{u}) (isF (q x) (lSet i : ZFClass.{u}))
        (v x) (n x) (g x) (z x)) := by
  simp only [iteratesMH_iff']
  refine isNatCase_reflection
    (isB := fun p M m u ↦ ∃ gm ∈ M, isFunApply M (g p) m gm ∧ isF (q p) M gm u)
    (fun k f₁ f₂ ↦ ?_) id v n z
  exact reflects_exists (reflects_and (isFunApply_reflection _ _ _) (hF _ _ _))

/-- Internalized `mIsRecfun` formula using a shifted ternary builder `pMH`. -/
@[irreducible] noncomputable def mIsRecfunFm
    (pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}) (r a f : ZFSet.{u}) : ZFSet.{u} :=
  zfForall (zfIff (zfMember (zfNat 0) (shiftVar 1 f))
    (zfExists (zfExists (zfExists (zfExists (zfExists (zfExists
      (zfAnd (pairFm (zfNat 5) (zfNat 4) (zfNat 6))
      (zfAnd (pairFm (zfNat 5) (shiftVar 7 a) (zfNat 3))
      (zfAnd (upairFm (zfNat 5) (zfNat 5) (zfNat 2))
      (zfAnd (preImageFm (shiftVar 7 r) (zfNat 2) (zfNat 1))
      (zfAnd (restrictionFm (shiftVar 7 f) (zfNat 1) (zfNat 0))
      (zfAnd (zfMember (zfNat 3) (shiftVar 7 r))
      (pMH 7 (zfNat 5) (zfNat 0) (zfNat 4)))))))))))))))

private lemma mIsRecfunBody_mem_zfFormula
    {pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hP : pMH 7 (zfNat 5) (zfNat 0) (zfNat 4) ∈ zfFormula)
    (hr : r ∈ omega) (ha : a ∈ omega) (hf : f ∈ omega) :
    zfAnd (pairFm (zfNat 5) (zfNat 4) (zfNat 6))
      (zfAnd (pairFm (zfNat 5) (shiftVar 7 a) (zfNat 3))
      (zfAnd (upairFm (zfNat 5) (zfNat 5) (zfNat 2))
      (zfAnd (preImageFm (shiftVar 7 r) (zfNat 2) (zfNat 1))
      (zfAnd (restrictionFm (shiftVar 7 f) (zfNat 1) (zfNat 0))
      (zfAnd (zfMember (zfNat 3) (shiftVar 7 r))
      (pMH 7 (zfNat 5) (zfNat 0) (zfNat 4))))))) ∈ zfFormula :=
  andF (pairFm_mem_zfFormula (nM 5) (nM 4) (nM 6))
    (andF (pairFm_mem_zfFormula (nM 5) (sM 7 ha) (nM 3))
    (andF (upairFm_mem_zfFormula (nM 5) (nM 5) (nM 2))
    (andF (preImageFm_mem_zfFormula (sM 7 hr) (nM 2) (nM 1))
    (andF (restrictionFm_mem_zfFormula (sM 7 hf) (nM 1) (nM 0))
    (andF (memF (nM 3) (sM 7 hr)) hP)))))

/-- Formula membership for `mIsRecfunFm`. -/
theorem mIsRecfunFm_mem_zfFormula {pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hpMH : ∀ k x y z, x ∈ omega → y ∈ omega → z ∈ omega → pMH k x y z ∈ zfFormula)
    (hr : r ∈ omega) (ha : a ∈ omega) (hf : f ∈ omega) : mIsRecfunFm pMH r a f ∈ zfFormula := by
  have hP := hpMH 7 (zfNat 5) (zfNat 0) (zfNat 4) (nM 5) (nM 0) (nM 4)
  rw [mIsRecfunFm]
  exact allF (iffF (memF (nM 0) (sM 1 hf))
    (exF (exF (exF (exF (exF (exF (mIsRecfunBody_mem_zfFormula hP hr ha hf))))))))

/-- Satisfaction equivalence for `mIsRecfunFm`. -/
theorem sats_mIsRecfunFm_iff {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (hpMH : Tracks3 A₀ env MH pMH)
    (hr : r ∈ omega) (ha : a ∈ omega) (hf : f ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (mIsRecfunFm pMH r a f) env ↔
      mIsRecfun (A₀ : ZFClass.{u}) MH (zfNth r env) (zfNth a env) (zfNth f env) := by
  rw [mIsRecfunFm, mIsRecfun_iff']
  have hP := hpMH.1 7 (zfNat 5) (zfNat 0) (zfNat 4) (nM 5) (nM 0) (nM 4)
  have hB := mIsRecfunBody_mem_zfFormula hP hr ha hf
  have hAll := exF (exF (exF (exF (exF (exF hB)))))
  refine (sats_forall_rule (iffF (memF (nM 0) (sM 1 hf)) hAll) henv fun z hz ↦ ?_).symm
  let ez := zfCons z env
  have hez : ez ∈ zfList A₀ := cM hz henv
  rw [sats_iff_iff (memF (nM 0) (sM 1 hf)) hAll hez,
    sats_member_iff (nM 0) (sM 1 hf) hez, nth0, sh1 hf]
  refine iff_congr Iff.rfl ?_
  rw [Iff.comm, sats_exists_iff (exF (exF (exF (exF (exF hB))))) hez]
  refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
  rw [sats_exists_iff (exF (exF (exF (exF hB)))) (cM hx hez)]
  refine exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
  rw [sats_exists_iff (exF (exF (exF hB))) (cM hy (cM hx hez))]
  refine exists_congr fun xa ↦ and_congr_right fun hxa ↦ ?_
  rw [sats_exists_iff (exF (exF hB)) (cM hxa (cM hy (cM hx hez)))]
  refine exists_congr fun sx ↦ and_congr_right fun hsx ↦ ?_
  rw [sats_exists_iff (exF hB) (cM hsx (cM hxa (cM hy (cM hx hez))))]
  refine exists_congr fun r_sx ↦ and_congr_right fun hrsx ↦ ?_
  rw [sats_exists_iff hB (cM hrsx (cM hsx (cM hxa (cM hy (cM hx hez)))))]
  refine exists_congr fun f_r_sx ↦ and_congr_right fun hfrsx ↦ ?_
  let e7 := zfCons f_r_sx (zfCons r_sx (zfCons sx (zfCons xa (zfCons y (zfCons x ez)))))
  have he7 : e7 ∈ zfList A₀ := cM hfrsx (cM hrsx (cM hsx (cM hxa (cM hy (cM hx hez)))))
  have he7' : e7 = zfAppend (toZFList [f_r_sx, r_sx, sx, xa, y, x, z]) env :=
    (zfAppend_toZFList_cons [f_r_sx, r_sx, sx, xa, y, x, z] env).symm
  have h7 := hpMH.2 7 [f_r_sx, r_sx, sx, xa, y, x, z] rfl (fun w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
    (nM 5) (nM 0) (nM 4)
  rw [← he7'] at h7
  simp only [e7, ez, nth0, nth1, nth2, nth3, nth4, nth5] at h7
  have hF1 := pairFm_mem_zfFormula (nM 5) (nM 4) (nM 6)
  have hF2 := pairFm_mem_zfFormula (nM 5) (sM 7 ha) (nM 3)
  have hF3 := upairFm_mem_zfFormula (nM 5) (nM 5) (nM 2)
  have hF4 := preImageFm_mem_zfFormula (sM 7 hr) (nM 2) (nM 1)
  have hF5 := restrictionFm_mem_zfFormula (sM 7 hf) (nM 1) (nM 0)
  have hF6 := memF (nM 3) (sM 7 hr)
  rw [sats_and_iff hF1 (andF hF2 (andF hF3 (andF hF4 (andF hF5 (andF hF6 hP))))) he7,
    sats_and_iff hF2 (andF hF3 (andF hF4 (andF hF5 (andF hF6 hP)))) he7,
    sats_and_iff hF3 (andF hF4 (andF hF5 (andF hF6 hP))) he7,
    sats_and_iff hF4 (andF hF5 (andF hF6 hP)) he7,
    sats_and_iff hF5 (andF hF6 hP) he7,
    sats_and_iff hF6 hP he7,
    sats_pairFm_iff (nM 5) (nM 4) (nM 6) he7,
    sats_pairFm_iff (nM 5) (sM 7 ha) (nM 3) he7,
    sats_upairFm_iff (nM 5) (nM 5) (nM 2) he7,
    sats_preImageFm_iff (sM 7 hr) (nM 2) (nM 1) he7,
    sats_restrictionFm_iff (sM 7 hf) (nM 1) (nM 0) he7,
    sats_member_iff (nM 3) (sM 7 hr) he7]
  simp only [e7, ez, nth0, nth1, nth2, nth3, nth4, nth5, nth6, sh7 ha, sh6 ha, sh5 ha, sh4 ha,
    sh3 ha, sh2 ha, sh1 ha, sh7 hr, sh6 hr, sh5 hr, sh4 hr, sh3 hr, sh2 hr, sh1 hr,
    sh7 hf, sh6 hf, sh5 hf, sh4 hf, sh3 hf, sh2 hf, sh1 hf]
  rw [h7]

/-- Reflection theorem for `mIsRecfun`. -/
theorem mIsRecfun_reflection
    {MH : ZFSet.{u} → ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hMH : ∀ k f₁ f₂ f₃ : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ MH (k x) lClass (f₁ x) (f₂ x) (f₃ x))
        (fun i x ↦ MH (k x) (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x)))
    (q r a f : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ mIsRecfun lClass (MH (q x) lClass) (r x) (a x) (f x))
      (fun i x ↦ mIsRecfun (lSet i : ZFClass.{u}) (MH (q x) (lSet i : ZFClass.{u}))
        (r x) (a x) (f x)) := by
  simp only [mIsRecfun_iff']
  refine reflects_forall (reflects_iff (reflects_id _) ?_)
  iterate 6 refine reflects_exists ?_
  exact reflects_and (isPair_reflection _ _ _) (reflects_and (isPair_reflection _ _ _)
    (reflects_and (isUpair_reflection _ _ _) (reflects_and (isPreImage_reflection _ _ _)
    (reflects_and (isRestriction_reflection _ _ _) (reflects_and (reflects_id _)
    (hMH _ _ _ _))))))

/-- Internalized `isWfrec` formula using a shifted ternary builder `pMH`. -/
@[irreducible] noncomputable def isWfrecFm (pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (r a z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfAnd (mIsRecfunFm (fun k ↦ pMH (k + 1)) (shiftVar 1 r) (shiftVar 1 a) (zfNat 0))
    (pMH 1 (shiftVar 1 a) (zfNat 0) (shiftVar 1 z)))

/-- Formula membership for `isWfrecFm`. -/
theorem isWfrecFm_mem_zfFormula {pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hpMH : ∀ k x y z, x ∈ omega → y ∈ omega → z ∈ omega → pMH k x y z ∈ zfFormula)
    (hr : r ∈ omega) (ha : a ∈ omega) (hz : z ∈ omega) : isWfrecFm pMH r a z ∈ zfFormula := by
  rw [isWfrecFm]
  exact exF (andF (mIsRecfunFm_mem_zfFormula (fun k ↦ hpMH (k + 1))
    (sM 1 hr) (sM 1 ha) (nM 0)) (hpMH 1 (shiftVar 1 a) (zfNat 0) (shiftVar 1 z) (sM 1 ha)
    (nM 0) (sM 1 hz)))

/-- Satisfaction equivalence for `isWfrecFm`. -/
theorem sats_isWfrecFm_iff {MH : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    {pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (hpMH : Tracks3 A₀ env MH pMH)
    (hr : r ∈ omega) (ha : a ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (isWfrecFm pMH r a z) env ↔
      isWfrec (A₀ : ZFClass.{u}) MH (zfNth r env) (zfNth a env) (zfNth z env) := by
  rw [isWfrecFm, isWfrec_iff']
  have hM := mIsRecfunFm_mem_zfFormula (fun k ↦ hpMH.1 (k + 1)) (sM 1 hr) (sM 1 ha) (nM 0)
  have hP := hpMH.1 1 (shiftVar 1 a) (zfNat 0) (shiftVar 1 z) (sM 1 ha) (nM 0) (sM 1 hz)
  rw [Iff.comm, sats_exists_iff (andF hM hP) henv]
  refine exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
  let e1 := zfCons f env
  have he1 : e1 ∈ zfList A₀ := cM hf henv
  have he1' : e1 = zfAppend (toZFList [f]) env := (zfAppend_toZFList_cons [f] env).symm
  have hp1 := tracks3_prepend hpMH (d := 1) (ys := [f]) rfl fun w hw ↦
    (List.mem_singleton.mp hw) ▸ hf
  rw [← he1'] at hp1
  rw [sats_and_iff hM hP he1, sats_mIsRecfunFm_iff hp1 (sM 1 hr) (sM 1 ha) (nM 0) he1,
    nth0, sh1 hr, sh1 ha]
  refine and_congr_right fun _ ↦ ?_
  have h1 := hpMH.2 1 [f] rfl (fun w hw ↦ (List.mem_singleton.mp hw) ▸ hf)
    (sM 1 ha) (nM 0) (sM 1 hz)
  rw [← he1'] at h1
  rw [h1, nth0, sh1 ha, sh1 hz]

/-- Reflection theorem for `isWfrec`. -/
theorem isWfrec_reflection
    {MH : ZFSet.{u} → ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hMH : ∀ k f₁ f₂ f₃ : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ MH (k x) lClass (f₁ x) (f₂ x) (f₃ x))
        (fun i x ↦ MH (k x) (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x)))
    (q r a z : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isWfrec lClass (MH (q x) lClass) (r x) (a x) (z x))
      (fun i x ↦ isWfrec (lSet i : ZFClass.{u}) (MH (q x) (lSet i : ZFClass.{u}))
        (r x) (a x) (z x)) := by
  simp only [isWfrec_iff']
  exact reflects_exists (reflects_and
    (mIsRecfun_reflection hMH (fun x ↦ q x.pairFst) _ _ _) (hMH _ _ _ _))

/-- Internalized `isIterates` formula using a shifted binary builder `pF`. -/
@[irreducible] noncomputable def isIteratesFm (pF : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u})
    (v n z : ZFSet.{u}) : ZFSet.{u} :=
  zfExists (zfExists (zfAnd (successorFm (shiftVar 2 n) (zfNat 1))
    (zfAnd (memrelFm (zfNat 1) (zfNat 0)) (isWfrecFm (fun k x g w ↦
      iteratesMHFm (fun j ↦ pF (j + k + 2)) (shiftVar (k + 2) v) x g w)
      (zfNat 0) (shiftVar 2 n) (shiftVar 2 z)))))

/-- Formula membership for `isIteratesFm`. -/
theorem isIteratesFm_mem_zfFormula {pF : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hpF : ∀ k x y, x ∈ omega → y ∈ omega → pF k x y ∈ zfFormula)
    (hv : v ∈ omega) (hn : n ∈ omega) (hz : z ∈ omega) : isIteratesFm pF v n z ∈ zfFormula := by
  rw [isIteratesFm]
  exact exF (exF (andF (successorFm_mem_zfFormula (sM 2 hn) (nM 1))
    (andF (memrelFm_mem_zfFormula (nM 1) (nM 0))
      (isWfrecFm_mem_zfFormula (fun k x g w hx hg hw ↦
        iteratesMHFm_mem_zfFormula (fun j ↦ hpF (j + k + 2)) (sM (k + 2) hv) hx hg hw)
        (nM 0) (sM 2 hn) (sM 2 hz)))))

/-- Satisfaction equivalence for `isIteratesFm`. -/
theorem sats_isIteratesFm_iff {isF : ZFSet.{u} → ZFSet.{u} → Prop}
    {pF : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}} (hpF : Tracks2 A₀ env isF pF)
    (hv : v ∈ omega) (hn : n ∈ omega) (hz : z ∈ omega) (henv : env ∈ zfList A₀) :
    zfSats A₀ (isIteratesFm pF v n z) env ↔
      isIterates (A₀ : ZFClass.{u}) isF (zfNth v env) (zfNth n env) (zfNth z env) := by
  rw [isIteratesFm, isIterates_iff']
  have hS := successorFm_mem_zfFormula (sM 2 hn) (nM 1)
  have hM := memrelFm_mem_zfFormula (nM 1) (nM 0)
  have hW := isWfrecFm_mem_zfFormula (fun k x g w hx hg hw ↦
      iteratesMHFm_mem_zfFormula (fun j ↦ hpF.1 (j + k + 2)) (sM (k + 2) hv) hx hg hw)
    (nM 0) (sM 2 hn) (sM 2 hz)
  rw [Iff.comm, sats_exists_iff (exF (andF hS (andF hM hW))) henv]
  refine exists_congr fun sn ↦ and_congr_right fun hsn ↦ ?_
  rw [sats_exists_iff (andF hS (andF hM hW)) (cM hsn henv)]
  refine exists_congr fun msn ↦ and_congr_right fun hmsn ↦ ?_
  let e2 := zfCons msn (zfCons sn env)
  have he2 : e2 ∈ zfList A₀ := cM hmsn (cM hsn henv)
  have he2' : e2 = zfAppend (toZFList [msn, sn]) env := (zfAppend_toZFList_cons [msn, sn] env).symm
  rw [sats_and_iff hS (andF hM hW) he2, sats_successorFm_iff (sM 2 hn) (nM 1) he2,
    sats_and_iff hM hW he2, sats_memrelFm_iff (nM 1) (nM 0) he2]
  simp only [e2, nth0, nth1, sh2 hn, sh1 hn]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hp2 : Tracks2 A₀ e2 isF (fun k ↦ pF (k + 2)) := by
    simpa [he2'] using tracks2_prepend hpF (d := 2) (ys := [msn, sn]) rfl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro w (rfl | rfl) <;> assumption)
  have hpMH : Tracks3 A₀ e2 (iteratesMH (A₀ : ZFClass.{u}) isF (zfNth v env))
      (fun k x g w ↦ iteratesMHFm (fun j ↦ pF (j + k + 2)) (shiftVar (k + 2) v) x g w) := by
    refine ⟨fun k x g w hx hg hw ↦ iteratesMHFm_mem_zfFormula (fun j ↦ hpF.1 (j + k + 2))
        (sM (k + 2) hv) hx hg hw, fun k xs x g w hxs hxsm hx hg hw ↦ ?_⟩
    have hpk : Tracks2 A₀ (zfAppend (toZFList xs) e2) isF (fun j ↦ pF (j + k + 2)) :=
      tracks2_prepend hp2 hxs hxsm
    have hv_eq : zfNth (shiftVar (k + 2) v) (zfAppend (toZFList xs) e2) = zfNth v env := by
      rw [← shiftVar_add k 2 v, zfNth_shiftVar_append hxs (sM 2 hv) e2, sh2 hv, sh1 hv]
    rw [sats_iteratesMHFm_iff hpk (sM (k + 2) hv) hx hg hw
      (zfAppend_mem_zfList (toZFList_mem_zfList hxsm) he2), hv_eq]
  rw [sats_isWfrecFm_iff hpMH (nM 0) (sM 2 hn) (sM 2 hz) he2, nth0, sh2 hn, sh1 hn, sh2 hz, sh1 hz]

/-- Reflection theorem for `isIterates`. -/
theorem isIterates_reflection
    {isF : ZFSet.{u} → ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hF : ∀ k f g : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ isF (k x) lClass (f x) (g x))
        (fun i x ↦ isF (k x) (lSet i : ZFClass.{u}) (f x) (g x)))
    (q v n z : ZFSet.{u} → ZFSet.{u}) :
    Reflects (fun x ↦ isIterates lClass (isF (q x) lClass) (v x) (n x) (z x))
      (fun i x ↦ isIterates (lSet i : ZFClass.{u}) (isF (q x) (lSet i : ZFClass.{u}))
        (v x) (n x) (z x)) := by
  simp only [isIterates_iff']
  refine reflects_exists (reflects_exists (reflects_and (isSuccessor_reflection _ _)
    (reflects_and (isMemrel_reflection _ _) ?_)))
  exact isWfrec_reflection
    (MH := fun p M ↦ iteratesMH M (isF (q p) M) (v p))
    (fun k f₁ f₂ f₃ ↦ iteratesMH_reflection hF _ (fun x ↦ v (k x)) f₁ f₂ f₃)
    (fun x ↦ x.pairFst.pairFst) _ _ _

end DatatypeFormulas

/-! ### 3. Generic separation and strong-replacement schemata in `L` -/

section LReplacementCombinators

/-- Strong replacement in `lClass` from reflection and internalized formula witnesses over extra
parameters `ps`. -/
theorem strongReplacement_of_reflects_sats {P : ZFSet.{u} → ZFSet.{u} → Prop}
    {Q : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hRefl : ∀ A : ZFSet.{u}, A ∈ lClass →
      Reflects (fun b ↦ ∃ x ∈ lClass, x ∈ A ∧ P x b)
        (fun i b ↦ ∃ x ∈ lSet i, x ∈ A ∧ Q i x b))
    (ps : List ZFSet.{u}) (hps : ∀ a ∈ ps, a ∈ lClass)
    (phi : ZFSet.{u}) (hphi : phi ∈ zfFormula)
    (hSat : ∀ j : ZFSet.{u}, j.IsOrdinal → ∀ A ∈ lSet j, (∀ a ∈ ps, a ∈ lSet j) →
      ∀ b ∈ lSet j, ∀ x ∈ lSet j,
        Q j x b ↔ zfSats (lSet j) phi (zfCons x (zfCons b (zfCons A (toZFList ps))))) :
    StrongReplacementAx lClass P := by
  refine strongReplacementAx_of_replacement_of_separation (replacement_lClass P) fun A hA ↦ ?_
  refine separation_of_reflects_sats (hRefl A hA) (A :: ps)
    (fun a ha ↦ (List.mem_cons.mp ha).elim (· ▸ hA) (hps a)) fun j hj hm ↦ ?_
  have hAj : A ∈ lSet j := hm A (by simp)
  have hpsj : ∀ a ∈ ps, a ∈ lSet j := fun a ha ↦ hm a (by simp [ha])
  refine ⟨zfExists (zfAnd (zfMember (zfNat 0) (zfNat 2)) phi),
    exF (andF (memF (nM 0) (nM 2)) hphi), zfCons A (toZFList ps),
    cM hAj (toZFList_mem_zfList hpsj), fun b hb ↦ ?_⟩
  rw [Iff.comm, sats_exists_iff (andF (memF (nM 0) (nM 2)) hphi)
    (cM hb (cM hAj (toZFList_mem_zfList hpsj)))]
  refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
  let he := zfCons x (zfCons b (zfCons A (toZFList ps)))
  have hmem : he ∈ zfList (lSet j) := cM hx (cM hb (cM hAj (toZFList_mem_zfList hpsj)))
  rw [sats_and_iff (memF (nM 0) (nM 2)) hphi hmem,
    sats_member_iff (nM 0) (nM 2) hmem, nth0, nth2, nth1, nth0, hSat j hj A hAj hpsj b hb x hx]

/-- Generic `wfrecReplacement` theorem for any reflected & tracked body `MH` in `lClass`. -/
theorem wfrecReplacement_lClass
    {MH : ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hRefl : ∀ f₁ f₂ f₃ : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ MH lClass (f₁ x) (f₂ x) (f₃ x))
        (fun i x ↦ MH (lSet i : ZFClass.{u}) (f₁ x) (f₂ x) (f₃ x)))
    {r : ZFSet.{u}} (hr : r ∈ lClass) (ps : List ZFSet.{u}) (hps : ∀ a ∈ ps, a ∈ lClass)
    {pMH : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hpMH : ∀ j : ZFSet.{u}, j.IsOrdinal → (∀ a ∈ ps, a ∈ lSet j) →
      Tracks3 (lSet j) (toZFList ps) (MH (lSet j : ZFClass.{u})) pMH) :
    wfrecReplacement lClass (MH lClass) r := by
  obtain ⟨j₀, hj₀, hpsj₀⟩ := exists_lSet_of_list_mem_lClass hps
  have htr0 := (hpMH j₀ hj₀ hpsj₀).1
  refine strongReplacement_of_reflects_sats
    (P := fun x z ↦ ∃ y ∈ lClass, isPair lClass x y z ∧ isWfrec lClass (MH lClass) r x y)
    (Q := fun i x z ↦ ∃ y ∈ lSet i, isPair (lSet i : ZFClass.{u}) x y z ∧
      isWfrec (lSet i : ZFClass.{u}) (MH (lSet i : ZFClass.{u})) r x y)
    (fun A _ ↦ refl_ex_mem (reflects_exists (reflects_and (isPair_reflection _ _ _)
      (isWfrec_reflection (MH := fun _ ↦ MH) (fun _ ↦ hRefl) id _ _ _))))
    (r :: ps) (fun a ha ↦ (List.mem_cons.mp ha).elim (· ▸ hr) (hps a))
    (zfExists (zfAnd (pairFm (zfNat 1) (zfNat 0) (zfNat 2))
      (isWfrecFm (fun k ↦ pMH (k + 5)) (zfNat 4) (zfNat 1) (zfNat 0))))
    (exF (andF (pairFm_mem_zfFormula (nM 1) (nM 0) (nM 2))
      (isWfrecFm_mem_zfFormula (fun k ↦ htr0 (k + 5)) (nM 4) (nM 1) (nM 0))))
    fun j hj A hAj hrps b hb x hx ↦ ?_
  have hrj : r ∈ lSet j := hrps r (by simp)
  have hpsj : ∀ a ∈ ps, a ∈ lSet j := fun a ha ↦ hrps a (by simp [ha])
  have hP := pairFm_mem_zfFormula (nM 1) (nM 0) (nM 2)
  have hW := isWfrecFm_mem_zfFormula (fun k ↦ htr0 (k + 5)) (nM 4) (nM 1) (nM 0)
  have he4 : zfCons x (zfCons b (zfCons A (toZFList (r :: ps)))) ∈ zfList (lSet j) :=
    cM hx (cM hb (cM hAj (cM hrj (toZFList_mem_zfList hpsj))))
  rw [Iff.comm, sats_exists_iff (andF hP hW) he4]
  refine exists_congr fun y ↦ and_congr_right fun hy ↦ ?_
  let e5 := zfCons y (zfCons x (zfCons b (zfCons A (toZFList (r :: ps)))))
  have he5 : e5 ∈ zfList (lSet j) := cM hy he4
  have he5' : e5 = zfAppend (toZFList [y, x, b, A, r]) (toZFList ps) :=
    (zfAppend_toZFList_cons [y, x, b, A, r] (toZFList ps)).symm
  have hp5 : Tracks3 (lSet j) e5 (MH (lSet j : ZFClass.{u})) (fun k ↦ pMH (k + 5)) := by
    rw [he5']
    exact tracks3_prepend (hpMH j hj hpsj) (d := 5) (ys := [y, x, b, A, r]) rfl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro w (rfl | rfl | rfl | rfl | rfl) <;> assumption)
  rw [sats_and_iff hP hW he5, sats_pairFm_iff (nM 1) (nM 0) (nM 2) he5,
    sats_isWfrecFm_iff hp5 (nM 4) (nM 1) (nM 0) he5]
  simp [e5]

/-- Generic `iteratesReplacement` theorem for any reflected & tracked relation `isF` in `lClass`. -/
theorem iteratesReplacement_lClass
    {isF : ZFClass.{u} → ZFSet.{u} → ZFSet.{u} → Prop}
    (hRefl : ∀ f g : ZFSet.{u} → ZFSet.{u},
      Reflects (fun x ↦ isF lClass (f x) (g x))
        (fun i x ↦ isF (lSet i : ZFClass.{u}) (f x) (g x)))
    {v : ZFSet.{u}} (hv : v ∈ lClass) (ps : List ZFSet.{u}) (hps : ∀ a ∈ ps, a ∈ lClass)
    {pF : ℕ → ZFSet.{u} → ZFSet.{u} → ZFSet.{u}}
    (hpF : ∀ j : ZFSet.{u}, j.IsOrdinal → (∀ a ∈ ps, a ∈ lSet j) →
      Tracks2 (lSet j) (toZFList ps) (isF (lSet j : ZFClass.{u})) pF) :
    iteratesReplacement lClass (isF lClass) v := by
  intro n hnL _
  have hr : zfMemrel (zfSucc n) ∈ lClass := zfMemrel_mem (succ_mem hnL)
  refine wfrecReplacement_lClass (MH := fun M ↦ iteratesMH M (isF M) v)
    (fun f₁ f₂ f₃ ↦ iteratesMH_reflection (isF := fun _ ↦ isF) (fun _ ↦ hRefl) id _ f₁ f₂ f₃)
    hr (v :: ps) (fun a ha ↦ (List.mem_cons.mp ha).elim (· ▸ hv) (hps a))
    (pMH := fun k x g z ↦ iteratesMHFm (fun m ↦ pF (m + k + 1)) (zfNat k) x g z)
    fun j hj hvps ↦ ?_
  have hvj : v ∈ lSet j := hvps v (by simp)
  have hpsj : ∀ a ∈ ps, a ∈ lSet j := fun a ha ↦ hvps a (by simp [ha])
  have htrF := hpF j hj hpsj
  have hp1 : Tracks2 (lSet j) (toZFList (v :: ps)) (isF (lSet j : ZFClass.{u}))
      (fun m ↦ pF (m + 1)) := by
    have heq : toZFList (v :: ps) = zfAppend (toZFList [v]) (toZFList ps) := by
      rw [toZFList_cons, zfAppend_toZFList_cons]; rfl
    rw [heq]
    exact tracks2_prepend htrF (d := 1) (ys := [v]) rfl fun w hw ↦ (List.mem_singleton.mp hw) ▸ hvj
  refine ⟨fun k x g z hx hg hz ↦ iteratesMHFm_mem_zfFormula (fun m a b ha hb ↦
      htrF.1 (m + k + 1) a b ha hb) (nM k) hx hg hz,
    fun k xs x g z hxs hxsm hx hg hz ↦ ?_⟩
  let e := zfAppend (toZFList xs) (toZFList (v :: ps))
  have he : e ∈ zfList (lSet j) :=
    zfAppend_mem_zfList (toZFList_mem_zfList hxsm) (toZFList_mem_zfList hvps)
  have hpk : Tracks2 (lSet j) e (isF (lSet j : ZFClass.{u})) (fun m ↦ pF (m + k + 1)) :=
    tracks2_prepend hp1 hxs hxsm
  have hvk : zfNth (zfNat k) e = v := by
    dsimp only [e]
    rw [← shiftVar_zfNat_zero k, zfNth_shiftVar_append hxs (nM 0) (toZFList (v :: ps)),
      toZFList_cons, nth0]
  rw [sats_iteratesMHFm_iff hpk (nM k) hx hg hz he, hvk]

end LReplacementCombinators

end Papers.arxiv_2104_12674

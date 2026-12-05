module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2105_00188.Carriers
public import Papers.arxiv_2105_00188.LRMultisemigroup
public import Papers.arxiv_2105_00188.PowersetQuantale

/-!
# Higher-Dimensional Examples: $\Delta$-Sets and Category Nerves

This module formalizes the first part of Section 9's higher-dimensional examples from Uli
Fahrenberg, Christian Johnsen, Georg Struth, and Krzysztof Ziemiański, *$\ell r$-Multisemigroups
and Modal Convolution Algebras* (`arXiv:2105.00188v1`), under standard Lean axioms:

1. **Presimplicial sets ($\Delta$-sets)**: `PresimplicialSet`, iterated prefix and suffix face maps
   `initFace` ($s_i$) and `termFace` ($t_i$), the commutation identity `termFace_initFace`, and the
   graded $\ell r$-multisemigroup `TotalSimplex K`.
2. **Counterexamples**: the truncated presimplicial set `truncatedPresimplicial` witnessing failure
   of partiality (`exists_totalSimplex_not_isPartialOp`) and locality
   (`exists_totalSimplex_not_isLRLocal`) in general.
3. **Category nerves**: `CategoryNerve C` (`NervePath`, `NerveSimplex`) yielding a partial local
   $\ell r$-multisemigroup `categoryNerveLocalLRMultisemigroup` (`isPartialOp_categoryNerve`,
   `isLRLocal_categoryNerve`) whose composition is path concatenation.

Simplices with interfaces (`Int(K)`) are formalized in `SimplicialInterfaceExamples`.

## Main declarations

- `Papers.arxiv_2105_00188.PresimplicialSet`, `PresimplicialSet.initFace`,
  `PresimplicialSet.termFace`, `PresimplicialSet.termFace_initFace`.
- `Papers.arxiv_2105_00188.TotalSimplex`, `TotalSimplex.instLRMultisemigroup`,
  `exists_totalSimplex_not_isPartialOp`, `exists_totalSimplex_not_isLRLocal`.
- `Papers.arxiv_2105_00188.NervePath`, `NerveSimplex`, `CategoryNerve`,
  `TotalSimplex.mem_mcomp_categoryNerve_iff`, `isPartialOp_categoryNerve`,
  `isLRLocal_categoryNerve`, `categoryNerveLocalLRMultisemigroup`.

## Source correspondence

- `chantale.tex` (`arXiv:2105.00188v1`):
  - Section 9: Example ($\Delta$-sets, lines 2310–2351).

## Formalization Notes

None in this module; see `Papers/arxiv_2105_00188/README.md`.
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open LRMultimagma (leftMap rightMap)

universe u v

/-! ### 1. Presimplicial Sets ($\Delta$-Sets) -/

/-- A presimplicial set ($\Delta$-set) `K`: a graded family `simplex : ℕ → Type u` with face maps
`d_i : K_{n+1} → K_n` (`i : Fin (n + 2)`) satisfying `d_i ∘ d_{j+1} = d_j ∘ d_i` for `i ≤ j`. -/
structure PresimplicialSet : Type (u + 1) where
  /-- Type of `n`-simplices `K_n`. -/
  simplex : ℕ → Type u
  /-- Face map `d_i : K_{n+1} → K_n` for `i : Fin (n + 2)`. -/
  face : ∀ {n : ℕ}, Fin (n + 2) → simplex (n + 1) → simplex n
  /-- Simplicial identity `d_i (d_{j+1} x) = d_j (d_i x)` for `i ≤ j`. -/
  face_face : ∀ {n : ℕ} {i j : Fin (n + 2)}, i ≤ j → ∀ x : simplex (n + 2),
    face i (face j.succ x) = face j (face i.castSucc x)

namespace PresimplicialSet

/-- Zeroth face map `d_0 : K_{n+1} → K_n`. -/
def faceZero (K : PresimplicialSet.{u}) {n : ℕ} (x : K.simplex (n + 1)) : K.simplex n :=
  K.face 0 x

lemma faceZero_def (K : PresimplicialSet.{u}) {n : ℕ} (x : K.simplex (n + 1)) :
    K.faceZero x = K.face 0 x := by rfl

/-- Last face map `d_{n+1} : K_{n+1} → K_n`. -/
def faceLast (K : PresimplicialSet.{u}) {n : ℕ} (x : K.simplex (n + 1)) : K.simplex n :=
  K.face (Fin.last (n + 1)) x

lemma faceLast_def (K : PresimplicialSet.{u}) {n : ℕ} (x : K.simplex (n + 1)) :
    K.faceLast x = K.face (Fin.last (n + 1)) x := by rfl

/-- Commutativity `d_0 ∘ d_{n+2} = d_{n+1} ∘ d_0` on `(n+2)`-simplices. -/
theorem faceZero_faceLast (K : PresimplicialSet.{u}) {n : ℕ} (x : K.simplex (n + 2)) :
    K.faceZero (K.faceLast x) = K.faceLast (K.faceZero x) := by
  exact K.face_face (Fin.zero_le (Fin.last (n + 1))) x

/-- Iterated prefix face map `s_i(x) = (d_{i+1} ∘ ... ∘ d_n)(x) ∈ K_i` for `i ≤ n`. -/
def initFace (K : PresimplicialSet.{u}) (i : ℕ) :
    ∀ {n : ℕ}, i ≤ n → K.simplex n → K.simplex i
  | 0, hi, x => (Nat.eq_zero_of_le_zero hi) ▸ x
  | n + 1, hi, x =>
    if h : i = n + 1 then h ▸ x
    else K.initFace i (Nat.le_of_lt_succ (lt_of_le_of_ne hi h)) (K.faceLast x)

@[simp]
theorem initFace_self (K : PresimplicialSet.{u}) {n : ℕ} (hi : n ≤ n) (x : K.simplex n) :
    K.initFace n hi x = x := by
  cases n <;> simp [initFace]

theorem initFace_faceLast (K : PresimplicialSet.{u}) {i n : ℕ} (h : i ≤ n)
    (x : K.simplex (n + 1)) :
    K.initFace i (Nat.le_succ_of_le h) x = K.initFace i h (K.faceLast x) := by
  have hne : i ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp [initFace, hne]

lemma initFace_cast (K : PresimplicialSet.{u}) {i m n : ℕ} (h : m = n)
    (hm : i ≤ m) (x : K.simplex m) :
    K.initFace i (h ▸ hm) (h ▸ x) = K.initFace i hm x := by
  subst h; rfl

lemma initFace_heq (K : PresimplicialSet.{u}) {i₁ i₂ n₁ n₂ : ℕ}
    (hi : i₁ = i₂) (hn : n₁ = n₂) (h₁ : i₁ ≤ n₁) (h₂ : i₂ ≤ n₂)
    (x₁ : K.simplex n₁) (x₂ : K.simplex n₂) (hx : HEq x₁ x₂) :
    HEq (K.initFace i₁ h₁ x₁) (K.initFace i₂ h₂ x₂) := by
  subst hi; subst hn; cases eq_of_heq hx; exact HEq.rfl

/-- Transitivity `s_j (s_i x) = s_j x` for `j ≤ i ≤ n`. -/
theorem initFace_initFace (K : PresimplicialSet.{u}) {j i n : ℕ} (hj : j ≤ i) (hi : i ≤ n)
    (x : K.simplex n) :
    K.initFace j hj (K.initFace i hi x) = K.initFace j (hj.trans hi) x := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simp
  | succ n ih =>
    by_cases hin : i = n + 1
    · subst hin; simp
    · have hi' : i ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hi hin)
      rw [K.initFace_faceLast hi' x, K.initFace_faceLast (hj.trans hi') x]
      exact ih hi' (K.faceLast x)

/-- Iterated prefix drop `(d_0 ∘ d_1 ∘ ... ∘ d_{m-1})(x) : K_k` for `x : K_{k + m}`. -/
def termDrop (K : PresimplicialSet.{u}) :
    ∀ (m : ℕ) {k : ℕ}, K.simplex (k + m) → K.simplex k
  | 0, _, x => x
  | m + 1, k, x => K.termDrop m (K.face (n := k + m) ⟨m, by omega⟩ x)

/-- Iterated suffix face map `t_i(x) = (d_0 ∘ d_1 ∘ ... ∘ d_{n-i-1})(x) ∈ K_i` for `i ≤ n`. -/
def termFace (K : PresimplicialSet.{u}) (i : ℕ) {n : ℕ} (hi : i ≤ n) (x : K.simplex n) :
    K.simplex i :=
  K.termDrop (n - i) ((Nat.add_sub_of_le hi).symm ▸ x)

lemma termFace_def (K : PresimplicialSet.{u}) (i : ℕ) {n : ℕ} (hi : i ≤ n) (x : K.simplex n) :
    K.termFace i hi x = K.termDrop (n - i) ((Nat.add_sub_of_le hi).symm ▸ x) := by rfl

private def iterFaceZero (K : PresimplicialSet.{u}) :
    ∀ (m : ℕ) {k : ℕ}, K.simplex (k + m) → K.simplex k
  | 0, _, x => x
  | m + 1, _, x => K.iterFaceZero m (K.faceZero x)

private lemma iterFaceZero_heq (K : PresimplicialSet.{u}) {k₁ k₂ m₁ m₂ : ℕ}
    (hk : k₁ = k₂) (hm : m₁ = m₂) (x₁ : K.simplex (k₁ + m₁)) (x₂ : K.simplex (k₂ + m₂))
    (hx : HEq x₁ x₂) : HEq (K.iterFaceZero m₁ x₁) (K.iterFaceZero m₂ x₂) := by
  subst hk; subst hm; cases eq_of_heq hx; exact HEq.rfl

private lemma faceZero_heq (K : PresimplicialSet.{u}) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (x₁ : K.simplex (m₁ + 1)) (x₂ : K.simplex (m₂ + 1)) (hx : HEq x₁ x₂) :
    HEq (K.faceZero x₁) (K.faceZero x₂) := by
  subst hm; cases eq_of_heq hx; exact HEq.rfl

private lemma iterFaceZero_face_eq (K : PresimplicialSet.{u}) :
    ∀ (r : ℕ) {k : ℕ} (x : K.simplex (k + (r + 1))),
      K.iterFaceZero r (K.face (n := k + r) ⟨r, by omega⟩ x) = K.iterFaceZero (r + 1) x
  | 0, _, _ => rfl
  | r + 1, k, x => by
    have h0 : (0 : Fin (k + r + 2)) ≤ ⟨r, by omega⟩ := Fin.zero_le _
    have hface : K.faceZero (K.face (n := k + r + 1) ⟨r + 1, by omega⟩ x) =
        K.face (n := k + r) ⟨r, by omega⟩ (K.faceZero x) := by
      simpa [faceZero] using K.face_face h0 x
    change K.iterFaceZero r (K.faceZero (K.face (n := k + r + 1) ⟨r + 1, by omega⟩ x)) =
      K.iterFaceZero (r + 1) (K.faceZero x)
    rw [hface]
    exact K.iterFaceZero_face_eq r (K.faceZero x)

private lemma termDrop_eq_iterFaceZero (K : PresimplicialSet.{u}) :
    ∀ (m : ℕ) {k : ℕ} (x : K.simplex (k + m)), K.termDrop m x = K.iterFaceZero m x
  | 0, _, _ => rfl
  | m + 1, _, x => by rw [termDrop, K.termDrop_eq_iterFaceZero m, K.iterFaceZero_face_eq m x]

private lemma iterFaceZero_add (K : PresimplicialSet.{u}) :
    ∀ (a b : ℕ) {k : ℕ} (x : K.simplex (k + a + b)),
      K.iterFaceZero a (K.iterFaceZero b x) =
        K.iterFaceZero (a + b) ((Nat.add_assoc k a b).symm ▸ x)
  | _, 0, _, _ => rfl
  | a, b + 1, k, x =>
    (K.iterFaceZero_add a b (K.faceZero x)).trans (eq_of_heq (K.iterFaceZero_heq rfl rfl _ _
      ((eqRec_heq _ _).trans (K.faceZero_heq (Nat.add_assoc k a b) x _ (eqRec_heq _ _).symm))))

private lemma iterFaceZero_comp (K : PresimplicialSet.{u}) {j a b n₁ n₂ : ℕ}
    (h₁ : n₁ = j + a) (h₂ : n₂ = n₁ + b) (h₃ : n₂ = j + (a + b)) (x : K.simplex n₂) :
    K.iterFaceZero a (h₁ ▸ K.iterFaceZero b (h₂ ▸ x)) = K.iterFaceZero (a + b) (h₃ ▸ x) := by
  subst h₁; subst h₂
  exact (K.iterFaceZero_add a b x).trans (eq_of_heq (K.iterFaceZero_heq rfl rfl _ _
    ((eqRec_heq _ _).trans (eqRec_heq _ _).symm)))

private lemma iterFaceZero_faceLast_heq (K : PresimplicialSet.{u}) :
    ∀ (m : ℕ) {k : ℕ} (x₁ : K.simplex (k + m + 1)) (x₂ : K.simplex ((k + 1) + m)),
      HEq x₁ x₂ → HEq (K.iterFaceZero m (K.faceLast x₁)) (K.faceLast (K.iterFaceZero m x₂))
  | 0, _, _, _, hx => by cases eq_of_heq hx; exact HEq.rfl
  | m + 1, k, x₁, x₂, hx => by
    change HEq (K.iterFaceZero m (K.faceZero (K.faceLast x₁))) _
    rw [K.faceZero_faceLast x₁]
    exact K.iterFaceZero_faceLast_heq m (K.faceZero x₁) (K.faceZero x₂)
      (K.faceZero_heq (Nat.add_right_comm k m 1) x₁ x₂ hx)

private lemma iterFaceZero_faceLast_eq (K : PresimplicialSet.{u}) {j m n : ℕ}
    (hn : n = j + m) (hn1 : n + 1 = (j + 1) + m) (x : K.simplex (n + 1)) :
    K.iterFaceZero m (hn ▸ K.faceLast x) = K.faceLast (K.iterFaceZero m (hn1 ▸ x)) := by
  subst hn
  exact eq_of_heq (K.iterFaceZero_faceLast_heq m x (hn1 ▸ x) (eqRec_heq _ _).symm)

@[simp]
theorem termFace_self (K : PresimplicialSet.{u}) {n : ℕ} (hi : n ≤ n) (x : K.simplex n) :
    K.termFace n hi x = x := by
  simp only [termFace, termDrop_eq_iterFaceZero]
  exact eq_of_heq (K.iterFaceZero_heq rfl (Nat.sub_self n) _ x (eqRec_heq _ _))

lemma termFace_cast (K : PresimplicialSet.{u}) {i m n : ℕ} (h : m = n) (hm : i ≤ m)
    (x : K.simplex m) : K.termFace i (h ▸ hm) (h ▸ x) = K.termFace i hm x := by
  subst h; rfl

lemma termFace_heq (K : PresimplicialSet.{u}) {i₁ i₂ n₁ n₂ : ℕ} (hi : i₁ = i₂) (hn : n₁ = n₂)
    (h₁ : i₁ ≤ n₁) (h₂ : i₂ ≤ n₂) (x₁ : K.simplex n₁) (x₂ : K.simplex n₂) (hx : HEq x₁ x₂) :
    HEq (K.termFace i₁ h₁ x₁) (K.termFace i₂ h₂ x₂) := by
  subst hi; subst hn; cases eq_of_heq hx; exact HEq.rfl

theorem termFace_faceZero (K : PresimplicialSet.{u}) {i n : ℕ} (h : i ≤ n)
    (x : K.simplex (n + 1)) :
    K.termFace i (Nat.le_succ_of_le h) x = K.termFace i h (K.faceZero x) := by
  simp only [termFace, termDrop_eq_iterFaceZero]
  have h1 : n + 1 = i + ((n - i) + 1) :=
    (congrArg (· + 1) (Nat.add_sub_of_le h).symm).trans (Nat.add_assoc i (n - i) 1)
  refine eq_of_heq (.trans (K.iterFaceZero_heq rfl (Nat.succ_sub h) _ (h1 ▸ x)
    ((eqRec_heq _ _).trans (eqRec_heq _ _).symm)) ?_)
  change HEq (K.iterFaceZero (n - i) (K.faceZero (h1 ▸ x))) _
  exact K.iterFaceZero_heq rfl rfl _ _
    ((K.faceZero_heq (Nat.add_sub_of_le h) _ x (eqRec_heq _ _)).trans (eqRec_heq _ _).symm)

/-- Transitivity `t_j (t_i x) = t_j x` for `j ≤ i ≤ n`. -/
theorem termFace_termFace (K : PresimplicialSet.{u}) {j i n : ℕ} (hj : j ≤ i) (hi : i ≤ n)
    (x : K.simplex n) :
    K.termFace j hj (K.termFace i hi x) = K.termFace j (hj.trans hi) x := by
  simp only [termFace, termDrop_eq_iterFaceZero]
  rw [K.iterFaceZero_comp (Nat.add_sub_of_le hj).symm (Nat.add_sub_of_le hi).symm (by omega) x]
  exact eq_of_heq (K.iterFaceZero_heq rfl (by omega) _ _
    ((eqRec_heq _ _).trans (eqRec_heq _ _).symm))

theorem termFace_faceLast (K : PresimplicialSet.{u}) {j n : ℕ} (hj : j ≤ n)
    (x : K.simplex (n + 1)) :
    K.termFace j hj (K.faceLast x) =
      K.faceLast (K.termFace (j + 1) (Nat.succ_le_succ hj) x) := by
  simp only [termFace, termDrop_eq_iterFaceZero]
  have hcast : n = j + (n + 1 - (j + 1)) := by omega
  refine (eq_of_heq (K.iterFaceZero_heq rfl (by omega : n - j = n + 1 - (j + 1))
    ((Nat.add_sub_of_le hj).symm ▸ K.faceLast x) (hcast ▸ K.faceLast x)
    ((eqRec_heq _ _).trans (eqRec_heq _ _).symm))).trans ?_
  exact K.iterFaceZero_faceLast_eq hcast (Nat.add_sub_of_le (Nat.succ_le_succ hj)).symm x

/-- Fundamental commutation `t_j (s_i x) = s_j (t_k x)` for `x ∈ K_n` and `i + k = n + j`. -/
theorem termFace_initFace (K : PresimplicialSet.{u}) {n i j k : ℕ}
    (hi : i ≤ n) (hk : k ≤ n) (hj : j ≤ i) (hjk : j ≤ k) (heq : i + k = n + j)
    (x : K.simplex n) :
    K.termFace j hj (K.initFace i hi x) = K.initFace j hjk (K.termFace k hk x) := by
  induction n generalizing i k with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simp
  | succ n ih =>
    by_cases hin : i = n + 1
    · subst hin; obtain rfl : k = j := by omega
      simp
    · have hi' : i ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne hi hin)
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hk' : k' ≤ n := Nat.le_of_succ_le_succ hk
      have hjk' : j ≤ k' := by omega
      rw [K.initFace_faceLast hi' x, ih hi' hk' hj hjk' (by omega) (K.faceLast x),
        K.termFace_faceLast hk' x, ← K.initFace_faceLast hjk']

end PresimplicialSet

/-- Total simplex type `TotalSimplex K ≃ Σ n : ℕ, K.simplex n` of a presimplicial set `K`. -/
@[ext]
structure TotalSimplex (K : PresimplicialSet.{u}) : Type u where
  /-- Simplex dimension. -/
  dim : ℕ
  /-- Simplex in `K.simplex dim`. -/
  val : K.simplex dim

namespace TotalSimplex

/-- Equivalence between `TotalSimplex K` and the sigma type `Σ n : ℕ, K.simplex n`. -/
def equivSigma (K : PresimplicialSet.{u}) : TotalSimplex K ≃ Σ n : ℕ, K.simplex n where
  toFun x := ⟨x.dim, x.val⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma equivSigma_apply {K : PresimplicialSet.{u}} (x : TotalSimplex K) :
    equivSigma K x = ⟨x.dim, x.val⟩ := by rfl

lemma equivSigma_symm_apply {K : PresimplicialSet.{u}} (x : Σ n : ℕ, K.simplex n) :
    (equivSigma K).symm x = ⟨x.1, x.2⟩ := by rfl

lemma eq_of_heq_dim {K : PresimplicialSet.{u}} {a b : TotalSimplex K}
    (hdim : a.dim = b.dim) (hval : HEq a.val b.val) : a = b := by
  cases a; cases b; simp only at hdim; subst hdim; congr 1; exact eq_of_heq hval

/-- Multioperation `x ∈ y ⊙ z ↔ ∃ i ≤ dim x, y = s_i(x) ∧ z = t_{dim x - i}(x)` on
`TotalSimplex K`. -/
instance instMultimagma {K : PresimplicialSet.{u}} : Multimagma (TotalSimplex K) where
  mcomp y z :=
    {x : TotalSimplex K | ∃ (hi : y.dim ≤ x.dim),
      y = ⟨y.dim, K.initFace y.dim hi x.val⟩ ∧
        z = ⟨x.dim - y.dim, K.termFace (x.dim - y.dim) (Nat.sub_le _ _) x.val⟩}

@[simp]
lemma mem_mcomp_iff {K : PresimplicialSet.{u}} {x y z : TotalSimplex K} :
    x ∈ mcomp y z ↔ ∃ (hi : y.dim ≤ x.dim),
      y = ⟨y.dim, K.initFace y.dim hi x.val⟩ ∧
        z = ⟨x.dim - y.dim, K.termFace (x.dim - y.dim) (Nat.sub_le _ _) x.val⟩ := by rfl

lemma mem_mcomp_elim {K : PresimplicialSet.{u}} {x y z : TotalSimplex K}
    (h : x ∈ mcomp y z) :
    ∃ (hi : y.dim ≤ x.dim), z.dim = x.dim - y.dim ∧
      y.val = K.initFace y.dim hi x.val ∧
      HEq z.val (K.termFace (x.dim - y.dim) (Nat.sub_le _ _) x.val) := by
  rcases mem_mcomp_iff.mp h with ⟨hi, hy, hz⟩
  exact ⟨hi, congrArg TotalSimplex.dim hz, eq_of_heq (TotalSimplex.ext_iff.mp hy).2,
    (TotalSimplex.ext_iff.mp hz).2⟩

lemma mem_mcomp_intro {K : PresimplicialSet.{u}} {x y z : TotalSimplex K}
    (hi : y.dim ≤ x.dim) (hzdim : z.dim = x.dim - y.dim)
    (hy : y.val = K.initFace y.dim hi x.val)
    (hz : HEq z.val (K.termFace (x.dim - y.dim) (Nat.sub_le _ _) x.val)) :
    x ∈ mcomp y z := by
  exact ⟨hi, eq_of_heq_dim rfl (heq_of_eq hy), eq_of_heq_dim hzdim hz⟩

/-- $\ell r$-multimagma structure on `TotalSimplex K` with `ℓ(x) = s_0(x)` and `r(x) = t_0(x)`. -/
instance instLRMultimagma {K : PresimplicialSet.{u}} : LRMultimagma (TotalSimplex K) where
  leftMap x := ⟨0, K.initFace 0 (Nat.zero_le _) x.val⟩
  rightMap x := ⟨0, K.termFace 0 (Nat.zero_le _) x.val⟩
  defined_imp_right_eq_left y z h := by
    rcases defined_iff.mp h with ⟨x, hx⟩; rcases mem_mcomp_elim hx with ⟨hi, hzdim, hy, hz⟩
    refine TotalSimplex.ext rfl ?_
    change HEq (K.termFace 0 (Nat.zero_le _) y.val) (K.initFace 0 (Nat.zero_le _) z.val)
    have h1 := K.termFace_initFace hi (Nat.sub_le x.dim y.dim) (Nat.zero_le _) (Nat.zero_le _)
      (by omega) x.val
    have h2 := K.initFace_heq rfl hzdim (Nat.zero_le _) (Nat.zero_le _) z.val _ hz
    exact (heq_of_eq (hy ▸ h1)).trans h2.symm
  leftMap_mcomp_self x := Set.ext fun u ↦ by
    refine ⟨fun hu ↦ ?_, fun h ↦ ?_⟩
    · rcases mem_mcomp_elim hu with ⟨_, hzdim, _, hz⟩
      have hux : u.dim = x.dim := by change x.dim = u.dim - 0 at hzdim; omega
      cases u with
      | mk _ uval =>
        simp only at hux; subst hux
        exact eq_of_heq_dim rfl (hz.trans ((K.termFace_heq (Nat.sub_zero x.dim) rfl _ le_rfl
          uval uval HEq.rfl).trans (heq_of_eq (K.termFace_self le_rfl uval)))).symm
    · rw [Set.mem_singleton_iff.mp h]
      exact mem_mcomp_intro (Nat.zero_le _) (by simp) rfl ((heq_of_eq (K.termFace_self le_rfl
        x.val)).symm.trans (K.termFace_heq (Nat.sub_zero _).symm rfl le_rfl (Nat.sub_le _ _)
          x.val x.val HEq.rfl))
  self_mcomp_rightMap x := Set.ext fun u ↦ by
    refine ⟨fun hu ↦ ?_, fun h ↦ ?_⟩
    · rcases mem_mcomp_elim hu with ⟨hi, hzdim, hy, _⟩
      have hux : u.dim = x.dim := by change 0 = u.dim - x.dim at hzdim; omega
      cases u with
      | mk _ uval =>
        simp only at hux; subst hux
        exact eq_of_heq_dim rfl (heq_of_eq (hy.trans (K.initFace_self le_rfl uval))).symm
    · rw [Set.mem_singleton_iff.mp h]
      exact mem_mcomp_intro le_rfl (by simp) (K.initFace_self le_rfl x.val).symm
        (K.termFace_heq (Nat.sub_self x.dim).symm rfl (Nat.zero_le _) (Nat.sub_le _ _)
          x.val x.val HEq.rfl)

lemma leftMap_def {K : PresimplicialSet.{u}} (x : TotalSimplex K) :
    leftMap x = ⟨0, K.initFace 0 (Nat.zero_le _) x.val⟩ := by rfl

lemma rightMap_def {K : PresimplicialSet.{u}} (x : TotalSimplex K) :
    rightMap x = ⟨0, K.termFace 0 (Nat.zero_le _) x.val⟩ := by rfl

/-- Associativity of composition on `TotalSimplex K`. -/
instance instMultisemigroup {K : PresimplicialSet.{u}} : Multisemigroup (TotalSimplex K) where
  mcomp_assoc y z w := Set.ext fun x ↦ by
    simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, hxu⟩
      rcases mem_mcomp_elim hu with ⟨hi, hzdim, hy_val, hz⟩
      rcases mem_mcomp_elim hxu with ⟨hp, hwdim, hu_val, hw⟩
      let v : TotalSimplex K :=
        ⟨x.dim - y.dim, K.termFace (x.dim - y.dim) (Nat.sub_le _ _) x.val⟩
      refine ⟨v, mem_mcomp_intro (by dsimp [v]; omega) (by dsimp [v]; omega) ?_ ?_,
        mem_mcomp_intro (hi.trans hp) rfl (by rw [hy_val, hu_val, K.initFace_initFace hi hp])
          HEq.rfl⟩
      · have hzx := hz.trans (K.termFace_heq rfl rfl (Nat.sub_le _ _) (Nat.sub_le _ _)
          u.val _ (heq_of_eq hu_val))
        have h1 := K.termFace_initFace hp (Nat.sub_le _ _) (by omega : u.dim - y.dim ≤ u.dim)
          (by omega : u.dim - y.dim ≤ x.dim - y.dim) (by omega) x.val
        exact eq_of_heq (hzx.trans ((heq_of_eq h1).trans
          (K.initFace_heq hzdim.symm rfl _ _ _ _ HEq.rfl)))
      · have ht := K.termFace_termFace (j := x.dim - u.dim) (i := x.dim - y.dim)
          (by omega) (Nat.sub_le _ _) x.val
        exact hw.trans ((heq_of_eq ht.symm).trans
          (K.termFace_heq (by dsimp [v]; omega) rfl _ _ _ _ HEq.rfl))
    · rintro ⟨v, hv, hyv⟩
      rcases mem_mcomp_elim hv with ⟨hq, hwdim, hz_val, hw⟩
      rcases mem_mcomp_elim hyv with ⟨hi, hvdim, hy_val, hv_eq⟩
      have hpin : y.dim + z.dim ≤ x.dim := by omega
      let u : TotalSimplex K := ⟨y.dim + z.dim, K.initFace (y.dim + z.dim) hpin x.val⟩
      refine ⟨u, mem_mcomp_intro (by dsimp [u]; omega) (by dsimp [u]; omega) ?_ ?_,
        mem_mcomp_intro hpin (by dsimp [u]; omega) rfl ?_⟩
      · rw [hy_val]; exact (K.initFace_initFace (Nat.le_add_right _ _) hpin x.val).symm
      · have h1 := K.termFace_initFace hpin (Nat.sub_le _ _) (by omega : z.dim ≤ y.dim + z.dim)
          (by omega : z.dim ≤ x.dim - y.dim) (by omega) x.val
        have h3 := K.initFace_heq rfl hvdim hq (by omega : z.dim ≤ x.dim - y.dim) v.val _ hv_eq
        refine (heq_of_eq hz_val).trans (h3.trans ?_)
        rw [← h1]; exact K.termFace_heq (by dsimp [u]; omega) rfl _ _ _ _ HEq.rfl
      · have hval := K.termFace_heq (by omega : v.dim - z.dim = x.dim - y.dim - z.dim) hvdim
          (Nat.sub_le _ _) (Nat.sub_le _ _) v.val _ hv_eq
        refine hw.trans (hval.trans ?_)
        rw [K.termFace_termFace (Nat.sub_le _ _) (Nat.sub_le _ _)]
        exact K.termFace_heq (by dsimp [u]; omega) rfl _ _ _ _ HEq.rfl

/-- $\ell r$-multisemigroup structure on `TotalSimplex K`. -/
instance instLRMultisemigroup {K : PresimplicialSet.{u}} : LRMultisemigroup (TotalSimplex K) where

end TotalSimplex

/-! ### 2. Counterexamples and Category Nerve -/

/-- Graded simplex family for the counterexample presimplicial set `truncatedPresimplicial`. -/
@[expose] def truncatedSimplex : ℕ → Type u
  | 0 => PUnit
  | 1 => PUnit
  | 2 => ULift.{u} Bool
  | _ + 3 => PEmpty

/-- A truncated presimplicial set with one vertex, one loop edge, two 2-simplices, and no higher
simplices, witnessing non-partiality and non-locality of `TotalSimplex`. -/
@[expose] def truncatedPresimplicial : PresimplicialSet.{u} where
  simplex := truncatedSimplex.{u}
  face {n} _ x :=
    match n with
    | 0 => PUnit.unit
    | 1 => PUnit.unit
    | _ + 2 => x.elim
  face_face {n} _ _ _ x :=
    match n with
    | 0 => rfl
    | _ + 1 => x.elim

/-- `TotalSimplex K` is not partial in general (`IsPartialOp` fails). -/
theorem exists_totalSimplex_not_isPartialOp :
    ∃ K : PresimplicialSet.{u}, ¬IsPartialOp (TotalSimplex K) := by
  refine ⟨truncatedPresimplicial.{u}, fun hpart ↦ ?_⟩
  let e : TotalSimplex truncatedPresimplicial.{u} := ⟨1, PUnit.unit⟩
  let x₀ : TotalSimplex truncatedPresimplicial.{u} := ⟨2, ULift.up false⟩
  let x₁ : TotalSimplex truncatedPresimplicial.{u} := ⟨2, ULift.up true⟩
  have hx₀ : x₀ ∈ mcomp e e := ⟨by decide, rfl, rfl⟩
  have hx₁ : x₁ ∈ mcomp e e := ⟨by decide, rfl, rfl⟩
  have heq := (isPartialOp_iff.mp hpart e e) hx₀ hx₁
  have hval := (TotalSimplex.ext_iff.mp heq).2
  have hfalse : ULift.up.{u} false = ULift.up.{u} true := eq_of_heq hval
  exact Bool.false_ne_true (congrArg ULift.down hfalse)

/-- `TotalSimplex K` is not local in general (`IsLRLocal` fails). -/
theorem exists_totalSimplex_not_isLRLocal :
    ∃ K : PresimplicialSet.{u}, ¬IsLRLocal (TotalSimplex K) := by
  refine ⟨truncatedPresimplicial.{u}, fun hloc ↦ ?_⟩
  let y : TotalSimplex truncatedPresimplicial.{u} := ⟨2, ULift.up false⟩
  let z : TotalSimplex truncatedPresimplicial.{u} := ⟨1, PUnit.unit⟩
  have hrl : rightMap y = leftMap z := rfl
  rcases defined_iff.mp (isLRLocal_iff.mp hloc hrl) with ⟨x, hx⟩
  rcases TotalSimplex.mem_mcomp_iff.mp hx with ⟨_, _, hz⟩
  have hdim : x.dim = 3 := by
    have h1 := congrArg TotalSimplex.dim hz
    change 1 = x.dim - 2 at h1
    omega
  have hxval : truncatedSimplex.{u} 3 := hdim ▸ x.val
  exact hxval.elim

/-- Composable morphism chains of length `n` from `a` to `c` in a category `C`. -/
inductive NervePath (C : Type u) [CategoryTheory.Category.{v} C] :
    ℕ → C → C → Type (max u v)
  | nil (c : C) : NervePath C 0 c c
  | cons {n : ℕ} {a b c : C} : (a ⟶ b) → NervePath C n b c → NervePath C (n + 1) a c

/-- An `n`-simplex of the category nerve `CategoryNerve C`: endpoints `src, dst` and a composable
path of length `n`. -/
structure NerveSimplex (C : Type u) [CategoryTheory.Category.{v} C] (n : ℕ) : Type (max u v) where
  /-- Initial object `c_0`. -/
  src : C
  /-- Terminal object `c_n`. -/
  dst : C
  /-- Composable path `c_0 → ... → c_n` of length `n`. -/
  path : NervePath C n src dst

lemma NerveSimplex.ext_heq {C : Type u} [CategoryTheory.Category.{v} C] {n : ℕ}
    {x y : NerveSimplex C n} (hs : x.src = y.src) (hd : x.dst = y.dst)
    (hp : HEq x.path y.path) : x = y := by
  cases x; cases y; simp only at hs hd; subst hs hd; congr 1; exact eq_of_heq hp

lemma NerveSimplex.heq_mk {C : Type u} [CategoryTheory.Category.{v} C] {n₁ n₂ : ℕ}
    (hn : n₁ = n₂) {a₁ a₂ c₁ c₂ : C} (ha : a₁ = a₂) (hc : c₁ = c₂)
    {p₁ : NervePath C n₁ a₁ c₁} {p₂ : NervePath C n₂ a₂ c₂} (hp : HEq p₁ p₂) :
    HEq (⟨a₁, c₁, p₁⟩ : NerveSimplex C n₁) (⟨a₂, c₂, p₂⟩ : NerveSimplex C n₂) := by
  subst hn; subst ha; subst hc; cases eq_of_heq hp; exact HEq.rfl

namespace NervePath

open CategoryTheory

variable {C : Type u} [Category C]

/-- Drop the first morphism `c_0 → c_1` from a non-empty composable path. -/
def tail {n : ℕ} {a c : C} : NervePath C (n + 1) a c → Σ b : C, NervePath C n b c
  | .cons _ p => ⟨_, p⟩

/-- Inner face maps `d_{i+1}` (`i : Fin (n + 1)`) keeping `src` fixed. -/
def faceSucc :
    ∀ {n : ℕ}, Fin (n + 1) → {a c : C} → NervePath C (n + 1) a c →
      Σ c' : C, NervePath C n a c'
  | 0, _, a, _, .cons _ (.nil _) => ⟨a, .nil a⟩
  | _ + 1, i, _, _, .cons f (.cons g q) =>
    i.cases ⟨_, .cons (f ≫ g) q⟩ (fun k ↦
      let ⟨c', r⟩ := faceSucc k (.cons g q)
      ⟨c', .cons f r⟩)

/-- Simplicial face maps `d_i` on `NerveSimplex C (n + 1)`. -/
def face {n : ℕ} (i : Fin (n + 2)) (x : NerveSimplex C (n + 1)) : NerveSimplex C n :=
  i.cases (let ⟨b, p⟩ := tail x.path; ⟨b, x.dst, p⟩) (fun j ↦
    let ⟨c', r⟩ := faceSucc j x.path
    ⟨x.src, c', r⟩)

private lemma faceSucc_zero {n : ℕ} {a b c d : C} (f : a ⟶ b) (g : b ⟶ c)
    (q : NervePath C n c d) :
    faceSucc 0 (cons f (cons g q)) = ⟨d, cons (f ≫ g) q⟩ := rfl

private lemma faceSucc_cons {n : ℕ} (k : Fin (n + 1)) {a b c : C}
    (f : a ⟶ b) (r : NervePath C (n + 1) b c) :
    faceSucc k.succ (cons f r) = ⟨(faceSucc k r).1, cons f (faceSucc k r).2⟩ := by
  cases r with
  | cons g q => exact Fin.cases_succ k

private lemma face_zero {n : ℕ} {a b c : C} (f : a ⟶ b) (p : NervePath C n b c) :
    face 0 ⟨a, c, cons f p⟩ = ⟨b, c, p⟩ := rfl

private lemma face_succ {n : ℕ} (j : Fin (n + 1)) (x : NerveSimplex C (n + 1)) :
    face j.succ x = ⟨x.src, (faceSucc j x.path).1, (faceSucc j x.path).2⟩ := by
  exact Fin.cases_succ j

private lemma faceSucc_faceSucc {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j) {a c : C}
    (p : NervePath C (n + 2) a c) :
    (let ⟨_, r₁⟩ := faceSucc j.succ p; faceSucc i r₁) =
      (let ⟨_, r₂⟩ := faceSucc i.castSucc p; faceSucc j r₂) := by
  induction n generalizing a c with
  | zero =>
    obtain rfl : i = 0 := Fin.eq_zero i
    obtain rfl : j = 0 := Fin.eq_zero j
    rcases p with _ | ⟨f, _ | ⟨g, _ | _⟩⟩; rfl
  | succ n ih =>
    rcases p with _ | ⟨f, _ | ⟨g, _ | ⟨h, r⟩⟩⟩
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero =>
        rw [Fin.castSucc_zero, faceSucc_cons 0 f, faceSucc_zero, faceSucc_zero]
        dsimp only
        rw [faceSucc_zero, faceSucc_zero, Category.assoc]
      | succ j' =>
        rw [Fin.castSucc_zero, faceSucc_cons j'.succ f, faceSucc_cons j' g, faceSucc_zero]
        dsimp only
        rw [faceSucc_zero, faceSucc_cons j' (f ≫ g)]
    | succ i' =>
      induction j using Fin.cases with
      | zero => exact absurd hij (Nat.not_succ_le_zero _)
      | succ j' =>
        have hrec := ih (Fin.succ_le_succ_iff.mp hij) (.cons g (.cons h r))
        dsimp only at hrec ⊢
        rw [Fin.castSucc_succ, faceSucc_cons j'.succ f, faceSucc_cons i' f,
          faceSucc_cons i'.castSucc f, faceSucc_cons j' f, hrec]

lemma face_face_nerve {n : ℕ} {i j : Fin (n + 2)} (hij : i ≤ j)
    (x : NerveSimplex C (n + 2)) :
    face i (face j.succ x) = face j (face i.castSucc x) := by
  rcases x with ⟨a, c, _ | ⟨f, _ | ⟨g, q⟩⟩⟩
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, face_succ 0, faceSucc_zero]; dsimp only
      rw [face_zero, face_zero, face_zero]
    | succ j' =>
      rw [Fin.castSucc_zero, face_succ j'.succ, faceSucc_cons j' f]; dsimp only
      rw [face_zero, face_zero, face_succ j']
  | succ i' =>
    induction j using Fin.cases with
    | zero => exact absurd hij (Nat.not_succ_le_zero _)
    | succ j' =>
      have hrec := faceSucc_faceSucc (Fin.succ_le_succ_iff.mp hij) (.cons f (.cons g q))
      dsimp only at hrec ⊢
      rw [Fin.castSucc_succ, face_succ j'.succ, face_succ i',
        face_succ i'.castSucc, face_succ j', hrec]

/-- Concatenation of composable morphism paths `p : a → ... → b` and `q : b → ... → c`. -/
def append : ∀ {m n : ℕ} {a b c : C},
    NervePath C m a b → NervePath C n b c → NervePath C (m + n) a c
  | 0, _, _, _, _, .nil _, q => (Nat.zero_add _).symm ▸ q
  | m + 1, n, _, _, _, .cons f p, q =>
    (Nat.succ_add m n).symm ▸ .cons f (append p q)

lemma eq_nil_of_zero {a b : C} (p : NervePath C 0 a b) : a = b ∧ HEq p (nil a) := by
  cases p; exact ⟨rfl, HEq.rfl⟩

@[simp]
lemma append_nil {m : ℕ} {a b : C} (p : NervePath C m a b) : p.append (.nil b) = p := by
  induction p with
  | nil _ => rfl
  | cons _ _ ih => simp only [append, ih]

lemma path_cast_heq {m n : ℕ} (h : m = n) {a b : C} (p : NervePath C m a b) :
    HEq (h ▸ p) p := by subst h; rfl

lemma append_heq {m₁ m₂ n₁ n₂ : ℕ} {a₁ a₂ b₁ b₂ c₁ c₂ : C}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    {p₁ : NervePath C m₁ a₁ b₁} {p₂ : NervePath C m₂ a₂ b₂}
    {q₁ : NervePath C n₁ b₁ c₁} {q₂ : NervePath C n₂ b₂ c₂}
    (hp : HEq p₁ p₂) (hq : HEq q₁ q₂) : HEq (p₁.append q₁) (p₂.append q₂) := by
  subst hm; subst hn; subst ha; subst hb; subst hc
  cases eq_of_heq hp; cases eq_of_heq hq; exact HEq.rfl

lemma nil_append_heq {n : ℕ} {a b : C} (q : NervePath C n a b) :
    HEq ((nil a).append q) q :=
  path_cast_heq (Nat.zero_add n).symm q

lemma cons_append_heq {m n : ℕ} {a b c d : C} (f : a ⟶ b)
    (p : NervePath C m b c) (q : NervePath C n c d) :
    HEq ((cons f p).append q) (cons f (p.append q)) :=
  path_cast_heq (Nat.succ_add m n).symm (cons f (p.append q))

lemma cons_heq {m₁ m₂ : ℕ} {a b c₁ c₂ : C} (hm : m₁ = m₂) (hc : c₁ = c₂)
    (f : a ⟶ b) {p₁ : NervePath C m₁ b c₁} {p₂ : NervePath C m₂ b c₂} (hp : HEq p₁ p₂) :
    HEq (cons f p₁) (cons f p₂) := by
  subst hm; subst hc; cases eq_of_heq hp; exact HEq.rfl

lemma append_assoc_heq {k m n : ℕ} {a b c d : C}
    (p : NervePath C k a b) (q : NervePath C m b c) (r : NervePath C n c d) :
    HEq ((p.append q).append r) (p.append (q.append r)) := by
  induction p with
  | nil a =>
    exact (append_heq (Nat.zero_add m) rfl rfl rfl rfl (nil_append_heq q) HEq.rfl).trans
      (nil_append_heq (q.append r)).symm
  | @cons k a a' b f p ih =>
    refine (append_heq (Nat.succ_add k m) rfl rfl rfl rfl
      (cons_append_heq f p q) HEq.rfl).trans ?_
    exact ((cons_append_heq f (p.append q) r).trans
      (cons_heq (Nat.add_assoc k m n) rfl f (ih q))).trans
      (cons_append_heq f p (q.append r)).symm

lemma exists_split : ∀ {n i : ℕ}, i ≤ n → ∀ {a c : C} (r : NervePath C n a c),
    ∃ (b : C) (p : NervePath C i a b) (q : NervePath C (n - i) b c), HEq r (p.append q)
  | n, 0, _, a, c, r =>
    let q : NervePath C (n - 0) a c := (Nat.sub_zero n).symm ▸ r
    ⟨a, nil a, q, (path_cast_heq (Nat.sub_zero n).symm r).symm.trans (nil_append_heq q).symm⟩
  | 0, i + 1, hi, _, _, _ => absurd hi (Nat.not_succ_le_zero _)
  | n + 1, i + 1, hi, a, c, r => by
    cases r with
    | @cons _ _ _ _ f r' =>
      rcases exists_split (Nat.le_of_succ_le_succ hi) r' with ⟨b, p, q, hr⟩
      let q' : NervePath C (n + 1 - (i + 1)) b c := (Nat.succ_sub_succ n i).symm ▸ q
      have hr' : HEq r' (p.append q') :=
        hr.trans (append_heq rfl (Nat.succ_sub_succ n i).symm rfl rfl rfl HEq.rfl
          (path_cast_heq (Nat.succ_sub_succ n i).symm q).symm)
      exact ⟨b, cons f p, q', (cons_heq (by omega) rfl f hr').trans (cons_append_heq f p q').symm⟩

end NervePath

/-- Presimplicial set given by the nerve of a category `C` (omitting degeneracies). -/
@[expose, reducible] def CategoryNerve (C : Type u) [CategoryTheory.Category.{v} C] :
    PresimplicialSet.{max u v} where
  simplex n := NerveSimplex C n
  face i x := NervePath.face i x
  face_face h x := NervePath.face_face_nerve h x

section CategoryNerveLemmas

open CategoryTheory

variable {C : Type u} [Category C]

private lemma nervePath_faceSucc_heq {n₁ n₂ : ℕ} (hn : n₁ = n₂) (i₁ : Fin (n₁ + 1))
    (i₂ : Fin (n₂ + 1)) (hi : i₁.val = i₂.val) {a c : C}
    {r₁ : NervePath C (n₁ + 1) a c} {r₂ : NervePath C (n₂ + 1) a c} (hr : HEq r₁ r₂) :
    (NervePath.faceSucc i₁ r₁).1 = (NervePath.faceSucc i₂ r₂).1 ∧
      HEq (NervePath.faceSucc i₁ r₁).2 (NervePath.faceSucc i₂ r₂).2 := by
  subst hn; obtain rfl : i₁ = i₂ := Fin.ext hi; cases eq_of_heq hr; exact ⟨rfl, HEq.rfl⟩

private lemma nervePath_faceSucc_last_append {m k : ℕ} {a b c : C}
    (p : NervePath C m a b) (q : NervePath C (k + 1) b c) :
    (NervePath.faceSucc (Fin.last (m + k)) (p.append q)).1 =
        (NervePath.faceSucc (Fin.last k) q).1 ∧
      HEq (NervePath.faceSucc (Fin.last (m + k)) (p.append q)).2
        (p.append (NervePath.faceSucc (Fin.last k) q).2) := by
  induction p with
  | nil a =>
    have h := nervePath_faceSucc_heq (Nat.zero_add k) (Fin.last (0 + k)) (Fin.last k)
      (by simp only [Fin.val_last, Nat.zero_add]) (NervePath.nil_append_heq q)
    exact ⟨h.1, h.2.trans (NervePath.nil_append_heq _).symm⟩
  | @cons m' a a' b f p' ih =>
    have hcons := nervePath_faceSucc_heq (by omega : m' + 1 + k = m' + k + 1)
      (Fin.last (m' + 1 + k)) (Fin.last (m' + k + 1))
      (by simp only [Fin.val_last]; omega) (NervePath.cons_append_heq f p' q)
    rw [← Fin.succ_last (m' + k), NervePath.faceSucc_cons (Fin.last (m' + k)) f] at hcons
    rcases ih q with ⟨hdst, hpath⟩
    exact ⟨hcons.1.trans hdst, hcons.2.trans ((NervePath.cons_heq (by omega) hdst f hpath).trans
      (NervePath.cons_append_heq f p' _).symm)⟩

private lemma categoryNerve_faceLast_append {m k : ℕ} {a b c : C}
    (p : NervePath C m a b) (q : NervePath C (k + 1) b c) :
    (CategoryNerve C).faceLast (n := m + k) ⟨a, c, p.append q⟩ =
      ⟨a, (NervePath.faceSucc (Fin.last k) q).1,
        p.append (NervePath.faceSucc (Fin.last k) q).2⟩ := by
  change NervePath.face (Fin.last (m + k + 1)) ⟨a, c, p.append q⟩ = _
  rw [← Fin.succ_last (m + k), NervePath.face_succ (Fin.last (m + k))]
  rcases nervePath_faceSucc_last_append p q with ⟨hdst, hpath⟩
  exact NerveSimplex.ext_heq rfl hdst hpath

lemma categoryNerve_initFace_append {m k : ℕ} {a b c : C}
    (p : NervePath C m a b) (q : NervePath C k b c) :
    (CategoryNerve C).initFace m (Nat.le_add_right m k) ⟨a, c, p.append q⟩ = ⟨a, b, p⟩ := by
  induction k generalizing c with
  | zero =>
    rcases NervePath.eq_nil_of_zero q with ⟨rfl, hq⟩; cases eq_of_heq hq
    simp only [NervePath.append_nil]
    exact (CategoryNerve C).initFace_self le_rfl ⟨a, b, p⟩
  | succ k ih =>
    rw [(CategoryNerve C).initFace_faceLast (Nat.le_add_right m k) ⟨a, c, p.append q⟩,
      categoryNerve_faceLast_append p q]
    exact ih (NervePath.faceSucc (Fin.last k) q).2

private lemma categoryNerve_faceZero_heq {m n : ℕ} {a b c : C}
    (f : a ⟶ b) (p : NervePath C m b c) (hn : m + 1 = n + 1)
    (x : NerveSimplex C (n + 1))
    (hx : HEq x (⟨a, c, NervePath.cons f p⟩ : NerveSimplex C (m + 1))) :
    HEq ((CategoryNerve C).faceZero x) (⟨b, c, p⟩ : NerveSimplex C m) := by
  obtain rfl : m = n := Nat.succ_injective hn; cases eq_of_heq hx; exact HEq.rfl

private lemma categoryNerve_iterFaceZero_append :
    ∀ {m k : ℕ} {a b c : C} (p : NervePath C m a b) (q : NervePath C k b c)
      (x : NerveSimplex C (k + m)),
      HEq x (⟨a, c, p.append q⟩ : NerveSimplex C (m + k)) →
      (CategoryNerve C).iterFaceZero m x = ⟨b, c, q⟩
  | 0, k, a, _, c, .nil _, q, x, hx =>
    eq_of_heq (hx.trans
      (NerveSimplex.heq_mk (Nat.zero_add k) rfl rfl (NervePath.nil_append_heq q)))
  | m + 1, k, a, b, c, .cons f p, q, x, hx => by
    have hcons : HEq x (⟨a, c, NervePath.cons f (p.append q)⟩ : NerveSimplex C ((m + k) + 1)) :=
      hx.trans (NerveSimplex.heq_mk (by omega) rfl rfl (NervePath.cons_append_heq f p q))
    have hfz : HEq ((CategoryNerve C).faceZero x) (⟨_, c, p.append q⟩ : NerveSimplex C (m + k)) :=
      categoryNerve_faceZero_heq f (p.append q) (congrArg (· + 1) (Nat.add_comm m k)) x hcons
    exact categoryNerve_iterFaceZero_append p q ((CategoryNerve C).faceZero x) hfz

lemma categoryNerve_termFace_append {m k : ℕ} {a b c : C}
    (p : NervePath C m a b) (q : NervePath C k b c) :
    (CategoryNerve C).termFace k (Nat.le_add_left k m) ⟨a, c, p.append q⟩ = ⟨b, c, q⟩ := by
  change (CategoryNerve C).termDrop (m + k - k) _ = _
  rw [PresimplicialSet.termDrop_eq_iterFaceZero]
  let x' : NerveSimplex C (k + m) := (Nat.add_comm m k) ▸ ⟨a, c, p.append q⟩
  have hx : HEq ((Nat.add_sub_of_le (Nat.le_add_left k m)).symm ▸
      (⟨a, c, p.append q⟩ : NerveSimplex C (m + k))) x' :=
    (eqRec_heq _ _).trans (eqRec_heq _ _).symm
  refine eq_of_heq ((PresimplicialSet.iterFaceZero_heq (CategoryNerve C) rfl
    (Nat.add_sub_cancel m k) _ x' hx).trans ?_)
  exact heq_of_eq (categoryNerve_iterFaceZero_append p q x' (eqRec_heq _ _))

/-- Unique splitting of equal path concatenations at fixed prefix and suffix lengths. -/
lemma NervePath.append_split_unique {m k : ℕ} {a b₁ b₂ c : C}
    {p₁ : NervePath C m a b₁} {q₁ : NervePath C k b₁ c}
    {p₂ : NervePath C m a b₂} {q₂ : NervePath C k b₂ c}
    (h : p₁.append q₁ = p₂.append q₂) : b₁ = b₂ ∧ HEq p₁ p₂ ∧ HEq q₁ q₂ := by
  have hs : (⟨a, c, p₁.append q₁⟩ : NerveSimplex C (m + k)) = ⟨a, c, p₂.append q₂⟩ :=
    congrArg (NerveSimplex.mk a c) h
  have hi := congrArg ((CategoryNerve C).initFace m (Nat.le_add_right m k)) hs
  rw [categoryNerve_initFace_append, categoryNerve_initFace_append] at hi
  have ht := congrArg ((CategoryNerve C).termFace k (Nat.le_add_left k m)) hs
  rw [categoryNerve_termFace_append, categoryNerve_termFace_append] at ht
  obtain rfl : b₁ = b₂ := congrArg NerveSimplex.dst hi
  have hp : HEq p₁ p₂ := by cases hi; exact HEq.rfl
  have hq : HEq q₁ q₂ := by cases ht; exact HEq.rfl
  exact ⟨rfl, hp, hq⟩

lemma categoryNerve_initFace_zero {n : ℕ} (x : NerveSimplex C n) :
    (CategoryNerve C).initFace 0 (Nat.zero_le n) x = ⟨x.src, x.src, .nil x.src⟩ := by
  have hx : HEq x (⟨x.src, x.dst, (NervePath.nil x.src).append x.path⟩ :
      NerveSimplex C (0 + n)) :=
    NerveSimplex.heq_mk (Nat.zero_add n).symm rfl rfl (NervePath.nil_append_heq x.path).symm
  have hi := (CategoryNerve C).initFace_heq rfl (Nat.zero_add n).symm (Nat.zero_le n)
    (Nat.le_add_right 0 n) x _ hx
  rw [categoryNerve_initFace_append] at hi
  exact eq_of_heq hi

lemma categoryNerve_termFace_zero {n : ℕ} (x : NerveSimplex C n) :
    (CategoryNerve C).termFace 0 (Nat.zero_le n) x = ⟨x.dst, x.dst, .nil x.dst⟩ := by
  have hnil : x = ⟨x.src, x.dst, x.path.append (.nil x.dst)⟩ := by
    cases x; simp only [NervePath.append_nil]
  conv_lhs => rw [hnil]
  exact categoryNerve_termFace_append x.path (.nil x.dst)

lemma categoryNerve_leftMap_eq (x : TotalSimplex (CategoryNerve C)) :
    leftMap x = ⟨0, ⟨x.val.src, x.val.src, .nil x.val.src⟩⟩ := by
  rw [TotalSimplex.leftMap_def, categoryNerve_initFace_zero]

lemma categoryNerve_rightMap_eq (x : TotalSimplex (CategoryNerve C)) :
    rightMap x = ⟨0, ⟨x.val.dst, x.val.dst, .nil x.val.dst⟩⟩ := by
  rw [TotalSimplex.rightMap_def, categoryNerve_termFace_zero]

/-- Characterization of composition in `TotalSimplex (CategoryNerve C)` as composable path
concatenation. -/
theorem TotalSimplex.mem_mcomp_categoryNerve_iff {x y z : TotalSimplex (CategoryNerve C)} :
    x ∈ mcomp y z ↔
      ∃ h : y.val.dst = z.val.src,
        x = ⟨y.dim + z.dim, ⟨y.val.src, z.val.dst, y.val.path.append (h ▸ z.val.path)⟩⟩ := by
  refine ⟨fun hx ↦ ?_, fun ⟨h, hxeq⟩ ↦ ?_⟩
  · rcases TotalSimplex.mem_mcomp_elim hx with ⟨hi, hzdim, hyval, hzval⟩
    rcases x with ⟨xdim, xval⟩; rcases y with ⟨ydim, yval⟩; rcases z with ⟨zdim, zval⟩
    dsimp only at hi hzdim hyval hzval; subst hzdim
    rcases NervePath.exists_split hi xval.path with ⟨b, p, q, hsplit⟩
    have hxmk : HEq xval (⟨xval.src, xval.dst, p.append q⟩ :
        NerveSimplex C (ydim + (xdim - ydim))) := NerveSimplex.heq_mk (by omega) rfl rfl hsplit
    have hy0 : yval = ⟨xval.src, b, p⟩ := by
      have hi_eq := (CategoryNerve C).initFace_heq rfl (by omega) hi
        (Nat.le_add_right ydim (xdim - ydim)) xval _ hxmk
      rw [categoryNerve_initFace_append] at hi_eq; exact hyval ▸ eq_of_heq hi_eq
    have hz0 : zval = ⟨b, xval.dst, q⟩ := by
      have ht_eq := (CategoryNerve C).termFace_heq rfl (by omega) (Nat.sub_le _ _)
        (Nat.le_add_left (xdim - ydim) ydim) xval _ hxmk
      rw [categoryNerve_termFace_append] at ht_eq; exact eq_of_heq (hzval.trans ht_eq)
    rcases yval with ⟨ysrc, ydst, ypath⟩; rcases zval with ⟨zsrc, zdst, zpath⟩
    cases hy0; cases hz0
    exact ⟨rfl, TotalSimplex.eq_of_heq_dim (by dsimp only; omega)
      (NerveSimplex.heq_mk (by dsimp only; omega) rfl rfl hsplit)⟩
  · rcases z with ⟨zdim, ⟨zsrc, zdst, zpath⟩⟩
    dsimp only at h hxeq; cases h; subst hxeq
    refine TotalSimplex.mem_mcomp_intro (Nat.le_add_right _ _) (by dsimp only; omega)
      (categoryNerve_initFace_append y.val.path zpath).symm ?_
    have h1 := (CategoryNerve C).termFace_heq (Nat.add_sub_cancel_left y.dim zdim) rfl
      (Nat.sub_le _ _) (Nat.le_add_left zdim y.dim)
      ⟨y.val.src, zdst, y.val.path.append zpath⟩
      ⟨y.val.src, zdst, y.val.path.append zpath⟩ HEq.rfl
    rw [categoryNerve_termFace_append] at h1
    exact h1.symm

/-- Composition in `TotalSimplex (CategoryNerve C)` is partial (`IsPartialOp`). -/
theorem isPartialOp_categoryNerve (C : Type u) [CategoryTheory.Category.{v} C] :
    IsPartialOp (TotalSimplex (CategoryNerve C)) := by
  rw [isPartialOp_iff]; intro y z x₁ hx₁ x₂ hx₂
  rcases TotalSimplex.mem_mcomp_categoryNerve_iff.mp hx₁ with ⟨_, rfl⟩
  rcases TotalSimplex.mem_mcomp_categoryNerve_iff.mp hx₂ with ⟨_, rfl⟩; rfl

/-- `TotalSimplex (CategoryNerve C)` is $\ell r$-local (`IsLRLocal`). -/
theorem isLRLocal_categoryNerve (C : Type u) [CategoryTheory.Category.{v} C] :
    IsLRLocal (TotalSimplex (CategoryNerve C)) := by
  rw [isLRLocal_iff]; intro y z hrl
  rw [categoryNerve_rightMap_eq, categoryNerve_leftMap_eq] at hrl
  have hval : (⟨y.val.dst, y.val.dst, .nil y.val.dst⟩ : NerveSimplex C 0) =
      ⟨z.val.src, z.val.src, .nil z.val.src⟩ := eq_of_heq (TotalSimplex.ext_iff.mp hrl).2
  exact defined_iff.mpr
    ⟨_, TotalSimplex.mem_mcomp_categoryNerve_iff.mpr ⟨congrArg NerveSimplex.src hval, rfl⟩⟩

/-- Partial local $\ell r$-multisemigroup structure on `TotalSimplex (CategoryNerve C)`. -/
@[instance_reducible]
def categoryNerveLocalLRMultisemigroup (C : Type u) [CategoryTheory.Category.{v} C] :
    LocalLRMultisemigroup (TotalSimplex (CategoryNerve C)) where
  lr_local := isLRLocal_categoryNerve C

end CategoryNerveLemmas

end Papers.arxiv_2105_00188

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhard Aichinger, Bernardo Rossi, "On the
   number of universal algebraic geometries", arXiv:2107.11063,
   https://arxiv.org/abs/2107.11063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Universal.Clone.Basic
public import PaperLib.Algebra.Universal.Clone.AlgebraicGeometry

import Mathlib.Tactic.FinCases

/-!
# Idziak's Extension and Constantive Mal'cev Clones

This module formalizes Idziak's $A^\oplus$ clone construction and its preservation of the
constantive, Mal'cev, and algebraic-inequivalence properties on finite carriers, following
Aichinger and Rossi (2021), *On the number of universal algebraic geometries* (`arXiv:2107.11063`),
and Idziak (1999):

1. **Idziak's $A^\oplus$ construction**: given a carrier $A$, an element $a_1 \in A$, and a clone
   $\mathcal{C}$ on $A$, we model $A^\oplus = A \cup \{0\}$ ($0 \notin A$) canonically as
   `Option A` (`some` embeds $A$ and `none` represents $0$), define the zero-extension operator
   `idziakExtendOp`, the binary product `idziakMul`, and the generated clone
   `idziakClone a₁ C : Clone (Option A)`.
2. **Restriction dichotomy**: every $k$-ary operation in `idziakClone a₁ C` (for constantive
   $\mathcal{C}$) restricts on $A^k$ either to the constant `none` map or to `some ∘ f₀` for some
   $f_0 \in \mathcal{C}^{[k]}$ (`mem_idziakClone_restrict`), so its vanishing on $A^k$ is uniform
   across all tuples in $A^k$ (`idziakClone_apply_eq_none_iff`).
3. **Preservation of constantive and Mal'cev properties**: `idziakClone a₁ C` is always
   constantive (`idziakClone_isConstantive`) and inherits the Mal'cev property constructively
   under standard Lean axioms whenever $\mathcal{C}$ is Mal'cev (`idziakClone_isMalcev`).
4. **Algebraic inequivalence and inductive lifting**: for constantive clones $\mathcal{C}_1,
   \mathcal{C}_2$ on a nontrivial carrier $A$, $\mathcal{C}_1 \not\sim_{\mathrm{alg}} \mathcal{C}_2$
   implies $\mathcal{C}_1^\oplus \not\sim_{\mathrm{alg}} \mathcal{C}_2^\oplus$
   (`not_algEquiv_idziakClone`), lifting any countably infinite family of pairwise algebraically
   inequivalent constantive Mal'cev clones on `Fin 4` to `Fin (n + 4)` for every $n \in \mathbb{N}$
   (`exists_seq_constMalcev_fin_add_four`).

## Main declarations

- `idziakExtendOp`, `idziakExtendOp_def`, `idziakExtendOp_some`,
  `idziakExtendOp_eq_none_of_exists`, `idziakExtendOp_eq_none_iff`.
- `idziakMul`, `idziakMul_def`, `idziakMul_some_some`, `idziakMul_none_none`,
  `idziakMul_some_none`, `idziakMul_none_some`.
- `idziakClone`, `idziakClone_def`, `mem_idziakClone_ops_iff`, `idziakExtendOp_mem_idziakClone`,
  `idziakMul_mem_idziakClone`, `const_mem_idziakClone`, `idziakClone_isConstantive`.
- `mem_idziakClone_restrict`, `idziakClone_apply_eq_none_iff`.
- `idziakClone_isMalcev`.
- `not_algEquiv_idziakClone`, `exists_seq_constMalcev_fin_add_four`.

## Source correspondence

Formalization of Section 4 of
`On_The_Number_Of_Universal_Algebraic_Geometries.tex`:
- ``: `idziakExtendOp`, `idziakMul`, `idziakClone`,
  `idziakExtendOp_mem_idziakClone`, `idziakMul_mem_idziakClone`, `const_mem_idziakClone`.
- ``: `mem_idziakClone_restrict`.
- ``: `idziakClone_apply_eq_none_iff`.
- ``: `idziakClone_isConstantive`, `idziakClone_isMalcev`.
- ``: `not_algEquiv_idziakClone`.
- ``
  (inductive step): `exists_seq_constMalcev_fin_add_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_11063

open PaperLib

universe u

section IdziakExtension

/-- Zero-extension $f^\oplus : (A^\oplus)^k \to A^\oplus$ of an operation $f : A^k \to A$ to
$A^\oplus = \mathrm{Option}\,A$, sending tuples in $A^k$ to $\mathrm{some}\,(f(\vec{x}))$ and all
tuples containing $\mathrm{none}$ to $\mathrm{none}$. -/
def idziakExtendOp {A : Type u} {k : ℕ} (f : (Fin k → A) → A) (x : Fin k → Option A) :
    Option A :=
  if h : ∀ i, (x i).isSome then some (f fun i ↦ (x i).get (h i)) else none

/-- Definitional unfolding of `idziakExtendOp`. -/
lemma idziakExtendOp_def {A : Type u} {k : ℕ} (f : (Fin k → A) → A) (x : Fin k → Option A) :
    idziakExtendOp f x =
      if h : ∀ i, (x i).isSome then some (f fun i ↦ (x i).get (h i)) else none := rfl

/-- On tuples all of whose coordinates lie in `A` (`some (x i)`), `idziakExtendOp f` evaluates to
`some (f x)`. -/
@[simp]
lemma idziakExtendOp_some {A : Type u} {k : ℕ} (f : (Fin k → A) → A) (x : Fin k → A) :
    idziakExtendOp f (fun i ↦ some (x i)) = some (f x) := by
  have h : ∀ i, (some (x i)).isSome := fun _ ↦ rfl
  simp [idziakExtendOp_def, h]

/-- Whenever at least one coordinate of `x` is `none`, `idziakExtendOp f x` evaluates to `none`. -/
lemma idziakExtendOp_eq_none_of_exists {A : Type u} {k : ℕ} (f : (Fin k → A) → A)
    {x : Fin k → Option A} (hx : ∃ i, x i = none) :
    idziakExtendOp f x = none := by
  have hnot : ¬ ∀ i, (x i).isSome := by
    rcases hx with ⟨i, hi⟩
    exact fun hall ↦ by simpa [hi] using hall i
  simp [idziakExtendOp_def, hnot]

/-- `idziakExtendOp f x` equals `none` if and only if at least one coordinate of `x` is `none`. -/
@[simp, grind =]
lemma idziakExtendOp_eq_none_iff {A : Type u} {k : ℕ} (f : (Fin k → A) → A)
    (x : Fin k → Option A) :
    idziakExtendOp f x = none ↔ ∃ i, x i = none := by
  refine ⟨fun h ↦ ?_, idziakExtendOp_eq_none_of_exists f⟩
  by_contra hno
  push Not at hno
  have hsome : ∀ i, (x i).isSome := fun i ↦ by
    cases hi : x i with
    | none => exact False.elim (hno i hi)
    | some _ => rfl
  simp [idziakExtendOp_def, hsome] at h

private lemma exists_some_of_not_exists_none {A : Type u} {k : ℕ} {x : Fin k → Option A}
    (hx : ¬ ∃ i, x i = none) : ∃ a : Fin k → A, x = fun i ↦ some (a i) := by
  have hsome : ∀ i, (x i).isSome := fun i ↦ by
    cases hi : x i with
    | none => exact False.elim (hx ⟨i, hi⟩)
    | some _ => rfl
  refine ⟨fun i ↦ (x i).get (hsome i), funext fun i ↦ ?_⟩
  simp

/-- Idziak's binary multiplication on $A^\oplus = \mathrm{Option}\,A$ with designated element
$a_1 \in A$: sends $A \times A$ to $0$ (`none`), $(0, 0)$ to $a_1$ (`some a₁`), and treats $0$ as a
two-sided identity on $A$. -/
def idziakMul {A : Type u} (a₁ : A) : Option A → Option A → Option A
  | some _, some _ => none
  | none, none => some a₁
  | some x, none => some x
  | none, some y => some y

/-- Definitional unfolding of `idziakMul`. -/
lemma idziakMul_def {A : Type u} (a₁ : A) (x y : Option A) :
    idziakMul a₁ x y = match x, y with
      | some _, some _ => none
      | none, none => some a₁
      | some x, none => some x
      | none, some y => some y := rfl

/-- Product of two elements of $A$ under `idziakMul` is `none`. -/
@[simp, grind =]
lemma idziakMul_some_some {A : Type u} (a₁ x y : A) :
    idziakMul a₁ (some x) (some y) = none := rfl

/-- Product of `none` with `none` under `idziakMul a₁` is `some a₁`. -/
@[simp, grind =]
lemma idziakMul_none_none {A : Type u} (a₁ : A) :
    idziakMul a₁ none none = some a₁ := rfl

/-- Right identity action of `none` under `idziakMul`. -/
@[simp, grind =]
lemma idziakMul_some_none {A : Type u} (a₁ x : A) :
    idziakMul a₁ (some x) none = some x := rfl

/-- Left identity action of `none` under `idziakMul`. -/
@[simp, grind =]
lemma idziakMul_none_some {A : Type u} (a₁ y : A) :
    idziakMul a₁ none (some y) = some y := rfl

/-- Idziak's clone $\mathcal{C}^\oplus$ on $A^\oplus = \mathrm{Option}\,A$ generated by the
zero-extensions $\{f^\oplus \mid f \in \mathcal{C}\}$, the binary product `idziakMul a₁`, and all
unary constant operations on `Option A`. -/
def idziakClone {A : Type u} (a₁ : A) (C : Clone A) : Clone (Option A) :=
  Clone.closure fun n ↦ match n with
    | 0 => ∅
    | 1 => {g | ∃ c : Option A, g = fun _ ↦ c} ∪ {g | ∃ f ∈ C.ops 1, g = idziakExtendOp f}
    | 2 => {g | g = fun x : Fin 2 → Option A ↦ idziakMul a₁ (x 0) (x 1)} ∪
        {g | ∃ f ∈ C.ops 2, g = idziakExtendOp f}
    | k + 3 => {g | ∃ f ∈ C.ops (k + 3), g = idziakExtendOp f}

/-- Definitional unfolding of `idziakClone`. -/
lemma idziakClone_def {A : Type u} (a₁ : A) (C : Clone A) :
    idziakClone a₁ C =
      Clone.closure fun n ↦ match n with
        | 0 => ∅
        | 1 => {g | ∃ c : Option A, g = fun _ ↦ c} ∪ {g | ∃ f ∈ C.ops 1, g = idziakExtendOp f}
        | 2 => {g | g = fun x : Fin 2 → Option A ↦ idziakMul a₁ (x 0) (x 1)} ∪
            {g | ∃ f ∈ C.ops 2, g = idziakExtendOp f}
        | k + 3 => {g | ∃ f ∈ C.ops (k + 3), g = idziakExtendOp f} := rfl

/-- Membership characterization for `idziakClone a₁ C` via `Clone.CloneGen`. -/
@[simp, grind =]
lemma mem_idziakClone_ops_iff {A : Type u} (a₁ : A) (C : Clone A) {k : ℕ}
    {g : (Fin k → Option A) → Option A} :
    g ∈ (idziakClone a₁ C).ops k ↔
      Clone.CloneGen (fun n ↦ match n with
        | 0 => ∅
        | 1 => {h | ∃ c : Option A, h = fun _ ↦ c} ∪ {h | ∃ f ∈ C.ops 1, h = idziakExtendOp f}
        | 2 => {h | h = fun x : Fin 2 → Option A ↦ idziakMul a₁ (x 0) (x 1)} ∪
            {h | ∃ f ∈ C.ops 2, h = idziakExtendOp f}
        | m + 3 => {h | ∃ f ∈ C.ops (m + 3), h = idziakExtendOp f}) g := Iff.rfl

/-- For every $f \in \mathcal{C}^{[k]}$, its zero-extension `idziakExtendOp f` belongs to
`idziakClone a₁ C`. -/
theorem idziakExtendOp_mem_idziakClone {A : Type u} (a₁ : A) {C : Clone A} {k : ℕ}
    {f : (Fin k → A) → A} (hf : f ∈ C.ops k) :
    idziakExtendOp f ∈ (idziakClone a₁ C).ops k := by
  cases k with
  | zero => exact False.elim (C.notMem_ops_zero f hf)
  | succ m =>
    cases m with
    | zero => exact Clone.subset_closure_ops _ Nat.one_pos (Or.inr ⟨f, hf, rfl⟩)
    | succ m' =>
      cases m' with
      | zero => exact Clone.subset_closure_ops _ (by decide) (Or.inr ⟨f, hf, rfl⟩)
      | succ k' => exact Clone.subset_closure_ops _ (Nat.succ_pos _) ⟨f, hf, rfl⟩

/-- Idziak's binary operation `(x₀, x₁) ↦ idziakMul a₁ x₀ x₁` belongs to `idziakClone a₁ C`. -/
theorem idziakMul_mem_idziakClone {A : Type u} (a₁ : A) (C : Clone A) :
    (fun x : Fin 2 → Option A ↦ idziakMul a₁ (x 0) (x 1)) ∈ (idziakClone a₁ C).ops 2 :=
  Clone.subset_closure_ops _ (by decide) (Or.inl rfl)

/-- Every unary constant operation on `Option A` belongs to `idziakClone a₁ C`. -/
theorem const_mem_idziakClone {A : Type u} (a₁ : A) (C : Clone A) (c : Option A) :
    (fun _ : Fin 1 → Option A ↦ c) ∈ (idziakClone a₁ C).ops 1 :=
  Clone.subset_closure_ops _ Nat.one_pos (Or.inl ⟨c, rfl⟩)

/-- `idziakClone a₁ C` is always a constantive clone on `Option A`. -/
theorem idziakClone_isConstantive {A : Type u} (a₁ : A) (C : Clone A) :
    (idziakClone a₁ C).IsConstantive :=
  const_mem_idziakClone a₁ C

end IdziakExtension

section RestrictionDichotomy

private lemma cloneGen_pos {B : Type u} {G : ∀ n : ℕ, Set ((Fin n → B) → B)}
    {n : ℕ} {f : (Fin n → B) → B} (hf : Clone.CloneGen G f) : 0 < n := by
  induction hf with
  | proj i => exact Fin.pos i
  | comp hm _ _ ih => exact ih ⟨0, hm⟩

private lemma restrict_step_extendOp {A : Type u} {C : Clone A} {m n : ℕ}
    {f : (Fin m → A) → A} (hf : f ∈ C.ops m)
    {t : Fin m → (Fin n → Option A) → Option A}
    (ih : ∀ i : Fin m, (∀ x : Fin n → A, t i (fun j ↦ some (x j)) = none) ∨
      ∃ t₀ ∈ C.ops n, ∀ x : Fin n → A, t i (fun j ↦ some (x j)) = some (t₀ x)) :
    (∀ x : Fin n → A, idziakExtendOp f (fun i ↦ t i (fun j ↦ some (x j))) = none) ∨
      ∃ f₀ ∈ C.ops n, ∀ x : Fin n → A,
        idziakExtendOp f (fun i ↦ t i (fun j ↦ some (x j))) = some (f₀ x) := by
  classical
  by_cases hex : ∃ i : Fin m, ∀ x : Fin n → A, t i (fun j ↦ some (x j)) = none
  · rcases hex with ⟨i, hi⟩
    exact Or.inl fun x ↦ idziakExtendOp_eq_none_of_exists f ⟨i, hi x⟩
  · push Not at hex
    have hex_some : ∀ i : Fin m,
        ∃ t₀ ∈ C.ops n, ∀ x : Fin n → A, t i (fun j ↦ some (x j)) = some (t₀ x) := by
      intro i
      rcases ih i with hnone | hex_i
      · rcases hex i with ⟨x, hx⟩
        exact False.elim (hx (hnone x))
      · exact hex_i
    choose t₀ ht₀_mem ht₀_eq using hex_some
    refine Or.inr ⟨fun x ↦ f (fun i ↦ t₀ i x), C.comp_mem hf ht₀_mem, fun x ↦ ?_⟩
    have harg : (fun i ↦ t i (fun j ↦ some (x j))) = fun i ↦ some (t₀ i x) :=
      funext fun i ↦ ht₀_eq i x
    rw [harg, idziakExtendOp_some]

private lemma restrict_step_mul {A : Type u} (a₁ : A) {C : Clone A} (hC : C.IsConstantive)
    {n : ℕ} (hn : 0 < n) {t : Fin 2 → (Fin n → Option A) → Option A}
    (ih : ∀ i : Fin 2, (∀ x : Fin n → A, t i (fun j ↦ some (x j)) = none) ∨
      ∃ t₀ ∈ C.ops n, ∀ x : Fin n → A, t i (fun j ↦ some (x j)) = some (t₀ x)) :
    (∀ x : Fin n → A,
        idziakMul a₁ (t 0 (fun j ↦ some (x j))) (t 1 (fun j ↦ some (x j))) = none) ∨
      ∃ f₀ ∈ C.ops n, ∀ x : Fin n → A,
        idziakMul a₁ (t 0 (fun j ↦ some (x j))) (t 1 (fun j ↦ some (x j))) = some (f₀ x) := by
  rcases ih 0 with h0 | ⟨t₀, ht₀, h0⟩ <;> rcases ih 1 with h1 | ⟨t₁, ht₁, h1⟩
  · exact Or.inr ⟨fun _ ↦ a₁, hC.const_mem hn a₁, fun x ↦ by simp [h0 x, h1 x]⟩
  · exact Or.inr ⟨t₁, ht₁, fun x ↦ by simp [h0 x, h1 x]⟩
  · exact Or.inr ⟨t₀, ht₀, fun x ↦ by simp [h0 x, h1 x]⟩
  · exact Or.inl fun x ↦ by simp [h0 x, h1 x]

/-- Restriction dichotomy for operations in `idziakClone a₁ C` when `C` is constantive: every
$k$-ary operation $f \in \mathcal{C}^\oplus$ restricts on $A^k$ either to the constant `none`
function or to `some ∘ f₀` for some $f_0 \in \mathcal{C}^{[k]}$. -/
theorem mem_idziakClone_restrict {A : Type u} (a₁ : A) {C : Clone A} (hC : C.IsConstantive)
    {k : ℕ} {f : (Fin k → Option A) → Option A} (hf : f ∈ (idziakClone a₁ C).ops k) :
    (∀ x : Fin k → A, f (fun i ↦ some (x i)) = none) ∨
      ∃ f₀ ∈ C.ops k, ∀ x : Fin k → A, f (fun i ↦ some (x i)) = some (f₀ x) := by
  rw [mem_idziakClone_ops_iff] at hf
  induction hf with
  | proj i => exact Or.inr ⟨fun x ↦ x i, C.proj_mem i, fun _ ↦ rfl⟩
  | @comp m n hm s hs t ht ih =>
    have hn : 0 < n := cloneGen_pos (ht ⟨0, hm⟩)
    cases m with
    | zero => exact False.elim (Nat.lt_irrefl 0 hm)
    | succ m₁ =>
      cases m₁ with
      | zero =>
        rcases hs with ⟨c, rfl⟩ | ⟨f, hf', rfl⟩
        · cases c with
          | none => exact Or.inl fun _ ↦ rfl
          | some a => exact Or.inr ⟨fun _ ↦ a, hC.const_mem hn a, fun _ ↦ rfl⟩
        · exact restrict_step_extendOp hf' ih
      | succ m₂ =>
        cases m₂ with
        | zero =>
          rcases hs with rfl | ⟨f, hf', rfl⟩
          · exact restrict_step_mul a₁ hC hn ih
          · exact restrict_step_extendOp hf' ih
        | succ m₃ =>
          rcases hs with ⟨f, hf', rfl⟩
          exact restrict_step_extendOp hf' ih

/-- If `C` is constantive and $f \in (\mathcal{C}^\oplus)^{[k]}$, then $f$ takes the value `none`
at one tuple $\vec{a} \in A^k$ if and only if it takes the value `none` at every tuple
$\vec{b} \in A^k$. -/
theorem idziakClone_apply_eq_none_iff {A : Type u} (a₁ : A) {C : Clone A} (hC : C.IsConstantive)
    {k : ℕ} {f : (Fin k → Option A) → Option A} (hf : f ∈ (idziakClone a₁ C).ops k)
    (a b : Fin k → A) :
    f (fun i ↦ some (a i)) = none ↔ f (fun i ↦ some (b i)) = none := by
  rcases mem_idziakClone_restrict a₁ hC hf with hnone | ⟨f₀, _, hsome⟩
  · exact iff_of_true (hnone a) (hnone b)
  · exact iff_of_false (by simp [hsome a]) (by simp [hsome b])

end RestrictionDichotomy

section MalcevPreservation

private def idziakNot {A : Type u} (a₁ : A) (u : Option A) : Option A := idziakMul a₁ u u

@[simp] private lemma idziakNot_some {A : Type u} (a₁ x : A) : idziakNot a₁ (some x) = none := rfl
@[simp] private lemma idziakNot_none {A : Type u} (a₁ : A) : idziakNot a₁ none = some a₁ := rfl

private def idziakOr {A : Type u} (a₁ : A) (u v : Option A) : Option A :=
  idziakMul a₁ (idziakNot a₁ u) (idziakNot a₁ v)

@[simp] private lemma idziakOr_some_left {A : Type u} (a₁ x : A) (v : Option A) :
    idziakOr a₁ (some x) v = some a₁ := by cases v <;> rfl
@[simp] private lemma idziakOr_some_right {A : Type u} (a₁ : A) (u : Option A) (y : A) :
    idziakOr a₁ u (some y) = some a₁ := by cases u <;> rfl
@[simp] private lemma idziakOr_none_none {A : Type u} (a₁ : A) :
    idziakOr a₁ none none = none := rfl

private def idziakNor {A : Type u} (a₁ : A) (u v : Option A) : Option A :=
  idziakNot a₁ (idziakOr a₁ u v)

@[simp] private lemma idziakNor_some_left {A : Type u} (a₁ x : A) (v : Option A) :
    idziakNor a₁ (some x) v = none := by simp [idziakNor]
@[simp] private lemma idziakNor_some_right {A : Type u} (a₁ : A) (u : Option A) (y : A) :
    idziakNor a₁ u (some y) = none := by simp [idziakNor]
@[simp] private lemma idziakNor_none_none {A : Type u} (a₁ : A) :
    idziakNor a₁ none none = some a₁ := rfl

private def idziakFst {A : Type u} (u v : Option A) : Option A :=
  idziakExtendOp (fun x : Fin 2 → A ↦ x 0) ![u, v]

@[simp] private lemma idziakFst_some_some {A : Type u} (x y : A) :
    idziakFst (some x) (some y) = some x := by
  have h : (![some x, some y] : Fin 2 → Option A) = fun i ↦ some (![x, y] i) :=
    funext fun i ↦ by fin_cases i <;> rfl
  simp [idziakFst, h]

@[simp] private lemma idziakFst_none_left {A : Type u} (v : Option A) :
    idziakFst none v = none := idziakExtendOp_eq_none_of_exists _ ⟨0, rfl⟩
@[simp] private lemma idziakFst_none_right {A : Type u} (u : Option A) :
    idziakFst u none = none := idziakExtendOp_eq_none_of_exists _ ⟨1, rfl⟩

private def idziakJoinZero {A : Type u} (a₁ : A) (u v : Option A) : Option A :=
  idziakFst (idziakMul a₁ u v) (idziakOr a₁ u v)

@[simp] private lemma idziakJoinZero_none_right {A : Type u} (a₁ : A) (u : Option A) :
    idziakJoinZero a₁ u none = u := by cases u <;> simp [idziakJoinZero]
@[simp] private lemma idziakJoinZero_none_left {A : Type u} (a₁ : A) (v : Option A) :
    idziakJoinZero a₁ none v = v := by cases v <;> simp [idziakJoinZero]

@[simp] private lemma idziakExtendOp_cons_none {A : Type u} {k : ℕ}
    (f : (Fin (k + 1) → A) → A) (x : Fin k → Option A) :
    idziakExtendOp f (Matrix.vecCons none x) = none :=
  idziakExtendOp_eq_none_of_exists f ⟨0, rfl⟩

private def idziakMalOp {A : Type u} (a₁ : A) (p : (Fin 3 → A) → A)
    (x y z : Option A) : Option A :=
  idziakJoinZero a₁
    (idziakJoinZero a₁ (idziakExtendOp p ![x, y, z]) (idziakFst x (idziakNor a₁ y z)))
    (idziakFst z (idziakNor a₁ x y))

private lemma vecCons3_some {A : Type u} (a b c : A) :
    (![some a, some b, some c] : Fin 3 → Option A) = fun i ↦ some (![a, b, c] i) :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma isMalcevOperation_idziakMalOp {A : Type u} (a₁ : A) {p : (Fin 3 → A) → A}
    (hp : IsMalcevOperation (fun a b c ↦ p ![a, b, c])) :
    IsMalcevOperation (idziakMalOp a₁ p) := by
  intro x y
  refine ⟨?_, ?_⟩
  · cases x with
    | none => cases y <;> simp [idziakMalOp]
    | some a =>
      cases y with
      | none =>
        have h0 : idziakExtendOp p ![some a, none, none] = none :=
          idziakExtendOp_eq_none_of_exists p ⟨1, rfl⟩
        simp [idziakMalOp, h0]
      | some b =>
        have h0 : idziakExtendOp p ![some a, some b, some b] = some a := by
          rw [vecCons3_some, idziakExtendOp_some, hp.apply_self_right a b]
        simp [idziakMalOp, h0]
  · cases x with
    | none => cases y <;> simp [idziakMalOp]
    | some a =>
      cases y with
      | none =>
        have h0 : idziakExtendOp p ![some a, some a, none] = none :=
          idziakExtendOp_eq_none_of_exists p ⟨2, rfl⟩
        simp [idziakMalOp, h0]
      | some b =>
        have h0 : idziakExtendOp p ![some a, some a, some b] = some b := by
          rw [vecCons3_some, idziakExtendOp_some, hp.apply_self_left a b]
        simp [idziakMalOp, h0]

private lemma comp₂_mem {B : Type u} {K : Clone B} {k : ℕ}
    {f : (Fin 2 → B) → B} (hf : f ∈ K.ops 2)
    {g₁ g₂ : (Fin k → B) → B} (hg₁ : g₁ ∈ K.ops k) (hg₂ : g₂ ∈ K.ops k) :
    (fun x : Fin k → B ↦ f ![g₁ x, g₂ x]) ∈ K.ops k := by
  have h := K.comp_mem hf (g := ![g₁, g₂]) (fun i ↦ by fin_cases i <;> assumption)
  have heq : (fun x : Fin k → B ↦ f (fun i ↦ (![g₁, g₂] : Fin 2 → (Fin k → B) → B) i x)) =
      fun x ↦ f ![g₁ x, g₂ x] :=
    funext fun x ↦ congrArg f (funext fun i ↦ by fin_cases i <;> rfl)
  rwa [heq] at h

private lemma idziakMalOp_mem_idziakClone {A : Type u} (a₁ : A) {C : Clone A}
    {p : (Fin 3 → A) → A} (hp : p ∈ C.ops 3) :
    (fun w : Fin 3 → Option A ↦ idziakMalOp a₁ p (w 0) (w 1) (w 2)) ∈
      (idziakClone a₁ C).ops 3 := by
  let K := idziakClone a₁ C
  have hmul : (fun x : Fin 2 → Option A ↦ idziakMul a₁ (x 0) (x 1)) ∈ K.ops 2 :=
    idziakMul_mem_idziakClone a₁ C
  have hnot1 : (fun x : Fin 1 → Option A ↦ idziakNot a₁ (x 0)) ∈ K.ops 1 :=
    K.minorOp_mem hmul ![0, 0]
  have hor2 : (fun x : Fin 2 → Option A ↦ idziakOr a₁ (x 0) (x 1)) ∈ K.ops 2 :=
    comp₂_mem hmul (K.minorOp_mem hnot1 ![0]) (K.minorOp_mem hnot1 ![1])
  have hnor2 : (fun x : Fin 2 → Option A ↦ idziakNor a₁ (x 0) (x 1)) ∈ K.ops 2 :=
    K.comp_mem (n := 1) (k := 2) hnot1
      (g := fun _ : Fin 1 ↦ fun x : Fin 2 → Option A ↦ idziakOr a₁ (x 0) (x 1)) (fun _ ↦ hor2)
  have hfst2 : (fun x : Fin 2 → Option A ↦ idziakFst (x 0) (x 1)) ∈ K.ops 2 := by
    have h := idziakExtendOp_mem_idziakClone a₁ (C.proj_mem (0 : Fin 2))
    have heq : idziakExtendOp (fun y : Fin 2 → A ↦ y 0) =
        fun x : Fin 2 → Option A ↦ idziakFst (x 0) (x 1) :=
      funext fun x ↦ congrArg (idziakExtendOp (fun y : Fin 2 → A ↦ y 0))
        (funext fun i ↦ by fin_cases i <;> rfl)
    rwa [heq] at h
  have hjoin2 : (fun x : Fin 2 → Option A ↦ idziakJoinZero a₁ (x 0) (x 1)) ∈ K.ops 2 :=
    comp₂_mem hfst2 hmul hor2
  have ht1 : (fun w : Fin 3 → Option A ↦ idziakExtendOp p ![w 0, w 1, w 2]) ∈ K.ops 3 := by
    have h := idziakExtendOp_mem_idziakClone a₁ hp
    have heq : idziakExtendOp p = fun w : Fin 3 → Option A ↦ idziakExtendOp p ![w 0, w 1, w 2] :=
      funext fun w ↦ congrArg (idziakExtendOp p) (funext fun i ↦ by fin_cases i <;> rfl)
    rwa [heq] at h
  have ht2 : (fun w : Fin 3 → Option A ↦ idziakFst (w 0) (idziakNor a₁ (w 1) (w 2))) ∈ K.ops 3 :=
    comp₂_mem hfst2 (K.proj_mem (0 : Fin 3)) (K.minorOp_mem hnor2 ![1, 2])
  have ht3 : (fun w : Fin 3 → Option A ↦ idziakFst (w 2) (idziakNor a₁ (w 0) (w 1))) ∈ K.ops 3 :=
    comp₂_mem hfst2 (K.proj_mem (2 : Fin 3)) (K.minorOp_mem hnor2 ![0, 1])
  exact comp₂_mem hjoin2 (comp₂_mem hjoin2 ht1 ht2) ht3

/-- Idziak's extension `idziakClone a₁ C` of any Mal'cev clone `C` is a Mal'cev clone on
`Option A`. -/
theorem idziakClone_isMalcev {A : Type u} (a₁ : A) {C : Clone A} (hM : C.IsMalcev) :
    (idziakClone a₁ C).IsMalcev := by
  rcases hM with ⟨p, hp, hmal⟩
  refine ⟨fun w : Fin 3 → Option A ↦ idziakMalOp a₁ p (w 0) (w 1) (w 2),
    idziakMalOp_mem_idziakClone a₁ hp, ?_⟩
  simpa using isMalcevOperation_idziakMalOp a₁ hmal

end MalcevPreservation

section AlgebraicInequivalence

private lemma exists_restrict_some_of_sep {A : Type u} (a₁ : A) {C : Clone A}
    (hC : C.IsConstantive) {k : ℕ} {f₁ f₂ : (Fin k → Option A) → Option A}
    (hf₁ : f₁ ∈ (idziakClone a₁ C).ops k) (hf₂ : f₂ ∈ (idziakClone a₁ C).ops k)
    {a b : Fin k → A} (hb_eq : f₁ (fun i ↦ some (b i)) = f₂ (fun i ↦ some (b i)))
    (hsep : f₁ (fun i ↦ some (a i)) ≠ f₂ (fun i ↦ some (a i))) :
    ∃ g₁ ∈ C.ops k, ∀ x : Fin k → A, f₁ (fun i ↦ some (x i)) = some (g₁ x) := by
  rcases mem_idziakClone_restrict a₁ hC hf₁ with hnone | hex
  · exfalso
    have h1 : f₁ (fun i ↦ some (b i)) = none := hnone b
    have h2 : f₂ (fun i ↦ some (b i)) = none := hb_eq.symm.trans h1
    have h2a : f₂ (fun i ↦ some (a i)) = none :=
      (idziakClone_apply_eq_none_iff a₁ hC hf₂ b a).mp h2
    exact hsep ((hnone a).trans h2a.symm)
  · exact hex

private lemma not_isAlgSet_idziakClone_of_not_isAlgSet {A : Type u} [Nontrivial A] (a₁ : A)
    {C₁ C₂ : Clone A} (hC₂ : C₂.IsConstantive) {k : ℕ} {B : Set (Fin k → A)}
    (hB₁ : C₁.IsAlgSet k B) (hB₂ : ¬ C₂.IsAlgSet k B) :
    ¬ (idziakClone a₁ C₁).AlgEquiv (idziakClone a₁ C₂) := by
  have hk : 0 < k := hB₁.pos
  let B₀ : Set (Fin k → Option A) :=
    {y | (∃ x ∈ B, (fun i ↦ some (x i)) = y) ∨ ∃ i, y i = none}
  have hB₀₁ : (idziakClone a₁ C₁).IsAlgSet k B₀ := by
    rw [Clone.isAlgSet_iff_forall_notMem hk]
    intro c hc
    have hno_none : ¬ ∃ i, c i = none := fun hex ↦ hc (Or.inr hex)
    rcases exists_some_of_not_exists_none hno_none with ⟨c₀, rfl⟩
    have hc₀ : c₀ ∉ B := fun hc₀B ↦ hc (Or.inl ⟨c₀, hc₀B, rfl⟩)
    rcases (Clone.isAlgSet_iff_forall_notMem hk).mp hB₁ c₀ hc₀ with
      ⟨f₁, hf₁, f₂, hf₂, heqOn, hsep⟩
    refine ⟨idziakExtendOp f₁, idziakExtendOp_mem_idziakClone a₁ hf₁,
      idziakExtendOp f₂, idziakExtendOp_mem_idziakClone a₁ hf₂, ?_, ?_⟩
    · intro y hy
      rcases hy with ⟨x, hxB, rfl⟩ | hex
      · simp [heqOn hxB]
      · rw [idziakExtendOp_eq_none_of_exists f₁ hex, idziakExtendOp_eq_none_of_exists f₂ hex]
    · simp [hsep]
  have hB₀₂ : ¬ (idziakClone a₁ C₂).IsAlgSet k B₀ := by
    intro hB₀₂
    apply hB₂
    rw [Clone.isAlgSet_iff_forall_notMem hk]
    intro a ha
    let a₀ : Fin k → Option A := fun i ↦ some (a i)
    have ha₀ : a₀ ∉ B₀ := by
      rintro (⟨x, hxB, hxa⟩ | ⟨i, hi⟩)
      · have hax : x = a := funext fun i ↦ Option.some.inj (congrFun hxa i)
        exact ha (hax ▸ hxB)
      · exact Option.some_ne_none _ hi
    rcases (Clone.isAlgSet_iff_forall_notMem hk).mp hB₀₂ a₀ ha₀ with
      ⟨f₁, hf₁, f₂, hf₂, heqOn, hsep⟩
    have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hempty ↦
      hB₂ (hempty ▸ Clone.isAlgSet_empty_of_isConstantive hC₂ hk)
    rcases hBne with ⟨b, hbB⟩
    have hb_eq : f₁ (fun i ↦ some (b i)) = f₂ (fun i ↦ some (b i)) :=
      heqOn (Or.inl ⟨b, hbB, rfl⟩)
    rcases exists_restrict_some_of_sep a₁ hC₂ hf₁ hf₂ hb_eq hsep with ⟨g₁, hg₁, heq₁⟩
    rcases exists_restrict_some_of_sep a₁ hC₂ hf₂ hf₁ hb_eq.symm hsep.symm with ⟨g₂, hg₂, heq₂⟩
    refine ⟨g₁, hg₁, g₂, hg₂, ?_, ?_⟩
    · intro x hxB
      have h := heqOn (Or.inl ⟨x, hxB, rfl⟩)
      rw [heq₁ x, heq₂ x] at h
      exact Option.some.inj h
    · intro heq_a
      apply hsep
      change f₁ (fun i ↦ some (a i)) = f₂ (fun i ↦ some (a i))
      rw [heq₁ a, heq₂ a, heq_a]
  intro halg
  have hmem : B₀ ∈ (idziakClone a₁ C₂).algSets k := ((Clone.algEquiv_iff.mp halg) k hk) ▸ hB₀₁
  exact hB₀₂ hmem

/-- If `C₁` and `C₂` are constantive clones on a nontrivial carrier `A` that are not algebraically
equivalent, then `idziakClone a₁ C₁` and `idziakClone a₁ C₂` are not algebraically equivalent. -/
theorem not_algEquiv_idziakClone {A : Type u} [Nontrivial A] (a₁ : A) {C₁ C₂ : Clone A}
    (hC₁ : C₁.IsConstantive) (hC₂ : C₂.IsConstantive) (hne : ¬ C₁.AlgEquiv C₂) :
    ¬ (idziakClone a₁ C₁).AlgEquiv (idziakClone a₁ C₂) := by
  rw [Clone.algEquiv_iff] at hne
  push Not at hne
  rcases hne with ⟨k, hk, hsets⟩
  have hex : ∃ B : Set (Fin k → A), ¬ (C₁.IsAlgSet k B ↔ C₂.IsAlgSet k B) := by
    by_contra hall; push Not at hall; exact hsets (Set.ext fun B ↦ hall B)
  rcases hex with ⟨B, hiff⟩
  by_cases hB₁ : C₁.IsAlgSet k B
  · exact not_isAlgSet_idziakClone_of_not_isAlgSet a₁ hC₂ hB₁
      fun hB₂ ↦ hiff ⟨fun _ ↦ hB₂, fun _ ↦ hB₁⟩
  · have hB₂ : C₂.IsAlgSet k B := by
      by_contra hB₂; exact hiff ⟨fun h ↦ False.elim (hB₁ h), fun h ↦ False.elim (hB₂ h)⟩
    exact fun halg ↦ not_isAlgSet_idziakClone_of_not_isAlgSet a₁ hC₁ hB₂ hB₁ halg.symm

private def optionFinEquiv (m : ℕ) : Option (Fin m) ≃ Fin (m + 1) where
  toFun
    | none => 0
    | some i => i.succ
  invFun := Fin.cases none some
  left_inv x := by cases x <;> simp
  right_inv j := by refine Fin.cases ?_ ?_ j <;> simp

/-- Inductive cardinality-lifting theorem: given any sequence of pairwise algebraically
inequivalent constantive Mal'cev clones on `Fin 4`, there exists a sequence of pairwise
algebraically inequivalent constantive Mal'cev clones on `Fin (n + 4)` for every $n \in \mathbb{N}$.
-/
theorem exists_seq_constMalcev_fin_add_four (base : ℕ → Clone (Fin 4))
    (hbase_const : ∀ k, (base k).IsConstantive) (hbase_mal : ∀ k, (base k).IsMalcev)
    (hbase_neq : ∀ i j, i ≠ j → ¬ (base i).AlgEquiv (base j)) :
    ∀ n : ℕ, ∃ seq : ℕ → Clone (Fin (n + 4)),
      (∀ k, (seq k).IsConstantive) ∧ (∀ k, (seq k).IsMalcev) ∧
        (∀ i j, i ≠ j → ¬ (seq i).AlgEquiv (seq j)) := by
  intro n
  induction n with
  | zero => exact ⟨base, hbase_const, hbase_mal, hbase_neq⟩
  | succ n ih =>
    rcases ih with ⟨seq, hconst, hmal, hneq⟩
    let a₁ : Fin (n + 4) := ⟨0, by omega⟩
    let e : Option (Fin (n + 4)) ≃ Fin (n + 1 + 4) :=
      (optionFinEquiv (n + 4)).trans (finCongr (by omega))
    have hnt : Nontrivial (Fin (n + 4)) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
    refine ⟨fun k ↦ (idziakClone a₁ (seq k)).map e, ?_, ?_, ?_⟩
    · exact fun k ↦ (Clone.isConstantive_map_iff e _).mpr (idziakClone_isConstantive a₁ (seq k))
    · exact fun k ↦ (Clone.isMalcev_map_iff e _).mpr (idziakClone_isMalcev a₁ (hmal k))
    · exact fun i j hij halg ↦ not_algEquiv_idziakClone a₁ (hconst i) (hconst j) (hneq i j hij)
        ((Clone.algEquiv_map_iff e _ _).mp halg)

end AlgebraicInequivalence

end Papers.arxiv_2107_11063

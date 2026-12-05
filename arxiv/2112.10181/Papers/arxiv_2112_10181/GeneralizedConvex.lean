module

/-
Source paper attribution (adapted work):
  Author: Zsolt Páles.
  Title: "A maximum theorem for generalized convex functions",
  arXiv:2112.10181 (arXiv:2112.10181v1, 2021-12-19), https://arxiv.org/abs/2112.10181v1.
  Copyright © 2021 Zsolt Páles; source licensed under Creative Commons Attribution 4.0
  International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
  Provided without warranties per Section 5 (Disclaimer of Warranties and Limitation of
  Liability) of CC BY 4.0.
  Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation
  of the source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.Analysis.Convex.MaxAffineEnvelope
public import Mathlib.Analysis.Subadditive
public import Mathlib.Topology.UnitInterval

/-!
# Generalized Convex Functions and the Páles Weight Semigroup

This module formalizes generalized `(op, p, q)`-convex functions and the symmetric dense
multiplicative weight subsemigroup of `[0, 1]` from Section 3 of Zsolt Páles,
*"A maximum theorem for generalized convex functions"* (`arXiv:2112.10181v1`), in Lean with
standard axioms:

1. **Generalized convexity and classical specializations**: for a binary operation
   `op : X → X → X` and real weights `p, q : ℝ`, `IsGenConvex op p q f` expresses
   `∀ x y : X, f (op x y) ≤ p * f x + q * f y`. On convex subsets of real vector spaces with
   restricted midpoint operation `midpointOp`, `(midpointOp hD, 1 / 2, 1 / 2)`-convexity
   coincides with Jensen midpoint convexity (`isGenConvex_midpoint_iff`, implied by
   `ConvexOn.isGenConvex_midpoint` and globally by `ConvexOn.isGenConvex_midpoint_univ`). On types
   with addition, `((· + ·), 1, 1)`-convexity coincides with `Subadditive`
   (`isGenConvex_add_one_one_iff_subadditive`).
2. **Conic-lattice closure properties**: `(op, p, q)`-convex functions are closed under addition,
   finite sums, multiplication by nonnegative/positive scalars, binary pointwise maximum (for
   `0 ≤ p`, `0 ≤ q`), and nonempty finite pointwise suprema (`TauCeti.finsetSupFun`).
3. **Páles weight set and dense subsemigroup**: for `p, q > 0`, the weight set
   `genConvexWeightSet op p q` of ratios `a / (a + b)` (`a, b > 0`) arising from operations
   `op'` preserving `(op, p, q)`-convexity lies in `(0, 1)`, contains `p / (p + q)`, is invariant
   under `s ↦ 1 - s`, is closed under multiplication and positive integer powers, has infimum `0`
   and supremum `1`, meets every closed subinterval `[a, b] ⊂ (0, 1)`, and has closure `[0, 1]`
   (making `genConvexWeightSubsemigroup op p q` a `unitInterval.symm`-invariant dense
   multiplicative subsemigroup of `unitInterval`).

## Main declarations

- `Papers.«arxiv_2112_10181».IsGenConvex`, `Papers.«arxiv_2112_10181».isGenConvex_def`,
  `Papers.«arxiv_2112_10181».isGenConvex_iff`, `Papers.«arxiv_2112_10181».IsGenConvex.apply_le`,
  `Papers.«arxiv_2112_10181».isGenConvex_zero`.
- `Papers.«arxiv_2112_10181».midpointOp`, `Papers.«arxiv_2112_10181».midpointOp_def`,
  `Papers.«arxiv_2112_10181».coe_midpointOp`,
  `Papers.«arxiv_2112_10181».isGenConvex_midpoint_iff`,
  `Papers.«arxiv_2112_10181».ConvexOn.isGenConvex_midpoint`,
  `Papers.«arxiv_2112_10181».ConvexOn.isGenConvex_midpoint_univ`,
  `Papers.«arxiv_2112_10181».isGenConvex_add_one_one_iff_subadditive`.
- `Papers.«arxiv_2112_10181».IsGenConvex.add`, `Papers.«arxiv_2112_10181».IsGenConvex.fun_add`,
  `Papers.«arxiv_2112_10181».IsGenConvex.sum`,
  `Papers.«arxiv_2112_10181».IsGenConvex.smul_of_nonneg`,
  `Papers.«arxiv_2112_10181».IsGenConvex.smul`,
  `Papers.«arxiv_2112_10181».IsGenConvex.const_mul_of_nonneg`,
  `Papers.«arxiv_2112_10181».IsGenConvex.const_mul`,
  `Papers.«arxiv_2112_10181».IsGenConvex.max_of_nonneg`,
  `Papers.«arxiv_2112_10181».IsGenConvex.max`,
  `Papers.«arxiv_2112_10181».IsGenConvex.sup_of_nonneg`,
  `Papers.«arxiv_2112_10181».IsGenConvex.sup`,
  `Papers.«arxiv_2112_10181».IsGenConvex.finsetSupFun`.
- `Papers.«arxiv_2112_10181».genConvexWeightSet`,
  `Papers.«arxiv_2112_10181».genConvexWeightSet_def`,
  `Papers.«arxiv_2112_10181».mem_genConvexWeightSet_iff`,
  `Papers.«arxiv_2112_10181».div_add_mem_genConvexWeightSet`,
  `Papers.«arxiv_2112_10181».genConvexWeightSet_nonempty`,
  `Papers.«arxiv_2112_10181».genConvexWeightSet_inter_Ioo_nonempty`,
  `Papers.«arxiv_2112_10181».genConvexWeightSet_subset_Ioo`,
  `Papers.«arxiv_2112_10181».genConvexWeightSet_subset_Icc`,
  `Papers.«arxiv_2112_10181».bddBelow_genConvexWeightSet`,
  `Papers.«arxiv_2112_10181».bddAbove_genConvexWeightSet`,
  `Papers.«arxiv_2112_10181».one_sub_mem_genConvexWeightSet`,
  `Papers.«arxiv_2112_10181».one_sub_image_genConvexWeightSet_subset`,
  `Papers.«arxiv_2112_10181».one_sub_image_genConvexWeightSet_eq`,
  `Papers.«arxiv_2112_10181».mul_mem_genConvexWeightSet`,
  `Papers.«arxiv_2112_10181».pow_mem_genConvexWeightSet`,
  `Papers.«arxiv_2112_10181».pow_succ_mem_genConvexWeightSet`.
- `Papers.«arxiv_2112_10181».genConvexWeightSubsemigroup`,
  `Papers.«arxiv_2112_10181».genConvexWeightSubsemigroup_def`,
  `Papers.«arxiv_2112_10181».mem_genConvexWeightSubsemigroup_iff`,
  `Papers.«arxiv_2112_10181».symm_mem_genConvexWeightSubsemigroup`,
  `Papers.«arxiv_2112_10181».symm_mem_genConvexWeightSubsemigroup_iff`,
  `Papers.«arxiv_2112_10181».image_coe_genConvexWeightSubsemigroup`,
  `Papers.«arxiv_2112_10181».sInf_genConvexWeightSet`,
  `Papers.«arxiv_2112_10181».sSup_genConvexWeightSet`,
  `Papers.«arxiv_2112_10181».nonempty_genConvexWeightSet_inter_Icc`,
  `Papers.«arxiv_2112_10181».closure_genConvexWeightSet`,
  `Papers.«arxiv_2112_10181».dense_genConvexWeightSubsemigroup`,
  `Papers.«arxiv_2112_10181».genConvexWeightSet_symm_mul_dense`.
- `Papers.«arxiv_2112_10181».isGenConvex_add_one_one_abs`,
  `Papers.«arxiv_2112_10181».not_isGenConvex_add_one_one_sq`,
  `Papers.«arxiv_2112_10181».isGenConvex_midpoint_sq`,
  `Papers.«arxiv_2112_10181».exists_not_isGenConvex_max_neg_weights`,
  `Papers.«arxiv_2112_10181».dyadic_mem_genConvexWeightSet_midpoint`.

## Source correspondence

- `arXiv:2112.10181v1`, Section 3:
  - Definition 7 and Jensen/subadditive specializations (lines 231–237):
    `Papers.«arxiv_2112_10181».IsGenConvex`, `Papers.«arxiv_2112_10181».midpointOp`,
    `Papers.«arxiv_2112_10181».isGenConvex_midpoint_iff`,
    `Papers.«arxiv_2112_10181».ConvexOn.isGenConvex_midpoint`,
    `Papers.«arxiv_2112_10181».ConvexOn.isGenConvex_midpoint_univ`,
    `Papers.«arxiv_2112_10181».isGenConvex_add_one_one_iff_subadditive`.
  - Theorem 8 (line 241): `Papers.«arxiv_2112_10181».IsGenConvex.add`,
    `Papers.«arxiv_2112_10181».IsGenConvex.sum`, `Papers.«arxiv_2112_10181».IsGenConvex.smul`,
    `Papers.«arxiv_2112_10181».IsGenConvex.smul_of_nonneg`,
    `Papers.«arxiv_2112_10181».IsGenConvex.max`,
    `Papers.«arxiv_2112_10181».IsGenConvex.max_of_nonneg`,
    `Papers.«arxiv_2112_10181».IsGenConvex.finsetSupFun`.
  - Lemma 10 (lines 258–296): `Papers.«arxiv_2112_10181».genConvexWeightSet`,
    `Papers.«arxiv_2112_10181».one_sub_image_genConvexWeightSet_subset`,
    `Papers.«arxiv_2112_10181».mul_mem_genConvexWeightSet`,
    `Papers.«arxiv_2112_10181».pow_mem_genConvexWeightSet`,
    `Papers.«arxiv_2112_10181».genConvexWeightSubsemigroup`,
    `Papers.«arxiv_2112_10181».sInf_genConvexWeightSet`,
    `Papers.«arxiv_2112_10181».sSup_genConvexWeightSet`,
    `Papers.«arxiv_2112_10181».nonempty_genConvexWeightSet_inter_Icc`,
    `Papers.«arxiv_2112_10181».closure_genConvexWeightSet`,
    `Papers.«arxiv_2112_10181».dense_genConvexWeightSubsemigroup`,
    `Papers.«arxiv_2112_10181».genConvexWeightSet_symm_mul_dense`.
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.«arxiv_2112_10181»

/-! ### Definition of `(op, p, q)`-convex functions and classical specializations -/

section Defs

variable {X : Type*}

/-- Given a binary operation `op : X → X → X` and real weights `p, q : ℝ`, a real-valued function
`f : X → ℝ` is `(op, p, q)`-convex if `f (op x y) ≤ p * f x + q * f y` for all `x, y : X`. -/
def IsGenConvex (op : X → X → X) (p q : ℝ) (f : X → ℝ) : Prop :=
  ∀ x y : X, f (op x y) ≤ p * f x + q * f y

/-- Definitional characterization of `IsGenConvex`. -/
theorem isGenConvex_def (op : X → X → X) (p q : ℝ) (f : X → ℝ) :
    IsGenConvex op p q f ↔ ∀ x y : X, f (op x y) ≤ p * f x + q * f y :=
  Iff.rfl

@[simp, grind =]
theorem isGenConvex_iff {op : X → X → X} {p q : ℝ} {f : X → ℝ} :
    IsGenConvex op p q f ↔ ∀ x y : X, f (op x y) ≤ p * f x + q * f y :=
  Iff.rfl

/-- Pointwise inequality for an `(op, p, q)`-convex function at `x, y : X`. -/
theorem IsGenConvex.apply_le {op : X → X → X} {p q : ℝ} {f : X → ℝ}
    (hf : IsGenConvex op p q f) (x y : X) :
    f (op x y) ≤ p * f x + q * f y :=
  hf x y

/-- The identically zero function is `(op, p, q)`-convex for every binary operation and weights. -/
theorem isGenConvex_zero (op : X → X → X) (p q : ℝ) :
    IsGenConvex op p q (0 : X → ℝ) := by
  intro x y
  simp

end Defs

section Midpoint

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Restricted midpoint binary operation `(x, y) ↦ midpoint ℝ x y` on a convex subset `D` of a
real vector space. -/
def midpointOp {D : Set E} (hD : Convex ℝ D) (x y : D) : D :=
  ⟨midpoint ℝ (x : E) (y : E), hD.midpoint_mem x.2 y.2⟩

/-- Definitional equality for `midpointOp`. -/
theorem midpointOp_def {D : Set E} (hD : Convex ℝ D) (x y : D) :
    midpointOp hD x y = ⟨midpoint ℝ (x : E) (y : E), hD.midpoint_mem x.2 y.2⟩ := by
  rfl

@[simp, grind =]
theorem coe_midpointOp {D : Set E} (hD : Convex ℝ D) (x y : D) :
    ((midpointOp hD x y : D) : E) = midpoint ℝ (x : E) (y : E) := by
  rfl

/-- On a convex subset `D` of a real vector space, `(midpointOp hD, 1 / 2, 1 / 2)`-convexity of the
restriction `fun x : D ↦ f x` is equivalent to Jensen midpoint convexity of `f` on `D`. -/
theorem isGenConvex_midpoint_iff {D : Set E} (hD : Convex ℝ D) (f : E → ℝ) :
    IsGenConvex (midpointOp hD) (1 / 2) (1 / 2) (fun x : D ↦ f x) ↔
      ∀ x ∈ D, ∀ y ∈ D, f (midpoint ℝ x y) ≤ (1 / 2) * f x + (1 / 2) * f y := by
  rw [isGenConvex_def]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx⟩ ⟨y, hy⟩, fun h x y ↦ h x.1 x.2 y.1 y.2⟩

/-- Every real-valued function convex on a subset `D` of a real vector space is
`(midpointOp hf.1, 1 / 2, 1 / 2)`-convex on `D`. -/
theorem ConvexOn.isGenConvex_midpoint {D : Set E} {f : E → ℝ} (hf : ConvexOn ℝ D f) :
    IsGenConvex (midpointOp hf.1) (1 / 2) (1 / 2) (fun x : D ↦ f x) := by
  rw [isGenConvex_midpoint_iff]
  intro x hx y hy
  have h := hf.2 hx hy (by positivity : (0 : ℝ) ≤ 2⁻¹) (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  simpa only [midpoint_eq_smul_add, invOf_eq_inv, smul_add, smul_eq_mul, one_div] using h

/-- Every globally convex real-valued function `ConvexOn ℝ Set.univ f` on a real vector space is
`(midpoint ℝ, 1 / 2, 1 / 2)`-convex. -/
theorem ConvexOn.isGenConvex_midpoint_univ {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    IsGenConvex (midpoint ℝ : E → E → E) (1 / 2) (1 / 2) f := by
  intro x y
  exact (isGenConvex_midpoint_iff hf.1 f).1 (ConvexOn.isGenConvex_midpoint hf) x (Set.mem_univ x)
    y (Set.mem_univ y)

end Midpoint

section Subadditive

/-- On any type equipped with addition, `((· + ·), 1, 1)`-convexity is equivalent to
subadditivity. -/
@[grind =]
theorem isGenConvex_add_one_one_iff_subadditive {X : Type*} [Add X] {f : X → ℝ} :
    IsGenConvex (· + ·) 1 1 f ↔ Subadditive f := by
  simp only [isGenConvex_def, one_mul]
  rfl

end Subadditive

/-! ### Conic and lattice closure properties -/

section ClosureProperties

variable {X : Type*} {op : X → X → X} {p q : ℝ}

/-- The sum `f + g` of two `(op, p, q)`-convex functions is `(op, p, q)`-convex. -/
theorem IsGenConvex.add {f g : X → ℝ} (hf : IsGenConvex op p q f) (hg : IsGenConvex op p q g) :
    IsGenConvex op p q (f + g) := by
  intro x y
  simp only [Pi.add_apply]
  linarith [hf.apply_le x y, hg.apply_le x y]

/-- The pointwise sum `fun x ↦ f x + g x` of two `(op, p, q)`-convex functions is
`(op, p, q)`-convex. -/
theorem IsGenConvex.fun_add {f g : X → ℝ} (hf : IsGenConvex op p q f)
    (hg : IsGenConvex op p q g) :
    IsGenConvex op p q (fun x ↦ f x + g x) :=
  hf.add hg

/-- Any finite sum of `(op, p, q)`-convex functions over a `Finset` is `(op, p, q)`-convex. -/
theorem IsGenConvex.sum {ι : Type*} {s : Finset ι} {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, IsGenConvex op p q (f i)) :
    IsGenConvex op p q (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro x y
    simp
  | insert i s his ih =>
    have hi : IsGenConvex op p q (f i) := hf i (Finset.mem_insert_self i s)
    have hs : IsGenConvex op p q (fun x ↦ ∑ j ∈ s, f j x) :=
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    intro x y
    simp only [Finset.sum_insert his]
    exact (hi.fun_add hs).apply_le x y

/-- Scaling an `(op, p, q)`-convex function by a nonnegative real scalar preserves
`(op, p, q)`-convexity. -/
theorem IsGenConvex.smul_of_nonneg {c : ℝ} {f : X → ℝ} (hc : 0 ≤ c) (hf : IsGenConvex op p q f) :
    IsGenConvex op p q (c • f) := by
  intro x y
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith [hf.apply_le x y]

/-- Scaling an `(op, p, q)`-convex function by a positive real scalar preserves
`(op, p, q)`-convexity. -/
theorem IsGenConvex.smul {c : ℝ} {f : X → ℝ} (hc : 0 < c) (hf : IsGenConvex op p q f) :
    IsGenConvex op p q (c • f) :=
  hf.smul_of_nonneg hc.le

/-- Pointwise multiplication of an `(op, p, q)`-convex function by a nonnegative real constant
preserves `(op, p, q)`-convexity. -/
theorem IsGenConvex.const_mul_of_nonneg {c : ℝ} {f : X → ℝ} (hc : 0 ≤ c)
    (hf : IsGenConvex op p q f) :
    IsGenConvex op p q (fun x ↦ c * f x) :=
  hf.smul_of_nonneg hc

/-- Pointwise multiplication of an `(op, p, q)`-convex function by a positive real constant
preserves `(op, p, q)`-convexity. -/
theorem IsGenConvex.const_mul {c : ℝ} {f : X → ℝ} (hc : 0 < c) (hf : IsGenConvex op p q f) :
    IsGenConvex op p q (fun x ↦ c * f x) :=
  hf.smul hc

/-- For nonnegative weights `0 ≤ p` and `0 ≤ q`, the pointwise maximum of two `(op, p, q)`-convex
functions is `(op, p, q)`-convex. -/
theorem IsGenConvex.max_of_nonneg {f g : X → ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : IsGenConvex op p q f) (hg : IsGenConvex op p q g) :
    IsGenConvex op p q (fun x ↦ max (f x) (g x)) := by
  intro x y
  refine max_le ?_ ?_
  · nlinarith [hf.apply_le x y, le_max_left (f x) (g x), le_max_left (f y) (g y)]
  · nlinarith [hg.apply_le x y, le_max_right (f x) (g x), le_max_right (f y) (g y)]

/-- For positive weights `0 < p` and `0 < q`, the pointwise maximum of two `(op, p, q)`-convex
functions is `(op, p, q)`-convex. -/
theorem IsGenConvex.max {f g : X → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hf : IsGenConvex op p q f) (hg : IsGenConvex op p q g) :
    IsGenConvex op p q (fun x ↦ max (f x) (g x)) :=
  hf.max_of_nonneg hp.le hq.le hg

/-- For nonnegative weights `0 ≤ p` and `0 ≤ q`, the lattice supremum `f ⊔ g` of two
`(op, p, q)`-convex functions is `(op, p, q)`-convex. -/
theorem IsGenConvex.sup_of_nonneg {f g : X → ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hf : IsGenConvex op p q f) (hg : IsGenConvex op p q g) :
    IsGenConvex op p q (f ⊔ g) :=
  hf.max_of_nonneg hp hq hg

/-- For positive weights `0 < p` and `0 < q`, the lattice supremum `f ⊔ g` of two
`(op, p, q)`-convex functions is `(op, p, q)`-convex. -/
theorem IsGenConvex.sup {f g : X → ℝ} (hp : 0 < p) (hq : 0 < q)
    (hf : IsGenConvex op p q f) (hg : IsGenConvex op p q g) :
    IsGenConvex op p q (f ⊔ g) :=
  hf.max hp hq hg

/-- For nonnegative weights `0 ≤ p` and `0 ≤ q`, the finite pointwise supremum
`TauCeti.finsetSupFun s hne f` of `(op, p, q)`-convex functions over a nonempty `Finset` is
`(op, p, q)`-convex. -/
theorem IsGenConvex.finsetSupFun {ι : Type*} {s : Finset ι} (hne : s.Nonempty) {f : ι → X → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : ∀ i ∈ s, IsGenConvex op p q (f i)) :
    IsGenConvex op p q (TauCeti.finsetSupFun s hne f) := by
  intro x y
  refine (TauCeti.finsetSupFun_le_iff hne f).2 fun i hi ↦ ?_
  nlinarith [(hf i hi).apply_le x y, TauCeti.le_finsetSupFun hne f hi x,
    TauCeti.le_finsetSupFun hne f hi y]

end ClosureProperties

/-! ### The Páles weight set and dense subsemigroup of `[0, 1]` -/

section WeightSet

variable {X : Type*}

/-- For a binary operation `op : X → X → X` and real parameters `p, q : ℝ`, the Páles weight set
consists of all ratios `a / (a + b)` with `0 < a` and `0 < b` for which there exists a binary
operation `op' : X → X → X` making every `(op, p, q)`-convex function `(op', a, b)`-convex. -/
def genConvexWeightSet (op : X → X → X) (p q : ℝ) : Set ℝ :=
  {s : ℝ | ∃ (op' : X → X → X) (a b : ℝ),
    0 < a ∧ 0 < b ∧
    (∀ f : X → ℝ, IsGenConvex op p q f → IsGenConvex op' a b f) ∧
    s = a / (a + b)}

/-- Definitional equality for `genConvexWeightSet`. -/
theorem genConvexWeightSet_def (op : X → X → X) (p q : ℝ) :
    genConvexWeightSet op p q =
      {s : ℝ | ∃ (op' : X → X → X) (a b : ℝ),
        0 < a ∧ 0 < b ∧
        (∀ f : X → ℝ, IsGenConvex op p q f → IsGenConvex op' a b f) ∧
        s = a / (a + b)} := by
  rfl

@[simp, grind =]
theorem mem_genConvexWeightSet_iff {op : X → X → X} {p q s : ℝ} :
    s ∈ genConvexWeightSet op p q ↔
      ∃ (op' : X → X → X) (a b : ℝ),
        0 < a ∧ 0 < b ∧
        (∀ f : X → ℝ, IsGenConvex op p q f → IsGenConvex op' a b f) ∧
        s = a / (a + b) :=
  Iff.rfl

/-- For `0 < p` and `0 < q`, the base weight ratio `p / (p + q)` belongs to
`genConvexWeightSet op p q`, witnessed by `op`, `p`, and `q` themselves. -/
theorem div_add_mem_genConvexWeightSet (op : X → X → X) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p / (p + q) ∈ genConvexWeightSet op p q :=
  ⟨op, p, q, hp, hq, fun _ hf ↦ hf, rfl⟩

/-- Every element of `genConvexWeightSet op p q` lies strictly between `0` and `1`. -/
theorem genConvexWeightSet_subset_Ioo (op : X → X → X) (p q : ℝ) :
    genConvexWeightSet op p q ⊆ Set.Ioo 0 1 := by
  rintro _ ⟨_, a, b, ha, hb, _, rfl⟩
  exact ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).2 (lt_add_of_pos_right a hb)⟩

/-- Every element of `genConvexWeightSet op p q` lies in `[0, 1]`. -/
theorem genConvexWeightSet_subset_Icc (op : X → X → X) (p q : ℝ) :
    genConvexWeightSet op p q ⊆ Set.Icc 0 1 :=
  (genConvexWeightSet_subset_Ioo op p q).trans Set.Ioo_subset_Icc_self

/-- For `0 < p` and `0 < q`, `genConvexWeightSet op p q` is nonempty. -/
theorem genConvexWeightSet_nonempty (op : X → X → X) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (genConvexWeightSet op p q).Nonempty :=
  ⟨p / (p + q), div_add_mem_genConvexWeightSet op hp hq⟩

/-- For `0 < p` and `0 < q`, `genConvexWeightSet op p q ∩ (0, 1)` is nonempty. -/
theorem genConvexWeightSet_inter_Ioo_nonempty (op : X → X → X) {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) :
    (genConvexWeightSet op p q ∩ Set.Ioo 0 1).Nonempty :=
  ⟨p / (p + q), div_add_mem_genConvexWeightSet op hp hq,
    genConvexWeightSet_subset_Ioo op p q (div_add_mem_genConvexWeightSet op hp hq)⟩

/-- `genConvexWeightSet op p q` is bounded below (by `0`). -/
theorem bddBelow_genConvexWeightSet (op : X → X → X) (p q : ℝ) :
    BddBelow (genConvexWeightSet op p q) :=
  bddBelow_Icc.mono (genConvexWeightSet_subset_Icc op p q)

/-- `genConvexWeightSet op p q` is bounded above (by `1`). -/
theorem bddAbove_genConvexWeightSet (op : X → X → X) (p q : ℝ) :
    BddAbove (genConvexWeightSet op p q) :=
  bddAbove_Icc.mono (genConvexWeightSet_subset_Icc op p q)

/-- Central symmetry of `genConvexWeightSet`: if `s ∈ genConvexWeightSet op p q`, then
`1 - s ∈ genConvexWeightSet op p q`, witnessed by swapping arguments `(x, y) ↦ op' y x` and
weights `(b, a)`. -/
theorem one_sub_mem_genConvexWeightSet {op : X → X → X} {p q s : ℝ}
    (hs : s ∈ genConvexWeightSet op p q) :
    1 - s ∈ genConvexWeightSet op p q := by
  obtain ⟨op', a, b, ha, hb, hconv, rfl⟩ := hs
  refine ⟨fun x y ↦ op' y x, b, a, hb, ha, fun f hf x y ↦ ?_, ?_⟩
  · linarith [(hconv f hf).apply_le y x]
  · have hab : a + b ≠ 0 := (add_pos ha hb).ne'
    have hba : b + a ≠ 0 := (add_pos hb ha).ne'
    field_simp
    ring

/-- Setwise symmetry `(1 - ·) '' S ⊆ S` for `S = genConvexWeightSet op p q`. -/
theorem one_sub_image_genConvexWeightSet_subset (op : X → X → X) (p q : ℝ) :
    (fun s ↦ 1 - s) '' genConvexWeightSet op p q ⊆ genConvexWeightSet op p q := by
  rintro _ ⟨s, hs, rfl⟩
  exact one_sub_mem_genConvexWeightSet hs

/-- Because `s ↦ 1 - s` is an involution, `(1 - ·) '' S = S` for `S = genConvexWeightSet op p q`. -/
theorem one_sub_image_genConvexWeightSet_eq (op : X → X → X) (p q : ℝ) :
    (fun s ↦ 1 - s) '' genConvexWeightSet op p q = genConvexWeightSet op p q := by
  refine Set.Subset.antisymm (one_sub_image_genConvexWeightSet_subset op p q) fun s hs ↦ ?_
  exact ⟨1 - s, one_sub_mem_genConvexWeightSet hs, sub_sub_cancel 1 s⟩

/-- Multiplicative closure of `genConvexWeightSet`: if `s, t ∈ genConvexWeightSet op p q`, then
`s * t ∈ genConvexWeightSet op p q`, witnessed by `(x, y) ↦ op₂ (op₁ x y) (op₁ y y)` with weights
`a * c` and `b * c + a * d + b * d`. -/
theorem mul_mem_genConvexWeightSet {op : X → X → X} {p q s t : ℝ}
    (hs : s ∈ genConvexWeightSet op p q) (ht : t ∈ genConvexWeightSet op p q) :
    s * t ∈ genConvexWeightSet op p q := by
  obtain ⟨op₁, a, b, ha, hb, hconv₁, rfl⟩ := hs
  obtain ⟨op₂, c, d, hc, hd, hconv₂, rfl⟩ := ht
  refine ⟨fun x y ↦ op₂ (op₁ x y) (op₁ y y), a * c, b * c + a * d + b * d,
    by positivity, by positivity, fun f hf x y ↦ ?_, ?_⟩
  · have hf₁ := hconv₁ f hf
    have hf₂ := hconv₂ f hf
    have hstep₁ := hf₂.apply_le (op₁ x y) (op₁ y y)
    have hstep₂ := hf₁.apply_le x y
    have hstep₃ := hf₁.apply_le y y
    nlinarith
  · rw [div_mul_div_comm]
    congr 1
    ring

/-- Every positive integer power `s ^ n` (`1 ≤ n`) of an element `s ∈ genConvexWeightSet op p q`
belongs to `genConvexWeightSet op p q`. -/
theorem pow_mem_genConvexWeightSet {op : X → X → X} {p q s : ℝ}
    (hs : s ∈ genConvexWeightSet op p q) {n : ℕ} (hn : 1 ≤ n) :
    s ^ n ∈ genConvexWeightSet op p q := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => simpa only [zero_add, pow_one] using hs
  | succ k ih =>
    rw [Nat.add_right_comm, pow_succ]
    exact mul_mem_genConvexWeightSet ih hs

/-- Convenience form of positive-power closure for `n + 1`. -/
theorem pow_succ_mem_genConvexWeightSet {op : X → X → X} {p q s : ℝ}
    (hs : s ∈ genConvexWeightSet op p q) (n : ℕ) :
    s ^ (n + 1) ∈ genConvexWeightSet op p q :=
  pow_mem_genConvexWeightSet hs (Nat.le_add_left 1 n)

/-- The Páles weight set bundled as a multiplicative subsemigroup of
`unitInterval = Set.Icc 0 1`. -/
def genConvexWeightSubsemigroup (op : X → X → X) (p q : ℝ) : Subsemigroup unitInterval where
  carrier := {x : unitInterval | (x : ℝ) ∈ genConvexWeightSet op p q}
  mul_mem' hx hy := mul_mem_genConvexWeightSet hx hy

/-- Definitional carrier equality for `genConvexWeightSubsemigroup`. -/
theorem genConvexWeightSubsemigroup_def (op : X → X → X) (p q : ℝ) :
    (genConvexWeightSubsemigroup op p q : Set unitInterval) =
      {x : unitInterval | (x : ℝ) ∈ genConvexWeightSet op p q} := by
  rfl

@[simp, grind =]
theorem mem_genConvexWeightSubsemigroup_iff {op : X → X → X} {p q : ℝ} {x : unitInterval} :
    x ∈ genConvexWeightSubsemigroup op p q ↔ (x : ℝ) ∈ genConvexWeightSet op p q :=
  Iff.rfl

/-- Invariance of `genConvexWeightSubsemigroup` under the central symmetry `unitInterval.symm`. -/
theorem symm_mem_genConvexWeightSubsemigroup {op : X → X → X} {p q : ℝ} {x : unitInterval}
    (hx : x ∈ genConvexWeightSubsemigroup op p q) :
    unitInterval.symm x ∈ genConvexWeightSubsemigroup op p q :=
  one_sub_mem_genConvexWeightSet hx

/-- Central-symmetry equivalence for membership in `genConvexWeightSubsemigroup`. -/
@[grind =]
theorem symm_mem_genConvexWeightSubsemigroup_iff {op : X → X → X} {p q : ℝ} {x : unitInterval} :
    unitInterval.symm x ∈ genConvexWeightSubsemigroup op p q ↔
      x ∈ genConvexWeightSubsemigroup op p q :=
  ⟨fun h ↦ unitInterval.symm_symm x ▸ symm_mem_genConvexWeightSubsemigroup h,
    symm_mem_genConvexWeightSubsemigroup⟩

/-- Coercing `genConvexWeightSubsemigroup op p q` from `unitInterval` to `ℝ` recovers
`genConvexWeightSet op p q`. -/
theorem image_coe_genConvexWeightSubsemigroup (op : X → X → X) (p q : ℝ) :
    (Subtype.val : unitInterval → ℝ) '' (genConvexWeightSubsemigroup op p q : Set unitInterval) =
      genConvexWeightSet op p q := by
  ext s
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hs
    exact ⟨⟨s, genConvexWeightSet_subset_Icc op p q hs⟩, hs, rfl⟩

/-- For `0 < p` and `0 < q`, the infimum of `genConvexWeightSet op p q` is `0`. -/
theorem sInf_genConvexWeightSet (op : X → X → X) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    sInf (genConvexWeightSet op p q) = 0 := by
  have hne := genConvexWeightSet_nonempty op hp hq
  have hbdd := bddBelow_genConvexWeightSet op p q
  have hge : 0 ≤ sInf (genConvexWeightSet op p q) :=
    le_csInf hne fun s hs ↦ (genConvexWeightSet_subset_Icc op p q hs).1
  refine le_antisymm ?_ hge
  by_contra! hpos
  have hs₀ : p / (p + q) ∈ genConvexWeightSet op p q := div_add_mem_genConvexWeightSet op hp hq
  obtain ⟨hs₀_pos, hs₀_lt⟩ := genConvexWeightSet_subset_Ioo op p q hs₀
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hs₀_lt
  have hpow_mem : (p / (p + q)) ^ (n + 1) ∈ genConvexWeightSet op p q :=
    pow_succ_mem_genConvexWeightSet hs₀ n
  have hpow_lt : (p / (p + q)) ^ (n + 1) < sInf (genConvexWeightSet op p q) := by
    calc (p / (p + q)) ^ (n + 1)
        = (p / (p + q)) ^ n * (p / (p + q)) := pow_succ _ _
      _ ≤ (p / (p + q)) ^ n * 1 :=
          mul_le_mul_of_nonneg_left hs₀_lt.le (pow_nonneg hs₀_pos.le n)
      _ = (p / (p + q)) ^ n := mul_one _
      _ < sInf (genConvexWeightSet op p q) := hn
  linarith [csInf_le hbdd hpow_mem]

/-- For `0 < p` and `0 < q`, the supremum of `genConvexWeightSet op p q` is `1`. -/
theorem sSup_genConvexWeightSet (op : X → X → X) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    sSup (genConvexWeightSet op p q) = 1 := by
  have hne := genConvexWeightSet_nonempty op hp hq
  have hbdd := bddAbove_genConvexWeightSet op p q
  have hle : sSup (genConvexWeightSet op p q) ≤ 1 :=
    csSup_le hne fun s hs ↦ (genConvexWeightSet_subset_Icc op p q hs).2
  refine le_antisymm hle ?_
  by_contra! hlt
  have hε : sInf (genConvexWeightSet op p q) < 1 - sSup (genConvexWeightSet op p q) := by
    rw [sInf_genConvexWeightSet op hp hq]
    linarith
  obtain ⟨s, hs, hs_lt⟩ := exists_lt_of_csInf_lt hne hε
  have h1s : 1 - s ≤ sSup (genConvexWeightSet op p q) :=
    le_csSup hbdd (one_sub_mem_genConvexWeightSet hs)
  linarith

/-- For `0 < p`, `0 < q`, and any `0 < a < b < 1`, the Páles weight set meets `[a, b]`. -/
theorem nonempty_genConvexWeightSet_inter_Icc (op : X → X → X) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (genConvexWeightSet op p q ∩ Set.Icc a b).Nonempty := by
  have hb_pos : 0 < b := ha.trans hab
  have hab_lt_one : a / b < sSup (genConvexWeightSet op p q) := by
    rw [sSup_genConvexWeightSet op hp hq]
    exact (div_lt_one hb_pos).2 hab
  obtain ⟨s, hs, hab_s⟩ := exists_lt_of_lt_csSup (genConvexWeightSet_nonempty op hp hq) hab_lt_one
  obtain ⟨hs_pos, hs_lt_one⟩ := genConvexWeightSet_subset_Ioo op p q hs
  have ha_lt_sb : a < s * b := (div_lt_iff₀ hb_pos).1 hab_s
  have hex : ∃ k : ℕ, s ^ (k + 1) ≤ b := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hb_pos hs_lt_one
    refine ⟨m, ?_⟩
    calc s ^ (m + 1) = s ^ m * s := pow_succ s m
      _ ≤ s ^ m * 1 := mul_le_mul_of_nonneg_left hs_lt_one.le (pow_nonneg hs_pos.le m)
      _ ≤ b := by linarith
  classical
  let k := Nat.find hex
  have hk_le : s ^ (k + 1) ≤ b := Nat.find_spec hex
  have ha_le : a ≤ s ^ (k + 1) := by
    rcases eq_or_ne k 0 with hk0 | hk_ne
    · rw [hk0, zero_add, pow_one]
      nlinarith
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
      have hm_lt : m < k := hm ▸ Nat.lt_succ_self m
      have hb_lt : b < s ^ (m + 1) := not_le.1 (Nat.find_min hex hm_lt)
      rw [hm, pow_succ' s (m + 1)]
      nlinarith [mul_lt_mul_of_pos_left hb_lt hs_pos]
  exact ⟨s ^ (k + 1), pow_succ_mem_genConvexWeightSet hs k, ha_le, hk_le⟩

/-- For `0 < p` and `0 < q`, the topological closure of `genConvexWeightSet op p q` in `ℝ` is
`[0, 1]`. -/
theorem closure_genConvexWeightSet (op : X → X → X) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    closure (genConvexWeightSet op p q) = Set.Icc 0 1 := by
  refine Set.Subset.antisymm
    (closure_minimal (genConvexWeightSet_subset_Icc op p q) isClosed_Icc) fun x hx ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  let u := max (0 : ℝ) (x - ε)
  let v := min (1 : ℝ) (x + ε)
  have hu0 : 0 ≤ u := le_max_left _ _
  have hux : x - ε ≤ u := le_max_right _ _
  have hv1 : v ≤ 1 := min_le_left _ _
  have hvx : v ≤ x + ε := min_le_right _ _
  have huv : u < v :=
    max_lt (lt_min zero_lt_one (by linarith [hx.1])) (lt_min (by linarith [hx.2]) (by linarith))
  have ha : 0 < (2 * u + v) / 3 := by linarith
  have hab : (2 * u + v) / 3 < (u + 2 * v) / 3 := by linarith
  have hb : (u + 2 * v) / 3 < 1 := by linarith
  obtain ⟨y, hyS, hay, hyb⟩ := nonempty_genConvexWeightSet_inter_Icc op hp hq ha hab hb
  refine ⟨y, hyS, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- For `0 < p` and `0 < q`, `genConvexWeightSubsemigroup op p q` is dense in `unitInterval`. -/
theorem dense_genConvexWeightSubsemigroup (op : X → X → X) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Dense (genConvexWeightSubsemigroup op p q : Set unitInterval) := by
  rw [Metric.dense_iff]
  intro x ε hε
  have hx_cl : (x : ℝ) ∈ closure (genConvexWeightSet op p q) := by
    rw [closure_genConvexWeightSet op hp hq]
    exact x.2
  obtain ⟨y, hyS, hdist⟩ := Metric.mem_closure_iff.1 hx_cl ε hε
  refine ⟨⟨y, genConvexWeightSet_subset_Icc op p q hyS⟩, ?_, hyS⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]
  exact hdist

/-- Combined statement of the symmetry, multiplicative subsemigroup structure, and topological
density of the Páles weight set `genConvexWeightSet op p q` in `[0, 1]` for `0 < p` and `0 < q`. -/
theorem genConvexWeightSet_symm_mul_dense (op : X → X → X) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    genConvexWeightSet op p q ⊆ Set.Icc 0 1 ∧
      (fun s ↦ 1 - s) '' genConvexWeightSet op p q ⊆ genConvexWeightSet op p q ∧
      (∀ s ∈ genConvexWeightSet op p q, ∀ t ∈ genConvexWeightSet op p q,
        s * t ∈ genConvexWeightSet op p q) ∧
      closure (genConvexWeightSet op p q) = Set.Icc 0 1 ∧
      Dense (genConvexWeightSubsemigroup op p q : Set unitInterval) :=
  ⟨genConvexWeightSet_subset_Icc op p q,
    one_sub_image_genConvexWeightSet_subset op p q,
    fun _ hs _ ht ↦ mul_mem_genConvexWeightSet hs ht,
    closure_genConvexWeightSet op hp hq,
    dense_genConvexWeightSubsemigroup op hp hq⟩

end WeightSet

/-! ### Concrete benchmark and separation witnesses on `ℝ` -/

section Benchmarks

/-- The absolute value `x ↦ |x|` on `ℝ` is `((· + ·), 1, 1)`-convex (subadditive). -/
theorem isGenConvex_add_one_one_abs : IsGenConvex (· + ·) 1 1 (fun x : ℝ ↦ |x|) := by
  intro x y
  simpa only [one_mul] using abs_add_le x y

/-- The quadratic function `x ↦ x ^ 2` on `ℝ` is not `((· + ·), 1, 1)`-convex. -/
theorem not_isGenConvex_add_one_one_sq : ¬ IsGenConvex (· + ·) 1 1 (fun x : ℝ ↦ x ^ 2) := by
  intro h
  have h1 := h.apply_le 1 1
  norm_num at h1

/-- The quadratic function `x ↦ x ^ 2` on `ℝ` is `(midpoint ℝ, 1 / 2, 1 / 2)`-convex. -/
theorem isGenConvex_midpoint_sq :
    IsGenConvex (midpoint ℝ : ℝ → ℝ → ℝ) (1 / 2) (1 / 2) (fun x : ℝ ↦ x ^ 2) := by
  intro x y
  rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
  nlinarith [sq_nonneg (x - y)]

/-- Nonnegativity of the weights `p` and `q` in `IsGenConvex.max_of_nonneg` cannot be dropped:
for `p = -1` and `q = -1`, there exist two `(op, -1, -1)`-convex functions on `ℝ` whose pointwise
maximum fails to be `(op, -1, -1)`-convex. -/
theorem exists_not_isGenConvex_max_neg_weights :
    ∃ (op : ℝ → ℝ → ℝ) (f g : ℝ → ℝ),
      IsGenConvex op (-1) (-1) f ∧
      IsGenConvex op (-1) (-1) g ∧
      ¬ IsGenConvex op (-1) (-1) (fun x ↦ max (f x) (g x)) := by
  classical
  refine ⟨fun _ _ ↦ 0, 0, fun x ↦ if x = 1 then 1 else -4,
    isGenConvex_zero _ _ _, ?_, ?_⟩
  · intro x y
    have hx : (if x = (1 : ℝ) then (1 : ℝ) else -4) ≤ 1 := by split_ifs <;> norm_num
    have hy : (if y = (1 : ℝ) then (1 : ℝ) else -4) ≤ 1 := by split_ifs <;> norm_num
    have h0 : (if (0 : ℝ) = 1 then (1 : ℝ) else -4) = -4 := by norm_num
    dsimp only
    rw [h0]
    linarith
  · intro hmax
    have h1 := hmax.apply_le 1 1
    norm_num at h1

/-- Every dyadic power `(1 / 2) ^ n` (`1 ≤ n`) and its reflection `1 - (1 / 2) ^ n` belong to the
Páles weight set of `(midpoint ℝ, 1 / 2, 1 / 2)` on `ℝ`. -/
theorem dyadic_mem_genConvexWeightSet_midpoint {n : ℕ} (hn : 1 ≤ n) :
    ((1 / 2 : ℝ) ^ n ∈ genConvexWeightSet (midpoint ℝ : ℝ → ℝ → ℝ) (1 / 2) (1 / 2)) ∧
      (1 - (1 / 2 : ℝ) ^ n ∈ genConvexWeightSet (midpoint ℝ : ℝ → ℝ → ℝ) (1 / 2) (1 / 2)) := by
  have hhalf : (1 / 2 : ℝ) ∈ genConvexWeightSet (midpoint ℝ : ℝ → ℝ → ℝ) (1 / 2) (1 / 2) := by
    have hmem := div_add_mem_genConvexWeightSet (midpoint ℝ : ℝ → ℝ → ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [show (1 / 2 : ℝ) / (1 / 2 + 1 / 2) = 1 / 2 by norm_num] at hmem
  have hpow := pow_mem_genConvexWeightSet hhalf hn
  exact ⟨hpow, one_sub_mem_genConvexWeightSet hpow⟩

end Benchmarks

end Papers.«arxiv_2112_10181»

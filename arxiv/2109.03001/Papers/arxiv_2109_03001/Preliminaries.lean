module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijia Yang, Yong Xia, Shu Wang, "Unifying
   Farkas lemma and S-lemma: new theory and applications in nonquadratic nonconvex
   optimization", arXiv:2109.03001, https://arxiv.org/abs/2109.03001. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.YakubovichSLemma
public import Mathlib.Analysis.Convex.Intrinsic

import PaperLib.Optimization.IntegerProgramming.Farkas

/-!
# Preliminaries: Alternative Theorems, Quadratic Functions, and Joint-Range Convexity

This module formalizes the preliminary notation, quadratic carriers, and classical theorems of the
alternative and hidden convexity from `arXiv:2109.03001` under standard Lean axioms:

1. **Two-valued real sign function and relative-interior ray helper**:
   `realSign a` equals `-1` when `a < 0` and `1` when `0 ≤ a`, satisfying `realSign a ^ 2 = 1` and
   `-realSign a * a = -|a|`, together with membership of positive reals in
   `intrinsicInterior ℝ (Set.Ici (0 : ℝ))`.
2. **Inhomogeneous quadratic functions, matrix symmetrization, and joint-range carriers**:
   `quadFun A a p x = x ⬝ᵥ A *ᵥ x + a ⬝ᵥ x + p`, symmetric-part projection
   `symmPart A = (1 / 2 : ℝ) • (A + Aᵀ)` bridging arbitrary square matrices to
   `Matrix.inhomogQuad`, and planar joint-range maps `jointRange`, `homogPart`, and `linearPart`.
3. **Classical theorems of the alternative and Dines's joint-range convexity**:
   Farkas's lemma for nonnegative linear systems (`farkas_lemma`), the extended Farkas lemma for
   finite convex inequality systems under Slater's strict feasibility condition on the relative
   interior (`extended_farkas_lemma_of_mem`, `extended_farkas_lemma`), Yakubovich's inhomogeneous
   $\mathcal{S}$-lemma (`s_lemma`), and Dines's convexity theorem for the joint range of two
   homogeneous quadratic forms (`dines_theorem`, `convex_range_homogPart`).

## Main declarations

- `Papers.arxiv_2109_03001.realSign`: paper sign convention returning `-1` on `(-∞, 0)` and `1`
  on `[0, ∞)`.
- `Papers.arxiv_2109_03001.quadFun`, `Papers.arxiv_2109_03001.symmPart`: inhomogeneous
  quadratic function `x ⬝ᵥ A *ᵥ x + a ⬝ᵥ x + p` and symmetric matrix projection
  `(1 / 2 : ℝ) • (A + Aᵀ)`.
- `Papers.arxiv_2109_03001.jointRange`, `Papers.arxiv_2109_03001.homogPart`,
  `Papers.arxiv_2109_03001.linearPart`: joint range `Set.range fun x ↦ (f x, g x)` and its
  homogeneous quadratic and linear components.
- `Papers.arxiv_2109_03001.farkas_lemma`: Farkas alternative for `A *ᵥ x ≤ b ∧ 0 ≤ x`.
- `Papers.arxiv_2109_03001.extended_farkas_lemma_of_mem`,
  `Papers.arxiv_2109_03001.extended_farkas_lemma`: extended Farkas alternative for convex
  functions under Slater's condition.
- `Papers.arxiv_2109_03001.s_lemma`: inhomogeneous Yakubovich $\mathcal{S}$-lemma for
  `quadFun`.
- `Papers.arxiv_2109_03001.dines_theorem`,
  `Papers.arxiv_2109_03001.convex_range_homogPart`: Dines's convexity theorem for the joint
  range of two quadratic forms.

## Source correspondence

Source file `main.tex` (`arXiv:2109.03001v1`):
- Section 2 notation (lines 167–168): `realSign`, `mem_intrinsicInterior_Ici_zero`.
- Section 2, Farkas lemma (lines 171–176): `farkas_lemma`.
- Section 2, Extended Farkas lemma (`\label{Flem}`, lines 179–190):
  `extended_farkas_lemma_of_mem`, `extended_farkas_lemma`.
- Section 2, $\mathcal{S}$-lemma (`\label{Slem}`, lines 193–199): `s_lemma`.
- Section 2, Dines's theorem (`\label{thm:Dines}`, lines 202–204): `dines_theorem`,
  `convex_range_homogPart`.
- Section 3 opening notation (`\label{fg}`, lines 210–215): `quadFun`, `symmPart`, `jointRange`,
  `homogPart`, `linearPart`, `quadFun_pair_eq`.
-/

@[expose] public section

open Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2109_03001

/-! ### Paper Sign Convention and Relative-Interior Helper -/

/-- Two-valued real sign function returning `-1` when `a < 0` and `1` when `0 ≤ a`. -/
noncomputable def realSign (a : ℝ) : ℝ :=
  if a < 0 then -1 else 1

/-- Definitional expansion of `realSign`. -/
lemma realSign_def (a : ℝ) : realSign a = if a < 0 then -1 else 1 :=
  rfl

/-- `realSign` evaluates to `-1` on strictly negative real numbers. -/
lemma realSign_of_lt_zero {a : ℝ} (ha : a < 0) : realSign a = -1 := by
  rw [realSign_def]
  split_ifs
  rfl

/-- `realSign` evaluates to `1` on nonnegative real numbers. -/
lemma realSign_of_nonneg {a : ℝ} (ha : 0 ≤ a) : realSign a = 1 := by
  rw [realSign_def]
  split_ifs with h
  · exfalso
    linarith
  · rfl

/-- The square of `realSign a` is identically `1`. -/
@[simp, grind =]
lemma realSign_sq (a : ℝ) : realSign a ^ 2 = 1 := by
  rw [realSign_def]
  split_ifs <;> norm_num

/-- Multiplying `realSign a` by itself yields `1`. -/
@[simp]
lemma realSign_mul_self (a : ℝ) : realSign a * realSign a = 1 := by
  rw [realSign_def]
  split_ifs <;> norm_num

/-- `realSign a` is never zero. -/
lemma realSign_ne_zero (a : ℝ) : realSign a ≠ 0 := by
  rw [realSign_def]
  split_ifs <;> norm_num

/-- The absolute value of `realSign a` is identically `1`. -/
@[simp]
lemma abs_realSign (a : ℝ) : |realSign a| = 1 := by
  rw [realSign_def]
  split_ifs <;> norm_num

/-- Multiplying `a` on the left by `realSign a` yields `|a|`. -/
lemma realSign_mul_eq_abs (a : ℝ) : realSign a * a = |a| := by
  rw [realSign_def]
  split_ifs with h
  · rw [abs_of_neg h]
    ring
  · push Not at h
    rw [abs_of_nonneg h]
    ring

/-- Multiplying `a` on the left by `-realSign a` yields `-|a|`. -/
lemma neg_realSign_mul_eq_neg_abs (a : ℝ) : -realSign a * a = -|a| := by
  rw [neg_mul, realSign_mul_eq_abs]

/-- For every nonzero real number `a`, `-realSign a * a` is strictly negative. -/
lemma neg_realSign_mul_lt_zero {a : ℝ} (ha : a ≠ 0) : -realSign a * a < 0 := by
  rw [neg_realSign_mul_eq_neg_abs, neg_lt_zero]
  exact abs_pos.mpr ha

/-- Every strictly positive real number lies in `intrinsicInterior ℝ (Set.Ici (0 : ℝ))`. -/
lemma mem_intrinsicInterior_Ici_zero {z : ℝ} (hz : 0 < z) :
    z ∈ intrinsicInterior ℝ (Set.Ici (0 : ℝ)) :=
  interior_subset_intrinsicInterior (by rw [interior_Ici]; exact hz)

/-! ### Quadratic Functions, Matrix Symmetrization, and Joint-Range Carriers -/

/-- The inhomogeneous real quadratic function `x ↦ x ⬝ᵥ A *ᵥ x + a ⬝ᵥ x + p` determined by matrix
`A : Matrix n n ℝ`, linear functional vector `a : n → ℝ`, and constant term `p : ℝ`. -/
def quadFun {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ) (p : ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ A *ᵥ x + a ⬝ᵥ x + p

/-- Definitional expansion of `quadFun`. -/
lemma quadFun_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ) (p : ℝ) :
    quadFun A a p = fun x ↦ x ⬝ᵥ A *ᵥ x + a ⬝ᵥ x + p :=
  rfl

/-- Pointwise evaluation formula for `quadFun`. -/
@[simp, grind =]
lemma quadFun_apply {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ) (p : ℝ) (x : n → ℝ) :
    quadFun A a p x = x ⬝ᵥ A *ᵥ x + a ⬝ᵥ x + p :=
  rfl

/-- Evaluating `quadFun A a p` at `0` recovers the constant term `p`. -/
lemma quadFun_zero {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ) (p : ℝ) :
    quadFun A a p 0 = p := by
  simp

/-- When the linear and constant terms vanish, `quadFun A 0 0` reduces to the homogeneous quadratic
form `x ⬝ᵥ A *ᵥ x`. -/
lemma quadFun_homog {n : Type*} [Fintype n] (A : Matrix n n ℝ) (x : n → ℝ) :
    quadFun A 0 0 x = x ⬝ᵥ A *ᵥ x := by
  simp

/-- Additivity of `quadFun` in its matrix, linear, and constant parameters. -/
lemma quadFun_add {n : Type*} [Fintype n] (A₁ A₂ : Matrix n n ℝ) (a₁ a₂ : n → ℝ) (p₁ p₂ : ℝ)
    (x : n → ℝ) :
    quadFun (A₁ + A₂) (a₁ + a₂) (p₁ + p₂) x = quadFun A₁ a₁ p₁ x + quadFun A₂ a₂ p₂ x := by
  simp only [quadFun_apply, add_mulVec, dotProduct_add, add_dotProduct]
  ring

/-- Subtraction rule for `quadFun` in its matrix, linear, and constant parameters. -/
lemma quadFun_sub {n : Type*} [Fintype n] (A₁ A₂ : Matrix n n ℝ) (a₁ a₂ : n → ℝ) (p₁ p₂ : ℝ)
    (x : n → ℝ) :
    quadFun (A₁ - A₂) (a₁ - a₂) (p₁ - p₂) x = quadFun A₁ a₁ p₁ x - quadFun A₂ a₂ p₂ x := by
  simp only [quadFun_apply, sub_mulVec, dotProduct_sub, sub_dotProduct]
  ring

/-- Negation rule for `quadFun` in its matrix, linear, and constant parameters. -/
lemma quadFun_neg {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ) (p : ℝ) (x : n → ℝ) :
    quadFun (-A) (-a) (-p) x = -quadFun A a p x := by
  simp only [quadFun_apply, neg_mulVec, dotProduct_neg, neg_dotProduct]
  ring

/-- Scalar multiplication rule for `quadFun` in its matrix, linear, and constant parameters. -/
lemma quadFun_smul {n : Type*} [Fintype n] (r : ℝ) (A : Matrix n n ℝ) (a : n → ℝ) (p : ℝ)
    (x : n → ℝ) :
    quadFun (r • A) (r • a) (r * p) x = r * quadFun A a p x := by
  simp only [quadFun_apply, smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- The symmetric part `(1 / 2 : ℝ) • (A + Aᵀ)` of a real square matrix `A`. -/
noncomputable def symmPart {n : Type*} (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- Definitional expansion of `symmPart`. -/
lemma symmPart_def {n : Type*} (A : Matrix n n ℝ) :
    symmPart A = (1 / 2 : ℝ) • (A + Aᵀ) :=
  rfl

/-- Entrywise formula for `symmPart A`. -/
@[simp, grind =]
lemma symmPart_apply {n : Type*} (A : Matrix n n ℝ) (i j : n) :
    symmPart A i j = (1 / 2 : ℝ) * (A i j + A j i) := by
  simp [symmPart_def]

/-- The symmetric part `symmPart A` of any real square matrix `A` is symmetric. -/
lemma isSymm_symmPart {n : Type*} (A : Matrix n n ℝ) : (symmPart A).IsSymm := by
  ext i j
  simp [add_comm]

/-- If `A` is already symmetric, then `symmPart A = A`. -/
lemma symmPart_eq_self {n : Type*} {A : Matrix n n ℝ} (hA : A.IsSymm) : symmPart A = A := by
  ext i j
  simp [hA.apply i j]
  ring

/-- Symmetrizing `A` preserves the quadratic form `x ⬝ᵥ A *ᵥ x`. -/
lemma dotProduct_symmPart_mulVec {n : Type*} [Fintype n] (A : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ symmPart A *ᵥ x = x ⬝ᵥ A *ᵥ x := by
  have hT : x ⬝ᵥ Aᵀ *ᵥ x = x ⬝ᵥ A *ᵥ x := by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  rw [symmPart_def, smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul, hT]
  ring

/-- Replacing `A` by `symmPart A` leaves `quadFun A a p` unchanged. -/
lemma quadFun_symmPart {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ) (p : ℝ)
    (x : n → ℝ) :
    quadFun (symmPart A) a p x = quadFun A a p x := by
  simp [dotProduct_symmPart_mulVec]

/-- Bridge expressing `quadFun A a p x` as `Matrix.inhomogQuad (symmPart A) ((1 / 2 : ℝ) • a) p x`.
-/
lemma quadFun_eq_inhomogQuad {n : Type*} [Fintype n] (A : Matrix n n ℝ) (a : n → ℝ) (p : ℝ)
    (x : n → ℝ) :
    quadFun A a p x = Matrix.inhomogQuad (symmPart A) ((1 / 2 : ℝ) • a) p x := by
  rw [quadFun_apply, Matrix.inhomogQuad_apply, dotProduct_symmPart_mulVec, smul_dotProduct,
    smul_eq_mul]
  ring

/-- The planar joint range `{(f x, g x) | x : α} ⊆ ℝ × ℝ` of two real-valued functions `f` and
`g`. -/
def jointRange {α : Type*} (f g : α → ℝ) : Set (ℝ × ℝ) :=
  Set.range fun x ↦ (f x, g x)

/-- Definitional expansion of `jointRange`. -/
lemma jointRange_def {α : Type*} (f g : α → ℝ) :
    jointRange f g = Set.range fun x ↦ (f x, g x) :=
  rfl

/-- Membership characterization for `jointRange f g`. -/
@[simp, grind =]
lemma mem_jointRange_iff {α : Type*} {f g : α → ℝ} {z : ℝ × ℝ} :
    z ∈ jointRange f g ↔ ∃ x : α, (f x, g x) = z :=
  Iff.rfl

/-- The homogeneous quadratic pair `x ↦ (x ⬝ᵥ A *ᵥ x, x ⬝ᵥ B *ᵥ x)` associated with matrices `A`
and `B`. -/
def homogPart {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) : ℝ × ℝ :=
  (x ⬝ᵥ A *ᵥ x, x ⬝ᵥ B *ᵥ x)

/-- Definitional expansion of `homogPart`. -/
lemma homogPart_def {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    homogPart A B = fun x ↦ (x ⬝ᵥ A *ᵥ x, x ⬝ᵥ B *ᵥ x) :=
  rfl

/-- Pointwise evaluation formula for `homogPart`. -/
@[simp, grind =]
lemma homogPart_apply {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) :
    homogPart A B x = (x ⬝ᵥ A *ᵥ x, x ⬝ᵥ B *ᵥ x) :=
  rfl

/-- First coordinate of `homogPart A B x`. -/
lemma homogPart_fst {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) :
    (homogPart A B x).1 = x ⬝ᵥ A *ᵥ x :=
  rfl

/-- Second coordinate of `homogPart A B x`. -/
lemma homogPart_snd {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) :
    (homogPart A B x).2 = x ⬝ᵥ B *ᵥ x :=
  rfl

/-- `homogPart A B` maps `0` to `(0, 0)`. -/
lemma homogPart_zero {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    homogPart A B 0 = 0 := by
  ext <;> simp

/-- Quadratic homogeneity `homogPart A B (r • x) = (r ^ 2) • homogPart A B x`. -/
lemma homogPart_smul {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (r : ℝ) (x : n → ℝ) :
    homogPart A B (r • x) = (r ^ 2) • homogPart A B x := by
  ext <;>
    · simp only [homogPart_apply, mulVec_smul, dotProduct_smul, smul_dotProduct, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring

/-- Evenness `homogPart A B (-x) = homogPart A B x`. -/
lemma homogPart_neg {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) :
    homogPart A B (-x) = homogPart A B x := by
  ext <;> simp [mulVec_neg]

/-- Symmetrizing both matrices preserves `homogPart`. -/
lemma homogPart_symmPart {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) :
    homogPart (symmPart A) (symmPart B) x = homogPart A B x := by
  simp [dotProduct_symmPart_mulVec]

/-- The linear pair `x ↦ (a ⬝ᵥ x, b ⬝ᵥ x)` associated with vectors `a` and `b`. -/
def linearPart {n : Type*} [Fintype n] (a b : n → ℝ) (x : n → ℝ) : ℝ × ℝ :=
  (a ⬝ᵥ x, b ⬝ᵥ x)

/-- Definitional expansion of `linearPart`. -/
lemma linearPart_def {n : Type*} [Fintype n] (a b : n → ℝ) :
    linearPart a b = fun x ↦ (a ⬝ᵥ x, b ⬝ᵥ x) :=
  rfl

/-- Pointwise evaluation formula for `linearPart`. -/
@[simp, grind =]
lemma linearPart_apply {n : Type*} [Fintype n] (a b : n → ℝ) (x : n → ℝ) :
    linearPart a b x = (a ⬝ᵥ x, b ⬝ᵥ x) :=
  rfl

/-- First coordinate of `linearPart a b x`. -/
lemma linearPart_fst {n : Type*} [Fintype n] (a b : n → ℝ) (x : n → ℝ) :
    (linearPart a b x).1 = a ⬝ᵥ x :=
  rfl

/-- Second coordinate of `linearPart a b x`. -/
lemma linearPart_snd {n : Type*} [Fintype n] (a b : n → ℝ) (x : n → ℝ) :
    (linearPart a b x).2 = b ⬝ᵥ x :=
  rfl

/-- `linearPart a b` maps `0` to `(0, 0)`. -/
lemma linearPart_zero {n : Type*} [Fintype n] (a b : n → ℝ) :
    linearPart a b 0 = 0 := by
  ext <;> simp

/-- Additivity of `linearPart a b` in `x`. -/
lemma linearPart_add {n : Type*} [Fintype n] (a b x y : n → ℝ) :
    linearPart a b (x + y) = linearPart a b x + linearPart a b y := by
  ext <;> simp [dotProduct_add]

/-- Negation rule for `linearPart a b` in `x`. -/
lemma linearPart_neg {n : Type*} [Fintype n] (a b x : n → ℝ) :
    linearPart a b (-x) = -linearPart a b x := by
  ext <;> simp

/-- Scalar homogeneity of `linearPart a b` in `x`. -/
lemma linearPart_smul {n : Type*} [Fintype n] (a b : n → ℝ) (r : ℝ) (x : n → ℝ) :
    linearPart a b (r • x) = r • linearPart a b x := by
  ext <;> simp

/-- Decomposition of a pair of quadratic functions `(quadFun A a p x, quadFun B b q x)` into its
homogeneous, linear, and constant parts. -/
lemma quadFun_pair_eq {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (a b : n → ℝ) (p q : ℝ)
    (x : n → ℝ) :
    (quadFun A a p x, quadFun B b q x) = homogPart A B x + linearPart a b x + (p, q) := by
  ext <;> rfl

/-! ### Classical Theorems of the Alternative and Dines's Theorem -/

/-- **Farkas's lemma**: the linear inequality system `A *ᵥ x ≤ b ∧ 0 ≤ x` has no solution
`x : n → ℝ` if and only if there exists a nonnegative vector `y : m → ℝ` satisfying `0 ≤ Aᵀ *ᵥ y`
and `b ⬝ᵥ y < 0`. -/
theorem farkas_lemma {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    (¬ ∃ x : n → ℝ, A *ᵥ x ≤ b ∧ 0 ≤ x) ↔
      ∃ y : m → ℝ, 0 ≤ y ∧ 0 ≤ Aᵀ *ᵥ y ∧ b ⬝ᵥ y < 0 := by
  have hcomm : (∃ x : n → ℝ, A *ᵥ x ≤ b ∧ 0 ≤ x) ↔ ∃ x : n → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b :=
    exists_congr fun _ ↦ and_comm
  rw [hcomm, Matrix.exists_nonneg_mulVec_le_iff]
  push Not
  rfl

private lemma convex_combination_lt {a b u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ < v₁) (hv : u₂ < v₂)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * u₁ + b * u₂ < a * v₁ + b * v₂ := by
  by_cases ha0 : a = 0
  · subst ha0
    nlinarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    nlinarith

/-- **Extended Farkas lemma (pointwise Slater form)**: for a convex set `Ω` in a real module `E`,
convex functions `f : E → ℝ` and `g i : E → ℝ` (`i : ι` finite), and a Slater point `x₀ ∈ Ω` with
`∀ i, g i x₀ < 0`, the convex system `x ∈ Ω ∧ f x < 0 ∧ ∀ i, g i x ≤ 0` has no solution if and
only if there exist nonnegative multipliers `lam : ι → ℝ` such that
`0 ≤ f x + ∑ i, lam i * g i x` for all `x ∈ Ω`. -/
theorem extended_farkas_lemma_of_mem {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] {Ω : Set E} (hΩ : Convex ℝ Ω) {f : E → ℝ}
    (hf : ConvexOn ℝ Ω f) {g : ι → E → ℝ} (hg : ∀ i, ConvexOn ℝ Ω (g i))
    (hSlater : ∃ x₀ ∈ Ω, ∀ i, g i x₀ < 0) :
    (¬ ∃ x ∈ Ω, f x < 0 ∧ ∀ i, g i x ≤ 0) ↔
      ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ ∀ x ∈ Ω, 0 ≤ f x + ∑ i, lam i * g i x := by
  classical
  refine ⟨fun hInfeas ↦ ?_, fun ⟨lam, hlam, hdom⟩ ⟨x, hxΩ, hfx, hgx⟩ ↦ ?_⟩
  · let U : Set (Option ι → ℝ) :=
      {u | ∃ x ∈ Ω, u none + f x < 0 ∧ ∀ i, u (some i) + g i x < 0}
    have hU_conv : Convex ℝ U := by
      rintro u₁ ⟨x₁, hx₁, hfu₁, hgu₁⟩ u₂ ⟨x₂, hx₂, hfu₂, hgu₂⟩ a b ha hb hab
      refine ⟨a • x₁ + b • x₂, hΩ hx₁ hx₂ ha hb hab, ?_, fun i ↦ ?_⟩
      · have hconv := hf.2 hx₁ hx₂ ha hb hab
        simp only [smul_eq_mul] at hconv
        have hlt := convex_combination_lt hfu₁ hfu₂ ha hb hab
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · have hconv := (hg i).2 hx₁ hx₂ ha hb hab
        simp only [smul_eq_mul] at hconv
        have hlt := convex_combination_lt (hgu₁ i) (hgu₂ i) ha hb hab
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    have hU_open : IsOpen U := by
      have hU_eq : U = ⋃ x ∈ Ω,
          ({u : Option ι → ℝ | u none + f x < 0} ∩
            ⋂ i : ι, {u : Option ι → ℝ | u (some i) + g i x < 0}) := by
        ext u
        simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
          exists_prop]
      rw [hU_eq]
      refine isOpen_biUnion fun x _ ↦ IsOpen.inter ?_ ?_
      · exact isOpen_lt ((continuous_apply none).add continuous_const) continuous_const
      · exact isOpen_iInter_of_finite fun i ↦
          isOpen_lt ((continuous_apply (some i)).add continuous_const) continuous_const
    have h0_notMem : (0 : Option ι → ℝ) ∉ U := by
      rintro ⟨x, hxΩ, hfx, hgx⟩
      simp only [Pi.zero_apply, zero_add] at hfx hgx
      exact hInfeas ⟨x, hxΩ, hfx, fun i ↦ (hgx i).le⟩
    obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hU_conv hU_open h0_notMem
    have hφ_neg : ∀ u ∈ U, φ u < 0 := fun u hu ↦ by simpa using hφ u hu
    let μ₀ : ℝ := φ (Pi.single none 1)
    let μ : ι → ℝ := fun i ↦ φ (Pi.single (some i) 1)
    have hφ_eval : ∀ u : Option ι → ℝ, φ u = μ₀ * u none + ∑ i : ι, μ i * u (some i) := by
      intro u
      have hu_sum : u = ∑ o : Option ι, u o • Pi.single o (1 : ℝ) := by
        ext o
        cases o <;> simp [Pi.single_apply]
      conv_lhs => rw [hu_sum]
      rw [map_sum, Fintype.sum_option]
      simp only [map_smul, smul_eq_mul, μ₀, μ]
      congr 1
      · exact mul_comm _ _
      · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hpos_test : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → ∀ s : ι → ℝ, (∀ i, 0 < s i) →
        0 < μ₀ * (f x + t) + ∑ i : ι, μ i * (g i x + s i) := by
      intro x hxΩ t ht s hs
      let u : Option ι → ℝ := fun o ↦ o.elim (-(f x + t)) (fun i ↦ -(g i x + s i))
      have huU : u ∈ U := by
        refine ⟨x, hxΩ, ?_, fun i ↦ ?_⟩
        · dsimp [u]; linarith
        · dsimp [u]; linarith [hs i]
      have hlt := hφ_neg u huU
      rw [hφ_eval u] at hlt
      have hEq : μ₀ * u none + ∑ i : ι, μ i * u (some i) =
          -(μ₀ * (f x + t) + ∑ i : ι, μ i * (g i x + s i)) := by
        dsimp [u]
        simp only [mul_neg, Finset.sum_neg_distrib]
        ring
      linarith
    obtain ⟨x₀, hx₀Ω, hgx₀⟩ := hSlater
    have hμ₀_nonneg : 0 ≤ μ₀ := by
      by_contra! hμ₀_neg
      let C : ℝ := μ₀ * f x₀ + ∑ i : ι, μ i * (g i x₀ + 1)
      let t : ℝ := (|C| + 1) / (-μ₀)
      have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
      have hlt := hpos_test x₀ hx₀Ω t ht_pos (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      have hval : μ₀ * (f x₀ + t) + ∑ i : ι, μ i * (g i x₀ + 1) = C - (|C| + 1) := by
        have hne : μ₀ ≠ 0 := ne_of_lt hμ₀_neg
        calc μ₀ * (f x₀ + t) + ∑ i : ι, μ i * (g i x₀ + 1)
            = C + μ₀ * t := by dsimp [C]; ring
          _ = C - (|C| + 1) := by dsimp [t]; field_simp [hne]; ring
      linarith [le_abs_self C]
    have hμ_nonneg : ∀ j : ι, 0 ≤ μ j := fun j ↦ by
      by_contra! hμj_neg
      let C : ℝ := μ₀ * (f x₀ + 1) + ∑ i : ι, μ i * (g i x₀ + 1)
      let d : ℝ := (|C| + 1) / (-μ j)
      have hd_pos : 0 < d := div_pos (by positivity) (by linarith)
      let s : ι → ℝ := fun i ↦ if i = j then 1 + d else 1
      have hs_pos : ∀ i, 0 < s i := fun i ↦ by
        dsimp [s]
        split_ifs <;> linarith
      have hlt := hpos_test x₀ hx₀Ω 1 zero_lt_one s hs_pos
      have hsum_s : ∑ i : ι, μ i * (g i x₀ + s i) =
          (∑ i : ι, μ i * (g i x₀ + 1)) + μ j * d := by
        have hterm : ∀ i : ι, μ i * (g i x₀ + s i) =
            μ i * (g i x₀ + 1) + if i = j then μ j * d else 0 := fun i ↦ by
          dsimp [s]
          split_ifs with hij
          · subst hij; ring
          · ring
        simp_rw [hterm, Finset.sum_add_distrib]
        simp
      have hval : μ₀ * (f x₀ + 1) + ∑ i : ι, μ i * (g i x₀ + s i) = C - (|C| + 1) := by
        have hne : μ j ≠ 0 := ne_of_lt hμj_neg
        rw [hsum_s]
        calc μ₀ * (f x₀ + 1) + ((∑ i : ι, μ i * (g i x₀ + 1)) + μ j * d)
            = C + μ j * d := by dsimp [C]; ring
          _ = C - (|C| + 1) := by dsimp [d]; field_simp [hne]; ring
      linarith [le_abs_self C]
    have hdom_raw : ∀ x ∈ Ω, 0 ≤ μ₀ * f x + ∑ i : ι, μ i * g i x := fun x hxΩ ↦ by
      by_contra! hneg
      let D : ℝ := μ₀ * f x + ∑ i : ι, μ i * g i x
      let S : ℝ := μ₀ + ∑ i : ι, μ i
      have hS_nonneg : 0 ≤ S := add_nonneg hμ₀_nonneg (Finset.sum_nonneg fun i _ ↦ hμ_nonneg i)
      let ε : ℝ := (-D) / (S + 1)
      have hε_pos : 0 < ε := div_pos (by dsimp [D]; linarith) (by linarith)
      have hlt := hpos_test x hxΩ ε hε_pos (fun _ ↦ ε) (fun _ ↦ hε_pos)
      have hexpand : μ₀ * (f x + ε) + ∑ i : ι, μ i * (g i x + ε) = D + ε * S := by
        dsimp [D, S]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      have hbound : ε * S < -D := by
        have hcancel : ε * (S + 1) = -D := div_mul_cancel₀ (-D) (by linarith)
        nlinarith
      linarith
    have hμ₀_pos : 0 < μ₀ := by
      refine lt_of_le_of_ne hμ₀_nonneg fun hμ₀_zero ↦ ?_
      have h0 := hdom_raw x₀ hx₀Ω
      rw [← hμ₀_zero, zero_mul, zero_add] at h0
      have hall_zero : ∀ i : ι, μ i = 0 := fun j ↦ by
        by_contra hj_ne
        have hj_pos : 0 < μ j := lt_of_le_of_ne (hμ_nonneg j) (Ne.symm hj_ne)
        have hterm_neg : μ j * g j x₀ < 0 := mul_neg_of_pos_of_neg hj_pos (hgx₀ j)
        have hle : ∑ i : ι, μ i * g i x₀ ≤ μ j * g j x₀ := by
          have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ -(μ i * g i x₀) := fun i _ ↦
            neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hμ_nonneg i) (hgx₀ i).le)
          have hsingle := Finset.single_le_sum hnonneg (Finset.mem_univ j)
          rw [Finset.sum_neg_distrib] at hsingle
          linarith
        linarith
      have hlt := hpos_test x₀ hx₀Ω 1 zero_lt_one (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      simp only [← hμ₀_zero, hall_zero, zero_mul, Finset.sum_const_zero, add_zero,
        lt_self_iff_false] at hlt
    refine ⟨fun i ↦ μ i / μ₀, fun i ↦ div_nonneg (hμ_nonneg i) hμ₀_pos.le, fun x hxΩ ↦ ?_⟩
    have hraw := hdom_raw x hxΩ
    have hmul : μ₀ * (f x + ∑ i : ι, (μ i / μ₀) * g i x) =
        μ₀ * f x + ∑ i : ι, μ i * g i x := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hμ₀_pos.ne']
    exact nonneg_of_mul_nonneg_right (hmul.symm ▸ hraw) hμ₀_pos
  · have hsum_nonpos : ∑ i : ι, lam i * g i x ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i) (hgx i)
    linarith [hdom x hxΩ]

/-- **Extended Farkas lemma**: for a convex set `Ω` in a real topological module `E`, convex
functions `f : E → ℝ` and `g i : E → ℝ` (`i : ι` finite), and Slater's condition
`∃ x₀ ∈ intrinsicInterior ℝ Ω, ∀ i, g i x₀ < 0` on the relative interior of `Ω`, the convex system
`x ∈ Ω ∧ f x < 0 ∧ ∀ i, g i x ≤ 0` is unsolvable if and only if there exist nonnegative multipliers
`lam : ι → ℝ` such that `0 ≤ f x + ∑ i, lam i * g i x` for every `x ∈ Ω`. -/
theorem extended_farkas_lemma {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [Fintype ι] {Ω : Set E} (hΩ : Convex ℝ Ω) {f : E → ℝ}
    (hf : ConvexOn ℝ Ω f) {g : ι → E → ℝ} (hg : ∀ i, ConvexOn ℝ Ω (g i))
    (hSlater : ∃ x₀ ∈ intrinsicInterior ℝ Ω, ∀ i, g i x₀ < 0) :
    (¬ ∃ x ∈ Ω, f x < 0 ∧ ∀ i, g i x ≤ 0) ↔
      ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ ∀ x ∈ Ω, 0 ≤ f x + ∑ i, lam i * g i x := by
  obtain ⟨x₀, hx₀, hgx₀⟩ := hSlater
  exact extended_farkas_lemma_of_mem hΩ hf hg ⟨x₀, intrinsicInterior_subset hx₀, hgx₀⟩

/-- **Yakubovich's inhomogeneous $\mathcal{S}$-lemma**: for quadratic functions `quadFun A a p` and
`quadFun B b q` on `n → ℝ` satisfying Slater's condition `∃ x₀, quadFun B b q x₀ < 0`, the system
`quadFun A a p x < 0 ∧ quadFun B b q x ≤ 0` has no solution `x : n → ℝ` if and only if there exists
`μ ≥ 0` such that `0 ≤ quadFun A a p x + μ * quadFun B b q x` for every `x : n → ℝ`. -/
theorem s_lemma {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (a b : n → ℝ) (p q : ℝ)
    (hSlater : ∃ x₀ : n → ℝ, quadFun B b q x₀ < 0) :
    (¬ ∃ x : n → ℝ, quadFun A a p x < 0 ∧ quadFun B b q x ≤ 0) ↔
      ∃ μ : ℝ, 0 ≤ μ ∧ ∀ x : n → ℝ, 0 ≤ quadFun A a p x + μ * quadFun B b q x := by
  have hSlater' : ∃ x₀ : n → ℝ, Matrix.inhomogQuad (symmPart B) ((1 / 2 : ℝ) • b) q x₀ < 0 := by
    obtain ⟨x₀, hx₀⟩ := hSlater
    exact ⟨x₀, quadFun_eq_inhomogQuad B b q x₀ ▸ hx₀⟩
  simp_rw [quadFun_eq_inhomogQuad]
  exact Matrix.sLemma_inhomog_not_exists_lt_iff (isSymm_symmPart A) (isSymm_symmPart B) hSlater'

/-- **Dines's theorem**: for symmetric real matrices `A, B : Matrix n n ℝ`, the planar joint range
`jointRange (fun x ↦ x ⬝ᵥ A *ᵥ x) (fun x ↦ x ⬝ᵥ B *ᵥ x)` of their homogeneous quadratic forms is
convex in `ℝ × ℝ`. -/
theorem dines_theorem {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    Convex ℝ (jointRange (fun x : n → ℝ ↦ x ⬝ᵥ A *ᵥ x) (fun x : n → ℝ ↦ x ⬝ᵥ B *ᵥ x)) :=
  Matrix.convex_image_quadFormPair hA hB

/-- The joint range `Set.range (homogPart A B)` of the homogeneous quadratic pair of any two real
square matrices `A, B : Matrix n n ℝ` (not necessarily symmetric) is convex in `ℝ × ℝ`. -/
theorem convex_range_homogPart {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    Convex ℝ (Set.range (homogPart A B)) := by
  have hEq : homogPart A B = homogPart (symmPart A) (symmPart B) := by
    ext x <;> simp [dotProduct_symmPart_mulVec]
  rw [hEq]
  exact Matrix.convex_image_quadFormPair (isSymm_symmPart A) (isSymm_symmPart B)

end Papers.arxiv_2109_03001

end

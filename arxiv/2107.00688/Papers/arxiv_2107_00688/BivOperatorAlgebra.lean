module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Alberto Grünbaum, "Commuting integral and
   differential operators and the master symmetries of the Korteweg–de Vries equation",
   arXiv:2107.00688, https://arxiv.org/abs/2107.00688, DOI:
   https://doi.org/10.1088/1361-6420/ac11c6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2107_00688.OperatorAlgebra

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Bivariate Bessel Module and Telescoping Slepian Commutation Engine

Sparse bivariate Laurent polynomials in `(z₁, z₂)` over `ℤ[G, T, p₁, p₂]`, the tensor Bessel
module `M_n(z₁) ⊗ M_n(z₂)`, bivariate differential operator evaluation with Schwarz mixed-partial
commutation on arbitrary open subsets of `(ℝ \ {0}) × (ℝ \ {0})`, and the telescoping identity
`commPow4` for `((4 𝔸_μ)^k(z₁) - (4 𝔸_μ)^k(z₂)) K_{ν₀, Slep}`.

## Main declarations

* `Papers.arxiv_2107_00688.BivKey`, `BivLPoly`, `BivMod`.
* `BivMod.slepianCommBase`, `BivMod.commPow4`, `BivMod.eval_commPow4`.
* `part₁`, `part₁_def`, `part₂`, `part₂_def`, `opEval₁`, `opEval₂`,
  `opEval₁_opEval₂_comm`, `opEval₁_iter_opEval₂_comm`.

## Source correspondence

* Supports symbolic verification in `main.tex` (`arXiv:2107.00688`),
  Section 5 (`\eqref{newkernel}`–`\eqref{nice4}`).
-/

public section

namespace Papers.arxiv_2107_00688

open scoped Topology ContDiff

/-! ### 1. Bivariate Laurent Polynomials in `(z₁, z₂)` -/

/-- Key `(z₁Exp, z₂Exp, mono)` for bivariate Laurent polynomials in `(z₁, z₂)`. -/
@[ext]
structure BivKey where
  /-- Exponent of `z₁`. -/
  z₁Exp : ℤ
  /-- Exponent of `z₂`. -/
  z₂Exp : ℤ
  /-- Parameter monomial. -/
  m : Mono4
  deriving DecidableEq, Repr

namespace BivKey

/-- Comparison on `BivKey`. -/
@[expose] def cmp (a b : BivKey) : Ordering :=
  match compare a.z₁Exp b.z₁Exp with
  | .eq =>
    match compare a.z₂Exp b.z₂Exp with
    | .eq => Mono4.cmp a.m b.m
    | o => o
  | o => o

theorem eq_of_cmp_eq {a b : BivKey} (h : cmp a b = .eq) : a = b := by
  unfold cmp at h
  cases h1 : compare a.z₁Exp b.z₁Exp <;> simp only [h1] at h
  · cases h
  · cases h2 : compare a.z₂Exp b.z₂Exp <;> simp only [h2] at h
    · cases h
    · exact BivKey.ext (compare_eq_iff_eq.mp h1) (compare_eq_iff_eq.mp h2)
        (Mono4.eq_of_cmp_eq h)
    · cases h
  · cases h

/-- Evaluation of `BivKey` at `(G, T, p₁, p₂, z₁, z₂)`. -/
noncomputable def eval (G T p₁ p₂ z₁ z₂ : ℂ) (k : BivKey) : ℂ :=
  z₁ ^ k.z₁Exp * z₂ ^ k.z₂Exp * k.m.eval G T p₁ p₂

@[simp]
theorem eval_apply (G T p₁ p₂ z₁ z₂ : ℂ) (k : BivKey) :
    eval G T p₁ p₂ z₁ z₂ k = z₁ ^ k.z₁Exp * z₂ ^ k.z₂Exp * k.m.eval G T p₁ p₂ := by
  simp [eval]

end BivKey

/-- Bivariate Laurent polynomial in `(z₁, z₂)` over `ℤ[G, T, p₁, p₂]`. -/
abbrev BivLPoly := List (BivKey × ℤ)

namespace BivLPoly

/-- Zero bivariate polynomial. -/
@[expose] def zero : BivLPoly := []

/-- Addition of bivariate Laurent polynomials. -/
@[expose] def add : BivLPoly → BivLPoly → BivLPoly := mergeAddGen BivKey.cmp

/-- Integer scaling. -/
@[expose] def scale (c : ℤ) (a : BivLPoly) : BivLPoly :=
  if c = 0 then [] else a.map fun (k, v) ↦ (k, c * v)

/-- Negation. -/
@[expose] def neg (a : BivLPoly) : BivLPoly := scale (-1) a

/-- Subtraction. -/
@[expose] def sub (a b : BivLPoly) : BivLPoly := add a (neg b)

/-- Left multiplication by univariate `LPoly` term in `z₁`. -/
@[expose] def mul₁Term (k : LKey) (c : ℤ) (b : BivLPoly) : BivLPoly :=
  if c = 0 then [] else
    b.map fun (k', c') ↦ (⟨k.zExp + k'.z₁Exp, k'.z₂Exp, Mono4.mul k.m k'.m⟩, c * c')

/-- Left multiplication by `a : LPoly` in variable `z₁`. -/
@[expose] def mul₁ (a : LPoly) (b : BivLPoly) : BivLPoly :=
  a.foldl (fun acc (k, c) ↦ add acc (mul₁Term k c b)) []

/-- Left multiplication by univariate `LPoly` term in `z₂`. -/
@[expose] def mul₂Term (k : LKey) (c : ℤ) (b : BivLPoly) : BivLPoly :=
  if c = 0 then [] else
    b.map fun (k', c') ↦ (⟨k'.z₁Exp, k.zExp + k'.z₂Exp, Mono4.mul k.m k'.m⟩, c * c')

/-- Left multiplication by `a : LPoly` in variable `z₂`. -/
@[expose] def mul₂ (a : LPoly) (b : BivLPoly) : BivLPoly :=
  a.foldl (fun acc (k, c) ↦ add acc (mul₂Term k c b)) []

/-- Doubled derivative `2 ∂_{z₁}` in `z₁`. -/
@[expose] def deriv₁ (b : BivLPoly) : BivLPoly :=
  b.filterMap fun (k, c) ↦
    if k.z₁Exp = 0 then none else some (⟨k.z₁Exp - 1, k.z₂Exp, k.m⟩, 2 * k.z₁Exp * c)

/-- Doubled derivative `2 ∂_{z₂}` in `z₂`. -/
@[expose] def deriv₂ (b : BivLPoly) : BivLPoly :=
  b.filterMap fun (k, c) ↦
    if k.z₂Exp = 0 then none else some (⟨k.z₁Exp, k.z₂Exp - 1, k.m⟩, 2 * k.z₂Exp * c)

/-- Evaluation in `ℂ`. -/
noncomputable def eval (G T p₁ p₂ z₁ z₂ : ℂ) (b : BivLPoly) : ℂ :=
  evalAssoc (BivKey.eval G T p₁ p₂ z₁ z₂) b

theorem eval_def (G T p₁ p₂ z₁ z₂ : ℂ) (b : BivLPoly) :
    eval G T p₁ p₂ z₁ z₂ b = evalAssoc (BivKey.eval G T p₁ p₂ z₁ z₂) b := by
  simp [eval]

@[simp]
theorem eval_nil (G T p₁ p₂ z₁ z₂ : ℂ) : eval G T p₁ p₂ z₁ z₂ [] = 0 := by
  simp [eval]

@[simp]
theorem eval_cons (G T p₁ p₂ z₁ z₂ : ℂ) (k : BivKey) (c : ℤ) (xs : BivLPoly) :
    eval G T p₁ p₂ z₁ z₂ ((k, c) :: xs) =
      (c : ℂ) * k.eval G T p₁ p₂ z₁ z₂ + eval G T p₁ p₂ z₁ z₂ xs := by
  simp [eval]

theorem eval_zero (G T p₁ p₂ z₁ z₂ : ℂ) : eval G T p₁ p₂ z₁ z₂ zero = 0 := by
  simp [zero]

theorem eval_add (G T p₁ p₂ z₁ z₂ : ℂ) (a b : BivLPoly) :
    eval G T p₁ p₂ z₁ z₂ (add a b) = eval G T p₁ p₂ z₁ z₂ a + eval G T p₁ p₂ z₁ z₂ b := by
  simp only [eval_def, add, evalAssoc_mergeAddGen BivKey.eq_of_cmp_eq]

theorem eval_scale (G T p₁ p₂ z₁ z₂ : ℂ) (c : ℤ) (a : BivLPoly) :
    eval G T p₁ p₂ z₁ z₂ (scale c a) = (c : ℂ) * eval G T p₁ p₂ z₁ z₂ a := by
  dsimp only [scale]; split_ifs with h
  · simp [h]
  · induction a with
    | nil => simp
    | cons x xs ih =>
      rcases x with ⟨k, v⟩
      simp only [List.map_cons, eval_cons] at ih ⊢
      push_cast; rw [ih]; ring

theorem eval_neg (G T p₁ p₂ z₁ z₂ : ℂ) (a : BivLPoly) :
    eval G T p₁ p₂ z₁ z₂ (neg a) = -eval G T p₁ p₂ z₁ z₂ a := by
  simp [neg, eval_scale]

theorem eval_sub (G T p₁ p₂ z₁ z₂ : ℂ) (a b : BivLPoly) :
    eval G T p₁ p₂ z₁ z₂ (sub a b) = eval G T p₁ p₂ z₁ z₂ a - eval G T p₁ p₂ z₁ z₂ b := by
  simp [sub, eval_add, eval_neg, sub_eq_add_neg]

theorem eval_mul₁Term (G T p₁ p₂ z₁ z₂ : ℂ) (hz₁ : z₁ ≠ 0) (k : LKey) (c : ℤ)
    (b : BivLPoly) :
    eval G T p₁ p₂ z₁ z₂ (mul₁Term k c b) =
      (c : ℂ) * k.eval G T p₁ p₂ z₁ * eval G T p₁ p₂ z₁ z₂ b := by
  dsimp only [mul₁Term]; split_ifs with h
  · simp [h]
  · induction b with
    | nil => simp
    | cons x xs ih =>
      rcases x with ⟨k', c'⟩
      simp only [List.map_cons, eval_cons, BivKey.eval_apply, LKey.eval_apply] at ih ⊢
      rw [ih, zpow_add₀ hz₁, Mono4.eval_mul]; push_cast; ring

theorem eval_mul₂Term (G T p₁ p₂ z₁ z₂ : ℂ) (hz₂ : z₂ ≠ 0) (k : LKey) (c : ℤ)
    (b : BivLPoly) :
    eval G T p₁ p₂ z₁ z₂ (mul₂Term k c b) =
      (c : ℂ) * k.eval G T p₁ p₂ z₂ * eval G T p₁ p₂ z₁ z₂ b := by
  dsimp only [mul₂Term]; split_ifs with h
  · simp [h]
  · induction b with
    | nil => simp
    | cons x xs ih =>
      rcases x with ⟨k', c'⟩
      simp only [List.map_cons, eval_cons, BivKey.eval_apply, LKey.eval_apply] at ih ⊢
      rw [ih, zpow_add₀ hz₂, Mono4.eval_mul]; push_cast; ring

private theorem eval_foldl_mul₁ (G T p₁ p₂ z₁ z₂ : ℂ) (hz₁ : z₁ ≠ 0) (b : BivLPoly) :
    ∀ (a : LPoly) (acc : BivLPoly),
      eval G T p₁ p₂ z₁ z₂ (a.foldl (fun acc (k, c) ↦ add acc (mul₁Term k c b)) acc) =
        eval G T p₁ p₂ z₁ z₂ acc + LPoly.eval G T p₁ p₂ z₁ a * eval G T p₁ p₂ z₁ z₂ b
  | [], acc => by simp
  | (k, c) :: xs, acc => by
    simp only [List.foldl_cons, eval_foldl_mul₁ G T p₁ p₂ z₁ z₂ hz₁ b, eval_add,
      eval_mul₁Term G T p₁ p₂ z₁ z₂ hz₁ k c b, LPoly.eval_cons]
    ring

theorem eval_mul₁ (G T p₁ p₂ z₁ z₂ : ℂ) (hz₁ : z₁ ≠ 0) (a : LPoly) (b : BivLPoly) :
    eval G T p₁ p₂ z₁ z₂ (mul₁ a b) =
      LPoly.eval G T p₁ p₂ z₁ a * eval G T p₁ p₂ z₁ z₂ b := by
  rw [mul₁, eval_foldl_mul₁ G T p₁ p₂ z₁ z₂ hz₁ b]
  simp

private theorem eval_foldl_mul₂ (G T p₁ p₂ z₁ z₂ : ℂ) (hz₂ : z₂ ≠ 0) (b : BivLPoly) :
    ∀ (a : LPoly) (acc : BivLPoly),
      eval G T p₁ p₂ z₁ z₂ (a.foldl (fun acc (k, c) ↦ add acc (mul₂Term k c b)) acc) =
        eval G T p₁ p₂ z₁ z₂ acc + LPoly.eval G T p₁ p₂ z₂ a * eval G T p₁ p₂ z₁ z₂ b
  | [], acc => by simp
  | (k, c) :: xs, acc => by
    simp only [List.foldl_cons, eval_foldl_mul₂ G T p₁ p₂ z₁ z₂ hz₂ b, eval_add,
      eval_mul₂Term G T p₁ p₂ z₁ z₂ hz₂ k c b, LPoly.eval_cons]
    ring

theorem eval_mul₂ (G T p₁ p₂ z₁ z₂ : ℂ) (hz₂ : z₂ ≠ 0) (a : LPoly) (b : BivLPoly) :
    eval G T p₁ p₂ z₁ z₂ (mul₂ a b) =
      LPoly.eval G T p₁ p₂ z₂ a * eval G T p₁ p₂ z₁ z₂ b := by
  rw [mul₂, eval_foldl_mul₂ G T p₁ p₂ z₁ z₂ hz₂ b]
  simp

theorem hasDerivAt_eval₁ (G T p₁ p₂ : ℂ) {z₁ : ℝ} (hz₁ : z₁ ≠ 0) (z₂ : ℂ) :
    ∀ b : BivLPoly,
      HasDerivAt (fun t : ℝ ↦ eval G T p₁ p₂ (t : ℂ) z₂ b)
        (eval G T p₁ p₂ (z₁ : ℂ) z₂ (deriv₁ b) / 2) z₁
  | [] => by simp [deriv₁, hasDerivAt_const]
  | (k, c) :: xs => by
    have hzC : (z₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₁
    have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ k.z₁Exp)
        ((k.z₁Exp : ℂ) * (z₁ : ℂ) ^ (k.z₁Exp - 1)) z₁ :=
      (hasDerivAt_zpow k.z₁Exp (z₁ : ℂ) (Or.inl hzC)).comp_ofReal
    have hterm : HasDerivAt
        (fun t : ℝ ↦ (c : ℂ) * ((t : ℂ) ^ k.z₁Exp * z₂ ^ k.z₂Exp * k.m.eval G T p₁ p₂))
        ((c : ℂ) * (((k.z₁Exp : ℂ) * (z₁ : ℂ) ^ (k.z₁Exp - 1)) *
          z₂ ^ k.z₂Exp * k.m.eval G T p₁ p₂)) z₁ :=
      ((hpow.mul_const _).mul_const _).const_mul _ |>.congr_deriv (by ring)
    have hcomb := hterm.fun_add (hasDerivAt_eval₁ G T p₁ p₂ hz₁ z₂ xs)
    have hfn : (fun t : ℝ ↦ (c : ℂ) * ((t : ℂ) ^ k.z₁Exp * z₂ ^ k.z₂Exp * k.m.eval G T p₁ p₂) +
        eval G T p₁ p₂ (t : ℂ) z₂ xs) =
        fun t : ℝ ↦ eval G T p₁ p₂ (t : ℂ) z₂ ((k, c) :: xs) := by
      ext t; simp
    rw [hfn] at hcomb
    refine hcomb.congr_deriv ?_
    dsimp only [deriv₁, List.filterMap_cons]
    split_ifs with h0
    · simp [h0]
    · simp only [eval_cons, BivKey.eval_apply]; push_cast; ring

theorem hasDerivAt_eval₂ (G T p₁ p₂ : ℂ) (z₁ : ℂ) {z₂ : ℝ} (hz₂ : z₂ ≠ 0) :
    ∀ b : BivLPoly,
      HasDerivAt (fun t : ℝ ↦ eval G T p₁ p₂ z₁ (t : ℂ) b)
        (eval G T p₁ p₂ z₁ (z₂ : ℂ) (deriv₂ b) / 2) z₂
  | [] => by simp [deriv₂, hasDerivAt_const]
  | (k, c) :: xs => by
    have hzC : (z₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₂
    have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ k.z₂Exp)
        ((k.z₂Exp : ℂ) * (z₂ : ℂ) ^ (k.z₂Exp - 1)) z₂ :=
      (hasDerivAt_zpow k.z₂Exp (z₂ : ℂ) (Or.inl hzC)).comp_ofReal
    have hterm : HasDerivAt
        (fun t : ℝ ↦ (c : ℂ) * (z₁ ^ k.z₁Exp * (t : ℂ) ^ k.z₂Exp * k.m.eval G T p₁ p₂))
        ((c : ℂ) * (z₁ ^ k.z₁Exp * ((k.z₂Exp : ℂ) * (z₂ : ℂ) ^ (k.z₂Exp - 1)) *
          k.m.eval G T p₁ p₂)) z₂ :=
      ((hpow.const_mul _).mul_const _).const_mul _ |>.congr_deriv (by ring)
    have hcomb := hterm.fun_add (hasDerivAt_eval₂ G T p₁ p₂ z₁ hz₂ xs)
    have hfn : (fun t : ℝ ↦ (c : ℂ) * (z₁ ^ k.z₁Exp * (t : ℂ) ^ k.z₂Exp * k.m.eval G T p₁ p₂) +
        eval G T p₁ p₂ z₁ (t : ℂ) xs) =
        fun t : ℝ ↦ eval G T p₁ p₂ z₁ (t : ℂ) ((k, c) :: xs) := by
      ext t; simp
    rw [hfn] at hcomb
    refine hcomb.congr_deriv ?_
    dsimp only [deriv₂, List.filterMap_cons]
    split_ifs with h0
    · simp [h0]
    · simp only [eval_cons, BivKey.eval_apply]; push_cast; ring

end BivLPoly

/-! ### 2. Schwarz Mixed-Partial Commutation on Open Sets -/

/-- Partial derivative with respect to the first variable. -/
noncomputable def part₁ (u : ℝ → ℝ → ℂ) (z₁ z₂ : ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ u t z₂) z₁

/-- Partial derivative with respect to the second variable. -/
noncomputable def part₂ (u : ℝ → ℝ → ℂ) (z₁ z₂ : ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ u z₁ s) z₂

theorem part₁_def (u : ℝ → ℝ → ℂ) (z₁ z₂ : ℝ) :
    part₁ u z₁ z₂ = deriv (fun t : ℝ ↦ u t z₂) z₁ := by
  simp [part₁]

theorem part₂_def (u : ℝ → ℝ → ℂ) (z₁ z₂ : ℝ) :
    part₂ u z₁ z₂ = deriv (fun s : ℝ ↦ u z₁ s) z₂ := by
  simp [part₂]

/-- Apply `LOp` in variable `z₁` to a bivariate function. -/
noncomputable def opEval₁ (G T p₁ p₂ : ℂ) (A : LOp) (u : ℝ → ℝ → ℂ) (z₁ z₂ : ℝ) : ℂ :=
  LOp.eval G T p₁ p₂ A (fun t : ℝ ↦ u t z₂) z₁

/-- Apply `LOp` in variable `z₂` to a bivariate function. -/
noncomputable def opEval₂ (G T p₁ p₂ : ℂ) (B : LOp) (u : ℝ → ℝ → ℂ) (z₁ z₂ : ℝ) : ℂ :=
  LOp.eval G T p₁ p₂ B (fun s : ℝ ↦ u z₁ s) z₂

@[simp]
theorem opEval₁_def (G T p₁ p₂ : ℂ) (A : LOp) (u : ℝ → ℝ → ℂ) (z₁ z₂ : ℝ) :
    opEval₁ G T p₁ p₂ A u z₁ z₂ = LOp.eval G T p₁ p₂ A (fun t : ℝ ↦ u t z₂) z₁ := by
  simp [opEval₁]

@[simp]
theorem opEval₂_def (G T p₁ p₂ : ℂ) (B : LOp) (u : ℝ → ℝ → ℂ) (z₁ z₂ : ℝ) :
    opEval₂ G T p₁ p₂ B u z₁ z₂ = LOp.eval G T p₁ p₂ B (fun s : ℝ ↦ u z₁ s) z₂ := by
  simp [opEval₂]

private theorem part₁_eq_fderiv {u : ℝ → ℝ → ℂ} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) S) {p : ℝ × ℝ} (hp : p ∈ S) :
    part₁ u p.1 p.2 = fderiv ℝ (Function.uncurry u) p (1, 0) := by
  have hat : ContDiffAt ℝ ∞ (Function.uncurry u) p := hu.contDiffAt (hS.mem_nhds hp)
  have hdiff : DifferentiableAt ℝ (Function.uncurry u) p :=
    hat.differentiableAt (by simp)
  have hpath : HasDerivAt (fun t : ℝ ↦ (t, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt p.1 hpath).deriv

private theorem part₂_eq_fderiv {u : ℝ → ℝ → ℂ} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) S) {p : ℝ × ℝ} (hp : p ∈ S) :
    part₂ u p.1 p.2 = fderiv ℝ (Function.uncurry u) p (0, 1) := by
  have hat : ContDiffAt ℝ ∞ (Function.uncurry u) p := hu.contDiffAt (hS.mem_nhds hp)
  have hdiff : DifferentiableAt ℝ (Function.uncurry u) p :=
    hat.differentiableAt (by simp)
  have hpath : HasDerivAt (fun s : ℝ ↦ (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt p.2 hpath).deriv

theorem contDiffOn_part₁ {u : ℝ → ℝ → ℂ} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) S) :
    ContDiffOn ℝ ∞ (Function.uncurry (part₁ u)) S := by
  intro p hp
  have hat : ContDiffAt ℝ ∞ (Function.uncurry u) p := hu.contDiffAt (hS.mem_nhds hp)
  have hf : ContDiffAt ℝ ∞ (fun q ↦ fderiv ℝ (Function.uncurry u) q (1, 0)) p :=
    (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp p
      (hat.fderiv_right (by simp))
  have hev : Function.uncurry (part₁ u) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (Function.uncurry u) q ((1 : ℝ), (0 : ℝ)) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact part₁_eq_fderiv hS hu hq
  exact (hf.congr_of_eventuallyEq hev).contDiffWithinAt

theorem contDiffOn_part₂ {u : ℝ → ℝ → ℂ} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) S) :
    ContDiffOn ℝ ∞ (Function.uncurry (part₂ u)) S := by
  intro p hp
  have hat : ContDiffAt ℝ ∞ (Function.uncurry u) p := hu.contDiffAt (hS.mem_nhds hp)
  have hf : ContDiffAt ℝ ∞ (fun q ↦ fderiv ℝ (Function.uncurry u) q (0, 1)) p :=
    (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp p
      (hat.fderiv_right (by simp))
  have hev : Function.uncurry (part₂ u) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (Function.uncurry u) q ((0 : ℝ), (1 : ℝ)) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact part₂_eq_fderiv hS hu hq
  exact (hf.congr_of_eventuallyEq hev).contDiffWithinAt

theorem part₁_part₂_comm {u : ℝ → ℝ → ℂ} {S : Set (ℝ × ℝ)} (hS : IsOpen S)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) S) {z₁ z₂ : ℝ} (hz : (z₁, z₂) ∈ S) :
    part₁ (part₂ u) z₁ z₂ = part₂ (part₁ u) z₁ z₂ := by
  let F := Function.uncurry u
  have hat : ContDiffAt ℝ ∞ F (z₁, z₂) := hu.contDiffAt (hS.mem_nhds hz)
  have hf_cd : ContDiffAt ℝ ∞ (fderiv ℝ F) (z₁, z₂) := hat.fderiv_right (by simp)
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ F) (z₁, z₂) :=
    hf_cd.differentiableAt (by simp)
  have hev₂ : (fun t : ℝ ↦ part₂ u t z₂) =ᶠ[𝓝 z₁]
      fun t : ℝ ↦ fderiv ℝ F (t, z₂) ((0 : ℝ), (1 : ℝ)) := by
    have hcont : Continuous fun t : ℝ ↦ (t, z₂) := continuous_id.prodMk continuous_const
    filter_upwards [(hS.preimage hcont).mem_nhds hz] with t ht
    exact part₂_eq_fderiv hS hu ht
  have hev₁ : (fun s : ℝ ↦ part₁ u z₁ s) =ᶠ[𝓝 z₂]
      fun s : ℝ ↦ fderiv ℝ F (z₁, s) ((1 : ℝ), (0 : ℝ)) := by
    have hcont : Continuous fun s : ℝ ↦ (z₁, s) := continuous_const.prodMk continuous_id
    filter_upwards [(hS.preimage hcont).mem_nhds hz] with s hs
    exact part₁_eq_fderiv hS hu hs
  have hd12 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ F (t, z₂) ((0 : ℝ), (1 : ℝ)))
      (fderiv ℝ (fderiv ℝ F) (z₁, z₂) (1, 0) (0, 1)) z₁ := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp
      (z₁, z₂) hf_diff.hasFDerivAt
    have hpath : HasDerivAt (fun t : ℝ ↦ (t, z₂)) ((1 : ℝ), (0 : ℝ)) z₁ :=
      (hasDerivAt_id z₁).prodMk (hasDerivAt_const z₁ z₂)
    exact hcomp.comp_hasDerivAt z₁ hpath
  have hd21 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (z₁, s) ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ (fderiv ℝ F) (z₁, z₂) (0, 1) (1, 0)) z₂ := by
    have hcomp := (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp
      (z₁, z₂) hf_diff.hasFDerivAt
    have hpath : HasDerivAt (fun s : ℝ ↦ (z₁, s)) ((0 : ℝ), (1 : ℝ)) z₂ :=
      (hasDerivAt_const z₂ z₁).prodMk (hasDerivAt_id z₂)
    exact hcomp.comp_hasDerivAt z₂ hpath
  have hsymm := (hat.isSymmSndFDerivAt (by simp)) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  change deriv (fun t : ℝ ↦ part₂ u t z₂) z₁ = deriv (fun s : ℝ ↦ part₁ u z₁ s) z₂
  rw [hev₂.deriv_eq, hev₁.deriv_eq, hd12.deriv, hd21.deriv, hsymm]

theorem contDiffOn_opEval₁ (G T p₁ p₂ : ℂ) {S : Set (ℝ × ℝ)} (hS_open : IsOpen S)
    (hS_ne : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ∀ (A : LOp) {u : ℝ → ℝ → ℂ}, ContDiffOn ℝ ∞ (Function.uncurry u) S →
      ContDiffOn ℝ ∞ (Function.uncurry (opEval₁ G T p₁ p₂ A u)) S
  | [], u, _ => by
    refine (contDiffOn_const (c := (0 : ℂ))).congr fun p _ ↦ ?_
    simp [Function.uncurry]
  | a :: t, u, hu => by
    have ha : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ LPoly.eval G T p₁ p₂ (p.1 : ℂ) a) S :=
      (LPoly.contDiffOn_eval G T p₁ p₂ a).comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffOn
        fun p hp ↦ (hS_ne p hp).1
    have hu_d : ContDiffOn ℝ ∞ (Function.uncurry fun x y ↦ 2 * part₁ u x y) S :=
      contDiffOn_const.mul (contDiffOn_part₁ hS_open hu)
    have htail := contDiffOn_opEval₁ G T p₁ p₂ hS_open hS_ne t hu_d
    refine ((ha.mul hu).add htail).congr fun p _ ↦ ?_
    simp [Function.uncurry, part₁]

theorem contDiffOn_opEval₂ (G T p₁ p₂ : ℂ) {S : Set (ℝ × ℝ)} (hS_open : IsOpen S)
    (hS_ne : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ∀ (B : LOp) {u : ℝ → ℝ → ℂ}, ContDiffOn ℝ ∞ (Function.uncurry u) S →
      ContDiffOn ℝ ∞ (Function.uncurry (opEval₂ G T p₁ p₂ B u)) S
  | [], u, _ => by
    refine (contDiffOn_const (c := (0 : ℂ))).congr fun p _ ↦ ?_
    simp [Function.uncurry]
  | b :: ts, u, hu => by
    have hb : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ LPoly.eval G T p₁ p₂ (p.2 : ℂ) b) S :=
      (LPoly.contDiffOn_eval G T p₁ p₂ b).comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.contDiffOn
        fun p hp ↦ (hS_ne p hp).2
    have hu_d : ContDiffOn ℝ ∞ (Function.uncurry fun x y ↦ 2 * part₂ u x y) S :=
      contDiffOn_const.mul (contDiffOn_part₂ hS_open hu)
    have htail := contDiffOn_opEval₂ G T p₁ p₂ hS_open hS_ne ts hu_d
    refine ((hb.mul hu).add htail).congr fun p _ ↦ ?_
    simp [Function.uncurry, part₂]

theorem part₁_opEval₂ (G T p₁ p₂ : ℂ) {S : Set (ℝ × ℝ)} (hS_open : IsOpen S)
    (hS_ne : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ∀ (B : LOp) {u : ℝ → ℝ → ℂ}, ContDiffOn ℝ ∞ (Function.uncurry u) S →
      ∀ {z₁ z₂ : ℝ}, (z₁, z₂) ∈ S →
        part₁ (opEval₂ G T p₁ p₂ B u) z₁ z₂ = opEval₂ G T p₁ p₂ B (part₁ u) z₁ z₂
  | [], _, _, _, _, _ => by simp [part₁, opEval₂]
  | b :: ts, u, hu, z₁, z₂, hz => by
    have hcont₂ : Continuous fun s : ℝ ↦ (z₁, s) := continuous_const.prodMk continuous_id
    have hu_t : ContDiffAt ℝ ∞ (fun t : ℝ ↦ u t z₂) z₁ :=
      (hu.contDiffAt (hS_open.mem_nhds hz)).comp z₁ (contDiffAt_id.prodMk contDiffAt_const)
    have h2_cd : ContDiffOn ℝ ∞ (Function.uncurry fun x y ↦ 2 * part₂ u x y) S :=
      contDiffOn_const.mul (contDiffOn_part₂ hS_open hu)
    have htail_cd := contDiffOn_opEval₂ G T p₁ p₂ hS_open hS_ne ts h2_cd
    have htail_t : ContDiffAt ℝ ∞
        (fun t : ℝ ↦ opEval₂ G T p₁ p₂ ts (fun x y ↦ 2 * part₂ u x y) t z₂) z₁ :=
      (htail_cd.contDiffAt (hS_open.mem_nhds hz)).comp z₁ (contDiffAt_id.prodMk contDiffAt_const)
    have hd1 : DifferentiableAt ℝ (fun t : ℝ ↦ u t z₂) z₁ :=
      hu_t.differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ
        (fun t : ℝ ↦ opEval₂ G T p₁ p₂ ts (fun x y ↦ 2 * part₂ u x y) t z₂) z₁ :=
      htail_t.differentiableAt (by simp)
    have hderiv : part₁ (opEval₂ G T p₁ p₂ (b :: ts) u) z₁ z₂ =
        LPoly.eval G T p₁ p₂ (z₂ : ℂ) b * part₁ u z₁ z₂ +
          part₁ (opEval₂ G T p₁ p₂ ts (fun x y ↦ 2 * part₂ u x y)) z₁ z₂ := by
      dsimp only [part₁]
      have hfun : (fun t : ℝ ↦ opEval₂ G T p₁ p₂ (b :: ts) u t z₂) = fun t : ℝ ↦
          LPoly.eval G T p₁ p₂ (z₂ : ℂ) b * u t z₂ +
            opEval₂ G T p₁ p₂ ts (fun x y ↦ 2 * part₂ u x y) t z₂ := by
        ext t; simp [opEval₂, part₂]
      rw [hfun, deriv_fun_add (hd1.const_mul _) hd2, deriv_const_mul_field]
    rw [hderiv, part₁_opEval₂ G T p₁ p₂ hS_open hS_ne ts h2_cd hz]
    have hcongr : (fun s : ℝ ↦ part₁ (fun x y ↦ 2 * part₂ u x y) z₁ s) =ᶠ[𝓝 z₂]
        fun s : ℝ ↦ 2 * part₂ (part₁ u) z₁ s := by
      filter_upwards [(hS_open.preimage hcont₂).mem_nhds hz] with s hs
      dsimp only [part₁]
      rw [deriv_const_mul_field]
      exact congrArg (2 * ·) (part₁_part₂_comm hS_open hu hs)
    simp only [opEval₂, LOp.eval_cons]
    rw [LOp.eval_congr_nhds G T p₁ p₂ ts hcongr]
    simp only [part₂]

theorem opEval₁_opEval₂_comm (G T p₁ p₂ : ℂ) {S : Set (ℝ × ℝ)} (hS_open : IsOpen S)
    (hS_ne : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) :
    ∀ (A B : LOp) {u : ℝ → ℝ → ℂ}, ContDiffOn ℝ ∞ (Function.uncurry u) S →
      ∀ {z₁ z₂ : ℝ}, (z₁, z₂) ∈ S →
        opEval₁ G T p₁ p₂ A (opEval₂ G T p₁ p₂ B u) z₁ z₂ =
          opEval₂ G T p₁ p₂ B (opEval₁ G T p₁ p₂ A u) z₁ z₂
  | [], B, u, _, z₁, z₂, _ => by
    simp only [opEval₁, opEval₂, LOp.eval_nil]
    have h0 : (fun _ : ℝ ↦ (0 : ℂ)) = (0 : ℝ → ℂ) := rfl
    rw [h0, LOp.eval_zero_fun]
  | a :: at_, B, u, hu, z₁, z₂, hz => by
    have hcont₁ : Continuous fun t : ℝ ↦ (t, z₂) := continuous_id.prodMk continuous_const
    have hu₁ : ContDiffOn ℝ ∞ (Function.uncurry fun x y ↦ 2 * part₁ u x y) S :=
      contDiffOn_const.mul (contDiffOn_part₁ hS_open hu)
    have hcongr₁ : (fun t : ℝ ↦ 2 * deriv (fun x ↦ opEval₂ G T p₁ p₂ B u x z₂) t) =ᶠ[𝓝 z₁]
        fun t : ℝ ↦ opEval₂ G T p₁ p₂ B (fun x y ↦ 2 * part₁ u x y) t z₂ := by
      filter_upwards [(hS_open.preimage hcont₁).mem_nhds hz] with t ht
      have hpart := part₁_opEval₂ G T p₁ p₂ hS_open hS_ne B hu ht
      dsimp only [part₁] at hpart
      rw [hpart]
      dsimp only [opEval₂]
      rw [← LOp.eval_const_mul_fun G T p₁ p₂ 2 B (fun s ↦ part₁ u t s)]
    have hLHS : opEval₁ G T p₁ p₂ (a :: at_) (opEval₂ G T p₁ p₂ B u) z₁ z₂ =
        LPoly.eval G T p₁ p₂ (z₁ : ℂ) a * opEval₂ G T p₁ p₂ B u z₁ z₂ +
          opEval₂ G T p₁ p₂ B (opEval₁ G T p₁ p₂ at_ (fun x y ↦ 2 * part₁ u x y)) z₁ z₂ := by
      simp only [opEval₁, LOp.eval_cons]
      rw [LOp.eval_congr_nhds G T p₁ p₂ at_ hcongr₁]
      exact congrArg (_ + ·) (opEval₁_opEval₂_comm G T p₁ p₂ hS_open hS_ne at_ B hu₁ hz)
    have hat_cd := contDiffOn_opEval₁ G T p₁ p₂ hS_open hS_ne at_ hu₁
    have hcu_s : ContDiffAt ℝ B.length
        (fun s : ℝ ↦ LPoly.eval G T p₁ p₂ (z₁ : ℂ) a * u z₁ s) z₂ := by
      have hu_s : ContDiffAt ℝ ∞ (fun s : ℝ ↦ u z₁ s) z₂ :=
        (hu.contDiffAt (hS_open.mem_nhds hz)).comp z₂ (contDiffAt_const.prodMk contDiffAt_id)
      exact (contDiffAt_const.mul hu_s).of_le (WithTop.coe_le_coe.mpr le_top)
    have htail_s : ContDiffAt ℝ B.length
        (fun s : ℝ ↦ opEval₁ G T p₁ p₂ at_ (fun x y ↦ 2 * part₁ u x y) z₁ s) z₂ := by
      have h_s : ContDiffAt ℝ ∞
          (fun s : ℝ ↦ opEval₁ G T p₁ p₂ at_ (fun x y ↦ 2 * part₁ u x y) z₁ s) z₂ :=
        (hat_cd.contDiffAt (hS_open.mem_nhds hz)).comp z₂ (contDiffAt_const.prodMk contDiffAt_id)
      exact h_s.of_le (WithTop.coe_le_coe.mpr le_top)
    rw [hLHS]
    dsimp only [opEval₂]
    have hev_s : (fun s : ℝ ↦ opEval₁ G T p₁ p₂ (a :: at_) u z₁ s) =
        fun s : ℝ ↦ LPoly.eval G T p₁ p₂ (z₁ : ℂ) a * u z₁ s +
          opEval₁ G T p₁ p₂ at_ (fun x y ↦ 2 * part₁ u x y) z₁ s := by
      ext s; simp [opEval₁, part₁]
    rw [hev_s, LOp.eval_add_fun G T p₁ p₂ B hcu_s htail_s,
      LOp.eval_const_mul_fun G T p₁ p₂ _ B (fun s ↦ u z₁ s)]

theorem contDiffOn_iter_opEval₁ (G T p₁ p₂ : ℂ) {S : Set (ℝ × ℝ)} (hS_open : IsOpen S)
    (hS_ne : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) (A : LOp) :
    ∀ (m : ℕ) {u : ℝ → ℝ → ℂ}, ContDiffOn ℝ ∞ (Function.uncurry u) S →
      ContDiffOn ℝ ∞ (Function.uncurry ((opEval₁ G T p₁ p₂ A)^[m] u)) S
  | 0, _, hu => hu
  | m + 1, u, hu => by
    rw [Function.iterate_succ_apply']
    exact contDiffOn_opEval₁ G T p₁ p₂ hS_open hS_ne A
      (contDiffOn_iter_opEval₁ G T p₁ p₂ hS_open hS_ne A m hu)

theorem contDiffOn_iter_opEval₂ (G T p₁ p₂ : ℂ) {S : Set (ℝ × ℝ)} (hS_open : IsOpen S)
    (hS_ne : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) (B : LOp) :
    ∀ (m : ℕ) {u : ℝ → ℝ → ℂ}, ContDiffOn ℝ ∞ (Function.uncurry u) S →
      ContDiffOn ℝ ∞ (Function.uncurry ((opEval₂ G T p₁ p₂ B)^[m] u)) S
  | 0, _, hu => hu
  | m + 1, u, hu => by
    rw [Function.iterate_succ_apply']
    exact contDiffOn_opEval₂ G T p₁ p₂ hS_open hS_ne B
      (contDiffOn_iter_opEval₂ G T p₁ p₂ hS_open hS_ne B m hu)

theorem opEval₁_iter_opEval₂_comm (G T p₁ p₂ : ℂ) {S : Set (ℝ × ℝ)} (hS_open : IsOpen S)
    (hS_ne : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) (A B : LOp) :
    ∀ (m : ℕ) {u : ℝ → ℝ → ℂ}, ContDiffOn ℝ ∞ (Function.uncurry u) S →
      ∀ {z₁ z₂ : ℝ}, (z₁, z₂) ∈ S →
        opEval₁ G T p₁ p₂ A ((opEval₂ G T p₁ p₂ B)^[m] u) z₁ z₂ =
          (opEval₂ G T p₁ p₂ B)^[m] (opEval₁ G T p₁ p₂ A u) z₁ z₂
  | 0, _, _, _, _, _ => rfl
  | m + 1, u, hu, z₁, z₂, hz => by
    have hm_cd := contDiffOn_iter_opEval₂ G T p₁ p₂ hS_open hS_ne B m hu
    rw [Function.iterate_succ_apply',
      opEval₁_opEval₂_comm G T p₁ p₂ hS_open hS_ne A B hm_cd hz]
    have hcont₂ : Continuous fun s : ℝ ↦ (z₁, s) := continuous_const.prodMk continuous_id
    have hev : (fun s : ℝ ↦ opEval₁ G T p₁ p₂ A ((opEval₂ G T p₁ p₂ B)^[m] u) z₁ s) =ᶠ[𝓝 z₂]
        fun s : ℝ ↦ (opEval₂ G T p₁ p₂ B)^[m] (opEval₁ G T p₁ p₂ A u) z₁ s := by
      filter_upwards [(hS_open.preimage hcont₂).mem_nhds hz] with s hs
      exact opEval₁_iter_opEval₂_comm G T p₁ p₂ hS_open hS_ne A B m hu hs
    dsimp only [opEval₂]
    rw [LOp.eval_congr_nhds G T p₁ p₂ B hev, Function.iterate_succ_apply']
    rfl

theorem opEval₁_congr (G T p₁ p₂ : ℂ) {S : Set (ℝ × ℝ)} (hS_open : IsOpen S)
    (A : LOp) {u v : ℝ → ℝ → ℂ} (huv : ∀ p ∈ S, u p.1 p.2 = v p.1 p.2)
    {z₁ z₂ : ℝ} (hz : (z₁, z₂) ∈ S) :
    opEval₁ G T p₁ p₂ A u z₁ z₂ = opEval₁ G T p₁ p₂ A v z₁ z₂ := by
  have hcont₁ : Continuous fun t : ℝ ↦ (t, z₂) := continuous_id.prodMk continuous_const
  have hev : (fun t : ℝ ↦ u t z₂) =ᶠ[𝓝 z₁] fun t : ℝ ↦ v t z₂ := by
    filter_upwards [(hS_open.preimage hcont₁).mem_nhds hz] with t ht
    exact huv (t, z₂) ht
  exact LOp.eval_congr_nhds G T p₁ p₂ A hev

theorem opEval₂_congr (G T p₁ p₂ : ℂ) {S : Set (ℝ × ℝ)} (hS_open : IsOpen S)
    (B : LOp) {u v : ℝ → ℝ → ℂ} (huv : ∀ p ∈ S, u p.1 p.2 = v p.1 p.2)
    {z₁ z₂ : ℝ} (hz : (z₁, z₂) ∈ S) :
    opEval₂ G T p₁ p₂ B u z₁ z₂ = opEval₂ G T p₁ p₂ B v z₁ z₂ := by
  have hcont₂ : Continuous fun s : ℝ ↦ (z₁, s) := continuous_const.prodMk continuous_id
  have hev : (fun s : ℝ ↦ u z₁ s) =ᶠ[𝓝 z₂] fun s : ℝ ↦ v z₁ s := by
    filter_upwards [(hS_open.preimage hcont₂).mem_nhds hz] with s hs
    exact huv (z₁, s) hs
  exact LOp.eval_congr_nhds G T p₁ p₂ B hev

theorem iter_opEval₂_congr (G T p₁ p₂ : ℂ) {S : Set (ℝ × ℝ)} (hS_open : IsOpen S) (B : LOp) :
    ∀ (m : ℕ) {u v : ℝ → ℝ → ℂ}, (∀ p ∈ S, u p.1 p.2 = v p.1 p.2) →
      ∀ {z₁ z₂ : ℝ}, (z₁, z₂) ∈ S →
        (opEval₂ G T p₁ p₂ B)^[m] u z₁ z₂ = (opEval₂ G T p₁ p₂ B)^[m] v z₁ z₂
  | 0, _, _, huv, z₁, z₂, hz => huv (z₁, z₂) hz
  | m + 1, u, v, huv, z₁, z₂, hz => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact opEval₂_congr G T p₁ p₂ hS_open B
      (fun p hp ↦ iter_opEval₂_congr G T p₁ p₂ hS_open B m huv hp) hz

theorem iter_opEval₁_eq (G T p₁ p₂ : ℂ) (A : LOp) (u : ℝ → ℝ → ℂ) :
    ∀ (k : ℕ) (z₁ z₂ : ℝ),
      (fun v t ↦ LOp.eval G T p₁ p₂ A v t)^[k] (fun t ↦ u t z₂) z₁ =
        (opEval₁ G T p₁ p₂ A)^[k] u z₁ z₂
  | 0, _, _ => rfl
  | k + 1, z₁, z₂ => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (fun v t ↦ LOp.eval G T p₁ p₂ A v t)^[k] (fun t ↦ u t z₂) =
        fun t ↦ (opEval₁ G T p₁ p₂ A)^[k] u t z₂ :=
      funext fun t ↦ iter_opEval₁_eq G T p₁ p₂ A u k t z₂
    rw [hfun]
    rfl

theorem iter_opEval₂_eq (G T p₁ p₂ : ℂ) (B : LOp) (u : ℝ → ℝ → ℂ) :
    ∀ (k : ℕ) (z₁ z₂ : ℝ),
      (fun v s ↦ LOp.eval G T p₁ p₂ B v s)^[k] (fun s ↦ u z₁ s) z₂ =
        (opEval₂ G T p₁ p₂ B)^[k] u z₁ z₂
  | 0, _, _ => rfl
  | k + 1, z₁, z₂ => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (fun v s ↦ LOp.eval G T p₁ p₂ B v s)^[k] (fun s ↦ u z₁ s) =
        fun s ↦ (opEval₂ G T p₁ p₂ B)^[k] u z₁ s :=
      funext fun s ↦ iter_opEval₂_eq G T p₁ p₂ B u k z₁ s
    rw [hfun]
    rfl

/-! ### 3. Bivariate Bessel Module `M_n(z₁) ⊗ M_n(z₂)` and `commPow4` -/

/-- Bivariate module element `(p₀₀, p₀₁, p₁₀, p₁₁)` over `M_n(z₁) ⊗ M_n(z₂)`. -/
abbrev BivMod := BivLPoly × BivLPoly × BivLPoly × BivLPoly

namespace BivMod

/-- Zero element of `BivMod`. -/
@[expose] def zero : BivMod := (BivLPoly.zero, BivLPoly.zero, BivLPoly.zero, BivLPoly.zero)

/-- Addition in `BivMod`. -/
@[expose] def add (a b : BivMod) : BivMod :=
  (BivLPoly.add a.1 b.1, BivLPoly.add a.2.1 b.2.1,
   BivLPoly.add a.2.2.1 b.2.2.1, BivLPoly.add a.2.2.2 b.2.2.2)

/-- Integer scaling in `BivMod`. -/
@[expose] def scale (c : ℤ) (a : BivMod) : BivMod :=
  (BivLPoly.scale c a.1, BivLPoly.scale c a.2.1,
   BivLPoly.scale c a.2.2.1, BivLPoly.scale c a.2.2.2)

/-- Negation in `BivMod`. -/
@[expose] def neg (a : BivMod) : BivMod := scale (-1) a

/-- Subtraction in `BivMod`. -/
@[expose] def sub (a b : BivMod) : BivMod := add a (neg b)

/-- Left multiplication by `a : LPoly` in variable `z₁`. -/
@[expose] def smul₁ (a : LPoly) (b : BivMod) : BivMod :=
  (BivLPoly.mul₁ a b.1, BivLPoly.mul₁ a b.2.1,
   BivLPoly.mul₁ a b.2.2.1, BivLPoly.mul₁ a b.2.2.2)

/-- Left multiplication by `a : LPoly` in variable `z₂`. -/
@[expose] def smul₂ (a : LPoly) (b : BivMod) : BivMod :=
  (BivLPoly.mul₂ a b.1, BivLPoly.mul₂ a b.2.1,
   BivLPoly.mul₂ a b.2.2.1, BivLPoly.mul₂ a b.2.2.2)

/-- Doubled derivative step `2 ∂_{z₁}` in `BivMod`. -/
@[expose] def step₁ (n : ℕ) (b : BivMod) : BivMod :=
  let c : ℤ := 2 * (n : ℤ) + 1
  let zInvC := LPoly.term (-1) c
  let zInvNegC := LPoly.term (-1) (-c)
  let twoT : LPoly := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ 2)
  let negTwoT : LPoly := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ (-2))
  (BivLPoly.add (BivLPoly.add (BivLPoly.deriv₁ b.1) (BivLPoly.mul₁ zInvC b.1))
     (BivLPoly.mul₁ twoT b.2.2.1),
   BivLPoly.add (BivLPoly.add (BivLPoly.deriv₁ b.2.1) (BivLPoly.mul₁ zInvC b.2.1))
     (BivLPoly.mul₁ twoT b.2.2.2),
   BivLPoly.add (BivLPoly.add (BivLPoly.deriv₁ b.2.2.1) (BivLPoly.mul₁ zInvNegC b.2.2.1))
     (BivLPoly.mul₁ negTwoT b.1),
   BivLPoly.add (BivLPoly.add (BivLPoly.deriv₁ b.2.2.2) (BivLPoly.mul₁ zInvNegC b.2.2.2))
     (BivLPoly.mul₁ negTwoT b.2.1))

/-- Doubled derivative step `2 ∂_{z₂}` in `BivMod`. -/
@[expose] def step₂ (n : ℕ) (b : BivMod) : BivMod :=
  let c : ℤ := 2 * (n : ℤ) + 1
  let zInvC := LPoly.term (-1) c
  let zInvNegC := LPoly.term (-1) (-c)
  let twoT : LPoly := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ 2)
  let negTwoT : LPoly := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ (-2))
  (BivLPoly.add (BivLPoly.add (BivLPoly.deriv₂ b.1) (BivLPoly.mul₂ zInvC b.1))
     (BivLPoly.mul₂ twoT b.2.1),
   BivLPoly.add (BivLPoly.add (BivLPoly.deriv₂ b.2.1) (BivLPoly.mul₂ zInvNegC b.2.1))
     (BivLPoly.mul₂ negTwoT b.1),
   BivLPoly.add (BivLPoly.add (BivLPoly.deriv₂ b.2.2.1) (BivLPoly.mul₂ zInvC b.2.2.1))
     (BivLPoly.mul₂ twoT b.2.2.2),
   BivLPoly.add (BivLPoly.add (BivLPoly.deriv₂ b.2.2.2) (BivLPoly.mul₂ zInvNegC b.2.2.2))
     (BivLPoly.mul₂ negTwoT b.2.2.1))

/-- Apply differential operator `op : LOp` in variable `z₁`. -/
@[expose] def applyOp₁ (n : ℕ) (op : LOp) (b : BivMod) : BivMod :=
  match op with
  | [] => zero
  | a :: t => add (smul₁ a b) (applyOp₁ n t (step₁ n b))

/-- Apply differential operator `op : LOp` in variable `z₂`. -/
@[expose] def applyOp₂ (n : ℕ) (op : LOp) (b : BivMod) : BivMod :=
  match op with
  | [] => zero
  | a :: t => add (smul₂ a b) (applyOp₂ n t (step₂ n b))

/-- Iterated application `applyOp₂^[k]`. -/
@[expose] def applyOp₂Pow (n : ℕ) (op : LOp) : ℕ → BivMod → BivMod
  | 0, b => b
  | k + 1, b => applyOp₂ n op (applyOp₂Pow n op k b)

/-- Base difference `((4 𝔸_μ)(z₁) - (4 𝔸_μ)(z₂)) K_{ν₀, Slep}` in `M_n(z₁) ⊗ M_n(z₂)`
for `ν₀ ∈ {n, n + 1}` (`useNext = true` means `ν₀ = n + 1`, `false` means `ν₀ = n`). -/
@[expose] def slepianCommBase (ν₀ μ : ℕ) (useNext : Bool) : BivMod :=
  let coeff : ℤ := 4 * ((μ : ℤ) ^ 2 - (ν₀ : ℤ) ^ 2)
  let base : BivLPoly :=
    if coeff = 0 then []
    else if useNext then [(⟨-1, -2, ⟨2, 0, 0, 0⟩⟩, coeff)]
    else [(⟨-2, -1, ⟨2, 0, 0, 0⟩⟩, coeff)]
  let baseSym : BivLPoly :=
    if coeff = 0 then []
    else if useNext then [(⟨-2, -1, ⟨2, 0, 0, 0⟩⟩, -coeff)]
    else [(⟨-1, -2, ⟨2, 0, 0, 0⟩⟩, -coeff)]
  (BivLPoly.zero, base, baseSym, BivLPoly.zero)

/-- Telescoping representation of `((4 𝔸_μ)^k(z₁) - (4 𝔸_μ)^k(z₂)) K_{ν₀, Slep}`. -/
@[expose] def commPow4 (n ν₀ μ : ℕ) (useNext : Bool) : ℕ → BivMod
  | 0 => zero
  | k + 1 =>
    let Aμ := LOp.slepian4 μ
    add (applyOp₁ n Aμ (commPow4 n ν₀ μ useNext k))
      (applyOp₂Pow n Aμ k (slepianCommBase ν₀ μ useNext))

/-- Evaluation of `BivMod` on a basis pair `(f₀, f₁)`. -/
noncomputable def eval (G T p₁ p₂ : ℂ) (f₀ f₁ : ℝ → ℂ) (b : BivMod) (z₁ z₂ : ℝ) : ℂ :=
  BivLPoly.eval G T p₁ p₂ (z₁ : ℂ) (z₂ : ℂ) b.1 * f₀ z₁ * f₀ z₂ +
    BivLPoly.eval G T p₁ p₂ (z₁ : ℂ) (z₂ : ℂ) b.2.1 * f₀ z₁ * f₁ z₂ +
    BivLPoly.eval G T p₁ p₂ (z₁ : ℂ) (z₂ : ℂ) b.2.2.1 * f₁ z₁ * f₀ z₂ +
    BivLPoly.eval G T p₁ p₂ (z₁ : ℂ) (z₂ : ℂ) b.2.2.2 * f₁ z₁ * f₁ z₂

@[simp]
theorem eval_apply (G T p₁ p₂ : ℂ) (f₀ f₁ : ℝ → ℂ) (b : BivMod) (z₁ z₂ : ℝ) :
    eval G T p₁ p₂ f₀ f₁ b z₁ z₂ =
      BivLPoly.eval G T p₁ p₂ (z₁ : ℂ) (z₂ : ℂ) b.1 * f₀ z₁ * f₀ z₂ +
        BivLPoly.eval G T p₁ p₂ (z₁ : ℂ) (z₂ : ℂ) b.2.1 * f₀ z₁ * f₁ z₂ +
        BivLPoly.eval G T p₁ p₂ (z₁ : ℂ) (z₂ : ℂ) b.2.2.1 * f₁ z₁ * f₀ z₂ +
        BivLPoly.eval G T p₁ p₂ (z₁ : ℂ) (z₂ : ℂ) b.2.2.2 * f₁ z₁ * f₁ z₂ := by
  simp [eval]

theorem eval_zero (G T p₁ p₂ : ℂ) (f₀ f₁ : ℝ → ℂ) (z₁ z₂ : ℝ) :
    eval G T p₁ p₂ f₀ f₁ zero z₁ z₂ = 0 := by
  simp [zero, BivLPoly.eval_zero]

theorem eval_add (G T p₁ p₂ : ℂ) (f₀ f₁ : ℝ → ℂ) (a b : BivMod) (z₁ z₂ : ℝ) :
    eval G T p₁ p₂ f₀ f₁ (add a b) z₁ z₂ =
      eval G T p₁ p₂ f₀ f₁ a z₁ z₂ + eval G T p₁ p₂ f₀ f₁ b z₁ z₂ := by
  simp only [eval_apply, add, BivLPoly.eval_add]; ring

theorem eval_scale (G T p₁ p₂ : ℂ) (f₀ f₁ : ℝ → ℂ) (c : ℤ) (a : BivMod) (z₁ z₂ : ℝ) :
    eval G T p₁ p₂ f₀ f₁ (scale c a) z₁ z₂ =
      (c : ℂ) * eval G T p₁ p₂ f₀ f₁ a z₁ z₂ := by
  simp only [eval_apply, scale, BivLPoly.eval_scale]; ring

theorem eval_neg (G T p₁ p₂ : ℂ) (f₀ f₁ : ℝ → ℂ) (a : BivMod) (z₁ z₂ : ℝ) :
    eval G T p₁ p₂ f₀ f₁ (neg a) z₁ z₂ = -eval G T p₁ p₂ f₀ f₁ a z₁ z₂ := by
  rw [neg, eval_scale]; push_cast; ring

theorem eval_sub (G T p₁ p₂ : ℂ) (f₀ f₁ : ℝ → ℂ) (a b : BivMod) (z₁ z₂ : ℝ) :
    eval G T p₁ p₂ f₀ f₁ (sub a b) z₁ z₂ =
      eval G T p₁ p₂ f₀ f₁ a z₁ z₂ - eval G T p₁ p₂ f₀ f₁ b z₁ z₂ := by
  rw [sub, eval_add, eval_neg, sub_eq_add_neg]

theorem eval_smul₁ (G T p₁ p₂ : ℂ) {z₁ : ℝ} (hz₁ : z₁ ≠ 0) (z₂ : ℝ)
    (f₀ f₁ : ℝ → ℂ) (a : LPoly) (b : BivMod) :
    eval G T p₁ p₂ f₀ f₁ (smul₁ a b) z₁ z₂ =
      LPoly.eval G T p₁ p₂ (z₁ : ℂ) a * eval G T p₁ p₂ f₀ f₁ b z₁ z₂ := by
  have hz₁C : (z₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₁
  simp only [eval_apply, smul₁, BivLPoly.eval_mul₁ _ _ _ _ _ _ hz₁C]; ring

theorem eval_smul₂ (G T p₁ p₂ : ℂ) (z₁ : ℝ) {z₂ : ℝ} (hz₂ : z₂ ≠ 0)
    (f₀ f₁ : ℝ → ℂ) (a : LPoly) (b : BivMod) :
    eval G T p₁ p₂ f₀ f₁ (smul₂ a b) z₁ z₂ =
      LPoly.eval G T p₁ p₂ (z₂ : ℂ) a * eval G T p₁ p₂ f₀ f₁ b z₁ z₂ := by
  have hz₂C : (z₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₂
  simp only [eval_apply, smul₂, BivLPoly.eval_mul₂ _ _ _ _ _ _ hz₂C]; ring

theorem hasDerivAt_eval₁ (G T p₁ p₂ : ℂ) (n : ℕ) {f₀ f₁ : ℝ → ℂ}
    (hf₀ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₀ (((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₀ z - T * f₁ z) z)
    (hf₁ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₁ (-((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₁ z + T * f₀ z) z)
    (b : BivMod) {z₁ : ℝ} (hz₁ : z₁ ≠ 0) (z₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ eval G T p₁ p₂ f₀ f₁ b t z₂)
      (eval G T p₁ p₂ f₀ f₁ (step₁ n b) z₁ z₂ / 2) z₁ := by
  have hz₁C : (z₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₁
  have h1 := ((BivLPoly.hasDerivAt_eval₁ G T p₁ p₂ hz₁ (z₂ : ℂ) b.1).fun_mul
    (hf₀ z₁ hz₁)).mul_const (f₀ z₂)
  have h2 := ((BivLPoly.hasDerivAt_eval₁ G T p₁ p₂ hz₁ (z₂ : ℂ) b.2.1).fun_mul
    (hf₀ z₁ hz₁)).mul_const (f₁ z₂)
  have h3 := ((BivLPoly.hasDerivAt_eval₁ G T p₁ p₂ hz₁ (z₂ : ℂ) b.2.2.1).fun_mul
    (hf₁ z₁ hz₁)).mul_const (f₀ z₂)
  have h4 := ((BivLPoly.hasDerivAt_eval₁ G T p₁ p₂ hz₁ (z₂ : ℂ) b.2.2.2).fun_mul
    (hf₁ z₁ hz₁)).mul_const (f₁ z₂)
  have hsum := ((h1.fun_add h2).fun_add h3).fun_add h4
  have hfn : (fun t : ℝ ↦
      BivLPoly.eval G T p₁ p₂ (t : ℂ) (z₂ : ℂ) b.1 * f₀ t * f₀ z₂ +
      BivLPoly.eval G T p₁ p₂ (t : ℂ) (z₂ : ℂ) b.2.1 * f₀ t * f₁ z₂ +
      BivLPoly.eval G T p₁ p₂ (t : ℂ) (z₂ : ℂ) b.2.2.1 * f₁ t * f₀ z₂ +
      BivLPoly.eval G T p₁ p₂ (t : ℂ) (z₂ : ℂ) b.2.2.2 * f₁ t * f₁ z₂) =
      fun t : ℝ ↦ eval G T p₁ p₂ f₀ f₁ b t z₂ := by
    ext t; simp
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  dsimp only [step₁]
  simp only [eval_apply, BivLPoly.eval_add, BivLPoly.eval_mul₁ _ _ _ _ _ _ hz₁C,
    LPoly.eval_term, LPoly.eval_ofSPoly, SPoly.eval_mono, Mono4.eval_apply, zpow_neg_one]
  push_cast; field_simp [hz₁C]; ring

theorem hasDerivAt_eval₂ (G T p₁ p₂ : ℂ) (n : ℕ) {f₀ f₁ : ℝ → ℂ}
    (hf₀ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₀ (((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₀ z - T * f₁ z) z)
    (hf₁ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₁ (-((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₁ z + T * f₀ z) z)
    (b : BivMod) (z₁ : ℝ) {z₂ : ℝ} (hz₂ : z₂ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ eval G T p₁ p₂ f₀ f₁ b z₁ t)
      (eval G T p₁ p₂ f₀ f₁ (step₂ n b) z₁ z₂ / 2) z₂ := by
  have hz₂C : (z₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₂
  have h1 := ((BivLPoly.hasDerivAt_eval₂ G T p₁ p₂ (z₁ : ℂ) hz₂ b.1).const_mul
    (f₀ z₁)).fun_mul (hf₀ z₂ hz₂)
  have h2 := ((BivLPoly.hasDerivAt_eval₂ G T p₁ p₂ (z₁ : ℂ) hz₂ b.2.1).const_mul
    (f₀ z₁)).fun_mul (hf₁ z₂ hz₂)
  have h3 := ((BivLPoly.hasDerivAt_eval₂ G T p₁ p₂ (z₁ : ℂ) hz₂ b.2.2.1).const_mul
    (f₁ z₁)).fun_mul (hf₀ z₂ hz₂)
  have h4 := ((BivLPoly.hasDerivAt_eval₂ G T p₁ p₂ (z₁ : ℂ) hz₂ b.2.2.2).const_mul
    (f₁ z₁)).fun_mul (hf₁ z₂ hz₂)
  have hsum := ((h1.fun_add h2).fun_add h3).fun_add h4
  have hfn : (fun t : ℝ ↦
      f₀ z₁ * BivLPoly.eval G T p₁ p₂ (z₁ : ℂ) (t : ℂ) b.1 * f₀ t +
      f₀ z₁ * BivLPoly.eval G T p₁ p₂ (z₁ : ℂ) (t : ℂ) b.2.1 * f₁ t +
      f₁ z₁ * BivLPoly.eval G T p₁ p₂ (z₁ : ℂ) (t : ℂ) b.2.2.1 * f₀ t +
      f₁ z₁ * BivLPoly.eval G T p₁ p₂ (z₁ : ℂ) (t : ℂ) b.2.2.2 * f₁ t) =
      fun t : ℝ ↦ eval G T p₁ p₂ f₀ f₁ b z₁ t := by
    ext t; simp; ring
  rw [hfn] at hsum
  refine hsum.congr_deriv ?_
  dsimp only [step₂]
  simp only [eval_apply, BivLPoly.eval_add, BivLPoly.eval_mul₂ _ _ _ _ _ _ hz₂C,
    LPoly.eval_term, LPoly.eval_ofSPoly, SPoly.eval_mono, Mono4.eval_apply, zpow_neg_one]
  push_cast; field_simp [hz₂C]; ring

theorem eval_applyOp₁ (G T p₁ p₂ : ℂ) (n : ℕ) {f₀ f₁ : ℝ → ℂ}
    (hf₀ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₀ (((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₀ z - T * f₁ z) z)
    (hf₁ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₁ (-((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₁ z + T * f₀ z) z)
    (op : LOp) :
    ∀ (b : BivMod) {z₁ : ℝ}, z₁ ≠ 0 → ∀ (z₂ : ℝ),
      eval G T p₁ p₂ f₀ f₁ (applyOp₁ n op b) z₁ z₂ =
        LOp.eval G T p₁ p₂ op (fun t ↦ eval G T p₁ p₂ f₀ f₁ b t z₂) z₁ := by
  induction op with
  | nil => intro b z₁ _ z₂; rw [applyOp₁, eval_zero, LOp.eval_nil]
  | cons a t ih =>
    intro b z₁ hz₁ z₂
    have hstep : (fun s ↦ 2 * deriv (fun y ↦ eval G T p₁ p₂ f₀ f₁ b y z₂) s) =ᶠ[𝓝 z₁]
        fun s ↦ eval G T p₁ p₂ f₀ f₁ (step₁ n b) s z₂ := by
      filter_upwards [isOpen_ne.mem_nhds hz₁] with s hs
      rw [(hasDerivAt_eval₁ G T p₁ p₂ n hf₀ hf₁ b hs z₂).deriv]; ring
    rw [applyOp₁, eval_add, eval_smul₁ G T p₁ p₂ hz₁, ih (step₁ n b) hz₁ z₂,
      LOp.eval_cons, LOp.eval_congr_nhds G T p₁ p₂ t hstep]

theorem eval_applyOp₂ (G T p₁ p₂ : ℂ) (n : ℕ) {f₀ f₁ : ℝ → ℂ}
    (hf₀ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₀ (((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₀ z - T * f₁ z) z)
    (hf₁ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₁ (-((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₁ z + T * f₀ z) z)
    (op : LOp) :
    ∀ (b : BivMod) (z₁ : ℝ) {z₂ : ℝ}, z₂ ≠ 0 →
      eval G T p₁ p₂ f₀ f₁ (applyOp₂ n op b) z₁ z₂ =
        LOp.eval G T p₁ p₂ op (fun t ↦ eval G T p₁ p₂ f₀ f₁ b z₁ t) z₂ := by
  induction op with
  | nil => intro b z₁ z₂ _; rw [applyOp₂, eval_zero, LOp.eval_nil]
  | cons a t ih =>
    intro b z₁ z₂ hz₂
    have hstep : (fun s ↦ 2 * deriv (fun y ↦ eval G T p₁ p₂ f₀ f₁ b z₁ y) s) =ᶠ[𝓝 z₂]
        fun s ↦ eval G T p₁ p₂ f₀ f₁ (step₂ n b) z₁ s := by
      filter_upwards [isOpen_ne.mem_nhds hz₂] with s hs
      rw [(hasDerivAt_eval₂ G T p₁ p₂ n hf₀ hf₁ b z₁ hs).deriv]; ring
    rw [applyOp₂, eval_add, eval_smul₂ G T p₁ p₂ z₁ hz₂, ih (step₂ n b) z₁ hz₂,
      LOp.eval_cons, LOp.eval_congr_nhds G T p₁ p₂ t hstep]

theorem eval_applyOp₂Pow (G T p₁ p₂ : ℂ) (n : ℕ) {f₀ f₁ : ℝ → ℂ}
    (hf₀ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₀ (((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₀ z - T * f₁ z) z)
    (hf₁ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₁ (-((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₁ z + T * f₀ z) z)
    (op : LOp) :
    ∀ (k : ℕ) (b : BivMod) (z₁ : ℝ) {z₂ : ℝ}, z₂ ≠ 0 →
      eval G T p₁ p₂ f₀ f₁ (applyOp₂Pow n op k b) z₁ z₂ =
        (fun v t ↦ LOp.eval G T p₁ p₂ op v t)^[k] (fun t ↦ eval G T p₁ p₂ f₀ f₁ b z₁ t) z₂
  | 0, b, z₁, z₂, _ => rfl
  | k + 1, b, z₁, z₂, hz₂ => by
    rw [applyOp₂Pow, eval_applyOp₂ G T p₁ p₂ n hf₀ hf₁ op _ z₁ hz₂]
    have hev : (fun t ↦ eval G T p₁ p₂ f₀ f₁ (applyOp₂Pow n op k b) z₁ t) =ᶠ[𝓝 z₂]
        (fun v t ↦ LOp.eval G T p₁ p₂ op v t)^[k] (fun t ↦ eval G T p₁ p₂ f₀ f₁ b z₁ t) := by
      filter_upwards [isOpen_ne.mem_nhds hz₂] with t ht
      exact eval_applyOp₂Pow G T p₁ p₂ n hf₀ hf₁ op k b z₁ ht
    rw [LOp.eval_congr_nhds G T p₁ p₂ op hev, Function.iterate_succ_apply']

/-- Telescoping Slepian perturbation identity for `(4 𝔸_μ)^k` on any open locus
`S ⊆ (ℝ \ {0}) × (ℝ \ {0})` where `K` is jointly `C^∞`. -/
theorem eval_commPow4 (G T p₁ p₂ : ℂ) (n ν₀ μ : ℕ) (useNext : Bool)
    {f₀ f₁ : ℝ → ℂ}
    (hf₀ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₀ (((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₀ z - T * f₁ z) z)
    (hf₁ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₁ (-((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₁ z + T * f₀ z) z)
    {S : Set (ℝ × ℝ)} (hS_open : IsOpen S) (hS_ne : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0)
    {K : ℝ → ℝ → ℂ} (hK_smooth : ContDiffOn ℝ ∞ (Function.uncurry K) S)
    (hK₀ : ∀ p ∈ S,
      opEval₁ G T p₁ p₂ (LOp.slepian4 μ) K p.1 p.2 -
        opEval₂ G T p₁ p₂ (LOp.slepian4 μ) K p.1 p.2 =
        eval G T p₁ p₂ f₀ f₁ (slepianCommBase ν₀ μ useNext) p.1 p.2) :
    ∀ (k : ℕ) {z₁ z₂ : ℝ}, (z₁, z₂) ∈ S →
      eval G T p₁ p₂ f₀ f₁ (commPow4 n ν₀ μ useNext k) z₁ z₂ =
        (fun v t ↦ LOp.eval G T p₁ p₂ (LOp.slepian4 μ) v t)^[k] (fun t ↦ K t z₂) z₁ -
        (fun v t ↦ LOp.eval G T p₁ p₂ (LOp.slepian4 μ) v t)^[k] (fun t ↦ K z₁ t) z₂ := by
  let Aμ := LOp.slepian4 μ
  intro k
  induction k with
  | zero =>
    intro z₁ z₂ _
    rw [commPow4, eval_zero]
    simp
  | succ k ih =>
    intro z₁ z₂ hz
    have hne := hS_ne (z₁, z₂) hz
    rw [commPow4, eval_add, eval_applyOp₁ G T p₁ p₂ n hf₀ hf₁ Aμ _ hne.1 z₂,
      eval_applyOp₂Pow G T p₁ p₂ n hf₀ hf₁ Aμ k _ z₁ hne.2]
    have hcont₁ : Continuous fun t : ℝ ↦ (t, z₂) := continuous_id.prodMk continuous_const
    have hih_ev : (fun t ↦ eval G T p₁ p₂ f₀ f₁ (commPow4 n ν₀ μ useNext k) t z₂) =ᶠ[𝓝 z₁]
        fun t ↦ (opEval₁ G T p₁ p₂ Aμ)^[k] K t z₂ -
          (opEval₂ G T p₁ p₂ Aμ)^[k] K t z₂ := by
      filter_upwards [(hS_open.preimage hcont₁).mem_nhds hz] with t ht
      rw [ih ht, iter_opEval₁_eq, iter_opEval₂_eq]
    have hk1_cd := contDiffOn_iter_opEval₁ G T p₁ p₂ hS_open hS_ne Aμ k hK_smooth
    have hk2_cd := contDiffOn_iter_opEval₂ G T p₁ p₂ hS_open hS_ne Aμ k hK_smooth
    have h1_cd : ContDiffAt ℝ Aμ.length
        (fun t : ℝ ↦ (opEval₁ G T p₁ p₂ Aμ)^[k] K t z₂) z₁ :=
      ((hk1_cd.contDiffAt (hS_open.mem_nhds hz)).comp z₁
        (contDiffAt_id.prodMk contDiffAt_const)).of_le (WithTop.coe_le_coe.mpr le_top)
    have h2_cd : ContDiffAt ℝ Aμ.length
        (fun t : ℝ ↦ -((opEval₂ G T p₁ p₂ Aμ)^[k] K t z₂)) z₁ :=
      (((hk2_cd.contDiffAt (hS_open.mem_nhds hz)).comp z₁
        (contDiffAt_id.prodMk contDiffAt_const)).neg).of_le (WithTop.coe_le_coe.mpr le_top)
    have hev_sub : LOp.eval G T p₁ p₂ Aμ
        (fun t ↦ eval G T p₁ p₂ f₀ f₁ (commPow4 n ν₀ μ useNext k) t z₂) z₁ =
        opEval₁ G T p₁ p₂ Aμ ((opEval₁ G T p₁ p₂ Aμ)^[k] K) z₁ z₂ -
          opEval₁ G T p₁ p₂ Aμ ((opEval₂ G T p₁ p₂ Aμ)^[k] K) z₁ z₂ := by
      rw [LOp.eval_congr_nhds G T p₁ p₂ Aμ hih_ev]
      have hsub_fn : (fun t : ℝ ↦ (opEval₁ G T p₁ p₂ Aμ)^[k] K t z₂ -
          (opEval₂ G T p₁ p₂ Aμ)^[k] K t z₂) =
          fun t : ℝ ↦ (opEval₁ G T p₁ p₂ Aμ)^[k] K t z₂ +
            (-(opEval₂ G T p₁ p₂ Aμ)^[k] K t z₂) := by
        ext t; ring
      have hneg_eval : LOp.eval G T p₁ p₂ Aμ
          (fun t ↦ -((opEval₂ G T p₁ p₂ Aμ)^[k] K t z₂)) z₁ =
          -LOp.eval G T p₁ p₂ Aμ (fun t ↦ (opEval₂ G T p₁ p₂ Aμ)^[k] K t z₂) z₁ := by
        have hcm : (fun t ↦ -((opEval₂ G T p₁ p₂ Aμ)^[k] K t z₂)) =
            fun t ↦ (-1 : ℂ) * (opEval₂ G T p₁ p₂ Aμ)^[k] K t z₂ := by ext t; ring
        rw [hcm, LOp.eval_const_mul_fun]; ring
      rw [hsub_fn, LOp.eval_add_fun G T p₁ p₂ Aμ h1_cd h2_cd, hneg_eval]
      simp [opEval₁, sub_eq_add_neg]
    have hcomm := opEval₁_iter_opEval₂_comm G T p₁ p₂ hS_open hS_ne Aμ Aμ k hK_smooth hz
    have hbase : (fun v t ↦ LOp.eval G T p₁ p₂ Aμ v t)^[k]
        (fun t ↦ eval G T p₁ p₂ f₀ f₁ (slepianCommBase ν₀ μ useNext) z₁ t) z₂ =
        (opEval₂ G T p₁ p₂ Aμ)^[k] (opEval₁ G T p₁ p₂ Aμ K) z₁ z₂ -
          (opEval₂ G T p₁ p₂ Aμ)^[k] (opEval₂ G T p₁ p₂ Aμ K) z₁ z₂ := by
      rw [iter_opEval₂_eq G T p₁ p₂ Aμ (fun x y ↦ eval G T p₁ p₂ f₀ f₁
        (slepianCommBase ν₀ μ useNext) x y) k z₁ z₂]
      rw [← iter_opEval₂_congr G T p₁ p₂ hS_open Aμ k
        (u := fun x y ↦ opEval₁ G T p₁ p₂ (LOp.slepian4 μ) K x y -
          opEval₂ G T p₁ p₂ (LOp.slepian4 μ) K x y) hK₀ hz]
      have hlin : ∀ (m : ℕ) {u v : ℝ → ℝ → ℂ},
          ContDiffOn ℝ ∞ (Function.uncurry u) S → ContDiffOn ℝ ∞ (Function.uncurry v) S →
          ∀ p ∈ S, (opEval₂ G T p₁ p₂ Aμ)^[m] (fun x y ↦ u x y - v x y) p.1 p.2 =
            (opEval₂ G T p₁ p₂ Aμ)^[m] u p.1 p.2 - (opEval₂ G T p₁ p₂ Aμ)^[m] v p.1 p.2 := by
        intro m
        induction m with
        | zero => intro _ _ _ _ _ _; rfl
        | succ m ihm =>
          intro u v hu hv p hp
          have hcont₂' : Continuous fun s : ℝ ↦ (p.1, s) := continuous_const.prodMk continuous_id
          have hm_uv := ihm hu hv
          have hev_m : (fun s : ℝ ↦
              (opEval₂ G T p₁ p₂ Aμ)^[m] (fun x y ↦ u x y - v x y) p.1 s) =ᶠ[𝓝 p.2]
              fun s : ℝ ↦ (opEval₂ G T p₁ p₂ Aμ)^[m] u p.1 s -
                (opEval₂ G T p₁ p₂ Aμ)^[m] v p.1 s := by
            filter_upwards [(hS_open.preimage hcont₂').mem_nhds hp] with s hs
            exact hm_uv (p.1, s) hs
          have hm_u := contDiffOn_iter_opEval₂ G T p₁ p₂ hS_open hS_ne Aμ m hu
          have hm_v := contDiffOn_iter_opEval₂ G T p₁ p₂ hS_open hS_ne Aμ m hv
          have h_u_cd : ContDiffAt ℝ Aμ.length
              (fun s ↦ (opEval₂ G T p₁ p₂ Aμ)^[m] u p.1 s) p.2 :=
            ((hm_u.contDiffAt (hS_open.mem_nhds hp)).comp p.2
              (contDiffAt_const.prodMk contDiffAt_id)).of_le (WithTop.coe_le_coe.mpr le_top)
          have h_v_cd : ContDiffAt ℝ Aμ.length
              (fun s ↦ -((opEval₂ G T p₁ p₂ Aμ)^[m] v p.1 s)) p.2 :=
            (((hm_v.contDiffAt (hS_open.mem_nhds hp)).comp p.2
              (contDiffAt_const.prodMk contDiffAt_id)).neg).of_le
              (WithTop.coe_le_coe.mpr le_top)
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply']
          dsimp only [opEval₂]
          rw [LOp.eval_congr_nhds G T p₁ p₂ Aμ hev_m]
          have hsub' : (fun s : ℝ ↦ (opEval₂ G T p₁ p₂ Aμ)^[m] u p.1 s -
              (opEval₂ G T p₁ p₂ Aμ)^[m] v p.1 s) =
              fun s : ℝ ↦ (opEval₂ G T p₁ p₂ Aμ)^[m] u p.1 s +
                (-(opEval₂ G T p₁ p₂ Aμ)^[m] v p.1 s) := by
            ext s; ring
          have hneg : LOp.eval G T p₁ p₂ Aμ
              (fun s ↦ -((opEval₂ G T p₁ p₂ Aμ)^[m] v p.1 s)) p.2 =
              -LOp.eval G T p₁ p₂ Aμ (fun s ↦ (opEval₂ G T p₁ p₂ Aμ)^[m] v p.1 s) p.2 := by
            have hcm : (fun s ↦ -((opEval₂ G T p₁ p₂ Aμ)^[m] v p.1 s)) =
                fun s ↦ (-1 : ℂ) * (opEval₂ G T p₁ p₂ Aμ)^[m] v p.1 s := by ext s; ring
            rw [hcm, LOp.eval_const_mul_fun]; ring
          rw [hsub', LOp.eval_add_fun G T p₁ p₂ Aμ h_u_cd h_v_cd, hneg]
          rfl
      exact hlin k (contDiffOn_opEval₁ G T p₁ p₂ hS_open hS_ne Aμ hK_smooth)
        (contDiffOn_opEval₂ G T p₁ p₂ hS_open hS_ne Aμ hK_smooth) (z₁, z₂) hz
    rw [hev_sub, hbase, hcomm, iter_opEval₁_eq, iter_opEval₂_eq,
      ← Function.iterate_succ_apply' (opEval₁ G T p₁ p₂ Aμ) k K,
      ← Function.iterate_succ_apply (opEval₂ G T p₁ p₂ Aμ) k K]
    ring

end BivMod

end Papers.arxiv_2107_00688

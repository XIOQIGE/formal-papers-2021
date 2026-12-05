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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2107_00688.Darboux
public import Papers.arxiv_2107_00688.KdvAlgebra
public import Papers.arxiv_2107_00688.OperatorAlgebra
public import Papers.arxiv_2107_00688.ThetaPotentials

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Right-Decay and Antiderivatives for the Bispectral Rational Potentials `V₃`–`V₆`

Sparse-polynomial real evaluation bridge (`SPoly` to `Polynomial ℝ`), polynomial nonvanishing
cutoffs, `SmoothRightDecay` bounds, and exact right-normalized antiderivative formulas
`\partial_x^{-1}(V_k)` for the bispectral rational potentials `V₃`–`V₆` of `arXiv:2107.00688`.

## Main declarations

* Fast `SPoly` bridge and real/polynomial evaluation:
  `Papers.arxiv_2107_00688.mergeAddAuxGen`, `mergeAddGenFast`, `spAddFast`, `spMulFastCore`,
  `spMulFast`, `spEvalR`, `spEvalR_coe`, `spEvalR_nil`, `spEvalR_cons`, `spEvalR_add`,
  `spEvalR_scale`, `spEvalR_mul`, `spToPoly`, `eval_spToPoly`, `spMaxG`,
  `natDegree_spToPoly_le`, `spDerivG`, `spDerivT`, `spDerivP1`, `spDerivP2`,
  `hasDerivAt_spEvalR_g`, `hasDerivAt_spEvalR_t`, `hasDerivAt_spEvalR_p1`,
  `hasDerivAt_spEvalR_p2`.
* Concrete sparse polynomials for `θ₃`–`θ₆` and `V₃`–`V₆`:
  `q₃SP`, `p₃SP`, `q₄SP`, `p₄SP`, `q₅SP`, `p₅SP`, `q₆SP`, `p₆SP`, `spEvalR_q₃`,
  `spEvalR_p₃_V₃`, `spEvalR_q₄`, `spEvalR_p₄_V₄`, `spEvalR_q₅`, `spEvalR_p₅_V₅`, `spEvalR_q₆`,
  `spEvalR_p₆_V₆`, `spToPoly_q₃_props`, `spToPoly_q₄_props`, `spToPoly_q₅_props`,
  `spToPoly_q₆_props`, `theta₃_ne_zero_iff_sp`, `theta₄_ne_zero_iff_sp`,
  `theta₅_ne_zero_iff_sp`, `theta₆_ne_zero_iff_sp`.
* Cutoffs, asymptotics, and `SmoothRightDecay`:
  `exists_nonvanishing_cutoff_poly`, `tendsto_rat_zero_atTop`, `smoothRightDecay_rat_of_natDegree`,
  `smoothRightDecay_V₃`, `exists_smoothRightDecay_V₃`, `smoothRightDecay_V₄`,
  `exists_smoothRightDecay_V₄`, `smoothRightDecay_V₅`, `exists_smoothRightDecay_V₅`,
  `smoothRightDecay_V₆`, `exists_smoothRightDecay_V₆`.
* Exact right-normalized antiderivatives:
  `rightAntideriv_thetaPotential`, `rightAntideriv_V₃`, `rightAntideriv_V₄`,
  `rightAntideriv_V₅`, `rightAntideriv_V₆`.

## Source correspondence

* Supports Section 4 (`main.tex` lines 776–791) of `main.tex`
  (`arXiv:2107.00688`).
-/

public section

namespace Papers.arxiv_2107_00688

open scoped Topology ContDiff
open Filter MeasureTheory Set

/-! ### 1. Fast `SPoly` Engine and `Polynomial ℝ` Evaluation Bridge -/

/-- Structural merge step for sorted association lists over `ℤ`, parameterized by `rec_t₁`. -/
@[expose] def mergeAddAuxGen {K : Type} (cmpK : K → K → Ordering)
    (k₁ : K) (c₁ : ℤ) (t₁ : List (K × ℤ)) (rec_t₁ : List (K × ℤ) → List (K × ℤ)) :
    List (K × ℤ) → List (K × ℤ)
  | [] => (k₁, c₁) :: t₁
  | (k₂, c₂) :: t₂ =>
    match cmpK k₁ k₂ with
    | .lt => (k₁, c₁) :: rec_t₁ ((k₂, c₂) :: t₂)
    | .gt => (k₂, c₂) :: mergeAddAuxGen cmpK k₁ c₁ t₁ rec_t₁ t₂
    | .eq =>
      let c := c₁ + c₂
      if c = 0 then rec_t₁ t₂ else (k₁, c) :: rec_t₁ t₂

/-- Fast structurally recursive merge addition for sorted association lists over `ℤ`. -/
@[expose] def mergeAddGenFast {K : Type} (cmpK : K → K → Ordering) :
    List (K × ℤ) → List (K × ℤ) → List (K × ℤ)
  | [], b => b
  | (k₁, c₁) :: t₁, b => mergeAddAuxGen cmpK k₁ c₁ t₁ (mergeAddGenFast cmpK t₁) b

private theorem mergeAddAuxGen_eq {K : Type} (cmpK : K → K → Ordering)
    (k₁ : K) (c₁ : ℤ) (t₁ : List (K × ℤ)) {rec_t₁ : List (K × ℤ) → List (K × ℤ)}
    (hrec : ∀ l, rec_t₁ l = mergeAddGen cmpK t₁ l) :
    ∀ b : List (K × ℤ),
      mergeAddAuxGen cmpK k₁ c₁ t₁ rec_t₁ b = mergeAddGen cmpK ((k₁, c₁) :: t₁) b
  | [] => by simp [mergeAddAuxGen, mergeAddGen]
  | (k₂, c₂) :: t₂ => by
    simp only [mergeAddAuxGen]; rw [mergeAddGen]
    cases cmpK k₁ k₂
    · simp only [hrec]
    · dsimp only; split_ifs <;> simp [hrec]
    · simp [mergeAddAuxGen_eq cmpK k₁ c₁ t₁ hrec t₂]

private theorem mergeAddGenFast_eq {K : Type} (cmpK : K → K → Ordering) :
    ∀ a b : List (K × ℤ), mergeAddGenFast cmpK a b = mergeAddGen cmpK a b
  | [], b => by simp [mergeAddGenFast, mergeAddGen]
  | (k₁, c₁) :: t₁, b => mergeAddAuxGen_eq cmpK k₁ c₁ t₁ (mergeAddGenFast_eq cmpK t₁) b

/-- Kernel-friendly merge addition on `SPoly`. -/
@[expose] def spAddFast : SPoly → SPoly → SPoly := mergeAddGenFast Mono4.cmp

private theorem spAddFast_eq (a b : SPoly) : spAddFast a b = SPoly.add a b :=
  mergeAddGenFast_eq Mono4.cmp a b

/-- Left-folded multiplication helper on `SPoly` using `spAddFast`. -/
@[expose] def spMulFastCore (p q : SPoly) : SPoly :=
  p.foldl (fun acc (m, c) ↦ spAddFast acc (SPoly.mulTerm m c q)) []

private theorem spMulFastCore_foldl (q : SPoly) :
    ∀ p acc : SPoly,
      p.foldl (fun acc (m, c) ↦ spAddFast acc (SPoly.mulTerm m c q)) acc =
        p.foldl (fun acc (m, c) ↦ SPoly.add acc (SPoly.mulTerm m c q)) acc
  | [], _ => rfl
  | (m, c) :: t, acc => by
    change t.foldl (fun acc (m, c) ↦ spAddFast acc (SPoly.mulTerm m c q))
        (spAddFast acc (SPoly.mulTerm m c q)) =
      t.foldl (fun acc (m, c) ↦ SPoly.add acc (SPoly.mulTerm m c q))
        (SPoly.add acc (SPoly.mulTerm m c q))
    rw [spAddFast_eq]; exact spMulFastCore_foldl q t _

/-- Kernel-friendly multiplication on `SPoly`, iterating over the shorter operand. -/
@[expose] def spMulFast (p q : SPoly) : SPoly :=
  if p.length ≤ q.length then spMulFastCore p q else spMulFastCore q p

/-- Real evaluation of an `SPoly` at `(x, t₁, t₂, t₃) : ℝ⁴`. -/
noncomputable def spEvalR (x t₁ t₂ t₃ : ℝ) (p : SPoly) : ℝ :=
  (SPoly.eval (x : ℂ) (t₁ : ℂ) (t₂ : ℂ) (t₃ : ℂ) p).re

private lemma spEval_im (x t₁ t₂ t₃ : ℝ) :
    ∀ p : SPoly, (SPoly.eval (x : ℂ) (t₁ : ℂ) (t₂ : ℂ) (t₃ : ℂ) p).im = 0
  | [] => by simp
  | (m, c) :: xs => by
    have hm : m.eval (x : ℂ) (t₁ : ℂ) (t₂ : ℂ) (t₃ : ℂ) =
        ((x ^ m.g * t₁ ^ m.t * t₂ ^ m.p₁ * t₃ ^ m.p₂ : ℝ) : ℂ) := by
      simp [Mono4.eval_apply]
    simp only [SPoly.eval_cons, hm, Complex.add_im, spEval_im x t₁ t₂ t₃ xs, add_zero]
    rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- Coercion of `spEvalR` to `ℂ` agrees with `SPoly.eval`. -/
theorem spEvalR_coe (x t₁ t₂ t₃ : ℝ) (p : SPoly) :
    (spEvalR x t₁ t₂ t₃ p : ℂ) = SPoly.eval (x : ℂ) (t₁ : ℂ) (t₂ : ℂ) (t₃ : ℂ) p :=
  Complex.ext rfl (spEval_im x t₁ t₂ t₃ p).symm

/-- Real evaluation of the empty `SPoly` is `0`. -/
theorem spEvalR_nil (x t₁ t₂ t₃ : ℝ) : spEvalR x t₁ t₂ t₃ [] = 0 := by
  apply Complex.ofReal_injective; simp [spEvalR_coe]

/-- Real evaluation of a cons-cell in `SPoly`. -/
theorem spEvalR_cons (x t₁ t₂ t₃ : ℝ) (m : Mono4) (c : ℤ) (xs : SPoly) :
    spEvalR x t₁ t₂ t₃ ((m, c) :: xs) =
      (c : ℝ) * (x ^ m.g * t₁ ^ m.t * t₂ ^ m.p₁ * t₃ ^ m.p₂) + spEvalR x t₁ t₂ t₃ xs := by
  apply Complex.ofReal_injective
  rw [spEvalR_coe, SPoly.eval_cons, Mono4.eval_apply, ← spEvalR_coe]
  push_cast; rfl

/-- Real evaluation distributes over `spAddFast`. -/
theorem spEvalR_add (x t₁ t₂ t₃ : ℝ) (p q : SPoly) :
    spEvalR x t₁ t₂ t₃ (spAddFast p q) = spEvalR x t₁ t₂ t₃ p + spEvalR x t₁ t₂ t₃ q := by
  apply Complex.ofReal_injective; simp [spEvalR_coe, spAddFast_eq, SPoly.eval_add]

/-- Real evaluation commutes with `SPoly.scale`. -/
theorem spEvalR_scale (x t₁ t₂ t₃ : ℝ) (c : ℤ) (p : SPoly) :
    spEvalR x t₁ t₂ t₃ (SPoly.scale c p) = (c : ℝ) * spEvalR x t₁ t₂ t₃ p := by
  apply Complex.ofReal_injective; simp [spEvalR_coe, SPoly.eval_scale]

/-- Real evaluation distributes over `spMulFast`. -/
theorem spEvalR_mul (x t₁ t₂ t₃ : ℝ) (p q : SPoly) :
    spEvalR x t₁ t₂ t₃ (spMulFast p q) = spEvalR x t₁ t₂ t₃ p * spEvalR x t₁ t₂ t₃ q := by
  apply Complex.ofReal_injective; push_cast; simp only [spEvalR_coe]
  dsimp only [spMulFast]; split_ifs
  · rw [← SPoly.eval_mul]
    change SPoly.eval (x : ℂ) (t₁ : ℂ) (t₂ : ℂ) (t₃ : ℂ) (spMulFastCore p q) =
      SPoly.eval (x : ℂ) (t₁ : ℂ) (t₂ : ℂ) (t₃ : ℂ)
        (p.foldl (fun acc (m, c) ↦ SPoly.add acc (SPoly.mulTerm m c q)) [])
    rw [spMulFastCore, spMulFastCore_foldl]
  · rw [mul_comm, ← SPoly.eval_mul]
    change SPoly.eval (x : ℂ) (t₁ : ℂ) (t₂ : ℂ) (t₃ : ℂ) (spMulFastCore q p) =
      SPoly.eval (x : ℂ) (t₁ : ℂ) (t₂ : ℂ) (t₃ : ℂ)
        (q.foldl (fun acc (m, c) ↦ SPoly.add acc (SPoly.mulTerm m c p)) [])
    rw [spMulFastCore, spMulFastCore_foldl]

/-- Conversion of an `SPoly` into a univariate `Polynomial ℝ` in `x` with parameters
`(t₁, t₂, t₃)`. -/
noncomputable def spToPoly (t₁ t₂ t₃ : ℝ) : SPoly → Polynomial ℝ
  | [] => 0
  | (m, c) :: xs =>
    Polynomial.C ((c : ℝ) * t₁ ^ m.t * t₂ ^ m.p₁ * t₃ ^ m.p₂) * Polynomial.X ^ m.g +
      spToPoly t₁ t₂ t₃ xs

/-- Evaluating `spToPoly t₁ t₂ t₃ p` at `x` equals `spEvalR x t₁ t₂ t₃ p`. -/
theorem eval_spToPoly (x t₁ t₂ t₃ : ℝ) :
    ∀ p : SPoly, (spToPoly t₁ t₂ t₃ p).eval x = spEvalR x t₁ t₂ t₃ p
  | [] => by simp [spToPoly, spEvalR_nil]
  | (m, c) :: xs => by
    simp only [spToPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, spEvalR_cons, eval_spToPoly x t₁ t₂ t₃ xs]
    ring

/-- Maximum `x`-exponent `m.g` appearing among the terms of an `SPoly`. -/
@[expose] def spMaxG (p : SPoly) : ℕ := p.foldr (fun (m, _) acc ↦ max m.g acc) 0

/-- The `natDegree` of `spToPoly t₁ t₂ t₃ p` is bounded above by `spMaxG p`. -/
theorem natDegree_spToPoly_le (t₁ t₂ t₃ : ℝ) :
    ∀ p : SPoly, (spToPoly t₁ t₂ t₃ p).natDegree ≤ spMaxG p
  | [] => by simp [spToPoly, spMaxG]
  | (m, c) :: xs => by
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_max_left _ _))
        ((natDegree_spToPoly_le t₁ t₂ t₃ xs).trans (le_max_right _ _)))

/-- Formal partial derivative of an `SPoly` in `x` (exponent `m.g`). -/
@[expose] def spDerivG (p : SPoly) : SPoly :=
  p.filterMap fun (m, c) ↦
    if m.g = 0 then none else some (⟨m.g - 1, m.t, m.p₁, m.p₂⟩, c * (m.g : ℤ))

/-- Formal partial derivative of an `SPoly` in `t₁` (exponent `m.t`). -/
@[expose] def spDerivT (p : SPoly) : SPoly :=
  p.filterMap fun (m, c) ↦
    if m.t = 0 then none else some (⟨m.g, m.t - 1, m.p₁, m.p₂⟩, c * (m.t : ℤ))

/-- Formal partial derivative of an `SPoly` in `t₂` (exponent `m.p₁`). -/
@[expose] def spDerivP1 (p : SPoly) : SPoly :=
  p.filterMap fun (m, c) ↦
    if m.p₁ = 0 then none else some (⟨m.g, m.t, m.p₁ - 1, m.p₂⟩, c * (m.p₁ : ℤ))

/-- Formal partial derivative of an `SPoly` in `t₃` (exponent `m.p₂`). -/
@[expose] def spDerivP2 (p : SPoly) : SPoly :=
  p.filterMap fun (m, c) ↦
    if m.p₂ = 0 then none else some (⟨m.g, m.t, m.p₁, m.p₂ - 1⟩, c * (m.p₂ : ℤ))

/-- Derivative of `s ↦ spEvalR s t₁ t₂ t₃ p` at `x` is `spEvalR x t₁ t₂ t₃ (spDerivG p)`. -/
theorem hasDerivAt_spEvalR_g (x t₁ t₂ t₃ : ℝ) :
    ∀ p : SPoly,
      HasDerivAt (fun s ↦ spEvalR s t₁ t₂ t₃ p) (spEvalR x t₁ t₂ t₃ (spDerivG p)) x
  | [] => by simpa [spDerivG, spEvalR_nil] using hasDerivAt_const x (0 : ℝ)
  | (m, c) :: xs => by
    have hfn : (fun s ↦ spEvalR s t₁ t₂ t₃ ((m, c) :: xs)) =
        fun s ↦ (c : ℝ) * (t₁ ^ m.t * t₂ ^ m.p₁ * t₃ ^ m.p₂) * s ^ m.g +
          spEvalR s t₁ t₂ t₃ xs := by ext s; rw [spEvalR_cons]; ring
    have hterm := (hasDerivAt_pow m.g x).const_mul ((c : ℝ) * (t₁ ^ m.t * t₂ ^ m.p₁ * t₃ ^ m.p₂))
    rw [hfn]
    refine (hterm.add (hasDerivAt_spEvalR_g x t₁ t₂ t₃ xs)).congr_deriv ?_
    dsimp only [spDerivG, List.filterMap_cons]
    split_ifs with hg
    · simp only [hg, Nat.cast_zero, zero_mul, mul_zero, zero_add]
    · rw [spEvalR_cons]; push_cast; ring

/-- Derivative of `s ↦ spEvalR x s t₂ t₃ p` at `t₁` is `spEvalR x t₁ t₂ t₃ (spDerivT p)`. -/
theorem hasDerivAt_spEvalR_t (x t₁ t₂ t₃ : ℝ) :
    ∀ p : SPoly,
      HasDerivAt (fun s ↦ spEvalR x s t₂ t₃ p) (spEvalR x t₁ t₂ t₃ (spDerivT p)) t₁
  | [] => by simpa [spDerivT, spEvalR_nil] using hasDerivAt_const t₁ (0 : ℝ)
  | (m, c) :: xs => by
    have hfn : (fun s ↦ spEvalR x s t₂ t₃ ((m, c) :: xs)) =
        fun s ↦ (c : ℝ) * (x ^ m.g * t₂ ^ m.p₁ * t₃ ^ m.p₂) * s ^ m.t +
          spEvalR x s t₂ t₃ xs := by ext s; rw [spEvalR_cons]; ring
    have hterm := (hasDerivAt_pow m.t t₁).const_mul ((c : ℝ) * (x ^ m.g * t₂ ^ m.p₁ * t₃ ^ m.p₂))
    rw [hfn]
    refine (hterm.add (hasDerivAt_spEvalR_t x t₁ t₂ t₃ xs)).congr_deriv ?_
    dsimp only [spDerivT, List.filterMap_cons]
    split_ifs with ht
    · simp only [ht, Nat.cast_zero, zero_mul, mul_zero, zero_add]
    · rw [spEvalR_cons]; push_cast; ring

/-- Derivative of `s ↦ spEvalR x t₁ s t₃ p` at `t₂` is `spEvalR x t₁ t₂ t₃ (spDerivP1 p)`. -/
theorem hasDerivAt_spEvalR_p1 (x t₁ t₂ t₃ : ℝ) :
    ∀ p : SPoly,
      HasDerivAt (fun s ↦ spEvalR x t₁ s t₃ p) (spEvalR x t₁ t₂ t₃ (spDerivP1 p)) t₂
  | [] => by simpa [spDerivP1, spEvalR_nil] using hasDerivAt_const t₂ (0 : ℝ)
  | (m, c) :: xs => by
    have hfn : (fun s ↦ spEvalR x t₁ s t₃ ((m, c) :: xs)) =
        fun s ↦ (c : ℝ) * (x ^ m.g * t₁ ^ m.t * t₃ ^ m.p₂) * s ^ m.p₁ +
          spEvalR x t₁ s t₃ xs := by ext s; rw [spEvalR_cons]; ring
    have hterm := (hasDerivAt_pow m.p₁ t₂).const_mul ((c : ℝ) * (x ^ m.g * t₁ ^ m.t * t₃ ^ m.p₂))
    rw [hfn]
    refine (hterm.add (hasDerivAt_spEvalR_p1 x t₁ t₂ t₃ xs)).congr_deriv ?_
    dsimp only [spDerivP1, List.filterMap_cons]
    split_ifs with hp
    · simp only [hp, Nat.cast_zero, zero_mul, mul_zero, zero_add]
    · rw [spEvalR_cons]; push_cast; ring

/-- Derivative of `s ↦ spEvalR x t₁ t₂ s p` at `t₃` is `spEvalR x t₁ t₂ t₃ (spDerivP2 p)`. -/
theorem hasDerivAt_spEvalR_p2 (x t₁ t₂ t₃ : ℝ) :
    ∀ p : SPoly,
      HasDerivAt (fun s ↦ spEvalR x t₁ t₂ s p) (spEvalR x t₁ t₂ t₃ (spDerivP2 p)) t₃
  | [] => by simpa [spDerivP2, spEvalR_nil] using hasDerivAt_const t₃ (0 : ℝ)
  | (m, c) :: xs => by
    have hfn : (fun s ↦ spEvalR x t₁ t₂ s ((m, c) :: xs)) =
        fun s ↦ (c : ℝ) * (x ^ m.g * t₁ ^ m.t * t₂ ^ m.p₁) * s ^ m.p₂ +
          spEvalR x t₁ t₂ s xs := by ext s; rw [spEvalR_cons]; ring
    have hterm := (hasDerivAt_pow m.p₂ t₃).const_mul ((c : ℝ) * (x ^ m.g * t₁ ^ m.t * t₂ ^ m.p₁))
    rw [hfn]
    refine (hterm.add (hasDerivAt_spEvalR_p2 x t₁ t₂ t₃ xs)).congr_deriv ?_
    dsimp only [spDerivP2, List.filterMap_cons]
    split_ifs with hp
    · simp only [hp, Nat.cast_zero, zero_mul, mul_zero, zero_add]
    · rw [spEvalR_cons]; push_cast; ring

/-! ### 2. Concrete Sparse Polynomials for `θ₃`–`θ₆` and `V₃`–`V₆` -/

/-- Cleared integer sparse polynomial for `4 redTheta₃(t₂, x)`. -/
@[expose] def q₃SP : SPoly := [(⟨0, 1, 0, 0⟩, 4), (⟨4, 0, 0, 0⟩, 3)]

/-- Cleared integer sparse polynomial for `V₃(t₂, x)` numerator over `4 x² q₃SP²`. -/
@[expose] def p₃SP : SPoly :=
  [(⟨0, 2, 0, 0⟩, 48), (⟨4, 1, 0, 0⟩, -1080), (⟨8, 0, 0, 0⟩, 315)]

/-- Cleared integer sparse polynomial for `32 theta₄(t₂, t₃, x)`. -/
@[expose] def q₄SP : SPoly :=
  [(⟨0, 2, 0, 0⟩, -80), (⟨2, 0, 1, 0⟩, 32), (⟨4, 1, 0, 0⟩, 120), (⟨8, 0, 0, 0⟩, 15)]

/-- Cleared integer sparse polynomial for `V₄(t₂, t₃, x)` numerator over `4 x² q₄SP²`. -/
@[expose] def p₄SP : SPoly :=
  [(⟨0, 4, 0, 0⟩, -6400), (⟨2, 2, 1, 0⟩, 46080), (⟨4, 0, 2, 0⟩, 15360),
   (⟨4, 3, 0, 0⟩, 940800), (⟨6, 1, 1, 0⟩, 53760), (⟨8, 2, 0, 0⟩, 986400),
   (⟨10, 0, 1, 0⟩, -100800), (⟨12, 1, 0, 0⟩, -61200), (⟨16, 0, 0, 0⟩, 14175)]

/-- Cleared integer sparse polynomial for `6144 redTheta₅(t₃, t₄, x)`. -/
@[expose] def q₅SP : SPoly :=
  [(⟨0, 2, 0, 0⟩, -14336), (⟨4, 0, 1, 0⟩, 4608), (⟨6, 1, 0, 0⟩, 26880), (⟨12, 0, 0, 0⟩, 1575)]

/-- Cleared integer sparse polynomial for `V₅(t₃, t₄, x)` numerator over `4 x² q₅SP²`. -/
@[expose] def p₅SP : SPoly :=
  [(⟨0, 4, 0, 0⟩, 616562688), (⟨4, 2, 1, 0⟩, 5945425920), (⟨6, 3, 0, 0⟩, 90172293120),
   (⟨8, 0, 2, 0⟩, 743178240), (⟨10, 1, 1, 0⟩, 6688604160), (⟨12, 2, 0, 0⟩, 60557414400),
   (⟨16, 0, 1, 0⟩, -2743372800), (⟨18, 1, 0, 0⟩, -5842368000), (⟨24, 0, 0, 0⟩, 245581875)]

/-- Cleared integer sparse polynomial for `1310720 theta₆(t₃, t₄, t₅, x)`. -/
@[expose] def q₆SP : SPoly :=
  [(⟨0, 3, 0, 0⟩, -32112640), (⟨2, 0, 2, 0⟩, -2359296), (⟨2, 1, 0, 1⟩, 1310720),
   (⟨4, 1, 1, 0⟩, -20643840), (⟨6, 2, 0, 0⟩, -90316800), (⟨8, 0, 0, 1⟩, 614400),
   (⟨10, 0, 1, 0⟩, 4838400), (⟨12, 1, 0, 0⟩, 12700800), (⟨18, 0, 0, 0⟩, 165375)]

/-- Cleared integer sparse polynomial for `V₆(t₃, t₄, t₅, x)` numerator over `4 x² q₆SP²`. -/
@[expose] def p₆SP : SPoly :=
  [(⟨0, 6, 0, 0⟩, -1031221647769600), (⟨2, 3, 2, 0⟩, -1363738015825920),
   (⟨2, 4, 0, 1⟩, 757632231014400), (⟨4, 0, 4, 0⟩, 83494164234240),
   (⟨4, 1, 2, 1⟩, -92771293593600), (⟨4, 2, 0, 2⟩, 25769803776000),
   (⟨4, 4, 1, 0⟩, -64966963809484800), (⟨6, 1, 3, 0⟩, 681869007912960),
   (⟨6, 2, 1, 1⟩, -378816115507200), (⟨6, 5, 0, 0⟩, -701875234013184000),
   (⟨8, 2, 2, 0⟩, -852336259891200), (⟨8, 3, 0, 1⟩, 16691585089536000),
   (⟨10, 0, 2, 1⟩, 304405807104000), (⟨10, 1, 0, 2⟩, -169114337280000),
   (⟨10, 3, 1, 0⟩, 197946217857024000), (⟨12, 0, 3, 0⟩, 4771561026355200),
   (⟨12, 1, 1, 1⟩, -2219625676800000), (⟨12, 4, 0, 0⟩, 814896723787776000),
   (⟨14, 1, 2, 0⟩, 38455014850560000), (⟨14, 2, 0, 1⟩, -15814832947200000),
   (⟨16, 0, 0, 2⟩, 23781703680000), (⟨16, 2, 1, 0⟩, 102080584876032000),
   (⟨18, 0, 1, 1⟩, 326998425600000), (⟨18, 3, 0, 0⟩, 180486997770240000),
   (⟨20, 0, 2, 0⟩, 2586817658880000), (⟨20, 1, 0, 1⟩, -175575859200000),
   (⟨22, 1, 1, 0⟩, 13485201408000000), (⟨24, 2, 0, 0⟩, 29693047910400000),
   (⟨26, 0, 0, 1⟩, -60354201600000), (⟨28, 0, 1, 0⟩, -232043616000000),
   (⟨30, 1, 0, 0⟩, -105019740000000), (⟨36, 0, 0, 0⟩, 3910891359375)]

/-- `spEvalR x t₂ 0 0 q₃SP = 4 * redTheta₃ t₂ x`. -/
theorem spEvalR_q₃ (t₂ x : ℝ) : spEvalR x t₂ 0 0 q₃SP = 4 * redTheta₃ t₂ x := by
  simp only [q₃SP, spEvalR_cons, spEvalR_nil, redTheta₃_apply]; ring

/-- Rational representation of `V₃(t₂, x)` in terms of `p₃SP` and `q₃SP`. -/
theorem spEvalR_p₃_V₃ (t₂ : ℝ) {x : ℝ} (hx : 0 < x) (hθ : theta₃ t₂ x ≠ 0) :
    V₃ t₂ x = spEvalR x t₂ 0 0 p₃SP / (4 * x ^ 2 * spEvalR x t₂ 0 0 q₃SP ^ 2) := by
  have hred : redTheta₃ t₂ x ≠ 0 := (theta₃_ne_zero_iff t₂ hx).mp hθ
  rw [V₃_eq t₂ hx hθ, V₃Rat_apply, spEvalR_q₃]
  simp only [p₃SP, spEvalR_cons, spEvalR_nil]
  field_simp [hx.ne', hred]; ring

/-- `spEvalR x t₂ t₃ 0 q₄SP = 32 * theta₄ t₂ t₃ x`. -/
theorem spEvalR_q₄ (t₂ t₃ x : ℝ) : spEvalR x t₂ t₃ 0 q₄SP = 32 * theta₄ t₂ t₃ x := by
  simp only [q₄SP, spEvalR_cons, spEvalR_nil, theta₄_apply]; ring

/-- Rational representation of `V₄(t₂, t₃, x)` in terms of `p₄SP` and `q₄SP`. -/
theorem spEvalR_p₄_V₄ (t₂ t₃ : ℝ) {x : ℝ} (hx : 0 < x) (hθ : theta₄ t₂ t₃ x ≠ 0) :
    V₄ t₂ t₃ x = spEvalR x t₂ t₃ 0 p₄SP / (4 * x ^ 2 * spEvalR x t₂ t₃ 0 q₄SP ^ 2) := by
  rw [V₄_eq t₂ t₃ hx hθ, V₄Rat_apply, spEvalR_q₄]
  simp only [p₄SP, spEvalR_cons, spEvalR_nil]
  field_simp [hx.ne', hθ]; ring

/-- `spEvalR x t₃ t₄ 0 q₅SP = 6144 * redTheta₅ t₃ t₄ x`. -/
theorem spEvalR_q₅ (t₃ t₄ x : ℝ) : spEvalR x t₃ t₄ 0 q₅SP = 6144 * redTheta₅ t₃ t₄ x := by
  simp only [q₅SP, spEvalR_cons, spEvalR_nil, redTheta₅_apply]; ring

/-- Rational representation of `V₅(t₃, t₄, x)` in terms of `p₅SP` and `q₅SP`. -/
theorem spEvalR_p₅_V₅ (t₃ t₄ : ℝ) {x : ℝ} (hx : 0 < x) (hθ : theta₅ t₃ t₄ x ≠ 0) :
    V₅ t₃ t₄ x = spEvalR x t₃ t₄ 0 p₅SP / (4 * x ^ 2 * spEvalR x t₃ t₄ 0 q₅SP ^ 2) := by
  have hred : redTheta₅ t₃ t₄ x ≠ 0 := (theta₅_ne_zero_iff t₃ t₄ hx).mp hθ
  rw [V₅_eq t₃ t₄ hx hθ, V₅Rat_apply, spEvalR_q₅]
  simp only [p₅SP, spEvalR_cons, spEvalR_nil]
  field_simp [hx.ne', hred]; ring

/-- `spEvalR x t₃ t₄ t₅ q₆SP = 1310720 * theta₆ t₃ t₄ t₅ x`. -/
theorem spEvalR_q₆ (t₃ t₄ t₅ x : ℝ) :
    spEvalR x t₃ t₄ t₅ q₆SP = 1310720 * theta₆ t₃ t₄ t₅ x := by
  simp only [q₆SP, spEvalR_cons, spEvalR_nil, theta₆_apply]; ring

/-- Rational representation of `V₆(t₃, t₄, t₅, x)` in terms of `p₆SP` and `q₆SP`. -/
theorem spEvalR_p₆_V₆ (t₃ t₄ t₅ : ℝ) {x : ℝ} (hx : 0 < x) (hθ : theta₆ t₃ t₄ t₅ x ≠ 0) :
    V₆ t₃ t₄ t₅ x = spEvalR x t₃ t₄ t₅ p₆SP / (4 * x ^ 2 * spEvalR x t₃ t₄ t₅ q₆SP ^ 2) := by
  rw [V₆_eq t₃ t₄ t₅ hx hθ, V₆Rat_apply, spEvalR_q₆]
  simp only [p₆SP, spEvalR_cons, spEvalR_nil, V₆Num_apply]
  field_simp [hx.ne', hθ]; ring

/-! ### 3. Polynomial Nonvanishing Cutoffs and `SmoothRightDecay` for `V₃`–`V₆` -/

/-- Every nonzero real polynomial admits a nonnegative threshold `R ≥ 0` beyond which it has
no real roots. -/
theorem exists_nonvanishing_cutoff_poly (Q : Polynomial ℝ) (hQ : Q ≠ 0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x : ℝ, R < x → Q.eval x ≠ 0 := by
  let S : Finset ℝ := insert 0 Q.roots.toFinset
  have hS : S.Nonempty := Finset.insert_nonempty 0 _
  refine ⟨S.max' hS, Finset.le_max' S 0 (Finset.mem_insert_self 0 _), fun x hx h0 ↦ ?_⟩
  have hmem : x ∈ S := Finset.mem_insert_of_mem
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr h0))
  exact hx.not_ge (Finset.le_max' S x hmem)

private lemma poly_eval_abs_le (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |P.eval x| ≤ C * x ^ P.natDegree := by
  refine ⟨∑ i ∈ P.support, |P.coeff i|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun x hx ↦ ?_⟩
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg (le_trans zero_le_one hx) i)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hx (Polynomial.le_natDegree_of_mem_supp i hi)) (abs_nonneg _)

private lemma rat_abs_bound_of_natDegree (P Q : Polynomial ℝ) (R : ℝ) (k : ℕ)
    (hQ : Q ≠ 0) (hdeg : P.natDegree + k ≤ Q.natDegree) :
    ∃ C R₀ : ℝ, 0 ≤ C ∧ R < R₀ ∧
      ∀ x : ℝ, R₀ ≤ x → |P.eval x / Q.eval x| ≤ C * x ^ (-(k : ℤ)) := by
  obtain ⟨C_P, hC_P, hbd_P⟩ := poly_eval_abs_le P
  obtain ⟨C_E, hC_E, hbd_E⟩ := poly_eval_abs_le Q.eraseLead
  let L : ℝ := |Q.leadingCoeff|
  have hL : 0 < L := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ)
  let R₀ : ℝ := max (max (R + 1) 1) (2 * C_E / L)
  have h1 : 1 ≤ R₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR : R < R₀ := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨2 * C_P / L, R₀, div_nonneg (mul_nonneg (by norm_num) hC_P) hL.le, hR, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := le_trans h1 hx
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hE_le : |Q.eraseLead.eval x| ≤ (L / 2) * x ^ Q.natDegree := by
    rcases Nat.eq_zero_or_pos Q.natDegree with hd0 | hd_pos
    · have hsupp : Q.eraseLead.support = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a ha
        have hlt := Polynomial.lt_natDegree_of_mem_eraseLead_support ha
        omega
      rw [Polynomial.support_eq_empty.mp hsupp, Polynomial.eval_zero, abs_zero, hd0, pow_zero,
        mul_one]
      linarith
    · have hdegE : Q.eraseLead.natDegree ≤ Q.natDegree - 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
        by_contra hnz
        have hlt := Polynomial.lt_natDegree_of_mem_eraseLead_support
          (Polynomial.mem_support_iff.mpr hnz)
        omega
      have hC_Ex : C_E ≤ (L / 2) * x := by
        have h3 : 2 * C_E ≤ x * L := (div_le_iff₀ hL).mp (le_trans (le_max_right _ _) hx)
        linarith
      calc
        |Q.eraseLead.eval x| ≤ C_E * x ^ Q.eraseLead.natDegree := hbd_E x hx1
        _ ≤ C_E * x ^ (Q.natDegree - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hdegE) hC_E
        _ ≤ ((L / 2) * x) * x ^ (Q.natDegree - 1) :=
          mul_le_mul_of_nonneg_right hC_Ex (pow_nonneg hx_pos.le _)
        _ = (L / 2) * x ^ Q.natDegree := by
          rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hd_pos]
  have hQ_lb : (L / 2) * x ^ Q.natDegree ≤ |Q.eval x| := by
    have hsplit : Q.eval x = Q.eraseLead.eval x + Q.leadingCoeff * x ^ Q.natDegree := by
      have hq := congrArg (Polynomial.eval x) (Polynomial.eraseLead_add_C_mul_X_pow Q)
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X_pow] using hq.symm
    have hlead : L * x ^ Q.natDegree = |Q.leadingCoeff * x ^ Q.natDegree| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le _)]
    have htri : |Q.leadingCoeff * x ^ Q.natDegree| ≤ |Q.eval x| + |Q.eraseLead.eval x| := by
      have : Q.leadingCoeff * x ^ Q.natDegree = Q.eval x - Q.eraseLead.eval x := by linarith
      rw [this]; exact abs_sub _ _
    linarith
  have hQ_pos : 0 < (L / 2) * x ^ Q.natDegree := mul_pos (half_pos hL) (pow_pos hx_pos _)
  have hdiv : |P.eval x / Q.eval x| ≤ (C_P * x ^ P.natDegree) / ((L / 2) * x ^ Q.natDegree) := by
    rw [abs_div]
    exact div_le_div₀ (mul_nonneg hC_P (pow_nonneg hx_pos.le _)) (hbd_P x hx1) hQ_pos hQ_lb
  refine hdiv.trans ?_
  have hzpow : x ^ P.natDegree / x ^ Q.natDegree =
      x ^ ((P.natDegree : ℤ) - (Q.natDegree : ℤ)) := by
    rw [← zpow_natCast x P.natDegree, ← zpow_natCast x Q.natDegree, zpow_sub₀ hx_pos.ne']
  have hpow_le : x ^ ((P.natDegree : ℤ) - (Q.natDegree : ℤ)) ≤ x ^ (-(k : ℤ)) :=
    zpow_le_zpow_right₀ hx1 (by omega)
  calc
    (C_P * x ^ P.natDegree) / ((L / 2) * x ^ Q.natDegree)
      = (2 * C_P / L) * (x ^ P.natDegree / x ^ Q.natDegree) := by ring
    _ = (2 * C_P / L) * x ^ ((P.natDegree : ℤ) - (Q.natDegree : ℤ)) := by rw [hzpow]
    _ ≤ (2 * C_P / L) * x ^ (-(k : ℤ)) :=
      mul_le_mul_of_nonneg_left hpow_le (div_nonneg (mul_nonneg (by norm_num) hC_P) hL.le)

/-- A rational function `P(x) / Q(x)` with `Q ≠ 0` and `deg P + 1 ≤ deg Q` tends to `0` at
`+∞`. -/
theorem tendsto_rat_zero_atTop (P Q : Polynomial ℝ) (hQ : Q ≠ 0)
    (hdeg : P.natDegree + 1 ≤ Q.natDegree) :
    Tendsto (fun x ↦ P.eval x / Q.eval x) atTop (𝓝 0) := by
  obtain ⟨C, R₀, _, _, hbd⟩ := rat_abs_bound_of_natDegree P Q 0 1 hQ hdeg
  have hlim : Tendsto (fun x : ℝ ↦ C * x ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Ici_mem_atTop (max R₀ 1)] with x hx
  rw [Real.norm_eq_abs, show x ^ (-1 : ℝ) = x ^ (-(1 : ℕ) : ℤ) by
    rw [← Real.rpow_intCast]; norm_num]
  exact hbd x (le_trans (le_max_left _ _) hx)

private lemma contDiff_poly_eval (P : Polynomial ℝ) : ContDiff ℝ ∞ (fun x ↦ P.eval x) := by
  have hfun : (fun x : ℝ ↦ P.eval x) = fun x ↦ ∑ i ∈ P.support, P.coeff i * x ^ i := by
    ext x; rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma iteratedDeriv_rat_eq (R : ℝ) :
    ∀ (m : ℕ) (P Q : Polynomial ℝ) (p : ℕ),
      2 ≤ p → Q ≠ 0 → P.natDegree + p ≤ Q.natDegree →
      (∀ x : ℝ, R < x → Q.eval x ≠ 0) →
      ∃ P' Q' : Polynomial ℝ, Q' ≠ 0 ∧ P'.natDegree + (p + m) ≤ Q'.natDegree ∧
        (∀ x : ℝ, R < x → Q'.eval x ≠ 0) ∧
        Set.EqOn (iteratedDeriv m (fun x ↦ P.eval x / Q.eval x))
          (fun x ↦ P'.eval x / Q'.eval x) (Set.Ioi R)
  | 0, P, Q, p, _, hQ, hdeg, hQnz =>
    ⟨P, Q, hQ, by simpa using hdeg, hQnz, fun _ _ ↦ rfl⟩
  | m + 1, P, Q, p, hp, hQ, hdeg, hQnz => by
    let P₁ : Polynomial ℝ := P.derivative * Q - P * Q.derivative
    let Q₁ : Polynomial ℝ := Q ^ 2
    have hQ₁ : Q₁ ≠ 0 := pow_ne_zero 2 hQ
    have hQ₁nz : ∀ x : ℝ, R < x → Q₁.eval x ≠ 0 := fun x hx ↦ by
      simp only [Q₁, Polynomial.eval_pow]; exact pow_ne_zero 2 (hQnz x hx)
    have hQ1 : 1 ≤ Q.natDegree := by omega
    have hQ₁deg : Q₁.natDegree = 2 * Q.natDegree := by
      rw [show Q₁ = Q * Q from sq Q, Polynomial.natDegree_mul hQ hQ]; ring
    have hPQ₁ : (P.derivative * Q).natDegree ≤ P.natDegree + Q.natDegree - 1 := by
      rcases Nat.eq_zero_or_pos P.natDegree with hP0 | hPpos
      · have hPder : P.derivative = 0 := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hP0, Polynomial.derivative_C]
        simp [hPder]
      · have hPd := Polynomial.natDegree_derivative_le P
        exact Polynomial.natDegree_mul_le.trans (by omega)
    have hPQ₂ : (P * Q.derivative).natDegree ≤ P.natDegree + Q.natDegree - 1 := by
      have hQd := Polynomial.natDegree_derivative_le Q
      exact Polynomial.natDegree_mul_le.trans (by omega)
    have hP₁deg : P₁.natDegree ≤ P.natDegree + Q.natDegree - 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le hPQ₁ hPQ₂)
    have hdeg₁ : P₁.natDegree + (p + 1) ≤ Q₁.natDegree := by
      have hsum : P.natDegree + Q.natDegree - 1 + (p + 1) = P.natDegree + p + Q.natDegree := by
        omega
      linarith
    have hEq_deriv : Set.EqOn (deriv (fun x ↦ P.eval x / Q.eval x))
        (fun x ↦ P₁.eval x / Q₁.eval x) (Set.Ioi R) := fun x hx ↦ by
      rw [((Polynomial.hasDerivAt (p := P) x).fun_div (Polynomial.hasDerivAt (p := Q) x)
        (hQnz x hx)).deriv]
      simp only [P₁, Q₁, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
    obtain ⟨P', Q', hQ', hdeg', hQ'nz, hEq⟩ :=
      iteratedDeriv_rat_eq R m P₁ Q₁ (p + 1) (by omega) hQ₁ hdeg₁ hQ₁nz
    refine ⟨P', Q', hQ', by simpa only [Nat.add_assoc, Nat.add_comm 1 m] using hdeg', hQ'nz,
      fun x hx ↦ ?_⟩
    rw [iteratedDeriv_succ', hEq_deriv.iteratedDeriv_of_isOpen isOpen_Ioi m hx]
    exact hEq hx

/-- A rational function `P(x) / Q(x)` with `deg P + 2 ≤ deg Q` and `Q` nonvanishing on `(R, +∞)`
(`0 ≤ R`) belongs to `SmoothRightDecay R`. -/
theorem smoothRightDecay_rat_of_natDegree (P Q : Polynomial ℝ) (R : ℝ)
    (hR : 0 ≤ R) (hQ : Q ≠ 0) (hdeg : P.natDegree + 2 ≤ Q.natDegree)
    (hQnz : ∀ x : ℝ, R < x → Q.eval x ≠ 0) :
    SmoothRightDecay R (fun x ↦ P.eval x / Q.eval x) := by
  rw [smoothRightDecay_def]
  refine ⟨hR, (contDiff_poly_eval P).contDiffOn.div (contDiff_poly_eval Q).contDiffOn hQnz,
    fun m ↦ ?_⟩
  obtain ⟨P', Q', hQ', hdeg', _, hEq⟩ := iteratedDeriv_rat_eq R m P Q 2 le_rfl hQ hdeg hQnz
  obtain ⟨C, R₀, hC, hR₀, hbd⟩ := rat_abs_bound_of_natDegree P' Q' R (2 + m) hQ' hdeg'
  refine ⟨C, R₀, hC, hR₀, fun x hx ↦ ?_⟩
  rw [hEq (lt_of_lt_of_le hR₀ hx),
    show (-2 - (m : ℤ) : ℤ) = -((2 + m : ℕ) : ℤ) by push_cast; ring]
  exact hbd x hx

private lemma spToPoly_lead_props (t₁ t₂ t₃ : ℝ) (Q : SPoly) (d : ℕ)
    (hdeg : spMaxG Q ≤ d) (hc : (spToPoly t₁ t₂ t₃ Q).coeff d ≠ 0) :
    spToPoly t₁ t₂ t₃ Q ≠ 0 ∧ (spToPoly t₁ t₂ t₃ Q).natDegree = d :=
  ⟨fun h0 ↦ hc (by simp [h0]),
    le_antisymm ((natDegree_spToPoly_le t₁ t₂ t₃ Q).trans hdeg)
      (Polynomial.le_natDegree_of_ne_zero hc)⟩

/-- `spToPoly t₂ 0 0 q₃SP` is nonzero of degree `4`. -/
theorem spToPoly_q₃_props (t₂ : ℝ) :
    spToPoly t₂ 0 0 q₃SP ≠ 0 ∧ (spToPoly t₂ 0 0 q₃SP).natDegree = 4 :=
  spToPoly_lead_props t₂ 0 0 q₃SP 4 (by decide) (by
    simp only [q₃SP, spToPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero]; norm_num)

/-- `spToPoly t₂ t₃ 0 q₄SP` is nonzero of degree `8`. -/
theorem spToPoly_q₄_props (t₂ t₃ : ℝ) :
    spToPoly t₂ t₃ 0 q₄SP ≠ 0 ∧ (spToPoly t₂ t₃ 0 q₄SP).natDegree = 8 :=
  spToPoly_lead_props t₂ t₃ 0 q₄SP 8 (by decide) (by
    simp only [q₄SP, spToPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero]; norm_num)

/-- `spToPoly t₃ t₄ 0 q₅SP` is nonzero of degree `12`. -/
theorem spToPoly_q₅_props (t₃ t₄ : ℝ) :
    spToPoly t₃ t₄ 0 q₅SP ≠ 0 ∧ (spToPoly t₃ t₄ 0 q₅SP).natDegree = 12 :=
  spToPoly_lead_props t₃ t₄ 0 q₅SP 12 (by decide) (by
    simp only [q₅SP, spToPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero]; norm_num)

/-- `spToPoly t₃ t₄ t₅ q₆SP` is nonzero of degree `18`. -/
theorem spToPoly_q₆_props (t₃ t₄ t₅ : ℝ) :
    spToPoly t₃ t₄ t₅ q₆SP ≠ 0 ∧ (spToPoly t₃ t₄ t₅ q₆SP).natDegree = 18 :=
  spToPoly_lead_props t₃ t₄ t₅ q₆SP 18 (by decide) (by
    simp only [q₆SP, spToPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_zero]; norm_num)

private lemma smoothRightDecay_spRat {t₁ t₂ t₃ R : ℝ} (P Q : SPoly) (d : ℕ)
    (hR : 0 ≤ R) (hp_deg : spMaxG P ≤ 2 * d)
    (hQ_props : spToPoly t₁ t₂ t₃ Q ≠ 0 ∧ (spToPoly t₁ t₂ t₃ Q).natDegree = d)
    (hQ_nz : ∀ x : ℝ, R < x → spEvalR x t₁ t₂ t₃ Q ≠ 0) :
    SmoothRightDecay R
      (fun x ↦ spEvalR x t₁ t₂ t₃ P / (4 * x ^ 2 * spEvalR x t₁ t₂ t₃ Q ^ 2)) := by
  have h4X : (Polynomial.C (4 : ℝ) * Polynomial.X ^ 2) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) h0; simp at this
  have hQ2 : spToPoly t₁ t₂ t₃ Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ_props.1
  have h4Xdeg : (Polynomial.C (4 : ℝ) * Polynomial.X ^ 2).natDegree = 2 :=
    Polynomial.natDegree_C_mul_X_pow 2 4 (by norm_num)
  have hQ2deg : (spToPoly t₁ t₂ t₃ Q ^ 2).natDegree = 2 * d := by
    rw [sq, Polynomial.natDegree_mul hQ_props.1 hQ_props.1, hQ_props.2]; ring
  have hDdeg : (Polynomial.C (4 : ℝ) * Polynomial.X ^ 2 * spToPoly t₁ t₂ t₃ Q ^ 2).natDegree =
      2 + 2 * d := by rw [Polynomial.natDegree_mul h4X hQ2, h4Xdeg, hQ2deg]
  have hPdeg : (spToPoly t₁ t₂ t₃ P).natDegree ≤ 2 * d :=
    (natDegree_spToPoly_le t₁ t₂ t₃ P).trans hp_deg
  have hDnz : ∀ x : ℝ, R < x →
      (Polynomial.C (4 : ℝ) * Polynomial.X ^ 2 * spToPoly t₁ t₂ t₃ Q ^ 2).eval x ≠ 0 :=
    fun x hx ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        eval_spToPoly]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (lt_of_le_of_lt hR hx).ne'))
        (pow_ne_zero 2 (hQ_nz x hx))
  refine (smoothRightDecay_rat_of_natDegree (spToPoly t₁ t₂ t₃ P)
    (Polynomial.C 4 * Polynomial.X ^ 2 * spToPoly t₁ t₂ t₃ Q ^ 2) R hR (mul_ne_zero h4X hQ2)
    (by omega) hDnz).congr_Ioi fun x _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    eval_spToPoly]

private lemma smoothRightDecay_of_spIff {t₁ t₂ t₃ R : ℝ} (V θ : ℝ → ℝ) (P Q : SPoly) (d : ℕ)
    (hR : 0 ≤ R) (hp_deg : spMaxG P ≤ 2 * d)
    (hQ_props : spToPoly t₁ t₂ t₃ Q ≠ 0 ∧ (spToPoly t₁ t₂ t₃ Q).natDegree = d)
    (hiff : ∀ {x : ℝ}, 0 < x → (θ x ≠ 0 ↔ spEvalR x t₁ t₂ t₃ Q ≠ 0))
    (hV_eq : ∀ {x : ℝ}, 0 < x → θ x ≠ 0 →
      V x = spEvalR x t₁ t₂ t₃ P / (4 * x ^ 2 * spEvalR x t₁ t₂ t₃ Q ^ 2))
    (hθ : ∀ x : ℝ, R < x → θ x ≠ 0) : SmoothRightDecay R V :=
  (smoothRightDecay_spRat P Q d hR hp_deg hQ_props fun x hx ↦
    (hiff (lt_of_le_of_lt hR hx)).mp (hθ x hx)).congr_Ioi fun x hx ↦
      (hV_eq (lt_of_le_of_lt hR hx) (hθ x hx)).symm

private lemma exists_smoothRightDecay_of_spIff {t₁ t₂ t₃ : ℝ} (V θ : ℝ → ℝ) (P Q : SPoly) (d : ℕ)
    (hp_deg : spMaxG P ≤ 2 * d)
    (hQ_props : spToPoly t₁ t₂ t₃ Q ≠ 0 ∧ (spToPoly t₁ t₂ t₃ Q).natDegree = d)
    (hiff : ∀ {x : ℝ}, 0 < x → (θ x ≠ 0 ↔ spEvalR x t₁ t₂ t₃ Q ≠ 0))
    (hV_eq : ∀ {x : ℝ}, 0 < x → θ x ≠ 0 →
      V x = spEvalR x t₁ t₂ t₃ P / (4 * x ^ 2 * spEvalR x t₁ t₂ t₃ Q ^ 2)) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ x : ℝ, R < x → θ x ≠ 0) ∧ SmoothRightDecay R V := by
  obtain ⟨R, hR, hq⟩ := exists_nonvanishing_cutoff_poly _ hQ_props.1
  have hθ : ∀ x : ℝ, R < x → θ x ≠ 0 := fun x hx ↦
    (hiff (lt_of_le_of_lt hR hx)).mpr (by simpa only [eval_spToPoly] using hq x hx)
  exact ⟨R, hR, hθ, smoothRightDecay_of_spIff V θ P Q d hR hp_deg hQ_props hiff hV_eq hθ⟩

/-- For `0 < x`, `theta₃ t₂ x ≠ 0 ↔ spEvalR x t₂ 0 0 q₃SP ≠ 0`. -/
theorem theta₃_ne_zero_iff_sp (t₂ : ℝ) {x : ℝ} (hx : 0 < x) :
    theta₃ t₂ x ≠ 0 ↔ spEvalR x t₂ 0 0 q₃SP ≠ 0 := by
  rw [theta₃_ne_zero_iff t₂ hx, spEvalR_q₃, mul_ne_zero_iff]; simp

/-- For `0 < x`, `theta₄ t₂ t₃ x ≠ 0 ↔ spEvalR x t₂ t₃ 0 q₄SP ≠ 0`. -/
theorem theta₄_ne_zero_iff_sp (t₂ t₃ : ℝ) {x : ℝ} (_ : 0 < x) :
    theta₄ t₂ t₃ x ≠ 0 ↔ spEvalR x t₂ t₃ 0 q₄SP ≠ 0 := by
  rw [spEvalR_q₄, mul_ne_zero_iff]; simp

/-- For `0 < x`, `theta₅ t₃ t₄ x ≠ 0 ↔ spEvalR x t₃ t₄ 0 q₅SP ≠ 0`. -/
theorem theta₅_ne_zero_iff_sp (t₃ t₄ : ℝ) {x : ℝ} (hx : 0 < x) :
    theta₅ t₃ t₄ x ≠ 0 ↔ spEvalR x t₃ t₄ 0 q₅SP ≠ 0 := by
  rw [theta₅_ne_zero_iff t₃ t₄ hx, spEvalR_q₅, mul_ne_zero_iff]; simp

/-- For `0 < x`, `theta₆ t₃ t₄ t₅ x ≠ 0 ↔ spEvalR x t₃ t₄ t₅ q₆SP ≠ 0`. -/
theorem theta₆_ne_zero_iff_sp (t₃ t₄ t₅ : ℝ) {x : ℝ} (_ : 0 < x) :
    theta₆ t₃ t₄ t₅ x ≠ 0 ↔ spEvalR x t₃ t₄ t₅ q₆SP ≠ 0 := by
  rw [spEvalR_q₆, mul_ne_zero_iff]; simp

/-- `V₃(t₂)` belongs to `SmoothRightDecay R` whenever `0 ≤ R` and `θ₃(t₂)` does not vanish on
`(R, +∞)`. -/
theorem smoothRightDecay_V₃ (t₂ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ x : ℝ, R < x → theta₃ t₂ x ≠ 0) : SmoothRightDecay R (V₃ t₂) :=
  smoothRightDecay_of_spIff (V₃ t₂) (theta₃ t₂) p₃SP q₃SP 4 hR (by decide)
    (spToPoly_q₃_props t₂) (theta₃_ne_zero_iff_sp t₂) (spEvalR_p₃_V₃ t₂) hθ

/-- For every `t₂ : ℝ`, there exists `R ≥ 0` beyond which `θ₃(t₂)` is nonvanishing and `V₃(t₂)`
satisfies `SmoothRightDecay R`. -/
theorem exists_smoothRightDecay_V₃ (t₂ : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ x : ℝ, R < x → theta₃ t₂ x ≠ 0) ∧ SmoothRightDecay R (V₃ t₂) :=
  exists_smoothRightDecay_of_spIff (V₃ t₂) (theta₃ t₂) p₃SP q₃SP 4 (by decide)
    (spToPoly_q₃_props t₂) (theta₃_ne_zero_iff_sp t₂) (spEvalR_p₃_V₃ t₂)

/-- `V₄(t₂, t₃)` belongs to `SmoothRightDecay R` whenever `0 ≤ R` and `θ₄(t₂, t₃)` does not vanish
on `(R, +∞)`. -/
theorem smoothRightDecay_V₄ (t₂ t₃ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ x : ℝ, R < x → theta₄ t₂ t₃ x ≠ 0) : SmoothRightDecay R (V₄ t₂ t₃) :=
  smoothRightDecay_of_spIff (V₄ t₂ t₃) (theta₄ t₂ t₃) p₄SP q₄SP 8 hR (by decide)
    (spToPoly_q₄_props t₂ t₃) (theta₄_ne_zero_iff_sp t₂ t₃) (spEvalR_p₄_V₄ t₂ t₃) hθ

/-- For every `t₂, t₃ : ℝ`, there exists `R ≥ 0` beyond which `θ₄(t₂, t₃)` is nonvanishing and
`V₄(t₂, t₃)` satisfies `SmoothRightDecay R`. -/
theorem exists_smoothRightDecay_V₄ (t₂ t₃ : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ x : ℝ, R < x → theta₄ t₂ t₃ x ≠ 0) ∧
      SmoothRightDecay R (V₄ t₂ t₃) :=
  exists_smoothRightDecay_of_spIff (V₄ t₂ t₃) (theta₄ t₂ t₃) p₄SP q₄SP 8 (by decide)
    (spToPoly_q₄_props t₂ t₃) (theta₄_ne_zero_iff_sp t₂ t₃) (spEvalR_p₄_V₄ t₂ t₃)

/-- `V₅(t₃, t₄)` belongs to `SmoothRightDecay R` whenever `0 ≤ R` and `θ₅(t₃, t₄)` does not vanish
on `(R, +∞)`. -/
theorem smoothRightDecay_V₅ (t₃ t₄ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ x : ℝ, R < x → theta₅ t₃ t₄ x ≠ 0) : SmoothRightDecay R (V₅ t₃ t₄) :=
  smoothRightDecay_of_spIff (V₅ t₃ t₄) (theta₅ t₃ t₄) p₅SP q₅SP 12 hR (by decide)
    (spToPoly_q₅_props t₃ t₄) (theta₅_ne_zero_iff_sp t₃ t₄) (spEvalR_p₅_V₅ t₃ t₄) hθ

/-- For every `t₃, t₄ : ℝ`, there exists `R ≥ 0` beyond which `θ₅(t₃, t₄)` is nonvanishing and
`V₅(t₃, t₄)` satisfies `SmoothRightDecay R`. -/
theorem exists_smoothRightDecay_V₅ (t₃ t₄ : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ x : ℝ, R < x → theta₅ t₃ t₄ x ≠ 0) ∧
      SmoothRightDecay R (V₅ t₃ t₄) :=
  exists_smoothRightDecay_of_spIff (V₅ t₃ t₄) (theta₅ t₃ t₄) p₅SP q₅SP 12 (by decide)
    (spToPoly_q₅_props t₃ t₄) (theta₅_ne_zero_iff_sp t₃ t₄) (spEvalR_p₅_V₅ t₃ t₄)

/-- `V₆(t₃, t₄, t₅)` belongs to `SmoothRightDecay R` whenever `0 ≤ R` and `θ₆(t₃, t₄, t₅)` does
not vanish on `(R, +∞)`. -/
theorem smoothRightDecay_V₆ (t₃ t₄ t₅ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ x : ℝ, R < x → theta₆ t₃ t₄ t₅ x ≠ 0) : SmoothRightDecay R (V₆ t₃ t₄ t₅) :=
  smoothRightDecay_of_spIff (V₆ t₃ t₄ t₅) (theta₆ t₃ t₄ t₅) p₆SP q₆SP 18 hR (by decide)
    (spToPoly_q₆_props t₃ t₄ t₅) (theta₆_ne_zero_iff_sp t₃ t₄ t₅) (spEvalR_p₆_V₆ t₃ t₄ t₅) hθ

/-- For every `t₃, t₄, t₅ : ℝ`, there exists `R ≥ 0` beyond which `θ₆(t₃, t₄, t₅)` is
nonvanishing and `V₆(t₃, t₄, t₅)` satisfies `SmoothRightDecay R`. -/
theorem exists_smoothRightDecay_V₆ (t₃ t₄ t₅ : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ x : ℝ, R < x → theta₆ t₃ t₄ t₅ x ≠ 0) ∧
      SmoothRightDecay R (V₆ t₃ t₄ t₅) :=
  exists_smoothRightDecay_of_spIff (V₆ t₃ t₄ t₅) (theta₆ t₃ t₄ t₅) p₆SP q₆SP 18 (by decide)
    (spToPoly_q₆_props t₃ t₄ t₅) (theta₆_ne_zero_iff_sp t₃ t₄ t₅) (spEvalR_p₆_V₆ t₃ t₄ t₅)

/-! ### 4. Exact `rightAntideriv` Formulas for `thetaPotential` and `V₃`–`V₆` -/

/-- Exact right-normalized antiderivative of `thetaPotential θ`:
`\partial_x^{-1}(V(x)) = 1/(4x) - 2 \theta'(x)/\theta(x)` whenever the right-hand side vanishes
at `+∞` and `V` satisfies `SmoothRightDecay R`. -/
theorem rightAntideriv_thetaPotential {θ : ℝ → ℝ} {R x : ℝ} (hR : 0 ≤ R)
    (hθ_cd : ContDiffOn ℝ 2 θ (Set.Ioi R))
    (hθ_nz : ∀ t : ℝ, R < t → θ t ≠ 0)
    (hV : SmoothRightDecay R (thetaPotential θ))
    (hlim : Tendsto (fun t ↦ 1 / (4 * t) - 2 * deriv θ t / θ t) atTop (𝓝 0))
    (hx : R < x) :
    rightAntideriv (thetaPotential θ) x = 1 / (4 * x) - 2 * deriv θ x / θ x := by
  let F : ℝ → ℝ := fun t ↦ 1 / (4 * t) - 2 * deriv θ t / θ t
  have hder : ∀ t ∈ Set.Ici x, HasDerivAt F (thetaPotential θ t) t := fun t ht ↦ by
    have hRt : R < t := lt_of_lt_of_le hx ht
    have ht0 : 0 < t := lt_of_le_of_lt hR hRt
    have hθt : ContDiffAt ℝ 2 θ t := hθ_cd.contDiffAt (Ioi_mem_nhds hRt)
    have hθ0 : θ t ≠ 0 := hθ_nz t hRt
    have hd1 : HasDerivAt θ (deriv θ t) t := (hθt.differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (deriv θ) (deriv (deriv θ) t) t :=
      ((hθt.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt
    have h4t : HasDerivAt (fun s : ℝ ↦ 1 / (4 * s)) (-1 / (4 * t ^ 2)) t := by
      have hinv := ((hasDerivAt_id' t).const_mul 4).fun_inv (mul_ne_zero (by norm_num) ht0.ne')
      simpa only [one_div] using hinv.congr_deriv (by ring)
    have hlogd : HasDerivAt (fun s : ℝ ↦ 2 * deriv θ s / θ s)
        (2 * ((deriv (deriv θ) t * θ t - deriv θ t ^ 2) / θ t ^ 2)) t :=
      ((hd2.const_mul 2).fun_div hd1 hθ0).congr_deriv (by ring)
    refine (h4t.sub hlogd).congr_deriv ?_
    rw [thetaPotential_apply, ODE.deriv_deriv_log_abs hθt hθ0]
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hder (hV.integrableOn_Ioi hx) hlim
  rw [rightAntideriv_apply, hint]; ring

private lemma tendsto_spLogDeriv_zero (t₁ t₂ t₃ : ℝ) (Q : SPoly)
    (hQ_nz : spToPoly t₁ t₂ t₃ Q ≠ 0) (hQ_deg : 1 ≤ (spToPoly t₁ t₂ t₃ Q).natDegree) :
    Tendsto (fun t ↦ spEvalR t t₁ t₂ t₃ (spDerivG Q) / spEvalR t t₁ t₂ t₃ Q) atTop (𝓝 0) := by
  have hder : ∀ t : ℝ,
      (spToPoly t₁ t₂ t₃ Q).derivative.eval t = spEvalR t t₁ t₂ t₃ (spDerivG Q) := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ (spToPoly t₁ t₂ t₃ Q).eval s)
        ((spToPoly t₁ t₂ t₃ Q).derivative.eval t) t :=
      Polynomial.hasDerivAt (p := spToPoly t₁ t₂ t₃ Q) t
    have h2 := hasDerivAt_spEvalR_g t t₁ t₂ t₃ Q
    simp only [eval_spToPoly] at h1
    exact h1.unique h2
  simp_rw [← hder, ← eval_spToPoly]
  exact tendsto_rat_zero_atTop (spToPoly t₁ t₂ t₃ Q).derivative (spToPoly t₁ t₂ t₃ Q) hQ_nz
    (by have := Polynomial.natDegree_derivative_le (spToPoly t₁ t₂ t₃ Q); omega)

private lemma tendsto_const_div_mul_zero (c : ℝ) :
    Tendsto (fun t : ℝ ↦ c / (4 * t)) atTop (𝓝 0) := by
  have h : (fun t : ℝ ↦ c / (4 * t)) = fun t ↦ (c / 4) * t⁻¹ := by ext t; ring
  rw [h]; simpa using tendsto_inv_atTop_zero.const_mul (c / 4)

private lemma rightAntideriv_thetaPoly {t₁ t₂ t₃ : ℝ} (c : ℝ) (hc : c ≠ 0) (Q : SPoly)
    (θ θ' : ℝ → ℝ) (hcd : ContDiff ℝ ∞ θ) (hder : ∀ t : ℝ, HasDerivAt θ (θ' t) t)
    (hQ_eq : ∀ t : ℝ, spEvalR t t₁ t₂ t₃ Q = c * θ t)
    (hQ_props : spToPoly t₁ t₂ t₃ Q ≠ 0 ∧ 1 ≤ (spToPoly t₁ t₂ t₃ Q).natDegree)
    {R x : ℝ} (hR : 0 ≤ R) (hθ : ∀ t : ℝ, R < t → θ t ≠ 0)
    (hV : SmoothRightDecay R (thetaPotential θ)) (hx : R < x) :
    rightAntideriv (thetaPotential θ) x = 1 / (4 * x) - 2 * θ' x / θ x := by
  have hθ_cd : ContDiffOn ℝ 2 θ (Set.Ioi R) :=
    hcd.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
  have hd_eq : ∀ t : ℝ, spEvalR t t₁ t₂ t₃ (spDerivG Q) = c * θ' t := fun t ↦
    (hasDerivAt_spEvalR_g t t₁ t₂ t₃ Q).unique
      (((hder t).const_mul c).congr_of_eventuallyEq (Eventually.of_forall hQ_eq))
  have hlim : Tendsto (fun t ↦ 1 / (4 * t) - 2 * deriv θ t / θ t) atTop (𝓝 0) := by
    have hev : (fun t ↦ 1 / (4 * t) - 2 * deriv θ t / θ t) =ᶠ[atTop]
        fun t ↦ 1 / (4 * t) - 2 * (spEvalR t t₁ t₂ t₃ (spDerivG Q) / spEvalR t t₁ t₂ t₃ Q) := by
      filter_upwards [Ioi_mem_atTop R] with t ht
      rw [(hder t).deriv, hQ_eq t, hd_eq t]
      field_simp [hc, hθ t ht]
    rw [tendsto_congr' hev]
    simpa using (tendsto_const_div_mul_zero 1).sub
      ((tendsto_spLogDeriv_zero t₁ t₂ t₃ Q hQ_props.1 hQ_props.2).const_mul 2)
  rw [rightAntideriv_thetaPotential hR hθ_cd hθ hV hlim hx, (hder x).deriv]

private lemma rightAntideriv_thetaRedSqrt {t₁ t₂ t₃ : ℝ} (c : ℝ) (hc : c ≠ 0) (Q : SPoly)
    (θ redθ redθ' : ℝ → ℝ) (hcd : ContDiffOn ℝ ∞ θ (Set.Ioi 0))
    (hred : ∀ t : ℝ, θ t = redθ t * Real.sqrt t)
    (hder_red : ∀ t : ℝ, HasDerivAt redθ (redθ' t) t)
    (hder_θ : ∀ {t : ℝ}, 0 < t →
      HasDerivAt θ (redθ' t * Real.sqrt t + redθ t / (2 * Real.sqrt t)) t)
    (hQ_eq : ∀ t : ℝ, spEvalR t t₁ t₂ t₃ Q = c * redθ t)
    (hQ_props : spToPoly t₁ t₂ t₃ Q ≠ 0 ∧ 1 ≤ (spToPoly t₁ t₂ t₃ Q).natDegree)
    {R x : ℝ} (hR : 0 ≤ R) (hθ : ∀ t : ℝ, R < t → θ t ≠ 0)
    (hV : SmoothRightDecay R (thetaPotential θ)) (hx : R < x) :
    rightAntideriv (thetaPotential θ) x = -3 / (4 * x) - 2 * redθ' x / redθ x := by
  have hθ_cd : ContDiffOn ℝ 2 θ (Set.Ioi R) :=
    (hcd.mono fun _ ht ↦ lt_of_le_of_lt hR ht).of_le (WithTop.coe_le_coe.mpr le_top)
  have hd_eq : ∀ t : ℝ, spEvalR t t₁ t₂ t₃ (spDerivG Q) = c * redθ' t := fun t ↦
    (hasDerivAt_spEvalR_g t t₁ t₂ t₃ Q).unique
      (((hder_red t).const_mul c).congr_of_eventuallyEq (Eventually.of_forall hQ_eq))
  have hred_eq : ∀ {t : ℝ}, R < t →
      1 / (4 * t) - 2 * deriv θ t / θ t = -3 / (4 * t) - 2 * redθ' t / redθ t := fun {t} ht ↦ by
    have ht0 : 0 < t := lt_of_le_of_lt hR ht
    have hsqrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
    have hr : redθ t ≠ 0 := fun h0 ↦ hθ t ht (by rw [hred t, h0, zero_mul])
    rw [(hder_θ ht0).deriv, hred t]
    field_simp [ht0.ne', hsqrt, hr]; rw [Real.sq_sqrt ht0.le]; ring
  have hlim : Tendsto (fun t ↦ 1 / (4 * t) - 2 * deriv θ t / θ t) atTop (𝓝 0) := by
    have hev : (fun t ↦ 1 / (4 * t) - 2 * deriv θ t / θ t) =ᶠ[atTop]
        fun t ↦ -3 / (4 * t) - 2 * (spEvalR t t₁ t₂ t₃ (spDerivG Q) / spEvalR t t₁ t₂ t₃ Q) := by
      filter_upwards [Ioi_mem_atTop R] with t ht
      have hr : redθ t ≠ 0 := fun h0 ↦ hθ t ht (by rw [hred t, h0, zero_mul])
      rw [hred_eq ht, hQ_eq t, hd_eq t]
      field_simp [hc, hr]
    rw [tendsto_congr' hev]
    simpa using (tendsto_const_div_mul_zero (-3)).sub
      ((tendsto_spLogDeriv_zero t₁ t₂ t₃ Q hQ_props.1 hQ_props.2).const_mul 2)
  rw [rightAntideriv_thetaPotential hR hθ_cd hθ hV hlim hx, hred_eq hx]

/-- Exact `rightAntideriv` of `V₃(t₂)` on `(R, +∞)`. -/
theorem rightAntideriv_V₃ (t₂ : ℝ) {R x : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ t : ℝ, R < t → theta₃ t₂ t ≠ 0) (hx : R < x) :
    rightAntideriv (V₃ t₂) x = -3 / (4 * x) - 6 * x ^ 3 / redTheta₃ t₂ x := by
  have hV := smoothRightDecay_V₃ t₂ hR hθ
  obtain ⟨hQ, hd⟩ := spToPoly_q₃_props t₂
  rw [V₃_def, rightAntideriv_thetaRedSqrt 4 (by norm_num) q₃SP (theta₃ t₂) (redTheta₃ t₂)
    (fun t ↦ 3 * t ^ 3) (contDiffOn_theta₃ t₂) (theta₃_eq_redTheta₃ t₂)
    (hasDerivAt_redTheta₃ t₂) (hasDerivAt_theta₃ t₂) (spEvalR_q₃ t₂) ⟨hQ, by omega⟩
    hR hθ (V₃_def t₂ ▸ hV) hx]
  ring

/-- Exact `rightAntideriv` of `V₄(t₂, t₃)` on `(R, +∞)`. -/
theorem rightAntideriv_V₄ (t₂ t₃ : ℝ) {R x : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ t : ℝ, R < t → theta₄ t₂ t₃ t ≠ 0) (hx : R < x) :
    rightAntideriv (V₄ t₂ t₃) x =
      1 / (4 * x) - 2 * ((15 / 4 : ℝ) * x ^ 7 + 15 * t₂ * x ^ 3 + 2 * t₃ * x) /
        theta₄ t₂ t₃ x := by
  have hV := smoothRightDecay_V₄ t₂ t₃ hR hθ
  obtain ⟨hQ, hd⟩ := spToPoly_q₄_props t₂ t₃
  exact V₄_def t₂ t₃ ▸ rightAntideriv_thetaPoly 32 (by norm_num) q₄SP (theta₄ t₂ t₃) _
    (contDiff_theta₄ t₂ t₃) (hasDerivAt_theta₄ t₂ t₃) (spEvalR_q₄ t₂ t₃) ⟨hQ, by omega⟩
    hR hθ (V₄_def t₂ t₃ ▸ hV) hx

/-- Exact `rightAntideriv` of `V₅(t₃, t₄)` on `(R, +∞)`. -/
theorem rightAntideriv_V₅ (t₃ t₄ : ℝ) {R x : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ t : ℝ, R < t → theta₅ t₃ t₄ t ≠ 0) (hx : R < x) :
    rightAntideriv (V₅ t₃ t₄) x =
      -3 / (4 * x) - 2 * ((1575 / 512 : ℝ) * x ^ 11 + (105 / 4 : ℝ) * t₃ * x ^ 5 +
        3 * t₄ * x ^ 3) / redTheta₅ t₃ t₄ x := by
  have hV := smoothRightDecay_V₅ t₃ t₄ hR hθ
  obtain ⟨hQ, hd⟩ := spToPoly_q₅_props t₃ t₄
  exact V₅_def t₃ t₄ ▸ rightAntideriv_thetaRedSqrt 6144 (by norm_num) q₅SP (theta₅ t₃ t₄)
    (redTheta₅ t₃ t₄) _ (contDiffOn_theta₅ t₃ t₄) (theta₅_eq_redTheta₅ t₃ t₄)
    (hasDerivAt_redTheta₅ t₃ t₄) (hasDerivAt_theta₅ t₃ t₄) (spEvalR_q₅ t₃ t₄) ⟨hQ, by omega⟩
    hR hθ (V₅_def t₃ t₄ ▸ hV) hx

/-- Exact `rightAntideriv` of `V₆(t₃, t₄, t₅)` on `(R, +∞)`. -/
theorem rightAntideriv_V₆ (t₃ t₄ t₅ : ℝ) {R x : ℝ} (hR : 0 ≤ R)
    (hθ : ∀ t : ℝ, R < t → theta₆ t₃ t₄ t₅ t ≠ 0) (hx : R < x) :
    rightAntideriv (V₆ t₃ t₄ t₅) x =
      1 / (4 * x) - 2 * ((297675 / 131072 : ℝ) * x ^ 17 + (59535 / 512 : ℝ) * t₃ * x ^ 11 +
        (4725 / 128 : ℝ) * t₄ * x ^ 9 + (15 / 4 : ℝ) * t₅ * x ^ 7 -
        (6615 / 16 : ℝ) * t₃ ^ 2 * x ^ 5 - 63 * t₃ * t₄ * x ^ 3 +
        2 * (t₃ * t₅ - (9 / 5 : ℝ) * t₄ ^ 2) * x) / theta₆ t₃ t₄ t₅ x := by
  have hV := smoothRightDecay_V₆ t₃ t₄ t₅ hR hθ
  obtain ⟨hQ, hd⟩ := spToPoly_q₆_props t₃ t₄ t₅
  exact V₆_def t₃ t₄ t₅ ▸ rightAntideriv_thetaPoly 1310720 (by norm_num) q₆SP (theta₆ t₃ t₄ t₅) _
    (contDiff_theta₆ t₃ t₄ t₅) (hasDerivAt_theta₆ t₃ t₄ t₅) (spEvalR_q₆ t₃ t₄ t₅) ⟨hQ, by omega⟩
    hR hθ (V₆_def t₃ t₄ t₅ ▸ hV) hx

end Papers.arxiv_2107_00688

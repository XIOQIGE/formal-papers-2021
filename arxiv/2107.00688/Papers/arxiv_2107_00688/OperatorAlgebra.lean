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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Computable Polynomial, Laurent Differential Operator, and Bessel Module Engine

Sparse integer-coefficient multivariate polynomial arithmetic in four parameters `(G, T, p₁, p₂)`,
univariate Laurent differential operators in the doubled derivative `D₂ = 2 ∂_z`, and the univariate
Bessel module representation over a Bessel recurrence pair `(f₀, f₁)`, together with proved
evaluation homomorphisms and a divergence-form operator bridge.

## Main declarations

* `Papers.arxiv_2107_00688.Mono4`, `SPoly`, `LPoly`, `LOp`, `BesselMod`.
* `LOp.slepian4`, `LOp.divOpScaled`, `LOp.divOpEval`.
* `LOp.eval_mul`, `LOp.eval_pow`, `LOp.eval_divOpScaled`, `BesselMod.eval_applyOp`.

## Source correspondence

* Supports symbolic verification in `main.tex` (`arXiv:2107.00688`),
  Section 3 (`\eqref{eq2}`) and Section 5 (`\eqref{ooppe}`–`\eqref{nice4}`).
-/

public section

namespace Papers.arxiv_2107_00688

open scoped Topology ContDiff

/-! ### 1. Sparse 4-Variable Parameter Polynomials over `ℤ` -/

/-- Exponent tuple `(g, t, p₁, p₂)` for monomial `G^g * T^t * p₁^p₁ * p₂^p₂`. -/
@[ext]
structure Mono4 where
  /-- Exponent of `G`. -/
  g : ℕ := 0
  /-- Exponent of `T`. -/
  t : ℕ := 0
  /-- Exponent of first deformation parameter `p₁`. -/
  p₁ : ℕ := 0
  /-- Exponent of second deformation parameter `p₂`. -/
  p₂ : ℕ := 0
  deriving DecidableEq, Repr

namespace Mono4

/-- Lexicographical comparison on `Mono4`. -/
@[expose] def cmp (a b : Mono4) : Ordering :=
  match compare a.g b.g with
  | .eq =>
    match compare a.t b.t with
    | .eq =>
      match compare a.p₁ b.p₁ with
      | .eq => compare a.p₂ b.p₂
      | o => o
    | o => o
  | o => o

theorem eq_of_cmp_eq {a b : Mono4} (h : cmp a b = .eq) : a = b := by
  unfold cmp at h
  cases hg : compare a.g b.g <;> simp only [hg] at h
  · cases h
  · cases ht : compare a.t b.t <;> simp only [ht] at h
    · cases h
    · cases hp1 : compare a.p₁ b.p₁ <;> simp only [hp1] at h
      · cases h
      · ext
        · exact (compare_eq_iff_eq.mp hg)
        · exact (compare_eq_iff_eq.mp ht)
        · exact (compare_eq_iff_eq.mp hp1)
        · exact (compare_eq_iff_eq.mp h)
      · cases h
    · cases h
  · cases h

/-- Monomial multiplication. -/
@[expose] def mul (a b : Mono4) : Mono4 :=
  ⟨a.g + b.g, a.t + b.t, a.p₁ + b.p₁, a.p₂ + b.p₂⟩

/-- Evaluation of `Mono4` in `ℂ`. -/
noncomputable def eval (G T p₁ p₂ : ℂ) (m : Mono4) : ℂ :=
  G ^ m.g * T ^ m.t * p₁ ^ m.p₁ * p₂ ^ m.p₂

@[simp]
theorem eval_apply (G T p₁ p₂ : ℂ) (m : Mono4) :
    eval G T p₁ p₂ m = G ^ m.g * T ^ m.t * p₁ ^ m.p₁ * p₂ ^ m.p₂ := by
  simp [eval]

theorem eval_zero (G T p₁ p₂ : ℂ) : eval G T p₁ p₂ ⟨0, 0, 0, 0⟩ = 1 := by
  simp [eval]

theorem eval_mul (G T p₁ p₂ : ℂ) (a b : Mono4) :
    eval G T p₁ p₂ (mul a b) = eval G T p₁ p₂ a * eval G T p₁ p₂ b := by
  simp only [eval, mul, pow_add]; ring

end Mono4

/-- Generic sorted-list merge-add parameterized by key comparison and equality soundness. -/
@[expose] def mergeAddGen {K : Type} (cmpK : K → K → Ordering) :
    List (K × ℤ) → List (K × ℤ) → List (K × ℤ)
  | [], b => b
  | a, [] => a
  | (k₁, c₁) :: t₁, (k₂, c₂) :: t₂ =>
    match cmpK k₁ k₂ with
    | .lt => (k₁, c₁) :: mergeAddGen cmpK t₁ ((k₂, c₂) :: t₂)
    | .gt => (k₂, c₂) :: mergeAddGen cmpK ((k₁, c₁) :: t₁) t₂
    | .eq =>
      let c := c₁ + c₂
      if c = 0 then mergeAddGen cmpK t₁ t₂ else (k₁, c) :: mergeAddGen cmpK t₁ t₂

/-- Evaluation of a sparse association list with respect to a key evaluator `ev : K → ℂ`. -/
noncomputable def evalAssoc {K : Type} (ev : K → ℂ) : List (K × ℤ) → ℂ
  | [] => 0
  | (k, c) :: xs => (c : ℂ) * ev k + evalAssoc ev xs

@[simp]
theorem evalAssoc_nil {K : Type} (ev : K → ℂ) : evalAssoc ev [] = 0 := by
  simp [evalAssoc]

@[simp]
theorem evalAssoc_cons {K : Type} (ev : K → ℂ) (k : K) (c : ℤ) (xs : List (K × ℤ)) :
    evalAssoc ev ((k, c) :: xs) = (c : ℂ) * ev k + evalAssoc ev xs := by
  simp [evalAssoc]

theorem evalAssoc_mergeAddGen {K : Type} {cmpK : K → K → Ordering}
    (heq : ∀ {a b : K}, cmpK a b = .eq → a = b) (ev : K → ℂ) :
    ∀ l₁ l₂ : List (K × ℤ),
      evalAssoc ev (mergeAddGen cmpK l₁ l₂) = evalAssoc ev l₁ + evalAssoc ev l₂
  | [], b => by simp [mergeAddGen, evalAssoc]
  | a :: t₁, [] => by simp [mergeAddGen, evalAssoc]
  | (k₁, c₁) :: t₁, (k₂, c₂) :: t₂ => by
    have ih1 := evalAssoc_mergeAddGen heq ev t₁ ((k₂, c₂) :: t₂)
    have ih2 := evalAssoc_mergeAddGen heq ev ((k₁, c₁) :: t₁) t₂
    have ih3 := evalAssoc_mergeAddGen heq ev t₁ t₂
    simp only [mergeAddGen]
    cases hc : cmpK k₁ k₂
    · simp only [evalAssoc, ih1]; ring
    · simp only
      split_ifs with h0
      · have hk := heq hc; subst hk
        have hc0 : (c₁ : ℂ) + (c₂ : ℂ) = 0 := by exact_mod_cast h0
        simp only [evalAssoc, ih3]; linear_combination -hc0 * ev k₁
      · have hk := heq hc; subst hk
        simp only [evalAssoc, ih3, Int.cast_add]; ring
    · simp only [evalAssoc, ih2]; ring

/-- Sparse multivariate polynomial in `(G, T, p₁, p₂)` over `ℤ`. -/
abbrev SPoly := List (Mono4 × ℤ)

namespace SPoly

/-- Zero polynomial. -/
@[expose] def zero : SPoly := []

/-- Constant integer polynomial. -/
@[expose] def const (c : ℤ) : SPoly := if c = 0 then [] else [(⟨0, 0, 0, 0⟩, c)]

/-- Single monomial polynomial. -/
@[expose] def mono (m : Mono4) (c : ℤ := 1) : SPoly := if c = 0 then [] else [(m, c)]

/-- Addition of sparse polynomials. -/
@[expose] def add : SPoly → SPoly → SPoly := mergeAddGen Mono4.cmp

/-- Integer scaling of a sparse polynomial. -/
@[expose] def scale (c : ℤ) (p : SPoly) : SPoly :=
  if c = 0 then [] else p.map fun (m, a) ↦ (m, c * a)

/-- Negation of a sparse polynomial. -/
@[expose] def neg (p : SPoly) : SPoly := scale (-1) p

/-- Subtraction of sparse polynomials. -/
@[expose] def sub (p q : SPoly) : SPoly := add p (neg q)

/-- Multiplication of a sparse polynomial by one monomial term. -/
@[expose] def mulTerm (m : Mono4) (c : ℤ) (q : SPoly) : SPoly :=
  if c = 0 then [] else q.map fun (m', c') ↦ (Mono4.mul m m', c * c')

/-- Multiplication of sparse polynomials. -/
@[expose] def mul (p q : SPoly) : SPoly :=
  p.foldl (fun acc (m, c) ↦ add acc (mulTerm m c q)) []

/-- Power of a sparse polynomial. -/
@[expose] def pow (p : SPoly) : ℕ → SPoly
  | 0 => const 1
  | k + 1 => mul (pow p k) p

/-- Evaluation of `SPoly` in `ℂ`. -/
noncomputable def eval (G T p₁ p₂ : ℂ) (p : SPoly) : ℂ :=
  evalAssoc (Mono4.eval G T p₁ p₂) p

theorem eval_def (G T p₁ p₂ : ℂ) (p : SPoly) :
    eval G T p₁ p₂ p = evalAssoc (Mono4.eval G T p₁ p₂) p := by
  simp [eval]

@[simp]
theorem eval_nil (G T p₁ p₂ : ℂ) : eval G T p₁ p₂ [] = 0 := by
  simp [eval]

@[simp]
theorem eval_cons (G T p₁ p₂ : ℂ) (m : Mono4) (c : ℤ) (xs : SPoly) :
    eval G T p₁ p₂ ((m, c) :: xs) =
      (c : ℂ) * m.eval G T p₁ p₂ + eval G T p₁ p₂ xs := by
  simp [eval]

theorem eval_zero (G T p₁ p₂ : ℂ) : eval G T p₁ p₂ zero = 0 := by
  simp [eval, zero]

theorem eval_const (G T p₁ p₂ : ℂ) (c : ℤ) : eval G T p₁ p₂ (const c) = (c : ℂ) := by
  dsimp only [const, eval]; split_ifs with h
  · simp [h, evalAssoc]
  · simp [evalAssoc]

theorem eval_mono (G T p₁ p₂ : ℂ) (m : Mono4) (c : ℤ) :
    eval G T p₁ p₂ (mono m c) = (c : ℂ) * m.eval G T p₁ p₂ := by
  dsimp only [mono, eval]; split_ifs with h
  · simp [h, evalAssoc]
  · simp [evalAssoc]

theorem eval_add (G T p₁ p₂ : ℂ) (p q : SPoly) :
    eval G T p₁ p₂ (add p q) = eval G T p₁ p₂ p + eval G T p₁ p₂ q :=
  evalAssoc_mergeAddGen Mono4.eq_of_cmp_eq _ p q

theorem eval_scale (G T p₁ p₂ : ℂ) (c : ℤ) (p : SPoly) :
    eval G T p₁ p₂ (scale c p) = (c : ℂ) * eval G T p₁ p₂ p := by
  dsimp only [scale]; split_ifs with h
  · simp [h, eval, evalAssoc]
  · induction p with
    | nil => simp [eval, evalAssoc]
    | cons x xs ih =>
      rcases x with ⟨m, a⟩
      simp only [List.map_cons, eval, evalAssoc] at ih ⊢
      push_cast; rw [ih]; ring

theorem eval_neg (G T p₁ p₂ : ℂ) (p : SPoly) :
    eval G T p₁ p₂ (neg p) = -eval G T p₁ p₂ p := by
  simp [neg, eval_scale]

theorem eval_sub (G T p₁ p₂ : ℂ) (p q : SPoly) :
    eval G T p₁ p₂ (sub p q) = eval G T p₁ p₂ p - eval G T p₁ p₂ q := by
  simp [sub, eval_add, eval_neg, sub_eq_add_neg]

theorem eval_mulTerm (G T p₁ p₂ : ℂ) (m : Mono4) (c : ℤ) (q : SPoly) :
    eval G T p₁ p₂ (mulTerm m c q) = (c : ℂ) * m.eval G T p₁ p₂ * eval G T p₁ p₂ q := by
  dsimp only [mulTerm]; split_ifs with h
  · simp [h, eval, evalAssoc]
  · induction q with
    | nil => simp [eval, evalAssoc]
    | cons x xs ih =>
      rcases x with ⟨m', c'⟩
      simp only [List.map_cons, eval, evalAssoc] at ih ⊢
      rw [ih, Mono4.eval_mul]; push_cast; ring

private theorem eval_foldl_mul (G T p₁ p₂ : ℂ) (q : SPoly) :
    ∀ (p acc : SPoly),
      eval G T p₁ p₂ (p.foldl (fun a (m, c) ↦ add a (mulTerm m c q)) acc) =
        eval G T p₁ p₂ acc + eval G T p₁ p₂ p * eval G T p₁ p₂ q
  | [], acc => by simp [eval, evalAssoc]
  | (m, c) :: xs, acc => by
    simp only [List.foldl_cons, eval_foldl_mul, eval_add, eval_mulTerm]
    simp only [eval, evalAssoc]; ring

theorem eval_mul (G T p₁ p₂ : ℂ) (p q : SPoly) :
    eval G T p₁ p₂ (mul p q) = eval G T p₁ p₂ p * eval G T p₁ p₂ q := by
  rw [mul, eval_foldl_mul]
  simp [eval, evalAssoc]

theorem eval_pow (G T p₁ p₂ : ℂ) (p : SPoly) :
    ∀ k : ℕ, eval G T p₁ p₂ (pow p k) = (eval G T p₁ p₂ p) ^ k
  | 0 => by simp [pow, eval_const]
  | k + 1 => by simp [pow, eval_mul, eval_pow G T p₁ p₂ p k, pow_succ]

end SPoly

/-! ### 2. Univariate Laurent Polynomials in `z` with `SPoly` Coefficients -/

/-- Key `(zExp, mono)` for univariate Laurent polynomials in `z` over `ℤ[G, T, p₁, p₂]`. -/
@[ext]
structure LKey where
  /-- Laurent exponent in `z`. -/
  zExp : ℤ
  /-- Parameter monomial. -/
  m : Mono4
  deriving DecidableEq, Repr

namespace LKey

/-- Comparison on `LKey`. -/
@[expose] def cmp (a b : LKey) : Ordering :=
  match compare a.zExp b.zExp with
  | .eq => Mono4.cmp a.m b.m
  | o => o

theorem eq_of_cmp_eq {a b : LKey} (h : cmp a b = .eq) : a = b := by
  unfold cmp at h
  cases hz : compare a.zExp b.zExp <;> simp only [hz] at h
  · cases h
  · exact LKey.ext (compare_eq_iff_eq.mp hz) (Mono4.eq_of_cmp_eq h)
  · cases h

/-- Evaluation of `LKey` at `(G, T, p₁, p₂, z)`. -/
noncomputable def eval (G T p₁ p₂ z : ℂ) (k : LKey) : ℂ :=
  z ^ k.zExp * k.m.eval G T p₁ p₂

@[simp]
theorem eval_apply (G T p₁ p₂ z : ℂ) (k : LKey) :
    eval G T p₁ p₂ z k = z ^ k.zExp * k.m.eval G T p₁ p₂ := by
  simp [eval]

end LKey

/-- Sparse Laurent polynomial in `z` with `SPoly` coefficients. -/
abbrev LPoly := List (LKey × ℤ)

namespace LPoly

/-- Zero Laurent polynomial. -/
@[expose] def zero : LPoly := []

/-- Embed an `SPoly` at `z^p`. -/
@[expose] def ofSPoly (p : ℤ) (s : SPoly) : LPoly :=
  s.map fun (m, c) ↦ (⟨p, m⟩, c)

/-- Constant `c * z^p`. -/
@[expose] def term (p : ℤ) (c : ℤ) : LPoly :=
  if c = 0 then [] else [(⟨p, ⟨0, 0, 0, 0⟩⟩, c)]

/-- Addition of Laurent polynomials. -/
@[expose] def add : LPoly → LPoly → LPoly := mergeAddGen LKey.cmp

/-- Integer scaling of a Laurent polynomial. -/
@[expose] def scale (c : ℤ) (a : LPoly) : LPoly :=
  if c = 0 then [] else a.map fun (k, v) ↦ (k, c * v)

/-- Negation of a Laurent polynomial. -/
@[expose] def neg (a : LPoly) : LPoly := scale (-1) a

/-- Subtraction of Laurent polynomials. -/
@[expose] def sub (a b : LPoly) : LPoly := add a (neg b)

/-- Multiplication of a Laurent polynomial by one term. -/
@[expose] def mulTerm (k : LKey) (c : ℤ) (b : LPoly) : LPoly :=
  if c = 0 then [] else
    b.map fun (k', c') ↦ (⟨k.zExp + k'.zExp, Mono4.mul k.m k'.m⟩, c * c')

/-- Multiplication of Laurent polynomials. -/
@[expose] def mul (a b : LPoly) : LPoly :=
  a.foldl (fun acc (k, c) ↦ add acc (mulTerm k c b)) []

/-- Doubled derivative `D₂ = 2 ∂_z` acting on a Laurent polynomial in `z`. -/
@[expose] def deriv₂ (a : LPoly) : LPoly :=
  a.filterMap fun (k, c) ↦
    if k.zExp = 0 then none else some (⟨k.zExp - 1, k.m⟩, 2 * k.zExp * c)

/-- Evaluation of `LPoly` in `ℂ`. -/
noncomputable def eval (G T p₁ p₂ z : ℂ) (a : LPoly) : ℂ :=
  evalAssoc (LKey.eval G T p₁ p₂ z) a

theorem eval_def (G T p₁ p₂ z : ℂ) (a : LPoly) :
    eval G T p₁ p₂ z a = evalAssoc (LKey.eval G T p₁ p₂ z) a := by
  simp [eval]

@[simp]
theorem eval_nil (G T p₁ p₂ z : ℂ) : eval G T p₁ p₂ z [] = 0 := by
  simp [eval]

@[simp]
theorem eval_cons (G T p₁ p₂ z : ℂ) (k : LKey) (c : ℤ) (xs : LPoly) :
    eval G T p₁ p₂ z ((k, c) :: xs) =
      (c : ℂ) * k.eval G T p₁ p₂ z + eval G T p₁ p₂ z xs := by
  simp [eval]

theorem eval_zero (G T p₁ p₂ z : ℂ) : eval G T p₁ p₂ z zero = 0 := by
  simp [eval, zero]

theorem eval_ofSPoly (G T p₁ p₂ z : ℂ) (p : ℤ) (s : SPoly) :
    eval G T p₁ p₂ z (ofSPoly p s) = z ^ p * s.eval G T p₁ p₂ := by
  induction s with
  | nil => simp [ofSPoly, eval, SPoly.eval, evalAssoc]
  | cons x xs ih =>
    rcases x with ⟨m, c⟩
    simp only [ofSPoly, List.map_cons, eval, SPoly.eval, evalAssoc, LKey.eval] at ih ⊢
    rw [ih]; ring

theorem eval_term (G T p₁ p₂ z : ℂ) (p c : ℤ) :
    eval G T p₁ p₂ z (term p c) = (c : ℂ) * z ^ p := by
  dsimp only [term, eval]; split_ifs with h
  · simp [h, evalAssoc]
  · simp [evalAssoc, LKey.eval]

theorem eval_add (G T p₁ p₂ z : ℂ) (a b : LPoly) :
    eval G T p₁ p₂ z (add a b) = eval G T p₁ p₂ z a + eval G T p₁ p₂ z b :=
  evalAssoc_mergeAddGen LKey.eq_of_cmp_eq _ a b

theorem eval_scale (G T p₁ p₂ z : ℂ) (c : ℤ) (a : LPoly) :
    eval G T p₁ p₂ z (scale c a) = (c : ℂ) * eval G T p₁ p₂ z a := by
  dsimp only [scale]; split_ifs with h
  · simp [h, eval, evalAssoc]
  · induction a with
    | nil => simp [eval, evalAssoc]
    | cons x xs ih =>
      rcases x with ⟨k, v⟩
      simp only [List.map_cons, eval, evalAssoc] at ih ⊢
      push_cast; rw [ih]; ring

theorem eval_neg (G T p₁ p₂ z : ℂ) (a : LPoly) :
    eval G T p₁ p₂ z (neg a) = -eval G T p₁ p₂ z a := by
  simp [neg, eval_scale]

theorem eval_sub (G T p₁ p₂ z : ℂ) (a b : LPoly) :
    eval G T p₁ p₂ z (sub a b) = eval G T p₁ p₂ z a - eval G T p₁ p₂ z b := by
  simp [sub, eval_add, eval_neg, sub_eq_add_neg]

theorem eval_mulTerm (G T p₁ p₂ z : ℂ) (k : LKey) (c : ℤ) (b : LPoly)
    (hz : z ≠ 0) :
    eval G T p₁ p₂ z (mulTerm k c b) =
      (c : ℂ) * k.eval G T p₁ p₂ z * eval G T p₁ p₂ z b := by
  dsimp only [mulTerm]; split_ifs with h
  · simp [h, eval, evalAssoc]
  · induction b with
    | nil => simp [eval, evalAssoc]
    | cons x xs ih =>
      rcases x with ⟨k', c'⟩
      simp only [List.map_cons, eval, evalAssoc, LKey.eval] at ih ⊢
      rw [ih, zpow_add₀ hz, Mono4.eval_mul]; push_cast; ring

private theorem eval_foldl_mul (G T p₁ p₂ z : ℂ) (hz : z ≠ 0) (b : LPoly) :
    ∀ (a acc : LPoly),
      eval G T p₁ p₂ z (a.foldl (fun acc (k, c) ↦ add acc (mulTerm k c b)) acc) =
        eval G T p₁ p₂ z acc + eval G T p₁ p₂ z a * eval G T p₁ p₂ z b
  | [], acc => by simp [eval, evalAssoc]
  | (k, c) :: xs, acc => by
    simp only [List.foldl_cons, eval_foldl_mul G T p₁ p₂ z hz b, eval_add,
      eval_mulTerm G T p₁ p₂ z k c b hz]
    simp only [eval, evalAssoc]; ring

theorem eval_mul (G T p₁ p₂ z : ℂ) (hz : z ≠ 0) (a b : LPoly) :
    eval G T p₁ p₂ z (mul a b) = eval G T p₁ p₂ z a * eval G T p₁ p₂ z b := by
  rw [mul, eval_foldl_mul G T p₁ p₂ z hz b]
  simp [eval, evalAssoc]

theorem hasDerivAt_eval (G T p₁ p₂ : ℂ) {z : ℝ} (hz : z ≠ 0) :
    ∀ a : LPoly,
      HasDerivAt (fun t : ℝ ↦ eval G T p₁ p₂ (t : ℂ) a)
        (eval G T p₁ p₂ (z : ℂ) (deriv₂ a) / 2) z
  | [] => by simp [deriv₂, eval, evalAssoc, hasDerivAt_const]
  | (k, c) :: xs => by
    have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ k.zExp)
        ((k.zExp : ℂ) * (z : ℂ) ^ (k.zExp - 1)) z :=
      (hasDerivAt_zpow k.zExp (z : ℂ) (Or.inl hzC)).comp_ofReal
    have hterm : HasDerivAt
        (fun t : ℝ ↦ (c : ℂ) * ((t : ℂ) ^ k.zExp * k.m.eval G T p₁ p₂))
        ((c : ℂ) * (((k.zExp : ℂ) * (z : ℂ) ^ (k.zExp - 1)) * k.m.eval G T p₁ p₂)) z :=
      ((hpow.mul_const _).const_mul _).congr_deriv (by ring)
    have hcomb := hterm.add (hasDerivAt_eval G T p₁ p₂ hz xs)
    refine hcomb.congr_deriv ?_
    dsimp only [deriv₂, List.filterMap_cons]
    split_ifs with h0
    · simp [h0, eval]
    · simp only [eval, evalAssoc, LKey.eval]
      push_cast; ring

theorem contDiffOn_eval (G T p₁ p₂ : ℂ) (a : LPoly) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ eval G T p₁ p₂ (t : ℂ) a) {0}ᶜ := by
  induction a with
  | nil => simpa [eval, evalAssoc] using contDiffOn_const
  | cons x xs ih =>
    rcases x with ⟨k, c⟩
    simp only [eval, evalAssoc, LKey.eval]
    have hpow : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (t : ℂ) ^ k.zExp) {0}ᶜ := by
      have hR : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ k.zExp) {0}ᶜ := by
        cases hzExp : k.zExp with
        | ofNat n =>
          simpa [zpow_natCast] using (contDiffOn_id (𝕜 := ℝ) (E := ℝ) (s := {0}ᶜ)).pow n
        | negSucc n =>
          have hnz : ∀ t ∈ ({0}ᶜ : Set ℝ), t ^ (n + 1) ≠ 0 := fun _ ht ↦ pow_ne_zero _ ht
          have hdiv : ContDiffOn ℝ ∞ (fun t : ℝ ↦ 1 / t ^ (n + 1)) {0}ᶜ :=
            (contDiffOn_const (c := (1 : ℝ))).div
              ((contDiffOn_id (𝕜 := ℝ) (E := ℝ) (s := {0}ᶜ)).pow (n + 1)) hnz
          exact hdiv.congr fun t _ ↦ by
            simp only [zpow_negSucc, inv_eq_one_div]
      have hlift := Complex.ofRealCLM.contDiff.contDiffOn.comp hR (Set.mapsTo_univ _ _)
      refine hlift.congr fun t _ ↦ ?_
      simp [Complex.ofRealCLM_apply, Complex.ofReal_zpow]
    exact (contDiffOn_const.mul (hpow.mul contDiffOn_const)).add ih

end LPoly

/-! ### 3. Univariate Laurent Differential Operators in `D₂ = 2 ∂_z` -/

/-- Differential operator `∑ k, a_k(z) D₂^k` where `D₂ = 2 ∂_z` (`a_k : LPoly`). -/
abbrev LOp := List LPoly

namespace LOp

/-- Strip trailing empty `LPoly`s. -/
@[expose] def trim : LOp → LOp
  | [] => []
  | a :: t =>
    match trim t with
    | [] => if a.isEmpty then [] else [a]
    | t' => a :: t'

/-- Addition of differential operators. -/
@[expose] def add : LOp → LOp → LOp
  | [], b => b
  | a, [] => a
  | a :: t₁, b :: t₂ => LPoly.add a b :: add t₁ t₂

/-- Scaling of a differential operator by a Laurent polynomial on the left. -/
@[expose] def smulLP (c : LPoly) : LOp → LOp
  | [] => []
  | a :: t => LPoly.mul c a :: smulLP c t

/-- Scaling of a differential operator by an integer. -/
@[expose] def scale (c : ℤ) (op : LOp) : LOp :=
  if c = 0 then [] else op.map (LPoly.scale c)

/-- Negation of a differential operator. -/
@[expose] def neg (op : LOp) : LOp := scale (-1) op

/-- Subtraction of differential operators. -/
@[expose] def sub (op₁ op₂ : LOp) : LOp := add op₁ (neg op₂)

/-- Left multiplication by `D₂ = 2 ∂_z`: `D₂ (∑ a_k D₂^k) = ∑ (D₂ a_k) D₂^k + a_k D₂^{k+1}`. -/
@[expose] def dLeft : LOp → LOp
  | [] => []
  | a :: t => add [LPoly.deriv₂ a, a] (LPoly.zero :: dLeft t)

/-- Operator composition `A ∘ B` in the `D₂`-Weyl algebra. -/
@[expose] def mul : LOp → LOp → LOp
  | [], _ => []
  | a :: t, B => add (smulLP a B) (mul t (dLeft B))

/-- Operator power `A^k`. -/
@[expose] def pow (A : LOp) : ℕ → LOp
  | 0 => [LPoly.term 0 1]
  | k + 1 => mul A (pow A k)

/-- Doubled Slepian operator `4 𝔸_ν = (z² - G²) D₂² + 4 z D₂ + 4 z² T² + (4 ν² - 1) G² z⁻²`. -/
@[expose] def slepian4 (ν : ℕ) : LOp :=
  let c₀ : LPoly :=
    LPoly.add (LPoly.ofSPoly 2 (SPoly.mono ⟨0, 2, 0, 0⟩ 4))
      (LPoly.ofSPoly (-2) (SPoly.mono ⟨2, 0, 0, 0⟩ (4 * (ν : ℤ) ^ 2 - 1)))
  let c₁ : LPoly := LPoly.term 1 4
  let c₂ : LPoly := LPoly.add (LPoly.term 2 1) (LPoly.ofSPoly 0 (SPoly.mono ⟨2, 0, 0, 0⟩ (-1)))
  [c₀, c₁, c₂]

/-- Power `(z² - G²)^k` as an `LPoly`. -/
@[expose] def gpow : ℕ → LPoly
  | 0 => LPoly.term 0 1
  | k + 1 =>
    let gfac : LPoly :=
      LPoly.add (LPoly.term 2 1) (LPoly.ofSPoly 0 (SPoly.mono ⟨2, 0, 0, 0⟩ (-1)))
    LPoly.mul gfac (gpow k)

/-- Doubled derivative power `D₂^k` as an `LOp`. -/
@[expose] def dPow : ℕ → LOp
  | 0 => [LPoly.term 0 1]
  | k + 1 => dLeft (dPow k)

/-- The `k`-th divergence summand `D₂^k ((z² - G²)^k a_k(z)) D₂^k`. -/
@[expose] def divTermScaled (k : ℕ) (ak : LPoly) : LOp :=
  let dk := dPow k
  mul dk (mul [LPoly.mul (gpow k) ak] dk)

/-- Scaled divergence-form operator `∑_{k} D₂^k (z² - G²)^k a_k(z) D₂^k` (representing
`∑_k 4^k ∂_z^k (z² - G²)^k a_k(z) ∂_z^k`). -/
@[expose] def divOpScaled (coeffs : List LPoly) : LOp :=
  (coeffs.mapIdx fun k ak ↦ divTermScaled k ak).foldl add []

/-- Genuine analytical divergence operator `∑_{k ≤ m} ∂_z^k ((z² - G²)^k a_k(z) ∂_z^k u)`. -/
noncomputable def divOpEval (G : ℂ) (a : ℕ → ℝ → ℂ) (m : ℕ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1),
    iteratedDeriv k (fun t : ℝ ↦ ((t : ℂ) ^ 2 - G ^ 2) ^ k * a k t * iteratedDeriv k u t) z

theorem divOpEval_def (G : ℂ) (a : ℕ → ℝ → ℂ) (m : ℕ) (u : ℝ → ℂ) (z : ℝ) :
    divOpEval G a m u z = ∑ k ∈ Finset.range (m + 1),
      iteratedDeriv k (fun t : ℝ ↦ ((t : ℂ) ^ 2 - G ^ 2) ^ k * a k t * iteratedDeriv k u t) z := by
  simp [divOpEval]

/-- Evaluation of `LOp` on a function `u : ℝ → ℂ` at `z : ℝ`. -/
noncomputable def eval (G T p₁ p₂ : ℂ) : LOp → (ℝ → ℂ) → ℝ → ℂ
  | [], _, _ => 0
  | a :: t, u, z =>
    LPoly.eval G T p₁ p₂ (z : ℂ) a * u z +
      eval G T p₁ p₂ t (fun s ↦ 2 * deriv u s) z

@[simp]
theorem eval_nil (G T p₁ p₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) : eval G T p₁ p₂ [] u z = 0 := by
  simp [eval]

@[simp]
theorem eval_cons (G T p₁ p₂ : ℂ) (a : LPoly) (t : LOp) (u : ℝ → ℂ) (z : ℝ) :
    eval G T p₁ p₂ (a :: t) u z =
      LPoly.eval G T p₁ p₂ (z : ℂ) a * u z + eval G T p₁ p₂ t (fun s ↦ 2 * deriv u s) z := by
  simp [eval]

theorem length_add_le : ∀ A B : LOp, (add A B).length ≤ max A.length B.length
  | [], _ => by simp [add]
  | _ :: _, [] => by simp [add]
  | _ :: t₁, _ :: t₂ => by
    simp only [add, List.length_cons]
    have := length_add_le t₁ t₂
    omega

theorem length_smulLP (c : LPoly) : ∀ A : LOp, (smulLP c A).length = A.length
  | [] => rfl
  | _ :: t => by simp [smulLP, length_smulLP c t]

theorem length_dLeft : ∀ A : LOp, (dLeft A).length ≤ A.length + 1
  | [] => by simp [dLeft]
  | a :: t => by
    dsimp [dLeft]
    refine (length_add_le [LPoly.deriv₂ a, a] (LPoly.zero :: dLeft t)).trans ?_
    simp only [List.length_cons, List.length_nil]
    have ht := length_dLeft t
    omega

theorem length_mul_le : ∀ A B : LOp, (mul A B).length ≤ A.length + B.length
  | [], _ => by simp [mul]
  | a :: t, B => by
    dsimp [mul]
    refine (length_add_le (smulLP a B) (mul t (dLeft B))).trans ?_
    rw [length_smulLP]
    have h1 := length_mul_le t (dLeft B)
    have h2 := length_dLeft B
    have hcons : (a :: t).length = t.length + 1 := rfl
    omega

theorem length_dPow : ∀ k : ℕ, (dPow k).length ≤ k + 1
  | 0 => by simp [dPow]
  | k + 1 => (length_dLeft (dPow k)).trans (by have := length_dPow k; omega)

theorem eval_add (G T p₁ p₂ : ℂ) (A B : LOp) (u : ℝ → ℂ) (z : ℝ) :
    eval G T p₁ p₂ (add A B) u z = eval G T p₁ p₂ A u z + eval G T p₁ p₂ B u z := by
  induction A generalizing B u with
  | nil => simp [add, eval]
  | cons a t₁ ih =>
    cases B with
    | nil => simp [add, eval]
    | cons b t₂ =>
      simp only [add, eval, LPoly.eval_add, ih]
      ring

theorem eval_trim (G T p₁ p₂ : ℂ) (A : LOp) (u : ℝ → ℂ) (z : ℝ) :
    eval G T p₁ p₂ (trim A) u z = eval G T p₁ p₂ A u z := by
  induction A generalizing u with
  | nil => simp [trim, eval]
  | cons a t ih =>
    dsimp only [trim]
    cases ht : trim t with
    | nil =>
      split_ifs with he
      · have ha : a = [] := List.isEmpty_iff.mp he
        have ih0 := ih (fun s ↦ 2 * deriv u s)
        rw [ht] at ih0
        rw [eval, eval, ← ih0, eval, ha, LPoly.eval, evalAssoc, zero_mul, zero_add]
      · have ih0 := ih (fun s ↦ 2 * deriv u s)
        rw [ht] at ih0
        simp only [eval] at ih0 ⊢
        rw [← ih0]
    | cons b t' =>
      have ih0 := ih (fun s ↦ 2 * deriv u s)
      rw [ht] at ih0
      simp only [eval] at ih0 ⊢
      rw [ih0]

theorem eval_smulLP (G T p₁ p₂ : ℂ) {z : ℝ} (hz : z ≠ 0) (c : LPoly) (A : LOp)
    (u : ℝ → ℂ) :
    eval G T p₁ p₂ (smulLP c A) u z =
      LPoly.eval G T p₁ p₂ (z : ℂ) c * eval G T p₁ p₂ A u z := by
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  induction A generalizing u with
  | nil => simp [smulLP, eval]
  | cons a t ih =>
    simp only [smulLP, eval, LPoly.eval_mul _ _ _ _ _ hzC, ih]
    ring

theorem eval_scale (G T p₁ p₂ : ℂ) (c : ℤ) (A : LOp) (u : ℝ → ℂ) (z : ℝ) :
    eval G T p₁ p₂ (scale c A) u z = (c : ℂ) * eval G T p₁ p₂ A u z := by
  dsimp only [scale]; split_ifs with h
  · simp [h, eval]
  · induction A generalizing u with
    | nil => simp [eval]
    | cons a t ih =>
      simp only [List.map_cons, eval, LPoly.eval_scale, ih]
      ring

theorem eval_neg (G T p₁ p₂ : ℂ) (A : LOp) (u : ℝ → ℂ) (z : ℝ) :
    eval G T p₁ p₂ (neg A) u z = -eval G T p₁ p₂ A u z := by
  simp [neg, eval_scale]

theorem eval_sub (G T p₁ p₂ : ℂ) (A B : LOp) (u : ℝ → ℂ) (z : ℝ) :
    eval G T p₁ p₂ (sub A B) u z = eval G T p₁ p₂ A u z - eval G T p₁ p₂ B u z := by
  simp [sub, eval_add, eval_neg, sub_eq_add_neg]

theorem eval_congr_nhds (G T p₁ p₂ : ℂ) {z : ℝ} :
    ∀ (A : LOp) {u v : ℝ → ℂ}, u =ᶠ[𝓝 z] v →
      eval G T p₁ p₂ A u z = eval G T p₁ p₂ A v z
  | [], _, _, _ => rfl
  | a :: t, u, v, huv => by
    have hd : (fun s ↦ 2 * deriv u s) =ᶠ[𝓝 z] fun s ↦ 2 * deriv v s :=
      huv.deriv.mono fun _ h ↦ by dsimp only; rw [h]
    simp only [eval, huv.eq_of_nhds, eval_congr_nhds G T p₁ p₂ t hd]

theorem eval_zero_fun (G T p₁ p₂ : ℂ) (z : ℝ) :
    ∀ A : LOp, eval G T p₁ p₂ A 0 z = 0
  | [] => by simp [eval]
  | _ :: t => by
    have h0 : (fun s : ℝ ↦ 2 * deriv (0 : ℝ → ℂ) s) = 0 := by ext s; simp
    rw [eval, h0, eval_zero_fun G T p₁ p₂ z t]
    simp

theorem eval_add_fun (G T p₁ p₂ : ℂ) {z : ℝ} :
    ∀ (A : LOp) {u v : ℝ → ℂ}, ContDiffAt ℝ A.length u z → ContDiffAt ℝ A.length v z →
      eval G T p₁ p₂ A (fun s ↦ u s + v s) z =
        eval G T p₁ p₂ A u z + eval G T p₁ p₂ A v z
  | [], _, _, _, _ => by simp [eval]
  | a :: t, u, v, hu, hv => by
    have hu' : ∀ᶠ s in 𝓝 z, DifferentiableAt ℝ u s :=
      (hu.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)
    have hv' : ∀ᶠ s in 𝓝 z, DifferentiableAt ℝ v s :=
      (hv.eventually (by simp)).mono fun _ h ↦ h.differentiableAt (by simp)
    have hev : (fun s ↦ 2 * deriv (fun y ↦ u y + v y) s) =ᶠ[𝓝 z]
        fun s ↦ 2 * deriv u s + 2 * deriv v s :=
      (hu'.and hv').mono fun _ ⟨h1, h2⟩ ↦ by dsimp only; rw [deriv_fun_add h1 h2]; ring
    have hlt : ((t.length : ℕ∞ω) + 1) ≤ ((t.length + 1 : ℕ) : ℕ∞ω) := by norm_cast
    have hu1 : ContDiffAt ℝ t.length (fun s ↦ 2 * deriv u s) z :=
      contDiffAt_const.mul (hu.derivWithin hlt)
    have hv1 : ContDiffAt ℝ t.length (fun s ↦ 2 * deriv v s) z :=
      contDiffAt_const.mul (hv.derivWithin hlt)
    simp only [eval, eval_congr_nhds G T p₁ p₂ t hev, eval_add_fun G T p₁ p₂ t hu1 hv1]
    ring

theorem eval_const_mul_fun (G T p₁ p₂ : ℂ) (c : ℂ) {z : ℝ} :
    ∀ (A : LOp) (u : ℝ → ℂ),
      eval G T p₁ p₂ A (fun s ↦ c * u s) z = c * eval G T p₁ p₂ A u z
  | [], _ => by simp [eval]
  | a :: t, u => by
    have hder : (fun s ↦ 2 * deriv (fun y ↦ c * u y) s) =
        fun s ↦ c * (2 * deriv u s) := funext fun s ↦ by
      rw [deriv_const_mul_field]; ring
    simp only [eval, hder, eval_const_mul_fun G T p₁ p₂ c t]
    ring

theorem contDiffAt_eval (G T p₁ p₂ : ℂ) {z : ℝ} (hz : z ≠ 0) :
    ∀ (A : LOp) (n : ℕ) {u : ℝ → ℂ}, ContDiffAt ℝ (n + (A.length - 1)) u z →
      ContDiffAt ℝ n (eval G T p₁ p₂ A u) z
  | [], _, _, _ => by simpa [eval] using contDiffAt_const
  | a :: t, n, u, hu => by
    have ha : ContDiffAt ℝ n (fun s : ℝ ↦ LPoly.eval G T p₁ p₂ (s : ℂ) a) z :=
      ((LPoly.contDiffOn_eval G T p₁ p₂ a).contDiffAt (isOpen_ne.mem_nhds hz)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    cases t with
    | nil =>
      have hu_n : ContDiffAt ℝ n u z := hu.of_le (by simp)
      simpa [eval] using ha.mul hu_n
    | cons b ts =>
      have hle₁ : (n : ℕ∞ω) ≤ ((n + (b :: ts).length : ℕ) : ℕ∞ω) := by
        exact_mod_cast (by omega : n ≤ n + (b :: ts).length)
      have hle₂ : (((n + ((b :: ts).length - 1) : ℕ) : ℕ∞ω) + 1) ≤
          ((n + (b :: ts).length : ℕ) : ℕ∞ω) := by
        norm_cast
      have hu_n : ContDiffAt ℝ n u z := hu.of_le hle₁
      have hu_d : ContDiffAt ℝ (n + ((b :: ts).length - 1)) (fun s ↦ 2 * deriv u s) z :=
        contDiffAt_const.mul (hu.derivWithin hle₂)
      exact (ha.mul hu_n).add (contDiffAt_eval G T p₁ p₂ hz (b :: ts) n hu_d)

theorem eval_dLeft (G T p₁ p₂ : ℂ) {z : ℝ} (hz : z ≠ 0) :
    ∀ (A : LOp) {u : ℝ → ℂ}, ContDiffAt ℝ A.length u z →
      eval G T p₁ p₂ (dLeft A) u z = 2 * deriv (eval G T p₁ p₂ A u) z
  | [], u, _ => by simp [dLeft, eval]
  | a :: t, u, hu => by
    have ha : HasDerivAt (fun s : ℝ ↦ LPoly.eval G T p₁ p₂ (s : ℂ) a)
        (LPoly.eval G T p₁ p₂ (z : ℂ) (LPoly.deriv₂ a) / 2) z :=
      LPoly.hasDerivAt_eval G T p₁ p₂ hz a
    have h1 : (1 : ℕ∞ω) ≤ ((t.length + 1 : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : 1 ≤ t.length + 1)
    have hu1 : ContDiffAt ℝ 1 u z := hu.of_le h1
    have hud : HasDerivAt u (deriv u z) z := (hu1.differentiableAt (by simp)).hasDerivAt
    have hprod := ha.fun_mul hud
    have hcd : ((t.length : ℕ∞ω) + 1) ≤ ((t.length + 1 : ℕ) : ℕ∞ω) := by norm_cast
    have ht_cd : ContDiffAt ℝ t.length (fun s ↦ 2 * deriv u s) z :=
      contDiffAt_const.mul (hu.derivWithin hcd)
    have htail_cd : ContDiffAt ℝ 1 (eval G T p₁ p₂ t (fun s ↦ 2 * deriv u s)) z := by
      cases t with
      | nil => simpa [eval] using contDiffAt_const
      | cons b ts =>
        refine contDiffAt_eval G T p₁ p₂ hz (b :: ts) 1 ?_
        simpa [List.length_cons] using ht_cd
    have hsum := hprod.fun_add (htail_cd.differentiableAt (by simp)).hasDerivAt
    have hsum_fn : (fun s : ℝ ↦ LPoly.eval G T p₁ p₂ (s : ℂ) a * u s +
        eval G T p₁ p₂ t (fun y : ℝ ↦ 2 * deriv u y) s) = eval G T p₁ p₂ (a :: t) u := by
      ext s; rfl
    rw [← hsum_fn, hsum.deriv, dLeft, eval_add]
    simp only [eval, LPoly.eval_zero, zero_mul, zero_add]
    rw [eval_dLeft G T p₁ p₂ hz t ht_cd]; ring

theorem eval_mul (G T p₁ p₂ : ℂ) {z : ℝ} (hz : z ≠ 0) :
    ∀ (A B : LOp) {u : ℝ → ℂ}, ContDiffAt ℝ (A.length + B.length) u z →
      eval G T p₁ p₂ (mul A B) u z = eval G T p₁ p₂ A (eval G T p₁ p₂ B u) z
  | [], B, _, _ => by simp [mul, eval]
  | a :: t, B, u, hu => by
    have hleB : (B.length : ℕ∞ω) ≤ ((t.length + 1 + B.length : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : B.length ≤ t.length + 1 + B.length)
    have hBcd : ContDiffAt ℝ B.length u z := hu.of_le hleB
    have hdlen : (dLeft B).length ≤ B.length + 1 := length_dLeft B
    have hlet : ((t.length + (dLeft B).length : ℕ) : ℕ∞ω) ≤
        ((t.length + 1 + B.length : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : t.length + (dLeft B).length ≤ t.length + 1 + B.length)
    have htcd : ContDiffAt ℝ (t.length + (dLeft B).length) u z := hu.of_le hlet
    rw [mul, eval_add, eval_smulLP G T p₁ p₂ hz, eval_mul G T p₁ p₂ hz t (dLeft B) htcd]
    have hev : (fun s ↦ 2 * deriv (eval G T p₁ p₂ B u) s) =ᶠ[𝓝 z]
        eval G T p₁ p₂ (dLeft B) u := by
      have hz_ev : ∀ᶠ s in 𝓝 z, s ≠ 0 := isOpen_ne.mem_nhds hz
      have hu_ev : ∀ᶠ s in 𝓝 z, ContDiffAt ℝ B.length u s :=
        hBcd.eventually (fun h ↦ ENat.natCast_ne_top _ (WithTop.coe_injective h))
      filter_upwards [hz_ev, hu_ev] with s hs hsu
      exact (eval_dLeft G T p₁ p₂ hs B hsu).symm
    rw [eval, eval_congr_nhds G T p₁ p₂ t hev]

theorem length_pow_le (A : LOp) : ∀ k : ℕ, (pow A k).length ≤ k * A.length + 1
  | 0 => by simp [pow]
  | k + 1 => by
    have ih := length_pow_le A k
    have hmul : (k + 1) * A.length = A.length + k * A.length := by ring
    exact (length_mul_le A (pow A k)).trans (by omega)

theorem eval_pow (G T p₁ p₂ : ℂ) {z : ℝ} (hz : z ≠ 0) (A : LOp) :
    ∀ (k : ℕ) {u : ℝ → ℂ}, ContDiffAt ℝ (k * A.length + 1) u z →
      eval G T p₁ p₂ (pow A k) u z = (fun v s ↦ eval G T p₁ p₂ A v s)^[k] u z
  | 0, u, _ => by simp [pow, eval, LPoly.eval_term]
  | k + 1, u, hu => by
    have hpow_len : (pow A k).length ≤ k * A.length + 1 := length_pow_le A k
    have hmul : (k + 1) * A.length = A.length + k * A.length := by ring
    have hle1 : ((A.length + (pow A k).length : ℕ) : ℕ∞ω) ≤
        (((k + 1) * A.length + 1 : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : A.length + (pow A k).length ≤ (k + 1) * A.length + 1)
    have hle2 : ((k * A.length + 1 : ℕ) : ℕ∞ω) ≤
        (((k + 1) * A.length + 1 : ℕ) : ℕ∞ω) := by
      exact_mod_cast (by omega : k * A.length + 1 ≤ (k + 1) * A.length + 1)
    have hcd1 : ContDiffAt ℝ (A.length + (pow A k).length) u z := hu.of_le hle1
    have hcd2 : ContDiffAt ℝ (k * A.length + 1) u z := hu.of_le hle2
    rw [pow, eval_mul G T p₁ p₂ hz A (pow A k) hcd1]
    have hz_ev : ∀ᶠ s in 𝓝 z, s ≠ 0 := isOpen_ne.mem_nhds hz
    have hcd_ev : ∀ᶠ s in 𝓝 z, ContDiffAt ℝ (k * A.length + 1) u s :=
      hcd2.eventually (fun h ↦ ENat.natCast_ne_top _ (WithTop.coe_injective h))
    have hev : eval G T p₁ p₂ (pow A k) u =ᶠ[𝓝 z]
        (fun v s ↦ eval G T p₁ p₂ A v s)^[k] u :=
      (hz_ev.and hcd_ev).mono fun s ⟨hs, hsu⟩ ↦ eval_pow G T p₁ p₂ hs A k hsu
    rw [eval_congr_nhds G T p₁ p₂ A hev, Function.iterate_succ_apply']

theorem eval_gpow (G T p₁ p₂ : ℂ) {z : ℝ} (hz : z ≠ 0) :
    ∀ k : ℕ, LPoly.eval G T p₁ p₂ (z : ℂ) (gpow k) = ((z : ℂ) ^ 2 - G ^ 2) ^ k
  | 0 => by simp [gpow, LPoly.eval_term]
  | k + 1 => by
    have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    dsimp only [gpow]
    rw [LPoly.eval_mul _ _ _ _ _ hzC, LPoly.eval_add, LPoly.eval_term, LPoly.eval_ofSPoly,
      SPoly.eval_mono, eval_gpow G T p₁ p₂ hz k]
    simp only [Mono4.eval, pow_zero, mul_one, zpow_zero,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    rw [pow_succ']
    ring

theorem eval_dPow (G T p₁ p₂ : ℂ) {z : ℝ} (hz : z ≠ 0) :
    ∀ (k : ℕ) {u : ℝ → ℂ}, ContDiffAt ℝ k u z →
      eval G T p₁ p₂ (dPow k) u z = (2 : ℂ) ^ k * iteratedDeriv k u z
  | 0, u, _ => by simp [dPow, eval, LPoly.eval_term]
  | k + 1, u, hu => by
    have hle : ((dPow k).length : ℕ∞ω) ≤ ((k + 1 : ℕ) : ℕ∞ω) := by
      exact_mod_cast length_dPow k
    have hcd : ContDiffAt ℝ (dPow k).length u z := hu.of_le hle
    rw [dPow, eval_dLeft G T p₁ p₂ hz (dPow k) hcd]
    have hz_ev : ∀ᶠ s in 𝓝 z, s ≠ 0 := isOpen_ne.mem_nhds hz
    have huk : ContDiffAt ℝ k u z := hu.of_le (by exact_mod_cast (by omega : k ≤ k + 1))
    have hu_ev : ∀ᶠ s in 𝓝 z, ContDiffAt ℝ k u s :=
      huk.eventually (fun h ↦ ENat.natCast_ne_top _ (WithTop.coe_injective h))
    have hev : eval G T p₁ p₂ (dPow k) u =ᶠ[𝓝 z]
        fun s ↦ (2 : ℂ) ^ k * iteratedDeriv k u s :=
      (hz_ev.and hu_ev).mono fun s ⟨hs, hsu⟩ ↦ eval_dPow G T p₁ p₂ hs k hsu
    rw [hev.deriv_eq, deriv_const_mul_field, ← iteratedDeriv_succ, pow_succ']; ring

theorem eval_divTermScaled (G T p₁ p₂ : ℂ) {z : ℝ} (hz : z ≠ 0) (k : ℕ) (ak : LPoly)
    {u : ℝ → ℂ} (hu : ContDiffAt ℝ (2 * k + 2) u z) :
    eval G T p₁ p₂ (divTermScaled k ak) u z =
      (4 : ℂ) ^ k * iteratedDeriv k (fun t : ℝ ↦ ((t : ℂ) ^ 2 - G ^ 2) ^ k *
        LPoly.eval G T p₁ p₂ (t : ℂ) ak * iteratedDeriv k u t) z := by
  let p := LPoly.mul (gpow k) ak
  have hsm : mul [p] (dPow k) = smulLP p (dPow k) := by
    dsimp [mul]
    have : ∀ X : LOp, add X [] = X := fun X ↦ by cases X <;> rfl
    exact this _
  have hmid_len : (mul [p] (dPow k)).length ≤ k + 1 := by
    rw [hsm, length_smulLP]
    exact length_dPow k
  have hlen : (dPow k).length + (mul [p] (dPow k)).length ≤ 2 * k + 2 := by
    have := length_dPow k; omega
  have hcd_mul : ContDiffAt ℝ ((dPow k).length + (mul [p] (dPow k)).length) u z :=
    hu.of_le (by exact_mod_cast hlen)
  have hle_k : ((k + ((mul [p] (dPow k)).length - 1) : ℕ) : ℕ∞ω) ≤
      ((2 * k + 2 : ℕ) : ℕ∞ω) := by
    exact_mod_cast (by omega : k + ((mul [p] (dPow k)).length - 1) ≤ 2 * k + 2)
  have hcd_k : ContDiffAt ℝ (k + ((mul [p] (dPow k)).length - 1)) u z :=
    hu.of_le hle_k
  dsimp only [divTermScaled]
  rw [eval_mul G T p₁ p₂ hz (dPow k) (mul [p] (dPow k)) hcd_mul]
  rw [eval_dPow G T p₁ p₂ hz k (contDiffAt_eval G T p₁ p₂ hz (mul [p] (dPow k)) k hcd_k)]
  have hz_ev : ∀ᶠ t in 𝓝 z, t ≠ 0 := isOpen_ne.mem_nhds hz
  have huk : ContDiffAt ℝ k u z := hu.of_le (by exact_mod_cast (by omega : k ≤ 2 * k + 2))
  have hu_ev : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ k u t :=
    huk.eventually (fun h ↦ ENat.natCast_ne_top _ (WithTop.coe_injective h))
  have hev : eval G T p₁ p₂ (mul [p] (dPow k)) u =ᶠ[𝓝 z] fun t : ℝ ↦
      (2 : ℂ) ^ k * (((t : ℂ) ^ 2 - G ^ 2) ^ k * LPoly.eval G T p₁ p₂ (t : ℂ) ak *
        iteratedDeriv k u t) := by
    filter_upwards [hz_ev, hu_ev] with t ht htu
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [hsm, eval_smulLP G T p₁ p₂ ht, eval_dPow G T p₁ p₂ ht k htu]
    dsimp only [p]
    rw [LPoly.eval_mul _ _ _ _ _ htC, eval_gpow G T p₁ p₂ ht k]
    ring
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field]
  have hpow4 : (2 : ℂ) ^ k * (2 : ℂ) ^ k = (4 : ℂ) ^ k := by
    rw [← mul_pow]; norm_num
  linear_combination (iteratedDeriv k (fun t : ℝ ↦
    ((t : ℂ) ^ 2 - G ^ 2) ^ k * LPoly.eval G T p₁ p₂ (t : ℂ) ak *
      iteratedDeriv k u t) z) * hpow4

private theorem eval_foldl_add (G T p₁ p₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ∀ (l : List LOp) (acc : LOp),
      eval G T p₁ p₂ (l.foldl add acc) u z =
        eval G T p₁ p₂ acc u z + (l.map fun A ↦ eval G T p₁ p₂ A u z).sum
  | [], acc => by simp
  | A :: ls, acc => by
    simp only [List.foldl_cons, eval_foldl_add G T p₁ p₂ u z ls, eval_add,
      List.map_cons, List.sum_cons]
    ring

private theorem eval_mapIdx_divTermScaled (G T p₁ p₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ∀ (offset : ℕ) (cs : List LPoly),
      ((cs.mapIdx fun k ak ↦ divTermScaled (offset + k) ak).map fun A ↦
        eval G T p₁ p₂ A u z).sum =
      ∑ k ∈ Finset.range cs.length,
        eval G T p₁ p₂ (divTermScaled (offset + k) (cs.getD k LPoly.zero)) u z
  | _, [] => by simp
  | offset, c :: cs => by
    simp only [List.mapIdx_cons, Nat.add_zero, List.map_cons, List.sum_cons,
      List.length_cons, Finset.sum_range_succ']
    have hih := eval_mapIdx_divTermScaled G T p₁ p₂ u z (offset + 1) cs
    have hmap : List.mapIdx (fun k ak ↦ divTermScaled (offset + (k + 1)) ak) cs =
        List.mapIdx (fun k ak ↦ divTermScaled (offset + 1 + k) ak) cs := by
      congr 1; ext k ak; rw [show offset + (k + 1) = offset + 1 + k by omega]
    rw [hmap, hih, add_comm]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show offset + 1 + k = offset + (k + 1) by omega]

theorem eval_divOpScaled (G T p₁ p₂ : ℂ) {z : ℝ} (hz : z ≠ 0) (m : ℕ)
    (coeffs : List LPoly) (hlen : coeffs.length = m + 1) (a : ℕ → ℝ → ℂ) (C : ℂ)
    (ha : ∀ k ≤ m, ∀ t : ℝ, t ≠ 0 →
      LPoly.eval G T p₁ p₂ (t : ℂ) (coeffs.getD k LPoly.zero) =
        C * (4 : ℂ) ^ (m - k) * a k t)
    {u : ℝ → ℂ} (hu : ContDiffAt ℝ (2 * m + 2) u z) :
    eval G T p₁ p₂ (divOpScaled coeffs) u z =
      C * (4 : ℂ) ^ m * divOpEval G a m u z := by
  dsimp only [divOpScaled]
  rw [eval_foldl_add G T p₁ p₂ u z _ [], eval, zero_add]
  have hsum := eval_mapIdx_divTermScaled G T p₁ p₂ u z 0 coeffs
  simp only [Nat.zero_add] at hsum
  rw [hsum, hlen, divOpEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcd_k : ContDiffAt ℝ (2 * k + 2) u z :=
    hu.of_le (by exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * m + 2))
  rw [eval_divTermScaled G T p₁ p₂ hz k _ hcd_k]
  have hz_ev : ∀ᶠ t in 𝓝 z, t ≠ 0 := isOpen_ne.mem_nhds hz
  have hev : (fun t : ℝ ↦ ((t : ℂ) ^ 2 - G ^ 2) ^ k *
      LPoly.eval G T p₁ p₂ (t : ℂ) (coeffs.getD k LPoly.zero) * iteratedDeriv k u t) =ᶠ[𝓝 z]
      fun t : ℝ ↦ (C * (4 : ℂ) ^ (m - k)) * (((t : ℂ) ^ 2 - G ^ 2) ^ k * a k t *
        iteratedDeriv k u t) := by
    filter_upwards [hz_ev] with t ht
    rw [ha k hkm t ht]
    ring
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field]
  have hpow4 : (4 : ℂ) ^ k * (C * (4 : ℂ) ^ (m - k)) = C * (4 : ℂ) ^ m := by
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hkm]
  rw [← mul_assoc, hpow4]

end LOp

/-! ### 4. Abstract Univariate Bessel Module `M_n(z)` -/

/-- Module element `(c₀, c₁)` representing `c₀(z) f₀(z) + c₁(z) f₁(z)`. -/
abbrev BesselMod := LPoly × LPoly

namespace BesselMod

/-- Zero module element. -/
@[expose] def zero : BesselMod := (LPoly.zero, LPoly.zero)

/-- Addition in `BesselMod`. -/
@[expose] def add (v w : BesselMod) : BesselMod := (LPoly.add v.1 w.1, LPoly.add v.2 w.2)

/-- Scaling by a Laurent polynomial. -/
@[expose] def smulLP (c : LPoly) (v : BesselMod) : BesselMod := (LPoly.mul c v.1, LPoly.mul c v.2)

/-- Doubled derivative step `D₂ = 2 ∂_z` in `M_n(z)`, using
`2 f₀'(z) = (2n + 1)/z f₀(z) - 2 T f₁(z)` and `2 f₁'(z) = -(2n + 1)/z f₁(z) + 2 T f₀(z)`. -/
@[expose] def step (n : ℕ) (v : BesselMod) : BesselMod :=
  let c : ℤ := 2 * (n : ℤ) + 1
  let zInvC := LPoly.term (-1) c
  let zInvNegC := LPoly.term (-1) (-c)
  let twoT : LPoly := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ 2)
  let negTwoT : LPoly := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ (-2))
  (LPoly.add (LPoly.add (LPoly.deriv₂ v.1) (LPoly.mul zInvC v.1)) (LPoly.mul twoT v.2),
   LPoly.add (LPoly.add (LPoly.deriv₂ v.2) (LPoly.mul zInvNegC v.2)) (LPoly.mul negTwoT v.1))

/-- Apply a differential operator `op : LOp` to `v : BesselMod`. -/
@[expose] def applyOp (n : ℕ) (op : LOp) (v : BesselMod) : BesselMod :=
  match op with
  | [] => zero
  | a :: t => add (smulLP a v) (applyOp n t (step n v))

/-- Evaluation of `v : BesselMod` on a basis pair `(f₀, f₁)`. -/
noncomputable def eval (G T p₁ p₂ : ℂ) (f₀ f₁ : ℝ → ℂ) (v : BesselMod) (z : ℝ) : ℂ :=
  LPoly.eval G T p₁ p₂ (z : ℂ) v.1 * f₀ z + LPoly.eval G T p₁ p₂ (z : ℂ) v.2 * f₁ z

@[simp]
theorem eval_apply (G T p₁ p₂ : ℂ) (f₀ f₁ : ℝ → ℂ) (v : BesselMod) (z : ℝ) :
    eval G T p₁ p₂ f₀ f₁ v z =
      LPoly.eval G T p₁ p₂ (z : ℂ) v.1 * f₀ z + LPoly.eval G T p₁ p₂ (z : ℂ) v.2 * f₁ z := by
  simp [eval]

theorem eval_add (G T p₁ p₂ : ℂ) (f₀ f₁ : ℝ → ℂ) (v w : BesselMod) (z : ℝ) :
    eval G T p₁ p₂ f₀ f₁ (add v w) z =
      eval G T p₁ p₂ f₀ f₁ v z + eval G T p₁ p₂ f₀ f₁ w z := by
  simp only [eval, add, LPoly.eval_add]; ring

theorem eval_smulLP (G T p₁ p₂ : ℂ) {z : ℝ} (hz : z ≠ 0) (f₀ f₁ : ℝ → ℂ)
    (c : LPoly) (v : BesselMod) :
    eval G T p₁ p₂ f₀ f₁ (smulLP c v) z =
      LPoly.eval G T p₁ p₂ (z : ℂ) c * eval G T p₁ p₂ f₀ f₁ v z := by
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  simp only [eval, smulLP, LPoly.eval_mul _ _ _ _ _ hzC]; ring

theorem hasDerivAt_eval (G T p₁ p₂ : ℂ) (n : ℕ) {f₀ f₁ : ℝ → ℂ}
    (hf₀ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₀ (((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₀ z - T * f₁ z) z)
    (hf₁ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₁ (-((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₁ z + T * f₀ z) z)
    (v : BesselMod) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (eval G T p₁ p₂ f₀ f₁ v)
      (eval G T p₁ p₂ f₀ f₁ (step n v) z / 2) z := by
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hd1 := (LPoly.hasDerivAt_eval G T p₁ p₂ hz v.1).mul (hf₀ z hz)
  have hd2 := (LPoly.hasDerivAt_eval G T p₁ p₂ hz v.2).mul (hf₁ z hz)
  refine (hd1.add hd2).congr_deriv ?_
  dsimp only [eval, step]
  rw [LPoly.eval_add, LPoly.eval_add, LPoly.eval_add, LPoly.eval_add,
    LPoly.eval_mul _ _ _ _ _ hzC, LPoly.eval_mul _ _ _ _ _ hzC,
    LPoly.eval_mul _ _ _ _ _ hzC, LPoly.eval_mul _ _ _ _ _ hzC,
    LPoly.eval_term, LPoly.eval_term, LPoly.eval_ofSPoly, LPoly.eval_ofSPoly,
    SPoly.eval_mono, SPoly.eval_mono]
  simp only [Mono4.eval, pow_zero, pow_one, mul_one, one_mul, zpow_neg_one]
  push_cast; field_simp [hzC]; ring

theorem eval_applyOp (G T p₁ p₂ : ℂ) (n : ℕ) {f₀ f₁ : ℝ → ℂ}
    (hf₀ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₀ (((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₀ z - T * f₁ z) z)
    (hf₁ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₁ (-((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₁ z + T * f₀ z) z)
    (op : LOp) :
    ∀ (v : BesselMod) {z : ℝ}, z ≠ 0 →
      eval G T p₁ p₂ f₀ f₁ (applyOp n op v) z =
        LOp.eval G T p₁ p₂ op (eval G T p₁ p₂ f₀ f₁ v) z := by
  induction op with
  | nil => intro v z _; simp [applyOp, eval, LOp.eval, zero, LPoly.eval_zero]
  | cons a t ih =>
    intro v z hz
    have hstep : (fun s ↦ 2 * deriv (eval G T p₁ p₂ f₀ f₁ v) s) =ᶠ[𝓝 z]
        eval G T p₁ p₂ f₀ f₁ (step n v) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with s hs
      rw [(hasDerivAt_eval G T p₁ p₂ n hf₀ hf₁ v hs).deriv]; ring
    rw [applyOp, eval_add, eval_smulLP G T p₁ p₂ hz, ih (step n v) hz,
      LOp.eval, LOp.eval_congr_nhds G T p₁ p₂ t hstep]

end BesselMod

end Papers.arxiv_2107_00688

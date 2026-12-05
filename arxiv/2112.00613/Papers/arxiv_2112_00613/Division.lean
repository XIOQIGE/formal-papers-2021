module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Polynomial in Non-Commutative
   Algebra", arXiv:2112.00613 (v1), https://arxiv.org/abs/2112.00613. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00613.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Division with Remainder and Worked Quaternionic Examples

Formalization of tensor divisibility, the standard division algorithm for tensor polynomials over
associative algebras, and worked quaternionic division and factorization examples from Sections
8–10 of Aleks Kleyn, *Polynomial in Non-Commutative Algebra* (`arXiv:2112.00613v1`), proved
entirely under standard Lean axioms.

## Main declarations

- `IsLeftDivisor`, `IsRightDivisor`, `IsTensorDivisor`, `IsTensorDivWithRem`, and the bridges
  `IsLeftDivisor.isTensorDivisor`, `IsRightDivisor.isTensorDivisor`.
- `QuotientTerm`, `quotTermToTwoTensor`, `quotTermEval`, and `quotTermEval_homog_x`.
- `shrinkLast`, `tensorEvalHomog_div_linear`, `tensorPoly_div_linear`,
  `tensorPoly_div_linear_rem_eq_eval`, `tensorPoly_div_linear_rem_eq_zero_iff`,
  `tensorPoly_isTensorDivisor_of_eval_eq_zero`, `tensorLinear_nonsingular_factor`, and
  `monomial_regroup_example`.
- Worked quaternionic examples over `ℍ[ℝ]`:
  - `ex91_*` (`r(x) = (x - j)(x - i)` divided by `x - i`),
  - `ex92_*` (`r(x) = (x - i)(x - j)` divided by `x - i`),
  - `ex93_*` (`r(x) = x^2 - ix - jx - k` divided by `x - i`, its `4 × 4` quotient matrix
    `ex93QuotMatrix`, and the necessary determinant-zero condition for roots `x ≠ i`),
  - `ex94_*` (`r(x) = x^2 - ix - jx - k` divided by `x - j`, remainder `-2k`),
  - `ex101_*` (`r(x) = (x - j)(x - k)(x - j - k)` divided by `x - k`),
  - `ex102_*` and `ex103_*` (root `q(j) = 0` of the tensor quotient, division of
    `i - jx - xk + x^2` by `x - j`, and the repaired bilinear factorization via
    `tensorEvalMulti`),
  - `ex105_*` (`ix - xi - 1` divides `(x - j)(ix - xi - 1)(x - k)` and singularity of
    `i ⊗ 1 - 1 ⊗ i`).

## Source correspondence

- `Text.Monomial.English.tex` (`\section{Division with Remainder}`, `\section{Examples of
  Division of Polynomials}`, `\section{More Questions}`), `Stmt.2021.11.26.English.tex`,
  `Stmt.2021.11.26.Eq.tex`, and `Stmt.Module.English.tex` (`\DefRemark{monomial of power k}`),
  `arXiv:2112.00613v1`.

## Formalization notes

- In `Stmt.2021.11.26.Eq.tex` (`q1+q2 5 x,2` and `r= 8`), the term `-(x - j) ⊗ j` is merged into
  the first tensor factor instead of remaining `-(1 ⊗ 1 ⊗ j)` in slot 3. We prove the repaired
  bilinear factorization `ex103_bilinear_factorization` and verify the discrepancy at `x = 0` in
  `ex103_source_formula_counterexample`.
- In `Stmt.2021.11.26.English.tex` (`remark: r=x2-ix-jx-k 1`), the prose prints "not singular"
  where "singular" (determinant zero) is meant, matching the preceding non-trivial kernel condition.
- In `Stmt.2021.11.26.Eq.tex`, the equation bodies `s0=s-.p. 1` and `s0=s-.p. 2` are swapped
  between the first two examples; each example here proves the matching remainder calculation.
- In `Stmt.Module.Eq.tex` (`ax^2bxcx^3d`), the first regrouping omits the trailing factor `d`;
  `monomial_regroup_example` proves all six valid associative regroupings.
-/

public section

open scoped TensorProduct DirectSum Quaternion

namespace Papers.arxiv_2112_00613

/-! ### Divisibility in Associative Algebras -/

section Divisibility

/-- An element `a` is a left divisor of `b` if there exists `c` with `a * c = b`. -/
def IsLeftDivisor {A : Type*} [Mul A] (a b : A) : Prop :=
  ∃ c : A, a * c = b

@[simp]
theorem isLeftDivisor_iff {A : Type*} [Mul A] (a b : A) :
    IsLeftDivisor a b ↔ ∃ c : A, a * c = b := Iff.rfl

/-- An element `a` is a right divisor of `b` if there exists `c` with `c * a = b`. -/
def IsRightDivisor {A : Type*} [Mul A] (a b : A) : Prop :=
  ∃ c : A, c * a = b

@[simp]
theorem isRightDivisor_iff {A : Type*} [Mul A] (a b : A) :
    IsRightDivisor a b ↔ ∃ c : A, c * a = b := Iff.rfl

/-- An element `a` of an `R`-algebra `A` is a tensor divisor of `b` if there exists a two-sided
quotient `c ∈ A ⊗[R] Aᵐᵒᵖ` such that `c ∘ a = b`. -/
def IsTensorDivisor (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A] (a b : A) :
    Prop :=
  ∃ c : A ⊗[R] Aᵐᵒᵖ, AlgHom.mulLeftRight R A c a = b

@[simp]
theorem isTensorDivisor_iff (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (a b : A) :
    IsTensorDivisor R a b ↔ ∃ c : A ⊗[R] Aᵐᵒᵖ, AlgHom.mulLeftRight R A c a = b := Iff.rfl

/-- Division with remainder in an `R`-algebra `A`: `a` divides `b` with quotient `c ∈ A ⊗[R] Aᵐᵒᵖ`
and remainder `f ∈ A` when `c ∘ a + f = b`. -/
def IsTensorDivWithRem (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (a b : A) (c : A ⊗[R] Aᵐᵒᵖ) (f : A) : Prop :=
  AlgHom.mulLeftRight R A c a + f = b

@[simp]
theorem isTensorDivWithRem_iff (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (a b : A) (c : A ⊗[R] Aᵐᵒᵖ) (f : A) :
    IsTensorDivWithRem R a b c f ↔ AlgHom.mulLeftRight R A c a + f = b := Iff.rfl

/-- Every left divisor is a tensor divisor via `1 ⊗ₜ op c`. -/
theorem IsLeftDivisor.isTensorDivisor (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {a b : A} (h : IsLeftDivisor a b) : IsTensorDivisor R a b := by
  rcases h with ⟨c, rfl⟩
  exact ⟨1 ⊗ₜ[R] MulOpposite.op c, by simp⟩

/-- Every right divisor is a tensor divisor via `c ⊗ₜ 1`. -/
theorem IsRightDivisor.isTensorDivisor (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {a b : A} (h : IsRightDivisor a b) : IsTensorDivisor R a b := by
  rcases h with ⟨c, rfl⟩
  exact ⟨c ⊗ₜ[R] 1, by simp⟩

/-- Tensor divisibility is equivalent to division with remainder zero. -/
theorem isTensorDivisor_iff_exists_isTensorDivWithRem_zero (R : Type*) {A : Type*}
    [CommRing R] [Ring A] [Algebra R A] (a b : A) :
    IsTensorDivisor R a b ↔ ∃ c : A ⊗[R] Aᵐᵒᵖ, IsTensorDivWithRem R a b c 0 := by
  simp

end Divisibility

/-! ### Quotient Terms and Evaluation -/

section QuotientTerms

variable (R : Type*) (A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- A degree-`i` polynomial quotient term in `(⨂[R]^(i + 1) A) ⊗[R] A`. -/
abbrev QuotientTerm (i : ℕ) : Type _ :=
  (⨂[R]^(i + 1) A) ⊗[R] A

private noncomputable def quotTermToTwoTensorLin (i : ℕ) (x : A) :
    QuotientTerm R A i →ₗ[R] (A ⊗[R] Aᵐᵒᵖ) :=
  TensorProduct.lift
    { toFun := fun u ↦
        { toFun := fun v ↦ tensorEvalHomog R A i u x ⊗ₜ[R] MulOpposite.op v
          map_add' := fun _ _ ↦ by simp [MulOpposite.op_add, TensorProduct.tmul_add]
          map_smul' := fun _ _ ↦ by simp [MulOpposite.op_smul, TensorProduct.tmul_smul] }
      map_add' := fun _ _ ↦ by ext v; simp [TensorProduct.add_tmul]
      map_smul' := fun _ _ ↦ by ext v; simp [TensorProduct.smul_tmul'] }

/-- Evaluate a degree-`i` quotient term `q ∈ (⨂[R]^(i + 1) A) ⊗[R] A` at `x ∈ A` to obtain a
two-sided tensor `q(x) ∈ A ⊗[R] Aᵐᵒᵖ`, mapping `u ⊗ₜ v` to `(u ∘ x^i) ⊗ₜ op v`. -/
noncomputable def quotTermToTwoTensor (i : ℕ) (q : QuotientTerm R A i) (x : A) :
    A ⊗[R] Aᵐᵒᵖ :=
  quotTermToTwoTensorLin R A i x q

@[simp]
theorem quotTermToTwoTensor_tmul (i : ℕ) (u : ⨂[R]^(i + 1) A) (v x : A) :
    quotTermToTwoTensor R A i (u ⊗ₜ[R] v) x =
      tensorEvalHomog R A i u x ⊗ₜ[R] MulOpposite.op v := by
  simp [quotTermToTwoTensor, quotTermToTwoTensorLin]

@[simp]
theorem quotTermToTwoTensor_add (i : ℕ) (q₁ q₂ : QuotientTerm R A i) (x : A) :
    quotTermToTwoTensor R A i (q₁ + q₂) x =
      quotTermToTwoTensor R A i q₁ x + quotTermToTwoTensor R A i q₂ x := by
  simp [quotTermToTwoTensor]

@[simp]
theorem quotTermToTwoTensor_zero (i : ℕ) (x : A) :
    quotTermToTwoTensor R A i 0 x = 0 := by simp [quotTermToTwoTensor]

@[simp]
theorem quotTermToTwoTensor_smul (i : ℕ) (r : R) (q : QuotientTerm R A i) (x : A) :
    quotTermToTwoTensor R A i (r • q) x = r • quotTermToTwoTensor R A i q x := by
  simp [quotTermToTwoTensor]

/-- Action `q(x) ∘ y` of a degree-`i` quotient term `q` evaluated at `x` on a divisor value `y`. -/
noncomputable def quotTermEval (i : ℕ) (q : QuotientTerm R A i) (x y : A) : A :=
  AlgHom.mulLeftRight R A (quotTermToTwoTensor R A i q x) y

@[simp]
theorem quotTermEval_tmul (i : ℕ) (u : ⨂[R]^(i + 1) A) (v x y : A) :
    quotTermEval R A i (u ⊗ₜ[R] v) x y = tensorEvalHomog R A i u x * y * v := by
  simp [quotTermEval]

@[simp]
theorem quotTermEval_add (i : ℕ) (q₁ q₂ : QuotientTerm R A i) (x y : A) :
    quotTermEval R A i (q₁ + q₂) x y =
      quotTermEval R A i q₁ x y + quotTermEval R A i q₂ x y := by simp [quotTermEval]

@[simp]
theorem quotTermEval_zero (i : ℕ) (x y : A) :
    quotTermEval R A i 0 x y = 0 := by simp [quotTermEval]

@[simp]
theorem quotTermEval_zero_arg (i : ℕ) (q : QuotientTerm R A i) (x : A) :
    quotTermEval R A i q x 0 = 0 := by simp [quotTermEval]

@[simp]
theorem quotTermEval_smul (i : ℕ) (r : R) (q : QuotientTerm R A i) (x y : A) :
    quotTermEval R A i (r • q) x y = r • quotTermEval R A i q x y := by simp [quotTermEval]

/-- Each quotient term `q` of index `i` is homogeneous of degree `i` in `x`. -/
theorem quotTermEval_homog_x (i : ℕ) (q : QuotientTerm R A i) (r : R) (x y : A) :
    quotTermEval R A i q (r • x) y = r ^ i • quotTermEval R A i q x y := by
  refine TensorProduct.inductionOn q (fun u v ↦ ?_) (fun q₁ q₂ h₁ h₂ ↦ ?_)
  · rw [quotTermEval_tmul, quotTermEval_tmul, tensorEvalHomog_smul_arg,
      smul_mul_assoc, smul_mul_assoc]
  · simp [h₁, h₂, smul_add]

end QuotientTerms

/-! ### Standard Division Algorithm -/

section StandardDivision

variable (R : Type*) (A : Type*) [CommRing R] [Ring A] [Algebra R A]

private noncomputable def shrinkLastFromSplit (n : ℕ) (a : A) :
    QuotientTerm R A n →ₗ[R] (⨂[R]^(n + 1) A) :=
  TensorProduct.lift
    { toFun := fun u ↦
        { toFun := fun v ↦ tensorPolyMul R A n 0 u ((tensorOneEquiv R A).symm (a * v))
          map_add' := fun _ _ ↦ by simp [mul_add, map_add]
          map_smul' := fun _ _ ↦ by simp [map_smul] }
      map_add' := fun _ _ ↦ by ext v; simp [map_add]
      map_smul' := fun _ _ ↦ by ext v; simp [map_smul] }

/-- Single-step degree reduction map sending a homogeneous tensor of degree `n + 1` to the
lower-degree remainder tensor obtained by substituting `x = a` into the rightmost variable slot. -/
noncomputable def shrinkLast (n : ℕ) (a : A) :
    (⨂[R]^(n + 2) A) →ₗ[R] (⨂[R]^(n + 1) A) :=
  (shrinkLastFromSplit R A n a).comp (tensorSplitLast R A n).toLinearMap

@[simp]
theorem shrinkLast_splitLast_symm_tmul (n : ℕ) (a : A) (u : ⨂[R]^(n + 1) A) (v : A) :
    shrinkLast R A n a ((tensorSplitLast R A n).symm (u ⊗ₜ[R] v)) =
      tensorPolyMul R A n 0 u ((tensorOneEquiv R A).symm (a * v)) := by
  simp [shrinkLast, shrinkLastFromSplit]

/-- Single-step reduction identity of the standard division algorithm: subtracting the leading
quotient term evaluated at `x - a` lowers the homogeneous degree from `n + 1` to `n`. -/
theorem tensorEvalHomog_sub_quotTermEval_eq_shrinkLast (n : ℕ) (a : A)
    (t : ⨂[R]^(n + 2) A) (x : A) :
    tensorEvalHomog R A (n + 1) t x -
        quotTermEval R A n (tensorSplitLast R A n t) x (x - a) =
      tensorEvalHomog R A n (shrinkLast R A n a t) x := by
  have ht : t = (tensorSplitLast R A n).symm (tensorSplitLast R A n t) :=
    ((tensorSplitLast R A n).symm_apply_apply t).symm
  generalize hq : tensorSplitLast R A n t = q at ht ⊢
  rw [ht]
  refine TensorProduct.inductionOn q (fun u v ↦ ?_) (fun q₁ q₂ h₁ h₂ ↦ ?_)
  · rw [tensorEvalHomog_splitLast_symm, quotTermEval_tmul, shrinkLast_splitLast_symm_tmul]
    have hmul := tensorEvalHomog_tensorPolyMul R A n 0 u ((tensorOneEquiv R A).symm (a * v)) x
    rw [tensorEvalHomog_zero, LinearEquiv.apply_symm_apply] at hmul
    change tensorEvalHomog R A n u x * x * v - tensorEvalHomog R A n u x * (x - a) * v =
      tensorEvalHomog R A (n + 0)
        (tensorPolyMul R A n 0 u ((tensorOneEquiv R A).symm (a * v))) x
    rw [hmul, mul_sub, sub_mul, ← mul_assoc, sub_sub_cancel]
  · simp only [map_add, Pi.add_apply, quotTermEval_add] at h₁ h₂ ⊢
    rw [← h₁, ← h₂]
    abel

/-- Division of a single homogeneous tensor polynomial of degree `k` by `x - a`. -/
theorem tensorEvalHomog_div_linear :
    ∀ (k : ℕ) (t : ⨂[R]^(k + 1) A) (a : A),
      ∃ (s₀ : A) (q : ∀ i : Fin k, QuotientTerm R A i.1),
        ∀ x : A,
          tensorEvalHomog R A k t x =
            s₀ + ∑ i : Fin k, quotTermEval R A i.1 (q i) x (x - a)
  | 0, t, _ => by
      refine ⟨tensorOneEquiv R A t, fun i ↦ Fin.elim0 i, fun x ↦ ?_⟩
      rw [tensorEvalHomog_zero]
      simp
  | n + 1, t, a => by
      rcases tensorEvalHomog_div_linear n (shrinkLast R A n a t) a with ⟨s₀, q', hq'⟩
      refine ⟨s₀, Fin.lastCases (motive := fun i : Fin (n + 1) ↦ QuotientTerm R A i.1)
        (tensorSplitLast R A n t) q', fun x ↦ ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.lastCases_castSucc, Fin.val_last, Fin.lastCases_last]
      have hstep := tensorEvalHomog_sub_quotTermEval_eq_shrinkLast R A n a t x
      rw [← add_assoc, ← hq' x, ← hstep, sub_add_cancel]

/-- Standard division algorithm for a tensor polynomial `r` of degree at most `k` divided by
`x - a`: there exist a constant remainder `s₀ ∈ A` and homogeneous quotient terms
`q i ∈ QuotientTerm R A i` (`i < k`) such that
`r(x) = s₀ + ∑ i < k, q_i(x) ∘ (x - a)` for all `x ∈ A`. -/
theorem tensorPoly_div_linear :
    ∀ (k : ℕ) (a : A) (r : TensorPoly R A),
      (∀ j : ℕ, k < j → r j = 0) →
      ∃ (s₀ : A) (q : ∀ i : Fin k, QuotientTerm R A i.1),
        ∀ x : A,
          evalTensorPoly R A r x =
            s₀ + ∑ i : Fin k, quotTermEval R A i.1 (q i) x (x - a)
  | 0, _, r, hr => by
      have hr0 : r = DirectSum.of (fun m : ℕ ↦ ⨂[R]^(m + 1) A) 0 (r 0) := by
        ext m
        cases m with
        | zero => simp
        | succ m =>
            rw [hr (m + 1) (Nat.succ_pos m),
              DirectSum.of_eq_of_ne 0 (m + 1) _ (Nat.succ_ne_zero m)]
      refine ⟨tensorOneEquiv R A (r 0), fun i ↦ Fin.elim0 i, fun x ↦ ?_⟩
      rw [hr0, evalTensorPoly_of, tensorEvalHomog_zero]
      simp
  | n + 1, a, r, hr => by
      let t : ⨂[R]^(n + 2) A := r (n + 1)
      let sNext : TensorPoly R A :=
        (r - DirectSum.of (fun m : ℕ ↦ ⨂[R]^(m + 1) A) (n + 1) t) +
          DirectSum.of (fun m : ℕ ↦ ⨂[R]^(m + 1) A) n (shrinkLast R A n a t)
      have hsNext : ∀ j : ℕ, n < j → sNext j = 0 := by
        intro j hj
        simp only [sNext, DirectSum.add_apply, DirectSum.sub_apply]
        have hne_n : j ≠ n := Nat.ne_of_gt hj
        rw [DirectSum.of_eq_of_ne n j _ hne_n, add_zero]
        by_cases hj1 : j = n + 1
        · subst hj1
          simp [t]
        · have hgt : n + 1 < j := by omega
          rw [hr j hgt, DirectSum.of_eq_of_ne (n + 1) j _ hj1, sub_zero]
      rcases tensorPoly_div_linear n a sNext hsNext with ⟨s₀, q', hq'⟩
      refine ⟨s₀, Fin.lastCases (motive := fun i : Fin (n + 1) ↦ QuotientTerm R A i.1)
        (tensorSplitLast R A n t) q', fun x ↦ ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.lastCases_castSucc, Fin.val_last, Fin.lastCases_last]
      rw [← add_assoc, ← hq' x]
      simp only [sNext, evalTensorPoly_add, evalTensorPoly_sub, evalTensorPoly_of]
      rw [← tensorEvalHomog_sub_quotTermEval_eq_shrinkLast R A n a t x]
      abel

/-- In any linear division representation `r(x) = s₀ + ∑ i, q_i(x) ∘ (x - a)`, the constant
remainder `s₀` equals `r(a)`. -/
theorem tensorPoly_div_linear_rem_eq_eval {k : ℕ} {a : A} {r : TensorPoly R A}
    {s₀ : A} {q : ∀ i : Fin k, QuotientTerm R A i.1}
    (h : ∀ x : A, evalTensorPoly R A r x =
      s₀ + ∑ i : Fin k, quotTermEval R A i.1 (q i) x (x - a)) :
    s₀ = evalTensorPoly R A r a := by
  have ha := h a
  simp at ha
  exact ha.symm

/-- The constant remainder in linear division by `x - a` vanishes if and only if `a` is a root
of `r`. -/
theorem tensorPoly_div_linear_rem_eq_zero_iff {k : ℕ} {a : A} {r : TensorPoly R A}
    {s₀ : A} {q : ∀ i : Fin k, QuotientTerm R A i.1}
    (h : ∀ x : A, evalTensorPoly R A r x =
      s₀ + ∑ i : Fin k, quotTermEval R A i.1 (q i) x (x - a)) :
    s₀ = 0 ↔ evalTensorPoly R A r a = 0 := by
  rw [tensorPoly_div_linear_rem_eq_eval R A h]

/-- If `a` is a root of a tensor polynomial `r` of degree at most `k`, then `x - a` is a tensor
divisor of `r(x)` for every `x ∈ A`. -/
theorem tensorPoly_isTensorDivisor_of_eval_eq_zero {k : ℕ} {a : A} {r : TensorPoly R A}
    (hr : ∀ j : ℕ, k < j → r j = 0) (ha : evalTensorPoly R A r a = 0) (x : A) :
    IsTensorDivisor R (x - a) (evalTensorPoly R A r x) := by
  rcases tensorPoly_div_linear R A k a r hr with ⟨s₀, q, hq⟩
  have hs₀ : s₀ = 0 := (tensorPoly_div_linear_rem_eq_zero_iff R A hq).mpr ha
  refine ⟨∑ i : Fin k, quotTermToTwoTensor R A i.1 (q i) x, ?_⟩
  rw [hq x, hs₀, zero_add, map_sum, LinearMap.sum_apply]
  rfl

/-- Reduction of a nonsingular linear polynomial `p₁ ∘ x + p₀` (with `p₁ ∈ (A ⊗[R] Aᵐᵒᵖ)ˣ`) to
`p₁ ∘ (x + p₁⁻¹ ∘ p₀)`. -/
theorem tensorLinear_nonsingular_factor (p₁ : (A ⊗[R] Aᵐᵒᵖ)ˣ) (p₀ x : A) :
    AlgHom.mulLeftRight R A (p₁ : A ⊗[R] Aᵐᵒᵖ)
        (x + AlgHom.mulLeftRight R A (↑p₁⁻¹ : A ⊗[R] Aᵐᵒᵖ) p₀) =
      AlgHom.mulLeftRight R A (p₁ : A ⊗[R] Aᵐᵒᵖ) x + p₀ := by
  rw [map_add, ← mul_apply_eq_comp, ← map_mul, Units.mul_inv, map_one, one_apply_eq_self]

/-- Non-uniqueness of associative monomial regroupings: `a * x^2 * b * x * c * x^3 * d` admits
six distinct factorizations isolating a single factor `x`. -/
theorem monomial_regroup_example {B : Type*} [Ring B] (a b c d x : B) :
    a * x ^ 2 * b * x * c * x ^ 3 * d = a * x * (x * b * x * c * x ^ 3 * d) ∧
    a * x ^ 2 * b * x * c * x ^ 3 * d = (a * x) * x * (b * x * c * x ^ 3 * d) ∧
    a * x ^ 2 * b * x * c * x ^ 3 * d = (a * x ^ 2 * b) * x * (c * x ^ 3 * d) ∧
    a * x ^ 2 * b * x * c * x ^ 3 * d = (a * x ^ 2 * b * x * c) * x * (x ^ 2 * d) ∧
    a * x ^ 2 * b * x * c * x ^ 3 * d = (a * x ^ 2 * b * x * c * x) * x * (x * d) ∧
    a * x ^ 2 * b * x * c * x ^ 3 * d = (a * x ^ 2 * b * x * c * x ^ 2) * x * d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]

end StandardDivision

/-! ### Worked Quaternionic Division Examples -/

section QuaternionExamples

local notation "qI" =>
  QuaternionAlgebra.Basis.i
    (QuaternionAlgebra.Basis.self ℝ (c₁ := -1) (c₂ := 0) (c₃ := -1))
local notation "qJ" =>
  QuaternionAlgebra.Basis.j
    (QuaternionAlgebra.Basis.self ℝ (c₁ := -1) (c₂ := 0) (c₃ := -1))
local notation "qK" =>
  QuaternionAlgebra.Basis.k
    (QuaternionAlgebra.Basis.self ℝ (c₁ := -1) (c₂ := 0) (c₃ := -1))

/-! #### Division of `(x - j)(x - i)` by `x - i` -/

/-- Expansion and standard division steps for `r(x) = (x - j)(x - i)` divided by `x - i`. -/
theorem ex91_division_steps (x : ℍ[ℝ]) :
    (x - qJ) * (x - qI) = x ^ 2 - qJ * x - x * qI - qK ∧
    (x ^ 2 - qJ * x - x * qI - qK) -
        AlgHom.mulLeftRight ℝ ℍ[ℝ] (x ⊗ₜ[ℝ] 1) (x - qI) =
      -qJ * x - qK ∧
    (-qJ * x - qK) - AlgHom.mulLeftRight ℝ ℍ[ℝ] ((-qJ) ⊗ₜ[ℝ] 1) (x - qI) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [pow_two] <;> ring
  · simp only [AlgHom.mulLeftRight_apply, MulOpposite.unop_one, mul_one]
    ext <;> simp [pow_two] <;> ring
  · simp only [AlgHom.mulLeftRight_apply, MulOpposite.unop_one, mul_one]
    ext <;> simp

/-- Factorization of `r(x) = (x - j)(x - i)` via the quotient `(x - j) ⊗ 1`. -/
theorem ex91_quotient_factorization (x : ℍ[ℝ]) :
    x ^ 2 - qJ * x - x * qI - qK =
      AlgHom.mulLeftRight ℝ ℍ[ℝ] ((x - qJ) ⊗ₜ[ℝ] 1) (x - qI) ∧
    AlgHom.mulLeftRight ℝ ℍ[ℝ] ((x - qJ) ⊗ₜ[ℝ] 1) (x - qI) = (x - qJ) * (x - qI) := by
  refine ⟨?_, ?_⟩
  · simp only [AlgHom.mulLeftRight_apply, MulOpposite.unop_one, mul_one]
    ext <;> simp [pow_two] <;> ring
  · simp [AlgHom.mulLeftRight_apply]

/-! #### Division of `(x - i)(x - j)` by `x - i` -/

/-- Expansion and standard division steps for `r(x) = (x - i)(x - j)` divided by `x - i`. -/
theorem ex92_division_steps (x : ℍ[ℝ]) :
    (x - qI) * (x - qJ) = x ^ 2 - qI * x - x * qJ + qK ∧
    (x ^ 2 - qI * x - x * qJ + qK) -
        AlgHom.mulLeftRight ℝ ℍ[ℝ] (x ⊗ₜ[ℝ] 1) (x - qI) =
      -qI * x - x * qJ + qK + x * qI ∧
    (-qI * x - x * qJ + qK + x * qI) -
        AlgHom.mulLeftRight ℝ ℍ[ℝ]
          ((-qI) ⊗ₜ[ℝ] 1 - 1 ⊗ₜ[ℝ] MulOpposite.op qJ + 1 ⊗ₜ[ℝ] MulOpposite.op qI) (x - qI) =
      0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [pow_two] <;> ring
  · simp only [AlgHom.mulLeftRight_apply, MulOpposite.unop_one, mul_one]
    ext <;> simp [pow_two] <;> ring
  · simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      AlgHom.mulLeftRight_apply, MulOpposite.unop_one, MulOpposite.unop_op, one_mul, mul_one]
    ext <;> simp; ring

/-- Combined quotient identity for `r(x) = (x - i)(x - j)` divided by `x - i`. -/
theorem ex92_quotient_factorization (x : ℍ[ℝ]) :
    x ^ 2 - qI * x - x * qJ + qK =
      AlgHom.mulLeftRight ℝ ℍ[ℝ]
        ((-qI) ⊗ₜ[ℝ] 1 - 1 ⊗ₜ[ℝ] MulOpposite.op qJ +
          1 ⊗ₜ[ℝ] MulOpposite.op qI + x ⊗ₜ[ℝ] 1) (x - qI) ∧
    AlgHom.mulLeftRight ℝ ℍ[ℝ]
        ((-qI) ⊗ₜ[ℝ] 1 - 1 ⊗ₜ[ℝ] MulOpposite.op qJ +
          1 ⊗ₜ[ℝ] MulOpposite.op qI + x ⊗ₜ[ℝ] 1) (x - qI) =
      (x - qI) * (x - qJ) := by
  refine ⟨?_, ?_⟩ <;>
    (simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      AlgHom.mulLeftRight_apply, MulOpposite.unop_one, MulOpposite.unop_op, one_mul, mul_one];
      ext <;> simp [pow_two] <;> ring)

/-! #### Division of `x^2 - ix - jx - k` by `x - i` and Quotient Matrix -/

/-- Root verification and division steps for `r(x) = x^2 - ix - jx - k` divided by `x - i`. -/
theorem ex93_division_steps (x : ℍ[ℝ]) :
    qI ^ 2 - qI * qI - qJ * qI - qK = 0 ∧
    (x ^ 2 - qI * x - qJ * x - qK) -
        AlgHom.mulLeftRight ℝ ℍ[ℝ] (x ⊗ₜ[ℝ] 1) (x - qI) =
      -qI * x - qJ * x - qK + x * qI ∧
    (-qI * x - qJ * x - qK + x * qI) -
        AlgHom.mulLeftRight ℝ ℍ[ℝ]
          ((-qI) ⊗ₜ[ℝ] 1 - qJ ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] MulOpposite.op qI) (x - qI) =
      0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [pow_two]
  · simp only [AlgHom.mulLeftRight_apply, MulOpposite.unop_one, mul_one]
    ext <;> simp [pow_two] <;> ring
  · simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      AlgHom.mulLeftRight_apply, MulOpposite.unop_one, MulOpposite.unop_op, one_mul, mul_one]
    ext <;> simp; ring

/-- Quotient factorization `r(x) = (1 ⊗ i + (x - i - j) ⊗ 1) ∘ (x - i)` for
`r(x) = x^2 - ix - jx - k`. -/
theorem ex93_quotient_factorization (x : ℍ[ℝ]) :
    x ^ 2 - qI * x - qJ * x - qK =
      AlgHom.mulLeftRight ℝ ℍ[ℝ]
        (1 ⊗ₜ[ℝ] MulOpposite.op qI + (x - qI - qJ) ⊗ₜ[ℝ] 1) (x - qI) ∧
    AlgHom.mulLeftRight ℝ ℍ[ℝ]
        (1 ⊗ₜ[ℝ] MulOpposite.op qI + (x - qI - qJ) ⊗ₜ[ℝ] 1) (x - qI) =
      (x - qI) * qI + (x - qI - qJ) * (x - qI) := by
  refine ⟨?_, ?_⟩
  · simp only [map_add, LinearMap.add_apply, AlgHom.mulLeftRight_apply,
      MulOpposite.unop_one, MulOpposite.unop_op, one_mul, mul_one]
    ext <;> simp [pow_two] <;> ring
  · simp [map_add, AlgHom.mulLeftRight_apply]

/-- The `4 × 4` real matrix representing the quotient endomorphism
`y ↦ y * i + (x - i - j) * y` in the canonical quaternion basis `(1, i, j, k)`. -/
def ex93QuotMatrix (x : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![x.re,      -x.imI,     -x.imJ + 1, -x.imK    ],
    ![x.imI,     x.re,       -x.imK,     x.imJ - 1 ],
    ![x.imJ - 1, x.imK,      x.re,       -x.imI + 2],
    ![x.imK,     -x.imJ + 1, x.imI - 2,  x.re      ]
  ]

/-- The matrix of `1 ⊗ i + (x - i - j) ⊗ 1` in `QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)`
equals `ex93QuotMatrix x`. -/
theorem ex93_toMatrix (x : ℍ[ℝ]) :
    LinearMap.toMatrix (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
      (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
      (AlgHom.mulLeftRight ℝ ℍ[ℝ]
        (1 ⊗ₜ[ℝ] MulOpposite.op qI + (x - qI - qJ) ⊗ₜ[ℝ] 1)) =
      ex93QuotMatrix x := by
  ext a b
  rw [LinearMap.toMatrix_apply]
  have hrepr : ∀ q : ℍ[ℝ],
      (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)).repr q a =
        (![q.re, q.imI, q.imJ, q.imK] : Fin 4 → ℝ) a := fun q ↦ by
    have hq := congrArg (fun f : Fin 4 → ℝ ↦ f a)
      (QuaternionAlgebra.coe_basisOneIJK_repr (R := ℝ) (c₁ := -1) (c₂ := 0) (c₃ := -1) q)
    exact hq
  rw [hrepr]
  fin_cases b <;> fin_cases a <;>
    simp [QuaternionAlgebra.basisOneIJK, ex93QuotMatrix, map_add,
      AlgHom.mulLeftRight_apply, MulOpposite.unop_one, MulOpposite.unop_op] <;> ring

/-- Necessary condition for a root `x ≠ i` of `r(x) = x^2 - ix - jx - k`: `x - i` is a nonzero
kernel element of the quotient map `1 ⊗ i + (x - i - j) ⊗ 1`, and the matrix `ex93QuotMatrix x`
has determinant `0`. -/
theorem ex93_root_ne_i_ker_and_det_zero {x : ℍ[ℝ]}
    (hroot : x ^ 2 - qI * x - qJ * x - qK = 0) (hne : x ≠ qI) :
    x - qI ≠ 0 ∧
    x - qI ∈ LinearMap.ker (AlgHom.mulLeftRight ℝ ℍ[ℝ]
      (1 ⊗ₜ[ℝ] MulOpposite.op qI + (x - qI - qJ) ⊗ₜ[ℝ] 1)) ∧
    (ex93QuotMatrix x).det = 0 := by
  have hsub : x - qI ≠ 0 := sub_ne_zero.mpr hne
  have hker : x - qI ∈ LinearMap.ker (AlgHom.mulLeftRight ℝ ℍ[ℝ]
      (1 ⊗ₜ[ℝ] MulOpposite.op qI + (x - qI - qJ) ⊗ₜ[ℝ] 1)) := by
    rw [LinearMap.mem_ker, ← (ex93_quotient_factorization x).1]
    exact hroot
  refine ⟨hsub, hker, ?_⟩
  let b := QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)
  have hf : AlgHom.mulLeftRight ℝ ℍ[ℝ]
      (1 ⊗ₜ[ℝ] MulOpposite.op qI + (x - qI - qJ) ⊗ₜ[ℝ] 1) (x - qI) = 0 :=
    LinearMap.mem_ker.mp hker
  have hmul : (ex93QuotMatrix x).mulVec (⇑(b.repr (x - qI))) = 0 := by
    rw [← ex93_toMatrix x, LinearMap.toMatrix_mulVec_repr, hf, map_zero, Finsupp.coe_zero]
  have hv : (⇑(b.repr (x - qI)) : Fin 4 → ℝ) ≠ 0 := by
    intro hv0
    have hrepr0 : b.repr (x - qI) = 0 := by
      ext i
      exact congrFun hv0 i
    exact hsub (b.repr.injective (hrepr0.trans (map_zero b.repr).symm))
  by_contra hdet
  exact hv (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)

/-! #### Division of `x^2 - ix - jx - k` by `x - j` -/

/-- Evaluation at `j` and standard division steps for `r(x) = x^2 - ix - jx - k` divided by
`x - j`, yielding remainder `-2k`. -/
theorem ex94_division_steps (x : ℍ[ℝ]) :
    qJ ^ 2 - qI * qJ - qJ * qJ - qK = -2 * qK ∧
    (x ^ 2 - qI * x - qJ * x - qK) -
        AlgHom.mulLeftRight ℝ ℍ[ℝ] (x ⊗ₜ[ℝ] 1) (x - qJ) =
      -qI * x - qJ * x - qK + x * qJ ∧
    (-qI * x - qJ * x - qK + x * qJ) -
        AlgHom.mulLeftRight ℝ ℍ[ℝ]
          ((-qI) ⊗ₜ[ℝ] 1 - qJ ⊗ₜ[ℝ] 1 + 1 ⊗ₜ[ℝ] MulOpposite.op qJ) (x - qJ) =
      -2 * qK := by
  open scoped QuaternionAlgebra in
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp [pow_two]; ring
  · simp only [AlgHom.mulLeftRight_apply, MulOpposite.unop_one, mul_one]
    ext <;> simp [pow_two] <;> ring
  · simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      AlgHom.mulLeftRight_apply, MulOpposite.unop_one, MulOpposite.unop_op, one_mul, mul_one]
    ext <;> simp; ring

/-- Remainder identity `r(x) = -2k + (1 ⊗ j + (x - i - j) ⊗ 1) ∘ (x - j)` for
`r(x) = x^2 - ix - jx - k`. -/
theorem ex94_division_with_remainder (x : ℍ[ℝ]) :
    x ^ 2 - qI * x - qJ * x - qK =
      -2 * qK + AlgHom.mulLeftRight ℝ ℍ[ℝ]
        (1 ⊗ₜ[ℝ] MulOpposite.op qJ + (x - qI - qJ) ⊗ₜ[ℝ] 1) (x - qJ) ∧
    IsTensorDivWithRem ℝ (x - qJ) (x ^ 2 - qI * x - qJ * x - qK)
      (1 ⊗ₜ[ℝ] MulOpposite.op qJ + (x - qI - qJ) ⊗ₜ[ℝ] 1) (-2 * qK) := by
  have h : x ^ 2 - qI * x - qJ * x - qK =
      -2 * qK + AlgHom.mulLeftRight ℝ ℍ[ℝ]
        (1 ⊗ₜ[ℝ] MulOpposite.op qJ + (x - qI - qJ) ⊗ₜ[ℝ] 1) (x - qJ) := by
    open scoped QuaternionAlgebra in
    simp only [map_add, LinearMap.add_apply, AlgHom.mulLeftRight_apply,
      MulOpposite.unop_one, MulOpposite.unop_op, one_mul, mul_one]
    open scoped QuaternionAlgebra in
    ext <;> simp [pow_two] <;> ring
  refine ⟨h, ?_⟩
  rw [isTensorDivWithRem_iff, add_comm, ← h]

/-! #### Cubic Division and Bilinear Factorization for `(x - j)(x - k)(x - j - k)` -/

/-- The tensor quotient `q(x) ∈ ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ` arising from dividing
`(x - j)(x - k)(x - j - k)` by `x - k`. -/
noncomputable def ex101Quot (x : ℍ[ℝ]) : ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ :=
  qJ ⊗ₜ[ℝ] MulOpposite.op qJ + qI ⊗ₜ[ℝ] 1 -
    x ⊗ₜ[ℝ] MulOpposite.op qJ - (qJ * x) ⊗ₜ[ℝ] 1 - (x * qK) ⊗ₜ[ℝ] 1 +
    (x ^ 2) ⊗ₜ[ℝ] 1

/-- Expansion and standard division steps for `r(x) = (x - j)(x - k)(x - j - k)` divided by
`x - k`. -/
theorem ex101_expansion_and_steps (x : ℍ[ℝ]) :
    (x - qJ) * (x - qK) * (x - qJ - qK) =
      x ^ 3 - x ^ 2 * qJ - x ^ 2 * qK - qJ * x ^ 2 + qJ * x * qJ + qJ * x * qK -
        x * qK * x + x * qK * qJ - x + qI * x - qK + qJ ∧
    (x - qJ) * (x - qK) * (x - qJ - qK) -
        AlgHom.mulLeftRight ℝ ℍ[ℝ] ((x ^ 2) ⊗ₜ[ℝ] 1) (x - qK) =
      -x ^ 2 * qJ - qJ * x ^ 2 + qJ * x * qJ + qJ * x * qK - x * qK * x +
        x * qK * qJ - x + qI * x - qK + qJ ∧
    (-x ^ 2 * qJ - qJ * x ^ 2 + qJ * x * qJ + qJ * x * qK - x * qK * x +
        x * qK * qJ - x + qI * x - qK + qJ) -
        AlgHom.mulLeftRight ℝ ℍ[ℝ]
          (-(x ⊗ₜ[ℝ] MulOpposite.op qJ) - (qJ * x) ⊗ₜ[ℝ] 1 - (x * qK) ⊗ₜ[ℝ] 1) (x - qK) =
      qJ * x * qJ + qI * x - qK + qJ ∧
    (qJ * x * qJ + qI * x - qK + qJ) -
        AlgHom.mulLeftRight ℝ ℍ[ℝ] (qJ ⊗ₜ[ℝ] MulOpposite.op qJ + qI ⊗ₜ[ℝ] 1) (x - qK) =
      0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [pow_succ] <;> ring
  · simp only [AlgHom.mulLeftRight_apply, MulOpposite.unop_one, mul_one]
    ext <;> simp [pow_two] <;> ring
  · simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply,
      AlgHom.mulLeftRight_apply, MulOpposite.unop_one, MulOpposite.unop_op, mul_one]
    ext <;> simp [pow_two] <;> ring
  · simp only [map_add, LinearMap.add_apply, AlgHom.mulLeftRight_apply,
      MulOpposite.unop_one, MulOpposite.unop_op, mul_one]
    ext <;> simp <;> ring

/-- Quotient identity `(x - j)(x - k)(x - j - k) = q(x) ∘ (x - k)`. -/
theorem ex101_quotient_identity (x : ℍ[ℝ]) :
    (x - qJ) * (x - qK) * (x - qJ - qK) =
      AlgHom.mulLeftRight ℝ ℍ[ℝ] (ex101Quot x) (x - qK) := by
  simp only [ex101Quot, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    AlgHom.mulLeftRight_apply, MulOpposite.unop_one, MulOpposite.unop_op, mul_one]
  ext <;> simp [pow_two] <;> ring

/-- The tensor quotient `ex101Quot` vanishes identically in `ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ` at `x = j`. -/
theorem ex102_quot_eval_j : ex101Quot qJ = 0 := by
  simp only [ex101Quot]
  have hj_cancel : qJ ⊗ₜ[ℝ] MulOpposite.op qJ - qJ ⊗ₜ[ℝ] MulOpposite.op qJ = 0 := sub_self _
  have hcoeff : qI - qJ * qJ - qJ * qK + qJ ^ 2 = (0 : ℍ[ℝ]) := by
    ext <;> simp [pow_two]
  have hrew :
      qJ ⊗ₜ[ℝ] MulOpposite.op qJ + qI ⊗ₜ[ℝ] 1 -
        qJ ⊗ₜ[ℝ] MulOpposite.op qJ - (qJ * qJ) ⊗ₜ[ℝ] 1 - (qJ * qK) ⊗ₜ[ℝ] 1 +
        (qJ ^ 2) ⊗ₜ[ℝ] 1 =
      (qJ ⊗ₜ[ℝ] MulOpposite.op qJ - qJ ⊗ₜ[ℝ] MulOpposite.op qJ) +
        (qI - qJ * qJ - qJ * qK + qJ ^ 2) ⊗ₜ[ℝ] 1 := by
    simp only [TensorProduct.add_tmul, TensorProduct.sub_tmul]
    abel
  rw [hrew, hj_cancel, hcoeff, TensorProduct.zero_tmul, add_zero]

/-- Regrouping of the tensor quotient `q(x) = -(x - j) ⊗ j + (i - jx - xk + x^2) ⊗ 1`. -/
theorem ex102_quot_regroup (x : ℍ[ℝ]) :
    ex101Quot x =
      -((x - qJ) ⊗ₜ[ℝ] MulOpposite.op qJ) + (qI - qJ * x - x * qK + x ^ 2) ⊗ₜ[ℝ] 1 := by
  simp only [ex101Quot, TensorProduct.add_tmul, TensorProduct.sub_tmul]
  abel

/-- Standard division of `i - jx - xk + x^2` by `x - j`. -/
theorem ex102_inner_division (x : ℍ[ℝ]) :
    qI - qJ * x - x * qK + x ^ 2 =
      AlgHom.mulLeftRight ℝ ℍ[ℝ]
        ((-qJ) ⊗ₜ[ℝ] 1 - 1 ⊗ₜ[ℝ] MulOpposite.op qK +
          1 ⊗ₜ[ℝ] MulOpposite.op qJ + x ⊗ₜ[ℝ] 1) (x - qJ) := by
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    AlgHom.mulLeftRight_apply, MulOpposite.unop_one, MulOpposite.unop_op, one_mul, mul_one]
  ext <;> simp [pow_two] <;> ring

/-- The degree-`2` tensor in `⨂[ℝ]^3 ℍ[ℝ]` giving the repaired bilinear factorization of
`(x - j)(x - k)(x - j - k)` at `(x - j, x - k)`, retaining `-(1 ⊗ 1 ⊗ j)` in the third slot. -/
noncomputable def ex103BilinTensor (x : ℍ[ℝ]) : ⨂[ℝ]^3 ℍ[ℝ] :=
  -(PiTensorProduct.tprod ℝ (![1, 1, qJ] : Fin 3 → ℍ[ℝ])) +
    PiTensorProduct.tprod ℝ (![-qJ, 1, 1] : Fin 3 → ℍ[ℝ]) -
    PiTensorProduct.tprod ℝ (![1, qK, 1] : Fin 3 → ℍ[ℝ]) +
    PiTensorProduct.tprod ℝ (![1, qJ, 1] : Fin 3 → ℍ[ℝ]) +
    PiTensorProduct.tprod ℝ (![x, 1, 1] : Fin 3 → ℍ[ℝ])

/-- Repaired bilinear factorization of `(x - j)(x - k)(x - j - k)` evaluated via
`tensorEvalMulti ℝ ℍ[ℝ] 2` at `![x - j, x - k]`. -/
theorem ex103_bilinear_factorization (x : ℍ[ℝ]) :
    (x - qJ) * (x - qK) * (x - qJ - qK) =
      tensorEvalMulti ℝ ℍ[ℝ] 2 (ex103BilinTensor x) ![x - qJ, x - qK] ∧
    tensorEvalMulti ℝ ℍ[ℝ] 2 (ex103BilinTensor x) ![x - qJ, x - qK] =
      -(x - qJ) * (x - qK) * qJ +
        (-qJ * (x - qJ) - (x - qJ) * qK + (x - qJ) * qJ + x * (x - qJ)) * (x - qK) := by
  have heval :
      tensorEvalMulti ℝ ℍ[ℝ] 2 (ex103BilinTensor x) ![x - qJ, x - qK] =
        -(x - qJ) * (x - qK) * qJ +
          (-qJ * (x - qJ) - (x - qJ) * qK + (x - qJ) * qJ + x * (x - qJ)) * (x - qK) := by
    simp only [ex103BilinTensor, map_add, map_sub, map_neg, add_apply, sub_apply, neg_apply,
      tensorEvalMulti_tprod, interleaveProd_succ, interleaveProd_zero, Fin.init, Fin.last]
    ext <;> simp <;> ring
  refine ⟨?_, heval⟩
  rw [heval]
  ext <;> simp <;> ring

/-- Counterexample at `x = 0` showing that omitting `-(1 ⊗ 1 ⊗ j)` from the bilinear
factorization of `(x - j)(x - k)(x - j - k)` fails to match `r(0) = j - k`. -/
theorem ex103_source_formula_counterexample :
    ((0 : ℍ[ℝ]) - qJ) * ((0 : ℍ[ℝ]) - qK) * ((0 : ℍ[ℝ]) - qJ - qK) ≠
      (-qJ * ((0 : ℍ[ℝ]) - qJ) - ((0 : ℍ[ℝ]) - qJ) * qK +
        ((0 : ℍ[ℝ]) - qJ) * qJ + (0 : ℍ[ℝ]) * ((0 : ℍ[ℝ]) - qJ)) * ((0 : ℍ[ℝ]) - qK) := by
  intro h
  have hk := congrArg QuaternionAlgebra.imK h
  simp at hk

/-! #### Singular Linear Divisor Example -/

/-- For every `x ∈ ℍ[ℝ]`, `ix - xi - 1` is a tensor divisor of `(x - j)(ix - xi - 1)(x - k)`,
witnessed by `(x - j) ⊗ₜ op (x - k)`. -/
theorem ex105_isTensorDivisor (x : ℍ[ℝ]) :
    IsTensorDivisor ℝ (qI * x - x * qI - 1)
      ((x - qJ) * (qI * x - x * qI - 1) * (x - qK)) :=
  ⟨(x - qJ) ⊗ₜ[ℝ] MulOpposite.op (x - qK), by simp⟩

/-- The leading tensor `i ⊗ 1 - 1 ⊗ i` of `ix - xi - 1` is singular: its linear action on `ℍ[ℝ]`
contains the nonzero element `1` in its kernel. -/
theorem ex105_commutator_tensor_singular :
    (1 : ℍ[ℝ]) ≠ 0 ∧
    (1 : ℍ[ℝ]) ∈ LinearMap.ker
      (AlgHom.mulLeftRight ℝ ℍ[ℝ] (qI ⊗ₜ[ℝ] 1 - 1 ⊗ₜ[ℝ] MulOpposite.op qI)) := by
  refine ⟨one_ne_zero, ?_⟩
  rw [LinearMap.mem_ker]
  simp

end QuaternionExamples

end Papers.arxiv_2112_00613

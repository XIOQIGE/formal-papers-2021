module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniyar Kozybaev, Ualbai Umirbaev, Viktor
   Zhelyabin, "Some examples of nonassociative coalgebras and supercoalgebras",
   arXiv:2111.13765, https://arxiv.org/abs/2111.13765, DOI:
   https://doi.org/10.1016/j.laa.2022.02.031. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13765.KantorSupercoalgebra
public import Papers.arxiv_2111_13765.SimpleCoalgebras

import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Simple Kantor Jordan Supercoalgebra: Example 8, Graded Duality with `J(F[X], ∂)`, and Theorem 6

Second half of Section 5 ("Non locally finite Jordan supecoalgebras", lines 736–766) of Kozybaev,
Umirbaev, and Zhelyabin (`arXiv:2111.13765`) under standard Lean axioms:
1. **Example 8 (`main.tex` lines 738–742)**: Kantor Jordan supercoalgebra `(Ex4Space R × Ex4Space R,
   ex8Grading R, ex8Comul R)` over Example 4 (`ex8X`, `ex8BarX`, `ex8_isJordanSupercoalgebra`,
   `ex8Comul_x`, `ex8Comul_barX`).
2. **Graded-dual correspondence with `J(F[X], ∂)` (`main.tex` line 736)**: `KantorPolyGrade`,
   `kantorPolyGradedMul`, `ex8GradedDualEquiv`, `ex8GradedDualEquiv_comul`, and simplicity
   (`kantorPoly_simple_superalgebra`) of `KantorDouble F (Polynomial F) Polynomial.derivative`.
3. **Theorem 6 (``, `main.tex` lines 744–766)**: `thm6_ex8_isSimpleCoalgebra`,
   `thm6_ex8_simpleJordanSupercoalgebra`, `ex8_no_finite_nonzero_subcoalgebra`, and
   `ex8_not_isLocallyFinite`.

## Main declarations
- `Papers.arxiv_2111_13765.ex8Grading`, `Papers.arxiv_2111_13765.ex8X`,
  `Papers.arxiv_2111_13765.ex8BarX`, `Papers.arxiv_2111_13765.ex8Comul`,
  `Papers.arxiv_2111_13765.ex8_isJordanSupercoalgebra`, `Papers.arxiv_2111_13765.ex8Comul_x`,
  `Papers.arxiv_2111_13765.ex8Comul_barX`.
- `Papers.arxiv_2111_13765.KantorPolyGrade`, `Papers.arxiv_2111_13765.kantorPolyGradedMul`,
  `Papers.arxiv_2111_13765.ex8GradedDualEquiv`,
  `Papers.arxiv_2111_13765.ex8GradedDualEquiv_comul`,
  `Papers.arxiv_2111_13765.kantorPoly_simple_superalgebra`.
- `Papers.arxiv_2111_13765.thm6_ex8_isSimpleCoalgebra`,
  `Papers.arxiv_2111_13765.thm6_ex8_simpleJordanSupercoalgebra`,
  `Papers.arxiv_2111_13765.ex8Space_not_moduleFinite`,
  `Papers.arxiv_2111_13765.ex8_no_finite_nonzero_subcoalgebra`,
  `Papers.arxiv_2111_13765.ex8_not_isLocallyFinite`.

## Source correspondence
- `main.tex` (`arXiv:2111.13765`), Section 5 (lines 736–766):
  graded-dual remark (736), Example 8 (738–742), `` (744–765), remark (766).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2111_13765
open TensorProduct DirectSum

private lemma ite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (x y : α) :
    (if P then x else y) = x := ite_eq_left_iff.mpr fun h' ↦ (h' h).elim
private lemma ite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (x y : α) :
    (if P then x else y) = y := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim
private lemma dite_true_eq {α : Type*} {P : Prop} [Decidable P] (h : P)
    (x : P → α) (y : ¬ P → α) : (if hp : P then x hp else y hp) = x h := dite_eq_left h
private lemma dite_false_eq {α : Type*} {P : Prop} [Decidable P] (h : ¬ P)
    (x : P → α) (y : ¬ P → α) : (if hp : P then x hp else y hp) = y h := dite_eq_right h

/-! ### 1. Example 8: Kantor Jordan supercoalgebra of Example 4 -/

section Example8

/-- Underlying `ZMod 2`-grading on `Ex4Space R × Ex4Space R`. -/
noncomputable def ex8Grading (R : Type*) [Semiring R] :
    ZMod 2 → Submodule R (Ex4Space R × Ex4Space R) :=
  Superalgebra.prodGrading R (Ex4Space R) (Ex4Space R)
theorem ex8Grading_def (R : Type*) [Semiring R] :
    ex8Grading R = Superalgebra.prodGrading R (Ex4Space R) (Ex4Space R) := by rfl
/-- Internal `ZMod 2` direct-sum decomposition for `ex8Grading R`. -/
noncomputable instance instDecompositionEx8Grading (R : Type*) [Semiring R] :
    DirectSum.Decomposition (ex8Grading R) := by rw [ex8Grading_def]; infer_instance

/-- Even basis vector `x_n = (ex4X R n, 0)` in `Ex4Space R × Ex4Space R` (`n : ℕ`). -/
noncomputable def ex8X (R : Type*) [Semiring R] (n : ℕ) : Ex4Space R × Ex4Space R :=
  kantorInl R (Ex4Space R) (ex4X R n)
theorem ex8X_def (R : Type*) [Semiring R] (n : ℕ) :
    ex8X R n = kantorInl R (Ex4Space R) (ex4X R n) := by rfl

/-- Odd basis vector `x̄_n = (0, ex4X R n)` in `Ex4Space R × Ex4Space R` (`n : ℕ`). -/
noncomputable def ex8BarX (R : Type*) [Semiring R] (n : ℕ) : Ex4Space R × Ex4Space R :=
  kantorBar R (Ex4Space R) (ex4X R n)
theorem ex8BarX_def (R : Type*) [Semiring R] (n : ℕ) :
    ex8BarX R n = kantorBar R (Ex4Space R) (ex4X R n) := by rfl

@[simp, grind =] theorem ex8X_fst (R : Type*) [Semiring R] (n : ℕ) :
    (ex8X R n).1 = ex4X R n := by simp [ex8X_def]
@[simp, grind =] theorem ex8X_snd (R : Type*) [Semiring R] (n : ℕ) :
    (ex8X R n).2 = 0 := by simp [ex8X_def]
@[simp, grind =] theorem ex8BarX_fst (R : Type*) [Semiring R] (n : ℕ) :
    (ex8BarX R n).1 = 0 := by simp [ex8BarX_def]
@[simp, grind =] theorem ex8BarX_snd (R : Type*) [Semiring R] (n : ℕ) :
    (ex8BarX R n).2 = ex4X R n := by simp [ex8BarX_def]

/-- Every even basis vector `ex8X R n` is nonzero when `R` is nontrivial. -/
theorem ex8X_ne_zero (R : Type*) [Semiring R] [Nontrivial R] (n : ℕ) : ex8X R n ≠ 0 := by
  rw [ex8X_def, ne_eq, kantorInl_eq_zero_iff]; exact ex4X_ne_zero R n
/-- Every odd basis vector `ex8BarX R n` is nonzero when `R` is nontrivial. -/
theorem ex8BarX_ne_zero (R : Type*) [Semiring R] [Nontrivial R] (n : ℕ) : ex8BarX R n ≠ 0 := by
  rw [ex8BarX_def, ne_eq, kantorBar_eq_zero_iff]; exact ex4X_ne_zero R n
/-- Every `ex8X R n` lies in the even component `ex8Grading R 0`. -/
theorem ex8X_mem_zero (R : Type*) [Semiring R] (n : ℕ) : ex8X R n ∈ ex8Grading R 0 := by
  rw [ex8Grading_def, ex8X_def]; exact kantorInl_mem_prodGrading_zero _
/-- Every `ex8BarX R n` lies in the odd component `ex8Grading R 1`. -/
theorem ex8BarX_mem_one (R : Type*) [Semiring R] (n : ℕ) : ex8BarX R n ∈ ex8Grading R 1 := by
  rw [ex8Grading_def, ex8BarX_def]; exact kantorBar_mem_prodGrading_one _

/-- Kantor comultiplication `Δ_J` on `Ex4Space R × Ex4Space R` induced by
`(ex4Comul R, ex4Coderiv R)`. -/
noncomputable def ex8Comul (R : Type*) [CommRing R] :
    (Ex4Space R × Ex4Space R) →ₗ[R] (Ex4Space R × Ex4Space R) ⊗[R] (Ex4Space R × Ex4Space R) :=
  kantorComul (ex4Comul R) (ex4Coderiv R)
theorem ex8Comul_def (R : Type*) [CommRing R] :
    ex8Comul R = kantorComul (ex4Comul R) (ex4Coderiv R) := by rfl

/-- `(Ex4Space R × Ex4Space R, ex8Grading R, ex8Comul R)` is a Jordan supercoalgebra. -/
theorem ex8_isJordanSupercoalgebra (R : Type*) [CommRing R] :
    IsJordanSupercoalgebra (ex8Grading R) (ex8Comul R) := by
  obtain ⟨ha, hc, hd⟩ := ex4_diffCoalgebra R
  rw [ex8Grading_def, ex8Comul_def]; exact (prop5_kantor_jordanSupercoalgebra ha hc hd).1

private lemma kantorComul_inl_of_cocomm {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    {Δ : C →ₗ[R] C ⊗[R] C} (hc : IsCocommutative Δ) (d : C →ₗ[R] C) (c : C) :
    kantorComul Δ d (kantorInl R C c) =
      TensorProduct.map (kantorInl R C) (kantorInl R C) (Δ c) +
        TensorProduct.map (kantorBar R C) (kantorBar R C) (lieComul Δ d c) := by
  have h1 : TensorProduct.map (kantorBar R C) (kantorBar R C ∘ₗ d) =
      TensorProduct.map (kantorBar R C) (kantorBar R C) ∘ₗ d.lTensor C :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have h2 : TensorProduct.map (kantorBar R C ∘ₗ d) (kantorBar R C) ∘ₗ
        (TensorProduct.comm R C C).toLinearMap =
      TensorProduct.map (kantorBar R C) (kantorBar R C) ∘ₗ
        (TensorProduct.comm R C C).toLinearMap ∘ₗ d.lTensor C :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have he1 := congr($h1 (Δ c)); have he2 := congr($h2 (Δ c))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, (isCocommutative_iff Δ).mp hc c] at he1 he2
  rw [kantorComul_inl, add_sub_assoc, he1, he2, ← map_sub, ← lieComul_apply]

/-- Explicit coproduct formula `Δ_J(x_n) = ∑_{i=0}^n x_i ⊗ x_{n-i} +
∑_{i=0}^{n+1} (n + 1 - 2i) x̄_i ⊗ x̄_{n+1-i}` for `ex8Comul R`. -/
@[simp, grind =] theorem ex8Comul_x (R : Type*) [CommRing R] (n : ℕ) :
    ex8Comul R (ex8X R n) =
      (∑ i ∈ Finset.range (n + 1), ex8X R i ⊗ₜ[R] ex8X R (n - i)) +
        ∑ i ∈ Finset.range (n + 2),
          (((n + 1 : ℤ) - 2 * (i : ℤ) : ℤ) : R) • (ex8BarX R i ⊗ₜ[R] ex8BarX R (n + 1 - i)) := by
  rw [ex8Comul_def, ex8X_def,
    kantorComul_inl_of_cocomm (ex4_diffCoalgebra R).2.1 (ex4Coderiv R) (ex4X R n),
    ← ex6Comul_def, ex4Comul_x, ex6Comul_x, map_sum, map_sum]
  simp only [TensorProduct.map_tmul, map_smul, ← ex8X_def, ← ex8BarX_def]

/-- Explicit coproduct formula `Δ_J(x̄_n) = ∑_{i=0}^n (x̄_i ⊗ x_{n-i} + x_i ⊗ x̄_{n-i})` for
`ex8Comul R`. -/
@[simp, grind =] theorem ex8Comul_barX (R : Type*) [CommRing R] (n : ℕ) :
    ex8Comul R (ex8BarX R n) =
      ∑ i ∈ Finset.range (n + 1),
        (ex8BarX R i ⊗ₜ[R] ex8X R (n - i) + ex8X R i ⊗ₜ[R] ex8BarX R (n - i)) := by
  rw [ex8Comul_def, ex8BarX_def, kantorComul_bar, ex4Comul_x, map_sum, map_sum,
    ← Finset.sum_add_distrib]
  simp only [TensorProduct.map_tmul, ← ex8X_def, ← ex8BarX_def]

end Example8

/-! ### 2. Graded-dual identification with `J(F[X], ∂)` and simplicity of `J(F[X], ∂)` -/

section GradedDualAndKantorPoly

private def submoduleBilinear {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]
    (M₁ M₂ M₃ : Submodule F A) (B : A →ₗ[F] A →ₗ[F] A) (hB : ∀ x ∈ M₁, ∀ y ∈ M₂, B x y ∈ M₃) :
    M₁ →ₗ[F] M₂ →ₗ[F] M₃ where
  toFun u := { toFun := fun v ↦ ⟨B u.1 v.1, hB u.1 u.2 v.1 v.2⟩
               map_add' := fun _ _ ↦ Subtype.ext (map_add (B u.1) _ _)
               map_smul' := fun _ _ ↦ Subtype.ext (map_smul (B u.1) _ _) }
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (LinearMap.map_add₂ B _ _ _)
  map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext (LinearMap.map_smul₂ B _ _ _)

/-- Bounded-below `ℤ`-grading on `Superalgebra.KantorDouble F (Polynomial F) Polynomial.derivative`
with `deg(inl X^n) = 2n`, `deg(bar X^n) = 2n - 1`, and `⊥` below `-1`. -/
noncomputable def KantorPolyGrade (F : Type*) [CommRing F] (k : ℤ) :
    Submodule F (Superalgebra.KantorDouble F (Polynomial F) Polynomial.derivative) :=
  if k % 2 = 0 then
    (PolyGrade F (k / 2)).map (Superalgebra.KantorDouble.inl Polynomial.derivative)
  else
    (PolyGrade F ((k + 1) / 2)).map (Superalgebra.KantorDouble.bar Polynomial.derivative)

theorem kantorPolyGrade_def (F : Type*) [CommRing F] (k : ℤ) :
    KantorPolyGrade F k =
      if k % 2 = 0 then
        (PolyGrade F (k / 2)).map (Superalgebra.KantorDouble.inl Polynomial.derivative)
      else
        (PolyGrade F ((k + 1) / 2)).map
          (Superalgebra.KantorDouble.bar Polynomial.derivative) := by rfl

@[simp, grind =] theorem kantorPolyGrade_of_lt (F : Type*) [CommRing F] {k : ℤ} (hk : k < -1) :
    KantorPolyGrade F k = ⊥ := by
  rw [kantorPolyGrade_def]; split_ifs with h <;>
    rw [polyGrade_of_neg F (by omega), Submodule.map_bot]

@[simp, grind =] theorem kantorPolyGrade_two_mul (F : Type*) [CommRing F] (i : ℤ) :
    KantorPolyGrade F (2 * i) =
      (PolyGrade F i).map (Superalgebra.KantorDouble.inl Polynomial.derivative) := by
  rw [kantorPolyGrade_def, ite_true_eq (by omega), show 2 * i / 2 = i by omega]

@[simp, grind =] theorem kantorPolyGrade_two_mul_sub_one (F : Type*) [CommRing F] (i : ℤ) :
    KantorPolyGrade F (2 * i - 1) =
      (PolyGrade F i).map (Superalgebra.KantorDouble.bar Polynomial.derivative) := by
  rw [kantorPolyGrade_def, ite_false_eq (by omega), show (2 * i - 1 + 1) / 2 = i by omega]

/-- Every homogeneous component `KantorPolyGrade F k` with `k < -1` is trivial. -/
theorem kantorPolyGradeLow (F : Type*) [CommRing F] :
    ∀ k < (-1 : ℤ), Subsingleton (KantorPolyGrade F k) :=
  fun k hk ↦ ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| by
    rw [kantorPolyGrade_of_lt F hk] at hx hy; simp_all⟩

/-- Every homogeneous component `KantorPolyGrade F k` with `k ≥ -1` is finite over `F`. -/
theorem kantorPolyGradeFin (F : Type*) [CommRing F] :
    ∀ k ≥ (-1 : ℤ), Module.Finite F (KantorPolyGrade F k) := fun k hk ↦ by
  by_cases h : k % 2 = 0
  · rw [show k = 2 * (k / 2) by omega, kantorPolyGrade_two_mul]
    have _ := polyGradeFin F (k / 2) (by omega)
    exact @Module.Finite.map F (Polynomial F) _ _ _ _ _ _ (PolyGrade F (k / 2)) _
      (Superalgebra.KantorDouble.inl Polynomial.derivative)
  · rw [show k = 2 * ((k + 1) / 2) - 1 by omega, kantorPolyGrade_two_mul_sub_one]
    have _ := polyGradeFin F ((k + 1) / 2) (by omega)
    exact @Module.Finite.map F (Polynomial F) _ _ _ _ _ _ (PolyGrade F ((k + 1) / 2)) _
      (Superalgebra.KantorDouble.bar Polynomial.derivative)

/-- Homogeneous degree-`0` Kantor multiplication on `KantorPolyGrade F`. -/
noncomputable def kantorPolyGradedMul (F : Type*) [CommRing F] (p q : ℤ) :
    KantorPolyGrade F p →ₗ[F] KantorPolyGrade F q →ₗ[F] KantorPolyGrade F (p + q) :=
  submoduleBilinear (KantorPolyGrade F p) (KantorPolyGrade F q) (KantorPolyGrade F (p + q))
    (LinearMap.mul F (Superalgebra.KantorDouble F (Polynomial F) Polynomial.derivative))
    fun x hx y hy ↦ by
      let D : Polynomial F →ₗ[F] Polynomial F := Polynomial.derivative
      by_cases hp : p % 2 = 0 <;> by_cases hq : q % 2 = 0
      · rw [show p = 2 * (p / 2) by omega, kantorPolyGrade_two_mul] at hx
        rw [show q = 2 * (q / 2) by omega, kantorPolyGrade_two_mul] at hy
        rw [show p + q = 2 * (p / 2 + q / 2) by omega, kantorPolyGrade_two_mul]
        rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
        have hm := (polyGradedMul F (p / 2) (q / 2) ⟨u, hu⟩ ⟨v, hv⟩).2
        rw [polyGradedMul_val] at hm; exact ⟨u * v, hm, by simp⟩
      · rw [show p = 2 * (p / 2) by omega, kantorPolyGrade_two_mul] at hx
        rw [show q = 2 * ((q + 1) / 2) - 1 by omega, kantorPolyGrade_two_mul_sub_one] at hy
        rw [show p + q = 2 * (p / 2 + (q + 1) / 2) - 1 by omega, kantorPolyGrade_two_mul_sub_one]
        rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
        have hm := (polyGradedMul F (p / 2) ((q + 1) / 2) ⟨u, hu⟩ ⟨v, hv⟩).2
        rw [polyGradedMul_val] at hm; exact ⟨u * v, hm, by simp⟩
      · rw [show p = 2 * ((p + 1) / 2) - 1 by omega, kantorPolyGrade_two_mul_sub_one] at hx
        rw [show q = 2 * (q / 2) by omega, kantorPolyGrade_two_mul] at hy
        rw [show p + q = 2 * ((p + 1) / 2 + q / 2) - 1 by omega, kantorPolyGrade_two_mul_sub_one]
        rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
        have hm := (polyGradedMul F ((p + 1) / 2) (q / 2) ⟨u, hu⟩ ⟨v, hv⟩).2
        rw [polyGradedMul_val] at hm; exact ⟨u * v, hm, by simp⟩
      · let a := (p + 1) / 2; let b := (q + 1) / 2
        rw [show p = 2 * a - 1 by omega, kantorPolyGrade_two_mul_sub_one] at hx
        rw [show q = 2 * b - 1 by omega, kantorPolyGrade_two_mul_sub_one] at hy
        rw [show p + q = 2 * (a + (b + (-1))) by omega, kantorPolyGrade_two_mul]
        rcases hx with ⟨u, hu, rfl⟩; rcases hy with ⟨v, hv, rfl⟩
        have h1 : u * D v ∈ PolyGrade F (a + (b + (-1))) := by
          simpa only [polyGradedMul_val, polyGradedDeriv_val] using
            (polyGradedMul F a (b + (-1)) ⟨u, hu⟩ (polyGradedDeriv F b ⟨v, hv⟩)).2
        have h2 : D u * v ∈ PolyGrade F (a + (b + (-1))) := by
          rw [show a + (b + (-1)) = a + (-1) + b by omega]
          simpa only [polyGradedMul_val, polyGradedDeriv_val] using
            (polyGradedMul F (a + (-1)) b (polyGradedDeriv F a ⟨u, hu⟩) ⟨v, hv⟩).2
        exact ⟨u * D v - D u * v, Submodule.sub_mem _ h1 h2, by simp [D]⟩

theorem kantorPolyGradedMul_def (F : Type*) [CommRing F] (p q : ℤ) :
    ∀ u v, (kantorPolyGradedMul F p q u v).1 = u.1 * v.1 := fun _ _ ↦ rfl
@[simp, grind =] theorem kantorPolyGradedMul_val (F : Type*) [CommRing F] (p q : ℤ)
    (u : KantorPolyGrade F p) (v : KantorPolyGrade F q) :
    (kantorPolyGradedMul F p q u v).1 = u.1 * v.1 := by rfl

/-- Dual coordinate functional on `KantorPolyGrade F (2 * n)` extracting the even `X^n`
coefficient. -/
noncomputable def kantorPolyEvenDual (F : Type*) [CommRing F] (n : ℕ) :
    Module.Dual F (KantorPolyGrade F (2 * (n : ℤ))) :=
  (Polynomial.lcoeff F n).comp <| (LinearMap.fst F (Polynomial F) (Polynomial F)).comp <|
    (Superalgebra.KantorDouble.linearEquivProd Polynomial.derivative).toLinearMap.comp
      (KantorPolyGrade F (2 * (n : ℤ))).subtype
theorem kantorPolyEvenDual_def (F : Type*) [CommRing F] (n : ℕ) :
    kantorPolyEvenDual F n = (Polynomial.lcoeff F n).comp
      ((LinearMap.fst F (Polynomial F) (Polynomial F)).comp
        ((Superalgebra.KantorDouble.linearEquivProd Polynomial.derivative).toLinearMap.comp
          (KantorPolyGrade F (2 * (n : ℤ))).subtype)) := by rfl
@[simp, grind =] theorem kantorPolyEvenDual_apply (F : Type*) [CommRing F] (n : ℕ)
    (u : KantorPolyGrade F (2 * (n : ℤ))) :
    kantorPolyEvenDual F n u = u.1.even.coeff n := by simp [kantorPolyEvenDual_def]

/-- Dual coordinate functional on `KantorPolyGrade F (2 * n - 1)` extracting the odd `X^n`
coefficient. -/
noncomputable def kantorPolyOddDual (F : Type*) [CommRing F] (n : ℕ) :
    Module.Dual F (KantorPolyGrade F (2 * (n : ℤ) - 1)) :=
  (Polynomial.lcoeff F n).comp <| (LinearMap.snd F (Polynomial F) (Polynomial F)).comp <|
    (Superalgebra.KantorDouble.linearEquivProd Polynomial.derivative).toLinearMap.comp
      (KantorPolyGrade F (2 * (n : ℤ) - 1)).subtype
theorem kantorPolyOddDual_def (F : Type*) [CommRing F] (n : ℕ) :
    kantorPolyOddDual F n = (Polynomial.lcoeff F n).comp
      ((LinearMap.snd F (Polynomial F) (Polynomial F)).comp
        ((Superalgebra.KantorDouble.linearEquivProd Polynomial.derivative).toLinearMap.comp
          (KantorPolyGrade F (2 * (n : ℤ) - 1)).subtype)) := by rfl
@[simp, grind =] theorem kantorPolyOddDual_apply (F : Type*) [CommRing F] (n : ℕ)
    (u : KantorPolyGrade F (2 * (n : ℤ) - 1)) :
    kantorPolyOddDual F n u = u.1.odd.coeff n := by simp [kantorPolyOddDual_def]

private noncomputable def kantorPolyBasis (F : Type*) [CommRing F] {k : ℤ} (hk : -1 ≤ k) :
    KantorPolyGrade F k :=
  if h : k % 2 = 0 then
    ⟨Superalgebra.KantorDouble.inl Polynomial.derivative (Polynomial.X ^ (k / 2).toNat), by
      rw [kantorPolyGrade_def, ite_true_eq h]
      exact ⟨_, by rw [polyGrade_of_nonneg F (by omega)]; exact
        ⟨1, Polynomial.monomial_one_right_eq_X_pow _⟩, rfl⟩⟩
  else
    ⟨Superalgebra.KantorDouble.bar Polynomial.derivative (Polynomial.X ^ ((k + 1) / 2).toNat), by
      rw [kantorPolyGrade_def, ite_false_eq h]
      exact ⟨_, by rw [polyGrade_of_nonneg F (by omega)]; exact
        ⟨1, Polynomial.monomial_one_right_eq_X_pow _⟩, rfl⟩⟩

private lemma kantorPolyBasis_val_even (F : Type*) [CommRing F] {k : ℤ} (hk : -1 ≤ k)
    (h : k % 2 = 0) : (kantorPolyBasis F hk).1 =
      Superalgebra.KantorDouble.inl Polynomial.derivative (Polynomial.X ^ (k / 2).toNat) := by
  rw [kantorPolyBasis, dite_true_eq h]
private lemma kantorPolyBasis_val_odd (F : Type*) [CommRing F] {k : ℤ} (hk : -1 ≤ k)
    (h : ¬ k % 2 = 0) : (kantorPolyBasis F hk).1 =
      Superalgebra.KantorDouble.bar Polynomial.derivative (Polynomial.X ^ ((k + 1) / 2).toNat) := by
  rw [kantorPolyBasis, dite_false_eq h]

private def kantorPolyCoeff (F : Type*) [CommRing F] {k : ℤ} (u : KantorPolyGrade F k) : F :=
  if k % 2 = 0 then u.1.even.coeff (k / 2).toNat else u.1.odd.coeff ((k + 1) / 2).toNat

private lemma kantorPolyGrade_eq_coeff_smul {F : Type*} [CommRing F] {k : ℤ} (hk : -1 ≤ k)
    (u : KantorPolyGrade F k) : u = kantorPolyCoeff F u • kantorPolyBasis F hk := by
  rcases u with ⟨x, hx⟩; rw [kantorPolyGrade_def] at hx
  by_cases h : k % 2 = 0
  · rw [ite_true_eq h, polyGrade_of_nonneg F (by omega)] at hx
    rcases hx with ⟨_, ⟨c, rfl⟩, rfl⟩; ext1
    rw [SetLike.val_smul, kantorPolyBasis_val_even F hk h, kantorPolyCoeff, ite_true_eq h]
    simp [← Polynomial.smul_X_eq_monomial]
  · rw [ite_false_eq h, polyGrade_of_nonneg F (by omega)] at hx
    rcases hx with ⟨_, ⟨c, rfl⟩, rfl⟩; ext1
    rw [SetLike.val_smul, kantorPolyBasis_val_odd F hk h, kantorPolyCoeff, ite_false_eq h]
    simp [← Polynomial.smul_X_eq_monomial]

private lemma ex8_hom_ext {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {φ ψ : (Ex4Space R × Ex4Space R) →ₗ[R] M} (hx : ∀ n : ℕ, φ (ex8X R n) = ψ (ex8X R n))
    (hbar : ∀ n : ℕ, φ (ex8BarX R n) = ψ (ex8BarX R n)) : φ = ψ := by
  have h1 : φ ∘ₗ kantorInl R (Ex4Space R) = ψ ∘ₗ kantorInl R (Ex4Space R) :=
    Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring (by simpa [ex8X_def, ex4X_def] using hx n)
  have h2 : φ ∘ₗ kantorBar R (Ex4Space R) = ψ ∘ₗ kantorBar R (Ex4Space R) :=
    Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring (by simpa [ex8BarX_def, ex4X_def] using hbar n)
  exact LinearMap.ext fun p ↦ by
    rw [← kantorInl_add_kantorBar (R := R) p, map_add, map_add]
    exact congrArg₂ (· + ·) (LinearMap.congr_fun h1 p.1) (LinearMap.congr_fun h2 p.2)

/-- Canonical `F`-linear equivalence `(Ex4Space F × Ex4Space F) ≃ₗ[F]
GradedDualSpace F (KantorPolyGrade F)`. -/
noncomputable def ex8GradedDualEquiv (F : Type*) [CommRing F] :
    (Ex4Space F × Ex4Space F) ≃ₗ[F] GradedDualSpace F (fun k ↦ KantorPolyGrade F k) := by
  classical
  let fwd : (Ex4Space F × Ex4Space F) →ₗ[F] GradedDualSpace F (fun k ↦ KantorPolyGrade F k) :=
    LinearMap.coprod
      (Finsupp.linearCombination F fun n : ℕ ↦
        DirectSum.lof F ℤ (fun k ↦ Module.Dual F (KantorPolyGrade F k)) (2 * (n : ℤ))
          (kantorPolyEvenDual F n))
      (Finsupp.linearCombination F fun n : ℕ ↦
        DirectSum.lof F ℤ (fun k ↦ Module.Dual F (KantorPolyGrade F k)) (2 * (n : ℤ) - 1)
          (kantorPolyOddDual F n))
  refine LinearEquiv.ofLinearMap fwd
    (DirectSum.toModule F ℤ (Ex4Space F × Ex4Space F) fun k : ℤ ↦
      if hk : -1 ≤ k then
        LinearMap.toSpanSingleton F (Ex4Space F × Ex4Space F)
          (if k % 2 = 0 then ex8X F (k / 2).toNat else ex8BarX F ((k + 1) / 2).toNat) ∘ₗ
          Module.Dual.eval F (KantorPolyGrade F k) (kantorPolyBasis F hk)
      else 0)
    (DirectSum.linearMap_ext F fun k ↦ LinearMap.ext fun φ ↦ ?_)
    (ex8_hom_ext (fun n ↦ ?_) (fun n ↦ ?_))
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.toModule_lof]
    by_cases hk : -1 ≤ k
    · rw [dite_true_eq hk]
      by_cases h : k % 2 = 0
      · let n := (k / 2).toNat
        have hcast : ∀ (m : ℤ) (hm : m = 2 * (n : ℤ)) (hm1 : -1 ≤ m)
            (ψ : Module.Dual F (KantorPolyGrade F m)),
            fwd (ψ (kantorPolyBasis F hm1) • ex8X F n) =
              DirectSum.lof F ℤ (fun i ↦ Module.Dual F (KantorPolyGrade F i)) m ψ := by
          rintro _ rfl hm1 ψ
          have h1 : fwd (ex8X F n) =
              DirectSum.lof F ℤ (fun i ↦ Module.Dual F (KantorPolyGrade F i)) (2 * (n : ℤ))
                (kantorPolyEvenDual F n) := by
            simp [fwd, ex8X_def, ex4X_def]
          rw [map_smul, h1, ← map_smul]; congr 1
          exact LinearMap.ext fun u ↦ by
            have hu := congrArg ψ (kantorPolyGrade_eq_coeff_smul hm1 u)
            rw [map_smul, smul_eq_mul] at hu
            simp only [LinearMap.smul_apply, smul_eq_mul, kantorPolyEvenDual_apply]
            have hc : u.1.even.coeff n = kantorPolyCoeff F u := by
              rw [kantorPolyCoeff, ite_true_eq (by omega : 2 * (n : ℤ) % 2 = 0),
                show (2 * (n : ℤ) / 2).toNat = n by omega]
            rw [hc, mul_comm, ← hu]
        rw [LinearMap.comp_apply, Module.Dual.eval_apply, LinearMap.toSpanSingleton_apply,
          ite_true_eq h]
        exact hcast k (by omega) hk φ
      · let n := ((k + 1) / 2).toNat
        have hcast : ∀ (m : ℤ) (hm : m = 2 * (n : ℤ) - 1) (hm1 : -1 ≤ m)
            (ψ : Module.Dual F (KantorPolyGrade F m)),
            fwd (ψ (kantorPolyBasis F hm1) • ex8BarX F n) =
              DirectSum.lof F ℤ (fun i ↦ Module.Dual F (KantorPolyGrade F i)) m ψ := by
          rintro _ rfl hm1 ψ
          have h1 : fwd (ex8BarX F n) =
              DirectSum.lof F ℤ (fun i ↦ Module.Dual F (KantorPolyGrade F i)) (2 * (n : ℤ) - 1)
                (kantorPolyOddDual F n) := by
            simp [fwd, ex8BarX_def, ex4X_def]
          rw [map_smul, h1, ← map_smul]; congr 1
          exact LinearMap.ext fun u ↦ by
            have hu := congrArg ψ (kantorPolyGrade_eq_coeff_smul hm1 u)
            rw [map_smul, smul_eq_mul] at hu
            simp only [LinearMap.smul_apply, smul_eq_mul, kantorPolyOddDual_apply]
            have hc : u.1.odd.coeff n = kantorPolyCoeff F u := by
              rw [kantorPolyCoeff, ite_false_eq (by omega : ¬ (2 * (n : ℤ) - 1) % 2 = 0),
                show ((2 * (n : ℤ) - 1 + 1) / 2).toNat = n by omega]
            rw [hc, mul_comm, ← hu]
        rw [LinearMap.comp_apply, Module.Dual.eval_apply, LinearMap.toSpanSingleton_apply,
          ite_false_eq h]
        exact hcast k (by omega) hk φ
    · rw [dite_false_eq hk, LinearMap.zero_apply, map_zero]
      have := kantorPolyGradeLow F k (lt_of_not_ge hk)
      have hφ : φ = 0 := LinearMap.ext fun u ↦ by rw [Subsingleton.elim u 0]; simp
      simp [hφ]
  · have hk : -1 ≤ 2 * (n : ℤ) := by omega
    have he : 2 * (n : ℤ) % 2 = 0 := by omega
    simp only [fwd, LinearMap.comp_apply, LinearMap.id_apply, ex8X_def, coprod_kantorInl, ex4X_def,
      Finsupp.linearCombination_single, one_smul, DirectSum.toModule_lof, dite_true_eq hk,
      ite_true_eq he, LinearMap.toSpanSingleton_apply, Module.Dual.eval_apply,
      kantorPolyEvenDual_apply, kantorPolyBasis_val_even F hk he,
      show (2 * (n : ℤ) / 2).toNat = n by omega]
    simp [← ex8X_def, ← ex4X_def]
  · have hk : -1 ≤ 2 * (n : ℤ) - 1 := by omega
    have ho : ¬ (2 * (n : ℤ) - 1) % 2 = 0 := by omega
    simp only [fwd, LinearMap.comp_apply, LinearMap.id_apply, ex8BarX_def, coprod_kantorBar,
      ex4X_def, Finsupp.linearCombination_single, one_smul, DirectSum.toModule_lof, dite_true_eq hk,
      ite_false_eq ho, LinearMap.toSpanSingleton_apply, Module.Dual.eval_apply,
      kantorPolyOddDual_apply, kantorPolyBasis_val_odd F hk ho,
      show ((2 * (n : ℤ) - 1 + 1) / 2).toNat = n by omega]
    simp [← ex8BarX_def, ← ex4X_def]

@[simp, grind =] theorem ex8GradedDualEquiv_x (F : Type*) [CommRing F] (n : ℕ) :
    ex8GradedDualEquiv F (ex8X F n) =
      DirectSum.lof F ℤ (fun k ↦ Module.Dual F (KantorPolyGrade F k)) (2 * (n : ℤ))
        (kantorPolyEvenDual F n) := by simp [ex8GradedDualEquiv, ex8X_def, ex4X_def]

@[simp, grind =] theorem ex8GradedDualEquiv_barX (F : Type*) [CommRing F] (n : ℕ) :
    ex8GradedDualEquiv F (ex8BarX F n) =
      DirectSum.lof F ℤ (fun k ↦ Module.Dual F (KantorPolyGrade F k)) (2 * (n : ℤ) - 1)
        (kantorPolyOddDual F n) := by simp [ex8GradedDualEquiv, ex8BarX_def, ex4X_def]

private lemma gradedDualEval_smul_arg {R : Type*} [CommSemiring R] {A : ℤ → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)] (i : ℤ) (r : R) (x : A i) :
    gradedDualEval R A i (r • x) = r • gradedDualEval R A i x :=
  DirectSum.linearMap_ext R fun k ↦ LinearMap.ext fun φ ↦ by
    by_cases hki : k = i; · subst hki; simp
    simp [gradedDualEval_lof_ne hki]

private lemma gradedDualEval_zero_arg {R : Type*} [CommSemiring R] {A : ℤ → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)] (i : ℤ) :
    gradedDualEval R A i 0 = 0 := by
  simpa using gradedDualEval_smul_arg (R := R) (A := A) i 0 0

private lemma eval_kantorPolyBasis_x {F : Type*} [CommRing F] {p : ℤ} (hp : -1 ≤ p) (i : ℕ) :
    gradedDualEval F (fun k ↦ KantorPolyGrade F k) p (kantorPolyBasis F hp)
        ((ex8GradedDualEquiv F).toLinearMap (ex8X F i)) = if p = 2 * (i : ℤ) then 1 else 0 := by
  change gradedDualEval F (fun k ↦ KantorPolyGrade F k) p (kantorPolyBasis F hp)
      (ex8GradedDualEquiv F (ex8X F i)) = _
  rw [ex8GradedDualEquiv_x]
  by_cases hpi : p = 2 * (i : ℤ)
  · subst hpi; rw [ite_true_eq rfl, gradedDualEval_lof_same, kantorPolyEvenDual_apply,
      kantorPolyBasis_val_even F hp (by omega), show (2 * (i : ℤ) / 2).toNat = i by omega]; simp
  · simp [hpi, gradedDualEval_lof_ne (Ne.symm hpi)]

private lemma eval_kantorPolyBasis_barX {F : Type*} [CommRing F] {p : ℤ} (hp : -1 ≤ p) (i : ℕ) :
    gradedDualEval F (fun k ↦ KantorPolyGrade F k) p (kantorPolyBasis F hp)
        ((ex8GradedDualEquiv F).toLinearMap (ex8BarX F i)) =
      if p = 2 * (i : ℤ) - 1 then 1 else 0 := by
  change gradedDualEval F (fun k ↦ KantorPolyGrade F k) p (kantorPolyBasis F hp)
      (ex8GradedDualEquiv F (ex8BarX F i)) = _
  rw [ex8GradedDualEquiv_barX]
  by_cases hpi : p = 2 * (i : ℤ) - 1
  · subst hpi; rw [ite_true_eq rfl, gradedDualEval_lof_same, kantorPolyOddDual_apply,
      kantorPolyBasis_val_odd F hp (by omega), show ((2 * (i : ℤ) - 1 + 1) / 2).toNat = i by omega]
    simp
  · simp [hpi, gradedDualEval_lof_ne (Ne.symm hpi)]

private lemma sum_range_ite_mul_ite {F : Type*} [Semiring F] (N : ℕ) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] (κ : ℕ → F) {a : ℕ} (ha : a < N)
    (hP : ∀ i < N, P i ↔ i = a) (hQ : Q a) :
    (∑ i ∈ Finset.range N, κ i * ((if P i then (1 : F) else 0) * if Q i then 1 else 0)) = κ a := by
  have ht : ∀ i ∈ Finset.range N,
      κ i * ((if P i then (1 : F) else 0) * if Q i then 1 else 0) =
        if i = a then κ a else 0 := fun i hi ↦ by
    have hiN := Finset.mem_range.mp hi
    by_cases hia : i = a
    · subst hia; simp [(hP i hiN).mpr rfl, hQ]
    · simp [hia, mt (hP i hiN).mp hia]
  rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq', ite_true_eq (Finset.mem_range.mpr ha)]

private lemma ex8GradedDualEquiv_comul_x {F : Type*} [Field F] (n : ℕ) (p q : ℤ)
    (hp : -1 ≤ p) (hq : -1 ≤ q) :
    rho2 F _ (gradedDualEval F _ p (kantorPolyBasis F hp) ⊗ₜ[F]
        gradedDualEval F _ q (kantorPolyBasis F hq))
      (TensorProduct.map (ex8GradedDualEquiv F).toLinearMap (ex8GradedDualEquiv F).toLinearMap
        (ex8Comul F (ex8X F n))) =
    rho2 F _ (gradedDualEval F _ p (kantorPolyBasis F hp) ⊗ₜ[F]
        gradedDualEval F _ q (kantorPolyBasis F hq))
      (gradedDualComul (kantorPolyGradedMul F) (-1) (kantorPolyGradeLow F)
        (kantorPolyGradeFin F) (ex8GradedDualEquiv F (ex8X F n))) := by
  simp only [ex8Comul_x, map_add, map_sum, map_smul, TensorProduct.map_tmul, rho2_tmul,
    eval_kantorPolyBasis_x, eval_kantorPolyBasis_barX, smul_eq_mul]
  rw [ex8GradedDualEquiv_x]
  by_cases hpq : p + q = 2 * (n : ℤ)
  · rw [rho2_gradedDualComul_lof_of_add_eq (kantorPolyGradedMul F) (-1)
      (kantorPolyGradeLow F) (kantorPolyGradeFin F) hpq]
    have hgen : ∀ (r : ℤ) (hr : p + q = r) (ψ : Module.Dual F (KantorPolyGrade F r)),
        (∀ w, ψ w = w.1.even.coeff n) →
        ψ (hr ▸ kantorPolyGradedMul F p q (kantorPolyBasis F hp) (kantorPolyBasis F hq)) =
          ((kantorPolyBasis F hp).1 * (kantorPolyBasis F hq).1).even.coeff n := by
      rintro _ rfl ψ hψ; exact hψ _
    rw [hgen (2 * (n : ℤ)) hpq (kantorPolyEvenDual F n) (kantorPolyEvenDual_apply F n)]
    by_cases hpe : p % 2 = 0
    · have hqe : q % 2 = 0 := by omega
      let a := (p / 2).toNat; let b := (q / 2).toNat
      have hs2 : (∑ i ∈ Finset.range (n + 2), (((n + 1 : ℤ) - 2 * (i : ℤ) : ℤ) : F) *
          ((if p = 2 * (i : ℤ) - 1 then (1 : F) else 0) *
            if q = 2 * ((n + 1 - i : ℕ) : ℤ) - 1 then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [show p ≠ 2 * (i : ℤ) - 1 by omega]
      have hs1 := sum_range_ite_mul_ite (n + 1) (fun i ↦ p = 2 * (i : ℤ))
        (fun i ↦ q = 2 * ((n - i : ℕ) : ℤ)) (fun _ ↦ (1 : F)) (a := a) (by omega)
        (fun i _ ↦ by omega) (by omega)
      simp only [one_mul] at hs1
      rw [hs1, hs2, add_zero, kantorPolyBasis_val_even F hp hpe,
        kantorPolyBasis_val_even F hq hqe]; simp [a, b, ← pow_add, show a + b = n by omega]
    · have hqo : ¬ q % 2 = 0 := by omega
      let a := ((p + 1) / 2).toNat; let b := ((q + 1) / 2).toNat
      have hs1 : (∑ i ∈ Finset.range (n + 1),
          (if p = 2 * (i : ℤ) then (1 : F) else 0) *
            if q = 2 * ((n - i : ℕ) : ℤ) then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [show p ≠ 2 * (i : ℤ) by omega]
      have hs2 := sum_range_ite_mul_ite (n + 2) (fun i ↦ p = 2 * (i : ℤ) - 1)
        (fun i ↦ q = 2 * ((n + 1 - i : ℕ) : ℤ) - 1)
        (fun i ↦ (((n + 1 : ℤ) - 2 * (i : ℤ) : ℤ) : F)) (a := a) (by omega)
        (fun i _ ↦ by omega) (by omega)
      rw [hs1, zero_add, hs2, kantorPolyBasis_val_odd F hp hpe, kantorPolyBasis_val_odd F hq hqo]
      have hgd := congrArg GelfandDorfman.toGelfandDorfman
        (witt_lie_X_pow_of_add_eq_succ F (n := n) (i := a) (by omega))
      simp only [GelfandDorfman.toGelfandDorfman_lie, Polynomial.derivative'_apply, map_smul,
        GelfandDorfman.toGelfandDorfman_ofGelfandDorfman, show n + 1 - a = b by omega] at hgd
      rw [Superalgebra.KantorDouble.bar_mul_bar, Superalgebra.KantorDouble.inl_even,
        mul_comm (Polynomial.derivative (Polynomial.X ^ a)) (Polynomial.X ^ b), hgd,
        AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow_self, smul_eq_mul, mul_one]
  · rw [rho2_gradedDualComul_lof_of_add_ne (kantorPolyGradedMul F) (-1)
      (kantorPolyGradeLow F) (kantorPolyGradeFin F) hpq]
    have h1 : (∑ i ∈ Finset.range (n + 1), (if p = 2 * (i : ℤ) then (1 : F) else 0) *
        if q = 2 * ((n - i : ℕ) : ℤ) then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have _ := Finset.mem_range.mp hi
        by_cases hpi : p = 2 * (i : ℤ)
        · simp [hpi, show q ≠ 2 * ((n - i : ℕ) : ℤ) by omega]
        · simp [hpi]
    have h2 : (∑ i ∈ Finset.range (n + 2), (((n + 1 : ℤ) - 2 * (i : ℤ) : ℤ) : F) *
        ((if p = 2 * (i : ℤ) - 1 then (1 : F) else 0) *
          if q = 2 * ((n + 1 - i : ℕ) : ℤ) - 1 then 1 else 0)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have _ := Finset.mem_range.mp hi
        by_cases hpi : p = 2 * (i : ℤ) - 1
        · simp [hpi, show q ≠ 2 * ((n + 1 - i : ℕ) : ℤ) - 1 by omega]
        · simp [hpi]
    rw [h1, h2, add_zero]

private lemma ex8GradedDualEquiv_comul_barX {F : Type*} [Field F] (n : ℕ) (p q : ℤ)
    (hp : -1 ≤ p) (hq : -1 ≤ q) :
    rho2 F _ (gradedDualEval F _ p (kantorPolyBasis F hp) ⊗ₜ[F]
        gradedDualEval F _ q (kantorPolyBasis F hq))
      (TensorProduct.map (ex8GradedDualEquiv F).toLinearMap (ex8GradedDualEquiv F).toLinearMap
        (ex8Comul F (ex8BarX F n))) =
    rho2 F _ (gradedDualEval F _ p (kantorPolyBasis F hp) ⊗ₜ[F]
        gradedDualEval F _ q (kantorPolyBasis F hq))
      (gradedDualComul (kantorPolyGradedMul F) (-1) (kantorPolyGradeLow F)
        (kantorPolyGradeFin F) (ex8GradedDualEquiv F (ex8BarX F n))) := by
  simp only [ex8Comul_barX, map_sum, map_add, TensorProduct.map_tmul, rho2_tmul,
    eval_kantorPolyBasis_x, eval_kantorPolyBasis_barX, Finset.sum_add_distrib]
  rw [ex8GradedDualEquiv_barX]
  by_cases hpq : p + q = 2 * (n : ℤ) - 1
  · rw [rho2_gradedDualComul_lof_of_add_eq (kantorPolyGradedMul F) (-1)
      (kantorPolyGradeLow F) (kantorPolyGradeFin F) hpq]
    have hgen : ∀ (r : ℤ) (hr : p + q = r) (ψ : Module.Dual F (KantorPolyGrade F r)),
        (∀ w, ψ w = w.1.odd.coeff n) →
        ψ (hr ▸ kantorPolyGradedMul F p q (kantorPolyBasis F hp) (kantorPolyBasis F hq)) =
          ((kantorPolyBasis F hp).1 * (kantorPolyBasis F hq).1).odd.coeff n := by
      rintro _ rfl ψ hψ; exact hψ _
    rw [hgen (2 * (n : ℤ) - 1) hpq (kantorPolyOddDual F n) (kantorPolyOddDual_apply F n)]
    by_cases hpe : p % 2 = 0
    · have hqo : ¬ q % 2 = 0 := by omega
      let a := (p / 2).toNat; let b := ((q + 1) / 2).toNat
      have hs1 : (∑ i ∈ Finset.range (n + 1), (if p = 2 * (i : ℤ) - 1 then (1 : F) else 0) *
          if q = 2 * ((n - i : ℕ) : ℤ) then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [show p ≠ 2 * (i : ℤ) - 1 by omega]
      have hs2 := sum_range_ite_mul_ite (n + 1) (fun i ↦ p = 2 * (i : ℤ))
        (fun i ↦ q = 2 * ((n - i : ℕ) : ℤ) - 1) (fun _ ↦ (1 : F)) (a := a) (by omega)
        (fun i _ ↦ by omega) (by omega)
      simp only [one_mul] at hs2
      rw [hs1, hs2, zero_add, kantorPolyBasis_val_even F hp hpe, kantorPolyBasis_val_odd F hq hqo]
      simp [a, b, ← pow_add, show a + b = n by omega]
    · have hqe : q % 2 = 0 := by omega
      let a := ((p + 1) / 2).toNat; let b := (q / 2).toNat
      have hs1 := sum_range_ite_mul_ite (n + 1) (fun i ↦ p = 2 * (i : ℤ) - 1)
        (fun i ↦ q = 2 * ((n - i : ℕ) : ℤ)) (fun _ ↦ (1 : F)) (a := a) (by omega)
        (fun i _ ↦ by omega) (by omega)
      simp only [one_mul] at hs1
      have hs2 : (∑ i ∈ Finset.range (n + 1), (if p = 2 * (i : ℤ) then (1 : F) else 0) *
          if q = 2 * ((n - i : ℕ) : ℤ) - 1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [show p ≠ 2 * (i : ℤ) by omega]
      rw [hs1, hs2, add_zero, kantorPolyBasis_val_odd F hp hpe, kantorPolyBasis_val_even F hq hqe]
      simp [a, b, ← pow_add, show a + b = n by omega]
  · rw [rho2_gradedDualComul_lof_of_add_ne (kantorPolyGradedMul F) (-1)
      (kantorPolyGradeLow F) (kantorPolyGradeFin F) hpq]
    have h1 : (∑ i ∈ Finset.range (n + 1), (if p = 2 * (i : ℤ) - 1 then (1 : F) else 0) *
        if q = 2 * ((n - i : ℕ) : ℤ) then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have _ := Finset.mem_range.mp hi
        by_cases hpi : p = 2 * (i : ℤ) - 1
        · simp [hpi, show q ≠ 2 * ((n - i : ℕ) : ℤ) by omega]
        · simp [hpi]
    have h2 : (∑ i ∈ Finset.range (n + 1), (if p = 2 * (i : ℤ) then (1 : F) else 0) *
        if q = 2 * ((n - i : ℕ) : ℤ) - 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have _ := Finset.mem_range.mp hi
        by_cases hpi : p = 2 * (i : ℤ)
        · simp [hpi, show q ≠ 2 * ((n - i : ℕ) : ℤ) - 1 by omega]
        · simp [hpi]
    rw [h1, h2, add_zero]

private lemma gradedDual_tensor2_eq_of_kantorPolyBasis {F : Type*} [Field F]
    {s t : GradedDualSpace F (fun k ↦ KantorPolyGrade F k) ⊗[F]
      GradedDualSpace F (fun k ↦ KantorPolyGrade F k)}
    (h : ∀ (p q : ℤ) (hp : -1 ≤ p) (hq : -1 ≤ q),
      rho2 F _ (gradedDualEval F _ p (kantorPolyBasis F hp) ⊗ₜ[F]
        gradedDualEval F _ q (kantorPolyBasis F hq)) s =
      rho2 F _ (gradedDualEval F _ p (kantorPolyBasis F hp) ⊗ₜ[F]
        gradedDualEval F _ q (kantorPolyBasis F hq)) t) : s = t := by
  apply gradedDual_tensor2_eq_of_forall_eval (-1) (kantorPolyGradeLow F) (kantorPolyGradeFin F)
  intro p q u v
  by_cases hp : p < -1
  · have := kantorPolyGradeLow F p hp; rw [Subsingleton.elim u 0]; simp [gradedDualEval_zero_arg]
  by_cases hq : q < -1
  · have := kantorPolyGradeLow F q hq; rw [Subsingleton.elim v 0]; simp [gradedDualEval_zero_arg]
  have hp' : -1 ≤ p := le_of_not_gt hp; have hq' : -1 ≤ q := le_of_not_gt hq
  rw [kantorPolyGrade_eq_coeff_smul hp' u, kantorPolyGrade_eq_coeff_smul hq' v,
    gradedDualEval_smul_arg, gradedDualEval_smul_arg]
  simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply,
    smul_eq_mul, h p q hp' hq']

/-- `ex8GradedDualEquiv F` intertwines `ex8Comul F` with the graded-dual comultiplication of
`KantorPolyGrade F`. -/
theorem ex8GradedDualEquiv_comul (F : Type*) [Field F] (c : Ex4Space F × Ex4Space F) :
    TensorProduct.map (ex8GradedDualEquiv F).toLinearMap (ex8GradedDualEquiv F).toLinearMap
        (ex8Comul F c) =
      gradedDualComul (kantorPolyGradedMul F) (-1) (kantorPolyGradeLow F) (kantorPolyGradeFin F)
        (ex8GradedDualEquiv F c) := by
  have heq : TensorProduct.map (ex8GradedDualEquiv F).toLinearMap
        (ex8GradedDualEquiv F).toLinearMap ∘ₗ ex8Comul F =
      gradedDualComul (kantorPolyGradedMul F) (-1) (kantorPolyGradeLow F) (kantorPolyGradeFin F) ∘ₗ
        (ex8GradedDualEquiv F).toLinearMap :=
    ex8_hom_ext
      (fun n ↦ gradedDual_tensor2_eq_of_kantorPolyBasis (ex8GradedDualEquiv_comul_x n))
      (fun n ↦ gradedDual_tensor2_eq_of_kantorPolyBasis (ex8GradedDualEquiv_comul_barX n))
  exact congr($heq c)

/-- Over `[Field F] [CharZero F]`, the Kantor Jordan superalgebra
`J(F[X], ∂) = Superalgebra.KantorDouble F (Polynomial F) Polynomial.derivative` is simple: every
two-sided `F`-ideal `I` (homogeneous or not) equals `⊥` or `⊤`. -/
theorem kantorPoly_simple_superalgebra (F : Type*) [Field F] [CharZero F]
    (I : Submodule F (Superalgebra.KantorDouble F (Polynomial F) Polynomial.derivative))
    (hI : ∀ (x : Superalgebra.KantorDouble F (Polynomial F) Polynomial.derivative),
      ∀ y ∈ I, x * y ∈ I ∧ y * x ∈ I) :
    I = ⊥ ∨ I = ⊤ := by
  let D : Polynomial F →ₗ[F] Polynomial F := Polynomial.derivative
  have hbar_to_inl : ∀ {u : Polynomial F},
      Superalgebra.KantorDouble.bar D u ∈ I → Superalgebra.KantorDouble.inl D u ∈ I :=
    fun {u} hu ↦ by
      have hDu : Superalgebra.KantorDouble.inl D (D u) ∈ I := by
        simpa [D] using (hI (Superalgebra.KantorDouble.bar D 1) _ hu).1
      have hXDu : Superalgebra.KantorDouble.inl D (Polynomial.X * D u) ∈ I := by
        simpa [D] using (hI (Superalgebra.KantorDouble.inl D Polynomial.X) _ hDu).1
      have hsub : Superalgebra.KantorDouble.inl D (u - D u * Polynomial.X) ∈ I := by
        simpa [D] using (hI (Superalgebra.KantorDouble.bar D Polynomial.X) _ hu).2
      have hsum := I.add_mem hsub hXDu
      rwa [← map_add, mul_comm (D u) Polynomial.X, sub_add_cancel] at hsum
  have hmem_parts : ∀ {z : Superalgebra.KantorDouble F (Polynomial F) D}, z ∈ I →
      Superalgebra.KantorDouble.inl D z.even ∈ I ∧
        Superalgebra.KantorDouble.inl D z.odd ∈ I := fun {z} hz ↦ by
    have hsum : (2 : F) • Superalgebra.KantorDouble.bar D z.even ∈ I := by
      have h := I.add_mem (hI (Superalgebra.KantorDouble.bar D 1) z hz).1
        (hI (Superalgebra.KantorDouble.bar D 1) z hz).2
      have heq : Superalgebra.KantorDouble.bar D 1 * z + z * Superalgebra.KantorDouble.bar D 1 =
          (2 : F) • Superalgebra.KantorDouble.bar D z.even := by ext <;> simp [D, two_smul]
      rwa [heq] at h
    have hie : Superalgebra.KantorDouble.inl D z.even ∈ I :=
      hbar_to_inl ((Submodule.smul_mem_iff I (two_ne_zero : (2 : F) ≠ 0)).mp hsum)
    have hz' : Superalgebra.KantorDouble.inl D z.even +
        Superalgebra.KantorDouble.bar D z.odd ∈ I := by
      rwa [Superalgebra.KantorDouble.inl_even_add_bar_odd]
    have hbo : Superalgebra.KantorDouble.bar D z.odd ∈ I := by
      have h := I.sub_mem hz' hie; rwa [add_sub_cancel_left] at h
    exact ⟨hie, hbar_to_inl hbo⟩
  let J : Ideal (Polynomial F) :=
    { carrier := {p | Superalgebra.KantorDouble.inl D p ∈ I}
      add_mem' := fun {a b} ha hb ↦ by change _ ∈ I; rw [map_add]; exact I.add_mem ha hb
      zero_mem' := by change _ ∈ I; rw [map_zero]; exact I.zero_mem
      smul_mem' := fun a {p} hp ↦ by
        change Superalgebra.KantorDouble.inl D (a * p) ∈ I
        rw [← Superalgebra.KantorDouble.inl_mul_inl]
        exact (hI (Superalgebra.KantorDouble.inl D a) _ hp).1 }
  have hJ_diff : ∀ p ∈ J, Polynomial.derivative p ∈ J := fun p hp ↦ by
    have hbp : Superalgebra.KantorDouble.bar D p ∈ I := by
      simpa using (hI (Superalgebra.KantorDouble.bar D 1) _ hp).1
    change Superalgebra.KantorDouble.inl D (D p) ∈ I
    simpa [D] using (hI (Superalgebra.KantorDouble.bar D 1) _ hbp).1
  rcases polynomial_simple_diffAlgebra F J hJ_diff with hJ0 | hJ1
  · left; rw [Submodule.eq_bot_iff]; intro z hz
    obtain ⟨he, ho⟩ := hmem_parts hz
    have he0 : z.even = 0 := Ideal.mem_bot.mp (hJ0 ▸ he)
    have ho0 : z.odd = 0 := Ideal.mem_bot.mp (hJ0 ▸ ho)
    exact Superalgebra.KantorDouble.ext he0 ho0
  · right; rw [eq_top_iff]; intro z _
    have h1 : (1 : Polynomial F) ∈ J := hJ1 ▸ Submodule.mem_top
    have he : Superalgebra.KantorDouble.inl D z.even ∈ I := by
      simpa using (hI (Superalgebra.KantorDouble.inl D z.even) _ h1).1
    have ho : Superalgebra.KantorDouble.bar D z.odd ∈ I := by
      simpa using (hI (Superalgebra.KantorDouble.bar D z.odd) _ h1).1
    rw [← Superalgebra.KantorDouble.inl_even_add_bar_odd z]
    exact I.add_mem he ho

end GradedDualAndKantorPoly

/-! ### 3. Theorem 6: simplicity and non-local-finiteness of Example 8 -/

section Theorem6

private noncomputable def ex8CoordEven (R : Type*) [Semiring R] (j : ℕ) :
    Module.Dual R (Ex4Space R × Ex4Space R) :=
  (Finsupp.lapply j).comp (LinearMap.fst R (Ex4Space R) (Ex4Space R))

private noncomputable def ex8CoordOdd (R : Type*) [Semiring R] (j : ℕ) :
    Module.Dual R (Ex4Space R × Ex4Space R) :=
  (Finsupp.lapply j).comp (LinearMap.snd R (Ex4Space R) (Ex4Space R))

@[simp] private lemma ex8CoordEven_x {R : Type*} [Semiring R] (j i : ℕ) :
    ex8CoordEven R j (ex8X R i) = if i = j then 1 else 0 := by simp [ex8CoordEven, ex4X_apply]
@[simp] private lemma ex8CoordEven_barX {R : Type*} [Semiring R] (j i : ℕ) :
    ex8CoordEven R j (ex8BarX R i) = 0 := by simp [ex8CoordEven]
@[simp] private lemma ex8CoordOdd_x {R : Type*} [Semiring R] (j i : ℕ) :
    ex8CoordOdd R j (ex8X R i) = 0 := by simp [ex8CoordOdd]
@[simp] private lemma ex8CoordOdd_barX {R : Type*} [Semiring R] (j i : ℕ) :
    ex8CoordOdd R j (ex8BarX R i) = if i = j then 1 else 0 := by simp [ex8CoordOdd, ex4X_apply]

private noncomputable def leftHitLinear {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    (Δ : C →ₗ[R] C ⊗[R] C) (α : Module.Dual R C) : C →ₗ[R] C :=
  (TensorProduct.rid R C).toLinearMap ∘ₗ α.lTensor C ∘ₗ Δ
private lemma leftHitLinear_apply {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    (Δ : C →ₗ[R] C ⊗[R] C) (α : Module.Dual R C) (a : C) :
    leftHitLinear Δ α a = leftHit Δ α a := by rw [leftHit_def]; rfl

private lemma ex8_rightHit_barX_odd_zero {R : Type*} [CommRing R] (m : ℕ) :
    rightHit (ex8Comul R) (ex8BarX R m) (ex8CoordOdd R 0) = ex8X R m := by
  rw [rightHit_def, ex8Comul_barX, map_sum, map_sum]
  have ht : ∀ i ∈ Finset.range (m + 1),
      TensorProduct.lid R _ ((ex8CoordOdd R 0).rTensor _
        (ex8BarX R i ⊗ₜ[R] ex8X R (m - i) + ex8X R i ⊗ₜ[R] ex8BarX R (m - i))) =
        if i = 0 then ex8X R m else 0 := fun i _ ↦ by
    simp only [map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ex8CoordOdd_barX,
      ex8CoordOdd_x, zero_smul, add_zero]
    by_cases h : i = 0; · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq',
    ite_true_eq (Finset.mem_range.mpr (Nat.zero_lt_succ m))]

private lemma ex8_rightHit_x_odd_zero {R : Type*} [CommRing R] (k : ℕ) :
    rightHit (ex8Comul R) (ex8X R k) (ex8CoordOdd R 0) = ((k + 1 : ℕ) : R) • ex8BarX R (k + 1) := by
  rw [rightHit_def, ex8Comul_x, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
  have h1 : (∑ i ∈ Finset.range (k + 1),
      TensorProduct.lid R _ ((ex8CoordOdd R 0).rTensor _ (ex8X R i ⊗ₜ[R] ex8X R (k - i)))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp
  have ht : ∀ i ∈ Finset.range (k + 2),
      TensorProduct.lid R _ ((ex8CoordOdd R 0).rTensor _
        ((((k + 1 : ℤ) - 2 * (i : ℤ) : ℤ) : R) • (ex8BarX R i ⊗ₜ[R] ex8BarX R (k + 1 - i)))) =
      if i = 0 then ((k + 1 : ℕ) : R) • ex8BarX R (k + 1) else 0 := fun i _ ↦ by
    simp only [map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, ex8CoordOdd_barX]
    by_cases hi : i = 0; · subst hi; simp
    · simp [hi]
  rw [h1, zero_add, Finset.sum_congr rfl ht, Finset.sum_ite_eq',
    ite_true_eq (Finset.mem_range.mpr (Nat.zero_lt_succ _))]

private lemma ex8_leftHit_even_barX {R : Type*} [CommRing R] (m k : ℕ) (hkm : k ≤ m) :
    leftHitLinear (ex8Comul R) (ex8CoordEven R m) (ex8BarX R k) =
      if k = m then ex8BarX R 0 else 0 := by
  rw [leftHitLinear_apply, leftHit_def, ex8Comul_barX, map_sum, map_sum]
  have ht : ∀ i ∈ Finset.range (k + 1),
      TensorProduct.rid R _ ((ex8CoordEven R m).lTensor _
        (ex8BarX R i ⊗ₜ[R] ex8X R (k - i) + ex8X R i ⊗ₜ[R] ex8BarX R (k - i))) =
      if k = m ∧ i = 0 then ex8BarX R 0 else 0 := fun i hi ↦ by
    have _ := Finset.mem_range.mp hi
    simp only [map_add, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ex8CoordEven_x,
      ex8CoordEven_barX, zero_smul, add_zero]
    by_cases h : k - i = m
    · have hkm' : k = m := by omega
      have hi0 : i = 0 := by omega
      subst hkm' hi0; simp
    · simp [h, show ¬ (k = m ∧ i = 0) by omega]
  rw [Finset.sum_congr rfl ht]
  by_cases h : k = m
  · subst h; simp
  · simp [h]

private lemma ex8_leftHit_odd_x {R : Type*} [CommRing R] (n k : ℕ) (hkn : k ≤ n) :
    leftHitLinear (ex8Comul R) (ex8CoordOdd R (n + 1)) (ex8X R k) =
      if k = n then ((n + 1 : ℕ) : R) • ex8BarX R 0 else 0 := by
  rw [leftHitLinear_apply, leftHit_def, ex8Comul_x, map_add, map_add, map_sum, map_sum, map_sum,
    map_sum]
  have h1 : (∑ i ∈ Finset.range (k + 1),
      TensorProduct.rid R _ ((ex8CoordOdd R (n + 1)).lTensor _
        (ex8X R i ⊗ₜ[R] ex8X R (k - i)))) = 0 := Finset.sum_eq_zero fun _ _ ↦ by simp
  have ht : ∀ i ∈ Finset.range (k + 2),
      TensorProduct.rid R _ ((ex8CoordOdd R (n + 1)).lTensor _
        ((((k + 1 : ℤ) - 2 * (i : ℤ) : ℤ) : R) • (ex8BarX R i ⊗ₜ[R] ex8BarX R (k + 1 - i)))) =
      if k = n ∧ i = 0 then ((n + 1 : ℕ) : R) • ex8BarX R 0 else 0 := fun i hi ↦ by
    have _ := Finset.mem_range.mp hi
    simp only [map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ex8CoordOdd_barX]
    by_cases h : k + 1 - i = n + 1
    · have hkn' : k = n := by omega
      have hi0 : i = 0 := by omega
      subst hkn' hi0; simp
    · simp [h, show ¬ (k = n ∧ i = 0) by omega]
  rw [h1, zero_add, Finset.sum_congr rfl ht]
  by_cases h : k = n
  · subst h; simp
  · simp [h]

private lemma ex8_leftHit_odd_bar_snd {R : Type*} [CommRing R] (M : ℕ) (q : Ex4Space R) :
    (leftHitLinear (ex8Comul R) (ex8CoordOdd R M) (kantorBar R (Ex4Space R) q)).2 = 0 := by
  refine Finsupp.induction_linear q (by simp)
    (fun a b ha hb ↦ by simp [map_add, Prod.snd_add, ha, hb]) fun k r ↦ ?_
  rw [show Finsupp.single k r = r • ex4X R k by
    rw [ex4X_def, Finsupp.smul_single, smul_eq_mul, mul_one],
    map_smul, map_smul, Prod.smul_snd, ← ex8BarX_def]
  have hk0 : (leftHitLinear (ex8Comul R) (ex8CoordOdd R M) (ex8BarX R k)).2 = 0 := by
    rw [leftHitLinear_apply, leftHit_def, ex8Comul_barX, map_sum, map_sum]
    have h0 : ∀ (s : Finset ℕ) (g : ℕ → Ex4Space R × Ex4Space R),
        (∀ i ∈ s, (g i).2 = 0) → (∑ i ∈ s, g i).2 = 0 := fun s g hg ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Prod.snd_add, hg a (Finset.mem_insert_self a s),
          ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), add_zero]
    refine h0 _ _ fun i _ ↦ ?_
    simp only [map_add, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ex8CoordOdd_x, zero_smul,
      zero_add]
    by_cases h : k - i = M <;> simp [h]
  rw [hk0, smul_zero]

private lemma ex8_leftHit_odd_barX_zero {R : Type*} [CommRing R] (n : ℕ) :
    leftHitLinear (ex8Comul R) (ex8CoordOdd R (n + 1)) (ex8BarX R 0) = 0 := by
  rw [leftHitLinear_apply, leftHit_def, ex8Comul_barX]; simp [ex8CoordOdd_barX]

private lemma ex4_sum_range_max {R : Type*} [Semiring R] {f : Ex4Space R} (hf : f ≠ 0) :
    ∃ n : ℕ, f n ≠ 0 ∧ f = ∑ k ∈ Finset.range (n + 1), f k • ex4X R k := by
  classical
  let n := f.support.max' (Finsupp.support_nonempty_iff.mpr hf)
  refine ⟨n, Finsupp.mem_support_iff.mp (Finset.max'_mem _ _), Finsupp.ext fun m ↦ ?_⟩
  have hsum : ∀ (s : Finset ℕ) (g : ℕ → Ex4Space R), (∑ k ∈ s, g k) m = ∑ k ∈ s, g k m := by
    intro s g; induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
  have ht : ∀ k ∈ Finset.range (n + 1), (f k • ex4X R k) m = if k = m then f m else 0 :=
    fun k _ ↦ by rw [Finsupp.smul_apply, ex4X_apply, smul_eq_mul]; by_cases h : k = m <;> simp [h]
  rw [hsum, Finset.sum_congr rfl ht, Finset.sum_ite_eq']; split_ifs with hm; · rfl
  by_contra hfm; exact hm (Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Finset.le_max' f.support m (Finsupp.mem_support_iff.mpr hfm))))

private lemma ex8_leftHit_odd_inl_sum {F : Type*} [Field F] {p : Ex4Space F} (hp : p ≠ 0) :
    ∃ n : ℕ, p n ≠ 0 ∧
      leftHitLinear (ex8Comul F) (ex8CoordOdd F (n + 1)) (kantorInl F (Ex4Space F) p) =
        (p n * ((n + 1 : ℕ) : F)) • ex8BarX F 0 := by
  obtain ⟨n, hpn, hp_eq⟩ := ex4_sum_range_max hp
  refine ⟨n, hpn, ?_⟩
  conv_lhs => rw [hp_eq]
  simp only [map_sum, map_smul, ← ex8X_def]
  have ht : ∀ k ∈ Finset.range (n + 1),
      p k • leftHitLinear (ex8Comul F) (ex8CoordOdd F (n + 1)) (ex8X F k) =
        if k = n then (p n * ((n + 1 : ℕ) : F)) • ex8BarX F 0 else 0 := fun k hk ↦ by
    rw [ex8_leftHit_odd_x n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    by_cases h : k = n; · subst h; simp [mul_smul]
    · simp [h]
  rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq',
    ite_true_eq (Finset.mem_range.mpr (Nat.lt_succ_self n))]

private lemma map_ex4_mem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {B : Submodule F V} (ι : Ex4Space F →ₗ[F] V) (h : ∀ k : ℕ, ι (ex4X F k) ∈ B)
    (u : Ex4Space F) : ι u ∈ B :=
  Finsupp.induction_linear u (by rw [map_zero]; exact B.zero_mem)
    (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact B.add_mem h₁ h₂) fun k r ↦ by
      rw [show Finsupp.single k r = r • ex4X F k by
        rw [ex4X_def, Finsupp.smul_single, smul_eq_mul, mul_one], map_smul]
      exact B.smul_mem r (h k)

/-- Over any field `F` of characteristic zero, `(Ex4Space F × Ex4Space F, ex8Comul F)` is a
simple Kantor Jordan supercoalgebra (no proper homogeneous or non-homogeneous
subcoalgebras). -/
theorem thm6_ex8_isSimpleCoalgebra (F : Type*) [Field F] [CharZero F] :
    IsSimpleCoalgebra (ex8Comul F) := by
  rw [isSimpleCoalgebra_iff]
  refine ⟨⟨⟨0, ex8X F 0, (ex8X_ne_zero F 0).symm⟩⟩, fun B hB ↦ ?_⟩
  rw [or_iff_not_imp_left]; intro hne
  have hhit := (isSubcoalgebra_iff_hit_mem (ex8Comul F) B).mp hB
  obtain ⟨⟨p, q⟩, hpqB, hpq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hbar0 : ex8BarX F 0 ∈ B := by
    by_cases hp : p = 0
    · subst hp
      have hq : q ≠ 0 := fun hq ↦ hpq0 (Prod.ext rfl hq)
      obtain ⟨m, hqm, hq_eq⟩ := ex4_sum_range_max hq
      have hmem : leftHitLinear (ex8Comul F) (ex8CoordEven F m) (kantorBar F (Ex4Space F) q) ∈ B :=
        by rw [leftHitLinear_apply, kantorBar_apply]; exact (hhit (0, q) hpqB (ex8CoordEven F m)).1
      have hval : leftHitLinear (ex8Comul F) (ex8CoordEven F m) (kantorBar F (Ex4Space F) q) =
          q m • ex8BarX F 0 := by
        conv_lhs => rw [hq_eq]
        simp only [map_sum, map_smul, ← ex8BarX_def]
        have ht : ∀ k ∈ Finset.range (m + 1),
            q k • leftHitLinear (ex8Comul F) (ex8CoordEven F m) (ex8BarX F k) =
              if k = m then q m • ex8BarX F 0 else 0 := fun k hk ↦ by
          rw [ex8_leftHit_even_barX m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
          by_cases h : k = m <;> simp [h]
        rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq',
          ite_true_eq (Finset.mem_range.mpr (Nat.lt_succ_self m))]
      rw [hval] at hmem; exact (Submodule.smul_mem_iff B hqm).mp hmem
    · obtain ⟨n, hpn, hlh_p⟩ := ex8_leftHit_odd_inl_sum hp
      let g := leftHitLinear (ex8Comul F) (ex8CoordOdd F (n + 1)) (p, q)
      have hgB : g ∈ B := by
        dsimp only [g]; rw [leftHitLinear_apply]; exact (hhit (p, q) hpqB (ex8CoordOdd F (n + 1))).1
      let c : F := p n * ((n + 1 : ℕ) : F)
      have hc0 : c ≠ 0 := mul_ne_zero hpn (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      have hg2 : g.2 = c • ex4X F 0 := by
        dsimp only [g]
        rw [← kantorInl_add_kantorBar (R := F) (p, q), map_add, Prod.snd_add, hlh_p,
          ex8_leftHit_odd_bar_snd, add_zero, Prod.smul_snd, ex8BarX_snd]
      have hg_eq : g = kantorInl F (Ex4Space F) g.1 + c • ex8BarX F 0 := by
        conv_lhs => rw [← kantorInl_add_kantorBar (R := F) g, hg2, map_smul, ← ex8BarX_def]
      by_cases hg1 : g.1 = 0
      · rw [hg_eq, hg1, map_zero, zero_add] at hgB; exact (Submodule.smul_mem_iff B hc0).mp hgB
      · obtain ⟨n', hgn', hlh_g1⟩ := ex8_leftHit_odd_inl_sum hg1
        have hg'B : leftHitLinear (ex8Comul F) (ex8CoordOdd F (n' + 1)) g ∈ B := by
          rw [leftHitLinear_apply]; exact (hhit g hgB (ex8CoordOdd F (n' + 1))).1
        rw [hg_eq, map_add, hlh_g1, map_smul, ex8_leftHit_odd_barX_zero, smul_zero,
          add_zero] at hg'B
        exact (Submodule.smul_mem_iff B
          (mul_ne_zero hgn' (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n')))).mp hg'B
  have hbar_all : ∀ k : ℕ, ex8BarX F k ∈ B := fun k ↦ by
    induction k with
    | zero => exact hbar0
    | succ k ih =>
      have hxk : ex8X F k ∈ B := by
        have hm := (hhit _ ih (ex8CoordOdd F 0)).2
        rwa [ex8_rightHit_barX_odd_zero k] at hm
      have hbk1 : ((k + 1 : ℕ) : F) • ex8BarX F (k + 1) ∈ B := by
        have hm := (hhit _ hxk (ex8CoordOdd F 0)).2
        rwa [ex8_rightHit_x_odd_zero k] at hm
      exact (Submodule.smul_mem_iff B (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))).mp hbk1
  have hx_all : ∀ k : ℕ, ex8X F k ∈ B := fun k ↦ by
    have hm := (hhit _ (hbar_all k) (ex8CoordOdd F 0)).2
    rwa [ex8_rightHit_barX_odd_zero k] at hm
  rw [eq_top_iff]; intro z _
  rw [← kantorInl_add_kantorBar (R := F) (C := Ex4Space F) z]
  exact B.add_mem (map_ex4_mem _ (fun k ↦ by rw [← ex8X_def]; exact hx_all k) z.1)
    (map_ex4_mem _ (fun k ↦ by rw [← ex8BarX_def]; exact hbar_all k) z.2)

/-- `(Ex4Space F × Ex4Space F, ex8Grading F, ex8Comul F)` is a simple Jordan supercoalgebra
over `[Field F] [CharZero F]`. -/
theorem thm6_ex8_simpleJordanSupercoalgebra (F : Type*) [Field F] [CharZero F] :
    IsJordanSupercoalgebra (ex8Grading F) (ex8Comul F) ∧ IsSimpleCoalgebra (ex8Comul F) :=
  ⟨ex8_isJordanSupercoalgebra F, thm6_ex8_isSimpleCoalgebra F⟩

/-- `Ex4Space F × Ex4Space F` is infinite-dimensional over every field `F`. -/
theorem ex8Space_not_moduleFinite (F : Type*) [Field F] :
    ¬ Module.Finite F (Ex4Space F × Ex4Space F) :=
  fun _ ↦ ex4Space_not_moduleFinite F
    (Module.Finite.of_injective (kantorInl F (Ex4Space F)) kantorInl_injective)

/-- Over `[Field F] [CharZero F]`, `(Ex4Space F × Ex4Space F, ex8Comul F)` has no nonzero
finite-dimensional subcoalgebras. -/
theorem ex8_no_finite_nonzero_subcoalgebra (F : Type*) [Field F] [CharZero F]
    {B : Submodule F (Ex4Space F × Ex4Space F)} (hB : IsSubcoalgebra (ex8Comul F) B)
    (hne : B ≠ ⊥) : ¬ Module.Finite F B := by
  have htop : B = ⊤ := (((isSimpleCoalgebra_iff _).mp (thm6_ex8_isSimpleCoalgebra F)).2 B hB
    ).resolve_left hne
  rw [htop]
  exact fun _ ↦ ex8Space_not_moduleFinite F (Module.Finite.equiv Submodule.topEquiv)

/-- Over `[Field F] [CharZero F]`, `(Ex4Space F × Ex4Space F, ex8Comul F)` is not locally
finite. -/
theorem ex8_not_isLocallyFinite (F : Type*) [Field F] [CharZero F] :
    ¬ IsLocallyFinite (ex8Comul F) := fun hlf ↦
  ex8_no_finite_nonzero_subcoalgebra F
    (isSubcoalgebra_subcoalgebraGenerated (ex8Comul F) {ex8X F 0})
    (fun hb ↦ ex8X_ne_zero F 0
      (by simpa [hb] using subset_subcoalgebraGenerated (ex8Comul F) {ex8X F 0} rfl))
    ((isLocallyFinite_iff (ex8Comul F)).mp hlf {ex8X F 0} (Set.finite_singleton _))

end Theorem6

end Papers.arxiv_2111_13765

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

public import PaperLib.Algebra.NonAssociative.RightAlternative
public import Papers.arxiv_2111_13765.Defs

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Non-Locally Finite Right-Alternative Coalgebras

This module formalizes Section 6 ("Non locally finite right alternative coalgebra") of Kozybaev,
Umirbaev, and Zhelyabin (`arXiv:2111.13765`) under standard Lean axioms:

1. **Right-alternative algebras and coalgebras**: `IsRightAlternativeCoalgebra` via
   `IsStronglyRightAlternative (DualAlgebra Δ)` (combining `(y * x) * x = y * (x * x)` and the
   right Moufang identity `((x * y) * z) * y = x * ((y * z) * y)`), its associator characterization
   `(y, x, x) = 0`, and equivalence with `(y * x) * x = y * (x * x)` alone over fields of
   characteristic different from `2`.
2. **Coassociator characterization away from characteristic `2`**: the right-slot tensor flip
   `idTensorFlip` (`\mathrm{id} \otimes \tau`) and `prop6_isRightAlternativeCoalgebra_iff` proving
   that over any field `F` with `(2 : F) ≠ 0`, `(A, Δ)` is right-alternative if and only if
   `coassociator Δ + (idTensorFlip F A).toLinearMap ∘ₗ coassociator Δ = 0`.
3. **Explicit infinite-dimensional right-alternative coalgebra**: the countable-basis coalgebra
   `(Ex9Space F, ex9Comul F)` over any commutative ring or field `F` (including characteristic `2`),
   explicit basis evaluations on `e₁, e₂, f_{3n-2}, f_{3n-1}, f_{3n}`, coassociator and iterated
   comultiplication formulas, the dual identities `(x * y) * (z * t) = 0` and
   `((x * y) * z) * t = 0`, generation as a coalgebra by `{f₁, f₂}`, and failure of local
   finiteness (`thm7_ex9_rightAlternativeCoalgebra`).

## Main declarations

- `Papers.arxiv_2111_13765.IsRightAlternativeCoalgebra`,
  `Papers.arxiv_2111_13765.isRightAlternativeCoalgebra_iff`,
  `Papers.arxiv_2111_13765.isRightAlternativeCoalgebra_iff_associator`,
  `Papers.arxiv_2111_13765.isRightAlternative_dualAlgebra_iff_isRightAlternativeCoalgebra`.
- `Papers.arxiv_2111_13765.idTensorFlip`,
  `Papers.arxiv_2111_13765.idTensorFlip_tmul`,
  `Papers.arxiv_2111_13765.rho3_idTensorFlip`,
  `Papers.arxiv_2111_13765.prop6_isRightAlternativeCoalgebra_iff`.
- `Papers.arxiv_2111_13765.Ex9Space`, `Papers.arxiv_2111_13765.ex9E1`,
  `Papers.arxiv_2111_13765.ex9E2`, `Papers.arxiv_2111_13765.ex9F`,
  `Papers.arxiv_2111_13765.ex9BasisComul`, `Papers.arxiv_2111_13765.ex9Comul`.
- `Papers.arxiv_2111_13765.ex9_dual_right_alt`,
  `Papers.arxiv_2111_13765.ex9_dual_mul_left_four_eq_zero`,
  `Papers.arxiv_2111_13765.ex9_dual_right_moufang_rhs_eq_zero`,
  `Papers.arxiv_2111_13765.ex9_isRightAlternativeCoalgebra`,
  `Papers.arxiv_2111_13765.ex9_dual_mul_two_two_eq_zero`,
  `Papers.arxiv_2111_13765.ex9_subcoalgebraGenerated_eq_top`,
  `Papers.arxiv_2111_13765.ex9_not_isLocallyFinite`,
  `Papers.arxiv_2111_13765.thm7_ex9_rightAlternativeCoalgebra`.

## Source correspondence

- `main.tex` (`arXiv:2111.13765`), Section 6:
  - ``, ``, `` (lines 777–790): `IsRightAlternativeCoalgebra`,
    `isRightAlternativeCoalgebra_def`, `isRightAlternativeCoalgebra_iff`,
    `isRightAlternativeCoalgebra_iff_associator`,
    `isRightAlternative_dualAlgebra_iff_isRightAlternativeCoalgebra`.
  - ``, `` (Proposition 6, lines 793–811): `idTensorFlip`,
    `idTensorFlip_tmul`, `rho3_idTensorFlip`, `associator_swap_apply_idTensorFlip`,
    `associator_add_swap_apply_coassociator`, `prop6_isRightAlternativeCoalgebra_iff`.
  - Example 9 (lines 815–819): `Ex9Space`, `ex9E1`, `ex9E2`, `ex9F`, `ex9BasisComul`, `ex9Comul`,
    `ex9Comul_e1`, `ex9Comul_e2`, `ex9Comul_f_mul3`, `ex9Comul_f_mul3_add1`,
    `ex9Comul_f_mul3_add2`.
  - `` (Theorem 7, lines 821–937): `coassociator_ex9Comul_e1`,
    `coassociator_ex9Comul_e2`, `coassociator_ex9Comul_f_mul3`,
    `coassociator_ex9Comul_f_mul3_add1`, `coassociator_ex9Comul_f_mul3_add2`,
    `ex9_dual_right_alt`, `ex9_dual_mul_left_four_eq_zero`, `ex9_dual_right_moufang_rhs_eq_zero`,
    `ex9_isRightAlternativeCoalgebra`, `ex9_dual_mul_two_two_eq_zero`,
    `ex9_subcoalgebraGenerated_eq_top`, `ex9_not_isLocallyFinite`,
    `thm7_ex9_rightAlternativeCoalgebra`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_13765

open TensorProduct PaperLib

/-! ### 1. Right-alternative coalgebras and characteristic-away-from-2 reduction -/

section RightAlternativeDefs

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]

/-- A nonassociative coalgebra `(C, Δ)` is *right-alternative* in the varietal sense if its dual
algebra `DualAlgebra Δ` is strongly right alternative, i.e., satisfies both
`(y * x) * x = y * (x * x)` and the right Moufang identity
`((x * y) * z) * y = x * ((y * z) * y)`. -/
def IsRightAlternativeCoalgebra (Δ : C →ₗ[R] C ⊗[R] C) : Prop :=
  IsStronglyRightAlternative (DualAlgebra Δ)

/-- Definitional unfolding of `IsRightAlternativeCoalgebra`. -/
theorem isRightAlternativeCoalgebra_def (Δ : C →ₗ[R] C ⊗[R] C) :
    IsRightAlternativeCoalgebra Δ = IsStronglyRightAlternative (DualAlgebra Δ) := by rfl

/-- Characterization of `IsRightAlternativeCoalgebra Δ` by the right-alternative identity
`(y * x) * x = y * (x * x)` and the right Moufang identity `((x * y) * z) * y = x * ((y * z) * y)`
on `DualAlgebra Δ`. -/
@[simp, grind =]
theorem isRightAlternativeCoalgebra_iff (Δ : C →ₗ[R] C ⊗[R] C) :
    IsRightAlternativeCoalgebra Δ ↔
      (∀ y x : DualAlgebra Δ, (y * x) * x = y * (x * x)) ∧
        (∀ x y z : DualAlgebra Δ, ((x * y) * z) * y = x * ((y * z) * y)) := by
  rw [isRightAlternativeCoalgebra_def, isStronglyRightAlternative_iff, isRightAlternative_iff,
    isRightBolMagma_iff]

/-- Characterization of `IsRightAlternativeCoalgebra Δ` via vanishing right-repeated associators
`associator y x x = 0` together with the right Moufang identity on `DualAlgebra Δ`. -/
theorem isRightAlternativeCoalgebra_iff_associator (Δ : C →ₗ[R] C ⊗[R] C) :
    IsRightAlternativeCoalgebra Δ ↔
      (∀ y x : DualAlgebra Δ, _root_.associator y x x = 0) ∧
        (∀ x y z : DualAlgebra Δ, ((x * y) * z) * y = x * ((y * z) * y)) := by
  rw [isRightAlternativeCoalgebra_def, isStronglyRightAlternative_iff,
    isRightAlternative_iff_associator_eq_zero, isRightBolMagma_iff]

end RightAlternativeDefs

/-- Over a field `F` with `(2 : F) ≠ 0`, right alternativity `(y * x) * x = y * (x * x)` on
`DualAlgebra Δ` already implies the right Moufang identity and is therefore equivalent to
`IsRightAlternativeCoalgebra Δ`. -/
theorem isRightAlternative_dualAlgebra_iff_isRightAlternativeCoalgebra {F C : Type*} [Field F]
    [AddCommGroup C] [Module F C] {Δ : C →ₗ[F] C ⊗[F] C} (h2 : (2 : F) ≠ 0) :
    IsRightAlternative (DualAlgebra Δ) ↔ IsRightAlternativeCoalgebra Δ := by
  rw [isRightAlternativeCoalgebra_def]
  exact IsRightAlternative.iff_isStronglyRightAlternative_of_two_ne_zero h2

/-! ### 2. Right-slot tensor flip and coassociator characterization -/

section Prop6

/-- Linear equivalence `\mathrm{id} \otimes \tau` on `(A ⊗[R] A) ⊗[R] A` swapping the second and
third tensor factors: `(x ⊗ₜ y) ⊗ₜ z ↦ (x ⊗ₜ z) ⊗ₜ y`. -/
def idTensorFlip (R A : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A] :
    (A ⊗[R] A) ⊗[R] A ≃ₗ[R] (A ⊗[R] A) ⊗[R] A :=
  (TensorProduct.assoc R A A A).trans
    (((TensorProduct.comm R A A).lTensor A).trans (TensorProduct.assoc R A A A).symm)

/-- Definitional unfolding of `idTensorFlip`. -/
theorem idTensorFlip_def (R A : Type*) [CommSemiring R] [AddCommMonoid A] [Module R A] :
    idTensorFlip R A = (TensorProduct.assoc R A A A).trans
      (((TensorProduct.comm R A A).lTensor A).trans (TensorProduct.assoc R A A A).symm) := by rfl

/-- Evaluation of `idTensorFlip` on a left-associated pure threefold tensor. -/
@[simp, grind =]
theorem idTensorFlip_tmul {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (x y z : A) :
    idTensorFlip R A ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = (x ⊗ₜ[R] z) ⊗ₜ[R] y := by
  simp [idTensorFlip_def]

/-- Compatibility of `rho3` with `idTensorFlip`: applying `\mathrm{id} \otimes \tau` on the tensor
cube swaps the second and third dual functionals. -/
@[simp, grind =]
theorem rho3_idTensorFlip {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (f g h : Module.Dual R A) (t : (A ⊗[R] A) ⊗[R] A) :
    rho3 R A ((f ⊗ₜ[R] g) ⊗ₜ[R] h) (idTensorFlip R A t) =
      rho3 R A ((f ⊗ₜ[R] h) ⊗ₜ[R] g) t := by
  have heq : (rho3 R A ((f ⊗ₜ[R] g) ⊗ₜ[R] h)) ∘ₗ (idTensorFlip R A).toLinearMap =
      rho3 R A ((f ⊗ₜ[R] h) ⊗ₜ[R] g) :=
    TensorProduct.ext_threefold fun x y z ↦ by simp [mul_assoc, mul_comm (g z) (h y)]
  exact congr($heq t)

/-- Evaluation of the swapped dual associator `associator α γ β` at `c : C` via `idTensorFlip`
composed with `coassociator Δ`. -/
theorem associator_swap_apply_idTensorFlip {R C : Type*} [CommRing R] [AddCommGroup C]
    [Module R C] (Δ : C →ₗ[R] C ⊗[R] C) (α β γ : DualAlgebra Δ) (c : C) :
    (_root_.associator α γ β) c =
      rho3 R C ((α.toDual ⊗ₜ[R] β.toDual) ⊗ₜ[R] γ.toDual)
        (idTensorFlip R C (coassociator Δ c)) := by
  rw [rho3_idTensorFlip, rho3_coassociator]

/-- Evaluation of the linearized right-alternative associator `associator α β γ + associator α γ β`
at `c : C` via `coassociator Δ + (idTensorFlip R C).toLinearMap ∘ₗ coassociator Δ`. -/
theorem associator_add_swap_apply_coassociator {R C : Type*} [CommRing R] [AddCommGroup C]
    [Module R C] (Δ : C →ₗ[R] C ⊗[R] C) (α β γ : DualAlgebra Δ) (c : C) :
    (_root_.associator α β γ + _root_.associator α γ β) c =
      rho3 R C ((α.toDual ⊗ₜ[R] β.toDual) ⊗ₜ[R] γ.toDual)
        ((coassociator Δ + (idTensorFlip R C).toLinearMap ∘ₗ coassociator Δ) c) := by
  rw [DualAlgebra.add_apply, rho3_coassociator, associator_swap_apply_idTensorFlip,
    LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, map_add]

/-- Over a field `F` with `(2 : F) ≠ 0`, a coalgebra `(A, Δ)` is right-alternative if and only if
`coassociator Δ + (idTensorFlip F A).toLinearMap ∘ₗ coassociator Δ = 0`. -/
theorem prop6_isRightAlternativeCoalgebra_iff {F A : Type*} [Field F] [AddCommGroup A]
    [Module F A] {Δ : A →ₗ[F] A ⊗[F] A} (h2 : (2 : F) ≠ 0) :
    IsRightAlternativeCoalgebra Δ ↔
      coassociator Δ + (idTensorFlip F A).toLinearMap ∘ₗ coassociator Δ = 0 := by
  rw [isRightAlternativeCoalgebra_def,
    ← IsRightAlternative.associator_add_swap_right_iff_isStronglyRightAlternative
      (A := DualAlgebra Δ) h2]
  refine ⟨fun h ↦ ?_, fun h α β γ ↦ DualAlgebra.ext fun c ↦ ?_⟩
  · ext c
    rw [LinearMap.zero_apply]
    apply eq_zero_of_forall_dual_tmul3_eq_zero
    intro f g k
    have hc := associator_add_swap_apply_coassociator Δ (.ofDual Δ f) (.ofDual Δ g) (.ofDual Δ k) c
    simp only [DualAlgebra.toDual_ofDual] at hc
    rw [← hc, h (.ofDual Δ f) (.ofDual Δ g) (.ofDual Δ k), DualAlgebra.zero_apply]
  · rw [associator_add_swap_apply_coassociator, h, LinearMap.zero_apply, map_zero,
      DualAlgebra.zero_apply]

end Prop6

/-! ### 3. Countable-basis coalgebra construction and basis comultiplication -/

section Example9Defs

/-- Underlying `F`-module `(Fin 2 ⊕ ℕ) →₀ F` with basis `e₁, e₂` and `f₁, f₂, …` (`f_{k+1}`
indexed by `Sum.inr k`). -/
abbrev Ex9Space (F : Type*) [Semiring F] := (Fin 2 ⊕ ℕ) →₀ F

/-- First distinguished basis element `e₁` of `Ex9Space F`. -/
noncomputable def ex9E1 (F : Type*) [Semiring F] : Ex9Space F :=
  Finsupp.single (Sum.inl 0) 1

/-- Definitional unfolding of `ex9E1`. -/
theorem ex9E1_def (F : Type*) [Semiring F] :
    ex9E1 F = Finsupp.single (Sum.inl 0) 1 := by rfl

/-- Second distinguished basis element `e₂` of `Ex9Space F`. -/
noncomputable def ex9E2 (F : Type*) [Semiring F] : Ex9Space F :=
  Finsupp.single (Sum.inl 1) 1

/-- Definitional unfolding of `ex9E2`. -/
theorem ex9E2_def (F : Type*) [Semiring F] :
    ex9E2 F = Finsupp.single (Sum.inl 1) 1 := by rfl

/-- Indexed basis element `f_{k+1}` (`k : ℕ`) of `Ex9Space F`, so for `n = m + 1 ≥ 1` one has
`f_{3n-2} = ex9F F (3 * m)`, `f_{3n-1} = ex9F F (3 * m + 1)`, and `f_{3n} = ex9F F (3 * m + 2)`. -/
noncomputable def ex9F (F : Type*) [Semiring F] (k : ℕ) : Ex9Space F :=
  Finsupp.single (Sum.inr k) 1

/-- Definitional unfolding of `ex9F`. -/
theorem ex9F_def (F : Type*) [Semiring F] (k : ℕ) :
    ex9F F k = Finsupp.single (Sum.inr k) 1 := by rfl

/-- Values of the comultiplication of `Ex9Space F` on the standard basis `Fin 2 ⊕ ℕ`. -/
noncomputable def ex9BasisComul (F : Type*) [CommRing F] :
    Fin 2 ⊕ ℕ → Ex9Space F ⊗[F] Ex9Space F
  | Sum.inl _ => 0
  | Sum.inr k =>
    let m := k / 3
    match k % 3 with
    | 0 => ex9E1 F ⊗ₜ[F] ex9F F (3 * m + 2)
    | 1 => ex9E2 F ⊗ₜ[F] ex9F F (3 * m + 2)
    | _ =>
      ex9E2 F ⊗ₜ[F] ex9F F (3 * m + 3) - ex9F F (3 * m + 3) ⊗ₜ[F] ex9E2 F -
        ex9E1 F ⊗ₜ[F] ex9F F (3 * m + 4) + ex9F F (3 * m + 4) ⊗ₜ[F] ex9E1 F

/-- Comultiplication `Δ` on `Ex9Space F` extended `F`-linearly from `ex9BasisComul F`. -/
noncomputable def ex9Comul (F : Type*) [CommRing F] :
    Ex9Space F →ₗ[F] Ex9Space F ⊗[F] Ex9Space F :=
  Finsupp.linearCombination F (ex9BasisComul F)

/-- Definitional unfolding of `ex9Comul`. -/
theorem ex9Comul_def (F : Type*) [CommRing F] :
    ex9Comul F = Finsupp.linearCombination F (ex9BasisComul F) := by rfl

/-- `ex9Comul F` vanishes on `e₁`. -/
@[simp, grind =]
theorem ex9Comul_e1 (F : Type*) [CommRing F] : ex9Comul F (ex9E1 F) = 0 := by
  simp [ex9Comul_def, ex9E1_def, ex9BasisComul]

/-- `ex9Comul F` vanishes on `e₂`. -/
@[simp, grind =]
theorem ex9Comul_e2 (F : Type*) [CommRing F] : ex9Comul F (ex9E2 F) = 0 := by
  simp [ex9Comul_def, ex9E2_def, ex9BasisComul]

/-- Evaluation `Δ(f_{3n-2}) = e₁ ⊗ f_{3n}` (`n = m + 1`). -/
@[simp, grind =]
theorem ex9Comul_f_mul3 (F : Type*) [CommRing F] (m : ℕ) :
    ex9Comul F (ex9F F (3 * m)) = ex9E1 F ⊗ₜ[F] ex9F F (3 * m + 2) := by
  simp [ex9Comul_def, ex9F_def, ex9BasisComul, show 3 * m / 3 = m by omega,
    show 3 * m % 3 = 0 by omega]

/-- Evaluation `Δ(f_{3n-1}) = e₂ ⊗ f_{3n}` (`n = m + 1`). -/
@[simp, grind =]
theorem ex9Comul_f_mul3_add1 (F : Type*) [CommRing F] (m : ℕ) :
    ex9Comul F (ex9F F (3 * m + 1)) = ex9E2 F ⊗ₜ[F] ex9F F (3 * m + 2) := by
  simp [ex9Comul_def, ex9F_def, ex9BasisComul, show (3 * m + 1) / 3 = m by omega,
    show (3 * m + 1) % 3 = 1 by omega]

/-- Evaluation `Δ(f_{3n}) = e₂ ⊗ f_{3n+1} - f_{3n+1} ⊗ e₂ - e₁ ⊗ f_{3n+2} + f_{3n+2} ⊗ e₁`
(`n = m + 1`). -/
@[simp, grind =]
theorem ex9Comul_f_mul3_add2 (F : Type*) [CommRing F] (m : ℕ) :
    ex9Comul F (ex9F F (3 * m + 2)) =
      ex9E2 F ⊗ₜ[F] ex9F F (3 * m + 3) - ex9F F (3 * m + 3) ⊗ₜ[F] ex9E2 F -
        ex9E1 F ⊗ₜ[F] ex9F F (3 * m + 4) + ex9F F (3 * m + 4) ⊗ₜ[F] ex9E1 F := by
  simp [ex9Comul_def, ex9F_def, ex9BasisComul, show (3 * m + 2) / 3 = m by omega,
    show (3 * m + 2) % 3 = 2 by omega]

private lemma ex9Comul_f_mul3_add3 (F : Type*) [CommRing F] (m : ℕ) :
    ex9Comul F (ex9F F (3 * m + 3)) = ex9E1 F ⊗ₜ[F] ex9F F (3 * m + 5) := by
  simpa only [show 3 * (m + 1) = 3 * m + 3 by omega,
    show 3 * (m + 1) + 2 = 3 * m + 5 by omega] using ex9Comul_f_mul3 F (m + 1)

private lemma ex9Comul_f_mul3_add4 (F : Type*) [CommRing F] (m : ℕ) :
    ex9Comul F (ex9F F (3 * m + 4)) = ex9E2 F ⊗ₜ[F] ex9F F (3 * m + 5) := by
  simpa only [show 3 * (m + 1) + 1 = 3 * m + 4 by omega,
    show 3 * (m + 1) + 2 = 3 * m + 5 by omega] using ex9Comul_f_mul3_add1 F (m + 1)

private lemma ex9Single_cases {F : Type*} [Semiring F] {P : Ex9Space F → Prop}
    (he1 : P (ex9E1 F)) (he2 : P (ex9E2 F)) (hf0 : ∀ m, P (ex9F F (3 * m)))
    (hf1 : ∀ m, P (ex9F F (3 * m + 1))) (hf2 : ∀ m, P (ex9F F (3 * m + 2)))
    (idx : Fin 2 ⊕ ℕ) : P (Finsupp.single idx 1) := by
  rcases idx with i | k
  · fin_cases i
    exacts [he1, he2]
  · have hk : 3 * (k / 3) + k % 3 = k := Nat.div_add_mod k 3
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h0 | h1 | h2
    · simpa only [ex9F_def, show 3 * (k / 3) = k by omega] using hf0 (k / 3)
    · simpa only [ex9F_def, show 3 * (k / 3) + 1 = k by omega] using hf1 (k / 3)
    · simpa only [ex9F_def, show 3 * (k / 3) + 2 = k by omega] using hf2 (k / 3)

private lemma ex9Space_induction {F : Type*} [Semiring F] {P : Ex9Space F → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : F) x, P x → P (r • x))
    (he1 : P (ex9E1 F)) (he2 : P (ex9E2 F)) (hf0 : ∀ m, P (ex9F F (3 * m)))
    (hf1 : ∀ m, P (ex9F F (3 * m + 1))) (hf2 : ∀ m, P (ex9F F (3 * m + 2)))
    (a : Ex9Space F) : P a := by
  refine Finsupp.induction_linear a h0 hadd fun idx r ↦ ?_
  rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single]
  exact hsmul r _ (ex9Single_cases he1 he2 hf0 hf1 hf2 idx)

private lemma linearMap_eq_zero_of_ex9Basis {F M : Type*} [Semiring F] [AddCommMonoid M]
    [Module F M] {φ : Ex9Space F →ₗ[F] M}
    (he1 : φ (ex9E1 F) = 0) (he2 : φ (ex9E2 F) = 0) (hf0 : ∀ m, φ (ex9F F (3 * m)) = 0)
    (hf1 : ∀ m, φ (ex9F F (3 * m + 1)) = 0) (hf2 : ∀ m, φ (ex9F F (3 * m + 2)) = 0) : φ = 0 :=
  LinearMap.ext fun a ↦ ex9Space_induction (P := fun x ↦ φ x = 0) (map_zero φ)
    (fun _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun r _ hx ↦ by rw [map_smul, hx, smul_zero]) he1 he2 hf0 hf1 hf2 a

private lemma dualAlgebra_eq_zero_of_ex9Basis {F : Type*} [CommRing F]
    {u : DualAlgebra (ex9Comul F)}
    (he1 : u (ex9E1 F) = 0) (he2 : u (ex9E2 F) = 0) (hf0 : ∀ m, u (ex9F F (3 * m)) = 0)
    (hf1 : ∀ m, u (ex9F F (3 * m + 1)) = 0) (hf2 : ∀ m, u (ex9F F (3 * m + 2)) = 0) : u = 0 := by
  have h0 : u.toDual = 0 := linearMap_eq_zero_of_ex9Basis he1 he2 hf0 hf1 hf2
  exact DualAlgebra.ext fun a ↦ congr($h0 a)

end Example9Defs

/-! ### 4. Right alternativity, dual identities, and non-local finiteness -/

section Theorem7Algebraic

/-- Coassociator of `ex9Comul F` on `e₁`. -/
@[simp, grind =]
theorem coassociator_ex9Comul_e1 (F : Type*) [CommRing F] :
    coassociator (ex9Comul F) (ex9E1 F) = 0 := by
  rw [coassociator_apply, ex9Comul_e1, map_zero, map_zero, map_zero, sub_self]

/-- Coassociator of `ex9Comul F` on `e₂`. -/
@[simp, grind =]
theorem coassociator_ex9Comul_e2 (F : Type*) [CommRing F] :
    coassociator (ex9Comul F) (ex9E2 F) = 0 := by
  rw [coassociator_apply, ex9Comul_e2, map_zero, map_zero, map_zero, sub_self]

private lemma coassociator_ex9Comul_of_e_tmul_f (F : Type*) [CommRing F] (e : Ex9Space F)
    (he : ex9Comul F e = 0) (m : ℕ) :
    (ex9Comul F).rTensor (Ex9Space F) (e ⊗ₜ[F] ex9F F (3 * m + 2)) -
      (TensorProduct.assoc F (Ex9Space F) (Ex9Space F) (Ex9Space F)).symm
        ((ex9Comul F).lTensor (Ex9Space F) (e ⊗ₜ[F] ex9F F (3 * m + 2))) =
      -((e ⊗ₜ[F] ex9E2 F) ⊗ₜ[F] ex9F F (3 * m + 3)) +
        (e ⊗ₜ[F] ex9F F (3 * m + 3)) ⊗ₜ[F] ex9E2 F +
        (e ⊗ₜ[F] ex9E1 F) ⊗ₜ[F] ex9F F (3 * m + 4) -
        (e ⊗ₜ[F] ex9F F (3 * m + 4)) ⊗ₜ[F] ex9E1 F := by
  simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, he, zero_tmul, zero_sub,
    ex9Comul_f_mul3_add2, tmul_add, tmul_sub, map_add, map_sub, TensorProduct.assoc_symm_tmul]
  abel

/-- Coassociator formula on `f_{3n-2}` (`n = m + 1`):
`Δ_Ass(f_{3n-2}) = -e₁ ⊗ e₂ ⊗ f_{3n+1} + e₁ ⊗ f_{3n+1} ⊗ e₂ + e₁ ⊗ e₁ ⊗ f_{3n+2} -
e₁ ⊗ f_{3n+2} ⊗ e₁`. -/
theorem coassociator_ex9Comul_f_mul3 (F : Type*) [CommRing F] (m : ℕ) :
    coassociator (ex9Comul F) (ex9F F (3 * m)) =
      -((ex9E1 F ⊗ₜ[F] ex9E2 F) ⊗ₜ[F] ex9F F (3 * m + 3)) +
        (ex9E1 F ⊗ₜ[F] ex9F F (3 * m + 3)) ⊗ₜ[F] ex9E2 F +
        (ex9E1 F ⊗ₜ[F] ex9E1 F) ⊗ₜ[F] ex9F F (3 * m + 4) -
        (ex9E1 F ⊗ₜ[F] ex9F F (3 * m + 4)) ⊗ₜ[F] ex9E1 F := by
  rw [coassociator_apply, ex9Comul_f_mul3]
  exact coassociator_ex9Comul_of_e_tmul_f F (ex9E1 F) (ex9Comul_e1 F) m

/-- Coassociator formula on `f_{3n-1}` (`n = m + 1`):
`Δ_Ass(f_{3n-1}) = -e₂ ⊗ e₂ ⊗ f_{3n+1} + e₂ ⊗ f_{3n+1} ⊗ e₂ + e₂ ⊗ e₁ ⊗ f_{3n+2} -
e₂ ⊗ f_{3n+2} ⊗ e₁`. -/
theorem coassociator_ex9Comul_f_mul3_add1 (F : Type*) [CommRing F] (m : ℕ) :
    coassociator (ex9Comul F) (ex9F F (3 * m + 1)) =
      -((ex9E2 F ⊗ₜ[F] ex9E2 F) ⊗ₜ[F] ex9F F (3 * m + 3)) +
        (ex9E2 F ⊗ₜ[F] ex9F F (3 * m + 3)) ⊗ₜ[F] ex9E2 F +
        (ex9E2 F ⊗ₜ[F] ex9E1 F) ⊗ₜ[F] ex9F F (3 * m + 4) -
        (ex9E2 F ⊗ₜ[F] ex9F F (3 * m + 4)) ⊗ₜ[F] ex9E1 F := by
  rw [coassociator_apply, ex9Comul_f_mul3_add1]
  exact coassociator_ex9Comul_of_e_tmul_f F (ex9E2 F) (ex9Comul_e2 F) m

/-- Coassociator formula on `f_{3n}` (`n = m + 1`):
`Δ_Ass(f_{3n}) = -e₁ ⊗ f_{3(n+1)} ⊗ e₂ + e₂ ⊗ f_{3(n+1)} ⊗ e₁ - e₂ ⊗ e₁ ⊗ f_{3(n+1)} +
e₁ ⊗ e₂ ⊗ f_{3(n+1)}`. -/
theorem coassociator_ex9Comul_f_mul3_add2 (F : Type*) [CommRing F] (m : ℕ) :
    coassociator (ex9Comul F) (ex9F F (3 * m + 2)) =
      -((ex9E1 F ⊗ₜ[F] ex9F F (3 * m + 5)) ⊗ₜ[F] ex9E2 F) +
        (ex9E2 F ⊗ₜ[F] ex9F F (3 * m + 5)) ⊗ₜ[F] ex9E1 F -
        (ex9E2 F ⊗ₜ[F] ex9E1 F) ⊗ₜ[F] ex9F F (3 * m + 5) +
        (ex9E1 F ⊗ₜ[F] ex9E2 F) ⊗ₜ[F] ex9F F (3 * m + 5) := by
  rw [coassociator_apply, ex9Comul_f_mul3_add2]
  simp only [map_add, map_sub, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, ex9Comul_e1,
    ex9Comul_e2, ex9Comul_f_mul3_add3, ex9Comul_f_mul3_add4, zero_tmul, tmul_zero,
    TensorProduct.assoc_symm_tmul]
  abel

/-- Every right-repeated associator `associator y x x` vanishes in `DualAlgebra (ex9Comul F)`. -/
theorem ex9_dual_associator_self_right (F : Type*) [CommRing F]
    (y x : DualAlgebra (ex9Comul F)) : _root_.associator y x x = 0 := by
  refine dualAlgebra_eq_zero_of_ex9Basis ?_ ?_ (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_)
  · rw [rho3_coassociator, coassociator_ex9Comul_e1, map_zero]
  · rw [rho3_coassociator, coassociator_ex9Comul_e2, map_zero]
  · rw [rho3_coassociator, coassociator_ex9Comul_f_mul3]
    simp only [map_add, map_sub, map_neg, rho3_tmul, DualAlgebra.toDual_apply]; ring
  · rw [rho3_coassociator, coassociator_ex9Comul_f_mul3_add1]
    simp only [map_add, map_sub, map_neg, rho3_tmul, DualAlgebra.toDual_apply]; ring
  · rw [rho3_coassociator, coassociator_ex9Comul_f_mul3_add2]
    simp only [map_add, map_sub, map_neg, rho3_tmul, DualAlgebra.toDual_apply]; ring

/-- Over any commutative ring `F` (including characteristic `2`), `DualAlgebra (ex9Comul F)`
satisfies the right-alternative identity `(y * x) * x = y * (x * x)`. -/
theorem ex9_dual_right_alt (F : Type*) [CommRing F] (y x : DualAlgebra (ex9Comul F)) :
    (y * x) * x = y * (x * x) := by
  simpa only [_root_.associator_apply, sub_eq_zero] using ex9_dual_associator_self_right F y x

/-- Left-iterated threefold comultiplication `(Δ ⊗ id ⊗ id) ∘ (Δ ⊗ id) ∘ Δ` vanishes identically
on `Ex9Space F`. -/
theorem ex9_iteratedLeftComul_eq_zero (F : Type*) [CommRing F] :
    ((ex9Comul F).rTensor (Ex9Space F)).rTensor (Ex9Space F) ∘ₗ
      (ex9Comul F).rTensor (Ex9Space F) ∘ₗ ex9Comul F = 0 :=
  linearMap_eq_zero_of_ex9Basis (by simp) (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) fun m ↦ by
    simp [ex9Comul_f_mul3_add2, ex9Comul_f_mul3_add3, ex9Comul_f_mul3_add4]

private lemma dual_mul_left_four_apply {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    (Δ : C →ₗ[R] C ⊗[R] C) (x y z t : DualAlgebra Δ) (a : C) :
    (((x * y) * z) * t) a =
      TensorProduct.dualDistrib R ((C ⊗[R] C) ⊗[R] C) C
        (rho3 R C ((x.toDual ⊗ₜ[R] y.toDual) ⊗ₜ[R] z.toDual) ⊗ₜ[R] t.toDual)
        ((((Δ.rTensor C).rTensor C) ∘ₗ (Δ.rTensor C) ∘ₗ Δ) a) := by
  have heq : TensorProduct.dualDistrib R ((C ⊗[R] C) ⊗[R] C) C
        (rho3 R C ((x.toDual ⊗ₜ[R] y.toDual) ⊗ₜ[R] z.toDual) ⊗ₜ[R] t.toDual) ∘ₗ
        (((Δ.rTensor C).rTensor C) ∘ₗ Δ.rTensor C) =
      TensorProduct.dualDistrib R C C (((x * y) * z).toDual ⊗ₜ[R] t.toDual) :=
    TensorProduct.ext' fun u v ↦ by
      simp [rho3_rTensor_comul]
  simpa only [DualAlgebra.mul_apply, LinearMap.comp_apply] using congr($heq (Δ a)).symm

/-- Over any commutative ring `F`, `DualAlgebra (ex9Comul F)` satisfies the four-factor left
nilpotency identity `((x * y) * z) * t = 0`. -/
theorem ex9_dual_mul_left_four_eq_zero (F : Type*) [CommRing F]
    (x y z t : DualAlgebra (ex9Comul F)) : ((x * y) * z) * t = 0 := by
  ext a
  rw [dual_mul_left_four_apply, ex9_iteratedLeftComul_eq_zero, LinearMap.zero_apply, map_zero,
    DualAlgebra.zero_apply]

private lemma dual_mul_right_left_three_apply {R C : Type*} [CommRing R] [AddCommGroup C]
    [Module R C] (Δ : C →ₗ[R] C ⊗[R] C) (f g h k : DualAlgebra Δ) (a : C) :
    (f * ((g * h) * k)) a =
      TensorProduct.dualDistrib R C ((C ⊗[R] C) ⊗[R] C)
        (f.toDual ⊗ₜ[R] rho3 R C ((g.toDual ⊗ₜ[R] h.toDual) ⊗ₜ[R] k.toDual))
        ((((Δ.rTensor C).lTensor C) ∘ₗ (Δ.lTensor C) ∘ₗ Δ) a) := by
  have heq : TensorProduct.dualDistrib R C ((C ⊗[R] C) ⊗[R] C)
        (f.toDual ⊗ₜ[R] rho3 R C ((g.toDual ⊗ₜ[R] h.toDual) ⊗ₜ[R] k.toDual)) ∘ₗ
        (((Δ.rTensor C).lTensor C) ∘ₗ Δ.lTensor C) =
      TensorProduct.dualDistrib R C C (f.toDual ⊗ₜ[R] ((g * h) * k).toDual) :=
    TensorProduct.ext' fun u v ↦ by
      simp [rho3_rTensor_comul]
  simpa only [DualAlgebra.mul_apply, LinearMap.comp_apply] using congr($heq (Δ a)).symm

private lemma ex9_psi_e_tmul_f (F : Type*) [CommRing F] (e : Ex9Space F) (m : ℕ) :
    (((ex9Comul F).rTensor (Ex9Space F)).lTensor (Ex9Space F) ∘ₗ
        (ex9Comul F).lTensor (Ex9Space F)) (e ⊗ₜ[F] ex9F F (3 * m + 2)) =
      -(e ⊗ₜ[F] ((ex9E1 F ⊗ₜ[F] ex9F F (3 * m + 5)) ⊗ₜ[F] ex9E2 F)) +
        e ⊗ₜ[F] ((ex9E2 F ⊗ₜ[F] ex9F F (3 * m + 5)) ⊗ₜ[F] ex9E1 F) := by
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, ex9Comul_f_mul3_add2, map_add, map_sub,
    LinearMap.rTensor_tmul, ex9Comul_e1, ex9Comul_e2, ex9Comul_f_mul3_add3, ex9Comul_f_mul3_add4,
    zero_tmul, tmul_add, tmul_sub, tmul_zero]
  abel

/-- Over any commutative ring `F`, `DualAlgebra (ex9Comul F)` satisfies `f * ((g * h) * g) = 0`. -/
theorem ex9_dual_right_moufang_rhs_eq_zero (F : Type*) [CommRing F]
    (f g h : DualAlgebra (ex9Comul F)) : f * ((g * h) * g) = 0 := by
  refine dualAlgebra_eq_zero_of_ex9Basis ?_ ?_ (fun m ↦ ?_) (fun m ↦ ?_) (fun m ↦ ?_)
  · rw [dual_mul_right_left_three_apply]; simp
  · rw [dual_mul_right_left_three_apply]; simp
  · rw [dual_mul_right_left_three_apply, ← LinearMap.comp_assoc, LinearMap.comp_apply,
      ex9Comul_f_mul3, ex9_psi_e_tmul_f]
    simp only [map_add, map_neg, TensorProduct.dualDistrib_apply, rho3_tmul,
      DualAlgebra.toDual_apply]
    ring
  · rw [dual_mul_right_left_three_apply, ← LinearMap.comp_assoc, LinearMap.comp_apply,
      ex9Comul_f_mul3_add1, ex9_psi_e_tmul_f]
    simp only [map_add, map_neg, TensorProduct.dualDistrib_apply, rho3_tmul,
      DualAlgebra.toDual_apply]
    ring
  · rw [dual_mul_right_left_three_apply]
    simp [ex9Comul_f_mul3_add2, ex9Comul_f_mul3_add3, ex9Comul_f_mul3_add4]

/-- Over any commutative ring `F` (including characteristic `2`), `(Ex9Space F, ex9Comul F)` is a
right-alternative coalgebra. -/
theorem ex9_isRightAlternativeCoalgebra (F : Type*) [CommRing F] :
    IsRightAlternativeCoalgebra (ex9Comul F) := by
  rw [isRightAlternativeCoalgebra_iff]
  refine ⟨ex9_dual_right_alt F, fun x y z ↦ ?_⟩
  rw [ex9_dual_mul_left_four_eq_zero F x y z y, ex9_dual_right_moufang_rhs_eq_zero F x y z]

/-- Balanced twofold comultiplication `(Δ ⊗ Δ) ∘ Δ` vanishes identically on `Ex9Space F`. -/
theorem ex9_map_comul_comp_comul_eq_zero (F : Type*) [CommRing F] :
    TensorProduct.map (ex9Comul F) (ex9Comul F) ∘ₗ ex9Comul F = 0 :=
  linearMap_eq_zero_of_ex9Basis (by simp) (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) fun m ↦ by
    simp [ex9Comul_f_mul3_add2]

private lemma dual_mul_two_two_apply {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
    (Δ : C →ₗ[R] C ⊗[R] C) (x y z t : DualAlgebra Δ) (a : C) :
    ((x * y) * (z * t)) a =
      TensorProduct.dualDistrib R (C ⊗[R] C) (C ⊗[R] C)
        (rho2 R C (x.toDual ⊗ₜ[R] y.toDual) ⊗ₜ[R] rho2 R C (z.toDual ⊗ₜ[R] t.toDual))
        ((TensorProduct.map Δ Δ ∘ₗ Δ) a) := by
  have heq : TensorProduct.dualDistrib R (C ⊗[R] C) (C ⊗[R] C)
        (rho2 R C (x.toDual ⊗ₜ[R] y.toDual) ⊗ₜ[R] rho2 R C (z.toDual ⊗ₜ[R] t.toDual)) ∘ₗ
        TensorProduct.map Δ Δ =
      TensorProduct.dualDistrib R C C ((x * y).toDual ⊗ₜ[R] (z * t).toDual) :=
    TensorProduct.ext' fun u v ↦ by simp [rho2_def]
  simpa only [DualAlgebra.mul_apply, LinearMap.comp_apply] using congr($heq (Δ a)).symm

/-- Over any commutative ring `F`, `DualAlgebra (ex9Comul F)` is metabelian:
`(x * y) * (z * t) = 0` for all `x, y, z, t`. -/
theorem ex9_dual_mul_two_two_eq_zero (F : Type*) [CommRing F]
    (x y z t : DualAlgebra (ex9Comul F)) : (x * y) * (z * t) = 0 := by
  ext a
  rw [dual_mul_two_two_apply, ex9_map_comul_comp_comul_eq_zero, LinearMap.zero_apply, map_zero,
    DualAlgebra.zero_apply]

end Theorem7Algebraic

section Theorem7NonLocallyFinite

private lemma ex9E1_ne_zero (F : Type*) [Field F] : ex9E1 F ≠ 0 := by simp [ex9E1_def]
private lemma ex9E2_ne_zero (F : Type*) [Field F] : ex9E2 F ≠ 0 := by simp [ex9E2_def]
private lemma ex9F_ne_zero (F : Type*) [Field F] (k : ℕ) : ex9F F k ≠ 0 := by simp [ex9F_def]

private lemma ex9_mem_of_comul_eq_tmul {F : Type*} [Field F] {B : Submodule F (Ex9Space F)}
    (hB : IsSubcoalgebra (ex9Comul F) B) {x e : Ex9Space F} (hx : x ∈ B) (he : e ≠ 0) {m : ℕ}
    (hΔ : ex9Comul F x = e ⊗ₜ[F] ex9F F (3 * m + 2)) :
    e ∈ B ∧ ex9F F (3 * m + 2) ∈ B :=
  tmul_mem_range_subtype_imp he (ex9F_ne_zero F (3 * m + 2))
    (hΔ ▸ (isSubcoalgebra_iff (ex9Comul F) B).mp hB _ hx)

private lemma ex9_mem_of_f_mul3_add2_mem {F : Type*} [Field F] {B : Submodule F (Ex9Space F)}
    (hB : IsSubcoalgebra (ex9Comul F) B) {m : ℕ} (hm : ex9F F (3 * m + 2) ∈ B) :
    ex9F F (3 * m + 3) ∈ B ∧ ex9F F (3 * m + 4) ∈ B := by
  have hmem := (isSubcoalgebra_iff (ex9Comul F) B).mp hB _ hm
  let a : Fin 4 → Ex9Space F
    | 0 => ex9E2 F | 1 => -ex9E1 F | 2 => -ex9F F (3 * m + 3) | 3 => ex9F F (3 * m + 4)
  let idx : Fin 4 → Fin 2 ⊕ ℕ
    | 0 => Sum.inr (3 * m + 3) | 1 => Sum.inr (3 * m + 4) | 2 => Sum.inl 1 | 3 => Sum.inl 0
  let b : Fin 4 → Ex9Space F := (Finsupp.basisSingleOne (ι := Fin 2 ⊕ ℕ) (R := F)) ∘ idx
  have hidx : Function.Injective idx := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [idx]
  have hb_li : LinearIndependent F b :=
    (Finsupp.basisSingleOne (ι := Fin 2 ⊕ ℕ) (R := F)).linearIndependent.comp idx hidx
  have hsum : (∑ i : Fin 4, a i ⊗ₜ[F] b i) = ex9Comul F (ex9F F (3 * m + 2)) := by
    rw [Fin.sum_univ_four, ex9Comul_f_mul3_add2]
    simp only [a, b, idx, Function.comp_apply, Finsupp.coe_basisSingleOne, neg_tmul, ex9E1_def,
      ex9E2_def, ex9F_def]
    abel
  have ha := lemma2_left_mem hb_li (hsum.symm ▸ hmem)
  exact ⟨by simpa [a] using B.neg_mem (ha 2), by simpa [a] using ha 3⟩

/-- Over any field `F`, the subcoalgebra of `(Ex9Space F, ex9Comul F)` generated by `{f₁, f₂}` is
the entire coalgebra `⊤`. -/
theorem ex9_subcoalgebraGenerated_eq_top (F : Type*) [Field F] :
    subcoalgebraGenerated (ex9Comul F) {ex9F F 0, ex9F F 1} = ⊤ := by
  let B := subcoalgebraGenerated (ex9Comul F) {ex9F F 0, ex9F F 1}
  have hB := isSubcoalgebra_subcoalgebraGenerated (ex9Comul F) {ex9F F 0, ex9F F 1}
  have hsub := subset_subcoalgebraGenerated (ex9Comul F) {ex9F F 0, ex9F F 1}
  have hf0_init : ex9F F 0 ∈ B := hsub (by simp)
  have hf1_init : ex9F F 1 ∈ B := hsub (by simp)
  have he1 : ex9E1 F ∈ B :=
    (ex9_mem_of_comul_eq_tmul hB hf0_init (ex9E1_ne_zero F) (ex9Comul_f_mul3 F 0)).1
  have he2 : ex9E2 F ∈ B :=
    (ex9_mem_of_comul_eq_tmul hB hf1_init (ex9E2_ne_zero F) (ex9Comul_f_mul3_add1 F 0)).1
  have hall : ∀ m : ℕ, ex9F F (3 * m) ∈ B ∧ ex9F F (3 * m + 1) ∈ B ∧ ex9F F (3 * m + 2) ∈ B := by
    intro m; induction m with
    | zero =>
      exact ⟨hf0_init, hf1_init,
        (ex9_mem_of_comul_eq_tmul hB hf0_init (ex9E1_ne_zero F) (ex9Comul_f_mul3 F 0)).2⟩
    | succ m ih =>
      obtain ⟨h3, h4⟩ := ex9_mem_of_f_mul3_add2_mem hB ih.2.2
      have h3' : ex9F F (3 * (m + 1)) ∈ B := by
        simpa only [show 3 * (m + 1) = 3 * m + 3 by omega] using h3
      have h4' : ex9F F (3 * (m + 1) + 1) ∈ B := by
        simpa only [show 3 * (m + 1) + 1 = 3 * m + 4 by omega] using h4
      exact ⟨h3', h4',
        (ex9_mem_of_comul_eq_tmul hB h3' (ex9E1_ne_zero F) (ex9Comul_f_mul3 F (m + 1))).2⟩
  refine top_unique fun x _ ↦ ex9Space_induction B.zero_mem (fun _ _ ↦ B.add_mem)
    (fun r _ ↦ B.smul_mem r) he1 he2 (fun m ↦ (hall m).1) (fun m ↦ (hall m).2.1)
    (fun m ↦ (hall m).2.2) x

/-- Over any field `F`, the coalgebra `(Ex9Space F, ex9Comul F)` is not locally finite. -/
theorem ex9_not_isLocallyFinite (F : Type*) [Field F] : ¬ IsLocallyFinite (ex9Comul F) := by
  intro hloc
  have hfin_sub : Module.Finite F (subcoalgebraGenerated (ex9Comul F) {ex9F F 0, ex9F F 1}) :=
    (isLocallyFinite_iff (ex9Comul F)).mp hloc {ex9F F 0, ex9F F 1} (Set.toFinite _)
  rw [ex9_subcoalgebraGenerated_eq_top F] at hfin_sub
  have hfin_space : Module.Finite F (Ex9Space F) := Module.Finite.equiv Submodule.topEquiv
  rcases Module.finite_finsupp_self_iff.mp hfin_space with hsub | hfin_idx
  · exact not_subsingleton F hsub
  · exact not_finite (Fin 2 ⊕ ℕ)

/-- Over any field `F` (without characteristic restriction), `(Ex9Space F, ex9Comul F)` is a
right-alternative, non-locally finite coalgebra whose dual algebra satisfies both
`(x * y) * (z * t) = 0` and `((x * y) * z) * t = 0`. -/
theorem thm7_ex9_rightAlternativeCoalgebra (F : Type*) [Field F] :
    IsRightAlternativeCoalgebra (ex9Comul F) ∧
      ¬ IsLocallyFinite (ex9Comul F) ∧
      (∀ x y z t : DualAlgebra (ex9Comul F), (x * y) * (z * t) = 0) ∧
      (∀ x y z t : DualAlgebra (ex9Comul F), ((x * y) * z) * t = 0) :=
  ⟨ex9_isRightAlternativeCoalgebra F, ex9_not_isLocallyFinite F,
    ex9_dual_mul_two_two_eq_zero F, ex9_dual_mul_left_four_eq_zero F⟩

end Theorem7NonLocallyFinite

end Papers.arxiv_2111_13765

end

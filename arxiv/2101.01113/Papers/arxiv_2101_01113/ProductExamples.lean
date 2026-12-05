module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Li, Ying Hou, Liangyun Chen, "Product
   and complex structures on 3-Bihom-Lie algebras", arXiv:2101.01113 (v1),
   https://arxiv.org/abs/2101.01113. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01113.SpecialProductStructures
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples and Counterexamples of Product Structures on $3$-Bihom-Lie Algebras

This module formalizes the examples in Section 3.5 of Juan Li, Ying Hou, and Liangyun Chen,
*Product and complex structures on 3-Bihom-Lie algebras* (`arXiv:2101.01113v1`), together with
concrete counterexamples documenting the Section 3 errata:

1. **Finite-dimensional diagonal and table helpers**: `diagEnd`, `trilinearOfIntTable`,
   `trilinearComp`, decidable integer-table criteria for `IsBihom3LieBracket` and product
   structures, and Yau's twist `yauTwistBracket` with `IsBihom3LieBracket.of_threeLie_yauTwist`.
2. **Corollary 3.18 counterexample** (`cor318Algebra`, `cor318E`): a $2$-dimensional
   $3$-Bihom-Lie algebra with `α = β = 0` admitting a strict product structure that is not
   perfect.
3. **Example 3.19** (`ex319Algebra`, `ex319E1`, `ex319E2`, `ex319E3`): a $3$-dimensional
   $3$-Bihom-Lie algebra exhibiting perfect/abelian and strong abelian product structures,
   together with a counterexample showing `ex319E3` is strong abelian yet not strict.
4. **Example 3.20 and Yau's twist** (`ex320UntwistedBracket`, `ex320Algebra`, `ex320E1`,
   `ex320E2`, `ex320E3`): verification that the untwisted $4$-dimensional $3$-Lie algebra fails
   `bihom_skew_right` under `(α, β)` while its Yau twist forms a genuine $3$-Bihom-Lie algebra
   with three perfect and abelian product structures.

## Main declarations

- `diagEnd`, `trilinearOfIntTable`, `trilinearComp`: diagonal endomorphisms and integer-table
  trilinear maps on `Fin n → K`.
- `yauTwistBracket`, `IsBihom3LieBracket.of_threeLie_yauTwist`: Yau's twist turning a $3$-Lie
  bracket with commuting automorphisms `α, β` into a $3$-Bihom-Lie algebra.
- `cor318Algebra`, `cor318E`: counterexample to the un-repaired Corollary 3.18.
- `ex319Algebra`, `ex319E1`, `ex319E2`, `ex319E3`: Example 3.19 structures and counterexample.
- `ex320UntwistedBracket`, `ex320Algebra`, `ex320E1`, `ex320E2`, `ex320E3`: Example 3.20
  untwisted failure, Yau-twisted algebra, and three perfect/abelian product structures.

## Source correspondence

From `main.tex` (Section 3.5, `arXiv:2101.01113v1`):
- Corollary 3.18 (l. 384–386): `cor318Algebra`, `cor318E`, `cor318E_isStrictProductStructure`,
  `cor318E_not_isPerfectProductStructure`.
- Example 3.19 (`\label{ex}`, l. 388–425): `ex319Algebra`, `ex319E1`, `ex319E2`, `ex319E3`.
- Example 3.20 (`\label{ex1}`, l. 427–483): `ex320UntwistedBracket`,
  `ex320Untwisted_not_isBihom3LieBracket`, `IsBihom3LieBracket.of_threeLie_yauTwist`,
  `ex320Algebra`, `ex320E1`, `ex320E2`, `ex320E3`.

## Formalization notes

1. **Corollary 3.18 (`main.tex`, l. 384–386)**: claims every strict product structure is
   perfect without assuming surjectivity of `α` and `β`. Over `[Field K] [NeZero (2 : K)]`,
   `cor318Algebra` (`α = β = 0`, `[e₀, e₁, e₀] = e₀` on `K²`) and `cor318E = diag(1, -1)`
   satisfy `IsStrictProductStructure` while failing `IsPerfectProductStructure` (`cor318E e₀ =
   e₀ ≠ -e₀ = [cor318E e₀, cor318E e₁, cor318E e₀]`).
2. **Example 3.19 (`main.tex`, l. 424)**: claims `E₃ = diag(1, 1, -1)` is both a strong abelian
   product structure and a strict product structure. Over `[Field K] [NeZero (2 : K)]`, `ex319E3`
   is indeed strong abelian (`ex319E3_isStrongAbelianProductStructure`), yet fails strictness
   because `ex319E3 [e₂, e₀, e₁] = -e₁ ≠ e₁ = [ex319E3 e₂, e₀, e₁]`.
3. **Example 3.20 (`main.tex`, l. 427–452)**: defines the $4$-dimensional $3$-Lie bracket
   `[e₀, e₁, e₂] = e₃`, `[e₁, e₂, e₃] = e₀`, `[e₀, e₂, e₃] = e₁`, `[e₀, e₁, e₃] = e₂` (extended
   skew-symmetrically) together with `α = diag(-1, 1, 1, -1)` and `β = diag(-1, -1, 1, 1)` and
   asserts `(L, [·, ·, ·], α, β)` is a $3$-Bihom-Lie algebra. Directly equipping the untwisted
   $3$-Lie bracket with `(α, β)` fails `bihom_skew_right` at `(e₀, e₁, e₂)` when `char K ≠ 2`
   (`[β e₀, β e₁, α e₂] = e₃ ≠ -e₃ = -[β e₀, β e₂, α e₁]`). Applying Yau's twist
   `[x, y, z]_{α,β} = [α x, α y, β z]` yields a valid $3$-Bihom-Lie algebra `ex320Algebra` on
   which `ex320E1`, `ex320E2`, and `ex320E3` are all perfect and abelian product structures.
-/

public section

namespace Papers.arxiv_2101_01113

universe u v

/-! ### 1. Diagonal Endomorphisms and Integer-Table Trilinear Maps -/

section LinearHelpers

private theorem one_ne_neg_one {K : Type u} [Field K] [NeZero (2 : K)] : (1 : K) ≠ -1 := by
  intro h
  apply two_ne_zero (α := K)
  calc
    (2 : K) = 1 + 1 := one_add_one_eq_two.symm
    _ = 1 + (-1) := by nth_rw 2 [h]
    _ = 0 := add_neg_cancel 1

private theorem neg_one_ne_one {K : Type u} [Field K] [NeZero (2 : K)] : (-1 : K) ≠ 1 :=
  one_ne_neg_one.symm

/-- Diagonal `R`-linear endomorphism of `Fin n → R` with diagonal entries `d : Fin n → R`. -/
@[expose] def diagEnd {R : Type u} {n : ℕ} [CommRing R] (d : Fin n → R) :
    Module.End R (Fin n → R) where
  toFun x i := d i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp [mul_left_comm]

/-- Definitional unfolding of `diagEnd`. -/
theorem diagEnd_def {R : Type u} {n : ℕ} [CommRing R] (d : Fin n → R) :
    (diagEnd d : (Fin n → R) → (Fin n → R)) = fun x i ↦ d i * x i := rfl

/-- Coordinate action of a diagonal endomorphism `diagEnd d`. -/
@[simp, grind =]
theorem diagEnd_apply {R : Type u} {n : ℕ} [CommRing R] (d : Fin n → R) (x : Fin n → R)
    (i : Fin n) : diagEnd d x i = d i * x i := rfl

/-- Composition of two diagonal endomorphisms multiplies their diagonals pointwise. -/
@[simp]
theorem diagEnd_comp {R : Type u} {n : ℕ} [CommRing R] (d₁ d₂ : Fin n → R) :
    (diagEnd d₁).comp (diagEnd d₂) = diagEnd (fun i ↦ d₁ i * d₂ i) :=
  LinearMap.ext fun x ↦ funext fun i ↦ by simp [mul_assoc]

/-- Diagonal endomorphisms commute under composition. -/
theorem diagEnd_comm {R : Type u} {n : ℕ} [CommRing R] (d₁ d₂ : Fin n → R) :
    (diagEnd d₁).comp (diagEnd d₂) = (diagEnd d₂).comp (diagEnd d₁) :=
  LinearMap.ext fun x ↦ funext fun i ↦ by
    simp only [LinearMap.comp_apply, diagEnd_apply]
    rw [mul_left_comm]

/-- The diagonal endomorphism with all entries `1` is the identity `1`. -/
@[simp]
theorem diagEnd_one {R : Type u} {n : ℕ} [CommRing R] :
    diagEnd (fun _ : Fin n ↦ (1 : R)) = 1 :=
  LinearMap.ext fun x ↦ funext fun i ↦ by simp

/-- Action of `diagEnd d` on a standard basis vector `Pi.single i 1`. -/
@[simp]
theorem diagEnd_single {R : Type u} {n : ℕ} [CommRing R] (d : Fin n → R) (i : Fin n) :
    diagEnd d (Pi.single i (1 : R)) = d i • Pi.single i (1 : R) := by
  ext j
  by_cases h : j = i <;> simp [h]

/-- Action of `diagEnd d` on `Pi.basisFun R (Fin n) i`. -/
theorem diagEnd_basisFun {R : Type u} {n : ℕ} [CommRing R] (d : Fin n → R) (i : Fin n) :
    diagEnd d (Pi.basisFun R (Fin n) i) = d i • Pi.basisFun R (Fin n) i := by
  simp [Pi.basisFun_apply]

/-- A diagonal endomorphism whose entries satisfy `d i * d i = 1` satisfies `E ^ 2 = 1`. -/
theorem diagEnd_sq_eq_one {R : Type u} {n : ℕ} [CommRing R] {d : Fin n → R}
    (hd : ∀ i : Fin n, d i * d i = 1) : diagEnd d ^ 2 = 1 :=
  LinearMap.ext fun x ↦ funext fun i ↦ by
    simp [pow_two, mul_apply_eq_comp, ← mul_assoc, hd i]

/-- If `d i ≠ 1` at some coordinate `i`, then `diagEnd d ≠ 1`. -/
theorem diagEnd_ne_one_of {R : Type u} {n : ℕ} [CommRing R] {d : Fin n → R}
    (i : Fin n) (hi : d i ≠ 1) : diagEnd d ≠ 1 := by
  intro h
  have heq := congr_fun (LinearMap.congr_fun h (Pi.single i 1)) i
  simp only [diagEnd_apply, Pi.single_eq_same, mul_one, one_apply_eq_self] at heq
  exact hi heq

/-- If `d i ≠ -1` at some coordinate `i`, then `diagEnd d ≠ -1`. -/
theorem diagEnd_ne_neg_one_of {R : Type u} {n : ℕ} [CommRing R] {d : Fin n → R}
    (i : Fin n) (hi : d i ≠ -1) : diagEnd d ≠ -1 := by
  intro h
  have heq := congr_fun (LinearMap.congr_fun h (Pi.single i 1)) i
  simp only [diagEnd_apply, Pi.single_eq_same, mul_one, LinearMap.neg_apply, Pi.neg_apply,
    one_apply_eq_self] at heq
  exact hi heq

/-- Construct an `R`-trilinear map on `Fin n → R` from an integer structure-constant table
`c : Fin n → Fin n → Fin n → Fin n → ℤ`. -/
@[expose] noncomputable def trilinearOfIntTable {R : Type u} {n : ℕ} [CommRing R]
    (c : Fin n → Fin n → Fin n → Fin n → ℤ) :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] (Fin n → R) :=
  (Pi.basisFun R (Fin n)).constr R fun i ↦
    (Pi.basisFun R (Fin n)).constr R fun j ↦
      (Pi.basisFun R (Fin n)).constr R fun k l ↦ (c i j k l : R)

/-- Definitional unfolding of `trilinearOfIntTable`. -/
theorem trilinearOfIntTable_def {R : Type u} {n : ℕ} [CommRing R]
    (c : Fin n → Fin n → Fin n → Fin n → ℤ) :
    trilinearOfIntTable (R := R) c =
      (Pi.basisFun R (Fin n)).constr R fun i ↦
        (Pi.basisFun R (Fin n)).constr R fun j ↦
          (Pi.basisFun R (Fin n)).constr R fun k l ↦ (c i j k l : R) := rfl

/-- Evaluation of `trilinearOfIntTable c` on standard basis vectors `Pi.basisFun R (Fin n)`. -/
@[grind =]
theorem trilinearOfIntTable_basisFun {R : Type u} {n : ℕ} [CommRing R]
    (c : Fin n → Fin n → Fin n → Fin n → ℤ) (i j k : Fin n) :
    trilinearOfIntTable (R := R) c
      (Pi.basisFun R (Fin n) i) (Pi.basisFun R (Fin n) j) (Pi.basisFun R (Fin n) k) =
      fun l ↦ (c i j k l : R) := by
  simp [trilinearOfIntTable]

/-- Evaluation of `trilinearOfIntTable c` on `Pi.single i 1`. -/
@[simp, grind =]
theorem trilinearOfIntTable_single {R : Type u} {n : ℕ} [CommRing R]
    (c : Fin n → Fin n → Fin n → Fin n → ℤ) (i j k : Fin n) :
    trilinearOfIntTable (R := R) c
      (Pi.single i (1 : R)) (Pi.single j (1 : R)) (Pi.single k (1 : R)) =
      fun l ↦ (c i j k l : R) := by
  simpa only [Pi.basisFun_apply] using trilinearOfIntTable_basisFun (R := R) c i j k

/-- Compose a trilinear map `b` on the output with `f₀` and on the inputs with `f₁, f₂, f₃`. -/
@[expose] def trilinearComp {R : Type u} {V : Type v}
    [CommRing R] [AddCommGroup V] [Module R V]
    (f₀ f₁ f₂ f₃ : Module.End R V) (b : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) :
    V →ₗ[R] V →ₗ[R] V →ₗ[R] V where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦ f₀ (b (f₁ x) (f₂ y) (f₃ z))
          map_add' := fun z₁ z₂ ↦ by simp
          map_smul' := fun r z ↦ by simp }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by simp
      map_smul' := fun r y ↦ LinearMap.ext fun z ↦ by simp }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp
  map_smul' r x := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by simp

/-- Pointwise evaluation of `trilinearComp`. -/
@[simp, grind =]
theorem trilinearComp_apply {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]
    (f₀ f₁ f₂ f₃ : Module.End R V) (b : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (x y z : V) :
    trilinearComp f₀ f₁ f₂ f₃ b x y z = f₀ (b (f₁ x) (f₂ y) (f₃ z)) := rfl

private theorem vector_eq_sum_basisFun {R : Type u} {n : ℕ} [CommRing R] (v : Fin n → R) :
    v = ∑ m : Fin n, v m • Pi.basisFun R (Fin n) m := by
  ext l
  simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]

/-- Integer expression for the nested bracket in the $3$-BiHom-Jacobi identity on basis
vectors with integer diagonal twists `a, b : Fin n → ℤ`. -/
@[expose] def jacobiIntSum {n : ℕ} (a b : Fin n → ℤ) (c : Fin n → Fin n → Fin n → Fin n → ℤ)
    (i₁ i₂ i₃ i₄ i₅ l : Fin n) : ℤ :=
  ∑ m : Fin n, b i₁ * b i₁ * (b i₂ * b i₂) *
    (b i₃ * b i₄ * a i₅ * c i₃ i₄ i₅ m) * c i₁ i₂ m l

/-- Verify `IsBihom3LieBracket` for `trilinearOfIntTable c` with diagonal twists `a, b` from
decidable identities on `ℤ`. -/
theorem isBihom3LieBracket_trilinearOfIntTable {R : Type u} {n : ℕ} [CommRing R]
    (a b : Fin n → ℤ) (c : Fin n → Fin n → Fin n → Fin n → ℤ)
    (hα : ∀ i j k l : Fin n, a l * c i j k l = a i * a j * a k * c i j k l)
    (hβ : ∀ i j k l : Fin n, b l * c i j k l = b i * b j * b k * c i j k l)
    (hskewL : ∀ i j k l : Fin n, b i * b j * a k * c i j k l = -(b j * b i * a k * c j i k l))
    (hskewR : ∀ i j k l : Fin n, b i * b j * a k * c i j k l = -(b i * b k * a j * c i k j l))
    (hjac : ∀ i₁ i₂ i₃ i₄ i₅ l : Fin n,
      jacobiIntSum a b c i₁ i₂ i₃ i₄ i₅ l =
        jacobiIntSum a b c i₄ i₅ i₁ i₂ i₃ l -
        jacobiIntSum a b c i₃ i₅ i₁ i₂ i₄ l +
        jacobiIntSum a b c i₃ i₄ i₁ i₂ i₅ l) :
    IsBihom3LieBracket (trilinearOfIntTable (R := R) c)
      (diagEnd (fun i ↦ (a i : R))) (diagEnd (fun i ↦ (b i : R))) := by
  let bas := Pi.basisFun R (Fin n)
  let br := trilinearOfIntTable (R := R) c
  let α := diagEnd (fun i ↦ (a i : R))
  let β := diagEnd (fun i ↦ (b i : R))
  have hjac_eval : ∀ u v x y z l : Fin n,
      br (β (β (bas u))) (β (β (bas v))) (br (β (bas x)) (β (bas y)) (α (bas z))) l =
        ((jacobiIntSum a b c u v x y z l : ℤ) : R) := by
    intro u v x y z l
    set w := br (β (bas x)) (β (bas y)) (α (bas z))
    have hw : ∀ m : Fin n, w m = ((b x * b y * a z * c x y z m : ℤ) : R) := fun m ↦ by
      simp only [w, br, bas, α, β, diagEnd_basisFun, map_smul, LinearMap.smul_apply,
        trilinearOfIntTable_basisFun, Pi.smul_apply, smul_eq_mul, ← Int.cast_mul]
      exact congrArg (fun z : ℤ ↦ (z : R)) (by ac_rfl)
    have hwsum : w = ∑ m : Fin n, w m • bas m := vector_eq_sum_basisFun w
    calc
      br (β (β (bas u))) (β (β (bas v))) w l
          = ∑ m : Fin n, w m * br (β (β (bas u))) (β (β (bas v))) (bas m) l := by
            conv_lhs => rw [hwsum]
            simp [map_sum, Finset.sum_apply]
      _ = ∑ m : Fin n, ((b u * b u * (b v * b v) *
            (b x * b y * a z * c x y z m) * c u v m l : ℤ) : R) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [hw m]
            simp only [br, bas, β, diagEnd_basisFun, map_smul, LinearMap.smul_apply,
              trilinearOfIntTable_basisFun, Pi.smul_apply, smul_eq_mul, ← Int.cast_mul]
            exact congrArg (fun z : ℤ ↦ (z : R)) (by ac_rfl)
      _ = ((jacobiIntSum a b c u v x y z l : ℤ) : R) := by
            simp [jacobiIntSum, Int.cast_sum]
  refine IsBihom3LieBracket.of_basis bas br α β
    (fun i ↦ LinearMap.congr_fun (diagEnd_comm _ _) (bas i)) ?_ ?_ ?_ ?_ ?_
  · intro i j k; ext l
    have hz : a l * c i j k l = a k * (a j * (a i * c i j k l)) := by rw [hα]; ac_rfl
    simpa [br, bas, α] using congrArg (fun z : ℤ ↦ (z : R)) hz
  · intro i j k; ext l
    have hz : b l * c i j k l = b k * (b j * (b i * c i j k l)) := by rw [hβ]; ac_rfl
    simpa [br, bas, β] using congrArg (fun z : ℤ ↦ (z : R)) hz
  · intro i j k; ext l
    have hz : a k * (b j * (b i * c i j k l)) = -(a k * (b i * (b j * c j i k l))) := by
      calc
        a k * (b j * (b i * c i j k l)) = b i * b j * a k * c i j k l := by ac_rfl
        _ = -(b j * b i * a k * c j i k l) := hskewL i j k l
        _ = -(a k * (b i * (b j * c j i k l))) := congrArg Neg.neg (by ac_rfl)
    simpa [br, bas, α, β] using congrArg (fun z : ℤ ↦ (z : R)) hz
  · intro i j k; ext l
    have hz : a k * (b j * (b i * c i j k l)) = -(a j * (b k * (b i * c i k j l))) := by
      calc
        a k * (b j * (b i * c i j k l)) = b i * b j * a k * c i j k l := by ac_rfl
        _ = -(b i * b k * a j * c i k j l) := hskewR i j k l
        _ = -(a j * (b k * (b i * c i k j l))) := congrArg Neg.neg (by ac_rfl)
    simpa [br, bas, α, β] using congrArg (fun z : ℤ ↦ (z : R)) hz
  · intro i₁ i₂ i₃ i₄ i₅; ext l
    simp only [Pi.sub_apply, Pi.add_apply, hjac_eval]
    simpa using congrArg (fun z : ℤ ↦ (z : R)) (hjac i₁ i₂ i₃ i₄ i₅ l)

/-- Verify `E [x, y, z] = [E x, E y, E z]` for `diagEnd d` and `trilinearOfIntTable c` from a
decidable `ℤ`-identity. -/
theorem diagEnd_bracket_comm_trilinearOfIntTable {R : Type u} {n : ℕ} [CommRing R]
    (d : Fin n → ℤ) (c : Fin n → Fin n → Fin n → Fin n → ℤ)
    (h : ∀ i j k l : Fin n, d l * c i j k l = d i * d j * d k * c i j k l) :
    ∀ x y z : Fin n → R,
      diagEnd (fun i ↦ (d i : R)) (trilinearOfIntTable (R := R) c x y z) =
        trilinearOfIntTable (R := R) c
          (diagEnd (fun i ↦ (d i : R)) x)
          (diagEnd (fun i ↦ (d i : R)) y)
          (diagEnd (fun i ↦ (d i : R)) z) := by
  let E := diagEnd (fun i ↦ (d i : R))
  let br := trilinearOfIntTable (R := R) c
  refine trilinear_ext_of_basis (Pi.basisFun R (Fin n))
    (trilinearComp E 1 1 1 br) (trilinearComp 1 E E E br) fun i j k ↦ ?_
  ext l
  have hz : d l * c i j k l = d k * (d j * (d i * c i j k l)) := by rw [h]; ac_rfl
  simpa [trilinearComp_apply, E, br] using congrArg (fun z : ℤ ↦ (z : R)) hz

/-- Verify the abelian product identity `[x, y, z] = -[x, Ey, Ez] - [Ex, y, Ez] - [Ex, Ey, z]`
for `diagEnd d` and `trilinearOfIntTable c` from a decidable `ℤ`-identity. -/
theorem diagEnd_abelian_trilinearOfIntTable {R : Type u} {n : ℕ} [CommRing R]
    (d : Fin n → ℤ) (c : Fin n → Fin n → Fin n → Fin n → ℤ)
    (h : ∀ i j k l : Fin n,
      c i j k l = -(d j * d k * c i j k l) - d i * d k * c i j k l - d i * d j * c i j k l) :
    ∀ x y z : Fin n → R,
      trilinearOfIntTable (R := R) c x y z =
        -trilinearOfIntTable (R := R) c x
          (diagEnd (fun i ↦ (d i : R)) y) (diagEnd (fun i ↦ (d i : R)) z) -
        trilinearOfIntTable (R := R) c
          (diagEnd (fun i ↦ (d i : R)) x) y (diagEnd (fun i ↦ (d i : R)) z) -
        trilinearOfIntTable (R := R) c
          (diagEnd (fun i ↦ (d i : R)) x) (diagEnd (fun i ↦ (d i : R)) y) z := by
  let E := diagEnd (fun i ↦ (d i : R))
  let br := trilinearOfIntTable (R := R) c
  refine trilinear_ext_of_basis (Pi.basisFun R (Fin n))
    br (-trilinearComp 1 1 E E br - trilinearComp 1 E 1 E br - trilinearComp 1 E E 1 br)
    fun i j k ↦ ?_
  ext l
  have hz := h i j k l
  rw [mul_comm (d j) (d k), mul_comm (d i) (d k), mul_comm (d i) (d j),
    mul_assoc, mul_assoc, mul_assoc] at hz
  simpa [trilinearComp_apply, E, br] using congrArg (fun z : ℤ ↦ (z : R)) hz

/-- Verify the strong abelian product identity
`[x, y, z] = E[Ex, y, z] + E[x, Ey, z] + E[x, y, Ez]` for `diagEnd d` and
`trilinearOfIntTable c` from a decidable `ℤ`-identity. -/
theorem diagEnd_strongAbelian_trilinearOfIntTable {R : Type u} {n : ℕ} [CommRing R]
    (d : Fin n → ℤ) (c : Fin n → Fin n → Fin n → Fin n → ℤ)
    (h : ∀ i j k l : Fin n,
      c i j k l = d l * (d i * c i j k l) + d l * (d j * c i j k l) + d l * (d k * c i j k l)) :
    ∀ x y z : Fin n → R,
      trilinearOfIntTable (R := R) c x y z =
        diagEnd (fun i ↦ (d i : R))
          (trilinearOfIntTable (R := R) c (diagEnd (fun i ↦ (d i : R)) x) y z) +
        diagEnd (fun i ↦ (d i : R))
          (trilinearOfIntTable (R := R) c x (diagEnd (fun i ↦ (d i : R)) y) z) +
        diagEnd (fun i ↦ (d i : R))
          (trilinearOfIntTable (R := R) c x y (diagEnd (fun i ↦ (d i : R)) z)) := by
  let E := diagEnd (fun i ↦ (d i : R))
  let br := trilinearOfIntTable (R := R) c
  refine trilinear_ext_of_basis (Pi.basisFun R (Fin n))
    br (trilinearComp E E 1 1 br + trilinearComp E 1 E 1 br + trilinearComp E 1 1 E br)
    fun i j k ↦ ?_
  ext l
  have hz := h i j k l
  rw [mul_left_comm (d l) (d i), mul_left_comm (d l) (d j), mul_left_comm (d l) (d k)] at hz
  simpa [trilinearComp_apply, E, br] using congrArg (fun z : ℤ ↦ (z : R)) hz

private theorem diagEnd_int_almost {K : Type u} {n : ℕ} [Field K] [NeZero (2 : K)]
    {L : Bihom3LieAlgebra K (Fin n → K)} (a b d : Fin n → ℤ)
    (hα : L.alpha = diagEnd (fun i ↦ (a i : K)))
    (hβ : L.beta = diagEnd (fun i ↦ (b i : K)))
    (hsq : ∀ i : Fin n, d i * d i = 1)
    {i₁ i₂ : Fin n} (hd₁ : d i₁ = -1) (hd₂ : d i₂ = 1) :
    L.IsAlmostProductStructure (diagEnd (fun i ↦ (d i : K))) :=
  ⟨diagEnd_sq_eq_one fun i ↦ by
      have hi := congrArg (fun z : ℤ ↦ (z : K)) (hsq i)
      simpa using hi,
    diagEnd_ne_one_of i₁ (by simp [hd₁, neg_one_ne_one]),
    diagEnd_ne_neg_one_of i₂ (by simp [hd₂, one_ne_neg_one]),
    by rw [hα, diagEnd_comm], by rw [hβ, diagEnd_comm]⟩

end LinearHelpers

/-! ### 2. Corollary 3.18 Counterexample (Source Erratum #1) -/

section Corollary318Counterexample

/-- Structure constants on `Fin 2` with unique non-zero bracket `[e₀, e₁, e₀] = e₀`. -/
def cor318Table (i j k l : Fin 2) : ℤ :=
  if i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 0 then 1 else 0

/-- Any trilinear map on an `R`-module forms a $3$-Bihom-Lie algebra when `α = 0` and `β = 0`. -/
theorem IsBihom3LieBracket.of_zero_zero {R : Type u} {V : Type v}
    [CommRing R] [AddCommGroup V] [Module R V] (b : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) :
    IsBihom3LieBracket b 0 0 where
  alpha_beta_comm := rfl
  alpha_bracket _ _ _ := by simp
  beta_bracket _ _ _ := by simp
  bihom_skew_left _ _ _ := by simp
  bihom_skew_right _ _ _ := by simp
  bihom_jacobi _ _ _ _ _ := by simp

/-- Trilinear bracket `[e₀, e₁, e₀] = e₀` (zero on other basis triples) on `Fin 2 → K`. -/
noncomputable def cor318Bracket (K : Type u) [Field K] :
    (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  trilinearOfIntTable (R := K) cor318Table

/-- The $2$-dimensional $3$-Bihom-Lie algebra `(Fin 2 → K, cor318Bracket K, 0, 0)`. -/
noncomputable def cor318Algebra (K : Type u) [Field K] : Bihom3LieAlgebra K (Fin 2 → K) :=
  Bihom3LieAlgebra.mk' (cor318Bracket K) 0 0 (IsBihom3LieBracket.of_zero_zero _)

/-- Involution `diag(1, -1)` on `Fin 2 → K`. -/
def cor318E (K : Type u) [Field K] : Module.End K (Fin 2 → K) :=
  diagEnd ![1, -1]

/-- Over a field with `2 ≠ 0`, `cor318E K` is a strict product structure on `cor318Algebra K`. -/
theorem cor318E_isStrictProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (cor318Algebra K).IsStrictProductStructure (cor318E K) := by
  refine ⟨⟨diagEnd_sq_eq_one fun i ↦ by fin_cases i <;> norm_num,
    diagEnd_ne_one_of (1 : Fin 2) (by
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact neg_one_ne_one),
    diagEnd_ne_neg_one_of (0 : Fin 2)
      (by simp only [Fin.isValue, Matrix.cons_val_zero]; exact one_ne_neg_one),
    by ext x i; simp [cor318Algebra], by ext x i; simp [cor318Algebra]⟩, ?_⟩
  refine trilinear_ext_of_basis (Pi.basisFun K (Fin 2))
    (trilinearComp (cor318E K) 1 1 1 (cor318Bracket K))
    (trilinearComp 1 (cor318E K) 1 1 (cor318Bracket K)) fun i j k ↦ ?_
  ext l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [cor318E, cor318Bracket, cor318Table]

/-- Over a field with `2 ≠ 0`, `cor318E K` is not a perfect product structure on `cor318Algebra K`,
witnessing that strictness does not imply perfection without surjective twisting maps. -/
theorem cor318E_not_isPerfectProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    ¬ (cor318Algebra K).IsPerfectProductStructure (cor318E K) := by
  intro hP
  have h := congr_fun
    (hP.2 (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1)) 0
  simp only [cor318Algebra, Bihom3LieAlgebra.bracket_mk', cor318Bracket, cor318E,
    diagEnd_apply, diagEnd_single, map_neg, LinearMap.neg_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
    trilinearOfIntTable_single, cor318Table, Fin.isValue] at h
  exact one_ne_neg_one (by simpa using h)

end Corollary318Counterexample

/-! ### 3. Example 3.19 (main.tex, l. 388–425) and Source Erratum #2 -/

section Example319

/-- Integer structure constants on `Fin 3` with `[e₀, e₁, e₂] = [e₀, e₂, e₁] = [e₁, e₂, e₀] = e₁`
and `[e₁, e₀, e₂] = [e₂, e₀, e₁] = [e₂, e₁, e₀] = -e₁`. -/
def ex319Table (i j k l : Fin 3) : ℤ :=
  if l = 1 then
    match i.val, j.val, k.val with
    | 0, 1, 2 => 1
    | 0, 2, 1 => 1
    | 1, 2, 0 => 1
    | 1, 0, 2 => -1
    | 2, 0, 1 => -1
    | 2, 1, 0 => -1
    | _, _, _ => 0
  else 0

/-- Trilinear bracket on `Fin 3 → K` induced by `ex319Table`. -/
noncomputable def ex319Bracket (K : Type u) [Field K] :
    (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  trilinearOfIntTable (R := K) ex319Table

/-- Diagonal twisting map `β = diag(-1, 1, -1)` on `Fin 3 → K`. -/
def ex319Beta (K : Type u) [Field K] : Module.End K (Fin 3 → K) :=
  diagEnd (fun i ↦ ((![-1, 1, -1] : Fin 3 → ℤ) i : K))

private theorem ex319_isBihom3LieBracket (K : Type u) [Field K] :
    IsBihom3LieBracket (ex319Bracket K) 1 (ex319Beta K) := by
  have hαeq : (1 : Module.End K (Fin 3 → K)) =
      diagEnd (fun _ : Fin 3 ↦ ((1 : ℤ) : K)) := by
    simp [diagEnd_one]
  rw [hαeq]
  exact isBihom3LieBracket_trilinearOfIntTable (fun _ ↦ 1) ![-1, 1, -1] ex319Table
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The $3$-dimensional $3$-Bihom-Lie algebra `(Fin 3 → K, ex319Bracket K, 1, diag(-1, 1, -1))`. -/
noncomputable def ex319Algebra (K : Type u) [Field K] : Bihom3LieAlgebra K (Fin 3 → K) :=
  Bihom3LieAlgebra.mk' (ex319Bracket K) 1 (ex319Beta K) (ex319_isBihom3LieBracket K)

/-- First diagonal involution `E₁ = diag(-1, 1, -1)` on `Fin 3 → K`. -/
def ex319E1 (K : Type u) [Field K] : Module.End K (Fin 3 → K) :=
  diagEnd (fun i ↦ ((![-1, 1, -1] : Fin 3 → ℤ) i : K))

/-- Second diagonal involution `E₂ = diag(-1, 1, 1)` on `Fin 3 → K`. -/
def ex319E2 (K : Type u) [Field K] : Module.End K (Fin 3 → K) :=
  diagEnd (fun i ↦ ((![-1, 1, 1] : Fin 3 → ℤ) i : K))

/-- Third diagonal involution `E₃ = diag(1, 1, -1)` on `Fin 3 → K`. -/
def ex319E3 (K : Type u) [Field K] : Module.End K (Fin 3 → K) :=
  diagEnd (fun i ↦ ((![1, 1, -1] : Fin 3 → ℤ) i : K))

private theorem ex319_almost_aux {K : Type u} [Field K] [NeZero (2 : K)]
    (d : Fin 3 → ℤ) (hsq : ∀ i : Fin 3, d i * d i = 1)
    {i₁ i₂ : Fin 3} (hd₁ : d i₁ = -1) (hd₂ : d i₂ = 1) :
    (ex319Algebra K).IsAlmostProductStructure (diagEnd (fun i ↦ (d i : K))) :=
  diagEnd_int_almost (fun _ ↦ 1) ![-1, 1, -1] d
    (by simp [ex319Algebra, diagEnd_one]) rfl hsq hd₁ hd₂

/-- `ex319E1 K` is a perfect product structure on `ex319Algebra K`. -/
theorem ex319E1_isPerfectProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex319Algebra K).IsPerfectProductStructure (ex319E1 K) :=
  ⟨ex319_almost_aux ![-1, 1, -1] (by decide) (i₁ := 0) rfl (i₂ := 1) rfl,
    diagEnd_bracket_comm_trilinearOfIntTable ![-1, 1, -1] ex319Table (by decide)⟩

/-- `ex319E1 K` is an abelian product structure on `ex319Algebra K`. -/
theorem ex319E1_isAbelianProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex319Algebra K).IsAbelianProductStructure (ex319E1 K) :=
  ⟨ex319E1_isPerfectProductStructure.1,
    diagEnd_abelian_trilinearOfIntTable ![-1, 1, -1] ex319Table (by decide)⟩

/-- `ex319E2 K` is a strong abelian product structure on `ex319Algebra K`. -/
theorem ex319E2_isStrongAbelianProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex319Algebra K).IsStrongAbelianProductStructure (ex319E2 K) :=
  ⟨ex319_almost_aux ![-1, 1, 1] (by decide) (i₁ := 0) rfl (i₂ := 1) rfl,
    diagEnd_strongAbelian_trilinearOfIntTable ![-1, 1, 1] ex319Table (by decide)⟩

/-- `ex319E3 K` is a strong abelian product structure on `ex319Algebra K`. -/
theorem ex319E3_isStrongAbelianProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex319Algebra K).IsStrongAbelianProductStructure (ex319E3 K) :=
  ⟨ex319_almost_aux ![1, 1, -1] (by decide) (i₁ := 2) rfl (i₂ := 0) rfl,
    diagEnd_strongAbelian_trilinearOfIntTable ![1, 1, -1] ex319Table (by decide)⟩

/-- Over a field with `2 ≠ 0`, `ex319E3 K` is **not** a strict product structure on
`ex319Algebra K` because `ex319E3 [e₂, e₀, e₁] = -e₁ ≠ e₁ = [ex319E3 e₂, e₀, e₁]`. -/
theorem ex319E3_not_isStrictProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    ¬ (ex319Algebra K).IsStrictProductStructure (ex319E3 K) := by
  intro hS
  have h := congr_fun
    (hS.2 (Pi.single 2 1) (Pi.single 0 1) (Pi.single 1 1)) 1
  simp only [ex319Algebra, Bihom3LieAlgebra.bracket_mk', ex319Bracket, ex319E3,
    diagEnd_apply, diagEnd_single, map_smul, LinearMap.smul_apply, Matrix.cons_val_two,
    trilinearOfIntTable_single, ex319Table, Fin.isValue] at h
  exact neg_one_ne_one (by simpa using h)

end Example319

/-! ### 4. Yau's Twist and Example 3.20 (main.tex, l. 427–483, Source Erratum #3) -/

section Example320

/-- Yau's twist of a ternary bracket `b` by `α, β`: `(x, y, z) ↦ b (α x) (α y) (β z)`. -/
@[expose] def yauTwistBracket {R : Type u} {V : Type v}
    [CommRing R] [AddCommGroup V] [Module R V]
    (b : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (α β : Module.End R V) :
    V →ₗ[R] V →ₗ[R] V →ₗ[R] V :=
  trilinearComp 1 α α β b

/-- Definitional unfolding of `yauTwistBracket`. -/
theorem yauTwistBracket_def {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]
    (b : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (α β : Module.End R V) :
    yauTwistBracket b α β = trilinearComp 1 α α β b := rfl

/-- Pointwise evaluation of `yauTwistBracket`. -/
@[simp, grind =]
theorem yauTwistBracket_apply {R : Type u} {V : Type v}
    [CommRing R] [AddCommGroup V] [Module R V]
    (b : V →ₗ[R] V →ₗ[R] V →ₗ[R] V) (α β : Module.End R V) (x y z : V) :
    yauTwistBracket b α β x y z = b (α x) (α y) (β z) := rfl

/-- **Yau's twist theorem**: if `b` is a $3$-Lie bracket (`IsBihom3LieBracket b 1 1`) and `α, β`
are commuting bracket-preserving endomorphisms, then `yauTwistBracket b α β` is a $3$-Bihom-Lie
bracket with twisting maps `α, β`. -/
theorem IsBihom3LieBracket.of_threeLie_yauTwist {R : Type u} {V : Type v}
    [CommRing R] [AddCommGroup V] [Module R V]
    {b : V →ₗ[R] V →ₗ[R] V →ₗ[R] V} (hb : IsBihom3LieBracket b 1 1)
    {α β : Module.End R V} (hcomm : α.comp β = β.comp α)
    (hα : ∀ x y z : V, α (b x y z) = b (α x) (α y) (α z))
    (hβ : ∀ x y z : V, β (b x y z) = b (β x) (β y) (β z)) :
    IsBihom3LieBracket (yauTwistBracket b α β) α β where
  alpha_beta_comm := hcomm
  alpha_bracket x y z := by
    have hαβ : α (β z) = β (α z) := LinearMap.congr_fun hcomm z
    simp [hα, hαβ]
  beta_bracket x y z := by
    have hβα : ∀ w : V, β (α w) = α (β w) := fun w ↦ (LinearMap.congr_fun hcomm w).symm
    simp [hβ, hβα]
  bihom_skew_left x y z := by
    simpa using hb.bihom_skew_left (α (β x)) (α (β y)) (β (α z))
  bihom_skew_right x y z := by
    have hc : ∀ w : V, α (β w) = β (α w) := LinearMap.congr_fun hcomm
    simp only [yauTwistBracket_apply]
    rw [hc y, ← hc z]
    simpa using hb.bihom_skew_right (α (β x)) (β (α y)) (α (β z))
  bihom_jacobi u v x y z := by
    have hβα : ∀ w : V, β (α w) = α (β w) := fun w ↦ (LinearMap.congr_fun hcomm w).symm
    have hcomm_apply : ∀ w : V, β (α (β w)) = α (β (β w)) := fun w ↦ hβα (β w)
    have hcomm_apply' : ∀ w : V, β (β (α w)) = α (β (β w)) := fun w ↦ by
      rw [hβα w, hβα (β w)]
    simp only [yauTwistBracket_apply, hβ, hcomm_apply, hcomm_apply']
    simpa using hb.bihom_jacobi (α (β (β u))) (α (β (β v)))
      (α (β (β x))) (α (β (β y))) (α (β (β z)))

private theorem yauTwist_perfect_eq {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    {b : V →ₗ[K] V →ₗ[K] V →ₗ[K] V} {α β E : Module.End K V}
    (hEα : α.comp E = E.comp α) (hEβ : β.comp E = E.comp β)
    (hperf : ∀ x y z : V, E (b x y z) = b (E x) (E y) (E z)) :
    ∀ x y z : V, E (yauTwistBracket b α β x y z) = yauTwistBracket b α β (E x) (E y) (E z) := by
  intro x y z
  have h1 : E (α x) = α (E x) := (LinearMap.congr_fun hEα x).symm
  have h2 : E (α y) = α (E y) := (LinearMap.congr_fun hEα y).symm
  have h3 : E (β z) = β (E z) := (LinearMap.congr_fun hEβ z).symm
  simp [hperf, h1, h2, h3]

private theorem yauTwist_abelian_eq {K : Type u} {V : Type v}
    [Field K] [AddCommGroup V] [Module K V]
    {b : V →ₗ[K] V →ₗ[K] V →ₗ[K] V} {α β E : Module.End K V}
    (hEα : α.comp E = E.comp α) (hEβ : β.comp E = E.comp β)
    (hab : ∀ x y z : V, b x y z = -b x (E y) (E z) - b (E x) y (E z) - b (E x) (E y) z) :
    ∀ x y z : V,
      yauTwistBracket b α β x y z =
        -yauTwistBracket b α β x (E y) (E z) -
        yauTwistBracket b α β (E x) y (E z) -
        yauTwistBracket b α β (E x) (E y) z := by
  intro x y z
  have h1 : E (α x) = α (E x) := (LinearMap.congr_fun hEα x).symm
  have h2 : E (α y) = α (E y) := (LinearMap.congr_fun hEα y).symm
  have h3 : E (β z) = β (E z) := (LinearMap.congr_fun hEβ z).symm
  simp only [yauTwistBracket_apply]
  rw [hab (α x) (α y) (β z), h1, h2, h3]

/-- Structure constants for the untwisted $4$-dimensional $3$-Lie algebra on `Fin 4`:
`[e₀, e₁, e₂] = e₃`, `[e₁, e₂, e₃] = e₀`, `[e₀, e₂, e₃] = e₁`, `[e₀, e₁, e₃] = e₂`, extended
skew-symmetrically. -/
def ex320UntwistedTable (i j k l : Fin 4) : ℤ :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k then
    (if i < j then 1 else -1) * (if i < k then 1 else -1) * (if j < k then 1 else -1)
  else 0

/-- The untwisted $4$-dimensional $3$-Lie bracket on `Fin 4 → K` induced by
`ex320UntwistedTable`. -/
noncomputable def ex320UntwistedBracket (K : Type u) [Field K] :
    (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
  trilinearOfIntTable (R := K) ex320UntwistedTable

/-- The untwisted bracket `ex320UntwistedBracket K` is a genuine $3$-Lie bracket
(`IsBihom3LieBracket · 1 1`). -/
theorem ex320Untwisted_isThreeLie (K : Type u) [Field K] :
    IsBihom3LieBracket (ex320UntwistedBracket K) 1 1 := by
  have h1eq : (1 : Module.End K (Fin 4 → K)) =
      diagEnd (fun _ : Fin 4 ↦ ((1 : ℤ) : K)) := by
    simp [diagEnd_one]
  rw [h1eq]
  exact isBihom3LieBracket_trilinearOfIntTable (fun _ ↦ 1) (fun _ ↦ 1) ex320UntwistedTable
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The untwisted $4$-dimensional $3$-Lie algebra `(Fin 4 → K, ex320UntwistedBracket K, 1, 1)`. -/
noncomputable def ex320UntwistedAlgebra (K : Type u) [Field K] :
    Bihom3LieAlgebra K (Fin 4 → K) :=
  Bihom3LieAlgebra.mk' (ex320UntwistedBracket K) 1 1 (ex320Untwisted_isThreeLie K)

/-- First diagonal twisting map `α = diag(-1, 1, 1, -1)` on `Fin 4 → K`. -/
def ex320Alpha (K : Type u) [Field K] : Module.End K (Fin 4 → K) :=
  diagEnd (fun i ↦ ((![-1, 1, 1, -1] : Fin 4 → ℤ) i : K))

/-- Second diagonal twisting map `β = diag(-1, -1, 1, 1)` on `Fin 4 → K`. -/
def ex320Beta (K : Type u) [Field K] : Module.End K (Fin 4 → K) :=
  diagEnd (fun i ↦ ((![-1, -1, 1, 1] : Fin 4 → ℤ) i : K))

/-- Over a field with `2 ≠ 0`, the untwisted bracket `ex320UntwistedBracket K` is **not** a
$3$-Bihom-Lie bracket for `(ex320Alpha K, ex320Beta K)` because `bihom_skew_right` fails at
`(e₀, e₁, e₂)`. -/
theorem ex320Untwisted_not_isBihom3LieBracket {K : Type u} [Field K] [NeZero (2 : K)] :
    ¬ IsBihom3LieBracket (ex320UntwistedBracket K) (ex320Alpha K) (ex320Beta K) := by
  intro hB
  have h := congr_fun
    (hB.bihom_skew_right (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1)) 3
  simp only [ex320UntwistedBracket, ex320Alpha, ex320Beta, diagEnd_single, map_smul,
    LinearMap.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Pi.neg_apply, trilinearOfIntTable_single, ex320UntwistedTable, Fin.isValue] at h
  exact one_ne_neg_one (by simpa using h)

private theorem ex320_isBihom3LieBracket (K : Type u) [Field K] :
    IsBihom3LieBracket
      (yauTwistBracket (ex320UntwistedBracket K) (ex320Alpha K) (ex320Beta K))
      (ex320Alpha K) (ex320Beta K) :=
  IsBihom3LieBracket.of_threeLie_yauTwist (ex320Untwisted_isThreeLie K)
    (diagEnd_comm _ _)
    (diagEnd_bracket_comm_trilinearOfIntTable ![-1, 1, 1, -1] ex320UntwistedTable (by decide))
    (diagEnd_bracket_comm_trilinearOfIntTable ![-1, -1, 1, 1] ex320UntwistedTable (by decide))

/-- The Yau-twisted $4$-dimensional $3$-Bihom-Lie algebra on `Fin 4 → K` associated to
`ex320UntwistedBracket K`, `ex320Alpha K`, and `ex320Beta K`. -/
noncomputable def ex320Algebra (K : Type u) [Field K] : Bihom3LieAlgebra K (Fin 4 → K) :=
  Bihom3LieAlgebra.mk'
    (yauTwistBracket (ex320UntwistedBracket K) (ex320Alpha K) (ex320Beta K))
    (ex320Alpha K) (ex320Beta K) (ex320_isBihom3LieBracket K)

/-- First diagonal involution `E₁ = diag(-1, -1, 1, 1)` on `Fin 4 → K`. -/
def ex320E1 (K : Type u) [Field K] : Module.End K (Fin 4 → K) :=
  diagEnd (fun i ↦ ((![-1, -1, 1, 1] : Fin 4 → ℤ) i : K))

/-- Second diagonal involution `E₂ = diag(-1, 1, 1, -1)` on `Fin 4 → K`. -/
def ex320E2 (K : Type u) [Field K] : Module.End K (Fin 4 → K) :=
  diagEnd (fun i ↦ ((![-1, 1, 1, -1] : Fin 4 → ℤ) i : K))

/-- Third diagonal involution `E₃ = diag(-1, 1, -1, 1)` on `Fin 4 → K`. -/
def ex320E3 (K : Type u) [Field K] : Module.End K (Fin 4 → K) :=
  diagEnd (fun i ↦ ((![-1, 1, -1, 1] : Fin 4 → ℤ) i : K))

private theorem ex320_almost_aux {K : Type u} [Field K] [NeZero (2 : K)]
    (d : Fin 4 → ℤ) (hsq : ∀ i : Fin 4, d i * d i = 1)
    {i₁ i₂ : Fin 4} (hd₁ : d i₁ = -1) (hd₂ : d i₂ = 1) :
    (ex320Algebra K).IsAlmostProductStructure (diagEnd (fun i ↦ (d i : K))) :=
  diagEnd_int_almost ![-1, 1, 1, -1] ![-1, -1, 1, 1] d rfl rfl hsq hd₁ hd₂

private theorem ex320_untwisted_almost_aux {K : Type u} [Field K] [NeZero (2 : K)]
    (d : Fin 4 → ℤ) (hsq : ∀ i : Fin 4, d i * d i = 1)
    {i₁ i₂ : Fin 4} (hd₁ : d i₁ = -1) (hd₂ : d i₂ = 1) :
    (ex320UntwistedAlgebra K).IsAlmostProductStructure (diagEnd (fun i ↦ (d i : K))) :=
  diagEnd_int_almost (fun _ ↦ 1) (fun _ ↦ 1) d
    (by simp [ex320UntwistedAlgebra, diagEnd_one])
    (by simp [ex320UntwistedAlgebra, diagEnd_one])
    hsq hd₁ hd₂

/-- `ex320E1 K` is a perfect product structure on `ex320UntwistedAlgebra K`. -/
theorem ex320E1_untwisted_isPerfectProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex320UntwistedAlgebra K).IsPerfectProductStructure (ex320E1 K) :=
  ⟨ex320_untwisted_almost_aux ![-1, -1, 1, 1] (by decide) (i₁ := 0) rfl (i₂ := 2) rfl,
    diagEnd_bracket_comm_trilinearOfIntTable ![-1, -1, 1, 1] ex320UntwistedTable (by decide)⟩

/-- `ex320E1 K` is an abelian product structure on `ex320UntwistedAlgebra K`. -/
theorem ex320E1_untwisted_isAbelianProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex320UntwistedAlgebra K).IsAbelianProductStructure (ex320E1 K) :=
  ⟨ex320E1_untwisted_isPerfectProductStructure.1,
    diagEnd_abelian_trilinearOfIntTable ![-1, -1, 1, 1] ex320UntwistedTable (by decide)⟩

/-- `ex320E2 K` is a perfect product structure on `ex320UntwistedAlgebra K`. -/
theorem ex320E2_untwisted_isPerfectProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex320UntwistedAlgebra K).IsPerfectProductStructure (ex320E2 K) :=
  ⟨ex320_untwisted_almost_aux ![-1, 1, 1, -1] (by decide) (i₁ := 0) rfl (i₂ := 1) rfl,
    diagEnd_bracket_comm_trilinearOfIntTable ![-1, 1, 1, -1] ex320UntwistedTable (by decide)⟩

/-- `ex320E2 K` is an abelian product structure on `ex320UntwistedAlgebra K`. -/
theorem ex320E2_untwisted_isAbelianProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex320UntwistedAlgebra K).IsAbelianProductStructure (ex320E2 K) :=
  ⟨ex320E2_untwisted_isPerfectProductStructure.1,
    diagEnd_abelian_trilinearOfIntTable ![-1, 1, 1, -1] ex320UntwistedTable (by decide)⟩

/-- `ex320E3 K` is a perfect product structure on `ex320UntwistedAlgebra K`. -/
theorem ex320E3_untwisted_isPerfectProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex320UntwistedAlgebra K).IsPerfectProductStructure (ex320E3 K) :=
  ⟨ex320_untwisted_almost_aux ![-1, 1, -1, 1] (by decide) (i₁ := 0) rfl (i₂ := 1) rfl,
    diagEnd_bracket_comm_trilinearOfIntTable ![-1, 1, -1, 1] ex320UntwistedTable (by decide)⟩

/-- `ex320E3 K` is an abelian product structure on `ex320UntwistedAlgebra K`. -/
theorem ex320E3_untwisted_isAbelianProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex320UntwistedAlgebra K).IsAbelianProductStructure (ex320E3 K) :=
  ⟨ex320E3_untwisted_isPerfectProductStructure.1,
    diagEnd_abelian_trilinearOfIntTable ![-1, 1, -1, 1] ex320UntwistedTable (by decide)⟩

/-- `ex320E1 K` is a perfect product structure on `ex320Algebra K`. -/
theorem ex320E1_isPerfectProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex320Algebra K).IsPerfectProductStructure (ex320E1 K) :=
  ⟨ex320_almost_aux ![-1, -1, 1, 1] (by decide) (i₁ := 0) rfl (i₂ := 2) rfl,
    yauTwist_perfect_eq (diagEnd_comm _ _) (diagEnd_comm _ _)
      ex320E1_untwisted_isPerfectProductStructure.2⟩

/-- `ex320E1 K` is an abelian product structure on `ex320Algebra K`. -/
theorem ex320E1_isAbelianProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex320Algebra K).IsAbelianProductStructure (ex320E1 K) :=
  ⟨ex320E1_isPerfectProductStructure.1,
    yauTwist_abelian_eq (diagEnd_comm _ _) (diagEnd_comm _ _)
      ex320E1_untwisted_isAbelianProductStructure.2⟩

/-- `ex320E2 K` is a perfect product structure on `ex320Algebra K`. -/
theorem ex320E2_isPerfectProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex320Algebra K).IsPerfectProductStructure (ex320E2 K) :=
  ⟨ex320_almost_aux ![-1, 1, 1, -1] (by decide) (i₁ := 0) rfl (i₂ := 1) rfl,
    yauTwist_perfect_eq (diagEnd_comm _ _) (diagEnd_comm _ _)
      ex320E2_untwisted_isPerfectProductStructure.2⟩

/-- `ex320E2 K` is an abelian product structure on `ex320Algebra K`. -/
theorem ex320E2_isAbelianProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex320Algebra K).IsAbelianProductStructure (ex320E2 K) :=
  ⟨ex320E2_isPerfectProductStructure.1,
    yauTwist_abelian_eq (diagEnd_comm _ _) (diagEnd_comm _ _)
      ex320E2_untwisted_isAbelianProductStructure.2⟩

/-- `ex320E3 K` is a perfect product structure on `ex320Algebra K`. -/
theorem ex320E3_isPerfectProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex320Algebra K).IsPerfectProductStructure (ex320E3 K) :=
  ⟨ex320_almost_aux ![-1, 1, -1, 1] (by decide) (i₁ := 0) rfl (i₂ := 1) rfl,
    yauTwist_perfect_eq (diagEnd_comm _ _) (diagEnd_comm _ _)
      ex320E3_untwisted_isPerfectProductStructure.2⟩

/-- `ex320E3 K` is an abelian product structure on `ex320Algebra K`. -/
theorem ex320E3_isAbelianProductStructure {K : Type u} [Field K] [NeZero (2 : K)] :
    (ex320Algebra K).IsAbelianProductStructure (ex320E3 K) :=
  ⟨ex320E3_isPerfectProductStructure.1,
    yauTwist_abelian_eq (diagEnd_comm _ _) (diagEnd_comm _ _)
      ex320E3_untwisted_isAbelianProductStructure.2⟩

end Example320

end Papers.arxiv_2101_01113

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. V. Markova, C. Martínez, R. L.
   Rodrigues, "Algebras of length one", arXiv:2108.04109, https://arxiv.org/abs/2108.04109.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04109.CharNeTwo
public import Papers.arxiv_2108_04109.CharNeTwoJordanFlex
public import Papers.arxiv_2108_04109.CharTwo
public import PaperLib.Algebra.Algebra.Length.Basic
public import PaperLib.Algebra.Algebra.Length.Types
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and Verified Examples

This module collects compiling Lean 4 counterexamples for the five compiled-source statement
discrepancies in O. V. Markova, C. Martínez, and R. L. Rodrigues, *Algebras of length one*
(`arXiv:2108.04109`), constructed on canonical mathematical carriers satisfying all standing
assumptions of the corresponding sections, together with a verified repaired example over `ℚ`.

## Main declarations

- `Papers.«arxiv-2108.04109».erratum_theorem3_9_counterexample`: refutes the unguarded `dim = 2`
  case of the characteristic-`≠ 2` associativity criterion using `ℂ` over `ℝ` and quantifies over
  all special-basis parameter triples `(μ, β, α)`.
- `Papers.«arxiv-2108.04109».Remark547CounterexampleAlg`,
  `Papers.«arxiv-2108.04109».erratum_remark_547_counterexample`: constructs the 3-dimensional
  `ℚ`-algebra `F(1, a, b)` with `a^2 = 0`, `b^2 = b`, `ab = 2·1 + a + b`, `ba = -a - b` and
  proves `(a + b)^2 ∉ span {1, a + b}`, hence `algLength ≠ 1`.
- `Papers.«arxiv-2108.04109».Remark547RepairedAlg`,
  `Papers.«arxiv-2108.04109».erratum_remark_547_repaired`: constructs the repaired 3-dimensional
  `ℚ`-algebra with `b^2 = 0` and proves it is nonassociative and has `algLength = 1`.
- `Papers.«arxiv-2108.04109».erratum_theorem4_2_counterexample`: proves that the upper-triangular
  matrix algebra `Algebra.upperTriTwoSubalgebra (ZMod 2)` has dimension `3` and `algLength = 1`,
  admits a basis of type `IsCharTwoDimThreeType4`, and admits no basis of types `1`, `2`, or `3`.
- `Papers.«arxiv-2108.04109».ProperExtType3Alg`,
  `Papers.«arxiv-2108.04109».erratum_corollary4_5_counterexample`: constructs the 3-dimensional
  algebra of type `IsCharTwoDimThreeType3` over `GaloisField 2 2` and proves `algLength ≠ 1`.
- `Papers.«arxiv-2108.04109».DoublyIndexedDim4Alg`,
  `Papers.«arxiv-2108.04109».erratum_theorem4_6_counterexample`: constructs a 4-dimensional
  algebra over `ZMod 2` satisfying the literal doubly-indexed condition `(I)` and proves
  `algLength ≠ 1`.

## Source correspondence

- `main.tex` (`arXiv:2108.04109`):
  - Theorem 3.13 (`\label{theorem3.9}`, lines 508–514) — `erratum_theorem3_9_counterexample`
  - Remark 3.14 (lines 546–548) — `erratum_remark_547_counterexample`,
    `erratum_remark_547_repaired`
  - Theorem 4.2 (`\label{theorem4.2}`, lines 573–580) — `erratum_theorem4_2_counterexample`
  - Corollary 4.5 (`\label{corollary4.5}`, lines 661–668) — `erratum_corollary4_5_counterexample`
  - Theorem 4.6 (`\label{4.6}`, lines 693–700) — `erratum_theorem4_6_counterexample`

## Formalization Notes

See `README.md#formalization-notes` for full mathematical explanations of all five items.
-/

public section

namespace Papers.arxiv_2108_04109

/-! ### 1. Associativity criterion in dimension `2` (`ℂ` over `ℝ`) -/

section ErratumTheorem39

/-- Over `ℝ` (characteristic `≠ 2`), `ℂ` is a `2`-dimensional associative unital algebra of length
`1` whose canonical basis `{1, I}` (`Complex.basisOneI`) is special, yet **every** choice of
special-basis parameters `(μ, β, α)` violates `∀ i ≠ 0, μ i = β i ^ 2` because `μ 1 = -1` whereas
`0 ≤ β 1 ^ 2`. -/
theorem erratum_theorem3_9_counterexample :
    (2 : ℝ) ≠ 0 ∧
      Module.finrank ℝ ℂ = 2 ∧
      NonAssocAlgebra.algLength ℝ ℂ = 1 ∧
      IsSpecialBasis Complex.basisOneI ∧
      (∀ x y z : ℂ, (x * y) * z = x * (y * z)) ∧
      (∀ (μ β : Fin 2 → ℝ) (α : Fin 2 → Fin 2 → ℝ),
        IsSpecialBasisWith Complex.basisOneI μ β α →
        ¬ (∀ i : Fin 2, i ≠ 0 → μ i = β i ^ 2)) := by
  refine ⟨two_ne_zero, Complex.finrank_real_complex, NonAssocAlgebra.algLength_real_complex,
    ⟨![0, (-1 : ℝ)], 0, 0, theorem3_9_dim_two_counterexample.2.2.1⟩, mul_assoc, ?_⟩
  intro μ β α hb hμ
  have h1 := hb.2.1 1 (by decide)
  have hI : Complex.basisOneI 1 = Complex.I := by simp
  rw [hI, Complex.I_mul_I] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.neg_re, Complex.one_re, Complex.real_smul, Complex.ofReal_re, mul_one] at hre
  have hsq : μ 1 = β 1 ^ 2 := hμ 1 (by decide)
  have hnonneg : 0 ≤ β 1 ^ 2 := sq_nonneg (β 1)
  linarith

end ErratumTheorem39

/-! ### 2. Nonassociative 3-dimensional example in Section 3 -/

section ErratumRemark547

/-- Concrete `3`-dimensional `ℚ`-algebra with basis `{1, a, b}` and multiplication `a^2 = 0`,
`b^2 = b`, `ab = 2·1 + a + b`, `ba = -a - b`. -/
@[ext]
structure Remark547CounterexampleAlg where
  /-- Coordinate vector in the basis `{1, a, b}`. -/
  coords : Fin 3 → ℚ

namespace Remark547CounterexampleAlg

/-- Zero element of `Remark547CounterexampleAlg`. -/
instance instZero : Zero Remark547CounterexampleAlg := ⟨⟨0⟩⟩
/-- Multiplicative identity `1 = (1, 0, 0)` of `Remark547CounterexampleAlg`. -/
instance instOne : One Remark547CounterexampleAlg := ⟨⟨![1, 0, 0]⟩⟩
/-- Addition on `Remark547CounterexampleAlg`. -/
instance instAdd : Add Remark547CounterexampleAlg := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
/-- Negation on `Remark547CounterexampleAlg`. -/
instance instNeg : Neg Remark547CounterexampleAlg := ⟨fun x ↦ ⟨-x.coords⟩⟩
/-- Subtraction on `Remark547CounterexampleAlg`. -/
instance instSub : Sub Remark547CounterexampleAlg := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
/-- Scalar multiplication on `Remark547CounterexampleAlg`. -/
instance instSMul {S : Type*} [SMul S ℚ] : SMul S Remark547CounterexampleAlg :=
  ⟨fun s x ↦ ⟨fun i ↦ s • x.coords i⟩⟩

/-- Bilinear multiplication table with `a^2 = 0`, `b^2 = b`, `ab = 2·1 + a + b`, `ba = -a - b`. -/
instance instMul : Mul Remark547CounterexampleAlg :=
  ⟨fun x y ↦ ⟨![
    x.coords 0 * y.coords 0 + 2 * (x.coords 1 * y.coords 2),
    x.coords 0 * y.coords 1 + x.coords 1 * y.coords 0 +
      x.coords 1 * y.coords 2 - x.coords 2 * y.coords 1,
    x.coords 0 * y.coords 2 + x.coords 2 * y.coords 0 + x.coords 2 * y.coords 2 +
      x.coords 1 * y.coords 2 - x.coords 2 * y.coords 1]⟩⟩

@[simp] private lemma zero_coords (i : Fin 3) :
    (0 : Remark547CounterexampleAlg).coords i = 0 := rfl

@[simp] private lemma one_coords :
    (1 : Remark547CounterexampleAlg).coords = ![1, 0, 0] := rfl

@[simp] private lemma add_coords (x y : Remark547CounterexampleAlg) (i : Fin 3) :
    (x + y).coords i = x.coords i + y.coords i := rfl

@[simp] private lemma neg_coords (x : Remark547CounterexampleAlg) (i : Fin 3) :
    (-x).coords i = -x.coords i := rfl

@[simp] private lemma sub_coords (x y : Remark547CounterexampleAlg) (i : Fin 3) :
    (x - y).coords i = x.coords i - y.coords i := rfl

@[simp] private lemma smul_coords {S : Type*} [SMul S ℚ]
    (s : S) (x : Remark547CounterexampleAlg) (i : Fin 3) :
    (s • x).coords i = s • x.coords i := rfl

@[simp] private lemma mul_coords (x y : Remark547CounterexampleAlg) :
    (x * y).coords = ![
      x.coords 0 * y.coords 0 + 2 * (x.coords 1 * y.coords 2),
      x.coords 0 * y.coords 1 + x.coords 1 * y.coords 0 +
        x.coords 1 * y.coords 2 - x.coords 2 * y.coords 1,
      x.coords 0 * y.coords 2 + x.coords 2 * y.coords 0 + x.coords 2 * y.coords 2 +
        x.coords 1 * y.coords 2 - x.coords 2 * y.coords 1] := rfl

/-- Additive abelian group structure on `Remark547CounterexampleAlg`. -/
instance instAddCommGroup : AddCommGroup Remark547CounterexampleAlg where
  add_assoc x y z := by ext i; exact add_assoc (x.coords i) (y.coords i) (z.coords i)
  zero_add x := by ext i; exact zero_add (x.coords i)
  add_zero x := by ext i; exact add_zero (x.coords i)
  nsmul := (· • ·)
  nsmul_zero x := by ext i; exact zero_nsmul (x.coords i)
  nsmul_succ n x := by ext i; exact succ_nsmul (x.coords i) n
  zsmul := (· • ·)
  zsmul_zero' x := by ext i; exact SubNegMonoid.zsmul_zero' (x.coords i)
  zsmul_succ' n x := by ext i; exact SubNegMonoid.zsmul_succ' n (x.coords i)
  zsmul_neg' n x := by ext i; exact SubNegMonoid.zsmul_neg' n (x.coords i)
  neg_add_cancel x := by ext i; exact neg_add_cancel (x.coords i)
  add_comm x y := by ext i; exact add_comm (x.coords i) (y.coords i)
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg (x.coords i) (y.coords i)

/-- Unital nonassociative ring structure on `Remark547CounterexampleAlg`. -/
instance instNonAssocRing : NonAssocRing Remark547CounterexampleAlg where
  left_distrib x y z := by ext i; fin_cases i <;> simp <;> ring
  right_distrib x y z := by ext i; fin_cases i <;> simp <;> ring
  zero_mul x := by ext i; fin_cases i <;> simp
  mul_zero x := by ext i; fin_cases i <;> simp
  one_mul x := by ext i; fin_cases i <;> simp
  mul_one x := by ext i; fin_cases i <;> simp

/-- `ℚ`-vector space structure on `Remark547CounterexampleAlg`. -/
instance instModule : Module ℚ Remark547CounterexampleAlg where
  one_smul x := by ext i; exact one_smul ℚ (x.coords i)
  mul_smul r s x := by ext i; exact mul_smul r s (x.coords i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r x y := by ext i; exact smul_add r (x.coords i) (y.coords i)
  add_smul r s x := by ext i; exact add_smul r s (x.coords i)
  zero_smul x := by ext i; exact zero_smul ℚ (x.coords i)

/-- `ℚ`-scalar multiplication commutes on the right with product in
`Remark547CounterexampleAlg`. -/
instance instSMulCommClass :
    SMulCommClass ℚ Remark547CounterexampleAlg Remark547CounterexampleAlg where
  smul_comm r x y := by ext i; fin_cases i <;> simp <;> ring

/-- `ℚ`-scalar multiplication commutes on the left with product in
`Remark547CounterexampleAlg`. -/
instance instIsScalarTower :
    IsScalarTower ℚ Remark547CounterexampleAlg Remark547CounterexampleAlg where
  smul_assoc r x y := by ext i; fin_cases i <;> simp <;> ring

/-- Linear equivalence from `Remark547CounterexampleAlg` to `Fin 3 → ℚ`. -/
def coordEquiv : Remark547CounterexampleAlg ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun := coords
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Standard `ℚ`-basis `{1, a, b}` of `Remark547CounterexampleAlg`. -/
noncomputable def stdBasis : Module.Basis (Fin 3) ℚ Remark547CounterexampleAlg :=
  Module.Basis.ofEquivFun coordEquiv

end Remark547CounterexampleAlg

/-- Counterexample showing that the `3`-dimensional algebra `F(1, a, b)` with `a^2 = 0`, `b^2 = b`,
`ab = 2·1 + a + b`, `ba = -a - b` does **not** have length `1`, because
`(a + b)^2 = 2·1 + b ∉ span {1, a + b}`. -/
theorem erratum_remark_547_counterexample :
    (2 : ℚ) ≠ 0 ∧
      Module.finrank ℚ Remark547CounterexampleAlg = 3 ∧
      (∃ a b : Remark547CounterexampleAlg,
        LinearIndependent ℚ ![1, a, b] ∧
        a * a = 0 ∧ b * b = b ∧
        a * b = 2 • (1 : Remark547CounterexampleAlg) + a + b ∧
        b * a = -a - b ∧
        (a + b) * (a + b) ∉ Submodule.span ℚ ({1, a + b} : Set _)) ∧
      NonAssocAlgebra.algLength ℚ Remark547CounterexampleAlg ≠ 1 := by
  have hdim : Module.finrank ℚ Remark547CounterexampleAlg = 3 := by
    rw [Remark547CounterexampleAlg.coordEquiv.finrank_eq, Module.finrank_fin_fun]
  have hfd : FiniteDimensional ℚ Remark547CounterexampleAlg :=
    Remark547CounterexampleAlg.coordEquiv.symm.finiteDimensional
  let a : Remark547CounterexampleAlg := ⟨![0, 1, 0]⟩
  let b : Remark547CounterexampleAlg := ⟨![0, 0, 1]⟩
  have hli : LinearIndependent ℚ ![1, a, b] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_three] at hc
    have h0 : c 0 = 0 := by simpa [a, b] using congrArg (fun z ↦ z.coords 0) hc
    have h1 : c 1 = 0 := by simpa [a, b] using congrArg (fun z ↦ z.coords 1) hc
    have h2 : c 2 = 0 := by simpa [a, b] using congrArg (fun z ↦ z.coords 2) hc
    intro i; fin_cases i <;> assumption
  have haa : a * a = 0 := by ext i; fin_cases i <;> simp [a]
  have hbb : b * b = b := by ext i; fin_cases i <;> simp [b]
  have hab : a * b = 2 • (1 : Remark547CounterexampleAlg) + a + b := by
    rw [two_smul]
    ext i
    fin_cases i
    · simp [a, b]; norm_num
    · simp [a, b]
    · simp [a, b]
  have hba : b * a = -a - b := by
    ext i; fin_cases i <;> simp [a, b]
  have hnot : (a + b) * (a + b) ∉
      Submodule.span ℚ ({(1 : Remark547CounterexampleAlg), a + b} : Set _) := by
    intro hmem
    rcases Submodule.mem_span_pair.mp hmem with ⟨α, β, hEq⟩
    have hc1 : β = 0 := by
      simpa [a, b] using congrArg (fun z : Remark547CounterexampleAlg ↦ z.coords 1) hEq
    have hc2 : β = 1 := by
      simpa [a, b] using congrArg (fun z : Remark547CounterexampleAlg ↦ z.coords 2) hEq
    linarith
  refine ⟨two_ne_zero, hdim, ⟨a, b, hli, haa, hbb, hab, hba, hnot⟩, fun hlen ↦ ?_⟩
  exact hnot (NonAssocAlgebra.sq_mem_span_of_algLength_le_one hlen.le (a + b))

/-- Repaired `3`-dimensional `ℚ`-algebra with basis `{1, a, b}` and multiplication `a^2 = 0`,
`b^2 = 0`, `ab = 2·1 + a + b`, `ba = -a - b`. -/
@[ext]
structure Remark547RepairedAlg where
  /-- Coordinate vector in the basis `{1, a, b}`. -/
  coords : Fin 3 → ℚ

namespace Remark547RepairedAlg

/-- Zero element of `Remark547RepairedAlg`. -/
instance instZero : Zero Remark547RepairedAlg := ⟨⟨0⟩⟩
/-- Multiplicative identity `1 = (1, 0, 0)` of `Remark547RepairedAlg`. -/
instance instOne : One Remark547RepairedAlg := ⟨⟨![1, 0, 0]⟩⟩
/-- Addition on `Remark547RepairedAlg`. -/
instance instAdd : Add Remark547RepairedAlg := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
/-- Negation on `Remark547RepairedAlg`. -/
instance instNeg : Neg Remark547RepairedAlg := ⟨fun x ↦ ⟨-x.coords⟩⟩
/-- Subtraction on `Remark547RepairedAlg`. -/
instance instSub : Sub Remark547RepairedAlg := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
/-- Scalar multiplication on `Remark547RepairedAlg`. -/
instance instSMul {S : Type*} [SMul S ℚ] : SMul S Remark547RepairedAlg :=
  ⟨fun s x ↦ ⟨fun i ↦ s • x.coords i⟩⟩

/-- Bilinear multiplication table with `a^2 = 0`, `b^2 = 0`, `ab = 2·1 + a + b`, `ba = -a - b`. -/
instance instMul : Mul Remark547RepairedAlg :=
  ⟨fun x y ↦ ⟨![
    x.coords 0 * y.coords 0 + 2 * (x.coords 1 * y.coords 2),
    x.coords 0 * y.coords 1 + x.coords 1 * y.coords 0 +
      x.coords 1 * y.coords 2 - x.coords 2 * y.coords 1,
    x.coords 0 * y.coords 2 + x.coords 2 * y.coords 0 +
      x.coords 1 * y.coords 2 - x.coords 2 * y.coords 1]⟩⟩

@[simp] private lemma zero_coords (i : Fin 3) :
    (0 : Remark547RepairedAlg).coords i = 0 := rfl

@[simp] private lemma one_coords :
    (1 : Remark547RepairedAlg).coords = ![1, 0, 0] := rfl

@[simp] private lemma add_coords (x y : Remark547RepairedAlg) (i : Fin 3) :
    (x + y).coords i = x.coords i + y.coords i := rfl

@[simp] private lemma neg_coords (x : Remark547RepairedAlg) (i : Fin 3) :
    (-x).coords i = -x.coords i := rfl

@[simp] private lemma sub_coords (x y : Remark547RepairedAlg) (i : Fin 3) :
    (x - y).coords i = x.coords i - y.coords i := rfl

@[simp] private lemma smul_coords {S : Type*} [SMul S ℚ]
    (s : S) (x : Remark547RepairedAlg) (i : Fin 3) :
    (s • x).coords i = s • x.coords i := rfl

@[simp] private lemma mul_coords (x y : Remark547RepairedAlg) :
    (x * y).coords = ![
      x.coords 0 * y.coords 0 + 2 * (x.coords 1 * y.coords 2),
      x.coords 0 * y.coords 1 + x.coords 1 * y.coords 0 +
        x.coords 1 * y.coords 2 - x.coords 2 * y.coords 1,
      x.coords 0 * y.coords 2 + x.coords 2 * y.coords 0 +
        x.coords 1 * y.coords 2 - x.coords 2 * y.coords 1] := rfl

/-- Additive abelian group structure on `Remark547RepairedAlg`. -/
instance instAddCommGroup : AddCommGroup Remark547RepairedAlg where
  add_assoc x y z := by ext i; exact add_assoc (x.coords i) (y.coords i) (z.coords i)
  zero_add x := by ext i; exact zero_add (x.coords i)
  add_zero x := by ext i; exact add_zero (x.coords i)
  nsmul := (· • ·)
  nsmul_zero x := by ext i; exact zero_nsmul (x.coords i)
  nsmul_succ n x := by ext i; exact succ_nsmul (x.coords i) n
  zsmul := (· • ·)
  zsmul_zero' x := by ext i; exact SubNegMonoid.zsmul_zero' (x.coords i)
  zsmul_succ' n x := by ext i; exact SubNegMonoid.zsmul_succ' n (x.coords i)
  zsmul_neg' n x := by ext i; exact SubNegMonoid.zsmul_neg' n (x.coords i)
  neg_add_cancel x := by ext i; exact neg_add_cancel (x.coords i)
  add_comm x y := by ext i; exact add_comm (x.coords i) (y.coords i)
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg (x.coords i) (y.coords i)

/-- Unital nonassociative ring structure on `Remark547RepairedAlg`. -/
instance instNonAssocRing : NonAssocRing Remark547RepairedAlg where
  left_distrib x y z := by ext i; fin_cases i <;> simp <;> ring
  right_distrib x y z := by ext i; fin_cases i <;> simp <;> ring
  zero_mul x := by ext i; fin_cases i <;> simp
  mul_zero x := by ext i; fin_cases i <;> simp
  one_mul x := by ext i; fin_cases i <;> simp
  mul_one x := by ext i; fin_cases i <;> simp

/-- `ℚ`-vector space structure on `Remark547RepairedAlg`. -/
instance instModule : Module ℚ Remark547RepairedAlg where
  one_smul x := by ext i; exact one_smul ℚ (x.coords i)
  mul_smul r s x := by ext i; exact mul_smul r s (x.coords i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r x y := by ext i; exact smul_add r (x.coords i) (y.coords i)
  add_smul r s x := by ext i; exact add_smul r s (x.coords i)
  zero_smul x := by ext i; exact zero_smul ℚ (x.coords i)

/-- `ℚ`-scalar multiplication commutes on the right with product in `Remark547RepairedAlg`. -/
instance instSMulCommClass : SMulCommClass ℚ Remark547RepairedAlg Remark547RepairedAlg where
  smul_comm r x y := by ext i; fin_cases i <;> simp <;> ring

/-- `ℚ`-scalar multiplication commutes on the left with product in `Remark547RepairedAlg`. -/
instance instIsScalarTower : IsScalarTower ℚ Remark547RepairedAlg Remark547RepairedAlg where
  smul_assoc r x y := by ext i; fin_cases i <;> simp <;> ring

/-- Linear equivalence from `Remark547RepairedAlg` to `Fin 3 → ℚ`. -/
def coordEquiv : Remark547RepairedAlg ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun := coords
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Standard `ℚ`-basis `{1, a, b}` of `Remark547RepairedAlg`. -/
noncomputable def stdBasis : Module.Basis (Fin 3) ℚ Remark547RepairedAlg :=
  Module.Basis.ofEquivFun coordEquiv

end Remark547RepairedAlg

/-- Repaired nonassociative `3`-dimensional `ℚ`-algebra of length `1`: replacing `b^2 = b` with
`b^2 = 0` yields a special basis `{1, a, b}` (`μ = 0`, `β = ![0, -1, 1]`, `α_{12} = 2`,
`α_{21} = 0`), nonassociativity `(a * b) * a ≠ a * (b * a)`, and `algLength = 1`. -/
theorem erratum_remark_547_repaired :
    (2 : ℚ) ≠ 0 ∧
      Module.finrank ℚ Remark547RepairedAlg = 3 ∧
      (∃ a b : Remark547RepairedAlg,
        LinearIndependent ℚ ![1, a, b] ∧
        a * a = 0 ∧ b * b = 0 ∧
        a * b = 2 • (1 : Remark547RepairedAlg) + a + b ∧
        b * a = -a - b) ∧
      (∃ x y z : Remark547RepairedAlg, (x * y) * z ≠ x * (y * z)) ∧
      NonAssocAlgebra.algLength ℚ Remark547RepairedAlg = 1 := by
  let B := Remark547RepairedAlg.stdBasis
  have hB0 : B 0 = 1 := by
    ext i; fin_cases i <;> simp [B, Remark547RepairedAlg.stdBasis, Remark547RepairedAlg.coordEquiv]
  have hB1 : B 1 = ⟨![0, 1, 0]⟩ := by
    ext i; fin_cases i <;> simp [B, Remark547RepairedAlg.stdBasis, Remark547RepairedAlg.coordEquiv]
  have hB2 : B 2 = ⟨![0, 0, 1]⟩ := by
    ext i; fin_cases i <;> simp [B, Remark547RepairedAlg.stdBasis, Remark547RepairedAlg.coordEquiv]
  let a := B 1
  let b := B 2
  have hli : LinearIndependent ℚ ![1, a, b] := by
    have hv : ![1, a, b] = B := by ext i; fin_cases i <;> simp [a, b, hB0]
    rw [hv]; exact B.linearIndependent
  have haa : a * a = 0 := by ext i; fin_cases i <;> simp [a, hB1]
  have hbb : b * b = 0 := by ext i; fin_cases i <;> simp [b, hB2]
  have hab : a * b = 2 • (1 : Remark547RepairedAlg) + a + b := by
    rw [two_smul]
    ext i
    fin_cases i
    · simp [a, b, hB1, hB2]; norm_num
    · simp [a, b, hB1, hB2]
    · simp [a, b, hB1, hB2]
  have hba : b * a = -a - b := by
    ext i; fin_cases i <;> simp [a, b, hB1, hB2]
  have hnonassoc : (a * b) * a ≠ a * (b * a) := by
    intro h
    have h0 := congrArg (fun z : Remark547RepairedAlg ↦ z.coords 0) h
    simp [a, b, hB1, hB2] at h0
  let α : Fin 3 → Fin 3 → ℚ := fun i j ↦ if i = 1 ∧ j = 2 then 2 else 0
  have hspec : IsSpecialBasisWith B 0 ![0, (-1 : ℚ), 1] α := by
    refine ⟨hB0, fun i hi ↦ ?_, fun i j hi hj hij ↦ ?_⟩
    · fin_cases i
      · exact absurd rfl hi
      · change a * a = 0 • (1 : Remark547RepairedAlg); rw [haa, zero_smul]
      · change b * b = 0 • (1 : Remark547RepairedAlg); rw [hbb, zero_smul]
    · fin_cases i <;> fin_cases j <;> try contradiction
      · change a * b = (2 : ℚ) • (1 : Remark547RepairedAlg) + (1 : ℚ) • a - (-1 : ℚ) • b
        rw [hab, two_smul]
        module
      · change b * a = (0 : ℚ) • (1 : Remark547RepairedAlg) + (-1 : ℚ) • b - (1 : ℚ) • a
        rw [hba, zero_smul, zero_add, neg_smul, one_smul, one_smul]
        module
  have hdim : Module.finrank ℚ Remark547RepairedAlg = 3 := by
    rw [Remark547RepairedAlg.coordEquiv.finrank_eq, Module.finrank_fin_fun]
  exact ⟨two_ne_zero, hdim, ⟨a, b, hli, haa, hbb, hab, hba⟩, ⟨a, b, a, hnonassoc⟩,
    algLength_eq_one_of_isSpecialBasis (by omega) ⟨_, _, _, hspec⟩⟩

end ErratumRemark547

/-! ### 3. Omitted fourth normal form over `𝔽₂` in dimension `3` -/

section ErratumTheorem42

/-- The `3`-dimensional associative upper-triangular matrix algebra
`Algebra.upperTriTwoSubalgebra (ZMod 2)` over `ZMod 2` has `algLength = 1`, admits a basis of
type `IsCharTwoDimThreeType4`, and admits no basis satisfying `Type1`, `Type2`, or `Type3`. -/
theorem erratum_theorem4_2_counterexample :
    Nat.card (ZMod 2) = 2 ∧
      Module.finrank (ZMod 2) (Algebra.upperTriTwoSubalgebra (ZMod 2)) = 3 ∧
      NonAssocAlgebra.algLength (ZMod 2) (Algebra.upperTriTwoSubalgebra (ZMod 2)) = 1 ∧
      (∃ b : Module.Basis (Fin 3) (ZMod 2) (Algebra.upperTriTwoSubalgebra (ZMod 2)),
        IsCharTwoDimThreeType4 b) ∧
      ¬ (∃ b : Module.Basis (Fin 3) (ZMod 2) (Algebra.upperTriTwoSubalgebra (ZMod 2)),
        IsCharTwoDimThreeType1 b ∨ IsCharTwoDimThreeType2 b ∨ IsCharTwoDimThreeType3 b) := by
  let e12 : Algebra.upperTriTwoSubalgebra (ZMod 2) := ⟨Matrix.single 0 1 1, by simp⟩
  let e11 : Algebra.upperTriTwoSubalgebra (ZMod 2) := ⟨Matrix.single 0 0 1, by simp⟩
  let v : Fin 3 → Algebra.upperTriTwoSubalgebra (ZMod 2) := ![1, e12, e11]
  have hv_li : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rw [Fin.sum_univ_three] at hc
    have hc0 : c 0 = 0 := by
      simpa [v, e12, e11] using
        congrArg (fun M : Algebra.upperTriTwoSubalgebra (ZMod 2) ↦ M.1 1 1) hc
    have hc1 : c 1 = 0 := by
      simpa [v, e12, e11] using
        congrArg (fun M : Algebra.upperTriTwoSubalgebra (ZMod 2) ↦ M.1 0 1) hc
    have hc2 : c 2 = 0 := by
      simpa [v, e12, e11, hc0] using
        congrArg (fun M : Algebra.upperTriTwoSubalgebra (ZMod 2) ↦ M.1 0 0) hc
    intro i; fin_cases i <;> assumption
  have hv_span : ⊤ ≤ Submodule.span (ZMod 2) (Set.range v) := by
    intro M _
    have h10 : M.1 1 0 = 0 := Algebra.mem_upperTriTwoSubalgebra_iff.mp M.2
    have hdecomp : M = M.1 1 1 • v 0 + M.1 0 1 • v 1 + (M.1 0 0 - M.1 1 1) • v 2 := by
      apply Subtype.ext
      ext i j; fin_cases i <;> fin_cases j <;> simp [v, e12, e11, h10]
    rw [hdecomp]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  let b : Module.Basis (Fin 3) (ZMod 2) (Algebra.upperTriTwoSubalgebra (ZMod 2)) :=
    Module.Basis.mk hv_li hv_span
  have hb0 : b 0 = 1 := by simp [b, v]
  have hb1 : b 1 = e12 := by simp [b, v]
  have hb2 : b 2 = e11 := by simp [b, v]
  have h11 : b 1 * b 1 = 0 := Subtype.ext (by
    rw [hb1]; change Matrix.single (0 : Fin 2) 1 (1 : ZMod 2) * Matrix.single 0 1 1 = 0; simp)
  have h22 : b 2 * b 2 = b 2 := Subtype.ext (by
    rw [hb2]; change Matrix.single (0 : Fin 2) 0 (1 : ZMod 2) * Matrix.single 0 0 1 =
      Matrix.single 0 0 1; simp)
  have h12 : b 1 * b 2 = 0 := Subtype.ext (by
    rw [hb1, hb2]; change Matrix.single (0 : Fin 2) 1 (1 : ZMod 2) * Matrix.single 0 0 1 = 0; simp)
  have h21 : b 2 * b 1 = b 1 := Subtype.ext (by
    rw [hb2, hb1]; change Matrix.single (0 : Fin 2) 0 (1 : ZMod 2) * Matrix.single 0 1 1 =
      Matrix.single 0 1 1; simp)
  have htype4 : IsCharTwoDimThreeType4 b := by
    refine ⟨hb0, ?_, ?_, ?_, ?_⟩
    · rw [h11]; exact congOne_refl _
    · rw [h22]; exact congOne_refl _
    · rw [h12]; exact congOne_refl _
    · rw [h21]; exact congOne_refl _
  have hcard : Nat.card (ZMod 2) = 2 := by simp
  have hdim : Module.finrank (ZMod 2) (Algebra.upperTriTwoSubalgebra (ZMod 2)) = 3 := by
    simpa using Module.finrank_eq_card_basis b
  have hfd : FiniteDimensional (ZMod 2) (Algebra.upperTriTwoSubalgebra (ZMod 2)) :=
    b.finiteDimensional_of_finite
  have hlen : NonAssocAlgebra.algLength (ZMod 2) (Algebra.upperTriTwoSubalgebra (ZMod 2)) = 1 :=
    Algebra.algLength_eq_one_of_type5 (Algebra.isLengthOneAssocType5_upperTriTwo (ZMod 2))
  refine ⟨hcard, hdim, hlen, ⟨b, htype4⟩, ?_⟩
  rintro ⟨b', hb' | hb' | hb'⟩
  · exact (theorem4_2_types_mutually_exclusive hcard).2.2.1 ⟨⟨b', hb'⟩, ⟨b, htype4⟩⟩
  · exact (theorem4_2_types_mutually_exclusive hcard).2.2.2.2.1 ⟨⟨b', hb'⟩, ⟨b, htype4⟩⟩
  · exact (theorem4_2_types_mutually_exclusive hcard).2.2.2.2.2 ⟨⟨b', hb'⟩, ⟨b, htype4⟩⟩

end ErratumTheorem42

/-! ### 4. Type 3 fails length one over proper extensions of `𝔽₂` -/

section ErratumCorollary45

/-- Concrete `3`-dimensional algebra over `F₄ = GaloisField 2 2` with basis `{1, a, b}` and
multiplication `a^2 = 0`, `b^2 = b`, `ab = 0`, `ba = b` (`IsCharTwoDimThreeType3`). -/
@[ext]
structure ProperExtType3Alg where
  /-- Coordinate vector in the basis `{1, a, b}` over `GaloisField 2 2`. -/
  coords : Fin 3 → GaloisField 2 2

namespace ProperExtType3Alg

/-- Zero element of `ProperExtType3Alg`. -/
noncomputable instance instZero : Zero ProperExtType3Alg := ⟨⟨0⟩⟩
/-- Multiplicative identity `1 = (1, 0, 0)` of `ProperExtType3Alg`. -/
noncomputable instance instOne : One ProperExtType3Alg := ⟨⟨![1, 0, 0]⟩⟩
/-- Addition on `ProperExtType3Alg`. -/
noncomputable instance instAdd : Add ProperExtType3Alg := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
/-- Negation on `ProperExtType3Alg`. -/
noncomputable instance instNeg : Neg ProperExtType3Alg := ⟨fun x ↦ ⟨-x.coords⟩⟩
/-- Subtraction on `ProperExtType3Alg`. -/
noncomputable instance instSub : Sub ProperExtType3Alg := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
/-- Scalar multiplication on `ProperExtType3Alg`. -/
noncomputable instance instSMul {S : Type*} [SMul S (GaloisField 2 2)] :
    SMul S ProperExtType3Alg :=
  ⟨fun s x ↦ ⟨fun i ↦ s • x.coords i⟩⟩

/-- Multiplication table with `a^2 = 0`, `b^2 = b`, `ab = 0`, `ba = b`. -/
noncomputable instance instMul : Mul ProperExtType3Alg :=
  ⟨fun x y ↦ ⟨![
    x.coords 0 * y.coords 0,
    x.coords 0 * y.coords 1 + x.coords 1 * y.coords 0,
    x.coords 0 * y.coords 2 + x.coords 2 * y.coords 0 + x.coords 2 * (y.coords 1 + y.coords 2)]⟩⟩

@[simp] private lemma zero_coords (i : Fin 3) :
    (0 : ProperExtType3Alg).coords i = 0 := rfl

@[simp] private lemma one_coords :
    (1 : ProperExtType3Alg).coords = ![1, 0, 0] := rfl

@[simp] private lemma add_coords (x y : ProperExtType3Alg) (i : Fin 3) :
    (x + y).coords i = x.coords i + y.coords i := rfl

@[simp] private lemma neg_coords (x : ProperExtType3Alg) (i : Fin 3) :
    (-x).coords i = -x.coords i := rfl

@[simp] private lemma sub_coords (x y : ProperExtType3Alg) (i : Fin 3) :
    (x - y).coords i = x.coords i - y.coords i := rfl

@[simp] private lemma smul_coords {S : Type*} [SMul S (GaloisField 2 2)]
    (s : S) (x : ProperExtType3Alg) (i : Fin 3) :
    (s • x).coords i = s • x.coords i := rfl

@[simp] private lemma mul_coords (x y : ProperExtType3Alg) :
    (x * y).coords = ![
      x.coords 0 * y.coords 0,
      x.coords 0 * y.coords 1 + x.coords 1 * y.coords 0,
      x.coords 0 * y.coords 2 + x.coords 2 * y.coords 0 +
        x.coords 2 * (y.coords 1 + y.coords 2)] := rfl

/-- Additive abelian group structure on `ProperExtType3Alg`. -/
noncomputable instance instAddCommGroup : AddCommGroup ProperExtType3Alg where
  add_assoc x y z := by ext i; exact add_assoc (x.coords i) (y.coords i) (z.coords i)
  zero_add x := by ext i; exact zero_add (x.coords i)
  add_zero x := by ext i; exact add_zero (x.coords i)
  nsmul := (· • ·)
  nsmul_zero x := by ext i; exact zero_nsmul (x.coords i)
  nsmul_succ n x := by ext i; exact succ_nsmul (x.coords i) n
  zsmul := (· • ·)
  zsmul_zero' x := by ext i; exact SubNegMonoid.zsmul_zero' (x.coords i)
  zsmul_succ' n x := by ext i; exact SubNegMonoid.zsmul_succ' n (x.coords i)
  zsmul_neg' n x := by ext i; exact SubNegMonoid.zsmul_neg' n (x.coords i)
  neg_add_cancel x := by ext i; exact neg_add_cancel (x.coords i)
  add_comm x y := by ext i; exact add_comm (x.coords i) (y.coords i)
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg (x.coords i) (y.coords i)

/-- Unital nonassociative ring structure on `ProperExtType3Alg`. -/
noncomputable instance instNonAssocRing : NonAssocRing ProperExtType3Alg where
  left_distrib x y z := by ext i; fin_cases i <;> simp <;> ring
  right_distrib x y z := by ext i; fin_cases i <;> simp <;> ring
  zero_mul x := by ext i; fin_cases i <;> simp
  mul_zero x := by ext i; fin_cases i <;> simp
  one_mul x := by ext i; fin_cases i <;> simp
  mul_one x := by ext i; fin_cases i <;> simp

/-- `GaloisField 2 2`-vector space structure on `ProperExtType3Alg`. -/
noncomputable instance instModule : Module (GaloisField 2 2) ProperExtType3Alg where
  one_smul x := by ext i; exact one_smul (GaloisField 2 2) (x.coords i)
  mul_smul r s x := by ext i; exact mul_smul r s (x.coords i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r x y := by ext i; exact smul_add r (x.coords i) (y.coords i)
  add_smul r s x := by ext i; exact add_smul r s (x.coords i)
  zero_smul x := by ext i; exact zero_smul (GaloisField 2 2) (x.coords i)

/-- Scalar multiplication commutes on the right with product in `ProperExtType3Alg`. -/
noncomputable instance instSMulCommClass :
    SMulCommClass (GaloisField 2 2) ProperExtType3Alg ProperExtType3Alg where
  smul_comm r x y := by ext i; fin_cases i <;> simp <;> ring

/-- Scalar multiplication commutes on the left with product in `ProperExtType3Alg`. -/
noncomputable instance instIsScalarTower :
    IsScalarTower (GaloisField 2 2) ProperExtType3Alg ProperExtType3Alg where
  smul_assoc r x y := by ext i; fin_cases i <;> simp <;> ring

/-- Linear equivalence from `ProperExtType3Alg` to `Fin 3 → GaloisField 2 2`. -/
noncomputable def coordEquiv : ProperExtType3Alg ≃ₗ[GaloisField 2 2] (Fin 3 → GaloisField 2 2) where
  toFun := coords
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Standard `GaloisField 2 2`-basis of `ProperExtType3Alg`. -/
noncomputable def stdBasis : Module.Basis (Fin 3) (GaloisField 2 2) ProperExtType3Alg :=
  Module.Basis.ofEquivFun coordEquiv

end ProperExtType3Alg

/-- Counterexample showing that the third normal form (`IsCharTwoDimThreeType3`) does not have
length `1` over the proper extension `GaloisField 2 2` of `𝔽₂`. -/
theorem erratum_corollary4_5_counterexample :
    CharP (GaloisField 2 2) 2 ∧
      2 < Nat.card (GaloisField 2 2) ∧
      Module.finrank (GaloisField 2 2) ProperExtType3Alg = 3 ∧
      (∃ b : Module.Basis (Fin 3) (GaloisField 2 2) ProperExtType3Alg,
        IsCharTwoDimThreeType3 b) ∧
      NonAssocAlgebra.algLength (GaloisField 2 2) ProperExtType3Alg ≠ 1 := by
  have hchar : CharP (GaloisField 2 2) 2 := inferInstance
  have hcard : Nat.card (GaloisField 2 2) = 4 := by
    simpa using GaloisField.card 2 2 (by decide)
  have hdim : Module.finrank (GaloisField 2 2) ProperExtType3Alg = 3 := by
    rw [ProperExtType3Alg.coordEquiv.finrank_eq, Module.finrank_fin_fun]
  let b := ProperExtType3Alg.stdBasis
  have hb0 : b 0 = 1 := by
    ext i; fin_cases i <;> simp [b, ProperExtType3Alg.stdBasis, ProperExtType3Alg.coordEquiv]
  have hb1 : b 1 = ⟨![0, 1, 0]⟩ := by
    ext i; fin_cases i <;> simp [b, ProperExtType3Alg.stdBasis, ProperExtType3Alg.coordEquiv]
  have hb2 : b 2 = ⟨![0, 0, 1]⟩ := by
    ext i; fin_cases i <;> simp [b, ProperExtType3Alg.stdBasis, ProperExtType3Alg.coordEquiv]
  have h11 : b 1 * b 1 = 0 := by ext i; fin_cases i <;> simp [hb1]
  have h22 : b 2 * b 2 = b 2 := by ext i; fin_cases i <;> simp [hb2]
  have h12 : b 1 * b 2 = 0 := by ext i; fin_cases i <;> simp [hb1, hb2]
  have h21 : b 2 * b 1 = b 2 := by ext i; fin_cases i <;> simp [hb1, hb2]
  have h3 : IsCharTwoDimThreeType3 b := by
    refine ⟨hb0, ?_, ?_, ?_, ?_⟩
    · rw [h11]; exact congOne_refl _
    · rw [h22]; exact congOne_refl _
    · rw [h12]; exact congOne_refl _
    · rw [h21]; exact congOne_refl _
  exact ⟨hchar, by omega, hdim, ⟨b, h3⟩,
    not_algLength_eq_one_of_type3_proper_ext (Or.inl (by omega)) h3⟩

end ErratumCorollary45

/-! ### 5. Doubly-indexed vs singly-indexed parameters in dimension `≥ 4` -/

section ErratumTheorem46

/-- Concrete `4`-dimensional `ZMod 2`-algebra with basis `{1, a₁, a₂, a₃}` satisfying
`a_i^2 = 0`, `a₁ a₂ = a₂ a₁ = a₁`, and all remaining products `0`. -/
@[ext]
structure DoublyIndexedDim4Alg where
  /-- Coordinate vector in the basis `{1, a₁, a₂, a₃}` over `ZMod 2`. -/
  coords : Fin 4 → ZMod 2

namespace DoublyIndexedDim4Alg

/-- Zero element of `DoublyIndexedDim4Alg`. -/
instance instZero : Zero DoublyIndexedDim4Alg := ⟨⟨0⟩⟩
/-- Multiplicative identity `1 = (1, 0, 0, 0)` of `DoublyIndexedDim4Alg`. -/
instance instOne : One DoublyIndexedDim4Alg := ⟨⟨![1, 0, 0, 0]⟩⟩
/-- Addition on `DoublyIndexedDim4Alg`. -/
instance instAdd : Add DoublyIndexedDim4Alg := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
/-- Negation on `DoublyIndexedDim4Alg`. -/
instance instNeg : Neg DoublyIndexedDim4Alg := ⟨fun x ↦ ⟨-x.coords⟩⟩
/-- Subtraction on `DoublyIndexedDim4Alg`. -/
instance instSub : Sub DoublyIndexedDim4Alg := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
/-- Scalar multiplication on `DoublyIndexedDim4Alg`. -/
instance instSMul {S : Type*} [SMul S (ZMod 2)] : SMul S DoublyIndexedDim4Alg :=
  ⟨fun s x ↦ ⟨fun i ↦ s • x.coords i⟩⟩

/-- Multiplication table with `a_i^2 = 0`, `a₁ a₂ = a₂ a₁ = a₁`, and all other pairs `0`. -/
instance instMul : Mul DoublyIndexedDim4Alg :=
  ⟨fun x y ↦ ⟨![
    x.coords 0 * y.coords 0,
    x.coords 0 * y.coords 1 + x.coords 1 * y.coords 0 +
      x.coords 1 * y.coords 2 + x.coords 2 * y.coords 1,
    x.coords 0 * y.coords 2 + x.coords 2 * y.coords 0,
    x.coords 0 * y.coords 3 + x.coords 3 * y.coords 0]⟩⟩

@[simp] private lemma zero_coords (i : Fin 4) :
    (0 : DoublyIndexedDim4Alg).coords i = 0 := rfl

@[simp] private lemma one_coords :
    (1 : DoublyIndexedDim4Alg).coords = ![1, 0, 0, 0] := rfl

@[simp] private lemma add_coords (x y : DoublyIndexedDim4Alg) (i : Fin 4) :
    (x + y).coords i = x.coords i + y.coords i := rfl

@[simp] private lemma neg_coords (x : DoublyIndexedDim4Alg) (i : Fin 4) :
    (-x).coords i = -x.coords i := rfl

@[simp] private lemma sub_coords (x y : DoublyIndexedDim4Alg) (i : Fin 4) :
    (x - y).coords i = x.coords i - y.coords i := rfl

@[simp] private lemma smul_coords {S : Type*} [SMul S (ZMod 2)]
    (s : S) (x : DoublyIndexedDim4Alg) (i : Fin 4) :
    (s • x).coords i = s • x.coords i := rfl

@[simp] private lemma mul_coords (x y : DoublyIndexedDim4Alg) :
    (x * y).coords = ![
      x.coords 0 * y.coords 0,
      x.coords 0 * y.coords 1 + x.coords 1 * y.coords 0 +
        x.coords 1 * y.coords 2 + x.coords 2 * y.coords 1,
      x.coords 0 * y.coords 2 + x.coords 2 * y.coords 0,
      x.coords 0 * y.coords 3 + x.coords 3 * y.coords 0] := rfl

/-- Additive abelian group structure on `DoublyIndexedDim4Alg`. -/
instance instAddCommGroup : AddCommGroup DoublyIndexedDim4Alg where
  add_assoc x y z := by ext i; exact add_assoc (x.coords i) (y.coords i) (z.coords i)
  zero_add x := by ext i; exact zero_add (x.coords i)
  add_zero x := by ext i; exact add_zero (x.coords i)
  nsmul := (· • ·)
  nsmul_zero x := by ext i; exact zero_nsmul (x.coords i)
  nsmul_succ n x := by ext i; exact succ_nsmul (x.coords i) n
  zsmul := (· • ·)
  zsmul_zero' x := by ext i; exact SubNegMonoid.zsmul_zero' (x.coords i)
  zsmul_succ' n x := by ext i; exact SubNegMonoid.zsmul_succ' n (x.coords i)
  zsmul_neg' n x := by ext i; exact SubNegMonoid.zsmul_neg' n (x.coords i)
  neg_add_cancel x := by ext i; exact neg_add_cancel (x.coords i)
  add_comm x y := by ext i; exact add_comm (x.coords i) (y.coords i)
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg (x.coords i) (y.coords i)

/-- Unital nonassociative ring structure on `DoublyIndexedDim4Alg`. -/
instance instNonAssocRing : NonAssocRing DoublyIndexedDim4Alg where
  left_distrib x y z := by ext i; fin_cases i <;> simp <;> ring
  right_distrib x y z := by ext i; fin_cases i <;> simp <;> ring
  zero_mul x := by ext i; fin_cases i <;> simp
  mul_zero x := by ext i; fin_cases i <;> simp
  one_mul x := by ext i; fin_cases i <;> simp
  mul_one x := by ext i; fin_cases i <;> simp

/-- `ZMod 2`-vector space structure on `DoublyIndexedDim4Alg`. -/
instance instModule : Module (ZMod 2) DoublyIndexedDim4Alg where
  one_smul x := by ext i; exact one_smul (ZMod 2) (x.coords i)
  mul_smul r s x := by ext i; exact mul_smul r s (x.coords i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r x y := by ext i; exact smul_add r (x.coords i) (y.coords i)
  add_smul r s x := by ext i; exact add_smul r s (x.coords i)
  zero_smul x := by ext i; exact zero_smul (ZMod 2) (x.coords i)

/-- Scalar multiplication commutes on the right with product in `DoublyIndexedDim4Alg`. -/
instance instSMulCommClass :
    SMulCommClass (ZMod 2) DoublyIndexedDim4Alg DoublyIndexedDim4Alg where
  smul_comm r x y := by ext i; fin_cases i <;> simp <;> ring

/-- Scalar multiplication commutes on the left with product in `DoublyIndexedDim4Alg`. -/
instance instIsScalarTower :
    IsScalarTower (ZMod 2) DoublyIndexedDim4Alg DoublyIndexedDim4Alg where
  smul_assoc r x y := by ext i; fin_cases i <;> simp <;> ring

/-- Linear equivalence from `DoublyIndexedDim4Alg` to `Fin 4 → ZMod 2`. -/
def coordEquiv : DoublyIndexedDim4Alg ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun := coords
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Standard `ZMod 2`-basis `{1, a₁, a₂, a₃}` of `DoublyIndexedDim4Alg`. -/
noncomputable def stdBasis : Module.Basis (Fin 4) (ZMod 2) DoublyIndexedDim4Alg :=
  Module.Basis.ofEquivFun coordEquiv

end DoublyIndexedDim4Alg

/-- Counterexample showing that the literal doubly-indexed `(I)` condition fails to force
`algLength = 1` in dimension `≥ 4`: `DoublyIndexedDim4Alg` over `ZMod 2` satisfies
`b i * b i ≡ 0` and `b i * b j ≡ b j * b i ≡ β i j • b i + β j i • b j`, yet
`b 2 * (b 1 + b 3) = b 1 ∉ span {1, b 2, b 1 + b 3}`, so `algLength ≠ 1`. -/
theorem erratum_theorem4_6_counterexample :
    CharP (ZMod 2) 2 ∧
      4 ≤ Module.finrank (ZMod 2) DoublyIndexedDim4Alg ∧
      (∃ (b : Module.Basis (Fin 4) (ZMod 2) DoublyIndexedDim4Alg)
        (β : Fin 4 → Fin 4 → ZMod 2),
        b 0 = 1 ∧
        (∀ i : Fin 4, i ≠ 0 → congOne (ZMod 2) (b i * b i) 0) ∧
        (∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
          congOne (ZMod 2) (b i * b j) (β i j • b i + β j i • b j) ∧
          congOne (ZMod 2) (b j * b i) (β i j • b i + β j i • b j))) ∧
      NonAssocAlgebra.algLength (ZMod 2) DoublyIndexedDim4Alg ≠ 1 := by
  have hchar : CharP (ZMod 2) 2 := inferInstance
  have hdim : Module.finrank (ZMod 2) DoublyIndexedDim4Alg = 4 := by
    rw [DoublyIndexedDim4Alg.coordEquiv.finrank_eq, Module.finrank_fin_fun]
  have hfd : FiniteDimensional (ZMod 2) DoublyIndexedDim4Alg :=
    DoublyIndexedDim4Alg.coordEquiv.symm.finiteDimensional
  let b := DoublyIndexedDim4Alg.stdBasis
  have hb0 : b 0 = 1 := by
    ext i; fin_cases i <;> simp [b, DoublyIndexedDim4Alg.stdBasis, DoublyIndexedDim4Alg.coordEquiv]
  have hb1 : b 1 = ⟨![0, 1, 0, 0]⟩ := by
    ext i; fin_cases i <;> simp [b, DoublyIndexedDim4Alg.stdBasis, DoublyIndexedDim4Alg.coordEquiv]
  have hb2 : b 2 = ⟨![0, 0, 1, 0]⟩ := by
    ext i; fin_cases i <;> simp [b, DoublyIndexedDim4Alg.stdBasis, DoublyIndexedDim4Alg.coordEquiv]
  have hb3 : b 3 = ⟨![0, 0, 0, 1]⟩ := by
    ext i; fin_cases i <;> simp [b, DoublyIndexedDim4Alg.stdBasis, DoublyIndexedDim4Alg.coordEquiv]
  let β : Fin 4 → Fin 4 → ZMod 2 := fun i j ↦ if i = 1 ∧ j = 2 then 1 else 0
  have h11 : b 1 * b 1 = 0 := by ext k; fin_cases k <;> simp [hb1]
  have h22 : b 2 * b 2 = 0 := by ext k; fin_cases k <;> simp [hb2]
  have h33 : b 3 * b 3 = 0 := by ext k; fin_cases k <;> simp [hb3]
  have h12 : b 1 * b 2 = b 1 := by ext k; fin_cases k <;> simp [hb1, hb2]
  have h21 : b 2 * b 1 = b 1 := by ext k; fin_cases k <;> simp [hb1, hb2]
  have h13 : b 1 * b 3 = 0 := by ext k; fin_cases k <;> simp [hb1, hb3]
  have h31 : b 3 * b 1 = 0 := by ext k; fin_cases k <;> simp [hb1, hb3]
  have h23 : b 2 * b 3 = 0 := by ext k; fin_cases k <;> simp [hb2, hb3]
  have h32 : b 3 * b 2 = 0 := by ext k; fin_cases k <;> simp [hb2, hb3]
  have hsq : ∀ i : Fin 4, i ≠ 0 → congOne (ZMod 2) (b i * b i) 0 := by
    intro i hi
    fin_cases i
    · exact absurd rfl hi
    · change congOne (ZMod 2) (b 1 * b 1) 0; rw [h11]; exact congOne_refl _
    · change congOne (ZMod 2) (b 2 * b 2) 0; rw [h22]; exact congOne_refl _
    · change congOne (ZMod 2) (b 3 * b 3) 0; rw [h33]; exact congOne_refl _
  have hmul : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      congOne (ZMod 2) (b i * b j) (β i j • b i + β j i • b j) ∧
      congOne (ZMod 2) (b j * b i) (β i j • b i + β j i • b j) := by
    intro i j hi hj hij
    fin_cases i <;> fin_cases j <;> try contradiction
    · change congOne (ZMod 2) (b 1 * b 2) (β 1 2 • b 1 + β 2 1 • b 2) ∧
        congOne (ZMod 2) (b 2 * b 1) (β 1 2 • b 1 + β 2 1 • b 2)
      rw [h12, h21, show β 1 2 • b 1 + β 2 1 • b 2 = b 1 by simp [β]]
      exact ⟨congOne_refl _, congOne_refl _⟩
    · change congOne (ZMod 2) (b 1 * b 3) (β 1 3 • b 1 + β 3 1 • b 3) ∧
        congOne (ZMod 2) (b 3 * b 1) (β 1 3 • b 1 + β 3 1 • b 3)
      rw [h13, h31, show β 1 3 • b 1 + β 3 1 • b 3 = 0 by simp [β]]
      exact ⟨congOne_refl _, congOne_refl _⟩
    · change congOne (ZMod 2) (b 2 * b 1) (β 2 1 • b 2 + β 1 2 • b 1) ∧
        congOne (ZMod 2) (b 1 * b 2) (β 2 1 • b 2 + β 1 2 • b 1)
      rw [h21, h12, show β 2 1 • b 2 + β 1 2 • b 1 = b 1 by simp [β]]
      exact ⟨congOne_refl _, congOne_refl _⟩
    · change congOne (ZMod 2) (b 2 * b 3) (β 2 3 • b 2 + β 3 2 • b 3) ∧
        congOne (ZMod 2) (b 3 * b 2) (β 2 3 • b 2 + β 3 2 • b 3)
      rw [h23, h32, show β 2 3 • b 2 + β 3 2 • b 3 = 0 by simp [β]]
      exact ⟨congOne_refl _, congOne_refl _⟩
    · change congOne (ZMod 2) (b 3 * b 1) (β 3 1 • b 3 + β 1 3 • b 1) ∧
        congOne (ZMod 2) (b 1 * b 3) (β 3 1 • b 3 + β 1 3 • b 1)
      rw [h31, h13, show β 3 1 • b 3 + β 1 3 • b 1 = 0 by simp [β]]
      exact ⟨congOne_refl _, congOne_refl _⟩
    · change congOne (ZMod 2) (b 3 * b 2) (β 3 2 • b 3 + β 2 3 • b 2) ∧
        congOne (ZMod 2) (b 2 * b 3) (β 3 2 • b 3 + β 2 3 • b 2)
      rw [h32, h23, show β 3 2 • b 3 + β 2 3 • b 2 = 0 by simp [β]]
      exact ⟨congOne_refl _, congOne_refl _⟩
  refine ⟨hchar, by omega, ⟨b, β, hb0, hsq, hmul⟩, fun hlen ↦ ?_⟩
  have hmem := NonAssocAlgebra.algLength_le_one_iff_forall_mul_mem_span.mp hlen.le (b 2) (b 1 + b 3)
  rcases Submodule.mem_span_triple.mp hmem with ⟨α₀, α₁, α₂, hEq⟩
  have hprod : b 2 * (b 1 + b 3) = b 1 := by ext k; fin_cases k <;> simp [hb1, hb2, hb3]
  rw [hprod] at hEq
  have hc1 : α₂ = (1 : ZMod 2) := by
    simpa [hb1, hb2, hb3] using congrArg (fun z : DoublyIndexedDim4Alg ↦ z.coords 1) hEq
  have hc3 : α₂ = (0 : ZMod 2) := by
    simpa [hb1, hb2, hb3] using congrArg (fun z : DoublyIndexedDim4Alg ↦ z.coords 3) hEq
  exact one_ne_zero (hc1.symm.trans hc3)

end ErratumTheorem46

end Papers.arxiv_2108_04109

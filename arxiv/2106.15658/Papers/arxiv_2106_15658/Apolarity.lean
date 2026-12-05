module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Brustenga i Moncusí, Shreedevi K.
   Masuti, "The Waring rank of binary binomial forms", arXiv:2106.15658,
   https://arxiv.org/abs/2106.15658, DOI: https://doi.org/10.2140/pjm.2021.313.327. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.Apolarity
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Binary Apolarity, Hilbert Function, and Coordinate Changes

Foundational definitions and algebraic lemmas for binary forms `MvPolynomial (Fin 2) K` over a
field `K`:
1. **Binary monomials, binomials, powers, and split forms**: `binaryMonomial`, `binaryBinomial`,
   `isPowerOfLinearForm`, and `splitsIntoLinearFactors`, together with degree and evaluation API.
2. **Falling factorials and differential action**: `fallingFact` and the closed formula
   `diffOp_binaryMonomial` for `diffOp (binaryMonomial K i k) (binaryMonomial K m n)`.
3. **Apolar ideal and Hilbert function**: `apolarIdeal`, `apolarIdealPiece`, `apolarSpan`,
   `apolarSpanPiece`, `hilbertFunction`, `finrank_homogeneousSubmodule_fin2`, the Hilbert function
   duality identity `hilbertFunction_apolarIdeal_eq_finrank_apolarSpanPiece`, and the initial-degree
   criterion `apolarIdealPiece_eq_bot_of_forall_monomial_mem`.
4. **Linear coordinate changes (`\mathrm{GL}_2(K)`)**: `coordChange` and invariance of
   `MvPolynomial.waringRank` under invertible linear transformations, nonzero scalar multiples,
   variable swaps, and variable rescalings.
5. **Square-freeness criteria**: square-freeness of `X 0 ^ n + C c * X 1 ^ n` and
   `X 0 * (X 0 ^ n + C c * X 1 ^ n)` in characteristic zero, and non-square-freeness of multiples
   of `X 0 ^ 2` or `X 1 ^ 2`.

## Main declarations

- `Papers.arxiv_2106_15658.binaryMonomial`, `Papers.arxiv_2106_15658.binaryBinomial`,
  `Papers.arxiv_2106_15658.isPowerOfLinearForm`,
  `Papers.arxiv_2106_15658.splitsIntoLinearFactors`
- `Papers.arxiv_2106_15658.fallingFact`, `Papers.arxiv_2106_15658.diffOp_binaryMonomial`
- `Papers.arxiv_2106_15658.apolarIdeal`, `Papers.arxiv_2106_15658.apolarIdealPiece`,
  `Papers.arxiv_2106_15658.apolarSpan`, `Papers.arxiv_2106_15658.apolarSpanPiece`,
  `Papers.arxiv_2106_15658.hilbertFunction`,
  `Papers.arxiv_2106_15658.finrank_homogeneousSubmodule_fin2`,
  `Papers.arxiv_2106_15658.hilbertFunction_apolarIdeal_eq_finrank_apolarSpanPiece`,
  `Papers.arxiv_2106_15658.apolarIdealPiece_eq_bot_of_forall_monomial_mem`
- `Papers.arxiv_2106_15658.coordChange`, `Papers.arxiv_2106_15658.waringRank_coordChange`,
  `Papers.arxiv_2106_15658.waringRank_smul`, `Papers.arxiv_2106_15658.waringRank_swap_vars`,
  `Papers.arxiv_2106_15658.waringRank_scale_vars`
- `Papers.arxiv_2106_15658.squarefree_X_pow_add_C_mul_Y_pow`,
  `Papers.arxiv_2106_15658.squarefree_X_mul_X_pow_add_C_mul_Y_pow`,
  `Papers.arxiv_2106_15658.not_squarefree_of_Y_sq_dvd`,
  `Papers.arxiv_2106_15658.not_squarefree_of_X_sq_dvd`

## Source correspondence

- Definition 2.1 (`def:apolar-ideal`): `apolarIdeal`, `mem_apolarIdeal_iff`, `apolarIdealPiece`.
- Equation (\dag) (`Eqn:HFViaDual`): `hilbertFunction`, `apolarSpan`, `apolarSpanPiece`,
  `hilbertFunction_apolarIdeal_eq_finrank_apolarSpanPiece`,
  `apolarIdealPiece_eq_bot_of_forall_monomial_mem`.
-/

public section

namespace Papers.arxiv_2106_15658

open MvPolynomial

/-! ### 1. Binary Monomials, Binomials, Powers, and Split Forms -/

section BinaryForms

/-- The binary monomial `X 0 ^ m * X 1 ^ n` in `MvPolynomial (Fin 2) K`. -/
noncomputable def binaryMonomial (K : Type*) [CommSemiring K] (m n : ℕ) :
    MvPolynomial (Fin 2) K :=
  X 0 ^ m * X 1 ^ n

/-- Definitional expansion of `binaryMonomial`. -/
theorem binaryMonomial_def (K : Type*) [CommSemiring K] (m n : ℕ) :
    binaryMonomial K m n = X 0 ^ m * X 1 ^ n := by rfl

/-- Representation of `binaryMonomial K m n` as `MvPolynomial.monomial`. -/
theorem binaryMonomial_eq_monomial (K : Type*) [CommSemiring K] (m n : ℕ) :
    binaryMonomial K m n = monomial (Finsupp.single 0 m + Finsupp.single 1 n) (1 : K) := by
  rw [binaryMonomial_def, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

/-- Homogeneity of `binaryMonomial K m n` in degree `m + n`. -/
@[simp]
theorem isHomogeneous_binaryMonomial (K : Type*) [CommSemiring K] (m n : ℕ) :
    (binaryMonomial K m n).IsHomogeneous (m + n) :=
  (isHomogeneous_X_pow (R := K) (0 : Fin 2) m).mul (isHomogeneous_X_pow (R := K) (1 : Fin 2) n)

/-- Evaluation of `binaryMonomial K m n` at `v : Fin 2 → K`. -/
@[simp, grind =]
theorem eval_binaryMonomial (K : Type*) [CommSemiring K] (m n : ℕ) (v : Fin 2 → K) :
    eval v (binaryMonomial K m n) = v 0 ^ m * v 1 ^ n := by
  rw [binaryMonomial_def]
  simp

/-- `binaryMonomial K 0 0 = 1`. -/
@[simp, grind =]
theorem binaryMonomial_zero_zero (K : Type*) [CommSemiring K] :
    binaryMonomial K 0 0 = 1 := by
  rw [binaryMonomial_def]
  simp

/-- Multiplying two binary monomials adds their exponents. -/
theorem binaryMonomial_mul_binaryMonomial (K : Type*) [CommSemiring K] (m₁ n₁ m₂ n₂ : ℕ) :
    binaryMonomial K m₁ n₁ * binaryMonomial K m₂ n₂ = binaryMonomial K (m₁ + m₂) (n₁ + n₂) := by
  simp only [binaryMonomial_def, pow_add]
  ring

/-- `binaryMonomial K m n` is nonzero over any nontrivial commutative semiring. -/
theorem binaryMonomial_ne_zero (K : Type*) [CommSemiring K] [Nontrivial K] (m n : ℕ) :
    binaryMonomial K m n ≠ 0 := by
  rw [binaryMonomial_eq_monomial]
  exact monomial_eq_zero.not.mpr one_ne_zero

/-- The binary binomial form `C a * X 0 ^ r * X 1 ^ (s + α) + C b * X 0 ^ (r + α) * X 1 ^ s`. -/
noncomputable def binaryBinomial (K : Type*) [CommSemiring K] (a b : K) (r s α : ℕ) :
    MvPolynomial (Fin 2) K :=
  C a * binaryMonomial K r (s + α) + C b * binaryMonomial K (r + α) s

/-- Definitional expansion of `binaryBinomial`. -/
theorem binaryBinomial_def (K : Type*) [CommSemiring K] (a b : K) (r s α : ℕ) :
    binaryBinomial K a b r s α =
      C a * binaryMonomial K r (s + α) + C b * binaryMonomial K (r + α) s := by rfl

/-- Homogeneity of `binaryBinomial K a b r s α` in degree `r + s + α`. -/
theorem isHomogeneous_binaryBinomial (K : Type*) [CommSemiring K] (a b : K) (r s α : ℕ) :
    (binaryBinomial K a b r s α).IsHomogeneous (r + s + α) := by
  rw [binaryBinomial_def]
  refine IsHomogeneous.add ?_ ?_
  · convert (isHomogeneous_C (σ := Fin 2) a).mul (isHomogeneous_binaryMonomial K r (s + α)) using 1
    omega
  · convert (isHomogeneous_C (σ := Fin 2) b).mul (isHomogeneous_binaryMonomial K (r + α) s) using 1
    omega

/-- Factored form `binaryMonomial K r s * (C a * X 1 ^ α + C b * X 0 ^ α)` of a binary binomial. -/
theorem binaryBinomial_eq_mul (K : Type*) [CommSemiring K] (a b : K) (r s α : ℕ) :
    binaryBinomial K a b r s α =
      binaryMonomial K r s * (C a * X 1 ^ α + C b * X 0 ^ α) := by
  simp only [binaryBinomial_def, binaryMonomial_def, pow_add]
  ring

/-- `F` is a scalar multiple of the `d`-th power of a binary linear form. -/
def isPowerOfLinearForm {K : Type*} [Field K] (F : MvPolynomial (Fin 2) K) (d : ℕ) : Prop :=
  ∃ (c : K) (v : Fin 2 → K), F = C c * linearForm v ^ d

/-- Definitional expansion of `isPowerOfLinearForm`. -/
theorem isPowerOfLinearForm_def {K : Type*} [Field K] (F : MvPolynomial (Fin 2) K) (d : ℕ) :
    isPowerOfLinearForm F d = ∃ (c : K) (v : Fin 2 → K), F = C c * linearForm v ^ d := by rfl

/-- Unfolding equivalence for `isPowerOfLinearForm`. -/
theorem isPowerOfLinearForm_iff {K : Type*} [Field K] {F : MvPolynomial (Fin 2) K} {d : ℕ} :
    isPowerOfLinearForm F d ↔ ∃ (c : K) (v : Fin 2 → K), F = C c * linearForm v ^ d := by rfl

/-- Every scalar multiple of a `d`-th power of a linear form is homogeneous of degree `d`. -/
theorem isPowerOfLinearForm.isHomogeneous {K : Type*} [Field K]
    {F : MvPolynomial (Fin 2) K} {d : ℕ} (h : isPowerOfLinearForm F d) :
    F.IsHomogeneous d := by
  obtain ⟨c, v, rfl⟩ := h
  convert (isHomogeneous_C (σ := Fin 2) c).mul ((isHomogeneous_linearForm v).pow d) using 1
  ring

/-- `F` splits completely into `d` nonzero linear factors over `K`. -/
def splitsIntoLinearFactors {K : Type*} [Field K] (F : MvPolynomial (Fin 2) K) (d : ℕ) : Prop :=
  ∃ (c : K) (v : Fin d → (Fin 2 → K)),
    c ≠ 0 ∧ (∀ i, v i ≠ 0) ∧ F = C c * ∏ i : Fin d, linearForm (v i)

/-- Definitional expansion of `splitsIntoLinearFactors`. -/
theorem splitsIntoLinearFactors_def {K : Type*} [Field K]
    (F : MvPolynomial (Fin 2) K) (d : ℕ) :
    splitsIntoLinearFactors F d =
      ∃ (c : K) (v : Fin d → (Fin 2 → K)),
        c ≠ 0 ∧ (∀ i, v i ≠ 0) ∧ F = C c * ∏ i : Fin d, linearForm (v i) := by rfl

/-- Unfolding equivalence for `splitsIntoLinearFactors`. -/
theorem splitsIntoLinearFactors_iff {K : Type*} [Field K]
    {F : MvPolynomial (Fin 2) K} {d : ℕ} :
    splitsIntoLinearFactors F d ↔
      ∃ (c : K) (v : Fin d → (Fin 2 → K)),
        c ≠ 0 ∧ (∀ i, v i ≠ 0) ∧ F = C c * ∏ i : Fin d, linearForm (v i) := by rfl

/-- A degree-`d` binary form that splits into linear factors is homogeneous of degree `d`. -/
theorem splitsIntoLinearFactors.isHomogeneous {K : Type*} [Field K]
    {F : MvPolynomial (Fin 2) K} {d : ℕ} (h : splitsIntoLinearFactors F d) :
    F.IsHomogeneous d := by
  obtain ⟨c, v, _, _, rfl⟩ := h
  have hprod : (∏ i : Fin d, linearForm (v i)).IsHomogeneous (∑ _i : Fin d, 1) :=
    IsHomogeneous.prod Finset.univ (fun i ↦ linearForm (v i)) (fun _ ↦ 1)
      (fun i _ ↦ isHomogeneous_linearForm (v i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hprod
  convert (isHomogeneous_C (σ := Fin 2) c).mul hprod using 1
  ring

end BinaryForms

/-! ### 2. Falling Factorials and Differential Action on Binary Monomials -/

section FallingFactorial

/-- The falling factorial `m * (m - 1) * ... * (m - n + 1)` (`0` when `m < n`). -/
def fallingFact (m n : ℕ) : ℕ := m.descFactorial n

/-- Definitional expansion of `fallingFact`. -/
theorem fallingFact_def (m n : ℕ) : fallingFact m n = m.descFactorial n := by rfl

/-- `fallingFact m n = 0` whenever `m < n`. -/
@[simp, grind =]
theorem fallingFact_of_lt {m n : ℕ} (h : m < n) : fallingFact m n = 0 :=
  Nat.descFactorial_of_lt h

/-- `fallingFact m m = m!`. -/
@[simp, grind =]
theorem fallingFact_self (m : ℕ) : fallingFact m m = m.factorial :=
  Nat.descFactorial_self m

/-- `fallingFact m 0 = 1`. -/
@[simp, grind =]
theorem fallingFact_zero (m : ℕ) : fallingFact m 0 = 1 :=
  Nat.descFactorial_zero m

/-- Differential action of `binaryMonomial K i k` on `binaryMonomial K m n`, multiplying by
`fallingFact m i * fallingFact n k` and subtracting `(i, k)` from the exponents. -/
theorem diffOp_binaryMonomial (K : Type*) [CommSemiring K] (i k m n : ℕ) :
    diffOp (binaryMonomial K i k) (binaryMonomial K m n) =
      C ((fallingFact m i * fallingFact n k : ℕ) : K) * binaryMonomial K (m - i) (n - k) := by
  let α : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 k
  let β : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 n
  have hα0 : α 0 = i := by simp [α]
  have hα1 : α 1 = k := by simp [α]
  have hβ0 : β 0 = m := by simp [β]
  have hβ1 : β 1 = n := by simp [β]
  have hmf : multiFactorial α = i.factorial * k.factorial := by
    rw [multiFactorial_def, Finsupp.prod_fintype _ _ (fun _ ↦ Nat.factorial_zero),
      Fin.prod_univ_two, hα0, hα1]
  have hprod : (α.prod fun j r ↦ (β j).choose r) = m.choose i * n.choose k := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ Nat.choose_zero_right _),
      Fin.prod_univ_two, hα0, hα1, hβ0, hβ1]
  have hsub : β - α = Finsupp.single 0 (m - i) + Finsupp.single 1 (n - k) := by
    ext j; fin_cases j <;> simp [α, β]
  have hfact : i.factorial * k.factorial * (m.choose i * n.choose k) =
      fallingFact m i * fallingFact n k := by
    rw [fallingFact_def, fallingFact_def, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose]
    ring
  rw [binaryMonomial_eq_monomial K i k, binaryMonomial_eq_monomial K m n,
    binaryMonomial_eq_monomial K (m - i) (n - k), diffOp_monomial, one_smul,
    LinearMap.smul_apply, hasseDeriv_monomial, mul_one, ← Nat.cast_smul_eq_nsmul K,
    smul_monomial, hmf, hprod, hsub, smul_eq_mul, ← Nat.cast_mul, hfact, C_mul_monomial, mul_one]

end FallingFactorial

/-! ### 3. Apolar Ideal, Hilbert Function, and Duality -/

section ApolarIdealAndHF

/-- The apolar ideal `F^⊥ = { g | diffOp g F = 0 }` of a binary polynomial `F`. -/
noncomputable def apolarIdeal {K : Type*} [CommRing K] (F : MvPolynomial (Fin 2) K) :
    Ideal (MvPolynomial (Fin 2) K) :=
  MvPolynomial.apolarAnnihilator F

/-- Definitional equality between `apolarIdeal` and `MvPolynomial.apolarAnnihilator`. -/
theorem apolarIdeal_def {K : Type*} [CommRing K] (F : MvPolynomial (Fin 2) K) :
    apolarIdeal F = MvPolynomial.apolarAnnihilator F := by rfl

/-- Membership characterization for `apolarIdeal F`. -/
@[simp, grind =]
theorem mem_apolarIdeal_iff {K : Type*} [CommRing K] {F g : MvPolynomial (Fin 2) K} :
    g ∈ apolarIdeal F ↔ diffOp g F = 0 := by rfl

/-- The degree-`m` homogeneous piece of `apolarIdeal F`, viewed as a `K`-submodule of
`homogeneousSubmodule (Fin 2) K m`. -/
noncomputable def apolarIdealPiece {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin 2) K) (m : ℕ) :
    Submodule K (homogeneousSubmodule (Fin 2) K m) :=
  ((apolarIdeal F).restrictScalars K).comap (homogeneousSubmodule (Fin 2) K m).subtype

/-- Definitional expansion of `apolarIdealPiece`. -/
theorem apolarIdealPiece_def {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin 2) K) (m : ℕ) :
    apolarIdealPiece F m =
      ((apolarIdeal F).restrictScalars K).comap (homogeneousSubmodule (Fin 2) K m).subtype := by
  rfl

/-- Membership characterization for `apolarIdealPiece F m`. -/
@[simp, grind =]
theorem mem_apolarIdealPiece_iff {K : Type*} [CommRing K] {F : MvPolynomial (Fin 2) K} {m : ℕ}
    {g : homogeneousSubmodule (Fin 2) K m} :
    g ∈ apolarIdealPiece F m ↔ diffOp g.1 F = 0 := by rfl

/-- The differential span `⟨F⟩ = { diffOp g F | g }` generated by `F`. -/
noncomputable def apolarSpan {K : Type*} [CommSemiring K] (F : MvPolynomial (Fin 2) K) :
    Submodule K (MvPolynomial (Fin 2) K) :=
  LinearMap.range (LinearMap.flip diffOp.toLinearMap F)

/-- Membership characterization for `apolarSpan F`. -/
@[simp, grind =]
theorem mem_apolarSpan_iff {K : Type*} [CommSemiring K] {F H : MvPolynomial (Fin 2) K} :
    H ∈ apolarSpan F ↔ ∃ g : MvPolynomial (Fin 2) K, diffOp g F = H := by rfl

/-- The degree-`m` homogeneous piece of `apolarSpan F`, viewed as a `K`-submodule of
`homogeneousSubmodule (Fin 2) K m`. -/
noncomputable def apolarSpanPiece {K : Type*} [CommSemiring K]
    (F : MvPolynomial (Fin 2) K) (m : ℕ) :
    Submodule K (homogeneousSubmodule (Fin 2) K m) :=
  (apolarSpan F).comap (homogeneousSubmodule (Fin 2) K m).subtype

/-- Definitional expansion of `apolarSpanPiece`. -/
theorem apolarSpanPiece_def {K : Type*} [CommSemiring K]
    (F : MvPolynomial (Fin 2) K) (m : ℕ) :
    apolarSpanPiece F m = (apolarSpan F).comap (homogeneousSubmodule (Fin 2) K m).subtype := by
  rfl

/-- Membership characterization for `apolarSpanPiece F m`. -/
@[simp, grind =]
theorem mem_apolarSpanPiece_iff {K : Type*} [CommSemiring K] {F : MvPolynomial (Fin 2) K}
    {m : ℕ} {H : homogeneousSubmodule (Fin 2) K m} :
    H ∈ apolarSpanPiece F m ↔ ∃ g : MvPolynomial (Fin 2) K, diffOp g F = H.1 := by rfl

/-- The Hilbert function `HF_{T/I}(m) = dim_K T_m - dim_K I_m` of an ideal `I` in
`MvPolynomial (Fin 2) K`. -/
noncomputable def hilbertFunction {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin 2) K)) (m : ℕ) : ℕ :=
  Module.finrank K (homogeneousSubmodule (Fin 2) K m) -
    Module.finrank K ((I.restrictScalars K).comap (homogeneousSubmodule (Fin 2) K m).subtype)

/-- Definitional expansion of `hilbertFunction`. -/
theorem hilbertFunction_def {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin 2) K)) (m : ℕ) :
    hilbertFunction I m =
      Module.finrank K (homogeneousSubmodule (Fin 2) K m) -
        Module.finrank K
          ((I.restrictScalars K).comap (homogeneousSubmodule (Fin 2) K m).subtype) := by rfl

/-- The `i`-th canonical binary monomial `X 0 ^ i * X 1 ^ (m - i)` as an element of
`homogeneousSubmodule (Fin 2) K m`. -/
noncomputable def binaryMonomialHomog (K : Type*) [CommSemiring K] (m : ℕ)
    (i : Fin (m + 1)) : homogeneousSubmodule (Fin 2) K m :=
  ⟨binaryMonomial K i.1 (m - i.1), (mem_homogeneousSubmodule m _).mpr <| by
    convert isHomogeneous_binaryMonomial K i.1 (m - i.1) using 1
    exact (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp i.2)).symm⟩

/-- Linear independence of the canonical binary monomials of degree `m`. -/
theorem linearIndependent_binaryMonomialHomog (K : Type*) [CommRing K]
    (m : ℕ) : LinearIndependent K (binaryMonomialHomog K m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hval := congrArg (fun p : homogeneousSubmodule (Fin 2) K m ↦
    p.1.coeff (Finsupp.single 0 j.1 + Finsupp.single 1 (m - j.1))) hc
  simp only [Submodule.coe_sum, SetLike.val_smul, coeff_sum, MvPolynomial.coeff_smul,
    smul_eq_mul, ZeroMemClass.coe_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hval
  rw [Finset.sum_eq_single j] at hval
  · simpa [binaryMonomialHomog, binaryMonomial_eq_monomial, coeff_monomial] using hval
  · intro i _ hij
    simp only [binaryMonomialHomog, binaryMonomial_eq_monomial, coeff_monomial]
    rw [ite_eq_right, mul_zero]
    intro heq
    have h0 : i.1 = j.1 := by
      have h0' := Finsupp.ext_iff.mp heq 0
      simpa only [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), add_zero] using h0'
    exact hij (Fin.ext h0)
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- The canonical binary monomials of degree `m` span `homogeneousSubmodule (Fin 2) K m`. -/
theorem span_binaryMonomialHomog_eq_top (K : Type*) [CommRing K] (m : ℕ) :
    Submodule.span K (Set.range (binaryMonomialHomog K m)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨p, hp⟩ _
  have hp_hom : p.IsHomogeneous m := (mem_homogeneousSubmodule m p).mp hp
  have hp_sum : (⟨p, hp⟩ : homogeneousSubmodule (Fin 2) K m) =
      ∑ α ∈ p.support.attach, p.coeff α.1 •
        binaryMonomialHomog K m ⟨α.1 0, Nat.lt_succ_of_le (by
          have hdeg : α.1.degree = m := by
            rw [Finsupp.degree_eq_weight_one]; exact hp_hom (mem_support_iff.mp α.2)
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg; omega)⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change p = _
    conv_lhs => rw [p.as_sum, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hdeg : α.1.degree = m := by
      rw [Finsupp.degree_eq_weight_one]; exact hp_hom (mem_support_iff.mp α.2)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
    have hα_eq : Finsupp.single 0 (α.1 0) + Finsupp.single 1 (m - α.1 0) = α.1 := by
      ext j; fin_cases j <;> simp; omega
    simp only [SetLike.val_smul, binaryMonomialHomog, binaryMonomial_eq_monomial, smul_eq_C_mul,
      C_mul_monomial, mul_one]
    rw [hα_eq]
  rw [hp_sum]
  exact Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Canonical monomial basis `{ X 0 ^ i * X 1 ^ (m - i) | i : Fin (m + 1) }` of degree-`m` binary
forms. -/
noncomputable def binaryMonomialBasis (K : Type*) [Field K] (m : ℕ) :
    Module.Basis (Fin (m + 1)) K (homogeneousSubmodule (Fin 2) K m) :=
  Module.Basis.mk (linearIndependent_binaryMonomialHomog K m)
    (le_of_eq (span_binaryMonomialHomog_eq_top K m).symm)

/-- The space of binary forms of degree `m` has `K`-dimension `m + 1`. -/
theorem finrank_homogeneousSubmodule_fin2 (K : Type*) [Field K] (m : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin 2) K m) = m + 1 := by
  rw [Module.finrank_eq_card_basis (binaryMonomialBasis K m), Fintype.card_fin]

private lemma hilbertFunction_apolarIdeal_le_dual {K : Type*} [Field K] [CharZero K]
    {F : MvPolynomial (Fin 2) K} {d m : ℕ} (hF : F.IsHomogeneous d) (hmd : m ≤ d) :
    hilbertFunction (apolarIdeal F) m ≤ hilbertFunction (apolarIdeal F) (d - m) := by
  have : Module.Finite K (homogeneousSubmodule (Fin 2) K m) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 2) K m)
  have : Module.Finite K (homogeneousSubmodule (Fin 2) K (d - m)) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 2) K (d - m))
  let Φ : homogeneousSubmodule (Fin 2) K m →ₗ[K]
      Module.Dual K (homogeneousSubmodule (Fin 2) K (d - m)) :=
    { toFun := fun g ↦
        { toFun := fun h ↦ fischerBilin (Fin 2) K (g.1 * h.1) F
          map_add' := fun h₁ h₂ ↦ by simp [mul_add]
          map_smul' := fun c h ↦ by simp [Algebra.mul_smul_comm] }
      map_add' := fun g₁ g₂ ↦ by ext h; simp [add_mul]
      map_smul' := fun c g ↦ by ext h; simp [Algebra.smul_mul_assoc] }
  have hker : LinearMap.ker Φ = apolarIdealPiece F m := by
    ext g
    rw [LinearMap.mem_ker, mem_apolarIdealPiece_iff]
    constructor
    · intro hg
      have hg_hom : g.1.IsHomogeneous m := (mem_homogeneousSubmodule m g.1).mp g.2
      have hdiff_hom : (diffOp g.1 F).IsHomogeneous (d - m) :=
        isHomogeneous_diffOp hg_hom hF hmd
      refine eq_zero_of_forall_fischerBilin_eq_zero hdiff_hom fun q hq ↦ ?_
      have h0 : fischerBilin (Fin 2) K (g.1 * q) F = 0 := LinearMap.congr_fun hg ⟨q, hq⟩
      have hprod_hom : (g.1 * q).IsHomogeneous d := by
        convert IsHomogeneous.mul hg_hom hq using 1; omega
      have hC := diffOp_eq_C_fischerBilin hprod_hom hF
      rw [h0, map_zero, mul_comm g.1 q, diffOp_mul, mul_apply_eq_comp,
        diffOp_eq_C_fischerBilin hq hdiff_hom, C_eq_zero] at hC
      exact hC
    · intro hg
      ext h
      have hg_hom : g.1.IsHomogeneous m := (mem_homogeneousSubmodule m g.1).mp g.2
      have hh_hom : h.1.IsHomogeneous (d - m) := (mem_homogeneousSubmodule (d - m) h.1).mp h.2
      have hprod_hom : (g.1 * h.1).IsHomogeneous d := by
        convert IsHomogeneous.mul hg_hom hh_hom using 1; omega
      have hC := diffOp_eq_C_fischerBilin hprod_hom hF
      rw [mul_comm g.1 h.1, diffOp_mul, mul_apply_eq_comp, hg, map_zero,
        mul_comm h.1 g.1] at hC
      exact C_eq_zero.mp hC.symm
  have hrange : LinearMap.range Φ ≤ (apolarIdealPiece F (d - m)).dualAnnihilator := by
    rintro _ ⟨g, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro h hh
    have hg_hom : g.1.IsHomogeneous m := (mem_homogeneousSubmodule m g.1).mp g.2
    have hh_hom : h.1.IsHomogeneous (d - m) := (mem_homogeneousSubmodule (d - m) h.1).mp h.2
    have hprod_hom : (g.1 * h.1).IsHomogeneous d := by
      convert IsHomogeneous.mul hg_hom hh_hom using 1; omega
    have hC := diffOp_eq_C_fischerBilin hprod_hom hF
    rw [diffOp_mul, mul_apply_eq_comp, mem_apolarIdealPiece_iff.mp hh, map_zero] at hC
    exact C_eq_zero.mp hC.symm
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hker] at hrk
  have hdual := Subspace.finrank_add_finrank_dualAnnihilator_eq (apolarIdealPiece F (d - m))
  have hle := Submodule.finrank_mono hrange
  change Module.finrank K (homogeneousSubmodule (Fin 2) K m) -
      Module.finrank K (apolarIdealPiece F m) ≤
    Module.finrank K (homogeneousSubmodule (Fin 2) K (d - m)) -
      Module.finrank K (apolarIdealPiece F (d - m))
  omega

/-- **Hilbert function duality (`\label{Eqn:HFViaDual}`)**: for a homogeneous binary form `F` of
degree `d` in characteristic zero, `HF_{T/F^⊥}(m) = dim_K ⟨F⟩_m` for every `m : ℕ`. -/
theorem hilbertFunction_apolarIdeal_eq_finrank_apolarSpanPiece {K : Type*} [Field K] [CharZero K]
    {F : MvPolynomial (Fin 2) K} {d : ℕ} (hF : F.IsHomogeneous d) (m : ℕ) :
    hilbertFunction (apolarIdeal F) m = Module.finrank K (apolarSpanPiece F m) := by
  by_cases hmd : m ≤ d
  · have : Module.Finite K (homogeneousSubmodule (Fin 2) K (d - m)) :=
      Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 2) K (d - m))
    let Ψ : homogeneousSubmodule (Fin 2) K (d - m) →ₗ[K]
        homogeneousSubmodule (Fin 2) K m :=
      { toFun := fun g ↦ ⟨diffOp g.1 F, (mem_homogeneousSubmodule m _).mpr <| by
          convert isHomogeneous_diffOp ((mem_homogeneousSubmodule (d - m) g.1).mp g.2)
            hF (Nat.sub_le d m) using 1
          omega⟩
        map_add' := fun g₁ g₂ ↦ Subtype.ext (by simp)
        map_smul' := fun c g ↦ Subtype.ext (by simp) }
    have hker : LinearMap.ker Ψ = apolarIdealPiece F (d - m) := by
      ext g; simp [Ψ, LinearMap.mem_ker, Subtype.ext_iff]
    have hrange : LinearMap.range Ψ = apolarSpanPiece F m := by
      ext H
      simp only [LinearMap.mem_range, mem_apolarSpanPiece_iff, Ψ, LinearMap.coe_mk,
        AddHom.coe_mk, Subtype.ext_iff]
      refine ⟨fun ⟨g, hg⟩ ↦ ⟨g.1, hg⟩, fun ⟨p, hp⟩ ↦ ?_⟩
      refine ⟨⟨homogeneousComponent (d - m) p,
        (mem_homogeneousSubmodule (d - m) _).mpr (homogeneousComponent_isHomogeneous _ _)⟩, ?_⟩
      have hH_hom : H.1.IsHomogeneous m := (mem_homogeneousSubmodule m H.1).mp H.2
      have hcomp : homogeneousComponent m (diffOp p F) = H.1 := by
        rw [hp, homogeneousComponent_eq_self hH_hom]
      rw [← hcomp]
      conv_rhs => rw [← sum_homogeneousComponent p]
      rw [map_sum, LinearMap.sum_apply, map_sum, Finset.sum_eq_single (d - m)]
      · have hhom := isHomogeneous_diffOp (homogeneousComponent_isHomogeneous (d - m) p) hF
          (Nat.sub_le d m)
        have hdeg : d - (d - m) = m := by omega
        rw [hdeg] at hhom
        rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule m _).mpr hhom), ite_eq_left rfl]
      · intro k _ hkne
        by_cases hkd : k ≤ d
        · have hhom := isHomogeneous_diffOp (homogeneousComponent_isHomogeneous k p) hF hkd
          rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule (d - k) _).mpr hhom)]
          exact ite_eq_right (by omega)
        · rw [diffOp_eq_zero_of_lt (homogeneousComponent_isHomogeneous k p) hF (by omega),
            map_zero]
      · intro hnot
        rw [homogeneousComponent_eq_zero (d - m) p (by rw [Finset.mem_range] at hnot; omega),
          map_zero, LinearMap.zero_apply, map_zero]
    have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [hrange, hker] at hrk
    have hsymm : hilbertFunction (apolarIdeal F) m = hilbertFunction (apolarIdeal F) (d - m) := by
      refine le_antisymm (hilbertFunction_apolarIdeal_le_dual hF hmd) ?_
      have h := hilbertFunction_apolarIdeal_le_dual hF (Nat.sub_le d m)
      have hsub : d - (d - m) = m := by omega
      rwa [hsub] at h
    rw [hsymm]
    change Module.finrank K (homogeneousSubmodule (Fin 2) K (d - m)) -
        Module.finrank K (apolarIdealPiece F (d - m)) =
      Module.finrank K (apolarSpanPiece F m)
    omega
  · have hideal : ((apolarIdeal F).restrictScalars K).comap
        (homogeneousSubmodule (Fin 2) K m).subtype = ⊤ := by
      rw [eq_top_iff]
      intro g _
      exact diffOp_eq_zero_of_lt ((mem_homogeneousSubmodule m g.1).mp g.2) hF (by omega)
    have hspan : apolarSpanPiece F m = ⊥ := by
      rw [eq_bot_iff]
      rintro H hH
      obtain ⟨p, hp⟩ := mem_apolarSpanPiece_iff.mp hH
      apply Subtype.ext
      have hH_hom : H.1.IsHomogeneous m := (mem_homogeneousSubmodule m H.1).mp H.2
      rw [← homogeneousComponent_eq_self hH_hom, ← hp]
      conv_lhs => rw [← sum_homogeneousComponent p]
      rw [map_sum, LinearMap.sum_apply, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkd : k ≤ d
      · have hhom := isHomogeneous_diffOp (homogeneousComponent_isHomogeneous k p) hF hkd
        rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule (d - k) _).mpr hhom)]
        exact ite_eq_right (by omega)
      · rw [diffOp_eq_zero_of_lt (homogeneousComponent_isHomogeneous k p) hF (by omega), map_zero]
    rw [hilbertFunction, hideal, finrank_top, Nat.sub_self, hspan, finrank_bot]

/-- If every binary monomial of degree `m` lies in `apolarSpan F`, then the degree-`m` piece
of `apolarIdeal F` is `⊥`. -/
theorem apolarIdealPiece_eq_bot_of_forall_monomial_mem {K : Type*} [Field K] [CharZero K]
    {F : MvPolynomial (Fin 2) K} {d m : ℕ} (hF : F.IsHomogeneous d)
    (h : ∀ i ≤ m, binaryMonomial K i (m - i) ∈ apolarSpan F) :
    apolarIdealPiece F m = ⊥ := by
  have : Module.Finite K (homogeneousSubmodule (Fin 2) K m) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin 2) K m)
  have hspan_top : apolarSpanPiece F m = ⊤ := by
    rw [eq_top_iff, ← span_binaryMonomialHomog_eq_top K m, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h i.1 (Nat.lt_succ_iff.mp i.2)
  have hfin : Module.finrank K (apolarSpanPiece F m) = m + 1 := by
    rw [hspan_top, finrank_top, finrank_homogeneousSubmodule_fin2]
  have hhf := hilbertFunction_apolarIdeal_eq_finrank_apolarSpanPiece hF m
  rw [hfin] at hhf
  change Module.finrank K (homogeneousSubmodule (Fin 2) K m) -
      Module.finrank K (apolarIdealPiece F m) = m + 1 at hhf
  rw [finrank_homogeneousSubmodule_fin2] at hhf
  have hle : Module.finrank K (apolarIdealPiece F m) ≤ m + 1 := by
    rw [← finrank_homogeneousSubmodule_fin2 K m]
    exact Submodule.finrank_le _
  exact Submodule.finrank_eq_zero.mp (by omega)

/-- Consequently, when `apolarSpan F` contains all degree-`m` monomials, every nonzero
homogeneous element of `apolarIdeal F` has degree at least `m + 1`. -/
theorem succ_le_of_mem_apolarIdeal_of_forall_monomial_mem {K : Type*} [Field K] [CharZero K]
    {F g : MvPolynomial (Fin 2) K} {d m k : ℕ} (hF : F.IsHomogeneous d)
    (h : ∀ i ≤ m, binaryMonomial K i (m - i) ∈ apolarSpan F)
    (hg : g ∈ apolarIdeal F) (hgk : g.IsHomogeneous k) (hg_ne : g ≠ 0) :
    m + 1 ≤ k := by
  by_contra hlt
  have hkm : k ≤ m := by omega
  have hmul_in : X 0 ^ (m - k) * g ∈ apolarIdeal F := (apolarIdeal F).mul_mem_left _ hg
  have hmul_hom : (X 0 ^ (m - k) * g).IsHomogeneous m := by
    convert (isHomogeneous_X_pow (R := K) (0 : Fin 2) (m - k)).mul hgk using 1
    omega
  have hmem : (⟨X 0 ^ (m - k) * g, (mem_homogeneousSubmodule m _).mpr hmul_hom⟩ :
      homogeneousSubmodule (Fin 2) K m) ∈ apolarIdealPiece F m := hmul_in
  rw [apolarIdealPiece_eq_bot_of_forall_monomial_mem hF h, Submodule.mem_bot,
    Subtype.ext_iff] at hmem
  exact mul_ne_zero (pow_ne_zero (m - k) (X_ne_zero (0 : Fin 2) (R := K))) hg_ne hmem

end ApolarIdealAndHF

/-! ### 4. Linear Coordinate Changes (`\mathrm{GL}_2(K)`) -/

section CoordChange

/-- Linear change of variables `X i ↦ C (M i 0) * X 0 + C (M i 1) * X 1` induced by a `2 × 2`
matrix `M`. -/
noncomputable def coordChange {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval (fun i ↦ C (M i 0) * X 0 + C (M i 1) * X 1)

/-- `coordChange M` evaluates on `X i` as `C (M i 0) * X 0 + C (M i 1) * X 1`. -/
@[simp, grind =]
theorem coordChange_X {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    coordChange M (X i) = C (M i 0) * X 0 + C (M i 1) * X 1 :=
  aeval_X _ i

/-- `coordChange M` fixes constants `C a`. -/
theorem coordChange_C {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) (a : K) :
    coordChange M (C a) = C a :=
  aeval_C _ a

/-- `coordChange M` preserves degree-`d` homogeneity. -/
theorem coordChange_isHomogeneous {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K)
    {F : MvPolynomial (Fin 2) K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (coordChange M F).IsHomogeneous d := by
  rw [F.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
  have hdeg : α.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hF (mem_support_iff.mp hα)
  rw [monomial_eq, map_mul, map_finsuppProd, coordChange_C]
  have hprod : (α.prod fun i e ↦ coordChange M (X i) ^ e).IsHomogeneous (α.sum fun _ e ↦ 1 * e) :=
    IsHomogeneous.prod α.support (fun i ↦ coordChange M (X i) ^ α i) (fun i ↦ 1 * α i) fun i _ ↦ by
      rw [coordChange_X]
      exact ((isHomogeneous_C_mul_X (σ := Fin 2) (M i 0) 0).add
        (isHomogeneous_C_mul_X (σ := Fin 2) (M i 1) 1)).pow (α i)
  convert (isHomogeneous_C (σ := Fin 2) (F.coeff α)).mul hprod using 1
  · congr 1
    exact Finsupp.prod_congr fun i _ ↦ map_pow (coordChange M) (X i) (α i)
  · rw [Finsupp.degree_apply] at hdeg
    change d = 0 + ∑ x ∈ α.support, 1 * α x
    simp only [zero_add, one_mul]
    exact hdeg.symm

/-- Composition of coordinate changes corresponds to matrix multiplication (in contravariant
order: `coordChange M (coordChange N F) = coordChange (N * M) F`). -/
theorem coordChange_mul {K : Type*} [CommRing K] (M N : Matrix (Fin 2) (Fin 2) K)
    (F : MvPolynomial (Fin 2) K) :
    coordChange M (coordChange N F) = coordChange (N * M) F := by
  have hhom : (coordChange M).comp (coordChange N) = coordChange (N * M) := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply, coordChange_X, map_add, map_mul, coordChange_C,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring
  exact AlgHom.congr_fun hhom F

/-- The identity matrix induces the identity coordinate change. -/
@[simp, grind =]
theorem coordChange_one {K : Type*} [CommRing K] (F : MvPolynomial (Fin 2) K) :
    coordChange (1 : Matrix (Fin 2) (Fin 2) K) F = F := by
  have hhom :
      coordChange (1 : Matrix (Fin 2) (Fin 2) K) = AlgHom.id K (MvPolynomial (Fin 2) K) := by
    apply algHom_ext
    intro i
    fin_cases i <;> simp
  exact AlgHom.congr_fun hhom F

/-- `coordChange M` maps `linearForm v` to `linearForm (Matrix.vecMul v M)`. -/
theorem coordChange_linearForm {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K)
    (v : Fin 2 → K) :
    coordChange M (linearForm v) = linearForm (Matrix.vecMul v M) := by
  simp only [linearForm_def, Fin.sum_univ_two, map_add, map_mul, coordChange_C, coordChange_X,
    Matrix.vecMul, dotProduct]
  ring

private lemma hasWaringDecomp_coordChange {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K}
    (hM : M.det ≠ 0) {F : MvPolynomial (Fin 2) K} {d r : ℕ}
    (h : HasWaringDecomp F d r) :
    HasWaringDecomp (coordChange M F) d r := by
  obtain ⟨α, v, hv, rfl⟩ := h
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  refine ⟨α, fun i ↦ Matrix.vecMul (v i) M, fun i h0 ↦ hv i ?_, ?_⟩
  · have h1 := congrArg (fun w : Fin 2 → K ↦ Matrix.vecMul w M⁻¹) h0
    simp only [Matrix.zero_vecMul, Matrix.vecMul_vecMul, hMM, Matrix.vecMul_one] at h1
    exact h1
  · simp only [map_sum, map_mul, map_pow, coordChange_C, coordChange_linearForm]

private lemma waringRank_coordChange_of_det_ne_zero {K : Type*} [Field K]
    {M : Matrix (Fin 2) (Fin 2) K} (hM : M.det ≠ 0)
    (F : MvPolynomial (Fin 2) K) (d : ℕ) :
    MvPolynomial.waringRank (coordChange M F) d = MvPolynomial.waringRank F d := by
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMinv_det : M⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hset : { r : ℕ | HasWaringDecomp (coordChange M F) d r } =
      { r : ℕ | HasWaringDecomp F d r } := by
    ext r
    refine ⟨fun h ↦ ?_, hasWaringDecomp_coordChange hM⟩
    have h' := hasWaringDecomp_coordChange hMinv_det h
    rwa [coordChange_mul, hMM, coordChange_one] at h'
  simp only [waringRank_def, hset]

/-- Waring rank is invariant under invertible linear coordinate changes (`M.det ≠ 0`). -/
theorem waringRank_coordChange {K : Type*} [Field K] {M : Matrix (Fin 2) (Fin 2) K}
    (hM : M.det ≠ 0) (F : MvPolynomial (Fin 2) K) (d : ℕ) :
    MvPolynomial.waringRank (coordChange M F) d = MvPolynomial.waringRank F d :=
  waringRank_coordChange_of_det_ne_zero hM F d

/-- Waring rank is invariant under multiplication by a nonzero scalar `C c`. -/
theorem waringRank_smul {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    (F : MvPolynomial (Fin 2) K) (d : ℕ) :
    MvPolynomial.waringRank (C c * F) d = MvPolynomial.waringRank F d := by
  have hdecomp : ∀ (a : K) (G : MvPolynomial (Fin 2) K) (r : ℕ),
      HasWaringDecomp G d r → HasWaringDecomp (C a * G) d r := by
    rintro a G r ⟨α, v, hv, rfl⟩
    refine ⟨fun i ↦ a * α i, v, hv, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, mul_assoc]
  have hset : { r : ℕ | HasWaringDecomp (C c * F) d r } = { r : ℕ | HasWaringDecomp F d r } := by
    ext r
    refine ⟨fun h ↦ ?_, hdecomp c F r⟩
    have h' := hdecomp c⁻¹ (C c * F) r h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h'
  simp only [waringRank_def, hset]

/-- Waring rank is invariant under swapping the two variables `X 0` and `X 1`. -/
theorem waringRank_swap_vars {K : Type*} [Field K]
    (F : MvPolynomial (Fin 2) K) (d : ℕ) :
    MvPolynomial.waringRank (rename (Equiv.swap (0 : Fin 2) 1) F) d =
      MvPolynomial.waringRank F d := by
  let M : Matrix (Fin 2) (Fin 2) K := ![![0, 1], ![1, 0]]
  have hrename : rename (Equiv.swap (0 : Fin 2) 1) F = coordChange M F := by
    have hhom : rename (Equiv.swap (0 : Fin 2) 1) = coordChange M := by
      apply algHom_ext
      intro i
      simp only [rename_X, coordChange_X]
      fin_cases i <;> simp [M]
    exact AlgHom.congr_fun hhom F
  have hM : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [M]
  rw [hrename]
  exact waringRank_coordChange_of_det_ne_zero hM F d

/-- Waring rank is invariant under nonzero diagonal scaling `X 0 ↦ C u * X 0`,
`X 1 ↦ C v * X 1`. -/
theorem waringRank_scale_vars {K : Type*} [Field K] {u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (F : MvPolynomial (Fin 2) K) (d : ℕ) :
    MvPolynomial.waringRank
      (aeval (![C u * X 0, C v * X 1] : Fin 2 → MvPolynomial (Fin 2) K) F) d =
      MvPolynomial.waringRank F d := by
  let M : Matrix (Fin 2) (Fin 2) K := ![![u, 0], ![0, v]]
  have haeval : aeval (![C u * X 0, C v * X 1] : Fin 2 → MvPolynomial (Fin 2) K) F =
      coordChange M F := by
    have hhom : aeval (![C u * X 0, C v * X 1] : Fin 2 → MvPolynomial (Fin 2) K) =
        coordChange M := by
      apply algHom_ext
      intro i
      simp only [aeval_X, coordChange_X]
      fin_cases i <;> simp [M]
    exact AlgHom.congr_fun hhom F
  have hM : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [M, hu, hv]
  rw [haeval]
  exact waringRank_coordChange_of_det_ne_zero hM F d

end CoordChange

/-! ### 5. Square-Freeness Criteria for Binary Forms -/

section Squarefree

private lemma apply_zero_eq_zero_of_mul_eq_X_one_pow {K : Type*} [Field K]
    {d q : MvPolynomial (Fin 2) K} {b : ℕ} (hd : d ≠ 0) (hq : q ≠ 0)
    (heq : X 1 ^ b = d * q) {α : Fin 2 →₀ ℕ} (hα : α ∈ d.support) : α 0 = 0 := by
  let e := finSuccEquiv K 1
  have hd' : e d ≠ 0 := (map_ne_zero_iff e e.injective).mpr hd
  have hq' : e q ≠ 0 := (map_ne_zero_iff e e.injective).mpr hq
  have hnat := congrArg Polynomial.natDegree (congrArg e heq)
  rw [map_mul, Polynomial.natDegree_mul hd' hq', map_pow, show (1 : Fin 2) = Fin.succ 0 from rfl,
    finSuccEquiv_X_succ, ← Polynomial.C_pow, Polynomial.natDegree_C] at hnat
  have hdeg0 : (e d).natDegree = 0 := by omega
  by_contra h0
  have hcoeff0 : (e d).coeff (α 0) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff := finSuccEquiv_coeff_coeff (α.tail) d (α 0)
  have hcons : Finsupp.cons (α 0) α.tail = α := by
    ext i; refine Fin.cases ?_ ?_ i <;> simp
  rw [hcons, hcoeff0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  exact mem_support_iff.mp hα hcoeff.symm

private lemma isRelPrime_X_pow_zero_one (K : Type*) [Field K] (a b : ℕ) :
    IsRelPrime (X 0 ^ a : MvPolynomial (Fin 2) K) (X 1 ^ b) := by
  intro d hd0 hd1
  obtain ⟨q0, hq0⟩ := hd0
  obtain ⟨q1, hq1⟩ := hd1
  have hXa_ne : (X 0 ^ a : MvPolynomial (Fin 2) K) ≠ 0 :=
    pow_ne_zero a (X_ne_zero (0 : Fin 2))
  have hXb_ne : (X 1 ^ b : MvPolynomial (Fin 2) K) ≠ 0 :=
    pow_ne_zero b (X_ne_zero (1 : Fin 2))
  have hd0_ne : d ≠ 0 := left_ne_zero_of_mul (hq0 ▸ hXa_ne)
  have hq0_ne : q0 ≠ 0 := right_ne_zero_of_mul (hq0 ▸ hXa_ne)
  have hq1_ne : q1 ≠ 0 := right_ne_zero_of_mul (hq1 ▸ hXb_ne)
  have hd_eq : d = C (d.coeff 0) := by
    ext α
    rw [coeff_C]
    by_cases hα : α = 0
    · subst hα; simp
    · rw [ite_eq_right (Ne.symm hα)]
      refine notMem_support_iff.mp fun hmem ↦ hα ?_
      ext i
      fin_cases i
      · exact apply_zero_eq_zero_of_mul_eq_X_one_pow hd0_ne hq1_ne hq1 hmem
      · let sw := rename (R := K) (Equiv.swap (0 : Fin 2) 1)
        have hsw_inj : Function.Injective sw :=
          rename_injective (f := ⇑(Equiv.swap (0 : Fin 2) 1)) (Equiv.injective _)
        have hsw_d : sw d ≠ 0 := (map_ne_zero_iff sw hsw_inj).mpr hd0_ne
        have hsw_q0 : sw q0 ≠ 0 := (map_ne_zero_iff sw hsw_inj).mpr hq0_ne
        have hsw_eq : X 1 ^ a = sw d * sw q0 := by
          have h := congrArg sw hq0
          simpa [sw, map_pow, map_mul] using h
        have hmem' : α.mapDomain (Equiv.swap (0 : Fin 2) 1) ∈ (sw d).support := by
          rw [mem_support_iff, coeff_rename_mapDomain _ (Equiv.injective _)]
          exact mem_support_iff.mp hmem
        have h0 := apply_zero_eq_zero_of_mul_eq_X_one_pow hsw_d hsw_q0 hsw_eq hmem'
        rwa [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, Equiv.swap_apply_left] at h0
  have hc0 : d.coeff 0 ≠ 0 := fun hc ↦ hd0_ne (by rw [hd_eq, hc, map_zero])
  rw [hd_eq]
  exact RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hc0)

/-- Over a field of characteristic zero, `X 0 ^ n + C c * X 1 ^ n` is square-free for all `n ≥ 1`
and `c ≠ 0`. -/
theorem squarefree_X_pow_add_C_mul_Y_pow {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) {c : K} (hc : c ≠ 0) :
    Squarefree (X 0 ^ n + C c * X 1 ^ n : MvPolynomial (Fin 2) K) := by
  intro d hd
  obtain ⟨q, hq⟩ := hd
  have h0 : d ∣ pderiv 0 (X 0 ^ n + C c * X 1 ^ n) := by
    rw [hq, pderiv_mul, pderiv_mul]
    exact ⟨2 * pderiv 0 d * q + d * pderiv 0 q, by ring⟩
  have h1 : d ∣ pderiv 1 (X 0 ^ n + C c * X 1 ^ n) := by
    rw [hq, pderiv_mul, pderiv_mul]
    exact ⟨2 * pderiv 1 d * q + d * pderiv 1 q, by ring⟩
  have hp0 : pderiv 0 (X 0 ^ n + C c * X 1 ^ n : MvPolynomial (Fin 2) K) =
      C (n : K) * X 0 ^ (n - 1) := by
    rw [map_add, pderiv_pow, pderiv_C_mul, pderiv_pow]
    simp
  have hp1 : pderiv 1 (X 0 ^ n + C c * X 1 ^ n : MvPolynomial (Fin 2) K) =
      C (c * n : K) * X 1 ^ (n - 1) := by
    rw [map_add, pderiv_pow, pderiv_C_mul, pderiv_pow, map_mul]
    simp only [pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), mul_zero, zero_add,
      pderiv_X_self, mul_one]
    rw [map_natCast]
    ring
  rw [hp0] at h0
  rw [hp1] at h1
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcn_ne : (c * n : K) ≠ 0 := mul_ne_zero hc hn_ne
  have hd0 : d ∣ X 0 ^ (n - 1) :=
    (RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hn_ne)).dvd_mul_left.mp h0
  have hd1 : d ∣ X 1 ^ (n - 1) :=
    (RingHom.isUnit_map C (isUnit_iff_ne_zero.mpr hcn_ne)).dvd_mul_left.mp h1
  exact isRelPrime_X_pow_zero_one K (n - 1) (n - 1) hd0 hd1

private lemma X_zero_dvd_of_aeval_zero {K : Type*} [Field K] (p : MvPolynomial (Fin 2) K)
    (hp : aeval (![0, X 1] : Fin 2 → MvPolynomial (Fin 2) K) p = 0) :
    (X 0 : MvPolynomial (Fin 2) K) ∣ p := by
  let π₀ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := aeval ![0, X 1]
  refine ⟨∑ α ∈ p.support, monomial (α - Finsupp.single 0 1) (p.coeff α), ?_⟩
  conv_lhs => rw [p.as_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα0 : α 0 ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f : MvPolynomial (Fin 2) K ↦ f.coeff α) hp
    rw [p.as_sum, map_sum, coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      Finset.sum_eq_single α] at hcoeff
    · have hα_eq : α = Finsupp.single 1 (α 1) := by
        ext i; fin_cases i <;> simp [h0]
      have hterm : π₀ (monomial α (p.coeff α)) = monomial α (p.coeff α) := by
        simp only [π₀, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h0, pow_zero, one_mul,
          algebraMap_eq]
        rw [C_mul_X_pow_eq_monomial, ← hα_eq]
      rw [hterm, coeff_monomial, ite_eq_left rfl] at hcoeff
      exact mem_support_iff.mp hα hcoeff
    · intro β _ hβα
      by_cases hβ0 : β 0 = 0
      · have hβ_eq : β = Finsupp.single 1 (β 1) := by
          ext i; fin_cases i <;> simp [hβ0]
        have hterm : π₀ (monomial β (p.coeff β)) = monomial β (p.coeff β) := by
          simp only [π₀, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hβ0, pow_zero, one_mul,
            algebraMap_eq]
          rw [C_mul_X_pow_eq_monomial, ← hβ_eq]
        rw [hterm, coeff_monomial, ite_eq_right hβα]
      · simp [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two, zero_pow hβ0]
    · intro hnot; exact False.elim (hnot hα)
  have hα_eq : Finsupp.single 0 1 + (α - Finsupp.single 0 1) = α := by
    ext i; fin_cases i <;> simp; omega
  rw [X, monomial_mul_monomial, one_mul, hα_eq]

/-- Over a field of characteristic zero, `X 0 * (X 0 ^ n + C c * X 1 ^ n)` is square-free for all
`n ≥ 1` and `c ≠ 0`. -/
theorem squarefree_X_mul_X_pow_add_C_mul_Y_pow {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) {c : K} (hc : c ≠ 0) :
    Squarefree (X 0 * (X 0 ^ n + C c * X 1 ^ n) : MvPolynomial (Fin 2) K) := by
  have hnot_dvd : ¬ ((X 0 : MvPolynomial (Fin 2) K) ∣ X 0 ^ n + C c * X 1 ^ n) := by
    intro hdvd
    obtain ⟨q, hq⟩ := hdvd
    have hev := congrArg (eval ![0, 1]) hq
    simp [zero_pow (by omega : n ≠ 0), hc] at hev
  intro d hd
  obtain ⟨q, hq⟩ := hd
  let π₀ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := aeval ![0, X 1]
  have h1 := congrArg π₀ hq
  simp only [map_mul, π₀, aeval_X, Matrix.cons_val_zero, zero_mul] at h1
  rcases mul_eq_zero.mp h1.symm with hdd | hq0
  · exfalso
    obtain ⟨r, rfl⟩ := X_zero_dvd_of_aeval_zero d (mul_self_eq_zero.mp hdd)
    have hmul : X 0 * (X 0 * r ^ 2 * q) = X 0 * (X 0 ^ n + C c * X 1 ^ n) := by
      calc
        X 0 * (X 0 * r ^ 2 * q) = X 0 * r * (X 0 * r) * q := by ring
        _ = X 0 * (X 0 ^ n + C c * X 1 ^ n) := hq.symm
    have hcancel := mul_left_cancel₀ (X_ne_zero (0 : Fin 2) (R := K)) hmul
    exact hnot_dvd ⟨r ^ 2 * q, by rw [← mul_assoc]; exact hcancel.symm⟩
  · obtain ⟨q', rfl⟩ := X_zero_dvd_of_aeval_zero q hq0
    have hmul : X 0 * (d * d * q') = X 0 * (X 0 ^ n + C c * X 1 ^ n) := by
      calc
        X 0 * (d * d * q') = d * d * (X 0 * q') := by ring
        _ = X 0 * (X 0 ^ n + C c * X 1 ^ n) := hq.symm
    have hcancel := mul_left_cancel₀ (X_ne_zero (0 : Fin 2) (R := K)) hmul
    exact squarefree_X_pow_add_C_mul_Y_pow hn hc d ⟨q', hcancel.symm⟩

/-- Any multiple of `X 1 ^ 2` is not square-free. -/
theorem not_squarefree_of_Y_sq_dvd {K : Type*} [Field K] {g : MvPolynomial (Fin 2) K}
    (h : X 1 ^ 2 ∣ g) : ¬ Squarefree g := by
  intro hsq
  rw [sq] at h
  have hu : IsUnit (X 1 : MvPolynomial (Fin 2) K) := hsq (X 1) h
  have hev : IsUnit (eval 0 (X 1 : MvPolynomial (Fin 2) K)) := hu.map (eval 0)
  simp at hev

/-- Any multiple of `X 0 ^ 2` is not square-free. -/
theorem not_squarefree_of_X_sq_dvd {K : Type*} [Field K] {g : MvPolynomial (Fin 2) K}
    (h : X 0 ^ 2 ∣ g) : ¬ Squarefree g := by
  intro hsq
  rw [sq] at h
  have hu : IsUnit (X 0 : MvPolynomial (Fin 2) K) := hsq (X 0) h
  have hev : IsUnit (eval 0 (X 0 : MvPolynomial (Fin 2) K)) := hu.map (eval 0)
  simp at hev

end Squarefree

end Papers.arxiv_2106_15658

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

public import Papers.arxiv_2106_15658.Apolarity
public import Mathlib.Analysis.Complex.Basic

import Papers.arxiv_2106_15658.BinarySplitting
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Apolar Ideals of Binary Binomial Forms

Minimal-degree apolar generators, Hilbert-function lower bounds, and square-freeness criteria for
complex binary binomial forms `a x^r y^{s+α} + b x^{r+α} y^s` (`0 ≤ r ≤ s`, `1 ≤ α`, `a b ≠ 0`):
1. **Normalized binomial and coordinate reduction**: `normBinomialCoeff`, `normBinomial`, and
   complex coordinate-change invariance `waringRank_binaryBinomial_eq_normBinomial`.
2. **Alternating-sum apolar forms and telescopic cancellation**: the falling-factorial identity
   `normBinomialCoeff_mul_fallingFact`, the alternating sum `altSumPoly`, its apolarity
   `altSumPoly_mem_apolarIdeal`, its product identity `altSumPoly_mul_X_pow_add_Y_pow`, and
   square-freeness criteria (`squarefree_Y_mul_X_pow_add_C_mul_Y_pow`,
   `squarefree_X_mul_Y_mul_X_pow_add_C_mul_Y_pow`, `not_squarefree_altSumPoly_of_two_le`).
3. **Hilbert-function monomial span**: the unified residue-class induction
   `forall_monomial_mem_apolarSpan_of_bounds` showing that all monomials of the appropriate degree
   lie in `apolarSpan (normBinomial r s α)`.
4. **Five-case apolar classification**: `binomial_case1_apolar`, `binomial_case2i_apolar`,
   `binomial_case2ii_apolar`, `binomial_case2iii_apolar`, and `binomial_case2iv_apolar`, each
   producing an explicit minimal-degree nonzero homogeneous form in
   `apolarIdeal (normBinomial r s α)` together with its exact square-freeness characterization.

## Main declarations

- `Papers.arxiv_2106_15658.normBinomialCoeff`, `Papers.arxiv_2106_15658.normBinomial`,
  `Papers.arxiv_2106_15658.waringRank_binaryBinomial_eq_normBinomial`
- `Papers.arxiv_2106_15658.normBinomialCoeff_mul_fallingFact`
- `Papers.arxiv_2106_15658.altSumPoly`, `Papers.arxiv_2106_15658.altSumPoly_mem_apolarIdeal`,
  `Papers.arxiv_2106_15658.altSumPoly_mul_X_pow_add_Y_pow`
- `Papers.arxiv_2106_15658.squarefree_Y_mul_X_pow_add_C_mul_Y_pow`,
  `Papers.arxiv_2106_15658.squarefree_X_mul_Y_mul_X_pow_add_C_mul_Y_pow`
- `Papers.arxiv_2106_15658.forall_monomial_mem_apolarSpan_of_bounds`
- `Papers.arxiv_2106_15658.binomial_case1_apolar`,
  `Papers.arxiv_2106_15658.binomial_case2i_apolar`,
  `Papers.arxiv_2106_15658.binomial_case2ii_apolar`,
  `Papers.arxiv_2106_15658.binomial_case2iii_apolar`,
  `Papers.arxiv_2106_15658.binomial_case2iv_apolar`

## Source correspondence

- Theorem 3.1 (`thm:binomial`, coordinate normalization and Cases (1), (2.i), (2.ii), (2.iii),
  (2.iv)): `waringRank_binaryBinomial_eq_normBinomial`, `binomial_case1_apolar`,
  `binomial_case2i_apolar`, `binomial_case2ii_apolar`, `binomial_case2iii_apolar`,
  `binomial_case2iv_apolar`.
-/

public section

namespace Papers.arxiv_2106_15658

open MvPolynomial

/-! ### 1. Normalized Binomial Form and Complex Coordinate Reduction -/

section NormalizedBinomial

/-- The normalized coefficient `((r + α)! * s!) / (r! * (s + α)!)` in `ℂ`. -/
noncomputable def normBinomialCoeff (r s α : ℕ) : ℂ :=
  (((r + α).factorial * s.factorial : ℕ) : ℂ) /
    (((r.factorial * (s + α).factorial : ℕ) : ℂ))

/-- Definitional expansion of `normBinomialCoeff`. -/
theorem normBinomialCoeff_def (r s α : ℕ) :
    normBinomialCoeff r s α =
      (((r + α).factorial * s.factorial : ℕ) : ℂ) /
        (((r.factorial * (s + α).factorial : ℕ) : ℂ)) := by rfl

/-- `normBinomialCoeff r s α` is nonzero for all `r s α : ℕ`. -/
theorem normBinomialCoeff_ne_zero (r s α : ℕ) : normBinomialCoeff r s α ≠ 0 := by
  rw [normBinomialCoeff_def]
  exact div_ne_zero
    (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))
    (Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)))

/-- The normalized binary binomial form
`C (normBinomialCoeff r s α) * X 0 ^ r * X 1 ^ (s + α) + X 0 ^ (r + α) * X 1 ^ s` over `ℂ`. -/
noncomputable def normBinomial (r s α : ℕ) : MvPolynomial (Fin 2) ℂ :=
  binaryBinomial ℂ (normBinomialCoeff r s α) 1 r s α

/-- Definitional expansion of `normBinomial`. -/
theorem normBinomial_def (r s α : ℕ) :
    normBinomial r s α = binaryBinomial ℂ (normBinomialCoeff r s α) 1 r s α := by rfl

/-- `normBinomial r s α` is homogeneous of degree `r + s + α`. -/
theorem isHomogeneous_normBinomial (r s α : ℕ) :
    (normBinomial r s α).IsHomogeneous (r + s + α) :=
  isHomogeneous_binaryBinomial ℂ (normBinomialCoeff r s α) 1 r s α

/-- `normBinomial r s α` is nonzero whenever `1 ≤ α`. -/
theorem normBinomial_ne_zero {r s α : ℕ} (hα : 1 ≤ α) :
    normBinomial r s α ≠ 0 := by
  intro h0
  have hcoeff := congrArg
    (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 0 (r + α) + Finsupp.single 1 s)) h0
  rw [normBinomial_def, binaryBinomial_def, binaryMonomial_eq_monomial,
    binaryMonomial_eq_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_one,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coeff_monomial,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  have hne : Finsupp.single (0 : Fin 2) r + Finsupp.single 1 (s + α) ≠
      Finsupp.single 0 (r + α) + Finsupp.single 1 s := by
    intro heq
    have h0' := Finsupp.ext_iff.mp heq 0
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide), add_zero] at h0'
    omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    zero_add] at hcoeff
  exact one_ne_zero hcoeff

/-- Over `ℂ`, any binary binomial form `a x^r y^{s+α} + b x^{r+α} y^s` with `a ≠ 0`, `b ≠ 0`, and
`1 ≤ α` has the same Waring rank as `normBinomial r s α`. -/
theorem waringRank_binaryBinomial_eq_normBinomial {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    {r s α : ℕ} (hα : 1 ≤ α) :
    MvPolynomial.waringRank (binaryBinomial ℂ a b r s α) (r + s + α) =
      MvPolynomial.waringRank (normBinomial r s α) (r + s + α) := by
  set c : ℂ := (a / b) / normBinomialCoeff r s α
  have hc : c ≠ 0 := div_ne_zero (div_ne_zero ha hb) (normBinomialCoeff_ne_zero r s α)
  let p : Polynomial ℂ := Polynomial.X ^ α - Polynomial.C c
  have hp_deg : p.degree ≠ 0 := by
    have hX : (Polynomial.X ^ α : Polynomial ℂ).degree = (α : WithBot ℕ) :=
      Polynomial.degree_X_pow α
    have hC : (Polynomial.C c : Polynomial ℂ).degree = 0 := Polynomial.degree_C hc
    have hlt : (Polynomial.C c : Polynomial ℂ).degree < (Polynomial.X ^ α : Polynomial ℂ).degree :=
      by rw [hX, hC]; exact_mod_cast (by omega : 0 < α)
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, hX]
    exact_mod_cast (by omega : α ≠ 0)
  obtain ⟨u, hu_root⟩ := IsAlgClosed.exists_root p hp_deg
  have hu_pow : u ^ α = c := by
    have h1 : Polynomial.eval u p = 0 := hu_root
    simp only [p, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at h1
    exact sub_eq_zero.mp h1
  have hu : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : α ≠ 0)] at hu_pow
    exact hc hu_pow.symm
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    aeval (![C (1 : ℂ) * X 0, C u * X 1] : Fin 2 → MvPolynomial (Fin 2) ℂ)
  have hφ_mon : ∀ m n : ℕ, φ (binaryMonomial ℂ m n) = C (u ^ n) * binaryMonomial ℂ m n := by
    intro m n
    simp only [φ, binaryMonomial_def, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_one, one_mul, mul_pow]
    rw [← map_pow]
    ring
  have hφC : ∀ x : ℂ, φ (C x) = C x := fun x ↦ by
    simp only [φ, aeval_C, algebraMap_eq]
  have hscalar : b * (u ^ s)⁻¹ ≠ 0 := mul_ne_zero hb (inv_ne_zero (pow_ne_zero s hu))
  have hbin_eq : binaryBinomial ℂ a b r s α = C (b * (u ^ s)⁻¹) * φ (normBinomial r s α) := by
    rw [normBinomial_def, binaryBinomial_def, binaryBinomial_def, map_add φ, map_mul φ, map_mul φ,
      hφC, hφC, hφ_mon, hφ_mon, mul_add]
    have h1 : b * (u ^ s)⁻¹ * (normBinomialCoeff r s α * u ^ (s + α)) = a := by
      rw [pow_add, hu_pow]
      have hus : u ^ s ≠ 0 := pow_ne_zero s hu
      have hnc : normBinomialCoeff r s α ≠ 0 := normBinomialCoeff_ne_zero r s α
      dsimp only [c]
      field_simp [hb, hus, hnc]
    have h2 : b * (u ^ s)⁻¹ * (1 * u ^ s) = b := by
      have hus : u ^ s ≠ 0 := pow_ne_zero s hu
      field_simp [hus]
    congr 1
    · rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc (b * (u ^ s)⁻¹), h1]
    · rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc (b * (u ^ s)⁻¹), h2]
  rw [hbin_eq, waringRank_smul hscalar, waringRank_scale_vars (one_ne_zero) hu]

end NormalizedBinomial

/-! ### 2. Alternating-Sum Apolar Forms, Telescopic Cancellation, and Square-Freeness -/

section AlternatingSum

private lemma fallingFact_mul_factorial {m n : ℕ} (h : n ≤ m) :
    fallingFact m n * (m - n).factorial = m.factorial := by
  rw [fallingFact_def, Nat.descFactorial_eq_factorial_mul_choose]
  have h1 := Nat.choose_mul_factorial_mul_factorial h
  linarith [show n.factorial * m.choose n * (m - n).factorial =
    m.choose n * n.factorial * (m - n).factorial by ring]

/-- Fundamental falling-factorial cancellation identity for `normBinomialCoeff r s α`. -/
theorem normBinomialCoeff_mul_fallingFact {r s α u v : ℕ} (hu : u ≤ r) (hv : v ≤ s) :
    normBinomialCoeff r s α *
        ((fallingFact r u * fallingFact (s + α) (v + α) : ℕ) : ℂ) =
      ((fallingFact (r + α) (u + α) * fallingFact s v : ℕ) : ℂ) := by
  have h1 : fallingFact r u * (r - u).factorial = r.factorial := fallingFact_mul_factorial hu
  have h2 : fallingFact (s + α) (v + α) * (s - v).factorial = (s + α).factorial := by
    have := fallingFact_mul_factorial (by omega : v + α ≤ s + α)
    rwa [show s + α - (v + α) = s - v by omega] at this
  have h3 : fallingFact (r + α) (u + α) * (r - u).factorial = (r + α).factorial := by
    have := fallingFact_mul_factorial (by omega : u + α ≤ r + α)
    rwa [show r + α - (u + α) = r - u by omega] at this
  have h4 : fallingFact s v * (s - v).factorial = s.factorial := fallingFact_mul_factorial hv
  have hnat :
      ((r + α).factorial * s.factorial) * (fallingFact r u * fallingFact (s + α) (v + α)) *
          ((r - u).factorial * (s - v).factorial) =
        (fallingFact (r + α) (u + α) * fallingFact s v) * (r.factorial * (s + α).factorial) *
          ((r - u).factorial * (s - v).factorial) := by
    calc
      ((r + α).factorial * s.factorial) * (fallingFact r u * fallingFact (s + α) (v + α)) *
          ((r - u).factorial * (s - v).factorial)
          = ((r + α).factorial * s.factorial) *
              ((fallingFact r u * (r - u).factorial) *
                (fallingFact (s + α) (v + α) * (s - v).factorial)) := by ring
      _ = ((r + α).factorial * s.factorial) * (r.factorial * (s + α).factorial) := by rw [h1, h2]
      _ = ((fallingFact (r + α) (u + α) * (r - u).factorial) *
            (fallingFact s v * (s - v).factorial)) * (r.factorial * (s + α).factorial) := by
          rw [h3, h4]
      _ = (fallingFact (r + α) (u + α) * fallingFact s v) * (r.factorial * (s + α).factorial) *
            ((r - u).factorial * (s - v).factorial) := by ring
  have hnat' :
      ((r + α).factorial * s.factorial) * (fallingFact r u * fallingFact (s + α) (v + α)) =
        (fallingFact (r + α) (u + α) * fallingFact s v) * (r.factorial * (s + α).factorial) :=
    Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hnat
  have hden : (((r.factorial * (s + α).factorial : ℕ) : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  rw [normBinomialCoeff_def, div_mul_eq_mul_div, div_eq_iff hden]
  exact_mod_cast hnat'

/-- Alternating sum `∑_{i=0}^{N} (-1)^i X 0 ^ (A - i * α) * X 1 ^ (B + i * α)` in
`MvPolynomial (Fin 2) ℂ`. -/
noncomputable def altSumPoly (N A B α : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ∑ i ∈ Finset.range (N + 1),
    C ((-1 : ℂ) ^ i) * binaryMonomial ℂ (A - i * α) (B + i * α)

/-- Definitional expansion of `altSumPoly`. -/
theorem altSumPoly_def (N A B α : ℕ) :
    altSumPoly N A B α =
      ∑ i ∈ Finset.range (N + 1),
        C ((-1 : ℂ) ^ i) * binaryMonomial ℂ (A - i * α) (B + i * α) := by rfl

/-- When `N * α ≤ A`, `altSumPoly N A B α` is homogeneous of degree `A + B`. -/
theorem isHomogeneous_altSumPoly {N A B α : ℕ} (hNA : N * α ≤ A) :
    (altSumPoly N A B α).IsHomogeneous (A + B) := by
  rw [altSumPoly_def]
  refine IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hia : i * α ≤ A := (Nat.mul_le_mul_right α hi_le).trans hNA
  convert (isHomogeneous_C (σ := Fin 2) ((-1 : ℂ) ^ i)).mul
    (isHomogeneous_binaryMonomial ℂ (A - i * α) (B + i * α)) using 1
  omega

/-- `altSumPoly N A B α` is nonzero whenever `1 ≤ α`. -/
theorem altSumPoly_ne_zero {N A B α : ℕ} (hα : 1 ≤ α) :
    altSumPoly N A B α ≠ 0 := by
  intro h0
  have hcoeff := congrArg
    (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 0 A + Finsupp.single 1 B)) h0
  rw [altSumPoly_def, coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    Finset.sum_eq_single 0] at hcoeff
  · simp only [pow_zero, zero_mul, Nat.sub_zero, add_zero, binaryMonomial_eq_monomial,
      C_mul_monomial, mul_one, coeff_monomial, ite_true] at hcoeff
    exact one_ne_zero hcoeff
  · intro i _ hi0
    rw [binaryMonomial_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
    refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
    have h1 := Finsupp.ext_iff.mp heq 1
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), zero_add] at h1
    have hpos : 0 < i * α := Nat.mul_pos (Nat.pos_of_ne_zero hi0) (by omega)
    omega
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.succ_pos N)))

private lemma diffOp_binaryMonomial_normBinomial (r s α p k : ℕ) :
    diffOp (binaryMonomial ℂ p k) (normBinomial r s α) =
      C (normBinomialCoeff r s α * ((fallingFact r p * fallingFact (s + α) k : ℕ) : ℂ)) *
          binaryMonomial ℂ (r - p) (s + α - k) +
        C ((fallingFact (r + α) p * fallingFact s k : ℕ) : ℂ) *
          binaryMonomial ℂ (r + α - p) (s - k) := by
  rw [normBinomial_def, binaryBinomial_def, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul,
    map_smul, map_smul, diffOp_binaryMonomial, diffOp_binaryMonomial, smul_eq_C_mul,
    smul_eq_C_mul, map_one, one_mul, ← mul_assoc, ← map_mul]

/-- Universal telescopic cancellation: under the five boundary inequalities
`N * α ≤ A`, `r < A ≤ r + α`, and `s < B + N * α ≤ s + α`, `altSumPoly N A B α` annihilates
`normBinomial r s α`. -/
theorem altSumPoly_mem_apolarIdeal {r s α N A B : ℕ}
    (hNA : N * α ≤ A) (hrA : r < A) (hAr : A ≤ r + α)
    (hsB : s < B + N * α) (hBs : B + N * α ≤ s + α) :
    altSumPoly N A B α ∈ apolarIdeal (normBinomial r s α) := by
  rw [mem_apolarIdeal_iff, altSumPoly_def, map_sum, LinearMap.sum_apply]
  let T₁ : ℕ → MvPolynomial (Fin 2) ℂ := fun i ↦
    C (normBinomialCoeff r s α *
        ((fallingFact r (A - i * α) * fallingFact (s + α) (B + i * α) : ℕ) : ℂ)) *
      binaryMonomial ℂ (r - (A - i * α)) (s + α - (B + i * α))
  let T₂ : ℕ → MvPolynomial (Fin 2) ℂ := fun i ↦
    C ((fallingFact (r + α) (A - i * α) * fallingFact s (B + i * α) : ℕ) : ℂ) *
      binaryMonomial ℂ (r + α - (A - i * α)) (s - (B + i * α))
  have hterm : ∀ i : ℕ,
      diffOp (C ((-1 : ℂ) ^ i) * binaryMonomial ℂ (A - i * α) (B + i * α)) (normBinomial r s α) =
        C ((-1 : ℂ) ^ i) * T₁ i + C ((-1 : ℂ) ^ i) * T₂ i := by
    intro i
    rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial_normBinomial,
      smul_eq_C_mul, mul_add]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hT1_zero : T₁ 0 = 0 := by
    simp [T₁, fallingFact_of_lt hrA]
  have hT2_last : T₂ N = 0 := by
    simp [T₂, fallingFact_of_lt hsB]
  rw [Finset.sum_range_succ' (fun i ↦ C ((-1 : ℂ) ^ i) * T₁ i) N, hT1_zero, mul_zero, add_zero,
    Finset.sum_range_succ (fun i ↦ C ((-1 : ℂ) ^ i) * T₂ i) N, hT2_last, mul_zero, add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_lt : i < N := Finset.mem_range.mp hi
  have hi1_le : i + 1 ≤ N := hi_lt
  have hia1 : (i + 1) * α ≤ A := (Nat.mul_le_mul_right α hi1_le).trans hNA
  have hu : A - (i + 1) * α ≤ r := by
    have hα_le : α ≤ (i + 1) * α := Nat.le_mul_of_pos_left α (Nat.succ_pos i)
    omega
  have hv : B + i * α ≤ s := by
    have hmul : (i + 1) * α ≤ N * α := Nat.mul_le_mul_right α hi1_le
    have hexp : (i + 1) * α = i * α + α := Nat.succ_mul i α
    omega
  have hT_eq : T₁ (i + 1) = T₂ i := by
    dsimp only [T₁, T₂]
    have hsubA : A - (i + 1) * α + α = A - i * α := by
      have hexp : (i + 1) * α = i * α + α := Nat.succ_mul i α
      omega
    have hsubB : B + i * α + α = B + (i + 1) * α := by
      have hexp : (i + 1) * α = i * α + α := Nat.succ_mul i α
      omega
    have hcoeff := normBinomialCoeff_mul_fallingFact (r := r) (s := s) (α := α) hu hv
    rw [hsubA, hsubB] at hcoeff
    rw [hcoeff]
    congr 1
    · congr 1 <;> omega
  rw [hT_eq, pow_succ, map_mul, map_neg, map_one]
  ring

/-- Product identity
`altSumPoly N (N * α + c) B α * (X 0 ^ α + X 1 ^ α) =
  X 0 ^ c * X 1 ^ B * (X 0 ^ ((N + 1) * α) + C ((-1)^N) * X 1 ^ ((N + 1) * α))`. -/
theorem altSumPoly_mul_X_pow_add_Y_pow (N c B α : ℕ) :
    altSumPoly N (N * α + c) B α * (X 0 ^ α + X 1 ^ α) =
      X 0 ^ c * X 1 ^ B *
        (X 0 ^ ((N + 1) * α) + C ((-1 : ℂ) ^ N) * X 1 ^ ((N + 1) * α)) := by
  rw [altSumPoly_def, Finset.sum_mul]
  have hterm : ∀ i ∈ Finset.range (N + 1),
      C ((-1 : ℂ) ^ i) * binaryMonomial ℂ (N * α + c - i * α) (B + i * α) *
          (X 0 ^ α + X 1 ^ α) =
        C ((-1 : ℂ) ^ i) * binaryMonomial ℂ ((N + 1 - i) * α + c) (B + i * α) +
          C ((-1 : ℂ) ^ i) * binaryMonomial ℂ ((N - i) * α + c) (B + (i + 1) * α) := by
    intro i hi
    have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : N * α + c - i * α = (N - i) * α + c := by
      rw [Nat.sub_mul]
      have : i * α ≤ N * α := Nat.mul_le_mul_right α hi_le
      omega
    have hadd1 : (N - i) * α + c + α = (N + 1 - i) * α + c := by
      have : (N + 1 - i) * α = (N - i) * α + α := by
        rw [show N + 1 - i = (N - i) + 1 by omega, Nat.succ_mul]
      omega
    have hadd2 : B + i * α + α = B + (i + 1) * α := by
      rw [Nat.succ_mul]; omega
    rw [hsub, mul_add]
    congr 1
    · simp only [binaryMonomial_def, ← hadd1, pow_add]; ring
    · simp only [binaryMonomial_def, ← hadd2, pow_add]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ'
      (fun i ↦ C ((-1 : ℂ) ^ i) * binaryMonomial ℂ ((N + 1 - i) * α + c) (B + i * α)) N,
    Finset.sum_range_succ
      (fun i ↦ C ((-1 : ℂ) ^ i) * binaryMonomial ℂ ((N - i) * α + c) (B + (i + 1) * α)) N]
  have hcancel :
      (∑ i ∈ Finset.range N,
          C ((-1 : ℂ) ^ (i + 1)) * binaryMonomial ℂ ((N + 1 - (i + 1)) * α + c)
            (B + (i + 1) * α)) +
        ∑ i ∈ Finset.range N,
          C ((-1 : ℂ) ^ i) * binaryMonomial ℂ ((N - i) * α + c) (B + (i + 1) * α) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, pow_succ, map_mul, map_neg, map_one]
    ring
  have hrearr :
      ((∑ i ∈ Finset.range N,
          C ((-1 : ℂ) ^ (i + 1)) * binaryMonomial ℂ ((N + 1 - (i + 1)) * α + c)
            (B + (i + 1) * α)) +
        C ((-1 : ℂ) ^ 0) * binaryMonomial ℂ ((N + 1 - 0) * α + c) (B + 0 * α)) +
      ((∑ i ∈ Finset.range N,
          C ((-1 : ℂ) ^ i) * binaryMonomial ℂ ((N - i) * α + c) (B + (i + 1) * α)) +
        C ((-1 : ℂ) ^ N) * binaryMonomial ℂ ((N - N) * α + c) (B + (N + 1) * α)) =
      C ((-1 : ℂ) ^ 0) * binaryMonomial ℂ ((N + 1 - 0) * α + c) (B + 0 * α) +
        C ((-1 : ℂ) ^ N) * binaryMonomial ℂ ((N - N) * α + c) (B + (N + 1) * α) := by
    calc
      _ = ((∑ i ∈ Finset.range N,
              C ((-1 : ℂ) ^ (i + 1)) * binaryMonomial ℂ ((N + 1 - (i + 1)) * α + c)
                (B + (i + 1) * α)) +
            ∑ i ∈ Finset.range N,
              C ((-1 : ℂ) ^ i) * binaryMonomial ℂ ((N - i) * α + c) (B + (i + 1) * α)) +
          (C ((-1 : ℂ) ^ 0) * binaryMonomial ℂ ((N + 1 - 0) * α + c) (B + 0 * α) +
            C ((-1 : ℂ) ^ N) * binaryMonomial ℂ ((N - N) * α + c) (B + (N + 1) * α)) := by ring
      _ = _ := by rw [hcancel, zero_add]
  rw [hrearr]
  simp only [pow_zero, map_one, one_mul, Nat.sub_zero, zero_mul, add_zero, Nat.sub_self,
    binaryMonomial_def, pow_add]
  ring

/-- Over a field of characteristic zero, `X 1 * (X 0 ^ n + C c * X 1 ^ n)` is square-free for all
`1 ≤ n` and `c ≠ 0`. -/
theorem squarefree_Y_mul_X_pow_add_C_mul_Y_pow {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) {c : K} (hc : c ≠ 0) :
    Squarefree (X 1 * (X 0 ^ n + C c * X 1 ^ n) : MvPolynomial (Fin 2) K) := by
  have hX1_eq : (X 1 : MvPolynomial (Fin 2) K) = linearForm ![0, 1] := by
    simp [linearForm_def, Fin.sum_univ_two]
  have hX1_irr : Irreducible (X 1 : MvPolynomial (Fin 2) K) := by
    rw [hX1_eq]
    exact linearForm_irreducible (fun h0 ↦ one_ne_zero (congrFun h0 (1 : Fin 2)))
  have hcop : IsRelPrime (X 1 : MvPolynomial (Fin 2) K) (X 0 ^ n + C c * X 1 ^ n) := by
    refine hX1_irr.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ ?_
    obtain ⟨q, hq⟩ := hdvd
    have hev := congrArg (eval (![1, 0] : Fin 2 → K)) hq
    simp [zero_pow (by omega : n ≠ 0)] at hev
  exact squarefree_mul_of_isRelPrime hcop hX1_irr.prime.squarefree
    (squarefree_X_pow_add_C_mul_Y_pow hn hc)

/-- Over a field of characteristic zero, `X 0 * X 1 * (X 0 ^ n + C c * X 1 ^ n)` is square-free
for all `1 ≤ n` and `c ≠ 0`. -/
theorem squarefree_X_mul_Y_mul_X_pow_add_C_mul_Y_pow {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) {c : K} (hc : c ≠ 0) :
    Squarefree (X 0 * X 1 * (X 0 ^ n + C c * X 1 ^ n) : MvPolynomial (Fin 2) K) := by
  have hX1_eq : (X 1 : MvPolynomial (Fin 2) K) = linearForm ![0, 1] := by
    simp [linearForm_def, Fin.sum_univ_two]
  have hX1_irr : Irreducible (X 1 : MvPolynomial (Fin 2) K) := by
    rw [hX1_eq]
    exact linearForm_irreducible (fun h0 ↦ one_ne_zero (congrFun h0 (1 : Fin 2)))
  have hcop : IsRelPrime (X 1 : MvPolynomial (Fin 2) K)
      (X 0 * (X 0 ^ n + C c * X 1 ^ n)) := by
    refine hX1_irr.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ ?_
    obtain ⟨q, hq⟩ := hdvd
    have hev := congrArg (eval (![1, 0] : Fin 2 → K)) hq
    simp [zero_pow (by omega : n ≠ 0)] at hev
  have hsq := squarefree_mul_of_isRelPrime hcop hX1_irr.prime.squarefree
    (squarefree_X_mul_X_pow_add_C_mul_Y_pow hn hc)
  have hcomm : (X 0 * X 1 * (X 0 ^ n + C c * X 1 ^ n) : MvPolynomial (Fin 2) K) =
      X 1 * (X 0 * (X 0 ^ n + C c * X 1 ^ n)) := by ring
  rwa [hcomm]

/-- Whenever `2 ≤ B`, `altSumPoly N A B α` is divisible by `X 1 ^ 2` and therefore not
square-free. -/
theorem not_squarefree_altSumPoly_of_two_le {N A B α : ℕ} (hB : 2 ≤ B) :
    ¬ Squarefree (altSumPoly N A B α) := by
  refine not_squarefree_of_Y_sq_dvd ?_
  rw [altSumPoly_def]
  refine Finset.dvd_sum fun i _ ↦ ?_
  rw [binaryMonomial_def]
  have hpow : (X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ∣ X 1 ^ (B + i * α) :=
    pow_dvd_pow (X 1) (by omega)
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpow _) _

end AlternatingSum

/-! ### 3. Unified Hilbert-Function Monomial Span Lemma -/

section MonomialSpan

private lemma fallingFact_ne_zero_of_le {m n : ℕ} (h : n ≤ m) :
    fallingFact m n ≠ 0 := by
  intro h0
  have h1 := fallingFact_mul_factorial h
  rw [h0, zero_mul] at h1
  exact Nat.factorial_ne_zero m h1.symm

private lemma smul_mem_apolarSpan_cancel {F p : MvPolynomial (Fin 2) ℂ} {c : ℂ} (hc : c ≠ 0)
    (hp : C c * p ∈ apolarSpan F) : p ∈ apolarSpan F := by
  rw [← smul_eq_C_mul] at hp
  have h := (apolarSpan F).smul_mem c⁻¹ hp
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h

private lemma mem_apolarSpan_of_C_mul_add_mem {F p q : MvPolynomial (Fin 2) ℂ} {c₁ c₂ : ℂ}
    (hc₂ : c₂ ≠ 0) (hadd : C c₁ * p + C c₂ * q ∈ apolarSpan F) (hp : p ∈ apolarSpan F) :
    q ∈ apolarSpan F := by
  have h1 : C c₁ * p ∈ apolarSpan F := by
    rw [← smul_eq_C_mul]
    exact (apolarSpan F).smul_mem c₁ hp
  have hsub := (apolarSpan F).sub_mem hadd h1
  rw [add_sub_cancel_left] at hsub
  exact smul_mem_apolarSpan_cancel hc₂ hsub

/-- Unified residue-class induction: under `1 ≤ α`, `r ≤ s`, `r = q * α + j`, `j < α`,
`c ≤ j + 1`, `s + c < r + α`, and `0 < c → s + c < (q + 1) * α`, every binary monomial of degree
`s + c` lies in `apolarSpan (normBinomial r s α)`. -/
theorem forall_monomial_mem_apolarSpan_of_bounds {r s α c q j : ℕ}
    (hα : 1 ≤ α) (hrs : r ≤ s) (hr : r = q * α + j) (hj : j < α)
    (hc : c ≤ j + 1) (hM_lt : s + c < r + α) (hpos : 0 < c → s + c < (q + 1) * α) :
    ∀ m ≤ s + c, binaryMonomial ℂ m (s + c - m) ∈ apolarSpan (normBinomial r s α) := by
  set F : MvPolynomial (Fin 2) ℂ := normBinomial r s α
  set M : ℕ := s + c
  have hdiff_in : ∀ m : ℕ,
      C (normBinomialCoeff r s α *
          ((fallingFact r (r + α - m) * fallingFact (s + α) (m - c) : ℕ) : ℂ)) *
          binaryMonomial ℂ (r - (r + α - m)) (s + α - (m - c)) +
        C ((fallingFact (r + α) (r + α - m) * fallingFact s (m - c) : ℕ) : ℂ) *
          binaryMonomial ℂ (r + α - (r + α - m)) (s - (m - c)) ∈ apolarSpan F := by
    intro m
    rw [mem_apolarSpan_iff]
    exact ⟨binaryMonomial ℂ (r + α - m) (m - c), diffOp_binaryMonomial_normBinomial r s α _ _⟩
  have hlow : ∀ m : ℕ, c ≤ m → m < α → m ≤ M → binaryMonomial ℂ m (M - m) ∈ apolarSpan F := by
    intro m hcm hmα hmM
    have h := hdiff_in m
    have hzero : fallingFact r (r + α - m) = 0 := fallingFact_of_lt (by omega)
    have hc2 : ((fallingFact (r + α) (r + α - m) * fallingFact s (m - c) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (fallingFact_ne_zero_of_le (by omega))
        (fallingFact_ne_zero_of_le (by omega)))
    rw [hzero, zero_mul, Nat.cast_zero, mul_zero, map_zero, zero_mul, zero_add,
      show r + α - (r + α - m) = m by omega, show s - (m - c) = M - m by omega] at h
    exact smul_mem_apolarSpan_cancel hc2 h
  have hhigh : ∀ m : ℕ, M < m → m ≤ r + α → α ≤ m → c ≤ m →
      binaryMonomial ℂ (m - α) (M - (m - α)) ∈ apolarSpan F := by
    intro m hMm hmr hmα hcm
    have h := hdiff_in m
    have hzero : fallingFact s (m - c) = 0 := fallingFact_of_lt (by omega)
    have hc1 : normBinomialCoeff r s α *
        ((fallingFact r (r + α - m) * fallingFact (s + α) (m - c) : ℕ) : ℂ) ≠ 0 :=
      mul_ne_zero (normBinomialCoeff_ne_zero r s α)
        (Nat.cast_ne_zero.mpr (mul_ne_zero (fallingFact_ne_zero_of_le (by omega))
          (fallingFact_ne_zero_of_le (by omega))))
    rw [hzero, mul_zero, Nat.cast_zero, map_zero, zero_mul, add_zero,
      show r - (r + α - m) = m - α by omega,
      show s + α - (m - c) = M - (m - α) by omega] at h
    exact smul_mem_apolarSpan_cancel hc1 h
  have hstep : ∀ m : ℕ, α ≤ m → c ≤ m → m ≤ M →
      (binaryMonomial ℂ (m - α) (M - (m - α)) ∈ apolarSpan F →
        binaryMonomial ℂ m (M - m) ∈ apolarSpan F) ∧
      (binaryMonomial ℂ m (M - m) ∈ apolarSpan F →
        binaryMonomial ℂ (m - α) (M - (m - α)) ∈ apolarSpan F) := by
    intro m hmα hcm hmM
    have h := hdiff_in m
    have hc1 : normBinomialCoeff r s α *
        ((fallingFact r (r + α - m) * fallingFact (s + α) (m - c) : ℕ) : ℂ) ≠ 0 :=
      mul_ne_zero (normBinomialCoeff_ne_zero r s α)
        (Nat.cast_ne_zero.mpr (mul_ne_zero (fallingFact_ne_zero_of_le (by omega))
          (fallingFact_ne_zero_of_le (by omega))))
    have hc2 : ((fallingFact (r + α) (r + α - m) * fallingFact s (m - c) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (fallingFact_ne_zero_of_le (by omega))
        (fallingFact_ne_zero_of_le (by omega)))
    rw [show r - (r + α - m) = m - α by omega,
      show s + α - (m - c) = M - (m - α) by omega,
      show r + α - (r + α - m) = m by omega,
      show s - (m - c) = M - m by omega] at h
    refine ⟨fun hprev ↦ mem_apolarSpan_of_C_mul_add_mem hc2 h hprev, fun hcurr ↦ ?_⟩
    rw [add_comm] at h
    exact mem_apolarSpan_of_C_mul_add_mem hc1 h hcurr
  intro m hmM
  set k : ℕ := m / α
  set r₀ : ℕ := m % α
  have hr₀_lt : r₀ < α := Nat.mod_lt m (by omega)
  have hm_eq : m = k * α + r₀ := by
    dsimp only [k, r₀]
    rw [mul_comm]
    exact (Nat.div_add_mod m α).symm
  rw [hm_eq]
  rw [hm_eq] at hmM
  by_cases hcr₀ : c ≤ r₀
  · have hup : ∀ t : ℕ, t * α + r₀ ≤ M →
        binaryMonomial ℂ (t * α + r₀) (M - (t * α + r₀)) ∈ apolarSpan F := by
      intro t
      induction t with
      | zero =>
        intro h0
        simpa only [zero_mul, zero_add] using hlow r₀ hcr₀ hr₀_lt (by omega)
      | succ t ih =>
        intro ht
        have hprev : binaryMonomial ℂ (t * α + r₀) (M - (t * α + r₀)) ∈ apolarSpan F :=
          ih (by have : (t + 1) * α = t * α + α := Nat.succ_mul t α; omega)
        have hm' : (t + 1) * α + r₀ - α = t * α + r₀ := by
          rw [Nat.succ_mul]; omega
        have hst := (hstep ((t + 1) * α + r₀)
          (by rw [Nat.succ_mul]; omega) (by omega) ht).1
        rw [hm'] at hst
        exact hst hprev
    exact hup k hmM
  · push Not at hcr₀
    have hc_pos : 0 < c := by omega
    have hM_q : M < (q + 1) * α := hpos hc_pos
    have hr₀_j : r₀ ≤ j := by omega
    have hc_α : c ≤ α := hc.trans hj
    have hanchor : binaryMonomial ℂ (q * α + r₀) (M - (q * α + r₀)) ∈ apolarSpan F := by
      have hm1 : (q + 1) * α + r₀ - α = q * α + r₀ := by rw [Nat.succ_mul]; omega
      have hhi := hhigh ((q + 1) * α + r₀)
        (by omega)
        (by rw [hr, Nat.succ_mul]; omega)
        (by rw [Nat.succ_mul]; omega)
        (by rw [Nat.succ_mul]; omega)
      rwa [hm1] at hhi
    have hdown : ∀ d : ℕ, d ≤ q →
        binaryMonomial ℂ ((q - d) * α + r₀) (M - ((q - d) * α + r₀)) ∈ apolarSpan F := by
      intro d
      induction d with
      | zero =>
        intro _; simpa only [Nat.sub_zero] using hanchor
      | succ d ih =>
        intro hd
        have hcurr := ih (by omega)
        have hqd_pos : 1 ≤ q - d := by omega
        have hqd_sub : (q - d) * α + r₀ - α = (q - (d + 1)) * α + r₀ := by
          have : q - d = (q - (d + 1)) + 1 := by omega
          rw [this, Nat.succ_mul]; omega
        have hqd_le : (q - d) * α + r₀ ≤ M := by
          have hmul : (q - d) * α ≤ q * α := Nat.mul_le_mul_right α (Nat.sub_le q d)
          omega
        have hst := (hstep ((q - d) * α + r₀)
          (by have := Nat.le_mul_of_pos_left α hqd_pos; omega)
          (by have := Nat.le_mul_of_pos_left α hqd_pos; omega)
          hqd_le).2
        rw [hqd_sub] at hst
        exact hst hcurr
    have hk_le : k ≤ q := by
      by_contra hgt
      have hmul : (q + 1) * α ≤ k * α := Nat.mul_le_mul_right α (by omega)
      omega
    have hres := hdown (q - k) (Nat.sub_le q k)
    rwa [Nat.sub_sub_self hk_le] at hres

end MonomialSpan

/-! ### 4. Five-Case Apolar Classification of Binary Binomial Forms -/

section FiveCases

private lemma squarefree_altSumPoly_of_rhs {N c B α : ℕ}
    (hsq : Squarefree
      ((X 0 ^ c * X 1 ^ B *
        (X 0 ^ ((N + 1) * α) + C ((-1 : ℂ) ^ N) * X 1 ^ ((N + 1) * α))) :
          MvPolynomial (Fin 2) ℂ)) :
    Squarefree (altSumPoly N (N * α + c) B α) := by
  rw [← altSumPoly_mul_X_pow_add_Y_pow N c B α] at hsq
  exact hsq.squarefree_of_dvd (dvd_mul_right _ _)

private lemma squarefree_altSumPoly_zero_zero {N A α : ℕ} (hα : 1 ≤ α) (hA : N * α = A) :
    Squarefree (altSumPoly N A 0 α) := by
  rw [← hA, ← add_zero (N * α)]
  refine squarefree_altSumPoly_of_rhs ?_
  simp only [pow_zero, one_mul]
  exact squarefree_X_pow_add_C_mul_Y_pow (K := ℂ)
    (Nat.mul_pos (Nat.succ_pos N) (by omega))
    (pow_ne_zero N (neg_ne_zero.mpr (one_ne_zero (α := ℂ))))

/-- **Case (1)** (`r + α ≤ s`, i.e. `δ ≤ 0`): `X 0 ^ (r + α + 1)` is a minimal-degree nonzero
homogeneous element of `apolarIdeal (normBinomial r s α)` and is not square-free. -/
theorem binomial_case1_apolar {r s α : ℕ} (hα : 1 ≤ α) (hδ : r + α ≤ s) :
    (X 0 ^ (r + α + 1) : MvPolynomial (Fin 2) ℂ) ∈ apolarIdeal (normBinomial r s α) ∧
      (X 0 ^ (r + α + 1) : MvPolynomial (Fin 2) ℂ).IsHomogeneous (r + α + 1) ∧
      (X 0 ^ (r + α + 1) : MvPolynomial (Fin 2) ℂ) ≠ 0 ∧
      (∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
        h ∈ apolarIdeal (normBinomial r s α) → h.IsHomogeneous k → h ≠ 0 → r + α + 1 ≤ k) ∧
      ¬ Squarefree (X 0 ^ (r + α + 1) : MvPolynomial (Fin 2) ℂ) := by
  have hmem : (X 0 ^ (r + α + 1) : MvPolynomial (Fin 2) ℂ) ∈ apolarIdeal (normBinomial r s α) := by
    rw [mem_apolarIdeal_iff]
    have hX : (X 0 ^ (r + α + 1) : MvPolynomial (Fin 2) ℂ) = binaryMonomial ℂ (r + α + 1) 0 := by
      simp [binaryMonomial_def]
    rw [hX, diffOp_binaryMonomial_normBinomial, fallingFact_of_lt (by omega : r < r + α + 1),
      fallingFact_of_lt (by omega : r + α < r + α + 1)]
    simp
  have hhom : (X 0 ^ (r + α + 1) : MvPolynomial (Fin 2) ℂ).IsHomogeneous (r + α + 1) :=
    isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) (r + α + 1)
  have hne : (X 0 ^ (r + α + 1) : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
    pow_ne_zero _ (X_ne_zero (0 : Fin 2))
  have hall : ∀ m ≤ r + α,
      binaryMonomial ℂ m (r + α - m) ∈ apolarSpan (normBinomial r s α) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      set i : ℕ := r + α - m
      have hi_le : i ≤ s := by omega
      have hdiff : diffOp (binaryMonomial ℂ i (s - i)) (normBinomial r s α) ∈
          apolarSpan (normBinomial r s α) :=
        mem_apolarSpan_iff.mpr ⟨binaryMonomial ℂ i (s - i), rfl⟩
      rw [diffOp_binaryMonomial_normBinomial] at hdiff
      have hc2 : ((fallingFact (r + α) i * fallingFact s (s - i) : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mul_ne_zero (fallingFact_ne_zero_of_le (by omega))
          (fallingFact_ne_zero_of_le (by omega)))
      rw [show r + α - i = m by omega, show s - (s - i) = r + α - m by omega] at hdiff
      by_cases hmα : m < α
      · rw [fallingFact_of_lt (by omega : r < i), zero_mul, Nat.cast_zero, mul_zero, map_zero,
          zero_mul, zero_add] at hdiff
        exact smul_mem_apolarSpan_cancel hc2 hdiff
      · have hprev : binaryMonomial ℂ (m - α) (r + α - (m - α)) ∈
            apolarSpan (normBinomial r s α) := ih (m - α) (by omega) (by omega)
        rw [show r - i = m - α by omega,
          show s + α - (s - i) = r + α - (m - α) by omega] at hdiff
        exact mem_apolarSpan_of_C_mul_add_mem hc2 hdiff hprev
  have hmin : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
      h ∈ apolarIdeal (normBinomial r s α) → h.IsHomogeneous k → h ≠ 0 → r + α + 1 ≤ k :=
    fun _ _ hh hhk hh0 ↦
      succ_le_of_mem_apolarIdeal_of_forall_monomial_mem (isHomogeneous_normBinomial r s α)
        hall hh hhk hh0
  have hnsq : ¬ Squarefree (X 0 ^ (r + α + 1) : MvPolynomial (Fin 2) ℂ) :=
    not_squarefree_of_X_sq_dvd (pow_dvd_pow (X 0) (by omega))
  exact ⟨hmem, hhom, hne, hmin, hnsq⟩

/-- **Case (2.i)** (`s < r + α`, `2 * (j + 1) ≤ r + α - s`, where `r = q * α + j`, `j < α`):
`altSumPoly q (r + 1) (s - r + j + 1) α` is a minimal-degree nonzero homogeneous element of degree
`s + j + 2` in `apolarIdeal (normBinomial r s α)`, and it is square-free iff `j = 0 ∧ r = s`. -/
theorem binomial_case2i_apolar {r s α q j : ℕ} (hα : 1 ≤ α) (hrs : r ≤ s) (hs : s < r + α)
    (hr : r = q * α + j) (hj : j < α) (h2i : 2 * (j + 1) ≤ r + α - s) :
    altSumPoly q (r + 1) (s - r + j + 1) α ∈ apolarIdeal (normBinomial r s α) ∧
      (altSumPoly q (r + 1) (s - r + j + 1) α).IsHomogeneous (s + j + 2) ∧
      altSumPoly q (r + 1) (s - r + j + 1) α ≠ 0 ∧
      (∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
        h ∈ apolarIdeal (normBinomial r s α) → h.IsHomogeneous k → h ≠ 0 → s + j + 2 ≤ k) ∧
      (Squarefree (altSumPoly q (r + 1) (s - r + j + 1) α) ↔ j = 0 ∧ r = s) := by
  have hmem : altSumPoly q (r + 1) (s - r + j + 1) α ∈ apolarIdeal (normBinomial r s α) :=
    altSumPoly_mem_apolarIdeal (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhom : (altSumPoly q (r + 1) (s - r + j + 1) α).IsHomogeneous (s + j + 2) := by
    convert isHomogeneous_altSumPoly (N := q) (A := r + 1) (B := s - r + j + 1) (α := α)
      (by omega) using 1
    omega
  have hne : altSumPoly q (r + 1) (s - r + j + 1) α ≠ 0 := altSumPoly_ne_zero hα
  have hall : ∀ m ≤ s + (j + 1),
      binaryMonomial ℂ m (s + (j + 1) - m) ∈ apolarSpan (normBinomial r s α) :=
    forall_monomial_mem_apolarSpan_of_bounds hα hrs hr hj le_rfl (by omega) fun _ ↦ by
      rw [Nat.succ_mul]; omega
  have hmin : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
      h ∈ apolarIdeal (normBinomial r s α) → h.IsHomogeneous k → h ≠ 0 → s + j + 2 ≤ k :=
    fun _ _ hh hhk hh0 ↦ by
      have hle := succ_le_of_mem_apolarIdeal_of_forall_monomial_mem
        (isHomogeneous_normBinomial r s α) hall hh hhk hh0
      omega
  have hsq_iff : Squarefree (altSumPoly q (r + 1) (s - r + j + 1) α) ↔ j = 0 ∧ r = s := by
    constructor
    · intro hsq
      by_contra hne_cond
      have hB : 2 ≤ s - r + j + 1 := by omega
      exact not_squarefree_altSumPoly_of_two_le hB hsq
    · rintro ⟨rfl, rfl⟩
      have hr_eq : r + 1 = q * α + 1 := by omega
      have hB_eq : r - r + 0 + 1 = 1 := by omega
      rw [hr_eq, hB_eq]
      refine squarefree_altSumPoly_of_rhs ?_
      simp only [pow_one]
      exact squarefree_X_mul_Y_mul_X_pow_add_C_mul_Y_pow (K := ℂ)
        (Nat.mul_pos (Nat.succ_pos q) (by omega))
        (pow_ne_zero q (neg_ne_zero.mpr (one_ne_zero (α := ℂ))))
  exact ⟨hmem, hhom, hne, hmin, hsq_iff⟩

/-- **Case (2.ii)** (`s < r + α`, `2 * j + 1 = r + α - s`, where `r = q * α + j`, `j < α`):
`altSumPoly (q + 1) (s + j + 1) 0 α` is a minimal-degree nonzero square-free homogeneous element
of degree `s + j + 1` in `apolarIdeal (normBinomial r s α)`. -/
theorem binomial_case2ii_apolar {r s α q j : ℕ} (hα : 1 ≤ α) (hrs : r ≤ s) (hs : s < r + α)
    (hr : r = q * α + j) (hj : j < α) (h2ii : 2 * j + 1 = r + α - s) :
    altSumPoly (q + 1) (s + j + 1) 0 α ∈ apolarIdeal (normBinomial r s α) ∧
      (altSumPoly (q + 1) (s + j + 1) 0 α).IsHomogeneous (s + j + 1) ∧
      altSumPoly (q + 1) (s + j + 1) 0 α ≠ 0 ∧
      (∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
        h ∈ apolarIdeal (normBinomial r s α) → h.IsHomogeneous k → h ≠ 0 → s + j + 1 ≤ k) ∧
      Squarefree (altSumPoly (q + 1) (s + j + 1) 0 α) := by
  have hq1 : (q + 1) * α = s + j + 1 := by rw [Nat.succ_mul]; omega
  have hmem : altSumPoly (q + 1) (s + j + 1) 0 α ∈ apolarIdeal (normBinomial r s α) :=
    altSumPoly_mem_apolarIdeal (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhom : (altSumPoly (q + 1) (s + j + 1) 0 α).IsHomogeneous (s + j + 1) := by
    convert isHomogeneous_altSumPoly (N := q + 1) (A := s + j + 1) (B := 0) (α := α)
      (by omega) using 1
  have hne : altSumPoly (q + 1) (s + j + 1) 0 α ≠ 0 := altSumPoly_ne_zero hα
  have hall : ∀ m ≤ s + j,
      binaryMonomial ℂ m (s + j - m) ∈ apolarSpan (normBinomial r s α) :=
    forall_monomial_mem_apolarSpan_of_bounds hα hrs hr hj (by omega) (by omega) (fun _ ↦ by omega)
  have hmin : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
      h ∈ apolarIdeal (normBinomial r s α) → h.IsHomogeneous k → h ≠ 0 → s + j + 1 ≤ k :=
    fun _ _ hh hhk hh0 ↦
      succ_le_of_mem_apolarIdeal_of_forall_monomial_mem (isHomogeneous_normBinomial r s α)
        hall hh hhk hh0
  have hsq : Squarefree (altSumPoly (q + 1) (s + j + 1) 0 α) :=
    squarefree_altSumPoly_zero_zero hα hq1
  exact ⟨hmem, hhom, hne, hmin, hsq⟩

/-- **Case (2.iii)** (`s < r + α`, `r + α - s < 2 * j + 1`, `j + 1 < r + α - s`, where
`r = q * α + j`, `j < α`): `altSumPoly (q + 1) (r + α - j) 0 α` is a minimal-degree nonzero
square-free homogeneous element of degree `r + α - j` in `apolarIdeal (normBinomial r s α)`. -/
theorem binomial_case2iii_apolar {r s α q j : ℕ} (hα : 1 ≤ α) (hrs : r ≤ s) (hs : s < r + α)
    (hr : r = q * α + j) (hj : j < α) (hlo : r + α - s < 2 * j + 1)
    (hhi : j + 1 < r + α - s) :
    altSumPoly (q + 1) (r + α - j) 0 α ∈ apolarIdeal (normBinomial r s α) ∧
      (altSumPoly (q + 1) (r + α - j) 0 α).IsHomogeneous (r + α - j) ∧
      altSumPoly (q + 1) (r + α - j) 0 α ≠ 0 ∧
      (∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
        h ∈ apolarIdeal (normBinomial r s α) → h.IsHomogeneous k → h ≠ 0 → r + α - j ≤ k) ∧
      Squarefree (altSumPoly (q + 1) (r + α - j) 0 α) := by
  have hq1 : (q + 1) * α = r + α - j := by rw [Nat.succ_mul]; omega
  have hmem : altSumPoly (q + 1) (r + α - j) 0 α ∈ apolarIdeal (normBinomial r s α) :=
    altSumPoly_mem_apolarIdeal (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhom : (altSumPoly (q + 1) (r + α - j) 0 α).IsHomogeneous (r + α - j) := by
    convert isHomogeneous_altSumPoly (N := q + 1) (A := r + α - j) (B := 0) (α := α)
      (by omega) using 1
  have hne : altSumPoly (q + 1) (r + α - j) 0 α ≠ 0 := altSumPoly_ne_zero hα
  set c : ℕ := r + α - s - j - 1
  have hsc : s + c = r + α - j - 1 := by omega
  have hall : ∀ m ≤ s + c,
      binaryMonomial ℂ m (s + c - m) ∈ apolarSpan (normBinomial r s α) :=
    forall_monomial_mem_apolarSpan_of_bounds hα hrs hr hj (by omega) (by omega) (fun _ ↦ by omega)
  have hmin : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
      h ∈ apolarIdeal (normBinomial r s α) → h.IsHomogeneous k → h ≠ 0 → r + α - j ≤ k :=
    fun _ _ hh hhk hh0 ↦ by
      have hle := succ_le_of_mem_apolarIdeal_of_forall_monomial_mem
        (isHomogeneous_normBinomial r s α) hall hh hhk hh0
      omega
  have hsq : Squarefree (altSumPoly (q + 1) (r + α - j) 0 α) :=
    squarefree_altSumPoly_zero_zero hα hq1
  exact ⟨hmem, hhom, hne, hmin, hsq⟩

/-- **Case (2.iv)** (`s < r + α`, `r + α - s ≤ j + 1`, where `r = q * α + j`, `j < α`):
`altSumPoly (q + 1) (r + α - j) (j + 1 - (r + α - s)) α` is a minimal-degree nonzero homogeneous
element of degree `s + 1` in `apolarIdeal (normBinomial r s α)`, and it is square-free iff
`j ≤ r + α - s`. -/
theorem binomial_case2iv_apolar {r s α q j : ℕ} (hα : 1 ≤ α) (hrs : r ≤ s) (hs : s < r + α)
    (hr : r = q * α + j) (hj : j < α) (h2iv : r + α - s ≤ j + 1) :
    altSumPoly (q + 1) (r + α - j) (j + 1 - (r + α - s)) α ∈
        apolarIdeal (normBinomial r s α) ∧
      (altSumPoly (q + 1) (r + α - j) (j + 1 - (r + α - s)) α).IsHomogeneous (s + 1) ∧
      altSumPoly (q + 1) (r + α - j) (j + 1 - (r + α - s)) α ≠ 0 ∧
      (∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
        h ∈ apolarIdeal (normBinomial r s α) → h.IsHomogeneous k → h ≠ 0 → s + 1 ≤ k) ∧
      (Squarefree (altSumPoly (q + 1) (r + α - j) (j + 1 - (r + α - s)) α) ↔
        j ≤ r + α - s) := by
  have hq1 : (q + 1) * α = r + α - j := by rw [Nat.succ_mul]; omega
  have hmem : altSumPoly (q + 1) (r + α - j) (j + 1 - (r + α - s)) α ∈
      apolarIdeal (normBinomial r s α) :=
    altSumPoly_mem_apolarIdeal (by omega) (by omega) (by omega) (by omega) (by omega)
  have hhom : (altSumPoly (q + 1) (r + α - j) (j + 1 - (r + α - s)) α).IsHomogeneous (s + 1) := by
    convert isHomogeneous_altSumPoly (N := q + 1) (A := r + α - j)
      (B := j + 1 - (r + α - s)) (α := α) (by omega) using 1
    omega
  have hne : altSumPoly (q + 1) (r + α - j) (j + 1 - (r + α - s)) α ≠ 0 :=
    altSumPoly_ne_zero hα
  have hall : ∀ m ≤ s,
      binaryMonomial ℂ m (s - m) ∈ apolarSpan (normBinomial r s α) := by
    simpa only [add_zero] using
      forall_monomial_mem_apolarSpan_of_bounds (c := 0) hα hrs hr hj (Nat.zero_le _)
        (by omega) (fun h0 ↦ absurd h0 (Nat.lt_irrefl 0))
  have hmin : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
      h ∈ apolarIdeal (normBinomial r s α) → h.IsHomogeneous k → h ≠ 0 → s + 1 ≤ k :=
    fun _ _ hh hhk hh0 ↦
      succ_le_of_mem_apolarIdeal_of_forall_monomial_mem (isHomogeneous_normBinomial r s α)
        hall hh hhk hh0
  have hsq_iff :
      Squarefree (altSumPoly (q + 1) (r + α - j) (j + 1 - (r + α - s)) α) ↔ j ≤ r + α - s := by
    constructor
    · intro hsq
      by_contra hgt
      have hB : 2 ≤ j + 1 - (r + α - s) := by omega
      exact not_squarefree_altSumPoly_of_two_le hB hsq
    · intro hle
      rcases (by omega : j + 1 = r + α - s ∨ j = r + α - s) with h0 | h1
      · have hB0 : j + 1 - (r + α - s) = 0 := by omega
        rw [hB0]
        exact squarefree_altSumPoly_zero_zero hα hq1
      · have hB1 : j + 1 - (r + α - s) = 1 := by omega
        rw [hB1, ← hq1, ← add_zero ((q + 1) * α)]
        refine squarefree_altSumPoly_of_rhs ?_
        simp only [pow_zero, pow_one, one_mul]
        exact squarefree_Y_mul_X_pow_add_C_mul_Y_pow (K := ℂ)
          (Nat.mul_pos (Nat.succ_pos _) (by omega))
          (pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero (α := ℂ))))
  exact ⟨hmem, hhom, hne, hmin, hsq_iff⟩

end FiveCases

end Papers.arxiv_2106_15658

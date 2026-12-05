module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Coordinate-free
   exponentials of general multivector (MV) in Cl(p,q) algebras for p+q=3", arXiv:2108.01371
   (v1), https://arxiv.org/abs/2108.01371. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2108_01371.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Topology.Algebra.CliffordAlgebra.Basic

/-!
# Unified 3D Clifford Exponential Engines and Signature Evaluations

Core algebraic and analytic decomposition engines shared across `Cl(0,3)`, `Cl(3,0)`, `Cl(1,2)`,
and `Cl(2,1)`: signature weight evaluations, basis anticommutation (`anticom`), involution
decompositions, exponential factorization along `a₀ + (ba + 𝒜) + a₁₂₃ I`, and the split (`I² = 1`)
and complex (`I² = -1`) exponential reduction theorems.

## Main declarations

* `realCliffordWeight_03`, `realCliffordWeight_30`, `realCliffordWeight_12`,
  `realCliffordWeight_21`: explicit signature weights for the four 3D Clifford algebras.
* `psI_mul_self_03`, `psI_mul_self_30`, `psI_mul_self_12`, `psI_mul_self_21`: pseudoscalar
  squares `I² = ±1`.
* `anticomm_basisVec`, `reverse_decompose`, `involute_decompose`, `star_decompose`: basis
  anticommutation and grade-involution decompositions from Sec. 2.
* `trivecWedgeCoeff`, `wedgeBV_eq_trivecWedgeCoeff`, `vecBivecPart_sq_eq`, `exp_decompose`:
  coordinate-free factorization of `NormedSpace.exp A`.
* `exp_split_psI`, `exp_split_psI_cosh_sinh`, `exp_split_vecBivecPart`, `exp_split_eq`: split
  (`I² = 1`) exponential engine covering `Cl(0,3)` and `Cl(2,1)`.
* `complexLift`, `exp_complexLift`, `exp_complex_psI`, `exp_complex_vecBivecPart_of_sq_eq_zero`,
  `exp_complex_vecBivecPart_of_sq_eq`: complex (`I² = -1`) exponential engine covering `Cl(3,0)`
  and `Cl(1,2)`.
* `cl30EquivCl12`, `isEmpty_cl03RingEquivCl12`, `isEmpty_cl03AlgEquivCl12`: explicit algebra
  isomorphism `Cl(3, 0) ≃ₐ[ℝ] Cl(1, 2)` and refutation of the claim `Cl(0, 3) ≅ Cl(1, 2)`.

## Source correspondence

* `exp3Brno.tex`, Sec. 1 (line 227), Sec. 2 (`anticom`, `mvA`, involutions), Sec. 4 (line 561),
  and core engines for Secs. 3–5.

## Formalization Notes

* Line 227 of `exp3Brno.tex` writes "Since algebras `Cl(0,3)` and `Cl(1,2)` are isomorphic, in
  Sec. 4 the exponentials in the both algebras are investigated simultaneously", whereas line 561
  correctly states that `Cl(3,0)` and `Cl(1,2)` are mutually isomorphic. Here `cl30EquivCl12`
  constructs `Cl(3,0) ≃ₐ[ℝ] Cl(1,2)` and `isEmpty_cl03RingEquivCl12` disproves `Cl(0,3) ≃+* Cl(1,2)`
  via central idempotents.
-/

public section

open CliffordAlgebra TauCeti
open scoped Nat Topology

namespace Papers.arxiv_2108_01371

section SignaturesAndDecompositions

variable {p q : ℕ}

/-- Explicit signature weights for `Cl(0, 3)`: every basis square is `-1`. -/
theorem realCliffordWeight_03 (h03 : (0 + 3 : ℕ) = 3 := rfl) (k : Fin 3) :
    realCliffordWeight 0 3 (idx3 h03 k) = -1 :=
  realCliffordWeight_of_le (Nat.zero_le _)

/-- Explicit signature weights for `Cl(3, 0)`: every basis square is `+1`. -/
theorem realCliffordWeight_30 (h30 : (3 + 0 : ℕ) = 3 := rfl) (k : Fin 3) :
    realCliffordWeight 3 0 (idx3 h30 k) = 1 :=
  realCliffordWeight_of_lt (by rw [idx3_def]; exact k.isLt)

/-- Explicit signature weights for `Cl(1, 2)`: `w₀ = 1`, `w₁ = w₂ = -1`. -/
@[simp]
theorem realCliffordWeight_12 (h12 : (1 + 2 : ℕ) = 3 := rfl) (k : Fin 3) :
    realCliffordWeight 1 2 (idx3 h12 k) = if k = 0 then 1 else -1 := by
  fin_cases k
  · simp [idx3_def, realCliffordWeight_of_lt]
  · simp [idx3_def, realCliffordWeight_of_le]
  · simp [idx3_def, realCliffordWeight_of_le]

/-- Explicit signature weights for `Cl(2, 1)`: `w₀ = w₁ = 1`, `w₂ = -1`. -/
@[simp]
theorem realCliffordWeight_21 (h21 : (2 + 1 : ℕ) = 3 := rfl) (k : Fin 3) :
    realCliffordWeight 2 1 (idx3 h21 k) = if k = 2 then -1 else 1 := by
  fin_cases k
  · simp [idx3_def, realCliffordWeight_of_lt]
  · simp [idx3_def, realCliffordWeight_of_lt]
  · simp [idx3_def, realCliffordWeight_of_le]

@[simp]
theorem psI_mul_self_03 (h03 : (0 + 3 : ℕ) = 3 := rfl) : psI h03 * psI h03 = 1 := by
  rw [psI_mul_self, realCliffordWeight_03, realCliffordWeight_03, realCliffordWeight_03]
  norm_num

@[simp]
theorem psI_mul_self_30 (h30 : (3 + 0 : ℕ) = 3 := rfl) : psI h30 * psI h30 = -1 := by
  rw [psI_mul_self, realCliffordWeight_30, realCliffordWeight_30, realCliffordWeight_30]
  norm_num

@[simp]
theorem psI_mul_self_12 (h12 : (1 + 2 : ℕ) = 3 := rfl) : psI h12 * psI h12 = -1 := by
  rw [psI_mul_self, realCliffordWeight_12, realCliffordWeight_12, realCliffordWeight_12]
  norm_num

@[simp]
theorem psI_mul_self_21 (h21 : (2 + 1 : ℕ) = 3 := rfl) : psI h21 * psI h21 = 1 := by
  rw [psI_mul_self, realCliffordWeight_21, realCliffordWeight_21, realCliffordWeight_21]
  norm_num

/-- Basis anticommutation relation `e_j e_k + e_k e_j = 2 δ_{jk} w_j` (Eq. `anticom`). -/
theorem anticomm_basisVec (hpq : p + q = 3) (j k : Fin 3) :
    basisVec hpq j * basisVec hpq k + basisVec hpq k * basisVec hpq j =
      if j = k then algebraMap ℝ _ (2 * realCliffordWeight p q (idx3 hpq j)) else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), basisVec_mul_self, ← two_mul, map_mul,
      map_ofNat]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim), basisVec_mul_comm_neg hpq hjk,
      neg_add_cancel]

/-- Reversion decomposition `reverse A = a₀ + ba - 𝒜 - a₁₂₃ I`. -/
theorem reverse_decompose (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    reverse A = algebraMap ℝ _ (scalarCoeff p q A) + vecPart hpq A - bivecPart hpq A -
      trivecCoeff hpq A • psI hpq := by
  conv_lhs => rw [decompose_eq hpq A]
  simp only [map_add, map_smul, reverse.commutes, reverse_vecPart, reverse_bivecPart,
    reverse_psI, smul_neg]
  abel

/-- Grade-involution decomposition `involute A = a₀ - ba + 𝒜 - a₁₂₃ I`. -/
theorem involute_decompose (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    involute A = algebraMap ℝ _ (scalarCoeff p q A) - vecPart hpq A + bivecPart hpq A -
      trivecCoeff hpq A • psI hpq := by
  conv_lhs => rw [decompose_eq hpq A]
  simp only [map_add, map_smul, AlgHom.commutes, involute_vecPart, involute_bivecPart,
    involute_psI, smul_neg]
  abel

/-- Clifford-conjugate decomposition `star A = a₀ - ba - 𝒜 + a₁₂₃ I`. -/
theorem star_decompose (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    star A = algebraMap ℝ _ (scalarCoeff p q A) - vecPart hpq A - bivecPart hpq A +
      trivecCoeff hpq A • psI hpq := by
  conv_lhs => rw [decompose_eq hpq A]
  simp only [star_add, CliffordAlgebra.star_smul, star_vecPart, star_bivecPart, star_psI,
    Algebra.algebraMap_eq_smul_one, star_one]
  abel

/-- Scalar coefficient of `ba ∧ 𝒜` along `I = psI hpq`:
`a₁ a₂₃ - a₂ a₁₃ + a₃ a₁₂`. -/
noncomputable def trivecWedgeCoeff (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) : ℝ :=
  vecCoeff hpq 0 A * bivecCoord₂₃ hpq A - vecCoeff hpq 1 A * bivecCoord₁₃ hpq A +
    vecCoeff hpq 2 A * bivecCoord₁₂ hpq A

theorem trivecWedgeCoeff_def (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    trivecWedgeCoeff hpq A =
      vecCoeff hpq 0 A * bivecCoord₂₃ hpq A - vecCoeff hpq 1 A * bivecCoord₁₃ hpq A +
        vecCoeff hpq 2 A * bivecCoord₁₂ hpq A := (rfl)

/-- Express `wedgeBV ba 𝒜` as a scalar multiple of `psI hpq`. -/
theorem wedgeBV_eq_trivecWedgeCoeff (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    wedgeBV (vecPart hpq A) (bivecPart hpq A) = trivecWedgeCoeff hpq A • psI hpq := by
  rw [trivecWedgeCoeff_def, wedgeBV_vecPart_bivecPart]

/-- Explicit scalar + pseudoscalar expansion of `(ba + 𝒜)²`. -/
theorem vecBivecPart_sq_eq (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    vecBivecPart hpq A * vecBivecPart hpq A =
      algebraMap ℝ _ (dotScalar p q (vecPart hpq A) (vecPart hpq A) +
        dotScalar p q (bivecPart hpq A) (bivecPart hpq A)) +
        (2 * trivecWedgeCoeff hpq A) • psI hpq := by
  rw [vecBivecPart_mul_self, wedgeBV_eq_trivecWedgeCoeff, smul_smul]

/-- Central factorization of the exponential of a general 3D multivector:
`exp(A) = exp(a₀) • (exp(a₁₂₃ I) * exp(ba + 𝒜))`. -/
theorem exp_decompose (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    NormedSpace.exp A =
      Real.exp (scalarCoeff p q A) •
        (NormedSpace.exp (trivecCoeff hpq A • psI hpq) *
          NormedSpace.exp (vecBivecPart hpq A)) := by
  let +nondep : NormedAlgebra ℚ (CliffordAlgebra (realCliffordForm p q)) :=
    .restrictScalars ℚ ℝ _
  set a0 := algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) (scalarCoeff p q A)
  set X := vecBivecPart hpq A
  set aI := trivecCoeff hpq A • psI hpq
  have hdec : A = a0 + (aI + X) := by
    dsimp only [a0, X, aI]
    rw [vecBivecPart_def]
    conv_lhs => rw [decompose_eq hpq A]
    abel
  have hc1 : Commute a0 (aI + X) := Algebra.commutes _ _
  have hc2 : Commute aI X := (commute_psI hpq X).smul_left _
  conv_lhs => rw [hdec]
  rw [NormedSpace.exp_add_of_commute hc1, NormedSpace.exp_add_of_commute hc2]
  have ha0 : NormedSpace.exp a0 = Real.exp (scalarCoeff p q A) •
      (1 : CliffordAlgebra (realCliffordForm p q)) := by
    rw [show a0 = scalarCoeff p q A • (1 : CliffordAlgebra (realCliffordForm p q)) by
      rw [← Algebra.algebraMap_eq_smul_one]]
    exact NormedSpace.exp_real_smul_one _
  rw [ha0, smul_mul_assoc, one_mul]

end SignaturesAndDecompositions

section SplitEngine

private theorem split_idem_props {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {I : 𝔸} (hI : I * I = 1) :
    let eP := (1 / 2 : ℝ) • (1 + I)
    let eM := (1 / 2 : ℝ) • (1 - I)
    eP + eM = 1 ∧ eP * eP = eP ∧ eM * eM = eM ∧ eP * eM = 0 ∧ eM * eP = 0 ∧
      I * eP = eP ∧ eP * I = eP ∧ I * eM = -eM ∧ eM * I = -eM := by
  intro eP eM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [eP, eM]
    rw [← smul_add]
    have hsum : (1 + I) + (1 - I) = (2 : ℝ) • (1 : 𝔸) := by rw [two_smul]; abel
    rw [hsum, smul_smul]; norm_num
  · dsimp only [eP]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul : (1 + I) * (1 + I) = (2 : ℝ) • (1 + I) := by
      calc (1 + I) * (1 + I) = 1 + I + I + I * I := by noncomm_ring
        _ = (2 : ℝ) • (1 + I) := by rw [hI, two_smul]; abel
    rw [hmul, smul_smul]; norm_num
  · dsimp only [eM]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul : (1 - I) * (1 - I) = (2 : ℝ) • (1 - I) := by
      calc (1 - I) * (1 - I) = 1 - I - I + I * I := by noncomm_ring
        _ = (2 : ℝ) • (1 - I) := by rw [hI, two_smul]; abel
    rw [hmul, smul_smul]; norm_num
  · dsimp only [eP, eM]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul : (1 + I) * (1 - I) = 0 := by
      calc (1 + I) * (1 - I) = 1 - I * I := by noncomm_ring
        _ = 0 := by rw [hI, sub_self]
    rw [hmul, smul_zero]
  · dsimp only [eP, eM]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hmul : (1 - I) * (1 + I) = 0 := by
      calc (1 - I) * (1 + I) = 1 - I * I := by noncomm_ring
        _ = 0 := by rw [hI, sub_self]
    rw [hmul, smul_zero]
  · dsimp only [eP]
    rw [mul_smul_comm, mul_add, mul_one, hI, add_comm]
  · dsimp only [eP]
    rw [smul_mul_assoc, add_mul, one_mul, hI, add_comm]
  · dsimp only [eM]
    rw [mul_smul_comm, mul_sub, mul_one, hI, ← neg_sub, smul_neg]
  · dsimp only [eM]
    rw [smul_mul_assoc, sub_mul, one_mul, hI, ← neg_sub, smul_neg]

private theorem hasSum_real_exp (r : ℝ) :
    HasSum (fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) r
  rw [← Real.exp_eq_exp_ℝ] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [smul_eq_mul, inv_mul_eq_div]

private theorem split_idem_exp_gen {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (e X : 𝔸) (c : ℝ) (hxx : e * (X * X) = (-c) • e) :
    e * NormedSpace.exp X = co c • e + si c • (e * X) := by
  have heven : ∀ n : ℕ, e * X ^ (2 * n) = (-c) ^ n • e := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.mul_succ, pow_add, ← mul_assoc, ih, smul_mul_assoc, sq, hxx, smul_smul, ← pow_succ]
  have hodd : ∀ n : ℕ, e * X ^ (2 * n + 1) = (-c) ^ n • (e * X) := by
    intro n
    rw [pow_succ, ← mul_assoc, heven n, smul_mul_assoc]
  have hs1 : HasSum (fun n : ℕ ↦ (((2 * n).factorial : ℝ)⁻¹) • (e * X ^ (2 * n)))
      (co c • e) := by
    have hco := (hasSum_co c).smul_const e
    refine hco.congr_fun fun n ↦ ?_
    rw [heven n, smul_smul, div_eq_inv_mul, mul_comm]
  have hs2 : HasSum (fun n : ℕ ↦ (((2 * n + 1).factorial : ℝ)⁻¹) • (e * X ^ (2 * n + 1)))
      (si c • (e * X)) := by
    have hsi := (hasSum_si c).smul_const (e * X)
    refine hsi.congr_fun fun n ↦ ?_
    rw [hodd n, smul_smul, div_eq_inv_mul, mul_comm]
  have hs := HasSum.even_add_odd
    (f := fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (e * X ^ k)) hs1 hs2
  have hexp : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (e * X ^ k))
      (e * NormedSpace.exp X) := by
    let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    have hx := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X).mul_left e
    refine hx.congr_fun fun k ↦ ?_
    exact (mul_smul_comm _ _ _).symm
  exact hexp.unique hs

private theorem exp_split_psI_gen {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] {I : 𝔸} (hI : I * I = 1) (r : ℝ) :
    NormedSpace.exp (r • I) =
      (1 / 2 : ℝ) • (Real.exp r • (1 + I) + Real.exp (-r) • (1 - I)) := by
  obtain ⟨hsum, heP, heM, hePM, heMP, _, _, _, _⟩ := split_idem_props hI
  set eP := (1 / 2 : ℝ) • (1 + I)
  set eM := (1 / 2 : ℝ) • (1 - I)
  have hmul : ∀ a b c d : ℝ,
      (a • eP + b • eM) * (c • eP + d • eM) = (a * c) • eP + (b * d) • eM := by
    intro a b c d
    rw [add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, heP, heM, hePM, heMP, smul_zero,
      add_zero, zero_add]
    rw [mul_comm c a, mul_comm d b]
  have hrI : r • I = r • eP + (-r) • eM := by
    have h1 : I = eP - eM := by
      dsimp only [eP, eM]
      rw [← smul_sub, show (1 + I) - (1 - I) = (2 : ℝ) • I by rw [two_smul]; abel, smul_smul]
      norm_num
    rw [h1, smul_sub, neg_smul, sub_eq_add_neg]
  have hpow : ∀ n : ℕ, (r • I) ^ n = r ^ n • eP + (-r) ^ n • eM := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, pow_zero, one_smul, one_smul, hsum]
    | succ n ih =>
        rw [pow_succ, ih, hrI, hmul, ← pow_succ, ← pow_succ]
  have hs : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (r • I) ^ n)
      (Real.exp r • eP + Real.exp (-r) • eM) := by
    have h1 := (hasSum_real_exp r).smul_const eP
    have h2 := (hasSum_real_exp (-r)).smul_const eM
    refine (h1.add h2).congr_fun fun n ↦ ?_
    rw [hpow n, smul_add]
    congr 1
    · rw [smul_smul ((n.factorial : ℝ)⁻¹) (r ^ n) eP, div_eq_inv_mul]
    · rw [smul_smul ((n.factorial : ℝ)⁻¹) ((-r) ^ n) eM, div_eq_inv_mul]
  have hexp : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (r • I) ^ n)
      (NormedSpace.exp (r • I)) := by
    let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    exact NormedSpace.exp_series_hasSum_exp' (r • I)
  rw [hexp.unique hs]
  dsimp only [eP, eM]
  rw [smul_comm (Real.exp r), smul_comm (Real.exp (-r)), ← smul_add]

variable {p q : ℕ}

/-- Split-pseudoscalar exponential in `(1 ± I)` idempotent form (`I² = 1`). -/
theorem exp_split_psI (hpq : p + q = 3) (hI : psI hpq * psI hpq = 1) (r : ℝ) :
    NormedSpace.exp (r • psI hpq) =
      (1 / 2 : ℝ) •
        (Real.exp r • (1 + psI hpq) + Real.exp (-r) • (1 - psI hpq)) :=
  exp_split_psI_gen hI r

/-- Hyperbolic form `cosh r + I sinh r` of `exp (r • I)` when `I² = 1`. -/
theorem exp_split_psI_cosh_sinh (hpq : p + q = 3) (hI : psI hpq * psI hpq = 1) (r : ℝ) :
    NormedSpace.exp (r • psI hpq) = Real.cosh r • 1 + Real.sinh r • psI hpq := by
  rw [exp_split_psI hpq hI r, Real.cosh_eq, Real.sinh_eq]
  simp only [smul_add, smul_sub, smul_smul]
  have h1 : ((1 / 2 : ℝ) * Real.exp r) • (1 : CliffordAlgebra (realCliffordForm p q)) +
      ((1 / 2 : ℝ) * Real.exp r) • psI hpq +
      (((1 / 2 : ℝ) * Real.exp (-r)) • (1 : CliffordAlgebra (realCliffordForm p q)) -
        ((1 / 2 : ℝ) * Real.exp (-r)) • psI hpq) =
      ((1 / 2 : ℝ) * Real.exp r + (1 / 2 : ℝ) * Real.exp (-r)) • (1 : _) +
        ((1 / 2 : ℝ) * Real.exp r - (1 / 2 : ℝ) * Real.exp (-r)) • psI hpq := by
    rw [add_smul, sub_smul]
    abel
  rw [h1]
  congr 2 <;> ring

/-- Split exponential of `ba + 𝒜` in `Cl(p, q)` when `I² = 1` (covering `Cl(0,3)` and `Cl(2,1)`).
Valid identically even at null parameters `c₊ = 0` or `c₋ = 0`. -/
theorem exp_split_vecBivecPart (hpq : p + q = 3) (hI : psI hpq * psI hpq = 1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    let X := vecBivecPart hpq A
    let u := dotScalar p q (vecPart hpq A) (vecPart hpq A) +
      dotScalar p q (bivecPart hpq A) (bivecPart hpq A)
    let w := trivecWedgeCoeff hpq A
    let cP := -u - 2 * w
    let cM := -u + 2 * w
    NormedSpace.exp X =
      (1 / 2 : ℝ) •
        ((1 + psI hpq) * (co cP • 1 + si cP • X) +
          (1 - psI hpq) * (co cM • 1 + si cM • X)) := by
  intro X u w cP cM
  set I := psI hpq
  set eP := (1 / 2 : ℝ) • (1 + I)
  set eM := (1 / 2 : ℝ) • (1 - I)
  obtain ⟨hsum, _, _, _, _, _, hePI, _, heMI⟩ := split_idem_props hI
  have hsq : X * X = u • (1 : CliffordAlgebra (realCliffordForm p q)) + (2 * w) • I := by
    dsimp only [X, u, w]
    rw [vecBivecPart_sq_eq, Algebra.algebraMap_eq_smul_one]
  have heP_sq : eP * (X * X) = (-cP) • eP := by
    rw [hsq, mul_add, mul_smul_comm, mul_smul_comm, mul_one, hePI, ← add_smul]
    congr 1
    dsimp only [cP]
    ring
  have heM_sq : eM * (X * X) = (-cM) • eM := by
    rw [hsq, mul_add, mul_smul_comm, mul_smul_comm, mul_one, heMI, smul_neg, ← sub_eq_add_neg,
      ← sub_smul]
    congr 1
    dsimp only [cM]
    ring
  have hp := split_idem_exp_gen eP X cP heP_sq
  have hm := split_idem_exp_gen eM X cM heM_sq
  have hsum_exp : NormedSpace.exp X = eP * NormedSpace.exp X + eM * NormedSpace.exp X := by
    rw [← add_mul, hsum, one_mul]
  rw [hsum_exp, hp, hm]
  have hc1 : eP * (co cP • 1 + si cP • X) = co cP • eP + si cP • (eP * X) := by
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one]
  have hc2 : eM * (co cM • 1 + si cM • X) = co cM • eM + si cM • (eM * X) := by
    rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one]
  rw [← hc1, ← hc2]
  dsimp only [eP, eM]
  rw [smul_mul_assoc, smul_mul_assoc, ← smul_add]

/-- Master coordinate-free split-pseudoscalar exponential formula (`I² = 1`), covering all
generic and boundary/null cases in `Cl(0, 3)` and `Cl(2, 1)`. -/
theorem exp_split_eq (hpq : p + q = 3) (hI : psI hpq * psI hpq = 1)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    let X := vecBivecPart hpq A
    let u := dotScalar p q (vecPart hpq A) (vecPart hpq A) +
      dotScalar p q (bivecPart hpq A) (bivecPart hpq A)
    let w := trivecWedgeCoeff hpq A
    let cP := -u - 2 * w
    let cM := -u + 2 * w
    NormedSpace.exp A =
      (1 / 2 : ℝ) • Real.exp (scalarCoeff p q A) •
        ((Real.exp (trivecCoeff hpq A) • (1 + psI hpq)) * (co cP • 1 + si cP • X) +
          (Real.exp (-trivecCoeff hpq A) • (1 - psI hpq)) * (co cM • 1 + si cM • X)) := by
  intro X u w cP cM
  set I := psI hpq
  set eP := (1 / 2 : ℝ) • (1 + I)
  set eM := (1 / 2 : ℝ) • (1 - I)
  obtain ⟨_, heP, heM, hePM, heMP, _, _, _, _⟩ := split_idem_props hI
  rw [exp_decompose hpq A, exp_split_psI hpq hI (trivecCoeff hpq A),
    exp_split_vecBivecPart hpq hI A]
  set YP := co cP • 1 + si cP • X
  set YM := co cM • 1 + si cM • X
  have h1 : (1 / 2 : ℝ) • (Real.exp (trivecCoeff hpq A) • (1 + I) +
      Real.exp (-trivecCoeff hpq A) • (1 - I)) =
      Real.exp (trivecCoeff hpq A) • eP + Real.exp (-trivecCoeff hpq A) • eM := by
    dsimp only [eP, eM]
    rw [smul_add, smul_comm (1 / 2 : ℝ), smul_comm (1 / 2 : ℝ)]
  have h2 : (1 / 2 : ℝ) • ((1 + I) * YP + (1 - I) * YM) = eP * YP + eM * YM := by
    dsimp only [eP, eM]
    rw [smul_add, smul_mul_assoc, smul_mul_assoc]
  have hmul : ∀ a b : ℝ, ∀ uP uM : CliffordAlgebra (realCliffordForm p q),
      (a • eP + b • eM) * (eP * uP + eM * uM) = a • (eP * uP) + b • (eM * uM) := by
    intro a b uP uM
    rw [add_mul, mul_add, mul_add, smul_mul_assoc a eP, smul_mul_assoc a eP,
      smul_mul_assoc b eM, smul_mul_assoc b eM,
      ← mul_assoc eP eP, ← mul_assoc eM eM, ← mul_assoc eP eM, ← mul_assoc eM eP,
      heP, heM, hePM, heMP, zero_mul, zero_mul, smul_zero, smul_zero, add_zero, zero_add]
  change Real.exp (scalarCoeff p q A) •
      ((1 / 2 : ℝ) • (Real.exp (trivecCoeff hpq A) • (1 + I) +
        Real.exp (-trivecCoeff hpq A) • (1 - I)) *
        ((1 / 2 : ℝ) • ((1 + I) * YP + (1 - I) * YM))) = _
  rw [h1, h2, hmul]
  dsimp only [eP, eM]
  simp only [smul_mul_assoc, smul_comm (Real.exp (trivecCoeff hpq A)) (1 / 2 : ℝ),
    smul_comm (Real.exp (-trivecCoeff hpq A)) (1 / 2 : ℝ), ← smul_add,
    smul_comm (Real.exp (scalarCoeff p q A)) (1 / 2 : ℝ)]

end SplitEngine

section ComplexEngine

variable {p q : ℕ}

/-- Canonical `ℝ`-algebra embedding `ℂ →ₐ[ℝ] Cl(p, q)` sending `i ↦ psI hpq` when `I² = -1`. -/
noncomputable def complexLift (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1) :
    ℂ →ₐ[ℝ] CliffordAlgebra (realCliffordForm p q) where
  toFun z := z.re • (1 : CliffordAlgebra (realCliffordForm p q)) + z.im • psI hpq
  map_one' := by simp
  map_mul' z w := by
    simp only [Complex.mul_re, Complex.mul_im, sub_smul, add_smul, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hI, smul_neg, smul_add, smul_smul]
    rw [show z.re * w.re = w.re * z.re by ring, show z.im * w.im = w.im * z.im by ring,
      show z.re * w.im = w.im * z.re by ring, show z.im * w.re = w.re * z.im by ring]
    abel
  map_zero' := by simp
  map_add' z w := by simp only [Complex.add_re, Complex.add_im, add_smul]; abel
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

theorem complexLift_def (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1) :
    ⇑(complexLift hpq hI) = fun z ↦ z.re • (1 : CliffordAlgebra (realCliffordForm p q)) +
      z.im • psI hpq := (rfl)

@[simp]
theorem complexLift_apply (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1) (z : ℂ) :
    complexLift hpq hI z = z.re • (1 : CliffordAlgebra (realCliffordForm p q)) +
      z.im • psI hpq := (rfl)

theorem complexLift_ofReal (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1) (r : ℝ) :
    complexLift hpq hI (r : ℂ) = algebraMap ℝ _ r := by
  simp [Algebra.algebraMap_eq_smul_one]

theorem complexLift_I (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1) :
    complexLift hpq hI Complex.I = psI hpq := by
  simp

theorem continuous_complexLift (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1) :
    Continuous (complexLift hpq hI) := by
  have hfun : ⇑(complexLift hpq hI) = fun z : ℂ ↦
      z.re • (1 : CliffordAlgebra (realCliffordForm p q)) + z.im • psI hpq :=
    complexLift_def hpq hI
  rw [hfun]
  exact (Complex.continuous_re.smul
    (continuous_const : Continuous (fun _ : ℂ ↦
      (1 : CliffordAlgebra (realCliffordForm p q))))).add
    (Complex.continuous_im.smul
      (continuous_const : Continuous (fun _ : ℂ ↦ psI hpq)))

/-- `NormedSpace.exp` intertwines `complexLift` with `Complex.exp`. -/
theorem exp_complexLift (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1) (z : ℂ) :
    NormedSpace.exp (complexLift hpq hI z) = complexLift hpq hI (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.map_exp (complexLift hpq hI).toRingHom
    (continuous_complexLift hpq hI) z).symm

/-- Circular form `cos r + I sin r` of `exp (r • I)` when `I² = -1`. -/
theorem exp_complex_psI (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1) (r : ℝ) :
    NormedSpace.exp (r • psI hpq) = Real.cos r • 1 + Real.sin r • psI hpq := by
  have harg : r • psI hpq = complexLift hpq hI ((r : ℂ) * Complex.I) := by
    simp
  rw [harg, exp_complexLift, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_im]

private theorem exp_nilpotent_sq_zero {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (X : 𝔸) (hsq : X * X = 0) : NormedSpace.exp X = 1 + X := by
  have hpow : ∀ n : ℕ, 2 ≤ n → X ^ n = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_add, sq, hsq, mul_zero]
  have hs : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • X ^ n) (1 + X) := by
    have hf : HasSum (fun n : ({0, 1} : Finset ℕ) ↦ ((n.1.factorial : ℝ)⁻¹) • X ^ n.1)
        (∑ n ∈ ({0, 1} : Finset ℕ), ((n.factorial : ℝ)⁻¹) • X ^ n) :=
      hasSum_fintype _
    rw [Finset.sum_pair (by decide)] at hf
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
      pow_zero, pow_one] at hf
    refine (hasSum_subtype_iff_of_support_subset (s := ({0, 1} : Finset ℕ)) ?_).mp hf
    intro n hn
    simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at hn ⊢
    by_contra hnot
    push Not at hnot
    exact hn (by rw [hpow n (by omega), smul_zero])
  have hexp : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • X ^ n) (NormedSpace.exp X) := by
    let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  exact hexp.unique hs

/-- Nilpotent exponential `exp (ba + 𝒜) = 1 + ba + 𝒜` when `(ba + 𝒜)² = 0` (`I² = -1`). -/
theorem exp_complex_vecBivecPart_of_sq_eq_zero (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q))
    (hsq : vecBivecPart hpq A * vecBivecPart hpq A = 0) :
    NormedSpace.exp (vecBivecPart hpq A) = 1 + vecBivecPart hpq A :=
  exp_nilpotent_sq_zero _ hsq

private theorem exp_complex_alg_sq_gen {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (L : ℂ →L[ℝ] 𝔸) (f : ℂ →ₐ[ℝ] 𝔸) (hL : ∀ w : ℂ, L w = f w)
    (X : 𝔸) {z : ℂ} (hz : z ≠ 0) (hsq : X * X = f (z ^ 2)) :
    NormedSpace.exp X = f (Complex.cosh z) + f (Complex.sinh z / z) * X := by
  have heven : ∀ n : ℕ, X ^ (2 * n) = f (z ^ (2 * n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Nat.mul_succ, pow_add, ih, pow_add, map_mul, sq (a := X), hsq]
  have hodd : ∀ n : ℕ, X ^ (2 * n + 1) = f (z ^ (2 * n + 1) / z) * X := by
    intro n
    have hzpow : z ^ (2 * n + 1) / z = z ^ (2 * n) := by
      rw [pow_succ, mul_div_cancel_right₀ _ hz]
    rw [pow_succ, heven n, hzpow]
  have hs1 : HasSum (fun n : ℕ ↦ (((2 * n).factorial : ℝ)⁻¹) • X ^ (2 * n))
      (f (Complex.cosh z)) := by
    rw [← hL (Complex.cosh z)]
    have hcos := L.hasSum (Complex.hasSum_cosh z)
    refine hcos.congr_fun fun n ↦ ?_
    rw [hL, heven n]
    have hterm : z ^ (2 * n) / ((2 * n).factorial : ℂ) =
        (((2 * n).factorial : ℝ)⁻¹) • z ^ (2 * n) := by
      rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]
    rw [hterm, map_smul]
  have hs2 : HasSum (fun n : ℕ ↦ (((2 * n + 1).factorial : ℝ)⁻¹) • X ^ (2 * n + 1))
      (f (Complex.sinh z / z) * X) := by
    rw [← hL (Complex.sinh z / z)]
    have hsinh := (L.hasSum ((Complex.hasSum_sinh z).div_const z)).mul_right X
    refine hsinh.congr_fun fun n ↦ ?_
    rw [hL]
    have hterm : z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) / z =
        (((2 * n + 1).factorial : ℝ)⁻¹) • (z ^ (2 * n + 1) / z) := by
      rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_right_comm,
        div_eq_mul_inv, mul_comm]
    rw [hterm, map_smul, smul_mul_assoc, hodd n]
  have hs := HasSum.even_add_odd
    (f := fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • X ^ k) hs1 hs2
  have hexp : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • X ^ k) (NormedSpace.exp X) := by
    let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X
  exact hexp.unique hs

/-- Complex-parameter exponential reduction `exp (ba + 𝒜) = φ(cosh z) + φ(sinh z / z) * (ba + 𝒜)`
whenever `(ba + 𝒜)² = φ(z²)` and `z ≠ 0` (`I² = -1`). -/
theorem exp_complex_vecBivecPart_of_sq_eq (hpq : p + q = 3) (hI : psI hpq * psI hpq = -1)
    (A : CliffordAlgebra (realCliffordForm p q)) {z : ℂ} (hz : z ≠ 0)
    (hsq : vecBivecPart hpq A * vecBivecPart hpq A = complexLift hpq hI (z ^ 2)) :
    NormedSpace.exp (vecBivecPart hpq A) =
      complexLift hpq hI (Complex.cosh z) +
        complexLift hpq hI (Complex.sinh z / z) * vecBivecPart hpq A :=
  exp_complex_alg_sq_gen
    { toLinearMap := (complexLift hpq hI).toLinearMap
      cont := continuous_complexLift hpq hI }
    (complexLift hpq hI) (fun _ ↦ rfl) (vecBivecPart hpq A) hz hsq

end ComplexEngine

section IsomorphismsAndNonIsomorphism

private theorem fin3_vec_eq {p q : ℕ} (hpq : p + q = 3) (v : Fin (p + q) → ℝ) :
    v = v (idx3 hpq 0) • Pi.single (idx3 hpq 0) 1 +
      v (idx3 hpq 1) • Pi.single (idx3 hpq 1) 1 +
      v (idx3 hpq 2) • Pi.single (idx3 hpq 2) 1 := by
  ext i
  obtain ⟨k, rfl⟩ : ∃ k : Fin 3, i = idx3 hpq k :=
    ⟨⟨i.val, by omega⟩, Fin.ext (by simp [idx3_def])⟩
  fin_cases k <;> simp [(idx3_injective hpq).eq_iff]

private theorem sum_fin_idx3 {M : Type*} [AddCommMonoid M] {p q : ℕ} (hpq : p + q = 3)
    (f : Fin (p + q) → M) :
    ∑ i : Fin (p + q), f i = f (idx3 hpq 0) + f (idx3 hpq 1) + f (idx3 hpq 2) := by
  let e : Fin 3 ≃ Fin (p + q) :=
    ⟨fun k ↦ idx3 hpq k, fun i ↦ ⟨i.val, by omega⟩,
      fun k ↦ Fin.ext (by simp [idx3_def]), fun i ↦ Fin.ext (by simp [idx3_def])⟩
  have he : ∑ i : Fin (p + q), f i = ∑ k : Fin 3, f (idx3 hpq k) := (e.sum_comp f).symm
  rw [he, Fin.sum_univ_three, add_assoc]

private theorem e₁_anticomm_e₁₂ {p q : ℕ} (hpq : p + q = 3) :
    e₁ hpq * e₁₂ hpq + e₁₂ hpq * e₁ hpq = 0 := by
  have h12 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 1)
  rw [e₁₂_def, e₁_def, e₂_def]
  calc basisVec hpq 0 * (basisVec hpq 0 * basisVec hpq 1) +
        basisVec hpq 0 * basisVec hpq 1 * basisVec hpq 0
      = basisVec hpq 0 * basisVec hpq 0 * basisVec hpq 1 +
          basisVec hpq 0 * (basisVec hpq 1 * basisVec hpq 0) := by noncomm_ring
    _ = 0 := by rw [← neg_eq_iff_eq_neg.mpr h12]; noncomm_ring

private theorem e₁_anticomm_e₁₃ {p q : ℕ} (hpq : p + q = 3) :
    e₁ hpq * e₁₃ hpq + e₁₃ hpq * e₁ hpq = 0 := by
  have h13 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 2)
  rw [e₁₃_def, e₁_def, e₃_def]
  calc basisVec hpq 0 * (basisVec hpq 0 * basisVec hpq 2) +
        basisVec hpq 0 * basisVec hpq 2 * basisVec hpq 0
      = basisVec hpq 0 * basisVec hpq 0 * basisVec hpq 2 +
          basisVec hpq 0 * (basisVec hpq 2 * basisVec hpq 0) := by noncomm_ring
    _ = 0 := by rw [← neg_eq_iff_eq_neg.mpr h13]; noncomm_ring

private theorem e₁₂_anticomm_e₁₃ {p q : ℕ} (hpq : p + q = 3) :
    e₁₂ hpq * e₁₃ hpq + e₁₃ hpq * e₁₂ hpq = 0 := by
  have h12 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 1)
  have h13 := basisVec_mul_comm_neg hpq (by decide : (0 : Fin 3) ≠ 2)
  have h23 := basisVec_mul_comm_neg hpq (by decide : (1 : Fin 3) ≠ 2)
  rw [e₁₂_def, e₁₃_def, e₁_def, e₂_def, e₃_def]
  calc basisVec hpq 0 * basisVec hpq 1 * (basisVec hpq 0 * basisVec hpq 2) +
        basisVec hpq 0 * basisVec hpq 2 * (basisVec hpq 0 * basisVec hpq 1)
      = basisVec hpq 0 * (basisVec hpq 1 * basisVec hpq 0) * basisVec hpq 2 +
          basisVec hpq 0 * (basisVec hpq 2 * basisVec hpq 0) * basisVec hpq 1 := by noncomm_ring
    _ = -(basisVec hpq 0 * basisVec hpq 0 * (basisVec hpq 1 * basisVec hpq 2 +
          basisVec hpq 2 * basisVec hpq 1)) := by
        rw [← neg_eq_iff_eq_neg.mpr h12, ← neg_eq_iff_eq_neg.mpr h13]; noncomm_ring
    _ = 0 := by rw [h23, neg_add_cancel, mul_zero, neg_zero]

private theorem lin_e₁_e₁₂_e₁₃_sq {p q : ℕ} (hpq : p + q = 3) (c0 c1 c2 : ℝ) :
    let x := c0 • e₁ hpq + c1 • e₁₂ hpq + c2 • e₁₃ hpq
    x * x = algebraMap ℝ _ (realCliffordWeight p q (idx3 hpq 0) * c0 ^ 2 -
      realCliffordWeight p q (idx3 hpq 0) * realCliffordWeight p q (idx3 hpq 1) * c1 ^ 2 -
      realCliffordWeight p q (idx3 hpq 0) * realCliffordWeight p q (idx3 hpq 2) * c2 ^ 2) := by
  intro x
  have h1 : e₁ hpq * e₁ hpq = algebraMap ℝ _ (realCliffordWeight p q (idx3 hpq 0)) := by
    rw [e₁_def, basisVec_mul_self]
  have h2 : e₁₂ hpq * e₁₂ hpq = algebraMap ℝ _
      (-(realCliffordWeight p q (idx3 hpq 0) * realCliffordWeight p q (idx3 hpq 1))) :=
    e₁₂_mul_self hpq
  have h3 : e₁₃ hpq * e₁₃ hpq = algebraMap ℝ _
      (-(realCliffordWeight p q (idx3 hpq 0) * realCliffordWeight p q (idx3 hpq 2))) :=
    e₁₃_mul_self hpq
  have hc12 : e₁₂ hpq * e₁ hpq = -(e₁ hpq * e₁₂ hpq) :=
    eq_neg_of_add_eq_zero_right (e₁_anticomm_e₁₂ hpq)
  have hc13 : e₁₃ hpq * e₁ hpq = -(e₁ hpq * e₁₃ hpq) :=
    eq_neg_of_add_eq_zero_right (e₁_anticomm_e₁₃ hpq)
  have hc23 : e₁₃ hpq * e₁₂ hpq = -(e₁₂ hpq * e₁₃ hpq) :=
    eq_neg_of_add_eq_zero_right (e₁₂_anticomm_e₁₃ hpq)
  dsimp only [x]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [h1, h2, h3, hc12, hc13, hc23]
  simp only [Algebra.algebraMap_eq_smul_one, smul_neg, smul_smul]
  module

private noncomputable def cl30ToCl12 (h30 : (3 + 0 : ℕ) = 3 := rfl)
    (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    CliffordAlgebra (realCliffordForm 3 0) →ₐ[ℝ] CliffordAlgebra (realCliffordForm 1 2) :=
  CliffordAlgebra.lift (realCliffordForm 3 0)
    ⟨{ toFun := fun v ↦ v (idx3 h30 0) • e₁ h12 + v (idx3 h30 1) • e₁₂ h12 +
          v (idx3 h30 2) • e₁₃ h12
       map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul]; abel
       map_smul' := fun r v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
         smul_add, smul_smul] },
     fun v ↦ by
       simp only [LinearMap.coe_mk, AddHom.coe_mk]
       rw [lin_e₁_e₁₂_e₁₃_sq h12, realCliffordForm_apply, sum_fin_idx3 h30]
       simp only [realCliffordWeight_12, realCliffordWeight_30]
       congr 1; norm_num; ring⟩

private noncomputable def cl12ToCl30 (h30 : (3 + 0 : ℕ) = 3 := rfl)
    (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    CliffordAlgebra (realCliffordForm 1 2) →ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0) :=
  CliffordAlgebra.lift (realCliffordForm 1 2)
    ⟨{ toFun := fun v ↦ v (idx3 h12 0) • e₁ h30 + v (idx3 h12 1) • e₁₂ h30 +
          v (idx3 h12 2) • e₁₃ h30
       map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul]; abel
       map_smul' := fun r v ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
         smul_add, smul_smul] },
     fun v ↦ by
       simp only [LinearMap.coe_mk, AddHom.coe_mk]
       rw [lin_e₁_e₁₂_e₁₃_sq h30, realCliffordForm_apply, sum_fin_idx3 h12]
       simp only [realCliffordWeight_30, realCliffordWeight_12]
       congr 1; norm_num; ring⟩

private theorem cl30ToCl12_basis (h30 : (3 + 0 : ℕ) = 3 := rfl) (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    cl30ToCl12 h30 h12 (e₁ h30) = e₁ h12 ∧
      cl30ToCl12 h30 h12 (e₂ h30) = e₁₂ h12 ∧
      cl30ToCl12 h30 h12 (e₃ h30) = e₁₃ h12 := by
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [e₁_def, basisVec_def]
    simp [cl30ToCl12, (idx3_injective h30).eq_iff]
  · conv_lhs => rw [e₂_def, basisVec_def]
    simp [cl30ToCl12, (idx3_injective h30).eq_iff]
  · conv_lhs => rw [e₃_def, basisVec_def]
    simp [cl30ToCl12, (idx3_injective h30).eq_iff]

private theorem cl12ToCl30_basis (h30 : (3 + 0 : ℕ) = 3 := rfl) (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    cl12ToCl30 h30 h12 (e₁ h12) = e₁ h30 ∧
      cl12ToCl30 h30 h12 (e₂ h12) = e₁₂ h30 ∧
      cl12ToCl30 h30 h12 (e₃ h12) = e₁₃ h30 := by
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [e₁_def, basisVec_def]
    simp [cl12ToCl30, (idx3_injective h12).eq_iff]
  · conv_lhs => rw [e₂_def, basisVec_def]
    simp [cl12ToCl30, (idx3_injective h12).eq_iff]
  · conv_lhs => rw [e₃_def, basisVec_def]
    simp [cl12ToCl30, (idx3_injective h12).eq_iff]

/-- Explicit `ℝ`-algebra isomorphism `Cl(3, 0) ≃ₐ[ℝ] Cl(1, 2)` sending `e₁ ↦ e₁`, `e₂ ↦ e₁₂`,
and `e₃ ↦ e₁₃`, establishing the correct pair referenced at `exp3Brno.tex:561`. -/
noncomputable def cl30EquivCl12 (h30 : (3 + 0 : ℕ) = 3 := rfl) (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    CliffordAlgebra (realCliffordForm 3 0) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 1 2) :=
  AlgEquiv.ofAlgHom (cl30ToCl12 h30 h12) (cl12ToCl30 h30 h12)
    (by
      apply CliffordAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      obtain ⟨hb1, hb2, hb3⟩ := cl30ToCl12_basis h30 h12
      obtain ⟨hc1, hc2, hc3⟩ := cl12ToCl30_basis h30 h12
      have h1_sq : e₁ h12 * e₁ h12 = 1 := by
        rw [e₁_def, basisVec_mul_self, realCliffordWeight_12]; norm_num
      have hd12 : cl30ToCl12 h30 h12 (e₁₂ h30) = e₂ h12 := by
        rw [e₁₂_def, map_mul, hb1, hb2, e₁₂_def, ← mul_assoc, h1_sq, one_mul]
      have hd13 : cl30ToCl12 h30 h12 (e₁₃ h30) = e₃ h12 := by
        rw [e₁₃_def, map_mul, hb1, hb3, e₁₃_def, ← mul_assoc, h1_sq, one_mul]
      conv_lhs => rw [fin3_vec_eq h12 v]
      simp only [AlgHom.toLinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.coe_comp, map_add, map_smul]
      rw [← basisVec_def, ← basisVec_def, ← basisVec_def, ← e₁_def, ← e₂_def, ← e₃_def,
        hc1, hc2, hc3, hb1, hd12, hd13]
      conv_rhs => rw [fin3_vec_eq h12 v]
      simp only [AlgHom.id_apply, map_add, map_smul, e₁_def, e₂_def, e₃_def, basisVec_def])
    (by
      apply CliffordAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      obtain ⟨hb1, hb2, hb3⟩ := cl30ToCl12_basis h30 h12
      obtain ⟨hc1, hc2, hc3⟩ := cl12ToCl30_basis h30 h12
      have he1 : e₁ h30 * e₁ h30 = 1 := by
        rw [e₁_def, basisVec_mul_self, realCliffordWeight_30]; simp
      have hc12 : cl12ToCl30 h30 h12 (e₁₂ h12) = e₂ h30 := by
        rw [e₁₂_def, map_mul, hc1, hc2, e₁₂_def, ← mul_assoc, he1, one_mul]
      have hc13 : cl12ToCl30 h30 h12 (e₁₃ h12) = e₃ h30 := by
        rw [e₁₃_def, map_mul, hc1, hc3, e₁₃_def, ← mul_assoc, he1, one_mul]
      conv_lhs => rw [fin3_vec_eq h30 v]
      simp only [AlgHom.toLinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.coe_comp, map_add, map_smul]
      rw [← basisVec_def, ← basisVec_def, ← basisVec_def, ← e₁_def, ← e₂_def, ← e₃_def,
        hb1, hb2, hb3, hc1, hc12, hc13]
      conv_rhs => rw [fin3_vec_eq h30 v]
      simp only [AlgHom.id_apply, map_add, map_smul, e₁_def, e₂_def, e₃_def, basisVec_def])

theorem cl30EquivCl12_e₁ (h30 : (3 + 0 : ℕ) = 3 := rfl) (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    cl30EquivCl12 h30 h12 (e₁ h30) = e₁ h12 := (cl30ToCl12_basis h30 h12).1

theorem cl30EquivCl12_e₂ (h30 : (3 + 0 : ℕ) = 3 := rfl) (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    cl30EquivCl12 h30 h12 (e₂ h30) = e₁₂ h12 := (cl30ToCl12_basis h30 h12).2.1

theorem cl30EquivCl12_e₃ (h30 : (3 + 0 : ℕ) = 3 := rfl) (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    cl30EquivCl12 h30 h12 (e₃ h30) = e₁₃ h12 := (cl30ToCl12_basis h30 h12).2.2

theorem cl30EquivCl12_symm_e₁ (h30 : (3 + 0 : ℕ) = 3 := rfl) (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    (cl30EquivCl12 h30 h12).symm (e₁ h12) = e₁ h30 := (cl12ToCl30_basis h30 h12).1

theorem cl30EquivCl12_symm_e₂ (h30 : (3 + 0 : ℕ) = 3 := rfl) (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    (cl30EquivCl12 h30 h12).symm (e₂ h12) = e₁₂ h30 := (cl12ToCl30_basis h30 h12).2.1

theorem cl30EquivCl12_symm_e₃ (h30 : (3 + 0 : ℕ) = 3 := rfl) (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    (cl30EquivCl12 h30 h12).symm (e₃ h12) = e₁₃ h30 := (cl12ToCl30_basis h30 h12).2.2

private theorem e₁_conj_basis_12 (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    e₁ h12 * e₁ h12 = 1 ∧
      e₁ h12 * e₁ h12 * e₁ h12 = e₁ h12 ∧
      e₁ h12 * e₂ h12 * e₁ h12 = -e₂ h12 ∧
      e₁ h12 * e₃ h12 * e₁ h12 = -e₃ h12 ∧
      e₁ h12 * e₁₂ h12 * e₁ h12 = -e₁₂ h12 ∧
      e₁ h12 * e₁₃ h12 * e₁ h12 = -e₁₃ h12 ∧
      e₁ h12 * e₂₃ h12 * e₁ h12 = e₂₃ h12 ∧
      e₁ h12 * psI h12 * e₁ h12 = psI h12 := by
  have he1 : e₁ h12 * e₁ h12 = 1 := by
    rw [e₁_def, basisVec_mul_self, realCliffordWeight_12]; norm_num
  have h12c := basisVec_mul_comm_neg h12 (by decide : (0 : Fin 3) ≠ 1)
  have h13c := basisVec_mul_comm_neg h12 (by decide : (0 : Fin 3) ≠ 2)
  refine ⟨he1, by rw [he1, one_mul], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e₁_def, e₂_def, mul_assoc, ← neg_eq_iff_eq_neg.mpr h12c, mul_neg, ← mul_assoc,
      ← e₁_def, he1, one_mul]
  · rw [e₁_def, e₃_def, mul_assoc, ← neg_eq_iff_eq_neg.mpr h13c, mul_neg, ← mul_assoc,
      ← e₁_def, he1, one_mul]
  · rw [e₁₂_def, e₁_def, e₂_def]
    calc basisVec h12 0 * (basisVec h12 0 * basisVec h12 1) * basisVec h12 0
        = (basisVec h12 0 * basisVec h12 0) * (basisVec h12 1 * basisVec h12 0) := by noncomm_ring
      _ = (basisVec h12 0 * basisVec h12 0) * -(basisVec h12 0 * basisVec h12 1) := by
            rw [← neg_eq_iff_eq_neg.mpr h12c]
      _ = -(basisVec h12 0 * basisVec h12 1) := by rw [← e₁_def, he1, one_mul]
  · rw [e₁₃_def, e₁_def, e₃_def]
    calc basisVec h12 0 * (basisVec h12 0 * basisVec h12 2) * basisVec h12 0
        = (basisVec h12 0 * basisVec h12 0) * (basisVec h12 2 * basisVec h12 0) := by noncomm_ring
      _ = (basisVec h12 0 * basisVec h12 0) * -(basisVec h12 0 * basisVec h12 2) := by
            rw [← neg_eq_iff_eq_neg.mpr h13c]
      _ = -(basisVec h12 0 * basisVec h12 2) := by rw [← e₁_def, he1, one_mul]
  · rw [e₂₃_def, e₁_def, e₂_def, e₃_def]
    calc basisVec h12 0 * (basisVec h12 1 * basisVec h12 2) * basisVec h12 0
        = basisVec h12 0 * basisVec h12 1 * (basisVec h12 2 * basisVec h12 0) := by noncomm_ring
      _ = -(basisVec h12 0 * (basisVec h12 1 * basisVec h12 0) * basisVec h12 2) := by
            rw [← neg_eq_iff_eq_neg.mpr h13c]; noncomm_ring
      _ = (basisVec h12 0 * basisVec h12 0) * (basisVec h12 1 * basisVec h12 2) := by
            rw [← neg_eq_iff_eq_neg.mpr h12c]; noncomm_ring
      _ = basisVec h12 1 * basisVec h12 2 := by rw [← e₁_def, he1, one_mul]
  · rw [← (commute_psI h12 (e₁ h12)).eq, mul_assoc, he1, mul_one]

private theorem e₂_conj_basis_12 (h12 : (1 + 2 : ℕ) = 3 := rfl) :
    -(e₂ h12 * e₂ h12) = 1 ∧
      -(e₂ h12 * e₁ h12 * e₂ h12) = -e₁ h12 ∧
      -(e₂ h12 * e₂₃ h12 * e₂ h12) = -e₂₃ h12 ∧
      -(e₂ h12 * psI h12 * e₂ h12) = psI h12 := by
  have he2 : e₂ h12 * e₂ h12 = -1 := by
    rw [e₂_def, basisVec_mul_self, realCliffordWeight_12]; norm_num
  have h12c := basisVec_mul_comm_neg h12 (by decide : (0 : Fin 3) ≠ 1)
  have h23c := basisVec_mul_comm_neg h12 (by decide : (1 : Fin 3) ≠ 2)
  refine ⟨by rw [he2, neg_neg], ?_, ?_, ?_⟩
  · rw [e₁_def, e₂_def, mul_assoc, h12c, mul_neg, neg_neg, ← mul_assoc, ← e₂_def, he2,
      neg_one_mul]
  · rw [e₂₃_def, e₂_def, e₃_def]
    calc -(basisVec h12 1 * (basisVec h12 1 * basisVec h12 2) * basisVec h12 1)
        = -((basisVec h12 1 * basisVec h12 1) * (basisVec h12 2 * basisVec h12 1)) := by
            noncomm_ring
      _ = -((basisVec h12 1 * basisVec h12 1) * -(basisVec h12 1 * basisVec h12 2)) := by
            rw [← neg_eq_iff_eq_neg.mpr h23c]
      _ = -(basisVec h12 1 * basisVec h12 2) := by
            rw [← e₂_def, he2]; noncomm_ring
  · rw [← (commute_psI h12 (e₂ h12)).eq, mul_assoc, he2, mul_neg_one, neg_neg]

private theorem central_idempotent_cl12_eq_zero_or_one (h12 : (1 + 2 : ℕ) = 3 := rfl)
    (u : CliffordAlgebra (realCliffordForm 1 2))
    (hcomm : ∀ y : CliffordAlgebra (realCliffordForm 1 2), u * y = y * u) (hidem : u * u = u) :
    u = 0 ∨ u = 1 := by
  obtain ⟨he1, he1_1, he1_2, he1_3, he1_12, he1_13, he1_23, he1_I⟩ := e₁_conj_basis_12 h12
  obtain ⟨he2, he2_1, he2_23, he2_I⟩ := e₂_conj_basis_12 h12
  have hconj1 : e₁ h12 * u * e₁ h12 = u := by
    rw [mul_assoc, hcomm (e₁ h12), ← mul_assoc, he1, one_mul]
  have hconj1_exp : e₁ h12 * u * e₁ h12 =
      algebraMap ℝ _ (scalarCoeff 1 2 u) +
        (vecCoeff h12 0 u • e₁ h12 - vecCoeff h12 1 u • e₂ h12 - vecCoeff h12 2 u • e₃ h12) +
        (-(bivecCoord₁₂ h12 u • e₁₂ h12) - bivecCoord₁₃ h12 u • e₁₃ h12 +
          bivecCoord₂₃ h12 u • e₂₃ h12) +
        trivecCoeff h12 u • psI h12 := by
    conv_lhs => rw [decompose_eq h12 u, vecPart_def, bivecPart_def]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Algebra.commutes, mul_assoc,
      ← mul_assoc (e₁ h12), he1_2, he1_3, he1_12, he1_13, he1_23, he1_I, he1, one_mul, smul_neg]
    rw [Algebra.algebraMap_eq_smul_one]
    module
  have hv1 : vecCoeff h12 1 u = 0 := by
    have hc := congrArg (vecCoeff h12 1) hconj1
    rw [hconj1_exp] at hc
    simp only [map_add, map_sub, map_neg, map_smul, smul_eq_mul, vecCoeff_algebraMap,
      vecCoeff_e₁, vecCoeff_e₂, vecCoeff_e₃, vecCoeff_e₁₂, vecCoeff_e₁₃, vecCoeff_e₂₃,
      vecCoeff_psI, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, zero_add,
      add_zero] at hc
    linarith
  have hv2 : vecCoeff h12 2 u = 0 := by
    have hc := congrArg (vecCoeff h12 2) hconj1
    rw [hconj1_exp] at hc
    simp only [map_add, map_sub, map_neg, map_smul, smul_eq_mul, vecCoeff_algebraMap,
      vecCoeff_e₁, vecCoeff_e₂, vecCoeff_e₃, vecCoeff_e₁₂, vecCoeff_e₁₃, vecCoeff_e₂₃,
      vecCoeff_psI, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, zero_add,
      add_zero] at hc
    linarith
  have hb12 : bivecCoord₁₂ h12 u = 0 := by
    have hc := congrArg (bivecCoord₁₂ h12) hconj1
    rw [hconj1_exp] at hc
    simp only [map_add, map_sub, map_neg, map_smul, smul_eq_mul, bivecCoord₁₂_algebraMap,
      bivecCoord₁₂_e₁, bivecCoord₁₂_e₂, bivecCoord₁₂_e₃, bivecCoord₁₂_e₁₂, bivecCoord₁₂_e₁₃,
      bivecCoord₁₂_e₂₃, bivecCoord₁₂_psI, mul_one, mul_zero, sub_zero, zero_add, add_zero] at hc
    linarith
  have hb13 : bivecCoord₁₃ h12 u = 0 := by
    have hc := congrArg (bivecCoord₁₃ h12) hconj1
    rw [hconj1_exp] at hc
    simp only [map_add, map_sub, map_neg, map_smul, smul_eq_mul, bivecCoord₁₃_algebraMap,
      bivecCoord₁₃_e₁, bivecCoord₁₃_e₂, bivecCoord₁₃_e₃, bivecCoord₁₃_e₁₂, bivecCoord₁₃_e₁₃,
      bivecCoord₁₃_e₂₃, bivecCoord₁₃_psI, mul_one, mul_zero, neg_zero, sub_zero, zero_sub,
      zero_add, add_zero] at hc
    linarith
  have hred1 : u = scalarCoeff 1 2 u • (1 : CliffordAlgebra (realCliffordForm 1 2)) +
      vecCoeff h12 0 u • e₁ h12 + bivecCoord₂₃ h12 u • e₂₃ h12 + trivecCoeff h12 u • psI h12 := by
    conv_lhs => rw [decompose_eq h12 u, vecPart_def, bivecPart_def, hv1, hv2, hb12, hb13,
      Algebra.algebraMap_eq_smul_one]
    simp only [zero_smul, add_zero, zero_add]
  have hconj2 : -(e₂ h12 * u * e₂ h12) = u := by
    have h2 : e₂ h12 * e₂ h12 = -1 := by
      rw [e₂_def, basisVec_mul_self, realCliffordWeight_12]; norm_num
    rw [mul_assoc, hcomm (e₂ h12), ← mul_assoc, h2, neg_one_mul, neg_neg]
  have hconj2_exp : -(e₂ h12 * u * e₂ h12) =
      scalarCoeff 1 2 u • (1 : CliffordAlgebra (realCliffordForm 1 2)) -
        vecCoeff h12 0 u • e₁ h12 - bivecCoord₂₃ h12 u • e₂₃ h12 +
        trivecCoeff h12 u • psI h12 := by
    conv_lhs => rw [hred1]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, neg_add, ← smul_neg]
    rw [he2, he2_1, he2_23, he2_I]
    module
  have hv0 : vecCoeff h12 0 u = 0 := by
    have hc := congrArg (vecCoeff h12 0) hconj2
    rw [hconj2_exp] at hc
    simp only [map_add, map_sub, map_smul, smul_eq_mul, vecCoeff_one, vecCoeff_e₁, vecCoeff_e₂₃,
      vecCoeff_psI, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub, add_zero] at hc
    linarith
  have hb23 : bivecCoord₂₃ h12 u = 0 := by
    have hc := congrArg (bivecCoord₂₃ h12) hconj2
    rw [hconj2_exp] at hc
    simp only [map_add, map_sub, map_smul, smul_eq_mul, bivecCoord₂₃_one, bivecCoord₂₃_e₁,
      bivecCoord₂₃_e₂₃, bivecCoord₂₃_psI, mul_one, mul_zero, sub_zero, zero_sub, add_zero] at hc
    linarith
  have hcent : u = scalarCoeff 1 2 u • (1 : CliffordAlgebra (realCliffordForm 1 2)) +
      trivecCoeff h12 u • psI h12 := by
    conv_lhs => rw [hred1, hv0, hb23]
    simp only [zero_smul, add_zero]
  set r := scalarCoeff 1 2 u
  set s := trivecCoeff h12 u
  have hu2 : u * u = (r ^ 2 - s ^ 2) • (1 : CliffordAlgebra (realCliffordForm 1 2)) +
      (2 * r * s) • psI h12 := by
    conv_lhs => rw [hcent]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
      psI_mul_self_12 h12, smul_neg]
    module
  have hsc : r ^ 2 - s ^ 2 = r := by
    have hc := congrArg (scalarCoeff 1 2) hidem
    rw [hu2] at hc
    simp only [map_add, map_smul, smul_eq_mul, scalarCoeff_one, scalarCoeff_psI, mul_one,
      mul_zero, add_zero] at hc
    exact hc
  have htr : 2 * r * s = s := by
    have hc := congrArg (trivecCoeff h12) hidem
    rw [hu2] at hc
    simp only [map_add, map_smul, smul_eq_mul, trivecCoeff_one, trivecCoeff_psI, mul_zero,
      mul_one, zero_add] at hc
    exact hc
  have hfac : s * (2 * r - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hs0 | hrhalf
  · have hr2 : r * (r - 1) = 0 := by
      have : r ^ 2 - 0 ^ 2 = r := by simpa [hs0] using hsc
      linarith
    rcases mul_eq_zero.mp hr2 with hr0 | hr1
    · left; rw [hcent, hr0, hs0, zero_smul, zero_smul, add_zero]
    · right; have hr' : r = 1 := sub_eq_zero.mp hr1; rw [hcent, hr', hs0, one_smul, zero_smul,
        add_zero]
  · exfalso
    have hr : r = 1 / 2 := by linarith
    have hs2 : s ^ 2 = -(1 / 4 : ℝ) := by rw [hr] at hsc; linarith
    linarith [sq_nonneg s]

/-- Refutation of the isomorphism claim `Cl(0, 3) ≅ Cl(1, 2)` (`exp3Brno.tex:227`):
there is no ring isomorphism (and hence no `ℝ`-algebra isomorphism) between `Cl(0, 3)` and
`Cl(1, 2)`, since `Cl(0, 3)` contains the nontrivial central idempotent `(1 / 2) • (1 + I)`
while the center of `Cl(1, 2)` is `ℝ[I] ≃ ℂ`, whose only idempotents are `0` and `1`. -/
theorem isEmpty_cl03RingEquivCl12 :
    IsEmpty (CliffordAlgebra (realCliffordForm 0 3) ≃+*
      CliffordAlgebra (realCliffordForm 1 2)) := by
  refine ⟨fun e ↦ ?_⟩
  let h03 : (0 + 3 : ℕ) = 3 := rfl
  let h12 : (1 + 2 : ℕ) = 3 := rfl
  let p : CliffordAlgebra (realCliffordForm 0 3) := (1 / 2 : ℝ) • (1 + psI h03)
  have hp_idem : p * p = p := (split_idem_props (psI_mul_self_03 h03)).2.1
  have hp_comm : ∀ x : CliffordAlgebra (realCliffordForm 0 3), p * x = x * p := fun x ↦
    (((Commute.one_left x).add_left (commute_psI h03 x)).smul_left (1 / 2 : ℝ)).eq
  have hp_ne_zero : p ≠ 0 := by
    intro h0
    have hc := congrArg (scalarCoeff 0 3) h0
    simp only [p, map_add, map_smul, smul_eq_mul, map_zero, scalarCoeff_one, scalarCoeff_psI,
      mul_one, add_zero] at hc
    norm_num at hc
  have hp_ne_one : p ≠ 1 := by
    intro h1
    have hc := congrArg (trivecCoeff h03) h1
    simp only [p, map_add, map_smul, smul_eq_mul, trivecCoeff_one, trivecCoeff_psI,
      mul_one, zero_add] at hc
    norm_num at hc
  let u : CliffordAlgebra (realCliffordForm 1 2) := e p
  have hu_idem : u * u = u := by
    calc u * u = e (p * p) := (e.map_mul p p).symm
      _ = u := congrArg e hp_idem
  have hu_comm : ∀ y : CliffordAlgebra (realCliffordForm 1 2), u * y = y * u := fun y ↦ by
    calc u * y = e p * e (e.symm y) := by rw [e.apply_symm_apply]
      _ = e (p * e.symm y) := (e.map_mul _ _).symm
      _ = e (e.symm y * p) := congrArg e (hp_comm (e.symm y))
      _ = e (e.symm y) * e p := e.map_mul _ _
      _ = y * u := by rw [e.apply_symm_apply]
  rcases central_idempotent_cl12_eq_zero_or_one h12 u hu_comm hu_idem with hu0 | hu1
  · exact hp_ne_zero (e.injective (hu0.trans e.map_zero.symm))
  · exact hp_ne_one (e.injective (hu1.trans e.map_one.symm))

/-- Refutation of `Cl(0, 3) ≃ₐ[ℝ] Cl(1, 2)` (`exp3Brno.tex:227`). -/
theorem isEmpty_cl03AlgEquivCl12 :
    IsEmpty (CliffordAlgebra (realCliffordForm 0 3) ≃ₐ[ℝ] CliffordAlgebra (realCliffordForm 1 2)) :=
  ⟨fun e ↦ isEmpty_cl03RingEquivCl12.false e.toRingEquiv⟩

end IsomorphismsAndNonIsomorphism

section CoordinateFreeProjections

variable {p q : ℕ}

/-- Coordinate-free projection onto the grade-1 (vector) part via Clifford involutions. -/
theorem vecPart_eq_involution (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    vecPart hpq A = (1 / 4 : ℝ) • (A - involute A + reverse A - star A) := by
  have h : A - involute A + reverse A - star A = (4 : ℝ) • vecPart hpq A := by
    nth_rw 1 [decompose_eq hpq A]
    rw [involute_decompose hpq, reverse_decompose hpq, star_decompose hpq]
    module
  rw [h, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul]

/-- Coordinate-free projection onto the grade-2 (bivector) part via Clifford involutions. -/
theorem bivecPart_eq_involution (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    bivecPart hpq A = (1 / 4 : ℝ) • (A + involute A - reverse A - star A) := by
  have h : A + involute A - reverse A - star A = (4 : ℝ) • bivecPart hpq A := by
    nth_rw 1 [decompose_eq hpq A]
    rw [involute_decompose hpq, reverse_decompose hpq, star_decompose hpq]
    module
  rw [h, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul]

/-- Coordinate-free projection onto the combined vector-bivector part `ba + 𝒜 = (1/2)(A - A*)`. -/
theorem vecBivecPart_eq_involution (hpq : p + q = 3)
    (A : CliffordAlgebra (realCliffordForm p q)) :
    vecBivecPart hpq A = (1 / 2 : ℝ) • (A - star A) := by
  have h : A - star A = (2 : ℝ) • vecBivecPart hpq A := by
    nth_rw 1 [decompose_eq hpq A]
    rw [vecBivecPart_def, star_decompose hpq]
    module
  rw [h, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

end CoordinateFreeProjections

end Papers.arxiv_2108_01371

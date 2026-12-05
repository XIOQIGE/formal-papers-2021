module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Yuan Huang, Richard Kueng, John
   Preskill, "Efficient estimation of Pauli observables by derandomization", arXiv:2103.07510,
   https://arxiv.org/abs/2103.07510, DOI: https://doi.org/10.1103/PhysRevLett.127.030503.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07510.Defs
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Probability.Product

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Single-Shot Pauli Measurement POVMs, Empirical Averages, and Unbiasedness

This module formalizes the quantum measurement model and empirical Pauli observable estimators of
Huang, Kueng, and Preskill, *Efficient estimation of Pauli observables by derandomization*
(`arXiv:2103.07510`), Section 2 (Eq. (2), `\label{eq:sample-mean}`) and Appendix B.1
(Eq. (572)–(595), `\label{eq:estimator-appendix}`).

## Main definitions

* `Papers.«arxiv-2103.07510».singlePauliProjector`: single-qubit Pauli measurement projector
  `E_b(q) = (1/2) (σ_I + sign(q) σ_b)`.
* `Papers.«arxiv-2103.07510».tensorMatrix`: $n$-qubit tensor product of single-qubit `2 × 2`
  complex matrices.
* `Papers.«arxiv-2103.07510».pauliMeasurementPOVM`: the $n$-qubit product Pauli measurement POVM
  with effects `⨂_{j=1}^n (1/2) (σ_I + q_j σ_{p_j})` (Eq. (572)).
* `Papers.«arxiv-2103.07510».singleMeasurementDist` and
  `Papers.«arxiv-2103.07510».measurementDist`: single-shot and $M$-shot independent Pauli
  measurement outcome distributions on an $n$-qubit density matrix `ρ`.
* `Papers.«arxiv-2103.07510».marginalSign`: marginalized outcome product
  `∏_{j : o[j] ≠ I} q[j] ∈ {±1}`.
* `Papers.«arxiv-2103.07510».empiricalMean`: empirical average estimator `ω̂(o; P, Q)`
  (Eq. (2) and Eq. (589)–(594)).

## Main results

* `Papers.«arxiv-2103.07510».expect_marginalSign_of_hits`: single-shot unbiasedness
  `𝔼[∏_{j : o[j] ≠ I} q[j] | p, ρ] = tr(O_o ρ)` whenever `o ⊳ p` (Appendix B.1, Eq. (576)–(584)).
* `Papers.«arxiv-2103.07510».expect_empiricalMean_of_hittingCount_pos`: multi-shot unbiasedness
  `𝔼[ω̂] = tr(O_o ρ)` whenever `h(o; P) ≥ 1` (Section 2, line 153).
-/

public section

namespace Papers.arxiv_2103_07510

open Finset Matrix Cslib.Quantum Cslib.BitString Cslib.Probability.PMF
open scoped BigOperators ComplexOrder

/-! ### Tensor products of single-qubit operators and Pauli measurement projectors -/

/-- The $n$-qubit tensor product `⨂_{j : Fin n} A j` as a `(2^n) × (2^n)` complex matrix
indexed by `Fin n → ZMod 2`. -/
noncomputable def tensorMatrix {n : ℕ} (A : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) : QubitMatrix n :=
  Matrix.of fun u v ↦ ∏ j : Fin n, A j (u j) (v j)

@[simp]
theorem tensorMatrix_apply {n : ℕ} (A : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ)
    (u v : Fin n → ZMod 2) :
    tensorMatrix A u v = ∏ j : Fin n, A j (u j) (v j) := by
  rfl

theorem tensorMatrix_one {n : ℕ} :
    tensorMatrix (fun _ : Fin n ↦ (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  ext u v
  simp only [tensorMatrix_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp
  · simp only [huv, ite_false]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, u j₀ ≠ v j₀ := by
      by_contra hall
      push Not at hall
      exact huv (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

theorem tensorMatrix_conjTranspose {n : ℕ} (A : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (tensorMatrix A)ᴴ = tensorMatrix (fun j ↦ (A j)ᴴ) := by
  ext u v
  simp [tensorMatrix_apply, Matrix.conjTranspose_apply, star_prod]

theorem tensorMatrix_mul {n : ℕ} (A B : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorMatrix A * tensorMatrix B = tensorMatrix (fun j ↦ A j * B j) := by
  ext u v
  simp only [Matrix.mul_apply, tensorMatrix_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun j c ↦ A j (u j) c * B j c (v j)).symm

theorem tensorMatrix_smul_pi {n : ℕ} (c : Fin n → ℂ)
    (A : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (∏ j : Fin n, c j) • tensorMatrix A = tensorMatrix (fun j ↦ c j • A j) := by
  ext u v
  simp [tensorMatrix_apply, Finset.prod_mul_distrib]

theorem sum_tensorMatrix_pi {n : ℕ} {α : Type*} [Fintype α]
    (F : Fin n → α → Matrix (ZMod 2) (ZMod 2) ℂ) :
    ∑ q : Fin n → α, tensorMatrix (fun j ↦ F j (q j)) =
      tensorMatrix (fun j ↦ ∑ a : α, F j a) := by
  ext u v
  simp only [Matrix.sum_apply, tensorMatrix_apply]
  exact (Fintype.prod_sum fun j a ↦ F j a (u j) (v j)).symm

theorem tensorMatrix_eq_pauliObservableMatrix {n : ℕ} (o : PauliObservable n) :
    tensorMatrix (fun j ↦ (o j).toMatrix) = pauliObservableMatrix o := by
  ext u v
  rw [tensorMatrix_apply, pauliObservableMatrix_apply]

/-- Single-qubit Pauli measurement projector `(1/2) (σ_I + sign(q) σ_b)` for measurement basis
`b ∈ {X, Y, Z}` and outcome bit `q : Bool` (`false ↦ +1`, `true ↦ -1`). -/
noncomputable def singlePauliProjector (b : PauliBasis) (q : Bool) :
    Matrix (ZMod 2) (ZMod 2) ℂ :=
  (2⁻¹ : ℂ) • ((1 : Matrix (ZMod 2) (ZMod 2) ℂ) +
    (signVal q : ℂ) • b.toSinglePauli.toMatrix)

theorem singlePauliProjector_isHermitian (b : PauliBasis) (q : Bool) :
    (singlePauliProjector b q).IsHermitian := by
  have h2 : IsSelfAdjoint (2⁻¹ : ℂ) := by simp [IsSelfAdjoint]
  have hs : IsSelfAdjoint (signVal q : ℂ) := by simp [IsSelfAdjoint]
  exact (Matrix.isHermitian_one.add (b.toSinglePauli.toMatrix_isHermitian.smul hs)).smul h2

theorem singlePauliProjector_mul_self (b : PauliBasis) (q : Bool) :
    singlePauliProjector b q * singlePauliProjector b q = singlePauliProjector b q := by
  cases q <;>
    simp only [singlePauliProjector, signVal_true, signVal_false, Complex.ofReal_neg,
      Complex.ofReal_one, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
      mul_smul_comm, b.toSinglePauli.toMatrix_mul_self, smul_smul] <;>
    module

theorem sum_singlePauliProjector (b : PauliBasis) :
    ∑ q : Bool, singlePauliProjector b q = 1 := by
  rw [Fintype.sum_bool]
  simp only [singlePauliProjector, signVal_true, signVal_false, Complex.ofReal_neg,
    Complex.ofReal_one]
  module

theorem sum_signVal_smul_singlePauliProjector (b : PauliBasis) :
    ∑ q : Bool, (signVal q : ℂ) • singlePauliProjector b q = b.toSinglePauli.toMatrix := by
  rw [Fintype.sum_bool]
  simp only [singlePauliProjector, signVal_true, signVal_false, Complex.ofReal_neg,
    Complex.ofReal_one]
  module

/-- The $n$-qubit Pauli measurement POVM associated to `p : PauliMeasurement n`, whose effects are
`E_q(p) = ⨂_{j=1}^n (1/2) (σ_I + q[j] σ_{p[j]})` (Appendix B.1, Eq. (572)). -/
noncomputable def pauliMeasurementPOVM {n : ℕ} (p : PauliMeasurement n) :
    POVM (Fin n → Bool) (Fin n → ZMod 2) where
  effect q := tensorMatrix (fun j ↦ singlePauliProjector (p j) (q j))
  posSemidef q := by
    set E := tensorMatrix (fun j ↦ singlePauliProjector (p j) (q j))
    have hH : Eᴴ = E := by
      rw [tensorMatrix_conjTranspose]
      congr 1
      funext j
      exact (singlePauliProjector_isHermitian (p j) (q j)).eq
    have hIdem : E * E = E := by
      rw [tensorMatrix_mul]
      congr 1
      funext j
      exact singlePauliProjector_mul_self (p j) (q j)
    have hEq : E = Eᴴ * E := by rw [hH, hIdem]
    rw [hEq]
    exact Matrix.posSemidef_conjTranspose_mul_self E
  sum_effect := by
    rw [sum_tensorMatrix_pi]
    simp_rw [sum_singlePauliProjector]
    exact tensorMatrix_one

theorem pauliMeasurementPOVM_effect {n : ℕ} (p : PauliMeasurement n) (q : Fin n → Bool) :
    (pauliMeasurementPOVM p).effect q =
      tensorMatrix (fun j ↦ singlePauliProjector (p j) (q j)) := by
  rfl

/-- Single-shot Pauli measurement outcome distribution `Pr[q | p, ρ] = tr(E_q(p) ρ)` (Eq. (572))
on an $n$-qubit density matrix `ρ`. -/
noncomputable def singleMeasurementDist {n : ℕ} (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
    (p : PauliMeasurement n) : PMF (Fin n → Bool) :=
  (pauliMeasurementPOVM p).measureDensity ρ hρ

/-- Outcome probability `Pr[q | p, ρ]` as a real number equals `Re(tr(E_q(p) ρ))`. -/
theorem singleMeasurementDist_toReal {n : ℕ} (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
    (p : PauliMeasurement n) (q : Fin n → Bool) :
    (singleMeasurementDist ρ hρ p q).toReal = (pauliMeasurementPOVM p).densityProb ρ q := by
  rw [singleMeasurementDist, POVM.measureDensity_apply,
    ENNReal.toReal_ofReal ((pauliMeasurementPOVM p).densityProb_nonneg hρ.posSemidef q)]

/-- Joint outcome distribution of `M` independent single-shot Pauli measurements `P = [p_1, …, p_M]`
on independent copies of the $n$-qubit density matrix `ρ`. -/
noncomputable def measurementDist {n M : ℕ} (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
    (P : Fin M → PauliMeasurement n) : PMF (Fin M → Fin n → Bool) :=
  pi fun m : Fin M ↦ singleMeasurementDist ρ hρ (P m)

theorem measurementDist_eq_pi {n M : ℕ} (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
    (P : Fin M → PauliMeasurement n) :
    measurementDist ρ hρ P = pi fun m : Fin M ↦ singleMeasurementDist ρ hρ (P m) := by
  rfl

/-! ### Marginalized signs, empirical averages, and unbiasedness -/

/-- Marginalized measurement outcome `∏_{j : o[j] ≠ I} q[j] ∈ {±1}` for observable `o` and
outcome string `q : Fin n → Bool` (Section 2, Eq. (2); Appendix B.1, Eq. (576)). -/
def marginalSign {n : ℕ} (o : PauliObservable n) (q : Fin n → Bool) : ℝ :=
  ∏ j ∈ o.support, signVal (q j)

theorem marginalSign_eq_prod_ite {n : ℕ} (o : PauliObservable n) (q : Fin n → Bool) :
    marginalSign o q = ∏ j : Fin n, if o j ≠ .I then signVal (q j) else 1 := by
  rw [marginalSign, PauliObservable.support_eq_filter, ← Finset.prod_filter]

theorem abs_marginalSign {n : ℕ} (o : PauliObservable n) (q : Fin n → Bool) :
    |marginalSign o q| = 1 := by
  rw [marginalSign, Finset.abs_prod]
  exact Finset.prod_eq_one fun j _ ↦ abs_signVal (q j)

theorem marginalSign_le_one {n : ℕ} (o : PauliObservable n) (q : Fin n → Bool) :
    |marginalSign o q| ≤ 1 :=
  (abs_marginalSign o q).le

/-- Weighted sum of Pauli measurement effects equals the target observable `O_o` whenever
`o ⊳ p` (Appendix B.1, Eq. (579)–(581)). -/
theorem sum_marginalSign_smul_effect {n : ℕ} {o : PauliObservable n} {p : PauliMeasurement n}
    (h : o.hits p) :
    ∑ q : Fin n → Bool, (marginalSign o q : ℂ) • (pauliMeasurementPOVM p).effect q =
      pauliObservableMatrix o := by
  have hterm : ∀ q : Fin n → Bool,
      (marginalSign o q : ℂ) • (pauliMeasurementPOVM p).effect q =
        tensorMatrix (fun j ↦
          (if o j ≠ .I then (signVal (q j) : ℂ) else 1) • singlePauliProjector (p j) (q j)) := by
    intro q
    rw [pauliMeasurementPOVM_effect, ← tensorMatrix_smul_pi]
    congr 1
    rw [marginalSign_eq_prod_ite]
    push_cast
    exact Finset.prod_congr rfl fun j _ ↦ by split_ifs <;> simp
  simp_rw [hterm]
  rw [sum_tensorMatrix_pi (F := fun j b ↦
    (if o j ≠ .I then (signVal b : ℂ) else 1) • singlePauliProjector (p j) b),
    ← tensorMatrix_eq_pauliObservableMatrix]
  congr 1
  funext j
  by_cases hoj : o j = .I
  · simp only [hoj, ne_eq, not_true_eq_false, ite_false, one_smul, sum_singlePauliProjector,
      SinglePauli.toMatrix_I]
  · have hmatch : o j = (p j).toSinglePauli := (h j).resolve_left hoj
    rw [hmatch]
    simp only [PauliBasis.toSinglePauli_ne_I, ne_eq, not_false_eq_true, ite_true]
    exact sum_signVal_smul_singlePauliProjector (p j)

/-- **Single-shot unbiasedness** (Appendix B.1, Eq. (576)–(584)): whenever `o ⊳ p`, the
expectation of the marginalized outcome `∏_{j : o[j] ≠ I} q[j]` under `Pr[q | p, ρ]` equals
`tr(O_o ρ)`. -/
theorem expect_marginalSign_of_hits {n : ℕ} (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
    {o : PauliObservable n} {p : PauliMeasurement n} (h : o.hits p) :
    ∑ q : Fin n → Bool, (singleMeasurementDist ρ hρ p q).toReal * marginalSign o q =
      pauliExpectation o ρ := by
  simp_rw [singleMeasurementDist_toReal, POVM.densityProb]
  have hre : ∀ q : Fin n → Bool,
      ((pauliMeasurementPOVM p).effect q * ρ).trace.re * marginalSign o q =
        (((marginalSign o q : ℂ) • (pauliMeasurementPOVM p).effect q) * ρ).trace.re := fun q ↦ by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
  simp_rw [hre, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
    sum_marginalSign_smul_effect h, ← pauliExpectation_eq_re_trace]

/-- Empirical average estimator `ω̂(o; P, Q)` for observable `o` from `M` measurement settings `P`
and outcome strings `Q` (Section 2, Eq. (2); Appendix B.1, Eq. (589)–(594)): averages
`∏_{j : o[j] ≠ I} q_m[j]` over all hitting measurements `m` (`o ⊳ p_m`), and returns `0` when
`h(o; P) = 0`. -/
noncomputable def empiricalMean {n M : ℕ} (o : PauliObservable n)
    (P : Fin M → PauliMeasurement n) (Q : Fin M → Fin n → Bool) : ℝ :=
  if hittingCount o P = 0 then 0
  else (∑ m ∈ Finset.univ.filter fun m ↦ o.hits (P m), marginalSign o (Q m)) /
    (hittingCount o P : ℝ)

theorem empiricalMean_of_hittingCount_eq_zero {n M : ℕ} {o : PauliObservable n}
    {P : Fin M → PauliMeasurement n} (h0 : hittingCount o P = 0) (Q : Fin M → Fin n → Bool) :
    empiricalMean o P Q = 0 := by
  simp [empiricalMean, h0]

theorem empiricalMean_of_hittingCount_pos {n M : ℕ} {o : PauliObservable n}
    {P : Fin M → PauliMeasurement n} (hpos : 0 < hittingCount o P) (Q : Fin M → Fin n → Bool) :
    empiricalMean o P Q =
      (∑ m ∈ Finset.univ.filter fun m ↦ o.hits (P m), marginalSign o (Q m)) /
        (hittingCount o P : ℝ) := by
  simp [empiricalMean, hpos.ne']

/-- **Multi-shot unbiasedness** (Section 2, line 153): whenever `h(o; P) ≥ 1`, the empirical
average `ω̂(o; P, Q)` has expectation exactly equal to `tr(O_o ρ)`. -/
theorem expect_empiricalMean_of_hittingCount_pos {n M : ℕ} (ρ : QubitMatrix n)
    (hρ : IsDensityMatrix ρ) {o : PauliObservable n} {P : Fin M → PauliMeasurement n}
    (hpos : 0 < hittingCount o P) :
    ∑ Q : Fin M → Fin n → Bool,
        (measurementDist ρ hρ P Q).toReal * empiricalMean o P Q =
      pauliExpectation o ρ := by
  simp_rw [empiricalMean_of_hittingCount_pos hpos, ← mul_div_assoc, ← Finset.sum_div]
  have hsum :
      ∑ Q : Fin M → Fin n → Bool,
          (measurementDist ρ hρ P Q).toReal *
            ∑ m ∈ Finset.univ.filter (fun m ↦ o.hits (P m)), marginalSign o (Q m) =
        (hittingCount o P : ℝ) * pauliExpectation o ρ := by
    have hscore : ∀ Q : Fin M → Fin n → Bool,
        ∑ m ∈ Finset.univ.filter (fun m ↦ o.hits (P m)), marginalSign o (Q m) =
          ∑ m : Fin M, if o.hits (P m) then marginalSign o (Q m) else 0 := fun Q ↦
      Finset.sum_filter _ _
    simp_rw [hscore]
    rw [measurementDist,
      sum_pi_mul_sum (score := fun m q ↦ if o.hits (P m) then marginalSign o q else 0)]
    have hterm : ∀ m : Fin M,
        ∑ q : Fin n → Bool,
            (singleMeasurementDist ρ hρ (P m) q).toReal *
              (if o.hits (P m) then marginalSign o q else 0) =
          if o.hits (P m) then pauliExpectation o ρ else 0 := by
      intro m
      by_cases hm : o.hits (P m)
      · simp only [hm, ite_true]
        exact expect_marginalSign_of_hits ρ hρ hm
      · simp [hm]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      ← hittingCount_eq_card_filter]
  have hne : (hittingCount o P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [hsum, mul_div_cancel_left₀ _ hne]

end Papers.arxiv_2103_07510

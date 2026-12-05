module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad Gheorghiu, Michele Mosca, Priyanka
   Mukhopadhyay, "T-count and T-depth of any multi-qubit unitary", arXiv:2110.10292,
   https://arxiv.org/abs/2110.10292, DOI: https://doi.org/10.1038/s41534-022-00651-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2110_10292.Clifford
public import Papers.arxiv_2110_10292.CliffordStructure
public import Papers.arxiv_2110_10292.Distance
public import Papers.arxiv_2110_10292.Pauli
public import Papers.arxiv_2110_10292.TCount

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Amplitude & Conjugation Theorems, Counterexamples, Repairs, and Algorithms

This module formalizes Section 3 (`main.tex` L419–686) of Gheorghiu, Mosca, and Mukhopadhyay,
*"T-count and T-depth of any multi-qubit unitary"* (`arXiv:2110.10292`):

* **Theorem 3.1** and **Theorem 3.2**: Pauli
  amplitude bounds for $E C_0$ and $E Q$ under the sharp hypothesis $0 \le \epsilon \le 1$,
  together with counterexamples for $\epsilon > 1$ and a counterexample to the intermediate
  identity $|\mathrm{Tr}(E^\dagger C_0^\dagger P_1)| = |\mathrm{Tr}(E C_0 P_1)|$.
* **Amplitude-gap analysis** (`main.tex` L507–529): exact positivity criterion for separating
  $\mathcal{S}_1$ and $\mathcal{S}_0$, strict monotonicity in $M$, and the witness at
  $M = 2, \epsilon = 3/10 < 0.3249$.
* **Theorem 3.3** and **Corollary 3.1**:
  explicit 1-qubit counterexamples at $\epsilon = 1/10$ refuting the literal $O(\epsilon^2)$
  bounds, together with sharp repaired bounds ($2\sqrt{2}\,\epsilon$ in Theorem 3.3; exact sharp
  $1 - 4\epsilon^2 + 2\epsilon^4$ and $2(1-\epsilon^2)\sqrt{2\epsilon^2-\epsilon^4}$ in
  Corollary 3.1).
* **Algorithms 1 & 2**: amplitude and conjugation tests,
  completeness for $0 \le \epsilon \le 1$, exact optimality at $\epsilon = 0$ via the Clifford
  normalizer theorem, Section 3.2 Clifford reconstruction, and Section 3 complexity bounds.

## Main definitions

* `Papers.arxiv_2110_10292.passesAmplitudeTest`,
  `Papers.arxiv_2110_10292.passesConjugationTest`: the two filter tests in Section 3.1.
* `Papers.arxiv_2110_10292.NonStutteringPauliSeq`,
  `Papers.arxiv_2110_10292.algoDecide`: formal specification of $\mathcal{A}_{\mathrm{DECIDE}}$.

## Main results

* `Papers.arxiv_2110_10292.thm_coeffEQ`, `Papers.arxiv_2110_10292.thm_coeffEC`,
  `Papers.arxiv_2110_10292.thm_coeffEC_counterexample_gt_one`,
  `Papers.arxiv_2110_10292.eqn_distCliff_counterexample`.
* `Papers.arxiv_2110_10292.amplitude_gap_pos_iff`,
  `Papers.arxiv_2110_10292.amplitude_gap_M2_counterexample`.
* `Papers.arxiv_2110_10292.thm_conj_counterexample_else`,
  `Papers.arxiv_2110_10292.thm_conj_counterexample_nonzero`,
  `Papers.arxiv_2110_10292.thm_conj_repaired`,
  `Papers.arxiv_2110_10292.cor_conjCliff_counterexample_lower`,
  `Papers.arxiv_2110_10292.cor_conjCliff_counterexample_else`,
  `Papers.arxiv_2110_10292.cor_conjCliff_repaired`.
* `Papers.arxiv_2110_10292.algoDecide_complete`,
  `Papers.arxiv_2110_10292.algoMin_zero_exact`,
  `Papers.arxiv_2110_10292.reconstructClifford_eq_phase_mul`.
-/

public section

namespace Papers.arxiv_2110_10292

open Matrix Finset Cslib.Quantum

/-! ### Near-identity Pauli-coefficient estimates (`eqn:eI`–`eqn:absE`) -/

/-- Equation (`\label{eqn:eI}`, `main.tex` L465): `1 - ε² ≤ ‖e_I‖`. -/
theorem norm_pauliCoeff_id_ge {n : ℕ} {E : Gate n} {ε : ℝ}
    (hE : (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖) :
    1 - ε ^ 2 ≤ ‖pauliCoeff E.val (pauliId n)‖ := by
  rw [pauliCoeff_id, norm_div]
  have hden : ‖((2 : ℂ) ^ n)‖ = (2 ^ n : ℝ) := by norm_num
  rw [hden, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
  linarith

/-- Equation (`\label{eqn:eNotI_1}`, `main.tex` L467): for $0 \le \epsilon \le 1$,
$\sum_{P \neq \mathbb{I}} |e_P|^2 \le 2\epsilon^2 - \epsilon^4$. -/
theorem sum_norm_sq_pauliCoeff_ne_id_le {n : ℕ} {E : Gate n} {ε : ℝ}
    (hε1 : ε ≤ 1) (hε0 : 0 ≤ ε)
    (hE : (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖) :
    ∑ P ∈ univ.erase (pauliId n), ‖pauliCoeff E.val P‖ ^ 2 ≤ 2 * ε ^ 2 - ε ^ 4 := by
  have heI : 1 - ε ^ 2 ≤ ‖pauliCoeff E.val (pauliId n)‖ := norm_pauliCoeff_id_ge hE
  have h1m : 0 ≤ 1 - ε ^ 2 := by nlinarith
  have hsq : (1 - ε ^ 2) ^ 2 ≤ ‖pauliCoeff E.val (pauliId n)‖ ^ 2 := by nlinarith
  have hsplit := Finset.add_sum_erase univ
    (fun P : PauliLabel n ↦ ‖pauliCoeff E.val P‖ ^ 2) (mem_univ (pauliId n))
  rw [sum_norm_sq_pauliCoeff_eq_one E] at hsplit
  nlinarith

/-- Equation (`\label{eqn:absE}`, `main.tex` L468): for $0 \le \epsilon \le 1$ and
$P \neq \mathbb{I}$, $|e_P| \le \sqrt{2\epsilon^2 - \epsilon^4}$. -/
theorem norm_pauliCoeff_ne_id_le {n : ℕ} {E : Gate n} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hE : (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖)
    {P : PauliLabel n} (hP : P ≠ pauliId n) :
    ‖pauliCoeff E.val P‖ ≤ Real.sqrt (2 * ε ^ 2 - ε ^ 4) := by
  have hsum := sum_norm_sq_pauliCoeff_ne_id_le hε1 hε0 hE
  let f : PauliLabel n → ℝ := fun Q ↦ ‖pauliCoeff E.val Q‖ ^ 2
  have hsingle : f P ≤ ∑ Q ∈ univ.erase (pauliId n), f Q :=
    Finset.single_le_sum (f := f) (fun Q _ ↦ sq_nonneg _) (mem_erase.mpr ⟨hP, mem_univ P⟩)
  have hsq : ‖pauliCoeff E.val P‖ ^ 2 ≤ 2 * ε ^ 2 - ε ^ 4 := hsingle.trans hsum
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt

/-! ### Theorems 3.2 & 3.1 (`thm:coeffEQ`, `thm:coeffEC`) and Counterexamples -/

/-- **Theorem 3.2** (`\label{thm:coeffEQ}`, `main.tex` L495–502, repaired with the sharp upper
bound $\epsilon \le 1$): for $E, Q \in \mathcal{U}_n$ with $|\mathrm{Tr}(E)| \ge 2^n(1-\epsilon^2)$
and $0 \le \epsilon \le 1$, every $P' \in \mathcal{P}_n$ satisfies
$$(1 - \epsilon^2)|q_{P'}| - \sum_{P \neq P'} |q_P|\sqrt{2\epsilon^2 - \epsilon^4}
  \le \left|\frac{\mathrm{Tr}(E Q P')}{2^n}\right|
  \le |q_{P'}| + \sum_{P \neq P'} |q_P|\sqrt{2\epsilon^2 - \epsilon^4}.$$ -/
theorem thm_coeffEQ {n : ℕ} {E Q : Gate n} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hE : (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖) (P' : PauliLabel n) :
    (1 - ε ^ 2) * ‖pauliCoeff Q.val P'‖ -
      (∑ P ∈ univ.erase P', ‖pauliCoeff Q.val P‖ * Real.sqrt (2 * ε ^ 2 - ε ^ 4)) ≤
      ‖(E.val * Q.val * pauliMat P').trace / (2 ^ n : ℂ)‖ ∧
    ‖(E.val * Q.val * pauliMat P').trace / (2 ^ n : ℂ)‖ ≤
      ‖pauliCoeff Q.val P'‖ +
        (∑ P ∈ univ.erase P', ‖pauliCoeff Q.val P‖ * Real.sqrt (2 * ε ^ 2 - ε ^ 4)) := by
  have hexp : (E.val * Q.val * pauliMat P').trace / (2 ^ n : ℂ) =
      pauliCoeff Q.val P' * pauliCoeff E.val (pauliId n) +
      ∑ P ∈ univ.erase P',
        pauliCoeff Q.val P * pauliMulPhase P P' * pauliCoeff E.val (pauliMul P P') := by
    have hQ : Q.val = ∑ P : PauliLabel n, pauliCoeff Q.val P • pauliMat P :=
      matrix_eq_sum_pauliCoeff Q.val
    conv_lhs => rw [hQ]
    rw [Matrix.mul_sum, Finset.sum_mul, trace_sum, Finset.sum_div]
    rw [← Finset.add_sum_erase univ _ (mem_univ P')]
    congr 1
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, pauliMat_mul_self, Matrix.mul_one,
        trace_smul, smul_eq_mul, mul_div_assoc, pauliCoeff_id]
    · refine Finset.sum_congr rfl fun P _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, pauliMat_mul, Matrix.mul_smul,
        trace_smul, smul_eq_mul, trace_smul, smul_eq_mul, mul_div_assoc, mul_div_assoc,
        ← pauliCoeff_eq_trace_div, mul_assoc]
  set S : ℂ := ∑ P ∈ univ.erase P',
    pauliCoeff Q.val P * pauliMulPhase P P' * pauliCoeff E.val (pauliMul P P')
  have hS_le : ‖S‖ ≤ ∑ P ∈ univ.erase P',
      ‖pauliCoeff Q.val P‖ * Real.sqrt (2 * ε ^ 2 - ε ^ 4) := by
    calc ‖S‖
        ≤ ∑ P ∈ univ.erase P',
            ‖pauliCoeff Q.val P * pauliMulPhase P P' * pauliCoeff E.val (pauliMul P P')‖ :=
          norm_sum_le _ _
      _ ≤ ∑ P ∈ univ.erase P', ‖pauliCoeff Q.val P‖ * Real.sqrt (2 * ε ^ 2 - ε ^ 4) := by
          refine Finset.sum_le_sum fun P hP ↦ ?_
          have hne : pauliMul P P' ≠ pauliId n := by
            intro h
            have heq : P = P' := by
              calc P = pauliMul (pauliMul P P') P' := by
                    rw [pauliMul_assoc, pauliMul_self, pauliMul_id_right]
                _ = P' := by rw [h, pauliMul_id_left]
            exact (mem_erase.mp hP).1 heq
          rw [norm_mul, norm_mul, norm_pauliMulPhase, mul_one]
          exact mul_le_mul_of_nonneg_left (norm_pauliCoeff_ne_id_le hε0 hε1 hE hne) (norm_nonneg _)
  have heI_ge : 1 - ε ^ 2 ≤ ‖pauliCoeff E.val (pauliId n)‖ := norm_pauliCoeff_id_ge hE
  have heI_le : ‖pauliCoeff E.val (pauliId n)‖ ≤ 1 := norm_pauliCoeff_le_one E (pauliId n)
  rw [hexp]
  constructor
  · have htri : ‖pauliCoeff Q.val P' * pauliCoeff E.val (pauliId n)‖ - ‖S‖ ≤
        ‖pauliCoeff Q.val P' * pauliCoeff E.val (pauliId n) + S‖ := by
      have h1 := norm_sub_norm_le (pauliCoeff Q.val P' * pauliCoeff E.val (pauliId n)) (-S)
      rwa [norm_neg, sub_neg_eq_add] at h1
    have hmain : (1 - ε ^ 2) * ‖pauliCoeff Q.val P'‖ ≤
        ‖pauliCoeff Q.val P' * pauliCoeff E.val (pauliId n)‖ := by
      rw [norm_mul, mul_comm (1 - ε ^ 2)]
      exact mul_le_mul_of_nonneg_left heI_ge (norm_nonneg _)
    linarith
  · have htri : ‖pauliCoeff Q.val P' * pauliCoeff E.val (pauliId n) + S‖ ≤
        ‖pauliCoeff Q.val P' * pauliCoeff E.val (pauliId n)‖ + ‖S‖ := norm_add_le _ _
    have hmain : ‖pauliCoeff Q.val P' * pauliCoeff E.val (pauliId n)‖ ≤ ‖pauliCoeff Q.val P'‖ := by
      rw [norm_mul]
      calc ‖pauliCoeff Q.val P'‖ * ‖pauliCoeff E.val (pauliId n)‖
          ≤ ‖pauliCoeff Q.val P'‖ * 1 := mul_le_mul_of_nonneg_left heI_le (norm_nonneg _)
        _ = ‖pauliCoeff Q.val P'‖ := mul_one _
    linarith

/-- **Theorem 3.1** (`\label{thm:coeffEC}`, `main.tex` L448–455, repaired with
$0 \le \epsilon \le 1$): for $E \in \mathcal{U}_n$ with $|\mathrm{Tr}(E)| \ge 2^n(1 - \epsilon^2)$
and $C_0 \in \mathcal{C}_n$ with $M = |\{P : r_P \neq 0\}|$ nonzero Pauli coefficients, every
$P_1 \in \mathcal{P}_n$ satisfies:
* if $r_{P_1} \neq 0$, then
  $\frac{1-\epsilon^2}{\sqrt{M}} - \sqrt{M}\sqrt{2\epsilon^2 - \epsilon^4}
   \le |\mathrm{Tr}(E C_0 P_1)/2^n|
   \le \frac{1}{\sqrt{M}} + \sqrt{M}\sqrt{2\epsilon^2 - \epsilon^4}$;
* if $r_{P_1} = 0$, then
  $0 \le |\mathrm{Tr}(E C_0 P_1)/2^n| \le \sqrt{M}\sqrt{2\epsilon^2 - \epsilon^4}$. -/
theorem thm_coeffEC {n : ℕ} {E C₀ : Gate n} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hE : (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖)
    (hC₀ : C₀ ∈ cliffordGroup n) (P₁ : PauliLabel n) :
    let M := (pauliSupport C₀.val).card
    (pauliCoeff C₀.val P₁ ≠ 0 →
      (1 - ε ^ 2) / Real.sqrt M - Real.sqrt M * Real.sqrt (2 * ε ^ 2 - ε ^ 4) ≤
        ‖(E.val * C₀.val * pauliMat P₁).trace / (2 ^ n : ℂ)‖ ∧
      ‖(E.val * C₀.val * pauliMat P₁).trace / (2 ^ n : ℂ)‖ ≤
        1 / Real.sqrt M + Real.sqrt M * Real.sqrt (2 * ε ^ 2 - ε ^ 4)) ∧
    (pauliCoeff C₀.val P₁ = 0 →
      0 ≤ ‖(E.val * C₀.val * pauliMat P₁).trace / (2 ^ n : ℂ)‖ ∧
      ‖(E.val * C₀.val * pauliMat P₁).trace / (2 ^ n : ℂ)‖ ≤
        Real.sqrt M * Real.sqrt (2 * ε ^ 2 - ε ^ 4)) := by
  intro M
  obtain ⟨hM_pos, _, hnorm⟩ := clifford_pauliCoeff_norm_eq_inv_sqrt hC₀
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsum_le :
      (∑ P ∈ univ.erase P₁, ‖pauliCoeff C₀.val P‖ * Real.sqrt (2 * ε ^ 2 - ε ^ 4)) ≤
        Real.sqrt M * Real.sqrt (2 * ε ^ 2 - ε ^ 4) := by
    rw [← Finset.sum_mul]
    have hcoeff_sum : ∑ P ∈ univ.erase P₁, ‖pauliCoeff C₀.val P‖ ≤ Real.sqrt M := by
      have h1 : ∑ P ∈ univ.erase P₁, ‖pauliCoeff C₀.val P‖ ≤
          ∑ P ∈ pauliSupport C₀.val, ‖pauliCoeff C₀.val P‖ := by
        calc ∑ P ∈ univ.erase P₁, ‖pauliCoeff C₀.val P‖
            ≤ ∑ P : PauliLabel n, ‖pauliCoeff C₀.val P‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                (fun _ _ _ ↦ norm_nonneg _)
          _ = ∑ P ∈ pauliSupport C₀.val, ‖pauliCoeff C₀.val P‖ := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun P _ hP ↦ ?_
              rw [mem_pauliSupport_iff, not_not] at hP; simp [hP]
      have h2 : ∑ P ∈ pauliSupport C₀.val, ‖pauliCoeff C₀.val P‖ = Real.sqrt M := by
        have hcongr : ∑ P ∈ pauliSupport C₀.val, ‖pauliCoeff C₀.val P‖ =
            ∑ _P ∈ pauliSupport C₀.val, (1 / Real.sqrt M) :=
          Finset.sum_congr rfl fun P hP ↦ (hnorm P (mem_pauliSupport_iff.mp hP)).2.1
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div, Real.div_sqrt]
      exact h1.trans_eq h2
    exact mul_le_mul_of_nonneg_right hcoeff_sum (Real.sqrt_nonneg _)
  obtain ⟨hlo, hhi⟩ := thm_coeffEQ hε0 hε1 hE P₁
  constructor
  · intro hne
    have hq := (hnorm P₁ hne).2.1
    rw [hq, mul_one_div] at hlo
    rw [hq] at hhi
    exact ⟨by linarith, by linarith⟩
  · intro h0
    rw [h0, norm_zero, zero_add] at hhi
    exact ⟨norm_nonneg _, hhi.trans hsum_le⟩

/-- Adjoint form of Theorem 3.1 used directly in Algorithm 2:
for $W' = e^{i\phi} E^\dagger C_0^\dagger$, $E^\dagger$ satisfies $|\mathrm{Tr}(E^\dagger)| =
|\mathrm{Tr}(E)|$ and $C_0^\dagger \in \mathcal{C}_n$ has the same Pauli support size $M$. -/
theorem thm_coeffEC_adj {n : ℕ} {E C₀ : Gate n} {ε : ℝ} (φ : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hE : (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖)
    (hC₀ : C₀ ∈ cliffordGroup n) (P₁ : PauliLabel n) :
    let M := (pauliSupport C₀.val).card
    let W' : Gate n := phaseGate φ * (E⁻¹ * C₀⁻¹)
    (pauliCoeff C₀.val P₁ ≠ 0 →
      (1 - ε ^ 2) / Real.sqrt M - Real.sqrt M * Real.sqrt (2 * ε ^ 2 - ε ^ 4) ≤
        ‖pauliCoeff W'.val P₁‖ ∧
      ‖pauliCoeff W'.val P₁‖ ≤
        1 / Real.sqrt M + Real.sqrt M * Real.sqrt (2 * ε ^ 2 - ε ^ 4)) ∧
    (pauliCoeff C₀.val P₁ = 0 →
      0 ≤ ‖pauliCoeff W'.val P₁‖ ∧
      ‖pauliCoeff W'.val P₁‖ ≤ Real.sqrt M * Real.sqrt (2 * ε ^ 2 - ε ^ 4)) := by
  intro M W'
  have hEinv : (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖(E⁻¹).val.trace‖ := by
    have htr : (E⁻¹).val.trace = star E.val.trace := by
      have hinv : (E⁻¹).val = E.valᴴ := by simp [star_eq_conjTranspose]
      rw [hinv, Matrix.trace_conjTranspose]
    rwa [htr, norm_star]
  have hC₀inv : C₀⁻¹ ∈ cliffordGroup n := (cliffordGroup n).inv_mem hC₀
  have hsupp_eq : pauliSupport (C₀⁻¹).val = pauliSupport C₀.val := by
    ext P
    have hinv : (C₀⁻¹).val = C₀.valᴴ := by simp [star_eq_conjTranspose]
    simp [mem_pauliSupport_iff, hinv, pauliCoeff_conjTranspose]
  have hcoeff_iff : pauliCoeff (C₀⁻¹).val P₁ ≠ 0 ↔ pauliCoeff C₀.val P₁ ≠ 0 := by
    have hinv : (C₀⁻¹).val = C₀.valᴴ := by simp [star_eq_conjTranspose]
    simp [hinv, pauliCoeff_conjTranspose]
  have hnorm_eq : ‖pauliCoeff W'.val P₁‖ =
      ‖((E⁻¹).val * (C₀⁻¹).val * pauliMat P₁).trace / (2 ^ n : ℂ)‖ := by
    have hW' : W'.val = Complex.exp (Complex.I * φ) • ((E⁻¹).val * (C₀⁻¹).val) := by
      simp [W']
    rw [hW', pauliCoeff_smul, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      pauliCoeff_eq_trace_div]
  have h := thm_coeffEC hε0 hε1 hEinv hC₀inv P₁
  dsimp only at h
  rw [hsupp_eq, ← hnorm_eq] at h
  constructor
  · intro hne; exact h.1 (hcoeff_iff.mpr hne)
  · intro h0
    have h0' : pauliCoeff (C₀⁻¹).val P₁ = 0 := by
      by_contra hne; exact (hcoeff_iff.mp hne) h0
    exact h.2 h0'

/-- Counterexample showing that the literal hypothesis $\epsilon \ge 0$ (without $\epsilon \le 1$)
in Theorems 3.1 and 3.2 (`main.tex` L449, L496) is insufficient: for $n = 1$, $\epsilon = 6/5$,
$E = X$, $C_0 = \mathbb{I}$, and $P_1 = X$, we have $|\mathrm{Tr}(E)| = 0 \ge 2(1 - \epsilon^2)$
and $r_X = 0$, yet $|\mathrm{Tr}(E C_0 X)/2| = 1 > \sqrt{M}\sqrt{2\epsilon^2 - \epsilon^4}$. -/
theorem thm_coeffEC_counterexample_gt_one :
    let E : Gate 1 := pauliGate (singleX 0)
    let C₀ : Gate 1 := 1
    let ε : ℝ := 6 / 5
    let P₁ : PauliLabel 1 := singleX 0
    0 ≤ ε ∧ (2 ^ 1 : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖ ∧
      C₀ ∈ cliffordGroup 1 ∧ pauliCoeff C₀.val P₁ = 0 ∧
      Real.sqrt ((pauliSupport C₀.val).card : ℝ) * Real.sqrt (2 * ε ^ 2 - ε ^ 4) <
        ‖(E.val * C₀.val * pauliMat P₁).trace / (2 ^ 1 : ℂ)‖ := by
  intro E C₀ ε P₁
  have htrE : E.val.trace = 0 := by
    simp [E, trace_pauliMat, singleX_ne_pauliId 0]
  have hrP₁ : pauliCoeff C₀.val P₁ = 0 := by
    have h1 : C₀.val = pauliMat (pauliId 1) := by simp [C₀]
    rw [h1, pauliCoeff_pauliMat]
    simp [P₁, (singleX_ne_pauliId (0 : Fin 1)).symm]
  have hsupp : pauliSupport C₀.val = {pauliId 1} := by
    ext P
    have h1 : C₀.val = pauliMat (pauliId 1) := by simp [C₀]
    rw [mem_pauliSupport_iff, h1, pauliCoeff_pauliMat, Finset.mem_singleton]
    by_cases h : P = pauliId 1 <;> simp [h, eq_comm]
  have hLHS : ‖(E.val * C₀.val * pauliMat P₁).trace / (2 ^ 1 : ℂ)‖ = 1 := by
    have hmul : E.val * C₀.val * pauliMat P₁ = 1 := by
      simp [E, C₀, P₁]
    rw [hmul, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    norm_num
  refine ⟨by norm_num [ε], by rw [htrE, norm_zero]; norm_num [ε], (cliffordGroup 1).one_mem,
    hrP₁, ?_⟩
  rw [hsupp, Finset.card_singleton, Nat.cast_one, Real.sqrt_one, one_mul, hLHS]
  have hsq : (2 * ε ^ 2 - ε ^ 4) < 1 ^ 2 := by norm_num [ε]
  calc Real.sqrt (2 * ε ^ 2 - ε ^ 4) < Real.sqrt (1 ^ 2) :=
        Real.sqrt_lt_sqrt (by norm_num [ε]) hsq
    _ = 1 := by norm_num

private lemma sum_fin1_bool (f : (Fin 1 → Bool) → ℂ) :
    (∑ u : Fin 1 → Bool, f u) = f (fun _ ↦ true) + f (fun _ ↦ false) := by
  let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  refine (Fintype.sum_equiv eqv1 _ (fun b ↦ f (fun _ ↦ b)) (fun u ↦ ?_)).trans
    (Fintype.sum_bool _)
  congr 1; funext i; rw [Fin.eq_zero i]; rfl

/-- Counterexample to the intermediate identity
$|\mathrm{Tr}(E^\dagger C_0^\dagger P_1)| = |\mathrm{Tr}(E C_0 P_1)|$ in Equation
(`\label{eqn:distCliff}`, `main.tex` L444): for $n = 1$, $E = S$, $C_0 = H S$, $P_1 = X$,
$|\mathrm{Tr}(E^\dagger C_0^\dagger X)| = 0 \neq \sqrt{2} = |\mathrm{Tr}(E C_0 X)|$. -/
theorem eqn_distCliff_counterexample :
    let E : Gate 1 := placedS 0
    let C₀ : Gate 1 := placedH 0 * placedS 0
    let P₁ : PauliLabel 1 := singleX 0
    E ∈ cliffordGroup 1 ∧ C₀ ∈ cliffordGroup 1 ∧
      ‖(E.valᴴ * C₀.valᴴ * pauliMat P₁).trace‖ ≠ ‖(E.val * C₀.val * pauliMat P₁).trace‖ := by
  intro E C₀ P₁
  have hS_ent : ∀ y x : Fin 1 → Bool,
      (placedS (0 : Fin 1)).val y x =
        if y 0 = x 0 then (if x 0 then Complex.I else 1) else 0 := fun y x ↦ by
    rw [placedS_eq_place, place_apply, phaseS_apply]
    simp only [Function.comp_apply, wire1_apply]
    have hiff : ∀ j : Fin 1, (¬∃ i : Fin 1, (0 : Fin 1) = j) → y j = x j := fun j hj ↦
      (hj ⟨0, (Fin.eq_zero j).symm⟩).elim
    simp only [eq_true hiff, ↓reduceIte]
  have hH_ent : ∀ y x : Fin 1 → Bool,
      (placedH (0 : Fin 1)).val y x =
        (if y 0 && x 0 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := fun y x ↦ by
    rw [placedH_eq_place, place_apply, Gate.hadamard_apply]
    simp only [Function.comp_apply, wire1_apply]
    have hiff : ∀ j : Fin 1, (¬∃ i : Fin 1, (0 : Fin 1) = j) → y j = x j := fun j hj ↦
      (hj ⟨0, (Fin.eq_zero j).symm⟩).elim
    simp only [eq_true hiff, ↓reduceIte]
  have hX_ent : ∀ y x : Fin 1 → Bool,
      pauliMat P₁ y x = if y 0 = !x 0 then 1 else 0 := fun y x ↦ by
    rw [pauliMat_apply, Fin.prod_univ_one]
    simp [P₁, Cslib.Quantum.pauliX_apply]
  have hLHS : (E.valᴴ * C₀.valᴴ * pauliMat P₁).trace = 0 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, E, C₀, Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_apply,
      conjTranspose_apply, sum_fin1_bool, hS_ent, hH_ent, hX_ent]
    simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, ↓reduceIte, Complex.star_def, map_one, map_zero,
      Complex.conj_I, Complex.conj_ofReal, map_mul, map_neg]
    linear_combination (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I_sq
  have hRHS : (E.val * C₀.val * pauliMat P₁).trace =
      2 * Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, E, C₀, Submonoid.coe_mul, Matrix.mul_apply,
      sum_fin1_bool, hS_ent, hH_ent, hX_ent]
    simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, ↓reduceIte]
    ring
  refine ⟨placedS_mem_cliffordGroup 0,
    (cliffordGroup 1).mul_mem (placedH_mem_cliffordGroup 0) (placedS_mem_cliffordGroup 0), ?_⟩
  rw [hLHS, hRHS, norm_zero]
  intro h0
  have hne : (2 : ℂ) * Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
  exact hne (norm_eq_zero.mp h0.symm)

/-! ### Amplitude-gap separation threshold (`main.tex` L507–529) -/

/-- Exact separation criterion (`main.tex` L512–520): for $M \ge 1$ and $0 \le \epsilon \le 1$,
$$\frac{1 - \epsilon^2}{\sqrt{M}} - 2\sqrt{M(2\epsilon^2 - \epsilon^4)} > 0
  \iff \epsilon^2 < 1 - \sqrt{1 - \frac{1}{1 + 4M^2}}.$$ -/
theorem amplitude_gap_pos_iff {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    0 < (1 - ε ^ 2) / Real.sqrt M - 2 * Real.sqrt ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4)) ↔
      ε ^ 2 < 1 - Real.sqrt (1 - 1 / (1 + 4 * (M : ℝ) ^ 2)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsqrtM : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have h1m : 0 ≤ 1 - ε ^ 2 := by nlinarith
  have h2m : 0 ≤ 2 * ε ^ 2 - ε ^ 4 := by nlinarith
  have hden_pos : (0 : ℝ) < 1 + 4 * (M : ℝ) ^ 2 := by positivity
  have hrad_nn : 0 ≤ 1 - 1 / (1 + 4 * (M : ℝ) ^ 2) := by
    have : 1 / (1 + 4 * (M : ℝ) ^ 2) ≤ 1 := (div_le_one hden_pos).mpr (by nlinarith)
    linarith
  have hiff1 : 0 < (1 - ε ^ 2) / Real.sqrt M - 2 * Real.sqrt ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4)) ↔
      2 * Real.sqrt ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4)) < (1 - ε ^ 2) / Real.sqrt M := sub_pos
  rw [hiff1]
  have hiff2 : 2 * Real.sqrt ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4)) < (1 - ε ^ 2) / Real.sqrt M ↔
      (2 * Real.sqrt ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4))) ^ 2 < ((1 - ε ^ 2) / Real.sqrt M) ^ 2 := by
    constructor
    · intro h
      have hnn : 0 ≤ 2 * Real.sqrt ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4)) := by positivity
      nlinarith
    · intro h
      have hnn1 : 0 ≤ 2 * Real.sqrt ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4)) := by positivity
      have hnn2 : 0 ≤ (1 - ε ^ 2) / Real.sqrt M := div_nonneg h1m (le_of_lt hsqrtM)
      nlinarith
  rw [hiff2, mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hMpos) h2m), div_pow,
    Real.sq_sqrt (le_of_lt hMpos), lt_div_iff₀ hMpos]
  have hpoly : 2 ^ 2 * ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4)) * (M : ℝ) < (1 - ε ^ 2) ^ 2 ↔
      1 - 1 / (1 + 4 * (M : ℝ) ^ 2) < (1 - ε ^ 2) ^ 2 := by
    have hfrac : 1 - 1 / (1 + 4 * (M : ℝ) ^ 2) =
        4 * (M : ℝ) ^ 2 / (1 + 4 * (M : ℝ) ^ 2) := by
      field_simp [ne_of_gt hden_pos]
      ring
    rw [hfrac, div_lt_iff₀ hden_pos]
    constructor <;> intro h <;> nlinarith
  rw [hpoly]
  constructor
  · intro h
    have hsq : Real.sqrt (1 - 1 / (1 + 4 * (M : ℝ) ^ 2)) < Real.sqrt ((1 - ε ^ 2) ^ 2) :=
      Real.sqrt_lt_sqrt hrad_nn h
    rw [Real.sqrt_sq h1m] at hsq
    linarith
  · intro h
    have hlt : Real.sqrt (1 - 1 / (1 + 4 * (M : ℝ) ^ 2)) < 1 - ε ^ 2 := by linarith
    have hnn := Real.sqrt_nonneg (1 - 1 / (1 + 4 * (M : ℝ) ^ 2))
    calc 1 - 1 / (1 + 4 * (M : ℝ) ^ 2)
        = (Real.sqrt (1 - 1 / (1 + 4 * (M : ℝ) ^ 2))) ^ 2 := (Real.sq_sqrt hrad_nn).symm
      _ < (1 - ε ^ 2) ^ 2 := by nlinarith

/-- Witness showing that the threshold $\epsilon \le 0.3249$ computed at $M = 1$ in `main.tex`
L525–528 is NOT sufficient for $M \ge 2$: at $M = 2$ and $\epsilon = 3/10 < 0.3249$, the
amplitude gap is strictly negative. -/
theorem amplitude_gap_M2_counterexample :
    let M : ℕ := 2
    let ε : ℝ := 3 / 10
    ε < 3249 / 10000 ∧
      (1 - ε ^ 2) / Real.sqrt M - 2 * Real.sqrt ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4)) < 0 := by
  intro M ε
  refine ⟨by norm_num [ε], ?_⟩
  have hnot : ¬(0 < (1 - ε ^ 2) / Real.sqrt M - 2 * Real.sqrt ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4))) := by
    rw [amplitude_gap_pos_iff (M := 2) (by norm_num) (by norm_num [ε]) (by norm_num [ε])]
    push Not
    have hrad : (91 / 100 : ℝ) ^ 2 ≤ 1 - 1 / (1 + 4 * ((2 : ℕ) : ℝ) ^ 2) := by norm_num
    have hsqrt : (91 / 100 : ℝ) ≤ Real.sqrt (1 - 1 / (1 + 4 * ((2 : ℕ) : ℝ) ^ 2)) := by
      calc (91 / 100 : ℝ) = Real.sqrt ((91 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (1 - 1 / (1 + 4 * ((2 : ℕ) : ℝ) ^ 2)) := Real.sqrt_le_sqrt hrad
    linarith [show ε ^ 2 = 9 / 100 by norm_num [ε]]
  have hne : (1 - ε ^ 2) / Real.sqrt M - 2 * Real.sqrt ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4)) ≠ 0 := by
    intro heq
    have h1 : (1 - ε ^ 2) / Real.sqrt 2 = 2 * Real.sqrt (2 * (2 * ε ^ 2 - ε ^ 4)) := by
      simpa [M] using sub_eq_zero.mp heq
    have hsq := congrArg (· ^ 2) h1
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num [ε])] at hsq
    norm_num [ε] at hsq
  have hle : (1 - ε ^ 2) / Real.sqrt M - 2 * Real.sqrt ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4)) ≤ 0 :=
    le_of_not_gt hnot
  exact lt_of_le_of_ne hle hne

/-! ### Theorem 3.3 (`thm:conj`) and Corollary 3.1 (`cor:conjCliff`): Counterexamples & Repairs -/

/-- Explicit 1-qubit error unitary $E_0 = \mathrm{diag}\!\left(\frac{99 - i\sqrt{199}}{100},
\frac{99 + i\sqrt{199}}{100}\right)$ with $|\mathrm{Tr}(E_0)| = 2(1 - (1/10)^2)$. -/
private noncomputable def errWitness : Gate 1 :=
  let c : ℝ := 99 / 100
  let s : ℝ := Real.sqrt 199 / 100
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then
        if x 0 then (c : ℂ) + (s : ℂ) * Complex.I else (c : ℂ) - (s : ℂ) * Complex.I
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [star_eq_conjTranspose, conjTranspose_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    refine (Fintype.sum_equiv eqv1 _ (fun b : Bool ↦
      (if y 0 = b then
        if b then (c : ℂ) + (s : ℂ) * Complex.I else (c : ℂ) - (s : ℂ) * Complex.I
      else 0) *
      star (if x 0 = b then
        if b then (c : ℂ) + (s : ℂ) * Complex.I else (c : ℂ) - (s : ℂ) * Complex.I
      else 0)) (fun _ ↦ rfl)).trans ?_
    rw [Fintype.sum_bool]
    have hiff : (y = x) ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hiff rfl rfl]
    have hcs : ((c : ℂ) ^ 2 + (s : ℂ) ^ 2) = 1 := by
      have hr : c ^ 2 + s ^ 2 = 1 := by
        dsimp only [c, s]
        rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact_mod_cast hr
    cases y 0 <;> cases x 0 <;>
      simp only [Complex.star_def, map_zero, map_add, map_sub, map_mul, Complex.conj_ofReal,
        Complex.conj_I, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        mul_zero, zero_mul, add_zero, zero_add] <;>
      linear_combination hcs - (s : ℂ) ^ 2 * Complex.I_sq⟩

private lemma errWitness_trace :
    ‖errWitness.val.trace‖ = (2 ^ 1 : ℝ) * (1 - (1 / 10 : ℝ) ^ 2) := by
  let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have htr : errWitness.val.trace = ((198 / 100 : ℝ) : ℂ) := by
    rw [Matrix.trace]
    refine (Fintype.sum_equiv eqv1 _ (fun b : Bool ↦
      if b then ((99 / 100 : ℝ) : ℂ) + ((Real.sqrt 199 / 100 : ℝ) : ℂ) * Complex.I
      else ((99 / 100 : ℝ) : ℂ) - ((Real.sqrt 199 / 100 : ℝ) : ℂ) * Complex.I)
      (fun u ↦ by simp [errWitness, eqv1])).trans ?_
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    push_cast; ring
  rw [htr, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  norm_num

private lemma errWitness_conj_X_traces :
    (errWitness.valᴴ * pauliMat (singleX 0) * errWitness.val * pauliMat (singleX 0)).trace /
        (2 ^ 1 : ℂ) = ((9602 / 10000 : ℝ) : ℂ) ∧
    (errWitness.valᴴ * pauliMat (singleX 0) * errWitness.val * pauliMat (singleY 0)).trace /
        (2 ^ 1 : ℂ) = ((-198 * Real.sqrt 199 / 10000 : ℝ) : ℂ) := by
  have hX : ∀ y x : Fin 1 → Bool, pauliMat (singleX 0) y x = if y 0 = !x 0 then 1 else 0 :=
    fun y x ↦ by rw [pauliMat_apply, Fin.prod_univ_one]; simp [Cslib.Quantum.pauliX_apply]
  have hY : ∀ y x : Fin 1 → Bool,
      pauliMat (singleY 0) y x =
        if y 0 = !x 0 then (if x 0 then -Complex.I else Complex.I) else 0 := fun y x ↦ by
    rw [pauliMat_apply, Fin.prod_univ_one]
    simp only [singleY_self, SinglePauli.toMatrix_Y, Cslib.Quantum.pauliY_apply]
    cases y 0 <;> cases x 0 <;> simp
  have hsq : ((Real.sqrt 199 : ℝ) : ℂ) ^ 2 = 199 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 199)
  constructor
  · rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, sum_fin1_bool, hX,
      errWitness, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false, Bool.not_true,
      Bool.not_false, ↓reduceIte, Complex.star_def, map_add, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination -(1 / 10000 : ℂ) * hsq +
      ((Real.sqrt 199 : ℝ) : ℂ) ^ 2 * (1 / 10000 : ℂ) * Complex.I_sq
  · rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, sum_fin1_bool, hX, hY,
      errWitness, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false, Bool.not_true,
      Bool.not_false, ↓reduceIte, Complex.star_def, map_add, map_sub, map_mul,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination ((Real.sqrt 199 : ℝ) : ℂ) * (99 / 5000 : ℂ) * Complex.I_sq

/-- Counterexample refuting the literal lower bound of Corollary 3.1 (`\label{cor:conjCliff}`,
`main.tex` L637): at $n = 1$, $\epsilon = 1/10$, $Q = \mathbb{I} \in \mathcal{C}_1$,
$P' = P'' = \overline{P} = X$, there exists $E \in \mathcal{U}_1$ with
$|\mathrm{Tr}(E)| = 2(1 - \epsilon^2)$ yet
$|\mathrm{Tr}((E^\dagger X E) X)| / 2 = 0.9602 < 0.9701 = 1 - 3\epsilon^2 + \epsilon^4$. -/
theorem cor_conjCliff_counterexample_lower :
    let Q : Gate 1 := 1
    let ε : ℝ := 1 / 10
    let P' : PauliLabel 1 := singleX 0
    ∃ E : Gate 1, 0 ≤ ε ∧ ε ≤ 1 ∧ (2 ^ 1 : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖ ∧
      Q ∈ cliffordGroup 1 ∧ Q.val * pauliMat P' * Q.valᴴ = pauliMat P' ∧
      ‖(E.valᴴ * (Q.val * pauliMat P' * Q.valᴴ) * E.val * pauliMat P').trace / (2 ^ 1 : ℂ)‖ <
        1 - 3 * ε ^ 2 + ε ^ 4 := by
  intro Q ε P'
  refine ⟨errWitness, by norm_num [ε], by norm_num [ε], by rw [errWitness_trace],
    (cliffordGroup 1).one_mem, by simp [Q], ?_⟩
  have h1 := errWitness_conj_X_traces.1
  simp only [Q, Submonoid.coe_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, P']
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  norm_num [ε]

/-- Counterexample refuting the literal `else` upper bound of BOTH Corollary 3.1
(`\label{cor:conjCliff}`, `main.tex` L638) and Theorem 3.3 (`\label{thm:conj}`, `main.tex` L610):
at $n = 1$, $\epsilon = 1/10$, $Q = \mathbb{I}$, $P' = X$, $\overline{P} = Y$, there exists
$E \in \mathcal{U}_1$ with $|\mathrm{Tr}(E)| = 2(1 - \epsilon^2)$ yet
$|\mathrm{Tr}((E^\dagger X E) Y)| / 2 = \frac{198\sqrt{199}}{10000} > 0.0199 =
2\epsilon^2 - \epsilon^4$. -/
theorem cor_conjCliff_counterexample_else :
    let Q : Gate 1 := 1
    let ε : ℝ := 1 / 10
    let P' : PauliLabel 1 := singleX 0
    let Pbar : PauliLabel 1 := singleY 0
    ∃ E : Gate 1, 0 ≤ ε ∧ ε ≤ 1 ∧ (2 ^ 1 : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖ ∧
      Q ∈ cliffordGroup 1 ∧ Pbar ≠ P' ∧
      pauliCoeff (Q.val * pauliMat P' * Q.valᴴ) Pbar = 0 ∧
      2 * ε ^ 2 - ε ^ 4 <
        ‖(E.valᴴ * (Q.val * pauliMat P' * Q.valᴴ) * E.val * pauliMat Pbar).trace /
          (2 ^ 1 : ℂ)‖ := by
  intro Q ε P' Pbar
  have hne : Pbar ≠ P' := by
    intro h; have := congrFun h 0; simp [Pbar, P'] at this
  refine ⟨errWitness, by norm_num [ε], by norm_num [ε], by rw [errWitness_trace],
    (cliffordGroup 1).one_mem, hne, ?_, ?_⟩
  · simp [Q, pauliCoeff_pauliMat, hne.symm]
  · have h2 := errWitness_conj_X_traces.2
    simp only [Q, Submonoid.coe_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, P', Pbar]
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by
      have : (0 : ℝ) < Real.sqrt 199 := Real.sqrt_pos.mpr (by norm_num)
      linarith)]
    have hsqrt14 : (14 : ℝ) < Real.sqrt 199 := by
      have : (14 : ℝ) ^ 2 < 199 := by norm_num
      calc (14 : ℝ) = Real.sqrt ((14 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 199 := Real.sqrt_lt_sqrt (by norm_num) this
    norm_num [ε]
    linarith

/-- Counterexample refuting BOTH the upper and lower bounds in the nonzero case of Theorem 3.3
(`\label{thm:conj}`, `main.tex` L609): at $n = 1$, $\epsilon = 1/10$, $Q = T$, $P' = X$
(where $T X T^\dagger = \frac{1}{\sqrt{2}} X + \frac{1}{\sqrt{2}} Y$), there exists
$E \in \mathcal{U}_1$ with $|\mathrm{Tr}(E)| = 2(1 - \epsilon^2)$ such that
$|\mathrm{Tr}((E^\dagger T X T^\dagger E) X)| / 2 > |\alpha_X|$ and
$|\mathrm{Tr}((E^\dagger T X T^\dagger E) Y)| / 2 < |\alpha_Y|(1 - 3\epsilon^2 + \epsilon^4)$. -/
theorem thm_conj_counterexample_nonzero :
    let Q : Gate 1 := placedT 0
    let ε : ℝ := 1 / 10
    let P' : PauliLabel 1 := singleX 0
    let A := Q.val * pauliMat P' * Q.valᴴ
    ∃ E : Gate 1, 0 ≤ ε ∧ ε ≤ 1 ∧ (2 ^ 1 : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖ ∧
      pauliCoeff A (singleX 0) ≠ 0 ∧ pauliCoeff A (singleY 0) ≠ 0 ∧
      ‖pauliCoeff A (singleX 0)‖ <
        ‖(E.valᴴ * A * E.val * pauliMat (singleX 0)).trace / (2 ^ 1 : ℂ)‖ ∧
      ‖(E.valᴴ * A * E.val * pauliMat (singleY 0)).trace / (2 ^ 1 : ℂ)‖ <
        ‖pauliCoeff A (singleY 0)‖ * (1 - 3 * ε ^ 2 + ε ^ 4) := by
  intro Q ε P' A
  have hQ_ent : ∀ y x : Fin 1 → Bool,
      Q.val y x = if y 0 = x 0 then
        (if x 0 then Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) else 1) else 0 := fun y x ↦ by
    rw [show Q = placedT 0 from rfl, placedT_eq_place, place_apply, Gate.phaseT_apply]
    simp only [Function.comp_apply, wire1_apply]
    have hiff : ∀ j : Fin 1, (¬∃ i : Fin 1, (0 : Fin 1) = j) → y j = x j := fun j hj ↦
      (hj ⟨0, (Fin.eq_zero j).symm⟩).elim
    simp only [eq_true hiff, ↓reduceIte]
  have hX : ∀ y x : Fin 1 → Bool, pauliMat (singleX 0) y x = if y 0 = !x 0 then 1 else 0 :=
    fun y x ↦ by rw [pauliMat_apply, Fin.prod_univ_one]; simp [Cslib.Quantum.pauliX_apply]
  have hY : ∀ y x : Fin 1 → Bool,
      pauliMat (singleY 0) y x =
        if y 0 = !x 0 then (if x 0 then -Complex.I else Complex.I) else 0 := fun y x ↦ by
    rw [pauliMat_apply, Fin.prod_univ_one]
    simp only [singleY_self, SinglePauli.toMatrix_Y, Cslib.Quantum.pauliY_apply]
    cases y 0 <;> cases x 0 <;> simp
  have hexp_val : Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hA_eq : A = ((Real.sqrt 2 / 2 : ℝ) : ℂ) • pauliMat (singleX 0) +
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) • pauliMat (singleY 0) := by
    ext y x
    simp only [A, Matrix.mul_apply, conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, sum_fin1_bool, hQ_ent, hX, hY, P', hexp_val]
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false, ↓reduceIte,
        Complex.star_def, map_add, map_mul, map_one, map_zero, Complex.conj_ofReal,
        Complex.conj_I] <;> ring
  have hneXY : singleX (0 : Fin 1) ≠ singleY 0 := by
    intro h; have := congrFun h 0; simp at this
  have hαX : pauliCoeff A (singleX 0) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [hA_eq, pauliCoeff_add, pauliCoeff_smul, pauliCoeff_smul, pauliCoeff_pauliMat,
      pauliCoeff_pauliMat]
    simp [hneXY.symm]
  have hαY : pauliCoeff A (singleY 0) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    rw [hA_eq, pauliCoeff_add, pauliCoeff_smul, pauliCoeff_smul, pauliCoeff_pauliMat,
      pauliCoeff_pauliMat]
    simp [hneXY]
  have hY_traces :
      (errWitness.valᴴ * pauliMat (singleY 0) * errWitness.val * pauliMat (singleX 0)).trace /
          (2 ^ 1 : ℂ) = ((198 * Real.sqrt 199 / 10000 : ℝ) : ℂ) ∧
      (errWitness.valᴴ * pauliMat (singleY 0) * errWitness.val * pauliMat (singleY 0)).trace /
          (2 ^ 1 : ℂ) = ((9602 / 10000 : ℝ) : ℂ) := by
    have hsq : ((Real.sqrt 199 : ℝ) : ℂ) ^ 2 = 199 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 199)
    constructor
    · rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, sum_fin1_bool, hX, hY,
        errWitness, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false, Bool.not_true,
        Bool.not_false, ↓reduceIte, Complex.star_def, map_add, map_sub, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      push_cast
      linear_combination -((Real.sqrt 199 : ℝ) : ℂ) * (99 / 5000 : ℂ) * Complex.I_sq
    · rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, sum_fin1_bool, hY,
        errWitness, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false, Bool.not_true,
        Bool.not_false, ↓reduceIte, Complex.star_def, map_add, map_sub, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      push_cast
      linear_combination -(1 / 10000 : ℂ) * hsq - (9801 / 10000 : ℂ) * Complex.I_sq -
        ((Real.sqrt 199 : ℝ) : ℂ) ^ 2 * (1 / 10000 : ℂ) * (Complex.I ^ 2 - 1) * Complex.I_sq
  have htr_X : (errWitness.valᴴ * A * errWitness.val * pauliMat (singleX 0)).trace / (2 ^ 1 : ℂ) =
      (((Real.sqrt 2 / 2) * ((9602 + 198 * Real.sqrt 199) / 10000) : ℝ) : ℂ) := by
    rw [hA_eq, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, trace_add, add_div]
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_div_assoc]
    rw [errWitness_conj_X_traces.1, hY_traces.1]
    push_cast; ring
  have htr_Y : (errWitness.valᴴ * A * errWitness.val * pauliMat (singleY 0)).trace / (2 ^ 1 : ℂ) =
      (((Real.sqrt 2 / 2) * ((9602 - 198 * Real.sqrt 199) / 10000) : ℝ) : ℂ) := by
    rw [hA_eq, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, trace_add, add_div]
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_div_assoc]
    rw [errWitness_conj_X_traces.2, hY_traces.2]
    push_cast; ring
  have hrt2 : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have h14 : (14 : ℝ) < Real.sqrt 199 := by
    calc (14 : ℝ) = Real.sqrt ((14 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 199 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h15 : Real.sqrt 199 < 15 := by
    calc Real.sqrt 199 < Real.sqrt ((15 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 15 := Real.sqrt_sq (by norm_num)
  refine ⟨errWitness, by norm_num [ε], by norm_num [ε], by rw [errWitness_trace], ?_, ?_, ?_, ?_⟩
  · rw [hαX]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hrt2)
  · rw [hαY]; exact Complex.ofReal_ne_zero.mpr (ne_of_gt hrt2)
  · rw [hαX, htr_X, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hrt2), Real.norm_of_nonneg (by nlinarith)]
    nlinarith
  · rw [hαY, htr_Y, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hrt2), Real.norm_of_nonneg (by nlinarith)]
    norm_num [ε]
    nlinarith

/-- **Repaired Theorem 3.3** (`\label{thm:conj}`, sharp $O(\epsilon)$ Hilbert-Schmidt bound):
for any $E, Q \in \mathcal{U}_n$ with $|\mathrm{Tr}(E)| \ge 2^n(1 - \epsilon^2)$ and
$\epsilon \ge 0$, and any $P', \overline{P} \in \mathcal{P}_n$,
$$\left|\frac{\mathrm{Tr}((E^\dagger Q P' Q^\dagger E)\overline{P})}{2^n} - \alpha_{\overline{P}}
  \right| \le 2\sqrt{2}\,\epsilon,$$
where $\alpha_{\overline{P}} = \mathrm{Tr}((Q P' Q^\dagger)\overline{P})/2^n$. -/
theorem thm_conj_repaired {n : ℕ} {E Q : Gate n} {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hE : (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖)
    (P' Pbar : PauliLabel n) :
    let A := Q.val * pauliMat P' * Q.valᴴ
    let α := pauliCoeff A Pbar
    ‖(E.valᴴ * A * E.val * pauliMat Pbar).trace / (2 ^ n : ℂ) - α‖ ≤ 2 * Real.sqrt 2 * ε ∧
    ‖α‖ - 2 * Real.sqrt 2 * ε ≤
      ‖(E.valᴴ * A * E.val * pauliMat Pbar).trace / (2 ^ n : ℂ)‖ ∧
    ‖(E.valᴴ * A * E.val * pauliMat Pbar).trace / (2 ^ n : ℂ)‖ ≤
      min 1 (‖α‖ + 2 * Real.sqrt 2 * ε) := by
  intro A α
  -- Phase-rotate E so its identity Pauli coefficient is nonnegative real
  let φ : ℝ := -Complex.arg (pauliCoeff E.val (pauliId n))
  let E' : Gate n := phaseGate φ * E
  have hE'_conj : E'.valᴴ * A * E'.val = E.valᴴ * A * E.val := by
    have hph : star (Complex.exp (Complex.I * φ)) * Complex.exp (Complex.I * φ) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have h0 : (starRingEnd ℂ) (Complex.I * (φ : ℂ)) + Complex.I * (φ : ℂ) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [h0, Complex.exp_zero]
    simp only [E', Submonoid.coe_mul, coe_phaseGate, Matrix.smul_mul, Matrix.one_mul,
      conjTranspose_smul, Matrix.mul_smul, smul_smul, mul_comm (Complex.exp _), hph, one_smul]
  have heI' : pauliCoeff E'.val (pauliId n) = (‖pauliCoeff E.val (pauliId n)‖ : ℂ) := by
    have hE'val : E'.val = Complex.exp (Complex.I * φ) • E.val := by simp [E']
    rw [hE'val, pauliCoeff_smul]
    set z := pauliCoeff E.val (pauliId n)
    have harg := Complex.norm_mul_exp_arg_mul_I z
    have h1 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) =
        1 := by
      rw [← Complex.exp_add]
      have h0 : Complex.I * (φ : ℂ) + (Complex.arg z : ℂ) * Complex.I = 0 := by
        dsimp only [φ]; push_cast; ring
      rw [h0, Complex.exp_zero]
    calc Complex.exp (Complex.I * (φ : ℂ)) * z
        = Complex.exp (Complex.I * (φ : ℂ)) *
            ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by rw [harg]
      _ = (‖z‖ : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) *
            Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by ring
      _ = (‖z‖ : ℂ) := by rw [h1, mul_one]
  -- Bound the normalized HS norm of (E' - 1) by √2 · ε
  have hHS_E' : Real.sqrt (∑ P : PauliLabel n, ‖pauliCoeff (E'.val - 1) P‖ ^ 2) ≤
      Real.sqrt 2 * ε := by
    have hsum_eq : (∑ P : PauliLabel n, ‖pauliCoeff (E'.val - 1) P‖ ^ 2) =
        2 * (1 - ‖pauliCoeff E.val (pauliId n)‖) := by
      have hsub : ∀ P : PauliLabel n, pauliCoeff (E'.val - 1) P =
          pauliCoeff E'.val P - if P = pauliId n then 1 else 0 := fun P ↦ by
        have h1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliMat (pauliId n) :=
          (pauliMat_id n).symm
        rw [sub_eq_add_neg, pauliCoeff_add, show -1 = (-1 : ℂ) • (1 : Matrix _ _ ℂ) by simp,
          pauliCoeff_smul, h1, pauliCoeff_pauliMat]
        by_cases h : P = pauliId n <;> simp [h, eq_comm, sub_eq_add_neg]
      rw [← Finset.add_sum_erase univ _ (mem_univ (pauliId n))]
      have hid : ‖pauliCoeff (E'.val - 1) (pauliId n)‖ ^ 2 =
          (1 - ‖pauliCoeff E.val (pauliId n)‖) ^ 2 := by
        rw [hsub, heI']
        simp only [↓reduceIte]
        rw [show ((‖pauliCoeff E.val (pauliId n)‖ : ℂ) - 1) =
            (((‖pauliCoeff E.val (pauliId n)‖ - 1 : ℝ) : ℂ)) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
        ring
      have hrest : ∑ P ∈ univ.erase (pauliId n), ‖pauliCoeff (E'.val - 1) P‖ ^ 2 =
          1 - ‖pauliCoeff E.val (pauliId n)‖ ^ 2 := by
        have hcongr : ∑ P ∈ univ.erase (pauliId n), ‖pauliCoeff (E'.val - 1) P‖ ^ 2 =
            ∑ P ∈ univ.erase (pauliId n), ‖pauliCoeff E'.val P‖ ^ 2 := by
          refine Finset.sum_congr rfl fun P hP ↦ ?_
          rw [hsub]
          simp only [(mem_erase.mp hP).1, ↓reduceIte, sub_zero]
        rw [hcongr]
        have hsplit := Finset.add_sum_erase univ
          (fun P : PauliLabel n ↦ ‖pauliCoeff E'.val P‖ ^ 2) (mem_univ (pauliId n))
        rw [sum_norm_sq_pauliCoeff_eq_one E', heI', Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _)] at hsplit
        linarith
      rw [hid, hrest]; ring
    rw [hsum_eq]
    have hle : 2 * (1 - ‖pauliCoeff E.val (pauliId n)‖) ≤ 2 * ε ^ 2 := by
      have := norm_pauliCoeff_id_ge hE
      linarith
    calc Real.sqrt (2 * (1 - ‖pauliCoeff E.val (pauliId n)‖))
        ≤ Real.sqrt (2 * ε ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 2 * Real.sqrt (ε ^ 2) := Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * ε := by rw [Real.sqrt_sq hε0]
  -- Unitaries for Cauchy-Schwarz
  let U₁ : Gate n := Q * pauliGate P' * Q⁻¹ * E' * pauliGate Pbar
  let U₂ : Gate n := (Q * pauliGate P' * Q⁻¹)⁻¹ * pauliGate Pbar
  have hA_unit : A = (Q * pauliGate P' * Q⁻¹).val := by
    simp [A, star_eq_conjTranspose]
  have hdiff : (E.valᴴ * A * E.val * pauliMat Pbar).trace / (2 ^ n : ℂ) - α =
      ((E'.val - 1)ᴴ * U₁.val).trace / (2 ^ n : ℂ) +
      (U₂.valᴴ * (E'.val - 1)).trace / (2 ^ n : ℂ) := by
    rw [← hE'_conj, show α = (A * pauliMat Pbar).trace / (2 ^ n : ℂ) from
      pauliCoeff_eq_trace_div A Pbar]
    have hU₁ : U₁.val = A * E'.val * pauliMat Pbar := by
      simp [U₁, hA_unit, Matrix.mul_assoc]
    have hU₂ : U₂.valᴴ = pauliMat Pbar * A := by
      have hA_herm : Aᴴ = A := by
        simp [A, conjTranspose_mul, conjTranspose_pauliMat, Matrix.mul_assoc]
      have hinv : ((Q * pauliGate P' * Q⁻¹)⁻¹).val = Aᴴ := by
        simp [hA_unit, star_eq_conjTranspose]
      rw [show U₂.val = ((Q * pauliGate P' * Q⁻¹)⁻¹).val * pauliMat Pbar by simp [U₂],
        conjTranspose_mul, conjTranspose_pauliMat, hinv, Matrix.conjTranspose_conjTranspose]
    rw [hU₁, hU₂, ← add_div, ← sub_div, ← trace_sub]
    congr 1
    have htr2 : (pauliMat Pbar * A * (E'.val - 1)).trace =
        (A * (E'.val - 1) * pauliMat Pbar).trace := by
      rw [Matrix.mul_assoc (pauliMat Pbar), Matrix.trace_mul_comm (pauliMat Pbar)]
    rw [htr2, ← trace_add]
    congr 1
    simp only [conjTranspose_sub, conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hbound : ‖(E.valᴴ * A * E.val * pauliMat Pbar).trace / (2 ^ n : ℂ) - α‖ ≤
      2 * Real.sqrt 2 * ε := by
    rw [hdiff]
    have h1 := norm_trace_conjTranspose_mul_div_le (E'.val - 1) U₁.val
    have h2 := norm_trace_conjTranspose_mul_div_le U₂.val (E'.val - 1)
    rw [sum_norm_sq_pauliCoeff_eq_one U₁, Real.sqrt_one, mul_one] at h1
    rw [sum_norm_sq_pauliCoeff_eq_one U₂, Real.sqrt_one, one_mul] at h2
    calc ‖((E'.val - 1)ᴴ * U₁.val).trace / (2 ^ n : ℂ) +
            (U₂.valᴴ * (E'.val - 1)).trace / (2 ^ n : ℂ)‖
        ≤ ‖((E'.val - 1)ᴴ * U₁.val).trace / (2 ^ n : ℂ)‖ +
          ‖(U₂.valᴴ * (E'.val - 1)).trace / (2 ^ n : ℂ)‖ := norm_add_le _ _
      _ ≤ Real.sqrt 2 * ε + Real.sqrt 2 * ε := add_le_add (h1.trans hHS_E') (h2.trans hHS_E')
      _ = 2 * Real.sqrt 2 * ε := by ring
  have hle1 : ‖(E.valᴴ * A * E.val * pauliMat Pbar).trace / (2 ^ n : ℂ)‖ ≤ 1 := by
    let Uconj : Gate n := E⁻¹ * (Q * pauliGate P' * Q⁻¹) * E
    have hUc : Uconj.val = E.valᴴ * A * E.val := by
      simp [Uconj, hA_unit, star_eq_conjTranspose, Matrix.mul_assoc]
    rw [← hUc, ← pauliCoeff_eq_trace_div]
    exact norm_pauliCoeff_le_one Uconj Pbar
  have hlo : ‖α‖ - 2 * Real.sqrt 2 * ε ≤
      ‖(E.valᴴ * A * E.val * pauliMat Pbar).trace / (2 ^ n : ℂ)‖ := by
    have htri := norm_sub_norm_le α ((E.valᴴ * A * E.val * pauliMat Pbar).trace / (2 ^ n : ℂ))
    rw [norm_sub_rev] at htri
    linarith
  have hhi : ‖(E.valᴴ * A * E.val * pauliMat Pbar).trace / (2 ^ n : ℂ)‖ ≤
      ‖α‖ + 2 * Real.sqrt 2 * ε := by
    have htri := norm_sub_norm_le ((E.valᴴ * A * E.val * pauliMat Pbar).trace / (2 ^ n : ℂ)) α
    linarith
  exact ⟨hbound, hlo, le_min hle1 hhi⟩

/-- **Sharp Repaired Corollary 3.1**: for $Q \in \mathcal{C}_n$ with
$Q P' Q^\dagger = (-1)^b P''$, $E \in \mathcal{U}_n$ with $|\mathrm{Tr}(E)| \ge 2^n(1-\epsilon^2)$,
and $0 \le \epsilon \le 1$:
* at $\overline{P} = P''$, $1 - 4\epsilon^2 + 2\epsilon^4 \le
  |\mathrm{Tr}((E^\dagger Q P' Q^\dagger E) P'') / 2^n| \le 1$ (exact sharp);
* at $\overline{P} \neq P''$, $|\mathrm{Tr}((E^\dagger Q P' Q^\dagger E)\overline{P}) / 2^n| \le
  2\sqrt{2}\,\epsilon$, and whenever $1 - 4\epsilon^2 + 2\epsilon^4 \ge 0$, also
  $\le 2(1 - \epsilon^2)\sqrt{2\epsilon^2 - \epsilon^4}$ (exact sharp). -/
theorem cor_conjCliff_repaired {n : ℕ} {E Q : Gate n} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hE : (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖)
    {P' P'' : PauliLabel n} {b : Bool}
    (hQ : Q.val * pauliMat P' * Q.valᴴ = (if b then (-1 : ℂ) else 1) • pauliMat P'') :
    let A := Q.val * pauliMat P' * Q.valᴴ
    (1 - 4 * ε ^ 2 + 2 * ε ^ 4 ≤
        ‖(E.valᴴ * A * E.val * pauliMat P'').trace / (2 ^ n : ℂ)‖ ∧
      ‖(E.valᴴ * A * E.val * pauliMat P'').trace / (2 ^ n : ℂ)‖ ≤ 1) ∧
    (∀ Pbar : PauliLabel n, Pbar ≠ P'' →
      ‖(E.valᴴ * A * E.val * pauliMat Pbar).trace / (2 ^ n : ℂ)‖ ≤ 2 * Real.sqrt 2 * ε ∧
      (0 ≤ 1 - 4 * ε ^ 2 + 2 * ε ^ 4 →
        ‖(E.valᴴ * A * E.val * pauliMat Pbar).trace / (2 ^ n : ℂ)‖ ≤
          2 * (1 - ε ^ 2) * Real.sqrt (2 * ε ^ 2 - ε ^ 4))) := by
  intro A
  let Uconj : Gate n := E⁻¹ * (Q * pauliGate P' * Q⁻¹) * E
  have hUc : Uconj.val = E.valᴴ * A * E.val := by
    simp [Uconj, A, star_eq_conjTranspose, Matrix.mul_assoc]
  have hle1 : ‖(E.valᴴ * A * E.val * pauliMat P'').trace / (2 ^ n : ℂ)‖ ≤ 1 := by
    rw [← hUc, ← pauliCoeff_eq_trace_div]
    exact norm_pauliCoeff_le_one Uconj P''
  -- Exact Pauli expansion of Tr((Eᴴ P'' E) P'') / 2^n = ∑ P, |e_P|² (-1)^⟨P, P''⟩
  have hdiag : (E.valᴴ * pauliMat P'' * E.val * pauliMat P'').trace / (2 ^ n : ℂ) =
      ∑ P : PauliLabel n, ((‖pauliCoeff E.val P‖ ^ 2 : ℝ) : ℂ) *
        ((-1 : ℂ) ^ (pauliSympInner P P'').val) := by
    have hE1 : E.val = ∑ P : PauliLabel n, pauliCoeff E.val P • pauliMat P :=
      matrix_eq_sum_pauliCoeff E.val
    have hE2 : E.valᴴ = ∑ P : PauliLabel n, star (pauliCoeff E.val P) • pauliMat P := by
      conv_lhs => rw [hE1]
      rw [conjTranspose_sum]
      exact Finset.sum_congr rfl fun P _ ↦ by rw [conjTranspose_smul, conjTranspose_pauliMat]
    have hprod_eq : E.valᴴ * pauliMat P'' * E.val =
        (∑ P : PauliLabel n, star (pauliCoeff E.val P) • pauliMat P) * pauliMat P'' *
          (∑ R : PauliLabel n, pauliCoeff E.val R • pauliMat R) := by
      rw [← hE2, ← hE1]
    rw [hprod_eq, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, trace_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Matrix.mul_sum, Finset.sum_mul, trace_sum, Finset.sum_div]
    rw [Finset.sum_eq_single P]
    · simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [pauliMat_conj_pauliMat P P'', Matrix.smul_mul, pauliMat_mul_self, smul_smul, trace_smul,
        smul_eq_mul, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hcast : ((2 ^ n : ℕ) : ℂ) = (2 ^ n : ℂ) := by norm_cast
      rw [hcast, mul_div_cancel_right₀ _ (pow_ne_zero n (by norm_num))]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro R _ hRP
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul]
      have htr0 : (pauliMat P * pauliMat P'' * pauliMat R * pauliMat P'').trace = 0 := by
        rw [Matrix.mul_assoc (pauliMat P), pauliMat_comm P'' R, Matrix.mul_smul, Matrix.smul_mul,
          ← Matrix.mul_assoc (pauliMat P) (pauliMat R) (pauliMat P''),
          Matrix.mul_assoc (pauliMat P * pauliMat R), pauliMat_mul_self, Matrix.mul_one,
          trace_smul, smul_eq_mul, trace_pauliMat_mul]
        simp [hRP.symm]
      rw [htr0, mul_zero, zero_div]
    · intro hmem; exact (hmem (mem_univ _)).elim
  have hlo : 1 - 4 * ε ^ 2 + 2 * ε ^ 4 ≤
      ‖(E.valᴴ * A * E.val * pauliMat P'').trace / (2 ^ n : ℂ)‖ := by
    have hsign_norm : ‖(E.valᴴ * A * E.val * pauliMat P'').trace / (2 ^ n : ℂ)‖ =
        ‖(E.valᴴ * pauliMat P'' * E.val * pauliMat P'').trace / (2 ^ n : ℂ)‖ := by
      dsimp only [A]
      rw [hQ, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul,
        mul_div_assoc, norm_mul]
      have hs : ‖(if b then (-1 : ℂ) else 1)‖ = 1 := by cases b <;> simp
      rw [hs, one_mul]
    rw [hsign_norm, hdiag]
    have hre_ge : 1 - 4 * ε ^ 2 + 2 * ε ^ 4 ≤
        (∑ P : PauliLabel n, ((‖pauliCoeff E.val P‖ ^ 2 : ℝ) : ℂ) *
          ((-1 : ℂ) ^ (pauliSympInner P P'').val)).re := by
      rw [Complex.re_sum, ← Finset.add_sum_erase univ _ (mem_univ (pauliId n))]
      have hid : (((‖pauliCoeff E.val (pauliId n)‖ ^ 2 : ℝ) : ℂ) *
          ((-1 : ℂ) ^ (pauliSympInner (pauliId n) P'').val)).re =
          ‖pauliCoeff E.val (pauliId n)‖ ^ 2 := by
        have h0 : pauliSympInner (pauliId n) P'' = 0 := by
          rw [pauliSympInner_eq_sum]; exact Finset.sum_eq_zero fun k _ ↦ by simp
        rw [h0, ZMod.val_zero, pow_zero, mul_one, Complex.ofReal_re]
      have hrest : -(∑ P ∈ univ.erase (pauliId n), ‖pauliCoeff E.val P‖ ^ 2) ≤
          ∑ P ∈ univ.erase (pauliId n),
            (((‖pauliCoeff E.val P‖ ^ 2 : ℝ) : ℂ) *
              ((-1 : ℂ) ^ (pauliSympInner P P'').val)).re := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun P _ ↦ ?_
        have hpow_re : (((-1 : ℂ) ^ (pauliSympInner P P'').val)).re =
            (-1 : ℝ) ^ (pauliSympInner P P'').val := by
          have hcast : ((-1 : ℂ) ^ (pauliSympInner P P'').val) =
              (((-1 : ℝ) ^ (pauliSympInner P P'').val : ℝ) : ℂ) := by push_cast; rfl
          rw [hcast, Complex.ofReal_re]
        have hmul_re : (((‖pauliCoeff E.val P‖ ^ 2 : ℝ) : ℂ) *
            ((-1 : ℂ) ^ (pauliSympInner P P'').val)).re =
            ‖pauliCoeff E.val P‖ ^ 2 * (-1 : ℝ) ^ (pauliSympInner P P'').val := by
          rw [Complex.re_ofReal_mul, hpow_re]
        rw [hmul_re]
        have hge : (-1 : ℝ) ≤ (-1 : ℝ) ^ (pauliSympInner P P'').val := by
          rcases Nat.even_or_odd (pauliSympInner P P'').val with hev | hodd
          · rw [hev.neg_one_pow]; norm_num
          · rw [hodd.neg_one_pow]
        nlinarith [sq_nonneg ‖pauliCoeff E.val P‖]
      have hsplit := Finset.add_sum_erase univ
        (fun P : PauliLabel n ↦ ‖pauliCoeff E.val P‖ ^ 2) (mem_univ (pauliId n))
      rw [sum_norm_sq_pauliCoeff_eq_one E] at hsplit
      have heI : 1 - ε ^ 2 ≤ ‖pauliCoeff E.val (pauliId n)‖ := norm_pauliCoeff_id_ge hE
      have h1m : 0 ≤ 1 - ε ^ 2 := by nlinarith
      have hsq : (1 - ε ^ 2) ^ 2 ≤ ‖pauliCoeff E.val (pauliId n)‖ ^ 2 := by nlinarith
      rw [hid]; nlinarith
    exact hre_ge.trans (Complex.re_le_norm _)
  refine ⟨⟨hlo, hle1⟩, fun Pbar hne ↦ ⟨?_, ?_⟩⟩
  · have hα0 : pauliCoeff A Pbar = 0 := by
      rw [show A = (if b then (-1 : ℂ) else 1) • pauliMat P'' from hQ, pauliCoeff_smul,
        pauliCoeff_pauliMat]
      simp [hne.symm]
    have hrep := (thm_conj_repaired (Q := Q) hε0 hE P' Pbar).2.2
    rw [hα0, norm_zero, zero_add] at hrep
    exact hrep.trans (min_le_right _ _)
  · intro hnn
    have hsum := sum_norm_sq_pauliCoeff_eq_one Uconj
    have h2le : ‖pauliCoeff Uconj.val P''‖ ^ 2 + ‖pauliCoeff Uconj.val Pbar‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      have hpair : ({P'', Pbar} : Finset (PauliLabel n)) ⊆ univ := Finset.subset_univ _
      calc ‖pauliCoeff Uconj.val P''‖ ^ 2 + ‖pauliCoeff Uconj.val Pbar‖ ^ 2
          = ∑ P ∈ ({P'', Pbar} : Finset (PauliLabel n)), ‖pauliCoeff Uconj.val P‖ ^ 2 := by
            rw [Finset.sum_pair hne.symm]
        _ ≤ ∑ P : PauliLabel n, ‖pauliCoeff Uconj.val P‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair (fun _ _ _ ↦ sq_nonneg _)
    rw [hUc, pauliCoeff_eq_trace_div, pauliCoeff_eq_trace_div] at h2le
    have hsq : ‖(E.valᴴ * A * E.val * pauliMat Pbar).trace / (2 ^ n : ℂ)‖ ^ 2 ≤
        (2 * (1 - ε ^ 2) * Real.sqrt (2 * ε ^ 2 - ε ^ 4)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 2 * ε ^ 2 - ε ^ 4)]
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    have h1m : 0 ≤ 1 - ε ^ 2 := by nlinarith
    have hrhs_nn : 0 ≤ 2 * (1 - ε ^ 2) * Real.sqrt (2 * ε ^ 2 - ε ^ 4) := by positivity
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] at hsqrt

/-- Conjugation test separation gap: for $0 \le \epsilon \le 1/4$, the repaired Corollary 3.1
`else` upper bound is strictly smaller than the repaired `Pbar = P''` lower bound. -/
theorem conj_gap_pos {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) :
    2 * (1 - ε ^ 2) * Real.sqrt (2 * ε ^ 2 - ε ^ 4) < 1 - 4 * ε ^ 2 + 2 * ε ^ 4 := by
  have he2 : ε ^ 2 ≤ 1 / 16 := by nlinarith
  have he2_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
  have h2m : 0 ≤ 2 * ε ^ 2 - ε ^ 4 := by nlinarith
  have hnn1 : 0 ≤ 2 * (1 - ε ^ 2) * Real.sqrt (2 * ε ^ 2 - ε ^ 4) := by
    have : 0 ≤ 1 - ε ^ 2 := by nlinarith
    positivity
  have hnn2 : 0 ≤ 1 - 4 * ε ^ 2 + 2 * ε ^ 4 := by nlinarith
  have hsq : (2 * (1 - ε ^ 2) * Real.sqrt (2 * ε ^ 2 - ε ^ 4)) ^ 2 <
      (1 - 4 * ε ^ 2 + 2 * ε ^ 4) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h2m]
    nlinarith [sq_nonneg (ε ^ 2 - 1 / 16), sq_nonneg (ε ^ 2)]
  nlinarith

/-! ### Algorithms 1 & 2 (`alg:min`, `alg:decide`), Section 3.2 Synthesis, and Complexity -/

/-- The **amplitude test** of Algorithms 1 & 2 (`main.tex` L548–553, L589–594): whether the
Pauli-expansion moduli of $W'$ partition into a size-$M$ subset $\mathcal{S}_1$ and complement
$\mathcal{S}_0$ lying in the Theorem 3.1 intervals. -/
def passesAmplitudeTest {n : ℕ} (W' : Gate n) (ε : ℝ) : Prop :=
  ∃ (M : ℕ) (S₁ : Finset (PauliLabel n)),
    1 ≤ M ∧ M ≤ (2 ^ n) ^ 2 ∧ S₁.card = M ∧
    (∀ P ∈ S₁,
      (1 - ε ^ 2) / Real.sqrt M - Real.sqrt ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4)) ≤
        ‖pauliCoeff W'.val P‖ ∧
      ‖pauliCoeff W'.val P‖ ≤
        1 / Real.sqrt M + Real.sqrt ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4))) ∧
    (∀ P ∉ S₁, ‖pauliCoeff W'.val P‖ ≤ Real.sqrt ((M : ℝ) * (2 * ε ^ 2 - ε ^ 4)))

/-- The **conjugation test** of Algorithms 1 & 2 (`main.tex` L605–646), formulated with the
repaired Corollary 3.1 bounds: for every $P' \in \mathcal{P}_n$, there exists a unique spike
$P'' \in \mathcal{P}_n$ where $W' P' (W')^\dagger$ has modulus in $[1 - 4\epsilon^2 + 2\epsilon^4,
1]$ and all other coefficients have modulus $\le 2\sqrt{2}\,\epsilon$. -/
def passesConjugationTest {n : ℕ} (W' : Gate n) (ε : ℝ) : Prop :=
  ∀ P' : PauliLabel n, ∃ P'' : PauliLabel n,
    (1 - 4 * ε ^ 2 + 2 * ε ^ 4 ≤ ‖pauliCoeff (W'.val * pauliMat P' * W'.valᴴ) P''‖ ∧
      ‖pauliCoeff (W'.val * pauliMat P' * W'.valᴴ) P''‖ ≤ 1) ∧
    ∀ Pbar : PauliLabel n, Pbar ≠ P'' →
      ‖pauliCoeff (W'.val * pauliMat P' * W'.valᴴ) Pbar‖ ≤ 2 * Real.sqrt 2 * ε

/-- Non-stuttering length-$m$ sequence of non-identity Pauli labels ($P_i \neq \mathbb{I}$ and
$P_i \neq P_{i+1}$), matching the search loop of Algorithm 2 (`\label{alg:decide}`, L584). -/
abbrev NonStutteringPauliSeq (n m : ℕ) :=
  {Ps : Fin m → PauliLabel n //
    (∀ i : Fin m, Ps i ≠ pauliId n) ∧
    ∀ (i : Fin m) (h : i.1 + 1 < m), Ps i ≠ Ps ⟨i.1 + 1, h⟩}

/-- Product $\widetilde{U} = \prod_{i=1}^{m} R(P_i)$ associated to a Pauli sequence. -/
noncomputable def seqPauliRotProd {n m : ℕ} (Ps : Fin m → PauliLabel n) : Gate n :=
  ((List.ofFn Ps).map pauliRot).prod

/-- Decision predicate of Algorithm 2 ($\mathcal{A}_{\mathrm{DECIDE}}$, `main.tex` L573–600):
tests whether there is a non-stuttering length-$m$ sequence whose residual $W' = W^\dagger
\widetilde{U}$ passes both the amplitude and conjugation tests. -/
def algoDecide {n : ℕ} (W : Gate n) (m : ℕ) (ε : ℝ) : Prop :=
  ∃ seq : NonStutteringPauliSeq n m,
    let W' := W⁻¹ * seqPauliRotProd seq.1
    passesAmplitudeTest W' ε ∧ passesConjugationTest W' ε

/-- Completeness of the amplitude test: if $W' = e^{i\phi} E^\dagger C_0^\dagger$ with
$C_0 \in \mathcal{C}_n$ and $|\mathrm{Tr}(E)| \ge 2^n(1 - \epsilon^2)$ ($0 \le \epsilon \le 1$),
then $W'$ passes the amplitude test. -/
theorem passesAmplitudeTest_of_near_clifford {n : ℕ} {E C₀ : Gate n} {ε : ℝ} (φ : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hE : (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖)
    (hC₀ : C₀ ∈ cliffordGroup n) :
    passesAmplitudeTest (phaseGate φ * (E⁻¹ * C₀⁻¹)) ε := by
  obtain ⟨hM_pos, hM_le, _⟩ := clifford_pauliCoeff_norm_eq_inv_sqrt hC₀
  refine ⟨(pauliSupport C₀.val).card, pauliSupport C₀.val, hM_pos, hM_le, rfl, ?_, ?_⟩
  · intro P hP
    have h := (thm_coeffEC_adj φ hε0 hε1 hE hC₀ P).1 (mem_pauliSupport_iff.mp hP)
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    exact h
  · intro P hP
    rw [mem_pauliSupport_iff, not_not] at hP
    have h := ((thm_coeffEC_adj φ hε0 hε1 hE hC₀ P).2 hP).2
    rw [Real.sqrt_mul (Nat.cast_nonneg _)]
    exact h

/-- Completeness of the repaired conjugation test for $W' = e^{i\phi} E^\dagger C_0^\dagger$. -/
theorem passesConjugationTest_of_near_clifford {n : ℕ} {E C₀ : Gate n} {ε : ℝ} (φ : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hE : (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖)
    (hC₀ : C₀ ∈ cliffordGroup n) :
    passesConjugationTest (phaseGate φ * (E⁻¹ * C₀⁻¹)) ε := by
  intro P'
  have hC₀inv : C₀⁻¹ ∈ cliffordGroup n := (cliffordGroup n).inv_mem hC₀
  obtain ⟨b, P'', hP''⟩ := clifford_conj_pauli hC₀inv P'
  have hconj : (phaseGate φ * (E⁻¹ * C₀⁻¹)).val * pauliMat P' *
      (phaseGate φ * (E⁻¹ * C₀⁻¹)).valᴴ =
      E.valᴴ * ((C₀⁻¹).val * pauliMat P' * (C₀⁻¹).valᴴ) * E.val := by
    have hph : Complex.exp (Complex.I * φ) * star (Complex.exp (Complex.I * φ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (φ : ℂ) + (starRingEnd ℂ) (Complex.I * (φ : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [h0, Complex.exp_zero]
    have hEinv : (E⁻¹).val = E.valᴴ := by simp [star_eq_conjTranspose]
    simp only [Submonoid.coe_mul, coe_phaseGate, Matrix.smul_mul, Matrix.one_mul,
      conjTranspose_smul, Matrix.mul_smul, smul_smul, mul_comm (star _), hph, one_smul,
      conjTranspose_mul, hEinv, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hcor := cor_conjCliff_repaired hε0 hε1 hE hP''
  refine ⟨P'', ?_, fun Pbar hne ↦ ?_⟩
  · rw [hconj, pauliCoeff_eq_trace_div]; exact hcor.1
  · rw [hconj, pauliCoeff_eq_trace_div]; exact (hcor.2 Pbar hne).1

/-- Exact characterization of the conjugation test at $\epsilon = 0$: $W'$ passes the conjugation
test at $\epsilon = 0$ if and only if $W' \in U(1) \cdot \mathcal{C}_n$. -/
theorem passesConjugationTest_zero_iff {n : ℕ} (W' : Gate n) :
    passesConjugationTest W' 0 ↔
      ∃ (φ : ℝ) (C : Gate n), C ∈ cliffordGroup n ∧
        W'.val = Complex.exp (Complex.I * φ) • C.val := by
  rw [mem_u1_mul_cliffordGroup_iff_normalizes_pauli]
  constructor
  · intro hpass P'
    obtain ⟨P'', ⟨hlo, hhi⟩, hrest⟩ := hpass P'
    norm_num at hlo hrest
    have h1 : ‖pauliCoeff (W'.val * pauliMat P' * W'.valᴴ) P''‖ = 1 := le_antisymm hhi hlo
    have hzero : ∀ Pbar : PauliLabel n, Pbar ≠ P'' →
        pauliCoeff (W'.val * pauliMat P' * W'.valᴴ) Pbar = 0 := fun Pbar hne ↦
      hrest Pbar hne
    have hmat : W'.val * pauliMat P' * W'.valᴴ =
        pauliCoeff (W'.val * pauliMat P' * W'.valᴴ) P'' • pauliMat P'' := by
      conv_lhs => rw [matrix_eq_sum_pauliCoeff (W'.val * pauliMat P' * W'.valᴴ)]
      rw [Finset.sum_eq_single P'']
      · intro Pbar _ hne; rw [hzero Pbar hne, zero_smul]
      · intro hmem; exact (hmem (mem_univ _)).elim
    set c : ℂ := pauliCoeff (W'.val * pauliMat P' * W'.valᴴ) P''
    have hherm : (W'.val * pauliMat P' * W'.valᴴ)ᴴ = W'.val * pauliMat P' * W'.valᴴ := by
      simp [conjTranspose_mul, conjTranspose_pauliMat, Matrix.mul_assoc]
    have hc_real : star c = c := by
      have h1' : pauliCoeff (W'.val * pauliMat P' * W'.valᴴ)ᴴ P'' = c := by rw [hherm]
      rwa [pauliCoeff_conjTranspose] at h1'
    have hc_im : c.im = 0 := by
      have him := congrArg Complex.im hc_real
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have hc_eq : c = (c.re : ℂ) := Complex.ext rfl (by simp [hc_im])
    have hc_abs : |c.re| = 1 := by
      rw [hc_eq, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc_abs with hpos | hneg
    · refine ⟨false, P'', ?_⟩
      rw [hmat, hc_eq, hpos]; simp
    · refine ⟨true, P'', ?_⟩
      rw [hmat, hc_eq, hneg]; simp
  · intro hnorm P'
    obtain ⟨b, P'', hP''⟩ := hnorm P'
    refine ⟨P'', ?_, fun Pbar hne ↦ ?_⟩
    · rw [hP'', pauliCoeff_smul, pauliCoeff_pauliMat]
      simp only [↓reduceIte, mul_one]
      have hs : ‖(if b then (-1 : ℂ) else 1)‖ = 1 := by cases b <;> simp
      rw [hs]; norm_num
    · rw [hP'', pauliCoeff_smul, pauliCoeff_pauliMat]
      simp [hne.symm]

/-- Non-Clifford multi-Pauli conjugation characterization (`main.tex` L647–652): $Q \notin U(1)
\cdot \mathcal{C}_n$ if and only if there exists $P' \in \mathcal{P}_n$ whose conjugate
$Q P' Q^\dagger$ has at least $2$ nonzero Pauli expansion coefficients. -/
theorem not_clifford_iff_exists_multi_pauli_conj {n : ℕ} (Q : Gate n) :
    (¬∃ (φ : ℝ) (C : Gate n), C ∈ cliffordGroup n ∧
        Q.val = Complex.exp (Complex.I * φ) • C.val) ↔
      ∃ P' : PauliLabel n, 2 ≤ (pauliSupport (Q.val * pauliMat P' * Q.valᴴ)).card := by
  rw [← passesConjugationTest_zero_iff]
  constructor
  · intro hnot
    by_contra hall
    push Not at hall
    apply hnot
    intro P'
    let U : Gate n := Q * pauliGate P' * Q⁻¹
    have hU : U.val = Q.val * pauliMat P' * Q.valᴴ := by
      simp [U, star_eq_conjTranspose]
    have hsum : ∑ P ∈ pauliSupport U.val, ‖pauliCoeff U.val P‖ ^ 2 = 1 := by
      rw [← sum_norm_sq_pauliCoeff_eq_one U]
      refine Finset.sum_subset (Finset.subset_univ _) fun P _ hP ↦ ?_
      rw [mem_pauliSupport_iff, not_not] at hP; simp [hP]
    have hlt2 : (pauliSupport U.val).card < 2 := by rw [hU]; exact hall P'
    have hne0 : (pauliSupport U.val).card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum
      norm_num at hsum
    have hcard1 : (pauliSupport U.val).card = 1 := by omega
    obtain ⟨P'', hsing⟩ := Finset.card_eq_one.mp hcard1
    rw [hsing, Finset.sum_singleton] at hsum
    have hnorm1 : ‖pauliCoeff U.val P''‖ = 1 := by
      have hsq := congrArg Real.sqrt hsum
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hsq
    refine ⟨P'', ?_, fun Pbar hne ↦ ?_⟩
    · rw [← hU, hnorm1]; norm_num
    · have h0 : pauliCoeff U.val Pbar = 0 := by
        by_contra hnz
        have hmem : Pbar ∈ pauliSupport U.val := mem_pauliSupport_iff.mpr hnz
        rw [hsing, Finset.mem_singleton] at hmem
        exact hne hmem
      rw [← hU, h0, norm_zero]; norm_num
  · rintro ⟨P', hcard⟩ hpass
    obtain ⟨P'', ⟨hlo, _⟩, hrest⟩ := hpass P'
    norm_num at hlo hrest
    have hsub : pauliSupport (Q.val * pauliMat P' * Q.valᴴ) ⊆ {P''} := by
      intro Pbar hmem
      rw [Finset.mem_singleton]
      by_contra hne
      have h0 := hrest Pbar hne
      exact mem_pauliSupport_iff.mp hmem h0
    have hle1 : (pauliSupport (Q.val * pauliMat P' * Q.valᴴ)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_singleton P'')
    omega

/-- Completeness of Algorithm 2 ($\mathcal{A}_{\mathrm{DECIDE}}$, `main.tex` L573–600): if
$0 \le \epsilon \le 1$ and there exists $U \in \mathcal{J}_n$ with $d(U, W) \le \epsilon$ and
$\mathcal{T}(U) = m$, then `algoDecide W m ε` holds. -/
theorem algoDecide_complete {n : ℕ} {W U : Gate n} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hU : IsExactlyImplementable U) (hd : globalPhaseDist U W ≤ ε) :
    algoDecide W (tCount U) ε := by
  obtain ⟨φ, C₀, Ps, _, hC₀mem, hlen, hPs_ne, hPs_ch, _, hUeq⟩ := thm_decompose hU
  let f : Fin (tCount U) → PauliLabel n := fun i ↦ Ps.get ⟨i.1, by omega⟩
  have hofFn : List.ofFn f = Ps := by
    refine List.ext_get (by simp [hlen]) fun i h1 h2 ↦ ?_
    simp [f]
  have hf_ne : ∀ i : Fin (tCount U), f i ≠ pauliId n := fun i ↦ hPs_ne _ (List.get_mem _ _)
  have hf_ch : ∀ (i : Fin (tCount U)) (h : i.1 + 1 < tCount U),
      f i ≠ f ⟨i.1 + 1, h⟩ := by
    intro i hi
    have hch := List.isChain_iff_getElem.mp hPs_ch i.1 (by omega)
    simpa [f] using hch
  let seq : NonStutteringPauliSeq n (tCount U) := ⟨f, hf_ne, hf_ch⟩
  let E : Gate n := U⁻¹ * W
  have htrE : (2 ^ n : ℝ) * (1 - ε ^ 2) ≤ ‖E.val.trace‖ := by
    have h1 := norm_trace_ge_of_globalPhaseDist_le hε0 (by rwa [globalPhaseDist_symm])
    have hEcoe : E.val = U.valᴴ * W.val := by simp [E, star_eq_conjTranspose]
    have htr : ‖(W.valᴴ * U.val).trace‖ = ‖E.val.trace‖ := by
      have : (W.valᴴ * U.val).trace = star E.val.trace := by
        rw [hEcoe, ← Matrix.trace_conjTranspose, conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]
      rw [this, norm_star]
    rwa [← htr]
  have hW'_eq : W⁻¹ * seqPauliRotProd seq.1 = phaseGate (-φ) * (E⁻¹ * C₀⁻¹) := by
    have hprod : seqPauliRotProd seq.1 = (Ps.map pauliRot).prod := by
      simp [seqPauliRotProd, seq, hofFn]
    rw [hprod]
    have hW : W = U * E := by simp [E]
    have hphase_inv : (phaseGate (n := n) φ)⁻¹ = phaseGate (-φ) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← phaseGate_add, add_neg_cancel, phaseGate_zero]
    calc W⁻¹ * (Ps.map pauliRot).prod
        = E⁻¹ * U⁻¹ * (Ps.map pauliRot).prod := by rw [hW, _root_.mul_inv_rev]
      _ = E⁻¹ * (C₀⁻¹ * ((Ps.map pauliRot).prod⁻¹ * (phaseGate φ)⁻¹)) *
            (Ps.map pauliRot).prod := by
            simp only [hUeq, _root_.mul_inv_rev]
      _ = (phaseGate φ)⁻¹ * (E⁻¹ * C₀⁻¹) := by
            rw [hphase_inv]
            calc E⁻¹ * (C₀⁻¹ * ((Ps.map pauliRot).prod⁻¹ * phaseGate (-φ))) *
                  (Ps.map pauliRot).prod
                = E⁻¹ * C₀⁻¹ * ((Ps.map pauliRot).prod⁻¹ *
                    (phaseGate (-φ) * (Ps.map pauliRot).prod)) := by simp only [mul_assoc]
              _ = E⁻¹ * C₀⁻¹ * ((Ps.map pauliRot).prod⁻¹ *
                    ((Ps.map pauliRot).prod * phaseGate (-φ))) := by rw [phaseGate_mul_comm]
              _ = E⁻¹ * C₀⁻¹ * phaseGate (-φ) := by simp [mul_assoc]
              _ = phaseGate (-φ) * (E⁻¹ * C₀⁻¹) := (phaseGate_mul_comm (-φ) _).symm
      _ = phaseGate (-φ) * (E⁻¹ * C₀⁻¹) := by rw [hphase_inv]
  refine ⟨seq, ?_, ?_⟩
  · rw [hW'_eq]
    exact passesAmplitudeTest_of_near_clifford (-φ) hε0 hε1 htrE hC₀mem
  · rw [hW'_eq]
    exact passesConjugationTest_of_near_clifford (-φ) hε0 hε1 htrE hC₀mem

/-- Exact soundness of Algorithm 2 at $\epsilon = 0$: if `algoDecide W m 0` holds, then $W$ is
exactly implementable with $\mathcal{T}(W) \le m$. -/
theorem algoDecide_zero_sound {n : ℕ} {W : Gate n} {m : ℕ} (h : algoDecide W m 0) :
    IsExactlyImplementable W ∧ tCount W ≤ m := by
  obtain ⟨seq, _, hconj⟩ := h
  obtain ⟨φ, C, hCmem, hEq⟩ := (passesConjugationTest_zero_iff _).mp hconj
  have hW' : W⁻¹ * seqPauliRotProd seq.1 = phaseGate φ * C := Subtype.ext (by simp [hEq])
  have hW_eq : W = phaseGate (-φ) * ((List.ofFn seq.1).map pauliRot).prod * C⁻¹ := by
    have hphase_inv : phaseGate (n := n) (-φ) * phaseGate φ = 1 := by
      rw [← phaseGate_add, neg_add_cancel, phaseGate_zero]
    have h1 : seqPauliRotProd seq.1 = W * (phaseGate φ * C) := by
      calc seqPauliRotProd seq.1 = W * (W⁻¹ * seqPauliRotProd seq.1) := by simp
        _ = W * (phaseGate φ * C) := by rw [hW']
    calc W = W * ((phaseGate φ * C) * (C⁻¹ * phaseGate (-φ))) := by
            have : (phaseGate φ * C) * (C⁻¹ * phaseGate (-φ)) = 1 := by
              calc (phaseGate φ * C) * (C⁻¹ * phaseGate (-φ))
                  = phaseGate φ * (C * C⁻¹) * phaseGate (-φ) := by simp only [mul_assoc]
                _ = phaseGate φ * phaseGate (-φ) := by simp
                _ = 1 := by rw [← phaseGate_add, add_neg_cancel, phaseGate_zero]
            rw [this, mul_one]
      _ = seqPauliRotProd seq.1 * (C⁻¹ * phaseGate (-φ)) := by rw [← mul_assoc, ← h1]
      _ = seqPauliRotProd seq.1 * (phaseGate (-φ) * C⁻¹) := by rw [phaseGate_mul_comm]
      _ = (seqPauliRotProd seq.1 * phaseGate (-φ)) * C⁻¹ := by rw [mul_assoc]
      _ = phaseGate (-φ) * seqPauliRotProd seq.1 * C⁻¹ := by rw [← phaseGate_mul_comm]
  have hPs_ne : ∀ P ∈ List.ofFn seq.1, P ≠ pauliId n := by
    intro P hP
    rw [List.mem_ofFn] at hP
    obtain ⟨i, rfl⟩ := hP
    exact seq.2.1 i
  obtain ⟨hImpl, htLe⟩ :=
    isExactlyImplementable_of_pauliRot_prod (-φ) (List.ofFn seq.1) hPs_ne
      ((cliffordGroup n).inv_mem hCmem)
  rw [← hW_eq] at hImpl htLe
  rw [List.length_ofFn] at htLe
  exact ⟨hImpl, htLe⟩

/-- Exact optimality of Algorithm 1 ($\mathcal{A}_{\mathrm{MIN}}$) at $\epsilon = 0$: for any
exactly implementable unitary $W \in \mathcal{J}_n$, the least $m \in \mathbb{N}$ accepted by
$\mathcal{A}_{\mathrm{DECIDE}}(W, m, 0)$ equals $\mathcal{T}(W) = \mathcal{T}^0(W)$. -/
theorem algoMin_zero_exact {n : ℕ} {W : Gate n} (hW : IsExactlyImplementable W) :
    sInf {m : ℕ | algoDecide W m 0} = tCount W := by
  have hmem : algoDecide W (tCount W) 0 :=
    algoDecide_complete le_rfl (by norm_num) hW (by simp)
  have hle : sInf {m : ℕ | algoDecide W m 0} ≤ tCount W := Nat.sInf_le hmem
  have hmin : algoDecide W (sInf {m : ℕ | algoDecide W m 0}) 0 :=
    Nat.sInf_mem (s := {m : ℕ | algoDecide W m 0}) ⟨tCount W, hmem⟩
  have hge : tCount W ≤ sInf {m : ℕ | algoDecide W m 0} := (algoDecide_zero_sound hmin).2
  omega

/-- Section 3.2 Clifford reconstruction (`main.tex` L666–675): in the exact regime
$W' = C_0^\dagger$ with $r_{\mathbb{I}} \neq 0$, setting $a_P = \mathrm{Tr}(W' P)/\mathrm{Tr}(W')$
and choosing $\widetilde{r}_{\mathbb{I}} \in \mathbb{C}$ with $|\widetilde{r}_{\mathbb{I}}| =
1 / \sqrt{M}$ yields $\widetilde{C}_0 = \widetilde{r}_{\mathbb{I}} \sum_{r_P \neq 0}
\overline{a_P} P = e^{i\phi} C_0$ for some $\phi \in \mathbb{R}$. -/
theorem reconstructClifford_eq_phase_mul {n : ℕ} {C₀ : Gate n}
    (hC₀ : C₀ ∈ cliffordGroup n) (hId : pauliCoeff C₀.val (pauliId n) ≠ 0)
    {rTildeId : ℂ} (hr : ‖rTildeId‖ = 1 / Real.sqrt ((pauliSupport C₀.val).card : ℝ)) :
    let W' : Gate n := C₀⁻¹
    let a : PauliLabel n → ℂ := fun P ↦ pauliCoeff W'.val P / pauliCoeff W'.val (pauliId n)
    let Ctilde : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      rTildeId • ∑ P ∈ pauliSupport C₀.val, star (a P) • pauliMat P
    ∃ φ : ℝ, Ctilde = Complex.exp (Complex.I * φ) • C₀.val := by
  intro W' a Ctilde
  obtain ⟨_, _, hnorm⟩ := clifford_pauliCoeff_norm_eq_inv_sqrt hC₀
  have hrId_norm : ‖pauliCoeff C₀.val (pauliId n)‖ =
      1 / Real.sqrt ((pauliSupport C₀.val).card : ℝ) := (hnorm (pauliId n) hId).2.1
  have hratio_norm : ‖rTildeId / pauliCoeff C₀.val (pauliId n)‖ = 1 := by
    rw [norm_div, hr, hrId_norm, div_self]
    rw [← hrId_norm]
    exact norm_ne_zero_iff.mpr hId
  set u : ℂ := rTildeId / pauliCoeff C₀.val (pauliId n)
  refine ⟨Complex.arg u, ?_⟩
  have hu : Complex.exp (Complex.I * (Complex.arg u : ℂ)) = u := by
    have := Complex.norm_mul_exp_arg_mul_I u
    rw [hratio_norm, Complex.ofReal_one, one_mul, mul_comm] at this
    exact this
  rw [hu]
  have ha_eq : ∀ P : PauliLabel n, star (a P) =
      pauliCoeff C₀.val P / pauliCoeff C₀.val (pauliId n) := fun P ↦ by
    have hinv : W'.val = C₀.valᴴ := by simp [W', star_eq_conjTranspose]
    simp [a, hinv, pauliCoeff_conjTranspose]
  have hC₀_sum : C₀.val = ∑ P ∈ pauliSupport C₀.val, pauliCoeff C₀.val P • pauliMat P := by
    conv_lhs => rw [matrix_eq_sum_pauliCoeff C₀.val]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun P _ hP ↦ ?_
    rw [mem_pauliSupport_iff, not_not] at hP; simp [hP]
  calc Ctilde
      = ∑ P ∈ pauliSupport C₀.val, (rTildeId * star (a P)) • pauliMat P := by
        simp only [Ctilde, Finset.smul_sum, smul_smul]
    _ = ∑ P ∈ pauliSupport C₀.val, (u * pauliCoeff C₀.val P) • pauliMat P := by
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [ha_eq]
        congr 1; dsimp only [u]; ring
    _ = u • ∑ P ∈ pauliSupport C₀.val, pauliCoeff C₀.val P • pauliMat P := by
        simp only [Finset.smul_sum, smul_smul]
    _ = u • C₀.val := by rw [← hC₀_sum]

/-- Section 3 complexity (`main.tex` L685): $|\{R(P) : P \in \mathcal{P}_n\}| = 4^n$, and the
number of length-$m$ non-stuttering Pauli sequences is at most $(4^n)^m$. -/
theorem card_pauliRot_and_searchSpace (n m : ℕ) :
    ((univ : Finset (PauliLabel n)).image pauliRot).card = 4 ^ n ∧
      Fintype.card (NonStutteringPauliSeq n m) ≤ (4 ^ n) ^ m := by
  constructor
  · rw [Finset.card_image_of_injective _ pauliRot_injective, Finset.card_univ, card_pauliLabel]
  · calc Fintype.card (NonStutteringPauliSeq n m)
        ≤ Fintype.card (Fin m → PauliLabel n) := Fintype.card_subtype_le _
      _ = (4 ^ n) ^ m := by rw [Fintype.card_fun, card_pauliLabel, Fintype.card_fin]

end Papers.arxiv_2110_10292

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Campos, D. Rabinovich, V. Akshay, J.
   Biamonte, "Training Saturation in Layerwise Quantum Approximate Optimisation",
   arXiv:2106.13814, https://arxiv.org/abs/2106.13814, DOI:
   https://doi.org/10.1103/PhysRevA.104.L030401. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13814.Saturation

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Appendix Non-Trainable States and Coherent Noise Analysis (`arXiv:2106.13814`, §5, §6 & Appendix)

Formalizes the Appendix family of non-trainable symmetric states (`main.tex:262-275`, Eq.
`\eqref{nt_state}`), the coherent phase noise symmetry-breaking analysis (`main.tex:221-226`), the
small-angle Pauli noise expansion (`main.tex:253-256`), and non-degenerate joint-hypothesis
witnesses for Proposition 1 and Definition 1.

## Main definitions

* `Papers.arxiv_2106_13814.twoCompState`: two-component Dicke state
  $|\psi\rangle = A_0 |0\rangle^{\otimes n} + A_2 |e_2\rangle$ (`main.tex:266`, Eq.
  `\eqref{nt_state}`).
* `Papers.arxiv_2106_13814.phaseNoiseOp`: single-qubit coherent phase noise gate
  $S_i(\phi) = |0\rangle\langle 0| + e^{i\phi} |1\rangle\langle 1|$ (`main.tex:225`).
* `Papers.arxiv_2106_13814.pauliExpOp`: unitary Pauli rotation $e^{-i\phi \sigma}$
  (`main.tex:254-255`).

## Main results

* `layerMaxAmp_twoCompState`, `layerMaxAmp_twoCompState_of_cos_nonneg`: exact overlap formula for
  $|\psi\rangle = A_0 |0\rangle^{\otimes n} + A_2 |e_2\rangle$ (`main.tex:272`).
* `isNonTrainable_twoCompState_of_appendix_bound`: Appendix theorem — whenever
  $|A_2| \le |A_0| / \sqrt{\binom{n}{2}}$, QAOA cannot improve the overlap of
  $A_0 |0\rangle^{\otimes n} + A_2 |e_2\rangle$ (`main.tex:266-274`).
* `isNonTrainable_twoCompState_iff`: exact sharp characterization
  `IsNonTrainable 0 (twoCompState n hn A₀ A₂) ↔ ‖A₂‖ ≤ √(n / (2 * (n - 1))) * ‖A₀‖`.
* `exists_unit_nonTrainable_mem_symmetricSubspace_lt_one`: for every $n \ge 2$, existence of a
  normalized state $|\psi\rangle \in H_s$ with $|\langle 0^{\otimes n}|\psi\rangle|^2 < 1$ that
  cannot be trained by QAOA (`main.tex:263`).
* `phaseNoiseOp_ketPlus_not_mem_symmetricSubspace`: coherent phase noise $S_i(\phi)$ with
  $e^{i\phi} \ne 1$ removes $|+\rangle^{\otimes n}$ from $H_s$ for $n \ge 2$ (`main.tex:221`).
* `inner_pauliExpOp_self`, `norm_inner_pauliExpOp_self_sub_quad_le`,
  `sum_pauliNoiseQuad_eq_one_sub_half_secondMoment`: exact formula, third-order remainder bound,
  and zero-mean quadratic expectation $1 - \frac{1}{2}\langle \phi^2 \rangle$ for small-angle
  Pauli noise (`main.tex:254-256`).
* `nonvacuity_witness_three_qubits`: concrete non-degenerate $n = 3$ witness inhabiting all
  hypotheses of Proposition 1 (`prop_necessary_conditions`) and exhibiting a genuine non-trainable
  unit state distinct from $|0\rangle^{\otimes 3}$.
* `saturatesAtDepth_witness_two_qubits`: concrete $n = 2$ layerwise trajectory starting from
  $|e_1\rangle$ (overlap $0$) that strictly improves at depth $1$ to overlap $1/2 < 1$ and
  saturates at depth $p^* = 1$ (`SaturatesAtDepth 0 seq 1`).
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding Matrix
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2106_13814

/-! ### 1. Appendix: Non-Trainable Two-Component States (`main.tex:262-275`) -/

/-- Two-component symmetric state $|\psi\rangle = A_0 |0\rangle^{\otimes n} + A_2 |e_2\rangle$
for $n \ge 2$ (`main.tex:266`, Eq. `\eqref{nt_state}`). -/
def twoCompState (n : ℕ) (hn : 2 ≤ n) (A₀ A₂ : ℂ) : QubitSpace n :=
  A₀ • dickeState n 0 + A₂ • dickeState n ⟨2, by omega⟩

/-- Every two-component state belongs to the symmetric subspace $H_s$. -/
theorem twoCompState_mem_symmetricSubspace (n : ℕ) (hn : 2 ≤ n) (A₀ A₂ : ℂ) :
    twoCompState n hn A₀ A₂ ∈ symmetricSubspace n :=
  Submodule.add_mem _
    (Submodule.smul_mem _ _ (dickeState_mem_symmetricSubspace n 0))
    (Submodule.smul_mem _ _ (dickeState_mem_symmetricSubspace n ⟨2, by omega⟩))

/-- Dicke coefficients of `twoCompState n hn A₀ A₂`. -/
theorem dickeCoeff_twoCompState (n : ℕ) (hn : 2 ≤ n) (A₀ A₂ : ℂ) (k : Fin (n + 1)) :
    dickeCoeff k (twoCompState n hn A₀ A₂) =
      if k.1 = 0 then A₀ else if k.1 = 2 then A₂ else 0 := by
  rw [twoCompState, dickeCoeff_add, dickeCoeff_smul, dickeCoeff_smul, dickeCoeff_dickeState,
    dickeCoeff_dickeState]
  by_cases h0 : k.1 = 0
  · have hk0 : k = 0 := Fin.ext h0
    simp [hk0, Fin.ext_iff]
  · have hk0 : k ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
    by_cases h2 : k.1 = 2
    · have hk2 : k = ⟨2, by omega⟩ := Fin.ext h2
      simp [hk2, Fin.ext_iff]
    · have hk2 : k ≠ ⟨2, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
      simp [h0, h2, hk0, hk2]

/-- Squared norm of `twoCompState n hn A₀ A₂`: $\|\psi\|^2 = |A_0|^2 + |A_2|^2$. -/
theorem norm_sq_twoCompState (n : ℕ) (hn : 2 ≤ n) (A₀ A₂ : ℂ) :
    ‖twoCompState n hn A₀ A₂‖ ^ 2 = ‖A₀‖ ^ 2 + ‖A₂‖ ^ 2 := by
  rw [← sum_norm_dickeCoeff_sq (twoCompState_mem_symmetricSubspace n hn A₀ A₂)]
  have hne : (0 : Fin (n + 1)) ≠ ⟨2, by omega⟩ := by intro h; simp [Fin.ext_iff] at h
  rw [Finset.sum_eq_add (0 : Fin (n + 1)) ⟨2, by omega⟩ hne]
  · simp [dickeCoeff_twoCompState]
  · intro k _ hk
    have h0 : k.1 ≠ 0 := fun h ↦ hk.1 (Fin.ext h)
    have h2 : k.1 ≠ 2 := fun h ↦ hk.2 (Fin.ext h)
    simp [dickeCoeff_twoCompState, h0, h2]
  · intro h; exact (h (mem_univ _)).elim
  · intro h; exact (h (mem_univ _)).elim

/-- Exact global overlap formula for $|\psi\rangle = A_0 |0\rangle^{\otimes n} + A_2 |e_2\rangle$
valid for all $\beta \in \mathbb{R}$ (`main.tex:272`, sign-corrected with $|\cos\beta|$):
$$g(\beta) = \left(|A_0| - \sqrt{\binom{n}{2}} |A_2|\right) |\cos\beta|^n
  + \sqrt{\binom{n}{2}} |A_2| |\cos\beta|^{n-2}.$$ -/
theorem layerMaxAmp_twoCompState (n : ℕ) (hn : 2 ≤ n) (A₀ A₂ : ℂ) (β : ℝ) :
    layerMaxAmp (twoCompState n hn A₀ A₂) β =
      (‖A₀‖ - Real.sqrt (n.choose 2) * ‖A₂‖) * |Real.cos β| ^ n +
        Real.sqrt (n.choose 2) * ‖A₂‖ * |Real.cos β| ^ (n - 2) := by
  rw [layerMaxAmp_eq (twoCompState_mem_symmetricSubspace n hn A₀ A₂) β]
  have hA0 : dickeCoeff 0 (twoCompState n hn A₀ A₂) = A₀ := by
    simp [dickeCoeff_twoCompState]
  have hsin : dickeSinSum (twoCompState n hn A₀ A₂) β =
      (Real.cos β : ℂ) ^ (n - 2) * (-Complex.I * (Real.sin β : ℂ)) ^ 2 *
        A₂ * (Real.sqrt (n.choose 2) : ℂ) := by
    rw [dickeSinSum_of_support_two hn]
    · have hA2 : dickeCoeff ⟨2, by omega⟩ (twoCompState n hn A₀ A₂) = A₂ := by
        rw [dickeCoeff_twoCompState]; simp
      rw [hA2]
    · intro k hk1
      have hk_val : k.succ.1 ≠ 2 := by simp [Fin.val_succ]; omega
      have hk0 : k.succ.1 ≠ 0 := Nat.succ_ne_zero k.1
      simp only [dickeCoeff_twoCompState, hk0, hk_val, ↓reduceIte]
  rw [hA0, hsin, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _), sq_abs]
  have hsin2 : Real.sin β ^ 2 = 1 - |Real.cos β| ^ 2 := by
    rw [sq_abs]
    linarith [Real.sin_sq_add_cos_sq β]
  have hpow : |Real.cos β| ^ (n - 2) * |Real.cos β| ^ 2 = |Real.cos β| ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  rw [hsin2]
  linear_combination -(Real.sqrt (n.choose 2) * ‖A₂‖ * hpow)

/-- Literal Appendix overlap formula (`main.tex:272`) on the half-period $\cos\beta \ge 0$
(in particular $\beta \in [0, \pi/2]$):
$$g(\beta) = \left(|A_0| - \sqrt{\binom{n}{2}} |A_2|\right) \cos^n \beta
  + \sqrt{\binom{n}{2}} |A_2| \cos^{n-2} \beta.$$ -/
theorem layerMaxAmp_twoCompState_of_cos_nonneg (n : ℕ) (hn : 2 ≤ n) (A₀ A₂ : ℂ) {β : ℝ}
    (hcos : 0 ≤ Real.cos β) :
    layerMaxAmp (twoCompState n hn A₀ A₂) β =
      (‖A₀‖ - Real.sqrt (n.choose 2) * ‖A₂‖) * Real.cos β ^ n +
        Real.sqrt (n.choose 2) * ‖A₂‖ * Real.cos β ^ (n - 2) := by
  rw [layerMaxAmp_twoCompState, abs_of_nonneg hcos]

/-- For even $n \ge 2$, the literal Appendix formula (`main.tex:272`) holds for all
$\beta \in \mathbb{R}$. -/
theorem layerMaxAmp_twoCompState_of_even (n : ℕ) (hn : 2 ≤ n) (heven : Even n) (A₀ A₂ : ℂ)
    (β : ℝ) :
    layerMaxAmp (twoCompState n hn A₀ A₂) β =
      (‖A₀‖ - Real.sqrt (n.choose 2) * ‖A₂‖) * Real.cos β ^ n +
        Real.sqrt (n.choose 2) * ‖A₂‖ * Real.cos β ^ (n - 2) := by
  rw [layerMaxAmp_twoCompState]
  rcases heven with ⟨k, rfl⟩
  have h1 : |Real.cos β| ^ (k + k) = Real.cos β ^ (k + k) := by
    rw [← two_mul, pow_mul, pow_mul, sq_abs]
  have hk1 : 1 ≤ k := by omega
  have hsub : k + k - 2 = 2 * (k - 1) := by omega
  have h2 : |Real.cos β| ^ (k + k - 2) = Real.cos β ^ (k + k - 2) := by
    rw [hsub, pow_mul, pow_mul, sq_abs]
  rw [h1, h2]

private lemma weighted_pow_ineq (n : ℕ) (hn : 2 ≤ n) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (n : ℝ) * u ^ (n - 2) ≤ 2 + ((n : ℝ) - 2) * u ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num
  | succ m hm ih =>
    have hm_sub : m + 1 - 2 = (m - 2) + 1 := by omega
    have hpow_le : u ^ (m - 1) ≤ 1 := pow_le_one₀ hu0 hu1
    have hdiff : 0 ≤ (1 - u) * (2 - u ^ (m - 1) * (1 + u)) := by
      refine mul_nonneg (by linarith) ?_
      have : u ^ (m - 1) * (1 + u) ≤ 1 * 2 :=
        mul_le_mul hpow_le (by linarith) (by linarith) (by norm_num)
      linarith
    have hu_ih : (m : ℝ) * u ^ (m - 1) ≤ 2 * u + ((m : ℝ) - 2) * u ^ (m + 1) := by
      have hmul := mul_le_mul_of_nonneg_right ih hu0
      have h1 : u ^ (m - 2) * u = u ^ (m - 1) := by
        rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
      have h2 : u ^ m * u = u ^ (m + 1) := by rw [← pow_succ]
      nlinarith
    have hm1 : m + 1 - 2 = m - 1 := by omega
    have hpow2 : u ^ (m - 1) * u ^ 2 = u ^ (m + 1) := by
      rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
    rw [hm1]
    push_cast
    nlinarith [hdiff, hu_ih, hpow2]

/-- **Sharp exact characterization of non-trainability for two-component states**:
for any $n \ge 2$ and $A_0, A_2 \in \mathbb{C}$, the state
$|\psi\rangle = A_0 |0\rangle^{\otimes n} + A_2 |e_2\rangle$ is non-trainable if and only if
$|A_2| \le \sqrt{\frac{n}{2(n-1)}} |A_0|$. -/
theorem isNonTrainable_twoCompState_iff (n : ℕ) (hn : 2 ≤ n) (A₀ A₂ : ℂ) :
    IsNonTrainable 0 (twoCompState n hn A₀ A₂) ↔
      ‖A₂‖ ≤ Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) - 1))) * ‖A₀‖ := by
  have hmem := twoCompState_mem_symmetricSubspace n hn A₀ A₂
  constructor
  · intro hnt
    have hsharp := (necessary_saturation_conditions_sharp hn hmem hnt).2.2.2
    have hA0 : ⟪ketZero n, twoCompState n hn A₀ A₂⟫_ℂ = A₀ := by
      rw [← dickeCoeff_zero, dickeCoeff_twoCompState]; simp
    have hA2 : dickeCoeff ⟨2, by omega⟩ (twoCompState n hn A₀ A₂) = A₂ := by
      rw [dickeCoeff_twoCompState]; simp
    rwa [hA0, hA2] at hsharp
  · intro hbound
    rw [isNonTrainable_zero_iff_layerMaxAmp hmem]
    intro β
    rw [layerMaxAmp_twoCompState, layerMaxAmp_zero, ← dickeCoeff_zero,
      show dickeCoeff 0 (twoCompState n hn A₀ A₂) = A₀ by simp [dickeCoeff_twoCompState]]
    have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hdiv : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
      rw [Nat.cast_div hdiv (by norm_num), Nat.cast_mul, hsub, Nat.cast_ofNat]
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hprod : Real.sqrt (n.choose 2) * Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) - 1))) =
        (n : ℝ) / 2 := by
      rw [← Real.sqrt_mul (by positivity), hch]
      have hsq : (n : ℝ) * ((n : ℝ) - 1) / 2 * ((n : ℝ) / (2 * ((n : ℝ) - 1))) =
          ((n : ℝ) / 2) ^ 2 := by field_simp [hn1.ne']
      rw [hsq, Real.sqrt_sq (by positivity)]
    have hb_le : Real.sqrt (n.choose 2) * ‖A₂‖ ≤ ((n : ℝ) / 2) * ‖A₀‖ := by
      calc Real.sqrt (n.choose 2) * ‖A₂‖
          ≤ Real.sqrt (n.choose 2) * (Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) - 1))) * ‖A₀‖) :=
            mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
        _ = ((n : ℝ) / 2) * ‖A₀‖ := by rw [← mul_assoc, hprod]
    set u : ℝ := |Real.cos β|
    have hu0 : 0 ≤ u := abs_nonneg _
    have hu1 : u ≤ 1 := Real.abs_cos_le_one β
    have hpow_le : u ^ n ≤ u ^ (n - 2) := by
      have hsplit : u ^ n = u ^ (n - 2) * u ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hn]
      rw [hsplit]
      exact mul_le_of_le_one_right (pow_nonneg hu0 _) (pow_le_one₀ hu0 hu1)
    have hstep1 : (‖A₀‖ - Real.sqrt (n.choose 2) * ‖A₂‖) * u ^ n +
        Real.sqrt (n.choose 2) * ‖A₂‖ * u ^ (n - 2) =
        ‖A₀‖ * u ^ n + (Real.sqrt (n.choose 2) * ‖A₂‖) * (u ^ (n - 2) - u ^ n) := by ring
    rw [hstep1]
    have hstep2 : (Real.sqrt (n.choose 2) * ‖A₂‖) * (u ^ (n - 2) - u ^ n) ≤
        (((n : ℝ) / 2) * ‖A₀‖) * (u ^ (n - 2) - u ^ n) :=
      mul_le_mul_of_nonneg_right hb_le (sub_nonneg.mpr hpow_le)
    have hwp := weighted_pow_ineq n hn hu0 hu1
    have hstep3 : ‖A₀‖ * u ^ n + (((n : ℝ) / 2) * ‖A₀‖) * (u ^ (n - 2) - u ^ n) ≤ ‖A₀‖ := by
      have hcoeff : u ^ n + ((n : ℝ) / 2) * (u ^ (n - 2) - u ^ n) ≤ 1 := by linarith
      nlinarith [norm_nonneg A₀]
    linarith

/-- **Appendix Non-Trainability Theorem (`main.tex:266-274`)**:
for any $n \ge 2$ and $A_0, A_2 \in \mathbb{C}$ satisfying
$|A_2| \le |A_0| / \sqrt{\binom{n}{2}}$, QAOA cannot improve the overlap of
$|\psi\rangle = A_0 |0\rangle^{\otimes n} + A_2 |e_2\rangle$ with $|0\rangle^{\otimes n}$. -/
theorem isNonTrainable_twoCompState_of_appendix_bound (n : ℕ) (hn : 2 ≤ n) (A₀ A₂ : ℂ)
    (hA2 : ‖A₂‖ ≤ ‖A₀‖ / Real.sqrt (n.choose 2)) :
    IsNonTrainable 0 (twoCompState n hn A₀ A₂) := by
  have hmem := twoCompState_mem_symmetricSubspace n hn A₀ A₂
  rw [isNonTrainable_zero_iff_layerMaxAmp hmem]
  intro β
  rw [layerMaxAmp_twoCompState, layerMaxAmp_zero, ← dickeCoeff_zero,
    show dickeCoeff 0 (twoCompState n hn A₀ A₂) = A₀ by simp [dickeCoeff_twoCompState]]
  have hch_pos : 0 < Real.sqrt (n.choose 2) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hn)
  have hb_le : Real.sqrt (n.choose 2) * ‖A₂‖ ≤ ‖A₀‖ := by
    have := mul_le_mul_of_nonneg_left hA2 hch_pos.le
    rwa [mul_div_cancel₀ _ hch_pos.ne'] at this
  have h1 : |Real.cos β| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one β)
  have h2 : |Real.cos β| ^ (n - 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one β)
  have ht1 : (‖A₀‖ - Real.sqrt (n.choose 2) * ‖A₂‖) * |Real.cos β| ^ n ≤
      ‖A₀‖ - Real.sqrt (n.choose 2) * ‖A₂‖ :=
    mul_le_of_le_one_right (sub_nonneg.mpr hb_le) h1
  have ht2 : Real.sqrt (n.choose 2) * ‖A₂‖ * |Real.cos β| ^ (n - 2) ≤
      Real.sqrt (n.choose 2) * ‖A₂‖ :=
    mul_le_of_le_one_right (mul_nonneg hch_pos.le (norm_nonneg _)) h2
  linarith

/-- **Existence of non-trainable symmetric states distinct from $|0\rangle^{\otimes n}$
(`main.tex:263`)**: for every $n \ge 2$, there exists a unit state $|\psi\rangle \in H_s$ with
$|\langle 0^{\otimes n}|\psi\rangle|^2 < 1$ that cannot be trained by QAOA. -/
theorem exists_unit_nonTrainable_mem_symmetricSubspace_lt_one (n : ℕ) (hn : 2 ≤ n) :
    ∃ ψ : QubitSpace n, ψ ∈ symmetricSubspace n ∧ ‖ψ‖ = 1 ∧
      qaoaOverlap 0 ψ < 1 ∧ IsNonTrainable 0 ψ := by
  let c : ℝ := (n.choose 2 : ℝ)
  have hc_pos : 0 < c := Nat.cast_pos.mpr (Nat.choose_pos hn)
  let A₀ : ℂ := ((Real.sqrt (c / (1 + c)) : ℝ) : ℂ)
  let A₂ : ℂ := ((Real.sqrt (1 / (1 + c)) : ℝ) : ℂ)
  let ψ : QubitSpace n := twoCompState n hn A₀ A₂
  have hmem : ψ ∈ symmetricSubspace n := twoCompState_mem_symmetricSubspace n hn A₀ A₂
  have hnA₀ : ‖A₀‖ = Real.sqrt (c / (1 + c)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnA₂ : ‖A₂‖ = Real.sqrt (1 / (1 + c)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnorm : ‖ψ‖ = 1 := by
    have hsq := norm_sq_twoCompState n hn A₀ A₂
    rw [hnA₀, hnA₂, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have h1 : c / (1 + c) + 1 / (1 + c) = 1 := by
      field_simp [show (1 + c : ℝ) ≠ 0 by linarith]; ring
    rw [h1] at hsq
    nlinarith [norm_nonneg ψ]
  have hov : qaoaOverlap 0 ψ < 1 := by
    rw [qaoaOverlap_zero_eq_norm_sq]
    have h0 : ⟪ketZero n, ψ⟫_ℂ = A₀ := by
      rw [← dickeCoeff_zero, dickeCoeff_twoCompState]; simp
    rw [h0, hnA₀, Real.sq_sqrt (by positivity), div_lt_one (by linarith)]
    linarith
  have hbound : ‖A₂‖ ≤ ‖A₀‖ / Real.sqrt (n.choose 2) := by
    rw [hnA₀, hnA₂]
    have hrt : Real.sqrt (c / (1 + c)) / Real.sqrt c = Real.sqrt (1 / (1 + c)) := by
      rw [Real.sqrt_div hc_pos.le, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
      have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
      field_simp [hne]
    exact le_of_eq hrt.symm
  exact ⟨ψ, hmem, hnorm, hov, isNonTrainable_twoCompState_of_appendix_bound n hn A₀ A₂ hbound⟩

/-! ### 2. Coherent Phase Noise Breaks Symmetric Subspace Invariance (`main.tex:221-226`) -/

/-- Matrix representation of the single-qubit coherent phase noise gate
$S_i(\phi) = |0\rangle\langle 0| + e^{i\phi} |1\rangle\langle 1|$ acting on qubit `i`
(`main.tex:225`). -/
def phaseNoiseMatrix {n : ℕ} (i : Fin n) (φ : ℝ) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.diagonal fun x ↦ if x i = 0 then 1 else Complex.exp (Complex.I * (φ : ℂ))

/-- Linear operator of the single-qubit coherent phase noise gate $S_i(\phi)$ (`main.tex:225`). -/
def phaseNoiseOp {n : ℕ} (i : Fin n) (φ : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Matrix.toEuclideanLin (phaseNoiseMatrix i φ)

/-- Coordinate action of `phaseNoiseOp i φ`. -/
@[simp]
theorem phaseNoiseOp_apply_ofLp {n : ℕ} (i : Fin n) (φ : ℝ) (ψ : QubitSpace n)
    (x : Fin n → ZMod 2) :
    (phaseNoiseOp i φ ψ).ofLp x =
      (if x i = 0 then 1 else Complex.exp (Complex.I * (φ : ℂ))) * ψ.ofLp x := by
  rw [phaseNoiseOp, phaseNoiseMatrix, toEuclideanLin_apply_ofLp, Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [Matrix.diagonal_apply_ne _ hy.symm]
  · intro h; exact (h (mem_univ x)).elim

/-- Every single-qubit coherent phase noise gate $S_i(\phi)$ is unitary. -/
@[simp]
theorem phaseNoiseMatrix_conjTranspose_mul_self {n : ℕ} (i : Fin n) (φ : ℝ) :
    (phaseNoiseMatrix i φ)ᴴ * phaseNoiseMatrix i φ = 1 := by
  rw [phaseNoiseMatrix, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    by_cases hxi : x i = 0
    · simp [hxi]
    · simp only [hxi, ↓reduceIte, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have h0 : (starRingEnd ℂ) (Complex.I * (φ : ℂ)) + Complex.I * (φ : ℂ) = 0 := by
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [h0, Complex.exp_zero]
  · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]

/-- Single-qubit coherent phase noise preserves state norms. -/
@[simp]
theorem norm_phaseNoiseOp {n : ℕ} (i : Fin n) (φ : ℝ) (ψ : QubitSpace n) :
    ‖phaseNoiseOp i φ ψ‖ = ‖ψ‖ :=
  norm_toEuclideanLin_of_conjTranspose_mul_self (phaseNoiseMatrix_conjTranspose_mul_self i φ) ψ

/-- **Symmetry breaking by local coherent phase noise (`main.tex:221-226`)**:
for $n \ge 2$ qubits, applying a nontrivial coherent phase error $S_i(\phi)$ ($e^{i\phi} \ne 1$)
to qubit $i$ maps $|+\rangle^{\otimes n}$ strictly outside the symmetric subspace $H_s$. -/
theorem phaseNoiseOp_ketPlus_not_mem_symmetricSubspace {n : ℕ} (hn : 2 ≤ n) (i : Fin n) {φ : ℝ}
    (hφ : Complex.exp (Complex.I * (φ : ℂ)) ≠ 1) :
    phaseNoiseOp i φ (ketPlus n) ∉ symmetricSubspace n := by
  intro hmem
  have hwt := mem_symmetricSubspace_iff_hammingNorm.mp hmem
  let j : Fin n := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hji : j ≠ i := by
    intro h
    dsimp only [j] at h
    by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceIte] at h; have := congrArg Fin.val h; dsimp only at this; omega
    · simp only [hi, ↓reduceIte] at h; have := congrArg Fin.val h; exact hi this.symm
  let xi : Fin n → ZMod 2 := Pi.single i 1
  let xj : Fin n → ZMod 2 := Pi.single j 1
  have hnorm_eq : hammingNorm xi = hammingNorm xj := by
    have h1 : ∀ k : Fin n,
        hammingNorm (Pi.single (M := fun _ : Fin n ↦ ZMod 2) k (1 : ZMod 2)) = 1 := fun k ↦ by
      simp only [hammingNorm]
      have hflt : (Finset.univ.filter fun m : Fin n ↦
          (Pi.single (M := fun _ : Fin n ↦ ZMod 2) k (1 : ZMod 2)) m ≠ 0) = {k} := by
        ext m; by_cases hmk : m = k
        · subst hmk; simp
        · simp [hmk]
      rw [hflt, Finset.card_singleton]
    rw [h1 i, h1 j]
  have heq := hwt xi xj hnorm_eq
  have hxi_i : xi i ≠ 0 := by simp [xi]
  have hxj_i : xj i = 0 := by simp [xj, Pi.single_eq_of_ne hji.symm]
  simp only [phaseNoiseOp_apply_ofLp, ketPlus_apply, hxi_i, hxj_i, ↓reduceIte, one_mul] at heq
  have hscale_ne : ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) ≠ 0 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    exact inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne')
  exact hφ (mul_right_cancel₀ hscale_ne (by simpa using heq))

/-! ### 3. Small-Angle Pauli Noise Expansion (`main.tex:253-256`) -/

/-- Unitary Pauli rotation matrix $e^{-i \phi P}$ for a multi-qubit Pauli operator `P`
(`main.tex:254-255`). -/
def pauliExpMatrix {n : ℕ} (P : PauliOp (Fin n)) (φ : ℝ) :
    Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  NormedSpace.exp ((-Complex.I * (φ : ℂ)) • P.toMatrix)

/-- Linear operator $e^{-i \phi P}$ on `QubitSpace n` (`main.tex:254-255`). -/
def pauliExpOp {n : ℕ} (P : PauliOp (Fin n)) (φ : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  Matrix.toEuclideanLin (pauliExpMatrix P φ)

/-- Closed-form Euler formula for any involutive Pauli operator ($P^2 = 1$):
$e^{-i\phi P} = \cos\phi \cdot I - i \sin\phi \cdot P$. -/
theorem pauliExpMatrix_eq {n : ℕ} {P : PauliOp (Fin n)} (hP : P * P = 1) (φ : ℝ) :
    pauliExpMatrix P φ =
      (Real.cos φ : ℂ) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) -
        (Complex.I * (Real.sin φ : ℂ)) • P.toMatrix := by
  have hsq : P.toMatrix * P.toMatrix = 1 := by
    rw [← PauliOp.toMatrix_mul, hP, PauliOp.toMatrix_one]
  exact exp_neg_I_smul_of_sq_eq_one hsq φ

/-- Exact expectation inner product $\langle\psi | e^{-i\phi P} | \psi\rangle
= \cos\phi - i \sin\phi \langle\psi | P | \psi\rangle$ for any involutive Pauli $P^2 = 1$ and
unit state $\|\psi\| = 1$ (`main.tex:255`). -/
theorem inner_pauliExpOp_self {n : ℕ} {P : PauliOp (Fin n)} (hP : P * P = 1) {ψ : QubitSpace n}
    (hψ : ‖ψ‖ = 1) (φ : ℝ) :
    ⟪ψ, pauliExpOp P φ ψ⟫_ℂ =
      (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) * ⟪ψ, P.toLin ψ⟫_ℂ := by
  have hop : pauliExpOp P φ ψ =
      (Real.cos φ : ℂ) • ψ - (Complex.I * (Real.sin φ : ℂ)) • P.toLin ψ := by
    have hone : Matrix.toEuclideanLin (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) ψ = ψ := by
      ext x; simp
    rw [pauliExpOp, pauliExpMatrix_eq hP φ, map_sub, map_smul, map_smul, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, hone, PauliOp.toLin_def]
  have hself : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  rw [hop, inner_sub_right, inner_smul_right, inner_smul_right, hself, mul_one]

/-- Exact symmetrized inner product under sign reversal $\phi \mapsto -\phi$:
$\frac{1}{2}(\langle\psi|e^{-i\phi P}|\psi\rangle + \langle\psi|e^{i\phi P}|\psi\rangle)
= \cos\phi$. -/
theorem avg_inner_pauliExpOp_self_neg {n : ℕ} {P : PauliOp (Fin n)} (hP : P * P = 1)
    {ψ : QubitSpace n} (hψ : ‖ψ‖ = 1) (φ : ℝ) :
    (⟪ψ, pauliExpOp P φ ψ⟫_ℂ + ⟪ψ, pauliExpOp P (-φ) ψ⟫_ℂ) / 2 = (Real.cos φ : ℂ) := by
  rw [inner_pauliExpOp_self hP hψ φ, inner_pauliExpOp_self hP hψ (-φ), Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma abs_sin_sub_self_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - Real.sin t ∧ t - Real.sin t ≤ t ^ 3 / 6 := by
    intro t ht
    have h1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ 1 - Real.cos s := fun s _ ↦ by linarith [Real.cos_le_one s]
    have h2 : ∀ s : ℝ, 0 ≤ s → 1 - Real.cos s ≤ s ^ 2 / 2 := fun s hs ↦ by
      have hf : MonotoneOn (fun r : ℝ ↦ r ^ 2 / 2 - (1 - Real.cos r)) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact ((continuous_pow 2).div_const 2).sub (continuous_const.sub Real.continuous_cos)
            |>.continuousOn
        · exact fun r _ ↦
            ((((hasDerivAt_pow 2 r).div_const 2).fun_sub
              ((hasDerivAt_const r (1 : ℝ)).fun_sub (Real.hasDerivAt_cos r)))).differentiableAt
                |>.differentiableWithinAt
        · intro r hr
          have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2 - (1 - Real.cos r)) (r - Real.sin r) r := by
            have := ((hasDerivAt_pow 2 r).div_const 2).fun_sub
              ((hasDerivAt_const r (1 : ℝ)).fun_sub (Real.hasDerivAt_cos r))
            convert this using 1; ring
          rw [hd.deriv]
          have hsin : Real.sin r ≤ r := Real.sin_le (by simp at hr; exact hr.le)
          linarith
      have h0 := hf (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hs hs
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.cos_zero, sub_self] at h0
      linarith
    constructor
    · linarith [Real.sin_le ht]
    · have hf : MonotoneOn (fun r : ℝ ↦ r ^ 3 / 6 - (r - Real.sin r)) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact ((continuous_pow 3).div_const 6).sub (continuous_id.sub Real.continuous_sin)
            |>.continuousOn
        · exact fun r _ ↦
            ((((hasDerivAt_pow 3 r).div_const 6).fun_sub
              ((hasDerivAt_id' r).fun_sub (Real.hasDerivAt_sin r)))).differentiableAt
                |>.differentiableWithinAt
        · intro r hr
          have hd : HasDerivAt (fun r : ℝ ↦ r ^ 3 / 6 - (r - Real.sin r))
              (r ^ 2 / 2 - (1 - Real.cos r)) r := by
            have := ((hasDerivAt_pow 3 r).div_const 6).fun_sub
              ((hasDerivAt_id' r).fun_sub (Real.hasDerivAt_sin r))
            convert this using 1; norm_num; ring
          rw [hd.deriv]
          have hhr : 0 ≤ r := by simp at hr; exact hr.le
          linarith [h2 r hhr]
      have h0 := hf (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
      simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.sin_zero, sub_self] at h0
      linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_sub_comm, abs_of_nonneg (hnonneg x hx).1]
    exact (hnonneg x hx).2
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    rw [abs_of_nonpos hx]
    have hrew : Real.sin x - x = (-x) - Real.sin (-x) := by rw [Real.sin_neg]; ring
    rw [hrew, abs_of_nonneg (hnonneg (-x) hnx).1]
    exact (hnonneg (-x) hnx).2

private lemma abs_cos_sub_quad_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 4 / 24 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t →
      0 ≤ Real.cos t - (1 - t ^ 2 / 2) ∧ Real.cos t - (1 - t ^ 2 / 2) ≤ t ^ 4 / 24 := by
    intro t ht
    constructor
    · have hf : MonotoneOn (fun r : ℝ ↦ Real.cos r - (1 - r ^ 2 / 2)) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2))
            |>.continuousOn
        · exact fun r _ ↦
            ((Real.hasDerivAt_cos r).fun_sub
              ((hasDerivAt_const r (1 : ℝ)).fun_sub
                ((hasDerivAt_pow 2 r).div_const 2))).differentiableAt.differentiableWithinAt
        · intro r hr
          have hd : HasDerivAt (fun r : ℝ ↦ Real.cos r - (1 - r ^ 2 / 2)) (r - Real.sin r) r := by
            have := (Real.hasDerivAt_cos r).fun_sub
              ((hasDerivAt_const r (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 r).div_const 2))
            convert this using 1; ring
          rw [hd.deriv]
          have hhr : 0 ≤ r := by simp at hr; exact hr.le
          linarith [Real.sin_le hhr]
      have h0 := hf (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
      simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, sub_self] at h0
      exact h0
    · have hf : MonotoneOn (fun r : ℝ ↦ r ^ 4 / 24 - (Real.cos r - (1 -
      r ^ 2 / 2))) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact ((continuous_pow 4).div_const 24).sub
            (Real.continuous_cos.sub (continuous_const.sub ((continuous_pow 2).div_const 2)))
            |>.continuousOn
        · exact fun r _ ↦
            (((hasDerivAt_pow 4 r).div_const 24).fun_sub
              ((Real.hasDerivAt_cos r).fun_sub
                ((hasDerivAt_const r (1 : ℝ)).fun_sub
                  ((hasDerivAt_pow 2 r).div_const 2)))).differentiableAt.differentiableWithinAt
        · intro r hr
          have hd : HasDerivAt (fun r : ℝ ↦ r ^ 4 / 24 - (Real.cos r - (1 - r ^ 2 / 2)))
              (r ^ 3 / 6 - (r - Real.sin r)) r := by
            have := ((hasDerivAt_pow 4 r).div_const 24).fun_sub
              ((Real.hasDerivAt_cos r).fun_sub
                ((hasDerivAt_const r (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 r).div_const 2)))
            convert this using 1; ring
          rw [hd.deriv]
          have hhr : 0 ≤ r := by simp at hr; exact hr.le
          have hs := abs_sin_sub_self_le r
          rw [abs_of_nonneg hhr, abs_sub_comm, abs_of_nonneg (by linarith [Real.sin_le hhr])] at hs
          linarith
      have h0 := hf (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
      simp only [zero_pow (by norm_num : 4 ≠ 0), zero_div, Real.cos_zero,
        zero_pow (by norm_num : 2 ≠ 0), sub_zero, sub_self] at h0
      linarith
  have hge := hnonneg |x| (abs_nonneg x)
  have hcos_abs : Real.cos |x| = Real.cos x := Real.cos_abs x
  have hsq_abs : |x| ^ 2 = x ^ 2 := sq_abs x
  rw [hcos_abs, hsq_abs] at hge
  rw [abs_of_nonneg hge.1]
  exact hge.2

/-- Explicit third-order Taylor remainder bound for the small-angle Pauli noise inner product
(`main.tex:255`):
$$\left|\langle\psi|e^{-i\phi P}|\psi\rangle - \left(1 - i\phi\langle\psi|P|\psi\rangle
  - \frac{\phi^2}{2}\right)\right| \le \frac{|\phi|^3}{6} + \frac{|\phi|^4}{24}.$$ -/
theorem norm_inner_pauliExpOp_self_sub_quad_le {n : ℕ} {P : PauliOp (Fin n)} (hP : P * P = 1)
    {ψ : QubitSpace n} (hψ : ‖ψ‖ = 1) (φ : ℝ) :
    ‖⟪ψ, pauliExpOp P φ ψ⟫_ℂ -
      (1 - Complex.I * (φ : ℂ) * ⟪ψ, P.toLin ψ⟫_ℂ - (φ : ℂ) ^ 2 / 2)‖ ≤
      |φ| ^ 3 / 6 + |φ| ^ 4 / 24 := by
  rw [inner_pauliExpOp_self hP hψ φ]
  have hsplit :
      (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) * ⟪ψ, P.toLin ψ⟫_ℂ -
        (1 - Complex.I * (φ : ℂ) * ⟪ψ, P.toLin ψ⟫_ℂ - (φ : ℂ) ^ 2 / 2) =
      (((Real.cos φ - (1 - φ ^ 2 / 2) : ℝ) : ℂ)) +
        (-Complex.I * (((Real.sin φ - φ : ℝ) : ℂ)) * ⟪ψ, P.toLin ψ⟫_ℂ) := by
    push_cast; ring
  rw [hsplit]
  have hPnorm : ‖P.toLin ψ‖ = 1 := by
    rw [PauliOp.toLin_def,
      norm_toEuclideanLin_of_conjTranspose_mul_self (PauliOp.toMatrix_conjTranspose_mul_self P), hψ]
  have hinner_le : ‖⟪ψ, P.toLin ψ⟫_ℂ‖ ≤ 1 := by
    calc ‖⟪ψ, P.toLin ψ⟫_ℂ‖ ≤ ‖ψ‖ * ‖P.toLin ψ‖ := norm_inner_le_norm ψ (P.toLin ψ)
      _ = 1 := by rw [hψ, hPnorm, mul_one]
  calc
    ‖(((Real.cos φ - (1 - φ ^ 2 / 2) : ℝ) : ℂ)) +
        (-Complex.I * (((Real.sin φ - φ : ℝ) : ℂ)) * ⟪ψ, P.toLin ψ⟫_ℂ)‖
      ≤ ‖(((Real.cos φ - (1 - φ ^ 2 / 2) : ℝ) : ℂ))‖ +
          ‖-Complex.I * (((Real.sin φ - φ : ℝ) : ℂ)) * ⟪ψ, P.toLin ψ⟫_ℂ‖ := norm_add_le _ _
    _ = |Real.cos φ - (1 - φ ^ 2 / 2)| + |Real.sin φ - φ| * ‖⟪ψ, P.toLin ψ⟫_ℂ‖ := by
          simp only [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs]
    _ ≤ |φ| ^ 4 / 24 + |φ| ^ 3 / 6 * 1 := by
          gcongr
          · exact abs_cos_sub_quad_le φ
          · exact abs_sin_sub_self_le φ
    _ = |φ| ^ 3 / 6 + |φ| ^ 4 / 24 := by ring

/-- Exact zero-mean quadratic expectation identity (`main.tex:255`): for any finite probability
distribution `(w, φ)` with $\sum_\omega w_\omega = 1$ and $\sum_\omega w_\omega \phi_\omega = 0$,
the expectation of $\langle\psi|(1 - i\phi P - \phi^2/2)|\psi\rangle$ equals
$1 - \frac{1}{2}\sum_\omega w_\omega \phi_\omega^2$. -/
theorem sum_pauliNoiseQuad_eq_one_sub_half_secondMoment {n : ℕ} {ι : Type*} [Fintype ι]
    (P : PauliOp (Fin n)) {ψ : QubitSpace n} (hψ : ‖ψ‖ = 1) (w φ : ι → ℝ)
    (hw : ∑ ω : ι, w ω = 1) (hmean : ∑ ω : ι, w ω * φ ω = 0) :
    (∑ ω : ι, (w ω : ℂ) *
      ⟪ψ, ψ - (Complex.I * (φ ω : ℂ)) • P.toLin ψ - ((φ ω : ℂ) ^ 2 / 2) • ψ⟫_ℂ) =
      (1 : ℂ) - ((∑ ω : ι, w ω * φ ω ^ 2 : ℝ) : ℂ) / 2 := by
  have hself : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  have hterm : ∀ ω : ι,
      (w ω : ℂ) * ⟪ψ, ψ - (Complex.I * (φ ω : ℂ)) • P.toLin ψ - ((φ ω : ℂ) ^ 2 / 2) • ψ⟫_ℂ =
      (w ω : ℂ) - (Complex.I * ⟪ψ, P.toLin ψ⟫_ℂ) * ((w ω * φ ω : ℝ) : ℂ) -
        ((w ω * φ ω ^ 2 : ℝ) : ℂ) / 2 := fun ω ↦ by
    rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hself, mul_one]
    push_cast; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  have hwC : (∑ ω : ι, (w ω : ℂ)) = 1 := by exact_mod_cast hw
  have hmC : (∑ ω : ι, ((w ω * φ ω : ℝ) : ℂ)) = 0 := by exact_mod_cast hmean
  have hvC : (∑ ω : ι, ((w ω * φ ω ^ 2 : ℝ) : ℂ)) = ((∑ ω : ι, w ω * φ ω ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hwC, hmC, hvC, mul_zero, sub_zero]

/-! ### 4. Concrete Non-Degenerate Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate joint-hypothesis witness on $n = 3$ qubits inhabiting all
hypotheses of Proposition 1 (`prop_necessary_conditions`) and exhibiting a genuine unit symmetric
state $|\psi\rangle = \frac{\sqrt{3}}{2}|0\rangle^{\otimes 3} + \frac{1}{2}|e_2\rangle$ with
nontrivial overlap $|\langle 0^{\otimes 3}|\psi\rangle|^2 = \frac{3}{4} \in (0, 1)$, non-zero
$|A_2| = \frac{1}{2}$, and full non-trainability `IsNonTrainable 0 ψ`. -/
theorem nonvacuity_witness_three_qubits :
    ∃ ψ : QubitSpace 3, ψ ∈ symmetricSubspace 3 ∧ ‖ψ‖ = 1 ∧
      qaoaOverlap 0 ψ = 3 / 4 ∧ dickeCoeff ⟨2, by omega⟩ ψ ≠ 0 ∧
      IsNonTrainable 0 ψ ∧
      dickeCoeff ⟨1, by omega⟩ ψ = 0 ∧
      ‖dickeCoeff ⟨2, by omega⟩ ψ‖ ≤
        Real.sqrt ((2 * (3 : ℝ)) / ((3 : ℝ) - 1)) * ‖⟪ketZero 3, ψ⟫_ℂ‖ := by
  let A₀ : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  let A₂ : ℂ := ((1 / 2 : ℝ) : ℂ)
  let ψ : QubitSpace 3 := twoCompState 3 (by omega) A₀ A₂
  have hmem : ψ ∈ symmetricSubspace 3 := twoCompState_mem_symmetricSubspace 3 (by omega) A₀ A₂
  have hnA₀ : ‖A₀‖ = Real.sqrt 3 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnA₂ : ‖A₂‖ = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hnorm : ‖ψ‖ = 1 := by
    have hsq := norm_sq_twoCompState 3 (by omega) A₀ A₂
    rw [hnA₀, hnA₂] at hsq
    have hval : (Real.sqrt 3 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [hval] at hsq
    nlinarith [norm_nonneg ψ]
  have hov : qaoaOverlap 0 ψ = 3 / 4 := by
    rw [qaoaOverlap_zero_eq_norm_sq]
    have h0 : ⟪ketZero 3, ψ⟫_ℂ = A₀ := by
      rw [← dickeCoeff_zero, dickeCoeff_twoCompState]; simp
    rw [h0, hnA₀, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hA2_ne : dickeCoeff ⟨2, by omega⟩ ψ ≠ 0 := by
    rw [dickeCoeff_twoCompState]; simp [A₂]
  have hbound : ‖A₂‖ ≤ ‖A₀‖ / Real.sqrt (Nat.choose 3 2) := by
    have hch : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
    rw [hnA₀, hnA₂, hch]
    have hrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    have heq : Real.sqrt 3 / 2 / Real.sqrt 3 = 1 / 2 := by field_simp [hrt]
    exact le_of_eq heq.symm
  have hnt : IsNonTrainable 0 ψ :=
    isNonTrainable_twoCompState_of_appendix_bound 3 (by omega) A₀ A₂ hbound
  obtain ⟨hA1, -, -, hcond2⟩ := prop_necessary_conditions (n := 3) (by omega) hmem hnt
  exact ⟨ψ, hmem, hnorm, hov, hA2_ne, hnt, hA1, hcond2⟩

/-- Unconditional non-degenerate witness for **Definition 1 (`SaturatesAtDepth`)**: on $n = 2$
qubits, the layerwise trajectory starting at $|e_1\rangle$ (overlap $0$) uniquely achieves optimal
1-layer overlap $1/2 < 1$ at $\psi_1 = \frac{-i}{\sqrt{2}}(|00\rangle + |11\rangle)$ and then
saturates at depth $p^* = 1$ (attaining the sharp non-trainability threshold
$|A_2| = \sqrt{\frac{n}{2(n-1)}}|A_0|$). -/
theorem saturatesAtDepth_witness_two_qubits :
    ∃ seq : ℕ → QubitSpace 2,
      seq 0 = dickeState 2 ⟨1, by omega⟩ ∧
      (∀ p : ℕ, seq p ∈ symmetricSubspace 2 ∧ ‖seq p‖ = 1) ∧
      qaoaOverlap 0 (seq 0) = 0 ∧
      qaoaOverlap 0 (seq 1) = 1 / 2 ∧
      SaturatesAtDepth 0 seq 1 := by
  let ψ₀ : QubitSpace 2 := dickeState 2 ⟨1, by omega⟩
  let c : ℂ := -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let ψ₁ : QubitSpace 2 := twoCompState 2 (by omega) c c
  have hψ₀_mem : ψ₀ ∈ symmetricSubspace 2 := dickeState_mem_symmetricSubspace 2 ⟨1, by omega⟩
  have hψ₁_mem : ψ₁ ∈ symmetricSubspace 2 := twoCompState_mem_symmetricSubspace 2 (by omega) c c
  have hc_norm : ‖c‖ = (Real.sqrt 2)⁻¹ := by
    simp [c, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hψ₁_norm : ‖ψ₁‖ = 1 := by
    have hsq := norm_sq_twoCompState 2 (by omega) c c
    rw [hc_norm, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    nlinarith [norm_nonneg ψ₁]
  have hov₀ : qaoaOverlap 0 ψ₀ = 0 := by
    rw [qaoaOverlap_zero_eq_norm_sq, ← dickeCoeff_zero]
    have h0 : dickeCoeff (0 : Fin 3) ψ₀ = 0 := by
      change dickeCoeff ⟨0, by omega⟩ (dickeState 2 ⟨1, by omega⟩) = 0
      rw [dickeCoeff_dickeState]; simp
    rw [h0]; simp
  have hov₁ : qaoaOverlap 0 ψ₁ = 1 / 2 := by
    rw [qaoaOverlap_zero_eq_norm_sq, ← dickeCoeff_zero]
    have h0 : dickeCoeff (0 : Fin 3) ψ₁ = c := by simp [ψ₁, dickeCoeff_twoCompState]
    rw [h0, hc_norm, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hstep : qaoaLayer 0 0 (Real.pi / 4) ψ₀ = ψ₁ := by
    let y₁ : Fin 2 → ZMod 2 := Pi.single (M := fun _ : Fin 2 ↦ ZMod 2) 0 1
    let y₂ : Fin 2 → ZMod 2 := Pi.single (M := fun _ : Fin 2 ↦ ZMod 2) 1 1
    have hy₁₂ : y₁ ≠ y₂ := by
      intro h; have := congrFun h 0; simp [y₁, y₂] at this
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
      fin_cases z
      · left; rfl
      · right; rfl
    have hhm : ∀ x : Fin 2 → ZMod 2,
        hammingNorm x = (if x 0 ≠ 0 then 1 else 0) + (if x 1 ≠ 0 then 1 else 0) := fun x ↦ by
      simp [hammingNorm, Fin.sum_univ_two, Finset.card_filter]
    have hhd : ∀ x y : Fin 2 → ZMod 2,
        hammingDist x y = (if x 0 ≠ y 0 then 1 else 0) + (if x 1 ≠ y 1 then 1 else 0) :=
      fun x y ↦ by simp [hammingDist, Fin.sum_univ_two, Finset.card_filter]
    have hy₁_0 : y₁ 0 = 1 := by simp [y₁]
    have hy₁_1 : y₁ 1 = 0 := by simp [y₁]
    have hy₂_0 : y₂ 0 = 0 := by simp [y₂]
    have hy₂_1 : y₂ 1 = 1 := by simp [y₂]
    have hψ₀_y₁ : ψ₀.ofLp y₁ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      rw [dickeState_apply, hhm y₁, hy₁_0, hy₁_1]
      simp
    have hψ₀_y₂ : ψ₀.ofLp y₂ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      rw [dickeState_apply, hhm y₂, hy₂_0, hy₂_1]
      simp
    have hψ₀_other : ∀ y : Fin 2 → ZMod 2, y ≠ y₁ → y ≠ y₂ → ψ₀.ofLp y = 0 := by
      intro y h1 h2
      rw [dickeState_apply]
      have hne1 : hammingNorm y ≠ 1 := by
        rw [hhm y]
        rcases hz2 (y 0) with ha | ha <;> rcases hz2 (y 1) with hb | hb
        · simp [ha, hb]
        · exfalso; apply h2; ext i; fin_cases i <;> simp [ha, hb, hy₂_0, hy₂_1]
        · exfalso; apply h1; ext i; fin_cases i <;> simp [ha, hb, hy₁_0, hy₁_1]
        · simp [ha, hb]
      simp [hne1]
    have hrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    ext x
    rw [qaoaLayer_apply, phaseOp_zero, LinearMap.id_apply, mixerOp_apply_ofLp]
    rw [Finset.sum_eq_add y₁ y₂ hy₁₂]
    · rw [mixerMatrix_apply, mixerMatrix_apply, hψ₀_y₁, hψ₀_y₂, hhd x y₁, hhd x y₂,
        hy₁_0, hy₁_1, hy₂_0, hy₂_1, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hψ₁_x : ψ₁.ofLp x =
          c * (dickeState 2 0).ofLp x + c * (dickeState 2 ⟨2, by omega⟩).ofLp x := by
        simp [ψ₁, twoCompState]
      rw [hψ₁_x, dickeState_apply, dickeState_apply, hhm x]
      rcases hz2 (x 0) with hx0 | hx0 <;> rcases hz2 (x 1) with hx1 | hx1
      · simp [hx0, hx1, c]
        field_simp [hrt2]
        ring_nf; rw [hsq2]; ring
      · simp [hx0, hx1]
        field_simp [hrt2]
        rw [Complex.I_sq]; ring
      · simp [hx0, hx1]
        field_simp [hrt2]
        rw [Complex.I_sq]; ring
      · simp [hx0, hx1, c]
        field_simp [hrt2]
        ring_nf; rw [hsq2]; ring
    · intro y _ hy; rw [hψ₀_other y hy.1 hy.2, mul_zero]
    · intro h; exact (h (mem_univ _)).elim
    · intro h; exact (h (mem_univ _)).elim
  have hopt₀ : IsLayerwiseOptimalStep 0 ψ₀ ψ₁ := by
    rw [isLayerwiseOptimalStep_iff]
    refine ⟨⟨0, Real.pi / 4, hstep.symm⟩, fun γ β ↦ ?_⟩
    rw [hov₁, qaoaOverlap_zero_eq_norm_sq, inner_ketZero_qaoaLayer_zero hψ₀_mem γ β]
    have hA0 : dickeCoeff (0 : Fin 3) ψ₀ = 0 := by
      change dickeCoeff ⟨0, by omega⟩ (dickeState 2 ⟨1, by omega⟩) = 0
      rw [dickeCoeff_dickeState]; simp
    have hA1 : dickeCoeff ⟨1, by omega⟩ ψ₀ = 1 := by
      rw [dickeCoeff_dickeState]; simp
    have hA2 : dickeCoeff ⟨2, by omega⟩ ψ₀ = 0 := by
      rw [dickeCoeff_dickeState]; simp [Fin.ext_iff]
    rw [hA0, zero_mul, zero_mul, zero_add, dickeSinSum_eq_sin_mul_sum, Fin.sum_univ_two]
    have hsucc0 : (0 : Fin 2).succ = ⟨1, by omega⟩ := rfl
    have hsucc1 : (1 : Fin 2).succ = ⟨2, by omega⟩ := rfl
    rw [hsucc0, hsucc1, hA1, hA2]
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Nat.reduceSub, pow_one, pow_zero,
      mul_one, mul_zero, zero_mul, add_zero, Nat.choose_one_right, Nat.cast_ofNat]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hprod_le : |Real.sin β| * |Real.cos β| ≤ 1 / 2 := by
      nlinarith [sq_nonneg (|Real.sin β| - |Real.cos β|), Real.sin_sq_add_cos_sq β,
        sq_abs (Real.sin β), sq_abs (Real.cos β)]
    have hsq_eq : (|Real.sin β| * (|Real.cos β| * Real.sqrt 2)) ^ 2 =
        2 * (|Real.sin β| * |Real.cos β|) ^ 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [hs2]
    rw [hsq_eq]
    have hprod_nn : 0 ≤ |Real.sin β| * |Real.cos β| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith
  have hnt₁ : IsNonTrainable 0 ψ₁ := by
    rw [isNonTrainable_twoCompState_iff 2 (by omega) c c]
    have hrt1 : Real.sqrt (((2 : ℕ) : ℝ) / (2 * (((2 : ℕ) : ℝ) - 1))) = 1 := by
      have : (((2 : ℕ) : ℝ)) / (2 * ((((2 : ℕ) : ℝ)) - 1)) = 1 := by norm_num
      rw [this, Real.sqrt_one]
    rw [hrt1, one_mul]
  let seq : ℕ → QubitSpace 2 := fun p ↦ if p = 0 then ψ₀ else ψ₁
  have htraj : IsLayerwiseTrajectory 0 seq := by
    rw [isLayerwiseTrajectory_iff]
    intro p
    cases p with
    | zero => simpa [seq] using hopt₀
    | succ k =>
      simp only [seq, Nat.succ_ne_zero, ↓reduceIte]
      rw [isLayerwiseOptimalStep_iff]
      exact ⟨⟨0, 0, by simp [qaoaLayer_zero_zero]⟩, isNonTrainable_iff.mp hnt₁⟩
  refine ⟨seq, rfl, fun p ↦ ?_, by simpa [seq] using hov₀, by simpa [seq] using hov₁, ?_⟩
  · cases p with
    | zero => exact ⟨hψ₀_mem, norm_dickeState 2 ⟨1, by omega⟩⟩
    | succ _ => exact ⟨hψ₁_mem, hψ₁_norm⟩
  · rw [saturatesAtDepth_iff]
    refine ⟨htraj, ⟨?_, ?_⟩, fun p hp ↦ ?_⟩
    · simp [seq]
    · simp only [seq, one_ne_zero, ↓reduceIte, hov₁]; norm_num
    · have hp0 : p = 0 := by omega
      subst hp0
      simp only [seq, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, hov₀, hov₁]
      norm_num

end Papers.arxiv_2106_13814

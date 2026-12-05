module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinsheng Liu, Yiwei Yan, Li You, Wenji
   Wang, Hongtao Duan, "Spatial Covariance Matrix Reconstruction for DOA Estimation in Hybrid
   Massive MIMO Systems with Multiple Radio Frequency Chains", arXiv:2106.10709 (v1),
   https://arxiv.org/abs/2106.10709. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2106_10709.ToeplitzCompression

/-!
# Predetermined DOA Orthogonalization and Inversion-Free SCM Recovery

This module formalizes Section IV-B and the main reconstruction results of Yinsheng Liu, Yiwei
Yan, Li You, Wenji Wang, and Hongtao Duan, *Spatial Covariance Matrix Reconstruction for DOA
Estimation in Hybrid Massive MIMO Systems with Multiple Radio Frequency Chains*
(`arXiv:2106.10709v1`).

## Main declarations

- `Papers.arxiv_2106_10709.predeterminedSpatialFreq`,
  `Papers.arxiv_2106_10709.predeterminedDOA`: uniform spatial-frequency DOA grid
  $\theta^{(q)} = \arcsin(-1 + 2q/Q)$.
- `Papers.arxiv_2106_10709.steering_quartet_phase`,
  `Papers.arxiv_2106_10709.sum_exp_predeterminedSpatialFreq`: steering-quartet phase
  cancellation and uniform spatial-frequency DFT orthogonality.
- `Papers.arxiv_2106_10709.gramMatrix_apply`,
  `Papers.arxiv_2106_10709.gramMatrix_isDiag`,
  `Papers.arxiv_2106_10709.gramMatrix_eq_diagonal`,
  `Papers.arxiv_2106_10709.gramMatrix_isUnit`,
  `Papers.arxiv_2106_10709.gramDiagWeight_eq_piecewise`: exact diagonalization and invertibility
  of the Gram matrix $\mathbf{B}_{n_1, n_2}^{\mathrm{H}} \mathbf{B}_{n_1, n_2}$ for
  $Q \ge 2M/N - 1$ with explicit positive diagonal entries.
- `Papers.arxiv_2106_10709.closedFormLagRecovery`,
  `Papers.arxiv_2106_10709.leastSquares_eq_closedFormLagRecovery`,
  `Papers.arxiv_2106_10709.closedFormLagRecovery_eq`,
  `Papers.arxiv_2106_10709.reconstructSubSCM_eq`,
  `Papers.arxiv_2106_10709.reconstructOverallSCM_eq`: equivalence between the matrix-inverse
  least-squares estimator and closed-form diagonal division, yielding inversion-free exact
  recovery of Toeplitz sub-SCMs and the overall spatial covariance matrix.
- `Papers.arxiv_2106_10709.nonvacuity_hybridMIMO_exact_recovery`: concrete non-degenerate
  hybrid massive MIMO witness demonstrating joint satisfiability of all hypotheses.

## Source correspondence

- `predeterminedSpatialFreq`, `predeterminedDOA`, `half_sin_predeterminedDOA`: Equations
  (31)–(32) (`manuscript_double.tex:283-288`).
- `steering_quartet_phase`, `sum_exp_predeterminedSpatialFreq`, `gramMatrix_apply`,
  `gramMatrix_isDiag`, `gramMatrix_eq_diagonal`, `gramMatrix_isUnit`,
  `gramDiagWeight_eq_piecewise`: Equations (39)–(43) (`manuscript_double.tex:337-359`).
- `closedFormLagRecovery`, `leastSquares_eq_closedFormLagRecovery`, `reconstructSubSCM_eq`,
  `reconstructOverallSCM_eq`: Equations (29)–(30), (10), and Section IV-B
  (`manuscript_double.tex:194-200`, `268-273`, `359`).
-/

public section

namespace Papers.arxiv_2106_10709

open Complex Real Matrix

/-- Predetermined spatial frequency $v^{(q)} = -0.5 + q / Q$ for $q \in \{0, \dots, Q - 1\}$. -/
noncomputable def predeterminedSpatialFreq (Q : ℕ) (q : Fin Q) : ℝ :=
  -(1 / 2 : ℝ) + (q.1 : ℝ) / (Q : ℝ)

theorem predeterminedSpatialFreq_def (Q : ℕ) (q : Fin Q) :
    predeterminedSpatialFreq Q q = -(1 / 2 : ℝ) + (q.1 : ℝ) / (Q : ℝ) := by
  unfold predeterminedSpatialFreq; rfl

/-- Predetermined DOA angle $\theta^{(q)} = \arcsin(-1 + 2q / Q)$ corresponding to uniform
spatial frequency $v^{(q)} = -0.5 + q / Q$. -/
noncomputable def predeterminedDOA (Q : ℕ) (q : Fin Q) : ℝ :=
  Real.arcsin (-1 + 2 * (q.1 : ℝ) / (Q : ℝ))

theorem predeterminedDOA_def (Q : ℕ) (q : Fin Q) :
    predeterminedDOA Q q = Real.arcsin (-1 + 2 * (q.1 : ℝ) / (Q : ℝ)) := by
  unfold predeterminedDOA; rfl

/-- Spatial-frequency identity $(d / \lambda) \sin \theta^{(q)} = 0.5 \sin \theta^{(q)} = v^{(q)}$
for every predetermined DOA $\theta^{(q)}$ ($0 \le q < Q$). -/
theorem half_sin_predeterminedDOA {Q : ℕ} (hQ : 0 < Q) (q : Fin Q) :
    (1 / 2 : ℝ) * Real.sin (predeterminedDOA Q q) = predeterminedSpatialFreq Q q := by
  unfold predeterminedDOA predeterminedSpatialFreq
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hqle : (q.1 : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt q.2)
  have hlo : -1 ≤ -1 + 2 * (q.1 : ℝ) / (Q : ℝ) := by
    have : 0 ≤ 2 * (q.1 : ℝ) / (Q : ℝ) := by positivity
    linarith
  have hhi : -1 + 2 * (q.1 : ℝ) / (Q : ℝ) ≤ 1 := by
    have hdiv : 2 * (q.1 : ℝ) / (Q : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hQpos]
      linarith
    linarith
  rw [Real.sin_arcsin hlo hhi]
  ring

/-- Subarray steering vector entry evaluated at the $q$-th predetermined DOA $\theta^{(q)}$. -/
theorem subarraySteering_predeterminedDOA {Q : ℕ} (hQ : 0 < Q) (M N : ℕ) (n : Fin N)
    (q : Fin Q) (m : Fin (M / N)) :
    subarraySteering M N n (predeterminedDOA Q q) m =
      Complex.exp (Complex.I * 2 * ↑Real.pi * ↑(predeterminedSpatialFreq Q q) *
        ↑(n.1 * (M / N) + m.1)) := by
  rw [subarraySteering_apply]
  congr 1
  have hsin := half_sin_predeterminedDOA hQ q
  have hsinC : (↑(Real.sin (predeterminedDOA Q q)) : ℂ) =
      2 * (↑(predeterminedSpatialFreq Q q) : ℂ) := by
    exact_mod_cast (by linarith : Real.sin (predeterminedDOA Q q) =
      2 * predeterminedSpatialFreq Q q)
  rw [hsinC]
  ring

/-- Phase-cancellation identity for any quartet of steering entries in
$b_{n_1, n_2}^{(q)*}[m_1] \cdot b_{n_1, n_2}^{(q)}[m_2]$: the block indices $n_1, n_2$ and
summation indices $i_1, i_2$ cancel identically, leaving $\exp(j 2\pi v^{(q)} (m_1 - m_2))$. -/
theorem steering_quartet_phase {Q : ℕ} (hQ : 0 < Q) {M N : ℕ} (hK : 0 < M / N)
    (n₁ n₂ : Fin N) (q : Fin Q) (m₁ m₂ : Fin (2 * (M / N) - 1))
    {i₁ j₁ i₂ j₂ : Fin (M / N)}
    (hj₁ : (M / N - 1 - j₁.1) + i₁.1 = m₁.1)
    (hj₂ : (M / N - 1 - j₂.1) + i₂.1 = m₂.1) :
    star (subarraySteering M N n₂ (predeterminedDOA Q q) j₁) *
        subarraySteering M N n₁ (predeterminedDOA Q q) i₁ *
        (subarraySteering M N n₂ (predeterminedDOA Q q) j₂ *
          star (subarraySteering M N n₁ (predeterminedDOA Q q) i₂)) =
      Complex.exp (Complex.I * 2 * ↑Real.pi * ↑(predeterminedSpatialFreq Q q) *
        ((m₁.1 : ℂ) - (m₂.1 : ℂ))) := by
  simp only [subarraySteering_predeterminedDOA hQ, Complex.star_def, ← Complex.exp_conj,
    ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, conj_natCast, Complex.conj_ofNat]
  have h1le : 1 ≤ M / N := hK
  have hc₁ : ((M / N - 1 : ℕ) : ℂ) + (i₁.1 : ℂ) = (m₁.1 : ℂ) + (j₁.1 : ℂ) := by
    have hnat : (M / N - 1) + i₁.1 = m₁.1 + j₁.1 := by omega
    exact_mod_cast hnat
  have hc₂ : ((M / N - 1 : ℕ) : ℂ) + (i₂.1 : ℂ) = (m₂.1 : ℂ) + (j₂.1 : ℂ) := by
    have hnat : (M / N - 1) + i₂.1 = m₂.1 + j₂.1 := by omega
    exact_mod_cast hnat
  have hm₁ : ((M / N : ℕ) : ℂ) - 1 - (j₁.1 : ℂ) + (i₁.1 : ℂ) = (m₁.1 : ℂ) := by
    rw [Nat.cast_sub h1le, Nat.cast_one] at hc₁
    linear_combination hc₁
  have hm₂ : ((M / N : ℕ) : ℂ) - 1 - (j₂.1 : ℂ) + (i₂.1 : ℂ) = (m₂.1 : ℂ) := by
    rw [Nat.cast_sub h1le, Nat.cast_one] at hc₂
    linear_combination hc₂
  push_cast
  linear_combination
    (Complex.I * 2 * ↑Real.pi * ↑(predeterminedSpatialFreq Q q)) * (hm₁ - hm₂)

/-- Uniform spatial-frequency DFT orthogonality: for $0 < Q$ and any integer $k$ with
$|k| < Q$, $\sum_{q=0}^{Q-1} \exp(j 2\pi (-0.5 + q/Q) k)$ equals $Q$ if $k = 0$ and $0$
otherwise. -/
theorem sum_exp_predeterminedSpatialFreq {Q : ℕ} (hQ : 0 < Q) (k : ℤ) (hk : k.natAbs < Q) :
    (∑ q : Fin Q,
        Complex.exp (Complex.I * 2 * ↑Real.pi * ↑(predeterminedSpatialFreq Q q) * (k : ℂ))) =
      if k = 0 then (Q : ℂ) else 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [Finset.sum_const]
  · simp only [hk0, ↓reduceIte]
    let c : ℂ := Complex.exp (-Complex.I * ↑Real.pi * (k : ℂ))
    let ζ : ℂ := Complex.exp (Complex.I * 2 * ↑Real.pi * (k : ℂ) / (Q : ℂ))
    have hterm : ∀ q : Fin Q,
        Complex.exp (Complex.I * 2 * ↑Real.pi * ↑(predeterminedSpatialFreq Q q) * (k : ℂ)) =
          c * ζ ^ q.1 := by
      intro q
      dsimp only [c, ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      unfold predeterminedSpatialFreq
      push_cast
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    suffices hgeom : ∑ q ∈ Finset.range Q, ζ ^ q = 0 by
      rw [hgeom, mul_zero]
    have hζQ : ζ ^ Q = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hQne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ)
      have hexp : (Q : ℂ) * (Complex.I * 2 * ↑Real.pi * (k : ℂ) / (Q : ℂ)) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        field_simp [hQne]
      rw [hexp]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hζne : ζ ≠ 1 := by
      intro hζ1
      dsimp only [ζ] at hζ1
      rw [Complex.exp_eq_one_iff] at hζ1
      rcases hζ1 with ⟨n, hn⟩
      have hQne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hQ)
      have h2pi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hkn : (k : ℂ) = (n * (Q : ℤ) : ℤ) := by
        have h1 : Complex.I * 2 * ↑Real.pi * (k : ℂ) =
            (n : ℂ) * (2 * ↑Real.pi * Complex.I) * (Q : ℂ) := by
          rw [← hn]
          field_simp [hQne]
        have h2 : ((k : ℂ) - (n : ℂ) * (Q : ℂ)) * (2 * ↑Real.pi * Complex.I) = 0 := by
          linear_combination h1
        have h3 : (k : ℂ) = (n : ℂ) * (Q : ℂ) :=
          sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right h2pi)
        push_cast
        exact h3
      have hkz : k = n * (Q : ℤ) := Int.cast_inj.mp hkn
      have hdvd : Q ∣ k.natAbs := by
        rw [hkz, Int.natAbs_mul, Int.natAbs_natCast]
        exact dvd_mul_left Q n.natAbs
      have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
      have hle : Q ≤ k.natAbs := Nat.le_of_dvd hpos hdvd
      omega
    have hmul := geom_sum_mul ζ Q
    rw [hζQ, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζne)

/-- Diagonal entry weight $Q (U^+(m_1) - U^-(m_1) + 1)^2$ of the Gram matrix
$\mathbf{B}_{n_1, n_2}^{\mathrm{H}} \mathbf{B}_{n_1, n_2}$ at index $m_1$. -/
def gramDiagWeight (M N Q : ℕ) (m₁ : Fin (2 * (M / N) - 1)) : ℕ :=
  Q * (upperWindowBound M N m₁ + 1 - lowerWindowBound M N m₁) ^ 2

theorem gramDiagWeight_def (M N Q : ℕ) (m₁ : Fin (2 * (M / N) - 1)) :
    gramDiagWeight M N Q m₁ =
      Q * (upperWindowBound M N m₁ + 1 - lowerWindowBound M N m₁) ^ 2 := by
  unfold gramDiagWeight; rfl

/-- Explicit piecewise formula for the diagonal entries of
$\mathbf{B}_{n_1, n_2}^{\mathrm{H}} \mathbf{B}_{n_1, n_2}$:
$Q(m_1 + 1)^2$ for $m_1 \le M/N - 1$, and $Q(2(M/N - 1) - m_1 + 1)^2$ for $m_1 > M/N - 1$. -/
theorem gramDiagWeight_eq_piecewise {M N : ℕ} (hK : 0 < M / N) (Q : ℕ)
    (m₁ : Fin (2 * (M / N) - 1)) :
    gramDiagWeight M N Q m₁ =
      if m₁.1 ≤ M / N - 1 then
        Q * (m₁.1 + 1) ^ 2
      else
        Q * (2 * (M / N - 1) - m₁.1 + 1) ^ 2 := by
  simp only [gramDiagWeight_def, lowerWindowBound_def, upperWindowBound_def]
  split_ifs with h
  · congr 2; omega
  · congr 2; omega

/-- Every diagonal entry of $\mathbf{B}_{n_1, n_2}^{\mathrm{H}} \mathbf{B}_{n_1, n_2}$ is strictly
positive whenever $0 < M/N$ and $0 < Q$. -/
theorem gramDiagWeight_pos {M N Q : ℕ} (hK : 0 < M / N) (hQ : 0 < Q)
    (m₁ : Fin (2 * (M / N) - 1)) :
    0 < gramDiagWeight M N Q m₁ := by
  rw [gramDiagWeight_eq_piecewise hK]
  split_ifs <;> positivity

/-- Entrywise closed-form evaluation of $\mathbf{B}_{n_1, n_2}^{\mathrm{H}} \mathbf{B}_{n_1, n_2}$
under the uniform spatial-frequency DOA grid $\theta^{(q)} = \arcsin(-1 + 2q/Q)$ for
$Q \ge 2M/N - 1$. -/
theorem gramMatrix_apply {Q M N : ℕ} (hK : 0 < M / N) (hQ : 2 * (M / N) - 1 ≤ Q)
    (n₁ n₂ : Fin N) (m₁ m₂ : Fin (2 * (M / N) - 1)) :
    ((compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q))ᴴ *
        compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q)) m₁ m₂ =
      if m₁ = m₂ then (gramDiagWeight M N Q m₁ : ℂ) else 0 := by
  have hQpos : 0 < Q := by omega
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, compressedSensingMatrix_apply,
    compressedSteering_apply_eq_sum hK, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin Q)))]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin Q)))]
  have hinner :
      ∀ i₁ : {x // x ∈ Finset.Icc (lowerWindowBound M N m₁) (upperWindowBound M N m₁)},
      ∀ i₂ : {x // x ∈ Finset.Icc (lowerWindowBound M N m₂) (upperWindowBound M N m₂)},
        (∑ q : Fin Q,
            star (subarraySteering M N n₂ (predeterminedDOA Q q)
              (convIdx hK m₁ i₁.1 (Finset.mem_Icc.mp i₁.2))) *
            star (star (subarraySteering M N n₁ (predeterminedDOA Q q)
              (elemIdx m₁ i₁.1 (Finset.mem_Icc.mp i₁.2)))) *
            (subarraySteering M N n₂ (predeterminedDOA Q q)
              (convIdx hK m₂ i₂.1 (Finset.mem_Icc.mp i₂.2)) *
            star (subarraySteering M N n₁ (predeterminedDOA Q q)
              (elemIdx m₂ i₂.1 (Finset.mem_Icc.mp i₂.2))))) =
          if m₁ = m₂ then (Q : ℂ) else 0 := by
    intro i₁ i₂
    have hi₁ := Finset.mem_Icc.mp i₁.2
    have hi₂ := Finset.mem_Icc.mp i₂.2
    have hphase : ∀ q : Fin Q,
        star (subarraySteering M N n₂ (predeterminedDOA Q q) (convIdx hK m₁ i₁.1 hi₁)) *
          star (star (subarraySteering M N n₁ (predeterminedDOA Q q) (elemIdx m₁ i₁.1 hi₁))) *
          (subarraySteering M N n₂ (predeterminedDOA Q q) (convIdx hK m₂ i₂.1 hi₂) *
          star (subarraySteering M N n₁ (predeterminedDOA Q q) (elemIdx m₂ i₂.1 hi₂))) =
        Complex.exp (Complex.I * 2 * ↑Real.pi * ↑(predeterminedSpatialFreq Q q) *
          ((m₁.1 : ℂ) - (m₂.1 : ℂ))) := by
      intro q
      rw [star_star]
      exact steering_quartet_phase hQpos hK n₁ n₂ q m₁ m₂
        (j₁ := convIdx hK m₁ i₁.1 hi₁) (i₁ := elemIdx m₁ i₁.1 hi₁)
        (j₂ := convIdx hK m₂ i₂.1 hi₂) (i₂ := elemIdx m₂ i₂.1 hi₂)
        (by simp only [convIdx_val, elemIdx_val, lowerWindowBound_def, upperWindowBound_def]
              at hi₁ ⊢; omega)
        (by simp only [convIdx_val, elemIdx_val, lowerWindowBound_def, upperWindowBound_def]
              at hi₂ ⊢; omega)
    simp_rw [hphase]
    have hdiffLt : ((m₁.1 : ℤ) - (m₂.1 : ℤ)).natAbs < Q := by omega
    have hsumExp := sum_exp_predeterminedSpatialFreq hQpos ((m₁.1 : ℤ) - (m₂.1 : ℤ)) hdiffLt
    simp only [Int.cast_sub, Int.cast_natCast] at hsumExp
    rw [hsumExp]
    have heqiff : ((m₁.1 : ℤ) - (m₂.1 : ℤ) = 0) ↔ m₁ = m₂ := by
      constructor
      · intro hz; ext; omega
      · rintro rfl; ring
    by_cases hm : m₁ = m₂
    · simp only [hm, sub_self, ↓reduceIte]
    · have hne : ¬ ((m₁.1 : ℤ) - (m₂.1 : ℤ) = 0) := fun hz ↦ hm (heqiff.mp hz)
      simp only [hne, hm, ↓reduceIte]
  simp_rw [hinner]
  by_cases hm : m₁ = m₂
  · subst hm
    simp only [↓reduceIte, Finset.sum_const, Finset.card_attach, Nat.card_Icc, nsmul_eq_mul,
      gramDiagWeight_def]
    push_cast
    ring
  · simp only [hm, ↓reduceIte, Finset.sum_const_zero]

/-- Main orthogonality theorem: under the uniform spatial-frequency DOA grid
$\theta^{(q)} = \arcsin(-1 + 2q/Q)$ with $Q \ge 2M/N - 1$, the Gram matrix
$\mathbf{B}_{n_1, n_2}^{\mathrm{H}} \mathbf{B}_{n_1, n_2}$ is strictly diagonal. -/
theorem gramMatrix_isDiag {Q M N : ℕ} (hK : 0 < M / N) (hQ : 2 * (M / N) - 1 ≤ Q)
    (n₁ n₂ : Fin N) :
    ((compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q))ᴴ *
      compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q)).IsDiag := by
  intro m₁ m₂ hne
  rw [gramMatrix_apply hK hQ]
  simp only [hne, ↓reduceIte]

/-- Diagonal-matrix form of the Gram matrix $\mathbf{B}_{n_1, n_2}^{\mathrm{H}}
\mathbf{B}_{n_1, n_2} = \mathrm{diag}(w)$ under the uniform spatial-frequency DOA grid
$\theta^{(q)} = \arcsin(-1 + 2q/Q)$ with $Q \ge 2M/N - 1$. -/
theorem gramMatrix_eq_diagonal {Q M N : ℕ} (hK : 0 < M / N) (hQ : 2 * (M / N) - 1 ≤ Q)
    (n₁ n₂ : Fin N) :
    (compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q))ᴴ *
        compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q) =
      Matrix.diagonal fun m₁ ↦ (gramDiagWeight M N Q m₁ : ℂ) := by
  ext m₁ m₂
  rw [gramMatrix_apply hK hQ, Matrix.diagonal_apply]

/-- Invertibility of the Gram matrix $\mathbf{B}_{n_1, n_2}^{\mathrm{H}} \mathbf{B}_{n_1, n_2}$
for $Q \ge 2M/N - 1$ predetermined DOAs $\theta^{(q)} = \arcsin(-1 + 2q/Q)$. -/
theorem gramMatrix_isUnit {Q M N : ℕ} (hK : 0 < M / N) (hQ : 2 * (M / N) - 1 ≤ Q)
    (n₁ n₂ : Fin N) :
    IsUnit ((compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q))ᴴ *
      compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q)) := by
  have hQpos : 0 < Q := by omega
  rw [gramMatrix_eq_diagonal hK hQ, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
    isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun m₁ _ ↦
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (gramDiagWeight_pos hK hQpos m₁))

/-- Closed-form diagonal inversion estimator
$\widehat{\boldsymbol{\gamma}}_{n_1, n_2} = \mathrm{diag}(w)^{-1}
\mathbf{B}_{n_1, n_2}^{\mathrm{H}} \mathbf{p}_{n_1, n_2}$, avoiding matrix inversion completely. -/
noncomputable def closedFormLagRecovery {Q : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (p : Fin Q → ℂ) :
    Fin (2 * (M / N) - 1) → ℂ :=
  fun m₁ ↦
    ((gramDiagWeight M N Q m₁ : ℂ)⁻¹) *
      (((compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q))ᴴ *ᵥ p) m₁)

theorem closedFormLagRecovery_def {Q : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (p : Fin Q → ℂ) :
    closedFormLagRecovery M N n₁ n₂ p =
      fun m₁ ↦
        ((gramDiagWeight M N Q m₁ : ℂ)⁻¹) *
          (((compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q))ᴴ *ᵥ p) m₁) := by
  unfold closedFormLagRecovery; rfl

@[simp]
theorem closedFormLagRecovery_apply {Q : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (p : Fin Q → ℂ)
    (m₁ : Fin (2 * (M / N) - 1)) :
    closedFormLagRecovery M N n₁ n₂ p m₁ =
      ((gramDiagWeight M N Q m₁ : ℂ)⁻¹) *
        (((compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q))ᴴ *ᵥ p) m₁) := by
  unfold closedFormLagRecovery; rfl

/-- Exact equivalence between the least-squares matrix-inverse estimator
$(\mathbf{B}_{n_1, n_2}^{\mathrm{H}} \mathbf{B}_{n_1, n_2})^{-1}
\mathbf{B}_{n_1, n_2}^{\mathrm{H}} \mathbf{p}_{n_1, n_2}$ and the inversion-free closed-form
diagonal estimator `closedFormLagRecovery` for $Q \ge 2M/N - 1$. -/
theorem leastSquares_eq_closedFormLagRecovery {Q M N : ℕ} (hK : 0 < M / N)
    (hQ : 2 * (M / N) - 1 ≤ Q) (n₁ n₂ : Fin N) (p : Fin Q → ℂ) :
    ((compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q))ᴴ *
        compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q))⁻¹ *ᵥ
      ((compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q))ᴴ *ᵥ p) =
      closedFormLagRecovery M N n₁ n₂ p := by
  have hQpos : 0 < Q := by omega
  have hinv :
      ((compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q))ᴴ *
        compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q))⁻¹ =
        Matrix.diagonal fun m₁ ↦ ((gramDiagWeight M N Q m₁ : ℂ)⁻¹) := by
    rw [gramMatrix_eq_diagonal hK hQ]
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    ext m₁ m₂
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (gramDiagWeight_pos hK hQpos m₁)))
    · rfl
  rw [hinv]
  ext m₁
  simp [closedFormLagRecovery_apply, Matrix.mulVec_diagonal]

/-- Exact lag-vector recovery: when $\mathbf{p}_{n_1, n_2} =
\mathbf{B}_{n_1, n_2} \boldsymbol{\gamma}_{n_1, n_2}$ and $Q \ge 2M/N - 1$,
`closedFormLagRecovery` recovers $\boldsymbol{\gamma}_{n_1, n_2}$ identically. -/
theorem closedFormLagRecovery_eq {Q M N : ℕ} (hK : 0 < M / N) (hQ : 2 * (M / N) - 1 ≤ Q)
    (n₁ n₂ : Fin N) (γ : Fin (2 * (M / N) - 1) → ℂ) :
    closedFormLagRecovery M N n₁ n₂
        (compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q) *ᵥ γ) = γ := by
  have hQpos : 0 < Q := by omega
  ext m₁
  rw [closedFormLagRecovery_apply, Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, gramMatrix_apply hK hQ, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hwpos : 0 < gramDiagWeight M N Q m₁ := gramDiagWeight_pos hK hQpos m₁
  have hwne : (gramDiagWeight M N Q m₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hwpos)
  rw [← mul_assoc, inv_mul_cancel₀ hwne, one_mul]

/-- Reconstructed $(n_1, n_2)$-th sub-SCM $\widehat{\mathbf{R}}_{n_1, n_2}$ obtained from the
closed-form lag estimator `closedFormLagRecovery`. -/
noncomputable def reconstructSubSCM {Q : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (p : Fin Q → ℂ) :
    Matrix (Fin (M / N)) (Fin (M / N)) ℂ :=
  toeplitzFromLagVec M N (closedFormLagRecovery M N n₁ n₂ p)

theorem reconstructSubSCM_def {Q : ℕ} (M N : ℕ) (n₁ n₂ : Fin N) (p : Fin Q → ℂ) :
    reconstructSubSCM M N n₁ n₂ p =
      toeplitzFromLagVec M N (closedFormLagRecovery M N n₁ n₂ p) := by
  unfold reconstructSubSCM; rfl

theorem reconstructSubSCM_apply {Q M N : ℕ} (hK : 0 < M / N) (n₁ n₂ : Fin N) (p : Fin Q → ℂ)
    (m₁ m₂ : Fin (M / N)) :
    reconstructSubSCM M N n₁ n₂ p m₁ m₂ =
      closedFormLagRecovery M N n₁ n₂ p ⟨(M / N - 1 - m₂.1) + m₁.1, by omega⟩ := by
  rw [reconstructSubSCM_def, toeplitzFromLagVec_apply hK]

/-- Exact sub-SCM reconstruction theorem: for any Toeplitz sub-SCM $\mathbf{R}_{n_1, n_2}$ and
$Q \ge 2M/N - 1$ predetermined DOAs $\theta^{(q)} = \arcsin(-1 + 2q/Q)$, exact beam-sweeping
correlations $p_q = \mathbf{a}_{n_1}^{\mathrm{H}}(\theta^{(q)}) \mathbf{R}_{n_1, n_2}
\mathbf{a}_{n_2}(\theta^{(q)})$ yield $\widehat{\mathbf{R}}_{n_1, n_2} = \mathbf{R}_{n_1, n_2}$. -/
theorem reconstructSubSCM_eq {Q M N : ℕ} (hK : 0 < M / N) (hQ : 2 * (M / N) - 1 ≤ Q)
    (n₁ n₂ : Fin N) {R : Matrix (Fin (M / N)) (Fin (M / N)) ℂ} (hR : R.IsToeplitz) :
    reconstructSubSCM M N n₁ n₂
        (fun q ↦ ∑ m₁ : Fin (M / N), ∑ m₂ : Fin (M / N),
          star (subarraySteering M N n₁ (predeterminedDOA Q q) m₁) * R m₁ m₂ *
            subarraySteering M N n₂ (predeterminedDOA Q q) m₂) = R := by
  have hvec :
      (fun q ↦ ∑ m₁ : Fin (M / N), ∑ m₂ : Fin (M / N),
          star (subarraySteering M N n₁ (predeterminedDOA Q q) m₁) * R m₁ m₂ *
            subarraySteering M N n₂ (predeterminedDOA Q q) m₂) =
        compressedSensingMatrix M N n₁ n₂ (predeterminedDOA Q) *ᵥ lagVecOfToeplitz M N R := by
    rw [compressedSensingMatrix_mulVec hK, toeplitzFromLagVec_lagVecOfToeplitz hK hR,
      beamSweepingMatrix_mulVec]
  rw [reconstructSubSCM_def, hvec, closedFormLagRecovery_eq hK hQ,
    toeplitzFromLagVec_lagVecOfToeplitz hK hR]

/-- Overall reconstructed spatial covariance matrix $\widehat{\mathbf{R}} \in
\mathbb{C}^{M \times M}$ assembled blockwise from all $(n_1, n_2)$ reconstructed sub-SCMs. -/
noncomputable def reconstructOverallSCM {Q : ℕ} (M N : ℕ) (hdiv : N ∣ M) (hK : 0 < M / N)
    (p : Fin N → Fin N → Fin Q → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦
    let n₁ : Fin N := ⟨i.1 / (M / N),
      Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hdiv]; exact i.2)⟩
    let n₂ : Fin N := ⟨j.1 / (M / N),
      Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hdiv]; exact j.2)⟩
    reconstructSubSCM M N n₁ n₂ (p n₁ n₂)
      ⟨i.1 % (M / N), Nat.mod_lt _ hK⟩
      ⟨j.1 % (M / N), Nat.mod_lt _ hK⟩

theorem reconstructOverallSCM_def {Q : ℕ} (M N : ℕ) (hdiv : N ∣ M) (hK : 0 < M / N)
    (p : Fin N → Fin N → Fin Q → ℂ) :
    reconstructOverallSCM M N hdiv hK p =
      Matrix.of fun i j ↦
        let n₁ : Fin N := ⟨i.1 / (M / N),
          Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hdiv]; exact i.2)⟩
        let n₂ : Fin N := ⟨j.1 / (M / N),
          Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hdiv]; exact j.2)⟩
        reconstructSubSCM M N n₁ n₂ (p n₁ n₂)
          ⟨i.1 % (M / N), Nat.mod_lt _ hK⟩
          ⟨j.1 % (M / N), Nat.mod_lt _ hK⟩ := by
  unfold reconstructOverallSCM; rfl

@[simp]
theorem reconstructOverallSCM_apply {Q : ℕ} (M N : ℕ) (hdiv : N ∣ M) (hK : 0 < M / N)
    (p : Fin N → Fin N → Fin Q → ℂ) (i j : Fin M) :
    reconstructOverallSCM M N hdiv hK p i j =
      reconstructSubSCM M N
        ⟨i.1 / (M / N), Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hdiv]; exact i.2)⟩
        ⟨j.1 / (M / N), Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hdiv]; exact j.2)⟩
        (p ⟨i.1 / (M / N), Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hdiv]; exact i.2)⟩
          ⟨j.1 / (M / N), Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hdiv]; exact j.2)⟩)
        ⟨i.1 % (M / N), Nat.mod_lt _ hK⟩
        ⟨j.1 % (M / N), Nat.mod_lt _ hK⟩ := by
  unfold reconstructOverallSCM; rfl

/-- Block compatibility of `reconstructOverallSCM`: its $(n_1, n_2)$-th block is precisely
`reconstructSubSCM M N n₁ n₂ (p n₁ n₂)`. -/
theorem reconstructOverallSCM_block {Q M N : ℕ} (hdiv : N ∣ M) (hK : 0 < M / N)
    (p : Fin N → Fin N → Fin Q → ℂ) (n₁ n₂ : Fin N) (m₁ m₂ : Fin (M / N)) :
    reconstructOverallSCM M N hdiv hK p (blockIdx hdiv n₁ m₁) (blockIdx hdiv n₂ m₂) =
      reconstructSubSCM M N n₁ n₂ (p n₁ n₂) m₁ m₂ := by
  rw [reconstructOverallSCM_apply]
  have hdiv₁ : (blockIdx hdiv n₁ m₁).1 / (M / N) = n₁.1 := by
    rw [blockIdx_val, Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt m₁.2, add_zero]
  have hdiv₂ : (blockIdx hdiv n₂ m₂).1 / (M / N) = n₂.1 := by
    rw [blockIdx_val, Nat.mul_comm, Nat.mul_add_div hK, Nat.div_eq_of_lt m₂.2, add_zero]
  have hmod₁ : (blockIdx hdiv n₁ m₁).1 % (M / N) = m₁.1 := by
    rw [blockIdx_val, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt m₁.2]
  have hmod₂ : (blockIdx hdiv n₂ m₂).1 % (M / N) = m₂.1 := by
    rw [blockIdx_val, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt m₂.2]
  have hn₁ :
      (⟨(blockIdx hdiv n₁ m₁).1 / (M / N),
        Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hdiv]; exact (blockIdx hdiv n₁ m₁).2)⟩ :
          Fin N) = n₁ := Fin.ext hdiv₁
  have hn₂ :
      (⟨(blockIdx hdiv n₂ m₂).1 / (M / N),
        Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hdiv]; exact (blockIdx hdiv n₂ m₂).2)⟩ :
          Fin N) = n₂ := Fin.ext hdiv₂
  have hm₁ : (⟨(blockIdx hdiv n₁ m₁).1 % (M / N), Nat.mod_lt _ hK⟩ : Fin (M / N)) = m₁ :=
    Fin.ext hmod₁
  have hm₂ : (⟨(blockIdx hdiv n₂ m₂).1 % (M / N), Nat.mod_lt _ hK⟩ : Fin (M / N)) = m₂ :=
    Fin.ext hmod₂
  simp only [hn₁, hn₂, hm₁, hm₂]

/-- Main overall SCM reconstruction theorem: for a hybrid massive MIMO ULA with $M$ antennas,
$N$ RF chains ($N \mid M$, $0 < M/N$), and $Q \ge 2M/N - 1$ predetermined DOAs
$\theta^{(q)} = \arcsin(-1 + 2q/Q)$, assembling the closed-form sub-SCM estimates from the
beam-sweeping measurements recovers the exact theoretical SCM $\mathbf{R}$. -/
theorem reconstructOverallSCM_eq {L Q M N : ℕ} (hdiv : N ∣ M) (hK : 0 < M / N)
    (hQ : 2 * (M / N) - 1 ≤ Q) (θ : Fin L → ℝ) (σSq : Fin L → ℝ) (N₀ : ℝ) :
    reconstructOverallSCM M N hdiv hK
        (fun n₁ n₂ q ↦ ∑ m₁ : Fin (M / N), ∑ m₂ : Fin (M / N),
          star (subarraySteering M N n₁ (predeterminedDOA Q q) m₁) *
            subSCM M N θ σSq N₀ n₁ n₂ m₁ m₂ *
            subarraySteering M N n₂ (predeterminedDOA Q q) m₂) =
      overallSCM M θ σSq N₀ := by
  ext i j
  rw [reconstructOverallSCM_apply]
  let n₁ : Fin N := ⟨i.1 / (M / N),
    Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hdiv]; exact i.2)⟩
  let n₂ : Fin N := ⟨j.1 / (M / N),
    Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel hdiv]; exact j.2)⟩
  let m₁ : Fin (M / N) := ⟨i.1 % (M / N), Nat.mod_lt _ hK⟩
  let m₂ : Fin (M / N) := ⟨j.1 % (M / N), Nat.mod_lt _ hK⟩
  rw [reconstructSubSCM_eq hK hQ n₁ n₂ (isToeplitz_subSCM M N θ σSq N₀ n₁ n₂)]
  rw [← overallSCM_block hdiv θ σSq N₀ n₁ n₂ m₁ m₂]
  congr 1
  · ext
    rw [blockIdx_val]
    dsimp only [n₁, m₁]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod i.1 (M / N)
  · ext
    rw [blockIdx_val]
    dsimp only [n₂, m₂]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod j.1 (M / N)

/-- Concrete non-vacuity witness on a non-degenerate hybrid massive MIMO array ($M = 4$ antennas,
$N = 2$ RF chains, $Q = 3 = 2(M/N) - 1$ predetermined DOAs, $L = 2$ far-field sources):
all standing hypotheses hold jointly, $\mathbf{B}_{n_1, n_2}^{\mathrm{H}}
\mathbf{B}_{n_1, n_2}$ is diagonal and invertible, the overall SCM is nontrivial
($\mathbf{R} \neq 0$), and `reconstructOverallSCM` recovers the $4 \times 4$
spatial covariance matrix identically. -/
theorem nonvacuity_hybridMIMO_exact_recovery :
    let M := 4
    let N := 2
    let Q := 3
    let θ : Fin 2 → ℝ := ![-(Real.pi / 6), Real.pi / 4]
    let σSq : Fin 2 → ℝ := ![2, 3]
    let N₀ : ℝ := 1 / 2
    ∃ (hN : 0 < N) (hdiv : N ∣ M) (hK : 0 < M / N),
      2 * (M / N) - 1 ≤ Q ∧
      ((compressedSensingMatrix M N ⟨0, hN⟩ ⟨1, by decide⟩ (predeterminedDOA Q))ᴴ *
        compressedSensingMatrix M N ⟨0, hN⟩ ⟨1, by decide⟩ (predeterminedDOA Q)).IsDiag ∧
      IsUnit ((compressedSensingMatrix M N ⟨0, hN⟩ ⟨1, by decide⟩ (predeterminedDOA Q))ᴴ *
        compressedSensingMatrix M N ⟨0, hN⟩ ⟨1, by decide⟩ (predeterminedDOA Q)) ∧
      overallSCM M θ σSq N₀ ≠ 0 ∧
      reconstructOverallSCM M N hdiv hK
        (fun n₁ n₂ q ↦ ∑ m₁ : Fin (M / N), ∑ m₂ : Fin (M / N),
          star (subarraySteering M N n₁ (predeterminedDOA Q q) m₁) *
            subSCM M N θ σSq N₀ n₁ n₂ m₁ m₂ *
            subarraySteering M N n₂ (predeterminedDOA Q q) m₂) =
      overallSCM M θ σSq N₀ := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · exact gramMatrix_isDiag (by decide) (by decide) _ _
  · exact gramMatrix_isUnit (by decide) (by decide) _ _
  · intro hzero
    have h00 := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ ↦ A 0 0) hzero
    simp only [overallSCM_apply, arraySteering_apply, Fin.val_zero, Nat.cast_zero, mul_zero,
      Complex.exp_zero, star_one, mul_one, Matrix.zero_apply, ↓reduceIte, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
    norm_num at h00
  · exact reconstructOverallSCM_eq (by decide) (by decide) (by decide) _ _ _

end Papers.arxiv_2106_10709

end

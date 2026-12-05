module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuvojit Mondal, Xianbing Cao, Nandadulal
Bairagi, "Study of a Discretized Fractional-order eco-epidemiological model with prey infection",
Fractional Differential Calculus (2020), arXiv:2104.06610v1, https://arxiv.org/abs/2104.06610v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2104_06610.Spectral

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Equilibrium Stability and Instability Analysis of the Discretized Fractional PPP System

This module formalizes Subsection 2.2 (`Main result`) of Mondal, Cao, and Bairagi
(`arXiv:2104.06610v1`) on top of `Papers.arxiv_2104_06610.Defs` and
`Papers.arxiv_2104_06610.Spectral`:

1. **Unconditional instability of $E_0 = (0, 0, 0)$**: characteristic polynomial factorization
   `Papers.arxiv_2104_06610.charpoly_ecoJacobian_trivialEquilibrium` and spectral plus nonlinear
   Lyapunov instability `Papers.arxiv_2104_06610.trivialEquilibrium_unstable` (including relative
   to `ecoPositiveOctant`).
2. **Stability ($R_0 < 1$) and instability ($R_0 > 1$) of $E_1 = (K, 0, 0)$**: characteristic
   polynomial factorization `Papers.arxiv_2104_06610.charpoly_ecoJacobian_axialEquilibrium`, exact
   sink equivalence `Papers.arxiv_2104_06610.isEcoSink_axialEquilibrium_iff`, nonlinear local
   asymptotic stability `Papers.arxiv_2104_06610.axialEquilibrium_locallyAsymptoticallyStable`, and
   unconditional instability when $R_0 > 1$
   (`Papers.arxiv_2104_06610.axialEquilibrium_unstable_of_one_lt_R0`).
3. **Planar equilibrium $E_2 = (X_1, Y_1, 0)$ (repaired stability criterion and $d < d_1$
   instability)**: exact $(2, 2)$ Jacobian entry
   `Papers.arxiv_2104_06610.ecoJacobian_planarEquilibrium_one_one`, characteristic polynomial
   `Papers.arxiv_2104_06610.charpoly_ecoJacobian_planarEquilibrium`, sharp bidirectional sink
   criterion `Papers.arxiv_2104_06610.isEcoSink_planarEquilibrium_iff`, repaired nonlinear local
   asymptotic stability
   `Papers.arxiv_2104_06610.planarEquilibrium_locallyAsymptoticallyStable_repaired`, spectral
   instability for every $s \ge s_5$
   (`Papers.arxiv_2104_06610.planarEquilibrium_not_isEcoSink_of_stepBoundS5_le`), predator invasion
   threshold equivalence `Papers.arxiv_2104_06610.d_lt_dThreshold_iff_thetaThreshold_lt`, and
   unconditional instability when $d < d_1$
   (`Papers.arxiv_2104_06610.planarEquilibrium_unstable_of_d_lt_d1`).
4. **Coexistence equilibrium $E^* = (X^*, Y^*, Z^*)$**: cubic characteristic polynomial
   `Papers.arxiv_2104_06610.charpoly_ecoJacobian_interiorEquilibrium` and closed-form coefficients
   $A_1, A_2, A_3$, positivity of $p(1)$ (`Papers.arxiv_2104_06610.interiorCharpoly_eval_one_pos`)
   and $(-1)^3 p(-1)$ for $0 < s < s_8$
   (`Papers.arxiv_2104_06610.interiorCharpoly_eval_neg_one_pos`), nonlinear local asymptotic
   stability `Papers.arxiv_2104_06610.interiorEquilibrium_locallyAsymptoticallyStable`, and
   small-step existence of $s_9 > 0$ under continuous-time Routh–Hurwitz stability
   (`Papers.arxiv_2104_06610.exists_stepBoundS9_of_routhHurwitz`).

## Main declarations

- `Papers.arxiv_2104_06610.charpoly_ecoJacobian_trivialEquilibrium`,
  `Papers.arxiv_2104_06610.trivialEquilibrium_unstable`.
- `Papers.arxiv_2104_06610.charpoly_ecoJacobian_axialEquilibrium`,
  `Papers.arxiv_2104_06610.isEcoSink_axialEquilibrium_iff`,
  `Papers.arxiv_2104_06610.axialEquilibrium_locallyAsymptoticallyStable`,
  `Papers.arxiv_2104_06610.axialEquilibrium_unstable_of_one_lt_R0`.
- `Papers.arxiv_2104_06610.ecoJacobian_planarEquilibrium_one_one`,
  `Papers.arxiv_2104_06610.charpoly_ecoJacobian_planarEquilibrium`,
  `Papers.arxiv_2104_06610.isEcoSink_planarEquilibrium_iff`,
  `Papers.arxiv_2104_06610.planarEquilibrium_locallyAsymptoticallyStable_repaired`,
  `Papers.arxiv_2104_06610.planarEquilibrium_not_isEcoSink_of_stepBoundS5_le`,
  `Papers.arxiv_2104_06610.d_lt_dThreshold_iff_thetaThreshold_lt`,
  `Papers.arxiv_2104_06610.planarEquilibrium_unstable_of_d_lt_d1`.
- `Papers.arxiv_2104_06610.interiorCharpolyA1`, `Papers.arxiv_2104_06610.interiorCharpolyA2`,
  `Papers.arxiv_2104_06610.interiorCharpolyA3`, `Papers.arxiv_2104_06610.interiorJuryMargin`,
  `Papers.arxiv_2104_06610.charpoly_ecoJacobian_interiorEquilibrium`,
  `Papers.arxiv_2104_06610.interiorCharpolyA1_eq`,
  `Papers.arxiv_2104_06610.interiorCharpolyA2_eq`,
  `Papers.arxiv_2104_06610.interiorCharpolyA3_eq`,
  `Papers.arxiv_2104_06610.interiorCharpoly_eval_one_eq`,
  `Papers.arxiv_2104_06610.interiorCharpoly_eval_one_pos`,
  `Papers.arxiv_2104_06610.interiorCharpoly_eval_neg_one_eq`,
  `Papers.arxiv_2104_06610.interiorCharpoly_eval_neg_one_pos`,
  `Papers.arxiv_2104_06610.interiorEquilibrium_locallyAsymptoticallyStable_of_jury`,
  `Papers.arxiv_2104_06610.interiorEquilibrium_locallyAsymptoticallyStable`,
  `Papers.arxiv_2104_06610.interiorContinuousC1`,
  `Papers.arxiv_2104_06610.interiorContinuousC2`,
  `Papers.arxiv_2104_06610.interiorContinuousC3`,
  `Papers.arxiv_2104_06610.exists_stepBoundS9_of_routhHurwitz`.

## Source correspondence

Corresponds to `Paper_5_Arxiv_21.tex` (`arXiv:2104.06610v1`),
Subsection 2.2 (`Main result`, lines 192–281):
- Theorem 1(a) (lines 195, 207–211):
  `Papers.arxiv_2104_06610.charpoly_ecoJacobian_trivialEquilibrium`,
  `Papers.arxiv_2104_06610.trivialEquilibrium_unstable`.
- Theorem 1(b) (lines 198, 214–224):
  `Papers.arxiv_2104_06610.charpoly_ecoJacobian_axialEquilibrium`,
  `Papers.arxiv_2104_06610.isEcoSink_axialEquilibrium_iff`,
  `Papers.arxiv_2104_06610.axialEquilibrium_locallyAsymptoticallyStable`,
  `Papers.arxiv_2104_06610.axialEquilibrium_unstable_of_one_lt_R0`.
- Theorem 1(c) and `\label{chareqn}` (lines 201, 227–242):
  `Papers.arxiv_2104_06610.ecoJacobian_planarEquilibrium_one_one`,
  `Papers.arxiv_2104_06610.charpoly_ecoJacobian_planarEquilibrium`,
  `Papers.arxiv_2104_06610.isEcoSink_planarEquilibrium_iff`,
  `Papers.arxiv_2104_06610.planarEquilibrium_locallyAsymptoticallyStable_repaired`,
  `Papers.arxiv_2104_06610.planarEquilibrium_not_isEcoSink_of_stepBoundS5_le`,
  `Papers.arxiv_2104_06610.planarEquilibrium_unstable_of_d_lt_d1`.
- Theorem 1(d), `\label{chareqn_2}`, and `\label{Jury}` (lines 203, 244–281):
  `Papers.arxiv_2104_06610.charpoly_ecoJacobian_interiorEquilibrium`,
  `Papers.arxiv_2104_06610.interiorCharpolyA1_eq`,
  `Papers.arxiv_2104_06610.interiorCharpolyA2_eq`,
  `Papers.arxiv_2104_06610.interiorCharpolyA3_eq`,
  `Papers.arxiv_2104_06610.interiorCharpoly_eval_one_eq`,
  `Papers.arxiv_2104_06610.interiorCharpoly_eval_one_pos`,
  `Papers.arxiv_2104_06610.interiorCharpoly_eval_neg_one_eq`,
  `Papers.arxiv_2104_06610.interiorCharpoly_eval_neg_one_pos`,
  `Papers.arxiv_2104_06610.interiorEquilibrium_locallyAsymptoticallyStable`,
  `Papers.arxiv_2104_06610.exists_stepBoundS9_of_routhHurwitz`.

## Formalization Notes

1. **Planar equilibrium $E_2$ step-size bound (line 201 and proof lines 230–240)**:
   evaluating Eq. (5) (`\label{eq:myeqn}`, line 176) at $E_2 = (X_1, Y_1, 0)$ yields
   $J(E_2)_{2,2} = 1$, whereas line 230 omits `1 +` and writes `0`. Consequently, the planar
   $2 \times 2$ block has determinant $1 - h\frac{r\mu}{\lambda K} +
   h^2\frac{r\mu(\lambda K - \mu)}{\lambda K}$, so $\det < 1$ requires the **upper** bound
   $s < s_5 = \sqrt[\alpha]{\frac{\alpha\Gamma(\alpha)}{\lambda K - \mu}}$ rather than the printed
   lower bound $s_5 < s < \min(s_6, s_7)$, together with
   $4 - 2h\frac{r\mu}{\lambda K} + h^2\frac{r\mu(\lambda K - \mu)}{\lambda K} > 0$. Indeed,
   `Papers.arxiv_2104_06610.planarEquilibrium_not_isEcoSink_of_stepBoundS5_le` proves that $E_2$ is
   never a sink when $s \ge s_5$ (see `Papers/arxiv_2104_06610/Examples.lean` and
   `README.md#formalization-notes`).
2. **Sign of $A_3$ in displayed lines 257–258 and 272–275**:
   in $p(\xi) = \det(\xi I - J(E^*)) = \xi^3 + A_1 \xi^2 + A_2 \xi + A_3$ (`\label{chareqn_2}`,
   line 250), $A_3 = -\det(J(E^*))$ (as used in `(i)` lines 263–264, `(ii)` lines 266–269, and all
   numerical $s_9$ bounds in Section 3), whereas lines 257–258 and 272–275 omit the outer minus
   sign of $-\det(J(E^*))$.
-/

@[expose] public section

open Dynamics Filter Matrix Polynomial Set
open scoped Topology Matrix

namespace Papers.arxiv_2104_06610

private lemma hasRootsInUnitDisk_X_sub_C_iff (c : ℝ) :
    (X - C c).HasRootsInUnitDisk ↔ |c| < 1 := by
  rw [Polynomial.hasRootsInUnitDisk_iff]
  constructor
  · intro h
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h (c : ℂ) (by simp)
  · intro h z hz
    have haeval : aeval z (X - C c) = z - (c : ℂ) := by
      simp only [map_sub, aeval_X, aeval_C]; rfl
    rw [haeval, sub_eq_zero] at hz
    rw [hz]
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h

/-! ### 1. Theorem 1(a): Unconditional instability of $E_0 = (0, 0, 0)$ -/

/-- Characteristic polynomial of `ecoJacobian p α s p.trivialEquilibrium`:
$(X - (1 + hr))(X - (1 - h\mu))(X - (1 - hd))$. -/
theorem charpoly_ecoJacobian_trivialEquilibrium (p : EcoEpidemiologicalParams) (α s : ℝ) :
    (ecoJacobian p α s p.trivialEquilibrium).charpoly =
      (X - C (1 + fractionalStepWeight α s * p.r)) *
        (X - C (1 - fractionalStepWeight α s * p.mu)) *
        (X - C (1 - fractionalStepWeight α s * p.d)) := by
  set J := ecoJacobian p α s p.trivialEquilibrium
  have h00 : J 0 0 = 1 + fractionalStepWeight α s * p.r := by simp [J]
  have h01 : J 0 1 = 0 := by simp [J]
  have h02 : J 0 2 = 0 := by simp [J]
  have h10 : J 1 0 = 0 := by simp [J]
  have h11 : J 1 1 = 1 - fractionalStepWeight α s * p.mu := by simp [J]; ring
  have h12 : J 1 2 = 0 := by simp [J]
  have h20 : J 2 0 = 0 := by simp [J]
  have h21 : J 2 1 = 0 := by simp [J]
  have h22 : J 2 2 = 1 - fractionalStepWeight α s * p.d := by simp [J]; ring
  rw [Matrix.charpoly_fin_three, Matrix.trace_fin_three, Matrix.principalMinorSum_two_fin_three,
    Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  simp only [map_add, map_sub, map_mul, map_zero, map_one]
  ring

/-- **Unconditional spectral and nonlinear instability of $E_0 = (0, 0, 0)$**:
for positive parameters, $\alpha > 0$, and $s > 0$, the trivial equilibrium $E_0$ admits the
eigenvalue $\xi_1 = 1 + \frac{s^\alpha}{\alpha\Gamma(\alpha)} r > 1$, so it is neither a spectral
sink, nor Schur stable, nor Lyapunov stable relative to `ecoPositiveOctant`, nor unconditionally
Lyapunov or locally asymptotically stable. -/
theorem trivialEquilibrium_unstable {p : EcoEpidemiologicalParams} (hp : p.IsPositive) {α s : ℝ}
    (hα : 0 < α) (hs : 0 < s) :
    ¬ IsEcoSink p α s p.trivialEquilibrium ∧
      ¬ (ecoJacobian p α s p.trivialEquilibrium).IsSchurStable ∧
      ¬ IsDiscreteLyapunovStableIn (ecoDiscreteMap p α s) ecoPositiveOctant p.trivialEquilibrium ∧
      ¬ IsDiscreteLyapunovStable (ecoDiscreteMap p α s) p.trivialEquilibrium ∧
      ¬ IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap p α s) p.trivialEquilibrium := by
  have hw : 0 < fractionalStepWeight α s := fractionalStepWeight_pos hα hs
  have hr_pos := hp.r_pos
  have hnot_schur : ¬ (ecoJacobian p α s p.trivialEquilibrium).IsSchurStable := by
    rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk,
      charpoly_ecoJacobian_trivialEquilibrium, Polynomial.hasRootsInUnitDisk_iff]
    intro hdisk
    let ξ₁ : ℂ := ((1 + fractionalStepWeight α s * p.r : ℝ) : ℂ)
    have hroot : aeval ξ₁
        ((X - C (1 + fractionalStepWeight α s * p.r)) *
          (X - C (1 - fractionalStepWeight α s * p.mu)) *
          (X - C (1 - fractionalStepWeight α s * p.d))) = 0 := by
      simp [ξ₁]
    have hlt := hdisk ξ₁ hroot
    have hpos_eig : 0 < 1 + fractionalStepWeight α s * p.r := by positivity
    have hgt : 1 < ‖ξ₁‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_eig]
      nlinarith
    linarith
  have hnot_sink : ¬ IsEcoSink p α s p.trivialEquilibrium :=
    fun h ↦ hnot_schur (isEcoSink_iff_isSchurStable.mp h).2
  have hnot_lyap_pos :
      ¬ IsDiscreteLyapunovStableIn (ecoDiscreteMap p α s) ecoPositiveOctant
          p.trivialEquilibrium := by
    rw [isDiscreteLyapunovStableIn_iff_norm]
    intro hstab
    let slope : ℝ := 2 * p.r / p.K + p.lam
    have hslope_pos : 0 < slope := add_pos (div_pos (mul_pos two_pos hp.r_pos) hp.K_pos) hp.lam_pos
    let ε₀ : ℝ := p.r / (2 * slope)
    have hε₀_pos : 0 < ε₀ := div_pos hp.r_pos (mul_pos two_pos hslope_pos)
    obtain ⟨δ, hδ_pos, hδ⟩ := hstab ε₀ hε₀_pos
    let η : ℝ := min δ ε₀ / 2
    have hη_pos : 0 < η := half_pos (lt_min hδ_pos hε₀_pos)
    have hη_lt_δ : η < δ := (half_lt_self (lt_min hδ_pos hε₀_pos)).trans_le (min_le_left δ ε₀)
    let u₀ : Fin 3 → ℝ := fun _ ↦ η
    have hu₀_mem : u₀ ∈ ecoPositiveOctant := fun _ ↦ hη_pos
    have hu₀_norm : ‖u₀ - p.trivialEquilibrium‖ < δ := by
      rw [EcoEpidemiologicalParams.trivialEquilibrium_def, sub_zero]
      have hle : ‖u₀‖ ≤ η := (pi_norm_le_iff_of_nonneg hη_pos.le).mpr fun _ ↦ by
        simp [u₀, abs_of_pos hη_pos]
      exact hle.trans_lt hη_lt_δ
    have horbit_lt : ∀ n : ℕ, ‖(ecoDiscreteMap p α s)^[n] u₀‖ < ε₀ := fun n ↦ by
      simpa only [EcoEpidemiologicalParams.trivialEquilibrium_def, sub_zero] using
        hδ u₀ hu₀_mem hu₀_norm n
    let q : ℝ := 1 + fractionalStepWeight α s * (p.r / 2)
    have hq_gt_one : 1 < q := by dsimp only [q]; nlinarith
    have hq_pos : 0 < q := zero_lt_one.trans hq_gt_one
    have horbit_ge : ∀ n : ℕ, q ^ n * η ≤ ((ecoDiscreteMap p α s)^[n] u₀) 0 := by
      intro n
      induction n with
      | zero => simp [u₀]
      | succ n ih =>
        have hun0_pos : 0 < ((ecoDiscreteMap p α s)^[n] u₀) 0 :=
          (mul_pos (pow_pos hq_pos n) hη_pos).trans_le ih
        have hun_norm : ‖(ecoDiscreteMap p α s)^[n] u₀‖ < ε₀ := horbit_lt n
        have hx_abs : |((ecoDiscreteMap p α s)^[n] u₀) 0| ≤ ‖(ecoDiscreteMap p α s)^[n] u₀‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm ((ecoDiscreteMap p α s)^[n] u₀) 0
        have hy_abs : |((ecoDiscreteMap p α s)^[n] u₀) 1| ≤ ‖(ecoDiscreteMap p α s)^[n] u₀‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm ((ecoDiscreteMap p α s)^[n] u₀) 1
        have hx_le : ((ecoDiscreteMap p α s)^[n] u₀) 0 ≤ ε₀ :=
          (le_abs_self _).trans (hx_abs.trans hun_norm.le)
        have hy_le : ((ecoDiscreteMap p α s)^[n] u₀) 1 ≤ ε₀ :=
          (le_abs_self _).trans (hy_abs.trans hun_norm.le)
        set x_n := ((ecoDiscreteMap p α s)^[n] u₀) 0
        set y_n := ((ecoDiscreteMap p α s)^[n] u₀) 1
        have hrate : p.r / 2 ≤ p.r * (1 - (x_n + y_n) / p.K) - p.lam * y_n := by
          have h1 : (x_n + y_n) / p.K ≤ 2 * ε₀ / p.K := by
            rw [div_le_div_iff_of_pos_right hp.K_pos]; linarith
          have h2 : p.lam * y_n ≤ p.lam * ε₀ :=
            mul_le_mul_of_nonneg_left hy_le hp.lam_pos.le
          have h3 : slope * ε₀ = p.r / 2 := by
            dsimp only [ε₀]; field_simp [hslope_pos.ne']
          have hmul_r : p.r * ((x_n + y_n) / p.K) ≤ 2 * p.r / p.K * ε₀ := by
            calc p.r * ((x_n + y_n) / p.K) ≤ p.r * (2 * ε₀ / p.K) :=
                  mul_le_mul_of_nonneg_left h1 hp.r_pos.le
              _ = 2 * p.r / p.K * ε₀ := by ring
          have hexp : p.r * (1 - (x_n + y_n) / p.K) - p.lam * y_n =
              p.r - p.r * ((x_n + y_n) / p.K) - p.lam * y_n := by ring
          dsimp only [slope] at h3
          linarith
        rw [Function.iterate_succ_apply', pow_succ', ecoDiscreteMap_zero]
        have hfac : p.r * x_n * (1 - (x_n + y_n) / p.K) - p.lam * y_n * x_n =
            x_n * (p.r * (1 - (x_n + y_n) / p.K) - p.lam * y_n) := by ring
        calc q * q ^ n * η = q * (q ^ n * η) := by ring
          _ ≤ q * x_n := mul_le_mul_of_nonneg_left ih hq_pos.le
          _ ≤ x_n + fractionalStepWeight α s *
                (p.r * x_n * (1 - (x_n + y_n) / p.K) - p.lam * y_n * x_n) := by
              rw [hfac]
              dsimp only [q]
              nlinarith [mul_le_mul_of_nonneg_left hrate (mul_pos hw hun0_pos).le]
    obtain ⟨N, hN⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt hq_gt_one).eventually_gt_atTop (ε₀ / η)).exists
    have hgt : ε₀ < ((ecoDiscreteMap p α s)^[N] u₀) 0 :=
      ((div_lt_iff₀ hη_pos).mp hN).trans_le (horbit_ge N)
    have hN_abs : |((ecoDiscreteMap p α s)^[N] u₀) 0| ≤ ‖(ecoDiscreteMap p α s)^[N] u₀‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm ((ecoDiscreteMap p α s)^[N] u₀) 0
    linarith [le_abs_self (((ecoDiscreteMap p α s)^[N] u₀) 0), horbit_lt N]
  have hnot_lyap : ¬ IsDiscreteLyapunovStable (ecoDiscreteMap p α s) p.trivialEquilibrium :=
    fun h ↦ hnot_lyap_pos (h.isDiscreteLyapunovStableIn _)
  have hnot_asymp :
      ¬ IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap p α s) p.trivialEquilibrium :=
    fun h ↦ hnot_lyap h.isDiscreteLyapunovStable
  exact ⟨hnot_sink, hnot_schur, hnot_lyap_pos, hnot_lyap, hnot_asymp⟩

/-! ### 2. Theorem 1(b): Axial equilibrium $E_1 = (K, 0, 0)$ -/

/-- Characteristic polynomial of `ecoJacobian p α s p.axialEquilibrium`:
$(X - (1 - hr))(X - (1 + h(\lambda K - \mu)))(X - (1 - hd))$. -/
theorem charpoly_ecoJacobian_axialEquilibrium {p : EcoEpidemiologicalParams} (hp : p.IsPositive)
    (α s : ℝ) :
    (ecoJacobian p α s p.axialEquilibrium).charpoly =
      (X - C (1 - fractionalStepWeight α s * p.r)) *
        (X - C (1 + fractionalStepWeight α s * (p.lam * p.K - p.mu))) *
        (X - C (1 - fractionalStepWeight α s * p.d)) := by
  set J := ecoJacobian p α s p.axialEquilibrium
  have hK : p.K ≠ 0 := hp.K_pos.ne'
  have h00 : J 0 0 = 1 - fractionalStepWeight α s * p.r := by
    simp only [J, ecoJacobian_zero_zero, EcoEpidemiologicalParams.axialEquilibrium_zero,
      EcoEpidemiologicalParams.axialEquilibrium_one, add_zero, mul_zero, sub_zero]
    field_simp [hK]
    ring
  have h02 : J 0 2 = 0 := by simp [J]
  have h10 : J 1 0 = 0 := by simp [J]
  have h11 : J 1 1 = 1 + fractionalStepWeight α s * (p.lam * p.K - p.mu) := by simp [J]
  have h12 : J 1 2 = 0 := by simp [J]
  have h20 : J 2 0 = 0 := by simp [J]
  have h21 : J 2 1 = 0 := by simp [J]
  have h22 : J 2 2 = 1 - fractionalStepWeight α s * p.d := by simp [J]; ring
  rw [Matrix.charpoly_fin_three, Matrix.trace_fin_three, Matrix.principalMinorSum_two_fin_three,
    Matrix.det_fin_three, h00, h02, h10, h11, h12, h20, h21, h22]
  simp only [map_add, map_sub, map_mul, map_zero, map_one]
  ring

/-- **Exact spectral sink criterion at $E_1 = (K, 0, 0)$**: for positive parameters, $\alpha > 0$,
and $s > 0$, $E_1$ is a sink if and only if $R_0 < 1$ and $s < \min(s_2, \min(s_3, s_4))$. -/
theorem isEcoSink_axialEquilibrium_iff {p : EcoEpidemiologicalParams} (hp : p.IsPositive)
    {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    IsEcoSink p α s p.axialEquilibrium ↔
      p.basicReproductionNumber < 1 ∧
        s < min (p.stepBoundS2 α) (min (p.stepBoundS3 α) (p.stepBoundS4 α)) := by
  have hw : 0 < fractionalStepWeight α s := fractionalStepWeight_pos hα hs
  rw [isEcoSink_iff_charpoly_hasRootsInUnitDisk,
    and_iff_right (axialEquilibrium_mem_and_isFixedPt hp α s).2,
    charpoly_ecoJacobian_axialEquilibrium hp α s, Polynomial.hasRootsInUnitDisk_mul_iff,
    Polynomial.hasRootsInUnitDisk_mul_iff, hasRootsInUnitDisk_X_sub_C_iff,
    hasRootsInUnitDisk_X_sub_C_iff, hasRootsInUnitDisk_X_sub_C_iff,
    basicReproductionNumber_lt_one_iff hp, lt_min_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨hr, hmu⟩, hd⟩
    obtain ⟨hr_l, _⟩ := abs_lt.mp hr
    obtain ⟨hmu_l, hmu_u⟩ := abs_lt.mp hmu
    obtain ⟨hd_l, _⟩ := abs_lt.mp hd
    have hlKm_neg : p.lam * p.K < p.mu := by
      by_contra hge
      push Not at hge
      have hnn : 0 ≤ fractionalStepWeight α s * (p.lam * p.K - p.mu) :=
        mul_nonneg hw.le (sub_nonneg.mpr hge)
      linarith
    have hsub_pos : 0 < p.mu - p.lam * p.K := sub_pos.mpr hlKm_neg
    have hs2 : s < p.stepBoundS2 α := by
      rw [EcoEpidemiologicalParams.stepBoundS2_def]
      have h1 : fractionalStepWeight α s * p.d < 2 := by linarith
      simpa only [mul_assoc] using (fractionalStepWeight_mul_lt_iff hα hs hp.d_pos two_pos).mp h1
    have hs3 : s < p.stepBoundS3 α := by
      rw [EcoEpidemiologicalParams.stepBoundS3_def]
      have h1 : fractionalStepWeight α s * p.r < 2 := by linarith
      simpa only [mul_assoc] using (fractionalStepWeight_mul_lt_iff hα hs hp.r_pos two_pos).mp h1
    have hs4 : s < p.stepBoundS4 α := by
      rw [EcoEpidemiologicalParams.stepBoundS4_def]
      have h1 : fractionalStepWeight α s * (p.mu - p.lam * p.K) < 2 := by linarith
      simpa only [mul_assoc] using (fractionalStepWeight_mul_lt_iff hα hs hsub_pos two_pos).mp h1
    exact ⟨hlKm_neg, hs2, hs3, hs4⟩
  · rintro ⟨hlKm, hs2, hs3, hs4⟩
    have hsub_pos : 0 < p.mu - p.lam * p.K := sub_pos.mpr hlKm
    have hd_lt : fractionalStepWeight α s * p.d < 2 :=
      (fractionalStepWeight_mul_lt_iff hα hs hp.d_pos two_pos).mpr
        (by simpa only [EcoEpidemiologicalParams.stepBoundS2_def, mul_assoc] using hs2)
    have hr_lt : fractionalStepWeight α s * p.r < 2 :=
      (fractionalStepWeight_mul_lt_iff hα hs hp.r_pos two_pos).mpr
        (by simpa only [EcoEpidemiologicalParams.stepBoundS3_def, mul_assoc] using hs3)
    have hmu_lt : fractionalStepWeight α s * (p.mu - p.lam * p.K) < 2 :=
      (fractionalStepWeight_mul_lt_iff hα hs hsub_pos two_pos).mpr
        (by simpa only [EcoEpidemiologicalParams.stepBoundS4_def, mul_assoc] using hs4)
    refine ⟨⟨abs_lt.mpr ⟨by linarith, ?_⟩, abs_lt.mpr ⟨by linarith, ?_⟩⟩,
      abs_lt.mpr ⟨by linarith, ?_⟩⟩
    · nlinarith [mul_pos hw hp.r_pos]
    · nlinarith [mul_pos hw hsub_pos]
    · nlinarith [mul_pos hw hp.d_pos]

/-- **Local asymptotic stability of the axial disease-free equilibrium $E_1 = (K, 0, 0)$**:
if $0 < \alpha \le 1$, $s > 0$, $R_0 < 1$, and $s < \min(s_2, s_3, s_4)$, then $E_1$ is both a
spectral sink and discrete-time locally asymptotically stable under `ecoDiscreteMap p α s`. -/
theorem axialEquilibrium_locallyAsymptoticallyStable {p : EcoEpidemiologicalParams}
    (hp : p.IsPositive) {α s : ℝ} (hα : α ∈ Ioc 0 1) (hs : 0 < s)
    (hR0 : p.basicReproductionNumber < 1)
    (hs_bound : s < min (p.stepBoundS2 α) (min (p.stepBoundS3 α) (p.stepBoundS4 α))) :
    IsEcoSink p α s p.axialEquilibrium ∧
      IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap p α s) p.axialEquilibrium := by
  have hsink : IsEcoSink p α s p.axialEquilibrium :=
    (isEcoSink_axialEquilibrium_iff hp hα.1 hs).mpr ⟨hR0, hs_bound⟩
  have hay : p.a + p.axialEquilibrium 1 ≠ 0 := by simp [hp.a_pos.ne']
  exact ⟨hsink, hsink.isDiscreteLocallyAsymptoticallyStable hay⟩

/-- **Unconditional instability of $E_1 = (K, 0, 0)$ when $R_0 > 1$**:
if $0 < \alpha \le 1$, $s > 0$, and $R_0 > 1$, then $E_1$ is neither a sink, nor Schur stable,
nor Lyapunov stable relative to `ecoPositiveOctant`, nor unconditionally Lyapunov or locally
asymptotically stable. -/
theorem axialEquilibrium_unstable_of_one_lt_R0 {p : EcoEpidemiologicalParams}
    (hp : p.IsPositive) {α s : ℝ} (hα : α ∈ Ioc 0 1) (hs : 0 < s)
    (hR0 : 1 < p.basicReproductionNumber) :
    ¬ IsEcoSink p α s p.axialEquilibrium ∧
      ¬ (ecoJacobian p α s p.axialEquilibrium).IsSchurStable ∧
      ¬ IsDiscreteLyapunovStableIn (ecoDiscreteMap p α s) ecoPositiveOctant p.axialEquilibrium ∧
      ¬ IsDiscreteLyapunovStable (ecoDiscreteMap p α s) p.axialEquilibrium ∧
      ¬ IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap p α s) p.axialEquilibrium := by
  have hnot_sink : ¬ IsEcoSink p α s p.axialEquilibrium := by
    rw [isEcoSink_axialEquilibrium_iff hp hα.1 hs]
    rintro ⟨hR0_lt, _⟩
    linarith
  have hnot_schur : ¬ (ecoJacobian p α s p.axialEquilibrium).IsSchurStable :=
    fun hS ↦ hnot_sink (isEcoSink_iff_isSchurStable.mpr
      ⟨(axialEquilibrium_mem_and_isFixedPt hp α s).2, hS⟩)
  have hw : 0 < fractionalStepWeight α s := fractionalStepWeight_pos hα.1 hs
  have hlKm : 0 < p.lam * p.K - p.mu := sub_pos.mpr ((one_lt_basicReproductionNumber_iff hp).mp hR0)
  have hnot_lyap_pos :
      ¬ IsDiscreteLyapunovStableIn (ecoDiscreteMap p α s) ecoPositiveOctant
          p.axialEquilibrium := by
    rw [isDiscreteLyapunovStableIn_iff_norm]
    intro hstab
    let slope : ℝ := p.lam + 2 * p.m / p.a
    have hslope_pos : 0 < slope :=
      add_pos hp.lam_pos (div_pos (mul_pos two_pos hp.m_pos) hp.a_pos)
    let ε₀ : ℝ := min (p.a / 2) ((p.lam * p.K - p.mu) / (2 * slope))
    have hε₀_pos : 0 < ε₀ :=
      lt_min (half_pos hp.a_pos) (div_pos hlKm (mul_pos two_pos hslope_pos))
    obtain ⟨δ, hδ_pos, hδ⟩ := hstab ε₀ hε₀_pos
    let η : ℝ := min δ ε₀ / 2
    have hη_pos : 0 < η := half_pos (lt_min hδ_pos hε₀_pos)
    have hη_lt_δ : η < δ := (half_lt_self (lt_min hδ_pos hε₀_pos)).trans_le (min_le_left δ ε₀)
    let u₀ : Fin 3 → ℝ := fun | 0 => p.K | 1 => η | 2 => η
    have hu₀_mem : u₀ ∈ ecoPositiveOctant := fun i ↦ by
      fin_cases i; exacts [hp.K_pos, hη_pos, hη_pos]
    have hu₀_norm : ‖u₀ - p.axialEquilibrium‖ < δ := by
      have hle : ‖u₀ - p.axialEquilibrium‖ ≤ η :=
        (pi_norm_le_iff_of_nonneg hη_pos.le).mpr fun i ↦ by
          fin_cases i
          · change |u₀ 0 - p.axialEquilibrium 0| ≤ η
            simp [u₀, hη_pos.le]
          · change |u₀ 1 - p.axialEquilibrium 1| ≤ η
            simp [u₀, abs_of_pos hη_pos]
          · change |u₀ 2 - p.axialEquilibrium 2| ≤ η
            simp [u₀, abs_of_pos hη_pos]
      exact hle.trans_lt hη_lt_δ
    have horbit_lt : ∀ n : ℕ, ‖(ecoDiscreteMap p α s)^[n] u₀ - p.axialEquilibrium‖ < ε₀ :=
      hδ u₀ hu₀_mem hu₀_norm
    let q : ℝ := 1 + fractionalStepWeight α s * ((p.lam * p.K - p.mu) / 2)
    have hq_gt_one : 1 < q := by dsimp only [q]; nlinarith
    have hq_pos : 0 < q := zero_lt_one.trans hq_gt_one
    have horbit_ge : ∀ n : ℕ, q ^ n * η ≤ ((ecoDiscreteMap p α s)^[n] u₀) 1 := by
      intro n
      induction n with
      | zero => simp [u₀]
      | succ n ih =>
        have hun1_pos : 0 < ((ecoDiscreteMap p α s)^[n] u₀) 1 :=
          (mul_pos (pow_pos hq_pos n) hη_pos).trans_le ih
        have hdist : ‖(ecoDiscreteMap p α s)^[n] u₀ - p.axialEquilibrium‖ < ε₀ := horbit_lt n
        have hx_n_le :
            |((ecoDiscreteMap p α s)^[n] u₀) 0 - p.K| ≤
              ‖(ecoDiscreteMap p α s)^[n] u₀ - p.axialEquilibrium‖ := by
          simpa only [Real.norm_eq_abs, Pi.sub_apply,
            EcoEpidemiologicalParams.axialEquilibrium_zero] using
            norm_le_pi_norm ((ecoDiscreteMap p α s)^[n] u₀ - p.axialEquilibrium) 0
        have hz_n_le :
            |((ecoDiscreteMap p α s)^[n] u₀) 2| ≤
              ‖(ecoDiscreteMap p α s)^[n] u₀ - p.axialEquilibrium‖ := by
          simpa only [Real.norm_eq_abs, Pi.sub_apply,
            EcoEpidemiologicalParams.axialEquilibrium_two, sub_zero] using
            norm_le_pi_norm ((ecoDiscreteMap p α s)^[n] u₀ - p.axialEquilibrium) 2
        set x_n := ((ecoDiscreteMap p α s)^[n] u₀) 0
        set y_n := ((ecoDiscreteMap p α s)^[n] u₀) 1
        set z_n := ((ecoDiscreteMap p α s)^[n] u₀) 2
        have hx_sub : |x_n - p.K| ≤ ε₀ := hx_n_le.trans hdist.le
        have hz_abs : |z_n| ≤ ε₀ := hz_n_le.trans hdist.le
        have hay_gt : p.a / 2 < p.a + y_n := by linarith [hp.a_pos]
        have hay_pos : 0 < p.a + y_n := (half_pos hp.a_pos).trans hay_gt
        have hmz_le : p.m * z_n / (p.a + y_n) ≤ (2 * p.m / p.a) * ε₀ := by
          have hz_le : z_n ≤ ε₀ := (le_abs_self _).trans hz_abs
          calc p.m * z_n / (p.a + y_n)
              ≤ p.m * ε₀ / (p.a + y_n) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hz_le hp.m_pos.le) hay_pos.le
            _ ≤ p.m * ε₀ / (p.a / 2) :=
                div_le_div_of_nonneg_left (mul_nonneg hp.m_pos.le hε₀_pos.le)
                  (half_pos hp.a_pos) hay_gt.le
            _ = (2 * p.m / p.a) * ε₀ := by field_simp [hp.a_pos.ne']
        have hx_ge : p.K - ε₀ ≤ x_n := by linarith [(abs_le.mp hx_sub).1]
        have hslope_ε : slope * ε₀ ≤ (p.lam * p.K - p.mu) / 2 := by
          have hle_b : ε₀ ≤ (p.lam * p.K - p.mu) / (2 * slope) := min_le_right _ _
          calc slope * ε₀ ≤ slope * ((p.lam * p.K - p.mu) / (2 * slope)) :=
                mul_le_mul_of_nonneg_left hle_b hslope_pos.le
            _ = (p.lam * p.K - p.mu) / 2 := by field_simp [hslope_pos.ne']
        have hrate : (p.lam * p.K - p.mu) / 2 ≤
            p.lam * x_n - p.m * z_n / (p.a + y_n) - p.mu := by
          have hlam_x : p.lam * (p.K - ε₀) ≤ p.lam * x_n :=
            mul_le_mul_of_nonneg_left hx_ge hp.lam_pos.le
          dsimp only [slope] at hslope_ε
          linarith
        rw [Function.iterate_succ_apply', pow_succ', ecoDiscreteMap_one]
        have hfac : p.lam * y_n * x_n - p.m * y_n * z_n / (p.a + y_n) - p.mu * y_n =
            y_n * (p.lam * x_n - p.m * z_n / (p.a + y_n) - p.mu) := by
          field_simp [hay_pos.ne']
        calc q * q ^ n * η = q * (q ^ n * η) := by ring
          _ ≤ q * y_n := mul_le_mul_of_nonneg_left ih hq_pos.le
          _ ≤ y_n + fractionalStepWeight α s *
                (p.lam * y_n * x_n - p.m * y_n * z_n / (p.a + y_n) - p.mu * y_n) := by
              rw [hfac]
              dsimp only [q]
              nlinarith [mul_le_mul_of_nonneg_left hrate (mul_pos hw hun1_pos).le]
    obtain ⟨N, hN⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt hq_gt_one).eventually_gt_atTop (ε₀ / η)).exists
    have hgt : ε₀ < ((ecoDiscreteMap p α s)^[N] u₀) 1 :=
      ((div_lt_iff₀ hη_pos).mp hN).trans_le (horbit_ge N)
    have hN_abs :
        |((ecoDiscreteMap p α s)^[N] u₀) 1| ≤
          ‖(ecoDiscreteMap p α s)^[N] u₀ - p.axialEquilibrium‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply,
        EcoEpidemiologicalParams.axialEquilibrium_one, sub_zero] using
        norm_le_pi_norm ((ecoDiscreteMap p α s)^[N] u₀ - p.axialEquilibrium) 1
    linarith [le_abs_self (((ecoDiscreteMap p α s)^[N] u₀) 1), horbit_lt N]
  have hnot_lyap : ¬ IsDiscreteLyapunovStable (ecoDiscreteMap p α s) p.axialEquilibrium :=
    fun h ↦ hnot_lyap_pos (h.isDiscreteLyapunovStableIn _)
  have hnot_asymp :
      ¬ IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap p α s) p.axialEquilibrium :=
    fun h ↦ hnot_lyap h.isDiscreteLyapunovStable
  exact ⟨hnot_sink, hnot_schur, hnot_lyap_pos, hnot_lyap, hnot_asymp⟩

/-! ### 3. Theorem 1(c): Planar equilibrium $E_2 = (X_1, Y_1, 0)$ (repaired criterion) -/

/-- At the planar equilibrium $E_2 = (X_1, Y_1, 0)$, the $(2, 2)$ Jacobian entry equals $1$. -/
theorem ecoJacobian_planarEquilibrium_one_one {p : EcoEpidemiologicalParams} (hp : p.IsPositive)
    (α s : ℝ) :
    ecoJacobian p α s p.planarEquilibrium 1 1 = 1 := by
  have hlam : p.lam ≠ 0 := hp.lam_pos.ne'
  simp only [ecoJacobian_one_one, EcoEpidemiologicalParams.planarEquilibrium_zero,
    EcoEpidemiologicalParams.planarEquilibrium_two, mul_zero, zero_div]
  field_simp [hlam]
  ring

/-- Characteristic polynomial of `ecoJacobian p α s p.planarEquilibrium` when $R_0 > 1$:
$$
(X - (1 + h(d_1 - d)))\left(X^2 + \left(h\frac{r\mu}{\lambda K} - 2\right) X +
  \left(1 - h\frac{r\mu}{\lambda K} + h^2\frac{r\mu(\lambda K - \mu)}{\lambda K}\right)\right).
$$ -/
theorem charpoly_ecoJacobian_planarEquilibrium {p : EcoEpidemiologicalParams} (hp : p.IsPositive)
    (hR0 : 1 < p.basicReproductionNumber) (α s : ℝ) :
    (ecoJacobian p α s p.planarEquilibrium).charpoly =
      (X - C (1 + fractionalStepWeight α s * (p.dThreshold - p.d))) *
        (X ^ 2 + C (fractionalStepWeight α s * (p.r * p.mu / (p.lam * p.K)) - 2) * X +
          C (1 - fractionalStepWeight α s * (p.r * p.mu / (p.lam * p.K)) +
            (fractionalStepWeight α s) ^ 2 *
              (p.r * p.mu * (p.lam * p.K - p.mu) / (p.lam * p.K)))) := by
  set J := ecoJacobian p α s p.planarEquilibrium
  set h := fractionalStepWeight α s
  have hK : p.K ≠ 0 := hp.K_pos.ne'
  have hlam : p.lam ≠ 0 := hp.lam_pos.ne'
  have hrK : p.r + p.lam * p.K ≠ 0 := (add_pos hp.r_pos (mul_pos hp.lam_pos hp.K_pos)).ne'
  have hlKm : 0 < p.lam * p.K - p.mu :=
    sub_pos.mpr ((one_lt_basicReproductionNumber_iff hp).mp hR0)
  have hden : p.a * p.lam * (p.lam * p.K + p.r) + p.r * (p.lam * p.K - p.mu) ≠ 0 :=
    (add_pos (mul_pos (mul_pos hp.a_pos hp.lam_pos)
      (add_pos (mul_pos hp.lam_pos hp.K_pos) hp.r_pos)) (mul_pos hp.r_pos hlKm)).ne'
  have hy_pos : 0 < p.planarEquilibrium 1 := ((planarEquilibrium_pos_iff hp).mpr hR0).2
  have hay_ne : p.a + p.planarEquilibrium 1 ≠ 0 := (add_pos hp.a_pos hy_pos).ne'
  have h00 : J 0 0 = 1 - h * (p.r * p.mu / (p.lam * p.K)) := by
    simp only [J, h, ecoJacobian_zero_zero, EcoEpidemiologicalParams.planarEquilibrium_zero,
      EcoEpidemiologicalParams.planarEquilibrium_one]
    field_simp [hK, hlam, hrK]
    ring
  have h01 : J 0 1 = -h * (p.mu * (p.r + p.lam * p.K) / (p.lam * p.K)) := by
    simp only [J, h, ecoJacobian_zero_one, EcoEpidemiologicalParams.planarEquilibrium_zero]
    field_simp [hK, hlam]
    ring
  have h02 : J 0 2 = 0 := by simp [J]
  have h10 : J 1 0 = h * (p.r * (p.lam * p.K - p.mu) / (p.r + p.lam * p.K)) := by
    simp only [J, h, ecoJacobian_one_zero, EcoEpidemiologicalParams.planarEquilibrium_one]
    field_simp [hlam, hrK]
  have h11 : J 1 1 = 1 := ecoJacobian_planarEquilibrium_one_one hp α s
  have h20 : J 2 0 = 0 := by simp [J]
  have h21 : J 2 1 = 0 := by simp [J]
  have h22 : J 2 2 = 1 + h * (p.dThreshold - p.d) := by
    have hrate :
        p.theta * p.planarEquilibrium 1 / (p.a + p.planarEquilibrium 1) = p.dThreshold := by
      rw [div_eq_iff hay_ne, EcoEpidemiologicalParams.dThreshold_def, div_mul_eq_mul_div,
        eq_div_iff hden, EcoEpidemiologicalParams.planarEquilibrium_one]
      field_simp [hlam, hrK]
      ring
    simp only [J, h, ecoJacobian_two_two, hrate]
  have htr : J.trace = (2 - h * (p.r * p.mu / (p.lam * p.K))) + J 2 2 := by
    rw [Matrix.trace_fin_three, h00, h11]
    ring
  have hpm : J.principalMinorSum 2 =
      (1 - h * (p.r * p.mu / (p.lam * p.K)) +
        h ^ 2 * (p.r * p.mu * (p.lam * p.K - p.mu) / (p.lam * p.K))) +
        (2 - h * (p.r * p.mu / (p.lam * p.K))) * J 2 2 := by
    rw [Matrix.principalMinorSum_two_fin_three, h00, h01, h02, h10, h11, h20, h21]
    field_simp [hK, hlam, hrK]
    ring
  have hdt : J.det =
      (1 - h * (p.r * p.mu / (p.lam * p.K)) +
        h ^ 2 * (p.r * p.mu * (p.lam * p.K - p.mu) / (p.lam * p.K))) * J 2 2 := by
    rw [Matrix.det_fin_three, h00, h01, h02, h10, h11, h20, h21]
    field_simp [hK, hlam, hrK]
    ring
  rw [Matrix.charpoly_fin_three, htr, hpm, hdt, h22]
  simp only [map_add, map_sub, map_mul]
  ring

/-- **Sharp necessary-and-sufficient spectral sink criterion at $E_2 = (X_1, Y_1, 0)$**:
for positive parameters, $\alpha > 0$, $s > 0$, and $R_0 > 1$, $E_2$ is a sink if and only if
$d > d_1$, $s < \min(s_5, s_6)$, and
$0 < 4 - 2h\frac{r\mu}{\lambda K} + h^2\frac{r\mu(\lambda K - \mu)}{\lambda K}$. -/
theorem isEcoSink_planarEquilibrium_iff {p : EcoEpidemiologicalParams} (hp : p.IsPositive)
    {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (hR0 : 1 < p.basicReproductionNumber) :
    IsEcoSink p α s p.planarEquilibrium ↔
      p.dThreshold < p.d ∧
        s < min (p.stepBoundS5 α) (p.stepBoundS6 α) ∧
        0 < 4 - 2 * fractionalStepWeight α s * (p.r * p.mu / (p.lam * p.K)) +
          (fractionalStepWeight α s) ^ 2 *
            (p.r * p.mu * (p.lam * p.K - p.mu) / (p.lam * p.K)) := by
  have hw : 0 < fractionalStepWeight α s := fractionalStepWeight_pos hα hs
  have hlKm : 0 < p.lam * p.K - p.mu :=
    sub_pos.mpr ((one_lt_basicReproductionNumber_iff hp).mp hR0)
  have hc_pos : 0 < p.r * p.mu / (p.lam * p.K) :=
    div_pos (mul_pos hp.r_pos hp.mu_pos) (mul_pos hp.lam_pos hp.K_pos)
  set h := fractionalStepWeight α s
  set c := p.r * p.mu / (p.lam * p.K)
  have hb_eq : p.r * p.mu * (p.lam * p.K - p.mu) / (p.lam * p.K) = c * (p.lam * p.K - p.mu) := by
    dsimp only [c]; ring
  rw [isEcoSink_iff_charpoly_hasRootsInUnitDisk,
    and_iff_right (isFixedPt_planarEquilibrium hp α s),
    charpoly_ecoJacobian_planarEquilibrium hp hR0 α s,
    Polynomial.hasRootsInUnitDisk_mul_iff, hasRootsInUnitDisk_X_sub_C_iff,
    Polynomial.hasRootsInUnitDisk_quadratic_iff, hb_eq, lt_min_iff]
  have hp1_id :
      1 + (h * c - 2) + (1 - h * c + h ^ 2 * (c * (p.lam * p.K - p.mu))) =
        h ^ 2 * (c * (p.lam * p.K - p.mu)) := by ring
  have hp1_pos : 0 < h ^ 2 * (c * (p.lam * p.K - p.mu)) :=
    mul_pos (sq_pos_of_pos hw) (mul_pos hc_pos hlKm)
  have hpm1_id :
      1 - (h * c - 2) + (1 - h * c + h ^ 2 * (c * (p.lam * p.K - p.mu))) =
        4 - 2 * h * c + h ^ 2 * (c * (p.lam * p.K - p.mu)) := by ring
  rw [hp1_id, hpm1_id]
  constructor
  · rintro ⟨hξ₁, ⟨_, hflip, hdet_abs⟩⟩
    obtain ⟨hξ₁_l, hξ₁_u⟩ := abs_lt.mp hξ₁
    have hd_gt : p.dThreshold < p.d := by
      by_contra hle
      push Not at hle
      have hnn : 0 ≤ h * (p.dThreshold - p.d) := mul_nonneg hw.le (sub_nonneg.mpr hle)
      linarith
    have hsub_d : 0 < p.d - p.dThreshold := sub_pos.mpr hd_gt
    have hs6 : s < p.stepBoundS6 α := by
      rw [EcoEpidemiologicalParams.stepBoundS6_def]
      have h1 : h * (p.d - p.dThreshold) < 2 := by linarith
      simpa only [mul_assoc] using (fractionalStepWeight_mul_lt_iff hα hs hsub_d two_pos).mp h1
    have hdet_u : 1 - h * c + h ^ 2 * (c * (p.lam * p.K - p.mu)) < 1 := (abs_lt.mp hdet_abs).2
    have hs5_h : h * (p.lam * p.K - p.mu) < 1 := by
      have hneg : h * (p.lam * p.K - p.mu) - 1 < 0 := by
        by_contra hge
        push Not at hge
        nlinarith [mul_pos hw hc_pos]
      linarith
    have hs5 : s < p.stepBoundS5 α := by
      rw [EcoEpidemiologicalParams.stepBoundS5_def]
      simpa only [one_mul] using (fractionalStepWeight_mul_lt_iff hα hs hlKm one_pos).mp hs5_h
    exact ⟨hd_gt, ⟨hs5, hs6⟩, hflip⟩
  · rintro ⟨hd_gt, ⟨hs5, hs6⟩, hflip⟩
    have hsub_d : 0 < p.d - p.dThreshold := sub_pos.mpr hd_gt
    have hs6_h : h * (p.d - p.dThreshold) < 2 :=
      (fractionalStepWeight_mul_lt_iff hα hs hsub_d two_pos).mpr
        (by simpa only [EcoEpidemiologicalParams.stepBoundS6_def, mul_assoc] using hs6)
    have hs5_h : h * (p.lam * p.K - p.mu) < 1 :=
      (fractionalStepWeight_mul_lt_iff hα hs hlKm one_pos).mpr
        (by simpa only [EcoEpidemiologicalParams.stepBoundS5_def, one_mul] using hs5)
    have hdet_u : 1 - h * c + h ^ 2 * (c * (p.lam * p.K - p.mu)) < 1 := by
      have hneg : (h * c) * (h * (p.lam * p.K - p.mu) - 1) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hw hc_pos) (by linarith)
      linarith
    have hdet_l : -1 < 1 - h * c + h ^ 2 * (c * (p.lam * p.K - p.mu)) := by
      linarith [hp1_pos, hflip]
    refine ⟨abs_lt.mpr ⟨by linarith, by nlinarith [mul_pos hw hsub_d]⟩,
      hp1_pos, hflip, abs_lt.mpr ⟨hdet_l, hdet_u⟩⟩

/-- **Repaired local asymptotic stability of the planar predator-free equilibrium
$E_2 = (X_1, Y_1, 0)$**:
if $0 < \alpha \le 1$, $s > 0$, $R_0 > 1$, $d > d_1$, $s < \min(s_5, s_6)$, and
$0 < 4 - 2h\frac{r\mu}{\lambda K} + h^2\frac{r\mu(\lambda K - \mu)}{\lambda K}$, then $E_2$ is
both a spectral sink and discrete-time locally asymptotically stable under `ecoDiscreteMap p α s`.
-/
theorem planarEquilibrium_locallyAsymptoticallyStable_repaired {p : EcoEpidemiologicalParams}
    (hp : p.IsPositive) {α s : ℝ} (hα : α ∈ Ioc 0 1) (hs : 0 < s)
    (hR0 : 1 < p.basicReproductionNumber) (hd : p.dThreshold < p.d)
    (hs_bound : s < min (p.stepBoundS5 α) (p.stepBoundS6 α))
    (hflip : 0 < 4 - 2 * fractionalStepWeight α s * (p.r * p.mu / (p.lam * p.K)) +
      (fractionalStepWeight α s) ^ 2 * (p.r * p.mu * (p.lam * p.K - p.mu) / (p.lam * p.K))) :
    IsEcoSink p α s p.planarEquilibrium ∧
      IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap p α s) p.planarEquilibrium := by
  have hsink := (isEcoSink_planarEquilibrium_iff hp hα.1 hs hR0).mpr ⟨hd, hs_bound, hflip⟩
  have hy_pos : 0 < p.planarEquilibrium 1 := ((planarEquilibrium_pos_iff hp).mpr hR0).2
  have hay : p.a + p.planarEquilibrium 1 ≠ 0 := (add_pos hp.a_pos hy_pos).ne'
  exact ⟨hsink, hsink.isDiscreteLocallyAsymptoticallyStable hay⟩

/-- For every step-size $s \ge s_5$ (in particular throughout $s_5 < s < \min(s_6, s_7)$), $E_2$
is neither a spectral sink nor Schur stable. -/
theorem planarEquilibrium_not_isEcoSink_of_stepBoundS5_le {p : EcoEpidemiologicalParams}
    (hp : p.IsPositive) {α s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (hR0 : 1 < p.basicReproductionNumber) (hs5 : p.stepBoundS5 α ≤ s) :
    ¬ IsEcoSink p α s p.planarEquilibrium ∧
      ¬ (ecoJacobian p α s p.planarEquilibrium).IsSchurStable := by
  have hnot_sink : ¬ IsEcoSink p α s p.planarEquilibrium := by
    rw [isEcoSink_planarEquilibrium_iff hp hα hs hR0]
    rintro ⟨_, hmin, _⟩
    linarith [lt_of_lt_of_le hmin (min_le_left _ _)]
  have hnot_schur : ¬ (ecoJacobian p α s p.planarEquilibrium).IsSchurStable :=
    fun hS ↦ hnot_sink (isEcoSink_iff_isSchurStable.mpr
      ⟨isFixedPt_planarEquilibrium hp α s, hS⟩)
  exact ⟨hnot_sink, hnot_schur⟩

/-- **Transcritical predator-invasion duality**: when $R_0 > 1$, the planar predator-free
equilibrium $E_2$ satisfies $d < d_1$ if and only if $\theta > \theta_1$ (existence of the
interior coexistence equilibrium $E^*$). -/
theorem d_lt_dThreshold_iff_thetaThreshold_lt {p : EcoEpidemiologicalParams} (hp : p.IsPositive)
    (hR0 : 1 < p.basicReproductionNumber) :
    p.d < p.dThreshold ↔ p.thetaThreshold < p.theta := by
  have hlKm : 0 < p.lam * p.K - p.mu :=
    sub_pos.mpr ((one_lt_basicReproductionNumber_iff hp).mp hR0)
  have hden1 : 0 < p.a * p.lam * (p.lam * p.K + p.r) + p.r * (p.lam * p.K - p.mu) :=
    add_pos (mul_pos (mul_pos hp.a_pos hp.lam_pos)
      (add_pos (mul_pos hp.lam_pos hp.K_pos) hp.r_pos)) (mul_pos hp.r_pos hlKm)
  have hden2 : 0 < p.r * (p.lam * p.K - p.mu) := mul_pos hp.r_pos hlKm
  rw [EcoEpidemiologicalParams.dThreshold_def, EcoEpidemiologicalParams.thetaThreshold_def,
    lt_div_iff₀ hden1]
  have hadd_lt :
      p.d + p.lam * p.a * p.d * (p.r + p.lam * p.K) / (p.r * (p.lam * p.K - p.mu)) < p.theta ↔
        p.lam * p.a * p.d * (p.r + p.lam * p.K) <
          (p.theta - p.d) * (p.r * (p.lam * p.K - p.mu)) := by
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ hden2]
  rw [hadd_lt]
  constructor <;> intro h <;> linarith

/-- **Unconditional instability of $E_2$ when $d < d_1$**:
if $0 < \alpha \le 1$, $s > 0$, $R_0 > 1$, and $d < d_1$, then $E_2$ is neither a spectral sink,
nor Schur stable, nor Lyapunov stable relative to `ecoPositiveOctant`, nor unconditionally
discrete-time Lyapunov or locally asymptotically stable. -/
theorem planarEquilibrium_unstable_of_d_lt_d1 {p : EcoEpidemiologicalParams} (hp : p.IsPositive)
    {α s : ℝ} (hα : α ∈ Ioc 0 1) (hs : 0 < s) (hR0 : 1 < p.basicReproductionNumber)
    (hd : p.d < p.dThreshold) :
    ¬ IsEcoSink p α s p.planarEquilibrium ∧
      ¬ (ecoJacobian p α s p.planarEquilibrium).IsSchurStable ∧
      ¬ IsDiscreteLyapunovStableIn (ecoDiscreteMap p α s) ecoPositiveOctant p.planarEquilibrium ∧
      ¬ IsDiscreteLyapunovStable (ecoDiscreteMap p α s) p.planarEquilibrium ∧
      ¬ IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap p α s) p.planarEquilibrium := by
  have hw : 0 < fractionalStepWeight α s := fractionalStepWeight_pos hα.1 hs
  obtain ⟨hx_pos, hy_pos⟩ := (planarEquilibrium_pos_iff hp).mpr hR0
  have hay_ne : p.a + p.planarEquilibrium 1 ≠ 0 := (add_pos hp.a_pos hy_pos).ne'
  have hlKm : 0 < p.lam * p.K - p.mu :=
    sub_pos.mpr ((one_lt_basicReproductionNumber_iff hp).mp hR0)
  have hden_ne : p.a * p.lam * (p.lam * p.K + p.r) + p.r * (p.lam * p.K - p.mu) ≠ 0 :=
    (add_pos (mul_pos (mul_pos hp.a_pos hp.lam_pos)
      (add_pos (mul_pos hp.lam_pos hp.K_pos) hp.r_pos)) (mul_pos hp.r_pos hlKm)).ne'
  have hrK_pos : 0 < p.r + p.lam * p.K := add_pos hp.r_pos (mul_pos hp.lam_pos hp.K_pos)
  have hrate_eq :
      p.theta * p.planarEquilibrium 1 / (p.a + p.planarEquilibrium 1) = p.dThreshold := by
    rw [div_eq_iff hay_ne, EcoEpidemiologicalParams.dThreshold_def, div_mul_eq_mul_div,
      eq_div_iff hden_ne, EcoEpidemiologicalParams.planarEquilibrium_one]
    field_simp [hp.lam_pos.ne', hrK_pos.ne']
    ring
  have hnot_schur : ¬ (ecoJacobian p α s p.planarEquilibrium).IsSchurStable := by
    rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk,
      charpoly_ecoJacobian_planarEquilibrium hp hR0 α s, Polynomial.hasRootsInUnitDisk_iff]
    intro hdisk
    let ξ₁ : ℂ := ((1 + fractionalStepWeight α s * (p.dThreshold - p.d) : ℝ) : ℂ)
    have hroot : aeval ξ₁
        ((X - C (1 + fractionalStepWeight α s * (p.dThreshold - p.d))) *
          (X ^ 2 + C (fractionalStepWeight α s * (p.r * p.mu / (p.lam * p.K)) - 2) * X +
            C (1 - fractionalStepWeight α s * (p.r * p.mu / (p.lam * p.K)) +
              (fractionalStepWeight α s) ^ 2 *
                (p.r * p.mu * (p.lam * p.K - p.mu) / (p.lam * p.K))))) = 0 := by
      simp [ξ₁]
    have hlt := hdisk ξ₁ hroot
    have hsub : 0 < p.dThreshold - p.d := sub_pos.mpr hd
    have hpos_eig : 0 < 1 + fractionalStepWeight α s * (p.dThreshold - p.d) := by positivity
    have hgt : 1 < ‖ξ₁‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_eig]
      nlinarith
    linarith
  have hnot_sink : ¬ IsEcoSink p α s p.planarEquilibrium :=
    fun h ↦ hnot_schur (isEcoSink_iff_isSchurStable.mp h).2
  have hcont_rate : ContinuousAt (fun y : ℝ ↦ p.theta * y / (p.a + y)) (p.planarEquilibrium 1) :=
    (continuousAt_const.mul continuousAt_id).div (continuousAt_const.add continuousAt_id) hay_ne
  let gap : ℝ := (p.dThreshold - p.d) / 2
  have hgap_pos : 0 < gap := half_pos (sub_pos.mpr hd)
  have hev : ∀ᶠ y in 𝓝 (p.planarEquilibrium 1), p.d + gap < p.theta * y / (p.a + y) := by
    have hlim : p.d + gap < p.theta * p.planarEquilibrium 1 / (p.a + p.planarEquilibrium 1) := by
      rw [hrate_eq]; dsimp only [gap]; linarith
    exact hcont_rate.eventually (Ioi_mem_nhds hlim)
  obtain ⟨ε₀, hε₀_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hnot_lyap_pos :
      ¬ IsDiscreteLyapunovStableIn (ecoDiscreteMap p α s) ecoPositiveOctant
          p.planarEquilibrium := by
    intro hstab
    rw [isDiscreteLyapunovStableIn_iff_norm] at hstab
    obtain ⟨δ, hδ_pos, hδ⟩ := hstab ε₀ hε₀_pos
    let η : ℝ := min δ ε₀ / 2
    have hη_pos : 0 < η := half_pos (lt_min hδ_pos hε₀_pos)
    have hη_lt_δ : η < δ := (half_lt_self (lt_min hδ_pos hε₀_pos)).trans_le (min_le_left δ ε₀)
    let u₀ : Fin 3 → ℝ := fun | 0 => p.planarEquilibrium 0 | 1 => p.planarEquilibrium 1 | 2 => η
    have hu₀_mem : u₀ ∈ ecoPositiveOctant := fun i ↦ by
      fin_cases i; exacts [hx_pos, hy_pos, hη_pos]
    have hu₀_norm : ‖u₀ - p.planarEquilibrium‖ < δ := by
      have hle : ‖u₀ - p.planarEquilibrium‖ ≤ η :=
        (pi_norm_le_iff_of_nonneg hη_pos.le).mpr fun i ↦ by
          fin_cases i
          · change |u₀ 0 - p.planarEquilibrium 0| ≤ η
            simp [u₀, hη_pos.le]
          · change |u₀ 1 - p.planarEquilibrium 1| ≤ η
            simp [u₀, hη_pos.le]
          · change |u₀ 2 - p.planarEquilibrium 2| ≤ η
            simp [u₀, abs_of_pos hη_pos]
      exact hle.trans_lt hη_lt_δ
    have horbit_lt : ∀ n : ℕ, ‖(ecoDiscreteMap p α s)^[n] u₀ - p.planarEquilibrium‖ < ε₀ :=
      hδ u₀ hu₀_mem hu₀_norm
    let q : ℝ := 1 + fractionalStepWeight α s * gap
    have hq_gt_one : 1 < q := by dsimp only [q]; nlinarith
    have hq_pos : 0 < q := zero_lt_one.trans hq_gt_one
    have horbit_ge : ∀ n : ℕ, q ^ n * η ≤ ((ecoDiscreteMap p α s)^[n] u₀) 2 := by
      intro n
      induction n with
      | zero => simp [u₀]
      | succ n ih =>
        have hun2_pos : 0 < ((ecoDiscreteMap p α s)^[n] u₀) 2 :=
          (mul_pos (pow_pos hq_pos n) hη_pos).trans_le ih
        have hy_n_le :
            |((ecoDiscreteMap p α s)^[n] u₀) 1 - p.planarEquilibrium 1| ≤
              ‖(ecoDiscreteMap p α s)^[n] u₀ - p.planarEquilibrium‖ := by
          simpa only [Real.norm_eq_abs, Pi.sub_apply] using
            norm_le_pi_norm ((ecoDiscreteMap p α s)^[n] u₀ - p.planarEquilibrium) 1
        set y_n := ((ecoDiscreteMap p α s)^[n] u₀) 1
        set z_n := ((ecoDiscreteMap p α s)^[n] u₀) 2
        have hy_dist : dist y_n (p.planarEquilibrium 1) < ε₀ := by
          rw [Real.dist_eq]
          exact hy_n_le.trans_lt (horbit_lt n)
        have hrate_n : gap < p.theta * y_n / (p.a + y_n) - p.d := by
          linarith [hball hy_dist]
        rw [Function.iterate_succ_apply', pow_succ', ecoDiscreteMap_two]
        have hfac : p.theta * y_n * z_n / (p.a + y_n) - p.d * z_n =
            z_n * (p.theta * y_n / (p.a + y_n) - p.d) := by ring
        calc q * q ^ n * η = q * (q ^ n * η) := by ring
          _ ≤ q * z_n := mul_le_mul_of_nonneg_left ih hq_pos.le
          _ ≤ z_n + fractionalStepWeight α s *
                (p.theta * y_n * z_n / (p.a + y_n) - p.d * z_n) := by
              rw [hfac]
              dsimp only [q]
              nlinarith [mul_lt_mul_of_pos_left hrate_n (mul_pos hw hun2_pos)]
    obtain ⟨N, hN⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt hq_gt_one).eventually_gt_atTop (ε₀ / η)).exists
    have hgt : ε₀ < ((ecoDiscreteMap p α s)^[N] u₀) 2 :=
      ((div_lt_iff₀ hη_pos).mp hN).trans_le (horbit_ge N)
    have hN_abs :
        |((ecoDiscreteMap p α s)^[N] u₀) 2| ≤
          ‖(ecoDiscreteMap p α s)^[N] u₀ - p.planarEquilibrium‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply,
        EcoEpidemiologicalParams.planarEquilibrium_two, sub_zero] using
        norm_le_pi_norm ((ecoDiscreteMap p α s)^[N] u₀ - p.planarEquilibrium) 2
    linarith [le_abs_self (((ecoDiscreteMap p α s)^[N] u₀) 2), horbit_lt N]
  have hnot_lyap : ¬ IsDiscreteLyapunovStable (ecoDiscreteMap p α s) p.planarEquilibrium :=
    fun h ↦ hnot_lyap_pos (h.isDiscreteLyapunovStableIn _)
  have hnot_asymp :
      ¬ IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap p α s) p.planarEquilibrium :=
    fun h ↦ hnot_lyap h.isDiscreteLyapunovStable
  exact ⟨hnot_sink, hnot_schur, hnot_lyap_pos, hnot_lyap, hnot_asymp⟩

/-! ### 4. Theorem 1(d): Coexistence equilibrium $E^* = (X^*, Y^*, Z^*)$ and Routh–Hurwitz $s_9$ -/

/-- Characteristic polynomial coefficient $A_1 = -\mathrm{tr}(J(E^*))$ at $E^*$. -/
noncomputable def interiorCharpolyA1 (p : EcoEpidemiologicalParams) (α s : ℝ) : ℝ :=
  -(ecoJacobian p α s p.interiorEquilibrium).trace

/-- Definitional equality for `Papers.arxiv_2104_06610.interiorCharpolyA1`. -/
theorem interiorCharpolyA1_def (p : EcoEpidemiologicalParams) (α s : ℝ) :
    interiorCharpolyA1 p α s = -(ecoJacobian p α s p.interiorEquilibrium).trace := rfl

/-- Characteristic polynomial coefficient $A_2 = \mathrm{principalMinorSum}_2(J(E^*))$ at $E^*$. -/
noncomputable def interiorCharpolyA2 (p : EcoEpidemiologicalParams) (α s : ℝ) : ℝ :=
  (ecoJacobian p α s p.interiorEquilibrium).principalMinorSum 2

/-- Definitional equality for `Papers.arxiv_2104_06610.interiorCharpolyA2`. -/
theorem interiorCharpolyA2_def (p : EcoEpidemiologicalParams) (α s : ℝ) :
    interiorCharpolyA2 p α s = (ecoJacobian p α s p.interiorEquilibrium).principalMinorSum 2 := rfl

/-- Characteristic polynomial coefficient $A_3 = -\det(J(E^*))$ at $E^*$. -/
noncomputable def interiorCharpolyA3 (p : EcoEpidemiologicalParams) (α s : ℝ) : ℝ :=
  -(ecoJacobian p α s p.interiorEquilibrium).det

/-- Definitional equality for `Papers.arxiv_2104_06610.interiorCharpolyA3`. -/
theorem interiorCharpolyA3_def (p : EcoEpidemiologicalParams) (α s : ℝ) :
    interiorCharpolyA3 p α s = -(ecoJacobian p α s p.interiorEquilibrium).det := rfl

/-- Cubic Jury determinant margin $(1 - A_3^2) - |A_2 - A_3 A_1|$ at $E^*$ (`\label{Jury}`). -/
noncomputable def interiorJuryMargin (p : EcoEpidemiologicalParams) (α s : ℝ) : ℝ :=
  (1 - (interiorCharpolyA3 p α s) ^ 2) -
    |interiorCharpolyA2 p α s - interiorCharpolyA3 p α s * interiorCharpolyA1 p α s|

/-- Definitional equality for `Papers.arxiv_2104_06610.interiorJuryMargin`. -/
theorem interiorJuryMargin_def (p : EcoEpidemiologicalParams) (α s : ℝ) :
    interiorJuryMargin p α s =
      (1 - (interiorCharpolyA3 p α s) ^ 2) -
        |interiorCharpolyA2 p α s - interiorCharpolyA3 p α s * interiorCharpolyA1 p α s| := rfl

/-- Characteristic polynomial identity
$\det(X I - J(E^*)) = X^3 + A_1 X^2 + A_2 X + A_3$ (`\label{chareqn_2}`). -/
theorem charpoly_ecoJacobian_interiorEquilibrium (p : EcoEpidemiologicalParams) (α s : ℝ) :
    (ecoJacobian p α s p.interiorEquilibrium).charpoly =
      X ^ 3 + C (interiorCharpolyA1 p α s) * X ^ 2 + C (interiorCharpolyA2 p α s) * X +
        C (interiorCharpolyA3 p α s) := by
  rw [Matrix.charpoly_fin_three, interiorCharpolyA1_def, interiorCharpolyA2_def,
    interiorCharpolyA3_def, map_neg, map_neg]
  ring

section InteriorJacobianEntries

variable {p : EcoEpidemiologicalParams}

private lemma interior_jacobian_entries (hp : p.IsPositive)
    (hR0 : 1 < p.basicReproductionNumber) (htheta : p.thetaThreshold < p.theta) (α s : ℝ) :
    let E := p.interiorEquilibrium
    let h := fractionalStepWeight α s
    let J := ecoJacobian p α s E
    J 0 0 = 1 - h * (p.r * E 0 / p.K) ∧
      J 0 1 = -h * (E 0 * (p.r / p.K + p.lam)) ∧
      J 0 2 = 0 ∧
      J 1 0 = h * p.lam * E 1 ∧
      J 1 1 = 1 + h * (p.m * E 1 * E 2 / (p.a + E 1) ^ 2) ∧
      J 1 2 = -h * (p.m * E 1 / (p.a + E 1)) ∧
      J 2 0 = 0 ∧
      J 2 1 = h * (p.theta * p.a * E 2 / (p.a + E 1) ^ 2) ∧
      J 2 2 = 1 ∧
      p.theta * E 1 / (p.a + E 1) = p.d := by
  obtain ⟨hpos, hfix⟩ := interiorEquilibrium_mem_and_isFixedPt hp hR0 htheta 1 1
  have hvec : ecoVectorField p p.interiorEquilibrium = 0 :=
    (isFixedPt_ecoDiscreteMap_iff_vectorField_eq_zero one_pos one_pos).mp hfix
  have hf0 : p.r * p.interiorEquilibrium 0 *
      (1 - (p.interiorEquilibrium 0 + p.interiorEquilibrium 1) / p.K) -
      p.lam * p.interiorEquilibrium 1 * p.interiorEquilibrium 0 = 0 := congr_fun hvec 0
  have hf1 : p.lam * p.interiorEquilibrium 1 * p.interiorEquilibrium 0 -
      p.m * p.interiorEquilibrium 1 * p.interiorEquilibrium 2 /
        (p.a + p.interiorEquilibrium 1) - p.mu * p.interiorEquilibrium 1 = 0 := congr_fun hvec 1
  have hf2 : p.theta * p.interiorEquilibrium 1 * p.interiorEquilibrium 2 /
      (p.a + p.interiorEquilibrium 1) - p.d * p.interiorEquilibrium 2 = 0 := congr_fun hvec 2
  have hx_pos := hpos 0
  have hy_pos := hpos 1
  have hz_pos := hpos 2
  have hay_pos : 0 < p.a + p.interiorEquilibrium 1 := add_pos hp.a_pos hy_pos
  have heq0 : p.r * (1 - (p.interiorEquilibrium 0 + p.interiorEquilibrium 1) / p.K) -
      p.lam * p.interiorEquilibrium 1 = 0 := by
    have hfac : p.interiorEquilibrium 0 *
        (p.r * (1 - (p.interiorEquilibrium 0 + p.interiorEquilibrium 1) / p.K) -
          p.lam * p.interiorEquilibrium 1) = 0 := by linear_combination hf0
    exact (mul_eq_zero.mp hfac).resolve_left hx_pos.ne'
  have heq1 : p.lam * p.interiorEquilibrium 0 -
      p.m * p.interiorEquilibrium 2 / (p.a + p.interiorEquilibrium 1) - p.mu = 0 := by
    have hfac : p.interiorEquilibrium 1 *
        (p.lam * p.interiorEquilibrium 0 -
          p.m * p.interiorEquilibrium 2 / (p.a + p.interiorEquilibrium 1) - p.mu) = 0 := by
      field_simp [hay_pos.ne'] at hf1 ⊢
      linear_combination hf1
    exact (mul_eq_zero.mp hfac).resolve_left hy_pos.ne'
  have heq2 : p.theta * p.interiorEquilibrium 1 / (p.a + p.interiorEquilibrium 1) = p.d := by
    have hfac : p.interiorEquilibrium 2 *
        (p.theta * p.interiorEquilibrium 1 / (p.a + p.interiorEquilibrium 1) - p.d) = 0 := by
      field_simp [hay_pos.ne'] at hf2 ⊢
      linear_combination hf2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hz_pos.ne')
  refine ⟨?_, ?_, rfl, rfl, ?_, rfl, rfl, ?_, ?_, heq2⟩
  · simp only [ecoJacobian_zero_zero]
    have hsplit : p.r * (1 - (2 * p.interiorEquilibrium 0 + p.interiorEquilibrium 1) / p.K) -
        p.lam * p.interiorEquilibrium 1 =
        (p.r * (1 - (p.interiorEquilibrium 0 + p.interiorEquilibrium 1) / p.K) -
          p.lam * p.interiorEquilibrium 1) - p.r * p.interiorEquilibrium 0 / p.K := by
      field_simp [hp.K_pos.ne']; ring
    rw [hsplit, heq0, zero_sub, mul_neg, ← sub_eq_add_neg]
  · simp only [ecoJacobian_zero_one]; ring
  · simp only [ecoJacobian_one_one, heq1, mul_zero, add_zero]
  · simp only [ecoJacobian_two_one]; ring
  · simp only [ecoJacobian_two_two, heq2, sub_self, mul_zero, add_zero]

/-- Closed-form expression for $A_1 = -\mathrm{tr}(J(E^*))$ at $E^*$. -/
theorem interiorCharpolyA1_eq (hp : p.IsPositive) (hR0 : 1 < p.basicReproductionNumber)
    (htheta : p.thetaThreshold < p.theta) (α s : ℝ) :
    interiorCharpolyA1 p α s =
      fractionalStepWeight α s * (p.r * p.interiorEquilibrium 0 / p.K) -
        fractionalStepWeight α s *
          (p.m * p.interiorEquilibrium 1 * p.interiorEquilibrium 2 /
            (p.a + p.interiorEquilibrium 1) ^ 2) - 3 := by
  obtain ⟨h00, _, _, _, h11, _, _, _, h22, _⟩ :=
    interior_jacobian_entries hp hR0 htheta α s
  rw [interiorCharpolyA1_def, Matrix.trace_fin_three, h00, h11, h22]
  ring

/-- Closed-form expression for $A_2 = \mathrm{principalMinorSum}_2(J(E^*))$ at $E^*$. -/
theorem interiorCharpolyA2_eq (hp : p.IsPositive) (hR0 : 1 < p.basicReproductionNumber)
    (htheta : p.thetaThreshold < p.theta) (α s : ℝ) :
    interiorCharpolyA2 p α s =
      3 + 2 * fractionalStepWeight α s *
          (p.m * p.interiorEquilibrium 1 * p.interiorEquilibrium 2 /
              (p.a + p.interiorEquilibrium 1) ^ 2 -
            p.r * p.interiorEquilibrium 0 / p.K) +
        (fractionalStepWeight α s) ^ 2 *
          (p.a * p.m * p.d * p.interiorEquilibrium 2 / (p.a + p.interiorEquilibrium 1) ^ 2 -
            p.r * p.m * p.interiorEquilibrium 0 * p.interiorEquilibrium 1 *
              p.interiorEquilibrium 2 / (p.K * (p.a + p.interiorEquilibrium 1) ^ 2)) +
        (fractionalStepWeight α s) ^ 2 *
          (p.interiorEquilibrium 0 * p.interiorEquilibrium 1 *
            (p.r * p.lam / p.K + p.lam ^ 2)) := by
  obtain ⟨hpos, _⟩ := interiorEquilibrium_mem_and_isFixedPt hp hR0 htheta 1 1
  have hay_ne : p.a + p.interiorEquilibrium 1 ≠ 0 := (add_pos hp.a_pos (hpos 1)).ne'
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22, heq2⟩ :=
    interior_jacobian_entries hp hR0 htheta α s
  have h12_21 :
      ecoJacobian p α s p.interiorEquilibrium 1 2 *
        ecoJacobian p α s p.interiorEquilibrium 2 1 =
      -(fractionalStepWeight α s) ^ 2 *
        (p.a * p.m * p.d * p.interiorEquilibrium 2 / (p.a + p.interiorEquilibrium 1) ^ 2) := by
    rw [h12, h21]
    calc (-fractionalStepWeight α s *
            (p.m * p.interiorEquilibrium 1 / (p.a + p.interiorEquilibrium 1))) *
          (fractionalStepWeight α s *
            (p.theta * p.a * p.interiorEquilibrium 2 / (p.a + p.interiorEquilibrium 1) ^ 2))
        = -(fractionalStepWeight α s) ^ 2 *
            (p.a * p.m * (p.theta * p.interiorEquilibrium 1 / (p.a + p.interiorEquilibrium 1)) *
              p.interiorEquilibrium 2 / (p.a + p.interiorEquilibrium 1) ^ 2) := by ring
      _ = -(fractionalStepWeight α s) ^ 2 *
            (p.a * p.m * p.d * p.interiorEquilibrium 2 /
              (p.a + p.interiorEquilibrium 1) ^ 2) := by rw [heq2]
  rw [interiorCharpolyA2_def, Matrix.principalMinorSum_two_fin_three,
    h12_21, h00, h01, h02, h10, h11, h20, h22]
  field_simp [hp.K_pos.ne', hay_ne]
  ring

/-- Closed-form expression for $A_3 = -\det(J(E^*))$ at $E^*$. -/
theorem interiorCharpolyA3_eq (hp : p.IsPositive) (hR0 : 1 < p.basicReproductionNumber)
    (htheta : p.thetaThreshold < p.theta) (α s : ℝ) :
    interiorCharpolyA3 p α s =
      -((1 + fractionalStepWeight α s *
            (p.m * p.interiorEquilibrium 2 / (p.a + p.interiorEquilibrium 1) ^ 2) *
            (fractionalStepWeight α s * p.a * p.d + p.interiorEquilibrium 1)) *
          (1 - fractionalStepWeight α s * (p.r * p.interiorEquilibrium 0 / p.K)) +
        (fractionalStepWeight α s) ^ 2 *
          (p.interiorEquilibrium 0 * p.interiorEquilibrium 1 *
            (p.r * p.lam / p.K + p.lam ^ 2))) := by
  obtain ⟨hpos, _⟩ := interiorEquilibrium_mem_and_isFixedPt hp hR0 htheta 1 1
  have hay_ne : p.a + p.interiorEquilibrium 1 ≠ 0 := (add_pos hp.a_pos (hpos 1)).ne'
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22, heq2⟩ :=
    interior_jacobian_entries hp hR0 htheta α s
  have h12_21 :
      ecoJacobian p α s p.interiorEquilibrium 1 2 *
        ecoJacobian p α s p.interiorEquilibrium 2 1 =
      -(fractionalStepWeight α s) ^ 2 *
        (p.a * p.m * p.d * p.interiorEquilibrium 2 / (p.a + p.interiorEquilibrium 1) ^ 2) := by
    rw [h12, h21]
    calc (-fractionalStepWeight α s *
            (p.m * p.interiorEquilibrium 1 / (p.a + p.interiorEquilibrium 1))) *
          (fractionalStepWeight α s *
            (p.theta * p.a * p.interiorEquilibrium 2 / (p.a + p.interiorEquilibrium 1) ^ 2))
        = -(fractionalStepWeight α s) ^ 2 *
            (p.a * p.m * (p.theta * p.interiorEquilibrium 1 / (p.a + p.interiorEquilibrium 1)) *
              p.interiorEquilibrium 2 / (p.a + p.interiorEquilibrium 1) ^ 2) := by ring
      _ = -(fractionalStepWeight α s) ^ 2 *
            (p.a * p.m * p.d * p.interiorEquilibrium 2 /
              (p.a + p.interiorEquilibrium 1) ^ 2) := by rw [heq2]
  have hdet_eq :
      (ecoJacobian p α s p.interiorEquilibrium).det =
        ecoJacobian p α s p.interiorEquilibrium 0 0 *
            (ecoJacobian p α s p.interiorEquilibrium 1 1 *
                ecoJacobian p α s p.interiorEquilibrium 2 2 -
              ecoJacobian p α s p.interiorEquilibrium 1 2 *
                ecoJacobian p α s p.interiorEquilibrium 2 1) -
          ecoJacobian p α s p.interiorEquilibrium 0 1 *
            (ecoJacobian p α s p.interiorEquilibrium 1 0 *
                ecoJacobian p α s p.interiorEquilibrium 2 2) := by
    rw [Matrix.det_fin_three, h02, h20]; ring
  rw [interiorCharpolyA3_def, hdet_eq, h12_21, h00, h01, h10, h11, h22]
  field_simp [hp.K_pos.ne', hay_ne]
  ring

/-- Exact identity for $p(1) = 1 + A_1 + A_2 + A_3$ at $E^*$. -/
theorem interiorCharpoly_eval_one_eq (hp : p.IsPositive) (hR0 : 1 < p.basicReproductionNumber)
    (htheta : p.thetaThreshold < p.theta) (α s : ℝ) :
    1 + interiorCharpolyA1 p α s + interiorCharpolyA2 p α s + interiorCharpolyA3 p α s =
      (fractionalStepWeight α s) ^ 3 *
         (p.a * p.d * p.r * p.m * p.interiorEquilibrium 0 * p.interiorEquilibrium 2 /
           (p.K * (p.a + p.interiorEquilibrium 1) ^ 2)) := by
  obtain ⟨hpos, _⟩ := interiorEquilibrium_mem_and_isFixedPt hp hR0 htheta 1 1
  have hay_ne : p.a + p.interiorEquilibrium 1 ≠ 0 := (add_pos hp.a_pos (hpos 1)).ne'
  rw [interiorCharpolyA1_eq hp hR0 htheta α s, interiorCharpolyA2_eq hp hR0 htheta α s,
    interiorCharpolyA3_eq hp hR0 htheta α s]
  field_simp [hp.K_pos.ne', hay_ne]
  ring

/-- For $\alpha > 0$ and $s > 0$, $p(1) = 1 + A_1 + A_2 + A_3 > 0$ at $E^*$. -/
theorem interiorCharpoly_eval_one_pos (hp : p.IsPositive) (hR0 : 1 < p.basicReproductionNumber)
    (htheta : p.thetaThreshold < p.theta) {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    0 < 1 + interiorCharpolyA1 p α s + interiorCharpolyA2 p α s + interiorCharpolyA3 p α s := by
  obtain ⟨hpos, _⟩ := interiorEquilibrium_mem_and_isFixedPt hp hR0 htheta 1 1
  have hx := hpos 0
  have hy := hpos 1
  have hz := hpos 2
  have hay : 0 < p.a + p.interiorEquilibrium 1 := add_pos hp.a_pos hy
  have hw : 0 < fractionalStepWeight α s := fractionalStepWeight_pos hα hs
  have hr_pos := hp.r_pos
  have hK_pos := hp.K_pos
  have ha_pos := hp.a_pos
  have hm_pos := hp.m_pos
  have hd_pos := hp.d_pos
  rw [interiorCharpoly_eval_one_eq hp hR0 htheta α s]
  positivity

/-- Exact identity for $(-1)^3 p(-1) = 1 - A_1 + A_2 - A_3$ at $E^*$. -/
theorem interiorCharpoly_eval_neg_one_eq (hp : p.IsPositive) (hR0 : 1 < p.basicReproductionNumber)
    (htheta : p.thetaThreshold < p.theta) (α s : ℝ) :
    1 - interiorCharpolyA1 p α s + interiorCharpolyA2 p α s - interiorCharpolyA3 p α s =
      4 * (2 - fractionalStepWeight α s * (p.r * p.interiorEquilibrium 0 / p.K)) +
        fractionalStepWeight α s *
          (p.m * p.interiorEquilibrium 2 / (p.a + p.interiorEquilibrium 1) ^ 2) *
          (fractionalStepWeight α s * p.a * p.d + 2 * p.interiorEquilibrium 1) *
          (2 - fractionalStepWeight α s * (p.r * p.interiorEquilibrium 0 / p.K)) +
        (fractionalStepWeight α s) ^ 2 * 2 * p.interiorEquilibrium 0 * p.interiorEquilibrium 1 *
          (p.r * p.lam / p.K + p.lam ^ 2) := by
  obtain ⟨hpos, _⟩ := interiorEquilibrium_mem_and_isFixedPt hp hR0 htheta 1 1
  have hay_ne : p.a + p.interiorEquilibrium 1 ≠ 0 := (add_pos hp.a_pos (hpos 1)).ne'
  rw [interiorCharpolyA1_eq hp hR0 htheta α s, interiorCharpolyA2_eq hp hR0 htheta α s,
    interiorCharpolyA3_eq hp hR0 htheta α s]
  field_simp [hp.K_pos.ne', hay_ne]
  ring

/-- For $\alpha > 0$ and $0 < s < s_8$, $(-1)^3 p(-1) = 1 - A_1 + A_2 - A_3 > 0$ at $E^*$. -/
theorem interiorCharpoly_eval_neg_one_pos (hp : p.IsPositive)
    (hR0 : 1 < p.basicReproductionNumber) (htheta : p.thetaThreshold < p.theta) {α s : ℝ}
    (hα : 0 < α) (hs : 0 < s) (hs8 : s < p.stepBoundS8 α) :
    0 < 1 - interiorCharpolyA1 p α s + interiorCharpolyA2 p α s - interiorCharpolyA3 p α s := by
  obtain ⟨hpos, _⟩ := interiorEquilibrium_mem_and_isFixedPt hp hR0 htheta 1 1
  have hx := hpos 0
  have hy := hpos 1
  have hz := hpos 2
  have hay : 0 < p.a + p.interiorEquilibrium 1 := add_pos hp.a_pos hy
  have hw := fractionalStepWeight_pos hα hs
  have hrxK_pos : 0 < p.r * p.interiorEquilibrium 0 / p.K :=
    div_pos (mul_pos hp.r_pos hx) hp.K_pos
  have hs8_eq : p.stepBoundS8 α =
      (2 * (α * Real.Gamma α) / (p.r * p.interiorEquilibrium 0 / p.K)) ^ (1 / α) := by
    rw [EcoEpidemiologicalParams.stepBoundS8_def]
    congr 1
    field_simp [hp.K_pos.ne']
  have hlt2 : fractionalStepWeight α s * (p.r * p.interiorEquilibrium 0 / p.K) < 2 :=
    (fractionalStepWeight_mul_lt_iff hα hs hrxK_pos two_pos).mpr (hs8_eq ▸ hs8)
  have h2sub : 0 < 2 - fractionalStepWeight α s * (p.r * p.interiorEquilibrium 0 / p.K) := by
    linarith
  rw [interiorCharpoly_eval_neg_one_eq hp hR0 htheta α s]
  have hr_pos := hp.r_pos
  have hK_pos := hp.K_pos
  have ha_pos := hp.a_pos
  have hlam_pos := hp.lam_pos
  have hm_pos := hp.m_pos
  have hd_pos := hp.d_pos
  positivity

/-- **Pointwise Jury stability criterion at $E^*$**: if $0 < \alpha \le 1$, $R_0 > 1$,
$\theta > \theta_1$, $0 < s < s_8$, and `0 < interiorJuryMargin p α s`, then $E^*$ is both a
spectral sink and discrete-time locally asymptotically stable under `ecoDiscreteMap p α s`. -/
theorem interiorEquilibrium_locallyAsymptoticallyStable_of_jury {p : EcoEpidemiologicalParams}
    (hp : p.IsPositive) {α s : ℝ} (hα : α ∈ Ioc 0 1)
    (hR0 : 1 < p.basicReproductionNumber) (htheta : p.thetaThreshold < p.theta)
    (hs : 0 < s) (hs8 : s < p.stepBoundS8 α) (hjury : 0 < interiorJuryMargin p α s) :
    IsEcoSink p α s p.interiorEquilibrium ∧
      IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap p α s) p.interiorEquilibrium := by
  obtain ⟨hpos, hfix⟩ := interiorEquilibrium_mem_and_isFixedPt hp hR0 htheta α s
  have hp1 := interiorCharpoly_eval_one_pos hp hR0 htheta hα.1 hs
  have hpm1 := interiorCharpoly_eval_neg_one_pos hp hR0 htheta hα.1 hs hs8
  rw [interiorJuryMargin_def, sub_pos] at hjury
  have hdisk : (ecoJacobian p α s p.interiorEquilibrium).charpoly.HasRootsInUnitDisk := by
    rw [charpoly_ecoJacobian_interiorEquilibrium,
      Polynomial.hasRootsInUnitDisk_cubic_iff_minimal,
      show |interiorCharpolyA3 p α s * interiorCharpolyA1 p α s - interiorCharpolyA2 p α s| =
          |interiorCharpolyA2 p α s - interiorCharpolyA3 p α s * interiorCharpolyA1 p α s| from
        abs_sub_comm _ _]
    exact ⟨hp1, by linarith, hjury⟩
  have hsink : IsEcoSink p α s p.interiorEquilibrium :=
    isEcoSink_iff_charpoly_hasRootsInUnitDisk.mpr ⟨hfix, hdisk⟩
  have hay : p.a + p.interiorEquilibrium 1 ≠ 0 := (add_pos hp.a_pos (hpos 1)).ne'
  exact ⟨hsink, hsink.isDiscreteLocallyAsymptoticallyStable hay⟩

/-- **Local asymptotic stability of the interior coexistence equilibrium $E^*$**:
if $0 < \alpha \le 1$, $R_0 > 1$, $\theta > \theta_1$, $s_9$ satisfies
`0 < interiorJuryMargin p α s'` for every $s' \in (0, s_9)$, and $0 < s < \min(s_8, s_9)$, then
$E^*$ is both a spectral sink and discrete-time locally asymptotically stable under
`ecoDiscreteMap p α s`. -/
theorem interiorEquilibrium_locallyAsymptoticallyStable {p : EcoEpidemiologicalParams}
    (hp : p.IsPositive) {α s s9 : ℝ} (hα : α ∈ Ioc 0 1)
    (hR0 : 1 < p.basicReproductionNumber) (htheta : p.thetaThreshold < p.theta)
    (hs9 : ∀ s' ∈ Ioo 0 s9, 0 < interiorJuryMargin p α s')
    (hs : s ∈ Ioo 0 (min (p.stepBoundS8 α) s9)) :
    IsEcoSink p α s p.interiorEquilibrium ∧
      IsDiscreteLocallyAsymptoticallyStable (ecoDiscreteMap p α s) p.interiorEquilibrium := by
  have hs_pos : 0 < s := hs.1
  have hs8 : s < p.stepBoundS8 α := hs.2.trans_le (min_le_left _ _)
  have hs_lt_s9 : s < s9 := hs.2.trans_le (min_le_right _ _)
  exact interiorEquilibrium_locallyAsymptoticallyStable_of_jury hp hα hR0 htheta hs_pos hs8
    (hs9 s ⟨hs_pos, hs_lt_s9⟩)

/-! ### 5. Continuous-time Routh–Hurwitz invariants and small-step existence of $s_9 > 0$ -/

/-- First Routh–Hurwitz coefficient $c_1 = \frac{r X^*}{K} - \frac{m Y^* Z^*}{(a + Y^*)^2}$ of the
continuous-time Jacobian at $E^*$. -/
noncomputable def interiorContinuousC1 (p : EcoEpidemiologicalParams) : ℝ :=
  p.r * p.interiorEquilibrium 0 / p.K -
    p.m * p.interiorEquilibrium 1 * p.interiorEquilibrium 2 / (p.a + p.interiorEquilibrium 1) ^ 2

/-- Definitional equality for `Papers.arxiv_2104_06610.interiorContinuousC1`. -/
theorem interiorContinuousC1_def (p : EcoEpidemiologicalParams) :
    interiorContinuousC1 p =
      p.r * p.interiorEquilibrium 0 / p.K -
        p.m * p.interiorEquilibrium 1 * p.interiorEquilibrium 2 /
          (p.a + p.interiorEquilibrium 1) ^ 2 := rfl

/-- Second Routh–Hurwitz coefficient
$c_2 = \frac{amd Z^*}{(a + Y^*)^2} - \frac{rm X^* Y^* Z^*}{K(a + Y^*)^2} +
X^* Y^* \left(\frac{r\lambda}{K} + \lambda^2\right)$ at $E^*$. -/
noncomputable def interiorContinuousC2 (p : EcoEpidemiologicalParams) : ℝ :=
  p.a * p.m * p.d * p.interiorEquilibrium 2 / (p.a + p.interiorEquilibrium 1) ^ 2 -
    p.r * p.m * p.interiorEquilibrium 0 * p.interiorEquilibrium 1 * p.interiorEquilibrium 2 /
      (p.K * (p.a + p.interiorEquilibrium 1) ^ 2) +
    p.interiorEquilibrium 0 * p.interiorEquilibrium 1 * (p.r * p.lam / p.K + p.lam ^ 2)

/-- Definitional equality for `Papers.arxiv_2104_06610.interiorContinuousC2`. -/
theorem interiorContinuousC2_def (p : EcoEpidemiologicalParams) :
    interiorContinuousC2 p =
      p.a * p.m * p.d * p.interiorEquilibrium 2 / (p.a + p.interiorEquilibrium 1) ^ 2 -
        p.r * p.m * p.interiorEquilibrium 0 * p.interiorEquilibrium 1 *
          p.interiorEquilibrium 2 / (p.K * (p.a + p.interiorEquilibrium 1) ^ 2) +
        p.interiorEquilibrium 0 * p.interiorEquilibrium 1 *
          (p.r * p.lam / p.K + p.lam ^ 2) := rfl

/-- Third Routh–Hurwitz coefficient $c_3 = \frac{adrm X^* Z^*}{K(a + Y^*)^2}$ at $E^*$. -/
noncomputable def interiorContinuousC3 (p : EcoEpidemiologicalParams) : ℝ :=
  p.a * p.d * p.r * p.m * p.interiorEquilibrium 0 * p.interiorEquilibrium 2 /
    (p.K * (p.a + p.interiorEquilibrium 1) ^ 2)

/-- Definitional equality for `Papers.arxiv_2104_06610.interiorContinuousC3`. -/
theorem interiorContinuousC3_def (p : EcoEpidemiologicalParams) :
    interiorContinuousC3 p =
      p.a * p.d * p.r * p.m * p.interiorEquilibrium 0 * p.interiorEquilibrium 2 /
        (p.K * (p.a + p.interiorEquilibrium 1) ^ 2) := rfl

/-- **Analytical existence of the Jury step-size threshold $s_9 > 0$**: whenever $R_0 > 1$,
$\theta > \theta_1$, and the continuous-time Routh–Hurwitz conditions $c_1 > 0$ and
$c_1 c_2 - c_3 > 0$ hold at $E^*$, for every fractional order $\alpha > 0$ there exists $s_9 > 0$
such that `0 < interiorJuryMargin p α s` for all $s \in (0, s_9)$. -/
theorem exists_stepBoundS9_of_routhHurwitz (hp : p.IsPositive)
    (hR0 : 1 < p.basicReproductionNumber) (htheta : p.thetaThreshold < p.theta)
    (hc1 : 0 < interiorContinuousC1 p)
    (hrh : 0 < interiorContinuousC1 p * interiorContinuousC2 p - interiorContinuousC3 p)
    {α : ℝ} (hα : 0 < α) :
    ∃ s9 > 0, ∀ s ∈ Ioo 0 s9, 0 < interiorJuryMargin p α s := by
  obtain ⟨hpos, _⟩ := interiorEquilibrium_mem_and_isFixedPt hp hR0 htheta 1 1
  have hay_ne : p.a + p.interiorEquilibrium 1 ≠ 0 := (add_pos hp.a_pos (hpos 1)).ne'
  let c₁ := interiorContinuousC1 p
  let c₂ := interiorContinuousC2 p
  let c₃ := interiorContinuousC3 p
  let P₁ : ℝ → ℝ := fun h ↦
    (c₁ * c₂ - c₃) - (c₂ ^ 2 + c₁ * c₃) * h + 2 * c₂ * c₃ * h ^ 2 - c₃ ^ 2 * h ^ 3
  let P₂ : ℝ → ℝ := fun h ↦
    4 * c₁ - 2 * (c₁ ^ 2 + 2 * c₂) * h + (3 * c₁ * c₂ + 5 * c₃) * h ^ 2 -
      (c₂ ^ 2 + 3 * c₁ * c₃) * h ^ 3 + 2 * c₂ * c₃ * h ^ 4 - c₃ ^ 2 * h ^ 5
  have hP₁_cont : Continuous P₁ := by fun_prop
  have hP₂_cont : Continuous P₂ := by fun_prop
  have hP₁_zero : 0 < P₁ 0 := by simp [P₁, c₁, c₂, c₃, hrh]
  have hP₂_zero : 0 < P₂ 0 := by simp [P₂, c₁]; linarith
  have hev_h : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < P₁ h ∧ 0 < P₂ h :=
    (hP₁_cont.continuousAt.eventually (Ioi_mem_nhds hP₁_zero)).and
      (hP₂_cont.continuousAt.eventually (Ioi_mem_nhds hP₂_zero))
  obtain ⟨h₀, hh₀_pos, hh₀_spec⟩ := Metric.eventually_nhds_iff.mp hev_h
  have hag : 0 < α * Real.Gamma α := mul_pos hα (Real.Gamma_pos_of_pos hα)
  let s9 : ℝ := (h₀ * (α * Real.Gamma α)) ^ (1 / α)
  have hs9_pos : 0 < s9 := Real.rpow_pos_of_pos (mul_pos hh₀_pos hag) (1 / α)
  refine ⟨s9, hs9_pos, fun s hs ↦ ?_⟩
  let h := fractionalStepWeight α s
  have hh_pos : 0 < h := fractionalStepWeight_pos hα hs.1
  have hh_lt : h < h₀ := by
    have h1 := (lt_rpow_one_div_iff hs.1 (mul_pos hh₀_pos hag) hα).mp hs.2
    dsimp only [h]
    rwa [fractionalStepWeight_def, div_lt_iff₀ hag]
  obtain ⟨hP₁_pos, hP₂_pos⟩ :=
    hh₀_spec (by rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]; exact hh_lt)
  have hA1 : interiorCharpolyA1 p α s = -3 + c₁ * h := by
    rw [interiorCharpolyA1_eq hp hR0 htheta α s]
    dsimp only [c₁, h]
    rw [interiorContinuousC1_def]
    ring
  have hA2 : interiorCharpolyA2 p α s = 3 - 2 * c₁ * h + c₂ * h ^ 2 := by
    rw [interiorCharpolyA2_eq hp hR0 htheta α s]
    dsimp only [c₁, c₂, h]
    rw [interiorContinuousC1_def, interiorContinuousC2_def]
    ring
  have hA3 : interiorCharpolyA3 p α s = -1 + c₁ * h - c₂ * h ^ 2 + c₃ * h ^ 3 := by
    rw [interiorCharpolyA3_eq hp hR0 htheta α s]
    dsimp only [c₁, c₂, c₃, h]
    rw [interiorContinuousC1_def, interiorContinuousC2_def, interiorContinuousC3_def]
    field_simp [hp.K_pos.ne', hay_ne]
    ring
  have hid₁ :
      (1 - (interiorCharpolyA3 p α s) ^ 2) -
        (interiorCharpolyA2 p α s - interiorCharpolyA3 p α s * interiorCharpolyA1 p α s) =
        h ^ 3 * P₁ h := by
    rw [hA1, hA2, hA3]
    dsimp only [P₁]
    ring
  have hid₂ :
      (1 - (interiorCharpolyA3 p α s) ^ 2) +
        (interiorCharpolyA2 p α s - interiorCharpolyA3 p α s * interiorCharpolyA1 p α s) =
        h * P₂ h := by
    rw [hA1, hA2, hA3]
    dsimp only [P₂]
    ring
  have hpos₁ : 0 < (1 - (interiorCharpolyA3 p α s) ^ 2) -
      (interiorCharpolyA2 p α s - interiorCharpolyA3 p α s * interiorCharpolyA1 p α s) := by
    rw [hid₁]; exact mul_pos (pow_pos hh_pos 3) hP₁_pos
  have hpos₂ : 0 < (1 - (interiorCharpolyA3 p α s) ^ 2) +
      (interiorCharpolyA2 p α s - interiorCharpolyA3 p α s * interiorCharpolyA1 p α s) := by
    rw [hid₂]; exact mul_pos hh_pos hP₂_pos
  rw [interiorJuryMargin_def, sub_pos]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end InteriorJacobianEntries

end Papers.arxiv_2104_06610

end

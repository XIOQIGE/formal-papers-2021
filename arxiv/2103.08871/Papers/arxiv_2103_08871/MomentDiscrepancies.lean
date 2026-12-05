module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08871.ResolutionAsymptotics

/-!
# Verification of Source Formula Discrepancies on Genuine Carriers

This module provides self-contained, machine-checked counterexamples on genuine matrix, ULA, and
proper complex Gaussian Rician channel carriers (`canonicalScatteringMeasure M N K`) satisfying all
standing assumptions of Dai, Wang, Pan, Zhi, Ren, and Wang (`arXiv:2103.08871v2`), documenting each
discrepancy recorded in `Papers/arxiv_2103_08871/README.md` (`## Formalization Notes`):

1. **Line-1 MRT scaling in Eq. (11)** (`IRS-DAC.tex:315–320`):
   line 1 of Eq. (11) (`IRS-DAC.tex:316`) keeps $\mathbf{w}_k = \mathbf{f}_k / \sqrt{\Gamma}$ in
   the numerator $|\mathbf{f}_k^H \mathbf{w}_k|^2$ while writing $|\mathbf{f}_k^H \mathbf{f}_i|^2$
   instead of $|\mathbf{f}_k^H \mathbf{w}_i|^2$ in the denominator before clearing
   $\Gamma = \mathrm{Tr}(\mathbf{F}^H \mathbf{F})$ on line 320
   (`errata_eq11_line1_mrt_discrepancy`).
2. **Desired-signal fourth-moment polynomial in Eq. (15)** (``,
   `IRS-DAC.tex:363–374`): exact evaluation of
   $\mathbb{E}[\|\mathbf{f}_k\|^4] - E_{\mathrm{paper}}^{(15)} = M \delta_k^2 N^2 (K_k^2 - K_G^2)$
   (`expectation_signal_sub_paperSignalPowerTerm`) and strict disagreement on Section V's
   benchmark parameters (`errata_eq15_signalPower_discrepancy`).
3. **Multi-user interference polynomial and inner product in Eq. (16)** (``,
   `IRS-DAC.tex:376–389`): strict disagreement between $\mathbb{E}[|\mathbf{f}_k^H \mathbf{f}_i|^2]$
   and the printed polynomial (`paperInterferencePowerTerm`), and violation of $k \leftrightarrow i$
   symmetry due to writing $|\psi_k(\mathbf{\Phi})|^2$ in place of $|\psi_i(\mathbf{\Phi})|^2$ on
   line 383 alongside $|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i^H|^2$ on line 385
   (`errata_eq16_interference_discrepancy`).
4. **Cross-user non-independence in Eq. (20) and printed `I_k^{DAC}` in Eq. (17)**
   (``, ``, `IRS-DAC.tex:393–411, 448–459`): strict
   positive covariance $\mathbb{E}[|F_{00}|^2 |F_{01}|^2] > \mathbb{E}[|F_{00}|^2]
   \mathbb{E}[|F_{01}|^2]$ at antenna $m = 0$ due to the shared BS-to-RIS channel $\mathbf{G}$, and
   strict disagreement between $\mathbb{E}[T_r \mathbf{f}_0^H \mathbf{R}_{\mathbf{n}_q \mathbf{n}_q}
   \mathbf{f}_0]$ and the printed Eq. (17) expression
   (`errata_eq17_eq20_dacQuantNoise_discrepancy`).
5. **Combined closed-form rate in Theorem 1, Eq. (14)** (``, `IRS-DAC.tex:342`):
   strict disagreement between `mullenZhangApproxUserRate` (Eq. 19) and `paperClosedFormUserRate`
   (substituting the printed Eqs. (15)–(17) and Eq. (18) into Eq. (14)) on a genuine 2-user Rician
   system under all standing assumptions (`errata_eq14_theorem1_rate_discrepancy`).
6. **Global-best vector comparison in Algorithm 2** (``, `IRS-DAC.tex:616`):
   the printed global-best improvement test $\mathbf{g}^{(t+1)} < \mathbf{g}^{(t)}$ writes a
   componentwise vector inequality instead of the scalar PSO fitness comparison
   $R'(\mathbf{g}^{(t+1)}) < R'(\mathbf{g}^{(t)})$ (equivalently
   $R_{\mathrm{sum}}(\mathbf{g}^{(t+1)}) > R_{\mathrm{sum}}(\mathbf{g}^{(t)})$); on a genuine
   2-user asymmetric Rician system, moving from $\bm{\theta}_0 = (0, 0)$ to
   $\bm{\theta}_1 = (0, \pi)$ strictly decreases `psoFitness` despite
   $\bm{\theta}_0 \le \bm{\theta}_1$ componentwise (`errata_alg2_vectorComparison_discrepancy`).

## Main declarations

* `Papers.arxiv_2103_08871.errata_eq11_line1_mrt_discrepancy`.
* `Papers.arxiv_2103_08871.paperSignalPowerTerm`,
  `Papers.arxiv_2103_08871.expectation_signal_sub_paperSignalPowerTerm`, and
  `Papers.arxiv_2103_08871.errata_eq15_signalPower_discrepancy`.
* `Papers.arxiv_2103_08871.paperInterferencePowerTerm` and
  `Papers.arxiv_2103_08871.errata_eq16_interference_discrepancy`.
* `Papers.arxiv_2103_08871.paperDacNoisePowerTerm` and
  `Papers.arxiv_2103_08871.errata_eq17_eq20_dacQuantNoise_discrepancy`.
* `Papers.arxiv_2103_08871.paperClosedFormSINR`,
  `Papers.arxiv_2103_08871.paperClosedFormUserRate`, and
  `Papers.arxiv_2103_08871.errata_eq14_theorem1_rate_discrepancy`.
* `Papers.arxiv_2103_08871.errata_alg2_vectorComparison_discrepancy`.

## Source correspondence

* Eq. (11) line 1 (`IRS-DAC.tex:315–320`): `errata_eq11_line1_mrt_discrepancy`.
* Eq. (15) (``, `IRS-DAC.tex:363–374`):
  `paperSignalPowerTerm`, `expectation_signal_sub_paperSignalPowerTerm`, and
  `errata_eq15_signalPower_discrepancy`.
* Eq. (16) (``, `IRS-DAC.tex:376–389`):
  `paperInterferencePowerTerm` and `errata_eq16_interference_discrepancy`.
* Eq. (17) (``, `IRS-DAC.tex:393–411`) & Eq. (20) (``,
  `IRS-DAC.tex:448–459`): `paperDacNoisePowerTerm` and
  `errata_eq17_eq20_dacQuantNoise_discrepancy`.
* Theorem 1, Eq. (14) (``, `IRS-DAC.tex:342`):
  `paperClosedFormSINR`, `paperClosedFormUserRate`, and
  `errata_eq14_theorem1_rate_discrepancy`.
* Algorithm 2 (``, `IRS-DAC.tex:616`):
  `errata_alg2_vectorComparison_discrepancy`.

## Formalization notes

See `Papers/arxiv_2103_08871/README.md` (`## Formalization Notes`) for full mathematical context of
each verified discrepancy.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix

/-! ### Helper Evaluations for Aligned Half-Wavelength ULAs -/

private lemma ulaSteeringVec_zero_angle (X : ℕ) (spacingRatio : ℝ) :
    ulaSteeringVec X spacingRatio 0 = fun _ ↦ 1 := by
  ext i
  rw [ulaSteeringVec_apply, Real.sin_zero]
  simp

private lemma effectiveLoSCoeff_aligned_zero (N : ℕ) (spacingRatio : ℝ) :
    effectiveLoSCoeff N spacingRatio 0 0 (fun _ ↦ 0) = (N : ℂ) := by
  rw [effectiveLoSCoeff_eq_sum]
  simp

private lemma ulaSteeringVec_two_half_pi_div_two_zero :
    ulaSteeringVec 2 (1 / 2) (Real.pi / 2) 0 = 1 := by
  simp [ulaSteeringVec_apply]

private lemma ulaSteeringVec_two_half_pi_div_two_one :
    ulaSteeringVec 2 (1 / 2) (Real.pi / 2) 1 = -1 := by
  rw [ulaSteeringVec_apply]
  simp only [Fin.val_one, Nat.cast_one, Real.sin_pi_div_two]
  have hexp : (2 : ℂ) * ↑Real.pi * ↑(1 / 2 : ℝ) * 1 * ↑(1 : ℝ) * Complex.I =
      ↑Real.pi * Complex.I := by
    push_cast
    ring
  rw [hexp, Complex.exp_pi_mul_I]

/-! ### Item 1: Line-1 MRT Scaling Discrepancy in Eq. (11) -/

/-- On a genuine $2 \times 2$ Rician cascaded channel $\mathbf{F} = (\mathbf{H}^H \mathbf{\Phi}
\mathbf{G})^H$ with half-wavelength ULA spacing $d / \lambda = 1 / 2$, positive path losses
$\varepsilon = \beta_k = 25$, positive Rician factors $K_G = K_k = 9 / 16$, unit-modulus RIS phases
$\bm{\theta} = 0 \in [0, 2\pi)^2$, and 1-bit DAC gain $\alpha = \mathrm{aqnmLinearGain}(1)$:
line 1 of Eq. (11) (`IRS-DAC.tex:316`), which retains $\mathbf{w}_k = \mathbf{f}_k / \sqrt{\Gamma}$
in the numerator $|\mathbf{f}_k^H \mathbf{w}_k|^2$ while writing $|\mathbf{f}_k^H \mathbf{f}_i|^2$
instead of $|\mathbf{f}_k^H \mathbf{w}_i|^2$ in the denominator before clearing
$\Gamma = \mathrm{Tr}(\mathbf{F}^H \mathbf{F}) = 1368 \neq 1$, disagrees strictly with
`mrtInstantaneousSINR` (line 2 of Eq. (11), `IRS-DAC.tex:320`). -/
theorem errata_eq11_line1_mrt_discrepancy :
    let H := ricianChannelH (fun _ : Fin 2 ↦ 25) (fun _ : Fin 2 ↦ 9 / 16)
      (losChannelH 2 2 (1 / 2) ![0, Real.pi / 2]) 0
    let Φ := risPhaseMatrix (0 : Fin 2 → ℝ)
    let Gtilde : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun n m ↦ if n = 1 ∧ m = 0 then 1 else 0
    let G := ricianChannelG 25 (9 / 16) (losChannelG 2 2 (1 / 2) 0 0) Gtilde
    let F := cascadedChannelF H Φ G
    let α := aqnmLinearGain 1
    let W := mrtPrecodingMatrix F
    let k : Fin 2 := 1
    let f_k : Fin 2 → ℂ := fun m ↦ F m k
    (α ^ 2 * 1 * ‖star f_k ⬝ᵥ (fun m ↦ W m k)‖ ^ 2) /
        (α ^ 2 * 1 * ∑ i ∈ Finset.univ.erase k, ‖star f_k ⬝ᵥ (fun m ↦ F m i)‖ ^ 2 +
          1 * ‖star f_k ⬝ᵥ 0‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) ≠
      mrtInstantaneousSINR 1 α F 0 1 1 := by
  intro H Φ Gtilde G F α W k f_k
  have hsqrt25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_los : Real.sqrt ((9 / 16 : ℝ) / (9 / 16 + 1)) = 3 / 5 := by
    rw [show (9 / 16 : ℝ) / (9 / 16 + 1) = (3 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt_nlos : Real.sqrt (1 / ((9 / 16 : ℝ) + 1)) = 4 / 5 := by
    rw [show (1 : ℝ) / (9 / 16 + 1) = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hGbar (n m : Fin 2) : losChannelG 2 2 (1 / 2) 0 0 n m = 1 := by
    rw [losChannelG_apply, ulaSteeringVec_zero_angle]
    simp
  have hG00 : G 0 0 = 3 := by
    rw [show G 0 0 = ricianChannelG 25 (9 / 16) (losChannelG 2 2 (1 / 2) 0 0) Gtilde 0 0 from rfl,
      ricianChannelG_apply, hGbar, hsqrt25, hsqrt_los, hsqrt_nlos]
    simp [Gtilde]
    norm_num
  have hG01 : G 0 1 = 3 := by
    rw [show G 0 1 = ricianChannelG 25 (9 / 16) (losChannelG 2 2 (1 / 2) 0 0) Gtilde 0 1 from rfl,
      ricianChannelG_apply, hGbar, hsqrt25, hsqrt_los, hsqrt_nlos]
    simp [Gtilde]
    norm_num
  have hG10 : G 1 0 = 7 := by
    rw [show G 1 0 = ricianChannelG 25 (9 / 16) (losChannelG 2 2 (1 / 2) 0 0) Gtilde 1 0 from rfl,
      ricianChannelG_apply, hGbar, hsqrt25, hsqrt_los, hsqrt_nlos]
    simp [Gtilde]
    norm_num
  have hG11 : G 1 1 = 3 := by
    rw [show G 1 1 = ricianChannelG 25 (9 / 16) (losChannelG 2 2 (1 / 2) 0 0) Gtilde 1 1 from rfl,
      ricianChannelG_apply, hGbar, hsqrt25, hsqrt_los, hsqrt_nlos]
    simp [Gtilde]
    norm_num
  have hH00 : H 0 0 = 3 := by
    rw [show H 0 0 = ricianChannelH (fun _ ↦ 25) (fun _ ↦ 9 / 16)
      (losChannelH 2 2 (1 / 2) ![0, Real.pi / 2]) 0 0 0 from rfl,
      ricianChannelH_apply, ricianUserVecH_apply, hsqrt25, hsqrt_los, hsqrt_nlos]
    simp [losChannelH_apply, losUserVec_apply, ulaSteeringVec_apply]
    norm_num
  have hH10 : H 1 0 = 3 := by
    rw [show H 1 0 = ricianChannelH (fun _ ↦ 25) (fun _ ↦ 9 / 16)
      (losChannelH 2 2 (1 / 2) ![0, Real.pi / 2]) 0 1 0 from rfl,
      ricianChannelH_apply, ricianUserVecH_apply, hsqrt25, hsqrt_los, hsqrt_nlos]
    simp [losChannelH_apply, losUserVec_apply, ulaSteeringVec_apply]
    norm_num
  have hH01 : H 0 1 = 3 := by
    rw [show H 0 1 = ricianChannelH (fun _ ↦ 25) (fun _ ↦ 9 / 16)
      (losChannelH 2 2 (1 / 2) ![0, Real.pi / 2]) 0 0 1 from rfl,
      ricianChannelH_apply, ricianUserVecH_apply, losChannelH_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, losUserVec_apply,
      ulaSteeringVec_two_half_pi_div_two_zero, hsqrt25, hsqrt_los, hsqrt_nlos]
    simp
    norm_num
  have hH11 : H 1 1 = -3 := by
    rw [show H 1 1 = ricianChannelH (fun _ ↦ 25) (fun _ ↦ 9 / 16)
      (losChannelH 2 2 (1 / 2) ![0, Real.pi / 2]) 0 1 1 from rfl,
      ricianChannelH_apply, ricianUserVecH_apply, losChannelH_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, losUserVec_apply,
      ulaSteeringVec_two_half_pi_div_two_one, hsqrt25, hsqrt_los, hsqrt_nlos]
    simp
    norm_num
  have hF00 : F 0 0 = 30 := by
    rw [show F 0 0 = cascadedChannelF H (risPhaseMatrix 0) G 0 0 from rfl,
      cascadedChannelF_risPhaseMatrix_apply, Fin.sum_univ_two]
    simp [hH00, hH10, hG00, hG10]
    norm_num
  have hF10 : F 1 0 = 18 := by
    rw [show F 1 0 = cascadedChannelF H (risPhaseMatrix 0) G 1 0 from rfl,
      cascadedChannelF_risPhaseMatrix_apply, Fin.sum_univ_two]
    simp [hH00, hH10, hG01, hG11]
    norm_num
  have hF01 : F 0 1 = -12 := by
    rw [show F 0 1 = cascadedChannelF H (risPhaseMatrix 0) G 0 1 from rfl,
      cascadedChannelF_risPhaseMatrix_apply, Fin.sum_univ_two]
    simp [hH01, hH11, hG00, hG10]
    norm_num
  have hF11 : F 1 1 = 0 := by
    rw [show F 1 1 = cascadedChannelF H (risPhaseMatrix 0) G 1 1 from rfl,
      cascadedChannelF_risPhaseMatrix_apply, Fin.sum_univ_two]
    simp [hH01, hH11, hG01, hG11]
  have hTr : cascadedGramTrace F = 1368 := by
    rw [cascadedGramTrace_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      hF00, hF01, hF10, hF11]
    norm_num
  have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hnum : ‖star f_k ⬝ᵥ (fun m ↦ W m k)‖ ^ 2 = 20736 / 1368 := by
    dsimp only [f_k, W, k]
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Pi.star_apply, mrtPrecodingMatrix_apply, hF01, hF11, hTr,
      mul_zero, add_zero]
    have hsq : Real.sqrt 1368 ^ 2 = 1368 := Real.sq_sqrt (by norm_num)
    rw [show star (-12 : ℂ) * (((1 / Real.sqrt 1368 : ℝ) : ℂ) * (-12)) =
      ((144 / Real.sqrt 1368 : ℝ) : ℂ) by norm_num; ring,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, hsq]
    norm_num
  have hintf : ‖star f_k ⬝ᵥ (fun m ↦ F m 0)‖ ^ 2 = 129600 := by
    dsimp only [f_k, k]
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Pi.star_apply, hF00, hF10, hF01, hF11, star_zero, zero_mul, add_zero]
    rw [show star (-12 : ℂ) * (30 : ℂ) = (-360 : ℂ) by norm_num]
    norm_num
  have hlhs :
      (α ^ 2 * 1 * ‖star f_k ⬝ᵥ (fun m ↦ W m k)‖ ^ 2) /
          (α ^ 2 * 1 * ∑ i ∈ Finset.univ.erase k, ‖star f_k ⬝ᵥ (fun m ↦ F m i)‖ ^ 2 +
            1 * ‖star f_k ⬝ᵥ 0‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2) =
        (α ^ 2 * (20736 / 1368)) / (α ^ 2 * 129600 + 1) := by
    have herase_k : Finset.univ.erase k = {0} := herase
    rw [herase_k, Finset.sum_singleton, hnum, hintf]
    simp only [dotProduct_zero, norm_zero, norm_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero, one_pow]
    ring
  have hrhs : mrtInstantaneousSINR 1 α F 0 1 1 =
      (α ^ 2 * 20736) / (α ^ 2 * 129600 + 1368) := by
    rw [mrtInstantaneousSINR_def]
    dsimp only
    rw [herase, Finset.sum_singleton]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, hF00, hF01, hF10, hF11, hTr,
      Pi.zero_apply, star_zero, mul_zero, zero_mul, add_zero, norm_zero, norm_one]
    have hn12 : ‖(-12 : ℂ)‖ = 12 := by norm_num
    have hn360 : ‖star (-12 : ℂ) * (30 : ℂ)‖ ^ 2 = 129600 := by
      rw [show star (-12 : ℂ) * (30 : ℂ) = (-360 : ℂ) by norm_num]
      norm_num
    rw [hn12, hn360]
    norm_num
  rw [hlhs, hrhs]
  have hα_val : α = 6366 / 10000 := by
    rw [show α = aqnmLinearGain 1 from rfl, aqnmLinearGain_def, aqnmDistortionFactor_one]
    norm_num
  rw [hα_val]
  norm_num

/-! ### Item 2: Desired-Signal Fourth-Moment Polynomial in Eq. (15) -/

/-- Desired-signal fourth-moment polynomial $E_k^{\mathrm{signal}}$ printed in Eq. (15)
(``, `IRS-DAC.tex:363–374`). -/
def paperSignalPowerTerm (M N : ℕ) (ε β_k K_G K_k spacingRatio φ_r φ_k : ℝ)
    (θ : Fin N → ℝ) : ℝ :=
  let ψ_k := effectiveLoSCoeff N spacingRatio φ_r φ_k θ
  M * deltaFactor ε β_k K_G K_k ^ 2 *
    (M * (K_G * K_k) ^ 2 * ‖ψ_k‖ ^ 4 +
      2 * K_G * K_k * ‖ψ_k‖ ^ 2 *
        (2 * M * N * K_G + M * N * K_k + M * N + 2 * M + N * K_k + N + 2) +
      M * N ^ 2 * (2 * K_G ^ 2 + K_k ^ 2 + 2 * K_G * K_k + 2 * K_G + 2 * K_k + 1) +
      N ^ 2 * (K_G ^ 2 + 2 * K_G * K_k + 2 * K_G + 2 * K_k + 1) +
      M * N * (2 * K_G + 2 * K_k + 1) + N * (2 * K_G + 2 * K_k + 1))

/-- Definitional unfolding of `paperSignalPowerTerm`. -/
theorem paperSignalPowerTerm_def (M N : ℕ) (ε β_k K_G K_k spacingRatio φ_r φ_k : ℝ)
    (θ : Fin N → ℝ) :
    paperSignalPowerTerm M N ε β_k K_G K_k spacingRatio φ_r φ_k θ =
      let ψ_k := effectiveLoSCoeff N spacingRatio φ_r φ_k θ
      M * deltaFactor ε β_k K_G K_k ^ 2 *
        (M * (K_G * K_k) ^ 2 * ‖ψ_k‖ ^ 4 +
          2 * K_G * K_k * ‖ψ_k‖ ^ 2 *
            (2 * M * N * K_G + M * N * K_k + M * N + 2 * M + N * K_k + N + 2) +
          M * N ^ 2 * (2 * K_G ^ 2 + K_k ^ 2 + 2 * K_G * K_k + 2 * K_G + 2 * K_k + 1) +
          N ^ 2 * (K_G ^ 2 + 2 * K_G * K_k + 2 * K_G + 2 * K_k + 1) +
          M * N * (2 * K_G + 2 * K_k + 1) + N * (2 * K_G + 2 * K_k + 1)) := by
  rfl

/-- Exact algebraic difference between the true Rician fourth-moment expectation
$\mathbb{E}[\|\mathbf{f}_k\|^4]$ on `canonicalScatteringMeasure M N K` and
`paperSignalPowerTerm` (`IRS-DAC.tex:370`), equaling $M \delta_k^2 N^2 (K_k^2 - K_G^2)$. -/
theorem expectation_signal_sub_paperSignalPowerTerm
    {M N K : ℕ} {ε : ℝ} {β : Fin K → ℝ} {K_G : ℝ} {K_u : Fin K → ℝ}
    (hε : 0 ≤ ε) (hβ : ∀ j, 0 ≤ β j) (hKG : 0 ≤ K_G) (hKu : ∀ j, 0 ≤ K_u j)
    (spacingRatio φ_r φ_t : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    (∫ ω : CanonicalScatteringSpace M N K,
        (∑ m : Fin M,
          ‖cascadedUserVecF
            (fun n ↦ ricianChannelH β K_u (losChannelH N K spacingRatio φ_u)
              (Matrix.of fun n k ↦ canonicalHtilde ω k n) n k)
            (risPhaseMatrix θ)
            (ricianChannelG ε K_G (losChannelG M N spacingRatio φ_r φ_t)
              (canonicalGtilde ω)) m‖ ^ 2) ^ 2
        ∂canonicalScatteringMeasure M N K) -
      paperSignalPowerTerm M N ε (β k) K_G (K_u k) spacingRatio φ_r (φ_u k) θ =
    M * deltaFactor ε (β k) K_G (K_u k) ^ 2 * N ^ 2 * ((K_u k) ^ 2 - K_G ^ 2) := by
  rw [expectation_norm_pow_four_cascadedUserVecF
    ε β K_G K_u spacingRatio φ_r φ_t φ_u θ
    (hasLaw_canonicalGtildeVec M N K) (hasLaw_canonicalHtilde_apply M N K)
    (indepFun_canonicalGtilde_canonicalHtilde M N K) (iIndepFun_canonicalHtilde M N K)
    hε hβ hKG hKu k]
  dsimp only [paperSignalPowerTerm]
  ring

/-- On Section V's benchmark dimensions and Rician factors ($M = 64, N = 16, K = 6, K_G = 1,
K_k = 10$, half-wavelength ULA spacing $d / \lambda = 1 / 2$, unit path losses, aligned LoS
angles, and $\bm{\theta} = 0 \in [0, 2\pi)^{16}$), the exact fourth moment
$\mathbb{E}[\|\mathbf{f}_0\|^4]$ under `canonicalScatteringMeasure 64 16 6` disagrees strictly
with `paperSignalPowerTerm`. -/
theorem errata_eq15_signalPower_discrepancy :
    let β : Fin 6 → ℝ := fun _ ↦ 1
    let K_u : Fin 6 → ℝ := fun _ ↦ 10
    let φ_u : Fin 6 → ℝ := fun _ ↦ 0
    let θ : Fin 16 → ℝ := fun _ ↦ 0
    (∫ ω : CanonicalScatteringSpace 64 16 6,
        (∑ m : Fin 64,
          ‖cascadedUserVecF
            (fun n ↦ ricianChannelH β K_u (losChannelH 16 6 (1 / 2) φ_u)
              (Matrix.of fun n k ↦ canonicalHtilde ω k n) n 0)
            (risPhaseMatrix θ)
            (ricianChannelG 1 1 (losChannelG 64 16 (1 / 2) 0 0)
              (canonicalGtilde ω)) m‖ ^ 2) ^ 2
        ∂canonicalScatteringMeasure 64 16 6) ≠
      paperSignalPowerTerm 64 16 1 1 1 10 (1 / 2) 0 0 θ := by
  intro β K_u φ_u θ
  have hdiff := expectation_signal_sub_paperSignalPowerTerm
    (M := 64) (N := 16) (K := 6) (ε := 1) (β := β) (K_G := 1) (K_u := K_u)
    zero_le_one (fun _ ↦ zero_le_one) zero_le_one (fun _ ↦ by norm_num [K_u])
    (1 / 2) 0 0 φ_u θ 0
  dsimp only [β, K_u, φ_u] at hdiff
  have hrhs_ne :
      ((64 : ℕ) : ℝ) * deltaFactor 1 1 1 10 ^ 2 * ((16 : ℕ) : ℝ) ^ 2 *
        ((10 : ℝ) ^ 2 - 1 ^ 2) ≠ 0 := by
    rw [deltaFactor_def]
    norm_num
  intro heq
  rw [heq, sub_self] at hdiff
  exact hrhs_ne hdiff.symm

/-! ### Item 3: Multi-User Interference Polynomial and Inner Product in Eq. (16) -/

/-- Multi-user interference polynomial $I_{ki}$ printed in Eq. (16) (``,
`IRS-DAC.tex:376–389`), interpreting $|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i^H|^2$ on line 385
as the well-typed inner product $|\bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i|^2$ and noting that
line 386's $\mathrm{Re}\{\psi_k^H \psi_i \bar{\mathbf{h}}_i^H \bar{\mathbf{h}}_k\}$ equals
$\mathrm{Re}\{\psi_k \psi_i^H \bar{\mathbf{h}}_k^H \bar{\mathbf{h}}_i\}$. -/
def paperInterferencePowerTerm (M N : ℕ) (ε β_k β_i K_G K_k K_i spacingRatio φ_r φ_k φ_i : ℝ)
    (θ : Fin N → ℝ) : ℝ :=
  let ψ_k := effectiveLoSCoeff N spacingRatio φ_r φ_k θ
  let ψ_i := effectiveLoSCoeff N spacingRatio φ_r φ_i θ
  let γ : ℂ := star (losUserVec N spacingRatio φ_k) ⬝ᵥ losUserVec N spacingRatio φ_i
  M * deltaFactor ε β_k K_G K_k * deltaFactor ε β_i K_G K_i *
    (M * K_G ^ 2 * K_k * K_i * ‖ψ_k‖ ^ 2 * ‖ψ_i‖ ^ 2 +
      K_G * K_k * ‖ψ_k‖ ^ 2 * (K_G * M * N + N * K_i + N + 2 * M) +
      K_G * K_i * ‖ψ_k‖ ^ 2 * (K_G * M * N + N * K_k + N + 2 * M) +
      N ^ 2 * (M * K_G ^ 2 + K_G * (K_k + K_i + 2) + (K_k + 1) * (K_i + 1)) +
      M * N * (2 * K_G + K_k + K_i + 1) +
      M * K_k * K_i * ‖γ‖ ^ 2 +
      2 * M * K_G * K_k * K_i * (ψ_k * star ψ_i * γ).re)

/-- Definitional unfolding of `paperInterferencePowerTerm`. -/
theorem paperInterferencePowerTerm_def
    (M N : ℕ) (ε β_k β_i K_G K_k K_i spacingRatio φ_r φ_k φ_i : ℝ) (θ : Fin N → ℝ) :
    paperInterferencePowerTerm M N ε β_k β_i K_G K_k K_i spacingRatio φ_r φ_k φ_i θ =
      let ψ_k := effectiveLoSCoeff N spacingRatio φ_r φ_k θ
      let ψ_i := effectiveLoSCoeff N spacingRatio φ_r φ_i θ
      let γ : ℂ := star (losUserVec N spacingRatio φ_k) ⬝ᵥ losUserVec N spacingRatio φ_i
      M * deltaFactor ε β_k K_G K_k * deltaFactor ε β_i K_G K_i *
        (M * K_G ^ 2 * K_k * K_i * ‖ψ_k‖ ^ 2 * ‖ψ_i‖ ^ 2 +
          K_G * K_k * ‖ψ_k‖ ^ 2 * (K_G * M * N + N * K_i + N + 2 * M) +
          K_G * K_i * ‖ψ_k‖ ^ 2 * (K_G * M * N + N * K_k + N + 2 * M) +
          N ^ 2 * (M * K_G ^ 2 + K_G * (K_k + K_i + 2) + (K_k + 1) * (K_i + 1)) +
          M * N * (2 * K_G + K_k + K_i + 1) +
          M * K_k * K_i * ‖γ‖ ^ 2 +
          2 * M * K_G * K_k * K_i * (ψ_k * star ψ_i * γ).re) := by
  rfl

/-- On a 2-user Rician system ($M = 2, N = 2, K = 2$, half-wavelength ULA spacing
$d / \lambda = 1 / 2$, $\varepsilon = \beta_k = 1$, $K_G = K_k = 1$, $\varphi_0 = 0$,
$\varphi_1 = \pi / 2$, and $\bm{\theta} = 0 \in [0, 2\pi)^2$), `paperInterferencePowerTerm`
disagrees strictly with $\mathbb{E}[|\mathbf{f}_0^H \mathbf{f}_1|^2]$ under
`canonicalScatteringMeasure 2 2 2` and fails user-swap symmetry $I_{01} = I_{10}$. -/
theorem errata_eq16_interference_discrepancy :
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let K_u : Fin 2 → ℝ := fun _ ↦ 1
    let φ_u : Fin 2 → ℝ := ![0, Real.pi / 2]
    let θ : Fin 2 → ℝ := fun _ ↦ 0
    (∫ ω : CanonicalScatteringSpace 2 2 2,
        ‖star (cascadedUserVecF
            (fun n ↦ ricianChannelH β K_u (losChannelH 2 2 (1 / 2) φ_u)
              (Matrix.of fun n k ↦ canonicalHtilde ω k n) n 0)
            (risPhaseMatrix θ)
            (ricianChannelG 1 1 (losChannelG 2 2 (1 / 2) 0 0) (canonicalGtilde ω))) ⬝ᵥ
          cascadedUserVecF
            (fun n ↦ ricianChannelH β K_u (losChannelH 2 2 (1 / 2) φ_u)
              (Matrix.of fun n k ↦ canonicalHtilde ω k n) n 1)
            (risPhaseMatrix θ)
            (ricianChannelG 1 1 (losChannelG 2 2 (1 / 2) 0 0) (canonicalGtilde ω))‖ ^ 2
        ∂canonicalScatteringMeasure 2 2 2) ≠
      paperInterferencePowerTerm 2 2 1 1 1 1 1 1 (1 / 2) 0 0 (Real.pi / 2) θ ∧
    paperInterferencePowerTerm 2 2 1 1 1 1 1 1 (1 / 2) 0 0 (Real.pi / 2) θ ≠
      paperInterferencePowerTerm 2 2 1 1 1 1 1 1 (1 / 2) 0 (Real.pi / 2) 0 θ := by
  intro β K_u φ_u θ
  have hψ0 : effectiveLoSCoeff 2 (1 / 2) 0 0 θ = 2 := by
    simpa [θ] using effectiveLoSCoeff_aligned_zero 2 (1 / 2)
  have hψ1 : effectiveLoSCoeff 2 (1 / 2) 0 (Real.pi / 2) θ = 0 := by
    rw [effectiveLoSCoeff_eq_sum, Fin.sum_univ_two]
    simp only [θ, Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one, Real.sin_zero,
      Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one]
    have h0 : (2 : ℂ) * ↑Real.pi * ↑(1 / 2 : ℝ) * 0 * (1 - 0) * Complex.I -
        0 * Complex.I = 0 := by push_cast; ring
    have h1 : (2 : ℂ) * ↑Real.pi * ↑(1 / 2 : ℝ) * 1 * (1 - 0) * Complex.I -
        0 * Complex.I = ↑Real.pi * Complex.I := by push_cast; ring
    rw [h0, h1, Complex.exp_zero, Complex.exp_pi_mul_I]
    ring
  have hγ01 : star (losUserVec 2 (1 / 2) 0) ⬝ᵥ losUserVec 2 (1 / 2) (Real.pi / 2) = 0 := by
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Pi.star_apply, losUserVec_apply]
    rw [ulaSteeringVec_two_half_pi_div_two_zero, ulaSteeringVec_two_half_pi_div_two_one]
    simp [ulaSteeringVec_apply]
  have hγ10 : star (losUserVec 2 (1 / 2) (Real.pi / 2)) ⬝ᵥ losUserVec 2 (1 / 2) 0 = 0 := by
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Pi.star_apply, losUserVec_apply]
    rw [ulaSteeringVec_two_half_pi_div_two_zero, ulaSteeringVec_two_half_pi_div_two_one]
    simp [ulaSteeringVec_apply]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [expectation_norm_sq_dotProduct_cascadedUserVecF
    1 β 1 K_u (1 / 2) 0 0 φ_u θ
    (hasLaw_canonicalGtildeVec 2 2 2) (hasLaw_canonicalHtilde_apply 2 2 2)
    (indepFun_canonicalGtilde_canonicalHtilde 2 2 2) (iIndepFun_canonicalHtilde 2 2 2)
    zero_le_one (fun _ ↦ zero_le_one) zero_le_one (fun _ ↦ zero_le_one) h10]
  dsimp only [paperInterferencePowerTerm, β, K_u, φ_u]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hψ0, hψ1, hγ01, hγ10, deltaFactor_def, norm_zero]
  have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hn2]
  norm_num

/-! ### Item 4: Cross-User Non-Independence in Eq. (20) and Printed `I_k^{DAC}` in Eq. (17) -/

/-- AQNM quantization-noise formula $I_k^{\mathrm{DAC}}$ printed in Eq. (17)
(``, `IRS-DAC.tex:393–411`), reading unsubscripted $\delta^2$ on line 398
as user $k$'s factor $\delta_k^2$. -/
def paperDacNoisePowerTerm {K : ℕ} (M N : ℕ) (α ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (k : Fin K) : ℝ :=
  let ψ := fun j ↦ effectiveLoSCoeff N spacingRatio φ_r (φ_u j) θ
  α * (1 - α) * M *
    (deltaFactor ε (β k) K_G (K_u k) ^ 2 *
      ((K_G * K_u k * ‖ψ k‖ ^ 2) ^ 2 +
        2 * N ^ 2 * (K_G + K_u k + 1) ^ 2 +
        4 * K_G * K_u k * ‖ψ k‖ ^ 2 * (N * (K_G + K_u k + 1) + 2) +
        2 * N * (2 * K_G + 2 * K_u k + 1)) +
    ∑ i ∈ Finset.univ.erase k,
      deltaFactor ε (β k) K_G (K_u k) * deltaFactor ε (β i) K_G (K_u i) *
        (K_G ^ 2 * K_u k * K_u i * ‖ψ k‖ ^ 2 * ‖ψ i‖ ^ 2 +
          N * K_G * K_u k * ‖ψ k‖ ^ 2 * (K_G + K_u i + 1) +
          N * K_G * K_u i * ‖ψ i‖ ^ 2 * (K_G + K_u k + 1) +
          N ^ 2 * (K_G ^ 2 + K_G * K_u k + K_G * K_u i + K_u k * K_u i +
            2 * K_G + K_u k + K_u i + 1)))

/-- Definitional unfolding of `paperDacNoisePowerTerm`. -/
theorem paperDacNoisePowerTerm_def {K : ℕ} (M N : ℕ) (α ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    paperDacNoisePowerTerm M N α ε β K_G K_u spacingRatio φ_r φ_u θ k =
      let ψ := fun j ↦ effectiveLoSCoeff N spacingRatio φ_r (φ_u j) θ
      α * (1 - α) * M *
        (deltaFactor ε (β k) K_G (K_u k) ^ 2 *
          ((K_G * K_u k * ‖ψ k‖ ^ 2) ^ 2 +
            2 * N ^ 2 * (K_G + K_u k + 1) ^ 2 +
            4 * K_G * K_u k * ‖ψ k‖ ^ 2 * (N * (K_G + K_u k + 1) + 2) +
            2 * N * (2 * K_G + 2 * K_u k + 1)) +
        ∑ i ∈ Finset.univ.erase k,
          deltaFactor ε (β k) K_G (K_u k) * deltaFactor ε (β i) K_G (K_u i) *
            (K_G ^ 2 * K_u k * K_u i * ‖ψ k‖ ^ 2 * ‖ψ i‖ ^ 2 +
              N * K_G * K_u k * ‖ψ k‖ ^ 2 * (K_G + K_u i + 1) +
              N * K_G * K_u i * ‖ψ i‖ ^ 2 * (K_G + K_u k + 1) +
              N ^ 2 * (K_G ^ 2 + K_G * K_u k + K_G * K_u i + K_u k * K_u i +
                2 * K_G + K_u k + K_u i + 1))) := by
  rfl

/-- On a 2-user Rician massive MIMO system ($M = 2, N = 2, K = 2$, half-wavelength ULA spacing
$d / \lambda = 1 / 2$, $\varepsilon = \beta_k = 1$, $K_G = K_k = 1$, aligned LoS angles,
unit-modulus RIS phases $\bm{\theta} = 0 \in [0, 2\pi)^2$, and 1-bit DAC gain
$\alpha = \mathrm{aqnmLinearGain}(1)$) under `canonicalScatteringMeasure 2 2 2`:
1. The cross-user fourth moment $\mathbb{E}[|F_{00}|^2 |F_{01}|^2]$ at antenna $m = 0$ is strictly
   larger than the factored product $\mathbb{E}[|F_{00}|^2]\mathbb{E}[|F_{01}|^2]$ used in
   Eq. (20);
2. The true quantization-noise expectation
   $\mathbb{E}[T_r \mathbf{f}_0^H \mathbf{R}_{\mathbf{n}_q \mathbf{n}_q} \mathbf{f}_0]$ disagrees
   strictly with `paperDacNoisePowerTerm` of Eq. (17). -/
theorem errata_eq17_eq20_dacQuantNoise_discrepancy :
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let K_u : Fin 2 → ℝ := fun _ ↦ 1
    let φ_u : Fin 2 → ℝ := fun _ ↦ 0
    let θ : Fin 2 → ℝ := fun _ ↦ 0
    let α := aqnmLinearGain 1
    let F_ω := fun ω : CanonicalScatteringSpace 2 2 2 ↦
      realizedCascadedF 1 β 1 K_u (1 / 2) 0 0 φ_u θ (canonicalGtilde ω) (canonicalHtilde ω)
    ((∫ ω, ‖F_ω ω 0 0‖ ^ 2 ∂canonicalScatteringMeasure 2 2 2) *
        (∫ ω, ‖F_ω ω 0 1‖ ^ 2 ∂canonicalScatteringMeasure 2 2 2) <
      ∫ ω, ‖F_ω ω 0 0‖ ^ 2 * ‖F_ω ω 0 1‖ ^ 2 ∂canonicalScatteringMeasure 2 2 2) ∧
    ((∫ ω, cascadedGramTrace (F_ω ω) *
        (star (cascadedUserVecF
            (fun n ↦ ricianChannelH β K_u (losChannelH 2 2 (1 / 2) φ_u)
              (Matrix.of fun n k ↦ canonicalHtilde ω k n) n 0)
            (risPhaseMatrix θ)
            (ricianChannelG 1 1 (losChannelG 2 2 (1 / 2) 0 0) (canonicalGtilde ω))) ⬝ᵥ
          (aqnmQuantCov α (mrtPrecodingMatrix (F_ω ω)) *ᵥ
            cascadedUserVecF
              (fun n ↦ ricianChannelH β K_u (losChannelH 2 2 (1 / 2) φ_u)
                (Matrix.of fun n k ↦ canonicalHtilde ω k n) n 0)
              (risPhaseMatrix θ)
              (ricianChannelG 1 1 (losChannelG 2 2 (1 / 2) 0 0) (canonicalGtilde ω)))).re
        ∂canonicalScatteringMeasure 2 2 2) ≠
      paperDacNoisePowerTerm 2 2 α 1 β 1 K_u (1 / 2) 0 φ_u θ 0) := by
  intro β K_u φ_u θ α F_ω
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hψ : effectiveLoSCoeff 2 (1 / 2) 0 0 θ = 2 := by
    simpa [θ] using effectiveLoSCoeff_aligned_zero 2 (1 / 2)
  have hγ : star (losUserVec 2 (1 / 2) 0) ⬝ᵥ losUserVec 2 (1 / 2) 0 = 2 := by
    rw [dotProduct, Fin.sum_univ_two]
    simp [losUserVec_apply, ulaSteeringVec_apply]
    norm_num
  have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  constructor
  · dsimp only [F_ω]
    simp_rw [realizedCascadedF_def]
    rw [expectation_norm_sq_cascadedChannelF_entry
        1 β 1 K_u (1 / 2) 0 0 φ_u θ
        (hasLaw_canonicalGtildeVec 2 2 2) (hasLaw_canonicalHtilde_apply 2 2 2)
        (indepFun_canonicalGtilde_canonicalHtilde 2 2 2) (iIndepFun_canonicalHtilde 2 2 2)
        zero_le_one (fun _ ↦ zero_le_one) zero_le_one (fun _ ↦ zero_le_one) 0 0,
      expectation_norm_sq_cascadedChannelF_entry
        1 β 1 K_u (1 / 2) 0 0 φ_u θ
        (hasLaw_canonicalGtildeVec 2 2 2) (hasLaw_canonicalHtilde_apply 2 2 2)
        (indepFun_canonicalGtilde_canonicalHtilde 2 2 2) (iIndepFun_canonicalHtilde 2 2 2)
        zero_le_one (fun _ ↦ zero_le_one) zero_le_one (fun _ ↦ zero_le_one) 1 0,
      expectation_norm_sq_mul_norm_sq_cascadedChannelF_entry
        1 β 1 K_u (1 / 2) 0 0 φ_u θ
        (hasLaw_canonicalGtildeVec 2 2 2) (hasLaw_canonicalHtilde_apply 2 2 2)
        (indepFun_canonicalGtilde_canonicalHtilde 2 2 2) (iIndepFun_canonicalHtilde 2 2 2)
        zero_le_one (fun _ ↦ zero_le_one) zero_le_one (fun _ ↦ zero_le_one) h10 0]
    dsimp only [β, K_u, φ_u]
    rw [hψ, hγ, hn2, deltaFactor_def]
    simp only [Complex.star_def]
    norm_num
  · dsimp only [F_ω]
    simp_rw [mrtPrecodingMatrix_def, cascadedGramTrace_def, realizedCascadedF_def]
    rw [expectation_aqnmQuantNoise_term
      α 1 β 1 K_u (1 / 2) 0 0 φ_u θ
      (hasLaw_canonicalGtildeVec 2 2 2) (hasLaw_canonicalHtilde_apply 2 2 2)
      (indepFun_canonicalGtilde_canonicalHtilde 2 2 2) (iIndepFun_canonicalHtilde 2 2 2)
      zero_le_one (fun _ ↦ zero_le_one) zero_le_one (fun _ ↦ zero_le_one) 0]
    dsimp only [paperDacNoisePowerTerm, β, K_u, φ_u]
    rw [herase, Finset.sum_singleton, hψ, hγ, hn2, deltaFactor_def]
    have hα : α = 6366 / 10000 := by
      rw [show α = aqnmLinearGain 1 from rfl, aqnmLinearGain_def, aqnmDistortionFactor_one]
      norm_num
    rw [hα]
    simp only [Complex.star_def]
    norm_num

/-! ### Item 5: Combined Closed-Form Rate in Theorem 1, Eq. (14) -/

/-- Printed Theorem 1 effective SINR ratio in Eq. (14) (``, `IRS-DAC.tex:342`),
assembled from `paperSignalPowerTerm` (Eq. 15), `paperInterferencePowerTerm` (Eq. 16),
`paperDacNoisePowerTerm` (Eq. 17), and `awgnNoiseTerm` (Eq. 18). -/
def paperClosedFormSINR {K : ℕ} (M N : ℕ) (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (k : Fin K) : ℝ :=
  (α ^ 2 * P * paperSignalPowerTerm M N ε (β k) K_G (K_u k) spacingRatio φ_r (φ_u k) θ) /
    (α ^ 2 * P * ∑ i ∈ Finset.univ.erase k,
        paperInterferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
          (φ_u k) (φ_u i) θ +
      P * paperDacNoisePowerTerm M N α ε β K_G K_u spacingRatio φ_r φ_u θ k +
      σ_sq * awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ)

/-- Definitional unfolding of `paperClosedFormSINR`. -/
theorem paperClosedFormSINR_def {K : ℕ} (M N : ℕ) (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    paperClosedFormSINR M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k =
      (α ^ 2 * P * paperSignalPowerTerm M N ε (β k) K_G (K_u k) spacingRatio φ_r (φ_u k) θ) /
        (α ^ 2 * P * ∑ i ∈ Finset.univ.erase k,
            paperInterferencePowerTerm M N ε (β k) (β i) K_G (K_u k) (K_u i) spacingRatio φ_r
              (φ_u k) (φ_u i) θ +
          P * paperDacNoisePowerTerm M N α ε β K_G K_u spacingRatio φ_r φ_u θ k +
          σ_sq * awgnNoiseTerm M N ε β K_G K_u spacingRatio φ_r φ_u θ) := by
  rfl

/-- Printed Theorem 1 closed-form downlink achievable rate in Eq. (14) (``,
`IRS-DAC.tex:342`). -/
def paperClosedFormUserRate {K : ℕ} (M N : ℕ) (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ)
    (k : Fin K) : ℝ :=
  Real.logb 2 (1 + paperClosedFormSINR M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k)

/-- Definitional unfolding of `paperClosedFormUserRate`. -/
theorem paperClosedFormUserRate_def {K : ℕ} (M N : ℕ) (P α σ_sq ε : ℝ) (β : Fin K → ℝ) (K_G : ℝ)
    (K_u : Fin K → ℝ) (spacingRatio φ_r : ℝ) (φ_u : Fin K → ℝ) (θ : Fin N → ℝ) (k : Fin K) :
    paperClosedFormUserRate M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k =
      Real.logb 2 (1 + paperClosedFormSINR M N P α σ_sq ε β K_G K_u spacingRatio φ_r φ_u θ k) := by
  rfl

/-- On a genuine 2-user Rician massive MIMO system satisfying all standing assumptions of the
preprint ($M = 2, N = 2, K = 2, P = 1, \sigma^2 = 1, \varepsilon = 1, \beta_k = 1, K_G = 1,
K_k = 1, d / \lambda = 1 / 2, \phi_r = \phi_t = 0, \varphi_0 = 0, \varphi_1 = \pi / 2,
\bm{\theta} = 0 \in [0, 2\pi)^2, b = 1, \alpha = \mathrm{aqnmLinearGain}(1)$), the Mullen--Zhang
expectation-ratio rate `mullenZhangApproxUserRate` (Eq. 19) on `canonicalScatteringMeasure 2 2 2`
disagrees strictly with Theorem 1's printed closed-form rate `paperClosedFormUserRate` (Eq. 14). -/
theorem errata_eq14_theorem1_rate_discrepancy :
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let K_u : Fin 2 → ℝ := fun _ ↦ 1
    let φ_u : Fin 2 → ℝ := ![0, Real.pi / 2]
    let θ : Fin 2 → ℝ := fun _ ↦ 0
    let α := aqnmLinearGain 1
    mullenZhangApproxUserRate (canonicalScatteringMeasure 2 2 2)
        1 α 1 1 β 1 K_u (1 / 2) 0 0 φ_u θ canonicalGtilde canonicalHtilde 0 ≠
      paperClosedFormUserRate 2 2 1 α 1 1 β 1 K_u (1 / 2) 0 φ_u θ 0 := by
  intro β K_u φ_u θ α
  rw [canonical_mullenZhangApproxUserRate_eq_closedFormUserRate
    1 α 1 1 β 1 K_u (1 / 2) 0 0 φ_u θ
    zero_le_one (fun _ ↦ zero_le_one) zero_le_one (fun _ ↦ zero_le_one) 0]
  rw [closedFormUserRate_def, paperClosedFormUserRate_def]
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have hψ0 : effectiveLoSCoeff 2 (1 / 2) 0 0 θ = 2 := by
    simpa [θ] using effectiveLoSCoeff_aligned_zero 2 (1 / 2)
  have hψ1 : effectiveLoSCoeff 2 (1 / 2) 0 (Real.pi / 2) θ = 0 := by
    rw [effectiveLoSCoeff_eq_sum, Fin.sum_univ_two]
    simp only [θ, Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one, Real.sin_zero,
      Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one]
    have h0 : (2 : ℂ) * ↑Real.pi * ↑(1 / 2 : ℝ) * 0 * (1 - 0) * Complex.I -
        0 * Complex.I = 0 := by push_cast; ring
    have h1 : (2 : ℂ) * ↑Real.pi * ↑(1 / 2 : ℝ) * 1 * (1 - 0) * Complex.I -
        0 * Complex.I = ↑Real.pi * Complex.I := by push_cast; ring
    rw [h0, h1, Complex.exp_zero, Complex.exp_pi_mul_I]
    ring
  have hγ01 : star (losUserVec 2 (1 / 2) 0) ⬝ᵥ losUserVec 2 (1 / 2) (Real.pi / 2) = 0 := by
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Pi.star_apply, losUserVec_apply]
    rw [ulaSteeringVec_two_half_pi_div_two_zero, ulaSteeringVec_two_half_pi_div_two_one]
    simp [ulaSteeringVec_apply]
  have hα : α = 6366 / 10000 := by
    rw [show α = aqnmLinearGain 1 from rfl, aqnmLinearGain_def, aqnmDistortionFactor_one]
    norm_num
  have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have htrue :
      1 + closedFormSINR 2 2 1 α 1 1 β 1 K_u (1 / 2) 0 φ_u θ 0 =
        1 + ((6366 / 10000 : ℝ) ^ 2 * (191 / 4)) /
          ((6366 / 10000 : ℝ) ^ 2 * (27 / 2) +
            (6366 / 10000 : ℝ) * (1 - 6366 / 10000) * (157 / 4) + 8) := by
    simp_rw [closedFormSINR_def, signalPowerTerm_def, interferencePowerTerm_def,
      dacNoisePowerTerm_def, dacQuantNoiseCoeff_def, awgnNoiseTerm_def]
    dsimp only [β, K_u, φ_u]
    simp only [herase, Finset.sum_singleton, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hψ0, hψ1, hγ01, hn2, hα, deltaFactor_def]
    norm_num
  have hpaper :
      1 + paperClosedFormSINR 2 2 1 α 1 1 β 1 K_u (1 / 2) 0 φ_u θ 0 =
        1 + ((6366 / 10000 : ℝ) ^ 2 * (191 / 4)) /
          ((6366 / 10000 : ℝ) ^ 2 * (39 / 2) +
            (6366 / 10000 : ℝ) * (1 - 6366 / 10000) * 37 + 8) := by
    rw [paperClosedFormSINR_def, awgnNoiseTerm_def]
    dsimp only [paperSignalPowerTerm, paperInterferencePowerTerm, paperDacNoisePowerTerm]
    dsimp only [β, K_u, φ_u]
    simp only [herase, Finset.sum_singleton, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hψ0, hψ1, hγ01, hn2, hα, deltaFactor_def]
    norm_num
  rw [htrue, hpaper]
  have hlt :
      1 + ((6366 / 10000 : ℝ) ^ 2 * (191 / 4)) /
          ((6366 / 10000 : ℝ) ^ 2 * (39 / 2) +
            (6366 / 10000 : ℝ) * (1 - 6366 / 10000) * 37 + 8) <
        1 + ((6366 / 10000 : ℝ) ^ 2 * (191 / 4)) /
          ((6366 / 10000 : ℝ) ^ 2 * (27 / 2) +
            (6366 / 10000 : ℝ) * (1 - 6366 / 10000) * (157 / 4) + 8) := by
    norm_num
  have hpos :
      0 < 1 + ((6366 / 10000 : ℝ) ^ 2 * (191 / 4)) /
          ((6366 / 10000 : ℝ) ^ 2 * (39 / 2) +
            (6366 / 10000 : ℝ) * (1 - 6366 / 10000) * 37 + 8) := by
    norm_num
  exact (Real.logb_lt_logb one_lt_two hpos hlt).ne'

/-! ### Item 6: Global-Best Vector Comparison in Algorithm 2 -/

/-- On a genuine 2-user Rician massive MIMO system ($M = 2, N = 2, K = 2, P = 1, \sigma^2 = 1,
\varepsilon = 1, \beta = (1, 10), K_G = 1, K_k = 1, d / \lambda = 1 / 2, \phi_r = 0,
\varphi_0 = 0, \varphi_1 = \pi / 2, b = 1, \alpha = \mathrm{aqnmLinearGain}(1)$), moving from
$\bm{\theta}_0 = (0, 0) \in \mathcal{F}_1$ to $\bm{\theta}_1 = (0, \pi) \in \mathcal{F}_1$
strictly improves the PSO fitness $R'(\bm{\theta}_1) < R'(\bm{\theta}_0)$ (equivalently
`closedFormSumRate θ₀ < closedFormSumRate θ₁`), even though $\bm{\theta}_0 \le \bm{\theta}_1$
componentwise and $\neg(\forall n, \bm{\theta}_1(n) < \bm{\theta}_0(n))$, refuting the literal
vector comparison $\mathbf{g}^{(t+1)} < \mathbf{g}^{(t)}$ in Algorithm 2 (`alg:AAP`,
`IRS-DAC.tex:616`). -/
theorem errata_alg2_vectorComparison_discrepancy :
    let β : Fin 2 → ℝ := ![1, 10]
    let K_u : Fin 2 → ℝ := fun _ ↦ 1
    let φ_u : Fin 2 → ℝ := ![0, Real.pi / 2]
    let θ₀ : Fin 2 → ℝ := ![0, 0]
    let θ₁ : Fin 2 → ℝ := ![0, Real.pi]
    let α := aqnmLinearGain 1
    let R_sum := closedFormSumRate 2 2 1 α 1 1 β 1 K_u (1 / 2) 0 φ_u
    θ₀ ∈ continuousPhaseSet 2 ∧ θ₁ ∈ continuousPhaseSet 2 ∧
      psoFitness R_sum θ₁ < psoFitness R_sum θ₀ ∧
      (∀ n : Fin 2, θ₀ n ≤ θ₁ n) ∧ ¬ (∀ n : Fin 2, θ₁ n < θ₀ n) := by
  intro β K_u φ_u θ₀ θ₁ α R_sum
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_continuousPhaseSet_iff, Fin.forall_fin_two]
    simp only [θ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Set.mem_Icc]
    exact ⟨⟨le_rfl, Real.two_pi_pos.le⟩, ⟨le_rfl, Real.two_pi_pos.le⟩⟩
  · rw [mem_continuousPhaseSet_iff, Fin.forall_fin_two]
    simp only [θ₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Set.mem_Icc]
    exact ⟨⟨le_rfl, Real.two_pi_pos.le⟩, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩⟩
  · rw [psoFitness_apply, psoFitness_apply, neg_lt_neg_iff]
    dsimp only [R_sum]
    rw [closedFormSumRate_def, closedFormSumRate_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp_rw [closedFormUserRate_def]
    have herase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    have herase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    have hθ₀_eq : θ₀ = fun _ ↦ 0 := funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    have hψ0_0 : effectiveLoSCoeff 2 (1 / 2) 0 0 θ₀ = 2 := by
      rw [hθ₀_eq, effectiveLoSCoeff_aligned_zero]
      norm_num
    have hψ0_1 : effectiveLoSCoeff 2 (1 / 2) 0 (Real.pi / 2) θ₀ = 0 := by
      have h : effectiveLoSCoeff 2 (1 / 2) 0 (Real.pi / 2) θ₀ =
          1 + Complex.exp (2 * ↑Real.pi * 2⁻¹ * Complex.I) := by
        rw [effectiveLoSCoeff_def, dotProduct, Fin.sum_univ_two]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, θ₀, ulaSteeringVec_zero_angle]
      rw [h, show (2 : ℂ) * ↑Real.pi * 2⁻¹ * Complex.I = ↑Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I]
      norm_num
    have hψ1_0 : effectiveLoSCoeff 2 (1 / 2) 0 0 θ₁ = 0 := by
      rw [effectiveLoSCoeff_def, dotProduct, Fin.sum_univ_two]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, θ₁, ulaSteeringVec_zero_angle,
        Complex.exp_pi_mul_I]
    have hψ1_1 : effectiveLoSCoeff 2 (1 / 2) 0 (Real.pi / 2) θ₁ = 2 := by
      have h : effectiveLoSCoeff 2 (1 / 2) 0 (Real.pi / 2) θ₁ =
          1 + -Complex.exp (2 * ↑Real.pi * 2⁻¹ * Complex.I) := by
        rw [effectiveLoSCoeff_def, dotProduct, Fin.sum_univ_two]
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, θ₁, ulaSteeringVec_zero_angle,
          Complex.exp_pi_mul_I]
      rw [h, show (2 : ℂ) * ↑Real.pi * 2⁻¹ * Complex.I = ↑Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I]
      norm_num
    have hγ01 : star (losUserVec 2 (1 / 2) 0) ⬝ᵥ losUserVec 2 (1 / 2) (Real.pi / 2) = 0 := by
      have h : star (losUserVec 2 (1 / 2) 0) ⬝ᵥ losUserVec 2 (1 / 2) (Real.pi / 2) =
          1 + Complex.exp (2 * ↑Real.pi * 2⁻¹ * Complex.I) := by
        simp [dotProduct, Fin.sum_univ_two]
      rw [h, show (2 : ℂ) * ↑Real.pi * 2⁻¹ * Complex.I = ↑Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I]
      norm_num
    have hγ10 : star (losUserVec 2 (1 / 2) (Real.pi / 2)) ⬝ᵥ losUserVec 2 (1 / 2) 0 = 0 := by
      have h : star (losUserVec 2 (1 / 2) (Real.pi / 2)) ⬝ᵥ losUserVec 2 (1 / 2) 0 =
          1 + (starRingEnd ℂ) (Complex.exp (2 * ↑Real.pi * 2⁻¹ * Complex.I)) := by
        simp [dotProduct, Fin.sum_univ_two]
      rw [h, show (2 : ℂ) * ↑Real.pi * 2⁻¹ * Complex.I = ↑Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I]
      norm_num
    have hα : α = 6366 / 10000 := by
      rw [show α = aqnmLinearGain 1 from rfl, aqnmLinearGain_def, aqnmDistortionFactor_one]
      norm_num
    have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    let a : ℝ := 6366 / 10000
    let r00 : ℝ := 1 + (a ^ 2 * (191 / 4)) / (a ^ 2 * 135 + a * (1 - a) * 127 + 35)
    let r01 : ℝ := 1 + (a ^ 2 * 1775) / (a ^ 2 * 135 + a * (1 - a) * (2495 / 2) + 35)
    let r10 : ℝ := 1 + (a ^ 2 * (71 / 4)) / (a ^ 2 * 135 + a * (1 - a) * 109 + 53)
    let r11 : ℝ := 1 + (a ^ 2 * 4775) / (a ^ 2 * 135 + a * (1 - a) * (6095 / 2) + 53)
    have h00 : 1 + closedFormSINR 2 2 1 α 1 1 β 1 K_u (1 / 2) 0 φ_u θ₀ 0 = r00 := by
      simp_rw [closedFormSINR_def, signalPowerTerm_def, interferencePowerTerm_def,
        dacNoisePowerTerm_def, dacQuantNoiseCoeff_def, awgnNoiseTerm_def, deltaFactor_def]
      dsimp only [β, K_u, φ_u, r00, a]
      simp only [herase0, Finset.sum_singleton, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hψ0_0, hψ0_1, hγ01, hn2, hα]
      norm_num
    have h01 : 1 + closedFormSINR 2 2 1 α 1 1 β 1 K_u (1 / 2) 0 φ_u θ₀ 1 = r01 := by
      simp_rw [closedFormSINR_def, signalPowerTerm_def, interferencePowerTerm_def,
        dacNoisePowerTerm_def, dacQuantNoiseCoeff_def, awgnNoiseTerm_def, deltaFactor_def]
      dsimp only [β, K_u, φ_u, r01, a]
      simp only [herase1, Finset.sum_singleton, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hψ0_0, hψ0_1, hγ10, hn2, hα]
      norm_num
    have h10 : 1 + closedFormSINR 2 2 1 α 1 1 β 1 K_u (1 / 2) 0 φ_u θ₁ 0 = r10 := by
      simp_rw [closedFormSINR_def, signalPowerTerm_def, interferencePowerTerm_def,
        dacNoisePowerTerm_def, dacQuantNoiseCoeff_def, awgnNoiseTerm_def, deltaFactor_def]
      dsimp only [β, K_u, φ_u, r10, a]
      simp only [herase0, Finset.sum_singleton, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hψ1_0, hψ1_1, hγ01, hn2, hα]
      norm_num
    have h11 : 1 + closedFormSINR 2 2 1 α 1 1 β 1 K_u (1 / 2) 0 φ_u θ₁ 1 = r11 := by
      simp_rw [closedFormSINR_def, signalPowerTerm_def, interferencePowerTerm_def,
        dacNoisePowerTerm_def, dacQuantNoiseCoeff_def, awgnNoiseTerm_def, deltaFactor_def]
      dsimp only [β, K_u, φ_u, r11, a]
      simp only [herase1, Finset.sum_singleton, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hψ1_0, hψ1_1, hγ10, hn2, hα]
      norm_num
    have hr00_pos : 0 < r00 := by dsimp only [r00, a]; norm_num
    have hr01_pos : 0 < r01 := by dsimp only [r01, a]; norm_num
    have hr10_pos : 0 < r10 := by dsimp only [r10, a]; norm_num
    have hr11_pos : 0 < r11 := by dsimp only [r11, a]; norm_num
    rw [h00, h01, h10, h11,
      ← Real.logb_mul hr00_pos.ne' hr01_pos.ne',
      ← Real.logb_mul hr10_pos.ne' hr11_pos.ne']
    refine Real.logb_lt_logb one_lt_two (mul_pos hr00_pos hr01_pos) ?_
    dsimp only [r00, r01, r10, r11, a]
    norm_num
  · rw [Fin.forall_fin_two]
    simp only [θ₀, θ₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨le_rfl, Real.pi_pos.le⟩
  · intro h
    have h0 := h 0
    simp only [θ₀, θ₁, Matrix.cons_val_zero] at h0
    exact lt_irrefl 0 h0

end Papers.arxiv_2103_08871

end

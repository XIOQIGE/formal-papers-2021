module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Nezhadmohammad, Mohsen Abedi,
   Mohammad Javad Emadi, Risto Wichman, "SWIPT-Enabled Multiple Access Channel: Effects of
   Decoding Cost and Non-linear EH Model", arXiv:2111.06444 (v1),
   https://arxiv.org/abs/2111.06444, DOI: https://doi.org/10.1109/TCOMM.2021.3121035. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2111_06444.SimultaneousSumRate
public import Papers.arxiv_2111_06444.SicLinearSpecialCase
public import Papers.arxiv_2111_06444.CoopLinearSolution
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# PS-SWIPT Multiple Access Channel: Physical Hardware Benchmarks & Joint Non-Vacuity

This module formalizes Section IV hardware benchmark parameters, the closed-form inverse of
`swiptRectifierDC` on $[0, P_{\max}^{\mathrm{DC}})$, joint non-vacuity for classical simultaneous
decoding and SIC (including asymmetric Branch-1 linear EH), active user-cooperation optimality
beating non-cooperative allocations and simultaneous decoding, and weak inter-user degradation
from Section IV of Pouria Nezhadmohammad, Mohsen Abedi, Mohammad Javad Emadi, and Risto Wichman,
*"SWIPT-Enabled Multiple Access Channel: Effects of Decoding Cost and Non-linear EH Model"*
(`arXiv:2111.06444v1`).

## Main declarations

* `benchmarkQ1` .. `benchmarkC`: Section IV physical hardware and channel parameters.
* `swiptRectifierDCInv`, `swiptRectifierDCInv_swiptRectifierDC`,
  `swiptRectifierDC_swiptRectifierDCInv`: closed-form inverse of `swiptRectifierDC`.
* `swiptSimulBenchmark_nonvacuous`, `sicBenchmark_nonvacuous`: joint non-vacuity of Theorems 1–4,
  Lemma 1, Remark 3, and asymmetric Lemma 3.
* `coopBenchmark_active_optimal_and_outperforms`: active cooperation witnesses ($P_{u1}^*,
  P_{u2}^* > 0$) for `IsCoopP3Optimal` and `IsCoopP4Optimal`, beating simultaneous decoding.
* `coopBenchmark_weak_interuser_classical_outperforms`: weak inter-user regime ($h_u = 10^{-3} <
  0.004$) where classical simultaneous decoding beats every cooperative rate pair.
-/

public noncomputable section

namespace Papers.arxiv_2111_06444

/-! ### Physical Hardware Parameters -/

/-- Non-linear rectifier logistic steepness parameter $q_1 = 1500$. -/
def benchmarkQ1 : ℝ := 1500
theorem benchmarkQ1_def : benchmarkQ1 = 1500 := by rfl
/-- Non-linear rectifier inflection threshold $q_2 = 0.0022$. -/
def benchmarkQ2 : ℝ := 22 / 10000
theorem benchmarkQ2_def : benchmarkQ2 = 22 / 10000 := by rfl
/-- Maximum rectifier DC output power $P_{\max}^{\mathrm{DC}} = 0.024\,\mathrm{W}$. -/
def benchmarkPmaxDC : ℝ := 24 / 1000
theorem benchmarkPmaxDC_def : benchmarkPmaxDC = 24 / 1000 := by rfl
/-- User 1 transmit power budget $P_1 = 0.5\,\mathrm{W}$. -/
def benchmarkP1 : ℝ := 1 / 2
theorem benchmarkP1_def : benchmarkP1 = 1 / 2 := by rfl
/-- User 2 transmit power budget $P_2 = 0.5\,\mathrm{W}$. -/
def benchmarkP2 : ℝ := 1 / 2
theorem benchmarkP2_def : benchmarkP2 = 1 / 2 := by rfl
/-- Distance $d_1 = 3\,\mathrm{m}$ from User 1 to the destination. -/
def benchmarkD1 : ℝ := 3
theorem benchmarkD1_def : benchmarkD1 = 3 := by rfl
/-- Distance $d_2 = 3\,\mathrm{m}$ from User 2 to the destination. -/
def benchmarkD2 : ℝ := 3
theorem benchmarkD2_def : benchmarkD2 = 3 := by rfl
/-- Path-loss propagation exponent $\alpha = 2$. -/
def benchmarkAlpha : ℝ := 2
theorem benchmarkAlpha_def : benchmarkAlpha = 2 := by rfl
/-- User 1-to-destination channel gain $h_1 = 1 / 9$. -/
def benchmarkH1 : ℝ := 1 / 9
theorem benchmarkH1_def : benchmarkH1 = 1 / 9 := by rfl
/-- User 2-to-destination channel gain $h_2 = 1 / 9$. -/
def benchmarkH2 : ℝ := 1 / 9
theorem benchmarkH2_def : benchmarkH2 = 1 / 9 := by rfl
/-- Power-splitting processing noise variance $N_p = 10^{-3}$. -/
def benchmarkNp : ℝ := 1 / 1000
theorem benchmarkNp_def : benchmarkNp = 1 / 1000 := by rfl
/-- Antenna AWGN noise variance $N = 10^{-6}$. -/
def benchmarkN : ℝ := 1 / 1000000
theorem benchmarkN_def : benchmarkN = 1 / 1000000 := by rfl
/-- Decoding cost scale factor $\beta = 10^{-3}$. -/
def benchmarkBeta : ℝ := 1 / 1000
theorem benchmarkBeta_def : benchmarkBeta = 1 / 1000 := by rfl
/-- Cooperative inter-user channel gain $h_u = 0.004$. -/
def benchmarkHu : ℝ := 4 / 1000
theorem benchmarkHu_def : benchmarkHu = 4 / 1000 := by rfl
/-- Cooperative inter-user SNR coefficient $b = h_u^2 / N$. -/
def benchmarkB : ℝ := benchmarkHu ^ 2 / benchmarkN
theorem benchmarkB_def : benchmarkB = benchmarkHu ^ 2 / benchmarkN := by rfl
/-- Cooperative inter-user SNR coefficient $c = h_u^2 / N$. -/
def benchmarkC : ℝ := benchmarkHu ^ 2 / benchmarkN
theorem benchmarkC_def : benchmarkC = benchmarkHu ^ 2 / benchmarkN := by rfl

/-- Path-loss consistency $h_1 = d_1^{-\alpha}$ for User 1. -/
theorem benchmarkH1_eq_rpow : benchmarkH1 = benchmarkD1 ^ (-benchmarkAlpha) := by
  rw [benchmarkH1_def, benchmarkD1_def, benchmarkAlpha_def, Real.rpow_neg (by norm_num)]; norm_num
/-- Path-loss consistency $h_2 = d_2^{-\alpha}$ for User 2. -/
theorem benchmarkH2_eq_rpow : benchmarkH2 = benchmarkD2 ^ (-benchmarkAlpha) := by
  rw [benchmarkH2_def, benchmarkD2_def, benchmarkAlpha_def, Real.rpow_neg (by norm_num)]; norm_num
/-- Evaluation $b = 16$ of the cooperative inter-user SNR coefficient. -/
theorem benchmarkB_eq : benchmarkB = 16 := by
  rw [benchmarkB_def, benchmarkHu_def, benchmarkN_def]; norm_num
/-- Evaluation $c = 16$ of the cooperative inter-user SNR coefficient. -/
theorem benchmarkC_eq : benchmarkC = 16 := by
  rw [benchmarkC_def, benchmarkHu_def, benchmarkN_def]; norm_num
/-- Exact evaluation of $a = h_1^2 P_1 + h_2^2 P_2 + N$ at the physical benchmark parameters. -/
theorem benchmarkTotalPower_eq :
    swiptTotalPower benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN =
      1000081 / 81000000 := by
  rw [swiptTotalPower_def, benchmarkH1_def, benchmarkH2_def, benchmarkP1_def, benchmarkP2_def,
    benchmarkN_def]; norm_num

private lemma benchmark_params_pos :
    0 < benchmarkH1 ∧ 0 < benchmarkH2 ∧ 0 < benchmarkP1 ∧ 0 < benchmarkP2 ∧ 0 ≤ benchmarkN ∧
    0 < benchmarkNp ∧ 0 < benchmarkBeta ∧ 0 < benchmarkQ1 ∧ 0 < benchmarkQ2 ∧
    0 < benchmarkPmaxDC := by
  rw [benchmarkH1_def, benchmarkH2_def, benchmarkP1_def, benchmarkP2_def, benchmarkN_def,
    benchmarkNp_def, benchmarkBeta_def, benchmarkQ1_def, benchmarkQ2_def, benchmarkPmaxDC_def]
  norm_num

/-! ### Closed-Form Inverse of the Non-Linear Rectifier -/

/-- Closed-form inverse $\psi^{\mathrm{DC},-1}(y)$ of `swiptRectifierDC PmaxDC q1 q2` on
$[0, P_{\max}^{\mathrm{DC}})$. -/
def swiptRectifierDCInv (PmaxDC q1 q2 y : ℝ) : ℝ :=
  q2 - (1 / q1) *
    Real.log (PmaxDC / ((1 - swiptTheta q1 q2) * y + PmaxDC * swiptTheta q1 q2) - 1)

theorem swiptRectifierDCInv_def (PmaxDC q1 q2 y : ℝ) :
    swiptRectifierDCInv PmaxDC q1 q2 y = q2 - (1 / q1) *
      Real.log (PmaxDC / ((1 - swiptTheta q1 q2) * y + PmaxDC * swiptTheta q1 q2) - 1) := by rfl

/-- Zero-output value $\psi^{\mathrm{DC},-1}(0) = 0$ when $P_{\max}^{\mathrm{DC}}, q_1 > 0$. -/
theorem swiptRectifierDCInv_zero {PmaxDC q1 q2 : ℝ} (hP : 0 < PmaxDC) (hq1 : 0 < q1) :
    swiptRectifierDCInv PmaxDC q1 q2 0 = 0 := by
  rw [swiptRectifierDCInv_def, mul_zero, zero_add]
  have hθ := swiptTheta_pos q1 q2
  rw [show PmaxDC / (PmaxDC * swiptTheta q1 q2) - 1 = Real.exp (q1 * q2) by
    rw [swiptTheta_def]; field_simp [hP.ne']; ring, Real.log_exp]
  field_simp [hq1.ne']; ring

/-- Left-inverse identity $\psi^{\mathrm{DC},-1}(\psi^{\mathrm{DC}}(P_{\mathrm{in}})) =
P_{\mathrm{in}}$ on $\mathbb{R}$ when $P_{\max}^{\mathrm{DC}}, q_1 > 0$. -/
theorem swiptRectifierDCInv_swiptRectifierDC {PmaxDC q1 q2 Pin : ℝ}
    (hP : 0 < PmaxDC) (hq1 : 0 < q1) :
    swiptRectifierDCInv PmaxDC q1 q2 (swiptRectifierDC PmaxDC q1 q2 Pin) = Pin := by
  rw [swiptRectifierDCInv_def, swiptRectifierDC_def,
    mul_div_cancel₀ _ (one_sub_swiptTheta_pos q1 q2).ne', sub_add_cancel, swiptLogistic_def]
  have hd : 1 + Real.exp (-q1 * (Pin - q2)) ≠ 0 :=
    (by linarith [Real.exp_pos (-q1 * (Pin - q2))] : 0 < 1 + Real.exp (-q1 * (Pin - q2))).ne'
  rw [show PmaxDC / (PmaxDC / (1 + Real.exp (-q1 * (Pin - q2)))) - 1 = Real.exp (-q1 * (Pin - q2))
    by field_simp [hP.ne', hd]; ring, Real.log_exp]
  field_simp [hq1.ne']; ring

/-- Right-inverse identity $\psi^{\mathrm{DC}}(\psi^{\mathrm{DC},-1}(y)) = y$ on
$[0, P_{\max}^{\mathrm{DC}})$ when $P_{\max}^{\mathrm{DC}}, q_1 > 0$. -/
theorem swiptRectifierDC_swiptRectifierDCInv {PmaxDC q1 q2 y : ℝ}
    (hP : 0 < PmaxDC) (hq1 : 0 < q1) (hy : y ∈ Set.Ico 0 PmaxDC) :
    swiptRectifierDC PmaxDC q1 q2 (swiptRectifierDCInv PmaxDC q1 q2 y) = y := by
  let θ := swiptTheta q1 q2; let Z := (1 - θ) * y + PmaxDC * θ
  have h1θ := one_sub_swiptTheta_pos q1 q2
  have hZ0 := add_pos_of_nonneg_of_pos (mul_nonneg h1θ.le hy.1)
    (mul_pos hP (swiptTheta_pos q1 q2))
  have hZ1 : Z < PmaxDC := by dsimp [Z]; nlinarith [hy.2]
  have hexp : Real.exp (-q1 * (swiptRectifierDCInv PmaxDC q1 q2 y - q2)) = PmaxDC / Z - 1 := by
    rw [swiptRectifierDCInv_def, show -q1 * (q2 - (1 / q1) * Real.log (PmaxDC / Z - 1) - q2) =
        Real.log (PmaxDC / Z - 1) by field_simp [hq1.ne']; ring,
      Real.exp_log (sub_pos.mpr ((one_lt_div hZ0).mpr hZ1))]
  rw [swiptRectifierDC_def, show swiptLogistic PmaxDC q1 q2 (swiptRectifierDCInv PmaxDC q1 q2 y) =
    Z by rw [swiptLogistic_def, hexp, add_sub_cancel]; field_simp [hP.ne', hZ0.ne']]
  dsimp [Z, θ]
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (one_sub_swiptTheta_pos q1 q2).ne']

/-- Mutual inverse property `Set.InvOn` between `swiptRectifierDCInv` and `swiptRectifierDC`. -/
theorem swiptRectifierDCInv_invOn {PmaxDC q1 q2 : ℝ} (hP : 0 < PmaxDC) (hq1 : 0 < q1) :
    Set.InvOn (swiptRectifierDCInv PmaxDC q1 q2) (swiptRectifierDC PmaxDC q1 q2)
      (Set.Ici 0) (Set.Ico 0 PmaxDC) :=
  ⟨fun _ _ ↦ swiptRectifierDCInv_swiptRectifierDC hP hq1,
   fun _ hy ↦ swiptRectifierDC_swiptRectifierDCInv hP hq1 hy⟩

/-- Non-negativity of `swiptRectifierDCInv` on $[0, P_{\max}^{\mathrm{DC}})$. -/
theorem swiptRectifierDCInv_nonneg {PmaxDC q1 q2 y : ℝ}
    (hP : 0 < PmaxDC) (hq1 : 0 < q1) (hy : y ∈ Set.Ico 0 PmaxDC) :
    0 ≤ swiptRectifierDCInv PmaxDC q1 q2 y := by
  by_contra hlt
  have h0 := swiptRectifierDC_strictMono hP hq1 q2 (not_le.mp hlt)
  rw [swiptRectifierDC_swiptRectifierDCInv hP hq1 hy, swiptRectifierDC_zero] at h0
  linarith [hy.1]

/-- Strict monotonicity of `swiptRectifierDCInv` on $[0, P_{\max}^{\mathrm{DC}})$. -/
theorem swiptRectifierDCInv_strictMonoOn_Ico {PmaxDC q1 q2 : ℝ} (hP : 0 < PmaxDC) (hq1 : 0 < q1) :
    StrictMonoOn (swiptRectifierDCInv PmaxDC q1 q2) (Set.Ico 0 PmaxDC) := by
  intro y1 hy1 y2 hy2 hlt; by_contra hle
  have hpsi := (swiptRectifierDC_strictMono hP hq1 q2).monotone (not_lt.mp hle)
  rw [swiptRectifierDC_swiptRectifierDCInv hP hq1 hy1,
    swiptRectifierDC_swiptRectifierDCInv hP hq1 hy2] at hpsi; linarith

/-! ### Classical Simultaneous Decoding Benchmark & Joint Non-Vacuity -/

/-- Joint intended-domain non-vacuity on the physical benchmark parameters for classical
simultaneous decoding with `swiptRectifierDC` and `expCost`. -/
theorem swiptSimulBenchmark_nonvacuous :
    let ψ := swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2
    let φ := expCost benchmarkBeta; let φInv := expCostInv benchmarkBeta
    0 < benchmarkH1 ∧ 0 < benchmarkH2 ∧ 0 < benchmarkP1 ∧ 0 < benchmarkP2 ∧ 0 ≤ benchmarkN ∧
    0 < benchmarkNp ∧ 0 < benchmarkBeta ∧ 0 < benchmarkQ1 ∧ 0 < benchmarkQ2 ∧
    0 < benchmarkPmaxDC ∧ (∃ ρ1Star ρ2Star ρcStar R1 R2 R1Opt R2Opt,
      0 < ρ1Star ∧ ρ1Star < ρcStar ∧ 0 < ρ2Star ∧ ρ2Star < ρcStar ∧ ρcStar < 1 ∧
      swiptSimulGamma1 φInv ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
        benchmarkNp ρ1Star = benchmarkNp ∧
      swiptSimulGamma2 φInv ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
        benchmarkNp ρ2Star = benchmarkNp ∧
      swiptSimulGammaC φInv ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
        benchmarkNp ρcStar = benchmarkNp ∧ 0 < R1 ∧ 0 < R2 ∧
      IsSwiptSimulMDRBBranch1 φInv ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
        benchmarkNp ρ1Star ρcStar ((ρ1Star + ρcStar) / 2) R1 R2 ∧
      IsSwiptSimulMDRB φInv ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
        benchmarkNp ((ρ1Star + ρcStar) / 2) R1 R2 ∧
      IsSwiptP1Optimal φInv ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
        benchmarkNp ρcStar R1Opt R2Opt ∧
      IsSwiptSimulMDRBBranch3 benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
        benchmarkNp ρcStar ρcStar R1Opt R2Opt ∧
      R1Opt + R2Opt ≤ φInv (ψ (swiptTotalPower benchmarkH1 benchmarkH2
        benchmarkP1 benchmarkP2 benchmarkN)) ∧
      φ (macRate ((1 - ρcStar) * (swiptTotalPower benchmarkH1 benchmarkH2
          benchmarkP1 benchmarkP2 benchmarkN - benchmarkN) / ((1 - ρcStar) * benchmarkN +
          benchmarkNp))) = ψ (ρcStar * swiptTotalPower benchmarkH1 benchmarkH2 benchmarkP1
          benchmarkP2 benchmarkN) ∧
      (∀ ρ R1' R2', IsSwiptSimulMDRB φInv ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2
          benchmarkN benchmarkNp ρ R1' R2' ↔
        IsSwiptSimulMDRBBranch1 φInv ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
          benchmarkNp ρ1Star ρcStar ρ R1' R2' ∨
        IsSwiptSimulMDRBBranch2 φInv ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
          benchmarkNp ρ2Star ρcStar ρ R1' R2' ∨
        IsSwiptSimulMDRBBranch3 benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
          benchmarkNp ρcStar ρ R1' R2') ∧
      R1Opt + R2Opt = swiptSimulCostBound φInv ψ benchmarkH1 benchmarkH2
        benchmarkP1 benchmarkP2 benchmarkN ρcStar ∧
      R1Opt + R2Opt = swiptSimulSumRateBound benchmarkH1 benchmarkH2
        benchmarkP1 benchmarkP2 benchmarkN benchmarkNp ρcStar) := by
  dsimp only
  rcases benchmark_params_pos with ⟨hh1, hh2, hP1, hP2, hN, hNp, hβ, hq1, hq2, hPmax⟩
  refine ⟨hh1, hh2, hP1, hP2, hN, hNp, hβ, hq1, hq2, hPmax, ?_⟩
  let ψ := swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2
  let φ := expCost benchmarkBeta; let φInv := expCostInv benchmarkBeta
  have hφIc := continuousOn_expCostInv_Ici hβ
  have hψc := continuousOn_swiptRectifierDC_Ici benchmarkPmaxDC benchmarkQ1 benchmarkQ2
  have hφIm := expCostInv_strictMonoOn_Ici hβ
  have hψm := swiptRectifierDC_strictMonoOn_Ici hPmax hq1 benchmarkQ2
  have hφI0 := expCostInv_zero benchmarkBeta
  have hψ0 := swiptRectifierDC_zero benchmarkPmaxDC benchmarkQ1 benchmarkQ2
  rcases existsUnique_swiptSimulGamma1_eq_Np hh1 hh2 hP1 hP2 hN hNp hφIc hψc hφIm hψm hφI0 hψ0
    with ⟨ρ1Star, hρ1o, hG1, _⟩
  rcases existsUnique_swiptSimulGamma2_eq_Np hh1 hP1 hP2.le hN hNp hφIc hψc hφIm hψm hφI0 hψ0
    with ⟨ρ2Star, hρ2o, hG2, _⟩
  rcases swiptP1_optimal_ps_factor_unique (φ := φ) (φInv := φInv) (ψ := ψ) hh1 hP1 hP2.le hN hNp
    hφIc hψc hφIm hψm hφI0 hψ0 (fun _ _ ↦ expCostInv_expCost hβ)
    (fun _ hP ↦ expCost_expCostInv hβ hP) with ⟨ρcStar, hρco, h14, _, ⟨R1Opt, R2Opt, hOpt⟩, _⟩
  have hρ1m := Set.Ioo_subset_Icc_self hρ1o; have hρ2m := Set.Ioo_subset_Icc_self hρ2o
  have hρcm := Set.Ioo_subset_Icc_self hρco
  rcases swiptP1_optimal_constraints_eq hh1 hP1 hP2.le hN hNp hφIc hψc hφIm hψm hφI0 hψ0 hOpt
    with ⟨hCostOpt, hSumOpt⟩
  have hGc := (swiptSimulGammaC_eq_Np_iff hP1.le hP2.le hN hNp hρcm.2).mpr
    (hCostOpt.symm.trans hSumOpt)
  have h1c := swiptSimul_rho1Star_lt_rhocStar hh1 hP1 hP2.le hN hNp hφIm hψm hφI0 hψ0 hρ1m hρcm
    hG1 hGc
  let ρMid := (ρ1Star + ρcStar) / 2
  let R2 := swiptSimulRate2Bound benchmarkH2 benchmarkP2 benchmarkN benchmarkNp ρMid
  let R1 := swiptSimulCostBound φInv ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2
    benchmarkN ρMid - R2
  have hMg := left_lt_add_div_two.mpr h1c; have hMl := add_div_two_lt_right.mpr h1c
  have hMm : ρMid ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ1m.1.trans hMg.le, hMl.le.trans hρcm.2⟩
  have hEq1 := (swiptSimulGamma1_eq_Np_iff hP2.le hN hNp hρ1m.2).mp hG1
  have hr2l := swiptSimulRate2Bound_strictAntiOn_Icc hh2 hP2 hN hNp hρ1m hMm hMg
  have hB1 : IsSwiptSimulMDRBBranch1 φInv ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2
      benchmarkN benchmarkNp ρ1Star ρcStar ρMid R1 R2 :=
    (isSwiptSimulMDRBBranch1_iff ..).mpr ⟨hMg.le, hMl.le, rfl, rfl⟩
  exact ⟨ρ1Star, ρ2Star, ρcStar, R1, R2, R1Opt, R2Opt, hρ1o.1, h1c, hρ2o.1,
    swiptSimul_rho2Star_lt_rhocStar hh1 hh2 hP1 hP2 hN hNp hφIm hψm hφI0 hψ0 hρ2m hρcm hG2 hGc,
    hρco.2, hG1, hG2, hGc, sub_pos.mpr (lt_trans (by rwa [← hEq1] at hr2l)
      (swiptSimulCostBound_strictMonoOn_Icc (h2 := benchmarkH2) hh1 hP1 hP2.le hN hφIm hψm hψ0
        hρ1m hMm hMg)),
    swiptSimulRate2Bound_pos hh2 hP2 hN hNp (hMl.trans hρco.2), hB1,
    isSwiptSimulMDRB_of_branch1 hh1 hh2 hP1 hP2 hN hNp hφIm hψm hψ0 hρ1m hρcm hG1 hGc hB1, hOpt,
    (isSwiptSimulMDRBBranch3_of_isSwiptP1Optimal hh1 hP1 hP2.le hN hNp hφIc hψc hφIm hψm hφI0 hψ0
      hρcm hGc hOpt).1,
    (swiptP1_optimal_eq_gammaC_root_and_sumRate_le hh1 hP1 hP2.le hN hNp hφIc hψc hφIm hψm hφI0
      hψ0 hρcm hGc hOpt).2.2, h14,
    fun ρ R1' R2' ↦ swiptSimul_mdrb_characterization hh1 hh2 hP1 hP2 hN hNp hφIc hψc hφIm hψm
      hφI0 hψ0 hρ1m hρ2m hρcm hG1 hG2 hGc (ρ := ρ) (R1 := R1') (R2 := R2'), hCostOpt, hSumOpt⟩

/-! ### Classical SIC Decoding Benchmark & Asymmetric Linear Instantiation -/

/-- Joint intended-domain non-vacuity for classical SIC decoding on `swiptRectifierDC` and
`swiptRectifierDCInv` with `expCost`, together with an asymmetric $0 < h_2 < h_1$ first-branch
linear-EH global optimality instantiation. -/
theorem sicBenchmark_nonvacuous :
    let ψ := swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2
    let ψInv := swiptRectifierDCInv benchmarkPmaxDC benchmarkQ1 benchmarkQ2
    let φ := expCost benchmarkBeta; let φInv := expCostInv benchmarkBeta
    let a := swiptTotalPower benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
    0 < benchmarkH1 ∧ 0 < benchmarkH2 ∧ 0 < benchmarkP1 ∧ 0 < benchmarkP2 ∧
    0 ≤ benchmarkN ∧ 0 < benchmarkNp ∧ 0 < benchmarkBeta ∧
    (∃ ρc ρ1 ρ2 ρOpt R1Opt R2Opt,
      0 < ρ1 ∧ ρ1 < ρc ∧ 0 < ρ2 ∧ ρ2 < ρc ∧ ρc < 1 ∧
      sicGammaC ψInv φ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
        benchmarkNp ρc = a ∧
      sicGamma1 ψInv φ benchmarkH2 benchmarkP2 benchmarkN benchmarkNp ρ1 = a ∧
      sicGamma2 ψInv φ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
        benchmarkNp ρ2 = a ∧
      IsSicP2Optimal φ ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
        benchmarkNp ρOpt R1Opt R2Opt ∧ 0 < R1Opt + R2Opt ∧
      IsSicMDRB φInv φ ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
        benchmarkNp ρ1 ρ2 ρc ρOpt R1Opt R2Opt ∧
      (∀ ρ R1 R2, IsSicMDRB φInv φ ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
          benchmarkNp ρ1 ρ2 ρc ρ R1 R2 ↔
        IsSicAchievableAt φ ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
          benchmarkNp ρ R1 R2 ∧ φ R1 + φ R2 = ψ (ρ * a) ∧
          (R2 = sicG1 benchmarkH2 benchmarkP2 benchmarkN benchmarkNp (1 - ρ) ∨
           R1 = sicG2 benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
             benchmarkNp (1 - ρ))) ∧
      (∀ x ∈ Set.Icc ρ1 ρc, sicF1 φInv φ ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2
        benchmarkN benchmarkNp x ≤ R1Opt + R2Opt) ∧
      (∀ x ∈ Set.Icc ρ2 ρc, sicF2 φInv φ ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2
        benchmarkN benchmarkNp x ≤ R1Opt + R2Opt) ∧
      ((IsSicMDRBBranch1 φInv φ ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
          benchmarkNp ρ1 ρc ρOpt R1Opt R2Opt ∧ R1Opt + R2Opt = sicF1 φInv φ ψ benchmarkH1
          benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN benchmarkNp ρOpt) ∨
       (IsSicMDRBBranch2 φInv φ ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
          benchmarkNp ρ2 ρc ρOpt R1Opt R2Opt ∧ R1Opt + R2Opt = sicF2 φInv φ ψ benchmarkH1
          benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN benchmarkNp ρOpt))) ∧
    (let h1' : ℝ := 1 / 4; let h2' : ℝ := 1 / 9
     let A := sicLinearA h1' benchmarkP1; let B := sicLinearB h2' benchmarkP2
     let a' := swiptTotalPower h1' h2' benchmarkP1 benchmarkP2 0
     let ρ1' := sicLinearOptimalRho benchmarkBeta 1 a' A B benchmarkNp
     let R1' := sicG2 h1' h2' benchmarkP1 benchmarkP2 0 benchmarkNp (1 - ρ1')
     let R2' := sicG1 h2' benchmarkP2 0 benchmarkNp (1 - ρ1')
     0 < h2' ∧ h2' < h1' ∧
     benchmarkBeta * (A + B) * benchmarkNp < sicLinearDelta benchmarkBeta 1 a' A B benchmarkNp ∧
     0 < ρ1' ∧ ρ1' < 1 ∧ 0 < R1' + R2' ∧
     IsSicAchievableAt (expCost benchmarkBeta) (linearEH 1)
       h1' h2' benchmarkP1 benchmarkP2 0 benchmarkNp ρ1' R1' R2' ∧
     ∀ ρ R1'' R2'', IsSicAchievableAt (expCost benchmarkBeta) (linearEH 1)
         h1' h2' benchmarkP1 benchmarkP2 0 benchmarkNp ρ R1'' R2'' →
       R2'' = sicG1 h2' benchmarkP2 0 benchmarkNp (1 - ρ) → R1'' + R2'' ≤ R1' + R2' ∧
         (R1'' + R2'' = R1' + R2' → ρ = ρ1' ∧ R1'' = R1' ∧ R2'' = R2')) := by
  dsimp only
  rcases benchmark_params_pos with ⟨hh1, hh2, hP1, hP2, hN, hNp, hβ, hq1, _, hPmax⟩
  refine ⟨hh1, hh2, hP1, hP2, hN, hNp, hβ, ?_, ?_⟩
  · let ψ := swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2
    let ψInv := swiptRectifierDCInv benchmarkPmaxDC benchmarkQ1 benchmarkQ2
    let φ := expCost benchmarkBeta; let φInv := expCostInv benchmarkBeta
    let a := swiptTotalPower benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
    have ha_pos : 0 < a := swiptTotalPower_pos hh1 hP1 hP2.le hN
    have hφc : ContinuousOn φ (Set.Ici 0) := (continuous_expCost benchmarkBeta).continuousOn
    have hψc := continuousOn_swiptRectifierDC_Ici benchmarkPmaxDC benchmarkQ1 benchmarkQ2
    have hφm : StrictMonoOn φ (Set.Ici 0) := (expCost_strictMono hβ).strictMonoOn _
    have hψm := swiptRectifierDC_strictMonoOn_Ici hPmax hq1 benchmarkQ2
    have hφ0 := expCost_zero benchmarkBeta
    have hψ0 := swiptRectifierDC_zero benchmarkPmaxDC benchmarkQ1 benchmarkQ2
    have hφInn : ∀ y ≥ 0, 0 ≤ φInv y := fun y hy ↦ by
      rw [show φInv y = expCostInv benchmarkBeta y from rfl, expCostInv_def]
      exact macRate_nonneg (div_nonneg hy hβ.le)
    rcases sic_rho_thresholds_exist_unique hh1 hh2 hP1 hP2 hN hNp hφc hψc hφm hψm hφ0 hψ0
      with ⟨ρc, ρ1, ρ2, hρcm, hρ1m, hρ2m, hρ1l, hρ2l, hρcc, hρ1c, hρ2c, hGam⟩
    rcases hGam ψInv (fun _ _ ↦ swiptRectifierDCInv_swiptRectifierDC hPmax hq1)
      with ⟨hGc, hG1, hG2⟩
    have hρc_eq := (hρcc ρc (Set.Ioo_subset_Icc_self hρcm)).1.mpr rfl
    have hρ1_eq := (hρ1c ρ1 (Set.Ioo_subset_Icc_self hρ1m)).1.mpr rfl
    have hρ2_eq := (hρ2c ρ2 (Set.Ioo_subset_Icc_self hρ2m)).1.mpr rfl
    have h_dom : ∀ x ∈ Set.Icc (0 : ℝ) 1, ψ (x * a) ≤ ψ a := fun x hx ↦
      hψm.monotoneOn (Set.mem_Ici.mpr (mul_nonneg hx.1 ha_pos.le))
        (Set.mem_Ici.mpr ha_pos.le) (mul_le_of_le_one_left ha_pos.le hx.2)
    rcases exists_isSicP2Optimal hh1 hh2 hP1 hP2 hN hNp hφc hψc
        (by rw [show φ 0 = expCost benchmarkBeta 0 from rfl, hφ0, add_zero]; exact hψ0.ge)
      with ⟨ρOpt, R1Opt, R2Opt, hOpt⟩
    have hSum_pos : 0 < R1Opt + R2Opt := by
      let r1 := min (sicG2 benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN benchmarkNp
        (1 - 1 / 2)) (φInv (ψ ((1 / 2 : ℝ) * a)))
      have hg2 : 0 < sicG2 benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN benchmarkNp
          (1 - 1 / 2) := sicG2_pos (h2 := benchmarkH2) hh1 hP1 hP2.le hN hNp (by norm_num)
      have hψp : 0 < ψ ((1 / 2 : ℝ) * a) := by
        simpa [hψ0] using hψm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by positivity))
          (mul_pos (by norm_num) ha_pos)
      have hφIp : 0 < φInv (ψ ((1 / 2 : ℝ) * a)) := by
        rw [show φInv (ψ ((1 / 2 : ℝ) * a)) = expCostInv benchmarkBeta (ψ ((1 / 2 : ℝ) * a))
          from rfl, expCostInv_def]; exact macRate_pos (div_pos hψp hβ)
      have hr1 : 0 < r1 := lt_min hg2 hφIp
      have hAch : IsSicAchievableAt φ ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
          benchmarkNp (1 / 2) r1 0 := by
        rw [isSicAchievableAt_iff]
        refine ⟨by norm_num, by norm_num, hr1.le, le_rfl, min_le_left _ _,
          sicG1_nonneg hP2.le hN hNp (by norm_num), ?_⟩
        rw [show φ 0 = expCost benchmarkBeta 0 from rfl, hφ0, add_zero]
        exact (hφm.monotoneOn (Set.mem_Ici.mpr hr1.le) (Set.mem_Ici.mpr hφIp.le)
          (min_le_right _ _)).trans_eq (expCost_expCostInv hβ hψp.le)
      exact hr1.trans_le (by simpa using ((isSicP2Optimal_iff ..).mp hOpt).2 (1 / 2) r1 0 hAch)
    rcases sicP2_optimal_branch_characterization hh1 hh2 hP1 hP2 hN hNp
      (Set.Ioo_subset_Icc_self hρ1m) (Set.Ioo_subset_Icc_self hρ2m)
      (Set.Ioo_subset_Icc_self hρcm) hφc hψc hφm hψm hφ0 hψ0
      (fun _ _ ↦ expCostInv_expCost hβ) (fun _ hy ↦ expCost_expCostInv hβ hy) hφInn
      hρc_eq hρ1_eq hρ2_eq hOpt with ⟨hF1, hF2, hB⟩
    refine ⟨ρc, ρ1, ρ2, ρOpt, R1Opt, R2Opt, hρ1m.1, hρ1l, hρ2m.1, hρ2l, hρcm.2, hGc, hG1, hG2,
      hOpt, hSum_pos, ?_, ?_, hF1, hF2, ?_⟩
    · rw [isSicMDRB_iff]; rcases hB with ⟨h1, _⟩ | ⟨h2, _⟩ <;> [exact Or.inl h1; exact Or.inr h2]
    · exact fun ρ R1' R2' ↦ (sic_mdrb_characterization_of_gamma_eq hh1 hh2 hP1 hP2 hN hNp hρ1m hρ2m
        hρcm hφc hψc hφm hψm hφ0 hψ0 (fun _ _ ↦ expCostInv_expCost hβ)
        (fun _ hy ↦ expCost_expCostInv hβ hy) hφInn
        (fun _ hv ↦ swiptRectifierDC_swiptRectifierDCInv hPmax hq1
          ⟨hv.1, hv.2.trans_lt (swiptRectifierDC_lt_PmaxDC hPmax)⟩)
        (hρc_eq ▸ h_dom ρc (Set.Ioo_subset_Icc_self hρcm))
        (hρ1_eq ▸ h_dom ρ1 (Set.Ioo_subset_Icc_self hρ1m))
        (hρ2_eq ▸ h_dom ρ2 (Set.Ioo_subset_Icc_self hρ2m)) hGc hG1 hG2).1
    · rcases hB with ⟨h1, hs1, _⟩ | ⟨h2, hs2, _⟩
      · exact Or.inl ⟨h1, hs1⟩
      · exact Or.inr ⟨h2, hs2⟩
  · have hcond : 2 * benchmarkBeta * (sicLinearA (1 / 4) benchmarkP1 * sicLinearB (1 / 9)
        benchmarkP2 - sicLinearB (1 / 9) benchmarkP2 ^ 2 - (sicLinearA (1 / 4) benchmarkP1 +
        sicLinearB (1 / 9) benchmarkP2) * benchmarkNp) < 1 * swiptTotalPower (1 / 4) (1 / 9)
        benchmarkP1 benchmarkP2 0 * (sicLinearB (1 / 9) benchmarkP2 + benchmarkNp) ^ 2 := by
      rw [benchmarkBeta_def, benchmarkP1_def, benchmarkP2_def, benchmarkNp_def, sicLinearA_def,
        sicLinearB_def, swiptTotalPower_def]; norm_num
    have hΔ := sicLinearDelta_gt_beta_mul_C_mul_Np hβ zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 9) hP1 hP2 hNp hcond
    rcases sicLinearOptimal_branch1_global_max hβ zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 9) hP1 hP2 hNp with ⟨hρp, hρ1, hAch1, _, _, hMax⟩
    have hR2 := sicG1_pos (by norm_num : (0 : ℝ) < 1 / 9) hP2 le_rfl hNp (sub_pos.mpr hρ1)
    have hR1 := ((isSicAchievableAt_iff ..).mp hAch1).2.2.1
    exact ⟨by norm_num, by norm_num, hΔ, hρp, hρ1, by linarith, hAch1, hMax hΔ.le⟩

/-! ### User Cooperation vs. Classical Simultaneous Decoding Benchmarks -/

private lemma macRate_le_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ y) :
    macRate x ≤ macRate y := (macRate_le_macRate_iff (by linarith) (by linarith)).mpr h

private lemma macRate_lt_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    macRate x < macRate y := (macRate_lt_macRate_iff (by linarith) (by linarith)).mpr h

private lemma swiptTheta_benchmark_upper : swiptTheta benchmarkQ1 benchmarkQ2 < 1 / 5 := by
  rw [swiptTheta_def, benchmarkQ1_def, benchmarkQ2_def]
  exact inv_lt_of_inv_lt₀ (by norm_num)
    (by linarith [Real.add_one_le_exp (1500 * (22 / 10000 : ℝ))])

private lemma swiptTheta_benchmark_lower :
    (1 + (27182818286 / 10000000000 : ℝ) ^ 3 * (10 / 9 : ℝ) ^ 3)⁻¹ <
      swiptTheta benchmarkQ1 benchmarkQ2 := by
  rw [swiptTheta_def, benchmarkQ1_def, benchmarkQ2_def]
  have h1 : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have h2 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mp
    (by rw [← Real.exp_neg]; norm_num; linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))])
  have hp1 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num : (3 : ℕ) ≠ 0)
  have hp2 := pow_le_pow_left₀ (Real.exp_pos (1 / 10 : ℝ)).le h2 3
  have hexp : Real.exp (1500 * (22 / 10000)) = (Real.exp 1) ^ 3 * (Real.exp (1 / 10)) ^ 3 := by
    rw [show (1500 : ℝ) * (22 / 10000) = (3 : ℕ) * (1 : ℝ) + (3 : ℕ) * (1 / 10 : ℝ) by norm_num,
      Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul]
  have hlt : Real.exp (1500 * (22 / 10000)) <
      (27182818286 / 10000000000 : ℝ) ^ 3 * (10 / 9 : ℝ) ^ 3 := by
    rw [hexp]; exact (mul_lt_mul_of_pos_right hp1 (by positivity)).trans_le
      (mul_le_mul_of_nonneg_left hp2 (by positivity))
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (by linarith)

private lemma swiptRectifierDC_benchmark_lower_of_pin_gt {Pin lowerM expBound : ℝ}
    (hPin : (benchmarkQ2 + expBound / benchmarkQ1) < Pin) (hM : 0 ≤ expBound)
    (hBound : lowerM < ((24 / 1000 : ℝ) / (1 + (1 + expBound)⁻¹) - (24 / 1000) * (1 / 5))) :
    lowerM < swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2 Pin := by
  have hq1 : 0 < benchmarkQ1 := by rw [benchmarkQ1_def]; norm_num
  have harg : expBound < benchmarkQ1 * (Pin - benchmarkQ2) := by
    have := mul_lt_mul_of_pos_left hPin hq1; rw [mul_add, mul_div_cancel₀ _ hq1.ne'] at this
    linarith
  have hexp : Real.exp (-benchmarkQ1 * (Pin - benchmarkQ2)) < (1 + expBound)⁻¹ := by
    rw [show -benchmarkQ1 * (Pin - benchmarkQ2) = -(benchmarkQ1 * (Pin - benchmarkQ2)) by ring,
      Real.exp_neg]
    exact inv_strictAnti₀ (by linarith) (lt_of_lt_of_le (by linarith) (Real.add_one_le_exp _))
  have hL : (24 / 1000 : ℝ) / (1 + (1 + expBound)⁻¹) <
      swiptLogistic benchmarkPmaxDC benchmarkQ1 benchmarkQ2 Pin := by
    rw [swiptLogistic_def, benchmarkPmaxDC_def]
    exact div_lt_div_of_pos_left (by norm_num)
      (by linarith [Real.exp_pos (-benchmarkQ1 * (Pin - benchmarkQ2))]) (by linarith)
  have hθ_lt := swiptTheta_benchmark_upper
  have h1θ := one_sub_swiptTheta_pos benchmarkQ1 benchmarkQ2
  have hPθ : benchmarkPmaxDC * swiptTheta benchmarkQ1 benchmarkQ2 < (24 / 1000) * (1 / 5) := by
    rw [benchmarkPmaxDC_def]; linarith
  have hdiv : (24 / 1000 : ℝ) / 2 ≤ (24 / 1000) / (1 + (1 + expBound)⁻¹) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 + expBound)])
  have hgt : swiptLogistic benchmarkPmaxDC benchmarkQ1 benchmarkQ2 Pin -
      benchmarkPmaxDC * swiptTheta benchmarkQ1 benchmarkQ2 <
      swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2 Pin := by
    rw [swiptRectifierDC_def, lt_div_iff₀ h1θ]; have := swiptTheta_pos benchmarkQ1 benchmarkQ2
    nlinarith
  linarith

private lemma swiptRectifierDC_benchmark_upper_at_critical :
    swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2 ((1675 / 10000 : ℝ) *
      swiptTotalPower benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN) ≤
        10339 / 1000000 := by
  rw [benchmarkTotalPower_eq]
  let Pin : ℝ := (1675 / 10000 : ℝ) * (1000081 / 81000000)
  let t : ℝ := -benchmarkQ1 * (Pin - benchmarkQ2)
  have ht_pos : 0 < t := by dsimp [t, Pin]; rw [benchmarkQ1_def, benchmarkQ2_def]; norm_num
  have ht_lb : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp (-benchmarkQ1 * (Pin - benchmarkQ2)) := by
    simpa [t, Finset.sum_range_succ, Nat.factorial, pow_zero, pow_one, div_eq_mul_inv,
      add_assoc, mul_comm, mul_left_comm, mul_assoc] using Real.sum_le_exp_of_nonneg ht_pos.le 4
  have hPmax : 0 < benchmarkPmaxDC := by rw [benchmarkPmaxDC_def]; norm_num
  have hL_ub : swiptLogistic benchmarkPmaxDC benchmarkQ1 benchmarkQ2 Pin ≤
      benchmarkPmaxDC / (1 + (1 + t + t ^ 2 / 2 + t ^ 3 / 6)) := by
    rw [swiptLogistic_def]; exact div_le_div_of_nonneg_left hPmax.le (by positivity) (by linarith)
  have hθ_lb := swiptTheta_benchmark_lower
  have h1θ := one_sub_swiptTheta_pos benchmarkQ1 benchmarkQ2
  have h_id : swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2 Pin = benchmarkPmaxDC -
      (benchmarkPmaxDC - swiptLogistic benchmarkPmaxDC benchmarkQ1 benchmarkQ2 Pin) /
        (1 - swiptTheta benchmarkQ1 benchmarkQ2) := by
    rw [swiptRectifierDC_def]; field_simp [h1θ.ne']; ring
  have h_frac : (benchmarkPmaxDC - benchmarkPmaxDC / (1 + (1 + t + t ^ 2 / 2 + t ^ 3 / 6))) /
      (1 - (1 + (27182818286 / 10000000000 : ℝ) ^ 3 * (10 / 9 : ℝ) ^ 3)⁻¹) ≤
      (benchmarkPmaxDC - swiptLogistic benchmarkPmaxDC benchmarkQ1 benchmarkQ2 Pin) /
        (1 - swiptTheta benchmarkQ1 benchmarkQ2) :=
    div_le_div₀ (sub_nonneg.mpr (swiptLogistic_lt_PmaxDC hPmax).le) (by linarith) h1θ
      (by linarith)
  have h_num : benchmarkPmaxDC -
      (benchmarkPmaxDC - benchmarkPmaxDC / (1 + (1 + t + t ^ 2 / 2 + t ^ 3 / 6))) /
        (1 - (1 + (27182818286 / 10000000000 : ℝ) ^ 3 * (10 / 9 : ℝ) ^ 3)⁻¹) ≤
      10339 / 1000000 := by
    dsimp [t, Pin]; rw [benchmarkPmaxDC_def, benchmarkQ1_def, benchmarkQ2_def]; norm_num
  rw [h_id]; linarith

private lemma benchmark_id_rate_le {ρ S U : ℝ} (B : ℝ) (hρ1 : ρ ≤ 1) (hS0 : 0 ≤ S) (hSU : S ≤ U)
    (hB0 : 0 ≤ B) (hU : (1 - ρ) * U / benchmarkNp ≤ B) :
    macRate ((1 - ρ) * S / ((1 - ρ) * benchmarkN + benchmarkNp)) ≤ macRate B := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  have hNp : 0 < benchmarkNp := by rw [benchmarkNp_def]; norm_num
  have hN : 0 ≤ benchmarkN := by rw [benchmarkN_def]; norm_num
  have hsnr : (1 - ρ) * S / ((1 - ρ) * benchmarkN + benchmarkNp) ≤ (1 - ρ) * U / benchmarkNp :=
    div_le_div_of_nonneg_left (mul_nonneg h1ρ (hS0.trans hSU)) hNp (by nlinarith) |>.trans'
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hSU h1ρ) (by positivity))
  exact macRate_le_of_nonneg (div_nonneg (mul_nonneg h1ρ hS0) (by positivity)) hB0 (hsnr.trans hU)

/-- Upper bound $R_1 + R_2 \le g(1000 / 81)$ on every classical simultaneous decoding tuple at
the physical benchmark parameters. -/
theorem swiptSimul_benchmark_sumRate_le_of_id {φInv ψ : ℝ → ℝ} {ρ R1 R2 : ℝ}
    (hAch : IsSwiptSimulAchievableAt φInv ψ benchmarkH1 benchmarkH2
      benchmarkP1 benchmarkP2 benchmarkN benchmarkNp ρ R1 R2) :
    R1 + R2 ≤ macRate (1000 / 81) := by
  rcases benchmark_params_pos with ⟨hh1, _, hP1, hP2, hN, hNp, _⟩
  rcases (isSwiptSimulAchievableAt_iff ..).mp hAch with ⟨hρ0, hρ1, _, _, _, _, hSum, _⟩
  have hle0 := (swiptSimulSumRateBound_strictAntiOn_Icc (h2 := benchmarkH2)
    hh1 hP1 hP2.le hN hNp).antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨hρ0, hρ1⟩ hρ0
  have hbound : swiptSimulSumRateBound benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
      benchmarkNp 0 ≤ macRate (1000 / 81) := by
    rw [swiptSimulSumRateBound_def, swiptIdRate_def, benchmarkH1_def, benchmarkH2_def,
      benchmarkP1_def, benchmarkP2_def, benchmarkN_def, benchmarkNp_def]
    exact macRate_le_of_nonneg (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Sharp upper bound $R_1 + R_2 \le g(500 / 81 + 1 / 2000)$ on every classical simultaneous
decoding tuple under `linearEH 1` and `expCostInv benchmarkBeta`. -/
theorem swiptSimul_benchmark_linearEH_sumRate_le {ρ R1 R2 : ℝ}
    (hAch : IsSwiptSimulAchievableAt (expCostInv benchmarkBeta) (linearEH 1)
      benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN benchmarkNp ρ R1 R2) :
    R1 + R2 ≤ macRate (500 / 81 + 1 / 2000) := by
  rcases (isSwiptSimulAchievableAt_iff ..).mp hAch with ⟨hρ0, hρ1, _, _, _, _, hSum, hCost⟩
  rcases le_or_gt ρ (1 / 2 : ℝ) with hle | hgt
  · have hcost : swiptSimulCostBound (expCostInv benchmarkBeta) (linearEH 1) benchmarkH1
        benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN ρ ≤ macRate (500 / 81 + 1 / 2000) := by
      rw [swiptSimulCostBound_def, expCostInv_def, swiptHarvestedPower_def, linearEH_def,
        benchmarkTotalPower_eq, benchmarkBeta_def]
      exact macRate_le_of_nonneg (by positivity) (by norm_num) (by nlinarith)
    linarith
  · rcases benchmark_params_pos with ⟨hh1, _, hP1, hP2, hN, hNp, _⟩
    have hsum := (swiptSimulSumRateBound_strictAntiOn_Icc (h2 := benchmarkH2)
      hh1 hP1 hP2.le hN hNp).antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hρ0, hρ1⟩ hgt.le
    have hbound : swiptSimulSumRateBound benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2
        benchmarkN benchmarkNp (1 / 2) ≤ macRate (500 / 81 + 1 / 2000) := by
      rw [swiptSimulSumRateBound_def, swiptIdRate_def, benchmarkH1_def, benchmarkH2_def,
        benchmarkP1_def, benchmarkP2_def, benchmarkN_def, benchmarkNp_def]
      exact macRate_le_of_nonneg (by norm_num) (by norm_num) (by norm_num)
    linarith

/-- Sharp upper bound $R_1 + R_2 \le g(10339 / 1000)$ on every classical simultaneous decoding
tuple under `swiptRectifierDC` and `expCostInv benchmarkBeta`. -/
theorem swiptSimul_benchmark_rectifier_sumRate_le {ρ R1 R2 : ℝ}
    (hAch : IsSwiptSimulAchievableAt (expCostInv benchmarkBeta)
      (swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2)
      benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN benchmarkNp ρ R1 R2) :
    R1 + R2 ≤ macRate (10339 / 1000) := by
  rcases benchmark_params_pos with ⟨hh1, _, hP1, hP2, hN, hNp, hβ, hq1, _, hPmax⟩
  rcases (isSwiptSimulAchievableAt_iff ..).mp hAch with ⟨hρ0, hρ1, _, _, _, _, hSum, hCost⟩
  rcases le_or_gt ρ (1675 / 10000 : ℝ) with hle | hgt
  · have hcost_le := (swiptSimulCostBound_strictMonoOn_Icc (h2 := benchmarkH2) hh1 hP1 hP2.le hN
      (expCostInv_strictMonoOn_Ici hβ) (swiptRectifierDC_strictMonoOn_Ici hPmax hq1 benchmarkQ2)
      (swiptRectifierDC_zero benchmarkPmaxDC benchmarkQ1 benchmarkQ2)).monotoneOn
      ⟨hρ0, hρ1⟩ ⟨by norm_num, by norm_num⟩ hle
    have hψ_ub := swiptRectifierDC_benchmark_upper_at_critical
    have hψ_nn : 0 ≤ swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2 ((1675 / 10000 : ℝ) *
        swiptTotalPower benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN) :=
      swiptRectifierDC_nonneg hPmax.le hq1.le
        (mul_nonneg (by norm_num) (swiptTotalPower_nonneg hP1.le hP2.le hN))
    have hbound : swiptSimulCostBound (expCostInv benchmarkBeta)
        (swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2) benchmarkH1 benchmarkH2
        benchmarkP1 benchmarkP2 benchmarkN (1675 / 10000) ≤ macRate (10339 / 1000) := by
      rw [swiptSimulCostBound_def, expCostInv_def, swiptHarvestedPower_def]
      refine macRate_le_of_nonneg (div_nonneg hψ_nn hβ.le) (by norm_num) ?_
      rw [benchmarkBeta_def] at *; linarith
    linarith
  · have hsum := (swiptSimulSumRateBound_strictAntiOn_Icc (h2 := benchmarkH2)
      hh1 hP1 hP2.le hN hNp).antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hρ0, hρ1⟩ hgt.le
    have hbound : swiptSimulSumRateBound benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2
        benchmarkN benchmarkNp (1675 / 10000) ≤ macRate (10339 / 1000) := by
      rw [swiptSimulSumRateBound_def, swiptIdRate_def, benchmarkH1_def, benchmarkH2_def,
        benchmarkP1_def, benchmarkP2_def, benchmarkN_def, benchmarkNp_def]
      exact macRate_le_of_nonneg (by norm_num) (by norm_num) (by norm_num)
    linarith

/-- Upper bound $g(b P_{12}) + g(c P_{21}) \le g(1000 / 81)$ for every non-cooperative
allocation ($P_{u1} = 0$ or $P_{u2} = 0$) feasible under `swiptRectifierDC`. -/
theorem coopP3_benchmark_noncoop_sumRate_le {ρ P12 P21 Pu1 Pu2 : ℝ}
    (hFeas : IsCoopP3Feasible (expCostInv benchmarkBeta) (expCost benchmarkBeta)
      (expCost benchmarkBeta) (swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2)
      benchmarkH1 benchmarkH2 benchmarkB benchmarkC benchmarkN benchmarkNp
      benchmarkP1 benchmarkP2 ρ P12 P21 Pu1 Pu2)
    (hNonCoop : Pu1 = 0 ∨ Pu2 = 0) :
    coopWeightedObj 1 1 benchmarkB benchmarkC P12 P21 ≤ macRate (1000 / 81) := by
  rcases (isCoopP3Feasible_iff ..).mp hFeas with
    ⟨_, hρ1, hP12, hP21, _, _, h35, h36, _, h38⟩
  have hB := benchmarkB_eq; have hC := benchmarkC_eq
  have hφ1 : 0 ≤ expCost benchmarkBeta (macRate (benchmarkC * P21)) := by
    rw [expCost_macRate (by rw [hC]; linarith), benchmarkBeta_def, hC]; positivity
  have hφ2 : 0 ≤ expCost benchmarkBeta (macRate (benchmarkB * P12)) := by
    rw [expCost_macRate (by rw [hB]; linarith), benchmarkBeta_def, hB]; positivity
  have hP12s : P12 + Pu1 ≤ 1 / 2 := by rw [benchmarkP1_def] at h35; linarith
  have hP21s : P21 + Pu2 ≤ 1 / 2 := by rw [benchmarkP2_def] at h36; linarith
  have hsq : Real.sqrt (Pu1 * Pu2) = 0 := by rcases hNonCoop with rfl | rfl <;> simp
  have hS_le : coopSignalPower benchmarkH1 benchmarkH2 P12 P21 Pu1 Pu2 ≤ 1 / 81 := by
    rw [coopSignalPower_def, hsq, benchmarkH1_def, benchmarkH2_def]; nlinarith
  have hS_nn : 0 ≤ coopSignalPower benchmarkH1 benchmarkH2 P12 P21 Pu1 Pu2 := by
    rw [coopSignalPower_def, hsq, benchmarkH1_def, benchmarkH2_def]; positivity
  have hr := benchmark_id_rate_le (1000 / 81) hρ1 hS_nn hS_le (by norm_num)
    (by rw [benchmarkNp_def]; nlinarith)
  rw [coopWeightedObj_def, one_mul, one_mul]; linarith

/-- Sharp upper bound $g(b P_{12}) + g(c P_{21}) \le g(500 / 81 + 1 / 2000)$ for every
non-cooperative allocation ($P_{u1} = 0$ or $P_{u2} = 0$) feasible under `IsCoopP4Feasible` with
$\eta = 1$. -/
theorem coopP4_benchmark_noncoop_sumRate_le {ρ P12 P21 Pu1 Pu2 : ℝ}
    (hFeas : IsCoopP4Feasible benchmarkBeta 1 benchmarkH1 benchmarkH2
      benchmarkB benchmarkC benchmarkN benchmarkNp benchmarkP1 benchmarkP2 ρ P12 P21 Pu1 Pu2)
    (hNonCoop : Pu1 = 0 ∨ Pu2 = 0) :
    coopWeightedObj 1 1 benchmarkB benchmarkC P12 P21 ≤ macRate (500 / 81 + 1 / 2000) := by
  rcases (isCoopP4Feasible_iff ..).mp hFeas with ⟨_, hρ1, hP12, hP21, _, _, h40, h41, h42, h43⟩
  have hB := benchmarkB_eq; have hC := benchmarkC_eq
  have hP12s : P12 + Pu1 ≤ 1 / 2 := by
    rw [benchmarkP1_def, benchmarkBeta_def, hC] at h40; linarith
  have hP21s : P21 + Pu2 ≤ 1 / 2 := by
    rw [benchmarkP2_def, benchmarkBeta_def, hB] at h41; linarith
  have hsq : Real.sqrt (Pu1 * Pu2) = 0 := by rcases hNonCoop with rfl | rfl <;> simp
  have hS_le : coopSignalPower benchmarkH1 benchmarkH2 P12 P21 Pu1 Pu2 ≤ 1 / 81 := by
    rw [coopSignalPower_def, hsq, benchmarkH1_def, benchmarkH2_def]; nlinarith
  have hS_nn : 0 ≤ coopSignalPower benchmarkH1 benchmarkH2 P12 P21 Pu1 Pu2 := by
    rw [coopSignalPower_def, hsq, benchmarkH1_def, benchmarkH2_def]; positivity
  rw [coopWeightedObj_def, one_mul, one_mul]
  rcases le_or_gt ρ (1 / 2 : ℝ) with hle | hgt
  · rw [macRate_add (by rw [hB]; linarith) (by rw [hC]; linarith),
      show benchmarkB * P12 + benchmarkC * P21 + benchmarkB * P12 * (benchmarkC * P21) =
        benchmarkB * P12 + benchmarkC * P21 + benchmarkB * benchmarkC * P12 * P21 by ring]
    rw [benchmarkBeta_def, benchmarkN_def] at h42
    exact macRate_le_of_nonneg (by rw [hB, hC]; positivity) (by norm_num) (by nlinarith)
  · have hr := benchmark_id_rate_le (500 / 81 + 1 / 2000) hρ1 hS_nn hS_le (by norm_num)
      (by rw [benchmarkNp_def]; nlinarith)
    linarith

/-- Active user-cooperation optimality and strict outperformance on the physical benchmark
parameters: explicit rational tuples $(1/4, 7/40, 7/40, 8/25, 8/25)$ (for `swiptRectifierDC`) and
$(1/2, 37/250, 37/250, 87/250, 87/250)$ (for `linearEH 1`) beat every non-cooperative allocation
and every classical simultaneous decoding tuple, yielding active global optima
($P_{u1}^*, P_{u2}^* > 0$) for both `IsCoopP3Optimal` and `IsCoopP4Optimal`. -/
theorem coopBenchmark_active_optimal_and_outperforms :
    let ψ := swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2
    let φ := expCost benchmarkBeta; let φInv := expCostInv benchmarkBeta
    0 < benchmarkH1 ∧ 0 < benchmarkH2 ∧ 0 < benchmarkB ∧ 0 < benchmarkC ∧
    0 ≤ benchmarkN ∧ 0 < benchmarkNp ∧ 0 < benchmarkBeta ∧ 0 < benchmarkP1 ∧
    0 < benchmarkP2 ∧ 0 < benchmarkQ1 ∧ 0 < benchmarkQ2 ∧ 0 < benchmarkPmaxDC ∧
    1 - benchmarkBeta ^ 2 * benchmarkB * benchmarkC ≠ 0 ∧
    coopDet 1 1 benchmarkBeta benchmarkB benchmarkC ≠ 0 ∧
    IsCoopP3Feasible φInv φ φ ψ benchmarkH1 benchmarkH2 benchmarkB benchmarkC benchmarkN
      benchmarkNp benchmarkP1 benchmarkP2 (1 / 4) (7 / 40) (7 / 40) (8 / 25) (8 / 25) ∧
    coopWeightedObj 1 1 benchmarkB benchmarkC (7 / 40) (7 / 40) = macRate (336 / 25) ∧
    macRate (1000 / 81) < macRate (336 / 25) ∧
    IsCoopP4Feasible benchmarkBeta 1 benchmarkH1 benchmarkH2 benchmarkB benchmarkC benchmarkN
      benchmarkNp benchmarkP1 benchmarkP2 (1 / 2) (37 / 250) (37 / 250) (87 / 250) (87 / 250) ∧
    coopWeightedObj 1 1 benchmarkB benchmarkC (37 / 250) (37 / 250) =
      macRate (161616 / 15625) ∧
    macRate (10339 / 1000) < macRate (161616 / 15625) ∧
    (∃ ρ3 P12_3 P21_3 Pu1_3 Pu2_3,
      0 < ρ3 ∧ ρ3 < 1 ∧ 0 < Pu1_3 ∧ 0 < Pu2_3 ∧
      IsCoopP3Optimal φInv φ φ ψ 1 1 benchmarkH1 benchmarkH2 benchmarkB benchmarkC benchmarkN
        benchmarkNp benchmarkP1 benchmarkP2 ρ3 P12_3 P21_3 Pu1_3 Pu2_3 ∧
      φ (macRate (benchmarkC * P21_3)) + P12_3 + Pu1_3 = benchmarkP1 ∧
      φ (macRate (benchmarkB * P12_3)) + P21_3 + Pu2_3 = benchmarkP2 ∧
      macRate (benchmarkB * P12_3) + macRate (benchmarkC * P21_3) =
        φInv (coopHarvestedPower ψ benchmarkH1 benchmarkH2 benchmarkN ρ3 P12_3 P21_3
          Pu1_3 Pu2_3) ∧
      macRate (benchmarkB * P12_3) + macRate (benchmarkC * P21_3) =
        macRate ((1 - ρ3) * coopSignalPower benchmarkH1 benchmarkH2 P12_3 P21_3 Pu1_3 Pu2_3 /
          ((1 - ρ3) * benchmarkN + benchmarkNp)) ∧
      (∀ φInv' ψ' ρ' R1' R2',
        IsSwiptSimulAchievableAt φInv' ψ' benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2
          benchmarkN benchmarkNp ρ' R1' R2' →
        R1' + R2' < coopWeightedObj 1 1 benchmarkB benchmarkC P12_3 P21_3)) ∧
    (∃ ρ4 P12_4 P21_4 Pu1_4 Pu2_4,
      0 < ρ4 ∧ ρ4 < 1 ∧ 0 < Pu1_4 ∧ 0 < Pu2_4 ∧
      IsCoopP4Optimal benchmarkBeta 1 1 1 benchmarkH1 benchmarkH2 benchmarkB benchmarkC benchmarkN
        benchmarkNp benchmarkP1 benchmarkP2 ρ4 P12_4 P21_4 Pu1_4 Pu2_4 ∧
      benchmarkBeta * benchmarkC * P21_4 + P12_4 + Pu1_4 = benchmarkP1 ∧
      benchmarkBeta * benchmarkB * P12_4 + P21_4 + Pu2_4 = benchmarkP2 ∧
      benchmarkBeta * (benchmarkB * P12_4 + benchmarkC * P21_4 +
          benchmarkB * benchmarkC * P12_4 * P21_4) =
        1 * ρ4 * (coopSignalPower benchmarkH1 benchmarkH2 P12_4 P21_4 Pu1_4 Pu2_4 +
          benchmarkN) ∧
      macRate (benchmarkB * P12_4) + macRate (benchmarkC * P21_4) =
        macRate ((1 - ρ4) * coopSignalPower benchmarkH1 benchmarkH2 P12_4 P21_4 Pu1_4 Pu2_4 /
          ((1 - ρ4) * benchmarkN + benchmarkNp)) ∧
      P12_4 = coopElimP12 benchmarkBeta benchmarkB benchmarkC benchmarkP1 benchmarkP2
        Pu1_4 Pu2_4 ∧
      P21_4 = coopElimP21 benchmarkBeta benchmarkB benchmarkC benchmarkP1 benchmarkP2
        Pu1_4 Pu2_4 ∧
      coopWeightedObj 1 1 benchmarkB benchmarkC P12_4 P21_4 =
        coopReducedObj 1 1 benchmarkBeta benchmarkB benchmarkC benchmarkP1 benchmarkP2
          Pu1_4 Pu2_4 ∧
      ρ4 = coopOptimalRhoFormula benchmarkBeta 1 benchmarkH1 benchmarkH2 benchmarkB benchmarkC
        benchmarkN P12_4 P21_4 Pu1_4 Pu2_4 ∧
      (∀ ρ' R1' R2',
        IsSwiptSimulAchievableAt (expCostInv benchmarkBeta) (linearEH 1) benchmarkH1 benchmarkH2
          benchmarkP1 benchmarkP2 benchmarkN benchmarkNp ρ' R1' R2' →
        R1' + R2' < coopWeightedObj 1 1 benchmarkB benchmarkC P12_4 P21_4) ∧
      (∀ ρ' R1' R2',
        IsSwiptSimulAchievableAt φInv ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2
          benchmarkN benchmarkNp ρ' R1' R2' →
        R1' + R2' < coopWeightedObj 1 1 benchmarkB benchmarkC P12_4 P21_4)) := by
  dsimp only
  rcases benchmark_params_pos with ⟨hh1, hh2, hP1, hP2, hN, hNp, hβ, hq1, hq2, hPmax⟩
  have hB := benchmarkB_eq; have hC := benchmarkC_eq
  have hb : 0 < benchmarkB := by rw [hB]; norm_num
  have hc : 0 < benchmarkC := by rw [hC]; norm_num
  have hnd : 1 - benchmarkBeta ^ 2 * benchmarkB * benchmarkC ≠ 0 := by
    rw [hB, hC, benchmarkBeta_def]; norm_num
  have hDet := coopDet_ne_zero_iff.mpr ⟨hb.ne', hc.ne', one_ne_zero, one_ne_zero, hnd⟩
  let ψ := swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2
  let φ := expCost benchmarkBeta; let φInv := expCostInv benchmarkBeta
  have hS3 : coopSignalPower benchmarkH1 benchmarkH2 (7 / 40) (7 / 40) (8 / 25) (8 / 25) =
      163 / 8100 := by
    rw [coopSignalPower_def, benchmarkH1_def, benchmarkH2_def,
      show Real.sqrt ((8 / 25 : ℝ) * (8 / 25)) = 8 / 25 by rw [← sq, Real.sqrt_sq (by norm_num)]]
    norm_num
  have hObj3 : coopWeightedObj 1 1 benchmarkB benchmarkC (7 / 40) (7 / 40) =
      macRate (336 / 25) := by
    rw [coopWeightedObj_def, one_mul, one_mul, hB, hC, macRate_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hP3_feas : IsCoopP3Feasible φInv φ φ ψ benchmarkH1 benchmarkH2 benchmarkB benchmarkC
      benchmarkN benchmarkNp benchmarkP1 benchmarkP2
      (1 / 4) (7 / 40) (7 / 40) (8 / 25) (8 / 25) := by
    rw [isCoopP3Feasible_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      ?_, ?_, ?_, ?_⟩
    · rw [show φ (macRate (benchmarkC * (7 / 40))) = expCost benchmarkBeta (macRate (14 / 5)) by
          rw [hC]; congr 2; norm_num,
        expCost_macRate (by norm_num), benchmarkBeta_def, benchmarkP1_def]
      norm_num
    · rw [show φ (macRate (benchmarkB * (7 / 40))) = expCost benchmarkBeta (macRate (14 / 5)) by
          rw [hB]; congr 2; norm_num,
        expCost_macRate (by norm_num), benchmarkBeta_def, benchmarkP2_def]
      norm_num
    · have hsum_336 : macRate (benchmarkB * (7 / 40)) + macRate (benchmarkC * (7 / 40)) =
          macRate (336 / 25) := by
        rw [hB, hC, macRate_add (by norm_num) (by norm_num)]; congr 1; norm_num
      have hPin_gt : benchmarkQ2 + 4 / benchmarkQ1 < (1 / 4 : ℝ) *
          (coopSignalPower benchmarkH1 benchmarkH2 (7 / 40) (7 / 40) (8 / 25) (8 / 25) +
            benchmarkN) := by rw [hS3, benchmarkQ1_def, benchmarkQ2_def, benchmarkN_def]; norm_num
      have hψ_gt := swiptRectifierDC_benchmark_lower_of_pin_gt hPin_gt (by norm_num)
        (by norm_num :
          (336 / 25000 : ℝ) < (24 / 1000 : ℝ) / (1 + (1 + 4)⁻¹) - (24 / 1000) * (1 / 5))
      rw [hsum_336, show φInv (coopHarvestedPower ψ benchmarkH1 benchmarkH2 benchmarkN (1 / 4)
          (7 / 40) (7 / 40) (8 / 25) (8 / 25)) = macRate (coopHarvestedPower ψ benchmarkH1
          benchmarkH2 benchmarkN (1 / 4) (7 / 40) (7 / 40) (8 / 25) (8 / 25) / benchmarkBeta)
        from expCostInv_def _ _, coopHarvestedPower_def]
      refine macRate_le_of_nonneg (by norm_num) (div_nonneg (swiptRectifierDC_nonneg hPmax.le
        hq1.le (mul_nonneg (by norm_num) (by rw [hS3, benchmarkN_def]; norm_num))) hβ.le) ?_
      rw [benchmarkBeta_def]; linarith
    · rw [hB, hC, macRate_add (by norm_num) (by norm_num), hS3, benchmarkN_def, benchmarkNp_def]
      exact macRate_le_of_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hGap3 := macRate_lt_of_nonneg (by norm_num : (0 : ℝ) ≤ 1000 / 81)
    (by norm_num : (1000 / 81 : ℝ) < 336 / 25)
  have hS4 : coopSignalPower benchmarkH1 benchmarkH2 (37 / 250) (37 / 250) (87 / 250) (87 / 250) =
      211 / 10125 := by
    rw [coopSignalPower_def, benchmarkH1_def, benchmarkH2_def, show Real.sqrt ((87 / 250 : ℝ) *
      (87 / 250)) = 87 / 250 by rw [← sq, Real.sqrt_sq (by norm_num)]]; norm_num
  have hObj4 : coopWeightedObj 1 1 benchmarkB benchmarkC (37 / 250) (37 / 250) =
      macRate (161616 / 15625) := by
    rw [coopWeightedObj_def, one_mul, one_mul, hB, hC, macRate_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hP4_feas : IsCoopP4Feasible benchmarkBeta 1 benchmarkH1 benchmarkH2 benchmarkB benchmarkC
      benchmarkN benchmarkNp benchmarkP1 benchmarkP2 (1 / 2) (37 / 250) (37 / 250)
      (87 / 250) (87 / 250) := by
    rw [isCoopP4Feasible_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by rw [benchmarkBeta_def, hC, benchmarkP1_def]; norm_num,
      by rw [benchmarkBeta_def, hB, benchmarkP2_def]; norm_num,
      by rw [benchmarkBeta_def, hB, hC, hS4, benchmarkN_def]; norm_num, ?_⟩
    rw [hB, hC, macRate_add (by norm_num) (by norm_num), hS4, benchmarkN_def, benchmarkNp_def]
    exact macRate_le_of_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hGap4 := macRate_lt_of_nonneg (by norm_num : (0 : ℝ) ≤ 10339 / 1000)
    (by norm_num : (10339 / 1000 : ℝ) < 161616 / 15625)
  have hGap4_lin := macRate_lt_of_nonneg (by norm_num : (0 : ℝ) ≤ 500 / 81 + 1 / 2000)
    (by norm_num : (500 / 81 + 1 / 2000 : ℝ) < 161616 / 15625)
  have hφIc := continuousOn_expCostInv_Ici hβ
  have hφc : ContinuousOn φ (Set.Ici 0) := (continuous_expCost benchmarkBeta).continuousOn
  have hψc := continuousOn_swiptRectifierDC_Ici benchmarkPmaxDC benchmarkQ1 benchmarkQ2
  have hφ0 : φ 0 = 0 := expCost_zero _; have hψ0 : ψ 0 = 0 := swiptRectifierDC_zero _ _ _
  have hφI0 : φInv 0 = 0 := expCostInv_zero _
  rcases exists_isCoopP3Optimal (μ1 := 1) (μ2 := 1) (PU1 := benchmarkP1) (PU2 := benchmarkP2)
    hh1.le hh2.le hb.le hc.le hN hNp hφIc hφc hφc hψc
    ((expCost_strictMono hβ).monotone.monotoneOn _)
    ((expCost_strictMono hβ).monotone.monotoneOn _)
    ((swiptRectifierDC_strictMono hPmax hq1 benchmarkQ2).monotone.monotoneOn _)
    hφ0.ge (by linarith) hφ0.ge (by linarith) hψ0.ge (by simp [ψ, φInv, hψ0, hφI0])
    with ⟨ρ3, P12_3, P21_3, Pu1_3, Pu2_3, hOpt3⟩
  rcases (isCoopP3Optimal_iff ..).mp hOpt3 with ⟨hOpt3f, hOpt3m⟩
  rcases (isCoopP3Feasible_iff ..).mp hOpt3f with ⟨_, _, _, _, hPu1_3n, hPu2_3n, _⟩
  have hObj3l := hOpt3m (1 / 4) (7 / 40) (7 / 40) (8 / 25) (8 / 25) hP3_feas
  have hPu1_3p : 0 < Pu1_3 := lt_of_le_of_ne hPu1_3n fun h0 ↦ by
    linarith [coopP3_benchmark_noncoop_sumRate_le hOpt3f (Or.inl h0.symm), hObj3l, hObj3, hGap3]
  have hPu2_3p : 0 < Pu2_3 := lt_of_le_of_ne hPu2_3n fun h0 ↦ by
    linarith [coopP3_benchmark_noncoop_sumRate_le hOpt3f (Or.inr h0.symm), hObj3l, hObj3, hGap3]
  have hρ3o := coopP3_optimal_rho_mem_Ioo hh1 hh2 hb hc hN hNp zero_le_one (by norm_num) hφIc hφc
    hφc hψc (expCostInv_strictMonoOn_Ici hβ)
    (swiptRectifierDC_strictMonoOn_Ici hPmax hq1 benchmarkQ2) hφI0 hψ0 hPu1_3p hPu2_3p hOpt3
  rcases coopP3_optimal_constraints_eq hh1 hh2 hb hc hN hNp zero_le_one (by norm_num) hφIc hφc hφc
    hψc (expCostInv_strictMonoOn_Ici hβ) (swiptRectifierDC_strictMonoOn_Ici hPmax hq1 benchmarkQ2)
    hφI0 hψ0 hPu1_3p hPu2_3p hOpt3 with ⟨hE31, hE32, hE33, hE34⟩
  rcases exists_isCoopP4Optimal (μ1 := 1) (μ2 := 1) hβ zero_le_one hh1.le hh2.le hb.le hc.le
    hN hNp hP1.le hP2.le with ⟨ρ4, P12_4, P21_4, Pu1_4, Pu2_4, hOpt4⟩
  rcases (isCoopP4Optimal_iff ..).mp hOpt4 with ⟨hOpt4f, hOpt4m⟩
  rcases (isCoopP4Feasible_iff ..).mp hOpt4f with ⟨_, _, _, _, hPu1_4n, hPu2_4n, _⟩
  have hObj4l := hOpt4m (1 / 2) (37 / 250) (37 / 250) (87 / 250) (87 / 250) hP4_feas
  have hPu1_4p : 0 < Pu1_4 := lt_of_le_of_ne hPu1_4n fun h0 ↦ by
    linarith [coopP4_benchmark_noncoop_sumRate_le hOpt4f (Or.inl h0.symm),
      hObj4l, hObj4, hGap4_lin]
  have hPu2_4p : 0 < Pu2_4 := lt_of_le_of_ne hPu2_4n fun h0 ↦ by
    linarith [coopP4_benchmark_noncoop_sumRate_le hOpt4f (Or.inr h0.symm),
      hObj4l, hObj4, hGap4_lin]
  have hρ4o := coopP4_optimal_rho_mem_Ioo hβ zero_lt_one hh1 hh2 hb hc hN hNp zero_le_one
    (by norm_num) hPu1_4p hPu2_4p hOpt4
  rcases coopP4_optimal_characterization hβ zero_lt_one hh1 hh2 hb hc hN hNp zero_le_one
    (by norm_num) hnd hPu1_4p hPu2_4p hOpt4 with
    ⟨hE41, hE42, hE43, hE44, hEl1, hEl2, hRed4, hRho4⟩
  refine ⟨hh1, hh2, hb, hc, hN, hNp, hβ, hP1, hP2, hq1, hq2, hPmax, hnd, hDet,
    hP3_feas, hObj3, hGap3, hP4_feas, hObj4, hGap4,
    ⟨ρ3, P12_3, P21_3, Pu1_3, Pu2_3, hρ3o.1, hρ3o.2, hPu1_3p, hPu2_3p, hOpt3, hE31, hE32, hE33,
      hE34, fun _ _ _ _ _ hS ↦ by
        linarith [swiptSimul_benchmark_sumRate_le_of_id hS, hGap3, hObj3, hObj3l]⟩,
    ⟨ρ4, P12_4, P21_4, Pu1_4, Pu2_4, hρ4o.1, hρ4o.2, hPu1_4p, hPu2_4p, hOpt4, hE41, hE42, hE43,
      hE44, hEl1, hEl2, hRed4, hRho4,
      fun _ _ _ hS ↦ by
        linarith [swiptSimul_benchmark_linearEH_sumRate_le hS, hGap4_lin, hObj4, hObj4l],
      fun _ _ _ hS ↦ by
        linarith [swiptSimul_benchmark_rectifier_sumRate_le hS, hGap4, hObj4, hObj4l]⟩⟩

/-- Weak inter-user channel benchmark ($h_u' = 10^{-3} < 0.004$, $b' = c' = 1$): every
cooperative achievable pair has $R_1 + R_2 \le 2 g(1/2) = g(5/4)$ (and every `IsCoopP4Feasible`
allocation has objective $\le g(5/4)$), whereas classical simultaneous decoding at $\rho = 1/2$
achieves $g(21/4) > g(5) > g(5/4)$ under both `swiptRectifierDC` and `linearEH 1`. -/
theorem coopBenchmark_weak_interuser_classical_outperforms :
    let hu' : ℝ := 1 / 1000; let b' : ℝ := hu' ^ 2 / benchmarkN
    let c' : ℝ := hu' ^ 2 / benchmarkN
    let ψ := swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2
    let φ := expCost benchmarkBeta; let φInv := expCostInv benchmarkBeta
    0 < hu' ∧ hu' < benchmarkHu ∧ b' = 1 ∧ c' = 1 ∧
    (∀ φInv' ψ' ρ P12 P21 Pu1 Pu2 R1 R2,
      IsCoopAchievableAt φInv' φ φ ψ' benchmarkH1 benchmarkH2 b' c'
        benchmarkN benchmarkNp benchmarkP1 benchmarkP2 ρ P12 P21 Pu1 Pu2 R1 R2 →
      R1 + R2 ≤ 2 * macRate (1 / 2) ∧ R1 + R2 ≤ macRate (5 / 4)) ∧
    (∀ ρ P12 P21 Pu1 Pu2,
      IsCoopP4Feasible benchmarkBeta 1 benchmarkH1 benchmarkH2 b' c'
        benchmarkN benchmarkNp benchmarkP1 benchmarkP2 ρ P12 P21 Pu1 Pu2 →
      coopWeightedObj 1 1 b' c' P12 P21 ≤ macRate (5 / 4)) ∧
    (IsSwiptSimulAchievableAt φInv ψ benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN
        benchmarkNp (1 / 2) (macRate (3 / 2)) (macRate (3 / 2)) ∧
      IsSwiptSimulAchievableAt φInv (linearEH 1) benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2
        benchmarkN benchmarkNp (1 / 2) (macRate (3 / 2)) (macRate (3 / 2)) ∧
      macRate (3 / 2) + macRate (3 / 2) = macRate (21 / 4) ∧
      macRate (5 / 4) < macRate 5 ∧ macRate 5 < macRate (21 / 4) ∧
      macRate 5 < swiptSimulSumRateBound benchmarkH1 benchmarkH2
        benchmarkP1 benchmarkP2 benchmarkN benchmarkNp (1 / 2) ∧
      φ (macRate 5) < ψ ((1 / 2 : ℝ) *
        swiptTotalPower benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN)) := by
  dsimp only
  have hb' : (1 / 1000 : ℝ) ^ 2 / benchmarkN = 1 := by rw [benchmarkN_def]; norm_num
  have hhu : (1 / 1000 : ℝ) < benchmarkHu := by rw [benchmarkHu_def]; norm_num
  have h2half : 2 * macRate (1 / 2) = macRate (5 / 4) := by
    have hadd := macRate_add (by norm_num : (-1 : ℝ) < 1 / 2) (by norm_num : (-1 : ℝ) < 1 / 2)
    rw [show (1 / 2 : ℝ) + 1 / 2 + 1 / 2 * (1 / 2) = 5 / 4 by norm_num] at hadd; linarith
  have h3add : macRate (3 / 2) + macRate (3 / 2) = macRate (21 / 4) := by
    rw [macRate_add (by norm_num) (by norm_num)]; congr 1; norm_num
  have hR1u : macRate (3 / 2) ≤
      swiptSimulRate1Bound benchmarkH1 benchmarkP1 benchmarkN benchmarkNp (1 / 2) := by
    rw [swiptSimulRate1Bound_def, swiptIdRate_def, benchmarkH1_def, benchmarkP1_def,
      benchmarkN_def, benchmarkNp_def]; exact macRate_le_of_nonneg (by norm_num) (by norm_num)
        (by norm_num)
  have hR2u : macRate (3 / 2) ≤
      swiptSimulRate2Bound benchmarkH2 benchmarkP2 benchmarkN benchmarkNp (1 / 2) := by
    rw [swiptSimulRate2Bound_def, swiptIdRate_def, benchmarkH2_def, benchmarkP2_def,
      benchmarkN_def, benchmarkNp_def]; exact macRate_le_of_nonneg (by norm_num) (by norm_num)
        (by norm_num)
  have hS5 : macRate 5 < swiptSimulSumRateBound benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2
      benchmarkN benchmarkNp (1 / 2) := by
    rw [swiptSimulSumRateBound_def, swiptIdRate_def, benchmarkH1_def, benchmarkH2_def,
      benchmarkP1_def, benchmarkP2_def, benchmarkN_def, benchmarkNp_def]
    exact macRate_lt_of_nonneg (by norm_num) (by norm_num)
  have hSub : macRate (3 / 2) + macRate (3 / 2) ≤ swiptSimulSumRateBound benchmarkH1 benchmarkH2
      benchmarkP1 benchmarkP2 benchmarkN benchmarkNp (1 / 2) := by
    rw [h3add, swiptSimulSumRateBound_def, swiptIdRate_def, benchmarkH1_def, benchmarkH2_def,
      benchmarkP1_def, benchmarkP2_def, benchmarkN_def, benchmarkNp_def]
    exact macRate_le_of_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hPin : benchmarkQ2 + 5 / benchmarkQ1 < (1 / 2 : ℝ) *
      swiptTotalPower benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN := by
    rw [benchmarkTotalPower_eq, benchmarkQ1_def, benchmarkQ2_def]; norm_num
  have hψg := swiptRectifierDC_benchmark_lower_of_pin_gt hPin (by norm_num)
    (by norm_num : (1 / 100 : ℝ) < (24 / 1000 : ℝ) / (1 + (1 + 5)⁻¹) - (24 / 1000) * (1 / 5))
  have hφ5 : expCost benchmarkBeta (macRate 5) < swiptRectifierDC benchmarkPmaxDC benchmarkQ1
      benchmarkQ2 ((1 / 2 : ℝ) * swiptTotalPower benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2
        benchmarkN) := by rw [expCost_macRate (by norm_num), benchmarkBeta_def]; linarith
  have hRnn : 0 ≤ macRate (3 / 2) := macRate_nonneg (by norm_num)
  have hAchR : IsSwiptSimulAchievableAt (expCostInv benchmarkBeta)
      (swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2) benchmarkH1 benchmarkH2
      benchmarkP1 benchmarkP2 benchmarkN benchmarkNp (1 / 2) (macRate (3 / 2))
      (macRate (3 / 2)) := by
    rw [isSwiptSimulAchievableAt_iff]
    refine ⟨by norm_num, by norm_num, hRnn, hRnn, hR1u, hR2u, hSub, ?_⟩
    rw [h3add, swiptSimulCostBound_def, expCostInv_def, swiptHarvestedPower_def]
    have hψnn : 0 ≤ swiptRectifierDC benchmarkPmaxDC benchmarkQ1 benchmarkQ2 ((1 / 2 : ℝ) *
        swiptTotalPower benchmarkH1 benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN) :=
      swiptRectifierDC_nonneg (by rw [benchmarkPmaxDC_def]; norm_num)
        (by rw [benchmarkQ1_def]; norm_num)
        (mul_nonneg (by norm_num) (by rw [benchmarkTotalPower_eq]; norm_num))
    refine macRate_le_of_nonneg (by norm_num)
      (div_nonneg hψnn (by rw [benchmarkBeta_def]; norm_num)) ?_
    rw [benchmarkBeta_def]; linarith
  have hAchL : IsSwiptSimulAchievableAt (expCostInv benchmarkBeta) (linearEH 1) benchmarkH1
      benchmarkH2 benchmarkP1 benchmarkP2 benchmarkN benchmarkNp (1 / 2) (macRate (3 / 2))
      (macRate (3 / 2)) := by
    rw [isSwiptSimulAchievableAt_iff]
    refine ⟨by norm_num, by norm_num, hRnn, hRnn, hR1u, hR2u, hSub, ?_⟩
    rw [h3add, swiptSimulCostBound_def, expCostInv_def, swiptHarvestedPower_def, linearEH_def,
      benchmarkTotalPower_eq, benchmarkBeta_def]
    exact macRate_le_of_nonneg (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num, hhu, hb', hb', ?_, ?_, hAchR, hAchL, h3add,
    macRate_lt_of_nonneg (by norm_num) (by norm_num),
    macRate_lt_of_nonneg (by norm_num) (by norm_num), hS5, hφ5⟩
  · intro _ _ _ P12 P21 Pu1 Pu2 R1 R2 hAch
    rw [isCoopAchievableAt_iff] at hAch
    rcases hAch with ⟨_, _, hP12, hP21, _, _, hR1n, hR2n, hR1l, hR2l, _, _, h35, h36⟩
    have hm := (expCost_strictMono
      (by rw [benchmarkBeta_def]; norm_num : 0 < benchmarkBeta)).monotone
    have hφ2 : 0 ≤ expCost benchmarkBeta R2 := by simpa [expCost_zero] using hm hR2n
    have hφ1 : 0 ≤ expCost benchmarkBeta R1 := by simpa [expCost_zero] using hm hR1n
    have hP12l : P12 ≤ 1 / 2 := by rw [benchmarkP1_def] at h35; linarith
    have hP21l : P21 ≤ 1 / 2 := by rw [benchmarkP2_def] at h36; linarith
    have h1 := hR1l.trans (macRate_le_of_nonneg (y := 1 / 2)
      (mul_nonneg (by rw [hb']; norm_num) hP12) (by norm_num) (by rw [hb']; linarith))
    have h2 := hR2l.trans (macRate_le_of_nonneg (y := 1 / 2)
      (mul_nonneg (by rw [hb']; norm_num) hP21) (by norm_num) (by rw [hb']; linarith))
    exact ⟨by linarith, by linarith [h2half]⟩
  · intro _ P12 P21 Pu1 Pu2 hFeas
    rw [isCoopP4Feasible_iff] at hFeas
    rcases hFeas with ⟨_, _, hP12, hP21, _, _, h40, h41, _⟩
    have hP12l : P12 ≤ 1 / 2 := by rw [benchmarkBeta_def, hb', benchmarkP1_def] at h40; linarith
    have hP21l : P21 ≤ 1 / 2 := by rw [benchmarkBeta_def, hb', benchmarkP2_def] at h41; linarith
    rw [coopWeightedObj_def, one_mul, one_mul, hb']
    have h1 := macRate_le_of_nonneg (y := 1 / 2) (by linarith) (by norm_num)
      (by linarith : 1 * P12 ≤ 1 / 2)
    have h2 := macRate_le_of_nonneg (y := 1 / 2) (by linarith) (by norm_num)
      (by linarith : 1 * P21 ≤ 1 / 2)
    linarith

end Papers.arxiv_2111_06444

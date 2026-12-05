module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Yunqi Zhang, Hang Li, Junchang
   Sun, Jia Shi, Han Zhang, Chao Shen, Shiyin Li, "Covert Beamforming Design for Intelligent
   Reflecting Surface Assisted IoT Networks", arXiv:2109.00324 (v1),
   https://arxiv.org/abs/2109.00324. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00324.SystemModel
public import Papers.arxiv_2109_00324.ContinuousBeamforming
public import Papers.arxiv_2109_00324.DiscretePhase
public import Papers.arxiv_2109_00324.WillieDetection
public import Papers.arxiv_2109_00324.RobustBeamforming

/-!
# Section V Numerical Geometry and Non-Vacuity Witnesses

Formalizes the Section V simulation geometry and physical parameters of Shuai Ma et al., *Covert
Beamforming Design for Intelligent Reflecting Surface Assisted IoT Networks* (`arXiv:2109.00324v1`,
`L1133–1145`), together with concrete intended-domain non-vacuity witnesses for:

1. `sectionFiveNet` (`IRSNetwork 4 4` with coordinates `(0, 3)`, `(8, 0)`, `(5, 0)`, `(10, 3)`,
   squared link distances `73, 34, 100, 13, 34`, `ζ₀ = 10⁻³`, `σ_b² = σ_w² = 10⁻¹¹`,
   `P_total = 10⁻⁴`): `PerfectWCSIPrimalFeasible`, `DiscretePrimalFeasible 2`, and `0 < bobRate`.
2. `perfectWCSI_positive_rate_witness`: non-degenerate `IRSNetwork 2 2` where the IRS cancels the
   direct Alice-Willie link while constructively enhancing Bob's link.
3. `prop1_repair_nonvacuity_witness`: rank-2 SDP matrix `W_b = 1` compressed by `alg1Projection`
   via `prop1_projection_repair` to a rank-1 feasible beamformer achieving positive `bobRate`.
4. `robustCovert_nonvacuity_witness`: non-degenerate `IRSNetwork 2 2` with `WCSIUncertainty 2 2`,
   `ε = 1 / 10`, `v_IW = v_AW = 1 / 100`, jointly witnessing `RobustReverseKLFeasible`,
   `RobustPrimalFeasible`, `SubProblem5DirectJointFeasible`, and `bobRate = 1 > 0`.
5. `willieLRT_nonvacuity_witness`: positive signal variance separation `λ₀ < λ₁` with
   `P_FA < P_MD` and `P_FA + P_MD = 1 - covertTV`.
-/

public section

open InformationTheory
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2109_00324

/-! ### 1. Section V Planar Simulation Geometry and Network Parameters (`L1133–1145`) -/

section SectionFiveGeometry

/-- Planar squared Euclidean distance between two positions in `ℝ × ℝ`. -/
def linkDistSq (p q : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2

/-- Definitional unfolding of `linkDistSq`. -/
theorem linkDistSq_def (p q : ℝ × ℝ) :
    linkDistSq p q = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by rfl

/-- Section V coordinates (`L1136–1138`) in meters:
Alice `(0, 3)`, Bob `(8, 0)`, Willie `(5, 0)`, IRS `(10, 3)`. -/
def sectionFivePositions : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  ((0, 3), (8, 0), (5, 0), (10, 3))

/-- Exact Section V squared link distances (`73, 34, 100, 13, 34`) and positivity. -/
theorem sectionFiveDistSq_eq :
    let (pA, pB, pW, pI) := sectionFivePositions
    linkDistSq pA pB = 73 ∧ linkDistSq pA pW = 34 ∧ linkDistSq pA pI = 100 ∧
      linkDistSq pI pB = 13 ∧ linkDistSq pI pW = 34 ∧
      0 < Real.sqrt (linkDistSq pA pB) ∧ 0 < Real.sqrt (linkDistSq pA pW) ∧
      0 < Real.sqrt (linkDistSq pA pI) ∧ 0 < Real.sqrt (linkDistSq pI pB) ∧
      0 < Real.sqrt (linkDistSq pI pW) := by
  dsimp only [sectionFivePositions, linkDistSq]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  all_goals exact Real.sqrt_pos.mpr (by norm_num)

/-- Concrete Section V `IRSNetwork 4 4` built from `pathLoss`, `ricianChannel 4`, and
`ulaSteeringVector` with `ζ₀ = 10⁻³`, `α_AI = 2.2`, `α_AB = α_AW = α_IB = α_IW = 3`,
`σ_b² = σ_w² = 10⁻¹¹`, and `P_total = 10⁻⁴` (`-10 dBm`). -/
noncomputable def sectionFiveNet : IRSNetwork 4 4 :=
  let (pA, pB, pW, pI) := sectionFivePositions
  let ζ₀ : ℝ := (10 : ℝ) ^ (-3 : ℤ)
  let plAI := pathLoss ζ₀ 1 (Real.sqrt (linkDistSq pA pI)) (11 / 5)
  let plAB := pathLoss ζ₀ 1 (Real.sqrt (linkDistSq pA pB)) 3
  let plAW := pathLoss ζ₀ 1 (Real.sqrt (linkDistSq pA pW)) 3
  let plIB := pathLoss ζ₀ 1 (Real.sqrt (linkDistSq pI pB)) 3
  let plIW := pathLoss ζ₀ 1 (Real.sqrt (linkDistSq pI pW)) 3
  let aAI := ulaSteeringVector 1 2 0 4
  let rAI := ulaSteeringVector 1 2 Real.pi 4
  let hAILOS := Matrix.vecMulVec rAI.ofLp (star aAI.ofLp)
  let hAI := (plAI : ℂ) • ricianChannel 4 hAILOS 0
  let hIBMat := (plIB : ℂ) • ricianChannel 4
    (Matrix.of fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℂ)) 0
  let hIWMat := (plIW : ℂ) • ricianChannel 4
    (Matrix.of fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℂ)) 0
  { h_AB := WithLp.toLp 2 ![(plAB : ℂ), -(plAB : ℂ), 0, 0]
    h_AW := WithLp.toLp 2 ![(plAW : ℂ), (plAW : ℂ), 0, 0]
    h_IB := WithLp.toLp 2 fun i ↦ hIBMat i 0
    h_IW := WithLp.toLp 2 fun i ↦ hIWMat i 0
    H_AI := hAI
    σB_sq := (10 : ℝ) ^ (-11 : ℤ)
    σW_sq := (10 : ℝ) ^ (-11 : ℤ)
    P_total := (10 : ℝ) ^ (-4 : ℤ) }

/-- Definitional unfolding of `sectionFiveNet`. -/
theorem sectionFiveNet_def :
    sectionFiveNet =
      (let (pA, pB, pW, pI) := sectionFivePositions
      let ζ₀ : ℝ := (10 : ℝ) ^ (-3 : ℤ)
      let plAI := pathLoss ζ₀ 1 (Real.sqrt (linkDistSq pA pI)) (11 / 5)
      let plAB := pathLoss ζ₀ 1 (Real.sqrt (linkDistSq pA pB)) 3
      let plAW := pathLoss ζ₀ 1 (Real.sqrt (linkDistSq pA pW)) 3
      let plIB := pathLoss ζ₀ 1 (Real.sqrt (linkDistSq pI pB)) 3
      let plIW := pathLoss ζ₀ 1 (Real.sqrt (linkDistSq pI pW)) 3
      let aAI := ulaSteeringVector 1 2 0 4
      let rAI := ulaSteeringVector 1 2 Real.pi 4
      let hAILOS := Matrix.vecMulVec rAI.ofLp (star aAI.ofLp)
      let hAI := (plAI : ℂ) • ricianChannel 4 hAILOS 0
      let hIBMat := (plIB : ℂ) • ricianChannel 4
        (Matrix.of fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℂ)) 0
      let hIWMat := (plIW : ℂ) • ricianChannel 4
        (Matrix.of fun (_ : Fin 4) (_ : Fin 1) ↦ (1 : ℂ)) 0
      { h_AB := WithLp.toLp 2 ![(plAB : ℂ), -(plAB : ℂ), 0, 0]
        h_AW := WithLp.toLp 2 ![(plAW : ℂ), (plAW : ℂ), 0, 0]
        h_IB := WithLp.toLp 2 fun i ↦ hIBMat i 0
        h_IW := WithLp.toLp 2 fun i ↦ hIWMat i 0
        H_AI := hAI
        σB_sq := (10 : ℝ) ^ (-11 : ℤ)
        σW_sq := (10 : ℝ) ^ (-11 : ℤ)
        P_total := (10 : ℝ) ^ (-4 : ℤ) }) := by rfl

/-- **Standing-hypothesis non-vacuity for Section V (`N = M = 4`)**: `sectionFiveNet` satisfies
strict noise/power positivity, `sectionFiveNet.H_AI ≠ 0`, `sectionFiveNet.h_IB ≠ 0`,
`sectionFiveNet.h_IW ≠ 0`, and admits an explicit beamformer `w_b` that is jointly
`PerfectWCSIPrimalFeasible`, `DiscretePrimalFeasible 2`, and achieves positive `bobRate`. -/
theorem sectionFiveNet_standing_nonvacuity :
    0 < sectionFiveNet.σB_sq ∧ 0 < sectionFiveNet.σW_sq ∧ 0 < sectionFiveNet.P_total ∧
      sectionFiveNet.σB_sq = (10 : ℝ) ^ (-11 : ℤ) ∧
      sectionFiveNet.σW_sq = (10 : ℝ) ^ (-11 : ℤ) ∧
      sectionFiveNet.P_total = (10 : ℝ) ^ (-4 : ℤ) ∧
      sectionFiveNet.H_AI ≠ 0 ∧ sectionFiveNet.h_IB ≠ 0 ∧ sectionFiveNet.h_IW ≠ 0 ∧
      ∃ (w_b : EuclideanSpace ℂ (Fin 4)) (θ : Fin 4 → ℝ),
        w_b ≠ 0 ∧
        PerfectWCSIPrimalFeasible sectionFiveNet (phaseExp θ) w_b ∧
        DiscretePrimalFeasible 2 sectionFiveNet θ w_b ∧
        0 < bobRate sectionFiveNet (phaseExp θ) w_b := by
  have hσB : (0 : ℝ) < sectionFiveNet.σB_sq := by simp [sectionFiveNet]
  have hσW : (0 : ℝ) < sectionFiveNet.σW_sq := by simp [sectionFiveNet]
  have hPt : (0 : ℝ) < sectionFiveNet.P_total := by simp [sectionFiveNet]
  have hdist := sectionFiveDistSq_eq
  have hplAI : 0 < pathLoss ((10 : ℝ) ^ (-3 : ℤ)) 1
      (Real.sqrt (linkDistSq sectionFivePositions.1 sectionFivePositions.2.2.2)) (11 / 5) :=
    pathLoss_pos _ (by positivity) zero_lt_one hdist.2.2.2.2.2.2.2.1
  have hplAB : 0 < pathLoss ((10 : ℝ) ^ (-3 : ℤ)) 1
      (Real.sqrt (linkDistSq sectionFivePositions.1 sectionFivePositions.2.1)) 3 :=
    pathLoss_pos _ (by positivity) zero_lt_one hdist.2.2.2.2.2.1
  have hplIB : 0 < pathLoss ((10 : ℝ) ^ (-3 : ℤ)) 1
      (Real.sqrt (linkDistSq sectionFivePositions.2.2.2 sectionFivePositions.2.1)) 3 :=
    pathLoss_pos _ (by positivity) zero_lt_one hdist.2.2.2.2.2.2.2.2.1
  have hplIW : 0 < pathLoss ((10 : ℝ) ^ (-3 : ℤ)) 1
      (Real.sqrt (linkDistSq sectionFivePositions.2.2.2 sectionFivePositions.2.2.1)) 3 :=
    pathLoss_pos _ (by positivity) zero_lt_one hdist.2.2.2.2.2.2.2.2.2
  have ha0 : ulaSteeringVector 1 2 0 4 0 = 1 := by simp [ulaSteeringVector_apply]
  have hr0 : ulaSteeringVector 1 2 Real.pi 4 0 = 1 := by simp [ulaSteeringVector_apply]
  have hR4 : (0 : ℝ) < Real.sqrt ((4 : ℝ) / (1 + 4)) := Real.sqrt_pos.mpr (by norm_num)
  have hHAI_ne : sectionFiveNet.H_AI ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [sectionFiveNet, Matrix.smul_apply, ricianChannel_def, Matrix.add_apply,
      Matrix.zero_apply, smul_eq_mul, mul_zero, add_zero, Matrix.vecMulVec_apply, Pi.star_apply,
      ha0, hr0, star_one, mul_one] at h00
    have hre := congrArg Complex.re h00
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.zero_re] at hre
    exact (mul_pos hplAI hR4).ne' hre
  have hhIB_ne : sectionFiveNet.h_IB ≠ 0 := by
    intro h0
    have h00 := congrFun (congrArg WithLp.ofLp h0) 0
    simp only [sectionFiveNet, ricianChannel_def, Matrix.smul_apply, Matrix.add_apply,
      Matrix.of_apply, Matrix.zero_apply, smul_eq_mul, mul_zero, add_zero, mul_one,
      PiLp.zero_apply] at h00
    have hre := congrArg Complex.re h00
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.zero_re] at hre
    exact (mul_pos hplIB hR4).ne' hre
  have hhIW_ne : sectionFiveNet.h_IW ≠ 0 := by
    intro h0
    have h00 := congrFun (congrArg WithLp.ofLp h0) 0
    simp only [sectionFiveNet, ricianChannel_def, Matrix.smul_apply, Matrix.add_apply,
      Matrix.of_apply, Matrix.zero_apply, smul_eq_mul, mul_zero, add_zero, mul_one,
      PiLp.zero_apply] at h00
    have hre := congrArg Complex.re h00
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.zero_re] at hre
    exact (mul_pos hplIW hR4).ne' hre
  let s : ℝ := Real.sqrt (sectionFiveNet.P_total / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (half_pos hPt)
  let w_b : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![(s : ℂ), -(s : ℂ), 0, 0]
  let θ : Fin 4 → ℝ := fun _ ↦ 0
  have hw_ne : w_b ≠ 0 := by
    intro h0
    have h00 := congrFun (congrArg WithLp.ofLp h0) 0
    simp only [w_b, Matrix.cons_val_zero, PiLp.zero_apply, Complex.ofReal_eq_zero] at h00
    exact hs_pos.ne' h00
  have hpow : PowerConstraint sectionFiveNet.P_total w_b := by
    rw [powerConstraint_iff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [w_b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]
    rw [Real.sq_sqrt (half_pos hPt).le]; linarith
  have hphase : UnitModulusPhase (phaseExp θ) := unitModulusPhase_phaseExp θ
  have hAI_mul : sectionFiveNet.H_AI *ᵥ w_b.ofLp = 0 := by
    ext i
    have hrow : ∀ j : Fin 4, sectionFiveNet.H_AI i j =
        (pathLoss ((10 : ℝ) ^ (-3 : ℤ)) 1
          (Real.sqrt (linkDistSq sectionFivePositions.1 sectionFivePositions.2.2.2))
          (11 / 5) : ℂ) * (Real.sqrt ((4 : ℝ) / (1 + 4)) : ℂ) := by
      intro j
      simp only [sectionFiveNet, Matrix.smul_apply, ricianChannel_def, Matrix.add_apply,
        Matrix.zero_apply, smul_eq_mul, mul_zero, add_zero, Matrix.vecMulVec_apply, Pi.star_apply,
        ulaSteeringVector_apply, Real.sin_zero, Real.sin_pi, mul_zero, zero_mul,
        Complex.ofReal_zero, Complex.exp_zero, star_one, mul_one]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hrow, w_b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply]
    ring
  have hW_gain : effectiveWillieGain sectionFiveNet (phaseExp θ) w_b = 0 := by
    rw [effectiveWillieGain_eq_cascade, hAI_mul, Matrix.mulVec_zero, dotProduct_zero, zero_add]
    simp only [sectionFiveNet, dotProduct, Fin.sum_univ_four, w_b, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, star_zero, zero_mul, add_zero]
    ring
  have hW_sq : ‖effectiveWillieGain sectionFiveNet (phaseExp θ) w_b‖ ^ 2 = 0 := by
    simp [hW_gain]
  have hB_gain : effectiveBobGain sectionFiveNet (phaseExp θ) w_b =
      ((2 * pathLoss ((10 : ℝ) ^ (-3 : ℤ)) 1
        (Real.sqrt (linkDistSq sectionFivePositions.1 sectionFivePositions.2.1)) 3 * s : ℝ) :
        ℂ) := by
    rw [effectiveBobGain_eq_cascade, hAI_mul, Matrix.mulVec_zero, dotProduct_zero, zero_add]
    simp only [sectionFiveNet, dotProduct, Fin.sum_univ_four, w_b, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, RCLike.star_def, map_neg, Complex.conj_ofReal]
    push_cast; ring
  have hB_pos : 0 < ‖effectiveBobGain sectionFiveNet (phaseExp θ) w_b‖ ^ 2 := by
    rw [hB_gain, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact sq_pos_of_pos (mul_pos (mul_pos two_pos hplAB) hs_pos)
  have hrate : 0 < bobRate sectionFiveNet (phaseExp θ) w_b := by
    rw [bobRate_def]
    exact Real.logb_pos one_lt_two (by linarith [div_pos hB_pos hσB])
  have hperf : PerfectWCSIPrimalFeasible sectionFiveNet (phaseExp θ) w_b :=
    (perfectWCSIPrimalFeasible_iff_reform sectionFiveNet hσW _ _).mpr
      (perfectWCSIReformFeasible_iff.mpr ⟨hW_sq, hpow, hphase⟩)
  have hdisc : DiscretePrimalFeasible 2 sectionFiveNet θ w_b :=
    (discretePrimalFeasible_iff_willieGain_sq_eq_zero 2 sectionFiveNet hσW _ _).mpr
      ⟨hW_sq, hpow, fun _ ↦ zero_mem_discretePhaseSet 2⟩
  exact ⟨hσB, hσW, hPt, rfl, rfl, rfl, hHAI_ne, hhIB_ne, hhIW_ne, w_b, θ, hw_ne, hperf, hdisc,
    hrate⟩

end SectionFiveGeometry

/-! ### 2. Additional Intended-Domain Non-Vacuity Witnesses (Sections III & IV) -/

section NonVacuityWitnesses

/-- **Perfect-WCSI IRS cancellation & constructive-addition witness**: a non-degenerate
`IRSNetwork 2 2` (all five channel components nonzero) with `q = ![-1, -1]` cancelling Willie's
direct path while constructively adding at Bob (`bobRate = log₂(17) > 0`). -/
theorem perfectWCSI_positive_rate_witness :
    ∃ (net : IRSNetwork 2 2) (q : Fin 2 → ℂ) (w_b : EuclideanSpace ℂ (Fin 2)),
      0 < net.σB_sq ∧ 0 < net.σW_sq ∧ 0 < net.P_total ∧
      net.h_AB ≠ 0 ∧ net.h_AW ≠ 0 ∧ net.h_IB ≠ 0 ∧ net.h_IW ≠ 0 ∧ net.H_AI ≠ 0 ∧
      w_b ≠ 0 ∧
      PerfectWCSIPrimalFeasible net q w_b ∧ PerfectWCSIReformFeasible net q w_b ∧
      0 < bobRate net q w_b := by
  let net : IRSNetwork 2 2 :=
    { h_AB := WithLp.toLp 2 ![1, 1]
      h_AW := WithLp.toLp 2 ![1, 1]
      h_IB := WithLp.toLp 2 ![-1, -1]
      h_IW := WithLp.toLp 2 ![1, 1]
      H_AI := 1
      σB_sq := 1
      σW_sq := 1
      P_total := 2 }
  let q : Fin 2 → ℂ := ![-1, -1]
  let w_b : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hAB : net.h_AB ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [net] at this
  have hAW : net.h_AW ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [net] at this
  have hIB : net.h_IB ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [net] at this
  have hIW : net.h_IW ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [net] at this
  have hAI : net.H_AI ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [net] at this
  have hw : w_b ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [w_b] at this
  have hpow : PowerConstraint net.P_total w_b := by
    rw [powerConstraint_iff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [net, w_b]; norm_num
  have hq : UnitModulusPhase q := unitModulusPhase_iff.mpr fun m ↦ by fin_cases m <;> simp [q]
  have hWg : effectiveWillieGain net q w_b = 0 := by
    simp [effectiveWillieGain_def, net, q, w_b, dotProduct, Fin.sum_univ_two]
  have hBg : effectiveBobGain net q w_b = 4 := by
    simp [effectiveBobGain_def, net, q, w_b, dotProduct, Fin.sum_univ_two]; norm_num
  have href : PerfectWCSIReformFeasible net q w_b :=
    perfectWCSIReformFeasible_iff.mpr ⟨by simp [hWg], hpow, hq⟩
  have hperf : PerfectWCSIPrimalFeasible net q w_b :=
    (perfectWCSIPrimalFeasible_iff_reform net zero_lt_one q w_b).mpr href
  have hrate : 0 < bobRate net q w_b := by
    rw [bobRate_def, hBg]
    exact Real.logb_pos one_lt_two (by norm_num [net])
  exact ⟨net, q, w_b, zero_lt_one, zero_lt_one, by norm_num, hAB, hAW, hIB, hIW, hAI, hw,
    hperf, href, hrate⟩

/-- **Proposition 1 repair non-vacuity witness**: a non-degenerate `IRSNetwork 2 1` where
`W_b = 1` has rank `2` and satisfies `SubProblem1SDPFeasible` with nonzero trace pairing `5`, so
`prop1_projection_repair` produces a rank-1 `W_bar` and recovers `w_b` with positive `bobRate`. -/
theorem prop1_repair_nonvacuity_witness :
    ∃ (net : IRSNetwork 2 1) (q : Fin 1 → ℂ) (W_b : Matrix (Fin 2) (Fin 2) ℂ),
      0 < net.σB_sq ∧ 0 < net.σW_sq ∧ 0 < net.P_total ∧ UnitModulusPhase q ∧
      SubProblem1SDPFeasible net q W_b ∧ W_b.rank = 2 ∧
      Matrix.hermTraceInner (effectiveBobOuter net q) W_b ≠ 0 ∧
      let W_bar := alg1Projection net q W_b
      SubProblem1SDPFeasible net q W_bar ∧ W_bar.rank = 1 ∧
        Matrix.hermTraceInner (effectiveBobOuter net q) W_bar =
          Matrix.hermTraceInner (effectiveBobOuter net q) W_b ∧
        ∃ w_b : EuclideanSpace ℂ (Fin 2),
          W_bar = Matrix.vecMulVec w_b.ofLp (star w_b.ofLp) ∧ SubProblem1Feasible net q w_b ∧
          0 < bobRate net q w_b := by
  let net : IRSNetwork 2 1 :=
    { h_AB := WithLp.toLp 2 ![1, 0]
      h_AW := WithLp.toLp 2 ![-1, -1]
      h_IB := WithLp.toLp 2 ![1]
      h_IW := WithLp.toLp 2 ![1]
      H_AI := Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℂ)
      σB_sq := 1
      σW_sq := 1
      P_total := 2 }
  let q : Fin 1 → ℂ := ![1]
  let W_b : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hq : UnitModulusPhase q := unitModulusPhase_iff.mpr fun m ↦ by fin_cases m; simp [q]
  have hWr : effectiveWillieRow net q = 0 := by
    ext j; fin_cases j <;> simp [effectiveWillieRow_apply, net, q]
  have hW_tr : Matrix.hermTraceInner (effectiveWillieOuter net q) W_b = 0 := by
    simp [effectiveWillieOuter_def, hWr, Matrix.hermTraceInner_def]
  have hFeas : SubProblem1SDPFeasible net q W_b := subProblem1SDPFeasible_iff.mpr
    ⟨Matrix.PosSemidef.one, hW_tr, by simp [W_b, net]⟩
  have hrk2 : W_b.rank = 2 := by
    rw [show W_b = (1 : Matrix (Fin 2) (Fin 2) ℂ) from rfl, Matrix.rank_one, Fintype.card_fin]
  have hB_tr : Matrix.hermTraceInner (effectiveBobOuter net q) W_b = 5 := by
    rw [Matrix.hermTraceInner_def, effectiveBobOuter_def]
    simp [W_b, Matrix.trace, Fin.sum_univ_two, Matrix.vecMulVec_apply,
      effectiveBobRow_apply, net, q]
    norm_num
  have hObj : Matrix.hermTraceInner (effectiveBobOuter net q) W_b ≠ 0 := by
    rw [hB_tr]; norm_num
  obtain ⟨hFeas', hrk1, _, hobj', w_b, hw_eq, hw_feas, hw_gain⟩ :=
    prop1_projection_repair net q hFeas hObj
  have hrate : 0 < bobRate net q w_b := by
    rw [bobRate_def, hw_gain, hB_tr]
    exact Real.logb_pos one_lt_two (by norm_num [net])
  exact ⟨net, q, W_b, zero_lt_one, zero_lt_one, by norm_num, hq, hFeas, hrk2, hObj,
    hFeas', hrk1, hobj', w_b, hw_eq, hw_feas, hrate⟩

private lemma klUnitRatio_one_add_le_sq {x : ℝ} (hx : 0 ≤ x) :
    klUnitRatio (1 + x) ≤ x ^ 2 := by
  have hx1 : 0 < 1 + x := by linarith
  have hlog := Real.log_le_sub_one_of_pos hx1
  rw [klUnitRatio_def]
  have h1 : (1 + x)⁻¹ + x - 1 = x ^ 2 / (1 + x) := by
    field_simp [hx1.ne']; ring
  have h2 : x ^ 2 / (1 + x) ≤ x ^ 2 := div_le_self (sq_nonneg x) (by linarith)
  linarith

private lemma klUnitRatio_inv_one_add_le_sq {x : ℝ} (hx : 0 ≤ x) :
    klUnitRatio (1 + x)⁻¹ ≤ x ^ 2 := by
  have hx1 : 0 < 1 + x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx1)
  rw [klUnitRatio_def, inv_inv]
  have h1 : (1 + x)⁻¹ + x - 1 = x ^ 2 / (1 + x) := by
    field_simp [hx1.ne']; ring
  have h2 : x ^ 2 / (1 + x) ≤ x ^ 2 := div_le_self (sq_nonneg x) (by linarith)
  linarith

/-- **Robust covertness non-vacuity witness**: non-degenerate `IRSNetwork 2 2` and
`WCSIUncertainty 2 2` (`ε = 1 / 10`, `v_IW = v_AW = 1 / 100`) jointly inhabiting
`RobustReverseKLFeasible`, `RobustPrimalFeasible`, rank-1 `SubProblem5DirectJointFeasible`,
and exact positive rate `bobRate = 1 > 0`. -/
theorem robustCovert_nonvacuity_witness :
    ∃ (net : IRSNetwork 2 2) (u : WCSIUncertainty 2 2) (q : Fin 2 → ℂ)
      (w_b : EuclideanSpace ℂ (Fin 2)),
      let ε : ℝ := 1 / 10
      0 < net.σB_sq ∧ 0 < net.σW_sq ∧ 0 < net.P_total ∧
      net.h_AB ≠ 0 ∧ net.h_AW ≠ 0 ∧ net.h_IB ≠ 0 ∧ net.h_IW ≠ 0 ∧ net.H_AI ≠ 0 ∧
      w_b ≠ 0 ∧ u.v_IW = 1 / 100 ∧ u.v_AW = 1 / 100 ∧
      RobustReverseKLFeasible net u ε q w_b ∧
      RobustPrimalFeasible net u ε q w_b ∧
      SubProblem5DirectJointFeasible net u q ε
        (Matrix.vecMulVec (wHat w_b) (star (wHat w_b))) ∧
      bobRate net q w_b = 1 ∧ 0 < bobRate net q w_b := by
  let net : IRSNetwork 2 2 :=
    { h_AB := WithLp.toLp 2 ![1, -1]
      h_AW := WithLp.toLp 2 ![-1, -1]
      h_IB := WithLp.toLp 2 ![1, 1]
      h_IW := WithLp.toLp 2 ![1, 1]
      H_AI := 1
      σB_sq := 1
      σW_sq := 1
      P_total := 1 }
  let u : WCSIUncertainty 2 2 :=
    { C_AW := 1
      C_IW := 1
      v_AW := 1 / 100
      v_IW := 1 / 100
      hCAW_psd := Matrix.PosSemidef.one
      hCIW_psd := Matrix.PosSemidef.one
      hvAW_pos := by norm_num
      hvIW_pos := by norm_num }
  let q : Fin 2 → ℂ := ![1, 1]
  let w_b : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let ε : ℝ := 1 / 10
  have hAB : net.h_AB ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [net] at this
  have hAW : net.h_AW ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [net] at this
  have hIB : net.h_IB ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [net] at this
  have hIW : net.h_IW ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [net] at this
  have hAI : net.H_AI ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0; simp [net] at this
  have hw : w_b ≠ 0 := fun h ↦ by
    have := congrFun (congrArg WithLp.ofLp h) 0; simp [w_b] at this
  have hpow : PowerConstraint net.P_total w_b := by
    rw [powerConstraint_iff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [net, w_b]; norm_num
  have hq : UnitModulusPhase q := unitModulusPhase_iff.mpr fun m ↦ by fin_cases m <;> simp [q]
  have hgain_sq (δIW δAW : Fin 2 → ℂ) :
      ‖effectiveWillieGain (perturbedWillieNet net δIW δAW) q w_b‖ ^ 2 ≤
        ((‖δIW 0‖ + ‖δAW 0‖) / 2) ^ 2 := by
    have hg : effectiveWillieGain (perturbedWillieNet net δIW δAW) q w_b =
        (star (δIW 0) + star (δAW 0)) / 2 := by
      simp [effectiveWillieGain_def, effectiveWillieRow_apply, net, q, w_b, dotProduct,
        Fin.sum_univ_two]
      ring
    rw [hg, norm_div, Complex.norm_ofNat]
    have htri : ‖star (δIW 0) + star (δAW 0)‖ ≤ ‖δIW 0‖ + ‖δAW 0‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_star, norm_star])
    gcongr
  have hjoint_bound :
      ∀ (δIW : Fin 2 → ℂ) (δAW : Fin 2 → ℂ),
        (star δIW ⬝ᵥ u.C_IW *ᵥ δIW).re + (star δAW ⬝ᵥ u.C_AW *ᵥ δAW).re ≤ u.v_IW + u.v_AW →
        ‖effectiveWillieGain (perturbedWillieNet net δIW δAW) q w_b‖ ^ 2 ≤ 1 / 100 := by
    intro δIW δAW hball
    have hsum : ‖δIW 0‖ ^ 2 + ‖δAW 0‖ ^ 2 ≤ 1 / 50 := by
      have hre (δ : Fin 2 → ℂ) :
          (star δ ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ δ).re = ‖δ 0‖ ^ 2 + ‖δ 1‖ ^ 2 := by
        simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.add_re,
          Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im, neg_mul,
          sub_neg_eq_add]
        simp only [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      have h1 := hre δIW; have h2 := hre δAW
      dsimp only [u] at hball
      nlinarith [sq_nonneg ‖δIW 1‖, sq_nonneg ‖δAW 1‖]
    have hcs : ((‖δIW 0‖ + ‖δAW 0‖) / 2) ^ 2 ≤ (‖δIW 0‖ ^ 2 + ‖δAW 0‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖δIW 0‖ - ‖δAW 0‖)]
    exact (hgain_sq δIW δAW).trans (hcs.trans (by linarith))
  have hjoint_kl :
      ∀ (δIW : Fin 2 → ℂ) (δAW : Fin 2 → ℂ),
        (star δIW ⬝ᵥ u.C_IW *ᵥ δIW).re + (star δAW ⬝ᵥ u.C_AW *ᵥ δAW).re ≤ u.v_IW + u.v_AW →
        (klDiv (willieLawNull (perturbedWillieNet net δIW δAW))
          (willieLawAlt (perturbedWillieNet net δIW δAW) q w_b)).toReal ≤ 2 * ε ^ 2 := by
    intro δIW δAW hball
    let x := ‖effectiveWillieGain (perturbedWillieNet net δIW δAW) q w_b‖ ^ 2
    have hx0 : 0 ≤ x := sq_nonneg _
    have hx_le : x ≤ 1 / 100 := hjoint_bound δIW δAW hball
    have hσW' : 0 < (perturbedWillieNet net δIW δAW).σW_sq := by
      dsimp only [net]; rw [perturbedWillieNet_σW_sq]; exact zero_lt_one
    rw [toReal_klDiv_willieLawNull_willieLawAlt _ hσW', willieVarNull_def,
      willieVarAlt_def, perturbedWillieNet_σW_sq, show (net.σW_sq : ℝ) = 1 from rfl, div_one,
      one_div, add_comm x 1, ← klUnitRatio_def]
    calc klUnitRatio (1 + x) ≤ x ^ 2 := klUnitRatio_one_add_le_sq hx0
      _ ≤ (1 / 100 : ℝ) ^ 2 := by gcongr
      _ ≤ 2 * ε ^ 2 := by dsimp only [ε]; norm_num
  have hrev_kl : RobustReverseKLFeasible net u ε q w_b := by
    refine robustReverseKLFeasible_iff.mpr ⟨fun δIW hIW δAW hAW ↦ ?_, hpow, hq⟩
    have hball : (star δIW ⬝ᵥ u.C_IW *ᵥ δIW).re + (star δAW ⬝ᵥ u.C_AW *ᵥ δAW).re ≤
        u.v_IW + u.v_AW := by
      rw [mem_ellipsoidSet_iff] at hIW hAW; linarith
    let x := ‖effectiveWillieGain (perturbedWillieNet net δIW δAW) q w_b‖ ^ 2
    have hx0 : 0 ≤ x := sq_nonneg _
    have hx_le : x ≤ 1 / 100 := hjoint_bound δIW δAW hball
    have hσW' : 0 < (perturbedWillieNet net δIW δAW).σW_sq := by
      dsimp only [net]; rw [perturbedWillieNet_σW_sq]; exact zero_lt_one
    rw [toReal_klDiv_willieLawAlt_willieLawNull _ hσW', willieVarNull_def,
      willieVarAlt_def, perturbedWillieNet_σW_sq, show (net.σW_sq : ℝ) = 1 from rfl, div_one,
      add_comm x 1, ← inv_div (1 + x) 1, div_one,
      show Real.log (1 + x)⁻¹ + (1 + x) - 1 = klUnitRatio (1 + x)⁻¹ by
        rw [klUnitRatio_def, inv_inv]]
    calc klUnitRatio (1 + x)⁻¹ ≤ x ^ 2 := klUnitRatio_inv_one_add_le_sq hx0
      _ ≤ (1 / 100 : ℝ) ^ 2 := by gcongr
      _ ≤ 2 * ε ^ 2 := by dsimp only [ε]; norm_num
  have hprimal : RobustPrimalFeasible net u ε q w_b :=
    robustPrimalFeasible_of_robustReverseKLFeasible net zero_lt_one u ε q w_b hrev_kl
  have hLMI : SubProblem5DirectJointFeasible net u q ε
      (Matrix.vecMulVec (wHat w_b) (star (wHat w_b))) :=
    (subProblem5_directJointLMI_rankOne_iff net zero_lt_one u q ε w_b).mpr ⟨hpow, hjoint_kl⟩
  have hrate1 : bobRate net q w_b = 1 := by
    have hbg : effectiveBobGain net q w_b = 1 := by
      simp [effectiveBobGain_def, effectiveBobRow_apply, net, q, w_b, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [bobRate_def, hbg, norm_one, one_pow, show (net.σB_sq : ℝ) = 1 from rfl, div_one,
      show (1 + 1 : ℝ) = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
  exact ⟨net, u, q, w_b, zero_lt_one, zero_lt_one, zero_lt_one, hAB, hAW, hIB, hIW, hAI, hw, rfl,
    rfl, hrev_kl, hprimal, hLMI, hrate1, by linarith⟩

/-- **Willie detection performance non-vacuity witness**: under `sectionFiveNet`, choosing an
unaligned beamformer produces `willieVarNull < willieVarAlt`, so `P_FA < P_MD` and
`P_FA + P_MD = 1 - covertTV`. -/
theorem willieLRT_nonvacuity_witness :
    ∃ (q : Fin 4 → ℂ) (w_b : EuclideanSpace ℂ (Fin 4)),
      let lam₀ := willieVarNull sectionFiveNet
      let lam₁ := willieVarAlt sectionFiveNet q w_b
      0 < lam₀ ∧ lam₀ < lam₁ ∧
      willieFalseAlarm lam₀ lam₁ < willieMissDetection lam₀ lam₁ ∧
      willieFalseAlarm lam₀ lam₁ + willieMissDetection lam₀ lam₁ =
        1 - covertTV (willieLawNull sectionFiveNet) (willieLawAlt sectionFiveNet q w_b) := by
  let q : Fin 4 → ℂ := fun _ ↦ 1
  let s : ℝ := Real.sqrt sectionFiveNet.P_total
  have hPt : (0 : ℝ) < sectionFiveNet.P_total := by simp [sectionFiveNet]
  have hs : 0 < s := Real.sqrt_pos.mpr hPt
  let w_b : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![(s : ℂ), 0, 0, 0]
  have hσW : 0 < sectionFiveNet.σW_sq := by simp [sectionFiveNet]
  have hdist := sectionFiveDistSq_eq
  have hplAI : 0 < pathLoss ((10 : ℝ) ^ (-3 : ℤ)) 1
      (Real.sqrt (linkDistSq sectionFivePositions.1 sectionFivePositions.2.2.2)) (11 / 5) :=
    pathLoss_pos _ (by positivity) zero_lt_one hdist.2.2.2.2.2.2.2.1
  have hplIW : 0 < pathLoss ((10 : ℝ) ^ (-3 : ℤ)) 1
      (Real.sqrt (linkDistSq sectionFivePositions.2.2.2 sectionFivePositions.2.2.1)) 3 :=
    pathLoss_pos _ (by positivity) zero_lt_one hdist.2.2.2.2.2.2.2.2.2
  have hplAW : 0 < pathLoss ((10 : ℝ) ^ (-3 : ℤ)) 1
      (Real.sqrt (linkDistSq sectionFivePositions.1 sectionFivePositions.2.2.1)) 3 :=
    pathLoss_pos _ (by positivity) zero_lt_one hdist.2.2.2.2.2.2.1
  have hR4 : (0 : ℝ) < Real.sqrt ((4 : ℝ) / (1 + 4)) := Real.sqrt_pos.mpr (by norm_num)
  have hwg_pos : 0 < (effectiveWillieGain sectionFiveNet q w_b).re := by
    have hrow : effectiveWillieRow sectionFiveNet q 0 =
        ((4 * (pathLoss ((10 : ℝ) ^ (-3 : ℤ)) 1
          (Real.sqrt (linkDistSq sectionFivePositions.2.2.2 sectionFivePositions.2.2.1)) 3 *
          Real.sqrt ((4 : ℝ) / (1 + 4))) *
          (pathLoss ((10 : ℝ) ^ (-3 : ℤ)) 1
          (Real.sqrt (linkDistSq sectionFivePositions.1 sectionFivePositions.2.2.2)) (11 / 5) *
          Real.sqrt ((4 : ℝ) / (1 + 4))) +
          pathLoss ((10 : ℝ) ^ (-3 : ℤ)) 1
          (Real.sqrt (linkDistSq sectionFivePositions.1 sectionFivePositions.2.2.1)) 3 : ℝ) :
          ℂ) := by
      simp only [effectiveWillieRow_apply, sectionFiveNet, q, ricianChannel_def, Matrix.smul_apply,
        Matrix.add_apply, Matrix.zero_apply, Matrix.of_apply, smul_eq_mul, mul_zero, add_zero,
        Matrix.vecMulVec_apply, Pi.star_apply, ulaSteeringVector_apply, Real.sin_zero,
        Real.sin_pi, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, star_one,
        mul_one, star_mul', RCLike.star_def, Complex.conj_ofReal, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, Matrix.cons_val_zero]
      push_cast; ring
    have hg_eq : effectiveWillieGain sectionFiveNet q w_b =
        effectiveWillieRow sectionFiveNet q 0 * (s : ℂ) := by
      simp [effectiveWillieGain_def, dotProduct, Fin.sum_univ_four, w_b]
    rw [hg_eq, hrow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (add_pos (mul_pos (mul_pos (by norm_num) (mul_pos hplIW hR4))
      (mul_pos hplAI hR4)) hplAW) hs
  have hne0 : effectiveWillieGain sectionFiveNet q w_b ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hwg_pos; exact hwg_pos.false
  have hlam0 : 0 < willieVarNull sectionFiveNet := willieVarNull_pos sectionFiveNet hσW
  have hlt : willieVarNull sectionFiveNet < willieVarAlt sectionFiveNet q w_b := by
    rw [willieVarNull_def, willieVarAlt_def]
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hne0)]
  exact ⟨q, w_b, hlam0, hlt, willieFalseAlarm_lt_willieMissDetection hlam0 hlt,
    by rw [willieLawNull_def, willieLawAlt_def]
       exact willieFalseAlarm_add_willieMissDetection hlam0 hlt⟩

end NonVacuityWitnesses

end Papers.arxiv_2109_00324

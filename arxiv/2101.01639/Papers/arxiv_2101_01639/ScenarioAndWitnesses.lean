module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Nazari, Gonzalo Seco-Granados,
   Pontus Johannisson, Henk Wymeersch, "3D Orientation Estimation with Multiple 5G mmWave Base
   Stations", arXiv:2101.01639 (v1), https://arxiv.org/abs/2101.01639. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01639.ManifoldEstimation
public import Papers.arxiv_2101_01639.OrientationFIM

/-!
# Simulation Geometry and Intended-Domain Non-Vacuity Witnesses

Formalization of the concrete two- and three-base-station geometry from Section V-A/V-B
(`\label{sec:results}`) and non-degenerate intended-domain satisfiability witnesses connecting all
main theorems across `SystemModel`, `VonMisesFIM`, `OrientationFIM`, and `ManifoldEstimation`.

## Main declarations

* `simUEPos`, `simBS1Pos`, `simBS2Pos`, `simBS3Pos`, `simBenchmarkRot`: exact positions
  $\mathbf{p} = [50, 0, -5]^\top$, $\mathbf{p}_1 = [0, 0, 0]^\top$,
  $\mathbf{p}_2 = [0, 50, 0]^\top$, $\mathbf{p}_3 = [50, 50, 0]^\top$ and benchmark rotation
  $\mathbf{R}(0.6\pi, 0, -0.8\pi)$ from Section V.
* `simBS1_ne_simUE`, `simBS2_ne_simUE`, `simBS1_simBS2_not_collinear`: proof that the Section V
  2-BS configuration satisfies the non-collinearity and non-coincidence hypotheses of
  `eq_of_aoa_eq_two_noncollinear_bs`.
* `witness_two_bs_identifiability`: concrete non-identity $\mathrm{SO}(3)$ identifiability check on
  `simBS1Pos` and `simBS2Pos`.
* `witness_orientationErrorBound_tight`: concrete 3-outcome probability space witness at a
  non-identity rotation $\mathbf{R} \in \mathrm{SO}(3)$ where all hypotheses of
  `orientationErrorBound_le_sqrt_frobenius_mse` hold jointly and achieve equality
  $\mathrm{OEB} = \sqrt{3} = \sqrt{\mathbb{E}[\Vert \hat{\mathbf{R}} - \mathbf{R} \Vert_F^2]}$.
* `witness_mlObjective_grad_and_step`: concrete check on the Section V geometry that the ML
  gradient hypothesis bundle (`hel`, `haz`, `hp`) is jointly satisfied at `simBenchmarkRot` and
  a Riemannian gradient step remains in $\mathrm{SO}(3)$.

## Source correspondence

* Section V-A & Section V-B (`sec:results`): `simUEPos`, `simBS1Pos`, `simBS2Pos`, `simBS3Pos`,
  `simBenchmarkRot`, `simBS1_simBS2_not_collinear`.
* Cross-module intended-domain witnesses: `witness_two_bs_identifiability`,
  `witness_orientationErrorBound_tight`, `witness_mlObjective_grad_and_step`.
-/

@[expose] public section

namespace Papers.arxiv_2101_01639

open Matrix MeasureTheory EuclideanSpace
open scoped Real

/-! ### 1. Section V Simulation Scenario Positions and Benchmark Rotation -/

/-- Simulation UE position $\mathbf{p} = [50, 0, -5]^\top$ from Section V-A. -/
noncomputable def simUEPos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![50, 0, -5]

/-- Base station 1 position $\mathbf{p}_1 = [0, 0, 0]^\top$ from Section V-A. -/
noncomputable def simBS1Pos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 0]

/-- Base station 2 position $\mathbf{p}_2 = [0, 50, 0]^\top$ from Section V-A. -/
noncomputable def simBS2Pos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 50, 0]

/-- Base station 3 position $\mathbf{p}_3 = [50, 50, 0]^\top$ from Section V-B. -/
noncomputable def simBS3Pos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![50, 50, 0]

/-- Benchmark UE rotation $\mathbf{R}(0.6\pi, 0, -0.8\pi)$ from Section V-B. -/
noncomputable def simBenchmarkRot : Matrix (Fin 3) (Fin 3) ℝ :=
  eulerZYX (0.6 * Real.pi) 0 (-0.8 * Real.pi)

/-- `simBenchmarkRot` lies in $\mathrm{SO}(3)$ and is not the identity matrix. -/
theorem simBenchmarkRot_mem_so3_and_ne_one :
    simBenchmarkRot ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      simBenchmarkRot ≠ 1 := by
  refine ⟨eulerZYX_mem_specialOrthogonalGroup _ _ _, ?_⟩
  intro h
  have h22 := congr_fun (congr_fun h 2) 2
  rw [simBenchmarkRot, eulerZYX_apply] at h22
  simp only [Real.cos_zero, one_mul, Matrix.one_apply_eq] at h22
  have hle : Real.cos (-0.8 * Real.pi) ≤ 0 := by
    rw [show (-0.8 : ℝ) * Real.pi = -(0.8 * Real.pi) by ring, Real.cos_neg]
    have hlo : Real.pi / 2 ≤ 0.8 * Real.pi := by linarith [Real.pi_pos]
    have hhi : 0.8 * Real.pi ≤ Real.pi + Real.pi / 2 := by linarith [Real.pi_pos]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hlo hhi
  linarith

/-- Base station 1 is distinct from the simulation UE position. -/
theorem simBS1_ne_simUE : simBS1Pos ≠ simUEPos := by
  intro h
  have h0 := congr_fun (congrArg WithLp.ofLp h) 0
  simp [simBS1Pos, simUEPos] at h0

/-- Base station 2 is distinct from the simulation UE position. -/
theorem simBS2_ne_simUE : simBS2Pos ≠ simUEPos := by
  intro h
  have h1 := congr_fun (congrArg WithLp.ofLp h) 1
  simp [simBS2Pos, simUEPos] at h1

/-- Base stations 1 and 2 are not collinear with the simulation UE position. -/
theorem simBS1_simBS2_not_collinear :
    ¬ ∃ c : ℝ, (simBS1Pos - simUEPos).ofLp = c • (simBS2Pos - simUEPos).ofLp := by
  rintro ⟨c, hc⟩
  have h0 := congr_fun hc 0
  have h1 := congr_fun hc 1
  simp [simBS1Pos, simBS2Pos, simUEPos] at h0 h1
  linarith

/-! ### 2. Intended-Domain Non-Vacuity Witnesses -/

/-- Any rotation in $\mathrm{SO}(3)$ producing the same 2-BS AoAs as `simBenchmarkRot` at
`simUEPos`, `simBS1Pos`, `simBS2Pos` must equal `simBenchmarkRot`. -/
theorem witness_two_bs_identifiability {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hel₁ : aoaEl R simUEPos simBS1Pos = aoaEl simBenchmarkRot simUEPos simBS1Pos)
    (haz₁ : aoaAz R simUEPos simBS1Pos = aoaAz simBenchmarkRot simUEPos simBS1Pos)
    (hel₂ : aoaEl R simUEPos simBS2Pos = aoaEl simBenchmarkRot simUEPos simBS2Pos)
    (haz₂ : aoaAz R simUEPos simBS2Pos = aoaAz simBenchmarkRot simUEPos simBS2Pos) :
    R = simBenchmarkRot :=
  eq_of_aoa_eq_two_noncollinear_bs simBS1_ne_simUE simBS2_ne_simUE
    simBS1_simBS2_not_collinear hR simBenchmarkRot_mem_so3_and_ne_one.1
    hel₁ haz₁ hel₂ haz₂

/-- Concrete 3-outcome probability space witness at `simBenchmarkRot` satisfying every hypothesis
of `orientationErrorBound_le_sqrt_frobenius_mse` jointly and achieving strict equality
$\mathrm{OEB} = \sqrt{3} = \sqrt{\mathbb{E}[\Vert \hat{\mathbf{R}} - \mathbf{R} \Vert_F^2]}$. -/
theorem witness_orientationErrorBound_tight :
    ∃ (μ : Measure (Fin 3)) (_ : IsProbabilityMeasure μ)
      (RHat : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → (Fin 9 → ℝ)),
      (∀ i j, Integrable (fun ω ↦ (vecMat3 (RHat ω) i - vecMat3 simBenchmarkRot i) *
        (vecMat3 (RHat ω) j - vecMat3 simBenchmarkRot j)) μ) ∧
      (∀ i j, Integrable (fun ω ↦ (vecMat3 (RHat ω) i - vecMat3 simBenchmarkRot i) * s ω j) μ) ∧
      (∀ i j, Integrable (fun ω ↦ s ω i * s ω j) μ) ∧
      errorScoreCrossCov μ (vecMat3 simBenchmarkRot) (fun ω ↦ vecMat3 (RHat ω)) s *
        nullSpaceBasisMat simBenchmarkRot = nullSpaceBasisMat simBenchmarkRot ∧
      ((nullSpaceBasisMat simBenchmarkRot)ᵀ * scoreFisherInfoMatrix μ s *
        nullSpaceBasisMat simBenchmarkRot).PosDef ∧
      0 < orientationErrorBound simBenchmarkRot (scoreFisherInfoMatrix μ s) ∧
      orientationErrorBound simBenchmarkRot (scoreFisherInfoMatrix μ s) =
        Real.sqrt (∫ ω, ((RHat ω - simBenchmarkRot)ᵀ *
          (RHat ω - simBenchmarkRot)).trace ∂μ) := by
  let μ : Measure (Fin 3) := (1 / 3 : ENNReal) • Measure.count
  have hprob : IsProbabilityMeasure μ :=
    ⟨by
      simp only [μ, smul_apply, smul_eq_mul, Measure.count_univ,
        ENat.card_eq_coe_natCard, Nat.card_fin, one_div, Nat.cast_ofNat]
      exact ENNReal.inv_mul_cancel (by norm_num : (3 : ENNReal) ≠ 0)
        (by norm_num : (3 : ENNReal) ≠ ⊤)⟩
  let M := nullSpaceBasisMat simBenchmarkRot
  let c : ℝ := Real.sqrt (3 / 2 : ℝ)
  let s : Fin 3 → (Fin 9 → ℝ) := fun ω i ↦ c * M i ω
  let RHat : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun ω ↦ simBenchmarkRot + unvecMat3 (s ω)
  have hM_gram : Mᵀ * M = (2 : ℝ) • 1 :=
    transpose_mul_nullSpaceBasisMat (transpose_mul_self_of_mem_so3
      simBenchmarkRot_mem_so3_and_ne_one.1)
  have hint_fn : ∀ f : Fin 3 → ℝ, Integrable f μ := fun f ↦ Integrable.of_finite
  have hsum_int : ∀ f : Fin 3 → ℝ, (∫ ω, f ω ∂μ) = (1 / 3 : ℝ) * ∑ ω : Fin 3, f ω := by
    intro f
    rw [integral_fintype (hint_fn f)]
    simp only [μ, Measure.real_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    rw [← Finset.mul_sum]
  have hc_sq : c ^ 2 = (3 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hFIM : scoreFisherInfoMatrix μ s = (1 / 2 : ℝ) • (M * Mᵀ) := by
    ext i j
    rw [scoreFisherInfoMatrix_apply, hsum_int]
    simp only [s, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    have hfac : (∑ ω : Fin 3, (c * M i ω) * (c * M j ω)) =
        c ^ 2 * ∑ ω : Fin 3, M i ω * M j ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      ring
    rw [hfac, hc_sq]
    ring
  have he_eq : ∀ ω i, vecMat3 (RHat ω) i - vecMat3 simBenchmarkRot i = s ω i := by
    intro ω i
    have hlin : vecMat3 (RHat ω) = vecMat3 simBenchmarkRot + vecMat3 (unvecMat3 (s ω)) :=
      vecMat3LinearEquiv.map_add _ _
    have hlin_i := congr_fun hlin i
    rw [vecMat3_unvecMat3] at hlin_i
    change vecMat3 (RHat ω) i = vecMat3 simBenchmarkRot i + s ω i at hlin_i
    linarith
  have hcross : errorScoreCrossCov μ (vecMat3 simBenchmarkRot)
      (fun ω ↦ vecMat3 (RHat ω)) s = scoreFisherInfoMatrix μ s := by
    ext i j
    simp only [errorScoreCrossCov_apply, scoreFisherInfoMatrix_apply, he_eq]
  have herr : errorCovariance μ (vecMat3 simBenchmarkRot) (fun ω ↦ vecMat3 (RHat ω)) =
      scoreFisherInfoMatrix μ s := by
    ext i j
    simp only [errorCovariance_apply, scoreFisherInfoMatrix_apply, he_eq]
  have hunb : errorScoreCrossCov μ (vecMat3 simBenchmarkRot)
      (fun ω ↦ vecMat3 (RHat ω)) s * M = M := by
    rw [hcross, hFIM, Matrix.smul_mul, Matrix.mul_assoc, hM_gram, Matrix.mul_smul,
      Matrix.mul_one, smul_smul]
    norm_num
  have hgram_fim : Mᵀ * scoreFisherInfoMatrix μ s * M = (2 : ℝ) • 1 := by
    calc Mᵀ * scoreFisherInfoMatrix μ s * M
        = (1 / 2 : ℝ) • ((Mᵀ * M) * (Mᵀ * M)) := by
          rw [hFIM, Matrix.mul_smul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = (1 / 2 : ℝ) • (((2 : ℝ) • 1) * ((2 : ℝ) • 1)) := by rw [hM_gram]
      _ = (2 : ℝ) • 1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, smul_smul]
          norm_num
  have hpos : (Mᵀ * scoreFisherInfoMatrix μ s * M).PosDef := by
    rw [hgram_fim]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hcon_eq : constrainedOrientationFIMInv simBenchmarkRot (scoreFisherInfoMatrix μ s) =
      scoreFisherInfoMatrix μ s := by
    rw [constrainedOrientationFIMInv_def]
    dsimp only
    change M * (Mᵀ * scoreFisherInfoMatrix μ s * M)⁻¹ * Mᵀ = scoreFisherInfoMatrix μ s
    rw [hgram_fim]
    have hinv : ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = (1 / 2 : ℝ) • 1 := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
      norm_num
    rw [hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hFIM]
  have htr_eq : (constrainedOrientationFIMInv simBenchmarkRot (scoreFisherInfoMatrix μ s)).trace =
      3 := by
    have htr_mm : (M * Mᵀ).trace = 6 := by
      calc (M * Mᵀ).trace = (Mᵀ * M).trace := Matrix.trace_mul_comm M Mᵀ
        _ = ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace := by rw [hM_gram]
        _ = 6 := by simp; norm_num
    rw [hcon_eq, hFIM, Matrix.trace_smul, smul_eq_mul, htr_mm]
    norm_num
  have hle := orientationErrorBound_le_sqrt_frobenius_mse μ simBenchmarkRot RHat s
    (fun i j ↦ hint_fn _) (fun i j ↦ hint_fn _) (fun i j ↦ hint_fn _) hunb hpos
  have herr_tr : (∫ ω, ((RHat ω - simBenchmarkRot)ᵀ * (RHat ω - simBenchmarkRot)).trace ∂μ) =
      (constrainedOrientationFIMInv simBenchmarkRot (scoreFisherInfoMatrix μ s)).trace := by
    rw [← trace_errorCovariance_vecMat3_frobenius μ simBenchmarkRot RHat (fun k ↦ hint_fn _),
      herr, hcon_eq]
  refine ⟨μ, hprob, RHat, s,
    fun i j ↦ hint_fn _, fun i j ↦ hint_fn _, fun i j ↦ hint_fn _,
    hunb, hpos, ?_, ?_⟩
  · rw [orientationErrorBound_def, htr_eq]
    exact Real.sqrt_pos.mpr (by norm_num)
  · rw [herr_tr, orientationErrorBound_def]

/-- Concrete check on the Section V-A 2-BS scenario (`simUEPos`, `simBS1Pos`, `simBS2Pos`) that
the ML gradient hypotheses (`hel`, `haz`, `hp`) hold jointly at `simBenchmarkRot ∈ SO(3)` and
a Riemannian gradient step stays on $\mathrm{SO}(3)$. -/
theorem witness_mlObjective_grad_and_step
    (κEl κAz elHat azHat : Fin 2 → ℝ) (ε : ℝ) :
    let pBS : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![simBS1Pos, simBS2Pos]
    HasFDerivAt (mlObjectiveUnitDir simUEPos pBS κEl κAz elHat azHat)
      (frobInnerCLM (mlObjectiveGrad simUEPos pBS κEl κAz elHat azHat simBenchmarkRot))
      simBenchmarkRot ∧
      riemannianGradStep (mlObjectiveGrad simUEPos pBS κEl κAz elHat azHat) ε simBenchmarkRot ∈
        Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  intro pBS
  have hp : ∀ m : Fin 2, pBS m ≠ simUEPos := by
    intro m
    fin_cases m
    · exact simBS1_ne_simUE
    · exact simBS2_ne_simUE
  have hnorm1 : ‖simUEPos - simBS1Pos‖ = Real.sqrt 2525 := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [simUEPos, simBS1Pos, Fin.sum_univ_three]
    norm_num
  have hnorm2 : ‖simUEPos - simBS2Pos‖ = Real.sqrt 5025 := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [simUEPos, simBS2Pos, Fin.sum_univ_three]
    norm_num
  have hsin_06_pos : 0 < Real.sin (0.6 * Real.pi) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_ <;> linarith [Real.pi_pos]
  have hcos_08_neg : Real.cos (0.8 * Real.pi) < 0 := by
    refine Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_ <;> linarith [Real.pi_pos]
  have hsin_08_pos : 0 < Real.sin (0.8 * Real.pi) := by
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_ <;> linarith [Real.pi_pos]
  have hneg08 : (-0.8 : ℝ) * Real.pi = -(0.8 * Real.pi) := by ring
  have hR_01 : simBenchmarkRot 0 1 = -(Real.sin (0.6 * Real.pi) * Real.cos (0.8 * Real.pi)) := by
    rw [simBenchmarkRot, eulerZYX_apply]
    simp [hneg08, Real.cos_neg]
  have hR_11 : simBenchmarkRot 1 1 = Real.cos (0.6 * Real.pi) * Real.cos (0.8 * Real.pi) := by
    rw [simBenchmarkRot, eulerZYX_apply]
    simp [hneg08, Real.cos_neg]
  have hR_21 : simBenchmarkRot 2 1 = -Real.sin (0.8 * Real.pi) := by
    rw [simBenchmarkRot, eulerZYX_apply]
    simp [hneg08, Real.sin_neg]
  have hcoord : ∀ j : Fin 3, ∀ v : Fin 3 → ℝ,
      (simBenchmarkRotᵀ *ᵥ v) j =
        simBenchmarkRot 0 j * v 0 + simBenchmarkRot 1 j * v 1 + simBenchmarkRot 2 j * v 2 := by
    intro j v
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three, Fin.isValue]
  have hv0_1_pos :
      0 < (simBenchmarkRotᵀ *ᵥ (unitDirFromBS simUEPos (pBS 0)).ofLp) 1 := by
    have hp0 : pBS 0 = simBS1Pos := rfl
    rw [hp0, hcoord, unitDirFromBS_def, hR_01, hR_11, hR_21]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, simUEPos, simBS1Pos,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sub_zero, Fin.isValue]
    rw [show ‖!₂[(50 : ℝ), 0, -5] - !₂[0, 0, 0]‖ = Real.sqrt 2525 from hnorm1]
    have hpos1 : 0 < Real.sqrt 2525 := Real.sqrt_pos.mpr (by norm_num)
    have t1 : 0 < -(Real.sin (0.6 * Real.pi) * Real.cos (0.8 * Real.pi)) *
        ((Real.sqrt 2525)⁻¹ * 50) := by
      have h1 : 0 < -(Real.sin (0.6 * Real.pi) * Real.cos (0.8 * Real.pi)) :=
        neg_pos.mpr (mul_neg_of_pos_of_neg hsin_06_pos hcos_08_neg)
      positivity
    have t2 : 0 < -Real.sin (0.8 * Real.pi) * ((Real.sqrt 2525)⁻¹ * -5) := by
      have heq : -Real.sin (0.8 * Real.pi) * ((Real.sqrt 2525)⁻¹ * -5) =
          Real.sin (0.8 * Real.pi) * ((Real.sqrt 2525)⁻¹ * 5) := by ring
      rw [heq]
      positivity
    linarith
  have hv1_1_pos :
      0 < (simBenchmarkRotᵀ *ᵥ (unitDirFromBS simUEPos (pBS 1)).ofLp) 1 := by
    have hp1 : pBS 1 = simBS2Pos := rfl
    rw [hp1, hcoord, unitDirFromBS_def, hR_01, hR_11, hR_21]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, simUEPos, simBS2Pos,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sub_zero, Fin.isValue]
    rw [show ‖!₂[(50 : ℝ), 0, -5] - !₂[0, 50, 0]‖ = Real.sqrt 5025 from hnorm2]
    have hpos2 : 0 < Real.sqrt 5025 := Real.sqrt_pos.mpr (by norm_num)
    have hcos06 : Real.cos (0.6 * Real.pi) = -Real.sin (0.1 * Real.pi) := by
      rw [show (0.6 : ℝ) * Real.pi = 0.1 * Real.pi + Real.pi / 2 by ring,
        Real.cos_add_pi_div_two]
    have hsin06 : Real.sin (0.6 * Real.pi) = Real.cos (0.1 * Real.pi) := by
      rw [show (0.6 : ℝ) * Real.pi = 0.1 * Real.pi + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two]
    have hsum_sc : 0 < Real.sin (0.6 * Real.pi) + Real.cos (0.6 * Real.pi) := by
      rw [hsin06, hcos06]
      have hlt : 0.1 * Real.pi < Real.pi / 4 := by linarith [Real.pi_pos]
      have hcos_lt : Real.cos (Real.pi / 4) < Real.cos (0.1 * Real.pi) :=
        Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
      have hsin_lt : Real.sin (0.1 * Real.pi) < Real.sin (Real.pi / 4) :=
        Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hlt
      rw [Real.cos_pi_div_four] at hcos_lt
      rw [Real.sin_pi_div_four] at hsin_lt
      linarith
    have heq : -(Real.sin (0.6 * Real.pi) * Real.cos (0.8 * Real.pi)) *
          ((Real.sqrt 5025)⁻¹ * 50) +
        Real.cos (0.6 * Real.pi) * Real.cos (0.8 * Real.pi) *
          ((Real.sqrt 5025)⁻¹ * (0 - 50)) +
        -Real.sin (0.8 * Real.pi) * ((Real.sqrt 5025)⁻¹ * -5) =
        (-Real.cos (0.8 * Real.pi)) *
          (Real.sin (0.6 * Real.pi) + Real.cos (0.6 * Real.pi)) *
          ((Real.sqrt 5025)⁻¹ * 50) +
        Real.sin (0.8 * Real.pi) * ((Real.sqrt 5025)⁻¹ * 5) := by ring
    rw [heq]
    have h1 : 0 < -Real.cos (0.8 * Real.pi) := neg_pos.mpr hcos_08_neg
    positivity
  have hel : ∀ m : Fin 2, |(simBenchmarkRotᵀ *ᵥ (unitDirFromBS simUEPos (pBS m)).ofLp) 2| < 1 := by
    intro m
    have hvec : ‖(WithLp.toLp 2 (simBenchmarkRotᵀ *ᵥ (unitDirFromBS simUEPos (pBS m)).ofLp) :
        EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      have hu := localRelPos_div_norm_eq_neg_transpose_mulVec_unitDir
        simBenchmarkRot_mem_so3_and_ne_one.1 simUEPos (pBS m)
      have hn : ‖‖localRelPos simBenchmarkRot simUEPos (pBS m)‖⁻¹ •
          localRelPos simBenchmarkRot simUEPos (pBS m)‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm]
        refine inv_mul_cancel₀ ?_
        rw [norm_localRelPos simBenchmarkRot_mem_so3_and_ne_one.1]
        exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp m))
      rw [← norm_neg, ← hu]
      exact hn
    have h_ne0 : (simBenchmarkRotᵀ *ᵥ (unitDirFromBS simUEPos (pBS m)).ofLp) 1 ≠ 0 := by
      fin_cases m
      · exact hv0_1_pos.ne'
      · exact hv1_1_pos.ne'
    have hsq_sum :
        (simBenchmarkRotᵀ *ᵥ (unitDirFromBS simUEPos (pBS m)).ofLp) 0 ^ 2 +
          (simBenchmarkRotᵀ *ᵥ (unitDirFromBS simUEPos (pBS m)).ofLp) 1 ^ 2 +
          (simBenchmarkRotᵀ *ᵥ (unitDirFromBS simUEPos (pBS m)).ofLp) 2 ^ 2 = 1 := by
      have hsq := congrArg (· ^ 2) hvec
      rw [one_pow, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      simp only [Fin.sum_univ_three, Fin.isValue, Real.norm_eq_abs, sq_abs] at hsq
      exact hsq
    have hv2_sq : (simBenchmarkRotᵀ *ᵥ (unitDirFromBS simUEPos (pBS m)).ofLp) 2 ^ 2 < 1 := by
      have h1_pos : 0 < (simBenchmarkRotᵀ *ᵥ (unitDirFromBS simUEPos (pBS m)).ofLp) 1 ^ 2 :=
        sq_pos_of_ne_zero h_ne0
      nlinarith [sq_nonneg ((simBenchmarkRotᵀ *ᵥ (unitDirFromBS simUEPos (pBS m)).ofLp) 0)]
    rw [← sq_abs] at hv2_sq
    nlinarith [abs_nonneg ((simBenchmarkRotᵀ *ᵥ (unitDirFromBS simUEPos (pBS m)).ofLp) 2)]
  have haz : ∀ m : Fin 2,
      0 < -(simBenchmarkRotᵀ *ᵥ (unitDirFromBS simUEPos (pBS m)).ofLp) 0 ∨
        -(simBenchmarkRotᵀ *ᵥ (unitDirFromBS simUEPos (pBS m)).ofLp) 1 ≠ 0 := by
    intro m
    right
    fin_cases m
    · exact neg_ne_zero.mpr hv0_1_pos.ne'
    · exact neg_ne_zero.mpr hv1_1_pos.ne'
  exact ⟨hasFDerivAt_mlObjective simUEPos pBS hp κEl κAz elHat azHat
      simBenchmarkRot_mem_so3_and_ne_one.1 hel haz,
    riemannianGradStep_mem_specialOrthogonalGroup _ ε simBenchmarkRot_mem_so3_and_ne_one.1⟩

end Papers.arxiv_2101_01639

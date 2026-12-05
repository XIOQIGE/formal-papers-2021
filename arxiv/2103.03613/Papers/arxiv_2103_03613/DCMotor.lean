module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis, Fulvio Forni,
   "Polyhedral Lyapunov Functions with Fixed Complexity", arXiv:2103.03613 (v1),
   https://arxiv.org/abs/2103.03613. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03613.DCMotorData
public import Papers.arxiv_2103_03613.FeedbackAndLDI

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 7: DC Motor Speed and Position Benchmarks

This module formalizes the mathematical consequences of Section 7 (``) of
Kousoulidis and Forni, *Polyhedral Lyapunov Functions with Fixed Complexity* (`arXiv:2103.03613v1`),
under standard Lean axioms, connecting the exact rational certificates in `DCMotorData` with the
polyhedral contraction and LPV/LDI stability theory of `Prelims`, `Contraction`, and
`FeedbackAndLDI`:

1. **Standing assumption `(A2)`**: `V_speed_real` (`2 × 6`) and `V_pos_real` (`3 × 9`) satisfy
   `HasZeroMemInterior`.
2. **DC motor speed (`γ_s = 10`, `m = 6`, `η = 7 / 100`)**: common polytopic Metzler and geometric
   contraction across all 8 parameter corners and every `(J, b, K)` in
   `[1 / 1000, 1 / 10] × [1 / 100, 1] × [1 / 1000, 1 / 10]`, exponential `polyGauge` and Euclidean
   norm decay, global asymptotic convergence `x t → 0` for time-varying LPV trajectories and
   differential inclusions `ODE.IsDiffInclusionSol`, and the nominal `(1 / 100, 1 / 10, 1 / 100)`
   specialization.
3. **DC motor position (`γ_p = 4`, `m = 9`, `u = [-19.7, -18.7] y`, `η = 1 / 250`)**: common
   output-feedback polytopic contraction across all 4 parameter corners and every `(J, K)` in
   `[1 / 400, 1 / 25] × [1 / 400, 1 / 25]`, closed-loop LPV exponential decay and asymptotic
   convergence `x t → 0`, an open-loop sharpness proof that `dcMotorPosA J K` is never
   geometrically contracting (`¬ IsGeoContracting V_pos_real (dcMotorPosA J K)`), and the nominal
   position certificate (`η = 11 / 1000`) together with the exact supremal rate bound
   `contractingGap V_pos_real dcMotorPosNominal ≤ 3741116691 / 339568236250 < 3 / 100`.

Note that `V_speed` and `V_pos` are explicit 6- and 9-vertex rational polyhedral certificates for
the Section 7 DC motor benchmarks (with nominal position rate `11 / 1000` and exact upper bound
`< 3 / 100` on `V_pos`).

## Main declarations

- `V_speed_real`, `V_pos_real`, `hasZeroMemInterior_V_speed`, `hasZeroMemInterior_V_pos`.
- **DC Motor Speed**: `isContractingMatrix_dcMotorSpeedCorner`,
  `isGeoContracting_dcMotorSpeedCorner`, `le_contractingGap_dcMotorSpeedCorner`,
  `exists_isContractingMatrix_dcMotorSpeedMatrix`, `isGeoContracting_dcMotorSpeedMatrix`,
  `le_contractingGap_dcMotorSpeedMatrix`, `polyGauge_exp_smul_mulVec_le_dcMotorSpeedMatrix`,
  `isGeoContracting_dcMotorSpeedNominal`, `polyGauge_le_exp_mul_dcMotorSpeedLPV`,
  `exists_const_pos_norm_le_dcMotorSpeedLPV`, `tendsto_zero_dcMotorSpeedLPV`,
  `polyGauge_le_exp_mul_dcMotorSpeed_diffInclusion`, `tendsto_zero_dcMotorSpeed_diffInclusion`.
- **DC Motor Position**: `dcMotorPosClosedLoop_eq_closedLoopMatrix`,
  `dcMotorPosCorner_eq_closedLoop`, `isContractingMatrix_dcMotorPosCorner`,
  `isFeedbackContractingMatrix_dcMotorPosCorner`, `isGeoContracting_dcMotorPosCorner`,
  `exists_isContractingMatrix_dcMotorPosClosedLoop`,
  `exists_isFeedbackContractingMatrix_dcMotorPos`, `isGeoContracting_dcMotorPosClosedLoop`,
  `polyGauge_le_exp_mul_dcMotorPosLPV`, `exists_const_pos_norm_le_dcMotorPosLPV`,
  `tendsto_zero_dcMotorPosLPV`, `polyGauge_le_exp_mul_dcMotorPos_diffInclusion`,
  `tendsto_zero_dcMotorPos_diffInclusion`, `not_isGeoContracting_dcMotorPosA`,
  `isFeedbackContractingMatrix_dcMotorPosNominal`, `isGeoContracting_dcMotorPosNominal`,
  `eleven_thousandths_le_contractingGap_dcMotorPosNominal`, `contractingGap_dcMotorPosNominal_le`,
  `contractingGap_dcMotorPosNominal_lt_three_hundredths`, `polyGauge_le_exp_mul_dcMotorPosNominal`,
  `tendsto_zero_dcMotorPosNominal`.

## Source correspondence

- `paper.tex` (`arXiv:2103.03613v1`), Section ``:
  - ``, ``, `` (left):
    `V_speed_real`, `hasZeroMemInterior_V_speed`, `isContractingMatrix_dcMotorSpeedCorner`,
    `exists_isContractingMatrix_dcMotorSpeedMatrix`, `polyGauge_le_exp_mul_dcMotorSpeedLPV`,
    `tendsto_zero_dcMotorSpeedLPV`.
  - ``, ``,
    ``, `` (right): `V_pos_real`,
    `hasZeroMemInterior_V_pos`, `isFeedbackContractingMatrix_dcMotorPosCorner`,
    `exists_isFeedbackContractingMatrix_dcMotorPos`, `polyGauge_le_exp_mul_dcMotorPosLPV`,
    `tendsto_zero_dcMotorPosLPV`, `not_isGeoContracting_dcMotorPosA`,
    `isFeedbackContractingMatrix_dcMotorPosNominal`, `contractingGap_dcMotorPosNominal_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2103_03613

/-! ### 1. Real Vertex Matrices and Standing Assumption `(A2)` -/

section StandingAssumptions

/-- Real `2 × 6` vertex matrix `V_speed` for the DC motor speed benchmark. -/
noncomputable def V_speed_real : Matrix (Fin 2) (Fin 6) ℝ :=
  V_speed.map ((↑) : ℚ → ℝ)

/-- Definitional unfolding of `V_speed_real`. -/
theorem V_speed_real_def :
    V_speed_real = V_speed.map ((↑) : ℚ → ℝ) :=
  rfl

/-- Entrywise evaluation of `V_speed_real`. -/
@[simp, grind =]
theorem V_speed_real_apply (i : Fin 2) (j : Fin 6) :
    V_speed_real i j = (V_speed i j : ℝ) :=
  rfl

/-- Real `3 × 9` vertex matrix `V_pos` for the DC motor position benchmark. -/
noncomputable def V_pos_real : Matrix (Fin 3) (Fin 9) ℝ :=
  V_pos.map ((↑) : ℚ → ℝ)

/-- Definitional unfolding of `V_pos_real`. -/
theorem V_pos_real_def :
    V_pos_real = V_pos.map ((↑) : ℚ → ℝ) :=
  rfl

/-- Entrywise evaluation of `V_pos_real`. -/
@[simp, grind =]
theorem V_pos_real_apply (i : Fin 3) (j : Fin 9) :
    V_pos_real i j = (V_pos i j : ℝ) :=
  rfl

/-- The 6-vertex polyhedron `vPolyhedron V_speed_real` satisfies standing assumption `(A2)`. -/
theorem hasZeroMemInterior_V_speed : HasZeroMemInterior V_speed_real := by
  rw [V_speed_real_def, hasZeroMemInterior_iff_surjective_and_exists_pos]
  exact ⟨surjective_mulVec_V_speed,
    ⟨p_plus_speed, p_plus_speed_pos, V_speed_mulVec_p_plus_speed⟩⟩

/-- The 9-vertex polyhedron `vPolyhedron V_pos_real` satisfies standing assumption `(A2)`. -/
theorem hasZeroMemInterior_V_pos : HasZeroMemInterior V_pos_real := by
  rw [V_pos_real_def, hasZeroMemInterior_iff_surjective_and_exists_pos]
  exact ⟨surjective_mulVec_V_pos,
    ⟨fun j ↦ (p_plus_pos j : ℝ), p_plus_pos_real_pos, V_pos_real_mulVec_p_plus_pos⟩⟩

end StandingAssumptions

/-! ### 2. DC Motor Speed (`γ_s = 10`, `m = 6`, `η = 7 / 100`) -/

section DCMotorSpeed

/-- Each corner `dcMotorSpeedCorner k` (`k : Fin 8`) is Metzler-contracting on `V_speed_real` with
rate `η = 7 / 100`, witnessed by `(M_speed k).map (↑)`. -/
theorem isContractingMatrix_dcMotorSpeedCorner (k : Fin 8) :
    IsContractingMatrix V_speed_real (dcMotorSpeedCorner k) (7 / 100)
      ((M_speed k).map ((↑) : ℚ → ℝ)) := by
  rw [isContractingMatrix_iff, V_speed_real_def]
  exact ⟨M_speed_colSum k, dcMotorSpeedCorner_mul_V_speed k, M_speed_isMetzler k⟩

/-- Each corner `dcMotorSpeedCorner k` (`k : Fin 8`) is geometrically contracting on
`vPolyhedron V_speed_real`. -/
theorem isGeoContracting_dcMotorSpeedCorner (k : Fin 8) :
    IsGeoContracting V_speed_real (dcMotorSpeedCorner k) :=
  (isGeoContracting_iff_exists_pos_isContractingMatrix hasZeroMemInterior_V_speed
    (dcMotorSpeedCorner k)).mpr
    ⟨7 / 100, by norm_num, (M_speed k).map ((↑) : ℚ → ℝ),
      isContractingMatrix_dcMotorSpeedCorner k⟩

/-- The contraction gap of `V_speed_real` at corner `dcMotorSpeedCorner k` is at least `7 / 100`.
-/
theorem le_contractingGap_dcMotorSpeedCorner (k : Fin 8) :
    (7 / 100 : ℝ) ≤ contractingGap V_speed_real (dcMotorSpeedCorner k) :=
  le_contractingGap_of_isContractingMatrix (by decide) hasZeroMemInterior_V_speed
    (isContractingMatrix_dcMotorSpeedCorner k)

/-- Every parameter triple `(J, b, K)` in `[1 / 1000, 1 / 10] × [1 / 100, 1] × [1 / 1000, 1 / 10]`
admits a common Metzler contraction certificate on `V_speed_real` with rate `η = 7 / 100`. -/
theorem exists_isContractingMatrix_dcMotorSpeedMatrix {J b K : ℝ}
    (hJ₁ : (1 / 1000 : ℝ) ≤ J) (hJ₂ : J ≤ 1 / 10)
    (hb₁ : (1 / 100 : ℝ) ≤ b) (hb₂ : b ≤ 1)
    (hK₁ : (1 / 1000 : ℝ) ≤ K) (hK₂ : K ≤ 1 / 10) :
    ∃ M : Matrix (Fin 6) (Fin 6) ℝ,
      IsContractingMatrix V_speed_real (dcMotorSpeedMatrix J b K) (7 / 100) M :=
  exists_isContractingMatrix_of_mem_convexHull isContractingMatrix_dcMotorSpeedCorner
    (dcMotorSpeedMatrix_mem_convexHull_corners hJ₁ hJ₂ hb₁ hb₂ hK₁ hK₂)

/-- Every parameter triple `(J, b, K)` in `[1 / 1000, 1 / 10] × [1 / 100, 1] × [1 / 1000, 1 / 10]`
is geometrically contracting on `vPolyhedron V_speed_real`. -/
theorem isGeoContracting_dcMotorSpeedMatrix {J b K : ℝ}
    (hJ₁ : (1 / 1000 : ℝ) ≤ J) (hJ₂ : J ≤ 1 / 10)
    (hb₁ : (1 / 100 : ℝ) ≤ b) (hb₂ : b ≤ 1)
    (hK₁ : (1 / 1000 : ℝ) ≤ K) (hK₂ : K ≤ 1 / 10) :
    IsGeoContracting V_speed_real (dcMotorSpeedMatrix J b K) :=
  isGeoContracting_of_mem_convexHull hasZeroMemInterior_V_speed (by norm_num)
    isContractingMatrix_dcMotorSpeedCorner
    (dcMotorSpeedMatrix_mem_convexHull_corners hJ₁ hJ₂ hb₁ hb₂ hK₁ hK₂)

/-- For every `(J, b, K)` in `[1 / 1000, 1 / 10] × [1 / 100, 1] × [1 / 1000, 1 / 10]`, the
contraction gap of `V_speed_real` under `dcMotorSpeedMatrix J b K` is at least `7 / 100`. -/
theorem le_contractingGap_dcMotorSpeedMatrix {J b K : ℝ}
    (hJ₁ : (1 / 1000 : ℝ) ≤ J) (hJ₂ : J ≤ 1 / 10)
    (hb₁ : (1 / 100 : ℝ) ≤ b) (hb₂ : b ≤ 1)
    (hK₁ : (1 / 1000 : ℝ) ≤ K) (hK₂ : K ≤ 1 / 10) :
    (7 / 100 : ℝ) ≤ contractingGap V_speed_real (dcMotorSpeedMatrix J b K) := by
  obtain ⟨M, hM⟩ := exists_isContractingMatrix_dcMotorSpeedMatrix hJ₁ hJ₂ hb₁ hb₂ hK₁ hK₂
  exact le_contractingGap_of_isContractingMatrix (by decide) hasZeroMemInterior_V_speed hM

/-- Constant-parameter semigroup exponential decay for the DC motor speed benchmark at rate
`η = 7 / 100`. -/
theorem polyGauge_exp_smul_mulVec_le_dcMotorSpeedMatrix {J b K : ℝ}
    (hJ₁ : (1 / 1000 : ℝ) ≤ J) (hJ₂ : J ≤ 1 / 10)
    (hb₁ : (1 / 100 : ℝ) ≤ b) (hb₂ : b ≤ 1)
    (hK₁ : (1 / 1000 : ℝ) ≤ K) (hK₂ : K ≤ 1 / 10)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    polyGauge V_speed_real
        (WithLp.toLp 2 (NormedSpace.exp (t • dcMotorSpeedMatrix J b K) *ᵥ x₀.ofLp)) ≤
      Real.exp (-(7 / 100) * t) * polyGauge V_speed_real x₀ := by
  obtain ⟨M, hM⟩ := exists_isContractingMatrix_dcMotorSpeedMatrix hJ₁ hJ₂ hb₁ hb₂ hK₁ hK₂
  exact polyGauge_exp_smul_mulVec_le hasZeroMemInterior_V_speed hM x₀ ht

/-- Nominal DC motor speed `(J₀, b₀, K₀) = (1 / 100, 1 / 10, 1 / 100)` is geometrically contracting
on `vPolyhedron V_speed_real`. -/
theorem isGeoContracting_dcMotorSpeedNominal :
    IsGeoContracting V_speed_real (dcMotorSpeedMatrix (1 / 100) (1 / 10) (1 / 100)) :=
  isGeoContracting_dcMotorSpeedMatrix (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Nominal DC motor speed semigroup decays at least at rate `7 / 100`. -/
theorem polyGauge_exp_smul_mulVec_le_dcMotorSpeedNominal
    (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    polyGauge V_speed_real
        (WithLp.toLp 2
          (NormedSpace.exp (t • dcMotorSpeedMatrix (1 / 100) (1 / 10) (1 / 100)) *ᵥ x₀.ofLp)) ≤
      Real.exp (-(7 / 100) * t) * polyGauge V_speed_real x₀ :=
  polyGauge_exp_smul_mulVec_le_dcMotorSpeedMatrix (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) x₀ ht

/-- Continuity of `τ ↦ dcMotorSpeedMatrix (J τ) (b τ) (K τ)` on `s` when `J, b, K` are
continuous on `s` and `J τ ≠ 0` on `s`. -/
theorem continuousOn_dcMotorSpeedMatrix {J b K : ℝ → ℝ} {s : Set ℝ}
    (hJ : ContinuousOn J s) (hb : ContinuousOn b s) (hK : ContinuousOn K s)
    (hJ_ne : ∀ τ ∈ s, J τ ≠ 0) :
    ContinuousOn (fun τ ↦ dcMotorSpeedMatrix (J τ) (b τ) (K τ)) s := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact (hb.neg.div hJ hJ_ne).congr fun τ _ ↦ rfl
  · exact (hK.div hJ hJ_ne).congr fun τ _ ↦ rfl
  · exact (continuousOn_const.mul hK).congr fun τ _ ↦ rfl
  · exact continuousOn_const.congr fun τ _ ↦ rfl

/-- **DC motor speed LPV exponential decay (`η = 7 / 100`)**: for any differentiable trajectory
`x` of `dx/dt = dcMotorSpeedMatrix (J t) (b t) (K t) x` on `[0, t]` (`t ≥ 0`) with continuous RHS
and `(J τ, b τ, K τ) ∈ [1 / 1000, 1 / 10] × [1 / 100, 1] × [1 / 1000, 1 / 10]`,
`polyGauge V_speed_real (x t) ≤ Real.exp (-(7 / 100) * t) * polyGauge V_speed_real (x 0)`. -/
theorem polyGauge_le_exp_mul_dcMotorSpeedLPV {J b K : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 ≤ t)
    (hparams : ∀ τ ∈ Set.Icc 0 t,
      (1 / 1000 : ℝ) ≤ J τ ∧ J τ ≤ 1 / 10 ∧
      (1 / 100 : ℝ) ≤ b τ ∧ b τ ≤ 1 ∧
      (1 / 1000 : ℝ) ≤ K τ ∧ K τ ≤ 1 / 10)
    (hx : ∀ τ ∈ Set.Icc 0 t,
      HasDerivAt x
        (WithLp.toLp 2 (dcMotorSpeedMatrix (J τ) (b τ) (K τ) *ᵥ (x τ).ofLp)) τ)
    (hv_cont : ContinuousOn
      (fun τ ↦ WithLp.toLp 2 (dcMotorSpeedMatrix (J τ) (b τ) (K τ) *ᵥ (x τ).ofLp))
      (Set.Icc 0 t)) :
    polyGauge V_speed_real (x t) ≤ Real.exp (-(7 / 100) * t) * polyGauge V_speed_real (x 0) :=
  polyGauge_le_exp_mul_of_ldi_hasDerivAt hasZeroMemInterior_V_speed
    isContractingMatrix_dcMotorSpeedCorner ht hx hv_cont fun τ hτ ↦ by
      obtain ⟨hJ₁, hJ₂, hb₁, hb₂, hK₁, hK₂⟩ := hparams τ hτ
      exact dcMotorSpeedMatrix_mem_convexHull_corners hJ₁ hJ₂ hb₁ hb₂ hK₁ hK₂

/-- DC motor speed LPV exponential decay (`η = 7 / 100`) when `J, b, K` are continuous on
`[0, t]`. -/
theorem polyGauge_le_exp_mul_dcMotorSpeedLPV_of_continuousParams {J b K : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 ≤ t)
    (hJ_cont : ContinuousOn J (Set.Icc 0 t)) (hb_cont : ContinuousOn b (Set.Icc 0 t))
    (hK_cont : ContinuousOn K (Set.Icc 0 t))
    (hparams : ∀ τ ∈ Set.Icc 0 t,
      (1 / 1000 : ℝ) ≤ J τ ∧ J τ ≤ 1 / 10 ∧
      (1 / 100 : ℝ) ≤ b τ ∧ b τ ≤ 1 ∧
      (1 / 1000 : ℝ) ≤ K τ ∧ K τ ≤ 1 / 10)
    (hx : ∀ τ ∈ Set.Icc 0 t,
      HasDerivAt x
        (WithLp.toLp 2 (dcMotorSpeedMatrix (J τ) (b τ) (K τ) *ᵥ (x τ).ofLp)) τ) :
    polyGauge V_speed_real (x t) ≤
      Real.exp (-(7 / 100) * t) * polyGauge V_speed_real (x 0) := by
  have hx_cont : ContinuousOn x (Set.Icc 0 t) := by
    simpa only [Set.uIcc_of_le ht] using
      HasDerivAt.continuousOn (by simpa only [Set.uIcc_of_le ht] using hx)
  have hA_cont := continuousOn_dcMotorSpeedMatrix hJ_cont hb_cont hK_cont
    fun τ hτ ↦ by linarith [(hparams τ hτ).1]
  exact polyGauge_le_exp_mul_dcMotorSpeedLPV ht hparams hx
    (continuousOn_toLp_mulVec_time hA_cont hx_cont)

/-- **Uniform Euclidean-norm exponential decay for DC motor speed LPV trajectories**: there exists
`K_norm > 0` depending only on `V_speed_real` such that every differentiable trajectory with
parameters in `[1 / 1000, 1 / 10] × [1 / 100, 1] × [1 / 1000, 1 / 10]` satisfies
`‖x t‖ ≤ K_norm * Real.exp (-(7 / 100) * t) * ‖x 0‖`. -/
theorem exists_const_pos_norm_le_dcMotorSpeedLPV :
    ∃ K_norm : ℝ, 0 < K_norm ∧
      ∀ (J b K : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ), 0 ≤ t →
        (∀ τ ∈ Set.Icc 0 t,
          (1 / 1000 : ℝ) ≤ J τ ∧ J τ ≤ 1 / 10 ∧
          (1 / 100 : ℝ) ≤ b τ ∧ b τ ≤ 1 ∧
          (1 / 1000 : ℝ) ≤ K τ ∧ K τ ≤ 1 / 10) →
        (∀ τ ∈ Set.Icc 0 t,
          HasDerivAt x
            (WithLp.toLp 2 (dcMotorSpeedMatrix (J τ) (b τ) (K τ) *ᵥ (x τ).ofLp)) τ) →
        ContinuousOn
          (fun τ ↦ WithLp.toLp 2 (dcMotorSpeedMatrix (J τ) (b τ) (K τ) *ᵥ (x τ).ofLp))
          (Set.Icc 0 t) →
        ‖x t‖ ≤ K_norm * Real.exp (-(7 / 100) * t) * ‖x 0‖ := by
  obtain ⟨K_norm, hK_pos, hK⟩ :=
    exists_const_pos_norm_le_of_polyGauge_decay hasZeroMemInterior_V_speed
  exact ⟨K_norm, hK_pos, fun J b K x t ht hparams hx hv_cont ↦
    hK x (7 / 100) t (polyGauge_le_exp_mul_dcMotorSpeedLPV ht hparams hx hv_cont)⟩

/-- **Global asymptotic convergence for DC motor speed LPV trajectories**: every global
differentiable trajectory with parameters in `[1 / 1000, 1 / 10] × [1 / 100, 1] ×
[1 / 1000, 1 / 10]` and continuous RHS satisfies `x t → 0` as `t → ∞`. -/
theorem tendsto_zero_dcMotorSpeedLPV {J b K : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hparams : ∀ τ ≥ 0,
      (1 / 1000 : ℝ) ≤ J τ ∧ J τ ≤ 1 / 10 ∧
      (1 / 100 : ℝ) ≤ b τ ∧ b τ ≤ 1 ∧
      (1 / 1000 : ℝ) ≤ K τ ∧ K τ ≤ 1 / 10)
    (hx : ∀ τ ≥ 0,
      HasDerivAt x
        (WithLp.toLp 2 (dcMotorSpeedMatrix (J τ) (b τ) (K τ) *ᵥ (x τ).ofLp)) τ)
    (hv_cont : ContinuousOn
      (fun τ ↦ WithLp.toLp 2 (dcMotorSpeedMatrix (J τ) (b τ) (K τ) *ᵥ (x τ).ofLp))
      (Set.Ici 0)) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_ldi_hasDerivAt hasZeroMemInterior_V_speed (by norm_num)
    isContractingMatrix_dcMotorSpeedCorner hx hv_cont fun τ hτ ↦ by
      obtain ⟨hJ₁, hJ₂, hb₁, hb₂, hK₁, hK₂⟩ := hparams τ hτ
      exact dcMotorSpeedMatrix_mem_convexHull_corners hJ₁ hJ₂ hb₁ hb₂ hK₁ hK₂

/-- Exponential `polyGauge` decay for differential-inclusion solutions of
`polytopicLDIField dcMotorSpeedCorner`. -/
theorem polyGauge_le_exp_mul_dcMotorSpeed_diffInclusion {t : ℝ} (ht : 0 ≤ t)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : ODE.IsDiffInclusionSolOn (polytopicLDIField dcMotorSpeedCorner) t x) :
    polyGauge V_speed_real (x t) ≤ Real.exp (-(7 / 100) * t) * polyGauge V_speed_real (x 0) :=
  polyGauge_le_exp_mul_of_isDiffInclusionSolOn hasZeroMemInterior_V_speed
    isContractingMatrix_dcMotorSpeedCorner ht hx

/-- Global asymptotic convergence `x t → 0` for differential-inclusion solutions of
`polytopicLDIField dcMotorSpeedCorner`. -/
theorem tendsto_zero_dcMotorSpeed_diffInclusion {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : ODE.IsDiffInclusionSol (polytopicLDIField dcMotorSpeedCorner) x) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_isDiffInclusionSol hasZeroMemInterior_V_speed (by norm_num)
    isContractingMatrix_dcMotorSpeedCorner hx

end DCMotorSpeed

/-! ### 3. DC Motor Position (`γ_p = 4`, `m = 9`, `η = 1 / 250`, nominal `η = 11 / 1000`) -/

section DCMotorPosition

/-- `dcMotorPosClosedLoop J K` coincides with
`closedLoopMatrix (dcMotorPosA J K) dcMotorPosB dcMotorPosK dcMotorPosC`. -/
theorem dcMotorPosClosedLoop_eq_closedLoopMatrix (J K : ℝ) :
    dcMotorPosClosedLoop J K =
      closedLoopMatrix (dcMotorPosA J K) dcMotorPosB dcMotorPosK dcMotorPosC := by
  rw [closedLoopMatrix_def]
  rfl

/-- Coordinate action of `dcMotorPosClosedLoop J K` split into open-loop and feedback parts. -/
theorem dcMotorPosClosedLoop_mulVec (J K : ℝ) (x : Fin 3 → ℝ) :
    dcMotorPosClosedLoop J K *ᵥ x =
      dcMotorPosA J K *ᵥ x + dcMotorPosB *ᵥ (dcMotorPosK *ᵥ (dcMotorPosC *ᵥ x)) := by
  rw [dcMotorPosClosedLoop_eq_closedLoopMatrix, closedLoopMatrix_mulVec]

/-- Each corner `dcMotorPosCorner k` (`k : Fin 4`) equals `closedLoopMatrix` at the corresponding
extreme `(J_k, K_k)`. -/
theorem dcMotorPosCorner_eq_closedLoop (k : Fin 4) :
    dcMotorPosCorner k =
      closedLoopMatrix
        (dcMotorPosA
          (if k.val < 2 then (1 / 400 : ℝ) else 1 / 25)
          (if k.val % 2 = 0 then (1 / 400 : ℝ) else 1 / 25))
        dcMotorPosB dcMotorPosK dcMotorPosC := by
  rw [dcMotorPosCorner_eq, dcMotorPosClosedLoop_eq_closedLoopMatrix]

/-- Each corner `dcMotorPosCorner k` (`k : Fin 4`) is Metzler-contracting on `V_pos_real` with rate
`η = 1 / 250`, witnessed by `(M_pos k).map (↑)`. -/
theorem isContractingMatrix_dcMotorPosCorner (k : Fin 4) :
    IsContractingMatrix V_pos_real (dcMotorPosCorner k) (1 / 250)
      ((M_pos k).map ((↑) : ℚ → ℝ)) := by
  rw [isContractingMatrix_iff, V_pos_real_def]
  exact ⟨M_pos_colSum k, dcMotorPosCorner_mul_V_pos k, M_pos_isMetzler k⟩

/-- Each corner `(J_k, K_k)` (`k : Fin 4`) satisfies `IsFeedbackContractingMatrix` on `V_pos_real`
with feedback `dcMotorPosK = [-19.7, -18.7]` and rate `η = 1 / 250`. -/
theorem isFeedbackContractingMatrix_dcMotorPosCorner (k : Fin 4) :
    IsFeedbackContractingMatrix V_pos_real
      (dcMotorPosA
        (if k.val < 2 then (1 / 400 : ℝ) else 1 / 25)
        (if k.val % 2 = 0 then (1 / 400 : ℝ) else 1 / 25))
      dcMotorPosB dcMotorPosC (1 / 250) dcMotorPosK ((M_pos k).map ((↑) : ℚ → ℝ)) := by
  rw [isFeedbackContractingMatrix_iff, ← dcMotorPosCorner_eq_closedLoop k]
  exact isContractingMatrix_dcMotorPosCorner k

/-- Each closed-loop corner `dcMotorPosCorner k` (`k : Fin 4`) is geometrically contracting on
`vPolyhedron V_pos_real`. -/
theorem isGeoContracting_dcMotorPosCorner (k : Fin 4) :
    IsGeoContracting V_pos_real (dcMotorPosCorner k) :=
  (isGeoContracting_iff_exists_pos_isContractingMatrix hasZeroMemInterior_V_pos
    (dcMotorPosCorner k)).mpr
    ⟨1 / 250, by norm_num, (M_pos k).map ((↑) : ℚ → ℝ), isContractingMatrix_dcMotorPosCorner k⟩

/-- The contraction gap of `V_pos_real` at corner `dcMotorPosCorner k` is at least `1 / 250`. -/
theorem le_contractingGap_dcMotorPosCorner (k : Fin 4) :
    (1 / 250 : ℝ) ≤ contractingGap V_pos_real (dcMotorPosCorner k) :=
  le_contractingGap_of_isContractingMatrix (by decide) hasZeroMemInterior_V_pos
    (isContractingMatrix_dcMotorPosCorner k)

/-- Every `(J, K)` in `[1 / 400, 1 / 25] × [1 / 400, 1 / 25]` admits a common Metzler contraction
certificate for `dcMotorPosClosedLoop J K` on `V_pos_real` with rate `η = 1 / 250`. -/
theorem exists_isContractingMatrix_dcMotorPosClosedLoop {J K : ℝ}
    (hJ₁ : (1 / 400 : ℝ) ≤ J) (hJ₂ : J ≤ 1 / 25)
    (hK₁ : (1 / 400 : ℝ) ≤ K) (hK₂ : K ≤ 1 / 25) :
    ∃ M : Matrix (Fin 9) (Fin 9) ℝ,
      IsContractingMatrix V_pos_real (dcMotorPosClosedLoop J K) (1 / 250) M :=
  exists_isContractingMatrix_of_mem_convexHull isContractingMatrix_dcMotorPosCorner
    (dcMotorPosClosedLoop_mem_convexHull_corners hJ₁ hJ₂ hK₁ hK₂)

/-- Every `(J, K)` in `[1 / 400, 1 / 25] × [1 / 400, 1 / 25]` satisfies output-feedback
contraction `IsFeedbackContractingMatrix` on `V_pos_real` with gain `dcMotorPosK` and rate
`η = 1 / 250`. -/
theorem exists_isFeedbackContractingMatrix_dcMotorPos {J K : ℝ}
    (hJ₁ : (1 / 400 : ℝ) ≤ J) (hJ₂ : J ≤ 1 / 25)
    (hK₁ : (1 / 400 : ℝ) ≤ K) (hK₂ : K ≤ 1 / 25) :
    ∃ M : Matrix (Fin 9) (Fin 9) ℝ,
      IsFeedbackContractingMatrix V_pos_real (dcMotorPosA J K) dcMotorPosB dcMotorPosC
        (1 / 250) dcMotorPosK M := by
  simpa only [isFeedbackContractingMatrix_iff, ← dcMotorPosClosedLoop_eq_closedLoopMatrix] using
    exists_isContractingMatrix_dcMotorPosClosedLoop hJ₁ hJ₂ hK₁ hK₂

/-- Every `(J, K)` in `[1 / 400, 1 / 25] × [1 / 400, 1 / 25]` yields a geometrically contracting
closed-loop system `dcMotorPosClosedLoop J K` on `vPolyhedron V_pos_real`. -/
theorem isGeoContracting_dcMotorPosClosedLoop {J K : ℝ}
    (hJ₁ : (1 / 400 : ℝ) ≤ J) (hJ₂ : J ≤ 1 / 25)
    (hK₁ : (1 / 400 : ℝ) ≤ K) (hK₂ : K ≤ 1 / 25) :
    IsGeoContracting V_pos_real (dcMotorPosClosedLoop J K) :=
  isGeoContracting_of_mem_convexHull hasZeroMemInterior_V_pos (by norm_num)
    isContractingMatrix_dcMotorPosCorner
    (dcMotorPosClosedLoop_mem_convexHull_corners hJ₁ hJ₂ hK₁ hK₂)

/-- For every `(J, K)` in `[1 / 400, 1 / 25] × [1 / 400, 1 / 25]`, the closed-loop contraction gap
on `V_pos_real` is at least `1 / 250`. -/
theorem le_contractingGap_dcMotorPosClosedLoop {J K : ℝ}
    (hJ₁ : (1 / 400 : ℝ) ≤ J) (hJ₂ : J ≤ 1 / 25)
    (hK₁ : (1 / 400 : ℝ) ≤ K) (hK₂ : K ≤ 1 / 25) :
    (1 / 250 : ℝ) ≤ contractingGap V_pos_real (dcMotorPosClosedLoop J K) := by
  obtain ⟨M, hM⟩ := exists_isContractingMatrix_dcMotorPosClosedLoop hJ₁ hJ₂ hK₁ hK₂
  exact le_contractingGap_of_isContractingMatrix (by decide) hasZeroMemInterior_V_pos hM

/-- Continuity of `τ ↦ dcMotorPosClosedLoop (J τ) (K τ)` on `s` when `J, K` are continuous on `s`
and `J τ ≠ 0` on `s`. -/
theorem continuousOn_dcMotorPosClosedLoop {J K : ℝ → ℝ} {s : Set ℝ}
    (hJ : ContinuousOn J s) (hK : ContinuousOn K s) (hJ_ne : ∀ τ ∈ s, J τ ≠ 0) :
    ContinuousOn (fun τ ↦ dcMotorPosClosedLoop (J τ) (K τ)) s := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact continuousOn_const.congr fun τ _ ↦ by rw [dcMotorPosClosedLoop_eq]; rfl
  · exact continuousOn_const.congr fun τ _ ↦ by rw [dcMotorPosClosedLoop_eq]; rfl
  · exact continuousOn_const.congr fun τ _ ↦ by rw [dcMotorPosClosedLoop_eq]; rfl
  · exact continuousOn_const.congr fun τ _ ↦ by rw [dcMotorPosClosedLoop_eq]; rfl
  · exact (continuousOn_const.div hJ hJ_ne).congr fun τ _ ↦ by
      rw [dcMotorPosClosedLoop_eq]; rfl
  · exact (hK.div hJ hJ_ne).congr fun τ _ ↦ by rw [dcMotorPosClosedLoop_eq]; rfl
  · exact continuousOn_const.congr fun τ _ ↦ by rw [dcMotorPosClosedLoop_eq]; rfl
  · exact (continuousOn_const.mul hK).congr fun τ _ ↦ by rw [dcMotorPosClosedLoop_eq]; rfl
  · exact continuousOn_const.congr fun τ _ ↦ by rw [dcMotorPosClosedLoop_eq]; rfl

/-- **Closed-loop DC motor position LPV exponential decay (`η = 1 / 250`)**: along any
differentiable trajectory `x` of `dx/dt = dcMotorPosA (J t) (K t) x + dcMotorPosB (dcMotorPosK
(dcMotorPosC x))` on `[0, t]` (`t ≥ 0`) with continuous RHS and `(J τ, K τ) ∈ [1 / 400, 1 / 25]^2`,
`polyGauge V_pos_real (x t) ≤ Real.exp (-(1 / 250) * t) * polyGauge V_pos_real (x 0)`. -/
theorem polyGauge_le_exp_mul_dcMotorPosLPV {J K : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : 0 ≤ t)
    (hparams : ∀ τ ∈ Set.Icc 0 t,
      (1 / 400 : ℝ) ≤ J τ ∧ J τ ≤ 1 / 25 ∧ (1 / 400 : ℝ) ≤ K τ ∧ K τ ≤ 1 / 25)
    (hx : ∀ τ ∈ Set.Icc 0 t,
      HasDerivAt x
        (WithLp.toLp 2
          (dcMotorPosA (J τ) (K τ) *ᵥ (x τ).ofLp +
            dcMotorPosB *ᵥ (dcMotorPosK *ᵥ (dcMotorPosC *ᵥ (x τ).ofLp)))) τ)
    (hv_cont : ContinuousOn
      (fun τ ↦ WithLp.toLp 2
        (dcMotorPosA (J τ) (K τ) *ᵥ (x τ).ofLp +
          dcMotorPosB *ᵥ (dcMotorPosK *ᵥ (dcMotorPosC *ᵥ (x τ).ofLp))))
      (Set.Icc 0 t)) :
    polyGauge V_pos_real (x t) ≤ Real.exp (-(1 / 250) * t) * polyGauge V_pos_real (x 0) :=
  polyGauge_le_exp_mul_of_ldi_hasDerivAt hasZeroMemInterior_V_pos
    isContractingMatrix_dcMotorPosCorner (A_t := fun τ ↦ dcMotorPosClosedLoop (J τ) (K τ)) ht
    (fun τ hτ ↦ by simpa only [dcMotorPosClosedLoop_mulVec] using hx τ hτ)
    (by simpa only [dcMotorPosClosedLoop_mulVec] using hv_cont)
    fun τ hτ ↦ by
      obtain ⟨hJ₁, hJ₂, hK₁, hK₂⟩ := hparams τ hτ
      exact dcMotorPosClosedLoop_mem_convexHull_corners hJ₁ hJ₂ hK₁ hK₂

/-- Closed-loop DC motor position LPV exponential decay (`η = 1 / 250`) when `J, K` are continuous
on `[0, t]`. -/
theorem polyGauge_le_exp_mul_dcMotorPosLPV_of_continuousParams {J K : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : 0 ≤ t)
    (hJ_cont : ContinuousOn J (Set.Icc 0 t)) (hK_cont : ContinuousOn K (Set.Icc 0 t))
    (hparams : ∀ τ ∈ Set.Icc 0 t,
      (1 / 400 : ℝ) ≤ J τ ∧ J τ ≤ 1 / 25 ∧ (1 / 400 : ℝ) ≤ K τ ∧ K τ ≤ 1 / 25)
    (hx : ∀ τ ∈ Set.Icc 0 t,
      HasDerivAt x
        (WithLp.toLp 2
          (dcMotorPosA (J τ) (K τ) *ᵥ (x τ).ofLp +
            dcMotorPosB *ᵥ (dcMotorPosK *ᵥ (dcMotorPosC *ᵥ (x τ).ofLp)))) τ) :
    polyGauge V_pos_real (x t) ≤ Real.exp (-(1 / 250) * t) * polyGauge V_pos_real (x 0) := by
  have hx_cont : ContinuousOn x (Set.Icc 0 t) := by
    simpa only [Set.uIcc_of_le ht] using
      HasDerivAt.continuousOn (by simpa only [Set.uIcc_of_le ht] using hx)
  have hA_cont := continuousOn_dcMotorPosClosedLoop hJ_cont hK_cont
    fun τ hτ ↦ by linarith [(hparams τ hτ).1]
  have hv_cont := continuousOn_toLp_mulVec_time hA_cont hx_cont
  simpa only [dcMotorPosClosedLoop_mulVec] using
    polyGauge_le_exp_mul_dcMotorPosLPV ht hparams hx
      (by simpa only [dcMotorPosClosedLoop_mulVec] using hv_cont)

/-- **Uniform Euclidean-norm exponential decay for closed-loop DC motor position LPV trajectories**:
there exists `K_norm > 0` depending only on `V_pos_real` such that every differentiable closed-loop
trajectory with `(J τ, K τ) ∈ [1 / 400, 1 / 25]^2` obeys
`‖x t‖ ≤ K_norm * Real.exp (-(1 / 250) * t) * ‖x 0‖`. -/
theorem exists_const_pos_norm_le_dcMotorPosLPV :
    ∃ K_norm : ℝ, 0 < K_norm ∧
      ∀ (J K : ℝ → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ), 0 ≤ t →
        (∀ τ ∈ Set.Icc 0 t,
          (1 / 400 : ℝ) ≤ J τ ∧ J τ ≤ 1 / 25 ∧ (1 / 400 : ℝ) ≤ K τ ∧ K τ ≤ 1 / 25) →
        (∀ τ ∈ Set.Icc 0 t,
          HasDerivAt x
            (WithLp.toLp 2
              (dcMotorPosA (J τ) (K τ) *ᵥ (x τ).ofLp +
                dcMotorPosB *ᵥ (dcMotorPosK *ᵥ (dcMotorPosC *ᵥ (x τ).ofLp)))) τ) →
        ContinuousOn
          (fun τ ↦ WithLp.toLp 2
            (dcMotorPosA (J τ) (K τ) *ᵥ (x τ).ofLp +
              dcMotorPosB *ᵥ (dcMotorPosK *ᵥ (dcMotorPosC *ᵥ (x τ).ofLp))))
          (Set.Icc 0 t) →
        ‖x t‖ ≤ K_norm * Real.exp (-(1 / 250) * t) * ‖x 0‖ := by
  obtain ⟨K_norm, hK_pos, hK⟩ :=
    exists_const_pos_norm_le_of_polyGauge_decay hasZeroMemInterior_V_pos
  exact ⟨K_norm, hK_pos, fun J K x t ht hparams hx hv_cont ↦
    hK x (1 / 250) t (polyGauge_le_exp_mul_dcMotorPosLPV ht hparams hx hv_cont)⟩

/-- **Global asymptotic convergence for closed-loop DC motor position LPV trajectories**: every
global differentiable trajectory of `dx/dt = dcMotorPosA (J t) (K t) x + dcMotorPosB (dcMotorPosK
(dcMotorPosC x))` with `(J τ, K τ) ∈ [1 / 400, 1 / 25]^2` and continuous RHS satisfies `x t → 0` as
`t → ∞`. -/
theorem tendsto_zero_dcMotorPosLPV {J K : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hparams : ∀ τ ≥ 0,
      (1 / 400 : ℝ) ≤ J τ ∧ J τ ≤ 1 / 25 ∧ (1 / 400 : ℝ) ≤ K τ ∧ K τ ≤ 1 / 25)
    (hx : ∀ τ ≥ 0,
      HasDerivAt x
        (WithLp.toLp 2
          (dcMotorPosA (J τ) (K τ) *ᵥ (x τ).ofLp +
            dcMotorPosB *ᵥ (dcMotorPosK *ᵥ (dcMotorPosC *ᵥ (x τ).ofLp)))) τ)
    (hv_cont : ContinuousOn
      (fun τ ↦ WithLp.toLp 2
        (dcMotorPosA (J τ) (K τ) *ᵥ (x τ).ofLp +
          dcMotorPosB *ᵥ (dcMotorPosK *ᵥ (dcMotorPosC *ᵥ (x τ).ofLp))))
      (Set.Ici 0)) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_ldi_hasDerivAt hasZeroMemInterior_V_pos (by norm_num)
    isContractingMatrix_dcMotorPosCorner (A_t := fun τ ↦ dcMotorPosClosedLoop (J τ) (K τ))
    (fun τ hτ ↦ by simpa only [dcMotorPosClosedLoop_mulVec] using hx τ hτ)
    (by simpa only [dcMotorPosClosedLoop_mulVec] using hv_cont)
    fun τ hτ ↦ by
      obtain ⟨hJ₁, hJ₂, hK₁, hK₂⟩ := hparams τ hτ
      exact dcMotorPosClosedLoop_mem_convexHull_corners hJ₁ hJ₂ hK₁ hK₂

/-- Exponential `polyGauge` decay for differential-inclusion solutions of
`polytopicLDIField dcMotorPosCorner`. -/
theorem polyGauge_le_exp_mul_dcMotorPos_diffInclusion {t : ℝ} (ht : 0 ≤ t)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsDiffInclusionSolOn (polytopicLDIField dcMotorPosCorner) t x) :
    polyGauge V_pos_real (x t) ≤ Real.exp (-(1 / 250) * t) * polyGauge V_pos_real (x 0) :=
  polyGauge_le_exp_mul_of_isDiffInclusionSolOn hasZeroMemInterior_V_pos
    isContractingMatrix_dcMotorPosCorner ht hx

/-- Global asymptotic convergence `x t → 0` for differential-inclusion solutions of
`polytopicLDIField dcMotorPosCorner`. -/
theorem tendsto_zero_dcMotorPos_diffInclusion {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ODE.IsDiffInclusionSol (polytopicLDIField dcMotorPosCorner) x) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_isDiffInclusionSol hasZeroMemInterior_V_pos (by norm_num)
    isContractingMatrix_dcMotorPosCorner hx

/-- Because column `0` of `dcMotorPosA J K` vanishes (pure angular-position integrator), the first
standard basis vector `Pi.single 0 1` lies in the kernel of `dcMotorPosA J K`. -/
theorem dcMotorPosA_mulVec_basisZero (J K : ℝ) :
    dcMotorPosA J K *ᵥ Pi.single 0 (1 : ℝ) = 0 := by
  ext i
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  fin_cases i <;> rfl

/-- Any Metzler contraction certificate on `V_pos_real` for the open-loop position matrix
`dcMotorPosA J K` satisfies `η ≤ 0`. -/
theorem dcMotorPosA_contracting_rate_nonpos (J K η : ℝ) (M : Matrix (Fin 9) (Fin 9) ℝ)
    (hM : IsContractingMatrix V_pos_real (dcMotorPosA J K) η M) :
    η ≤ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  have hx₀ : x₀ ≠ 0 := fun h0 ↦ by
    have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
    simp [x₀] at hcoord
  have hgauge_pos : 0 < polyGauge V_pos_real x₀ :=
    polyGauge_pos_of_ne_zero hasZeroMemInterior_V_pos hx₀
  obtain ⟨h₀, hh₀⟩ := nonempty_subdifferential_polyGauge hasZeroMemInterior_V_pos x₀
  have hlyap := (lyapunov_contracting_iff_exists_isContractingMatrix hasZeroMemInterior_V_pos
    (dcMotorPosA J K) η).mp ⟨M, hM⟩ x₀ h₀ hh₀
  have hAx : WithLp.toLp 2 (dcMotorPosA J K *ᵥ x₀.ofLp) = 0 := by
    apply WithLp.ofLp_injective
    exact dcMotorPosA_mulVec_basisZero J K
  rw [hAx, inner_zero_right] at hlyap
  nlinarith

/-- **Open-loop non-contraction sharpness witness**: for every `(J, K)`, the open-loop DC motor
position matrix `dcMotorPosA J K` is NOT geometrically contracting on `vPolyhedron V_pos_real`. -/
theorem not_isGeoContracting_dcMotorPosA (J K : ℝ) :
    ¬ IsGeoContracting V_pos_real (dcMotorPosA J K) := by
  intro hgeo
  obtain ⟨η, hη, M, hM⟩ :=
    (isGeoContracting_iff_exists_pos_isContractingMatrix hasZeroMemInterior_V_pos
      (dcMotorPosA J K)).mp hgeo
  linarith [dcMotorPosA_contracting_rate_nonpos J K η M hM]

/-- At the nominal parameters `(J₀, K₀) = (1 / 100, 1 / 100)`, the open-loop DC motor position plant
is not geometrically contracting, whereas output feedback `dcMotorPosK` stabilizes it. -/
theorem not_isGeoContracting_dcMotorPosNominal_openLoop :
    ¬ IsGeoContracting V_pos_real (dcMotorPosA (1 / 100) (1 / 100)) :=
  not_isGeoContracting_dcMotorPosA (1 / 100) (1 / 100)

/-- Nominal closed-loop contraction certificate `IsContractingMatrix` for `dcMotorPosNominal` on
`V_pos_real` at rate `η = 11 / 1000` (`0.011`). -/
theorem isContractingMatrix_dcMotorPosNominal :
    IsContractingMatrix V_pos_real dcMotorPosNominal (11 / 1000)
      (M_pos_nom.map ((↑) : ℚ → ℝ)) := by
  rw [isContractingMatrix_iff, V_pos_real_def]
  exact ⟨M_pos_nom_colSum, dcMotorPosNominal_mul_V_pos, M_pos_nom_isMetzler⟩

/-- Nominal output-feedback contraction certificate `IsFeedbackContractingMatrix` at
`(J₀, K₀) = (1 / 100, 1 / 100)` with rate `η = 11 / 1000`. -/
theorem isFeedbackContractingMatrix_dcMotorPosNominal :
    IsFeedbackContractingMatrix V_pos_real (dcMotorPosA (1 / 100) (1 / 100))
      dcMotorPosB dcMotorPosC (11 / 1000) dcMotorPosK (M_pos_nom.map ((↑) : ℚ → ℝ)) := by
  rw [isFeedbackContractingMatrix_iff, ← dcMotorPosClosedLoop_eq_closedLoopMatrix,
    ← dcMotorPosNominal_eq]
  exact isContractingMatrix_dcMotorPosNominal

/-- Nominal closed-loop geometric contraction of `dcMotorPosNominal` on `vPolyhedron V_pos_real`.
-/
theorem isGeoContracting_dcMotorPosNominal :
    IsGeoContracting V_pos_real dcMotorPosNominal :=
  (isGeoContracting_iff_exists_pos_isContractingMatrix hasZeroMemInterior_V_pos
    dcMotorPosNominal).mpr
    ⟨11 / 1000, by norm_num, M_pos_nom.map ((↑) : ℚ → ℝ), isContractingMatrix_dcMotorPosNominal⟩

/-- Lower bound `11 / 1000 ≤ contractingGap V_pos_real dcMotorPosNominal`. -/
theorem eleven_thousandths_le_contractingGap_dcMotorPosNominal :
    (11 / 1000 : ℝ) ≤ contractingGap V_pos_real dcMotorPosNominal :=
  le_contractingGap_of_isContractingMatrix (by decide) hasZeroMemInterior_V_pos
    isContractingMatrix_dcMotorPosNominal

/-- Exact dual upper bound on the nominal contraction gap for `V_pos_real`:
`contractingGap V_pos_real dcMotorPosNominal ≤ 3741116691 / 339568236250`. -/
theorem contractingGap_dcMotorPosNominal_le :
    contractingGap V_pos_real dcMotorPosNominal ≤ (3741116691 / 339568236250 : ℝ) := by
  rw [contractingGap_def]
  refine csSup_le ⟨11 / 1000, mem_contractingRates_iff.mpr
    ⟨M_pos_nom.map ((↑) : ℚ → ℝ), isContractingMatrix_dcMotorPosNominal⟩⟩ ?_
  rintro η hη
  obtain ⟨M, hM⟩ := mem_contractingRates_iff.mp hη
  rw [isContractingMatrix_iff, V_pos_real_def] at hM
  exact V_pos_nominal_rate_le hM.2.2 hM.1 hM.2.1

/-- The exact 9-vertex matrix `V_pos_real` has nominal contraction gap strictly below `3 / 100`. -/
theorem contractingGap_dcMotorPosNominal_lt_three_hundredths :
    contractingGap V_pos_real dcMotorPosNominal < (3 / 100 : ℝ) :=
  contractingGap_dcMotorPosNominal_le.trans_lt (by norm_num)

/-- No `9 × 9` Metzler matrix witnesses `IsContractingMatrix V_pos_real dcMotorPosNominal
(3 / 100)`. -/
theorem not_exists_isContractingMatrix_dcMotorPosNominal_three_hundredths :
    ¬ ∃ M : Matrix (Fin 9) (Fin 9) ℝ,
      IsContractingMatrix V_pos_real dcMotorPosNominal (3 / 100) M := by
  rintro ⟨M, hM⟩
  rw [isContractingMatrix_iff, V_pos_real_def] at hM
  exact not_contracting_V_pos_nominal_three_hundredths ⟨M, hM.2.2, hM.1, hM.2.1⟩

/-- Nominal closed-loop semigroup exponential decay at rate `η = 11 / 1000`. -/
theorem polyGauge_exp_smul_mulVec_le_dcMotorPosNominal
    (x₀ : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : 0 ≤ t) :
    polyGauge V_pos_real
        (WithLp.toLp 2 (NormedSpace.exp (t • dcMotorPosNominal) *ᵥ x₀.ofLp)) ≤
      Real.exp (-(11 / 1000) * t) * polyGauge V_pos_real x₀ :=
  polyGauge_exp_smul_mulVec_le hasZeroMemInterior_V_pos
    isContractingMatrix_dcMotorPosNominal x₀ ht

/-- Nominal closed-loop trajectory exponential decay (`η = 11 / 1000`). -/
theorem polyGauge_le_exp_mul_dcMotorPosNominal {t : ℝ} (ht : 0 ≤ t)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ τ ∈ Set.Icc 0 t,
      HasDerivAt x
        (WithLp.toLp 2
          (dcMotorPosA (1 / 100) (1 / 100) *ᵥ (x τ).ofLp +
            dcMotorPosB *ᵥ (dcMotorPosK *ᵥ (dcMotorPosC *ᵥ (x τ).ofLp)))) τ) :
    polyGauge V_pos_real (x t) ≤ Real.exp (-(11 / 1000) * t) * polyGauge V_pos_real (x 0) :=
  polyGauge_le_exp_mul_of_isFeedbackContractingMatrix hasZeroMemInterior_V_pos
    isFeedbackContractingMatrix_dcMotorPosNominal ht hx

/-- Nominal closed-loop Euclidean-norm exponential decay bound (`η = 11 / 1000`). -/
theorem exists_const_pos_norm_le_dcMotorPosNominal :
    ∃ K_norm : ℝ, 0 < K_norm ∧ ∀ (x : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ), 0 ≤ t →
      (∀ τ ∈ Set.Icc 0 t,
        HasDerivAt x
          (WithLp.toLp 2
            (dcMotorPosA (1 / 100) (1 / 100) *ᵥ (x τ).ofLp +
              dcMotorPosB *ᵥ (dcMotorPosK *ᵥ (dcMotorPosC *ᵥ (x τ).ofLp)))) τ) →
      ‖x t‖ ≤ K_norm * Real.exp (-(11 / 1000) * t) * ‖x 0‖ :=
  exists_const_pos_norm_le_exp_mul_of_isFeedbackContractingMatrix hasZeroMemInterior_V_pos
    isFeedbackContractingMatrix_dcMotorPosNominal

/-- Nominal closed-loop global asymptotic convergence `x t → 0` (`η = 11 / 1000`). -/
theorem tendsto_zero_dcMotorPosNominal {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ τ ≥ 0,
      HasDerivAt x
        (WithLp.toLp 2
          (dcMotorPosA (1 / 100) (1 / 100) *ᵥ (x τ).ofLp +
            dcMotorPosB *ᵥ (dcMotorPosK *ᵥ (dcMotorPosC *ᵥ (x τ).ofLp)))) τ) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_zero_of_isFeedbackContractingMatrix hasZeroMemInterior_V_pos (by norm_num)
    isFeedbackContractingMatrix_dcMotorPosNominal hx

end DCMotorPosition

end Papers.arxiv_2103_03613

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2102_12016.ErrataHelpers
public import TauCeti.Analysis.Matrix.MeasurableSpace

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Criticality Flag Update Counterexamples for Literal RSDFO (`arXiv:2102.12016`)

Genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin 2)` and the finite uniform probability
space `Fin 100` for the literal Algorithm 1 (`` line 339) criticality flag
discrepancy in Cartis and Roberts, *Scalable Subspace Methods for Derivative-Free Nonlinear
Least-Squares Optimization* (`dfbgn.tex`): unconditionally setting
`CHECK_MODEL = TRUE` even when `mHat_k` is already `Q_k`-fully linear permits consecutive
`CHECK_MODEL = TRUE` steps (`exists_literal_checkModel_chain_counterexample`) and can trap the
literal algorithm at a non-stationary point with positive probability
(`exists_literal_alg_rsdfo_stagnation_prob_counterexample`).

## Main declarations

- `Papers.arxiv_2102_12016.exists_literal_checkModel_chain_counterexample`
- `Papers.arxiv_2102_12016.exists_literal_alg_rsdfo_stagnation_prob_counterexample`

## Source correspondence

- `dfbgn.tex` (`arXiv:2102.12016`):
  - `` (line 339), lines 761 and 765, ``, and
    ``: `exists_literal_checkModel_chain_counterexample`,
    `exists_literal_alg_rsdfo_stagnation_prob_counterexample`.

## Formalization Notes

Witnesses the literal `` criticality flag discrepancy; see
`Papers/arxiv_2102_12016/RSDFOAlgorithm.lean` for the repaired transition predicate and
`Papers/arxiv_2102_12016/ErratumInaccurateStep.lean` and
`Papers/arxiv_2102_12016/ChernoffErrata.lean` for the remaining errata counterexamples.
-/

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2102_12016

section Erratum1CriticalityCheckModel

private noncomputable def chainTraj (k : ℕ) : RSDFOState 2 1 where
  x := 0; Δ := (1 / 2 : ℝ) ^ k; checkModel := decide (0 < k); Q := unitCol 2 0
  mHat := { constVal := 0, gradHat := 0, hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) }
  sHat := 0

private lemma chainTraj_step (k : ℕ) :
    IsLiteralRSDFOStep errataParams1 (quadObj 2) (chainTraj k) (chainTraj (k + 1)) ∧
      IsQFullyLinear (quadObj 2) (chainTraj k).Q (chainTraj k).x (chainTraj k).Δ
        errataParams1.κef errataParams1.κeg (chainTraj k).mHat := by
  simpa [chainTraj] using isLiteralRSDFOStep_crit_zero errataParams1_admissible.1 0
    (x := (0 : EuclideanSpace ℝ (Fin 2))) (Δ := (1 / 2 : ℝ) ^ k) (by positivity) (by simp)
    (stNext := chainTraj (k + 1)) rfl (by simp [chainTraj, pow_succ'])
    (by simp [chainTraj]) rfl

/-- **Criticality flag chain counterexample (`` line 339, line 765)**:
literal `` sets `CHECK_MODEL = TRUE` unconditionally inside the criticality branch
even when `mHat_k` is already `Q_k`-fully linear, producing consecutive `checkModel = true`
iterations and violating `#(K₁ᶜ) ≤ #(K₁) + 1` at `K = 3`. -/
public theorem exists_literal_checkModel_chain_counterexample :
    ∃ (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (traj : ℕ → RSDFOState 2 1),
      P.IsAdmissible ∧ P.βF ≤ c2Const P ∧ (P.γmin ^ 2)⁻¹ < P.γinc ∧
        (∀ y : EuclideanSpace ℝ (Fin 2), f y = (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
        IsSmoothObjective f 0 P.Δmax 0 1 ∧
        IsLiteralRSDFOTrajectory P f 0 traj ∧
        (∀ k : ℕ, (traj k).mHat.gradHat = 0 ∧ (traj k).mHat.hessHat = 1 ∧
          IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat) ∧
        (traj 1).checkModel = true ∧ (traj 2).checkModel = true ∧
        (resampleSet traj 3).card + 1 < (reuseSet traj 3).card := by
  refine ⟨errataParams1, quadObj 2, chainTraj, errataParams1_admissible.1,
    errataParams1_admissible.2.1, errataParams1_admissible.2.2, fun y ↦ quadObj_def 2 y,
    quadObj_isSmoothObjective 2 0 errataParams1.Δmax,
    ⟨rfl, by simp [chainTraj], rfl, fun k ↦ (chainTraj_step k).1⟩,
    fun k ↦ ⟨rfl, by simp [chainTraj], (chainTraj_step k).2⟩,
    by simp [chainTraj], by simp [chainTraj], ?_⟩
  have hres : resampleSet chainTraj 3 = {0} := by
    ext k; rw [mem_resampleSet_iff]; refine ⟨fun ⟨hk, hcm⟩ ↦ ?_, fun hk ↦ ?_⟩
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        simp [chainTraj] at hcm ⊢
    · rw [Finset.mem_singleton.mp hk]; simp [chainTraj]
  have hreu : reuseSet chainTraj 3 = {1, 2, 3} := by
    ext k; rw [mem_reuseSet_iff]; refine ⟨fun ⟨hk, hcm⟩ ↦ ?_, fun hk ↦ ?_⟩
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
        simp [chainTraj] at hcm ⊢
    · rcases Finset.mem_insert.mp hk with rfl | hk
      · simp [chainTraj]
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · simp [chainTraj]
        · rw [Finset.mem_singleton.mp hk]; simp [chainTraj]
  rw [hres, hreu]; norm_num

private noncomputable def stagX0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private noncomputable def stagTraj (ω : Fin 100) (k : ℕ) : RSDFOState 2 1 :=
  if ω = 0 then
    { x := stagX0, Δ := (1 / 2 : ℝ) ^ k, checkModel := decide (0 < k), Q := unitCol 2 0,
      mHat := { constVal := 1 / 2, gradHat := 0,
                hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) }, sHat := 0 }
  else if k = 0 then
    { x := stagX0, Δ := 1, checkModel := false, Q := unitCol 2 1,
      mHat := { constVal := 1 / 2, gradHat := EuclideanSpace.single 0 1,
                hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) },
      sHat := EuclideanSpace.single 0 (-1) }
  else
    { x := 0, Δ := 10 * (1 / 2 : ℝ) ^ (k - 1), checkModel := decide (1 < k), Q := unitCol 2 1,
      mHat := { constVal := 0, gradHat := 0,
                hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) }, sHat := 0 }

private lemma quadObj_stagX0 : quadObj 2 stagX0 = 1 / 2 := by
  rw [quadObj_def]; simp [stagX0, PiLp.norm_single]

private lemma stagTraj_isLiteral (ω : Fin 100) :
    IsLiteralRSDFOTrajectory errataParams1 (quadObj 2) stagX0 (stagTraj ω) := by
  by_cases hω : ω = 0
  · subst hω; rw [isLiteralRSDFOTrajectory_def]
    refine ⟨by simp [stagTraj], by simp [stagTraj], by simp [stagTraj], fun k ↦ ?_⟩
    simpa [stagTraj, quadObj_stagX0] using (isLiteralRSDFOStep_crit_zero
      errataParams1_admissible.1 0 (x := stagX0) (Δ := (1 / 2 : ℝ) ^ k) (by positivity)
      (by simp [stagX0]) (stNext := stagTraj 0 (k + 1))
      (by simp [stagTraj]) (by simp [stagTraj, pow_succ'])
      (by simp [stagTraj]) (by simp [stagTraj])).1
  · rw [isLiteralRSDFOTrajectory_def]
    refine ⟨by simp [stagTraj, hω], by simp [stagTraj, hω], by simp [stagTraj, hω], fun k ↦ ?_⟩
    rcases k with _ | k
    · rw [isLiteralRSDFOStep_def]
      have hsHat_eq : (stagTraj ω 0).sHat = Optimization.cauchyPoint
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (stagTraj ω 0).mHat.hessHat)
          (stagTraj ω 0).mHat.gradHat (stagTraj ω 0).Δ := by
        simpa [stagTraj, hω] using (cauchyPoint_fin_one_smul_one_le (g := 1) (h := 1) (Δ := 1)
          zero_lt_one zero_lt_one zero_lt_one (by norm_num)).symm
      have hlin : IsQFullyLinear (quadObj 2) (stagTraj ω 0).Q (stagTraj ω 0).x (stagTraj ω 0).Δ
          errataParams1.κef errataParams1.κeg (stagTraj ω 0).mHat := by
        have hx1 : stagX0.ofLp 1 = 1 := by simp [stagX0]
        simpa [stagTraj, hω, quadObj_stagX0, hx1] using
          isQFullyLinear_quadObj_unitCol_one_of_le 2 1 stagX0 zero_le_one
            (by rw [hx1]; simp) (by rw [hx1]; simp)
      have hnotCrit : ¬ IsCriticalityCondition errataParams1 (stagTraj ω 0).mHat
          (stagTraj ω 0).Δ (IsQFullyLinear (quadObj 2) (stagTraj ω 0).Q (stagTraj ω 0).x
            (stagTraj ω 0).Δ errataParams1.κef errataParams1.κeg (stagTraj ω 0).mHat) := by
        rw [not_isCriticalityCondition_iff]; left
        simp [stagTraj, hω, PiLp.norm_single]
      have hx_add : (stagTraj ω 0).x + (stagTraj ω 0).Q.toEuclideanLin (stagTraj ω 0).sHat = 0 := by
        simp [stagTraj, hω, unitCol_toEuclideanLin, stagX0]
      have he1' : (stagTraj ω 0).mHat.eval (stagTraj ω 0).sHat = 0 := by
        have h := single_model_eval (1 / 2) 1 1 (EuclideanSpace.single 0 (-1))
        let m0 : ReducedQuadModel 1 :=
          { constVal := 1 / 2, gradHat := EuclideanSpace.single 0 1,
            hessHat := (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) }
        have hm : (stagTraj ω 0).mHat = m0 := by simp [stagTraj, hω, m0]
        have hs : (stagTraj ω 0).sHat = EuclideanSpace.single 0 (-1) := by simp [stagTraj, hω]
        rw [hm, hs]; dsimp [m0]; rw [h]; simp; norm_num
      have hρ : rsdfoRatio (quadObj 2) (stagTraj ω 0).Q (stagTraj ω 0).x (stagTraj ω 0).mHat
          (stagTraj ω 0).sHat = 1 := by
        rw [rsdfoRatio_def, hx_add, show (stagTraj ω 0).x = stagX0 by simp [stagTraj, hω],
          quadObj_stagX0, quadObj_zero,
          show (stagTraj ω 0).mHat.eval 0 = 1 / 2 by simp [stagTraj, hω], he1']
        norm_num
      have hcauchy : IsCauchyStep errataParams1 (stagTraj ω 0).mHat (stagTraj ω 0).Δ
          (stagTraj ω 0).sHat := by
        rw [hsHat_eq]
        exact isCauchyStep_cauchyPoint (by simp) (by simp) _ (by simp [stagTraj, hω])
      refine ⟨by simp [stagTraj, hω, quadObj_stagX0], by simp [stagTraj, hω],
        by simp [stagTraj, hω], hcauchy,
        fun hc ↦ by simp [stagTraj, hω] at hc, fun hc ↦ by simp [stagTraj, hω] at hc,
        fun hc ↦ absurd hc hnotCrit,
        fun _ hs ↦ by
          have hs' : (1 : ℝ) < 1 / 4 := by
            simpa [stagTraj, hω, PiLp.norm_single] using hs
          linarith,
        fun _ _ ↦ ⟨fun _ ↦ by
            have h1 : (stagTraj ω 1).x = 0 := by simp [stagTraj, hω]
            rw [h1, ← hx_add],
          fun hlt ↦ by linarith [hρ, show errataParams1.η₁ ≤ 1 by simp; norm_num],
          fun _ ↦ by simp [stagTraj, hω, PiLp.norm_single]; norm_num,
          fun _ hlt ↦ by linarith [hρ, show errataParams1.η₂ ≤ 1 by simp; norm_num],
          fun hlt ↦ by linarith [hρ, show errataParams1.η₁ ≤ 1 by simp; norm_num],
          by
            have hcm1 : (stagTraj ω 1).checkModel = false := by simp [stagTraj, hω]
            have h2 : errataParams1.η₂ ≤ rsdfoRatio (quadObj 2) (stagTraj ω 0).Q
                (stagTraj ω 0).x (stagTraj ω 0).mHat (stagTraj ω 0).sHat := by
              rw [hρ, errataParams1_η₂]; norm_num
            simp only [hcm1, h2, true_or]⟩⟩
    · simpa [stagTraj, hω] using (isLiteralRSDFOStep_crit_zero errataParams1_admissible.1 1
        (x := (0 : EuclideanSpace ℝ (Fin 2))) (Δ := 10 * (1 / 2 : ℝ) ^ k) (by positivity)
        (by simp) (stNext := stagTraj ω (k + 2)) (by simp [stagTraj, hω])
        (by simp [stagTraj, hω, pow_succ']; ring)
        (by simp [stagTraj, hω]) (by simp [stagTraj, hω])).1

private lemma c4_errataParams1 :
    max (Real.log errataParams1.γincBar / Real.log (1 / errataParams1.γmax))
      (4 * (Real.log (1 / errataParams1.γmin) / Real.log errataParams1.γinc) /
        (1 - 2 * (Real.log (1 / errataParams1.γmin) / Real.log errataParams1.γinc))) = 6 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have h64 : (errataParams1.γincBar : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by simp; norm_num
  have hC₁ : Real.log errataParams1.γincBar / Real.log (1 / errataParams1.γmax) = 6 := by
    rw [errataParams1_γmax, h64, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num, Real.log_pow]
    push_cast; field_simp [hlog2.ne']
  have hC₃ : Real.log (1 / errataParams1.γmin) / Real.log errataParams1.γinc = 1 / 3 := by
    rw [errataParams1_γmin, show (1 : ℝ) / (1 / 4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
      show (errataParams1.γinc : ℝ) = (2 : ℝ) ^ (6 : ℕ) by simp; norm_num,
      Real.log_pow, Real.log_pow]
    push_cast; field_simp [hlog2.ne']; norm_num
  rw [hC₁, hC₃]; norm_num

/-- **Positive-probability stagnation counterexample (`` line 339;
``, ``)**: on the uniform probability space
`Fin 100` (`δ_S = 1 / 100 < 1 / (1 + C₄)`), every outcome yields a valid `IsLiteralRSDFOTrajectory`
satisfying subspace boundedness and conditional well-alignment and independence on resampled steps
(`checkModel = false`), while outcome `0` remains at `x₀ = (0, 1)` (`‖∇f(x₀)‖ = 1`) for all `k`
because criticality unconditionally sets `checkModel = true`, keeping the hitting probability
bounded by `99 / 100` for all `k`. -/
public theorem exists_literal_alg_rsdfo_stagnation_prob_counterexample :
    let Pμ : Measure (Fin 100) := uniformOn (Set.univ : Set (Fin 100))
    ∃ (P : RSDFOParams) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)) (traj : Fin 100 → ℕ → RSDFOState 2 1) (δ_S : ℝ),
      let C₁ := Real.log P.γincBar / Real.log (1 / P.γmax)
      let C₃ := Real.log (1 / P.γmin) / Real.log P.γinc
      let C₄ := max C₁ (4 * C₃ / (1 - 2 * C₃))
      IsProbabilityMeasure Pμ ∧
        P.IsAdmissible ∧ P.βF ≤ c2Const P ∧ (P.γmin ^ 2)⁻¹ < P.γinc ∧
        0 < C₄ ∧ δ_S = 1 / 100 ∧ 0 < δ_S ∧ δ_S < 1 / (1 + C₄) ∧
        (∀ y : EuclideanSpace ℝ (Fin 2), f y = (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧
        IsSmoothObjective f x₀ P.Δmax 0 1 ∧
        x₀ = EuclideanSpace.single 1 1 ∧ ‖gradient f x₀‖ = 1 ∧
        (∀ ω : Fin 100, IsLiteralRSDFOTrajectory P f x₀ (traj ω)) ∧
        (∀ ω : Fin 100, ∀ k : ℕ, ‖(traj ω k).Q‖ ≤ 1) ∧
        (traj 0 0).Q.transpose.toEuclideanLin (gradient f x₀) = 0 ∧
        (∀ ω : Fin 100, ω ≠ 0 → IsWellAligned P.αQ f (traj ω 0).Q x₀) ∧
        (∀ k : ℕ,
          Pμ.real {ω | (traj ω k).checkModel = false ∧
              ¬ IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x} ≤
            δ_S * Pμ.real {ω | (traj ω k).checkModel = false} ∧
          (0 < Pμ {ω | (traj ω k).checkModel = false} →
            1 - δ_S ≤ (Pμ[|{ω | (traj ω k).checkModel = false}]).real
                {ω | IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x} ∧
            IndepFun (fun ω ↦ (traj ω k).Q) (fun ω (j : Fin k) ↦ (traj ω j).Q)
              (Pμ[|{ω | (traj ω k).checkModel = false}]))) ∧
        (∀ k : ℕ, (traj 0 k).x = x₀ ∧ (1 ≤ k → (traj 0 k).checkModel = true) ∧
          ‖gradient f (traj 0 k).x‖ = 1) ∧
        (∀ k : ℕ, Pμ.real {ω | ∃ j ≤ k, ‖gradient f (traj ω j).x‖ ≤ 1 / 2} ≤ 99 / 100) ∧
        (∃ k₀ : ℕ, ∀ k ≥ k₀,
          Pμ.real {ω | ∃ j ≤ k, ‖gradient f (traj ω j).x‖ ≤ 1 / 2} <
            1 - Real.exp (-(k : ℝ) * (1 - δ_S - C₄ / (1 + C₄)) ^ 2 / (16 * (1 - δ_S)))) ∧
        Pμ.real {ω | ⨅ k : ℕ, ‖gradient f (traj ω k).x‖ = 0} ≤ 99 / 100 := by
  intro Pμ
  refine ⟨errataParams1, quadObj 2, stagX0, stagTraj, 1 / 100, inferInstance,
    errataParams1_admissible.1, errataParams1_admissible.2.1, errataParams1_admissible.2.2, ?_⟩
  have hC₄ := c4_errataParams1
  have hnorm_x₀ : ‖gradient (quadObj 2) stagX0‖ = 1 := by
    rw [quadObj_gradient, stagX0, PiLp.norm_single, norm_one]
  have hQ0_zero : (stagTraj 0 0).Q.transpose.toEuclideanLin (gradient (quadObj 2) stagX0) = 0 := by
    rw [quadObj_gradient]; simp [stagTraj, unitCol_transpose_toEuclideanLin, stagX0]
  have hQ0_nz : ∀ ω : Fin 100, ω ≠ 0 →
      IsWellAligned errataParams1.αQ (quadObj 2) (stagTraj ω 0).Q stagX0 := fun ω hω ↦ by
    rw [show (stagTraj ω 0).Q = unitCol 2 1 by simp [stagTraj, hω],
      isWellAligned_quadObj_unitCol_iff]
    simp [stagX0, PiLp.norm_single]; norm_num
  have hcard99 : (({0} : Finset (Fin 100))ᶜ : Finset (Fin 100)).card = 99 := by
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  have hcompl_bound : ∀ s : Set (Fin 100), (0 : Fin 100) ∉ s → Pμ.real s ≤ 99 / 100 := by
    intro s hs0
    have hsub : s ⊆ (({0} : Finset (Fin 100))ᶜ : Finset (Fin 100)) := fun ω hω ↦ by
      simp only [Finset.coe_compl, Finset.coe_singleton, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      rintro rfl; exact hs0 hω
    calc
      Pμ.real s ≤ Pμ.real (({0} : Finset (Fin 100))ᶜ : Finset (Fin 100)) := measureReal_mono hsub
      _ = 99 / 100 := by
          dsimp only [Pμ]
          rw [Finset.uniformOn_univ_real_finset ({0} : Finset (Fin 100))ᶜ, hcard99]
          norm_num
  have hzero_trap : ∀ k : ℕ, (stagTraj 0 k).x = stagX0 ∧
      (1 ≤ k → (stagTraj 0 k).checkModel = true) ∧
      ‖gradient (quadObj 2) (stagTraj 0 k).x‖ = 1 := fun k ↦
    ⟨by simp [stagTraj], fun hk ↦ by simp [stagTraj, show 0 < k from hk],
      by simp [stagTraj, hnorm_x₀]⟩
  have hhit_bound : ∀ k : ℕ,
      Pμ.real {ω | ∃ j ≤ k, ‖gradient (quadObj 2) (stagTraj ω j).x‖ ≤ 1 / 2} ≤ 99 / 100 := by
    intro k; refine hcompl_bound _ ?_; rintro ⟨j, _, hj⟩; rw [(hzero_trap j).2.2] at hj; linarith
  have hasymp : ∃ k₀ : ℕ, ∀ k ≥ k₀,
      Pμ.real {ω | ∃ j ≤ k, ‖gradient (quadObj 2) (stagTraj ω j).x‖ ≤ 1 / 2} <
        1 - Real.exp (-(k : ℝ) * (1 - 1 / 100 - 6 / (1 + 6)) ^ 2 / (16 * (1 - 1 / 100))) := by
    refine ⟨100000, fun k hk ↦ ?_⟩
    have hhit := hhit_bound k
    have hk_real : (100000 : ℝ) ≤ k := by exact_mod_cast hk
    have hc : (1 / 1000 : ℝ) ≤ (1 - 1 / 100 - 6 / (1 + 6)) ^ 2 / (16 * (1 - 1 / 100)) := by
      norm_num
    have harg : (100 : ℝ) ≤ (k : ℝ) * (1 - 1 / 100 - 6 / (1 + 6)) ^ 2 /
        (16 * (1 - 1 / 100)) := by
      calc
        (100 : ℝ) = 100000 * (1 / 1000) := by norm_num
        _ ≤ (k : ℝ) * ((1 - 1 / 100 - 6 / (1 + 6)) ^ 2 / (16 * (1 - 1 / 100))) :=
          mul_le_mul hk_real hc (by norm_num) (by linarith)
        _ = (k : ℝ) * (1 - 1 / 100 - 6 / (1 + 6)) ^ 2 / (16 * (1 - 1 / 100)) := by ring
    have h1 : Real.exp (-(k : ℝ) * (1 - 1 / 100 - 6 / (1 + 6)) ^ 2 / (16 * (1 - 1 / 100))) ≤
        Real.exp (-100) := Real.exp_le_exp.mpr (by
      have heq : -(k : ℝ) * (1 - 1 / 100 - 6 / (1 + 6)) ^ 2 / (16 * (1 - 1 / 100)) =
          -((k : ℝ) * (1 - 1 / 100 - 6 / (1 + 6)) ^ 2 / (16 * (1 - 1 / 100))) := by ring
      rw [heq]; exact neg_le_neg harg)
    have h2 : Real.exp (-100 : ℝ) < 1 / 100 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 100) (by norm_num)]
      linarith [Real.add_one_le_exp (100 : ℝ)]
    have hexp := lt_of_le_of_lt h1 h2; linarith
  have has_bound : Pμ.real {ω | ⨅ k : ℕ, ‖gradient (quadObj 2) (stagTraj ω k).x‖ = 0} ≤
      99 / 100 := by
    refine hcompl_bound _ ?_; intro h0
    have hconst : (fun k : ℕ ↦ ‖gradient (quadObj 2) (stagTraj 0 k).x‖) = fun _ ↦ (1 : ℝ) :=
      funext fun k ↦ (hzero_trap k).2.2
    simp only [Set.mem_ofPred_eq, hconst, ciInf_const] at h0; norm_num at h0
  change 0 < max _ _ ∧ _
  rw [hC₄]
  refine ⟨by norm_num, rfl, by norm_num, by norm_num, fun y ↦ quadObj_def 2 y,
    quadObj_isSmoothObjective 2 stagX0 errataParams1.Δmax, rfl, hnorm_x₀, stagTraj_isLiteral,
    fun ω k ↦ by dsimp [stagTraj]; split_ifs <;> exact norm_unitCol_le_one 2 _,
    hQ0_zero, hQ0_nz, ?_, hzero_trap, hhit_bound, hasymp, has_bound⟩
  intro k
  have hcm0 : {ω : Fin 100 | (stagTraj ω k).checkModel = false} =
      if k = 0 then Set.univ else if k = 1 then ({0}ᶜ : Set (Fin 100)) else ∅ := by
    ext ω; rcases k with _ | _ | k <;> by_cases hω : ω = 0 <;> simp [stagTraj, hω]
  rcases k with _ | _ | k
  · have hbad : {ω : Fin 100 | (stagTraj ω 0).checkModel = false ∧
        ¬ IsWellAligned errataParams1.αQ (quadObj 2) (stagTraj ω 0).Q (stagTraj ω 0).x} =
        ({0} : Finset (Fin 100)) := by
      ext ω; by_cases hω : ω = 0
      · subst hω
        simp only [Set.mem_ofPred_eq, stagTraj, ↓reduceIte, Finset.coe_singleton,
          Set.mem_singleton_iff, iff_true]
        refine ⟨rfl, ?_⟩; rw [isWellAligned_quadObj_unitCol_iff]
        simp [stagX0, PiLp.norm_single]
      · simp only [Set.mem_ofPred_eq, stagTraj, hω, ↓reduceIte, Finset.coe_singleton,
          Set.mem_singleton_iff, iff_false, not_and, not_not]
        intro _; rw [isWellAligned_quadObj_unitCol_iff]
        simp [stagX0, PiLp.norm_single]; norm_num
    have hbad_real : Pμ.real {ω : Fin 100 | (stagTraj ω 0).checkModel = false ∧
        ¬ IsWellAligned errataParams1.αQ (quadObj 2) (stagTraj ω 0).Q (stagTraj ω 0).x} =
        1 / 100 := by
      rw [hbad]; simpa [Pμ] using Finset.uniformOn_univ_real_finset ({0} : Finset (Fin 100))
    have hcm_univ : {ω : Fin 100 | (stagTraj ω 0).checkModel = false} = Set.univ := by
      simpa using hcm0
    refine ⟨by rw [hbad_real, hcm_univ, probReal_univ]; norm_num, fun _ ↦ ⟨?_, ?_⟩⟩
    · rw [hcm_univ, cond_univ]
      have hgood : {ω : Fin 100 | IsWellAligned errataParams1.αQ (quadObj 2) (stagTraj ω 0).Q
          (stagTraj ω 0).x} = (({0} : Finset (Fin 100))ᶜ : Finset (Fin 100)) := by
        ext ω; by_cases hω : ω = 0
        · subst hω
          simp only [Set.mem_ofPred_eq, stagTraj, ↓reduceIte, Finset.coe_compl,
            Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false,
            iff_false]
          rw [isWellAligned_quadObj_unitCol_iff]
          simp [stagX0, PiLp.norm_single]
        · simp only [Set.mem_ofPred_eq, stagTraj, hω, ↓reduceIte, Finset.coe_compl,
            Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff]
          rw [isWellAligned_quadObj_unitCol_iff]
          simp [stagX0, PiLp.norm_single]; norm_num
      rw [hgood]
      dsimp only [Pμ]
      rw [Finset.uniformOn_univ_real_finset ({0} : Finset (Fin 100))ᶜ, hcard99]
      norm_num
    · rw [hcm_univ, cond_univ]
      have hconst0 : (fun ω : Fin 100 ↦ fun j : Fin 0 ↦ (stagTraj ω j).Q) =
          fun _ ↦ Fin.elim0 := by ext ω j; exact Fin.elim0 j
      rw [hconst0]; exact indepFun_const_right _ _
  · have hcm1 : {ω : Fin 100 | (stagTraj ω 1).checkModel = false} = ({0} : Set (Fin 100))ᶜ := by
      simpa using hcm0
    have hbad1 : {ω : Fin 100 | (stagTraj ω 1).checkModel = false ∧
        ¬ IsWellAligned errataParams1.αQ (quadObj 2) (stagTraj ω 1).Q (stagTraj ω 1).x} = ∅ := by
      ext ω; by_cases hω : ω = 0
      · subst hω; simp [stagTraj]
      · simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro _
        rw [show (stagTraj ω 1).Q = unitCol 2 1 by simp [stagTraj, hω],
          show (stagTraj ω 1).x = 0 by simp [stagTraj, hω], isWellAligned_quadObj_unitCol_iff]
        simp
    refine ⟨by rw [hbad1, measureReal_empty]; positivity, fun hpos ↦ ?_⟩
    rw [hcm1] at hpos ⊢
    let _ : IsProbabilityMeasure (Pμ[|({0} : Set (Fin 100))ᶜ]) :=
      cond_isProbabilityMeasure (ne_of_gt hpos)
    have hae : ∀ᵐ ω ∂(Pμ[|({0} : Set (Fin 100))ᶜ]),
        IsWellAligned errataParams1.αQ (quadObj 2) (stagTraj ω 1).Q (stagTraj ω 1).x := by
      refine (ae_cond_mem (Set.Finite.measurableSet (Set.toFinite _))).mono fun ω hω ↦ ?_
      have hω' : ω ≠ 0 := by simpa using hω
      rw [show (stagTraj ω 1).Q = unitCol 2 1 by simp [stagTraj, hω'],
        show (stagTraj ω 1).x = 0 by simp [stagTraj, hω'], isWellAligned_quadObj_unitCol_iff]
      simp
    have hprob1 : Pμ[|({0} : Set (Fin 100))ᶜ]
        {ω | IsWellAligned errataParams1.αQ (quadObj 2) (stagTraj ω 1).Q (stagTraj ω 1).x} = 1 :=
      (mem_ae_iff_prob_eq_one MeasurableSet.of_discrete).mp hae
    have hae_const : (fun ω : Fin 100 ↦ fun j : Fin 1 ↦ (stagTraj ω j).Q) =ᵐ[Pμ[|({0} :
        Set (Fin 100))ᶜ]] fun _ _ ↦ unitCol 2 1 := by
      refine (ae_cond_mem (Set.Finite.measurableSet (Set.toFinite _))).mono fun ω hω ↦ ?_
      have hω' : ω ≠ 0 := by simpa using hω
      ext j i l; fin_cases j; simp [stagTraj, hω']
    refine ⟨?_, (indepFun_const_right _ _).congr Filter.EventuallyEq.rfl hae_const.symm⟩
    rw [measureReal_def, hprob1, ENNReal.toReal_one]; norm_num
  · have hcm_empty : {ω : Fin 100 | (stagTraj ω (k + 2)).checkModel = false} = ∅ := by
      simpa using hcm0
    have hbad_empty : {ω : Fin 100 | (stagTraj ω (k + 2)).checkModel = false ∧
        ¬ IsWellAligned errataParams1.αQ (quadObj 2) (stagTraj ω (k + 2)).Q
          (stagTraj ω (k + 2)).x} = ∅ := by
      ext ω
      have hcm_t : (stagTraj ω (k + 2)).checkModel = true := by
        by_cases hω : ω = 0 <;> simp [stagTraj, hω]
      simp [hcm_t]
    refine ⟨by rw [hcm_empty, hbad_empty, measureReal_empty, mul_zero], fun hpos ↦ ?_⟩
    rw [hcm_empty, measure_empty] at hpos; exact absurd hpos (lt_irrefl 0)

end Erratum1CriticalityCheckModel

end Papers.arxiv_2102_12016

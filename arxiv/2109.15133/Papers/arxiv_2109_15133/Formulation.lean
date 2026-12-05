module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Chung, Justin Krueger, Honghu Liu,
   "Least-Squares Finite Element Method for Ordinary Differential Equations", arXiv:2109.15133,
   https://arxiv.org/abs/2109.15133. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.IntervalEnergy.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Least-Squares Finite Element Variational Formulation for Nonlinear ODEs

This module formalizes the functional-analytic setting, sharp embedding constants, clamped trace,
Nemytskii `L²` composition, strong solution characterizations, least-squares objective functional
and minimization problems, and the non-autonomous to autonomous reduction for the least-squares
finite element method (`lsfem`) applied to first-order nonlinear ODE systems on `[0, T]`.

## Main declarations

* Carriers and embedding constants: `State`, `EnergySpace`, `StateL2`, `embContConst`,
  `embL2Const`, `embContConst_eq`, `embContConst_le_of_forall`, `norm_evalAtL_le_embContConst`,
  `sqrt_le_embL2Const`, `embL2Const_le`, `embL2Const_le_of_forall`, `norm_toL2L_le_embL2Const`,
  `exists_pos_norm_H1_equiv`.
* Clamped trace, Nemytskii composition, residual, and strong solutions: `evalExt`, `composeL2`,
  `continuous_composeL2`, `residualL2`, `continuous_residualL2`, `IsStrongSolution`,
  `isStrongSolution_iff_ae`, `isStrongSolution_iff_integral`.
* Least-squares objective and minimization problems: `lsfemObjective`, `IsLsfemMinimizer`,
  `IsLocalLsfemMinimizer`, `lsfemObjective_nonneg`, `lsfemObjective_eq_zero_iff_isStrongSolution`,
  `isLsfemMinimizer_top_iff_isStrongSolution`, `continuous_lsfemObjective`.
* Non-autonomous to autonomous reduction: `augVec`, `augHead`, `augTail`, `augVectorField`,
  `augForcing`, `augInit`, `augTrajectory`, `IsNonautonomousStrongSolution`,
  `nonautonomous_equiv_autonomous`, `exists_augTrajectory_of_isStrongSolution_aug`,
  `nonautonomousComposeL2`, `nonautonomousLsfemObjective`,
  `nonautonomousLsfemObjective_eq_lsfemObjective_augTrajectory`.

## Source correspondence

`lsfem_arXiv.tex` (`arXiv:2109.15133v1`):
* Section 2.1 (`\label{Sect_theory_prelim}`, lines 280–324): IVP,
  non-autonomous reduction (line 288), strong solution characterization (line 290), objective
  functional, global and subspace minimization problems, energy inner product and norm,
  `H¹`-energy norm equivalence (line 314), and sharp embedding constants.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace intervalIntegral FiniteElement
  FiniteElement.IntervalEnergySpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2109_15133

/-! ### Carriers -/

/-- Finite-dimensional Euclidean state space `ℝ^d` with the standard inner product. -/
abbrev State (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Initial-value energy Sobolev space `H¹(0, T; ℝ^d)` equipped with the energy inner product
`⟪u, v⟫_ℝ = ∫ t in Ioo 0 T, ⟪u'(t), v'(t)⟫_ℝ + ⟪u(0), v(0)⟫_ℝ`. -/
abbrev EnergySpace (d : ℕ) (T : ℝ) := FiniteElement.IntervalEnergySpace (State d) 0 T

/-- Bochner `L²(0, T; ℝ^d)` space on the open interval `(0, T)`. -/
abbrev StateL2 (d : ℕ) (T : ℝ) :=
  MeasureTheory.Lp (State d) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) T))

section PrivateHelpers

private lemma isFiniteMeasure_Ioo (T : ℝ) : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
  isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne

private lemma nontrivial_state_of_neZero (d : ℕ) [NeZero d] : Nontrivial (State d) := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin d ↦ (0 : ℝ)), WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ)), ?_⟩
  intro h
  have h0 := congrArg (fun v : State d ↦ v.ofLp ⟨0, NeZero.pos d⟩) h
  norm_num at h0

end PrivateHelpers

/-! ### 1. Embedding Constants -/

section Embeddings

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- Operator norm `\mathfrak{C}` of the continuous embedding
`EnergySpace d T →L[ℝ] C(Icc 0 T, State d)`. -/
def embContConst (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] : ℝ :=
  ‖IntervalEnergySpace.toContinuousMapL (H := State d) (a := (0 : ℝ)) (b := T)‖

/-- Unfolding identity for `embContConst`. -/
theorem embContConst_def :
    embContConst d T =
      ‖IntervalEnergySpace.toContinuousMapL (H := State d) (a := (0 : ℝ)) (b := T)‖ := by rfl

/-- Operator norm `\widetilde{\mathfrak{C}}` of the continuous embedding
`EnergySpace d T →L[ℝ] StateL2 d T`. -/
def embL2Const (d : ℕ) (T : ℝ) [Fact ((0 : ℝ) < T)] : ℝ :=
  ‖IntervalEnergySpace.toL2L (H := State d) (a := (0 : ℝ)) (b := T)‖

/-- Unfolding identity for `embL2Const`. -/
theorem embL2Const_def :
    embL2Const d T =
      ‖IntervalEnergySpace.toL2L (H := State d) (a := (0 : ℝ)) (b := T)‖ := by rfl

/-- Nonnegativity of `embContConst d T`. -/
theorem embContConst_nonneg : 0 ≤ embContConst d T := by
  rw [embContConst_def]
  exact norm_nonneg _

/-- Upper bound `embContConst d T ≤ √(1 + T)`. -/
theorem embContConst_le : embContConst d T ≤ Real.sqrt (1 + T) := by
  simpa only [embContConst_def, sub_zero] using
    norm_toContinuousMapL_le (H := State d) (a := (0 : ℝ)) (b := T)

/-- Exact value `embContConst d T = √(1 + T)` whenever `d ≠ 0`. -/
theorem embContConst_eq [NeZero d] : embContConst d T = Real.sqrt (1 + T) := by
  have : Nontrivial (State d) := nontrivial_state_of_neZero d
  simpa only [embContConst_def, sub_zero] using
    norm_toContinuousMapL_eq (H := State d) (a := (0 : ℝ)) (b := T)

/-- Positivity of `embContConst d T` whenever `d ≠ 0`. -/
theorem embContConst_pos [NeZero d] : 0 < embContConst d T := by
  rw [embContConst_eq]
  exact Real.sqrt_pos.mpr (by linarith [(Fact.out : (0 : ℝ) < T)])

/-- Uniform-norm bound `‖toContinuousMapL u‖ ≤ embContConst d T * ‖u‖`. -/
theorem norm_toContinuousMapL_le_embContConst (u : EnergySpace d T) :
    ‖toContinuousMapL u‖ ≤ embContConst d T * ‖u‖ := by
  rw [embContConst_def]
  exact ContinuousLinearMap.le_opNorm _ u

/-- Pointwise trace bound `‖evalAtL t u‖ ≤ embContConst d T * ‖u‖` for all `t ∈ [0, T]`. -/
theorem norm_evalAtL_le_embContConst (t : Icc (0 : ℝ) T) (u : EnergySpace d T) :
    ‖evalAtL t u‖ ≤ embContConst d T * ‖u‖ := by
  rw [evalAtL_eq_toContinuousMapL_apply]
  exact (ContinuousMap.norm_coe_le_norm (toContinuousMapL u) t).trans
    (norm_toContinuousMapL_le_embContConst u)

/-- Nonnegativity of `embL2Const d T`. -/
theorem embL2Const_nonneg : 0 ≤ embL2Const d T := by
  rw [embL2Const_def]
  exact norm_nonneg _

/-- Lower bound `√T ≤ embL2Const d T` whenever `d ≠ 0`. -/
theorem sqrt_le_embL2Const [NeZero d] : Real.sqrt T ≤ embL2Const d T := by
  have : Nontrivial (State d) := nontrivial_state_of_neZero d
  simpa only [embL2Const_def, sub_zero] using
    sqrt_sub_le_norm_toL2L (H := State d) (a := (0 : ℝ)) (b := T)

/-- Positivity of `embL2Const d T` whenever `d ≠ 0`. -/
theorem embL2Const_pos [NeZero d] : 0 < embL2Const d T := by
  have : Nontrivial (State d) := nontrivial_state_of_neZero d
  rw [embL2Const_def]
  exact norm_toL2L_pos (H := State d) (a := (0 : ℝ)) (b := T)

/-- Upper bound `embL2Const d T ≤ √(T + T ^ 2 / 2)`. -/
theorem embL2Const_le : embL2Const d T ≤ Real.sqrt (T + T ^ 2 / 2) := by
  simpa only [embL2Const_def, sub_zero] using
    norm_toL2L_le (H := State d) (a := (0 : ℝ)) (b := T)

/-- `L²`-embedding bound `‖toL2L u‖ ≤ embL2Const d T * ‖u‖`. -/
theorem norm_toL2L_le_embL2Const (u : EnergySpace d T) :
    ‖toL2L u‖ ≤ embL2Const d T * ‖u‖ := by
  rw [embL2Const_def]
  exact ContinuousLinearMap.le_opNorm _ u

/-- `embContConst d T` is the smallest constant `C ≥ 0` satisfying
`‖toContinuousMapL u‖ ≤ C * ‖u‖` for all `u : EnergySpace d T`. -/
theorem embContConst_le_of_forall {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : EnergySpace d T, ‖toContinuousMapL u‖ ≤ C * ‖u‖) :
    embContConst d T ≤ C := by
  rw [embContConst_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

/-- `embL2Const d T` is the smallest constant `C ≥ 0` satisfying
`‖toL2L u‖ ≤ C * ‖u‖` for all `u : EnergySpace d T`. -/
theorem embL2Const_le_of_forall {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u : EnergySpace d T, ‖toL2L u‖ ≤ C * ‖u‖) :
    embL2Const d T ≤ C := by
  rw [embL2Const_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hC h

/-- Equivalence between the energy norm `‖u‖` and the standard Sobolev `H¹(0, T; ℝ^d)` norm
`(‖u‖_{L²}² + ‖u'‖_{L²}²)^{1/2}`. -/
theorem exists_pos_norm_H1_equiv :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ u : EnergySpace d T,
      c₁ * ‖u‖ ≤ Real.sqrt (‖toL2L u‖ ^ 2 + ‖weakDerivL u‖ ^ 2) ∧
        Real.sqrt (‖toL2L u‖ ^ 2 + ‖weakDerivL u‖ ^ 2) ≤ c₂ * ‖u‖ :=
  exists_pos_h1Norm_equiv (H := State d) (a := (0 : ℝ)) (b := T)

end Embeddings

/-! ### 2. Clamped Trace, Nemytskii `L²` Composition, Residual, and Strong Solutions -/

section CompositionAndSolutions

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- Continuous extension of the trace `t ↦ evalAtL t u` to all of `ℝ` by clamping to `[0, T]`. -/
def evalExt (u : EnergySpace d T) (t : ℝ) : State d :=
  evalAtL (Set.projIcc (0 : ℝ) T (Fact.out : (0 : ℝ) < T).le t) u

/-- Unfolding identity for `evalExt`. -/
theorem evalExt_def (u : EnergySpace d T) (t : ℝ) :
    evalExt u t = evalAtL (Set.projIcc (0 : ℝ) T (Fact.out : (0 : ℝ) < T).le t) u := by rfl

theorem evalExt_of_mem (u : EnergySpace d T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    evalExt u t = evalAtL ⟨t, ht⟩ u := by
  rw [evalExt_def, Set.projIcc_of_mem (Fact.out : (0 : ℝ) < T).le ht]

@[simp]
theorem evalExt_coe (u : EnergySpace d T) (t : Icc (0 : ℝ) T) :
    evalExt u (t : ℝ) = evalAtL t u :=
  evalExt_of_mem u t.2

@[simp]
theorem evalExt_at_zero (u : EnergySpace d T) : evalExt u 0 = evalLeftL u := by
  rw [evalExt_of_mem u (left_mem_Icc.mpr (Fact.out : (0 : ℝ) < T).le)]
  have heq : (⟨0, left_mem_Icc.mpr (Fact.out : (0 : ℝ) < T).le⟩ : Icc (0 : ℝ) T) =
      leftEndpoint 0 T := Subtype.ext coe_leftEndpoint.symm
  rw [heq, evalAtL_leftEndpoint]

@[simp]
theorem evalExt_at_T (u : EnergySpace d T) : evalExt u T = evalRightL u := by
  rw [evalExt_of_mem u (right_mem_Icc.mpr (Fact.out : (0 : ℝ) < T).le)]
  have heq : (⟨T, right_mem_Icc.mpr (Fact.out : (0 : ℝ) < T).le⟩ : Icc (0 : ℝ) T) =
      rightEndpoint 0 T := Subtype.ext coe_rightEndpoint.symm
  rw [heq, evalAtL_rightEndpoint]

@[simp]
theorem evalExt_zero (t : ℝ) : evalExt (0 : EnergySpace d T) t = 0 := by
  rw [evalExt_def, map_zero]

@[simp]
theorem evalExt_add (u v : EnergySpace d T) (t : ℝ) :
    evalExt (u + v) t = evalExt u t + evalExt v t := by
  rw [evalExt_def, map_add, evalExt_def, evalExt_def]

@[simp]
theorem evalExt_sub (u v : EnergySpace d T) (t : ℝ) :
    evalExt (u - v) t = evalExt u t - evalExt v t := by
  rw [evalExt_def, map_sub, evalExt_def, evalExt_def]

@[simp]
theorem evalExt_smul (c : ℝ) (u : EnergySpace d T) (t : ℝ) :
    evalExt (c • u) t = c • evalExt u t := by
  rw [evalExt_def, map_smul, evalExt_def]

/-- `evalExt u` is globally continuous on `ℝ`. -/
theorem continuous_evalExt (u : EnergySpace d T) : Continuous (evalExt u) := by
  have heq : evalExt u = fun t ↦ toContinuousMapL u (Set.projIcc (0 : ℝ) T
      (Fact.out : (0 : ℝ) < T).le t) := by
    ext t
    rw [evalExt_def, evalAtL_eq_toContinuousMapL_apply]
  rw [heq]
  exact (toContinuousMapL u).continuous.comp continuous_projIcc

/-- Uniform pointwise norm bound `‖evalExt u t‖ ≤ embContConst d T * ‖u‖` for every `t : ℝ`. -/
theorem norm_evalExt_le_embContConst (u : EnergySpace d T) (t : ℝ) :
    ‖evalExt u t‖ ≤ embContConst d T * ‖u‖ :=
  norm_evalAtL_le_embContConst _ u

/-- Almost-everywhere agreement of `toL2L u` with `evalExt u` on `(0, T)`. -/
theorem toL2L_ae_eq_evalExt (u : EnergySpace d T) :
    (toL2L u : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] evalExt u := by
  filter_upwards [toL2L_ae_eq_toContinuousMapL u] with t ht
  rw [ht, evalExt_def, evalAtL_eq_toContinuousMapL_apply]

/-- Fundamental theorem of calculus for `evalExt u` from `0` to `t ∈ [0, T]`. -/
theorem evalExt_eq_evalLeftL_add_integral (u : EnergySpace d T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    evalExt u t = evalLeftL u + ∫ s in (0 : ℝ)..t, weakDerivL u s := by
  rw [evalExt_of_mem u ht]
  exact evalAtL_eq_evalLeftL_add_integral u ⟨t, ht⟩

/-- Continuity of `F` implies `t ↦ F (evalExt u t)` lies in `L²(0, T; ℝ^d)`. -/
theorem memLp_compose_evalExt {F : State d → State d} (hF : Continuous F) (u : EnergySpace d T) :
    MemLp (fun t ↦ F (evalExt u t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  memLp_two_Ioo_of_continuousOn_Icc (hF.comp (continuous_evalExt u)).continuousOn

/-- Nemytskii composition `u ↦ F ∘ u` in `L²(0, T; ℝ^d)`, defined unconditionally without proof
arguments and returning `0` when `t ↦ F (evalExt u t)` is not in `L²(0, T; ℝ^d)`. -/
def composeL2 (F : State d → State d) (u : EnergySpace d T) : StateL2 d T := by
  classical
  exact if h : MemLp (fun t ↦ F (evalExt u t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) then
    h.toLp (fun t ↦ F (evalExt u t))
  else 0

/-- Unfolding identity for `composeL2` whenever `t ↦ F (evalExt u t)` belongs to `L²`. -/
theorem composeL2_eq_toLp {F : State d → State d} {u : EnergySpace d T}
    (h : MemLp (fun t ↦ F (evalExt u t)) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    composeL2 F u = h.toLp (fun t ↦ F (evalExt u t)) := by
  classical simp only [composeL2, h, ↓reduceDIte]

/-- Almost-everywhere evaluation of `composeL2 F u` for continuous `F`. -/
theorem composeL2_ae_eq {F : State d → State d} (hF : Continuous F) (u : EnergySpace d T) :
    (composeL2 F u : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ F (evalExt u t) := by
  have h := memLp_compose_evalExt hF u
  rw [composeL2_eq_toLp h]
  exact h.coeFn_toLp

@[simp]
theorem composeL2_zero_field (u : EnergySpace d T) :
    composeL2 (0 : State d → State d) u = 0 := by
  apply Lp.ext
  have hc : Continuous (0 : State d → State d) := continuous_const
  filter_upwards [composeL2_ae_eq hc u,
    Lp.coeFn_zero (State d) 2 (volume.restrict (Ioo (0 : ℝ) T))] with t ht h0
  rw [ht, h0]; rfl

/-- Continuity of the Nemytskii operator `composeL2 F : EnergySpace d T → StateL2 d T` for any
continuous vector field `F : State d → State d`. -/
theorem continuous_composeL2 {F : State d → State d} (hF : Continuous F) :
    Continuous (composeL2 (d := d) (T := T) F) := by
  have hT : (0 : ℝ) < T := Fact.out
  rw [Metric.continuous_iff]
  intro u ε hε
  let K : Set (State d) := Metric.closedBall 0 (embContConst d T * (‖u‖ + 1))
  have huc : UniformContinuousOn F K :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hF.continuousOn
  have hε' : 0 < ε / (Real.sqrt T + 1) := by positivity
  obtain ⟨δ₁, hδ₁, hF_unif⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (Real.sqrt T + 1)) hε'
  let δ : ℝ := min 1 (δ₁ / (embContConst d T + 1))
  have hδ : 0 < δ :=
    lt_min zero_lt_one (div_pos hδ₁ (by linarith [embContConst_nonneg (d := d) (T := T)]))
  refine ⟨δ, hδ, fun v hv ↦ ?_⟩
  have hv_dist : ‖v - u‖ < δ := by simpa only [dist_eq_norm] using hv
  have hv1 : ‖v - u‖ < 1 := hv_dist.trans_le (min_le_left _ _)
  have hv_norm : ‖v‖ ≤ ‖u‖ + 1 := by
    calc ‖v‖ = ‖(v - u) + u‖ := by abel_nf
      _ ≤ ‖v - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ ‖u‖ + 1 := by linarith
  have hpt : ∀ t : ℝ, ‖F (evalExt v t) - F (evalExt u t)‖ < ε / (Real.sqrt T + 1) := fun t ↦ by
    have huK : evalExt u t ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_evalExt_le_embContConst u t).trans
        (mul_le_mul_of_nonneg_left (by linarith) embContConst_nonneg)
    have hvK : evalExt v t ∈ K := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_evalExt_le_embContConst v t).trans
        (mul_le_mul_of_nonneg_left hv_norm embContConst_nonneg)
    have hdiff : dist (evalExt v t) (evalExt u t) < δ₁ := by
      rw [dist_eq_norm, ← evalExt_sub]
      calc ‖evalExt (v - u) t‖ ≤ embContConst d T * ‖v - u‖ := norm_evalExt_le_embContConst _ t
        _ ≤ (embContConst d T + 1) * ‖v - u‖ := by
            nlinarith [norm_nonneg (v - u)]
        _ < (embContConst d T + 1) * (δ₁ / (embContConst d T + 1)) := by
            have hlt : ‖v - u‖ < δ₁ / (embContConst d T + 1) :=
              hv_dist.trans_le (min_le_right _ _)
            exact mul_lt_mul_of_pos_left hlt (by linarith [embContConst_nonneg (d := d) (T := T)])
        _ = δ₁ := mul_div_cancel₀ _ (by linarith [embContConst_nonneg (d := d) (T := T)])
    simpa only [dist_eq_norm] using hF_unif (evalExt v t) hvK (evalExt u t) huK hdiff
  have hsq_le : ‖composeL2 F v - composeL2 F u‖ ^ 2 ≤ T * (ε / (Real.sqrt T + 1)) ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    have hae : (fun t ↦ ‖(composeL2 F v - composeL2 F u) t‖ ^ 2) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ ‖F (evalExt v t) - F (evalExt u t)‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (composeL2 F v) (composeL2 F u), composeL2_ae_eq hF v,
        composeL2_ae_eq hF u] with t hsub hvt hut
      rw [hsub, Pi.sub_apply, hvt, hut]
    rw [integral_congr_ae hae]
    have hint1 : IntegrableOn (fun t ↦ ‖F (evalExt v t) - F (evalExt u t)‖ ^ 2) (Ioo (0 : ℝ) T) :=
      (((hF.comp (continuous_evalExt v)).sub (hF.comp (continuous_evalExt u))).norm.pow 2
        |>.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun _ : ℝ ↦ (ε / (Real.sqrt T + 1)) ^ 2) (Ioo (0 : ℝ) T) :=
      integrableOn_const measure_Ioo_lt_top.ne
    calc ∫ t in Ioo (0 : ℝ) T, ‖F (evalExt v t) - F (evalExt u t)‖ ^ 2
        ≤ ∫ _ in Ioo (0 : ℝ) T, (ε / (Real.sqrt T + 1)) ^ 2 :=
          setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun t _ ↦
            pow_le_pow_left₀ (norm_nonneg _) (hpt t).le 2
      _ = T * (ε / (Real.sqrt T + 1)) ^ 2 := by
          rw [setIntegral_const, Real.volume_real_Ioo_of_le hT.le, sub_zero, smul_eq_mul]
  have hrhs_lt : T * (ε / (Real.sqrt T + 1)) ^ 2 < ε ^ 2 := by
    have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
    have hfrac : Real.sqrt T / (Real.sqrt T + 1) < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    have hsq_eq :
        T * (ε / (Real.sqrt T + 1)) ^ 2 = (Real.sqrt T / (Real.sqrt T + 1)) ^ 2 * ε ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hT.le]; ring
    rw [hsq_eq]
    have hsq_lt : (Real.sqrt T / (Real.sqrt T + 1)) ^ 2 < 1 := by
      nlinarith [div_nonneg hsqrt_pos.le (show 0 ≤ Real.sqrt T + 1 by linarith)]
    nlinarith [sq_pos_of_pos hε]
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (composeL2 F v - composeL2 F u)]

/-- Differential equation residual `u' - F(u) - f` in `L²(0, T; ℝ^d)`. -/
def residualL2 (F : State d → State d) (f : StateL2 d T) (u : EnergySpace d T) : StateL2 d T :=
  weakDerivL u - composeL2 F u - f

/-- Unfolding identity for `residualL2`. -/
theorem residualL2_def (F : State d → State d) (f : StateL2 d T) (u : EnergySpace d T) :
    residualL2 F f u = weakDerivL u - composeL2 F u - f := by rfl

@[simp]
theorem residualL2_zero_field (f : StateL2 d T) (u : EnergySpace d T) :
    residualL2 0 f u = weakDerivL u - f := by
  rw [residualL2_def, composeL2_zero_field, sub_zero]

/-- Almost-everywhere evaluation of `residualL2 F f u` for continuous `F`. -/
theorem residualL2_ae_eq {F : State d → State d} (hF : Continuous F) (f : StateL2 d T)
    (u : EnergySpace d T) :
    (residualL2 F f u : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ weakDerivL u t - F (evalExt u t) - f t := by
  rw [residualL2_def]
  filter_upwards [Lp.coeFn_sub (weakDerivL u - composeL2 F u) f,
    Lp.coeFn_sub (weakDerivL u) (composeL2 F u), composeL2_ae_eq hF u] with t h1 h2 h3
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3]

/-- Continuity of `u ↦ residualL2 F f u` for continuous `F`. -/
theorem continuous_residualL2 {F : State d → State d} (hF : Continuous F) (f : StateL2 d T) :
    Continuous (residualL2 F f) := by
  have heq : residualL2 F f = fun u ↦ weakDerivL u - composeL2 F u - f :=
    funext (residualL2_def F f)
  rw [heq]
  exact ((weakDerivL.continuous).sub (continuous_composeL2 hF)).sub continuous_const

/-- `residualL2 F f u = 0` iff `weakDerivL u = composeL2 F u + f`. -/
theorem residualL2_eq_zero_iff (F : State d → State d) (f : StateL2 d T) (u : EnergySpace d T) :
    residualL2 F f u = 0 ↔ weakDerivL u = composeL2 F u + f := by
  rw [residualL2_def, sub_sub, sub_eq_zero]

/-- Strong solution predicate for the autonomous initial-value problem `y' = F(y) + f`, `y(0) = g`
in `EnergySpace d T`. -/
def IsStrongSolution (F : State d → State d) (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) : Prop :=
  evalLeftL y = g ∧ weakDerivL y = composeL2 F y + f

/-- Unfolding identity for `IsStrongSolution`. -/
theorem isStrongSolution_def (F : State d → State d) (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) :
    IsStrongSolution F f g y ↔ evalLeftL y = g ∧ weakDerivL y = composeL2 F y + f := by rfl

/-- Characterization of strong solutions by vanishing initial and differential residuals. -/
theorem isStrongSolution_iff_residualL2 (F : State d → State d) (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) :
    IsStrongSolution F f g y ↔ evalLeftL y = g ∧ residualL2 F f y = 0 := by
  rw [isStrongSolution_def, residualL2_eq_zero_iff]

/-- Pointwise almost-everywhere characterization of strong solutions for continuous `F`. -/
theorem isStrongSolution_iff_ae {F : State d → State d} (hF : Continuous F) (f : StateL2 d T)
    (g : State d) (y : EnergySpace d T) :
    IsStrongSolution F f g y ↔
      evalLeftL y = g ∧
        (weakDerivL y : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun t ↦ F (evalExt y t) + f t := by
  rw [isStrongSolution_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    rw [h]
    filter_upwards [Lp.coeFn_add (composeL2 F y) f, composeL2_ae_eq hF y] with t hadd hc
    rw [hadd, Pi.add_apply, hc]
  · intro hae
    apply Lp.ext
    filter_upwards [hae, Lp.coeFn_add (composeL2 F y) f, composeL2_ae_eq hF y] with t h1 hadd hc
    rw [h1, hadd, Pi.add_apply, hc]

/-- Volterra integral characterization of strong solutions for continuous `F`. -/
theorem isStrongSolution_iff_integral {F : State d → State d} (hF : Continuous F) (f : StateL2 d T)
    (g : State d) (y : EnergySpace d T) :
    IsStrongSolution F f g y ↔
      ∀ t : Icc (0 : ℝ) T,
        evalAtL t y = g + ∫ s in (0 : ℝ)..(t : ℝ), (F (evalExt y s) + f s) := by
  have hrhs_ae : ((composeL2 F y + f : StateL2 d T) : ℝ → State d) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) T)] fun s ↦ F (evalExt y s) + f s := by
    filter_upwards [Lp.coeFn_add (composeL2 F y) f, composeL2_ae_eq hF y] with s hadd hc
    rw [hadd, Pi.add_apply, hc]
  have hint_eq : ∀ t : Icc (0 : ℝ) T,
      ∫ s in (0 : ℝ)..(t : ℝ), (composeL2 F y + f : StateL2 d T) s =
        ∫ s in (0 : ℝ)..(t : ℝ), (F (evalExt y s) + f s) := fun t ↦ by
    rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2) hrhs_ae)
  constructor
  · intro hy t
    obtain ⟨hy1, hy2⟩ := (isStrongSolution_def F f g y).mp hy
    rw [evalAtL_eq_evalLeftL_add_integral y t, hy1, hy2, hint_eq t]
  · intro hvol
    let z : EnergySpace d T := volterraPrimitiveLIE (WithLp.toLp 2 (composeL2 F y + f, g))
    have hyz : y = z := by
      apply toContinuousMapL_injective
      apply ContinuousMap.ext
      intro t
      rw [← evalAtL_eq_toContinuousMapL_apply, ← evalAtL_eq_toContinuousMapL_apply, hvol t,
        evalAtL_volterraPrimitiveLIE]
      change g + ∫ s in (0 : ℝ)..(t : ℝ), (F (evalExt y s) + f s) =
        g + ∫ s in (0 : ℝ)..(t : ℝ), (composeL2 F y + f : StateL2 d T) s
      exact congrArg (g + ·) (hint_eq t).symm
    rw [isStrongSolution_def]
    have h1 : evalLeftL z = g :=
      evalLeftL_volterraPrimitiveLIE (WithLp.toLp 2 (composeL2 F y + f, g))
    have h2 : weakDerivL z = composeL2 F y + f :=
      weakDerivL_volterraPrimitiveLIE (WithLp.toLp 2 (composeL2 F y + f, g))
    rw [hyz, h1, h2, ← hyz]
    exact ⟨rfl, rfl⟩

/-- Integral formula `evalAtL t y = g + ∫ s in 0..t, (F (evalExt y s) + f s)` for a strong
solution `y`. -/
theorem evalAtL_eq_add_integral_of_isStrongSolution {F : State d → State d} (hF : Continuous F)
    {f : StateL2 d T} {g : State d} {y : EnergySpace d T} (hy : IsStrongSolution F f g y)
    (t : Icc (0 : ℝ) T) :
    evalAtL t y = g + ∫ s in (0 : ℝ)..(t : ℝ), (F (evalExt y s) + f s) :=
  (isStrongSolution_iff_integral hF f g y).mp hy t

end CompositionAndSolutions

/-! ### 3. Least-Squares Objective Functional and Minimization Problems -/

section ObjectiveAndMinimizers

variable {d : ℕ} {T : ℝ} [Fact ((0 : ℝ) < T)]

/-- Least-squares objective functional
`J(y; F, f, g) = (1 / 2) * ‖y' - F(y) - f‖_{L²} ^ 2 + (1 / 2) * ‖y(0) - g‖ ^ 2`. -/
def lsfemObjective (F : State d → State d) (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) : ℝ :=
  (1 / 2 : ℝ) * ‖residualL2 F f y‖ ^ 2 + (1 / 2 : ℝ) * ‖evalLeftL y - g‖ ^ 2

/-- Unfolding identity for `lsfemObjective`. -/
theorem lsfemObjective_def (F : State d → State d) (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) :
    lsfemObjective F f g y =
      (1 / 2 : ℝ) * ‖residualL2 F f y‖ ^ 2 + (1 / 2 : ℝ) * ‖evalLeftL y - g‖ ^ 2 := by rfl

/-- Global minimizer of `lsfemObjective F f g` over a linear subspace `S ⊆ EnergySpace d T`. -/
def IsLsfemMinimizer (F : State d → State d) (f : StateL2 d T) (g : State d)
    (S : Submodule ℝ (EnergySpace d T)) (y : EnergySpace d T) : Prop :=
  y ∈ S ∧ ∀ v ∈ S, lsfemObjective F f g y ≤ lsfemObjective F f g v

/-- Unfolding identity for `IsLsfemMinimizer`. -/
theorem isLsfemMinimizer_def (F : State d → State d) (f : StateL2 d T) (g : State d)
    (S : Submodule ℝ (EnergySpace d T)) (y : EnergySpace d T) :
    IsLsfemMinimizer F f g S y ↔
      y ∈ S ∧ ∀ v ∈ S, lsfemObjective F f g y ≤ lsfemObjective F f g v := by rfl

/-- Local minimizer of `lsfemObjective F f g` over a linear subspace `S ⊆ EnergySpace d T`. -/
def IsLocalLsfemMinimizer (F : State d → State d) (f : StateL2 d T) (g : State d)
    (S : Submodule ℝ (EnergySpace d T)) (y : EnergySpace d T) : Prop :=
  y ∈ S ∧ ∃ O ∈ 𝓝 y, ∀ v ∈ S, v ∈ O → lsfemObjective F f g y ≤ lsfemObjective F f g v

/-- Unfolding identity for `IsLocalLsfemMinimizer`. -/
theorem isLocalLsfemMinimizer_def (F : State d → State d) (f : StateL2 d T) (g : State d)
    (S : Submodule ℝ (EnergySpace d T)) (y : EnergySpace d T) :
    IsLocalLsfemMinimizer F f g S y ↔
      y ∈ S ∧ ∃ O ∈ 𝓝 y, ∀ v ∈ S, v ∈ O → lsfemObjective F f g y ≤ lsfemObjective F f g v := by
  rfl

/-- Every global minimizer on `S` is a local minimizer on `S`. -/
theorem IsLsfemMinimizer.isLocalLsfemMinimizer {F : State d → State d} {f : StateL2 d T}
    {g : State d} {S : Submodule ℝ (EnergySpace d T)} {y : EnergySpace d T}
    (hy : IsLsfemMinimizer F f g S y) : IsLocalLsfemMinimizer F f g S y :=
  ⟨hy.1, Set.univ, Filter.univ_mem, fun v hv _ ↦ hy.2 v hv⟩

/-- Nonnegativity of the least-squares objective functional. -/
theorem lsfemObjective_nonneg (F : State d → State d) (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) : 0 ≤ lsfemObjective F f g y := by
  rw [lsfemObjective_def]; positivity

/-- `lsfemObjective F f g y = 0` iff `y` is a strong solution of the IVP. -/
theorem lsfemObjective_eq_zero_iff_isStrongSolution (F : State d → State d) (f : StateL2 d T)
    (g : State d) (y : EnergySpace d T) :
    lsfemObjective F f g y = 0 ↔ IsStrongSolution F f g y := by
  rw [lsfemObjective_def, isStrongSolution_iff_residualL2]
  constructor
  · intro h
    have hnn1 : 0 ≤ ‖residualL2 F f y‖ ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ ‖evalLeftL y - g‖ ^ 2 := sq_nonneg _
    have h1 : ‖residualL2 F f y‖ ^ 2 = 0 := by linarith
    have h2 : ‖evalLeftL y - g‖ ^ 2 = 0 := by linarith
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h2)),
      norm_eq_zero.mp (sq_eq_zero_iff.mp h1)⟩
  · rintro ⟨hg, hres⟩
    simp [hg, hres]

/-- Every strong solution is a global minimizer of `lsfemObjective F f g` over `⊤`. -/
theorem isLsfemMinimizer_top_of_isStrongSolution {F : State d → State d} {f : StateL2 d T}
    {g : State d} {y : EnergySpace d T} (hy : IsStrongSolution F f g y) :
    IsLsfemMinimizer F f g ⊤ y := by
  rw [isLsfemMinimizer_def]
  refine ⟨trivial, fun v _ ↦ ?_⟩
  rw [(lsfemObjective_eq_zero_iff_isStrongSolution F f g y).mpr hy]
  exact lsfemObjective_nonneg F f g v

/-- When a strong solution exists, global minimizers over `⊤` coincide with strong solutions. -/
theorem isLsfemMinimizer_top_iff_isStrongSolution {F : State d → State d} {f : StateL2 d T}
    {g : State d} {yStar : EnergySpace d T} (hStar : IsStrongSolution F f g yStar)
    (y : EnergySpace d T) :
    IsLsfemMinimizer F f g ⊤ y ↔ IsStrongSolution F f g y := by
  refine ⟨fun hy ↦ ?_, isLsfemMinimizer_top_of_isStrongSolution⟩
  have hle : lsfemObjective F f g y ≤ 0 := by
    calc lsfemObjective F f g y
        ≤ lsfemObjective F f g yStar := ((isLsfemMinimizer_def F f g ⊤ y).mp hy).2 yStar trivial
      _ = 0 := (lsfemObjective_eq_zero_iff_isStrongSolution F f g yStar).mpr hStar
  exact (lsfemObjective_eq_zero_iff_isStrongSolution F f g y).mp
    (le_antisymm hle (lsfemObjective_nonneg F f g y))

/-- Uniqueness of the strong solution implies uniqueness of the global unconstrained minimizer. -/
theorem existsUnique_isLsfemMinimizer_top_of_existsUnique_isStrongSolution
    {F : State d → State d} {f : StateL2 d T} {g : State d}
    (h : ∃! y : EnergySpace d T, IsStrongSolution F f g y) :
    ∃! y : EnergySpace d T, IsLsfemMinimizer F f g ⊤ y := by
  obtain ⟨yStar, hyStar, huniq⟩ := h
  refine ⟨yStar, isLsfemMinimizer_top_of_isStrongSolution hyStar, fun y hy ↦ ?_⟩
  exact huniq y ((isLsfemMinimizer_top_iff_isStrongSolution hyStar y).mp hy)

/-- Continuity of `lsfemObjective F f g` for continuous `F`. -/
theorem continuous_lsfemObjective {F : State d → State d} (hF : Continuous F)
    (f : StateL2 d T) (g : State d) : Continuous (lsfemObjective F f g) := by
  have heq : lsfemObjective F f g =
      fun y ↦ (1 / 2 : ℝ) * ‖residualL2 F f y‖ ^ 2 + (1 / 2 : ℝ) * ‖evalLeftL y - g‖ ^ 2 :=
    funext (lsfemObjective_def F f g)
  rw [heq]
  have h1 : Continuous fun y : EnergySpace d T ↦ (1 / 2 : ℝ) * ‖residualL2 F f y‖ ^ 2 :=
    continuous_const.mul (((continuous_residualL2 hF f).norm).pow 2)
  have h2 : Continuous fun y : EnergySpace d T ↦ (1 / 2 : ℝ) * ‖evalLeftL y - g‖ ^ 2 :=
    continuous_const.mul (((evalLeftL.continuous.sub continuous_const).norm).pow 2)
  exact h1.add h2

end ObjectiveAndMinimizers

/-! ### 4. Non-Autonomous Reduction to Autonomous Form -/

section NonautonomousReduction

variable {d : ℕ} {T : ℝ}

/-- Prepend a scalar time coordinate `p : ℝ` to a state vector `x : State d`. -/
def augVec (p : ℝ) (x : State d) : State (d + 1) :=
  WithLp.toLp 2 (Fin.cons p x.ofLp)

/-- Unfolding identity for `augVec`. -/
theorem augVec_def (p : ℝ) (x : State d) :
    augVec p x = WithLp.toLp 2 (Fin.cons p x.ofLp) := by rfl

/-- Extract the leading time coordinate of an augmented state `z : State (d + 1)`. -/
def augHead (z : State (d + 1)) : ℝ := z.ofLp 0

/-- Unfolding identity for `augHead`. -/
theorem augHead_def (z : State (d + 1)) : augHead z = z.ofLp 0 := by rfl

/-- Extract the trailing `d` spatial coordinates of an augmented state `z : State (d + 1)`. -/
def augTail (z : State (d + 1)) : State d := WithLp.toLp 2 (Fin.tail z.ofLp)

/-- Unfolding identity for `augTail`. -/
theorem augTail_def (z : State (d + 1)) : augTail z = WithLp.toLp 2 (Fin.tail z.ofLp) := by rfl

@[simp]
theorem augHead_augVec (p : ℝ) (x : State d) : augHead (augVec p x) = p := by rfl

@[simp]
theorem augTail_augVec (p : ℝ) (x : State d) : augTail (augVec p x) = x := by
  apply WithLp.ofLp_injective; ext i; rfl

@[simp]
theorem augVec_augHead_augTail (z : State (d + 1)) : augVec (augHead z) (augTail z) = z := by
  apply WithLp.ofLp_injective
  exact Fin.cons_self_tail z.ofLp

theorem augVec_add (p₁ p₂ : ℝ) (x₁ x₂ : State d) :
    augVec (p₁ + p₂) (x₁ + x₂) = augVec p₁ x₁ + augVec p₂ x₂ := by
  apply WithLp.ofLp_injective; ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

theorem augVec_smul (c p : ℝ) (x : State d) :
    augVec (c * p) (c • x) = c • augVec p x := by
  apply WithLp.ofLp_injective; ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

theorem augVec_zero_zero : augVec (0 : ℝ) (0 : State d) = 0 := by
  apply WithLp.ofLp_injective; ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

/-- Continuous linear embedding `x ↦ (0, x)` from `State d` into `State (d + 1)`. -/
def augEmbedCLM : State d →L[ℝ] State (d + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := augVec 0
      map_add' := fun x y ↦ by simpa only [add_zero] using augVec_add 0 0 x y
      map_smul' := fun c x ↦ by
        simpa only [mul_zero, RingHom.id_apply] using augVec_smul c 0 x }

@[simp]
theorem augEmbedCLM_apply (x : State d) : augEmbedCLM x = augVec 0 x := by rfl

/-- Continuous linear projection `z ↦ augTail z` from `State (d + 1)` onto `State d`. -/
def augTailCLM : State (d + 1) →L[ℝ] State d :=
  LinearMap.toContinuousLinearMap
    { toFun := augTail
      map_add' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext i; rfl
      map_smul' := fun _ _ ↦ by apply WithLp.ofLp_injective; ext i; rfl }

@[simp]
theorem augTailCLM_apply (z : State (d + 1)) : augTailCLM z = augTail z := by rfl

/-- Continuous linear projection `z ↦ augHead z` from `State (d + 1)` onto `ℝ`. -/
def augHeadCLM : State (d + 1) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := augHead
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem augHeadCLM_apply (z : State (d + 1)) : augHeadCLM z = augHead z := by rfl

private lemma continuous_augVec : Continuous fun p : ℝ × State d ↦ augVec p.1 p.2 := by
  have hlin : Continuous fun p : ℝ × State d ↦
      p.1 • augVec 1 (0 : State d) + augEmbedCLM p.2 :=
    (continuous_fst.smul continuous_const).add (augEmbedCLM.continuous.comp continuous_snd)
  refine hlin.congr fun ⟨t, x⟩ ↦ ?_
  dsimp only
  rw [augEmbedCLM_apply, ← augVec_smul, mul_one, smul_zero, ← augVec_add, add_zero, zero_add]

/-- Augmented autonomous vector field `\widetilde{F}(p, y) = (1, F(p, y))`. -/
def augVectorField (F : ℝ → State d → State d) (z : State (d + 1)) : State (d + 1) :=
  augVec 1 (F (augHead z) (augTail z))

/-- Unfolding identity for `augVectorField`. -/
theorem augVectorField_def (F : ℝ → State d → State d) (z : State (d + 1)) :
    augVectorField F z = augVec 1 (F (augHead z) (augTail z)) := by rfl

/-- Continuity of `augVectorField F` when `Function.uncurry F` is continuous. -/
theorem continuous_augVectorField {F : ℝ → State d → State d}
    (hF : Continuous (Function.uncurry F)) : Continuous (augVectorField F) := by
  have heq : augVectorField F = fun z ↦ augVec 1 (F (augHead z) (augTail z)) :=
    funext (augVectorField_def F)
  rw [heq]
  have h1 : Continuous fun z : State (d + 1) ↦ ((1 : ℝ), F (augHead z) (augTail z)) :=
    continuous_const.prodMk (hF.comp (augHeadCLM.continuous.prodMk augTailCLM.continuous))
  exact continuous_augVec.comp h1

/-- Augmented forcing `\widetilde{f}(t) = (0, f(t))` in `L²(0, T; ℝ^{d+1})`. -/
def augForcing (f : StateL2 d T) : StateL2 (d + 1) T :=
  (augEmbedCLM (d := d)).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) f

/-- Unfolding identity for `augForcing`. -/
theorem augForcing_def (f : StateL2 d T) :
    augForcing f = (augEmbedCLM (d := d)).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) f := by rfl

/-- Almost-everywhere evaluation of `augForcing f`. -/
theorem augForcing_ae_eq (f : StateL2 d T) :
    (augForcing f : ℝ → State (d + 1)) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ augVec 0 (f t) := by
  rw [augForcing_def]
  filter_upwards [(augEmbedCLM (d := d)).coeFn_compLpL f] with t ht
  rw [ht, augEmbedCLM_apply]

/-- Augmented initial datum `\widetilde{g} = (0, g)`. -/
def augInit (g : State d) : State (d + 1) := augVec 0 g

/-- Unfolding identity for `augInit`. -/
theorem augInit_def (g : State d) : augInit g = augVec 0 g := by rfl

section WithHorizon

variable [Fact ((0 : ℝ) < T)]

/-- Augmented trajectory `t ↦ (t, y(t))` in `EnergySpace (d + 1) T`. -/
def augTrajectory (y : EnergySpace d T) : EnergySpace (d + 1) T :=
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := isFiniteMeasure_Ioo T
  volterraPrimitiveLIE (WithLp.toLp 2
    (Lp.const 2 (volume.restrict (Ioo (0 : ℝ) T)) (augVec 1 (0 : State d)) +
      augForcing (weakDerivL y), augInit (evalLeftL y)))

/-- Unfolding identity for `augTrajectory`. -/
theorem augTrajectory_def (y : EnergySpace d T) :
    augTrajectory y =
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
        isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
      volterraPrimitiveLIE (WithLp.toLp 2
        (Lp.const 2 (volume.restrict (Ioo (0 : ℝ) T)) (augVec 1 (0 : State d)) +
          augForcing (weakDerivL y), augInit (evalLeftL y))) := by rfl

@[simp]
theorem evalLeftL_augTrajectory (y : EnergySpace d T) :
    evalLeftL (augTrajectory y) = augInit (evalLeftL y) := by
  rw [augTrajectory_def, evalLeftL_volterraPrimitiveLIE]
  rfl

/-- Almost-everywhere weak derivative of `augTrajectory y` equals `t ↦ (1, y'(t))`. -/
theorem weakDerivL_augTrajectory_ae_eq (y : EnergySpace d T) :
    (weakDerivL (augTrajectory y) : ℝ → State (d + 1)) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ augVec 1 (weakDerivL y t) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := isFiniteMeasure_Ioo T
  have hwd : weakDerivL (augTrajectory y) =
      Lp.const 2 (volume.restrict (Ioo (0 : ℝ) T)) (augVec 1 (0 : State d)) +
        augForcing (weakDerivL y) := by
    rw [augTrajectory_def, weakDerivL_volterraPrimitiveLIE]
    rfl
  rw [hwd]
  filter_upwards [Lp.coeFn_add (Lp.const 2 (volume.restrict (Ioo (0 : ℝ) T))
      (augVec 1 (0 : State d))) (augForcing (weakDerivL y)),
    Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) T)) (augVec 1 (0 : State d)),
    augForcing_ae_eq (weakDerivL y)] with t hadd hc hf
  rw [hadd, Pi.add_apply, hc, Function.const_apply, hf, ← augVec_add, add_zero, zero_add]

@[simp]
theorem evalAtL_augTrajectory (y : EnergySpace d T) (t : Icc (0 : ℝ) T) :
    evalAtL t (augTrajectory y) = augVec (t : ℝ) (evalAtL t y) := by
  rw [evalAtL_eq_evalLeftL_add_integral, evalLeftL_augTrajectory, augInit_def,
    evalAtL_eq_evalLeftL_add_integral y t]
  have hint : ∫ s in (0 : ℝ)..(t : ℝ), weakDerivL (augTrajectory y) s =
      ∫ s in (0 : ℝ)..(t : ℝ), (augVec 1 (0 : State d) + augEmbedCLM (weakDerivL y s)) := by
    rw [intervalIntegral.integral_of_le t.2.1, intervalIntegral.integral_of_le t.2.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae
      ((ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right t.2.2)
        (weakDerivL_augTrajectory_ae_eq y)).mono fun s hs ↦ ?_)
    dsimp only at hs ⊢
    rw [hs, augEmbedCLM_apply, ← augVec_add, add_zero, zero_add]
  have hwd_int : IntervalIntegrable (weakDerivL y) volume 0 (t : ℝ) := by
    simpa only [coe_leftEndpoint] using intervalIntegrable_weakDerivL y (leftEndpoint 0 T) t
  have hemb_int :
      IntervalIntegrable (fun s ↦ augEmbedCLM (weakDerivL y s)) volume 0 (t : ℝ) :=
    ⟨(augEmbedCLM (d := d)).integrable_comp hwd_int.1,
      (augEmbedCLM (d := d)).integrable_comp hwd_int.2⟩
  rw [hint, intervalIntegral.integral_add intervalIntegrable_const hemb_int,
    intervalIntegral.integral_const, sub_zero,
    ContinuousLinearMap.intervalIntegral_comp_comm augEmbedCLM hwd_int]
  rw [augEmbedCLM_apply, ← augVec_smul, mul_one, smul_zero, ← augVec_add, ← augVec_add,
    zero_add, add_zero, zero_add]

/-- Strong solution predicate for the non-autonomous IVP `y' = F(t, y) + f(t)`, `y(0) = g`. -/
def IsNonautonomousStrongSolution (F : ℝ → State d → State d) (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) : Prop :=
  evalLeftL y = g ∧
    (weakDerivL y : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ F t (evalExt y t) + f t

/-- Unfolding identity for `IsNonautonomousStrongSolution`. -/
theorem isNonautonomousStrongSolution_def (F : ℝ → State d → State d) (f : StateL2 d T)
    (g : State d) (y : EnergySpace d T) :
    IsNonautonomousStrongSolution F f g y ↔
      evalLeftL y = g ∧
        (weakDerivL y : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun t ↦ F t (evalExt y t) + f t := by rfl

/-- Equivalence between strong solutions of the non-autonomous IVP `y' = F(t, y) + f(t)` and
strong solutions of the augmented autonomous IVP `z' = \widetilde{F}(z) + \widetilde{f}(t)` along
the augmented trajectory `z(t) = (t, y(t))`. -/
theorem nonautonomous_equiv_autonomous {F : ℝ → State d → State d}
    (hF : Continuous (Function.uncurry F)) (f : StateL2 d T) (g : State d) (y : EnergySpace d T) :
    IsNonautonomousStrongSolution F f g y ↔
      IsStrongSolution (augVectorField F) (augForcing f) (augInit g) (augTrajectory y) := by
  rw [isNonautonomousStrongSolution_def, isStrongSolution_iff_ae (continuous_augVectorField hF),
    evalLeftL_augTrajectory]
  have hinit : evalLeftL y = g ↔ augInit (evalLeftL y) = augInit g :=
    ⟨fun h ↦ by rw [h],
      fun h ↦ by simpa only [augInit_def, augTail_augVec] using congrArg augTail h⟩
  refine and_congr hinit ?_
  have hrhs_ae : (fun t ↦ augVectorField F (evalExt (augTrajectory y) t) + augForcing f t) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ augVec 1 (F t (evalExt y t) + f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, augForcing_ae_eq f] with t ht hf
    have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
    rw [evalExt_of_mem _ htIcc, evalAtL_augTrajectory, augVectorField_def, augHead_augVec,
      augTail_augVec, ← evalExt_of_mem y htIcc, hf, ← augVec_add, add_zero]
  constructor
  · intro hy
    filter_upwards [weakDerivL_augTrajectory_ae_eq y, hy, hrhs_ae] with t hd h1 hr
    rw [hd, h1, hr]
  · intro hz
    filter_upwards [weakDerivL_augTrajectory_ae_eq y, hz, hrhs_ae] with t hd h1 hr
    have heq : augVec 1 (weakDerivL y t) = augVec 1 (F t (evalExt y t) + f t) := by
      rw [← hd, h1, hr]
    simpa only [augTail_augVec] using congrArg augTail heq

/-- Every strong solution `z` of the augmented autonomous IVP is necessarily of the form
`z = augTrajectory y` for a strong solution `y` of the original non-autonomous IVP. -/
theorem exists_augTrajectory_of_isStrongSolution_aug {F : ℝ → State d → State d}
    (hF : Continuous (Function.uncurry F)) (f : StateL2 d T) (g : State d)
    {z : EnergySpace (d + 1) T}
    (hz : IsStrongSolution (augVectorField F) (augForcing f) (augInit g) z) :
    ∃ y : EnergySpace d T, z = augTrajectory y ∧ IsNonautonomousStrongSolution F f g y := by
  let y : EnergySpace d T := volterraPrimitiveLIE (WithLp.toLp 2
    ((augTailCLM (d := d)).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) (weakDerivL z),
      augTail (evalLeftL z)))
  have hz_ae := (isStrongSolution_iff_ae (continuous_augVectorField hF) (augForcing f) (augInit g)
    z).mp hz
  have hy_wd : weakDerivL y =
      (augTailCLM (d := d)).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) (weakDerivL z) :=
    weakDerivL_volterraPrimitiveLIE (WithLp.toLp 2
      ((augTailCLM (d := d)).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) (weakDerivL z),
        augTail (evalLeftL z)))
  have hy_ev : evalLeftL y = augTail (evalLeftL z) :=
    evalLeftL_volterraPrimitiveLIE (WithLp.toLp 2
      ((augTailCLM (d := d)).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T)) (weakDerivL z),
        augTail (evalLeftL z)))
  have hzeq : z = augTrajectory y := by
    apply (energyJetLIE (H := State (d + 1)) (a := (0 : ℝ)) (b := T)).injective
    apply WithLp.ofLp_injective
    rw [energyJetLIE_apply, energyJetLIE_apply]
    ext1
    · apply Lp.ext
      filter_upwards [hz_ae.2, augForcing_ae_eq f, weakDerivL_augTrajectory_ae_eq y,
        (augTailCLM (d := d)).coeFn_compLpL (weakDerivL z)] with t hzd hf hya hyt
      change weakDerivL z t = weakDerivL (augTrajectory y) t
      rw [hya, hy_wd, hyt, augTailCLM_apply]
      have hhead : augHead (weakDerivL z t) = 1 := by
        rw [hzd, augVectorField_def, hf, ← augVec_add, add_zero, augHead_augVec]
      rw [← hhead, augVec_augHead_augTail]
    · change evalLeftL z = evalLeftL (augTrajectory y)
      rw [evalLeftL_augTrajectory, augInit_def, hy_ev, hz_ae.1, augInit_def, augTail_augVec]
  exact ⟨y, hzeq, (nonautonomous_equiv_autonomous hF f g y).mpr (hzeq ▸ hz)⟩

private lemma norm_augVec_zero (x : State d) : ‖augVec 0 x‖ = ‖x‖ := by
  have hsq : ‖augVec 0 x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp [augVec_def]
  nlinarith [norm_nonneg (augVec 0 x), norm_nonneg x]

/-- Continuity of `Function.uncurry F` implies `t ↦ F t (evalExt u t)` lies in
`L²(0, T; ℝ^d)`. -/
theorem memLp_nonautonomousCompose_evalExt {F : ℝ → State d → State d}
    (hF : Continuous (Function.uncurry F)) (u : EnergySpace d T) :
    MemLp (fun t ↦ F t (evalExt u t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  memLp_two_Ioo_of_continuousOn_Icc
    (hF.comp (continuous_id.prodMk (continuous_evalExt u))).continuousOn

/-- Non-autonomous Nemytskii composition `u ↦ (t ↦ F(t, u(t)))` in `L²(0, T; ℝ^d)`, defined
unconditionally without proof arguments and returning `0` outside `L²(0, T; ℝ^d)`. -/
def nonautonomousComposeL2 (F : ℝ → State d → State d) (u : EnergySpace d T) : StateL2 d T := by
  classical
  exact if h : MemLp (fun t ↦ F t (evalExt u t)) 2 (volume.restrict (Ioo (0 : ℝ) T)) then
    h.toLp (fun t ↦ F t (evalExt u t))
  else 0

/-- Unfolding identity for `nonautonomousComposeL2` whenever `t ↦ F t (evalExt u t)` belongs
to `L²`. -/
theorem nonautonomousComposeL2_eq_toLp {F : ℝ → State d → State d} {u : EnergySpace d T}
    (h : MemLp (fun t ↦ F t (evalExt u t)) 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    nonautonomousComposeL2 F u = h.toLp (fun t ↦ F t (evalExt u t)) := by
  classical simp only [nonautonomousComposeL2, h, ↓reduceDIte]

/-- Almost-everywhere evaluation of `nonautonomousComposeL2 F u` for jointly continuous `F`. -/
theorem nonautonomousComposeL2_ae_eq {F : ℝ → State d → State d}
    (hF : Continuous (Function.uncurry F)) (u : EnergySpace d T) :
    (nonautonomousComposeL2 F u : ℝ → State d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ F t (evalExt u t) := by
  have h := memLp_nonautonomousCompose_evalExt hF u
  rw [nonautonomousComposeL2_eq_toLp h]
  exact h.coeFn_toLp

/-- Non-autonomous least-squares objective functional
`J_nonaut(y; F, f, g) = (1 / 2) * ‖y' - F(·, y) - f‖_{L²} ^ 2 + (1 / 2) * ‖y(0) - g‖ ^ 2`. -/
def nonautonomousLsfemObjective (F : ℝ → State d → State d) (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) : ℝ :=
  (1 / 2 : ℝ) * ‖weakDerivL y - nonautonomousComposeL2 F y - f‖ ^ 2 +
    (1 / 2 : ℝ) * ‖evalLeftL y - g‖ ^ 2

/-- Unfolding identity for `nonautonomousLsfemObjective`. -/
theorem nonautonomousLsfemObjective_def (F : ℝ → State d → State d) (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) :
    nonautonomousLsfemObjective F f g y =
      (1 / 2 : ℝ) * ‖weakDerivL y - nonautonomousComposeL2 F y - f‖ ^ 2 +
        (1 / 2 : ℝ) * ‖evalLeftL y - g‖ ^ 2 := by rfl

/-- Equivalence of the variational objective functional under the non-autonomous to autonomous
reduction: `J_nonaut(y; F, f, g) = J((t, y(t)); \widetilde{F}, \widetilde{f}, \widetilde{g})`. -/
theorem nonautonomousLsfemObjective_eq_lsfemObjective_augTrajectory {F : ℝ → State d → State d}
    (hF : Continuous (Function.uncurry F)) (f : StateL2 d T) (g : State d)
    (y : EnergySpace d T) :
    nonautonomousLsfemObjective F f g y =
      lsfemObjective (augVectorField F) (augForcing f) (augInit g) (augTrajectory y) := by
  rw [nonautonomousLsfemObjective_def, lsfemObjective_def]
  have hres_sq :
      ‖weakDerivL y - nonautonomousComposeL2 F y - f‖ ^ 2 =
        ‖residualL2 (augVectorField F) (augForcing f) (augTrajectory y)‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      Lp.coeFn_sub (weakDerivL y - nonautonomousComposeL2 F y) f,
      Lp.coeFn_sub (weakDerivL y) (nonautonomousComposeL2 F y),
      nonautonomousComposeL2_ae_eq hF y,
      residualL2_ae_eq (continuous_augVectorField hF) (augForcing f) (augTrajectory y),
      weakDerivL_augTrajectory_ae_eq y,
      augForcing_ae_eq f] with t ht hsub1 hsub2 hcomp hres hwd hf
    have htIcc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
    have haug_res :
        residualL2 (augVectorField F) (augForcing f) (augTrajectory y) t =
          augVec 0 (weakDerivL y t - F t (evalExt y t) - f t) := by
      rw [hres, hwd, evalExt_of_mem _ htIcc, evalAtL_augTrajectory, augVectorField_def,
        augHead_augVec, augTail_augVec, ← evalExt_of_mem y htIcc, hf]
      apply WithLp.ofLp_injective
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;>
        simp [augVec_def, sub_eq_add_neg, add_assoc]
    rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hcomp, haug_res, norm_augVec_zero]
  have hinit_sq : ‖evalLeftL y - g‖ ^ 2 = ‖evalLeftL (augTrajectory y) - augInit g‖ ^ 2 := by
    have hdiff : evalLeftL (augTrajectory y) - augInit g = augVec 0 (evalLeftL y - g) := by
      rw [evalLeftL_augTrajectory, augInit_def, augInit_def]
      apply WithLp.ofLp_injective
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i <;>
        simp [augVec_def, sub_eq_add_neg]
    rw [hdiff, norm_augVec_zero]
  rw [hres_sq, hinit_sq]

end WithHorizon

end NonautonomousReduction

end Papers.arxiv_2109_15133

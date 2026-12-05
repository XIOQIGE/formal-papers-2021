module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shara Balakrishnan, Aqib Hasnain, Rob
   Egbert, Enoch Yeung, "The Effect of Sensor Fusion on Data-Driven Learning of Koopman
   Operators", arXiv:2106.15091, https://arxiv.org/abs/2106.15091. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Data.Finset.MultiIndex
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2106_15091.AnalyticExistence
public import Papers.arxiv_2106_15091.Defs
public import Papers.arxiv_2106_15091.Observability
public import Papers.arxiv_2106_15091.OutputSpan

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Simulation Benchmark Systems, Delay-Embedded OC-KO, and Scaling Sign Errata

Formalization of Section 6 (`arXiv:2106.15091`) benchmark models, causal-jump time-delay OC-KO
lifting, concrete non-vacuity witnesses for the output-span and observability theorems, and
counterexamples documenting the printed affine-scaling sign errata:

1. **System with finite Koopman closure (Example 1)**:
   parametric 2-state discrete-time system `ex1Dyn` with quadratic nonlinearity and bilinear
   output `ex1Output`, 3-dimensional state-only `KoopmanRep` (`ex1StateKoopmanRep`), proof that
   the 3-dimensional state dictionary cannot capture `ex1Output` (`ex1_no_three_dim_ockoopman`),
   5-dimensional `SeqOCKoopmanRep` (`ex1SeqOCKoopmanRep`) with exact `5 × 5` Koopman and output
   matrices, explicit parametric and benchmark modal decomposition (`ex1_matrix_modal_decomp`),
   and instantiation of `OutputSpan` and `Observability` theorems on Example 1 witnesses.
2. **MEMS actuator with differential capacitor (Example 2)**:
   continuous-time Duffing-type vector field `memsVectorField` and capacitive sensor output
   `memsOutput`, real-analyticity on `{x | d + x 0 ≠ 0}`, and existence of an infinite-dimensional
   monomial `InfStateInclusiveOCKoopmanRep` around `0`
   (`mems_exists_infStateInclusiveOCKoopmanRep`).
3. **Activator-repressor clock and causal-jump time-delay OC-KO (Example 3)**:
   two-state Hill-kinetics oscillator `actRepVectorField` and reporter output `actRepOutput`,
   real-analyticity on the positive orthant, existence of infinite-dimensional monomial OC-KOs
   (`actRep_exists_infStateInclusiveOCKoopmanRep`), and causal-jump multi-step time-delay
   lifting via `R.K ^ nd` (`OCKoopmanRep.liftCausalJump`, `OCKoopmanRep.liftCausalJumpStacked`)
   with concrete `nd = 6` specialization.
4. **Affine coordinate-scaling sign errata**:
   general repaired affine-scaling OC-KO construction (`repairedScaledOCKoopmanRep`) with unit
   transpose eigenvalue (`repairedScaledK_transpose_sub_one_mulVec_last`), concrete benchmark
   instantiation, and explicit witness (`prop3_printed_sign_counterexample`) showing that both
   printed `+`-signs in the last columns of `K̃` and `W̃_h` fail on a coupled 2D nonlinear OC-KO.

## Main declarations

- `Papers.arxiv_2106_15091.ex1Dyn`,
  `Papers.arxiv_2106_15091.ex1Output`,
  `Papers.arxiv_2106_15091.ex1StateKoopmanRep`,
  `Papers.arxiv_2106_15091.ex1_no_three_dim_ockoopman`,
  `Papers.arxiv_2106_15091.ex1SeqOCKoopmanRep`,
  `Papers.arxiv_2106_15091.ex1_matrix_modal_decomp`.
- `Papers.arxiv_2106_15091.memsVectorField`,
  `Papers.arxiv_2106_15091.memsOutput`,
  `Papers.arxiv_2106_15091.mems_exists_infStateInclusiveOCKoopmanRep`.
- `Papers.arxiv_2106_15091.ActRepParams`,
  `Papers.arxiv_2106_15091.actRepVectorField`,
  `Papers.arxiv_2106_15091.actRepOutput`,
  `Papers.arxiv_2106_15091.actRep_exists_infStateInclusiveOCKoopmanRep`,
  `Papers.arxiv_2106_15091.causalJumpStateStep`,
  `Papers.arxiv_2106_15091.OCKoopmanRep.liftCausalJump`,
  `Papers.arxiv_2106_15091.OCKoopmanRep.liftCausalJumpStacked`.
- `Papers.arxiv_2106_15091.repairedScaledOCKoopmanRep`,
  `Papers.arxiv_2106_15091.prop3_printed_sign_counterexample`.

## Source correspondence

- `sections/6_SimulatedResults.tex`: Section 6 simulation benchmarks.
- `example_systems/system_theoretical_closure.tex`: Example 1
  (`\label{example theoretical closure}`, Eqs. (`eq: eg1 seq ocdeepDMD (a)`),
  (`eg1 sim theoretical solution`)).
- `example_systems/system_MEMSactuator_with_differential_capacitor.tex`: Example 2.
- `example_systems/system_activator_repressor_clock_4states.tex`: Example 3, Eq. (`eq: causal
  jump oc-deepDMD model`),
  and Table (`Table: All numerical examples`) (`n_d = 6`).
- `theorems/theorem_scaling.tex`: affine scaling formulas (`eq: transformed_state_dynamics`,
  `eq: transformed_output_equation`) and `sections/5_ocdeepDMD.tex` unit-eigenvalue property.

## Formalization Notes

- In `theorems/theorem_scaling.tex`, the `(2, 3)` block entry of
  `K̃` in (`eq: transformed_state_dynamics`) is printed as `K_{21} P⁻¹ b` instead of
  `- K_{21} P⁻¹ b`, and the third block entry of `W̃_h` in (`eq: transformed_output_equation`)
  is printed as `Q W_{h1} P⁻¹ b + c` instead of `- Q W_{h1} P⁻¹ b + c`, verified in Lean with
  standard axioms by `prop3_printed_sign_counterexample`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff Manifold Matrix

namespace Papers.arxiv_2106_15091

/-! ### 1. Example 1: System with Finite Koopman Closure -/

section Example1FiniteClosure

/-- Discrete-time 2-state nonlinear dynamics of the finite-closure benchmark:
`x_{k+1} = [a₁₁ x₀, a₂₁ x₀ + a₂₂ x₁ + γ x₀²]`. -/
def ex1Dyn (a₁₁ a₂₁ a₂₂ γ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![a₁₁ * x 0, a₂₁ * x 0 + a₂₂ * x 1 + γ * x 0 ^ 2]

/-- Definitional unfolding of `ex1Dyn`. -/
theorem ex1Dyn_def (a₁₁ a₂₁ a₂₂ γ : ℝ) (x : Fin 2 → ℝ) :
    ex1Dyn a₁₁ a₂₁ a₂₂ γ x = ![a₁₁ * x 0, a₂₁ * x 0 + a₂₂ * x 1 + γ * x 0 ^ 2] := rfl

/-- First coordinate of `ex1Dyn`. -/
@[simp, grind =]
theorem ex1Dyn_apply_zero (a₁₁ a₂₁ a₂₂ γ : ℝ) (x : Fin 2 → ℝ) :
    ex1Dyn a₁₁ a₂₁ a₂₂ γ x 0 = a₁₁ * x 0 := rfl

/-- Second coordinate of `ex1Dyn`. -/
@[simp, grind =]
theorem ex1Dyn_apply_one (a₁₁ a₂₁ a₂₂ γ : ℝ) (x : Fin 2 → ℝ) :
    ex1Dyn a₁₁ a₂₁ a₂₂ γ x 1 = a₂₁ * x 0 + a₂₂ * x 1 + γ * x 0 ^ 2 := rfl

/-- Scalar bilinear output `h(x) = [x₀ * x₁]` of the finite-closure benchmark. -/
def ex1Output (x : Fin 2 → ℝ) : Fin 1 → ℝ :=
  ![x 0 * x 1]

/-- Definitional unfolding of `ex1Output`. -/
theorem ex1Output_def (x : Fin 2 → ℝ) : ex1Output x = ![x 0 * x 1] := rfl

/-- Coordinate evaluation of `ex1Output`. -/
@[simp, grind =]
theorem ex1Output_apply (x : Fin 2 → ℝ) (i : Fin 1) :
    ex1Output x i = x 0 * x 1 := by
  rw [Fin.eq_zero i]
  rfl

private theorem stateInclusiveObs_fin3_eval (φ : (Fin 2 → ℝ) → (Fin 1 → ℝ)) (x : Fin 2 → ℝ) :
    stateInclusiveObs φ x 0 = x 0 ∧
      stateInclusiveObs φ x 1 = x 1 ∧
      stateInclusiveObs φ x 2 = φ x 0 :=
  ⟨stateInclusiveObs_castAdd φ x 0, stateInclusiveObs_castAdd φ x 1,
    stateInclusiveObs_natAdd φ x 0⟩

/-- Exact 3-dimensional state-only Koopman representation for `ex1Dyn` using the state-inclusive
dictionary `ψ₃(x) = [x₀, x₁, x₀²]`. -/
def ex1StateKoopmanRep (a₁₁ a₂₁ a₂₂ γ : ℝ) :
    KoopmanRep (Set.univ : Set (Fin 2 → ℝ)) (ex1Dyn a₁₁ a₂₁ a₂₂ γ) 3 where
  ψ := stateInclusiveObs (fun x : Fin 2 → ℝ ↦ ![x 0 ^ 2])
  K := Matrix.of
    ![![a₁₁, 0, 0],
      ![a₂₁, a₂₂, γ],
      ![0, 0, a₁₁ ^ 2]]
  koopman_eq x _ := by
    have hψ1 := stateInclusiveObs_fin3_eval (fun z : Fin 2 → ℝ ↦ ![z 0 ^ 2])
      (ex1Dyn a₁₁ a₂₁ a₂₂ γ x)
    have hψ0 := stateInclusiveObs_fin3_eval (fun z : Fin 2 → ℝ ↦ ![z 0 ^ 2]) x
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hψ1.1, hψ1.2.1, hψ1.2.2,
        hψ0.1, hψ0.2.1, hψ0.2.2];
      ring

/-- The 3-dimensional state-only dictionary `ψ₃(x) = [x₀, x₁, x₀²]` cannot represent `ex1Output`
linearly on `Set.univ`, so it cannot form an OC-KO for `(ex1Dyn, ex1Output)`. -/
theorem ex1_no_three_dim_ockoopman :
    ¬ ∃ Wh : Matrix (Fin 1) (Fin 3) ℝ,
      ∀ x : Fin 2 → ℝ,
        ex1Output x = Wh *ᵥ stateInclusiveObs (fun z : Fin 2 → ℝ ↦ ![z 0 ^ 2]) x := by
  rintro ⟨Wh, hWh⟩
  have h01 := congrFun (hWh ![0, 1]) 0
  have h11 := congrFun (hWh ![1, 1]) 0
  have hn11 := congrFun (hWh ![-1, 1]) 0
  have h10 := congrFun (hWh ![1, 0]) 0
  have ev := stateInclusiveObs_fin3_eval (fun z : Fin 2 → ℝ ↦ ![z 0 ^ 2])
  simp only [ex1Output_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    (ev ![0, 1]).1, (ev ![0, 1]).2.1, (ev ![0, 1]).2.2,
    (ev ![1, 1]).1, (ev ![1, 1]).2.1, (ev ![1, 1]).2.2,
    (ev ![-1, 1]).1, (ev ![-1, 1]).2.1, (ev ![-1, 1]).2.2,
    (ev ![1, 0]).1, (ev ![1, 0]).2.1, (ev ![1, 0]).2.2] at h01 h11 hn11 h10
  norm_num at h01 h11 hn11 h10
  linarith

/-- Witness in `admissibleKOs` that is outside `admissibleOCKOs` for the finite-closure system:
the 3-dimensional state Koopman representation `ex1StateKoopmanRep` cannot belong to
`admissibleOCKOs` for `ex1Output`. -/
theorem ex1StateKoopmanRep_not_in_admissibleOCKOs (a₁₁ a₂₁ a₂₂ γ : ℝ) :
    (⟨3, ex1StateKoopmanRep a₁₁ a₂₁ a₂₂ γ⟩ :
      Σ nL, KoopmanRep Set.univ (ex1Dyn a₁₁ a₂₁ a₂₂ γ) nL) ∈
      admissibleKOs Set.univ (ex1Dyn a₁₁ a₂₁ a₂₂ γ) \
        admissibleOCKOs Set.univ (ex1Dyn a₁₁ a₂₁ a₂₂ γ) ex1Output := by
  refine ⟨(mem_admissibleKOs _).mpr trivial, fun hmem ↦ ?_⟩
  rw [mem_admissibleOCKOs] at hmem
  rcases hmem with ⟨Wh, hWh⟩
  exact ex1_no_three_dim_ockoopman ⟨Wh, fun x ↦ hWh x (Set.mem_univ x)⟩

private theorem ex1_seq_obs4_eval (φx φy : (Fin 2 → ℝ) → (Fin 1 → ℝ)) (x : Fin 2 → ℝ) :
    Fin.append (stateInclusiveObs φx x) (φy x) 0 = x 0 ∧
      Fin.append (stateInclusiveObs φx x) (φy x) 1 = x 1 ∧
      Fin.append (stateInclusiveObs φx x) (φy x) 2 = φx x 0 ∧
      Fin.append (stateInclusiveObs φx x) (φy x) 3 = φy x 0 := by
  have ev := stateInclusiveObs_fin3_eval φx x
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Fin.append_left (stateInclusiveObs φx x) (φy x) 0).trans ev.1
  · exact (Fin.append_left (stateInclusiveObs φx x) (φy x) 1).trans ev.2.1
  · exact (Fin.append_left (stateInclusiveObs φx x) (φy x) 2).trans ev.2.2
  · exact Fin.append_right (stateInclusiveObs φx x) (φy x) 0

private theorem ex1_seq_obs5_eval (φx φy φxy : (Fin 2 → ℝ) → (Fin 1 → ℝ)) (x : Fin 2 → ℝ) :
    let v := Fin.append (stateInclusiveObs φx x) (Fin.append (φy x) (φxy x))
    v 0 = x 0 ∧ v 1 = x 1 ∧ v 2 = φx x 0 ∧ v 3 = φy x 0 ∧ v 4 = φxy x 0 := by
  have ev := stateInclusiveObs_fin3_eval φx x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (Fin.append_left (stateInclusiveObs φx x) _ 0).trans ev.1
  · exact (Fin.append_left (stateInclusiveObs φx x) _ 1).trans ev.2.1
  · exact (Fin.append_left (stateInclusiveObs φx x) _ 2).trans ev.2.2
  · exact (Fin.append_right (stateInclusiveObs φx x) _ 0).trans
      (Fin.append_left (φy x) (φxy x) 0)
  · exact (Fin.append_right (stateInclusiveObs φx x) _ 1).trans
      (Fin.append_right (φy x) (φxy x) 0)

/-- Sequential 5-dimensional OC-KO representation for `(ex1Dyn, ex1Output)` with
`φx(x) = [x₀²]`, `φy(x) = [x₀ x₁]`, and `φxy(x) = [x₀³]`. -/
def ex1SeqOCKoopmanRep (a₁₁ a₂₁ a₂₂ γ : ℝ) :
    SeqOCKoopmanRep (Set.univ : Set (Fin 2 → ℝ))
      (ex1Dyn a₁₁ a₂₁ a₂₂ γ) ex1Output 1 1 1 where
  φx x := ![x 0 ^ 2]
  φy x := ![x 0 * x 1]
  φxy x := ![x 0 ^ 3]
  K₁ := Matrix.of
    ![![a₁₁, 0, 0],
      ![a₂₁, a₂₂, γ],
      ![0, 0, a₁₁ ^ 2]]
  K₂ := Matrix.of
    ![![0, 0, a₁₁ * a₂₁, a₁₁ * a₂₂, a₁₁ * γ],
      ![0, 0, 0, 0, a₁₁ ^ 3]]
  Wh₁ := Matrix.of ![![0, 0, 0, 1]]
  state_koopman_eq x _ := by
    have hψ1 := stateInclusiveObs_fin3_eval (fun z : Fin 2 → ℝ ↦ ![z 0 ^ 2])
      (ex1Dyn a₁₁ a₂₁ a₂₂ γ x)
    have hψ0 := stateInclusiveObs_fin3_eval (fun z : Fin 2 → ℝ ↦ ![z 0 ^ 2]) x
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hψ1.1, hψ1.2.1, hψ1.2.2,
        hψ0.1, hψ0.2.1, hψ0.2.2];
      ring
  output_param_eq x _ := by
    have h4 := ex1_seq_obs4_eval (fun z : Fin 2 → ℝ ↦ ![z 0 ^ 2])
      (fun z : Fin 2 → ℝ ↦ ![z 0 * z 1]) x
    ext i
    rw [Fin.eq_zero i]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]
  closure_koopman_eq x _ := by
    have h5 := ex1_seq_obs5_eval (fun z : Fin 2 → ℝ ↦ ![z 0 ^ 2])
      (fun z : Fin 2 → ℝ ↦ ![z 0 * z 1]) (fun z : Fin 2 → ℝ ↦ ![z 0 ^ 3]) x
    ext i
    fin_cases i
    · change ex1Dyn a₁₁ a₂₁ a₂₂ γ x 0 * ex1Dyn a₁₁ a₂₁ a₂₂ γ x 1 =
        ∑ j : Fin 5, ![0, 0, a₁₁ * a₂₁, a₁₁ * a₂₂, a₁₁ * γ] j *
          Fin.append (stateInclusiveObs (fun z : Fin 2 → ℝ ↦ ![z 0 ^ 2]) x)
            (Fin.append ![x 0 * x 1] ![x 0 ^ 3]) j
      rw [Fin.sum_univ_five]
      simp [h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2]
      ring
    · change ex1Dyn a₁₁ a₂₁ a₂₂ γ x 0 ^ 3 =
        ∑ j : Fin 5, ![0, 0, 0, 0, a₁₁ ^ 3] j *
          Fin.append (stateInclusiveObs (fun z : Fin 2 → ℝ ↦ ![z 0 ^ 2]) x)
            (Fin.append ![x 0 * x 1] ![x 0 ^ 3]) j
      rw [Fin.sum_univ_five]
      simp [h5.2.2.2.2]
      ring

/-- Exact `5 × 5` Koopman matrix formula for `ex1SeqOCKoopmanRep.toOCKoopmanRep`. -/
theorem ex1OCKoopman_K_eq (a₁₁ a₂₁ a₂₂ γ : ℝ) :
    (ex1SeqOCKoopmanRep a₁₁ a₂₁ a₂₂ γ).toOCKoopmanRep.K =
      Matrix.of
        ![![a₁₁, 0, 0, 0, 0],
          ![a₂₁, a₂₂, γ, 0, 0],
          ![0, 0, a₁₁ ^ 2, 0, 0],
          ![0, 0, a₁₁ * a₂₁, a₁₁ * a₂₂, a₁₁ * γ],
          ![0, 0, 0, 0, a₁₁ ^ 3]] := by
  change (ex1SeqOCKoopmanRep a₁₁ a₂₁ a₂₂ γ).fullK = _
  rw [SeqOCKoopmanRep.fullK_def]
  have hf0 : (finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin (3 + 2)).symm 0 = Sum.inl 0 := by decide
  have hf1 : (finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin (3 + 2)).symm 1 = Sum.inl 1 := by decide
  have hf2 : (finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin (3 + 2)).symm 2 = Sum.inl 2 := by decide
  have hf3 : (finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin (3 + 2)).symm 3 = Sum.inr 0 := by decide
  have hf4 : (finSumFinEquiv : Fin 3 ⊕ Fin 2 ≃ Fin (3 + 2)).symm 4 = Sum.inr 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1SeqOCKoopmanRep, hf0, hf1, hf2, hf3, hf4]

/-- Exact `1 × 5` output matrix formula `W_h = [0, 0, 0, 1, 0]` for
`ex1SeqOCKoopmanRep.toOCKoopmanRep`. -/
theorem ex1OCKoopman_Wh_eq (a₁₁ a₂₁ a₂₂ γ : ℝ) :
    (ex1SeqOCKoopmanRep a₁₁ a₂₁ a₂₂ γ).toOCKoopmanRep.Wh =
      Matrix.of ![![0, 0, 0, 1, 0]] := by
  change (ex1SeqOCKoopmanRep a₁₁ a₂₁ a₂₂ γ).fullWh = _
  rw [SeqOCKoopmanRep.fullWh_def]
  have he0 : (finSumFinEquiv : Fin 4 ⊕ Fin 1 ≃ Fin (4 + 1)).symm 0 = Sum.inl 0 := by decide
  have he1 : (finSumFinEquiv : Fin 4 ⊕ Fin 1 ≃ Fin (4 + 1)).symm 1 = Sum.inl 1 := by decide
  have he2 : (finSumFinEquiv : Fin 4 ⊕ Fin 1 ≃ Fin (4 + 1)).symm 2 = Sum.inl 2 := by decide
  have he3 : (finSumFinEquiv : Fin 4 ⊕ Fin 1 ≃ Fin (4 + 1)).symm 3 = Sum.inl 3 := by decide
  have he4 : (finSumFinEquiv : Fin 4 ⊕ Fin 1 ≃ Fin (4 + 1)).symm 4 = Sum.inr 0 := by decide
  ext i j
  rw [Fin.eq_zero i]
  fin_cases j <;> simp [ex1SeqOCKoopmanRep, he0, he1, he2, he3, he4]

/-- Exact observable vector formula `ψ(x) = [x₀, x₁, x₀², x₀ x₁, x₀³]` for
`ex1SeqOCKoopmanRep.toOCKoopmanRep`. -/
theorem ex1OCKoopman_psi_eq (a₁₁ a₂₁ a₂₂ γ : ℝ) (x : Fin 2 → ℝ) :
    (ex1SeqOCKoopmanRep a₁₁ a₂₁ a₂₂ γ).toOCKoopmanRep.ψ x =
      ![x 0, x 1, x 0 ^ 2, x 0 * x 1, x 0 ^ 3] := by
  change (ex1SeqOCKoopmanRep a₁₁ a₂₁ a₂₂ γ).fullObs x = _
  rw [SeqOCKoopmanRep.fullObs_def]
  have h5 := ex1_seq_obs5_eval (fun z : Fin 2 → ℝ ↦ ![z 0 ^ 2])
    (fun z : Fin 2 → ℝ ↦ ![z 0 * z 1]) (fun z : Fin 2 → ℝ ↦ ![z 0 ^ 3]) x
  ext i; fin_cases i <;> first
    | exact h5.1 | exact h5.2.1 | exact h5.2.2.1 | exact h5.2.2.2.1 | exact h5.2.2.2.2

/-- On arbitrary valid snapshot matrices `(Xp, Xf, Yp)` generated by `(ex1Dyn, ex1Output)`,
`ex1SeqOCKoopmanRep` achieves zero loss in all three sequential OC-DMD subproblems and in the
direct OC-DMD objective. -/
theorem ex1_seqOCDMD_losses_zero (a₁₁ a₂₁ a₂₂ γ : ℝ) {N : ℕ}
    (Xp Xf : Matrix (Fin 2) (Fin N) ℝ) (Yp : Matrix (Fin 1) (Fin N) ℝ)
    (hXf : ∀ k : Fin N, (fun r ↦ Xf r k) = ex1Dyn a₁₁ a₂₁ a₂₂ γ (fun r ↦ Xp r k))
    (hYp : ∀ k : Fin N, (fun r ↦ Yp r k) = ex1Output (fun r ↦ Xp r k)) :
    let S := ex1SeqOCKoopmanRep a₁₁ a₂₁ a₂₂ γ
    seqOCDMDStateLoss Xp Xf (stateInclusiveObs S.φx) S.K₁ = 0 ∧
      seqOCDMDOutputLoss Xp Yp (stateInclusiveObs S.φx) S.φy S.Wh₁ = 0 ∧
      seqOCDMDClosureLoss Xp Xf (stateInclusiveObs S.φx) S.φy S.φxy S.K₂ = 0 ∧
      directOCDMDLoss Xp Xf Yp S.fullObs S.fullK S.fullWh = 0 :=
  (ex1SeqOCKoopmanRep a₁₁ a₂₁ a₂₂ γ).seqOCDMD_losses_zero Xp Xf Yp
    (fun _ ↦ Set.mem_univ _) hXf hYp

/-- The 5 Koopman eigenvalues of the finite-closure system:
`[a₁₁, a₂₂, a₁₁², a₁₁ a₂₂, a₁₁³]`. -/
def ex1Eigenvalues (a₁₁ a₂₂ : ℝ) : Fin 5 → ℝ :=
  ![a₁₁, a₂₂, a₁₁ ^ 2, a₁₁ * a₂₂, a₁₁ ^ 3]

/-- Explicit Koopman eigenfunctions `[x₀, x₁ + c₁ x₀ + c₂ x₀², x₀², x₀(x₁ + c₁ x₀ + c₂ x₀²), x₀³]`
where `c₁ = a₂₁ / (a₂₂ - a₁₁)` and `c₂ = γ / (a₂₂ - a₁₁²)`. -/
def ex1Eigenfunctions (c₁ c₂ : ℝ) : Fin 5 → (Fin 2 → ℝ) → ℝ :=
  ![fun x ↦ x 0,
    fun x ↦ x 1 + c₁ * x 0 + c₂ * x 0 ^ 2,
    fun x ↦ x 0 ^ 2,
    fun x ↦ x 0 * (x 1 + c₁ * x 0 + c₂ * x 0 ^ 2),
    fun x ↦ x 0 ^ 3]

/-- Each entry of `ex1Eigenfunctions` is a genuine Koopman eigenfunction on `Set.univ` with the
corresponding eigenvalue in `ex1Eigenvalues`, provided `a₂₂ ≠ a₁₁` and `a₂₂ ≠ a₁₁ ^ 2`. -/
theorem ex1Eigenfunctions_isKoopmanEigenfunctionOn (a₁₁ a₂₁ a₂₂ γ : ℝ)
    (h12 : a₂₂ ≠ a₁₁) (h12sq : a₂₂ ≠ a₁₁ ^ 2) (i : Fin 5) :
    let c₁ := a₂₁ / (a₂₂ - a₁₁)
    let c₂ := γ / (a₂₂ - a₁₁ ^ 2)
    IsKoopmanEigenfunctionOn (Set.univ : Set (Fin 2 → ℝ)) (ex1Dyn a₁₁ a₂₁ a₂₂ γ)
      (ex1Eigenvalues a₁₁ a₂₂ i) (ex1Eigenfunctions c₁ c₂ i) := by
  intro c₁ c₂
  have hd1 : a₂₂ - a₁₁ ≠ 0 := sub_ne_zero.mpr h12
  have hd2 : a₂₂ - a₁₁ ^ 2 ≠ 0 := sub_ne_zero.mpr h12sq
  rw [isKoopmanEigenfunctionOn_iff]
  fin_cases i
  · refine ⟨⟨![1, 0], Set.mem_univ _, by simp [ex1Eigenfunctions]⟩, fun x _ ↦ ?_⟩
    simp [ex1Eigenfunctions, ex1Eigenvalues]
  · refine ⟨⟨![0, 1], Set.mem_univ _, by simp [ex1Eigenfunctions]⟩, fun x _ ↦ ?_⟩
    simp [ex1Eigenfunctions, ex1Eigenvalues, c₁, c₂]
    field_simp [hd1, hd2]
    ring
  · refine ⟨⟨![1, 0], Set.mem_univ _, by simp [ex1Eigenfunctions]⟩, fun x _ ↦ ?_⟩
    simp [ex1Eigenfunctions, ex1Eigenvalues]
    ring
  · refine ⟨⟨![1, 1 - c₁ - c₂], Set.mem_univ _, ?_⟩, fun x _ ↦ ?_⟩
    · simp only [ex1Eigenfunctions]
      ring_nf
      norm_num
    · simp [ex1Eigenfunctions, ex1Eigenvalues, c₁, c₂]
      field_simp [hd1, hd2]
      ring
  · refine ⟨⟨![1, 0], Set.mem_univ _, by simp [ex1Eigenfunctions]⟩, fun x _ ↦ ?_⟩
    simp [ex1Eigenfunctions, ex1Eigenvalues]
    ring

/-- Explicit eigenvector matrix `V` transforming `ex1Eigenfunctions` back to the 5-dimensional
observable vector `ψ(x) = [x₀, x₁, x₀², x₀ x₁, x₀³]`. -/
def ex1ModalV (c₁ c₂ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![1, 0, 0, 0, 0],
      ![-c₁, 1, -c₂, 0, 0],
      ![0, 0, 1, 0, 0],
      ![0, 0, -c₁, 1, -c₂],
      ![0, 0, 0, 0, 1]]

/-- Explicit inverse `V⁻¹` mapping `ψ(x)` to `ex1Eigenfunctions`. -/
def ex1ModalVInv (c₁ c₂ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![1, 0, 0, 0, 0],
      ![c₁, 1, c₂, 0, 0],
      ![0, 0, 1, 0, 0],
      ![0, 0, c₁, 1, c₂],
      ![0, 0, 0, 0, 1]]

private theorem ex1ModalV_mul_inv (c₁ c₂ : ℝ) :
    ex1ModalV c₁ c₂ * ex1ModalVInv c₁ c₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex1ModalV, ex1ModalVInv, Matrix.mul_apply, Fin.sum_univ_five]

/-- `ex1ModalV` is invertible (`IsUnit (ex1ModalV c₁ c₂).det`) with inverse `ex1ModalVInv`. -/
theorem ex1ModalV_isUnit (c₁ c₂ : ℝ) :
    IsUnit (ex1ModalV c₁ c₂).det ∧ (ex1ModalV c₁ c₂)⁻¹ = ex1ModalVInv c₁ c₂ :=
  ⟨Matrix.isUnit_det_of_right_inverse (ex1ModalV_mul_inv c₁ c₂),
    Matrix.inv_eq_right_inv (ex1ModalV_mul_inv c₁ c₂)⟩

/-- Modal decomposition of the 5-dimensional finite-closure OC-KO when `a₂₂ ≠ a₁₁` and
`a₂₂ ≠ a₁₁ ^ 2`: `K = V * diagonal λ * V⁻¹` and `φ(x) = V⁻¹ *ᵥ ψ(x) = ex1Eigenfunctions`. -/
theorem ex1_matrix_modal_decomp (a₁₁ a₂₁ a₂₂ γ : ℝ)
    (h12 : a₂₂ ≠ a₁₁) (h12sq : a₂₂ ≠ a₁₁ ^ 2) :
    let c₁ := a₂₁ / (a₂₂ - a₁₁)
    let c₂ := γ / (a₂₂ - a₁₁ ^ 2)
    let R := (ex1SeqOCKoopmanRep a₁₁ a₂₁ a₂₂ γ).toOCKoopmanRep
    let V := ex1ModalV c₁ c₂
    let lam := ex1Eigenvalues a₁₁ a₂₂
    IsUnit V.det ∧
      R.K = V * Matrix.diagonal lam * V⁻¹ ∧
      (∀ x : Fin 2 → ℝ, V⁻¹ *ᵥ R.ψ x = fun i ↦ ex1Eigenfunctions c₁ c₂ i x) ∧
      (∀ x : Fin 2 → ℝ, ∀ i : Fin 5,
        (V⁻¹ *ᵥ R.ψ (ex1Dyn a₁₁ a₂₁ a₂₂ γ x)) i = lam i * (V⁻¹ *ᵥ R.ψ x) i) ∧
      (∀ x : Fin 2 → ℝ,
        R.ψ (ex1Dyn a₁₁ a₂₁ a₂₂ γ x) =
          ∑ i : Fin 5, (lam i * (V⁻¹ *ᵥ R.ψ x) i) • (fun j ↦ V j i)) := by
  intro c₁ c₂ R V lam
  have hd1 : a₂₂ - a₁₁ ≠ 0 := sub_ne_zero.mpr h12
  have hd2 : a₂₂ - a₁₁ ^ 2 ≠ 0 := sub_ne_zero.mpr h12sq
  obtain ⟨hV, hVinv⟩ := ex1ModalV_isUnit c₁ c₂
  have hdiag : R.K = V * Matrix.diagonal lam * V⁻¹ := by
    rw [ex1OCKoopman_K_eq, hVinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [V, ex1ModalV, ex1ModalVInv, lam, ex1Eigenvalues, c₁, c₂, Matrix.mul_apply,
        Matrix.vecMul_diagonal, Fin.sum_univ_five] <;>
      field_simp [hd1, hd2] <;>
      ring
  have hphi : ∀ x : Fin 2 → ℝ, V⁻¹ *ᵥ R.ψ x = fun i ↦ ex1Eigenfunctions c₁ c₂ i x := by
    intro x
    rw [hVinv, ex1OCKoopman_psi_eq]
    ext i
    fin_cases i <;>
      simp [ex1ModalVInv, ex1Eigenfunctions, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
      ring
  have hmod := koopman_matrix_modal_decomposition R.toKoopmanRep V hV lam hdiag
  exact ⟨hV, hdiag, hphi, fun x i ↦ hmod.1 x (Set.mem_univ x) i,
    fun x ↦ hmod.2 x (Set.mem_univ x)⟩

/-- Benchmark numerical specialization of the finite-closure system (`a₁₁ = 0.9`, `a₂₁ = -0.4`,
`a₂₂ = -0.8`, `γ = -0.9`), with eigenvalues `[0.9, -0.8, 0.81, -0.72, 0.729]`. -/
theorem ex1_benchmark_modal_decomp :
    let R := (ex1SeqOCKoopmanRep (9 / 10) (-2 / 5) (-4 / 5) (-9 / 10)).toOCKoopmanRep
    let c₁ : ℝ := 4 / 17
    let c₂ : ℝ := 90 / 161
    let V := ex1ModalV c₁ c₂
    let lam : Fin 5 → ℝ := ![9 / 10, -4 / 5, 81 / 100, -18 / 25, 729 / 1000]
    IsUnit V.det ∧
      R.K = V * Matrix.diagonal lam * V⁻¹ ∧
      (∀ x : Fin 2 → ℝ, ∀ i : Fin 5,
        (V⁻¹ *ᵥ R.ψ (ex1Dyn (9 / 10) (-2 / 5) (-4 / 5) (-9 / 10) x)) i =
          lam i * (V⁻¹ *ᵥ R.ψ x) i) ∧
      (∀ i : Fin 5, IsKoopmanEigenfunctionOn Set.univ
        (ex1Dyn (9 / 10) (-2 / 5) (-4 / 5) (-9 / 10)) (lam i)
        (ex1Eigenfunctions c₁ c₂ i)) := by
  have h12 : (-4 / 5 : ℝ) ≠ 9 / 10 := by norm_num
  have h12sq : (-4 / 5 : ℝ) ≠ (9 / 10 : ℝ) ^ 2 := by norm_num
  have hmod := ex1_matrix_modal_decomp (9 / 10) (-2 / 5) (-4 / 5) (-9 / 10) h12 h12sq
  have hc1 : (-2 / 5 : ℝ) / (-4 / 5 - 9 / 10) = 4 / 17 := by norm_num
  have hc2 : (-9 / 10 : ℝ) / (-4 / 5 - (9 / 10) ^ 2) = 90 / 161 := by norm_num
  have hlam : ex1Eigenvalues (9 / 10) (-4 / 5) =
      ![9 / 10, -4 / 5, 81 / 100, -18 / 25, 729 / 1000] := by
    ext i
    fin_cases i <;> norm_num [ex1Eigenvalues]
  dsimp only at hmod
  rw [hc1, hc2, hlam] at hmod
  refine ⟨hmod.1, hmod.2.1, hmod.2.2.2.1, fun i ↦ ?_⟩
  have heig := ex1Eigenfunctions_isKoopmanEigenfunctionOn (9 / 10) (-2 / 5) (-4 / 5) (-9 / 10)
    h12 h12sq i
  dsimp only at heig
  rwa [hc1, hc2, hlam] at heig

/-- The fourth eigenfunction `x₀ * (x₁ + c₁ x₀ + c₂ x₀²)` (needed for the output `x₀ * x₁`)
does not lie in the linear span of the 3-dimensional state dictionary `{x₀, x₁, x₀²}`. -/
theorem ex1_eig4_not_state_only (c₁ c₂ : ℝ) :
    ¬ ∃ w₀ w₁ w₂ : ℝ, ∀ x : Fin 2 → ℝ,
      ex1Eigenfunctions c₁ c₂ 3 x = w₀ * x 0 + w₁ * x 1 + w₂ * x 0 ^ 2 := by
  rintro ⟨w₀, w₁, w₂, hw⟩
  have h10 := hw ![1, 0]
  have h11 := hw ![1, 1]
  have hn10 := hw ![-1, 0]
  have hn11 := hw ![-1, 1]
  simp only [ex1Eigenfunctions, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] at h10 h11 hn10 hn11
  norm_num at h10 h11 hn10 hn11
  linarith

/-- Non-vacuity witnesses on the finite-closure system for the output-span dichotomy, proper
inclusion `K_{f,h} ⊂ K_f`, eigenfunction-product separation, and observable decomposition
conjugacy, plus full-column-rank, square-output, and full-observability specializations when state
and quadratic observables are measured. -/
theorem ex1_nonvacuity_theorems1_2 (a₁₁ a₂₁ a₂₂ γ : ℝ) :
    let f := ex1Dyn a₁₁ a₂₁ a₂₂ γ
    let R := (ex1SeqOCKoopmanRep a₁₁ a₂₁ a₂₂ γ).toOCKoopmanRep
    let h3 : (Fin 2 → ℝ) → (Fin 3 → ℝ) := stateInclusiveObs (fun x ↦ ![x 0 ^ 2])
    let R3 : OCKoopmanRep (Set.univ : Set (Fin 2 → ℝ)) f h3 3 :=
      { toKoopmanRep := ex1StateKoopmanRep a₁₁ a₂₁ a₂₂ γ
        Wh := 1
        output_eq := fun x _ ↦ by simp [h3, ex1StateKoopmanRep] }
    let φ1 : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0
    admissibleOCKOs Set.univ f ex1Output ⊂ admissibleKOs Set.univ f ∧
      (∃ hprod : IsKoopmanEigenfunctionOn Set.univ f (a₁₁ * a₁₁) (φ1 * φ1),
        (⟨1, koopmanRepOfEigenfunction hprod⟩ : Σ k, KoopmanRep Set.univ f k) ∈
          admissibleKOs Set.univ f \ admissibleOCKOs Set.univ f ex1Output) ∧
      (R.Wh.rank < 5 ∧
        let n_o := Matrix.observabilityRank R.K R.Wh
        let hn_o : n_o ≤ 2 + 1 + (1 + 1) :=
          (Fintype.card_fin (2 + 1 + (1 + 1))) ▸ Matrix.observabilityRank_le R.K R.Wh
        let N := Nat.pred n_o
        ∃ (T : Matrix (Fin 5) (Fin 5) ℝ) (Ko : Matrix (Fin n_o) (Fin n_o) ℝ)
          (Kobar : Matrix (Fin (5 - n_o)) (Fin n_o) ℝ)
          (K22 : Matrix (Fin (5 - n_o)) (Fin (5 - n_o)) ℝ) (Who : Matrix (Fin 1) (Fin n_o) ℝ)
          (ψo : (Fin 2 → ℝ) → (Fin n_o → ℝ)) (ψoBar : (Fin 2 → ℝ) → (Fin (5 - n_o) → ℝ))
          (Wψ : Matrix (Fin n_o) (Fin ((N + 1) * 1)) ℝ)
          (H : (Fin n_o → ℝ) ≃ₘ^⊤⟮𝓘(ℝ, Fin n_o → ℝ), 𝓘(ℝ, Fin n_o → ℝ)⟯ (Fin n_o → ℝ)),
          let Hmat := Wψ * horizonObservabilityMatrix Ko Who N
          IsUnit T.det ∧
            (∀ x : Fin 2 → ℝ, Wψ *ᵥ delayEmbeddedOutput ex1Output f N x = H (ψo x)) ∧
            (∀ x : Fin 2 → ℝ, Wψ *ᵥ delayEmbeddedOutput ex1Output f N (f x) =
              (Hmat * Ko * Hmat⁻¹) *ᵥ (Wψ *ᵥ delayEmbeddedOutput ex1Output f N x)) ∧
            (∀ x : Fin 2 → ℝ, (T⁻¹ *ᵥ R.ψ x) ∘ Fin.cast (Nat.add_sub_of_le hn_o) =
              Fin.append (ψo x) (ψoBar x)) ∧
            (T⁻¹ * R.K * T).submatrix
              (observableBlockEquiv hn_o) (observableBlockEquiv hn_o) =
              Matrix.fromBlocks Ko 0 Kobar K22 ∧
            (R.Wh * T).submatrix id (observableBlockEquiv hn_o) = Matrix.fromCols Who 0) ∧
      R3.Wh.rank = 3 ∧
      Matrix.observabilityRank R3.K R3.Wh = 3 ∧
      (∀ x : Fin 2 → ℝ, R3.ψ x = ((R3.Whᵀ * R3.Wh)⁻¹ * R3.Whᵀ) *ᵥ h3 x) ∧
      (∀ x : Fin 2 → ℝ, h3 (f x) = (R3.Wh * R3.K * R3.Wh⁻¹) *ᵥ h3 x) := by
  intro f R h3 R3 φ1
  have hnontriv : ∃ x ∈ (Set.univ : Set (Fin 2 → ℝ)), ex1Output x ≠ 0 :=
    ⟨![1, 1], Set.mem_univ _, fun h0 ↦ by have h := congrFun h0 0; norm_num at h⟩
  have hsub := admissibleOCKOs_ssubset_admissibleKOs Set.univ f ex1Output hnontriv
  have hφ1 : IsKoopmanEigenfunctionOn Set.univ f a₁₁ φ1 := by
    rw [isKoopmanEigenfunctionOn_iff]
    refine ⟨⟨![1, 0], Set.mem_univ _, by norm_num [φ1]⟩, fun x _ ↦ ?_⟩
    simp [φ1, f]
  have hprod_ne : ∃ x ∈ (Set.univ : Set (Fin 2 → ℝ)), (φ1 * φ1) x ≠ 0 :=
    ⟨![1, 0], Set.mem_univ _, by norm_num [φ1]⟩
  have hnot_prop : ¬ ∃ c : Fin 1 → ℝ, ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)),
      ex1Output x = (φ1 * φ1) x • c := by
    rintro ⟨c, hc⟩
    have h01 := congrFun (hc ![0, 1] (Set.mem_univ _)) 0
    have h11 := congrFun (hc ![1, 1] (Set.mem_univ _)) 0
    simp only [ex1Output_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, φ1,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h11
    norm_num at h01 h11
    have hc0 : c 0 = 1 := h11.symm
    have h12 := congrFun (hc ![1, 2] (Set.mem_univ _)) 0
    simp only [ex1Output_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, φ1,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h12
    rw [hc0] at h12
    norm_num at h12
  have hsep := product_eigenfunction_not_in_admissibleOCKOs hφ1 hφ1 hprod_ne hnot_prop
  have hWh_rank_lt : R.Wh.rank < 5 := by
    have hle : R.Wh.rank ≤ 1 := by simpa only [Fintype.card_fin] using R.Wh.rank_le_card_height
    omega
  obtain ⟨T, Ko, Kobar, K22, Who, ψo, ψoBar, Wψ, H, hTdet, hK, hWh, hψ, _, _, _, _, _, _, _,
      hzH, _, _, hzf, _⟩ := ockoopman_observable_decomp_diffeo R (Set.mapsTo_univ f Set.univ)
  have hR3_rank : R3.Wh.rank = 3 := by
    change (1 : Matrix (Fin 3) (Fin 3) ℝ).rank = 3
    rw [Matrix.rank_one, Fintype.card_fin]
  have hR3_obs : Matrix.observabilityRank R3.K R3.Wh = 3 := by
    have hbot : Matrix.unobservableSubmodule R3.K R3.Wh = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hv0 := (Matrix.mem_unobservableSubmodule_iff.mp hv) 0
      simpa [R3] using hv0
    simpa using (Matrix.observabilityRank_eq_card_iff_unobservableSubmodule_eq_bot _ _).mpr hbot
  have hfull := outputs_span_lifting_of_full_col_rank R3 hR3_rank
  obtain ⟨_, Hsq, _, _, _, _, hsq_step, _⟩ :=
    squareOutput_diffeo_conjugate R3 (Set.mapsTo_univ f Set.univ) hR3_rank
  exact ⟨hsub, ⟨hsep.1, hsep.2⟩,
    ⟨hWh_rank_lt, T, Ko, Kobar, K22, Who, ψo, ψoBar, Wψ, H, hTdet,
      fun x ↦ hzH x (Set.mem_univ x), fun x ↦ hzf x (Set.mem_univ x), hψ, hK, hWh⟩,
    hR3_rank, hR3_obs, fun x ↦ hfull.2.2.2.1 x (Set.mem_univ x),
    fun x ↦ hsq_step x (Set.mem_univ x)⟩

end Example1FiniteClosure

/-! ### 2. Example 2: MEMS Actuator with Differential Capacitor -/

section Example2MEMS

/-- Continuous-time Duffing-type vector field of the MEMS actuator:
`dx/dt = [x₁, -(k₁/m) x₀ - (c/m) x₁ - (k₃/m) x₀³]`. -/
noncomputable def memsVectorField (m k₁ c k₃ : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 1, -(k₁ / m) * x 0 - (c / m) * x 1 - (k₃ / m) * x 0 ^ 3]

/-- Definitional unfolding of `memsVectorField`. -/
theorem memsVectorField_def (m k₁ c k₃ : ℝ) (x : Fin 2 → ℝ) :
    memsVectorField m k₁ c k₃ x =
      ![x 1, -(k₁ / m) * x 0 - (c / m) * x 1 - (k₃ / m) * x 0 ^ 3] := rfl

/-- First coordinate of `memsVectorField`. -/
@[simp, grind =]
theorem memsVectorField_apply_zero (m k₁ c k₃ : ℝ) (x : Fin 2 → ℝ) :
    memsVectorField m k₁ c k₃ x 0 = x 1 := rfl

/-- Second coordinate of `memsVectorField`. -/
@[simp, grind =]
theorem memsVectorField_apply_one (m k₁ c k₃ : ℝ) (x : Fin 2 → ℝ) :
    memsVectorField m k₁ c k₃ x 1 =
      -(k₁ / m) * x 0 - (c / m) * x 1 - (k₃ / m) * x 0 ^ 3 := rfl

/-- Origin equilibrium of `memsVectorField`. -/
theorem memsVectorField_zero (m k₁ c k₃ : ℝ) : memsVectorField m k₁ c k₃ 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Forward Euler discretization `x + Δt • memsVectorField m k₁ c k₃ x` of the MEMS dynamics. -/
noncomputable def memsEulerMap (m k₁ c k₃ dt : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  x + dt • memsVectorField m k₁ c k₃ x

/-- Definitional unfolding of `memsEulerMap`. -/
theorem memsEulerMap_def (m k₁ c k₃ dt : ℝ) (x : Fin 2 → ℝ) :
    memsEulerMap m k₁ c k₃ dt x = x + dt • memsVectorField m k₁ c k₃ x := rfl

/-- Coordinate evaluation of `memsEulerMap`. -/
@[simp, grind =]
theorem memsEulerMap_apply (m k₁ c k₃ dt : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    memsEulerMap m k₁ c k₃ dt x i = x i + dt * memsVectorField m k₁ c k₃ x i := rfl

/-- Origin fixed point of `memsEulerMap`. -/
theorem memsEulerMap_zero (m k₁ c k₃ dt : ℝ) : memsEulerMap m k₁ c k₃ dt 0 = 0 := by
  simp [memsEulerMap_def, memsVectorField_zero]

/-- Differential capacitive voltage readout `y = [-(x₀ / (d + x₀)) * V_s]`. -/
noncomputable def memsOutput (d Vs : ℝ) (x : Fin 2 → ℝ) : Fin 1 → ℝ :=
  ![-(x 0 / (d + x 0)) * Vs]

/-- Definitional unfolding of `memsOutput`. -/
theorem memsOutput_def (d Vs : ℝ) (x : Fin 2 → ℝ) :
    memsOutput d Vs x = ![-(x 0 / (d + x 0)) * Vs] := rfl

/-- Coordinate evaluation of `memsOutput`. -/
@[simp, grind =]
theorem memsOutput_apply (d Vs : ℝ) (x : Fin 2 → ℝ) (i : Fin 1) :
    memsOutput d Vs x i = -(x 0 / (d + x 0)) * Vs := by rw [Fin.eq_zero i]; rfl

/-- Origin output value `memsOutput d Vs 0 = 0`. -/
theorem memsOutput_zero (d Vs : ℝ) : memsOutput d Vs 0 = 0 := by ext i; simp

/-- Admissible analyticity domain `{x : Fin 2 → ℝ | d + x₀ ≠ 0}` for the capacitive readout. -/
def memsDomain (d : ℝ) : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | d + x 0 ≠ 0}

/-- Definitional unfolding of `memsDomain`. -/
theorem memsDomain_def (d : ℝ) : memsDomain d = {x : Fin 2 → ℝ | d + x 0 ≠ 0} := rfl

/-- Membership characterization for `memsDomain`. -/
@[simp, grind =]
theorem mem_memsDomain_iff (d : ℝ) (x : Fin 2 → ℝ) : x ∈ memsDomain d ↔ d + x 0 ≠ 0 := Iff.rfl

/-- `memsDomain d` is open in `Fin 2 → ℝ`. -/
theorem isOpen_memsDomain (d : ℝ) : IsOpen (memsDomain d) :=
  (continuous_const.add (continuous_apply 0)).isOpen_preimage {0}ᶜ isOpen_compl_singleton

private lemma coord_analyticOnNhd_fin2 (j : Fin 2) (S : Set (Fin 2 → ℝ)) :
    AnalyticOnNhd ℝ (fun x : Fin 2 → ℝ ↦ x j) S :=
  fun x _ ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).analyticAt x

/-- The MEMS vector field is real-analytic everywhere on `Set.univ`. -/
theorem memsVectorField_analyticOnNhd (m k₁ c k₃ : ℝ) :
    AnalyticOnNhd ℝ (memsVectorField m k₁ c k₃) Set.univ := by
  rw [analyticOnNhd_pi_iff]; intro i
  have h0 := coord_analyticOnNhd_fin2 0 Set.univ; have h1 := coord_analyticOnNhd_fin2 1 Set.univ
  fin_cases i
  · exact h1
  · exact (((analyticOnNhd_const.mul h0).sub (analyticOnNhd_const.mul h1)).sub
      (analyticOnNhd_const.mul (h0.pow 3)))

/-- The discrete-time Euler map of the MEMS actuator is real-analytic everywhere on `Set.univ`. -/
theorem memsEulerMap_analyticOnNhd (m k₁ c k₃ dt : ℝ) :
    AnalyticOnNhd ℝ (memsEulerMap m k₁ c k₃ dt) Set.univ := by
  rw [analyticOnNhd_pi_iff]; intro i
  exact (coord_analyticOnNhd_fin2 i Set.univ).add (analyticOnNhd_const.mul
    ((analyticOnNhd_pi_iff.mp (memsVectorField_analyticOnNhd m k₁ c k₃)) i))

/-- The MEMS differential capacitive output is real-analytic on `memsDomain d`. -/
theorem memsOutput_analyticOnNhd (d Vs : ℝ) :
    AnalyticOnNhd ℝ (memsOutput d Vs) (memsDomain d) := by
  rw [analyticOnNhd_pi_iff]; intro i; rw [Fin.eq_zero i]
  have h0 := coord_analyticOnNhd_fin2 0 (memsDomain d)
  exact ((h0.div (analyticOnNhd_const.add h0) fun x hx ↦ hx).neg).mul analyticOnNhd_const

/-- Existence of an infinite-dimensional state-inclusive monomial OC-KO around the origin
for the MEMS vector field and differential-capacitor output whenever `d ≠ 0`. -/
theorem mems_exists_infStateInclusiveOCKoopmanRep (m k₁ c k₃ d Vs : ℝ) (hd : d ≠ 0) :
    ∃ r > 0, Metric.ball (0 : Fin 2 → ℝ) r ⊆ memsDomain d ∧
      ∃ R : InfStateInclusiveOCKoopmanRep (Metric.ball (0 : Fin 2 → ℝ) r)
        (memsVectorField m k₁ c k₃) (memsOutput d Vs) (MultiIndex 2),
        R.φ = fun x α ↦ MultiIndex.monomial x α := by
  have h0 : (0 : Fin 2 → ℝ) ∈ memsDomain d := by simp [hd]
  exact analytic_exists_stateInclusive_ocKoopman_zero (isOpen_memsDomain d) h0
    ((memsVectorField_analyticOnNhd m k₁ c k₃).mono (Set.subset_univ _))
    (memsOutput_analyticOnNhd d Vs)

/-- Existence of an infinite-dimensional state-inclusive monomial OC-KO around any admissible
state `x₀ ∈ memsDomain d` for the discretized MEMS Euler dynamics and capacitive output. -/
theorem memsEuler_exists_infStateInclusiveOCKoopmanRep (m k₁ c k₃ dt d Vs : ℝ)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ memsDomain d) :
    ∃ r > 0, Metric.ball x₀ r ⊆ memsDomain d ∧
      ∃ R : InfStateInclusiveOCKoopmanRep (Metric.ball x₀ r)
        (memsEulerMap m k₁ c k₃ dt) (memsOutput d Vs) (MultiIndex 2),
        R.φ = fun x α ↦ MultiIndex.monomial (x - x₀) α :=
  analytic_exists_stateInclusive_ocKoopman (isOpen_memsDomain d) hx₀
    ((memsEulerMap_analyticOnNhd m k₁ c k₃ dt).mono (Set.subset_univ _))
    (memsOutput_analyticOnNhd d Vs)

/-- Benchmark parameter specialization of the MEMS actuator (`m = 1`, `k₁ = 0.5`, `c = 1.0`,
`k₃ = 1.0`, `V_s = 0.4`, sampling interval `T_s = 0.5`) around the origin for any gap `d ≠ 0`. -/
theorem memsBenchmark_exists_infStateInclusiveOCKoopmanRep (d : ℝ) (hd : d ≠ 0) :
    ∃ r > 0, Metric.ball (0 : Fin 2 → ℝ) r ⊆ memsDomain d ∧
      ∃ R : InfStateInclusiveOCKoopmanRep (Metric.ball (0 : Fin 2 → ℝ) r)
        (memsEulerMap 1 (1 / 2) 1 1 (1 / 2)) (memsOutput d (2 / 5)) (MultiIndex 2),
        R.φ = fun x α ↦ MultiIndex.monomial x α := by
  have h0 : (0 : Fin 2 → ℝ) ∈ memsDomain d := by simp [hd]
  simpa only [sub_zero] using
    memsEuler_exists_infStateInclusiveOCKoopmanRep 1 (1 / 2) 1 1 (1 / 2) d (2 / 5) h0

end Example2MEMS

/-! ### 3. Example 3: Activator-Repressor Clock and Causal-Jump Delay OC-KO -/

section Example3ActRepAndDelay

/-- Kinetic and Hill parameters of the 2-state activator-repressor clock. -/
structure ActRepParams where
  /-- Degradation rate `γ_A` of activator `A`. -/ γA : ℝ
  /-- Degradation rate `γ_B` of repressor `B`. -/ γB : ℝ
  /-- Maximal expression constant `κ_A` for `A`. -/ κA : ℝ
  /-- Maximal expression constant `κ_B` for `B`. -/ κB : ℝ
  /-- Scale factor `δ_A` in the `A` synthesis term. -/ δA : ℝ
  /-- Scale factor `δ_B` in the `B` synthesis term. -/ δB : ℝ
  /-- Activated transcription coefficient `α_A`. -/ αA : ℝ
  /-- Activated transcription coefficient `α_B`. -/ αB : ℝ
  /-- Basal transcription coefficient `α_{A0}`. -/ αA0 : ℝ
  /-- Basal transcription coefficient `α_{B0}`. -/ αB0 : ℝ
  /-- Dissociation constant `K_A`. -/ KA : ℝ
  /-- Dissociation constant `K_B`. -/ KB : ℝ
  /-- Output reporter gain `k_{3n} = k_c / γ_c`. -/ k3n : ℝ
  /-- Output repression dissociation constant `k_{3d} = K_d`. -/ k3d : ℝ
  /-- Hill coefficient `n` for activator `A`. -/ nDeg : ℕ
  /-- Hill coefficient `m` for repressor `B`. -/ mDeg : ℕ

/-- Benchmark parameters of the activator-repressor clock (`γ_A = 0.7`, `γ_B = 0.5`,
`δ_A = δ_B = 1`, `α_{A0} = 0.4`, `α_{B0} = 0.004`, `α_A = α_B = 0.2`, `K_A = 0.1`, `K_B = 0.08`,
`κ_A = 0.9`, `κ_B = 0.5`, `n = 2`, `m = 3`, `k_{3n} = 3`, `k_{3d} = 1.08`). -/
noncomputable def actRepBenchmarkParams : ActRepParams :=
  { γA := 7 / 10, γB := 1 / 2, κA := 9 / 10, κB := 1 / 2, δA := 1, δB := 1,
    αA := 1 / 5, αB := 1 / 5, αA0 := 2 / 5, αB0 := 1 / 250, KA := 1 / 10, KB := 2 / 25,
    k3n := 3, k3d := 27 / 25, nDeg := 2, mDeg := 3 }

/-- Continuous-time vector field `(dA/dt, dB/dt)` of the activator-repressor clock on
`x = ![A, B]`. -/
noncomputable def actRepVectorField (p : ActRepParams) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-p.γA * x 0 + (p.κA / p.δA) * ((p.αA * (x 0 / p.KA) ^ p.nDeg + p.αA0) /
      (1 + (x 0 / p.KA) ^ p.nDeg + (x 1 / p.KB) ^ p.mDeg)),
    -p.γB * x 1 + (p.κB / p.δB) * ((p.αB * (x 0 / p.KA) ^ p.nDeg + p.αB0) /
      (1 + (x 0 / p.KA) ^ p.nDeg))]

/-- Definitional unfolding of `actRepVectorField`. -/
theorem actRepVectorField_def (p : ActRepParams) (x : Fin 2 → ℝ) :
    actRepVectorField p x =
      ![-p.γA * x 0 + (p.κA / p.δA) * ((p.αA * (x 0 / p.KA) ^ p.nDeg + p.αA0) /
          (1 + (x 0 / p.KA) ^ p.nDeg + (x 1 / p.KB) ^ p.mDeg)),
        -p.γB * x 1 + (p.κB / p.δB) * ((p.αB * (x 0 / p.KA) ^ p.nDeg + p.αB0) /
          (1 + (x 0 / p.KA) ^ p.nDeg))] := rfl

/-- First coordinate `dA/dt` of `actRepVectorField`. -/
@[simp, grind =]
theorem actRepVectorField_apply_zero (p : ActRepParams) (x : Fin 2 → ℝ) :
    actRepVectorField p x 0 =
      -p.γA * x 0 + (p.κA / p.δA) * ((p.αA * (x 0 / p.KA) ^ p.nDeg + p.αA0) /
        (1 + (x 0 / p.KA) ^ p.nDeg + (x 1 / p.KB) ^ p.mDeg)) := rfl

/-- Second coordinate `dB/dt` of `actRepVectorField`. -/
@[simp, grind =]
theorem actRepVectorField_apply_one (p : ActRepParams) (x : Fin 2 → ℝ) :
    actRepVectorField p x 1 =
      -p.γB * x 1 + (p.κB / p.δB) * ((p.αB * (x 0 / p.KA) ^ p.nDeg + p.αB0) /
        (1 + (x 0 / p.KA) ^ p.nDeg)) := rfl

/-- Forward Euler discretization `x + Δt • actRepVectorField p x` of the clock. -/
noncomputable def actRepEulerMap (p : ActRepParams) (dt : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  x + dt • actRepVectorField p x

/-- Definitional unfolding of `actRepEulerMap`. -/
theorem actRepEulerMap_def (p : ActRepParams) (dt : ℝ) (x : Fin 2 → ℝ) :
    actRepEulerMap p dt x = x + dt • actRepVectorField p x := rfl

/-- Coordinate evaluation of `actRepEulerMap`. -/
@[simp, grind =]
theorem actRepEulerMap_apply (p : ActRepParams) (dt : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    actRepEulerMap p dt x i = x i + dt * actRepVectorField p x i := rfl

/-- Steady-state fluorescent reporter output `C = [(k_{3n} A) / (1 + B / k_{3d})]`. -/
noncomputable def actRepOutput (p : ActRepParams) (x : Fin 2 → ℝ) : Fin 1 → ℝ :=
  ![p.k3n * x 0 / (1 + x 1 / p.k3d)]

/-- Definitional unfolding of `actRepOutput`. -/
theorem actRepOutput_def (p : ActRepParams) (x : Fin 2 → ℝ) :
    actRepOutput p x = ![p.k3n * x 0 / (1 + x 1 / p.k3d)] := rfl

/-- Coordinate evaluation of `actRepOutput`. -/
@[simp, grind =]
theorem actRepOutput_apply (p : ActRepParams) (x : Fin 2 → ℝ) (i : Fin 1) :
    actRepOutput p x i = p.k3n * x 0 / (1 + x 1 / p.k3d) := by rw [Fin.eq_zero i]; rfl

/-- Positive concentration orthant `{x : Fin 2 → ℝ | 0 < x₀ ∧ 0 < x₁}`. -/
def actRepPosOrthant : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1}

/-- Definitional unfolding of `actRepPosOrthant`. -/
theorem actRepPosOrthant_def : actRepPosOrthant = {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1} := rfl

/-- Membership characterization for `actRepPosOrthant`. -/
@[simp, grind =]
theorem mem_actRepPosOrthant_iff (x : Fin 2 → ℝ) :
    x ∈ actRepPosOrthant ↔ 0 < x 0 ∧ 0 < x 1 := Iff.rfl

/-- `actRepPosOrthant` is open in `Fin 2 → ℝ`. -/
theorem isOpen_actRepPosOrthant : IsOpen actRepPosOrthant :=
  ((continuous_apply 0).isOpen_preimage (Set.Ioi 0) isOpen_Ioi).inter
    ((continuous_apply 1).isOpen_preimage (Set.Ioi 0) isOpen_Ioi)

/-- The activator-repressor vector field is real-analytic on the positive orthant whenever
`K_A > 0` and `K_B > 0`. -/
theorem actRepVectorField_analyticOnNhd (p : ActRepParams) (hKA : 0 < p.KA) (hKB : 0 < p.KB) :
    AnalyticOnNhd ℝ (actRepVectorField p) actRepPosOrthant := by
  rw [analyticOnNhd_pi_iff]
  intro i
  have h0 := coord_analyticOnNhd_fin2 0 actRepPosOrthant
  have h1 := coord_analyticOnNhd_fin2 1 actRepPosOrthant
  have hA : AnalyticOnNhd ℝ (fun x : Fin 2 → ℝ ↦ (x 0 / p.KA) ^ p.nDeg) actRepPosOrthant :=
    (h0.div analyticOnNhd_const fun _ _ ↦ hKA.ne').pow p.nDeg
  have hB : AnalyticOnNhd ℝ (fun x : Fin 2 → ℝ ↦ (x 1 / p.KB) ^ p.mDeg) actRepPosOrthant :=
    (h1.div analyticOnNhd_const fun _ _ ↦ hKB.ne').pow p.mDeg
  have hden2 : ∀ x ∈ actRepPosOrthant, 1 + (x 0 / p.KA) ^ p.nDeg ≠ 0 := fun x hx ↦ by
    have hp : 0 ≤ (x 0 / p.KA) ^ p.nDeg := pow_nonneg (div_nonneg hx.1.le hKA.le) _
    linarith
  have hden1 : ∀ x ∈ actRepPosOrthant,
      1 + (x 0 / p.KA) ^ p.nDeg + (x 1 / p.KB) ^ p.mDeg ≠ 0 := fun x hx ↦ by
    have hpA : 0 ≤ (x 0 / p.KA) ^ p.nDeg := pow_nonneg (div_nonneg hx.1.le hKA.le) _
    have hpB : 0 ≤ (x 1 / p.KB) ^ p.mDeg := pow_nonneg (div_nonneg hx.2.le hKB.le) _
    linarith
  fin_cases i
  · exact (analyticOnNhd_const.mul h0).add (analyticOnNhd_const.mul
      (((analyticOnNhd_const.mul hA).add analyticOnNhd_const).div
        ((analyticOnNhd_const.add hA).add hB) hden1))
  · exact (analyticOnNhd_const.mul h1).add (analyticOnNhd_const.mul
      (((analyticOnNhd_const.mul hA).add analyticOnNhd_const).div
        (analyticOnNhd_const.add hA) hden2))

/-- Forward Euler discretization of the activator-repressor clock is real-analytic on the positive
orthant whenever `K_A > 0` and `K_B > 0`. -/
theorem actRepEulerMap_analyticOnNhd (p : ActRepParams) (dt : ℝ)
    (hKA : 0 < p.KA) (hKB : 0 < p.KB) :
    AnalyticOnNhd ℝ (actRepEulerMap p dt) actRepPosOrthant := by
  rw [analyticOnNhd_pi_iff]
  intro i
  exact (coord_analyticOnNhd_fin2 i actRepPosOrthant).add (analyticOnNhd_const.mul
    ((analyticOnNhd_pi_iff.mp (actRepVectorField_analyticOnNhd p hKA hKB)) i))

/-- Steady-state reporter output of the clock is real-analytic on `actRepPosOrthant` when
`k_{3d} > 0`. -/
theorem actRepOutput_analyticOnNhd (p : ActRepParams) (hk3d : 0 < p.k3d) :
    AnalyticOnNhd ℝ (actRepOutput p) actRepPosOrthant := by
  rw [analyticOnNhd_pi_iff]
  intro i
  rw [Fin.eq_zero i]
  have hden : AnalyticOnNhd ℝ (fun x : Fin 2 → ℝ ↦ 1 + x 1 / p.k3d) actRepPosOrthant :=
    analyticOnNhd_const.add
      ((coord_analyticOnNhd_fin2 1 actRepPosOrthant).div analyticOnNhd_const fun _ _ ↦ hk3d.ne')
  have hne : ∀ x ∈ actRepPosOrthant, 1 + x 1 / p.k3d ≠ 0 := fun x hx ↦ by
    have hd : 0 ≤ x 1 / p.k3d := div_nonneg hx.2.le hk3d.le
    linarith
  exact (analyticOnNhd_const.mul (coord_analyticOnNhd_fin2 0 actRepPosOrthant)).div hden hne

/-- Existence of an infinite-dimensional state-inclusive monomial OC-KO around any positive
concentration `x₀ ∈ actRepPosOrthant` for `(actRepVectorField p, actRepOutput p)`. -/
theorem actRep_exists_infStateInclusiveOCKoopmanRep (p : ActRepParams)
    (hKA : 0 < p.KA) (hKB : 0 < p.KB) (hk3d : 0 < p.k3d)
    (hδA : p.δA ≠ 0) (hδB : p.δB ≠ 0) {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ actRepPosOrthant) :
    p.δA ≠ 0 ∧ p.δB ≠ 0 ∧ ∃ r > 0, Metric.ball x₀ r ⊆ actRepPosOrthant ∧
      ∃ R : InfStateInclusiveOCKoopmanRep (Metric.ball x₀ r)
        (actRepVectorField p) (actRepOutput p) (MultiIndex 2),
        R.φ = fun x α ↦ MultiIndex.monomial (x - x₀) α :=
  ⟨hδA, hδB, analytic_exists_stateInclusive_ocKoopman isOpen_actRepPosOrthant hx₀
    (actRepVectorField_analyticOnNhd p hKA hKB) (actRepOutput_analyticOnNhd p hk3d)⟩

/-- Existence of an infinite-dimensional state-inclusive monomial OC-KO around any positive
concentration `x₀ ∈ actRepPosOrthant` for `(actRepEulerMap p dt, actRepOutput p)`. -/
theorem actRepEuler_exists_infStateInclusiveOCKoopmanRep (p : ActRepParams) (dt : ℝ)
    (hKA : 0 < p.KA) (hKB : 0 < p.KB) (hk3d : 0 < p.k3d)
    {x₀ : Fin 2 → ℝ} (hx₀ : x₀ ∈ actRepPosOrthant) :
    ∃ r > 0, Metric.ball x₀ r ⊆ actRepPosOrthant ∧
      ∃ R : InfStateInclusiveOCKoopmanRep (Metric.ball x₀ r)
        (actRepEulerMap p dt) (actRepOutput p) (MultiIndex 2),
        R.φ = fun x α ↦ MultiIndex.monomial (x - x₀) α :=
  analytic_exists_stateInclusive_ocKoopman isOpen_actRepPosOrthant hx₀
    (actRepEulerMap_analyticOnNhd p dt hKA hKB) (actRepOutput_analyticOnNhd p hk3d)

/-- Benchmark specialization of the activator-repressor clock (`T_s = 0.5`) at `![1/2, 1/2]`. -/
theorem actRepBenchmark_exists_infStateInclusiveOCKoopmanRep :
    let x₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ∃ r > 0, Metric.ball x₀ r ⊆ actRepPosOrthant ∧
      ∃ R : InfStateInclusiveOCKoopmanRep (Metric.ball x₀ r)
        (actRepEulerMap actRepBenchmarkParams (1 / 2)) (actRepOutput actRepBenchmarkParams)
        (MultiIndex 2),
        R.φ = fun x α ↦ MultiIndex.monomial (x - x₀) α := by
  intro x₀
  have hx₀ : x₀ ∈ actRepPosOrthant := by rw [mem_actRepPosOrthant_iff]; norm_num [x₀]
  exact actRepEuler_exists_infStateInclusiveOCKoopmanRep actRepBenchmarkParams (1 / 2)
    (by norm_num [actRepBenchmarkParams]) (by norm_num [actRepBenchmarkParams])
    (by norm_num [actRepBenchmarkParams]) hx₀

/-- Delay window `[f^[nd - 1] z, ..., z]` of length `nd` starting from seed `z`. -/
def delayStateWindow {X : Type*} (f : X → X) (nd : ℕ) (z : X) : Fin nd → X :=
  fun j ↦ f^[nd - 1 - j.1] z

/-- Definitional unfolding of `delayStateWindow`. -/
theorem delayStateWindow_def {X : Type*} (f : X → X) (nd : ℕ) (z : X) :
    delayStateWindow f nd z = fun j ↦ f^[nd - 1 - j.1] z := rfl

/-- Entrywise evaluation of `delayStateWindow`. -/
@[simp, grind =]
theorem delayStateWindow_apply {X : Type*} (f : X → X) (nd : ℕ) (z : X) (j : Fin nd) :
    delayStateWindow f nd z j = f^[nd - 1 - j.1] z := rfl

/-- Flatten a delay window `Fin nd → (Fin n → ℝ)` into `Fin (nd * n) → ℝ`. -/
def flattenDelayState {nd n : ℕ} (w : Fin nd → (Fin n → ℝ)) : Fin (nd * n) → ℝ :=
  fun idx ↦ w (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Definitional unfolding of `flattenDelayState`. -/
theorem flattenDelayState_def {nd n : ℕ} (w : Fin nd → (Fin n → ℝ)) :
    flattenDelayState w =
      fun idx ↦ w (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := rfl

/-- Entrywise evaluation of `flattenDelayState`. -/
@[simp, grind =]
theorem flattenDelayState_apply {nd n : ℕ} (w : Fin nd → (Fin n → ℝ)) (idx : Fin (nd * n)) :
    flattenDelayState w idx = w (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := rfl

/-- Unflatten a delay vector `u : Fin (nd * n) → ℝ` into `nd` state blocks. -/
def unflattenDelayState {nd n : ℕ} (u : Fin (nd * n) → ℝ) : Fin nd → (Fin n → ℝ) :=
  fun j i ↦ u (finProdFinEquiv (j, i))

/-- Definitional unfolding of `unflattenDelayState`. -/
theorem unflattenDelayState_def {nd n : ℕ} (u : Fin (nd * n) → ℝ) :
    unflattenDelayState u = fun j i ↦ u (finProdFinEquiv (j, i)) := rfl

/-- Entrywise evaluation of `unflattenDelayState`. -/
@[simp, grind =]
theorem unflattenDelayState_apply {nd n : ℕ} (u : Fin (nd * n) → ℝ) (j : Fin nd) (i : Fin n) :
    unflattenDelayState u j i = u (finProdFinEquiv (j, i)) := rfl

/-- Left inverse of `flattenDelayState`. -/
@[simp, grind =]
theorem unflatten_flattenDelayState {nd n : ℕ} (w : Fin nd → (Fin n → ℝ)) :
    unflattenDelayState (flattenDelayState w) = w := by ext j i; simp

/-- Right inverse of `flattenDelayState`. -/
@[simp, grind =]
theorem flatten_unflattenDelayState {nd n : ℕ} (u : Fin (nd * n) → ℝ) :
    flattenDelayState (unflattenDelayState u) = u := by
  ext idx
  rw [flattenDelayState_apply, unflattenDelayState_apply]
  exact congrArg u (finProdFinEquiv.apply_symm_apply idx)

/-- Causal-jump `nd`-step delay update advancing each delayed block by `f^[nd]`. -/
def causalJumpStateStep {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (nd : ℕ)
    (u : Fin (nd * n) → ℝ) : Fin (nd * n) → ℝ :=
  flattenDelayState fun j ↦ f^[nd] (unflattenDelayState u j)

/-- Definitional unfolding of `causalJumpStateStep`. -/
theorem causalJumpStateStep_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (nd : ℕ)
    (u : Fin (nd * n) → ℝ) :
    causalJumpStateStep f nd u = flattenDelayState fun j ↦ f^[nd] (unflattenDelayState u j) := rfl

/-- Block evaluation of `causalJumpStateStep`. -/
@[simp, grind =]
theorem unflatten_causalJumpStateStep {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (nd : ℕ)
    (u : Fin (nd * n) → ℝ) (j : Fin nd) :
    unflattenDelayState (causalJumpStateStep f nd u) j = f^[nd] (unflattenDelayState u j) := by
  rw [causalJumpStateStep_def, unflatten_flattenDelayState]

/-- Output map `y_{k n_d} = h(x_{k n_d})` reading the newest block (`j = 0`) of the delay state. -/
def causalJumpOutput {n p nd : ℕ} (h : (Fin n → ℝ) → (Fin p → ℝ)) (hnd : 0 < nd)
    (u : Fin (nd * n) → ℝ) : Fin p → ℝ :=
  h (unflattenDelayState u ⟨0, hnd⟩)

/-- Definitional unfolding of `causalJumpOutput`. -/
theorem causalJumpOutput_def {n p nd : ℕ} (h : (Fin n → ℝ) → (Fin p → ℝ)) (hnd : 0 < nd)
    (u : Fin (nd * n) → ℝ) :
    causalJumpOutput h hnd u = h (unflattenDelayState u ⟨0, hnd⟩) := rfl

/-- Trajectory recurrence for `causalJumpStateStep`: `k` causal-jump updates advance the delay
window seed by `k * nd` base steps. -/
theorem causalJumpStateStep_iterate_delayStateWindow {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (nd k : ℕ) (z : Fin n → ℝ) :
    (causalJumpStateStep f nd)^[k] (flattenDelayState (delayStateWindow f nd z)) =
      flattenDelayState (delayStateWindow f nd (f^[k * nd] z)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, causalJumpStateStep_def]
    congr 1
    ext j i
    simp only [unflatten_flattenDelayState, delayStateWindow_apply]
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
    have hidx : nd + (nd - 1 - j.1) + k * nd = nd - 1 - j.1 + (k + 1) * nd := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hidx]

/-- Exact trajectory alignment with `(x_{m n_d + k n_d}, ..., x_{m n_d + k n_d - n_d + 1})` and
sampled output `y_{(m + k) n_d}`. -/
theorem causalJumpStateStep_trajectory {n p : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h : (Fin n → ℝ) → (Fin p → ℝ)) (nd : ℕ) (hnd : 0 < nd) (m k : ℕ) (hm : 1 ≤ m)
    (x₀ : Fin n → ℝ) :
    let u₀ := flattenDelayState (delayStateWindow f nd (f^[m * nd - nd + 1] x₀))
    (∀ j : Fin nd,
      unflattenDelayState ((causalJumpStateStep f nd)^[k] u₀) j =
        stateTrajectory f x₀ ((m + k) * nd - j.1)) ∧
      causalJumpOutput h hnd ((causalJumpStateStep f nd)^[k] u₀) =
        outputTrajectory f h x₀ ((m + k) * nd) := by
  intro u₀
  have hiter := causalJumpStateStep_iterate_delayStateWindow f nd k (f^[m * nd - nd + 1] x₀)
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [hiter, unflatten_flattenDelayState, delayStateWindow_apply, stateTrajectory_def,
      ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    have hle : nd ≤ m * nd := by nlinarith
    have hj : j.1 < nd := j.2
    have hidx : nd - 1 - j.1 + k * nd + (m * nd - nd + 1) = (m + k) * nd - j.1 := by
      rw [Nat.add_mul]
      omega
    rw [hidx]
  · rw [causalJumpOutput_def, hiter, unflatten_flattenDelayState, delayStateWindow_apply,
      outputTrajectory_def, stateTrajectory_def, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
    have hle : nd ≤ m * nd := by nlinarith
    have hidx : nd - 1 - 0 + k * nd + (m * nd - nd + 1) = (m + k) * nd := by
      rw [Nat.add_mul]
      omega
    rw [hidx]

/-- Forward-invariant delay product domain `{u | ∀ j, unflattenDelayState u j ∈ M}`. -/
def delayLiftDomain {n : ℕ} (M : Set (Fin n → ℝ)) (nd : ℕ) : Set (Fin (nd * n) → ℝ) :=
  {u : Fin (nd * n) → ℝ | ∀ j : Fin nd, unflattenDelayState u j ∈ M}

/-- Definitional unfolding of `delayLiftDomain`. -/
theorem delayLiftDomain_def {n : ℕ} (M : Set (Fin n → ℝ)) (nd : ℕ) :
    delayLiftDomain M nd = {u : Fin (nd * n) → ℝ | ∀ j : Fin nd, unflattenDelayState u j ∈ M} :=
  rfl

/-- Membership characterization for `delayLiftDomain`. -/
@[simp, grind =]
theorem mem_delayLiftDomain_iff {n : ℕ} (M : Set (Fin n → ℝ)) (nd : ℕ)
    (u : Fin (nd * n) → ℝ) :
    u ∈ delayLiftDomain M nd ↔ ∀ j : Fin nd, unflattenDelayState u j ∈ M := Iff.rfl

/-- Forward invariance of `delayLiftDomain M nd` under `causalJumpStateStep f nd`. -/
theorem causalJumpStateStep_mapsTo {n : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hf : Set.MapsTo f M M) (nd : ℕ) :
    Set.MapsTo (causalJumpStateStep f nd) (delayLiftDomain M nd) (delayLiftDomain M nd) := by
  intro u hu j
  rw [unflatten_causalJumpStateStep]
  exact hf.iterate nd (hu j)

/-- Lifting an `OCKoopmanRep M f h nL` to a causal-jump `nd`-delay `OCKoopmanRep` with
Koopman matrix `R.K ^ nd` and output matrix `R.Wh`. -/
def OCKoopmanRep.liftCausalJump {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hf : Set.MapsTo f M M) (nd : ℕ) (hnd : 0 < nd) :
    OCKoopmanRep (delayLiftDomain M nd) (causalJumpStateStep f nd)
      (causalJumpOutput h hnd) nL where
  ψ u := R.ψ (unflattenDelayState u ⟨0, hnd⟩)
  K := R.K ^ nd
  Wh := R.Wh
  koopman_eq u hu := by
    rw [unflatten_causalJumpStateStep]
    exact R.toKoopmanRep.eval_stateTrajectory hf (hu ⟨0, hnd⟩) nd
  output_eq u hu := by
    rw [causalJumpOutput_def]
    exact R.output_eq _ (hu ⟨0, hnd⟩)

/-- Full-window stacked causal-jump delay OC-KO of dimension `nd * nL` lifting all `nd` blocks
of the delay window via the block-diagonal Koopman matrix `diag(R.K ^ nd, ..., R.K ^ nd)`. -/
def OCKoopmanRep.liftCausalJumpStacked {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hf : Set.MapsTo f M M) (nd : ℕ) (hnd : 0 < nd) :
    OCKoopmanRep (delayLiftDomain M nd) (causalJumpStateStep f nd)
      (causalJumpOutput h hnd) (nd * nL) where
  ψ u := flattenDelayState fun j ↦ R.ψ (unflattenDelayState u j)
  K := Matrix.of fun r s ↦
    if (finProdFinEquiv.symm r).1 = (finProdFinEquiv.symm s).1 then
      (R.K ^ nd) (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2
    else 0
  Wh := Matrix.of fun i s ↦
    if (finProdFinEquiv.symm s).1 = ⟨0, hnd⟩ then R.Wh i (finProdFinEquiv.symm s).2 else 0
  koopman_eq u hu := by
    ext r
    simp only [flattenDelayState_apply, unflatten_causalJumpStateStep, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [finProdFinEquiv.symm_apply_apply]
    have hzero : ∀ j : Fin nd, j ≠ (finProdFinEquiv.symm r).1 →
        (∑ i : Fin nL, (if (finProdFinEquiv.symm r).1 = j then
          (R.K ^ nd) (finProdFinEquiv.symm r).2 i else 0) * R.ψ (unflattenDelayState u j) i) =
          0 := fun j hj ↦ Finset.sum_eq_zero fun i _ ↦ by simp only [hj.symm, ↓reduceIte, zero_mul]
    rw [Finset.sum_eq_single (finProdFinEquiv.symm r).1 (fun j _ hj ↦ hzero j hj)
      (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte]
    have htraj := congrFun
      (R.toKoopmanRep.eval_stateTrajectory hf (hu (finProdFinEquiv.symm r).1) nd)
      (finProdFinEquiv.symm r).2
    simpa [stateTrajectory_def, Matrix.mulVec, dotProduct] using htraj
  output_eq u hu := by
    ext i
    simp only [causalJumpOutput_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
      flattenDelayState_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp only [finProdFinEquiv.symm_apply_apply]
    have hzero : ∀ j : Fin nd, j ≠ ⟨0, hnd⟩ → (∑ l : Fin nL,
        (if j = ⟨0, hnd⟩ then R.Wh i l else 0) * R.ψ (unflattenDelayState u j) l) = 0 :=
      fun j hj ↦ Finset.sum_eq_zero fun l _ ↦ by simp only [hj, ↓reduceIte, zero_mul]
    rw [Finset.sum_eq_single ⟨0, hnd⟩ (fun j _ hj ↦ hzero j hj)
      (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
    simp only [↓reduceIte]
    simpa [Matrix.mulVec, dotProduct] using congrFun (R.output_eq _ (hu ⟨0, hnd⟩)) i

/-- Concrete `nd = 6` causal-jump specialization for the activator-repressor delay horizon:
the lifted Koopman matrix is `R.K ^ 6` and trajectories evolve in `6`-step jumps. -/
theorem causalJump6_ockoopman_spec {n p nL : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h nL) (hf : Set.MapsTo f M M) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ M) (k : ℕ) :
    let h6 : 0 < (6 : ℕ) := by decide
    let R6 := R.liftCausalJump hf 6 h6
    let u₀ := flattenDelayState (delayStateWindow f 6 (f^[1] x₀))
    R6.K = R.K ^ 6 ∧ R6.Wh = R.Wh ∧ u₀ ∈ delayLiftDomain M 6 ∧
      outputTrajectory (causalJumpStateStep f 6) (causalJumpOutput h h6) u₀ k =
        outputTrajectory f h x₀ ((1 + k) * 6) := by
  intro h6 R6 u₀
  have hu₀ : u₀ ∈ delayLiftDomain M 6 := fun j ↦ by
    rw [unflatten_flattenDelayState, delayStateWindow_apply, ← Function.iterate_add_apply]
    exact hf.iterate _ hx₀
  have hu0_eq : u₀ = flattenDelayState (delayStateWindow f 6 (f^[1 * 6 - 6 + 1] x₀)) := rfl
  refine ⟨rfl, rfl, hu₀, ?_⟩
  simpa only [outputTrajectory_def, stateTrajectory_def, hu0_eq] using
    (causalJumpStateStep_trajectory f h 6 h6 1 k le_rfl x₀).2

end Example3ActRepAndDelay

/-! ### 4. Affine Coordinate-Scaling Sign Errata -/

section ScalingSignErrata

private theorem mulVec_fromCols_submatrix_append {a b c : ℕ}
    (A : Matrix (Fin a) (Fin b) ℝ) (B : Matrix (Fin a) (Fin c) ℝ)
    (u : Fin b → ℝ) (v : Fin c → ℝ) :
    (Matrix.fromCols A B).submatrix id finSumFinEquiv.symm *ᵥ Fin.append u v =
      A *ᵥ u + B *ᵥ v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.add_apply]
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp [Fin.append_left, Fin.append_right]

private theorem mulVec_fromBlocks_submatrix_append {a b c d : ℕ}
    (A : Matrix (Fin a) (Fin c) ℝ) (B : Matrix (Fin a) (Fin d) ℝ)
    (C : Matrix (Fin b) (Fin c) ℝ) (D : Matrix (Fin b) (Fin d) ℝ)
    (u : Fin c → ℝ) (v : Fin d → ℝ) :
    (Matrix.fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm *ᵥ
        Fin.append u v =
      Fin.append (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v) := by
  ext k
  obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective k <;>
    (simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, finSumFinEquiv.symm_apply_apply];
      rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type];
      simp [Fin.append_left, Fin.append_right]; rfl)

private theorem mulVec_fromRows_submatrix_one {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) :
    (Matrix.fromRows (Matrix.of fun i (_ : Fin 1) ↦ u i)
      (Matrix.of fun j (_ : Fin 1) ↦ v j)).submatrix finSumFinEquiv.symm id *ᵥ ![1] =
      Fin.append u v := by
  ext k
  obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective k <;>
    simp [Matrix.mulVec, dotProduct, Fin.append_left, Fin.append_right]

/-- Affine state standardization map `x ↦ P *ᵥ x + b`. -/
def prop3AffineMap {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) : Fin n → ℝ :=
  P *ᵥ x + b

/-- Definitional unfolding of `prop3AffineMap`. -/
theorem prop3AffineMap_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) :
    prop3AffineMap P b x = P *ᵥ x + b := rfl

/-- Inverse affine state standardization `z ↦ P⁻¹ *ᵥ (z - b)`. -/
noncomputable def prop3AffineInv {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (b z : Fin n → ℝ) : Fin n → ℝ :=
  P⁻¹ *ᵥ (z - b)

/-- Definitional unfolding of `prop3AffineInv`. -/
theorem prop3AffineInv_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b z : Fin n → ℝ) :
    prop3AffineInv P b z = P⁻¹ *ᵥ (z - b) := rfl

/-- Transformed domain `P(M) + b`. -/
def prop3ScaledSet {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (M : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  prop3AffineMap P b '' M

/-- Definitional unfolding of `prop3ScaledSet`. -/
theorem prop3ScaledSet_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (M : Set (Fin n → ℝ)) : prop3ScaledSet P b M = prop3AffineMap P b '' M := rfl

/-- Conjugated discrete-time dynamics `z ↦ P *ᵥ f (P⁻¹ *ᵥ (z - b)) + b`. -/
noncomputable def prop3ScaledDyn {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (z : Fin n → ℝ) : Fin n → ℝ :=
  prop3AffineMap P b (f (prop3AffineInv P b z))

/-- Definitional unfolding of `prop3ScaledDyn`. -/
theorem prop3ScaledDyn_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (z : Fin n → ℝ) :
    prop3ScaledDyn P b f z = prop3AffineMap P b (f (prop3AffineInv P b z)) := rfl

/-- Transformed output function `z ↦ Q *ᵥ h (P⁻¹ *ᵥ (z - b)) + c`. -/
noncomputable def prop3ScaledOutput {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (c : Fin p → ℝ) (h : (Fin n → ℝ) → (Fin p → ℝ))
    (z : Fin n → ℝ) : Fin p → ℝ :=
  Q *ᵥ h (prop3AffineInv P b z) + c

/-- Definitional unfolding of `prop3ScaledOutput`. -/
theorem prop3ScaledOutput_def {n p : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (c : Fin p → ℝ) (h : (Fin n → ℝ) → (Fin p → ℝ))
    (z : Fin n → ℝ) :
    prop3ScaledOutput P b Q c h z = Q *ᵥ h (prop3AffineInv P b z) + c := rfl

/-- Standardized augmented state-inclusive observable `[z, φ(P⁻¹ *ᵥ (z - b)), 1]`. -/
noncomputable def prop3ScaledObs {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (φ : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) : Fin (n + m + 1) → ℝ :=
  Fin.append (stateInclusiveObs (fun w ↦ φ (prop3AffineInv P b w)) z) ![1]

/-- Definitional unfolding of `prop3ScaledObs`. -/
theorem prop3ScaledObs_def {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (φ : (Fin n → ℝ) → (Fin m → ℝ)) (z : Fin n → ℝ) :
    prop3ScaledObs P b φ z =
      Fin.append (stateInclusiveObs (fun w ↦ φ (prop3AffineInv P b w)) z) ![1] := rfl

/-- Parametric affine-scaled Koopman matrix with `(2, 3)` block `sgn * (K₂₁ *ᵥ (P⁻¹ *ᵥ b))`
(`sgn = -1` repaired; `sgn = 1` printed). -/
noncomputable def prop3ScaledK {n m : ℕ} (sgn : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (K₁₁ : Matrix (Fin n) (Fin n) ℝ) (K₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (K₂₁ : Matrix (Fin m) (Fin n) ℝ) (K₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin n → ℝ) : Matrix (Fin (n + m + 1)) (Fin (n + m + 1)) ℝ :=
  let topLeft : Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
    (Matrix.fromBlocks (P * K₁₁ * P⁻¹) (P * K₁₂) (K₂₁ * P⁻¹) K₂₂).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
  let col3 : Matrix (Fin (n + m)) (Fin 1) ℝ :=
    (Matrix.fromRows (Matrix.of fun i (_ : Fin 1) ↦ ((1 - P * K₁₁ * P⁻¹) *ᵥ b) i)
      (Matrix.of fun j (_ : Fin 1) ↦ sgn * (K₂₁ *ᵥ (P⁻¹ *ᵥ b)) j)).submatrix
      finSumFinEquiv.symm id
  (Matrix.fromBlocks topLeft col3 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Parametric affine-scaled output matrix with third block `sgn • ((Q * Wh₁ * P⁻¹) *ᵥ b) + c`
(`sgn = -1` repaired; `sgn = 1` printed). -/
noncomputable def prop3ScaledWh {n m p : ℕ} (sgn : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (Wh₁ : Matrix (Fin p) (Fin n) ℝ)
    (Wh₂ : Matrix (Fin p) (Fin m) ℝ) (b : Fin n → ℝ) (c : Fin p → ℝ) :
    Matrix (Fin p) (Fin (n + m + 1)) ℝ :=
  let leftBlock : Matrix (Fin p) (Fin (n + m)) ℝ :=
    (Matrix.fromCols (Q * Wh₁ * P⁻¹) (Q * Wh₂)).submatrix id finSumFinEquiv.symm
  let rightBlock : Matrix (Fin p) (Fin 1) ℝ :=
    Matrix.of fun i (_ : Fin 1) ↦ (sgn • ((Q * Wh₁ * P⁻¹) *ᵥ b) + c) i
  (Matrix.fromCols leftBlock rightBlock).submatrix id finSumFinEquiv.symm

/-- `1` is an eigenvalue of `(prop3ScaledK ... )ᵀ` with eigenvector `Pi.single (Fin.last _) 1`. -/
theorem prop3ScaledK_transpose_sub_one_mulVec_last {n m : ℕ} (sgn : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (K₁₁ : Matrix (Fin n) (Fin n) ℝ)
    (K₁₂ : Matrix (Fin n) (Fin m) ℝ) (K₂₁ : Matrix (Fin m) (Fin n) ℝ)
    (K₂₂ : Matrix (Fin m) (Fin m) ℝ) (b : Fin n → ℝ) :
    ((prop3ScaledK sgn P K₁₁ K₁₂ K₂₁ K₂₂ b)ᵀ - 1) *ᵥ Pi.single (Fin.last (n + m)) 1 = 0 := by
  ext j
  have hlast : Fin.last (n + m) = finSumFinEquiv (Sum.inr 0) := by ext; simp [finSumFinEquiv]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply, Matrix.one_apply,
    Pi.zero_apply]
  rw [Finset.sum_eq_single (Fin.last (n + m)) (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
    (fun hmem ↦ (hmem (Finset.mem_univ _)).elim), Pi.single_eq_same, mul_one, hlast]
  obtain ⟨r | r, rfl⟩ := finSumFinEquiv.surjective j
  · have hne : Fin.castAdd 1 r ≠ Fin.natAdd (n + m) 0 := fun heq ↦ by
      have hv := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    simp [prop3ScaledK, hne]
  · rw [Fin.eq_zero r]; simp [prop3ScaledK]

/-- Repaired affine-scaled OC-KO representation (`sgn = -1`) for any block-partitioned
state-inclusive OC-KO representation and invertible `P`. -/
noncomputable def repairedScaledOCKoopmanRep {n m p : ℕ} {M : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (Fin p → ℝ)}
    (R : OCKoopmanRep M f h (n + m)) (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (hψ : R.ψ = stateInclusiveObs φ)
    (K₁₁ : Matrix (Fin n) (Fin n) ℝ) (K₁₂ : Matrix (Fin n) (Fin m) ℝ)
    (K₂₁ : Matrix (Fin m) (Fin n) ℝ) (K₂₂ : Matrix (Fin m) (Fin m) ℝ)
    (Wh₁ : Matrix (Fin p) (Fin n) ℝ) (Wh₂ : Matrix (Fin p) (Fin m) ℝ)
    (hK : R.K = (Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)
    (hWh : R.Wh = (Matrix.fromCols Wh₁ Wh₂).submatrix id finSumFinEquiv.symm)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P.det) (b : Fin n → ℝ)
    (Q : Matrix (Fin p) (Fin p) ℝ) (c : Fin p → ℝ) :
    OCKoopmanRep (prop3ScaledSet P b M) (prop3ScaledDyn P b f)
      (prop3ScaledOutput P b Q c h) (n + m + 1) where
  ψ := prop3ScaledObs P b φ
  K := prop3ScaledK (-1) P K₁₁ K₁₂ K₂₁ K₂₂ b
  Wh := prop3ScaledWh (-1) P Q Wh₁ Wh₂ b c
  koopman_eq z hz := by
    rcases hz with ⟨x, hxM, rfl⟩
    have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
    have hinv : prop3AffineInv P b (prop3AffineMap P b x) = x := by
      simp [prop3AffineInv, prop3AffineMap, Matrix.mulVec_mulVec, hPinvP]
    have hReq := R.koopman_eq x hxM
    rw [hψ, hK] at hReq; simp only [stateInclusiveObs_def] at hReq
    rw [mulVec_fromBlocks_submatrix_append] at hReq
    have h1 : f x = K₁₁ *ᵥ x + K₁₂ *ᵥ φ x := by
      ext i; simpa [Fin.append_left] using congrFun hReq (Fin.castAdd m i)
    have h2 : φ (f x) = K₂₁ *ᵥ x + K₂₂ *ᵥ φ x := by
      ext i; simpa [Fin.append_right] using congrFun hReq (Fin.natAdd n i)
    have hinv2 : prop3AffineInv P b (prop3ScaledDyn P b f (prop3AffineMap P b x)) = f x := by
      simp [prop3ScaledDyn, prop3AffineInv, prop3AffineMap, Matrix.mulVec_mulVec, hPinvP]
    simp only [prop3ScaledObs]
    rw [prop3ScaledK, mulVec_fromBlocks_submatrix_append]
    rw [Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]; congr 1
    rw [stateInclusiveObs_def, stateInclusiveObs_def, mulVec_fromBlocks_submatrix_append,
      mulVec_fromRows_submatrix_one, hinv2, hinv,
      show prop3ScaledDyn P b f (prop3AffineMap P b x) = P *ᵥ f x + b by
        rw [prop3ScaledDyn, hinv, prop3AffineMap]]
    have ha : (P * K₁₁ * P⁻¹) *ᵥ (P *ᵥ x + b) + (P * K₁₂) *ᵥ φ x +
        (1 - P * K₁₁ * P⁻¹) *ᵥ b = P *ᵥ (K₁₁ *ᵥ x + K₁₂ *ᵥ φ x) + b := by
      simp only [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, hPinvP, Matrix.mul_one]; abel
    have hb : (K₂₁ * P⁻¹) *ᵥ (P *ᵥ x + b) + K₂₂ *ᵥ φ x +
        (-1 : ℝ) • (K₂₁ *ᵥ (P⁻¹ *ᵥ b)) = K₂₁ *ᵥ x + K₂₂ *ᵥ φ x := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc, hPinvP,
        Matrix.mul_one, neg_smul, one_smul]; abel
    ext k; obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective k
    · simpa [Fin.append_left, Pi.add_apply, h1, prop3AffineMap] using (congrFun ha j).symm
    · simpa [Fin.append_right, Pi.add_apply, h2, prop3AffineMap, Pi.smul_apply] using
        (congrFun hb j).symm
  output_eq z hz := by
    rcases hz with ⟨x, hxM, rfl⟩
    have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
    have hinv : prop3AffineInv P b (prop3AffineMap P b x) = x := by
      simp [prop3AffineInv, prop3AffineMap, Matrix.mulVec_mulVec, hPinvP]
    have hRout := R.output_eq x hxM
    rw [hψ, hWh] at hRout; simp only [stateInclusiveObs_def] at hRout
    rw [mulVec_fromCols_submatrix_append] at hRout
    rw [prop3ScaledOutput, prop3ScaledObs, prop3ScaledWh, mulVec_fromCols_submatrix_append,
      stateInclusiveObs_def, mulVec_fromCols_submatrix_append, hinv, hRout]
    have hcol : (Matrix.of fun i (_ : Fin 1) ↦
        ((-1 : ℝ) • ((Q * Wh₁ * P⁻¹) *ᵥ b) + c) i) *ᵥ ![1] =
        -((Q * Wh₁ * P⁻¹) *ᵥ b) + c := by ext i; simp [Matrix.mulVec, dotProduct]
    rw [hcol]
    simp only [prop3AffineMap, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      hPinvP, Matrix.mul_one]
    abel

/-- Concrete witness refuting both printed positive-sign blocks in the affine-scaling theorem:
on a coupled 2D nonlinear OC-KO (`x₀' = 2 x₀`, `x₁' = x₁ + x₀²`, `h(x) = [2 x₀ + x₁ + x₀²]`)
with `K₂₁ ≠ 0`, `Wh₁ ≠ 0`, invertible `P, Q`, and nonzero shifts `b, c`, the repaired formulas
hold everywhere and admit eigenvalue `1`, whereas both printed `+`-sign formulas fail at
`z₀ = 0`. -/
theorem prop3_printed_sign_counterexample :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![2 * x 0, x 1 + x 0 ^ 2]
    let h : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x ↦ ![2 * x 0 + x 1 + x 0 ^ 2]
    let φ : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x ↦ ![x 0 + x 0 ^ 2]
    let K₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![-1, 1]]
    let K₁₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let K₂₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![-2, 0]]
    let K₂₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![4]]
    let Wh₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
    let Wh₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 3]]
    let b : Fin 2 → ℝ := ![1, 2]
    let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let c : Fin 1 → ℝ := ![3]
    let z₀ : Fin 2 → ℝ := 0
    ∃ R : OCKoopmanRep (Set.univ : Set (Fin 2 → ℝ)) f h (2 + 1), IsUnit P.det ∧
      ∃ Rrep : OCKoopmanRep (prop3ScaledSet P b Set.univ) (prop3ScaledDyn P b f)
        (prop3ScaledOutput P b Q c h) (2 + 1 + 1),
      IsUnit Q.det ∧ b ≠ 0 ∧ c ≠ 0 ∧ K₂₁ ≠ 0 ∧ Wh₁ ≠ 0 ∧ R.ψ = stateInclusiveObs φ ∧
        Rrep.K = prop3ScaledK (-1) P K₁₁ K₁₂ K₂₁ K₂₂ b ∧
        Rrep.Wh = prop3ScaledWh (-1) P Q Wh₁ Wh₂ b c ∧
        ((Rrep.Kᵀ - 1) *ᵥ Pi.single (Fin.last 3) 1 = 0) ∧
        z₀ ∈ prop3ScaledSet P b Set.univ ∧
        prop3ScaledObs P b φ (prop3ScaledDyn P b f z₀) ≠
          prop3ScaledK 1 P K₁₁ K₁₂ K₂₁ K₂₂ b *ᵥ prop3ScaledObs P b φ z₀ ∧
        prop3ScaledOutput P b Q c h z₀ ≠
          prop3ScaledWh 1 P Q Wh₁ Wh₂ b c *ᵥ prop3ScaledObs P b φ z₀ := by
  intro f h φ K₁₁ K₁₂ K₂₁ K₂₂ Wh₁ Wh₂ P b Q c z₀
  have hKeq : ∀ x : Fin 2 → ℝ, stateInclusiveObs φ (f x) =
      (Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm *ᵥ stateInclusiveObs φ x := by
    intro x
    have ev1 := stateInclusiveObs_fin3_eval φ (f x)
    simp only [stateInclusiveObs_def]; rw [mulVec_fromBlocks_submatrix_append]; ext k; fin_cases k
    · change stateInclusiveObs φ (f x) 0 = (K₁₁ *ᵥ x + K₁₂ *ᵥ φ x) 0
      simp [ev1.1, K₁₁, K₁₂, dotProduct, f]
    · change stateInclusiveObs φ (f x) 1 = (K₁₁ *ᵥ x + K₁₂ *ᵥ φ x) 1
      simp [ev1.2.1, K₁₁, K₁₂, dotProduct, f, φ]; ring
    · change stateInclusiveObs φ (f x) 2 = (K₂₁ *ᵥ x + K₂₂ *ᵥ φ x) 0
      simp [ev1.2.2, K₂₁, K₂₂, dotProduct, f, φ]; ring
  have hWheq : ∀ x : Fin 2 → ℝ,
      h x = (Matrix.fromCols Wh₁ Wh₂).submatrix id finSumFinEquiv.symm *ᵥ
        stateInclusiveObs φ x := by
    intro x
    simp only [stateInclusiveObs_def]; rw [mulVec_fromCols_submatrix_append]; ext i
    rw [Fin.eq_zero i]; simp [h, Wh₁, Wh₂, φ, dotProduct]; ring
  let R : OCKoopmanRep (Set.univ : Set (Fin 2 → ℝ)) f h (2 + 1) :=
    { ψ := stateInclusiveObs φ
      K := (Matrix.fromBlocks K₁₁ K₁₂ K₂₁ K₂₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
      Wh := (Matrix.fromCols Wh₁ Wh₂).submatrix id finSumFinEquiv.symm
      koopman_eq := fun x _ ↦ hKeq x, output_eq := fun x _ ↦ hWheq x }
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1 / 3]]
  have hPPinv : P * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Pinv, Matrix.mul_apply]
  have hP : IsUnit P.det := Matrix.isUnit_det_of_right_inverse hPPinv
  have hPinv_eq : P⁻¹ = Pinv := Matrix.inv_eq_right_inv hPPinv
  let Rrep := repairedScaledOCKoopmanRep R φ rfl K₁₁ K₁₂ K₂₁ K₂₂ Wh₁ Wh₂ rfl rfl P hP b Q c
  have hz_inv : prop3AffineInv P b z₀ = ![-1 / 2, -2 / 3] := by
    ext i; fin_cases i <;> simp [prop3AffineInv, hPinv_eq, z₀, Pinv, b] <;> norm_num
  have hdyn : prop3ScaledDyn P b f z₀ = ![-1, 3 / 4] := by
    ext i; fin_cases i <;> simp [prop3ScaledDyn, prop3AffineMap, hz_inv, P, b, f] <;> norm_num
  have hz0_mem : z₀ ∈ prop3ScaledSet P b Set.univ := by
    refine ⟨-(Pinv *ᵥ b), Set.mem_univ _, ?_⟩
    ext i; fin_cases i <;> simp [prop3AffineMap, P, Pinv, b, z₀, dotProduct]; norm_num
  have hK_fail : prop3ScaledObs P b φ (prop3ScaledDyn P b f z₀) ≠
      prop3ScaledK 1 P K₁₁ K₁₂ K₂₁ K₂₂ b *ᵥ prop3ScaledObs P b φ z₀ := by
    intro heq
    have hrow := congrFun heq (Fin.castAdd 1 (Fin.natAdd 2 (0 : Fin 1)))
    rw [prop3ScaledK, prop3ScaledObs, prop3ScaledObs, mulVec_fromBlocks_submatrix_append,
      stateInclusiveObs_def, stateInclusiveObs_def, mulVec_fromBlocks_submatrix_append,
      mulVec_fromRows_submatrix_one, Fin.append_left, Fin.append_left, Pi.add_apply,
      Fin.append_right, Fin.append_right, Fin.append_right, hdyn, hz_inv] at hrow
    simp only [prop3AffineInv, hPinv_eq, z₀, Pinv, b, K₂₁, K₂₂, φ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at hrow
    norm_num at hrow
  have hWh_fail : prop3ScaledOutput P b Q c h z₀ ≠
      prop3ScaledWh 1 P Q Wh₁ Wh₂ b c *ᵥ prop3ScaledObs P b φ z₀ := by
    intro heq
    have hrow := congrFun heq 0
    rw [prop3ScaledOutput, prop3ScaledWh, prop3ScaledObs, mulVec_fromCols_submatrix_append,
      stateInclusiveObs_def, mulVec_fromCols_submatrix_append, hz_inv] at hrow
    simp only [hPinv_eq, z₀, P, Pinv, b, Q, c, Wh₁, Wh₂, h, φ,
      Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hrow
    norm_num at hrow
  exact ⟨R, hP, Rrep, by simp [Q],
    fun h0 ↦ by have hx := congrFun h0 0; norm_num [b] at hx,
    fun h0 ↦ by have hx := congrFun h0 0; norm_num [c] at hx,
    fun h0 ↦ by have hx := congrFun (congrFun h0 0) 0; norm_num [K₂₁] at hx,
    fun h0 ↦ by have hx := congrFun (congrFun h0 0) 0; norm_num [Wh₁] at hx,
    rfl, rfl, rfl, prop3ScaledK_transpose_sub_one_mulVec_last (-1) P K₁₁ K₁₂ K₂₁ K₂₂ b,
    hz0_mem, hK_fail, hWh_fail⟩

end ScalingSignErrata

end Papers.arxiv_2106_15091

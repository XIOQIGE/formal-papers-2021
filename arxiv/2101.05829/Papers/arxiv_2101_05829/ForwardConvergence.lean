module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radoslaw Pytlak, Damian Suski, "Numerical
   procedure for optimal control of hybrid systems with sliding modes, Part I",
   arXiv:2101.05829, https://arxiv.org/abs/2101.05829. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherOrderExt
public import Papers.arxiv_2101_05829.DiscreteAdjoint
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radau IIA/IA Order Certificates, Printed `ā₂₂` Erratum, and Forward RK Convergence

Formalization of the first half of the Section 5 convergence analysis
(`sec_discrete_EqnsPI.tex`, lines 454–567) of Pytlak and Suski (`arXiv:2101.05829`), grounded in
the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **3-stage Radau IIA and Radau IA properties & printed `ā₂₂` erratum**:
   `radauIIA3_order_properties`, `radauIA3_order_properties`, `printedRadauIA3Tableau`, and
   `radauIA3_printed_entry22_sign_erratum` refuting the printed `(2,2)` entry
   `11/45 - 7√6/360` at line 552 (true entry is `(88 + 7√6)/360 = 11/45 + 7√6/360`).
2. **Smooth cutoff flow and derivative helpers**: `forwardCutoffField` and uniform-in-`K`
   derivative bounds via `TauCeti.contDiff_flowOfLipschitz`.
3. **Forward state and stage global error**: `forward_state_and_stage_global_error` (`O(h_m^p)`
   state, `O(h_m^{min p (q+1)})` stage, uniform across arbitrary grids `K, t, h`) and
   `forward_radauIIA3_global_error` (`O(h_m^5)` state, `O(h_m^4)` stage).
-/

public section

open scoped InnerProductSpace ContinuousLinearMap NNReal Topology

namespace Papers.arxiv_2101_05829

/-! ### 1. Radau IIA / Radau IA (`s = 3`) Order Properties & Printed `ā₂₂` Erratum -/

section RadauPropertiesAndErratum

/-- Summary of quadrature, stage, adjoint, and classical order properties of the 3-stage Radau
IIA tableau (`radauIIA3Tableau`). -/
theorem radauIIA3_order_properties :
    ButcherTableau.radauIIA3Tableau.HasQuadratureOrder 5 ∧
      ButcherTableau.radauIIA3Tableau.HasStageOrder 3 ∧
      ButcherTableau.radauIIA3Tableau.HasAdjointOrder 2 ∧
      ButcherTableau.radauIIA3Tableau.IsOrder 5 ∧
      ¬ ButcherTableau.radauIIA3Tableau.IsOrder 6 ∧
      ButcherTableau.radauIIA3Tableau.IsNodeConsistent ∧
      (∀ i : Fin 3, ButcherTableau.radauIIA3Tableau.nodes i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 3, ButcherTableau.radauIIA3Tableau.weights i ≠ 0) :=
  ⟨ButcherTableau.radauIIA3Tableau_hasQuadratureOrder_five,
   ButcherTableau.radauIIA3Tableau_hasStageOrder_three,
   ButcherTableau.radauIIA3Tableau_hasAdjointOrder_two,
   ButcherTableau.radauIIA3Tableau_isOrder_five,
   ButcherTableau.not_radauIIA3Tableau_isOrder_six,
   ButcherTableau.radauIIA3Tableau_isNodeConsistent,
   ButcherTableau.radauIIA3Tableau_nodes_mem_Icc,
   fun i ↦ (ButcherTableau.radauIIA3Tableau_weights_pos i).ne'⟩

/-- Summary of coefficients, adjoint-tableau identity, and order properties of the 3-stage
Radau IA tableau (`radauIA3Tableau`). -/
theorem radauIA3_order_properties :
    ButcherTableau.radauIA3Tableau = ButcherTableau.radauIIA3Tableau.adjointTableau ∧
      ButcherTableau.radauIA3Tableau.matrix = Matrix.of
        ![![(88 - 7 * Real.sqrt 6) / 360, (88 + 43 * Real.sqrt 6) / 360, 1 / 9],
          ![(88 - 43 * Real.sqrt 6) / 360, (88 + 7 * Real.sqrt 6) / 360, 1 / 9],
          ![(-1 + Real.sqrt 6) / 18, (-1 - Real.sqrt 6) / 18, 1 / 9]] ∧
      ButcherTableau.radauIA3Tableau.matrix 1 1 = 11 / 45 + 7 * Real.sqrt 6 / 360 ∧
      ButcherTableau.radauIA3Tableau.weights =
        ![(16 - Real.sqrt 6) / 36, (16 + Real.sqrt 6) / 36, 1 / 9] ∧
      ButcherTableau.radauIA3Tableau.nodes =
        ![(6 + Real.sqrt 6) / 10, (6 - Real.sqrt 6) / 10, 0] ∧
      ButcherTableau.radauIA3Tableau.HasQuadratureOrder 5 ∧
      ButcherTableau.radauIA3Tableau.HasStageOrder 2 ∧
      ButcherTableau.radauIA3Tableau.HasAdjointOrder 3 ∧
      ButcherTableau.radauIA3Tableau.IsOrder 5 ∧
      ¬ ButcherTableau.radauIA3Tableau.IsOrder 6 ∧
      ButcherTableau.radauIA3Tableau.IsNodeConsistent ∧
      (∀ i : Fin 3, ButcherTableau.radauIA3Tableau.nodes i ∈ Set.Icc (0 : ℝ) 1) := by
  refine ⟨ButcherTableau.radauIA3Tableau_def, ButcherTableau.radauIA3Tableau_matrix, ?_,
    ButcherTableau.radauIA3Tableau_weights, ButcherTableau.radauIA3Tableau_nodes,
    ButcherTableau.radauIA3Tableau_hasQuadratureOrder_five,
    ButcherTableau.radauIA3Tableau_hasStageOrder_two,
    ButcherTableau.radauIA3Tableau_hasAdjointOrder_three,
    ButcherTableau.radauIA3Tableau_isOrder_five,
    ButcherTableau.not_radauIA3Tableau_isOrder_six,
    ButcherTableau.radauIA3Tableau_isNodeConsistent,
    ButcherTableau.radauIA3Tableau_nodes_mem_Icc⟩
  rw [ButcherTableau.radauIA3Tableau_matrix]
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue]
  ring

/-- The 3-stage tableau printed at `sec_discrete_EqnsPI.tex:548-566`, whose `(2,2)` (1-based)
entry `11 / 45 - 7 * Real.sqrt 6 / 360` at line 552 has a minus sign instead of `+`. -/
noncomputable def printedRadauIA3Tableau : ButcherTableau 3 where
  matrix := Matrix.of
    ![![11 / 45 - 7 * Real.sqrt 6 / 360, 11 / 45 + 43 * Real.sqrt 6 / 360, 1 / 9],
      ![11 / 45 - 43 * Real.sqrt 6 / 360, 11 / 45 - 7 * Real.sqrt 6 / 360, 1 / 9],
      ![-1 / 18 + Real.sqrt 6 / 18, -1 / 18 - Real.sqrt 6 / 18, 1 / 9]]
  weights := ![4 / 9 - Real.sqrt 6 / 36, 4 / 9 + Real.sqrt 6 / 36, 1 / 9]
  nodes := ![3 / 5 + Real.sqrt 6 / 10, 3 / 5 - Real.sqrt 6 / 10, 0]

/-- Definitional unfolding of `printedRadauIA3Tableau`. -/
lemma printedRadauIA3Tableau_def :
    printedRadauIA3Tableau =
      ⟨Matrix.of
          ![![11 / 45 - 7 * Real.sqrt 6 / 360, 11 / 45 + 43 * Real.sqrt 6 / 360, 1 / 9],
            ![11 / 45 - 43 * Real.sqrt 6 / 360, 11 / 45 - 7 * Real.sqrt 6 / 360, 1 / 9],
            ![-1 / 18 + Real.sqrt 6 / 18, -1 / 18 - Real.sqrt 6 / 18, 1 / 9]],
        ![4 / 9 - Real.sqrt 6 / 36, 4 / 9 + Real.sqrt 6 / 36, 1 / 9],
        ![3 / 5 + Real.sqrt 6 / 10, 3 / 5 - Real.sqrt 6 / 10, 0]⟩ := by rfl

/-- Evaluation of row 1, col 0 of `printedRadauIA3Tableau.matrix`. -/
@[simp, grind =]
lemma printedRadauIA3Tableau_matrix_one_zero :
    printedRadauIA3Tableau.matrix 1 0 = 11 / 45 - 43 * Real.sqrt 6 / 360 := by rfl

/-- Evaluation of the printed `(1,1)` entry `11 / 45 - 7 * Real.sqrt 6 / 360`. -/
@[simp, grind =]
lemma printedRadauIA3Tableau_matrix_one_one :
    printedRadauIA3Tableau.matrix 1 1 = 11 / 45 - 7 * Real.sqrt 6 / 360 := by rfl

/-- Evaluation of entry `(1,2)` of `printedRadauIA3Tableau.matrix`. -/
@[simp, grind =]
lemma printedRadauIA3Tableau_matrix_one_two :
    printedRadauIA3Tableau.matrix 1 2 = 1 / 9 := by rfl

/-- Evaluation of node `1` of `printedRadauIA3Tableau`. -/
@[simp, grind =]
lemma printedRadauIA3Tableau_nodes_one :
    printedRadauIA3Tableau.nodes 1 = 3 / 5 - Real.sqrt 6 / 10 := by rfl

/-- Counterexample to the printed `(2,2)` entry of `ā` at `sec_discrete_EqnsPI.tex:552`: the
printed entry differs from `radauIA3Tableau.matrix 1 1` and destroys node consistency `c_2 = ∑_j
ā_{2j}` as well as stage orders `C(1)` and `C(2)`. -/
theorem radauIA3_printed_entry22_sign_erratum :
    printedRadauIA3Tableau.matrix 1 1 ≠ ButcherTableau.radauIA3Tableau.matrix 1 1 ∧
      ¬ printedRadauIA3Tableau.IsNodeConsistent ∧
      ¬ printedRadauIA3Tableau.HasStageOrder 1 ∧
      ¬ printedRadauIA3Tableau.HasStageOrder 2 := by
  have hsqrt : (0 : ℝ) < Real.sqrt 6 := by positivity
  have htrue : ButcherTableau.radauIA3Tableau.matrix 1 1 = 11 / 45 + 7 * Real.sqrt 6 / 360 :=
    radauIA3_order_properties.2.2.1
  have hneq : printedRadauIA3Tableau.matrix 1 1 ≠ ButcherTableau.radauIA3Tableau.matrix 1 1 := by
    rw [printedRadauIA3Tableau_matrix_one_one, htrue]
    intro h
    linarith
  have hnc : ¬ printedRadauIA3Tableau.IsNodeConsistent := by
    intro h
    have h1 := ButcherTableau.isNodeConsistent_iff.mp h 1
    rw [Fin.sum_univ_three, printedRadauIA3Tableau_nodes_one,
      printedRadauIA3Tableau_matrix_one_zero, printedRadauIA3Tableau_matrix_one_one,
      printedRadauIA3Tableau_matrix_one_two] at h1
    linarith
  have hC1 : ¬ printedRadauIA3Tableau.HasStageOrder 1 := fun h ↦
    hnc (h.isNodeConsistent le_rfl)
  have hC2 : ¬ printedRadauIA3Tableau.HasStageOrder 2 := fun h ↦
    hC1 (h.mono (by omega))
  exact ⟨hneq, hnc, hC1, hC2⟩

end RadauPropertiesAndErratum

/-! ### 2. Smooth Cutoff Flows and Uniform Derivative Helpers -/

section CutoffFlowHelpers

/-- Uniform upper bound on `‖iteratedFDeriv ℝ m H p‖` over a compact set `S`. -/
theorem exists_bound_iteratedFDeriv_on_compact
    {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {m : ℕ} {H : P → W} (hH : ContDiff ℝ m H) {S : Set P} (hS : IsCompact S) :
    ∃ M ≥ 0, ∀ p ∈ S, ‖iteratedFDeriv ℝ m H p‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ :=
    hS.exists_bound_of_continuousOn (hH.continuous_iteratedFDeriv le_rfl).norm.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun p hp ↦ ?_⟩
  have h1 : ‖iteratedFDeriv ℝ m H p‖ ≤ M₀ := by
    simpa only [Real.norm_eq_abs, abs_norm] using hM₀ p hp
  exact h1.trans (le_max_left _ _)

/-- Uniform `m`-th derivative bound for a trajectory matching `τ ↦ H (τ - t_ref, z₀)` on
`[t₀, t₁]`. -/
theorem norm_iteratedDerivWithin_eq_comp_flow_le
    {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {m : ℕ} {H : ℝ × Z → W} (hH : ContDiff ℝ m H)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (t_ref : ℝ) (z₀ : Z)
    {y : ℝ → W} (hy : ∀ τ ∈ Set.Icc t₀ t₁, y τ = H (τ - t_ref, z₀))
    {M : ℝ} (hM : ∀ τ ∈ Set.Icc t₀ t₁, ‖iteratedFDeriv ℝ m H (τ - t_ref, z₀)‖ ≤ M) :
    ContDiffOn ℝ m y (Set.Icc t₀ t₁) ∧
      ∀ τ ∈ Set.Icc t₀ t₁, ‖iteratedDerivWithin m y (Set.Icc t₀ t₁) τ‖ ≤ M := by
  let g : ℝ → W := fun τ ↦ H (τ - t_ref, z₀)
  have hg_cd : ContDiff ℝ m g :=
    hH.comp ((contDiff_id.sub contDiff_const).prodMk contDiff_const)
  have hy_cd : ContDiffOn ℝ m y (Set.Icc t₀ t₁) :=
    hg_cd.contDiffOn.congr fun τ hτ ↦ hy τ hτ
  refine ⟨hy_cd, fun τ hτ ↦ ?_⟩
  have heq : Set.EqOn y g (Set.Icc t₀ t₁) := fun u hu ↦ hy u hu
  have hdw : iteratedDerivWithin m y (Set.Icc t₀ t₁) τ = iteratedDeriv m g τ := by
    rw [iteratedDerivWithin_congr heq hτ,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht) hg_cd.contDiffAt hτ]
  rw [hdw]
  let L : ℝ →L[ℝ] ℝ × Z := ContinuousLinearMap.inl ℝ ℝ Z
  have hg_eq : g = (fun p : ℝ × Z ↦ H (p + (-t_ref, z₀))) ∘ L := by
    ext u
    simp [g, L, sub_eq_add_neg]
  have hshift : ContDiff ℝ m (fun p : ℝ × Z ↦ H (p + (-t_ref, z₀))) :=
    hH.comp (contDiff_id.add contDiff_const)
  rw [iteratedDeriv_eq_iteratedFDeriv, hg_eq,
    ContinuousLinearMap.iteratedFDeriv_comp_right L hshift τ le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_right]
  have hpt : L τ + (-t_ref, z₀) = (τ - t_ref, z₀) := by
    ext <;> simp [L, sub_eq_add_neg]
  rw [hpt]
  refine ((iteratedFDeriv ℝ m H (τ - t_ref, z₀)).le_opNorm _).trans ?_
  have h1 : ‖L 1‖ = 1 := by
    change ‖((1 : ℝ), (0 : Z))‖ = 1
    simp [Prod.norm_def]
  rw [h1, Finset.prod_const_one, mul_one]
  exact hM τ hτ

/-- Smoothness of the state Fréchet derivative `(x, w) ↦ fderiv ℝ (fun z ↦ f z w) x`. -/
theorem contDiff_fderiv_x {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ℕ} {f : E → U → E}
    (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) :
    ContDiff ℝ n (fun p : E × U ↦ fderiv ℝ (fun x ↦ f x p.2) p.1) := by
  let g : (E × U) → E → E := fun p x ↦ f x p.2
  have hg : ContDiff ℝ (n + 1) (Function.uncurry g) := by
    have heq : Function.uncurry g =
        (Function.uncurry f) ∘ (fun q : (E × U) × E ↦ (q.2, q.1.2)) := rfl
    rw [heq]
    let L : ((E × U) × E) →L[ℝ] (E × U) :=
      ContinuousLinearMap.prod (ContinuousLinearMap.snd ℝ (E × U) E)
        ((ContinuousLinearMap.snd ℝ E U).comp (ContinuousLinearMap.fst ℝ (E × U) E))
    exact hf.comp L.contDiff
  exact ContDiff.fderiv hg contDiff_fst le_rfl

/-- Smoothness of the control Fréchet derivative `(x, w) ↦ fderiv ℝ (fun w' ↦ f x w') w`. -/
theorem contDiff_fderiv_u {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ℕ} {f : E → U → E}
    (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) :
    ContDiff ℝ n (fun p : E × U ↦ fderiv ℝ (fun w ↦ f p.1 w) p.2) := by
  let g : (E × U) → U → E := fun p w ↦ f p.1 w
  have hg : ContDiff ℝ (n + 1) (Function.uncurry g) := by
    have heq : Function.uncurry g =
        (Function.uncurry f) ∘ (fun q : (E × U) × U ↦ (q.1.1, q.2)) := rfl
    rw [heq]
    let L : ((E × U) × U) →L[ℝ] (E × U) :=
      ContinuousLinearMap.prod
        ((ContinuousLinearMap.fst ℝ E U).comp (ContinuousLinearMap.fst ℝ (E × U) U))
        (ContinuousLinearMap.snd ℝ (E × U) U)
    exact hf.comp L.contDiff
  exact ContDiff.fderiv hg contDiff_snd le_rfl

/-- Smoothness of the Hilbert-space adjoint map `A ↦ A.adjoint` over `ℝ`. -/
theorem contDiff_adjoint_clm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] :
    ContDiff ℝ ⊤ (fun A : E →L[ℝ] F ↦ A.adjoint) := by
  let L : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    { toFun := fun A ↦ A.adjoint
      map_add' := fun A B ↦ map_add _ A B
      map_smul' := fun c A ↦ by simp [map_smul]
      cont := ContinuousLinearMap.adjoint.continuous }
  exact L.contDiff

/-- Smooth radial bump function equal to `1` on `closedBall c (max R 0 + 1)` and `0` outside
`ball c (max R 0 + 2)`. -/
noncomputable def radiusBump {W : Type*} (c : W) (R : ℝ) : ContDiffBump c :=
  ⟨max R 0 + 1, max R 0 + 2, add_pos_of_nonneg_of_pos (le_max_right R 0) zero_lt_one,
    add_lt_add_of_le_of_lt le_rfl one_lt_two⟩

/-- Definitional unfolding of `radiusBump`. -/
lemma radiusBump_def {W : Type*} (c : W) (R : ℝ) :
    radiusBump c R = ⟨max R 0 + 1, max R 0 + 2,
      add_pos_of_nonneg_of_pos (le_max_right R 0) zero_lt_one,
      add_lt_add_of_le_of_lt le_rfl one_lt_two⟩ := by rfl

/-- Inner radius of `radiusBump c R`. -/
@[simp, grind =]
lemma radiusBump_rIn {W : Type*} (c : W) (R : ℝ) : (radiusBump c R).rIn = max R 0 + 1 := by rfl

/-- Outer radius of `radiusBump c R`. -/
@[simp, grind =]
lemma radiusBump_rOut {W : Type*} (c : W) (R : ℝ) : (radiusBump c R).rOut = max R 0 + 2 := by rfl

/-- `radiusBump c R` equals `1` on `closedBall c (max R 0 + 1)`. -/
lemma radiusBump_eq_one {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {c : W} {R : ℝ} {x : W}
    (hx : x ∈ Metric.closedBall c (max R 0 + 1)) :
    radiusBump c R x = 1 :=
  (radiusBump c R).one_of_mem_closedBall hx

/-- `radiusBump c R` vanishes outside `ball c (max R 0 + 2)`. -/
lemma radiusBump_eq_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {c : W} {R : ℝ} {x : W}
    (hx : max R 0 + 2 ≤ dist x c) :
    radiusBump c R x = 0 :=
  (radiusBump c R).zero_of_le_dist hx

/-- Smoothness of `radiusBump c R`. -/
lemma radiusBump_contDiff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (c : W) (R : ℝ) {n : ℕ} :
    ContDiff ℝ (n : ℕ∞) (radiusBump c R) :=
  (radiusBump c R).contDiff

/-- Smooth compactly supported cutoff extension of the autonomous suspended vector field
`(x, w) ↦ (f x w, 0)` on `E × U`, equal to `(f x w, 0)` on
`closedBall x₀ (max R_x 0 + 1) × closedBall u₀ (max R_u 0 + 1)`. -/
noncomputable def forwardCutoffField {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (x₀ : E) (u₀ : U) (R_x R_u : ℝ) (f : E → U → E) (z : E × U) : E × U :=
  ((radiusBump x₀ R_x z.1 * radiusBump u₀ R_u z.2) • f z.1 z.2, 0)

/-- Definitional unfolding of `forwardCutoffField`. -/
theorem forwardCutoffField_def {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (x₀ : E) (u₀ : U) (R_x R_u : ℝ) (f : E → U → E) :
    forwardCutoffField x₀ u₀ R_x R_u f = fun z : E × U ↦
      ((radiusBump x₀ R_x z.1 * radiusBump u₀ R_u z.2) • f z.1 z.2, 0) := by rfl

/-- Evaluation formula for `forwardCutoffField`. -/
@[simp, grind =]
theorem forwardCutoffField_apply {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (x₀ : E) (u₀ : U) (R_x R_u : ℝ) (f : E → U → E) (z : E × U) :
    forwardCutoffField x₀ u₀ R_x R_u f z =
      ((radiusBump x₀ R_x z.1 * radiusBump u₀ R_u z.2) • f z.1 z.2, 0) := by rfl

/-- On `closedBall x₀ (max R_x 0 + 1) × closedBall u₀ (max R_u 0 + 1)`, `forwardCutoffField`
coincides with `(f x w, 0)`. -/
theorem forwardCutoffField_eq {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (x₀ : E) (u₀ : U) (R_x R_u : ℝ) (f : E → U → E) {x : E} {w : U}
    (hx : x ∈ Metric.closedBall x₀ (max R_x 0 + 1))
    (hw : w ∈ Metric.closedBall u₀ (max R_u 0 + 1)) :
    forwardCutoffField x₀ u₀ R_x R_u f (x, w) = (f x w, 0) := by
  rw [forwardCutoffField_apply, radiusBump_eq_one hx, radiusBump_eq_one hw, one_mul, one_smul]

/-- Smoothness of `forwardCutoffField` whenever `Function.uncurry f` is `ContDiff ℝ n`. -/
theorem forwardCutoffField_contDiff {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (x₀ : E) (u₀ : U) (R_x R_u : ℝ) {f : E → U → E} {n : ℕ}
    (hf : ContDiff ℝ n (Function.uncurry f)) :
    ContDiff ℝ n (forwardCutoffField x₀ u₀ R_x R_u f) := by
  have hχx : ContDiff ℝ (n : ℕ∞) (fun z : E × U ↦ radiusBump x₀ R_x z.1) :=
    (radiusBump_contDiff x₀ R_x).comp contDiff_fst
  have hχu : ContDiff ℝ (n : ℕ∞) (fun z : E × U ↦ radiusBump u₀ R_u z.2) :=
    (radiusBump_contDiff u₀ R_u).comp contDiff_snd
  have hf' : ContDiff ℝ (n : ℕ∞) (fun z : E × U ↦ f z.1 z.2) := hf
  exact ((hχx.mul hχu).smul hf').prodMk contDiff_const

/-- `forwardCutoffField` has compact support. -/
theorem forwardCutoffField_hasCompactSupport {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (x₀ : E) (u₀ : U) (R_x R_u : ℝ) (f : E → U → E) :
    HasCompactSupport (forwardCutoffField x₀ u₀ R_x R_u f) := by
  refine HasCompactSupport.intro
    ((isCompact_closedBall x₀ (max R_x 0 + 2)).prod (isCompact_closedBall u₀ (max R_u 0 + 2)))
    fun z hz ↦ ?_
  simp only [Set.mem_prod, Metric.mem_closedBall, not_and_or, not_le] at hz
  have hmul : radiusBump x₀ R_x z.1 * radiusBump u₀ R_u z.2 = 0 := by
    rcases hz with hzx | hzu
    · rw [radiusBump_eq_zero hzx.le, zero_mul]
    · rw [radiusBump_eq_zero hzu.le, mul_zero]
  rw [forwardCutoffField_apply, hmul, zero_smul]
  rfl

/-- Exact trajectory agreement between `TauCeti.flowOfLipschitz` for `forwardCutoffField` and any
solution of `x' = f(x, w)` staying in `closedBall x₀ (max R_x 0 + 1)` with
`w ∈ closedBall u₀ (max R_u 0 + 1)`. -/
theorem flowOfLipschitz_forwardCutoffField_eq_exact {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {x₀ : E} {u₀ : U} {R_x R_u : ℝ} {f : E → U → E} {K : NNReal}
    (hv : LipschitzWith K (forwardCutoffField x₀ u₀ R_x R_u f))
    {a b t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b)
    {xExact : ℝ → E} {w : U}
    (hx_mem : ∀ τ ∈ Set.Icc a b, xExact τ ∈ Metric.closedBall x₀ (max R_x 0 + 1))
    (hw : w ∈ Metric.closedBall u₀ (max R_u 0 + 1))
    (hx_ode : ∀ τ ∈ Set.Icc a b, HasDerivWithinAt xExact (f (xExact τ) w) (Set.Icc a b) τ) :
    TauCeti.flowOfLipschitz (forwardCutoffField x₀ u₀ R_x R_u f) hv (t₂ - t₁) (xExact t₁, w) =
      (xExact t₂, w) := by
  let v := forwardCutoffField x₀ u₀ R_x R_u f
  let γ : ℝ → E × U := fun s ↦ (xExact (t₁ + s), w)
  have hmaps : Set.MapsTo (fun s : ℝ ↦ t₁ + s) (Set.uIcc 0 (t₂ - t₁)) (Set.Icc a b) := by
    intro s hs
    rcases le_total 0 (t₂ - t₁) with h0 | h0
    · rw [Set.uIcc_of_le h0] at hs
      exact ⟨by linarith [ht₁.1, hs.1], by linarith [ht₂.2, hs.2]⟩
    · rw [Set.uIcc_of_ge h0] at hs
      exact ⟨by linarith [ht₂.1, hs.1], by linarith [ht₁.2, hs.2]⟩
  have hγ : IsIntegralCurveOn γ (fun _ z ↦ v z) (Set.uIcc 0 (t₂ - t₁)) := by
    intro s hs
    have hts : t₁ + s ∈ Set.Icc a b := hmaps hs
    have hv_eq : v (γ s) = (f (xExact (t₁ + s)) w, 0) :=
      forwardCutoffField_eq x₀ u₀ R_x R_u f (hx_mem _ hts) hw
    dsimp only
    rw [hv_eq]
    have hadd : HasDerivWithinAt (fun u : ℝ ↦ t₁ + u) 1 (Set.uIcc 0 (t₂ - t₁)) s :=
      ((hasDerivAt_id s).const_add t₁).hasDerivWithinAt
    have hx' : HasDerivWithinAt (fun u : ℝ ↦ xExact (t₁ + u))
        (f (xExact (t₁ + s)) w) (Set.uIcc 0 (t₂ - t₁)) s := by
      have hs' := (hx_ode _ hts).scomp s hadd hmaps
      rwa [one_smul] at hs'
    exact hx'.prodMk (hasDerivWithinAt_const s (Set.uIcc 0 (t₂ - t₁)) w)
  have hflow := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hv hγ Set.Subset.rfl
  simpa [γ, add_sub_cancel] using hflow.symm

end CutoffFlowHelpers

/-! ### 3. Forward Runge–Kutta State and Stage Global Error Bounds -/

section ForwardGlobalError

private lemma stageSolution_mem_closedBall_add_one {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ButcherTableau s) {f : E → E} {x₀ y₀ : E} {R L M h : ℝ}
    (hy₀ : y₀ ∈ Metric.closedBall x₀ R)
    (hf_lip : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hL : 0 ≤ L) (hM : ‖f y₀‖ ≤ M) (hM0 : 0 ≤ M)
    (hh_lip : |h| * T.rowSumNorm * L ≤ 1 / 2)
    (hh_M : 2 * |h| * T.rowSumNorm * M ≤ 1)
    {Y : Fin s → E} (hY : T.IsStageSolution f h y₀ Y) (j : Fin s) :
    Y j ∈ Metric.closedBall x₀ (R + 1) := by
  have hcomp : ∀ i : Fin s,
      ‖Y i - y₀‖ ≤ (1 / 2) * ‖fun k ↦ Y k - y₀‖ + |h| * T.rowSumNorm * M := fun i ↦ by
    have hYi : Y i - y₀ = h • ∑ k : Fin s, T.matrix i k •
        ((f (Y k) - f y₀) + f y₀) := by
      rw [(ButcherTableau.isStageSolution_iff_forall.mp hY i).symm, add_sub_cancel_left]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [hYi, norm_smul, Real.norm_eq_abs]
    have hsum : ‖∑ k : Fin s, T.matrix i k • ((f (Y k) - f y₀) + f y₀)‖ ≤
        T.rowSumNorm * (L * ‖fun k ↦ Y k - y₀‖ + M) := (norm_sum_le _ _).trans (by
      simp_rw [norm_smul, Real.norm_eq_abs]
      refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add ((hf_lip (Y k) y₀).trans
          (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun m ↦ Y m - y₀) k) hL))
          hM)) (abs_nonneg _)).trans (by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm i) (by positivity)))
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg h)).trans (by
      have := mul_le_mul_of_nonneg_right hh_lip (norm_nonneg (fun k ↦ Y k - y₀))
      linarith)
  have hpi : ‖fun k ↦ Y k - y₀‖ ≤ (1 / 2) * ‖fun k ↦ Y k - y₀‖ + |h| * T.rowSumNorm * M :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
      (mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hM0))).mpr hcomp
  have hYj_dist : ‖Y j - y₀‖ ≤ 2 * |h| * T.rowSumNorm * M := by
    have hsup : ‖fun k ↦ Y k - y₀‖ ≤ 2 * |h| * T.rowSumNorm * M := by linarith
    exact (norm_le_pi_norm (fun k ↦ Y k - y₀) j).trans hsup
  rw [Metric.mem_closedBall, dist_eq_norm] at hy₀ ⊢
  calc ‖Y j - x₀‖ = ‖(Y j - y₀) + (y₀ - x₀)‖ := by abel_nf
    _ ≤ ‖Y j - y₀‖ + ‖y₀ - x₀‖ := norm_add_le _ _
    _ ≤ 1 + R := add_le_add (hYj_dist.trans hh_M) hy₀
    _ = R + 1 := add_comm 1 R

private lemma step_pos_contraction {A L h₀ h : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hh₀ : h₀ = if A * L = 0 then 1 else min 1 ((1 / 2) / (A * L)))
    (hh_pos : 0 < h) (hh_le : h ≤ h₀) :
    |h| ≤ 1 ∧ |h| * A * L ≤ 1 / 2 := by
  have hh_abs : |h| ≤ h₀ := by rwa [abs_of_pos hh_pos]
  rw [hh₀] at hh_abs
  split_ifs at hh_abs with h0
  · refine ⟨hh_abs, ?_⟩
    rw [mul_assoc, h0, mul_zero]
    norm_num
  · have hpos : 0 < A * L := lt_of_le_of_ne (mul_nonneg hA hL) (Ne.symm h0)
    refine ⟨hh_abs.trans (min_le_left _ _), ?_⟩
    rw [mul_assoc]
    exact (le_div_iff₀ hpos).mp (hh_abs.trans (min_le_right _ _))

private lemma grid_mono_and_sub {K : ℕ} {t h : ℕ → ℝ} {t₀ t_f : ℝ}
    (ht0 : t 0 = t₀) (htK : t K = t_f)
    (hh_pos : ∀ k < K, 0 < h k) (ht_step : ∀ k < K, t (k + 1) = t k + h k) :
    (∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ K → t a ≤ t b) ∧
      (∀ k < K, Set.Icc (t k) (t (k + 1)) ⊆ Set.Icc t₀ t_f) := by
  have ht_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ K → t a ≤ t b := by
    intro a b hab hb
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact le_rfl
    | succ r ihr =>
      rcases hab.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have htr := ihr (by omega) (by omega)
        rw [ht_step r (by omega)]
        linarith [hh_pos r (by omega)]
  refine ⟨ht_mono, fun k hk τ hτ ↦ ?_⟩
  exact ⟨(ht0 ▸ ht_mono (Nat.zero_le k) hk.le).trans hτ.1,
    hτ.2.trans (htK ▸ ht_mono (Nat.succ_le_of_lt hk) le_rfl)⟩

private lemma step_le_div_bound {A M h₀ h : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hh₀ : h₀ = if A * M = 0 then 1 else 1 / (A * M))
    (hh_pos : 0 < h) (hh_le : h ≤ h₀) :
    |h| * A * M ≤ 1 := by
  have hh_abs : |h| ≤ h₀ := by rwa [abs_of_pos hh_pos]
  rw [hh₀] at hh_abs
  split_ifs at hh_abs with h0
  · rw [mul_assoc, h0, mul_zero]
    exact zero_le_one
  · have hpos : 0 < A * M := lt_of_le_of_ne (mul_nonneg hA hM) (Ne.symm h0)
    rw [mul_assoc]
    exact (le_div_iff₀ hpos).mp hh_abs

private lemma forward_local_step_error {s p : ℕ} {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (T : ButcherTableau s) {f : E → U → E} {x₀ : E} {u₀ : U}
    {R_x R_u h₀ C_step : ℝ} {K_cut : NNReal}
    (hv_lip : LipschitzWith K_cut (forwardCutoffField x₀ u₀ R_x R_u f))
    (hC_step_nn : 0 ≤ C_step)
    (hC_step : ∀ y ∈ Metric.closedBall (x₀, u₀) (max (max R_x 0) (max R_u 0)),
      ∀ h : ℝ, |h| ≤ h₀ →
      |h| * T.rowSumNorm * (K_cut : ℝ) ≤ 1 / 2 → ∀ Y : Fin s → E × U,
      T.IsStageSolution (forwardCutoffField x₀ u₀ R_x R_u f) h y Y →
      ‖T.stageOut (forwardCutoffField x₀ u₀ R_x R_u f) h y Y -
        TauCeti.flowOfLipschitz (forwardCutoffField x₀ u₀ R_x R_u f) hv_lip h y‖ ≤
        C_step * |h| ^ (p + 1))
    {tk tk1 hk hm : ℝ} {uk : U} {xExact : ℝ → E} {Y_nom_k : Fin s → E}
    (hhk_pos : 0 < hk) (hhk_hm : hk ≤ hm) (hhk_h₀ : hk ≤ h₀)
    (hhk_cut : |hk| * T.rowSumNorm * (K_cut : ℝ) ≤ 1 / 2)
    (htk_step : tk1 = tk + hk)
    (hx_tk : xExact tk ∈ Metric.closedBall x₀ R_x)
    (huk : uk ∈ Metric.closedBall u₀ R_u)
    (hx_sub : ∀ τ ∈ Set.Icc tk tk1, xExact τ ∈ Metric.closedBall x₀ R_x)
    (hx_ode : ∀ τ ∈ Set.Icc tk tk1,
      HasDerivWithinAt xExact (f (xExact τ) uk) (Set.Icc tk tk1) τ)
    (hY_nom_sol : T.IsStageSolution (fun x ↦ f x uk) hk (xExact tk) Y_nom_k)
    (hY_nom_mem : ∀ j : Fin s, Y_nom_k j ∈ Metric.closedBall x₀ (R_x + 1)) :
    ‖T.stageOut (fun x ↦ f x uk) hk (xExact tk) Y_nom_k - xExact tk1‖ ≤
      C_step * hk * hm ^ p := by
  let v := forwardCutoffField x₀ u₀ R_x R_u f
  have hv_j : ∀ j : Fin s, v (Y_nom_k j, uk) = (f (Y_nom_k j) uk, 0) := fun j ↦
    forwardCutoffField_eq x₀ u₀ R_x R_u f
      (Metric.closedBall_subset_closedBall (by linarith [le_max_left R_x 0]) (hY_nom_mem j))
      (Metric.closedBall_subset_closedBall (by linarith [le_max_left R_u 0]) huk)
  have hZ_sol : T.IsStageSolution v hk (xExact tk, uk) (fun j ↦ (Y_nom_k j, uk)) := by
    rw [ButcherTableau.isStageSolution_iff_forall]
    intro i
    have hi := ButcherTableau.isStageSolution_iff_forall.mp hY_nom_sol i
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, hv_j]
      exact hi
    · simp [hv_j, Prod.snd_sum, Prod.smul_snd]
  have hout_eq :
      (T.stageOut v hk (xExact tk, uk) (fun j ↦ (Y_nom_k j, uk))).1 =
        T.stageOut (fun x ↦ f x uk) hk (xExact tk) Y_nom_k := by
    simp only [ButcherTableau.stageOut_apply, Prod.fst_add, Prod.smul_fst, Prod.fst_sum, hv_j]
  have hflow_eq :
      TauCeti.flowOfLipschitz v hv_lip hk (xExact tk, uk) = (xExact tk1, uk) := by
    have hdiff_t : tk1 - tk = hk := by rw [htk_step]; ring
    rw [← hdiff_t]
    exact flowOfLipschitz_forwardCutoffField_eq_exact hv_lip
      ⟨le_rfl, (htk_step ▸ le_of_lt (by linarith))⟩
      ⟨(htk_step ▸ le_of_lt (by linarith)), le_rfl⟩
      (fun τ hτ ↦ Metric.closedBall_subset_closedBall
        (by linarith [le_max_left R_x 0]) (hx_sub τ hτ))
      (Metric.closedBall_subset_closedBall (by linarith [le_max_left R_u 0]) huk)
      hx_ode
  have hbase_mem :
      (xExact tk, uk) ∈ Metric.closedBall (x₀, u₀) (max (max R_x 0) (max R_u 0)) := by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    rw [Metric.mem_closedBall] at hx_tk huk
    exact ⟨hx_tk.trans ((le_max_left R_x 0).trans (le_max_left _ _)),
      huk.trans ((le_max_left R_u 0).trans (le_max_right _ _))⟩
  have hh_h₀ : |hk| ≤ h₀ := by rwa [abs_of_pos hhk_pos]
  have hstep_bd := hC_step (xExact tk, uk) hbase_mem hk hh_h₀ hhk_cut _ hZ_sol
  have h1 : ‖T.stageOut (fun x ↦ f x uk) hk (xExact tk) Y_nom_k - xExact tk1‖ ≤
      C_step * |hk| ^ (p + 1) := by
    have hfst := (norm_fst_le _).trans hstep_bd
    rwa [Prod.fst_sub, hout_eq, hflow_eq] at hfst
  rw [abs_of_pos hhk_pos] at h1
  refine h1.trans ?_
  rw [pow_succ', ← mul_assoc]
  have hp_pow : hk ^ p ≤ hm ^ p := pow_le_pow_left₀ hhk_pos.le hhk_hm p
  exact mul_le_mul_of_nonneg_left hp_pow (mul_nonneg hC_step_nn hhk_pos.le)

private lemma forward_step_gronwall_bound {s p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ButcherTableau s) {g : E → E} {L_x hk hm C_step : ℝ}
    (hg_lip : ∀ x y : E, ‖g x - g y‖ ≤ L_x * ‖x - y‖) (hLx : 0 ≤ L_x)
    (hhk_pos : 0 < hk) (hhk_c : |hk| * T.rowSumNorm * L_x ≤ 1 / 2)
    {xgk xgk1 xek xek1 : E} {Xsk1 Ynomk : Fin s → E}
    (hXsk1 : T.IsStageSolution g hk xgk Xsk1)
    (hxgk1 : xgk1 = T.stageOut g hk xgk Xsk1)
    (hYnomk : T.IsStageSolution g hk xek Ynomk)
    (hloc : ‖T.stageOut g hk xek Ynomk - xek1‖ ≤ C_step * hk * hm ^ p) :
    ‖xgk1 - xek1‖ ≤
      (1 + hk * (T.weightNorm * L_x * 2)) * ‖xgk - xek‖ + C_step * hk * hm ^ p := by
  have hpert_stg : ∀ i : Fin s,
      Xsk1 i = xek + hk • ∑ j : Fin s, T.matrix i j • g (Xsk1 j) + (xgk - xek) := fun i ↦ by
    have hi := ButcherTableau.isStageSolution_iff_forall.mp hXsk1 i
    rw [← hi]
    abel
  have hpert_out : xgk1 = T.stageOut g hk xek Xsk1 + (xgk - xek) := by
    rw [hxgk1, ButcherTableau.stageOut_apply, ButcherTableau.stageOut_apply]
    abel
  have hpert_bd := T.norm_step_sub_of_perturbed_const_uniform_le
    hg_lip hLx (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) hhk_c
    (norm_nonneg (xgk - xek)) le_rfl le_rfl hYnomk hpert_stg
    (fun _ ↦ le_rfl) rfl hpert_out le_rfl
  have hcoeff :
      (1 + |hk| * T.weightNorm * L_x * (1 - (1 / 2 : ℝ))⁻¹) =
        1 + hk * (T.weightNorm * L_x * 2) := by
    rw [abs_of_pos hhk_pos]
    norm_num
    ring
  rw [hcoeff] at hpert_bd
  calc ‖xgk1 - xek1‖
      ≤ ‖xgk1 - T.stageOut g hk xek Ynomk‖ + ‖T.stageOut g hk xek Ynomk - xek1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1 + hk * (T.weightNorm * L_x * 2)) * ‖xgk - xek‖ + C_step * hk * hm ^ p :=
        add_le_add hpert_bd hloc

private lemma forward_stage_step_error {s p q : ℕ} {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (T : ButcherTableau s) (hq : 1 ≤ q) (hC : T.HasStageOrder q)
    (hnodes : ∀ i : Fin s, T.nodes i ∈ Set.Icc (0 : ℝ) 1)
    {f : E → U → E} {x₀ : E} {u₀ : U} {R_x R_u L_x M_dx C_x : ℝ}
    {K_cut : NNReal} (hv_lip : LipschitzWith K_cut (forwardCutoffField x₀ u₀ R_x R_u f))
    (hH_x_cd : ContDiff ℝ (q + 1)
      (fun pt : ℝ × E × U ↦ (TauCeti.flowOfLipschitz _ hv_lip pt.1 pt.2).1))
    (hM_dx : ∀ pt ∈ (Set.Icc (0 : ℝ) 1).prod
      ((Metric.closedBall x₀ R_x).prod (Metric.closedBall u₀ R_u)),
      ‖iteratedFDeriv ℝ (q + 1)
        (fun pt : ℝ × E × U ↦ (TauCeti.flowOfLipschitz _ hv_lip pt.1 pt.2).1) pt‖ ≤ M_dx)
    (hLx : 0 ≤ L_x) (hCx : 0 ≤ C_x)
    (hf_lip : ∀ x y : E, ∀ w ∈ Metric.closedBall u₀ R_u, ‖f x w - f y w‖ ≤ L_x * ‖x - y‖)
    {tk tk1 hk hm : ℝ} {uk : U} {xExact : ℝ → E}
    {xgk : E} {Xsk1 Ynomk : Fin s → E}
    (hhm : 0 ≤ hm) (hhm_le_one : hm ≤ 1)
    (hhk_pos : 0 < hk) (hhk_hm : hk ≤ hm) (htk_step : tk1 = tk + hk)
    (hhk_c : |hk| * T.rowSumNorm * L_x ≤ 1 / 2)
    (hx_tk : xExact tk ∈ Metric.closedBall x₀ R_x) (huk : uk ∈ Metric.closedBall u₀ R_u)
    (hx_sub : ∀ τ ∈ Set.Icc tk tk1, xExact τ ∈ Metric.closedBall x₀ R_x)
    (hx_ode : ∀ τ ∈ Set.Icc tk tk1,
      HasDerivWithinAt xExact (f (xExact τ) uk) (Set.Icc tk tk1) τ)
    (hYnomk : T.IsStageSolution (fun x ↦ f x uk) hk (xExact tk) Ynomk)
    (hXsk1 : T.IsStageSolution (fun x ↦ f x uk) hk xgk Xsk1)
    (hx_glob : ‖xgk - xExact tk‖ ≤ C_x * hm ^ p) (i : Fin s) :
    ‖Xsk1 i - xExact (tk + hk * T.nodes i)‖ ≤
      (2 * (M_dx * 1 ^ q * (1 / ((q + 1).factorial : ℝ) + T.rowSumNorm / (q.factorial : ℝ))) +
        2 * C_x) * hm ^ (min p (q + 1)) := by
  let H_x : ℝ × E × U → E := fun pt ↦ (TauCeti.flowOfLipschitz _ hv_lip pt.1 pt.2).1
  let C_locStage : ℝ :=
    2 * (M_dx * 1 ^ q * (1 / ((q + 1).factorial : ℝ) + T.rowSumNorm / (q.factorial : ℝ)))
  have hflow_sub : ∀ τ ∈ Set.Icc tk tk1, xExact τ = H_x (τ - tk, (xExact tk, uk)) := fun τ hτ ↦ by
    have hfl := flowOfLipschitz_forwardCutoffField_eq_exact hv_lip
      ⟨le_rfl, (htk_step ▸ le_of_lt (by linarith))⟩ hτ
      (fun s hs ↦ Metric.closedBall_subset_closedBall
        (by linarith [le_max_left R_x 0]) (hx_sub s hs))
      (Metric.closedBall_subset_closedBall (by linarith [le_max_left R_u 0]) huk) hx_ode
    exact (congrArg Prod.fst hfl).symm
  have hM_sub : ∀ τ ∈ Set.Icc tk tk1,
      ‖iteratedFDeriv ℝ (q + 1) H_x (τ - tk, (xExact tk, uk))‖ ≤ M_dx := fun τ hτ ↦ by
    refine hM_dx _ ⟨⟨sub_nonneg.mpr hτ.1, ?_⟩, hx_tk, huk⟩
    have hle : τ - tk ≤ hk := by linarith [hτ.2, htk_step]
    exact hle.trans (hhk_hm.trans hhm_le_one)
  have hderiv_bd := norm_iteratedDerivWithin_eq_comp_flow_le hH_x_cd
    (by rw [htk_step]; linarith) tk (xExact tk, uk) hflow_sub hM_sub
  have hnodes_mem : ∀ j : Fin s, tk + hk * T.nodes j ∈ Set.Icc tk tk1 := fun j ↦ by
    rw [htk_step]
    have hj := hnodes j
    exact ⟨by nlinarith [hj.1, hhk_pos], by nlinarith [hj.2, hhk_pos]⟩
  have hloc_stage := T.norm_stage_sub_exact_le_of_hasStageOrder hq hC
    (by rw [htk_step]; linarith) ⟨le_rfl, (htk_step ▸ le_of_lt (by linarith))⟩
    hnodes_mem zero_le_one (fun j ↦ by rw [abs_of_nonneg (hnodes j).1]; exact (hnodes j).2)
    hderiv_bd.1 hderiv_bd.2 (fun j ↦ hx_ode _ (hnodes_mem j))
    (fun _ u₁ u₂ ↦ hf_lip u₁ u₂ uk huk) hLx (by norm_num) (by norm_num) hhk_c
    (T.isStageSolutionNonauto_const.mpr hYnomk) i
  have hloc_stage' :
      ‖Ynomk i - xExact (tk + hk * T.nodes i)‖ ≤ C_locStage * hm ^ (q + 1) := by
    refine hloc_stage.trans ?_
    have hcoeff_eq : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rw [hcoeff_eq, abs_of_pos hhk_pos]
    dsimp only [C_locStage]
    have hM_dx_nn : 0 ≤ M_dx :=
      (norm_nonneg _).trans (hM_sub tk ⟨le_rfl, by rw [htk_step]; linarith⟩)
    have hrow := T.rowSumNorm_nonneg
    have h1 : 0 ≤ M_dx * 1 ^ q *
        (1 / ((q + 1).factorial : ℝ) + T.rowSumNorm / (q.factorial : ℝ)) := by positivity
    have hp_le : hk ^ (q + 1) ≤ hm ^ (q + 1) := pow_le_pow_left₀ hhk_pos.le hhk_hm (q + 1)
    calc 2 * (M_dx * 1 ^ q *
          (1 / ((q + 1).factorial : ℝ) + T.rowSumNorm / (q.factorial : ℝ)) * hk ^ (q + 1))
        = 2 * (M_dx * 1 ^ q *
            (1 / ((q + 1).factorial : ℝ) + T.rowSumNorm / (q.factorial : ℝ))) *
            hk ^ (q + 1) := by ring
      _ ≤ 2 * (M_dx * 1 ^ q *
            (1 / ((q + 1).factorial : ℝ) + T.rowSumNorm / (q.factorial : ℝ))) *
            hm ^ (q + 1) := by gcongr
  have hpert_stg : ∀ j : Fin s,
      Xsk1 j = xExact tk + hk • ∑ l : Fin s, T.matrix j l • f (Xsk1 l) uk +
        (xgk - xExact tk) := fun j ↦ by
    have hj := ButcherTableau.isStageSolution_iff_forall.mp hXsk1 j
    rw [← hj]
    abel
  have hpert_bd : ‖Xsk1 i - Ynomk i‖ ≤ 2 * (C_x * hm ^ p) := by
    have h1 := T.norm_stage_apply_sub_of_perturbed_le (t₀ := tk)
      (fun _ u₁ u₂ ↦ hf_lip u₁ u₂ uk huk) hLx (by norm_num) (by norm_num) hhk_c
      (mul_nonneg hCx (pow_nonneg hhm p)) (T.isStageSolutionNonauto_const (t₀ := tk).mpr hYnomk)
      hpert_stg (fun _ ↦ hx_glob) i
    have hcoeff_eq : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    rwa [hcoeff_eq] at h1
  have hmin_q : hm ^ (q + 1) ≤ hm ^ min p (q + 1) :=
    pow_le_pow_of_le_one hhm hhm_le_one (min_le_right p (q + 1))
  have hmin_p : hm ^ p ≤ hm ^ min p (q + 1) :=
    pow_le_pow_of_le_one hhm hhm_le_one (min_le_left p (q + 1))
  have hC_loc_nn : 0 ≤ C_locStage := by
    have hM_dx_nn : 0 ≤ M_dx :=
      (norm_nonneg _).trans (hM_sub tk ⟨le_rfl, by rw [htk_step]; linarith⟩)
    have hrow := T.rowSumNorm_nonneg
    positivity
  calc ‖Xsk1 i - xExact (tk + hk * T.nodes i)‖
      ≤ ‖Xsk1 i - Ynomk i‖ + ‖Ynomk i - xExact (tk + hk * T.nodes i)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * (C_x * hm ^ p) + C_locStage * hm ^ (q + 1) := add_le_add hpert_bd hloc_stage'
    _ ≤ 2 * (C_x * hm ^ min p (q + 1)) + C_locStage * hm ^ min p (q + 1) := by gcongr
    _ = (C_locStage + 2 * C_x) * hm ^ min p (q + 1) := by ring

/-- **Forward state and stage global error (`sec_discrete_EqnsPI.tex:486, 517-539`)**: for any
Runge–Kutta tableau `T` of classical order `p` and stage order `q` (`1 ≤ q`) with nodes in `[0, 1]`,
for any `C^{max p q + 1}` vector field `f : E → U → E` globally `L_x`-Lipschitz in `x` over
`closedBall u₀ R_u`, there exist uniform constants `C_x ≥ 0`, `C_s ≥ 0`, and `h₀ > 0`
(independent of the partition size `K`, step schedule `t, h`, and control values `u`) such that
for every non-uniform partition `0 < h k ≤ hm ≤ h₀` from `t₀` to `t_f`:
1. `‖xGrid k - xExact (t k)‖ ≤ C_x * hm ^ p` (`k ≤ K`), and
2. `‖xStages (k + 1) i - xExact (t k + h k * T.nodes i)‖ ≤ C_s * hm ^ (min p (q + 1))`
   (`k < K`). -/
theorem forward_state_and_stage_global_error {s : ℕ} {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (T : ButcherTableau s) {p q : ℕ} (hq : 1 ≤ q)
    (hord : T.IsOrder p) (hC : T.HasStageOrder q)
    (hnodes : ∀ i : Fin s, T.nodes i ∈ Set.Icc (0 : ℝ) 1)
    {f : E → U → E} (hf_cd : ContDiff ℝ (max p q + 1) (Function.uncurry f))
    {x₀ : E} {u₀ : U} {R_x R_u L_x : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ w ∈ Metric.closedBall u₀ R_u, ∀ x y : E, ‖f x w - f y w‖ ≤ L_x * ‖x - y‖)
    {t₀ t_f : ℝ} (ht₀f : t₀ ≤ t_f) :
    ∃ C_x ≥ 0, ∃ C_s ≥ 0, ∃ h₀ > 0,
      ∀ {K : ℕ} (t h : ℕ → ℝ) (u : ℕ → U)
        (xGrid : ℕ → E) (xStages : ℕ → Fin s → E) (xExact : ℝ → E) (hm : ℝ),
        0 ≤ hm → hm ≤ h₀ →
        t 0 = t₀ → t K = t_f →
        (∀ k < K, 0 < h k) → (∀ k < K, h k ≤ hm) → (∀ k < K, t (k + 1) = t k + h k) →
        (∀ k < K, u k ∈ Metric.closedBall u₀ R_u) →
        (∀ τ ∈ Set.Icc t₀ t_f, xExact τ ∈ Metric.closedBall x₀ R_x) →
        (∀ k < K, ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
          HasDerivWithinAt xExact (f (xExact τ) (u k)) (Set.Icc (t k) (t (k + 1))) τ) →
        xGrid 0 = xExact t₀ →
        (∀ k < K, T.IsStageSolution (fun x ↦ f x (u k)) (h k) (xGrid k) (xStages (k + 1))) →
        (∀ k < K, xGrid (k + 1) =
          T.stageOut (fun x ↦ f x (u k)) (h k) (xGrid k) (xStages (k + 1))) →
        (∀ k ≤ K, ‖xGrid k - xExact (t k)‖ ≤ C_x * hm ^ p) ∧
        (∀ k < K, ∀ i : Fin s,
          ‖xStages (k + 1) i - xExact (t k + h k * T.nodes i)‖ ≤
            C_s * hm ^ (min p (q + 1))) := by
  let v := forwardCutoffField x₀ u₀ R_x R_u f
  have hf_nat : ContDiff ℝ ((max p q + 1 : ℕ)) (Function.uncurry f) := by
    exact_mod_cast hf_cd
  have hv_cd_max : ContDiff ℝ (↑(max p q) + 1) v := by
    exact_mod_cast forwardCutoffField_contDiff x₀ u₀ R_x R_u hf_nat
  have hv_cd_p : ContDiff ℝ (p + 1) v :=
    hv_cd_max.of_le (by exact_mod_cast Nat.add_le_add_right (le_max_left p q) 1)
  have hv_cd_q : ContDiff ℝ (q + 1) v :=
    hv_cd_max.of_le (by exact_mod_cast Nat.add_le_add_right (le_max_right p q) 1)
  have hv_cd_1 : ContDiff ℝ 1 v :=
    hv_cd_p.of_le (by exact_mod_cast Nat.le_add_left 1 p)
  obtain ⟨K_cut, hv_lip⟩ :=
    hv_cd_1.lipschitzWith_of_hasCompactSupport
      (forwardCutoffField_hasCompactSupport x₀ u₀ R_x R_u f) one_ne_zero
  obtain ⟨M_f₀, hM_f₀⟩ :=
    ((isCompact_closedBall x₀ R_x).prod (isCompact_closedBall u₀ R_u)).exists_bound_of_continuousOn
      hf_cd.continuous.norm.continuousOn
  let M_f : ℝ := max M_f₀ 0
  have hM_f_nn : 0 ≤ M_f := le_max_right _ _
  have hM_f_bd : ∀ x ∈ Metric.closedBall x₀ R_x, ∀ w ∈ Metric.closedBall u₀ R_u,
      ‖f x w‖ ≤ M_f := fun x hx w hw ↦ by
    have h1 : ‖Function.uncurry f (x, w)‖ ≤ M_f₀ := by
      simpa only [Real.norm_eq_abs, abs_norm] using hM_f₀ (x, w) ⟨hx, hw⟩
    exact h1.trans (le_max_left _ _)
  let h₁ : ℝ :=
    if T.rowSumNorm * L_x = 0 then 1 else min 1 ((1 / 2) / (T.rowSumNorm * L_x))
  let h₂ : ℝ :=
    if T.rowSumNorm * (K_cut : ℝ) = 0 then 1
    else min 1 ((1 / 2) / (T.rowSumNorm * (K_cut : ℝ)))
  let h₃ : ℝ := if (2 * T.rowSumNorm) * M_f = 0 then 1 else 1 / ((2 * T.rowSumNorm) * M_f)
  let h₀ : ℝ := min h₁ (min h₂ h₃)
  have hh₁_pos : 0 < h₁ := by
    dsimp only [h₁]
    split_ifs with h0
    · exact zero_lt_one
    · exact lt_min zero_lt_one (div_pos (by norm_num)
        (lt_of_le_of_ne (mul_nonneg T.rowSumNorm_nonneg hLx) (Ne.symm h0)))
  have hh₂_pos : 0 < h₂ := by
    dsimp only [h₂]
    split_ifs with h0
    · exact zero_lt_one
    · exact lt_min zero_lt_one (div_pos (by norm_num)
        (lt_of_le_of_ne (mul_nonneg T.rowSumNorm_nonneg K_cut.coe_nonneg) (Ne.symm h0)))
  have hh₃_pos : 0 < h₃ := by
    dsimp only [h₃]
    split_ifs with h0
    · exact zero_lt_one
    · exact div_pos zero_lt_one
        (lt_of_le_of_ne
          (mul_nonneg (mul_nonneg zero_le_two T.rowSumNorm_nonneg) hM_f_nn) (Ne.symm h0))
  have hh₀_pos : 0 < h₀ := lt_min hh₁_pos (lt_min hh₂_pos hh₃_pos)
  have hh₀_le_one : h₀ ≤ 1 := by
    refine (min_le_left _ _).trans ?_
    dsimp only [h₁]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  let R_prod : ℝ := max (max R_x 0) (max R_u 0)
  have hR_prod : 0 ≤ R_prod := le_max_of_le_left (le_max_right R_x 0)
  obtain ⟨C_step, hC_step_nn, hC_step⟩ :=
    T.exists_norm_stageOut_sub_flowOfLipschitz_le_of_isOrder hord (θ := (1 / 2 : ℝ))
      hv_lip.norm_sub_le K_cut.coe_nonneg ⟨by norm_num, by norm_num⟩ hv_lip hv_cd_p
      (x₀, u₀) hR_prod hh₀_pos
  let H_x : ℝ × (E × U) → E := fun pt ↦ (TauCeti.flowOfLipschitz v hv_lip pt.1 pt.2).1
  have hH_x_cd : ContDiff ℝ (q + 1) H_x :=
    contDiff_fst.comp (TauCeti.contDiff_flowOfLipschitz q v hv_lip hv_cd_q)
  let S_cpt : Set (ℝ × (E × U)) :=
    (Set.Icc (0 : ℝ) 1).prod ((Metric.closedBall x₀ R_x).prod (Metric.closedBall u₀ R_u))
  have hS_cpt : IsCompact S_cpt :=
    isCompact_Icc.prod ((isCompact_closedBall x₀ R_x).prod (isCompact_closedBall u₀ R_u))
  obtain ⟨M_dx, hM_dx_nn, hM_dx⟩ := exists_bound_iteratedFDeriv_on_compact hH_x_cd hS_cpt
  let Λ : ℝ := T.weightNorm * L_x * 2
  have hΛ_nn : 0 ≤ Λ := mul_nonneg (mul_nonneg T.weightNorm_nonneg hLx) (by norm_num)
  let C_x : ℝ := C_step * Real.exp (Λ * (t_f - t₀)) * (t_f - t₀)
  have hC_x_nn : 0 ≤ C_x := by
    have : 0 ≤ t_f - t₀ := sub_nonneg.mpr ht₀f
    positivity
  let C_locStage : ℝ :=
    2 * (M_dx * 1 ^ q * (1 / ((q + 1).factorial : ℝ) + T.rowSumNorm / (q.factorial : ℝ)))
  have hC_locStage_nn : 0 ≤ C_locStage := by
    have := T.rowSumNorm_nonneg
    positivity
  let C_s : ℝ := C_locStage + 2 * C_x
  have hC_s_nn : 0 ≤ C_s := by positivity
  refine ⟨C_x, hC_x_nn, C_s, hC_s_nn, h₀, hh₀_pos, fun {K} t h u xGrid xStages xExact hm
    hhm hhm_h₀ ht0 htK hh_pos hh_le_hm ht_step hu_mem hx_mem hx_ode hx0 hxStages hxStep ↦ ?_⟩
  have hhm_le_one : hm ≤ 1 := hhm_h₀.trans hh₀_le_one
  obtain ⟨ht_mono, ht_sub⟩ := grid_mono_and_sub ht0 htK hh_pos ht_step
  have hhc : ∀ k < K, |h k| * T.rowSumNorm * L_x ≤ 1 / 2 := fun k hk ↦
    (step_pos_contraction T.rowSumNorm_nonneg hLx rfl (hh_pos k hk)
      ((hh_le_hm k hk).trans (hhm_h₀.trans (min_le_left _ _)))).2
  have hh_cut : ∀ k < K, |h k| * T.rowSumNorm * (K_cut : ℝ) ≤ 1 / 2 := fun k hk ↦
    (step_pos_contraction T.rowSumNorm_nonneg K_cut.coe_nonneg rfl (hh_pos k hk)
      ((hh_le_hm k hk).trans (hhm_h₀.trans ((min_le_right _ _).trans (min_le_left _ _))))).2
  have hh_M : ∀ k < K, 2 * |h k| * T.rowSumNorm * M_f ≤ 1 := fun k hk ↦ by
    have hbd := step_le_div_bound (mul_nonneg zero_le_two T.rowSumNorm_nonneg) hM_f_nn rfl
      (hh_pos k hk)
      ((hh_le_hm k hk).trans (hhm_h₀.trans ((min_le_right _ _).trans (min_le_right _ _))))
    linarith
  have hnom_ex : ∀ k < K, ∃! Y_nom : Fin s → E,
      T.IsStageSolution (fun x ↦ f x (u k)) (h k) (xExact (t k)) Y_nom := fun k hk ↦
    T.existsUnique_isStageSolution (hf_lip (u k) (hu_mem k hk)) hLx
      ⟨by norm_num, by norm_num⟩ (hhc k hk) (xExact (t k))
  let Y_nom : ℕ → Fin s → E := fun k ↦
    if hk : k < K then Classical.choose (hnom_ex k hk).exists else fun _ ↦ 0
  have hY_nom_sol : ∀ k < K,
      T.IsStageSolution (fun x ↦ f x (u k)) (h k) (xExact (t k)) (Y_nom k) := fun k hk ↦ by
    dsimp only [Y_nom]
    simp only [hk, ↓reduceDIte]
    exact Classical.choose_spec (hnom_ex k hk).exists
  have hxtk_mem : ∀ k < K, xExact (t k) ∈ Metric.closedBall x₀ R_x := fun k hk ↦
    hx_mem (t k) ⟨ht0 ▸ ht_mono (Nat.zero_le k) hk.le, htK ▸ ht_mono hk.le le_rfl⟩
  have hY_nom_mem : ∀ k < K, ∀ j : Fin s, Y_nom k j ∈ Metric.closedBall x₀ (R_x + 1) :=
    fun k hk j ↦ stageSolution_mem_closedBall_add_one T (hxtk_mem k hk)
      (hf_lip (u k) (hu_mem k hk)) hLx (hM_f_bd _ (hxtk_mem k hk) _ (hu_mem k hk))
      hM_f_nn (hhc k hk) (hh_M k hk) (hY_nom_sol k hk) j
  have hloc_step : ∀ k < K,
      ‖T.stageOut (fun x ↦ f x (u k)) (h k) (xExact (t k)) (Y_nom k) -
          xExact (t (k + 1))‖ ≤ C_step * h k * hm ^ p := fun k hk ↦
    forward_local_step_error T hv_lip hC_step_nn hC_step (hh_pos k hk) (hh_le_hm k hk)
      ((hh_le_hm k hk).trans hhm_h₀) (hh_cut k hk) (ht_step k hk) (hxtk_mem k hk)
      (hu_mem k hk) (fun τ hτ ↦ hx_mem τ (ht_sub k hk hτ)) (hx_ode k hk)
      (hY_nom_sol k hk) (hY_nom_mem k hk)
  have hstep_gron : ∀ k < K,
      ‖xGrid (k + 1) - xExact (t (k + 1))‖ ≤
        (1 + h k * Λ) * ‖xGrid k - xExact (t k)‖ + C_step * h k * hm ^ p := fun k hk ↦
    forward_step_gronwall_bound T (hf_lip (u k) (hu_mem k hk)) hLx (hh_pos k hk) (hhc k hk)
      (hxStages k hk) (hxStep k hk) (hY_nom_sol k hk) (hloc_step k hk)
  have hx_global : ∀ k ≤ K, ‖xGrid k - xExact (t k)‖ ≤ C_x * hm ^ p := by
    intro k hk
    have hgron := ButcherTableau.norm_grid_sub_le_of_local_error_zero_init
      (d := fun j ↦ C_step * h j * hm ^ p) (t := t) (h := h)
      (y := xGrid) (x := fun j ↦ xExact (t j)) hΛ_nn hC_step_nn hhm
      (fun j hj ↦ (hh_pos j (lt_of_lt_of_le hj hk)).le)
      (fun j hj ↦ hh_le_hm j (lt_of_lt_of_le hj hk))
      (fun j hj ↦ (ht_step j (lt_of_lt_of_le hj hk)).symm ▸ by ring)
      (fun j hj ↦ mul_nonneg (mul_nonneg hC_step_nn (hh_pos j (lt_of_lt_of_le hj hk)).le)
        (pow_nonneg hhm p))
      (by rw [hx0, ht0])
      (fun j hj ↦ hstep_gron j (lt_of_lt_of_le hj hk))
      (fun _ _ ↦ le_rfl)
    refine hgron.trans ?_
    have htk0 : t k - t 0 ≤ t_f - t₀ := by
      have hk_le := ht_mono hk le_rfl
      rw [htK] at hk_le
      rw [ht0]
      linarith
    have htk0_nn : 0 ≤ t k - t 0 := sub_nonneg.mpr (ht_mono (Nat.zero_le k) hk)
    have hexp_le : Real.exp (Λ * (t k - t 0)) ≤ Real.exp (Λ * (t_f - t₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htk0 hΛ_nn)
    dsimp only [C_x]
    gcongr
  refine ⟨hx_global, fun k hk i ↦ ?_⟩
  exact forward_stage_step_error T hq hC hnodes hv_lip hH_x_cd hM_dx hLx hC_x_nn
    (fun x y w hw ↦ hf_lip w hw x y) hhm hhm_le_one (hh_pos k hk) (hh_le_hm k hk)
    (ht_step k hk) (hhc k hk) (hxtk_mem k hk) (hu_mem k hk)
    (fun τ hτ ↦ hx_mem τ (ht_sub k hk hτ)) (hx_ode k hk)
    (hY_nom_sol k hk) (hxStages k hk) (hx_global k hk.le) i

/-- Specialization of `forward_state_and_stage_global_error` to the 3-stage Radau IIA scheme
(`p = 5`, `q = 3`): global state error `O(h_m^5)` (`sec_discrete_EqnsPI.tex:486, 492`) and global
stage error `O(h_m^4)` (`sec_discrete_EqnsPI.tex:542`). -/
theorem forward_radauIIA3_global_error {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {f : E → U → E} (hf_cd : ContDiff ℝ 6 (Function.uncurry f))
    {x₀ : E} {u₀ : U} {R_x R_u L_x : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ w ∈ Metric.closedBall u₀ R_u, ∀ x y : E, ‖f x w - f y w‖ ≤ L_x * ‖x - y‖)
    {t₀ t_f : ℝ} (ht₀f : t₀ ≤ t_f) :
    ∃ C_x ≥ 0, ∃ C_s ≥ 0, ∃ h₀ > 0,
      ∀ {K : ℕ} (t h : ℕ → ℝ) (u : ℕ → U)
        (xGrid : ℕ → E) (xStages : ℕ → Fin 3 → E) (xExact : ℝ → E) (hm : ℝ),
        0 ≤ hm → hm ≤ h₀ →
        t 0 = t₀ → t K = t_f →
        (∀ k < K, 0 < h k) → (∀ k < K, h k ≤ hm) → (∀ k < K, t (k + 1) = t k + h k) →
        (∀ k < K, u k ∈ Metric.closedBall u₀ R_u) →
        (∀ τ ∈ Set.Icc t₀ t_f, xExact τ ∈ Metric.closedBall x₀ R_x) →
        (∀ k < K, ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
          HasDerivWithinAt xExact (f (xExact τ) (u k)) (Set.Icc (t k) (t (k + 1))) τ) →
        xGrid 0 = xExact t₀ →
        (∀ k < K, ButcherTableau.radauIIA3Tableau.IsStageSolution
          (fun x ↦ f x (u k)) (h k) (xGrid k) (xStages (k + 1))) →
        (∀ k < K, xGrid (k + 1) = ButcherTableau.radauIIA3Tableau.stageOut
          (fun x ↦ f x (u k)) (h k) (xGrid k) (xStages (k + 1))) →
        (∀ k ≤ K, ‖xGrid k - xExact (t k)‖ ≤ C_x * hm ^ 5) ∧
        (∀ k < K, ∀ i : Fin 3,
          ‖xStages (k + 1) i - xExact (t k + h k * ButcherTableau.radauIIA3Tableau.nodes i)‖ ≤
            C_s * hm ^ 4) := by
  have hf6 : ContDiff ℝ (↑(max 5 3) + 1) (Function.uncurry f) := by
    norm_num
    exact hf_cd
  obtain ⟨C_x, hCx, C_s, hCs, h₀, hh₀, hmain⟩ :=
    forward_state_and_stage_global_error ButcherTableau.radauIIA3Tableau (by omega)
      ButcherTableau.radauIIA3Tableau_isOrder_five
      ButcherTableau.radauIIA3Tableau_hasStageOrder_three
      ButcherTableau.radauIIA3Tableau_nodes_mem_Icc hf6 hLx hf_lip ht₀f
  exact ⟨C_x, hCx, C_s, hCs, h₀, hh₀, fun {K} t h u xGrid xStages xExact hm hhm hhm_h₀
    ht0 htK hh_pos hh_le ht_step hu_mem hx_mem hx_ode hx0 hxStg hxOut ↦ by
    simpa only [show min 5 (3 + 1) = 4 by norm_num] using hmain t h u xGrid xStages xExact hm
      hhm hhm_h₀ ht0 htK hh_pos hh_le ht_step hu_mem hx_mem hx_ode hx0 hxStg hxOut⟩

end ForwardGlobalError

end Papers.arxiv_2101_05829

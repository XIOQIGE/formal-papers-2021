module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chaoyi Chen, Mengchi Cai, Jiawei Wang, Kai Li,
Qing Xu, Jianqiang Wang, and Keqiang Li, "Cooperation Method of Connected and Automated Vehicles
at Unsignalized Intersections: Lane Changing and Arrival Scheduling", arXiv:2109.14175 (v1),
https://arxiv.org/abs/2109.14175. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Second-Order Vehicle Dynamics, Reachability Conflict, and Virtual Platoon Control

This module formalizes the continuous-time longitudinal vehicle dynamics, reachability conflict
analysis, Stage 1 linear formation feedback controller, and Stage 2 virtual-platoon
predecessor--leader following (PLF) controller of Chen, Cai, Wang, Li, Xu, Wang, and Li,
*"Cooperation Method of Connected and Automated Vehicles at Unsignalized Intersections:
Lane Changing and Arrival Scheduling"* (`arXiv:2109.14175v1`), under standard Lean axioms.

## Main declarations

- **Second-order vehicle dynamics and reachability conflict**:
  `Papers.arxiv_2109_14175.IsConstrainedVehicleTrajectory`,
  `Papers.arxiv_2109_14175.reachabilityThreshold`,
  `Papers.arxiv_2109_14175.HasReachabilityConflict`,
  `Papers.arxiv_2109_14175.velocity_le_min_of_isConstrainedVehicleTrajectory`,
  `Papers.arxiv_2109_14175.general_init_vel_traversal_time_le`,
  `Papers.arxiv_2109_14175.reachabilityThreshold_le_traversal_time`,
  `Papers.arxiv_2109_14175.bangCruiseVelocity`, `Papers.arxiv_2109_14175.bangCruisePosition`,
  `Papers.arxiv_2109_14175.hasDerivAt_bangCruisePosition`,
  `Papers.arxiv_2109_14175.bangCruisePosition_reachabilityThreshold_sub_zero`,
  `Papers.arxiv_2109_14175.lt_traversal_time_of_hasReachabilityConflict`,
  `Papers.arxiv_2109_14175.reachabilityThreshold_benchmark`.
- **Stage 1 linear feedback controller**:
  `Papers.arxiv_2109_14175.stageOnePosDev`, `Papers.arxiv_2109_14175.stageOneVelDev`,
  `Papers.arxiv_2109_14175.stageOneFeedback`, `Papers.arxiv_2109_14175.stageOneEnergy`,
  `Papers.arxiv_2109_14175.hasDerivAt_stageOneEnergy`,
  `Papers.arxiv_2109_14175.stageOneEnergy_deriv_nonpos`,
  `Papers.arxiv_2109_14175.stageOne_closed_loop_exponential_decay`.
- **Stage 2 virtual-platoon PLF controller and closed-loop stability**:
  `Papers.arxiv_2109_14175.commLaplacian`, `Papers.arxiv_2109_14175.sum_commLaplacian_row`,
  `Papers.arxiv_2109_14175.commLaplacian_adjMatrix_eq_lapMatrix`,
  `Papers.arxiv_2109_14175.platoonPairPosErr`, `Papers.arxiv_2109_14175.platoonPairVelErr`,
  `Papers.arxiv_2109_14175.platoonDistributedControl`,
  `Papers.arxiv_2109_14175.platoonStatePosErr`, `Papers.arxiv_2109_14175.platoonStateVelErr`,
  `Papers.arxiv_2109_14175.platoonLaplacianControl`,
  `Papers.arxiv_2109_14175.platoonDistributedControl_eq_platoonLaplacianControl`,
  `Papers.arxiv_2109_14175.paperLiteralEq20Control`,
  `Papers.arxiv_2109_14175.paperLiteralEq20Control_eq_pinning_only`,
  `Papers.arxiv_2109_14175.erratum_eq20_literal_subscript_ne`,
  `Papers.arxiv_2109_14175.hasDerivAt_platoonStatePosErr`,
  `Papers.arxiv_2109_14175.hasDerivAt_platoonStateVelErr`,
  `Papers.arxiv_2109_14175.posDef_lapMatrix_add_diagonal_of_connected`,
  `Papers.arxiv_2109_14175.platoonEnergy`, `Papers.arxiv_2109_14175.hasDerivAt_platoonEnergy`,
  `Papers.arxiv_2109_14175.platoon_closed_loop_exponential_decay`,
  `Papers.arxiv_2109_14175.fig8CommGraph`, `Papers.arxiv_2109_14175.fig8PinningVec`,
  `Papers.arxiv_2109_14175.posDef_fig8_lapMatrix_add_pinning`,
  `Papers.arxiv_2109_14175.fig8_closed_loop_exponential_decay`.

## Source correspondence

Anchored to `bare_jrnl_v1.tex` (`arXiv:2109.14175v1`):

- Section III-F (`\label{equ:Feedback_1}`, lines 755--770): `stageOnePosDev`, `stageOneVelDev`,
  `stageOneFeedback`, `stageOneEnergy`, `hasDerivAt_stageOneEnergy`,
  `stageOne_closed_loop_exponential_decay`.
- Section IV-A (`\label{equ:StateSpaceEquation}`, `\label{equ:Constraints}`, lines 779--806):
  `IsConstrainedVehicleTrajectory`, `velocity_le_min_of_isConstrainedVehicleTrajectory`.
- Section IV-B (`\label{equ:Reachability}`, lines 807--828) and Table II (`\label{tab:Parameters}`,
  lines 1009--1037): `reachabilityThreshold`, `HasReachabilityConflict`,
  `general_init_vel_traversal_time_le`, `reachabilityThreshold_le_traversal_time`,
  `bangCruiseVelocity`, `bangCruisePosition`, `hasDerivAt_bangCruisePosition`,
  `bangCruisePosition_reachabilityThreshold_sub_zero`,
  `lt_traversal_time_of_hasReachabilityConflict`, `reachabilityThreshold_benchmark`.
- Section IV-E (`\label{Sec:VehicleControl}`, `\label{equ:Feedback_2}`, lines 952--1008) and
  Table II (`\label{tab:Parameters}`, lines 1009--1037): `commLaplacian`,
  `commLaplacian_adjMatrix_eq_lapMatrix`, `platoonDistributedControl`, `platoonStatePosErr`,
  `platoonStateVelErr`, `platoonLaplacianControl`,
  `platoonDistributedControl_eq_platoonLaplacianControl`, `paperLiteralEq20Control`,
  `paperLiteralEq20Control_eq_pinning_only`, `erratum_eq20_literal_subscript_ne`,
  `hasDerivAt_platoonStatePosErr`, `hasDerivAt_platoonStateVelErr`,
  `posDef_lapMatrix_add_diagonal_of_connected`, `platoon_closed_loop_exponential_decay`,
  `fig8CommGraph`, `fig8PinningVec`, `posDef_fig8_lapMatrix_add_pinning`,
  `fig8_closed_loop_exponential_decay`.

## Formalization notes

In Section IV-E (`bare_jrnl_v1.tex`, line 1006 of
`arXiv:2109.14175v1`), the compact vector-gain form of the virtual-platoon feedback law is printed
as $\bar{u}_i = -\sum_j (l_{ij} + q_{ij}) \boldsymbol{k}^T \bar{\boldsymbol{x}}_i$ with state
subscript $i$ instead of $j$ (alongside gain-vector notation $\boldsymbol{k} = [k_p, k_i]^T$ on
line 1004 and $k_i$ in `\label{tab:Parameters}` line 1025 for the velocity gain denoted $k_v$ in
`\label{equ:Feedback_1}`, `\label{equ:Feedback_2}`, and line 1001). Because $\sum_j l_{ij} = 0$
when $a_{ii} = 0$, factoring $\bar{\boldsymbol{x}}_i$ out of the sum collapses the literal
expression to $-q_i (k_p \bar{x}_{i,1} + k_v \bar{x}_{i,2})$
(`paperLiteralEq20Control_eq_pinning_only`), eliminating inter-vehicle coupling
(`erratum_eq20_literal_subscript_ne`). Replacing $\bar{\boldsymbol{x}}_i$ with
$\bar{\boldsymbol{x}}_j$ restores exact equivalence with the preceding componentwise Laplacian
controller on line 1001 and `\label{equ:Feedback_2}`
(`platoonDistributedControl_eq_platoonLaplacianControl`).
-/

@[expose] public section

open Filter Matrix

namespace Papers.arxiv_2109_14175

/-! ### Private calculus and linear-algebra helpers -/

private lemma sub_le_of_hasDerivAt_le {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hle : ∀ t ∈ Set.Icc a b, f' t ≤ g' t) :
    f b - f a ≤ g b - g a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let h : ℝ → ℝ := fun t ↦ g t - f t
    let h' : ℝ → ℝ := fun t ↦ g' t - f' t
    have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt h (h' t) t := fun t ht ↦
      (hg t ht).fun_sub (hf t ht)
    have hcont : ContinuousOn h (Set.Icc a b) := fun t ht ↦
      (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h h' hlt hcont
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
    have hc_nonneg : 0 ≤ h' c := sub_nonneg.mpr (hle c (Set.Ioo_subset_Icc_self hc))
    rw [hslope, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hc_nonneg
    dsimp [h] at hc_nonneg
    linarith

private lemma exp_decay_of_hasDerivAt_le_neg_mul {V V' : ℝ → ℝ} {α : ℝ}
    (hV : ∀ t ≥ 0, HasDerivAt V (V' t) t)
    (hle : ∀ t ≥ 0, V' t ≤ -α * V t) :
    ∀ t ≥ 0, V t ≤ V 0 * Real.exp (-α * t) := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ V s * Real.exp (α * s)
  let g' : ℝ → ℝ := fun s ↦ (V' s + α * V s) * Real.exp (α * s)
  have hg : ∀ s ∈ Set.Icc 0 t, HasDerivAt g (g' s) s := by
    intro s hs
    have hexp : HasDerivAt (fun u ↦ Real.exp (α * u)) (Real.exp (α * s) * (α * 1)) s :=
      ((hasDerivAt_id' s).const_mul α).exp
    have hprod := (hV s hs.1).fun_mul hexp
    exact hprod.congr_deriv (by dsimp [g']; ring)
  have hg_nonpos : ∀ s ∈ Set.Icc 0 t, g' s ≤ 0 := fun s hs ↦
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hle s hs.1]) (Real.exp_pos _).le
  have hstep := sub_le_of_hasDerivAt_le ht hg (fun s _ ↦ hasDerivAt_const s (0 : ℝ)) hg_nonpos
  have hgt : V t * Real.exp (α * t) ≤ V 0 := by
    dsimp [g] at hstep
    rw [mul_zero, Real.exp_zero, mul_one] at hstep
    linarith
  have hmul := mul_le_mul_of_nonneg_right hgt (Real.exp_pos (-α * t)).le
  calc
    V t = V t * (Real.exp (α * t) * Real.exp (-α * t)) := by
      rw [← Real.exp_add]
      have hzero : α * t + -α * t = 0 := by ring
      rw [hzero, Real.exp_zero, mul_one]
    _ = V t * Real.exp (α * t) * Real.exp (-α * t) := by ring
    _ ≤ V 0 * Real.exp (-α * t) := hmul

private lemma tendsto_zero_of_sq_le_exp_decay {f : ℝ → ℝ} {C α : ℝ}
    (hα : 0 < α) (hbound : ∀ t ≥ 0, (f t) ^ 2 ≤ C * Real.exp (-α * t)) :
    Tendsto f atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hexp_tendsto : Tendsto (fun t : ℝ ↦ C * Real.exp (-α * t)) atTop (nhds 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot := by
      simpa only [Function.comp_def, neg_mul, id_eq] using
        Filter.tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hα tendsto_id)
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul C
  have hmem : ∀ᶠ t : ℝ in atTop, C * Real.exp (-α * t) < ε ^ 2 :=
    (tendsto_order.mp hexp_tendsto).2 (ε ^ 2) (sq_pos_of_pos hε)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ), hmem] with t ht hlt
  rw [Real.dist_eq, sub_zero]
  have hsq : |f t| ^ 2 < ε ^ 2 := by rw [sq_abs]; exact lt_of_le_of_lt (hbound t ht) hlt
  nlinarith [abs_nonneg (f t)]

private lemma dotProduct_self_nonneg {N : ℕ} (z : Fin N → ℝ) : 0 ≤ dotProduct z z :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)

private lemma abs_dotProduct_le {N : ℕ} (y z : Fin N → ℝ) :
    -((1 / 2) * (dotProduct y y + dotProduct z z)) ≤ dotProduct y z ∧
      dotProduct y z ≤ (1 / 2) * (dotProduct y y + dotProduct z z) := by
  constructor
  · have hsum : ∑ i, -((1 / 2) * (y i * y i + z i * z i)) ≤ ∑ i, y i * z i :=
      Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (y i + z i)]
    simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    exact hsum
  · have hsum : ∑ i, y i * z i ≤ ∑ i, (1 / 2) * (y i * y i + z i * z i) :=
      Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (y i - z i)]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
    exact hsum

private lemma exists_mulVec_sq_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    ∃ c₂ > 0, ∀ z : Fin N → ℝ, dotProduct (M *ᵥ z) (M *ᵥ z) ≤ c₂ * dotProduct z z := by
  let c₂ : ℝ := 1 + ∑ i, ∑ j, (M i j) ^ 2
  have hc₂ : 0 < c₂ := by
    have : 0 ≤ ∑ i, ∑ j, (M i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  refine ⟨c₂, hc₂, fun z ↦ ?_⟩
  have hrow : ∀ i : Fin N, ((M *ᵥ z) i) ^ 2 ≤ (∑ j, (M i j) ^ 2) * dotProduct z z := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, ← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) z
  have hsum : dotProduct (M *ᵥ z) (M *ᵥ z) ≤ (∑ i, ∑ j, (M i j) ^ 2) * dotProduct z z := by
    calc
      dotProduct (M *ᵥ z) (M *ᵥ z) = ∑ i, ((M *ᵥ z) i) ^ 2 := by simp only [dotProduct, sq]
      _ ≤ ∑ i, (∑ j, (M i j) ^ 2) * dotProduct z z := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i, ∑ j, (M i j) ^ 2) * dotProduct z z := (Finset.sum_mul _ _ _).symm
  dsimp [c₂]
  nlinarith [dotProduct_self_nonneg z]

private lemma exists_pos_le_dotProduct_mulVec {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hH : H.PosDef) :
    ∃ c₁ > 0, ∀ z : Fin N → ℝ, c₁ * dotProduct z z ≤ dotProduct z (H *ᵥ z) := by
  have hSymm : Hᵀ = H := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.1
  have hMulInv : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  obtain ⟨M, hM_pos, hInvBound⟩ := exists_mulVec_sq_le H⁻¹
  let K : ℝ := (M + 1) / 2
  have hK_pos : 0 < K := by positivity
  let c₁ : ℝ := 1 / K
  refine ⟨c₁, div_pos zero_lt_one hK_pos, fun z ↦ ?_⟩
  let y : Fin N → ℝ := H⁻¹ *ᵥ z
  have hHy : H *ᵥ y = z := by dsimp [y]; rw [Matrix.mulVec_mulVec, hMulInv, Matrix.one_mulVec]
  have hyz : dotProduct y z ≤ K * dotProduct z z := by
    dsimp [K]; linarith [(abs_dotProduct_le y z).2, hInvBound z]
  have hpsd : 0 ≤ dotProduct (z - c₁ • y) (H *ᵥ (z - c₁ • y)) := by
    simpa using hH.posSemidef.dotProduct_mulVec_nonneg (z - c₁ • y)
  have hHz_sub : H *ᵥ (z - c₁ • y) = H *ᵥ z - c₁ • z := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hHy]
  have hyHz : dotProduct y (H *ᵥ z) = dotProduct z z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm, hHy]
  have hexpand : dotProduct (z - c₁ • y) (H *ᵥ (z - c₁ • y)) =
      dotProduct z (H *ᵥ z) - 2 * c₁ * dotProduct z z + c₁ ^ 2 * dotProduct y z := by
    rw [hHz_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, hyHz]
    simp only [smul_eq_mul]; ring
  rw [hexpand] at hpsd
  have hterm : c₁ ^ 2 * dotProduct y z ≤ c₁ * dotProduct z z := by
    calc
      c₁ ^ 2 * dotProduct y z ≤ c₁ ^ 2 * (K * dotProduct z z) :=
        mul_le_mul_of_nonneg_left hyz (sq_nonneg c₁)
      _ = (c₁ ^ 2 * K) * dotProduct z z := by ring
      _ = c₁ * dotProduct z z := by congr 1; dsimp [c₁]; field_simp [hK_pos.ne']
  linarith

private lemma hasDerivAt_dotProduct {N : ℕ} {f g : ℝ → Fin N → ℝ} {f' g' : Fin N → ℝ} {t : ℝ}
    (hf : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t)
    (hg : ∀ i, HasDerivAt (fun s ↦ g s i) (g' i) t) :
    HasDerivAt (fun s ↦ dotProduct (f s) (g s))
      (dotProduct f' (g t) + dotProduct (f t) g') t := by
  simp only [dotProduct]
  simpa only [Finset.sum_add_distrib] using
    (HasDerivAt.fun_sum fun i _ ↦ (hf i).fun_mul (hg i))

private lemma hasDerivAt_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {f : ℝ → Fin N → ℝ} {f' : Fin N → ℝ} {t : ℝ}
    (hf : ∀ j, HasDerivAt (fun s ↦ f s j) (f' j) t) (i : Fin N) :
    HasDerivAt (fun s ↦ (M *ᵥ f s) i) ((M *ᵥ f') i) t := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hf j).const_mul (M i j)

private lemma hasDerivAt_quadEnergy {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : Hᵀ = H) {kp kv : ℝ} {x1 x2 : ℝ → Fin N → ℝ} {t : ℝ}
    (hx1 : ∀ i, HasDerivAt (fun s ↦ x1 s i) (x2 t i) t)
    (hx2 : ∀ i, HasDerivAt (fun s ↦ x2 s i) (-(∑ j, H i j * (kp * x1 t j + kv * x2 t j))) t) :
    HasDerivAt (fun s ↦ (kp / 2) * dotProduct (x1 s) (H *ᵥ x1 s) +
        (1 / 2) * dotProduct (x2 s) (x2 s))
      (-kv * dotProduct (x2 t) (H *ᵥ x2 t)) t := by
  have hq1 := (hasDerivAt_dotProduct hx1 (hasDerivAt_mulVec H hx1)).const_mul (kp / 2)
  have hq2 := (hasDerivAt_dotProduct hx2 hx2).const_mul (1 / 2)
  have hsymm_dot : dotProduct (x1 t) (H *ᵥ x2 t) = dotProduct (x2 t) (H *ᵥ x1 t) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm, dotProduct_comm]
  let u : Fin N → ℝ := fun i ↦ -(∑ j, H i j * (kp * x1 t j + kv * x2 t j))
  have hu_eq : ∀ i, u i = -kp * (H *ᵥ x1 t) i - kv * (H *ᵥ x2 t) i := fun i ↦ by
    dsimp [u, Matrix.mulVec, dotProduct]
    simp_rw [(fun j ↦ by ring : ∀ j, H i j * (kp * x1 t j + kv * x2 t j) =
      kp * (H i j * x1 t j) + kv * (H i j * x2 t j)), Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hdot_u : dotProduct u (x2 t) =
      -kp * dotProduct (x2 t) (H *ᵥ x1 t) - kv * dotProduct (x2 t) (H *ᵥ x2 t) := by
    simp only [dotProduct, hu_eq]
    simp_rw [(fun i ↦ by ring : ∀ i, (-kp * (H *ᵥ x1 t) i - kv * (H *ᵥ x2 t) i) * x2 t i =
      -kp * (x2 t i * (H *ᵥ x1 t) i) - kv * (x2 t i * (H *ᵥ x2 t) i)),
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  refine (hq1.fun_add hq2).congr_deriv ?_
  rw [hsymm_dot, dotProduct_comm (x2 t) u, hdot_u]
  ring

private lemma posDef_second_order_exp_decay {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {kp kv : ℝ} {x1 x2 : ℝ → Fin N → ℝ}
    (hH : H.PosDef) (hkp : 0 < kp) (hkv : 0 < kv)
    (hx1 : ∀ t i, HasDerivAt (fun s ↦ x1 s i) (x2 t i) t)
    (hx2 : ∀ t i, HasDerivAt (fun s ↦ x2 s i)
      (-(∑ j, H i j * (kp * x1 t j + kv * x2 t j))) t) :
    ∃ C ≥ 0, ∃ α > 0,
      (∀ t ≥ 0, dotProduct (x1 t) (x1 t) + dotProduct (x2 t) (x2 t) ≤ C * Real.exp (-α * t)) ∧
      Tendsto x1 atTop (nhds 0) ∧ Tendsto x2 atTop (nhds 0) := by
  have hSymm : Hᵀ = H := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.1
  obtain ⟨c₁, hc₁_pos, hc₁_bound⟩ := exists_pos_le_dotProduct_mulVec hH
  obtain ⟨c₂, hc₂_pos, hc₂_bound⟩ := exists_mulVec_sq_le H
  let M₂ : ℝ := 1 + kv ^ 2 * c₂ / (2 * kp * c₁)
  have hM₂_pos : 0 < M₂ := by positivity
  let ε : ℝ := min ((1 / 2) * min (kp * c₁) 1) (kv * c₁ / (2 * M₂))
  have hε_pos : 0 < ε := lt_min
    (mul_pos (by norm_num) (lt_min (mul_pos hkp hc₁_pos) zero_lt_one))
    (div_pos (mul_pos hkv hc₁_pos) (by positivity))
  have hε_half : ε ≤ (1 / 2) * min (kp * c₁) 1 := min_le_left _ _
  have hε_kv : ε * M₂ ≤ kv * c₁ / 2 := (le_div_iff₀ hM₂_pos).mp <|
    le_trans (min_le_right _ _) (by ring_nf; rfl)
  let V : ℝ → ℝ := fun s ↦
    ((kp / 2) * dotProduct (x1 s) (H *ᵥ x1 s) + (1 / 2) * dotProduct (x2 s) (x2 s)) +
      ε * dotProduct (x1 s) (x2 s)
  let u : ℝ → Fin N → ℝ := fun s i ↦ -(∑ j, H i j * (kp * x1 s j + kv * x2 s j))
  let V' : ℝ → ℝ := fun s ↦
    -kv * dotProduct (x2 s) (H *ᵥ x2 s) + ε * (dotProduct (x2 s) (x2 s) + dotProduct (x1 s) (u s))
  have hVDeriv : ∀ t ≥ 0, HasDerivAt V (V' t) t := fun t _ ↦
    (hasDerivAt_quadEnergy hSymm (hx1 t) (hx2 t)).fun_add
      ((hasDerivAt_dotProduct (hx1 t) (hx2 t)).const_mul ε)
  let μMin : ℝ := (1 / 4) * min (kp * c₁) 1
  have hμMin_pos : 0 < μMin := mul_pos (by norm_num) (lt_min (mul_pos hkp hc₁_pos) zero_lt_one)
  let μMax : ℝ := kp * (1 + c₂) / 4 + 1 / 2 + ε / 2
  have hμMax_pos : 0 < μMax := by positivity
  have hV_lower : ∀ s, μMin * (dotProduct (x1 s) (x1 s) + dotProduct (x2 s) (x2 s)) ≤ V s := by
    intro s
    have hH1 := mul_le_mul_of_nonneg_left (hc₁_bound (x1 s)) (show 0 ≤ kp / 2 by positivity)
    have hcr := mul_le_mul_of_nonneg_left (abs_dotProduct_le (x1 s) (x2 s)).1 hε_pos.le
    have hmin1 : min (kp * c₁) 1 ≤ kp * c₁ := min_le_left _ _
    have hmin2 : min (kp * c₁) 1 ≤ 1 := min_le_right _ _
    dsimp [V, μMin]
    nlinarith [dotProduct_self_nonneg (x1 s), dotProduct_self_nonneg (x2 s)]
  have hV_upper : ∀ s, V s ≤ μMax * (dotProduct (x1 s) (x1 s) + dotProduct (x2 s) (x2 s)) := by
    intro s
    have hH_quad : (kp / 2) * dotProduct (x1 s) (H *ᵥ x1 s) ≤
        (kp * (1 + c₂) / 4) * dotProduct (x1 s) (x1 s) := by
      have h1 : dotProduct (x1 s) (H *ᵥ x1 s) ≤ ((1 + c₂) / 2) * dotProduct (x1 s) (x1 s) := by
        linarith [(abs_dotProduct_le (x1 s) (H *ᵥ x1 s)).2, hc₂_bound (x1 s)]
      calc
        (kp / 2) * dotProduct (x1 s) (H *ᵥ x1 s) ≤
            (kp / 2) * (((1 + c₂) / 2) * dotProduct (x1 s) (x1 s)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (kp * (1 + c₂) / 4) * dotProduct (x1 s) (x1 s) := by ring
    have hcr := mul_le_mul_of_nonneg_left (abs_dotProduct_le (x1 s) (x2 s)).2 hε_pos.le
    have hextra1 : 0 ≤ (1 / 2) * dotProduct (x1 s) (x1 s) :=
      mul_nonneg (by norm_num) (dotProduct_self_nonneg (x1 s))
    have hextra2 : 0 ≤ (kp * (1 + c₂) / 4) * dotProduct (x2 s) (x2 s) :=
      mul_nonneg (by positivity) (dotProduct_self_nonneg (x2 s))
    dsimp [V, μMax]
    calc
      (kp / 2) * dotProduct (x1 s) (H *ᵥ x1 s) + (1 / 2) * dotProduct (x2 s) (x2 s) +
          ε * dotProduct (x1 s) (x2 s) ≤
          (kp * (1 + c₂) / 4) * dotProduct (x1 s) (x1 s) + (1 / 2) * dotProduct (x2 s) (x2 s) +
            (ε / 2) * (dotProduct (x1 s) (x1 s) + dotProduct (x2 s) (x2 s)) := by linarith
      _ ≤ (kp * (1 + c₂) / 4 + 1 / 2 + ε / 2) *
          (dotProduct (x1 s) (x1 s) + dotProduct (x2 s) (x2 s)) := by linarith
  let γ : ℝ := min (ε * kp * c₁ / 2) (kv * c₁ / 2)
  have hγ_pos : 0 < γ := lt_min (by positivity) (by positivity)
  let α : ℝ := γ / μMax
  have hα_pos : 0 < α := div_pos hγ_pos hμMax_pos
  have hV'_le : ∀ s ≥ 0, V' s ≤ -α * V s := by
    intro s _
    have hu_eq : ∀ i, u s i = -kp * (H *ᵥ x1 s) i - kv * (H *ᵥ x2 s) i := fun i ↦ by
      dsimp [u, Matrix.mulVec, dotProduct]
      simp_rw [(fun j ↦ by ring : ∀ j, H i j * (kp * x1 s j + kv * x2 s j) =
        kp * (H i j * x1 s j) + kv * (H i j * x2 s j)), Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hx1u : dotProduct (x1 s) (u s) =
        -kp * dotProduct (x1 s) (H *ᵥ x1 s) - kv * dotProduct (x1 s) (H *ᵥ x2 s) := by
      simp only [dotProduct, hu_eq]
      simp_rw [(fun i ↦ by ring : ∀ i, x1 s i * (-kp * (H *ᵥ x1 s) i - kv * (H *ᵥ x2 s) i) =
        -kp * (x1 s i * (H *ᵥ x1 s) i) - kv * (x1 s i * (H *ᵥ x2 s) i)),
        Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hyoung : -kv * dotProduct (x1 s) (H *ᵥ x2 s) ≤
        (kp / 2) * dotProduct (x1 s) (H *ᵥ x1 s) +
          (kv ^ 2 * c₂ / (2 * kp * c₁)) * dotProduct (x2 s) (x2 s) := by
      let δ : ℝ := kp * c₁
      have hδ_pos : 0 < δ := mul_pos hkp hc₁_pos
      have hpt_le : ∀ i, -kv * (x1 s i * (H *ᵥ x2 s) i) ≤
          (δ / 2) * (x1 s i * x1 s i) + (kv ^ 2 / (2 * δ)) * ((H *ᵥ x2 s) i * (H *ᵥ x2 s) i) := by
        intro i
        have hsq : 0 ≤ (δ * x1 s i + kv * (H *ᵥ x2 s) i) ^ 2 := sq_nonneg _
        have h1 : (-kv * (x1 s i * (H *ᵥ x2 s) i)) * (2 * δ) ≤
            δ ^ 2 * (x1 s i * x1 s i) + kv ^ 2 * ((H *ᵥ x2 s) i * (H *ᵥ x2 s) i) := by linarith
        have h2 := (le_div_iff₀ (mul_pos zero_lt_two hδ_pos)).mpr h1
        have hrhs : (δ ^ 2 * (x1 s i * x1 s i) + kv ^ 2 * ((H *ᵥ x2 s) i * (H *ᵥ x2 s) i)) /
            (2 * δ) = (δ / 2) * (x1 s i * x1 s i) +
              (kv ^ 2 / (2 * δ)) * ((H *ᵥ x2 s) i * (H *ᵥ x2 s) i) := by
          field_simp [hδ_pos.ne']
        linarith
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt_le i
      simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_le
      have hH1 := mul_le_mul_of_nonneg_left (hc₁_bound (x1 s)) (show 0 ≤ kp / 2 by positivity)
      have hH2 := mul_le_mul_of_nonneg_left (hc₂_bound (x2 s))
        (show 0 ≤ kv ^ 2 / (2 * δ) by positivity)
      have hr1 : (δ / 2) * dotProduct (x1 s) (x1 s) =
          (kp / 2) * (c₁ * dotProduct (x1 s) (x1 s)) := by dsimp [δ]; ring
      have hr2 : (kv ^ 2 / (2 * δ)) * (c₂ * dotProduct (x2 s) (x2 s)) =
          (kv ^ 2 * c₂ / (2 * kp * c₁)) * dotProduct (x2 s) (x2 s) := by dsimp [δ]; ring
      change -kv * dotProduct (x1 s) (H *ᵥ x2 s) ≤
        (δ / 2) * dotProduct (x1 s) (x1 s) +
          (kv ^ 2 / (2 * δ)) * dotProduct (H *ᵥ x2 s) (H *ᵥ x2 s) at hsum_le
      linarith
    have hstep1 : V' s ≤ -(ε * kp * c₁ / 2) * dotProduct (x1 s) (x1 s) -
        (kv * c₁ / 2) * dotProduct (x2 s) (x2 s) := by
      have h1 := mul_le_mul_of_nonneg_left (hc₁_bound (x2 s)) hkv.le
      have hsum : dotProduct (x2 s) (x2 s) + dotProduct (x1 s) (u s) ≤
          -(kp / 2) * dotProduct (x1 s) (H *ᵥ x1 s) + M₂ * dotProduct (x2 s) (x2 s) := by
        rw [hx1u]; dsimp [M₂]; linarith
      have h2 := mul_le_mul_of_nonneg_left hsum hε_pos.le
      have h3 := mul_le_mul_of_nonneg_left (hc₁_bound (x1 s)) (show 0 ≤ ε * kp / 2 by positivity)
      have h4 := mul_le_mul_of_nonneg_right hε_kv (dotProduct_self_nonneg (x2 s))
      dsimp [V']
      linarith
    have hγ1 : γ ≤ ε * kp * c₁ / 2 := min_le_left _ _
    have hγ2 : γ ≤ kv * c₁ / 2 := min_le_right _ _
    have hstep2 : V' s ≤ -γ * (dotProduct (x1 s) (x1 s) + dotProduct (x2 s) (x2 s)) := by
      nlinarith [dotProduct_self_nonneg (x1 s), dotProduct_self_nonneg (x2 s)]
    have hup := mul_le_mul_of_nonneg_left (hV_upper s) hα_pos.le
    rw [← mul_assoc, div_mul_cancel₀ γ hμMax_pos.ne'] at hup
    linarith
  have hdecay := exp_decay_of_hasDerivAt_le_neg_mul hVDeriv hV'_le
  have hV0_nonneg : 0 ≤ V 0 := le_trans
    (mul_nonneg hμMin_pos.le (add_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _)))
    (hV_lower 0)
  let C : ℝ := V 0 / μMin
  have hnorm_decay :
      ∀ t ≥ 0, dotProduct (x1 t) (x1 t) + dotProduct (x2 t) (x2 t) ≤ C * Real.exp (-α * t) := by
    intro t ht; dsimp [C]
    rw [div_mul_eq_mul_div, le_div_iff₀ hμMin_pos, mul_comm]
    exact le_trans (hV_lower t) (hdecay t ht)
  have htend1 : Tendsto x1 atTop (nhds 0) := by
    rw [tendsto_pi_nhds]; intro i
    refine tendsto_zero_of_sq_le_exp_decay (C := C) hα_pos fun t ht ↦ ?_
    have hi : (x1 t i) ^ 2 ≤ dotProduct (x1 t) (x1 t) := by
      rw [sq]; exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x1 t j)) (Finset.mem_univ i)
    exact le_trans hi (le_trans (le_add_of_nonneg_right (dotProduct_self_nonneg _))
      (hnorm_decay t ht))
  have htend2 : Tendsto x2 atTop (nhds 0) := by
    rw [tendsto_pi_nhds]; intro i
    refine tendsto_zero_of_sq_le_exp_decay (C := C) hα_pos fun t ht ↦ ?_
    have hi : (x2 t i) ^ 2 ≤ dotProduct (x2 t) (x2 t) := by
      rw [sq]; exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x2 t j)) (Finset.mem_univ i)
    exact le_trans hi (le_trans (le_add_of_nonneg_left (dotProduct_self_nonneg _))
      (hnorm_decay t ht))
  exact ⟨C, div_nonneg hV0_nonneg hμMin_pos.le, α, hα_pos, hnorm_decay, htend1, htend2⟩

/-! ### Part 1: Second-order vehicle dynamics and reachability conflict -/

/-- Second-order longitudinal vehicle trajectory $(x, v, u)$ on $[0, T]$ satisfying $\dot{x} = v$,
$\dot{v} = u$, velocity bounds $0 \le v(t) \le v_{\max}$, and acceleration bounds
$u_{\min} \le u(t) \le u_{\max}$. -/
def IsConstrainedVehicleTrajectory (vMax uMin uMax T : ℝ) (x v u : ℝ → ℝ) : Prop :=
  0 ≤ T ∧
  (∀ t ∈ Set.Icc 0 T, HasDerivAt x (v t) t) ∧
  (∀ t ∈ Set.Icc 0 T, HasDerivAt v (u t) t) ∧
  (∀ t ∈ Set.Icc 0 T, 0 ≤ v t ∧ v t ≤ vMax) ∧
  (∀ t ∈ Set.Icc 0 T, uMin ≤ u t ∧ u t ≤ uMax)

/-- Definitional unfolding of `IsConstrainedVehicleTrajectory`. -/
theorem isConstrainedVehicleTrajectory_def (vMax uMin uMax T : ℝ) (x v u : ℝ → ℝ) :
    IsConstrainedVehicleTrajectory vMax uMin uMax T x v u ↔
      0 ≤ T ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (v t) t) ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivAt v (u t) t) ∧
      (∀ t ∈ Set.Icc 0 T, 0 ≤ v t ∧ v t ≤ vMax) ∧
      (∀ t ∈ Set.Icc 0 T, uMin ≤ u t ∧ u t ≤ uMax) := Iff.rfl

@[simp, grind =]
theorem isConstrainedVehicleTrajectory_iff (vMax uMin uMax T : ℝ) (x v u : ℝ → ℝ) :
    IsConstrainedVehicleTrajectory vMax uMin uMax T x v u ↔
      0 ≤ T ∧ (∀ t ∈ Set.Icc 0 T, HasDerivAt x (v t) t) ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivAt v (u t) t) ∧
      (∀ t ∈ Set.Icc 0 T, 0 ≤ v t ∧ v t ≤ vMax) ∧
      (∀ t ∈ Set.Icc 0 T, uMin ≤ u t ∧ u t ≤ uMax) := Iff.rfl

/-- Critical minimum traversal-time bound $L_{\mathrm{CFZ}} / v_{\max} + v_{\max} / (2 u_{\max})$
for traversing a car-following zone of length $L_{\mathrm{CFZ}}$ from rest under maximum velocity
$v_{\max}$ and maximum acceleration $u_{\max}$. -/
noncomputable def reachabilityThreshold (lCFZ vMax uMax : ℝ) : ℝ :=
  lCFZ / vMax + vMax / (2 * uMax)

/-- Definitional unfolding of `reachabilityThreshold`. -/
theorem reachabilityThreshold_def (lCFZ vMax uMax : ℝ) :
    reachabilityThreshold lCFZ vMax uMax = lCFZ / vMax + vMax / (2 * uMax) := rfl

@[simp, grind =]
theorem reachabilityThreshold_zero_dist (vMax uMax : ℝ) :
    reachabilityThreshold 0 vMax uMax = vMax / (2 * uMax) := by simp [reachabilityThreshold]

/-- Reachability conflict condition comparing a preceding vehicle's remaining stop-line time
$L_{\mathrm{prec}} / v_{\mathrm{p}}$ against `reachabilityThreshold lCFZ vMax uMax`. -/
def HasReachabilityConflict (lPrec vP lCFZ vMax uMax : ℝ) : Prop :=
  lPrec / vP < reachabilityThreshold lCFZ vMax uMax

/-- Definitional unfolding of `HasReachabilityConflict`. -/
theorem hasReachabilityConflict_def (lPrec vP lCFZ vMax uMax : ℝ) :
    HasReachabilityConflict lPrec vP lCFZ vMax uMax ↔
      lPrec / vP < reachabilityThreshold lCFZ vMax uMax := Iff.rfl

@[simp, grind =]
theorem hasReachabilityConflict_iff (lPrec vP lCFZ vMax uMax : ℝ) :
    HasReachabilityConflict lPrec vP lCFZ vMax uMax ↔
      lPrec / vP < reachabilityThreshold lCFZ vMax uMax := Iff.rfl

/-- Pointwise velocity envelope for a constrained second-order vehicle trajectory: at every
$t \in [0, T]$, the velocity satisfies $v(t) \le \min(v(0) + u_{\max} t, v_{\max})$. -/
theorem velocity_le_min_of_isConstrainedVehicleTrajectory
    {vMax uMin uMax T : ℝ} {x v u : ℝ → ℝ}
    (hTraj : IsConstrainedVehicleTrajectory vMax uMin uMax T x v u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    v t ≤ min (v 0 + uMax * t) vMax := by
  rcases hTraj with ⟨_, _, hvDeriv, hvBounds, huBounds⟩
  refine le_min ?_ (hvBounds t ht).2
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1, le_trans hs.2 ht.2⟩
  have hlin : ∀ s ∈ Set.Icc 0 t, HasDerivAt (fun r ↦ uMax * r) uMax s := fun s _ ↦ by
    simpa using (hasDerivAt_id' s).const_mul uMax
  have hstep := sub_le_of_hasDerivAt_le ht.1 (fun s hs ↦ hvDeriv s (hsub hs)) hlin
    (fun s hs ↦ (huBounds s (hsub hs)).2)
  linarith

/-- General initial-velocity traversal-time lower bound: for any constrained trajectory on $[0, T]$
traversing distance $x(T) - x(0) = L_{\mathrm{CFZ}}$ with
$(v_{\max}^2 - v(0)^2) / (2 u_{\max}) \le L_{\mathrm{CFZ}}$, the horizon $T$ satisfies
$L_{\mathrm{CFZ}} / v_{\max} + (v_{\max} - v(0))^2 / (2 v_{\max} u_{\max}) \le T$. -/
theorem general_init_vel_traversal_time_le
    {lCFZ vMax uMin uMax T : ℝ} {x v u : ℝ → ℝ}
    (hvMax : 0 < vMax) (huMax : 0 < uMax)
    (hlCFZ : (vMax ^ 2 - v 0 ^ 2) / (2 * uMax) ≤ lCFZ)
    (hTraj : IsConstrainedVehicleTrajectory vMax uMin uMax T x v u)
    (hxT : x T - x 0 = lCFZ) :
    lCFZ / vMax + (vMax - v 0) ^ 2 / (2 * vMax * uMax) ≤ T := by
  have hEnv := fun t ht ↦ velocity_le_min_of_isConstrainedVehicleTrajectory hTraj (t := t) ht
  rcases hTraj with ⟨hT, hxDeriv, _, hvBounds, _⟩
  have hv0_nonneg : 0 ≤ v 0 := (hvBounds 0 ⟨le_rfl, hT⟩).1
  have hv0_le : v 0 ≤ vMax := (hvBounds 0 ⟨le_rfl, hT⟩).2
  let t1 : ℝ := (vMax - v 0) / uMax
  have ht1_nonneg : 0 ≤ t1 := div_nonneg (sub_nonneg.mpr hv0_le) huMax.le
  let q : ℝ → ℝ := fun s ↦ v 0 * s + (1 / 2) * uMax * s ^ 2
  have hqDeriv : ∀ s : ℝ, HasDerivAt q (v 0 + uMax * s) s := fun s ↦ by
    have h1 : HasDerivAt (fun r ↦ v 0 * r) (v 0) s := by
      simpa using (hasDerivAt_id' s).const_mul (v 0)
    have h2 : HasDerivAt (fun r ↦ (1 / 2) * uMax * r ^ 2) (uMax * s) s :=
      (((hasDerivAt_pow 2 s).const_mul ((1 / 2) * uMax))).congr_deriv (by ring)
    exact h1.fun_add h2
  have hqt1 : q t1 - q 0 = (vMax ^ 2 - v 0 ^ 2) / (2 * uMax) := by
    dsimp [q, t1]; field_simp [huMax.ne']; ring
  rcases le_or_gt T t1 with hTt1 | ht1T
  · have hx_le_qT : x T - x 0 ≤ q T - q 0 :=
      sub_le_of_hasDerivAt_le hT hxDeriv (fun s _ ↦ hqDeriv s)
        (fun s hs ↦ le_trans (hEnv s hs) (min_le_left _ _))
    have hqT_le_qt1 : q T - q 0 ≤ q t1 - q 0 := by
      dsimp [q]
      have hdiff : 0 ≤ (t1 - T) * (v 0 + (1 / 2) * uMax * (t1 + T)) :=
        mul_nonneg (sub_nonneg.mpr hTt1) (by have := add_nonneg ht1_nonneg hT; positivity)
      nlinarith
    have hlCFZ_eq : lCFZ = (vMax ^ 2 - v 0 ^ 2) / (2 * uMax) := by
      linarith [hxT, hx_le_qT, hqT_le_qt1, hqt1, hlCFZ]
    have hT_eq : T = t1 := by
      by_contra hne
      have hlt : T < t1 := lt_of_le_of_ne hTt1 hne
      have hstrict : q T - q 0 < q t1 - q 0 := by
        dsimp [q]
        have hpos : 0 < (t1 - T) * (v 0 + (1 / 2) * uMax * (t1 + T)) :=
          mul_pos (sub_pos.mpr hlt) (by
            have : 0 < (1 / 2) * uMax * (t1 + T) := mul_pos (by positivity) (by linarith)
            linarith)
        nlinarith
      linarith [hxT, hx_le_qT, hstrict, hqt1, hlCFZ]
    rw [hlCFZ_eq, hT_eq]
    have hEq : (vMax ^ 2 - v 0 ^ 2) / (2 * uMax) / vMax + (vMax - v 0) ^ 2 / (2 * vMax * uMax) =
        (vMax - v 0) / uMax := by field_simp [hvMax.ne', huMax.ne']; ring
    exact hEq.le
  · have hsub1 : Set.Icc 0 t1 ⊆ Set.Icc 0 T := fun s hs ↦ ⟨hs.1, le_trans hs.2 ht1T.le⟩
    have hx1 : x t1 - x 0 ≤ q t1 - q 0 :=
      sub_le_of_hasDerivAt_le ht1_nonneg (fun s hs ↦ hxDeriv s (hsub1 hs))
        (fun s _ ↦ hqDeriv s) (fun s hs ↦ le_trans (hEnv s (hsub1 hs)) (min_le_left _ _))
    have hsub2 : Set.Icc t1 T ⊆ Set.Icc 0 T := fun s hs ↦ ⟨le_trans ht1_nonneg hs.1, hs.2⟩
    have hx2 : x T - x t1 ≤ vMax * T - vMax * t1 :=
      sub_le_of_hasDerivAt_le ht1T.le (fun s hs ↦ hxDeriv s (hsub2 hs))
        (fun s _ ↦ by simpa using (hasDerivAt_id' s).const_mul vMax)
        (fun s hs ↦ (hvBounds s (hsub2 hs)).2)
    have htotal : lCFZ ≤ (vMax ^ 2 - v 0 ^ 2) / (2 * uMax) + (vMax * T - vMax * t1) := by
      linarith [hxT, hx1, hx2, hqt1]
    have halg : (vMax ^ 2 - v 0 ^ 2) / (2 * uMax) + (vMax * T - vMax * t1) =
        vMax * T - (vMax - v 0) ^ 2 / (2 * uMax) := by dsimp [t1]; field_simp [huMax.ne']; ring
    rw [halg] at htotal
    have hdiv := (div_le_iff₀ hvMax).mpr (show lCFZ + (vMax - v 0) ^ 2 / (2 * uMax) ≤ T * vMax by
      linarith)
    have hsplit : (lCFZ + (vMax - v 0) ^ 2 / (2 * uMax)) / vMax =
        lCFZ / vMax + (vMax - v 0) ^ 2 / (2 * vMax * uMax) := by
      field_simp [hvMax.ne', huMax.ne']
    linarith

/-- Minimum traversal-time lower bound from rest: any constrained trajectory starting with
$v(0) = 0$ and traversing $x(T) - x(0) = L_{\mathrm{CFZ}} \ge v_{\max}^2 / (2 u_{\max})$ requires
at least `reachabilityThreshold lCFZ vMax uMax` time. -/
theorem reachabilityThreshold_le_traversal_time
    {lCFZ vMax uMin uMax T : ℝ} {x v u : ℝ → ℝ}
    (hvMax : 0 < vMax) (huMax : 0 < uMax)
    (hlCFZ : vMax ^ 2 / (2 * uMax) ≤ lCFZ)
    (hTraj : IsConstrainedVehicleTrajectory vMax uMin uMax T x v u)
    (hv0 : v 0 = 0) (hxT : x T - x 0 = lCFZ) :
    reachabilityThreshold lCFZ vMax uMax ≤ T := by
  have hlCFZ' : (vMax ^ 2 - v 0 ^ 2) / (2 * uMax) ≤ lCFZ := by simpa [hv0] using hlCFZ
  have hgen := general_init_vel_traversal_time_le hvMax huMax hlCFZ' hTraj hxT
  rw [hv0, sub_zero, reachabilityThreshold] at *
  have hEq : vMax ^ 2 / (2 * vMax * uMax) = vMax / (2 * uMax) := by
    field_simp [hvMax.ne', huMax.ne']
  linarith

/-- Explicit bang-cruise velocity trajectory starting from rest: zero for $t \le 0$ and
$\min(u_{\max} t, v_{\max})$ for $t > 0$. -/
noncomputable def bangCruiseVelocity (vMax uMax t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else min (uMax * t) vMax

/-- Definitional unfolding of `bangCruiseVelocity`. -/
theorem bangCruiseVelocity_def (vMax uMax t : ℝ) :
    bangCruiseVelocity vMax uMax t = if t ≤ 0 then 0 else min (uMax * t) vMax := rfl

@[simp, grind =]
theorem bangCruiseVelocity_of_nonpos {vMax uMax t : ℝ} (ht : t ≤ 0) :
    bangCruiseVelocity vMax uMax t = 0 := by simp [bangCruiseVelocity, ht]

/-- Bounds on `bangCruiseVelocity` for $t \ge 0$ when $v_{\max} \ge 0$ and $u_{\max} \ge 0$. -/
theorem bangCruiseVelocity_bounds {vMax uMax t : ℝ}
    (hvMax : 0 ≤ vMax) (huMax : 0 ≤ uMax) (ht : 0 ≤ t) :
    0 ≤ bangCruiseVelocity vMax uMax t ∧
      bangCruiseVelocity vMax uMax t ≤ min (uMax * t) vMax := by
  unfold bangCruiseVelocity
  split_ifs with hle
  · have ht0 : t = 0 := le_antisymm hle ht
    subst ht0; simp [hvMax]
  · exact ⟨le_min (mul_nonneg huMax ht) hvMax, le_rfl⟩

/-- Explicit $C^1$ bang-cruise position trajectory starting at zero: quadratic acceleration phase
on $[0, v_{\max} / u_{\max}]$ followed by constant-speed cruise at $v_{\max}$. -/
noncomputable def bangCruisePosition (vMax uMax t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ vMax / uMax then (1 / 2) * uMax * t ^ 2
  else vMax * t - vMax ^ 2 / (2 * uMax)

/-- Definitional unfolding of `bangCruisePosition`. -/
theorem bangCruisePosition_def (vMax uMax t : ℝ) :
    bangCruisePosition vMax uMax t =
      if t ≤ 0 then 0
      else if t ≤ vMax / uMax then (1 / 2) * uMax * t ^ 2
      else vMax * t - vMax ^ 2 / (2 * uMax) := rfl

@[simp, grind =]
theorem bangCruisePosition_zero (vMax uMax : ℝ) :
    bangCruisePosition vMax uMax 0 = 0 := by simp [bangCruisePosition]

/-- The bang-cruise position trajectory is everywhere differentiable with derivative
`bangCruiseVelocity vMax uMax t` whenever $0 < v_{\max}$ and $0 < u_{\max}$. -/
theorem hasDerivAt_bangCruisePosition {vMax uMax : ℝ}
    (hvMax : 0 < vMax) (huMax : 0 < uMax) (t : ℝ) :
    HasDerivAt (bangCruisePosition vMax uMax) (bangCruiseVelocity vMax uMax t) t := by
  have ht1_pos : 0 < vMax / uMax := div_pos hvMax huMax
  have hquad : ∀ s : ℝ, HasDerivAt (fun r ↦ (1 / 2) * uMax * r ^ 2) (uMax * s) s := fun s ↦
    (((hasDerivAt_pow 2 s).const_mul ((1 / 2) * uMax))).congr_deriv (by ring)
  have hlin : ∀ s : ℝ, HasDerivAt (fun r ↦ vMax * r - vMax ^ 2 / (2 * uMax)) vMax s := fun s ↦ by
    simpa using ((hasDerivAt_id' s).const_mul vMax).sub_const (vMax ^ 2 / (2 * uMax))
  have hmatch_t1 :
      (1 / 2) * uMax * (vMax / uMax) ^ 2 = vMax * (vMax / uMax) - vMax ^ 2 / (2 * uMax) := by
    field_simp [huMax.ne']; ring
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · rw [show bangCruiseVelocity vMax uMax t = 0 by simp [bangCruiseVelocity, ht_neg.le]]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht_neg] with s hs
    simp [bangCruisePosition, hs.le]
  · rw [show bangCruiseVelocity vMax uMax 0 = 0 by simp [bangCruiseVelocity],
      ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
        (fun s hs ↦ by simp [bangCruisePosition, Set.mem_Iic.mp hs]) (by simp [bangCruisePosition])
    · have h0 : HasDerivWithinAt (fun r ↦ (1 / 2) * uMax * r ^ 2) 0 (Set.Ici 0) 0 := by
        simpa using (hquad 0).hasDerivWithinAt
      refine h0.congr_of_eventuallyEq ?_ (by simp [bangCruisePosition])
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht1_pos)] with s hs0 hs1
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hs0) with rfl | hs_pos
      · simp [bangCruisePosition]
      · simp only [bangCruisePosition, not_le.mpr hs_pos, hs1.le, ↓reduceIte]
  · rcases lt_trichotomy t (vMax / uMax) with ht_lt | rfl | ht_gt
    · have huMax_lt : uMax * t < vMax := by linarith [(lt_div_iff₀ huMax).mp ht_lt]
      rw [show bangCruiseVelocity vMax uMax t = uMax * t by
        simp [bangCruiseVelocity, not_le.mpr ht_pos, min_eq_left huMax_lt.le]]
      refine (hquad t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht_pos ht_lt] with s hs
      simp only [bangCruisePosition, not_le.mpr hs.1, hs.2.le, ↓reduceIte]
    · have huMax_eq : uMax * (vMax / uMax) = vMax := mul_div_cancel₀ vMax huMax.ne'
      rw [show bangCruiseVelocity vMax uMax (vMax / uMax) = vMax by
        simp [bangCruiseVelocity, not_le.mpr ht1_pos, huMax_eq],
        ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := vMax / uMax)]
      refine HasDerivWithinAt.union ?_ ?_
      · have hleft : HasDerivWithinAt (fun r ↦ (1 / 2) * uMax * r ^ 2) vMax
            (Set.Iic (vMax / uMax)) (vMax / uMax) := by
          simpa [huMax_eq] using (hquad (vMax / uMax)).hasDerivWithinAt
        refine hleft.congr_of_eventuallyEq ?_
          (by simp only [bangCruisePosition, not_le.mpr ht1_pos, le_refl, ↓reduceIte])
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds ht1_pos)]
          with s hs_le hs_pos
        simp only [bangCruisePosition, not_le.mpr hs_pos, Set.mem_Iic.mp hs_le, ↓reduceIte]
      · have hpt : bangCruisePosition vMax uMax (vMax / uMax) =
            vMax * (vMax / uMax) - vMax ^ 2 / (2 * uMax) := by
          simp only [bangCruisePosition, not_le.mpr ht1_pos, le_refl, ↓reduceIte]; exact hmatch_t1
        refine (hlin (vMax / uMax)).hasDerivWithinAt.congr (fun s hs ↦ ?_) hpt
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with rfl | hs_gt
        · exact hpt
        · simp only [bangCruisePosition, not_le.mpr (lt_trans ht1_pos hs_gt),
            not_le.mpr hs_gt, ↓reduceIte]
    · have huMax_gt : vMax < uMax * t := by linarith [(div_lt_iff₀ huMax).mp ht_gt]
      rw [show bangCruiseVelocity vMax uMax t = vMax by
        simp [bangCruiseVelocity, not_le.mpr ht_pos, min_eq_right huMax_gt.le]]
      refine (hlin t).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds ht_gt] with s hs
      simp only [bangCruisePosition, not_le.mpr (lt_trans ht1_pos hs), not_le.mpr hs, ↓reduceIte]

/-- Sharpness of `reachabilityThreshold`: when $v_{\max}^2 / (2 u_{\max}) \le L_{\mathrm{CFZ}}$,
the bang-cruise trajectory traverses exact distance $L_{\mathrm{CFZ}}$ in time
`reachabilityThreshold lCFZ vMax uMax`. -/
theorem bangCruisePosition_reachabilityThreshold_sub_zero
    {lCFZ vMax uMax : ℝ} (hvMax : 0 < vMax) (huMax : 0 < uMax)
    (hlCFZ : vMax ^ 2 / (2 * uMax) ≤ lCFZ) :
    bangCruisePosition vMax uMax (reachabilityThreshold lCFZ vMax uMax) -
      bangCruisePosition vMax uMax 0 = lCFZ := by
  rw [bangCruisePosition_zero, sub_zero]
  have hT_ge : vMax / uMax ≤ reachabilityThreshold lCFZ vMax uMax := by
    rw [reachabilityThreshold]
    have hdiv : vMax / (2 * uMax) ≤ lCFZ / vMax := by
      rw [div_le_div_iff₀ (by positivity) hvMax]
      nlinarith [(div_le_iff₀ (show 0 < 2 * uMax by positivity)).mp hlCFZ]
    have hhalf : vMax / uMax = vMax / (2 * uMax) + vMax / (2 * uMax) := by
      field_simp [huMax.ne']; ring
    linarith
  have hT_pos : 0 < reachabilityThreshold lCFZ vMax uMax :=
    lt_of_lt_of_le (div_pos hvMax huMax) hT_ge
  unfold bangCruisePosition
  simp only [not_le.mpr hT_pos, ↓reduceIte]
  split_ifs with hle
  · have hT_eq : reachabilityThreshold lCFZ vMax uMax = vMax / uMax := le_antisymm hle hT_ge
    rw [hT_eq]
    rw [reachabilityThreshold] at hT_eq
    have hlCFZ_eq : lCFZ = vMax ^ 2 / (2 * uMax) := by
      field_simp [hvMax.ne', huMax.ne'] at hT_eq ⊢; linarith
    rw [hlCFZ_eq]
    field_simp [huMax.ne']
  · rw [reachabilityThreshold]
    field_simp [hvMax.ne', huMax.ne']
    ring

/-- Catch-up impossibility under `HasReachabilityConflict`: for any constrained vehicle trajectory
starting from rest and traversing $L_{\mathrm{CFZ}} \ge v_{\max}^2 / (2 u_{\max})$ in time $T$, a
preceding vehicle at nonnegative stop-line distance $L_{\mathrm{prec}}$ moving at speed
$v_{\mathrm{p}} > 0$ reaches the stop line at nonnegative time
$L_{\mathrm{prec}} / v_{\mathrm{p}} < T$ (equivalently $L_{\mathrm{prec}} < v_{\mathrm{p}} T$). -/
theorem lt_traversal_time_of_hasReachabilityConflict
    {lPrec vP lCFZ vMax uMin uMax T : ℝ} {x v u : ℝ → ℝ}
    (hvP : 0 < vP) (hlPrec : 0 ≤ lPrec) (hvMax : 0 < vMax) (huMax : 0 < uMax)
    (hlCFZ : vMax ^ 2 / (2 * uMax) ≤ lCFZ)
    (hConflict : HasReachabilityConflict lPrec vP lCFZ vMax uMax)
    (hTraj : IsConstrainedVehicleTrajectory vMax uMin uMax T x v u)
    (hv0 : v 0 = 0) (hxT : x T - x 0 = lCFZ) :
    0 ≤ lPrec / vP ∧ lPrec / vP < T ∧ lPrec < vP * T := by
  have hlt : lPrec / vP < T := lt_of_lt_of_le hConflict
    (reachabilityThreshold_le_traversal_time hvMax huMax hlCFZ hTraj hv0 hxT)
  exact ⟨div_nonneg hlPrec hvP.le, hlt, by linarith [(div_lt_iff₀ hvP).mp hlt]⟩

/-- Evaluation of `reachabilityThreshold` and `HasReachabilityConflict` at the benchmark parameters
$L_{\mathrm{CFZ}} = 500$, $v_{\max} = 15$, $u_{\max} = 5$, and $v_{\mathrm{p}} = 10$. -/
theorem reachabilityThreshold_benchmark (lPrec : ℝ) :
    reachabilityThreshold 500 15 5 = 209 / 6 ∧
      (HasReachabilityConflict lPrec 10 500 15 5 ↔ lPrec < 1045 / 3) := by
  refine ⟨by norm_num [reachabilityThreshold], ?_⟩
  rw [hasReachabilityConflict_iff, reachabilityThreshold]
  constructor <;> intro h <;> linarith

/-! ### Part 2: Stage 1 linear feedback controller -/

/-- Longitudinal position deviation $\delta_{\mathrm{p}} = x - x^r$ from the target coordinate. -/
def stageOnePosDev (x xRef : ℝ) : ℝ := x - xRef

/-- Definitional unfolding of `stageOnePosDev`. -/
theorem stageOnePosDev_def (x xRef : ℝ) : stageOnePosDev x xRef = x - xRef := rfl

@[simp, grind =]
theorem stageOnePosDev_self (x : ℝ) : stageOnePosDev x x = 0 := sub_self x

/-- Longitudinal velocity deviation $\delta_{\mathrm{v}} = v - v_{\mathrm{p}}$ from the designed
platoon speed $v_{\mathrm{p}}$. -/
def stageOneVelDev (v vP : ℝ) : ℝ := v - vP

/-- Definitional unfolding of `stageOneVelDev`. -/
theorem stageOneVelDev_def (v vP : ℝ) : stageOneVelDev v vP = v - vP := rfl

@[simp, grind =]
theorem stageOneVelDev_self (v : ℝ) : stageOneVelDev v v = 0 := sub_self v

/-- Linear proportional-derivative feedback law
$u = -k_p (x - x^r) - k_v (v - v_{\mathrm{p}})$ for Stage 1 formation tracking. -/
def stageOneFeedback (kp kv x xRef v vP : ℝ) : ℝ :=
  -kp * stageOnePosDev x xRef - kv * stageOneVelDev v vP

/-- Definitional unfolding of `stageOneFeedback`. -/
theorem stageOneFeedback_def (kp kv x xRef v vP : ℝ) :
    stageOneFeedback kp kv x xRef v vP =
      -kp * stageOnePosDev x xRef - kv * stageOneVelDev v vP := rfl

@[simp, grind =]
theorem stageOneFeedback_equilibrium (kp kv xRef vP : ℝ) :
    stageOneFeedback kp kv xRef xRef vP vP = 0 := by simp [stageOneFeedback]

/-- Quadratic mechanical energy
$\frac{1}{2} k_p \delta_{\mathrm{p}}^2 + \frac{1}{2} \delta_{\mathrm{v}}^2$ associated with the
Stage 1 tracking error. -/
noncomputable def stageOneEnergy (kp x xRef v vP : ℝ) : ℝ :=
  (kp / 2) * (stageOnePosDev x xRef) ^ 2 + (1 / 2) * (stageOneVelDev v vP) ^ 2

/-- Definitional unfolding of `stageOneEnergy`. -/
theorem stageOneEnergy_def (kp x xRef v vP : ℝ) :
    stageOneEnergy kp x xRef v vP =
      (kp / 2) * (stageOnePosDev x xRef) ^ 2 + (1 / 2) * (stageOneVelDev v vP) ^ 2 := rfl

@[simp, grind =]
theorem stageOneEnergy_equilibrium (kp xRef vP : ℝ) :
    stageOneEnergy kp xRef xRef vP vP = 0 := by simp [stageOneEnergy]

/-- Along any Stage 1 closed-loop trajectory with $\dot{x}(t) = v(t)$,
$\dot{x}^r(t) = v_{\mathrm{p}}$, and
$\dot{v}(t) = \mathrm{stageOneFeedback}(k_p, k_v, x(t), x^r(t), v(t), v_{\mathrm{p}})$, the time
derivative of `stageOneEnergy` equals $-k_v (v(t) - v_{\mathrm{p}})^2$. -/
theorem hasDerivAt_stageOneEnergy {kp kv vP : ℝ} {x xRef v : ℝ → ℝ} {t : ℝ}
    (hx : HasDerivAt x (v t) t) (hxRef : HasDerivAt xRef vP t)
    (hv : HasDerivAt v (stageOneFeedback kp kv (x t) (xRef t) (v t) vP) t) :
    HasDerivAt (fun s ↦ stageOneEnergy kp (x s) (xRef s) (v s) vP)
      (-kv * (stageOneVelDev (v t) vP) ^ 2) t := by
  have hep : HasDerivAt (fun s ↦ stageOnePosDev (x s) (xRef s)) (stageOneVelDev (v t) vP) t :=
    hx.fun_sub hxRef
  have hev : HasDerivAt (fun s ↦ stageOneVelDev (v s) vP)
      (stageOneFeedback kp kv (x t) (xRef t) (v t) vP) t := hv.sub_const vP
  have h1 := (hep.fun_pow 2).const_mul (kp / 2)
  have h2 := (hev.fun_pow 2).const_mul (1 / 2)
  exact (h1.fun_add h2).congr_deriv (by dsimp [stageOneFeedback]; norm_num; ring)

/-- Nonpositivity of the Stage 1 Lyapunov energy derivative for $k_v \ge 0$. -/
theorem stageOneEnergy_deriv_nonpos {kv v vP : ℝ} (hkv : 0 ≤ kv) :
    -kv * (stageOneVelDev v vP) ^ 2 ≤ 0 := by
  linarith [mul_nonneg hkv (sq_nonneg (stageOneVelDev v vP))]

/-- Exponential decay of the Stage 1 closed-loop tracking errors when $0 < k_p$ and $0 < k_v$. -/
theorem stageOne_closed_loop_exponential_decay {kp kv vP : ℝ} {x xRef v : ℝ → ℝ}
    (hkp : 0 < kp) (hkv : 0 < kv)
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hxRef : ∀ t, HasDerivAt xRef vP t)
    (hv : ∀ t, HasDerivAt v (stageOneFeedback kp kv (x t) (xRef t) (v t) vP) t) :
    ∃ C ≥ 0, ∃ α > 0, ∀ t ≥ 0,
      (stageOnePosDev (x t) (xRef t)) ^ 2 + (stageOneVelDev (v t) vP) ^ 2 ≤
        C * Real.exp (-α * t) := by
  let x1 : ℝ → Fin 1 → ℝ := fun s _ ↦ stageOnePosDev (x s) (xRef s)
  let x2 : ℝ → Fin 1 → ℝ := fun s _ ↦ stageOneVelDev (v s) vP
  have hx1' : ∀ t i, HasDerivAt (fun s ↦ x1 s i) (x2 t i) t := fun t _ ↦ (hx t).fun_sub (hxRef t)
  have hx2' : ∀ t i, HasDerivAt (fun s ↦ x2 s i)
      (-(∑ j : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℝ) i j * (kp * x1 t j + kv * x2 t j))) t := by
    intro t i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    refine ((hv t).sub_const vP).congr_deriv ?_
    simp only [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, x1, x2, stageOneFeedback]
    ring
  obtain ⟨C, hC, α, hα, hdec, _, _⟩ :=
    posDef_second_order_exp_decay Matrix.PosDef.one hkp hkv hx1' hx2'
  exact ⟨C, hC, α, hα, fun t ht ↦ by simpa [dotProduct, x1, x2, sq] using hdec t ht⟩

/-! ### Part 3: Stage 2 virtual-platoon PLF controller, Laplacian equivalence, and stability -/

/-- Communication Laplacian matrix $L$ associated with a directed or undirected adjacency weight
matrix $A$: $L_{ii} = \sum_m A_{im}$ and $L_{ij} = -A_{ij}$ for $i \ne j$. -/
def commLaplacian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ m, A i m else -A i j

/-- Definitional unfolding of `commLaplacian`. -/
theorem commLaplacian_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    commLaplacian A = Matrix.of fun i j ↦ if i = j then ∑ m, A i m else -A i j := rfl

/-- Entrywise evaluation of `commLaplacian`. -/
theorem commLaplacian_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    commLaplacian A i j = if i = j then ∑ m, A i m else -A i j := rfl

/-- Row sum of `commLaplacian A` equals the self-loop weight $A_{ii}$. -/
theorem sum_commLaplacian_row_eq_diag {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∑ j, commLaplacian A i j = A i i := by
  simp only [commLaplacian_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrest : ∑ j ∈ Finset.univ.erase i, (if i = j then ∑ m, A i m else -A i j) =
      -∑ j ∈ Finset.univ.erase i, A i j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp only [(Finset.ne_of_mem_erase hj).symm, ↓reduceIte]
  rw [hrest, ← Finset.add_sum_erase Finset.univ (fun m ↦ A i m) (Finset.mem_univ i)]
  ring

/-- Row-sum-zero property of `commLaplacian A` when $A$ has zero diagonal. -/
@[simp, grind =]
theorem sum_commLaplacian_row {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N)
    (hDiag : A i i = 0) :
    ∑ j, commLaplacian A i j = 0 := by
  rw [sum_commLaplacian_row_eq_diag, hDiag]

/-- For any simple graph $G$ on `Fin N`, the communication Laplacian of its real adjacency matrix
agrees with `SimpleGraph.lapMatrix`. -/
theorem commLaplacian_adjMatrix_eq_lapMatrix {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    commLaplacian (G.adjMatrix ℝ) = G.lapMatrix ℝ := by
  ext i j
  rcases eq_or_ne i j with rfl | hne
  · simp [commLaplacian_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply, SimpleGraph.degree_eq_sum_if_adj]
  · simp [commLaplacian_apply, hne, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]

/-- Pairwise car-following spacing error
$\delta_{\mathrm{p}}^{(i,j)} = p_j - p_i - d_{\mathrm{f}} (d_j - d_i)$ between vehicle $i$
(position $p_i$, tree depth $d_i$) and reference or neighbor $j$ (position $p_j$, depth $d_j$). -/
def platoonPairPosErr (dFollow pi pj di dj : ℝ) : ℝ :=
  pj - pi - dFollow * (dj - di)

/-- Definitional unfolding of `platoonPairPosErr`. -/
theorem platoonPairPosErr_def (dFollow pi pj di dj : ℝ) :
    platoonPairPosErr dFollow pi pj di dj = pj - pi - dFollow * (dj - di) := rfl

@[simp, grind =]
theorem platoonPairPosErr_self (dFollow p d : ℝ) :
    platoonPairPosErr dFollow p p d d = 0 := by simp [platoonPairPosErr]

/-- Pairwise car-following velocity error $\delta_{\mathrm{v}}^{(i,j)} = v_i - v_j$. -/
def platoonPairVelErr (vi vj : ℝ) : ℝ := vi - vj

/-- Definitional unfolding of `platoonPairVelErr`. -/
theorem platoonPairVelErr_def (vi vj : ℝ) : platoonPairVelErr vi vj = vi - vj := rfl

@[simp, grind =]
theorem platoonPairVelErr_self (v : ℝ) : platoonPairVelErr v v = 0 := sub_self v

/-- Distributed predecessor--leader following feedback control input for vehicle $i$, summing
weighted neighbor spacing and velocity errors together with virtual-leader pinning weight $q_i$. -/
def platoonDistributedControl {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (q : Fin N → ℝ)
    (kp kv dFollow p0 vP d0 : ℝ) (p v d : Fin N → ℝ) (i : Fin N) : ℝ :=
  -kp * ((∑ j, A i j * platoonPairPosErr dFollow (p i) (p j) (d i) (d j)) +
      q i * platoonPairPosErr dFollow (p i) p0 (d i) d0) -
    kv * ((∑ j, A i j * platoonPairVelErr (v i) (v j)) +
      q i * platoonPairVelErr (v i) vP)

/-- Definitional unfolding of `platoonDistributedControl`. -/
theorem platoonDistributedControl_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (q : Fin N → ℝ)
    (kp kv dFollow p0 vP d0 : ℝ) (p v d : Fin N → ℝ) (i : Fin N) :
    platoonDistributedControl A q kp kv dFollow p0 vP d0 p v d i =
      -kp * ((∑ j, A i j * platoonPairPosErr dFollow (p i) (p j) (d i) (d j)) +
          q i * platoonPairPosErr dFollow (p i) p0 (d i) d0) -
        kv * ((∑ j, A i j * platoonPairVelErr (v i) (v j)) +
          q i * platoonPairVelErr (v i) vP) := rfl

/-- Leader-referenced car-following position error state
$\bar{x}_{i,1} = p_0 - p_i - D_{\mathrm{des}} (d_0 - d_i)$. -/
def platoonStatePosErr (dDes p0 d0 pi di : ℝ) : ℝ :=
  p0 - pi - dDes * (d0 - di)

/-- Definitional unfolding of `platoonStatePosErr`. -/
theorem platoonStatePosErr_def (dDes p0 d0 pi di : ℝ) :
    platoonStatePosErr dDes p0 d0 pi di = p0 - pi - dDes * (d0 - di) := rfl

@[simp, grind =]
theorem platoonStatePosErr_leader (dDes p0 d0 : ℝ) :
    platoonStatePosErr dDes p0 d0 p0 d0 = 0 := by simp [platoonStatePosErr]

/-- Leader-referenced car-following velocity error state $\bar{x}_{i,2} = v_i - v_{\mathrm{p}}$. -/
def platoonStateVelErr (vi vP : ℝ) : ℝ := vi - vP

/-- Definitional unfolding of `platoonStateVelErr`. -/
theorem platoonStateVelErr_def (vi vP : ℝ) : platoonStateVelErr vi vP = vi - vP := rfl

@[simp, grind =]
theorem platoonStateVelErr_leader (vP : ℝ) : platoonStateVelErr vP vP = 0 := sub_self vP

/-- Laplacian-pinned linear feedback control law
$\bar{u}_i = -\sum_j (L_{ij} + Q_{ij}) (k_p \bar{x}_{j,1} + k_v \bar{x}_{j,2})$. -/
def platoonLaplacianControl {N : ℕ} (L Q : Matrix (Fin N) (Fin N) ℝ) (kp kv : ℝ)
    (xBar1 xBar2 : Fin N → ℝ) (i : Fin N) : ℝ :=
  -∑ j, (L i j + Q i j) * (kp * xBar1 j + kv * xBar2 j)

/-- Definitional unfolding of `platoonLaplacianControl`. -/
theorem platoonLaplacianControl_def {N : ℕ} (L Q : Matrix (Fin N) (Fin N) ℝ) (kp kv : ℝ)
    (xBar1 xBar2 : Fin N → ℝ) (i : Fin N) :
    platoonLaplacianControl L Q kp kv xBar1 xBar2 i =
      -∑ j, (L i j + Q i j) * (kp * xBar1 j + kv * xBar2 j) := rfl

@[simp, grind =]
theorem platoonLaplacianControl_zero {N : ℕ} (L Q : Matrix (Fin N) (Fin N) ℝ) (kp kv : ℝ)
    (i : Fin N) :
    platoonLaplacianControl L Q kp kv 0 0 i = 0 := by simp [platoonLaplacianControl]

private lemma commLaplacian_add_diagonal_sum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (q z : Fin N → ℝ) (i : Fin N) (hDiag : A i i = 0) :
    ∑ j, (commLaplacian A i j + Matrix.diagonal q i j) * z j =
      (∑ j, A i j * (z i - z j)) + q i * z i := by
  have hL : ∑ j, commLaplacian A i j * z j = ∑ j, A i j * (z i - z j) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [commLaplacian_apply, ↓reduceIte]
    have hrest :
        ∑ j ∈ Finset.univ.erase i, (if i = j then ∑ m, A i m else -A i j) * z j =
          -∑ j ∈ Finset.univ.erase i, A i j * z j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        simp only [(Finset.ne_of_mem_erase hj).symm, ↓reduceIte, neg_mul]
    rw [hrest]
    have hrhs : ∑ j, A i j * (z i - z j) =
        (∑ m, A i m) * z i - ∑ j ∈ Finset.univ.erase i, A i j * z j := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← Finset.add_sum_erase Finset.univ (fun j ↦ A i j * z j) (Finset.mem_univ i),
        hDiag, zero_mul, zero_add]
    linarith
  have hQ : ∑ j, Matrix.diagonal q i j * z j = q i * z i := by
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hj; simp [Matrix.diagonal_apply_ne _ hj.symm]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, hL, hQ]

/-- Exact algebraic equivalence between the distributed PLF feedback controller and the
Laplacian-pinned feedback controller whenever $A_{ii} = 0$, $D_{\mathrm{des}} = d_{\mathrm{f}}$,
$L = \mathrm{commLaplacian}(A)$, and $Q = \mathrm{diagonal}(q)$. -/
theorem platoonDistributedControl_eq_platoonLaplacianControl {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (q : Fin N → ℝ)
    (kp kv dFollow dDes p0 vP d0 : ℝ) (p v d : Fin N → ℝ)
    (hDiag : ∀ i, A i i = 0) (hd : dDes = dFollow) (i : Fin N) :
    platoonDistributedControl A q kp kv dFollow p0 vP d0 p v d i =
      platoonLaplacianControl (commLaplacian A) (Matrix.diagonal q) kp kv
        (fun j ↦ platoonStatePosErr dDes p0 d0 (p j) (d j))
        (fun j ↦ platoonStateVelErr (v j) vP) i := by
  subst hd
  let x1 : Fin N → ℝ := fun j ↦ platoonStatePosErr dDes p0 d0 (p j) (d j)
  let x2 : Fin N → ℝ := fun j ↦ platoonStateVelErr (v j) vP
  have hpos_pair : ∀ j, platoonPairPosErr dDes (p i) (p j) (d i) (d j) = x1 i - x1 j := fun j ↦ by
    dsimp [platoonPairPosErr, x1, platoonStatePosErr]; ring
  have hvel_pair : ∀ j, platoonPairVelErr (v i) (v j) = x2 i - x2 j := fun j ↦ by
    dsimp [platoonPairVelErr, x2, platoonStateVelErr]; ring
  have hpos_lead : platoonPairPosErr dDes (p i) p0 (d i) d0 = x1 i := rfl
  have hvel_lead : platoonPairVelErr (v i) vP = x2 i := rfl
  simp only [platoonDistributedControl, platoonLaplacianControl, hpos_pair, hvel_pair]
  rw [hpos_lead, hvel_lead]
  have hrhs : -∑ j, (commLaplacian A i j + Matrix.diagonal q i j) * (kp * x1 j + kv * x2 j) =
      -kp * (∑ j, (commLaplacian A i j + Matrix.diagonal q i j) * x1 j) -
        kv * (∑ j, (commLaplacian A i j + Matrix.diagonal q i j) * x2 j) := by
    simp_rw [(fun j ↦ by ring :
      ∀ j, (commLaplacian A i j + Matrix.diagonal q i j) * (kp * x1 j + kv * x2 j) =
        kp * ((commLaplacian A i j + Matrix.diagonal q i j) * x1 j) +
          kv * ((commLaplacian A i j + Matrix.diagonal q i j) * x2 j)),
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hrhs, commLaplacian_add_diagonal_sum A q x1 i (hDiag i),
    commLaplacian_add_diagonal_sum A q x2 i (hDiag i)]

/-- Literal vector-subscript control expression
$-\sum_j (L_{ij} + Q_{ij}) (k_p \bar{x}_{i,1} + k_v \bar{x}_{i,2})$ in which the state index is $i$
rather than the summation index $j$. -/
def paperLiteralEq20Control {N : ℕ} (L Q : Matrix (Fin N) (Fin N) ℝ) (kp kv : ℝ)
    (xBar1 xBar2 : Fin N → ℝ) (i : Fin N) : ℝ :=
  -∑ j, (L i j + Q i j) * (kp * xBar1 i + kv * xBar2 i)

/-- Definitional unfolding of `paperLiteralEq20Control`. -/
theorem paperLiteralEq20Control_def {N : ℕ} (L Q : Matrix (Fin N) (Fin N) ℝ) (kp kv : ℝ)
    (xBar1 xBar2 : Fin N → ℝ) (i : Fin N) :
    paperLiteralEq20Control L Q kp kv xBar1 xBar2 i =
      -∑ j, (L i j + Q i j) * (kp * xBar1 i + kv * xBar2 i) := rfl

@[simp, grind =]
theorem paperLiteralEq20Control_zero {N : ℕ} (L Q : Matrix (Fin N) (Fin N) ℝ) (kp kv : ℝ)
    (i : Fin N) :
    paperLiteralEq20Control L Q kp kv 0 0 i = 0 := by simp [paperLiteralEq20Control]

/-- Summing $(L_{ij} + Q_{ij})$ against $\bar{x}_i$ instead of $\bar{x}_j$ cancels the zero-row-sum
Laplacian $L = \mathrm{commLaplacian}(A)$ when $A_{ii} = 0$, leaving only the self-pinning term
$-q_i (k_p \bar{x}_{i,1} + k_v \bar{x}_{i,2})$. -/
theorem paperLiteralEq20Control_eq_pinning_only {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (q : Fin N → ℝ) (kp kv : ℝ)
    (xBar1 xBar2 : Fin N → ℝ) (i : Fin N) (hDiag : A i i = 0) :
    paperLiteralEq20Control (commLaplacian A) (Matrix.diagonal q) kp kv xBar1 xBar2 i =
      -q i * (kp * xBar1 i + kv * xBar2 i) := by
  unfold paperLiteralEq20Control
  rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_commLaplacian_row A i hDiag, zero_add]
  have hQ : ∑ j, Matrix.diagonal q i j = q i := by
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hj; exact Matrix.diagonal_apply_ne _ hj.symm
  rw [hQ]; ring

/-- Concrete two-vehicle leader-follower discrepancy witness: on the connected two-vertex graph
$\top : \mathrm{SimpleGraph}(\mathrm{Fin}\; 2)$ with pinned leader $q = (1, 0)$ and gains
$k_p = 1/10$, $k_v = 3/10$, `paperLiteralEq20Control` vanishes on follower $1$ whereas
`platoonLaplacianControl` produces $-1$. -/
theorem erratum_eq20_literal_subscript_ne :
    let G : SimpleGraph (Fin 2) := ⊤
    let q : Fin 2 → ℝ := ![1, 0]
    let xBar1 : Fin 2 → ℝ := ![0, 10]
    let xBar2 : Fin 2 → ℝ := 0
    G.Connected ∧
      paperLiteralEq20Control (G.lapMatrix ℝ) (Matrix.diagonal q) (1 / 10) (3 / 10)
        xBar1 xBar2 1 = 0 ∧
      platoonLaplacianControl (G.lapMatrix ℝ) (Matrix.diagonal q) (1 / 10) (3 / 10)
        xBar1 xBar2 1 = -1 ∧
      paperLiteralEq20Control (G.lapMatrix ℝ) (Matrix.diagonal q) (1 / 10) (3 / 10)
        xBar1 xBar2 1 ≠
        platoonLaplacianControl (G.lapMatrix ℝ) (Matrix.diagonal q) (1 / 10) (3 / 10)
          xBar1 xBar2 1 := by
  have hdiag : ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) 1 1 = 0 := by simp
  have hlit : paperLiteralEq20Control ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ)
      (Matrix.diagonal ![1, 0]) (1 / 10) (3 / 10) ![0, 10] 0 1 = 0 := by
    rw [← commLaplacian_adjMatrix_eq_lapMatrix (⊤ : SimpleGraph (Fin 2)),
      paperLiteralEq20Control_eq_pinning_only _ _ _ _ _ _ 1 hdiag]
    norm_num
  have hlap : platoonLaplacianControl ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ)
      (Matrix.diagonal ![1, 0]) (1 / 10) (3 / 10) ![0, 10] 0 1 = -1 := by
    simp only [platoonLaplacianControl, Fin.sum_univ_two, SimpleGraph.lapMatrix,
      SimpleGraph.degMatrix]
    norm_num
  exact ⟨SimpleGraph.connected_top, hlit, hlap, by rw [hlit, hlap]; norm_num⟩

/-- Double-integrator position-error kinematics: when stop-line distances evolve as
$\dot{p}_0(t) = -v_{\mathrm{p}}$ and $\dot{p}_i(t) = -v_i(t)$, the leader-referenced position error
$\bar{x}_{i,1}(t)$ has derivative $\bar{x}_{i,2}(t) = v_i(t) - v_{\mathrm{p}}$. -/
theorem hasDerivAt_platoonStatePosErr {dDes vP d0 di : ℝ} {p0 pi vi : ℝ → ℝ} {t : ℝ}
    (hp0 : HasDerivAt p0 (-vP) t) (hpi : HasDerivAt pi (-vi t) t) :
    HasDerivAt (fun s ↦ platoonStatePosErr dDes (p0 s) d0 (pi s) di)
      (platoonStateVelErr (vi t) vP) t := by
  unfold platoonStatePosErr platoonStateVelErr
  exact ((hp0.fun_sub hpi).sub_const (dDes * (d0 - di))).congr_deriv (by ring)

/-- Double-integrator velocity-error kinematics: when $\dot{v}_i(t) = u_i(t)$ and $v_{\mathrm{p}}$
is constant, $\bar{x}_{i,2}(t) = v_i(t) - v_{\mathrm{p}}$ has derivative $u_i(t)$. -/
theorem hasDerivAt_platoonStateVelErr {vP : ℝ} {vi ui : ℝ → ℝ} {t : ℝ}
    (hvi : HasDerivAt vi (ui t) t) :
    HasDerivAt (fun s ↦ platoonStateVelErr (vi s) vP) (ui t) t := by
  simpa [platoonStateVelErr] using hvi.sub_const vP

/-- Positive definiteness of $L + Q$ when every connected component of $G$ contains at least one
strictly pinned vertex $r$ with $q_r > 0$. -/
theorem posDef_lapMatrix_add_diagonal_of_forall_exists_reachable_pos {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (q : Fin N → ℝ) (hqNonneg : ∀ i, 0 ≤ q i)
    (hqPin : ∀ i, ∃ r, G.Reachable i r ∧ 0 < q r) :
    (G.lapMatrix ℝ + Matrix.diagonal q).PosDef := by
  have hDiagHerm : (Matrix.diagonal q).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.diagonal_transpose q
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((G.isHermitian_lapMatrix ℝ).add hDiagHerm) fun x hx ↦ ?_
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add]
  have hL_nonneg : 0 ≤ dotProduct x (G.lapMatrix ℝ *ᵥ x) := by
    simpa using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
  have hQ_eq : dotProduct x (Matrix.diagonal q *ᵥ x) = ∑ i, q i * (x i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hQ_eq]
  have hQ_nonneg : 0 ≤ ∑ i, q i * (x i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hqNonneg i) (sq_nonneg _)
  by_contra hnot_pos
  have hsum_le : dotProduct x (G.lapMatrix ℝ *ᵥ x) + ∑ i, q i * (x i) ^ 2 ≤ 0 := not_lt.mp hnot_pos
  have hL_zero : dotProduct x (G.lapMatrix ℝ *ᵥ x) = 0 := by linarith
  have hreach_const : ∀ i j, G.Reachable i j → x i = x j :=
    (G.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable ℝ x).mp
      (by simpa [Matrix.toLinearMap₂'_apply'] using hL_zero)
  have hterm_zero : ∀ r, q r * (x r) ^ 2 = 0 := fun r ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hqNonneg i) (sq_nonneg _))).mp
      (by linarith) r (Finset.mem_univ r)
  apply hx
  ext i
  obtain ⟨r, hir, hqr⟩ := hqPin i
  exact (hreach_const i r hir).trans
    (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm_zero r)).resolve_left hqr.ne'))

/-- Positive definiteness of $L + Q = L_G + \mathrm{diagonal}(q)$ for any connected simple graph
$G$ on `Fin N` with nonnegative pinning weights $q_i \ge 0$ and at least one strictly positive
pinning weight $q_r > 0$. -/
theorem posDef_lapMatrix_add_diagonal_of_connected {N : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hConn : G.Connected)
    (q : Fin N → ℝ) (hqNonneg : ∀ i, 0 ≤ q i) (hqPos : ∃ r, 0 < q r) :
    (G.lapMatrix ℝ + Matrix.diagonal q).PosDef := by
  obtain ⟨r, hqr⟩ := hqPos
  exact posDef_lapMatrix_add_diagonal_of_forall_exists_reachable_pos G q hqNonneg
    fun i ↦ ⟨r, hConn i r, hqr⟩

/-- Quadratic energy functional
$E(x_1, x_2) = \frac{1}{2} k_p x_1^T H x_1 + \frac{1}{2} x_2^T x_2$ for the Stage 2 virtual-platoon
error dynamics. -/
noncomputable def platoonEnergy {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (kp : ℝ)
    (x1 x2 : Fin N → ℝ) : ℝ :=
  (kp / 2) * dotProduct x1 (H *ᵥ x1) + (1 / 2) * dotProduct x2 x2

/-- Definitional unfolding of `platoonEnergy`. -/
theorem platoonEnergy_def {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (kp : ℝ)
    (x1 x2 : Fin N → ℝ) :
    platoonEnergy H kp x1 x2 =
      (kp / 2) * dotProduct x1 (H *ᵥ x1) + (1 / 2) * dotProduct x2 x2 := rfl

@[simp, grind =]
theorem platoonEnergy_zero {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (kp : ℝ) :
    platoonEnergy H kp 0 0 = 0 := by simp [platoonEnergy]

/-- Time derivative of `platoonEnergy` along the closed-loop virtual-platoon ODE
$\dot{x}_1 = x_2$, $\dot{x}_2 = -H (k_p x_1 + k_v x_2)$ for symmetric $H$:
$\dot{E}(t) = -k_v x_2(t)^T H x_2(t)$. -/
theorem hasDerivAt_platoonEnergy {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : H.IsSymm) {kp kv : ℝ} {x1 x2 : ℝ → Fin N → ℝ} {t : ℝ}
    (hx1 : ∀ i, HasDerivAt (fun s ↦ x1 s i) (x2 t i) t)
    (hx2 : ∀ i, HasDerivAt (fun s ↦ x2 s i) (-(∑ j, H i j * (kp * x1 t j + kv * x2 t j))) t) :
    HasDerivAt (fun s ↦ platoonEnergy H kp (x1 s) (x2 s))
      (-kv * dotProduct (x2 t) (H *ᵥ x2 t)) t :=
  hasDerivAt_quadEnergy hSymm.eq hx1 hx2

/-- Closed-loop stability and exponential convergence of the virtual-platoon Laplacian-pinned
controller: for any positive-definite $H$, positive gains $k_p > 0$ and $k_v > 0$, and trajectory
$(x_1, x_2)$ satisfying $\dot{x}_1 = x_2$ and $\dot{x}_2 = -H (k_p x_1 + k_v x_2)$:
(1) the energy $E(t)$ has nonpositive derivative $-k_v x_2(t)^T H x_2(t) \le 0$, and
(2) $\|x_1(t)\|_2^2 + \|x_2(t)\|_2^2$ decays exponentially to zero as $t \to +\infty$, implying
$x_1(t) \to 0$ and $x_2(t) \to 0$. -/
theorem platoon_closed_loop_exponential_decay {N : ℕ} {H : Matrix (Fin N) (Fin N) ℝ}
    {kp kv : ℝ} {x1 x2 : ℝ → Fin N → ℝ}
    (hH : H.PosDef) (hkp : 0 < kp) (hkv : 0 < kv)
    (hx1 : ∀ t i, HasDerivAt (fun s ↦ x1 s i) (x2 t i) t)
    (hx2 : ∀ t i, HasDerivAt (fun s ↦ x2 s i)
      (-(∑ j, H i j * (kp * x1 t j + kv * x2 t j))) t) :
    (∀ t, HasDerivAt (fun s ↦ platoonEnergy H kp (x1 s) (x2 s))
        (-kv * dotProduct (x2 t) (H *ᵥ x2 t)) t ∧
      -kv * dotProduct (x2 t) (H *ᵥ x2 t) ≤ 0) ∧
    (∃ C ≥ 0, ∃ α > 0,
      (∀ t ≥ 0, dotProduct (x1 t) (x1 t) + dotProduct (x2 t) (x2 t) ≤ C * Real.exp (-α * t)) ∧
      Tendsto x1 atTop (nhds 0) ∧ Tendsto x2 atTop (nhds 0)) := by
  have hSymm : H.IsSymm := by
    rw [Matrix.IsSymm]
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.1
  refine ⟨fun t ↦ ⟨hasDerivAt_platoonEnergy hSymm (hx1 t) (hx2 t), ?_⟩,
    posDef_second_order_exp_decay hH hkp hkv hx1 hx2⟩
  have hnonneg : 0 ≤ dotProduct (x2 t) (H *ᵥ x2 t) := by
    simpa using hH.posSemidef.dotProduct_mulVec_nonneg (x2 t)
  linarith [mul_nonneg hkv.le hnonneg]

/-! ### Concrete 7-CAV spanning-tree virtual-platoon instantiation -/

/-- Undirected spanning-tree adjacency relation on `Fin 7` (`0`-indexed vehicles `0..6`
representing the four-layer clique partition `{0, 2, 4} → {3, 6} → {1} → {5}`) with six edges
`{0, 2}`, `{2, 4}`, `{0, 3}`, `{4, 6}`, `{3, 1}`, and `{1, 5}`. -/
def fig8Adj (i j : Fin 7) : Prop :=
  ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 4) ∨ (i = 0 ∧ j = 3) ∨
    (i = 4 ∧ j = 6) ∨ (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 5)) ∨
  ((j = 0 ∧ i = 2) ∨ (j = 2 ∧ i = 4) ∨ (j = 0 ∧ i = 3) ∨
    (j = 4 ∧ i = 6) ∨ (j = 3 ∧ i = 1) ∨ (j = 1 ∧ i = 5))

/-- Definitional unfolding of `fig8Adj`. -/
theorem fig8Adj_def (i j : Fin 7) :
    fig8Adj i j ↔
      ((i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 4) ∨ (i = 0 ∧ j = 3) ∨
        (i = 4 ∧ j = 6) ∨ (i = 3 ∧ j = 1) ∨ (i = 1 ∧ j = 5)) ∨
      ((j = 0 ∧ i = 2) ∨ (j = 2 ∧ i = 4) ∨ (j = 0 ∧ i = 3) ∨
        (j = 4 ∧ i = 6) ∨ (j = 3 ∧ i = 1) ∨ (j = 1 ∧ i = 5)) := Iff.rfl

/-- Decidability of `fig8Adj`. -/
instance instDecidableRelFig8Adj : DecidableRel fig8Adj := fun i j ↦ by
  unfold fig8Adj; infer_instance

/-- Concrete 7-CAV spanning-tree communication graph on `Fin 7`. -/
def fig8CommGraph : SimpleGraph (Fin 7) where
  Adj := fig8Adj
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by
    unfold fig8Adj at h
    have hirr : ¬ ((i = 0 ∧ i = 2) ∨ (i = 2 ∧ i = 4) ∨ (i = 0 ∧ i = 3) ∨
        (i = 4 ∧ i = 6) ∨ (i = 3 ∧ i = 1) ∨ (i = 1 ∧ i = 5)) := by
      rintro (⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩) <;>
        exact absurd h1 (by decide)
    exact h.elim hirr hirr⟩

/-- Decidability of adjacency in `fig8CommGraph`. -/
instance instDecidableRelFig8CommGraphAdj : DecidableRel fig8CommGraph.Adj :=
  instDecidableRelFig8Adj

@[simp, grind =]
theorem fig8CommGraph_adj_iff (i j : Fin 7) :
    fig8CommGraph.Adj i j ↔ fig8Adj i j := Iff.rfl

/-- Depth-1 virtual-leader pinning weight vector on `Fin 7`, equal to `1` on the first-layer
conflict-free clique `{0, 2, 4}` and `0` on `{1, 3, 5, 6}`. -/
def fig8PinningVec (i : Fin 7) : ℝ :=
  if i.val = 0 ∨ i.val = 2 ∨ i.val = 4 then 1 else 0

/-- Definitional unfolding of `fig8PinningVec`. -/
theorem fig8PinningVec_def (i : Fin 7) :
    fig8PinningVec i = if i.val = 0 ∨ i.val = 2 ∨ i.val = 4 then 1 else 0 := rfl

@[simp, grind =]
theorem fig8PinningVec_zero : fig8PinningVec 0 = 1 := by simp [fig8PinningVec]

/-- Connectedness of the 7-CAV spanning-tree communication graph `fig8CommGraph`. -/
theorem connected_fig8CommGraph : fig8CommGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  have h02 : fig8CommGraph.Adj 0 2 := by decide
  have h24 : fig8CommGraph.Adj 2 4 := by decide
  have h46 : fig8CommGraph.Adj 4 6 := by decide
  have h03 : fig8CommGraph.Adj 0 3 := by decide
  have h31 : fig8CommGraph.Adj 3 1 := by decide
  have h15 : fig8CommGraph.Adj 1 5 := by decide
  fin_cases w
  · exact SimpleGraph.Reachable.refl 0
  · exact h03.reachable.trans h31.reachable
  · exact h02.reachable
  · exact h03.reachable
  · exact h02.reachable.trans h24.reachable
  · exact (h03.reachable.trans h31.reachable).trans h15.reachable
  · exact (h02.reachable.trans h24.reachable).trans h46.reachable

/-- Positive definiteness of $L + Q$ for the concrete 7-CAV spanning-tree topology `fig8CommGraph`
with depth-1 pinned vehicles `{0, 2, 4}`. -/
theorem posDef_fig8_lapMatrix_add_pinning :
    (fig8CommGraph.lapMatrix ℝ + Matrix.diagonal fig8PinningVec).PosDef := by
  refine posDef_lapMatrix_add_diagonal_of_connected fig8CommGraph connected_fig8CommGraph
    fig8PinningVec (fun i ↦ ?_) ⟨0, by simp⟩
  unfold fig8PinningVec
  split_ifs <;> norm_num

/-- Exponential convergence of the 7-CAV virtual-platoon closed-loop error dynamics under the
spanning-tree topology `fig8CommGraph`, depth-1 pinning `fig8PinningVec`, and feedback gains
$k_p = 1/10$, $k_v = 3/10$. -/
theorem fig8_closed_loop_exponential_decay {x1 x2 : ℝ → Fin 7 → ℝ}
    (hx1 : ∀ t i, HasDerivAt (fun s ↦ x1 s i) (x2 t i) t)
    (hx2 : ∀ t i, HasDerivAt (fun s ↦ x2 s i)
      (platoonLaplacianControl (fig8CommGraph.lapMatrix ℝ) (Matrix.diagonal fig8PinningVec)
        (1 / 10) (3 / 10) (x1 t) (x2 t) i) t) :
    ∃ C ≥ 0, ∃ α > 0,
      (∀ t ≥ 0, dotProduct (x1 t) (x1 t) + dotProduct (x2 t) (x2 t) ≤ C * Real.exp (-α * t)) ∧
      Tendsto x1 atTop (nhds 0) ∧ Tendsto x2 atTop (nhds 0) := by
  let H : Matrix (Fin 7) (Fin 7) ℝ :=
    fig8CommGraph.lapMatrix ℝ + Matrix.diagonal fig8PinningVec
  have hx2' : ∀ t i, HasDerivAt (fun s ↦ x2 s i)
      (-(∑ j, H i j * ((1 / 10 : ℝ) * x1 t j + (3 / 10 : ℝ) * x2 t j))) t := by
    intro t i
    simpa [H, platoonLaplacianControl, Matrix.add_apply] using hx2 t i
  exact (platoon_closed_loop_exponential_decay posDef_fig8_lapMatrix_add_pinning
    (by norm_num) (by norm_num) hx1 hx2').2

end Papers.arxiv_2109_14175

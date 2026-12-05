module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Song Yang, Weisheng Huang, "Indices of
   equilibrium points of linear control systems with saturated state feedback", arXiv:2101.07474
   (v1), https://arxiv.org/abs/2101.07474. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Papers.arxiv_2101_07474.Defs

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# Flow, Attraction Basin Properties, and Section 4 Examples

This module establishes the topological and dynamical properties of the global flow and the
attraction basin `D` of the origin for the single-input saturated feedback system
`ẋ = A x + b · sat_M(⟨k, x⟩)` (Sections 3--4 of Yang--Huang, `arXiv:2101.07474v1`), proves that
an odd-dimensional system whose basin boundary is homeomorphic to `S^{n-1}(1)` admits an
equilibrium on `∂D`, and formalizes the three-dimensional non-convexity example `(5)` together
with a two-dimensional even-dimension witness. All results use only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.07474».saturatedFlow_neg`,
  `Papers.«arxiv-2101.07474».saturatedFlow_eq_self_of_field_eq_zero`,
  `Papers.«arxiv-2101.07474».saturatedFlowHomeomorph`: odd symmetry, equilibrium invariance, and
  time-`t` homeomorphism structure of the saturated flow.
- `Papers.«arxiv-2101.07474».neg_mem_attractionBasin_iff`,
  `Papers.«arxiv-2101.07474».neg_mem_frontier_attractionBasin_iff`,
  `Papers.«arxiv-2101.07474».saturatedFlow_mem_attractionBasin_iff`,
  `Papers.«arxiv-2101.07474».saturatedFlow_mem_frontier_attractionBasin_iff`: origin symmetry and
  flow invariance of the attraction basin and its boundary.
- `Papers.«arxiv-2101.07474».exists_ball_subset_attractionBasin`,
  `Papers.«arxiv-2101.07474».isOpen_attractionBasin`,
  `Papers.«arxiv-2101.07474».zero_notMem_frontier_attractionBasin`,
  `Papers.«arxiv-2101.07474».isBounded_attractionBasin`: local asymptotic stability, openness,
  boundary exclusion of `0`, and boundedness under anti-stability of `A`.
- `Papers.«arxiv-2101.07474».exists_equilibrium_on_frontier_attractionBasin_of_odd`: existence of
  an equilibrium on `∂D` when `n` is odd and `∂D ≃ₜ S^{n-1}(1)`.
- `Papers.«arxiv-2101.07474».exampleA`, `Papers.«arxiv-2101.07474».exampleB`,
  `Papers.«arxiv-2101.07474».exampleK`, `Papers.«arxiv-2101.07474».exampleP1`,
  `Papers.«arxiv-2101.07474».exampleP2`, `Papers.«arxiv-2101.07474».exampleP3`,
  `Papers.«arxiv-2101.07474».isAntiStable_exampleA`,
  `Papers.«arxiv-2101.07474».isHurwitzStable_exampleClosedLoop`,
  `Papers.«arxiv-2101.07474».exampleP3_eq_midpoint`: parameters and spectral/midpoint properties of
  the Section 4 three-dimensional example `(5)`.
- `Papers.«arxiv-2101.07474».example2DA`, `Papers.«arxiv-2101.07474».example2DB`,
  `Papers.«arxiv-2101.07474».example2DK`,
  `Papers.«arxiv-2101.07474».isAntiStable_example2DA`,
  `Papers.«arxiv-2101.07474».isHurwitzStable_example2DClosedLoop`: explicit two-dimensional
  anti-stable / Hurwitz-stabilized witness.
-/

public section

noncomputable section

open Filter Matrix Metric NormedSpace Polynomial Set Topology
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2101_07474

/-! ### Flow symmetry, invariance, openness, and boundedness of the attraction basin -/

section FlowAndBasin

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b k : EuclideanSpace ℝ (Fin n))
  {M : ℝ} (hM : 0 ≤ M)

/-- Odd symmetry of the global flow: `φ(t, -x) = -φ(t, x)`. -/
theorem saturatedFlow_neg (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    saturatedFlow A b k hM t (-x) = -saturatedFlow A b k hM t x := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ -saturatedFlow A b k hM s x
  have hγ : ∀ s : ℝ, HasDerivAt γ (singleInputField A b k M (γ s)) s := fun s ↦ by
    have hd : HasDerivAt (fun r ↦ -saturatedFlow A b k hM r x)
        (-singleInputField A b k M (saturatedFlow A b k hM s x)) s :=
      (hasDerivAt_saturatedFlow A b k hM x s).neg
    rwa [← singleInputField_neg] at hd
  have heq := ODE.eq_globalSolution (singleInputField A b k M)
    (lipschitzWith_singleInputField A b k hM) hγ
  have h0 : γ 0 = -x := by simp [γ]
  have hval := congrFun heq t
  rw [h0] at hval
  rw [saturatedFlow_def]
  exact hval.symm

/-- Fixed points of the vector field are stationary under the global flow. -/
theorem saturatedFlow_eq_self_of_field_eq_zero {x : EuclideanSpace ℝ (Fin n)}
    (hx : singleInputField A b k M x = 0) (t : ℝ) :
    saturatedFlow A b k hM t x = x := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun _ ↦ x
  have hγ : ∀ s : ℝ, HasDerivAt γ (singleInputField A b k M (γ s)) s := fun s ↦ by
    simpa only [γ, hx] using hasDerivAt_const s x
  have heq := ODE.eq_globalSolution (singleInputField A b k M)
    (lipschitzWith_singleInputField A b k hM) hγ
  rw [saturatedFlow_def]
  exact (congrFun heq t).symm

/-- The origin belongs to its own attraction basin. -/
theorem saturatedFlow_zero_mem :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ attractionBasin A b k hM := by
  rw [mem_attractionBasin_iff]
  have hfun : (fun t ↦ saturatedFlow A b k hM t 0) = fun _ ↦ 0 :=
    funext fun t ↦
      saturatedFlow_eq_self_of_field_eq_zero A b k hM (singleInputField_zero A b k M) t
  rw [hfun]
  exact tendsto_const_nhds

/-- Origin symmetry of the attraction basin (`ms.tex:263`). -/
theorem neg_mem_attractionBasin_iff (x : EuclideanSpace ℝ (Fin n)) :
    -x ∈ attractionBasin A b k hM ↔ x ∈ attractionBasin A b k hM := by
  simp only [mem_attractionBasin_iff, saturatedFlow_neg]
  constructor
  · intro h
    simpa only [neg_neg, neg_zero] using h.neg
  · intro h
    simpa only [neg_zero] using h.neg

/-- Origin symmetry of the boundary of the attraction basin (`ms.tex:263`). -/
theorem neg_mem_frontier_attractionBasin_iff (x : EuclideanSpace ℝ (Fin n)) :
    -x ∈ frontier (attractionBasin A b k hM) ↔ x ∈ frontier (attractionBasin A b k hM) := by
  let e := Homeomorph.neg (EuclideanSpace ℝ (Fin n))
  have hpre : e ⁻¹' attractionBasin A b k hM = attractionBasin A b k hM := by
    ext y
    exact neg_mem_attractionBasin_iff A b k hM y
  have hfr : e ⁻¹' frontier (attractionBasin A b k hM) = frontier (attractionBasin A b k hM) := by
    rw [e.preimage_frontier, hpre]
  exact Set.ext_iff.mp hfr x

/-- Flow invariance of the attraction basin. -/
theorem saturatedFlow_mem_attractionBasin_iff (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    saturatedFlow A b k hM t x ∈ attractionBasin A b k hM ↔ x ∈ attractionBasin A b k hM := by
  simp only [mem_attractionBasin_iff]
  have hshift : (fun s ↦ saturatedFlow A b k hM s (saturatedFlow A b k hM t x)) =
      fun s ↦ saturatedFlow A b k hM (s + t) x := by
    funext s
    rw [add_comm, saturatedFlow_add]
  rw [hshift]
  constructor
  · intro h
    have hcomp := h.comp (tendsto_atTop_add_const_right atTop (-t) tendsto_id)
    simpa only [Function.comp_def, id_eq, neg_add_cancel_right, add_neg_cancel_right] using hcomp
  · intro h
    exact h.comp (tendsto_atTop_add_const_right atTop t tendsto_id)

/-- For each time `t : ℝ`, the time-`t` flow map is a homeomorphism of `ℝ^n`. -/
def saturatedFlowHomeomorph (t : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun := saturatedFlow A b k hM t
  invFun := saturatedFlow A b k hM (-t)
  left_inv x := by rw [← saturatedFlow_add, add_neg_cancel, saturatedFlow_zero]
  right_inv x := by rw [← saturatedFlow_add, neg_add_cancel, saturatedFlow_zero]
  continuous_toFun :=
    (continuous_saturatedFlow A b k hM).comp (continuous_const.prodMk continuous_id)
  continuous_invFun :=
    (continuous_saturatedFlow A b k hM).comp (continuous_const.prodMk continuous_id)

@[simp]
theorem saturatedFlowHomeomorph_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    saturatedFlowHomeomorph A b k hM t x = saturatedFlow A b k hM t x := by
  rfl

@[simp]
theorem saturatedFlowHomeomorph_symm_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (saturatedFlowHomeomorph A b k hM t).symm x = saturatedFlow A b k hM (-t) x := by
  rfl

/-- Flow invariance of the boundary of the attraction basin. -/
theorem saturatedFlow_mem_frontier_attractionBasin_iff (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    saturatedFlow A b k hM t x ∈ frontier (attractionBasin A b k hM) ↔
      x ∈ frontier (attractionBasin A b k hM) := by
  let e := saturatedFlowHomeomorph A b k hM t
  have hpre : e ⁻¹' attractionBasin A b k hM = attractionBasin A b k hM := by
    ext y
    exact saturatedFlow_mem_attractionBasin_iff A b k hM t y
  have hfr : e ⁻¹' frontier (attractionBasin A b k hM) = frontier (attractionBasin A b k hM) := by
    rw [e.preimage_frontier, hpre]
  exact Set.ext_iff.mp hfr x

/-- Local asymptotic stability: if `0 < M` and `A + b k^T` is Hurwitz stable, then the attraction
basin contains an open ball around `0`. -/
theorem exists_ball_subset_attractionBasin (hMpos : 0 < M)
    (hH : (closedLoopMatrix A b k).IsHurwitzStable) :
    ∃ δ > 0, ball (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ attractionBasin A b k hM := by
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (closedLoopMatrix A b k)
  have hLH : L.IsHurwitzStable := (Matrix.isHurwitzStable_toEuclideanCLM_iff _).mpr hH
  obtain ⟨K, α, hK, hα, hdecay⟩ := hLH.exists_exp_decay
  let δ : ℝ := M / ((‖k‖ + 1) * K)
  have hdenom : 0 < (‖k‖ + 1) * K := mul_pos (by linarith [norm_nonneg k]) hK
  refine ⟨δ, div_pos hMpos hdenom, fun x hx ↦ ?_⟩
  rw [mem_ball_zero_iff] at hx
  rw [mem_attractionBasin_iff]
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ exp (t • L) x
  have hy_norm : ∀ t : ℝ, 0 ≤ t → ‖y t‖ ≤ K * Real.exp (-α * t) * ‖x‖ := fun t ht ↦ by
    calc ‖exp (t • L) x‖
        ≤ ‖exp (t • L)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (-α * t)) * ‖x‖ := mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg x)
  have hy_abs : ∀ t : ℝ, 0 ≤ t → |⟪k, y t⟫| ≤ M := fun t ht ↦ by
    have hexp : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hyt : ‖y t‖ ≤ K * δ := by
      calc ‖y t‖
          ≤ K * Real.exp (-α * t) * ‖x‖ := hy_norm t ht
        _ ≤ K * 1 * δ := by
            have h1 : K * Real.exp (-α * t) ≤ K * 1 := mul_le_mul_of_nonneg_left hexp hK.le
            have h2 : 0 ≤ K * Real.exp (-α * t) := mul_nonneg hK.le (Real.exp_nonneg _)
            exact mul_le_mul h1 hx.le (norm_nonneg x) (by linarith)
        _ = K * δ := by ring
    have hcs : |⟪k, y t⟫| ≤ ‖k‖ * ‖y t‖ := abs_real_inner_le_norm k (y t)
    have hKd : K * δ = M / (‖k‖ + 1) := by
      dsimp only [δ]
      field_simp [hK.ne', (show ‖k‖ + 1 ≠ 0 by linarith [norm_nonneg k])]
    calc |⟪k, y t⟫|
        ≤ ‖k‖ * ‖y t‖ := hcs
      _ ≤ ‖k‖ * (K * δ) := mul_le_mul_of_nonneg_left hyt (norm_nonneg k)
      _ = ‖k‖ * (M / (‖k‖ + 1)) := by rw [hKd]
      _ ≤ (‖k‖ + 1) * (M / (‖k‖ + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith)
            (div_nonneg hMpos.le (by linarith [norm_nonneg k]))
      _ = M := mul_div_cancel₀ M (by linarith [norm_nonneg k])
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (L (y t)) t := fun t ↦ by
    simpa only [y, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      add_zero, map_zero] using (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t x)
  have hflow_eq : ∀ t : ℝ, 0 ≤ t → saturatedFlow A b k hM t x = y t := by
    intro t ht
    have hKlip := lipschitzWith_singleInputField A b k hM
    have huniq := ODE_solution_unique_of_mem_Icc_right
      (v := fun _ z ↦ singleInputField A b k M z)
      (s := fun _ ↦ univ)
      (K := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖₊ + ‖k‖₊ * ‖b‖₊)
      (f := fun s ↦ saturatedFlow A b k hM s x) (g := y) (a := 0) (b := t)
      (fun _ _ ↦ hKlip.lipschitzOnWith)
      ((continuous_saturatedFlow A b k hM).comp
        (continuous_id.prodMk continuous_const)).continuousOn
      (fun s _ ↦ (hasDerivAt_saturatedFlow A b k hM x s).hasDerivWithinAt)
      (fun _ _ ↦ trivial)
      (fun s _ ↦ (hy_deriv s).continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        have hderiv_s := hy_deriv s
        rw [← singleInputField_eq_closedLoop_of_abs_le A b k (hy_abs s hs.1)] at hderiv_s
        exact hderiv_s.hasDerivWithinAt)
      (fun _ _ ↦ trivial)
      (by simp [y])
    exact huniq ⟨ht, le_rfl⟩
  have hy_tendsto : Tendsto y atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun t ↦ K * Real.exp (-α * t) * ‖x‖) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hy_norm t ht
    · have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)
      simpa using (hexp_tend.const_mul K).mul_const ‖x‖
  refine hy_tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (hflow_eq t ht).symm

/-- Openness of the attraction basin when `0 < M` and `A + b k^T` is Hurwitz stable. -/
theorem isOpen_attractionBasin (hMpos : 0 < M)
    (hH : (closedLoopMatrix A b k).IsHurwitzStable) :
    IsOpen (attractionBasin A b k hM) := by
  obtain ⟨δ, hδ, hball⟩ := exists_ball_subset_attractionBasin A b k hM hMpos hH
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hmem : ball (0 : EuclideanSpace ℝ (Fin n)) δ ∈ 𝓝 0 := ball_mem_nhds 0 hδ
  have hev := (mem_attractionBasin_iff.mp hx).eventually hmem
  obtain ⟨T, hT⟩ := hev.exists
  have hopen : IsOpen ((saturatedFlowHomeomorph A b k hM T) ⁻¹'
      ball (0 : EuclideanSpace ℝ (Fin n)) δ) :=
    isOpen_ball.preimage (saturatedFlowHomeomorph A b k hM T).continuous
  refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
  · rw [mem_preimage, saturatedFlowHomeomorph_apply]
    exact hT
  · intro y hy
    rw [mem_preimage, saturatedFlowHomeomorph_apply] at hy
    exact (saturatedFlow_mem_attractionBasin_iff A b k hM T y).mp (hball hy)

/-- The origin does not lie on the boundary of its attraction basin. -/
theorem zero_notMem_frontier_attractionBasin (hMpos : 0 < M)
    (hH : (closedLoopMatrix A b k).IsHurwitzStable) :
    (0 : EuclideanSpace ℝ (Fin n)) ∉ frontier (attractionBasin A b k hM) := by
  intro hmem
  exact hmem.2 ((isOpen_attractionBasin A b k hM hMpos hH).interior_eq.symm ▸
    saturatedFlow_zero_mem A b k hM)

/-- Boundedness of the attraction basin when `A` is anti-stable (`ms.tex:190`). -/
theorem isBounded_attractionBasin (hAnti : IsAntiStable A) :
    Bornology.IsBounded (attractionBasin A b k hM) := by
  set L' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (-A)
  have hL'H : L'.IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff (-A)).mpr
      (isAntiStable_iff_neg_isHurwitzStable.mp hAnti)
  obtain ⟨K, α, hK, hα, hdecay⟩ := hL'H.exists_exp_decay
  have hL'_neg : ∀ z : EuclideanSpace ℝ (Fin n),
      L' z + Matrix.toEuclideanCLM (𝕜 := ℝ) A z = 0 := fun z ↦ by
    ext i
    simp [L']
  refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
    (r := K * M * ‖b‖ / α)).subset fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ saturatedFlow A b k hM t x
  let w : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ exp (t • L') (γ t)
  let g : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ exp (t • L') (sat M ⟪k, γ t⟫ • b)
  have hw_deriv : ∀ t : ℝ, HasDerivAt w (g t) t := fun t ↦ by
    have h1 := hasDerivAt_exp_smul_const L' t
    have h2 : HasDerivAt γ (singleInputField A b k M (γ t)) t :=
      hasDerivAt_saturatedFlow A b k hM x t
    have hprod := h1.clm_apply h2
    have hsimp : (exp (t • L') * L') (γ t) + exp (t • L') (singleInputField A b k M (γ t)) =
        g t := by
      rw [mul_apply_eq_comp, singleInputField_def, map_add,
        ← add_assoc, ← map_add, hL'_neg (γ t), map_zero, zero_add]
    rw [hsimp] at hprod
    exact hprod
  have hγ_cont : Continuous γ :=
    (continuous_saturatedFlow A b k hM).comp (continuous_id.prodMk continuous_const)
  have hexp_cont : Continuous (fun t : ℝ ↦ exp (t • L')) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const L' t).continuousAt
  have hg_cont : Continuous g := by
    have hsat_cont : Continuous (fun t : ℝ ↦ sat M ⟪k, γ t⟫ • b) :=
      ((lipschitzWith_sat hM).continuous.comp (continuous_const.inner hγ_cont)).smul
        continuous_const
    exact hexp_cont.clm_apply hsat_cont
  have hbound : ∀ T : ℝ, 0 ≤ T → ‖w T - x‖ ≤ K * M * ‖b‖ / α := by
    intro T hT
    have hftc : ∫ t in (0 : ℝ)..T, g t = w T - w 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hw_deriv t)
        (hg_cont.intervalIntegrable 0 T)
    have hw0 : w 0 = x := by simp [w, γ]
    rw [hw0] at hftc
    have hnorm_g : ∀ t ∈ Icc (0 : ℝ) T,
        ‖g t‖ ≤ (K * M * ‖b‖) * Real.exp (-α * t) := fun t ht ↦ by
      have hsat_le : ‖sat M ⟪k, γ t⟫ • b‖ ≤ M * ‖b‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_sat_le hM _) (norm_nonneg b)
      calc ‖g t‖
          ≤ ‖exp (t • L')‖ * ‖sat M ⟪k, γ t⟫ • b‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (K * Real.exp (-α * t)) * (M * ‖b‖) :=
            mul_le_mul (hdecay t ht.1) hsat_le (norm_nonneg _)
              (mul_nonneg hK.le (Real.exp_nonneg _))
        _ = (K * M * ‖b‖) * Real.exp (-α * t) := by ring
    have hint_le : ∫ t in (0 : ℝ)..T, ‖g t‖ ≤
        ∫ t in (0 : ℝ)..T, (K * M * ‖b‖) * Real.exp (-α * t) :=
      intervalIntegral.integral_mono_on hT (hg_cont.norm.intervalIntegrable 0 T)
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          _).intervalIntegrable 0 T)
        hnorm_g
    have hint_exp : ∫ t in (0 : ℝ)..T, Real.exp (-α * t) = (1 - Real.exp (-α * T)) / α := by
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
          HasDerivAt (fun s ↦ -Real.exp (-α * s) / α) (Real.exp (-α * t)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s ↦ -α * s) (-α) t := by
          simpa using (hasDerivAt_id t).const_mul (-α)
        have h2 : HasDerivAt (fun s ↦ Real.exp (-α * s)) (Real.exp (-α * t) * (-α)) t :=
          h1.exp
        have h3 := (h2.neg).div_const α
        convert h3 using 1
        field_simp [hα.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
      simp only [mul_zero, Real.exp_zero]
      ring
    calc ‖w T - x‖
        = ‖∫ t in (0 : ℝ)..T, g t‖ := by rw [hftc]
      _ ≤ ∫ t in (0 : ℝ)..T, ‖g t‖ := intervalIntegral.norm_integral_le_integral_norm hT
      _ ≤ ∫ t in (0 : ℝ)..T, (K * M * ‖b‖) * Real.exp (-α * t) := hint_le
      _ = (K * M * ‖b‖) * ∫ t in (0 : ℝ)..T, Real.exp (-α * t) :=
          intervalIntegral.integral_const_mul _ _
      _ = (K * M * ‖b‖) * ((1 - Real.exp (-α * T)) / α) := by rw [hint_exp]
      _ ≤ (K * M * ‖b‖) * (1 / α) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hK.le hM) (norm_nonneg b))
          exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-α * T)]) hα.le
      _ = K * M * ‖b‖ / α := by ring
  have hw_tendsto : Tendsto w atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun t ↦ K * Real.exp (-α * t) * ‖γ t‖) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖exp (t • L') (γ t)‖
          ≤ ‖exp (t • L')‖ * ‖γ t‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ K * Real.exp (-α * t) * ‖γ t‖ :=
            mul_le_mul_of_nonneg_right (hdecay t ht) (norm_nonneg _)
    · have hexp_tend : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id)
      have hγ_norm : Tendsto (fun t ↦ ‖γ t‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (mem_attractionBasin_iff.mp hx)
      simpa using (hexp_tend.const_mul K).mul hγ_norm
  have hnorm_tend : Tendsto (fun T ↦ ‖w T - x‖) atTop (𝓝 ‖x‖) := by
    simpa only [zero_sub, norm_neg] using (hw_tendsto.sub_const x).norm
  exact le_of_tendsto hnorm_tend (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact hbound T hT)

end FlowAndBasin

/-! ### Existence of an equilibrium on a spherical basin boundary in odd dimension -/

section OddBoundaryEquilibrium

private theorem exists_fixed_on_frontier_of_odd {n : ℕ} (hodd : Odd n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b k : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M)
    (e : frontier (attractionBasin A b k hM) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (τ : ℝ) :
    ∃ x ∈ frontier (attractionBasin A b k hM), saturatedFlow A b k hM τ x = x := by
  have hn_pos : 0 < n := by
    rcases hodd with ⟨m, rfl⟩
    omega
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hn_pos⟩ (1 : ℝ), ?_⟩⟩
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn_pos⟩) h
    simp at h0
  let D := attractionBasin A b k hM
  let f : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    { toFun := fun u ↦
        e ⟨saturatedFlow A b k hM τ (e.symm u).1,
          (saturatedFlow_mem_frontier_attractionBasin_iff A b k hM τ _).mpr (e.symm u).2⟩
      continuous_toFun := by
        refine e.continuous.comp (Continuous.subtype_mk ?_ _)
        exact (continuous_saturatedFlow A b k hM).comp
          (continuous_const.prodMk (continuous_subtype_val.comp e.symm.continuous)) }
  have hhom : (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).Homotopic f := by
    refine ⟨{
      toFun := fun p ↦
        e ⟨saturatedFlow A b k hM ((p.1 : ℝ) * τ) (e.symm p.2).1,
          (saturatedFlow_mem_frontier_attractionBasin_iff A b k hM _ _).mpr (e.symm p.2).2⟩
      continuous_toFun := by
        refine e.continuous.comp (Continuous.subtype_mk ?_ _)
        have ht : Continuous (fun p : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            (p.1 : ℝ) * τ) :=
          (continuous_subtype_val.comp continuous_fst).mul continuous_const
        have hx : Continuous (fun p : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            ((e.symm p.2 : frontier D) : EuclideanSpace ℝ (Fin n))) :=
          continuous_subtype_val.comp (e.symm.continuous.comp continuous_snd)
        exact (continuous_saturatedFlow A b k hM).comp (ht.prodMk hx)
      map_zero_left := fun u ↦ by
        change e ⟨saturatedFlow A b k hM ((0 : ℝ) * τ) (e.symm u).1, _⟩ = u
        simp only [zero_mul, saturatedFlow_zero, Subtype.coe_eta, Homeomorph.apply_symm_apply]
      map_one_left := fun u ↦ by
        change e ⟨saturatedFlow A b k hM ((1 : ℝ) * τ) (e.symm u).1, _⟩ = f u
        simp only [one_mul, f, ContinuousMap.coe_mk]
    }⟩
  have hdeg : f.sphereDegree = 1 := by
    rw [← hhom.sphereDegree_eq, ContinuousMap.sphereDegree_id]
  have hne : f.sphereDegree ≠ (-1 : ℤ) ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [hdeg, finrank_euclideanSpace_fin, hodd.neg_one_pow]
    decide
  obtain ⟨u, hu⟩ := ContinuousMap.exists_eq_of_sphereDegree_ne hne
  refine ⟨(e.symm u).1, (e.symm u).2, ?_⟩
  have hu' := congrArg (fun w ↦ ((e.symm w : frontier D) : EuclideanSpace ℝ (Fin n))) hu
  simpa [f] using hu'

private theorem singleInputField_eq_zero_of_tendsto_periodic {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (b k : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M)
    {seq : ℕ → EuclideanSpace ℝ (Fin n)} {tseq : ℕ → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (htpos : ∀ j, 0 < tseq j) (httend : Tendsto tseq atTop (𝓝 0))
    (hxtend : Tendsto seq atTop (𝓝 xStar))
    (hfix : ∀ j, saturatedFlow A b k hM (tseq j) (seq j) = seq j) :
    singleInputField A b k M xStar = 0 := by
  by_contra hv_ne
  set v := singleInputField A b k M xStar
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have hinner_cont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
      ⟪singleInputField A b k M y, v⟫) :=
    (continuous_singleInputField A b k hM).inner continuous_const
  have hinner_xStar : ‖v‖ ^ 2 / 2 < ⟪singleInputField A b k M xStar, v⟫ := by
    rw [real_inner_self_eq_norm_sq]
    linarith
  have hnhds_inner : {y | ‖v‖ ^ 2 / 2 < ⟪singleInputField A b k M y, v⟫} ∈ 𝓝 xStar :=
    (isOpen_lt continuous_const hinner_cont).mem_nhds hinner_xStar
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds_inner
  have hflow_cont_at : ContinuousAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ saturatedFlow A b k hM p.1 p.2) (0, xStar) :=
    (continuous_saturatedFlow A b k hM).continuousAt
  have hflow_nhds : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ saturatedFlow A b k hM p.1 p.2) ⁻¹'
      ball xStar ε ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝 xStar := by
    rw [← nhds_prod_eq]
    refine hflow_cont_at.preimage_mem_nhds ?_
    simpa only [saturatedFlow_zero] using ball_mem_nhds xStar hε
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hflow_nhds
  obtain ⟨δ₁, hδ₁, hUsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨δ₂, hδ₂, hVsub⟩ := Metric.mem_nhds_iff.mp hV
  have hev_t : ∀ᶠ j in atTop, tseq j < δ₁ := httend.eventually (gt_mem_nhds hδ₁)
  have hev_x : ∀ᶠ j in atTop, seq j ∈ ball xStar δ₂ :=
    hxtend.eventually (ball_mem_nhds xStar hδ₂)
  obtain ⟨j, hjt, hjx⟩ := (hev_t.and hev_x).exists
  have hT_pos : 0 < tseq j := htpos j
  have hderiv_inner : ∀ s : ℝ, HasDerivAt (fun r ↦ ⟪saturatedFlow A b k hM r (seq j), v⟫)
      ⟪singleInputField A b k M (saturatedFlow A b k hM s (seq j)), v⟫ s := fun s ↦ by
    simpa using HasDerivAt.inner ℝ (hasDerivAt_saturatedFlow A b k hM (seq j) s)
      (hasDerivAt_const s v)
  have hcont_integrand : Continuous (fun s : ℝ ↦
      ⟪singleInputField A b k M (saturatedFlow A b k hM s (seq j)), v⟫) :=
    ((continuous_singleInputField A b k hM).comp
      ((continuous_saturatedFlow A b k hM).comp (continuous_id.prodMk continuous_const))).inner
      continuous_const
  have hint_zero : ∫ s in (0 : ℝ)..(tseq j),
      ⟪singleInputField A b k M (saturatedFlow A b k hM s (seq j)), v⟫ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_inner s)
      (hcont_integrand.intervalIntegrable 0 (tseq j)), saturatedFlow_zero, hfix j, sub_self]
  have hint_ge : ∫ _ in (0 : ℝ)..(tseq j), (‖v‖ ^ 2 / 2) ≤
      ∫ s in (0 : ℝ)..(tseq j),
        ⟪singleInputField A b k M (saturatedFlow A b k hM s (seq j)), v⟫ := by
    refine intervalIntegral.integral_mono_on hT_pos.le
      (continuous_const.intervalIntegrable 0 (tseq j))
      (hcont_integrand.intervalIntegrable 0 (tseq j)) ?_
    intro s hs
    have hsU : s ∈ U := hUsub (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt hjt)
    have hxV : seq j ∈ V := hVsub hjx
    have hmem_pre := hUV (Set.mk_mem_prod hsU hxV)
    rw [Set.mem_preimage] at hmem_pre
    exact (hε_sub hmem_pre).le
  rw [hint_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
  have hpos_prod : 0 < tseq j * (‖v‖ ^ 2 / 2) := mul_pos hT_pos (half_pos hv_pos)
  linarith

/-- If `n` is odd and the boundary of the attraction basin `∂D` is homeomorphic to `S^{n-1}(1)`,
then the saturated vector field admits an equilibrium point on `∂D` (`ms.tex:237-239`). -/
theorem exists_equilibrium_on_frontier_attractionBasin_of_odd {n : ℕ} (hodd : Odd n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b k : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hM : 0 ≤ M)
    (e : frontier (attractionBasin A b k hM) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∃ x ∈ frontier (attractionBasin A b k hM), singleInputField A b k M x = 0 := by
  have hfix : ∀ m : ℕ, ∃ x ∈ frontier (attractionBasin A b k hM),
      saturatedFlow A b k hM (1 / ((m : ℝ) + 1)) x = x :=
    fun m ↦ exists_fixed_on_frontier_of_odd hodd A b k hM e (1 / ((m : ℝ) + 1))
  choose seq hseq_mem hseq_fix using hfix
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : CompactSpace (frontier (attractionBasin A b k hM)) := e.symm.compactSpace
  have hcomp_fr : IsCompact (frontier (attractionBasin A b k hM)) :=
    isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨xStar, hxStar, φ, hφ_mono, hφ_tend⟩ := hcomp_fr.tendsto_subseq hseq_mem
  refine ⟨xStar, hxStar, singleInputField_eq_zero_of_tendsto_periodic A b k hM
    (seq := fun j ↦ seq (φ j)) (tseq := fun j ↦ 1 / ((φ j : ℝ) + 1))
    (fun j ↦ by positivity) ?_ hφ_tend (fun j ↦ hseq_fix (φ j))⟩
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop

end OddBoundaryEquilibrium

/-! ### Section 4 Example `(5)` and 2D Even-Dimension Witness -/

section Examples

/-- System matrix `A` of the Section 4 three-dimensional example (`ms.tex:246-252`). -/
def exampleA : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -3, 0; 3, 1, 0; 0, 0, 4]

theorem exampleA_def : exampleA = !![1, -3, 0; 3, 1, 0; 0, 0, 4] := by
  rfl

/-- Input vector `b` of the Section 4 example (`ms.tex:253-258`). -/
def exampleB : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 2, 4]

theorem exampleB_def : exampleB = WithLp.toLp 2 ![1, 2, 4] := by
  rfl

/-- Feedback gain vector `k` of the Section 4 example (`ms.tex:259`). -/
def exampleK : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![7 / 3, -4 / 3, -35 / 12]

theorem exampleK_def : exampleK = WithLp.toLp 2 ![7 / 3, -4 / 3, -35 / 12] := by
  rfl

/-- First sample point `p_1 = (-1.080860, -0.487008, -0.804244)` (`ms.tex:273`). -/
def exampleP1 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-1080860 / 1000000, -487008 / 1000000, -804244 / 1000000]

theorem exampleP1_def :
    exampleP1 = WithLp.toLp 2 ![-1080860 / 1000000, -487008 / 1000000, -804244 / 1000000] := by
  rfl

/-- Second sample point `p_2 = (0.514148, -0.183494, 0.797384)` (`ms.tex:274`). -/
def exampleP2 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![514148 / 1000000, -183494 / 1000000, 797384 / 1000000]

theorem exampleP2_def :
    exampleP2 = WithLp.toLp 2 ![514148 / 1000000, -183494 / 1000000, 797384 / 1000000] := by
  rfl

/-- Midpoint `p_3 = (-0.283356, -0.335251, -0.003430)` of `p_1` and `p_2` (`ms.tex:275`). -/
def exampleP3 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-283356 / 1000000, -335251 / 1000000, -3430 / 1000000]

theorem exampleP3_def :
    exampleP3 = WithLp.toLp 2 ![-283356 / 1000000, -335251 / 1000000, -3430 / 1000000] := by
  rfl

/-- Characteristic polynomial of `exampleA`: `(X - 4) ((X - 1)^2 + 9)`. -/
theorem charpoly_exampleA :
    exampleA.charpoly = (X - C 4) * ((X - C 1) ^ 2 + C 9) := by
  rw [exampleA_def]
  refine Polynomial.funext fun x ↦ ?_
  simp [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix]
  ring

/-- `exampleA` is anti-stable: its eigenvalues are `4` and `1 ± 3i`, all with positive real
part. -/
theorem isAntiStable_exampleA : IsAntiStable exampleA := by
  rw [isAntiStable_iff]
  intro z hz
  rw [charpoly_exampleA, map_mul, map_sub, map_add, map_pow, map_sub, aeval_X, aeval_C, aeval_C,
    aeval_C, mul_eq_zero] at hz
  rcases hz with h1 | h2
  · have hz4 : z = 4 := by
      have := sub_eq_zero.mp h1
      simpa using this
    rw [hz4]
    norm_num
  · have hfac : (z - 1 - 3 * Complex.I) * (z - 1 + 3 * Complex.I) = 0 := by
      have hsq : (z - 1) ^ 2 + 9 = 0 := by simpa using h2
      calc (z - 1 - 3 * Complex.I) * (z - 1 + 3 * Complex.I)
          = (z - 1) ^ 2 - 9 * Complex.I ^ 2 := by ring
        _ = (z - 1) ^ 2 + 9 := by rw [Complex.I_sq]; ring
        _ = 0 := hsq
    rcases mul_eq_zero.mp hfac with ha | hb
    · have hz1 : z = 1 + 3 * Complex.I := by linear_combination ha
      rw [hz1]
      simp
    · have hz2 : z = 1 - 3 * Complex.I := by linear_combination hb
      rw [hz2]
      simp

private theorem closedLoopMatrix_example_eq :
    closedLoopMatrix exampleA exampleB exampleK =
      !![10 / 3, -13 / 3, -35 / 12; 23 / 3, -5 / 3, -35 / 6; 28 / 3, -16 / 3, -23 / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [closedLoopMatrix_def, exampleA_def, exampleB_def, exampleK_def] <;>
    norm_num

/-- Characteristic polynomial of `A + b k^T` in the Section 4 example: `(X + 1)(X + 2)(X + 3)`
(`ms.tex:261`). -/
theorem charpoly_exampleClosedLoop :
    (closedLoopMatrix exampleA exampleB exampleK).charpoly =
      (X + C 1) * (X + C 2) * (X + C 3) := by
  rw [closedLoopMatrix_example_eq]
  refine Polynomial.funext fun x ↦ ?_
  simp [Matrix.charpoly, Matrix.det_fin_three, Matrix.charmatrix]
  ring

/-- The closed-loop matrix `A + b k^T` of the Section 4 example is Hurwitz stable
(`ms.tex:261`). -/
theorem isHurwitzStable_exampleClosedLoop :
    (closedLoopMatrix exampleA exampleB exampleK).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [charpoly_exampleClosedLoop] at hz
  simp only [map_mul, map_add, aeval_X, map_one, map_ofNat, mul_eq_zero] at hz
  rcases hz with (h1 | h2) | h3
  · have : z = -1 := by linear_combination h1
    rw [this]; norm_num
  · have : z = -2 := by linear_combination h2
    rw [this]; norm_num
  · have : z = -3 := by linear_combination h3
    rw [this]; norm_num

/-- `exampleP3` is the exact midpoint of `exampleP1` and `exampleP2` (`ms.tex:277`). -/
theorem exampleP3_eq_midpoint :
    exampleP3 = (1 / 2 : ℝ) • (exampleP1 + exampleP2) := by
  ext i
  fin_cases i <;>
    simp [exampleP1_def, exampleP2_def, exampleP3_def] <;>
    norm_num

/-- Two-dimensional anti-stable open-loop matrix `diag(1, 2)`. -/
def example2DA : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, 2]

theorem example2DA_def : example2DA = !![1, 0; 0, 2] := by
  rfl

/-- Two-dimensional input vector `(1, 1)^T`. -/
def example2DB : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

theorem example2DB_def : example2DB = WithLp.toLp 2 ![1, 1] := by
  rfl

/-- Two-dimensional stabilizing feedback gain `(4, -9)`. -/
def example2DK : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![4, -9]

theorem example2DK_def : example2DK = WithLp.toLp 2 ![4, -9] := by
  rfl

/-- Characteristic polynomial of `example2DA`: `(X - 1)(X - 2)`. -/
theorem charpoly_example2DA :
    example2DA.charpoly = (X - C 1) * (X - C 2) := by
  rw [example2DA_def, Matrix.charpoly, Matrix.det_fin_two]
  simp [Matrix.charmatrix]

/-- `example2DA` is anti-stable (eigenvalues `1` and `2`). -/
theorem isAntiStable_example2DA : IsAntiStable example2DA := by
  rw [isAntiStable_iff]
  intro z hz
  rw [charpoly_example2DA] at hz
  simp only [map_mul, map_sub, aeval_X, map_one, map_ofNat, mul_eq_zero] at hz
  rcases hz with h1 | h2
  · have : z = 1 := by linear_combination h1
    rw [this]; norm_num
  · have : z = 2 := by linear_combination h2
    rw [this]; norm_num

private theorem closedLoopMatrix_example2D_eq :
    closedLoopMatrix example2DA example2DB example2DK = !![5, -9; 4, -7] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [closedLoopMatrix_def, example2DA_def, example2DB_def, example2DK_def] <;>
    norm_num

/-- Characteristic polynomial of the 2D closed-loop matrix `example2DA + example2DB · example2DK^T`:
`(X + 1)^2`. -/
theorem charpoly_example2DClosedLoop :
    (closedLoopMatrix example2DA example2DB example2DK).charpoly = (X + C 1) ^ 2 := by
  rw [closedLoopMatrix_example2D_eq]
  refine Polynomial.funext fun x ↦ ?_
  simp [Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix]
  ring

/-- The 2D closed-loop matrix is Hurwitz stable (double eigenvalue `-1`). -/
theorem isHurwitzStable_example2DClosedLoop :
    (closedLoopMatrix example2DA example2DB example2DK).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [charpoly_example2DClosedLoop] at hz
  simp only [map_pow, map_add, aeval_X, map_one, pow_eq_zero_iff', ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, and_true] at hz
  have : z = -1 := by linear_combination hz
  rw [this]; norm_num

end Examples

end Papers.arxiv_2101_07474

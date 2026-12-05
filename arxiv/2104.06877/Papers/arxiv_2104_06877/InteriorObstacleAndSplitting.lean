/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhi Li, Hongyu Liu, Lan Tang, Jiangwen
   Wang, "Boundary homogenization of a class of obstacle problems", arXiv:2104.06877v1,
   https://arxiv.org/abs/2104.06877. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06877.EnergyAndObstacle

import PaperLib.Analysis.EllipticBoundarySystems.ShearChart
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Trace Locality, Weighted Bilinear Energy Splitting, and Interior Obstacle Admissibility

Sound variational and trace-theoretic building blocks from `arXiv:2104.06877v1` independent of the
refuted corrector statement (`Proposition \ref{prop}`):

1. **Open-set interior-to-frontier trace locality**:
   `frontierTraceEuclidL_eq_zero_of_value_ae_eq_zero_on_inter_open`,
   `frontierTraceEuclidL_nonneg_of_value_nonneg_on_inter_open`, and
   `frontierTraceEuclidL_le_of_value_ae_le_inter_open`.
2. **Weighted gradient bilinear form and shifted obstacle energy decomposition**:
   `symMatrixBilin`, `symMatrixBilin_eq_integral`, `symMatrixBilin_self`,
   `tendsto_symMatrixBilin_of_tendsto_toWeakSpace`, and `symMatrixEnergy_shifted_split`.
3. **Interior perforation obstacle set $K^{\mathrm{int}}_\epsilon$, minimizer existence, and
   geometric separation from $\Gamma$**:
   `interiorObstacleAdmissibleSet`, `interiorObstacleAdmissibleSet_subset_obstacleAdmissibleSet`,
   `convex_interiorObstacleAdmissibleSet`, `isClosed_interiorObstacleAdmissibleSet`,
   `existsUnique_interiorMicroMinimizer`,
   `nonempty_interiorObstacleAdmissibleSet_of_cutoff`, and
   `eventually_disjoint_interiorPerforationSet_of_tendsto_zero`.

## Main declarations

* `Papers.arxiv_2104_06877.frontierTraceEuclidL_eq_zero_of_value_ae_eq_zero_on_inter_open`
* `Papers.arxiv_2104_06877.frontierTraceEuclidL_nonneg_of_value_nonneg_on_inter_open`
* `Papers.arxiv_2104_06877.frontierTraceEuclidL_le_of_value_ae_le_inter_open`
* `Papers.arxiv_2104_06877.symMatrixBilin`
* `Papers.arxiv_2104_06877.symMatrixEnergy_shifted_split`
* `Papers.arxiv_2104_06877.interiorObstacleAdmissibleSet`
* `Papers.arxiv_2104_06877.interiorObstacleAdmissibleSet_subset_obstacleAdmissibleSet`
* `Papers.arxiv_2104_06877.existsUnique_interiorMicroMinimizer`
* `Papers.arxiv_2104_06877.nonempty_interiorObstacleAdmissibleSet_of_cutoff`
* `Papers.arxiv_2104_06877.eventually_disjoint_interiorPerforationSet_of_tendsto_zero`

## Source correspondence

* `main.tex` (`arXiv:2104.06877v1`, Sections 1–2):
  perforated geometry ``, obstacle sets ``, and
  recovery/separation constructions around `Theorem \ref{thm}` (`main.tex:288, 296, 477-482`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2104_06877

open EllipticPDE TauCeti TauCeti.PDE

/-! ### 1. Open-Set Interior-to-Frontier Trace Locality -/

section OpenTraceLocality

variable {n : ℕ}

private noncomputable def ratCenter (q : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (q i : ℝ))

private lemma exists_rat_ball_cover_of_isOpen {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ∃ (q : Fin n → ℚ) (m : ℕ),
      closedBall (ratCenter q) (1 / ((m : ℝ) + 1)) ⊆ U ∧
        x ∈ ball (ratCenter q) ((1 / ((m : ℝ) + 1)) / 2) := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < δ / 2)
  set r : ℝ := 1 / ((m : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < δ / 2 := hm
  set η : ℝ := (r / 2) / ((n : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  have hrat : ∀ i : Fin n, ∃ q_i : ℚ, |x i - (q_i : ℝ)| < η := fun i ↦ by
    obtain ⟨q_i, hq1, hq2⟩ := exists_rat_btwn (show x i - η < x i + η by linarith)
    exact ⟨q_i, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q hq using hrat
  have hdist : dist x (ratCenter q) < r / 2 := by
    rw [dist_eq_norm]
    have hsq : ‖x - ratCenter q‖ ^ 2 < (r / 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hsum_lt : ∑ i : Fin n, ‖(x - ratCenter q) i‖ ^ 2 ≤
          ∑ _ : Fin n, η ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : ‖(x - ratCenter q) i‖ ≤ η := by
          simpa [ratCenter, Real.norm_eq_abs] using (hq i).le
        exact (sq_le_sq₀ (norm_nonneg _) hη_pos.le).mpr hi
      have hcard : ∑ _ : Fin n, η ^ 2 = (n : ℝ) * η ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hn_lt : (n : ℝ) < ((n : ℝ) + 1) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hmul_lt : (n : ℝ) * η ^ 2 < ((n : ℝ) + 1) ^ 2 * η ^ 2 :=
        mul_lt_mul_of_pos_right hn_lt (sq_pos_of_pos hη_pos)
      have heq : ((n : ℝ) + 1) ^ 2 * η ^ 2 = (r / 2) ^ 2 := by
        dsimp only [η]
        field_simp
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  refine ⟨q, m, fun y hy ↦ hδ_sub ?_, ?_⟩
  · rw [mem_ball]
    have hyr : dist y (ratCenter q) ≤ r := mem_closedBall.mp hy
    calc dist y x ≤ dist y (ratCenter q) + dist (ratCenter q) x := dist_triangle _ _ _
      _ = dist y (ratCenter q) + dist x (ratCenter q) := by rw [dist_comm (ratCenter q) x]
      _ < r + r / 2 := add_lt_add_of_le_of_lt hyr hdist
      _ < δ / 2 + δ / 4 := by linarith
      _ < δ := by linarith
  · change dist x (ratCenter q) < r / 2
    exact hdist

/-- If `u ∈ W^{1,2}(D)` vanishes a.e. on `U ∩ D` for an open set `U ⊆ ℝ^n`, then its frontier
trace vanishes `σ_∂`-a.e. on `U`. -/
theorem frontierTraceEuclidL_eq_zero_of_value_ae_eq_zero_on_inter_open (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {u : W1p volume D 2}
    (hu : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ U → W1p.value u x = 0) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ U → frontierTraceEuclidL hd hD u x = 0 := by
  let S := {p : (Fin n → ℚ) × ℕ | closedBall (ratCenter p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ U}
  have hball_ae : ∀ p : S,
      ∀ᵐ x ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))),
        x ∈ ball (ratCenter p.1.1) ((1 / ((p.1.2 : ℝ) + 1)) / 2) →
          frontierTraceEuclidL hd hD u x = 0 := by
    rintro ⟨⟨q, m⟩, hp⟩
    set r : ℝ := 1 / ((m : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    have hsub : closedBall (ratCenter q) (r / 2) ⊆ ball (ratCenter q) r :=
      closedBall_subset_ball (by linarith)
    obtain ⟨χ, M, hχ, _, hχ1, _, hχts, hM0, hχM, hgM⟩ :=
      isCompact_closedBall (ratCenter q) (r / 2) |>.exists_contDiff_cutoff_with_bounds
        isOpen_ball hsub
    have hval0 : W1p.value (0 : W1p volume D 2) = 0 := by
      rw [← W1p.valueL_apply (mu := volume) (Omega := D) (p := 2) 0, map_zero]
    have hprod_zero :
        W1p.contDiffSMul χ hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgM x) u = 0 := by
      refine W1p.ext_value (Lp.ext ?_)
      filter_upwards [W1p.value_contDiffSMul_ae hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgM x) u,
        hu, Lp.coeFn_zero ℝ 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))]
        with x hx hux hz
      rw [hx, smul_eq_mul, hval0, hz, Pi.zero_apply]
      by_cases hxU : x ∈ U
      · rw [hux hxU, mul_zero]
      · have hnot : x ∉ tsupport χ := fun hts ↦ hxU (hp (ball_subset_closedBall (hχts hts)))
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    have htr := frontierTraceEuclidL_contDiffSMul_ae hd hD hχ hM0
      (fun x _ ↦ hχM x) (fun x _ ↦ hgM x) u
    rw [hprod_zero, map_zero] at htr
    filter_upwards [htr, Lp.coeFn_zero ℝ 2
      (euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))))] with x htx hz hxball
    have hx1 : χ x = 1 := interior_subset (hχ1 (ball_subset_closedBall hxball))
    have hmul : χ x * frontierTraceEuclidL hd hD u x = 0 := by
      rw [hz, Pi.zero_apply] at htx
      exact htx.symm
    rwa [hx1, one_mul] at hmul
  filter_upwards [ae_all_iff.mpr hball_ae] with x hxall hxU
  obtain ⟨q, m, hsub, hxball⟩ := exists_rat_ball_cover_of_isOpen hU hxU
  exact hxall ⟨(q, m), hsub⟩ hxball

/-- If `u ∈ W^{1,2}(D)` satisfies `0 ≤ u` a.e. on `U ∩ D` for an open set `U ⊆ ℝ^n`, then
`0 ≤ frontierTraceEuclidL hd hD u` `σ_∂`-a.e. on `U`. -/
theorem frontierTraceEuclidL_nonneg_of_value_nonneg_on_inter_open (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {u : W1p volume D 2}
    (hu : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ U → 0 ≤ W1p.value u x) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ U → 0 ≤ frontierTraceEuclidL hd hD u x := by
  let S := {p : (Fin n → ℚ) × ℕ | closedBall (ratCenter p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ U}
  have hball_ae : ∀ p : S,
      ∀ᵐ x ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))),
        x ∈ ball (ratCenter p.1.1) ((1 / ((p.1.2 : ℝ) + 1)) / 2) →
          0 ≤ frontierTraceEuclidL hd hD u x := by
    rintro ⟨⟨q, m⟩, hp⟩
    set r : ℝ := 1 / ((m : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    have hsub : closedBall (ratCenter q) (r / 2) ⊆ ball (ratCenter q) r :=
      closedBall_subset_ball (by linarith)
    obtain ⟨χ, M, hχ, hχr, hχ1, _, hχts, hM0, hχM, hgM⟩ :=
      isCompact_closedBall (ratCenter q) (r / 2) |>.exists_contDiff_cutoff_with_bounds
        isOpen_ball hsub
    set v := W1p.contDiffSMul χ hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgM x) u
    have hv_nn : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
        0 ≤ W1p.value v x := by
      filter_upwards [W1p.value_contDiffSMul_ae hχ hM0 (fun x _ ↦ hχM x) (fun x _ ↦ hgM x) u,
        hu] with x hx hux
      rw [hx, smul_eq_mul]
      by_cases hxU : x ∈ U
      · exact mul_nonneg (hχr (mem_range_self x)).1 (hux hxU)
      · have hnot : x ∉ tsupport χ := fun hts ↦ hxU (hp (ball_subset_closedBall (hχts hts)))
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    have htr_v := frontierTraceEuclidL_nonneg_ae_of_nonneg_ae hd hD v hv_nn
    have htr_eq := frontierTraceEuclidL_contDiffSMul_ae hd hD hχ hM0
      (fun x _ ↦ hχM x) (fun x _ ↦ hgM x) u
    filter_upwards [htr_v, htr_eq] with x hxv hxeq hxball
    have hx1 : χ x = 1 := interior_subset (hχ1 (ball_subset_closedBall hxball))
    have hmul : 0 ≤ χ x * frontierTraceEuclidL hd hD u x := hxeq ▸ hxv
    rwa [hx1, one_mul] at hmul
  filter_upwards [ae_all_iff.mpr hball_ae] with x hxall hxU
  obtain ⟨q, m, hsub, hxball⟩ := exists_rat_ball_cover_of_isOpen hU hxU
  exact hxall ⟨(q, m), hsub⟩ hxball

/-- Interior-to-frontier monotonicity on an open set `U`: if `u ≤ v` a.e. on `U ∩ D`, then
`frontierTraceEuclidL hd hD u ≤ frontierTraceEuclidL hd hD v` `σ_∂`-a.e. on `U`. -/
theorem frontierTraceEuclidL_le_of_value_ae_le_inter_open (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {u v : W1p volume D 2}
    (huv : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ U → W1p.value u x ≤ W1p.value v x) :
    ∀ᵐ x ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ U → frontierTraceEuclidL hd hD u x ≤ frontierTraceEuclidL hd hD v x := by
  have hdiff : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ U → 0 ≤ W1p.value (v - u) x := by
    filter_upwards [W1p.value_sub_ae v u, huv] with x hsub hle hxU
    rw [hsub, Pi.sub_apply]
    exact sub_nonneg.mpr (hle hxU)
  have htr := frontierTraceEuclidL_nonneg_of_value_nonneg_on_inter_open hd hD hU hdiff
  filter_upwards [htr, Lp.coeFn_sub (frontierTraceEuclidL hd hD v)
    (frontierTraceEuclidL hd hD u)] with x hx hsub hxU
  have h1 : 0 ≤ (frontierTraceEuclidL hd hD v - frontierTraceEuclidL hd hD u) x := by
    simpa [map_sub] using hx hxU
  rw [hsub, Pi.sub_apply] at h1
  linarith

end OpenTraceLocality

/-! ### 2. Weighted Gradient Bilinear Pairing and Shifted Energy Identity -/

section BilinearAndSplit

variable {n : ℕ}

/-- Continuous bilinear gradient pairing `∫_D ⟪γ ∇u, γ ∇v⟫ dx` on `W^{1,2}(D)`. -/
def symMatrixBilin {D : Opens (EuclideanSpace ℝ (Fin n))}
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))))) :
    W1p volume D 2 →L[ℝ] W1p volume D 2 →L[ℝ] ℝ :=
  let ha_meas : AEStronglyMeasurable (fun x ↦ (γ x)ᵀ * γ x)
      (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Continuous.comp_aestronglyMeasurable
      (by fun_prop : Continuous (Matrix.transpose :
        Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ))
      hγ_meas).mul hγ_meas
  let hcoeff : MemLp (fun x ↦ energyIntegrand ((γ x)ᵀ * γ x) 0 0) ⊤
      (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))) :=
    memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) (sq_nonneg b)
      ha_meas aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx η ξ ↦ hγ.uniformlyEllipticOn_sq.upper_bound hx η ξ)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  energyFormH1L hcoeff

/-- Integral evaluation `symMatrixBilin hγ hγ_meas u v = ∫_D ⟪γ ∇u, γ ∇v⟫ dx`. -/
theorem symMatrixBilin_eq_integral {D : Opens (EuclideanSpace ℝ (Fin n))}
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (u v : W1p volume D 2) :
    symMatrixBilin hγ hγ_meas u v =
      ∫ x in (D : Set (EuclideanSpace ℝ (Fin n))),
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient u x),
          Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient v x)⟫_ℝ := by
  dsimp only [symMatrixBilin]
  rw [energyFormH1L_apply]
  change energyFormH1 (fun x ↦ (γ x)ᵀ * γ x) 0 0 u v = _
  rw [energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [matrixBilinearForm_apply, ← Matrix.inner_toEuclideanCLM, map_mul, mul_apply_eq_comp,
    ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.adjoint_toEuclideanCLM,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- Diagonal evaluation `symMatrixBilin hγ hγ_meas u u = symMatrixEnergy γ D u`. -/
theorem symMatrixBilin_self {D : Opens (EuclideanSpace ℝ (Fin n))}
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (u : W1p volume D 2) :
    symMatrixBilin hγ hγ_meas u u = symMatrixEnergy γ D u := by
  rw [symMatrixBilin_eq_integral, symMatrixEnergy_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact real_inner_self_eq_norm_sq _

/-- Weak continuity of `v ↦ symMatrixBilin hγ hγ_meas u v`. -/
theorem tendsto_symMatrixBilin_of_tendsto_toWeakSpace {D : Opens (EuclideanSpace ℝ (Fin n))}
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (u : W1p volume D 2) {v : ℕ → W1p volume D 2} {v_lim : W1p volume D 2}
    (hv : Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D 2) (v m)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume D 2) v_lim))) :
    Tendsto (fun m ↦ symMatrixBilin hγ hγ_meas u (v m)) atTop
      (𝓝 (symMatrixBilin hγ hγ_meas u v_lim)) :=
  (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hv) (symMatrixBilin hγ hγ_meas u)

private lemma bilin_sub_self_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (Q : E → ℝ)
    (hBsym : ∀ x y, B x y = B y x) (hBeq : ∀ x, Q x = B x x) (z w : E) :
    Q (z - w) = Q z + Q w - 2 * B z w := by
  rw [hBeq (z - w), hBeq z, hBeq w]
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]
  rw [hBsym w z]
  ring

private lemma symMatrixEnergy_shifted_split_aux {D : Opens (EuclideanSpace ℝ (Fin n))}
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    (φW u : W1p volume D 2) :
    symMatrixEnergy γ D u =
      symMatrixEnergy γ D (φW + W1p.posPart ENNReal.ofNat_ne_top (u - φW)) +
        symMatrixEnergy γ D (W1p.negPart ENNReal.ofNat_ne_top (u - φW)) -
        2 * symMatrixBilin hγ hγ_meas φW (W1p.negPart ENNReal.ofNat_ne_top (u - φW)) := by
  let vp := W1p.posPart ENNReal.ofNat_ne_top (u - φW)
  let w := W1p.negPart ENNReal.ofNat_ne_top (u - φW)
  let z := φW + vp
  have huv_eq : u = z - w := by
    change u = (φW + vp) - w
    rw [add_sub_assoc, W1p.posPart_sub_negPart ENNReal.ofNat_ne_top (u - φW), add_sub_cancel]
  have hadd_grad : W1p.gradient z = W1p.gradient φW + W1p.gradient vp := by
    change W1p.gradient (φW + vp) = W1p.gradient φW + W1p.gradient vp
    rw [← W1p.gradientL_apply, map_add, W1p.gradientL_apply, W1p.gradientL_apply]
  have hbilin : symMatrixBilin hγ hγ_meas z w = symMatrixBilin hγ hγ_meas φW w := by
    rw [symMatrixBilin_eq_integral, symMatrixBilin_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (W1p.gradient φW) (W1p.gradient vp),
      W1p.gradient_posPart_ae ENNReal.ofNat_ne_top (u - φW),
      W1p.gradient_negPart_ae ENNReal.ofNat_ne_top (u - φW)] with x hadd hgp hgn
    change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient z x),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient w x)⟫_ℝ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient φW x),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (γ x) (W1p.gradient w x)⟫_ℝ
    rw [hadd_grad, hadd, Pi.add_apply, hgp, hgn, map_add, inner_add_left]
    by_cases hlt : W1p.value (u - φW) x < 0
    · have hgp0 : ({y | 0 < W1p.value (u - φW) y}.indicator
          (⇑(W1p.gradient (u - φW))) x) = 0 := by
        rw [indicator_of_notMem]
        exact not_lt.mpr hlt.le
      simp only [hgp0, map_zero, inner_zero_left, add_zero]
    · have hgn0 : ({y | W1p.value (u - φW) y < 0}.indicator
          (⇑(W1p.gradient (u - φW))) x) = 0 := by
        rw [indicator_of_notMem]
        exact hlt
      simp only [hgn0, neg_zero, map_zero, inner_zero_right, add_zero]
  obtain ⟨B, hB⟩ :
      ∃ B : W1p volume D 2 →L[ℝ] W1p volume D 2 →L[ℝ] ℝ,
        B = symMatrixBilin hγ hγ_meas := ⟨_, rfl⟩
  have hBsym : ∀ x y : W1p volume D 2, B x y = B y x := fun x y ↦ by
    rw [hB, symMatrixBilin_eq_integral, symMatrixBilin_eq_integral]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    exact real_inner_comm _ _
  have hBeq : ∀ x : W1p volume D 2, symMatrixEnergy γ D x = B x x := fun x ↦ by
    rw [hB]
    exact (symMatrixBilin_self hγ hγ_meas x).symm
  have hBz : B z w = symMatrixBilin hγ hγ_meas φW w :=
    (congrArg (fun F : W1p volume D 2 →L[ℝ] W1p volume D 2 →L[ℝ] ℝ ↦ F z w) hB).trans hbilin
  exact calc symMatrixEnergy γ D u
      = symMatrixEnergy γ D (z - w) := congrArg (symMatrixEnergy γ D) huv_eq
    _ = symMatrixEnergy γ D z + symMatrixEnergy γ D w - 2 * B z w :=
        bilin_sub_self_eq B (symMatrixEnergy γ D) hBsym hBeq z w
    _ = symMatrixEnergy γ D z + symMatrixEnergy γ D w -
          2 * symMatrixBilin hγ hγ_meas φW w :=
        congrArg (fun t ↦ symMatrixEnergy γ D z + symMatrixEnergy γ D w - 2 * t) hBz

/-- Shifted orthogonal-gradient energy decomposition around an obstacle `φ ∈ C^∞(ℝ^n)`:
with `v = u - φ`, `z = φ + v⁺`, and `w = v⁻`,
`symMatrixEnergy γ D u = symMatrixEnergy γ D z + symMatrixEnergy γ D w - 2 * symMatrixBilin φ w`.
-/
theorem symMatrixEnergy_shifted_split {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (u : W1p volume D 2) :
    let φW := sobolevOfContDiff hD hφ
    let v := u - φW
    let z := φW + W1p.posPart ENNReal.ofNat_ne_top v
    let w := W1p.negPart ENNReal.ofNat_ne_top v
    symMatrixEnergy γ D u =
      symMatrixEnergy γ D z + symMatrixEnergy γ D w - 2 * symMatrixBilin hγ hγ_meas φW w :=
  symMatrixEnergy_shifted_split_aux hγ hγ_meas (sobolevOfContDiff hD hφ) u

end BilinearAndSplit

/-! ### 3. Interior Perforation Obstacle Set, Minimizers, and Separation -/

section InteriorAdmissible

variable {n : ℕ}

/-- Interior-perforation obstacle admissible set
$K^{\mathrm{int}}_\epsilon = \{ v \in H^1(D) : v|_\Gamma = \psi \text{ and }
v \ge \varphi \text{ a.e. on } T_\epsilon \}$. -/
@[expose] def interiorObstacleAdmissibleSet (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (ψ φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (T_ε : Set (EuclideanSpace ℝ (Fin n))) :
    Set (W1p volume D 2) :=
  {v | v - sobolevOfContDiff hD hψ ∈ scalarMixedDirichletSubmodule hd hD Γ ∧
    ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ T_ε → φ x ≤ W1p.value v x}

/-- Membership characterization for `interiorObstacleAdmissibleSet`. -/
@[simp]
theorem mem_interiorObstacleAdmissibleSet_iff (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ : Set (EuclideanSpace ℝ (Fin n))} {ψ φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {hψ : ContDiff ℝ ∞ ψ} {T_ε : Set (EuclideanSpace ℝ (Fin n))} {v : W1p volume D 2} :
    v ∈ interiorObstacleAdmissibleSet hd hD Γ ψ φ hψ T_ε ↔
      v ∈ homogenizedAdmissibleSet hd hD Γ ψ hψ ∧
        ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
          x ∈ T_ε → φ x ≤ W1p.value v x := Iff.rfl

/-- Whenever `T_ε` contains `U ∩ D` for an open set `U ⊇ S_ε`, every element of
`interiorObstacleAdmissibleSet` has frontier trace `≥ φ` `σ_∂`-a.e. on `S_ε`, hence lies in
`obstacleAdmissibleSet`. -/
theorem interiorObstacleAdmissibleSet_subset_obstacleAdmissibleSet (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (ψ φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ)
    {U T_ε S_ε : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hT : U ∩ (D : Set (EuclideanSpace ℝ (Fin n))) ⊆ T_ε) (hS : S_ε ⊆ U) :
    interiorObstacleAdmissibleSet hd hD Γ ψ φ hψ T_ε ⊆
      obstacleAdmissibleSet hd hD Γ ψ φ hψ S_ε := by
  intro v hv
  rw [mem_interiorObstacleAdmissibleSet_iff] at hv
  rw [mem_obstacleAdmissibleSet_iff]
  refine ⟨hv.1, ?_⟩
  have hle : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ U → W1p.value (sobolevOfContDiff hD hφ) x ≤ W1p.value v x := by
    filter_upwards [value_sobolevOfContDiff_ae hD hφ, hv.2,
      ae_restrict_mem D.isOpen.measurableSet] with x hφv hvT hxD hxU
    rw [hφv]
    exact hvT (hT ⟨hxU, hxD⟩)
  have htr := frontierTraceEuclidL_le_of_value_ae_le_inter_open hd hD hU hle
  filter_upwards [htr, frontierTraceEuclidL_sobolevOfContDiff_ae hd hD hφ] with x htr_le hφtr hxS
  rw [← hφtr]
  exact htr_le (hS hxS)

/-- `interiorObstacleAdmissibleSet` is convex. -/
theorem convex_interiorObstacleAdmissibleSet (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (ψ φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (T_ε : Set (EuclideanSpace ℝ (Fin n))) :
    Convex ℝ (interiorObstacleAdmissibleSet hd hD Γ ψ φ hψ T_ε) := by
  intro u hu v hv s t hs ht hst
  rw [mem_interiorObstacleAdmissibleSet_iff] at hu hv ⊢
  refine ⟨convex_homogenizedAdmissibleSet hd hD Γ ψ hψ hu.1 hv.1 hs ht hst, ?_⟩
  have hlin : (W1p.value (s • u + t • v) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))]
      fun x ↦ s * W1p.value u x + t * W1p.value v x := by
    have heq : W1p.value (s • u + t • v) = s • W1p.value u + t • W1p.value v := by
      rw [← W1p.valueL_apply, map_add, map_smul, map_smul, W1p.valueL_apply, W1p.valueL_apply]
    rw [heq]
    filter_upwards [Lp.coeFn_add (s • W1p.value u) (t • W1p.value v),
      Lp.coeFn_smul s (W1p.value u), Lp.coeFn_smul t (W1p.value v)] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  filter_upwards [hu.2, hv.2, hlin] with x hxu hxv hxlin hxT
  rw [hxlin]
  calc φ x = s * φ x + t * φ x := by linear_combination -φ x * hst
    _ ≤ s * W1p.value u x + t * W1p.value v x :=
      add_le_add (mul_le_mul_of_nonneg_left (hxu hxT) hs)
        (mul_le_mul_of_nonneg_left (hxv hxT) ht)

/-- `interiorObstacleAdmissibleSet` is norm-closed in `W^{1,2}(D)`. -/
theorem isClosed_interiorObstacleAdmissibleSet (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (Γ : Set (EuclideanSpace ℝ (Fin n))) (ψ φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (T_ε : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed (interiorObstacleAdmissibleSet hd hD Γ ψ φ hψ T_ε) := by
  refine IsSeqClosed.isClosed fun u l hu hlim ↦ ?_
  rw [mem_interiorObstacleAdmissibleSet_iff]
  refine ⟨(isClosed_homogenizedAdmissibleSet hd hD Γ ψ hψ).isSeqClosed
    (fun k ↦ (hu k).1) hlim, ?_⟩
  have hval_lim : Tendsto (fun k ↦ W1p.value (u k)) atTop (𝓝 (W1p.value l)) := by
    simpa only [Function.comp_def, W1p.valueL_apply] using
      ((W1p.valueL (mu := volume) (Omega := D) (p := 2)).continuous.tendsto l).comp hlim
  obtain ⟨sub, _, hsub_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hval_lim).exists_seq_tendsto_ae
  have h_all : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      ∀ k, x ∈ T_ε → φ x ≤ W1p.value (u (sub k)) x :=
    ae_all_iff.mpr fun k ↦ (hu (sub k)).2
  filter_upwards [hsub_ae, h_all] with x hx_lim hx_ge hxT
  exact ge_of_tendsto' hx_lim fun k ↦ hx_ge k hxT

/-- Existence and uniqueness of the microscopic energy minimizer on
`interiorObstacleAdmissibleSet`. -/
theorem existsUnique_interiorMicroMinimizer (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsPreconnected (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ_pos : 0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n))) Γ)
    {γ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hγ : IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin n))) γ a b)
    (hγ_meas : AEStronglyMeasurable γ (volume.restrict (D : Set (EuclideanSpace ℝ (Fin n)))))
    {ψ φ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {T_ε : Set (EuclideanSpace ℝ (Fin n))}
    (hne : (interiorObstacleAdmissibleSet hd hD Γ ψ φ hψ T_ε).Nonempty) :
    ∃! u_ε ∈ interiorObstacleAdmissibleSet hd hD Γ ψ φ hψ T_ε,
      IsMinOn (microEnergy γ D) (interiorObstacleAdmissibleSet hd hD Γ ψ φ hψ T_ε) u_ε := by
  have hsc :=
    strictConvexOn_symMatrixEnergy_homogenizedAdmissibleSet hd hD hconn hΓ_pos hγ hγ_meas ψ hψ
  have hco := isNormCoerciveOn_symMatrixEnergy_homogenizedAdmissibleSet hd hD hconn hΓ_pos
    hγ hγ_meas ψ hψ
  have hco_sub : IsNormCoerciveOn (fun x ↦ (microEnergy γ D x : EReal))
      (interiorObstacleAdmissibleSet hd hD Γ ψ φ hψ T_ε) := by
    rw [isNormCoerciveOn_iff] at hco ⊢
    intro t
    exact (hco t).subset fun x hx ↦ ⟨hx.1.1, by simpa [microEnergy_def] using hx.2⟩
  exact existsUnique_isMinOn_of_strictConvexOn
    surjective_inclusionInDoubleDual_of_innerProductSpace
    hne
    (isClosed_interiorObstacleAdmissibleSet hd hD Γ ψ φ hψ T_ε)
    ⟨convex_interiorObstacleAdmissibleSet hd hD Γ ψ φ hψ T_ε,
      fun u hu v hv huv s t hs ht hst ↦ by
        simpa [microEnergy_def] using hsc.2 hu.1 hv.1 huv hs ht hst⟩
    (continuous_symMatrixEnergy hγ hγ_meas).continuousOn.lowerSemicontinuousOn
    (Or.inr hco_sub)

private def cutoffMulTestFun (κ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) :
    𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) where
  toFun x := κ x * f x
  contDiff' := κ.contDiff.mul hf
  hasCompactSupport' := κ.hasCompactSupport.mul_right
  tsupport_subset' := subset_univ _

private lemma cutoffMulTestFun_apply (κ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin n)) :
    cutoffMulTestFun κ hf x = κ x * f x := rfl

private lemma exists_cutoff_eq_one_on_compl_open_union_sigma
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ Sigma U : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsClosed Γ) (hSigma : IsClosed Sigma)
    (hunion : Γ ∪ Sigma = frontier (D : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint Γ Sigma) (hU : IsOpen U) (hΓU : Γ ⊆ U) :
    ∃ χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      (∀ x ∈ Γ, χ x = 0) ∧
      (∀ x ∈ Sigma, χ x = 1) ∧
      (∀ x ∈ closure (D : Set (EuclideanSpace ℝ (Fin n))), x ∉ U → χ x = 1) := by
  let K₁ : Set (EuclideanSpace ℝ (Fin n)) :=
    (closure (D : Set (EuclideanSpace ℝ (Fin n))) \ U) ∪ Sigma
  have hKcpt : IsCompact K₁ := by
    have hcl := (isBoundedLipschitzDomain_iff.mp hD).1.isCompact_closure
    have hSigma_cpt : IsCompact Sigma :=
      hcl.of_isClosed_subset hSigma ((hunion ▸ subset_union_right).trans frontier_subset_closure)
    exact (hcl.diff hU).union hSigma_cpt
  have hK_sub : K₁ ⊆ Γᶜ := by
    rintro x (⟨_, hxU⟩ | hxS) hxΓ
    · exact hxU (hΓU hxΓ)
    · exact Set.disjoint_left.mp hdisj hxΓ hxS
  obtain ⟨χ, _, hχ, _, hχ1, hχ_cs, hχts, _, _, _⟩ :=
    hKcpt.exists_contDiff_cutoff_with_bounds hΓ.isOpen_compl hK_sub
  refine ⟨⟨χ, hχ, hχ_cs, subset_univ _⟩, ?_, ?_, ?_⟩
  · intro x hxΓ
    exact image_eq_zero_of_notMem_tsupport fun hts ↦ hχts hts hxΓ
  · intro x hxS
    exact interior_subset (hχ1 (Or.inr hxS))
  · intro x hxcl hxU
    exact interior_subset (hχ1 (Or.inl ⟨hxcl, hxU⟩))

private def smoothPos (δ t : ℝ) : ℝ := (Real.sqrt (t ^ 2 + δ ^ 2) + t) / 2

private lemma contDiff_smoothPos {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (smoothPos δ) := by
  have hrad : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.sqrt (t ^ 2 + δ ^ 2)) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun t ↦ by positivity
  exact (hrad.add contDiff_id).div_const 2

private lemma max_le_smoothPos (δ t : ℝ) : max t 0 ≤ smoothPos δ t := by
  have hsq : |t| ≤ Real.sqrt (t ^ 2 + δ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
  dsimp only [smoothPos]
  rcases le_total t 0 with ht | ht
  · rw [max_eq_right ht]
    rw [abs_of_nonpos ht] at hsq
    linarith
  · rw [max_eq_left ht]
    rw [abs_of_nonneg ht] at hsq
    linarith

private lemma mem_interiorObstacleAdmissibleSet_recovery (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ U T_ε : Set (EuclideanSpace ℝ (Fin n))} (hΓ : IsClosed Γ)
    {ψ φ v_sm : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hv_sm : ContDiff ℝ ∞ v_sm) (hv_bdry : ∀ x ∈ Γ, v_sm x = ψ x)
    {δ : ℝ} {χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)}
    (hχU : ∀ x ∈ closure (D : Set (EuclideanSpace ℝ (Fin n))), x ∉ U → χ x = 1)
    (hT_away : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))), x ∈ T_ε → x ∉ U)
    {w_corr : W1p volume D 2} (hw_Γ : w_corr ∈ scalarMixedDirichletSubmodule hd hD Γ)
    (hw_T : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ T_ε → W1p.value w_corr x = 1)
    (g_cut : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ))
    (hg_eq : ∀ x, g_cut x = χ x * smoothPos δ (-(v_sm x - φ x)))
    {M_g : ℝ} (hMg0 : 0 ≤ M_g)
    (hMg_val : ∀ x, |g_cut x| ≤ M_g) (hMg_grad : ∀ x, ‖∇ (g_cut : _ → ℝ) x‖ ≤ M_g) :
    sobolevOfContDiff hD hv_sm + W1p.contDiffSMul (g_cut : _ → ℝ) g_cut.contDiff hMg0
        (fun x _ ↦ hMg_val x) (fun x _ ↦ hMg_grad x) w_corr ∈
      interiorObstacleAdmissibleSet hd hD Γ ψ φ hψ T_ε := by
  let σ := euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin n)))
  let sm := W1p.contDiffSMul (g_cut : _ → ℝ) g_cut.contDiff hMg0
    (fun x _ ↦ hMg_val x) (fun x _ ↦ hMg_grad x) w_corr
  rw [mem_interiorObstacleAdmissibleSet_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_homogenizedAdmissibleSet_iff]
    have heq : (sobolevOfContDiff hD hv_sm + sm) - sobolevOfContDiff hD hψ =
        (sobolevOfContDiff hD hv_sm - sobolevOfContDiff hD hψ) + sm := by abel
    rw [heq]
    refine (scalarMixedDirichletSubmodule hd hD Γ).add_mem ?_ ?_
    · rw [mem_scalarMixedDirichletSubmodule_iff]
      refine Lp.ext ?_
      filter_upwards [partialBoundaryTraceL_ae_eq hd hD Γ
          (sobolevOfContDiff hD hv_sm - sobolevOfContDiff hD hψ),
        ae_restrict_of_ae (Lp.coeFn_sub (frontierTraceEuclidL hd hD (sobolevOfContDiff hD hv_sm))
          (frontierTraceEuclidL hd hD (sobolevOfContDiff hD hψ))),
        ae_restrict_of_ae (frontierTraceEuclidL_sobolevOfContDiff_ae hd hD hv_sm),
        ae_restrict_of_ae (frontierTraceEuclidL_sobolevOfContDiff_ae hd hD hψ),
        ae_restrict_mem hΓ.measurableSet, Lp.coeFn_zero ℝ 2 (σ.restrict Γ)]
        with x hpa hsub hv hp hxΓ hz
      rw [hpa, map_sub, hsub, Pi.sub_apply, hv, hp, hv_bdry x hxΓ, sub_self, hz, Pi.zero_apply]
    · rw [mem_scalarMixedDirichletSubmodule_iff]
      refine Lp.ext ?_
      have hw0 : (partialBoundaryTraceL hd hD Γ w_corr : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          σ.restrict Γ] 0 := by
        rw [(mem_scalarMixedDirichletSubmodule_iff hd hD Γ w_corr).mp hw_Γ]
        exact Lp.coeFn_zero ℝ 2 (σ.restrict Γ)
      filter_upwards [partialBoundaryTraceL_ae_eq hd hD Γ sm,
        ae_restrict_of_ae (frontierTraceEuclidL_contDiffSMul_ae hd hD g_cut.contDiff hMg0
          (fun x _ ↦ hMg_val x) (fun x _ ↦ hMg_grad x) w_corr),
        partialBoundaryTraceL_ae_eq hd hD Γ w_corr, hw0, Lp.coeFn_zero ℝ 2 (σ.restrict Γ)]
        with x hpa hsm hwp hwz hz
      rw [hpa, hsm, ← hwp, hwz, Pi.zero_apply, mul_zero, hz, Pi.zero_apply]
  · filter_upwards [W1p.value_add_ae (sobolevOfContDiff hD hv_sm) sm,
      value_sobolevOfContDiff_ae hD hv_sm,
      W1p.value_contDiffSMul_ae g_cut.contDiff hMg0
        (fun x _ ↦ hMg_val x) (fun x _ ↦ hMg_grad x) w_corr,
      hT_away, hw_T, ae_restrict_mem D.isOpen.measurableSet] with x hadd hv hsm hxU hw1 hxD hxT
    rw [hadd, Pi.add_apply, hv, hsm, smul_eq_mul, hw1 hxT, mul_one, hg_eq x,
      hχU x (subset_closure hxD) (hxU hxT), one_mul]
    have hmax := max_le_smoothPos δ (-(v_sm x - φ x))
    linarith [le_max_left (-(v_sm x - φ x)) 0]

/-- Nonemptiness of `interiorObstacleAdmissibleSet` whenever there exists a boundary-vanishing
function `w_corr ∈ H¹(D, Γ)` equal to `1` a.e. on `T_ε` and `T_ε` avoids an open neighborhood of
`Γ`. -/
theorem nonempty_interiorObstacleAdmissibleSet_of_cutoff (hd : 0 < n)
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ Sigma U T_ε : Set (EuclideanSpace ℝ (Fin n))}
    (hΓ : IsClosed Γ) (hSigma : IsClosed Sigma)
    (hunion : Γ ∪ Sigma = frontier (D : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint Γ Sigma) (hU : IsOpen U) (hΓU : Γ ⊆ U)
    (hT_away : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))), x ∈ T_ε → x ∉ U)
    (ψ φ : EuclideanSpace ℝ (Fin n) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hφ : ContDiff ℝ ∞ φ)
    {w_corr : W1p volume D 2} (hw_Γ : w_corr ∈ scalarMixedDirichletSubmodule hd hD Γ)
    (hw_T : ∀ᵐ x ∂volume.restrict (D : Set (EuclideanSpace ℝ (Fin n))),
      x ∈ T_ε → W1p.value w_corr x = 1) :
    (interiorObstacleAdmissibleSet hd hD Γ ψ φ hψ T_ε).Nonempty := by
  obtain ⟨χ, _, _, hχU⟩ :=
    exists_cutoff_eq_one_on_compl_open_union_sigma hD hΓ hSigma hunion hdisj hU hΓU
  let hg : ContDiff ℝ ∞ (fun x ↦ smoothPos 1 (-(ψ x - φ x))) :=
    (contDiff_smoothPos zero_lt_one).comp ((hψ.sub hφ).neg)
  let g_cut := cutoffMulTestFun χ hg
  obtain ⟨M_g, hMg0, hMg_val, hMg_grad⟩ :=
    (g_cut.contDiff.of_le (by simp)).exists_abs_le_and_norm_gradient_le g_cut.hasCompactSupport
  exact ⟨_, mem_interiorObstacleAdmissibleSet_recovery hd hD hΓ hψ hψ (fun _ _ ↦ rfl)
    hχU hT_away hw_Γ hw_T g_cut (fun x ↦ cutoffMulTestFun_apply χ hg x) hMg0 hMg_val hMg_grad⟩

/-- Geometric separation of the interior perforation sets `T_m = interiorPerforationSet D (x₀ m)
(r m)` from `Γ`: when `Γ` and `Sigma` are closed disjoint boundary parts with `Γ ∪ Sigma = ∂D`,
every center `x₀ m k ∈ Sigma`, and the radii `r m k ≤ R m` shrink to `0`, there exists an open
neighborhood `U ⊇ Γ` eventually disjoint from `T_m`. -/
theorem eventually_disjoint_interiorPerforationSet_of_tendsto_zero
    {D : Opens (EuclideanSpace ℝ (Fin n))}
    (hD : IsBoundedLipschitzDomain (D : Set (EuclideanSpace ℝ (Fin n))))
    {Γ Sigma : Set (EuclideanSpace ℝ (Fin n))} (hΓ : IsClosed Γ) (hSigma : IsClosed Sigma)
    (hunion : Γ ∪ Sigma = frontier (D : Set (EuclideanSpace ℝ (Fin n))))
    (hdisj : Disjoint Γ Sigma)
    {ι : ℕ → Type*} {x₀ : ∀ m, ι m → EuclideanSpace ℝ (Fin n)} {r : ∀ m, ι m → ℝ}
    {R : ℕ → ℝ} (hx₀ : ∀ m k, x₀ m k ∈ Sigma) (hr : ∀ m k, r m k ≤ R m)
    (hR : Tendsto R atTop (𝓝 0)) :
    ∃ U, IsOpen U ∧ Γ ⊆ U ∧
      ∀ᶠ m in atTop, ∀ x ∈ interiorPerforationSet D (x₀ m) (r m), x ∉ U := by
  by_cases hΓ_empty : Γ = ∅
  · subst hΓ_empty
    exact ⟨∅, isOpen_empty, Subset.rfl, Eventually.of_forall fun _ _ _ hxU ↦ hxU⟩
  · have hΓ_ne : Γ.Nonempty := nonempty_iff_ne_empty.mpr hΓ_empty
    have hKcpt : IsCompact Γ :=
      (isBoundedLipschitzDomain_iff.mp hD).1.isCompact_closure.of_isClosed_subset hΓ
        ((hunion ▸ subset_union_left).trans frontier_subset_closure)
    have hcover : ∀ y : Γ, ∃ ρ : ℝ, 0 < ρ ∧ ball y.1 (2 * ρ) ⊆ Sigmaᶜ := fun y ↦ by
      have hyS : y.1 ∈ Sigmaᶜ := Set.disjoint_left.mp hdisj y.2
      obtain ⟨ρ2, hρ2_pos, hball⟩ := Metric.isOpen_iff.mp hSigma.isOpen_compl y.1 hyS
      refine ⟨ρ2 / 2, half_pos hρ2_pos, fun z hz ↦ hball ?_⟩
      simpa [mem_ball, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hz
    choose ρ hρ_pos hρ_sub using hcover
    obtain ⟨s, hs⟩ := hKcpt.elim_finite_subcover (fun y : Γ ↦ ball y.1 (ρ y))
      (fun _ ↦ isOpen_ball) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hρ_pos ⟨x, hx⟩)⟩
    have hs_ne : s.Nonempty := by
      obtain ⟨x₀', hx₀'⟩ := hΓ_ne
      obtain ⟨y, hy_s, _⟩ := mem_iUnion₂.mp (hs hx₀')
      exact ⟨y, hy_s⟩
    let δ : ℝ := s.inf' hs_ne ρ
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun y _ ↦ hρ_pos y
    refine ⟨⋃ y ∈ s, ball y.1 (ρ y), isOpen_biUnion fun _ _ ↦ isOpen_ball, hs, ?_⟩
    refine (hR.eventually (gt_mem_nhds hδ_pos)).mono fun m hmR x hxT hxU ↦ ?_
    obtain ⟨y, hy_s, hy_ball⟩ := mem_iUnion₂.mp hxU
    rw [interiorPerforationSet_def, mem_inter_iff, mem_iUnion] at hxT
    obtain ⟨k, hxk⟩ := hxT.1
    have hnot_ball : x₀ m k ∉ ball y.1 (2 * ρ y) := fun h ↦ hρ_sub y h (hx₀ m k)
    rw [mem_ball] at hy_ball hxk hnot_ball
    have htri : dist (x₀ m k) y.1 ≤ dist x (x₀ m k) + dist x y.1 := by
      rw [dist_comm x (x₀ m k)]
      exact dist_triangle (x₀ m k) x y.1
    have hρy : δ ≤ ρ y := Finset.inf'_le ρ hy_s
    linarith [hr m k]

end InteriorAdmissible

end Papers.arxiv_2104_06877

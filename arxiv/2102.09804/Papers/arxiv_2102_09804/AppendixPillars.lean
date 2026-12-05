module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Bock, Martin Georg Weiß, "Local
   Convergence of Adaptive Gradient Descent Optimizers", arXiv:2102.09804 (v1),
   https://arxiv.org/abs/2102.09804. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09804.StateSpaces
public import PaperLib.Dynamics.DiscreteStability.Linearization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linearization, Non-Autonomous Perturbation, Block Determinant, and Converse Lyapunov Pillars

Formalization of the general dynamical systems, linear algebra, and calculus pillars used in
Bock and Weiß (`arXiv:2102.09804v1`):

1. **Theorem II.1 (`linearized_stability_norm_lt_one`, `linearized_stability_attracting`)**:
   local exponential and asymptotic stability of a `C¹` fixed point from Jacobian operator norm
   `< 1` on any real normed space, and from discrete-time spectral attractivity via Stein
   renorming in finite dimensions.
2. **Theorem B.1 (`convergence_with_perturbation`, `convergence_with_perturbation_stein`)**:
   local exponential convergence and non-autonomous stability under exponentially decaying
   perturbations `‖Θ(t, x)‖ ≤ C * β ^ t * ‖x - x_*‖`.
3. **Theorem B.2 (`silvester_block_det`, `silvester_block_det_real`)**:
   Silvester's commutative `2 × 2` block determinant formula
   `det (fromBlocks A B C D) = det (A * D - B * C)` when `C` and `D` commute.
4. **Lemma B.3 (`posDef_hessian_isInvertible`, `gradient_lower_bound_near_nondegenerate`,
   `gradient_lower_bound_near_nondegenerate_of_posDef`)**:
   local linear lower bound `C * ‖w - w_*‖ ≤ ‖∇ f w‖` near a nondegenerate critical point.
5. **Theorem B.4 (`eq14_literal_false_of_nonzero_eq`, `eq14_concrete_counterexample`,
   `converse_lyapunov_of_exp_stable`)**:
   disproof of the literal Eq. (14) typo for nonzero equilibria, together with the repaired
   finite-time quadratic converse Lyapunov function theorem.
6. **Theorem B.5 (`global_exp_stability_under_disturbances`,
   `local_exp_stability_under_disturbances_of_exp_stable`,
   `local_exp_stability_under_disturbances`, `local_exp_stability_under_littleO_disturbance`,
   `local_nonauto_exp_stability_under_littleO_and_decay`)**:
   global and local exponential stability under small linearly bounded, little-o, and combined
   little-o plus exponentially decaying perturbations.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

Formalized from `arXiv:2102.09804v1`
(`Local_Convergence_of_Adaptive_Gradient_Descent_Optimizers.tex`):
- Theorem II.1 (``): `linearized_stability_norm_lt_one`,
  `linearized_stability_attracting`.
- Theorem B.1 (``): `convergence_with_perturbation`,
  `convergence_with_perturbation_stein`.
- Theorem B.2 (``): `silvester_block_det`, `silvester_block_det_real`.
- Lemma B.3 (``): `posDef_hessian_isInvertible`,
  `gradient_lower_bound_near_nondegenerate`, `gradient_lower_bound_near_nondegenerate_of_posDef`.
- Theorem B.4 (``): `converse_lyapunov_of_exp_stable`.
- Theorem B.5 (``):
  `global_exp_stability_under_disturbances`,
  `local_exp_stability_under_disturbances_of_exp_stable`,
  `local_exp_stability_under_disturbances`, `local_exp_stability_under_littleO_disturbance`,
  `local_nonauto_exp_stability_under_littleO_and_decay`.

## Formalization Notes

- **Equation (14) in Theorem B.4 (``, L1743-1746)**: prints
  `‖x(t, x₀)‖ ≤ k ‖x₀ - x_*‖ e^{-λ t}` instead of `‖x(t, x₀) - x_*‖ ≤ k ‖x₀ - x_*‖ e^{-λ t}`.
  This literal inequality fails for every nonzero equilibrium `x_* ≠ 0` at `x₀ = x_*`, `t = 0`
  (`eq14_literal_false_of_nonzero_eq`, `eq14_concrete_counterexample`). The theorem is proved
  with the corrected hypothesis `‖f^[t] x₀ - x_*‖ ≤ k * ‖x₀ - x_*‖ * exp (-λ * t)`.
- **Theorem B.1 proof (`L1570-1582`)**: the index range `∏_{k=1}^K` omits `k = 0` and does not
  clamp factors below `1`, so `C̃` could be `< 1`; `convergence_with_perturbation` uses
  `∏_{k=0}^{N-1} max 1 (L + C * β ^ k) ≥ 1` cleanly.
-/

public section

open Filter
open scoped Topology Gradient Matrix

namespace Papers.arxiv_2102_09804

/-! ### Theorem II.1: Linearized Stability -/

/-- If `Tbar` is `C¹` at a fixed point `x_star` with `‖fderiv ℝ Tbar x_star‖ < 1` and
`Metric.ball x_star r ⊆ M`, then orbits starting within some `ε ∈ (0, r]` remain in `M`, decay
exponentially as `c ^ t * ‖x₀ - x_star‖`, and `x_star` is locally exponentially and asymptotically
stable. -/
theorem linearized_stability_norm_lt_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Tbar : E → E} {M : Set E} {x_star : E} {r : ℝ}
    (hr : 0 < r) (hM : Metric.ball x_star r ⊆ M)
    (hfp : Function.IsFixedPt Tbar x_star) (hC1 : ContDiffAt ℝ 1 Tbar x_star)
    (hnorm : ‖fderiv ℝ Tbar x_star‖ < 1) :
    (∃ ε ∈ Set.Ioc 0 r, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      ∀ x₀, ‖x₀ - x_star‖ < ε → ∀ t : ℕ,
        Tbar^[t] x₀ ∈ M ∧ ‖Tbar^[t] x₀ - x_star‖ ≤ c ^ t * ‖x₀ - x_star‖) ∧
      Dynamics.IsLocallyExpStablePt Tbar x_star ∧
      Dynamics.IsAsymptoticallyStablePt Tbar x_star := by
  obtain ⟨ε, hε, c, hc, _, _, hiter⟩ :=
    Dynamics.exists_contraction_ball_of_norm_fderiv_lt_one hr hM hfp hC1 hnorm
  exact ⟨⟨ε, hε, c, hc, hiter⟩,
    Dynamics.isLocallyExpStablePt_of_norm_fderiv_lt_one hfp hC1 hnorm,
    Dynamics.isAsymptoticallyStablePt_of_norm_fderiv_lt_one hfp hC1 hnorm⟩

/-- If `Tbar` is `C¹` at a discrete-time attracting fixed point `x_star` on a finite-dimensional
real normed space, then `x_star` is locally exponentially stable and asymptotically stable. -/
theorem linearized_stability_attracting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Tbar : E → E} {x_star : E}
    (hatt : Dynamics.IsDiscreteAttractingPt Tbar x_star) (hC1 : ContDiffAt ℝ 1 Tbar x_star) :
    Dynamics.IsLocallyExpStablePt Tbar x_star ∧ Dynamics.IsAsymptoticallyStablePt Tbar x_star :=
  ⟨hatt.isLocallyExpStablePt hC1, hatt.isAsymptoticallyStablePt hC1⟩

/-! ### Theorem B.1: Convergence Under Exponentially Decaying Perturbations -/

private lemma isNonautoLocallyExpStablePt_of_conj
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] G) {T : ℕ → E → E} {x_star : E}
    (h : Dynamics.IsNonautoLocallyExpStablePt (fun t y ↦ e (T t (e.symm y))) (e x_star)) :
    Dynamics.IsNonautoLocallyExpStablePt T x_star := by
  rcases h with ⟨hfp, δ, hδ, K, hK, c, ⟨hc0, hc1⟩, hbound⟩
  have hfpT : Dynamics.IsNonautoFixedPt T x_star := fun t ↦ e.injective (by simpa using hfp t)
  let M₁ : ℝ := ‖(e : E →L[ℝ] G)‖ + 1
  let M₂ : ℝ := ‖(e.symm : G →L[ℝ] E)‖ + 1
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  have hiter : ∀ (t : ℕ) (x : E),
      Dynamics.nonautoOrbit (fun k y ↦ e (T k (e.symm y))) (e x) t =
        e (Dynamics.nonautoOrbit T x t) := by
    intro t x
    induction t with
    | zero => rfl
    | succ t ih => simp [Dynamics.nonautoOrbit_succ, ih]
  refine ⟨hfpT, δ / M₁, div_pos hδ hM₁, M₂ * K * M₁, by positivity, c, ⟨hc0, hc1⟩,
    fun x₀ hx₀ t ↦ ?_⟩
  have hy_norm : ‖e x₀ - e x_star‖ ≤ M₁ * ‖x₀ - x_star‖ := by
    calc ‖e x₀ - e x_star‖
        = ‖(e : E →L[ℝ] G) (x₀ - x_star)‖ := by rw [← map_sub]; rfl
      _ ≤ ‖(e : E →L[ℝ] G)‖ * ‖x₀ - x_star‖ := (e : E →L[ℝ] G).le_opNorm _
      _ ≤ M₁ * ‖x₀ - x_star‖ := by gcongr; linarith
  have hy_lt : ‖e x₀ - e x_star‖ < δ := by
    calc ‖e x₀ - e x_star‖ ≤ M₁ * ‖x₀ - x_star‖ := hy_norm
      _ < M₁ * (δ / M₁) := mul_lt_mul_of_pos_left hx₀ hM₁
      _ = δ := mul_div_cancel₀ δ hM₁.ne'
  have hstep := hbound (e x₀) hy_lt t
  rw [hiter t x₀] at hstep
  calc ‖Dynamics.nonautoOrbit T x₀ t - x_star‖
      = ‖(e.symm : G →L[ℝ] E) (e (Dynamics.nonautoOrbit T x₀ t) - e x_star)‖ := by
          rw [← map_sub]; simp
    _ ≤ ‖(e.symm : G →L[ℝ] E)‖ * ‖e (Dynamics.nonautoOrbit T x₀ t) - e x_star‖ :=
          (e.symm : G →L[ℝ] E).le_opNorm _
    _ ≤ M₂ * ‖e (Dynamics.nonautoOrbit T x₀ t) - e x_star‖ := by gcongr; linarith
    _ ≤ M₂ * (K * c ^ t * ‖e x₀ - e x_star‖) := mul_le_mul_of_nonneg_left hstep hM₂.le
    _ ≤ M₂ * (K * c ^ t * (M₁ * ‖x₀ - x_star‖)) := by
          have hc_nn : 0 ≤ c ^ t := pow_nonneg hc0 t
          gcongr
    _ = M₂ * K * M₁ * c ^ t * ‖x₀ - x_star‖ := by ring

/-- Non-autonomous local exponential stability is invariant under conjugation by a continuous
linear isomorphism. -/
theorem isNonautoLocallyExpStablePt_conj_iff
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] G) (T : ℕ → E → E) (x_star : E) :
    Dynamics.IsNonautoLocallyExpStablePt (fun t y ↦ e (T t (e.symm y))) (e x_star) ↔
      Dynamics.IsNonautoLocallyExpStablePt T x_star := by
  refine ⟨isNonautoLocallyExpStablePt_of_conj e, fun h ↦ ?_⟩
  have h' : Dynamics.IsNonautoLocallyExpStablePt
      (fun t x ↦ e.symm (e (T t (e.symm (e x))))) (e.symm (e x_star)) := by
    simpa using h
  exact isNonautoLocallyExpStablePt_of_conj e.symm h'

/-- Norm convergence of orbits from non-autonomous local exponential stability. -/
theorem tendsto_atTop_of_isNonautoLocallyExpStablePt
    {E : Type*} [NormedAddCommGroup E]
    {T : ℕ → E → E} {x_star : E}
    (h : Dynamics.IsNonautoLocallyExpStablePt T x_star) :
    ∃ δ > 0, ∀ x₀, ‖x₀ - x_star‖ < δ →
      Tendsto (fun t : ℕ ↦ Dynamics.nonautoOrbit T x₀ t) atTop (𝓝 x_star) := by
  obtain ⟨_, δ, hδ, hconv⟩ := h.isNonautoLocallyAttractivePt
  exact ⟨δ, hδ, fun x₀ hx₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr (hconv x₀ hx₀)⟩

/-- On a normed additive commutative group, if `Tbar` is an `L`-contraction (`0 ≤ L < 1`) on `M`
fixing `x_star`, `Metric.ball x_star r ⊆ M`, and `‖Θ t x‖ ≤ C * β ^ t * ‖x - x_star‖` on `M` with
`0 ≤ β < 1`, then the perturbed system `x_{t+1} = Tbar x_t + Θ t x_t` preserves `M` on a smaller
ball `Metric.ball x_star δ`, is locally exponentially stable, and converges to `x_star`. -/
theorem convergence_with_perturbation
    {E : Type*} [NormedAddCommGroup E]
    {Tbar : E → E} {M : Set E} {x_star : E} {r L C β : ℝ} {Θ : ℕ → E → E}
    (hr : 0 < r) (hM : Metric.ball x_star r ⊆ M)
    (hfp : Function.IsFixedPt Tbar x_star)
    (hL0 : 0 ≤ L) (hL1 : L < 1) (hlip : LipschitzOnWith (Real.toNNReal L) Tbar M)
    (hC : 0 ≤ C) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hΘ : ∀ t : ℕ, ∀ x ∈ M, ‖Θ t x‖ ≤ C * β ^ t * ‖x - x_star‖) :
    (∃ δ ∈ Set.Ioc 0 r, ∃ K > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
      ∀ x₀ ∈ Metric.ball x_star δ, ∀ t : ℕ,
        Dynamics.nonautoOrbit (fun k x ↦ Tbar x + Θ k x) x₀ t ∈ M ∧
        ‖Dynamics.nonautoOrbit (fun k x ↦ Tbar x + Θ k x) x₀ t - x_star‖ ≤
          K * c ^ t * ‖x₀ - x_star‖) ∧
      Dynamics.IsNonautoLocallyExpStablePt (fun k x ↦ Tbar x + Θ k x) x_star ∧
      (∃ δ > 0, ∀ x₀ ∈ Metric.ball x_star δ,
        Tendsto (fun t : ℕ ↦ Dynamics.nonautoOrbit (fun k x ↦ Tbar x + Θ k x) x₀ t)
          atTop (𝓝 x_star)) := by
  let c : ℝ := (L + 1) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc0 : 0 ≤ c := hc_pos.le
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ C * β ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).const_mul C
  obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < (1 - L) / 2))).exists
  let g : ℕ → ℝ := fun k ↦ if k < N then max 1 (L + C * β ^ k) else c
  have hg_ge : ∀ k : ℕ, L + C * β ^ k ≤ g k := fun k ↦ by
    by_cases hk : k < N
    · simp [g, hk]
    · simp only [g, hk, ↓reduceIte]
      have hmul : C * β ^ k ≤ C * β ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hβ0 hβ1.le (not_lt.mp hk)) hC
      dsimp [c]; linarith
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k ↦ by
    by_cases hk : k < N <;> simp [g, hk, hc0]
  let P : ℕ → ℝ := fun t ↦ ∏ k ∈ Finset.range t, g k
  let M_pre : ℝ := P N
  have hM_pre_ge : 1 ≤ M_pre := by
    refine Finset.one_le_prod₀ fun k hk ↦ ?_
    simp [g, Finset.mem_range.mp hk]
  have hM_pre_pos : 0 < M_pre := lt_of_lt_of_le zero_lt_one hM_pre_ge
  have hP_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ N → P a ≤ P b := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b _ ih =>
      have h1 : 1 ≤ g b := by simp [g, Nat.lt_of_lt_of_le (Nat.lt_succ_self b) hb]
      have hP_nn : 0 ≤ P b := Finset.prod_nonneg fun k _ ↦ hg_nonneg k
      calc P a ≤ P b := ih (Nat.le_of_succ_le hb)
        _ ≤ P b * g b := le_mul_of_one_le_right hP_nn h1
        _ = P (b + 1) := (Finset.prod_range_succ g b).symm
  have hP_tail : ∀ m : ℕ, P (N + m) = M_pre * c ^ m := by
    intro m
    induction m with
    | zero => simp [M_pre]
    | succ m ih =>
      have htail : g (N + m) = c := by simp [g]
      rw [← Nat.add_assoc, show P (N + m + 1) = P (N + m) * g (N + m) from
        Finset.prod_range_succ g (N + m), ih, htail, pow_succ]
      ring
  have hP_le_M : ∀ t : ℕ, P t ≤ M_pre := fun t ↦ by
    by_cases ht : t ≤ N
    · exact hP_mono ht le_rfl
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_le.mp ht).le
      rw [hP_tail m]
      exact mul_le_of_le_one_right hM_pre_pos.le (pow_le_one₀ hc0 hc1.le)
  let K : ℝ := M_pre / c ^ N
  have hcN_pos : 0 < c ^ N := pow_pos hc_pos N
  have hK_pos : 0 < K := div_pos hM_pre_pos hcN_pos
  have hP_le_exp : ∀ t : ℕ, P t ≤ K * c ^ t := fun t ↦ by
    by_cases ht : t ≤ N
    · have hct : c ^ N ≤ c ^ t := pow_le_pow_of_le_one hc0 hc1.le ht
      calc P t ≤ M_pre := hP_le_M t
        _ = K * c ^ N := by dsimp [K]; rw [div_mul_cancel₀ _ hcN_pos.ne']
        _ ≤ K * c ^ t := mul_le_mul_of_nonneg_left hct hK_pos.le
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_le.mp ht).le
      rw [hP_tail m]
      dsimp [K]
      rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ hcN_pos.ne']
  let δ : ℝ := r / M_pre
  have hδ_pos : 0 < δ := div_pos hr hM_pre_pos
  have hδ_le : δ ≤ r := div_le_self hr.le hM_pre_ge
  let T : ℕ → E → E := fun k x ↦ Tbar x + Θ k x
  have hxstar_mem : x_star ∈ M := hM (Metric.mem_ball_self hr)
  have horbit : ∀ x₀ ∈ Metric.ball x_star δ, ∀ t : ℕ,
      Dynamics.nonautoOrbit T x₀ t ∈ Metric.ball x_star r ∧
      ‖Dynamics.nonautoOrbit T x₀ t - x_star‖ ≤ P t * ‖x₀ - x_star‖ := by
    intro x₀ hx₀ t
    rw [Metric.mem_ball, dist_eq_norm] at hx₀
    induction t with
    | zero =>
      refine ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_lt_of_le hx₀ hδ_le), ?_⟩
      simp [P]
    | succ t ih =>
      rcases ih with ⟨ih_ball, ih_norm⟩
      have iht_M : Dynamics.nonautoOrbit T x₀ t ∈ M := hM ih_ball
      have hdist_Tbar : ‖Tbar (Dynamics.nonautoOrbit T x₀ t) - x_star‖ ≤
          L * ‖Dynamics.nonautoOrbit T x₀ t - x_star‖ := by
        have h := hlip.dist_le_mul _ iht_M x_star hxstar_mem
        rwa [hfp.eq, Real.coe_toNNReal L hL0, dist_eq_norm, dist_eq_norm] at h
      have hnext_le : ‖Dynamics.nonautoOrbit T x₀ (t + 1) - x_star‖ ≤
          P (t + 1) * ‖x₀ - x_star‖ := by
        calc ‖Dynamics.nonautoOrbit T x₀ (t + 1) - x_star‖
            = ‖(Tbar (Dynamics.nonautoOrbit T x₀ t) - x_star) +
                Θ t (Dynamics.nonautoOrbit T x₀ t)‖ := by
                  rw [Dynamics.nonautoOrbit_succ]; congr 1; simp only [T]; abel
          _ ≤ ‖Tbar (Dynamics.nonautoOrbit T x₀ t) - x_star‖ +
                ‖Θ t (Dynamics.nonautoOrbit T x₀ t)‖ := norm_add_le _ _
          _ ≤ L * ‖Dynamics.nonautoOrbit T x₀ t - x_star‖ +
                C * β ^ t * ‖Dynamics.nonautoOrbit T x₀ t - x_star‖ :=
                  add_le_add hdist_Tbar (hΘ t _ iht_M)
          _ = (L + C * β ^ t) * ‖Dynamics.nonautoOrbit T x₀ t - x_star‖ := by ring
          _ ≤ g t * ‖Dynamics.nonautoOrbit T x₀ t - x_star‖ :=
                mul_le_mul_of_nonneg_right (hg_ge t) (norm_nonneg _)
          _ ≤ g t * (P t * ‖x₀ - x_star‖) := mul_le_mul_of_nonneg_left ih_norm (hg_nonneg t)
          _ = P (t + 1) * ‖x₀ - x_star‖ := by
                rw [← mul_assoc, mul_comm (g t) (P t), ← Finset.prod_range_succ]
      refine ⟨Metric.mem_ball.mpr (by
        rw [dist_eq_norm]
        calc ‖Dynamics.nonautoOrbit T x₀ (t + 1) - x_star‖
            ≤ P (t + 1) * ‖x₀ - x_star‖ := hnext_le
          _ ≤ M_pre * ‖x₀ - x_star‖ :=
                mul_le_mul_of_nonneg_right (hP_le_M (t + 1)) (norm_nonneg _)
          _ < M_pre * (r / M_pre) := mul_lt_mul_of_pos_left hx₀ hM_pre_pos
          _ = r := mul_div_cancel₀ r hM_pre_pos.ne'), hnext_le⟩
  have hdecay : ∀ x₀ ∈ Metric.ball x_star δ, ∀ t : ℕ,
      Dynamics.nonautoOrbit T x₀ t ∈ M ∧
      ‖Dynamics.nonautoOrbit T x₀ t - x_star‖ ≤ K * c ^ t * ‖x₀ - x_star‖ := fun x₀ hx₀ t ↦
    ⟨hM (horbit x₀ hx₀ t).1,
      (horbit x₀ hx₀ t).2.trans (mul_le_mul_of_nonneg_right (hP_le_exp t) (norm_nonneg _))⟩
  have hfp_T : Dynamics.IsNonautoFixedPt T x_star := fun t ↦ by
    have h0 := hΘ t x_star hxstar_mem
    simp only [sub_self, norm_zero, mul_zero, norm_le_zero_iff] at h0
    simp [T, hfp.eq, h0]
  have hstab : Dynamics.IsNonautoLocallyExpStablePt T x_star :=
    ⟨hfp_T, δ, hδ_pos, K, hK_pos, c, ⟨hc0, hc1⟩, fun x₀ hx₀ t ↦
      (hdecay x₀ (by rwa [Metric.mem_ball, dist_eq_norm]) t).2⟩
  obtain ⟨δ', hδ', hconv⟩ := tendsto_atTop_of_isNonautoLocallyExpStablePt hstab
  refine ⟨⟨δ, ⟨hδ_pos, hδ_le⟩, K, hK_pos, c, ⟨hc0, hc1⟩, hdecay⟩, hstab,
    ⟨δ', hδ', fun x₀ hx₀ ↦ hconv x₀ (by rwa [Metric.mem_ball, dist_eq_norm] at hx₀)⟩⟩

/-- If `Tbar` is `C¹` at a discrete-time attracting fixed point `x_star` on a finite-dimensional
real normed space, and `‖Θ t x‖ ≤ C * β ^ t * ‖x - x_star‖` holds on `Metric.ball x_star r` with
`β ∈ [0, 1)`, then `T t x = Tbar x + Θ t x` is locally exponentially stable at `x_star`. -/
theorem convergence_with_perturbation_stein
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Tbar : E → E} {x_star : E} {r C β : ℝ} {Θ : ℕ → E → E}
    (hatt : Dynamics.IsDiscreteAttractingPt Tbar x_star) (hC1 : ContDiffAt ℝ 1 Tbar x_star)
    (hr : 0 < r) (hC : 0 ≤ C) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hΘ : ∀ t : ℕ, ∀ x, ‖x - x_star‖ < r → ‖Θ t x‖ ≤ C * β ^ t * ‖x - x_star‖) :
    Dynamics.IsNonautoLocallyExpStablePt (fun t x ↦ Tbar x + Θ t x) x_star := by
  obtain ⟨S, ρ, L, hρ, ⟨hL0, hL1⟩, _, hlip, himg⟩ :=
    hatt.exists_stein_contraction_ball hC1 hr
  let G := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let That : ℕ → G → G := fun t y ↦ S (Tbar (S.symm y)) + S (Θ t (S.symm y))
  let C' : ℝ := ‖(S : E →L[ℝ] G)‖ * C * ‖(S.symm : G →L[ℝ] E)‖
  have hC' : 0 ≤ C' := by positivity
  have hfp_hat : Function.IsFixedPt (fun y ↦ S (Tbar (S.symm y))) (S x_star) := by
    simp [Function.IsFixedPt, hatt.isFixedPt.eq]
  have hΘ_hat : ∀ t : ℕ, ∀ y ∈ Metric.closedBall (S x_star) ρ,
      ‖S (Θ t (S.symm y))‖ ≤ C' * β ^ t * ‖y - S x_star‖ := by
    intro t y hy
    have hmem : S.symm y ∈ Metric.ball x_star r := himg (Set.mem_image_of_mem _ hy)
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    have h1 : ‖S (Θ t (S.symm y))‖ ≤ ‖(S : E →L[ℝ] G)‖ * ‖Θ t (S.symm y)‖ :=
      (S : E →L[ℝ] G).le_opNorm _
    have h2 : ‖Θ t (S.symm y)‖ ≤ C * β ^ t * ‖S.symm y - x_star‖ := hΘ t _ hmem
    have h3 : ‖S.symm y - x_star‖ ≤ ‖(S.symm : G →L[ℝ] E)‖ * ‖y - S x_star‖ := by
      have heq : S.symm y - x_star = (S.symm : G →L[ℝ] E) (y - S x_star) := by
        rw [map_sub]; simp
      rw [heq]
      exact (S.symm : G →L[ℝ] E).le_opNorm _
    calc ‖S (Θ t (S.symm y))‖
        ≤ ‖(S : E →L[ℝ] G)‖ * (C * β ^ t * ‖S.symm y - x_star‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ ≤ ‖(S : E →L[ℝ] G)‖ * (C * β ^ t * (‖(S.symm : G →L[ℝ] E)‖ * ‖y - S x_star‖)) := by
            have hβt : 0 ≤ β ^ t := pow_nonneg hβ.1 t
            gcongr
      _ = C' * β ^ t * ‖y - S x_star‖ := by dsimp [C']; ring
  have hstab_hat : Dynamics.IsNonautoLocallyExpStablePt That (S x_star) :=
    (convergence_with_perturbation hρ Metric.ball_subset_closedBall hfp_hat hL0 hL1 hlip
      hC' hβ.1 hβ.2 hΘ_hat).2.1
  refine (isNonautoLocallyExpStablePt_conj_iff S (fun t x ↦ Tbar x + Θ t x) x_star).mp ?_
  have hfun : (fun t y ↦ S (Tbar (S.symm y) + Θ t (S.symm y))) = That := by
    ext t y i
    simp [That]
  rwa [hfun]

/-! ### Theorem B.2: Silvester's Commutative Block Determinant Theorem -/

/-- If `C` and `D` commute in `Matrix n n R` over a commutative ring `R`, then
`(Matrix.fromBlocks A B C D).det = (A * D - B * C).det`. -/
theorem silvester_block_det {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A B C D : Matrix n n R) (hCD : Commute C D) :
    (Matrix.fromBlocks A B C D).det = (A * D - B * C).det :=
  Matrix.det_fromBlocks_of_commute_bottom hCD

/-- Specialization of `silvester_block_det` to real square block matrices `Matrix n n ℝ`. -/
theorem silvester_block_det_real {n : Type*} [Fintype n] [DecidableEq n]
    (A B C D : Matrix n n ℝ) (hCD : Commute C D) :
    (Matrix.fromBlocks A B C D).det = (A * D - B * C).det :=
  Matrix.det_fromBlocks_of_commute_bottom hCD

/-! ### Lemma B.3: Local Gradient Lower Bound Near a Nondegenerate Critical Point -/

/-- A positive definite Hessian matrix `hessianMatrix f w_star` implies invertibility of
`TauCeti.hessianOperator f w_star`. -/
theorem posDef_hessian_isInvertible {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hH : (hessianMatrix f w_star).PosDef) :
    (TauCeti.hessianOperator f w_star).IsInvertible := by
  have hinj : Function.Injective (TauCeti.hessianOperator f w_star).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hmul : hessianMatrix f w_star *ᵥ v.ofLp = 0 := by
      ext i
      rw [hessianMatrix_mulVec]
      simpa using congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) hv
    have hzero : star v.ofLp ⬝ᵥ (hessianMatrix f w_star *ᵥ v.ofLp) = 0 := by
      rw [hmul, dotProduct_zero]
    by_contra hv_ne
    have hof_ne : v.ofLp ≠ 0 := fun h ↦ hv_ne (by ext i; exact congrFun h i)
    have hpos := hH.dotProduct_mulVec_pos hof_ne
    linarith
  have hbij : Function.Bijective (TauCeti.hessianOperator f w_star).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, ?_⟩
  ext v i
  rfl

/-- At a `C²` critical point `w_star` where `TauCeti.hessianOperator f w_star` is invertible,
`C * ‖w - w_star‖ ≤ ‖∇ f w‖` holds on some ball around `w_star` for a constant `C > 0`. -/
theorem gradient_lower_bound_near_nondegenerate {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {w_star : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f w_star)
    (hcrit : ∇ f w_star = 0) (hinv : (TauCeti.hessianOperator f w_star).IsInvertible) :
    ∃ ε > 0, ∃ C > 0, ∀ w ∈ Metric.ball w_star ε, C * ‖w - w_star‖ ≤ ‖∇ f w‖ := by
  have hnd : TauCeti.IsNondegenerateCriticalPoint f w_star :=
    TauCeti.isNondegenerateCriticalPoint_iff_gradient.mpr ⟨hf, hcrit, hinv⟩
  obtain ⟨C, hC, hev⟩ := hnd.exists_mul_norm_sub_le_norm_gradient
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨ε, hε, C, hC, fun w hw ↦ hball hw⟩

/-- At a `C²` critical point `w_star` with positive definite Hessian matrix
`hessianMatrix f w_star`, `C * ‖w - w_star‖ ≤ ‖∇ f w‖` holds on some ball around `w_star` for a
constant `C > 0`. -/
theorem gradient_lower_bound_near_nondegenerate_of_posDef {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {w_star : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f w_star) (hcrit : ∇ f w_star = 0)
    (hpd : (hessianMatrix f w_star).PosDef) :
    ∃ ε > 0, ∃ C > 0, ∀ w ∈ Metric.ball w_star ε, C * ‖w - w_star‖ ≤ ‖∇ f w‖ :=
  gradient_lower_bound_near_nondegenerate hf hcrit (posDef_hessian_isInvertible hpd)

/-! ### Theorem B.4: Erratum 2 Counterexample and Converse Lyapunov Theorem -/

/-- For any nonzero equilibrium `x_star ≠ 0` and any `r₀ > 0`, the uncentered inequality
`‖f^[t] x₀‖ ≤ k * ‖x₀ - x_star‖ * exp (-lam * t)` fails at `x₀ = x_star`, `t = 0`. -/
theorem eq14_literal_false_of_nonzero_eq {E : Type*} [NormedAddCommGroup E]
    (f : E → E) {x_star : E} {k lam r₀ : ℝ}
    (hx : x_star ≠ 0) (hr₀ : 0 < r₀) :
    ∃ x₀ ∈ Metric.ball x_star r₀, ∃ t : ℕ,
      k * ‖x₀ - x_star‖ * Real.exp (-lam * t) < ‖f^[t] x₀‖ := by
  refine ⟨x_star, Metric.mem_ball_self hr₀, 0, ?_⟩
  simp [norm_pos_iff.mpr hx]

/-- Concrete witness `f x = x / 2 + 1 / 2` on `ℝ` with `x_star = 1`, `r = 2`, `k = 1`,
`lam = Real.log 2`, and `r₀ = 1` where all converse Lyapunov hypotheses and the centered
exponential bound `‖f^[t] x₀ - x_star‖ ≤ k * ‖x₀ - x_star‖ * exp (-lam * t)` hold, while the
uncentered bound `‖f^[t] x₀‖ ≤ k * ‖x₀ - x_star‖ * exp (-lam * t)` fails. -/
theorem eq14_concrete_counterexample :
    let f : ℝ → ℝ := fun x ↦ x / 2 + 1 / 2
    let x_star : ℝ := 1
    let r : ℝ := 2
    let k : ℝ := 1
    let lam : ℝ := Real.log 2
    let r₀ : ℝ := 1
    Function.IsFixedPt f x_star ∧
    ContDiffOn ℝ 1 f (Metric.ball x_star r) ∧
    0 < k ∧ 0 < lam ∧ 0 < r₀ ∧ r₀ < r / k ∧ r₀ < r ∧
    (∀ x₀ ∈ Metric.ball x_star r₀, ∀ t : ℕ,
      ‖f^[t] x₀ - x_star‖ ≤ k * ‖x₀ - x_star‖ * Real.exp (-lam * t)) ∧
    ¬ (∀ x₀ ∈ Metric.ball x_star r₀, ∀ t : ℕ,
      ‖f^[t] x₀‖ ≤ k * ‖x₀ - x_star‖ * Real.exp (-lam * t)) := by
  dsimp only
  have hfp : Function.IsFixedPt (fun x : ℝ ↦ x / 2 + 1 / 2) 1 := by
    simp [Function.IsFixedPt]; norm_num
  have hC1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ x / 2 + 1 / 2) (Metric.ball 1 2) :=
    ((contDiff_id.div_const 2).add contDiff_const).contDiffOn
  have hiter : ∀ x₀ : ℝ, ∀ t : ℕ,
      (fun x : ℝ ↦ x / 2 + 1 / 2)^[t] x₀ - 1 = (1 / 2 : ℝ) ^ t * (x₀ - 1) := by
    intro x₀ t
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', pow_succ']; linarith
  have hexp_decay : ∀ x₀ ∈ Metric.ball (1 : ℝ) 1, ∀ t : ℕ,
      ‖(fun x : ℝ ↦ x / 2 + 1 / 2)^[t] x₀ - 1‖ ≤
        1 * ‖x₀ - 1‖ * Real.exp (-Real.log 2 * t) := by
    intro x₀ _ t
    have hexp_t : Real.exp (-Real.log 2 * (t : ℝ)) = (1 / 2 : ℝ) ^ t := by
      rw [mul_comm (-Real.log 2) (t : ℝ), Real.exp_nat_mul, Real.exp_neg,
        Real.exp_log zero_lt_two, one_div]
    rw [hiter x₀ t, hexp_t, norm_mul, Real.norm_of_nonneg (pow_nonneg (by norm_num) t)]
    linarith
  have hnot : ¬ (∀ x₀ ∈ Metric.ball (1 : ℝ) 1, ∀ t : ℕ,
      ‖(fun x : ℝ ↦ x / 2 + 1 / 2)^[t] x₀‖ ≤
        1 * ‖x₀ - 1‖ * Real.exp (-Real.log 2 * t)) := by
    intro h
    obtain ⟨x₀, hx₀, t, hlt⟩ := eq14_literal_false_of_nonzero_eq
      (fun x : ℝ ↦ x / 2 + 1 / 2) (x_star := (1 : ℝ)) (k := 1) (lam := Real.log 2)
      one_ne_zero zero_lt_one
    exact not_le_of_gt hlt (h x₀ hx₀ t)
  refine ⟨hfp, hC1, zero_lt_one, Real.log_pos one_lt_two, zero_lt_one,
    by norm_num, by norm_num, hexp_decay, hnot⟩

private lemma exists_lipschitzOnWith_closedBall_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x_star : E} {r ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ < r)
    (hf : ContDiffOn ℝ 1 f (Metric.ball x_star r)) :
    ∃ L ≥ 1, LipschitzOnWith (Real.toNNReal L) f (Metric.closedBall x_star ρ) := by
  let K : Set E := Metric.closedBall x_star ρ
  have hC1_at : ∀ z ∈ K, ContDiffAt ℝ 1 f z := fun z hz ↦
    hf.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hρr hz))
  have hdiff : ∀ z ∈ K, DifferentiableAt ℝ f z := fun z hz ↦
    (hC1_at z hz).differentiableAt one_ne_zero
  have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ f z‖) K := fun z hz ↦
    ((hC1_at z hz).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  obtain ⟨z₀, _, hz₀⟩ :=
    (isCompact_closedBall x_star ρ).exists_isMaxOn ⟨x_star, Metric.mem_closedBall_self hρ0⟩ hcont
  let L : ℝ := max 1 ‖fderiv ℝ f z₀‖
  have hL0 : 0 ≤ L := le_trans zero_le_one (le_max_left 1 _)
  refine ⟨L, le_max_left 1 _,
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le hdiff (fun z hz ↦ ?_) (convex_closedBall x_star ρ)⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL0]
  exact (hz₀ hz).trans (le_max_right 1 _)

private lemma iterate_dist_le_of_lipschitzOn
    {E : Type*} [NormedAddCommGroup E]
    {f : E → E} {S : Set E} {L : ℝ} (hL : 0 ≤ L) (hlip : LipschitzOnWith (Real.toNNReal L) f S)
    {x y : E} (hx : ∀ k : ℕ, f^[k] x ∈ S) (hy : ∀ k : ℕ, f^[k] y ∈ S) (t : ℕ) :
    ‖f^[t] x - f^[t] y‖ ≤ L ^ t * ‖x - y‖ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    have hdist := hlip.dist_le_mul _ (hx t) _ (hy t)
    rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm] at hdist
    exact hdist.trans ((mul_le_mul_of_nonneg_left ih hL).trans_eq (mul_assoc _ _ _).symm)

private lemma converse_lyapunov_of_lipschitzOn
    {E : Type*} [NormedAddCommGroup E]
    {f : E → E} {x_star : E} {k lam L : ℝ} {D S : Set E}
    (hk : 0 < k) (hlam : 0 < lam) (hL : 0 ≤ L) (hlip : LipschitzOnWith (Real.toNNReal L) f S)
    (hS : ∀ x ∈ D, ∀ t : ℕ, f^[t] x ∈ S)
    (hexp : ∀ x₀ ∈ D, ∀ t : ℕ,
      ‖f^[t] x₀ - x_star‖ ≤ k * ‖x₀ - x_star‖ * Real.exp (-lam * t)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∃ c₄ > 0, ∃ V : E → ℝ,
      ∀ x ∈ D, ∀ y ∈ D,
        c₁ * ‖x - x_star‖ ^ 2 ≤ V x ∧
        V x ≤ c₂ * ‖x - x_star‖ ^ 2 ∧
        V (f x) - V x ≤ -c₃ * ‖x - x_star‖ ^ 2 ∧
        |V x - V y| ≤ c₄ * ‖x - y‖ * (‖x - x_star‖ + ‖y - x_star‖) := by
  have hlim : Tendsto (fun N : ℕ ↦ k ^ 2 * Real.exp (-2 * lam * (N + 1 : ℕ))) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ k ^ 2 * Real.exp (-2 * lam * (N + 1 : ℕ))) =
        fun N : ℕ ↦ k ^ 2 * (Real.exp (-2 * lam)) ^ (N + 1) := by
      ext N; rw [mul_comm (-2 * lam) ((N + 1 : ℕ) : ℝ), Real.exp_nat_mul]
    rw [heq]
    have hlt1 : Real.exp (-2 * lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt1).comp
      (tendsto_add_atTop_nat 1)
    simpa using h0.const_mul (k ^ 2)
  obtain ⟨N₀, hN₀⟩ := (hlim.eventually (Iio_mem_nhds zero_lt_one)).exists
  let N : ℕ := N₀ + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 N₀
  have hN_cond : k ^ 2 * Real.exp (-2 * lam * N) < 1 := by simpa [N] using hN₀
  let V : E → ℝ := fun x ↦ ∑ t ∈ Finset.range N, ‖f^[t] x - x_star‖ ^ 2
  let c₁ : ℝ := 1
  let c₂ : ℝ := k ^ 2 * ∑ t ∈ Finset.range N, Real.exp (-2 * lam * t)
  let c₃ : ℝ := 1 - k ^ 2 * Real.exp (-2 * lam * N)
  let c₄ : ℝ := ∑ t ∈ Finset.range N, k * Real.exp (-lam * t) * L ^ t
  have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr hN1
  have hc₁ : 0 < c₁ := zero_lt_one
  have hc₂ : 0 < c₂ := mul_pos (sq_pos_of_pos hk)
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, h0_mem⟩)
  have hc₃ : 0 < c₃ := sub_pos.mpr hN_cond
  have hc₄ : 0 < c₄ := Finset.sum_pos' (fun t _ ↦ by positivity)
    ⟨0, h0_mem, by simp [hk]⟩
  refine ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, V, fun x hx y hy ↦ ?_⟩
  have hexp_sq : ∀ t : ℕ, (Real.exp (-lam * t)) ^ 2 = Real.exp (-2 * lam * t) := fun t ↦ by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h1 : c₁ * ‖x - x_star‖ ^ 2 ≤ V x := by
    simpa [c₁, V] using Finset.single_le_sum (f := fun t ↦ ‖f^[t] x - x_star‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) h0_mem
  have h2 : V x ≤ c₂ * ‖x - x_star‖ ^ 2 := by
    calc V x ≤ ∑ t ∈ Finset.range N, (k * ‖x - x_star‖ * Real.exp (-lam * t)) ^ 2 :=
          Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hexp x hx t) 2
      _ = ∑ t ∈ Finset.range N, k ^ 2 * Real.exp (-2 * lam * t) * ‖x - x_star‖ ^ 2 := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [mul_pow, mul_pow, hexp_sq t]; ring
      _ = c₂ * ‖x - x_star‖ ^ 2 := by
          dsimp [c₂]; rw [Finset.mul_sum, Finset.sum_mul]
  have h3 : V (f x) - V x ≤ -c₃ * ‖x - x_star‖ ^ 2 := by
    have hVf : V (f x) = ∑ t ∈ Finset.range N, ‖f^[t + 1] x - x_star‖ ^ 2 :=
      Finset.sum_congr rfl fun t _ ↦ by rw [Function.iterate_succ_apply]
    have htele : V (f x) - V x = ‖f^[N] x - x_star‖ ^ 2 - ‖x - x_star‖ ^ 2 := by
      rw [hVf]; simpa [V] using Finset.sum_range_sub (fun t ↦ ‖f^[t] x - x_star‖ ^ 2) N
    have hN_sq : ‖f^[N] x - x_star‖ ^ 2 ≤
        (k ^ 2 * Real.exp (-2 * lam * N)) * ‖x - x_star‖ ^ 2 := by
      calc ‖f^[N] x - x_star‖ ^ 2
          ≤ (k * ‖x - x_star‖ * Real.exp (-lam * N)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hexp x hx N) 2
        _ = (k ^ 2 * Real.exp (-2 * lam * N)) * ‖x - x_star‖ ^ 2 := by
              rw [mul_pow, mul_pow, hexp_sq N]; ring
    rw [htele]; dsimp [c₃]; linarith
  have h4 : |V x - V y| ≤ c₄ * ‖x - y‖ * (‖x - x_star‖ + ‖y - x_star‖) := by
    have hterm : ∀ t : ℕ, |‖f^[t] x - x_star‖ ^ 2 - ‖f^[t] y - x_star‖ ^ 2| ≤
        (k * Real.exp (-lam * t) * L ^ t) * ‖x - y‖ * (‖x - x_star‖ + ‖y - x_star‖) := fun t ↦ by
      have hdiff_sq : |‖f^[t] x - x_star‖ ^ 2 - ‖f^[t] y - x_star‖ ^ 2| =
          |‖f^[t] x - x_star‖ - ‖f^[t] y - x_star‖| *
            (‖f^[t] x - x_star‖ + ‖f^[t] y - x_star‖) := by
        rw [show ‖f^[t] x - x_star‖ ^ 2 - ‖f^[t] y - x_star‖ ^ 2 =
            (‖f^[t] x - x_star‖ - ‖f^[t] y - x_star‖) *
              (‖f^[t] x - x_star‖ + ‖f^[t] y - x_star‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hnorm_diff : |‖f^[t] x - x_star‖ - ‖f^[t] y - x_star‖| ≤ ‖f^[t] x - f^[t] y‖ := by
        simpa [sub_sub_sub_cancel_right] using
          abs_norm_sub_norm_le (f^[t] x - x_star) (f^[t] y - x_star)
      have hlip_t := iterate_dist_le_of_lipschitzOn hL hlip (hS x hx) (hS y hy) t
      have hsum_t : ‖f^[t] x - x_star‖ + ‖f^[t] y - x_star‖ ≤
          k * Real.exp (-lam * t) * (‖x - x_star‖ + ‖y - x_star‖) := by
        have := add_le_add (hexp x hx t) (hexp y hy t); linarith
      calc |‖f^[t] x - x_star‖ ^ 2 - ‖f^[t] y - x_star‖ ^ 2|
          = |‖f^[t] x - x_star‖ - ‖f^[t] y - x_star‖| *
              (‖f^[t] x - x_star‖ + ‖f^[t] y - x_star‖) := hdiff_sq
        _ ≤ (L ^ t * ‖x - y‖) * (k * Real.exp (-lam * t) * (‖x - x_star‖ + ‖y - x_star‖)) :=
              mul_le_mul (hnorm_diff.trans hlip_t) hsum_t
                (add_nonneg (norm_nonneg _) (norm_nonneg _))
                (mul_nonneg (pow_nonneg hL t) (norm_nonneg _))
        _ = (k * Real.exp (-lam * t) * L ^ t) * ‖x - y‖ * (‖x - x_star‖ + ‖y - x_star‖) := by
              ring
    calc |V x - V y|
        = |∑ t ∈ Finset.range N, (‖f^[t] x - x_star‖ ^ 2 - ‖f^[t] y - x_star‖ ^ 2)| := by
            simp [V, Finset.sum_sub_distrib]
      _ ≤ ∑ t ∈ Finset.range N, |‖f^[t] x - x_star‖ ^ 2 - ‖f^[t] y - x_star‖ ^ 2| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range N,
            (k * Real.exp (-lam * t) * L ^ t) * ‖x - y‖ * (‖x - x_star‖ + ‖y - x_star‖) :=
            Finset.sum_le_sum fun t _ ↦ hterm t
      _ = c₄ * ‖x - y‖ * (‖x - x_star‖ + ‖y - x_star‖) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
  exact ⟨h1, h2, h3, h4⟩

private lemma exists_lyapunov_package_of_exp_stable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x_star : E} {r k lam r₀ : ℝ}
    (hfp : Function.IsFixedPt f x_star) (hf : ContDiffOn ℝ 1 f (Metric.ball x_star r))
    (hk : 0 < k) (hlam : 0 < lam) (hr₀ : 0 < r₀) (hr₀_rk : r₀ < r / k)
    (hexp : ∀ x₀ ∈ Metric.ball x_star r₀, ∀ t : ℕ,
      ‖f^[t] x₀ - x_star‖ ≤ k * ‖x₀ - x_star‖ * Real.exp (-lam * t)) :
    ∃ L_f : ℝ, 0 ≤ L_f ∧
      (∀ x ∈ Metric.ball x_star r₀, ‖f x - x_star‖ ≤ L_f * ‖x - x_star‖) ∧
      ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∃ c₄ > 0, ∃ V : E → ℝ,
        ∀ x ∈ Metric.ball x_star r₀, ∀ y ∈ Metric.ball x_star r₀,
          c₁ * ‖x - x_star‖ ^ 2 ≤ V x ∧
          V x ≤ c₂ * ‖x - x_star‖ ^ 2 ∧
          V (f x) - V x ≤ -c₃ * ‖x - x_star‖ ^ 2 ∧
          |V x - V y| ≤ c₄ * ‖x - y‖ * (‖x - x_star‖ + ‖y - x_star‖) := by
  have hkr₀_nn : 0 ≤ k * r₀ := mul_nonneg hk.le hr₀.le
  have hkr₀_lt : k * r₀ < r := by rwa [← lt_div_iff₀' hk]
  obtain ⟨L_f, hLf1, hlip⟩ :=
    exists_lipschitzOnWith_closedBall_of_contDiffOn hkr₀_nn hkr₀_lt hf
  have hLf0 : 0 ≤ L_f := le_trans zero_le_one hLf1
  have hS : ∀ x ∈ Metric.ball x_star r₀, ∀ t : ℕ,
      f^[t] x ∈ Metric.closedBall x_star (k * r₀) := fun x hx t ↦ by
    have hx' : ‖x - x_star‖ < r₀ := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hexp_le1 : Real.exp (-lam * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg t))
    calc ‖f^[t] x - x_star‖
        ≤ k * ‖x - x_star‖ * Real.exp (-lam * t) := hexp x hx t
      _ ≤ k * ‖x - x_star‖ * 1 := mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
      _ ≤ k * r₀ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hx'.le hk.le
  have hf_lip : ∀ x ∈ Metric.ball x_star r₀, ‖f x - x_star‖ ≤ L_f * ‖x - x_star‖ := by
    intro x hx
    have hdist := hlip.dist_le_mul x (hS x hx 0) x_star (Metric.mem_closedBall_self hkr₀_nn)
    rwa [hfp.eq, Real.coe_toNNReal L_f hLf0, dist_eq_norm, dist_eq_norm] at hdist
  obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, V, hV⟩ :=
    converse_lyapunov_of_lipschitzOn hk hlam hLf0 hlip hS hexp
  exact ⟨L_f, hLf0, hf_lip, c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, V, hV⟩

/-- Finite-time quadratic converse Lyapunov function on `Metric.ball x_star r₀` (`r₀ < r / k`)
for a locally `C¹` map on a finite-dimensional real normed space satisfying an exponential decay
bound. -/
theorem converse_lyapunov_of_exp_stable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x_star : E} {r k lam r₀ : ℝ}
    (hfp : Function.IsFixedPt f x_star) (hf : ContDiffOn ℝ 1 f (Metric.ball x_star r))
    (hk : 0 < k) (hlam : 0 < lam) (hr₀ : 0 < r₀) (hr₀_rk : r₀ < r / k)
    (hexp : ∀ x₀ ∈ Metric.ball x_star r₀, ∀ t : ℕ,
      ‖f^[t] x₀ - x_star‖ ≤ k * ‖x₀ - x_star‖ * Real.exp (-lam * t)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ c₃ > 0, ∃ c₄ > 0, ∃ V : E → ℝ,
      ∀ x ∈ Metric.ball x_star r₀, ∀ y ∈ Metric.ball x_star r₀,
        c₁ * ‖x - x_star‖ ^ 2 ≤ V x ∧
        V x ≤ c₂ * ‖x - x_star‖ ^ 2 ∧
        V (f x) - V x ≤ -c₃ * ‖x - x_star‖ ^ 2 ∧
        |V x - V y| ≤ c₄ * ‖x - y‖ * (‖x - x_star‖ + ‖y - x_star‖) := by
  obtain ⟨_, _, _, c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, V, hV⟩ :=
    exists_lyapunov_package_of_exp_stable hfp hf hk hlam hr₀ hr₀_rk hexp
  exact ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, V, hV⟩

/-! ### Theorem B.5: Global and Local Exponential Stability Under Disturbances -/

private lemma exists_small_perturbation_bound (c₃ c₄ L_f : ℝ)
    (hc₃ : 0 < c₃) (hc₄ : 0 < c₄) (hLf : 0 ≤ L_f) :
    ∃ δ₀ > 0, δ₀ ≤ 1 ∧ c₄ * δ₀ * (2 * L_f + δ₀) < c₃ := by
  let δ₀ : ℝ := min 1 (c₃ / (2 * c₄ * (2 * L_f + 1) + 1))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
  have hpos_den : 0 < 2 * c₄ * (2 * L_f + 1) + 1 := by positivity
  have hsmall : c₄ * δ₀ * (2 * L_f + δ₀) < c₃ := by
    have h1 : δ₀ ≤ c₃ / (2 * c₄ * (2 * L_f + 1) + 1) := min_le_right _ _
    have h2 : c₄ * δ₀ * (2 * L_f + δ₀) ≤ c₄ * δ₀ * (2 * L_f + 1) := by
      have : 2 * L_f + δ₀ ≤ 2 * L_f + 1 := by linarith
      gcongr
    have h3 : c₄ * δ₀ * (2 * L_f + 1) ≤
        c₄ * (c₃ / (2 * c₄ * (2 * L_f + 1) + 1)) * (2 * L_f + 1) := by
      gcongr
    have h4 : c₄ * (c₃ / (2 * c₄ * (2 * L_f + 1) + 1)) * (2 * L_f + 1) < c₃ := by
      rw [mul_comm c₄, mul_assoc, div_mul_eq_mul_div, mul_comm c₃, div_lt_iff₀ hpos_den]
      nlinarith
    linarith
  exact ⟨δ₀, hδ₀_pos, hδ₀_le1, hsmall⟩

private lemma lyapunov_sq_to_norm_bound
    {E : Type*} [NormedAddCommGroup E]
    {V : E → ℝ} {x_star x y : E} {c₁ c₂ q c : ℝ} {m : ℕ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq0 : 0 ≤ q) (hc : Real.sqrt q ≤ c)
    (hx : c₁ * ‖x - x_star‖ ^ 2 ≤ V x) (hy : V y ≤ c₂ * ‖y - x_star‖ ^ 2)
    (hV : V x ≤ q ^ m * V y) :
    ‖x - x_star‖ ≤ Real.sqrt (c₂ / c₁) * c ^ m * ‖y - x_star‖ := by
  have h1 : c₁ * ‖x - x_star‖ ^ 2 ≤ q ^ m * (c₂ * ‖y - x_star‖ ^ 2) :=
    hx.trans (hV.trans (mul_le_mul_of_nonneg_left hy (pow_nonneg hq0 m)))
  have hdiv : ‖x - x_star‖ ^ 2 ≤ (c₂ / c₁) * q ^ m * ‖y - x_star‖ ^ 2 := by
    rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hc₁]
    linarith
  have hqm : q ^ m ≤ (c ^ m) ^ 2 := by
    calc q ^ m = ((Real.sqrt q) ^ 2) ^ m := by rw [Real.sq_sqrt hq0]
      _ = ((Real.sqrt q) ^ m) ^ 2 := by rw [← pow_mul, mul_comm 2 m, pow_mul]
      _ ≤ (c ^ m) ^ 2 := pow_le_pow_left₀ (pow_nonneg (Real.sqrt_nonneg _) _)
            (pow_le_pow_left₀ (Real.sqrt_nonneg _) hc m) 2
  have hsq : ‖x - x_star‖ ^ 2 ≤ (Real.sqrt (c₂ / c₁) * c ^ m * ‖y - x_star‖) ^ 2 := by
    have hc₂₁ : 0 ≤ c₂ / c₁ := (div_pos hc₂ hc₁).le
    calc ‖x - x_star‖ ^ 2 ≤ (c₂ / c₁) * q ^ m * ‖y - x_star‖ ^ 2 := hdiv
      _ ≤ (c₂ / c₁) * (c ^ m) ^ 2 * ‖y - x_star‖ ^ 2 := by gcongr
      _ = (Real.sqrt (c₂ / c₁) * c ^ m * ‖y - x_star‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hc₂₁]
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (pow_nonneg ((Real.sqrt_nonneg _).trans hc) m)) (norm_nonneg _))

private lemma lyapunov_q_mem_Ico {c₂ c₃ c₄ L_f δ₀ : ℝ}
    (hc₂ : 0 < c₂) (hsmall : c₄ * δ₀ * (2 * L_f + δ₀) < c₃) :
    max 0 (1 - (c₃ - c₄ * δ₀ * (2 * L_f + δ₀)) / c₂) ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_lt zero_lt_one (by linarith [div_pos (sub_pos.mpr hsmall) hc₂])⟩

private lemma lyapunov_perturbed_step_on
    {E : Type*} [NormedAddCommGroup E]
    {f g : E → E} {x_star : E} {V : E → ℝ} {D : Set E} {c₁ c₂ c₃ c₄ L_f δ₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₄ : 0 < c₄)
    (hδ₀ : 0 ≤ δ₀) (hsmall : c₄ * δ₀ * (2 * L_f + δ₀) < c₃)
    (hV : ∀ x ∈ D, ∀ y ∈ D,
      c₁ * ‖x - x_star‖ ^ 2 ≤ V x ∧
      V x ≤ c₂ * ‖x - x_star‖ ^ 2 ∧
      V (f x) - V x ≤ -c₃ * ‖x - x_star‖ ^ 2 ∧
      |V x - V y| ≤ c₄ * ‖x - y‖ * (‖x - x_star‖ + ‖y - x_star‖))
    {x : E} (hx : x ∈ D) (hfx_D : f x ∈ D) (hFx_D : f x + g x ∈ D)
    (hfx_norm : ‖f x - x_star‖ ≤ L_f * ‖x - x_star‖)
    (hg_norm : ‖g x‖ ≤ δ₀ * ‖x - x_star‖) :
    V (f x + g x) ≤ max 0 (1 - (c₃ - c₄ * δ₀ * (2 * L_f + δ₀)) / c₂) * V x := by
  let c₃' : ℝ := c₃ - c₄ * δ₀ * (2 * L_f + δ₀)
  have hc₃' : 0 < c₃' := sub_pos.mpr hsmall
  have hFx_norm : ‖f x + g x - x_star‖ ≤ (L_f + δ₀) * ‖x - x_star‖ := by
    calc ‖f x + g x - x_star‖ = ‖(f x - x_star) + g x‖ := by abel_nf
      _ ≤ ‖f x - x_star‖ + ‖g x‖ := norm_add_le _ _
      _ ≤ L_f * ‖x - x_star‖ + δ₀ * ‖x - x_star‖ := add_le_add hfx_norm hg_norm
      _ = (L_f + δ₀) * ‖x - x_star‖ := by ring
  have hVx_nn : 0 ≤ V x := le_trans (mul_nonneg hc₁.le (sq_nonneg _)) (hV x hx x hx).1
  have hVx_le : V x ≤ c₂ * ‖x - x_star‖ ^ 2 := (hV x hx x hx).2.1
  have hVf : V (f x) - V x ≤ -c₃ * ‖x - x_star‖ ^ 2 := (hV x hx x hx).2.2.1
  have hVdiff := (hV (f x + g x) hFx_D (f x) hfx_D).2.2.2
  have hV_pert : V (f x + g x) - V (f x) ≤ c₄ * δ₀ * (2 * L_f + δ₀) * ‖x - x_star‖ ^ 2 := by
    have hsub : (f x + g x) - f x = g x := by abel
    calc V (f x + g x) - V (f x) ≤ |V (f x + g x) - V (f x)| := le_abs_self _
      _ ≤ c₄ * ‖(f x + g x) - f x‖ * (‖f x + g x - x_star‖ + ‖f x - x_star‖) := hVdiff
      _ = c₄ * ‖g x‖ * (‖f x + g x - x_star‖ + ‖f x - x_star‖) := by rw [hsub]
      _ ≤ c₄ * (δ₀ * ‖x - x_star‖) * ((L_f + δ₀) * ‖x - x_star‖ + L_f * ‖x - x_star‖) := by
            have hsum := add_le_add hFx_norm hfx_norm
            gcongr
      _ = c₄ * δ₀ * (2 * L_f + δ₀) * ‖x - x_star‖ ^ 2 := by ring
  have hstep : V (f x + g x) - V x ≤ -c₃' * ‖x - x_star‖ ^ 2 := by dsimp [c₃']; linarith
  have hneg : -c₃' * ‖x - x_star‖ ^ 2 ≤ -(c₃' / c₂) * V x := by
    have hmul : (c₃' / c₂) * V x ≤ c₃' * ‖x - x_star‖ ^ 2 := by
      calc (c₃' / c₂) * V x ≤ (c₃' / c₂) * (c₂ * ‖x - x_star‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hVx_le (div_pos hc₃' hc₂).le
        _ = c₃' * ‖x - x_star‖ ^ 2 := by field_simp [hc₂.ne']
    linarith
  exact (by linarith : V (f x + g x) ≤ (1 - c₃' / c₂) * V x).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hVx_nn)

private lemma ball_step_of_linear_bounds
    {E : Type*} [NormedAddCommGroup E]
    {f g : E → E} {x_star : E} {L_f δ₀ r₁ r₀ : ℝ}
    (hLf0 : 0 ≤ L_f) (hδ₀_le1 : δ₀ ≤ 1) (hr₁_Lf : (L_f + 1) * r₁ ≤ r₀)
    {x : E} (hx : x ∈ Metric.ball x_star r₁)
    (hfx : ‖f x - x_star‖ ≤ L_f * ‖x - x_star‖) (hgx : ‖g x‖ ≤ δ₀ * ‖x - x_star‖) :
    f x ∈ Metric.ball x_star r₀ ∧ f x + g x ∈ Metric.ball x_star r₀ := by
  have hxr₁ : ‖x - x_star‖ < r₁ := by rwa [Metric.mem_ball, dist_eq_norm] at hx
  have hlt : (L_f + 1) * ‖x - x_star‖ < (L_f + 1) * r₁ :=
    mul_lt_mul_of_pos_left hxr₁ (by linarith)
  have hfx_ball : f x ∈ Metric.ball x_star r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hle : L_f * ‖x - x_star‖ ≤ (L_f + 1) * ‖x - x_star‖ := by
      nlinarith [norm_nonneg (x - x_star)]
    linarith
  have hFx_ball : f x + g x ∈ Metric.ball x_star r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hFx : ‖f x + g x - x_star‖ ≤ (L_f + δ₀) * ‖x - x_star‖ := by
      calc ‖f x + g x - x_star‖ = ‖(f x - x_star) + g x‖ := by abel_nf
        _ ≤ ‖f x - x_star‖ + ‖g x‖ := norm_add_le _ _
        _ ≤ L_f * ‖x - x_star‖ + δ₀ * ‖x - x_star‖ := add_le_add hfx hgx
        _ = (L_f + δ₀) * ‖x - x_star‖ := by ring
    have hle : (L_f + δ₀) * ‖x - x_star‖ ≤ (L_f + 1) * ‖x - x_star‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  exact ⟨hfx_ball, hFx_ball⟩

private lemma lyapunov_ball_step_of_lt
    {E : Type*} [NormedAddCommGroup E]
    {V : E → ℝ} {x_star y z : E} {c₁ c₂ r₁ q : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hq1 : q < 1)
    (hy_lt : ‖y - x_star‖ < Real.sqrt (c₁ / c₂) * r₁)
    (hy_V1 : 0 ≤ V y) (hy_V2 : V y ≤ c₂ * ‖y - x_star‖ ^ 2)
    (hz_V1 : c₁ * ‖z - x_star‖ ^ 2 ≤ V z) (hz_V2 : V z ≤ q * V y) :
    z ∈ Metric.ball x_star r₁ := by
  have hr₁_pos : 0 < r₁ := by
    have h0 : 0 < Real.sqrt (c₁ / c₂) * r₁ := lt_of_le_of_lt (norm_nonneg _) hy_lt
    exact (mul_pos_iff.mp h0).elim (fun h ↦ h.2)
      (fun h ↦ absurd h.1 (not_lt_of_ge (Real.sqrt_nonneg _)))
  have hsq : ‖y - x_star‖ ^ 2 < (Real.sqrt (c₁ / c₂) * r₁) ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (y - x_star)]) hy_lt
  rw [mul_pow, Real.sq_sqrt (div_pos hc₁ hc₂).le] at hsq
  have hVy_lt : V y < c₁ * r₁ ^ 2 := by
    calc V y ≤ c₂ * ‖y - x_star‖ ^ 2 := hy_V2
      _ < c₂ * (c₁ / c₂ * r₁ ^ 2) := mul_lt_mul_of_pos_left hsq hc₂
      _ = c₁ * r₁ ^ 2 := by field_simp [hc₂.ne']
  have hVz_lt : V z < c₁ * r₁ ^ 2 :=
    hz_V2.trans_lt ((mul_le_of_le_one_left hy_V1 hq1.le).trans_lt hVy_lt)
  have hsq_lt : ‖z - x_star‖ ^ 2 < r₁ ^ 2 :=
    (mul_lt_mul_iff_right₀ hc₁).mp (lt_of_le_of_lt hz_V1 hVz_lt)
  rw [Metric.mem_ball, dist_eq_norm]
  nlinarith [norm_nonneg (z - x_star), hr₁_pos]

/-- Persistence of global exponential stability under small linearly bounded disturbances `h`
for a globally Lipschitz map `f` on a normed additive commutative group. -/
theorem global_exp_stability_under_disturbances
    {E : Type*} [NormedAddCommGroup E]
    {f : E → E} {x_star : E} {L_f : NNReal} {k lam : ℝ}
    (hfp : Function.IsFixedPt f x_star) (hlip : LipschitzWith L_f f)
    (hk : 0 < k) (hlam : 0 < lam)
    (hexp : ∀ x₀ : E, ∀ t : ℕ, ‖f^[t] x₀ - x_star‖ ≤ k * ‖x₀ - x_star‖ * Real.exp (-lam * t)) :
    ∃ δ₀ > 0, ∀ h : E → E, (∀ x : E, ‖h x‖ ≤ δ₀ * ‖x - x_star‖) →
      Function.IsFixedPt (fun x ↦ f x + h x) x_star ∧
      ∃ k' > 0, ∃ lam' > 0, ∃ c ∈ Set.Ico (0 : ℝ) 1,
        (∀ x₀ : E, ∀ t : ℕ,
          ‖(fun x ↦ f x + h x)^[t] x₀ - x_star‖ ≤ k' * c ^ t * ‖x₀ - x_star‖ ∧
          ‖(fun x ↦ f x + h x)^[t] x₀ - x_star‖ ≤
            k' * ‖x₀ - x_star‖ * Real.exp (-lam' * t)) ∧
        Dynamics.IsLocallyExpStablePt (fun x ↦ f x + h x) x_star := by
  have hlip_on : LipschitzOnWith (Real.toNNReal (L_f : ℝ)) f Set.univ := by
    rw [Real.toNNReal_coe]; exact hlip.lipschitzOnWith
  obtain ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, V, hV⟩ :=
    converse_lyapunov_of_lipschitzOn hk hlam L_f.coe_nonneg hlip_on (fun _ _ _ ↦ Set.mem_univ _)
      (fun x₀ _ t ↦ hexp x₀ t)
  obtain ⟨δ₀, hδ₀_pos, _, hδ₀_small⟩ :=
    exists_small_perturbation_bound c₃ c₄ (L_f : ℝ) hc₃ hc₄ L_f.coe_nonneg
  refine ⟨δ₀, hδ₀_pos, fun h hh ↦ ?_⟩
  let F : E → E := fun x ↦ f x + h x
  have hh_star : h x_star = 0 := by
    have h0 := hh x_star
    simpa only [sub_self, norm_zero, mul_zero, norm_le_zero_iff] using h0
  have hfp_F : Function.IsFixedPt F x_star := by simp [F, Function.IsFixedPt, hfp.eq, hh_star]
  have hf_lip : ∀ x : E, ‖f x - x_star‖ ≤ (L_f : ℝ) * ‖x - x_star‖ := fun x ↦ by
    simpa [hfp.eq, dist_eq_norm] using hlip.dist_le_mul x x_star
  let q : ℝ := max 0 (1 - (c₃ - c₄ * δ₀ * (2 * (L_f : ℝ) + δ₀)) / c₂)
  obtain ⟨hq0, hq1⟩ := (lyapunov_q_mem_Ico hc₂ hδ₀_small : q ∈ Set.Ico (0 : ℝ) 1)
  have hV_iter : ∀ x₀ : E, ∀ t : ℕ, V (F^[t] x₀) ≤ q ^ t * V x₀ := fun x₀ t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      have hstep : V (F (F^[t] x₀)) ≤ q * V (F^[t] x₀) :=
        lyapunov_perturbed_step_on hc₁ hc₂ hc₄ hδ₀_pos.le hδ₀_small hV
          (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (hf_lip (F^[t] x₀)) (hh (F^[t] x₀))
      exact hstep.trans (mul_le_mul_of_nonneg_left ih hq0)
  let k' : ℝ := Real.sqrt (c₂ / c₁)
  have hk'_pos : 0 < k' := Real.sqrt_pos.mpr (div_pos hc₂ hc₁)
  let c : ℝ := max (1 / 2 : ℝ) (Real.sqrt q)
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc0 : 0 ≤ c := hc_pos.le
  have hc1 : c < 1 := max_lt (by norm_num) (by simpa using Real.sqrt_lt_sqrt hq0 hq1)
  let lam' : ℝ := -Real.log c
  have hlam'_pos : 0 < lam' := neg_pos.mpr (Real.log_neg hc_pos hc1)
  have hdecay : ∀ x₀ : E, ∀ t : ℕ,
      ‖F^[t] x₀ - x_star‖ ≤ k' * c ^ t * ‖x₀ - x_star‖ ∧
      ‖F^[t] x₀ - x_star‖ ≤ k' * ‖x₀ - x_star‖ * Real.exp (-lam' * t) := fun x₀ t ↦ by
    have hnorm_c := lyapunov_sq_to_norm_bound hc₁ hc₂ hq0 (c := c) (le_max_right _ _)
      (hV (F^[t] x₀) (Set.mem_univ _) (F^[t] x₀) (Set.mem_univ _)).1
      (hV x₀ (Set.mem_univ _) x₀ (Set.mem_univ _)).2.1 (hV_iter x₀ t)
    have hexp_c : Real.exp (-lam' * (t : ℝ)) = c ^ t := by
      dsimp [lam']
      rw [neg_neg, mul_comm (Real.log c) (t : ℝ), Real.exp_nat_mul, Real.exp_log hc_pos]
    exact ⟨hnorm_c, by rw [hexp_c]; exact hnorm_c.trans_eq (by ring)⟩
  refine ⟨hfp_F, k', hk'_pos, lam', hlam'_pos, c, ⟨hc0, hc1⟩, hdecay,
    ⟨hfp_F, 1, zero_lt_one, k', hk'_pos, c, ⟨hc0, hc1⟩, fun x₀ _ t ↦ (hdecay x₀ t).1⟩⟩

/-- Persistence of local exponential stability under small linearly bounded disturbances near a
fixed point `x_star` of a `C¹` map satisfying an explicit exponential decay bound on
`Metric.ball x_star r₀` (`r₀ < r / k`) in a finite-dimensional real normed space. -/
theorem local_exp_stability_under_disturbances_of_exp_stable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x_star : E} {r k lam r₀ : ℝ}
    (hfp : Function.IsFixedPt f x_star) (hf : ContDiffOn ℝ 1 f (Metric.ball x_star r))
    (hk : 0 < k) (hlam : 0 < lam) (hr₀ : 0 < r₀) (hr₀_rk : r₀ < r / k)
    (hexp : ∀ x₀ ∈ Metric.ball x_star r₀, ∀ t : ℕ,
      ‖f^[t] x₀ - x_star‖ ≤ k * ‖x₀ - x_star‖ * Real.exp (-lam * t)) :
    ∃ δ₀ > 0, ∀ r' > 0, ∀ h : E → E,
      (∀ x ∈ Metric.ball x_star r', ‖h x‖ ≤ δ₀ * ‖x - x_star‖) →
      Dynamics.IsLocallyExpStablePt (fun x ↦ f x + h x) x_star := by
  obtain ⟨L_f, hLf0, hf_lip, c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, V, hV⟩ :=
    exists_lyapunov_package_of_exp_stable hfp hf hk hlam hr₀ hr₀_rk hexp
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le1, hδ₀_small⟩ :=
    exists_small_perturbation_bound c₃ c₄ L_f hc₃ hc₄ hLf0
  refine ⟨δ₀, hδ₀_pos, fun r' hr' h hh ↦ ?_⟩
  let r₁ : ℝ := min r' (r₀ / (L_f + 2))
  have hr₁_pos : 0 < r₁ := lt_min hr' (div_pos hr₀ (by linarith))
  have hr₁_le_r' : r₁ ≤ r' := min_le_left _ _
  have hr₁_le_r₀ : r₁ ≤ r₀ :=
    (min_le_right _ _).trans (div_le_self hr₀.le (by linarith))
  have hr₁_Lf : (L_f + 1) * r₁ ≤ r₀ := by
    have hle : r₁ ≤ r₀ / (L_f + 2) := min_le_right _ _
    calc (L_f + 1) * r₁ ≤ (L_f + 1) * (r₀ / (L_f + 2)) :=
          mul_le_mul_of_nonneg_left hle (by linarith)
      _ ≤ (L_f + 2) * (r₀ / (L_f + 2)) := by
            have hnn : 0 ≤ r₀ / (L_f + 2) := (div_pos hr₀ (by linarith)).le
            gcongr; linarith
      _ = r₀ := mul_div_cancel₀ r₀ (by linarith)
  let q : ℝ := max 0 (1 - (c₃ - c₄ * δ₀ * (2 * L_f + δ₀)) / c₂)
  obtain ⟨hq0, hq1⟩ := (lyapunov_q_mem_Ico hc₂ hδ₀_small : q ∈ Set.Ico (0 : ℝ) 1)
  let F : E → E := fun x ↦ f x + h x
  have hh_star : h x_star = 0 := by
    have h0 := hh x_star (Metric.mem_ball_self hr')
    simpa only [sub_self, norm_zero, mul_zero, norm_le_zero_iff] using h0
  have hfp_F : Function.IsFixedPt F x_star := by simp [F, Function.IsFixedPt, hfp.eq, hh_star]
  let δ_init : ℝ := min r₁ (Real.sqrt (c₁ / c₂) * r₁)
  have hδ_init_pos : 0 < δ_init :=
    lt_min hr₁_pos (mul_pos (Real.sqrt_pos.mpr (div_pos hc₁ hc₂)) hr₁_pos)
  have horbit : ∀ x₀, ‖x₀ - x_star‖ < δ_init → ∀ t : ℕ,
      F^[t] x₀ ∈ Metric.ball x_star r₁ ∧ V (F^[t] x₀) ≤ q ^ t * V x₀ := by
    intro x₀ hx₀ t
    have hx₀_r₁ : x₀ ∈ Metric.ball x_star r₁ :=
      Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_lt_of_le hx₀ (min_le_left _ _))
    have hx₀_r₀ : x₀ ∈ Metric.ball x_star r₀ := Metric.ball_subset_ball hr₁_le_r₀ hx₀_r₁
    have hVx₀_nn : 0 ≤ V x₀ :=
      le_trans (mul_nonneg hc₁.le (sq_nonneg _)) (hV x₀ hx₀_r₀ x₀ hx₀_r₀).1
    induction t with
    | zero => exact ⟨hx₀_r₁, by simp⟩
    | succ t ih =>
      have iht_r₀ : F^[t] x₀ ∈ Metric.ball x_star r₀ := Metric.ball_subset_ball hr₁_le_r₀ ih.1
      have hfx_norm := hf_lip (F^[t] x₀) iht_r₀
      have hhx_norm := hh (F^[t] x₀) (Metric.ball_subset_ball hr₁_le_r' ih.1)
      obtain ⟨hfx_r₀, hFx_r₀⟩ :=
        ball_step_of_linear_bounds hLf0 hδ₀_le1 hr₁_Lf ih.1 hfx_norm hhx_norm
      have hnext_V : V (F (F^[t] x₀)) ≤ q * V (F^[t] x₀) :=
        lyapunov_perturbed_step_on hc₁ hc₂ hc₄ hδ₀_pos.le hδ₀_small hV
          iht_r₀ hfx_r₀ hFx_r₀ hfx_norm hhx_norm
      have hV_step : V (F^[t + 1] x₀) ≤ q ^ (t + 1) * V x₀ := by
        rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
        exact hnext_V.trans (mul_le_mul_of_nonneg_left ih.2 hq0)
      have hF_r₀ : F^[t + 1] x₀ ∈ Metric.ball x_star r₀ := by
        rw [Function.iterate_succ_apply']; exact hFx_r₀
      have hnext_r₁ : F^[t + 1] x₀ ∈ Metric.ball x_star r₁ :=
        lyapunov_ball_step_of_lt hc₁ hc₂ (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero t))
          (lt_of_lt_of_le hx₀ (min_le_right _ _)) hVx₀_nn
          (hV x₀ hx₀_r₀ x₀ hx₀_r₀).2.1 (hV _ hF_r₀ _ hF_r₀).1 hV_step
      exact ⟨hnext_r₁, hV_step⟩
  refine ⟨hfp_F, δ_init, hδ_init_pos, Real.sqrt (c₂ / c₁),
    Real.sqrt_pos.mpr (div_pos hc₂ hc₁), Real.sqrt q,
    ⟨Real.sqrt_nonneg q, by simpa using Real.sqrt_lt_sqrt hq0 hq1⟩,
    fun x₀ hx₀ t ↦ ?_⟩
  obtain ⟨ht_r₁, ht_V⟩ := horbit x₀ hx₀ t
  have hx₀_r₀ : x₀ ∈ Metric.ball x_star r₀ := Metric.ball_subset_ball hr₁_le_r₀
    (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact lt_of_lt_of_le hx₀ (min_le_left _ _)))
  exact lyapunov_sq_to_norm_bound hc₁ hc₂ hq0 le_rfl
    (hV _ (Metric.ball_subset_ball hr₁_le_r₀ ht_r₁) _
      (Metric.ball_subset_ball hr₁_le_r₀ ht_r₁)).1
    (hV x₀ hx₀_r₀ x₀ hx₀_r₀).2.1 ht_V

private lemma exp_stable_ball_of_attracting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x_star : E}
    (hatt : Dynamics.IsDiscreteAttractingPt f x_star) (hC1 : ContDiffAt ℝ 1 f x_star) :
    ∃ r k lam r₀ : ℝ,
      ContDiffOn ℝ 1 f (Metric.ball x_star r) ∧
      0 < k ∧ 0 < lam ∧ 0 < r₀ ∧ r₀ < r / k ∧
      ∀ x₀ ∈ Metric.ball x_star r₀, ∀ t : ℕ,
        ‖f^[t] x₀ - x_star‖ ≤ k * ‖x₀ - x_star‖ * Real.exp (-lam * t) := by
  rcases hatt.isLocallyExpStablePt hC1 with ⟨_, δ, hδ, k, hk, c, ⟨hc0, hc1⟩, hbound⟩
  obtain ⟨U, hU_mem, hU_C1⟩ := hC1.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff.mp hU_mem
  have hf_C1 : ContDiffOn ℝ 1 f (Metric.ball x_star r) :=
    hU_C1.mono fun z hz ↦ hr_sub (by rwa [Metric.mem_ball] at hz)
  let c' : ℝ := max (1 / 2 : ℝ) c
  have hc'_pos : 0 < c' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc'_lt1 : c' < 1 := max_lt (by norm_num) hc1
  let lam : ℝ := -Real.log c'
  have hlam : 0 < lam := neg_pos.mpr (Real.log_neg hc'_pos hc'_lt1)
  let r₀ : ℝ := min δ (r / (2 * k))
  have hr₀ : 0 < r₀ := lt_min hδ (div_pos hr (by linarith))
  have hr₀_rk : r₀ < r / k := by
    calc r₀ ≤ r / (2 * k) := min_le_right _ _
      _ = (r / k) / 2 := by ring
      _ < r / k := half_lt_self (div_pos hr hk)
  refine ⟨r, k, lam, r₀, hf_C1, hk, hlam, hr₀, hr₀_rk, fun x₀ hx₀ t ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx₀
  have hct : c ^ t ≤ Real.exp (-lam * t) := by
    have hexp_c' : Real.exp (-lam * (t : ℝ)) = c' ^ t := by
      dsimp [lam]
      rw [neg_neg, mul_comm (Real.log c') (t : ℝ), Real.exp_nat_mul, Real.exp_log hc'_pos]
    rw [hexp_c']
    exact pow_le_pow_left₀ hc0 (le_max_right _ _) t
  calc ‖f^[t] x₀ - x_star‖ ≤ k * c ^ t * ‖x₀ - x_star‖ :=
        hbound x₀ (lt_of_lt_of_le hx₀ (min_le_left _ _)) t
    _ ≤ k * Real.exp (-lam * t) * ‖x₀ - x_star‖ := by
          have hnn : 0 ≤ k * ‖x₀ - x_star‖ := mul_nonneg hk.le (norm_nonneg _)
          nlinarith
    _ = k * ‖x₀ - x_star‖ * Real.exp (-lam * t) := by ring

/-- Local exponential stability under small linearly bounded disturbances near a `C¹`
discrete-time attracting fixed point `x_star` on a finite-dimensional real normed space. -/
theorem local_exp_stability_under_disturbances
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x_star : E}
    (hatt : Dynamics.IsDiscreteAttractingPt f x_star) (hC1 : ContDiffAt ℝ 1 f x_star) :
    ∃ δ₀ > 0, ∀ r' > 0, ∀ h : E → E,
      (∀ x ∈ Metric.ball x_star r', ‖h x‖ ≤ δ₀ * ‖x - x_star‖) →
      Dynamics.IsLocallyExpStablePt (fun x ↦ f x + h x) x_star := by
  obtain ⟨r, k, lam, r₀, hf_C1, hk, hlam, hr₀, hr₀_rk, hexp⟩ :=
    exp_stable_ball_of_attracting hatt hC1
  exact local_exp_stability_under_disturbances_of_exp_stable
    hatt.isFixedPt hf_C1 hk hlam hr₀ hr₀_rk hexp

/-- Local exponential stability under little-o autonomous disturbances near a `C¹` discrete-time
attracting fixed point `x_star` on a finite-dimensional real normed space. -/
theorem local_exp_stability_under_littleO_disturbance
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f h : E → E} {x_star : E}
    (hatt : Dynamics.IsDiscreteAttractingPt f x_star) (hC1 : ContDiffAt ℝ 1 f x_star)
    (hlittle : ∀ η > 0, ∃ r' > 0, ∀ x ∈ Metric.ball x_star r', ‖h x‖ ≤ η * ‖x - x_star‖) :
    Dynamics.IsLocallyExpStablePt (fun x ↦ f x + h x) x_star := by
  obtain ⟨δ₀, hδ₀, hstab⟩ := local_exp_stability_under_disturbances hatt hC1
  obtain ⟨r', hr', hbound⟩ := hlittle δ₀ hδ₀
  exact hstab r' hr' h hbound

/-- **Combined Little-o and Exponentially Decaying Non-Autonomous Perturbation Theorem**:
if `f` is `C¹` at a discrete-time attracting fixed point `x_star` on a finite-dimensional real
normed space, `h` is a little-o autonomous disturbance near `x_star`, and `Θ t x` satisfies
`‖Θ t x‖ ≤ C * β ^ t * ‖x - x_star‖` on a ball around `x_star` with `β ∈ [0, 1)`, then the
non-autonomous system `T t x = f x + h x + Θ t x` is locally exponentially stable at `x_star`. -/
theorem local_nonauto_exp_stability_under_littleO_and_decay
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f h : E → E} {Θ : ℕ → E → E} {x_star : E} {r_Θ C β : ℝ}
    (hatt : Dynamics.IsDiscreteAttractingPt f x_star) (hC1 : ContDiffAt ℝ 1 f x_star)
    (hlittle : ∀ η > 0, ∃ r' > 0, ∀ x ∈ Metric.ball x_star r', ‖h x‖ ≤ η * ‖x - x_star‖)
    (hr_Θ : 0 < r_Θ) (hC : 0 ≤ C) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hΘ : ∀ t : ℕ, ∀ x ∈ Metric.ball x_star r_Θ, ‖Θ t x‖ ≤ C * β ^ t * ‖x - x_star‖) :
    Dynamics.IsNonautoLocallyExpStablePt (fun t x ↦ f x + h x + Θ t x) x_star := by
  obtain ⟨r, k, lam, r₀, hf_C1, hk, hlam, hr₀, hr₀_rk, hexp⟩ :=
    exp_stable_ball_of_attracting hatt hC1
  obtain ⟨L_f, hLf0, hf_lip, c₁, hc₁, c₂, hc₂, c₃, hc₃, c₄, hc₄, V, hV⟩ :=
    exists_lyapunov_package_of_exp_stable hatt.isFixedPt hf_C1 hk hlam hr₀ hr₀_rk hexp
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le1, hδ₀_small⟩ :=
    exists_small_perturbation_bound c₃ c₄ L_f hc₃ hc₄ hLf0
  obtain ⟨r_h, hr_h, hh_ball⟩ := hlittle (δ₀ / 2) (half_pos hδ₀_pos)
  have hlim : Tendsto (fun n : ℕ ↦ C * β ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1 hβ.2).const_mul C
  obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds (half_pos hδ₀_pos))).exists
  let r₁ : ℝ := min r_h (min r_Θ (r₀ / (L_f + 2)))
  have hr₁_pos : 0 < r₁ := lt_min hr_h (lt_min hr_Θ (div_pos hr₀ (by linarith)))
  have hr₁_rh : r₁ ≤ r_h := min_le_left _ _
  have hr₁_rΘ : r₁ ≤ r_Θ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁_r₀ : r₁ ≤ r₀ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (div_le_self hr₀.le (by linarith)))
  have hr₁_Lf : (L_f + 1) * r₁ ≤ r₀ := by
    have hle : r₁ ≤ r₀ / (L_f + 2) := (min_le_right _ _).trans (min_le_right _ _)
    calc (L_f + 1) * r₁ ≤ (L_f + 1) * (r₀ / (L_f + 2)) :=
          mul_le_mul_of_nonneg_left hle (by linarith)
      _ ≤ (L_f + 2) * (r₀ / (L_f + 2)) := by
            have hnn : 0 ≤ r₀ / (L_f + 2) := (div_pos hr₀ (by linarith)).le
            gcongr; linarith
      _ = r₀ := mul_div_cancel₀ r₀ (by linarith)
  let T : ℕ → E → E := fun t x ↦ f x + h x + Θ t x
  have hh_star : h x_star = 0 := by
    have h0 := hh_ball x_star (Metric.mem_ball_self hr_h)
    simpa only [sub_self, norm_zero, mul_zero, norm_le_zero_iff] using h0
  have hΘ_star : ∀ t : ℕ, Θ t x_star = 0 := fun t ↦ by
    have h0 := hΘ t x_star (Metric.mem_ball_self hr_Θ)
    simpa only [sub_self, norm_zero, mul_zero, norm_le_zero_iff] using h0
  have hfp_T : Dynamics.IsNonautoFixedPt T x_star := fun t ↦ by
    simp [T, hatt.isFixedPt.eq, hh_star, hΘ_star t]
  let q : ℝ := max 0 (1 - (c₃ - c₄ * δ₀ * (2 * L_f + δ₀)) / c₂)
  obtain ⟨hq0, hq1⟩ := (lyapunov_q_mem_Ico hc₂ hδ₀_small : q ∈ Set.Ico (0 : ℝ) 1)
  let A : ℝ := max 1 (L_f + δ₀ / 2 + C)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA1
  have hAN_pos : 0 < A ^ N := pow_pos hA_pos N
  let δ_pre : ℝ := min r₁ (Real.sqrt (c₁ / c₂) * r₁)
  have hδ_pre_pos : 0 < δ_pre :=
    lt_min hr₁_pos (mul_pos (Real.sqrt_pos.mpr (div_pos hc₁ hc₂)) hr₁_pos)
  let δ : ℝ := δ_pre / A ^ N
  have hδ_pos : 0 < δ := div_pos hδ_pre_pos hAN_pos
  have hpre_bound : ∀ x₀, ‖x₀ - x_star‖ < δ → ∀ t ≤ N,
      Dynamics.nonautoOrbit T x₀ t ∈ Metric.ball x_star r₁ ∧
      ‖Dynamics.nonautoOrbit T x₀ t - x_star‖ ≤ A ^ t * ‖x₀ - x_star‖ := by
    intro x₀ hx₀ t ht
    induction t with
    | zero =>
      refine ⟨Metric.mem_ball.mpr (by
        rw [dist_eq_norm, Dynamics.nonautoOrbit_zero]
        have h1 : δ ≤ r₁ := (div_le_self hδ_pre_pos.le (one_le_pow₀ hA1)).trans (min_le_left _ _)
        exact lt_of_lt_of_le hx₀ h1), by simp⟩
    | succ t ih =>
      obtain ⟨ih_ball, ih_norm⟩ := ih (Nat.le_of_succ_le ht)
      have hxr₀ : Dynamics.nonautoOrbit T x₀ t ∈ Metric.ball x_star r₀ :=
        Metric.ball_subset_ball hr₁_r₀ ih_ball
      have hxrh : Dynamics.nonautoOrbit T x₀ t ∈ Metric.ball x_star r_h :=
        Metric.ball_subset_ball hr₁_rh ih_ball
      have hxrΘ : Dynamics.nonautoOrbit T x₀ t ∈ Metric.ball x_star r_Θ :=
        Metric.ball_subset_ball hr₁_rΘ ih_ball
      have hstep_norm : ‖Dynamics.nonautoOrbit T x₀ (t + 1) - x_star‖ ≤
          A * ‖Dynamics.nonautoOrbit T x₀ t - x_star‖ := by
        calc ‖Dynamics.nonautoOrbit T x₀ (t + 1) - x_star‖
            = ‖(f (Dynamics.nonautoOrbit T x₀ t) - x_star) +
                h (Dynamics.nonautoOrbit T x₀ t) + Θ t (Dynamics.nonautoOrbit T x₀ t)‖ := by
                  rw [Dynamics.nonautoOrbit_succ]; congr 1; simp only [T]; abel
          _ ≤ ‖f (Dynamics.nonautoOrbit T x₀ t) - x_star‖ +
                ‖h (Dynamics.nonautoOrbit T x₀ t)‖ +
                ‖Θ t (Dynamics.nonautoOrbit T x₀ t)‖ :=
                  (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ L_f * ‖Dynamics.nonautoOrbit T x₀ t - x_star‖ +
                (δ₀ / 2) * ‖Dynamics.nonautoOrbit T x₀ t - x_star‖ +
                C * β ^ t * ‖Dynamics.nonautoOrbit T x₀ t - x_star‖ :=
                  add_le_add (add_le_add (hf_lip _ hxr₀) (hh_ball _ hxrh)) (hΘ t _ hxrΘ)
          _ ≤ (L_f + δ₀ / 2 + C) * ‖Dynamics.nonautoOrbit T x₀ t - x_star‖ := by
                have hC_le : C * β ^ t ≤ C :=
                  mul_le_of_le_one_right hC (pow_le_one₀ hβ.1 hβ.2.le)
                nlinarith [norm_nonneg (Dynamics.nonautoOrbit T x₀ t - x_star)]
          _ ≤ A * ‖Dynamics.nonautoOrbit T x₀ t - x_star‖ :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      have hAt_norm : ‖Dynamics.nonautoOrbit T x₀ (t + 1) - x_star‖ ≤
          A ^ (t + 1) * ‖x₀ - x_star‖ := by
        rw [pow_succ']
        exact hstep_norm.trans ((mul_le_mul_of_nonneg_left ih_norm hA_pos.le).trans_eq
          (mul_assoc _ _ _).symm)
      refine ⟨Metric.mem_ball.mpr (by
        rw [dist_eq_norm]
        calc ‖Dynamics.nonautoOrbit T x₀ (t + 1) - x_star‖
            ≤ A ^ (t + 1) * ‖x₀ - x_star‖ := hAt_norm
          _ ≤ A ^ N * ‖x₀ - x_star‖ :=
                mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 ht) (norm_nonneg _)
          _ < A ^ N * (δ_pre / A ^ N) := mul_lt_mul_of_pos_left hx₀ hAN_pos
          _ = δ_pre := mul_div_cancel₀ _ hAN_pos.ne'
          _ ≤ r₁ := min_le_left _ _), hAt_norm⟩
  have htail_bound : ∀ x₀, ‖x₀ - x_star‖ < δ → ∀ m : ℕ,
      Dynamics.nonautoOrbit T x₀ (N + m) ∈ Metric.ball x_star r₁ ∧
      V (Dynamics.nonautoOrbit T x₀ (N + m)) ≤ q ^ m * V (Dynamics.nonautoOrbit T x₀ N) := by
    intro x₀ hx₀ m
    obtain ⟨hxN_r₁, hxN_norm⟩ := hpre_bound x₀ hx₀ N le_rfl
    have hxN_r₀ : Dynamics.nonautoOrbit T x₀ N ∈ Metric.ball x_star r₀ :=
      Metric.ball_subset_ball hr₁_r₀ hxN_r₁
    have hxN_lt_pre : ‖Dynamics.nonautoOrbit T x₀ N - x_star‖ < Real.sqrt (c₁ / c₂) * r₁ := by
      calc ‖Dynamics.nonautoOrbit T x₀ N - x_star‖ ≤ A ^ N * ‖x₀ - x_star‖ := hxN_norm
        _ < A ^ N * (δ_pre / A ^ N) := mul_lt_mul_of_pos_left hx₀ hAN_pos
        _ = δ_pre := mul_div_cancel₀ _ hAN_pos.ne'
        _ ≤ Real.sqrt (c₁ / c₂) * r₁ := min_le_right _ _
    have hVN_nn : 0 ≤ V (Dynamics.nonautoOrbit T x₀ N) :=
      le_trans (mul_nonneg hc₁.le (sq_nonneg _)) (hV _ hxN_r₀ _ hxN_r₀).1
    induction m with
    | zero => exact ⟨hxN_r₁, by simp⟩
    | succ m ih =>
      rcases ih with ⟨ih_r₁, ih_V⟩
      let y := Dynamics.nonautoOrbit T x₀ (N + m)
      let g_m : E → E := fun z ↦ h z + Θ (N + m) z
      have hy_r₀ : y ∈ Metric.ball x_star r₀ := Metric.ball_subset_ball hr₁_r₀ ih_r₁
      have hfx_norm := hf_lip y hy_r₀
      have hg_norm : ‖g_m y‖ ≤ δ₀ * ‖y - x_star‖ := by
        have hCβ : C * β ^ (N + m) ≤ δ₀ / 2 :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hβ.1 hβ.2.le
            (Nat.le_add_right N m)) hC).trans hN.le
        calc ‖h y + Θ (N + m) y‖ ≤ ‖h y‖ + ‖Θ (N + m) y‖ := norm_add_le _ _
          _ ≤ (δ₀ / 2) * ‖y - x_star‖ + C * β ^ (N + m) * ‖y - x_star‖ :=
                add_le_add (hh_ball y (Metric.ball_subset_ball hr₁_rh ih_r₁))
                  (hΘ (N + m) y (Metric.ball_subset_ball hr₁_rΘ ih_r₁))
          _ ≤ (δ₀ / 2) * ‖y - x_star‖ + (δ₀ / 2) * ‖y - x_star‖ := by gcongr
          _ = δ₀ * ‖y - x_star‖ := by ring
      obtain ⟨hfx_r₀, hFx_r₀⟩ :=
        ball_step_of_linear_bounds hLf0 hδ₀_le1 hr₁_Lf ih_r₁ hfx_norm hg_norm
      have hnext_V : V (f y + g_m y) ≤ q * V y :=
        lyapunov_perturbed_step_on hc₁ hc₂ hc₄ hδ₀_pos.le hδ₀_small hV
          hy_r₀ hfx_r₀ hFx_r₀ hfx_norm hg_norm
      have hnext_eq : Dynamics.nonautoOrbit T x₀ (N + (m + 1)) = f y + g_m y := by
        rw [← Nat.add_assoc, Dynamics.nonautoOrbit_succ]; simp only [T, y, g_m]; abel
      have hF_r₀ : Dynamics.nonautoOrbit T x₀ (N + (m + 1)) ∈ Metric.ball x_star r₀ :=
        hnext_eq ▸ hFx_r₀
      have hV_step : V (Dynamics.nonautoOrbit T x₀ (N + (m + 1))) ≤
          q ^ (m + 1) * V (Dynamics.nonautoOrbit T x₀ N) := by
        rw [hnext_eq, pow_succ', mul_assoc]
        exact hnext_V.trans (mul_le_mul_of_nonneg_left ih_V hq0)
      have hnext_r₁ : Dynamics.nonautoOrbit T x₀ (N + (m + 1)) ∈ Metric.ball x_star r₁ :=
        lyapunov_ball_step_of_lt hc₁ hc₂ (pow_lt_one₀ hq0 hq1 (Nat.succ_ne_zero m))
          hxN_lt_pre hVN_nn (hV _ hxN_r₀ _ hxN_r₀).2.1 (hV _ hF_r₀ _ hF_r₀).1 hV_step
      exact ⟨hnext_r₁, hV_step⟩
  let c : ℝ := max (1 / 2 : ℝ) (Real.sqrt q)
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc0 : 0 ≤ c := hc_pos.le
  have hc1 : c < 1 := max_lt (by norm_num) (by simpa using Real.sqrt_lt_sqrt hq0 hq1)
  let K : ℝ := max 1 (Real.sqrt (c₂ / c₁)) * (A / c) ^ N
  have hK_pos : 0 < K := by positivity
  refine ⟨hfp_T, δ, hδ_pos, K, hK_pos, c, ⟨hc0, hc1⟩, fun x₀ hx₀ t ↦ ?_⟩
  by_cases ht : t ≤ N
  · have hK_ge : A ^ N ≤ K * c ^ t := by
      calc A ^ N = 1 * (A / c) ^ N * c ^ N := by
            rw [one_mul, div_pow, div_mul_cancel₀ _ (pow_pos hc_pos N).ne']
        _ ≤ max 1 (Real.sqrt (c₂ / c₁)) * (A / c) ^ N * c ^ N := by gcongr; exact le_max_left _ _
        _ ≤ K * c ^ t := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc0 hc1.le ht) hK_pos.le
    calc ‖Dynamics.nonautoOrbit T x₀ t - x_star‖
        ≤ A ^ t * ‖x₀ - x_star‖ := (hpre_bound x₀ hx₀ t ht).2
      _ ≤ A ^ N * ‖x₀ - x_star‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 ht) (norm_nonneg _)
      _ ≤ K * c ^ t * ‖x₀ - x_star‖ := mul_le_mul_of_nonneg_right hK_ge (norm_nonneg _)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_le.mp ht).le
    obtain ⟨hm_r₁, hm_V⟩ := htail_bound x₀ hx₀ m
    obtain ⟨hxN_r₁, hxN_norm⟩ := hpre_bound x₀ hx₀ N le_rfl
    have hm_bound := lyapunov_sq_to_norm_bound hc₁ hc₂ hq0 (c := c) (le_max_right _ _)
      (hV _ (Metric.ball_subset_ball hr₁_r₀ hm_r₁) _ (Metric.ball_subset_ball hr₁_r₀ hm_r₁)).1
      (hV _ (Metric.ball_subset_ball hr₁_r₀ hxN_r₁) _ (Metric.ball_subset_ball hr₁_r₀ hxN_r₁)).2.1
      hm_V
    calc ‖Dynamics.nonautoOrbit T x₀ (N + m) - x_star‖
        ≤ Real.sqrt (c₂ / c₁) * c ^ m * ‖Dynamics.nonautoOrbit T x₀ N - x_star‖ := hm_bound
      _ ≤ Real.sqrt (c₂ / c₁) * c ^ m * (A ^ N * ‖x₀ - x_star‖) :=
            mul_le_mul_of_nonneg_left hxN_norm (by positivity)
      _ ≤ max 1 (Real.sqrt (c₂ / c₁)) * c ^ m * (A ^ N * ‖x₀ - x_star‖) := by
            have : Real.sqrt (c₂ / c₁) ≤ max 1 (Real.sqrt (c₂ / c₁)) := le_max_right _ _
            gcongr
      _ = K * c ^ (N + m) * ‖x₀ - x_star‖ := by
            dsimp [K]; rw [div_pow, pow_add]; field_simp [(pow_pos hc_pos N).ne']

end Papers.arxiv_2102_09804

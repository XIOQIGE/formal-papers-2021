module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amir Shakouri and Nima Assadian, "A Framework for Prescribed-Time Control Design via Time-Scale
Transformation", arXiv:2112.08496 (v1), https://arxiv.org/abs/2112.08496, published in IEEE
Control Systems Letters (2021), https://doi.org/10.1109/LCSYS.2021.3136757. Original paper
copyright (c) 2021 IEEE / Amir Shakouri and Nima Assadian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_08496.Examples

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Scalar Barrier Example (`Example 3`, Figure 1) and Second-Order Witness

This module formalizes Example 3 (`\label{ex:4}`, Figure 1) of Section III of Shakouri and
Assadian (`arXiv:2112.08496v1`), together with the joint second-order ($n = 2$) non-vacuity
witness across the main equivalence and stability theorems:

- `Papers.arxiv_2112_08496.example4System`: the scalar first-order uncertain normal-form plant
  $\dot{x} = a(x, u, t) + b u + g u$ with $|b| < |g|$ and bounded disturbance $|a(x, u, t)| \le M$.
- `Papers.arxiv_2112_08496.example4_controller_eq`: algebraic reduction of `\eqref{eq:th:1-1}`
  under $\kappa(t) = -\ln(1 - t / \tau)$ to the closed-form barrier prescribed-time controller
  $\pi(x, t) = -\frac{\psi x_1}{g(\tau - t)(|x_1| - \phi |x_1(0)|)^2}$.
- `Papers.arxiv_2112_08496.example4_reduced_transformed_ode`: derivation of the transformed
  infinite-time dynamics $\dot{\xi} = \tau e^{-t} a + (b / g + 1) \pi_0(\xi, t)$ with strictly
  positive effective gain $b / g + 1 > 0$.
- `Papers.arxiv_2112_08496.example4_barrier_stability`: strict forward invariance of the
  overshoot barrier $|x(t)| < \phi |x(0)|$ and prescribed-time convergence
  $\lim_{t \to \tau^-} \|x(t)\| = 0$ for every closed-loop solution under the nonlinear barrier
  controller $\pi_0(\xi, t) = -\frac{\psi \xi_1}{(|\xi_1| - \phi |x_1(0)|)^2}$ and any bounded
  disturbance $a$.
- `Papers.arxiv_2112_08496.example4_barrier_trajectory_witness`: explicit closed-loop witness with
  a non-vanishing bounded disturbance $a(x, u, t) \ne 0$ and the nonlinear barrier controller.
- `Papers.arxiv_2112_08496.joint_nonvacuity_secondOrder_witness`: explicit second-order ($n = 2$)
  joint non-vacuity witness across `Theorem 1`, `Corollary 1`, `Corollary 2`, and `Corollary 3`.

## Source correspondence

Formalizes Section III Example 3 (`\label{ex:4}`, Figure 1) of
`root.tex` (`arXiv:2112.08496v1`).

## Formalization Notes

None in these items (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2112_08496

open Filter Finset Matrix Set
open scoped ContDiff Topology

section Example4BarrierAndWitnesses

/-- Scalar first-order uncertain normal-form system from Example 3:
$$\dot{x} = a(x, u, t) + b u + g u,$$
where $g \ne 0$ is the known nonzero control input gain, $b \in \mathbb{R}$ is an unknown constant
gain perturbation with $|b| < |g|$, and $a(x, u, t)$ is an unknown disturbance bounded in
magnitude by $M \ge 0$. -/
def example4System (a : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ)
    (M : ℝ) (ha : ∀ x u t, |a x u t| ≤ M) (b g : ℝ) (hbg : |b| < |g|) :
    NormalFormSystem 1 where
  f := fun x u t ↦ a x u t + b * u
  g := fun _ _ ↦ g
  F := fun _ u _ ↦ {y : ℝ | ∃ a' b' : ℝ, |a'| ≤ M ∧ |b'| < |g| ∧ y = a' + b' * u}
  gain_ne_zero := fun _ _ _ ↦ by
    intro hg0
    rw [hg0, abs_zero] at hbg
    linarith [abs_nonneg b]
  f_mem_F := fun x u t _ ↦ ⟨a x u t, b, ha x u t, hbg, rfl⟩

@[simp]
theorem example4System_f (a : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ)
    (M : ℝ) (ha : ∀ x u t, |a x u t| ≤ M) (b g : ℝ) (hbg : |b| < |g|)
    (x : EuclideanSpace ℝ (Fin 1)) (u t : ℝ) :
    (example4System a M ha b g hbg).f x u t = a x u t + b * u :=
  rfl

@[simp]
theorem example4System_g (a : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ)
    (M : ℝ) (ha : ∀ x u t, |a x u t| ≤ M) (b g : ℝ) (hbg : |b| < |g|)
    (x : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    (example4System a M ha b g hbg).g x t = g :=
  rfl

@[simp]
theorem example4System_F (a : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ)
    (M : ℝ) (ha : ∀ x u t, |a x u t| ≤ M) (b g : ℝ) (hbg : |b| < |g|)
    (x : EuclideanSpace ℝ (Fin 1)) (u t : ℝ) :
    (example4System a M ha b g hbg).F x u t =
      {y : ℝ | ∃ a' b' : ℝ, |a'| ≤ M ∧ |b'| < |g| ∧ y = a' + b' * u} :=
  rfl

private lemma hasDerivAt_expTimeScalePair_κ (n : ℕ) (τ α : ℝ) (hτ : 0 < τ) (hα : 0 < α)
    {t : ℝ} (ht : t ∈ Set.Ico 0 τ) :
    HasDerivAt (expTimeScalePair n τ α hτ hα).κ (1 / (α * (τ - t))) t := by
  have hsub_pos : 0 < 1 - t / τ := sub_pos.mpr ((div_lt_one hτ).mpr ht.2)
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / τ) (-1 / τ) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const τ) using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s / τ)) ((1 - t / τ)⁻¹ * (-1 / τ)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log hsub_pos.ne').comp t h1
  rw [show (expTimeScalePair n τ α hτ hα).κ = fun s ↦ -(1 / α) * Real.log (1 - s / τ) from
    funext (expTimeScalePair_κ n τ α hτ hα)]
  convert h2.const_mul (-(1 / α)) using 1
  field_simp

private lemma hasDerivAt_expTimeScalePair_μ (n : ℕ) (τ α : ℝ) (hτ : 0 < τ) (hα : 0 < α) (t : ℝ) :
    HasDerivAt (expTimeScalePair n τ α hτ hα).μ (α * τ * Real.exp (-α * t)) t := by
  rw [show (expTimeScalePair n τ α hτ hα).μ = fun s ↦ τ * (1 - Real.exp (-α * s)) from
    funext (expTimeScalePair_μ n τ α hτ hα)]
  convert (((hasDerivAt_id' t).const_mul (-α)).exp.const_sub 1).const_mul τ using 1
  ring

private lemma scalar_timeScaleController_eq (g : ℝ) (τ : ℝ) (hτ : 0 < τ)
    (π₀ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1))
    {s : ℝ} (hs : s ∈ Set.Ico 0 τ) :
    let pair := expTimeScalePair 1 τ 1 hτ one_pos
    timeScaleController (fun _ _ ↦ g) (fun _ ↦ pair.κ) π₀ 0 x s τ =
      π₀ x (pair.κ s) / (g * (τ - s)) := by
  intro pair
  rw [timeScaleController_def]
  simp only [sub_zero, pow_one, add_zero]
  have hxκ : transformedState 1 pair.κ 0 τ x s = x := by
    ext i
    fin_cases i
    rw [transformedState_def]
    simp [Matrix.mulVec, dotProduct, bellTransformMatrix_apply]
  have hb0 : @inner ℝ _ _
      (bellTransformVec 1 (derivWithinSeq pair.κ (Set.Ico 0 τ) s)) x = 0 := by
    rw [PiLp.inner_apply, Finset.univ_unique]
    simp [bellTransformVec_apply]
  have hseq1 : derivWithinSeq pair.κ (Set.Ico 0 τ) s 1 = 1 / (τ - s) := by
    rw [derivWithinSeq_def, iteratedDerivWithin_one]
    have hd := hasDerivAt_expTimeScalePair_κ 1 τ 1 hτ one_pos hs
    simpa [one_mul] using hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Ico 0 τ) s hs)
  rw [hxκ, hb0, hseq1, sub_zero]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

/-- **Example 3 (`\label{ex:4}`, closed-form prescribed-time controller formula)**:
for $n = 1$, $t_0 = 0$, $\kappa(t) = -\ln(1 - t / \tau)$, constant gain $g \ne 0$, and the
infinite-time barrier feedback
$$\pi_0(\xi, t) = -\frac{\psi \xi_1}{(|\xi_1| - \phi |x_1(0)|)^2},$$
the general controller formula `\eqref{eq:th:1-1}` reduces for all $t \in [0, \tau)$ to
$$\pi(x, t) = -\frac{\psi x_1}{g (\tau - t) (|x_1| - \phi |x_1(0)|)^2}.$$ -/
theorem example4_controller_eq (g : ℝ) (τ : ℝ) (hτ : 0 < τ) (ϕ ψ : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin 1)) {t : ℝ} (ht : t ∈ Set.Ico 0 τ) :
    let pair := expTimeScalePair 1 τ 1 hτ one_pos
    let π₀ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun ξ _ ↦
      -(ψ * ξ 0) / (|ξ 0| - ϕ * |x₀ 0|) ^ 2
    timeScaleController (fun _ _ ↦ g) (fun _ ↦ pair.κ) π₀ 0 x t τ =
      -(ψ * x 0) / (g * (τ - t) * (|x 0| - ϕ * |x₀ 0|) ^ 2) := by
  intro pair π₀
  rw [scalar_timeScaleController_eq g τ hτ π₀ x ht]
  dsimp only [π₀]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  ring

private lemma effective_gain_pos {b g : ℝ} (hbg : |b| < |g|) : 0 < b / g + 1 := by
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, abs_zero] at hbg
    linarith [abs_nonneg b]
  have habs : |b / g| < 1 := by
    rw [abs_div]
    exact (div_lt_one (abs_pos.mpr hg_ne)).mpr hbg
  rw [abs_lt] at habs
  linarith

/-- **Example 3 (`\label{ex:4}`, reduced transformed infinite-time dynamics)**:
under $\mu(t) = \tau (1 - e^{-t})$ and $\kappa(s) = -\ln(1 - s / \tau)$, any closed-loop
trajectory $x$ of `example4System` on $[0, \tau)$ induces $\xi(t) = x(\mu(t))$ on $[0, \infty)$
satisfying the vanishing-disturbance positive-gain ODE
$$\dot{\xi}(t) = \tau e^{-t} a(x(\mu(t)), u(\mu(t)), \mu(t)) + \left(\frac{b}{g} + 1\right)
  \pi_0(\xi(t), t), \qquad \frac{b}{g} + 1 > 0.$$ -/
theorem example4_reduced_transformed_ode
    (a : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ)
    (M : ℝ) (ha : ∀ x u t, |a x u t| ≤ M) (b g : ℝ) (hbg : |b| < |g|)
    (τ : ℝ) (hτ : 0 < τ) (π₀ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 1))
    (hx : IsNormalFormSolution Nat.one_pos (example4System a M ha b g hbg)
      (fun s ↦ timeScaleController (example4System a M ha b g hbg).g
        (fun _ ↦ (expTimeScalePair 1 τ 1 hτ one_pos).κ) π₀ 0 (x s) s τ)
      x (Set.Ico 0 τ)) :
    let pair := expTimeScalePair 1 τ 1 hτ one_pos
    let u : ℝ → ℝ := fun s ↦ timeScaleController (fun _ _ ↦ g) (fun _ ↦ pair.κ) π₀ 0 (x s) s τ
    let ξ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ x (pair.μ t)
    0 < b / g + 1 ∧
    ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ ξ r 0)
        (τ * Real.exp (-t) * a (x (pair.μ t)) (u (pair.μ t)) (pair.μ t) +
          (b / g + 1) * π₀ (ξ t) t) (Set.Ici 0) t := by
  intro pair u ξ
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, abs_zero] at hbg
    linarith [abs_nonneg b]
  refine ⟨effective_gain_pos hbg, fun t ht ↦ ?_⟩
  have hμ_mem : pair.μ t ∈ Set.Ico 0 τ :=
    pair.isClassM_μ.2.2.2.2.1 t ht
  have hx_deriv := hx.2 (pair.μ t) hμ_mem
  have hμ_deriv : HasDerivWithinAt pair.μ (τ * Real.exp (-t)) (Set.Ici 0) t := by
    simpa [one_mul, neg_one_mul] using
      (hasDerivAt_expTimeScalePair_μ 1 τ 1 hτ one_pos t).hasDerivWithinAt
  have hcomp :
      HasDerivWithinAt (fun r ↦ x (pair.μ r) 0)
        (((example4System a M ha b g hbg).f (x (pair.μ t)) (u (pair.μ t)) (pair.μ t) +
            (example4System a M ha b g hbg).g (x (pair.μ t)) (pair.μ t) * u (pair.μ t)) *
          (τ * Real.exp (-t))) (Set.Ici 0) t :=
    hx_deriv.comp t hμ_deriv pair.isClassM_μ.2.2.2.2.1
  have hu_eq : u (pair.μ t) = π₀ (ξ t) t / (g * (τ * Real.exp (-t))) := by
    dsimp only [u, ξ]
    rw [scalar_timeScaleController_eq g τ hτ π₀ (x (pair.μ t)) hμ_mem,
      pair.κ_comp_μ t ht]
    have hsub : τ - pair.μ t = τ * Real.exp (-t) := by
      simp only [pair, expTimeScalePair_μ, neg_one_mul]
      ring
    rw [hsub]
  have h_exp_ne : τ * Real.exp (-t) ≠ 0 := mul_ne_zero hτ.ne' (Real.exp_ne_zero _)
  convert hcomp using 1
  dsimp only [example4System]
  rw [hu_eq]
  field_simp
  ring

private lemma scalar_barrier_ode_invariant_and_decay
    {M k τ R ψ : ℝ} (hM : 0 ≤ M) (hk : 0 < k) (hτ : 0 < τ) (hR : 0 < R) (hψ : 0 < ψ)
    {y dy : ℝ → ℝ} (hy0 : |y 0| < R)
    (hy_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (dy t) (Set.Ici 0) t)
    (hdy_bound : ∀ t ∈ Set.Ici (0 : ℝ), |y t| < R →
      |dy t - (-k * ψ * y t / (|y t| - R) ^ 2)| ≤ τ * M * Real.exp (-t)) :
    (∀ t ∈ Set.Ici (0 : ℝ), |y t| < R) ∧
    Tendsto y atTop (nhds 0) := by
  have hy_cont : ContinuousOn y (Set.Ici (0 : ℝ)) :=
    fun t ht ↦ (hy_deriv t ht).continuousWithinAt
  have hinv : ∀ t ∈ Set.Ici (0 : ℝ), |y t| < R := by
    intro t ht
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {s ∈ Set.Icc 0 t | R ≤ |y s|}
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hnot⟩
    have hS_closed : IsClosed S := by
      have hcont_cc : ContinuousOn (fun s ↦ |y s|) (Set.Icc 0 t) :=
        (hy_cont.mono Icc_subset_Ici_self).abs
      exact hcont_cc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_comp : IsCompact S :=
      isCompact_Icc.of_isClosed_subset hS_closed (fun _ hs ↦ hs.1)
    obtain ⟨tStar, htStar_mem, htStar_least⟩ := hS_comp.exists_isLeast hS_ne
    have htStar_nn : 0 ≤ tStar := htStar_mem.1.1
    have htStar_ge : R ≤ |y tStar| := htStar_mem.2
    have htStar_pos : 0 < tStar := by
      rcases eq_or_lt_of_le htStar_nn with h0 | hpos
      · rw [← h0] at htStar_ge
        linarith
      · exact hpos
    have hlt_before : ∀ s ∈ Set.Ico 0 tStar, |y s| < R := by
      intro s hs
      have hs_lt : s < tStar := hs.2
      by_contra hge
      push Not at hge
      have hs_S : s ∈ S := ⟨⟨hs.1, hs.2.le.trans htStar_mem.1.2⟩, hge⟩
      have hle : tStar ≤ s := htStar_least hs_S
      linarith
    have htStar_le : |y tStar| ≤ R := by
      have hy_at : ContinuousAt (fun s ↦ |y s|) tStar :=
        ((hy_cont tStar htStar_nn).continuousAt (Ici_mem_nhds htStar_pos)).abs
      refine le_of_tendsto (f := fun s ↦ |y s|)
        (hy_at.continuousWithinAt (s := Set.Iio tStar)) ?_
      filter_upwards [Ioo_mem_nhdsLT htStar_pos] with s hs
      exact (hlt_before s ⟨hs.1.le, hs.2⟩).le
    have hy_tStar_eq : |y tStar| = R := le_antisymm htStar_le htStar_ge
    let ε : ℝ := min (R / 2) ((k * ψ) / (4 * (τ * M + 1)))
    have hε_pos : 0 < ε := by
      refine lt_min (by linarith) ?_
      have hden : 0 < 4 * (τ * M + 1) := by positivity
      exact div_pos (by positivity) hden
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.continuousWithinAt_iff.mp (hy_cont tStar htStar_nn) ε hε_pos
    let t₁ : ℝ := max (tStar / 2) (tStar - δ / 2)
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht₁_lt : t₁ < tStar := max_lt (by linarith) (by linarith)
    have hy_near : ∀ s ∈ Set.Icc t₁ tStar, R - ε < |y s| := by
      intro s hs
      have hs_nn : s ∈ Set.Ici (0 : ℝ) := ht₁_pos.le.trans hs.1
      have hdist : dist s tStar < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        have ht₁_ge : tStar - δ / 2 ≤ t₁ := le_max_right _ _
        linarith [hs.1]
      have hyd : dist (y s) (y tStar) < ε := hδ_ball hs_nn hdist
      rw [Real.dist_eq] at hyd
      have htri : |y tStar| - |y s| ≤ |y s - y tStar| := by
        rw [abs_sub_comm]
        exact abs_sub_abs_le_abs_sub _ _
      linarith [hy_tStar_eq]
    let V : ℝ → ℝ := fun s ↦ y s ^ 2 / 2
    have hV_deriv : ∀ s ∈ Set.Ioo t₁ tStar,
        HasDerivWithinAt V (y s * dy s) (Set.Ioo t₁ tStar) s := by
      intro s hs
      have hs_nn : s ∈ Set.Ici (0 : ℝ) := ht₁_pos.le.trans hs.1.le
      have hy_at : HasDerivAt y (dy s) s :=
        (hy_deriv s hs_nn).hasDerivAt (Ici_mem_nhds (ht₁_pos.trans hs.1))
      have hsq : HasDerivAt V (y s * dy s) s := by
        convert (hy_at.pow 2).div_const 2 using 1
        ring
      exact hsq.hasDerivWithinAt
    have hV_anti : AntitoneOn V (Set.Icc t₁ tStar) := by
      have hV_cont : ContinuousOn V (Set.Icc t₁ tStar) :=
        ((hy_cont.mono (fun s (hs : s ∈ Set.Icc t₁ tStar) ↦
          ht₁_pos.le.trans hs.1)).pow 2).div_const 2
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ tStar) hV_cont
        (by simpa [interior_Icc] using hV_deriv) ?_
      rw [interior_Icc]
      intro s hs
      have hs_cc : s ∈ Set.Icc t₁ tStar := ⟨hs.1.le, hs.2.le⟩
      have hs_nn : s ∈ Set.Ici (0 : ℝ) := ht₁_pos.le.trans hs.1.le
      have hs0 : 0 ≤ s := hs_nn
      have hy_lt_R : |y s| < R := hlt_before s ⟨hs_nn, hs.2⟩
      have hy_gt_lo : R - ε < |y s| := hy_near s hs_cc
      have hε_le_half : ε ≤ R / 2 := min_le_left _ _
      have hε_le_rhs : ε ≤ (k * ψ) / (4 * (τ * M + 1)) := min_le_right _ _
      have hgap_pos : 0 < R - |y s| := sub_pos.mpr hy_lt_R
      have hgap_lt : R - |y s| < ε := by linarith
      have hgap_sq : (|y s| - R) ^ 2 ≤ ε ^ 2 := by
        have heq : (|y s| - R) ^ 2 = (R - |y s|) ^ 2 := by ring
        rw [heq]
        exact pow_le_pow_left₀ hgap_pos.le hgap_lt.le 2
      have hys_ge_half : R / 2 ≤ |y s| := by linarith
      have hys_sq : (R / 2) ^ 2 ≤ y s ^ 2 := by
        rw [← sq_abs (y s)]
        exact pow_le_pow_left₀ (by linarith) hys_ge_half 2
      have hb := hdy_bound s hs_nn hy_lt_R
      rw [abs_le] at hb
      have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hys_dy_le :
          y s * dy s ≤ τ * M * R - k * ψ * y s ^ 2 / (|y s| - R) ^ 2 := by
        have h1 : y s * dy s ≤
            y s * (-k * ψ * y s / (|y s| - R) ^ 2) + |y s| * (τ * M * Real.exp (-s)) := by
          rcases le_or_gt 0 (y s) with hy_nonneg | hy_neg
          · rw [abs_of_nonneg hy_nonneg] at hb ⊢
            have hmul := mul_le_mul_of_nonneg_left hb.2 hy_nonneg
            linarith
          · rw [abs_of_neg hy_neg] at hb ⊢
            have hmul := mul_le_mul_of_nonpos_left hb.1 hy_neg.le
            linarith
        have h2 : |y s| * (τ * M * Real.exp (-s)) ≤ τ * M * R := by
          calc
            |y s| * (τ * M * Real.exp (-s))
              ≤ R * (τ * M * 1) :=
                  mul_le_mul hy_lt_R.le (mul_le_mul_of_nonneg_left hexp_le (by positivity))
                    (by positivity) hR.le
            _ = τ * M * R := by ring
        have h3 : y s * (-k * ψ * y s / (|y s| - R) ^ 2) = -k * ψ * y s ^ 2 / (|y s| - R) ^ 2 := by
          ring
        have h4 :
            -k * ψ * y s ^ 2 / (|y s| - R) ^ 2 = -(k * ψ * y s ^ 2 / (|y s| - R) ^ 2) := by
          ring
        linarith
      have hgap_sq_pos : 0 < (|y s| - R) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy_lt_R.ne)
      have hbar_ge : (τ * M + 1) * R ≤ k * ψ * y s ^ 2 / (|y s| - R) ^ 2 := by
        rw [le_div_iff₀ hgap_sq_pos]
        have h1 : (τ * M + 1) * R * (|y s| - R) ^ 2 ≤ (τ * M + 1) * R * ε ^ 2 :=
          mul_le_mul_of_nonneg_left hgap_sq (by positivity)
        have h2 : (τ * M + 1) * R * ε ^ 2 ≤ k * ψ * (R / 2) ^ 2 := by
          have hε2 : ε ^ 2 ≤ ((k * ψ) / (4 * (τ * M + 1))) * (R / 2) := by
            rw [sq]
            exact mul_le_mul hε_le_rhs hε_le_half hε_pos.le (by positivity)
          have hne : τ * M + 1 ≠ 0 := by positivity
          calc
            (τ * M + 1) * R * ε ^ 2
              ≤ (τ * M + 1) * R * (((k * ψ) / (4 * (τ * M + 1))) * (R / 2)) :=
                  mul_le_mul_of_nonneg_left hε2 (by positivity)
            _ = k * ψ * R ^ 2 / 8 := by field_simp; ring
            _ ≤ k * ψ * (R / 2) ^ 2 := by
                  have hnonneg : 0 ≤ k * ψ * R ^ 2 := by positivity
                  have heq4 : k * ψ * (R / 2) ^ 2 = k * ψ * R ^ 2 / 4 := by ring
                  rw [heq4]
                  linarith
        have h3 : k * ψ * (R / 2) ^ 2 ≤ k * ψ * y s ^ 2 :=
          mul_le_mul_of_nonneg_left hys_sq (by positivity)
        linarith
      linarith
    have hV_le := hV_anti ⟨le_rfl, ht₁_lt.le⟩ ⟨ht₁_lt.le, le_rfl⟩ ht₁_lt.le
    have hy_t₁_lt : |y t₁| < R := hlt_before t₁ ⟨ht₁_pos.le, ht₁_lt⟩
    have hsq_lt : y t₁ ^ 2 < y tStar ^ 2 := by
      rw [← sq_abs (y t₁), ← sq_abs (y tStar), hy_tStar_eq]
      exact pow_lt_pow_left₀ hy_t₁_lt (abs_nonneg _) (by decide)
    dsimp only [V] at hV_le
    linarith
  refine ⟨hinv, ?_⟩
  let c : ℝ := k * ψ / R ^ 2
  have hc_pos : 0 < c := by positivity
  let lam : ℝ := min (2 * c) (1 / 2)
  have hlam_pos : 0 < lam := lt_min (by linarith) (by norm_num)
  have hlam_le_half : lam ≤ 1 / 2 := min_le_right _ _
  have hlam_le_2c : lam ≤ 2 * c := min_le_left _ _
  have h1_sub_pos : 0 < 1 - lam := by linarith
  let A : ℝ := 2 * τ * M * R / (1 - lam)
  have hA_nonneg : 0 ≤ A := by positivity
  let W : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * (y t ^ 2 / 2) + A * Real.exp (-(1 - lam) * t)
  have hW_anti : AntitoneOn W (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (f' := fun t ↦ Real.exp (lam * t) * (lam * (y t ^ 2 / 2) + y t * dy t) +
        -(2 * τ * M * R) * Real.exp (-(1 - lam) * t))
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        ((hy_cont.pow 2).div_const 2)).add
        (continuousOn_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn))
      ?_ ?_
    · rw [interior_Ici]
      intro t ht
      have hy_at : HasDerivAt y (dy t) t :=
        (hy_deriv t ht.out.le).hasDerivAt (Ici_mem_nhds ht)
      have hd1 : HasDerivAt (fun s ↦ Real.exp (lam * s) * (y s ^ 2 / 2))
          (Real.exp (lam * t) * (lam * (y t ^ 2 / 2) + y t * dy t)) t := by
        have he : HasDerivAt (fun s ↦ Real.exp (lam * s)) (lam * Real.exp (lam * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id' t).const_mul lam).exp
        have hv : HasDerivAt (fun s ↦ y s ^ 2 / 2) (y t * dy t) t := by
          convert (hy_at.pow 2).div_const 2 using 1
          ring
        convert he.mul hv using 1
        ring
      have hd2 : HasDerivAt (fun s ↦ A * Real.exp (-(1 - lam) * s))
          (-(2 * τ * M * R) * Real.exp (-(1 - lam) * t)) t := by
        have he : HasDerivAt (fun s ↦ Real.exp (-(1 - lam) * s))
            (-(1 - lam) * Real.exp (-(1 - lam) * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-(1 - lam))).exp
        convert he.const_mul A using 1
        dsimp only [A]
        have hne : 1 - lam ≠ 0 := h1_sub_pos.ne'
        field_simp
      exact (hd1.add hd2).hasDerivWithinAt
    · rw [interior_Ici]
      intro t ht
      have ht_nn : t ∈ Set.Ici (0 : ℝ) := ht.out.le
      have hy_lt : |y t| < R := hinv t ht_nn
      have hb := hdy_bound t ht_nn hy_lt
      rw [abs_le] at hb
      have hgap_pos : 0 < R - |y t| := sub_pos.mpr hy_lt
      have hgap_le : R - |y t| ≤ R := by linarith [abs_nonneg (y t)]
      have hgap_sq_le : (|y t| - R) ^ 2 ≤ R ^ 2 := by
        have heq : (|y t| - R) ^ 2 = (R - |y t|) ^ 2 := by ring
        rw [heq]
        exact pow_le_pow_left₀ hgap_pos.le hgap_le 2
      have hgap_sq_pos : 0 < (|y t| - R) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy_lt.ne)
      have hc_le : c * y t ^ 2 ≤ k * ψ * y t ^ 2 / (|y t| - R) ^ 2 := by
        rw [le_div_iff₀ hgap_sq_pos]
        calc
          c * y t ^ 2 * (|y t| - R) ^ 2 ≤ c * y t ^ 2 * R ^ 2 :=
            mul_le_mul_of_nonneg_left hgap_sq_le (by positivity)
          _ = k * ψ * y t ^ 2 := by
            dsimp only [c]
            have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
            field_simp
      have hys_dy : y t * dy t ≤ τ * M * R * Real.exp (-t) - c * y t ^ 2 := by
        have h1 : y t * dy t ≤
            y t * (-k * ψ * y t / (|y t| - R) ^ 2) + |y t| * (τ * M * Real.exp (-t)) := by
          rcases le_or_gt 0 (y t) with hy_nonneg | hy_neg
          · rw [abs_of_nonneg hy_nonneg] at hb ⊢
            have hmul := mul_le_mul_of_nonneg_left hb.2 hy_nonneg
            linarith
          · rw [abs_of_neg hy_neg] at hb ⊢
            have hmul := mul_le_mul_of_nonpos_left hb.1 hy_neg.le
            linarith
        have h2 : |y t| * (τ * M * Real.exp (-t)) ≤ R * (τ * M * Real.exp (-t)) :=
          mul_le_mul_of_nonneg_right hy_lt.le (by positivity)
        have h2' : R * (τ * M * Real.exp (-t)) = τ * M * R * Real.exp (-t) := by ring
        have h3 : y t * (-k * ψ * y t / (|y t| - R) ^ 2) = -k * ψ * y t ^ 2 / (|y t| - R) ^ 2 := by
          ring
        have h3' :
            -k * ψ * y t ^ 2 / (|y t| - R) ^ 2 = -(k * ψ * y t ^ 2 / (|y t| - R) ^ 2) := by
          ring
        linarith
      have hlam_term : lam * (y t ^ 2 / 2) ≤ c * y t ^ 2 := by
        nlinarith [sq_nonneg (y t)]
      have hexp_prod : Real.exp (lam * t) * Real.exp (-t) = Real.exp (-(1 - lam) * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hprod1 :
          Real.exp (lam * t) * (lam * (y t ^ 2 / 2) + y t * dy t) ≤
            τ * M * R * Real.exp (-(1 - lam) * t) := by
        calc
          Real.exp (lam * t) * (lam * (y t ^ 2 / 2) + y t * dy t)
            ≤ Real.exp (lam * t) * (τ * M * R * Real.exp (-t)) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = τ * M * R * (Real.exp (lam * t) * Real.exp (-t)) := by ring
          _ = τ * M * R * Real.exp (-(1 - lam) * t) := by rw [hexp_prod]
      have hnonpos :
          Real.exp (lam * t) * (lam * (y t ^ 2 / 2) + y t * dy t) +
            -(2 * τ * M * R) * Real.exp (-(1 - lam) * t) ≤ 0 := by
        have hτMR_nn : 0 ≤ τ * M * R := by positivity
        have hpos_exp : 0 < Real.exp (-(1 - lam) * t) := Real.exp_pos _
        nlinarith
      exact hnonpos
  have hsq_bound : ∀ t ∈ Set.Ici (0 : ℝ), y t ^ 2 ≤ 2 * W 0 * Real.exp (-lam * t) := by
    intro t ht
    have hWt : W t ≤ W 0 := hW_anti self_mem_Ici ht ht
    have hA_term : 0 ≤ A * Real.exp (-(1 - lam) * t) := by positivity
    have h1 : Real.exp (lam * t) * (y t ^ 2 / 2) ≤ W 0 := by
      dsimp only [W] at hWt ⊢
      linarith
    have h2 : y t ^ 2 / 2 ≤ W 0 * Real.exp (-lam * t) := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
      exact h1
    linarith
  have hW0_nonneg : 0 ≤ W 0 := by
    dsimp only [W]
    positivity
  have hsq_tendsto : Tendsto (fun t ↦ y t ^ 2) atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hsq_bound t ht) ?_
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hlam_pos))
    simpa using hexp.const_mul (2 * W 0)
  have hnorm_tendsto : Tendsto (fun t ↦ ‖y t‖) atTop (nhds 0) := by
    have hsqrt : Tendsto (fun t ↦ Real.sqrt (y t ^ 2)) atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun t ↦ ?_
    rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto

/-- **Example 3 (`\label{ex:4}`, Figure 1): nonlinear barrier prescribed-time stability**:
for the scalar uncertain system `example4System` ($|a(x, u, t)| \le M$, $|b| < |g|$) on any
horizon $\tau > 0$ with nonzero initial state $x(0) \ne 0$, overshoot factor $\phi > 1$, and
barrier gain $\psi > 0$, under the nonlinear barrier controller
$$\pi_0(\xi, t) = -\frac{\psi \xi_1}{(|\xi_1| - \phi |x_1(0)|)^2},$$
every closed-loop solution $x$ on $[0, \tau)$ with $x(0) = x_0$ satisfies:
1. the strict overshoot bound $|x_1(t)| < \phi |x_1(0)|$ (hence $\|x(t)\| \le \phi \|x(0)\|$) for
   all $t \in [0, \tau)$, and
2. prescribed-time convergence $\lim_{t \to \tau^-} \|x(t)\| = 0$. -/
theorem example4_barrier_stability
    (a : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ)
    (M : ℝ) (ha : ∀ x u t, |a x u t| ≤ M) (b g : ℝ) (hbg : |b| < |g|)
    (τ : ℝ) (hτ : 0 < τ) (ϕ ψ : ℝ) (hϕ : 1 < ϕ) (hψ : 0 < ψ)
    (x₀ : EuclideanSpace ℝ (Fin 1)) (hx₀ : x₀ 0 ≠ 0) :
    let sys := example4System a M ha b g hbg
    let pair := expTimeScalePair 1 τ 1 hτ one_pos
    let π₀ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun ξ _ ↦
      -(ψ * ξ 0) / (|ξ 0| - ϕ * |x₀ 0|) ^ 2
    ∀ x : ℝ → EuclideanSpace ℝ (Fin 1),
      x 0 = x₀ →
      IsNormalFormSolution Nat.one_pos sys
        (fun s ↦ timeScaleController sys.g (fun _ ↦ pair.κ) π₀ 0 (x s) s τ)
        x (Set.Ico 0 τ) →
      (∀ s ∈ Set.Ico 0 τ, |x s 0| < ϕ * |x₀ 0|) ∧
      (∀ s ∈ Set.Ico 0 τ, ‖x s‖ ≤ ϕ * ‖x 0‖) ∧
      Tendsto (fun s ↦ ‖x s‖) (nhdsWithin τ (Set.Iio τ)) (nhds 0) := by
  intro sys pair π₀ x hx0 hx
  have hM_nonneg : 0 ≤ M := (abs_nonneg (a x₀ 0 0)).trans (ha x₀ 0 0)
  have hx0_pos : 0 < |x₀ 0| := abs_pos.mpr hx₀
  let R : ℝ := ϕ * |x₀ 0|
  have hR_pos : 0 < R := mul_pos (zero_lt_one.trans hϕ) hx0_pos
  have hy0 : |x (pair.μ 0) 0| < R := by
    have hμ0 : pair.μ 0 = 0 := pair.isClassM_μ.2.2.2.1
    rw [hμ0, hx0]
    dsimp only [R]
    nlinarith
  obtain ⟨hk_pos, hode⟩ := example4_reduced_transformed_ode a M ha b g hbg τ hτ π₀ x hx
  let y : ℝ → ℝ := fun t ↦ x (pair.μ t) 0
  let u : ℝ → ℝ := fun s ↦ timeScaleController (fun _ _ ↦ g) (fun _ ↦ pair.κ) π₀ 0 (x s) s τ
  let dy : ℝ → ℝ := fun t ↦
    τ * Real.exp (-t) * a (x (pair.μ t)) (u (pair.μ t)) (pair.μ t) +
      (b / g + 1) * π₀ (x (pair.μ t)) t
  have hdy_bound : ∀ t ∈ Set.Ici (0 : ℝ), |y t| < R →
      |dy t - (-(b / g + 1) * ψ * y t / (|y t| - R) ^ 2)| ≤ τ * M * Real.exp (-t) := by
    intro t _ _
    have hdiff :
        dy t - (-(b / g + 1) * ψ * y t / (|y t| - R) ^ 2) =
          τ * Real.exp (-t) * a (x (pair.μ t)) (u (pair.μ t)) (pair.μ t) := by
      dsimp only [dy, y, π₀, R]
      ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos (Real.exp_pos _)]
    calc
      τ * Real.exp (-t) * |a (x (pair.μ t)) (u (pair.μ t)) (pair.μ t)|
        ≤ τ * Real.exp (-t) * M :=
          mul_le_mul_of_nonneg_left (ha _ _ _) (by positivity)
      _ = τ * M * Real.exp (-t) := by ring
  obtain ⟨hinv_y, hy_tendsto⟩ := scalar_barrier_ode_invariant_and_decay hM_nonneg hk_pos hτ hR_pos
    hψ hy0 hode hdy_bound
  have hnorm_x : ∀ s : ℝ, ‖x s‖ = |x s 0| := fun s ↦ by
    rw [EuclideanSpace.norm_eq, Finset.univ_unique]
    simp [Real.sqrt_sq_eq_abs]
  have hbound_x : ∀ s ∈ Set.Ico 0 τ, |x s 0| < R := by
    intro s hs
    have hκ_nn : pair.κ s ∈ Set.Ici (0 : ℝ) :=
      isClassK_nonneg le_rfl pair.isClassK_κ s hs
    have hy := hinv_y (pair.κ s) hκ_nn
    dsimp only [y] at hy
    rwa [pair.μ_comp_κ s hs] at hy
  refine ⟨hbound_x, ?_, ?_⟩
  · intro s hs
    rw [hnorm_x s, hnorm_x 0, hx0]
    exact (hbound_x s hs).le
  · have hcomp : Tendsto (fun s ↦ |y (pair.κ s)|) (nhdsWithin τ (Set.Iio τ)) (nhds 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hy_tendsto).comp pair.isClassK_κ.2.2.2.2
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hτ] with s hs
    dsimp only [y]
    rw [pair.μ_comp_κ s ⟨hs.1.le, hs.2⟩, hnorm_x s]

/-- **Example 3 and Figure 1 intended-domain trajectory witness with non-vanishing disturbance**
(`\label{ex:4}`, `\ref{fig:1}`):
for any horizon $\tau > 0$ (such as $\tau \in \{2, 4, 6, 8, 10\}$ in Figure 1), the scalar
uncertain system `example4System` with non-vanishing bounded disturbance
$$a(x, u, t) = \frac{1}{\tau}\left(\frac{1}{(1 + \max(0, t)/\tau)^2} - 1\right) \qquad
  (|a(x, u, t)| \le 1 / \tau),$$
unknown gain perturbation $b = -1/2$, nominal gain $g = 1$, initial state $x(0) = 1$, overshoot
factor $\phi = 2$, and barrier gain $\psi = 2$ admits the explicit closed-loop trajectory
$x(t) = 1 - t/\tau$ on $[0, \tau)$ under the paper's actual nonlinear barrier controller
$\pi_0(\xi, t) = -\frac{\psi \xi_1}{(|\xi_1| - \phi |x_1(0)|)^2}$. -/
theorem example4_barrier_trajectory_witness (τ : ℝ) (hτ : 0 < τ) :
    let a : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ → ℝ := fun _ _ s ↦
      (1 / τ) * (1 / (1 + max 0 s / τ) ^ 2 - 1)
    let ha : ∀ x u s, |a x u s| ≤ 1 / τ := fun _ _ s ↦ by
      have hm_nn : 0 ≤ max 0 s / τ := div_nonneg (le_max_left 0 s) hτ.le
      have hden_ge : 1 ≤ 1 + max 0 s / τ := by linarith
      have hsq_ge : 1 ≤ (1 + max 0 s / τ) ^ 2 := one_le_pow₀ hden_ge
      have hinv_pos : 0 < 1 / (1 + max 0 s / τ) ^ 2 := one_div_pos.mpr (by linarith)
      have hinv_le : 1 / (1 + max 0 s / τ) ^ 2 ≤ 1 := (div_le_one (by linarith)).mpr hsq_ge
      have habs_inner : |1 / (1 + max 0 s / τ) ^ 2 - 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      dsimp only [a]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hτ)]
      exact mul_le_of_le_one_right (one_div_nonneg.mpr hτ.le) habs_inner
    let sys := example4System a (1 / τ) ha (-1 / 2) 1 (by norm_num)
    let pair := expTimeScalePair 1 τ 1 hτ one_pos
    let x₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1
    let π₀ : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun ξ _ ↦
      -(2 * ξ 0) / (|ξ 0| - 2 * |x₀ 0|) ^ 2
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦
      (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1 - s / τ
    x 0 = x₀ ∧
    IsNormalFormSolution Nat.one_pos sys
      (fun s ↦ timeScaleController sys.g (fun _ ↦ pair.κ) π₀ 0 (x s) s τ)
      x (Set.Ico 0 τ) ∧
    (∀ s ∈ Set.Ico 0 τ, |x s 0| < 2 * |x₀ 0|) ∧
    (∀ s ∈ Set.Ico 0 τ, ‖x s‖ ≤ 2 * ‖x 0‖) ∧
    Tendsto (fun s ↦ ‖x s‖) (nhdsWithin τ (Set.Iio τ)) (nhds 0) := by
  intro a ha sys pair x₀ π₀ x
  have hx0 : x 0 = x₀ := by
    ext i
    fin_cases i
    simp [x, x₀]
  have hx_sol :
      IsNormalFormSolution Nat.one_pos sys
        (fun s ↦ timeScaleController sys.g (fun _ ↦ pair.κ) π₀ 0 (x s) s τ)
        x (Set.Ico 0 τ) := by
    rw [isNormalFormSolution_def]
    refine ⟨fun _ _ i ↦ Fin.elim0 i, fun s hs ↦ ?_⟩
    have hctrl :
        timeScaleController sys.g (fun _ ↦ pair.κ) π₀ 0 (x s) s τ =
          -(2 * (1 - s / τ)) / ((τ - s) * (1 + s / τ) ^ 2) := by
      have hg_eq : sys.g = fun _ _ ↦ (1 : ℝ) := rfl
      rw [hg_eq, example4_controller_eq 1 τ hτ 2 2 x₀ (x s) hs]
      have hx_nn : 0 ≤ 1 - s / τ := sub_nonneg.mpr ((div_le_one hτ).mpr hs.2.le)
      have hx_val : x s 0 = 1 - s / τ := rfl
      have hx0_val : x₀ 0 = 1 := rfl
      rw [hx_val, hx0_val, abs_of_nonneg hx_nn, abs_one]
      have hdiff_eq : (1 - s / τ - 2 * 1) ^ 2 = (1 + s / τ) ^ 2 := by ring
      rw [hdiff_eq]
      ring
    have hrhs :
        sys.f (x s) (timeScaleController sys.g (fun _ ↦ pair.κ) π₀ 0 (x s) s τ) s +
          sys.g (x s) s * timeScaleController sys.g (fun _ ↦ pair.κ) π₀ 0 (x s) s τ =
          -1 / τ := by
      dsimp only [sys]
      rw [example4System_f, example4System_g, hctrl]
      dsimp only [a]
      rw [max_eq_right hs.1]
      have hτ_ne : τ ≠ 0 := hτ.ne'
      have hsub_ne : τ - s ≠ 0 := sub_ne_zero.mpr hs.2.ne'
      have hden_ne : 1 + s / τ ≠ 0 := by
        have hpos : 0 < 1 + s / τ := by
          have : 0 ≤ s / τ := div_nonneg hs.1 hτ.le
          linarith
        exact hpos.ne'
      field_simp
      ring
    rw [hrhs]
    have hd_x : HasDerivAt (fun r : ℝ ↦ x r ⟨0, Nat.one_pos⟩) (-1 / τ) s := by
      change HasDerivAt (fun r : ℝ ↦ 1 - r / τ) (-1 / τ) s
      convert (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).div_const τ) using 1
      ring
    exact hd_x.hasDerivWithinAt
  have hstab := example4_barrier_stability a (1 / τ) ha (-1 / 2) 1 (by norm_num) τ hτ 2 2
    (by norm_num) (by norm_num) x₀ (by simp [x₀]) x hx0 hx_sol
  exact ⟨hx0, hx_sol, hstab.1, hstab.2.1, hstab.2.2⟩

/-- **Joint intended-domain non-vacuity witness for second-order ($n = 2$) systems**:
exhibits a concrete second-order normal-form system ($n = 2$, nonzero initial time $t_0 = 1/2$,
non-unit input gain $g(x, t) = 2$, non-trivial matched uncertainty set $\mathcal{F}$, horizon set
$T = \{2\}$, exponential time-scale pair `expTimeScalePair 2 2 1`, and stabilizing infinite-time
controller $\pi_0(\xi, t) = -\xi_1 - 2\xi_2$) together with explicit coupled infinite-time and
prescribed-time trajectories $\xi(t)$ and $x(s)$ witnessing that all hypotheses of `Theorem 1`,
`Corollary 1`, `Corollary 2`, and `Corollary 3` are jointly satisfied on a genuine
higher-order ($n \ge 2$) system. -/
theorem joint_nonvacuity_secondOrder_witness :
    let hn : 0 < 2 := by decide
    let sys : NormalFormSystem 2 := {
      f := fun x _ _ ↦ (1 / 4 : ℝ) * Real.sin (x 0)
      g := fun _ _ ↦ 2
      F := fun _ _ _ ↦ Set.Icc (-1 / 4 : ℝ) (1 / 4)
      gain_ne_zero := fun _ _ _ ↦ by norm_num
      f_mem_F := fun x _ _ _ ↦ by
        have hsin : |Real.sin (x 0)| ≤ 1 := Real.abs_sin_le_one _
        rw [abs_le] at hsin
        exact ⟨by linarith, by linarith⟩
    }
    let t₀ : ℝ := 1 / 2
    let τ : ℝ := 2
    let pair := expTimeScalePair 2 τ 1 (by norm_num) one_pos
    let π₀ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun ξ _ ↦ -ξ 0 - 2 * ξ 1
    let ξ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i : Fin 2 ↦
        if i.1 = 0 then Real.exp (-(t - t₀)) else -Real.exp (-(t - t₀))
    IsTransformedSolution hn pair.μ π₀ (fun _ _ ↦ 0) t₀ ξ (Set.Ici t₀) ∧
    ∃ (f' : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
      (hf' : ∀ x u s, 0 ≤ s → f' x u s ∈ sys.F x u s)
      (x : ℝ → EuclideanSpace ℝ (Fin 2)),
      x t₀ = associatedState 2 pair.μ t₀ (ξ t₀) t₀ ∧
      IsNormalFormSolution hn (sys.withDynamics f' hf')
        (fun s ↦ timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀ (x s) s τ)
        x (Set.Ico t₀ (t₀ + τ)) ∧
      (∀ t ∈ Set.Ici t₀, x (shiftedForward pair.μ t₀ t) = associatedState 2 pair.μ t₀ (ξ t) t) ∧
      (∀ t ∈ Set.Ici t₀,
        timeScaleController sys.g (fun _ ↦ pair.κ) π₀ t₀
          (x (shiftedForward pair.μ t₀ t)) (shiftedForward pair.μ t₀ t) τ =
        associatedControl sys.g pair.μ π₀ t₀ (ξ t) t) := by
  intro hn sys t₀ τ pair π₀ ξ
  have hξ : IsTransformedSolution hn pair.μ π₀ (fun _ _ ↦ 0) t₀ ξ (Set.Ici t₀) := by
    rw [isTransformedSolution_def]
    refine ⟨fun t _ i ↦ ?_, fun t _ ↦ ?_⟩
    · fin_cases i
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s - t₀))) (-Real.exp (-(t - t₀))) t := by
        have hd1 : HasDerivAt (fun s : ℝ ↦ -(s - t₀)) (-1) t := by
          convert ((hasDerivAt_id' t).sub_const t₀).neg using 1
        simpa [mul_neg, mul_one] using hd1.exp
      exact hd.hasDerivWithinAt
    · simp only [mul_zero, zero_add]
      have hπ : π₀ (ξ t) t = Real.exp (-(t - t₀)) := by
        dsimp [π₀, ξ]
        ring
      rw [hπ]
      have hd : HasDerivAt (fun s : ℝ ↦ -Real.exp (-(s - t₀))) (Real.exp (-(t - t₀))) t := by
        have hd1 : HasDerivAt (fun s : ℝ ↦ -(s - t₀)) (-1) t := by
          convert ((hasDerivAt_id' t).sub_const t₀).neg using 1
        convert hd1.exp.neg using 1
        ring
      exact hd.hasDerivWithinAt
  have hfμ : ∀ ξ' t, t ∈ Set.Ici t₀ →
      (0 : ℝ) ∈ sys.F (associatedState 2 pair.μ t₀ ξ' t)
        (associatedControl sys.g pair.μ π₀ t₀ ξ' t) (pair.μ (t - t₀) + t₀) :=
    fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩
  exact ⟨hξ, exists_normalFormSolution_of_transformedSolution hn sys t₀ (by norm_num)
    pair π₀ (fun _ _ ↦ 0) hfμ ξ hξ⟩

end Example4BarrierAndWitnesses

end Papers.arxiv_2112_08496

end

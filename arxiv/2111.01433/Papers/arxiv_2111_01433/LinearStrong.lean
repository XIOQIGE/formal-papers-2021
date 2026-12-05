module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Z. Fino and Mohamed Ali Hamza,
   "Blow-up of solutions to semilinear wave equations with a time-dependent strong damping",
   arXiv:2111.01433 (v1), https://arxiv.org/abs/2111.01433. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2111_01433.LinearHomogeneous

import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Strong Solutions of the Linear Homogeneous Equation on `H²(ℝⁿ)`

Strong `C¹([0, ∞); H²(ℝⁿ)) ∩ C²([0, ∞); L²(ℝⁿ))` solutions of the linear homogeneous strongly
damped wave equation

`u_{tt} - Δu - (1 + t)^{-β} Δu_t = 0` (`t ≥ 0`, `x ∈ ℝⁿ`),

their energy identity, `L²` energy decay and growth estimates, uniqueness, global existence,
density of `H²(ℝⁿ)` in `H¹(ℝⁿ)` and `L²(ℝⁿ)`, and compatibility with the `H¹ × L²` propagator
`Papers.arxiv_2111_01433.linearPropagator`.

## Main declarations

* `IsStrongHomogeneousSolution`: definition of a strong solution on `[0, ∞)`,
  with `isStrongHomogeneousSolution_def`, `isStrongHomogeneousSolution_iff`, linearity helpers,
  and uniqueness (`IsStrongHomogeneousSolution.eq_on`).
* `Papers.arxiv_2111_01433.energy_identity_of_isStrongHomogeneousSolution`,
  `Papers.arxiv_2111_01433.energy_le_of_isStrongHomogeneousSolution`,
  `Papers.arxiv_2111_01433.integral_energy_le_of_isStrongHomogeneousSolution`,
  `norm_h2ToL2L_le_of_isStrongHomogeneousSolution`: exact energy dissipation
  identity, energy decay inequality, and `L²` growth bound.
* `strongHomFlow`, `strongHomVel`: `H²(ℝⁿ)`-valued solution
  and velocity constructed from `homFlow` and `homVel`.
* `existsUnique_strongHomogeneousSolution`: global existence and uniqueness of
  strong solutions for all `(u₀, u₁) ∈ H²(ℝⁿ) × H²(ℝⁿ)`.
* `Papers.arxiv_2111_01433.denseRange_h2ToH1L`, `Papers.arxiv_2111_01433.denseRange_h2ToL2L`,
  `Papers.arxiv_2111_01433.linearPropagator_apply_h2`,
  `linearPropagator_eq_of_continuous_extension`: density of `H²` and unique
  continuous extension of the `H²` solution operator to `H¹(ℝⁿ) × L²(ℝⁿ)`.

## Source correspondence

* Section 3.1 (`\label{LHC}`, `\label{eq2.1}`, strong solution definition,
  Proposition `\ref{prop2.1}`, `\label{eq2.2}`, `\label{eq2.3}`, `\label{A1}`,
  and Remark `\ref{rmk2.1}`) of `arXiv:2111.01433v1`.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal FourierTransform InnerProductSpace Real
  RealInnerProductSpace

namespace Papers.arxiv_2111_01433

variable {n : ℕ}

/-! ### Strong solutions, energy identity, and uniqueness -/

/-- A function `u : ℝ → H²(ℝⁿ)` is a strong solution of the linear homogeneous equation
`u_{tt} - Δu - (1 + t)^{-β} Δu_t = 0` with data `(u₀, u₁) ∈ (H²(ℝⁿ))²` if
`u ∈ C¹([0, ∞); H²(ℝⁿ)) ∩ C²([0, ∞); L²(ℝⁿ))`, `u 0 = u₀`, `u'(0) = u₁`, and the equation holds
in `L²(ℝⁿ)` for all `t ≥ 0`. -/
@[expose] def IsStrongHomogeneousSolution (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n)
    (u : ℝ → H2Space n) : Prop :=
  ContDiffOn ℝ 1 u (Ici 0) ∧
    ContDiffOn ℝ 2 (fun t ↦ h2ToL2L n (u t)) (Ici 0) ∧
    u 0 = u₀ ∧
    derivWithin u (Ici 0) 0 = u₁ ∧
    ∀ t ∈ Ici 0,
      iteratedDerivWithin 2 (fun τ ↦ h2ToL2L n (u τ)) (Ici 0) t -
        weakLaplacianL n (u t) -
        (1 + t) ^ (-β) • weakLaplacianL n (derivWithin u (Ici 0) t) = 0

/-- Definitional unfolding of `IsStrongHomogeneousSolution`. -/
theorem isStrongHomogeneousSolution_def (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n)
    (u : ℝ → H2Space n) :
    IsStrongHomogeneousSolution n β u₀ u₁ u =
      (ContDiffOn ℝ 1 u (Ici 0) ∧
        ContDiffOn ℝ 2 (fun t ↦ h2ToL2L n (u t)) (Ici 0) ∧
        u 0 = u₀ ∧
        derivWithin u (Ici 0) 0 = u₁ ∧
        ∀ t ∈ Ici 0,
          iteratedDerivWithin 2 (fun τ ↦ h2ToL2L n (u τ)) (Ici 0) t -
            weakLaplacianL n (u t) -
            (1 + t) ^ (-β) • weakLaplacianL n (derivWithin u (Ici 0) t) = 0) :=
  rfl

/-- Characterization of `IsStrongHomogeneousSolution`. -/
@[simp]
theorem isStrongHomogeneousSolution_iff {n : ℕ} {β : ℝ} {u₀ u₁ : H2Space n}
    {u : ℝ → H2Space n} :
    IsStrongHomogeneousSolution n β u₀ u₁ u ↔
      ContDiffOn ℝ 1 u (Ici 0) ∧
        ContDiffOn ℝ 2 (fun t ↦ h2ToL2L n (u t)) (Ici 0) ∧
        u 0 = u₀ ∧
        derivWithin u (Ici 0) 0 = u₁ ∧
        ∀ t ∈ Ici 0,
          iteratedDerivWithin 2 (fun τ ↦ h2ToL2L n (u τ)) (Ici 0) t -
            weakLaplacianL n (u t) -
            (1 + t) ^ (-β) • weakLaplacianL n (derivWithin u (Ici 0) t) = 0 :=
  Iff.rfl

/-- The identically zero function is a strong homogeneous solution for zero initial data. -/
theorem IsStrongHomogeneousSolution.zero (n : ℕ) (β : ℝ) :
    IsStrongHomogeneousSolution n β 0 0 (fun _ ↦ 0) := by
  refine ⟨contDiffOn_const, ?_, rfl, ?_, fun t _ ↦ ?_⟩
  · simpa only [map_zero] using (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (0 : L2Space n)) _)
  · simp
  · simp

/-- The difference of two strong homogeneous solutions solves the equation for the difference of
their initial data. -/
theorem IsStrongHomogeneousSolution.sub {n : ℕ} {β : ℝ} {u₀ u₁ v₀ v₁ : H2Space n}
    {u v : ℝ → H2Space n} (hu : IsStrongHomogeneousSolution n β u₀ u₁ u)
    (hv : IsStrongHomogeneousSolution n β v₀ v₁ v) :
    IsStrongHomogeneousSolution n β (u₀ - v₀) (u₁ - v₁) (u - v) := by
  have hderiv_sub : ∀ t ∈ Ici (0 : ℝ),
      derivWithin (u - v) (Ici 0) t = derivWithin u (Ici 0) t - derivWithin v (Ici 0) t :=
    fun t ht ↦ derivWithin_sub (hu.1.differentiableOn one_ne_zero t ht)
      (hv.1.differentiableOn one_ne_zero t ht)
  have hL2_eq : (fun t ↦ h2ToL2L n ((u - v) t)) =
      (fun t ↦ h2ToL2L n (u t)) - (fun t ↦ h2ToL2L n (v t)) := by
    funext t; exact (h2ToL2L n).map_sub (u t) (v t)
  refine ⟨hu.1.sub hv.1, hL2_eq ▸ hu.2.1.sub hv.2.1, ?_, ?_, fun t ht ↦ ?_⟩
  · simp [hu.2.2.1, hv.2.2.1]
  · rw [hderiv_sub 0 self_mem_Ici, hu.2.2.2.1, hv.2.2.2.1]
  · have hit2 : iteratedDerivWithin 2 (fun τ ↦ h2ToL2L n ((u - v) τ)) (Ici 0) t =
        iteratedDerivWithin 2 (fun τ ↦ h2ToL2L n (u τ)) (Ici 0) t -
          iteratedDerivWithin 2 (fun τ ↦ h2ToL2L n (v τ)) (Ici 0) t := by
      rw [hL2_eq]; exact iteratedDerivWithin_sub ht (uniqueDiffOn_Ici 0) (hu.2.1 t ht) (hv.2.1 t ht)
    rw [hit2, Pi.sub_apply, hderiv_sub t ht, (weakLaplacianL n).map_sub,
      (weakLaplacianL n).map_sub, smul_sub]
    have hsplit : (iteratedDerivWithin 2 (fun τ ↦ h2ToL2L n (u τ)) (Ici 0) t -
          iteratedDerivWithin 2 (fun τ ↦ h2ToL2L n (v τ)) (Ici 0) t) -
        (weakLaplacianL n (u t) - weakLaplacianL n (v t)) -
        ((1 + t) ^ (-β) • weakLaplacianL n (derivWithin u (Ici 0) t) -
          (1 + t) ^ (-β) • weakLaplacianL n (derivWithin v (Ici 0) t)) =
        (iteratedDerivWithin 2 (fun τ ↦ h2ToL2L n (u τ)) (Ici 0) t -
          weakLaplacianL n (u t) - (1 + t) ^ (-β) • weakLaplacianL n (derivWithin u (Ici 0) t)) -
        (iteratedDerivWithin 2 (fun τ ↦ h2ToL2L n (v τ)) (Ici 0) t -
          weakLaplacianL n (v t) - (1 + t) ^ (-β) • weakLaplacianL n (derivWithin v (Ici 0) t)) :=
      by abel
    rw [hsplit, hu.2.2.2.2 t ht, hv.2.2.2.2 t ht, sub_zero]

/-- Exact energy identity for any strong homogeneous solution on `[0, t]` (`t ≥ 0`):
`‖u_t(t)‖²_{L²} + ‖∇u(t)‖²_{L²} + 2 ∫₀ᵗ (1 + s)^{-β} ‖∇u_t(s)‖²_{L²} ds =
‖u₁‖²_{L²} + ‖∇u₀‖²_{L²}`. -/
theorem energy_identity_of_isStrongHomogeneousSolution {n : ℕ} {β : ℝ}
    {u₀ u₁ : H2Space n} {u : ℝ → H2Space n}
    (hu : IsStrongHomogeneousSolution n β u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    ‖h2ToL2L n (derivWithin u (Ici 0) t)‖ ^ 2 + ‖h1GradL n (h2ToH1L n (u t))‖ ^ 2 +
        2 * ∫ s in (0 : ℝ)..t,
          (1 + s) ^ (-β) * ‖h1GradL n (h2ToH1L n (derivWithin u (Ici 0) s))‖ ^ 2 =
      ‖h2ToL2L n u₁‖ ^ 2 + ‖h1GradL n (h2ToH1L n u₀)‖ ^ 2 := by
  let v : ℝ → H2Space n := derivWithin u (Ici 0)
  let y : ℝ → L2Space n := fun s ↦ h2ToL2L n (u s)
  let z : ℝ → L2Space n := fun s ↦ h2ToL2L n (v s)
  let g : ℝ → Lp (Space n) 2 (volume : Measure (Space n)) := fun s ↦ h1GradL n (h2ToH1L n (u s))
  let gv : ℝ → Lp (Space n) 2 (volume : Measure (Space n)) := fun s ↦ h1GradL n (h2ToH1L n (v s))
  let E : ℝ → ℝ := fun s ↦ ‖z s‖ ^ 2 + ‖g s‖ ^ 2
  have hv_cont : ContinuousOn v (Ici 0) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hu.1).2
  have hu_hasDeriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (v s) (Ici 0) s :=
    fun s hs ↦ (hu.1.differentiableOn one_ne_zero s hs).hasDerivWithinAt
  have hy_hasDeriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (z s) (Ici 0) s :=
    fun s hs ↦ (h2ToL2L n).hasFDerivAt.comp_hasDerivWithinAt s (hu_hasDeriv s hs)
  have hg_hasDeriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt g (gv s) (Ici 0) s :=
    fun s hs ↦
      ((h1GradL n).comp (h2ToH1L n)).hasFDerivAt.comp_hasDerivWithinAt s (hu_hasDeriv s hs)
  have hy_deriv_eq : EqOn (derivWithin y (Ici 0)) z (Ici 0) :=
    fun s hs ↦ (hy_hasDeriv s hs).derivWithin (uniqueDiffOn_Ici 0 s hs)
  have hy_d1 : DifferentiableOn ℝ (derivWithin y (Ici 0)) (Ici 0) :=
    ((contDiffOn_succ_iff_derivWithin (n := (1 : ℕ∞ω))
      (uniqueDiffOn_Ici 0)).mp hu.2.1).2.2.differentiableOn one_ne_zero
  have hz_hasDeriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt z (iteratedDerivWithin 2 y (Ici 0) s) (Ici 0) s := by
    intro s hs
    have h0 : HasDerivWithinAt (iteratedDerivWithin 1 y (Ici 0))
        (iteratedDerivWithin 2 y (Ici 0) s) (Ici 0) s := by
      have h1 := (hy_d1 s hs).hasDerivWithinAt
      rw [← iteratedDerivWithin_one (𝕜 := ℝ)] at h1
      rw [iteratedDerivWithin_succ (n := 1)]
      exact h1
    exact h0.congr (fun τ hτ ↦ by rw [iteratedDerivWithin_one, hy_deriv_eq hτ])
      (by rw [iteratedDerivWithin_one, hy_deriv_eq hs])
  have hE_hasDeriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt E (-(2 * ((1 + s) ^ (-β) * ‖gv s‖ ^ 2))) (Ici 0) s := by
    intro s hs
    have hz_in := (hz_hasDeriv s hs).inner ℝ (hz_hasDeriv s hs)
    have hg_in := (hg_hasDeriv s hs).inner ℝ (hg_hasDeriv s hs)
    have hE_eq : E = (fun τ ↦ ⟪z τ, z τ⟫_ℝ) + (fun τ ↦ ⟪g τ, g τ⟫_ℝ) := by
      ext τ; simp only [E, Pi.add_apply, real_inner_self_eq_norm_sq]
    have hpde : iteratedDerivWithin 2 y (Ici 0) s =
        weakLaplacianL n (u s) + (1 + s) ^ (-β) • weakLaplacianL n (v s) := by
      have hp := hu.2.2.2.2 s hs; rw [sub_eq_zero, sub_eq_iff_eq_add, add_comm] at hp; exact hp
    have hgreen_u : ⟪weakLaplacianL n (u s), z s⟫_ℝ = -⟪g s, gv s⟫_ℝ := by
      dsimp only [z, g, gv]; rw [h2ToL2L_apply (v s)]
      exact inner_weakLaplacianL_eq_neg_inner_h1GradL (u s) (h2ToH1L n (v s))
    have hgreen_v : ⟪weakLaplacianL n (v s), z s⟫_ℝ = -‖gv s‖ ^ 2 := by
      dsimp only [z, gv]
      rw [h2ToL2L_apply (v s), inner_weakLaplacianL_eq_neg_inner_h1GradL (v s) (h2ToH1L n (v s)),
        real_inner_self_eq_norm_sq]
    have hzz : ⟪z s, iteratedDerivWithin 2 y (Ici 0) s⟫_ℝ +
        ⟪iteratedDerivWithin 2 y (Ici 0) s, z s⟫_ℝ =
        2 * ⟪iteratedDerivWithin 2 y (Ici 0) s, z s⟫_ℝ := by
      rw [real_inner_comm (z s)]; ring
    rw [hE_eq]; refine (hz_in.add hg_in).congr_deriv ?_
    rw [hzz, hpde, inner_add_left, inner_smul_left, hgreen_u, hgreen_v,
      real_inner_comm (gv s) (g s)]
    simp only [starRingEnd_apply, star_trivial]; ring
  have hE_cont : ContinuousOn E (Icc 0 t) :=
    (((h2ToL2L n).continuous.comp_continuousOn hv_cont).mono Icc_subset_Ici_self |>.norm.pow 2).add
      ((((h1GradL n).comp (h2ToH1L n)).continuous.comp_continuousOn hu.1.continuousOn).mono
        Icc_subset_Ici_self |>.norm.pow 2)
  have hint_cont : ContinuousOn (fun s ↦ -(2 * ((1 + s) ^ (-β) * ‖gv s‖ ^ 2))) (Icc 0 t) := by
    have hgv_cont : ContinuousOn gv (Icc 0 t) :=
      (((h1GradL n).comp (h2ToH1L n)).continuous.comp_continuousOn hv_cont).mono
        Icc_subset_Ici_self
    have hrpow_cont : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ (-β)) (Icc 0 t) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun s (hs : s ∈ Icc 0 t) ↦
        Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith [hs.1])
    exact ((hrpow_cont.mul (hgv_cont.norm.pow 2)).const_mul 2).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hE_cont
    (fun s hs ↦ (hE_hasDeriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    (hint_cont.intervalIntegrable_of_Icc ht)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
  have hE0 : E 0 = ‖h2ToL2L n u₁‖ ^ 2 + ‖h1GradL n (h2ToH1L n u₀)‖ ^ 2 := by
    simp only [E, z, g, v, hu.2.2.1, hu.2.2.2.1]
  linarith [hftc, hE0]

/-- Energy inequality for any strong homogeneous solution (`L²`-norm form):
`‖u_t(t)‖²_{L²} + ‖∇u(t)‖²_{L²} ≤ ‖u₁‖²_{L²} + ‖∇u₀‖²_{L²}` for all `t ≥ 0`. -/
theorem energy_le_of_isStrongHomogeneousSolution {n : ℕ} {β : ℝ}
    {u₀ u₁ : H2Space n} {u : ℝ → H2Space n}
    (hu : IsStrongHomogeneousSolution n β u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    ‖h2ToL2L n (derivWithin u (Ici 0) t)‖ ^ 2 + ‖h1GradL n (h2ToH1L n (u t))‖ ^ 2 ≤
      ‖h2ToL2L n u₁‖ ^ 2 + ‖h1GradL n (h2ToH1L n u₀)‖ ^ 2 := by
  have hint : 0 ≤ ∫ s in (0 : ℝ)..t,
      (1 + s) ^ (-β) * ‖h1GradL n (h2ToH1L n (derivWithin u (Ici 0) s))‖ ^ 2 := by
    refine intervalIntegral.integral_nonneg ht fun s hs ↦ ?_
    have h1 : 0 ≤ (1 + s) ^ (-β) := Real.rpow_nonneg (by linarith [hs.1]) (-β)
    positivity
  linarith [energy_identity_of_isStrongHomogeneousSolution hu ht]

private lemma norm_l2_sq_add_norm_grad_sq_eq_integral (f : L2Space n)
    (g : Lp (Space n) 2 (volume : Measure (Space n))) :
    ‖f‖ ^ 2 + ‖g‖ ^ 2 = ∫ x : Space n, (f x) ^ 2 + ‖g x‖ ^ 2 := by
  have hi1 : Integrable (fun x : Space n ↦ (f x) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp f).integrable_norm_pow two_ne_zero
  have hi2 : Integrable (fun x : Space n ↦ ‖g x‖ ^ 2) volume :=
    (Lp.memLp g).integrable_norm_pow two_ne_zero
  rw [← Lp.integral_norm_sq_eq_norm_sq f, ← Lp.integral_norm_sq_eq_norm_sq g]
  have hf_eq : (∫ x : Space n, ‖f x‖ ^ 2) = ∫ x : Space n, (f x) ^ 2 :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  rw [hf_eq, ← integral_add hi1 hi2]

/-- Energy inequality for any strong homogeneous solution (spatial integral form):
`∫ (u_t(t, x)² + |∇u(t, x)|²) dx ≤ ∫ (u₁(x)² + |∇u₀(x)|²) dx` for all `t ≥ 0`. -/
theorem integral_energy_le_of_isStrongHomogeneousSolution {n : ℕ} {β : ℝ}
    {u₀ u₁ : H2Space n} {u : ℝ → H2Space n}
    (hu : IsStrongHomogeneousSolution n β u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x : Space n,
        (h2ToL2L n (derivWithin u (Ici 0) t) x) ^ 2 + ‖h1GradL n (h2ToH1L n (u t)) x‖ ^ 2 ≤
      ∫ x : Space n, (h2ToL2L n u₁ x) ^ 2 + ‖h1GradL n (h2ToH1L n u₀) x‖ ^ 2 := by
  rw [← norm_l2_sq_add_norm_grad_sq_eq_integral, ← norm_l2_sq_add_norm_grad_sq_eq_integral]
  exact energy_le_of_isStrongHomogeneousSolution hu ht

/-- Sharp `L²` growth bound for any strong homogeneous solution:
`‖u(t)‖_{L²} ≤ ‖u₀‖_{L²} + T √(‖u₁‖²_{L²} + ‖∇u₀‖²_{L²})` for all `0 ≤ t ≤ T`. -/
theorem norm_h2ToL2L_le_of_isStrongHomogeneousSolution {n : ℕ} {β : ℝ}
    {u₀ u₁ : H2Space n} {u : ℝ → H2Space n}
    (hu : IsStrongHomogeneousSolution n β u₀ u₁ u) {T t : ℝ} (ht0 : 0 ≤ t)
    (htT : t ≤ T) :
    ‖h2ToL2L n (u t)‖ ≤
      ‖h2ToL2L n u₀‖ + T * √(‖h2ToL2L n u₁‖ ^ 2 + ‖h1GradL n (h2ToH1L n u₀)‖ ^ 2) := by
  have hsub : ‖h2ToL2L n (u t) - h2ToL2L n (u 0)‖ ≤
      √(‖h2ToL2L n u₁‖ ^ 2 + ‖h1GradL n (h2ToH1L n u₀)‖ ^ 2) * ‖t - 0‖ := by
    refine (convex_Ici 0).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (h2ToL2L n).hasFDerivAt.comp_hasDerivWithinAt s
        ((hu.1.differentiableOn one_ne_zero s hs).hasDerivWithinAt))
      (fun s hs ↦ Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans
        (energy_le_of_isStrongHomogeneousSolution hu hs))) (le_refl 0) ht0
  rw [hu.2.2.1, sub_zero, Real.norm_of_nonneg ht0, mul_comm] at hsub
  have hT_mul : t * √(‖h2ToL2L n u₁‖ ^ 2 + ‖h1GradL n (h2ToH1L n u₀)‖ ^ 2) ≤
      T * √(‖h2ToL2L n u₁‖ ^ 2 + ‖h1GradL n (h2ToH1L n u₀)‖ ^ 2) :=
    mul_le_mul_of_nonneg_right htT (Real.sqrt_nonneg _)
  calc ‖h2ToL2L n (u t)‖
      = ‖h2ToL2L n u₀ + (h2ToL2L n (u t) - h2ToL2L n u₀)‖ := by rw [add_sub_cancel]
    _ ≤ ‖h2ToL2L n u₀‖ + ‖h2ToL2L n (u t) - h2ToL2L n u₀‖ := norm_add_le _ _
    _ ≤ ‖h2ToL2L n u₀‖ + T * √(‖h2ToL2L n u₁‖ ^ 2 + ‖h1GradL n (h2ToH1L n u₀)‖ ^ 2) := by
        linarith only [hsub, hT_mul]

/-- Uniqueness of strong homogeneous solutions on `[0, ∞)` for given `(u₀, u₁) ∈ (H²(ℝⁿ))²`. -/
theorem IsStrongHomogeneousSolution.eq_on {n : ℕ} {β : ℝ} {u₀ u₁ : H2Space n}
    {u v : ℝ → H2Space n} (hu : IsStrongHomogeneousSolution n β u₀ u₁ u)
    (hv : IsStrongHomogeneousSolution n β u₀ u₁ v) :
    Set.EqOn u v (Ici 0) := by
  intro t ht
  have hdiff : IsStrongHomogeneousSolution n β 0 0 (u - v) := by
    simpa only [sub_self] using hu.sub hv
  have hbound := norm_h2ToL2L_le_of_isStrongHomogeneousSolution hdiff ht (le_max_left t 1)
  have hrhs : ‖h2ToL2L n (0 : H2Space n)‖ + max t 1 *
      √(‖h2ToL2L n (0 : H2Space n)‖ ^ 2 + ‖h1GradL n (h2ToH1L n (0 : H2Space n))‖ ^ 2) = 0 := by
    simp
  rw [hrhs] at hbound
  have hzero : h2ToL2L n ((u - v) t) = 0 := norm_le_zero_iff.mp hbound
  rw [Pi.sub_apply, (h2ToL2L n).map_sub, sub_eq_zero] at hzero
  exact h2ToL2L_injective n hzero

/-! ### Existence and compatibility with `homFlow` and `homVel` -/

private lemma h2_mul_abs_odeEntry01_le (β r : ℝ) (hr : 0 ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    r ^ 2 * |odeEntry01 β r t 0| ≤ r := by
  have h1 : |r * odeEntry01 β r t 0| ≤ 1 := mul_abs_odeEntry01_le_one β r le_rfl ht
  rw [abs_mul, abs_of_nonneg hr] at h1
  calc r ^ 2 * |odeEntry01 β r t 0| = r * (r * |odeEntry01 β r t 0|) := by ring
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left h1 hr
    _ = r := mul_one r

private lemma fourier_l2_add (F G : L2Spaceℂ n) :
    (𝓕 (F + G) : L2Spaceℂ n) = (𝓕 F : L2Spaceℂ n) + (𝓕 G : L2Spaceℂ n) := by
  rw [← fourierCLM_apply (R := ℂ), (fourierCLM ℂ (L2Spaceℂ n)).map_add,
    fourierCLM_apply, fourierCLM_apply]

private lemma fourier_l2_sub (F G : L2Spaceℂ n) :
    (𝓕 (F - G) : L2Spaceℂ n) = (𝓕 F : L2Spaceℂ n) - (𝓕 G : L2Spaceℂ n) := by
  rw [← fourierCLM_apply (R := ℂ), (fourierCLM ℂ (L2Spaceℂ n)).map_sub,
    fourierCLM_apply, fourierCLM_apply]

private lemma fourier_l2_smul (c : ℝ) (F : L2Spaceℂ n) :
    (𝓕 (c • F) : L2Spaceℂ n) = c • (𝓕 F : L2Spaceℂ n) := by
  rw [← fourierCLM_apply (R := ℂ)]
  exact (((fourierCLM ℂ (L2Spaceℂ n)).restrictScalars ℝ).map_smul c F).trans
    (congrArg (c • ·) (fourierCLM_apply (R := ℂ) (E := L2Spaceℂ n) F))

private lemma memLp_mul_fourier_h2ToL2L (u : H2Space n) :
    MemLp (fun ξ : Space n ↦
      (2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n (h2ToL2L n u)) : L2Spaceℂ n) ξ‖) 2 volume := by
  have h := memLp_mul_fourier_h1ValueL (h2ToH1L n u); rwa [← h2ToL2L_apply u] at h

private lemma norm_lin_comb_le {a b : ℝ} {z₁ z₂ : ℂ} :
    ‖(a : ℂ) * z₁ + (b : ℂ) * z₂‖ ≤ |a| * ‖z₁‖ + |b| * ‖z₂‖ :=
  (norm_add_le _ _).trans (add_le_add
    (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs])
    (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]))

private lemma exists_strongHomFlow_val (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n) (t : ℝ) :
    ∃ w : H2Space n, h2ToL2L n w = h1ValueL n (homFlow n β t 0 (h2ToH1L n u₀, h2ToL2L n u₁)) := by
  let f := h1ValueL n (homFlow n β t 0 (h2ToH1L n u₀, h2ToL2L n u₁))
  let F₀ := (𝓕 (toComplexL2 n (h2ToL2L n u₀)) : L2Spaceℂ n)
  let F₁ := (𝓕 (toComplexL2 n (h2ToL2L n u₁)) : L2Spaceℂ n)
  have hmeas : AEStronglyMeasurable (fun ξ : Space n ↦
      (2 * π * ‖ξ‖) ^ 2 * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖) volume :=
    ((continuous_const.mul continuous_norm).pow 2).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (𝓕 (toComplexL2 n f) : L2Spaceℂ n)).norm
  refine exists_h2ToL2L_eq_of_memLp_fourier
    (((memLp_sq_mul_fourier_h2ToL2L u₀).add (memLp_mul_fourier_h2ToL2L u₁)).mono' hmeas ?_)
  filter_upwards [fourier_homFlow_zero β t (h2ToH1L n u₀, h2ToL2L n u₁)] with ξ hξ
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)), hξ, ← h2ToL2L_apply u₀]
  set r : ℝ := 2 * π * ‖ξ‖
  have ht0 : 0 ≤ max t 0 := le_max_right t 0
  have ha := abs_odeEntry00_le_one β r le_rfl ht0
  have hb := h2_mul_abs_odeEntry01_le β r (by positivity) ht0
  calc r ^ 2 * ‖(odeEntry00 β r (max t 0) 0 : ℂ) * F₀ ξ +
          (odeEntry01 β r (max t 0) 0 : ℂ) * F₁ ξ‖
      ≤ r ^ 2 * (|odeEntry00 β r (max t 0) 0| * ‖F₀ ξ‖ +
          |odeEntry01 β r (max t 0) 0| * ‖F₁ ξ‖) :=
        mul_le_mul_of_nonneg_left norm_lin_comb_le (sq_nonneg _)
    _ = |odeEntry00 β r (max t 0) 0| * (r ^ 2 * ‖F₀ ξ‖) +
          (r ^ 2 * |odeEntry01 β r (max t 0) 0|) * ‖F₁ ξ‖ := by ring
    _ ≤ r ^ 2 * ‖F₀ ξ‖ + r * ‖F₁ ξ‖ := by
        nlinarith [mul_nonneg (sq_nonneg r) (norm_nonneg (F₀ ξ)), norm_nonneg (F₁ ξ)]

private lemma exists_strongHomVel_val (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n) (t : ℝ) :
    ∃ w : H2Space n, h2ToL2L n w = homVel n β t 0 (h2ToH1L n u₀, h2ToL2L n u₁) := by
  let f := homVel n β t 0 (h2ToH1L n u₀, h2ToL2L n u₁)
  let F₀ := (𝓕 (toComplexL2 n (h2ToL2L n u₀)) : L2Spaceℂ n)
  let F₁ := (𝓕 (toComplexL2 n (h2ToL2L n u₁)) : L2Spaceℂ n)
  let K : ℝ := max 1 ((1 + max t 0) ^ β)
  have hmeas : AEStronglyMeasurable (fun ξ : Space n ↦
      (2 * π * ‖ξ‖) ^ 2 * ‖(𝓕 (toComplexL2 n f) : L2Spaceℂ n) ξ‖) volume :=
    ((continuous_const.mul continuous_norm).pow 2).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (𝓕 (toComplexL2 n f) : L2Spaceℂ n)).norm
  refine exists_h2ToL2L_eq_of_memLp_fourier
    ((((memLp_sq_mul_fourier_h2ToL2L u₀).const_mul K).add
      (memLp_sq_mul_fourier_h2ToL2L u₁)).mono' hmeas ?_)
  filter_upwards [fourier_homVel_zero β t (h2ToH1L n u₀, h2ToL2L n u₁)] with ξ hξ
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)), hξ, ← h2ToL2L_apply u₀]
  set r : ℝ := 2 * π * ‖ξ‖
  have ht0 : 0 ≤ max t 0 := le_max_right t 0
  have ha : |odeEntry10 β r (max t 0) 0| ≤ K := by
    simpa only [add_zero, Real.one_rpow] using abs_odeEntry10_le_max β r le_rfl ht0
  have hb := abs_odeEntry11_le_one β r le_rfl ht0
  calc r ^ 2 * ‖(odeEntry10 β r (max t 0) 0 : ℂ) * F₀ ξ +
          (odeEntry11 β r (max t 0) 0 : ℂ) * F₁ ξ‖
      ≤ r ^ 2 * (|odeEntry10 β r (max t 0) 0| * ‖F₀ ξ‖ +
          |odeEntry11 β r (max t 0) 0| * ‖F₁ ξ‖) :=
        mul_le_mul_of_nonneg_left norm_lin_comb_le (sq_nonneg _)
    _ = |odeEntry10 β r (max t 0) 0| * (r ^ 2 * ‖F₀ ξ‖) +
          |odeEntry11 β r (max t 0) 0| * (r ^ 2 * ‖F₁ ξ‖) := by ring
    _ ≤ K * (r ^ 2 * ‖F₀ ξ‖) + r ^ 2 * ‖F₁ ξ‖ := by
        nlinarith [mul_nonneg (sq_nonneg r) (norm_nonneg (F₀ ξ)),
          mul_nonneg (sq_nonneg r) (norm_nonneg (F₁ ξ))]

/-- `H²(ℝⁿ)`-valued solution flow for the linear homogeneous strongly damped wave equation. -/
def strongHomFlow (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n) (t : ℝ) : H2Space n :=
  (exists_strongHomFlow_val n β u₀ u₁ t).choose

/-- `H²(ℝⁿ)`-valued velocity of `strongHomFlow`. -/
def strongHomVel (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n) (t : ℝ) : H2Space n :=
  (exists_strongHomVel_val n β u₀ u₁ t).choose

/-- `h2ToL2L` of `strongHomFlow` agrees with `h1ValueL` of `homFlow`. -/
theorem h2ToL2L_strongHomFlow (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n) (t : ℝ) :
    h2ToL2L n (strongHomFlow n β u₀ u₁ t) =
      h1ValueL n (homFlow n β t 0 (h2ToH1L n u₀, h2ToL2L n u₁)) :=
  (exists_strongHomFlow_val n β u₀ u₁ t).choose_spec

/-- `h2ToL2L` of `strongHomVel` agrees with `homVel`. -/
theorem h2ToL2L_strongHomVel (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n) (t : ℝ) :
    h2ToL2L n (strongHomVel n β u₀ u₁ t) =
      homVel n β t 0 (h2ToH1L n u₀, h2ToL2L n u₁) :=
  (exists_strongHomVel_val n β u₀ u₁ t).choose_spec

private lemma homFlow_max_zero_eq (n : ℕ) (β t : ℝ) (v : H1Space n × L2Space n) :
    homFlow n β (max t 0) 0 v = homFlow n β t 0 v := by
  apply h1ValueL_injective n; apply toComplexL2_injective n
  apply (Lp.fourierTransformₗᵢ (Space n) ℂ).injective; apply Lp.ext
  filter_upwards [fourier_homFlow_zero β (max t 0) v, fourier_homFlow_zero β t v] with ξ h1 h2
  have h1' : (𝓕 (toComplexL2 n (h1ValueL n (homFlow n β (max t 0) 0 v))) : L2Spaceℂ n) ξ = _ :=
    h1
  have h2' : (𝓕 (toComplexL2 n (h1ValueL n (homFlow n β t 0 v))) : L2Spaceℂ n) ξ = _ := h2
  change (𝓕 (toComplexL2 n (h1ValueL n (homFlow n β (max t 0) 0 v))) : L2Spaceℂ n) ξ =
    (𝓕 (toComplexL2 n (h1ValueL n (homFlow n β t 0 v))) : L2Spaceℂ n) ξ
  rw [h1', h2', max_eq_left (le_max_right t 0)]

/-- Compatibility of `strongHomFlow` with the `H¹` propagator `homFlow`. -/
theorem h2ToH1L_strongHomFlow (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n) (t : ℝ) :
    h2ToH1L n (strongHomFlow n β u₀ u₁ t) =
      homFlow n β (max t 0) 0 (h2ToH1L n u₀, h2ToL2L n u₁) := by
  apply h1ValueL_injective n; rw [← h2ToL2L_apply, h2ToL2L_strongHomFlow, homFlow_max_zero_eq]

/-- Compatibility of `strongHomVel` with `homVel` at `max t 0`. -/
theorem h2ToL2L_strongHomVel_max (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n) (t : ℝ) :
    h2ToL2L n (strongHomVel n β u₀ u₁ t) =
      homVel n β (max t 0) 0 (h2ToH1L n u₀, h2ToL2L n u₁) := by
  rw [h2ToL2L_strongHomVel]
  apply toComplexL2_injective n
  apply (Lp.fourierTransformₗᵢ (Space n) ℂ).injective; apply Lp.ext
  filter_upwards [fourier_homVel_zero β t (h2ToH1L n u₀, h2ToL2L n u₁),
    fourier_homVel_zero β (max t 0) (h2ToH1L n u₀, h2ToL2L n u₁)] with ξ h1 h2
  have h1' : (𝓕 (toComplexL2 n (homVel n β t 0 (h2ToH1L n u₀, h2ToL2L n u₁))) :
      L2Spaceℂ n) ξ = _ := h1
  have h2' : (𝓕 (toComplexL2 n (homVel n β (max t 0) 0 (h2ToH1L n u₀, h2ToL2L n u₁))) :
      L2Spaceℂ n) ξ = _ := h2
  change (𝓕 (toComplexL2 n (homVel n β t 0 (h2ToH1L n u₀, h2ToL2L n u₁))) : L2Spaceℂ n) ξ =
    (𝓕 (toComplexL2 n (homVel n β (max t 0) 0 (h2ToH1L n u₀, h2ToL2L n u₁))) : L2Spaceℂ n) ξ
  rw [h1', h2', max_eq_left (le_max_right t 0)]

/-- At `t = 0`, `strongHomFlow` takes the initial displacement `u₀`. -/
@[simp]
theorem strongHomFlow_zero (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n) :
    strongHomFlow n β u₀ u₁ 0 = u₀ := by
  apply h2ToH1L_injective n; rw [h2ToH1L_strongHomFlow, max_self, homFlow_self]

/-- At `t = 0`, `strongHomVel` takes the initial velocity `u₁`. -/
@[simp]
theorem strongHomVel_zero (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n) :
    strongHomVel n β u₀ u₁ 0 = u₁ := by
  apply h2ToL2L_injective n; rw [h2ToL2L_strongHomVel, homVel_self]

private lemma fourier_weakLaplacianL_strongHomFlow (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (⇑(𝓕 (toComplexL2 n (weakLaplacianL n (strongHomFlow n β u₀ u₁ τ))) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ (odeEntry00 β (2 * π * ‖ξ‖) τ 0 : ℂ) *
          (𝓕 (toComplexL2 n (weakLaplacianL n u₀)) : L2Spaceℂ n) ξ +
        (odeEntry01 β (2 * π * ‖ξ‖) τ 0 : ℂ) *
          (𝓕 (toComplexL2 n (weakLaplacianL n u₁)) : L2Spaceℂ n) ξ := by
  filter_upwards [fourier_ofReal_weakLaplacianL (strongHomFlow n β u₀ u₁ τ),
    fourier_homFlow_eq_of_nonneg β le_rfl hτ (h2ToH1L n u₀, h2ToL2L n u₁),
    fourier_ofReal_weakLaplacianL u₀, fourier_ofReal_weakLaplacianL u₁] with ξ h1 h2 h3 h4
  rw [h1, h2ToL2L_strongHomFlow, h2, ← h2ToL2L_apply u₀, h3, h4]; push_cast; ring

private lemma fourier_weakLaplacianL_strongHomVel (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (⇑(𝓕 (toComplexL2 n (weakLaplacianL n (strongHomVel n β u₀ u₁ τ))) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ (odeEntry10 β (2 * π * ‖ξ‖) τ 0 : ℂ) *
          (𝓕 (toComplexL2 n (weakLaplacianL n u₀)) : L2Spaceℂ n) ξ +
        (odeEntry11 β (2 * π * ‖ξ‖) τ 0 : ℂ) *
          (𝓕 (toComplexL2 n (weakLaplacianL n u₁)) : L2Spaceℂ n) ξ := by
  filter_upwards [fourier_ofReal_weakLaplacianL (strongHomVel n β u₀ u₁ τ),
    fourier_homVel_eq_of_nonneg β le_rfl hτ (h2ToH1L n u₀, h2ToL2L n u₁),
    fourier_ofReal_weakLaplacianL u₀, fourier_ofReal_weakLaplacianL u₁] with ξ h1 h2 h3 h4
  rw [h1, h2ToL2L_strongHomVel, h2, ← h2ToL2L_apply u₀, h3, h4]; push_cast; ring

private lemma fourier_l2_dt_strongHomVel (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n)
    {t : ℝ} (ht : 0 ≤ t) :
    (⇑(𝓕 (toComplexL2 n (weakLaplacianL n (strongHomFlow n β u₀ u₁ t) +
        (1 + t) ^ (-β) • weakLaplacianL n (strongHomVel n β u₀ u₁ t))) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦
        ((-(2 * π * ‖ξ‖) ^ 2 * odeEntry00 β (2 * π * ‖ξ‖) t 0 -
            (2 * π * ‖ξ‖) ^ 2 * dampingCoeff β t * odeEntry10 β (2 * π * ‖ξ‖) t 0 : ℝ) : ℂ) *
          (𝓕 (toComplexL2 n (h2ToL2L n u₀)) : L2Spaceℂ n) ξ +
        ((-(2 * π * ‖ξ‖) ^ 2 * odeEntry01 β (2 * π * ‖ξ‖) t 0 -
            (2 * π * ‖ξ‖) ^ 2 * dampingCoeff β t * odeEntry11 β (2 * π * ‖ξ‖) t 0 : ℝ) : ℂ) *
          (𝓕 (toComplexL2 n (h2ToL2L n u₁)) : L2Spaceℂ n) ξ := by
  have hsum :
      (𝓕 (toComplexL2 n (weakLaplacianL n (strongHomFlow n β u₀ u₁ t) +
          (1 + t) ^ (-β) • weakLaplacianL n (strongHomVel n β u₀ u₁ t))) : L2Spaceℂ n) =
        (𝓕 (toComplexL2 n (weakLaplacianL n (strongHomFlow n β u₀ u₁ t))) : L2Spaceℂ n) +
          (1 + t) ^ (-β) •
            (𝓕 (toComplexL2 n (weakLaplacianL n (strongHomVel n β u₀ u₁ t))) : L2Spaceℂ n) := by
    rw [(toComplexL2 n).map_add, (toComplexL2 n).map_smul, fourier_l2_add, fourier_l2_smul]
  filter_upwards [Lp.ext_iff.mp hsum,
    Lp.coeFn_add (𝓕 (toComplexL2 n (weakLaplacianL n (strongHomFlow n β u₀ u₁ t))) : L2Spaceℂ n)
      ((1 + t) ^ (-β) •
        (𝓕 (toComplexL2 n (weakLaplacianL n (strongHomVel n β u₀ u₁ t))) : L2Spaceℂ n)),
    Lp.coeFn_smul ((1 + t) ^ (-β))
      (𝓕 (toComplexL2 n (weakLaplacianL n (strongHomVel n β u₀ u₁ t))) : L2Spaceℂ n),
    fourier_ofReal_weakLaplacianL (strongHomFlow n β u₀ u₁ t),
    fourier_ofReal_weakLaplacianL (strongHomVel n β u₀ u₁ t),
    fourier_homFlow_eq_of_nonneg β le_rfl ht (h2ToH1L n u₀, h2ToL2L n u₁),
    fourier_homVel_eq_of_nonneg β le_rfl ht (h2ToH1L n u₀, h2ToL2L n u₁)] with
    ξ h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h2ToL2L_strongHomFlow,
    h2ToL2L_strongHomVel, h6, h7, ← h2ToL2L_apply u₀, Complex.real_smul,
    dampingCoeff_eq_of_nonneg β ht]
  push_cast; ring

private lemma abs_slope_sub_le {a b : ℝ → ℝ} {t u B : ℝ}
    (ht : 0 ≤ t) (hu : u ∈ Icc 0 (t + 1)) (hne : u ≠ t)
    (ha : ∀ τ ∈ Icc 0 (t + 1), HasDerivAt a (b τ) τ)
    (hb : ∀ τ ∈ Icc 0 (t + 1), |b τ| ≤ B) :
    |(u - t)⁻¹ * (a u - a t) - b t| ≤ 2 * B := by
  have hdiff : |a u - a t| ≤ B * |u - t| :=
    (convex_Icc 0 (t + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ρ hρ ↦ (ha ρ hρ).hasDerivWithinAt)
      (fun ρ hρ ↦ by simpa only [Real.norm_eq_abs] using hb ρ hρ) ⟨ht, by linarith⟩ hu
  have hne' : |u - t| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hslope : |(u - t)⁻¹ * (a u - a t)| ≤ B := by
    rw [abs_mul, abs_inv]
    calc |u - t|⁻¹ * |a u - a t| ≤ |u - t|⁻¹ * (B * |u - t|) :=
        mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = B := by field_simp [hne']
  calc |(u - t)⁻¹ * (a u - a t) - b t| ≤ |(u - t)⁻¹ * (a u - a t)| + |b t| := abs_sub _ _
    _ ≤ B + B := add_le_add hslope (hb t ⟨ht, by linarith⟩)
    _ = 2 * B := by ring

private lemma norm_sq_add_le_eight {c₁ c₂ B₁ B₂ : ℝ} {z₁ z₂ : ℂ}
    (hc₁ : |c₁| ≤ 2 * B₁) (hc₂ : |c₂| ≤ 2 * B₂) :
    ‖(c₁ : ℂ) * z₁ + (c₂ : ℂ) * z₂‖ ^ 2 ≤ 8 * ((B₁ * ‖z₁‖) ^ 2 + (B₂ * ‖z₂‖) ^ 2) := by
  have htri : ‖(c₁ : ℂ) * z₁ + (c₂ : ℂ) * z₂‖ ≤ 2 * (B₁ * ‖z₁‖) + 2 * (B₂ * ‖z₂‖) :=
    (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hc₁ (norm_nonneg _))
      (by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hc₂ (norm_nonneg _)))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (2 * (B₁ * ‖z₁‖) - 2 * (B₂ * ‖z₂‖))]

private lemma hasDerivWithinAt_l2_of_fourier {t : ℝ} (ht : 0 ≤ t)
    {w : ℝ → L2Space n} {w' : L2Space n}
    (a₁ a₂ b₁ b₂ : ℝ → ℝ → ℝ) (f₁ f₂ : L2Space n) (B₁ B₂ : ℝ → ℝ)
    (hw : ∀ τ, 0 ≤ τ → (⇑(𝓕 (toComplexL2 n (w τ)) : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ (a₁ τ (2 * π * ‖ξ‖) : ℂ) * (𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ +
        (a₂ τ (2 * π * ‖ξ‖) : ℂ) * (𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ)
    (hw' : (⇑(𝓕 (toComplexL2 n w') : L2Spaceℂ n)) =ᵐ[volume]
      fun ξ ↦ (b₁ t (2 * π * ‖ξ‖) : ℂ) * (𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ +
        (b₂ t (2 * π * ‖ξ‖) : ℂ) * (𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ)
    (ha₁ : ∀ r, 0 ≤ r → ∀ τ ∈ Icc 0 (t + 1), HasDerivAt (fun ρ ↦ a₁ ρ r) (b₁ τ r) τ)
    (ha₂ : ∀ r, 0 ≤ r → ∀ τ ∈ Icc 0 (t + 1), HasDerivAt (fun ρ ↦ a₂ ρ r) (b₂ τ r) τ)
    (hb₁ : ∀ r, 0 ≤ r → ∀ τ ∈ Icc 0 (t + 1), |b₁ τ r| ≤ B₁ r)
    (hb₂ : ∀ r, 0 ≤ r → ∀ τ ∈ Icc 0 (t + 1), |b₂ τ r| ≤ B₂ r)
    (hM₁ : MemLp (fun ξ : Space n ↦
      B₁ (2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ‖) 2 (volume : Measure (Space n)))
    (hM₂ : MemLp (fun ξ : Space n ↦
      B₂ (2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ‖) 2 (volume : Measure (Space n))) :
    HasDerivWithinAt w w' (Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  suffices h_sq : Tendsto (fun τ ↦ ‖slope w t τ - w'‖ ^ 2) (𝓝[Ici 0 \ {t}] t) (𝓝 0) by
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp h_sq
  refine tendsto_iff_seq_tendsto.2 fun seq hseq ↦ ?_
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((hseq.eventually eventually_mem_nhdsWithin).and
    ((tendsto_nhdsWithin_iff.mp hseq).1.eventually (Iio_mem_nhds (lt_add_one t))))
  rw [← tendsto_add_atTop_iff_nat K₀]
  let u : ℕ → ℝ := fun k ↦ seq (k + K₀)
  have hu_mem (k : ℕ) : u k ∈ Icc 0 (t + 1) :=
    ⟨(hK₀ (k + K₀) (Nat.le_add_left _ _)).1.1, (hK₀ (k + K₀) (Nat.le_add_left _ _)).2.le⟩
  have hu_ne (k : ℕ) : u k ≠ t := (hK₀ (k + K₀) (Nat.le_add_left _ _)).1.2
  have hu_tend : Tendsto u atTop (𝓝[{t}ᶜ] t) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((tendsto_nhdsWithin_iff.mp hseq).1.comp (tendsto_add_atTop_nat K₀)),
        .of_forall fun k ↦ hu_ne k⟩
  have hint_eq : (fun k : ℕ ↦ ‖slope w t (u k) - w'‖ ^ 2) = fun k ↦
      ∫ ξ : Space n, ‖(𝓕 (toComplexL2 n (slope w t (u k) - w')) : L2Spaceℂ n) ξ‖ ^ 2 :=
    funext fun k ↦ by
      rw [← toComplexL2_norm, ← Lp.norm_fourier_eq, ← Lp.integral_norm_sq_eq_norm_sq]
  dsimp only [Function.comp_def]; rw [hint_eq]
  let F : ℕ → Space n → ℝ := fun k ξ ↦
    ‖(𝓕 (toComplexL2 n (slope w t (u k) - w')) : L2Spaceℂ n) ξ‖ ^ 2
  let bound : Space n → ℝ := fun ξ ↦ 8 *
    ((B₁ (2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ‖) ^ 2 +
      (B₂ (2 * π * ‖ξ‖) * ‖(𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ‖) ^ 2)
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) volume :=
    ((Lp.memLp _).integrable_norm_pow two_ne_zero).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (hM₁.integrable_sq.add hM₂.integrable_sq).const_mul 8
  have h_ae : ∀ᵐ ξ ∂(volume : Measure (Space n)), ∀ k : ℕ,
      (𝓕 (toComplexL2 n (slope w t (u k) - w')) : L2Spaceℂ n) ξ =
        (((u k - t)⁻¹ * (a₁ (u k) (2 * π * ‖ξ‖) - a₁ t (2 * π * ‖ξ‖)) -
            b₁ t (2 * π * ‖ξ‖) : ℝ) : ℂ) * (𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ +
          (((u k - t)⁻¹ * (a₂ (u k) (2 * π * ‖ξ‖) - a₂ t (2 * π * ‖ξ‖)) -
            b₂ t (2 * π * ‖ξ‖) : ℝ) : ℂ) * (𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ := by
    rw [ae_all_iff]; intro k
    have hL :
        (𝓕 (toComplexL2 n (slope w t (u k) - w')) : L2Spaceℂ n) =
          (u k - t)⁻¹ • ((𝓕 (toComplexL2 n (w (u k))) : L2Spaceℂ n) -
            (𝓕 (toComplexL2 n (w t)) : L2Spaceℂ n)) - (𝓕 (toComplexL2 n w') : L2Spaceℂ n) := by
      rw [slope_def_module, (toComplexL2 n).map_sub, (toComplexL2 n).map_smul,
        (toComplexL2 n).map_sub, fourier_l2_sub, fourier_l2_smul, fourier_l2_sub]
    filter_upwards [Lp.ext_iff.mp hL,
      Lp.coeFn_sub ((u k - t)⁻¹ • ((𝓕 (toComplexL2 n (w (u k))) : L2Spaceℂ n) -
        (𝓕 (toComplexL2 n (w t)) : L2Spaceℂ n))) (𝓕 (toComplexL2 n w') : L2Spaceℂ n),
      Lp.coeFn_smul (u k - t)⁻¹ ((𝓕 (toComplexL2 n (w (u k))) : L2Spaceℂ n) -
        (𝓕 (toComplexL2 n (w t)) : L2Spaceℂ n)),
      Lp.coeFn_sub (𝓕 (toComplexL2 n (w (u k))) : L2Spaceℂ n)
        (𝓕 (toComplexL2 n (w t)) : L2Spaceℂ n),
      hw (u k) (hu_mem k).1, hw t ht, hw'] with ξ g1 g2 g3 g4 g5 g6 g7
    rw [g1, g2, Pi.sub_apply, g3, Pi.smul_apply, g4, Pi.sub_apply, g5, g6, g7,
      Complex.real_smul]; push_cast; ring
  have hF_bound (k : ℕ) : ∀ᵐ ξ ∂(volume : Measure (Space n)), ‖F k ξ‖ ≤ bound ξ := by
    filter_upwards [h_ae] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [F, bound]; rw [hξ k]
    set r := 2 * π * ‖ξ‖
    exact norm_sq_add_le_eight
      (abs_slope_sub_le ht (hu_mem k) (hu_ne k) (ha₁ r (by positivity)) (hb₁ r (by positivity)))
      (abs_slope_sub_le ht (hu_mem k) (hu_ne k) (ha₂ r (by positivity)) (hb₂ r (by positivity)))
  have hF_lim : ∀ᵐ ξ ∂(volume : Measure (Space n)), Tendsto (fun k ↦ F k ξ) atTop (𝓝 0) := by
    filter_upwards [h_ae] with ξ hξ
    have hFeq : (fun k ↦ F k ξ) = fun k ↦
        ‖(((u k - t)⁻¹ * (a₁ (u k) (2 * π * ‖ξ‖) - a₁ t (2 * π * ‖ξ‖)) -
              b₁ t (2 * π * ‖ξ‖) : ℝ) : ℂ) * (𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ +
            (((u k - t)⁻¹ * (a₂ (u k) (2 * π * ‖ξ‖) - a₂ t (2 * π * ‖ξ‖)) -
              b₂ t (2 * π * ‖ξ‖) : ℝ) : ℂ) * (𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ‖ ^ 2 :=
      funext fun k ↦ by dsimp only [F]; rw [hξ k]
    rw [hFeq]; set r := 2 * π * ‖ξ‖
    have hlim (a b : ℝ → ℝ → ℝ) (ha : HasDerivAt (fun ρ ↦ a ρ r) (b t r) t) :
        Tendsto (fun k ↦ (u k - t)⁻¹ * (a (u k) r - a t r) - b t r) atTop (𝓝 0) := by
      simpa only [Function.comp_def, slope_def_field, div_eq_inv_mul, sub_self] using
        ((hasDerivAt_iff_tendsto_slope.mp ha).comp hu_tend).sub_const (b t r)
    have hsum := ((Complex.continuous_ofReal.tendsto 0).comp (hlim a₁ b₁
        (ha₁ r (by positivity) t ⟨ht, le_add_of_nonneg_right zero_le_one⟩)) |>.mul_const
        ((𝓕 (toComplexL2 n f₁) : L2Spaceℂ n) ξ)).add
      ((Complex.continuous_ofReal.tendsto 0).comp (hlim a₂ b₂
        (ha₂ r (by positivity) t ⟨ht, le_add_of_nonneg_right zero_le_one⟩)) |>.mul_const
        ((𝓕 (toComplexL2 n f₂) : L2Spaceℂ n) ξ))
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul, add_zero, norm_zero,
      zero_pow two_ne_zero] using (hsum.norm).pow 2
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim

private lemma rpow_le_max_one {x T γ : ℝ} (hx0 : 0 ≤ x) (hxT : x ≤ T) :
    (1 + x) ^ γ ≤ max 1 ((1 + T) ^ γ) := by
  rcases le_total 0 γ with hγ | hγ
  · exact le_max_of_le_right (Real.rpow_le_rpow (by linarith) (by linarith) hγ)
  · exact le_max_of_le_left (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hγ)

private lemma hasDerivWithinAt_weakLaplacianL_strongHomFlow (n : ℕ) (β : ℝ)
    (u₀ u₁ : H2Space n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ weakLaplacianL n (strongHomFlow n β u₀ u₁ τ))
      (weakLaplacianL n (strongHomVel n β u₀ u₁ t)) (Ici 0) t := by
  let K : ℝ := max 1 ((1 + (t + 1)) ^ β)
  refine hasDerivWithinAt_l2_of_fourier ht
    (fun τ r ↦ odeEntry00 β r τ 0) (fun τ r ↦ odeEntry01 β r τ 0)
    (fun τ r ↦ odeEntry10 β r τ 0) (fun τ r ↦ odeEntry11 β r τ 0)
    (weakLaplacianL n u₀) (weakLaplacianL n u₁) (fun _ ↦ K) (fun _ ↦ 1)
    (fun _ hτ ↦ fourier_weakLaplacianL_strongHomFlow n β u₀ u₁ hτ)
    (fourier_weakLaplacianL_strongHomVel n β u₀ u₁ ht)
    (fun r _ τ _ ↦ hasDerivAt_odeEntry00 β r 0 τ) (fun r _ τ _ ↦ hasDerivAt_odeEntry01 β r 0 τ)
    (fun r _ τ hτ ↦ by
      have h := abs_odeEntry10_le_max β r le_rfl hτ.1
      rw [show (1 + (0 : ℝ)) ^ β = 1 by simp] at h
      exact h.trans (max_le (le_max_left _ _) (rpow_le_max_one hτ.1 hτ.2)))
    (fun r _ τ hτ ↦ abs_odeEntry11_le_one β r le_rfl hτ.1)
    ((Lp.memLp (𝓕 (toComplexL2 n (weakLaplacianL n u₀)) : L2Spaceℂ n)).norm.const_mul K)
    ((Lp.memLp (𝓕 (toComplexL2 n (weakLaplacianL n u₁)) : L2Spaceℂ n)).norm.ae_eq
      (.of_forall fun _ ↦ by simp only [one_mul]))

private lemma tendsto_norm_sq_h2Space_of_components {α : Type*} {l : Filter α} {f : α → H2Space n}
    (hl2 : Tendsto (fun x ↦ ‖h2ToL2L n (f x)‖ ^ 2) l (𝓝 0))
    (hlap : Tendsto (fun x ↦ ‖weakLaplacianL n (f x)‖ ^ 2) l (𝓝 0)) :
    Tendsto (fun x ↦ ‖f x‖) l (𝓝 0) := by
  suffices h_sq : Tendsto (fun x ↦ ‖f x‖ ^ 2) l (𝓝 0) by
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp h_sq
  have hsum : Tendsto (fun x ↦ 2 * (‖h2ToL2L n (f x)‖ ^ 2 + ‖weakLaplacianL n (f x)‖ ^ 2))
      l (𝓝 0) := by simpa only [add_zero, mul_zero] using (hl2.add hlap).const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ sq_nonneg _) (fun x ↦ norm_sq_h2Space_le (f x))

/-- Time differentiability of `strongHomFlow` in `H²(ℝⁿ)` on `[0, ∞)`. -/
theorem hasDerivWithinAt_strongHomFlow (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (strongHomFlow n β u₀ u₁) (strongHomVel n β u₀ u₁ t) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_norm_sq_h2Space_of_components ?_ ?_
  · have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivWithinAt_h1ValueL_homFlow n β (h2ToH1L n u₀, h2ToL2L n u₁) le_rfl ht))).pow 2
    have heq_f : (fun ρ ↦ h2ToL2L n (strongHomFlow n β u₀ u₁ ρ)) =
        (fun ρ ↦ h1ValueL n (homFlow n β ρ 0 (h2ToH1L n u₀, h2ToL2L n u₁))) :=
      funext fun ρ ↦ h2ToL2L_strongHomFlow n β u₀ u₁ ρ
    have h0' : Tendsto (fun τ ↦ ‖slope (fun ρ ↦ h2ToL2L n (strongHomFlow n β u₀ u₁ ρ)) t τ -
        h2ToL2L n (strongHomVel n β u₀ u₁ t)‖ ^ 2) (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
      rw [heq_f, h2ToL2L_strongHomVel]; simpa only [zero_pow two_ne_zero] using h0
    refine h0'.congr fun τ ↦ ?_
    simp only [slope_def_module, (h2ToL2L n).map_sub, (h2ToL2L n).map_smul]
  · have h0' := (tendsto_iff_norm_sub_tendsto_zero.mp (hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivWithinAt_weakLaplacianL_strongHomFlow n β u₀ u₁ ht))).pow 2
    simp only [zero_pow two_ne_zero] at h0'
    refine h0'.congr fun τ ↦ ?_
    simp only [slope_def_module, (weakLaplacianL n).map_sub, (weakLaplacianL n).map_smul]

private lemma continuous_odeEntry10_freq (β t : ℝ) :
    Continuous (fun r ↦ odeEntry10 β r (max t 0) 0) :=
  (continuous_odeEntry10_uncurry β).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (max t 0, (0 : ℝ))))

private lemma continuous_odeEntry11_freq (β t : ℝ) :
    Continuous (fun r ↦ odeEntry11 β r (max t 0) 0) :=
  (continuous_odeEntry11_uncurry β).comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (max t 0, (0 : ℝ))))

/-- Continuity of `t ↦ strongHomVel n β u₀ u₁ t` in `H²(ℝⁿ)` on `[0, ∞)`. -/
theorem continuousOn_strongHomVel (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n) :
    ContinuousOn (strongHomVel n β u₀ u₁) (Ici 0) := by
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_norm_sq_h2Space_of_components ?_ ?_
  · have hc : Continuous (fun t ↦ h2ToL2L n (strongHomVel n β u₀ u₁ t)) := by
      have heq : (fun t ↦ h2ToL2L n (strongHomVel n β u₀ u₁ t)) =
          fun t ↦ homVel n β t 0 (h2ToH1L n u₀, h2ToL2L n u₁) :=
        funext fun t ↦ h2ToL2L_strongHomVel n β u₀ u₁ t
      rw [heq]
      exact (continuous_homVel_uncurry n β (h2ToH1L n u₀, h2ToL2L n u₁)).comp
        (continuous_id.prodMk continuous_const)
    simpa only [(h2ToL2L n).map_sub, sub_self, norm_zero, zero_pow two_ne_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp hc.continuousWithinAt.tendsto).pow 2)
  · have hlap_cont :
        ContinuousOn (fun t ↦ weakLaplacianL n (strongHomVel n β u₀ u₁ t)) (Ici 0) := by
      intro τ₀ hτ₀
      let hm10 := fun τ : ℝ ↦ memLp_radial_top (n := n) (continuous_odeEntry10_freq β τ)
        (fun r _ ↦ abs_odeEntry10_le_max β r le_rfl (le_max_right τ 0))
      let he10 (τ : ℝ) : (fun ξ : Space n ↦ odeEntry10 β (2 * π * ‖-ξ‖) (max τ 0) 0) =ᵐ[volume]
          fun ξ : Space n ↦ odeEntry10 β (2 * π * ‖ξ‖) (max τ 0) 0 :=
        .of_forall fun ξ ↦ by simp only [norm_neg]
      let hm11 := fun τ : ℝ ↦ memLp_radial_top (n := n) (continuous_odeEntry11_freq β τ)
        (fun r _ ↦ abs_odeEntry11_le_one β r le_rfl (le_max_right τ 0))
      let he11 (τ : ℝ) : (fun ξ : Space n ↦ odeEntry11 β (2 * π * ‖-ξ‖) (max τ 0) 0) =ᵐ[volume]
          fun ξ : Space n ↦ odeEntry11 β (2 * π * ‖ξ‖) (max τ 0) 0 :=
        .of_forall fun ξ ↦ by simp only [norm_neg]
      have heq_on : ∀ τ ∈ Ici (0 : ℝ), weakLaplacianL n (strongHomVel n β u₀ u₁ τ) =
          realEvenMultiplier n (hm10 τ) (he10 τ) (weakLaplacianL n u₀) +
          realEvenMultiplier n (hm11 τ) (he11 τ) (weakLaplacianL n u₁) := by
        intro τ hτ
        apply toComplexL2_injective n; apply (Lp.fourierTransformₗᵢ (Space n) ℂ).injective
        apply Lp.ext
        let M₀ := realEvenMultiplier n (hm10 τ) (he10 τ) (weakLaplacianL n u₀)
        let M₁ := realEvenMultiplier n (hm11 τ) (he11 τ) (weakLaplacianL n u₁)
        have hF : (𝓕 (toComplexL2 n (M₀ + M₁)) : L2Spaceℂ n) =
            (𝓕 (toComplexL2 n M₀) : L2Spaceℂ n) + (𝓕 (toComplexL2 n M₁) : L2Spaceℂ n) := by
          rw [(toComplexL2 n).map_add, fourier_l2_add]
        filter_upwards [fourier_weakLaplacianL_strongHomVel n β u₀ u₁ hτ, Lp.ext_iff.mp hF,
          Lp.coeFn_add (𝓕 (toComplexL2 n M₀) : L2Spaceℂ n) (𝓕 (toComplexL2 n M₁) : L2Spaceℂ n),
          fourier_toComplexL2_realEvenMultiplier (hm10 τ) (he10 τ) (weakLaplacianL n u₀),
          fourier_toComplexL2_realEvenMultiplier (hm11 τ) (he11 τ) (weakLaplacianL n u₁)] with
          ξ g1 g2 g3 g4 g5
        change (𝓕 (toComplexL2 n (weakLaplacianL n (strongHomVel n β u₀ u₁ τ))) : L2Spaceℂ n) ξ =
          (𝓕 (toComplexL2 n (M₀ + M₁)) : L2Spaceℂ n) ξ
        rw [g1, g2, g3, Pi.add_apply, g4, g5, max_eq_left hτ]
      have hbd1 : ∀ᶠ τ in 𝓝 τ₀, ∀ᵐ ξ ∂(volume : Measure (Space n)),
          |odeEntry10 β (2 * π * ‖ξ‖) (max τ 0) 0| ≤ max 1 ((1 + (|τ₀| + 1)) ^ β) := by
        filter_upwards [Icc_mem_nhds (by linarith : τ₀ - 1 < τ₀) (by linarith : τ₀ < τ₀ + 1)]
          with τ hτ
        refine .of_forall fun ξ ↦ ?_
        have hτ_le : max τ 0 ≤ |τ₀| + 1 :=
          max_le (by linarith [le_abs_self τ₀, hτ.2]) (by positivity)
        have h := abs_odeEntry10_le_max β (2 * π * ‖ξ‖) le_rfl (le_max_right τ 0)
        rw [show (1 + (0 : ℝ)) ^ β = 1 by simp] at h
        exact h.trans (max_le (le_max_left _ _) (rpow_le_max_one (le_max_right τ 0) hτ_le))
      have ht1 := tendsto_realEvenMultiplier_apply hm10 he10 (hm10 τ₀) (he10 τ₀)
        (le_max_of_le_left zero_le_one) hbd1
        (.of_forall fun ξ ↦ ((continuous_odeEntry10_uncurry β).comp
          ((continuous_const : Continuous fun _ : ℝ ↦ 2 * π * ‖ξ‖).prodMk
            ((continuous_id.max continuous_const).prodMk continuous_const))).continuousAt)
        (weakLaplacianL n u₀)
      have ht2 := tendsto_realEvenMultiplier_apply hm11 he11 (hm11 τ₀) (he11 τ₀)
        zero_le_one (.of_forall fun τ ↦ .of_forall fun ξ ↦
          abs_odeEntry11_le_one β (2 * π * ‖ξ‖) le_rfl (le_max_right τ 0))
        (.of_forall fun ξ ↦ ((continuous_odeEntry11_uncurry β).comp
          ((continuous_const : Continuous fun _ : ℝ ↦ 2 * π * ‖ξ‖).prodMk
            ((continuous_id.max continuous_const).prodMk continuous_const))).continuousAt)
        (weakLaplacianL n u₁)
      rw [ContinuousWithinAt, heq_on τ₀ hτ₀]
      exact ((ht1.add ht2).mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [eventually_mem_nhdsWithin] with τ hτ; exact (heq_on τ hτ).symm)
    simpa only [(weakLaplacianL n).map_sub, sub_self, norm_zero, zero_pow two_ne_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp (hlap_cont t₀ ht₀).tendsto).pow 2)

/-- `C¹([0, ∞); H²(ℝⁿ))` regularity of `strongHomFlow`. -/
theorem contDiffOn_strongHomFlow (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n) :
    ContDiffOn ℝ 1 (strongHomFlow n β u₀ u₁) (Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun t ht ↦ (hasDerivWithinAt_strongHomFlow n β u₀ u₁ ht).differentiableWithinAt, ?_⟩
  exact (continuousOn_strongHomVel n β u₀ u₁).congr fun t ht ↦
    (hasDerivWithinAt_strongHomFlow n β u₀ u₁ ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Second time derivative of `t ↦ h2ToL2L n (strongHomFlow n β u₀ u₁ t)` in `L²(ℝⁿ)`. -/
theorem hasDerivWithinAt_h2ToL2L_strongHomVel (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ ↦ h2ToL2L n (strongHomVel n β u₀ u₁ τ))
      (weakLaplacianL n (strongHomFlow n β u₀ u₁ t) +
        (1 + t) ^ (-β) • weakLaplacianL n (strongHomVel n β u₀ u₁ t)) (Ici 0) t := by
  let K : ℝ := max 1 ((1 + (t + 1)) ^ β)
  let D : ℝ := max 1 ((1 + (t + 1)) ^ (-β))
  have hD : 0 ≤ D := le_max_of_le_left zero_le_one
  have hd_le {τ : ℝ} (hτ : τ ∈ Icc 0 (t + 1)) : dampingCoeff β τ ≤ D :=
    (dampingCoeff_eq_of_nonneg β hτ.1).symm ▸ rpow_le_max_one hτ.1 hτ.2
  have htri_bd {r a b c : ℝ} (hτ : 0 ≤ b) :
      |-(r ^ 2) * a - r ^ 2 * b * c| ≤ r ^ 2 * |a| + r ^ 2 * (b * |c|) := by
    refine (abs_sub _ _).trans_eq ?_
    rw [neg_mul, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r),
      abs_of_nonneg hτ, mul_assoc]
  refine hasDerivWithinAt_l2_of_fourier ht
    (fun τ r ↦ odeEntry10 β r τ 0) (fun τ r ↦ odeEntry11 β r τ 0)
    (fun τ r ↦ -(r ^ 2) * odeEntry00 β r τ 0 - r ^ 2 * dampingCoeff β τ * odeEntry10 β r τ 0)
    (fun τ r ↦ -(r ^ 2) * odeEntry01 β r τ 0 - r ^ 2 * dampingCoeff β τ * odeEntry11 β r τ 0)
    (h2ToL2L n u₀) (h2ToL2L n u₁) (fun r ↦ r ^ 2 * (1 + D * K)) (fun r ↦ r + r ^ 2 * D)
    (fun τ hτ ↦ by
      filter_upwards [fourier_homVel_eq_of_nonneg β le_rfl hτ (h2ToH1L n u₀, h2ToL2L n u₁)] with
        ξ hξ
      rw [h2ToL2L_strongHomVel, hξ, ← h2ToL2L_apply u₀])
    (fourier_l2_dt_strongHomVel n β u₀ u₁ ht)
    (fun r _ τ _ ↦ hasDerivAt_odeEntry10 β r 0 τ) (fun r _ τ _ ↦ hasDerivAt_odeEntry11 β r 0 τ)
    (fun r _ τ hτ ↦ by
      have h00 := abs_odeEntry00_le_one β r le_rfl hτ.1
      have h10 : |odeEntry10 β r τ 0| ≤ K := by
        have h := abs_odeEntry10_le_max β r le_rfl hτ.1
        rw [show (1 + (0 : ℝ)) ^ β = 1 by simp] at h
        exact h.trans (max_le (le_max_left _ _) (rpow_le_max_one hτ.1 hτ.2))
      calc |-(r ^ 2) * odeEntry00 β r τ 0 - r ^ 2 * dampingCoeff β τ * odeEntry10 β r τ 0|
          ≤ r ^ 2 * |odeEntry00 β r τ 0| + r ^ 2 * (dampingCoeff β τ * |odeEntry10 β r τ 0|) :=
            htri_bd (dampingCoeff_pos β τ).le
        _ ≤ r ^ 2 * 1 + r ^ 2 * (D * K) := add_le_add (mul_le_mul_of_nonneg_left h00 (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (mul_le_mul (hd_le hτ) h10 (abs_nonneg _) hD) (sq_nonneg _))
        _ = r ^ 2 * (1 + D * K) := by ring)
    (fun r hr τ hτ ↦ by
      have h01 := h2_mul_abs_odeEntry01_le β r hr hτ.1
      have h11 := abs_odeEntry11_le_one β r le_rfl hτ.1
      calc |-(r ^ 2) * odeEntry01 β r τ 0 - r ^ 2 * dampingCoeff β τ * odeEntry11 β r τ 0|
          ≤ r ^ 2 * |odeEntry01 β r τ 0| + r ^ 2 * (dampingCoeff β τ * |odeEntry11 β r τ 0|) :=
            htri_bd (dampingCoeff_pos β τ).le
        _ ≤ r + r ^ 2 * (D * 1) := add_le_add h01
            (mul_le_mul_of_nonneg_left (mul_le_mul (hd_le hτ) h11 (abs_nonneg _) hD) (sq_nonneg _))
        _ = r + r ^ 2 * D := by ring)
    ((memLp_sq_mul_fourier_h2ToL2L u₀).const_mul (1 + D * K) |>.ae_eq (.of_forall fun ξ ↦ by ring))
    (((memLp_mul_fourier_h2ToL2L u₁).add ((memLp_sq_mul_fourier_h2ToL2L u₁).const_mul D)).ae_eq
      (.of_forall fun ξ ↦ by simp only [Pi.add_apply]; ring))

/-- `strongHomFlow` is a strong homogeneous solution on `[0, ∞)`. -/
theorem isStrongHomogeneousSolution_strongHomFlow (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n) :
    IsStrongHomogeneousSolution n β u₀ u₁ (strongHomFlow n β u₀ u₁) := by
  have hC1 := contDiffOn_strongHomFlow n β u₀ u₁
  have hderiv1 : ∀ t ∈ Ici (0 : ℝ),
      derivWithin (fun τ ↦ h2ToL2L n (strongHomFlow n β u₀ u₁ τ)) (Ici 0) t =
        h2ToL2L n (strongHomVel n β u₀ u₁ t) := fun t ht ↦
    ((h2ToL2L n).hasFDerivAt.comp_hasDerivWithinAt t
      (hasDerivWithinAt_strongHomFlow n β u₀ u₁ ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hrhs_cont : ContinuousOn (fun t ↦ weakLaplacianL n (strongHomFlow n β u₀ u₁ t) +
      (1 + t) ^ (-β) • weakLaplacianL n (strongHomVel n β u₀ u₁ t)) (Ici 0) :=
    ((weakLaplacianL n).continuous.comp_continuousOn hC1.continuousOn).add
      (((continuousOn_const.add continuousOn_id).rpow_const fun t (ht : t ∈ Ici 0) ↦
        Or.inl (by dsimp only [Pi.add_apply, id_eq]; linarith [mem_Ici.mp ht])).smul
        ((weakLaplacianL n).continuous.comp_continuousOn (continuousOn_strongHomVel n β u₀ u₁)))
  have hdv_hasDeriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (derivWithin (fun τ ↦ h2ToL2L n (strongHomFlow n β u₀ u₁ τ)) (Ici 0))
        (weakLaplacianL n (strongHomFlow n β u₀ u₁ t) +
          (1 + t) ^ (-β) • weakLaplacianL n (strongHomVel n β u₀ u₁ t)) (Ici 0) t :=
    fun t ht ↦ (hasDerivWithinAt_h2ToL2L_strongHomVel n β u₀ u₁ ht).congr
      (fun τ hτ ↦ hderiv1 τ hτ) (hderiv1 t ht)
  have hdv_C1 : ContDiffOn ℝ 1
      (iteratedDerivWithin 1 (fun τ ↦ h2ToL2L n (strongHomFlow n β u₀ u₁ τ)) (Ici 0)) (Ici 0) := by
    rw [iteratedDerivWithin_one, contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    exact ⟨fun t ht ↦ (hdv_hasDeriv t ht).differentiableWithinAt,
      hrhs_cont.congr fun t ht ↦ (hdv_hasDeriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)⟩
  have hC2 : ContDiffOn ℝ 2 (fun t ↦ h2ToL2L n (strongHomFlow n β u₀ u₁ t)) (Ici 0) :=
    (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin (n := 1)
      (uniqueDiffOn_Ici 0)).mpr ⟨(h2ToL2L n).contDiff.comp_contDiffOn hC1, hdv_C1⟩
  refine ⟨hC1, hC2, strongHomFlow_zero n β u₀ u₁, ?_, fun t ht ↦ ?_⟩
  · rw [(hasDerivWithinAt_strongHomFlow n β u₀ u₁ le_rfl).derivWithin
      (uniqueDiffOn_Ici 0 0 self_mem_Ici), strongHomVel_zero]
  · have hdu : derivWithin (strongHomFlow n β u₀ u₁) (Ici 0) t = strongHomVel n β u₀ u₁ t :=
      (hasDerivWithinAt_strongHomFlow n β u₀ u₁ ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
    have hit2 : iteratedDerivWithin 2 (fun τ ↦ h2ToL2L n (strongHomFlow n β u₀ u₁ τ)) (Ici 0) t =
        weakLaplacianL n (strongHomFlow n β u₀ u₁ t) +
          (1 + t) ^ (-β) • weakLaplacianL n (strongHomVel n β u₀ u₁ t) := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      exact (hdv_hasDeriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
    rw [hit2, hdu]; abel

/-- Global existence, uniqueness, energy decay, and linear `L²` growth for strong solutions of the
linear homogeneous equation `u_{tt} - Δu - (1 + t)^{-β} Δu_t = 0` with initial data
`(u₀, u₁) ∈ (H²(ℝⁿ))²`. -/
theorem existsUnique_strongHomogeneousSolution (n : ℕ) (β : ℝ) (u₀ u₁ : H2Space n) :
    ∃ u : ℝ → H2Space n,
      IsStrongHomogeneousSolution n β u₀ u₁ u ∧
      (∀ v : ℝ → H2Space n, IsStrongHomogeneousSolution n β u₀ u₁ v → Set.EqOn v u (Ici 0)) ∧
      (∀ t, 0 ≤ t →
        ∫ x : Space n,
            (h2ToL2L n (derivWithin u (Ici 0) t) x) ^ 2 +
              ‖h1GradL n (h2ToH1L n (u t)) x‖ ^ 2 ≤
          ∫ x : Space n, (h2ToL2L n u₁ x) ^ 2 + ‖h1GradL n (h2ToH1L n u₀) x‖ ^ 2) ∧
      (∀ T, 0 < T → ∀ t, 0 ≤ t → t ≤ T →
        ‖h2ToL2L n (u t)‖ ≤
          ‖h2ToL2L n u₀‖ + T * √(‖h2ToL2L n u₁‖ ^ 2 + ‖h1GradL n (h2ToH1L n u₀)‖ ^ 2)) :=
  let u := strongHomFlow n β u₀ u₁
  have hu := isStrongHomogeneousSolution_strongHomFlow n β u₀ u₁
  ⟨u, hu, fun _ hv ↦ hv.eq_on hu,
    fun _ ht ↦ integral_energy_le_of_isStrongHomogeneousSolution hu ht,
    fun _ _ _ ht0 htT ↦ norm_h2ToL2L_le_of_isStrongHomogeneousSolution hu ht0 htT⟩

/-! ### Density of `H²(ℝⁿ)` and unique continuous extension to `H¹(ℝⁿ) × L²(ℝⁿ)` -/

/-- `H²(ℝⁿ)` is dense in `H¹(ℝⁿ)` via `h2ToH1L`. -/
theorem denseRange_h2ToH1L (n : ℕ) : DenseRange (h2ToH1L n) := by
  intro v
  refine closure_mono ?_ (denseRange_h1OfTest n v)
  rintro _ ⟨φ, rfl⟩
  exact ⟨h2OfTest n φ, h2ToH1L_h2OfTest φ⟩

/-- `H²(ℝⁿ)` is dense in `L²(ℝⁿ)` via `h2ToL2L`. -/
theorem denseRange_h2ToL2L (n : ℕ) : DenseRange (h2ToL2L n) := by
  let e := (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (topRestrict_eq n)).toContinuousLinearEquiv
  let T := TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure (Space n))) (Omega := ⊤) (p := 2) 0
  have hd_cast : DenseRange (fun φ : 𝓓((⊤ : Opens (Space n)), ℝ) ↦ e (T φ)) :=
    e.toHomeomorph.surjective.denseRange.comp
      (TauCeti.Wkp.denseRange_ofTestFunctionₗ_top ENNReal.ofNat_ne_top 0) e.continuous
  intro f; refine closure_mono ?_ (hd_cast f)
  rintro _ ⟨φ, rfl⟩
  refine ⟨h2OfTest n φ, Lp.ext ?_⟩
  have hval_ae : (T φ : Space n → ℝ)
      =ᵐ[(volume : Measure (Space n)).restrict ((⊤ : Opens (Space n)) : Set (Space n))] φ := by
    have h1 := TauCeti.Wkp.value_ofTestFunctionₗ
      (mu := (volume : Measure (Space n))) (Omega := ⊤) (p := 2) 0 φ
    rw [TauCeti.Wkp.value_zero] at h1; rw [h1]; exact TauCeti.testFunctionLp_apply_ae 2 φ
  have hval_ae' := hval_ae.filter_mono (le_of_eq (congrArg ae (topRestrict_eq n).symm))
  filter_upwards [h2ToL2L_h2OfTest_ae_eq φ, hval_ae'] with x hx₁ hx₂
  have hcast : (e (T φ) : Space n → ℝ) x = (T φ : Space n → ℝ) x := by
    simpa only [e, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) (topRestrict_eq n) _ x
  rw [hx₁, hcast, hx₂]

/-- On `(H²(ℝⁿ))²`, `linearPropagator n β t 0` agrees with
`(strongHomFlow n β u₀ u₁ t, strongHomVel n β u₀ u₁ t)`. -/
theorem linearPropagator_apply_h2 (n : ℕ) (β t : ℝ) (u₀ u₁ : H2Space n) :
    linearPropagator n β t 0 (h2ToH1L n u₀, h2ToL2L n u₁) =
      (h2ToH1L n (strongHomFlow n β u₀ u₁ t), h2ToL2L n (strongHomVel n β u₀ u₁ t)) := by
  refine Prod.ext ?_ ?_
  · rw [linearPropagator_apply_fst, h2ToH1L_strongHomFlow, homFlow_max_zero_eq]
  · rw [linearPropagator_apply_snd, h2ToL2L_strongHomVel]

/-- `linearPropagator n β t 0` is the unique continuous extension of the strong solution operator
`(u₀, u₁) ↦ (h2ToH1L n (strongHomFlow n β u₀ u₁ t), h2ToL2L n (strongHomVel n β u₀ u₁ t))`
from `(H²(ℝⁿ))²` to `H¹(ℝⁿ) × L²(ℝⁿ)`. -/
theorem linearPropagator_eq_of_continuous_extension (n : ℕ) (β t : ℝ)
    (L : (H1Space n × L2Space n) → (H1Space n × L2Space n)) (hL_cont : Continuous L)
    (hL_eq : ∀ u₀ u₁ : H2Space n,
      L (h2ToH1L n u₀, h2ToL2L n u₁) =
        (h2ToH1L n (strongHomFlow n β u₀ u₁ t), h2ToL2L n (strongHomVel n β u₀ u₁ t))) :
    L = linearPropagator n β t 0 := by
  have hd : DenseRange (Prod.map (h2ToH1L n) (h2ToL2L n)) :=
    (denseRange_h2ToH1L n).prodMap (denseRange_h2ToL2L n)
  exact hd.equalizer hL_cont (linearPropagator n β t 0).continuous
    (funext fun ⟨u₀, u₁⟩ ↦ (hL_eq u₀ u₁).trans (linearPropagator_apply_h2 n β t u₀ u₁).symm)

end Papers.arxiv_2111_01433

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Boris Khesin and Hanchun Wang,
"The Golden Ratio and Hydrodynamics", arXiv:2104.02225 (v1),
https://arxiv.org/abs/2104.02225. Original paper copyright (c) 2021 Boris Khesin and
Hanchun Wang, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2104_02225.GoldenRatioCrossRatio
public import Papers.arxiv_2104_02225.HalfPlaneSystem

/-!
# Golden-Ratio Cusp Bifurcations of Two Point Vortices in the Upper Half-Plane

This module formalizes the main bifurcation theorem (``) and regime-transition
analysis of Boris Khesin and Hanchun Wang, *The Golden Ratio and Hydrodynamics*
(`arXiv:2104.02225v1`), under standard Lean axioms. Building on
`Papers.arxiv_2104_02225.GoldenRatioCrossRatio` and `Papers.arxiv_2104_02225.HalfPlaneSystem`,
we prove:

1. **Vortex pair cusp bifurcation (``(i)):** for an upper half-plane vortex pair
   ($\Gamma_1 = \Gamma_2 = 1$, or equal nonzero circulations $\Gamma_1 = \Gamma_2 = \gamma \neq 0$),
   an instantaneous stop of either vortex occurs if and only if the vortices lie on a common
   vertical line $x_1 = x_2$ with dimensionless interaction parameter $W = \phi^{-1} = 1/\phi$,
   and along any global trajectory experiencing a cusp stop, $W = \phi^{-1}$ for all $t \in
   \mathbb{R}$.
2. **Vortex dipole cusp bifurcation (``(ii)):** for an upper half-plane vortex
   dipole ($\Gamma_1 = -\Gamma_2 = 1$, or $\Gamma_1 = -\Gamma_2 = \gamma \neq 0$), an instantaneous
   stop of either vortex occurs if and only if $x_1 = x_2$ and $W = \phi$, and along any global
   trajectory experiencing a cusp stop, $W = \phi$ for all $t \in \mathbb{R}$.
3. **Vertical alignment and golden-ratio mirror cross-ratio (``(iii)):** at the
   moment of cusp bifurcation in both cases, the two vortices lie on the same vertical $x_1 = x_2$
   and the ordered cross-ratio $\mathrm{CR}(z_1, z_2, \overline{z}_2, \overline{z}_1)$ equals the
   golden ratio $\phi$.
4. **Regime sign-change trichotomies and non-vacuity witnesses:** exact sign characterization of
   the vertical-crossing horizontal velocity across $W = \phi^{-1}$ (leap-frogging vs. smooth
   intertwining) and $W = \phi$ (kink/escape vs. laminar passing), global absence of stops when
   $W \neq \phi^{\mp 1}$, and explicit non-degenerate cusp configurations.

## Main declarations

* `Papers.arxiv_2104_02225.IsInstantaneousStop`,
  `Papers.arxiv_2104_02225.IsInstantaneousStopAt`,
  `Papers.arxiv_2104_02225.isInstantaneousStopAt_iff_deriv_eq_zero`: instantaneous stop predicates
  and trajectory derivative equivalence.
* `Papers.arxiv_2104_02225.vortexInteractionParam_pair_eq_inv_goldenRatio_of_isInstantaneousStop`,
  `Papers.arxiv_2104_02225.unnormalizedInteractionParam_pair_eq_inv_goldenRatio_of_stop`,
  `Papers.arxiv_2104_02225.isInstantaneousStop_pair_iff_of_re_eq`,
  `Papers.arxiv_2104_02225.unnormalizedInteractionParam_pair_eq_inv_goldenRatio_of_trajectory`:
  Theorem 3(i) for vortex pairs.
* `Papers.arxiv_2104_02225.vortexInteractionParam_dipole_eq_goldenRatio_of_isInstantaneousStop`,
  `Papers.arxiv_2104_02225.unnormalizedInteractionParam_dipole_eq_goldenRatio_of_stop`,
  `Papers.arxiv_2104_02225.isInstantaneousStop_dipole_iff_of_re_eq`,
  `Papers.arxiv_2104_02225.unnormalizedInteractionParam_dipole_eq_goldenRatio_of_trajectory`:
  Theorem 3(ii) for vortex dipoles.
* `Papers.arxiv_2104_02225.re_eq_and_orderedCrossRatio_eq_goldenRatio_of_pair_stop`,
  `Papers.arxiv_2104_02225.re_eq_and_orderedCrossRatio_eq_goldenRatio_of_dipole_stop`,
  `Papers.arxiv_2104_02225.theorem_3cases`: Theorem 3(iii) and combined main theorem.
* `Papers.arxiv_2104_02225.pair_vertical_crossing_sign_trichotomy`,
  `Papers.arxiv_2104_02225.dipole_vertical_crossing_sign_trichotomy`,
  `Papers.arxiv_2104_02225.no_instantaneousStop_along_pair_trajectory_of_ne_inv_goldenRatio`,
  `Papers.arxiv_2104_02225.no_instantaneousStop_along_dipole_trajectory_of_ne_goldenRatio`:
  bifurcation regime sign changes across $W = 1/\phi$ and $W = \phi$.
* `Papers.arxiv_2104_02225.pairCuspWitnessConfig`,
  `Papers.arxiv_2104_02225.dipoleCuspWitnessConfig`: non-degenerate cusp witnesses.

## Source correspondence

* ``(i) (`goldenhydro2.tex`, lines 451–455) —
  `Papers.arxiv_2104_02225.vortexInteractionParam_pair_eq_inv_goldenRatio_of_isInstantaneousStop`,
  `Papers.arxiv_2104_02225.unnormalizedInteractionParam_pair_eq_inv_goldenRatio_of_stop`,
  `Papers.arxiv_2104_02225.isInstantaneousStop_pair_iff_of_re_eq`,
  `Papers.arxiv_2104_02225.unnormalizedInteractionParam_pair_eq_inv_goldenRatio_of_trajectory`.
* ``(ii) (`goldenhydro2.tex`, lines 456–459, 527–531) —
  `Papers.arxiv_2104_02225.vortexInteractionParam_dipole_eq_goldenRatio_of_isInstantaneousStop`,
  `Papers.arxiv_2104_02225.unnormalizedInteractionParam_dipole_eq_goldenRatio_of_stop`,
  `Papers.arxiv_2104_02225.isInstantaneousStop_dipole_iff_of_re_eq`,
  `Papers.arxiv_2104_02225.unnormalizedInteractionParam_dipole_eq_goldenRatio_of_trajectory`.
* ``(iii) (`goldenhydro2.tex`, lines 460–463, 534–540) —
  `Papers.arxiv_2104_02225.re_eq_and_orderedCrossRatio_eq_goldenRatio_of_pair_stop`,
  `Papers.arxiv_2104_02225.re_eq_and_orderedCrossRatio_eq_goldenRatio_of_dipole_stop`,
  `Papers.arxiv_2104_02225.theorem_3cases`.
* Bifurcation regime transitions (`goldenhydro2.tex`, lines 425–450) —
  `Papers.arxiv_2104_02225.pair_vertical_crossing_sign_trichotomy`,
  `Papers.arxiv_2104_02225.dipole_vertical_crossing_sign_trichotomy`,
  `Papers.arxiv_2104_02225.no_instantaneousStop_along_pair_trajectory_of_ne_inv_goldenRatio`,
  `Papers.arxiv_2104_02225.no_instantaneousStop_along_dipole_trajectory_of_ne_goldenRatio`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_02225

open Set TauCeti.PDE

/-! ### Instantaneous stops and trajectory derivative characterization -/

/-- A two-vortex upper half-plane configuration $(z_1, z_2)$ undergoes an **instantaneous stop**
(cusp point) under circulations $(\Gamma_1, \Gamma_2)$ when at least one of the two vortices has
vanishing Routh–Kirchhoff velocity. -/
def IsInstantaneousStop (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) : Prop :=
  halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 0 = 0 ∨
    halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 1 = 0

/-- Explicit defining formula for `IsInstantaneousStop`. -/
theorem isInstantaneousStop_def (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    IsInstantaneousStop Γ₁ Γ₂ z₁ z₂ =
      (halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 0 = 0 ∨
        halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 1 = 0) := rfl

@[simp, grind =]
theorem isInstantaneousStop_iff {Γ₁ Γ₂ : ℝ} {z₁ z₂ : ℂ} :
    IsInstantaneousStop Γ₁ Γ₂ z₁ z₂ ↔
      halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 0 = 0 ∨
        halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 1 = 0 :=
  Iff.rfl

/-- An upper half-plane two-vortex trajectory $z : \mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{C}$
undergoes an **instantaneous stop at time $t_0$** when `IsInstantaneousStop Γ₁ Γ₂ (z t₀ 0) (z t₀ 1)`
holds. -/
def IsInstantaneousStopAt (Γ₁ Γ₂ : ℝ) (z : ℝ → Fin 2 → ℂ) (t₀ : ℝ) : Prop :=
  IsInstantaneousStop Γ₁ Γ₂ (z t₀ 0) (z t₀ 1)

/-- Explicit defining formula for `IsInstantaneousStopAt`. -/
theorem isInstantaneousStopAt_def (Γ₁ Γ₂ : ℝ) (z : ℝ → Fin 2 → ℂ) (t₀ : ℝ) :
    IsInstantaneousStopAt Γ₁ Γ₂ z t₀ = IsInstantaneousStop Γ₁ Γ₂ (z t₀ 0) (z t₀ 1) := rfl

@[simp, grind =]
theorem isInstantaneousStopAt_iff {Γ₁ Γ₂ : ℝ} {z : ℝ → Fin 2 → ℂ} {t₀ : ℝ} :
    IsInstantaneousStopAt Γ₁ Γ₂ z t₀ ↔ IsInstantaneousStop Γ₁ Γ₂ (z t₀ 0) (z t₀ 1) :=
  Iff.rfl

/-- Along any global upper half-plane trajectory on $\mathbb{R}$, `IsInstantaneousStopAt` holds at
$t_0$ if and only if the time derivative $\dot{z}_0(t_0)$ or $\dot{z}_1(t_0)$ vanishes. -/
theorem isInstantaneousStopAt_iff_deriv_eq_zero {Γ₁ Γ₂ : ℝ} {z : ℝ → Fin 2 → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn ![Γ₁, Γ₂] univ z) (t₀ : ℝ) :
    IsInstantaneousStopAt Γ₁ Γ₂ z t₀ ↔
      deriv (fun s ↦ z s 0) t₀ = 0 ∨ deriv (fun s ↦ z s 1) t₀ = 0 := by
  have hvel := (isHalfPlaneVortexTrajectoryOn_univ_iff.mp hz).2 t₀
  have hvec : (![z t₀ 0, z t₀ 1] : Fin 2 → ℂ) = z t₀ := by ext j; fin_cases j <;> rfl
  rw [isInstantaneousStopAt_iff, isInstantaneousStop_iff, hvec,
    (hvel 0).deriv, (hvel 1).deriv]

/-! ### Helper identities for rational interaction parameters on a common vertical line -/

private lemma sq_sqrt_five : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma vortexInteractionParam_pair_of_re_eq {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) (hre : z₁.re = z₂.re) :
    vortexInteractionParam 1 1 z₁ z₂ = (z₁.im - z₂.im) ^ 2 / (4 * z₁.im * z₂.im) := by
  have hy₁ : 0 < z₁.im := hz.im_pos 0
  have hy₂ : 0 < z₂.im := hz.im_pos 1
  have hne : z₁ ≠ z₂ := hz.pairwise_ne (by decide : (0 : Fin 2) ≠ 1)
  have hsum : z₁.im + z₂.im ≠ 0 := (add_pos hy₁ hy₂).ne'
  rw [vortexInteractionParam_pair_eq hy₁ hy₂ hne, hre, sub_self, zero_pow two_ne_zero, zero_add,
    zero_add]
  field_simp

private lemma vortexInteractionParam_dipole_of_re_eq {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) (hre : z₁.re = z₂.re) :
    vortexInteractionParam 1 (-1) z₁ z₂ = (z₁.im + z₂.im) ^ 2 / (4 * z₁.im * z₂.im) := by
  have hy₁ : 0 < z₁.im := hz.im_pos 0
  have hy₂ : 0 < z₂.im := hz.im_pos 1
  have hne : z₁ ≠ z₂ := hz.pairwise_ne (by decide : (0 : Fin 2) ≠ 1)
  have hne_im : z₁.im - z₂.im ≠ 0 := fun him ↦ hne (Complex.ext hre (sub_eq_zero.mp him))
  rw [vortexInteractionParam_dipole_eq hy₁ hy₂ hne, hre, sub_self, zero_pow two_ne_zero, zero_add,
    zero_add]
  field_simp

private lemma pair_ratio_eq_inv_goldenRatio {y₁ y₂ : ℝ} (hy₂ : 0 < y₂)
    (hr : y₁ = (2 + √5) * y₂) :
    (y₁ - y₂) ^ 2 / (4 * y₁ * y₂) = Real.goldenRatio⁻¹ := by
  have hy₁ : 0 < y₁ := by rw [hr]; exact mul_pos two_add_sqrt_five_pos hy₂
  rw [div_eq_iff (by positivity), eq_inv_mul_iff_mul_eq₀ Real.goldenRatio_pos.ne', hr,
    Real.goldenRatio]
  linear_combination ((3 + √5) / 2 * y₂ ^ 2) * sq_sqrt_five

private lemma dipole_ratio_eq_goldenRatio {y₁ y₂ : ℝ} (hy₂ : 0 < y₂)
    (hr : y₁ = (√5 - 2) * y₂) :
    (y₁ + y₂) ^ 2 / (4 * y₁ * y₂) = Real.goldenRatio := by
  have hy₁ : 0 < y₁ := by rw [hr]; exact mul_pos sqrt_five_sub_two_pos hy₂
  rw [div_eq_iff (by positivity), hr, Real.goldenRatio]
  linear_combination (-y₂ ^ 2) * sq_sqrt_five

/-! ### Theorem 3(i): Vortex-pair cusp bifurcation at $W = 1/\phi$ -/

/-- **Theorem 3(i) (first vortex stopping):** for a normalized upper half-plane vortex pair
($\Gamma_1 = \Gamma_2 = 1$), if the first vortex has an instantaneous stop, then the interaction
parameter equals the reciprocal golden ratio $W = \phi^{-1}$. -/
theorem vortexInteractionParam_pair_eq_inv_goldenRatio_of_vel_zero_zero {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂])
    (h0 : halfPlaneVortexVelocity ![1, 1] ![z₁, z₂] 0 = 0) :
    vortexInteractionParam 1 1 z₁ z₂ = Real.goldenRatio⁻¹ := by
  obtain ⟨hre, him⟩ := (halfPlaneVortexVelocity_zero_eq_zero_iff one_ne_zero 1 hz).mp h0
  norm_num at him
  rw [vortexInteractionParam_pair_of_re_eq hz hre]
  exact pair_ratio_eq_inv_goldenRatio (hz.im_pos 1) him

/-- **Theorem 3(i) (second vortex stopping):** for a normalized upper half-plane vortex pair
($\Gamma_1 = \Gamma_2 = 1$), if the second vortex has an instantaneous stop, then $W = \phi^{-1}$.
-/
theorem vortexInteractionParam_pair_eq_inv_goldenRatio_of_vel_one_zero {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂])
    (h1 : halfPlaneVortexVelocity ![1, 1] ![z₁, z₂] 1 = 0) :
    vortexInteractionParam 1 1 z₁ z₂ = Real.goldenRatio⁻¹ := by
  obtain ⟨hre, him⟩ := (halfPlaneVortexVelocity_one_eq_zero_iff 1 one_ne_zero hz).mp h1
  norm_num at him
  rw [vortexInteractionParam_pair_of_re_eq hz hre,
    show (z₁.im - z₂.im) ^ 2 = (z₂.im - z₁.im) ^ 2 by ring,
    show 4 * z₁.im * z₂.im = 4 * z₂.im * z₁.im by ring]
  exact pair_ratio_eq_inv_goldenRatio (hz.im_pos 0) him

/-- **Theorem 3(i) (vortex pair):** at any instantaneous stop of a normalized upper half-plane
vortex pair ($\Gamma_1 = \Gamma_2 = 1$), the interaction parameter satisfies $W = \phi^{-1}$. -/
theorem vortexInteractionParam_pair_eq_inv_goldenRatio_of_isInstantaneousStop {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂])
    (hstop : IsInstantaneousStop 1 1 z₁ z₂) :
    vortexInteractionParam 1 1 z₁ z₂ = Real.goldenRatio⁻¹ :=
  hstop.elim (vortexInteractionParam_pair_eq_inv_goldenRatio_of_vel_zero_zero hz)
    (vortexInteractionParam_pair_eq_inv_goldenRatio_of_vel_one_zero hz)

/-- **Theorem 3(i) for general equal circulations ($\Gamma_1 = \Gamma_2 = \gamma \neq 0$):** at any
instantaneous stop of a vortex pair of strength $\gamma \neq 0$, the dimensionless interaction
parameter satisfies $W = (P / \gamma)^2 \exp(-4 \pi \mathcal{H} / \gamma^2) = \phi^{-1}$. -/
theorem unnormalizedInteractionParam_pair_eq_inv_goldenRatio_of_stop
    {γ : ℝ} (hγ : γ ≠ 0) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂])
    (hstop : IsInstantaneousStop γ γ z₁ z₂) :
    unnormalizedInteractionParam γ γ z₁ z₂ = Real.goldenRatio⁻¹ := by
  rw [unnormalizedInteractionParam_pair_eq hγ]
  have hvec_circ : (![γ, γ] : Fin 2 → ℝ) = γ • ![1, 1] := by ext j; fin_cases j <;> simp
  have hvel_scale : ∀ j : Fin 2,
      halfPlaneVortexVelocity ![γ, γ] ![z₁, z₂] j =
        γ • halfPlaneVortexVelocity ![1, 1] ![z₁, z₂] j := fun j ↦ by
    rw [hvec_circ, halfPlaneVortexVelocity_apply, halfPlaneVortexVelocity_apply, smul_sub]
    congr 1 <;> rw [Finset.smul_sum] <;>
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.smul_apply, smul_eq_mul, smul_smul]
  have hstop1 : IsInstantaneousStop 1 1 z₁ z₂ := by
    rw [isInstantaneousStop_iff, hvel_scale 0, hvel_scale 1, smul_eq_zero, smul_eq_zero] at hstop
    exact hstop.imp (fun h ↦ h.resolve_left hγ) (fun h ↦ h.resolve_left hγ)
  exact vortexInteractionParam_pair_eq_inv_goldenRatio_of_isInstantaneousStop hz hstop1

/-- **Sharp vertical-crossing characterization for a vortex pair:** when $x_1 = x_2$ in an
admissible upper half-plane pair, an instantaneous stop occurs if and only if
$W = \phi^{-1}$. -/
theorem isInstantaneousStop_pair_iff_of_re_eq {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) (hre : z₁.re = z₂.re) :
    IsInstantaneousStop 1 1 z₁ z₂ ↔ vortexInteractionParam 1 1 z₁ z₂ = Real.goldenRatio⁻¹ := by
  refine ⟨vortexInteractionParam_pair_eq_inv_goldenRatio_of_isInstantaneousStop hz, fun hW ↦ ?_⟩
  have hy₁ : 0 < z₁.im := hz.im_pos 0
  have hy₂ : 0 < z₂.im := hz.im_pos 1
  rw [vortexInteractionParam_pair_of_re_eq hz hre, div_eq_iff (by positivity),
    eq_inv_mul_iff_mul_eq₀ Real.goldenRatio_pos.ne', Real.goldenRatio] at hW
  have hfac : (z₁.im - (2 + √5) * z₂.im) * (z₂.im - (2 + √5) * z₁.im) = 0 := by
    linear_combination -((3 + √5) / 2) * hW +
      ((1 / 4) * (z₁.im - z₂.im) ^ 2 + z₁.im * z₂.im) * sq_sqrt_five
  rcases mul_eq_zero.mp hfac with hr1 | hr2
  · refine Or.inl ((halfPlaneVortexVelocity_zero_eq_zero_iff one_ne_zero 1 hz).mpr ⟨hre, ?_⟩)
    norm_num; exact sub_eq_zero.mp hr1
  · refine Or.inr ((halfPlaneVortexVelocity_one_eq_zero_iff 1 one_ne_zero hz).mpr ⟨hre, ?_⟩)
    norm_num; exact sub_eq_zero.mp hr2

/-- **Trajectory form of Theorem 3(i):** if a global upper half-plane vortex pair
($\Gamma_1 = \Gamma_2 = \gamma \neq 0$) experiences an instantaneous stop at any instant $t_0 \in
\mathbb{R}$, then its conserved dimensionless interaction parameter equals $\phi^{-1}$ for every
$t \in \mathbb{R}$. -/
theorem unnormalizedInteractionParam_pair_eq_inv_goldenRatio_of_trajectory
    {γ : ℝ} (hγ : γ ≠ 0) {z : ℝ → Fin 2 → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn ![γ, γ] univ z) {t₀ : ℝ}
    (hstop : IsInstantaneousStopAt γ γ z t₀) (t : ℝ) :
    unnormalizedInteractionParam γ γ (z t 0) (z t 1) = Real.goldenRatio⁻¹ := by
  have hvec : ∀ s : ℝ, (![z s 0, z s 1] : Fin 2 → ℂ) = z s := fun s ↦ by
    ext j; fin_cases j <;> rfl
  have hcfg : IsUpperHalfPlaneVortexConfig ![z t₀ 0, z t₀ 1] := by
    rw [hvec]; exact hz.config (mem_univ t₀)
  have hcons : unnormalizedInteractionParam γ γ (z t 0) (z t 1) =
      unnormalizedInteractionParam γ γ (z t₀ 0) (z t₀ 1) := by
    rw [unnormalizedInteractionParam_apply, unnormalizedInteractionParam_apply,
      twoVortexNoetherImpulse_eq_halfPlaneImpulse, twoVortexNoetherImpulse_eq_halfPlaneImpulse,
      twoVortexHalfPlaneHamiltonian_eq, twoVortexHalfPlaneHamiltonian_eq, hvec t, hvec t₀,
      hz.halfPlaneImpulse_eq convex_univ (mem_univ t) (mem_univ t₀),
      hz.halfPlaneVortexHamiltonian_eq convex_univ (mem_univ t) (mem_univ t₀)]
  rw [hcons]
  exact unnormalizedInteractionParam_pair_eq_inv_goldenRatio_of_stop hγ hcfg hstop

/-! ### Theorem 3(ii): Vortex-dipole cusp bifurcation at $W = \phi$ -/

/-- **Theorem 3(ii) (first vortex stopping):** for a normalized upper half-plane vortex dipole
($\Gamma_1 = 1, \Gamma_2 = -1$), if the first vortex has an instantaneous stop, then the
interaction parameter equals the golden ratio $W = \phi$. -/
theorem vortexInteractionParam_dipole_eq_goldenRatio_of_vel_zero_zero {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂])
    (h0 : halfPlaneVortexVelocity ![1, -1] ![z₁, z₂] 0 = 0) :
    vortexInteractionParam 1 (-1) z₁ z₂ = Real.goldenRatio := by
  obtain ⟨hre, him⟩ := (halfPlaneVortexVelocity_zero_eq_zero_iff one_ne_zero (-1) hz).mp h0
  norm_num at him
  rw [show -2 + √5 = √5 - 2 by ring] at him
  rw [vortexInteractionParam_dipole_of_re_eq hz hre]
  exact dipole_ratio_eq_goldenRatio (hz.im_pos 1) him

/-- **Theorem 3(ii) (second vortex stopping):** for a normalized upper half-plane vortex dipole
($\Gamma_1 = 1, \Gamma_2 = -1$), if the second vortex has an instantaneous stop, then $W = \phi$.
-/
theorem vortexInteractionParam_dipole_eq_goldenRatio_of_vel_one_zero {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂])
    (h1 : halfPlaneVortexVelocity ![1, -1] ![z₁, z₂] 1 = 0) :
    vortexInteractionParam 1 (-1) z₁ z₂ = Real.goldenRatio := by
  obtain ⟨hre, him⟩ := (halfPlaneVortexVelocity_one_eq_zero_iff 1
    (neg_ne_zero.mpr one_ne_zero) hz).mp h1
  norm_num at him
  rw [show -2 + √5 = √5 - 2 by ring] at him
  rw [vortexInteractionParam_dipole_of_re_eq hz hre,
    show (z₁.im + z₂.im) ^ 2 = (z₂.im + z₁.im) ^ 2 by ring,
    show 4 * z₁.im * z₂.im = 4 * z₂.im * z₁.im by ring]
  exact dipole_ratio_eq_goldenRatio (hz.im_pos 0) him

/-- **Theorem 3(ii) (vortex dipole):** at any instantaneous stop of a normalized upper half-plane
vortex dipole ($\Gamma_1 = 1, \Gamma_2 = -1$), the interaction parameter satisfies $W = \phi$. -/
theorem vortexInteractionParam_dipole_eq_goldenRatio_of_isInstantaneousStop {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂])
    (hstop : IsInstantaneousStop 1 (-1) z₁ z₂) :
    vortexInteractionParam 1 (-1) z₁ z₂ = Real.goldenRatio :=
  hstop.elim (vortexInteractionParam_dipole_eq_goldenRatio_of_vel_zero_zero hz)
    (vortexInteractionParam_dipole_eq_goldenRatio_of_vel_one_zero hz)

/-- **Theorem 3(ii) for general opposite circulations ($\Gamma_1 = -\Gamma_2 = \gamma \neq 0$):** at
any instantaneous stop of a dipole of strength $\gamma \neq 0$, the dimensionless interaction
parameter satisfies $W = (P / \gamma)^2 \exp(-4 \pi \mathcal{H} / \gamma^2) = \phi$. -/
theorem unnormalizedInteractionParam_dipole_eq_goldenRatio_of_stop
    {γ : ℝ} (hγ : γ ≠ 0) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂])
    (hstop : IsInstantaneousStop γ (-γ) z₁ z₂) :
    unnormalizedInteractionParam γ (-γ) z₁ z₂ = Real.goldenRatio := by
  rw [unnormalizedInteractionParam_dipole_eq hγ]
  have hvec_circ : (![γ, -γ] : Fin 2 → ℝ) = γ • ![1, -1] := by ext j; fin_cases j <;> simp
  have hvel_scale : ∀ j : Fin 2,
      halfPlaneVortexVelocity ![γ, -γ] ![z₁, z₂] j =
        γ • halfPlaneVortexVelocity ![1, -1] ![z₁, z₂] j := fun j ↦ by
    rw [hvec_circ, halfPlaneVortexVelocity_apply, halfPlaneVortexVelocity_apply, smul_sub]
    congr 1 <;> rw [Finset.smul_sum] <;>
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Pi.smul_apply, smul_eq_mul, smul_smul]
  have hstop1 : IsInstantaneousStop 1 (-1) z₁ z₂ := by
    rw [isInstantaneousStop_iff, hvel_scale 0, hvel_scale 1, smul_eq_zero, smul_eq_zero] at hstop
    exact hstop.imp (fun h ↦ h.resolve_left hγ) (fun h ↦ h.resolve_left hγ)
  exact vortexInteractionParam_dipole_eq_goldenRatio_of_isInstantaneousStop hz hstop1

/-- **Sharp vertical-crossing characterization for a vortex dipole:** when $x_1 = x_2$ in an
admissible upper half-plane dipole, an instantaneous stop occurs if and only if $W = \phi$. -/
theorem isInstantaneousStop_dipole_iff_of_re_eq {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) (hre : z₁.re = z₂.re) :
    IsInstantaneousStop 1 (-1) z₁ z₂ ↔ vortexInteractionParam 1 (-1) z₁ z₂ = Real.goldenRatio := by
  refine ⟨vortexInteractionParam_dipole_eq_goldenRatio_of_isInstantaneousStop hz, fun hW ↦ ?_⟩
  have hy₁ : 0 < z₁.im := hz.im_pos 0
  have hy₂ : 0 < z₂.im := hz.im_pos 1
  rw [vortexInteractionParam_dipole_of_re_eq hz hre, div_eq_iff (by positivity),
    Real.goldenRatio] at hW
  have hfac : (z₁.im - (√5 - 2) * z₂.im) * (z₂.im - (√5 - 2) * z₁.im) = 0 := by
    linear_combination -(√5 - 2) * hW - (z₁.im * z₂.im) * sq_sqrt_five
  rcases mul_eq_zero.mp hfac with hr1 | hr2
  · refine Or.inl ((halfPlaneVortexVelocity_zero_eq_zero_iff one_ne_zero (-1) hz).mpr ⟨hre, ?_⟩)
    norm_num; rw [show -2 + √5 = √5 - 2 by ring]; exact sub_eq_zero.mp hr1
  · refine Or.inr ((halfPlaneVortexVelocity_one_eq_zero_iff 1 (neg_ne_zero.mpr one_ne_zero) hz).mpr
      ⟨hre, ?_⟩)
    norm_num; rw [show -2 + √5 = √5 - 2 by ring]; exact sub_eq_zero.mp hr2

/-- **Trajectory form of Theorem 3(ii):** if a global upper half-plane vortex dipole
($\Gamma_1 = -\Gamma_2 = \gamma \neq 0$) experiences an instantaneous stop at any instant $t_0 \in
\mathbb{R}$, then its conserved dimensionless interaction parameter equals $\phi$ for every
$t \in \mathbb{R}$. -/
theorem unnormalizedInteractionParam_dipole_eq_goldenRatio_of_trajectory
    {γ : ℝ} (hγ : γ ≠ 0) {z : ℝ → Fin 2 → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn ![γ, -γ] univ z) {t₀ : ℝ}
    (hstop : IsInstantaneousStopAt γ (-γ) z t₀) (t : ℝ) :
    unnormalizedInteractionParam γ (-γ) (z t 0) (z t 1) = Real.goldenRatio := by
  have hvec : ∀ s : ℝ, (![z s 0, z s 1] : Fin 2 → ℂ) = z s := fun s ↦ by
    ext j; fin_cases j <;> rfl
  have hcfg : IsUpperHalfPlaneVortexConfig ![z t₀ 0, z t₀ 1] := by
    rw [hvec]; exact hz.config (mem_univ t₀)
  have hcons : unnormalizedInteractionParam γ (-γ) (z t 0) (z t 1) =
      unnormalizedInteractionParam γ (-γ) (z t₀ 0) (z t₀ 1) := by
    rw [unnormalizedInteractionParam_apply, unnormalizedInteractionParam_apply,
      twoVortexNoetherImpulse_eq_halfPlaneImpulse, twoVortexNoetherImpulse_eq_halfPlaneImpulse,
      twoVortexHalfPlaneHamiltonian_eq, twoVortexHalfPlaneHamiltonian_eq, hvec t, hvec t₀,
      hz.halfPlaneImpulse_eq convex_univ (mem_univ t) (mem_univ t₀),
      hz.halfPlaneVortexHamiltonian_eq convex_univ (mem_univ t) (mem_univ t₀)]
  rw [hcons]
  exact unnormalizedInteractionParam_dipole_eq_goldenRatio_of_stop hγ hcfg hstop

/-! ### Theorem 3(iii): Vertical alignment and golden-ratio cross-ratio -/

/-- **Theorem 3(iii) for vortex pairs:** at an instantaneous stop of a vortex pair ($\Gamma_1 =
\Gamma_2 = \gamma \neq 0$), the two vortices lie on the same vertical line $x_1 = x_2$ and the
ordered cross-ratio $\mathrm{CR}(z_1, z_2, \overline{z}_2, \overline{z}_1)$ equals $\phi$. -/
theorem re_eq_and_orderedCrossRatio_eq_goldenRatio_of_pair_stop
    {γ : ℝ} (hγ : γ ≠ 0) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂])
    (hstop : IsInstantaneousStop γ γ z₁ z₂) :
    z₁.re = z₂.re ∧
      orderedCrossRatio z₁ z₂ (starRingEnd ℂ z₂) (starRingEnd ℂ z₁) =
        Complex.ofReal Real.goldenRatio := by
  have hy₁ : 0 < z₁.im := hz.im_pos 0
  have hy₂ : 0 < z₂.im := hz.im_pos 1
  rcases hstop with h0 | h1
  · obtain ⟨hre, him⟩ := (halfPlaneVortexVelocity_zero_eq_zero_iff hγ γ hz).mp h0
    rw [div_self hγ] at him
    norm_num at him
    refine ⟨hre, ?_⟩
    rw [orderedCrossRatio_conj_pair_of_re_eq hre, orderedCrossRatio_symm_pair hy₂.ne',
      (div_eq_iff hy₂.ne').mpr him, orderedCrossRatio_two_add_sqrt_five]
  · obtain ⟨hre, him⟩ := (halfPlaneVortexVelocity_one_eq_zero_iff γ hγ hz).mp h1
    rw [div_self hγ] at him
    norm_num at him
    refine ⟨hre, ?_⟩
    rw [orderedCrossRatio_conj_pair_of_re_eq hre, orderedCrossRatio_symm_pair hy₂.ne',
      show z₁.im / z₂.im = √5 - 2 by
        rw [div_eq_iff hy₂.ne', him, ← mul_assoc, mul_comm (√5 - 2), ← inv_two_add_sqrt_five,
          mul_inv_cancel₀ two_add_sqrt_five_pos.ne', one_mul],
      orderedCrossRatio_sqrt_five_sub_two]

/-- **Theorem 3(iii) for vortex dipoles:** at an instantaneous stop of a vortex dipole ($\Gamma_1 =
-\Gamma_2 = \gamma \neq 0$), the two vortices lie on the same vertical line $x_1 = x_2$ and the
ordered cross-ratio $\mathrm{CR}(z_1, z_2, \overline{z}_2, \overline{z}_1)$ equals $\phi$. -/
theorem re_eq_and_orderedCrossRatio_eq_goldenRatio_of_dipole_stop
    {γ : ℝ} (hγ : γ ≠ 0) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂])
    (hstop : IsInstantaneousStop γ (-γ) z₁ z₂) :
    z₁.re = z₂.re ∧
      orderedCrossRatio z₁ z₂ (starRingEnd ℂ z₂) (starRingEnd ℂ z₁) =
        Complex.ofReal Real.goldenRatio := by
  have hy₁ : 0 < z₁.im := hz.im_pos 0
  have hy₂ : 0 < z₂.im := hz.im_pos 1
  rcases hstop with h0 | h1
  · obtain ⟨hre, him⟩ := (halfPlaneVortexVelocity_zero_eq_zero_iff hγ (-γ) hz).mp h0
    rw [neg_div, div_self hγ] at him
    norm_num at him
    rw [show -2 + √5 = √5 - 2 by ring] at him
    refine ⟨hre, ?_⟩
    rw [orderedCrossRatio_conj_pair_of_re_eq hre, orderedCrossRatio_symm_pair hy₂.ne',
      (div_eq_iff hy₂.ne').mpr him, orderedCrossRatio_sqrt_five_sub_two]
  · obtain ⟨hre, him⟩ := (halfPlaneVortexVelocity_one_eq_zero_iff γ (neg_ne_zero.mpr hγ) hz).mp h1
    rw [div_neg, div_self hγ] at him
    norm_num at him
    rw [show -2 + √5 = √5 - 2 by ring] at him
    refine ⟨hre, ?_⟩
    rw [orderedCrossRatio_conj_pair_of_re_eq hre, orderedCrossRatio_symm_pair hy₂.ne',
      show z₁.im / z₂.im = 2 + √5 by
        rw [div_eq_iff hy₂.ne', him, ← mul_assoc, mul_comm (2 + √5), ← inv_two_add_sqrt_five,
          inv_mul_cancel₀ two_add_sqrt_five_pos.ne', one_mul],
      orderedCrossRatio_two_add_sqrt_five]

/-- **Main Theorem (``):**
1. For a vortex pair ($\Gamma_1 = \Gamma_2 = 1$), the cusp bifurcation (instantaneous stop) occurs
   at $W = 1 / \phi$ (`Real.goldenRatio⁻¹`).
2. For a vortex dipole ($\Gamma_1 = -\Gamma_2 = 1$), the cusp bifurcation (instantaneous stop)
   occurs at $W = \phi$ (`Real.goldenRatio`).
3. At the moment of cusp bifurcation in both cases, the two vortices lie on the same vertical
   ($x_1 = x_2$) and the cross-ratio $\mathrm{CR}(z_1, z_2, \overline{z}_2, \overline{z}_1)$ equals
   $\phi$. -/
theorem theorem_3cases :
    (∀ {z₁ z₂ : ℂ}, IsUpperHalfPlaneVortexConfig ![z₁, z₂] →
      IsInstantaneousStop 1 1 z₁ z₂ →
      vortexInteractionParam 1 1 z₁ z₂ = Real.goldenRatio⁻¹) ∧
    (∀ {z₁ z₂ : ℂ}, IsUpperHalfPlaneVortexConfig ![z₁, z₂] →
      IsInstantaneousStop 1 (-1) z₁ z₂ →
      vortexInteractionParam 1 (-1) z₁ z₂ = Real.goldenRatio) ∧
    (∀ {z₁ z₂ : ℂ}, IsUpperHalfPlaneVortexConfig ![z₁, z₂] →
      (IsInstantaneousStop 1 1 z₁ z₂ ∨ IsInstantaneousStop 1 (-1) z₁ z₂) →
      z₁.re = z₂.re ∧
        orderedCrossRatio z₁ z₂ (starRingEnd ℂ z₂) (starRingEnd ℂ z₁) =
          Complex.ofReal Real.goldenRatio) :=
  ⟨fun hz hs ↦ vortexInteractionParam_pair_eq_inv_goldenRatio_of_isInstantaneousStop hz hs,
   fun hz hs ↦ vortexInteractionParam_dipole_eq_goldenRatio_of_isInstantaneousStop hz hs,
   fun hz hs ↦ hs.elim
     (re_eq_and_orderedCrossRatio_eq_goldenRatio_of_pair_stop one_ne_zero hz)
     (re_eq_and_orderedCrossRatio_eq_goldenRatio_of_dipole_stop one_ne_zero hz)⟩

/-! ### Bifurcation regime sign changes across $W = 1/\phi$ and $W = \phi$ -/

private lemma pair_vel_zero_re_formula {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) (hre : z₁.re = z₂.re) :
    (halfPlaneVortexVelocity ![1, 1] ![z₁, z₂] 0).re =
      (1 / (4 * Real.pi)) * (z₁.im ^ 2 - z₂.im ^ 2 - 4 * z₁.im * z₂.im) /
        (z₁.im * (z₁.im ^ 2 - z₂.im ^ 2)) := by
  rw [halfPlaneVortexVelocity_zero_re_of_re_eq 1 1 hz hre]
  ring

private lemma dipole_vel_zero_re_formula {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) (hre : z₁.re = z₂.re) :
    (halfPlaneVortexVelocity ![1, -1] ![z₁, z₂] 0).re =
      (1 / (4 * Real.pi)) * (z₁.im ^ 2 - z₂.im ^ 2 + 4 * z₁.im * z₂.im) /
        (z₁.im * (z₁.im ^ 2 - z₂.im ^ 2)) := by
  rw [halfPlaneVortexVelocity_zero_re_of_re_eq 1 (-1) hz hre]
  ring

private lemma pair_height_quad_factor (y₁ y₂ : ℝ) :
    y₁ ^ 2 - y₂ ^ 2 - 4 * y₁ * y₂ =
      (y₁ - (2 + √5) * y₂) * (y₁ - (2 - √5) * y₂) := by
  linear_combination y₂ ^ 2 * sq_sqrt_five

private lemma pair_param_quad_factor (y₁ y₂ : ℝ) :
    Real.goldenRatio * (y₁ - y₂) ^ 2 - 4 * y₁ * y₂ =
      Real.goldenRatio * (y₁ - (2 + √5) * y₂) * (y₁ - (√5 - 2) * y₂) := by
  rw [Real.goldenRatio]
  linear_combination (y₁ * y₂ - ((1 + √5) / 2) * y₂ ^ 2) * sq_sqrt_five

private lemma dipole_param_quad_factor (y₁ y₂ : ℝ) :
    (y₁ + y₂) ^ 2 - Real.goldenRatio * (4 * y₁ * y₂) =
      (y₂ - (2 + √5) * y₁) * (y₂ - (√5 - 2) * y₁) := by
  rw [Real.goldenRatio]
  linear_combination -y₁ ^ 2 * sq_sqrt_five

/-- **Vortex-pair bifurcation sign change across $W = \phi^{-1}$:** when two unit-strength vortices
cross a common vertical line $x_1 = x_2$ with $0 < y_2 < y_1$, the horizontal velocity $\dot{x}_1$
of the upper vortex reverses sign across $W = \phi^{-1}$:
- $W < \phi^{-1} \iff \dot{x}_1 < 0$ (strong interaction / leap-frogging),
- $W = \phi^{-1} \iff \dot{x}_1 = 0$ (cusp bifurcation),
- $\phi^{-1} < W \iff 0 < \dot{x}_1$ (weak interaction / smooth intertwining). -/
theorem pair_vertical_crossing_sign_trichotomy {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) (hre : z₁.re = z₂.re)
    (hy : z₂.im < z₁.im) :
    (vortexInteractionParam 1 1 z₁ z₂ < Real.goldenRatio⁻¹ ↔
        (halfPlaneVortexVelocity ![1, 1] ![z₁, z₂] 0).re < 0) ∧
      (vortexInteractionParam 1 1 z₁ z₂ = Real.goldenRatio⁻¹ ↔
        (halfPlaneVortexVelocity ![1, 1] ![z₁, z₂] 0).re = 0) ∧
      (Real.goldenRatio⁻¹ < vortexInteractionParam 1 1 z₁ z₂ ↔
        0 < (halfPlaneVortexVelocity ![1, 1] ![z₁, z₂] 0).re) := by
  have hy₁ : 0 < z₁.im := hz.im_pos 0
  have hy₂ : 0 < z₂.im := hz.im_pos 1
  have hsq_pos : 0 < z₁.im ^ 2 - z₂.im ^ 2 := by nlinarith
  have hden_pos : 0 < z₁.im * (z₁.im ^ 2 - z₂.im ^ 2) := mul_pos hy₁ hsq_pos
  have hc_pos : 0 < (1 : ℝ) / (4 * Real.pi) := by positivity
  have hfac_pos1 : 0 < z₁.im - (√5 - 2) * z₂.im := by
    have : √5 - 2 < 1 := by
      have : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    nlinarith
  have hfac_pos2 : 0 < z₁.im - (2 - √5) * z₂.im := by
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr (by linarith [sqrt_five_sub_two_pos] :
      (2 : ℝ) - √5 < 0)) hy₂]
  have hW_lt : vortexInteractionParam 1 1 z₁ z₂ < Real.goldenRatio⁻¹ ↔
      z₁.im < (2 + √5) * z₂.im := by
    rw [vortexInteractionParam_pair_of_re_eq hz hre, div_lt_iff₀ (by positivity),
      lt_inv_mul_iff₀ Real.goldenRatio_pos, ← sub_neg, pair_param_quad_factor]
    constructor
    · intro h
      by_contra! hle
      have : 0 ≤ Real.goldenRatio * (z₁.im - (2 + √5) * z₂.im) *
          (z₁.im - (√5 - 2) * z₂.im) :=
        mul_nonneg (mul_nonneg Real.goldenRatio_pos.le (sub_nonneg.mpr hle)) hfac_pos1.le
      linarith
    · intro hlt
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg Real.goldenRatio_pos (sub_neg.mpr hlt)) hfac_pos1
  have hv_lt : (halfPlaneVortexVelocity ![1, 1] ![z₁, z₂] 0).re < 0 ↔
      z₁.im < (2 + √5) * z₂.im := by
    rw [pair_vel_zero_re_formula hz hre, div_lt_iff₀ hden_pos, zero_mul, pair_height_quad_factor]
    constructor
    · intro h
      by_contra! hle
      have : 0 ≤ (1 / (4 * Real.pi)) *
          ((z₁.im - (2 + √5) * z₂.im) * (z₁.im - (2 - √5) * z₂.im)) :=
        mul_nonneg hc_pos.le (mul_nonneg (sub_nonneg.mpr hle) hfac_pos2.le)
      linarith
    · intro hlt
      exact mul_neg_of_pos_of_neg hc_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hfac_pos2)
  have h1 : vortexInteractionParam 1 1 z₁ z₂ < Real.goldenRatio⁻¹ ↔
      (halfPlaneVortexVelocity ![1, 1] ![z₁, z₂] 0).re < 0 := hW_lt.trans hv_lt.symm
  have h2 : vortexInteractionParam 1 1 z₁ z₂ = Real.goldenRatio⁻¹ ↔
      (halfPlaneVortexVelocity ![1, 1] ![z₁, z₂] 0).re = 0 := by
    rw [← isInstantaneousStop_pair_iff_of_re_eq hz hre, isInstantaneousStop_iff, Complex.ext_iff,
      Complex.ext_iff, Complex.zero_re, Complex.zero_im]
    simp only [halfPlaneVortexVelocity_im_eq_zero_of_re_eq 1 1 hre 0,
      halfPlaneVortexVelocity_im_eq_zero_of_re_eq 1 1 hre 1, and_true]
    refine ⟨fun hor ↦ hor.elim id fun h1_zero ↦ ?_, Or.inl⟩
    exfalso
    have h1_full : halfPlaneVortexVelocity ![1, 1] ![z₁, z₂] 1 = 0 :=
      Complex.ext h1_zero (halfPlaneVortexVelocity_im_eq_zero_of_re_eq 1 1 hre 1)
    obtain ⟨_, him⟩ := (halfPlaneVortexVelocity_one_eq_zero_iff 1 one_ne_zero hz).mp h1_full
    norm_num at him
    have hgt : 1 < 2 + √5 := by linarith [show (0 : ℝ) < √5 by positivity]
    nlinarith
  have h3 : Real.goldenRatio⁻¹ < vortexInteractionParam 1 1 z₁ z₂ ↔
      0 < (halfPlaneVortexVelocity ![1, 1] ![z₁, z₂] 0).re := by
    rw [← not_le, ← not_le]
    refine not_congr ?_
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h1, h2]
  exact ⟨h1, h2, h3⟩

/-- **Vortex-dipole bifurcation sign change across $W = \phi$:** when a normalized dipole crosses a
common vertical line $x_1 = x_2$ with $0 < y_1 < y_2$, the horizontal velocity $\dot{x}_1$ of the
lower vortex reverses sign across $W = \phi$:
- $W < \phi \iff \dot{x}_1 < 0$ (strong interaction / kink or escape),
- $W = \phi \iff \dot{x}_1 = 0$ (cusp bifurcation),
- $\phi < W \iff 0 < \dot{x}_1$ (weak interaction / laminar passing). -/
theorem dipole_vertical_crossing_sign_trichotomy {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) (hre : z₁.re = z₂.re)
    (hy : z₁.im < z₂.im) :
    (vortexInteractionParam 1 (-1) z₁ z₂ < Real.goldenRatio ↔
        (halfPlaneVortexVelocity ![1, -1] ![z₁, z₂] 0).re < 0) ∧
      (vortexInteractionParam 1 (-1) z₁ z₂ = Real.goldenRatio ↔
        (halfPlaneVortexVelocity ![1, -1] ![z₁, z₂] 0).re = 0) ∧
      (Real.goldenRatio < vortexInteractionParam 1 (-1) z₁ z₂ ↔
        0 < (halfPlaneVortexVelocity ![1, -1] ![z₁, z₂] 0).re) := by
  have hy₁ : 0 < z₁.im := hz.im_pos 0
  have hy₂ : 0 < z₂.im := hz.im_pos 1
  have hsq_neg : z₁.im ^ 2 - z₂.im ^ 2 < 0 := by nlinarith
  have hden_neg : z₁.im * (z₁.im ^ 2 - z₂.im ^ 2) < 0 := mul_neg_of_pos_of_neg hy₁ hsq_neg
  have hc_pos : 0 < (1 : ℝ) / (4 * Real.pi) := by positivity
  have hfac_pos1 : 0 < z₂.im - (√5 - 2) * z₁.im := by
    have : √5 - 2 < 1 := by
      have : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    nlinarith
  have hfac_pos2 : 0 < z₂.im - (2 - √5) * z₁.im := by
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr (by linarith [sqrt_five_sub_two_pos] :
      (2 : ℝ) - √5 < 0)) hy₁]
  have hW_lt : vortexInteractionParam 1 (-1) z₁ z₂ < Real.goldenRatio ↔
      z₂.im < (2 + √5) * z₁.im := by
    rw [vortexInteractionParam_dipole_of_re_eq hz hre, div_lt_iff₀ (by positivity), ← sub_neg,
      dipole_param_quad_factor]
    constructor
    · intro h
      by_contra! hle
      have : 0 ≤ (z₂.im - (2 + √5) * z₁.im) * (z₂.im - (√5 - 2) * z₁.im) :=
        mul_nonneg (sub_nonneg.mpr hle) hfac_pos1.le
      linarith
    · intro hlt
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hfac_pos1
  have hv_lt : (halfPlaneVortexVelocity ![1, -1] ![z₁, z₂] 0).re < 0 ↔
      z₂.im < (2 + √5) * z₁.im := by
    rw [dipole_vel_zero_re_formula hz hre, div_lt_iff_of_neg hden_neg, zero_mul,
      show z₁.im ^ 2 - z₂.im ^ 2 + 4 * z₁.im * z₂.im =
        -(z₂.im ^ 2 - z₁.im ^ 2 - 4 * z₂.im * z₁.im) by ring,
      mul_neg, neg_pos, pair_height_quad_factor]
    constructor
    · intro h
      by_contra! hle
      have : 0 ≤ (1 / (4 * Real.pi)) *
          ((z₂.im - (2 + √5) * z₁.im) * (z₂.im - (2 - √5) * z₁.im)) :=
        mul_nonneg hc_pos.le (mul_nonneg (sub_nonneg.mpr hle) hfac_pos2.le)
      linarith
    · intro hlt
      exact mul_neg_of_pos_of_neg hc_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hfac_pos2)
  have h1 : vortexInteractionParam 1 (-1) z₁ z₂ < Real.goldenRatio ↔
      (halfPlaneVortexVelocity ![1, -1] ![z₁, z₂] 0).re < 0 := hW_lt.trans hv_lt.symm
  have h2 : vortexInteractionParam 1 (-1) z₁ z₂ = Real.goldenRatio ↔
      (halfPlaneVortexVelocity ![1, -1] ![z₁, z₂] 0).re = 0 := by
    rw [← isInstantaneousStop_dipole_iff_of_re_eq hz hre, isInstantaneousStop_iff, Complex.ext_iff,
      Complex.ext_iff, Complex.zero_re, Complex.zero_im]
    simp only [halfPlaneVortexVelocity_im_eq_zero_of_re_eq 1 (-1) hre 0,
      halfPlaneVortexVelocity_im_eq_zero_of_re_eq 1 (-1) hre 1, and_true]
    refine ⟨fun hor ↦ hor.elim id fun h1_zero ↦ ?_, Or.inl⟩
    exfalso
    have h1_full : halfPlaneVortexVelocity ![1, -1] ![z₁, z₂] 1 = 0 :=
      Complex.ext h1_zero (halfPlaneVortexVelocity_im_eq_zero_of_re_eq 1 (-1) hre 1)
    obtain ⟨_, him⟩ := (halfPlaneVortexVelocity_one_eq_zero_iff 1
      (neg_ne_zero.mpr one_ne_zero) hz).mp h1_full
    norm_num at him
    rw [show -2 + √5 = √5 - 2 by ring] at him
    have hlt : √5 - 2 < 1 := by
      have : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    nlinarith
  have h3 : Real.goldenRatio < vortexInteractionParam 1 (-1) z₁ z₂ ↔
      0 < (halfPlaneVortexVelocity ![1, -1] ![z₁, z₂] 0).re := by
    rw [← not_le, ← not_le]
    refine not_congr ?_
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h1, h2]
  exact ⟨h1, h2, h3⟩

/-- **Global absence of cusps off $W = \phi^{-1}$ for vortex pairs:** if a global vortex-pair
trajectory ($\gamma \neq 0$) has initial interaction parameter $W \neq \phi^{-1}$, then neither
vortex ever comes to an instantaneous stop at any time $t \in \mathbb{R}$. -/
theorem no_instantaneousStop_along_pair_trajectory_of_ne_inv_goldenRatio
    {γ : ℝ} (hγ : γ ≠ 0) {z : ℝ → Fin 2 → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn ![γ, γ] univ z)
    (hW : unnormalizedInteractionParam γ γ (z 0 0) (z 0 1) ≠ Real.goldenRatio⁻¹) (t : ℝ) :
    ¬ IsInstantaneousStopAt γ γ z t :=
  fun hstop ↦
    hW (unnormalizedInteractionParam_pair_eq_inv_goldenRatio_of_trajectory hγ hz hstop 0)

/-- **Global absence of cusps off $W = \phi$ for vortex dipoles:** if a global vortex-dipole
trajectory ($\gamma \neq 0$) has initial interaction parameter $W \neq \phi$, then neither vortex
ever comes to an instantaneous stop at any time $t \in \mathbb{R}$. -/
theorem no_instantaneousStop_along_dipole_trajectory_of_ne_goldenRatio
    {γ : ℝ} (hγ : γ ≠ 0) {z : ℝ → Fin 2 → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn ![γ, -γ] univ z)
    (hW : unnormalizedInteractionParam γ (-γ) (z 0 0) (z 0 1) ≠ Real.goldenRatio) (t : ℝ) :
    ¬ IsInstantaneousStopAt γ (-γ) z t :=
  fun hstop ↦
    hW (unnormalizedInteractionParam_dipole_eq_goldenRatio_of_trajectory hγ hz hstop 0)

/-! ### Non-degenerate intended-domain cusp witnesses -/

/-- Canonical non-degenerate cusp configuration $((2 + \sqrt{5}) i,\, i)$ for a normalized upper
half-plane vortex pair ($\Gamma_1 = \Gamma_2 = 1$). -/
def pairCuspWitnessConfig : Fin 2 → ℂ :=
  ![Complex.ofReal (2 + √5) * Complex.I, Complex.I]

/-- Verification that `pairCuspWitnessConfig` is an admissible upper half-plane vortex
configuration undergoing an instantaneous stop with $W = \phi^{-1}$ and mirror cross-ratio $\phi$.
-/
theorem pairCuspWitness_spec :
    IsUpperHalfPlaneVortexConfig pairCuspWitnessConfig ∧
      IsInstantaneousStop 1 1 (pairCuspWitnessConfig 0) (pairCuspWitnessConfig 1) ∧
      vortexInteractionParam 1 1 (pairCuspWitnessConfig 0) (pairCuspWitnessConfig 1) =
        Real.goldenRatio⁻¹ ∧
      orderedCrossRatio (pairCuspWitnessConfig 0) (pairCuspWitnessConfig 1)
          (starRingEnd ℂ (pairCuspWitnessConfig 1)) (starRingEnd ℂ (pairCuspWitnessConfig 0)) =
        Complex.ofReal Real.goldenRatio := by
  have hcfg : IsUpperHalfPlaneVortexConfig pairCuspWitnessConfig := by
    refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · fin_cases j <;> simp [pairCuspWitnessConfig, two_add_sqrt_five_pos]
    · have hne01 : pairCuspWitnessConfig 0 ≠ pairCuspWitnessConfig 1 := by
        intro h
        have him := congr_arg Complex.im h
        simp [pairCuspWitnessConfig] at him
        linarith [show (0 : ℝ) < √5 by positivity]
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · exact hne01
      · exact hne01.symm
      · exact absurd rfl hjk
  have hcfg' : IsUpperHalfPlaneVortexConfig
      ![pairCuspWitnessConfig 0, pairCuspWitnessConfig 1] := by
    convert hcfg using 1; ext j; fin_cases j <;> rfl
  have hstop : IsInstantaneousStop 1 1 (pairCuspWitnessConfig 0) (pairCuspWitnessConfig 1) := by
    refine Or.inl ((halfPlaneVortexVelocity_zero_eq_zero_iff one_ne_zero 1 hcfg').mpr ?_)
    simp only [pairCuspWitnessConfig, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, Complex.mul_im, add_zero, true_and]
    norm_num
  obtain ⟨_, hcr⟩ := re_eq_and_orderedCrossRatio_eq_goldenRatio_of_pair_stop one_ne_zero hcfg' hstop
  exact ⟨hcfg, hstop,
    vortexInteractionParam_pair_eq_inv_goldenRatio_of_isInstantaneousStop hcfg' hstop, hcr⟩

/-- Canonical non-degenerate cusp configuration $((\sqrt{5} - 2) i,\, i)$ for a normalized upper
half-plane vortex dipole ($\Gamma_1 = 1, \Gamma_2 = -1$). -/
def dipoleCuspWitnessConfig : Fin 2 → ℂ :=
  ![Complex.ofReal (√5 - 2) * Complex.I, Complex.I]

/-- Verification that `dipoleCuspWitnessConfig` is an admissible upper half-plane vortex
configuration undergoing an instantaneous stop with $W = \phi$ and mirror cross-ratio $\phi$. -/
theorem dipoleCuspWitness_spec :
    IsUpperHalfPlaneVortexConfig dipoleCuspWitnessConfig ∧
      IsInstantaneousStop 1 (-1) (dipoleCuspWitnessConfig 0) (dipoleCuspWitnessConfig 1) ∧
      vortexInteractionParam 1 (-1) (dipoleCuspWitnessConfig 0) (dipoleCuspWitnessConfig 1) =
        Real.goldenRatio ∧
      orderedCrossRatio (dipoleCuspWitnessConfig 0) (dipoleCuspWitnessConfig 1)
          (starRingEnd ℂ (dipoleCuspWitnessConfig 1))
          (starRingEnd ℂ (dipoleCuspWitnessConfig 0)) =
        Complex.ofReal Real.goldenRatio := by
  have hcfg : IsUpperHalfPlaneVortexConfig dipoleCuspWitnessConfig := by
    refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
    · fin_cases j
      · simpa [dipoleCuspWitnessConfig] using sqrt_five_sub_two_pos
      · simp [dipoleCuspWitnessConfig]
    · have hne01 : dipoleCuspWitnessConfig 0 ≠ dipoleCuspWitnessConfig 1 := by
        intro h
        have him := congr_arg Complex.im h
        simp [dipoleCuspWitnessConfig] at him
        have : √5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      fin_cases j <;> fin_cases k
      · exact absurd rfl hjk
      · exact hne01
      · exact hne01.symm
      · exact absurd rfl hjk
  have hcfg' : IsUpperHalfPlaneVortexConfig
      ![dipoleCuspWitnessConfig 0, dipoleCuspWitnessConfig 1] := by
    convert hcfg using 1; ext j; fin_cases j <;> rfl
  have hstop : IsInstantaneousStop 1 (-1)
      (dipoleCuspWitnessConfig 0) (dipoleCuspWitnessConfig 1) := by
    refine Or.inl ((halfPlaneVortexVelocity_zero_eq_zero_iff one_ne_zero (-1) hcfg').mpr ?_)
    simp only [dipoleCuspWitnessConfig, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, Complex.mul_im, add_zero, true_and]
    norm_num
    ring
  obtain ⟨_, hcr⟩ :=
    re_eq_and_orderedCrossRatio_eq_goldenRatio_of_dipole_stop one_ne_zero hcfg' hstop
  exact ⟨hcfg, hstop,
    vortexInteractionParam_dipole_eq_goldenRatio_of_isInstantaneousStop hcfg' hstop, hcr⟩

end Papers.arxiv_2104_02225

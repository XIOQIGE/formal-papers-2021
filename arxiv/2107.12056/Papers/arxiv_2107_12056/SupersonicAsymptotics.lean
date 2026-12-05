module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12056.BranchBounds
public import Papers.arxiv_2107_12056.NonSonicODE
public import Papers.arxiv_2107_12056.RightPolynomials

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Supersonic Right-Continuation Invariants and Velocity Monotonicity

Supersonic trajectory continuation invariants, local initial sonic positivity, propagation of
the five strict continuation inequalities, and strict velocity monotonicity for
Larson-Penston-Hunter (LPH) trajectories to the right of a sonic point
$y_* \in (y_f(\gamma), y_F(\gamma)]$ in `arXiv:2107.12056v1`.

## Main declarations

- `RightInvariantAt`, `rightInvariantAt_def`, `rightInvariantAt_iff`: the five strict supersonic
  continuation inequalities (`\label{ineq:rightinitial}`, `\label{ineq:rightinvariance}`).
- `sonic_farFieldComp_pos`, `exists_right_initial_nhd`: sonic positivity of the far-field
  comparison expression (`\label{ineq:f(y*)}`) and local right-neighborhood validity of
  `RightInvariantAt` (`\label{lemma:rightinitial}`).
- `rho_ratio_identity_supersonic`, `rho_ratio_strict_upper_at_crossing`: trajectory crossing
  obstructions for $\rho' y / \rho$ via `rightAuxP` and `rightAuxQ`.
- `rightInvariantAt_of_supersonic_Ioo`, `deriv_omega_pos_of_supersonic_Ioo`: propagation of
  `RightInvariantAt` and strict positivity $\omega'(y) > 0$ across any supersonic interval
  $(y_*, b)$ (`\label{prop:continuationright}`, `\label{lemma:rightmonotonicity}`).
- `witness_sonic_farFieldComp_pos`: concrete non-vacuity witness at
  $\gamma = \frac{7}{6}$, $y_* = y_F(\frac{7}{6})$.

## Source correspondence

Corresponds to Section 3 of `arXiv:2107.12056v1` (Lemma 3.1, Proposition 3.5, and
Lemma 3.10). See `README.md` (`## Formalization Notes`) for details on the standing
restriction $y_* \in (y_f, y_F]$ and minor display slips.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology

namespace Papers.arxiv_2107_12056

/-! ### 1. Right Invariant Predicate and Initial Sonic Inequalities -/

section RightInitial

/-- Supersonic right-continuation invariant inequalities (`\label{ineq:rightinitial}`,
`\label{ineq:rightinvariance}`):
$\frac{4 - 3\gamma}{3} < \omega < 2 - \gamma$,
$\frac{4\pi y^2 \rho \omega}{4 - 3\gamma} - \frac{2}{2 - \gamma}\gamma \rho^{\gamma - 1} > 0$, and
$-\frac{4}{(4 - 3\gamma)(2 - \gamma)}\frac{\rho}{y} < d\rho < -\frac{1}{2 - \gamma}\frac{\rho}{y}$.
-/
def RightInvariantAt (γ y ρ ω dρ : ℝ) : Prop :=
  ((4 - 3 * γ) / 3 < ω ∧ ω < 2 - γ) ∧
    (0 < 4 * π * y ^ 2 * ρ * ω / (4 - 3 * γ) - 2 / (2 - γ) * γ * ρ ^ (γ - 1)) ∧
    (-(4 / ((4 - 3 * γ) * (2 - γ))) * (ρ / y) < dρ ∧ dρ < -(1 / (2 - γ)) * (ρ / y))

theorem rightInvariantAt_def (γ y ρ ω dρ : ℝ) :
    RightInvariantAt γ y ρ ω dρ ↔
      ((4 - 3 * γ) / 3 < ω ∧ ω < 2 - γ) ∧
        (0 < 4 * π * y ^ 2 * ρ * ω / (4 - 3 * γ) - 2 / (2 - γ) * γ * ρ ^ (γ - 1)) ∧
        (-(4 / ((4 - 3 * γ) * (2 - γ))) * (ρ / y) < dρ ∧ dρ < -(1 / (2 - γ)) * (ρ / y)) :=
  Iff.rfl

@[simp, grind =]
theorem rightInvariantAt_iff {γ y ρ ω dρ : ℝ} :
    RightInvariantAt γ y ρ ω dρ ↔
      ((4 - 3 * γ) / 3 < ω ∧ ω < 2 - γ) ∧
        (0 < 4 * π * y ^ 2 * ρ * ω / (4 - 3 * γ) - 2 / (2 - γ) * γ * ρ ^ (γ - 1)) ∧
        (-(4 / ((4 - 3 * γ) * (2 - γ))) * (ρ / y) < dρ ∧ dρ < -(1 / (2 - γ)) * (ρ / y)) :=
  Iff.rfl

/-- Rescaling identity relating `farFieldCompF` to the unnormalized far-field comparison term. -/
theorem mul_farFieldCompF_eq {γ y ρ ω : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) :
    γ * ρ ^ (γ - 1) * farFieldCompF γ y ρ ω =
      4 * π * y ^ 2 * ρ * ω / (4 - 3 * γ) - 2 / (2 - γ) * γ * ρ ^ (γ - 1) := by
  have hrpow : ρ ^ (2 - γ) * ρ ^ (γ - 1) = ρ := by
    rw [← Real.rpow_add hρ, show 2 - γ + (γ - 1) = 1 by ring, Real.rpow_one]
  rw [farFieldCompF_def]
  calc
    γ * ρ ^ (γ - 1) * (4 * π / (γ * (4 - 3 * γ)) * y ^ 2 * ω * ρ ^ (2 - γ) - 2 / (2 - γ))
      = (γ * (4 * π / (γ * (4 - 3 * γ)))) * y ^ 2 * ω * (ρ ^ (2 - γ) * ρ ^ (γ - 1)) -
          2 / (2 - γ) * γ * ρ ^ (γ - 1) := by ring
    _ = 4 * π * y ^ 2 * ρ * ω / (4 - 3 * γ) - 2 / (2 - γ) * γ * ρ ^ (γ - 1) := by
        rw [hrpow]; field_simp [hγ.ne']

/-- For $y_* \in (y_f(\gamma), y_F(\gamma)]$, the sonic velocity satisfies
$\omega_0(\gamma, y_*) < 2 - \gamma$. -/
theorem sonicOmega0_lt_two_sub_gamma {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    sonicOmega0 γ y_star < 2 - γ := by
  have hlt := sonicOmega0_strictAntiOn hγ1 hγ2
    ⟨le_rfl, (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le⟩ ⟨hy.1.le, hy.2⟩ hy.1
  rwa [sonicOmega0_farField hγ1 hγ2, farFieldOmega_def] at hlt

/-- Positivity of the far-field comparison expression at any sonic point
$y_* \in (y_f(\gamma), y_F(\gamma)]$ (`\label{ineq:f(y*)}`). -/
theorem sonic_farFieldComp_pos {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    0 < 4 * π * y_star ^ 2 * sonicRho0 γ y_star * sonicOmega0 γ y_star / (4 - 3 * γ) -
        2 / (2 - γ) * γ * sonicRho0 γ y_star ^ (γ - 1) ∧
      0 < farFieldCompF γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star) := by
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) := ⟨hy.1.le, hy.2⟩
  have hy_pos : 0 < y_star := lt_trans (farFieldSonicPoint_pos hγ1 hγ2) hy.1
  have h2g : 0 < 2 - γ := by linarith
  set ρ₀ := sonicRho0 γ y_star
  set ω₀ := sonicOmega0 γ y_star
  have hρ₀ : 0 < ρ₀ := sonicRho0_pos hγ1 hγ2 hy_Icc
  have hω₀ : 0 < ω₀ := sonicOmega0_pos hγ1 hγ2 hy_Icc
  have hω_lt : ω₀ < 2 - γ := sonicOmega0_lt_two_sub_gamma hγ1 hγ2 hy
  have hG := epG_sonicPair hγ1 hγ2 hy_Icc
  have hH := epH_sonicPair hγ1 hγ2 hy_Icc
  rw [epG_def, sub_eq_zero] at hG
  have hH' : 4 * π * ρ₀ * ω₀ / (4 - 3 * γ) =
      2 * ω₀ ^ 2 + (γ - 1) * ω₀ + (γ - 1) * (2 - γ) := by
    rw [epH_def] at hH
    linarith [show 4 * π / (4 - 3 * γ) * ρ₀ * ω₀ = 4 * π * ρ₀ * ω₀ / (4 - 3 * γ) by ring]
  have hid : 4 * π * y_star ^ 2 * ρ₀ * ω₀ / (4 - 3 * γ) - 2 / (2 - γ) * γ * ρ₀ ^ (γ - 1) =
      y_star ^ 2 * (γ - 1) * (2 - γ - ω₀) * (2 * ω₀ / (2 - γ) + 1) := by
    rw [show 4 * π * y_star ^ 2 * ρ₀ * ω₀ / (4 - 3 * γ) =
        y_star ^ 2 * (4 * π * ρ₀ * ω₀ / (4 - 3 * γ)) by ring, hH',
      show 2 / (2 - γ) * γ * ρ₀ ^ (γ - 1) = 2 / (2 - γ) * (γ * ρ₀ ^ (γ - 1)) by ring, hG]
    field_simp [h2g.ne']; ring
  have hpos :
      0 < 4 * π * y_star ^ 2 * ρ₀ * ω₀ / (4 - 3 * γ) - 2 / (2 - γ) * γ * ρ₀ ^ (γ - 1) := by
    rw [hid]
    exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos hy_pos) (by linarith)) (by linarith))
      (add_pos (div_pos (by linarith) h2g) one_pos)
  refine ⟨hpos, ?_⟩
  have hmul := mul_farFieldCompF_eq (y := y_star) (ω := ω₀) (by linarith : 0 < γ) hρ₀
  have hpre : 0 < γ * ρ₀ ^ (γ - 1) := mul_pos (by linarith) (Real.rpow_pos_of_pos hρ₀ _)
  exact (mul_pos_iff_of_pos_left hpre).mp (hmul.trans_gt hpos)

/-- Equivalence between unnormalized and normalized bounds on $d\rho$ for $y, \rho > 0$. -/
theorem deriv_ratio_bounds_iff {γ y ρ dρ : ℝ} (hy : 0 < y) (hρ : 0 < ρ) :
    (-(4 / ((4 - 3 * γ) * (2 - γ))) * (ρ / y) < dρ ∧ dρ < -(1 / (2 - γ)) * (ρ / y)) ↔
      (-4 / ((4 - 3 * γ) * (2 - γ)) < dρ * y / ρ ∧ dρ * y / ρ < -1 / (2 - γ)) := by
  have hρy : 0 < ρ / y := div_pos hρ hy
  rw [← neg_div, ← neg_div]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(lt_div_iff₀ hρ).mpr ?_, (div_lt_iff₀ hρ).mpr ?_⟩
    · have := mul_lt_mul_of_pos_right h1 hy
      rwa [show -4 / ((4 - 3 * γ) * (2 - γ)) * (ρ / y) * y =
        -4 / ((4 - 3 * γ) * (2 - γ)) * ρ by field_simp [hy.ne']] at this
    · have := mul_lt_mul_of_pos_right h2 hy
      rwa [show -1 / (2 - γ) * (ρ / y) * y = -1 / (2 - γ) * ρ by field_simp [hy.ne']] at this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := mul_lt_mul_of_pos_right h1 hρy
      rwa [show dρ * y / ρ * (ρ / y) = dρ by field_simp [hy.ne', hρ.ne']] at this
    · have := mul_lt_mul_of_pos_right h2 hρy
      rwa [show dρ * y / ρ * (ρ / y) = dρ by field_simp [hy.ne', hρ.ne']] at this

/-- Right-sided continuity limit at the left endpoint of a compact interval. -/
theorem tendsto_nhdsGT_of_continuousOn_Icc {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto f (𝓝[>] a) (𝓝 (f a)) :=
  (hf a ⟨le_rfl, hab.le⟩).tendsto.mono_left <|
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self)

/-- Right-sided convergence of $\rho'(y) y / \rho(y)$ to `lphR1 γ y_star` as $y \to y_*^+$. -/
theorem tendsto_deriv_ratio_nhdsGT {γ y_star ν : ℝ} {ρ : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) (hν : 0 < ν)
    (hCρ : ContDiffOn ℝ 1 ρ (Set.Icc y_star (y_star + ν)))
    (hρ0 : ρ y_star = sonicRho0 γ y_star)
    (hdρ0 : HasDerivWithinAt ρ (lphRho1 γ y_star) (Set.Ici y_star) y_star) :
    Tendsto (fun y ↦ derivWithin ρ (Set.Icc y_star (y_star + ν)) y * y / ρ y)
      (𝓝[>] y_star) (𝓝 (lphR1 γ y_star)) := by
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) := ⟨hy.1.le, hy.2⟩
  have hy_pos : 0 < y_star := lt_trans (farFieldSonicPoint_pos hγ1 hγ2) hy.1
  have hρ0_pos : 0 < sonicRho0 γ y_star := sonicRho0_pos hγ1 hγ2 hy_Icc
  have hab : y_star < y_star + ν := by linarith
  have hud := uniqueDiffOn_Icc hab
  have hd_eq : derivWithin ρ (Set.Icc y_star (y_star + ν)) y_star = lphRho1 γ y_star :=
    (hdρ0.mono Icc_subset_Ici_self).derivWithin (hud y_star ⟨le_rfl, hab.le⟩)
  have hd_t : Tendsto (derivWithin ρ (Set.Icc y_star (y_star + ν))) (𝓝[>] y_star)
      (𝓝 (lphRho1 γ y_star)) :=
    hd_eq ▸ tendsto_nhdsGT_of_continuousOn_Icc hab (hCρ.continuousOn_derivWithin hud le_rfl)
  have hρ_t : Tendsto ρ (𝓝[>] y_star) (𝓝 (sonicRho0 γ y_star)) :=
    hρ0 ▸ tendsto_nhdsGT_of_continuousOn_Icc hab hCρ.continuousOn
  have hy_t : Tendsto (fun y : ℝ ↦ y) (𝓝[>] y_star) (𝓝 y_star) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hval : lphRho1 γ y_star * y_star / sonicRho0 γ y_star = lphR1 γ y_star := by
    rw [lphRho1_def]; field_simp [hy_pos.ne', hρ0_pos.ne']
  exact hval ▸ (hd_t.mul hy_t).div hρ_t hρ0_pos.ne'

/-- Local initial validity of `RightInvariantAt` on $(y_*, y_* + \bar\nu)$ for any $C^1$ trajectory
with LPH initial values and first derivatives at $y_* \in (y_f(\gamma), y_F(\gamma)]$
(`\label{lemma:rightinitial}`). -/
theorem exists_right_initial_nhd {γ y_star ν : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) (hν : 0 < ν)
    (hCρ : ContDiffOn ℝ 1 ρ (Set.Icc y_star (y_star + ν)))
    (hCω : ContDiffOn ℝ 1 ω (Set.Icc y_star (y_star + ν)))
    (hρ0 : ρ y_star = sonicRho0 γ y_star) (hω0 : ω y_star = sonicOmega0 γ y_star)
    (hdρ0 : HasDerivWithinAt ρ (lphRho1 γ y_star) (Set.Ici y_star) y_star)
    (hdω0 : HasDerivWithinAt ω (lphOmega1 γ y_star) (Set.Ici y_star) y_star) :
    ∃ ν_bar ∈ Set.Ioo 0 ν,
      ∀ y ∈ Set.Ioo y_star (y_star + ν_bar), RightInvariantAt γ y (ρ y) (ω y) (deriv ρ y) := by
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) := ⟨hy.1.le, hy.2⟩
  have hy_pos : 0 < y_star := lt_trans (farFieldSonicPoint_pos hγ1 hγ2) hy.1
  have hρ0_pos : 0 < sonicRho0 γ y_star := sonicRho0_pos hγ1 hγ2 hy_Icc
  set I := Set.Icc y_star (y_star + ν)
  have hab : y_star < y_star + ν := by linarith
  have hρ_tend : Tendsto ρ (𝓝[>] y_star) (𝓝 (sonicRho0 γ y_star)) :=
    hρ0 ▸ tendsto_nhdsGT_of_continuousOn_Icc hab hCρ.continuousOn
  have hω_tend : Tendsto ω (𝓝[>] y_star) (𝓝 (sonicOmega0 γ y_star)) :=
    hω0 ▸ tendsto_nhdsGT_of_continuousOn_Icc hab hCω.continuousOn
  have hω1_pos : 0 < lphOmega1 γ y_star := by
    rw [lphOmega1_def]; exact div_pos (lphW1_pos hγ1 hγ2 hy.1 hy.2) hy_pos
  have hslope_ω : Tendsto (slope ω y_star) (𝓝[>] y_star) (𝓝 (lphOmega1 γ y_star)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hdω0).mono_left <|
      nhdsWithin_mono y_star (fun y hy' ↦ ⟨le_of_lt hy', ne_of_gt hy'⟩)
  have hev_ω_lo : ∀ᶠ y in 𝓝[>] y_star, (4 - 3 * γ) / 3 < ω y := by
    have hω0_ge : (4 - 3 * γ) / 3 ≤ sonicOmega0 γ y_star := by
      have hm := (sonicOmega0_mem_Icc hγ1 hγ2 hy_Icc).1; rwa [friedmanOmega_def] at hm
    filter_upwards [(tendsto_order.mp hslope_ω).1 0 hω1_pos, self_mem_nhdsWithin] with y hpos hy_gt
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hy_gt)] at hpos
    linarith [hω0]
  have hev_ω_hi : ∀ᶠ y in 𝓝[>] y_star, ω y < 2 - γ :=
    (tendsto_order.mp hω_tend).2 (2 - γ) (sonicOmega0_lt_two_sub_gamma hγ1 hγ2 hy)
  have hcomp_tend : Tendsto
      (fun y ↦ 4 * π * y ^ 2 * ρ y * ω y / (4 - 3 * γ) - 2 / (2 - γ) * γ * ρ y ^ (γ - 1))
      (𝓝[>] y_star)
      (𝓝 (4 * π * y_star ^ 2 * sonicRho0 γ y_star * sonicOmega0 γ y_star / (4 - 3 * γ) -
        2 / (2 - γ) * γ * sonicRho0 γ y_star ^ (γ - 1))) :=
    (((((tendsto_const_nhds.mul ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2)).mul hρ_tend).mul
      hω_tend).div_const _).sub (tendsto_const_nhds.mul
      ((Real.continuousAt_rpow_const _ _ (Or.inl hρ0_pos.ne')).tendsto.comp hρ_tend)))
  have hev_comp := (tendsto_order.mp hcomp_tend).1 0 (sonic_farFieldComp_pos hγ1 hγ2 hy).1
  have hratio_t := tendsto_deriv_ratio_nhdsGT hγ1 hγ2 hy hν hCρ hρ0 hdρ0
  have hev_all := hev_ω_lo.and (hev_ω_hi.and (hev_comp.and
    (((tendsto_order.mp hρ_tend).1 0 hρ0_pos).and
      (((tendsto_order.mp hratio_t).1 _ (neg_four_div_lt_lphR1 hγ1 hγ2 hy_Icc)).and
        ((tendsto_order.mp hratio_t).2 _ (lphR1_lt_neg_one_div hγ1 hγ2 hy_Icc))))))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev_all
  refine ⟨min (ν / 2) ε, ⟨lt_min (half_pos hν) hε, (min_le_left _ _).trans_lt (half_lt_self hν)⟩,
    fun y hy_mem ↦ ?_⟩
  have hy_in : y ∈ Metric.ball y_star ε ∩ Set.Ioi y_star :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy_mem.1)]
        linarith [hy_mem.2, min_le_right (ν / 2) ε], hy_mem.1⟩
  rcases hball hy_in with ⟨hω1, hω2, hcomp, hρ_pos, hr1, hr2⟩
  have hI_nhds : I ∈ 𝓝 y :=
    Icc_mem_nhds hy_mem.1 (by linarith [hy_mem.2, min_le_left (ν / 2) ε])
  rw [derivWithin_of_mem_nhds hI_nhds] at hr1 hr2
  exact ⟨⟨hω1, hω2⟩, hcomp,
    (deriv_ratio_bounds_iff (lt_trans hy_pos hy_mem.1) hρ_pos).mpr ⟨hr1, hr2⟩⟩

end RightInitial

/-! ### 2. Right Invariant Propagation and Velocity Monotonicity -/

section RightPropagation

/-- At a right endpoint root $g(y_1) = 0$ with $g \ge 0$ to its left, $g'(y_1) \le 0$. -/
theorem nonpos_of_hasDerivAt_of_nonneg_left {g : ℝ → ℝ} {a y₁ d : ℝ}
    (ha : a < y₁) (hd : HasDerivAt g d y₁) (hg : ∀ y ∈ Set.Ioo a y₁, 0 ≤ g y)
    (hg0 : g y₁ = 0) : d ≤ 0 := by
  by_contra hgt; push Not at hgt
  have hsub : Set.Iio y₁ ⊆ ({y₁} : Set ℝ)ᶜ := fun y hy ↦ ne_of_lt hy
  have hsl := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono y₁ hsub)
  obtain ⟨y, hy_sl, hy_mem⟩ := (((tendsto_order.mp hsl).1 0 hgt).and (Ioo_mem_nhdsLT ha)).exists
  rw [slope_def_field, hg0, sub_zero] at hy_sl
  linarith [div_nonpos_of_nonneg_of_nonpos (hg y hy_mem) (sub_neg.mpr hy_mem.2).le]

/-- At a right endpoint root $g(y_1) = 0$ with $g \le 0$ to its left, $g'(y_1) \ge 0$. -/
theorem nonneg_of_hasDerivAt_of_nonpos_left {g : ℝ → ℝ} {a y₁ d : ℝ}
    (ha : a < y₁) (hd : HasDerivAt g d y₁) (hg : ∀ y ∈ Set.Ioo a y₁, g y ≤ 0)
    (hg0 : g y₁ = 0) : 0 ≤ d := by
  have := nonpos_of_hasDerivAt_of_nonneg_left (g := fun y ↦ -g y) ha hd.neg
    (fun y hy ↦ neg_nonneg.mpr (hg y hy)) (by simp [hg0])
  linarith

/-- Mean-value monotonicity on $[a, b]$ from `HasDerivAt` with nonnegative derivative. -/
theorem le_of_hasDerivAt_nonneg_Icc {g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ z ∈ Set.Icc a b, HasDerivAt g (g' z) z)
    (hnn : ∀ z ∈ Set.Icc a b, 0 ≤ g' z) : g a ≤ g b := by
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope g g' hab
    (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ hd z (Ioo_subset_Icc_self hz))
  have hdiv : 0 ≤ (g b - g a) / (b - a) := hsl ▸ hnn c (Ioo_subset_Icc_self hc)
  rw [le_div_iff₀ (sub_pos.mpr hab), zero_mul] at hdiv; linarith

/-- First-violation principle on $(a, b)$ for an open property valid on $(a, a + \nu)$. -/
theorem exists_first_violation_Ioo {a b ν : ℝ} {P : ℝ → Prop}
    (hν : ν ∈ Set.Ioo 0 (b - a)) (hopen : IsOpen {y ∈ Set.Ioo a b | P y})
    (hinit : ∀ y ∈ Set.Ioo a (a + ν), P y) (hnot : ¬ ∀ y ∈ Set.Ioo a b, P y) :
    ∃ y₁ ∈ Set.Ioo a b, a + ν ≤ y₁ ∧ (∀ y ∈ Set.Ioo a y₁, P y) ∧ ¬ P y₁ := by
  push Not at hnot
  rcases hnot with ⟨y_bad, hy_bad_U, hy_bad_not⟩
  set y₀ := a + ν / 2
  have hy_bad_ge : a + ν ≤ y_bad := by
    by_contra hlt; push Not at hlt; exact hy_bad_not (hinit y_bad ⟨hy_bad_U.1, hlt⟩)
  have hsub : Set.Icc y₀ y_bad ⊆ Set.Ioo a b :=
    fun z hz ↦ ⟨by dsimp [y₀] at hz; linarith [hν.1, hz.1], hz.2.trans_lt hy_bad_U.2⟩
  set B := Set.Icc y₀ y_bad ∩ {y ∈ Set.Ioo a b | P y}ᶜ
  have hB_closed : IsClosed B := isClosed_Icc.inter hopen.isClosed_compl
  have hB_ne : B.Nonempty :=
    ⟨y_bad, ⟨by dsimp [y₀]; linarith [hν.1], le_rfl⟩, fun h ↦ hy_bad_not h.2⟩
  have hB_bdd : BddBelow B := bddBelow_Icc.mono inter_subset_left
  set y₁ := sInf B
  have hy₁_B : y₁ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
  have hy₁_U : y₁ ∈ Set.Ioo a b := hsub hy₁_B.1
  have hy₁_ge : a + ν ≤ y₁ := le_csInf hB_ne fun z hz ↦ by
    by_contra hlt; push Not at hlt; exact hz.2 ⟨hsub hz.1, hinit z ⟨(hsub hz.1).1, hlt⟩⟩
  refine ⟨y₁, hy₁_U, hy₁_ge, fun y hy_lt ↦ ?_, fun hP ↦ hy₁_B.2 ⟨hy₁_U, hP⟩⟩
  by_cases hlt : y < a + ν
  · exact hinit y ⟨hy_lt.1, hlt⟩
  · push Not at hlt; by_contra hn
    have hy_B : y ∈ B :=
      ⟨⟨by dsimp [y₀]; linarith [hν.1], hy_lt.2.le.trans hy₁_B.1.2⟩, fun h ↦ hn h.2⟩
    linarith [csInf_le hB_bdd hy_B, hy_lt.2]

/-- Supersonic specialization of `rho_deriv_identity_rightAuxP` and `lemma_pm_qm`. -/
theorem rho_ratio_identity_supersonic {γ m y : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hU : IsOpen U) (hsol : IsEulerPoissonSolOn γ U ρ ω)
    (hy : y ∈ U) (hy_pos : 0 < y) (hG_neg : epG γ y (ρ y) (ω y) < 0) :
    (deriv ρ y * y / ρ y + m / (2 - γ) =
      y ^ (-2 * (γ - 1) / (2 - γ)) * rightAuxP γ m y (ρ y) (ω y) /
        (y ^ 2 * (ω y) ^ 2 - γ * (ρ y) ^ (γ - 1))) ∧
    (0 < y ^ 2 * (ω y) ^ 2 - γ * (ρ y) ^ (γ - 1)) ∧
    (ω y ≠ 0 → rightAuxP γ m y (ρ y) (ω y) = 0 →
      HasDerivAt (fun z ↦ rightAuxP γ m z (ρ z) (ω z))
        (y ^ (2 / (2 - γ)) / (y * ω y) *
          rightAuxQ γ m (ω y) (γ * (ρ y) ^ (γ - 1) / y ^ 2)) y) := by
  obtain ⟨hdρ, hdω⟩ := hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (hU.mem_nhds hy)
  have hρ_pos : 0 < ρ y := ((isEulerPoissonSolOn_def.mp hsol).2.2 y hy).2.1
  have hden : 0 < y ^ 2 * (ω y) ^ 2 - γ * (ρ y) ^ (γ - 1) := by rw [epG_def] at hG_neg; linarith
  have hρ' : deriv ρ y = y * ρ y *
      (2 * (ω y) ^ 2 + (γ - 1) * ω y - 4 * π * ρ y * ω y / (4 - 3 * γ) + (γ - 1) * (2 - γ)) /
      (γ * (ρ y) ^ (γ - 1) - y ^ 2 * (ω y) ^ 2) := by
    rw [hdρ.deriv, epRhoRHS_def, epH_def, epG_def]; ring
  have hω' : deriv ω y = (4 - 3 * γ - 3 * ω y) / y -
      y * ω y *
        (2 * (ω y) ^ 2 + (γ - 1) * ω y - 4 * π * ρ y * ω y / (4 - 3 * γ) + (γ - 1) * (2 - γ)) /
        (γ * (ρ y) ^ (γ - 1) - y ^ 2 * (ω y) ^ 2) := by
    rw [hdω.deriv, epOmegaRHS_def, epH_def, epG_def]; ring
  exact ⟨rho_deriv_identity_rightAuxP (by linarith) hγ2 hy_pos hρ_pos hden.ne' hρ', hden,
    fun hω hP0 ↦ (lemma_pm_qm hγ1 hγ2 hy_pos hρ_pos hω hden.ne'
      (hdρ.congr_deriv hdρ.deriv.symm) (hdω.congr_deriv hdω.deriv.symm) hρ' hω').2 hP0⟩

/-- Strict upper crossing obstruction for $\rho'(y) y / \rho(y) < -m / (2 - \gamma)$ when
$Q_m^\pm(\omega(y_1)) < 0$. -/
theorem rho_ratio_strict_upper_at_crossing {γ m y_star b y₁ : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy_pos : 0 < y_star)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω)
    (hsup : IsSupersonicOn γ (Set.Ioo y_star b) ρ ω)
    (hy₁ : y₁ ∈ Set.Ioo y_star b) (hω₁ : 0 < ω y₁)
    (hleft : ∀ z ∈ Set.Ioo y_star y₁, deriv ρ z * z / ρ z < -m / (2 - γ))
    (hle : deriv ρ y₁ * y₁ / ρ y₁ ≤ -m / (2 - γ))
    (hQp : rightAuxQPlus γ m (ω y₁) < 0) (hQm : rightAuxQMinus γ m (ω y₁) < 0) :
    deriv ρ y₁ * y₁ / ρ y₁ < -m / (2 - γ) := by
  have hy₁_pos : 0 < y₁ := lt_trans hy_pos hy₁.1
  have hρ₁ : 0 < ρ y₁ := ((isEulerPoissonSolOn_def.mp hsol).2.2 y₁ hy₁).2.1
  obtain ⟨hP_id₁, hden₁, hPQ⟩ := rho_ratio_identity_supersonic (m := m) hγ1 hγ2 isOpen_Ioo
    hsol hy₁ hy₁_pos (hsup y₁ hy₁)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hP0 : rightAuxP γ m y₁ (ρ y₁) (ω y₁) = 0 := by
      have h0 : deriv ρ y₁ * y₁ / ρ y₁ + m / (2 - γ) = 0 := by rw [heq, neg_div, neg_add_cancel]
      rw [hP_id₁, div_eq_zero_iff] at h0
      exact (mul_eq_zero.mp (h0.resolve_right hden₁.ne')).resolve_left
        (Real.rpow_pos_of_pos hy₁_pos _).ne'
    have hP_left : ∀ z ∈ Set.Ioo y_star y₁, rightAuxP γ m z (ρ z) (ω z) ≤ 0 := fun z hz ↦ by
      have hz_U : z ∈ Set.Ioo y_star b := ⟨hz.1, hz.2.trans hy₁.2⟩
      obtain ⟨hPz, hdenz, _⟩ := rho_ratio_identity_supersonic (m := m) hγ1 hγ2 isOpen_Ioo
        hsol hz_U (lt_trans hy_pos hz.1) (hsup z hz_U)
      have hneg : deriv ρ z * z / ρ z + m / (2 - γ) < 0 := by
        have := hleft z hz; rw [neg_div] at this; linarith
      rw [hPz, div_lt_iff₀ hdenz, zero_mul] at hneg
      exact nonpos_of_mul_nonpos_right hneg.le (Real.rpow_pos_of_pos (lt_trans hy_pos hz.1) _)
    have hd_nn := nonneg_of_hasDerivAt_of_nonpos_left hy₁.1 (hPQ hω₁.ne' hP0) hP_left hP0
    set R_val := γ * (ρ y₁) ^ (γ - 1) / y₁ ^ 2
    have hR0 : 0 ≤ R_val :=
      div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hρ₁.le _)) (sq_nonneg _)
    have hRω : R_val ≤ (ω y₁) ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hy₁_pos)]; linarith
    have hQ_neg : rightAuxQ γ m (ω y₁) R_val < 0 :=
      (rightAuxQ_le_max hR0 hRω).trans_lt (max_lt hQp hQm)
    linarith [mul_neg_of_pos_of_neg
      (div_pos (Real.rpow_pos_of_pos hy₁_pos (2 / (2 - γ))) (mul_pos hy₁_pos hω₁)) hQ_neg]

private lemma rho_ratio_strict_lower_at_crossing {γ m y_star b y₁ : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy_pos : 0 < y_star)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω)
    (hsup : IsSupersonicOn γ (Set.Ioo y_star b) ρ ω)
    (hy₁ : y₁ ∈ Set.Ioo y_star b) (hω₁ : 0 < ω y₁)
    (hleft : ∀ z ∈ Set.Ioo y_star y₁, -m / (2 - γ) < deriv ρ z * z / ρ z)
    (hge : -m / (2 - γ) ≤ deriv ρ y₁ * y₁ / ρ y₁)
    (hQp : 0 < rightAuxQPlus γ m (ω y₁)) (hQm : 0 < rightAuxQMinus γ m (ω y₁)) :
    -m / (2 - γ) < deriv ρ y₁ * y₁ / ρ y₁ := by
  have hy₁_pos : 0 < y₁ := lt_trans hy_pos hy₁.1
  have hρ₁ : 0 < ρ y₁ := ((isEulerPoissonSolOn_def.mp hsol).2.2 y₁ hy₁).2.1
  obtain ⟨hP_id₁, hden₁, hPQ⟩ := rho_ratio_identity_supersonic (m := m) hγ1 hγ2 isOpen_Ioo
    hsol hy₁ hy₁_pos (hsup y₁ hy₁)
  rcases lt_or_eq_of_le hge with hgt | heq
  · exact hgt
  · exfalso
    have hP0 : rightAuxP γ m y₁ (ρ y₁) (ω y₁) = 0 := by
      have h0 : deriv ρ y₁ * y₁ / ρ y₁ + m / (2 - γ) = 0 := by rw [← heq, neg_div, neg_add_cancel]
      rw [hP_id₁, div_eq_zero_iff] at h0
      exact (mul_eq_zero.mp (h0.resolve_right hden₁.ne')).resolve_left
        (Real.rpow_pos_of_pos hy₁_pos _).ne'
    have hP_left : ∀ z ∈ Set.Ioo y_star y₁, 0 ≤ rightAuxP γ m z (ρ z) (ω z) := fun z hz ↦ by
      have hz_U : z ∈ Set.Ioo y_star b := ⟨hz.1, hz.2.trans hy₁.2⟩
      obtain ⟨hPz, hdenz, _⟩ := rho_ratio_identity_supersonic (m := m) hγ1 hγ2 isOpen_Ioo
        hsol hz_U (lt_trans hy_pos hz.1) (hsup z hz_U)
      have hpos : 0 < deriv ρ z * z / ρ z + m / (2 - γ) := by
        have := hleft z hz; rw [neg_div] at this; linarith
      rw [hPz, lt_div_iff₀ hdenz, zero_mul] at hpos
      exact ((mul_pos_iff_of_pos_left (Real.rpow_pos_of_pos (lt_trans hy_pos hz.1) _)).mp hpos).le
    have hd_np := nonpos_of_hasDerivAt_of_nonneg_left hy₁.1 (hPQ hω₁.ne' hP0) hP_left hP0
    set R_val := γ * (ρ y₁) ^ (γ - 1) / y₁ ^ 2
    have hR0 : 0 ≤ R_val :=
      div_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hρ₁.le _)) (sq_nonneg _)
    have hRω : R_val ≤ (ω y₁) ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hy₁_pos)]; linarith
    have hQ_pos : 0 < rightAuxQ γ m (ω y₁) R_val :=
      (lt_min hQp hQm).trans_le (min_le_rightAuxQ hR0 hRω)
    linarith [mul_pos (div_pos (Real.rpow_pos_of_pos hy₁_pos (2 / (2 - γ)))
      (mul_pos hy₁_pos hω₁)) hQ_pos]

/-- Propagation of `RightInvariantAt` across the entire supersonic interval $(y_*, b)$ once valid
on an initial right neighborhood $(y_*, y_* + \bar\nu)$ (`\label{prop:continuationright}`). -/
theorem rightInvariantAt_of_supersonic_Ioo {γ y_star b ν_bar : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω)
    (hsup : IsSupersonicOn γ (Set.Ioo y_star b) ρ ω)
    (hν : ν_bar ∈ Set.Ioo 0 (b - y_star))
    (hinit : ∀ y ∈ Set.Ioo y_star (y_star + ν_bar),
      RightInvariantAt γ y (ρ y) (ω y) (deriv ρ y)) :
    ∀ y ∈ Set.Ioo y_star b, RightInvariantAt γ y (ρ y) (ω y) (deriv ρ y) := by
  have hy_pos : 0 < y_star := lt_trans (farFieldSonicPoint_pos hγ1 hγ2) hy.1
  set U := Set.Ioo y_star b
  obtain ⟨hρ_top, _⟩ := contDiffOn_of_isEulerPoissonSolOn_isOpen isOpen_Ioo hsol
  have hdρ_cont : ContinuousOn (deriv ρ) U :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp (hρ_top.of_le le_top)).2.continuousOn
  have hρ_cont : ContinuousOn ρ U := hsol.1.continuousOn
  have hω_cont : ContinuousOn ω U := hsol.2.1.continuousOn
  have hρ_pos_U : ∀ y ∈ U, 0 < ρ y := fun y hyU ↦
    ((isEulerPoissonSolOn_def.mp hsol).2.2 y hyU).2.1
  have hrpow_cont : ContinuousOn (fun y ↦ ρ y ^ (γ - 1)) U := fun y hyU ↦
    (Real.continuousAt_rpow_const _ _ (Or.inl (hρ_pos_U y hyU).ne')).continuousWithinAt.comp
      (hρ_cont y hyU) (mapsTo_univ _ _)
  have hopen_inv : IsOpen {y ∈ U | RightInvariantAt γ y (ρ y) (ω y) (deriv ρ y)} := by
    have hc2 : ContinuousOn
        (fun y ↦ 4 * π * y ^ 2 * ρ y * ω y / (4 - 3 * γ) - 2 / (2 - γ) * γ * ρ y ^ (γ - 1)) U :=
      ((((continuousOn_const.mul (continuousOn_id.pow 2)).mul hρ_cont).mul hω_cont).div_const
        _).sub (continuousOn_const.mul hrpow_cont)
    have hρdiv : ContinuousOn (fun y ↦ ρ y / y) U :=
      hρ_cont.div continuousOn_id fun y hyU ↦ (lt_trans hy_pos hyU.1).ne'
    have ho1 := hω_cont.isOpen_inter_preimage isOpen_Ioo
      (isOpen_Ioo (a := (4 - 3 * γ) / 3) (b := 2 - γ))
    have ho2 := hc2.isOpen_inter_preimage isOpen_Ioo (isOpen_Ioi (a := (0 : ℝ)))
    have ho3 := (hdρ_cont.sub
      ((continuousOn_const (c := -(4 / ((4 - 3 * γ) * (2 - γ))))).mul
        hρdiv)).isOpen_inter_preimage isOpen_Ioo (isOpen_Ioi (a := (0 : ℝ)))
    have ho4 := (((continuousOn_const (c := -(1 / (2 - γ)))).mul hρdiv).sub
      hdρ_cont).isOpen_inter_preimage isOpen_Ioo (isOpen_Ioi (a := (0 : ℝ)))
    convert (ho1.inter ho2).inter (ho3.inter ho4) using 1
    ext y; simp only [mem_inter_iff, mem_preimage, mem_Ioo, mem_Ioi, Set.mem_ofPred_eq,
      Pi.sub_apply, Pi.mul_apply, rightInvariantAt_iff, sub_pos]; tauto
  by_contra hnot
  obtain ⟨y₁, hy₁_U, hy₁_ge, hleft, hy₁_not⟩ :=
    exists_first_violation_Ioo hν hopen_inv hinit hnot
  set y₀ := y_star + ν_bar / 2
  have hy₀_lt_y₁ : y₀ < y₁ := by dsimp [y₀]; linarith [hν.1]
  have hy₁_pos : 0 < y₁ := lt_trans hy_pos hy₁_U.1
  have hρ₁ : 0 < ρ y₁ := hρ_pos_U y₁ hy₁_U
  have hIcc1 : Set.Icc y₀ y₁ ⊆ U :=
    fun z hz ↦ ⟨by dsimp [y₀] at hz; linarith [hν.1, hz.1], hz.2.trans_lt hy₁_U.2⟩
  have hweak : ∀ y ∈ Set.Icc y₀ y₁,
      (4 - 3 * γ) / 3 ≤ ω y ∧ ω y ≤ 2 - γ ∧
      0 ≤ 4 * π * y ^ 2 * ρ y * ω y / (4 - 3 * γ) - 2 / (2 - γ) * γ * ρ y ^ (γ - 1) ∧
      -4 / ((4 - 3 * γ) * (2 - γ)) ≤ deriv ρ y * y / ρ y ∧
      deriv ρ y * y / ρ y ≤ -1 / (2 - γ) := by
    intro y hy_c
    rcases lt_or_eq_of_le hy_c.2 with hlt | heq
    · have hi := hleft y ⟨by dsimp [y₀] at hy_c; linarith [hν.1, hy_c.1], hlt⟩
      have hr := (deriv_ratio_bounds_iff (lt_trans hy_pos (hIcc1 hy_c).1)
        (hρ_pos_U y (hIcc1 hy_c))).mp hi.2.2
      exact ⟨hi.1.1.le, hi.1.2.le, hi.2.1.le, hr.1.le, hr.2.le⟩
    · rw [heq]
      have hnhds := isOpen_Ioo.mem_nhds hy₁_U
      have hω_t : Tendsto ω (𝓝[<] y₁) (𝓝 (ω y₁)) :=
        (hω_cont.continuousAt hnhds).tendsto.mono_left nhdsWithin_le_nhds
      have hρ_t : Tendsto ρ (𝓝[<] y₁) (𝓝 (ρ y₁)) :=
        (hρ_cont.continuousAt hnhds).tendsto.mono_left nhdsWithin_le_nhds
      have hdρ_t : Tendsto (deriv ρ) (𝓝[<] y₁) (𝓝 (deriv ρ y₁)) :=
        (hdρ_cont.continuousAt hnhds).tendsto.mono_left nhdsWithin_le_nhds
      have hrp_t : Tendsto (fun z ↦ ρ z ^ (γ - 1)) (𝓝[<] y₁) (𝓝 (ρ y₁ ^ (γ - 1))) :=
        (hrpow_cont.continuousAt hnhds).tendsto.mono_left nhdsWithin_le_nhds
      have hy_t : Tendsto (fun z : ℝ ↦ z) (𝓝[<] y₁) (𝓝 y₁) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hcomp_t : Tendsto
          (fun z ↦ 4 * π * z ^ 2 * ρ z * ω z / (4 - 3 * γ) - 2 / (2 - γ) * γ * ρ z ^ (γ - 1))
          (𝓝[<] y₁)
          (𝓝 (4 * π * y₁ ^ 2 * ρ y₁ * ω y₁ / (4 - 3 * γ) -
            2 / (2 - γ) * γ * ρ y₁ ^ (γ - 1))) :=
        (((((tendsto_const_nhds.mul (hy_t.pow 2)).mul hρ_t).mul
          hω_t).div_const (4 - 3 * γ)).sub (tendsto_const_nhds.mul hrp_t))
      have hrat_t := (hdρ_t.mul hy_t).div hρ_t hρ₁.ne'
      have hev := Ioo_mem_nhdsLT hy₁_U.1
      have hrat_ev : ∀ z ∈ Set.Ioo y_star y₁,
          -4 / ((4 - 3 * γ) * (2 - γ)) < deriv ρ z * z / ρ z ∧
            deriv ρ z * z / ρ z < -1 / (2 - γ) := fun z hz ↦
        (deriv_ratio_bounds_iff (lt_trans hy_pos hz.1)
          (hρ_pos_U z ⟨hz.1, hz.2.trans hy₁_U.2⟩)).mp (hleft z hz).2.2
      exact ⟨ge_of_tendsto hω_t (Eventually.mono hev fun z hz ↦ (hleft z hz).1.1.le),
        le_of_tendsto hω_t (Eventually.mono hev fun z hz ↦ (hleft z hz).1.2.le),
        ge_of_tendsto hcomp_t (Eventually.mono hev fun z hz ↦ (hleft z hz).2.1.le),
        ge_of_tendsto hrat_t (Eventually.mono hev fun z hz ↦ (hrat_ev z hz).1.le),
        le_of_tendsto hrat_t (Eventually.mono hev fun z hz ↦ (hrat_ev z hz).2.le)⟩
  have hy₀_mem : y₀ ∈ Set.Ioo y_star y₁ := ⟨by dsimp [y₀]; linarith [hν.1], hy₀_lt_y₁⟩
  -- 1. Strict lower bound on ω(y₁)
  have hω_gt₁ : (4 - 3 * γ) / 3 < ω y₁ := by
    have hle := le_of_hasDerivAt_nonneg_Icc
      (g := fun z ↦ z ^ 3 * (ω z - (4 - 3 * γ) / 3))
      (g' := fun z ↦ -z ^ 3 * (ω z / ρ z) * deriv ρ z) hy₀_lt_y₁
      (fun z hz ↦ by
        have hz_pos : 0 < z := lt_trans hy_pos (hIcc1 hz).1
        have hdω := hasDerivAt_omega_invariance1 hsol (isOpen_Ioo.mem_nhds (hIcc1 hz))
        refine ((hasDerivAt_pow 3 z).mul (hdω.sub_const _)).congr_deriv ?_
        field_simp [hz_pos.ne']; ring)
      (fun z hz ↦ by
        have hz_pos : 0 < z := lt_trans hy_pos (hIcc1 hz).1
        have hρz : 0 < ρ z := hρ_pos_U z (hIcc1 hz)
        have hw := hweak z hz
        have hdρ_neg : deriv ρ z < 0 := by
          have hneg : deriv ρ z * z / ρ z < 0 :=
            lt_of_le_of_lt hw.2.2.2.2 (div_neg_of_neg_of_pos (by norm_num) (by linarith))
          have hmul : deriv ρ z * z < 0 := (div_lt_iff₀ hρz).mp hneg |>.trans_eq (zero_mul _)
          nlinarith
        have := mul_neg_of_pos_of_neg
          (mul_pos (pow_pos hz_pos 3) (div_pos (lt_of_lt_of_le (by linarith) hw.1) hρz)) hdρ_neg
        linarith)
    have h0_pos : 0 < y₀ ^ 3 * (ω y₀ - (4 - 3 * γ) / 3) :=
      mul_pos (pow_pos (lt_trans hy_pos hy₀_mem.1) 3) (sub_pos.mpr (hleft y₀ hy₀_mem).1.1)
    linarith [(mul_pos_iff_of_pos_left (pow_pos hy₁_pos 3)).mp (h0_pos.trans_le hle)]
  -- 2. Strict upper bound on ω(y₁)
  have hω_lt₁ : ω y₁ < 2 - γ := by
    let A : ℝ → ℝ := fun z ↦ ((4 - 3 * γ) / (2 - γ)) / z -
      (ω z / z) * ((γ - 1) * z ^ 2 * (2 * ω z / (2 - γ) + 1) / epG γ z (ρ z) (ω z))
    have hA_cont : ContinuousOn A (Set.Icc y₀ y₁) := by
      have hG_c : ContinuousOn (fun z ↦ epG γ z (ρ z) (ω z)) (Set.Icc y₀ y₁) :=
        ((continuousOn_const.mul (hrpow_cont.mono hIcc1)).sub
          ((continuousOn_id.pow 2).mul ((hω_cont.mono hIcc1).pow 2))).congr
          fun z _ ↦ (epG_def γ z (ρ z) (ω z)).symm
      have hne0 : ∀ z ∈ Set.Icc y₀ y₁, z ≠ 0 := fun z hz ↦ (lt_trans hy_pos (hIcc1 hz).1).ne'
      exact (continuousOn_const.div continuousOn_id hne0).sub <|
        ((hω_cont.mono hIcc1).div continuousOn_id hne0).mul <|
          ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
            (((continuousOn_const.mul (hω_cont.mono hIcc1)).div_const _).add
              continuousOn_const)).div hG_c fun z hz ↦ (hsup z (hIcc1 hz)).ne
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
    have hle := le_of_hasDerivAt_nonneg_Icc
      (g := fun z ↦ Real.exp (K * z) * (2 - γ - ω z))
      (g' := fun z ↦ Real.exp (K * z) * ((K - A z) * (2 - γ - ω z) -
        (ω z / z) * ((4 * π * z ^ 2 * ρ z * ω z / (4 - 3 * γ) -
          2 / (2 - γ) * γ * ρ z ^ (γ - 1)) / epG γ z (ρ z) (ω z)))) hy₀_lt_y₁
      (fun z hz ↦ by
        have hd_e : HasDerivAt (fun t ↦ Real.exp (K * t)) (Real.exp (K * z) * K) z := by
          simpa [mul_comm] using ((hasDerivAt_id z).const_mul K).exp
        refine (hd_e.mul (hasDerivAt_two_sub_gamma_sub_omega (by linarith) hsol
          (isOpen_Ioo.mem_nhds (hIcc1 hz)))).congr_deriv ?_
        dsimp [A]; ring)
      (fun z hz ↦ by
        have hz_pos : 0 < z := lt_trans hy_pos (hIcc1 hz).1
        have hw := hweak z hz
        have hKA : 0 ≤ K - A z := by linarith [(le_abs_self (A z)).trans (hK z hz)]
        have ht1 : 0 ≤ (K - A z) * (2 - γ - ω z) := mul_nonneg hKA (sub_nonneg.mpr hw.2.1)
        have ht2 := mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (lt_of_lt_of_le (by linarith) hw.1).le hz_pos.le)
          (div_nonpos_of_nonneg_of_nonpos hw.2.2.1 (hsup z (hIcc1 hz)).le)
        exact mul_nonneg (Real.exp_pos _).le (by linarith))
    have h0_pos : 0 < Real.exp (K * y₀) * (2 - γ - ω y₀) :=
      mul_pos (Real.exp_pos _) (sub_pos.mpr (hleft y₀ hy₀_mem).1.2)
    linarith [(mul_pos_iff_of_pos_left (Real.exp_pos (K * y₁))).mp (h0_pos.trans_le hle)]
  -- 3. Strict positivity of far-field comparison term at y₁
  have hω₁_pos : 0 < ω y₁ := lt_trans (by linarith) hω_gt₁
  have hγpos : 0 < γ := by linarith
  have hcomp_pos₁ :
      0 < 4 * π * y₁ ^ 2 * ρ y₁ * ω y₁ / (4 - 3 * γ) - 2 / (2 - γ) * γ * ρ y₁ ^ (γ - 1) := by
    have hpre₁ : 0 < γ * ρ y₁ ^ (γ - 1) := mul_pos hγpos (Real.rpow_pos_of_pos hρ₁ _)
    have hmul₁ := mul_farFieldCompF_eq (y := y₁) (ω := ω y₁) hγpos hρ₁
    have hf_ge : 0 ≤ farFieldCompF γ y₁ (ρ y₁) (ω y₁) := nonneg_of_mul_nonneg_right
      (hmul₁.symm ▸ (hweak y₁ ⟨hy₀_lt_y₁.le, le_rfl⟩).2.2.1) hpre₁
    rcases lt_or_eq_of_le hf_ge with hf_gt | hf0
    · exact hmul₁ ▸ mul_pos hpre₁ hf_gt
    · exfalso
      have hd_le := nonpos_of_hasDerivAt_of_nonneg_left hy₁_U.1
        (hasDerivAt_farFieldCompF hγ1 hγ2 hsol (isOpen_Ioo.mem_nhds hy₁_U))
        (fun z hz ↦ nonneg_of_mul_nonneg_right
          ((mul_farFieldCompF_eq (y := z) (ω := ω z) hγpos
            (hρ_pos_U z ⟨hz.1, hz.2.trans hy₁_U.2⟩)).symm ▸ (hleft z hz).2.1.le)
          (mul_pos hγpos (Real.rpow_pos_of_pos (hρ_pos_U z ⟨hz.1, hz.2.trans hy₁_U.2⟩) _)))
        hf0.symm
      have hf_eq : 4 * π / (γ * (4 - 3 * γ)) * y₁ ^ 2 * ω y₁ * ρ y₁ ^ (2 - γ) = 2 / (2 - γ) := by
        have := hf0.symm; rw [farFieldCompF_def] at this; linarith
      rw [← hf0, zero_mul, zero_mul, zero_add, hf_eq] at hd_le
      have h1 : 0 < 1 - (γ - 1) * (2 / (2 - γ)) := by
        have h2g : 0 < 2 - γ := by linarith
        rw [show 1 - (γ - 1) * (2 / (2 - γ)) = (4 - 3 * γ) / (2 - γ) by field_simp [h2g.ne']; ring]
        exact div_pos (by linarith) h2g
      have h2 := mul_neg_of_pos_of_neg (by linarith : 0 < γ - 1)
        (div_neg_of_pos_of_neg (mul_pos (mul_pos (mul_pos (sq_pos_of_pos hy₁_pos) hω₁_pos)
          (by linarith : 0 < γ - 1)) (add_pos (div_pos (by linarith : 0 < 2 * ω y₁)
          (by linarith : 0 < 2 - γ)) one_pos)) (hsup y₁ hy₁_U))
      have hpre_f : 0 < 4 * π / (γ * (4 - 3 * γ)) * y₁ * ρ y₁ ^ (2 - γ) :=
        mul_pos (mul_pos (div_pos (by positivity) (mul_pos hγpos (by linarith))) hy₁_pos)
          (Real.rpow_pos_of_pos hρ₁ _)
      have hbrac : 0 < 1 - (γ - 1) * (2 / (2 - γ)) -
          (γ - 1) * (y₁ ^ 2 * ω y₁ * (γ - 1) * (2 * ω y₁ / (2 - γ) + 1) /
            epG γ y₁ (ρ y₁) (ω y₁)) := by linarith
      linarith [mul_pos hpre_f (mul_pos (by linarith : 0 < 2 - γ - ω y₁) hbrac)]
  -- 4 & 5. Strict upper and lower bounds on deriv ρ y₁
  have hω₁_Icc : ω y₁ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ) := ⟨hω_gt₁.le, hω_lt₁.le⟩
  obtain ⟨δ₀, hδ₀, hQp_all⟩ := rightAuxQPlus_neg hγ1 hγ2
  have hm1_mem : (1 : ℝ) ∈ Set.Icc 1 (2 * γ / (γ + 1) + δ₀) := by
    refine ⟨le_rfl, ?_⟩
    have : 1 < 2 * γ / (γ + 1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
    linarith
  have hr_hi₁ := rho_ratio_strict_upper_at_crossing (m := 1) hγ1 hγ2 hy_pos hsol hsup hy₁_U
    hω₁_pos (fun z hz ↦ ((deriv_ratio_bounds_iff (lt_trans hy_pos hz.1)
      (hρ_pos_U z ⟨hz.1, hz.2.trans hy₁_U.2⟩)).mp (hleft z hz).2.2).2)
    (hweak y₁ ⟨hy₀_lt_y₁.le, le_rfl⟩).2.2.2.2
    (hQp_all (ω y₁) hω₁_Icc 1 hm1_mem) (rightAuxQMinus_one_neg hγ1 hγ2 hω₁_Icc.1 hω₁_Icc.2)
  obtain ⟨hQcp, hQcm⟩ := qm_critical_pos hγ1 hγ2 hω₁_Icc
  have hmc : -(4 / (4 - 3 * γ)) / (2 - γ) = -4 / ((4 - 3 * γ) * (2 - γ)) := by
    rw [neg_div, div_div, ← neg_div]
  have hr_lo₁ := hmc ▸ rho_ratio_strict_lower_at_crossing (m := 4 / (4 - 3 * γ)) hγ1 hγ2 hy_pos
    hsol hsup hy₁_U hω₁_pos
    (fun z hz ↦ hmc.symm ▸ ((deriv_ratio_bounds_iff (lt_trans hy_pos hz.1)
      (hρ_pos_U z ⟨hz.1, hz.2.trans hy₁_U.2⟩)).mp (hleft z hz).2.2).1)
    (hmc.symm ▸ (hweak y₁ ⟨hy₀_lt_y₁.le, le_rfl⟩).2.2.2.1) hQcp hQcm
  exact hy₁_not ⟨⟨hω_gt₁, hω_lt₁⟩, hcomp_pos₁,
    (deriv_ratio_bounds_iff hy₁_pos hρ₁).mpr ⟨hr_lo₁, hr_hi₁⟩⟩

/-- Strict velocity monotonicity $\omega'(y) > 0$ and $\omega(y) > \omega_0(\gamma, y_*)$ across
any supersonic interval $(y_*, b)$ for $y_* \in (y_f(\gamma), y_F(\gamma)]$
(`\label{lemma:rightmonotonicity}`). -/
theorem deriv_omega_pos_of_supersonic_Ioo {γ y_star b : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) (hb : y_star < b)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω)
    (hsup : IsSupersonicOn γ (Set.Ioo y_star b) ρ ω)
    (hinv : ∀ y ∈ Set.Ioo y_star b, RightInvariantAt γ y (ρ y) (ω y) (deriv ρ y))
    (hCω : ContDiffOn ℝ 1 ω (Set.Ico y_star b))
    (hω0 : ω y_star = sonicOmega0 γ y_star)
    (hdω0 : HasDerivWithinAt ω (lphOmega1 γ y_star) (Set.Ici y_star) y_star) :
    ∀ y ∈ Set.Ioo y_star b, 0 < deriv ω y ∧ sonicOmega0 γ y_star < ω y := by
  have hy_pos : 0 < y_star := lt_trans (farFieldSonicPoint_pos hγ1 hγ2) hy.1
  set r := (b - y_star) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  set I := Set.Icc y_star (y_star + r)
  have hI_sub : I ⊆ Set.Ico y_star b :=
    fun z hz ↦ ⟨hz.1, by linarith [hz.2, show r = (b - y_star) / 2 from rfl]⟩
  have hab : y_star < y_star + r := by linarith
  have hud := uniqueDiffOn_Icc hab
  have hdω_ystar : derivWithin ω I y_star = lphOmega1 γ y_star :=
    (hdω0.mono Icc_subset_Ici_self).derivWithin (hud y_star ⟨le_rfl, hab.le⟩)
  have hω1_pos : 0 < lphOmega1 γ y_star := by
    rw [lphOmega1_def]; exact div_pos (lphW1_pos hγ1 hγ2 hy.1 hy.2) hy_pos
  have hev_pos := (tendsto_order.mp (hdω_ystar ▸ tendsto_nhdsGT_of_continuousOn_Icc hab
    ((hCω.mono hI_sub).continuousOn_derivWithin hud le_rfl))).1 0 hω1_pos
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
  set ν₁ := min (r / 2) ε
  have hν₁_mem : ν₁ ∈ Set.Ioo 0 (b - y_star) :=
    ⟨lt_min (half_pos hr) hε,
      by linarith [min_le_left (r / 2) ε, show r = (b - y_star) / 2 from rfl]⟩
  have hinit_ω' : ∀ z ∈ Set.Ioo y_star (y_star + ν₁), 0 < deriv ω z := fun z hz ↦ by
    have hz_in : z ∈ Metric.ball y_star ε ∩ Set.Ioi y_star :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
          linarith [hz.2, min_le_right (r / 2) ε], hz.1⟩
    have hI_nhds : I ∈ 𝓝 z := Icc_mem_nhds hz.1 (by linarith [hz.2, min_le_left (r / 2) ε])
    have hz_pos : 0 < derivWithin ω I z := hball hz_in
    rwa [derivWithin_of_mem_nhds hI_nhds] at hz_pos
  obtain ⟨_, hω_top⟩ := contDiffOn_of_isEulerPoissonSolOn_isOpen isOpen_Ioo hsol
  have hω1_inf := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp (hω_top.of_le le_top)
  have hdω_cont : ContinuousOn (deriv ω) (Set.Ioo y_star b) := hω1_inf.2.continuousOn
  have hdω_all : ∀ z ∈ Set.Ioo y_star b, 0 < deriv ω z := by
    by_contra hnot
    obtain ⟨y₀, hy₀_U, _, hleft_pos, hy₀_not⟩ := exists_first_violation_Ioo hν₁_mem
      (hdω_cont.isOpen_inter_preimage isOpen_Ioo (isOpen_Ioi (a := (0 : ℝ)))) hinit_ω' hnot
    have hlt_t : Tendsto (deriv ω) (𝓝[<] y₀) (𝓝 (deriv ω y₀)) :=
      (hdω_cont.continuousAt (isOpen_Ioo.mem_nhds hy₀_U)).tendsto.mono_left nhdsWithin_le_nhds
    have hdω_ge0 : 0 ≤ deriv ω y₀ :=
      ge_of_tendsto hlt_t
        (Eventually.mono (Ioo_mem_nhdsLT hy₀_U.1) fun z hz ↦ (hleft_pos z hz).le)
    have hdω_zero : deriv ω y₀ = 0 := le_antisymm (not_lt.mp hy₀_not) hdω_ge0
    have hω2_inf := (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp hω1_inf.2
    have hd2ω_at : HasDerivAt (deriv ω) (deriv (deriv ω) y₀) y₀ :=
      ((hω2_inf.1 y₀ hy₀_U).differentiableAt (isOpen_Ioo.mem_nhds hy₀_U)).hasDerivAt
    have hd2_le := nonpos_of_hasDerivAt_of_nonneg_left hy₀_U.1 hd2ω_at
      (fun z hz ↦ (hleft_pos z hz).le) hdω_zero
    have hd2_pos := deriv_deriv_omega_pos_of_supersonic hγ1 hγ2 isOpen_Ioo
      (fun z hz ↦ lt_trans hy_pos hz.1) hsol hy₀_U (hinv y₀ hy₀_U).1 (hsup y₀ hy₀_U) hdω_zero
    linarith
  intro y hy_mem
  refine ⟨hdω_all y hy_mem, ?_⟩
  obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope ω hy_mem.1
    (hCω.continuousOn.mono fun z hz ↦ ⟨hz.1, hz.2.trans_lt hy_mem.2⟩)
    (fun z hz ↦ ((hasDerivAt_of_isEulerPoissonSolOn_nhds hsol
      (isOpen_Ioo.mem_nhds ⟨hz.1, hz.2.trans hy_mem.2⟩)).2).differentiableAt
      |>.differentiableWithinAt)
  have hc_pos : 0 < deriv ω c := hdω_all c ⟨hc.1, hc.2.trans hy_mem.2⟩
  rw [hsl, div_pos_iff_of_pos_right (sub_pos.mpr hy_mem.1), hω0] at hc_pos; linarith

/-- Combined supersonic continuation invariants and strict velocity monotonicity on $(y_*, b)$. -/
theorem trajectory_invariants_and_omega_gt {γ y_star b : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) (hb : y_star < b)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω)
    (hsup : IsSupersonicOn γ (Set.Ioo y_star b) ρ ω)
    (hCρ : ContDiffOn ℝ 1 ρ (Set.Ico y_star b)) (hCω : ContDiffOn ℝ 1 ω (Set.Ico y_star b))
    (hρ0 : ρ y_star = sonicRho0 γ y_star) (hω0 : ω y_star = sonicOmega0 γ y_star)
    (hdρ0 : HasDerivWithinAt ρ (lphRho1 γ y_star) (Set.Ici y_star) y_star)
    (hdω0 : HasDerivWithinAt ω (lphOmega1 γ y_star) (Set.Ici y_star) y_star) :
    ∀ y ∈ Set.Ioo y_star b, RightInvariantAt γ y (ρ y) (ω y) (deriv ρ y) ∧
      0 < deriv ω y ∧ sonicOmega0 γ y_star < ω y := by
  set r := (b - y_star) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hsub : Set.Icc y_star (y_star + r) ⊆ Set.Ico y_star b :=
    fun z hz ↦ ⟨hz.1, by linarith [hz.2, show r = (b - y_star) / 2 from rfl]⟩
  obtain ⟨ν_bar, hν_bar, hinit⟩ := exists_right_initial_nhd hγ1 hγ2 hy hr
    (hCρ.mono hsub) (hCω.mono hsub) hρ0 hω0 hdρ0 hdω0
  have hν_mem : ν_bar ∈ Set.Ioo 0 (b - y_star) :=
    ⟨hν_bar.1, by linarith [hν_bar.2, show r = (b - y_star) / 2 from rfl]⟩
  have hinv := rightInvariantAt_of_supersonic_Ioo hγ1 hγ2 hy hsol hsup hν_mem hinit
  have hmon := deriv_omega_pos_of_supersonic_Ioo hγ1 hγ2 hy hb hsol hsup hinv hCω hω0 hdω0
  exact fun y hyU ↦ ⟨hinv y hyU, hmon y hyU⟩

/-- Propagation of $\frac{\rho'(y) y}{\rho(y)} < -\frac{m}{2 - \gamma}$ across $(y_*, b)$ whenever
$\mathrm{lphR1}(\gamma, y_*) < -\frac{m}{2 - \gamma}$ and $Q_m^+(\omega), Q_m^-(\omega) < 0$ along
the trajectory. -/
theorem rho_ratio_lt_of_qpm_neg_on_Ioo {γ m y_star b : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) (hb : y_star < b)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω)
    (hsup : IsSupersonicOn γ (Set.Ioo y_star b) ρ ω)
    (hCρ : ContDiffOn ℝ 1 ρ (Set.Ico y_star b)) (hρ0 : ρ y_star = sonicRho0 γ y_star)
    (hdρ0 : HasDerivWithinAt ρ (lphRho1 γ y_star) (Set.Ici y_star) y_star)
    (hR1_lt : lphR1 γ y_star < -m / (2 - γ))
    (hQp : ∀ y ∈ Set.Ioo y_star b, rightAuxQPlus γ m (ω y) < 0)
    (hQm : ∀ y ∈ Set.Ioo y_star b, rightAuxQMinus γ m (ω y) < 0)
    (hω_pos : ∀ y ∈ Set.Ioo y_star b, 0 < ω y) :
    ∀ y ∈ Set.Ioo y_star b, deriv ρ y * y / ρ y < -m / (2 - γ) := by
  have hy_pos : 0 < y_star := lt_trans (farFieldSonicPoint_pos hγ1 hγ2) hy.1
  set r := (b - y_star) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  set I := Set.Icc y_star (y_star + r)
  have hrat_t := tendsto_deriv_ratio_nhdsGT hγ1 hγ2 hy hr
    (hCρ.mono fun z hz ↦ ⟨hz.1, by linarith [hz.2, show r = (b - y_star) / 2 from rfl]⟩) hρ0 hdρ0
  obtain ⟨ε, hε, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp ((tendsto_order.mp hrat_t).2 (-m / (2 - γ)) hR1_lt)
  set ν₁ := min (r / 2) ε
  have hν₁_mem : ν₁ ∈ Set.Ioo 0 (b - y_star) :=
    ⟨lt_min (half_pos hr) hε,
      by linarith [min_le_left (r / 2) ε, show r = (b - y_star) / 2 from rfl]⟩
  have hinit : ∀ z ∈ Set.Ioo y_star (y_star + ν₁), deriv ρ z * z / ρ z < -m / (2 - γ) := by
    intro z hz
    have hlt : derivWithin ρ I z * z / ρ z < -m / (2 - γ) := hball
      ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
          linarith [hz.2, min_le_right (r / 2) ε], hz.1⟩
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 (by linarith [hz.2, min_le_left (r / 2) ε]))]
      at hlt
  obtain ⟨hρ_top, _⟩ := contDiffOn_of_isEulerPoissonSolOn_isOpen isOpen_Ioo hsol
  have hdρ_cont : ContinuousOn (deriv ρ) (Set.Ioo y_star b) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).mp (hρ_top.of_le le_top)).2.continuousOn
  have hrat_cont : ContinuousOn (fun z ↦ deriv ρ z * z / ρ z) (Set.Ioo y_star b) :=
    (hdρ_cont.mul continuousOn_id).div hsol.1.continuousOn
      fun z hzU ↦ ((isEulerPoissonSolOn_def.mp hsol).2.2 z hzU).2.1.ne'
  by_contra hnot
  obtain ⟨y₁, hy₁_U, _, hleft, hy₁_not⟩ := exists_first_violation_Ioo hν₁_mem
    (hrat_cont.isOpen_inter_preimage isOpen_Ioo (isOpen_Iio (a := -m / (2 - γ)))) hinit hnot
  have hle : deriv ρ y₁ * y₁ / ρ y₁ ≤ -m / (2 - γ) :=
    le_of_tendsto ((hrat_cont.continuousAt (isOpen_Ioo.mem_nhds hy₁_U)).tendsto.mono_left
      nhdsWithin_le_nhds) (Eventually.mono (Ioo_mem_nhdsLT hy₁_U.1) fun z hz ↦ (hleft z hz).le)
  exact hy₁_not (rho_ratio_strict_upper_at_crossing hγ1 hγ2 hy_pos hsol hsup hy₁_U
    (hω_pos y₁ hy₁_U) hleft hle (hQp y₁ hy₁_U) (hQm y₁ hy₁_U))

/-- Sonic negativity $Q_m^-(\omega_0(\gamma, y_*)) < 0$ whenever $m > 1$ and
$\mathrm{lphR1}(\gamma, y_*) < -\frac{m}{2 - \gamma}$. -/
theorem rightAuxQMinus_sonicOmega0_neg {γ m y_star : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hR1_lt : lphR1 γ y_star < -m / (2 - γ)) (hm1 : 1 < m) :
    rightAuxQMinus γ m (sonicOmega0 γ y_star) < 0 := by
  set ω₀ := sonicOmega0 γ y_star
  have hω₀_mem : ω₀ ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ) := by
    have hm := sonicOmega0_mem_Icc hγ1 hγ2 hy
    rwa [friedmanOmega_def, farFieldOmega_def] at hm
  have hω₀_pos : 0 < ω₀ := by linarith [hω₀_mem.1]
  have hlt_R2 : -m / (2 - γ) < sonicBranchR2 γ ω₀ :=
    (div_lt_div_of_pos_right (by linarith) (by linarith)).trans
      (sonicBranchR1_lt_neg_one_div_and_lt_R2 hγ1 hγ2 hω₀_mem).2
  have hquad : 0 < sonicRQuad γ ω₀ (-m / (2 - γ)) :=
    (sonicRQuad_pos_iff hγ1 hγ2 hω₀_mem).mpr ⟨by simpa [lphR1_def, ω₀] using hR1_lt, hlt_R2⟩
  rw [rightAuxQMinus_eq_neg_omega_mul_sonicRQuad (by linarith) hω₀_pos.ne']; nlinarith

/-- Derivative of $t^p \rho(t)$ along a non-sonic Euler-Poisson trajectory. -/
theorem hasDerivAt_rpow_mul_rho {γ p z : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ U ρ ω) (hU : U ∈ 𝓝 z) (hz : 0 < z) :
    HasDerivAt (fun t ↦ t ^ p * ρ t) (z ^ (p - 1) * ρ z * (p + deriv ρ z * z / ρ z)) z := by
  have hρz : 0 < ρ z := ((isEulerPoissonSolOn_def.mp hsol).2.2 z (mem_of_mem_nhds hU)).2.1
  have hd_z := (hasDerivAt_of_isEulerPoissonSolOn_nhds hsol hU).1.differentiableAt.hasDerivAt
  refine ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hz.ne')).mul hd_z).congr_deriv ?_
  rw [Real.rpow_sub_one hz.ne']; field_simp [hz.ne', hρz.ne']

/-- Pointwise absolute-value bounds on $\frac{d\rho}{z \rho}$ and
$\frac{d\rho}{\rho} + \frac{2}{2 - \gamma}\frac{1}{z}$ under `RightInvariantAt`. -/
theorem abs_deriv_rho_bounds {γ y_star z ρ ω dρ : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy_pos : 0 < y_star) (hz_gt : y_star < z) (hρ : 0 < ρ)
    (hinv : RightInvariantAt γ z ρ ω dρ) :
    |dρ / (z * ρ)| ≤ (4 / ((4 - 3 * γ) * (2 - γ))) / y_star ^ 2 ∧
      |dρ / ρ + 2 / (2 - γ) * (1 / z)| ≤
        (4 / ((4 - 3 * γ) * (2 - γ)) + 2 / (2 - γ)) / y_star := by
  have h2g : 0 < 2 - γ := by linarith
  have h43 : 0 < 4 - 3 * γ := by linarith
  have hz_pos : 0 < z := lt_trans hy_pos hz_gt
  set α := 4 / ((4 - 3 * γ) * (2 - γ))
  have hα_pos : 0 < α := div_pos (by norm_num) (mul_pos h43 h2g)
  have hr := (deriv_ratio_bounds_iff hz_pos hρ).mp hinv.2.2
  have habs : |dρ * z / ρ| ≤ α := abs_le.mpr ⟨by dsimp [α]; rw [neg_div] at hr; linarith [hr.1],
    by linarith [hr.2, div_neg_of_neg_of_pos (show (-1 : ℝ) < 0 by norm_num) h2g, hα_pos]⟩
  refine ⟨?_, ?_⟩
  · rw [show dρ / (z * ρ) = (dρ * z / ρ) / z ^ 2 by field_simp [hz_pos.ne', hρ.ne'],
      abs_div, abs_of_pos (sq_pos_of_pos hz_pos)]
    exact (div_le_div_of_nonneg_right habs (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left hα_pos.le (sq_pos_of_pos hy_pos) (by nlinarith))
  · rw [show dρ / ρ + 2 / (2 - γ) * (1 / z) = (dρ * z / ρ + 2 / (2 - γ)) / z by
      field_simp [hz_pos.ne', hρ.ne'], abs_div, abs_of_pos hz_pos]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add habs (abs_of_pos (div_pos two_pos h2g)).le)) hz_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hy_pos hz_gt.le)

/-- Linear upper bound $Q_m^-(\omega) - Q_{m_0}^-(\omega) \le 12 (m - m_0)$ on
$\omega \in [\frac{4 - 3\gamma}{3}, 2 - \gamma]$ and $m \in [m_0, m_0 + 1]$ ($m_0 \le 2$). -/
theorem rightAuxQMinus_sub_le_twelve {γ m₀ m ω : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hm₀_hi : m₀ ≤ 2)
    (hω : ω ∈ Set.Icc ((4 - 3 * γ) / 3) (2 - γ)) (hm_lo : m₀ ≤ m) (hm_hi : m ≤ m₀ + 1) :
    rightAuxQMinus γ m ω - rightAuxQMinus γ m₀ ω ≤ 12 * (m - m₀) := by
  have h2g : 0 < 2 - γ := by linarith
  have hw0 : 0 ≤ ω := by linarith [hω.1]
  have hdiff : rightAuxQMinus γ m ω - rightAuxQMinus γ m₀ ω =
      (m - m₀) * (ω ^ 2 / (2 - γ) ^ 2 *
        (((γ + 1) * (m + m₀) + 8 * γ - 16) * ω + (9 - 7 * γ) * (2 - γ))) := by
    rw [rightAuxQMinus_def, rightAuxQMinus_def, rightAuxQ_def, rightAuxQ_def]
    field_simp [h2g.ne']; ring
  have hq_nn : 0 ≤ ω ^ 2 / (2 - γ) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hq_le1 : ω ^ 2 / (2 - γ) ^ 2 ≤ 1 :=
    (div_le_one (sq_pos_of_pos h2g)).mpr (by nlinarith [hω.2])
  have hc1 : (γ + 1) * (m + m₀) + 8 * γ - 16 ≤ 10 := by nlinarith
  have hc2 : ((γ + 1) * (m + m₀) + 8 * γ - 16) * ω + (9 - 7 * γ) * (2 - γ) ≤ 12 := by
    nlinarith [hω.2]
  have hprod : ω ^ 2 / (2 - γ) ^ 2 *
      (((γ + 1) * (m + m₀) + 8 * γ - 16) * ω + (9 - 7 * γ) * (2 - γ)) ≤ 12 := by nlinarith
  rw [hdiff]; nlinarith [hprod]

/-- Factorization $h(\rho, \omega) = \frac{4\pi\omega}{4 - 3\gamma}(f_1(\omega) - \rho)$ for
$\omega \ne 0$. -/
theorem epH_eq_mul_sub_sonicDensityOfOmega {γ ρ ω : ℝ} (hγ2 : γ < 4 / 3) (hω : ω ≠ 0) :
    epH γ ρ ω = 4 * π * ω / (4 - 3 * γ) * (sonicDensityOfOmega γ ω - ρ) := by
  have h43 : 4 - 3 * γ ≠ 0 := by linarith
  have hc : 4 * π * ω / (4 - 3 * γ) * sonicDensityOfOmega γ ω =
      2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ) := by
    rw [sonicDensityOfOmega_def]; field_simp [h43, hω, Real.pi_ne_zero]
  rw [epH_def]; linear_combination -hc

end RightPropagation

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness at $\gamma = \frac{7}{6}$ and $y_* = y_F(\frac{7}{6})$:
strict sonic far-field comparison positivity (`sonic_farFieldComp_pos`), inhabited
`RightInvariantAt` on a right neighborhood of $y_F(\frac{7}{6})$ (`exists_right_initial_nhd`),
and failure of `RightInvariantAt` on the explicit far-field profile at $y_* = y_f(\frac{7}{6})$. -/
theorem witness_sonic_farFieldComp_pos :
    let γ : ℝ := 7 / 6
    let yF : ℝ := friedmanSonicPoint γ
    0 < farFieldCompF γ yF (sonicRho0 γ yF) (sonicOmega0 γ yF) ∧
    (∃ ν_bar ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo yF (yF + ν_bar),
      RightInvariantAt γ y
        (sonicRho0 γ yF + lphRho1 γ yF * (y - yF))
        (sonicOmega0 γ yF + lphOmega1 γ yF * (y - yF))
        (deriv (fun z ↦ sonicRho0 γ yF + lphRho1 γ yF * (z - yF)) y)) ∧
    ¬ RightInvariantAt γ 1 (farFieldRho γ 1) (farFieldOmega γ) (deriv (farFieldRho γ) 1) := by
  dsimp only
  have hγ1 : (1 : ℝ) < 7 / 6 := by norm_num
  have hγ2 : (7 / 6 : ℝ) < 4 / 3 := by norm_num
  set yF := friedmanSonicPoint (7 / 6)
  have hyF_mem : yF ∈ Set.Ioc (farFieldSonicPoint (7 / 6)) (friedmanSonicPoint (7 / 6)) :=
    ⟨farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2, le_rfl⟩
  refine ⟨(sonic_farFieldComp_pos hγ1 hγ2 hyF_mem).2, ?_, ?_⟩
  · refine exists_right_initial_nhd hγ1 hγ2 hyF_mem zero_lt_one
      (by fun_prop) (by fun_prop) (by ring) (by ring) ?_ ?_
    · refine (((hasDerivAt_id yF).sub_const yF).const_mul (lphRho1 (7 / 6) yF)
        |>.const_add (sonicRho0 (7 / 6) yF)).hasDerivWithinAt.congr_deriv (by ring)
    · refine (((hasDerivAt_id yF).sub_const yF).const_mul (lphOmega1 (7 / 6) yF)
        |>.const_add (sonicOmega0 (7 / 6) yF)).hasDerivWithinAt.congr_deriv (by ring)
  · intro hinv
    have hlt := hinv.1.2
    rw [farFieldOmega_def] at hlt
    exact lt_irrefl _ hlt

end Witnesses

end Papers.arxiv_2107_12056

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Tadano, Yoshihiko Susuki, Atsushi
   Ishigame, "Asymptotic Assessment of Distribution Voltage Profile Using a Nonlinear ODE
   Model", arXiv:2101.09945 (v1), https://arxiv.org/abs/2101.09945, DOI:
   https://doi.org/10.1587/nolta.13.149. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09945.ExistenceSetup
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Existence and $C^1$ Regularity for the Nonlinear TPBV Problem (Theorem 3.1)

This module proves **Theorem 3.1** (``) of Haruki Tadano, Yoshihiko Susuki, and
Atsushi Ishigame, *Asymptotic Assessment of Distribution Voltage Profile Using a Nonlinear ODE
Model* (`arXiv:2101.09945v1`), completing the proof of Appendix A (``) via a
Banach contraction mapping on $C([0, L], \mathbb{R})$ for the double-integral formulation of the
reduced $(v, w)$ nonlinear TPBV problem `\eqref{eqn:ode_vw}`.

## Main declarations

- `Papers.arxiv_2101_09945.exists_eps0_forall_isReducedVWTPBVSolution`: existence of a threshold
  $\varepsilon_0 > 0$ such that `\eqref{eqn:ode_vw}` has a $C^1([0, L])$ solution $(v, w)$ with
  $v > 0$ for every $\varepsilon \in [0, \varepsilon_0]$.
- `Papers.arxiv_2101_09945.exists_eps0_forall_isNonlinearTPBVSolution`: existence of
  $\varepsilon_0 > 0$ such that the full 4D nonlinear TPBV problem has a $C^1([0, L])$ solution
  for every $\varepsilon \in (0, \varepsilon_0]$.
- `Papers.arxiv_2101_09945.exists_pos_eps_isNonlinearTPBVSolution`: **Theorem 3.1**
  (``), proving existence of $\varepsilon > 0$ admitting a $C^1([0, L])$ solution
  $(\theta, v, s, w)$ of the nonlinear TPBV problem.

## Source correspondence

- Theorem 3.1 (``, lines 425–429) & Appendix A (lines 882–944) $\leftrightarrow$
  `exists_eps0_forall_isReducedVWTPBVSolution`, `exists_eps0_forall_isNonlinearTPBVSolution`,
  `exists_pos_eps_isNonlinearTPBVSolution`

## Formalization notes

See `Papers/arxiv_2101_09945/README.md` (`## Formalization Notes`).
-/

public section

open scoped Topology NNReal Interval

namespace Papers.arxiv_2101_09945

/-! ### Clamping and Integral-Operator Contraction Helpers -/

private def clampIcc (L x : ℝ) : ℝ :=
  max 0 (min L x)

private theorem continuous_clampIcc (L : ℝ) : Continuous (clampIcc L) :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clampIcc_mem_Icc {L : ℝ} (hL : 0 ≤ L) (x : ℝ) :
    clampIcc L x ∈ Set.Icc 0 L :=
  ⟨le_max_left 0 (min L x), max_le hL (min_le_left L x)⟩

private theorem clampIcc_eq_self {L x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    clampIcc L x = x := by
  simp only [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private theorem continuous_comp_clampIcc {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) :
    Continuous (fun x ↦ f (clampIcc L x)) :=
  hf.comp_continuous (continuous_clampIcc L) (clampIcc_mem_Icc hL)

private noncomputable def clampVoltage (u : ℝ) : ℝ :=
  max (1 / 2) (min (3 / 2) u)

private theorem continuous_clampVoltage : Continuous clampVoltage :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem half_le_clampVoltage (u : ℝ) : (1 / 2 : ℝ) ≤ clampVoltage u :=
  le_max_left (1 / 2) (min (3 / 2) u)

private theorem clampVoltage_pos (u : ℝ) : 0 < clampVoltage u :=
  lt_of_lt_of_le (by norm_num) (half_le_clampVoltage u)

private theorem clampVoltage_ne_zero (u : ℝ) : clampVoltage u ≠ 0 :=
  ne_of_gt (clampVoltage_pos u)

private theorem clampVoltage_eq_self {u : ℝ} (hu : |u - 1| ≤ 1 / 2) :
    clampVoltage u = u := by
  have hbounds := abs_sub_le_iff.mp hu
  have h1 : (1 / 2 : ℝ) ≤ u := by linarith
  have h2 : u ≤ 3 / 2 := by linarith
  simp only [clampVoltage, min_eq_right h2, max_eq_right h1]

private theorem abs_clampVoltage_sub_le (u₁ u₂ : ℝ) :
    |clampVoltage u₁ - clampVoltage u₂| ≤ |u₁ - u₂| := by
  simp only [clampVoltage, max_def, min_def]
  split_ifs <;>
    (rw [abs_le]; constructor <;> linarith [le_abs_self (u₁ - u₂), neg_le_abs (u₁ - u₂)])

private theorem inv_clampVoltage_nonneg (u : ℝ) : 0 ≤ (clampVoltage u)⁻¹ :=
  inv_nonneg.mpr (clampVoltage_pos u).le

private theorem inv_clampVoltage_le_two (u : ℝ) : (clampVoltage u)⁻¹ ≤ 2 := by
  have h := half_le_clampVoltage u
  rw [← inv_inv (2 : ℝ)]
  exact inv_anti₀ (by norm_num) (by linarith)

private theorem abs_inv_clampVoltage (u : ℝ) : |(clampVoltage u)⁻¹| ≤ 2 := by
  rw [abs_of_nonneg (inv_clampVoltage_nonneg u)]
  exact inv_clampVoltage_le_two u

private theorem abs_inv_cube_clampVoltage (u : ℝ) : |((clampVoltage u) ^ 3)⁻¹| ≤ 8 := by
  rw [← inv_pow]
  have h0 : 0 ≤ (clampVoltage u)⁻¹ := inv_clampVoltage_nonneg u
  have h2 : (clampVoltage u)⁻¹ ≤ 2 := inv_clampVoltage_le_two u
  rw [abs_of_nonneg (pow_nonneg h0 3)]
  calc
    (clampVoltage u)⁻¹ ^ 3 ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ h0 h2 3
    _ = 8 := by norm_num

private theorem abs_inv_clampVoltage_sub_le (u₁ u₂ : ℝ) :
    |(clampVoltage u₁)⁻¹ - (clampVoltage u₂)⁻¹| ≤ 4 * |u₁ - u₂| := by
  have hne1 : clampVoltage u₁ ≠ 0 := clampVoltage_ne_zero u₁
  have hne2 : clampVoltage u₂ ≠ 0 := clampVoltage_ne_zero u₂
  have hid : (clampVoltage u₁)⁻¹ - (clampVoltage u₂)⁻¹ =
      (clampVoltage u₂ - clampVoltage u₁) * ((clampVoltage u₁)⁻¹ * (clampVoltage u₂)⁻¹) := by
    field_simp
  rw [hid, abs_mul, abs_sub_comm (clampVoltage u₂) (clampVoltage u₁)]
  have hprod : |(clampVoltage u₁)⁻¹ * (clampVoltage u₂)⁻¹| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg (inv_clampVoltage_nonneg u₁),
      abs_of_nonneg (inv_clampVoltage_nonneg u₂)]
    nlinarith [inv_clampVoltage_le_two u₁, inv_clampVoltage_le_two u₂,
      inv_clampVoltage_nonneg u₁, inv_clampVoltage_nonneg u₂]
  have hdiff : |clampVoltage u₁ - clampVoltage u₂| ≤ |u₁ - u₂| := abs_clampVoltage_sub_le u₁ u₂
  nlinarith [abs_nonneg (clampVoltage u₁ - clampVoltage u₂),
    abs_nonneg ((clampVoltage u₁)⁻¹ * (clampVoltage u₂)⁻¹)]

private theorem abs_inv_cube_clampVoltage_sub_le (u₁ u₂ : ℝ) :
    |((clampVoltage u₁) ^ 3)⁻¹ - ((clampVoltage u₂) ^ 3)⁻¹| ≤ 48 * |u₁ - u₂| := by
  rw [← inv_pow, ← inv_pow]
  set x := (clampVoltage u₁)⁻¹
  set y := (clampVoltage u₂)⁻¹
  have hring : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
  have hx0 : 0 ≤ x := inv_clampVoltage_nonneg u₁
  have hy0 : 0 ≤ y := inv_clampVoltage_nonneg u₂
  have hx2 : x ≤ 2 := inv_clampVoltage_le_two u₁
  have hy2 : y ≤ 2 := inv_clampVoltage_le_two u₂
  have hquad_nonneg : 0 ≤ x ^ 2 + x * y + y ^ 2 := by positivity
  have hquad_le : x ^ 2 + x * y + y ^ 2 ≤ 12 := by nlinarith
  have hxy : |x - y| ≤ 4 * |u₁ - u₂| := abs_inv_clampVoltage_sub_le u₁ u₂
  rw [hring, abs_mul, abs_of_nonneg hquad_nonneg]
  nlinarith [abs_nonneg (x - y)]

private theorem abs_double_integral_le {L x C : ℝ} {g : ℝ → ℝ} (hL : 0 ≤ L)
    (hx : x ∈ Set.Icc 0 L) (hC : 0 ≤ C) (hg : ∀ ξ, |g ξ| ≤ C) :
    |∫ η in 0..x, (∫ ξ in L..η, g ξ)| ≤ C * L ^ 2 := by
  have h_inner : ∀ η ∈ Set.Icc 0 L, |∫ ξ in L..η, g ξ| ≤ C * L := by
    intro η hη
    have h1 : ‖∫ ξ in L..η, g ξ‖ ≤ C * |η - L| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun ξ _ ↦ by
        rw [Real.norm_eq_abs]
        exact hg ξ)
    have h2 : |η - L| ≤ L := abs_le.mpr ⟨by linarith [hη.1], by linarith [hη.2]⟩
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC)
  have h_outer : ‖∫ η in 0..x, (∫ ξ in L..η, g ξ)‖ ≤ (C * L) * |x - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun η hη ↦ by
      rw [Real.norm_eq_abs]
      have hη_mem : η ∈ Set.Icc 0 L :=
        Set.uIcc_subset_Icc ⟨le_rfl, hL⟩ hx (Set.uIoc_subset_uIcc hη)
      exact h_inner η hη_mem)
  have hx_abs : |x - 0| ≤ L := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [Real.norm_eq_abs] at h_outer
  calc
    |∫ η in 0..x, (∫ ξ in L..η, g ξ)| ≤ (C * L) * |x - 0| := h_outer
    _ ≤ (C * L) * L := mul_le_mul_of_nonneg_left hx_abs (mul_nonneg hC hL)
    _ = C * L ^ 2 := by ring

private def extIcc {L : ℝ} (hL : 0 ≤ L) (f : C(Set.Icc 0 L, ℝ)) (x : ℝ) : ℝ :=
  f ⟨clampIcc L x, clampIcc_mem_Icc hL x⟩

private theorem continuous_extIcc {L : ℝ} (hL : 0 ≤ L) (f : C(Set.Icc 0 L, ℝ)) :
    Continuous (extIcc hL f) :=
  f.continuous.comp ((continuous_clampIcc L).subtype_mk (clampIcc_mem_Icc hL))

private theorem extIcc_coe {L : ℝ} (hL : 0 ≤ L) (f : C(Set.Icc 0 L, ℝ)) (x : Set.Icc 0 L) :
    extIcc hL f x.1 = f x := by
  simp only [extIcc, clampIcc_eq_self x.2]

private theorem abs_extIcc_sub_le_dist {L : ℝ} (hL : 0 ≤ L) (f₁ f₂ : C(Set.Icc 0 L, ℝ)) (ξ : ℝ) :
    |extIcc hL f₁ ξ - extIcc hL f₂ ξ| ≤ dist f₁ f₂ := by
  simpa only [extIcc, Real.dist_eq] using
    ContinuousMap.dist_apply_le_dist (f := f₁) (g := f₂) ⟨clampIcc L ξ, clampIcc_mem_Icc hL ξ⟩

/-! ### Theorem 3.1 (``): Banach Contraction Proof -/

/-- Existence of a small-parameter threshold $\varepsilon_0 > 0$ such that for every
$\varepsilon \in [0, \varepsilon_0]$, the reduced $(v, w)$ nonlinear TPBV problem
`\eqref{eqn:ode_vw}` with $s = \mathrm{exactSProfile}\ L\ G\ B\ \varepsilon\ \tilde{p}\ \tilde{q}$
has a $C^1([0, L])$ solution $(v, w)$ (Appendix A, lines 882–940). -/
theorem exists_eps0_forall_isReducedVWTPBVSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Icc 0 ε₀, ∃ v w : ℝ → ℝ,
      IsReducedVWTPBVSolution L G B ε pTilde qTilde
        (exactSProfile L G B ε pTilde qTilde) v w := by
  let s₁ : ℝ → ℝ := exactSProfile L G B 1 pTilde qTilde
  let c : ℝ → ℝ := fun x ↦ (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)
  have hs₁_cont : ContinuousOn s₁ (Set.Icc 0 L) :=
    continuousOn_exactSProfile hL G B 1 hp hq
  have hc_cont : ContinuousOn c (Set.Icc 0 L) :=
    ((continuousOn_const.mul hp).add (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2)
  rcases isCompact_Icc.exists_bound_of_continuousOn hs₁_cont with ⟨Ms, hMs⟩
  rcases isCompact_Icc.exists_bound_of_continuousOn hc_cont with ⟨Mc, hMc⟩
  let M : ℝ := max 1 (max Ms Mc)
  have hM_ge_one : 1 ≤ M := le_max_left 1 (max Ms Mc)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  let s1Clamped : ℝ → ℝ := fun ξ ↦ s₁ (clampIcc L ξ)
  let cClamped : ℝ → ℝ := fun ξ ↦ c (clampIcc L ξ)
  have hs1Clamped_cont : Continuous s1Clamped := continuous_comp_clampIcc hL.le hs₁_cont
  have hcClamped_cont : Continuous cClamped := continuous_comp_clampIcc hL.le hc_cont
  have hs1_bound : ∀ ξ : ℝ, |s1Clamped ξ| ≤ M := by
    intro ξ
    have h1 : |s1Clamped ξ| ≤ Ms := by
      simpa only [s1Clamped, Real.norm_eq_abs] using hMs (clampIcc L ξ) (clampIcc_mem_Icc hL.le ξ)
    exact h1.trans ((le_max_left Ms Mc).trans (le_max_right 1 (max Ms Mc)))
  have hc_bound : ∀ ξ : ℝ, |cClamped ξ| ≤ M := by
    intro ξ
    have h1 : |cClamped ξ| ≤ Mc := by
      simpa only [cClamped, Real.norm_eq_abs] using hMc (clampIcc L ξ) (clampIcc_mem_Icc hL.le ξ)
    exact h1.trans ((le_max_right Ms Mc).trans (le_max_right 1 (max Ms Mc)))
  let ε₀ : ℝ := min 1 (1 / (104 * M ^ 2 * L ^ 2))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ?_⟩
  have hε_nonneg : 0 ≤ ε := hε.1
  have hε_le_one : ε ≤ 1 := hε.2.trans (min_le_left 1 _)
  have hε_le_bound : ε ≤ 1 / (104 * M ^ 2 * L ^ 2) := hε.2.trans (min_le_right 1 _)
  have hε_sq_le : ε ^ 2 ≤ ε := by nlinarith
  have hM_le_sq : M ≤ M ^ 2 := by nlinarith
  have hM_eps_le : M * ε ≤ M ^ 2 * ε :=
    mul_le_mul_of_nonneg_right hM_le_sq hε_nonneg
  have hM2_eps2_le : M ^ 2 * ε ^ 2 ≤ M ^ 2 * ε :=
    mul_le_mul_of_nonneg_left hε_sq_le (sq_nonneg M)
  have h_rate_lip : (48 * M ^ 2 * ε ^ 2 + 4 * M * ε) * L ^ 2 ≤ 1 / 2 := by
    have h1a : 48 * M ^ 2 * ε ^ 2 + 4 * M * ε ≤ 52 * M ^ 2 * ε := by linarith
    have h1 : (48 * M ^ 2 * ε ^ 2 + 4 * M * ε) * L ^ 2 ≤ (52 * M ^ 2 * L ^ 2) * ε := by
      calc
        (48 * M ^ 2 * ε ^ 2 + 4 * M * ε) * L ^ 2 ≤ (52 * M ^ 2 * ε) * L ^ 2 :=
          mul_le_mul_of_nonneg_right h1a (sq_nonneg L)
        _ = (52 * M ^ 2 * L ^ 2) * ε := by ring
    have h2 : (52 * M ^ 2 * L ^ 2) * ε ≤
        (52 * M ^ 2 * L ^ 2) * (1 / (104 * M ^ 2 * L ^ 2)) :=
      mul_le_mul_of_nonneg_left hε_le_bound (by positivity)
    have h3 : (52 * M ^ 2 * L ^ 2) * (1 / (104 * M ^ 2 * L ^ 2)) = 1 / 2 := by
      have hneM : M ≠ 0 := ne_of_gt hM_pos
      have hneL : L ≠ 0 := ne_of_gt hL
      field_simp
      ring
    linarith
  have h_rate_self : (8 * M ^ 2 * ε ^ 2 + 2 * M * ε) * L ^ 2 ≤ 1 / 2 := by
    have hle : 8 * M ^ 2 * ε ^ 2 + 2 * M * ε ≤ 48 * M ^ 2 * ε ^ 2 + 4 * M * ε := by
      have : 0 ≤ M ^ 2 * ε ^ 2 := by positivity
      have : 0 ≤ M * ε := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg L)).trans h_rate_lip
  let Φ : C(Set.Icc 0 L, ℝ) → ℝ → ℝ := fun f ξ ↦
    (ε * s1Clamped ξ) ^ 2 * ((clampVoltage (extIcc hL.le f ξ)) ^ 3)⁻¹ -
      ε * cClamped ξ * (clampVoltage (extIcc hL.le f ξ))⁻¹
  have hΦ_cont : ∀ f : C(Set.Icc 0 L, ℝ), Continuous (Φ f) := by
    intro f
    have hρ : Continuous (fun ξ ↦ clampVoltage (extIcc hL.le f ξ)) :=
      continuous_clampVoltage.comp (continuous_extIcc hL.le f)
    refine (((continuous_const.mul hs1Clamped_cont).pow 2).mul
      ((hρ.pow 3).inv₀ (fun ξ ↦ pow_ne_zero 3 (clampVoltage_ne_zero _)))).sub
      ((continuous_const.mul hcClamped_cont).mul (hρ.inv₀ (fun ξ ↦ clampVoltage_ne_zero _)))
  have hΦ_bound : ∀ (f : C(Set.Icc 0 L, ℝ)) (ξ : ℝ),
      |Φ f ξ| ≤ 8 * M ^ 2 * ε ^ 2 + 2 * M * ε := by
    intro f ξ
    have hs_sq : (ε * s1Clamped ξ) ^ 2 ≤ M ^ 2 * ε ^ 2 := by
      have habs : |s1Clamped ξ| ≤ M := hs1_bound ξ
      have hsq : (s1Clamped ξ) ^ 2 ≤ M ^ 2 := by
        nlinarith [abs_le.mp habs, le_abs_self (s1Clamped ξ), neg_le_abs (s1Clamped ξ)]
      nlinarith [sq_nonneg ε]
    have hterm1 : |(ε * s1Clamped ξ) ^ 2 * ((clampVoltage (extIcc hL.le f ξ)) ^ 3)⁻¹| ≤
        8 * M ^ 2 * ε ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hcube := abs_inv_cube_clampVoltage (extIcc hL.le f ξ)
      nlinarith [sq_nonneg (ε * s1Clamped ξ),
        abs_nonneg (((clampVoltage (extIcc hL.le f ξ)) ^ 3)⁻¹)]
    have hterm2 : |ε * cClamped ξ * (clampVoltage (extIcc hL.le f ξ))⁻¹| ≤ 2 * M * ε := by
      rw [abs_mul, abs_mul, abs_of_nonneg hε_nonneg]
      have hprod : |cClamped ξ| * |(clampVoltage (extIcc hL.le f ξ))⁻¹| ≤ M * 2 :=
        mul_le_mul (hc_bound ξ) (abs_inv_clampVoltage (extIcc hL.le f ξ))
          (abs_nonneg _) hM_pos.le
      calc
        ε * |cClamped ξ| * |(clampVoltage (extIcc hL.le f ξ))⁻¹| =
            ε * (|cClamped ξ| * |(clampVoltage (extIcc hL.le f ξ))⁻¹|) := by ring
        _ ≤ ε * (M * 2) := mul_le_mul_of_nonneg_left hprod hε_nonneg
        _ = 2 * M * ε := by ring
    calc
      |Φ f ξ| ≤ |(ε * s1Clamped ξ) ^ 2 * ((clampVoltage (extIcc hL.le f ξ)) ^ 3)⁻¹| +
          |ε * cClamped ξ * (clampVoltage (extIcc hL.le f ξ))⁻¹| := abs_sub _ _
      _ ≤ 8 * M ^ 2 * ε ^ 2 + 2 * M * ε := add_le_add hterm1 hterm2
  have hΦ_lip : ∀ (f₁ f₂ : C(Set.Icc 0 L, ℝ)) (ξ : ℝ),
      |Φ f₁ ξ - Φ f₂ ξ| ≤ (48 * M ^ 2 * ε ^ 2 + 4 * M * ε) * dist f₁ f₂ := by
    intro f₁ f₂ ξ
    have hsplit : Φ f₁ ξ - Φ f₂ ξ =
        (ε * s1Clamped ξ) ^ 2 *
          (((clampVoltage (extIcc hL.le f₁ ξ)) ^ 3)⁻¹ -
            ((clampVoltage (extIcc hL.le f₂ ξ)) ^ 3)⁻¹) -
        (ε * cClamped ξ) *
          ((clampVoltage (extIcc hL.le f₁ ξ))⁻¹ - (clampVoltage (extIcc hL.le f₂ ξ))⁻¹) := by
      dsimp only [Φ]
      ring
    have hs_sq : (ε * s1Clamped ξ) ^ 2 ≤ M ^ 2 * ε ^ 2 := by
      have habs : |s1Clamped ξ| ≤ M := hs1_bound ξ
      have hsq : (s1Clamped ξ) ^ 2 ≤ M ^ 2 := by
        nlinarith [abs_le.mp habs, le_abs_self (s1Clamped ξ), neg_le_abs (s1Clamped ξ)]
      nlinarith [sq_nonneg ε]
    have hdiff_u : |extIcc hL.le f₁ ξ - extIcc hL.le f₂ ξ| ≤ dist f₁ f₂ :=
      abs_extIcc_sub_le_dist hL.le f₁ f₂ ξ
    have hcube_diff : |((clampVoltage (extIcc hL.le f₁ ξ)) ^ 3)⁻¹ -
        ((clampVoltage (extIcc hL.le f₂ ξ)) ^ 3)⁻¹| ≤ 48 * dist f₁ f₂ :=
      (abs_inv_cube_clampVoltage_sub_le _ _).trans
        (mul_le_mul_of_nonneg_left hdiff_u (by norm_num))
    have hinv_diff : |(clampVoltage (extIcc hL.le f₁ ξ))⁻¹ -
        (clampVoltage (extIcc hL.le f₂ ξ))⁻¹| ≤ 4 * dist f₁ f₂ :=
      (abs_inv_clampVoltage_sub_le _ _).trans
        (mul_le_mul_of_nonneg_left hdiff_u (by norm_num))
    have hterm1 : |(ε * s1Clamped ξ) ^ 2 *
        (((clampVoltage (extIcc hL.le f₁ ξ)) ^ 3)⁻¹ -
          ((clampVoltage (extIcc hL.le f₂ ξ)) ^ 3)⁻¹)| ≤
        48 * M ^ 2 * ε ^ 2 * dist f₁ f₂ := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hprod := mul_le_mul hs_sq hcube_diff (abs_nonneg _) (by positivity)
      calc
        (ε * s1Clamped ξ) ^ 2 * |((clampVoltage (extIcc hL.le f₁ ξ)) ^ 3)⁻¹ -
            ((clampVoltage (extIcc hL.le f₂ ξ)) ^ 3)⁻¹| ≤
            (M ^ 2 * ε ^ 2) * (48 * dist f₁ f₂) := hprod
        _ = 48 * M ^ 2 * ε ^ 2 * dist f₁ f₂ := by ring
    have hterm2 : |(ε * cClamped ξ) *
        ((clampVoltage (extIcc hL.le f₁ ξ))⁻¹ - (clampVoltage (extIcc hL.le f₂ ξ))⁻¹)| ≤
        4 * M * ε * dist f₁ f₂ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hε_nonneg]
      have hprod : |cClamped ξ| *
          |(clampVoltage (extIcc hL.le f₁ ξ))⁻¹ - (clampVoltage (extIcc hL.le f₂ ξ))⁻¹| ≤
          M * (4 * dist f₁ f₂) :=
        mul_le_mul (hc_bound ξ) hinv_diff (abs_nonneg _) hM_pos.le
      calc
        ε * |cClamped ξ| *
            |(clampVoltage (extIcc hL.le f₁ ξ))⁻¹ - (clampVoltage (extIcc hL.le f₂ ξ))⁻¹| =
            ε * (|cClamped ξ| *
              |(clampVoltage (extIcc hL.le f₁ ξ))⁻¹ - (clampVoltage (extIcc hL.le f₂ ξ))⁻¹|) := by
          ring
        _ ≤ ε * (M * (4 * dist f₁ f₂)) := mul_le_mul_of_nonneg_left hprod hε_nonneg
        _ = 4 * M * ε * dist f₁ f₂ := by ring
    rw [hsplit]
    calc
      |(ε * s1Clamped ξ) ^ 2 *
          (((clampVoltage (extIcc hL.le f₁ ξ)) ^ 3)⁻¹ -
            ((clampVoltage (extIcc hL.le f₂ ξ)) ^ 3)⁻¹) -
        (ε * cClamped ξ) *
          ((clampVoltage (extIcc hL.le f₁ ξ))⁻¹ - (clampVoltage (extIcc hL.le f₂ ξ))⁻¹)| ≤
          48 * M ^ 2 * ε ^ 2 * dist f₁ f₂ + 4 * M * ε * dist f₁ f₂ :=
        (abs_sub _ _).trans (add_le_add hterm1 hterm2)
      _ = (48 * M ^ 2 * ε ^ 2 + 4 * M * ε) * dist f₁ f₂ := by ring
  let W : C(Set.Icc 0 L, ℝ) → ℝ → ℝ := fun f η ↦ ∫ ξ in L..η, Φ f ξ
  have hW_cont : ∀ f : C(Set.Icc 0 L, ℝ), Continuous (W f) := fun f ↦
    (intervalIntegral.differentiable_integral_of_continuous (hΦ_cont f)).continuous
  let V : C(Set.Icc 0 L, ℝ) → ℝ → ℝ := fun f x ↦ 1 + ∫ η in 0..x, W f η
  have hV_cont : ∀ f : C(Set.Icc 0 L, ℝ), Continuous (V f) := fun f ↦
    continuous_const.add
      (intervalIntegral.differentiable_integral_of_continuous (hW_cont f)).continuous
  let T : C(Set.Icc 0 L, ℝ) → C(Set.Icc 0 L, ℝ) := fun f ↦
    ⟨fun x ↦ V f x.1, (hV_cont f).comp continuous_subtype_val⟩
  have hT_contract : ContractingWith (1 / 2 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun f₁ f₂ ↦ ?_)⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    refine (ContinuousMap.dist_le (by positivity)).mpr (fun x ↦ ?_)
    rw [Real.dist_eq]
    have hV_sub : V f₁ x.1 - V f₂ x.1 =
        ∫ η in 0..x.1, (∫ ξ in L..η, (Φ f₁ ξ - Φ f₂ ξ)) := by
      dsimp only [V, W]
      rw [add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub ((hW_cont f₁).intervalIntegrable _ _)
          ((hW_cont f₂).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr (fun η _ ↦ ?_)
      exact (intervalIntegral.integral_sub ((hΦ_cont f₁).intervalIntegrable _ _)
        ((hΦ_cont f₂).intervalIntegrable _ _)).symm
    change |V f₁ x.1 - V f₂ x.1| ≤ (1 / 2 : ℝ) * dist f₁ f₂
    rw [hV_sub]
    have hC_nonneg : 0 ≤ (48 * M ^ 2 * ε ^ 2 + 4 * M * ε) * dist f₁ f₂ := by
      have : 0 ≤ 48 * M ^ 2 * ε ^ 2 + 4 * M * ε := by positivity
      exact mul_nonneg this dist_nonneg
    have hdouble := abs_double_integral_le hL.le x.2 hC_nonneg (hΦ_lip f₁ f₂)
    calc
      |∫ η in 0..x.1, (∫ ξ in L..η, (Φ f₁ ξ - Φ f₂ ξ))| ≤
          ((48 * M ^ 2 * ε ^ 2 + 4 * M * ε) * dist f₁ f₂) * L ^ 2 := hdouble
      _ = ((48 * M ^ 2 * ε ^ 2 + 4 * M * ε) * L ^ 2) * dist f₁ f₂ := by ring
      _ ≤ (1 / 2 : ℝ) * dist f₁ f₂ := mul_le_mul_of_nonneg_right h_rate_lip dist_nonneg
  have : Nonempty (Set.Icc 0 L) := ⟨⟨0, le_rfl, hL.le⟩⟩
  let fStar : C(Set.Icc 0 L, ℝ) := ContractingWith.fixedPoint T hT_contract
  have hfStar_fix : T fStar = fStar := hT_contract.fixedPoint_isFixedPt
  have hfStar_eq : ∀ x : Set.Icc 0 L, fStar x = V fStar x.1 := by
    intro x
    exact (congr_arg (fun g : C(Set.Icc 0 L, ℝ) ↦ g x) hfStar_fix).symm
  have hfStar_band : ∀ x : Set.Icc 0 L, |fStar x - 1| ≤ 1 / 2 := by
    intro x
    rw [hfStar_eq x]
    dsimp only [V, W]
    rw [add_sub_cancel_left]
    have hC_nonneg : 0 ≤ 8 * M ^ 2 * ε ^ 2 + 2 * M * ε := by positivity
    exact (abs_double_integral_le hL.le x.2 hC_nonneg (hΦ_bound fStar)).trans h_rate_self
  have hclamp_fStar : ∀ ξ ∈ Set.Icc 0 L, clampVoltage (extIcc hL.le fStar ξ) = V fStar ξ := by
    intro ξ hξ
    rw [extIcc_coe hL.le fStar ⟨ξ, hξ⟩, clampVoltage_eq_self (hfStar_band ⟨ξ, hξ⟩),
      hfStar_eq ⟨ξ, hξ⟩]
  have hV_pos : ∀ x ∈ Set.Icc 0 L, 0 < V fStar x := by
    intro x hx
    have hband := abs_sub_le_iff.mp (hfStar_band ⟨x, hx⟩)
    rw [hfStar_eq ⟨x, hx⟩] at hband
    linarith
  refine ⟨V fStar, W fStar, ?_⟩
  rw [isReducedVWTPBVSolution_iff]
  have hW_cd : ContDiffOn ℝ 1 (W fStar) (Set.Icc 0 L) :=
    contDiffOn_integral_right_of_continuousOn_Icc hL (hΦ_cont fStar).continuousOn
  have hV_cd : ContDiffOn ℝ 1 (V fStar) (Set.Icc 0 L) :=
    contDiffOn_const.add
      (contDiffOn_integral_zero_of_continuousOn_Icc hL (hW_cont fStar).continuousOn)
  refine ⟨hGB, hV_cd, hW_cd, hV_pos, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hd_int : HasDerivWithinAt (fun y ↦ ∫ η in 0..y, W fStar η) (W fStar x) (Set.Icc 0 L) x :=
      hasDerivWithinAt_integral_of_continuousOn_Icc (hW_cont fStar).continuousOn
        ⟨le_rfl, hL.le⟩ hx
    have hd_V : HasDerivWithinAt (V fStar) (0 + W fStar x) (Set.Icc 0 L) x :=
      (hasDerivWithinAt_const x (Set.Icc 0 L) (1 : ℝ)).add hd_int
    rw [zero_add] at hd_V
    exact hd_V.derivWithin (uniqueDiffOn_Icc hL x hx)
  · intro x hx
    have hd_W := derivWithin_integral_right_of_continuousOn_Icc hL (hΦ_cont fStar).continuousOn hx
    change derivWithin (W fStar) (Set.Icc 0 L) x = Φ fStar x at hd_W
    rw [hd_W]
    dsimp only [Φ, s1Clamped, cClamped, s₁, c]
    rw [clampIcc_eq_self hx, hclamp_fStar x hx, ← exactSProfile_eq_mul_one L G B ε pTilde qTilde x]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · dsimp only [V]
    simp
  · dsimp only [W]
    simp

/-- Existence of a small-parameter threshold $\varepsilon_0 > 0$ such that for every
$\varepsilon \in (0, \varepsilon_0]$, the full four-dimensional nonlinear TPBV problem
`IsNonlinearTPBVSolution` has a $C^1([0, L])$ solution $(\theta, v, s, w)$. -/
theorem exists_eps0_forall_isNonlinearTPBVSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀, ∃ θ v s w : ℝ → ℝ,
      IsNonlinearTPBVSolution L (constConductance G) (constSusceptance B)
        (scaledPower ε pTilde) (scaledPower ε qTilde) θ v s w := by
  rcases exists_eps0_forall_isReducedVWTPBVSolution hL hGB hp hq with ⟨ε₀, hε₀, hsol⟩
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  rcases hsol ε ⟨hε.1.le, hε.2⟩ with ⟨v, w, hvw⟩
  exact ⟨reconstructedThetaProfile (exactSProfile L G B ε pTilde qTilde) v,
    v, exactSProfile L G B ε pTilde qTilde, w,
    isNonlinearTPBVSolution_of_isReducedVWTPBVSolution hL ε hp hq hvw⟩

/-- **Theorem 3.1 (``)** of Tadano–Susuki–Ishigame (`arXiv:2101.09945v1`):
For any distribution feeder of length $L > 0$, constant conductance $G$ and susceptance $B$ per unit
length ($G^2 + B^2 \neq 0$), and continuous active and reactive power density profiles
$\tilde{p}, \tilde{q} \in C^0[0, L]$, there exists a perturbation constant $\varepsilon > 0$ such
that the nonlinear TPBV problem (`\eqref{eqn:ode}` with `\eqref{eqn:ode_boundary}` and
`\eqref{eqn:hoge}`) has a $C^1([0, L])$ solution $(\theta, v, s, w)$. -/
theorem exists_pos_eps_isNonlinearTPBVSolution {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ∃ ε > 0, ∃ θ v s w : ℝ → ℝ,
      IsNonlinearTPBVSolution L (constConductance G) (constSusceptance B)
        (scaledPower ε pTilde) (scaledPower ε qTilde) θ v s w := by
  rcases exists_eps0_forall_isNonlinearTPBVSolution hL hGB hp hq with ⟨ε₀, hε₀, hsol⟩
  exact ⟨ε₀, hε₀, hsol ε₀ ⟨hε₀, le_rfl⟩⟩

end Papers.arxiv_2101_09945

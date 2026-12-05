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

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2107_12056.LocalAnalytic
public import Papers.arxiv_2107_12056.SupersonicAsymptotics
public import Papers.arxiv_2107_12056.SupersonicBlowup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Global Supersonic Right Extension, Far-Field Asymptotics, and Monotonicity

This module formalizes Section 3 (`\label{S:RIGHT}`, lines 1336–1775) of
`Arxiv_v1.tex` (`arXiv:2107.12056v1`), constructing the maximal
supersonic right-extension time $y_{\max}(y_*)$ (`rightMaxTime`) and canonical global right LPH
solution `(lphRightRho γ y_star, lphRightOmega γ y_star)` on $(y_* - 2\nu(\gamma), \infty)$ for
$\gamma \in (1, \frac{4}{3})$ and $y_* \in [y_f(\gamma), y_F(\gamma)]$. Under standard Lean axioms,
we prove $y_{\max}(y_*) = \infty$ (`rightMaxTime_eq_top`), global analyticity, continuation bounds,
Yahil power-law asymptotics, monotonicity, and the boundary counterexample at $y_* = y_f(\gamma)$.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology
open scoped NNReal

namespace Papers.arxiv_2107_12056

/-! ### 1. Supersonic Right Extensions, Maximal Time `rightMaxTime`, and Canonical Profiles -/

section RightMaxTimeAndProfiles

/-- Predicate asserting that $(\rho, \omega)$ is a strictly supersonic non-sonic Euler-Poisson
solution on $(y_*, b)$ coinciding with `lphLocal` on $[y_*, \min(b, y_* + 2\nu(\gamma)))$. -/
def IsSupersonicRightExtOn (γ y_star b : ℝ) (ρ ω : ℝ → ℝ) : Prop :=
  IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω ∧ IsSupersonicOn γ (Set.Ioo y_star b) ρ ω ∧
    Set.EqOn ρ (lphLocalRho γ y_star) (Set.Ico y_star (min b (y_star + 2 * lphNu γ))) ∧
    Set.EqOn ω (lphLocalOmega γ y_star) (Set.Ico y_star (min b (y_star + 2 * lphNu γ)))

theorem isSupersonicRightExtOn_def (γ y_star b : ℝ) (ρ ω : ℝ → ℝ) :
    IsSupersonicRightExtOn γ y_star b ρ ω ↔
      IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω ∧ IsSupersonicOn γ (Set.Ioo y_star b) ρ ω ∧
        Set.EqOn ρ (lphLocalRho γ y_star) (Set.Ico y_star (min b (y_star + 2 * lphNu γ))) ∧
        Set.EqOn ω (lphLocalOmega γ y_star) (Set.Ico y_star (min b (y_star + 2 * lphNu γ))) :=
  Iff.rfl

@[simp, grind =]
theorem isSupersonicRightExtOn_iff {γ y_star b : ℝ} {ρ ω : ℝ → ℝ} :
    IsSupersonicRightExtOn γ y_star b ρ ω ↔
      IsEulerPoissonSolOn γ (Set.Ioo y_star b) ρ ω ∧ IsSupersonicOn γ (Set.Ioo y_star b) ρ ω ∧
        Set.EqOn ρ (lphLocalRho γ y_star) (Set.Ico y_star (min b (y_star + 2 * lphNu γ))) ∧
        Set.EqOn ω (lphLocalOmega γ y_star) (Set.Ico y_star (min b (y_star + 2 * lphNu γ))) :=
  Iff.rfl

private lemma isEulerPoissonSolOn_mono_sub {γ : ℝ} {S T : Set ℝ} {ρ ω : ℝ → ℝ}
    (hsol : IsEulerPoissonSolOn γ S ρ ω) (hTS : T ⊆ S) : IsEulerPoissonSolOn γ T ρ ω := by
  rw [isEulerPoissonSolOn_def] at hsol ⊢
  refine ⟨hsol.1.mono hTS, hsol.2.1.mono hTS, fun y hy ↦ ?_⟩
  rcases hsol.2.2 y (hTS hy) with ⟨hy0, hρ, hG, hdρ, hdω⟩
  exact ⟨hy0, hρ, hG, hdρ.mono hTS, hdω.mono hTS⟩

private lemma isEulerPoissonSolOn_of_locally_eq {γ : ℝ} {U : Set ℝ} {ρ ω : ℝ → ℝ}
    (hloc : ∀ y ∈ U, ∃ V ∈ 𝓝 y, ∃ ρ_V ω_V : ℝ → ℝ,
      IsEulerPoissonSolOn γ V ρ_V ω_V ∧ Set.EqOn ρ ρ_V V ∧ Set.EqOn ω ω_V V) :
    IsEulerPoissonSolOn γ U ρ ω := by
  have hpt : ∀ y ∈ U, ContDiffAt ℝ 1 ρ y ∧ ContDiffAt ℝ 1 ω y ∧ y ≠ 0 ∧ 0 < ρ y ∧
      epG γ y (ρ y) (ω y) ≠ 0 ∧ HasDerivAt ρ (epRhoRHS γ y (ρ y) (ω y)) y ∧
      HasDerivAt ω (epOmegaRHS γ y (ρ y) (ω y)) y := fun y hy ↦ by
    obtain ⟨V, hV, ρ_V, ω_V, hsol_V, hEq_ρ, hEq_ω⟩ := hloc y hy
    have hy_V : y ∈ V := mem_of_mem_nhds hV
    have hev_ρ := eventuallyEq_of_mem hV hEq_ρ; have hev_ω := eventuallyEq_of_mem hV hEq_ω
    rcases (isEulerPoissonSolOn_def.mp hsol_V).2.2 y hy_V with ⟨hy0, hρp, hG0, hdρ, hdω⟩
    rw [hEq_ρ hy_V, hEq_ω hy_V]
    exact ⟨((isEulerPoissonSolOn_def.mp hsol_V).1.contDiffAt hV).congr_of_eventuallyEq hev_ρ,
      ((isEulerPoissonSolOn_def.mp hsol_V).2.1.contDiffAt hV).congr_of_eventuallyEq hev_ω,
      hy0, hρp, hG0, (hdρ.hasDerivAt hV).congr_of_eventuallyEq hev_ρ,
      (hdω.hasDerivAt hV).congr_of_eventuallyEq hev_ω⟩
  refine isEulerPoissonSolOn_def.mpr ⟨fun y hy ↦ (hpt y hy).1.contDiffWithinAt,
    fun y hy ↦ (hpt y hy).2.1.contDiffWithinAt, fun y hy ↦ ?_⟩
  rcases hpt y hy with ⟨_, _, hy0, hρp, hG0, hdρ, hdω⟩
  exact ⟨hy0, hρp, hG0, hdρ.hasDerivWithinAt, hdω.hasDerivWithinAt⟩

/-- Restriction of `IsSupersonicRightExtOn` from $b_2$ to any smaller $b_1 \in (y_*, b_2]$. -/
theorem IsSupersonicRightExtOn.mono {γ y_star b₁ b₂ : ℝ} {ρ ω : ℝ → ℝ}
    (h : IsSupersonicRightExtOn γ y_star b₂ ρ ω) (hb : b₁ ≤ b₂) :
    IsSupersonicRightExtOn γ y_star b₁ ρ ω := by
  rcases h with ⟨hsol, hsup, hρ_eq, hω_eq⟩
  exact ⟨isEulerPoissonSolOn_mono_sub hsol (Ioo_subset_Ioo_right hb),
    fun z hz ↦ hsup z (Ioo_subset_Ioo_right hb hz),
    hρ_eq.mono (Ico_subset_Ico_right (min_le_min_right _ hb)),
    hω_eq.mono (Ico_subset_Ico_right (min_le_min_right _ hb))⟩

/-- Coherence and uniqueness of supersonic right extensions on $[y_*, \min(b_1, b_2))$. -/
theorem eqOn_of_isSupersonicRightExtOn {γ y_star b₁ b₂ : ℝ} {ρ₁ ω₁ ρ₂ ω₂ : ℝ → ℝ}
    (hb₁ : y_star < b₁) (hb₂ : y_star < b₂) (hν : 0 < lphNu γ)
    (h₁ : IsSupersonicRightExtOn γ y_star b₁ ρ₁ ω₁)
    (h₂ : IsSupersonicRightExtOn γ y_star b₂ ρ₂ ω₂) :
    Set.EqOn ρ₁ ρ₂ (Set.Ico y_star (min b₁ b₂)) ∧
      Set.EqOn ω₁ ω₂ (Set.Ico y_star (min b₁ b₂)) := by
  set m := min (min b₁ b₂) (y_star + 2 * lphNu γ)
  have hm_gt : y_star < m := lt_min (lt_min hb₁ hb₂) (by linarith)
  set z₀ := (y_star + m) / 2
  have hz₀_lt_m : z₀ < m := by dsimp [z₀]; linarith
  have hz₀_Ioo : z₀ ∈ Set.Ioo y_star (min b₁ b₂) :=
    ⟨by dsimp [z₀]; linarith, hz₀_lt_m.trans_le (min_le_left _ _)⟩
  have heq_Ioo := eqOn_of_isEulerPoissonSolOn_isPreconnected isPreconnected_Ioo hz₀_Ioo
    (isEulerPoissonSolOn_mono_sub h₁.1 (Ioo_subset_Ioo_right (min_le_left b₁ b₂)))
    (isEulerPoissonSolOn_mono_sub h₂.1 (Ioo_subset_Ioo_right (min_le_right b₁ b₂)))
    ((h₁.2.2.1 ⟨hz₀_Ioo.1.le, hz₀_lt_m.trans_le (min_le_min_right _ (min_le_left b₁ b₂))⟩).trans
      (h₂.2.2.1 ⟨hz₀_Ioo.1.le, hz₀_lt_m.trans_le (min_le_min_right _ (min_le_right b₁ b₂))⟩).symm)
    ((h₁.2.2.2 ⟨hz₀_Ioo.1.le, hz₀_lt_m.trans_le (min_le_min_right _ (min_le_left b₁ b₂))⟩).trans
      (h₂.2.2.2 ⟨hz₀_Ioo.1.le, hz₀_lt_m.trans_le (min_le_min_right _ (min_le_right b₁ b₂))⟩).symm)
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases eq_or_lt_of_le hy.1 with rfl | hgt
    · exact (h₁.2.2.1 ⟨le_rfl, lt_min hb₁ (by linarith)⟩).trans
        (h₂.2.2.1 ⟨le_rfl, lt_min hb₂ (by linarith)⟩).symm
    · exact heq_Ioo.1 ⟨hgt, hy.2⟩
  · rcases eq_or_lt_of_le hy.1 with rfl | hgt
    · exact (h₁.2.2.2 ⟨le_rfl, lt_min hb₁ (by linarith)⟩).trans
        (h₂.2.2.2 ⟨le_rfl, lt_min hb₂ (by linarith)⟩).symm
    · exact heq_Ioo.2 ⟨hgt, hy.2⟩

/-- Set of extended-real right endpoints $b > y_*$ admitting a supersonic right extension. -/
def rightMaxTimeSet (γ y_star : ℝ) : Set EReal :=
  (fun b : ℝ ↦ (b : EReal)) ''
    {b : ℝ | y_star < b ∧ ∃ ρ ω : ℝ → ℝ, IsSupersonicRightExtOn γ y_star b ρ ω}

theorem rightMaxTimeSet_def (γ y_star : ℝ) :
    rightMaxTimeSet γ y_star = (fun b : ℝ ↦ (b : EReal)) ''
      {b : ℝ | y_star < b ∧ ∃ ρ ω : ℝ → ℝ, IsSupersonicRightExtOn γ y_star b ρ ω} := rfl

@[simp, grind =]
theorem mem_rightMaxTimeSet_iff {γ y_star : ℝ} {x : EReal} :
    x ∈ rightMaxTimeSet γ y_star ↔
      ∃ b : ℝ, (y_star < b ∧ ∃ ρ ω : ℝ → ℝ, IsSupersonicRightExtOn γ y_star b ρ ω) ∧
        (b : EReal) = x := Iff.rfl

/-- Maximal supersonic right-extension time $y_{\max}(y_*) \in \overline{\mathbb{R}}$ (`EReal`). -/
def rightMaxTime (γ y_star : ℝ) : EReal := sSup (rightMaxTimeSet γ y_star)

theorem rightMaxTime_def (γ y_star : ℝ) :
    rightMaxTime γ y_star = sSup (rightMaxTimeSet γ y_star) := rfl

/-- The local LPH Taylor pair forms a supersonic right extension on $(y_*, y_* + 2\nu(\gamma))$. -/
theorem isSupersonicRightExtOn_lphLocal {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsSupersonicRightExtOn γ y_star (y_star + 2 * lphNu γ)
      (lphLocalRho γ y_star) (lphLocalOmega γ y_star) :=
  ⟨isEulerPoissonSolOn_lphLocal_right hγ1 hγ2 hy_star, isSupersonicOn_lphLocal hγ1 hγ2 hy_star,
    Set.eqOn_refl _ _, Set.eqOn_refl _ _⟩

/-- Lower bound $y_* + 2\nu(\gamma) \le y_{\max}(y_*)$ for $y_* \in [y_f(\gamma), y_F(\gamma)]$. -/
theorem coe_add_two_mul_lphNu_le_rightMaxTime {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ((y_star + 2 * lphNu γ : ℝ) : EReal) ≤ rightMaxTime γ y_star :=
  rightMaxTime_def γ y_star ▸ le_sSup ⟨y_star + 2 * lphNu γ,
    ⟨by linarith [lphNu_pos hγ1 hγ2], lphLocalRho γ y_star, lphLocalOmega γ y_star,
      isSupersonicRightExtOn_lphLocal hγ1 hγ2 hy_star⟩, rfl⟩

/-- Canonical global right LPH density profile $\rho(y; y_*)$. -/
def lphRightRho (γ y_star y : ℝ) : ℝ :=
  @dite _ (y_star < y ∧ ∃ b > y, ∃ ρ ω : ℝ → ℝ, IsSupersonicRightExtOn γ y_star b ρ ω)
    (Classical.propDecidable _) (fun h ↦ (Classical.choose (Classical.choose_spec h.2).2) y)
    (fun _ ↦ lphLocalRho γ y_star y)

theorem lphRightRho_def (γ y_star y : ℝ) :
    lphRightRho γ y_star y =
      @dite _ (y_star < y ∧ ∃ b > y, ∃ ρ ω : ℝ → ℝ, IsSupersonicRightExtOn γ y_star b ρ ω)
        (Classical.propDecidable _) (fun h ↦ (Classical.choose (Classical.choose_spec h.2).2) y)
        (fun _ ↦ lphLocalRho γ y_star y) := rfl

/-- Canonical global right LPH relative-velocity profile $\omega(y; y_*)$. -/
def lphRightOmega (γ y_star y : ℝ) : ℝ :=
  @dite _ (y_star < y ∧ ∃ b > y, ∃ ρ ω : ℝ → ℝ, IsSupersonicRightExtOn γ y_star b ρ ω)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec h.2).2) y)
    (fun _ ↦ lphLocalOmega γ y_star y)

theorem lphRightOmega_def (γ y_star y : ℝ) :
    lphRightOmega γ y_star y =
      @dite _ (y_star < y ∧ ∃ b > y, ∃ ρ ω : ℝ → ℝ, IsSupersonicRightExtOn γ y_star b ρ ω)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec h.2).2) y)
        (fun _ ↦ lphLocalOmega γ y_star y) := rfl

/-- `(lphRightRho γ y_star, lphRightOmega γ y_star)` agrees with `lphLocal` below
$y_* + 2\nu(\gamma)$. -/
theorem eqOn_lphRight_lphLocal_Iio (γ y_star : ℝ) :
    Set.EqOn (lphRightRho γ y_star) (lphLocalRho γ y_star) (Set.Iio (y_star + 2 * lphNu γ)) ∧
      Set.EqOn (lphRightOmega γ y_star) (lphLocalOmega γ y_star)
        (Set.Iio (y_star + 2 * lphNu γ)) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [lphRightRho_def]; split_ifs with h
    · exact (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec h.2).2)).2.2.1 ⟨h.1.le, lt_min (Classical.choose_spec h.2).1 hy⟩
    · rfl
  · rw [lphRightOmega_def]; split_ifs with h
    · exact (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec h.2).2)).2.2.2 ⟨h.1.le, lt_min (Classical.choose_spec h.2).1 hy⟩
    · rfl

/-- `(lphRightRho γ y_star, lphRightOmega γ y_star)` agrees with `lphLocal` on
$(y_* - 2\nu(\gamma), y_* + 2\nu(\gamma))$. -/
theorem eqOn_lphRight_lphLocal (γ y_star : ℝ) :
    Set.EqOn (lphRightRho γ y_star) (lphLocalRho γ y_star)
        (Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)) ∧
      Set.EqOn (lphRightOmega γ y_star) (lphLocalOmega γ y_star)
        (Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)) :=
  ⟨(eqOn_lphRight_lphLocal_Iio γ y_star).1.mono fun _ hy ↦ hy.2,
    (eqOn_lphRight_lphLocal_Iio γ y_star).2.mono fun _ hy ↦ hy.2⟩

@[simp, grind =]
theorem lphRightRho_self (γ y_star : ℝ) : lphRightRho γ y_star y_star = sonicRho0 γ y_star := by
  rw [lphRightRho_def, dite_eq_right_of_eq_false (eq_false fun h ↦ lt_irrefl _ h.1)]
  exact lphLocalRho_self γ y_star

@[simp, grind =]
theorem lphRightOmega_self (γ y_star : ℝ) :
    lphRightOmega γ y_star y_star = sonicOmega0 γ y_star := by
  rw [lphRightOmega_def, dite_eq_right_of_eq_false (eq_false fun h ↦ lt_irrefl _ h.1)]
  exact lphLocalOmega_self γ y_star

/-- Two-sided derivative of `lphRightRho γ y_star` at the sonic point $y_*$. -/
theorem hasDerivAt_lphRightRho_self {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    HasDerivAt (lphRightRho γ y_star) (lphRho1 γ y_star) y_star := by
  have hν := lphNu_pos hγ1 hγ2
  have hd := (analyticOnNhd_lphLocalRho hγ1 hγ2 hy_star y_star
    ⟨by linarith, by linarith⟩).differentiableAt.hasDerivAt
  exact (deriv_lphLocalRho_self hγ1 hγ2 hy_star ▸ hd).congr_of_eventuallyEq
    (eventuallyEq_of_mem (Iio_mem_nhds (by linarith)) (eqOn_lphRight_lphLocal_Iio γ y_star).1)

/-- Two-sided derivative of `lphRightOmega γ y_star` at the sonic point $y_*$. -/
theorem hasDerivAt_lphRightOmega_self {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    HasDerivAt (lphRightOmega γ y_star) (lphOmega1 γ y_star) y_star := by
  have hν := lphNu_pos hγ1 hγ2
  have hd := (analyticOnNhd_lphLocalOmega hγ1 hγ2 hy_star y_star
    ⟨by linarith, by linarith⟩).differentiableAt.hasDerivAt
  exact (deriv_lphLocalOmega_self hγ1 hγ2 hy_star ▸ hd).congr_of_eventuallyEq
    (eventuallyEq_of_mem (Iio_mem_nhds (by linarith)) (eqOn_lphRight_lphLocal_Iio γ y_star).2)

@[simp, grind =]
theorem deriv_lphRightRho_self {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    deriv (lphRightRho γ y_star) y_star = lphRho1 γ y_star :=
  (hasDerivAt_lphRightRho_self hγ1 hγ2 hy_star).deriv

@[simp, grind =]
theorem deriv_lphRightOmega_self {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    deriv (lphRightOmega γ y_star) y_star = lphOmega1 γ y_star :=
  (hasDerivAt_lphRightOmega_self hγ1 hγ2 hy_star).deriv

/-- Every supersonic right extension on $(y_*, b)$ coincides with `lphRight` on $[y_*, b)$. -/
theorem eqOn_lphRight_of_isSupersonicRightExtOn {γ y_star b : ℝ} {ρ ω : ℝ → ℝ}
    (hb : y_star < b) (hν : 0 < lphNu γ) (hExt : IsSupersonicRightExtOn γ y_star b ρ ω) :
    Set.EqOn (lphRightRho γ y_star) ρ (Set.Ico y_star b) ∧
      Set.EqOn (lphRightOmega γ y_star) ω (Set.Ico y_star b) := by
  have hy_mem : y_star ∈ Set.Ico y_star (min b (y_star + 2 * lphNu γ)) :=
    ⟨le_rfl, lt_min hb (by linarith)⟩
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases eq_or_lt_of_le hy.1 with h_eq | hgt
    · subst h_eq; rw [lphRightRho_self, ← lphLocalRho_self γ y_star, hExt.2.2.1 hy_mem]
    · rw [lphRightRho_def]; split_ifs with h
      · exact (eqOn_of_isSupersonicRightExtOn (hgt.trans (Classical.choose_spec h.2).1) hb hν
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h.2).2)) hExt).1
          ⟨hgt.le, lt_min (Classical.choose_spec h.2).1 hy.2⟩
      · exact absurd ⟨hgt, b, hy.2, ρ, ω, hExt⟩ h
  · rcases eq_or_lt_of_le hy.1 with h_eq | hgt
    · subst h_eq; rw [lphRightOmega_self, ← lphLocalOmega_self γ y_star, hExt.2.2.2 hy_mem]
    · rw [lphRightOmega_def]; split_ifs with h
      · exact (eqOn_of_isSupersonicRightExtOn (hgt.trans (Classical.choose_spec h.2).1) hb hν
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h.2).2)) hExt).2
          ⟨hgt.le, lt_min (Classical.choose_spec h.2).1 hy.2⟩
      · exact absurd ⟨hgt, b, hy.2, ρ, ω, hExt⟩ h

/-- For $b \le y_{\max}(y_*)$, `(lphRightRho γ y_star, lphRightOmega γ y_star)` is a supersonic
right extension on $(y_*, b)$ and is $C^1$ on $[y_*, b)$. -/
theorem isSupersonicRightExtOn_lphRight_of_le_rightMaxTime {γ y_star b : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hb_le : ((b : ℝ) : EReal) ≤ rightMaxTime γ y_star) :
    IsSupersonicRightExtOn γ y_star b (lphRightRho γ y_star) (lphRightOmega γ y_star) ∧
      ContDiffOn ℝ 1 (lphRightRho γ y_star) (Set.Ico y_star b) ∧
      ContDiffOn ℝ 1 (lphRightOmega γ y_star) (Set.Ico y_star b) := by
  have hν := lphNu_pos hγ1 hγ2
  have hcover : ∀ y ∈ Set.Ioo y_star b, ∃ c > y, ∃ ρ_c ω_c : ℝ → ℝ,
      IsSupersonicRightExtOn γ y_star c ρ_c ω_c := fun y hy ↦ by
    obtain ⟨x, hx_mem, hy_lt_x⟩ := lt_sSup_iff.mp
      ((EReal.coe_lt_coe_iff.mpr hy.2).trans_le (rightMaxTime_def γ y_star ▸ hb_le))
    obtain ⟨c, ⟨_, ρ_c, ω_c, hExt_c⟩, rfl⟩ := mem_rightMaxTimeSet_iff.mp hx_mem
    exact ⟨c, EReal.coe_lt_coe_iff.mp hy_lt_x, ρ_c, ω_c, hExt_c⟩
  have hsol : IsEulerPoissonSolOn γ (Set.Ioo y_star b)
      (lphRightRho γ y_star) (lphRightOmega γ y_star) :=
    isEulerPoissonSolOn_of_locally_eq fun y hy ↦ by
      obtain ⟨c, hy_c, ρ_c, ω_c, hExt_c⟩ := hcover y hy
      obtain ⟨hEq_ρ, hEq_ω⟩ := eqOn_lphRight_of_isSupersonicRightExtOn (hy.1.trans hy_c) hν hExt_c
      exact ⟨Set.Ioo y_star c, Ioo_mem_nhds hy.1 hy_c, ρ_c, ω_c, hExt_c.1,
        hEq_ρ.mono Ioo_subset_Ico_self, hEq_ω.mono Ioo_subset_Ico_self⟩
  have hsup : IsSupersonicOn γ (Set.Ioo y_star b)
      (lphRightRho γ y_star) (lphRightOmega γ y_star) := fun y hy ↦ by
    obtain ⟨c, hy_c, ρ_c, ω_c, hExt_c⟩ := hcover y hy
    obtain ⟨hEq_ρ, hEq_ω⟩ := eqOn_lphRight_of_isSupersonicRightExtOn (hy.1.trans hy_c) hν hExt_c
    exact hEq_ρ ⟨hy.1.le, hy_c⟩ ▸ hEq_ω ⟨hy.1.le, hy_c⟩ ▸ hExt_c.2.1 y ⟨hy.1, hy_c⟩
  have hC1 : ∀ {f f_loc : ℝ → ℝ}, AnalyticAt ℝ f_loc y_star →
      Set.EqOn f f_loc (Set.Iio (y_star + 2 * lphNu γ)) → ContDiffOn ℝ 1 f (Set.Ioo y_star b) →
      ContDiffOn ℝ 1 f (Set.Ico y_star b) := fun han heq hC y hy ↦ by
    rcases eq_or_lt_of_le hy.1 with h_eq | hgt
    · subst h_eq
      exact ((han.contDiffAt.of_le le_top).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Iio_mem_nhds (by linarith)) heq)).contDiffWithinAt
    · exact (hC.contDiffAt (Ioo_mem_nhds hgt hy.2)).contDiffWithinAt
  exact ⟨⟨hsol, hsup,
      (eqOn_lphRight_lphLocal_Iio γ y_star).1.mono fun _ hy ↦
        lt_of_lt_of_le hy.2 (min_le_right _ _),
      (eqOn_lphRight_lphLocal_Iio γ y_star).2.mono fun _ hy ↦
        lt_of_lt_of_le hy.2 (min_le_right _ _)⟩,
    hC1 (analyticOnNhd_lphLocalRho hγ1 hγ2 hy_star y_star ⟨by linarith, by linarith⟩)
      (eqOn_lphRight_lphLocal_Iio γ y_star).1 (isEulerPoissonSolOn_def.mp hsol).1,
    hC1 (analyticOnNhd_lphLocalOmega hγ1 hγ2 hy_star y_star ⟨by linarith, by linarith⟩)
      (eqOn_lphRight_lphLocal_Iio γ y_star).2 (isEulerPoissonSolOn_def.mp hsol).2.1⟩

end RightMaxTimeAndProfiles

/-! ### 2. Global Supersonic Continuation (`rightMaxTime_eq_top`) and Canonical Properties -/

section GlobalRightSolution

private lemma exists_left_limit_of_deriv_le {a b K : ℝ} {f f' : ℝ → ℝ}
    (hab : a < b) (hK : 0 ≤ K) (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hbd : ∀ x ∈ Set.Ioo a b, |f' x| ≤ K) : ∃ L : ℝ, Tendsto f (𝓝[<] b) (𝓝 L) := by
  have hlip : ∀ x ∈ Set.Ioo a b, ∀ z ∈ Set.Ioo a b, |f z - f x| ≤ K * |z - x| :=
    fun x hx z hz ↦ (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht ↦ (hd t ht).hasDerivWithinAt) (fun t ht ↦ hbd t ht) hx hz
  refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩)
  set δ := ε / (2 * (K + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨f '' Set.Ioo (max a (b - δ)) b,
    image_mem_map (Ioo_mem_nhdsLT (max_lt hab (by linarith))), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩
  have hx_ab : x ∈ Set.Ioo a b := ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hx.2⟩
  have hz_ab : z ∈ Set.Ioo a b := ⟨lt_of_le_of_lt (le_max_left _ _) hz.1, hz.2⟩
  have hxz : |x - z| < δ := abs_lt.mpr
    ⟨by linarith [lt_of_le_of_lt (le_max_right _ _) hx.1, hz.2],
     by linarith [lt_of_le_of_lt (le_max_right _ _) hz.1, hx.2]⟩
  rw [Real.dist_eq]
  calc |f x - f z| ≤ K * |x - z| := hlip z hz_ab x hx_ab
    _ ≤ (K + 1) * δ := by nlinarith [abs_nonneg (x - z)]
    _ = ε / 2 := by dsimp [δ]; field_simp [(by positivity : (K + 1) ≠ 0)]
    _ < ε := half_lt_self hε

private lemma continuousOn_Icc_update_right {a b L : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Set.Ico a b)) (ht : Tendsto f (𝓝[<] b) (𝓝 L)) :
    ContinuousOn (Function.update f b L) (Set.Icc a b) := by
  set g := Function.update f b L
  have hg_eq : Set.EqOn g f (Set.Ico a b) := fun z hz ↦ Function.update_of_ne hz.2.ne L f
  have hg_b : g b = L := Function.update_self b L f
  intro y hy
  rcases eq_or_lt_of_le hy.2 with h_eq | hlt
  · subst h_eq; rw [ContinuousWithinAt, hg_b, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨z₀, hz₀_lt, hz₀_ball⟩ :=
      ((nhdsLT_basis y).tendsto_iff Metric.nhds_basis_ball).mp ht ε hε
    refine ⟨y - max a z₀, sub_pos.mpr (max_lt hab hz₀_lt), fun z hz hz_dist ↦ ?_⟩
    rcases eq_or_lt_of_le hz.2 with h_zb | hz_lt
    · subst h_zb; simp [hg_b, hε]
    · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz_lt)] at hz_dist
      exact hg_eq ⟨hz.1, hz_lt⟩ ▸ Metric.mem_ball.mp
        (hz₀_ball z ⟨lt_of_le_of_lt (le_max_right a z₀) (by linarith), hz_lt⟩)
  · exact ((hfc y ⟨hy.1, hlt⟩).congr hg_eq (hg_eq ⟨hy.1, hlt⟩)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt)))
        fun z hz ↦ ⟨hz.1.1, hz.2⟩)

private lemma hasDerivWithinAt_Icc_right_of_tendsto_deriv {a b d : ℝ} {f f' : ℝ → ℝ}
    (hab : a < b) (hfc : ContinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x) (ht : Tendsto f' (𝓝[<] b) (𝓝 d)) :
    HasDerivWithinAt f d (Set.Icc a b) b := by
  have heq_set : Set.Icc a b = Set.Iic b ∩ Set.Ici a := by ext x; simp [and_comm]
  rw [heq_set, hasDerivWithinAt_inter (Ici_mem_nhds hab), hasDerivWithinAt_iff_tendsto_slope,
    Iic_sdiff_right, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y₀, hy₀_lt, hy₀_ball⟩ :=
    ((nhdsLT_basis b).tendsto_iff Metric.nhds_basis_ball).mp ht ε hε
  filter_upwards [Ioo_mem_nhdsLT (max_lt hab hy₀_lt)] with x hx
  have hx_a : a < x := lt_of_le_of_lt (le_max_left _ _) hx.1
  obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hx.2
    (hfc.mono (Icc_subset_Icc hx_a.le le_rfl)) (fun z hz ↦ hd z ⟨hx_a.trans hz.1, hz.2⟩)
  have hslope_eq : slope f b x = f' c := by
    rw [slope_def_field, hsl]; field_simp [sub_ne_zero.mpr hx.2.ne', sub_ne_zero.mpr hx.2.ne]; ring
  exact hslope_eq ▸ Metric.mem_ball.mp
    (hy₀_ball c ⟨(lt_of_le_of_lt (le_max_right _ _) hx.1).trans hc.1, hc.2⟩)

private lemma extend_sol_to_right_endpoint {γ a b c_S M_bd : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (ha_pos : 0 < a) (hab : a < b) (hc_S : 0 < c_S)
    (hM_bd : 0 < M_bd) (hsol : IsEulerPoissonSolOn γ (Set.Ico a b) ρ ω)
    (hbd : ∀ y ∈ Set.Ico a b,
      c_S ≤ -epG γ y (ρ y) (ω y) ∧ 1 / M_bd ≤ ρ y ∧ ρ y ≤ M_bd ∧ |ω y| ≤ M_bd) :
    ∃ ρ_b ω_b : ℝ, c_S ≤ -epG γ b ρ_b ω_b ∧ 1 / M_bd ≤ ρ_b ∧ ρ_b ≤ M_bd ∧ |ω_b| ≤ M_bd ∧
      IsEulerPoissonSolOn γ (Set.Icc a b) (Function.update ρ b ρ_b) (Function.update ω b ω_b) := by
  have h43 : 0 < 4 - 3 * γ := by linarith
  have hb_pos : 0 < b := ha_pos.trans hab
  set K_H := 2 * M_bd ^ 2 + (γ - 1) * M_bd + (γ - 1) * (2 - γ) + 4 * π / (4 - 3 * γ) * M_bd ^ 2
  have hK_H_nn : 0 ≤ K_H := by
    have : 0 ≤ γ - 1 := by linarith
    have : 0 ≤ 2 - γ := by linarith
    dsimp [K_H]; positivity
  set K := (4 - 3 * γ + 3 * M_bd) / a + b * M_bd * K_H / c_S
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hRHS_bd : ∀ y ∈ Set.Ioo a b,
      |epRhoRHS γ y (ρ y) (ω y)| ≤ K ∧ |epOmegaRHS γ y (ρ y) (ω y)| ≤ K := fun y hy ↦ by
    rcases hbd y ⟨hy.1.le, hy.2⟩ with ⟨hG_c, hρ_lo, hρ_hi, hω_abs⟩
    have hy_pos : 0 < y := ha_pos.trans hy.1
    have hρ_pos : 0 < ρ y := lt_of_lt_of_le (by positivity) hρ_lo
    have hH_abs : |epH γ (ρ y) (ω y)| ≤ K_H := by
      rw [epH_def, sub_eq_add_neg]
      have h1 : |2 * ω y ^ 2 + (γ - 1) * ω y + (γ - 1) * (2 - γ)| ≤
          2 * M_bd ^ 2 + (γ - 1) * M_bd + (γ - 1) * (2 - γ) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_))
          (abs_of_pos (mul_pos (by linarith) (by linarith))).le)
        · rw [abs_mul, abs_of_pos two_pos, abs_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hω_abs 2) two_pos.le
        · rw [abs_mul, abs_of_pos (by linarith)]
          exact mul_le_mul_of_nonneg_left hω_abs (by linarith)
      have h2 : |-(4 * π / (4 - 3 * γ) * ρ y * ω y)| ≤ 4 * π / (4 - 3 * γ) * M_bd ^ 2 := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hρ_pos]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left hρ_hi (by positivity)) hω_abs
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hq : ∀ w, |w| ≤ M_bd →
        |y * w * epH γ (ρ y) (ω y) / epG γ y (ρ y) (ω y)| ≤ b * M_bd * K_H / c_S := fun w hw ↦ by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hy_pos]
      exact div_le_div₀ (by positivity) (mul_le_mul (mul_le_mul hy.2.le hw (abs_nonneg _)
        hb_pos.le) hH_abs (abs_nonneg _) (by positivity)) hc_S (hG_c.trans (neg_le_abs _))
    have hlin_ω : |(4 - 3 * γ - 3 * ω y) / y| ≤ (4 - 3 * γ + 3 * M_bd) / a := by
      rw [abs_div, abs_of_pos hy_pos]
      exact div_le_div₀ (by positivity)
        (abs_le.mpr ⟨by linarith [(abs_le.mp hω_abs).2], by linarith [(abs_le.mp hω_abs).1]⟩)
        ha_pos hy.1.le
    exact ⟨epRhoRHS_def γ y (ρ y) (ω y) ▸ (hq (ρ y) ((abs_of_pos hρ_pos).trans_le hρ_hi)).trans
        (by dsimp [K]; linarith [show 0 ≤ (4 - 3 * γ + 3 * M_bd) / a by positivity]),
      by rw [epOmegaRHS_def, sub_eq_add_neg]
         exact (abs_add_le _ _).trans (add_le_add hlin_ω ((abs_neg _).trans_le (hq (ω y) hω_abs)))⟩
  have hd_Ioo : ∀ y ∈ Set.Ioo a b,
      HasDerivAt ρ (epRhoRHS γ y (ρ y) (ω y)) y ∧ HasDerivAt ω (epOmegaRHS γ y (ρ y) (ω y)) y :=
    fun y hy ↦ hasDerivAt_of_isEulerPoissonSolOn_nhds hsol (Ico_mem_nhds hy.1 hy.2)
  obtain ⟨ρ_b, hρ_tend⟩ := exists_left_limit_of_deriv_le hab hK_nn
    (fun y hy ↦ (hd_Ioo y hy).1) (fun y hy ↦ (hRHS_bd y hy).1)
  obtain ⟨ω_b, hω_tend⟩ := exists_left_limit_of_deriv_le hab hK_nn
    (fun y hy ↦ (hd_Ioo y hy).2) (fun y hy ↦ (hRHS_bd y hy).2)
  have hIco_mem : Set.Ico a b ∈ 𝓝[<] b := Ico_mem_nhdsLT hab
  have hρb_lo := ge_of_tendsto hρ_tend (Eventually.mono hIco_mem fun y hy ↦ (hbd y hy).2.1)
  have hρb_hi := le_of_tendsto hρ_tend (Eventually.mono hIco_mem fun y hy ↦ (hbd y hy).2.2.1)
  have hωb_abs := le_of_tendsto hω_tend.abs (Eventually.mono hIco_mem fun y hy ↦ (hbd y hy).2.2.2)
  have hρb_pos : 0 < ρ_b := lt_of_lt_of_le (by positivity) hρb_lo
  have hG_tend : Tendsto (fun y ↦ epG γ y (ρ y) (ω y)) (𝓝[<] b) (𝓝 (epG γ b ρ_b ω_b)) :=
    ((tendsto_const_nhds.mul ((Real.continuousAt_rpow_const ρ_b (γ - 1)
      (Or.inl hρb_pos.ne')).tendsto.comp hρ_tend)).sub
      (((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).mul (hω_tend.pow 2))).congr
      fun y ↦ (epG_def γ y (ρ y) (ω y)).symm
  have hGb_c := ge_of_tendsto hG_tend.neg (Eventually.mono hIco_mem fun y hy ↦ (hbd y hy).1)
  set ρ₁ := Function.update ρ b ρ_b; set ω₁ := Function.update ω b ω_b
  have hρ₁_eq : Set.EqOn ρ₁ ρ (Set.Ico a b) := fun y hy ↦ Function.update_of_ne hy.2.ne ρ_b ρ
  have hω₁_eq : Set.EqOn ω₁ ω (Set.Ico a b) := fun y hy ↦ Function.update_of_ne hy.2.ne ω_b ω
  have hρ₁_cont := continuousOn_Icc_update_right hab
    (isEulerPoissonSolOn_def.mp hsol).1.continuousOn hρ_tend
  have hω₁_cont := continuousOn_Icc_update_right hab
    (isEulerPoissonSolOn_def.mp hsol).2.1.continuousOn hω_tend
  have hρ₁_pos : ∀ y ∈ Set.Icc a b, 0 < ρ₁ y := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · simpa [ρ₁] using hρb_pos
    · exact hρ₁_eq ⟨hy.1, hlt⟩ ▸ ((isEulerPoissonSolOn_def.mp hsol).2.2 y ⟨hy.1, hlt⟩).2.1
  have hG₁_ne : ∀ y ∈ Set.Icc a b, epG γ y (ρ₁ y) (ω₁ y) ≠ 0 := fun y hy ↦ by
    rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · simp only [ρ₁, ω₁, Function.update_self]; linarith
    · rw [hρ₁_eq ⟨hy.1, hlt⟩, hω₁_eq ⟨hy.1, hlt⟩]
      exact ((isEulerPoissonSolOn_def.mp hsol).2.2 y ⟨hy.1, hlt⟩).2.2.1
  have hG₁_cont : ContinuousOn (fun y ↦ epG γ y (ρ₁ y) (ω₁ y)) (Set.Icc a b) :=
    ((continuousOn_const.mul fun y hy ↦ (Real.continuousAt_rpow_const (ρ₁ y) (γ - 1)
      (Or.inl (hρ₁_pos y hy).ne')).comp_continuousWithinAt (hρ₁_cont y hy)).sub
      ((continuousOn_pow 2).mul (hω₁_cont.pow 2))).congr fun y _ ↦ epG_def γ y (ρ₁ y) (ω₁ y)
  have hH₁_cont : ContinuousOn (fun y ↦ epH γ (ρ₁ y) (ω₁ y)) (Set.Icc a b) :=
    ((((continuousOn_const.mul (hω₁_cont.pow 2)).add (continuousOn_const.mul hω₁_cont)).add
      continuousOn_const).sub ((continuousOn_const.mul hρ₁_cont).mul hω₁_cont)).congr
      fun y _ ↦ epH_def γ (ρ₁ y) (ω₁ y)
  have hdρ₁_cont : ContinuousOn (fun y ↦ epRhoRHS γ y (ρ₁ y) (ω₁ y)) (Set.Icc a b) :=
    (((continuousOn_id.mul hρ₁_cont).mul hH₁_cont).div hG₁_cont hG₁_ne).congr
      fun y _ ↦ epRhoRHS_def γ y (ρ₁ y) (ω₁ y)
  have hdω₁_cont : ContinuousOn (fun y ↦ epOmegaRHS γ y (ρ₁ y) (ω₁ y)) (Set.Icc a b) :=
    (((continuousOn_const.sub (continuousOn_const.mul hω₁_cont)).div continuousOn_id
      fun y hy ↦ (lt_of_lt_of_le ha_pos hy.1).ne').sub
      (((continuousOn_id.mul hω₁_cont).mul hH₁_cont).div hG₁_cont hG₁_ne)).congr
      fun y _ ↦ epOmegaRHS_def γ y (ρ₁ y) (ω₁ y)
  have hext_d : ∀ {f f₁ g g₁ : ℝ → ℝ}, ContinuousOn f₁ (Set.Icc a b) →
      ContinuousOn g₁ (Set.Icc a b) → Set.EqOn f₁ f (Set.Ico a b) → Set.EqOn g₁ g (Set.Ico a b) →
      (∀ z ∈ Set.Ioo a b, HasDerivAt f (g z) z) →
      (∀ z ∈ Set.Ico a b, HasDerivWithinAt f (g z) (Set.Ico a b) z) →
      ∀ y ∈ Set.Icc a b, HasDerivWithinAt f₁ (g₁ y) (Set.Icc a b) y :=
    fun hf₁ hg₁ hfeq hgeq hd_o hd_c y hy ↦ by
      rcases eq_or_lt_of_le hy.2 with h_eq | hlt
      · subst h_eq
        refine hasDerivWithinAt_Icc_right_of_tendsto_deriv hab hf₁ (fun z hz ↦ ?_)
          ((hg₁ y ⟨hab.le, le_rfl⟩).mono_left (nhdsWithin_le_iff.mpr
            (Filter.mem_of_superset (Ioo_mem_nhdsLT hab) fun z hz ↦ ⟨hz.1.le, hz.2.le⟩)))
        exact hgeq ⟨hz.1.le, hz.2⟩ ▸ (hd_o z hz).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ico_mem_nhds hz.1 hz.2) hfeq)
      · have hev : Set.Icc a b ∩ Set.Iio b ⊆ Set.Ico a b := fun z hz ↦ ⟨hz.1.1, hz.2⟩
        exact hgeq ⟨hy.1, hlt⟩ ▸ (hasDerivWithinAt_inter (Iio_mem_nhds hlt)).mp
          (((hd_c y ⟨hy.1, hlt⟩).mono hev).congr (fun z hz ↦ hfeq (hev hz)) (hfeq ⟨hy.1, hlt⟩))
  have hpt : ∀ y ∈ Set.Icc a b, y ≠ 0 ∧ 0 < ρ₁ y ∧ epG γ y (ρ₁ y) (ω₁ y) ≠ 0 ∧
      HasDerivWithinAt ρ₁ (epRhoRHS γ y (ρ₁ y) (ω₁ y)) (Set.Icc a b) y ∧
      HasDerivWithinAt ω₁ (epOmegaRHS γ y (ρ₁ y) (ω₁ y)) (Set.Icc a b) y := fun y hy ↦
    ⟨(lt_of_lt_of_le ha_pos hy.1).ne', hρ₁_pos y hy, hG₁_ne y hy,
      hext_d hρ₁_cont hdρ₁_cont hρ₁_eq (fun z hz ↦ by dsimp only; rw [hρ₁_eq hz, hω₁_eq hz])
        (fun z hz ↦ (hd_Ioo z hz).1)
        (fun z hz ↦ ((isEulerPoissonSolOn_def.mp hsol).2.2 z hz).2.2.2.1) y hy,
      hext_d hω₁_cont hdω₁_cont hω₁_eq (fun z hz ↦ by dsimp only; rw [hρ₁_eq hz, hω₁_eq hz])
        (fun z hz ↦ (hd_Ioo z hz).2)
        (fun z hz ↦ ((isEulerPoissonSolOn_def.mp hsol).2.2 z hz).2.2.2.2) y hy⟩
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  refine ⟨ρ_b, ω_b, hGb_c, hρb_lo, hρb_hi, hωb_abs, isEulerPoissonSolOn_def.mpr ?_⟩
  exact ⟨(contDiffOn_one_iff_derivWithin hud).mpr
      ⟨fun y hy ↦ (hpt y hy).2.2.2.1.differentiableWithinAt,
       hdρ₁_cont.congr fun y hy ↦ (hpt y hy).2.2.2.1.derivWithin (hud y hy)⟩,
    (contDiffOn_one_iff_derivWithin hud).mpr
      ⟨fun y hy ↦ (hpt y hy).2.2.2.2.differentiableWithinAt,
       hdω₁_cont.congr fun y hy ↦ (hpt y hy).2.2.2.2.derivWithin (hud y hy)⟩, hpt⟩

private lemma isSupersonicOn_farField_right {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    IsSupersonicOn γ (Set.Ioi (farFieldSonicPoint γ))
      (farFieldRho γ) (fun _ ↦ farFieldOmega γ) := fun y (hy_gt : farFieldSonicPoint γ < y) ↦ by
  set y_f := farFieldSonicPoint γ
  have hyf_pos : 0 < y_f := farFieldSonicPoint_pos hγ1 hγ2
  have hy_pos : 0 < y := hyf_pos.trans hy_gt
  have hsonic := isSonicPoint_farField hγ1 hγ2
  rw [isSonicPoint_iff, epG_def, sub_eq_zero] at hsonic
  have hrpow_lt : y ^ (-2 / (2 - γ)) < y_f ^ (-2 / (2 - γ)) := by
    rw [show -2 / (2 - γ) = -(2 / (2 - γ)) by ring, Real.rpow_neg hy_pos.le,
      Real.rpow_neg hyf_pos.le]
    exact (inv_lt_inv₀ (Real.rpow_pos_of_pos hy_pos _) (Real.rpow_pos_of_pos hyf_pos _)).mpr
      (Real.rpow_lt_rpow hyf_pos.le hy_gt (div_pos two_pos (by linarith)))
  have hρ_lt : farFieldRho γ y < farFieldRho γ y_f := by
    rw [farFieldRho_def, farFieldRho_def]
    exact mul_lt_mul_of_pos_left hrpow_lt (farFieldKappa_pos hγ1 hγ2)
  have hpow_lt : farFieldRho γ y ^ (γ - 1) < farFieldRho γ y_f ^ (γ - 1) :=
    Real.rpow_lt_rpow (farFieldRho_pos hγ1 hγ2 hy_pos).le hρ_lt (by linarith)
  have h1 : γ * farFieldRho γ y ^ (γ - 1) < y_f ^ 2 * farFieldOmega γ ^ 2 := by
    linarith [mul_lt_mul_of_pos_left hpow_lt (by linarith : 0 < γ)]
  have h2 : y_f ^ 2 * farFieldOmega γ ^ 2 < y ^ 2 * farFieldOmega γ ^ 2 :=
    mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos (farFieldOmega_pos (by linarith)))
  rw [epG_def]; linarith

private lemma isSupersonicRightExtOn_farField {γ : ℝ} (b : ℝ) (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    IsSupersonicRightExtOn γ (farFieldSonicPoint γ) b
      (farFieldRho γ) (fun _ ↦ farFieldOmega γ) := by
  set y_f := farFieldSonicPoint γ
  have hyf_pos : 0 < y_f := farFieldSonicPoint_pos hγ1 hγ2
  have hsup : IsSupersonicOn γ (Set.Ioo y_f b) (farFieldRho γ) (fun _ ↦ farFieldOmega γ) :=
    fun y hy ↦ isSupersonicOn_farField_right hγ1 hγ2 y hy.1
  obtain ⟨hEq_ρ, hEq_ω⟩ := eqOn_lphLocal_farField hγ1 hγ2
  have hsub : Set.Ico y_f (min b (y_f + 2 * lphNu γ)) ⊆
      Set.Ioo (y_f - 2 * lphNu γ) (y_f + 2 * lphNu γ) :=
    fun y hy ↦ ⟨by linarith [hy.1, lphNu_pos hγ1 hγ2], lt_of_lt_of_le hy.2 (min_le_right _ _)⟩
  exact ⟨((isClearedEulerPoissonSolOn_farField hγ1 hγ2).mono
      (fun y (hy : y ∈ Set.Ioo y_f b) ↦ hyf_pos.trans hy.1)).to_nonSonic
      (fun y hy ↦ (hyf_pos.trans hy.1).ne') (fun y hy ↦ (hsup y hy).ne),
    hsup, hEq_ρ.symm.mono hsub, hEq_ω.symm.mono hsub⟩

/-- Global supersonic continuation: $y_{\max}(y_*) = \infty$ across $[y_f(\gamma), y_F(\gamma)]$. -/
theorem rightMaxTime_eq_top {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    rightMaxTime γ y_star = ⊤ := by
  rcases eq_or_lt_of_le hy_star.1 with h_yf | hgt_yf
  · subst h_yf; set y_f := farFieldSonicPoint γ
    have hall : ∀ r : ℝ, ((r : ℝ) : EReal) ≤ rightMaxTime γ y_f := fun r ↦
      (EReal.coe_le_coe_iff.mpr (le_max_left r (y_f + 1))).trans (le_sSup ⟨max r (y_f + 1),
        ⟨lt_of_lt_of_le (by linarith) (le_max_right r (y_f + 1)), farFieldRho γ,
          fun _ ↦ farFieldOmega γ, isSupersonicRightExtOn_farField _ hγ1 hγ2⟩, rfl⟩)
    rcases EReal.exists.mp ⟨rightMaxTime γ y_f, rfl⟩ with hbot | htop | ⟨b, htop⟩
    · exact absurd (le_bot_iff.mp (hbot ▸ hall 0)) (EReal.coe_ne_bot 0)
    · exact htop
    · linarith [EReal.coe_le_coe_iff.mp (htop ▸ hall (b + 1))]
  · have hy_pos : 0 < y_star := lt_trans (farFieldSonicPoint_pos hγ1 hγ2) hgt_yf
    have hν := lphNu_pos hγ1 hγ2
    have hlb := coe_add_two_mul_lphNu_le_rightMaxTime hγ1 hγ2 hy_star
    rcases EReal.exists.mp ⟨rightMaxTime γ y_star, rfl⟩ with hbot | htop | ⟨b, htop⟩
    · exact absurd (le_bot_iff.mp (hbot ▸ hlb)) (EReal.coe_ne_bot _)
    · exact htop
    · exfalso
      have hb_ge : y_star + 2 * lphNu γ ≤ b := EReal.coe_le_coe_iff.mp (htop ▸ hlb)
      obtain ⟨hExt_b, hCρ_b, hCω_b⟩ := isSupersonicRightExtOn_lphRight_of_le_rightMaxTime
        hγ1 hγ2 hy_star (by rw [htop])
      obtain ⟨c_S, hc_S, M_bd, hM_bd, hbounds⟩ := scaledSupersonicS_lower_bound_on_Ioo
        hγ1 hγ2 ⟨hgt_yf, hy_star.2⟩ (by linarith) hExt_b.1 hExt_b.2.1 hCρ_b hCω_b
        (lphRightRho_self γ y_star) (lphRightOmega_self γ y_star)
        (hasDerivAt_lphRightRho_self hγ1 hγ2 hy_star).hasDerivWithinAt
        (hasDerivAt_lphRightOmega_self hγ1 hγ2 hy_star).hasDerivWithinAt
        (ν₀ := lphNu γ) ⟨hν, by linarith⟩
      set a := y_star + lphNu γ; have ha_pos : 0 < a := hy_pos.trans (by dsimp [a]; linarith)
      have hab : a < b := by dsimp [a]; linarith
      obtain ⟨ρ_b, ω_b, hGb_c, hρb_lo, hρb_hi, hωb_abs, hsol_ab⟩ :=
        extend_sol_to_right_endpoint hγ1 hγ2 ha_pos hab hc_S hM_bd
          (isEulerPoissonSolOn_mono_sub hExt_b.1 fun z hz ↦ ⟨by dsimp [a] at hz; linarith [hz.1],
            hz.2⟩) (fun y hy ↦ (hbounds y hy).2)
      obtain ⟨δ_p, hδ_p_mem, hpic⟩ :=
        exists_picard_step_nonSonic γ (ha_pos.trans hab) (by positivity : 0 < 2 * M_bd) hc_S
      obtain ⟨ρ_loc, ω_loc, hsol_loc, hρ_loc_b, hω_loc_b, _, _, hloc_bds, _⟩ :=
        hpic ρ_b ω_b ((one_div_le_one_div_of_le hM_bd (by linarith)).trans hρb_lo)
          (by rw [abs_of_pos (lt_of_lt_of_le (by positivity) hρb_lo)]; linarith)
          (hGb_c.trans (neg_le_abs _))
      set d := max a (b - δ_p / 2); have hd_lt_b : d < b := max_lt hab (by linarith [hδ_p_mem.1])
      have hd_gt_loc : b - δ_p < d := lt_of_lt_of_le (by linarith [hδ_p_mem.1]) (le_max_right _ _)
      obtain ⟨hEq_ov_ρ, hEq_ov_ω⟩ := eqOn_of_isEulerPoissonSolOn_Icc (y₀ := b) ⟨hd_lt_b.le, le_rfl⟩
        (isEulerPoissonSolOn_mono_sub hsol_ab (Icc_subset_Icc (le_max_left _ _) le_rfl))
        (isEulerPoissonSolOn_mono_sub hsol_loc
          (Icc_subset_Icc hd_gt_loc.le (by linarith [hδ_p_mem.1])))
        (by simp [hρ_loc_b]) (by simp [hω_loc_b])
      set ρ_ext : ℝ → ℝ := fun y ↦ if y < b then lphRightRho γ y_star y else ρ_loc y
      set ω_ext : ℝ → ℝ := fun y ↦ if y < b then lphRightOmega γ y_star y else ω_loc y
      have hEq_r : Set.EqOn ρ_ext ρ_loc (Set.Ioo d (b + δ_p)) ∧
          Set.EqOn ω_ext ω_loc (Set.Ioo d (b + δ_p)) := ⟨fun y hy ↦ by
        dsimp [ρ_ext]; split_ifs with hyb
        · have h := hEq_ov_ρ ⟨hy.1.le, hyb.le⟩; rwa [Function.update_of_ne hyb.ne] at h
        · rfl, fun y hy ↦ by
        dsimp [ω_ext]; split_ifs with hyb
        · have h := hEq_ov_ω ⟨hy.1.le, hyb.le⟩; rwa [Function.update_of_ne hyb.ne] at h
        · rfl⟩
      have hsol_ext : IsEulerPoissonSolOn γ (Set.Ioo y_star (b + δ_p)) ρ_ext ω_ext :=
        isEulerPoissonSolOn_of_locally_eq fun y hy ↦ by
          by_cases hyb : y < b
          · exact ⟨Set.Ioo y_star b, Ioo_mem_nhds hy.1 hyb, lphRightRho γ y_star,
              lphRightOmega γ y_star, hExt_b.1,
              fun z hz ↦ ite_eq_left_iff.mpr fun h ↦ absurd hz.2 h,
              fun z hz ↦ ite_eq_left_iff.mpr fun h ↦ absurd hz.2 h⟩
          · exact ⟨Set.Ioo d (b + δ_p), Ioo_mem_nhds (hd_lt_b.trans_le (not_lt.mp hyb)) hy.2,
              ρ_loc, ω_loc, isEulerPoissonSolOn_mono_sub hsol_loc
                (fun z hz ↦ ⟨(hd_gt_loc.trans hz.1).le, hz.2.le⟩), hEq_r.1, hEq_r.2⟩
      have hsup_ext : IsSupersonicOn γ (Set.Ioo y_star (b + δ_p)) ρ_ext ω_ext := fun y hy ↦ by
        dsimp [ρ_ext, ω_ext]; split_ifs with hyb
        · exact hExt_b.2.1 y ⟨hy.1, hyb⟩
        · have h := (hloc_bds y ⟨by linarith [not_lt.mp hyb, hδ_p_mem.1], hy.2.le⟩).2.2.2.2
          linarith [h (by linarith)]
      have hExt_full : IsSupersonicRightExtOn γ y_star (b + δ_p) ρ_ext ω_ext :=
        ⟨hsol_ext, hsup_ext,
          fun y hy ↦ (ite_eq_left_iff.mpr fun h ↦
            absurd (lt_of_lt_of_le hy.2 ((min_le_right _ _).trans hb_ge)) h).trans
            ((eqOn_lphRight_lphLocal_Iio γ y_star).1 (lt_of_lt_of_le hy.2 (min_le_right _ _))),
          fun y hy ↦ (ite_eq_left_iff.mpr fun h ↦
            absurd (lt_of_lt_of_le hy.2 ((min_le_right _ _).trans hb_ge)) h).trans
            ((eqOn_lphRight_lphLocal_Iio γ y_star).2 (lt_of_lt_of_le hy.2 (min_le_right _ _)))⟩
      have hle_b : ((b + δ_p : ℝ) : EReal) ≤ (b : EReal) := htop ▸ rightMaxTime_def γ y_star ▸
        le_sSup ⟨b + δ_p, ⟨by linarith [hδ_p_mem.1], ρ_ext, ω_ext, hExt_full⟩, rfl⟩
      linarith [EReal.coe_le_coe_iff.mp hle_b, hδ_p_mem.1]

/-- `(lphRightRho γ y_star, lphRightOmega γ y_star)` solves the non-sonic ODE on $(y_*, \infty)$. -/
theorem isEulerPoissonSolOn_lphRight {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsEulerPoissonSolOn γ (Set.Ioi y_star) (lphRightRho γ y_star) (lphRightOmega γ y_star) := by
  have htop := rightMaxTime_eq_top hγ1 hγ2 hy_star
  refine isEulerPoissonSolOn_of_locally_eq fun y (hy : y_star < y) ↦ ?_
  obtain ⟨hExt, _, _⟩ := isSupersonicRightExtOn_lphRight_of_le_rightMaxTime hγ1 hγ2 hy_star
    (b := y + 1) (by rw [htop]; exact le_top)
  exact ⟨Set.Ioo y_star (y + 1), Ioo_mem_nhds hy (by linarith),
    lphRightRho γ y_star, lphRightOmega γ y_star, hExt.1, Set.eqOn_refl _ _, Set.eqOn_refl _ _⟩

/-- `(lphRightRho γ y_star, lphRightOmega γ y_star)` is strictly supersonic on $(y_*, \infty)$. -/
theorem isSupersonicOn_lphRight {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsSupersonicOn γ (Set.Ioi y_star) (lphRightRho γ y_star) (lphRightOmega γ y_star) :=
  fun y (hy : y_star < y) ↦ (isSupersonicRightExtOn_lphRight_of_le_rightMaxTime hγ1 hγ2 hy_star
    (b := y + 1) (rightMaxTime_eq_top hγ1 hγ2 hy_star ▸ le_top)).1.2.1 y ⟨hy, lt_add_one y⟩

/-- Real-analyticity of `lphRightRho γ y_star` on $(y_* - 2\nu(\gamma), \infty)$. -/
theorem analyticOnNhd_lphRightRho {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    AnalyticOnNhd ℝ (lphRightRho γ y_star) (Set.Ioi (y_star - 2 * lphNu γ)) := fun y hy ↦ by
  by_cases hy_gt : y_star < y
  · exact (analyticOnNhd_of_isEulerPoissonSolOn_isOpen isOpen_Ioi
      (isEulerPoissonSolOn_lphRight hγ1 hγ2 hy_star)).1 y hy_gt
  · have hy2 : y < y_star + 2 * lphNu γ := by linarith [not_lt.mp hy_gt, lphNu_pos hγ1 hγ2]
    exact (analyticOnNhd_lphLocalRho hγ1 hγ2 hy_star y ⟨hy, hy2⟩).congr
      (eventuallyEq_of_mem (Ioo_mem_nhds hy hy2) (eqOn_lphRight_lphLocal γ y_star).1.symm)

/-- Real-analyticity of `lphRightOmega γ y_star` on $(y_* - 2\nu(\gamma), \infty)$. -/
theorem analyticOnNhd_lphRightOmega {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    AnalyticOnNhd ℝ (lphRightOmega γ y_star) (Set.Ioi (y_star - 2 * lphNu γ)) := fun y hy ↦ by
  by_cases hy_gt : y_star < y
  · exact (analyticOnNhd_of_isEulerPoissonSolOn_isOpen isOpen_Ioi
      (isEulerPoissonSolOn_lphRight hγ1 hγ2 hy_star)).2 y hy_gt
  · have hy2 : y < y_star + 2 * lphNu γ := by linarith [not_lt.mp hy_gt, lphNu_pos hγ1 hγ2]
    exact (analyticOnNhd_lphLocalOmega hγ1 hγ2 hy_star y ⟨hy, hy2⟩).congr
      (eventuallyEq_of_mem (Ioo_mem_nhds hy hy2) (eqOn_lphRight_lphLocal γ y_star).2.symm)

private lemma sub_two_mul_lphNu_lt {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ≤ y) : y_star - 2 * lphNu γ < y := by linarith [lphNu_pos hγ1 hγ2]

/-- $C^1$ regularity of `(lphRightRho γ y_star, lphRightOmega γ y_star)` on $[y_*, \infty)$. -/
theorem contDiffOn_lphRight_Ici {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ContDiffOn ℝ 1 (lphRightRho γ y_star) (Set.Ici y_star) ∧
      ContDiffOn ℝ 1 (lphRightOmega γ y_star) (Set.Ici y_star) :=
  ⟨((analyticOnNhd_lphRightRho hγ1 hγ2 hy_star).contDiffOn_of_completeSpace.of_le le_top).mono
      (fun _ hy ↦ sub_two_mul_lphNu_lt hγ1 hγ2 hy),
    ((analyticOnNhd_lphRightOmega hγ1 hγ2 hy_star).contDiffOn_of_completeSpace.of_le le_top).mono
      (fun _ hy ↦ sub_two_mul_lphNu_lt hγ1 hγ2 hy)⟩

/-- Cleared-denominator Euler-Poisson ODE on $(y_* - 2\nu(\gamma), \infty)$. -/
theorem isClearedEulerPoissonSolOn_lphRight_Ioi {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsClearedEulerPoissonSolOn γ (Set.Ioi (y_star - 2 * lphNu γ))
      (lphRightRho γ y_star) (lphRightOmega γ y_star) := by
  have hcl_loc := isClearedEulerPoissonSolOn_lphLocal hγ1 hγ2 hy_star
  have hcl_right := (isEulerPoissonSolOn_lphRight hγ1 hγ2 hy_star).to_cleared
  refine ⟨(analyticOnNhd_lphRightRho hγ1 hγ2 hy_star).contDiffOn_of_completeSpace.of_le le_top,
    (analyticOnNhd_lphRightOmega hγ1 hγ2 hy_star).contDiffOn_of_completeSpace.of_le le_top,
    fun y hy ↦ ?_⟩
  by_cases hy_gt : y_star < y
  · rcases hcl_right.2.2 y hy_gt with ⟨hρp, dρ, dω, hdρ, hdω, h1, h2⟩
    exact ⟨hρp, dρ, dω, (hdρ.hasDerivAt (Ioi_mem_nhds hy_gt)).hasDerivWithinAt,
      (hdω.hasDerivAt (Ioi_mem_nhds hy_gt)).hasDerivWithinAt, h1, h2⟩
  · have hy2 : y < y_star + 2 * lphNu γ := by linarith [not_lt.mp hy_gt, lphNu_pos hγ1 hγ2]
    have hnhds := Ioo_mem_nhds hy hy2
    obtain ⟨hEq_ρ, hEq_ω⟩ := eqOn_lphRight_lphLocal γ y_star
    rcases hcl_loc.2.2 y ⟨hy, hy2⟩ with ⟨hρp, dρ, dω, hdρ, hdω, h1, h2⟩
    rw [← hEq_ρ ⟨hy, hy2⟩] at hρp; rw [← hEq_ρ ⟨hy, hy2⟩, ← hEq_ω ⟨hy, hy2⟩] at h1 h2
    exact ⟨hρp, dρ, dω,
      ((hdρ.hasDerivAt hnhds).congr_of_eventuallyEq
        (eventuallyEq_of_mem hnhds hEq_ρ)).hasDerivWithinAt,
      ((hdω.hasDerivAt hnhds).congr_of_eventuallyEq
        (eventuallyEq_of_mem hnhds hEq_ω)).hasDerivWithinAt, h1, h2⟩

/-- Cleared-denominator Euler-Poisson ODE on $[y_*, \infty)$. -/
theorem isClearedEulerPoissonSolOn_lphRight_Ici {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsClearedEulerPoissonSolOn γ (Set.Ici y_star)
      (lphRightRho γ y_star) (lphRightOmega γ y_star) :=
  (isClearedEulerPoissonSolOn_lphRight_Ioi hγ1 hγ2 hy_star).mono
    fun _ hy ↦ sub_two_mul_lphNu_lt hγ1 hγ2 hy

/-- Strict density positivity $0 < \rho(y; y_*)$ across $(y_* - 2\nu(\gamma), \infty)$. -/
theorem lphRightRho_pos {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Ioi (y_star - 2 * lphNu γ)) : 0 < lphRightRho γ y_star y :=
  ((isClearedEulerPoissonSolOn_lphRight_Ioi hγ1 hγ2 hy_star).2.2 y hy).1

/-- Unique sonic-point characterization on $(y_* - 2\nu(\gamma), \infty)$. -/
theorem isSonicPoint_lphRight_iff {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Ioi (y_star - 2 * lphNu γ)) :
    IsSonicPoint γ y (lphRightRho γ y_star) (lphRightOmega γ y_star) ↔ y = y_star := by
  refine ⟨fun hsonic ↦ ?_, fun h_eq ↦ ?_⟩
  · by_cases hy_gt : y_star < y
    · exact absurd (isSonicPoint_iff.mp hsonic)
        (isSupersonicOn_lphRight hγ1 hγ2 hy_star y hy_gt).ne
    · have hy2 : y < y_star + 2 * lphNu γ := by linarith [not_lt.mp hy_gt, lphNu_pos hγ1 hγ2]
      obtain ⟨hEq_ρ, hEq_ω⟩ := eqOn_lphRight_lphLocal γ y_star
      rw [isSonicPoint_iff, hEq_ρ ⟨hy, hy2⟩, hEq_ω ⟨hy, hy2⟩, ← isSonicPoint_iff] at hsonic
      exact (isSonicPoint_lphLocal_iff hγ1 hγ2 hy_star ⟨hy, hy2⟩).mp hsonic
  · rw [h_eq, isSonicPoint_iff, lphRightRho_self, lphRightOmega_self]
    exact epG_sonicPair hγ1 hγ2 hy_star

/-- Global uniqueness on $(y_*, \infty)$ for solutions matching `lphLocal` at some $y_0$. -/
theorem eqOn_lphRight_of_isEulerPoissonSolOn_Ioi {γ y_star y₀ : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy₀ : y₀ ∈ Set.Ioo y_star (y_star + 2 * lphNu γ))
    (hsol : IsEulerPoissonSolOn γ (Set.Ioi y_star) ρ ω)
    (hρ₀ : ρ y₀ = lphLocalRho γ y_star y₀) (hω₀ : ω y₀ = lphLocalOmega γ y_star y₀) :
    Set.EqOn ρ (lphRightRho γ y_star) (Set.Ioi y_star) ∧
      Set.EqOn ω (lphRightOmega γ y_star) (Set.Ioi y_star) :=
  eqOn_of_isEulerPoissonSolOn_isPreconnected isPreconnected_Ioi hy₀.1 hsol
    (isEulerPoissonSolOn_lphRight hγ1 hγ2 hy_star)
    (hρ₀.trans ((eqOn_lphRight_lphLocal_Iio γ y_star).1 hy₀.2).symm)
    (hω₀.trans ((eqOn_lphRight_lphLocal_Iio γ y_star).2 hy₀.2).symm)

/-- At $y_* = y_f(\gamma)$, `lphRight` coincides with $(\rho_f, \omega_f)$ above
$y_f(\gamma) - 2\nu(\gamma)$. -/
theorem eqOn_lphRight_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    Set.EqOn (lphRightRho γ (farFieldSonicPoint γ)) (farFieldRho γ)
        (Set.Ioi (farFieldSonicPoint γ - 2 * lphNu γ)) ∧
      Set.EqOn (lphRightOmega γ (farFieldSonicPoint γ)) (fun _ ↦ farFieldOmega γ)
        (Set.Ioi (farFieldSonicPoint γ - 2 * lphNu γ)) := by
  set y_f := farFieldSonicPoint γ; have hν := lphNu_pos hγ1 hγ2
  obtain ⟨hLoc_ρ, hLoc_ω⟩ := eqOn_lphLocal_farField hγ1 hγ2
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · by_cases hy_gt : y_f < y
    · exact (eqOn_lphRight_of_isSupersonicRightExtOn (b := y + 1) (by linarith) hν
        (isSupersonicRightExtOn_farField (y + 1) hγ1 hγ2)).1 ⟨hy_gt.le, by linarith⟩
    · exact ((eqOn_lphRight_lphLocal γ y_f).1 ⟨hy, by linarith [not_lt.mp hy_gt]⟩).trans
        (hLoc_ρ ⟨hy, by linarith [not_lt.mp hy_gt]⟩)
  · by_cases hy_gt : y_f < y
    · exact (eqOn_lphRight_of_isSupersonicRightExtOn (b := y + 1) (by linarith) hν
        (isSupersonicRightExtOn_farField (y + 1) hγ1 hγ2)).2 ⟨hy_gt.le, by linarith⟩
    · exact ((eqOn_lphRight_lphLocal γ y_f).2 ⟨hy, by linarith [not_lt.mp hy_gt]⟩).trans
        (hLoc_ω ⟨hy, by linarith [not_lt.mp hy_gt]⟩)

end GlobalRightSolution

/-! ### 3. Section 3 Headline Theorems and Far-Field Boundary Counterexample -/

section HeadlineTheorems

private lemma lphRight_invariants_and_deriv_omega_pos {γ y_star y : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hy : y ∈ Set.Ioi y_star) :
    RightInvariantAt γ y (lphRightRho γ y_star y) (lphRightOmega γ y_star y)
        (deriv (lphRightRho γ y_star) y) ∧ 0 < deriv (lphRightOmega γ y_star) y := by
  have hy_Icc := Set.Ioc_subset_Icc_self hy_star
  obtain ⟨hCρ, hCω⟩ := contDiffOn_lphRight_Ici hγ1 hγ2 hy_Icc
  have hy_lt : y < y + 1 := lt_add_one y
  have h := trajectory_invariants_and_omega_gt hγ1 hγ2 hy_star (b := y + 1) (hy.trans hy_lt)
    (isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_lphRight hγ1 hγ2 hy_Icc) fun _ hz ↦ hz.1)
    (fun z hz ↦ isSupersonicOn_lphRight hγ1 hγ2 hy_Icc z hz.1)
    (hCρ.mono fun _ hz ↦ hz.1) (hCω.mono fun _ hz ↦ hz.1)
    (lphRightRho_self γ y_star) (lphRightOmega_self γ y_star)
    (hasDerivAt_lphRightRho_self hγ1 hγ2 hy_Icc).hasDerivWithinAt
    (hasDerivAt_lphRightOmega_self hγ1 hγ2 hy_Icc).hasDerivWithinAt y ⟨hy, hy_lt⟩
  exact ⟨h.1, h.2.1⟩

/-- Initial supersonic and continuation inequalities on $(y_*, y_* + \bar\nu)$ for
$y_* \in (y_f(\gamma), y_F(\gamma)]$. -/
theorem lphRight_initial_bounds {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ∃ ν_bar > 0, ∀ y ∈ Set.Ioo y_star (y_star + ν_bar),
      epG γ y (lphRightRho γ y_star y) (lphRightOmega γ y_star y) < 0 ∧
        RightInvariantAt γ y (lphRightRho γ y_star y) (lphRightOmega γ y_star y)
          (deriv (lphRightRho γ y_star) y) := by
  have hy_Icc := Set.Ioc_subset_Icc_self hy_star
  obtain ⟨hCρ, hCω⟩ := contDiffOn_lphRight_Ici hγ1 hγ2 hy_Icc
  obtain ⟨ν_bar, hν_bar, hinit⟩ := exists_right_initial_nhd hγ1 hγ2 hy_star (lphNu_pos hγ1 hγ2)
    (hCρ.mono Icc_subset_Ici_self) (hCω.mono Icc_subset_Ici_self)
    (lphRightRho_self γ y_star) (lphRightOmega_self γ y_star)
    (hasDerivAt_lphRightRho_self hγ1 hγ2 hy_Icc).hasDerivWithinAt
    (hasDerivAt_lphRightOmega_self hγ1 hγ2 hy_Icc).hasDerivWithinAt
  exact ⟨ν_bar, hν_bar.1, fun y hy ↦ ⟨isSupersonicOn_lphRight hγ1 hγ2 hy_Icc y hy.1, hinit y hy⟩⟩

/-- Strict supersonic continuation inequalities (`RightInvariantAt`) and strict density positivity
across $(y_*, \infty)$ for $y_* \in (y_f(\gamma), y_F(\gamma)]$. -/
theorem lphRight_continuation_bounds {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ∀ y ∈ Set.Ioi y_star,
      RightInvariantAt γ y (lphRightRho γ y_star y) (lphRightOmega γ y_star y)
        (deriv (lphRightRho γ y_star) y) ∧ 0 < lphRightRho γ y_star y :=
  fun _ hy ↦ ⟨(lphRight_invariants_and_deriv_omega_pos hγ1 hγ2 hy_star hy).1,
    lphRightRho_pos hγ1 hγ2 (Set.Ioc_subset_Icc_self hy_star)
      (sub_two_mul_lphNu_lt hγ1 hγ2 hy.le)⟩

/-- Closed-endpoint continuation bounds across $[y_f(\gamma), y_F(\gamma)]$ on $(y_*, \infty)$. -/
theorem lphRight_continuation_bounds_closed {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ∀ y ∈ Set.Ioi y_star,
      ((4 - 3 * γ) / 3 < lphRightOmega γ y_star y ∧ lphRightOmega γ y_star y ≤ 2 - γ) ∧
        0 ≤ 4 * π * y ^ 2 * lphRightRho γ y_star y * lphRightOmega γ y_star y / (4 - 3 * γ) -
          2 / (2 - γ) * γ * lphRightRho γ y_star y ^ (γ - 1) ∧
        (-(4 / ((4 - 3 * γ) * (2 - γ))) * (lphRightRho γ y_star y / y) <
            deriv (lphRightRho γ y_star) y ∧
          deriv (lphRightRho γ y_star) y < -(1 / (2 - γ)) * (lphRightRho γ y_star y / y)) ∧
        0 < lphRightRho γ y_star y := by
  rcases eq_or_lt_of_le hy_star.1 with h_yf | hgt_yf
  · subst h_yf; set y_f := farFieldSonicPoint γ
    have h2g : 0 < 2 - γ := by linarith
    obtain ⟨hEq_ρ, hEq_ω⟩ := eqOn_lphRight_farField hγ1 hγ2
    intro y (hy_gt : y_f < y)
    have hy_pos : 0 < y := (farFieldSonicPoint_pos hγ1 hγ2).trans hy_gt
    have hy_Ioi : y ∈ Set.Ioi (y_f - 2 * lphNu γ) := sub_two_mul_lphNu_lt hγ1 hγ2 hy_gt.le
    have hρ_pos : 0 < farFieldRho γ y := farFieldRho_pos hγ1 hγ2 hy_pos
    have hcomp_zero : 4 * π * y ^ 2 * farFieldRho γ y * farFieldOmega γ / (4 - 3 * γ) -
        2 / (2 - γ) * γ * farFieldRho γ y ^ (γ - 1) = 0 := by
      rw [← mul_farFieldCompF_eq (by linarith) hρ_pos, farFieldCompF_farField hγ1 hγ2 hy_pos,
        mul_zero]
    have h1 := (div_eq_iff hρ_pos.ne').mp (deriv_farFieldRho_ratio_eq hγ1 hγ2 hy_pos).1
    have hd_val : deriv (farFieldRho γ) y = -(2 / (2 - γ)) * (farFieldRho γ y / y) := by
      rw [← mul_div_cancel_right₀ (deriv (farFieldRho γ) y) hy_pos.ne', h1]; ring
    have hlo_c : -(4 / ((4 - 3 * γ) * (2 - γ))) < -(2 / (2 - γ)) := by
      rw [neg_lt_neg_iff, div_lt_div_iff₀ h2g (mul_pos (by linarith) h2g)]; nlinarith
    rw [hEq_ρ hy_Ioi, hEq_ω hy_Ioi, (eventuallyEq_of_mem (Ioi_mem_nhds hy_Ioi) hEq_ρ).deriv_eq]
    exact ⟨⟨by rw [farFieldOmega_def]; linarith, by rw [farFieldOmega_def]⟩, hcomp_zero.symm.le,
      ⟨hd_val ▸ mul_lt_mul_of_pos_right hlo_c (div_pos hρ_pos hy_pos),
       hd_val ▸ mul_lt_mul_of_pos_right (neg_lt_neg (div_lt_div_of_pos_right one_lt_two h2g))
         (div_pos hρ_pos hy_pos)⟩, hρ_pos⟩
  · intro y hy
    obtain ⟨hinv, hρ_pos⟩ := lphRight_continuation_bounds hγ1 hγ2 ⟨hgt_yf, hy_star.2⟩ y hy
    exact ⟨⟨hinv.1.1, hinv.1.2.le⟩, hinv.2.1.le, hinv.2.2, hρ_pos⟩

/-- Boundary counterexample at $\gamma = \frac{7}{6}$ and $y_* = y_f(\frac{7}{6})$ showing why
$\omega < 2 - \gamma$, far-field comparison $> 0$, `IsYahilSol`, and $k_1 > 0$ require
$y_* \in (y_f(\gamma), y_F(\gamma)]$. -/
theorem counterexample_lphRight_at_farField :
    let γ : ℝ := 7 / 6
    let y_f : ℝ := farFieldSonicPoint γ
    (∀ y ∈ Set.Ioi y_f, lphRightOmega γ y_f y = 2 - γ) ∧
      ¬ RightInvariantAt γ (y_f + 1) (lphRightRho γ y_f (y_f + 1))
        (lphRightOmega γ y_f (y_f + 1)) (deriv (lphRightRho γ y_f) (y_f + 1)) ∧
      (∀ y ∈ Set.Ioi y_f,
        4 * π * y ^ 2 * lphRightRho γ y_f y * lphRightOmega γ y_f y / (4 - 3 * γ) -
          2 / (2 - γ) * γ * lphRightRho γ y_f y ^ (γ - 1) = 0) ∧
      (∀ y ∈ Set.Ici y_f, selfSimilarVelocity γ y (lphRightOmega γ y_f y) = 0) ∧
      ¬ IsYahilSol γ (Set.Ici y_f) (lphRightRho γ y_f) (lphRightOmega γ y_f) ∧
      (∀ y ∈ Set.Ioi y_f, y ^ (1 / (2 - γ)) * (2 - γ - lphRightOmega γ y_f y) = 0) ∧
      ¬ ∃ k₁ > 0,
        Tendsto (fun y ↦ y ^ (1 / (2 - γ)) * (2 - γ - lphRightOmega γ y_f y)) atTop (𝓝 k₁) := by
  dsimp only; set γ : ℝ := 7 / 6
  have hγ1 : 1 < γ := by norm_num [γ]
  have hγ2 : γ < 4 / 3 := by norm_num [γ]
  set y_f := farFieldSonicPoint γ
  obtain ⟨hEq_ρ, hEq_ω⟩ := eqOn_lphRight_farField hγ1 hγ2
  have hω_Ici : ∀ y ∈ Set.Ici y_f, lphRightOmega γ y_f y = 2 - γ := fun y hy ↦
    (hEq_ω (sub_two_mul_lphNu_lt hγ1 hγ2 hy)).trans (farFieldOmega_def γ)
  have hω_Ioi : ∀ y ∈ Set.Ioi y_f, lphRightOmega γ y_f y = 2 - γ := fun y hy ↦ hω_Ici y hy.le
  have hvel_zero : ∀ y ∈ Set.Ici y_f, selfSimilarVelocity γ y (lphRightOmega γ y_f y) = 0 :=
    fun y hy ↦ by rw [hω_Ici y hy, selfSimilarVelocity_farField]
  have hgap_zero : ∀ y ∈ Set.Ioi y_f,
      y ^ (1 / (2 - γ)) * (2 - γ - lphRightOmega γ y_f y) = 0 :=
    fun y hy ↦ by rw [hω_Ioi y hy, sub_self, mul_zero]
  have hcomp : ∀ y ∈ Set.Ioi y_f,
      4 * π * y ^ 2 * lphRightRho γ y_f y * lphRightOmega γ y_f y / (4 - 3 * γ) -
        2 / (2 - γ) * γ * lphRightRho γ y_f y ^ (γ - 1) = 0 := fun y (hy : y_f < y) ↦ by
    have hy_pos : 0 < y := (farFieldSonicPoint_pos hγ1 hγ2).trans hy
    have hy_Ioi : y ∈ Set.Ioi (y_f - 2 * lphNu γ) := sub_two_mul_lphNu_lt hγ1 hγ2 hy.le
    rw [hEq_ρ hy_Ioi, hEq_ω hy_Ioi, ← mul_farFieldCompF_eq (by linarith)
      (farFieldRho_pos hγ1 hγ2 hy_pos), farFieldCompF_farField hγ1 hγ2 hy_pos, mul_zero]
  refine ⟨hω_Ioi, fun hinv ↦ ?_, hcomp, hvel_zero, fun hyahil ↦ ?_, hgap_zero,
    fun ⟨k₁, hk₁_pos, htend⟩ ↦ ?_⟩
  · linarith [hinv.1.2, hω_Ioi (y_f + 1) (lt_add_one y_f)]
  · have hneg := (isYahilSol_def.mp hyahil).2.2.2 (y_f + 1) (le_add_of_nonneg_right zero_le_one)
      (by linarith [farFieldSonicPoint_pos hγ1 hγ2])
    linarith [hvel_zero (y_f + 1) (le_add_of_nonneg_right zero_le_one)]
  · have hk0 : k₁ = 0 := tendsto_nhds_unique htend (tendsto_const_nhds.congr'
      (Eventually.mono (eventually_gt_atTop y_f) fun y hy ↦ (hgap_zero y hy).symm))
    linarith

/-- Improved upper bound on $\frac{\rho'(y) y}{\rho(y)}$ across $(y_*, \infty)$ for every
$y_* \in [y_f(\gamma), y_F(\gamma)]$. -/
theorem exists_lphRight_rho_deriv_improved {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ∃ δ > 0, ∀ R > max (lphR1 γ y_star) (-2 * γ / ((2 - γ) * (γ + 1)) - δ), ∀ y ∈ Set.Ioi y_star,
      deriv (lphRightRho γ y_star) y * y / lphRightRho γ y_star y < R := by
  rcases eq_or_lt_of_le hy_star.1 with h_yf | hgt_yf
  · subst h_yf; set y_f := farFieldSonicPoint γ
    obtain ⟨hEq_ρ, _⟩ := eqOn_lphRight_farField hγ1 hγ2
    refine ⟨1, zero_lt_one, fun R hR y (hy : y_f < y) ↦ ?_⟩
    have hy_Ioi : y ∈ Set.Ioi (y_f - 2 * lphNu γ) := sub_two_mul_lphNu_lt hγ1 hγ2 hy.le
    rw [(eventuallyEq_of_mem (Ioi_mem_nhds hy_Ioi) hEq_ρ).deriv_eq, hEq_ρ hy_Ioi,
      (deriv_farFieldRho_ratio_eq hγ1 hγ2 ((farFieldSonicPoint_pos hγ1 hγ2).trans hy)).2]
    exact lt_of_le_of_lt (le_max_left _ _) hR
  · obtain ⟨hCρ_all, hCω_all⟩ := contDiffOn_lphRight_Ici hγ1 hγ2 hy_star
    obtain ⟨δ, hδ, himp⟩ := exists_rho_deriv_improved_Ioo hγ1 hγ2 ⟨hgt_yf, hy_star.2⟩
    refine ⟨δ, hδ, fun R hR y (hy : y_star < y) ↦
      himp (b := y + 1) (by linarith)
        (isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_lphRight hγ1 hγ2 hy_star)
          fun _ hz ↦ hz.1)
        (fun z hz ↦ isSupersonicOn_lphRight hγ1 hγ2 hy_star z hz.1)
        (hCρ_all.mono fun _ hz ↦ hz.1) (hCω_all.mono fun _ hz ↦ hz.1)
        (lphRightRho_self γ y_star) (lphRightOmega_self γ y_star)
        (hasDerivAt_lphRightRho_self hγ1 hγ2 hy_star).hasDerivWithinAt
        (hasDerivAt_lphRightOmega_self hγ1 hγ2 hy_star).hasDerivWithinAt hR y ⟨hy, by linarith⟩⟩

/-- Global supersonic right extension theorem across $[y_f(\gamma), y_F(\gamma)]$. -/
theorem lphRight_supersonic_global {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    rightMaxTime γ y_star = ⊤ ∧
      IsEulerPoissonSolOn γ (Set.Ioi y_star) (lphRightRho γ y_star) (lphRightOmega γ y_star) ∧
      IsSupersonicOn γ (Set.Ioi y_star) (lphRightRho γ y_star) (lphRightOmega γ y_star) ∧
      AnalyticOnNhd ℝ (lphRightRho γ y_star) (Set.Ioi y_star) ∧
      AnalyticOnNhd ℝ (lphRightOmega γ y_star) (Set.Ioi y_star) :=
  ⟨rightMaxTime_eq_top hγ1 hγ2 hy_star, isEulerPoissonSolOn_lphRight hγ1 hγ2 hy_star,
    isSupersonicOn_lphRight hγ1 hγ2 hy_star,
    (analyticOnNhd_lphRightRho hγ1 hγ2 hy_star).mono fun _ hy ↦
      sub_two_mul_lphNu_lt hγ1 hγ2 (le_of_lt hy),
    (analyticOnNhd_lphRightOmega hγ1 hγ2 hy_star).mono fun _ hy ↦
      sub_two_mul_lphNu_lt hγ1 hγ2 (le_of_lt hy)⟩

/-- Yahil-type right extension and exact power-law asymptotics as $y \to \infty$ for
$y_* \in (y_f(\gamma), y_F(\gamma)]$. -/
theorem lphRight_yahil_and_asymptotics {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsYahilSol γ (Set.Ici y_star) (lphRightRho γ y_star) (lphRightOmega γ y_star) ∧
      ∃ k₁ > 0, ∃ k₂ > 0,
        Tendsto (fun y ↦ y ^ (1 / (2 - γ)) * (2 - γ - lphRightOmega γ y_star y)) atTop (𝓝 k₁) ∧
        Tendsto (fun y ↦ y ^ (2 / (2 - γ)) * lphRightRho γ y_star y) atTop (𝓝 k₂) := by
  have hy_Icc := Set.Ioc_subset_Icc_self hy_star
  have hy_pos : 0 < y_star := lt_trans (farFieldSonicPoint_pos hγ1 hγ2) hy_star.1
  have hyahil : IsYahilSol γ (Set.Ici y_star) (lphRightRho γ y_star) (lphRightOmega γ y_star) := by
    rw [isYahilSol_def]
    refine ⟨isClearedEulerPoissonSolOn_lphRight_Ici hγ1 hγ2 hy_Icc,
      ⟨y_star, ⟨le_rfl, hy_pos,
        (isSonicPoint_lphRight_iff hγ1 hγ2 hy_Icc (sub_two_mul_lphNu_lt hγ1 hγ2 le_rfl)).mpr rfl⟩,
        fun z hz ↦ (isSonicPoint_lphRight_iff hγ1 hγ2 hy_Icc
          (sub_two_mul_lphNu_lt hγ1 hγ2 hz.1)).mp hz.2.2⟩,
      fun y hy ↦ lphRightRho_pos hγ1 hγ2 hy_Icc (sub_two_mul_lphNu_lt hγ1 hγ2 hy),
      fun y hy _ ↦ ?_⟩
    rw [selfSimilarVelocity_def]
    have hω_lt : lphRightOmega γ y_star y < 2 - γ := by
      rcases eq_or_lt_of_le hy with h_eq | hgt
      · subst h_eq; rw [lphRightOmega_self]; exact sonicOmega0_lt_two_sub_gamma hγ1 hγ2 hy_star
      · exact (lphRight_continuation_bounds hγ1 hγ2 hy_star y hgt).1.1.2
    exact mul_neg_of_pos_of_neg (lt_of_lt_of_le hy_pos hy) (sub_neg.mpr hω_lt)
  obtain ⟨hCρ_Ici, hCω_Ici⟩ := contDiffOn_lphRight_Ici hγ1 hγ2 hy_Icc
  exact ⟨hyahil, supersonic_asymptotics_atTop hγ1 hγ2 hy_star
    (isEulerPoissonSolOn_lphRight hγ1 hγ2 hy_Icc) (isSupersonicOn_lphRight hγ1 hγ2 hy_Icc)
    hCρ_Ici hCω_Ici (lphRightRho_self γ y_star) (lphRightOmega_self γ y_star)
    (hasDerivAt_lphRightRho_self hγ1 hγ2 hy_Icc).hasDerivWithinAt
    (hasDerivAt_lphRightOmega_self hγ1 hγ2 hy_Icc).hasDerivWithinAt⟩

/-- Global monotonicity of `(lphRightRho γ y_star, lphRightOmega γ y_star)` on $[y_*, \infty)$,
with strict derivative signs and strict monotonicity when $y_* > y_f(\gamma)$. -/
theorem lphRight_monotonicity {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    StrictAntiOn (lphRightRho γ y_star) (Set.Ici y_star) ∧
      MonotoneOn (lphRightOmega γ y_star) (Set.Ici y_star) ∧
      (farFieldSonicPoint γ < y_star →
        (∀ y ∈ Set.Ioi y_star,
          deriv (lphRightRho γ y_star) y < 0 ∧ 0 < deriv (lphRightOmega γ y_star) y) ∧
        StrictAntiOn (lphRightRho γ y_star) (Set.Ici y_star) ∧
        StrictMonoOn (lphRightOmega γ y_star) (Set.Ici y_star)) := by
  have hy_pos : 0 < y_star := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy_star.1
  obtain ⟨hCρ_Ici, hCω_Ici⟩ := contDiffOn_lphRight_Ici hγ1 hγ2 hy_star
  have hdρ_neg : ∀ y ∈ Set.Ioi y_star, deriv (lphRightRho γ y_star) y < 0 := fun y hy ↦ by
    obtain ⟨_, _, ⟨_, hd_lt⟩, hρ_pos⟩ := lphRight_continuation_bounds_closed hγ1 hγ2 hy_star y hy
    exact hd_lt.trans (mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos one_pos (by linarith)))
      (div_pos hρ_pos (hy_pos.trans hy)))
  have hρ_anti : StrictAntiOn (lphRightRho γ y_star) (Set.Ici y_star) :=
    strictAntiOn_of_deriv_neg (convex_Ici y_star) hCρ_Ici.continuousOn
      (by rw [interior_Ici]; exact hdρ_neg)
  have hstrict : farFieldSonicPoint γ < y_star →
      (∀ y ∈ Set.Ioi y_star,
        deriv (lphRightRho γ y_star) y < 0 ∧ 0 < deriv (lphRightOmega γ y_star) y) ∧
      StrictAntiOn (lphRightRho γ y_star) (Set.Ici y_star) ∧
      StrictMonoOn (lphRightOmega γ y_star) (Set.Ici y_star) := fun hgt_yf ↦ by
    have hdω_pos : ∀ y ∈ Set.Ioi y_star, 0 < deriv (lphRightOmega γ y_star) y := fun y hy ↦
      (lphRight_invariants_and_deriv_omega_pos hγ1 hγ2 ⟨hgt_yf, hy_star.2⟩ hy).2
    exact ⟨fun y hy ↦ ⟨hdρ_neg y hy, hdω_pos y hy⟩, hρ_anti,
      strictMonoOn_of_deriv_pos (convex_Ici y_star) hCω_Ici.continuousOn
        (by rw [interior_Ici]; exact hdω_pos)⟩
  refine ⟨hρ_anti, ?_, hstrict⟩
  rcases eq_or_lt_of_le hy_star.1 with h_yf | hgt_yf
  · subst h_yf; obtain ⟨_, hEq_ω⟩ := eqOn_lphRight_farField hγ1 hγ2
    intro x hx z hz _
    rw [hEq_ω (sub_two_mul_lphNu_lt hγ1 hγ2 hx), hEq_ω (sub_two_mul_lphNu_lt hγ1 hγ2 hz)]
  · exact (hstrict hgt_yf).2.2.monotoneOn

end HeadlineTheorems

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness at $\gamma = \frac{7}{6}$ and $y_* = y_F(\frac{7}{6})$. -/
theorem witness_rightExtension :
    let γ : ℝ := 7 / 6
    let y_F : ℝ := friedmanSonicPoint γ
    rightMaxTime γ y_F = ⊤ ∧
      IsYahilSol γ (Set.Ici y_F) (lphRightRho γ y_F) (lphRightOmega γ y_F) ∧
      (∃ k₁ > 0, ∃ k₂ > 0,
        Tendsto (fun y ↦ y ^ (1 / (2 - γ)) * (2 - γ - lphRightOmega γ y_F y)) atTop (𝓝 k₁) ∧
        Tendsto (fun y ↦ y ^ (2 / (2 - γ)) * lphRightRho γ y_F y) atTop (𝓝 k₂)) ∧
      (∀ y ∈ Set.Ioi y_F,
        deriv (lphRightRho γ y_F) y < 0 ∧ 0 < deriv (lphRightOmega γ y_F) y) ∧
      StrictAntiOn (lphRightRho γ y_F) (Set.Ici y_F) ∧
      StrictMonoOn (lphRightOmega γ y_F) (Set.Ici y_F) := by
  dsimp only
  have hγ1 : (1 : ℝ) < 7 / 6 := by norm_num
  have hγ2 : (7 / 6 : ℝ) < 4 / 3 := by norm_num
  have hlt := farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2
  obtain ⟨hyahil, hasymp⟩ := lphRight_yahil_and_asymptotics hγ1 hγ2 ⟨hlt, le_rfl⟩
  obtain ⟨hderivs, hanti, hmono⟩ := (lphRight_monotonicity hγ1 hγ2 ⟨hlt.le, le_rfl⟩).2.2 hlt
  exact ⟨rightMaxTime_eq_top hγ1 hγ2 ⟨hlt.le, le_rfl⟩, hyahil, hasymp, hderivs, hanti, hmono⟩

end Witness

end Papers.arxiv_2107_12056

end

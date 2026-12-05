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

public import Papers.arxiv_2107_12056.LocalAnalytic
public import Papers.arxiv_2107_12056.NonSonicODE
public import Papers.arxiv_2107_12056.SubsonicEstimates

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Maximal Left Subsonic Extensions, Sonic Time, and Shooting Partition Sets

This module formalizes the maximal left subsonic extension, sonic time $s(y_*)$, shooting partition
$\mathcal{X}, \mathcal{Y}, \mathcal{Z}$ of $[y_f(\gamma), y_F(\gamma))$, fundamental set $Y$, and
critical sonic parameter $\bar y_* = \inf Y$ from Section 4 (`\label{def:sonictime}`,
lines 1790–1817) of `Arxiv_v1.tex` (`arXiv:2107.12056v1`) under
standard Lean axioms.

## Main declarations

- `IsSubsonicLeftExtOn`, `sonicTimeSet`, `sonicTime`, `lphLeftRho`, `lphLeftOmega`: subsonic left
  extensions, the sonic time $s(y_*)$ (`\label{def:sonictime}`), and the canonical maximal left LPH
  solution agreeing with $(\rho_f, \omega_f)$ with $s(y_f) = 0$ at $y_* = y_f(\gamma)$.
- `sonicSetX`, `sonicSetY`, `sonicSetZ`, `fundamentalSetY`, `critSonicPoint`,
  `farFieldSonicPoint_mem_sonicSetX`, `sonicSet_partition`: shooting partition of
  $[y_f(\gamma), y_F(\gamma))$ and critical sonic point $\bar y_*$ (`\label{def:sonictime}`).

## Source correspondence

Corresponds to Section 4 (`\label{def:sonictime}`, lines 1790–1817) of
`Arxiv_v1.tex` (`arXiv:2107.12056v1`).

## Formalization notes

- **Typographical note on `\label{def:sonictime}` (`Arxiv_v1.tex` line 1805 vs line 2033)**:
  Line 1805 prints $\omega(y; y_*) = \frac{4 - 3\gamma}{3}$ in place of
  $\omega(y; \tilde y_*) = \frac{4 - 3\gamma}{3}$ in the definition of $Y$, clarified on line 2033
  where $Y$ is identified as the connected component of $\mathcal{Y}$ at $y_F$.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology

namespace Papers.arxiv_2107_12056

/-! ### 1. Maximal Subsonic Left Extension and Sonic Time (`\label{def:sonictime}`) -/

section MaximalLeftExtension

/-- Continuity of $y \mapsto G(\gamma, y, \rho(y), \omega(y))$ on a set where $\rho > 0$. -/
theorem continuousOn_epG_of {γ : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hρc : ContinuousOn ρ S) (hωc : ContinuousOn ω S) (hρp : ∀ y ∈ S, 0 < ρ y) :
    ContinuousOn (fun y ↦ epG γ y (ρ y) (ω y)) S :=
  ((continuousOn_const.mul fun y hy ↦ (Real.continuousAt_rpow_const (ρ y) (γ - 1)
    (Or.inl (hρp y hy).ne')).comp_continuousWithinAt (hρc y hy)).sub
    ((continuousOn_pow 2).mul (hωc.pow 2))).congr fun y _ ↦ epG_def γ y (ρ y) (ω y)

/-- Pointwise `HasDerivWithinAt` criterion for `IsEulerPoissonSolOn` on a `UniqueDiffOn` set. -/
theorem isEulerPoissonSolOn_of_pt_hasDerivWithinAt {γ : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (hud : UniqueDiffOn ℝ S)
    (hpt : ∀ y ∈ S, y ≠ 0 ∧ 0 < ρ y ∧ epG γ y (ρ y) (ω y) ≠ 0 ∧
      HasDerivWithinAt ρ (epRhoRHS γ y (ρ y) (ω y)) S y ∧
      HasDerivWithinAt ω (epOmegaRHS γ y (ρ y) (ω y)) S y) :
    IsEulerPoissonSolOn γ S ρ ω := by
  have hρc : ContinuousOn ρ S := fun y hy ↦ (hpt y hy).2.2.2.1.continuousWithinAt
  have hωc : ContinuousOn ω S := fun y hy ↦ (hpt y hy).2.2.2.2.continuousWithinAt
  have hGc := continuousOn_epG_of (γ := γ) hρc hωc fun y hy ↦ (hpt y hy).2.1
  have hHc : ContinuousOn (fun y ↦ epH γ (ρ y) (ω y)) S :=
    ((((continuousOn_const.mul (hωc.pow 2)).add (continuousOn_const.mul hωc)).add
      continuousOn_const).sub ((continuousOn_const.mul hρc).mul hωc)).congr
      fun y _ ↦ epH_def γ (ρ y) (ω y)
  have hdρ : ContinuousOn (fun y ↦ epRhoRHS γ y (ρ y) (ω y)) S :=
    (((continuousOn_id.mul hρc).mul hHc).div hGc fun y hy ↦ (hpt y hy).2.2.1).congr
      fun y _ ↦ epRhoRHS_def γ y (ρ y) (ω y)
  have hdω : ContinuousOn (fun y ↦ epOmegaRHS γ y (ρ y) (ω y)) S :=
    (((continuousOn_const.sub (continuousOn_const.mul hωc)).div continuousOn_id
      fun y hy ↦ (hpt y hy).1).sub (((continuousOn_id.mul hωc).mul hHc).div hGc
      fun y hy ↦ (hpt y hy).2.2.1)).congr fun y _ ↦ epOmegaRHS_def γ y (ρ y) (ω y)
  exact ⟨(contDiffOn_one_iff_derivWithin hud).mpr
      ⟨fun y hy ↦ (hpt y hy).2.2.2.1.differentiableWithinAt,
       hdρ.congr fun y hy ↦ (hpt y hy).2.2.2.1.derivWithin (hud y hy)⟩,
    (contDiffOn_one_iff_derivWithin hud).mpr
      ⟨fun y hy ↦ (hpt y hy).2.2.2.2.differentiableWithinAt,
       hdω.congr fun y hy ↦ (hpt y hy).2.2.2.2.derivWithin (hud y hy)⟩, hpt⟩

/-- Subsonic left extension of `(lphLocalRho γ y_star, lphLocalOmega γ y_star)` onto $(a, y_*)$. -/
def IsSubsonicLeftExtOn (γ y_star a : ℝ) (ρ ω : ℝ → ℝ) : Prop :=
  IsEulerPoissonSolOn γ (Set.Ioo a y_star) ρ ω ∧
    IsSubsonicOn γ (Set.Ioo a y_star) ρ ω ∧
    Set.EqOn ρ (lphLocalRho γ y_star) (Set.Ioc (max a (y_star - 2 * lphNu γ)) y_star) ∧
    Set.EqOn ω (lphLocalOmega γ y_star) (Set.Ioc (max a (y_star - 2 * lphNu γ)) y_star)

theorem isSubsonicLeftExtOn_def (γ y_star a : ℝ) (ρ ω : ℝ → ℝ) :
    IsSubsonicLeftExtOn γ y_star a ρ ω ↔
      IsEulerPoissonSolOn γ (Set.Ioo a y_star) ρ ω ∧
        IsSubsonicOn γ (Set.Ioo a y_star) ρ ω ∧
        Set.EqOn ρ (lphLocalRho γ y_star) (Set.Ioc (max a (y_star - 2 * lphNu γ)) y_star) ∧
        Set.EqOn ω (lphLocalOmega γ y_star) (Set.Ioc (max a (y_star - 2 * lphNu γ)) y_star) :=
  Iff.rfl

/-- Restriction of `IsSubsonicLeftExtOn` from $(a, y_*)$ to $(b, y_*)$ for $a \le b$. -/
theorem IsSubsonicLeftExtOn.mono_left {γ y_star a b : ℝ} {ρ ω : ℝ → ℝ}
    (h : IsSubsonicLeftExtOn γ y_star a ρ ω) (hab : a ≤ b) :
    IsSubsonicLeftExtOn γ y_star b ρ ω :=
  let h1 : Set.Ioo b y_star ⊆ Set.Ioo a y_star := fun _ hy ↦ ⟨hab.trans_lt hy.1, hy.2⟩
  let h2 : Set.Ioc (max b (y_star - 2 * lphNu γ)) y_star ⊆
      Set.Ioc (max a (y_star - 2 * lphNu γ)) y_star :=
    fun _ hy ↦ ⟨(max_le_max_right _ hab).trans_lt hy.1, hy.2⟩
  ⟨isEulerPoissonSolOn_mono_sub h.1 h1, fun y hy ↦ h.2.1 y (h1 hy), h.2.2.1.mono h2,
    h.2.2.2.mono h2⟩

/-- Coherence and uniqueness of subsonic left extensions on $(\max(a_1, a_2), y_*]$. -/
theorem eqOn_of_isSubsonicLeftExtOn {γ y_star a₁ a₂ : ℝ} {ρ₁ ω₁ ρ₂ ω₂ : ℝ → ℝ}
    (ha₁ : a₁ < y_star) (ha₂ : a₂ < y_star) (hν : 0 < lphNu γ)
    (h₁ : IsSubsonicLeftExtOn γ y_star a₁ ρ₁ ω₁)
    (h₂ : IsSubsonicLeftExtOn γ y_star a₂ ρ₂ ω₂) :
    Set.EqOn ρ₁ ρ₂ (Set.Ioc (max a₁ a₂) y_star) ∧
      Set.EqOn ω₁ ω₂ (Set.Ioc (max a₁ a₂) y_star) := by
  let c := max (max a₁ a₂) (y_star - 2 * lphNu γ)
  let y₀ := (c + y_star) / 2
  have hc_lt : c < y_star := max_lt (max_lt ha₁ ha₂) (by linarith)
  have hy₀_gt : c < y₀ := by dsimp [y₀]; linarith
  have hy₀_lt : y₀ < y_star := by dsimp [y₀]; linarith
  have hy₀_1 : y₀ ∈ Set.Ioc (max a₁ (y_star - 2 * lphNu γ)) y_star :=
    ⟨(max_le_max_right _ (le_max_left a₁ a₂)).trans_lt hy₀_gt, hy₀_lt.le⟩
  have hy₀_2 : y₀ ∈ Set.Ioc (max a₂ (y_star - 2 * lphNu γ)) y_star :=
    ⟨(max_le_max_right _ (le_max_right a₁ a₂)).trans_lt hy₀_gt, hy₀_lt.le⟩
  have heq := eqOn_of_isEulerPoissonSolOn_isPreconnected isPreconnected_Ioo
    ⟨(le_max_left (max a₁ a₂) (y_star - 2 * lphNu γ)).trans_lt hy₀_gt, hy₀_lt⟩
    (isEulerPoissonSolOn_mono_sub h₁.1 fun _ hy ↦ ⟨(le_max_left a₁ a₂).trans_lt hy.1, hy.2⟩)
    (isEulerPoissonSolOn_mono_sub h₂.1 fun _ hy ↦ ⟨(le_max_right a₁ a₂).trans_lt hy.1, hy.2⟩)
    ((h₁.2.2.1 hy₀_1).trans (h₂.2.2.1 hy₀_2).symm) ((h₁.2.2.2 hy₀_1).trans (h₂.2.2.2 hy₀_2).symm)
  have hys_1 : y_star ∈ Set.Ioc (max a₁ (y_star - 2 * lphNu γ)) y_star :=
    ⟨max_lt ha₁ (by linarith), le_rfl⟩
  have hys_2 : y_star ∈ Set.Ioc (max a₂ (y_star - 2 * lphNu γ)) y_star :=
    ⟨max_lt ha₂ (by linarith), le_rfl⟩
  exact ⟨fun _ hy ↦ (eq_or_lt_of_le hy.2).elim
      (fun h ↦ h ▸ (h₁.2.2.1 hys_1).trans (h₂.2.2.1 hys_2).symm) (fun h ↦ heq.1 ⟨hy.1, h⟩),
    fun _ hy ↦ (eq_or_lt_of_le hy.2).elim
      (fun h ↦ h ▸ (h₁.2.2.2 hys_1).trans (h₂.2.2.2 hys_2).symm) (fun h ↦ heq.2 ⟨hy.1, h⟩)⟩

/-- Set of strictly positive thresholds $a \in (0, y_*)$ onto $[a, y_*)$ which the local LPH
solution extends as a strictly subsonic $C^1$ Euler-Poisson solution (`\label{def:sonictime}`). -/
def sonicTimeSet (γ y_star : ℝ) : Set ℝ :=
  {a ∈ Set.Ioo 0 y_star | ∃ ρ ω : ℝ → ℝ,
    IsEulerPoissonSolOn γ (Set.Ico a y_star) ρ ω ∧ IsSubsonicOn γ (Set.Ico a y_star) ρ ω ∧
      Set.EqOn ρ (lphLocalRho γ y_star) (Set.Ioo (max a (y_star - 2 * lphNu γ)) y_star) ∧
      Set.EqOn ω (lphLocalOmega γ y_star) (Set.Ioo (max a (y_star - 2 * lphNu γ)) y_star)}

theorem sonicTimeSet_def (γ y_star : ℝ) :
    sonicTimeSet γ y_star =
      {a ∈ Set.Ioo 0 y_star | ∃ ρ ω : ℝ → ℝ,
        IsEulerPoissonSolOn γ (Set.Ico a y_star) ρ ω ∧ IsSubsonicOn γ (Set.Ico a y_star) ρ ω ∧
          Set.EqOn ρ (lphLocalRho γ y_star) (Set.Ioo (max a (y_star - 2 * lphNu γ)) y_star) ∧
          Set.EqOn ω (lphLocalOmega γ y_star) (Set.Ioo (max a (y_star - 2 * lphNu γ)) y_star)} :=
  rfl

/-- Sonic time $s(y_*) = \inf \mathrm{sonicTimeSet}(\gamma, y_*)$ (`\label{def:sonictime}`). -/
def sonicTime (γ y_star : ℝ) : ℝ := sInf (sonicTimeSet γ y_star)

theorem sonicTime_def (γ y_star : ℝ) : sonicTime γ y_star = sInf (sonicTimeSet γ y_star) := rfl

private lemma mem_sonicTimeSet_of_mem_Ioo_local {γ y_star a : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (ha : a ∈ Set.Ioo (y_star - 2 * lphNu γ) y_star) :
    a ∈ sonicTimeSet γ y_star :=
  have h2ν := two_mul_lphNu_lt_farFieldSonicPoint hγ1 hγ2
  let hsub : Set.Ico a y_star ⊆ Set.Ioo (y_star - 2 * lphNu γ) y_star :=
    fun _ hy ↦ ⟨ha.1.trans_le hy.1, hy.2⟩
  ⟨⟨by linarith [hy_star.1, ha.1], ha.2⟩, lphLocalRho γ y_star, lphLocalOmega γ y_star,
    isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_lphLocal_left hγ1 hγ2 hy_star) hsub,
    fun y hy ↦ isSubsonicOn_lphLocal hγ1 hγ2 hy_star y (hsub hy), eqOn_refl _ _, eqOn_refl _ _⟩

private lemma sonicTimeSet_upward {γ y_star a b : ℝ}
    (ha : a ∈ sonicTimeSet γ y_star) (hab : a ≤ b) (hb : b < y_star) :
    b ∈ sonicTimeSet γ y_star := by
  rcases ha with ⟨⟨ha0, _⟩, ρ, ω, hsol, hsub, hρ, hω⟩
  have h1 : Set.Ico b y_star ⊆ Set.Ico a y_star := fun _ hy ↦ ⟨hab.trans hy.1, hy.2⟩
  have h2 : Set.Ioo (max b (y_star - 2 * lphNu γ)) y_star ⊆
      Set.Ioo (max a (y_star - 2 * lphNu γ)) y_star :=
    fun _ hy ↦ ⟨(max_le_max_right _ hab).trans_lt hy.1, hy.2⟩
  exact ⟨⟨ha0.trans_le hab, hb⟩, ρ, ω, isEulerPoissonSolOn_mono_sub hsol h1,
    fun y hy ↦ hsub y (h1 hy), hρ.mono h2, hω.mono h2⟩

private lemma eqOn_of_sonicTimeSet_witness {γ y_star a₁ a₂ : ℝ} {ρ₁ ω₁ ρ₂ ω₂ : ℝ → ℝ}
    (ha₁ : a₁ < y_star) (ha₂ : a₂ < y_star) (hν : 0 < lphNu γ)
    (hsol₁ : IsEulerPoissonSolOn γ (Set.Ico a₁ y_star) ρ₁ ω₁)
    (hρ₁ : Set.EqOn ρ₁ (lphLocalRho γ y_star) (Set.Ioo (max a₁ (y_star - 2 * lphNu γ)) y_star))
    (hω₁ : Set.EqOn ω₁ (lphLocalOmega γ y_star) (Set.Ioo (max a₁ (y_star - 2 * lphNu γ)) y_star))
    (hsol₂ : IsEulerPoissonSolOn γ (Set.Ico a₂ y_star) ρ₂ ω₂)
    (hρ₂ : Set.EqOn ρ₂ (lphLocalRho γ y_star) (Set.Ioo (max a₂ (y_star - 2 * lphNu γ)) y_star))
    (hω₂ : Set.EqOn ω₂ (lphLocalOmega γ y_star) (Set.Ioo (max a₂ (y_star - 2 * lphNu γ)) y_star)) :
    Set.EqOn ρ₁ ρ₂ (Set.Ico (max a₁ a₂) y_star) ∧
      Set.EqOn ω₁ ω₂ (Set.Ico (max a₁ a₂) y_star) := by
  let c := max (max a₁ a₂) (y_star - 2 * lphNu γ)
  have hc_lt : c < y_star := max_lt (max_lt ha₁ ha₂) (by linarith)
  let y₀ := (c + y_star) / 2
  have hy₀_gt : c < y₀ := by dsimp [y₀]; linarith
  have hy₀_lt : y₀ < y_star := by dsimp [y₀]; linarith
  exact eqOn_of_isEulerPoissonSolOn_isPreconnected isPreconnected_Ico
    ⟨(le_max_left _ _).trans hy₀_gt.le, hy₀_lt⟩
    (isEulerPoissonSolOn_mono_sub hsol₁ fun _ hy ↦ ⟨(le_max_left a₁ a₂).trans hy.1, hy.2⟩)
    (isEulerPoissonSolOn_mono_sub hsol₂ fun _ hy ↦ ⟨(le_max_right a₁ a₂).trans hy.1, hy.2⟩)
    ((hρ₁ ⟨(max_le_max_right _ (le_max_left a₁ a₂)).trans_lt hy₀_gt, hy₀_lt⟩).trans
      (hρ₂ ⟨(max_le_max_right _ (le_max_right a₁ a₂)).trans_lt hy₀_gt, hy₀_lt⟩).symm)
    ((hω₁ ⟨(max_le_max_right _ (le_max_left a₁ a₂)).trans_lt hy₀_gt, hy₀_lt⟩).trans
      (hω₂ ⟨(max_le_max_right _ (le_max_right a₁ a₂)).trans_lt hy₀_gt, hy₀_lt⟩).symm)

/-- Gluing two `IsEulerPoissonSolOn` trajectories on $[a, y_0]$ and $[y_0, y_*)$ across $y_0$. -/
theorem glue_isEulerPoissonSolOn_Ico {γ a y₀ y_star : ℝ} {ρ₁ ω₁ ρ₂ ω₂ : ℝ → ℝ}
    (hay₀ : a < y₀) (hy₀s : y₀ < y_star)
    (hsol₁ : IsEulerPoissonSolOn γ (Set.Icc a y₀) ρ₁ ω₁)
    (hsol₂ : IsEulerPoissonSolOn γ (Set.Ico y₀ y_star) ρ₂ ω₂)
    (hρ_eq : ρ₁ y₀ = ρ₂ y₀) (hω_eq : ω₁ y₀ = ω₂ y₀) :
    IsEulerPoissonSolOn γ (Set.Ico a y_star)
      (fun y ↦ if y ≤ y₀ then ρ₁ y else ρ₂ y)
      (fun y ↦ if y ≤ y₀ then ω₁ y else ω₂ y) := by
  let b := (y₀ + y_star) / 2
  have hy₀b : y₀ < b := by dsimp [b]; linarith
  have hby : b < y_star := by dsimp [b]; linarith
  have hgl := glue_isEulerPoissonSolOn_Icc hay₀ hy₀b hsol₁
    (isEulerPoissonSolOn_mono_sub hsol₂ fun _ hy ↦ ⟨hy.1, hy.2.trans_lt hby⟩) hρ_eq hω_eq
  let ρ := fun y ↦ if y ≤ y₀ then ρ₁ y else ρ₂ y
  let ω := fun y ↦ if y ≤ y₀ then ω₁ y else ω₂ y
  have hρ2 : Set.EqOn ρ ρ₂ (Set.Ioo y₀ y_star) := fun _ hy ↦
    ite_eq_right_iff.mpr fun h ↦ absurd hy.1 (not_lt_of_ge h)
  have hω2 : Set.EqOn ω ω₂ (Set.Ioo y₀ y_star) := fun _ hy ↦
    ite_eq_right_iff.mpr fun h ↦ absurd hy.1 (not_lt_of_ge h)
  refine isEulerPoissonSolOn_of_pt_hasDerivWithinAt (uniqueDiffOn_Ico a y_star) fun y hy ↦ ?_
  by_cases hlt : y < b
  · rcases hgl.2.2 y ⟨hy.1, hlt.le⟩ with ⟨hy0, hρp, hG0, hdρ, hdω⟩
    have hmem : Set.Icc a b ∈ 𝓝[Set.Ico a y_star] y :=
      Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
        fun _ ht ↦ ⟨ht.1.1, ht.2.le⟩
    exact ⟨hy0, hρp, hG0, hdρ.mono_of_mem_nhdsWithin hmem, hdω.mono_of_mem_nhdsWithin hmem⟩
  · have hy_Ioo : y ∈ Set.Ioo y₀ y_star := ⟨hy₀b.trans_le (not_lt.mp hlt), hy.2⟩
    rcases hsol₂.2.2 y ⟨hy_Ioo.1.le, hy.2⟩ with ⟨hy0, hρp, hG0, hdρ, hdω⟩
    change y ≠ 0 ∧ 0 < ρ y ∧ epG γ y (ρ y) (ω y) ≠ 0 ∧
      HasDerivWithinAt ρ (epRhoRHS γ y (ρ y) (ω y)) (Set.Ico a y_star) y ∧
      HasDerivWithinAt ω (epOmegaRHS γ y (ρ y) (ω y)) (Set.Ico a y_star) y
    rw [hρ2 hy_Ioo, hω2 hy_Ioo]
    have hnhds : Set.Ioo y₀ y_star ∈ 𝓝 y := Ioo_mem_nhds hy_Ioo.1 hy.2
    have hnhds_Ico : Set.Ico y₀ y_star ∈ 𝓝 y :=
      Filter.mem_of_superset hnhds fun _ ht ↦ ⟨ht.1.le, ht.2⟩
    exact ⟨hy0, hρp, hG0,
      ((hdρ.hasDerivAt hnhds_Ico).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hnhds hρ2)).hasDerivWithinAt,
      ((hdω.hasDerivAt hnhds_Ico).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hnhds hω2)).hasDerivWithinAt⟩

/-- `sonicTimeSet γ y_star` is nonempty for $\gamma \in (1, 4/3)$ and
$y_* \in [y_f(\gamma), y_F(\gamma)]$. -/
theorem sonicTimeSet_nonempty {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    (sonicTimeSet γ y_star).Nonempty :=
  have hν := lphNu_pos hγ1 hγ2
  ⟨y_star - lphNu γ, mem_sonicTimeSet_of_mem_Ioo_local hγ1 hγ2 hy_star ⟨by linarith, by linarith⟩⟩

/-- `sonicTimeSet γ y_star` is bounded below by $0$. -/
theorem bddBelow_sonicTimeSet (γ y_star : ℝ) : BddBelow (sonicTimeSet γ y_star) :=
  ⟨0, fun _ ha ↦ ha.1.1.le⟩

/-- Nonnegativity of the sonic time: $0 \le s(y_*)$. -/
theorem sonicTime_nonneg {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    0 ≤ sonicTime γ y_star :=
  le_csInf (sonicTimeSet_nonempty hγ1 hγ2 hy_star) fun _ ha ↦ ha.1.1.le

/-- Upper bound $s(y_*) \le y_* - 2\nu(\gamma)$. -/
theorem sonicTime_le_sub_two_mul_lphNu {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    sonicTime γ y_star ≤ y_star - 2 * lphNu γ := by
  have hν := lphNu_pos hγ1 hγ2
  by_contra hlt; push Not at hlt
  let a := (y_star - 2 * lphNu γ + min (sonicTime γ y_star) y_star) / 2
  have hle : sonicTime γ y_star ≤ a := csInf_le (bddBelow_sonicTimeSet γ y_star)
    (mem_sonicTimeSet_of_mem_Ioo_local hγ1 hγ2 hy_star
      ⟨by dsimp [a]; linarith [lt_min hlt (by linarith : y_star - 2 * lphNu γ < y_star)],
       by dsimp [a]; linarith [min_le_right (sonicTime γ y_star) y_star]⟩)
  dsimp [a] at hle; linarith [min_le_left (sonicTime γ y_star) y_star]

/-- Strict upper bound $s(y_*) < y_* - \nu(\gamma)$. -/
theorem sonicTime_lt_sub_lphNu {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    sonicTime γ y_star < y_star - lphNu γ :=
  (sonicTime_le_sub_two_mul_lphNu hγ1 hγ2 hy_star).trans_lt (by linarith [lphNu_pos hγ1 hγ2])

/-- Strict inequality $s(y_*) < y_*$. -/
theorem sonicTime_lt_self {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    sonicTime γ y_star < y_star :=
  (sonicTime_lt_sub_lphNu hγ1 hγ2 hy_star).trans (by linarith [lphNu_pos hγ1 hγ2])

/-- `sonicTimeSet γ y_star` equals the open interval $(s(y_*), y_*)$. -/
theorem sonicTimeSet_eq_Ioo {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    sonicTimeSet γ y_star = Set.Ioo (sonicTime γ y_star) y_star := by
  ext a; constructor
  · intro ha; refine ⟨?_, ha.1.2⟩
    by_cases hgt : y_star - 2 * lphNu γ < a
    · exact (sonicTime_le_sub_two_mul_lphNu hγ1 hγ2 hy_star).trans_lt hgt
    · push Not at hgt
      rcases ha with ⟨⟨ha_pos, ha_lt⟩, ρ, ω, hsol, hsub, hρ, hω⟩
      have hρa : 0 < ρ a := (hsol.2.2 a ⟨le_rfl, ha_lt⟩).2.1
      let M : ℝ := max (1 / ρ a) (|ρ a| + |ω a|) + 1
      obtain ⟨δ, hδ_mem, hpic⟩ := exists_picard_step_nonSonic γ ha_pos (M := M) (by positivity)
        (hsub a ⟨le_rfl, ha_lt⟩)
      obtain ⟨ρ_loc, ω_loc, hsol_loc, hρ_loc, hω_loc, _, _, hloc_bds, _⟩ := hpic (ρ a) (ω a)
        ((one_div_le_one_div_of_le (one_div_pos.mpr hρa)
          ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))).trans_eq
          (one_div_one_div _))
        ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (le_abs_self _)
      have hgl := glue_isEulerPoissonSolOn_Ico (by linarith [hδ_mem.1]) ha_lt
        (isEulerPoissonSolOn_mono_sub hsol_loc fun _ hy ↦ ⟨hy.1, by linarith [hy.2, hδ_mem.1]⟩)
        hsol hρ_loc hω_loc
      have hsub_gl : IsSubsonicOn γ (Set.Ico (a - δ) y_star)
          (fun y ↦ if y ≤ a then ρ_loc y else ρ y) (fun y ↦ if y ≤ a then ω_loc y else ω y) :=
        fun y hy ↦ by
          dsimp only; split_ifs with hya
          · exact (div_pos (hsub a ⟨le_rfl, ha_lt⟩) (by norm_num)).trans_le
              ((hloc_bds y ⟨hy.1, by linarith [hya, hδ_mem.1]⟩).2.2.2.1 le_rfl)
          · exact hsub y ⟨(not_le.mp hya).le, hy.2⟩
      have hmax_eq : max (a - δ) (y_star - 2 * lphNu γ) = y_star - 2 * lphNu γ :=
        max_eq_right (by linarith [hδ_mem.1])
      have hle : sonicTime γ y_star ≤ a - δ := csInf_le (bddBelow_sonicTimeSet γ y_star)
        ⟨⟨by linarith [hδ_mem.2], by linarith [hδ_mem.1]⟩, _, _, hgl, hsub_gl,
          fun y hy ↦ by
            rw [hmax_eq] at hy; dsimp only; rw [ite_eq_right_iff.mpr fun _ ↦ by linarith [hy.1]]
            exact hρ (by rwa [max_eq_right hgt]),
          fun y hy ↦ by
            rw [hmax_eq] at hy; dsimp only; rw [ite_eq_right_iff.mpr fun _ ↦ by linarith [hy.1]]
            exact hω (by rwa [max_eq_right hgt])⟩
      linarith [hδ_mem.1]
  · intro ha
    obtain ⟨c, hc_mem, hc_lt⟩ := exists_lt_of_csInf_lt (sonicTimeSet_nonempty hγ1 hγ2 hy_star) ha.1
    exact sonicTimeSet_upward hc_mem hc_lt.le ha.2

/-- Bundled canonical maximal left LPH trajectory pair `(ρ(y; y_*), ω(y; y_*))`. -/
def lphLeftPair (γ y_star y : ℝ) : ℝ × ℝ := by
  classical
  exact if y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) then
    (lphLocalRho γ y_star y, lphLocalOmega γ y_star y)
  else if h : y ∈ sonicTimeSet γ y_star then
    ((Classical.choose h.2) y, (Classical.choose (Classical.choose_spec h.2)) y)
  else (0, 1)

/-- Canonical maximal left LPH density profile $\rho(y; y_*)$ (`\label{def:sonictime}`). -/
def lphLeftRho (γ y_star y : ℝ) : ℝ := (lphLeftPair γ y_star y).1

theorem lphLeftRho_def (γ y_star y : ℝ) : lphLeftRho γ y_star y = (lphLeftPair γ y_star y).1 := rfl

/-- Canonical maximal left LPH relative-velocity profile $\omega(y; y_*)$
(`\label{def:sonictime}`). -/
def lphLeftOmega (γ y_star y : ℝ) : ℝ := (lphLeftPair γ y_star y).2

theorem lphLeftOmega_def (γ y_star y : ℝ) :
    lphLeftOmega γ y_star y = (lphLeftPair γ y_star y).2 := rfl

/-- `(lphLeftRho γ y_star, lphLeftOmega γ y_star)` agrees identically with
`(lphLocalRho γ y_star, lphLocalOmega γ y_star)` on $(y_* - 2\nu(\gamma), y_* + 2\nu(\gamma))$. -/
theorem eqOn_lphLeft_lphLocal (γ y_star : ℝ) :
    Set.EqOn (lphLeftRho γ y_star) (lphLocalRho γ y_star)
      (Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)) ∧
    Set.EqOn (lphLeftOmega γ y_star) (lphLocalOmega γ y_star)
      (Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)) :=
  ⟨fun y hy ↦ by simp [lphLeftRho, lphLeftPair, hy],
   fun y hy ↦ by simp [lphLeftOmega, lphLeftPair, hy]⟩

@[simp, grind =]
theorem lphLeftRho_self {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    lphLeftRho γ y_star y_star = sonicRho0 γ y_star := by
  have hν := lphNu_pos hγ1 hγ2
  rw [(eqOn_lphLeft_lphLocal γ y_star).1 ⟨by linarith, by linarith⟩, lphLocalRho_self]

@[simp, grind =]
theorem lphLeftOmega_self {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    lphLeftOmega γ y_star y_star = sonicOmega0 γ y_star := by
  have hν := lphNu_pos hγ1 hγ2
  rw [(eqOn_lphLeft_lphLocal γ y_star).2 ⟨by linarith, by linarith⟩, lphLocalOmega_self]

@[simp, grind =]
theorem deriv_lphLeftRho_self {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    deriv (lphLeftRho γ y_star) y_star = lphRho1 γ y_star := by
  have hν := lphNu_pos hγ1 hγ2
  rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) (by linarith))
    (eqOn_lphLeft_lphLocal γ y_star).1).deriv_eq, deriv_lphLocalRho_self hγ1 hγ2 hy_star]

@[simp, grind =]
theorem deriv_lphLeftOmega_self {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    deriv (lphLeftOmega γ y_star) y_star = lphOmega1 γ y_star := by
  have hν := lphNu_pos hγ1 hγ2
  rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) (by linarith))
    (eqOn_lphLeft_lphLocal γ y_star).2).deriv_eq, deriv_lphLocalOmega_self hγ1 hγ2 hy_star]

private lemma eqOn_lphLeft_of_sonicTimeSet_witness {γ y_star a : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (ha_mem : a ∈ sonicTimeSet γ y_star)
    (hsol : IsEulerPoissonSolOn γ (Set.Ico a y_star) ρ ω)
    (hρ : Set.EqOn ρ (lphLocalRho γ y_star) (Set.Ioo (max a (y_star - 2 * lphNu γ)) y_star))
    (hω : Set.EqOn ω (lphLocalOmega γ y_star) (Set.Ioo (max a (y_star - 2 * lphNu γ)) y_star)) :
    Set.EqOn (lphLeftRho γ y_star) ρ (Set.Ico a y_star) ∧
      Set.EqOn (lphLeftOmega γ y_star) ω (Set.Ico a y_star) := by
  have hν := lphNu_pos hγ1 hγ2
  have hpoint : ∀ y ∈ Set.Ico a y_star,
      lphLeftRho γ y_star y = ρ y ∧ lphLeftOmega γ y_star y = ω y := fun y hy ↦ by
    by_cases hloc : y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)
    · rw [(eqOn_lphLeft_lphLocal γ y_star).1 hloc, (eqOn_lphLeft_lphLocal γ y_star).2 hloc]
      let m := max a (y_star - 2 * lphNu γ)
      have hm_lt : m < y_star := max_lt ha_mem.1.2 (by linarith)
      let y₀ := (m + y_star) / 2
      have hy₀_Ioo : y₀ ∈ Set.Ioo m y_star := ⟨by dsimp [y₀]; linarith, by dsimp [y₀]; linarith⟩
      have heq := eqOn_of_isEulerPoissonSolOn_isPreconnected
        ((convex_Ico a y_star).inter (convex_Ioo _ _)).isPreconnected
        ⟨⟨(le_max_left _ _).trans hy₀_Ioo.1.le, hy₀_Ioo.2⟩,
         ⟨(le_max_right _ _).trans_lt hy₀_Ioo.1, hy₀_Ioo.2⟩⟩
        (isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_lphLocal_left hγ1 hγ2 hy_star)
          inter_subset_right)
        (isEulerPoissonSolOn_mono_sub hsol inter_subset_left) (hρ hy₀_Ioo).symm (hω hy₀_Ioo).symm
      exact ⟨heq.1 ⟨hy, hloc.1, hy.2⟩, heq.2 ⟨hy, hloc.1, hy.2⟩⟩
    · have hy_mem : y ∈ sonicTimeSet γ y_star := sonicTimeSet_upward ha_mem hy.1 hy.2
      have hp : lphLeftPair γ y_star y = ((Classical.choose hy_mem.2) y,
          (Classical.choose (Classical.choose_spec hy_mem.2)) y) := by
        simp [lphLeftPair, hloc, hy_mem]
      rcases Classical.choose_spec (Classical.choose_spec hy_mem.2) with ⟨hsol_y, _, hρ_y, hω_y⟩
      have heq := eqOn_of_sonicTimeSet_witness hy.2 ha_mem.1.2 hν hsol_y hρ_y hω_y hsol hρ hω
      exact ⟨(congrArg Prod.fst hp).trans (heq.1 ⟨max_le le_rfl hy.1, hy.2⟩),
        (congrArg Prod.snd hp).trans (heq.2 ⟨max_le le_rfl hy.1, hy.2⟩)⟩
  exact ⟨fun y hy ↦ (hpoint y hy).1, fun y hy ↦ (hpoint y hy).2⟩

/-- `(lphLeftRho γ y_star, lphLeftOmega γ y_star)` solves the non-sonic Euler-Poisson ODE system
on $(s(y_*), y_*)$. -/
theorem isEulerPoissonSolOn_lphLeft {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsEulerPoissonSolOn γ (Set.Ioo (sonicTime γ y_star) y_star)
      (lphLeftRho γ y_star) (lphLeftOmega γ y_star) := by
  refine isEulerPoissonSolOn_of_pt_hasDerivWithinAt
    (uniqueDiffOn_Ioo (sonicTime γ y_star) y_star) fun y hy ↦ ?_
  let a := (sonicTime γ y_star + y) / 2
  have hay : a < y := by dsimp [a]; linarith [hy.1]
  have ha_mem : a ∈ sonicTimeSet γ y_star := by
    rw [sonicTimeSet_eq_Ioo hγ1 hγ2 hy_star]; exact ⟨by dsimp [a]; linarith [hy.1], hay.trans hy.2⟩
  rcases ha_mem.2 with ⟨ρ, ω, hsol, _, hρ, hω⟩
  have heq := eqOn_lphLeft_of_sonicTimeSet_witness hγ1 hγ2 hy_star ha_mem hsol hρ hω
  rcases hsol.2.2 y ⟨hay.le, hy.2⟩ with ⟨hy0, hρp, hG0, hdρ, hdω⟩
  rw [← heq.1 ⟨hay.le, hy.2⟩] at hρp hG0 hdρ hdω; rw [← heq.2 ⟨hay.le, hy.2⟩] at hG0 hdρ hdω
  have hnhds : Set.Ioo a y_star ∈ 𝓝 y := Ioo_mem_nhds hay hy.2
  have hnhds_Ico : Set.Ico a y_star ∈ 𝓝 y :=
    Filter.mem_of_superset hnhds fun _ ht ↦ ⟨ht.1.le, ht.2⟩
  exact ⟨hy0, hρp, hG0,
    ((hdρ.hasDerivAt hnhds_Ico).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hnhds fun _ ht ↦ heq.1 ⟨ht.1.le, ht.2⟩)).hasDerivWithinAt,
    ((hdω.hasDerivAt hnhds_Ico).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hnhds fun _ ht ↦ heq.2 ⟨ht.1.le, ht.2⟩)).hasDerivWithinAt⟩

/-- `(lphLeftRho γ y_star, lphLeftOmega γ y_star)` is strictly subsonic on $(s(y_*), y_*)$. -/
theorem isSubsonicOn_lphLeft {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsSubsonicOn γ (Set.Ioo (sonicTime γ y_star) y_star)
      (lphLeftRho γ y_star) (lphLeftOmega γ y_star) := fun y hy ↦ by
  have hy_mem : y ∈ sonicTimeSet γ y_star := by rwa [sonicTimeSet_eq_Ioo hγ1 hγ2 hy_star]
  rcases hy_mem.2 with ⟨ρ, ω, hsol, hsub, hρ, hω⟩
  have heq := eqOn_lphLeft_of_sonicTimeSet_witness hγ1 hγ2 hy_star hy_mem hsol hρ hω
  rw [heq.1 ⟨le_rfl, hy.2⟩, heq.2 ⟨le_rfl, hy.2⟩]; exact hsub y ⟨le_rfl, hy.2⟩

/-- `(lphLeftRho γ y_star, lphLeftOmega γ y_star)` is a subsonic left extension on
$(s(y_*), y_*)$. -/
theorem isSubsonicLeftExtOn_lphLeft {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsSubsonicLeftExtOn γ y_star (sonicTime γ y_star)
      (lphLeftRho γ y_star) (lphLeftOmega γ y_star) :=
  have hsub : Set.Ioc (max (sonicTime γ y_star) (y_star - 2 * lphNu γ)) y_star ⊆
      Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) := by
    rw [max_eq_right (sonicTime_le_sub_two_mul_lphNu hγ1 hγ2 hy_star)]
    exact fun _ hy ↦ ⟨hy.1, hy.2.trans_lt (by linarith [lphNu_pos hγ1 hγ2])⟩
  ⟨isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star, isSubsonicOn_lphLeft hγ1 hγ2 hy_star,
    (eqOn_lphLeft_lphLocal γ y_star).1.mono hsub, (eqOn_lphLeft_lphLocal γ y_star).2.mono hsub⟩

/-- Strict positivity $G(y, \rho(y; y_*), \omega(y; y_*)) > 0$ holds if and only if
$y \in (s(y_*), y_*)$. -/
theorem epG_lphLeft_pos_iff {γ y_star y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    0 < epG γ y (lphLeftRho γ y_star y) (lphLeftOmega γ y_star y) ↔
      y ∈ Set.Ioo (sonicTime γ y_star) y_star := by
  refine ⟨fun hG ↦ ?_, fun hy_mem ↦ isSubsonicOn_lphLeft hγ1 hγ2 hy_star y hy_mem⟩
  by_contra hnot
  by_cases hloc : y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ)
  · have hy_ge : y_star ≤ y := by
      by_contra hlt; push Not at hlt
      exact hnot ⟨(sonicTime_le_sub_two_mul_lphNu hγ1 hγ2 hy_star).trans_lt hloc.1, hlt⟩
    rw [(eqOn_lphLeft_lphLocal γ y_star).1 hloc, (eqOn_lphLeft_lphLocal γ y_star).2 hloc] at hG
    have hle := epG_lphLocal_upper_bound_right hγ1 hγ2 hy_star ⟨hy_ge, hloc.2.le⟩
    have h1 : 0 ≤ farFieldSonicPoint γ * (friedmanOmega γ) ^ 2 * (y - y_star) :=
      mul_nonneg (mul_nonneg (farFieldSonicPoint_pos hγ1 hγ2).le (sq_nonneg _))
        (sub_nonneg.mpr hy_ge)
    linarith
  · have hns : y ∉ sonicTimeSet γ y_star := by rwa [sonicTimeSet_eq_Ioo hγ1 hγ2 hy_star]
    have hρ0 : lphLeftRho γ y_star y = 0 := by simp [lphLeftRho, lphLeftPair, hloc, hns]
    have hω1 : lphLeftOmega γ y_star y = 1 := by simp [lphLeftOmega, lphLeftPair, hloc, hns]
    rw [hρ0, hω1, epG_def, Real.zero_rpow (by linarith : γ - 1 ≠ 0)] at hG
    nlinarith [sq_nonneg y]

private lemma analyticOnNhd_lphLeft {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    AnalyticOnNhd ℝ (lphLeftRho γ y_star) (Set.Ioo (sonicTime γ y_star) (y_star + 2 * lphNu γ)) ∧
    AnalyticOnNhd ℝ (lphLeftOmega γ y_star)
      (Set.Ioo (sonicTime γ y_star) (y_star + 2 * lphNu γ)) := by
  have hν := lphNu_pos hγ1 hγ2
  have han := analyticOnNhd_of_isEulerPoissonSolOn_isOpen isOpen_Ioo
    (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star)
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩ <;>
  · by_cases hlt : y < y_star
    · first | exact han.1 y ⟨hy.1, hlt⟩ | exact han.2 y ⟨hy.1, hlt⟩
    · have hloc : y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) :=
        ⟨by linarith [not_lt.mp hlt], hy.2⟩
      first
      | exact (analyticOnNhd_lphLocalRho hγ1 hγ2 hy_star y hloc).congr
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hloc.1 hloc.2)
            fun _ hz ↦ ((eqOn_lphLeft_lphLocal γ y_star).1 hz).symm)
      | exact (analyticOnNhd_lphLocalOmega hγ1 hγ2 hy_star y hloc).congr
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hloc.1 hloc.2)
            fun _ hz ↦ ((eqOn_lphLeft_lphLocal γ y_star).2 hz).symm)

/-- Real analyticity of `lphLeftRho γ y_star` on $(s(y_*), y_* + 2\nu(\gamma))$. -/
theorem analyticOnNhd_lphLeftRho {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    AnalyticOnNhd ℝ (lphLeftRho γ y_star)
      (Set.Ioo (sonicTime γ y_star) (y_star + 2 * lphNu γ)) :=
  (analyticOnNhd_lphLeft hγ1 hγ2 hy_star).1

/-- Real analyticity of `lphLeftOmega γ y_star` on $(s(y_*), y_* + 2\nu(\gamma))$. -/
theorem analyticOnNhd_lphLeftOmega {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    AnalyticOnNhd ℝ (lphLeftOmega γ y_star)
      (Set.Ioo (sonicTime γ y_star) (y_star + 2 * lphNu γ)) :=
  (analyticOnNhd_lphLeft hγ1 hγ2 hy_star).2

/-- `(lphLeftRho γ y_star, lphLeftOmega γ y_star)` solves the cleared-denominator Euler-Poisson
system on $(s(y_*), y_* + 2\nu(\gamma))$. -/
theorem isClearedEulerPoissonSolOn_lphLeft_Ioo {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsClearedEulerPoissonSolOn γ (Set.Ioo (sonicTime γ y_star) (y_star + 2 * lphNu γ))
      (lphLeftRho γ y_star) (lphLeftOmega γ y_star) := by
  have hν := lphNu_pos hγ1 hγ2
  refine ⟨(analyticOnNhd_lphLeftRho hγ1 hγ2 hy_star).contDiffOn_of_completeSpace.of_le le_top,
    (analyticOnNhd_lphLeftOmega hγ1 hγ2 hy_star).contDiffOn_of_completeSpace.of_le le_top,
    fun y hy ↦ ?_⟩
  by_cases hlt : y < y_star
  · rcases (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star).to_cleared.2.2 y ⟨hy.1, hlt⟩ with
      ⟨hρp, dρ, dω, hdρ, hdω, heq1, heq2⟩
    have hnhds := Ioo_mem_nhds hy.1 hlt
    exact ⟨hρp, dρ, dω, (hdρ.hasDerivAt hnhds).hasDerivWithinAt,
      (hdω.hasDerivAt hnhds).hasDerivWithinAt, heq1, heq2⟩
  · have hy_loc : y ∈ Set.Ioo (y_star - 2 * lphNu γ) (y_star + 2 * lphNu γ) :=
      ⟨by linarith [not_lt.mp hlt], hy.2⟩
    rcases (isClearedEulerPoissonSolOn_lphLocal hγ1 hγ2 hy_star).2.2 y hy_loc with
      ⟨hρp, dρ, dω, hdρ, hdω, heq1, heq2⟩
    have hnhds := Ioo_mem_nhds hy_loc.1 hy_loc.2
    rw [← (eqOn_lphLeft_lphLocal γ y_star).1 hy_loc] at hρp heq1 heq2
    rw [← (eqOn_lphLeft_lphLocal γ y_star).2 hy_loc] at heq1 heq2
    exact ⟨hρp, dρ, dω,
      ((hdρ.hasDerivAt hnhds).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hnhds (eqOn_lphLeft_lphLocal γ y_star).1)).hasDerivWithinAt,
      ((hdω.hasDerivAt hnhds).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hnhds (eqOn_lphLeft_lphLocal γ y_star).2)).hasDerivWithinAt,
      heq1, heq2⟩

/-- `(lphLeftRho γ y_star, lphLeftOmega γ y_star)` solves the cleared-denominator Euler-Poisson
system on $(s(y_*), y_*]$. -/
theorem isClearedEulerPoissonSolOn_lphLeft {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    IsClearedEulerPoissonSolOn γ (Set.Ioc (sonicTime γ y_star) y_star)
      (lphLeftRho γ y_star) (lphLeftOmega γ y_star) :=
  (isClearedEulerPoissonSolOn_lphLeft_Ioo hγ1 hγ2 hy_star).mono
    fun _ hy ↦ ⟨hy.1, hy.2.trans_lt (by linarith [lphNu_pos hγ1 hγ2])⟩

/-- Continuity of `lphLeftRho γ y_star` on $(s(y_*), y_*]$. -/
theorem continuousOn_lphLeftRho_Ioc {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ContinuousOn (lphLeftRho γ y_star) (Set.Ioc (sonicTime γ y_star) y_star) :=
  (isClearedEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star).1.continuousOn

/-- Continuity of `lphLeftOmega γ y_star` on $(s(y_*), y_*]$. -/
theorem continuousOn_lphLeftOmega_Ioc {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ContinuousOn (lphLeftOmega γ y_star) (Set.Ioc (sonicTime γ y_star) y_star) :=
  (isClearedEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star).2.1.continuousOn

/-- Maximality and uniqueness of `(lphLeftRho, lphLeftOmega)` among subsonic left extensions on
$(a, y_*)$ ($a \ge 0$). -/
theorem sonicTime_le_and_eqOn_lphLeft_of_isSubsonicOn {γ y_star a c : ℝ} {ρ ω : ℝ → ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy_star : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (ha0 : 0 ≤ a) (ha_lt : a < y_star) (hc_lt : c < y_star)
    (hsol : IsEulerPoissonSolOn γ (Set.Ioo a y_star) ρ ω)
    (hsub : IsSubsonicOn γ (Set.Ioo a y_star) ρ ω)
    (hρ_loc : Set.EqOn ρ (lphLocalRho γ y_star) (Set.Ioo c y_star))
    (hω_loc : Set.EqOn ω (lphLocalOmega γ y_star) (Set.Ioo c y_star)) :
    sonicTime γ y_star ≤ a ∧
      Set.EqOn ρ (lphLeftRho γ y_star) (Set.Ioo a y_star) ∧
      Set.EqOn ω (lphLeftOmega γ y_star) (Set.Ioo a y_star) := by
  have hν := lphNu_pos hγ1 hγ2
  let m := max a (y_star - 2 * lphNu γ)
  let d := max m c
  have hd_lt : d < y_star := max_lt (max_lt ha_lt (by linarith)) hc_lt
  let y₀ := (d + y_star) / 2
  have hy₀_gt : d < y₀ := by dsimp [y₀]; linarith
  have hy₀_lt : y₀ < y_star := by dsimp [y₀]; linarith
  have hy₀_m : y₀ ∈ Set.Ioo m y_star := ⟨(le_max_left m c).trans_lt hy₀_gt, hy₀_lt⟩
  have hy₀_c : y₀ ∈ Set.Ioo c y_star := ⟨(le_max_right m c).trans_lt hy₀_gt, hy₀_lt⟩
  have heq_m := eqOn_of_isEulerPoissonSolOn_isPreconnected isPreconnected_Ioo hy₀_m
    (isEulerPoissonSolOn_mono_sub hsol fun _ hy ↦ ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩)
    (isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_lphLocal_left hγ1 hγ2 hy_star)
      fun _ hy ↦ ⟨(le_max_right _ _).trans_lt hy.1, hy.2⟩) (hρ_loc hy₀_c) (hω_loc hy₀_c)
  have hs_le : sonicTime γ y_star ≤ a := by
    by_contra hgt; push Not at hgt
    let b := (a + min (sonicTime γ y_star) y_star) / 2
    have hmin_gt : a < min (sonicTime γ y_star) y_star := lt_min hgt ha_lt
    have hb_gt : a < b := by dsimp [b]; linarith
    have hb_lt_ys : b < y_star := by dsimp [b]; linarith [min_le_right (sonicTime γ y_star) y_star]
    have hsub1 : Set.Ico b y_star ⊆ Set.Ioo a y_star := fun _ hy ↦ ⟨hb_gt.trans_le hy.1, hy.2⟩
    have hsub2 : Set.Ioo (max b (y_star - 2 * lphNu γ)) y_star ⊆ Set.Ioo m y_star :=
      fun _ hy ↦ ⟨(max_le_max_right _ hb_gt.le).trans_lt hy.1, hy.2⟩
    have hle := csInf_le (bddBelow_sonicTimeSet γ y_star) ⟨⟨lt_of_le_of_lt ha0 hb_gt, hb_lt_ys⟩,
      ρ, ω, isEulerPoissonSolOn_mono_sub hsol hsub1, fun y hy ↦ hsub y (hsub1 hy),
      heq_m.1.mono hsub2, heq_m.2.mono hsub2⟩
    rw [← sonicTime_def] at hle; dsimp [b] at hle
    linarith [min_le_left (sonicTime γ y_star) y_star]
  have heq_left := eqOn_of_isEulerPoissonSolOn_isPreconnected isPreconnected_Ioo
    ⟨(le_max_left _ _).trans_lt hy₀_m.1, hy₀_m.2⟩ hsol
    (isEulerPoissonSolOn_mono_sub (isEulerPoissonSolOn_lphLeft hγ1 hγ2 hy_star)
      fun _ hy ↦ ⟨hs_le.trans_lt hy.1, hy.2⟩)
    ((hρ_loc hy₀_c).trans ((eqOn_lphLeft_lphLocal γ y_star).1
      ⟨(le_max_right _ _).trans_lt hy₀_m.1, hy₀_m.2.trans (by linarith)⟩).symm)
    ((hω_loc hy₀_c).trans ((eqOn_lphLeft_lphLocal γ y_star).2
      ⟨(le_max_right _ _).trans_lt hy₀_m.1, hy₀_m.2.trans (by linarith)⟩).symm)
  exact ⟨hs_le, heq_left.1, heq_left.2⟩

/-- At $y_* = y_f(\gamma)$, $s(y_f(\gamma)) = 0$ and `(lphLeftRho, lphLeftOmega)` equals
$(\rho_f, \omega_f)$ on $(0, y_f(\gamma)]$. -/
theorem sonicTime_and_eqOn_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    sonicTime γ (farFieldSonicPoint γ) = 0 ∧
      Set.EqOn (lphLeftRho γ (farFieldSonicPoint γ)) (farFieldRho γ)
        (Set.Ioc 0 (farFieldSonicPoint γ)) ∧
      Set.EqOn (lphLeftOmega γ (farFieldSonicPoint γ)) (fun _ ↦ farFieldOmega γ)
        (Set.Ioc 0 (farFieldSonicPoint γ)) := by
  let y_f := farFieldSonicPoint γ
  have hyf_mem : y_f ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨le_rfl, (farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le⟩
  have hyf_pos : 0 < y_f := farFieldSonicPoint_pos hγ1 hγ2
  have hsub_ff : IsSubsonicOn γ (Set.Ioo 0 y_f) (farFieldRho γ) (fun _ ↦ farFieldOmega γ) :=
    fun y hy ↦ by
      have hsonic := isSonicPoint_iff.mp (isSonicPoint_farField hγ1 hγ2)
      rw [epG_def] at hsonic ⊢
      have hρ_gt : farFieldRho γ y_f < farFieldRho γ y := by
        rw [farFieldRho_def, farFieldRho_def]
        exact mul_lt_mul_of_pos_left
          (Real.rpow_lt_rpow_of_neg hy.1 hy.2 (div_neg_of_neg_of_pos (by norm_num) (by linarith)))
          (farFieldKappa_pos hγ1 hγ2)
      have hrpow_gt := Real.rpow_lt_rpow (farFieldRho_pos hγ1 hγ2 hyf_pos).le hρ_gt
        (sub_pos.mpr hγ1)
      have hsq_lt : y ^ 2 * (farFieldOmega γ) ^ 2 < y_f ^ 2 * (farFieldOmega γ) ^ 2 :=
        mul_lt_mul_of_pos_right (by nlinarith [hy.1, hy.2])
          (sq_pos_of_pos (farFieldOmega_pos (by linarith)))
      linarith [mul_lt_mul_of_pos_left hrpow_gt (show 0 < γ by linarith)]
  have hsol_ff : IsEulerPoissonSolOn γ (Set.Ioo 0 y_f)
      (farFieldRho γ) (fun _ ↦ farFieldOmega γ) :=
    ((isClearedEulerPoissonSolOn_farField hγ1 hγ2).mono
      (fun _ (hy : _ ∈ Set.Ioo 0 y_f) ↦ hy.1)).to_nonSonic
      (fun _ hy ↦ hy.1.ne') (fun y hy ↦ (hsub_ff y hy).ne')
  have hloc_ff := eqOn_lphLocal_farField hγ1 hγ2
  have hν := lphNu_pos hγ1 hγ2
  obtain ⟨hs_le, heq_ρ, heq_ω⟩ := sonicTime_le_and_eqOn_lphLeft_of_isSubsonicOn hγ1 hγ2 hyf_mem
    le_rfl hyf_pos (c := y_f - 2 * lphNu γ) (by linarith) hsol_ff hsub_ff
    (fun _ hy ↦ (hloc_ff.1 ⟨hy.1, hy.2.trans (by linarith)⟩).symm)
    (fun _ hy ↦ (hloc_ff.2 ⟨hy.1, hy.2.trans (by linarith)⟩).symm)
  refine ⟨le_antisymm hs_le (sonicTime_nonneg hγ1 hγ2 hyf_mem), fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · rw [lphLeftRho_self hγ1 hγ2, sonicRho0_def, sonicOmega0_farField hγ1 hγ2,
        sonicDensityOfOmega_farField (by linarith), farFieldRho_at_sonic hγ1 hγ2]
    · exact (heq_ρ ⟨hy.1, hlt⟩).symm
  · rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · rw [lphLeftOmega_self hγ1 hγ2, sonicOmega0_farField hγ1 hγ2]
    · exact (heq_ω ⟨hy.1, hlt⟩).symm

/-- Explicit vanishing of the sonic time at the far-field sonic point: $s(y_f(\gamma)) = 0$. -/
@[simp, grind =]
theorem sonicTime_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    sonicTime γ (farFieldSonicPoint γ) = 0 :=
  (sonicTime_and_eqOn_farField hγ1 hγ2).1

end MaximalLeftExtension

/-! ### 2. Partition Sets $\mathcal{X}, \mathcal{Y}, \mathcal{Z}$, Fundamental Set $Y$, and
Critical Sonic Point $\bar y_*$ (`\label{def:sonictime}`) -/

section PartitionSets

/-- Partition set $\mathcal{X}$ (`\label{def:sonictime}`): sonic parameters
$y_* \in [y_f(\gamma), y_F(\gamma))$ whose maximal left relative velocity $\omega(\cdot; y_*)$ is
bounded below on $(s(y_*), y_*)$ with infimum strictly above $\frac{4 - 3\gamma}{3}$. -/
def sonicSetX (γ : ℝ) : Set ℝ :=
  {y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) |
    BddBelow (lphLeftOmega γ y_star '' Set.Ioo (sonicTime γ y_star) y_star) ∧
      (4 - 3 * γ) / 3 < sInf (lphLeftOmega γ y_star '' Set.Ioo (sonicTime γ y_star) y_star)}

theorem sonicSetX_def (γ : ℝ) :
    sonicSetX γ =
      {y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) |
        BddBelow (lphLeftOmega γ y_star '' Set.Ioo (sonicTime γ y_star) y_star) ∧
          (4 - 3 * γ) / 3 <
            sInf (lphLeftOmega γ y_star '' Set.Ioo (sonicTime γ y_star) y_star)} := rfl

@[simp, grind =]
theorem mem_sonicSetX_iff {γ y_star : ℝ} :
    y_star ∈ sonicSetX γ ↔
      y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧
        BddBelow (lphLeftOmega γ y_star '' Set.Ioo (sonicTime γ y_star) y_star) ∧
        (4 - 3 * γ) / 3 < sInf (lphLeftOmega γ y_star '' Set.Ioo (sonicTime γ y_star) y_star) :=
  Iff.rfl

/-- Partition set $\mathcal{Y}$ (`\label{def:sonictime}`): sonic parameters
$y_* \in [y_f(\gamma), y_F(\gamma))$ for which $\omega(y; y_*) = \frac{4 - 3\gamma}{3}$ at some
$y \in (s(y_*), y_*)$. -/
def sonicSetY (γ : ℝ) : Set ℝ :=
  {y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) |
    ∃ y ∈ Set.Ioo (sonicTime γ y_star) y_star, lphLeftOmega γ y_star y = (4 - 3 * γ) / 3}

theorem sonicSetY_def (γ : ℝ) :
    sonicSetY γ =
      {y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) |
        ∃ y ∈ Set.Ioo (sonicTime γ y_star) y_star, lphLeftOmega γ y_star y = (4 - 3 * γ) / 3} :=
  rfl

@[simp, grind =]
theorem mem_sonicSetY_iff {γ y_star : ℝ} :
    y_star ∈ sonicSetY γ ↔
      y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧
        ∃ y ∈ Set.Ioo (sonicTime γ y_star) y_star, lphLeftOmega γ y_star y = (4 - 3 * γ) / 3 :=
  Iff.rfl

/-- Partition set $\mathcal{Z}$ (`\label{def:sonictime}`): sonic parameters
$y_* \in [y_f(\gamma), y_F(\gamma))$ with $\omega(y; y_*) > \frac{4 - 3\gamma}{3}$ on
$(s(y_*), y_*)$ and $\inf_{y \in (s(y_*), y_*)} \omega(y; y_*) \le \frac{4 - 3\gamma}{3}$. -/
def sonicSetZ (γ : ℝ) : Set ℝ :=
  {y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) |
    (∀ y ∈ Set.Ioo (sonicTime γ y_star) y_star, (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y) ∧
      sInf (lphLeftOmega γ y_star '' Set.Ioo (sonicTime γ y_star) y_star) ≤ (4 - 3 * γ) / 3}

theorem sonicSetZ_def (γ : ℝ) :
    sonicSetZ γ =
      {y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) |
        (∀ y ∈ Set.Ioo (sonicTime γ y_star) y_star, (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y) ∧
          sInf (lphLeftOmega γ y_star '' Set.Ioo (sonicTime γ y_star) y_star) ≤
            (4 - 3 * γ) / 3} := rfl

@[simp, grind =]
theorem mem_sonicSetZ_iff {γ y_star : ℝ} :
    y_star ∈ sonicSetZ γ ↔
      y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧
        (∀ y ∈ Set.Ioo (sonicTime γ y_star) y_star, (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y) ∧
        sInf (lphLeftOmega γ y_star '' Set.Ioo (sonicTime γ y_star) y_star) ≤ (4 - 3 * γ) / 3 :=
  Iff.rfl

/-- Fundamental set $Y$ (`\label{def:sonictime}`): sonic parameters
$y_* \in [y_f(\gamma), y_F(\gamma))$ with $[y_*, y_F(\gamma)) \subseteq \mathcal{Y}$. -/
def fundamentalSetY (γ : ℝ) : Set ℝ :=
  {y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) |
    ∀ y_tilde ∈ Set.Ico y_star (friedmanSonicPoint γ), y_tilde ∈ sonicSetY γ}

theorem fundamentalSetY_def (γ : ℝ) :
    fundamentalSetY γ =
      {y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) |
        ∀ y_tilde ∈ Set.Ico y_star (friedmanSonicPoint γ), y_tilde ∈ sonicSetY γ} := rfl

@[simp, grind =]
theorem mem_fundamentalSetY_iff {γ y_star : ℝ} :
    y_star ∈ fundamentalSetY γ ↔
      y_star ∈ Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) ∧
        ∀ y_tilde ∈ Set.Ico y_star (friedmanSonicPoint γ), y_tilde ∈ sonicSetY γ := Iff.rfl

/-- Inclusion $Y \subseteq \mathcal{Y}$. -/
theorem fundamentalSetY_subset_sonicSetY (γ : ℝ) : fundamentalSetY γ ⊆ sonicSetY γ :=
  fun y_star hy ↦ hy.2 y_star ⟨le_rfl, hy.1.2⟩

/-- `fundamentalSetY γ` is bounded below by $y_f(\gamma)$. -/
theorem bddBelow_fundamentalSetY (γ : ℝ) : BddBelow (fundamentalSetY γ) :=
  ⟨farFieldSonicPoint γ, fun _ hy ↦ hy.1.1⟩

/-- Critical sonic parameter $\bar y_* = \inf Y$ (`\label{def:sonictime}`). -/
def critSonicPoint (γ : ℝ) : ℝ := sInf (fundamentalSetY γ)

theorem critSonicPoint_def (γ : ℝ) : critSonicPoint γ = sInf (fundamentalSetY γ) := rfl

/-- The far-field sonic parameter belongs to $\mathcal{X}$: $y_f(\gamma) \in \mathcal{X}$. -/
theorem farFieldSonicPoint_mem_sonicSetX {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    farFieldSonicPoint γ ∈ sonicSetX γ := by
  let y_f := farFieldSonicPoint γ
  obtain ⟨hs0, _, heq_ω⟩ := sonicTime_and_eqOn_farField hγ1 hγ2
  have himg_ne : (lphLeftOmega γ y_f '' Set.Ioo (sonicTime γ y_f) y_f).Nonempty := by
    rw [hs0]; exact (Set.nonempty_Ioo.mpr (farFieldSonicPoint_pos hγ1 hγ2)).image _
  have hlb : ∀ x ∈ lphLeftOmega γ y_f '' Set.Ioo (sonicTime γ y_f) y_f, farFieldOmega γ ≤ x := by
    rintro _ ⟨y, hy, rfl⟩; rw [hs0] at hy; exact (heq_ω ⟨hy.1, hy.2.le⟩).symm.le
  exact ⟨⟨le_rfl, farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2⟩, ⟨farFieldOmega γ, hlb⟩,
    (friedmanOmega_def γ ▸ friedmanOmega_lt_farFieldOmega γ).trans_le (le_csInf himg_ne hlb)⟩

/-- Partition of $[y_f(\gamma), y_F(\gamma))$ into $\mathcal{X}, \mathcal{Y}, \mathcal{Z}$. -/
theorem sonicSet_partition {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    Disjoint (sonicSetX γ) (sonicSetY γ) ∧
    Disjoint (sonicSetX γ) (sonicSetZ γ) ∧
    Disjoint (sonicSetY γ) (sonicSetZ γ) ∧
    sonicSetX γ ∪ sonicSetY γ ∪ sonicSetZ γ =
      Set.Ico (farFieldSonicPoint γ) (friedmanSonicPoint γ) := by
  refine ⟨Set.disjoint_left.mpr fun _ hX ⟨_, y, hy, hωy⟩ ↦ by
      linarith [csInf_le hX.2.1 ⟨y, hy, hωy⟩, hX.2.2],
    Set.disjoint_left.mpr fun _ hX hZ ↦ by linarith [hX.2.2, hZ.2.2],
    Set.disjoint_left.mpr fun _ ⟨_, y, hy, hωy⟩ hZ ↦ by linarith [hZ.2.1 y hy],
    Set.Subset.antisymm (by rintro _ ((h | h) | h) <;> exact h.1) fun y_star hy ↦ ?_⟩
  have hy_Icc : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) := ⟨hy.1, hy.2.le⟩
  by_cases hall : ∀ y ∈ Set.Ioo (sonicTime γ y_star) y_star,
      (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y
  · have hbdd : BddBelow (lphLeftOmega γ y_star '' Set.Ioo (sonicTime γ y_star) y_star) :=
      ⟨(4 - 3 * γ) / 3, by rintro _ ⟨y, hy_m, rfl⟩; exact (hall y hy_m).le⟩
    rcases lt_or_ge ((4 - 3 * γ) / 3)
        (sInf (lphLeftOmega γ y_star '' Set.Ioo (sonicTime γ y_star) y_star)) with hgt | hle
    · exact Or.inl (Or.inl ⟨hy, hbdd, hgt⟩)
    · exact Or.inr ⟨hy, hall, hle⟩
  · push Not at hall
    rcases hall with ⟨y₁, hy₁, hω₁⟩
    have hω_ys : (4 - 3 * γ) / 3 < lphLeftOmega γ y_star y_star := by
      rw [lphLeftOmega_self hγ1 hγ2, ← friedmanOmega_def, ← sonicOmega0_friedman hγ1 hγ2]
      exact sonicOmega0_strictAntiOn hγ1 hγ2 hy_Icc
        ⟨(farFieldSonicPoint_lt_friedmanSonicPoint hγ1 hγ2).le, le_rfl⟩ hy.2
    obtain ⟨y, hy_sub, hωy⟩ := intermediate_value_Icc hy₁.2.le
      ((continuousOn_lphLeftOmega_Ioc hγ1 hγ2 hy_Icc).mono fun _ hz ↦ ⟨hy₁.1.trans_le hz.1, hz.2⟩)
      ⟨hω₁, hω_ys.le⟩
    have hy_lt : y < y_star := (eq_or_lt_of_le hy_sub.2).elim (fun h ↦ by linarith [h ▸ hωy]) id
    exact Or.inl (Or.inr ⟨hy, y, ⟨hy₁.1.trans_le hy_sub.1, hy_lt⟩, hωy⟩)

end PartitionSets

end Papers.arxiv_2107_12056

end

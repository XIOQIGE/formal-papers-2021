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

public import Papers.arxiv_2107_12056.OriginAsymptotics
public import Papers.arxiv_2107_12056.RightExtension
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Global Existence, Analyticity, and Monotonicity of Yahil-Type Self-Similar Solutions

Formalizes Section 5 (`Proof of the main theorem`) and the
headline existence theorem (Theorem 1.3, Definition 1.2) of
`arXiv:2107.12056v1` under standard Lean axioms:

- `yahilRho`, `yahilOmega`: the global self-similar density and rescaled relative velocity on
  $[0, \infty)$ obtained by gluing the critical left trajectory `(critLeftRho γ, critLeftOmega γ)`
  on $[0, \bar y_*)$ with the global supersonic right extension
  `(lphRightRho γ (critSonicPoint γ), lphRightOmega γ (critSonicPoint γ))` on $[\bar y_*, \infty)$,
  with exact agreement on the overlap $(\bar y_* - 2\nu(\gamma), \bar y_*)$.
- `analyticOnNhd_yahilRho`, `analyticOnNhd_yahilOmega`, `analyticOnNhd_even_ext_yahil`,
  `contDiffOn_yahilRho`, `contDiffOn_yahilOmega`: real-analyticity on $(0, \infty)$ (including
  across the sonic point $\bar y_*$), even real-analyticity across the scaling origin $y = 0$,
  and $C^\infty$ regularity on $[0, \infty)$.
- `isClearedEulerPoissonSolOn_yahil`, `isEulerPoissonSolOn_yahil`, `isYahilSol_yahil`: global
  cleared-denominator solvability on $[0, \infty)$, non-sonic ODE solvability on
  $(0, \infty) \setminus \{\bar y_*\}$, and verification of the Yahil-type conditions
  (`\label{D:YAHIL}`) with unique sonic point $y_* = \bar y_*$.
- `yahil_initial_and_boundary_conditions`: initial conditions $\rho(0) > \frac{1}{6\pi} > 0$,
  $\omega(0) = \frac{4 - 3\gamma}{3}$ (`\label{eq:IC}`) and asymptotic far-field decay
  $\rho(y) \sim k_2 y^{-2/(2-\gamma)}$, $\lim_{y \to \infty} \omega(y) = 2 - \gamma$
  (`\label{eq:BC}`).
- `yahil_physical_bounds`, `yahil_strict_monotonicity`: global positivity $\rho(y) > 0$, physical
  infall velocity bounds $-\frac{2}{3} y < u(y) < 0$ (`\label{E:RHOOMBOUNDS}`), and strict
  monotonicity $\rho'(y) < 0$, $\omega'(y) > 0$ (`\label{E:MONOTONICITY}`).
- `main_theorem_yahil_existence`: full statement and proof of Theorem 1.3 (`\label{T:MAIN}`).
- `witness_mainTheorem`: concrete non-vacuity witness at $\gamma = 7 / 6$.
-/

public section

noncomputable section

open Real Set Filter Topology

namespace Papers.arxiv_2107_12056

private lemma critSonicPoint_pos' {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    0 < critSonicPoint γ :=
  (farFieldSonicPoint_pos hγ1 hγ2).trans (farFieldSonicPoint_lt_critSonicPoint hγ1 hγ2)

private lemma critSonicPoint_mem_Icc' {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    critSonicPoint γ ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
  let h := critSonicPoint_mem_Ico hγ1 hγ2; ⟨h.1, h.2.le⟩

/-! ### 1. Global Glued Yahil Solution `(yahilRho, yahilOmega)` -/

section GlobalGluing

/-- Global self-similar density profile $\rho(y)$ on $[0, \infty)$ associated to the critical
sonic parameter $\bar y_*(\gamma)$ (`\label{E:SOLUTION}`). -/
def yahilRho (γ y : ℝ) : ℝ :=
  if y < critSonicPoint γ then critLeftRho γ y else lphRightRho γ (critSonicPoint γ) y

/-- Global self-similar rescaled relative velocity $\omega(y)$ on $[0, \infty)$ associated to the
critical sonic parameter $\bar y_*(\gamma)$ (`\label{E:SOLUTION}`). -/
def yahilOmega (γ y : ℝ) : ℝ :=
  if y < critSonicPoint γ then critLeftOmega γ y else lphRightOmega γ (critSonicPoint γ) y

@[simp, grind =]
theorem yahilRho_zero {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    yahilRho γ 0 = critOriginRho γ := by
  simp [yahilRho, critSonicPoint_pos' hγ1 hγ2]

@[simp, grind =]
theorem yahilOmega_zero {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    yahilOmega γ 0 = (4 - 3 * γ) / 3 := by
  simp [yahilOmega, critSonicPoint_pos' hγ1 hγ2]

@[simp, grind =]
theorem yahilRho_critSonicPoint (γ : ℝ) :
    yahilRho γ (critSonicPoint γ) = sonicRho0 γ (critSonicPoint γ) := by
  simp [yahilRho, lphRightRho_self]

@[simp, grind =]
theorem yahilOmega_critSonicPoint (γ : ℝ) :
    yahilOmega γ (critSonicPoint γ) = sonicOmega0 γ (critSonicPoint γ) := by
  simp [yahilOmega, lphRightOmega_self]

/-- Agreement of `(yahilRho γ, yahilOmega γ)` with `(critLeftRho γ, critLeftOmega γ)` on
$(-\infty, \bar y_*)$. -/
theorem yahil_eq_critLeft_of_lt {γ y : ℝ} (hy : y < critSonicPoint γ) :
    yahilRho γ y = critLeftRho γ y ∧ yahilOmega γ y = critLeftOmega γ y := by
  simp [yahilRho, yahilOmega, hy]

/-- Agreement of `(yahilRho γ, yahilOmega γ)` with
`(lphLeftRho γ \bar y_*, lphLeftOmega γ \bar y_*)` on $(0, \bar y_*)$. -/
theorem yahil_eq_lphLeft_of_mem_Ioo {γ y : ℝ} (hy : y ∈ Set.Ioo 0 (critSonicPoint γ)) :
    yahilRho γ y = lphLeftRho γ (critSonicPoint γ) y ∧
      yahilOmega γ y = lphLeftOmega γ (critSonicPoint γ) y := by
  simp [yahilRho, yahilOmega, hy.2, critLeftRho_of_ne_zero hy.1.ne',
    critLeftOmega_of_ne_zero hy.1.ne']

/-- Overlap agreement: `(yahilRho γ, yahilOmega γ)` agrees identically with the right supersonic
extension `(lphRightRho γ \bar y_*, lphRightOmega γ \bar y_*)` on all of
$(\bar y_* - 2\nu(\gamma), \infty)$, smoothly gluing the subsonic and supersonic branches across
the sonic point $\bar y_*$. -/
theorem yahil_eq_lphRight_of_gt_sub {γ y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : critSonicPoint γ - 2 * lphNu γ < y) :
    yahilRho γ y = lphRightRho γ (critSonicPoint γ) y ∧
      yahilOmega γ y = lphRightOmega γ (critSonicPoint γ) y := by
  by_cases hlt : y < critSonicPoint γ
  · have hy0 : 0 < y := by
      have h2ν := two_mul_lphNu_lt_farFieldSonicPoint hγ1 hγ2
      linarith [(critSonicPoint_mem_Icc' hγ1 hγ2).1]
    have hloc : y ∈ Set.Ioo (critSonicPoint γ - 2 * lphNu γ) (critSonicPoint γ + 2 * lphNu γ) :=
      ⟨hy, hlt.trans (by linarith [lphNu_pos hγ1 hγ2])⟩
    have hL := eqOn_lphLeft_lphLocal γ (critSonicPoint γ)
    have hR := eqOn_lphRight_lphLocal γ (critSonicPoint γ)
    have hleft := yahil_eq_lphLeft_of_mem_Ioo ⟨hy0, hlt⟩
    exact ⟨hleft.1.trans ((hL.1 hloc).trans (hR.1 hloc).symm),
      hleft.2.trans ((hL.2 hloc).trans (hR.2 hloc).symm)⟩
  · simp [yahilRho, yahilOmega, hlt]

end GlobalGluing

/-! ### 2. Global Regularity, Real-Analyticity, and Euler–Poisson Solvability -/

section RegularityAndODE

/-- Global real-analyticity of `yahilRho γ` on $(0, \infty)$, including across the sonic point
$y = \bar y_*$ (`\label{T:MAIN}`). -/
theorem analyticOnNhd_yahilRho {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    AnalyticOnNhd ℝ (yahilRho γ) (Set.Ioi 0) := by
  set y_bar := critSonicPoint γ
  have hy_Icc := critSonicPoint_mem_Icc' hγ1 hγ2
  have hs0 := sonicTime_critSonicPoint hγ1 hγ2
  intro y hy
  by_cases hlt : y < y_bar
  · have hnhds : Set.Ioo 0 y_bar ∈ 𝓝 y := Ioo_mem_nhds hy hlt
    have han_L : AnalyticAt ℝ (lphLeftRho γ y_bar) y :=
      analyticOnNhd_lphLeftRho hγ1 hγ2 hy_Icc y
        ⟨by rw [hs0]; exact hy, hlt.trans (by linarith [lphNu_pos hγ1 hγ2])⟩
    exact han_L.congr
      (Filter.eventuallyEq_of_mem hnhds fun z hz ↦ (yahil_eq_lphLeft_of_mem_Ioo hz).1.symm)
  · have hgt : y_bar - 2 * lphNu γ < y := by
      linarith [not_lt.mp hlt, lphNu_pos hγ1 hγ2]
    have hnhds : Set.Ioi (y_bar - 2 * lphNu γ) ∈ 𝓝 y := Ioi_mem_nhds hgt
    have han_R : AnalyticAt ℝ (lphRightRho γ y_bar) y :=
      analyticOnNhd_lphRightRho hγ1 hγ2 hy_Icc y hgt
    exact han_R.congr
      (Filter.eventuallyEq_of_mem hnhds fun z hz ↦ (yahil_eq_lphRight_of_gt_sub hγ1 hγ2 hz).1.symm)

/-- Global real-analyticity of `yahilOmega γ` on $(0, \infty)$, including across the sonic point
$y = \bar y_*$ (`\label{T:MAIN}`). -/
theorem analyticOnNhd_yahilOmega {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    AnalyticOnNhd ℝ (yahilOmega γ) (Set.Ioi 0) := by
  set y_bar := critSonicPoint γ
  have hy_Icc := critSonicPoint_mem_Icc' hγ1 hγ2
  have hs0 := sonicTime_critSonicPoint hγ1 hγ2
  intro y hy
  by_cases hlt : y < y_bar
  · have hnhds : Set.Ioo 0 y_bar ∈ 𝓝 y := Ioo_mem_nhds hy hlt
    have han_L : AnalyticAt ℝ (lphLeftOmega γ y_bar) y :=
      analyticOnNhd_lphLeftOmega hγ1 hγ2 hy_Icc y
        ⟨by rw [hs0]; exact hy, hlt.trans (by linarith [lphNu_pos hγ1 hγ2])⟩
    exact han_L.congr
      (Filter.eventuallyEq_of_mem hnhds fun z hz ↦ (yahil_eq_lphLeft_of_mem_Ioo hz).2.symm)
  · have hgt : y_bar - 2 * lphNu γ < y := by
      linarith [not_lt.mp hlt, lphNu_pos hγ1 hγ2]
    have hnhds : Set.Ioi (y_bar - 2 * lphNu γ) ∈ 𝓝 y := Ioi_mem_nhds hgt
    have han_R : AnalyticAt ℝ (lphRightOmega γ y_bar) y :=
      analyticOnNhd_lphRightOmega hγ1 hγ2 hy_Icc y hgt
    exact han_R.congr
      (Filter.eventuallyEq_of_mem hnhds
        fun z hz ↦ (yahil_eq_lphRight_of_gt_sub hγ1 hγ2 hz).2.symm)

/-- Even real-analyticity of `(yahilRho γ, yahilOmega γ)` across the scaling origin $y = 0$ on
$(-\bar y_*, \bar y_*)$ (`\label{T:MAIN}`). -/
theorem analyticOnNhd_even_ext_yahil {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    let ρ_ext : ℝ → ℝ := fun y ↦ if y < 0 then yahilRho γ (-y) else yahilRho γ y
    let ω_ext : ℝ → ℝ := fun y ↦ if y < 0 then yahilOmega γ (-y) else yahilOmega γ y
    AnalyticOnNhd ℝ ρ_ext (Set.Ioo (-critSonicPoint γ) (critSonicPoint γ)) ∧
      AnalyticOnNhd ℝ ω_ext (Set.Ioo (-critSonicPoint γ) (critSonicPoint γ)) := by
  dsimp only
  set y_bar := critSonicPoint γ
  have han := analyticOnNhd_even_ext_critLeft hγ1 hγ2
  have heq_ρ : Set.EqOn
      (fun y ↦ if y < 0 then yahilRho γ (-y) else yahilRho γ y)
      (fun y ↦ if y < 0 then critLeftRho γ (-y) else critLeftRho γ y)
      (Set.Ioo (-y_bar) y_bar) := fun y hy ↦ by
    dsimp only; split_ifs with hneg
    · exact (yahil_eq_critLeft_of_lt (by linarith [hy.1])).1
    · exact (yahil_eq_critLeft_of_lt hy.2).1
  have heq_ω : Set.EqOn
      (fun y ↦ if y < 0 then yahilOmega γ (-y) else yahilOmega γ y)
      (fun y ↦ if y < 0 then critLeftOmega γ (-y) else critLeftOmega γ y)
      (Set.Ioo (-y_bar) y_bar) := fun y hy ↦ by
    dsimp only; split_ifs with hneg
    · exact (yahil_eq_critLeft_of_lt (by linarith [hy.1])).2
    · exact (yahil_eq_critLeft_of_lt hy.2).2
  exact ⟨fun y hy ↦ (han.1 y hy).congr
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦ (heq_ρ hz).symm),
    fun y hy ↦ (han.2.1 y hy).congr
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦ (heq_ω hz).symm)⟩

/-- Global smoothness (`ContDiffOn ℝ ⊤`) of `yahilRho γ` on $[0, \infty)$. -/
theorem contDiffOn_yahilRho {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContDiffOn ℝ ⊤ (yahilRho γ) (Set.Ici 0) := by
  set y_bar := critSonicPoint γ
  intro y hy
  by_cases hlt : y < y_bar
  · have hmem : Set.Ico 0 y_bar ∈ 𝓝[Set.Ici 0] y :=
      Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
        fun _ hz ↦ ⟨hz.1, hz.2⟩
    exact ((contDiffOn_critLeftRho hγ1 hγ2 y ⟨hy, hlt⟩).congr
      (fun z hz ↦ (yahil_eq_critLeft_of_lt hz.2).1)
      (yahil_eq_critLeft_of_lt hlt).1).mono_of_mem_nhdsWithin hmem
  · exact ((analyticOnNhd_yahilRho hγ1 hγ2 y
      (lt_of_lt_of_le (critSonicPoint_pos' hγ1 hγ2) (not_lt.mp hlt))).contDiffAt).contDiffWithinAt

/-- Global smoothness (`ContDiffOn ℝ ⊤`) of `yahilOmega γ` on $[0, \infty)$. -/
theorem contDiffOn_yahilOmega {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContDiffOn ℝ ⊤ (yahilOmega γ) (Set.Ici 0) := by
  set y_bar := critSonicPoint γ
  intro y hy
  by_cases hlt : y < y_bar
  · have hmem : Set.Ico 0 y_bar ∈ 𝓝[Set.Ici 0] y :=
      Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
        fun _ hz ↦ ⟨hz.1, hz.2⟩
    exact ((contDiffOn_critLeftOmega hγ1 hγ2 y ⟨hy, hlt⟩).congr
      (fun z hz ↦ (yahil_eq_critLeft_of_lt hz.2).2)
      (yahil_eq_critLeft_of_lt hlt).2).mono_of_mem_nhdsWithin hmem
  · exact ((analyticOnNhd_yahilOmega hγ1 hγ2 y
      (lt_of_lt_of_le (critSonicPoint_pos' hγ1 hγ2) (not_lt.mp hlt))).contDiffAt).contDiffWithinAt

/-- Global cleared-denominator self-similar Euler–Poisson solvability on $[0, \infty)$
(`\label{eq:EPSS}`, `\label{T:MAIN}`). -/
theorem isClearedEulerPoissonSolOn_yahil {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    IsClearedEulerPoissonSolOn γ (Set.Ici 0) (yahilRho γ) (yahilOmega γ) := by
  set y_bar := critSonicPoint γ
  have hy_Icc := critSonicPoint_mem_Icc' hγ1 hγ2
  have hcl_L := isClearedEulerPoissonSolOn_critLeft hγ1 hγ2
  have hcl_R := isClearedEulerPoissonSolOn_lphRight_Ioi hγ1 hγ2 hy_Icc
  refine ⟨(contDiffOn_yahilRho hγ1 hγ2).of_le le_top,
    (contDiffOn_yahilOmega hγ1 hγ2).of_le le_top, fun y hy ↦ ?_⟩
  by_cases hlt : y < y_bar
  · have hmem : Set.Ico 0 y_bar ∈ 𝓝[Set.Ici 0] y :=
      Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
        fun _ hz ↦ ⟨hz.1, hz.2⟩
    rcases hcl_L.2.2 y ⟨hy, hlt⟩ with ⟨hρ_pos, dρ, dω, hdρ, hdω, h1, h2⟩
    have heq_y := yahil_eq_critLeft_of_lt hlt
    rw [← heq_y.1] at hρ_pos h1 h2; rw [← heq_y.2] at h1 h2
    exact ⟨hρ_pos, dρ, dω,
      (hdρ.congr_of_eventuallyEq
        (Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
          fun z hz ↦ (yahil_eq_critLeft_of_lt hz.2).1) heq_y.1).mono_of_mem_nhdsWithin hmem,
      (hdω.congr_of_eventuallyEq
        (Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt))
          fun z hz ↦ (yahil_eq_critLeft_of_lt hz.2).2) heq_y.2).mono_of_mem_nhdsWithin hmem,
      h1, h2⟩
  · have hgt : y_bar - 2 * lphNu γ < y := by
      linarith [not_lt.mp hlt, lphNu_pos hγ1 hγ2]
    have hnhds : Set.Ioi (y_bar - 2 * lphNu γ) ∈ 𝓝 y := Ioi_mem_nhds hgt
    rcases hcl_R.2.2 y hgt with ⟨hρ_pos, dρ, dω, hdρ, hdω, h1, h2⟩
    have heq_y := yahil_eq_lphRight_of_gt_sub hγ1 hγ2 hgt
    rw [← heq_y.1] at hρ_pos h1 h2; rw [← heq_y.2] at h1 h2
    exact ⟨hρ_pos, dρ, dω,
      ((hdρ.hasDerivAt hnhds).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds
          fun z hz ↦ (yahil_eq_lphRight_of_gt_sub hγ1 hγ2 hz).1)).hasDerivWithinAt,
      ((hdω.hasDerivAt hnhds).congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds
          fun z hz ↦ (yahil_eq_lphRight_of_gt_sub hγ1 hγ2 hz).2)).hasDerivWithinAt,
      h1, h2⟩

/-- Global non-sonic Euler–Poisson ODE solvability on $(0, \infty) \setminus \{\bar y_*\}$
(`\label{eq:EPSS}`). -/
theorem isEulerPoissonSolOn_yahil {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    IsEulerPoissonSolOn γ (Set.Ioi 0 \ {critSonicPoint γ}) (yahilRho γ) (yahilOmega γ) := by
  set y_bar := critSonicPoint γ
  have hy_Icc := critSonicPoint_mem_Icc' hγ1 hγ2
  have hsub_Ici : (Set.Ioi (0 : ℝ) \ {y_bar}) ⊆ Set.Ici (0 : ℝ) :=
    fun _ hy ↦ hy.1.le
  refine ((isClearedEulerPoissonSolOn_yahil hγ1 hγ2).mono hsub_Ici).to_nonSonic
    (fun _ hy ↦ hy.1.ne') fun y hy ↦ ?_
  rcases lt_trichotomy y y_bar with hlt | rfl | hgt
  · have heq := yahil_eq_lphLeft_of_mem_Ioo ⟨hy.1, hlt⟩
    rw [heq.1, heq.2]
    exact ((isEulerPoissonSolOn_lphLeft_critSonicPoint hγ1 hγ2).2 y ⟨hy.1, hlt⟩).ne'
  · exact absurd rfl hy.2
  · have heq := yahil_eq_lphRight_of_gt_sub hγ1 hγ2
      (by linarith [lphNu_pos hγ1 hγ2])
    rw [heq.1, heq.2]
    exact (isSupersonicOn_lphRight hγ1 hγ2 hy_Icc y hgt).ne

end RegularityAndODE

/-! ### 3. Main Theorem (`\label{T:MAIN}`) and Concrete Non-Vacuity Witness -/

section MainTheorem

/-- Verification that `(yahilRho γ, yahilOmega γ)` is a global Yahil-type solution on $[0, \infty)$
with unique sonic point $y_* = \bar y_*(\gamma)$ (`\label{D:YAHIL}`, `\label{T:MAIN}`). -/
theorem isYahilSol_yahil {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    IsYahilSol γ (Set.Ici 0) (yahilRho γ) (yahilOmega γ) := by
  set y_bar := critSonicPoint γ
  have hy_bar_pos := critSonicPoint_pos' hγ1 hγ2
  have hy_Icc := critSonicPoint_mem_Icc' hγ1 hγ2
  have hy_Ioc : y_bar ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨farFieldSonicPoint_lt_critSonicPoint hγ1 hγ2, hy_Icc.2⟩
  have hyahil_R := (lphRight_yahil_and_asymptotics hγ1 hγ2 hy_Ioc).1
  rw [isYahilSol_def]
  refine ⟨isClearedEulerPoissonSolOn_yahil hγ1 hγ2,
    ⟨y_bar, ⟨hy_bar_pos.le, hy_bar_pos, ?_⟩, fun z hz ↦ ?_⟩,
    fun y hy ↦ (isClearedEulerPoissonSolOn_yahil hγ1 hγ2).2.2 y hy |>.1,
    fun y hy hy0 ↦ ?_⟩
  · have heq := yahil_eq_lphRight_of_gt_sub hγ1 hγ2 (by linarith [lphNu_pos hγ1 hγ2])
    rw [isSonicPoint_iff, heq.1, heq.2]
    exact (isSonicPoint_lphRight_iff hγ1 hγ2 hy_Icc
      (show y_bar - 2 * lphNu γ < y_bar by linarith [lphNu_pos hγ1 hγ2])).mpr rfl
  · rcases lt_trichotomy z y_bar with hlt | rfl | hgt
    · rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
      · exact absurd rfl hz.2.1.ne'
      · have heq := yahil_eq_lphLeft_of_mem_Ioo ⟨hz_pos, hlt⟩
        have hG_pos := (isEulerPoissonSolOn_lphLeft_critSonicPoint hγ1 hγ2).2 z ⟨hz_pos, hlt⟩
        have hG0 := hz.2.2; rw [isSonicPoint_iff, heq.1, heq.2] at hG0
        linarith
    · rfl
    · have heq := yahil_eq_lphRight_of_gt_sub hγ1 hγ2 (by linarith [lphNu_pos hγ1 hγ2])
      have hG_neg := isSupersonicOn_lphRight hγ1 hγ2 hy_Icc z hgt
      have hG0 := hz.2.2; rw [isSonicPoint_iff, heq.1, heq.2] at hG0
      linarith
  · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    by_cases hlt : y < y_bar
    · rw [selfSimilarVelocity_def, (yahil_eq_lphLeft_of_mem_Ioo ⟨hy_pos, hlt⟩).2]
      exact mul_neg_of_pos_of_neg hy_pos
        (sub_neg.mpr (lphLeftOmega_critSonicPoint_lt_two_sub_gamma hγ1 hγ2 ⟨hy_pos, hlt.le⟩))
    · have heq := yahil_eq_lphRight_of_gt_sub hγ1 hγ2
        (by linarith [not_lt.mp hlt, lphNu_pos hγ1 hγ2])
      rw [heq.2]
      exact hyahil_R.2.2.2 y (not_lt.mp hlt) hy0

/-- Initial and asymptotic boundary conditions (`\label{eq:IC}`–`\label{eq:BC}`) for the global
Yahil solution `(yahilRho γ, yahilOmega γ)`. -/
theorem yahil_initial_and_boundary_conditions {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    friedmanRho < yahilRho γ 0 ∧
      0 < yahilRho γ 0 ∧
      yahilOmega γ 0 = (4 - 3 * γ) / 3 ∧
      ∃ k₁ > 0, ∃ k₂ > 0,
        Tendsto (fun y ↦ y ^ (1 / (2 - γ)) * (2 - γ - yahilOmega γ y)) atTop (𝓝 k₁) ∧
        Tendsto (fun y ↦ y ^ (2 / (2 - γ)) * yahilRho γ y) atTop (𝓝 k₂) := by
  set y_bar := critSonicPoint γ
  have hy_Ioc : y_bar ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨farFieldSonicPoint_lt_critSonicPoint hγ1 hγ2, (critSonicPoint_mem_Icc' hγ1 hγ2).2⟩
  obtain ⟨_, k₁, hk₁, k₂, hk₂, hω_lim, hρ_lim⟩ :=
    lphRight_yahil_and_asymptotics hγ1 hγ2 hy_Ioc
  have hρ0 : friedmanRho < yahilRho γ 0 := by
    rw [yahilRho_zero hγ1 hγ2]; exact friedmanRho_lt_critOriginRho hγ1 hγ2
  refine ⟨hρ0, friedmanRho_pos.trans hρ0, yahilOmega_zero hγ1 hγ2, k₁, hk₁, k₂, hk₂, ?_, ?_⟩
  · refine hω_lim.congr' (Filter.eventually_of_mem (Ioi_mem_atTop y_bar) fun y hy ↦ ?_)
    dsimp only
    rw [(yahil_eq_lphRight_of_gt_sub hγ1 hγ2
      (by linarith [show y_bar < y from hy, lphNu_pos hγ1 hγ2])).2]
  · refine hρ_lim.congr' (Filter.eventually_of_mem (Ioi_mem_atTop y_bar) fun y hy ↦ ?_)
    dsimp only
    rw [(yahil_eq_lphRight_of_gt_sub hγ1 hγ2
      (by linarith [show y_bar < y from hy, lphNu_pos hγ1 hγ2])).1]

/-- Natural physical density positivity and infall velocity bounds (`\label{E:RHOOMBOUNDS}`):
$\rho(y) > 0$ on $[0, \infty)$ and $-\frac{2}{3} y < u(y) < 0$ on $(0, \infty)$. -/
theorem yahil_physical_bounds {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    (∀ y ∈ Set.Ici 0, 0 < yahilRho γ y) ∧
      (∀ y ∈ Set.Ioi 0,
        -(2 / 3 : ℝ) * y < selfSimilarVelocity γ y (yahilOmega γ y) ∧
          selfSimilarVelocity γ y (yahilOmega γ y) < 0) := by
  set y_bar := critSonicPoint γ
  have hy_Ioc : y_bar ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨farFieldSonicPoint_lt_critSonicPoint hγ1 hγ2, (critSonicPoint_mem_Icc' hγ1 hγ2).2⟩
  refine ⟨fun y hy ↦ (isYahilSol_yahil hγ1 hγ2).2.2.1 y hy, fun y hy ↦ ?_⟩
  have hω_bounds : (4 - 3 * γ) / 3 < yahilOmega γ y ∧ yahilOmega γ y < 2 - γ := by
    by_cases hlt : y < y_bar
    · rw [(yahil_eq_lphLeft_of_mem_Ioo ⟨hy, hlt⟩).2]
      exact ⟨lphLeftOmega_critSonicPoint_gt_friedman hγ1 hγ2 ⟨hy, hlt⟩,
        lphLeftOmega_critSonicPoint_lt_two_sub_gamma hγ1 hγ2 ⟨hy, hlt.le⟩⟩
    · rw [(yahil_eq_lphRight_of_gt_sub hγ1 hγ2 (by linarith [not_lt.mp hlt, lphNu_pos hγ1 hγ2])).2]
      rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
      · rw [lphRightOmega_self]; exact sonicOmega0_critSonicPoint_lt_two_sub_gamma hγ1 hγ2
      · exact (lphRight_continuation_bounds hγ1 hγ2 hy_Ioc y hgt).1.1
  rw [selfSimilarVelocity_def]
  refine ⟨?_, mul_neg_of_pos_of_neg hy (sub_neg.mpr hω_bounds.2)⟩
  have hlin : -(2 / 3 : ℝ) < yahilOmega γ y - (2 - γ) := by linarith [hω_bounds.1]
  nlinarith [show (0 : ℝ) < y from hy]

/-- Global strict monotonicity (`\label{E:MONOTONICITY}`): $\rho$ is strictly decreasing and
$\omega$ is strictly increasing on $[0, \infty)$, with $\rho'(y) < 0$ and $\omega'(y) > 0$ for all
$y \in (0, \infty)$. -/
theorem yahil_strict_monotonicity {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    StrictAntiOn (yahilRho γ) (Set.Ici 0) ∧
      StrictMonoOn (yahilOmega γ) (Set.Ici 0) ∧
      ∀ y ∈ Set.Ioi 0, deriv (yahilRho γ) y < 0 ∧ 0 < deriv (yahilOmega γ) y := by
  set y_bar := critSonicPoint γ
  have hy_bar_pos := critSonicPoint_pos' hγ1 hγ2
  have hy_Icc := critSonicPoint_mem_Icc' hγ1 hγ2
  have hy_Ioc : y_bar ∈ Set.Ioc (farFieldSonicPoint γ) (friedmanSonicPoint γ) :=
    ⟨farFieldSonicPoint_lt_critSonicPoint hγ1 hγ2, hy_Icc.2⟩
  obtain ⟨_, _, hR_mono⟩ := lphRight_monotonicity hγ1 hγ2 hy_Icc
  obtain ⟨hR_derivs, _, _⟩ := hR_mono (farFieldSonicPoint_lt_critSonicPoint hγ1 hγ2)
  have hderivs : ∀ y ∈ Set.Ioi 0, deriv (yahilRho γ) y < 0 ∧ 0 < deriv (yahilOmega γ) y := by
    intro y hy
    by_cases hlt : y < y_bar
    · have hnhds : Set.Ioo 0 y_bar ∈ 𝓝 y := Ioo_mem_nhds hy hlt
      have hdρ : deriv (yahilRho γ) y = deriv (lphLeftRho γ y_bar) y :=
        Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem hnhds fun z hz ↦ (yahil_eq_lphLeft_of_mem_Ioo hz).1)
      have hdω : deriv (yahilOmega γ) y = deriv (lphLeftOmega γ y_bar) y :=
        Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem hnhds fun z hz ↦ (yahil_eq_lphLeft_of_mem_Ioo hz).2)
      rw [hdρ, hdω]
      exact ⟨deriv_lphLeftRho_critSonicPoint_neg hγ1 hγ2 ⟨hy, hlt.le⟩,
        deriv_lphLeftOmega_critSonicPoint_pos hγ1 hγ2 ⟨hy, hlt⟩⟩
    · have hgt : y_bar - 2 * lphNu γ < y := by linarith [not_lt.mp hlt, lphNu_pos hγ1 hγ2]
      have hnhds : Set.Ioi (y_bar - 2 * lphNu γ) ∈ 𝓝 y := Ioi_mem_nhds hgt
      have hdρ : deriv (yahilRho γ) y = deriv (lphRightRho γ y_bar) y :=
        Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem hnhds fun z hz ↦ (yahil_eq_lphRight_of_gt_sub hγ1 hγ2 hz).1)
      have hdω : deriv (yahilOmega γ) y = deriv (lphRightOmega γ y_bar) y :=
        Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem hnhds fun z hz ↦ (yahil_eq_lphRight_of_gt_sub hγ1 hγ2 hz).2)
      rw [hdρ, hdω]
      rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt_bar
      · rw [deriv_lphRightRho_self hγ1 hγ2 hy_Icc, deriv_lphRightOmega_self hγ1 hγ2 hy_Icc,
          lphOmega1_def]
        exact ⟨lphRho1_neg hγ1 hγ2 hy_Icc,
          div_pos ((prop_lph_farField_and_friedman hγ1 hγ2).1.2 y_bar hy_Ioc) hy_bar_pos⟩
      · exact hR_derivs y hgt_bar
  refine ⟨strictAntiOn_of_deriv_neg (convex_Ici 0) (contDiffOn_yahilRho hγ1 hγ2).continuousOn
      (by rw [interior_Ici]; exact fun y hy ↦ (hderivs y hy).1),
    strictMonoOn_of_deriv_pos (convex_Ici 0) (contDiffOn_yahilOmega hγ1 hγ2).continuousOn
      (by rw [interior_Ici]; exact fun y hy ↦ (hderivs y hy).2),
    hderivs⟩

/-- **Main Theorem (Theorem 1.3, `\label{T:MAIN}`, `arXiv:2107.12056v1`)**:
For each adiabatic index $\gamma \in (1, \frac{4}{3})$, there exists a global, real-analytic,
Yahil-type solution $(\rho, \omega)$ on $[0, \infty)$ to the self-similar Euler–Poisson system
(`\label{eq:EPSS}`) satisfying the initial and far-field boundary conditions
(`\label{eq:IC}`–`\label{eq:BC}`), with a unique sonic point $y_* \in (0, \infty)$, physical
positivity and infall velocity bounds $\rho(y) > 0$ on $[0, \infty)$ and
$-\frac{2}{3} y < u(y) < 0$ on $(0, \infty)$ (`\label{E:RHOOMBOUNDS}`), and strict global
monotonicity $\rho'(y) < 0$ and $\omega'(y) > 0$ on $(0, \infty)$ (`\label{E:MONOTONICITY}`). -/
theorem main_theorem_yahil_existence {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ∃ ρ ω : ℝ → ℝ,
      AnalyticOnNhd ℝ ρ (Set.Ioi 0) ∧
      AnalyticOnNhd ℝ ω (Set.Ioi 0) ∧
      ContDiffOn ℝ ⊤ ρ (Set.Ici 0) ∧
      ContDiffOn ℝ ⊤ ω (Set.Ici 0) ∧
      IsYahilSol γ (Set.Ici 0) ρ ω ∧
      0 < ρ 0 ∧
      ω 0 = (4 - 3 * γ) / 3 ∧
      (∃ k₁ > 0, ∃ k₂ > 0,
        Tendsto (fun y ↦ y ^ (1 / (2 - γ)) * (2 - γ - ω y)) atTop (𝓝 k₁) ∧
        Tendsto (fun y ↦ y ^ (2 / (2 - γ)) * ρ y) atTop (𝓝 k₂)) ∧
      (∀ y ∈ Set.Ici 0, 0 < ρ y) ∧
      (∀ y ∈ Set.Ioi 0,
        -(2 / 3 : ℝ) * y < selfSimilarVelocity γ y (ω y) ∧
          selfSimilarVelocity γ y (ω y) < 0) ∧
      StrictAntiOn ρ (Set.Ici 0) ∧
      StrictMonoOn ω (Set.Ici 0) ∧
      (∀ y ∈ Set.Ioi 0, deriv ρ y < 0 ∧ 0 < deriv ω y) := by
  obtain ⟨_, hρ0, hω0, hasymp⟩ := yahil_initial_and_boundary_conditions hγ1 hγ2
  obtain ⟨hρ_pos, hu_bds⟩ := yahil_physical_bounds hγ1 hγ2
  obtain ⟨hρ_anti, hω_mono, hderivs⟩ := yahil_strict_monotonicity hγ1 hγ2
  exact ⟨yahilRho γ, yahilOmega γ,
    analyticOnNhd_yahilRho hγ1 hγ2, analyticOnNhd_yahilOmega hγ1 hγ2,
    contDiffOn_yahilRho hγ1 hγ2, contDiffOn_yahilOmega hγ1 hγ2,
    isYahilSol_yahil hγ1 hγ2, hρ0, hω0, hasymp, hρ_pos, hu_bds, hρ_anti, hω_mono, hderivs⟩

end MainTheorem

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete non-vacuity witness at $\gamma = \frac{7}{6}$ (in the finite-energy regime
$\gamma \in (\frac{6}{5}, \frac{4}{3})$ is adjacent; $\gamma = \frac{7}{6} \in (1, \frac{4}{3})$):
verifies all conclusions of `main_theorem_yahil_existence` and `friedmanRho < yahilRho (7/6) 0`. -/
theorem witness_mainTheorem :
    let γ : ℝ := 7 / 6
    AnalyticOnNhd ℝ (yahilRho γ) (Set.Ioi 0) ∧
      AnalyticOnNhd ℝ (yahilOmega γ) (Set.Ioi 0) ∧
      IsYahilSol γ (Set.Ici 0) (yahilRho γ) (yahilOmega γ) ∧
      friedmanRho < yahilRho γ 0 ∧
      yahilOmega γ 0 = (4 - 3 * γ) / 3 ∧
      StrictAntiOn (yahilRho γ) (Set.Ici 0) ∧
      StrictMonoOn (yahilOmega γ) (Set.Ici 0) := by
  dsimp only
  have hγ1 : (1 : ℝ) < 7 / 6 := by norm_num
  have hγ2 : (7 / 6 : ℝ) < 4 / 3 := by norm_num
  obtain ⟨hρ0_gt, _, hω0, _⟩ := yahil_initial_and_boundary_conditions hγ1 hγ2
  obtain ⟨hρ_anti, hω_mono, _⟩ := yahil_strict_monotonicity hγ1 hγ2
  exact ⟨analyticOnNhd_yahilRho hγ1 hγ2, analyticOnNhd_yahilOmega hγ1 hγ2,
    isYahilSol_yahil hγ1 hγ2, hρ0_gt, hω0, hρ_anti, hω_mono⟩

end Witness

end Papers.arxiv_2107_12056

end

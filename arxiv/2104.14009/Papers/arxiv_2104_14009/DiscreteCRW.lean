module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akiko Fukuda, Etsuo Segawa, Sennosuke
   Watanabe, "A variant of the discrete Burgers equation derived from the correlated random walk
   and its ultradiscretization", arXiv:2104.14009 (v2), https://arxiv.org/abs/2104.14009.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Diffusion, Correlated Random Walks, and Discrete Burgers Equations

This module formalizes Sections 1 and 2 of Akiko Fukuda, Etsuo Segawa, and Sennosuke Watanabe,
*A variant of the discrete Burgers equation derived from the correlated random walk and its
ultradiscretization* (`arXiv:2104.14009v2`), working over `ℤ → ℤ → ℝ` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_14009.IsDiscreteDiffusion`,
  `Papers.arxiv_2104_14009.discreteColeHopf`,
  `Papers.arxiv_2104_14009.IsDiscreteBurgers`,
  `Papers.arxiv_2104_14009.isDiscreteBurgers_discreteColeHopf`: standard discrete diffusion
  equation, discrete Cole--Hopf transform, and discrete Burgers equation.
* `Papers.arxiv_2104_14009.IsCorrelatedRandomWalk`,
  `Papers.arxiv_2104_14009.crw_left_eq_of_eq`,
  `Papers.arxiv_2104_14009.crw_right_elimination_eq`,
  `Papers.arxiv_2104_14009.IsCRWDiscreteDiffusion`,
  `Papers.arxiv_2104_14009.isCRWDiscreteDiffusion_of_crw`,
  `Papers.arxiv_2104_14009.isCRWDiscreteDiffusion_half_iff`: one-dimensional correlated random
  walk and its reduction for `p = q` to the dc-diffusion equation.
* `Papers.arxiv_2104_14009.crwColeHopfU`, `Papers.arxiv_2104_14009.crwColeHopfV`,
  `Papers.arxiv_2104_14009.IsCRWDiscreteBurgers`,
  `Papers.arxiv_2104_14009.isCRWDiscreteBurgers_of_crwDiscreteDiffusion`,
  `Papers.arxiv_2104_14009.isCRWDiscreteBurgers_half_fst_iff`: spatial and temporal discrete
  Cole--Hopf ratios and derivation of the dc-Burgers equation.
* `Papers.arxiv_2104_14009.crw_intermediate_coeff_erratum`,
  `Papers.arxiv_2104_14009.crw_correct_coeff`: counterexample and correction for the
  intermediate unnumbered display coefficient typo in Section 2.
* `Papers.arxiv_2104_14009.exists_nonconstant_pos_crw`: non-vacuity witness showing a strictly
  positive space-time varying solution of the correlated random walk and dc-Burgers equation at
  `p = 1 / 3`.

## Source correspondence

* `main.tex`, Section 1 (lines 90--102): `\eqref{d_heat}`,
  `\eqref{d_ch}`, `\eqref{d_burgers}`.
* `main.tex`, Section 2 (lines 159--210): `\eqref{crw0}`,
  `\eqref{eq:mu_R}`, `\eqref{crw3}`, `\eqref{d_gch}`, `\eqref{d_gburgers}`.

## Formalization notes

* `main.tex:184` (unnumbered display in Section 2) writes `{p(1-p)^2 - p^2}` instead of
  `(1 - p)^2 - p^2 = -(2p - 1)` when clearing denominators from `\eqref{eq:mu_R}`. The numbered
  recurrence `\eqref{crw3}` on line 188 has the exact coefficient `-(2p - 1)`.
-/

public section

namespace Papers.arxiv_2104_14009

/-! ### Standard discrete diffusion, Cole--Hopf transform, and discrete Burgers equation -/

/-- A space-time function `f : ℤ → ℤ → ℝ` satisfies the standard one-dimensional discrete
diffusion equation if `f (n + 1) j = (1 / 2) * (f n (j + 1) + f n (j - 1))` for all `n, j : ℤ`.
-/
def IsDiscreteDiffusion (f : ℤ → ℤ → ℝ) : Prop :=
  ∀ n j : ℤ, f (n + 1) j = (1 / 2 : ℝ) * (f n (j + 1) + f n (j - 1))

/-- Definitional expansion of `IsDiscreteDiffusion`. -/
theorem isDiscreteDiffusion_def (f : ℤ → ℤ → ℝ) :
    IsDiscreteDiffusion f =
      (∀ n j : ℤ, f (n + 1) j = (1 / 2 : ℝ) * (f n (j + 1) + f n (j - 1))) := by
  unfold IsDiscreteDiffusion; rfl

/-- Characterization of `IsDiscreteDiffusion`. -/
@[simp, grind =]
theorem isDiscreteDiffusion_iff {f : ℤ → ℤ → ℝ} :
    IsDiscreteDiffusion f ↔
      ∀ n j : ℤ, f (n + 1) j = (1 / 2 : ℝ) * (f n (j + 1) + f n (j - 1)) := by
  rw [isDiscreteDiffusion_def]

/-- Discrete Cole--Hopf spatial ratio `u n j = f n (j + 1) / f n j`. -/
noncomputable def discreteColeHopf (f : ℤ → ℤ → ℝ) (n j : ℤ) : ℝ :=
  f n (j + 1) / f n j

/-- Function-level expansion of `discreteColeHopf`. -/
theorem discreteColeHopf_def (f : ℤ → ℤ → ℝ) :
    discreteColeHopf f = fun n j ↦ f n (j + 1) / f n j := by
  unfold discreteColeHopf; rfl

/-- Pointwise evaluation of `discreteColeHopf`. -/
@[simp, grind =]
theorem discreteColeHopf_apply (f : ℤ → ℤ → ℝ) (n j : ℤ) :
    discreteColeHopf f n j = f n (j + 1) / f n j := by
  rw [discreteColeHopf_def]

/-- A space-time function `u : ℤ → ℤ → ℝ` satisfies the discrete Burgers equation if
`u (n + 1) j = u n j * ((u n (j + 1) + 1 / u n j) / (u n j + 1 / u n (j - 1)))` for all
`n, j : ℤ`. -/
def IsDiscreteBurgers (u : ℤ → ℤ → ℝ) : Prop :=
  ∀ n j : ℤ,
    u (n + 1) j = u n j * ((u n (j + 1) + 1 / u n j) / (u n j + 1 / u n (j - 1)))

/-- Definitional expansion of `IsDiscreteBurgers`. -/
theorem isDiscreteBurgers_def (u : ℤ → ℤ → ℝ) :
    IsDiscreteBurgers u =
      (∀ n j : ℤ,
        u (n + 1) j = u n j * ((u n (j + 1) + 1 / u n j) / (u n j + 1 / u n (j - 1)))) := by
  unfold IsDiscreteBurgers; rfl

/-- Characterization of `IsDiscreteBurgers`. -/
@[simp, grind =]
theorem isDiscreteBurgers_iff {u : ℤ → ℤ → ℝ} :
    IsDiscreteBurgers u ↔
      ∀ n j : ℤ,
        u (n + 1) j = u n j * ((u n (j + 1) + 1 / u n j) / (u n j + 1 / u n (j - 1))) := by
  rw [isDiscreteBurgers_def]

/-- Any nowhere-vanishing solution of the discrete diffusion equation transforms under the
discrete Cole--Hopf map into a solution of the discrete Burgers equation. -/
theorem isDiscreteBurgers_discreteColeHopf {f : ℤ → ℤ → ℝ}
    (hf : IsDiscreteDiffusion f) (hne : ∀ n j : ℤ, f n j ≠ 0) :
    IsDiscreteBurgers (discreteColeHopf f) := by
  intro n j
  have h1 := hf n j
  have h2 := hf n (j + 1)
  have hj1 : j + 1 - 1 = j := by omega
  have hj2 : j + 1 + 1 = j + 2 := by omega
  have hjm1 : j - 1 + 1 = j := by omega
  rw [hj1, hj2] at h2
  have hden : f n (j + 1) + f n (j - 1) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h1
    exact hne (n + 1) j h1
  have hfj : f n j ≠ 0 := hne n j
  have hfj1 : f n (j + 1) ≠ 0 := hne n (j + 1)
  have hfj_m1 : f n (j - 1) ≠ 0 := hne n (j - 1)
  simp only [discreteColeHopf_apply]
  rw [hj2, hjm1, h2, h1]
  field_simp

/-! ### Correlated random walk and CRW-type discrete diffusion equation -/

/-- The one-dimensional correlated random walk evolution with parameters `p, q : ℝ`, where
`μL n j` and `μR n j` represent left- and right-incoming weights at time `n` and site `j`. -/
def IsCorrelatedRandomWalk (p q : ℝ) (μL μR : ℤ → ℤ → ℝ) : Prop :=
  ∀ n j : ℤ,
    μL (n + 1) j = p * μL n (j + 1) + (1 - q) * μR n (j + 1) ∧
    μR (n + 1) j = (1 - p) * μL n (j - 1) + q * μR n (j - 1)

/-- Definitional expansion of `IsCorrelatedRandomWalk`. -/
theorem isCorrelatedRandomWalk_def (p q : ℝ) (μL μR : ℤ → ℤ → ℝ) :
    IsCorrelatedRandomWalk p q μL μR =
      (∀ n j : ℤ,
        μL (n + 1) j = p * μL n (j + 1) + (1 - q) * μR n (j + 1) ∧
        μR (n + 1) j = (1 - p) * μL n (j - 1) + q * μR n (j - 1)) := by
  unfold IsCorrelatedRandomWalk; rfl

/-- Characterization of `IsCorrelatedRandomWalk`. -/
@[simp, grind =]
theorem isCorrelatedRandomWalk_iff {p q : ℝ} {μL μR : ℤ → ℤ → ℝ} :
    IsCorrelatedRandomWalk p q μL μR ↔
      ∀ n j : ℤ,
        μL (n + 1) j = p * μL n (j + 1) + (1 - q) * μR n (j + 1) ∧
        μR (n + 1) j = (1 - p) * μL n (j - 1) + q * μR n (j - 1) := by
  rw [isCorrelatedRandomWalk_def]

/-- Elimination of `μL` in terms of `μR` when `p = q` and `p ≠ 1`. -/
theorem crw_left_eq_of_eq {p : ℝ} (hp : p ≠ 1) {μL μR : ℤ → ℤ → ℝ}
    (h : IsCorrelatedRandomWalk p p μL μR) (n j : ℤ) :
    μL n (j - 1) = (μR (n + 1) j - p * μR n (j - 1)) / (1 - p) := by
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
  have hR := (h n j).2
  field_simp
  linarith

/-- Eliminating `μL` from both equations of the symmetric correlated random walk (`p = q`,
`p ≠ 1`) produces a closed linear recurrence for `μR`. -/
theorem crw_right_elimination_eq {p : ℝ} (hp : p ≠ 1) {μL μR : ℤ → ℤ → ℝ}
    (h : IsCorrelatedRandomWalk p p μL μR) (n j : ℤ) :
    (μR (n + 2) (j + 1) - p * μR (n + 1) j) / (1 - p) =
      p * (μR (n + 1) (j + 2) - p * μR n (j + 1)) / (1 - p) + (1 - p) * μR n (j + 1) := by
  have h1 : μL (n + 1) j = (μR (n + 2) (j + 1) - p * μR (n + 1) j) / (1 - p) := by
    have htmp := crw_left_eq_of_eq hp h (n + 1) (j + 1)
    have hn : n + 1 + 1 = n + 2 := by omega
    have hj : j + 1 - 1 = j := by omega
    rwa [hn, hj] at htmp
  have h2 : μL n (j + 1) = (μR (n + 1) (j + 2) - p * μR n (j + 1)) / (1 - p) := by
    have htmp := crw_left_eq_of_eq hp h n (j + 2)
    have hj : j + 2 - 1 = j + 1 := by omega
    rwa [hj] at htmp
  have hL := (h n j).1
  rw [← h1, hL, h2]
  ring

/-- The CRW-type discrete diffusion equation with parameter `p : ℝ`:
`f (n + 1) j = p * (f n (j - 1) + f n (j + 1)) - (2 * p - 1) * f (n - 1) j`. -/
def IsCRWDiscreteDiffusion (p : ℝ) (f : ℤ → ℤ → ℝ) : Prop :=
  ∀ n j : ℤ, f (n + 1) j = p * (f n (j - 1) + f n (j + 1)) - (2 * p - 1) * f (n - 1) j

/-- Definitional expansion of `IsCRWDiscreteDiffusion`. -/
theorem isCRWDiscreteDiffusion_def (p : ℝ) (f : ℤ → ℤ → ℝ) :
    IsCRWDiscreteDiffusion p f =
      (∀ n j : ℤ,
        f (n + 1) j = p * (f n (j - 1) + f n (j + 1)) - (2 * p - 1) * f (n - 1) j) := by
  unfold IsCRWDiscreteDiffusion; rfl

/-- Characterization of `IsCRWDiscreteDiffusion`. -/
@[simp, grind =]
theorem isCRWDiscreteDiffusion_iff {p : ℝ} {f : ℤ → ℤ → ℝ} :
    IsCRWDiscreteDiffusion p f ↔
      ∀ n j : ℤ,
        f (n + 1) j = p * (f n (j - 1) + f n (j + 1)) - (2 * p - 1) * f (n - 1) j := by
  rw [isCRWDiscreteDiffusion_def]

/-- For every `p : ℝ` (including `p = 1`), the right-moving component `μR` of a symmetric
correlated random walk (`q = p`) satisfies the three-term CRW-type discrete diffusion equation. -/
theorem isCRWDiscreteDiffusion_of_crw {p : ℝ} {μL μR : ℤ → ℤ → ℝ}
    (h : IsCorrelatedRandomWalk p p μL μR) :
    IsCRWDiscreteDiffusion p μR := by
  intro n j
  have hR_main := (h n j).2
  have hL_prev := (h (n - 1) (j - 1)).1
  have hR_prev := (h (n - 1) (j + 1)).2
  have hn : n - 1 + 1 = n := by omega
  have hj1 : j - 1 + 1 = j := by omega
  have hj2 : j + 1 - 1 = j := by omega
  rw [hn, hj1] at hL_prev
  rw [hn, hj2] at hR_prev
  have h1 : (1 - p) * μL (n - 1) j = μR n (j + 1) - p * μR (n - 1) j := by linarith
  calc μR (n + 1) j
      = (1 - p) * (p * μL (n - 1) j + (1 - p) * μR (n - 1) j) + p * μR n (j - 1) := by
          rw [hR_main, hL_prev]
    _ = p * ((1 - p) * μL (n - 1) j) + (1 - p) ^ 2 * μR (n - 1) j + p * μR n (j - 1) := by ring
    _ = p * (μR n (j + 1) - p * μR (n - 1) j) + (1 - p) ^ 2 * μR (n - 1) j +
          p * μR n (j - 1) := by rw [h1]
    _ = p * (μR n (j - 1) + μR n (j + 1)) - (2 * p - 1) * μR (n - 1) j := by ring

/-- Correct algebraic simplification of the `f_{j+1}^n` coefficient obtained by clearing `(1 - p)`
in the CRW elimination step. -/
theorem crw_correct_coeff (p : ℝ) : (1 - p) ^ 2 - p ^ 2 = -(2 * p - 1) := by
  ring

/-- Counterexample showing that the coefficient `p * (1 - p) ^ 2 - p ^ 2` printed in the
unnumbered intermediate display in Section 2 differs from the true coefficient `-(2 * p - 1)`
at `p = 1 / 3`. -/
theorem crw_intermediate_coeff_erratum :
    let p : ℝ := 1 / 3
    p * (1 - p) ^ 2 - p ^ 2 ≠ -(2 * p - 1) := by
  norm_num

/-- At `p = 1 / 2`, the CRW-type discrete diffusion equation reduces to the standard discrete
diffusion equation. -/
theorem isCRWDiscreteDiffusion_half_iff (f : ℤ → ℤ → ℝ) :
    IsCRWDiscreteDiffusion (1 / 2) f ↔ IsDiscreteDiffusion f := by
  simp only [isCRWDiscreteDiffusion_iff, isDiscreteDiffusion_iff]
  constructor <;> intro h n j <;> have hnj := h n j
  · have hlin : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
    rw [hlin, zero_mul, sub_zero] at hnj
    linarith
  · have hlin : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
    rw [hlin, zero_mul, sub_zero]
    linarith

/-! ### Generalized discrete Cole--Hopf transform and CRW-type discrete Burgers equation -/

/-- Spatial component `u n j = f n (j + 1) / f n j` of the discrete Cole--Hopf transform. -/
noncomputable def crwColeHopfU (f : ℤ → ℤ → ℝ) (n j : ℤ) : ℝ :=
  f n (j + 1) / f n j

/-- Function-level expansion of `crwColeHopfU`. -/
theorem crwColeHopfU_def (f : ℤ → ℤ → ℝ) :
    crwColeHopfU f = fun n j ↦ f n (j + 1) / f n j := by
  unfold crwColeHopfU; rfl

/-- Pointwise evaluation of `crwColeHopfU`. -/
@[simp, grind =]
theorem crwColeHopfU_apply (f : ℤ → ℤ → ℝ) (n j : ℤ) :
    crwColeHopfU f n j = f n (j + 1) / f n j := by
  rw [crwColeHopfU_def]

/-- Identification of `crwColeHopfU` with `discreteColeHopf`. -/
theorem crwColeHopfU_eq_discreteColeHopf (f : ℤ → ℤ → ℝ) :
    crwColeHopfU f = discreteColeHopf f := by
  rw [crwColeHopfU_def, discreteColeHopf_def]

/-- Temporal component `v n j = f (n + 1) j / f n j` of the discrete Cole--Hopf transform. -/
noncomputable def crwColeHopfV (f : ℤ → ℤ → ℝ) (n j : ℤ) : ℝ :=
  f (n + 1) j / f n j

/-- Function-level expansion of `crwColeHopfV`. -/
theorem crwColeHopfV_def (f : ℤ → ℤ → ℝ) :
    crwColeHopfV f = fun n j ↦ f (n + 1) j / f n j := by
  unfold crwColeHopfV; rfl

/-- Pointwise evaluation of `crwColeHopfV`. -/
@[simp, grind =]
theorem crwColeHopfV_apply (f : ℤ → ℤ → ℝ) (n j : ℤ) :
    crwColeHopfV f n j = f (n + 1) j / f n j := by
  rw [crwColeHopfV_def]

/-- The CRW-type discrete Burgers system with parameter `p : ℝ`. -/
def IsCRWDiscreteBurgers (p : ℝ) (u v : ℤ → ℤ → ℝ) : Prop :=
  ∀ n j : ℤ,
    u (n + 1) j =
      u n j *
        ((p * (u n (j + 1) + 1 / u n j) - (2 * p - 1) * (1 / v (n - 1) (j + 1))) /
         (p * (u n j + 1 / u n (j - 1)) - (2 * p - 1) * (1 / v (n - 1) j))) ∧
    v (n + 1) j =
      v n j *
        ((p * (u (n + 1) j + 1 / u (n + 1) (j - 1)) - (2 * p - 1) * (1 / v n j)) /
         (p * (u n j + 1 / u n (j - 1)) - (2 * p - 1) * (1 / v (n - 1) j)))

/-- Definitional expansion of `IsCRWDiscreteBurgers`. -/
theorem isCRWDiscreteBurgers_def (p : ℝ) (u v : ℤ → ℤ → ℝ) :
    IsCRWDiscreteBurgers p u v =
      (∀ n j : ℤ,
        u (n + 1) j =
          u n j *
            ((p * (u n (j + 1) + 1 / u n j) - (2 * p - 1) * (1 / v (n - 1) (j + 1))) /
             (p * (u n j + 1 / u n (j - 1)) - (2 * p - 1) * (1 / v (n - 1) j))) ∧
        v (n + 1) j =
          v n j *
            ((p * (u (n + 1) j + 1 / u (n + 1) (j - 1)) - (2 * p - 1) * (1 / v n j)) /
             (p * (u n j + 1 / u n (j - 1)) - (2 * p - 1) * (1 / v (n - 1) j)))) := by
  unfold IsCRWDiscreteBurgers; rfl

/-- Characterization of `IsCRWDiscreteBurgers`. -/
@[simp, grind =]
theorem isCRWDiscreteBurgers_iff {p : ℝ} {u v : ℤ → ℤ → ℝ} :
    IsCRWDiscreteBurgers p u v ↔
      ∀ n j : ℤ,
        u (n + 1) j =
          u n j *
            ((p * (u n (j + 1) + 1 / u n j) - (2 * p - 1) * (1 / v (n - 1) (j + 1))) /
             (p * (u n j + 1 / u n (j - 1)) - (2 * p - 1) * (1 / v (n - 1) j))) ∧
        v (n + 1) j =
          v n j *
            ((p * (u (n + 1) j + 1 / u (n + 1) (j - 1)) - (2 * p - 1) * (1 / v n j)) /
             (p * (u n j + 1 / u n (j - 1)) - (2 * p - 1) * (1 / v (n - 1) j))) := by
  rw [isCRWDiscreteBurgers_def]

/-- Any nowhere-vanishing solution of the CRW-type discrete diffusion equation maps under
`(crwColeHopfU f, crwColeHopfV f)` to a solution of the CRW-type discrete Burgers equation. -/
theorem isCRWDiscreteBurgers_of_crwDiscreteDiffusion {p : ℝ} {f : ℤ → ℤ → ℝ}
    (hf : IsCRWDiscreteDiffusion p f) (hne : ∀ n j : ℤ, f n j ≠ 0) :
    IsCRWDiscreteBurgers p (crwColeHopfU f) (crwColeHopfV f) := by
  intro n j
  have hfj : f n j ≠ 0 := hne n j
  have hfj1 : f n (j + 1) ≠ 0 := hne n (j + 1)
  have hfj_m1 : f n (j - 1) ≠ 0 := hne n (j - 1)
  have hf_n1_j : f (n + 1) j ≠ 0 := hne (n + 1) j
  have hf_n1_j1 : f (n + 1) (j + 1) ≠ 0 := hne (n + 1) (j + 1)
  have hf_n1_jm1 : f (n + 1) (j - 1) ≠ 0 := hne (n + 1) (j - 1)
  have hf_nm1_j : f (n - 1) j ≠ 0 := hne (n - 1) j
  have hf_nm1_j1 : f (n - 1) (j + 1) ≠ 0 := hne (n - 1) (j + 1)
  have hrec0 := hf n j
  have hrec1 := hf n (j + 1)
  have hrec2 := hf (n + 1) j
  have hj_sub : j + 1 - 1 = j := by omega
  have hj_add : j + 1 + 1 = j + 2 := by omega
  have hjm1_add : j - 1 + 1 = j := by omega
  have hn_sub : n - 1 + 1 = n := by omega
  have hn_add : n + 1 + 1 = n + 2 := by omega
  have hn1_sub : n + 1 - 1 = n := by omega
  rw [hj_sub, hj_add] at hrec1
  rw [hn1_sub, hn_add] at hrec2
  have hden : p * (crwColeHopfU f n j + 1 / crwColeHopfU f n (j - 1)) -
      (2 * p - 1) * (1 / crwColeHopfV f (n - 1) j) = f (n + 1) j / f n j := by
    simp only [crwColeHopfU_apply, crwColeHopfV_apply]
    rw [hjm1_add, hn_sub, hrec0]
    field_simp
    ring
  have hden_ne : p * (crwColeHopfU f n j + 1 / crwColeHopfU f n (j - 1)) -
      (2 * p - 1) * (1 / crwColeHopfV f (n - 1) j) ≠ 0 := by
    rw [hden]
    exact div_ne_zero hf_n1_j hfj
  have hnum_u : p * (crwColeHopfU f n (j + 1) + 1 / crwColeHopfU f n j) -
      (2 * p - 1) * (1 / crwColeHopfV f (n - 1) (j + 1)) = f (n + 1) (j + 1) / f n (j + 1) := by
    simp only [crwColeHopfU_apply, crwColeHopfV_apply]
    rw [hj_add, hn_sub, hrec1]
    field_simp
    ring
  have hnum_v : p * (crwColeHopfU f (n + 1) j + 1 / crwColeHopfU f (n + 1) (j - 1)) -
      (2 * p - 1) * (1 / crwColeHopfV f n j) = f (n + 2) j / f (n + 1) j := by
    simp only [crwColeHopfU_apply, crwColeHopfV_apply]
    rw [hjm1_add, hrec2]
    field_simp
    ring
  constructor
  · rw [hden, hnum_u]
    simp only [crwColeHopfU_apply]
    field_simp
  · rw [hden, hnum_v]
    simp only [crwColeHopfV_apply]
    rw [hn_add]
    field_simp

/-- At `p = 1 / 2`, the first equation of the CRW-type discrete Burgers system coincides with the
standard discrete Burgers equation. -/
theorem isCRWDiscreteBurgers_half_fst_iff {u v : ℤ → ℤ → ℝ} :
    (∀ n j : ℤ,
      u (n + 1) j =
        u n j *
          (((1 / 2 : ℝ) * (u n (j + 1) + 1 / u n j) -
              (2 * (1 / 2 : ℝ) - 1) * (1 / v (n - 1) (j + 1))) /
           ((1 / 2 : ℝ) * (u n j + 1 / u n (j - 1)) -
              (2 * (1 / 2 : ℝ) - 1) * (1 / v (n - 1) j)))) ↔
      IsDiscreteBurgers u := by
  have hzero : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  simp only [isDiscreteBurgers_iff, hzero, zero_mul, sub_zero]
  refine forall₂_congr fun n j ↦ ?_
  rw [mul_div_mul_left _ _ hhalf]

/-! ### Non-vacuity witness on a genuine non-constant positive solution -/

/-- At `p = 1 / 3 ∈ [0, 1]`, there exists a strictly positive, space- and time-varying solution
`(μL, μR)` of the symmetric correlated random walk, whose `μR` component solves the CRW-type
discrete diffusion equation and produces a solution of the CRW-type discrete Burgers equation. -/
theorem exists_nonconstant_pos_crw :
    let p : ℝ := 1 / 3
    p ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ μL μR : ℤ → ℤ → ℝ,
        (∀ n j : ℤ, 0 < μL n j ∧ 0 < μR n j) ∧
        (μR 0 1 ≠ μR 0 0) ∧
        (μR 1 0 ≠ μR 0 0) ∧
        IsCorrelatedRandomWalk p p μL μR ∧
        IsCRWDiscreteDiffusion p μR ∧
        IsCRWDiscreteBurgers p (crwColeHopfU μR) (crwColeHopfV μR) := by
  intro p
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  let lam : ℝ := (5 + Real.sqrt 73) / 12
  let u0 : ℝ := 1
  let v0 : ℝ := (Real.sqrt 73 - 3) / 16
  have h73_gt7 : (7 : ℝ) < Real.sqrt 73 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hv0_pos : 0 < v0 := by dsimp [v0]; linarith
  have hlam_gt1 : 1 < lam := by dsimp [lam]; linarith
  let μL : ℤ → ℤ → ℝ := fun n j ↦ lam ^ n * (2 : ℝ) ^ j * u0
  let μR : ℤ → ℤ → ℝ := fun n j ↦ lam ^ n * (2 : ℝ) ^ j * v0
  have hpos : ∀ n j : ℤ, 0 < μL n j ∧ 0 < μR n j := fun n j ↦
    ⟨mul_pos (mul_pos (zpow_pos hlam_pos n) (zpow_pos (by norm_num) j)) (by norm_num),
     mul_pos (mul_pos (zpow_pos hlam_pos n) (zpow_pos (by norm_num) j)) hv0_pos⟩
  have hcrw : IsCorrelatedRandomWalk p p μL μR := by
    intro n j
    have hsq : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
    have heig1 : lam * u0 = (2 : ℝ) * (p * u0 + (1 - p) * v0) := by
      dsimp [lam, u0, v0, p]
      ring
    have heig2 : lam * v0 = (2 : ℝ)⁻¹ * ((1 - p) * u0 + p * v0) := by
      dsimp [lam, u0, v0, p]
      ring_nf
      rw [hsq]
      ring
    have hz_n : lam ^ (n + 1) = lam ^ n * lam := zpow_add_one₀ hlam_pos.ne' n
    have hz_j1 : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j * 2 := zpow_add_one₀ (by norm_num) j
    have hz_jm1 : (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ j * (2 : ℝ)⁻¹ :=
      zpow_sub_one₀ (by norm_num) j
    refine ⟨?_, ?_⟩
    · dsimp [μL, μR]
      rw [hz_n, hz_j1]
      calc lam ^ n * lam * (2 : ℝ) ^ j * u0
          = lam ^ n * (2 : ℝ) ^ j * (lam * u0) := by ring
        _ = lam ^ n * (2 : ℝ) ^ j * ((2 : ℝ) * (p * u0 + (1 - p) * v0)) := by rw [heig1]
        _ = p * (lam ^ n * ((2 : ℝ) ^ j * 2) * u0) +
              (1 - p) * (lam ^ n * ((2 : ℝ) ^ j * 2) * v0) := by ring
    · dsimp [μL, μR]
      rw [hz_n, hz_jm1]
      calc lam ^ n * lam * (2 : ℝ) ^ j * v0
          = lam ^ n * (2 : ℝ) ^ j * (lam * v0) := by ring
        _ = lam ^ n * (2 : ℝ) ^ j * ((2 : ℝ)⁻¹ * ((1 - p) * u0 + p * v0)) := by rw [heig2]
        _ = (1 - p) * (lam ^ n * ((2 : ℝ) ^ j * (2 : ℝ)⁻¹) * u0) +
              p * (lam ^ n * ((2 : ℝ) ^ j * (2 : ℝ)⁻¹) * v0) := by ring
  have hdiff : IsCRWDiscreteDiffusion p μR := isCRWDiscreteDiffusion_of_crw hcrw
  have hburg : IsCRWDiscreteBurgers p (crwColeHopfU μR) (crwColeHopfV μR) :=
    isCRWDiscreteBurgers_of_crwDiscreteDiffusion hdiff fun n j ↦ (hpos n j).2.ne'
  refine ⟨μL, μR, hpos, ?_, ?_, hcrw, hdiff, hburg⟩
  · dsimp [μR]
    simp only [zpow_zero, zpow_one, one_mul]
    linarith
  · dsimp [μR]
    simp only [zpow_zero, zpow_one, mul_one]
    intro heq
    have hlam1 : lam = 1 := by
      have hdiv : (lam * v0) / v0 = v0 / v0 := congrArg (· / v0) (by rwa [one_mul] at heq)
      rw [mul_div_cancel_right₀ _ hv0_pos.ne', div_self hv0_pos.ne'] at hdiv
      exact hdiv
    linarith

end Papers.arxiv_2104_14009

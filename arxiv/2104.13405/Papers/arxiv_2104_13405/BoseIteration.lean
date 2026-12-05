module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byung-Hoon Hwang, Ho Lee, Seok-Bae Yun,
   "Relativistic BGK model for massless particles in the FLRW spacetime", arXiv:2104.13405,
   https://arxiv.org/abs/2104.13405. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13405.CauchyProblem
public import Papers.arxiv_2104_13405.FLRWPDE

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Bose–Einstein Iteration Scheme, Contravariant FLRW PDE Bridge, and Witnesses

This module completes the formalization of Byung-Hoon Hwang, Ho Lee, and Seok-Bae Yun,
*Relativistic BGK model for massless particles in the FLRW spacetime* (`arXiv:2104.13405`),
inside `namespace Papers.arxiv_2104_13405` under standard Lean axioms.

It proves:
1. Verification and uniqueness of the coupled Bose–Einstein iteration scheme ``
   and of the coupled `(c, γ)` Cauchy system in Section 1.2 (requiring only `0 < c` as in
   `main.tex:460`).
2. Lifting of the covariant relaxation solution `bgkRelaxationSolution stat F₀` back to the
   contravariant FLRW Anderson–Witting PDE `` and the full 4-index geometric
   Anderson–Witting equation `` via `HasFDerivAt`.
3. The 3D change-of-variables macroscopic bridge `` ↔
   `` linking `particleFourFlow` and `energyMomentumTensor` of
   `contravariantPullback` to `flrwHomogeneousFourFlow` and `flrwRadiationTensor` along
   `R(t) = C √(t + t₀)`.
4. Local `L¹₁` domination along `bgkRelaxationSolution` and explicit strictly positive, isotropic,
   non-equilibrium initial distributions `mbNonEqInit ≠ mbGlobalEquilibrium` and
   `boseNonEqInit ≠ boseGlobalEquilibrium` certifying all joint hypotheses of the existence,
   uniqueness, iteration, cancellation, and contravariant PDE theorems.

## Main declarations

* **Bose–Einstein iteration scheme (``)**:
  `Papers.arxiv_2104_13405.boseIteration`,
  `Papers.arxiv_2104_13405.boseIteration_def`,
  `Papers.arxiv_2104_13405.boseIteration_zero`,
  `Papers.arxiv_2104_13405.boseIteration_succ`,
  `Papers.arxiv_2104_13405.boseIteration_moments`,
  `Papers.arxiv_2104_13405.boseIteration_solves_scheme`,
  `Papers.arxiv_2104_13405.boseIteration_eq`,
  `Papers.arxiv_2104_13405.relativisticBGK_boseEinstein_coupled_unique`.
* **Contravariant FLRW PDE bridge and 3D macroscopic conservation laws**:
  `Papers.arxiv_2104_13405.contravariantPullback`,
  `Papers.arxiv_2104_13405.contravariantPullback_def`,
  `Papers.arxiv_2104_13405.contravariantPullback_apply`,
  `Papers.arxiv_2104_13405.bgkRelaxationSolution_solves_contravariant_flrw`,
  `Papers.arxiv_2104_13405.bgkRelaxationSolution_solves_original_andersonWitting`,
  `Papers.arxiv_2104_13405.particleFourFlow_contravariantPullback`,
  `Papers.arxiv_2104_13405.energyMomentumTensor_contravariantPullback`,
  `Papers.arxiv_2104_13405.bgkRelaxationSolution_flrwScaleFactor_conservation`,
  `Papers.arxiv_2104_13405.bgkRelaxationSolution_kinetic_conservation`.
* **Non-equilibrium initial data and joint non-vacuity**:
  `Papers.arxiv_2104_13405.bgkRelaxationSolution_domination`,
  `Papers.arxiv_2104_13405.twoTempNonEqInit`,
  `Papers.arxiv_2104_13405.twoTempNonEqInit_def`,
  `Papers.arxiv_2104_13405.twoTempNonEqInit_apply`,
  `Papers.arxiv_2104_13405.mbNonEqInit`,
  `Papers.arxiv_2104_13405.mbNonEqInit_def`,
  `Papers.arxiv_2104_13405.mbNonEqInit_apply`,
  `Papers.arxiv_2104_13405.boseNonEqInit`,
  `Papers.arxiv_2104_13405.boseNonEqInit_def`,
  `Papers.arxiv_2104_13405.boseNonEqInit_apply`,
  `Papers.arxiv_2104_13405.mbNonEqInit_witness`,
  `Papers.arxiv_2104_13405.boseNonEqInit_witness`.

## Source correspondence

From Byung-Hoon Hwang, Ho Lee, and Seok-Bae Yun, *Relativistic BGK model for massless particles
in the FLRW spacetime* (`arXiv:2104.13405`, Sections 1 and 3):

* Coupled Bose–Einstein system (lines 162–168):
  `relativisticBGK_boseEinstein_coupled_unique`.
* `` (lines 454–527): `boseIteration`, `boseIteration_moments`,
  `boseIteration_solves_scheme`, `boseIteration_eq`.
* ``, ``, ``, and
  `` (lines 59–61, 77–79, 118–137): `contravariantPullback`,
  `bgkRelaxationSolution_solves_contravariant_flrw`,
  `bgkRelaxationSolution_solves_original_andersonWitting`,
  `particleFourFlow_contravariantPullback`, `energyMomentumTensor_contravariantPullback`,
  `bgkRelaxationSolution_flrwScaleFactor_conservation`,
  `bgkRelaxationSolution_kinetic_conservation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_13405

open Filter MeasureTheory
open scoped Topology

private theorem zero_ne_succ (i : Fin 3) : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm

private theorem succ_ne_succ {i j : Fin 3} (h : i ≠ j) :
    i.succ ≠ j.succ := fun e ↦ h (Fin.succ_inj.mp e)

/-! ### Bose–Einstein Iteration Scheme (``) -/

/-- Canonical Bose–Einstein iteration sequence `F^n`: `F^0(t, v) = F₀(v)` and
`F^{n+1}(t, v) = bgkRelaxationSolution .boseEinstein F₀ t v`. -/
noncomputable def boseIteration (F₀ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ℕ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ
  | 0 => fun _ v ↦ F₀ v
  | _ + 1 => bgkRelaxationSolution .boseEinstein F₀

/-- Function-level definitional unfolding of `boseIteration`. -/
theorem boseIteration_def (F₀ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    boseIteration F₀ = fun n ↦ match n with
      | 0 => fun _ v ↦ F₀ v
      | _ + 1 => bgkRelaxationSolution .boseEinstein F₀ := by
  ext n t v
  cases n <;> rfl

/-- Base iterate `boseIteration F₀ 0 t v = F₀ v`. -/
@[simp, grind =]
theorem boseIteration_zero (F₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    boseIteration F₀ 0 t v = F₀ v := by rfl

/-- Step iterate `boseIteration F₀ (n + 1) = bgkRelaxationSolution .boseEinstein F₀`. -/
@[simp, grind =]
theorem boseIteration_succ (F₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (n : ℕ) :
    boseIteration F₀ (n + 1) = bgkRelaxationSolution .boseEinstein F₀ := by rfl

/-- Moment invariance across every iterate `boseIteration F₀ n t`. -/
theorem boseIteration_moments {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), boseGlobalEquilibrium v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * boseGlobalEquilibrium v)
    (n : ℕ) (t : ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin 3), boseIteration F₀ n t v) =
        (∫ v : EuclideanSpace ℝ (Fin 3), boseGlobalEquilibrium v) ∧
      (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * boseIteration F₀ n t v) =
        (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * boseGlobalEquilibrium v) := by
  cases n with
  | zero => exact ⟨h_num, h_eng⟩
  | succ k =>
      simpa [boseIteration_succ, globalEquilibrium_boseEinstein_eq] using
        bgkRelaxationSolution_moments (stat := .boseEinstein) h_num h_eng t

/-- Verification that `boseIteration F₀` solves the Bose–Einstein iteration scheme ``
with constant equilibrium parameters `c^n = 1` and `γ^n = 1`. -/
theorem boseIteration_solves_scheme {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF₀_nonneg : ∀ v, 0 ≤ F₀ v)
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), boseGlobalEquilibrium v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * boseGlobalEquilibrium v) :
    ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      BoseParamEqs 1 1 (distDensity (boseIteration F₀ n t))
        (distTemp (boseIteration F₀ n t)) ∧
        (∀ v : EuclideanSpace ℝ (Fin 3),
          0 ≤ boseIteration F₀ (n + 1) t v ∧
            boseIteration F₀ (n + 1) 0 v = F₀ v ∧
            HasDerivAt (fun s ↦ boseIteration F₀ (n + 1) s v)
              (boseProfile 1 1 v - boseIteration F₀ (n + 1) t v) t) := by
  intro n t ht
  have hmom := boseIteration_moments h_num h_eng n t
  have hρ_eq : distDensity (boseIteration F₀ n t) = distDensity boseGlobalEquilibrium := by
    rw [distDensity_def, distDensity_def, hmom.1]
  have hT_eq : distTemp (boseIteration F₀ n t) = distTemp boseGlobalEquilibrium := by
    rw [distTemp_def, distTemp_def, hmom.1, hmom.2]
  have hparams : BoseParamEqs 1 1 (distDensity (boseIteration F₀ n t))
      (distTemp (boseIteration F₀ n t)) := by
    rw [hρ_eq, hT_eq, ← boseProfile_moments_iff zero_lt_one zero_lt_one
      distDensity_boseGlobalEquilibrium_pos distTemp_boseGlobalEquilibrium_pos,
      ← boseGlobalEquilibrium_eq_boseProfile,
      ← distDensity_def, ← three_mul_distDensity_mul_distTemp
        distDensity_boseGlobalEquilibrium_pos.ne']
    exact ⟨rfl, rfl⟩
  refine ⟨hparams, fun v ↦ ⟨?_, ?_, ?_⟩⟩
  · simpa [boseIteration_succ] using
      bgkRelaxationSolution_nonneg (stat := .boseEinstein) hF₀_nonneg ht v
  · simp [boseIteration_succ]
  · have hsol := (bgkRelaxationSolution_solves_cauchy (stat := .boseEinstein) hF₀_nonneg
      (by simpa [globalEquilibrium_boseEinstein_eq] using h_num)
      (by simpa [globalEquilibrium_boseEinstein_eq] using h_eng)).2.2 t v
    have htarget : juttnerCollisionTarget .boseEinstein
        (bgkRelaxationSolution .boseEinstein F₀ t) v = boseProfile 1 1 v := by
      rw [juttnerCollisionTarget_bgkRelaxationSolution h_num h_eng t,
        globalEquilibrium_boseEinstein_eq, boseGlobalEquilibrium_eq_boseProfile]
    simpa [boseIteration_succ, htarget] using hsol

private lemma bose_step_params_eq_one {f : EuclideanSpace ℝ (Fin 3) → ℝ} {c γ : ℝ}
    (hc : 0 < c)
    (hm0 : (∫ v, f v) = ∫ v, boseGlobalEquilibrium v)
    (hm1 : (∫ v, ‖v‖ * f v) = ∫ v, ‖v‖ * boseGlobalEquilibrium v)
    (hpar : BoseParamEqs c γ (distDensity f) (distTemp f)) :
    c = 1 ∧ γ = 1 ∧ boseProfile c γ = boseGlobalEquilibrium := by
  have hρ_eq : distDensity f = distDensity boseGlobalEquilibrium := by
    rw [distDensity_def, distDensity_def, hm0]
  have hT_eq : distTemp f = distTemp boseGlobalEquilibrium := by
    rw [distTemp_def, distTemp_def, hm0, hm1]
  rw [hρ_eq, hT_eq] at hpar
  have hc_eq : c = 1 :=
    (boseParamC_eq hc ((boseParamEqs_iff c γ _ _).mp hpar).1).symm.trans
      boseParamC_boseGlobalEquilibrium
  have hγ_eq : γ = 1 :=
    (boseParamGamma_eq hc hpar).symm.trans boseParamGamma_boseGlobalEquilibrium
  have hprof : boseProfile c γ = boseGlobalEquilibrium := by
    rw [hc_eq, hγ_eq, ← boseGlobalEquilibrium_eq_boseProfile]
  exact ⟨hc_eq, hγ_eq, hprof⟩

/-- Uniqueness along the Bose–Einstein iteration scheme ``: any sequence
`(Fseq, c, γ)` solving `` with `0 < c n t` from initial datum `F₀` satisfying
`\eqref{initial}` has `c n t = 1`, `γ n t = 1`, and
`Fseq (n + 1) t = bgkRelaxationSolution .boseEinstein F₀ t` for all `n : ℕ` and `0 ≤ t`. -/
theorem boseIteration_eq {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), boseGlobalEquilibrium v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * boseGlobalEquilibrium v)
    {Fseq : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {c γ : ℕ → ℝ → ℝ}
    (hF0 : ∀ t : ℝ, 0 ≤ t → Fseq 0 t = F₀)
    (hinit : ∀ n : ℕ, Fseq (n + 1) 0 = F₀)
    (hpos : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → 0 < c n t)
    (hparams : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      BoseParamEqs (c n t) (γ n t) (distDensity (Fseq n t)) (distTemp (Fseq n t)))
    (hode : ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin 3),
      HasDerivWithinAt (fun s ↦ Fseq (n + 1) s v)
        (boseProfile (c n t) (γ n t) v - Fseq (n + 1) t v) (Set.Ici 0) t) :
    ∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
      c n t = 1 ∧ γ n t = 1 ∧
        boseProfile (c n t) (γ n t) = boseGlobalEquilibrium ∧
        Fseq (n + 1) t = bgkRelaxationSolution .boseEinstein F₀ t := by
  have hstep : ∀ n : ℕ,
      (∀ t : ℝ, 0 ≤ t →
        (∫ v, Fseq n t v) = (∫ v, boseGlobalEquilibrium v) ∧
          (∫ v, ‖v‖ * Fseq n t v) = ∫ v, ‖v‖ * boseGlobalEquilibrium v) ∧
      (∀ t : ℝ, 0 ≤ t →
        c n t = 1 ∧ γ n t = 1 ∧
          boseProfile (c n t) (γ n t) = boseGlobalEquilibrium ∧
          Fseq (n + 1) t = bgkRelaxationSolution .boseEinstein F₀ t) := by
    intro n
    induction n with
    | zero =>
        have hmom0 : ∀ t : ℝ, 0 ≤ t →
            (∫ v, Fseq 0 t v) = (∫ v, boseGlobalEquilibrium v) ∧
              (∫ v, ‖v‖ * Fseq 0 t v) = ∫ v, ‖v‖ * boseGlobalEquilibrium v := fun t ht ↦ by
          rw [hF0 t ht]
          exact ⟨h_num, h_eng⟩
        refine ⟨hmom0, fun t ht ↦ ?_⟩
        obtain ⟨hc_eq, hγ_eq, hprof⟩ := bose_step_params_eq_one (hpos 0 t ht)
          (hmom0 t ht).1 (hmom0 t ht).2 (hparams 0 t ht)
        have hsol : Fseq 1 t = bgkRelaxationSolution .boseEinstein F₀ t := by
          ext v
          refine bgk_unique_of_target_eq (hinit 0) (fun s hs w ↦ ?_) ht v
          have hps := (bose_step_params_eq_one (hpos 0 s hs)
            (hmom0 s hs).1 (hmom0 s hs).2 (hparams 0 s hs)).2.2
          have hode' := hode 0 s hs w
          rw [hps, ← globalEquilibrium_boseEinstein_eq] at hode'
          exact hode'
        exact ⟨hc_eq, hγ_eq, hprof, hsol⟩
    | succ k ih =>
        have hmomk : ∀ t : ℝ, 0 ≤ t →
            (∫ v, Fseq (k + 1) t v) = (∫ v, boseGlobalEquilibrium v) ∧
              (∫ v, ‖v‖ * Fseq (k + 1) t v) = ∫ v, ‖v‖ * boseGlobalEquilibrium v :=
          fun t ht ↦ by
            rw [(ih.2 t ht).2.2.2]
            simpa [globalEquilibrium_boseEinstein_eq] using
              bgkRelaxationSolution_moments (stat := .boseEinstein) h_num h_eng t
        refine ⟨hmomk, fun t ht ↦ ?_⟩
        obtain ⟨hc_eq, hγ_eq, hprof⟩ := bose_step_params_eq_one (hpos (k + 1) t ht)
          (hmomk t ht).1 (hmomk t ht).2 (hparams (k + 1) t ht)
        have hsol : Fseq (k + 2) t = bgkRelaxationSolution .boseEinstein F₀ t := by
          ext v
          refine bgk_unique_of_target_eq (hinit (k + 1)) (fun s hs w ↦ ?_) ht v
          have hps := (bose_step_params_eq_one (hpos (k + 1) s hs)
            (hmomk s hs).1 (hmomk s hs).2 (hparams (k + 1) s hs)).2.2
          have hode' := hode (k + 1) s hs w
          rw [hps, ← globalEquilibrium_boseEinstein_eq] at hode'
          exact hode'
        exact ⟨hc_eq, hγ_eq, hprof, hsol⟩
  intro n t ht
  exact (hstep n).2 t ht

/-- Uniqueness for the coupled Bose–Einstein `(c, γ)` Cauchy system in Section 1.2: any
locally `L¹₁`-dominated solution `(F, c, γ)` on `[0, ∞)` with `0 < c t`,
`BoseParamEqs (c t) (γ t) (distDensity (F t)) (distTemp (F t))`, and `F 0 = F₀` satisfying
`\eqref{initial}` has `F t = bgkRelaxationSolution .boseEinstein F₀ t`, `c t = 1`, and `γ t = 1`
for all `0 ≤ t`. -/
theorem relativisticBGK_boseEinstein_coupled_unique
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium .boseEinstein v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium .boseEinstein v)
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {c γ : ℝ → ℝ}
    (hF_init : F 0 = F₀)
    (hF_int : ∀ t : ℝ, 0 ≤ t → Integrable (F t))
    (hFv_int : ∀ t : ℝ, 0 ≤ t → Integrable (fun v ↦ ‖v‖ * F t v))
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < c t)
    (hparams : ∀ t : ℝ, 0 ≤ t →
      BoseParamEqs (c t) (γ t) (distDensity (F t)) (distTemp (F t)))
    (h_ode : ∀ t : ℝ, 0 ≤ t → ∀ v,
      HasDerivWithinAt (fun x ↦ F x v) (boseProfile (c t) (γ t) v - F t v) (Set.Ici 0) t)
    (h_dom : ∀ t : ℝ, 0 ≤ t → ∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin 3) → ℝ,
      Integrable bound ∧ Integrable (fun v ↦ ‖v‖ * bound v) ∧
      ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ), ∀ v,
        |boseProfile (c τ) (γ τ) v - F τ v| ≤ bound v)
    {t : ℝ} (ht : 0 ≤ t) :
    F t = bgkRelaxationSolution .boseEinstein F₀ t ∧ c t = 1 ∧ γ t = 1 := by
  have hprof_eq : ∀ s : ℝ, 0 ≤ s →
      boseProfile (c s) (γ s) = juttnerCollisionTarget .boseEinstein (F s) := by
    intro s hs
    have hc_eq := boseParamC_eq (hpos s hs) ((boseParamEqs_iff (c s) (γ s) _ _).mp
      (hparams s hs)).1
    have hγ_eq := boseParamGamma_eq (hpos s hs) (hparams s hs)
    rw [juttnerCollisionTarget_boseEinstein, boseEquilibrium_def, hc_eq, hγ_eq]
  have hF_eq : F t = bgkRelaxationSolution .boseEinstein F₀ t := by
    ext v
    refine relativisticBGK_boseEinstein_unique h_num h_eng hF_init hF_int hFv_int
      (fun s hs w ↦ ?_) ?_ ht v
    · have ho := h_ode s hs w
      rw [hprof_eq s hs] at ho
      exact ho
    · intro s hs
      obtain ⟨δ, hδ, bound, hb0, hb1, hbd⟩ := h_dom s hs
      refine ⟨δ, hδ, bound, hb0, hb1, fun τ hτ w ↦ ?_⟩
      rw [← hprof_eq τ hτ.1]
      exact hbd τ hτ w
  have hmom := bgkRelaxationSolution_moments (stat := .boseEinstein) h_num h_eng t
  rw [← hF_eq, globalEquilibrium_boseEinstein_eq] at hmom
  obtain ⟨hc1, hγ1, _⟩ := bose_step_params_eq_one (hpos t ht) hmom.1 hmom.2 (hparams t ht)
  exact ⟨hF_eq, hc1, hγ1⟩

/-! ### Contravariant FLRW PDE Bridge and 3D Macroscopic Conservation Laws -/

/-- Pullback of a covariant-momentum distribution `F(t, v)` back to contravariant FLRW
coordinates `(t, p)` via `v = R(t)² p`. -/
def contravariantPullback (R : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  F t (R t ^ 2 • p)

/-- Definitional unfolding of `contravariantPullback`. -/
theorem contravariantPullback_def (R : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) :
    contravariantPullback R F = fun t p ↦ F t (R t ^ 2 • p) := by rfl

/-- Pointwise evaluation of `contravariantPullback`. -/
@[simp, grind =]
theorem contravariantPullback_apply (R : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    contravariantPullback R F t p = F t (R t ^ 2 • p) := by rfl

private lemma differentiableAt_globalEquilibrium_of_ne_zero (stat : RelativisticStatistics)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    DifferentiableAt ℝ (globalEquilibrium stat) v := by
  have hnorm : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖) v :=
    (contDiffAt_norm ℝ hv).differentiableAt one_ne_zero
  cases stat with
  | maxwellBoltzmann =>
      rw [globalEquilibrium_maxwellBoltzmann_eq, mbGlobalEquilibrium_def]
      exact hnorm.neg.exp
  | boseEinstein =>
      rw [globalEquilibrium_boseEinstein_eq, boseGlobalEquilibrium_def]
      have hden : Real.exp (1 + ‖v‖) - 1 ≠ 0 :=
        sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (add_pos_of_pos_of_nonneg zero_lt_one
          (norm_nonneg v))).ne'
      have hsub : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦
          Real.exp (1 + ‖w‖) - 1) v := by
        have h1 : DifferentiableAt ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) v :=
          differentiableAt_const 1
        have hadd : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖w‖) v :=
          h1.add hnorm
        exact hadd.exp.sub h1
      have heq : (fun w : EuclideanSpace ℝ (Fin 3) ↦ 1 / (Real.exp (1 + ‖w‖) - 1)) =
          (fun w ↦ Real.exp (1 + ‖w‖) - 1)⁻¹ := by
        ext w
        simp [one_div]
      rw [heq]
      exact hsub.inv hden

/-- Lifting `bgkRelaxationSolution stat F₀` back to contravariant coordinates
`F_contra(t, p) = F(t, R(t)² p)` solves both the reduced FLRW PDE `` and the
mass-shell Anderson–Witting equation away from `p = 0`. -/
theorem bgkRelaxationSolution_solves_contravariant_flrw
    {stat : RelativisticStatistics} {R R' : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hR : 0 < R (x 0)) (hR' : HasDerivAt R (R' (x 0)) (x 0))
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0)
    (hF₀_diff : DifferentiableAt ℝ F₀ (R (x 0) ^ 2 • p)) :
    let F := bgkRelaxationSolution stat F₀
    let Fc := contravariantPullback R F
    let t := x 0
    let v₀ := R t ^ 2 • p
    let dtFc := (juttnerCollisionTarget stat (F t) v₀ - F t v₀) +
      fderiv ℝ (F t) v₀ ((2 * R t * R' t) • p)
    let gradFc := WithLp.toLp 2 fun i : Fin 3 ↦
      fderiv ℝ (Fc t) p (EuclideanSpace.single i 1)
    HasDerivAt (fun s ↦ Fc s p) dtFc t ∧
      HasFDerivAt (Fc t) (fderiv ℝ (Fc t) p) p ∧
      dtFc - 2 * (R' t / R t) * inner ℝ p gradFc =
        juttnerCollisionTarget stat (F t) v₀ - Fc t p ∧
      (contravariantFourMomentum (R t) p 0 * dtFc -
        ∑ i : Fin 3, (∑ β : Fin 4, ∑ γ : Fin 4,
          flrwChristoffel R x i.succ β γ * contravariantFourMomentum (R t) p β *
            contravariantFourMomentum (R t) p γ) * gradFc i =
        -(∑ μ : Fin 4, landauLifshitzVelocity μ *
          covariantFourMomentumOfContra (R t) p μ) *
            (juttnerCollisionTarget stat (F t) v₀ - Fc t p)) := by
  intro F Fc t v₀ dtFc gradFc
  have hv₀_ne : v₀ ≠ 0 := smul_ne_zero (pow_ne_zero 2 hR.ne') hp
  have hJ_diff : DifferentiableAt ℝ (globalEquilibrium stat) v₀ :=
    differentiableAt_globalEquilibrium_of_ne_zero stat hv₀_ne
  have hFt_diff : DifferentiableAt ℝ (F t) v₀ := by
    change DifferentiableAt ℝ
      (fun v ↦ Real.exp (-t) * F₀ v + (1 - Real.exp (-t)) * globalEquilibrium stat v) v₀
    exact (hF₀_diff.const_mul _).add (hJ_diff.const_mul _)
  have hFt_fderiv : HasFDerivAt (F t) (fderiv ℝ (F t) v₀) v₀ := hFt_diff.hasFDerivAt
  let hlin : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (R t ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))
  have hFc_comp : HasFDerivAt (Fc t) ((fderiv ℝ (F t) v₀).comp hlin) p := by
    change HasFDerivAt (fun q ↦ F t (hlin q)) ((fderiv ℝ (F t) v₀).comp hlin) p
    exact hFt_fderiv.comp p hlin.hasFDerivAt
  have hFc_t_fderiv : HasFDerivAt (Fc t) (fderiv ℝ (Fc t) p) p :=
    hFc_comp.differentiableAt.hasFDerivAt
  have hFc_t_fderiv_eq : fderiv ℝ (Fc t) p = (fderiv ℝ (F t) v₀).comp hlin :=
    hFc_comp.fderiv
  have hpair_fderiv : HasFDerivAt
      (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        Real.exp (-z.1) * F₀ z.2 + (1 - Real.exp (-z.1)) * globalEquilibrium stat z.2)
      ((juttnerCollisionTarget stat (F t) v₀ - F t v₀) • ContinuousLinearMap.fst ℝ ℝ _ +
        (fderiv ℝ (F t) v₀).comp (ContinuousLinearMap.snd ℝ ℝ _)) (t, v₀) := by
    have hfst : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-z.1))
        ((-Real.exp (-t)) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))) (t, v₀) := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      exact hexp.comp_hasFDerivAt (t, v₀)
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt
    have hF0_snd : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ F₀ z.2)
        ((fderiv ℝ F₀ v₀).comp (ContinuousLinearMap.snd ℝ ℝ _)) (t, v₀) :=
      hF₀_diff.hasFDerivAt.comp (t, v₀)
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt
    have hJ_snd : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin 3) ↦ globalEquilibrium stat z.2)
        ((fderiv ℝ (globalEquilibrium stat) v₀).comp (ContinuousLinearMap.snd ℝ ℝ _)) (t, v₀) := by
      change HasFDerivAt
        (globalEquilibrium stat ∘ ⇑(ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))))
        _ (t, v₀)
      exact hJ_diff.hasFDerivAt.comp (t, v₀)
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt
    have hterm1 := hfst.mul hF0_snd
    have hterm2 := ((hasFDerivAt_const (1 : ℝ) (t, v₀)).sub hfst).mul hJ_snd
    refine (hterm1.add hterm2).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dt, dv⟩
    have htarget : juttnerCollisionTarget stat (F t) v₀ = globalEquilibrium stat v₀ :=
      congrFun (juttnerCollisionTarget_bgkRelaxationSolution h_num h_eng t) v₀
    have hFt_fderiv_eval : fderiv ℝ (F t) v₀ dv =
        Real.exp (-t) * fderiv ℝ F₀ v₀ dv +
          (1 - Real.exp (-t)) * fderiv ℝ (globalEquilibrium stat) v₀ dv := by
      have hsum' : HasFDerivAt (F t)
          (Real.exp (-t) • fderiv ℝ F₀ v₀ +
            (1 - Real.exp (-t)) • fderiv ℝ (globalEquilibrium stat) v₀) v₀ := by
        change HasFDerivAt
          ((fun y ↦ Real.exp (-t) * F₀ y) +
            fun y ↦ (1 - Real.exp (-t)) * globalEquilibrium stat y) _ v₀
        exact (hF₀_diff.hasFDerivAt.const_mul (Real.exp (-t))).add
          (hJ_diff.hasFDerivAt.const_mul (1 - Real.exp (-t)))
      rw [hsum'.fderiv]
      simp [smul_eq_mul]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', sub_apply,
      zero_apply, smul_eq_mul, Pi.sub_apply]
    dsimp only [F]
    rw [htarget, hFt_fderiv_eval, bgkRelaxationSolution_apply]
    ring
  have hcurve : HasDerivAt (fun s : ℝ ↦ (s, R s ^ 2 • p)) (1, (2 * R t * R' t) • p) t := by
    have hsq : HasDerivAt (fun s ↦ R s ^ 2) (2 * R t * R' t) t := by
      simpa [pow_one, mul_comm, mul_assoc] using hR'.fun_pow 2
    exact (hasDerivAt_id t).prodMk (hsq.smul_const p)
  have hdtFc : HasDerivAt (fun s ↦ Fc s p) dtFc t := by
    have hcomp := hpair_fderiv.comp_hasDerivAt t hcurve
    refine hcomp.congr_deriv ?_
    simp [dtFc]
  have hinner_grad : inner ℝ p gradFc = fderiv ℝ (F t) v₀ (R t ^ 2 • p) := by
    have hp_basis : (∑ i : Fin 3, p i • (EuclideanSpace.single i (1 : ℝ))) = p := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [PiLp.inner_apply]
    have hsum : (∑ i : Fin 3, gradFc i * p i) =
        ∑ i : Fin 3, p i * fderiv ℝ (Fc t) p (EuclideanSpace.single i 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [gradFc]
      rw [mul_comm]
    have hlin_sum : (∑ i : Fin 3, p i * fderiv ℝ (Fc t) p (EuclideanSpace.single i 1)) =
        fderiv ℝ (Fc t) p (∑ i : Fin 3, p i • EuclideanSpace.single i (1 : ℝ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    calc (∑ i : Fin 3, RCLike.re (gradFc i * star (p i)))
        = ∑ i : Fin 3, gradFc i * p i := by simp
      _ = fderiv ℝ (Fc t) p p := by rw [hsum, hlin_sum, hp_basis]
      _ = fderiv ℝ (F t) v₀ (R t ^ 2 • p) := by
          rw [hFc_t_fderiv_eq]
          simp [hlin]
  have hpde : dtFc - 2 * (R' t / R t) * inner ℝ p gradFc =
      juttnerCollisionTarget stat (F t) v₀ - Fc t p := by
    dsimp only [dtFc]
    rw [hinner_grad]
    have hscale : fderiv ℝ (F t) v₀ ((2 * R t * R' t) • p) =
        2 * (R' t / R t) * fderiv ℝ (F t) v₀ (R t ^ 2 • p) := by
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      field_simp [hR.ne']
    rw [hscale]
    simp only [Fc, contravariantPullback_apply, v₀, t]
    ring
  refine ⟨hdtFc, hFc_t_fderiv, hpde, ?_⟩
  exact (andersonWitting_flrw_reduction hR hR' hp).mpr hpde

/-- Full 4-index spacetime-momentum `HasFDerivAt` bridge (``): lifting
`bgkRelaxationSolution stat F₀` to `F_4d x p := contravariantPullback R F (x 0) p` satisfies
the geometric Anderson–Witting BGK equation `p^α ∂_{x^α} F - Γ^α_{βγ} p^β p^γ ∂_{p^α} F =
-(U^μ p_μ)(J(F) - F)` via `andersonWitting_flrw_reduction_hasFDerivAt`, together with the
contravariant Jüttner representation of `J(F)`. -/
theorem bgkRelaxationSolution_solves_original_andersonWitting
    {stat : RelativisticStatistics} {R R' : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hR : 0 < R (x 0)) (hR' : HasDerivAt R (R' (x 0)) (x 0))
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0)
    (hF₀_diff : DifferentiableAt ℝ F₀ (R (x 0) ^ 2 • p)) :
    let F := bgkRelaxationSolution stat F₀
    let Fc := contravariantPullback R F
    let F_4d : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun y q ↦ Fc (y 0) q
    let t := x 0
    let v₀ := R t ^ 2 • p
    let dtFc := (juttnerCollisionTarget stat (F t) v₀ - F t v₀) +
      fderiv ℝ (F t) v₀ ((2 * R t * R' t) • p)
    let pVec := contravariantFourMomentum (R t) p
    let pCov := covariantFourMomentumOfContra (R t) p
    let dxF : Fin 4 → ℝ := fun α ↦ fderiv ℝ (fun y ↦ F_4d y p) x (stdBasis4 α)
    let dpF : Fin 4 → ℝ :=
      fun α ↦ fderiv ℝ (fun q4 ↦ F_4d x (splitFourVector q4).2) pVec (stdBasis4 α)
    HasFDerivAt (fun y ↦ F_4d y p) (dtFc • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) x ∧
      HasFDerivAt (fun q ↦ F_4d x q) (fderiv ℝ (Fc t) p) p ∧
      fderiv ℝ (fun y ↦ F_4d y p) x pVec = ∑ α : Fin 4, pVec α * dxF α ∧
      (fderiv ℝ (fun y ↦ F_4d y p) x pVec -
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          flrwChristoffel R x α β γ * pVec β * pVec γ * dpF α =
        -(∑ μ : Fin 4, landauLifshitzVelocity μ * pCov μ) *
          (juttnerCollisionTarget stat (F t) v₀ - F_4d x p)) ∧
      (fderiv ℝ (fun y ↦ F_4d y p) x pVec -
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
          flrwChristoffel R x α β γ * pVec β * pVec γ * dpF α =
        -(∑ μ : Fin 4, landauLifshitzVelocity μ * pCov μ) *
          (match stat with
          | .maxwellBoltzmann =>
              Real.exp (0 / (R t)⁻¹ +
                (∑ μ : Fin 4, landauLifshitzVelocity μ * pCov μ) / (R t)⁻¹) - F_4d x p
          | .boseEinstein =>
              1 / (Real.exp (-(-(R t)⁻¹) / (R t)⁻¹ -
                (∑ μ : Fin 4, landauLifshitzVelocity μ * pCov μ) / (R t)⁻¹) - 1) -
                  F_4d x p)) := by
  intro F Fc F_4d t v₀ dtFc pVec pCov dxF dpF
  obtain ⟨hdtFc, hFc_fderiv, hpde, _⟩ :=
    bgkRelaxationSolution_solves_contravariant_flrw hR hR' h_num h_eng hp hF₀_diff
  have h4 := andersonWitting_flrw_reduction_hasFDerivAt
    (J_val := juttnerCollisionTarget stat (F t) v₀) (F := F_4d) (F_time := Fc)
    hR hR' hp (fun _ _ ↦ rfl) hdtFc hFc_fderiv.differentiableAt
  dsimp only at h4
  have haw : fderiv ℝ (fun y ↦ F_4d y p) x pVec -
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
        flrwChristoffel R x α β γ * pVec β * pVec γ * dpF α =
      -(∑ μ : Fin 4, landauLifshitzVelocity μ * pCov μ) *
        (juttnerCollisionTarget stat (F t) v₀ - F_4d x p) :=
    h4.2.2.2.mpr hpde
  refine ⟨h4.1, hFc_fderiv, h4.2.1, haw, ?_⟩
  rw [haw]
  congr 2
  have htarget : juttnerCollisionTarget stat (F t) v₀ = globalEquilibrium stat v₀ :=
    congrFun (juttnerCollisionTarget_bgkRelaxationSolution h_num h_eng t) v₀
  rw [htarget]
  cases stat with
  | maxwellBoltzmann =>
      rw [maxwellJuttner_contra_eq_covariant hR landauLifshitzVelocity p,
        maxwellJuttner_landauLifshitz hR.ne', globalEquilibrium_maxwellBoltzmann,
        mbGlobalEquilibrium_apply]
      dsimp only [t, v₀]
      rw [zero_div, zero_sub, mul_inv_cancel₀ hR.ne', div_one]
  | boseEinstein =>
      rw [boseJuttner_contra_eq_covariant hR landauLifshitzVelocity p,
        boseJuttner_landauLifshitz hR.ne', globalEquilibrium_boseEinstein,
        boseGlobalEquilibrium_eq_boseProfile, boseProfile_apply, boseProfile_apply]
      dsimp only [t, v₀]
      have hc1 : -(-(R (x 0))⁻¹) / (R (x 0))⁻¹ = (1 : ℝ) := by field_simp [hR.ne']
      have hγ1 : (R (x 0) * (R (x 0))⁻¹)⁻¹ = (1 : ℝ) := by
        rw [mul_inv_cancel₀ hR.ne', inv_one]
      rw [hc1, hγ1, one_mul]

private lemma isIsotropicDist_comp_smul_sq {r : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsIsotropicDist f) :
    IsIsotropicDist (fun p : EuclideanSpace ℝ (Fin 3) ↦ f (r ^ 2 • p)) := by
  rw [isIsotropicDist_iff] at hf ⊢
  intro U p
  simpa [map_smul] using hf U (r ^ 2 • p)

private lemma integrable_energyMomentumTensor_entry {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_int : Integrable g)
    (hgv_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ * g p))
    (α β : Fin 4) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      contravariantFourMomentum r p α * contravariantFourMomentum r p β * g p /
        contravariantFourMomentum r p 0) := by
  have hcoord : ∀ γ : Fin 4, ∀ p : EuclideanSpace ℝ (Fin 3),
      |contravariantFourMomentum r p γ| ≤ max r 1 * ‖p‖ := by
    intro γ p
    refine Fin.cases ?_ (fun i ↦ ?_) γ
    · rw [contravariantFourMomentum_zero, abs_mul, abs_of_pos hr, abs_norm]
      exact mul_le_mul_of_nonneg_right (le_max_left r 1) (norm_nonneg p)
    · rw [contravariantFourMomentum_succ]
      calc |p i| ≤ ‖p‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i
        _ = 1 * ‖p‖ := (one_mul _).symm
        _ ≤ max r 1 * ‖p‖ := mul_le_mul_of_nonneg_right (le_max_right r 1) (norm_nonneg p)
  have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      contravariantFourMomentum r p α * contravariantFourMomentum r p β * g p /
        contravariantFourMomentum r p 0) volume := by
    have hγ : ∀ γ : Fin 4, Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦
        contravariantFourMomentum r p γ) := fun γ ↦ Fin.cases
      (by simp_rw [contravariantFourMomentum_zero]; fun_prop)
      (fun i ↦ by
        simp_rw [contravariantFourMomentum_succ]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous) γ
    have hsm : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        contravariantFourMomentum r p α * contravariantFourMomentum r p β /
          contravariantFourMomentum r p 0) :=
      ((hγ α).mul (hγ β)).stronglyMeasurable.div (hγ 0).stronglyMeasurable
    refine (hsm.aestronglyMeasurable.mul hg_int.aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.mul_apply, div_eq_mul_inv]
    ring
  refine (hgv_int.norm.const_mul ((max r 1) ^ 2 / r)).mono' hmeas
    (Filter.Eventually.of_forall fun p ↦ ?_)
  by_cases hp : p = 0
  · simp [hp]
  · have hp0 : 0 < ‖p‖ := norm_pos_iff.mpr hp
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, contravariantFourMomentum_zero,
      abs_mul, abs_of_pos hr, abs_norm]
    have hnum : |contravariantFourMomentum r p α| * |contravariantFourMomentum r p β| ≤
        (max r 1 * ‖p‖) * (max r 1 * ‖p‖) :=
      mul_le_mul (hcoord α p) (hcoord β p) (abs_nonneg _)
        (mul_nonneg (le_trans zero_le_one (le_max_right r 1)) hp0.le)
    have h1 : |contravariantFourMomentum r p α| * |contravariantFourMomentum r p β| * |g p| /
        (r * ‖p‖) ≤
        ((max r 1 * ‖p‖) * (max r 1 * ‖p‖)) * |g p| / (r * ‖p‖) := by
      gcongr
    have h2 : ((max r 1 * ‖p‖) * (max r 1 * ‖p‖)) * |g p| / (r * ‖p‖) =
        ((max r 1) ^ 2 / r) * (‖p‖ * |g p|) := by
      field_simp [hr.ne', hp0.ne']
    have h3 : ‖‖p‖ * g p‖ = ‖p‖ * |g p| := by
      rw [Real.norm_eq_abs, abs_mul, abs_norm]
    rw [← h3] at h2
    exact h1.trans_eq h2

private lemma energyMomentumTensor_eq_diagonal {r : ℝ} (hr : 0 < r)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_iso : IsIsotropicDist g)
    (hg_int : Integrable g) (hgv_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ * g p)) :
    energyMomentumTensor r g =
      flrwRadiationTensor (fun _ ↦ r) (fun _ ↦ r ^ 4 * ∫ p, ‖p‖ * g p) 0 := by
  by_cases hg0 : (∫ p : EuclideanSpace ℝ (Fin 3), g p) = 0
  · let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun p ↦ g p + mbGlobalEquilibrium p
    have hh_iso : IsIsotropicDist h := by
      rw [isIsotropicDist_iff]
      intro U p
      dsimp only [h]
      rw [(isIsotropicDist_iff g).mp hg_iso U p,
        (isIsotropicDist_iff mbGlobalEquilibrium).mp isIsotropicDist_mbGlobalEquilibrium U p]
    have hh_int : Integrable h := hg_int.add integrable_mbGlobalEquilibrium
    have hhv_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ * h p) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ * h p) =
          fun p ↦ ‖p‖ * g p + ‖p‖ * mbGlobalEquilibrium p := by
        ext p; dsimp only [h]; ring
      rw [heq]
      exact hgv_int.add integrable_norm_mul_mbGlobalEquilibrium
    have hh_ne : (∫ p : EuclideanSpace ℝ (Fin 3), h p) ≠ 0 := by
      rw [integral_add hg_int integrable_mbGlobalEquilibrium, hg0, zero_add,
        ← distDensity_def, distDensity_mbGlobalEquilibrium]
      positivity
    have hT_h := energyMomentumTensor_eq_flrwRadiationTensor (R := fun _ ↦ r)
      (F := fun _ ↦ h) (x := 0) hr hh_iso hh_int hhv_int hh_ne
    have hT_mb := energyMomentumTensor_eq_flrwRadiationTensor (R := fun _ ↦ r)
      (F := fun _ ↦ mbGlobalEquilibrium) (x := 0) hr isIsotropicDist_mbGlobalEquilibrium
      integrable_mbGlobalEquilibrium integrable_norm_mul_mbGlobalEquilibrium
      (by rw [← distDensity_def, distDensity_mbGlobalEquilibrium]; positivity)
    have hE_h : internalEnergyPerParticle r h * particleNumberDensity r h =
        r ^ 4 * ∫ p, ‖p‖ * h p := by
      rw [internalEnergyPerParticle_eq hr.ne' hh_ne, particleNumberDensity_def]
      field_simp [hr.ne', hh_ne]
    have hE_mb : internalEnergyPerParticle r mbGlobalEquilibrium *
        particleNumberDensity r mbGlobalEquilibrium =
        r ^ 4 * ∫ p, ‖p‖ * mbGlobalEquilibrium p := by
      have hmb_ne : (∫ p : EuclideanSpace ℝ (Fin 3), mbGlobalEquilibrium p) ≠ 0 := by
        rw [← distDensity_def, distDensity_mbGlobalEquilibrium]; positivity
      rw [internalEnergyPerParticle_eq hr.ne' hmb_ne, particleNumberDensity_def]
      field_simp [hr.ne', hmb_ne]
    have hE_add : (∫ p : EuclideanSpace ℝ (Fin 3), ‖p‖ * h p) =
        (∫ p, ‖p‖ * g p) + (∫ p, ‖p‖ * mbGlobalEquilibrium p) := by
      have heq : (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ * h p) =
          fun p ↦ ‖p‖ * g p + ‖p‖ * mbGlobalEquilibrium p := by
        ext p; dsimp only [h]; ring
      rw [heq, integral_add hgv_int integrable_norm_mul_mbGlobalEquilibrium]
    ext α β
    have h_entry : energyMomentumTensor r h α β =
        energyMomentumTensor r g α β + energyMomentumTensor r mbGlobalEquilibrium α β := by
      simp only [energyMomentumTensor_apply]
      have heq : (fun p : EuclideanSpace ℝ (Fin 3) ↦
          contravariantFourMomentum r p α * contravariantFourMomentum r p β * h p /
            contravariantFourMomentum r p 0) =
          fun p ↦
            (contravariantFourMomentum r p α * contravariantFourMomentum r p β * g p /
              contravariantFourMomentum r p 0) +
            (contravariantFourMomentum r p α * contravariantFourMomentum r p β *
              mbGlobalEquilibrium p / contravariantFourMomentum r p 0) := by
        ext p; dsimp only [h]; ring
      rw [heq, integral_add (integrable_energyMomentumTensor_entry hr hg_int hgv_int α β)
        (integrable_energyMomentumTensor_entry hr integrable_mbGlobalEquilibrium
          integrable_norm_mul_mbGlobalEquilibrium α β), mul_add]
    have hT_h_ab := congrFun (congrFun hT_h α) β
    have hT_mb_ab := congrFun (congrFun hT_mb α) β
    change energyMomentumTensor r h α β = flrwRadiationTensor (fun _ ↦ r)
      (fun t ↦ internalEnergyPerParticle r h * particleNumberDensity r h) 0 α β at hT_h_ab
    change energyMomentumTensor r mbGlobalEquilibrium α β = flrwRadiationTensor (fun _ ↦ r)
      (fun t ↦ internalEnergyPerParticle r mbGlobalEquilibrium *
        particleNumberDensity r mbGlobalEquilibrium) 0 α β at hT_mb_ab
    rw [hE_h] at hT_h_ab
    rw [hE_mb] at hT_mb_ab
    have hsub : energyMomentumTensor r g α β =
        energyMomentumTensor r h α β - energyMomentumTensor r mbGlobalEquilibrium α β := by
      linarith
    rw [hsub, hT_h_ab, hT_mb_ab]
    refine Fin.cases ?_ (fun i ↦ ?_) α <;> refine Fin.cases ?_ (fun j ↦ ?_) β
    · simp [hE_add]; ring
    · simp [zero_ne_succ]
    · simp [Fin.succ_ne_zero]
    · by_cases hij : i = j
      · subst hij; simp [hE_add]; ring
      · simp [succ_ne_succ hij]
  · have hT := energyMomentumTensor_eq_flrwRadiationTensor (R := fun _ ↦ r)
      (F := fun _ ↦ g) (x := 0) hr hg_iso hg_int hgv_int hg0
    have hE : internalEnergyPerParticle r g * particleNumberDensity r g =
        r ^ 4 * ∫ p, ‖p‖ * g p := by
      rw [internalEnergyPerParticle_eq hr.ne' hg0, particleNumberDensity_def]
      field_simp [hr.ne', hg0]
    ext α β
    have hT_ab := congrFun (congrFun hT α) β
    change energyMomentumTensor r g α β = flrwRadiationTensor (fun _ ↦ r)
      (fun t ↦ internalEnergyPerParticle r g * particleNumberDensity r g) 0 α β at hT_ab
    rw [hE] at hT_ab
    exact hT_ab

/-- 3D change-of-variables bridge for the particle four-flow (`` ↔
``): for `0 < R (x 0)` and isotropic `F (x 0)`, pulling back via
`v = R(t)² p` (`Fc t p = F t (R(t)² p)`) gives
`particleFourFlow (R (x 0)) (Fc (x 0)) = flrwHomogeneousFourFlow n x` with
`n t = (R t)⁻¹ ^ 3 * distDensity (F t)`. -/
theorem particleFourFlow_contravariantPullback {R : ℝ → ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hR : 0 < R (x 0)) (hF_iso : IsIsotropicDist (F (x 0))) :
    let Fc := contravariantPullback R F
    let n : ℝ → ℝ := fun t ↦ (R t)⁻¹ ^ 3 * distDensity (F t)
    particleFourFlow (R (x 0)) (Fc (x 0)) = flrwHomogeneousFourFlow n x := by
  intro Fc n
  have hFc_iso : IsIsotropicDist (Fc (x 0)) := by
    simpa [Fc, contravariantPullback_def] using isIsotropicDist_comp_smul_sq hF_iso
  rw [particleFourFlow_eq_flrwHomogeneousFourFlow hR hFc_iso]
  ext α
  refine Fin.cases ?_ (fun i ↦ ?_) α
  · simp only [flrwHomogeneousFourFlow_zero, particleNumberDensity_def, n, distDensity_def]
    have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      (F (x 0)) (R (x 0) ^ 2) (hR := sq_nonneg (R (x 0)))
    simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
    change R (x 0) ^ 3 * ∫ p : EuclideanSpace ℝ (Fin 3), F (x 0) (R (x 0) ^ 2 • p) =
      (R (x 0))⁻¹ ^ 3 * ∫ v : EuclideanSpace ℝ (Fin 3), F (x 0) v
    rw [hcomp]
    field_simp [hR.ne']
  · simp

/-- 3D change-of-variables bridge for the energy-momentum tensor (`` ↔
``): for `0 < R (x 0)` and isotropic `L¹₁`-integrable `F (x 0)`, pulling
back via `v = R(t)² p` (`Fc t p = F t (R(t)² p)`) gives
`energyMomentumTensor (R (x 0)) (Fc (x 0)) = flrwRadiationTensor R ε x` with
`ε t = (R t)⁻¹ ^ 4 * ∫ v, ‖v‖ * F t v`. -/
theorem energyMomentumTensor_contravariantPullback {R : ℝ → ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hR : 0 < R (x 0)) (hF_iso : IsIsotropicDist (F (x 0)))
    (hF_int : Integrable (F (x 0)))
    (hFv_int : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * F (x 0) v)) :
    let Fc := contravariantPullback R F
    let ε : ℝ → ℝ := fun t ↦ (R t)⁻¹ ^ 4 * ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F t v
    energyMomentumTensor (R (x 0)) (Fc (x 0)) = flrwRadiationTensor R ε x := by
  intro Fc ε
  set r := R (x 0)
  have hFc_iso : IsIsotropicDist (Fc (x 0)) := by
    simpa [Fc, contravariantPullback_def] using isIsotropicDist_comp_smul_sq hF_iso
  have hFc_int : Integrable (Fc (x 0)) := by
    simpa [Fc, contravariantPullback_def] using
      (MeasureTheory.integrable_comp_smul_iff (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (F (x 0)) (pow_ne_zero 2 hR.ne')).mpr hF_int
  have hpt : (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ * Fc (x 0) p) =
      fun p ↦ (r ^ 2)⁻¹ * (‖r ^ 2 • p‖ * F (x 0) (r ^ 2 • p)) := by
    ext p
    have hr_ne : r ≠ 0 := hR.ne'
    have hmul : ‖p‖ * F (x 0) (r ^ 2 • p) = (r ^ 2)⁻¹ * (r ^ 2 * ‖p‖ * F (x 0) (r ^ 2 • p)) := by
      field_simp [hr_ne]
    calc ‖p‖ * Fc (x 0) p = ‖p‖ * F (x 0) (r ^ 2 • p) := by rfl
      _ = (r ^ 2)⁻¹ * (r ^ 2 * ‖p‖ * F (x 0) (r ^ 2 • p)) := hmul
      _ = (r ^ 2)⁻¹ * (‖r ^ 2 • p‖ * F (x 0) (r ^ 2 • p)) := by
          rw [norm_smul, Real.norm_of_nonneg (sq_nonneg r)]
  have hFcv_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ * Fc (x 0) p) := by
    have hscaled : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ‖r ^ 2 • p‖ * F (x 0) (r ^ 2 • p)) :=
      (MeasureTheory.integrable_comp_smul_iff (volume : Measure (EuclideanSpace ℝ (Fin 3)))
        (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * F (x 0) v) (pow_ne_zero 2 hR.ne')).mpr hFv_int
    rw [hpt]
    exact hscaled.const_mul (r ^ 2)⁻¹
  have hE_eq : r ^ 4 * (∫ p : EuclideanSpace ℝ (Fin 3), ‖p‖ * Fc (x 0) p) = ε (x 0) := by
    rw [hpt, integral_const_mul]
    have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * F (x 0) v) (r ^ 2) (hR := sq_nonneg r)
    simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
    rw [hcomp]
    dsimp only [ε, r]
    field_simp [hR.ne']
  rw [energyMomentumTensor_eq_diagonal hR hFc_iso hFc_int hFcv_int, hE_eq]
  ext α β
  refine Fin.cases ?_ (fun i ↦ ?_) α <;> refine Fin.cases ?_ (fun j ↦ ?_) β
  · simp [r]
  · simp [zero_ne_succ]
  · simp [Fin.succ_ne_zero]
  · by_cases hij : i = j
    · subst hij; simp [r]
    · simp [succ_ne_succ hij]

/-- With the radiation scale factor `R(t) = C √(t + t₀)` (`0 < C`, `0 < t + t₀`), the physical
particle density `n(t) = R(t)⁻³ ∫ F(t, v) dv` and energy density `ε(t) = R(t)⁻⁴ ∫ ‖v‖ F(t, v) dv`
along `bgkRelaxationSolution` satisfy the exact covariant conservation laws
``: `N^α_{;α} = 0` and `T^{αβ}_{;α} = 0`. -/
theorem bgkRelaxationSolution_flrwScaleFactor_conservation
    {stat : RelativisticStatistics} {C t₀ : ℝ} (hC : 0 < C)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < x 0 + t₀)
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v) :
    let R := flrwScaleFactor C t₀
    let n : ℝ → ℝ := fun t ↦ (R t)⁻¹ ^ 3 * ∫ v, bgkRelaxationSolution stat F₀ t v
    let ε : ℝ → ℝ := fun t ↦ (R t)⁻¹ ^ 4 * ∫ v, ‖v‖ * bgkRelaxationSolution stat F₀ t v
    ((∑ α : Fin 4, fderiv ℝ (fun y ↦ flrwHomogeneousFourFlow n y α) x (stdBasis4 α)) +
      ∑ α : Fin 4, ∑ μ : Fin 4,
        flrwChristoffel R x α α μ * flrwHomogeneousFourFlow n x μ = 0) ∧
    ((∑ α : Fin 4, fderiv ℝ (fun y ↦ flrwRadiationTensor R ε y α 0) x (stdBasis4 α)) +
      (∑ α : Fin 4, ∑ μ : Fin 4,
        flrwChristoffel R x α α μ * flrwRadiationTensor R ε x μ 0) +
      ∑ α : Fin 4, ∑ μ : Fin 4,
        flrwChristoffel R x 0 α μ * flrwRadiationTensor R ε x α μ = 0) ∧
    ∀ i : Fin 3,
      (∑ α : Fin 4, fderiv ℝ (fun y ↦ flrwRadiationTensor R ε y α i.succ) x (stdBasis4 α)) +
        (∑ α : Fin 4, ∑ μ : Fin 4,
          flrwChristoffel R x α α μ * flrwRadiationTensor R ε x μ i.succ) +
        ∑ α : Fin 4, ∑ μ : Fin 4,
          flrwChristoffel R x i.succ α μ * flrwRadiationTensor R ε x α μ = 0 := by
  intro R n ε
  have hR_pos : 0 < R (x 0) := flrwScaleFactor_pos hC hx
  have hR' : HasDerivAt R (C / (2 * Real.sqrt (x 0 + t₀))) (x 0) :=
    hasDerivAt_flrwScaleFactor hx
  have hn_eq : n = fun t ↦ (R t)⁻¹ ^ 3 * ∫ v, globalEquilibrium stat v := by
    ext t
    dsimp only [n]
    rw [(bgkRelaxationSolution_moments h_num h_eng t).1]
  have hε_eq : ε = fun t ↦ (R t)⁻¹ ^ 4 * ∫ v, ‖v‖ * globalEquilibrium stat v := by
    ext t
    dsimp only [ε]
    rw [(bgkRelaxationSolution_moments h_num h_eng t).2]
  have hn' : HasDerivAt n
      (-(3 * (C / (2 * Real.sqrt (x 0 + t₀)) / R (x 0)) * n (x 0))) (x 0) := by
    rw [hn_eq]
    have hpow : HasDerivAt (fun t ↦ (R t)⁻¹ ^ 3)
        (3 * (R (x 0))⁻¹ ^ 2 * (-(C / (2 * Real.sqrt (x 0 + t₀))) / R (x 0) ^ 2)) (x 0) := by
      simpa [Nat.cast_ofNat] using (hR'.inv hR_pos.ne').fun_pow 3
    refine (hpow.mul_const (∫ v, globalEquilibrium stat v)).congr_deriv ?_
    field_simp [hR_pos.ne']
  have hε' : HasDerivAt ε
      (-(4 * (C / (2 * Real.sqrt (x 0 + t₀)) / R (x 0)) * ε (x 0))) (x 0) := by
    rw [hε_eq]
    have hpow : HasDerivAt (fun t ↦ (R t)⁻¹ ^ 4)
        (4 * (R (x 0))⁻¹ ^ 3 * (-(C / (2 * Real.sqrt (x 0 + t₀))) / R (x 0) ^ 2)) (x 0) := by
      simpa [Nat.cast_ofNat] using (hR'.inv hR_pos.ne').fun_pow 4
    refine (hpow.mul_const (∫ v, ‖v‖ * globalEquilibrium stat v)).congr_deriv ?_
    field_simp [hR_pos.ne']
  refine ⟨?_, ?_, fun i ↦ flrwRadiationTensor_covariantDiv_succ hR_pos.ne' hR' hε' i⟩
  · rw [flrwHomogeneousFourFlow_covariantDiv hR_pos.ne' hR' hn']
    ring
  · rw [flrwRadiationTensor_covariantDiv_zero hR_pos.ne' hR' hε']
    ring

/-- Full kinetic-macroscopic conservation bridge (`` ↔
``): along `R(t) = C √(t + t₀)` (`0 < C`, `0 < x₀ + t₀`), the kinetic
`particleFourFlow` and `energyMomentumTensor` of the contravariant pullback
`Fc = contravariantPullback R (bgkRelaxationSolution stat F₀)` equal `flrwHomogeneousFourFlow n`
and `flrwRadiationTensor R ε` and satisfy `N^α_{;α} = 0` and `T^{αβ}_{;α} = 0` for all
`β : Fin 4`. -/
theorem bgkRelaxationSolution_kinetic_conservation
    {stat : RelativisticStatistics} {C t₀ : ℝ} (hC : 0 < C)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < x 0 + t₀)
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hF₀_iso : IsIsotropicDist F₀)
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v) :
    let R := flrwScaleFactor C t₀
    let F := bgkRelaxationSolution stat F₀
    let Fc := contravariantPullback R F
    let n : ℝ → ℝ := fun t ↦ (R t)⁻¹ ^ 3 * distDensity (F t)
    let ε : ℝ → ℝ := fun t ↦ (R t)⁻¹ ^ 4 * ∫ v, ‖v‖ * F t v
    particleFourFlow (R (x 0)) (Fc (x 0)) = flrwHomogeneousFourFlow n x ∧
      energyMomentumTensor (R (x 0)) (Fc (x 0)) = flrwRadiationTensor R ε x ∧
      ((∑ α : Fin 4, fderiv ℝ (fun y ↦ particleFourFlow (R (y 0)) (Fc (y 0)) α) x
          (stdBasis4 α)) +
        ∑ α : Fin 4, ∑ μ : Fin 4,
          flrwChristoffel R x α α μ * particleFourFlow (R (x 0)) (Fc (x 0)) μ = 0) ∧
      ∀ β : Fin 4,
        (∑ α : Fin 4, fderiv ℝ (fun y ↦ energyMomentumTensor (R (y 0)) (Fc (y 0)) α β) x
            (stdBasis4 α)) +
          (∑ α : Fin 4, ∑ μ : Fin 4,
            flrwChristoffel R x α α μ * energyMomentumTensor (R (x 0)) (Fc (x 0)) μ β) +
          ∑ α : Fin 4, ∑ μ : Fin 4,
            flrwChristoffel R x β α μ * energyMomentumTensor (R (x 0)) (Fc (x 0)) α μ = 0 := by
  intro R F Fc n ε
  let U : Set (EuclideanSpace ℝ (Fin 4)) := {y | 0 < y 0 + t₀}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.add
      continuous_const)
  have hU_nhds : U ∈ 𝓝 x := hU_open.mem_nhds hx
  have hN_on : ∀ y ∈ U, particleFourFlow (R (y 0)) (Fc (y 0)) = flrwHomogeneousFourFlow n y :=
    fun y hy ↦ particleFourFlow_contravariantPullback (flrwScaleFactor_pos hC hy)
      (isIsotropicDist_bgkRelaxationSolution hF₀_iso (y 0))
  have hT_on : ∀ y ∈ U, energyMomentumTensor (R (y 0)) (Fc (y 0)) = flrwRadiationTensor R ε y :=
    fun y hy ↦ by
      obtain ⟨hFy_int, hFyv_int⟩ := bgkRelaxationSolution_integrable h_num h_eng (y 0)
      exact energyMomentumTensor_contravariantPullback (flrwScaleFactor_pos hC hy)
        (isIsotropicDist_bgkRelaxationSolution hF₀_iso (y 0)) hFy_int hFyv_int
  have hN_x : particleFourFlow (R (x 0)) (Fc (x 0)) = flrwHomogeneousFourFlow n x := hN_on x hx
  have hT_x : energyMomentumTensor (R (x 0)) (Fc (x 0)) = flrwRadiationTensor R ε x := hT_on x hx
  have hn_eq : n = fun t ↦ (R t)⁻¹ ^ 3 * ∫ v, F t v := by
    ext t; dsimp only [n]; rw [distDensity_def]
  have hN_ev : ∀ α : Fin 4, (fun y ↦ particleFourFlow (R (y 0)) (Fc (y 0)) α) =ᶠ[𝓝 x]
      fun y ↦ flrwHomogeneousFourFlow n y α := fun α ↦
    Filter.eventually_of_mem hU_nhds fun y hy ↦ congrArg (fun v ↦ v α) (hN_on y hy)
  have hT_ev : ∀ α β : Fin 4, (fun y ↦ energyMomentumTensor (R (y 0)) (Fc (y 0)) α β) =ᶠ[𝓝 x]
      fun y ↦ flrwRadiationTensor R ε y α β := fun α β ↦
    Filter.eventually_of_mem hU_nhds fun y hy ↦ congrFun (congrFun (hT_on y hy) α) β
  have hcons := bgkRelaxationSolution_flrwScaleFactor_conservation hC hx h_num h_eng
  dsimp only at hcons
  refine ⟨hN_x, hT_x, ?_, fun β ↦ ?_⟩
  · simp_rw [(hN_ev _).fderiv_eq, hN_x]
    rw [hn_eq]
    exact hcons.1
  · simp_rw [(hT_ev _ β).fderiv_eq, hT_x]
    exact Fin.cases hcons.2.1 hcons.2.2 β

/-! ### Explicit Non-Equilibrium Initial Data and Joint Non-Vacuity -/

/-- Verification that `bgkRelaxationSolution stat F₀` itself satisfies the local `L¹₁`-domination
condition used in the uniqueness theorems. -/
theorem bgkRelaxationSolution_domination {stat : RelativisticStatistics}
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h_num : (∫ v : EuclideanSpace ℝ (Fin 3), F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), globalEquilibrium stat v)
    (h_eng : (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * F₀ v) =
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * globalEquilibrium stat v) :
    ∀ t : ℝ, 0 ≤ t → ∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin 3) → ℝ,
      Integrable bound ∧ Integrable (fun v ↦ ‖v‖ * bound v) ∧
      ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ), ∀ v,
        |juttnerCollisionTarget stat (bgkRelaxationSolution stat F₀ τ) v -
          bgkRelaxationSolution stat F₀ τ v| ≤ bound v := by
  obtain ⟨hF₀_int, hF₀v_int⟩ := integrable_of_eq_moments h_num h_eng
  intro t _
  let b0 : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦
    Real.exp (-(t - 1)) * (|F₀ v| + globalEquilibrium stat v)
  refine ⟨1, zero_lt_one, b0, ?_, ?_, fun τ hτ v ↦ ?_⟩
  · exact (hF₀_int.abs.add (integrable_globalEquilibrium stat)).const_mul _
  · have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * b0 v) =
        fun v ↦ Real.exp (-(t - 1)) *
          (|‖v‖ * F₀ v| + ‖v‖ * globalEquilibrium stat v) := by
      ext v
      dsimp only [b0]
      rw [abs_mul, abs_norm]
      ring
    rw [heq]
    exact (hF₀v_int.abs.add (integrable_norm_mul_globalEquilibrium stat)).const_mul _
  · rw [juttnerCollisionTarget_bgkRelaxationSolution h_num h_eng τ,
      bgkRelaxationSolution_apply]
    have hdiff : globalEquilibrium stat v -
        (Real.exp (-τ) * F₀ v + (1 - Real.exp (-τ)) * globalEquilibrium stat v) =
        Real.exp (-τ) * (globalEquilibrium stat v - F₀ v) := by ring
    rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos (-τ))]
    have hexp_le : Real.exp (-τ) ≤ Real.exp (-(t - 1)) :=
      Real.exp_le_exp.mpr (by linarith [hτ.2.1])
    have habs : |globalEquilibrium stat v - F₀ v| ≤
        |F₀ v| + globalEquilibrium stat v := by
      have htri := abs_sub (globalEquilibrium stat v) (F₀ v)
      rw [abs_of_pos (globalEquilibrium_pos stat v)] at htri
      linarith
    exact mul_le_mul hexp_le habs (abs_nonneg _) (Real.exp_pos _).le

/-- Two-temperature radial exponential superposition
`c₁ exp(-2 ‖v‖) + c₂ exp(-‖v‖ / 2)` used to construct explicit non-equilibrium initial data
matching the zeroth and first moments of `J⁰`. -/
noncomputable def twoTempNonEqInit (c₁ c₂ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  c₁ * Real.exp (-‖v‖ / (1 / 2)) + c₂ * Real.exp (-‖v‖ / 2)

/-- Function-level definitional unfolding of `twoTempNonEqInit`. -/
theorem twoTempNonEqInit_def (c₁ c₂ : ℝ) :
    twoTempNonEqInit c₁ c₂ = fun v : EuclideanSpace ℝ (Fin 3) ↦
      c₁ * Real.exp (-‖v‖ / (1 / 2)) + c₂ * Real.exp (-‖v‖ / 2) := by rfl

/-- Pointwise evaluation of `twoTempNonEqInit`. -/
@[simp, grind =]
theorem twoTempNonEqInit_apply (c₁ c₂ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    twoTempNonEqInit c₁ c₂ v = c₁ * Real.exp (-‖v‖ / (1 / 2)) + c₂ * Real.exp (-‖v‖ / 2) := by
  rfl

private lemma isIsotropicDist_twoTempNonEqInit (c₁ c₂ : ℝ) :
    IsIsotropicDist (twoTempNonEqInit c₁ c₂) :=
  IsIsotropicDist.of_radial (fun r ↦ c₁ * Real.exp (-r / (1 / 2)) + c₂ * Real.exp (-r / 2))

private lemma differentiableAt_twoTempNonEqInit (c₁ c₂ : ℝ)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    DifferentiableAt ℝ (twoTempNonEqInit c₁ c₂) v := by
  have hnorm : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖) v :=
    (contDiffAt_norm ℝ hv).differentiableAt one_ne_zero
  have hfn : twoTempNonEqInit c₁ c₂ = fun w : EuclideanSpace ℝ (Fin 3) ↦
      c₁ * Real.exp ((-2 : ℝ) * ‖w‖) + c₂ * Real.exp (-(1 / 2 : ℝ) * ‖w‖) := by
    ext w
    rw [twoTempNonEqInit_apply, show -‖w‖ / (1 / 2 : ℝ) = (-2 : ℝ) * ‖w‖ by ring,
      show -‖w‖ / (2 : ℝ) = -(1 / 2 : ℝ) * ‖w‖ by ring]
  rw [hfn]
  exact ((hnorm.const_mul (-2 : ℝ)).exp.const_mul c₁).add
    ((hnorm.const_mul (-(1 / 2 : ℝ))).exp.const_mul c₂)

private lemma integral_twoTempNonEqInit (c₁ c₂ : ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin 3), twoTempNonEqInit c₁ c₂ v) =
      8 * Real.pi * (c₁ * (1 / 2 : ℝ) ^ 3 + c₂ * (2 : ℝ) ^ 3) := by
  have h1 := (integrable_exp_neg_norm_div (by norm_num : (0 : ℝ) < 1 / 2)).const_mul c₁
  have h2 := (integrable_exp_neg_norm_div (by norm_num : (0 : ℝ) < 2)).const_mul c₂
  change (∫ v, c₁ * Real.exp (-‖v‖ / (1 / 2)) + c₂ * Real.exp (-‖v‖ / 2)) = _
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_exp_neg_norm_div (by norm_num : (0 : ℝ) < 1 / 2),
    integral_exp_neg_norm_div (by norm_num : (0 : ℝ) < 2)]
  ring

private lemma integral_norm_mul_twoTempNonEqInit (c₁ c₂ : ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ * twoTempNonEqInit c₁ c₂ v) =
      24 * Real.pi * (c₁ * (1 / 2 : ℝ) ^ 4 + c₂ * (2 : ℝ) ^ 4) := by
  have h1 := (integrable_norm_mul_exp_neg_norm_div (by norm_num : (0 : ℝ) < 1 / 2)).const_mul c₁
  have h2 := (integrable_norm_mul_exp_neg_norm_div (by norm_num : (0 : ℝ) < 2)).const_mul c₂
  have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ * twoTempNonEqInit c₁ c₂ v) =
      fun v ↦ c₁ * (‖v‖ * Real.exp (-‖v‖ / (1 / 2))) +
        c₂ * (‖v‖ * Real.exp (-‖v‖ / 2)) := by
    ext v; rw [twoTempNonEqInit_apply]; ring
  rw [heq, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_norm_mul_exp_neg_norm_div (by norm_num : (0 : ℝ) < 1 / 2),
    integral_norm_mul_exp_neg_norm_div (by norm_num : (0 : ℝ) < 2)]
  ring

private lemma bgkRelaxationSolution_ne_of_ne {stat : RelativisticStatistics}
    {F₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hne : F₀ ≠ globalEquilibrium stat) (t : ℝ) :
    bgkRelaxationSolution stat F₀ t ≠ globalEquilibrium stat := by
  intro h
  apply hne
  ext v
  have hv := congrFun h v
  rw [bgkRelaxationSolution_apply] at hv
  have hmul : Real.exp (-t) * (F₀ v - globalEquilibrium stat v) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hexp | hdiff
  · exact absurd hexp (Real.exp_pos (-t)).ne'
  · exact sub_eq_zero.mp hdiff

private lemma maxwellJuttner_unit_eq_mbGlobal {R : ℝ} (hR : 0 < R) :
    maxwellJuttner 0 R⁻¹ R landauLifshitzVelocity = globalEquilibrium .maxwellBoltzmann := by
  ext v
  rw [maxwellJuttner_landauLifshitz hR.ne', globalEquilibrium_maxwellBoltzmann,
    mbGlobalEquilibrium_apply]
  congr 1
  field_simp [hR.ne']
  ring

private lemma boseJuttner_unit_eq_boseGlobal {R : ℝ} (hR : 0 < R) :
    boseJuttner (-R⁻¹) R⁻¹ R landauLifshitzVelocity = globalEquilibrium .boseEinstein := by
  ext v
  rw [boseJuttner_landauLifshitz hR.ne', globalEquilibrium_boseEinstein,
    boseGlobalEquilibrium_eq_boseProfile, boseProfile_apply, boseProfile_apply]
  have hc1 : -(-R⁻¹) / R⁻¹ = (1 : ℝ) := by field_simp [hR.ne']
  have hγ1 : (R * R⁻¹)⁻¹ = (1 : ℝ) := by rw [mul_inv_cancel₀ hR.ne', inv_one]
  rw [hc1, hγ1, one_mul]

/-- Explicit Maxwell–Boltzmann non-equilibrium initial datum
`(16/3) exp(-2‖v‖) + (1/24) exp(-‖v‖/2)` matching the zeroth (`8π`) and first (`24π`) moments of
`mbGlobalEquilibrium`. -/
noncomputable def mbNonEqInit (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  twoTempNonEqInit (16 / 3) (1 / 24) v

/-- Function-level definitional unfolding of `mbNonEqInit`. -/
theorem mbNonEqInit_def : mbNonEqInit = twoTempNonEqInit (16 / 3) (1 / 24) := by rfl

/-- Pointwise evaluation of `mbNonEqInit`. -/
@[simp, grind =]
theorem mbNonEqInit_apply (v : EuclideanSpace ℝ (Fin 3)) :
    mbNonEqInit v = twoTempNonEqInit (16 / 3) (1 / 24) v := by rfl

/-- Joint non-vacuity witness for the Maxwell–Boltzmann Cauchy problem: `mbNonEqInit` is strictly
positive, isotropic, differentiable away from `0`, satisfies `\eqref{initial}`, differs strictly
from `mbGlobalEquilibrium` for all `t`, and instantiates every hypothesis of
`bgkRelaxationSolution_solves_cauchy`, `bgkRelaxationSolution_domination`,
`relativisticBGK_maxwellBoltzmann_unique`, `relativisticBGK_maxwellBoltzmann_juttner_unique`,
`bgkRelaxationSolution_unique_juttner_frame`, and `bgkRelaxationSolution_solves_contravariant_flrw`.
-/
theorem mbNonEqInit_witness :
    let F := bgkRelaxationSolution .maxwellBoltzmann mbNonEqInit
    (∀ v, 0 < mbNonEqInit v) ∧
      IsIsotropicDist mbNonEqInit ∧
      (∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → DifferentiableAt ℝ mbNonEqInit v) ∧
      (∫ v, mbNonEqInit v) = (∫ v, globalEquilibrium .maxwellBoltzmann v) ∧
      (∫ v, ‖v‖ * mbNonEqInit v) = (∫ v, ‖v‖ * globalEquilibrium .maxwellBoltzmann v) ∧
      mbNonEqInit ≠ mbGlobalEquilibrium ∧
      (∀ t : ℝ, F t ≠ mbGlobalEquilibrium) ∧
      (F 0 = mbNonEqInit ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ F t v) ∧
        (∀ t : ℝ, Integrable (F t) ∧ Integrable (fun v ↦ ‖v‖ * F t v)) ∧
        (∀ t : ℝ, ∀ v : EuclideanSpace ℝ (Fin 3),
          HasDerivAt (fun s ↦ F s v)
            (juttnerCollisionTarget .maxwellBoltzmann (F t) v - F t v) t) ∧
        (∀ t : ℝ, 0 ≤ t → ∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin 3) → ℝ,
          Integrable bound ∧ Integrable (fun v ↦ ‖v‖ * bound v) ∧
          ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ), ∀ v,
            |juttnerCollisionTarget .maxwellBoltzmann (F τ) v - F τ v| ≤ bound v)) ∧
      (∀ R : ℝ, 0 < R →
        let U_E : ℝ → EuclideanSpace ℝ (Fin 4) := fun _ ↦ landauLifshitzVelocity
        let μ : ℝ → ℝ := fun _ ↦ 0
        let T_E : ℝ → ℝ := fun _ ↦ R⁻¹
        (∀ t : ℝ, SatisfiesCovariantCancellation R
          (juttnerCollisionTarget .maxwellBoltzmann (F t)) (F t)) ∧
        (∀ t : ℝ, ∃! q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ,
          flrwMetric (fun _ ↦ R) 0 q.1 q.1 = -1 ∧ 0 < q.1 0 ∧ 0 < q.2.2 ∧
            SatisfiesCovariantCancellation R (maxwellJuttner q.2.1 q.2.2 R q.1) (F t)) ∧
        (∀ t : ℝ, 0 ≤ t →
          flrwMetric (fun _ ↦ R) 0 (U_E t) (U_E t) = -1 ∧
            0 < U_E t 0 ∧
            0 < T_E t ∧
            SatisfiesCovariantCancellation R (maxwellJuttner (μ t) (T_E t) R (U_E t)) (F t) ∧
            (∀ v, HasDerivWithinAt (fun x ↦ F x v)
              (maxwellJuttner (μ t) (T_E t) R (U_E t) v - F t v) (Set.Ici 0) t) ∧
            (∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin 3) → ℝ,
              Integrable bound ∧ Integrable (fun v ↦ ‖v‖ * bound v) ∧
              ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ), ∀ v,
                |maxwellJuttner (μ τ) (T_E τ) R (U_E τ) v - F τ v| ≤ bound v))) ∧
      (∀ (R : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) (p : EuclideanSpace ℝ (Fin 3)),
        0 < R (x 0) → p ≠ 0 → DifferentiableAt ℝ mbNonEqInit (R (x 0) ^ 2 • p)) := by
  intro F
  have hpos : ∀ v, 0 < mbNonEqInit v := fun v ↦ by
    rw [mbNonEqInit_apply, twoTempNonEqInit_apply]
    positivity
  have hiso : IsIsotropicDist mbNonEqInit := isIsotropicDist_twoTempNonEqInit _ _
  have hdiff : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → DifferentiableAt ℝ mbNonEqInit v :=
    fun _ hv ↦ differentiableAt_twoTempNonEqInit _ _ hv
  have hnum : (∫ v, mbNonEqInit v) = ∫ v, globalEquilibrium .maxwellBoltzmann v := by
    rw [show (∫ v, mbNonEqInit v) = ∫ v, twoTempNonEqInit (16 / 3) (1 / 24) v from rfl,
      integral_twoTempNonEqInit, globalEquilibrium_maxwellBoltzmann_eq, ← distDensity_def,
      distDensity_mbGlobalEquilibrium]
    ring
  have heng : (∫ v, ‖v‖ * mbNonEqInit v) =
      ∫ v, ‖v‖ * globalEquilibrium .maxwellBoltzmann v := by
    rw [show (∫ v, ‖v‖ * mbNonEqInit v) =
        ∫ v, ‖v‖ * twoTempNonEqInit (16 / 3) (1 / 24) v from rfl,
      integral_norm_mul_twoTempNonEqInit, globalEquilibrium_maxwellBoltzmann_eq,
      integral_norm_mul_mbGlobalEquilibrium]
    ring
  have hne : mbNonEqInit ≠ mbGlobalEquilibrium := by
    intro h
    have h0 := congrFun h 0
    simp [mbNonEqInit_apply, twoTempNonEqInit_apply, mbGlobalEquilibrium_apply] at h0
    norm_num at h0
  have hne_all : ∀ t : ℝ, F t ≠ mbGlobalEquilibrium :=
    fun t ↦ bgkRelaxationSolution_ne_of_ne hne t
  have hsol := bgkRelaxationSolution_solves_cauchy (fun v ↦ (hpos v).le) hnum heng
  have hdom := bgkRelaxationSolution_domination hnum heng
  refine ⟨hpos, hiso, hdiff, hnum, heng, hne, hne_all,
    ⟨hsol.1, hsol.2.1, fun t ↦ bgkRelaxationSolution_integrable hnum heng t, hsol.2.2, hdom⟩,
    fun R hR ↦ ?_, fun R x p hR hp ↦ hdiff _ (smul_ne_zero (pow_ne_zero 2 hR.ne') hp)⟩
  dsimp only
  have hJ_eq : maxwellJuttner 0 R⁻¹ R landauLifshitzVelocity =
      globalEquilibrium .maxwellBoltzmann := maxwellJuttner_unit_eq_mbGlobal hR
  refine ⟨fun t ↦ bgkRelaxationSolution_cancellation hR hiso hnum heng t,
    fun t ↦ (bgkRelaxationSolution_unique_juttner_frame hR hiso hnum heng t).1,
    fun t ht ↦ ⟨flrwMetric_landauLifshitzVelocity (fun _ ↦ R) 0,
      by simp, inv_pos.mpr hR, ?_, fun v ↦ ?_, ?_⟩⟩
  · rw [hJ_eq, ← juttnerCollisionTarget_bgkRelaxationSolution hnum heng t]
    exact bgkRelaxationSolution_cancellation hR hiso hnum heng t
  · rw [hJ_eq, ← juttnerCollisionTarget_bgkRelaxationSolution hnum heng t]
    exact (hsol.2.2 t v).hasDerivWithinAt
  · obtain ⟨δ, hδ, bound, hb0, hb1, hbd⟩ := hdom t ht
    refine ⟨δ, hδ, bound, hb0, hb1, fun τ hτ v ↦ ?_⟩
    rw [hJ_eq, ← juttnerCollisionTarget_bgkRelaxationSolution hnum heng τ]
    exact hbd τ hτ v

/-- Explicit Bose–Einstein non-equilibrium initial datum matching the zeroth and first moments of
`boseGlobalEquilibrium`. -/
noncomputable def boseNonEqInit (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  twoTempNonEqInit ((16 / 3) * (2 * boseExpSeries 3 1 - boseExpSeries 4 1))
    ((2 * boseExpSeries 4 1 - boseExpSeries 3 1) / 24) v

/-- Function-level definitional unfolding of `boseNonEqInit`. -/
theorem boseNonEqInit_def :
    boseNonEqInit =
      twoTempNonEqInit ((16 / 3) * (2 * boseExpSeries 3 1 - boseExpSeries 4 1))
        ((2 * boseExpSeries 4 1 - boseExpSeries 3 1) / 24) := by rfl

/-- Pointwise evaluation of `boseNonEqInit`. -/
@[simp, grind =]
theorem boseNonEqInit_apply (v : EuclideanSpace ℝ (Fin 3)) :
    boseNonEqInit v = twoTempNonEqInit ((16 / 3) * (2 * boseExpSeries 3 1 - boseExpSeries 4 1))
      ((2 * boseExpSeries 4 1 - boseExpSeries 3 1) / 24) v := by rfl

private lemma boseExpSeries_one_bounds :
    Real.exp (-1) < boseExpSeries 4 1 ∧
      boseExpSeries 4 1 < boseExpSeries 3 1 ∧
      boseExpSeries 3 1 < 2 * Real.exp (-1) := by
  have hs4 := summable_boseExpSeries_term 4 zero_lt_one
  have hs3 := summable_boseExpSeries_term 3 zero_lt_one
  have h4_gt : Real.exp (-1) < boseExpSeries 4 1 := by
    have hsum_le : ∑ k ∈ Finset.range 2,
        Real.exp (-1 * (k + 1 : ℝ)) / ((k + 1 : ℝ) ^ 4) ≤ boseExpSeries 4 1 := by
      rw [boseExpSeries_def]
      exact hs4.sum_le_tsum (Finset.range 2) fun k _ ↦ by positivity
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum_le
    have h0 : Real.exp (-1 * ((0 : ℕ) + 1 : ℝ)) / (((0 : ℕ) + 1 : ℝ) ^ 4) = Real.exp (-1) := by
      simp
    have h1 : 0 < Real.exp (-1 * ((1 : ℕ) + 1 : ℝ)) / (((1 : ℕ) + 1 : ℝ) ^ 4) := by positivity
    linarith
  have h4_lt_3 : boseExpSeries 4 1 < boseExpSeries 3 1 := by
    have hsub_pos : 0 < ∑' k : ℕ,
        (Real.exp (-1 * (k + 1 : ℝ)) / ((k + 1 : ℝ) ^ 3) -
          Real.exp (-1 * (k + 1 : ℝ)) / ((k + 1 : ℝ) ^ 4)) := by
      refine (hs3.sub hs4).tsum_pos (fun k ↦ ?_) 1 ?_
      · have hle : (k + 1 : ℝ) ^ 3 ≤ (k + 1 : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num : 3 ≤ 4)
        exact sub_nonneg.mpr (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hle)
      · have he : 0 < Real.exp (-(2 : ℝ)) := Real.exp_pos _
        norm_num
        linarith
    rw [hs3.tsum_sub hs4, ← boseExpSeries_def, ← boseExpSeries_def] at hsub_pos
    linarith
  have h3_lt : boseExpSeries 3 1 < 2 * Real.exp (-1) := by
    have hexp_lt : Real.exp (-1) < 1 / 2 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      rw [Real.exp_neg, ← one_div]
      exact one_div_lt_one_div_of_lt zero_lt_two h2
    let g : ℕ → ℝ := fun k ↦ Real.exp (-1) * (1 / 2 : ℝ) ^ k
    have hg_sum : Summable g :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (Real.exp (-1))
    have hg_val : ∑' k : ℕ, g k = 2 * Real.exp (-1) := by
      dsimp only [g]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num; ring
    have hdiff_pos : 0 < ∑' k : ℕ,
        (g k - Real.exp (-1 * (k + 1 : ℝ)) / ((k + 1 : ℝ) ^ 3)) := by
      refine (hg_sum.sub hs3).tsum_pos (fun k ↦ ?_) 1 ?_
      · have hexp_pow : Real.exp (-1 * (k + 1 : ℝ)) = Real.exp (-1) * (Real.exp (-1)) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; ring
        have hpow_le : (Real.exp (-1)) ^ k ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ (Real.exp_pos _).le hexp_lt.le k
        have h1_le : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 3 :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hterm : Real.exp (-1 * (k + 1 : ℝ)) / ((k + 1 : ℝ) ^ 3) ≤ g k := by
          rw [hexp_pow]
          exact (div_le_self (by positivity) h1_le).trans
            (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
        exact sub_nonneg.mpr hterm
      · dsimp only [g]
        norm_num
        have hexp2 : Real.exp (-(2 : ℝ)) = Real.exp (-1) * Real.exp (-1) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp2]
        nlinarith [Real.exp_pos (-1)]
    rw [hg_sum.tsum_sub hs3, hg_val, ← boseExpSeries_def] at hdiff_pos
    linarith
  exact ⟨h4_gt, h4_lt_3, h3_lt⟩

/-- Joint non-vacuity witness for the Bose–Einstein Cauchy problem and iteration scheme
``: `boseNonEqInit` is strictly positive, isotropic, differentiable away from `0`,
satisfies `\eqref{initial}`, differs strictly from `boseGlobalEquilibrium` for all `t`, and
instantiates every hypothesis of `bgkRelaxationSolution_solves_cauchy`,
`bgkRelaxationSolution_solves_boseEinstein_coupled`, `boseIteration_solves_scheme`,
`boseIteration_eq`, `bgkRelaxationSolution_domination`, `relativisticBGK_boseEinstein_unique`,
`relativisticBGK_boseEinstein_coupled_unique`, `relativisticBGK_boseEinstein_juttner_unique`,
`bgkRelaxationSolution_unique_juttner_frame`, and `bgkRelaxationSolution_solves_contravariant_flrw`.
-/
theorem boseNonEqInit_witness :
    let F := bgkRelaxationSolution .boseEinstein boseNonEqInit
    let Fseq := boseIteration boseNonEqInit
    let c1 : ℝ → ℝ := fun _ ↦ 1
    let cn : ℕ → ℝ → ℝ := fun _ _ ↦ 1
    (∀ v, 0 < boseNonEqInit v) ∧
      IsIsotropicDist boseNonEqInit ∧
      (∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → DifferentiableAt ℝ boseNonEqInit v) ∧
      (∫ v, boseNonEqInit v) = (∫ v, globalEquilibrium .boseEinstein v) ∧
      (∫ v, ‖v‖ * boseNonEqInit v) = (∫ v, ‖v‖ * globalEquilibrium .boseEinstein v) ∧
      boseNonEqInit ≠ boseGlobalEquilibrium ∧
      (∀ t : ℝ, F t ≠ boseGlobalEquilibrium) ∧
      (F 0 = boseNonEqInit ∧
        (∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin 3), 0 ≤ F t v) ∧
        (∀ t : ℝ, Integrable (F t) ∧ Integrable (fun v ↦ ‖v‖ * F t v)) ∧
        (∀ t : ℝ, ∀ v : EuclideanSpace ℝ (Fin 3),
          HasDerivAt (fun s ↦ F s v)
            (juttnerCollisionTarget .boseEinstein (F t) v - F t v) t) ∧
        (∀ t : ℝ, 0 ≤ t → ∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin 3) → ℝ,
          Integrable bound ∧ Integrable (fun v ↦ ‖v‖ * bound v) ∧
          ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ), ∀ v,
            |juttnerCollisionTarget .boseEinstein (F τ) v - F τ v| ≤ bound v)) ∧
      ((∀ t : ℝ, 0 < c1 t) ∧
        (∀ t : ℝ, BoseParamEqs (c1 t) (c1 t) (distDensity (F t)) (distTemp (F t))) ∧
        (∀ t : ℝ, ∀ v : EuclideanSpace ℝ (Fin 3),
          HasDerivAt (fun s ↦ F s v) (boseProfile (c1 t) (c1 t) v - F t v) t) ∧
        (∀ t : ℝ, 0 ≤ t → ∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin 3) → ℝ,
          Integrable bound ∧ Integrable (fun v ↦ ‖v‖ * bound v) ∧
          ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ), ∀ v,
            |boseProfile (c1 τ) (c1 τ) v - F τ v| ≤ bound v)) ∧
      ((∀ t : ℝ, 0 ≤ t → Fseq 0 t = boseNonEqInit) ∧
        (∀ n : ℕ, Fseq (n + 1) 0 = boseNonEqInit) ∧
        (∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → 0 < cn n t) ∧
        (∀ n : ℕ, ∀ t : ℝ, 0 ≤ t →
          BoseParamEqs (cn n t) (cn n t) (distDensity (Fseq n t)) (distTemp (Fseq n t))) ∧
        (∀ n : ℕ, ∀ t : ℝ, 0 ≤ t → ∀ v : EuclideanSpace ℝ (Fin 3),
          0 ≤ Fseq (n + 1) t v ∧
            Fseq (n + 1) 0 v = boseNonEqInit v ∧
            HasDerivAt (fun s ↦ Fseq (n + 1) s v)
              (boseProfile (cn n t) (cn n t) v - Fseq (n + 1) t v) t)) ∧
      (∀ R : ℝ, 0 < R →
        let U_E : ℝ → EuclideanSpace ℝ (Fin 4) := fun _ ↦ landauLifshitzVelocity
        let μ : ℝ → ℝ := fun _ ↦ -R⁻¹
        let T_E : ℝ → ℝ := fun _ ↦ R⁻¹
        (∀ t : ℝ, SatisfiesCovariantCancellation R
          (juttnerCollisionTarget .boseEinstein (F t)) (F t)) ∧
        (∀ t : ℝ, ∃! q : EuclideanSpace ℝ (Fin 4) × ℝ × ℝ,
          flrwMetric (fun _ ↦ R) 0 q.1 q.1 = -1 ∧ 0 < q.1 0 ∧ q.2.1 < 0 ∧ 0 < q.2.2 ∧
            SatisfiesCovariantCancellation R (boseJuttner q.2.1 q.2.2 R q.1) (F t)) ∧
        (∀ t : ℝ, 0 ≤ t →
          flrwMetric (fun _ ↦ R) 0 (U_E t) (U_E t) = -1 ∧
            0 < U_E t 0 ∧
            μ t < 0 ∧
            0 < T_E t ∧
            SatisfiesCovariantCancellation R (boseJuttner (μ t) (T_E t) R (U_E t)) (F t) ∧
            (∀ v, HasDerivWithinAt (fun x ↦ F x v)
              (boseJuttner (μ t) (T_E t) R (U_E t) v - F t v) (Set.Ici 0) t) ∧
            (∃ δ > 0, ∃ bound : EuclideanSpace ℝ (Fin 3) → ℝ,
              Integrable bound ∧ Integrable (fun v ↦ ‖v‖ * bound v) ∧
              ∀ τ ∈ Set.Ici (0 : ℝ) ∩ Set.Ioo (t - δ) (t + δ), ∀ v,
                |boseJuttner (μ τ) (T_E τ) R (U_E τ) v - F τ v| ≤ bound v))) ∧
      (∀ (R : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 4)) (p : EuclideanSpace ℝ (Fin 3)),
        0 < R (x 0) → p ≠ 0 → DifferentiableAt ℝ boseNonEqInit (R (x 0) ^ 2 • p)) := by
  intro F Fseq c1 cn
  obtain ⟨h4_gt, h4_lt_3, h3_lt⟩ := boseExpSeries_one_bounds
  have hc1_pos : 0 < (16 / 3 : ℝ) * (2 * boseExpSeries 3 1 - boseExpSeries 4 1) := by linarith
  have hc2_pos : 0 < (2 * boseExpSeries 4 1 - boseExpSeries 3 1) / 24 := by linarith
  have hpos : ∀ v, 0 < boseNonEqInit v := fun v ↦ by
    rw [boseNonEqInit_apply, twoTempNonEqInit_apply]
    exact add_pos (mul_pos hc1_pos (Real.exp_pos _)) (mul_pos hc2_pos (Real.exp_pos _))
  have hiso : IsIsotropicDist boseNonEqInit := isIsotropicDist_twoTempNonEqInit _ _
  have hdiff : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → DifferentiableAt ℝ boseNonEqInit v :=
    fun _ hv ↦ differentiableAt_twoTempNonEqInit _ _ hv
  have hnum_bose : (∫ v, boseNonEqInit v) = ∫ v, boseGlobalEquilibrium v := by
    rw [show (∫ v, boseNonEqInit v) = ∫ v, twoTempNonEqInit _ _ v from rfl,
      integral_twoTempNonEqInit, ← distDensity_def, distDensity_boseGlobalEquilibrium,
      boseDensityIntegral_eq_series zero_lt_one]
    ring
  have heng_bose : (∫ v, ‖v‖ * boseNonEqInit v) = ∫ v, ‖v‖ * boseGlobalEquilibrium v := by
    rw [show (∫ v, ‖v‖ * boseNonEqInit v) = ∫ v, ‖v‖ * twoTempNonEqInit _ _ v from rfl,
      integral_norm_mul_twoTempNonEqInit, integral_norm_mul_boseGlobalEquilibrium,
      boseEnergyIntegral_eq_series zero_lt_one]
    ring
  have hnum : (∫ v, boseNonEqInit v) = ∫ v, globalEquilibrium .boseEinstein v := by
    simpa [globalEquilibrium_boseEinstein_eq] using hnum_bose
  have heng : (∫ v, ‖v‖ * boseNonEqInit v) = ∫ v, ‖v‖ * globalEquilibrium .boseEinstein v := by
    simpa [globalEquilibrium_boseEinstein_eq] using heng_bose
  have hne : boseNonEqInit ≠ boseGlobalEquilibrium := by
    intro h
    have h0 := congrFun h 0
    have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have h_half : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      have h_add := Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)
      linarith
    have heinv : (1 / 4 : ℝ) < Real.exp (-1) := by
      have hsq : Real.exp (-1) = Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsq]
      nlinarith
    have hc1_gt1 : 1 < (16 / 3 : ℝ) * (2 * boseExpSeries 3 1 - boseExpSeries 4 1) := by
      linarith
    have hJ0_lt1 : boseGlobalEquilibrium 0 < 1 := by
      rw [boseGlobalEquilibrium_apply, norm_zero, add_zero, one_div]
      exact inv_lt_one_of_one_lt₀ (by linarith)
    have hval0 : 1 < boseNonEqInit 0 := by
      rw [boseNonEqInit_apply, twoTempNonEqInit_apply, norm_zero]
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
      linarith
    linarith
  have hne_all : ∀ t : ℝ, F t ≠ boseGlobalEquilibrium :=
    fun t ↦ bgkRelaxationSolution_ne_of_ne hne t
  have hsol := bgkRelaxationSolution_solves_cauchy (fun v ↦ (hpos v).le) hnum heng
  have hdom := bgkRelaxationSolution_domination hnum heng
  have hcoup := bgkRelaxationSolution_solves_boseEinstein_coupled (fun v ↦ (hpos v).le) hnum heng
  have hiter := boseIteration_solves_scheme (fun v ↦ (hpos v).le) hnum_bose heng_bose
  have hprof1 : boseProfile 1 1 = globalEquilibrium .boseEinstein := by
    rw [globalEquilibrium_boseEinstein_eq, boseGlobalEquilibrium_eq_boseProfile]
  refine ⟨hpos, hiso, hdiff, hnum, heng, hne, hne_all,
    ⟨hsol.1, hsol.2.1, fun t ↦ bgkRelaxationSolution_integrable hnum heng t, hsol.2.2, hdom⟩,
    ⟨fun _ ↦ zero_lt_one, hcoup.2.2.2.1, hcoup.2.2.2.2, fun t ht ↦ ?_⟩,
    ⟨fun _ _ ↦ rfl, fun n ↦ by simp [Fseq], fun _ _ _ ↦ zero_lt_one,
      fun n t ht ↦ (hiter n t ht).1, fun n t ht ↦ (hiter n t ht).2⟩,
    fun R hR ↦ ?_, fun R x p hR hp ↦ hdiff _ (smul_ne_zero (pow_ne_zero 2 hR.ne') hp)⟩
  · obtain ⟨δ, hδ, bound, hb0, hb1, hbd⟩ := hdom t ht
    refine ⟨δ, hδ, bound, hb0, hb1, fun τ hτ v ↦ ?_⟩
    dsimp only [c1]
    rw [hprof1, ← juttnerCollisionTarget_bgkRelaxationSolution hnum heng τ]
    exact hbd τ hτ v
  · dsimp only
    have hJ_eq : boseJuttner (-R⁻¹) R⁻¹ R landauLifshitzVelocity =
        globalEquilibrium .boseEinstein := boseJuttner_unit_eq_boseGlobal hR
    refine ⟨fun t ↦ bgkRelaxationSolution_cancellation hR hiso hnum heng t,
      fun t ↦ (bgkRelaxationSolution_unique_juttner_frame hR hiso hnum heng t).1,
      fun t ht ↦ ⟨flrwMetric_landauLifshitzVelocity (fun _ ↦ R) 0,
        by simp, neg_lt_zero.mpr (inv_pos.mpr hR), inv_pos.mpr hR, ?_, fun v ↦ ?_, ?_⟩⟩
    · rw [hJ_eq, ← juttnerCollisionTarget_bgkRelaxationSolution hnum heng t]
      exact bgkRelaxationSolution_cancellation hR hiso hnum heng t
    · rw [hJ_eq, ← juttnerCollisionTarget_bgkRelaxationSolution hnum heng t]
      exact (hsol.2.2 t v).hasDerivWithinAt
    · obtain ⟨δ, hδ, bound, hb0, hb1, hbd⟩ := hdom t ht
      refine ⟨δ, hδ, bound, hb0, hb1, fun τ hτ v ↦ ?_⟩
      rw [hJ_eq, ← juttnerCollisionTarget_bgkRelaxationSolution hnum heng τ]
      exact hbd τ hτ v

end Papers.arxiv_2104_13405

end

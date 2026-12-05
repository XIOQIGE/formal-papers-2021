module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andronikos Paliathanasis, "Periodic solutions from Lie symmetries for the generalized Chen-Lee-Liu
equation", arXiv:2109.02060 (v1), https://arxiv.org/abs/2109.02060. Original paper copyright (c)
2021 Andronikos Paliathanasis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2109_02060.Equations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Scaling-Galilean Similarity Reduction (`X_3`) for the Madelung gCLL System

Formalizes Subsection 2.1.4 (lines 449–479) of Paliathanasis (`arXiv:2109.02060v1`):
- Similarity variable `σ(t, x) = x / √t + √t / δ` and group invariance of `scalingAnsatzRho`,
  `scalingAnsatzU` under `scaleTime`/`scaleSpace`/`scaleRho`/`scaleU`.
- Exact scaling-Galilean reduced ODE `(gc1)` (`scalingReducedODEResidual`), PDE-to-ODE reduction
  (`isMadelungSolution_scaling_of_ode`), domain/residual non-vacuity witnesses, and explicit
  discrepancy witnesses for line 463 and Eq. `(gc1)` (`paper_gc1_scaling_reduction_discrepancy`).

## Main declarations

- `scalingSimVar`, `scalingAnsatzRho`, `scalingAnsatzU`, `scalingSimVar_scale`,
  `scaleRho_scalingAnsatzRho`, `scaleU_scalingAnsatzU`.
- `scalingReducedODEResidual`, `scalingSimVar_domain_nonempty`,
  `scalingReducedODEResidual_nonempty`, `paper_gc1_scaling_reduction_discrepancy`,
  `isMadelungSolution_scaling_of_ode`.

## Source correspondence

Corresponds to Subsection 2.1.4 (`\eqref{gc1}`, lines 449–479) of
`draftCCL.tex` (`arXiv:2109.02060v1`).

## Formalization Notes

In `draftCCL.tex` (`arXiv:2109.02060v1`):
- Line 463 prints `2 R U - σ R + δ R^2 = c_1` instead of `(2 U - σ) R^2 + δ R^4 = c_1`, and Eq.
  `(gc1)` (lines 472–476) prints `-2 (1 + α δ) R^3 - c_1^2 / R^3` and `C_2 = c_2 / 2 - δ c_1`
  instead of `-δ σ R^3 - c_1^2 / (4 R^3)` and `C_2 = 2 c_2 - (1 / 2) δ c_1`
  (`paper_gc1_scaling_reduction_discrepancy`).
-/

namespace Papers.arxiv_2109_02060

public section

/-! ### Private derivative helpers -/

private lemma hasDerivAt_sq_real' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y) ^ 2) (2 * f x * f') x :=
  (hf.pow 2).congr_deriv (by norm_num [Nat.cast_ofNat])

private lemma hasDerivAt_pow_real' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (n : ℕ) :
    HasDerivAt (fun y ↦ (f y) ^ n) ((n : ℝ) * (f x) ^ (n - 1) * f') x :=
  (hf.pow n).congr_deriv (by ring)

private lemma hasDerivAt_inv_sq_real' {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hfx : f x ≠ 0) :
    HasDerivAt (fun y ↦ 1 / (f y) ^ 2) (-2 * f' / (f x) ^ 3) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_sq_real' hf) (pow_ne_zero 2 hfx)
  exact h.congr_deriv (by field_simp [hfx]; ring)

/-! ### Subsection 2.1.4: Scaling-Galilean ansatz and reduction (`X_3`) -/

/-- Similarity variable `σ(t, x) = x / √t + √t / δ` invariant under the `X_3` scaling-Galilean
transformation (`t > 0`, `δ ≠ 0`). -/
noncomputable def scalingSimVar (δ t x : ℝ) : ℝ :=
  x / Real.sqrt t + Real.sqrt t / δ

lemma scalingSimVar_def (δ t x : ℝ) :
    scalingSimVar δ t x = x / Real.sqrt t + Real.sqrt t / δ := by rfl

@[simp] lemma scalingSimVar_apply (δ t x : ℝ) :
    scalingSimVar δ t x = x / Real.sqrt t + Real.sqrt t / δ := by rfl

/-- Scaling-Galilean similarity ansatz for density: `ρ(t, x) = (1 / √t) R(σ(t, x))^2`. -/
noncomputable def scalingAnsatzRho (δ : ℝ) (R : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 / Real.sqrt t) * (R (scalingSimVar δ t x)) ^ 2

lemma scalingAnsatzRho_def (δ : ℝ) (R : ℝ → ℝ) (t x : ℝ) :
    scalingAnsatzRho δ R t x = (1 / Real.sqrt t) * (R (scalingSimVar δ t x)) ^ 2 := by rfl

@[simp] lemma scalingAnsatzRho_apply (δ : ℝ) (R : ℝ → ℝ) (t x : ℝ) :
    scalingAnsatzRho δ R t x = (1 / Real.sqrt t) * (R (scalingSimVar δ t x)) ^ 2 := by rfl

/-- Scaling-Galilean similarity ansatz for velocity:
`u(t, x) = -1 / δ + (1 / √t) U(σ(t, x))`. -/
noncomputable def scalingAnsatzU (δ : ℝ) (U : ℝ → ℝ) (t x : ℝ) : ℝ :=
  -1 / δ + (1 / Real.sqrt t) * U (scalingSimVar δ t x)

lemma scalingAnsatzU_def (δ : ℝ) (U : ℝ → ℝ) (t x : ℝ) :
    scalingAnsatzU δ U t x = -1 / δ + (1 / Real.sqrt t) * U (scalingSimVar δ t x) := by rfl

@[simp] lemma scalingAnsatzU_apply (δ : ℝ) (U : ℝ → ℝ) (t x : ℝ) :
    scalingAnsatzU δ U t x = -1 / δ + (1 / Real.sqrt t) * U (scalingSimVar δ t x) := by rfl

/-- Invariance of the similarity variable `σ(t, x)` under
`(t, x) ↦ (scaleTime l t, scaleSpace δ l t x)` for `l > 0` and `t > 0`. -/
theorem scalingSimVar_scale {δ l t x : ℝ} (hδ : δ ≠ 0) (hl : 0 < l) (ht : 0 < t) :
    scalingSimVar δ (scaleTime l t) (scaleSpace δ l t x) = scalingSimVar δ t x := by
  rw [scalingSimVar_def, scalingSimVar_def, scaleTime_def, scaleSpace_def]
  have hsqrt : Real.sqrt (l ^ 2 * t) = l * Real.sqrt t := by
    rw [Real.sqrt_mul (sq_nonneg l) t, Real.sqrt_sq hl.le]
  have hs_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hl_ne : l ≠ 0 := hl.ne'
  rw [hsqrt]
  field_simp [hδ, hl_ne, hs_ne]
  rw [Real.sq_sqrt ht.le]; ring

/-- Exact invariance of `scalingAnsatzRho δ R` under `scaleRho δ l` (`l > 0`, `t > 0`, `δ ≠ 0`). -/
theorem scaleRho_scalingAnsatzRho {δ l t x : ℝ} (hδ : δ ≠ 0) (hl : 0 < l) (ht : 0 < t)
    (R : ℝ → ℝ) :
    scaleRho δ l (scalingAnsatzRho δ R) t x = scalingAnsatzRho δ R t x := by
  rw [scaleRho_def, scalingAnsatzRho_def, scalingAnsatzRho_def, scalingSimVar_scale hδ hl ht,
    scaleTime_def, Real.sqrt_mul (sq_nonneg l) t, Real.sqrt_sq hl.le]
  have hs_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hl_ne : l ≠ 0 := hl.ne'
  field_simp [hl_ne, hs_ne]

/-- Exact invariance of `scalingAnsatzU δ U` under `scaleU δ l` (`l > 0`, `t > 0`, `δ ≠ 0`). -/
theorem scaleU_scalingAnsatzU {δ l t x : ℝ} (hδ : δ ≠ 0) (hl : 0 < l) (ht : 0 < t)
    (U : ℝ → ℝ) :
    scaleU δ l (scalingAnsatzU δ U) t x = scalingAnsatzU δ U t x := by
  rw [scaleU_def, scalingAnsatzU_def, scalingAnsatzU_def, scalingSimVar_scale hδ hl ht,
    scaleTime_def, Real.sqrt_mul (sq_nonneg l) t, Real.sqrt_sq hl.le]
  have hs_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hl_ne : l ≠ 0 := hl.ne'
  field_simp [hδ, hl_ne, hs_ne]; ring

/-- Residual of the exact scaling-Galilean (`X_3`) reduced second-order ODE:
`R_{σσ} + (3/4) δ^2 R^5 - δ σ R^3 + (C_2 + σ^2 / 4) R - c_1^2 / (4 R^3)`. -/
noncomputable def scalingReducedODEResidual (δ C₂ c₁ σ R Rss : ℝ) : ℝ :=
  Rss + (3 / 4 : ℝ) * δ ^ 2 * R ^ 5 - δ * σ * R ^ 3 +
    (C₂ + σ ^ 2 / 4) * R - c₁ ^ 2 / (4 * R ^ 3)

lemma scalingReducedODEResidual_def (δ C₂ c₁ σ R Rss : ℝ) :
    scalingReducedODEResidual δ C₂ c₁ σ R Rss =
      Rss + (3 / 4 : ℝ) * δ ^ 2 * R ^ 5 - δ * σ * R ^ 3 +
        (C₂ + σ ^ 2 / 4) * R - c₁ ^ 2 / (4 * R ^ 3) := by rfl

@[simp] lemma scalingReducedODEResidual_apply (δ C₂ c₁ σ R Rss : ℝ) :
    scalingReducedODEResidual δ C₂ c₁ σ R Rss =
      Rss + (3 / 4 : ℝ) * δ ^ 2 * R ^ 5 - δ * σ * R ^ 3 +
        (C₂ + σ ^ 2 / 4) * R - c₁ ^ 2 / (4 * R ^ 3) := by rfl

/-- Domain nonemptiness for the scaling-Galilean reduction: whenever `J : Set ℝ` is nonempty, the
pulled-back space-time domain `{p | 0 < p.1 ∧ scalingSimVar δ p.1 p.2 ∈ J}` is nonempty. -/
theorem scalingSimVar_domain_nonempty (δ : ℝ) {J : Set ℝ} (hJ : J.Nonempty) :
    {p : ℝ × ℝ | 0 < p.1 ∧ scalingSimVar δ p.1 p.2 ∈ J}.Nonempty := by
  obtain ⟨σ₀, hσ₀⟩ := hJ
  refine ⟨(1, σ₀ - 1 / δ), zero_lt_one, ?_⟩
  simpa [scalingSimVar_apply, Real.sqrt_one, div_one] using hσ₀

/-- Algebraic non-vacuity witness for `scalingReducedODEResidual`: at `δ = 2, c_1 = 1, c_2 = 0`,
`σ = 1, R = 1, R'' = 0`, `scalingReducedODEResidual δ (2 * c_2 - (1/2) * δ * c_1) c_1 σ R R'' = 0`.
-/
theorem scalingReducedODEResidual_nonempty :
    scalingReducedODEResidual 2 (2 * 0 - (1 / 2 : ℝ) * 2 * 1) 1 1 1 0 = 0 := by
  simp only [scalingReducedODEResidual_apply]; norm_num

/-- Refutation of line 463 (`2 R U - σ R + δ R^2 = c_1`) and Eq. `(gc1)` (lines 472–476:
`R_{σσ} + (3/4) δ^2 R^5 - 2(1 + α δ) R^3 + (C_2 + σ^2 / 4) R - c_1^2 / R^3 = 0` with
`C_2 = c_2 / 2 - δ c_1`) in `draftCCL.tex` (`arXiv:2109.02060v1`). -/
theorem paper_gc1_scaling_reduction_discrepancy :
    (let δ : ℝ := 2; let c₁ : ℝ := 1; let σ : ℝ := 1; let R : ℝ := 2
    let U : ℝ := σ / 2 - (1 / 2 : ℝ) * δ * R ^ 2 + c₁ / (2 * R ^ 2)
    (2 * U - σ) * R ^ 2 + δ * R ^ 4 = c₁ ∧
      2 * R * U - σ * R + δ * R ^ 2 ≠ c₁) ∧
    (let δ : ℝ := 2; let c₁ : ℝ := 1; let c₂ : ℝ := 0; let σ : ℝ := 1
    let R : ℝ := 1; let R'' : ℝ := 0; let α : ℝ := 0
    scalingReducedODEResidual δ (2 * c₂ - (1 / 2 : ℝ) * δ * c₁) c₁ σ R R'' = 0 ∧
      R'' + (3 / 4 : ℝ) * δ ^ 2 * R ^ 5 - 2 * (1 + α * δ) * R ^ 3 +
        ((c₂ / 2 - δ * c₁) + σ ^ 2 / 4) * R - c₁ ^ 2 / R ^ 3 ≠ 0) := by
  simp only [scalingReducedODEResidual_apply]
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- **Exact scaling-Galilean PDE-to-ODE reduction**: for `δ ≠ 0`, if `R : ℝ → ℝ`
is nowhere vanishing on an open set `J ⊆ ℝ` and solves the reduced scaling ODE with
`C_2 = 2 c_2 - (1/2) δ c_1`, then setting `U(σ) = σ / 2 - (1/2) δ R(σ)^2 + c_1 / (2 R(σ)^2)`,
`(scalingAnsatzRho δ R, scalingAnsatzU δ U)` solves the Madelung system on
`{(t, x) | 0 < t ∧ scalingSimVar δ t x ∈ J}`. -/
theorem isMadelungSolution_scaling_of_ode {δ c₁ c₂ : ℝ} (hδ : δ ≠ 0) {J : Set ℝ} {R : ℝ → ℝ}
    (hJ : IsOpen J) (hR0 : ∀ σ ∈ J, R σ ≠ 0)
    (hR1 : ∀ σ ∈ J, DifferentiableAt ℝ R σ)
    (hR2 : ∀ σ ∈ J, DifferentiableAt ℝ (deriv R) σ)
    (hR3 : ∀ σ ∈ J, DifferentiableAt ℝ (deriv (deriv R)) σ)
    (hode : ∀ σ ∈ J,
      scalingReducedODEResidual δ (2 * c₂ - (1 / 2 : ℝ) * δ * c₁) c₁ σ (R σ)
        (deriv (deriv R) σ) = 0) :
    let U : ℝ → ℝ := fun σ ↦ σ / 2 - (1 / 2 : ℝ) * δ * (R σ) ^ 2 + c₁ / (2 * (R σ) ^ 2)
    IsMadelungSolution δ (scalingAnsatzRho δ R) (scalingAnsatzU δ U)
      {p | 0 < p.1 ∧ scalingSimVar δ p.1 p.2 ∈ J} := by
  intro U ⟨t, x⟩ ⟨ht, hσJ⟩
  set s : ℝ := Real.sqrt t
  set σ : ℝ := scalingSimVar δ t x
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
  have hRσ_ne : R σ ≠ 0 := hR0 σ hσJ
  set R1 : ℝ := deriv R σ
  set R2 : ℝ := deriv (deriv R) σ
  set R3 : ℝ := deriv (deriv (deriv R)) σ
  have hx_eq : x = s * (σ - s / δ) := by
    dsimp only [σ, s]; rw [scalingSimVar_def]; field_simp [hδ, hs_ne]; ring
  have hsqrt_t : HasDerivAt Real.sqrt (1 / (2 * s)) t := Real.hasDerivAt_sqrt ht.ne'
  have hinv_s : HasDerivAt (fun τ ↦ 1 / Real.sqrt τ) (-1 / (2 * s ^ 3)) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).div hsqrt_t hs_ne
    exact h.congr_deriv (by field_simp [hs_ne]; ring)
  have hσ_t : HasDerivAt (fun τ ↦ scalingSimVar δ τ x) (1 / (δ * s) - σ / (2 * s ^ 2)) t := by
    have h := (hinv_s.const_mul x).add (hsqrt_t.div_const δ)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
      simp only [Pi.add_apply]; rw [scalingSimVar_def]; ring)).congr_deriv
      (by rw [hx_eq]; field_simp [hδ, hs_ne]; ring)
  have hσ_x : HasDerivAt (fun y ↦ scalingSimVar δ t y) (1 / s) x :=
    (((hasDerivAt_id x).div_const s).add_const (s / δ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp only [id_eq]; rw [scalingSimVar_def])
  have hR_t : HasDerivAt (fun τ ↦ R (scalingSimVar δ τ x))
      (R1 * (1 / (δ * s) - σ / (2 * s ^ 2))) t := (hR1 σ hσJ).hasDerivAt.comp t hσ_t
  have hR_x : HasDerivAt (fun y ↦ R (scalingSimVar δ t y)) (R1 / s) x :=
    ((hR1 σ hσJ).hasDerivAt.comp x hσ_x).congr_deriv (by ring)
  have hρ_t : HasDerivAt (fun τ ↦ scalingAnsatzRho δ R τ x)
      (-(R σ) ^ 2 / (2 * s ^ 3) + (2 * R σ * R1 / s) * (1 / (δ * s) - σ / (2 * s ^ 2))) t :=
    (hinv_s.mul (hasDerivAt_sq_real' hR_t)).congr_deriv (by ring)
  have hρ_x : HasDerivAt (fun y ↦ scalingAnsatzRho δ R t y) (2 * R σ * R1 / s ^ 2) x :=
    ((hasDerivAt_sq_real' hR_x).const_mul (1 / s)).congr_deriv (by ring)
  have hJ_ev : ∀ᶠ y in nhds x, scalingSimVar δ t y ∈ J :=
    (show Continuous (fun y ↦ scalingSimVar δ t y) from by
      unfold scalingSimVar; fun_prop).continuousAt.preimage_mem_nhds (hJ.mem_nhds hσJ)
  have hd1_ev : (fun y ↦ deriv (fun z ↦ scalingAnsatzRho δ R t z) y) =ᶠ[nhds x]
      (fun y ↦ (2 / s ^ 2) * (R (scalingSimVar δ t y) * deriv R (scalingSimVar δ t y))) := by
    filter_upwards [hJ_ev] with y hy
    have hσy : HasDerivAt (fun z ↦ scalingSimVar δ t z) (1 / s) y :=
      (((hasDerivAt_id y).div_const s).add_const (s / δ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp only [id_eq]; rw [scalingSimVar_def])
    have hRy : HasDerivAt (fun z ↦ R (scalingSimVar δ t z))
        (deriv R (scalingSimVar δ t y) / s) y :=
      ((hR1 _ hy).hasDerivAt.comp y hσy).congr_deriv (by ring)
    have hρy : HasDerivAt (fun z ↦ scalingAnsatzRho δ R t z)
        ((2 / s ^ 2) * (R (scalingSimVar δ t y) * deriv R (scalingSimVar δ t y))) y :=
      ((hasDerivAt_sq_real' hRy).const_mul (1 / s)).congr_deriv (by ring)
    exact hρy.deriv
  have hρ_xx : HasDerivAt (fun y ↦ deriv (fun z ↦ scalingAnsatzRho δ R t z) y)
      ((2 / s ^ 3) * (R1 ^ 2 + R σ * R2)) x := by
    have hdR_x : HasDerivAt (fun y ↦ deriv R (scalingSimVar δ t y)) (R2 / s) x := by
      have h := (hR2 σ hσJ).hasDerivAt.comp x hσ_x
      change HasDerivAt (fun y ↦ deriv R (scalingSimVar δ t y)) (R2 * (1 / s)) x at h
      exact h.congr_deriv (by ring)
    have h := (hR_x.mul hdR_x).const_mul (2 / s ^ 2)
    exact (h.congr_of_eventuallyEq hd1_ev).congr_deriv (by ring)
  have hd2_ev : (fun y ↦ deriv (deriv (fun z ↦ scalingAnsatzRho δ R t z)) y) =ᶠ[nhds x]
      (fun y ↦ (2 / s ^ 3) * ((deriv R (scalingSimVar δ t y)) ^ 2 +
        R (scalingSimVar δ t y) * deriv (deriv R) (scalingSimVar δ t y))) := by
    filter_upwards [hJ_ev, hd1_ev.eventually_nhds] with y hy hloc1
    have hσy : HasDerivAt (fun z ↦ scalingSimVar δ t z) (1 / s) y :=
      (((hasDerivAt_id y).div_const s).add_const (s / δ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp only [id_eq]; rw [scalingSimVar_def])
    have hRy : HasDerivAt (fun z ↦ R (scalingSimVar δ t z))
        (deriv R (scalingSimVar δ t y) / s) y :=
      ((hR1 _ hy).hasDerivAt.comp y hσy).congr_deriv (by ring)
    have hdRy : HasDerivAt (fun z ↦ deriv R (scalingSimVar δ t z))
        (deriv (deriv R) (scalingSimVar δ t y) / s) y := by
      have h := (hR2 _ hy).hasDerivAt.comp y hσy
      change HasDerivAt (fun z ↦ deriv R (scalingSimVar δ t z))
        (deriv (deriv R) (scalingSimVar δ t y) * (1 / s)) y at h
      exact h.congr_deriv (by ring)
    have h := (hRy.mul hdRy).const_mul (2 / s ^ 2)
    rw [(h.congr_of_eventuallyEq hloc1).deriv]; ring
  have hQ_ev :
      (fun y ↦ quantumPotential (scalingAnsatzRho δ R t y)
        (deriv (fun z ↦ scalingAnsatzRho δ R t z) y)
        (deriv (deriv (fun z ↦ scalingAnsatzRho δ R t z)) y)) =ᶠ[nhds x]
      (fun y ↦ -deriv (deriv R) (scalingSimVar δ t y) / (2 * s ^ 2 * R (scalingSimVar δ t y))) := by
    filter_upwards [hJ_ev, hd1_ev, hd2_ev] with y hy h1y h2y
    have hRy_ne : R (scalingSimVar δ t y) ≠ 0 := hR0 _ hy
    rw [h1y, h2y, scalingAnsatzRho_apply, quantumPotential_def]
    field_simp [hs_ne, hRy_ne]; ring
  have hQ_x : HasDerivAt
      (fun y ↦ quantumPotential (scalingAnsatzRho δ R t y)
        (deriv (fun z ↦ scalingAnsatzRho δ R t z) y)
        (deriv (deriv (fun z ↦ scalingAnsatzRho δ R t z)) y))
      (-(R3 * R σ - R2 * R1) / (2 * s ^ 3 * (R σ) ^ 2)) x := by
    have hd2R_x : HasDerivAt (fun y ↦ deriv (deriv R) (scalingSimVar δ t y)) (R3 / s) x := by
      have h := (hR3 σ hσJ).hasDerivAt.comp x hσ_x
      change HasDerivAt (fun y ↦ deriv (deriv R) (scalingSimVar δ t y)) (R3 * (1 / s)) x at h
      exact h.congr_deriv (by ring)
    have h := hd2R_x.neg.div (hR_x.const_mul (2 * s ^ 2))
      (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hs_ne)) hRσ_ne)
    refine (h.congr_of_eventuallyEq hQ_ev).congr_deriv ?_
    dsimp only [Pi.neg_apply, R2, σ]; field_simp [hs_ne, hRσ_ne]; ring
  set U1 : ℝ := 1 / 2 - δ * R σ * R1 - c₁ * R1 / (R σ) ^ 3
  have hU_der : HasDerivAt U U1 σ := by
    have ha := (hasDerivAt_id σ).div_const (2 : ℝ)
    have hb := (hasDerivAt_sq_real' (hR1 σ hσJ).hasDerivAt).const_mul (-(1 / 2 : ℝ) * δ)
    have hc := (hasDerivAt_inv_sq_real' (hR1 σ hσJ).hasDerivAt hRσ_ne).const_mul (c₁ / 2)
    have hsum := (ha.add hb).add hc
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp only [Pi.add_apply, id_eq]; dsimp only [U]; ring)).congr_deriv
      (by dsimp only [U1]; field_simp [hRσ_ne]; ring)
  have hu_t : HasDerivAt (fun τ ↦ scalingAnsatzU δ U τ x)
      (-U σ / (2 * s ^ 3) + (U1 / s) * (1 / (δ * s) - σ / (2 * s ^ 2))) t := by
    have h := (hinv_s.mul (hU_der.comp t hσ_t)).const_add (-1 / δ)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by
      simp only [scalingAnsatzU_apply]; rfl)).congr_deriv
      (by simp only [Function.comp_apply]; dsimp only [σ, s]; ring)
  have hu_x : HasDerivAt (fun y ↦ scalingAnsatzU δ U t y) (U1 / s ^ 2) x :=
    (((hU_der.comp x hσ_x).const_mul (1 / s)).const_add (-1 / δ)).congr_deriv (by ring)
  have hode_ev :
      (fun w ↦ scalingReducedODEResidual δ (2 * c₂ - (1 / 2 : ℝ) * δ * c₁) c₁ w (R w)
        (deriv (deriv R) w)) =ᶠ[nhds σ] fun _ ↦ 0 := by
    filter_upwards [hJ.mem_nhds hσJ] with w hw; exact hode w hw
  have hode_deriv :
      HasDerivAt (fun w ↦ scalingReducedODEResidual δ (2 * c₂ - (1 / 2 : ℝ) * δ * c₁) c₁ w (R w)
        (deriv (deriv R) w))
        (R3 + (15 / 4 : ℝ) * δ ^ 2 * (R σ) ^ 4 * R1 - δ * (R σ) ^ 3 -
          3 * δ * σ * (R σ) ^ 2 * R1 + (1 / 2 : ℝ) * σ * R σ +
          (2 * c₂ - (1 / 2 : ℝ) * δ * c₁ + σ ^ 2 / 4) * R1 +
          3 * c₁ ^ 2 * R1 / (4 * (R σ) ^ 4)) σ := by
    have ha := (hR3 σ hσJ).hasDerivAt
    have hb := (hasDerivAt_pow_real' (hR1 σ hσJ).hasDerivAt 5).const_mul ((3 / 4 : ℝ) * δ ^ 2)
    have hc := ((hasDerivAt_id σ).mul (hasDerivAt_pow_real' (hR1 σ hσJ).hasDerivAt 3)).const_mul δ
    have hd := ((((hasDerivAt_sq_real' (hasDerivAt_id σ)).div_const (4 : ℝ)).const_add
      (2 * c₂ - (1 / 2 : ℝ) * δ * c₁)).mul (hR1 σ hσJ).hasDerivAt)
    have he := ((hasDerivAt_pow_real' (hR1 σ hσJ).hasDerivAt 3).inv
      (pow_ne_zero 3 hRσ_ne)).const_mul (c₁ ^ 2 / 4)
    have hsum := (((ha.add hb).sub hc).add hd).sub he
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.inv_apply, id_eq]
      rw [scalingReducedODEResidual_def]; ring)).congr_deriv
      (by norm_num [Nat.cast_ofNat]; dsimp only [R1]; field_simp [hRσ_ne]; ring)
  have hR3_eq :
      R3 + (15 / 4 : ℝ) * δ ^ 2 * (R σ) ^ 4 * R1 - δ * (R σ) ^ 3 -
        3 * δ * σ * (R σ) ^ 2 * R1 + (1 / 2 : ℝ) * σ * R σ +
        (2 * c₂ - (1 / 2 : ℝ) * δ * c₁ + σ ^ 2 / 4) * R1 +
        3 * c₁ ^ 2 * R1 / (4 * (R σ) ^ 4) = 0 :=
    hode_deriv.unique ((hasDerivAt_const σ (0 : ℝ)).congr_of_eventuallyEq hode_ev)
  have hR2_eq := hode σ hσJ
  rw [scalingReducedODEResidual_def] at hR2_eq
  refine ⟨mul_pos (div_pos one_pos hs_pos) (sq_pos_of_ne_zero hRσ_ne), _, _, _, _, _, _,
    hρ_t, hρ_x, hρ_xx, hu_t, hu_x, hQ_x, ?_, ?_⟩
  · change (-R σ ^ 2 / (2 * s ^ 3) + (2 * R σ * R1 / s) * (1 / (δ * s) - σ / (2 * s ^ 2))) +
      ((2 * R σ * R1 / s ^ 2) * (-1 / δ + (1 / s) * U σ) +
        (1 / s) * R σ ^ 2 * (U1 / s ^ 2) + δ * ((1 / s) * R σ ^ 2) * (2 * R σ * R1 / s ^ 2)) = 0
    dsimp only [U, U1]; field_simp [hδ, hs_ne, hRσ_ne]; ring
  · change (-U σ / (2 * s ^ 3) + (U1 / s) * (1 / (δ * s) - σ / (2 * s ^ 2))) +
      (-1 / δ + (1 / s) * U σ) * (U1 / s ^ 2) + 2 * R σ * R1 / s ^ 2 +
      δ * ((2 * R σ * R1 / s ^ 2) * (-1 / δ + (1 / s) * U σ) +
        (1 / s) * (R σ) ^ 2 * (U1 / s ^ 2)) +
      (-(R3 * R σ - R2 * R1) / (2 * s ^ 3 * (R σ) ^ 2)) = 0
    have hmain :
        2 * δ * s ^ 3 * (R σ) ^ 5 *
          ((-U σ / (2 * s ^ 3) + (U1 / s) * (1 / (δ * s) - σ / (2 * s ^ 2))) +
            (-1 / δ + (1 / s) * U σ) * (U1 / s ^ 2) + 2 * R σ * R1 / s ^ 2 +
            δ * ((2 * R σ * R1 / s ^ 2) * (-1 / δ + (1 / s) * U σ) +
              (1 / s) * (R σ) ^ 2 * (U1 / s ^ 2)) +
            (-(R3 * R σ - R2 * R1) / (2 * s ^ 3 * (R σ) ^ 2))) =
        δ * R1 * (R σ) ^ 3 *
          (R2 + (3 / 4 : ℝ) * δ ^ 2 * (R σ) ^ 5 - δ * σ * (R σ) ^ 3 +
            (2 * c₂ - (1 / 2 : ℝ) * δ * c₁ + σ ^ 2 / 4) * R σ - c₁ ^ 2 / (4 * (R σ) ^ 3)) -
        δ * (R σ) ^ 4 *
          (R3 + (15 / 4 : ℝ) * δ ^ 2 * (R σ) ^ 4 * R1 - δ * (R σ) ^ 3 -
            3 * δ * σ * (R σ) ^ 2 * R1 + (1 / 2 : ℝ) * σ * R σ +
            (2 * c₂ - (1 / 2 : ℝ) * δ * c₁ + σ ^ 2 / 4) * R1 +
            3 * c₁ ^ 2 * R1 / (4 * (R σ) ^ 4)) := by
      dsimp only [U, U1]; field_simp [hδ, hs_ne, hRσ_ne]; ring
    have hmul : 2 * δ * s ^ 3 * (R σ) ^ 5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hδ) (pow_ne_zero 3 hs_ne))
        (pow_ne_zero 5 hRσ_ne)
    apply mul_left_cancel₀ hmul
    rw [mul_zero, hmain, hR2_eq, hR3_eq]; ring

end

end Papers.arxiv_2109_02060

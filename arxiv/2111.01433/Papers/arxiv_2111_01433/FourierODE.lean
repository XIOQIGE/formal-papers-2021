module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Z. Fino and Mohamed Ali Hamza,
   "Blow-up of solutions to semilinear wave equations with a time-dependent strong damping",
   arXiv:2111.01433 (v1), https://arxiv.org/abs/2111.01433. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Operator.Basic
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Frequency-Wise `2 × 2` ODE Propagator for Time-Dependent Strong Damping

For each spatial frequency norm `ω = 2π ‖ξ‖ ≥ 0` and damping exponent `β ∈ ℝ`, the Fourier-mode
equation of `u_{tt} - Δu - (1 + t)^{-β} Δu_t = 0` is the first-order non-autonomous linear system

`y'(t) = z(t),  z'(t) = -ω² y(t) - ω² (1 + t)^{-β} z(t)`  (`t ≥ 0`).

This module constructs its global two-parameter propagator `odePropagator β ω t s`
via `TauCeti.dysonSeriesLeft` and `TauCeti.dysonSeries` on `Matrix (Fin 2) (Fin 2) ℝ`, proves the
cocycle law, joint continuity in `(ω, t, s)`, differentiability and uniqueness on `[s, ∞)`, the
frequency-wise energy identity, and uniform entrywise bounds across all `0 ≤ s ≤ t`, `0 ≤ ω`,
and `β ∈ ℝ`.

## Main declarations

* `dampingCoeff`: regularized time-dependent coefficient `(1 + max τ 0) ^ (-β)`.
* `odeMatrix`: the `2 × 2` generator matrix `[[0, 1], [-ω², -ω² d(β, τ)]]`.
* `Papers.«arxiv-2111.01433».odePropagator`: the two-parameter propagator on `ℝ × ℝ`.
* `odeEntry00`, `odeEntry01`, `odeEntry10`, `odeEntry11`: scalar matrix entries.
* `energy_odePropagator_add_integral`, `energy_odePropagator_le`:
  frequency-wise energy conservation with damping dissipation and energy decay.
* `abs_odeEntry00_le_one`, `abs_odeEntry01_le_sub`,
  `mul_abs_odeEntry01_le_one`, `abs_odeEntry10_le`,
  `abs_odeEntry10_le_max`, `abs_odeEntry11_le_one`: sharp
  `H¹`, `L²`, and `H²` symbol bounds uniform in `ω ≥ 0`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2111_01433

/-- Globally continuous extension of `(1 + τ) ^ (-β)` agreeing with `(1 + τ) ^ (-β)` for
`τ ≥ 0`. -/
@[expose] def dampingCoeff (β τ : ℝ) : ℝ :=
  (1 + max τ 0) ^ (-β)

theorem dampingCoeff_def (β τ : ℝ) :
    dampingCoeff β τ = (1 + max τ 0) ^ (-β) :=
  rfl

/-- `dampingCoeff β τ` is strictly positive for every `β, τ : ℝ`. -/
theorem dampingCoeff_pos (β τ : ℝ) : 0 < dampingCoeff β τ := by
  rw [dampingCoeff_def]
  exact Real.rpow_pos_of_pos (by linarith [le_max_right τ 0]) (-β)

/-- For `τ ≥ 0`, `dampingCoeff β τ` equals `(1 + τ) ^ (-β)`. -/
@[simp]
theorem dampingCoeff_eq_of_nonneg (β : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    dampingCoeff β τ = (1 + τ) ^ (-β) := by
  rw [dampingCoeff_def, max_eq_left hτ]

/-- `τ ↦ dampingCoeff β τ` is continuous on all of `ℝ`. -/
@[fun_prop]
theorem continuous_dampingCoeff (β : ℝ) : Continuous (dampingCoeff β) := by
  refine Continuous.rpow_const ?_ (fun τ ↦ Or.inl (by linarith [le_max_right τ 0]))
  exact continuous_const.add (continuous_id.max continuous_const)

/-- The `2 × 2` generator matrix `[[0, 1], [-ω², -ω² d(β, τ)]]` as a matrix on `Fin 2`. -/
@[expose] def odeMatrix (β ω τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -(ω ^ 2)
    | 1, 1 => -(ω ^ 2 * dampingCoeff β τ)

@[simp]
theorem odeMatrix_apply (β ω τ : ℝ) (i j : Fin 2) :
    odeMatrix β ω τ i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => -(ω ^ 2)
      | 1, 1 => -(ω ^ 2 * dampingCoeff β τ) :=
  rfl

section MatrixPropagator

open scoped Matrix.Norms.Operator

private noncomputable instance instCompleteSpaceMatrixFin2 :
    CompleteSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
  FiniteDimensional.completeSpace ℝ (Matrix (Fin 2) (Fin 2) ℝ)

private def e01Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

private def e10Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

private def e11Mat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

private theorem odeMatrix_eq_comb (β ω τ : ℝ) :
    odeMatrix β ω τ =
      e01Mat + (-(ω ^ 2)) • e10Mat + (-(ω ^ 2 * dampingCoeff β τ)) • e11Mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [odeMatrix, e01Mat, e10Mat, e11Mat]

private theorem continuous_odeMatrix_uncurry (β : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ odeMatrix β p.1 p.2) := by
  simp_rw [odeMatrix_eq_comb]
  have h1 : Continuous (fun p : ℝ × ℝ ↦ (-(p.1 ^ 2)) • e10Mat) :=
    Continuous.smul (continuous_fst.pow 2).neg continuous_const
  have h2 : Continuous (fun p : ℝ × ℝ ↦ (-(p.1 ^ 2 * dampingCoeff β p.2)) • e11Mat) :=
    Continuous.smul
      (((continuous_fst.pow 2).mul ((continuous_dampingCoeff β).comp continuous_snd)).neg)
      continuous_const
  exact (continuous_const.add h1).add h2

private theorem continuous_odeMatrix (β ω : ℝ) : Continuous (odeMatrix β ω) :=
  (continuous_odeMatrix_uncurry β).comp (Continuous.prodMk_right ω)

private def odePropMat (β ω t s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.dysonSeriesLeft (odeMatrix β ω) t * TauCeti.dysonSeries (-odeMatrix β ω) s

private theorem odePropMat_self (β ω s : ℝ) : odePropMat β ω s s = 1 :=
  TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (continuous_odeMatrix β ω) s

private theorem odePropMat_mul (β ω t r s : ℝ) :
    odePropMat β ω t r * odePropMat β ω r s = odePropMat β ω t s := by
  rw [odePropMat, odePropMat, odePropMat, mul_assoc,
    ← mul_assoc (TauCeti.dysonSeries (-odeMatrix β ω) r),
    TauCeti.dysonSeries_neg_mul_dysonSeriesLeft (continuous_odeMatrix β ω) r, one_mul]

private theorem continuous_odePropMat_uncurry (β : ℝ) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ odePropMat β q.1 q.2.1 q.2.2) := by
  have hL : Continuous (fun q : ℝ × ℝ × ℝ ↦ TauCeti.dysonSeriesLeft (odeMatrix β q.1) q.2.1) :=
    (TauCeti.continuous_parametric_dysonSeriesLeft
        (p := fun ω τ ↦ odeMatrix β ω τ) (continuous_odeMatrix_uncurry β)).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hR : Continuous (fun q : ℝ × ℝ × ℝ ↦ TauCeti.dysonSeries (-odeMatrix β q.1) q.2.2) :=
    (TauCeti.continuous_parametric_dysonSeries
        (p := fun ω τ ↦ -odeMatrix β ω τ) (continuous_odeMatrix_uncurry β).neg).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  exact hL.mul hR

private def entryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private theorem entryCLM_apply (i j : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    entryCLM i j A = A i j :=
  rfl

private theorem continuous_entry (i j : Fin 2) :
    Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j) :=
  (entryCLM i j).continuous

private theorem hasDerivAt_odePropMat_entry (β ω s t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun τ ↦ odePropMat β ω τ s i j) ((odeMatrix β ω t * odePropMat β ω t s) i j) t := by
  have h := (TauCeti.hasDerivAt_dysonSeriesLeft (continuous_odeMatrix β ω) t).mul_const
    (TauCeti.dysonSeries (-odeMatrix β ω) s)
  have h' : HasDerivAt (fun τ ↦ odePropMat β ω τ s i j)
      ((entryCLM i j) (odeMatrix β ω t * TauCeti.dysonSeriesLeft (odeMatrix β ω) t *
        TauCeti.dysonSeries (-odeMatrix β ω) s)) t :=
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt t h
  refine h'.congr_deriv ?_
  rw [entryCLM_apply, odePropMat, mul_assoc]

/-- `(0, 0)` scalar entry of the `2 × 2` propagator. -/
def odeEntry00 (β ω t s : ℝ) : ℝ :=
  odePropMat β ω t s 0 0

/-- `(0, 1)` scalar entry of the `2 × 2` propagator. -/
def odeEntry01 (β ω t s : ℝ) : ℝ :=
  odePropMat β ω t s 0 1

/-- `(1, 0)` scalar entry of the `2 × 2` propagator. -/
def odeEntry10 (β ω t s : ℝ) : ℝ :=
  odePropMat β ω t s 1 0

/-- `(1, 1)` scalar entry of the `2 × 2` propagator. -/
def odeEntry11 (β ω t s : ℝ) : ℝ :=
  odePropMat β ω t s 1 1

/-- Two-parameter propagator on `ℝ × ℝ` associated to the `2 × 2` matrix `odePropMat`. -/
@[expose] def odePropagator (β ω t s : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (odeEntry00 β ω t s * v.1 + odeEntry01 β ω t s * v.2,
          odeEntry10 β ω t s * v.1 + odeEntry11 β ω t s * v.2)
      map_add' := fun u v ↦ by ext <;> simp <;> ring
      map_smul' := fun c u ↦ by ext <;> simp <;> ring }

@[simp]
theorem odePropagator_apply_fst (β ω t s : ℝ) (v : ℝ × ℝ) :
    (odePropagator β ω t s v).1 = odeEntry00 β ω t s * v.1 + odeEntry01 β ω t s * v.2 :=
  rfl

@[simp]
theorem odePropagator_apply_snd (β ω t s : ℝ) (v : ℝ × ℝ) :
    (odePropagator β ω t s v).2 = odeEntry10 β ω t s * v.1 + odeEntry11 β ω t s * v.2 :=
  rfl

@[simp]
theorem odeEntry00_self (β ω s : ℝ) : odeEntry00 β ω s s = 1 := by
  simp [odeEntry00, odePropMat_self]

@[simp]
theorem odeEntry01_self (β ω s : ℝ) : odeEntry01 β ω s s = 0 := by
  simp [odeEntry01, odePropMat_self]

@[simp]
theorem odeEntry10_self (β ω s : ℝ) : odeEntry10 β ω s s = 0 := by
  simp [odeEntry10, odePropMat_self]

@[simp]
theorem odeEntry11_self (β ω s : ℝ) : odeEntry11 β ω s s = 1 := by
  simp [odeEntry11, odePropMat_self]

@[simp]
theorem odePropagator_self (β ω s : ℝ) :
    odePropagator β ω s s = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  apply ContinuousLinearMap.ext
  intro v
  ext <;> simp

theorem odePropagator_self_apply (β ω s : ℝ) (v : ℝ × ℝ) :
    odePropagator β ω s s v = v := by
  rw [odePropagator_self, ContinuousLinearMap.id_apply]

/-- Two-parameter cocycle law `Φ(t, r) ∘ Φ(r, s) = Φ(t, s)`. -/
theorem odePropagator_comp (β ω t r s : ℝ) :
    (odePropagator β ω t r).comp (odePropagator β ω r s) = odePropagator β ω t s := by
  have hm := odePropMat_mul β ω t r s
  have h00 : odeEntry00 β ω t r * odeEntry00 β ω r s +
      odeEntry01 β ω t r * odeEntry10 β ω r s = odeEntry00 β ω t s := by
    have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) hm
    simpa [odeEntry00, odeEntry01, odeEntry10, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : odeEntry00 β ω t r * odeEntry01 β ω r s +
      odeEntry01 β ω t r * odeEntry11 β ω r s = odeEntry01 β ω t s := by
    have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1) hm
    simpa [odeEntry00, odeEntry01, odeEntry11, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : odeEntry10 β ω t r * odeEntry00 β ω r s +
      odeEntry11 β ω t r * odeEntry10 β ω r s = odeEntry10 β ω t s := by
    have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 0) hm
    simpa [odeEntry10, odeEntry11, odeEntry00, Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : odeEntry10 β ω t r * odeEntry01 β ω r s +
      odeEntry11 β ω t r * odeEntry11 β ω r s = odeEntry11 β ω t s := by
    have := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 1) hm
    simpa [odeEntry10, odeEntry11, odeEntry01, Matrix.mul_apply, Fin.sum_univ_two] using this
  apply ContinuousLinearMap.ext
  intro v
  ext
  · simp only [ContinuousLinearMap.comp_apply, odePropagator_apply_fst, odePropagator_apply_snd]
    linear_combination v.1 * h00 + v.2 * h01
  · simp only [ContinuousLinearMap.comp_apply, odePropagator_apply_fst, odePropagator_apply_snd]
    linear_combination v.1 * h10 + v.2 * h11

theorem odePropagator_comp_apply (β ω t r s : ℝ) (v : ℝ × ℝ) :
    odePropagator β ω t r (odePropagator β ω r s v) = odePropagator β ω t s v := by
  rw [← ContinuousLinearMap.comp_apply, odePropagator_comp]

/-- Joint continuity of `odeEntry00` in `(ω, t, s)`. -/
theorem continuous_odeEntry00_uncurry (β : ℝ) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ odeEntry00 β q.1 q.2.1 q.2.2) :=
  (continuous_entry 0 0).comp (continuous_odePropMat_uncurry β)

/-- Joint continuity of `odeEntry01` in `(ω, t, s)`. -/
theorem continuous_odeEntry01_uncurry (β : ℝ) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ odeEntry01 β q.1 q.2.1 q.2.2) :=
  (continuous_entry 0 1).comp (continuous_odePropMat_uncurry β)

/-- Joint continuity of `odeEntry10` in `(ω, t, s)`. -/
theorem continuous_odeEntry10_uncurry (β : ℝ) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ odeEntry10 β q.1 q.2.1 q.2.2) :=
  (continuous_entry 1 0).comp (continuous_odePropMat_uncurry β)

/-- Joint continuity of `odeEntry11` in `(ω, t, s)`. -/
theorem continuous_odeEntry11_uncurry (β : ℝ) :
    Continuous (fun q : ℝ × ℝ × ℝ ↦ odeEntry11 β q.1 q.2.1 q.2.2) :=
  (continuous_entry 1 1).comp (continuous_odePropMat_uncurry β)

theorem continuous_odeEntry10_time (β ω s : ℝ) :
    Continuous (fun τ ↦ odeEntry10 β ω τ s) :=
  (continuous_odeEntry10_uncurry β).comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))

theorem continuous_odeEntry11_time (β ω s : ℝ) :
    Continuous (fun τ ↦ odeEntry11 β ω τ s) :=
  (continuous_odeEntry11_uncurry β).comp
    (continuous_const.prodMk (continuous_id.prodMk continuous_const))

theorem hasDerivAt_odeEntry00 (β ω s t : ℝ) :
    HasDerivAt (fun τ ↦ odeEntry00 β ω τ s) (odeEntry10 β ω t s) t := by
  have h := hasDerivAt_odePropMat_entry β ω s t 0 0
  simpa [odeEntry00, odeEntry10, Matrix.mul_apply, Fin.sum_univ_two] using h

theorem hasDerivAt_odeEntry01 (β ω s t : ℝ) :
    HasDerivAt (fun τ ↦ odeEntry01 β ω τ s) (odeEntry11 β ω t s) t := by
  have h := hasDerivAt_odePropMat_entry β ω s t 0 1
  simpa [odeEntry01, odeEntry11, Matrix.mul_apply, Fin.sum_univ_two] using h

theorem hasDerivAt_odeEntry10 (β ω s t : ℝ) :
    HasDerivAt (fun τ ↦ odeEntry10 β ω τ s)
      (-(ω ^ 2) * odeEntry00 β ω t s - ω ^ 2 * dampingCoeff β t * odeEntry10 β ω t s) t := by
  have h := hasDerivAt_odePropMat_entry β ω s t 1 0
  refine h.congr_deriv ?_
  simp [odeEntry00, odeEntry10, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem hasDerivAt_odeEntry11 (β ω s t : ℝ) :
    HasDerivAt (fun τ ↦ odeEntry11 β ω τ s)
      (-(ω ^ 2) * odeEntry01 β ω t s - ω ^ 2 * dampingCoeff β t * odeEntry11 β ω t s) t := by
  have h := hasDerivAt_odePropMat_entry β ω s t 1 1
  refine h.congr_deriv ?_
  simp [odeEntry01, odeEntry11, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- First-component derivative of `τ ↦ odePropagator β ω τ s v`. -/
theorem hasDerivAt_odePropagator_fst (β ω s : ℝ) (v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ (odePropagator β ω τ s v).1) (odePropagator β ω t s v).2 t := by
  have h := ((hasDerivAt_odeEntry00 β ω s t).mul_const v.1).add
    ((hasDerivAt_odeEntry01 β ω s t).mul_const v.2)
  refine h.congr_deriv ?_
  simp only [odePropagator_apply_snd]

/-- Second-component derivative of `τ ↦ odePropagator β ω τ s v`. -/
theorem hasDerivAt_odePropagator_snd (β ω s : ℝ) (v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ (odePropagator β ω τ s v).2)
      (-(ω ^ 2) * (odePropagator β ω t s v).1 -
        ω ^ 2 * dampingCoeff β t * (odePropagator β ω t s v).2) t := by
  have h := ((hasDerivAt_odeEntry10 β ω s t).mul_const v.1).add
    ((hasDerivAt_odeEntry11 β ω s t).mul_const v.2)
  refine h.congr_deriv ?_
  simp only [odePropagator_apply_fst, odePropagator_apply_snd]
  ring

/-- `τ ↦ odePropagator β ω τ s v` solves `y' = z`, `z' = -ω² y - ω² d(β, τ) z` on `ℝ`. -/
theorem hasDerivAt_odePropagator_apply (β ω s : ℝ) (v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ odePropagator β ω τ s v)
      ((odePropagator β ω t s v).2,
        -(ω ^ 2) * (odePropagator β ω t s v).1 -
          ω ^ 2 * dampingCoeff β t * (odePropagator β ω t s v).2) t := by
  simpa only [Prod.mk.eta] using
    (hasDerivAt_odePropagator_fst β ω s v t).prodMk (hasDerivAt_odePropagator_snd β ω s v t)

private theorem self_mul_inv_odePropMat (β ω t : ℝ) :
    TauCeti.dysonSeriesLeft (odeMatrix β ω) t * TauCeti.dysonSeries (-odeMatrix β ω) t = 1 :=
  TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (continuous_odeMatrix β ω) t

/-- Uniqueness on `[s, ∞)` (`s ≥ 0`) for any solution of the frequency-`ω` damped wave ODE. -/
theorem eq_odePropagator_apply_of_hasDerivWithinAt {β ω s : ℝ} (hs : 0 ≤ s)
    {w : ℝ → ℝ × ℝ}
    (hw : ∀ t ∈ Ici s, HasDerivWithinAt w
      ((w t).2, -(ω ^ 2) * (w t).1 - ω ^ 2 * (1 + t) ^ (-β) * (w t).2) (Ici s) t)
    {t : ℝ} (ht : s ≤ t) :
    w t = odePropagator β ω t s (w s) := by
  let invΓ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := TauCeti.dysonSeries (-odeMatrix β ω)
  have hinv_e (i j : Fin 2) (τ : ℝ) :
      HasDerivAt (fun r ↦ invΓ r i j) ((-(invΓ τ * odeMatrix β ω τ)) i j) τ := by
    have h0 : HasDerivAt (fun r ↦ invΓ r i j)
        ((entryCLM i j) (TauCeti.dysonSeries (-odeMatrix β ω) τ * (-odeMatrix β ω) τ)) τ :=
      (entryCLM i j).hasFDerivAt.comp_hasDerivAt τ
        (TauCeti.hasDerivAt_dysonSeries (continuous_odeMatrix β ω).neg τ)
    refine h0.congr_deriv ?_
    rw [entryCLM_apply, Pi.neg_apply, Matrix.mul_neg]
  let mulV : Matrix (Fin 2) (Fin 2) ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun A v ↦
    (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2)
  have hmulV_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : ℝ × ℝ) :
      mulV (A * B) v = mulV A (mulV B v) := by
    ext <;> simp [mulV, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hmulV_one (v : ℝ × ℝ) : mulV 1 v = v := by
    ext <;> simp [mulV]
  have hW_deriv : ∀ τ ∈ Ici s, HasDerivWithinAt (fun r ↦ mulV (invΓ r) (w r)) 0 (Ici s) τ := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := hs.trans hτ
    have hw1 : HasDerivWithinAt (fun r ↦ (w r).1) (w τ).2 (Ici s) τ := by
      have h0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hw τ hτ)
      convert h0 using 1
      · ext r; rfl
      · rfl
    have hw2 : HasDerivWithinAt (fun r ↦ (w r).2)
        (-(ω ^ 2) * (w τ).1 - ω ^ 2 * dampingCoeff β τ * (w τ).2) (Ici s) τ := by
      have h0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt τ (hw τ hτ)
      convert h0 using 1
      · ext r; rfl
      · simp only [dampingCoeff_eq_of_nonneg β hτ0]; rfl
    have hc1 := ((hinv_e 0 0 τ).hasDerivWithinAt.mul hw1).add
      ((hinv_e 0 1 τ).hasDerivWithinAt.mul hw2)
    have hc2 := ((hinv_e 1 0 τ).hasDerivWithinAt.mul hw1).add
      ((hinv_e 1 1 τ).hasDerivWithinAt.mul hw2)
    refine (hc1.prodMk hc2).congr_deriv ?_
    ext
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hconst : mulV (invΓ t) (w t) = mulV (invΓ s) (w s) := by
    have hw_cont : ContinuousOn w (Icc s t) := fun r hr ↦
      ((hw r hr.1).continuousWithinAt).mono Icc_subset_Ici_self
    have hi_cont (i j : Fin 2) : Continuous (fun r ↦ invΓ r i j) :=
      (continuous_entry i j).comp
        (TauCeti.continuous_dysonSeries (continuous_odeMatrix β ω).neg)
    have hcont : ContinuousOn (fun r ↦ mulV (invΓ r) (w r)) (Icc s t) := by
      have hc1 : ContinuousOn (fun r ↦ (w r).1) (Icc s t) :=
        continuous_fst.comp_continuousOn hw_cont
      have hc2 : ContinuousOn (fun r ↦ (w r).2) (Icc s t) :=
        continuous_snd.comp_continuousOn hw_cont
      have hrow1 := ((hi_cont 0 0).continuousOn.mul hc1).add
        ((hi_cont 0 1).continuousOn.mul hc2)
      have hrow2 := ((hi_cont 1 0).continuousOn.mul hc1).add
        ((hi_cont 1 1).continuousOn.mul hc2)
      exact hrow1.prodMk hrow2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont
      (fun r hr ↦ (hW_deriv r hr.1.le).hasDerivAt (Ici_mem_nhds hr.1))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hleft := congrArg (mulV (TauCeti.dysonSeriesLeft (odeMatrix β ω) t)) hconst
  rw [← hmulV_mul, self_mul_inv_odePropMat β ω t, hmulV_one, ← hmulV_mul] at hleft
  rw [hleft]
  ext
  · rfl
  · rfl

/-- At zero frequency `ω = 0`, `odePropagator` reduces to free transport `(y₀ + (t - s) z₀, z₀)`. -/
@[simp]
theorem odePropagator_zero_freq (β t s : ℝ) (v : ℝ × ℝ) :
    odePropagator β 0 t s v = (v.1 + (t - s) * v.2, v.2) := by
  let invΓ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := TauCeti.dysonSeries (-odeMatrix β 0)
  have hlin (τ : ℝ) : odeMatrix β 0 τ = e01Mat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [odeMatrix, e01Mat]
  have hinv_e (i j : Fin 2) (τ : ℝ) :
      HasDerivAt (fun r ↦ invΓ r i j) ((-(invΓ τ * e01Mat)) i j) τ := by
    have h0 : HasDerivAt (fun r ↦ invΓ r i j)
        ((entryCLM i j) (TauCeti.dysonSeries (-odeMatrix β 0) τ * (-odeMatrix β 0) τ)) τ :=
      (entryCLM i j).hasFDerivAt.comp_hasDerivAt τ
        (TauCeti.hasDerivAt_dysonSeries (continuous_odeMatrix β 0).neg τ)
    refine h0.congr_deriv ?_
    rw [entryCLM_apply, Pi.neg_apply, Matrix.mul_neg, hlin τ]
  let mulV : Matrix (Fin 2) (Fin 2) ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun A u ↦
    (A 0 0 * u.1 + A 0 1 * u.2, A 1 0 * u.1 + A 1 1 * u.2)
  have hmulV_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ × ℝ) :
      mulV (A * B) u = mulV A (mulV B u) := by
    ext <;> simp [mulV, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hmulV_one (u : ℝ × ℝ) : mulV 1 u = u := by
    ext <;> simp [mulV]
  let w : ℝ → ℝ × ℝ := fun τ ↦ (v.1 + (τ - s) * v.2, v.2)
  have hW_deriv (τ : ℝ) : HasDerivAt (fun r ↦ mulV (invΓ r) (w r)) 0 τ := by
    have hw1 : HasDerivAt (fun r ↦ (w r).1) v.2 τ := by
      simpa [w] using ((hasDerivAt_id τ).sub_const s).mul_const v.2 |>.const_add v.1
    have hw2 : HasDerivAt (fun r ↦ (w r).2) 0 τ := hasDerivAt_const τ v.2
    have hc1 := ((hinv_e 0 0 τ).mul hw1).add ((hinv_e 0 1 τ).mul hw2)
    have hc2 := ((hinv_e 1 0 τ).mul hw1).add ((hinv_e 1 1 τ).mul hw2)
    refine (hc1.prodMk hc2).congr_deriv ?_
    ext
    · simp [w, e01Mat, Matrix.mul_apply]
    · simp [w, e01Mat, Matrix.mul_apply]
  have hconst := is_const_of_deriv_eq_zero (fun τ ↦ (hW_deriv τ).differentiableAt)
    (fun τ ↦ (hW_deriv τ).deriv) t s
  have hleft := congrArg (mulV (TauCeti.dysonSeriesLeft (odeMatrix β 0) t)) hconst
  rw [← hmulV_mul, self_mul_inv_odePropMat β 0 t, hmulV_one, ← hmulV_mul] at hleft
  have hw_s : w s = v := by simp [w]
  rw [hw_s] at hleft
  calc odePropagator β 0 t s v
      = mulV (TauCeti.dysonSeriesLeft (odeMatrix β 0) t * invΓ s) v := by
        ext <;> rfl
    _ = w t := hleft.symm
    _ = (v.1 + (t - s) * v.2, v.2) := rfl

@[simp] theorem odeEntry00_zero_freq (β t s : ℝ) : odeEntry00 β 0 t s = 1 := by
  have h := congrArg Prod.fst (odePropagator_zero_freq β t s (1, 0))
  simpa only [odePropagator_apply_fst, mul_one, mul_zero, add_zero] using h

@[simp] theorem odeEntry01_zero_freq (β t s : ℝ) : odeEntry01 β 0 t s = t - s := by
  have h := congrArg Prod.fst (odePropagator_zero_freq β t s (0, 1))
  simpa only [odePropagator_apply_fst, mul_zero, mul_one, zero_add] using h

@[simp] theorem odeEntry10_zero_freq (β t s : ℝ) : odeEntry10 β 0 t s = 0 := by
  have h := congrArg Prod.snd (odePropagator_zero_freq β t s (1, 0))
  simpa only [odePropagator_apply_snd, mul_one, mul_zero, add_zero] using h

@[simp] theorem odeEntry11_zero_freq (β t s : ℝ) : odeEntry11 β 0 t s = 1 := by
  have h := congrArg Prod.snd (odePropagator_zero_freq β t s (0, 1))
  simpa only [odePropagator_apply_snd, mul_zero, mul_one, zero_add] using h

/-- Frequency-wise energy balance identity on `[s, t]` (`s ≤ t`, `0 ≤ s`):
`ω² y(t)² + z(t)² + 2 ∫_s^t ω² (1 + τ)^{-β} z(τ)² dτ = ω² y(s)² + z(s)²`. -/
theorem energy_odePropagator_add_integral (β ω : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (v : ℝ × ℝ) :
    ω ^ 2 * (odePropagator β ω t s v).1 ^ 2 + (odePropagator β ω t s v).2 ^ 2 +
        2 * ∫ τ in s..t, ω ^ 2 * (1 + τ) ^ (-β) * (odePropagator β ω τ s v).2 ^ 2 =
      ω ^ 2 * v.1 ^ 2 + v.2 ^ 2 := by
  let y : ℝ → ℝ := fun τ ↦ (odePropagator β ω τ s v).1
  let z : ℝ → ℝ := fun τ ↦ (odePropagator β ω τ s v).2
  let E : ℝ → ℝ := fun τ ↦ ω ^ 2 * y τ ^ 2 + z τ ^ 2
  have hy_deriv (τ : ℝ) : HasDerivAt y (z τ) τ := hasDerivAt_odePropagator_fst β ω s v τ
  have hz_deriv (τ : ℝ) :
      HasDerivAt z (-(ω ^ 2) * y τ - ω ^ 2 * dampingCoeff β τ * z τ) τ :=
    hasDerivAt_odePropagator_snd β ω s v τ
  have hE_deriv (τ : ℝ) :
      HasDerivAt E (-(2 * (ω ^ 2 * dampingCoeff β τ * z τ ^ 2))) τ := by
    have h1 := ((hy_deriv τ).pow 2).const_mul (ω ^ 2)
    have h2 := (hz_deriv τ).pow 2
    exact (h1.add h2).congr_deriv (by ring)
  have hcont_integrand :
      Continuous (fun τ ↦ -(2 * (ω ^ 2 * dampingCoeff β τ * z τ ^ 2))) := by
    have hz_cont : Continuous z :=
      ((continuous_odeEntry10_time β ω s).mul continuous_const).add
        ((continuous_odeEntry11_time β ω s).mul continuous_const)
    exact ((continuous_const.mul (continuous_dampingCoeff β)).mul (hz_cont.pow 2)).const_mul _
      |>.neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hE_deriv τ) (hcont_integrand.intervalIntegrable s t)
  have hcongr :
      ∫ τ in s..t, -(2 * (ω ^ 2 * dampingCoeff β τ * z τ ^ 2)) =
        -(2 * ∫ τ in s..t, ω ^ 2 * (1 + τ) ^ (-β) * z τ ^ 2) := by
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
    congr 2
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hst] at hτ
    rw [dampingCoeff_eq_of_nonneg β (hs.trans hτ.1)]
  rw [hcongr] at hftc
  have hEs : E s = ω ^ 2 * v.1 ^ 2 + v.2 ^ 2 := by simp [E, y, z]
  linarith

/-- Frequency-wise energy monotonicity `ω² y(t)² + z(t)² ≤ ω² y₀² + z₀²` for `0 ≤ s ≤ t`. -/
theorem energy_odePropagator_le (β ω : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (v : ℝ × ℝ) :
    ω ^ 2 * (odePropagator β ω t s v).1 ^ 2 + (odePropagator β ω t s v).2 ^ 2 ≤
      ω ^ 2 * v.1 ^ 2 + v.2 ^ 2 := by
  have hint :
      0 ≤ ∫ τ in s..t, ω ^ 2 * (1 + τ) ^ (-β) * (odePropagator β ω τ s v).2 ^ 2 := by
    refine intervalIntegral.integral_nonneg hst fun τ hτ ↦ ?_
    have h1 : 0 ≤ (1 + τ) ^ (-β) := Real.rpow_nonneg (by linarith [hs, hτ.1]) (-β)
    positivity
  linarith [energy_odePropagator_add_integral β ω hs hst v]

/-- `|m₀₀(t, s, ω)| ≤ 1` for all `0 ≤ s ≤ t` and all `ω : ℝ`. -/
theorem abs_odeEntry00_le_one (β ω : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |odeEntry00 β ω t s| ≤ 1 := by
  by_cases hω : ω = 0
  · subst hω; simp
  · have hE := energy_odePropagator_le β ω hs hst (1, 0)
    simp only [odePropagator_apply_fst, mul_one, mul_zero, add_zero,
      odePropagator_apply_snd, zero_pow two_ne_zero] at hE
    have h1 : ω ^ 2 * odeEntry00 β ω t s ^ 2 ≤ ω ^ 2 := by
      linarith [sq_nonneg (odeEntry10 β ω t s)]
    have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
    have hsq : odeEntry00 β ω t s ^ 2 ≤ 1 := by nlinarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- `|ω * m₀₁(t, s, ω)| ≤ 1` for all `0 ≤ s ≤ t` and all `ω : ℝ`. -/
theorem mul_abs_odeEntry01_le_one (β ω : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |ω * odeEntry01 β ω t s| ≤ 1 := by
  have hE := energy_odePropagator_le β ω hs hst (0, 1)
  simp only [odePropagator_apply_fst, mul_zero, mul_one, zero_add,
    odePropagator_apply_snd, zero_pow two_ne_zero, one_pow] at hE
  have hsq : (ω * odeEntry01 β ω t s) ^ 2 ≤ 1 := by
    rw [mul_pow]
    linarith [sq_nonneg (odeEntry11 β ω t s)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- `|m₁₀(t, s, ω)| ≤ |ω|` for all `0 ≤ s ≤ t` and all `ω : ℝ`. -/
theorem abs_odeEntry10_le (β ω : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |odeEntry10 β ω t s| ≤ |ω| := by
  have hE := energy_odePropagator_le β ω hs hst (1, 0)
  simp only [odePropagator_apply_fst, mul_one, mul_zero, add_zero,
    odePropagator_apply_snd, zero_pow two_ne_zero] at hE
  have hsq : odeEntry10 β ω t s ^ 2 ≤ ω ^ 2 := by
    linarith [mul_nonneg (sq_nonneg ω) (sq_nonneg (odeEntry00 β ω t s))]
  exact sq_le_sq.mp hsq

/-- `|m₁₁(t, s, ω)| ≤ 1` for all `0 ≤ s ≤ t` and all `ω : ℝ`. -/
theorem abs_odeEntry11_le_one (β ω : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |odeEntry11 β ω t s| ≤ 1 := by
  have hE := energy_odePropagator_le β ω hs hst (0, 1)
  simp only [odePropagator_apply_fst, mul_zero, mul_one, zero_add,
    odePropagator_apply_snd, zero_pow two_ne_zero, one_pow] at hE
  have hsq : odeEntry11 β ω t s ^ 2 ≤ 1 := by
    linarith [mul_nonneg (sq_nonneg ω) (sq_nonneg (odeEntry01 β ω t s))]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- `|m₀₁(t, s, ω)| ≤ t - s` for all `0 ≤ s ≤ t` and all `ω : ℝ`. -/
theorem abs_odeEntry01_le_sub (β ω : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |odeEntry01 β ω t s| ≤ t - s := by
  have hcont := continuous_odeEntry11_time β ω s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_odeEntry01 β ω s τ) (hcont.intervalIntegrable s t)
  rw [odeEntry01_self, sub_zero] at hftc
  rw [← hftc]
  calc |∫ τ in s..t, odeEntry11 β ω τ s|
      ≤ ∫ τ in s..t, |odeEntry11 β ω τ s| :=
        intervalIntegral.abs_integral_le_integral_abs hst
    _ ≤ ∫ _ in s..t, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hst (hcont.abs.intervalIntegrable s t)
          intervalIntegrable_const fun τ hτ ↦ abs_odeEntry11_le_one β ω hs hτ.1
    _ = t - s := by simp

/-- `|m₀₀(t, s, ω) - 1| ≤ |ω| * (t - s)` for all `0 ≤ s ≤ t` and all `ω : ℝ`. -/
theorem abs_odeEntry00_sub_one_le (β ω : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |odeEntry00 β ω t s - 1| ≤ |ω| * (t - s) := by
  have hcont := continuous_odeEntry10_time β ω s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_odeEntry00 β ω s τ) (hcont.intervalIntegrable s t)
  rw [odeEntry00_self] at hftc
  rw [← hftc]
  calc |∫ τ in s..t, odeEntry10 β ω τ s|
      ≤ ∫ τ in s..t, |odeEntry10 β ω τ s| :=
        intervalIntegral.abs_integral_le_integral_abs hst
    _ ≤ ∫ _ in s..t, |ω| := by
        refine intervalIntegral.integral_mono_on hst (hcont.abs.intervalIntegrable s t)
          intervalIntegrable_const fun τ hτ ↦ abs_odeEntry10_le β ω hs hτ.1
    _ = |ω| * (t - s) := by simp [mul_comm]

/-- Uniform-in-frequency `H²` damping barrier:
`|m₁₀(t, s, ω)| ≤ max ((1 + s) ^ β) ((1 + t) ^ β)` for all `0 ≤ s ≤ t` and all `ω : ℝ`. -/
theorem abs_odeEntry10_le_max (β ω : ℝ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    |odeEntry10 β ω t s| ≤ max ((1 + s) ^ β) ((1 + t) ^ β) := by
  set K : ℝ := max ((1 + s) ^ β) ((1 + t) ^ β)
  have hs1 : (0 : ℝ) < 1 + s := by linarith
  have ht1 : (0 : ℝ) < 1 + t := by linarith
  have hK : 0 < K := lt_max_of_lt_left (Real.rpow_pos_of_pos hs1 β)
  have hd_low : ∀ τ ∈ Icc s t, K⁻¹ ≤ dampingCoeff β τ := by
    intro τ hτ
    have hτ1 : 0 < 1 + τ := by linarith [hτ.1]
    rw [dampingCoeff_eq_of_nonneg β (hs.trans hτ.1), Real.rpow_neg hτ1.le,
      inv_le_inv₀ hK (Real.rpow_pos_of_pos hτ1 β)]
    rcases le_total 0 β with hβ | hβ
    · exact le_max_of_le_right (Real.rpow_le_rpow hτ1.le (by linarith [hτ.2]) hβ)
    · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos hs1 (by linarith [hτ.1]) hβ)
  let φ : ℝ → ℝ := fun τ ↦ odeEntry10 β ω τ s ^ 2
  have hφ_cont : Continuous φ := (continuous_odeEntry10_time β ω s).pow 2
  obtain ⟨τ₀, hτ₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s, left_mem_Icc.2 hst⟩
    hφ_cont.continuousOn
  suffices h : φ τ₀ ≤ K ^ 2 by
    have ht_le := (hmax (right_mem_Icc.2 hst)).trans h
    exact (sq_le_sq.mp ht_le).trans_eq (abs_of_pos hK)
  by_contra hgt
  push Not at hgt
  have hτ₀_gt : s < τ₀ := by
    rcases eq_or_lt_of_le hτ₀.1 with rfl | hlt
    · simp only [φ, odeEntry10_self, zero_pow two_ne_zero] at hgt
      linarith [sq_nonneg K]
    · exact hlt
  have hφ_deriv : HasDerivAt φ
      (2 * odeEntry10 β ω τ₀ s *
        (-(ω ^ 2) * odeEntry00 β ω τ₀ s - ω ^ 2 * dampingCoeff β τ₀ * odeEntry10 β ω τ₀ s))
      τ₀ :=
    (hasDerivAt_odeEntry10 β ω s τ₀).pow 2 |>.congr_deriv (by ring)
  have hm_abs : K < |odeEntry10 β ω τ₀ s| := by
    have := sq_lt_sq.mp (by simpa [φ, abs_of_pos hK] using hgt)
    simpa [abs_of_pos hK] using this
  have hm00 : |odeEntry00 β ω τ₀ s| ≤ 1 := abs_odeEntry00_le_one β ω hs hτ₀.1
  have hω_ne : ω ≠ 0 := by
    rintro rfl
    simp [φ] at hgt
    linarith [sq_nonneg K]
  have hquad : 2 * odeEntry10 β ω τ₀ s *
      (-(ω ^ 2) * odeEntry00 β ω τ₀ s - ω ^ 2 * dampingCoeff β τ₀ * odeEntry10 β ω τ₀ s) < 0 := by
    have hd := hd_low τ₀ hτ₀
    have h1 : 1 < dampingCoeff β τ₀ * |odeEntry10 β ω τ₀ s| := by
      calc (1 : ℝ) = K⁻¹ * K := (inv_mul_cancel₀ hK.ne').symm
        _ < K⁻¹ * |odeEntry10 β ω τ₀ s| := mul_lt_mul_of_pos_left hm_abs (inv_pos.mpr hK)
        _ ≤ dampingCoeff β τ₀ * |odeEntry10 β ω τ₀ s| :=
            mul_le_mul_of_nonneg_right hd (abs_nonneg _)
    have h2 : |odeEntry00 β ω τ₀ s * odeEntry10 β ω τ₀ s| ≤ |odeEntry10 β ω τ₀ s| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hm00
    have h3 : -odeEntry00 β ω τ₀ s * odeEntry10 β ω τ₀ s ≤ |odeEntry10 β ω τ₀ s| := by
      calc -odeEntry00 β ω τ₀ s * odeEntry10 β ω τ₀ s
          ≤ |(-odeEntry00 β ω τ₀ s) * odeEntry10 β ω τ₀ s| := le_abs_self _
        _ = |odeEntry00 β ω τ₀ s * odeEntry10 β ω τ₀ s| := by rw [neg_mul, abs_neg]
        _ ≤ |odeEntry10 β ω τ₀ s| := h2
    have h4 : |odeEntry10 β ω τ₀ s| < dampingCoeff β τ₀ * odeEntry10 β ω τ₀ s ^ 2 := by
      have hm_pos : 0 < |odeEntry10 β ω τ₀ s| := hK.trans hm_abs
      calc |odeEntry10 β ω τ₀ s| = 1 * |odeEntry10 β ω τ₀ s| := (one_mul _).symm
        _ < (dampingCoeff β τ₀ * |odeEntry10 β ω τ₀ s|) * |odeEntry10 β ω τ₀ s| :=
            mul_lt_mul_of_pos_right h1 hm_pos
        _ = dampingCoeff β τ₀ * odeEntry10 β ω τ₀ s ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω_ne
    have h5 : -odeEntry00 β ω τ₀ s * odeEntry10 β ω τ₀ s -
        dampingCoeff β τ₀ * odeEntry10 β ω τ₀ s ^ 2 < 0 := by linarith
    have heq : 2 * odeEntry10 β ω τ₀ s *
        (-(ω ^ 2) * odeEntry00 β ω τ₀ s - ω ^ 2 * dampingCoeff β τ₀ * odeEntry10 β ω τ₀ s) =
        2 * ω ^ 2 * (-odeEntry00 β ω τ₀ s * odeEntry10 β ω τ₀ s -
          dampingCoeff β τ₀ * odeEntry10 β ω τ₀ s ^ 2) := by ring
    rw [heq]
    exact mul_neg_of_pos_of_neg (mul_pos two_pos hω2) h5
  have hslope := hasDerivAt_iff_tendsto_slope.mp hφ_deriv
  have hev : ∀ᶠ τ in 𝓝[<] τ₀, slope φ τ₀ τ < 0 := by
    have hlt := hslope.eventually (IsOpen.mem_nhds isOpen_Iio hquad)
    exact hlt.filter_mono (nhdsWithin_mono τ₀ fun x (hx : x ∈ Iio τ₀) ↦ ne_of_lt hx)
  have hev_mem : ∀ᶠ τ in 𝓝[<] τ₀, τ ∈ Icc s t := by
    have hs_ev : ∀ᶠ τ in 𝓝[<] τ₀, s < τ :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hτ₀_gt)
    filter_upwards [eventually_mem_nhdsWithin, hs_ev] with τ hlt hgt_s
    exact ⟨hgt_s.le, (le_of_lt hlt).trans hτ₀.2⟩
  obtain ⟨τ, hτ_lt, hτ_slope, hτ_mem⟩ :=
    (eventually_mem_nhdsWithin.and (hev.and hev_mem)).exists
  have hsub_neg : τ - τ₀ < 0 := sub_neg.mpr hτ_lt
  rw [slope_def_field, div_lt_iff_of_neg hsub_neg, zero_mul] at hτ_slope
  have hle_max : φ τ ≤ φ τ₀ := hmax hτ_mem
  linarith

end MatrixPropagator

end Papers.arxiv_2111_01433

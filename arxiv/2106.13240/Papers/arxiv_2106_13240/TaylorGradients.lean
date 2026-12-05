module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sleiman Mhanna, Isam Saedi, Pierluigi
   Mancarella, "Iterative LP-based Methods for the Multiperiod Optimal Electricity and Gas Flow
   Problem", arXiv:2106.13240 (v1), https://arxiv.org/abs/2106.13240, DOI:
   https://doi.org/10.1109/TPWRS.2021.3092760. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2106_13240.AveragePressureConvex
public import Papers.arxiv_2106_13240.GeneralForm
public import Papers.arxiv_2106_13240.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Taylor Linearizations, Coordinate Fréchet Gradients, and Supporting Cuts

Formalization of the first-order Taylor linearizations, exact coordinate Fréchet gradients, and
supporting-halfspace sign analysis underlying Algorithms 1–2 (`(28c)`–`(28f)`) of
`arXiv:2106.13240v1`:

1. **General and MOEGF Taylor linearizations**: `taylorApprox`, `elecFwdTaylor`, `elecRevTaylor`,
   `pipeFlowTaylor`, and `avgPressureTaylor`, plus exact quadratic remainder identities
   `elecFwdResidual_sub_taylor` and `elecRevResidual_sub_taylor`.
2. **Coordinate Fréchet gradients**: `moegfElecGrad` and `moegfGasGrad`, with exact Taylor
   identification (`moegfElecGrad_taylor_inl`, `moegfElecGrad_taylor_inr`,
   `moegfGasGrad_taylor_inl`, `moegfGasGrad_taylor_inr`) and `HasFDerivAt` proofs
   (`hasDerivAt_mul_abs`, `hasFDerivAt_moegfElecGrad`, `hasFDerivAt_moegfGasGrad`).
3. **Supporting-halfspace soundness and sign-convention dichotomy**:
   `elecFwdTaylor_nonneg_of_feasible`, `elecRevTaylor_nonneg_of_feasible`,
   `taylor_halfspace_supporting_of_convex`, `smilp_cut_sign_dichotomy`, and
   `smilp_cut_sign_counterexample`.

## Source correspondence (`arXiv:2106.13240v1`)

* Section V, equations `(28c)`–`(28f)` (``–
  ``) and Algorithm 1 line 5 (`h_i(x^{(k+1)}) < 0`, lines 486–496, 528).

## Formalization Notes

* Algorithm 1 `(28c)`–`(28e)` and line 5: for strengthened-DC branch equations `(1g)`–`(1h)`
  (`g > 0`, `q(θ) = 0.5 g θ^2 + b θ`), under `h_i(p, θ) = p - q(θ)` both `(28c)` (`= r_i ≥ 0`)
  and line 5 (`h_i < 0`) are sign-consistent, whereas `(28d)` (`≤ 0`) cuts off every feasible
  point `(θ, q(θ))` with `θ ≠ θ_κ` (requiring `≥ 0`). Under `h_i(p, θ) = q(θ) - p`, `(28d)` is
  valid but `(28c)` with `r_i ≥ 0` forces `h_i ≥ 0` so line 5 never triggers.
-/

namespace Papers.arxiv_2106_13240

@[expose] public section

open Filter Topology
open scoped BigOperators

section TaylorAndSupportingCuts

/-! ### First-Order Taylor Linearizations, Fréchet Gradients, and Supporting Halfspaces -/

/-- First-order Taylor linearization `h(x^(k)) + ∇h(x^(k))^T (x - x^(k))` in `ℝ^ι`. -/
def taylorApprox {ι : Type*} [Fintype ι] (h : (ι → ℝ) → ℝ)
    (grad : (ι → ℝ) → (ι → ℝ)) (xk x : ι → ℝ) : ℝ :=
  h xk + ∑ j : ι, grad xk j * (x j - xk j)

lemma taylorApprox_def {ι : Type*} [Fintype ι] (h : (ι → ℝ) → ℝ)
    (grad : (ι → ℝ) → (ι → ℝ)) (xk x : ι → ℝ) :
    taylorApprox h grad xk x = h xk + ∑ j : ι, grad xk j * (x j - xk j) := rfl

@[simp]
lemma taylorApprox_self {ι : Type*} [Fintype ι] (h : (ι → ℝ) → ℝ)
    (grad : (ι → ℝ) → (ι → ℝ)) (xk : ι → ℝ) :
    taylorApprox h grad xk xk = h xk := by
  simp [taylorApprox]

/-- Continuous differentiability of `y ↦ y * |y|` at every `x : ℝ`, with derivative `2 * |x|`. -/
theorem hasDerivAt_mul_abs (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y * |y|) (2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun y : ℝ ↦ y * |y|) =ᶠ[𝓝 x] (fun y : ℝ ↦ -(y ^ 2)) := by
      filter_upwards [Iio_mem_nhds hx] with y (hy : y < 0)
      rw [abs_of_neg hy]; ring
    have hd : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-(2 * x ^ (2 - 1))) x := (hasDerivAt_pow 2 x).neg
    rw [abs_of_neg hx]
    simpa [pow_one, mul_neg] using hd.congr_of_eventuallyEq hev
  · rw [abs_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hsq : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [smul_eq_mul, inv_mul_cancel_left₀ ht]
  · have hev : (fun y : ℝ ↦ y * |y|) =ᶠ[𝓝 x] (fun y : ℝ ↦ y ^ 2) := by
      filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      rw [abs_of_pos hy]; ring
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    rw [abs_of_pos hx]
    simpa [pow_one] using hd.congr_of_eventuallyEq hev

/-- First-order Taylor linearization of the forward branch residual `elecFwdResidual net · e t`
around reference dispatch `xk`: `r^k + (p - p^k) - (g θ^k + b)(θ - θ^k)`. -/
def elecFwdTaylor {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (xk x : MoegfDispatch net) (e : L) (t : Fin net.horizon) : ℝ :=
  elecFwdResidual net xk e t + (x.pFwd e t - xk.pFwd e t) -
    (net.gLineFwd e * branchAngleDiff net xk e t + net.bLineFwd e) *
      (branchAngleDiff net x e t - branchAngleDiff net xk e t)

lemma elecFwdTaylor_def {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (xk x : MoegfDispatch net) (e : L) (t : Fin net.horizon) :
    elecFwdTaylor net xk x e t =
      elecFwdResidual net xk e t + (x.pFwd e t - xk.pFwd e t) -
        (net.gLineFwd e * branchAngleDiff net xk e t + net.bLineFwd e) *
          (branchAngleDiff net x e t - branchAngleDiff net xk e t) := rfl

/-- First-order Taylor linearization of the reverse branch residual `elecRevResidual net · e t`
around reference dispatch `xk`: `r^k + (p - p^k) - (g θ^k - b)(θ - θ^k)`. -/
def elecRevTaylor {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (xk x : MoegfDispatch net) (e : L) (t : Fin net.horizon) : ℝ :=
  elecRevResidual net xk e t + (x.pRev e t - xk.pRev e t) -
    (net.gLineRev e * branchAngleDiff net xk e t - net.bLineRev e) *
      (branchAngleDiff net x e t - branchAngleDiff net xk e t)

lemma elecRevTaylor_def {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (xk x : MoegfDispatch net) (e : L) (t : Fin net.horizon) :
    elecRevTaylor net xk x e t =
      elecRevResidual net xk e t + (x.pRev e t - xk.pRev e t) -
        (net.gLineRev e * branchAngleDiff net xk e t - net.bLineRev e) *
          (branchAngleDiff net x e t - branchAngleDiff net xk e t) := rfl

/-- First-order Taylor linearization of the Weymouth pipeline flow residual
`pipeFlowResidual net · e t` around reference dispatch `xk`. -/
def pipeFlowTaylor {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (xk x : MoegfDispatch net) (e : P) (t : Fin net.horizon) : ℝ :=
  pipeFlowResidual net xk e t +
    2 * |xk.phiPipe e t| * (x.phiPipe e t - xk.phiPipe e t) -
    2 * net.weymouthPhi e * xk.wp (net.pipeFrom e) t *
      (x.wp (net.pipeFrom e) t - xk.wp (net.pipeFrom e) t) +
    2 * net.weymouthPhi e * xk.wp (net.pipeTo e) t *
      (x.wp (net.pipeTo e) t - xk.wp (net.pipeTo e) t)

lemma pipeFlowTaylor_def {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (xk x : MoegfDispatch net) (e : P) (t : Fin net.horizon) :
    pipeFlowTaylor net xk x e t =
      pipeFlowResidual net xk e t +
        2 * |xk.phiPipe e t| * (x.phiPipe e t - xk.phiPipe e t) -
        2 * net.weymouthPhi e * xk.wp (net.pipeFrom e) t *
          (x.wp (net.pipeFrom e) t - xk.wp (net.pipeFrom e) t) +
        2 * net.weymouthPhi e * xk.wp (net.pipeTo e) t *
          (x.wp (net.pipeTo e) t - xk.wp (net.pipeTo e) t) := rfl

/-- First-order Taylor linearization of the average-pressure residual
`avgPressureResidual net · e t` around reference dispatch `xk`. -/
noncomputable def avgPressureTaylor {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (xk x : MoegfDispatch net) (e : P) (t : Fin net.horizon) : ℝ :=
  let pm := xk.wp (net.pipeFrom e) t
  let pn := xk.wp (net.pipeTo e) t
  avgPressureResidual net xk e t +
    (x.wpAvg e t - xk.wpAvg e t) -
    (2 / 3 : ℝ) *
      ((1 - pn ^ 2 / (pm + pn) ^ 2) * (x.wp (net.pipeFrom e) t - pm) +
        (1 - pm ^ 2 / (pm + pn) ^ 2) * (x.wp (net.pipeTo e) t - pn))

lemma avgPressureTaylor_def {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (xk x : MoegfDispatch net) (e : P) (t : Fin net.horizon) :
    avgPressureTaylor net xk x e t =
      avgPressureResidual net xk e t +
        (x.wpAvg e t - xk.wpAvg e t) -
        (2 / 3 : ℝ) *
          ((1 - xk.wp (net.pipeTo e) t ^ 2 /
              (xk.wp (net.pipeFrom e) t + xk.wp (net.pipeTo e) t) ^ 2) *
              (x.wp (net.pipeFrom e) t - xk.wp (net.pipeFrom e) t) +
            (1 - xk.wp (net.pipeFrom e) t ^ 2 /
              (xk.wp (net.pipeFrom e) t + xk.wp (net.pipeTo e) t) ^ 2) *
              (x.wp (net.pipeTo e) t - xk.wp (net.pipeTo e) t)) := rfl

/-- Exact second-order remainder identity for the forward strengthened-DC Taylor expansion:
`elecFwdResidual x - elecFwdTaylor xk x = -0.5 * g * (θ - θ_k)^2`. -/
theorem elecFwdResidual_sub_taylor {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (xk x : MoegfDispatch net) (e : L) (t : Fin net.horizon) :
    elecFwdResidual net x e t - elecFwdTaylor net xk x e t =
      -0.5 * net.gLineFwd e *
        (branchAngleDiff net x e t - branchAngleDiff net xk e t) ^ 2 := by
  simp only [elecFwdResidual_def, elecFwdTaylor]
  ring

/-- Exact second-order remainder identity for the reverse strengthened-DC Taylor expansion:
`elecRevResidual x - elecRevTaylor xk x = -0.5 * g * (θ - θ_k)^2`. -/
theorem elecRevResidual_sub_taylor {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (xk x : MoegfDispatch net) (e : L) (t : Fin net.horizon) :
    elecRevResidual net x e t - elecRevTaylor net xk x e t =
      -0.5 * net.gLineRev e *
        (branchAngleDiff net x e t - branchAngleDiff net xk e t) ^ 2 := by
  simp only [elecRevResidual_def, elecRevTaylor]
  ring

/-- Soundness of the supporting halfspace for forward active-power flow: when `0 ≤ gLineFwd e`,
every dispatch satisfying `elecFwdResidual net x e t = 0` obeys `0 ≤ elecFwdTaylor net xk x e t`
for any linearization point `xk`. -/
theorem elecFwdTaylor_nonneg_of_feasible {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S) (xk x : MoegfDispatch net)
    (e : L) (t : Fin net.horizon) (hg : 0 ≤ net.gLineFwd e)
    (hfeas : elecFwdResidual net x e t = 0) :
    0 ≤ elecFwdTaylor net xk x e t := by
  have hid := elecFwdResidual_sub_taylor net xk x e t
  rw [hfeas] at hid
  nlinarith [sq_nonneg (branchAngleDiff net x e t - branchAngleDiff net xk e t)]

/-- Soundness of the supporting halfspace for reverse active-power flow: when `0 ≤ gLineRev e`,
every dispatch satisfying `elecRevResidual net x e t = 0` obeys `0 ≤ elecRevTaylor net xk x e t`
for any linearization point `xk`. -/
theorem elecRevTaylor_nonneg_of_feasible {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S) (xk x : MoegfDispatch net)
    (e : L) (t : Fin net.horizon) (hg : 0 ≤ net.gLineRev e)
    (hfeas : elecRevResidual net x e t = 0) :
    0 ≤ elecRevTaylor net xk x e t := by
  have hid := elecRevResidual_sub_taylor net xk x e t
  rw [hfeas] at hid
  nlinarith [sq_nonneg (branchAngleDiff net x e t - branchAngleDiff net xk e t)]

/-- Supporting halfspace property of a convex quadratic `q(θ) = 0.5 * g * θ^2 + b * θ`:
for `0 < g`, `q(θ) ≥ q(θ0) + (g θ0 + b)(θ - θ0)`, with strict inequality for `θ ≠ θ0`. -/
theorem taylor_halfspace_supporting_of_convex {g b θ0 θ : ℝ} (hg : 0 < g) :
    0.5 * g * θ0 ^ 2 + b * θ0 + (g * θ0 + b) * (θ - θ0) ≤
      0.5 * g * θ ^ 2 + b * θ ∧
    (θ ≠ θ0 →
      0.5 * g * θ0 ^ 2 + b * θ0 + (g * θ0 + b) * (θ - θ0) <
        0.5 * g * θ ^ 2 + b * θ) := by
  have hid : (0.5 * g * θ ^ 2 + b * θ) -
      (0.5 * g * θ0 ^ 2 + b * θ0 + (g * θ0 + b) * (θ - θ0)) =
      0.5 * g * (θ - θ0) ^ 2 := by ring
  refine ⟨by nlinarith [sq_nonneg (θ - θ0)], fun hne ↦ ?_⟩
  have hsq : 0 < (θ - θ0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  nlinarith

/-- Sign-convention dichotomy for first-order Taylor cuts on `q(θ) = 0.5 * g * θ^2 + b * θ`
(`0 < g`):
1. Under `h(p, θ) = p - q(θ)` (`p = q(θ)` feasible), the reverse halfspace `≤ 0` excludes every
   feasible point `(θ, q(θ))` with `θ ≠ θκ`.
2. Under `h(p, θ) = q(θ) - p`, the linearized equality `h(pk, θk) + ∇h(pk, θk)^T (x - xk) = r`
   with `0 ≤ r` forces `0 ≤ q(θ) - p` (and `0 < q(θ) - p` whenever `θ ≠ θk`), so the strict
   negative-residual trigger `h < 0` never fires. -/
theorem smilp_cut_sign_dichotomy {g b : ℝ} (hg : 0 < g) :
    (∀ θκ θ p : ℝ, p = 0.5 * g * θ ^ 2 + b * θ → θ ≠ θκ →
      0 < (p - (0.5 * g * θκ ^ 2 + b * θκ)) - (g * θκ + b) * (θ - θκ)) ∧
    (∀ θk pk θ p r : ℝ, 0 ≤ r →
      (0.5 * g * θk ^ 2 + b * θk - pk) + (g * θk + b) * (θ - θk) - (p - pk) = r →
      0 ≤ (0.5 * g * θ ^ 2 + b * θ) - p ∧
        (θ ≠ θk → 0 < (0.5 * g * θ ^ 2 + b * θ) - p)) := by
  constructor
  · intro θκ θ p hp hne
    have hlt := (taylor_halfspace_supporting_of_convex (b := b) hg (θ0 := θκ) (θ := θ)).2 hne
    linarith
  · intro θk pk θ p r hr hlin
    have hsup := taylor_halfspace_supporting_of_convex (b := b) hg (θ0 := θk) (θ := θ)
    exact ⟨by linarith [hsup.1], fun hne ↦ by linarith [hsup.2 hne]⟩

/-- Concrete counterexample on `sampleNetwork` (`g = 2`, `b = 10`): `(θ, p) = (1, 11)` is the exact
feasible forward branch operating point of `sampleDispatch`, yet its Taylor linearization around
`θ = 0, p = 0` evaluates to `1 > 0`, violating any `≤ 0` cut inequality. -/
theorem smilp_cut_sign_counterexample :
    (∀ t : Fin sampleNetwork.horizon,
      elecFwdResidual sampleNetwork sampleDispatch 0 t = 0) ∧
    ∃ t0 : Fin sampleNetwork.horizon,
      (let x0 : MoegfDispatch sampleNetwork :=
        { sampleDispatch with theta := fun _ _ ↦ 0, pFwd := fun _ _ ↦ 0 }
       1 ≤ elecFwdTaylor sampleNetwork x0 sampleDispatch 0 t0) := by
  have hhor : sampleNetwork.horizon = 2 := sampleNetwork_pipe_eval.1
  let t0 : Fin sampleNetwork.horizon := ⟨0, by rw [hhor]; norm_num⟩
  refine ⟨fun t ↦ isMoegfFeasible_sampleDispatch.elec.pFwd_eq 0 t, t0, ?_⟩
  dsimp only
  have h1 : elecFwdResidual sampleNetwork
      { sampleDispatch with theta := fun _ _ ↦ 0, pFwd := fun _ _ ↦ 0 } 0 t0 = 0 := by
    rw [elecFwdResidual_def]
    have hg : sampleNetwork.gLineFwd 0 = 2 := rfl
    have hb : sampleNetwork.bLineFwd 0 = 10 := rfl
    have hd : branchAngleDiff sampleNetwork
        { sampleDispatch with theta := fun _ _ ↦ 0, pFwd := fun _ _ ↦ 0 } 0 t0 = 0 := by
      rw [branchAngleDiff_def]; simp
    rw [hg, hb, hd]
    change (0 : ℝ) - (0.5 * 2 * 0 ^ 2 + 10 * 0) = 0
    ring
  rw [elecFwdTaylor, h1]
  have hg : sampleNetwork.gLineFwd 0 = 2 := rfl
  have hb : sampleNetwork.bLineFwd 0 = 10 := rfl
  have hp : sampleDispatch.pFwd 0 t0 = 11 := rfl
  have hd0 : branchAngleDiff sampleNetwork
      { sampleDispatch with theta := fun _ _ ↦ 0, pFwd := fun _ _ ↦ 0 } 0 t0 = 0 := by
    rw [branchAngleDiff_def]; simp
  have hd1 : branchAngleDiff sampleNetwork sampleDispatch 0 t0 = 1 := by
    rw [branchAngleDiff_def]
    have hf : sampleNetwork.fromBus 0 = 0 := rfl
    have ht : sampleNetwork.toBus 0 = 1 := rfl
    rw [hf, ht]
    change (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) -
      (if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = 1
    simp
  rw [hg, hb, hp, hd0, hd1]
  change 0 + (11 - 0) - (2 * 0 + 10) * (1 - 0) ≥ 1
  norm_num

/-- Explicit coordinate gradient of the electrical branch residuals `(moegfGeneralMinlp net).hElec`
on `MoegfCoord`. -/
noncomputable def moegfElecGrad {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (idx : L × Fin net.horizon ⊕ L × Fin net.horizon)
    (v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) :
    MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ :=
  let xk := MoegfDispatch.ofCoord net v
  match idx with
  | Sum.inl (e, t) =>
    let slope := net.gLineFwd e * branchAngleDiff net xk e t + net.bLineFwd e
    fun
    | .pFwd e' t' =>
        @ite ℝ (e' = e ∧ t' = t) (Classical.propDecidable _) 1 0
    | .theta i' t' =>
        @ite ℝ (t' = t) (Classical.propDecidable _)
          ((-@ite ℝ (i' = net.fromBus e) (Classical.propDecidable _) slope 0) +
            @ite ℝ (i' = net.toBus e) (Classical.propDecidable _) slope 0) 0
    | _ => 0
  | Sum.inr (e, t) =>
    let slope := net.gLineRev e * branchAngleDiff net xk e t - net.bLineRev e
    fun
    | .pRev e' t' =>
        @ite ℝ (e' = e ∧ t' = t) (Classical.propDecidable _) 1 0
    | .theta i' t' =>
        @ite ℝ (t' = t) (Classical.propDecidable _)
          ((-@ite ℝ (i' = net.fromBus e) (Classical.propDecidable _) slope 0) +
            @ite ℝ (i' = net.toBus e) (Classical.propDecidable _) slope 0) 0
    | _ => 0

/-- Explicit coordinate gradient of the nonlinear gas residuals `(moegfGeneralMinlp net).hGas`
(Weymouth pipeline flow and rational average pressure) on `MoegfCoord`. -/
noncomputable def moegfGasGrad {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (idx : P × Fin net.horizon ⊕ P × Fin net.horizon)
    (v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) :
    MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ :=
  let xk := MoegfDispatch.ofCoord net v
  match idx with
  | Sum.inl (e, t) =>
    let pm := xk.wp (net.pipeFrom e) t
    let pn := xk.wp (net.pipeTo e) t
    let gm := -2 * net.weymouthPhi e * pm
    let gn := 2 * net.weymouthPhi e * pn
    fun
    | .phiPipe e' t' =>
        @ite ℝ (e' = e ∧ t' = t) (Classical.propDecidable _) (2 * |xk.phiPipe e t|) 0
    | .wp m' t' =>
        @ite ℝ (t' = t) (Classical.propDecidable _)
          ((@ite ℝ (m' = net.pipeFrom e) (Classical.propDecidable _) gm 0) +
            @ite ℝ (m' = net.pipeTo e) (Classical.propDecidable _) gn 0) 0
    | _ => 0
  | Sum.inr (e, t) =>
    let pm := xk.wp (net.pipeFrom e) t
    let pn := xk.wp (net.pipeTo e) t
    let gm := -(2 / 3 : ℝ) * (1 - pn ^ 2 / (pm + pn) ^ 2)
    let gn := -(2 / 3 : ℝ) * (1 - pm ^ 2 / (pm + pn) ^ 2)
    fun
    | .wpAvg e' t' =>
        @ite ℝ (e' = e ∧ t' = t) (Classical.propDecidable _) 1 0
    | .wp m' t' =>
        @ite ℝ (t' = t) (Classical.propDecidable _)
          ((@ite ℝ (m' = net.pipeFrom e) (Classical.propDecidable _) gm 0) +
            @ite ℝ (m' = net.pipeTo e) (Classical.propDecidable _) gn 0) 0
    | _ => 0

private lemma sum_ite_pair_eq {α : Type*} {H : ℕ} [Fintype α]
    (a : α) (t : Fin H) (c : ℝ) (g : α → Fin H → ℝ) :
    (∑ x : α, ∑ s : Fin H,
      (@ite ℝ (x = a ∧ s = t) (Classical.propDecidable _) c 0) * g x s) = c * g a t := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hs; simp [hs]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  · intro x _ hx
    exact Finset.sum_eq_zero fun s _ ↦ by simp [hx]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma sum_two_node_grad {B : Type*} {H : ℕ} [Fintype B]
    (iFrom iTo : B) (t : Fin H) (cFrom cTo : ℝ) (d : B → Fin H → ℝ) :
    (∑ i : B, ∑ s : Fin H,
      (@ite ℝ (s = t) (Classical.propDecidable _)
        ((@ite ℝ (i = iFrom) (Classical.propDecidable _) cFrom 0) +
          @ite ℝ (i = iTo) (Classical.propDecidable _) cTo 0) 0) * d i s) =
      cFrom * d iFrom t + cTo * d iTo t := by
  have hs : ∀ i : B, (∑ s : Fin H,
      (@ite ℝ (s = t) (Classical.propDecidable _)
        ((@ite ℝ (i = iFrom) (Classical.propDecidable _) cFrom 0) +
          @ite ℝ (i = iTo) (Classical.propDecidable _) cTo 0) 0) * d i s) =
      ((@ite ℝ (i = iFrom) (Classical.propDecidable _) cFrom 0) +
        @ite ℝ (i = iTo) (Classical.propDecidable _) cTo 0) * d i t := by
    intro i
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hne; simp [hne]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  simp_rw [hs, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single iFrom]
    · simp
    · intro i _ hi; simp [hi]
    · intro hi; exact absurd (Finset.mem_univ iFrom) hi
  · rw [Finset.sum_eq_single iTo]
    · simp
    · intro i _ hi; simp [hi]
    · intro hi; exact absurd (Finset.mem_univ iTo) hi

private lemma sum_theta_angle_grad {B : Type*} {H : ℕ} [Fintype B]
    (iFrom iTo : B) (t : Fin H) (slope : ℝ) (d : B → Fin H → ℝ) :
    (∑ i : B, ∑ s : Fin H,
      (@ite ℝ (s = t) (Classical.propDecidable _)
        ((-@ite ℝ (i = iFrom) (Classical.propDecidable _) slope 0) +
          @ite ℝ (i = iTo) (Classical.propDecidable _) slope 0) 0) * d i s) =
      -slope * (d iFrom t - d iTo t) := by
  have heq : (∑ i : B, ∑ s : Fin H,
      (@ite ℝ (s = t) (Classical.propDecidable _)
        ((-@ite ℝ (i = iFrom) (Classical.propDecidable _) slope 0) +
          @ite ℝ (i = iTo) (Classical.propDecidable _) slope 0) 0) * d i s) =
      ∑ i : B, ∑ s : Fin H,
        (@ite ℝ (s = t) (Classical.propDecidable _)
          ((@ite ℝ (i = iFrom) (Classical.propDecidable _) (-slope) 0) +
            @ite ℝ (i = iTo) (Classical.propDecidable _) slope 0) 0) * d i s := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    split_ifs <;> ring
  rw [heq, sum_two_node_grad iFrom iTo t (-slope) slope d]
  ring

/-- `taylorApprox` of `(moegfGeneralMinlp net).hElec (Sum.inl (e, t))` with `moegfElecGrad`
coincides identically with `elecFwdTaylor`. -/
theorem moegfElecGrad_taylor_inl {B L Gg Gng N P C R S : Type*}
    [Fintype B] [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype N] [Fintype P]
    [Fintype C] [Fintype R] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (e : L) (t : Fin net.horizon)
    (vk v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) :
    taylorApprox ((moegfGeneralMinlp net).hElec (Sum.inl (e, t)))
      (moegfElecGrad net (Sum.inl (e, t))) vk v =
      elecFwdTaylor net (MoegfDispatch.ofCoord net vk) (MoegfDispatch.ofCoord net v) e t := by
  rw [taylorApprox_def, moegfGeneralMinlp_hElec_inl, sum_moegfCoord]
  simp only [moegfElecGrad, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [sum_ite_pair_eq e t 1 (fun e' t' ↦ v (.pFwd e' t') - vk (.pFwd e' t')),
    sum_theta_angle_grad (net.fromBus e) (net.toBus e) t
      (net.gLineFwd e * branchAngleDiff net (MoegfDispatch.ofCoord net vk) e t + net.bLineFwd e)
      (fun i' t' ↦ v (.theta i' t') - vk (.theta i' t'))]
  simp only [elecFwdTaylor, branchAngleDiff_def, MoegfDispatch.ofCoord_pFwd,
    MoegfDispatch.ofCoord_theta]
  ring

/-- `taylorApprox` of `(moegfGeneralMinlp net).hElec (Sum.inr (e, t))` with `moegfElecGrad`
coincides identically with `elecRevTaylor`. -/
theorem moegfElecGrad_taylor_inr {B L Gg Gng N P C R S : Type*}
    [Fintype B] [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype N] [Fintype P]
    [Fintype C] [Fintype R] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (e : L) (t : Fin net.horizon)
    (vk v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) :
    taylorApprox ((moegfGeneralMinlp net).hElec (Sum.inr (e, t)))
      (moegfElecGrad net (Sum.inr (e, t))) vk v =
      elecRevTaylor net (MoegfDispatch.ofCoord net vk) (MoegfDispatch.ofCoord net v) e t := by
  rw [taylorApprox_def, moegfGeneralMinlp_hElec_inr, sum_moegfCoord]
  simp only [moegfElecGrad, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [sum_ite_pair_eq e t 1 (fun e' t' ↦ v (.pRev e' t') - vk (.pRev e' t')),
    sum_theta_angle_grad (net.fromBus e) (net.toBus e) t
      (net.gLineRev e * branchAngleDiff net (MoegfDispatch.ofCoord net vk) e t - net.bLineRev e)
      (fun i' t' ↦ v (.theta i' t') - vk (.theta i' t'))]
  simp only [elecRevTaylor, branchAngleDiff_def, MoegfDispatch.ofCoord_pRev,
    MoegfDispatch.ofCoord_theta]
  ring

/-- `taylorApprox` of `(moegfGeneralMinlp net).hGas (Sum.inl (e, t))` with `moegfGasGrad`
coincides identically with `pipeFlowTaylor`. -/
theorem moegfGasGrad_taylor_inl {B L Gg Gng N P C R S : Type*}
    [Fintype B] [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype N] [Fintype P]
    [Fintype C] [Fintype R] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (e : P) (t : Fin net.horizon)
    (vk v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) :
    taylorApprox ((moegfGeneralMinlp net).hGas (Sum.inl (e, t)))
      (moegfGasGrad net (Sum.inl (e, t))) vk v =
      pipeFlowTaylor net (MoegfDispatch.ofCoord net vk) (MoegfDispatch.ofCoord net v) e t := by
  rw [taylorApprox_def, moegfGeneralMinlp_hGas_inl, sum_moegfCoord]
  simp only [moegfGasGrad, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [sum_ite_pair_eq e t (2 * |(MoegfDispatch.ofCoord net vk).phiPipe e t|)
      (fun e' t' ↦ v (.phiPipe e' t') - vk (.phiPipe e' t')),
    sum_two_node_grad (net.pipeFrom e) (net.pipeTo e) t
      (-2 * net.weymouthPhi e * (MoegfDispatch.ofCoord net vk).wp (net.pipeFrom e) t)
      (2 * net.weymouthPhi e * (MoegfDispatch.ofCoord net vk).wp (net.pipeTo e) t)
      (fun m' t' ↦ v (.wp m' t') - vk (.wp m' t'))]
  simp only [pipeFlowTaylor, MoegfDispatch.ofCoord_phiPipe, MoegfDispatch.ofCoord_wp]
  ring

/-- `taylorApprox` of `(moegfGeneralMinlp net).hGas (Sum.inr (e, t))` with `moegfGasGrad`
coincides identically with `avgPressureTaylor`. -/
theorem moegfGasGrad_taylor_inr {B L Gg Gng N P C R S : Type*}
    [Fintype B] [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype N] [Fintype P]
    [Fintype C] [Fintype R] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (e : P) (t : Fin net.horizon)
    (vk v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) :
    taylorApprox ((moegfGeneralMinlp net).hGas (Sum.inr (e, t)))
      (moegfGasGrad net (Sum.inr (e, t))) vk v =
      avgPressureTaylor net (MoegfDispatch.ofCoord net vk) (MoegfDispatch.ofCoord net v) e t := by
  rw [taylorApprox_def, moegfGeneralMinlp_hGas_inr, sum_moegfCoord]
  simp only [moegfGasGrad, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [sum_ite_pair_eq e t 1 (fun e' t' ↦ v (.wpAvg e' t') - vk (.wpAvg e' t')),
    sum_two_node_grad (net.pipeFrom e) (net.pipeTo e) t
      (-(2 / 3 : ℝ) * (1 - (MoegfDispatch.ofCoord net vk).wp (net.pipeTo e) t ^ 2 /
        ((MoegfDispatch.ofCoord net vk).wp (net.pipeFrom e) t +
          (MoegfDispatch.ofCoord net vk).wp (net.pipeTo e) t) ^ 2))
      (-(2 / 3 : ℝ) * (1 - (MoegfDispatch.ofCoord net vk).wp (net.pipeFrom e) t ^ 2 /
        ((MoegfDispatch.ofCoord net vk).wp (net.pipeFrom e) t +
          (MoegfDispatch.ofCoord net vk).wp (net.pipeTo e) t) ^ 2))
      (fun m' t' ↦ v (.wp m' t') - vk (.wp m' t'))]
  simp only [avgPressureTaylor, MoegfDispatch.ofCoord_wpAvg, MoegfDispatch.ofCoord_wp]
  ring

/-- Exact Fréchet derivative verification for `moegfElecGrad` at every coordinate vector `vk`. -/
theorem hasFDerivAt_moegfElecGrad {B L Gg Gng N P C R S : Type*}
    [Fintype B] [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype N] [Fintype P]
    [Fintype C] [Fintype R] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (idx : L × Fin net.horizon ⊕ L × Fin net.horizon)
    (vk : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) :
    HasFDerivAt ((moegfGeneralMinlp net).hElec idx)
      (∑ j : MoegfCoord B L Gg Gng N P C R S net.horizon,
        moegfElecGrad net idx vk j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j) vk := by
  let projC := fun c : MoegfCoord B L Gg Gng N P C R S net.horizon ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) c
  rcases idx with ⟨e, t⟩ | ⟨e, t⟩
  · have hfn : (moegfGeneralMinlp net).hElec (Sum.inl (e, t)) =
        fun v ↦ v (.pFwd e t) -
          (0.5 * net.gLineFwd e * (v (.theta (net.fromBus e) t) - v (.theta (net.toBus e) t)) ^ 2 +
            net.bLineFwd e * (v (.theta (net.fromBus e) t) - v (.theta (net.toBus e) t))) := by
      ext v
      simp [moegfGeneralMinlp_hElec_inl, elecFwdResidual_def, branchAngleDiff_def]
    rw [hfn]
    let dθ : (MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) →L[ℝ] ℝ :=
      projC (.theta (net.fromBus e) t) - projC (.theta (net.toBus e) t)
    have hdθ : HasFDerivAt (fun v ↦ v (.theta (net.fromBus e) t) - v (.theta (net.toBus e) t))
        dθ vk := dθ.hasFDerivAt
    have hsq : HasFDerivAt
        (fun v ↦ (v (.theta (net.fromBus e) t) - v (.theta (net.toBus e) t)) ^ 2)
        ((2 * (vk (.theta (net.fromBus e) t) - vk (.theta (net.toBus e) t))) • dθ) vk := by
      have hd := (hasDerivAt_pow 2 (vk (.theta (net.fromBus e) t) -
        vk (.theta (net.toBus e) t))).hasFDerivAt.comp vk hdθ
      refine hd.congr_fderiv ?_
      ext w; simp [pow_one, smul_eq_mul, mul_comm]
    have hcomb := (projC (.pFwd e t)).hasFDerivAt.sub
      ((hsq.const_mul (0.5 * net.gLineFwd e)).add (hdθ.const_mul (net.bLineFwd e)))
    refine hcomb.congr_fderiv ?_
    ext w
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
      sum_apply, smul_eq_mul, dθ, projC]
    rw [sum_moegfCoord]
    simp only [moegfElecGrad, branchAngleDiff_def, MoegfDispatch.ofCoord_theta,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [sum_ite_pair_eq e t 1 (fun e' t' ↦ w (.pFwd e' t')),
      sum_theta_angle_grad (net.fromBus e) (net.toBus e) t
        (net.gLineFwd e * (vk (.theta (net.fromBus e) t) - vk (.theta (net.toBus e) t)) +
          net.bLineFwd e)
        (fun i' t' ↦ w (.theta i' t'))]
    ring
  · have hfn : (moegfGeneralMinlp net).hElec (Sum.inr (e, t)) =
        fun v ↦ v (.pRev e t) -
          (0.5 * net.gLineRev e * (v (.theta (net.fromBus e) t) - v (.theta (net.toBus e) t)) ^ 2 -
            net.bLineRev e * (v (.theta (net.fromBus e) t) - v (.theta (net.toBus e) t))) := by
      ext v
      simp [moegfGeneralMinlp_hElec_inr, elecRevResidual_def, branchAngleDiff_def]
    rw [hfn]
    let dθ : (MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) →L[ℝ] ℝ :=
      projC (.theta (net.fromBus e) t) - projC (.theta (net.toBus e) t)
    have hdθ : HasFDerivAt (fun v ↦ v (.theta (net.fromBus e) t) - v (.theta (net.toBus e) t))
        dθ vk := dθ.hasFDerivAt
    have hsq : HasFDerivAt
        (fun v ↦ (v (.theta (net.fromBus e) t) - v (.theta (net.toBus e) t)) ^ 2)
        ((2 * (vk (.theta (net.fromBus e) t) - vk (.theta (net.toBus e) t))) • dθ) vk := by
      have hd := (hasDerivAt_pow 2 (vk (.theta (net.fromBus e) t) -
        vk (.theta (net.toBus e) t))).hasFDerivAt.comp vk hdθ
      refine hd.congr_fderiv ?_
      ext w; simp [pow_one, smul_eq_mul, mul_comm]
    have hcomb := (projC (.pRev e t)).hasFDerivAt.sub
      ((hsq.const_mul (0.5 * net.gLineRev e)).sub (hdθ.const_mul (net.bLineRev e)))
    refine hcomb.congr_fderiv ?_
    ext w
    simp only [sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
      sum_apply, smul_eq_mul, dθ, projC]
    rw [sum_moegfCoord]
    simp only [moegfElecGrad, branchAngleDiff_def, MoegfDispatch.ofCoord_theta,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [sum_ite_pair_eq e t 1 (fun e' t' ↦ w (.pRev e' t')),
      sum_theta_angle_grad (net.fromBus e) (net.toBus e) t
        (net.gLineRev e * (vk (.theta (net.fromBus e) t) - vk (.theta (net.toBus e) t)) -
          net.bLineRev e)
        (fun i' t' ↦ w (.theta i' t'))]
    ring

/-- Exact Fréchet derivative verification for `moegfGasGrad`: holds everywhere for Weymouth flow
constraints and wherever `wp_m + wp_n ≠ 0` for average-pressure constraints. -/
theorem hasFDerivAt_moegfGasGrad {B L Gg Gng N P C R S : Type*}
    [Fintype B] [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype N] [Fintype P]
    [Fintype C] [Fintype R] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (idx : P × Fin net.horizon ⊕ P × Fin net.horizon)
    (vk : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ)
    (hden : ∀ e t, idx = Sum.inr (e, t) →
      vk (.wp (net.pipeFrom e) t) + vk (.wp (net.pipeTo e) t) ≠ 0) :
    HasFDerivAt ((moegfGeneralMinlp net).hGas idx)
      (∑ j : MoegfCoord B L Gg Gng N P C R S net.horizon,
        moegfGasGrad net idx vk j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j) vk := by
  let projC := fun c : MoegfCoord B L Gg Gng N P C R S net.horizon ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) c
  rcases idx with ⟨e, t⟩ | ⟨e, t⟩
  · have hfn : (moegfGeneralMinlp net).hGas (Sum.inl (e, t)) =
        fun v ↦ v (.phiPipe e t) * |v (.phiPipe e t)| -
          net.weymouthPhi e *
            (v (.wp (net.pipeFrom e) t) ^ 2 - v (.wp (net.pipeTo e) t) ^ 2) := by
      ext v
      simp [moegfGeneralMinlp_hGas_inl, pipeFlowResidual_def]
    rw [hfn]
    have h1 : HasFDerivAt (fun v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ ↦
        v (.phiPipe e t) * |v (.phiPipe e t)|)
        ((2 * |vk (.phiPipe e t)|) • projC (.phiPipe e t)) vk := by
      have hd := (hasDerivAt_mul_abs (vk (.phiPipe e t))).hasFDerivAt.comp vk
        (projC (.phiPipe e t)).hasFDerivAt
      refine hd.congr_fderiv ?_
      ext w; simp [projC, smul_eq_mul, mul_comm]
    have h2 : HasFDerivAt (fun v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ ↦
        v (.wp (net.pipeFrom e) t) ^ 2)
        ((2 * vk (.wp (net.pipeFrom e) t)) • projC (.wp (net.pipeFrom e) t)) vk := by
      have hd := (hasDerivAt_pow 2 (vk (.wp (net.pipeFrom e) t))).hasFDerivAt.comp vk
        (projC (.wp (net.pipeFrom e) t)).hasFDerivAt
      refine hd.congr_fderiv ?_
      ext w; simp [projC, pow_one, smul_eq_mul, mul_comm]
    have h3 : HasFDerivAt (fun v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ ↦
        v (.wp (net.pipeTo e) t) ^ 2)
        ((2 * vk (.wp (net.pipeTo e) t)) • projC (.wp (net.pipeTo e) t)) vk := by
      have hd := (hasDerivAt_pow 2 (vk (.wp (net.pipeTo e) t))).hasFDerivAt.comp vk
        (projC (.wp (net.pipeTo e) t)).hasFDerivAt
      refine hd.congr_fderiv ?_
      ext w; simp [projC, pow_one, smul_eq_mul, mul_comm]
    have hcomb := h1.sub ((h2.sub h3).const_mul (net.weymouthPhi e))
    refine hcomb.congr_fderiv ?_
    ext w
    simp only [sub_apply, smul_apply, ContinuousLinearMap.proj_apply, sum_apply,
      smul_eq_mul, projC]
    rw [sum_moegfCoord]
    simp only [moegfGasGrad, MoegfDispatch.ofCoord_phiPipe, MoegfDispatch.ofCoord_wp,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [sum_ite_pair_eq e t (2 * |vk (.phiPipe e t)|) (fun e' t' ↦ w (.phiPipe e' t')),
      sum_two_node_grad (net.pipeFrom e) (net.pipeTo e) t
        (-2 * net.weymouthPhi e * vk (.wp (net.pipeFrom e) t))
        (2 * net.weymouthPhi e * vk (.wp (net.pipeTo e) t))
        (fun m' t' ↦ w (.wp m' t'))]
    ring
  · have hsum_ne : vk (.wp (net.pipeFrom e) t) + vk (.wp (net.pipeTo e) t) ≠ 0 := hden e t rfl
    have hfn : (moegfGeneralMinlp net).hGas (Sum.inr (e, t)) =
        fun v ↦ v (.wpAvg e t) - (2 / 3 : ℝ) *
          (v (.wp (net.pipeFrom e) t) + v (.wp (net.pipeTo e) t) +
            avgPressureRatio (v (.wp (net.pipeFrom e) t), v (.wp (net.pipeTo e) t))) := by
      ext v
      simp [moegfGeneralMinlp_hGas_inr, avgPressureResidual_def, avgPressureRatio_def,
        sub_eq_add_neg, neg_div]
    rw [hfn]
    let pairCLM := (projC (.wp (net.pipeFrom e) t)).prod (projC (.wp (net.pipeTo e) t))
    have hratio : HasFDerivAt (fun v ↦ avgPressureRatio
        (v (.wp (net.pipeFrom e) t), v (.wp (net.pipeTo e) t)))
        ((avgPressureGrad (vk (.wp (net.pipeFrom e) t), vk (.wp (net.pipeTo e) t))).comp pairCLM)
        vk :=
      (hasFDerivAt_avgPressureRatio hsum_ne).comp vk pairCLM.hasFDerivAt
    have hlin2 : HasFDerivAt (fun v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ ↦
        v (.wp (net.pipeFrom e) t) + v (.wp (net.pipeTo e) t))
        (projC (.wp (net.pipeFrom e) t) + projC (.wp (net.pipeTo e) t)) vk :=
      (projC (.wp (net.pipeFrom e) t)).hasFDerivAt.add
        (projC (.wp (net.pipeTo e) t)).hasFDerivAt
    have hcomb := (projC (.wpAvg e t)).hasFDerivAt.sub
      ((hlin2.add hratio).const_mul (2 / 3 : ℝ))
    refine hcomb.congr_fderiv ?_
    ext w
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, sum_apply,
      avgPressureGrad_apply, pairCLM, projC, smul_eq_mul]
    rw [sum_moegfCoord]
    simp only [moegfGasGrad, MoegfDispatch.ofCoord_wp, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add]
    rw [sum_ite_pair_eq e t 1 (fun e' t' ↦ w (.wpAvg e' t')),
      sum_two_node_grad (net.pipeFrom e) (net.pipeTo e) t
        (-(2 / 3 : ℝ) * (1 - vk (.wp (net.pipeTo e) t) ^ 2 /
          (vk (.wp (net.pipeFrom e) t) + vk (.wp (net.pipeTo e) t)) ^ 2))
        (-(2 / 3 : ℝ) * (1 - vk (.wp (net.pipeFrom e) t) ^ 2 /
          (vk (.wp (net.pipeFrom e) t) + vk (.wp (net.pipeTo e) t)) ^ 2))
        (fun m' t' ↦ w (.wp m' t'))]
    ring

end TaylorAndSupportingCuts

end

end Papers.arxiv_2106_13240

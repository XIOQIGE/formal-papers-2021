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

public import Papers.arxiv_2106_13240.Model

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General MINLP Formulation of the MOEGF Problem

Formalization of the general MINLP representation `(2a)`–`(2e)` (``)
from Section II of `arXiv:2106.13240v1` and its exact equivalence with `IsMoegfFeasible`.

## Main declarations

* `GeneralMinlp`, `GeneralMinlp.IsFeasible`.
* `MoegfCoord`, `MoegfDispatch.toCoord`, `MoegfDispatch.ofCoord`, `instFintypeMoegfCoord`.
* `MoegfLinIdx`, `moegfLinSlack`, `moegfLinRow`, `moegfLinRhs`, `moegfGeneralMinlp`.
* `isMoegfFeasible_iff_generalForm`, `isMoegfFeasible_iff_generalMinlp`,
  `sampleGeneralMinlp`, `isFeasible_sampleGeneralMinlp`.

## Source correspondence (`arXiv:2106.13240v1`)

* Problem `(2)` (``, `(2a)`–`(2e)`): `GeneralMinlp`, `MoegfCoord`,
  `MoegfLinIdx`, `moegfGeneralMinlp`, `isMoegfFeasible_iff_generalForm`,
  `isMoegfFeasible_iff_generalMinlp`.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2106_13240

section GeneralMinlpForm

/-! ### General MINLP Formulation `(2a)`–`(2e)` (`OEGF_Generalproblem`) -/

@[expose] public section

open scoped BigOperators

/-- General mixed-integer nonlinear program over coordinate type `ι`: minimize `f0 x` subject to
electrical nonlinear equalities `hElec`, gas nonlinear equalities `hGas`, linear inequalities
`a_i ⬝ᵥ x ≤ b_i`, and binary constraints `x_i ∈ {0, 1}` on `binSet`. -/
structure GeneralMinlp (ι ElecIdx GasIdx LinIdx : Type*) where
  /-- Objective function `f_0`. -/
  f0 : (ι → ℝ) → ℝ
  /-- Electrical nonlinear equality constraint functions `h_i`, `i = 1, ..., p_e`. -/
  hElec : ElecIdx → (ι → ℝ) → ℝ
  /-- Gas nonlinear equality constraint functions `h_i`, `i = p_e + 1, ..., p`. -/
  hGas : GasIdx → (ι → ℝ) → ℝ
  /-- Linear inequality row vectors `a_i`. -/
  linA : LinIdx → (ι → ℝ)
  /-- Linear inequality right-hand sides `b_i`. -/
  linB : LinIdx → ℝ
  /-- Subset of binary variables `x_i ∈ {0, 1}`. -/
  binSet : Set ι

/-- Feasibility of a point `x : ι → ℝ` for `GeneralMinlp`. -/
def GeneralMinlp.IsFeasible {ι ElecIdx GasIdx LinIdx : Type*} [Fintype ι]
    (P : GeneralMinlp ι ElecIdx GasIdx LinIdx) (x : ι → ℝ) : Prop :=
  (∀ i, P.hElec i x = 0) ∧
  (∀ i, P.hGas i x = 0) ∧
  (∀ i, (∑ j : ι, P.linA i j * x j) ≤ P.linB i) ∧
  (∀ j ∈ P.binSet, x j = 0 ∨ x j = 1)

/-- Coordinate tag type indexing every decision variable of `MoegfDispatch`. -/
inductive MoegfCoord (B L Gg Gng N P C R S : Type*) (H : ℕ)
  | pGen : (Gg ⊕ Gng) → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | pFwd : L → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | pRev : L → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | theta : B → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | wp : N → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | wpAvg : P → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | phiPipe : P → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | phiIn : P → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | phiOut : P → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | linepack : P → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | phiElem : (C ⊕ R) → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | zElem : (C ⊕ R) → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | phiCompTrap : C → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | phiCompPlus : C → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | phiCompMinus : C → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | phiGpg : Gg → Fin H → MoegfCoord B L Gg Gng N P C R S H
  | phiSup : S → Fin H → MoegfCoord B L Gg Gng N P C R S H
  deriving DecidableEq

/-- Flatten a `MoegfDispatch net` into a coordinate vector `MoegfCoord ... → ℝ`. -/
def MoegfDispatch.toCoord {B L Gg Gng N P C R S : Type*}
    {net : MoegfNetwork B L Gg Gng N P C R S} (x : MoegfDispatch net) :
    MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ
  | .pGen g t => x.pGen g t
  | .pFwd e t => x.pFwd e t
  | .pRev e t => x.pRev e t
  | .theta i t => x.theta i t
  | .wp m t => x.wp m t
  | .wpAvg e t => x.wpAvg e t
  | .phiPipe e t => x.phiPipe e t
  | .phiIn e t => x.phiIn e t
  | .phiOut e t => x.phiOut e t
  | .linepack e t => x.linepack e t
  | .phiElem e t => x.phiElem e t
  | .zElem e t => x.zElem e t
  | .phiCompTrap c t => x.phiCompTrap c t
  | .phiCompPlus c t => x.phiCompPlus c t
  | .phiCompMinus c t => x.phiCompMinus c t
  | .phiGpg g t => x.phiGpg g t
  | .phiSup s t => x.phiSup s t

/-- Reconstruct a `MoegfDispatch net` from a coordinate vector. -/
def MoegfDispatch.ofCoord {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) : MoegfDispatch net where
  pGen g t := v (.pGen g t)
  pFwd e t := v (.pFwd e t)
  pRev e t := v (.pRev e t)
  theta i t := v (.theta i t)
  wp m t := v (.wp m t)
  wpAvg e t := v (.wpAvg e t)
  phiPipe e t := v (.phiPipe e t)
  phiIn e t := v (.phiIn e t)
  phiOut e t := v (.phiOut e t)
  linepack e t := v (.linepack e t)
  phiElem e t := v (.phiElem e t)
  zElem e t := v (.zElem e t)
  phiCompTrap c t := v (.phiCompTrap c t)
  phiCompPlus c t := v (.phiCompPlus c t)
  phiCompMinus c t := v (.phiCompMinus c t)
  phiGpg g t := v (.phiGpg g t)
  phiSup s t := v (.phiSup s t)

@[simp]
lemma MoegfDispatch.ofCoord_toCoord {B L Gg Gng N P C R S : Type*}
    {net : MoegfNetwork B L Gg Gng N P C R S} (x : MoegfDispatch net) :
    MoegfDispatch.ofCoord net x.toCoord = x := by
  cases x; rfl

@[simp]
lemma MoegfDispatch.toCoord_ofCoord {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) :
    (MoegfDispatch.ofCoord net v).toCoord = v := by
  ext c; cases c <;> rfl

@[simp]
lemma MoegfDispatch.ofCoord_pFwd {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) (e : L) (t : Fin net.horizon) :
    (MoegfDispatch.ofCoord net v).pFwd e t = v (.pFwd e t) := rfl

@[simp]
lemma MoegfDispatch.ofCoord_pRev {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) (e : L) (t : Fin net.horizon) :
    (MoegfDispatch.ofCoord net v).pRev e t = v (.pRev e t) := rfl

@[simp]
lemma MoegfDispatch.ofCoord_theta {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) (i : B) (t : Fin net.horizon) :
    (MoegfDispatch.ofCoord net v).theta i t = v (.theta i t) := rfl

@[simp]
lemma MoegfDispatch.ofCoord_wp {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) (m : N) (t : Fin net.horizon) :
    (MoegfDispatch.ofCoord net v).wp m t = v (.wp m t) := rfl

@[simp]
lemma MoegfDispatch.ofCoord_wpAvg {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) (e : P) (t : Fin net.horizon) :
    (MoegfDispatch.ofCoord net v).wpAvg e t = v (.wpAvg e t) := rfl

@[simp]
lemma MoegfDispatch.ofCoord_phiPipe {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) (e : P) (t : Fin net.horizon) :
    (MoegfDispatch.ofCoord net v).phiPipe e t = v (.phiPipe e t) := rfl

@[simp]
lemma MoegfDispatch.ofCoord_zElem {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) (e : C ⊕ R) (t : Fin net.horizon) :
    (MoegfDispatch.ofCoord net v).zElem e t = v (.zElem e t) := rfl

/-- Linear inequality index enumerating all affine constraints of `MoegfDispatch` as halfspaces
`a^T x ≤ b` (splitting affine equalities into `±` pairs). -/
inductive MoegfLinIdx (B L Gg Gng N P C R S : Type*) (H : ℕ)
  | pGenMin : (Gg ⊕ Gng) → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | pGenMax : (Gg ⊕ Gng) → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | rampDown : (Gg ⊕ Gng) → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | rampUp : (Gg ⊕ Gng) → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | pFwdMin : L → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | pFwdMax : L → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | pRevMin : L → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | pRevMax : L → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | angleMin : L → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | angleMax : L → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | kclPos : B → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | kclNeg : B → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | couplingPos : Gg → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | couplingNeg : Gg → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | supMin : S → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | supMax : S → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | wpMin : N → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | wpMax : N → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | nodalPos : N → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | nodalNeg : N → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | avgFlowPos : P → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | avgFlowNeg : P → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | linepackPos : P → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | linepackNeg : P → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | continuityPos : P → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | continuityNeg : P → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | phiPipeMin : P → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | phiPipeMax : P → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | phiInMin : P → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | phiInMax : P → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | phiOutMin : P → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | phiOutMax : P → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | compSplitPos : C → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | compSplitNeg : C → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | compTrapPos : C → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | compTrapNeg : C → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | compPlusMin : C → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | compPlusMax : C → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | compMinusMin : C → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | compMinusMax : C → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | elemFlowMin : (C ⊕ R) → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | elemFlowMax : (C ⊕ R) → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | boostUpper : (C ⊕ R) → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | boostLower : (C ⊕ R) → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | noboostUpper : (C ⊕ R) → Fin H → MoegfLinIdx B L Gg Gng N P C R S H
  | noboostLower : (C ⊕ R) → Fin H → MoegfLinIdx B L Gg Gng N P C R S H

/-- Row expression `a_i^T v - b_i` for linear constraint `idx` directly on a `MoegfDispatch`. -/
def moegfLinSlack {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq N]
    (net : MoegfNetwork B L Gg Gng N P C R S) (x : MoegfDispatch net)
    (idx : MoegfLinIdx B L Gg Gng N P C R S net.horizon) : ℝ :=
  match idx with
  | .pGenMin g t => net.pGenMin g - x.pGen g t
  | .pGenMax g t => x.pGen g t - net.pGenMax g
  | .rampDown g t => -(net.pRampDown g * net.dt) - (x.pGen g t - prevPGen net x g t)
  | .rampUp g t => x.pGen g t - prevPGen net x g t - net.pRampUp g * net.dt
  | .pFwdMin e t => -net.pLineMax e - x.pFwd e t
  | .pFwdMax e t => x.pFwd e t - net.pLineMax e
  | .pRevMin e t => -net.pLineMax e - x.pRev e t
  | .pRevMax e t => x.pRev e t - net.pLineMax e
  | .angleMin e t => net.thetaMin e - branchAngleDiff net x e t
  | .angleMax e t => branchAngleDiff net x e t - net.thetaMax e
  | .kclPos i t =>
      (∑ g : Gg ⊕ Gng, if net.genBus g = i then x.pGen g t else 0) -
        (net.pDemand i t + (∑ e : L, if net.fromBus e = i then x.pFwd e t else 0) +
          (∑ e : L, if net.toBus e = i then x.pRev e t else 0) + net.gShunt i)
  | .kclNeg i t =>
      (net.pDemand i t + (∑ e : L, if net.fromBus e = i then x.pFwd e t else 0) +
        (∑ e : L, if net.toBus e = i then x.pRev e t else 0) + net.gShunt i) -
        (∑ g : Gg ⊕ Gng, if net.genBus g = i then x.pGen g t else 0)
  | .couplingPos g t => x.pGen (Sum.inl g) t - x.phiGpg g t * net.hhv * net.etaGpg g
  | .couplingNeg g t => x.phiGpg g t * net.hhv * net.etaGpg g - x.pGen (Sum.inl g) t
  | .supMin s t => net.phiSupMin s - x.phiSup s t
  | .supMax s t => x.phiSup s t - net.phiSupMax s
  | .wpMin m t => net.wpMin m - x.wp m t
  | .wpMax m t => x.wp m t - net.wpMax m
  | .nodalPos m t =>
      (∑ s : S, if net.supNode s = m then x.phiSup s t else 0) -
        ((∑ e : P, if net.pipeFrom e = m then x.phiIn e t else 0) -
          (∑ e : P, if net.pipeTo e = m then x.phiOut e t else 0) +
          (∑ e : C ⊕ R, if net.elemFrom e = m then x.phiElem e t else 0) -
          (∑ e : C ⊕ R, if net.elemTo e = m then x.phiElem e t else 0) +
          (∑ g : Gg, if net.gpgNode g = m then x.phiGpg g t else 0) + net.phiDemand m t)
  | .nodalNeg m t =>
      ((∑ e : P, if net.pipeFrom e = m then x.phiIn e t else 0) -
        (∑ e : P, if net.pipeTo e = m then x.phiOut e t else 0) +
        (∑ e : C ⊕ R, if net.elemFrom e = m then x.phiElem e t else 0) -
        (∑ e : C ⊕ R, if net.elemTo e = m then x.phiElem e t else 0) +
        (∑ g : Gg, if net.gpgNode g = m then x.phiGpg g t else 0) + net.phiDemand m t) -
        (∑ s : S, if net.supNode s = m then x.phiSup s t else 0)
  | .avgFlowPos e t => x.phiPipe e t - 0.5 * (x.phiIn e t + x.phiOut e t)
  | .avgFlowNeg e t => 0.5 * (x.phiIn e t + x.phiOut e t) - x.phiPipe e t
  | .linepackPos e t => x.linepack e t - net.linepackPsi e * x.wpAvg e t
  | .linepackNeg e t => net.linepackPsi e * x.wpAvg e t - x.linepack e t
  | .continuityPos e t =>
      x.linepack e t - (prevLinepack net x e t + net.dtau * (x.phiIn e t - x.phiOut e t))
  | .continuityNeg e t =>
      (prevLinepack net x e t + net.dtau * (x.phiIn e t - x.phiOut e t)) - x.linepack e t
  | .phiPipeMin e t => -net.phiPipeMax e - x.phiPipe e t
  | .phiPipeMax e t => x.phiPipe e t - net.phiPipeMax e
  | .phiInMin e t => -net.phiPipeMax e - x.phiIn e t
  | .phiInMax e t => x.phiIn e t - net.phiPipeMax e
  | .phiOutMin e t => -net.phiPipeMax e - x.phiOut e t
  | .phiOutMax e t => x.phiOut e t - net.phiPipeMax e
  | .compSplitPos c t => x.phiElem (Sum.inl c) t - (x.phiCompPlus c t + x.phiCompMinus c t)
  | .compSplitNeg c t => (x.phiCompPlus c t + x.phiCompMinus c t) - x.phiElem (Sum.inl c) t
  | .compTrapPos c t => x.phiCompTrap c t - net.compTrapCoeff c * x.phiCompPlus c t
  | .compTrapNeg c t => net.compTrapCoeff c * x.phiCompPlus c t - x.phiCompTrap c t
  | .compPlusMin c t => -x.phiCompPlus c t
  | .compPlusMax c t => x.phiCompPlus c t - x.zElem (Sum.inl c) t * net.phiElemMax (Sum.inl c)
  | .compMinusMin c t =>
      -(1 - x.zElem (Sum.inl c) t) * net.phiElemMax (Sum.inl c) - x.phiCompMinus c t
  | .compMinusMax c t => x.phiCompMinus c t
  | .elemFlowMin e t => -(1 - x.zElem e t) * net.phiElemMax e - x.phiElem e t
  | .elemFlowMax e t => x.phiElem e t - x.zElem e t * net.phiElemMax e
  | .boostUpper e t =>
      (net.wpMax (net.elemTo e) - net.wpMin (net.elemFrom e) * net.gammaMax e) *
        (x.zElem e t - 1) + x.wp (net.elemTo e) t - x.wp (net.elemFrom e) t * net.gammaMax e
  | .boostLower e t =>
      (net.wpMax (net.elemFrom e) * net.gammaMin e - net.wpMin (net.elemTo e)) *
        (x.zElem e t - 1) + x.wp (net.elemFrom e) t * net.gammaMin e - x.wp (net.elemTo e) t
  | .noboostUpper e t =>
      x.wp (net.elemTo e) t - x.wp (net.elemFrom e) t -
        x.zElem e t * (net.wpMax (net.elemTo e) - net.wpMin (net.elemFrom e))
  | .noboostLower e t =>
      x.wp (net.elemFrom e) t - x.wp (net.elemTo e) t -
        x.zElem e t * (net.wpMax (net.elemFrom e) - net.wpMin (net.elemTo e))

/-- Equivalence between `IsMoegfFeasible` and the general-form linear inequalities
`moegfLinSlack ≤ 0`, electrical and gas nonlinear residual equalities, and binary integrality. -/
theorem isMoegfFeasible_iff_generalForm {B L Gg Gng N P C R S : Type*}
    [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype P] [Fintype C] [Fintype R] [Fintype S]
    [DecidableEq B] [DecidableEq N]
    (net : MoegfNetwork B L Gg Gng N P C R S) (x : MoegfDispatch net) :
    IsMoegfFeasible net x ↔
      (∀ e t, elecFwdResidual net x e t = 0 ∧ elecRevResidual net x e t = 0) ∧
      (∀ e t, pipeFlowResidual net x e t = 0 ∧ avgPressureResidual net x e t = 0) ∧
      (∀ idx, moegfLinSlack net x idx ≤ 0) ∧
      IsNonPipeBinary net x := by
  constructor
  · intro hx
    refine ⟨fun e t ↦ ⟨hx.elec.pFwd_eq e t, hx.elec.pRev_eq e t⟩,
      fun e t ↦ ⟨hx.gas.pipe_weymouth e t, hx.gas.pipe_avg_pressure e t⟩, ?_, hx.binary⟩
    intro idx
    cases idx with
    | pGenMin g t => exact sub_nonpos.mpr (hx.elec.pGen_min g t)
    | pGenMax g t => exact sub_nonpos.mpr (hx.elec.pGen_max g t)
    | rampDown g t => exact sub_nonpos.mpr (hx.elec.ramp_down g t)
    | rampUp g t => exact sub_nonpos.mpr (hx.elec.ramp_up g t)
    | pFwdMin e t => exact sub_nonpos.mpr (hx.elec.pFwd_bounds e t).1
    | pFwdMax e t => exact sub_nonpos.mpr (hx.elec.pFwd_bounds e t).2
    | pRevMin e t => exact sub_nonpos.mpr (hx.elec.pRev_bounds e t).1
    | pRevMax e t => exact sub_nonpos.mpr (hx.elec.pRev_bounds e t).2
    | angleMin e t => exact sub_nonpos.mpr (hx.elec.angle_min e t)
    | angleMax e t => exact sub_nonpos.mpr (hx.elec.angle_max e t)
    | kclPos i t => simp only [moegfLinSlack, sub_nonpos]; exact (hx.elec.kcl i t).le
    | kclNeg i t => simp only [moegfLinSlack, sub_nonpos]; exact (hx.elec.kcl i t).symm.le
    | couplingPos g t => exact sub_nonpos.mpr (hx.coupling g t).le
    | couplingNeg g t => exact sub_nonpos.mpr (hx.coupling g t).symm.le
    | supMin s t => exact sub_nonpos.mpr (hx.gas.sup_bounds s t).1
    | supMax s t => exact sub_nonpos.mpr (hx.gas.sup_bounds s t).2
    | wpMin m t => exact sub_nonpos.mpr (hx.gas.wp_bounds m t).1
    | wpMax m t => exact sub_nonpos.mpr (hx.gas.wp_bounds m t).2
    | nodalPos m t => simp only [moegfLinSlack, sub_nonpos]; exact (hx.gas.nodal_balance m t).le
    | nodalNeg m t =>
        simp only [moegfLinSlack, sub_nonpos]; exact (hx.gas.nodal_balance m t).symm.le
    | avgFlowPos e t => exact sub_nonpos.mpr (hx.gas.pipe_avg_flow e t).le
    | avgFlowNeg e t => exact sub_nonpos.mpr (hx.gas.pipe_avg_flow e t).symm.le
    | linepackPos e t => exact sub_nonpos.mpr (hx.gas.pipe_linepack e t).le
    | linepackNeg e t => exact sub_nonpos.mpr (hx.gas.pipe_linepack e t).symm.le
    | continuityPos e t => exact sub_nonpos.mpr (hx.gas.pipe_continuity e t).le
    | continuityNeg e t => exact sub_nonpos.mpr (hx.gas.pipe_continuity e t).symm.le
    | phiPipeMin e t => exact sub_nonpos.mpr (hx.gas.pipe_flow_bounds e t).1
    | phiPipeMax e t => exact sub_nonpos.mpr (hx.gas.pipe_flow_bounds e t).2.1
    | phiInMin e t => exact sub_nonpos.mpr (hx.gas.pipe_flow_bounds e t).2.2.1
    | phiInMax e t => exact sub_nonpos.mpr (hx.gas.pipe_flow_bounds e t).2.2.2.1
    | phiOutMin e t => exact sub_nonpos.mpr (hx.gas.pipe_flow_bounds e t).2.2.2.2.1
    | phiOutMax e t => exact sub_nonpos.mpr (hx.gas.pipe_flow_bounds e t).2.2.2.2.2
    | compSplitPos c t => exact sub_nonpos.mpr (hx.gas.non_pipe.comp_flow_split c t).le
    | compSplitNeg c t => exact sub_nonpos.mpr (hx.gas.non_pipe.comp_flow_split c t).symm.le
    | compTrapPos c t => exact sub_nonpos.mpr (hx.gas.non_pipe.comp_gas_trap c t).le
    | compTrapNeg c t => exact sub_nonpos.mpr (hx.gas.non_pipe.comp_gas_trap c t).symm.le
    | compPlusMin c t =>
        simp only [moegfLinSlack, neg_nonpos]; exact (hx.gas.non_pipe.comp_plus_bounds c t).1
    | compPlusMax c t => exact sub_nonpos.mpr (hx.gas.non_pipe.comp_plus_bounds c t).2
    | compMinusMin c t => exact sub_nonpos.mpr (hx.gas.non_pipe.comp_minus_bounds c t).1
    | compMinusMax c t => exact (hx.gas.non_pipe.comp_minus_bounds c t).2
    | elemFlowMin e t => exact sub_nonpos.mpr (hx.gas.non_pipe.elem_flow_bounds e t).1
    | elemFlowMax e t => exact sub_nonpos.mpr (hx.gas.non_pipe.elem_flow_bounds e t).2
    | boostUpper e t => exact sub_nonpos.mpr (hx.gas.non_pipe.boost_upper e t)
    | boostLower e t => exact sub_nonpos.mpr (hx.gas.non_pipe.boost_lower e t)
    | noboostUpper e t => exact sub_nonpos.mpr (hx.gas.non_pipe.noboost_upper e t)
    | noboostLower e t => exact sub_nonpos.mpr (hx.gas.non_pipe.noboost_lower e t)
  · rintro ⟨helec, hgas, hlin, hbin⟩
    refine ⟨?_, ?_, ?_, hbin⟩
    · refine ⟨fun g t ↦ sub_nonpos.mp (hlin (.pGenMin g t)),
        fun g t ↦ sub_nonpos.mp (hlin (.pGenMax g t)),
        fun g t ↦ sub_nonpos.mp (hlin (.rampDown g t)),
        fun g t ↦ sub_nonpos.mp (hlin (.rampUp g t)),
        fun e t ↦ ⟨sub_nonpos.mp (hlin (.pFwdMin e t)), sub_nonpos.mp (hlin (.pFwdMax e t))⟩,
        fun e t ↦ ⟨sub_nonpos.mp (hlin (.pRevMin e t)), sub_nonpos.mp (hlin (.pRevMax e t))⟩,
        fun e t ↦ sub_nonpos.mp (hlin (.angleMin e t)),
        fun e t ↦ sub_nonpos.mp (hlin (.angleMax e t)),
        fun i t ↦ le_antisymm (sub_nonpos.mp (hlin (.kclPos i t)))
          (sub_nonpos.mp (hlin (.kclNeg i t))),
        fun e t ↦ (helec e t).1, fun e t ↦ (helec e t).2⟩
    · exact fun g t ↦ le_antisymm (sub_nonpos.mp (hlin (.couplingPos g t)))
        (sub_nonpos.mp (hlin (.couplingNeg g t)))
    · refine ⟨fun s t ↦ ⟨sub_nonpos.mp (hlin (.supMin s t)), sub_nonpos.mp (hlin (.supMax s t))⟩,
        fun m t ↦ ⟨sub_nonpos.mp (hlin (.wpMin m t)), sub_nonpos.mp (hlin (.wpMax m t))⟩,
        fun m t ↦ le_antisymm (sub_nonpos.mp (hlin (.nodalPos m t)))
          (sub_nonpos.mp (hlin (.nodalNeg m t))),
        fun e t ↦ (hgas e t).1,
        fun e t ↦ le_antisymm (sub_nonpos.mp (hlin (.avgFlowPos e t)))
          (sub_nonpos.mp (hlin (.avgFlowNeg e t))),
        fun e t ↦ (hgas e t).2,
        fun e t ↦ le_antisymm (sub_nonpos.mp (hlin (.linepackPos e t)))
          (sub_nonpos.mp (hlin (.linepackNeg e t))),
        fun e t ↦ le_antisymm (sub_nonpos.mp (hlin (.continuityPos e t)))
          (sub_nonpos.mp (hlin (.continuityNeg e t))),
        fun e t ↦ ⟨sub_nonpos.mp (hlin (.phiPipeMin e t)), sub_nonpos.mp (hlin (.phiPipeMax e t)),
          sub_nonpos.mp (hlin (.phiInMin e t)), sub_nonpos.mp (hlin (.phiInMax e t)),
          sub_nonpos.mp (hlin (.phiOutMin e t)), sub_nonpos.mp (hlin (.phiOutMax e t))⟩,
        ⟨fun c t ↦ le_antisymm (sub_nonpos.mp (hlin (.compSplitPos c t)))
            (sub_nonpos.mp (hlin (.compSplitNeg c t))),
          fun c t ↦ le_antisymm (sub_nonpos.mp (hlin (.compTrapPos c t)))
            (sub_nonpos.mp (hlin (.compTrapNeg c t))),
          fun c t ↦ ⟨by simpa [moegfLinSlack] using hlin (.compPlusMin c t),
            sub_nonpos.mp (hlin (.compPlusMax c t))⟩,
          fun c t ↦ ⟨sub_nonpos.mp (hlin (.compMinusMin c t)), hlin (.compMinusMax c t)⟩,
          fun e t ↦ ⟨sub_nonpos.mp (hlin (.elemFlowMin e t)),
            sub_nonpos.mp (hlin (.elemFlowMax e t))⟩,
          fun e t ↦ sub_nonpos.mp (hlin (.boostUpper e t)),
          fun e t ↦ sub_nonpos.mp (hlin (.boostLower e t)),
          fun e t ↦ sub_nonpos.mp (hlin (.noboostUpper e t)),
          fun e t ↦ sub_nonpos.mp (hlin (.noboostLower e t))⟩⟩

/-- Flattening equivalence between `MoegfCoord` and the nested sum of its 17 dispatch arrays. -/
def moegfCoordEquiv (B L Gg Gng N P C R S : Type*) (H : ℕ) :
    MoegfCoord B L Gg Gng N P C R S H ≃
      ((((Gg ⊕ Gng) × Fin H) ⊕ (L × Fin H) ⊕ (L × Fin H) ⊕ (B × Fin H)) ⊕
       ((N × Fin H) ⊕ (P × Fin H) ⊕ (P × Fin H) ⊕ (P × Fin H)) ⊕
       ((P × Fin H) ⊕ (P × Fin H) ⊕ ((C ⊕ R) × Fin H) ⊕ ((C ⊕ R) × Fin H)) ⊕
       ((C × Fin H) ⊕ (C × Fin H) ⊕ (C × Fin H) ⊕ (Gg × Fin H) ⊕ (S × Fin H))) where
  toFun
    | .pGen g t => Sum.inl (Sum.inl (g, t))
    | .pFwd e t => Sum.inl (Sum.inr (Sum.inl (e, t)))
    | .pRev e t => Sum.inl (Sum.inr (Sum.inr (Sum.inl (e, t))))
    | .theta i t => Sum.inl (Sum.inr (Sum.inr (Sum.inr (i, t))))
    | .wp m t => Sum.inr (Sum.inl (Sum.inl (m, t)))
    | .wpAvg e t => Sum.inr (Sum.inl (Sum.inr (Sum.inl (e, t))))
    | .phiPipe e t => Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (e, t)))))
    | .phiIn e t => Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (e, t)))))
    | .phiOut e t => Sum.inr (Sum.inr (Sum.inl (Sum.inl (e, t))))
    | .linepack e t => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (e, t)))))
    | .phiElem e t => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (e, t))))))
    | .zElem e t => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (e, t))))))
    | .phiCompTrap c t => Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, t))))
    | .phiCompPlus c t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, t)))))
    | .phiCompMinus c t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, t))))))
    | .phiGpg g t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (g, t)))))))
    | .phiSup s t => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, t)))))))
  invFun
    | Sum.inl (Sum.inl (g, t)) => .pGen g t
    | Sum.inl (Sum.inr (Sum.inl (e, t))) => .pFwd e t
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (e, t)))) => .pRev e t
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (i, t)))) => .theta i t
    | Sum.inr (Sum.inl (Sum.inl (m, t))) => .wp m t
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl (e, t)))) => .wpAvg e t
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (e, t))))) => .phiPipe e t
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (e, t))))) => .phiIn e t
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl (e, t)))) => .phiOut e t
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl (e, t))))) => .linepack e t
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (e, t)))))) => .phiElem e t
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (e, t)))))) => .zElem e t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, t)))) => .phiCompTrap c t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, t))))) => .phiCompPlus c t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (c, t)))))) => .phiCompMinus c t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (g, t))))))) => .phiGpg g t
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (s, t))))))) => .phiSup s t
  left_inv c := by cases c <;> rfl
  right_inv x := by
    rcases x with
      (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) |
      (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) |
      (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) |
      (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> rfl

/-- `Fintype` instance on `MoegfCoord` induced by flattening all 17 dispatch arrays. -/
instance instFintypeMoegfCoord {B L Gg Gng N P C R S : Type*} {H : ℕ}
    [Fintype B] [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype N] [Fintype P]
    [Fintype C] [Fintype R] [Fintype S] :
    Fintype (MoegfCoord B L Gg Gng N P C R S H) :=
  Fintype.ofEquiv _ (moegfCoordEquiv B L Gg Gng N P C R S H).symm

/-- Decomposition of a sum over `MoegfCoord` into sums over its 17 coordinate blocks. -/
lemma sum_moegfCoord {B L Gg Gng N P C R S : Type*} {H : ℕ}
    [Fintype B] [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype N] [Fintype P]
    [Fintype C] [Fintype R] [Fintype S]
    (f : MoegfCoord B L Gg Gng N P C R S H → ℝ) :
    (∑ c : MoegfCoord B L Gg Gng N P C R S H, f c) =
      ((∑ g, ∑ t, f (.pGen g t)) + (∑ e, ∑ t, f (.pFwd e t)) +
        (∑ e, ∑ t, f (.pRev e t)) + (∑ i, ∑ t, f (.theta i t))) +
      ((∑ m, ∑ t, f (.wp m t)) + (∑ e, ∑ t, f (.wpAvg e t)) +
        (∑ e, ∑ t, f (.phiPipe e t)) + (∑ e, ∑ t, f (.phiIn e t))) +
      ((∑ e, ∑ t, f (.phiOut e t)) + (∑ e, ∑ t, f (.linepack e t)) +
        (∑ e, ∑ t, f (.phiElem e t)) + (∑ e, ∑ t, f (.zElem e t))) +
      ((∑ c, ∑ t, f (.phiCompTrap c t)) + (∑ c, ∑ t, f (.phiCompPlus c t)) +
        (∑ c, ∑ t, f (.phiCompMinus c t)) + (∑ g, ∑ t, f (.phiGpg g t)) +
        (∑ s, ∑ t, f (.phiSup s t))) := by
  rw [Fintype.sum_equiv (moegfCoordEquiv B L Gg Gng N P C R S H) f
    (fun y ↦ f ((moegfCoordEquiv B L Gg Gng N P C R S H).symm y))
    (fun x ↦ congrArg f ((moegfCoordEquiv B L Gg Gng N P C R S H).symm_apply_apply x).symm)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, moegfCoordEquiv,
    Equiv.coe_fn_symm_mk]
  rw [← Fintype.sum_sum_type (f := fun g : Gg ⊕ Gng ↦ ∑ t, f (.pGen g t)),
    ← Fintype.sum_sum_type (f := fun e : C ⊕ R ↦ ∑ t, f (.phiElem e t)),
    ← Fintype.sum_sum_type (f := fun e : C ⊕ R ↦ ∑ t, f (.zElem e t))]
  ring

end

private noncomputable def eqInd {α : Type*} (a b : α) : ℝ :=
  @ite ℝ (a = b) (Classical.propDecidable _) 1 0

private lemma sum_eqInd_mul {α : Type*} [Fintype α] (a : α) (f : α → ℝ) :
    (∑ x : α, eqInd x a * f x) = f a := by
  rw [Finset.sum_eq_single a]
  · simp [eqInd]
  · intro b _ hb; simp [eqInd, hb]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma sum_prod_eqInd {α : Type*} {H : ℕ} [Fintype α] (a : α) (t : Fin H)
    (f : α → Fin H → ℝ) :
    (∑ x : α, ∑ s : Fin H, (eqInd x a * eqInd s t) * f x s) = f a t := by
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_eqInd_mul t (f _)]
  exact sum_eqInd_mul a (fun x ↦ f x t)

private lemma sum_const_prod_eqInd {α : Type*} {H : ℕ} [Fintype α] (c : ℝ) (a : α) (t : Fin H)
    (f : α → Fin H → ℝ) :
    (∑ x : α, ∑ s : Fin H, c * (eqInd x a * eqInd s t) * f x s) = c * f a t := by
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_eqInd_mul]

private lemma sum_weight_eqInd_mul {α : Type*} {H : ℕ} [Fintype α]
    (w : α → ℝ) (t : Fin H) (f : α → Fin H → ℝ) :
    (∑ x : α, ∑ s : Fin H, (w x * eqInd s t) * f x s) = ∑ x : α, w x * f x t := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_eqInd_mul t (f x)]

private def prevFin {H : ℕ} (t : Fin H) : Option (Fin H) :=
  match t with
  | ⟨0, _⟩ => none
  | ⟨k + 1, hk⟩ => some ⟨k, Nat.lt_of_succ_lt hk⟩

private lemma prevPGen_eq_elim {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ)
    (g : Gg ⊕ Gng) (t : Fin net.horizon) :
    prevPGen net (MoegfDispatch.ofCoord net v) g t =
      Option.elim (prevFin t) (net.pGenInit g) (fun tp ↦ v (.pGen g tp)) := by
  cases t with
  | mk k hk =>
    cases k <;> rfl

private lemma prevLinepack_eq_elim {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ)
    (e : P) (t : Fin net.horizon) :
    prevLinepack net (MoegfDispatch.ofCoord net v) e t =
      Option.elim (prevFin t) (net.linepackInit e) (fun tp ↦ v (.linepack e tp)) := by
  cases t with
  | mk k hk =>
    cases k <;> rfl

private lemma sum_ite_eqInd {α B' : Type*} [Fintype α] [DecidableEq B']
    (f : α → ℝ) (g : α → B') (i : B') :
    (∑ x : α, eqInd (g x) i * f x) = ∑ x : α, if g x = i then f x else 0 := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : g x = i
  · simp [eqInd, h]
  · simp [eqInd, h]

public section

/-- Explicit linear-inequality coefficient row `a_i` for affine constraint `idx`. -/
noncomputable def moegfLinRow {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (idx : MoegfLinIdx B L Gg Gng N P C R S net.horizon) :
    MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ :=
  match idx with
  | .pGenMin g t => fun
    | .pGen g' t' => -(eqInd g' g * eqInd t' t)
    | _ => 0
  | .pGenMax g t => fun
    | .pGen g' t' => eqInd g' g * eqInd t' t
    | _ => 0
  | .rampDown g t => fun
    | .pGen g' t' =>
        eqInd g' g * (-eqInd t' t + Option.elim (prevFin t) 0 (fun tp ↦ eqInd t' tp))
    | _ => 0
  | .rampUp g t => fun
    | .pGen g' t' =>
        eqInd g' g * (eqInd t' t - Option.elim (prevFin t) 0 (fun tp ↦ eqInd t' tp))
    | _ => 0
  | .pFwdMin e t => fun
    | .pFwd e' t' => -(eqInd e' e * eqInd t' t)
    | _ => 0
  | .pFwdMax e t => fun
    | .pFwd e' t' => eqInd e' e * eqInd t' t
    | _ => 0
  | .pRevMin e t => fun
    | .pRev e' t' => -(eqInd e' e * eqInd t' t)
    | _ => 0
  | .pRevMax e t => fun
    | .pRev e' t' => eqInd e' e * eqInd t' t
    | _ => 0
  | .angleMin e t => fun
    | .theta i' t' => (-eqInd i' (net.fromBus e) + eqInd i' (net.toBus e)) * eqInd t' t
    | _ => 0
  | .angleMax e t => fun
    | .theta i' t' => (eqInd i' (net.fromBus e) - eqInd i' (net.toBus e)) * eqInd t' t
    | _ => 0
  | .kclPos i t => fun
    | .pGen g' t' => eqInd (net.genBus g') i * eqInd t' t
    | .pFwd e' t' => (-eqInd (net.fromBus e') i) * eqInd t' t
    | .pRev e' t' => (-eqInd (net.toBus e') i) * eqInd t' t
    | _ => 0
  | .kclNeg i t => fun
    | .pGen g' t' => (-eqInd (net.genBus g') i) * eqInd t' t
    | .pFwd e' t' => eqInd (net.fromBus e') i * eqInd t' t
    | .pRev e' t' => eqInd (net.toBus e') i * eqInd t' t
    | _ => 0
  | .couplingPos g t => fun
    | .pGen g' t' => eqInd g' (Sum.inl g) * eqInd t' t
    | .phiGpg g' t' => -(net.hhv * net.etaGpg g) * (eqInd g' g * eqInd t' t)
    | _ => 0
  | .couplingNeg g t => fun
    | .pGen g' t' => -(eqInd g' (Sum.inl g) * eqInd t' t)
    | .phiGpg g' t' => (net.hhv * net.etaGpg g) * (eqInd g' g * eqInd t' t)
    | _ => 0
  | .supMin s t => fun
    | .phiSup s' t' => -(eqInd s' s * eqInd t' t)
    | _ => 0
  | .supMax s t => fun
    | .phiSup s' t' => eqInd s' s * eqInd t' t
    | _ => 0
  | .wpMin m t => fun
    | .wp m' t' => -(eqInd m' m * eqInd t' t)
    | _ => 0
  | .wpMax m t => fun
    | .wp m' t' => eqInd m' m * eqInd t' t
    | _ => 0
  | .nodalPos m t => fun
    | .phiSup s' t' => eqInd (net.supNode s') m * eqInd t' t
    | .phiIn e' t' => (-eqInd (net.pipeFrom e') m) * eqInd t' t
    | .phiOut e' t' => eqInd (net.pipeTo e') m * eqInd t' t
    | .phiElem e' t' => (-eqInd (net.elemFrom e') m + eqInd (net.elemTo e') m) * eqInd t' t
    | .phiGpg g' t' => (-eqInd (net.gpgNode g') m) * eqInd t' t
    | _ => 0
  | .nodalNeg m t => fun
    | .phiSup s' t' => (-eqInd (net.supNode s') m) * eqInd t' t
    | .phiIn e' t' => eqInd (net.pipeFrom e') m * eqInd t' t
    | .phiOut e' t' => (-eqInd (net.pipeTo e') m) * eqInd t' t
    | .phiElem e' t' => (eqInd (net.elemFrom e') m - eqInd (net.elemTo e') m) * eqInd t' t
    | .phiGpg g' t' => eqInd (net.gpgNode g') m * eqInd t' t
    | _ => 0
  | .avgFlowPos e t => fun
    | .phiPipe e' t' => eqInd e' e * eqInd t' t
    | .phiIn e' t' => -0.5 * (eqInd e' e * eqInd t' t)
    | .phiOut e' t' => -0.5 * (eqInd e' e * eqInd t' t)
    | _ => 0
  | .avgFlowNeg e t => fun
    | .phiPipe e' t' => -(eqInd e' e * eqInd t' t)
    | .phiIn e' t' => 0.5 * (eqInd e' e * eqInd t' t)
    | .phiOut e' t' => 0.5 * (eqInd e' e * eqInd t' t)
    | _ => 0
  | .linepackPos e t => fun
    | .linepack e' t' => eqInd e' e * eqInd t' t
    | .wpAvg e' t' => -net.linepackPsi e * (eqInd e' e * eqInd t' t)
    | _ => 0
  | .linepackNeg e t => fun
    | .linepack e' t' => -(eqInd e' e * eqInd t' t)
    | .wpAvg e' t' => net.linepackPsi e * (eqInd e' e * eqInd t' t)
    | _ => 0
  | .continuityPos e t => fun
    | .linepack e' t' =>
        eqInd e' e * (eqInd t' t - Option.elim (prevFin t) 0 (fun tp ↦ eqInd t' tp))
    | .phiIn e' t' => -net.dtau * (eqInd e' e * eqInd t' t)
    | .phiOut e' t' => net.dtau * (eqInd e' e * eqInd t' t)
    | _ => 0
  | .continuityNeg e t => fun
    | .linepack e' t' =>
        eqInd e' e * (-eqInd t' t + Option.elim (prevFin t) 0 (fun tp ↦ eqInd t' tp))
    | .phiIn e' t' => net.dtau * (eqInd e' e * eqInd t' t)
    | .phiOut e' t' => -net.dtau * (eqInd e' e * eqInd t' t)
    | _ => 0
  | .phiPipeMin e t => fun
    | .phiPipe e' t' => -(eqInd e' e * eqInd t' t)
    | _ => 0
  | .phiPipeMax e t => fun
    | .phiPipe e' t' => eqInd e' e * eqInd t' t
    | _ => 0
  | .phiInMin e t => fun
    | .phiIn e' t' => -(eqInd e' e * eqInd t' t)
    | _ => 0
  | .phiInMax e t => fun
    | .phiIn e' t' => eqInd e' e * eqInd t' t
    | _ => 0
  | .phiOutMin e t => fun
    | .phiOut e' t' => -(eqInd e' e * eqInd t' t)
    | _ => 0
  | .phiOutMax e t => fun
    | .phiOut e' t' => eqInd e' e * eqInd t' t
    | _ => 0
  | .compSplitPos c t => fun
    | .phiElem e' t' => eqInd e' (Sum.inl c) * eqInd t' t
    | .phiCompPlus c' t' => -(eqInd c' c * eqInd t' t)
    | .phiCompMinus c' t' => -(eqInd c' c * eqInd t' t)
    | _ => 0
  | .compSplitNeg c t => fun
    | .phiElem e' t' => -(eqInd e' (Sum.inl c) * eqInd t' t)
    | .phiCompPlus c' t' => eqInd c' c * eqInd t' t
    | .phiCompMinus c' t' => eqInd c' c * eqInd t' t
    | _ => 0
  | .compTrapPos c t => fun
    | .phiCompTrap c' t' => eqInd c' c * eqInd t' t
    | .phiCompPlus c' t' => -net.compTrapCoeff c * (eqInd c' c * eqInd t' t)
    | _ => 0
  | .compTrapNeg c t => fun
    | .phiCompTrap c' t' => -(eqInd c' c * eqInd t' t)
    | .phiCompPlus c' t' => net.compTrapCoeff c * (eqInd c' c * eqInd t' t)
    | _ => 0
  | .compPlusMin c t => fun
    | .phiCompPlus c' t' => -(eqInd c' c * eqInd t' t)
    | _ => 0
  | .compPlusMax c t => fun
    | .phiCompPlus c' t' => eqInd c' c * eqInd t' t
    | .zElem e' t' => -net.phiElemMax (Sum.inl c) * (eqInd e' (Sum.inl c) * eqInd t' t)
    | _ => 0
  | .compMinusMin c t => fun
    | .zElem e' t' => net.phiElemMax (Sum.inl c) * (eqInd e' (Sum.inl c) * eqInd t' t)
    | .phiCompMinus c' t' => -(eqInd c' c * eqInd t' t)
    | _ => 0
  | .compMinusMax c t => fun
    | .phiCompMinus c' t' => eqInd c' c * eqInd t' t
    | _ => 0
  | .elemFlowMin e t => fun
    | .zElem e' t' => net.phiElemMax e * (eqInd e' e * eqInd t' t)
    | .phiElem e' t' => -(eqInd e' e * eqInd t' t)
    | _ => 0
  | .elemFlowMax e t => fun
    | .phiElem e' t' => eqInd e' e * eqInd t' t
    | .zElem e' t' => -net.phiElemMax e * (eqInd e' e * eqInd t' t)
    | _ => 0
  | .boostUpper e t => fun
    | .zElem e' t' =>
        (net.wpMax (net.elemTo e) - net.wpMin (net.elemFrom e) * net.gammaMax e) *
          (eqInd e' e * eqInd t' t)
    | .wp m' t' =>
        (eqInd m' (net.elemTo e) - net.gammaMax e * eqInd m' (net.elemFrom e)) * eqInd t' t
    | _ => 0
  | .boostLower e t => fun
    | .zElem e' t' =>
        (net.wpMax (net.elemFrom e) * net.gammaMin e - net.wpMin (net.elemTo e)) *
          (eqInd e' e * eqInd t' t)
    | .wp m' t' =>
        (net.gammaMin e * eqInd m' (net.elemFrom e) - eqInd m' (net.elemTo e)) * eqInd t' t
    | _ => 0
  | .noboostUpper e t => fun
    | .zElem e' t' =>
        -(net.wpMax (net.elemTo e) - net.wpMin (net.elemFrom e)) * (eqInd e' e * eqInd t' t)
    | .wp m' t' => (eqInd m' (net.elemTo e) - eqInd m' (net.elemFrom e)) * eqInd t' t
    | _ => 0
  | .noboostLower e t => fun
    | .zElem e' t' =>
        -(net.wpMax (net.elemFrom e) - net.wpMin (net.elemTo e)) * (eqInd e' e * eqInd t' t)
    | .wp m' t' => (eqInd m' (net.elemFrom e) - eqInd m' (net.elemTo e)) * eqInd t' t
    | _ => 0

/-- Right-hand side `b_i` for linear inequality constraint `idx`. -/
def moegfLinRhs {B L Gg Gng N P C R S : Type*}
    (net : MoegfNetwork B L Gg Gng N P C R S) :
    MoegfLinIdx B L Gg Gng N P C R S net.horizon → ℝ
  | .pGenMin g _ => -net.pGenMin g
  | .pGenMax g _ => net.pGenMax g
  | .rampDown g t => net.pRampDown g * net.dt - Option.elim (prevFin t) (net.pGenInit g) (fun _ ↦ 0)
  | .rampUp g t => net.pRampUp g * net.dt + Option.elim (prevFin t) (net.pGenInit g) (fun _ ↦ 0)
  | .pFwdMin e _ => net.pLineMax e
  | .pFwdMax e _ => net.pLineMax e
  | .pRevMin e _ => net.pLineMax e
  | .pRevMax e _ => net.pLineMax e
  | .angleMin e _ => -net.thetaMin e
  | .angleMax e _ => net.thetaMax e
  | .kclPos i t => net.pDemand i t + net.gShunt i
  | .kclNeg i t => -(net.pDemand i t + net.gShunt i)
  | .couplingPos _ _ => 0
  | .couplingNeg _ _ => 0
  | .supMin s _ => -net.phiSupMin s
  | .supMax s _ => net.phiSupMax s
  | .wpMin m _ => -net.wpMin m
  | .wpMax m _ => net.wpMax m
  | .nodalPos m t => net.phiDemand m t
  | .nodalNeg m t => -net.phiDemand m t
  | .avgFlowPos _ _ => 0
  | .avgFlowNeg _ _ => 0
  | .linepackPos _ _ => 0
  | .linepackNeg _ _ => 0
  | .continuityPos e t => Option.elim (prevFin t) (net.linepackInit e) (fun _ ↦ 0)
  | .continuityNeg e t => -Option.elim (prevFin t) (net.linepackInit e) (fun _ ↦ 0)
  | .phiPipeMin e _ => net.phiPipeMax e
  | .phiPipeMax e _ => net.phiPipeMax e
  | .phiInMin e _ => net.phiPipeMax e
  | .phiInMax e _ => net.phiPipeMax e
  | .phiOutMin e _ => net.phiPipeMax e
  | .phiOutMax e _ => net.phiPipeMax e
  | .compSplitPos _ _ => 0
  | .compSplitNeg _ _ => 0
  | .compTrapPos _ _ => 0
  | .compTrapNeg _ _ => 0
  | .compPlusMin _ _ => 0
  | .compPlusMax _ _ => 0
  | .compMinusMin c _ => net.phiElemMax (Sum.inl c)
  | .compMinusMax _ _ => 0
  | .elemFlowMin e _ => net.phiElemMax e
  | .elemFlowMax _ _ => 0
  | .boostUpper e _ => net.wpMax (net.elemTo e) - net.wpMin (net.elemFrom e) * net.gammaMax e
  | .boostLower e _ => net.wpMax (net.elemFrom e) * net.gammaMin e - net.wpMin (net.elemTo e)
  | .noboostUpper _ _ => 0
  | .noboostLower _ _ => 0

private lemma moegfLinRow_dot_sub_rhs {B L Gg Gng N P C R S : Type*}
    [Fintype B] [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype N] [Fintype P]
    [Fintype C] [Fintype R] [Fintype S] [DecidableEq B] [DecidableEq N]
    (net : MoegfNetwork B L Gg Gng N P C R S)
    (idx : MoegfLinIdx B L Gg Gng N P C R S net.horizon)
    (v : MoegfCoord B L Gg Gng N P C R S net.horizon → ℝ) :
    (∑ j, moegfLinRow net idx j * v j) - moegfLinRhs net idx =
      moegfLinSlack net (MoegfDispatch.ofCoord net v) idx := by
  have hev_prev_pgen : ∀ g (t : Fin net.horizon),
      (∑ g', ∑ t',
        (eqInd g' g * (-eqInd t' t + Option.elim (prevFin t) 0 (fun tp ↦ eqInd t' tp))) *
          v (.pGen g' t')) =
        -v (.pGen g t) +
          Option.elim (prevFin t) 0 (fun tp ↦ v (.pGen g tp)) := fun g t ↦ by
    have hsplit : ∀ g' t',
        (eqInd g' g * (-eqInd t' t + Option.elim (prevFin t) 0 (fun tp ↦ eqInd t' tp))) *
          v (.pGen g' t') =
        -(eqInd g' g * eqInd t' t * v (.pGen g' t')) +
          Option.elim (prevFin t) 0 (fun tp ↦ eqInd g' g * eqInd t' tp * v (.pGen g' t')) := by
      intro g' t'
      cases prevFin t <;> simp only [Option.elim_none, Option.elim_some] <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [sum_prod_eqInd g t (fun g' t' ↦ v (.pGen g' t'))]
    cases hpt : prevFin t with
    | none => simp
    | some tp =>
      simp only [Option.elim_some]
      rw [sum_prod_eqInd g tp (fun g' t' ↦ v (.pGen g' t'))]
  have hev_prev_lp : ∀ e (t : Fin net.horizon),
      (∑ e', ∑ t',
        (eqInd e' e * (eqInd t' t - Option.elim (prevFin t) 0 (fun tp ↦ eqInd t' tp))) *
          v (.linepack e' t')) =
        v (.linepack e t) -
          Option.elim (prevFin t) 0 (fun tp ↦ v (.linepack e tp)) := fun e t ↦ by
    have hsplit : ∀ e' t',
        (eqInd e' e * (eqInd t' t - Option.elim (prevFin t) 0 (fun tp ↦ eqInd t' tp))) *
          v (.linepack e' t') =
        (eqInd e' e * eqInd t' t * v (.linepack e' t')) -
          Option.elim (prevFin t) 0 (fun tp ↦ eqInd e' e * eqInd t' tp * v (.linepack e' t')) := by
      intro e' t'
      cases prevFin t <;> simp only [Option.elim_none, Option.elim_some] <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    rw [sum_prod_eqInd e t (fun e' t' ↦ v (.linepack e' t'))]
    cases hpt : prevFin t with
    | none => simp
    | some tp =>
      simp only [Option.elim_some]
      rw [sum_prod_eqInd e tp (fun e' t' ↦ v (.linepack e' t'))]
  cases idx with
  | pGenMin g t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      neg_mul, Finset.sum_neg_distrib, zero_mul, Finset.sum_const_zero, add_zero, sum_prod_eqInd]
    ring
  | pGenMax g t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      zero_mul, Finset.sum_const_zero, add_zero, sum_prod_eqInd]
  | rampDown g t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack,
      zero_mul, Finset.sum_const_zero, add_zero, hev_prev_pgen, prevPGen_eq_elim]
    simp only [MoegfDispatch.ofCoord]
    cases prevFin t <;> simp only [Option.elim_none, Option.elim_some] <;> ring
  | rampUp g t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack,
      zero_mul, Finset.sum_const_zero, add_zero]
    have hev' : (∑ g', ∑ t',
        (eqInd g' g * (eqInd t' t - Option.elim (prevFin t) 0 (fun tp ↦ eqInd t' tp))) *
          v (.pGen g' t')) =
        v (.pGen g t) - Option.elim (prevFin t) 0 (fun tp ↦ v (.pGen g tp)) := by
      have hneg : ∀ g' t',
          (eqInd g' g * (eqInd t' t - Option.elim (prevFin t) 0 (fun tp ↦ eqInd t' tp))) *
            v (.pGen g' t') =
          -((eqInd g' g * (-eqInd t' t + Option.elim (prevFin t) 0 (fun tp ↦ eqInd t' tp))) *
            v (.pGen g' t')) := fun g' t' ↦ by ring
      simp_rw [hneg, Finset.sum_neg_distrib, hev_prev_pgen]; ring
    rw [hev', prevPGen_eq_elim]
    simp only [MoegfDispatch.ofCoord]
    cases prevFin t <;> simp only [Option.elim_none, Option.elim_some] <;> ring
  | pFwdMin e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      neg_mul, Finset.sum_neg_distrib, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sum_prod_eqInd]
    ring
  | pFwdMax e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_prod_eqInd]
  | pRevMin e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      neg_mul, Finset.sum_neg_distrib, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sum_prod_eqInd]
    ring
  | pRevMax e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_prod_eqInd]
  | angleMin e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, branchAngleDiff_def, MoegfDispatch.ofCoord]
    rw [sum_weight_eqInd_mul _ t (fun i' t' ↦ v (.theta i' t'))]
    simp_rw [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_eqInd_mul]
    ring
  | angleMax e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, branchAngleDiff_def, MoegfDispatch.ofCoord]
    rw [sum_weight_eqInd_mul _ t (fun i' t' ↦ v (.theta i' t'))]
    simp_rw [sub_mul, Finset.sum_sub_distrib, sum_eqInd_mul]
  | kclPos i t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, MoegfDispatch.ofCoord]
    rw [sum_weight_eqInd_mul _ t (fun g' t' ↦ v (.pGen g' t')),
      sum_weight_eqInd_mul _ t (fun e' t' ↦ v (.pFwd e' t')),
      sum_weight_eqInd_mul _ t (fun e' t' ↦ v (.pRev e' t'))]
    simp_rw [neg_mul, Finset.sum_neg_distrib, sum_ite_eqInd]
    ring
  | kclNeg i t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, MoegfDispatch.ofCoord]
    rw [sum_weight_eqInd_mul _ t (fun g' t' ↦ v (.pGen g' t')),
      sum_weight_eqInd_mul _ t (fun e' t' ↦ v (.pFwd e' t')),
      sum_weight_eqInd_mul _ t (fun e' t' ↦ v (.pRev e' t'))]
    simp_rw [neg_mul, Finset.sum_neg_distrib, sum_ite_eqInd]
    ring
  | couplingPos g t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, MoegfDispatch.ofCoord]
    rw [sum_prod_eqInd (Sum.inl g) t (fun g' t' ↦ v (.pGen g' t')),
      sum_const_prod_eqInd (-(net.hhv * net.etaGpg g)) g t (fun x t' ↦ v (.phiGpg x t'))]
    ring
  | couplingNeg g t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, MoegfDispatch.ofCoord]
    have hpg : (∑ g', ∑ t', -(eqInd g' (Sum.inl g) * eqInd t' t) * v (.pGen g' t')) =
        -v (.pGen (Sum.inl g) t) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, sum_prod_eqInd]
    rw [hpg, sum_const_prod_eqInd (net.hhv * net.etaGpg g) g t (fun x t' ↦ v (.phiGpg x t'))]
    ring
  | supMin s t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      neg_mul, Finset.sum_neg_distrib, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sum_prod_eqInd]
    ring
  | supMax s t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_prod_eqInd]
  | wpMin m t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      neg_mul, Finset.sum_neg_distrib, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sum_prod_eqInd]
    ring
  | wpMax m t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_prod_eqInd]
  | nodalPos m t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    rw [sum_weight_eqInd_mul _ t (fun s' t' ↦ v (.phiSup s' t')),
      sum_weight_eqInd_mul _ t (fun e' t' ↦ v (.phiIn e' t')),
      sum_weight_eqInd_mul _ t (fun e' t' ↦ v (.phiOut e' t')),
      sum_weight_eqInd_mul _ t (fun e' t' ↦ v (.phiElem e' t')),
      sum_weight_eqInd_mul _ t (fun g' t' ↦ v (.phiGpg g' t'))]
    simp_rw [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_ite_eqInd]
    ring
  | nodalNeg m t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    rw [sum_weight_eqInd_mul _ t (fun s' t' ↦ v (.phiSup s' t')),
      sum_weight_eqInd_mul _ t (fun e' t' ↦ v (.phiIn e' t')),
      sum_weight_eqInd_mul _ t (fun e' t' ↦ v (.phiOut e' t')),
      sum_weight_eqInd_mul _ t (fun e' t' ↦ v (.phiElem e' t')),
      sum_weight_eqInd_mul _ t (fun g' t' ↦ v (.phiGpg g' t'))]
    simp_rw [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_ite_eqInd]
    ring
  | avgFlowPos e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    rw [sum_prod_eqInd e t (fun e' t' ↦ v (.phiPipe e' t')),
      sum_const_prod_eqInd (-0.5) e t (fun e' t' ↦ v (.phiIn e' t')),
      sum_const_prod_eqInd (-0.5) e t (fun e' t' ↦ v (.phiOut e' t'))]
    ring
  | avgFlowNeg e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    have h0 : (∑ e', ∑ t', -(eqInd e' e * eqInd t' t) * v (.phiPipe e' t')) =
        -v (.phiPipe e t) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, sum_prod_eqInd]
    rw [h0, sum_const_prod_eqInd 0.5 e t (fun e' t' ↦ v (.phiIn e' t')),
      sum_const_prod_eqInd 0.5 e t (fun e' t' ↦ v (.phiOut e' t'))]
    ring
  | linepackPos e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    rw [sum_prod_eqInd e t (fun e' t' ↦ v (.linepack e' t')),
      sum_const_prod_eqInd (-net.linepackPsi e) e t (fun e' t' ↦ v (.wpAvg e' t'))]
    ring
  | linepackNeg e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    have h0 : (∑ e', ∑ t', -(eqInd e' e * eqInd t' t) * v (.linepack e' t')) =
        -v (.linepack e t) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, sum_prod_eqInd]
    rw [h0, sum_const_prod_eqInd (net.linepackPsi e) e t (fun e' t' ↦ v (.wpAvg e' t'))]
    ring
  | continuityPos e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, hev_prev_lp, prevLinepack_eq_elim]
    rw [sum_const_prod_eqInd (-net.dtau) e t (fun e' t' ↦ v (.phiIn e' t')),
      sum_const_prod_eqInd net.dtau e t (fun e' t' ↦ v (.phiOut e' t'))]
    simp only [MoegfDispatch.ofCoord]
    cases prevFin t <;> simp only [Option.elim_none, Option.elim_some] <;> ring
  | continuityNeg e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    have hev' : (∑ e', ∑ t',
        (eqInd e' e * (-eqInd t' t + Option.elim (prevFin t) 0 (fun tp ↦ eqInd t' tp))) *
          v (.linepack e' t')) =
        -v (.linepack e t) + Option.elim (prevFin t) 0 (fun tp ↦ v (.linepack e tp)) := by
      have hneg : ∀ e' t',
          (eqInd e' e * (-eqInd t' t + Option.elim (prevFin t) 0 (fun tp ↦ eqInd t' tp))) *
            v (.linepack e' t') =
          -((eqInd e' e * (eqInd t' t - Option.elim (prevFin t) 0 (fun tp ↦ eqInd t' tp))) *
            v (.linepack e' t')) := fun e' t' ↦ by ring
      simp_rw [hneg, Finset.sum_neg_distrib, hev_prev_lp]; ring
    rw [hev', sum_const_prod_eqInd net.dtau e t (fun e' t' ↦ v (.phiIn e' t')),
      sum_const_prod_eqInd (-net.dtau) e t (fun e' t' ↦ v (.phiOut e' t')), prevLinepack_eq_elim]
    simp only [MoegfDispatch.ofCoord]
    cases prevFin t <;> simp only [Option.elim_none, Option.elim_some] <;> ring
  | phiPipeMin e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      neg_mul, Finset.sum_neg_distrib, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sum_prod_eqInd]
    ring
  | phiPipeMax e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_prod_eqInd]
  | phiInMin e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      neg_mul, Finset.sum_neg_distrib, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sum_prod_eqInd]
    ring
  | phiInMax e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_prod_eqInd]
  | phiOutMin e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      neg_mul, Finset.sum_neg_distrib, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sum_prod_eqInd]
    ring
  | phiOutMax e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_prod_eqInd]
  | compSplitPos c t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      neg_mul, Finset.sum_neg_distrib, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sum_prod_eqInd]
    ring
  | compSplitNeg c t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      neg_mul, Finset.sum_neg_distrib, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sum_prod_eqInd]
    ring
  | compTrapPos c t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    rw [sum_prod_eqInd c t (fun x t' ↦ v (.phiCompTrap x t')),
      sum_const_prod_eqInd (-net.compTrapCoeff c) c t (fun x t' ↦ v (.phiCompPlus x t'))]
    ring
  | compTrapNeg c t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    have h0 : (∑ x : C, ∑ t', -(eqInd x c * eqInd t' t) * v (.phiCompTrap x t')) =
        -v (.phiCompTrap c t) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, sum_prod_eqInd]
    rw [h0, sum_const_prod_eqInd (net.compTrapCoeff c) c t (fun x t' ↦ v (.phiCompPlus x t'))]
    ring
  | compPlusMin c t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      neg_mul, Finset.sum_neg_distrib, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      sum_prod_eqInd]
    ring
  | compPlusMax c t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    rw [sum_prod_eqInd c t (fun x t' ↦ v (.phiCompPlus x t')),
      sum_const_prod_eqInd (-net.phiElemMax (Sum.inl c)) (Sum.inl c) t
        (fun e' t' ↦ v (.zElem e' t'))]
    ring
  | compMinusMin c t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    have h2 : (∑ x : C, ∑ t', -(eqInd x c * eqInd t' t) * v (.phiCompMinus x t')) =
        -v (.phiCompMinus c t) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, sum_prod_eqInd]
    rw [sum_const_prod_eqInd (net.phiElemMax (Sum.inl c)) (Sum.inl c) t
        (fun e' t' ↦ v (.zElem e' t')), h2]
    ring
  | compMinusMax c t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, MoegfDispatch.ofCoord,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add, sum_prod_eqInd]
    ring
  | elemFlowMin e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    have h2 : (∑ e', ∑ t', -(eqInd e' e * eqInd t' t) * v (.phiElem e' t')) =
        -v (.phiElem e t) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, sum_prod_eqInd]
    rw [sum_const_prod_eqInd (net.phiElemMax e) e t (fun e' t' ↦ v (.zElem e' t')), h2]
    ring
  | elemFlowMax e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    rw [sum_prod_eqInd e t (fun e' t' ↦ v (.phiElem e' t')),
      sum_const_prod_eqInd (-net.phiElemMax e) e t (fun e' t' ↦ v (.zElem e' t'))]
    ring
  | boostUpper e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    have hwp : (∑ m', ∑ t',
        (eqInd m' (net.elemTo e) - net.gammaMax e * eqInd m' (net.elemFrom e)) * eqInd t' t *
          v (.wp m' t')) =
        v (.wp (net.elemTo e) t) - net.gammaMax e * v (.wp (net.elemFrom e) t) := by
      rw [sum_weight_eqInd_mul _ t (fun m' t' ↦ v (.wp m' t'))]
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sum_eqInd_mul]
    rw [hwp, sum_const_prod_eqInd
      (net.wpMax (net.elemTo e) - net.wpMin (net.elemFrom e) * net.gammaMax e) e t
      (fun e' t' ↦ v (.zElem e' t'))]
    ring
  | boostLower e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    have hwp : (∑ m', ∑ t',
        (net.gammaMin e * eqInd m' (net.elemFrom e) - eqInd m' (net.elemTo e)) * eqInd t' t *
          v (.wp m' t')) =
        net.gammaMin e * v (.wp (net.elemFrom e) t) - v (.wp (net.elemTo e) t) := by
      rw [sum_weight_eqInd_mul _ t (fun m' t' ↦ v (.wp m' t'))]
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sum_eqInd_mul]
    rw [hwp, sum_const_prod_eqInd
      (net.wpMax (net.elemFrom e) * net.gammaMin e - net.wpMin (net.elemTo e)) e t
      (fun e' t' ↦ v (.zElem e' t'))]
    ring
  | noboostUpper e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    have hwp : (∑ m', ∑ t',
        (eqInd m' (net.elemTo e) - eqInd m' (net.elemFrom e)) * eqInd t' t * v (.wp m' t')) =
        v (.wp (net.elemTo e) t) - v (.wp (net.elemFrom e) t) := by
      rw [sum_weight_eqInd_mul _ t (fun m' t' ↦ v (.wp m' t'))]
      simp_rw [sub_mul, Finset.sum_sub_distrib, sum_eqInd_mul]
    rw [hwp, sum_const_prod_eqInd
      (-(net.wpMax (net.elemTo e) - net.wpMin (net.elemFrom e))) e t
      (fun e' t' ↦ v (.zElem e' t'))]
    ring
  | noboostLower e t =>
    simp only [sum_moegfCoord, moegfLinRow, moegfLinRhs, moegfLinSlack, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, MoegfDispatch.ofCoord]
    have hwp : (∑ m', ∑ t',
        (eqInd m' (net.elemFrom e) - eqInd m' (net.elemTo e)) * eqInd t' t * v (.wp m' t')) =
        v (.wp (net.elemFrom e) t) - v (.wp (net.elemTo e) t) := by
      rw [sum_weight_eqInd_mul _ t (fun m' t' ↦ v (.wp m' t'))]
      simp_rw [sub_mul, Finset.sum_sub_distrib, sum_eqInd_mul]
    rw [hwp, sum_const_prod_eqInd
      (-(net.wpMax (net.elemFrom e) - net.wpMin (net.elemTo e))) e t
      (fun e' t' ↦ v (.zElem e' t'))]
    ring

end

@[expose] public section

/-- Canonical instantiation of `GeneralMinlp` for a given MOEGF network `net`. -/
noncomputable def moegfGeneralMinlp {B L Gg Gng N P C R S : Type*}
    [Fintype Gg] [Fintype Gng] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) :
    GeneralMinlp (MoegfCoord B L Gg Gng N P C R S net.horizon)
      (L × Fin net.horizon ⊕ L × Fin net.horizon)
      (P × Fin net.horizon ⊕ P × Fin net.horizon)
      (MoegfLinIdx B L Gg Gng N P C R S net.horizon) where
  f0 v := moegfObjective net (MoegfDispatch.ofCoord net v)
  hElec := Sum.elim
    (fun p v ↦ elecFwdResidual net (MoegfDispatch.ofCoord net v) p.1 p.2)
    (fun p v ↦ elecRevResidual net (MoegfDispatch.ofCoord net v) p.1 p.2)
  hGas := Sum.elim
    (fun p v ↦ pipeFlowResidual net (MoegfDispatch.ofCoord net v) p.1 p.2)
    (fun p v ↦ avgPressureResidual net (MoegfDispatch.ofCoord net v) p.1 p.2)
  linA := moegfLinRow net
  linB := moegfLinRhs net
  binSet := {c | ∃ e t, c = .zElem e t}

@[simp]
lemma moegfGeneralMinlp_f0 {B L Gg Gng N P C R S : Type*}
    [Fintype Gg] [Fintype Gng] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) (v) :
    (moegfGeneralMinlp net).f0 v = moegfObjective net (MoegfDispatch.ofCoord net v) := rfl

@[simp]
lemma moegfGeneralMinlp_hElec_inl {B L Gg Gng N P C R S : Type*}
    [Fintype Gg] [Fintype Gng] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) (p : L × Fin net.horizon) (v) :
    (moegfGeneralMinlp net).hElec (Sum.inl p) v =
      elecFwdResidual net (MoegfDispatch.ofCoord net v) p.1 p.2 := rfl

@[simp]
lemma moegfGeneralMinlp_hElec_inr {B L Gg Gng N P C R S : Type*}
    [Fintype Gg] [Fintype Gng] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) (p : L × Fin net.horizon) (v) :
    (moegfGeneralMinlp net).hElec (Sum.inr p) v =
      elecRevResidual net (MoegfDispatch.ofCoord net v) p.1 p.2 := rfl

@[simp]
lemma moegfGeneralMinlp_hGas_inl {B L Gg Gng N P C R S : Type*}
    [Fintype Gg] [Fintype Gng] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) (p : P × Fin net.horizon) (v) :
    (moegfGeneralMinlp net).hGas (Sum.inl p) v =
      pipeFlowResidual net (MoegfDispatch.ofCoord net v) p.1 p.2 := rfl

@[simp]
lemma moegfGeneralMinlp_hGas_inr {B L Gg Gng N P C R S : Type*}
    [Fintype Gg] [Fintype Gng] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) (p : P × Fin net.horizon) (v) :
    (moegfGeneralMinlp net).hGas (Sum.inr p) v =
      avgPressureResidual net (MoegfDispatch.ofCoord net v) p.1 p.2 := rfl

@[simp]
lemma moegfGeneralMinlp_linA {B L Gg Gng N P C R S : Type*}
    [Fintype Gg] [Fintype Gng] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) :
    (moegfGeneralMinlp net).linA = moegfLinRow net := rfl

@[simp]
lemma moegfGeneralMinlp_linB {B L Gg Gng N P C R S : Type*}
    [Fintype Gg] [Fintype Gng] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) :
    (moegfGeneralMinlp net).linB = moegfLinRhs net := rfl

@[simp]
lemma moegfGeneralMinlp_binSet {B L Gg Gng N P C R S : Type*}
    [Fintype Gg] [Fintype Gng] [Fintype S]
    (net : MoegfNetwork B L Gg Gng N P C R S) :
    (moegfGeneralMinlp net).binSet = {c | ∃ e t, c = .zElem e t} := rfl

/-- Exact equivalence between `IsMoegfFeasible net x` and
`(moegfGeneralMinlp net).IsFeasible x.toCoord`. -/
theorem isMoegfFeasible_iff_generalMinlp {B L Gg Gng N P C R S : Type*}
    [Fintype B] [Fintype L] [Fintype Gg] [Fintype Gng] [Fintype N] [Fintype P]
    [Fintype C] [Fintype R] [Fintype S] [DecidableEq B] [DecidableEq N]
    (net : MoegfNetwork B L Gg Gng N P C R S) (x : MoegfDispatch net) :
    IsMoegfFeasible net x ↔ (moegfGeneralMinlp net).IsFeasible x.toCoord := by
  rw [isMoegfFeasible_iff_generalForm]
  simp only [GeneralMinlp.IsFeasible, moegfGeneralMinlp_linA, moegfGeneralMinlp_linB,
    moegfGeneralMinlp_binSet]
  constructor
  · rintro ⟨helec, hgas, hlin, hbin⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨e, t⟩ | ⟨e, t⟩)
      · simpa using (helec e t).1
      · simpa using (helec e t).2
    · rintro (⟨e, t⟩ | ⟨e, t⟩)
      · simpa using (hgas e t).1
      · simpa using (hgas e t).2
    · intro idx
      rw [← sub_nonpos, moegfLinRow_dot_sub_rhs, MoegfDispatch.ofCoord_toCoord]
      exact hlin idx
    · rintro c ⟨e, t, rfl⟩
      exact hbin e t
  · rintro ⟨helec, hgas, hlin, hbin⟩
    refine ⟨fun e t ↦ ⟨by simpa using helec (Sum.inl (e, t)),
        by simpa using helec (Sum.inr (e, t))⟩,
      fun e t ↦ ⟨by simpa using hgas (Sum.inl (e, t)),
        by simpa using hgas (Sum.inr (e, t))⟩,
      fun idx ↦ ?_, fun e t ↦ hbin (.zElem e t) ⟨e, t, rfl⟩⟩
    rw [← MoegfDispatch.ofCoord_toCoord x, ← moegfLinRow_dot_sub_rhs net idx x.toCoord]
    exact sub_nonpos.mpr (hlin idx)

/-- `GeneralMinlp` instance for `sampleNetwork`. -/
noncomputable abbrev sampleGeneralMinlp := moegfGeneralMinlp sampleNetwork

/-- Joint satisfiability of `sampleGeneralMinlp` at `sampleDispatch.toCoord`. -/
theorem isFeasible_sampleGeneralMinlp :
    sampleGeneralMinlp.IsFeasible sampleDispatch.toCoord :=
  (isMoegfFeasible_iff_generalMinlp sampleNetwork sampleDispatch).mp isMoegfFeasible_sampleDispatch

end

end GeneralMinlpForm

end Papers.arxiv_2106_13240

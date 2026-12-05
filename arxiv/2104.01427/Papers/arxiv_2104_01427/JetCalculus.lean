module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sradharam Swain, Bikash Sahoo, and Manjit
   Singh, "Group invariant solutions and Conservation laws of the nonlinear Gardner-Kawahara
   equation", arXiv:2104.01427 (2021-04-03), https://arxiv.org/abs/2104.01427. Original paper
   copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.EvolutionSymmetry.HigherOrderProlongation
public import Papers.arxiv_2104_01427.Equation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fifth-Order Jet Calculus and Prolongation Bridge for the NLGK Equation

This module connects the nonlinear Gardner–Kawahara (NLGK) PDE (`Eq. (1.2)` / `Eq. (2.4)`) from
`Papers.arxiv_2104_01427.Equation` with the canonical `(1+1)`-dimensional Lie point symmetry and
fifth-order jet prolongation framework in
`PaperLib.Analysis.PDE.EvolutionSymmetry.HigherOrderProlongation`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Derivative and constancy bridges to `EvolutionSymmetry`: `Papers.arxiv_2104_01427.dxtIter`,
  `Papers.arxiv_2104_01427.contDiffAt_dxIter`, `Papers.arxiv_2104_01427.contDiffAt_dt`,
  `Papers.arxiv_2104_01427.dt_dxIter_eq_dxtIter`,
  `Papers.arxiv_2104_01427.dt_dxIter_one_eq`,
  `Papers.arxiv_2104_01427.eq_const_of_partial_eq_zero`,
  `Papers.arxiv_2104_01427.eq_of_partialU_eq_zero`.
- Fifth-order NLGK jet residual and symmetry predicates:
  `Papers.arxiv_2104_01427.nlgkJetResidual`,
  `Papers.arxiv_2104_01427.nlgkJetResidual_jet5Ext2D_eq`,
  `Papers.arxiv_2104_01427.IsNlgkJetSymmetryOn`,
  `Papers.arxiv_2104_01427.IsNlgkJetSymmetry`.
- Prolongation helpers and section-level invariance bridges:
  `Papers.arxiv_2104_01427.nlgkCharacteristic`,
  `Papers.arxiv_2104_01427.nlgkProlongT`, `Papers.arxiv_2104_01427.nlgkProlongX`,
  `Papers.arxiv_2104_01427.prolong5Nlgk`,
  `Papers.arxiv_2104_01427.prolong5EvolutionAction_nlgkJetResidual_eq`,
  `Papers.arxiv_2104_01427.prolong5EvolutionAction_nlgkJetResidual_jet5Ext2D_eq`,
  `Papers.arxiv_2104_01427.prolong5EvolutionAction_nlgkJetResidual_eq_zero_of_isNlgkSolutionOn`.

## Source correspondence

Cites `mat-template.tex`:
- Section 1 and Section 2:
  `Papers.arxiv_2104_01427.nlgkJetResidual`,
  `Papers.arxiv_2104_01427.nlgkJetResidual_jet5Ext2D_eq`.
- Section 2 (`\label{eq2.3}`–`\label{eq2.10}`):
  `Papers.arxiv_2104_01427.nlgkCharacteristic`, `Papers.arxiv_2104_01427.nlgkProlongT`,
  `Papers.arxiv_2104_01427.nlgkProlongX`, `Papers.arxiv_2104_01427.prolong5Nlgk`,
  `Papers.arxiv_2104_01427.IsNlgkJetSymmetryOn`,
  `Papers.arxiv_2104_01427.IsNlgkJetSymmetry`.

## Source notes

None. (See `Symmetry.lean` for Section 2 notes on literal Eqs. `(2.11)` and `(2.15)`.)
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_01427

open EvolutionSymmetry Filter Set
open scoped ContDiff Topology

/-! ### Bridges between `Equation` derivatives and `EvolutionSymmetry` -/

/-- Mixed partial derivative $\partial_x^i \partial_t^j u(x, t)$ of `u : ℝ × ℝ → ℝ` at
`p = (x, t)`, wrapping `EvolutionSymmetry.partialXT`. -/
def dxtIter (i j : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialXT i j u p.1 p.2

/-- Definitional formula for `Papers.arxiv_2104_01427.dxtIter`. -/
lemma dxtIter_def (i j : ℕ) (u : ℝ × ℝ → ℝ) :
    dxtIter i j u = fun p ↦ partialXT i j u p.1 p.2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.dxtIter`. -/
@[simp, grind =] lemma dxtIter_apply (i j : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dxtIter i j u p =
      iteratedDeriv i (fun y ↦ iteratedDeriv j (fun s ↦ u (y, s)) p.2) p.1 := by
  dsimp only [dxtIter_def]
  rw [partialXT_def]

/-- `dxIter k u (x, t)` agrees with `EvolutionSymmetry.partialXT k 0 u x t`. -/
lemma dxIter_eq_partialXT (k : ℕ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    dxIter k u (x, t) = partialXT k 0 u x t := by
  simp [dxIter_apply, partialXT_def]

/-- `dt u (x, t)` agrees with `EvolutionSymmetry.partialXT 0 1 u x t`. -/
lemma dt_eq_partialXT (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    dt u (x, t) = partialXT 0 1 u x t := by
  simp [dt_apply, partialXT_def]

/-- `dxtIter k 0` agrees with `dxIter k`. -/
lemma dxtIter_zero_right (k : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dxtIter k 0 u p = dxIter k u p := by
  simp [dxtIter_apply, dxIter_apply]

/-- `dxtIter 0 1` agrees with `dt`. -/
lemma dxtIter_zero_one (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    dxtIter 0 1 u p = dt u p := by
  simp [dxtIter_apply, dt_apply]

/-- Spatial regularity `ContDiffAt ℝ n (dxIter k u) p` from joint `ContDiffAt ℝ (n + k) u p`. -/
theorem contDiffAt_dxIter {n k : ℕ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ (n + k : ℕ) u p) : ContDiffAt ℝ n (dxIter k u) p := by
  have heq : dxIter k u = fun q : ℝ × ℝ ↦ partialXT k 0 u q.1 q.2 :=
    funext fun q ↦ dxIter_eq_partialXT k u q.1 q.2
  rw [heq]
  exact contDiffAt_partialXT (hu.of_le (by exact_mod_cast (by omega : n + k + 0 ≤ n + k)))

/-- Joint regularity `ContDiffAt ℝ n (dt u) p` from `ContDiffAt ℝ (n + 1) u p`. -/
theorem contDiffAt_dt {n : ℕ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ (n + 1 : ℕ) u p) : ContDiffAt ℝ n (dt u) p := by
  have heq : dt u = fun q : ℝ × ℝ ↦ partialXT 0 1 u q.1 q.2 :=
    funext fun q ↦ dt_eq_partialXT u q.1 q.2
  rw [heq]
  exact contDiffAt_partialXT (hu.of_le (by exact_mod_cast (by omega : n + 0 + 1 ≤ n + 1)))

/-- Schwarz commutation $\partial_t (\partial_x^k u) = \partial_x^k (\partial_t u)$ at `p` for
`ContDiffAt ℝ (k + 1) u p`. -/
theorem dt_dxIter_eq_dxtIter {k : ℕ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu : ContDiffAt ℝ (k + 1 : ℕ) u p) :
    dt (dxIter k u) p = dxtIter k 1 u p := by
  have heq : dxIter k u = fun q : ℝ × ℝ ↦ partialXT k 0 u q.1 q.2 :=
    funext fun q ↦ dxIter_eq_partialXT k u q.1 q.2
  rw [dt_apply, heq]
  exact deriv_partialXT_t (hu.of_le (by exact_mod_cast (by omega : k + 0 + 1 ≤ k + 1)))

/-- Mixed derivative symmetry $\partial_t (\partial_x v) = \partial_x (\partial_t v)$ for `C^2`
functions. -/
theorem dt_dxIter_one_eq {v : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hv : ContDiffAt ℝ 2 v p) :
    dt (dxIter 1 v) p = dxIter 1 (dt v) p := by
  rw [dt_dxIter_eq_dxtIter hv]
  simp [dxtIter_apply, dxIter_apply, dt_apply]

/-- A differentiable function on $\mathbb{R}^3$ whose three coordinate partials vanish is
constant. -/
theorem eq_const_of_partial_eq_zero {f : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (hx : ∀ p, partialX f p = 0) (ht : ∀ p, partialT f p = 0)
    (hu : ∀ p, partialU f p = 0) :
    ∃ c : ℝ, f = fun _ ↦ c := by
  refine ⟨f (0, 0, 0), funext fun p ↦ is_const_of_fderiv_eq_zero hf (fun q ↦ ?_) p (0, 0, 0)⟩
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  rw [fderiv_base_eq_coord_sum (hf q) δ, hx q, ht q, hu q]
  simp

/-- A differentiable function on $\mathbb{R}^3$ with `partialU f = 0` is independent of `u`. -/
theorem eq_of_partialU_eq_zero {f : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (hu : ∀ p, partialU f p = 0) (x t u : ℝ) :
    f (x, t, u) = f (x, t, 0) := by
  have hs : Differentiable ℝ (fun w : ℝ ↦ f (x, t, w)) := fun w ↦
    (hf (x, t, w)).comp w
      ((differentiableAt_const x).prodMk ((differentiableAt_const t).prodMk differentiableAt_id))
  refine is_const_of_deriv_eq_zero hs (fun w ↦ ?_) u 0
  have hd := (hasDerivAt_sliceU (p := (x, t, w)) (hf (x, t, w))).deriv
  dsimp only at hd
  rw [hd]
  exact hu _

/-- A differentiable function on $\mathbb{R}^3$ whose `x`- and `u`-partials vanish depends only
on `t`. -/
theorem eq_of_partialX_partialU_eq_zero {f : ℝ × ℝ × ℝ → ℝ} (hf : Differentiable ℝ f)
    (hx : ∀ p, partialX f p = 0) (hu : ∀ p, partialU f p = 0) (x t u : ℝ) :
    f (x, t, u) = f (0, t, 0) := by
  have hs : Differentiable ℝ (fun y : ℝ ↦ f (y, t, 0)) := fun y ↦
    (hf (y, t, 0)).comp y
      (differentiableAt_id.prodMk ((differentiableAt_const t).prodMk (differentiableAt_const 0)))
  have hxt : f (x, t, 0) = f (0, t, 0) := is_const_of_deriv_eq_zero hs (fun y ↦ by
    have hd := (hasDerivAt_sliceX (p := (y, t, 0)) (hf (y, t, 0))).deriv
    dsimp only at hd
    rw [hd]
    exact hx _) x 0
  exact (eq_of_partialU_eq_zero hf hu x t u).trans hxt

/-! ### Fifth-order NLGK jet residual and symmetry predicates -/

/-- Fifth-order PDE jet residual $\Delta_1 = u_t + a u_x + \lambda u u_x - \alpha u^2 u_x
+ \mu u_{xxx} + \beta u_{xxxxx}$ on `Jet5Pt2D` (`Eq. (1.2)` / `Eq. (2.4)`). -/
def nlgkJetResidual (a lam al mu be : ℝ) (j : Jet5Pt2D) : ℝ :=
  (j5ToJ1 j).2.2 + a * (j5ToJ1 j).2.1 + lam * (j5ToJ1 j).1.2.2 * (j5ToJ1 j).2.1 -
    al * (j5ToJ1 j).1.2.2 ^ 2 * (j5ToJ1 j).2.1 + mu * j.1.1.2.1 + be * j.2.1

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkJetResidual`. -/
lemma nlgkJetResidual_def (a lam al mu be : ℝ) :
    nlgkJetResidual a lam al mu be = fun j : Jet5Pt2D ↦
      (j5ToJ1 j).2.2 + a * (j5ToJ1 j).2.1 + lam * (j5ToJ1 j).1.2.2 * (j5ToJ1 j).2.1 -
        al * (j5ToJ1 j).1.2.2 ^ 2 * (j5ToJ1 j).2.1 + mu * j.1.1.2.1 + be * j.2.1 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkJetResidual`. -/
@[simp, grind =] lemma nlgkJetResidual_apply (a lam al mu be : ℝ) (j : Jet5Pt2D) :
    nlgkJetResidual a lam al mu be j =
      (j5ToJ1 j).2.2 + a * (j5ToJ1 j).2.1 + lam * (j5ToJ1 j).1.2.2 * (j5ToJ1 j).2.1 -
        al * (j5ToJ1 j).1.2.2 ^ 2 * (j5ToJ1 j).2.1 + mu * j.1.1.2.1 + be * j.2.1 :=
  rfl

/-- Evaluating `nlgkJetResidual` along `jet5Ext2D u x t` recovers `nlgkResidual`. -/
theorem nlgkJetResidual_jet5Ext2D_eq (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    nlgkJetResidual a lam al mu be (jet5Ext2D u x t) = nlgkResidual a lam al mu be u (x, t) := by
  rw [nlgkJetResidual_apply, nlgkResidual_apply, j5ToJ1_jet5Ext2D, jet1Ext2D_fst,
    jet1Ext2D_snd_fst, jet1Ext2D_snd_snd]
  simp only [jet5Ext2D_def, jet4Ext2D_def, jet3Ext2D_def, partialXT_def,
    dt_apply, dxIter_apply, iteratedDeriv_zero, iteratedDeriv_one]

/-- Infinitesimal Lie point symmetry of the NLGK equation on a jet locus `S ⊆ Jet5Pt2D`
(`Eq. (2.3)`). -/
def IsNlgkJetSymmetryOn (a lam al mu be : ℝ) (S : Set Jet5Pt2D)
    (V : PointVectorField2D) : Prop :=
  IsFifthOrderEvolutionSymmetryOn (nlgkJetResidual a lam al mu be) S V

/-- Definitional characterization of `Papers.arxiv_2104_01427.IsNlgkJetSymmetryOn`. -/
lemma isNlgkJetSymmetryOn_def (a lam al mu be : ℝ) (S : Set Jet5Pt2D)
    (V : PointVectorField2D) :
    IsNlgkJetSymmetryOn a lam al mu be S V =
      IsFifthOrderEvolutionSymmetryOn (nlgkJetResidual a lam al mu be) S V :=
  rfl

/-- Logical characterization of `Papers.arxiv_2104_01427.IsNlgkJetSymmetryOn`. -/
@[simp, grind =] lemma isNlgkJetSymmetryOn_iff (a lam al mu be : ℝ) (S : Set Jet5Pt2D)
    (V : PointVectorField2D) :
    IsNlgkJetSymmetryOn a lam al mu be S V ↔
      ∀ j ∈ S, nlgkJetResidual a lam al mu be j = 0 →
        V.prolong5EvolutionAction (nlgkJetResidual a lam al mu be) j = 0 :=
  isFifthOrderEvolutionSymmetryOn_iff _ _ _

lemma IsNlgkJetSymmetryOn.zero (a lam al mu be : ℝ) (S : Set Jet5Pt2D) :
    IsNlgkJetSymmetryOn a lam al mu be S 0 :=
  IsFifthOrderEvolutionSymmetryOn.zero _ S

lemma IsNlgkJetSymmetryOn.smul {a lam al mu be : ℝ} {S : Set Jet5Pt2D} {V : PointVectorField2D}
    (hV : IsNlgkJetSymmetryOn a lam al mu be S V) (c : ℝ) :
    IsNlgkJetSymmetryOn a lam al mu be S (c • V) :=
  IsFifthOrderEvolutionSymmetryOn.smul hV c

lemma IsNlgkJetSymmetryOn.neg {a lam al mu be : ℝ} {S : Set Jet5Pt2D} {V : PointVectorField2D}
    (hV : IsNlgkJetSymmetryOn a lam al mu be S V) :
    IsNlgkJetSymmetryOn a lam al mu be S (-V) :=
  IsFifthOrderEvolutionSymmetryOn.neg hV

lemma IsNlgkJetSymmetryOn.mono {a lam al mu be : ℝ} {S S' : Set Jet5Pt2D}
    {V : PointVectorField2D} (hV : IsNlgkJetSymmetryOn a lam al mu be S V) (hS : S' ⊆ S) :
    IsNlgkJetSymmetryOn a lam al mu be S' V :=
  IsFifthOrderEvolutionSymmetryOn.mono hV hS

lemma IsNlgkJetSymmetryOn.add {a lam al mu be : ℝ} {S : Set Jet5Pt2D}
    {V W : PointVectorField2D}
    (hV : IsNlgkJetSymmetryOn a lam al mu be S V)
    (hW : IsNlgkJetSymmetryOn a lam al mu be S W)
    (hV1 : ∀ j ∈ S, ContDiffAt ℝ 5 V.xi (j5ToJ1 j).1)
    (hV2 : ∀ j ∈ S, ContDiffAt ℝ 5 V.eta (j5ToJ1 j).1)
    (hV3 : ∀ j ∈ S, ContDiffAt ℝ 5 V.phi (j5ToJ1 j).1)
    (hW1 : ∀ j ∈ S, ContDiffAt ℝ 5 W.xi (j5ToJ1 j).1)
    (hW2 : ∀ j ∈ S, ContDiffAt ℝ 5 W.eta (j5ToJ1 j).1)
    (hW3 : ∀ j ∈ S, ContDiffAt ℝ 5 W.phi (j5ToJ1 j).1) :
    IsNlgkJetSymmetryOn a lam al mu be S (V + W) :=
  IsFifthOrderEvolutionSymmetryOn.add hV hW hV1 hV2 hV3 hW1 hW2 hW3

/-- Global infinitesimal Lie point symmetry of the NLGK equation on `Set.univ : Set Jet5Pt2D`
(`Eq. (2.3)`). -/
def IsNlgkJetSymmetry (a lam al mu be : ℝ) (V : PointVectorField2D) : Prop :=
  IsFifthOrderEvolutionSymmetryOn (nlgkJetResidual a lam al mu be) Set.univ V

/-- Definitional characterization of `Papers.arxiv_2104_01427.IsNlgkJetSymmetry`. -/
lemma isNlgkJetSymmetry_def (a lam al mu be : ℝ) (V : PointVectorField2D) :
    IsNlgkJetSymmetry a lam al mu be V =
      IsFifthOrderEvolutionSymmetryOn (nlgkJetResidual a lam al mu be) Set.univ V :=
  rfl

/-- Logical characterization of `Papers.arxiv_2104_01427.IsNlgkJetSymmetry`. -/
@[simp, grind =] lemma isNlgkJetSymmetry_iff (a lam al mu be : ℝ) (V : PointVectorField2D) :
    IsNlgkJetSymmetry a lam al mu be V ↔
      ∀ j : Jet5Pt2D, nlgkJetResidual a lam al mu be j = 0 →
        V.prolong5EvolutionAction (nlgkJetResidual a lam al mu be) j = 0 := by
  simp [isNlgkJetSymmetry_def]

lemma IsNlgkJetSymmetry.isNlgkJetSymmetryOn {a lam al mu be : ℝ} {V : PointVectorField2D}
    (hV : IsNlgkJetSymmetry a lam al mu be V) (S : Set Jet5Pt2D) :
    IsNlgkJetSymmetryOn a lam al mu be S V :=
  IsFifthOrderEvolutionSymmetryOn.mono hV (subset_univ S)

lemma IsNlgkJetSymmetry.zero (a lam al mu be : ℝ) : IsNlgkJetSymmetry a lam al mu be 0 :=
  IsFifthOrderEvolutionSymmetryOn.zero _ _

lemma IsNlgkJetSymmetry.smul {a lam al mu be : ℝ} {V : PointVectorField2D}
    (hV : IsNlgkJetSymmetry a lam al mu be V) (c : ℝ) :
    IsNlgkJetSymmetry a lam al mu be (c • V) :=
  IsFifthOrderEvolutionSymmetryOn.smul hV c

lemma IsNlgkJetSymmetry.neg {a lam al mu be : ℝ} {V : PointVectorField2D}
    (hV : IsNlgkJetSymmetry a lam al mu be V) :
    IsNlgkJetSymmetry a lam al mu be (-V) :=
  IsFifthOrderEvolutionSymmetryOn.neg hV

lemma IsNlgkJetSymmetry.add {a lam al mu be : ℝ} {V W : PointVectorField2D}
    (hV : IsNlgkJetSymmetry a lam al mu be V)
    (hW : IsNlgkJetSymmetry a lam al mu be W)
    (hV1 : ContDiff ℝ 5 V.xi) (hV2 : ContDiff ℝ 5 V.eta) (hV3 : ContDiff ℝ 5 V.phi)
    (hW1 : ContDiff ℝ 5 W.xi) (hW2 : ContDiff ℝ 5 W.eta) (hW3 : ContDiff ℝ 5 W.phi) :
    IsNlgkJetSymmetry a lam al mu be (V + W) :=
  IsFifthOrderEvolutionSymmetryOn.add hV hW (fun _ _ ↦ hV1.contDiffAt) (fun _ _ ↦ hV2.contDiffAt)
    (fun _ _ ↦ hV3.contDiffAt) (fun _ _ ↦ hW1.contDiffAt) (fun _ _ ↦ hW2.contDiffAt)
    (fun _ _ ↦ hW3.contDiffAt)

/-! ### NLGK prolongation helpers and section-level invariance bridges -/

/-- Characteristic $Q = \phi - \xi u_x - \eta u_t$ of `V` evaluated along `u` at `p`. -/
def nlgkCharacteristic (V : PointVectorField2D) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  V.characteristic (jet1Ext2D u p.1 p.2)

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkCharacteristic`. -/
lemma nlgkCharacteristic_def (V : PointVectorField2D) (u : ℝ × ℝ → ℝ) :
    nlgkCharacteristic V u = fun p ↦ V.characteristic (jet1Ext2D u p.1 p.2) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkCharacteristic`. -/
@[simp, grind =] lemma nlgkCharacteristic_apply (V : PointVectorField2D) (u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    nlgkCharacteristic V u p = V.characteristic (jet1Ext2D u p.1 p.2) :=
  rfl

/-- Temporal first prolongation coefficient $\eta^t$ along `u` at `p`, wrapping
`PointVectorField2D.prolongMixedEvolution` (`Eq. (2.8)` / `(2.10)`). -/
def nlgkProlongT (V : PointVectorField2D) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  V.prolongMixedEvolution 0 1 u p.1 p.2

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkProlongT`. -/
lemma nlgkProlongT_def (V : PointVectorField2D) (u : ℝ × ℝ → ℝ) :
    nlgkProlongT V u = fun p ↦ V.prolongMixedEvolution 0 1 u p.1 p.2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkProlongT`. -/
@[simp, grind =] lemma nlgkProlongT_apply (V : PointVectorField2D) (u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    nlgkProlongT V u p = V.prolongMixedEvolution 0 1 u p.1 p.2 :=
  rfl

/-- Pure spatial `k`-th prolongation coefficient $\eta^{x \cdots x}$ along `u` at `p`, wrapping
`PointVectorField2D.prolongSpatialIter` (`Eq. (2.8)` / `(2.10)`). -/
def nlgkProlongX (k : ℕ) (V : PointVectorField2D) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  V.prolongSpatialIter k u p.1 p.2

/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkProlongX`. -/
lemma nlgkProlongX_def (k : ℕ) (V : PointVectorField2D) (u : ℝ × ℝ → ℝ) :
    nlgkProlongX k V u = fun p ↦ V.prolongSpatialIter k u p.1 p.2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkProlongX`. -/
@[simp, grind =] lemma nlgkProlongX_apply (k : ℕ) (V : PointVectorField2D) (u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    nlgkProlongX k V u p = V.prolongSpatialIter k u p.1 p.2 :=
  rfl

/-- Base case `nlgkProlongX 0` recovers `V.phi (p.1, p.2, u p)`. -/
lemma nlgkProlongX_zero (V : PointVectorField2D) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nlgkProlongX 0 V u p = V.phi (p.1, p.2, u p) :=
  V.prolongSpatialIter_zero u p.1 p.2

/-- Section-level fifth-order NLGK prolongation formula
$\eta^t + (a + \lambda u - \alpha u^2)\eta^x + (\lambda - 2\alpha u) u_x \eta
+ \mu \eta^{xxx} + \beta \eta^{xxxxx}$ (`Eq. (2.3)` / `Eq. (2.4)`). -/
def prolong5Nlgk (V : PointVectorField2D) (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  nlgkProlongT V u p + (a + lam * u p - al * u p ^ 2) * nlgkProlongX 1 V u p +
    (lam - 2 * al * u p) * dxIter 1 u p * V.phi (p.1, p.2, u p) +
    mu * nlgkProlongX 3 V u p + be * nlgkProlongX 5 V u p

/-- Definitional formula for `Papers.arxiv_2104_01427.prolong5Nlgk`. -/
lemma prolong5Nlgk_def (V : PointVectorField2D) (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) :
    prolong5Nlgk V a lam al mu be u = fun p ↦
      nlgkProlongT V u p + (a + lam * u p - al * u p ^ 2) * nlgkProlongX 1 V u p +
        (lam - 2 * al * u p) * dxIter 1 u p * V.phi (p.1, p.2, u p) +
        mu * nlgkProlongX 3 V u p + be * nlgkProlongX 5 V u p :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2104_01427.prolong5Nlgk`. -/
@[simp, grind =] lemma prolong5Nlgk_apply (V : PointVectorField2D) (a lam al mu be : ℝ)
    (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    prolong5Nlgk V a lam al mu be u p =
      nlgkProlongT V u p + (a + lam * u p - al * u p ^ 2) * nlgkProlongX 1 V u p +
        (lam - 2 * al * u p) * dxIter 1 u p * V.phi (p.1, p.2, u p) +
        mu * nlgkProlongX 3 V u p + be * nlgkProlongX 5 V u p :=
  rfl

/-- Explicit expansion of `V.prolong5EvolutionAction (nlgkJetResidual a lam al mu be) j` on
`Jet5Pt2D`. -/
theorem prolong5EvolutionAction_nlgkJetResidual_eq (V : PointVectorField2D)
    (a lam al mu be : ℝ) (j : Jet5Pt2D) :
    V.prolong5EvolutionAction (nlgkJetResidual a lam al mu be) j =
      V.prolongT (j5ToJ1 j) +
        (a + lam * (j5ToJ1 j).1.2.2 - al * (j5ToJ1 j).1.2.2 ^ 2) * V.prolongX (j5ToJ1 j) +
        (lam - 2 * al * (j5ToJ1 j).1.2.2) * (j5ToJ1 j).2.1 * V.phi (j5ToJ1 j).1 +
        mu * V.prolongXXX j.1.1 + be * V.prolongXXXXX j := by
  have hfun : nlgkJetResidual a lam al mu be = fun x : Jet5Pt2D ↦
      x.1.1.1.2.1.2 + a * x.1.1.1.2.1.1 + lam * x.1.1.1.1.2.2 * x.1.1.1.2.1.1 -
        al * x.1.1.1.1.2.2 ^ 2 * x.1.1.1.2.1.1 + mu * x.1.1.2.1 + be * x.2.1 := by
    ext x; simp [nlgkJetResidual_apply, j5ToJ1_fst, j5ToJ1_snd]
  have hu := (hasFDerivAt_fst (𝕜 := ℝ) (p := j)).fst.fst.fst.snd.snd
  have hux := (hasFDerivAt_fst (𝕜 := ℝ) (p := j)).fst.fst.snd.fst.fst
  have hut := (hasFDerivAt_fst (𝕜 := ℝ) (p := j)).fst.fst.snd.fst.snd
  have huxxx := (hasFDerivAt_fst (𝕜 := ℝ) (p := j)).fst.snd.fst
  have huxxxxx := (hasFDerivAt_snd (𝕜 := ℝ) (p := j)).fst
  have hF : HasFDerivAt (fun x : Jet5Pt2D ↦
      x.1.1.1.2.1.2 + a * x.1.1.1.2.1.1 + lam * x.1.1.1.1.2.2 * x.1.1.1.2.1.1 -
        al * x.1.1.1.1.2.2 ^ 2 * x.1.1.1.2.1.1 + mu * x.1.1.2.1 + be * x.2.1) _ j :=
    ((((hut.add (hux.const_mul a)).add ((hu.const_mul lam).mul hux)).sub
      (((hu.pow 2).const_mul al).mul hux)).add (huxxx.const_mul mu)).add
      (huxxxxx.const_mul be)
  rw [PointVectorField2D.prolong5EvolutionAction_def, hfun, hF.fderiv]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, smul_eq_mul,
    j5ToJ1_fst, j5ToJ1_snd]
  ring

/-- `nlgkProlongT V u (x, t)` agrees with `V.prolongT (jet1Ext2D u x t)` for `C^1` `V` and
`C^2` `u`. -/
theorem nlgkProlongT_eq_prolongT {V : PointVectorField2D} {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hxi : ContDiffAt ℝ 1 V.xi (x, t, u (x, t)))
    (heta : ContDiffAt ℝ 1 V.eta (x, t, u (x, t)))
    (hphi : ContDiffAt ℝ 1 V.phi (x, t, u (x, t)))
    (hu : ContDiffAt ℝ 2 u (x, t)) :
    nlgkProlongT V u (x, t) = V.prolongT (jet1Ext2D u x t) := by
  have hdu := hu.differentiableAt two_ne_zero
  rw [nlgkProlongT_apply, PointVectorField2D.prolongMixedEvolution_succ_right (k := 0) (m := 0)
      hxi heta hphi hu,
    show (fun s ↦ V.prolongMixedEvolution 0 0 u x s) = fun s ↦ V.phi (x, s, u (x, s)) from
      funext fun s ↦ V.prolongMixedEvolution_zero_zero u x s,
    (hasDerivAt_comp_jetBaseT hdu (hphi.differentiableAt one_ne_zero)).deriv,
    (hasDerivAt_comp_jetBaseT hdu (hxi.differentiableAt one_ne_zero)).deriv,
    (hasDerivAt_comp_jetBaseT hdu (heta.differentiableAt one_ne_zero)).deriv,
    PointVectorField2D.prolongT_def]
  simp

section JetExtensionBridges

private lemma contDiffAt_fderiv_comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {n : ℕ∞ω} {H : E → ℝ} {proj v : E' → E}
    {q : E'} (hH : ContDiffAt ℝ (n + 1) H (proj q)) (hproj : ContDiff ℝ ⊤ proj)
    (hv : ContDiff ℝ ⊤ v) : ContDiffAt ℝ n (fun x ↦ fderiv ℝ H (proj x) (v x)) q :=
  ((hH.fderiv_right le_rfl).comp q (hproj.contDiffAt.of_le le_top)).clm_apply
    (hv.contDiffAt.of_le le_top)

private lemma cd_dbX {n : ℕ∞ω} {f : ℝ × ℝ × ℝ → ℝ} {q1 : Jet1Pt2D}
    (hf : ContDiffAt ℝ (n + 1) f q1.1) : ContDiffAt ℝ n (totalDerivBaseX f) q1 := by
  rw [show totalDerivBaseX f = fun q : Jet1Pt2D ↦ fderiv ℝ f q.1 ((1 : ℝ), (0 : ℝ), q.2.1) from
    funext (totalDerivBaseX_def f)]
  exact contDiffAt_fderiv_comp hf contDiff_fst
    ((contDiff_const.prodMk (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd))))

private lemma cd_j1X {n : ℕ∞ω} {G : Jet1Pt2D → ℝ} {q2 : Jet2Pt2D}
    (hG : ContDiffAt ℝ (n + 1) G (j2ToJ1 q2)) : ContDiffAt ℝ n (totalDerivJ1X G) q2 := by
  have hj : ContDiff ℝ ⊤ j2ToJ1 := by
    rw [show j2ToJ1 = fun q : Jet2Pt2D ↦ (q.1, q.2.1) from funext j2ToJ1_def]
    exact contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hv : ContDiff ℝ ⊤
      (fun q : Jet2Pt2D ↦ (((1 : ℝ), (0 : ℝ), q.2.1.1), (q.2.2.1, q.2.2.2.1))) :=
    (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)))).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
  rw [show totalDerivJ1X G = fun q : Jet2Pt2D ↦
      fderiv ℝ G (j2ToJ1 q) (((1 : ℝ), (0 : ℝ), q.2.1.1), (q.2.2.1, q.2.2.2.1)) from
    funext fun q ↦ by rw [totalDerivJ1X_def, j2ToJ1_def]]
  exact contDiffAt_fderiv_comp hG hj hv

private lemma cd_j2X {n : ℕ∞ω} {H : Jet2Pt2D → ℝ} {q3 : Jet3Pt2D}
    (hH : ContDiffAt ℝ (n + 1) H q3.1) : ContDiffAt ℝ n (totalDerivJ2X H) q3 := by
  have hv : ContDiff ℝ ⊤ (fun q : Jet3Pt2D ↦
      (((1 : ℝ), (0 : ℝ), q.1.2.1.1), (q.1.2.2.1, q.1.2.2.2.1),
        (q.2.1, q.2.2.1, q.2.2.2.1))) :=
    (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_fst.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))))).prodMk
      (((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).prodMk
        (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp
          (contDiff_snd.comp contDiff_fst))))).prodMk
        ((contDiff_fst.comp contDiff_snd).prodMk
          ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
            (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))))
  rw [show totalDerivJ2X H = fun q : Jet3Pt2D ↦
      fderiv ℝ H q.1 (((1 : ℝ), (0 : ℝ), q.1.2.1.1), (q.1.2.2.1, q.1.2.2.2.1),
        (q.2.1, q.2.2.1, q.2.2.2.1)) from funext (totalDerivJ2X_def H)]
  exact contDiffAt_fderiv_comp hH contDiff_fst hv

private lemma cd_j3X {n : ℕ∞ω} {H : Jet3Pt2D → ℝ} {q4 : Jet4Pt2D}
    (hH : ContDiffAt ℝ (n + 1) H q4.1) : ContDiffAt ℝ n (totalDerivJ3X H) q4 := by
  have hv1 : ContDiff ℝ ⊤ (fun q : Jet4Pt2D ↦ (((1 : ℝ), (0 : ℝ), q.1.1.2.1.1),
      (q.1.1.2.2.1, q.1.1.2.2.2.1), (q.1.2.1, q.1.2.2.1, q.1.2.2.2.1))) :=
    (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_fst.comp (contDiff_fst.comp (contDiff_snd.comp
        (contDiff_fst.comp contDiff_fst)))))).prodMk
      (((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp
        (contDiff_fst.comp contDiff_fst)))).prodMk
        (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp
          (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))))).prodMk
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
          ((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))).prodMk
            (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp
              (contDiff_snd.comp contDiff_fst)))))))
  have hv2 : ContDiff ℝ ⊤ (fun q : Jet4Pt2D ↦ (q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1)) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        ((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).prodMk
          (contDiff_fst.comp (contDiff_snd.comp
            (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))))
  rw [show totalDerivJ3X H = fun q : Jet4Pt2D ↦ fderiv ℝ H q.1
    ((((1 : ℝ), (0 : ℝ), q.1.1.2.1.1), (q.1.1.2.2.1, q.1.1.2.2.2.1),
      (q.1.2.1, q.1.2.2.1, q.1.2.2.2.1)), (q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1)) from
    funext (totalDerivJ3X_def H)]
  exact contDiffAt_fderiv_comp hH contDiff_fst (hv1.prodMk hv2)

private lemma cd_prolongX {n : ℕ} {V : PointVectorField2D} {q1 : Jet1Pt2D}
    (h1 : ContDiffAt ℝ (n + 1 : ℕ) V.xi q1.1) (h2 : ContDiffAt ℝ (n + 1 : ℕ) V.eta q1.1)
    (h3 : ContDiffAt ℝ (n + 1 : ℕ) V.phi q1.1) : ContDiffAt ℝ n V.prolongX q1 := by
  rw [show V.prolongX = fun q ↦ totalDerivBaseX V.phi q - q.2.1 * totalDerivBaseX V.xi q -
      q.2.2 * totalDerivBaseX V.eta q from funext (PointVectorField2D.prolongX_def V)]
  exact ((cd_dbX (by exact_mod_cast h3)).sub
    (contDiffAt_snd.fst.mul (cd_dbX (by exact_mod_cast h1)))).sub
    (contDiffAt_snd.snd.mul (cd_dbX (by exact_mod_cast h2)))

private lemma cd_prolongXX {n : ℕ} {V : PointVectorField2D} {q2 : Jet2Pt2D}
    (h1 : ContDiffAt ℝ (n + 2 : ℕ) V.xi q2.1) (h2 : ContDiffAt ℝ (n + 2 : ℕ) V.eta q2.1)
    (h3 : ContDiffAt ℝ (n + 2 : ℕ) V.phi q2.1) : ContDiffAt ℝ n V.prolongXX q2 := by
  have hj : ContDiffAt ℝ n j2ToJ1 q2 := by
    rw [show j2ToJ1 = fun q : Jet2Pt2D ↦ (q.1, q.2.1) from funext j2ToJ1_def]
    exact (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt.of_le le_top
  have h1s : ContDiffAt ℝ ((n + 1) + 1 : ℕ) V.xi (j2ToJ1 q2).1 := by
    rw [j2ToJ1_fst]; exact h1.of_le (by exact_mod_cast (by omega : (n + 1) + 1 ≤ n + 2))
  have h2s : ContDiffAt ℝ ((n + 1) + 1 : ℕ) V.eta (j2ToJ1 q2).1 := by
    rw [j2ToJ1_fst]; exact h2.of_le (by exact_mod_cast (by omega : (n + 1) + 1 ≤ n + 2))
  have h3s : ContDiffAt ℝ ((n + 1) + 1 : ℕ) V.phi (j2ToJ1 q2).1 := by
    rw [j2ToJ1_fst]; exact h3.of_le (by exact_mod_cast (by omega : (n + 1) + 1 ≤ n + 2))
  have hpX := cd_prolongX (n := n + 1) (q1 := j2ToJ1 q2) h1s h2s h3s
  have h1' : ContDiffAt ℝ ((n : ℕ∞ω) + 1) V.xi (j2ToJ1 q2).1 := by
    rw [j2ToJ1_fst]; exact h1.of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 2))
  have h2' : ContDiffAt ℝ ((n : ℕ∞ω) + 1) V.eta (j2ToJ1 q2).1 := by
    rw [j2ToJ1_fst]; exact h2.of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 2))
  rw [show V.prolongXX = fun q ↦ totalDerivJ1X V.prolongX q -
      q.2.2.1 * totalDerivBaseX V.xi (j2ToJ1 q) -
      q.2.2.2.1 * totalDerivBaseX V.eta (j2ToJ1 q) from
    funext (PointVectorField2D.prolongXX_def V)]
  exact ((cd_j1X (by exact_mod_cast hpX)).sub
    (contDiffAt_snd.snd.fst.mul ((cd_dbX h1').fun_comp q2 hj))).sub
    (contDiffAt_snd.snd.snd.fst.mul ((cd_dbX h2').fun_comp q2 hj))

private lemma cd_prolongXXX {n : ℕ} {V : PointVectorField2D} {q3 : Jet3Pt2D}
    (h1 : ContDiffAt ℝ (n + 3 : ℕ) V.xi q3.1.1) (h2 : ContDiffAt ℝ (n + 3 : ℕ) V.eta q3.1.1)
    (h3 : ContDiffAt ℝ (n + 3 : ℕ) V.phi q3.1.1) : ContDiffAt ℝ n V.prolongXXX q3 := by
  have hj : ContDiffAt ℝ n (fun q : Jet3Pt2D ↦ j2ToJ1 q.1) q3 := by
    rw [show (fun q : Jet3Pt2D ↦ j2ToJ1 q.1) = fun q ↦ (q.1.1, q.1.2.1) from
      funext fun q ↦ j2ToJ1_def q.1]
    exact ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).contDiffAt.of_le le_top
  have hp2 := cd_prolongXX (n := n + 1) (q2 := q3.1)
    (h1.of_le (by exact_mod_cast (by omega : (n + 1) + 2 ≤ n + 3)))
    (h2.of_le (by exact_mod_cast (by omega : (n + 1) + 2 ≤ n + 3)))
    (h3.of_le (by exact_mod_cast (by omega : (n + 1) + 2 ≤ n + 3)))
  have h1' : ContDiffAt ℝ ((n : ℕ∞ω) + 1) V.xi (j2ToJ1 q3.1).1 := by
    rw [j2ToJ1_fst]; exact h1.of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 3))
  have h2' : ContDiffAt ℝ ((n : ℕ∞ω) + 1) V.eta (j2ToJ1 q3.1).1 := by
    rw [j2ToJ1_fst]; exact h2.of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 3))
  rw [show V.prolongXXX = fun q ↦ totalDerivJ2X V.prolongXX q -
      q.2.1 * totalDerivBaseX V.xi (j2ToJ1 q.1) -
      q.2.2.1 * totalDerivBaseX V.eta (j2ToJ1 q.1) from
    funext (PointVectorField2D.prolongXXX_def V)]
  exact ((cd_j2X (by exact_mod_cast hp2)).sub
    (contDiffAt_snd.fst.mul ((cd_dbX h1').fun_comp q3 hj))).sub
    (contDiffAt_snd.snd.fst.mul ((cd_dbX h2').fun_comp q3 hj))

private lemma diffAt_prolongXXXX {V : PointVectorField2D} {q4 : Jet4Pt2D}
    (h1 : ContDiffAt ℝ 5 V.xi q4.1.1.1) (h2 : ContDiffAt ℝ 5 V.eta q4.1.1.1)
    (h3 : ContDiffAt ℝ 5 V.phi q4.1.1.1) : DifferentiableAt ℝ V.prolongXXXX q4 := by
  have hj : ContDiffAt ℝ 1 (fun q : Jet4Pt2D ↦ j2ToJ1 q.1.1) q4 := by
    rw [show (fun q : Jet4Pt2D ↦ j2ToJ1 q.1.1) = fun q ↦ (q.1.1.1, q.1.1.2.1) from
      funext fun q ↦ j2ToJ1_def q.1.1]
    exact ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))).contDiffAt.of_le
      le_top
  have hp3 : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) V.prolongXXX q4.1 := by
    have h := cd_prolongXXX (n := 2) (q3 := q4.1) h1 h2 h3
    exact_mod_cast h
  have h1' : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) V.xi (j2ToJ1 q4.1.1).1 := by
    rw [j2ToJ1_fst]; exact h1.of_le (by norm_num)
  have h2' : ContDiffAt ℝ ((1 : ℕ∞ω) + 1) V.eta (j2ToJ1 q4.1.1).1 := by
    rw [j2ToJ1_fst]; exact h2.of_le (by norm_num)
  rw [show V.prolongXXXX = fun q ↦ totalDerivJ3X V.prolongXXX q -
      q.2.1 * totalDerivBaseX V.xi (j2ToJ1 q.1.1) -
      q.2.2.1 * totalDerivBaseX V.eta (j2ToJ1 q.1.1) from
    funext (PointVectorField2D.prolongXXXX_def V)]
  exact (((cd_j3X (n := 1) hp3).differentiableAt one_ne_zero).fun_sub
    (differentiableAt_snd.fst.fun_mul
      (((cd_dbX h1').fun_comp q4 hj).differentiableAt one_ne_zero))).fun_sub
    (differentiableAt_snd.snd.fst.fun_mul
      (((cd_dbX h2').fun_comp q4 hj).differentiableAt one_ne_zero))

private lemma hasDerivAt_partialXT_x {i j : ℕ} {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ (i + j + 1 : ℕ) u (x, t)) :
    HasDerivAt (fun y ↦ partialXT i j u y t) (partialXT (i + 1) j u x t) x := by
  have hcd : ContDiffAt ℝ 1 (fun y ↦ partialXT i j u y t) x :=
    (contDiffAt_partialXT (n := 1) (i := i) (j := j)
      (hu.of_le (by exact_mod_cast (by omega : 1 + i + j ≤ i + j + 1)))).fun_comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  have hd := (hcd.differentiableAt one_ne_zero).hasDerivAt
  rwa [← partialXT_succ_left] at hd

private lemma ev_u_cd {k : ℕ} {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ (k : ℕ) u (x, t)) : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (k : ℕ) u (y, t) :=
  (continuousAt_id.prodMk continuousAt_const).tendsto.eventually (hu.eventually (by simp))

private lemma hasDerivAt_jet1Ext2D_x {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 2 u (x, t)) :
    HasDerivAt (fun y ↦ jet1Ext2D u y t)
      (((1 : ℝ), (0 : ℝ), (jet2Ext2D u x t).2.1.1),
        ((jet2Ext2D u x t).2.2.1, (jet2Ext2D u x t).2.2.2.1)) x := by
  have h0 := hasDerivAt_partialXT_x (i := 0) (j := 0) (hu.of_le (by norm_num))
  have h1 := hasDerivAt_partialXT_x (i := 1) (j := 0) (hu.of_le (by norm_num))
  have h2 := hasDerivAt_partialXT_x (i := 0) (j := 1) (hu.of_le (by norm_num))
  have hev : (fun y ↦ jet1Ext2D u y t) =
      fun y ↦ ((y, t, partialXT 0 0 u y t), (partialXT 1 0 u y t, partialXT 0 1 u y t)) :=
    funext fun y ↦ by rw [jet1Ext2D_def, partialXT_zero_zero, partialXT_one_zero,
      partialXT_zero_one]
  rw [hev]
  have hxt : partialXT 1 1 u x t = (jet2Ext2D u x t).2.2.2.1 := by
    rw [jet2Ext2D_snd_snd_snd_fst]
    have hd := deriv_partialXT_t (i := 1) (j := 0) (hu.of_le (by norm_num))
    simp_rw [partialXT_one_zero] at hd
    exact hd.symm
  have hxx : partialXT 2 0 u x t = (jet2Ext2D u x t).2.2.1 := by
    rw [jet2Ext2D_snd_snd_fst, partialXT_def]
    simp only [iteratedDeriv_zero, iteratedDeriv_succ]
  have hd := ((hasDerivAt_id x).prodMk ((hasDerivAt_const x t).prodMk h0)).prodMk (h1.prodMk h2)
  refine hd.congr_deriv ?_
  rw [hxx, hxt, jet2Ext2D_snd_fst]
  simp only [Nat.zero_add, partialXT_one_zero]

private lemma hasDerivAt_jet2Ext2D_x {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 3 u (x, t)) :
    HasDerivAt (fun y ↦ jet2Ext2D u y t)
      (((1 : ℝ), (0 : ℝ), (jet3Ext2D u x t).1.2.1.1),
        ((jet3Ext2D u x t).1.2.2.1, (jet3Ext2D u x t).1.2.2.2.1),
        ((jet3Ext2D u x t).2.1, (jet3Ext2D u x t).2.2.1, (jet3Ext2D u x t).2.2.2.1)) x := by
  have hev : (fun y ↦ jet2Ext2D u y t) =ᶠ[𝓝 x] fun y ↦
      ((y, t, partialXT 0 0 u y t), (partialXT 1 0 u y t, partialXT 0 1 u y t),
        (partialXT 2 0 u y t, partialXT 1 1 u y t, partialXT 0 2 u y t)) := by
    filter_upwards [ev_u_cd (hu.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))] with y hy
    have hxt := deriv_partialXT_t (i := 1) (j := 0) hy
    simp_rw [partialXT_one_zero] at hxt
    rw [jet2Ext2D_def, partialXT_zero_zero, partialXT_one_zero, partialXT_zero_one, hxt]
    simp [partialXT_def, iteratedDeriv_succ]
  have h20 := hasDerivAt_partialXT_x (i := 2) (j := 0) (hu.of_le (by norm_num))
  have h11 := hasDerivAt_partialXT_x (i := 1) (j := 1) (hu.of_le (by norm_num))
  have h02 := hasDerivAt_partialXT_x (i := 0) (j := 2) (hu.of_le (by norm_num))
  have hd := ((hasDerivAt_id x).prodMk ((hasDerivAt_const x t).prodMk
    (hasDerivAt_partialXT_x (i := 0) (j := 0) (hu.of_le (by norm_num))))).prodMk
    (((hasDerivAt_partialXT_x (i := 1) (j := 0) (hu.of_le (by norm_num))).prodMk
      (hasDerivAt_partialXT_x (i := 0) (j := 1) (hu.of_le (by norm_num)))).prodMk
      (h20.prodMk (h11.prodMk h02)))
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  have hxt0 := deriv_partialXT_t (i := 1) (j := 0) (hu.of_le (by norm_num))
  simp_rw [partialXT_one_zero] at hxt0
  rw [jet3Ext2D_def, jet2Ext2D_def]
  simp only [Nat.zero_add, partialXT_def, iteratedDeriv_zero, iteratedDeriv_succ] at hxt0 ⊢
  rw [hxt0]

private lemma hasDerivAt_jet3Ext2D_x {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 4 u (x, t)) :
    HasDerivAt (fun y ↦ jet3Ext2D u y t)
      ((((1 : ℝ), (0 : ℝ), (jet4Ext2D u x t).1.1.2.1.1),
        ((jet4Ext2D u x t).1.1.2.2.1, (jet4Ext2D u x t).1.1.2.2.2.1),
        ((jet4Ext2D u x t).1.2.1, (jet4Ext2D u x t).1.2.2.1, (jet4Ext2D u x t).1.2.2.2.1)),
        ((jet4Ext2D u x t).2.1, (jet4Ext2D u x t).2.2.1, (jet4Ext2D u x t).2.2.2.1,
          (jet4Ext2D u x t).2.2.2.2.1)) x := by
  have hev : (fun y ↦ jet3Ext2D u y t) = fun y ↦
      (jet2Ext2D u y t, (partialXT 3 0 u y t, partialXT 2 1 u y t,
        partialXT 1 2 u y t, partialXT 0 3 u y t)) :=
    funext fun y ↦ jet3Ext2D_def u y t
  rw [hev]
  have h2 := hasDerivAt_jet2Ext2D_x (hu.of_le (by norm_num))
  have h30 := hasDerivAt_partialXT_x (i := 3) (j := 0) (hu.of_le (by norm_num))
  have h21 := hasDerivAt_partialXT_x (i := 2) (j := 1) (hu.of_le (by norm_num))
  have h12 := hasDerivAt_partialXT_x (i := 1) (j := 2) (hu.of_le (by norm_num))
  have h03 := hasDerivAt_partialXT_x (i := 0) (j := 3) (hu.of_le (by norm_num))
  refine (h2.prodMk (h30.prodMk (h21.prodMk (h12.prodMk h03)))).congr_deriv ?_
  rw [jet4Ext2D_def, jet3Ext2D_def]

private lemma hasDerivAt_jet4Ext2D_x {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hu : ContDiffAt ℝ 5 u (x, t)) :
    HasDerivAt (fun y ↦ jet4Ext2D u y t)
      (((((1 : ℝ), (0 : ℝ), (jet5Ext2D u x t).1.1.1.2.1.1),
        ((jet5Ext2D u x t).1.1.1.2.2.1, (jet5Ext2D u x t).1.1.1.2.2.2.1),
        ((jet5Ext2D u x t).1.1.2.1, (jet5Ext2D u x t).1.1.2.2.1,
          (jet5Ext2D u x t).1.1.2.2.2.1)),
        ((jet5Ext2D u x t).1.2.1, (jet5Ext2D u x t).1.2.2.1, (jet5Ext2D u x t).1.2.2.2.1,
          (jet5Ext2D u x t).1.2.2.2.2.1)),
        ((jet5Ext2D u x t).2.1, (jet5Ext2D u x t).2.2.1, (jet5Ext2D u x t).2.2.2.1,
          (jet5Ext2D u x t).2.2.2.2.1, (jet5Ext2D u x t).2.2.2.2.2.1)) x := by
  have hev : (fun y ↦ jet4Ext2D u y t) = fun y ↦
      (jet3Ext2D u y t, (partialXT 4 0 u y t, partialXT 3 1 u y t,
        partialXT 2 2 u y t, partialXT 1 3 u y t, partialXT 0 4 u y t)) :=
    funext fun y ↦ jet4Ext2D_def u y t
  rw [hev]
  have h3 := hasDerivAt_jet3Ext2D_x (hu.of_le (by norm_num))
  have h40 := hasDerivAt_partialXT_x (i := 4) (j := 0) (hu.of_le (by norm_num))
  have h31 := hasDerivAt_partialXT_x (i := 3) (j := 1) (hu.of_le (by norm_num))
  have h22 := hasDerivAt_partialXT_x (i := 2) (j := 2) (hu.of_le (by norm_num))
  have h13 := hasDerivAt_partialXT_x (i := 1) (j := 3) (hu.of_le (by norm_num))
  have h04 := hasDerivAt_partialXT_x (i := 0) (j := 4) (hu.of_le (by norm_num))
  refine (h3.prodMk (h40.prodMk (h31.prodMk (h22.prodMk (h13.prodMk h04))))).congr_deriv ?_
  rw [jet5Ext2D_def, jet4Ext2D_def]

private lemma ev_vf_cd {k : ℕ} {V : PointVectorField2D} {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hxi : ContDiffAt ℝ (k : ℕ) V.xi (x, t, u (x, t)))
    (heta : ContDiffAt ℝ (k : ℕ) V.eta (x, t, u (x, t)))
    (hphi : ContDiffAt ℝ (k : ℕ) V.phi (x, t, u (x, t)))
    (hu : ContDiffAt ℝ (k + 1 : ℕ) u (x, t)) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (k : ℕ) V.xi (y, t, u (y, t)) ∧
      ContDiffAt ℝ (k : ℕ) V.eta (y, t, u (y, t)) ∧
      ContDiffAt ℝ (k : ℕ) V.phi (y, t, u (y, t)) ∧
      ContDiffAt ℝ (k + 1 : ℕ) u (y, t) := by
  have hc : ContinuousAt (fun y : ℝ ↦ (y, t, u (y, t))) x :=
    continuousAt_id.prodMk (continuousAt_const.prodMk
      ((hu.continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl)))
  exact (hc.tendsto.eventually ((hxi.eventually (by simp)).and
    ((heta.eventually (by simp)).and (hphi.eventually (by simp))))).and (ev_u_cd hu)
    |>.mono fun _ ⟨⟨a, b, c⟩, d⟩ ↦ ⟨a, b, c, d⟩

private lemma deriv_vf_x {V : PointVectorField2D} {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hxi : ContDiffAt ℝ 1 V.xi (x, t, u (x, t)))
    (heta : ContDiffAt ℝ 1 V.eta (x, t, u (x, t)))
    (hu : ContDiffAt ℝ 2 u (x, t)) :
    deriv (fun y ↦ V.xi (y, t, u (y, t))) x = totalDerivBaseX V.xi (jet1Ext2D u x t) ∧
    deriv (fun y ↦ V.eta (y, t, u (y, t))) x = totalDerivBaseX V.eta (jet1Ext2D u x t) :=
  ⟨(hasDerivAt_comp_jetBaseX (hu.differentiableAt two_ne_zero)
      (hxi.differentiableAt one_ne_zero)).deriv,
   (hasDerivAt_comp_jetBaseX (hu.differentiableAt two_ne_zero)
      (heta.differentiableAt one_ne_zero)).deriv⟩

/-- `prolongSpatialIter 2` agrees with `prolongXX (jet2Ext2D u x t)`. -/
theorem prolongSpatialIter_two_eq_prolongXX {V : PointVectorField2D} {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hxi : ContDiffAt ℝ 2 V.xi (x, t, u (x, t)))
    (heta : ContDiffAt ℝ 2 V.eta (x, t, u (x, t)))
    (hphi : ContDiffAt ℝ 2 V.phi (x, t, u (x, t)))
    (hu : ContDiffAt ℝ 3 u (x, t)) :
    V.prolongSpatialIter 2 u x t = V.prolongXX (jet2Ext2D u x t) := by
  have hev : (fun y ↦ V.prolongSpatialIter 1 u y t) =ᶠ[𝓝 x]
      fun y ↦ V.prolongX (jet1Ext2D u y t) := by
    filter_upwards [ev_vf_cd (k := 1) (hxi.of_le (by norm_num)) (heta.of_le (by norm_num))
      (hphi.of_le (by norm_num)) (hu.of_le (by norm_num))] with y ⟨h1, h2, h3, h4⟩
    exact V.prolongSpatialIter_one h1 h2 h3 h4
  have h1_j1 : ContDiffAt ℝ ((1 + 1 : ℕ)) V.xi (jet1Ext2D u x t).1 := by
    rw [jet1Ext2D_fst]; exact hxi
  have h2_j1 : ContDiffAt ℝ ((1 + 1 : ℕ)) V.eta (jet1Ext2D u x t).1 := by
    rw [jet1Ext2D_fst]; exact heta
  have h3_j1 : ContDiffAt ℝ ((1 + 1 : ℕ)) V.phi (jet1Ext2D u x t).1 := by
    rw [jet1Ext2D_fst]; exact hphi
  have hd : deriv (fun y ↦ V.prolongSpatialIter 1 u y t) x =
      totalDerivJ1X V.prolongX (jet2Ext2D u x t) := by
    rw [hev.deriv_eq]
    have hp := (((cd_prolongX (n := 1) (q1 := jet1Ext2D u x t)
      h1_j1 h2_j1 h3_j1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_jet1Ext2D_x (hu.of_le (by norm_num)))).deriv
    dsimp only [Function.comp_def] at hp
    rw [← j2ToJ1_jet2Ext2D] at hp
    rw [hp, totalDerivJ1X_def, j2ToJ1_def]
  obtain ⟨hx1, he1⟩ := deriv_vf_x (hxi.of_le (by norm_num)) (heta.of_le (by norm_num))
    (hu.of_le (by norm_num))
  have hxt := deriv_partialXT_t (i := 1) (j := 0) (hu.of_le (by norm_num))
  simp_rw [partialXT_one_zero] at hxt
  rw [V.prolongSpatialIter_succ hxi heta hphi hu, hd, hx1, he1,
    PointVectorField2D.prolongXX_def]
  simp only [j2ToJ1_jet2Ext2D, jet2Ext2D_snd_snd_fst, jet2Ext2D_snd_snd_snd_fst, partialXT_def,
    iteratedDeriv_zero, iteratedDeriv_succ] at hxt ⊢
  rw [hxt]

/-- `prolongSpatialIter 3` agrees with `prolongXXX (jet3Ext2D u x t)`. -/
theorem prolongSpatialIter_three_eq_prolongXXX {V : PointVectorField2D} {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hxi : ContDiffAt ℝ 3 V.xi (x, t, u (x, t)))
    (heta : ContDiffAt ℝ 3 V.eta (x, t, u (x, t)))
    (hphi : ContDiffAt ℝ 3 V.phi (x, t, u (x, t)))
    (hu : ContDiffAt ℝ 4 u (x, t)) :
    V.prolongSpatialIter 3 u x t = V.prolongXXX (jet3Ext2D u x t) := by
  have hev : (fun y ↦ V.prolongSpatialIter 2 u y t) =ᶠ[𝓝 x]
      fun y ↦ V.prolongXX (jet2Ext2D u y t) := by
    filter_upwards [ev_vf_cd (k := 2) (hxi.of_le (by norm_num)) (heta.of_le (by norm_num))
      (hphi.of_le (by norm_num)) (hu.of_le (by norm_num))] with y ⟨h1, h2, h3, h4⟩
    exact prolongSpatialIter_two_eq_prolongXX h1 h2 h3 h4
  have h1_j2 : ContDiffAt ℝ ((1 + 2 : ℕ)) V.xi (jet2Ext2D u x t).1 := by
    rw [jet2Ext2D_fst]; exact hxi
  have h2_j2 : ContDiffAt ℝ ((1 + 2 : ℕ)) V.eta (jet2Ext2D u x t).1 := by
    rw [jet2Ext2D_fst]; exact heta
  have h3_j2 : ContDiffAt ℝ ((1 + 2 : ℕ)) V.phi (jet2Ext2D u x t).1 := by
    rw [jet2Ext2D_fst]; exact hphi
  have hd : deriv (fun y ↦ V.prolongSpatialIter 2 u y t) x =
      totalDerivJ2X V.prolongXX (jet3Ext2D u x t) := by
    rw [hev.deriv_eq]
    have hp := (((cd_prolongXX (n := 1) (q2 := jet2Ext2D u x t)
      h1_j2 h2_j2 h3_j2).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_jet2Ext2D_x (hu.of_le (by norm_num)))).deriv
    dsimp only [Function.comp_def] at hp
    rw [← j3ToJ2_jet3Ext2D, j3ToJ2_def] at hp
    rw [hp, totalDerivJ2X_def]
  obtain ⟨hx1, he1⟩ := deriv_vf_x (hxi.of_le (by norm_num)) (heta.of_le (by norm_num))
    (hu.of_le (by norm_num))
  rw [V.prolongSpatialIter_succ hxi heta hphi hu, hd, hx1, he1,
    PointVectorField2D.prolongXXX_def]
  simp [jet3Ext2D_def, j2ToJ1_jet2Ext2D, partialXT_def, iteratedDeriv_succ]

/-- `prolongSpatialIter 4` agrees with `prolongXXXX (jet4Ext2D u x t)`. -/
theorem prolongSpatialIter_four_eq_prolongXXXX {V : PointVectorField2D} {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hxi : ContDiffAt ℝ 4 V.xi (x, t, u (x, t)))
    (heta : ContDiffAt ℝ 4 V.eta (x, t, u (x, t)))
    (hphi : ContDiffAt ℝ 4 V.phi (x, t, u (x, t)))
    (hu : ContDiffAt ℝ 5 u (x, t)) :
    V.prolongSpatialIter 4 u x t = V.prolongXXXX (jet4Ext2D u x t) := by
  have hev : (fun y ↦ V.prolongSpatialIter 3 u y t) =ᶠ[𝓝 x]
      fun y ↦ V.prolongXXX (jet3Ext2D u y t) := by
    filter_upwards [ev_vf_cd (k := 3) (hxi.of_le (by norm_num)) (heta.of_le (by norm_num))
      (hphi.of_le (by norm_num)) (hu.of_le (by norm_num))] with y ⟨h1, h2, h3, h4⟩
    exact prolongSpatialIter_three_eq_prolongXXX h1 h2 h3 h4
  have h1_j3 : ContDiffAt ℝ ((1 + 3 : ℕ)) V.xi (jet3Ext2D u x t).1.1 := by
    rw [jet3Ext2D_def, jet2Ext2D_fst]; exact hxi
  have h2_j3 : ContDiffAt ℝ ((1 + 3 : ℕ)) V.eta (jet3Ext2D u x t).1.1 := by
    rw [jet3Ext2D_def, jet2Ext2D_fst]; exact heta
  have h3_j3 : ContDiffAt ℝ ((1 + 3 : ℕ)) V.phi (jet3Ext2D u x t).1.1 := by
    rw [jet3Ext2D_def, jet2Ext2D_fst]; exact hphi
  have hd : deriv (fun y ↦ V.prolongSpatialIter 3 u y t) x =
      totalDerivJ3X V.prolongXXX (jet4Ext2D u x t) := by
    rw [hev.deriv_eq]
    have hp := (((cd_prolongXXX (n := 1) (q3 := jet3Ext2D u x t)
      h1_j3 h2_j3 h3_j3).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_jet3Ext2D_x (hu.of_le (by norm_num)))).deriv
    dsimp only [Function.comp_def] at hp
    rw [← j4ToJ3_jet4Ext2D, j4ToJ3_def] at hp
    rw [hp, totalDerivJ3X_def]
  obtain ⟨hx1, he1⟩ := deriv_vf_x (hxi.of_le (by norm_num)) (heta.of_le (by norm_num))
    (hu.of_le (by norm_num))
  rw [V.prolongSpatialIter_succ hxi heta hphi hu, hd, hx1, he1,
    PointVectorField2D.prolongXXXX_def]
  simp [jet4Ext2D_def, jet3Ext2D_def, j2ToJ1_jet2Ext2D, partialXT_def, iteratedDeriv_succ]

/-- `prolongSpatialIter 5` agrees with `prolongXXXXX (jet5Ext2D u x t)`. -/
theorem prolongSpatialIter_five_eq_prolongXXXXX {V : PointVectorField2D} {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hxi : ContDiffAt ℝ 5 V.xi (x, t, u (x, t)))
    (heta : ContDiffAt ℝ 5 V.eta (x, t, u (x, t)))
    (hphi : ContDiffAt ℝ 5 V.phi (x, t, u (x, t)))
    (hu : ContDiffAt ℝ 6 u (x, t)) :
    V.prolongSpatialIter 5 u x t = V.prolongXXXXX (jet5Ext2D u x t) := by
  have hev : (fun y ↦ V.prolongSpatialIter 4 u y t) =ᶠ[𝓝 x]
      fun y ↦ V.prolongXXXX (jet4Ext2D u y t) := by
    filter_upwards [ev_vf_cd (k := 4) (hxi.of_le (by norm_num)) (heta.of_le (by norm_num))
      (hphi.of_le (by norm_num)) (hu.of_le (by norm_num))] with y ⟨h1, h2, h3, h4⟩
    exact prolongSpatialIter_four_eq_prolongXXXX h1 h2 h3 h4
  have h1_j4 : ContDiffAt ℝ 5 V.xi (jet4Ext2D u x t).1.1.1 := by
    rw [jet4Ext2D_def, jet3Ext2D_def, jet2Ext2D_fst]; exact hxi
  have h2_j4 : ContDiffAt ℝ 5 V.eta (jet4Ext2D u x t).1.1.1 := by
    rw [jet4Ext2D_def, jet3Ext2D_def, jet2Ext2D_fst]; exact heta
  have h3_j4 : ContDiffAt ℝ 5 V.phi (jet4Ext2D u x t).1.1.1 := by
    rw [jet4Ext2D_def, jet3Ext2D_def, jet2Ext2D_fst]; exact hphi
  have hd : deriv (fun y ↦ V.prolongSpatialIter 4 u y t) x =
      totalDerivJ4X V.prolongXXXX (jet5Ext2D u x t) := by
    rw [hev.deriv_eq]
    have hp := ((diffAt_prolongXXXX h1_j4 h2_j4 h3_j4).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_jet4Ext2D_x (hu.of_le (by norm_num)))).deriv
    dsimp only [Function.comp_def] at hp
    rw [← j5ToJ4_jet5Ext2D, j5ToJ4_def] at hp
    rw [hp, totalDerivJ4X_def]
  obtain ⟨hx1, he1⟩ := deriv_vf_x (hxi.of_le (by norm_num)) (heta.of_le (by norm_num))
    (hu.of_le (by norm_num))
  rw [V.prolongSpatialIter_succ hxi heta hphi hu, hd, hx1, he1,
    PointVectorField2D.prolongXXXXX_def, j5ToJ1_jet5Ext2D]
  simp [jet5Ext2D_def, partialXT_def, iteratedDeriv_succ]

end JetExtensionBridges

/-- Bridge between the fifth-order jet prolongation action `V.prolong5EvolutionAction` on
`nlgkJetResidual a lam al mu be` along `jet5Ext2D u x t` and the explicit section-level NLGK
invariance formula `prolong5Nlgk V a lam al mu be u (x, t)` (`Eq. (2.3)` / `Eq. (2.4)`). -/
theorem prolong5EvolutionAction_nlgkJetResidual_jet5Ext2D_eq {V : PointVectorField2D}
    (a lam al mu be : ℝ) {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hxi : ContDiffAt ℝ 5 V.xi (x, t, u (x, t)))
    (heta : ContDiffAt ℝ 5 V.eta (x, t, u (x, t)))
    (hphi : ContDiffAt ℝ 5 V.phi (x, t, u (x, t)))
    (hu : ContDiffAt ℝ 6 u (x, t)) :
    V.prolong5EvolutionAction (nlgkJetResidual a lam al mu be) (jet5Ext2D u x t) =
      prolong5Nlgk V a lam al mu be u (x, t) := by
  have h11 : (jet5Ext2D u x t).1.1 = jet3Ext2D u x t := by rw [jet5Ext2D_def, jet4Ext2D_def]
  rw [prolong5EvolutionAction_nlgkJetResidual_eq, prolong5Nlgk_apply,
    j5ToJ1_jet5Ext2D, jet1Ext2D_fst, jet1Ext2D_snd_fst, h11,
    ← nlgkProlongT_eq_prolongT (hxi.of_le (by norm_num)) (heta.of_le (by norm_num))
      (hphi.of_le (by norm_num)) (hu.of_le (by norm_num)),
    nlgkProlongX_apply 1, nlgkProlongX_apply 3, nlgkProlongX_apply 5]
  dsimp only
  rw [V.prolongSpatialIter_one (hxi.of_le (by norm_num)) (heta.of_le (by norm_num))
      (hphi.of_le (by norm_num)) (hu.of_le (by norm_num)),
    prolongSpatialIter_three_eq_prolongXXX (hxi.of_le (by norm_num)) (heta.of_le (by norm_num))
      (hphi.of_le (by norm_num)) (hu.of_le (by norm_num)),
    prolongSpatialIter_five_eq_prolongXXXXX hxi heta hphi hu]
  simp only [dxIter_one]

/-- Equivalence between `V.prolong5EvolutionAction (nlgkJetResidual a lam al mu be)
(jet5Ext2D u x t) = 0` and `prolong5Nlgk V a lam al mu be u (x, t) = 0`. -/
theorem prolong5EvolutionAction_nlgkJetResidual_jet5Ext2D_eq_zero_iff {V : PointVectorField2D}
    (a lam al mu be : ℝ) {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hxi : ContDiffAt ℝ 5 V.xi (x, t, u (x, t)))
    (heta : ContDiffAt ℝ 5 V.eta (x, t, u (x, t)))
    (hphi : ContDiffAt ℝ 5 V.phi (x, t, u (x, t)))
    (hu : ContDiffAt ℝ 6 u (x, t)) :
    V.prolong5EvolutionAction (nlgkJetResidual a lam al mu be) (jet5Ext2D u x t) = 0 ↔
      prolong5Nlgk V a lam al mu be u (x, t) = 0 := by
  rw [prolong5EvolutionAction_nlgkJetResidual_jet5Ext2D_eq a lam al mu be hxi heta hphi hu]

/-- Any NLGK jet symmetry `V` satisfies `V.prolong5EvolutionAction (nlgkJetResidual ...)
(jet5Ext2D u x t) = 0` at every point `(x, t) ∈ U` of any classical NLGK solution `u` on `U`. -/
theorem prolong5EvolutionAction_nlgkJetResidual_eq_zero_of_isNlgkSolutionOn
    {a lam al mu be : ℝ} {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {V : PointVectorField2D}
    (hV : IsNlgkJetSymmetry a lam al mu be V)
    (hu : IsNlgkSolutionOn a lam al mu be U u) {x t : ℝ} (hxt : (x, t) ∈ U) :
    V.prolong5EvolutionAction (nlgkJetResidual a lam al mu be) (jet5Ext2D u x t) = 0 :=
  (isNlgkJetSymmetry_iff a lam al mu be V).mp hV (jet5Ext2D u x t)
    ((nlgkJetResidual_jet5Ext2D_eq a lam al mu be u x t).trans (hu.2.2 (x, t) hxt))

/-- Any smooth NLGK jet symmetry `V` satisfies `prolong5Nlgk V a lam al mu be u (x, t) = 0` at
every point `(x, t) ∈ U` of a `C^6` classical NLGK solution `u` on `U`. -/
theorem prolong5Nlgk_eq_zero_of_isNlgkSolutionOn
    {a lam al mu be : ℝ} {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {V : PointVectorField2D}
    (hV : IsNlgkJetSymmetry a lam al mu be V)
    (hu : IsNlgkSolutionOn a lam al mu be U u) {x t : ℝ} (hxt : (x, t) ∈ U)
    (hxi : ContDiffAt ℝ 5 V.xi (x, t, u (x, t)))
    (heta : ContDiffAt ℝ 5 V.eta (x, t, u (x, t)))
    (hphi : ContDiffAt ℝ 5 V.phi (x, t, u (x, t)))
    (hu6 : ContDiffAt ℝ 6 u (x, t)) :
    prolong5Nlgk V a lam al mu be u (x, t) = 0 := by
  rw [← prolong5EvolutionAction_nlgkJetResidual_jet5Ext2D_eq a lam al mu be hxi heta hphi hu6]
  exact prolong5EvolutionAction_nlgkJetResidual_eq_zero_of_isNlgkSolutionOn hV hu hxt

/-- Pointwise section-level consequence of `IsNlgkJetSymmetry` along any locally smooth function
`u` whose NLGK PDE residual vanishes at `(x, t)`. -/
theorem prolong5Nlgk_eq_zero_of_isNlgkJetSymmetry
    {a lam al mu be : ℝ} {V : PointVectorField2D}
    (hV : IsNlgkJetSymmetry a lam al mu be V) {u : ℝ × ℝ → ℝ} {x t : ℝ}
    (hxi : ContDiffAt ℝ 5 V.xi (x, t, u (x, t)))
    (heta : ContDiffAt ℝ 5 V.eta (x, t, u (x, t)))
    (hphi : ContDiffAt ℝ 5 V.phi (x, t, u (x, t)))
    (hu : ContDiffAt ℝ 6 u (x, t))
    (hres : nlgkResidual a lam al mu be u (x, t) = 0) :
    prolong5Nlgk V a lam al mu be u (x, t) = 0 := by
  rw [← prolong5EvolutionAction_nlgkJetResidual_jet5Ext2D_eq a lam al mu be hxi heta hphi hu]
  exact (isNlgkJetSymmetry_iff a lam al mu be V).mp hV (jet5Ext2D u x t)
    ((nlgkJetResidual_jet5Ext2D_eq a lam al mu be u x t).trans hres)

end Papers.arxiv_2104_01427

end

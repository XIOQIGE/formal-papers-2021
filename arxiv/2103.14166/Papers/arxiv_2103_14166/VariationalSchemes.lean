module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taeyoung Lee, Molei Tao, Melvin Leok,
   "Variational Symplectic Accelerated Optimization on Lie Groups", arXiv:2103.14166,
   https://arxiv.org/abs/2103.14166. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14166.SO3Integrator
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic

/-!
# Explicit Variational and Splitting Optimization Schemes on `SO(3)`

Formalization of Section V.A.3–4 of Lee, Tao, and Leok (`arXiv:2103.14166v1`, `CDC21.1.tex` lines
584–616) under standard Lean axioms:
* fixed-step `ELGVI` (`elgviUpdateVec`, `elgviStep`, `elgviTraj`), using `so3ExplicitUpdate`
  (`\label{eqn:Fk_SO3}`) and `so3MomentumPlus_bregman_true` (`\label{eqn:mukp_SO3}`);
* symmetric Strang splitting `SPLT` ($\phi_{h/2} \circ \psi_h \circ \phi_{h/2}$), with ODE flow
  certificates `hasDerivAt_spltPhi` (`\label{eqn:R_dot}`) and `hasDerivAt_spltPsi`
  (`\label{eqn:EL_SO3}`), cocycle laws, reversibility, and `SO(3)` preservation;
* correspondence `Lie-NAG-C = SPLT|_{p=2}` (`lieNagCStep`, `lieNagCTraj`, `spltPsi_two_eq`).

## Source correspondence

In `CDC21.1.tex` (`arXiv:2103.14166v1`):
* L593–598: `elgviUpdateVec`, `elgviStep`, `elgviTraj`, `elgviStep_mem_specialOrthogonalGroup`,
  `elgviTraj_mem_specialOrthogonalGroup`, `elgviStep_satisfies_discreteMomentum`,
  `elgviTraj_satisfies_discreteMomentum`.
* L585–586, 598: `spltPhi`, `hasDerivAt_spltPhi`, `isKinematicsCurve_spltPhi`, `spltPhi_zero`,
  `spltPhi_add`, `spltPsi`, `hasDerivAt_spltPsi`, `spltPsi_ode`, `spltPsi_zero`, `spltPsi_add`,
  `spltStep`, `spltTraj`, `spltStep_mem_specialOrthogonalGroup`,
  `spltTraj_mem_specialOrthogonalGroup`, `spltStep_reversible`.
* L612: `spltPsi_two_eq`, `spltPsi_two_factored_eq`, `lieNagCStep`, `lieNagCStep_eq`,
  `lieNagCTraj`, `lieNagCStep_mem_specialOrthogonalGroup`,
  `lieNagCTraj_mem_specialOrthogonalGroup`.

## Formalization notes

In `CDC21.1.tex` (Section V.A.3), `ELGVI` references Eqs. (39) and (40), where printed Eq. (40)
omits the $F_k^T$ action on the first gradient term and writes $\theta_k$ for $\theta_{k+1}$ in
the second gradient term; `elgviStep` uses the repaired update (`so3MomentumPlus_bregman_true`).
-/

public section
noncomputable section

namespace Papers.arxiv_2103_14166

open Manifold Matrix Set TauCeti TauCeti.Lie TauCeti.Manifold
open scoped ContDiff Matrix Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

local instance instLieGroupOneVS :
    LieGroup so3I 1 (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  LieGroup.of_le (m := 1) (n := ∞) (by norm_num)

private lemma mem_so3_and_eqns (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ R.1ᵀ * R.1 = 1 ∧ R.1.det = 1 :=
  ⟨R.2, (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp R.2.1,
    (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2⟩

/-! ### 1. Explicit Fixed-Step Lie Group Variational Integrator (`ELGVI`) -/

section ELGVI

/-- Explicit update vector `a_k` for the fixed-step `ELGVI` scheme (`CDC21.1.tex` lines 483,
593–594) with $J = I$, $\lambda = 1$, step size $h$, and left-trivialized gradient `gradF`. -/
def elgviUpdateVec (p C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (h / bregmanPhi p 1 (t₀ + h / 2)) • (μ - ((h / 2) * bregmanTheta p C 1 t₀) • gradF R)

theorem elgviUpdateVec_def (p C t₀ h : ℝ)
    (gF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ) :
    elgviUpdateVec p C t₀ h gF = fun R μ ↦
      (h / bregmanPhi p 1 (t₀ + h / 2)) • (μ - ((h / 2) * bregmanTheta p C 1 t₀) • gF R) := by rfl

theorem elgviUpdateVec_apply (p C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ : Fin 3 → ℝ) :
    elgviUpdateVec p C t₀ h gradF R μ =
      (h / bregmanPhi p 1 (t₀ + h / 2)) •
        (μ - ((h / 2) * bregmanTheta p C 1 t₀) • gradF R) := by rfl

/-- Single step of the fixed-step Explicit Lie Group Variational Integrator `ELGVI` on
`SO(3) × ℝ³` (`CDC21.1.tex` lines 593–594), using `so3ExplicitUpdate` (`\label{eqn:Fk_SO3}`) and
the repaired momentum update (`so3MomentumPlus_bregman_true`). -/
def elgviStep (p C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ) :=
  let F := so3ExplicitUpdate (elgviUpdateVec p C t₀ h gradF state.1 state.2)
  let R' := state.1 * F
  (R', F.1ᵀ *ᵥ (state.2 - ((h / 2) * bregmanTheta p C 1 t₀) • gradF state.1) -
    ((h / 2) * bregmanTheta p C 1 (t₀ + h)) • gradF R')

theorem elgviStep_def (p C t₀ h : ℝ) (gF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ) :
    elgviStep p C t₀ h gF = fun state ↦
      let F := so3ExplicitUpdate (elgviUpdateVec p C t₀ h gF state.1 state.2)
      let R' := state.1 * F
      (R', F.1ᵀ *ᵥ (state.2 - ((h / 2) * bregmanTheta p C 1 t₀) • gF state.1) -
        ((h / 2) * bregmanTheta p C 1 (t₀ + h)) • gF R') := by rfl

theorem elgviStep_apply (p C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ : Fin 3 → ℝ) :
    elgviStep p C t₀ h gradF (R, μ) =
      let F := so3ExplicitUpdate (elgviUpdateVec p C t₀ h gradF R μ)
      let R' := R * F
      (R', F.1ᵀ *ᵥ (μ - ((h / 2) * bregmanTheta p C 1 t₀) • gradF R) -
        ((h / 2) * bregmanTheta p C 1 (t₀ + h)) • gradF R') := by rfl

/-- Discrete-time trajectory generated by iterating `elgviStep` at uniform time nodes
$t_k = t_0 + k h$ from initial state `state₀`. -/
def elgviTraj (p C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    ℕ → Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)
  | 0 => state₀
  | k + 1 => elgviStep p C (t₀ + (k : ℝ) * h) h gradF (elgviTraj p C t₀ h gradF state₀ k)

@[simp] theorem elgviTraj_zero (p C t₀ h : ℝ)
    (gF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    elgviTraj p C t₀ h gF state₀ 0 = state₀ := by rfl

@[simp] theorem elgviTraj_succ (p C t₀ h : ℝ)
    (gF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) (k : ℕ) :
    elgviTraj p C t₀ h gF state₀ (k + 1) =
      elgviStep p C (t₀ + (k : ℝ) * h) h gF (elgviTraj p C t₀ h gF state₀ k) := by rfl

/-- `elgviStep` preserves the `SO(3)` group structure ($R^T R = I$ and $\det R = 1$)
(`CDC21.1.tex` line 598). -/
theorem elgviStep_mem_specialOrthogonalGroup (p C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    (elgviStep p C t₀ h gradF state).1.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (elgviStep p C t₀ h gradF state).1.1ᵀ * (elgviStep p C t₀ h gradF state).1.1 = 1 ∧
      (elgviStep p C t₀ h gradF state).1.1.det = 1 := mem_so3_and_eqns _

/-- Every iterate of `elgviTraj` remains in `SO(3)` (`Rᵀ * R = 1 ∧ det R = 1`)
(`CDC21.1.tex` line 598). -/
theorem elgviTraj_mem_specialOrthogonalGroup (p C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) (k : ℕ) :
    (elgviTraj p C t₀ h gradF state₀ k).1.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (elgviTraj p C t₀ h gradF state₀ k).1.1ᵀ *
        (elgviTraj p C t₀ h gradF state₀ k).1.1 = 1 ∧
      (elgviTraj p C t₀ h gradF state₀ k).1.1.det = 1 := mem_so3_and_eqns _

/-- **Single-step Bregman momentum certificate for `ELGVI`** (`CDC21.1.tex` lines 593–594): for
`gradF R = so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) R)` and `‖a₀‖₂ ≤ 1`,
`elgviStep` satisfies kinematics `R₁ = R₀ * F₀`, `\label{eqn:muk_SO3}`, and repaired
`so3MomentumPlus_bregman_true`. -/
theorem elgviStep_satisfies_discreteMomentum
    (p C t₀ h : ℝ) (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (hΦ : bregmanPhi p 1 (t₀ + h / 2) ≠ 0) (hh : h ≠ 0)
    (R₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (μ₀ : Fin 3 → ℝ)
    (hf₀ : MDifferentiableAt so3I 𝓘(ℝ, ℝ) (fun g ↦ f g.1) R₀)
    (hf₁ : MDifferentiableAt so3I 𝓘(ℝ, ℝ) (fun g ↦ f g.1)
      (elgviStep p C t₀ h
        (fun R ↦ so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) R)) (R₀, μ₀)).1)
    (ha : ‖WithLp.toLp 2 (elgviUpdateVec p C t₀ h
      (fun R ↦ so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) R)) R₀ μ₀)‖ ≤ 1) :
    let gradF := fun R ↦ so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) R)
    let F₀ := so3ExplicitUpdate (elgviUpdateVec p C t₀ h gradF R₀ μ₀)
    let L_d := bregmanDiscreteLagrangian (so3DiscreteKinEnergy 1) p C 1 (fun g ↦ f g.1)
    (elgviStep p C t₀ h gradF (R₀, μ₀)).1 = R₀ * F₀ ∧
      so3DualEquiv (discreteMomentumMinus so3I L_d t₀ (t₀ + h) R₀ F₀) = μ₀ ∧
      so3DualEquiv (discreteMomentumPlus so3I L_d t₀ (t₀ + h) R₀ F₀) =
        (elgviStep p C t₀ h gradF (R₀, μ₀)).2 := by
  intro gradF F₀ L_d
  have hmid : (t₀ + (t₀ + h)) / 2 = t₀ + h / 2 := by ring
  have hsub : (t₀ + h) - t₀ = h := by ring
  have hΦ' : bregmanPhi p 1 ((t₀ + (t₀ + h)) / 2) ≠ 0 := by rwa [hmid]
  have hh' : (t₀ + h) - t₀ ≠ 0 := by rwa [hsub]
  have ha' : ‖WithLp.toLp 2 ((((t₀ + h) - t₀) / bregmanPhi p 1 ((t₀ + (t₀ + h)) / 2)) •
      (μ₀ - ((((t₀ + h) - t₀) / 2) * bregmanTheta p C 1 t₀) • gradF R₀))‖ ≤ 1 := by
    simpa only [hmid, hsub, elgviUpdateVec_apply] using ha
  have hfR : MDifferentiableAt so3I 𝓘(ℝ, ℝ) (fun g ↦ f g.1) (R₀ * F₀) := by
    simpa only [elgviStep_apply, F₀] using hf₁
  have hm_minus : so3DualEquiv (discreteMomentumMinus so3I L_d t₀ (t₀ + h) R₀ F₀) = μ₀ := by
    simpa only [F₀, elgviUpdateVec_apply, hmid, hsub] using
      so3MomentumMinus_explicitUpdate p C f hΦ' hh' R₀ μ₀ hf₀ (by
        simpa only [F₀, elgviUpdateVec_apply, hmid, hsub] using hfR) ha'
  have hm_plus : so3DualEquiv (discreteMomentumPlus so3I L_d t₀ (t₀ + h) R₀ F₀) =
      (elgviStep p C t₀ h gradF (R₀, μ₀)).2 := by
    rw [so3MomentumPlus_bregman_true 1 p C f t₀ (t₀ + h) hf₀ hfR, hm_minus, hsub]; rfl
  exact ⟨rfl, hm_minus, hm_plus⟩

/-- Every finite prefix of `elgviTraj` satisfies `IsDiscreteKinematics` with relative updates
$F_k = \mathrm{so3ExplicitUpdate}(a_k)$. -/
theorem elgviTraj_isDiscreteKinematics (p C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) (N : ℕ) :
    let traj := elgviTraj p C t₀ h gradF state₀
    let R : Fin (N + 1) → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun i ↦ (traj i.1).1
    let F : Fin N → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun k ↦
      so3ExplicitUpdate (elgviUpdateVec p C (t₀ + (k.1 : ℝ) * h) h gradF (R k.castSucc)
        (traj k.1).2)
    IsDiscreteKinematics R F := by
  intro traj R F; rw [isDiscreteKinematics_iff]; intro k; rfl

/-- **Trajectory momentum-matching certificate for `ELGVI`**: along any $N$-step `elgviTraj`
trajectory satisfying `‖a_k‖₂ ≤ 1`, every step satisfies the Bregman minus/plus discrete momentum
equations, and every interior node satisfies $\mu_{k+1}^+ = \mu_{k+1}^-$ and
$1 \le \mathrm{tr}(F_k)$. -/
theorem elgviTraj_satisfies_discreteMomentum
    (p C t₀ h : ℝ) (f : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) (N : ℕ) (hh : h ≠ 0)
    (hΦ : ∀ k : Fin N, bregmanPhi p 1 ((t₀ + (k.1 : ℝ) * h) + h / 2) ≠ 0)
    (hf : ∀ i : Fin (N + 1), MDifferentiableAt so3I 𝓘(ℝ, ℝ) (fun g ↦ f g.1)
      (elgviTraj p C t₀ h
        (fun R ↦ so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) R)) state₀ i.1).1)
    (ha : ∀ k : Fin N, ‖WithLp.toLp 2 (elgviUpdateVec p C (t₀ + (k.1 : ℝ) * h) h
      (fun R ↦ so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) R))
      (elgviTraj p C t₀ h
        (fun R ↦ so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) R)) state₀ k.1).1
      (elgviTraj p C t₀ h
        (fun R ↦ so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) R)) state₀ k.1).2)‖ ≤ 1) :
    let gradF := fun R ↦ so3DualEquiv (leftTrivializedGrad so3I (fun g ↦ f g.1) R)
    let traj := elgviTraj p C t₀ h gradF state₀
    let t : Fin (N + 1) → ℝ := fun i ↦ t₀ + (i.1 : ℝ) * h
    let R : Fin (N + 1) → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun i ↦ (traj i.1).1
    let F : Fin N → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun k ↦
      so3ExplicitUpdate (elgviUpdateVec p C (t k.castSucc) h gradF (R k.castSucc) (traj k.1).2)
    let L_d := bregmanDiscreteLagrangian (so3DiscreteKinEnergy 1) p C 1 (fun g ↦ f g.1)
    (∀ k : Fin N,
      so3DualEquiv
          (discreteMomentumMinus so3I L_d (t k.castSucc) (t k.succ) (R k.castSucc) (F k)) =
          (traj k.1).2 ∧
        so3DualEquiv
          (discreteMomentumPlus so3I L_d (t k.castSucc) (t k.succ) (R k.castSucc) (F k)) =
          (traj k.succ.1).2 ∧ 1 ≤ (F k).1.trace) ∧
      ∀ (k : Fin N) (hk : k.1 + 1 < N),
        let k' : Fin N := ⟨k.1 + 1, hk⟩
        discreteMomentumPlus so3I L_d (t k.castSucc) (t k.succ) (R k.castSucc) (F k) =
          discreteMomentumMinus so3I L_d (t k'.castSucc) (t k'.succ) (R k'.castSucc) (F k') := by
  intro gradF traj t R F L_d
  have hstep : ∀ k : Fin N,
      so3DualEquiv
          (discreteMomentumMinus so3I L_d (t k.castSucc) (t k.succ) (R k.castSucc) (F k)) =
          (traj k.1).2 ∧
        so3DualEquiv
          (discreteMomentumPlus so3I L_d (t k.castSucc) (t k.succ) (R k.castSucc) (F k)) =
          (traj k.succ.1).2 ∧ 1 ≤ (F k).1.trace := fun k ↦ by
    have ht_succ : t k.succ = t k.castSucc + h := by
      dsimp only [t, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    have hs := elgviStep_satisfies_discreteMomentum p C (t k.castSucc) h f (hΦ k) hh
      (R k.castSucc) (traj k.1).2 (hf k.castSucc) (hf k.succ) (ha k)
    rw [ht_succ]; exact ⟨hs.2.1, hs.2.2, one_le_trace_so3ExplicitUpdate (ha k)⟩
  refine ⟨hstep, fun k hk ↦ ?_⟩
  intro k'; apply so3DualEquiv.injective
  rw [(hstep k).2.1, (hstep k').1]; rfl

end ELGVI

/-! ### 2. Splitting Method (`SPLT` = $\phi_{h/2} \circ \psi_h \circ \phi_{h/2}$) -/

section SPLT

/-- Exact flow map $\phi_t(R, \Omega) = (R \exp(t \widehat{\Omega}), \Omega)$ of the kinematics
equation $\dot R = R \widehat{\Omega}$ with fixed $\Omega$ (`CDC21.1.tex` line 586). -/
def spltPhi (t : ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : Fin 3 → ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ) :=
  (R * mulInvariantExp (I := so3I) (so3AlgEquiv.symm (t • Ω)), Ω)

theorem spltPhi_def (t : ℝ) : spltPhi t = fun R Ω ↦
    (R * mulInvariantExp (I := so3I) (so3AlgEquiv.symm (t • Ω)), Ω) := by rfl

theorem spltPhi_apply (t : ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : Fin 3 → ℝ) :
    spltPhi t R Ω = (R * mulInvariantExp (I := so3I) (so3AlgEquiv.symm (t • Ω)), Ω) := by rfl

/-- Identity property $\phi_0 = \mathrm{id}$ for `spltPhi`. -/
@[simp] theorem spltPhi_zero (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : Fin 3 → ℝ) :
    spltPhi 0 R Ω = (R, Ω) := by
  simp only [spltPhi_apply, zero_smul, map_zero, mulInvariantExp_zero, mul_one]

/-- Flow group property $\phi_s \circ \phi_t = \phi_{s + t}$ for `spltPhi`. -/
theorem spltPhi_add (s t : ℝ) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : Fin 3 → ℝ) :
    let st := spltPhi t R Ω
    spltPhi s st.1 st.2 = spltPhi (s + t) R Ω := by
  simp only [spltPhi_apply]
  rw [map_smul, map_smul, map_smul, add_comm s t, mulInvariantExp_add_smul, ← mul_assoc]

/-- Exact ODE derivative of `spltPhi` in ambient matrices:
$\frac{d}{dt} R(t) = R(t)\widehat{\Omega}$ (`\label{eqn:R_dot}`, `CDC21.1.tex` lines 438, 586). -/
theorem hasDerivAt_spltPhi
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (spltPhi τ R Ω).1.1)
      ((spltPhi t R Ω).1.1 * so3HatMatrix Ω) t := by
  have hfun : (fun τ : ℝ ↦ (spltPhi τ R Ω).1.1) =
      fun τ : ℝ ↦ R.1 * NormedSpace.exp (τ • so3HatMatrix Ω) := funext fun τ ↦ by
    change (R * mulInvariantExp (I := so3I) (so3AlgEquiv.symm (τ • Ω))).1 = _
    rw [Submonoid.coe_mul, coe_mulInvariantExp_so3AlgEquiv_symm, so3HatMatrix_smul]
  rw [hfun]
  have hexp : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • so3HatMatrix Ω))
      (NormedSpace.exp (t • so3HatMatrix Ω) * so3HatMatrix Ω) t :=
    hasDerivAt_exp_smul_const (so3HatMatrix Ω) t
  refine ((hasDerivAt_const t R.1).mul hexp).congr_deriv ?_
  rw [zero_mul, zero_add, ← Matrix.mul_assoc]; congr 1
  change _ = (R * mulInvariantExp (I := so3I) (so3AlgEquiv.symm (t • Ω))).1
  rw [Submonoid.coe_mul, coe_mulInvariantExp_so3AlgEquiv_symm, so3HatMatrix_smul]

/-- Manifold-level kinematics certificate for `spltPhi`: `(fun τ ↦ (spltPhi τ R Ω).1)` solves
`IsKinematicsCurve` for constant angular velocity `Ω` on `Set.univ` (`\label{eqn:R_dot}`). -/
theorem isKinematicsCurve_spltPhi
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : Fin 3 → ℝ) :
    IsKinematicsCurve so3I (fun τ ↦ (spltPhi τ R Ω).1) (fun _ ↦ so3AlgEquiv.symm Ω) Set.univ := by
  have hmd : ∀ t ∈ (Set.univ : Set ℝ),
      MDifferentiableAt 𝓘(ℝ, ℝ) so3I (fun τ ↦ (spltPhi τ R Ω).1) t := fun t _ ↦ by
    have hexp := (hasMFDerivAt_mulInvariantExp_smul (I := so3I) (so3AlgEquiv.symm Ω) t)
    have hmul : MDifferentiableAt so3I so3I (R * ·)
        (mulInvariantExp (I := so3I) (t • so3AlgEquiv.symm Ω)) :=
      (contMDiffAt_mul_left (I := so3I) (n := 1)).mdifferentiableAt one_ne_zero
    simpa only [Function.comp_def, spltPhi_apply, map_smul] using
      hmul.comp t hexp.mdifferentiableAt
  rw [isKinematicsCurve_so3_iff _ _ _ hmd]
  exact fun t _ ↦ (hasDerivAt_spltPhi R Ω t).deriv

/-- Exact `dt`-time flow map $\psi_{dt}$ starting at $t_0$ for the fixed-$R$, $J = I$ continuous
Bregman Euler–Lagrange ODE (`\label{eqn:EL_SO3}`, `CDC21.1.tex` line 586). -/
def spltPsi (p C t₀ dt : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω₀ : Fin 3 → ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ) :=
  (R, (t₀ / (t₀ + dt)) ^ (p + 1) • Ω₀ -
    ((C * p / 2) * (((t₀ + dt) ^ (2 * p) - t₀ ^ (2 * p)) / (t₀ + dt) ^ (p + 1))) • gradF R)

theorem spltPsi_def (p C t₀ dt : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ) :
    spltPsi p C t₀ dt gradF = fun R Ω₀ ↦
      (R, (t₀ / (t₀ + dt)) ^ (p + 1) • Ω₀ -
        ((C * p / 2) * (((t₀ + dt) ^ (2 * p) - t₀ ^ (2 * p)) / (t₀ + dt) ^ (p + 1))) •
          gradF R) := by rfl

theorem spltPsi_apply (p C t₀ dt : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω₀ : Fin 3 → ℝ) :
    spltPsi p C t₀ dt gradF R Ω₀ =
      (R, (t₀ / (t₀ + dt)) ^ (p + 1) • Ω₀ -
        ((C * p / 2) * (((t₀ + dt) ^ (2 * p) - t₀ ^ (2 * p)) / (t₀ + dt) ^ (p + 1))) •
          gradF R) := by rfl

/-- Identity property $\psi_0 = \mathrm{id}$ for `spltPsi` whenever `t₀ ≠ 0`. -/
theorem spltPsi_zero (p C : ℝ) {t₀ : ℝ} (ht₀ : t₀ ≠ 0)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω₀ : Fin 3 → ℝ) :
    spltPsi p C t₀ 0 gradF R Ω₀ = (R, Ω₀) := by
  simp only [spltPsi_apply, add_zero, div_self ht₀, Real.one_rpow, one_smul, sub_self, zero_div,
    mul_zero, zero_smul, sub_zero]

/-- Cocycle law $\psi_{dt_2}(t_0 + dt_1) \circ \psi_{dt_1}(t_0) = \psi_{dt_1 + dt_2}(t_0)$
for the non-autonomous `spltPsi` flow on `(0, ∞)`. -/
theorem spltPsi_add (p C : ℝ) {t₀ dt₁ dt₂ : ℝ}
    (ht₀ : 0 < t₀) (ht₁ : 0 < t₀ + dt₁) (ht₂ : 0 < t₀ + (dt₁ + dt₂))
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω₀ : Fin 3 → ℝ) :
    let st₁ := spltPsi p C t₀ dt₁ gradF R Ω₀
    spltPsi p C (t₀ + dt₁) dt₂ gradF st₁.1 st₁.2 =
      spltPsi p C t₀ (dt₁ + dt₂) gradF R Ω₀ := by
  simp only [spltPsi_apply]; rw [show t₀ + dt₁ + dt₂ = t₀ + (dt₁ + dt₂) by ring]
  have h1 : (t₀ + dt₁) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos ht₁ _).ne'
  have h2 : (t₀ + (dt₁ + dt₂)) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos ht₂ _).ne'
  have hscale : ((t₀ + dt₁) / (t₀ + (dt₁ + dt₂))) ^ (p + 1) *
      (t₀ / (t₀ + dt₁)) ^ (p + 1) = (t₀ / (t₀ + (dt₁ + dt₂))) ^ (p + 1) := by
    rw [Real.div_rpow ht₁.le ht₂.le, Real.div_rpow ht₀.le ht₁.le, Real.div_rpow ht₀.le ht₂.le]
    field_simp [h1]
  have hgrad : (C * p / 2) * (((t₀ + dt₁) / (t₀ + (dt₁ + dt₂))) ^ (p + 1) *
      (((t₀ + dt₁) ^ (2 * p) - t₀ ^ (2 * p)) / (t₀ + dt₁) ^ (p + 1)) +
      ((t₀ + (dt₁ + dt₂)) ^ (2 * p) - (t₀ + dt₁) ^ (2 * p)) /
        (t₀ + (dt₁ + dt₂)) ^ (p + 1)) =
      (C * p / 2) * (((t₀ + (dt₁ + dt₂)) ^ (2 * p) - t₀ ^ (2 * p)) /
        (t₀ + (dt₁ + dt₂)) ^ (p + 1)) := by
    rw [Real.div_rpow ht₁.le ht₂.le]; field_simp [h1, h2]; ring
  refine Prod.ext rfl (funext fun i ↦ ?_)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination Ω₀ i * hscale - gradF R i * hgrad

private lemma so3HatMatrix_mulVec_self (v : Fin 3 → ℝ) : so3HatMatrix v *ᵥ v = 0 := by
  rw [so3HatMatrix_mulVec]; ext i; fin_cases i <;> simp

private lemma spltPsi_alpha_hasDerivAt (p t₀ dt : ℝ) (ht₀ : 0 < t₀) (hdt : 0 < t₀ + dt) :
    HasDerivAt (fun τ : ℝ ↦ (t₀ / (t₀ + τ)) ^ (p + 1))
      (-((p + 1) / (t₀ + dt)) * (t₀ / (t₀ + dt)) ^ (p + 1)) dt := by
  have hl : HasDerivAt (fun τ : ℝ ↦ t₀ + τ) 1 dt := (hasDerivAt_id' dt).const_add t₀
  have hquot := (hasDerivAt_const dt t₀).div hl hdt.ne'
  have hq_pos : 0 < t₀ / (t₀ + dt) := div_pos ht₀ hdt
  refine (hquot.rpow_const (p := p + 1) (Or.inl hq_pos.ne')).congr_deriv ?_
  have hpow := Real.rpow_add_one hq_pos.ne' p
  simp only [Pi.div_apply]; rw [add_sub_cancel_right, hpow]; field_simp [hdt.ne']; ring

private lemma spltPsi_beta_hasDerivAt (p C t₀ dt : ℝ) (hdt : 0 < t₀ + dt) :
    HasDerivAt (fun τ : ℝ ↦
        (C * p / 2) * (((t₀ + τ) ^ (2 * p) - t₀ ^ (2 * p)) / (t₀ + τ) ^ (p + 1)))
      (C * p ^ 2 * (t₀ + dt) ^ (p - 2) - ((p + 1) / (t₀ + dt)) *
        ((C * p / 2) * (((t₀ + dt) ^ (2 * p) - t₀ ^ (2 * p)) / (t₀ + dt) ^ (p + 1)))) dt := by
  have hl : HasDerivAt (fun τ : ℝ ↦ t₀ + τ) 1 dt := (hasDerivAt_id' dt).const_add t₀
  have hnum := (hl.rpow_const (p := 2 * p) (Or.inl hdt.ne')).sub
    (hasDerivAt_const dt (t₀ ^ (2 * p)))
  have hden := hl.rpow_const (p := p + 1) (Or.inl hdt.ne')
  have hden_ne : (t₀ + dt) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
  refine ((hnum.div hden hden_ne).const_mul (C * p / 2)).congr_deriv ?_
  set r := t₀ + dt; set A := r ^ (p - 2)
  have hA_ne : A ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
  have hr_ne : r ≠ 0 := hdt.ne'
  have hrp_sub : r ^ (p + 1 - 1) = A * r ^ 2 := by
    rw [add_sub_cancel_right, ← Real.rpow_natCast r 2, ← Real.rpow_add hdt]; ring_nf
  have hrp_add : r ^ (p + 1) = A * r ^ 3 := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_add hdt]; ring_nf
  have hr2p1 : r ^ (2 * p - 1) = A ^ 2 * r ^ 3 := by
    rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hdt.le, ← Real.rpow_natCast r 3,
      ← Real.rpow_add hdt]; ring_nf
  have hr2p : r ^ (2 * p) = A ^ 2 * r ^ 4 := by
    rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hdt.le, ← Real.rpow_natCast r 4,
      ← Real.rpow_add hdt]; ring_nf
  simp only [Pi.sub_apply]
  rw [hrp_sub, hrp_add, hr2p1, hr2p]; field_simp [hA_ne, hr_ne]; ring

/-- **Exact fixed-$R$, $J = I$ Bregman ODE flow certificate for `spltPsi`** (`\label{eqn:EL_SO3}`,
`CDC21.1.tex` lines 437, 586): for $0 < t_0$ and $0 < t_0 + dt$, `dt ↦ (spltPsi ...).2`
differentiably solves $\dot\Omega + \frac{p+1}{t}\Omega + \widehat{\Omega}\Omega +
C p^2 t^{p-2} \nabla_{\mathsf{L}} f(R) = 0$ at $t = t_0 + dt$. -/
theorem hasDerivAt_spltPsi {p C t₀ dt : ℝ} (ht₀ : 0 < t₀) (hdt : 0 < t₀ + dt)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω₀ : Fin 3 → ℝ) :
    let Ω : ℝ → Fin 3 → ℝ := fun τ ↦ (spltPsi p C t₀ τ gradF R Ω₀).2
    HasDerivAt Ω
      (-(((p + 1) / (t₀ + dt)) • Ω dt + so3HatMatrix (Ω dt) *ᵥ Ω dt +
        (C * p ^ 2 * (t₀ + dt) ^ (p - 2)) • gradF R)) dt := by
  intro Ω
  have hα := (spltPsi_alpha_hasDerivAt p t₀ dt ht₀ hdt).smul_const Ω₀
  have hβ := (spltPsi_beta_hasDerivAt p C t₀ dt hdt).smul_const (gradF R)
  refine (hα.sub hβ).congr_deriv ?_
  rw [so3HatMatrix_mulVec_self]; dsimp only [Ω]; rw [spltPsi_apply]; module

/-- Pointwise `deriv` form of the continuous fixed-$R$, $J = I$ Bregman Euler–Lagrange ODE solved
by `spltPsi` (`\label{eqn:EL_SO3}`). -/
theorem spltPsi_ode {p C t₀ dt : ℝ} (ht₀ : 0 < t₀) (hdt : 0 < t₀ + dt)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω₀ : Fin 3 → ℝ) :
    let Ω : ℝ → Fin 3 → ℝ := fun τ ↦ (spltPsi p C t₀ τ gradF R Ω₀).2
    deriv Ω dt + ((p + 1) / (t₀ + dt)) • Ω dt + so3HatMatrix (Ω dt) *ᵥ Ω dt +
      (C * p ^ 2 * (t₀ + dt) ^ (p - 2)) • gradF R = 0 := by
  intro Ω; rw [(hasDerivAt_spltPsi ht₀ hdt gradF R Ω₀).deriv]; abel

/-- Symmetric Strang splitting step `SPLT` ($\phi_{h/2} \circ \psi_h \circ \phi_{h/2}$) on
`SO(3) × ℝ³` (`CDC21.1.tex` lines 585–586). -/
def spltStep (p C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ) :=
  let s₁ := spltPhi (h / 2) state.1 state.2
  let s₂ := spltPsi p C t₀ h gradF s₁.1 s₁.2
  spltPhi (h / 2) s₂.1 s₂.2

theorem spltStep_def (p C t₀ h : ℝ) (gF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ) :
    spltStep p C t₀ h gF = fun state ↦
      let s₁ := spltPhi (h / 2) state.1 state.2
      let s₂ := spltPsi p C t₀ h gF s₁.1 s₁.2
      spltPhi (h / 2) s₂.1 s₂.2 := by rfl

theorem spltStep_apply (p C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : Fin 3 → ℝ) :
    spltStep p C t₀ h gradF (R, Ω) =
      let s₁ := spltPhi (h / 2) R Ω
      let s₂ := spltPsi p C t₀ h gradF s₁.1 s₁.2
      spltPhi (h / 2) s₂.1 s₂.2 := by rfl

theorem spltStep_eq_comp (p C t₀ h : ℝ)
    (gF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ) :
    spltStep p C t₀ h gF =
      Function.uncurry (spltPhi (h / 2)) ∘
        Function.uncurry (spltPsi p C t₀ h gF) ∘ Function.uncurry (spltPhi (h / 2)) := by
  funext ⟨R, Ω⟩; rw [spltStep_apply]; rfl

/-- Discrete-time trajectory generated by iterating `spltStep` at uniform time nodes
$t_k = t_0 + k h$. -/
def spltTraj (p C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    ℕ → Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)
  | 0 => state₀
  | k + 1 => spltStep p C (t₀ + (k : ℝ) * h) h gradF (spltTraj p C t₀ h gradF state₀ k)

@[simp] theorem spltTraj_zero (p C t₀ h : ℝ)
    (gF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    spltTraj p C t₀ h gF state₀ 0 = state₀ := by rfl

@[simp] theorem spltTraj_succ (p C t₀ h : ℝ)
    (gF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) (k : ℕ) :
    spltTraj p C t₀ h gF state₀ (k + 1) =
      spltStep p C (t₀ + (k : ℝ) * h) h gF (spltTraj p C t₀ h gF state₀ k) := by rfl

/-- `spltStep` conserves the `SO(3)` group structure ($R^T R = I$ and $\det R = 1$)
(`CDC21.1.tex` line 598). -/
theorem spltStep_mem_specialOrthogonalGroup (p C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    (spltStep p C t₀ h gradF state).1.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (spltStep p C t₀ h gradF state).1.1ᵀ * (spltStep p C t₀ h gradF state).1.1 = 1 ∧
      (spltStep p C t₀ h gradF state).1.1.det = 1 := mem_so3_and_eqns _

/-- Every iterate of `spltTraj` conserves the `SO(3)` group structure (`Rᵀ * R = 1 ∧ det R = 1`)
(`CDC21.1.tex` line 598). -/
theorem spltTraj_mem_specialOrthogonalGroup (p C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) (k : ℕ) :
    (spltTraj p C t₀ h gradF state₀ k).1.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (spltTraj p C t₀ h gradF state₀ k).1.1ᵀ *
        (spltTraj p C t₀ h gradF state₀ k).1.1 = 1 ∧
      (spltTraj p C t₀ h gradF state₀ k).1.1.det = 1 := mem_so3_and_eqns _

/-- Time-reversibility of the symmetric Strang splitting `spltStep`: stepping forward by `h` from
`t₀` and then backward by `-h` from `t₀ + h` recovers the exact initial state. -/
theorem spltStep_reversible (p C : ℝ) {t₀ h : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₀ + h)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    spltStep p C (t₀ + h) (-h) gradF (spltStep p C t₀ h gradF state) = state := by
  rcases state with ⟨R, Ω⟩
  rw [spltStep_apply, spltStep_apply, show (-h) / 2 = -h / 2 by ring]; dsimp only
  set s₁ := spltPhi (h / 2) R Ω; set s₂ := spltPsi p C t₀ h gradF s₁.1 s₁.2
  have hphi (x : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (y : Fin 3 → ℝ) :
      spltPhi (-h / 2) (spltPhi (h / 2) x y).1 (spltPhi (h / 2) x y).2 = (x, y) := by
    have hs := spltPhi_add (-h / 2) (h / 2) x y
    rwa [show -h / 2 + h / 2 = (0 : ℝ) by ring, spltPhi_zero] at hs
  have hpsi : spltPsi p C (t₀ + h) (-h) gradF s₂.1 s₂.2 = s₁ := by
    have hs := spltPsi_add p C ht₀ ht₁ (dt₁ := h) (dt₂ := -h) (by linarith) gradF s₁.1 s₁.2
    rwa [add_neg_cancel, spltPsi_zero p C ht₀.ne'] at hs
  rw [hphi s₂.1 s₂.2, hpsi, spltPhi_add, show -h / 2 + h / 2 = (0 : ℝ) by ring, spltPhi_zero]

end SPLT

/-! ### 3. `Lie-NAG-C` Correspondence (`SPLT|_{p=2}`) -/

section LieNAGC

/-- Explicit `p = 2` algebraic simplification of `spltPsi` (`CDC21.1.tex` line 612). -/
theorem spltPsi_two_eq (C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : Fin 3 → ℝ) :
    spltPsi 2 C t₀ h gradF R Ω =
      (R, (t₀ / (t₀ + h)) ^ 3 • Ω -
        (C * (((t₀ + h) ^ 4 - t₀ ^ 4) / (t₀ + h) ^ 3)) • gradF R) := by
  have hexp3 : ((2 : ℝ) + 1) = ((3 : ℕ) : ℝ) := by norm_num
  have hexp4 : (2 * (2 : ℝ)) = ((4 : ℕ) : ℝ) := by norm_num
  rw [spltPsi_apply, hexp3, hexp4, show C * (2 : ℝ) / 2 = C by ring,
    Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]

/-- Factored polynomial form of `spltPsi 2`, making the $\mathcal{O}(h)$ increment explicit. -/
theorem spltPsi_two_factored_eq (C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : Fin 3 → ℝ) :
    spltPsi 2 C t₀ h gradF R Ω =
      (R, (t₀ / (t₀ + h)) ^ 3 • Ω -
        (C * (h * (2 * t₀ + h) * ((t₀ + h) ^ 2 + t₀ ^ 2) / (t₀ + h) ^ 3)) • gradF R) := by
  rw [spltPsi_two_eq, show (t₀ + h) ^ 4 - t₀ ^ 4 = h * (2 * t₀ + h) * ((t₀ + h) ^ 2 + t₀ ^ 2) by
    ring]

/-- One step of `Lie-NAG-C`, defined as `SPLT` specialized to $p = 2$ (`CDC21.1.tex` line 612). -/
def lieNagCStep (C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ) := spltStep 2 C t₀ h gradF state

theorem lieNagCStep_def (C t₀ h : ℝ) (gF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ) :
    lieNagCStep C t₀ h gF = spltStep 2 C t₀ h gF := by rfl

theorem lieNagCStep_apply (C t₀ h : ℝ) (gF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    lieNagCStep C t₀ h gF state = spltStep 2 C t₀ h gF state := by rfl

/-- Explicit expanded 3-stage formula for `lieNagCStep` ($\phi_{h/2} \circ \psi_h|_{p=2} \circ
\phi_{h/2}$). -/
theorem lieNagCStep_eq (C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (Ω : Fin 3 → ℝ) :
    lieNagCStep C t₀ h gradF (R, Ω) =
      let R_mid := R * mulInvariantExp (I := so3I) (so3AlgEquiv.symm ((h / 2) • Ω))
      let Ω_next := (t₀ / (t₀ + h)) ^ 3 • Ω -
        (C * (h * (2 * t₀ + h) * ((t₀ + h) ^ 2 + t₀ ^ 2) / (t₀ + h) ^ 3)) • gradF R_mid
      (R_mid * mulInvariantExp (I := so3I) (so3AlgEquiv.symm ((h / 2) • Ω_next)), Ω_next) := by
  rw [lieNagCStep_apply, spltStep_apply, spltPhi_apply, spltPsi_two_factored_eq, spltPhi_apply]

/-- Discrete-time trajectory generated by iterating `lieNagCStep` at uniform time nodes
$t_k = t_0 + k h$. -/
def lieNagCTraj (C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    ℕ → Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ) := spltTraj 2 C t₀ h gradF state₀

@[simp] theorem lieNagCTraj_zero (C t₀ h : ℝ)
    (gF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    lieNagCTraj C t₀ h gF state₀ 0 = state₀ := by rfl

@[simp] theorem lieNagCTraj_succ (C t₀ h : ℝ)
    (gF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) (k : ℕ) :
    lieNagCTraj C t₀ h gF state₀ (k + 1) =
      lieNagCStep C (t₀ + (k : ℝ) * h) h gF (lieNagCTraj C t₀ h gF state₀ k) := by rfl

theorem lieNagCTraj_eq_spltTraj (C t₀ h : ℝ)
    (gF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    lieNagCTraj C t₀ h gF state₀ = spltTraj 2 C t₀ h gF state₀ := by rfl

/-- `lieNagCStep` conserves the `SO(3)` group structure ($R^T R = I$ and $\det R = 1$)
(`CDC21.1.tex` line 612). -/
theorem lieNagCStep_mem_specialOrthogonalGroup (C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    (lieNagCStep C t₀ h gradF state).1.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (lieNagCStep C t₀ h gradF state).1.1ᵀ * (lieNagCStep C t₀ h gradF state).1.1 = 1 ∧
      (lieNagCStep C t₀ h gradF state).1.1.det = 1 :=
  spltStep_mem_specialOrthogonalGroup 2 C t₀ h gradF state

/-- Every iterate of `lieNagCTraj` conserves `SO(3)` group structure ($R^T R = I$, $\det R = 1$)
(`CDC21.1.tex` line 612). -/
theorem lieNagCTraj_mem_specialOrthogonalGroup (C t₀ h : ℝ)
    (gradF : Matrix.specialOrthogonalGroup (Fin 3) ℝ → Fin 3 → ℝ)
    (state₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) (k : ℕ) :
    (lieNagCTraj C t₀ h gradF state₀ k).1.1 ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (lieNagCTraj C t₀ h gradF state₀ k).1.1ᵀ *
        (lieNagCTraj C t₀ h gradF state₀ k).1.1 = 1 ∧
      (lieNagCTraj C t₀ h gradF state₀ k).1.1.det = 1 :=
  spltTraj_mem_specialOrthogonalGroup 2 C t₀ h gradF state₀ k

end LieNAGC

end Papers.arxiv_2103_14166

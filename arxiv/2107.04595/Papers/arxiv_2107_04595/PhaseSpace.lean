module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "Energy balance for
   nonholonomic nonlinear systems", arXiv:2107.04595 (v1), https://arxiv.org/abs/2107.04595.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Phase Spaces and Partial Differential Operators for Nonholonomic Systems

Configuration-time and phase-time coordinate spaces, independent/dependent velocity splitting,
trajectory kinematics, and coordinate partial derivatives (`arXiv:2107.04595v1`, Section 2).

## Main declarations

* State spaces & kinematics: `ConfigTime`, `PhaseTime`, `liftVel`, `liftVelCLM`, `indepVel`,
  `depVel`, `indepAccel`, `phasePoint`, `fullPhasePoint`, `SatisfiesConstraints`.
* Partial derivative operators: `partialQ`, `partialT`, `phasePartialQ`, `phasePartialV`,
  `phasePartialT`, together with coordinate evaluation and arithmetic/algebraic rules.
-/

namespace Papers.arxiv_2107_04595

section Types

@[expose] public section

/-- Configuration-time space `(q, t)` for a system with `n` generalized coordinates. -/
abbrev ConfigTime (n : ℕ) : Type := (Fin n → ℝ) × ℝ

/-- Phase-time space `((q, v), t)` with `n` configuration coordinates and `m` velocity variables. -/
abbrev PhaseTime (n m : ℕ) : Type := ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ

end

end Types

public section

open scoped Topology ContDiff

/-! ### Velocity splitting and trajectory kinematics -/

/-- Concatenate `m` independent and `k` dependent velocities into `Fin (m + k) → ℝ`. -/
def liftVel {m k : ℕ} (v : Fin m → ℝ) (w : Fin k → ℝ) : Fin (m + k) → ℝ := Fin.addCases v w

section LiftVel
variable {m k : ℕ}

/-- Definitional formula for `liftVel`. -/
theorem liftVel_def (v : Fin m → ℝ) (w : Fin k → ℝ) : liftVel v w = Fin.addCases v w := by
  rfl

@[simp, grind =] theorem liftVel_castAdd (v : Fin m → ℝ) (w : Fin k → ℝ) (r : Fin m) :
    liftVel v w (Fin.castAdd k r) = v r := by rw [liftVel_def]; exact Fin.addCases_left r

@[simp, grind =] theorem liftVel_natAdd (v : Fin m → ℝ) (w : Fin k → ℝ) (ν : Fin k) :
    liftVel v w (Fin.natAdd m ν) = w ν := by rw [liftVel_def]; exact Fin.addCases_right ν

@[simp, grind =] theorem liftVel_zero : liftVel (0 : Fin m → ℝ) (0 : Fin k → ℝ) = 0 := by
  ext j; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) j

/-- Additivity of `liftVel` in both velocity blocks. -/
theorem liftVel_add (v₁ v₂ : Fin m → ℝ) (w₁ w₂ : Fin k → ℝ) :
    liftVel (v₁ + v₂) (w₁ + w₂) = liftVel v₁ w₁ + liftVel v₂ w₂ := by
  ext j; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) j

/-- Scalar homogeneity of `liftVel`. -/
theorem liftVel_smul (c : ℝ) (v : Fin m → ℝ) (w : Fin k → ℝ) :
    liftVel (c • v) (c • w) = c • liftVel v w := by
  ext j; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) j

@[simp] theorem liftVel_eta (u : Fin (m + k) → ℝ) :
    liftVel (fun r ↦ u (Fin.castAdd k r)) (fun ν ↦ u (Fin.natAdd m ν)) = u := by
  ext j; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) j

end LiftVel

/-- Continuous linear map packaging `liftVel` on `(Fin m → ℝ) × (Fin k → ℝ)`. -/
def liftVelCLM (m k : ℕ) : ((Fin m → ℝ) × (Fin k → ℝ)) →L[ℝ] (Fin (m + k) → ℝ) :=
  ContinuousLinearMap.pi <| Fin.addCases
    (fun r ↦ (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst ℝ _ _))
    (fun ν ↦ (ContinuousLinearMap.proj ν).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Definitional formula for `liftVelCLM`. -/
theorem liftVelCLM_def (m k : ℕ) :
    liftVelCLM m k = ContinuousLinearMap.pi (Fin.addCases
      (motive := fun _ ↦ ((Fin m → ℝ) × (Fin k → ℝ)) →L[ℝ] ℝ)
      (fun r ↦ (ContinuousLinearMap.proj (R := ℝ) r).comp
        (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin k → ℝ)))
      (fun ν ↦ (ContinuousLinearMap.proj (R := ℝ) ν).comp
        (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin k → ℝ)))) := by rfl

@[simp, grind =] theorem liftVelCLM_apply {m k : ℕ} (vw : (Fin m → ℝ) × (Fin k → ℝ)) :
    liftVelCLM m k vw = liftVel vw.1 vw.2 := by
  ext j; rw [liftVelCLM_def]
  refine Fin.addCases (fun r ↦ by simp) (fun ν ↦ by simp) j

section LiftVelSmooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m k : ℕ} {r : ℕ∞ω}
  {v : E → Fin m → ℝ} {w : E → Fin k → ℝ} {x : E}

/-- Local `C^r` smoothness of `liftVel (v y) (w y)` from smoothness of `v` and `w`. -/
theorem contDiffAt_liftVel (hv : ContDiffAt ℝ r v x) (hw : ContDiffAt ℝ r w x) :
    ContDiffAt ℝ r (fun y ↦ liftVel (v y) (w y)) x := by
  simpa [Function.comp_def] using (liftVelCLM m k).contDiff.contDiffAt.comp x (hv.prodMk hw)

/-- Global `C^r` smoothness of `liftVel (v y) (w y)` from smoothness of `v` and `w`. -/
theorem contDiff_liftVel (hv : ContDiff ℝ r v) (hw : ContDiff ℝ r w) :
    ContDiff ℝ r (fun y ↦ liftVel (v y) (w y)) := by
  simpa [Function.comp_def] using (liftVelCLM m k).contDiff.comp (hv.prodMk hw)

/-- Fréchet derivative of `fun y ↦ liftVel (v y) (w y)`. -/
theorem hasFDerivAt_liftVel {v' : E →L[ℝ] Fin m → ℝ} {w' : E →L[ℝ] Fin k → ℝ}
    (hv : HasFDerivAt v v' x) (hw : HasFDerivAt w w' x) :
    HasFDerivAt (fun y ↦ liftVel (v y) (w y)) ((liftVelCLM m k).comp (v'.prod w')) x := by
  simpa [Function.comp_def] using (liftVelCLM m k).hasFDerivAt.comp x (hv.prodMk hw)

/-- Differentiability of `fun y ↦ liftVel (v y) (w y)`. -/
theorem differentiableAt_liftVel (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    DifferentiableAt ℝ (fun y ↦ liftVel (v y) (w y)) x :=
  (hasFDerivAt_liftVel hv.hasFDerivAt hw.hasFDerivAt).differentiableAt

end LiftVelSmooth

/-- First `m` (independent) generalized velocities along `q : ℝ → Fin (m + k) → ℝ`. -/
noncomputable def indepVel {m k : ℕ} (q : ℝ → Fin (m + k) → ℝ) (t : ℝ) : Fin m → ℝ :=
  fun r ↦ deriv (fun s ↦ q s (Fin.castAdd k r)) t

/-- Last `k` (dependent) generalized velocities along `q : ℝ → Fin (m + k) → ℝ`. -/
noncomputable def depVel {m k : ℕ} (q : ℝ → Fin (m + k) → ℝ) (t : ℝ) : Fin k → ℝ :=
  fun ν ↦ deriv (fun s ↦ q s (Fin.natAdd m ν)) t

/-- Generalized accelerations of the `m` independent coordinates along `q`. -/
noncomputable def indepAccel {m k : ℕ} (q : ℝ → Fin (m + k) → ℝ) (t : ℝ) : Fin m → ℝ :=
  fun r ↦ deriv (fun s ↦ indepVel q s r) t

/-- Reduced phase-time point `((q(t), indepVel q t), t)` along `q`. -/
noncomputable def phasePoint {m k : ℕ} (q : ℝ → Fin (m + k) → ℝ) (t : ℝ) : PhaseTime (m + k) m :=
  ((q t, indepVel q t), t)

/-- Full unconstrained phase-time point `((q(t), q'(t)), t)` along `q : ℝ → Fin n → ℝ`. -/
noncomputable def fullPhasePoint {n : ℕ} (q : ℝ → Fin n → ℝ) (t : ℝ) : PhaseTime n n :=
  ((q t, fun j ↦ deriv (fun s ↦ q s j) t), t)

/-- Trajectory `q` satisfies explicit kinematic constraints `α` on `I ⊆ ℝ`. -/
def SatisfiesConstraints {m k : ℕ} (α : Fin k → PhaseTime (m + k) m → ℝ)
    (q : ℝ → Fin (m + k) → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ ν : Fin k, depVel q t ν = α ν (phasePoint q t)

section TrajAPI
variable {m k n : ℕ} (q : ℝ → Fin (m + k) → ℝ) (q' : ℝ → Fin n → ℝ) (t : ℝ)

/-- Definitional formula for `indepVel`. -/
theorem indepVel_def :
    indepVel q t = fun r ↦ deriv (fun s ↦ q s (Fin.castAdd k r)) t := by rfl

@[simp, grind =] theorem indepVel_apply (r : Fin m) :
    indepVel q t r = deriv (fun s ↦ q s (Fin.castAdd k r)) t := by rfl

/-- Definitional formula for `depVel`. -/
theorem depVel_def :
    depVel q t = fun ν ↦ deriv (fun s ↦ q s (Fin.natAdd m ν)) t := by rfl

@[simp, grind =] theorem depVel_apply (ν : Fin k) :
    depVel q t ν = deriv (fun s ↦ q s (Fin.natAdd m ν)) t := by rfl

/-- Definitional formula for `indepAccel`. -/
theorem indepAccel_def :
    indepAccel q t = fun r ↦ deriv (fun s ↦ indepVel q s r) t := by rfl

@[simp, grind =] theorem indepAccel_apply (r : Fin m) :
    indepAccel q t r = deriv (fun s ↦ deriv (fun u ↦ q u (Fin.castAdd k r)) s) t := by rfl

/-- Definitional formula for `phasePoint`. -/
theorem phasePoint_def : phasePoint q t = ((q t, indepVel q t), t) := by rfl

@[simp, grind =] theorem phasePoint_fst_fst : (phasePoint q t).1.1 = q t := by rfl
@[simp, grind =] theorem phasePoint_fst_snd : (phasePoint q t).1.2 = indepVel q t := by rfl
@[simp, grind =] theorem phasePoint_snd : (phasePoint q t).2 = t := by rfl

/-- Definitional formula for `fullPhasePoint`. -/
theorem fullPhasePoint_def :
    fullPhasePoint q' t = ((q' t, fun j ↦ deriv (fun s ↦ q' s j) t), t) := by rfl

@[simp, grind =] theorem fullPhasePoint_fst_fst : (fullPhasePoint q' t).1.1 = q' t := by rfl

@[simp, grind =] theorem fullPhasePoint_fst_snd (j : Fin n) :
    (fullPhasePoint q' t).1.2 j = deriv (fun s ↦ q' s j) t := by rfl

@[simp, grind =] theorem fullPhasePoint_snd : (fullPhasePoint q' t).2 = t := by rfl

/-- Definitional formula for `SatisfiesConstraints`. -/
theorem satisfiesConstraints_def (α : Fin k → PhaseTime (m + k) m → ℝ) (I : Set ℝ) :
    SatisfiesConstraints α q I =
      (∀ t ∈ I, ∀ ν : Fin k, depVel q t ν = α ν (phasePoint q t)) := by rfl

@[simp, grind =] theorem satisfiesConstraints_iff (α : Fin k → PhaseTime (m + k) m → ℝ)
    (I : Set ℝ) : SatisfiesConstraints α q I ↔ ∀ t ∈ I, ∀ ν : Fin k,
      deriv (fun s ↦ q s (Fin.natAdd m ν)) t = α ν (phasePoint q t) := by
  exact Iff.rfl

end TrajAPI

/-- Time derivative of a differentiable trajectory split via `liftVel`. -/
theorem hasDerivAt_traj_liftVel {m k : ℕ} {q : ℝ → Fin (m + k) → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) : HasDerivAt q (liftVel (indepVel q t) (depVel q t)) t := by
  rw [hasDerivAt_pi]; refine Fin.addCases (fun r ↦ ?_) (fun ν ↦ ?_)
  · simpa using (differentiableAt_pi.mp hq (Fin.castAdd k r)).hasDerivAt
  · simpa using (differentiableAt_pi.mp hq (Fin.natAdd m ν)).hasDerivAt

/-- Formula for `deriv q t` split via `liftVel`. -/
theorem deriv_traj_eq_liftVel {m k : ℕ} {q : ℝ → Fin (m + k) → ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) : deriv q t = liftVel (indepVel q t) (depVel q t) :=
  (hasDerivAt_traj_liftVel hq).deriv

/-- Time derivative of a constrained trajectory expressed solely via `α`. -/
theorem hasDerivAt_traj_of_satisfiesConstraints {m k : ℕ}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hq : DifferentiableAt ℝ q t) (hcon : SatisfiesConstraints α q I) (ht : t ∈ I) :
    HasDerivAt q (liftVel (indepVel q t) (fun ν ↦ α ν (phasePoint q t))) t := by
  simpa [show depVel q t = fun ν ↦ α ν (phasePoint q t) from funext fun ν ↦ hcon t ht ν] using
    hasDerivAt_traj_liftVel hq

/-- Full phase point expressed from `phasePoint` under `SatisfiesConstraints`. -/
theorem fullPhasePoint_eq_of_satisfiesConstraints {m k : ℕ}
    {α : Fin k → PhaseTime (m + k) m → ℝ} {q : ℝ → Fin (m + k) → ℝ} {I : Set ℝ} {t : ℝ}
    (hcon : SatisfiesConstraints α q I) (ht : t ∈ I) :
    fullPhasePoint q t = ((q t, liftVel (indepVel q t) (fun ν ↦ α ν (phasePoint q t))), t) := by
  rw [fullPhasePoint_def]; congr 2; ext j
  exact Fin.addCases (fun _ ↦ by simp) (fun ν ↦ by simpa using hcon t ht ν) j

/-! ### Partial derivative operators on configuration-time and phase-time spaces -/

section PartialDerivs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Partial derivative with respect to the `j`-th configuration coordinate on `ConfigTime n`. -/
noncomputable def partialQ {n : ℕ} (g : ConfigTime n → E) (j : Fin n) (p : ConfigTime n) : E :=
  fderiv ℝ g p (Pi.single j 1, 0)

/-- Partial derivative with respect to time on `ConfigTime n`. -/
noncomputable def partialT {n : ℕ} (g : ConfigTime n → E) (p : ConfigTime n) : E :=
  fderiv ℝ g p (0, 1)

/-- Partial derivative with respect to the `j`-th configuration coordinate on `PhaseTime n m`. -/
noncomputable def phasePartialQ {n m : ℕ} (F : PhaseTime n m → E) (j : Fin n)
    (p : PhaseTime n m) : E := fderiv ℝ F p ((Pi.single j 1, 0), 0)

/-- Partial derivative with respect to the `r`-th velocity variable on `PhaseTime n m`. -/
noncomputable def phasePartialV {n m : ℕ} (F : PhaseTime n m → E) (r : Fin m)
    (p : PhaseTime n m) : E := fderiv ℝ F p ((0, Pi.single r 1), 0)

/-- Partial derivative with respect to time on `PhaseTime n m`. -/
noncomputable def phasePartialT {n m : ℕ} (F : PhaseTime n m → E) (p : PhaseTime n m) : E :=
  fderiv ℝ F p ((0, 0), 1)

section PartialDef
variable {n m : ℕ} (g : ConfigTime n → E) (F : PhaseTime n m → E)

/-- Definitional formula for `partialQ`. -/
theorem partialQ_def (j : Fin n) :
    partialQ g j = fun p ↦ fderiv ℝ g p (Pi.single j 1, 0) := by rfl

/-- Evaluation formula for `partialQ`. -/
theorem partialQ_apply (j : Fin n) (p : ConfigTime n) :
    partialQ g j p = fderiv ℝ g p (Pi.single j 1, 0) := by rfl

/-- Definitional formula for `partialT`. -/
theorem partialT_def : partialT g = fun p ↦ fderiv ℝ g p (0, 1) := by rfl

/-- Evaluation formula for `partialT`. -/
theorem partialT_apply (p : ConfigTime n) : partialT g p = fderiv ℝ g p (0, 1) := by rfl

/-- Definitional formula for `phasePartialQ`. -/
theorem phasePartialQ_def (j : Fin n) :
    phasePartialQ F j = fun p ↦ fderiv ℝ F p ((Pi.single j 1, 0), 0) := by rfl

/-- Evaluation formula for `phasePartialQ`. -/
theorem phasePartialQ_apply (j : Fin n) (p : PhaseTime n m) :
    phasePartialQ F j p = fderiv ℝ F p ((Pi.single j 1, 0), 0) := by rfl

/-- Definitional formula for `phasePartialV`. -/
theorem phasePartialV_def (r : Fin m) :
    phasePartialV F r = fun p ↦ fderiv ℝ F p ((0, Pi.single r 1), 0) := by rfl

/-- Evaluation formula for `phasePartialV`. -/
theorem phasePartialV_apply (r : Fin m) (p : PhaseTime n m) :
    phasePartialV F r p = fderiv ℝ F p ((0, Pi.single r 1), 0) := by rfl

/-- Definitional formula for `phasePartialT`. -/
theorem phasePartialT_def : phasePartialT F = fun p ↦ fderiv ℝ F p ((0, 0), 1) := by rfl

/-- Evaluation formula for `phasePartialT`. -/
theorem phasePartialT_apply (p : PhaseTime n m) :
    phasePartialT F p = fderiv ℝ F p ((0, 0), 1) := by rfl

end PartialDef

/-! #### Coordinate evaluation and linearity rules -/

section Ops
variable {n m : ℕ}

@[simp] theorem partialQ_const (c : E) (j : Fin n) (p : ConfigTime n) :
    partialQ (fun _ : ConfigTime n ↦ c) j p = 0 := by simp [partialQ_apply]
@[simp] theorem partialT_const (c : E) (p : ConfigTime n) :
    partialT (fun _ : ConfigTime n ↦ c) p = 0 := by simp [partialT_apply]
@[simp] theorem phasePartialQ_const (c : E) (j : Fin n) (p : PhaseTime n m) :
    phasePartialQ (fun _ : PhaseTime n m ↦ c) j p = 0 := by simp [phasePartialQ_apply]
@[simp] theorem phasePartialV_const (c : E) (r : Fin m) (p : PhaseTime n m) :
    phasePartialV (fun _ : PhaseTime n m ↦ c) r p = 0 := by simp [phasePartialV_apply]
@[simp] theorem phasePartialT_const (c : E) (p : PhaseTime n m) :
    phasePartialT (fun _ : PhaseTime n m ↦ c) p = 0 := by simp [phasePartialT_apply]

private abbrev cfgCoordCLM (i : Fin n) : ConfigTime n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ)
private abbrev phQCoordCLM (i : Fin n) : PhaseTime n m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
    (ContinuousLinearMap.fst ℝ ((Fin n → ℝ) × (Fin m → ℝ)) ℝ))
private abbrev phVCoordCLM (r : Fin m) : PhaseTime n m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj r).comp ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
    (ContinuousLinearMap.fst ℝ ((Fin n → ℝ) × (Fin m → ℝ)) ℝ))
private abbrev phSndCLM (n m : ℕ) : PhaseTime n m →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ((Fin n → ℝ) × (Fin m → ℝ)) ℝ
private lemma fderiv_clm_apply {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] (L : P →L[ℝ] Q) (p w : P) :
    fderiv ℝ L p w = L w := by rw [L.hasFDerivAt.fderiv]

@[simp] theorem partialQ_coord (i j : Fin n) (p : ConfigTime n) :
    partialQ (fun x : ConfigTime n ↦ x.1 i) j p = if j = i then 1 else 0 := by
  change fderiv ℝ (cfgCoordCLM i) p _ = _
  rw [fderiv_clm_apply]; simp [Pi.single_apply, eq_comm]

@[simp, grind =] theorem partialQ_time (j : Fin n) (p : ConfigTime n) :
    partialQ (fun x : ConfigTime n ↦ x.2) j p = 0 :=
  fderiv_clm_apply (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ) p _

@[simp] theorem partialT_coord (i : Fin n) (p : ConfigTime n) :
    partialT (fun x : ConfigTime n ↦ x.1 i) p = 0 := fderiv_clm_apply (cfgCoordCLM i) p _

@[simp, grind =] theorem partialT_time (p : ConfigTime n) :
    partialT (fun x : ConfigTime n ↦ x.2) p = 1 :=
  fderiv_clm_apply (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ) p _

@[simp] theorem phasePartialQ_coord (i j : Fin n) (p : PhaseTime n m) :
    phasePartialQ (fun x : PhaseTime n m ↦ x.1.1 i) j p = if j = i then 1 else 0 := by
  change fderiv ℝ (phQCoordCLM (m := m) i) p _ = _
  rw [fderiv_clm_apply]; simp [Pi.single_apply, eq_comm]

@[simp] theorem phasePartialQ_vel (r : Fin m) (j : Fin n) (p : PhaseTime n m) :
    phasePartialQ (fun x : PhaseTime n m ↦ x.1.2 r) j p = 0 :=
  fderiv_clm_apply (phVCoordCLM (n := n) r) p _

@[simp, grind =] theorem phasePartialQ_time (j : Fin n) (p : PhaseTime n m) :
    phasePartialQ (fun x : PhaseTime n m ↦ x.2) j p = 0 := fderiv_clm_apply (phSndCLM n m) p _

@[simp] theorem phasePartialV_coord (i : Fin n) (r : Fin m) (p : PhaseTime n m) :
    phasePartialV (fun x : PhaseTime n m ↦ x.1.1 i) r p = 0 :=
  fderiv_clm_apply (phQCoordCLM (m := m) i) p _

@[simp] theorem phasePartialV_vel (s r : Fin m) (p : PhaseTime n m) :
    phasePartialV (fun x : PhaseTime n m ↦ x.1.2 s) r p = if r = s then 1 else 0 := by
  change fderiv ℝ (phVCoordCLM (n := n) s) p _ = _
  rw [fderiv_clm_apply]; simp [Pi.single_apply, eq_comm]

@[simp, grind =] theorem phasePartialV_time (r : Fin m) (p : PhaseTime n m) :
    phasePartialV (fun x : PhaseTime n m ↦ x.2) r p = 0 := fderiv_clm_apply (phSndCLM n m) p _

@[simp] theorem phasePartialT_coord (i : Fin n) (p : PhaseTime n m) :
    phasePartialT (fun x : PhaseTime n m ↦ x.1.1 i) p = 0 :=
  fderiv_clm_apply (phQCoordCLM (m := m) i) p _

@[simp] theorem phasePartialT_vel (r : Fin m) (p : PhaseTime n m) :
    phasePartialT (fun x : PhaseTime n m ↦ x.1.2 r) p = 0 :=
  fderiv_clm_apply (phVCoordCLM (n := n) r) p _

@[simp, grind =] theorem phasePartialT_time (p : PhaseTime n m) :
    phasePartialT (fun x : PhaseTime n m ↦ x.2) p = 1 := fderiv_clm_apply (phSndCLM n m) p _

private def configProjCLM (n m : ℕ) : PhaseTime n m →L[ℝ] ConfigTime n :=
  ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
    (ContinuousLinearMap.fst ℝ ((Fin n → ℝ) × (Fin m → ℝ)) ℝ)).prod
    (ContinuousLinearMap.snd ℝ ((Fin n → ℝ) × (Fin m → ℝ)) ℝ)

private lemma fderiv_comp_configProj (g : ConfigTime n → E) (p : PhaseTime n m) :
    fderiv ℝ (fun x : PhaseTime n m ↦ g (x.1.1, x.2)) p =
      (fderiv ℝ g (p.1.1, p.2)).comp (configProjCLM n m) := by
  by_cases hg : DifferentiableAt ℝ g (p.1.1, p.2)
  · exact (hg.hasFDerivAt.comp p (configProjCLM n m).hasFDerivAt).fderiv
  · have hnot : ¬ DifferentiableAt ℝ (fun x : PhaseTime n m ↦ g (x.1.1, x.2)) p := by
      intro hcomp; let ι : ConfigTime n → PhaseTime n m := fun y ↦ ((y.1, p.1.2), y.2)
      have hι : DifferentiableAt ℝ ι (p.1.1, p.2) := by fun_prop
      exact hg (by simpa [Function.comp_def, ι] using hcomp.comp (p.1.1, p.2) hι)
    simp [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hnot]

@[simp] theorem phasePartialV_comp_configTime (g : ConfigTime n → E) (r : Fin m)
    (p : PhaseTime n m) : phasePartialV (fun x : PhaseTime n m ↦ g (x.1.1, x.2)) r p = 0 := by
  rw [phasePartialV_apply, fderiv_comp_configProj]
  have hz : configProjCLM n m ((0, Pi.single r (1 : ℝ)), (0 : ℝ)) = 0 := rfl
  simp only [ContinuousLinearMap.comp_apply, hz, map_zero]

@[simp] theorem phasePartialQ_comp_configTime (g : ConfigTime n → E) (j : Fin n)
    (p : PhaseTime n m) :
    phasePartialQ (fun x : PhaseTime n m ↦ g (x.1.1, x.2)) j p = partialQ g j (p.1.1, p.2) := by
  rw [phasePartialQ_apply, fderiv_comp_configProj, partialQ_apply]; rfl

@[simp] theorem phasePartialT_comp_configTime (g : ConfigTime n → E) (p : PhaseTime n m) :
    phasePartialT (fun x : PhaseTime n m ↦ g (x.1.1, x.2)) p = partialT g (p.1.1, p.2) := by
  rw [phasePartialT_apply, fderiv_comp_configProj, partialT_apply]; rfl

private lemma fderiv_comp_time (c : ℝ → E) (p : PhaseTime n m) :
    fderiv ℝ (fun x : PhaseTime n m ↦ c x.2) p =
      (fderiv ℝ c p.2).comp (ContinuousLinearMap.snd ℝ ((Fin n → ℝ) × (Fin m → ℝ)) ℝ) := by
  by_cases hc : DifferentiableAt ℝ c p.2
  · exact (hc.hasFDerivAt.comp p
      (ContinuousLinearMap.snd ℝ ((Fin n → ℝ) × (Fin m → ℝ)) ℝ).hasFDerivAt).fderiv
  · have hnot : ¬ DifferentiableAt ℝ (fun x : PhaseTime n m ↦ c x.2) p := by
      intro hcomp; let ι : ℝ → PhaseTime n m := fun t ↦ (p.1, t)
      have hι : DifferentiableAt ℝ ι p.2 := by fun_prop
      exact hc (by simpa [Function.comp_def, ι] using hcomp.comp p.2 hι)
    simp [fderiv_zero_of_not_differentiableAt hc, fderiv_zero_of_not_differentiableAt hnot]

@[simp] theorem phasePartialQ_comp_time (c : ℝ → E) (j : Fin n) (p : PhaseTime n m) :
    phasePartialQ (fun x : PhaseTime n m ↦ c x.2) j p = 0 := by
  rw [phasePartialQ_apply, fderiv_comp_time]; simp

@[simp] theorem phasePartialV_comp_time (c : ℝ → E) (r : Fin m) (p : PhaseTime n m) :
    phasePartialV (fun x : PhaseTime n m ↦ c x.2) r p = 0 := by
  rw [phasePartialV_apply, fderiv_comp_time]; simp

@[simp] theorem phasePartialT_comp_time (c : ℝ → E) (p : PhaseTime n m) :
    phasePartialT (fun x : PhaseTime n m ↦ c x.2) p = deriv c p.2 := by
  rw [phasePartialT_apply, fderiv_comp_time]; exact fderiv_apply_one_eq_deriv

end Ops

section DirDeriv
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f g : P → E} {u v : P → ℝ} {p w : P}

private lemma fderiv_dir_line (w : P) (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t : ℝ ↦ f (p + t • w)) (fderiv ℝ f p w) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p) (by simp)
private lemma fderiv_dir_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun x ↦ f x + g x) p w = fderiv ℝ f p w + fderiv ℝ g p w :=
  (fderiv_dir_line w (hf.add hg)).unique ((fderiv_dir_line w hf).add (fderiv_dir_line w hg))
private lemma fderiv_dir_sub (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    fderiv ℝ (fun x ↦ f x - g x) p w = fderiv ℝ f p w - fderiv ℝ g p w :=
  (fderiv_dir_line w (hf.sub hg)).unique ((fderiv_dir_line w hf).sub (fderiv_dir_line w hg))
private lemma fderiv_dir_neg (f : P → E) (p w : P) :
    fderiv ℝ (fun x ↦ -f x) p w = -fderiv ℝ f p w := by
  change fderiv ℝ (-f) p w = -fderiv ℝ f p w; rw [fderiv_neg]; rfl
private lemma fderiv_dir_const_smul (c : ℝ) (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun x ↦ c • f x) p w = c • fderiv ℝ f p w :=
  (fderiv_dir_line w (hf.const_smul c)).unique ((fderiv_dir_line w hf).const_smul c)
private lemma fderiv_dir_mul (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    fderiv ℝ (fun x ↦ u x * v x) p w = fderiv ℝ u p w * v p + u p * fderiv ℝ v p w := by
  rw [show (fun x ↦ u x * v x) = (fun x ↦ u x • v x) from rfl, fderiv_fun_smul hu hv]
  simp [smul_eq_mul, add_comm, mul_comm]
private lemma fderiv_dir_sum {ι : Type*} {s : Finset ι} {f : ι → P → E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    fderiv ℝ (fun x ↦ ∑ i ∈ s, f i x) p w = ∑ i ∈ s, fderiv ℝ (f i) p w := by
  have hsum : HasFDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, fderiv ℝ (f i) p) p := by
    convert HasFDerivAt.sum fun i hi ↦ (hf i hi).hasFDerivAt using 1; ext x; simp
  rw [hsum.fderiv]; simp
private lemma fderiv_dir_div (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (hvp : v p ≠ 0) : fderiv ℝ (fun x ↦ u x / v x) p w =
      (fderiv ℝ u p w * v p - u p * fderiv ℝ v p w) / (v p) ^ 2 := by
  have hd : DifferentiableAt ℝ (fun x ↦ u x / v x) p := by
    simp only [div_eq_mul_inv]; exact hu.mul (hv.inv hvp)
  simpa using (fderiv_dir_line w hd).unique
    ((fderiv_dir_line w hu).fun_div (fderiv_dir_line w hv) (by simpa using hvp))
private lemma fderiv_dir_sq (hu : DifferentiableAt ℝ u p) :
    fderiv ℝ (fun x ↦ (u x) ^ 2) p w = 2 * u p * fderiv ℝ u p w := by
  simp only [sq]; rw [fderiv_dir_mul hu hu]; ring
private lemma fderiv_dir_sqrt (hu : DifferentiableAt ℝ u p) (hup : u p ≠ 0) :
    fderiv ℝ (fun x ↦ Real.sqrt (u x)) p w = fderiv ℝ u p w / (2 * Real.sqrt (u p)) := by
  have hc : HasFDerivAt (fun x ↦ Real.sqrt (u x))
      ((1 / (2 * Real.sqrt (u p))) • fderiv ℝ u p) p := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hup).comp_hasFDerivAt p hu.hasFDerivAt
  rw [hc.fderiv]; simp [div_eq_mul_inv, mul_comm]

end DirDeriv

section ConfigLin
variable {n : ℕ} {f g : ConfigTime n → E} {u v : ConfigTime n → ℝ} {p : ConfigTime n}

/-- Additivity of `partialQ`. -/
theorem partialQ_add (j : Fin n) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialQ (fun x ↦ f x + g x) j p = partialQ f j p + partialQ g j p := fderiv_dir_add hf hg
/-- Linearity of `partialQ` under subtraction. -/
theorem partialQ_sub (j : Fin n) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialQ (fun x ↦ f x - g x) j p = partialQ f j p - partialQ g j p := fderiv_dir_sub hf hg
@[simp] theorem partialQ_neg (f : ConfigTime n → E) (j : Fin n) (p : ConfigTime n) :
    partialQ (fun x ↦ -f x) j p = -partialQ f j p := fderiv_dir_neg f p _
/-- Scalar homogeneity of `partialQ`. -/
theorem partialQ_const_smul (c : ℝ) (j : Fin n) (hf : DifferentiableAt ℝ f p) :
    partialQ (fun x ↦ c • f x) j p = c • partialQ f j p := fderiv_dir_const_smul c hf
/-- Scalar multiplication rule for `partialQ`. -/
theorem partialQ_const_mul (c : ℝ) (j : Fin n) (hu : DifferentiableAt ℝ u p) :
    partialQ (fun x ↦ c * u x) j p = c * partialQ u j p := fderiv_dir_const_smul c hu
/-- Product rule for `partialQ`. -/
theorem partialQ_mul (j : Fin n) (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    partialQ (fun x ↦ u x * v x) j p = partialQ u j p * v p + u p * partialQ v j p :=
  fderiv_dir_mul hu hv
/-- Finite sum rule for `partialQ`. -/
theorem partialQ_sum {ι : Type*} {s : Finset ι} {f : ι → ConfigTime n → E}
    (j : Fin n) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    partialQ (fun x ↦ ∑ i ∈ s, f i x) j p = ∑ i ∈ s, partialQ (f i) j p := fderiv_dir_sum hf
/-- Quotient rule for `partialQ`. -/
theorem partialQ_div (j : Fin n) (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p)
    (hvp : v p ≠ 0) :
    partialQ (fun x ↦ u x / v x) j p = (partialQ u j p * v p - u p * partialQ v j p) / (v p) ^ 2 :=
  fderiv_dir_div hu hv hvp
/-- Square rule for `partialQ`. -/
theorem partialQ_sq (j : Fin n) (hu : DifferentiableAt ℝ u p) :
    partialQ (fun x ↦ (u x) ^ 2) j p = 2 * u p * partialQ u j p := fderiv_dir_sq hu

/-- Additivity of `partialT`. -/
theorem partialT_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialT (fun x ↦ f x + g x) p = partialT f p + partialT g p := fderiv_dir_add hf hg
/-- Linearity of `partialT` under subtraction. -/
theorem partialT_sub (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialT (fun x ↦ f x - g x) p = partialT f p - partialT g p := fderiv_dir_sub hf hg
@[simp] theorem partialT_neg (f : ConfigTime n → E) (p : ConfigTime n) :
    partialT (fun x ↦ -f x) p = -partialT f p := fderiv_dir_neg f p _
/-- Scalar homogeneity of `partialT`. -/
theorem partialT_const_smul (c : ℝ) (hf : DifferentiableAt ℝ f p) :
    partialT (fun x ↦ c • f x) p = c • partialT f p := fderiv_dir_const_smul c hf
/-- Scalar multiplication rule for `partialT`. -/
theorem partialT_const_mul (c : ℝ) (hu : DifferentiableAt ℝ u p) :
    partialT (fun x ↦ c * u x) p = c * partialT u p := fderiv_dir_const_smul c hu
/-- Product rule for `partialT`. -/
theorem partialT_mul (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    partialT (fun x ↦ u x * v x) p = partialT u p * v p + u p * partialT v p := fderiv_dir_mul hu hv
/-- Finite sum rule for `partialT`. -/
theorem partialT_sum {ι : Type*} {s : Finset ι} {f : ι → ConfigTime n → E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    partialT (fun x ↦ ∑ i ∈ s, f i x) p = ∑ i ∈ s, partialT (f i) p := fderiv_dir_sum hf
/-- Quotient rule for `partialT`. -/
theorem partialT_div (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (hvp : v p ≠ 0) :
    partialT (fun x ↦ u x / v x) p = (partialT u p * v p - u p * partialT v p) / (v p) ^ 2 :=
  fderiv_dir_div hu hv hvp
/-- Square rule for `partialT`. -/
theorem partialT_sq (hu : DifferentiableAt ℝ u p) :
    partialT (fun x ↦ (u x) ^ 2) p = 2 * u p * partialT u p := fderiv_dir_sq hu

end ConfigLin

section PhaseLin
variable {n m : ℕ} {F G : PhaseTime n m → E} {U V : PhaseTime n m → ℝ} {p : PhaseTime n m}

/-- Additivity of `phasePartialQ`. -/
theorem phasePartialQ_add (j : Fin n) (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    phasePartialQ (fun x ↦ F x + G x) j p = phasePartialQ F j p + phasePartialQ G j p :=
  fderiv_dir_add hF hG
/-- Subtraction rule for `phasePartialQ`. -/
theorem phasePartialQ_sub (j : Fin n) (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    phasePartialQ (fun x ↦ F x - G x) j p = phasePartialQ F j p - phasePartialQ G j p :=
  fderiv_dir_sub hF hG
@[simp] theorem phasePartialQ_neg (F : PhaseTime n m → E) (j : Fin n) (p : PhaseTime n m) :
    phasePartialQ (fun x ↦ -F x) j p = -phasePartialQ F j p := fderiv_dir_neg F p _
/-- Scalar homogeneity of `phasePartialQ`. -/
theorem phasePartialQ_const_smul (c : ℝ) (j : Fin n) (hF : DifferentiableAt ℝ F p) :
    phasePartialQ (fun x ↦ c • F x) j p = c • phasePartialQ F j p := fderiv_dir_const_smul c hF
/-- Scalar multiplication rule for `phasePartialQ`. -/
theorem phasePartialQ_const_mul (c : ℝ) (j : Fin n) (hU : DifferentiableAt ℝ U p) :
    phasePartialQ (fun x ↦ c * U x) j p = c * phasePartialQ U j p := fderiv_dir_const_smul c hU
/-- Product rule for `phasePartialQ`. -/
theorem phasePartialQ_mul (j : Fin n) (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p) :
    phasePartialQ (fun x ↦ U x * V x) j p = phasePartialQ U j p * V p + U p * phasePartialQ V j p :=
  fderiv_dir_mul hU hV
/-- Finite sum rule for `phasePartialQ`. -/
theorem phasePartialQ_sum {ι : Type*} {s : Finset ι} {F : ι → PhaseTime n m → E} (j : Fin n)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) p) :
    phasePartialQ (fun x ↦ ∑ i ∈ s, F i x) j p = ∑ i ∈ s, phasePartialQ (F i) j p :=
  fderiv_dir_sum hF
/-- Quotient rule for `phasePartialQ`. -/
theorem phasePartialQ_div (j : Fin n) (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p)
    (hVp : V p ≠ 0) : phasePartialQ (fun x ↦ U x / V x) j p =
      (phasePartialQ U j p * V p - U p * phasePartialQ V j p) / (V p) ^ 2 :=
  fderiv_dir_div hU hV hVp
/-- Square rule for `phasePartialQ`. -/
theorem phasePartialQ_sq (j : Fin n) (hU : DifferentiableAt ℝ U p) :
    phasePartialQ (fun x ↦ (U x) ^ 2) j p = 2 * U p * phasePartialQ U j p := fderiv_dir_sq hU
/-- Square-root rule for `phasePartialQ`. -/
theorem phasePartialQ_sqrt (j : Fin n) (hU : DifferentiableAt ℝ U p) (hUp : U p ≠ 0) :
    phasePartialQ (fun x ↦ Real.sqrt (U x)) j p =
      phasePartialQ U j p / (2 * Real.sqrt (U p)) := fderiv_dir_sqrt hU hUp

/-- Additivity of `phasePartialV`. -/
theorem phasePartialV_add (r : Fin m) (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    phasePartialV (fun x ↦ F x + G x) r p = phasePartialV F r p + phasePartialV G r p :=
  fderiv_dir_add hF hG
/-- Subtraction rule for `phasePartialV`. -/
theorem phasePartialV_sub (r : Fin m) (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    phasePartialV (fun x ↦ F x - G x) r p = phasePartialV F r p - phasePartialV G r p :=
  fderiv_dir_sub hF hG
@[simp] theorem phasePartialV_neg (F : PhaseTime n m → E) (r : Fin m) (p : PhaseTime n m) :
    phasePartialV (fun x ↦ -F x) r p = -phasePartialV F r p := fderiv_dir_neg F p _
/-- Scalar homogeneity of `phasePartialV`. -/
theorem phasePartialV_const_smul (c : ℝ) (r : Fin m) (hF : DifferentiableAt ℝ F p) :
    phasePartialV (fun x ↦ c • F x) r p = c • phasePartialV F r p := fderiv_dir_const_smul c hF
/-- Scalar multiplication rule for `phasePartialV`. -/
theorem phasePartialV_const_mul (c : ℝ) (r : Fin m) (hU : DifferentiableAt ℝ U p) :
    phasePartialV (fun x ↦ c * U x) r p = c * phasePartialV U r p := fderiv_dir_const_smul c hU
/-- Product rule for `phasePartialV`. -/
theorem phasePartialV_mul (r : Fin m) (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p) :
    phasePartialV (fun x ↦ U x * V x) r p = phasePartialV U r p * V p + U p * phasePartialV V r p :=
  fderiv_dir_mul hU hV
/-- Finite sum rule for `phasePartialV`. -/
theorem phasePartialV_sum {ι : Type*} {s : Finset ι} {F : ι → PhaseTime n m → E} (r : Fin m)
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) p) :
    phasePartialV (fun x ↦ ∑ i ∈ s, F i x) r p = ∑ i ∈ s, phasePartialV (F i) r p :=
  fderiv_dir_sum hF
/-- Quotient rule for `phasePartialV`. -/
theorem phasePartialV_div (r : Fin m) (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p)
    (hVp : V p ≠ 0) : phasePartialV (fun x ↦ U x / V x) r p =
      (phasePartialV U r p * V p - U p * phasePartialV V r p) / (V p) ^ 2 :=
  fderiv_dir_div hU hV hVp
/-- Square rule for `phasePartialV`. -/
theorem phasePartialV_sq (r : Fin m) (hU : DifferentiableAt ℝ U p) :
    phasePartialV (fun x ↦ (U x) ^ 2) r p = 2 * U p * phasePartialV U r p := fderiv_dir_sq hU
/-- Square-root rule for `phasePartialV`. -/
theorem phasePartialV_sqrt (r : Fin m) (hU : DifferentiableAt ℝ U p) (hUp : U p ≠ 0) :
    phasePartialV (fun x ↦ Real.sqrt (U x)) r p =
      phasePartialV U r p / (2 * Real.sqrt (U p)) := fderiv_dir_sqrt hU hUp

/-- Additivity of `phasePartialT`. -/
theorem phasePartialT_add (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    phasePartialT (fun x ↦ F x + G x) p = phasePartialT F p + phasePartialT G p :=
  fderiv_dir_add hF hG
/-- Subtraction rule for `phasePartialT`. -/
theorem phasePartialT_sub (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    phasePartialT (fun x ↦ F x - G x) p = phasePartialT F p - phasePartialT G p :=
  fderiv_dir_sub hF hG
@[simp] theorem phasePartialT_neg (F : PhaseTime n m → E) (p : PhaseTime n m) :
    phasePartialT (fun x ↦ -F x) p = -phasePartialT F p := fderiv_dir_neg F p _
/-- Scalar homogeneity of `phasePartialT`. -/
theorem phasePartialT_const_smul (c : ℝ) (hF : DifferentiableAt ℝ F p) :
    phasePartialT (fun x ↦ c • F x) p = c • phasePartialT F p := fderiv_dir_const_smul c hF
/-- Scalar multiplication rule for `phasePartialT`. -/
theorem phasePartialT_const_mul (c : ℝ) (hU : DifferentiableAt ℝ U p) :
    phasePartialT (fun x ↦ c * U x) p = c * phasePartialT U p := fderiv_dir_const_smul c hU
/-- Product rule for `phasePartialT`. -/
theorem phasePartialT_mul (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p) :
    phasePartialT (fun x ↦ U x * V x) p = phasePartialT U p * V p + U p * phasePartialT V p :=
  fderiv_dir_mul hU hV
/-- Finite sum rule for `phasePartialT`. -/
theorem phasePartialT_sum {ι : Type*} {s : Finset ι} {F : ι → PhaseTime n m → E}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) p) :
    phasePartialT (fun x ↦ ∑ i ∈ s, F i x) p = ∑ i ∈ s, phasePartialT (F i) p := fderiv_dir_sum hF
/-- Quotient rule for `phasePartialT`. -/
theorem phasePartialT_div (hU : DifferentiableAt ℝ U p) (hV : DifferentiableAt ℝ V p)
    (hVp : V p ≠ 0) : phasePartialT (fun x ↦ U x / V x) p =
      (phasePartialT U p * V p - U p * phasePartialT V p) / (V p) ^ 2 := fderiv_dir_div hU hV hVp
/-- Square rule for `phasePartialT`. -/
theorem phasePartialT_sq (hU : DifferentiableAt ℝ U p) :
    phasePartialT (fun x ↦ (U x) ^ 2) p = 2 * U p * phasePartialT U p := fderiv_dir_sq hU
/-- Square-root rule for `phasePartialT`. -/
theorem phasePartialT_sqrt (hU : DifferentiableAt ℝ U p) (hUp : U p ≠ 0) :
    phasePartialT (fun x ↦ Real.sqrt (U x)) p =
      phasePartialT U p / (2 * Real.sqrt (U p)) := fderiv_dir_sqrt hU hUp

end PhaseLin

end PartialDerivs

end

end Papers.arxiv_2107_04595

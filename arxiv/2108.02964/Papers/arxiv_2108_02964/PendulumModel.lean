module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Domenici, Cinzia Bernardeschi, "A
   Logic Theory Pattern for Linearized Control Systems", arXiv:2108.02964 (v1),
   https://arxiv.org/abs/2108.02964, DOI: https://doi.org/10.4204/EPTCS.338.7. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_02964.Defs

/-!
# Rigid Pendulum System Model, Restrictions, and Linearizations (`arXiv:2108.02964v1`)

Physical benchmark and errata-counterexample instances of `RigidPendulum`, second-order forced and
free pendulum ODEs, state-space generating functions `pendulumGF1` and `pendulumGF2`, equilibria
`P₁ = (0, 0)` and `P₂ = (π, 0)`, single-variable coordinate restrictions and their derivatives,
declared partial derivatives, and Jacobian linearizations at `P₁` and `P₂` from Domenici and
Bernardeschi, *A Logic Theory Pattern for Linearized Control Systems* (`arXiv:2108.02964v1`,
EPTCS 338, 2021, Sections 3, 4.1, 4.3, and 5).

## Main declarations

* **Physical benchmark and counterexample instances**: `earthUnderdampedPendulum`,
  `earthOverdampedPendulum`, `lem4ForwardCounterexample`, `lem4BackwardCounterexample`.
* **Pendulum ODEs, generating functions, and equilibria**: `IsForcedPendulumSol`,
  `IsFreePendulumSol`, `pendulumGF1`, `pendulumGF2`, `pendulumField`, `eqPoint1`, `eqPoint2`.
* **Coordinate restrictions, restriction derivatives, and declared partial derivatives**:
  `phi1X`, `phi1Y`, `phi2X`, `phi2Y`, `dphi1X`, `dphi1Y`, `dphi2X`, `dphi2Y`, `df1Dx`, `df1Dy`,
  `df2Dx`, `df2Dy`.
* **Linearizations at `P₁` and `P₂`**: `jacobianP1`, `trJP1`, `detJP1`, `charpolJP1`,
  `discrJP1`, `lam1JP1`, `lam2JP1`, `jacobianP2`, `trJP2`, `detJP2`, `charpolJP2`, `discrJP2`,
  `lam1JP2`, `lam2JP2`.

## Source correspondence

- `f-ide2021pp.tex`:
  - Section 3 (``, lines 142–164): `IsForcedPendulumSol`, `IsFreePendulumSol`,
    `pendulumGF1`, `pendulumGF2`, `pendulumField`, `eqPoint1`, `eqPoint2`.
  - Section 4.1 (``, lines 238–280): `phi1X`..`phi2Y`, `dphi1X`..`dphi2Y`,
    `df1Dx`..`df2Dy`.
  - Section 4.3 (``, lines 358–388) and Section 5 (``, lines 456–465):
    `jacobianP1`..`lam2JP1` and `jacobianP2`..`lam2JP2`.

## Formalization Notes

See `README.md#formalization-notes` (Item 2) for the missing gravitational-to-length frequency
factor `g / R` and square in `lem4` (Section 4.4, lines 398–406), witnessed by
`lem4ForwardCounterexample` and `lem4BackwardCounterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_02964

open Filter Matrix Metric Polynomial Set Topology

/-! ### 1. Physical Benchmark and Counterexample Instances -/

/-- Benchmark underdamped physical pendulum on Earth (`M = 1`, `R = 1`, `b = 1`, `g = 9.81`, so
`I = 1`, `b / I = 1`, and `(b / I)² - 4 (g / R) = -38.24 < 0`). -/
def earthUnderdampedPendulum : RigidPendulum where
  M := 1
  R := 1
  b := 1
  g := 981 / 100
  hM := by norm_num
  hR := by norm_num
  hb := by norm_num
  hg := by norm_num

theorem earthUnderdampedPendulum_def :
    earthUnderdampedPendulum =
      ⟨1, 1, 1, 981 / 100, by norm_num, by norm_num, by norm_num, by norm_num⟩ := by rfl

@[simp, grind =]
theorem earthUnderdampedPendulum_M : earthUnderdampedPendulum.M = 1 := by rfl

@[simp, grind =]
theorem earthUnderdampedPendulum_R : earthUnderdampedPendulum.R = 1 := by rfl

@[simp, grind =]
theorem earthUnderdampedPendulum_b : earthUnderdampedPendulum.b = 1 := by rfl

@[simp, grind =]
theorem earthUnderdampedPendulum_g : earthUnderdampedPendulum.g = 981 / 100 := by rfl

/-- Benchmark overdamped physical pendulum on Earth (`M = 1`, `R = 1`, `b = 7`, `g = 9.81`, so
`I = 1`, `b / I = 7`, and `(b / I)² - 4 (g / R) = 9.76 > 0`). -/
def earthOverdampedPendulum : RigidPendulum where
  M := 1
  R := 1
  b := 7
  g := 981 / 100
  hM := by norm_num
  hR := by norm_num
  hb := by norm_num
  hg := by norm_num

theorem earthOverdampedPendulum_def :
    earthOverdampedPendulum =
      ⟨1, 1, 7, 981 / 100, by norm_num, by norm_num, by norm_num, by norm_num⟩ := by rfl

@[simp, grind =]
theorem earthOverdampedPendulum_M : earthOverdampedPendulum.M = 1 := by rfl

@[simp, grind =]
theorem earthOverdampedPendulum_R : earthOverdampedPendulum.R = 1 := by rfl

@[simp, grind =]
theorem earthOverdampedPendulum_b : earthOverdampedPendulum.b = 7 := by rfl

@[simp, grind =]
theorem earthOverdampedPendulum_g : earthOverdampedPendulum.g = 981 / 100 := by rfl

/-- Physical pendulum instance (`M = 1`, `R = 1`, `b = 5`, `g = 9.81`) satisfying `b / I = 5 > 4`
for which `discrJP1 = 25 - 39.24 = -14.24 < 0` (counterexample to the forward implication of the
literal formula in `lem4`, Section 4.4, line 405). -/
def lem4ForwardCounterexample : RigidPendulum where
  M := 1
  R := 1
  b := 5
  g := 981 / 100
  hM := by norm_num
  hR := by norm_num
  hb := by norm_num
  hg := by norm_num

theorem lem4ForwardCounterexample_def :
    lem4ForwardCounterexample =
      ⟨1, 1, 5, 981 / 100, by norm_num, by norm_num, by norm_num, by norm_num⟩ := by rfl

@[simp, grind =]
theorem lem4ForwardCounterexample_M : lem4ForwardCounterexample.M = 1 := by rfl

@[simp, grind =]
theorem lem4ForwardCounterexample_R : lem4ForwardCounterexample.R = 1 := by rfl

@[simp, grind =]
theorem lem4ForwardCounterexample_b : lem4ForwardCounterexample.b = 5 := by rfl

@[simp, grind =]
theorem lem4ForwardCounterexample_g : lem4ForwardCounterexample.g = 981 / 100 := by rfl

/-- Physical pendulum instance (`M = 1`, `R = 10`, `b = 300`, `g = 9.81`) satisfying `I = 100`,
`b / I = 3 ≤ 4`, and `discrJP1 = 9 - 3.924 = 5.076 > 0` (counterexample to the reverse implication
of the literal formula in `lem4`, Section 4.4, line 405). -/
def lem4BackwardCounterexample : RigidPendulum where
  M := 1
  R := 10
  b := 300
  g := 981 / 100
  hM := by norm_num
  hR := by norm_num
  hb := by norm_num
  hg := by norm_num

theorem lem4BackwardCounterexample_def :
    lem4BackwardCounterexample =
      ⟨1, 10, 300, 981 / 100, by norm_num, by norm_num, by norm_num, by norm_num⟩ := by rfl

@[simp, grind =]
theorem lem4BackwardCounterexample_M : lem4BackwardCounterexample.M = 1 := by rfl

@[simp, grind =]
theorem lem4BackwardCounterexample_R : lem4BackwardCounterexample.R = 10 := by rfl

@[simp, grind =]
theorem lem4BackwardCounterexample_b : lem4BackwardCounterexample.b = 300 := by rfl

@[simp, grind =]
theorem lem4BackwardCounterexample_g : lem4BackwardCounterexample.g = 981 / 100 := by rfl

instance instInhabitedRigidPendulum : Inhabited RigidPendulum :=
  ⟨earthUnderdampedPendulum⟩

/-! ### 2. Second-Order ODE, State-Space Generating Functions, and Equilibria -/

/-- Second-order forced pendulum dynamical equation
`I * θ''(t) + b * θ'(t) + M * g * R * sin(θ(t)) = τ(t)` for all `t : ℝ` (Section 3,
``, lines 143–145). -/
def IsForcedPendulumSol (sys : RigidPendulum) (τ θ : ℝ → ℝ) : Prop :=
  Differentiable ℝ θ ∧ Differentiable ℝ (deriv θ) ∧
    ∀ t : ℝ,
      sys.rotInertia * deriv (deriv θ) t + sys.b * deriv θ t +
        sys.M * sys.g * sys.R * Real.sin (θ t) = τ t

theorem isForcedPendulumSol_def (sys : RigidPendulum) (τ θ : ℝ → ℝ) :
    IsForcedPendulumSol sys τ θ =
      (Differentiable ℝ θ ∧ Differentiable ℝ (deriv θ) ∧
        ∀ t : ℝ,
          sys.rotInertia * deriv (deriv θ) t + sys.b * deriv θ t +
            sys.M * sys.g * sys.R * Real.sin (θ t) = τ t) := by rfl

@[grind =]
theorem isForcedPendulumSol_iff {sys : RigidPendulum} {τ θ : ℝ → ℝ} :
    IsForcedPendulumSol sys τ θ ↔
      Differentiable ℝ θ ∧ Differentiable ℝ (deriv θ) ∧
        ∀ t : ℝ,
          sys.rotInertia * deriv (deriv θ) t + sys.b * deriv θ t +
            sys.M * sys.g * sys.R * Real.sin (θ t) = τ t := by exact Iff.rfl

/-- Free evolution (`τ = 0`) of the second-order rigid pendulum equation
`I * θ''(t) + b * θ'(t) + M * g * R * sin(θ(t)) = 0` (Section 3, ``, lines 143–160). -/
def IsFreePendulumSol (sys : RigidPendulum) (θ : ℝ → ℝ) : Prop :=
  IsForcedPendulumSol sys (fun _ ↦ 0) θ

theorem isFreePendulumSol_def (sys : RigidPendulum) (θ : ℝ → ℝ) :
    IsFreePendulumSol sys θ = IsForcedPendulumSol sys (fun _ ↦ 0) θ := by rfl

@[grind =]
theorem isFreePendulumSol_iff {sys : RigidPendulum} {θ : ℝ → ℝ} :
    IsFreePendulumSol sys θ ↔ IsForcedPendulumSol sys (fun _ ↦ 0) θ := by exact Iff.rfl

/-- First generating function `f1(p): real = p(1)` of the pendulum state-space representation
(Section 3, ``, line 155, and Section 4.1, ``, line 247). -/
def pendulumGF1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 1

theorem pendulumGF1_def (p : EuclideanSpace ℝ (Fin 2)) : pendulumGF1 p = p 1 := by rfl

@[simp, grind =]
theorem pendulumGF1_apply (p : EuclideanSpace ℝ (Fin 2)) : pendulumGF1 p = p 1 := by rfl

@[grind =]
theorem pendulumGF1_vect2 (θ dθ : ℝ) : pendulumGF1 (vect2 θ dθ) = dθ := by
  rw [pendulumGF1_apply, vect2_apply_one]

/-- Second generating function `f2(p): real = -(g/R)*sin(p(0)) - (b/I)*p(1)` of the pendulum
state-space representation (Section 3, ``, lines 156–157, and Section 4.1,
``, line 248). -/
def pendulumGF2 (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(sys.g / sys.R) * Real.sin (p 0) - (sys.b / sys.rotInertia) * p 1

theorem pendulumGF2_def (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    pendulumGF2 sys p = -(sys.g / sys.R) * Real.sin (p 0) - (sys.b / sys.rotInertia) * p 1 := by rfl

@[simp, grind =]
theorem pendulumGF2_apply (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    pendulumGF2 sys p = -(sys.g / sys.R) * Real.sin (p 0) - (sys.b / sys.rotInertia) * p 1 := by rfl

@[grind =]
theorem pendulumGF2_vect2 (sys : RigidPendulum) (θ dθ : ℝ) :
    pendulumGF2 sys (vect2 θ dθ) =
      -(sys.g / sys.R) * Real.sin θ - (sys.b / sys.rotInertia) * dθ := by
  rw [pendulumGF2_apply, vect2_apply_zero, vect2_apply_one]

/-- Autonomous state-space vector field `F(p) = (f₁(p), f₂(p))` of the free rigid pendulum on
`EuclideanSpace ℝ (Fin 2)` (Section 3, ``, lines 152–163). -/
def pendulumField (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vect2 (pendulumGF1 p) (pendulumGF2 sys p)

theorem pendulumField_def (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    pendulumField sys p = vect2 (pendulumGF1 p) (pendulumGF2 sys p) := by rfl

@[simp, grind =]
theorem pendulumField_apply_zero (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    pendulumField sys p 0 = p 1 := by
  rw [pendulumField_def, vect2_apply_zero, pendulumGF1_apply]

@[simp, grind =]
theorem pendulumField_apply_one (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    pendulumField sys p 1 =
      -(sys.g / sys.R) * Real.sin (p 0) - (sys.b / sys.rotInertia) * p 1 := by
  rw [pendulumField_def, vect2_apply_one, pendulumGF2_apply]

/-- Lower vertical equilibrium point `P1: Vect2 = vect2(0, 0)` (Section 3, ``, line 163,
and Section 4.1, ``, line 251). -/
def eqPoint1 : EuclideanSpace ℝ (Fin 2) :=
  vect2 0 0

theorem eqPoint1_def : eqPoint1 = vect2 0 0 := by rfl

@[simp, grind =]
theorem eqPoint1_zero : eqPoint1 0 = 0 := by
  rw [eqPoint1_def, vect2_apply_zero]

@[simp, grind =]
theorem eqPoint1_one : eqPoint1 1 = 0 := by
  rw [eqPoint1_def, vect2_apply_one]

theorem eqPoint1_eq_zero : eqPoint1 = 0 := by
  rw [eqPoint1_def, vect2_zero_zero]

/-- Upper inverted equilibrium point `P2: Vect2 = vect2(pi, 0)` (Section 3, ``,
line 164, and Section 4.1, ``, line 252). -/
def eqPoint2 : EuclideanSpace ℝ (Fin 2) :=
  vect2 Real.pi 0

theorem eqPoint2_def : eqPoint2 = vect2 Real.pi 0 := by rfl

@[simp, grind =]
theorem eqPoint2_zero : eqPoint2 0 = Real.pi := by
  rw [eqPoint2_def, vect2_apply_zero]

@[simp, grind =]
theorem eqPoint2_one : eqPoint2 1 = 0 := by
  rw [eqPoint2_def, vect2_apply_one]

theorem eqPoint2_ne_eqPoint1 : eqPoint2 ≠ eqPoint1 := by
  intro h
  have h0 : eqPoint2 0 = eqPoint1 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  rw [eqPoint2_zero, eqPoint1_zero] at h0
  exact Real.pi_ne_zero h0

/-! ### 3. Coordinate Restrictions, Restriction Derivatives, and Declared Partial Derivatives -/

/-- Restriction `phi1_x(theta): real = f1(vect2(theta, Y))` of `f₁` with respect to `θ` at fixed
second coordinate `Y` (Section 4.1, ``, line 262). -/
def phi1X (Y : ℝ) (θ : ℝ) : ℝ :=
  pendulumGF1 (vect2 θ Y)

theorem phi1X_def (Y θ : ℝ) : phi1X Y θ = pendulumGF1 (vect2 θ Y) := by rfl

@[simp, grind =]
theorem phi1X_apply (Y θ : ℝ) : phi1X Y θ = Y := by
  rw [phi1X_def, pendulumGF1_vect2]

/-- Restriction `phi1_y(dtheta): real = f1(vect2(X, dtheta))` of `f₁` with respect to `dθ` at fixed
first coordinate `X` (Section 4.1, ``, line 263). -/
def phi1Y (X : ℝ) (dθ : ℝ) : ℝ :=
  pendulumGF1 (vect2 X dθ)

theorem phi1Y_def (X dθ : ℝ) : phi1Y X dθ = pendulumGF1 (vect2 X dθ) := by rfl

@[simp, grind =]
theorem phi1Y_apply (X dθ : ℝ) : phi1Y X dθ = dθ := by
  rw [phi1Y_def, pendulumGF1_vect2]

/-- Restriction `phi2_x(theta): real = f2(vect2(theta, Y))` of `f₂` with respect to `θ` at fixed
second coordinate `Y` (Section 4.1, ``, line 264). -/
def phi2X (sys : RigidPendulum) (Y : ℝ) (θ : ℝ) : ℝ :=
  pendulumGF2 sys (vect2 θ Y)

theorem phi2X_def (sys : RigidPendulum) (Y θ : ℝ) :
    phi2X sys Y θ = pendulumGF2 sys (vect2 θ Y) := by rfl

@[simp, grind =]
theorem phi2X_apply (sys : RigidPendulum) (Y θ : ℝ) :
    phi2X sys Y θ = -(sys.g / sys.R) * Real.sin θ - (sys.b / sys.rotInertia) * Y := by
  rw [phi2X_def, pendulumGF2_vect2]

/-- Restriction `phi2_y(dtheta): real = f2(vect2(X, dtheta))` of `f₂` with respect to `dθ` at fixed
first coordinate `X` (Section 4.1, ``, line 265). -/
def phi2Y (sys : RigidPendulum) (X : ℝ) (dθ : ℝ) : ℝ :=
  pendulumGF2 sys (vect2 X dθ)

theorem phi2Y_def (sys : RigidPendulum) (X dθ : ℝ) :
    phi2Y sys X dθ = pendulumGF2 sys (vect2 X dθ) := by rfl

@[simp, grind =]
theorem phi2Y_apply (sys : RigidPendulum) (X dθ : ℝ) :
    phi2Y sys X dθ = -(sys.g / sys.R) * Real.sin X - (sys.b / sys.rotInertia) * dθ := by
  rw [phi2Y_def, pendulumGF2_vect2]

/-- Derivative `dphi1_x(theta): real = 0` of `phi1_x` (Section 4.1, ``, line 268). -/
def dphi1X (_θ : ℝ) : ℝ := 0

theorem dphi1X_def (θ : ℝ) : dphi1X θ = 0 := by rfl

@[simp, grind =]
theorem dphi1X_apply (θ : ℝ) : dphi1X θ = 0 := by rfl

/-- Derivative `dphi1_y(dtheta): real = 1` of `phi1_y` (Section 4.1, ``, line 268). -/
def dphi1Y (_dθ : ℝ) : ℝ := 1

theorem dphi1Y_def (dθ : ℝ) : dphi1Y dθ = 1 := by rfl

@[simp, grind =]
theorem dphi1Y_apply (dθ : ℝ) : dphi1Y dθ = 1 := by rfl

/-- Derivative `dphi2_x(theta): real = -(g/R)*cos(theta)` of `phi2_x` (Section 4.1, ``,
line 269). -/
def dphi2X (sys : RigidPendulum) (θ : ℝ) : ℝ :=
  -(sys.g / sys.R) * Real.cos θ

theorem dphi2X_def (sys : RigidPendulum) (θ : ℝ) :
    dphi2X sys θ = -(sys.g / sys.R) * Real.cos θ := by rfl

@[simp, grind =]
theorem dphi2X_apply (sys : RigidPendulum) (θ : ℝ) :
    dphi2X sys θ = -(sys.g / sys.R) * Real.cos θ := by rfl

/-- Derivative `dphi2_y(dtheta): real = -(b/I)` of `phi2_y` (Section 4.1, ``,
line 269). -/
def dphi2Y (sys : RigidPendulum) (_dθ : ℝ) : ℝ :=
  -(sys.b / sys.rotInertia)

theorem dphi2Y_def (sys : RigidPendulum) (dθ : ℝ) :
    dphi2Y sys dθ = -(sys.b / sys.rotInertia) := by rfl

@[simp, grind =]
theorem dphi2Y_apply (sys : RigidPendulum) (dθ : ℝ) :
    dphi2Y sys dθ = -(sys.b / sys.rotInertia) := by rfl

/-- Declared partial derivative `df1_dx(p): real = 0` of `f₁` with respect to `θ` (Section 4.1,
``, line 275). -/
def df1Dx (_p : EuclideanSpace ℝ (Fin 2)) : ℝ := 0

theorem df1Dx_def (p : EuclideanSpace ℝ (Fin 2)) : df1Dx p = 0 := by rfl

@[simp, grind =]
theorem df1Dx_apply (p : EuclideanSpace ℝ (Fin 2)) : df1Dx p = 0 := by rfl

/-- Declared partial derivative `df1_dy(p): real = 1` of `f₁` with respect to `dθ` (Section 4.1,
``, line 276). -/
def df1Dy (_p : EuclideanSpace ℝ (Fin 2)) : ℝ := 1

theorem df1Dy_def (p : EuclideanSpace ℝ (Fin 2)) : df1Dy p = 1 := by rfl

@[simp, grind =]
theorem df1Dy_apply (p : EuclideanSpace ℝ (Fin 2)) : df1Dy p = 1 := by rfl

/-- Declared partial derivative `df2_dx(p): real = -(g/R)*cos(p(0))` of `f₂` with respect to `θ`
(Section 4.1, ``, line 277). -/
def df2Dx (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(sys.g / sys.R) * Real.cos (p 0)

theorem df2Dx_def (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    df2Dx sys p = -(sys.g / sys.R) * Real.cos (p 0) := by rfl

@[simp, grind =]
theorem df2Dx_apply (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    df2Dx sys p = -(sys.g / sys.R) * Real.cos (p 0) := by rfl

/-- Declared partial derivative `df2_dy(p): real = -(b/I)` of `f₂` with respect to `dθ`
(Section 4.1, ``, line 278). -/
def df2Dy (sys : RigidPendulum) (_p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(sys.b / sys.rotInertia)

theorem df2Dy_def (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    df2Dy sys p = -(sys.b / sys.rotInertia) := by rfl

@[simp, grind =]
theorem df2Dy_apply (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    df2Dy sys p = -(sys.b / sys.rotInertia) := by rfl

/-! ### 4. Linearizations at `P₁ = (0, 0)` and `P₂ = (π, 0)` -/

/-- Jacobian matrix `JP1` of the pendulum system at `P₁ = (0, 0)` (Section 4.3, ``,
lines 358–362). -/
def jacobianP1 (sys : RigidPendulum) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![df1Dx eqPoint1, df1Dy eqPoint1;
     df2Dx sys eqPoint1, df2Dy sys eqPoint1]

theorem jacobianP1_def (sys : RigidPendulum) :
    jacobianP1 sys =
      !![df1Dx eqPoint1, df1Dy eqPoint1;
         df2Dx sys eqPoint1, df2Dy sys eqPoint1] := by rfl

@[simp, grind =]
theorem jacobianP1_zero_zero (sys : RigidPendulum) : jacobianP1 sys 0 0 = 0 := by rfl

@[simp, grind =]
theorem jacobianP1_zero_one (sys : RigidPendulum) : jacobianP1 sys 0 1 = 1 := by rfl

@[simp, grind =]
theorem jacobianP1_one_zero (sys : RigidPendulum) :
    jacobianP1 sys 1 0 = -(sys.g / sys.R) := by
  simp [jacobianP1]

@[simp, grind =]
theorem jacobianP1_one_one (sys : RigidPendulum) :
    jacobianP1 sys 1 1 = -(sys.b / sys.rotInertia) := by rfl

/-- Trace `trJP1` of `JP1` (Section 4.3, ``, line 364). -/
def trJP1 (sys : RigidPendulum) : ℝ :=
  (jacobianP1 sys).trace

theorem trJP1_def (sys : RigidPendulum) : trJP1 sys = (jacobianP1 sys).trace := by rfl

/-- Determinant `detJP1` of `JP1` (Section 4.3, ``, line 366). -/
def detJP1 (sys : RigidPendulum) : ℝ :=
  (jacobianP1 sys).det

theorem detJP1_def (sys : RigidPendulum) : detJP1 sys = (jacobianP1 sys).det := by rfl

/-- Characteristic polynomial `charpolJP1(lam)` of `JP1` (Section 4.3, ``, line 374). -/
def charpolJP1 (sys : RigidPendulum) (lam : ℂ) : ℂ :=
  charPolyEval (jacobianP1 sys) lam

theorem charpolJP1_def (sys : RigidPendulum) (lam : ℂ) :
    charpolJP1 sys lam = charPolyEval (jacobianP1 sys) lam := by rfl

/-- Discriminant `discrJP1` of `charpolJP1` (Section 4.3, ``, line 377). -/
def discrJP1 (sys : RigidPendulum) : ℝ :=
  charDiscr (jacobianP1 sys)

theorem discrJP1_def (sys : RigidPendulum) :
    discrJP1 sys = charDiscr (jacobianP1 sys) := by rfl

/-- First eigenvalue `lam1` of `JP1` (Section 4.3, ``, lines 380–383). -/
def lam1JP1 (sys : RigidPendulum) : ℂ :=
  eigenval1 (jacobianP1 sys)

theorem lam1JP1_def (sys : RigidPendulum) : lam1JP1 sys = eigenval1 (jacobianP1 sys) := by rfl

/-- Second eigenvalue `lam2` of `JP1` (Section 4.3, ``, lines 384–387). -/
def lam2JP1 (sys : RigidPendulum) : ℂ :=
  eigenval2 (jacobianP1 sys)

theorem lam2JP1_def (sys : RigidPendulum) : lam2JP1 sys = eigenval2 (jacobianP1 sys) := by rfl

/-- Jacobian matrix `JP2` of the pendulum system at `P₂ = (π, 0)` (Section 4.4, ``,
lines 411–412, and Section 5, ``, lines 456–465). -/
def jacobianP2 (sys : RigidPendulum) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![df1Dx eqPoint2, df1Dy eqPoint2;
     df2Dx sys eqPoint2, df2Dy sys eqPoint2]

theorem jacobianP2_def (sys : RigidPendulum) :
    jacobianP2 sys =
      !![df1Dx eqPoint2, df1Dy eqPoint2;
         df2Dx sys eqPoint2, df2Dy sys eqPoint2] := by rfl

@[simp, grind =]
theorem jacobianP2_zero_zero (sys : RigidPendulum) : jacobianP2 sys 0 0 = 0 := by rfl

@[simp, grind =]
theorem jacobianP2_zero_one (sys : RigidPendulum) : jacobianP2 sys 0 1 = 1 := by rfl

@[simp, grind =]
theorem jacobianP2_one_zero (sys : RigidPendulum) :
    jacobianP2 sys 1 0 = sys.g / sys.R := by
  simp [jacobianP2]

@[simp, grind =]
theorem jacobianP2_one_one (sys : RigidPendulum) :
    jacobianP2 sys 1 1 = -(sys.b / sys.rotInertia) := by rfl

/-- Trace `trJP2` of `JP2` (Section 5, ``, lines 458–460). -/
def trJP2 (sys : RigidPendulum) : ℝ :=
  (jacobianP2 sys).trace

theorem trJP2_def (sys : RigidPendulum) : trJP2 sys = (jacobianP2 sys).trace := by rfl

/-- Determinant `detJP2` of `JP2` (Section 5, ``, lines 458–460). -/
def detJP2 (sys : RigidPendulum) : ℝ :=
  (jacobianP2 sys).det

theorem detJP2_def (sys : RigidPendulum) : detJP2 sys = (jacobianP2 sys).det := by rfl

/-- Characteristic polynomial `charpolJP2(lam)` of `JP2` (Section 5, ``, line 461). -/
def charpolJP2 (sys : RigidPendulum) (lam : ℂ) : ℂ :=
  charPolyEval (jacobianP2 sys) lam

theorem charpolJP2_def (sys : RigidPendulum) (lam : ℂ) :
    charpolJP2 sys lam = charPolyEval (jacobianP2 sys) lam := by rfl

/-- Discriminant `discrJP2` of `charpolJP2` (Section 5, ``, lines 462–464). -/
def discrJP2 (sys : RigidPendulum) : ℝ :=
  charDiscr (jacobianP2 sys)

theorem discrJP2_def (sys : RigidPendulum) :
    discrJP2 sys = charDiscr (jacobianP2 sys) := by rfl

/-- First eigenvalue of `JP2` (Section 5, ``, line 465). -/
def lam1JP2 (sys : RigidPendulum) : ℂ :=
  eigenval1 (jacobianP2 sys)

theorem lam1JP2_def (sys : RigidPendulum) : lam1JP2 sys = eigenval1 (jacobianP2 sys) := by rfl

/-- Second eigenvalue of `JP2` (Section 5, ``, line 465). -/
def lam2JP2 (sys : RigidPendulum) : ℂ :=
  eigenval2 (jacobianP2 sys)

theorem lam2JP2_def (sys : RigidPendulum) : lam2JP2 sys = eigenval2 (jacobianP2 sys) := by rfl

end Papers.arxiv_2108_02964

end

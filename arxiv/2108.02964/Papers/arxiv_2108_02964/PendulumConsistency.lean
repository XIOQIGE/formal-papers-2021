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

public import Papers.arxiv_2108_02964.ModelConsistency
public import Papers.arxiv_2108_02964.PendulumModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rigid Pendulum ODE Equivalence, Equilibria, and Model Consistency (`arXiv:2108.02964v1`)

Equivalence between the second-order rigid pendulum ODE and the autonomous state-space vector
field, classification of equilibrium points on `EuclideanSpace ℝ (Fin 2)` and in `[0, 2π) × ℝ`,
and complete verification of the 3-step PVS model-consistency lemmas and multivariable Fréchet
differentiability of the pendulum generating functions from Domenici and Bernardeschi, *A Logic
Theory Pattern for Linearized Control Systems* (`arXiv:2108.02964v1`, EPTCS 338, 2021, Sections 3,
4.1–4.2, and 5).

## Main declarations

* **ODE ↔ state-space equivalence and equilibria**: `isForcedPendulumSol_iff_deriv_state`,
  `isFreePendulumSol_iff_hasDerivAt_pendulumField`,
  `hasDerivAt_pendulumField_iff_isFreePendulumSol`, `isEquilibriumPoint_pendulumField_iff`,
  `isEquilibriumPoint_eqPoint1`, `isEquilibriumPoint_eqPoint2`,
  `isEquilibriumPoint_pendulumField_Ico_two_pi_iff`.
* **1D restriction derivatives, restriction predicates, and extensions**: `hasDerivAt_phi1X`,
  `der1theta`, `hasDerivAt_phi1Y`, `der1dtheta`, `hasDerivAt_phi2X`, `der2theta`,
  `hasDerivAt_phi2Y`, `der2dtheta`, `restr1x1`, `restr1y1`, `restr2x1`, `restr2y1`, `extens1`,
  `extens2`, `partialDeriv_pendulumGF1_zero`, `partialDeriv_pendulumGF1_one`,
  `partialDeriv_pendulumGF2_zero`, `partialDeriv_pendulumGF2_one`, `jacobianMatrix_pendulumField`.
* **Differentiability checks and Fréchet derivatives**: `exist_pd1P1`, `continuous_pdx1P1`,
  `exist_pd2P1`, `continuous_pdx2P1`, `exist_pd1P2`, `continuous_pdx1P2`, `exist_pd2P2`,
  `continuous_pdx2P2`, `hasFDerivAt_pendulumGF1`, `hasFDerivAt_pendulumGF2`,
  `hasFDerivAt_pendulumField`, `differentiableAt_pendulumGF1_eqPoint1`,
  `differentiableAt_pendulumGF2_eqPoint1`, `differentiableAt_pendulumGF1_eqPoint2`,
  `differentiableAt_pendulumGF2_eqPoint2`.

## Source correspondence

- `f-ide2021pp.tex`:
  - Section 3 (``, lines 142–164): rigid pendulum ODE, state-space generating
    functions, and equilibria `P₁ = (0, 0)` and `P₂ = (π, 0)`.
  - Section 4.2 (``, lines 292–347): `der1theta`, `restr1x1`, `extens1`, `exist_pd1P1?`,
    `continuous_pdx1P1?`, and differentiability of generating functions.
  - Section 5 (``, lines 442–457): verification of model consistency and differentiability
    at each equilibrium point.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_02964

open Filter Matrix Metric Set Topology

/-! ### 1. Second-Order Rigid Pendulum ODE ↔ State-Space Evolution and Equilibria -/

private lemma rotInertia_mul_g_div_R (sys : RigidPendulum) :
    sys.rotInertia * (sys.g / sys.R) = sys.M * sys.g * sys.R := by
  have hR : sys.R ≠ 0 := sys.hR.ne'
  rw [RigidPendulum.rotInertia_def]
  field_simp [hR]

private lemma vect2_eq_smul_single_add (x y : ℝ) :
    vect2 x y =
      x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

private lemma hasDerivAt_vect2 {f g : ℝ → ℝ} {a b t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s ↦ vect2 (f s) (g s)) (vect2 a b) t := by
  have h_eq : (fun s ↦ vect2 (f s) (g s)) =
      fun s ↦ f s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        g s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext s i
    rw [vect2_eq_smul_single_add]
  rw [h_eq, vect2_eq_smul_single_add]
  exact (hf.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hg.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))

private lemma hasDerivAt_coord_of_hasDerivAt_euclideanFin2 {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hx : HasDerivAt x v t) (i : Fin 2) :
    HasDerivAt (fun s ↦ x s i) (v i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hx

/-- Equivalence between the second-order forced pendulum equation
`I * θ''(t) + b * θ'(t) + M * g * R * sin(θ(t)) = τ(t)` and the componentwise state-space
evolution equations for `x(t) = (θ(t), θ'(t))` (Section 3, ``, lines 143–160). -/
theorem isForcedPendulumSol_iff_deriv_state (sys : RigidPendulum) (τ θ : ℝ → ℝ) :
    IsForcedPendulumSol sys τ θ ↔
      Differentiable ℝ θ ∧ Differentiable ℝ (deriv θ) ∧
        ∀ t : ℝ,
          deriv (fun s ↦ vect2 (θ s) (deriv θ s) 0) t =
            pendulumGF1 (vect2 (θ t) (deriv θ t)) ∧
          deriv (fun s ↦ vect2 (θ s) (deriv θ s) 1) t =
            pendulumGF2 sys (vect2 (θ t) (deriv θ t)) + τ t / sys.rotInertia := by
  rw [isForcedPendulumSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  simp only [vect2_apply_zero, vect2_apply_one, pendulumGF1_vect2, pendulumGF2_vect2, true_and]
  have hI : sys.rotInertia ≠ 0 := sys.rotInertia_ne_zero
  have hMgR : sys.M * sys.g * sys.R = sys.rotInertia * (sys.g / sys.R) :=
    (rotInertia_mul_g_div_R sys).symm
  have hcancel1 : sys.b / sys.rotInertia * deriv θ t * sys.rotInertia = sys.b * deriv θ t := by
    field_simp [hI]
  have hcancel2 : τ t / sys.rotInertia * sys.rotInertia = τ t := div_mul_cancel₀ (τ t) hI
  constructor
  · intro h
    change deriv (deriv θ) t = _
    have hdiv : (-(sys.g / sys.R) * Real.sin (θ t) -
        sys.b / sys.rotInertia * deriv θ t + τ t / sys.rotInertia) * sys.rotInertia =
      deriv (deriv θ) t * sys.rotInertia := by
      rw [hMgR] at h
      linear_combination -h - hcancel1 + hcancel2
    exact mul_right_cancel₀ hI hdiv.symm
  · intro h
    change deriv (deriv θ) t = _ at h
    have h' := congrArg (· * sys.rotInertia) h
    rw [hMgR]
    linear_combination h' - hcancel1 + hcancel2

/-- Equivalence between the second-order free pendulum equation (`τ = 0`) and the autonomous
state-space trajectory condition `x'(t) = pendulumField sys (x(t))` on
`EuclideanSpace ℝ (Fin 2)` (Section 3, ``, lines 152–162). -/
theorem isFreePendulumSol_iff_hasDerivAt_pendulumField (sys : RigidPendulum) (θ : ℝ → ℝ) :
    IsFreePendulumSol sys θ ↔
      Differentiable ℝ θ ∧ Differentiable ℝ (deriv θ) ∧
        ∀ t : ℝ,
          HasDerivAt (fun s ↦ vect2 (θ s) (deriv θ s))
            (pendulumField sys (vect2 (θ t) (deriv θ t))) t := by
  rw [isFreePendulumSol_iff, isForcedPendulumSol_iff_deriv_state]
  refine and_congr_right fun hθ ↦ and_congr_right fun hdθ ↦ forall_congr' fun t ↦ ?_
  simp only [vect2_apply_zero, vect2_apply_one, zero_div, add_zero]
  have h_curve : HasDerivAt (fun s ↦ vect2 (θ s) (deriv θ s))
      (vect2 (deriv θ t) (deriv (deriv θ) t)) t :=
    hasDerivAt_vect2 (hθ t).hasDerivAt (hdθ t).hasDerivAt
  constructor
  · rintro ⟨_, h2⟩
    rw [pendulumField_def, pendulumGF1_vect2, ← h2]
    exact h_curve
  · intro h
    have heq : vect2 (deriv θ t) (deriv (deriv θ) t) =
        pendulumField sys (vect2 (θ t) (deriv θ t)) := h_curve.unique h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    rw [vect2_apply_one, pendulumField_apply_one, vect2_apply_zero, vect2_apply_one] at h1
    exact ⟨by simp, by simpa only [pendulumGF2_vect2] using h1⟩

/-- Bidirectional equivalence for an arbitrary state-space curve
`x : ℝ → EuclideanSpace ℝ (Fin 2)`: `x` solves the autonomous state-space ODE
`x'(t) = pendulumField sys (x(t))` on `ℝ` if and only if its first coordinate `θ(t) = x(t) 0`
solves the free second-order pendulum ODE and `x(t) 1 = θ'(t)` for all `t` (Section 3,
``, lines 150–162). -/
theorem hasDerivAt_pendulumField_iff_isFreePendulumSol (sys : RigidPendulum)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) :
    (∀ t : ℝ, HasDerivAt x (pendulumField sys (x t)) t) ↔
      IsFreePendulumSol sys (fun t ↦ x t 0) ∧ ∀ t : ℝ, x t 1 = deriv (fun s ↦ x s 0) t := by
  constructor
  · intro hx
    have h0 : ∀ t : ℝ, HasDerivAt (fun s ↦ x s 0) (x t 1) t := fun t ↦ by
      simpa using hasDerivAt_coord_of_hasDerivAt_euclideanFin2 (hx t) 0
    have hderiv0 : ∀ t : ℝ, deriv (fun s ↦ x s 0) t = x t 1 := fun t ↦ (h0 t).deriv
    have hfun : deriv (fun s ↦ x s 0) = fun t ↦ x t 1 := funext hderiv0
    have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ x s 1) (pendulumGF2 sys (x t)) t := fun t ↦ by
      simpa using hasDerivAt_coord_of_hasDerivAt_euclideanFin2 (hx t) 1
    have hdiff0 : Differentiable ℝ (fun s ↦ x s 0) := fun t ↦ (h0 t).differentiableAt
    have hdiff1 : Differentiable ℝ (deriv (fun s ↦ x s 0)) := by
      rw [hfun]; exact fun t ↦ (h1 t).differentiableAt
    refine ⟨(isFreePendulumSol_iff_hasDerivAt_pendulumField sys (fun t ↦ x t 0)).mpr
      ⟨hdiff0, hdiff1, fun t ↦ ?_⟩, fun t ↦ (hderiv0 t).symm⟩
    have hx_eq : (fun s ↦ vect2 (x s 0) (deriv (fun r ↦ x r 0) s)) = x := by
      ext s i
      rw [hderiv0 s, vect2_eta]
    rw [hx_eq, hderiv0 t, vect2_eta]
    exact hx t
  · rintro ⟨hsol, hx1⟩
    obtain ⟨_, _, hcurve⟩ :=
      (isFreePendulumSol_iff_hasDerivAt_pendulumField sys (fun t ↦ x t 0)).mp hsol
    intro t
    have hx_eq : (fun s ↦ vect2 (x s 0) (deriv (fun r ↦ x r 0) s)) = x := by
      ext s i
      rw [← hx1 s, vect2_eta]
    have ht := hcurve t
    rwa [hx_eq, ← hx1 t, vect2_eta] at ht

/-- Characterization of all equilibrium points of `pendulumField sys` on
`EuclideanSpace ℝ (Fin 2)`: `IsEquilibriumPoint (pendulumField sys) p` holds iff
`Real.sin (p 0) = 0 ∧ p 1 = 0` (Section 3, ``, lines 163–164). -/
theorem isEquilibriumPoint_pendulumField_iff (sys : RigidPendulum)
    (p : EuclideanSpace ℝ (Fin 2)) :
    IsEquilibriumPoint (pendulumField sys) p ↔ Real.sin (p 0) = 0 ∧ p 1 = 0 := by
  rw [isEquilibriumPoint_fin2_iff, pendulumField_apply_zero, pendulumField_apply_one]
  have hfreq : sys.g / sys.R ≠ 0 := (div_pos sys.hg sys.hR).ne'
  constructor
  · rintro ⟨hp1, hp2⟩
    rw [hp1, mul_zero, sub_zero, mul_eq_zero, neg_eq_zero] at hp2
    exact ⟨hp2.resolve_left hfreq, hp1⟩
  · rintro ⟨hsin, hp1⟩
    refine ⟨hp1, ?_⟩
    rw [hsin, hp1, mul_zero, mul_zero, sub_zero]

/-- The lower vertical state `P₁ = (0, 0)` is an equilibrium point of `pendulumField sys`
(Section 3, ``, line 163). -/
theorem isEquilibriumPoint_eqPoint1 (sys : RigidPendulum) :
    IsEquilibriumPoint (pendulumField sys) eqPoint1 := by
  rw [isEquilibriumPoint_pendulumField_iff]
  simp

/-- The upper inverted state `P₂ = (π, 0)` is an equilibrium point of `pendulumField sys`
(Section 3, ``, line 164). -/
theorem isEquilibriumPoint_eqPoint2 (sys : RigidPendulum) :
    IsEquilibriumPoint (pendulumField sys) eqPoint2 := by
  rw [isEquilibriumPoint_pendulumField_iff]
  simp

/-- In the angular fundamental domain `p 0 ∈ [0, 2π)`, `P₁ = (0, 0)` and `P₂ = (π, 0)` are the
unique equilibrium points of `pendulumField sys` (Section 3, ``, lines 163–164). -/
theorem isEquilibriumPoint_pendulumField_Ico_two_pi_iff (sys : RigidPendulum)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 ∈ Set.Ico 0 (2 * Real.pi)) :
    IsEquilibriumPoint (pendulumField sys) p ↔ p = eqPoint1 ∨ p = eqPoint2 := by
  rw [isEquilibriumPoint_pendulumField_iff]
  constructor
  · rintro ⟨hsin, hp1⟩
    rcases hp with ⟨h0, h2pi⟩
    rcases eq_or_lt_of_le h0 with h_eq0 | h_pos
    · left
      rw [← vect2_eta p, ← h_eq0, hp1, eqPoint1_def]
    · right
      rcases lt_trichotomy (p 0) Real.pi with h_lt_pi | h_eq_pi | h_gt_pi
      · exfalso
        exact (Real.sin_pos_of_pos_of_lt_pi h_pos h_lt_pi).ne' hsin
      · rw [← vect2_eta p, h_eq_pi, hp1, eqPoint2_def]
      · exfalso
        have hsin_sub : 0 < Real.sin (p 0 - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_sub_pi, hsin, neg_zero] at hsin_sub
        exact lt_irrefl 0 hsin_sub
  · rintro (rfl | rfl) <;> simp

/-! ### 2. Model Consistency, Partial Derivatives, and Differentiability of Pendulum GFs -/

/-- Ordinary 1D derivative `HasDerivAt (phi1X Y) (dphi1X θ) θ` of the first-coordinate restriction
of `f₁` (Section 4.2, ``, line 299). -/
theorem hasDerivAt_phi1X (Y θ : ℝ) : HasDerivAt (phi1X Y) (dphi1X θ) θ := by
  have hfun : phi1X Y = fun _ : ℝ ↦ Y := funext (phi1X_apply Y)
  rw [hfun, dphi1X_apply]
  exact hasDerivAt_const θ Y

/-- PVS lemma `der1theta` (Section 4.2, ``, line 299):
`deriv (phi1X Y) θ = dphi1X θ`. -/
theorem der1theta (Y θ : ℝ) : deriv (phi1X Y) θ = dphi1X θ :=
  (hasDerivAt_phi1X Y θ).deriv

/-- Ordinary 1D derivative `HasDerivAt (phi1Y X) (dphi1Y dθ) dθ` of the second-coordinate
restriction of `f₁` (Section 4.2, ``, lines 298–301). -/
theorem hasDerivAt_phi1Y (X dθ : ℝ) : HasDerivAt (phi1Y X) (dphi1Y dθ) dθ := by
  have hfun : phi1Y X = id := funext (phi1Y_apply X)
  rw [hfun, dphi1Y_apply]
  exact hasDerivAt_id dθ

/-- 1D derivative identity `deriv (phi1Y X) dθ = dphi1Y dθ` for the second-coordinate restriction
of `f₁` (Section 4.2, ``, lines 298–301). -/
theorem der1dtheta (X dθ : ℝ) : deriv (phi1Y X) dθ = dphi1Y dθ :=
  (hasDerivAt_phi1Y X dθ).deriv

/-- Ordinary 1D derivative `HasDerivAt (phi2X sys Y) (dphi2X sys θ) θ` of the first-coordinate
restriction of `f₂` (Section 4.2, ``, lines 298–301). -/
theorem hasDerivAt_phi2X (sys : RigidPendulum) (Y θ : ℝ) :
    HasDerivAt (phi2X sys Y) (dphi2X sys θ) θ := by
  have hfun : phi2X sys Y =
      fun x : ℝ ↦ -(sys.g / sys.R) * Real.sin x - (sys.b / sys.rotInertia) * Y :=
    funext (phi2X_apply sys Y)
  rw [hfun, dphi2X_apply]
  exact ((Real.hasDerivAt_sin θ).const_mul (-(sys.g / sys.R))).sub_const
    ((sys.b / sys.rotInertia) * Y)

/-- 1D derivative identity `deriv (phi2X sys Y) θ = dphi2X sys θ` for the first-coordinate
restriction of `f₂` (Section 4.2, ``, lines 298–301). -/
theorem der2theta (sys : RigidPendulum) (Y θ : ℝ) :
    deriv (phi2X sys Y) θ = dphi2X sys θ :=
  (hasDerivAt_phi2X sys Y θ).deriv

/-- Ordinary 1D derivative `HasDerivAt (phi2Y sys X) (dphi2Y sys dθ) dθ` of the second-coordinate
restriction of `f₂` (Section 4.2, ``, lines 298–301). -/
theorem hasDerivAt_phi2Y (sys : RigidPendulum) (X dθ : ℝ) :
    HasDerivAt (phi2Y sys X) (dphi2Y sys dθ) dθ := by
  have hfun : phi2Y sys X =
      fun y : ℝ ↦ -(sys.g / sys.R) * Real.sin X - (sys.b / sys.rotInertia) * y :=
    funext (phi2Y_apply sys X)
  rw [hfun, dphi2Y_apply]
  simpa using ((hasDerivAt_id dθ).const_mul (sys.b / sys.rotInertia)).const_sub
    (-(sys.g / sys.R) * Real.sin X)

/-- 1D derivative identity `deriv (phi2Y sys X) dθ = dphi2Y sys dθ` for the second-coordinate
restriction of `f₂` (Section 4.2, ``, lines 298–301). -/
theorem der2dtheta (sys : RigidPendulum) (X dθ : ℝ) :
    deriv (phi2Y sys X) dθ = dphi2Y sys dθ :=
  (hasDerivAt_phi2Y sys X dθ).deriv

/-- PVS lemma `restr1x1` (Section 4.2, ``, line 324): `phi1_x` restricts `f₁` along the
first coordinate at `P`. -/
theorem restr1x1 (P : EuclideanSpace ℝ (Fin 2)) :
    IsFirstCoordRestriction (phi1X (P 1)) pendulumGF1 P := by
  rw [isFirstCoordRestriction_iff]
  intro x
  simp

/-- `phi1_y` restricts `f₁` along the second coordinate at `P` (Section 4.2, ``,
line 324). -/
theorem restr1y1 (P : EuclideanSpace ℝ (Fin 2)) :
    IsSecondCoordRestriction (phi1Y (P 0)) pendulumGF1 P := by
  rw [isSecondCoordRestriction_iff]
  intro y
  simp

/-- `phi2_x` restricts `f₂` along the first coordinate at `P` (Section 4.2, ``,
line 324). -/
theorem restr2x1 (sys : RigidPendulum) (P : EuclideanSpace ℝ (Fin 2)) :
    IsFirstCoordRestriction (phi2X sys (P 1)) (pendulumGF2 sys) P := by
  rw [isFirstCoordRestriction_iff]
  intro x
  simp

/-- `phi2_y` restricts `f₂` along the second coordinate at `P` (Section 4.2, ``,
line 324). -/
theorem restr2y1 (sys : RigidPendulum) (P : EuclideanSpace ℝ (Fin 2)) :
    IsSecondCoordRestriction (phi2Y sys (P 0)) (pendulumGF2 sys) P := by
  rw [isSecondCoordRestriction_iff]
  intro y
  simp

/-- PVS lemma `extens1` (Section 4.2, ``, lines 325–326): `dphi1_x` and `dphi1_y` restrict
`df1_dx` and `df1_dy` along the first and second coordinates at `P`. -/
theorem extens1 (P : EuclideanSpace ℝ (Fin 2)) :
    IsFirstCoordRestriction dphi1X df1Dx P ∧ IsSecondCoordRestriction dphi1Y df1Dy P := by
  rw [isFirstCoordRestriction_iff, isSecondCoordRestriction_iff]
  exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- PVS lemma `extens2` (Section 4.2, ``, lines 325–326): `dphi2_x` and `dphi2_y` restrict
`df2_dx` and `df2_dy` along the first and second coordinates at `P`. -/
theorem extens2 (sys : RigidPendulum) (P : EuclideanSpace ℝ (Fin 2)) :
    IsFirstCoordRestriction (dphi2X sys) (df2Dx sys) P ∧
      IsSecondCoordRestriction (dphi2Y sys) (df2Dy sys) P := by
  rw [isFirstCoordRestriction_iff, isSecondCoordRestriction_iff]
  exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Model-consistency identification `partialDeriv pendulumGF1 0 p = df1Dx p` via the 3-step PVS
pattern (`restr1x1`, `der1theta`, `extens1`). -/
@[grind =]
theorem partialDeriv_pendulumGF1_zero (p : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv pendulumGF1 0 p = df1Dx p :=
  (partialDeriv_zero_eq_of_firstCoordRestriction
    (restr1x1 p) (der1theta (p 1)) (extens1 p).1).symm

/-- Model-consistency identification `partialDeriv pendulumGF1 1 p = df1Dy p` via the 3-step PVS
pattern (`restr1y1`, `der1dtheta`, `extens1`). -/
@[grind =]
theorem partialDeriv_pendulumGF1_one (p : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv pendulumGF1 1 p = df1Dy p :=
  (partialDeriv_one_eq_of_secondCoordRestriction
    (restr1y1 p) (der1dtheta (p 0)) (extens1 p).2).symm

/-- Model-consistency identification `partialDeriv (pendulumGF2 sys) 0 p = df2Dx sys p` via the
3-step PVS pattern (`restr2x1`, `der2theta`, `extens2`). -/
@[grind =]
theorem partialDeriv_pendulumGF2_zero (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv (pendulumGF2 sys) 0 p = df2Dx sys p :=
  (partialDeriv_zero_eq_of_firstCoordRestriction
    (restr2x1 sys p) (der2theta sys (p 1)) (extens2 sys p).1).symm

/-- Model-consistency identification `partialDeriv (pendulumGF2 sys) 1 p = df2Dy sys p` via the
3-step PVS pattern (`restr2y1`, `der2dtheta`, `extens2`). -/
@[grind =]
theorem partialDeriv_pendulumGF2_one (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv (pendulumGF2 sys) 1 p = df2Dy sys p :=
  (partialDeriv_one_eq_of_secondCoordRestriction
    (restr2y1 sys p) (der2dtheta sys (p 0)) (extens2 sys p).2).symm

/-- The canonical Jacobian matrix `jacobianMatrix (pendulumField sys) p` agrees at every state `p`
with the matrix of declared partial derivatives `!![df1Dx p, df1Dy p; df2Dx sys p, df2Dy sys p]`
(Section 4.3, ``, lines 358–362, and Section 5, ``, lines 456–457). -/
theorem jacobianMatrix_pendulumField (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    jacobianMatrix (pendulumField sys) p =
      !![df1Dx p, df1Dy p;
         df2Dx sys p, df2Dy sys p] := by
  have h0 : (fun q ↦ pendulumField sys q 0) = pendulumGF1 := funext fun q ↦ by simp
  have h1 : (fun q ↦ pendulumField sys q 1) = pendulumGF2 sys := funext fun q ↦ by simp
  ext i j
  rw [jacobianMatrix_apply]
  fin_cases i <;> fin_cases j
  · change partialDeriv (fun q ↦ pendulumField sys q 0) 0 p = df1Dx p
    rw [h0]
    exact partialDeriv_pendulumGF1_zero p
  · change partialDeriv (fun q ↦ pendulumField sys q 0) 1 p = df1Dy p
    rw [h0]
    exact partialDeriv_pendulumGF1_one p
  · change partialDeriv (fun q ↦ pendulumField sys q 1) 0 p = df2Dx sys p
    rw [h1]
    exact partialDeriv_pendulumGF2_zero sys p
  · change partialDeriv (fun q ↦ pendulumField sys q 1) 1 p = df2Dy sys p
    rw [h1]
    exact partialDeriv_pendulumGF2_one sys p

/-- PVS check `exist_pd1P1?` (Section 4.2, ``, line 342): at least one coordinate
restriction of `f₁` through `P₁` is differentiable at `P₁`. -/
theorem exist_pd1P1 :
    DifferentiableAt ℝ (phi1X (eqPoint1 1)) (eqPoint1 0) ∨
      DifferentiableAt ℝ (phi1Y (eqPoint1 0)) (eqPoint1 1) :=
  Or.inr (hasDerivAt_phi1Y (eqPoint1 0) (eqPoint1 1)).differentiableAt

/-- PVS check `continuous_pdx1P1?` (Section 4.2, ``, line 345): `df1_dx` is continuous at
`P₁`. -/
theorem continuous_pdx1P1 : ContinuousAt df1Dx eqPoint1 := by
  have hfun : df1Dx = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) := funext df1Dx_apply
  rw [hfun]
  exact continuousAt_const

/-- Existence of a differentiable coordinate restriction of `f₂` through `P₁` (Section 4.2,
``, lines 341–346). -/
theorem exist_pd2P1 (sys : RigidPendulum) :
    DifferentiableAt ℝ (phi2X sys (eqPoint1 1)) (eqPoint1 0) ∨
      DifferentiableAt ℝ (phi2Y sys (eqPoint1 0)) (eqPoint1 1) :=
  Or.inr (hasDerivAt_phi2Y sys (eqPoint1 0) (eqPoint1 1)).differentiableAt

/-- Continuity of `df2_dx` at `P₁` (Section 4.2, ``, lines 344–346). -/
theorem continuous_pdx2P1 (sys : RigidPendulum) : ContinuousAt (df2Dx sys) eqPoint1 := by
  have hfun : df2Dx sys = fun p : EuclideanSpace ℝ (Fin 2) ↦ -(sys.g / sys.R) * Real.cos (p 0) :=
    funext (df2Dx_apply sys)
  rw [hfun]
  have h : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ -(sys.g / sys.R) * Real.cos (p 0)) :=
    continuous_const.mul (Real.continuous_cos.comp (PiLp.continuous_apply 2 _ 0))
  exact h.continuousAt

/-- Existence of a differentiable coordinate restriction of `f₁` through `P₂` (Section 5,
``, lines 448–457). -/
theorem exist_pd1P2 :
    DifferentiableAt ℝ (phi1X (eqPoint2 1)) (eqPoint2 0) ∨
      DifferentiableAt ℝ (phi1Y (eqPoint2 0)) (eqPoint2 1) :=
  Or.inr (hasDerivAt_phi1Y (eqPoint2 0) (eqPoint2 1)).differentiableAt

/-- Continuity of `df1_dx` at `P₂` (Section 5, ``, lines 448–457). -/
theorem continuous_pdx1P2 : ContinuousAt df1Dx eqPoint2 := by
  have hfun : df1Dx = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) := funext df1Dx_apply
  rw [hfun]
  exact continuousAt_const

/-- Existence of a differentiable coordinate restriction of `f₂` through `P₂` (Section 5,
``, lines 448–457). -/
theorem exist_pd2P2 (sys : RigidPendulum) :
    DifferentiableAt ℝ (phi2X sys (eqPoint2 1)) (eqPoint2 0) ∨
      DifferentiableAt ℝ (phi2Y sys (eqPoint2 0)) (eqPoint2 1) :=
  Or.inr (hasDerivAt_phi2Y sys (eqPoint2 0) (eqPoint2 1)).differentiableAt

/-- Continuity of `df2_dx` at `P₂` (Section 5, ``, lines 448–457). -/
theorem continuous_pdx2P2 (sys : RigidPendulum) : ContinuousAt (df2Dx sys) eqPoint2 := by
  have hfun : df2Dx sys = fun p : EuclideanSpace ℝ (Fin 2) ↦ -(sys.g / sys.R) * Real.cos (p 0) :=
    funext (df2Dx_apply sys)
  rw [hfun]
  have h : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ -(sys.g / sys.R) * Real.cos (p 0)) :=
    continuous_const.mul (Real.continuous_cos.comp (PiLp.continuous_apply 2 _ 0))
  exact h.continuousAt

/-- Multivariable Fréchet derivative of `pendulumGF1` at any state `p`, proved via the elementary
calculus sufficient condition `hasFDerivAt_fin2_of_hasDerivAt_one_and_continuousAt_zero` from
Section 4.2 (``, lines 333–347). -/
theorem hasFDerivAt_pendulumGF1 (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt pendulumGF1 (planarGradCLM (df1Dx p) (df1Dy p)) p := by
  have hcont : ContinuousAt df1Dx p := by
    have hfun : df1Dx = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) := funext df1Dx_apply
    rw [hfun]
    exact continuousAt_const
  refine hasFDerivAt_fin2_of_hasDerivAt_one_and_continuousAt_zero zero_lt_one ?_ ?_ hcont
  · have h := (hasDerivAt_coordSlice_of_isCoordRestriction
      (isSecondCoordRestriction_iff_isCoordRestriction.mp (restr1y1 p))
      (hasDerivAt_phi1Y (p 0) (p 1))).1
    simpa using h
  · intro q _
    have h := (hasDerivAt_coordSlice_of_isCoordRestriction
      (isFirstCoordRestriction_iff_isCoordRestriction.mp (restr1x1 q))
      (hasDerivAt_phi1X (q 1) (q 0))).1
    simpa using h

/-- Multivariable Fréchet derivative of `pendulumGF2 sys` at any state `p`, proved via the
elementary calculus sufficient condition `hasFDerivAt_fin2_of_hasDerivAt_one_and_continuousAt_zero`
from Section 4.2 (``, lines 333–347). -/
theorem hasFDerivAt_pendulumGF2 (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (pendulumGF2 sys) (planarGradCLM (df2Dx sys p) (df2Dy sys p)) p := by
  have hcont : Continuous (df2Dx sys) := by
    have hfun : df2Dx sys = fun q : EuclideanSpace ℝ (Fin 2) ↦ -(sys.g / sys.R) * Real.cos (q 0) :=
      funext (df2Dx_apply sys)
    rw [hfun]
    exact continuous_const.mul (Real.continuous_cos.comp (PiLp.continuous_apply 2 _ 0))
  refine hasFDerivAt_fin2_of_hasDerivAt_one_and_continuousAt_zero zero_lt_one ?_ ?_
    hcont.continuousAt
  · have h := (hasDerivAt_coordSlice_of_isCoordRestriction
      (isSecondCoordRestriction_iff_isCoordRestriction.mp (restr2y1 sys p))
      (hasDerivAt_phi2Y sys (p 0) (p 1))).1
    simpa using h
  · intro q _
    have h := (hasDerivAt_coordSlice_of_isCoordRestriction
      (isFirstCoordRestriction_iff_isCoordRestriction.mp (restr2x1 sys q))
      (hasDerivAt_phi2X sys (q 1) (q 0))).1
    simpa using h

/-- Multivariable Fréchet derivative of the autonomous pendulum vector field `pendulumField sys` at
any state `p` (Section 4, ``, lines 180–188, and Section 4.2, ``, lines
330–347). -/
theorem hasFDerivAt_pendulumField (sys : RigidPendulum) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (pendulumField sys) (planarMatrixCLM (jacobianMatrix (pendulumField sys) p)) p := by
  rw [jacobianMatrix_pendulumField]
  have hfun : pendulumField sys = fun q ↦ vect2 (pendulumGF1 q) (pendulumGF2 sys q) :=
    funext (pendulumField_def sys)
  rw [hfun]
  exact (hasFDerivAt_vect2_of_hasFDerivAt
    (hasFDerivAt_pendulumGF1 p) (hasFDerivAt_pendulumGF2 sys p)).1

/-- Multivariable Fréchet differentiability of `pendulumGF1` at `P₁` (Section 4.2, ``,
lines 333–347). -/
theorem differentiableAt_pendulumGF1_eqPoint1 : DifferentiableAt ℝ pendulumGF1 eqPoint1 :=
  (hasFDerivAt_pendulumGF1 eqPoint1).differentiableAt

/-- Multivariable Fréchet differentiability of `pendulumGF2 sys` at `P₁` (Section 4.2, ``,
lines 333–347). -/
theorem differentiableAt_pendulumGF2_eqPoint1 (sys : RigidPendulum) :
    DifferentiableAt ℝ (pendulumGF2 sys) eqPoint1 :=
  (hasFDerivAt_pendulumGF2 sys eqPoint1).differentiableAt

/-- Multivariable Fréchet differentiability of `pendulumGF1` at `P₂` (Section 5, ``,
lines 448–457). -/
theorem differentiableAt_pendulumGF1_eqPoint2 : DifferentiableAt ℝ pendulumGF1 eqPoint2 :=
  (hasFDerivAt_pendulumGF1 eqPoint2).differentiableAt

/-- Multivariable Fréchet differentiability of `pendulumGF2 sys` at `P₂` (Section 5, ``,
lines 448–457). -/
theorem differentiableAt_pendulumGF2_eqPoint2 (sys : RigidPendulum) :
    DifferentiableAt ℝ (pendulumGF2 sys) eqPoint2 :=
  (hasFDerivAt_pendulumGF2 sys eqPoint2).differentiableAt

end Papers.arxiv_2108_02964

end

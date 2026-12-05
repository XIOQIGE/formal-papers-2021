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

public import Papers.arxiv_2103_14166.BregmanContinuous
public import Papers.arxiv_2103_14166.ExtendedDiscrete
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Lie.RightInvariantVectorField

/-!
# Discrete-Time Bregman Lagrangian and Lie Group Variational Integrator

Formalization of Section III.B of Taeyoung Lee, Molei Tao, and Melvin Leok, *Variational Symplectic
Accelerated Optimization on Lie Groups* (`arXiv:2103.14166v1`,
`CDC21.1.tex`, Section III.B) under standard Lean axioms: the
discrete Bregman Lagrangian (`\label{eqn:Ld}`), time-scaling weights $\phi, \theta$, Proposition 3
(`\label{prop:DEL_Breg}`, `\label{eqn:muk_Breg}`–`\label{eqn:Ekp_Breg}`), and self-adjointness /
time-reversal symmetry of extended discrete Lagrangians.

## Main declarations

* `Papers.«arxiv-2103.14166».bregmanPhi`, `bregmanPhiDeriv`, `bregmanTheta`, `bregmanThetaDeriv`,
  `hasDerivAt_bregmanPhi`, `hasDerivAt_bregmanTheta`, `bregmanTimeMidpoint_eq`,
  `bregmanDiscreteLagrangian`: time weights, midpoint identity, and discrete Lagrangian
  (`\label{eqn:Ld}`).
* `Papers.«arxiv-2103.14166».discreteMomentumMinus_bregmanDiscreteLagrangian`,
  `discreteMomentumPlus_bregmanDiscreteLagrangian`,
  `discreteMomentumPlus_bregmanDiscreteLagrangian_eq_dualAd`,
  `discreteEnergyMinus_bregmanDiscreteLagrangian`,
  `discreteEnergyPlus_bregmanDiscreteLagrangian`,
  `satisfiesDiscreteEL_bregmanDiscreteLagrangian_iff`: Proposition 3 (`\label{prop:DEL_Breg}`).
* `Papers.«arxiv-2103.14166».IsSelfAdjointDiscreteLagrangian`,
  `isSelfAdjointDiscreteLagrangian_bregman`, `discreteActionSum_reverse`,
  `extLegendreTransformPlus_reverse`, `extLegendreTransformMinus_reverse`,
  `satisfiesDiscreteEL_reverse`: self-adjointness and time-reversal symmetry.

## Source correspondence

In `CDC21.1.tex` (`arXiv:2103.14166v1`):
* `\label{eqn:Ld}` (lines 333–343): `bregmanPhi`, `bregmanPhiDeriv`, `bregmanTheta`,
  `bregmanThetaDeriv`, `bregmanTimeMidpoint_eq`, `bregmanDiscreteLagrangian`.
* `\label{prop:DEL_Breg}`, `\label{eqn:muk_Breg}`–`\label{eqn:Ekp_Breg}` (lines 345–355, 362–364):
  momentum/energy identities and `satisfiesDiscreteEL_bregmanDiscreteLagrangian_iff`.
* Line 367: `IsSelfAdjointDiscreteLagrangian`, `isSelfAdjointDiscreteLagrangian_bregman`,
  `discreteActionSum_reverse`, `extLegendreTransform{Plus,Minus}_reverse`,
  `satisfiesDiscreteEL_reverse`.
-/

public section
noncomputable section

namespace Papers.arxiv_2103_14166

open Function Manifold Set TauCeti TauCeti.Lie
open scoped ContDiff Manifold

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Time Weights and Discrete Bregman Lagrangian -/

section DiscreteBregmanDefs

/-- Kinetic time-scaling weight $\phi(t) = t^{\lambda p + 1} / p$ (`CDC21.1.tex` line 341). -/
def bregmanPhi (p lam t : ℝ) : ℝ := t ^ (lam * p + 1) / p
theorem bregmanPhi_def (p lam : ℝ) : bregmanPhi p lam = fun t ↦ t ^ (lam * p + 1) / p := by rfl
@[simp] theorem bregmanPhi_apply (p lam t : ℝ) :
    bregmanPhi p lam t = t ^ (lam * p + 1) / p := by rfl

/-- Derivative formula $\phi'(t) = (\lambda p + 1) t^{\lambda p} / p$ for `bregmanPhi`. -/
def bregmanPhiDeriv (p lam t : ℝ) : ℝ := (lam * p + 1) * t ^ (lam * p) / p
theorem bregmanPhiDeriv_def (p lam : ℝ) :
    bregmanPhiDeriv p lam = fun t ↦ (lam * p + 1) * t ^ (lam * p) / p := by rfl
@[simp] theorem bregmanPhiDeriv_apply (p lam t : ℝ) :
    bregmanPhiDeriv p lam t = (lam * p + 1) * t ^ (lam * p) / p := by rfl

/-- Potential time-scaling weight $\theta(t) = C p t^{(\lambda + 1)p - 1}$ (`CDC21.1.tex`
line 342). -/
def bregmanTheta (p C lam t : ℝ) : ℝ := C * p * t ^ ((lam + 1) * p - 1)
theorem bregmanTheta_def (p C lam : ℝ) :
    bregmanTheta p C lam = fun t ↦ C * p * t ^ ((lam + 1) * p - 1) := by rfl
@[simp] theorem bregmanTheta_apply (p C lam t : ℝ) :
    bregmanTheta p C lam t = C * p * t ^ ((lam + 1) * p - 1) := by rfl

/-- Derivative formula $\theta'(t) = C p ((\lambda + 1) p - 1) t^{(\lambda + 1)p - 2}$. -/
def bregmanThetaDeriv (p C lam t : ℝ) : ℝ :=
  C * p * ((lam + 1) * p - 1) * t ^ ((lam + 1) * p - 2)
theorem bregmanThetaDeriv_def (p C lam : ℝ) :
    bregmanThetaDeriv p C lam =
      fun t ↦ C * p * ((lam + 1) * p - 1) * t ^ ((lam + 1) * p - 2) := by rfl
@[simp] theorem bregmanThetaDeriv_apply (p C lam t : ℝ) :
    bregmanThetaDeriv p C lam t =
      C * p * ((lam + 1) * p - 1) * t ^ ((lam + 1) * p - 2) := by rfl

/-- Derivative of `bregmanPhi p lam` on $(0, \infty)$. -/
theorem hasDerivAt_bregmanPhi (p lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (bregmanPhi p lam) (bregmanPhiDeriv p lam t) t := by
  have hrp : HasDerivAt (fun τ : ℝ ↦ τ ^ (lam * p + 1)) ((lam * p + 1) * t ^ (lam * p)) t := by
    simpa only [add_sub_cancel_right] using
      Real.hasDerivAt_rpow_const (p := lam * p + 1) (Or.inl ht.ne')
  simpa only [bregmanPhi_def, bregmanPhiDeriv_apply] using hrp.div_const p

/-- Derivative of `bregmanTheta p C lam` on $(0, \infty)$. -/
theorem hasDerivAt_bregmanTheta (p C lam : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (bregmanTheta p C lam) (bregmanThetaDeriv p C lam t) t := by
  have hrp : HasDerivAt (fun τ : ℝ ↦ τ ^ ((lam + 1) * p - 1))
      (((lam + 1) * p - 1) * t ^ ((lam + 1) * p - 2)) t := by
    have hexp : (lam + 1) * p - 1 - 1 = (lam + 1) * p - 2 := by ring
    simpa only [hexp] using Real.hasDerivAt_rpow_const (p := (lam + 1) * p - 1) (Or.inl ht.ne')
  simpa only [bregmanTheta_def, bregmanThetaDeriv_apply, mul_assoc] using hrp.const_mul (C * p)

/-- Midpoint time identity $t_{k,k+1} = t_k + (t_{k+1} - t_k)/2 = (t_k + t_{k+1})/2$. -/
theorem bregmanTimeMidpoint_eq (t₀ t₁ : ℝ) : t₀ + (t₁ - t₀) / 2 = (t₀ + t₁) / 2 := by ring

/-- Discrete Bregman Lagrangian (`\label{eqn:Ld}`, `CDC21.1.tex` lines 336–337):
$L_d(t_0, t_1, g_0, f_0) = \frac{\phi(t_{0,1})}{h_0} T_d(f_0) -
\frac{h_0}{2}\theta(t_0) f(g_0) - \frac{h_0}{2}\theta(t_1) f(g_0 f_0)$. -/
def bregmanDiscreteLagrangian {G : Type*} [Mul G]
    (T_d : G → ℝ) (p C lam : ℝ) (f : G → ℝ) (t₀ t₁ : ℝ) (g₀ f₀ : G) : ℝ :=
  (bregmanPhi p lam (t₀ + (t₁ - t₀) / 2) / (t₁ - t₀)) * T_d f₀ -
    ((t₁ - t₀) / 2) * bregmanTheta p C lam t₀ * f g₀ -
    ((t₁ - t₀) / 2) * bregmanTheta p C lam t₁ * f (g₀ * f₀)

theorem bregmanDiscreteLagrangian_def {G : Type*} [Mul G]
    (T_d : G → ℝ) (p C lam : ℝ) (f : G → ℝ) :
    bregmanDiscreteLagrangian T_d p C lam f = fun t₀ t₁ g₀ f₀ ↦
      (bregmanPhi p lam (t₀ + (t₁ - t₀) / 2) / (t₁ - t₀)) * T_d f₀ -
        ((t₁ - t₀) / 2) * bregmanTheta p C lam t₀ * f g₀ -
        ((t₁ - t₀) / 2) * bregmanTheta p C lam t₁ * f (g₀ * f₀) := by rfl

@[simp] theorem bregmanDiscreteLagrangian_apply {G : Type*} [Mul G]
    (T_d : G → ℝ) (p C lam : ℝ) (f : G → ℝ) (t₀ t₁ : ℝ) (g₀ f₀ : G) :
    bregmanDiscreteLagrangian T_d p C lam f t₀ t₁ g₀ f₀ =
      (bregmanPhi p lam (t₀ + (t₁ - t₀) / 2) / (t₁ - t₀)) * T_d f₀ -
        ((t₁ - t₀) / 2) * bregmanTheta p C lam t₀ * f g₀ -
        ((t₁ - t₀) / 2) * bregmanTheta p C lam t₁ * f (g₀ * f₀) := by rfl

end DiscreteBregmanDefs

/-! ### 2. Proposition 3: Lie Group Variational Integrator for Bregman Dynamics -/

section DiscreteBregmanMomentum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local instance instLieGroupOneBregDisc : LieGroup I 1 G :=
  LieGroup.of_le (m := 1) (n := ∞) (by norm_num)

/-- **Proposition 3 (`\label{prop:DEL_Breg}`, `\label{eqn:mukp_Breg}`)**: direct formula for the
plus discrete momentum of `bregmanDiscreteLagrangian`. -/
theorem discreteMomentumPlus_bregmanDiscreteLagrangian
    {T_d f : G → ℝ} (p C lam t₀ t₁ : ℝ) {g₀ f₀ : G}
    (hT : MDifferentiableAt I 𝓘(ℝ, ℝ) T_d f₀)
    (hf₁ : MDifferentiableAt I 𝓘(ℝ, ℝ) f (g₀ * f₀)) :
    discreteMomentumPlus I (bregmanDiscreteLagrangian T_d p C lam f) t₀ t₁ g₀ f₀ =
      (bregmanPhi p lam (t₀ + (t₁ - t₀) / 2) / (t₁ - t₀)) • leftTrivializedDiff I T_d f₀ -
        (((t₁ - t₀) / 2) * bregmanTheta p C lam t₁) • leftTrivializedGrad I f (g₀ * f₀) := by
  let a : ℝ := bregmanPhi p lam (t₀ + (t₁ - t₀) / 2) / (t₁ - t₀)
  let b₀ : ℝ := ((t₁ - t₀) / 2) * bregmanTheta p C lam t₀
  let b₁ : ℝ := ((t₁ - t₀) / 2) * bregmanTheta p C lam t₁
  have hmul_l : MDifferentiableAt I I (fun y : G ↦ g₀ * y) f₀ :=
    (contMDiffAt_mul_left (I := I) (n := 1)).mdifferentiableAt one_ne_zero
  have hsub : (fun y : G ↦ bregmanDiscreteLagrangian T_d p C lam f t₀ t₁ g₀ y) =
      fun y ↦ (a * T_d y - b₀ * f g₀) - b₁ * f (g₀ * y) := funext fun y ↦ by
    simp only [bregmanDiscreteLagrangian_apply, a, b₀, b₁, mul_assoc]
  have hy0 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y : G ↦ a * T_d y) f₀ := hT.const_smul a
  have hy1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y : G ↦ a * T_d y - b₀ * f g₀) f₀ :=
    hy0.sub mdifferentiableAt_const
  have hy2_base : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y : G ↦ f (g₀ * y)) f₀ := hf₁.comp f₀ hmul_l
  have hy2 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y : G ↦ b₁ * f (g₀ * y)) f₀ :=
    hy2_base.const_smul b₁
  rw [discreteMomentumPlus_def, hsub, leftTrivializedDiff_sub hy1 hy2,
    leftTrivializedDiff_sub hy0 mdifferentiableAt_const, leftTrivializedDiff_const, sub_zero,
    leftTrivializedDiff_const_mul a hT, leftTrivializedDiff_const_mul b₁ hy2_base,
    leftTrivializedDiff_comp_mul_left g₀ f₀ hf₁, leftTrivializedGrad_def]

/-- **Proposition 3 (`\label{prop:DEL_Breg}`, `\label{eqn:muk_Breg}`)**: explicit minus discrete
momentum for `bregmanDiscreteLagrangian`. -/
theorem discreteMomentumMinus_bregmanDiscreteLagrangian
    {T_d f : G → ℝ} (p C lam t₀ t₁ : ℝ) {g₀ f₀ : G}
    (hT : MDifferentiableAt I 𝓘(ℝ, ℝ) T_d f₀)
    (hf₀ : MDifferentiableAt I 𝓘(ℝ, ℝ) f g₀)
    (hf₁ : MDifferentiableAt I 𝓘(ℝ, ℝ) f (g₀ * f₀)) :
    discreteMomentumMinus I (bregmanDiscreteLagrangian T_d p C lam f) t₀ t₁ g₀ f₀ =
      (bregmanPhi p lam (t₀ + (t₁ - t₀) / 2) / (t₁ - t₀)) •
          dualAd I f₀⁻¹ (leftTrivializedDiff I T_d f₀) +
        (((t₁ - t₀) / 2) * bregmanTheta p C lam t₀) • leftTrivializedGrad I f g₀ := by
  let a : ℝ := bregmanPhi p lam (t₀ + (t₁ - t₀) / 2) / (t₁ - t₀)
  let b₀ : ℝ := ((t₁ - t₀) / 2) * bregmanTheta p C lam t₀
  let b₁ : ℝ := ((t₁ - t₀) / 2) * bregmanTheta p C lam t₁
  have hmul_r : MDifferentiableAt I I (fun x : G ↦ x * f₀) g₀ :=
    (contMDiffAt_mul_right (I := I) (n := 1)).mdifferentiableAt one_ne_zero
  have hfx :
      leftTrivializedDiff I (fun x ↦ bregmanDiscreteLagrangian T_d p C lam f t₀ t₁ x f₀) g₀ =
        -b₀ • leftTrivializedGrad I f g₀ -
          b₁ • dualAd I f₀⁻¹ (leftTrivializedGrad I f (g₀ * f₀)) := by
    have hsub : (fun x : G ↦ bregmanDiscreteLagrangian T_d p C lam f t₀ t₁ x f₀) =
        fun x ↦ (a * T_d f₀ - b₀ * f x) - b₁ * f (x * f₀) := funext fun x ↦ by
      simp only [bregmanDiscreteLagrangian_apply, a, b₀, b₁, mul_assoc]
    have hx0 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x : G ↦ b₀ * f x) g₀ := hf₀.const_smul b₀
    have hx1 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x : G ↦ a * T_d f₀ - b₀ * f x) g₀ :=
      mdifferentiableAt_const.sub hx0
    have hx2_base : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x : G ↦ f (x * f₀)) g₀ := hf₁.comp g₀ hmul_r
    have hx2 : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun x : G ↦ b₁ * f (x * f₀)) g₀ :=
      hx2_base.const_smul b₁
    rw [hsub, leftTrivializedDiff_sub hx1 hx2,
      leftTrivializedDiff_sub mdifferentiableAt_const hx0, leftTrivializedDiff_const, zero_sub,
      leftTrivializedDiff_const_mul b₀ hf₀, leftTrivializedDiff_const_mul b₁ hx2_base,
      leftTrivializedDiff_comp_mul_right g₀ f₀ hf₁, leftTrivializedGrad_def,
      leftTrivializedGrad_def, neg_smul]
  have hfy :
      leftTrivializedDiff I (fun y ↦ bregmanDiscreteLagrangian T_d p C lam f t₀ t₁ g₀ y) f₀ =
        a • leftTrivializedDiff I T_d f₀ - b₁ • leftTrivializedGrad I f (g₀ * f₀) := by
    rw [← discreteMomentumPlus_def]
    exact discreteMomentumPlus_bregmanDiscreteLagrangian p C lam t₀ t₁ hT hf₁
  rw [discreteMomentumMinus_def, hfx, hfy, dualAd_sub, dualAd_smul, dualAd_smul, neg_smul]
  abel

/-- **Proposition 3 (`\label{prop:DEL_Breg}`, `\label{eqn:mukp_Breg}`)**: recursive coadjoint
update expressing $\mu_{k+1}$ in terms of $\mu_k$. -/
theorem discreteMomentumPlus_bregmanDiscreteLagrangian_eq_dualAd
    {T_d f : G → ℝ} (p C lam t₀ t₁ : ℝ) {g₀ f₀ : G}
    (hT : MDifferentiableAt I 𝓘(ℝ, ℝ) T_d f₀)
    (hf₀ : MDifferentiableAt I 𝓘(ℝ, ℝ) f g₀)
    (hf₁ : MDifferentiableAt I 𝓘(ℝ, ℝ) f (g₀ * f₀)) :
    discreteMomentumPlus I (bregmanDiscreteLagrangian T_d p C lam f) t₀ t₁ g₀ f₀ =
      dualAd I f₀
          (discreteMomentumMinus I (bregmanDiscreteLagrangian T_d p C lam f) t₀ t₁ g₀ f₀ -
            (((t₁ - t₀) / 2) * bregmanTheta p C lam t₀) • leftTrivializedGrad I f g₀) -
        (((t₁ - t₀) / 2) * bregmanTheta p C lam t₁) • leftTrivializedGrad I f (g₀ * f₀) := by
  rw [discreteMomentumPlus_bregmanDiscreteLagrangian p C lam t₀ t₁ hT hf₁,
    discreteMomentumMinus_bregmanDiscreteLagrangian p C lam t₀ t₁ hT hf₀ hf₁,
    add_sub_cancel_right, dualAd_smul, dualAd_apply_dualAd_inv]

end DiscreteBregmanMomentum

section DiscreteBregmanEnergy

private theorem hasDerivAt_fun_sub {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun τ ↦ u τ - v τ) (u' - v') t := by
  have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin 2, ![u, fun x ↦ -1 * v x] i τ)
      (∑ i : Fin 2, ![u', -1 * v'] i) t :=
    HasDerivAt.fun_sum fun i _ ↦ by
      fin_cases i <;> (first | exact hu | exact hv.const_mul (-1 : ℝ))
  have hfun : (fun τ ↦ ∑ i : Fin 2, ![u, fun x ↦ -1 * v x] i τ) = fun τ ↦ u τ - v τ :=
    funext fun τ ↦ by simp [Fin.sum_univ_two]; ring
  have hd : (∑ i : Fin 2, ![u', -1 * v'] i) = u' - v' := by simp [Fin.sum_univ_two]; ring
  rwa [hfun, hd] at hsum

private theorem hasDerivAt_bregmanDiscreteLagrangian_fst {G : Type*} [Mul G]
    (T_d : G → ℝ) (p C lam : ℝ) (f : G → ℝ)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hh : t₁ - t₀ ≠ 0) (g₀ f₀ : G) :
    HasDerivAt (fun τ ↦ bregmanDiscreteLagrangian T_d p C lam f τ t₁ g₀ f₀)
      ((bregmanPhiDeriv p lam ((t₀ + t₁) / 2) / (2 * (t₁ - t₀))) * T_d f₀ -
        ((t₁ - t₀) / 2) * bregmanThetaDeriv p C lam t₀ * f g₀ +
        (bregmanPhi p lam ((t₀ + t₁) / 2) / (t₁ - t₀) ^ 2) * T_d f₀ +
        (bregmanTheta p C lam t₀ / 2) * f g₀ +
        (bregmanTheta p C lam t₁ / 2) * f (g₀ * f₀)) t₀ := by
  have hmid : HasDerivAt (fun τ : ℝ ↦ τ + (t₁ - τ) / 2) (1 / 2 : ℝ) t₀ := by
    rw [show (fun τ : ℝ ↦ τ + (t₁ - τ) / 2) = fun τ ↦ (1 / 2 : ℝ) * τ + t₁ / 2 from
      funext fun τ ↦ by ring]
    exact (((hasDerivAt_id' t₀).const_mul (1 / 2 : ℝ)).add_const (t₁ / 2)).congr_deriv
      (by norm_num)
  have hphi : HasDerivAt (fun τ : ℝ ↦ bregmanPhi p lam (τ + (t₁ - τ) / 2))
      (bregmanPhiDeriv p lam ((t₀ + t₁) / 2) * (1 / 2)) t₀ := by
    simpa only [Function.comp_def, bregmanTimeMidpoint_eq] using
      ((hasDerivAt_bregmanPhi p lam (by linarith : 0 < t₀ + (t₁ - t₀) / 2)).comp t₀ hmid)
  have hden : HasDerivAt (fun τ : ℝ ↦ t₁ - τ) (-1 : ℝ) t₀ := by
    rw [show (fun τ : ℝ ↦ t₁ - τ) = fun τ ↦ t₁ + (-τ) from funext fun τ ↦ sub_eq_add_neg t₁ τ]
    exact (hasDerivAt_id' t₀).neg.const_add t₁
  have hterm1 : HasDerivAt
      (fun τ : ℝ ↦ (bregmanPhi p lam (τ + (t₁ - τ) / 2) / (t₁ - τ)) * T_d f₀)
      (((bregmanPhiDeriv p lam ((t₀ + t₁) / 2) * (1 / 2) * (t₁ - t₀) -
          bregmanPhi p lam ((t₀ + t₁) / 2) * (-1)) / (t₁ - t₀) ^ 2) * T_d f₀) t₀ := by
    simpa only [bregmanTimeMidpoint_eq] using (hphi.fun_div hden hh).mul_const (T_d f₀)
  have hhalf : HasDerivAt (fun τ : ℝ ↦ (t₁ - τ) / 2) (-1 / 2 : ℝ) t₀ :=
    (hden.div_const 2).congr_deriv (by norm_num)
  have hterm2 := (hhalf.mul (hasDerivAt_bregmanTheta p C lam ht₀)).mul_const (f g₀)
  have hterm3 := (hhalf.mul_const (bregmanTheta p C lam t₁)).mul_const (f (g₀ * f₀))
  refine (hasDerivAt_fun_sub (hasDerivAt_fun_sub hterm1 hterm2) hterm3).congr_deriv ?_
  field_simp [hh]; ring

private theorem hasDerivAt_bregmanDiscreteLagrangian_snd {G : Type*} [Mul G]
    (T_d : G → ℝ) (p C lam : ℝ) (f : G → ℝ)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hh : t₁ - t₀ ≠ 0) (g₀ f₀ : G) :
    HasDerivAt (fun τ ↦ bregmanDiscreteLagrangian T_d p C lam f t₀ τ g₀ f₀)
      (-(-(bregmanPhiDeriv p lam ((t₀ + t₁) / 2) / (2 * (t₁ - t₀))) * T_d f₀ +
        ((t₁ - t₀) / 2) * bregmanThetaDeriv p C lam t₁ * f (g₀ * f₀) +
        (bregmanPhi p lam ((t₀ + t₁) / 2) / (t₁ - t₀) ^ 2) * T_d f₀ +
        (bregmanTheta p C lam t₀ / 2) * f g₀ +
        (bregmanTheta p C lam t₁ / 2) * f (g₀ * f₀))) t₁ := by
  have hmid : HasDerivAt (fun τ : ℝ ↦ t₀ + (τ - t₀) / 2) (1 / 2 : ℝ) t₁ := by
    rw [show (fun τ : ℝ ↦ t₀ + (τ - t₀) / 2) = fun τ ↦ (1 / 2 : ℝ) * τ + t₀ / 2 from
      funext fun τ ↦ by ring]
    exact (((hasDerivAt_id' t₁).const_mul (1 / 2 : ℝ)).add_const (t₀ / 2)).congr_deriv
      (by norm_num)
  have hphi : HasDerivAt (fun τ : ℝ ↦ bregmanPhi p lam (t₀ + (τ - t₀) / 2))
      (bregmanPhiDeriv p lam ((t₀ + t₁) / 2) * (1 / 2)) t₁ := by
    simpa only [Function.comp_def, bregmanTimeMidpoint_eq] using
      ((hasDerivAt_bregmanPhi p lam (by linarith : 0 < t₀ + (t₁ - t₀) / 2)).comp t₁ hmid)
  have hden : HasDerivAt (fun τ : ℝ ↦ τ - t₀) (1 : ℝ) t₁ := by
    rw [show (fun τ : ℝ ↦ τ - t₀) = fun τ ↦ τ + (-t₀) from funext fun τ ↦ sub_eq_add_neg τ t₀]
    exact (hasDerivAt_id' t₁).add_const (-t₀)
  have hterm1 : HasDerivAt
      (fun τ : ℝ ↦ (bregmanPhi p lam (t₀ + (τ - t₀) / 2) / (τ - t₀)) * T_d f₀)
      (((bregmanPhiDeriv p lam ((t₀ + t₁) / 2) * (1 / 2) * (t₁ - t₀) -
          bregmanPhi p lam ((t₀ + t₁) / 2) * 1) / (t₁ - t₀) ^ 2) * T_d f₀) t₁ := by
    simpa only [bregmanTimeMidpoint_eq] using (hphi.fun_div hden hh).mul_const (T_d f₀)
  have hhalf : HasDerivAt (fun τ : ℝ ↦ (τ - t₀) / 2) (1 / 2 : ℝ) t₁ :=
    (hden.div_const 2).congr_deriv (by norm_num)
  have hterm2 := (hhalf.mul_const (bregmanTheta p C lam t₀)).mul_const (f g₀)
  have hterm3 := (hhalf.mul (hasDerivAt_bregmanTheta p C lam ht₁)).mul_const (f (g₀ * f₀))
  refine (hasDerivAt_fun_sub (hasDerivAt_fun_sub hterm1 hterm2) hterm3).congr_deriv ?_
  field_simp [hh]; ring

/-- **Proposition 3 (`\label{prop:DEL_Breg}`, `\label{eqn:Ek_Breg}`)**: explicit minus discrete
energy $E_k$ for `bregmanDiscreteLagrangian`. -/
theorem discreteEnergyMinus_bregmanDiscreteLagrangian {G : Type*} [Mul G]
    (T_d : G → ℝ) (p C lam : ℝ) (f : G → ℝ)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hh : t₁ - t₀ ≠ 0) (g₀ f₀ : G) :
    discreteEnergyMinus (bregmanDiscreteLagrangian T_d p C lam f) t₀ t₁ g₀ f₀ =
      (bregmanPhiDeriv p lam ((t₀ + t₁) / 2) / (2 * (t₁ - t₀))) * T_d f₀ -
        ((t₁ - t₀) / 2) * bregmanThetaDeriv p C lam t₀ * f g₀ +
        (bregmanPhi p lam ((t₀ + t₁) / 2) / (t₁ - t₀) ^ 2) * T_d f₀ +
        (bregmanTheta p C lam t₀ / 2) * f g₀ +
        (bregmanTheta p C lam t₁ / 2) * f (g₀ * f₀) := by
  rw [discreteEnergyMinus_def]
  exact (hasDerivAt_bregmanDiscreteLagrangian_fst T_d p C lam f ht₀ ht₁ hh g₀ f₀).deriv

/-- **Proposition 3 (`\label{prop:DEL_Breg}`, `\label{eqn:Ekp_Breg}`)**: explicit plus discrete
energy $E_{k+1}$ for `bregmanDiscreteLagrangian`. -/
theorem discreteEnergyPlus_bregmanDiscreteLagrangian {G : Type*} [Mul G]
    (T_d : G → ℝ) (p C lam : ℝ) (f : G → ℝ)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (hh : t₁ - t₀ ≠ 0) (g₀ f₀ : G) :
    discreteEnergyPlus (bregmanDiscreteLagrangian T_d p C lam f) t₀ t₁ g₀ f₀ =
      -(bregmanPhiDeriv p lam ((t₀ + t₁) / 2) / (2 * (t₁ - t₀))) * T_d f₀ +
        ((t₁ - t₀) / 2) * bregmanThetaDeriv p C lam t₁ * f (g₀ * f₀) +
        (bregmanPhi p lam ((t₀ + t₁) / 2) / (t₁ - t₀) ^ 2) * T_d f₀ +
        (bregmanTheta p C lam t₀ / 2) * f g₀ +
        (bregmanTheta p C lam t₁ / 2) * f (g₀ * f₀) := by
  rw [discreteEnergyPlus_def,
    (hasDerivAt_bregmanDiscreteLagrangian_snd T_d p C lam f ht₀ ht₁ hh g₀ f₀).deriv, neg_neg]

end DiscreteBregmanEnergy

section DiscreteBregmanEL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **Proposition 3 (`\label{prop:DEL_Breg}`)**: characterization of `SatisfiesDiscreteEL` for
`bregmanDiscreteLagrangian` along a discrete trajectory `(t, g, f)` by the explicit momentum and
energy matching equations (`\label{eqn:muk_Breg}`–`\label{eqn:Ekp_Breg}`). -/
theorem satisfiesDiscreteEL_bregmanDiscreteLagrangian_iff
    (T_d : G → ℝ) (p C lam : ℝ) (obj : G → ℝ) {N : ℕ}
    (t : Fin (N + 1) → ℝ) (g : Fin (N + 1) → G) (f : Fin N → G)
    (hkin : IsDiscreteKinematics g f)
    (ht_pos : ∀ i : Fin (N + 1), 0 < t i)
    (ht_ne : ∀ k : Fin N, t k.succ - t k.castSucc ≠ 0)
    (hT : ∀ k : Fin N, MDifferentiableAt I 𝓘(ℝ, ℝ) T_d (f k))
    (hobj : ∀ i : Fin (N + 1), MDifferentiableAt I 𝓘(ℝ, ℝ) obj (g i)) :
    SatisfiesDiscreteEL I (bregmanDiscreteLagrangian T_d p C lam obj) t g f ↔
      ∀ (k : Fin N) (hk : k.1 + 1 < N),
        let k' : Fin N := ⟨k.1 + 1, hk⟩
        let h_k := t k.succ - t k.castSucc
        let h_k' := t k'.succ - t k'.castSucc
        let t_mid := (t k.castSucc + t k.succ) / 2
        let t_mid' := (t k'.castSucc + t k'.succ) / 2
        (bregmanPhi p lam t_mid / h_k) • leftTrivializedDiff I T_d (f k) -
            ((h_k / 2) * bregmanTheta p C lam (t k.succ)) •
              leftTrivializedGrad I obj (g k.succ) =
          (bregmanPhi p lam t_mid' / h_k') •
              dualAd I (f k')⁻¹ (leftTrivializedDiff I T_d (f k')) +
            ((h_k' / 2) * bregmanTheta p C lam (t k'.castSucc)) •
              leftTrivializedGrad I obj (g k'.castSucc) ∧
        -(bregmanPhiDeriv p lam t_mid / (2 * h_k)) * T_d (f k) +
            (h_k / 2) * bregmanThetaDeriv p C lam (t k.succ) * obj (g k.succ) +
            (bregmanPhi p lam t_mid / h_k ^ 2) * T_d (f k) +
            (bregmanTheta p C lam (t k.castSucc) / 2) * obj (g k.castSucc) +
            (bregmanTheta p C lam (t k.succ) / 2) * obj (g k.succ) =
          (bregmanPhiDeriv p lam t_mid' / (2 * h_k')) * T_d (f k') -
            (h_k' / 2) * bregmanThetaDeriv p C lam (t k'.castSucc) * obj (g k'.castSucc) +
            (bregmanPhi p lam t_mid' / h_k' ^ 2) * T_d (f k') +
            (bregmanTheta p C lam (t k'.castSucc) / 2) * obj (g k'.castSucc) +
            (bregmanTheta p C lam (t k'.succ) / 2) * obj (g k'.succ) := by
  rw [satisfiesDiscreteEL_iff_momentum_energy_match]
  refine forall₂_congr fun k hk ↦ ?_
  dsimp only
  let k' : Fin N := ⟨k.1 + 1, hk⟩
  have hkin_k : g k.castSucc * f k = g k.succ := ((isDiscreteKinematics_iff g f).mp hkin k).symm
  have hkin_k' : g k'.castSucc * f k' = g k'.succ :=
    ((isDiscreteKinematics_iff g f).mp hkin k').symm
  have hobj_k1 : MDifferentiableAt I 𝓘(ℝ, ℝ) obj (g k.castSucc * f k) := by
    rw [hkin_k]; exact hobj k.succ
  have hobj_k'1 : MDifferentiableAt I 𝓘(ℝ, ℝ) obj (g k'.castSucc * f k') := by
    rw [hkin_k']; exact hobj k'.succ
  rw [discreteMomentumPlus_bregmanDiscreteLagrangian p C lam (t k.castSucc) (t k.succ)
      (hT k) hobj_k1,
    discreteMomentumMinus_bregmanDiscreteLagrangian p C lam (t k'.castSucc) (t k'.succ)
      (hT k') (hobj k'.castSucc) hobj_k'1,
    discreteEnergyPlus_bregmanDiscreteLagrangian T_d p C lam obj (ht_pos k.castSucc)
      (ht_pos k.succ) (ht_ne k) (g k.castSucc) (f k),
    discreteEnergyMinus_bregmanDiscreteLagrangian T_d p C lam obj (ht_pos k'.castSucc)
      (ht_pos k'.succ) (ht_ne k') (g k'.castSucc) (f k'),
    bregmanTimeMidpoint_eq, bregmanTimeMidpoint_eq, hkin_k, hkin_k']

end DiscreteBregmanEL

/-! ### 3. Self-Adjointness and Time-Reversal Symmetry -/

section SelfAdjointDiscreteLagrangian

section GroupSelfAdjoint

variable {G : Type*} [Group G]

/-- A discrete Lagrangian $L_d$ is **self-adjoint** (`CDC21.1.tex` line 367) if
$-L_d(t_1, t_0, g_0 f_0, f_0^{-1}) = L_d(t_0, t_1, g_0, f_0)$. -/
def IsSelfAdjointDiscreteLagrangian (L_d : ℝ → ℝ → G → G → ℝ) : Prop :=
  ∀ t₀ t₁ : ℝ, ∀ g₀ f₀ : G, -L_d t₁ t₀ (g₀ * f₀) f₀⁻¹ = L_d t₀ t₁ g₀ f₀

theorem isSelfAdjointDiscreteLagrangian_def (L_d : ℝ → ℝ → G → G → ℝ) :
    IsSelfAdjointDiscreteLagrangian L_d =
      (∀ t₀ t₁ : ℝ, ∀ g₀ f₀ : G, -L_d t₁ t₀ (g₀ * f₀) f₀⁻¹ = L_d t₀ t₁ g₀ f₀) := by rfl

@[simp] theorem isSelfAdjointDiscreteLagrangian_iff (L_d : ℝ → ℝ → G → G → ℝ) :
    IsSelfAdjointDiscreteLagrangian L_d ↔
      ∀ t₀ t₁ : ℝ, ∀ g₀ f₀ : G, -L_d t₁ t₀ (g₀ * f₀) f₀⁻¹ = L_d t₀ t₁ g₀ f₀ := by rfl

/-- **Self-adjointness of `bregmanDiscreteLagrangian`** (`CDC21.1.tex` line 367): whenever
$T_d(f_0^{-1}) = T_d(f_0)$ for all $f_0 \in G$, `bregmanDiscreteLagrangian` is self-adjoint. -/
theorem isSelfAdjointDiscreteLagrangian_bregman
    (T_d : G → ℝ) (p C lam : ℝ) (f : G → ℝ) (hT : ∀ f₀ : G, T_d f₀⁻¹ = T_d f₀) :
    IsSelfAdjointDiscreteLagrangian (bregmanDiscreteLagrangian T_d p C lam f) := by
  rw [isSelfAdjointDiscreteLagrangian_iff]
  intro t₀ t₁ g₀ f₀
  simp only [bregmanDiscreteLagrangian_apply, hT f₀, mul_inv_cancel_right]
  have hmid : t₁ + (t₀ - t₁) / 2 = t₀ + (t₁ - t₀) / 2 := by ring
  have hstep : t₀ - t₁ = -(t₁ - t₀) := by ring
  rw [hmid, hstep, div_neg]; ring

private theorem fin_rev_castSucc_rev {N : ℕ} (j : Fin N) : j.rev.castSucc.rev = j.succ := by
  ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega
private theorem fin_rev_succ_rev {N : ℕ} (j : Fin N) : j.rev.succ.rev = j.castSucc := by
  ext; simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega
private theorem fin_castSucc_rev {N : ℕ} (k : Fin N) : k.castSucc.rev = k.rev.succ := by
  simpa only [Fin.rev_rev] using fin_rev_castSucc_rev k.rev
private theorem fin_succ_rev {N : ℕ} (k : Fin N) : k.succ.rev = k.rev.castSucc := by
  simpa only [Fin.rev_rev] using fin_rev_succ_rev k.rev

/-- Discrete kinematics is preserved under time/path reversal `(g.rev, (f.rev)⁻¹)`. -/
theorem isDiscreteKinematics_reverse {N : ℕ}
    {g : Fin (N + 1) → G} {f : Fin N → G} (hkin : IsDiscreteKinematics g f) :
    IsDiscreteKinematics (fun i ↦ g i.rev) (fun k ↦ (f k.rev)⁻¹) := by
  rw [isDiscreteKinematics_iff] at hkin ⊢
  intro k; rw [fin_castSucc_rev k, fin_succ_rev k, hkin k.rev, mul_inv_cancel_right]

/-- **Time-reversal antisymmetry of the extended discrete action sum**: for any self-adjoint
discrete Lagrangian, reversing an extended discrete path negates `discreteActionSum`. -/
theorem discreteActionSum_reverse
    (L_d : ℝ → ℝ → G → G → ℝ) (hsa : IsSelfAdjointDiscreteLagrangian L_d)
    {N : ℕ} (t : Fin (N + 1) → ℝ) (g : Fin (N + 1) → G) :
    discreteActionSum L_d (fun i ↦ t i.rev) (fun i ↦ g i.rev) =
      -discreteActionSum L_d t g := by
  rw [discreteActionSum_def, discreteActionSum_def, ← Finset.sum_neg_distrib]
  refine (Equiv.sum_comp Fin.revPerm _).symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  change L_d (t j.rev.castSucc.rev) (t j.rev.succ.rev) (g j.rev.castSucc.rev)
      ((g j.rev.castSucc.rev)⁻¹ * g j.rev.succ.rev) =
    -L_d (t j.castSucc) (t j.succ) (g j.castSucc) ((g j.castSucc)⁻¹ * g j.succ)
  rw [fin_rev_castSucc_rev j, fin_rev_succ_rev j]
  have hf : (g j.succ)⁻¹ * g j.castSucc = ((g j.castSucc)⁻¹ * g j.succ)⁻¹ := by
    rw [mul_inv_rev, inv_inv]
  have hg : g j.succ = g j.castSucc * ((g j.castSucc)⁻¹ * g j.succ) := by
    rw [mul_inv_cancel_left]
  rw [hf]; conv_lhs => arg 3; rw [hg]
  rw [← hsa (t j.castSucc) (t j.succ) (g j.castSucc) ((g j.castSucc)⁻¹ * g j.succ), neg_neg]

/-- Time-reversal identity mapping plus discrete energy to minus discrete energy. -/
theorem discreteEnergyPlus_reverse
    (L_d : ℝ → ℝ → G → G → ℝ) (hsa : IsSelfAdjointDiscreteLagrangian L_d)
    (t₀ t₁ : ℝ) (g₀ f₀ : G) :
    discreteEnergyPlus L_d t₁ t₀ (g₀ * f₀) f₀⁻¹ = discreteEnergyMinus L_d t₀ t₁ g₀ f₀ := by
  rw [discreteEnergyPlus_def, discreteEnergyMinus_def]
  have hfun : (fun τ : ℝ ↦ L_d t₁ τ (g₀ * f₀) f₀⁻¹) = -(fun τ ↦ L_d τ t₁ g₀ f₀) :=
    funext fun τ ↦ by dsimp only [Pi.neg_apply]; rw [← hsa τ t₁ g₀ f₀, neg_neg]
  rw [hfun, deriv.neg, neg_neg]

/-- Time-reversal identity mapping minus discrete energy to plus discrete energy. -/
theorem discreteEnergyMinus_reverse
    (L_d : ℝ → ℝ → G → G → ℝ) (hsa : IsSelfAdjointDiscreteLagrangian L_d)
    (t₀ t₁ : ℝ) (g₀ f₀ : G) :
    discreteEnergyMinus L_d t₁ t₀ (g₀ * f₀) f₀⁻¹ = discreteEnergyPlus L_d t₀ t₁ g₀ f₀ := by
  have h := discreteEnergyPlus_reverse L_d hsa t₁ t₀ (g₀ * f₀) f₀⁻¹
  simp only [mul_inv_cancel_right, inv_inv] at h
  exact h.symm

end GroupSelfAdjoint

section LieGroupReversal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local instance instLieGroupOneRev : LieGroup I 1 G :=
  LieGroup.of_le (m := 1) (n := ∞) (by norm_num)

/-- Time-reversal identity mapping plus discrete momentum to minus discrete momentum. -/
theorem discreteMomentumPlus_reverse
    (L_d : ℝ → ℝ → G → G → ℝ) (hsa : IsSelfAdjointDiscreteLagrangian L_d)
    {t₀ t₁ : ℝ} {g₀ f₀ : G}
    (hL_diff : MDifferentiableAt (I.prod I) 𝓘(ℝ, ℝ)
      (fun q : G × G ↦ L_d t₀ t₁ q.1 q.2) (g₀, f₀)) :
    discreteMomentumPlus I L_d t₁ t₀ (g₀ * f₀) f₀⁻¹ =
      discreteMomentumMinus I L_d t₀ t₁ g₀ f₀ := by
  rw [discreteMomentumPlus_def, discreteMomentumMinus_def]
  let φ : G → G × G := fun y ↦ (g₀ * f₀ * y, y⁻¹)
  have hfun : (fun y : G ↦ L_d t₁ t₀ (g₀ * f₀) y) =
      fun y : G ↦ -((fun q : G × G ↦ L_d t₀ t₁ q.1 q.2) (φ y)) := funext fun y ↦ by
    dsimp only [φ]
    have h := hsa t₀ t₁ (g₀ * f₀ * y) y⁻¹
    simp only [mul_inv_cancel_right, inv_inv] at h
    rw [← h, neg_neg]
  have h1 : MDifferentiableAt I I (fun y : G ↦ g₀ * f₀ * y) f₀⁻¹ :=
    (contMDiffAt_mul_left (I := I) (n := 1)).mdifferentiableAt one_ne_zero
  have h2 : MDifferentiableAt I I (fun y : G ↦ y⁻¹) f₀⁻¹ :=
    (contMDiff_inv I 1).mdifferentiableAt one_ne_zero
  have hpt : φ f₀⁻¹ = (g₀, f₀) := by simp [φ]
  have hL_pt : MDifferentiableAt (I.prod I) 𝓘(ℝ, ℝ)
      (fun q : G × G ↦ L_d t₀ t₁ q.1 q.2) (φ f₀⁻¹) := by
    rw [hpt]; exact hL_diff
  have hcomp := (h1.hasMFDerivAt.prodMk h2.hasMFDerivAt).mfderiv
  rw [hfun, leftTrivializedDiff_neg]
  ext η
  simp only [leftTrivializedDiff_apply, neg_apply]
  have hv1 : mfderiv I I (fun y : G ↦ g₀ * f₀ * y) f₀⁻¹ (mulInvariantVectorField η f₀⁻¹) =
      mulInvariantVectorField η (φ f₀⁻¹).1 :=
    mfderiv_mul_left_mulInvariantVectorField (I := I) (g₀ * f₀) f₀⁻¹ η
  have hv2 : mfderiv I I (fun y : G ↦ y⁻¹) f₀⁻¹ (mulInvariantVectorField η f₀⁻¹) =
      -mulInvariantVectorField (adjointContinuousLinearMap (I := I) ((φ f₀⁻¹).2)⁻¹ η)
        (φ f₀⁻¹).2 := by
    rw [GroupLieAlgebra.mfderiv_inv_mulInvariantVectorField η f₀⁻¹]
    congr 1
    have hR := TauCeti.Lie.mfderiv_mul_right_mulInvariantVectorField (I := I) (f₀⁻¹)⁻¹ 1 η
    rw [mulInvariantVectorField_one, one_mul] at hR
    rw [mulRightInvariantVectorField_apply]
    exact hR
  let v : TangentSpace (I.prod I) (φ f₀⁻¹) :=
    ((mulInvariantVectorField η (φ f₀⁻¹).1 : E),
      (-mulInvariantVectorField (adjointContinuousLinearMap (I := I) ((φ f₀⁻¹).2)⁻¹ η)
        (φ f₀⁻¹).2 : E))
  have hprod_val : mfderiv I (I.prod I) φ f₀⁻¹ (mulInvariantVectorField η f₀⁻¹) = v := by
    have hv : mfderiv I (I.prod I) φ f₀⁻¹ (mulInvariantVectorField η f₀⁻¹) =
        (mfderiv I I (fun y : G ↦ g₀ * f₀ * y) f₀⁻¹ (mulInvariantVectorField η f₀⁻¹),
          mfderiv I I (fun y : G ↦ y⁻¹) f₀⁻¹ (mulInvariantVectorField η f₀⁻¹)) :=
      DFunLike.congr_fun hcomp (mulInvariantVectorField η f₀⁻¹)
    rw [hv1, hv2] at hv; exact hv
  rw [show (fun y ↦ (fun q : G × G ↦ L_d t₀ t₁ q.1 q.2) (φ y)) =
      (fun q : G × G ↦ L_d t₀ t₁ q.1 q.2) ∘ φ from rfl,
    mfderiv_comp_apply f₀⁻¹ hL_pt (h1.prodMk h2) (mulInvariantVectorField η f₀⁻¹),
    hprod_val, mfderiv_prod_eq_add_apply hL_pt (v := v)]
  dsimp only [v]
  rw [map_neg, ← leftTrivializedDiff_apply, ← leftTrivializedDiff_apply]
  simp only [φ, mul_inv_cancel_right, inv_inv, add_apply, neg_apply, dualAd_apply]
  abel

private theorem mdifferentiableAt_reverse_of_selfAdjoint
    (L_d : ℝ → ℝ → G → G → ℝ) (hsa : IsSelfAdjointDiscreteLagrangian L_d)
    {t₀ t₁ : ℝ} {g₀ f₀ : G}
    (hL_diff : MDifferentiableAt (I.prod I) 𝓘(ℝ, ℝ)
      (fun q : G × G ↦ L_d t₀ t₁ q.1 q.2) (g₀, f₀)) :
    MDifferentiableAt (I.prod I) 𝓘(ℝ, ℝ)
      (fun q : G × G ↦ L_d t₁ t₀ q.1 q.2) (g₀ * f₀, f₀⁻¹) := by
  have hfun : (fun q : G × G ↦ L_d t₁ t₀ q.1 q.2) =
      fun q ↦ -(fun p : G × G ↦ L_d t₀ t₁ p.1 p.2) (q.1 * q.2, q.2⁻¹) := funext fun q ↦ by
    dsimp only; rw [← hsa t₀ t₁ (q.1 * q.2) q.2⁻¹, mul_inv_cancel_right, inv_inv, neg_neg]
  have hmul : MDifferentiableAt (I.prod I) I (fun q : G × G ↦ q.1 * q.2) (g₀ * f₀, f₀⁻¹) :=
    (contMDiff_mul I 1).mdifferentiableAt one_ne_zero
  have hinv : MDifferentiableAt (I.prod I) I (fun q : G × G ↦ q.2⁻¹) (g₀ * f₀, f₀⁻¹) :=
    ((contMDiff_inv I 1).mdifferentiableAt one_ne_zero).comp _ mdifferentiableAt_snd
  have hpt : ((g₀ * f₀) * f₀⁻¹, (f₀⁻¹)⁻¹) = (g₀, f₀) := by simp
  rw [hfun]
  exact (MDifferentiableAt.comp (g₀ * f₀, f₀⁻¹) (by rwa [hpt]) (hmul.prodMk hinv)).neg

/-- Time-reversal identity mapping minus discrete momentum to plus discrete momentum. -/
theorem discreteMomentumMinus_reverse
    (L_d : ℝ → ℝ → G → G → ℝ) (hsa : IsSelfAdjointDiscreteLagrangian L_d)
    {t₀ t₁ : ℝ} {g₀ f₀ : G}
    (hL_diff : MDifferentiableAt (I.prod I) 𝓘(ℝ, ℝ)
      (fun q : G × G ↦ L_d t₀ t₁ q.1 q.2) (g₀, f₀)) :
    discreteMomentumMinus I L_d t₁ t₀ (g₀ * f₀) f₀⁻¹ =
      discreteMomentumPlus I L_d t₀ t₁ g₀ f₀ := by
  have h := discreteMomentumPlus_reverse (I := I) L_d hsa
    (mdifferentiableAt_reverse_of_selfAdjoint (I := I) L_d hsa hL_diff)
  simp only [mul_inv_cancel_right, inv_inv] at h
  exact h.symm

/-- **Extended discrete Legendre transform symmetry (`\mathbb{F}^+` to `\mathbb{F}^-`)**:
$\mathbb{F}^+ L_d(t_1, t_0, g_0 f_0, f_0^{-1}) = \mathbb{F}^- L_d(t_0, t_1, g_0, f_0)$. -/
theorem extLegendreTransformPlus_reverse
    (L_d : ℝ → ℝ → G → G → ℝ) (hsa : IsSelfAdjointDiscreteLagrangian L_d)
    {t₀ t₁ : ℝ} {g₀ f₀ : G}
    (hL_diff : MDifferentiableAt (I.prod I) 𝓘(ℝ, ℝ)
      (fun q : G × G ↦ L_d t₀ t₁ q.1 q.2) (g₀, f₀)) :
    extLegendreTransformPlus I L_d t₁ t₀ (g₀ * f₀) f₀⁻¹ =
      extLegendreTransformMinus I L_d t₀ t₁ g₀ f₀ := by
  rw [extLegendreTransformPlus_def, extLegendreTransformMinus_def, mul_inv_cancel_right,
    discreteEnergyPlus_reverse L_d hsa t₀ t₁ g₀ f₀,
    discreteMomentumPlus_reverse (I := I) L_d hsa hL_diff]

/-- **Extended discrete Legendre transform symmetry (`\mathbb{F}^-` to `\mathbb{F}^+`)**:
$\mathbb{F}^- L_d(t_1, t_0, g_0 f_0, f_0^{-1}) = \mathbb{F}^+ L_d(t_0, t_1, g_0, f_0)$. -/
theorem extLegendreTransformMinus_reverse
    (L_d : ℝ → ℝ → G → G → ℝ) (hsa : IsSelfAdjointDiscreteLagrangian L_d)
    {t₀ t₁ : ℝ} {g₀ f₀ : G}
    (hL_diff : MDifferentiableAt (I.prod I) 𝓘(ℝ, ℝ)
      (fun q : G × G ↦ L_d t₀ t₁ q.1 q.2) (g₀, f₀)) :
    extLegendreTransformMinus I L_d t₁ t₀ (g₀ * f₀) f₀⁻¹ =
      extLegendreTransformPlus I L_d t₀ t₁ g₀ f₀ := by
  rw [extLegendreTransformMinus_def, extLegendreTransformPlus_def,
    discreteEnergyMinus_reverse L_d hsa t₀ t₁ g₀ f₀,
    discreteMomentumMinus_reverse (I := I) L_d hsa hL_diff]

/-- **Time-reversal symmetry of the discrete Euler–Lagrange equations** (`CDC21.1.tex` line 367):
for any self-adjoint discrete Lagrangian $L_d$, an extended discrete trajectory $(t, g, f)$
satisfying discrete kinematics and spatial differentiability satisfies `SatisfiesDiscreteEL` iff
the time-reversed trajectory `(t.rev, g.rev, (f.rev)⁻¹)` satisfies `SatisfiesDiscreteEL`. -/
theorem satisfiesDiscreteEL_reverse
    (L_d : ℝ → ℝ → G → G → ℝ) (hsa : IsSelfAdjointDiscreteLagrangian L_d)
    {N : ℕ} (t : Fin (N + 1) → ℝ) (g : Fin (N + 1) → G) (f : Fin N → G)
    (hkin : IsDiscreteKinematics g f)
    (hL_diff : ∀ k : Fin N, MDifferentiableAt (I.prod I) 𝓘(ℝ, ℝ)
      (fun q : G × G ↦ L_d (t k.castSucc) (t k.succ) q.1 q.2) (g k.castSucc, f k)) :
    SatisfiesDiscreteEL I L_d (fun i ↦ t i.rev) (fun i ↦ g i.rev) (fun k ↦ (f k.rev)⁻¹) ↔
      SatisfiesDiscreteEL I L_d t g f := by
  rw [satisfiesDiscreteEL_iff_momentum_energy_match, satisfiesDiscreteEL_iff_momentum_energy_match]
  have hstep : ∀ (k : Fin N) (hk : k.1 + 1 < N) (j : Fin N) (hj : j.1 + 1 < N),
      (⟨k.1 + 1, hk⟩ : Fin N).rev = j →
      let k' : Fin N := ⟨k.1 + 1, hk⟩
      let j' : Fin N := ⟨j.1 + 1, hj⟩
      (discreteMomentumPlus I L_d (t k.castSucc.rev) (t k.succ.rev) (g k.castSucc.rev)
          (f k.rev)⁻¹ =
        discreteMomentumMinus I L_d (t k'.castSucc.rev) (t k'.succ.rev) (g k'.castSucc.rev)
          (f k'.rev)⁻¹ ∧
      discreteEnergyPlus L_d (t k.castSucc.rev) (t k.succ.rev) (g k.castSucc.rev) (f k.rev)⁻¹ =
        discreteEnergyMinus L_d (t k'.castSucc.rev) (t k'.succ.rev) (g k'.castSucc.rev)
          (f k'.rev)⁻¹) ↔
      (discreteMomentumPlus I L_d (t j.castSucc) (t j.succ) (g j.castSucc) (f j) =
        discreteMomentumMinus I L_d (t j'.castSucc) (t j'.succ) (g j'.castSucc) (f j') ∧
      discreteEnergyPlus L_d (t j.castSucc) (t j.succ) (g j.castSucc) (f j) =
        discreteEnergyMinus L_d (t j'.castSucc) (t j'.succ) (g j'.castSucc) (f j')) := by
    intro k hk j hj hkj k' j'
    have hrev_k : k.rev = j' := by
      have hval := congrArg Fin.val hkj
      simp only [Fin.val_rev] at hval
      ext; simp only [j', Fin.val_rev]; omega
    rw [← hkj, fin_castSucc_rev k, fin_succ_rev k, fin_castSucc_rev k', fin_succ_rev k',
      hrev_k, hkj, (isDiscreteKinematics_iff g f).mp hkin j',
      (isDiscreteKinematics_iff g f).mp hkin j,
      discreteMomentumPlus_reverse (I := I) L_d hsa (hL_diff j'),
      discreteMomentumMinus_reverse (I := I) L_d hsa (hL_diff j),
      discreteEnergyPlus_reverse L_d hsa, discreteEnergyMinus_reverse L_d hsa]
    constructor <;> exact fun ⟨hm, he⟩ ↦ ⟨hm.symm, he.symm⟩
  constructor
  · intro h j hj
    let j' : Fin N := ⟨j.1 + 1, hj⟩
    let k : Fin N := j'.rev
    have hk : k.1 + 1 < N := by simp only [k, j', Fin.val_rev]; omega
    have hkj : (⟨k.1 + 1, hk⟩ : Fin N).rev = j := by
      ext; simp only [k, j', Fin.val_rev]; omega
    exact (hstep k hk j hj hkj).mp (h k hk)
  · intro h k hk
    let j : Fin N := (⟨k.1 + 1, hk⟩ : Fin N).rev
    have hj : j.1 + 1 < N := by simp only [j, Fin.val_rev]; omega
    exact (hstep k hk j hj rfl).mpr (h j hj)

end LieGroupReversal

end SelfAdjointDiscreteLagrangian

end Papers.arxiv_2103_14166

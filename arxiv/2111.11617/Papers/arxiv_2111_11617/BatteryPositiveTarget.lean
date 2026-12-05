module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "State
   Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and
   Batteries", arXiv:2111.11617 (v1), https://arxiv.org/abs/2111.11617. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Backstepping.BesselKernel
public import PaperLib.Analysis.PDE.Backstepping.EnergyEstimates
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_11617.BatteryPositiveObserverModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 5.3.2 (Part 1): Positive-Electrode Backstepping Kernels and Target System

Formalizes Section 5.3.2 (first half) of Koga and Krstic (`arXiv:2111.11617v1`) under standard
Lean axioms: the inverse and forward shifted Goursat backstepping kernels (`batteryKernelP`,
`batteryKernelQ`, `batteryKernelQDerivSum`), their Goursat PDEs, boundary conditions, Bessel
representations, invertible Volterra transformations (`batteryTargetW_inv`,
`batteryTargetW_of_inv`), and the moving-boundary target PDE, boundary conditions, and regularity
lemmas for `batteryTargetW`.

## Main declarations

* `Papers.arxiv_2111_11617.batteryKernelP`, `Papers.arxiv_2111_11617.batteryKernelQ`,
  `Papers.arxiv_2111_11617.batteryKernelQDerivSum`: backstepping kernels and derivative sum,
  with Goursat PDEs, diagonal/left boundary conditions, and `I₁`/`J₁` Bessel formulas.
* `Papers.arxiv_2111_11617.batteryTargetW`, `Papers.arxiv_2111_11617.batteryTargetWx`,
  `Papers.arxiv_2111_11617.batteryTargetWxx`, `Papers.arxiv_2111_11617.batteryTargetUt`,
  `Papers.arxiv_2111_11617.batteryTargetWt`: backstepping target state and explicit derivatives.
* `Papers.arxiv_2111_11617.batteryTargetW_inv`,
  `Papers.arxiv_2111_11617.batteryTargetW_of_inv`: exact shifted Volterra invertibility.
* `Papers.arxiv_2111_11617.batteryTargetW_bc_moving`,
  `Papers.arxiv_2111_11617.batteryTargetW_bc_origin`,
  `Papers.arxiv_2111_11617.batteryTargetW_pde`,
  `Papers.arxiv_2111_11617.batteryTargetWt_eq_pde`: target-system PDE and boundary conditions,
  with `ContinuousOn` and `HasDerivAt` lemmas for Lyapunov analysis.

## Source correspondence

* `root.tex` (`arXiv:2111.11617v1`), Section 5.3.2:
  `\eqref{Ch8:eqn:bst1}`–`\eqref{Ch8:eqn:bst2}`,
  `\eqref{Ch8:gain_cond_1}`–`\eqref{Ch8:Qcond}`,
  `\eqref{Ch8:eqn:cs:tar:PDE}`–`\eqref{Ch8:eqn:cs:tar:BC2}`, and
  `\eqref{Ch8:p-sol}`–`\eqref{Ch8:q-sol}`.

## Formalization Notes

None for the target equations formalized here (`batteryGainP` and `batteryGainQ` in
`BatteryPositiveObserverModel` carry the repaired gains solving `\eqref{Ch8:Pcond}` and
`\eqref{Ch8:Qcond}`).
-/

public section

noncomputable section

open Filter MeasureTheory PDE.Backstepping Set Topology

namespace Papers.arxiv_2111_11617

/-! ### 1. Backstepping Kernels and Target State Definitions -/

/-- Inverse backstepping kernel `p(x̄, ȳ) = goursatKernel (λ / D) x̄ ȳ`. -/
def batteryKernelP (D lam xbar ybar : ℝ) : ℝ := goursatKernel (lam / D) xbar ybar

/-- Definitional unfolding of `batteryKernelP`. -/
theorem batteryKernelP_def (D lam xbar ybar : ℝ) :
    batteryKernelP D lam xbar ybar = goursatKernel (lam / D) xbar ybar := by rfl

/-- Forward backstepping kernel `q(x̄, ȳ) = goursatKernel (-(λ / D)) x̄ ȳ`. -/
def batteryKernelQ (D lam xbar ybar : ℝ) : ℝ := goursatKernel (-(lam / D)) xbar ybar

/-- Definitional unfolding of `batteryKernelQ`. -/
theorem batteryKernelQ_def (D lam xbar ybar : ℝ) :
    batteryKernelQ D lam xbar ybar = goursatKernel (-(lam / D)) xbar ybar := by rfl

/-- Sum of first partial derivatives `q'(x̄, ȳ) = q_{x̄}(x̄, ȳ) + q_{ȳ}(x̄, ȳ)`. -/
def batteryKernelQDerivSum (D lam xbar ybar : ℝ) : ℝ :=
  goursatKernelDu (-(lam / D)) xbar ybar + goursatKernelDv (-(lam / D)) xbar ybar

/-- Definitional unfolding of `batteryKernelQDerivSum`. -/
theorem batteryKernelQDerivSum_def (D lam xbar ybar : ℝ) :
    batteryKernelQDerivSum D lam xbar ybar =
      goursatKernelDu (-(lam / D)) xbar ybar + goursatKernelDv (-(lam / D)) xbar ybar := by rfl

/-- Target backstepping state `w̃(x, t) = ũ(x, t) + ∫₀ˣ q(s(t) - x, s(t) - y) ũ(y, t) dy`. -/
def batteryTargetW (D lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t + ∫ y in (0 : ℝ)..x, batteryKernelQ D lam (s t - x) (s t - y) * u y t

/-- Definitional unfolding of `batteryTargetW`. -/
theorem batteryTargetW_def (D lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    batteryTargetW D lam s u x t =
      u x t + ∫ y in (0 : ℝ)..x, batteryKernelQ D lam (s t - x) (s t - y) * u y t := by rfl

/-- Explicit first spatial derivative `w̃_x(x, t)` of the backstepping target state. -/
def batteryTargetWx (D lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun y ↦ u y t) (Set.Icc 0 (s t)) x +
    batteryKernelQ D lam (s t - x) (s t - x) * u x t -
    ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / D)) (s t - x) (s t - y) * u y t

/-- Definitional unfolding of `batteryTargetWx`. -/
theorem batteryTargetWx_def (D lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    batteryTargetWx D lam s u x t =
      derivWithin (fun y ↦ u y t) (Set.Icc 0 (s t)) x +
        batteryKernelQ D lam (s t - x) (s t - x) * u x t -
        ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / D)) (s t - x) (s t - y) * u y t := by rfl

/-- Explicit second spatial derivative `w̃_{xx}(x, t)` of the backstepping target state. -/
def batteryTargetWxx (D lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun y ↦ derivWithin (fun z ↦ u z t) (Set.Icc 0 (s t)) y) (Set.Icc 0 (s t)) x +
    ((lam / D) / 2 - goursatKernelDu (-(lam / D)) (s t - x) (s t - x)) * u x t +
    batteryKernelQ D lam (s t - x) (s t - x) *
      derivWithin (fun y ↦ u y t) (Set.Icc 0 (s t)) x +
    ∫ y in (0 : ℝ)..x, goursatKernelDuu (-(lam / D)) (s t - x) (s t - y) * u y t

/-- Definitional unfolding of `batteryTargetWxx`. -/
theorem batteryTargetWxx_def (D lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    batteryTargetWxx D lam s u x t =
      derivWithin (fun y ↦ derivWithin (fun z ↦ u z t) (Set.Icc 0 (s t)) y) (Set.Icc 0 (s t)) x +
        ((lam / D) / 2 - goursatKernelDu (-(lam / D)) (s t - x) (s t - x)) * u x t +
        batteryKernelQ D lam (s t - x) (s t - x) *
          derivWithin (fun y ↦ u y t) (Set.Icc 0 (s t)) x +
        ∫ y in (0 : ℝ)..x, goursatKernelDuu (-(lam / D)) (s t - x) (s t - y) * u y t := by rfl

/-- Right-hand side `D ũ_{xx}(x, t) - P̄(s(t), x) ũ(0, t)` of the Cartesian error PDE. -/
def batteryTargetUt (D Rp lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  D * derivWithin (fun y ↦ derivWithin (fun z ↦ u z t) (Set.Icc 0 (s t)) y) (Set.Icc 0 (s t)) x -
    batteryTransformedGainP D Rp lam (s t) x * u 0 t

/-- Definitional unfolding of `batteryTargetUt`. -/
theorem batteryTargetUt_def (D Rp lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    batteryTargetUt D Rp lam s u x t =
      D * derivWithin (fun y ↦ derivWithin (fun z ↦ u z t) (Set.Icc 0 (s t)) y)
          (Set.Icc 0 (s t)) x -
        batteryTransformedGainP D Rp lam (s t) x * u 0 t := by rfl

/-- Explicit time derivative `w̃_t(x, t)` obtained by differentiating `batteryTargetW` in `t`. -/
def batteryTargetWt (D Rp lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  batteryTargetUt D Rp lam s u x t +
    ∫ y in (0 : ℝ)..x,
      (deriv s t * batteryKernelQDerivSum D lam (s t - x) (s t - y) * u y t +
        batteryKernelQ D lam (s t - x) (s t - y) * batteryTargetUt D Rp lam s u y t)

/-- Definitional unfolding of `batteryTargetWt`. -/
theorem batteryTargetWt_def (D Rp lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    batteryTargetWt D Rp lam s u x t =
      batteryTargetUt D Rp lam s u x t +
        ∫ y in (0 : ℝ)..x,
          (deriv s t * batteryKernelQDerivSum D lam (s t - x) (s t - y) * u y t +
            batteryKernelQ D lam (s t - x) (s t - y) * batteryTargetUt D Rp lam s u y t) := by
  rfl

/-! ### 2. Kernel PDEs, Boundary Conditions, Bessel Formulas, and Invertibility -/

/-- Goursat PDE for the inverse kernel `p`: `p_{x̄x̄} - p_{ȳȳ} = -(λ / D) p`. -/
theorem batteryKernelP_goursat_pde (D lam xbar ybar : ℝ) :
    deriv (fun x ↦ deriv (fun y ↦ batteryKernelP D lam y ybar) x) xbar -
      deriv (fun y ↦ deriv (fun z ↦ batteryKernelP D lam xbar z) y) ybar =
      -(lam / D) * batteryKernelP D lam xbar ybar := by
  simpa only [batteryKernelP_def] using deriv_deriv_goursatKernel_sub (lam / D) xbar ybar

/-- Diagonal boundary condition for `p`: `p(x̄, x̄) = ((λ / D) / 2) x̄`. -/
theorem batteryKernelP_diag (D lam xbar : ℝ) :
    batteryKernelP D lam xbar xbar = ((lam / D) / 2) * xbar :=
  goursatKernel_diag (lam / D) xbar

/-- Left-boundary vanishing condition for `p`: `p(0, ȳ) = 0`. -/
theorem batteryKernelP_zero_left (D lam ybar : ℝ) : batteryKernelP D lam 0 ybar = 0 :=
  goursatKernel_zero_left (lam / D) ybar

/-- Goursat PDE for the forward kernel `q`: `q_{x̄x̄} - q_{ȳȳ} = (λ / D) q`. -/
theorem batteryKernelQ_goursat_pde (D lam xbar ybar : ℝ) :
    deriv (fun x ↦ deriv (fun y ↦ batteryKernelQ D lam y ybar) x) xbar -
      deriv (fun y ↦ deriv (fun z ↦ batteryKernelQ D lam xbar z) y) ybar =
      (lam / D) * batteryKernelQ D lam xbar ybar := by
  simpa only [batteryKernelQ_def, neg_neg] using
    deriv_deriv_goursatKernel_sub (-(lam / D)) xbar ybar

/-- Diagonal boundary condition for `q`: `q(x̄, x̄) = -((λ / D) / 2) x̄`. -/
theorem batteryKernelQ_diag (D lam xbar : ℝ) :
    batteryKernelQ D lam xbar xbar = -((lam / D) / 2) * xbar := by
  rw [batteryKernelQ_def, goursatKernel_diag]; ring

/-- Left-boundary vanishing condition for `q`: `q(0, ȳ) = 0`. -/
theorem batteryKernelQ_zero_left (D lam ybar : ℝ) : batteryKernelQ D lam 0 ybar = 0 :=
  goursatKernel_zero_left (-(lam / D)) ybar

/-- Modified Bessel `I₁` representation of `batteryKernelP`. -/
theorem batteryKernelP_eq_besselI {D lam xbar ybar : ℝ}
    (h : 0 < (lam / D) * (ybar ^ 2 - xbar ^ 2)) :
    batteryKernelP D lam xbar ybar =
      (lam / D) * xbar *
        (Real.besselI 1 (Real.sqrt ((lam / D) * (ybar ^ 2 - xbar ^ 2))) /
          Real.sqrt ((lam / D) * (ybar ^ 2 - xbar ^ 2))) :=
  goursatKernel_eq_besselI h

/-- Ordinary Bessel `J₁` representation of `batteryKernelQ`. -/
theorem batteryKernelQ_eq_besselJ {D lam xbar ybar : ℝ}
    (h : 0 < (lam / D) * (ybar ^ 2 - xbar ^ 2)) :
    batteryKernelQ D lam xbar ybar =
      -(lam / D) * xbar *
        (Real.besselJ 1 (Real.sqrt ((lam / D) * (ybar ^ 2 - xbar ^ 2))) /
          Real.sqrt ((lam / D) * (ybar ^ 2 - xbar ^ 2))) := by
  have h' : 0 < (-(-(lam / D))) * (ybar ^ 2 - xbar ^ 2) := by simpa only [neg_neg] using h
  simpa only [batteryKernelQ_def, neg_neg, neg_mul] using goursatKernel_eq_besselJ h'

/-- Exact inverse Volterra transformation recovering `ũ` from `w̃` via `batteryKernelP`. -/
theorem batteryTargetW_inv {D lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContinuousOn (fun y ↦ u y t) (Set.uIcc 0 (s t))) (hx : x ∈ Set.uIcc 0 (s t)) :
    batteryTargetW D lam s u x t +
      ∫ y in (0 : ℝ)..x,
        batteryKernelP D lam (s t - x) (s t - y) * batteryTargetW D lam s u y t =
      u x t := by
  simpa only [batteryTargetW_def, batteryKernelP_def, batteryKernelQ_def, neg_neg] using
    volterra_lower_shifted_inv (σ := -(lam / D)) (s := s t) hu hx

/-- Exact forward Volterra identity recovering `w̃` from its inverse image `ũ`. -/
theorem batteryTargetW_of_inv {D lam s₀ x : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.uIcc 0 s₀)) (hx : x ∈ Set.uIcc 0 s₀) :
    (w x + ∫ z in (0 : ℝ)..x, batteryKernelP D lam (s₀ - x) (s₀ - z) * w z) +
      ∫ y in (0 : ℝ)..x,
        batteryKernelQ D lam (s₀ - x) (s₀ - y) *
          (w y + ∫ z in (0 : ℝ)..y, batteryKernelP D lam (s₀ - y) (s₀ - z) * w z) =
      w x := by
  simpa only [batteryKernelP_def, batteryKernelQ_def] using
    volterra_lower_shifted_inv (σ := lam / D) (s := s₀) hw hx

/-! ### 3. Private Calculus, Continuity, and Integration-by-Parts Helpers -/

private lemma hasDerivAt_const_sub_id (c x : ℝ) : HasDerivAt (fun y : ℝ ↦ c - y) (-1) x :=
  (hasDerivAt_id' x).const_sub c

private lemma hasDerivAt_sq_id (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  simpa only [sq] using ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).congr_deriv (by ring)

private lemma continuous_shift_pair (c : ℝ) {K : ℝ → ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ ↦ K (c - p.1) (c - p.2)) :=
  hK.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))

private lemma continuous_shift_snd (c x : ℝ) {K : ℝ → ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
    Continuous (fun y : ℝ ↦ K (c - x) (c - y)) :=
  hK.comp (continuous_const.prodMk (continuous_const.sub continuous_id))

private lemma continuous_shift_diag (c : ℝ) {K : ℝ → ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
    Continuous (fun x : ℝ ↦ K (c - x) (c - x)) :=
  hK.comp ((continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id))

private lemma integral_mul_deriv_eq_sub {a b : ℝ} (hab : a ≤ b) {f f' g g' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b)) (hg' : ContinuousOn g' (Set.Icc a b))
    (hdf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hdg : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) :
    ∫ x in a..b, f x * g' x = f b * g b - f a * g a - ∫ x in a..b, f' x * g x := by
  have hi1 : IntervalIntegrable (fun x ↦ f' x * g x) volume a b :=
    (hf'.mul hg).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun x ↦ f x * g' x) volume a b :=
    (hf.mul hg').intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hf.mul hg)
    (fun x hx ↦ (hdf x hx).mul (hdg x hx)) (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  simp only [Pi.mul_apply] at hftc; linarith

private lemma ibp_shifted_goursat {σ s x : ℝ} (hx0 : 0 ≤ x) {f f' f'' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 x)) (hf' : ContinuousOn f' (Set.Icc 0 x))
    (hf'' : ContinuousOn f'' (Set.Icc 0 x))
    (hdf : ∀ y ∈ Set.Ioo 0 x, HasDerivAt f (f' y) y)
    (hdf' : ∀ y ∈ Set.Ioo 0 x, HasDerivAt f' (f'' y) y) :
    ∫ y in (0 : ℝ)..x, goursatKernel σ (s - x) (s - y) * f'' y =
      goursatKernel σ (s - x) (s - x) * f' x - goursatKernel σ (s - x) s * f' 0 +
      goursatKernelDv σ (s - x) (s - x) * f x - goursatKernelDv σ (s - x) s * f 0 +
      ∫ y in (0 : ℝ)..x, goursatKernelDvv σ (s - x) (s - y) * f y := by
  have h1 := integral_mul_deriv_eq_sub hx0
    (continuous_shift_snd s x (continuous_goursatKernel σ)).continuousOn
    (continuous_shift_snd s x (continuous_goursatKernelDv σ)).neg.continuousOn hf' hf''
    (fun y _ ↦ ((hasDerivAt_goursatKernel_snd σ (s - x) (s - y)).comp y
      (hasDerivAt_const_sub_id s y)).congr_deriv (by simp only [Pi.neg_apply]; ring)) hdf'
  have h2 := integral_mul_deriv_eq_sub hx0
    (continuous_shift_snd s x (continuous_goursatKernelDv σ)).continuousOn
    (continuous_shift_snd s x (continuous_goursatKernelDvv σ)).neg.continuousOn hf hf'
    (fun y _ ↦ ((hasDerivAt_goursatKernelDv_snd σ (s - x) (s - y)).comp y
      (hasDerivAt_const_sub_id s y)).congr_deriv (by simp only [Pi.neg_apply]; ring)) hdf
  simp only [sub_zero, Pi.neg_apply, neg_mul, intervalIntegral.integral_neg] at h1 h2; linarith

private lemma goursat_duu_sub_dvv_integral {σ s x : ℝ} (hx0 : 0 ≤ x) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 x)) :
    (∫ y in (0 : ℝ)..x, goursatKernelDuu σ (s - x) (s - y) * f y) -
      (∫ y in (0 : ℝ)..x, goursatKernelDvv σ (s - x) (s - y) * f y) =
      -σ * ∫ y in (0 : ℝ)..x, goursatKernel σ (s - x) (s - y) * f y := by
  have hi1 : IntervalIntegrable (fun y ↦ goursatKernelDuu σ (s - x) (s - y) * f y) volume 0 x :=
    ((continuous_shift_snd s x (continuous_goursatKernelDuu σ)).continuousOn.mul
      hf).intervalIntegrable_of_Icc hx0
  have hi2 : IntervalIntegrable (fun y ↦ goursatKernelDvv σ (s - x) (s - y) * f y) volume 0 x :=
    ((continuous_shift_snd s x (continuous_goursatKernelDvv σ)).continuousOn.mul
      hf).intervalIntegrable_of_Icc hx0
  rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  linear_combination f y * goursatKernel_goursat_pde σ (s - x) (s - y)

private lemma hasDerivAt_goursatKernel_shift_diag {σ x y s' : ℝ} {s : ℝ → ℝ} {t : ℝ}
    (hs : HasDerivAt s s' t) :
    HasDerivAt (fun τ ↦ goursatKernel σ (s τ - x) (s τ - y))
      (s' * (goursatKernelDu σ (s t - x) (s t - y) +
        goursatKernelDv σ (s t - x) (s t - y))) t := by
  have hfun : (fun τ ↦ goursatKernel σ (s τ - x) (s τ - y)) =
      fun τ ↦ σ * (s τ - x) * normalizedBesselI 1 (σ * ((s τ - y) ^ 2 - (s τ - x) ^ 2)) :=
    funext fun τ ↦ goursatKernel_def σ (s τ - x) (s τ - y)
  rw [hfun]
  have hu := hs.sub_const x; have hv := hs.sub_const y
  have hζ := ((((hasDerivAt_sq_id (s t - y)).comp t hv).sub
    ((hasDerivAt_sq_id (s t - x)).comp t hu)).const_mul σ).congr_deriv
    (show _ = σ * (2 * (s t - y) * s' - 2 * (s t - x) * s') by ring)
  have hb : HasDerivAt (fun τ ↦ normalizedBesselI 1 (σ * ((s τ - y) ^ 2 - (s τ - x) ^ 2)))
      (1 / 2 * normalizedBesselI (1 + 1) (σ * ((s t - y) ^ 2 - (s t - x) ^ 2)) *
        (σ * (2 * (s t - y) * s' - 2 * (s t - x) * s'))) t :=
    (hasDerivAt_normalizedBesselI 1 _).comp t hζ
  refine ((hu.const_mul σ).mul hb).congr_deriv ?_
  rw [goursatKernelDu_def, goursatKernelDv_def]; ring

private lemma hasDerivAt_shifted_volterra_x {s x : ℝ} (hx : x ∈ Set.Ioo 0 s)
    {K Ku : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hKu : Continuous (fun p : ℝ × ℝ ↦ Ku p.1 p.2))
    (hdK : ∀ u v, HasDerivAt (fun ξ ↦ K ξ v) (Ku u v) u)
    (hf : ContinuousOn f (Set.Icc 0 s)) :
    HasDerivAt (fun ξ ↦ ∫ y in (0 : ℝ)..ξ, K (s - ξ) (s - y) * f y)
      (K (s - x) (s - x) * f x - ∫ y in (0 : ℝ)..x, Ku (s - x) (s - y) * f y) x := by
  set δ := min (x / 2) ((s - x) / 2)
  have hδ : 0 < δ := lt_min (half_pos hx.1) (half_pos (sub_pos.mpr hx.2))
  have hmap : MapsTo Prod.snd
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (x - δ) (x + δ) ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1} (Set.Icc 0 s) :=
    fun _ ⟨⟨_, hξ2⟩, hy0, hyξ⟩ ↦ ⟨hy0, by linarith [min_le_right (x / 2) ((s - x) / 2)]⟩
  have hI := hasDerivAt_integral_upper_self (a := 0) (x₀ := x) (δ := δ)
    (G := fun ξ y ↦ K (s - ξ) (s - y) * f y) (Gx := fun ξ y ↦ -(Ku (s - ξ) (s - y) * f y))
    hδ hx.1 ((continuous_shift_pair s hK).continuousOn.mul (hf.comp continuousOn_snd hmap))
    ((continuous_shift_pair s hKu).continuousOn.mul (hf.comp continuousOn_snd hmap)).neg
    (fun ξ y _ _ _ ↦ (((hdK (s - ξ) (s - y)).comp ξ (hasDerivAt_const_sub_id s ξ)).mul_const
      (f y)).congr_deriv (by ring))
  refine hI.congr_deriv ?_; simp only [intervalIntegral.integral_neg]; ring

private lemma continuousOn_integral_upper_param
    {P : Type*} [TopologicalSpace P] {S : Set P} {u : P → ℝ} {H : ℝ → P → ℝ}
    (hu_nn : ∀ p ∈ S, 0 ≤ u p) (hu_cont : ContinuousOn u S)
    (hH_cont : ContinuousOn (fun q : ℝ × P ↦ H q.1 q.2)
      {q : ℝ × P | q.2 ∈ S ∧ 0 ≤ q.1 ∧ q.1 ≤ u q.2}) :
    ContinuousOn (fun p ↦ ∫ y in (0 : ℝ)..u p, H y p) S := by
  let clamp : S × ℝ → ℝ × P := fun q ↦ (min (max q.2 0) (u q.1), q.1.1)
  have hclamp : Continuous clamp := ((continuous_snd.max continuous_const).min
    (hu_cont.domRestrict.comp continuous_fst)).prodMk (continuous_subtype_val.comp continuous_fst)
  have hH_tilde : Continuous (fun q : S × ℝ ↦ H (min (max q.2 0) (u q.1)) q.1.1) :=
    hH_cont.comp_continuous hclamp
      fun ⟨⟨p, hp⟩, y⟩ ↦ ⟨hp, le_min (le_max_right y 0) (hu_nn p hp), min_le_right _ _⟩
  have hcont_sub := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (a₀ := (0 : ℝ)) (μ := volume) (f := fun (p : S) (y : ℝ) ↦ H (min (max y 0) (u p)) p.1)
    hH_tilde hu_cont.domRestrict
  rw [continuousOn_iff_continuous_domRestrict]
  refine hcont_sub.congr fun ⟨p, hp⟩ ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
  dsimp only [Set.domRestrict_apply] at hy
  rw [Set.uIcc_of_le (hu_nn p hp)] at hy; rw [max_eq_left hy.1, min_eq_left hy.2]

private lemma continuousOn_integral_lower_param {t₁ t₂ : ℝ} {s : ℝ → ℝ} {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2)
      {q : (ℝ × ℝ) × ℝ | q.1.2 ∈ Set.Icc t₁ t₂ ∧ 0 ≤ q.1.1 ∧ q.1.1 ≤ s q.1.2 ∧
        0 ≤ q.2 ∧ q.2 ≤ q.1.1}) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.1, F p.1 p.2 y)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc t₁ t₂ ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2} :=
  continuousOn_integral_upper_param (fun _ hp ↦ hp.2.1) continuousOn_fst
    (hF.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun _ hq ↦ ⟨hq.1.1, hq.1.2.1, hq.1.2.2, hq.2.1, hq.2.2⟩)

private lemma continuousOn_integral_lower_slice {s₀ : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc 0 s₀ ×ˢ Set.Icc 0 s₀)) :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, F x y) (Set.Icc 0 s₀) :=
  (continuousOn_integral_lower_param (t₁ := 0) (t₂ := 0) (s := fun _ ↦ s₀)
    (F := fun x _ y ↦ F x y)
    (hF.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hq ↦ ⟨⟨hq.2.1, hq.2.2.1⟩, ⟨hq.2.2.2.1, hq.2.2.2.2.trans hq.2.2.1⟩⟩)).comp
    (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨⟨le_rfl, le_rfl⟩, hx.1, hx.2⟩

private lemma hasDerivWithinAt_integral_lower_zero {s₀ : ℝ} (hs₀ : 0 < s₀) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc 0 s₀ ×ˢ Set.Icc 0 s₀)) :
    HasDerivWithinAt (fun x ↦ ∫ y in (0 : ℝ)..x, G x y) (G 0 0) (Set.Icc 0 s₀) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
    (hG (0, 0) ⟨⟨le_rfl, hs₀.le⟩, ⟨le_rfl, hs₀.le⟩⟩) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun x hx hdist ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)
  rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hdist
  rw [slope_def_field, intervalIntegral.integral_same, sub_zero, sub_zero, Real.dist_eq]
  have hGx_int : IntervalIntegrable (fun y ↦ G x y) volume 0 x :=
    (hG.comp (continuousOn_const.prodMk continuousOn_id) fun _ (hy : _ ∈ Set.Icc 0 x) ↦
      ⟨⟨hx_pos.le, hx.1.2⟩, ⟨hy.1, hy.2.trans hx.1.2⟩⟩).intervalIntegrable_of_Icc hx_pos.le
  have hdiff_eq : (∫ y in (0 : ℝ)..x, G x y) / x - G 0 0 =
      (∫ y in (0 : ℝ)..x, (G x y - G 0 0)) / x := by
    rw [intervalIntegral.integral_sub hGx_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [hx_pos.ne']
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) (a := 0) (b := x)
    (f := fun y ↦ G x y - G 0 0) fun y hy ↦ by
      rw [Set.uIoc_of_le hx_pos.le] at hy; rw [Real.norm_eq_abs, ← Real.dist_eq]
      refine (hδ (x := (x, y)) ⟨⟨hx_pos.le, hx.1.2⟩, ⟨hy.1.le, hy.2.trans hx.1.2⟩⟩ ?_).le
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_pos hx_pos, abs_of_nonneg hy.1.le]
      exact max_lt hdist (lt_of_le_of_lt hy.2 hdist)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hx_pos] at hnorm
  have hlt : ε / 2 * x < ε * x := mul_lt_mul_of_pos_right (half_lt_self hε) hx_pos
  rw [hdiff_eq, abs_div, abs_of_pos hx_pos, div_lt_iff₀ hx_pos]; linarith

private lemma continuousOn_batteryTargetUt {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hRp : 0 < Rp) (hsol : IsBatteryCartesianError D Rp lam s u) :
    ContinuousOn (fun p : ℝ × ℝ ↦ batteryTargetUt D Rp lam s u p.1 p.2)
      {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2} := by
  set Ω : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2}
  have hs_p : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2) Ω :=
    hsol.interface_cont.comp continuousOn_snd fun _ hp ↦ hp.1.le
  have hP_c : ContinuousOn (fun p : ℝ × ℝ ↦ D * goursatKernelDv (lam / D) (s p.2 - p.1) (s p.2))
      Ω :=
    continuousOn_const.mul ((continuous_goursatKernelDv (lam / D)).comp_continuousOn
      ((hs_p.sub continuousOn_fst).prodMk hs_p))
  have hu0_c : ContinuousOn (fun p : ℝ × ℝ ↦ u 0 p.2) Ω :=
    hsol.state_cont.comp (continuousOn_const.prodMk continuousOn_snd) fun _ hp ↦
      mem_batteryCartesianDomain.mpr ⟨hp.1.le, le_rfl, (hsol.interface_bounds _ hp.1.le).1.le⟩
  have huxx_c : ContinuousOn (fun p : ℝ × ℝ ↦ D *
      derivWithin (fun y ↦ derivWithin (fun z ↦ u z p.2) (Set.Icc 0 (s p.2)) y)
        (Set.Icc 0 (s p.2)) p.1) Ω :=
    (continuousOn_const (c := D)).mul hsol.deriv_xx_cont
  exact (huxx_c.sub (hP_c.mul hu0_c)).congr fun p hp ↦ by
    simp only [Pi.sub_apply, Pi.mul_apply]; rw [batteryTargetUt_def,
      batteryTransformedGainP_eq_p_deriv hRp hp.2.2 (hsol.interface_bounds p.2 hp.1.le).2]

private lemma continuousOn_u_slice {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsBatteryCartesianError D Rp lam s u) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun y ↦ u y t) (Set.Icc 0 (s t)) :=
  hsol.state_cont.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hy ↦ mem_batteryCartesianDomain.mpr ⟨ht, hy.1, hy.2⟩

private lemma continuousOn_ux_slice {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsBatteryCartesianError D Rp lam s u) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun y ↦ derivWithin (fun z ↦ u z t) (Set.Icc 0 (s t)) y)
      (Set.Icc 0 (s t)) :=
  hsol.deriv_x_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨ht, hy.1, hy.2⟩

private lemma continuousOn_uxx_slice {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsBatteryCartesianError D Rp lam s u) {t : ℝ} (ht : 0 < t) :
    ContinuousOn
      (fun y ↦ derivWithin (fun z ↦ derivWithin (fun r ↦ u r t) (Set.Icc 0 (s t)) z)
        (Set.Icc 0 (s t)) y) (Set.Icc 0 (s t)) :=
  hsol.deriv_xx_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hy ↦ ⟨ht, hy.1, hy.2⟩

/-! ### 4. Target System Regularity, Boundary Conditions, and PDE Equivalence -/

/-- Moving-boundary zero Dirichlet condition for the target state: `w̃(s(t), t) = 0`. -/
theorem batteryTargetW_bc_moving {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsBatteryCartesianError D Rp lam s u) {t : ℝ} (ht : 0 ≤ t) :
    batteryTargetW D lam s u (s t) t = 0 := by
  rw [batteryTargetW_def, hsol.bc_moving t ht, sub_self, zero_add]
  have hzero : (fun y ↦ batteryKernelQ D lam 0 (s t - y) * u y t) = fun _ ↦ 0 := by
    ext y; rw [batteryKernelQ_zero_left, zero_mul]
  rw [hzero, intervalIntegral.integral_zero]

/-- Fixed-boundary zero Neumann condition for the target state: `w̃_x(0, t) = 0`. -/
theorem batteryTargetW_bc_origin {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hD : 0 < D) (hsol : IsBatteryCartesianError D Rp lam s u) {t : ℝ} (ht : 0 < t) :
    HasDerivWithinAt (fun x ↦ batteryTargetW D lam s u x t) 0 (Set.Icc 0 (s t)) 0 := by
  have hs_pos : 0 < s t := (hsol.interface_bounds t ht.le).1
  have hu_c := continuousOn_u_slice hsol ht.le
  have hI0 := hasDerivWithinAt_integral_lower_zero hs_pos
    (G := fun x y ↦ batteryKernelQ D lam (s t - x) (s t - y) * u y t)
    ((continuous_shift_pair (s t) (continuous_goursatKernel _)).continuousOn.mul
      (hu_c.comp continuousOn_snd fun _ hp ↦ hp.2))
  have hadd := (hsol.state_diff_x t ht 0 ⟨le_rfl, hs_pos.le⟩).hasDerivWithinAt.add hI0
  refine (show HasDerivWithinAt (fun x ↦ batteryTargetW D lam s u x t)
    (derivWithin (fun y ↦ u y t) (Set.Icc 0 (s t)) 0 +
      batteryKernelQ D lam (s t - 0) (s t - 0) * u 0 t)
    (Set.Icc 0 (s t)) 0 from hadd).congr_deriv ?_
  rw [hsol.bc_origin t ht, batteryTransformedGainQ_eq_neg_p_diag hD.ne', sub_zero,
    batteryKernelQ_diag, goursatKernel_diag]
  ring

/-- Vanishing of the explicit spatial derivative `batteryTargetWx` at the origin `x = 0`. -/
theorem batteryTargetWx_zero {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hD : 0 < D) (hsol : IsBatteryCartesianError D Rp lam s u) {t : ℝ} (ht : 0 < t) :
    batteryTargetWx D lam s u 0 t = 0 := by
  rw [batteryTargetWx_def, hsol.bc_origin t ht, batteryTransformedGainQ_eq_neg_p_diag hD.ne',
    sub_zero, intervalIntegral.integral_same, sub_zero, batteryKernelQ_diag, goursatKernel_diag]
  ring

/-- Joint continuity of `batteryTargetW` on any closed time slab
`{p | p.2 ∈ [t₁, t₂], 0 ≤ p.1 ≤ s p.2}`. -/
theorem continuousOn_batteryTargetW_Icc {D Rp lam t₁ t₂ : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (ht₁ : 0 ≤ t₁) (hsol : IsBatteryCartesianError D Rp lam s u) :
    ContinuousOn (fun p : ℝ × ℝ ↦ batteryTargetW D lam s u p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc t₁ t₂ ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2} := by
  set Ω := {p : ℝ × ℝ | p.2 ∈ Set.Icc t₁ t₂ ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2}
  set Q := {q : (ℝ × ℝ) × ℝ | q.1.2 ∈ Set.Icc t₁ t₂ ∧ 0 ≤ q.1.1 ∧ q.1.1 ≤ s q.1.2 ∧
    0 ≤ q.2 ∧ q.2 ≤ q.1.1}
  have hs_c : ContinuousOn s (Set.Icc t₁ t₂) := hsol.interface_cont.mono fun _ ht ↦ ht₁.trans ht.1
  have hsQ : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ s q.1.2) Q :=
    hs_c.comp (continuous_snd.comp continuous_fst).continuousOn fun _ hq ↦ hq.1
  have hF_c : ContinuousOn
      (fun q : (ℝ × ℝ) × ℝ ↦
        batteryKernelQ D lam (s q.1.2 - q.1.1) (s q.1.2 - q.2) * u q.2 q.1.2) Q :=
    ((continuous_goursatKernel _).comp_continuousOn
      ((hsQ.sub (continuous_fst.comp continuous_fst).continuousOn).prodMk
        (hsQ.sub continuous_snd.continuousOn))).mul
      (hsol.state_cont.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
        fun _ hq ↦ mem_batteryCartesianDomain.mpr
          ⟨ht₁.trans hq.1.1, hq.2.2.2.1, hq.2.2.2.2.trans hq.2.2.1⟩)
  have hu_Ω : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) Ω :=
    hsol.state_cont.mono fun _ hp ↦
      mem_batteryCartesianDomain.mpr ⟨ht₁.trans hp.1.1, hp.2.1, hp.2.2⟩
  exact hu_Ω.add (continuousOn_integral_lower_param
    (F := fun x t y ↦ batteryKernelQ D lam (s t - x) (s t - y) * u y t) hF_c)

/-- Continuity of `batteryTargetWx` on the closed spatial slice `[0, s(t)]` for `t > 0`. -/
theorem continuousOn_batteryTargetWx_slice {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsBatteryCartesianError D Rp lam s u) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun x ↦ batteryTargetWx D lam s u x t) (Set.Icc 0 (s t)) := by
  have hu_c := continuousOn_u_slice hsol ht.le
  exact ((continuousOn_ux_slice hsol ht).add
    ((continuous_shift_diag (s t) (continuous_goursatKernel _)).continuousOn.mul hu_c)).sub
    (continuousOn_integral_lower_slice
      ((continuous_shift_pair (s t) (continuous_goursatKernelDu _)).continuousOn.mul
        (hu_c.comp continuousOn_snd fun _ hp ↦ hp.2)))

/-- Continuity of `batteryTargetWxx` on the closed spatial slice `[0, s(t)]` for `t > 0`. -/
theorem continuousOn_batteryTargetWxx_slice {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsBatteryCartesianError D Rp lam s u) {t : ℝ} (ht : 0 < t) :
    ContinuousOn (fun x ↦ batteryTargetWxx D lam s u x t) (Set.Icc 0 (s t)) := by
  have hu_c := continuousOn_u_slice hsol ht.le
  exact (((continuousOn_uxx_slice hsol ht).add ((continuousOn_const.sub
    (continuous_shift_diag (s t) (continuous_goursatKernelDu _)).continuousOn).mul hu_c)).add
    ((continuous_shift_diag (s t) (continuous_goursatKernel _)).continuousOn.mul
      (continuousOn_ux_slice hsol ht))).add
    (continuousOn_integral_lower_slice
      ((continuous_shift_pair (s t) (continuous_goursatKernelDuu _)).continuousOn.mul
        (hu_c.comp continuousOn_snd fun _ hp ↦ hp.2)))

/-- Joint continuity of `batteryTargetWt` on any positive closed time slab
`{p | p.2 ∈ [t₁, t₂], 0 ≤ p.1 ≤ s p.2}` with `0 < t₁`. -/
theorem continuousOn_batteryTargetWt_Icc {D Rp lam t₁ t₂ : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hRp : 0 < Rp) (ht₁ : 0 < t₁) (hsol : IsBatteryCartesianError D Rp lam s u) :
    ContinuousOn (fun p : ℝ × ℝ ↦ batteryTargetWt D Rp lam s u p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Set.Icc t₁ t₂ ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2} := by
  set Ω := {p : ℝ × ℝ | p.2 ∈ Set.Icc t₁ t₂ ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2}
  set Q := {q : (ℝ × ℝ) × ℝ | q.1.2 ∈ Set.Icc t₁ t₂ ∧ 0 ≤ q.1.1 ∧ q.1.1 ≤ s q.1.2 ∧
    0 ≤ q.2 ∧ q.2 ≤ q.1.1}
  have hs_c : ContinuousOn s (Set.Icc t₁ t₂) :=
    hsol.interface_cont.mono fun _ ht ↦ ht₁.le.trans ht.1
  have hsQ : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ s q.1.2) Q :=
    hs_c.comp (continuous_snd.comp continuous_fst).continuousOn fun _ hq ↦ hq.1
  have hsdQ : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ deriv s q.1.2) Q :=
    hsol.interface_deriv_cont.comp (continuous_snd.comp continuous_fst).continuousOn
      fun _ hq ↦ lt_of_lt_of_le ht₁ hq.1.1
  have hpairQ : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ (s q.1.2 - q.1.1, s q.1.2 - q.2)) Q :=
    (hsQ.sub (continuous_fst.comp continuous_fst).continuousOn).prodMk
      (hsQ.sub continuous_snd.continuousOn)
  have hF_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦
      deriv s q.1.2 * batteryKernelQDerivSum D lam (s q.1.2 - q.1.1) (s q.1.2 - q.2) *
          u q.2 q.1.2 +
        batteryKernelQ D lam (s q.1.2 - q.1.1) (s q.1.2 - q.2) *
          batteryTargetUt D Rp lam s u q.2 q.1.2) Q :=
    ((hsdQ.mul (((continuous_goursatKernelDu _).add
      (continuous_goursatKernelDv _)).comp_continuousOn hpairQ)).mul
      (hsol.state_cont.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
        fun _ hq ↦ mem_batteryCartesianDomain.mpr
          ⟨ht₁.le.trans hq.1.1, hq.2.2.2.1, hq.2.2.2.2.trans hq.2.2.1⟩)).add
      (((continuous_goursatKernel _).comp_continuousOn hpairQ).mul
        ((continuousOn_batteryTargetUt hRp hsol).comp
          (continuous_snd.prodMk (continuous_snd.comp continuous_fst)).continuousOn
          fun _ hq ↦ ⟨lt_of_lt_of_le ht₁ hq.1.1, hq.2.2.2.1, hq.2.2.2.2.trans hq.2.2.1⟩))
  have hut_Ω : ContinuousOn (fun p : ℝ × ℝ ↦ batteryTargetUt D Rp lam s u p.1 p.2) Ω :=
    (continuousOn_batteryTargetUt hRp hsol).mono fun _ hp ↦
      ⟨lt_of_lt_of_le ht₁ hp.1.1, hp.2.1, hp.2.2⟩
  exact hut_Ω.add (continuousOn_integral_lower_param
    (F := fun x t y ↦ deriv s t * batteryKernelQDerivSum D lam (s t - x) (s t - y) * u y t +
      batteryKernelQ D lam (s t - x) (s t - y) * batteryTargetUt D Rp lam s u y t) hF_c)

/-- Interior spatial derivative of `batteryTargetW` equals `batteryTargetWx`. -/
theorem hasDerivAt_batteryTargetW_x {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsBatteryCartesianError D Rp lam s u) {t : ℝ} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (s t)) :
    HasDerivAt (fun ξ ↦ batteryTargetW D lam s u ξ t) (batteryTargetWx D lam s u x t) x := by
  have hu_dx := (hsol.state_diff_x t ht x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)
  have hI := hasDerivAt_shifted_volterra_x hx (continuous_goursatKernel (-(lam / D)))
    (continuous_goursatKernelDu (-(lam / D))) (hasDerivAt_goursatKernel_fst (-(lam / D)))
    (continuousOn_u_slice hsol ht.le)
  exact (show HasDerivAt (fun ξ ↦ batteryTargetW D lam s u ξ t) _ x from hu_dx.add hI).congr_deriv
    (by rw [batteryTargetWx_def, batteryKernelQ_def]; ring)

/-- Interior spatial derivative of `batteryTargetWx` equals `batteryTargetWxx`. -/
theorem hasDerivAt_batteryTargetWx_x {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsBatteryCartesianError D Rp lam s u) {t : ℝ} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (s t)) :
    HasDerivAt (fun ξ ↦ batteryTargetWx D lam s u ξ t) (batteryTargetWxx D lam s u x t) x := by
  have hu_dx := (hsol.state_diff_x t ht x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)
  have hu_dxx := (hsol.state_diff_xx t ht x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt.hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)
  have hdiag :
      HasDerivAt (fun ξ ↦ batteryKernelQ D lam (s t - ξ) (s t - ξ)) ((lam / D) / 2) x := by
    rw [show (fun ξ ↦ batteryKernelQ D lam (s t - ξ) (s t - ξ)) =
        fun ξ ↦ -((lam / D) / 2) * (s t - ξ) from funext fun ξ ↦ batteryKernelQ_diag D lam _]
    exact ((hasDerivAt_const_sub_id (s t) x).const_mul (-((lam / D) / 2))).congr_deriv (by ring)
  have hI := hasDerivAt_shifted_volterra_x hx (continuous_goursatKernelDu (-(lam / D)))
    (continuous_goursatKernelDuu (-(lam / D))) (hasDerivAt_goursatKernelDu_fst (-(lam / D)))
    (continuousOn_u_slice hsol ht.le)
  exact (show HasDerivAt (fun ξ ↦ batteryTargetWx D lam s u ξ t) _ x from
    (hu_dxx.add (hdiag.mul hu_dx)).sub hI).congr_deriv (by rw [batteryTargetWxx_def]; ring)

/-- Time derivative of `batteryTargetW` on `x ∈ [0, s(t))` equals `batteryTargetWt`. -/
theorem hasDerivAt_batteryTargetW_t {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hRp : 0 < Rp) (hsol : IsBatteryCartesianError D Rp lam s u) {t : ℝ} (ht : 0 < t)
    {x : ℝ} (hx : x ∈ Set.Ico 0 (s t)) :
    HasDerivAt (fun τ ↦ batteryTargetW D lam s u x τ) (batteryTargetWt D Rp lam s u x t) t := by
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · simp only [batteryTargetW_def, batteryTargetWt_def, batteryTargetUt_def,
      intervalIntegral.integral_same, add_zero]; exact hsol.pde t ht 0 hx
  · obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
      ((hsol.interface_cont.continuousAt (Ici_mem_nhds ht)).eventually (Ioi_mem_nhds hx.2))
    set δ := min (t / 2) (δ₁ / 2)
    have hδ : 0 < δ := lt_min (half_pos ht) (half_pos hδ₁_pos)
    have hIδ_pos : ∀ τ ∈ Set.Icc (t - δ) (t + δ), 0 < τ := fun _ hτ ↦
      by linarith [hτ.1, min_le_left (t / 2) (δ₁ / 2)]
    have hIδ_lt : ∀ τ ∈ Set.Icc (t - δ) (t + δ), x < s τ := fun _ hτ ↦ hδ₁ <| by
      rw [Real.dist_eq, abs_lt]
      have hδ_le := min_le_right (t / 2) (δ₁ / 2)
      constructor <;> linarith [hτ.1, hτ.2]
    set R := Set.Icc 0 x ×ˢ Set.Icc (t - δ) (t + δ)
    have hs_R : ContinuousOn (fun p : ℝ × ℝ ↦ s p.2) R :=
      hsol.interface_cont.comp continuousOn_snd fun _ hp ↦ (hIδ_pos _ hp.2).le
    have hq_R : ContinuousOn (fun p : ℝ × ℝ ↦ batteryKernelQ D lam (s p.2 - x) (s p.2 - p.1)) R :=
      (continuous_goursatKernel _).comp_continuousOn
        ((hs_R.sub continuousOn_const).prodMk (hs_R.sub continuousOn_fst))
    have hqp_R : ContinuousOn
        (fun p : ℝ × ℝ ↦ batteryKernelQDerivSum D lam (s p.2 - x) (s p.2 - p.1)) R :=
      ((continuous_goursatKernelDu _).add (continuous_goursatKernelDv _)).comp_continuousOn
        ((hs_R.sub continuousOn_const).prodMk (hs_R.sub continuousOn_fst))
    have hu_R : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) R := hsol.state_cont.mono fun _ hp ↦
      mem_batteryCartesianDomain.mpr
        ⟨(hIδ_pos _ hp.2).le, hp.1.1, hp.1.2.trans (hIδ_lt _ hp.2).le⟩
    have hut_R : ContinuousOn (fun p : ℝ × ℝ ↦ batteryTargetUt D Rp lam s u p.1 p.2) R :=
      (continuousOn_batteryTargetUt hRp hsol).mono fun _ hp ↦
        ⟨hIδ_pos _ hp.2, hp.1.1, hp.1.2.trans (hIδ_lt _ hp.2).le⟩
    have hsd_R : ContinuousOn (fun p : ℝ × ℝ ↦ deriv s p.2) R :=
      hsol.interface_deriv_cont.comp continuousOn_snd fun _ hp ↦ hIδ_pos _ hp.2
    have hI := hasDerivAt_integral_param_const (a := 0) (b := x) (t₀ := t) (δ := δ) hx_pos.le hδ
      (F := fun y τ ↦ batteryKernelQ D lam (s τ - x) (s τ - y) * u y τ)
      (Ft := fun y τ ↦ deriv s τ * batteryKernelQDerivSum D lam (s τ - x) (s τ - y) * u y τ +
        batteryKernelQ D lam (s τ - x) (s τ - y) * batteryTargetUt D Rp lam s u y τ)
      (hq_R.mul hu_R) (((hsd_R.mul hqp_R).mul hu_R).add (hq_R.mul hut_R))
      (fun y hy τ hτ ↦ (hasDerivAt_goursatKernel_shift_diag
        (hsol.interface_diff τ (hIδ_pos τ ⟨hτ.1.le, hτ.2.le⟩)).hasDerivAt).mul
          (hsol.pde τ (hIδ_pos τ ⟨hτ.1.le, hτ.2.le⟩) y
            ⟨hy.1, lt_of_le_of_lt hy.2 (hIδ_lt τ ⟨hτ.1.le, hτ.2.le⟩)⟩))
    exact (hsol.pde t ht x hx).add hI

/-- Algebraic PDE identity expressing `batteryTargetWt` in terms of `batteryTargetWxx`,
`batteryTargetW`, and the moving-boundary integral term on `[0, s(t)]`. -/
theorem batteryTargetWt_eq_pde {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hD : 0 < D) (hRp : 0 < Rp) (hsol : IsBatteryCartesianError D Rp lam s u)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Set.Icc 0 (s t)) :
    batteryTargetWt D Rp lam s u x t =
      D * batteryTargetWxx D lam s u x t - lam * batteryTargetW D lam s u x t +
        deriv s t *
          ∫ y in (0 : ℝ)..x, batteryKernelQDerivSum D lam (s t - x) (s t - y) * u y t := by
  set σ := lam / D
  set ux : ℝ → ℝ := fun y ↦ derivWithin (fun z ↦ u z t) (Set.Icc 0 (s t)) y
  set uxx : ℝ → ℝ := fun y ↦ derivWithin ux (Set.Icc 0 (s t)) y
  have hst_le : s t ≤ Rp := (hsol.interface_bounds t ht.le).2
  have hu_c := (continuousOn_u_slice hsol ht.le).mono (Set.Icc_subset_Icc_right hx.2)
  have hux_c := (continuousOn_ux_slice hsol ht).mono (Set.Icc_subset_Icc_right hx.2)
  have huxx_c := (continuousOn_uxx_slice hsol ht).mono (Set.Icc_subset_Icc_right hx.2)
  have hibp := ibp_shifted_goursat (σ := -σ) (s := s t) hx.1 hu_c hux_c huxx_c
    (fun y hy ↦
      (hsol.state_diff_x t ht y ⟨hy.1.le, hy.2.le.trans hx.2⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hy.1 (lt_of_lt_of_le hy.2 hx.2)))
    (fun y hy ↦
      (hsol.state_diff_xx t ht y ⟨hy.1.le, hy.2.le.trans hx.2⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hy.1 (lt_of_lt_of_le hy.2 hx.2)))
  have hP_int : ∫ y in (0 : ℝ)..x, goursatKernel (-σ) (s t - x) (s t - y) *
        (batteryTransformedGainP D Rp lam (s t) y * u 0 t) =
      D * u 0 t * ∫ z in (s t - x)..(s t),
        goursatKernel (-σ) (s t - x) z * goursatKernelDv σ z (s t) := by
    rw [show (∫ y in (0 : ℝ)..x, goursatKernel (-σ) (s t - x) (s t - y) *
          (batteryTransformedGainP D Rp lam (s t) y * u 0 t)) =
        D * u 0 t * ∫ y in (0 : ℝ)..x, goursatKernel (-σ) (s t - x) (s t - y) *
          goursatKernelDv σ (s t - y) (s t) from by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le hx.1] at hy
      rw [batteryTransformedGainP_eq_p_deriv hRp (hy.2.trans hx.2) hst_le]; ring]
    congr 1; simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left
      (fun z ↦ goursatKernel (-σ) (s t - x) z * goursatKernelDv σ z (s t)) (s t) (a := 0) (b := x)
  have hq'_int : IntervalIntegrable
      (fun y ↦ deriv s t * batteryKernelQDerivSum D lam (s t - x) (s t - y) * u y t) volume 0 x :=
    ((continuousOn_const.mul (continuous_shift_snd (s t) x
      ((continuous_goursatKernelDu (-σ)).add (continuous_goursatKernelDv (-σ)))).continuousOn).mul
      hu_c).intervalIntegrable_of_Icc hx.1
  have hqut1_int : IntervalIntegrable
      (fun y ↦ goursatKernel (-σ) (s t - x) (s t - y) * (D * uxx y)) volume 0 x :=
    ((continuous_shift_snd (s t) x (continuous_goursatKernel (-σ))).continuousOn.mul
      (continuousOn_const.mul huxx_c)).intervalIntegrable_of_Icc hx.1
  have hP_cont : ContinuousOn
      (fun y ↦ batteryTransformedGainP D Rp lam (s t) y * u 0 t) (Set.Icc 0 x) :=
    ((continuousOn_const.mul (((continuous_goursatKernelDv σ).comp
      ((continuous_const.sub continuous_id).prodMk continuous_const)).continuousOn)).mul
      continuousOn_const).congr fun y (hy : y ∈ Set.Icc 0 x) ↦ by
        change batteryTransformedGainP D Rp lam (s t) y * u 0 t =
          D * goursatKernelDv σ (s t - y) (s t) * u 0 t
        rw [batteryTransformedGainP_eq_p_deriv hRp (hy.2.trans hx.2) hst_le]
  have hqut2_int : IntervalIntegrable (fun y ↦ goursatKernel (-σ) (s t - x) (s t - y) *
      (batteryTransformedGainP D Rp lam (s t) y * u 0 t)) volume 0 x :=
    ((continuous_shift_snd (s t) x (continuous_goursatKernel (-σ))).continuousOn.mul
      hP_cont).intervalIntegrable_of_Icc hx.1
  have hqut_eq : (fun y ↦ batteryKernelQ D lam (s t - x) (s t - y) *
        batteryTargetUt D Rp lam s u y t) =
      fun y ↦ goursatKernel (-σ) (s t - x) (s t - y) * (D * uxx y) -
        goursatKernel (-σ) (s t - x) (s t - y) *
          (batteryTransformedGainP D Rp lam (s t) y * u 0 t) :=
    funext fun y ↦ by rw [batteryKernelQ_def, batteryTargetUt_def]; ring
  rw [batteryTargetWt_def, intervalIntegral.integral_add hq'_int
    (by rw [hqut_eq]; exact hqut1_int.sub hqut2_int), hqut_eq,
    intervalIntegral.integral_sub hqut1_int hqut2_int,
    show (∫ y in (0 : ℝ)..x,
        deriv s t * batteryKernelQDerivSum D lam (s t - x) (s t - y) * u y t) =
      deriv s t * ∫ y in (0 : ℝ)..x, batteryKernelQDerivSum D lam (s t - x) (s t - y) * u y t by
        simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _,
    show (∫ y in (0 : ℝ)..x, goursatKernel (-σ) (s t - x) (s t - y) * (D * uxx y)) =
      D * ∫ y in (0 : ℝ)..x, goursatKernel (-σ) (s t - x) (s t - y) * uxx y by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun y _ ↦ by ring,
    hibp, hP_int]
  have hux0 :
      derivWithin (fun z ↦ u z t) (Set.Icc 0 (s t)) 0 = goursatKernel σ (s t) (s t) * u 0 t := by
    rw [show derivWithin (fun z ↦ u z t) (Set.Icc 0 (s t)) 0 =
        -batteryTransformedGainQ D Rp lam (s t) * u 0 t from hsol.bc_origin t ht,
      batteryTransformedGainQ_eq_neg_p_diag hD.ne']; ring
  have hPx := batteryTransformedGainP_eq_p_deriv (D := D) (lam := lam) hRp hx.2 hst_le
  have hgoursat := goursat_duu_sub_dvv_integral (σ := -σ) (s := s t) hx.1 hu_c
  rw [batteryTargetUt_def, batteryTargetWxx_def, batteryTargetW_def, hux0, hPx]
  simp only [batteryKernelQ_def]
  have hDσ : D * (lam / D) = lam := mul_div_cancel₀ lam hD.ne'
  linear_combination -(D * u 0 t) * goursatKernel_resolvent_deriv_snd σ (s t - x) (s t) +
    D * u x t * goursatKernelDu_add_Dv_diag (-σ) (s t - x) - D * hgoursat -
    (u x t + ∫ y in (0 : ℝ)..x, goursatKernel (-σ) (s t - x) (s t - y) * u y t) * hDσ

/-- Target-system PDE for the backstepping-transformed state `w̃(x, t)` in the moving interior. -/
theorem batteryTargetW_pde {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hD : 0 < D) (hRp : 0 < Rp) (hsol : IsBatteryCartesianError D Rp lam s u)
    {t : ℝ} (ht : 0 < t) {x : ℝ} (hx : x ∈ Set.Ioo 0 (s t)) :
    HasDerivAt (fun τ ↦ batteryTargetW D lam s u x τ)
      (D * deriv (deriv (fun y ↦ batteryTargetW D lam s u y t)) x -
        lam * batteryTargetW D lam s u x t +
        deriv s t * ∫ y in (0 : ℝ)..x,
          batteryKernelQDerivSum D lam (s t - x) (s t - y) *
            (batteryTargetW D lam s u y t +
              ∫ z in (0 : ℝ)..y,
                batteryKernelP D lam (s t - y) (s t - z) * batteryTargetW D lam s u z t)) t := by
  have hwt := hasDerivAt_batteryTargetW_t hRp hsol ht ⟨hx.1.le, hx.2⟩
  rw [batteryTargetWt_eq_pde hD hRp hsol ht ⟨hx.1.le, hx.2.le⟩] at hwt
  have hwx_ev : deriv (fun y ↦ batteryTargetW D lam s u y t) =ᶠ[𝓝 x]
      fun y ↦ batteryTargetWx D lam s u y t := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_batteryTargetW_x hsol ht hy).deriv
  have hu_c : ContinuousOn (fun y ↦ u y t) (Set.uIcc 0 (s t)) := by
    rw [Set.uIcc_of_le (hsol.interface_bounds t ht.le).1.le]
    exact continuousOn_u_slice hsol ht.le
  refine hwt.congr_deriv ?_
  rw [hwx_ev.deriv_eq, (hasDerivAt_batteryTargetWx_x hsol ht hx).deriv]
  congr 2; refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le hx.1.le] at hy; rw [batteryTargetW_inv hu_c (by
    rw [Set.uIcc_of_le (hsol.interface_bounds t ht.le).1.le]; exact ⟨hy.1, hy.2.trans hx.2.le⟩)]

end Papers.arxiv_2111_11617

end

end

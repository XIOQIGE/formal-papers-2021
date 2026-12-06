module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antony R. Humphries, Bernd Krauskopf,
   Stefan Ruschel, Jan Sieber, "Nonlinear effects of instantaneous and delayed state dependence
   in a delayed feedback loop", arXiv:2110.01850 (arXiv:2110.01850v3),
   https://arxiv.org/abs/2110.01850, DOI: https://doi.org/10.3934/dcdsb.2022042. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_01850.CenterManifoldDZ

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# First Integral and Liebscher Connecting Arcs at $p = 0$

Integrating-factor first integral and heteroclinic Liebscher connecting arcs in $\{w < 0\}$ for
the $p = 0$ truncated center-manifold ODE $\ddot{y} = q \dot{y} + 2 y \dot{y} +
(2 / 3 - 2 b) \dot{y}^2$ from Section 4.1 of Humphries, Krauskopf, Ruschel, and Sieber
(`arXiv:2110.01850v3`), formalized under standard Lean axioms.

## Main declarations

* `cmf2ZeroPIntegral`, `hasDerivAt_cmf2ZeroPIntegral_of_sol`, `cmf2ZeroPIntegral_const_of_sol`
* `IsLiebscherHeteroclinicSol`, `IsLiebscherConnectingArc`
* `exists_liebscher_connecting_arc` (global for $b \le 1 / 3$, including heteroclinic trajectories)
* `exists_liebscher_connecting_arc_local` (local near $-q / 2$ for arbitrary $q, b \in \mathbb{R}$)
* `erratum_liebscher_global_arc_counterexample` (failure of global arcs at $q = 0, b = 1 > 1 / 3$)

## Source correspondence

- Source file: `hkrs_sdDDE_arXiv2.tex` (`arXiv:2110.01850v3`), Section 4.1.

See `README.md#formalization-notes` (Note 6) for the global vs. local scope clarification.
-/

public section

namespace Papers.arxiv_2110_01850

open Filter MeasureTheory Real Set
open scoped Topology

section LiebscherArcs

/-- Integrating-factor first integral
$I_{q,b}(y, w) = e^{-(2 / 3 - 2 b) y} w - \int_0^y e^{-(2 / 3 - 2 b) s} (q + 2 s)\,ds$
for the truncated center-manifold ODE at $p = 0$. -/
noncomputable def cmf2ZeroPIntegral (q b y w : ℝ) : ℝ :=
  Real.exp (-(2 / 3 - 2 * b) * y) * w -
    ∫ s in (0 : ℝ)..y, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s)

lemma cmf2ZeroPIntegral_def (q b y w : ℝ) :
    cmf2ZeroPIntegral q b y w =
      Real.exp (-(2 / 3 - 2 * b) * y) * w -
        ∫ s in (0 : ℝ)..y, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s) := by rfl

@[simp] lemma cmf2ZeroPIntegral_apply (q b y w : ℝ) :
    cmf2ZeroPIntegral q b y w =
      Real.exp (-(2 / 3 - 2 * b) * y) * w -
        ∫ s in (0 : ℝ)..y, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s) := by rfl

private lemma hasDerivAt_zeroPPotential (q b y₀ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∫ s in (0 : ℝ)..y, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s))
      (Real.exp (-(2 / 3 - 2 * b) * y₀) * (q + 2 * y₀)) y₀ := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hint : IntervalIntegrable g volume 0 y₀ := hg_cont.intervalIntegrable 0 y₀
  have hmeas : StronglyMeasurableAtFilter g (𝓝 y₀) volume :=
    hg_cont.stronglyMeasurableAtFilter volume (𝓝 y₀)
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hg_cont.continuousAt

/-- Along any solution $(y, w)$ of the truncated center-manifold ODE at $p = 0$, the quantity
`cmf2ZeroPIntegral q b (y t) (w t)` has derivative $0$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_cmf2ZeroPIntegral_of_sol {q b : ℝ} {y w : ℝ → ℝ}
    (hsol : IsTruncatedCMF2Sol 0 q b y w) (t : ℝ) :
    HasDerivAt (fun s ↦ cmf2ZeroPIntegral q b (y s) (w s)) 0 t := by
  obtain ⟨hy, hw⟩ := (isTruncatedCMF2Sol_iff 0 q b y w).mp hsol t
  let c : ℝ := 2 / 3 - 2 * b
  have hexp_arg : HasDerivAt (fun s ↦ -c * y s) (-c * w t) t := hy.const_mul (-c)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-c * y s)) (Real.exp (-c * y t) * (-c * w t)) t :=
    hexp_arg.exp
  have hprod : HasDerivAt (fun s ↦ Real.exp (-c * y s) * w s)
      ((Real.exp (-c * y t) * (-c * w t)) * w t +
        Real.exp (-c * y t) * cmf2Accel 0 q b (y t) (w t)) t :=
    hexp.mul hw
  have hint : HasDerivAt
      (fun s ↦ ∫ u in (0 : ℝ)..y s, Real.exp (-c * u) * (q + 2 * u))
      ((Real.exp (-c * y t) * (q + 2 * y t)) * w t) t :=
    (hasDerivAt_zeroPPotential q b (y t)).comp t hy
  have hsub := hprod.sub hint
  have hfun : ((fun s ↦ Real.exp (-c * y s) * w s) -
      fun s ↦ ∫ u in (0 : ℝ)..y s, Real.exp (-c * u) * (q + 2 * u)) =
      fun s ↦ cmf2ZeroPIntegral q b (y s) (w s) := by
    ext s; simp [cmf2ZeroPIntegral_apply, c]
  rw [hfun] at hsub
  refine hsub.congr_deriv ?_
  simp only [cmf2Accel_apply, c]
  ring

/-- Conservation of `cmf2ZeroPIntegral` along every solution at $p = 0$. -/
theorem cmf2ZeroPIntegral_const_of_sol {q b : ℝ} {y w : ℝ → ℝ}
    (hsol : IsTruncatedCMF2Sol 0 q b y w) (t t₀ : ℝ) :
    cmf2ZeroPIntegral q b (y t) (w t) = cmf2ZeroPIntegral q b (y t₀) (w t₀) :=
  is_const_of_deriv_eq_zero (fun s ↦ (hasDerivAt_cmf2ZeroPIntegral_of_sol hsol s).differentiableAt)
    (fun s ↦ (hasDerivAt_cmf2ZeroPIntegral_of_sol hsol s).deriv) t t₀

private lemma zeroPIntegral_zero_strictAntiOn (q b : ℝ) :
    StrictAntiOn (fun y : ℝ ↦ cmf2ZeroPIntegral q b y 0) (Set.Ici (-q / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (-q / 2)) ?_ ?_
  · have hcont : Continuous (fun y : ℝ ↦ cmf2ZeroPIntegral q b y 0) := by
      have hfun : (fun y : ℝ ↦ cmf2ZeroPIntegral q b y 0) =
          fun y : ℝ ↦ -(∫ s in (0 : ℝ)..y, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s)) := by
        ext y; simp [cmf2ZeroPIntegral_apply]
      rw [hfun]
      exact Continuous.neg (continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_zeroPPotential q b y).continuousAt)
    exact hcont.continuousOn
  · intro y hy
    rw [interior_Ici] at hy
    have hd : HasDerivAt (fun u : ℝ ↦ cmf2ZeroPIntegral q b u 0)
        (-(Real.exp (-(2 / 3 - 2 * b) * y) * (q + 2 * y))) y := by
      have hfun : (fun u : ℝ ↦ cmf2ZeroPIntegral q b u 0) =
          fun u : ℝ ↦ -(∫ s in (0 : ℝ)..u, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s)) := by
        ext u; simp [cmf2ZeroPIntegral_apply]
      rw [hfun]
      exact (hasDerivAt_zeroPPotential q b y).neg
    rw [hd.deriv]
    have hexp : 0 < Real.exp (-(2 / 3 - 2 * b) * y) := Real.exp_pos _
    have hlin : 0 < q + 2 * y := by linarith [show -q / 2 < y from hy]
    nlinarith

private lemma zeroPIntegral_zero_strictMonoOn (q b : ℝ) :
    StrictMonoOn (fun y : ℝ ↦ cmf2ZeroPIntegral q b y 0) (Set.Iic (-q / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic (-q / 2)) ?_ ?_
  · have hcont : Continuous (fun y : ℝ ↦ cmf2ZeroPIntegral q b y 0) := by
      have hfun : (fun y : ℝ ↦ cmf2ZeroPIntegral q b y 0) =
          fun y : ℝ ↦ -(∫ s in (0 : ℝ)..y, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s)) := by
        ext y; simp [cmf2ZeroPIntegral_apply]
      rw [hfun]
      exact Continuous.neg (continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_zeroPPotential q b y).continuousAt)
    exact hcont.continuousOn
  · intro y hy
    rw [interior_Iic] at hy
    have hd : HasDerivAt (fun u : ℝ ↦ cmf2ZeroPIntegral q b u 0)
        (-(Real.exp (-(2 / 3 - 2 * b) * y) * (q + 2 * y))) y := by
      have hfun : (fun u : ℝ ↦ cmf2ZeroPIntegral q b u 0) =
          fun u : ℝ ↦ -(∫ s in (0 : ℝ)..u, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s)) := by
        ext u; simp [cmf2ZeroPIntegral_apply]
      rw [hfun]
      exact (hasDerivAt_zeroPPotential q b y).neg
    rw [hd.deriv]
    have hexp : 0 < Real.exp (-(2 / 3 - 2 * b) * y) := Real.exp_pos _
    have hlin : q + 2 * y < 0 := by linarith [show y < -q / 2 from hy]
    nlinarith

/-- Predicate stating that `(y_sol, w_sol)` is a global monotone heteroclinic solution of
`IsTruncatedCMF2Sol 0 q b` in $\{w < 0\}$ along the `cmf2ZeroPIntegral` level set connecting
the equilibrium `(y₁, 0)` as $t \to -\infty$ to `(y₂, 0)` as $t \to +\infty$, normalized by
$y_{\mathrm{sol}}(0) = -q / 2$. -/
def IsLiebscherHeteroclinicSol (q b y₁ y₂ : ℝ) (y_sol w_sol : ℝ → ℝ) : Prop :=
  let w : ℝ → ℝ := fun y ↦
    Real.exp ((2 / 3 - 2 * b) * y) *
      (cmf2ZeroPIntegral q b y₁ 0 - cmf2ZeroPIntegral q b y 0)
  IsTruncatedCMF2Sol 0 q b y_sol w_sol ∧
    y_sol 0 = -q / 2 ∧ StrictAnti y_sol ∧ (∀ t : ℝ, y_sol t ∈ Set.Ioo y₂ y₁) ∧
    (∀ t : ℝ, w_sol t = w (y_sol t) ∧ w_sol t < 0) ∧
    Tendsto y_sol atBot (𝓝 y₁) ∧ Tendsto w_sol atBot (𝓝 0) ∧
    Tendsto y_sol atTop (𝓝 y₂) ∧ Tendsto w_sol atTop (𝓝 0)

lemma isLiebscherHeteroclinicSol_def (q b y₁ y₂ : ℝ) (y_sol w_sol : ℝ → ℝ) :
    IsLiebscherHeteroclinicSol q b y₁ y₂ y_sol w_sol =
      (IsTruncatedCMF2Sol 0 q b y_sol w_sol ∧
        y_sol 0 = -q / 2 ∧ StrictAnti y_sol ∧ (∀ t : ℝ, y_sol t ∈ Set.Ioo y₂ y₁) ∧
        (∀ t : ℝ, w_sol t =
          Real.exp ((2 / 3 - 2 * b) * y_sol t) *
            (cmf2ZeroPIntegral q b y₁ 0 - cmf2ZeroPIntegral q b (y_sol t) 0) ∧
          w_sol t < 0) ∧
        Tendsto y_sol atBot (𝓝 y₁) ∧ Tendsto w_sol atBot (𝓝 0) ∧
        Tendsto y_sol atTop (𝓝 y₂) ∧ Tendsto w_sol atTop (𝓝 0)) := by rfl

@[simp] lemma isLiebscherHeteroclinicSol_iff (q b y₁ y₂ : ℝ) (y_sol w_sol : ℝ → ℝ) :
    IsLiebscherHeteroclinicSol q b y₁ y₂ y_sol w_sol ↔
      IsTruncatedCMF2Sol 0 q b y_sol w_sol ∧
        y_sol 0 = -q / 2 ∧ StrictAnti y_sol ∧ (∀ t : ℝ, y_sol t ∈ Set.Ioo y₂ y₁) ∧
        (∀ t : ℝ, w_sol t =
          Real.exp ((2 / 3 - 2 * b) * y_sol t) *
            (cmf2ZeroPIntegral q b y₁ 0 - cmf2ZeroPIntegral q b (y_sol t) 0) ∧
          w_sol t < 0) ∧
        Tendsto y_sol atBot (𝓝 y₁) ∧ Tendsto w_sol atBot (𝓝 0) ∧
        Tendsto y_sol atTop (𝓝 y₂) ∧ Tendsto w_sol atTop (𝓝 0) := by rfl

/-- Predicate expressing that $(y_2, 0)$ with $y_2 < -q / 2$ is connected to $(y_1, 0)$ along the
level curve $I_{q,b}(y, w(y)) = I_{q,b}(y_1, 0)$ in $\{w < 0\}$, realized by a global monotone
heteroclinic solution `(y_sol, w_sol)` satisfying `IsLiebscherHeteroclinicSol q b y₁ y₂`. -/
def IsLiebscherConnectingArc (q b y₁ y₂ : ℝ) : Prop :=
  y₂ < -q / 2 ∧ cmf2ZeroPIntegral q b y₂ 0 = cmf2ZeroPIntegral q b y₁ 0 ∧
    let w : ℝ → ℝ := fun y ↦
      Real.exp ((2 / 3 - 2 * b) * y) *
        (cmf2ZeroPIntegral q b y₁ 0 - cmf2ZeroPIntegral q b y 0)
    w y₁ = 0 ∧ w y₂ = 0 ∧ (∀ y ∈ Set.Ioo y₂ y₁, w y < 0) ∧
      (∀ y : ℝ, cmf2ZeroPIntegral q b y (w y) = cmf2ZeroPIntegral q b y₁ 0) ∧
      ∃ y_sol w_sol : ℝ → ℝ, IsLiebscherHeteroclinicSol q b y₁ y₂ y_sol w_sol

lemma isLiebscherConnectingArc_def (q b y₁ y₂ : ℝ) :
    IsLiebscherConnectingArc q b y₁ y₂ =
      (y₂ < -q / 2 ∧ cmf2ZeroPIntegral q b y₂ 0 = cmf2ZeroPIntegral q b y₁ 0 ∧
        let w : ℝ → ℝ := fun y ↦
          Real.exp ((2 / 3 - 2 * b) * y) *
            (cmf2ZeroPIntegral q b y₁ 0 - cmf2ZeroPIntegral q b y 0)
        w y₁ = 0 ∧ w y₂ = 0 ∧ (∀ y ∈ Set.Ioo y₂ y₁, w y < 0) ∧
          (∀ y : ℝ, cmf2ZeroPIntegral q b y (w y) = cmf2ZeroPIntegral q b y₁ 0) ∧
          ∃ y_sol w_sol : ℝ → ℝ, IsLiebscherHeteroclinicSol q b y₁ y₂ y_sol w_sol) := by rfl

@[simp] lemma isLiebscherConnectingArc_iff (q b y₁ y₂ : ℝ) :
    IsLiebscherConnectingArc q b y₁ y₂ ↔
      y₂ < -q / 2 ∧ cmf2ZeroPIntegral q b y₂ 0 = cmf2ZeroPIntegral q b y₁ 0 ∧
        let w : ℝ → ℝ := fun y ↦
          Real.exp ((2 / 3 - 2 * b) * y) *
            (cmf2ZeroPIntegral q b y₁ 0 - cmf2ZeroPIntegral q b y 0)
        w y₁ = 0 ∧ w y₂ = 0 ∧ (∀ y ∈ Set.Ioo y₂ y₁, w y < 0) ∧
          (∀ y : ℝ, cmf2ZeroPIntegral q b y (w y) = cmf2ZeroPIntegral q b y₁ 0) ∧
          ∃ y_sol w_sol : ℝ → ℝ, IsLiebscherHeteroclinicSol q b y₁ y₂ y_sol w_sol := by rfl

private lemma exists_heteroclinic_of_liebscher_arc {q b y₁ y₂ : ℝ} (hy₁ : -q / 2 < y₁)
    (hy₂ : y₂ < -q / 2) (heq : cmf2ZeroPIntegral q b y₂ 0 = cmf2ZeroPIntegral q b y₁ 0) :
    ∃ y_sol w_sol : ℝ → ℝ, IsLiebscherHeteroclinicSol q b y₁ y₂ y_sol w_sol := by
  let w : ℝ → ℝ := fun y ↦
    Real.exp ((2 / 3 - 2 * b) * y) *
      (cmf2ZeroPIntegral q b y₁ 0 - cmf2ZeroPIntegral q b y 0)
  let c : ℝ := 2 / 3 - 2 * b
  let I₀ : ℝ → ℝ := fun u ↦ cmf2ZeroPIntegral q b u 0
  have hI_cont : Continuous I₀ := by
    have hfun : I₀ =
        fun u : ℝ ↦ -(∫ s in (0 : ℝ)..u, Real.exp (-c * s) * (q + 2 * s)) := by
      ext u; simp [I₀, cmf2ZeroPIntegral_apply, c]
    rw [hfun]
    exact Continuous.neg (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_zeroPPotential q b u).continuousAt)
  have hw_deriv : ∀ u : ℝ, HasDerivAt w (c * w u + (q + 2 * u)) u := by
    intro u
    have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * u) * c) u :=
      ((hasDerivAt_id u).const_mul c).congr_deriv (by ring) |>.exp
    have hI_d : HasDerivAt I₀ (-(Real.exp (-c * u) * (q + 2 * u))) u := by
      have hfun : I₀ =
          fun s : ℝ ↦ -(∫ r in (0 : ℝ)..s, Real.exp (-c * r) * (q + 2 * r)) := by
        ext s; simp [I₀, cmf2ZeroPIntegral_apply, c]
      rw [hfun]
      exact (hasDerivAt_zeroPPotential q b u).neg
    have hdiff_d : HasDerivAt (fun s ↦ I₀ y₁ - I₀ s) (Real.exp (-c * u) * (q + 2 * u)) u := by
      convert (hasDerivAt_const u (I₀ y₁)).sub hI_d using 1
      ring
    have hprod : HasDerivAt w
        (Real.exp (c * u) * c * (I₀ y₁ - I₀ u) +
          Real.exp (c * u) * (Real.exp (-c * u) * (q + 2 * u))) u :=
      hexp.mul hdiff_d
    refine hprod.congr_deriv ?_
    have hexp_cancel : Real.exp (c * u) * Real.exp (-c * u) = 1 := by
      rw [← Real.exp_add, show c * u + -c * u = 0 by ring, Real.exp_zero]
    calc
      Real.exp (c * u) * c * (I₀ y₁ - I₀ u) +
          Real.exp (c * u) * (Real.exp (-c * u) * (q + 2 * u))
        = c * (Real.exp (c * u) * (I₀ y₁ - I₀ u)) +
            (Real.exp (c * u) * Real.exp (-c * u)) * (q + 2 * u) := by ring
      _ = c * w u + (q + 2 * u) := by rw [hexp_cancel]; ring
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun u ↦ (hw_deriv u).continuousAt
  have hw_y₁ : w y₁ = 0 := by dsimp [w]; simp
  have hw_y₂ : w y₂ = 0 := by dsimp [w]; rw [heq, sub_self, mul_zero]
  have hw_neg : ∀ u ∈ Set.Ioo y₂ y₁, w u < 0 := by
    intro u hu
    have hIu : I₀ y₁ < I₀ u := by
      rcases le_or_gt u (-q / 2) with hle | hgt
      · calc
          I₀ y₁ = I₀ y₂ := heq.symm
          _ < I₀ u := zeroPIntegral_zero_strictMonoOn q b
            (Set.mem_Iic.mpr hy₂.le) (Set.mem_Iic.mpr hle) hu.1
      · exact zeroPIntegral_zero_strictAntiOn q b
          (Set.mem_Ici.mpr hgt.le) (Set.mem_Ici.mpr hy₁.le) hu.2
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (sub_neg.mpr hIu)
  let w' : ℝ → ℝ := fun u ↦ c * w u + (q + 2 * u)
  have hw'_cont : Continuous w' := by dsimp only [w']; fun_prop
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image hw'_cont).bddAbove
  obtain ⟨m₀, hm₀⟩ := (isCompact_Icc.image hw'_cont).bddBelow
  let M : ℝ := max (max |M₀| |m₀|) 1
  have hM_pos : 0 < M := by positivity
  have hw'_bound : ∀ u ∈ Set.Icc y₂ y₁, |w' u| ≤ M := by
    intro u hu
    have hmem : w' u ∈ w' '' Set.Icc y₂ y₁ := Set.mem_image_of_mem w' hu
    have hle : w' u ≤ M₀ := hM₀ hmem
    have hge : m₀ ≤ w' u := hm₀ hmem
    have habs : |w' u| ≤ max |M₀| |m₀| := abs_le.mpr
      ⟨by linarith [neg_le_abs m₀, le_max_right |M₀| |m₀|],
        by linarith [le_abs_self M₀, le_max_left |M₀| |m₀|]⟩
    exact habs.trans (le_max_left _ _)
  have hw_mvt : ∀ ⦃a b : ℝ⦄, y₂ ≤ a → a ≤ b → b ≤ y₁ → |w b - w a| ≤ M * (b - a) := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope w w' hlt
        (fun u _ ↦ (hw_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hw_deriv u)
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hsub : w b - w a = w' ξ * (b - a) := by rw [hξ_eq]; field_simp [hne]
      rw [hsub, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
      exact mul_le_mul_of_nonneg_right (hw'_bound ξ ⟨ha.trans hξ.1.le, hξ.2.le.trans hb⟩)
        (sub_pos.mpr hlt).le
  let T : ℝ → ℝ := fun u ↦ ∫ s in (-q / 2)..u, (w s)⁻¹
  have hinv_contOn : ContinuousOn (fun s : ℝ ↦ (w s)⁻¹) (Set.Ioo y₂ y₁) :=
    fun s hs ↦ (hw_cont.continuousAt.inv₀ (hw_neg s hs).ne).continuousWithinAt
  have hT_mid : T (-q / 2) = 0 := intervalIntegral.integral_same
  have hT_deriv : ∀ u ∈ Set.Ioo y₂ y₁, HasDerivAt T (w u)⁻¹ u := by
    intro u hu
    have hsub_uIcc : Set.uIcc (-q / 2) u ⊆ Set.Ioo y₂ y₁ := by
      intro s hs
      rw [Set.mem_uIcc] at hs
      rcases hs with h | h <;> exact ⟨by linarith [h.1, hy₂, hu.1], by linarith [h.2, hy₁, hu.2]⟩
    have hint : IntervalIntegrable (fun s : ℝ ↦ (w s)⁻¹) volume (-q / 2) u :=
      (hinv_contOn.mono hsub_uIcc).intervalIntegrable
    have hcont_at : ContinuousAt (fun s : ℝ ↦ (w s)⁻¹) u :=
      hw_cont.continuousAt.inv₀ (hw_neg u hu).ne
    have hmeas : StronglyMeasurableAtFilter (fun s : ℝ ↦ (w s)⁻¹) (𝓝 u) volume :=
      hinv_contOn.stronglyMeasurableAtFilter isOpen_Ioo u hu
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
  have hT_cont : ContinuousOn T (Set.Ioo y₂ y₁) :=
    fun u hu ↦ (hT_deriv u hu).continuousAt.continuousWithinAt
  have hT_anti : StrictAntiOn T (Set.Ioo y₂ y₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo y₂ y₁) hT_cont fun u hu ↦ ?_
    rw [interior_Ioo] at hu
    rw [(hT_deriv u hu).deriv]
    exact inv_neg''.mpr (hw_neg u hu)
  have hT_anti_le : ∀ ⦃u v : ℝ⦄, u ∈ Set.Ioo y₂ y₁ → v ∈ Set.Ioo y₂ y₁ →
      (T u ≤ T v ↔ v ≤ u) := fun {u v} hu hv ↦ by
    constructor
    · intro hle
      by_contra hlt
      exact absurd hle (not_le_of_gt (hT_anti hu hv (lt_of_not_ge hlt)))
    · intro hvu
      rcases eq_or_lt_of_le hvu with rfl | hlt
      · exact le_rfl
      · exact (hT_anti hv hu hlt).le
  have hT_surj : ∀ t : ℝ, ∃ u ∈ Set.Ioo y₂ y₁, T u = t := by
    intro t
    let e : ℝ := Real.exp (-M * (|t| + 1))
    have he_pos : 0 < e := Real.exp_pos _
    have he_lt_one : e < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [abs_nonneg t])
    let b : ℝ := y₁ - (y₁ - (-q / 2)) * e
    have hb_gt : -q / 2 < b := by dsimp [b]; nlinarith
    have hb_lt : b < y₁ := by dsimp [b]; nlinarith
    let a : ℝ := y₂ + ((-q / 2) - y₂) * e
    have ha_gt : y₂ < a := by dsimp [a]; nlinarith
    have ha_lt : a < -q / 2 := by dsimp [a]; nlinarith
    have hM_ne : M ≠ 0 := hM_pos.ne'
    have hTb_le : T b ≤ -(|t| + 1) := by
      have hsub_b : Set.Icc (-q / 2) b ⊆ Set.Ioo y₂ y₁ :=
        fun s hs ↦ ⟨by linarith [hy₂, hs.1], by linarith [hb_lt, hs.2]⟩
      have hmono : ∀ s ∈ Set.Icc (-q / 2) b, (w s)⁻¹ ≤ -(M⁻¹ * (y₁ - s)⁻¹) := by
        intro s hs
        have hws : w s < 0 := hw_neg s (hsub_b hs)
        have hbd : -w s ≤ M * (y₁ - s) := by
          have hm := hw_mvt (hy₂.le.trans hs.1) (hs.2.trans hb_lt.le) le_rfl
          rw [hw_y₁, zero_sub, abs_neg] at hm
          exact (le_abs_self (-w s)).trans (by simpa [abs_neg] using hm)
        have h1 : M⁻¹ * (y₁ - s)⁻¹ ≤ (-w s)⁻¹ := by
          have := (inv_le_inv₀ (mul_pos hM_pos (by linarith [hs.2, hb_lt]))
            (neg_pos.mpr hws)).mpr hbd
          simpa [mul_inv, mul_comm] using this
        have hinv_eq : (w s)⁻¹ = -((-w s)⁻¹) := by rw [inv_neg, neg_neg]
        linarith
      have hI1 : IntervalIntegrable (fun s : ℝ ↦ (w s)⁻¹) volume (-q / 2) b :=
        (hinv_contOn.mono (by simpa [Set.uIcc_of_le hb_gt.le] using hsub_b)).intervalIntegrable
      have hI2_cont : ContinuousOn (fun s : ℝ ↦ -(M⁻¹ * (y₁ - s)⁻¹)) (Set.uIcc (-q / 2) b) := by
        rw [Set.uIcc_of_le hb_gt.le]
        exact fun s hs ↦ ((((by fun_prop : ContinuousAt (fun x ↦ y₁ - x) s).inv₀
          (by linarith [hs.2, hb_lt])).const_mul M⁻¹).neg).continuousWithinAt
      have hI2 : IntervalIntegrable (fun s : ℝ ↦ -(M⁻¹ * (y₁ - s)⁻¹)) volume (-q / 2) b :=
        hI2_cont.intervalIntegrable
      have hint_le := intervalIntegral.integral_mono_on hb_gt.le hI1 hI2 hmono
      have hftc : ∫ s in (-q / 2)..b, (y₁ - s)⁻¹ =
          Real.log (y₁ - (-q / 2)) - Real.log (y₁ - b) := by
        have hd : ∀ s ∈ Set.uIcc (-q / 2) b,
            HasDerivAt (fun u : ℝ ↦ -Real.log (y₁ - u)) (y₁ - s)⁻¹ s := by
          intro s hs
          rw [Set.uIcc_of_le hb_gt.le] at hs
          exact (((hasDerivAt_id' s).const_sub y₁).log
            (by linarith [hs.2, hb_lt])).neg.congr_deriv (by ring)
        have hIc : ContinuousOn (fun s : ℝ ↦ (y₁ - s)⁻¹) (Set.uIcc (-q / 2) b) := by
          rw [Set.uIcc_of_le hb_gt.le]
          exact fun s hs ↦ ((by fun_prop : ContinuousAt (fun x ↦ y₁ - x) s).inv₀
            (by linarith [hs.2, hb_lt])).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hIc.intervalIntegrable]
        ring
      have hlog_eq : Real.log (y₁ - (-q / 2)) - Real.log (y₁ - b) = M * (|t| + 1) := by
        rw [show y₁ - b = (y₁ - (-q / 2)) * e by dsimp [b]; ring,
          Real.log_mul (by linarith) he_pos.ne']
        simp only [e, Real.log_exp]; ring
      have hrhs : ∫ s in (-q / 2)..b, -(M⁻¹ * (y₁ - s)⁻¹) = -(|t| + 1) := by
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hftc, hlog_eq]
        field_simp [hM_ne]
      exact hint_le.trans_eq hrhs
    have hTa_ge : |t| + 1 ≤ T a := by
      have hsub_a : Set.Icc a (-q / 2) ⊆ Set.Ioo y₂ y₁ :=
        fun s hs ↦ ⟨by linarith [ha_gt, hs.1], by linarith [hy₁, hs.2]⟩
      have hmono : ∀ s ∈ Set.Icc a (-q / 2), (w s)⁻¹ ≤ -(M⁻¹ * (s - y₂)⁻¹) := by
        intro s hs
        have hws : w s < 0 := hw_neg s (hsub_a hs)
        have hbd : -w s ≤ M * (s - y₂) := by
          have hm := hw_mvt le_rfl (ha_gt.le.trans hs.1) (hs.2.trans hy₁.le)
          rw [hw_y₂, sub_zero] at hm
          exact (le_abs_self (-w s)).trans (by simpa [abs_neg] using hm)
        have h1 : M⁻¹ * (s - y₂)⁻¹ ≤ (-w s)⁻¹ := by
          have := (inv_le_inv₀ (mul_pos hM_pos (by linarith [hs.1, ha_gt]))
            (neg_pos.mpr hws)).mpr hbd
          simpa [mul_inv, mul_comm] using this
        have hinv_eq : (w s)⁻¹ = -((-w s)⁻¹) := by rw [inv_neg, neg_neg]
        linarith
      have hI1 : IntervalIntegrable (fun s : ℝ ↦ (w s)⁻¹) volume a (-q / 2) :=
        (hinv_contOn.mono (by simpa [Set.uIcc_of_le ha_lt.le] using hsub_a)).intervalIntegrable
      have hI2_cont : ContinuousOn (fun s : ℝ ↦ -(M⁻¹ * (s - y₂)⁻¹)) (Set.uIcc a (-q / 2)) := by
        rw [Set.uIcc_of_le ha_lt.le]
        exact fun s hs ↦ ((((by fun_prop : ContinuousAt (fun x ↦ x - y₂) s).inv₀
          (by linarith [hs.1, ha_gt])).const_mul M⁻¹).neg).continuousWithinAt
      have hI2 : IntervalIntegrable (fun s : ℝ ↦ -(M⁻¹ * (s - y₂)⁻¹)) volume a (-q / 2) :=
        hI2_cont.intervalIntegrable
      have hint_le := intervalIntegral.integral_mono_on ha_lt.le hI1 hI2 hmono
      have hftc : ∫ s in a..(-q / 2), (s - y₂)⁻¹ =
          Real.log (-q / 2 - y₂) - Real.log (a - y₂) := by
        have hd : ∀ s ∈ Set.uIcc a (-q / 2),
            HasDerivAt (fun u : ℝ ↦ Real.log (u - y₂)) (s - y₂)⁻¹ s := by
          intro s hs
          rw [Set.uIcc_of_le ha_lt.le] at hs
          exact (((hasDerivAt_id' s).sub_const y₂).log
            (by linarith [hs.1, ha_gt])).congr_deriv (by ring)
        have hIc : ContinuousOn (fun s : ℝ ↦ (s - y₂)⁻¹) (Set.uIcc a (-q / 2)) := by
          rw [Set.uIcc_of_le ha_lt.le]
          exact fun s hs ↦ ((by fun_prop : ContinuousAt (fun x ↦ x - y₂) s).inv₀
            (by linarith [hs.1, ha_gt])).continuousWithinAt
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hIc.intervalIntegrable
      have hlog_eq : Real.log (-q / 2 - y₂) - Real.log (a - y₂) = M * (|t| + 1) := by
        rw [show a - y₂ = ((-q / 2) - y₂) * e by dsimp [a]; ring,
          Real.log_mul (by linarith) he_pos.ne']
        simp only [e, Real.log_exp]; ring
      have hTa_eq : T a = -∫ s in a..(-q / 2), (w s)⁻¹ := intervalIntegral.integral_symm a (-q / 2)
      have hrhs : ∫ s in a..(-q / 2), -(M⁻¹ * (s - y₂)⁻¹) = -(|t| + 1) := by
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hftc, hlog_eq]
        field_simp [hM_ne]
      linarith
    have ht_bd1 : -|t| ≤ t := neg_abs_le t
    have ht_bd2 : t ≤ |t| := le_abs_self t
    have ht_mem : -t ∈ Set.Icc (-T a) (-T b) :=
      ⟨by linarith [ht_bd2, hTa_ge], by linarith [ht_bd1, hTb_le]⟩
    have hcont_ab : ContinuousOn (fun u ↦ -T u) (Set.Icc a b) :=
      (hT_cont.mono fun s hs ↦ ⟨by linarith [ha_gt, hs.1], by linarith [hb_lt, hs.2]⟩).neg
    obtain ⟨u, hu_mem, hu_eq⟩ := intermediate_value_Icc (ha_lt.trans hb_gt).le hcont_ab ht_mem
    exact ⟨u, ⟨by linarith [ha_gt, hu_mem.1], by linarith [hb_lt, hu_mem.2]⟩, by linarith⟩
  choose y_sol hy_mem hy_eq using hT_surj
  have hy_zero : y_sol 0 = -q / 2 :=
    hT_anti.injOn (hy_mem 0) ⟨hy₂, hy₁⟩ ((hy_eq 0).trans hT_mid.symm)
  have hy_anti : StrictAnti y_sol := by
    intro t₁ t₂ ht
    by_contra hle
    have hT_le := (hT_anti_le (hy_mem t₂) (hy_mem t₁)).mpr (not_lt.mp hle)
    rw [hy_eq t₁, hy_eq t₂] at hT_le
    linarith
  have hy_cont : Continuous y_sol := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [Metric.continuousAt_iff]
    intro ε hε
    let u₁ : ℝ := max ((y₂ + y_sol t) / 2) (y_sol t - ε / 2)
    let u₂ : ℝ := min ((y_sol t + y₁) / 2) (y_sol t + ε / 2)
    have hu₁_lt : u₁ < y_sol t := max_lt (by linarith [(hy_mem t).1]) (by linarith)
    have hu₁_mem : u₁ ∈ Set.Ioo y₂ y₁ :=
      ⟨lt_max_of_lt_left (by linarith [(hy_mem t).1]), hu₁_lt.trans (hy_mem t).2⟩
    have hu₂_gt : y_sol t < u₂ := lt_min (by linarith [(hy_mem t).2]) (by linarith)
    have hu₂_mem : u₂ ∈ Set.Ioo y₂ y₁ :=
      ⟨(hy_mem t).1.trans hu₂_gt, lt_of_le_of_lt (min_le_left _ _) (by linarith [(hy_mem t).2])⟩
    have hTu₂ : T u₂ < t := by rw [← hy_eq t]; exact hT_anti (hy_mem t) hu₂_mem hu₂_gt
    have hTu₁ : t < T u₁ := by rw [← hy_eq t]; exact hT_anti hu₁_mem (hy_mem t) hu₁_lt
    refine ⟨min (t - T u₂) (T u₁ - t), lt_min (sub_pos.mpr hTu₂) (sub_pos.mpr hTu₁),
      fun {x} hx ↦ ?_⟩
    rw [Real.dist_eq] at hx ⊢
    have hx_gt : T u₂ < T (y_sol x) := by
      rw [hy_eq x]; linarith [(abs_lt.mp hx).1, min_le_left (t - T u₂) (T u₁ - t)]
    have hx_lt : T (y_sol x) < T u₁ := by
      rw [hy_eq x]; linarith [(abs_lt.mp hx).2, min_le_right (t - T u₂) (T u₁ - t)]
    have hyx_gt : u₁ < y_sol x := by
      by_contra hle
      exact not_le_of_gt hx_lt ((hT_anti_le hu₁_mem (hy_mem x)).mpr (not_lt.mp hle))
    have hyx_lt : y_sol x < u₂ := by
      by_contra hle
      exact not_le_of_gt hx_gt ((hT_anti_le (hy_mem x) hu₂_mem).mpr (not_lt.mp hle))
    have h1 : y_sol t - ε < y_sol x := by
      linarith [le_max_right ((y₂ + y_sol t) / 2) (y_sol t - ε / 2)]
    have h2 : y_sol x < y_sol t + ε := by
      linarith [min_le_right ((y_sol t + y₁) / 2) (y_sol t + ε / 2)]
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hy_deriv : ∀ t : ℝ, HasDerivAt y_sol (w (y_sol t)) t := fun t ↦ by
    have hinv := (hT_deriv (y_sol t) (hy_mem t)).of_local_left_inverse hy_cont.continuousAt
      (inv_ne_zero (hw_neg (y_sol t) (hy_mem t)).ne) (Eventually.of_forall hy_eq)
    simpa [inv_inv] using hinv
  let w_sol : ℝ → ℝ := fun t ↦ w (y_sol t)
  have hsol : IsTruncatedCMF2Sol 0 q b y_sol w_sol := (isTruncatedCMF2Sol_iff 0 q b y_sol w_sol).mpr
    fun t ↦ ⟨hy_deriv t, ((hw_deriv (y_sol t)).comp t (hy_deriv t)).congr_deriv
      (by simp only [cmf2Accel_apply, w_sol, c]; ring)⟩
  have hbot_y : Tendsto y_sol atBot (𝓝 y₁) := by
    rw [tendsto_iff_eventually]
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    let u : ℝ := max (-q / 2) (y₁ - ε / 2)
    have hu_mem : u ∈ Set.Ioo y₂ y₁ :=
      ⟨hy₂.trans_le (le_max_left _ _), max_lt hy₁ (by linarith)⟩
    refine Filter.eventually_atBot.mpr ⟨T u, fun t ht ↦ hball ?_⟩
    have hy_ge : u ≤ y_sol t := (hT_anti_le (hy_mem t) hu_mem).mp (by rw [hy_eq t]; exact ht)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr (hy_mem t).2)]
    linarith [le_max_right (-q / 2) (y₁ - ε / 2)]
  have htop_y : Tendsto y_sol atTop (𝓝 y₂) := by
    rw [tendsto_iff_eventually]
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    let u : ℝ := min (-q / 2) (y₂ + ε / 2)
    have hu_mem : u ∈ Set.Ioo y₂ y₁ :=
      ⟨lt_min hy₂ (by linarith), (min_le_left _ _).trans_lt hy₁⟩
    refine Filter.eventually_atTop.mpr ⟨T u, fun t ht ↦ hball ?_⟩
    have hy_le : y_sol t ≤ u := (hT_anti_le hu_mem (hy_mem t)).mp (by rw [hy_eq t]; exact ht)
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr (hy_mem t).1)]
    linarith [min_le_right (-q / 2) (y₂ + ε / 2)]
  have hbot_w : Tendsto w_sol atBot (𝓝 0) := by
    change Tendsto (w ∘ y_sol) atBot (𝓝 0)
    rw [← hw_y₁]
    exact hw_cont.continuousAt.tendsto.comp hbot_y
  have htop_w : Tendsto w_sol atTop (𝓝 0) := by
    change Tendsto (w ∘ y_sol) atTop (𝓝 0)
    rw [← hw_y₂]
    exact hw_cont.continuousAt.tendsto.comp htop_y
  exact ⟨y_sol, w_sol, hsol, hy_zero, hy_anti, hy_mem,
    fun t ↦ ⟨rfl, hw_neg (y_sol t) (hy_mem t)⟩, hbot_y, hbot_w, htop_y, htop_w⟩

private lemma exists_liebscher_arc_of_upper {q b y₁ y₀ : ℝ} (hy₁ : -q / 2 < y₁)
    (hy₀ : y₀ < -q / 2) (hbound : cmf2ZeroPIntegral q b y₀ 0 ≤ cmf2ZeroPIntegral q b y₁ 0) :
    ∃! y₂ : ℝ, IsLiebscherConnectingArc q b y₁ y₂ := by
  let I₀ : ℝ → ℝ := fun y ↦ cmf2ZeroPIntegral q b y 0
  have hI_cont : Continuous I₀ := by
    have hfun : I₀ =
        fun y : ℝ ↦ -(∫ s in (0 : ℝ)..y, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s)) := by
      ext y; simp [I₀, cmf2ZeroPIntegral_apply]
    rw [hfun]
    exact Continuous.neg (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_zeroPPotential q b y).continuousAt)
  have hI_mid : I₀ y₁ < I₀ (-q / 2) :=
    zeroPIntegral_zero_strictAntiOn q b (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy₁.le) hy₁
  have hmem : I₀ y₁ ∈ Set.Icc (I₀ y₀) (I₀ (-q / 2)) := ⟨hbound, hI_mid.le⟩
  obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ :=
    intermediate_value_Icc hy₀.le hI_cont.continuousOn hmem
  have hy₂_lt : y₂ < -q / 2 := by
    rcases lt_or_eq_of_le hy₂_mem.2 with hlt | rfl
    · exact hlt
    · linarith
  refine ⟨y₂, ⟨hy₂_lt, hy₂_eq, ?_⟩, ?_⟩
  · dsimp only
    have hy₂_eq' : cmf2ZeroPIntegral q b y₂ 0 = cmf2ZeroPIntegral q b y₁ 0 := hy₂_eq
    refine ⟨by simp, ?_, fun y hy ↦ ?_, fun y ↦ ?_,
      exists_heteroclinic_of_liebscher_arc hy₁ hy₂_lt hy₂_eq'⟩
    · rw [hy₂_eq', sub_self, mul_zero]
    · have hIy : I₀ y₁ < I₀ y := by
        rcases le_or_gt y (-q / 2) with hle | hgt
        · calc
            I₀ y₁ = I₀ y₂ := hy₂_eq.symm
            _ < I₀ y := zeroPIntegral_zero_strictMonoOn q b
              (Set.mem_Iic.mpr hy₂_lt.le) (Set.mem_Iic.mpr hle) hy.1
        · exact zeroPIntegral_zero_strictAntiOn q b
            (Set.mem_Ici.mpr hgt.le) (Set.mem_Ici.mpr hy₁.le) hy.2
      have hexp : 0 < Real.exp ((2 / 3 - 2 * b) * y) := Real.exp_pos _
      have hdiff : I₀ y₁ - I₀ y < 0 := sub_neg.mpr hIy
      exact mul_neg_of_pos_of_neg hexp hdiff
    · simp only [cmf2ZeroPIntegral_apply, mul_zero, zero_sub]
      have hexp_cancel :
          Real.exp (-(2 / 3 - 2 * b) * y) * Real.exp ((2 / 3 - 2 * b) * y) = 1 := by
        rw [← Real.exp_add, show -(2 / 3 - 2 * b) * y + (2 / 3 - 2 * b) * y = 0 by ring,
          Real.exp_zero]
      calc
        Real.exp (-(2 / 3 - 2 * b) * y) *
            (Real.exp ((2 / 3 - 2 * b) * y) *
              (-(∫ s in (0 : ℝ)..y₁, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s)) -
                -(∫ s in (0 : ℝ)..y, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s)))) -
            ∫ s in (0 : ℝ)..y, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s)
          = (Real.exp (-(2 / 3 - 2 * b) * y) * Real.exp ((2 / 3 - 2 * b) * y)) *
              ((∫ s in (0 : ℝ)..y, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s)) -
                ∫ s in (0 : ℝ)..y₁, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s)) -
              ∫ s in (0 : ℝ)..y, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s) := by ring
        _ = -(∫ s in (0 : ℝ)..y₁, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s)) := by
            rw [hexp_cancel]; ring
  · rintro y₂' ⟨hy₂'_lt, hy₂'_eq, -⟩
    exact (zeroPIntegral_zero_strictMonoOn q b).injOn
      (Set.mem_Iic.mpr hy₂'_lt.le) (Set.mem_Iic.mpr hy₂_lt.le) (hy₂'_eq.trans hy₂_eq.symm)

/-- Global existence and uniqueness of Liebscher connecting arcs and time-parametrized heteroclinic
trajectories in $\{w < 0\}$ at $p = 0$ for all $b \le 1 / 3$: every equilibrium $(y_1, 0)$ with
$y_1 > -q / 2$ is connected to a unique equilibrium $(y_2, 0)$ with $y_2 < -q / 2$ satisfying
`IsLiebscherConnectingArc q b y₁ y₂`. -/
theorem exists_liebscher_connecting_arc {q b y₁ : ℝ} (hb : b ≤ 1 / 3) (hy₁ : -q / 2 < y₁) :
    ∃! y₂ : ℝ, IsLiebscherConnectingArc q b y₁ y₂ := by
  let c : ℝ := 2 / 3 - 2 * b
  have hc : 0 ≤ c := by dsimp only [c]; linarith
  let m : ℝ := Real.exp (-c * (-q / 2 - 1))
  have hm_pos : 0 < m := Real.exp_pos _
  let y₀ : ℝ := min (-q / 2 - 1)
    (-q / 2 - 1 - (cmf2ZeroPIntegral q b (-q / 2 - 1) 0 - cmf2ZeroPIntegral q b y₁ 0) / (2 * m))
  have hy₀_le : y₀ ≤ -q / 2 - 1 := min_le_left _ _
  have hy₀_lt : y₀ < -q / 2 := by linarith
  have hmono : ∀ s ∈ Set.Icc y₀ (-q / 2 - 1),
      2 * m ≤ -(Real.exp (-c * s) * (q + 2 * s)) := by
    intro s hs
    have hexp_le : m ≤ Real.exp (-c * s) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.2])
    have hlin_ge : 2 ≤ -(q + 2 * s) := by linarith [hs.2]
    nlinarith
  have hcont_const : IntervalIntegrable (fun _ : ℝ ↦ 2 * m) volume y₀ (-q / 2 - 1) :=
    intervalIntegrable_const
  have hcont_rhs : IntervalIntegrable (fun s : ℝ ↦ -(Real.exp (-c * s) * (q + 2 * s)))
      volume y₀ (-q / 2 - 1) :=
    (by fun_prop : Continuous fun s : ℝ ↦ -(Real.exp (-c * s) * (q + 2 * s))).intervalIntegrable
      y₀ (-q / 2 - 1)
  have hint_mono := intervalIntegral.integral_mono_on hy₀_le hcont_const hcont_rhs hmono
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_mono
  have hsplit : (∫ s in (0 : ℝ)..(-q / 2 - 1), Real.exp (-c * s) * (q + 2 * s)) -
      ∫ s in (0 : ℝ)..y₀, Real.exp (-c * s) * (q + 2 * s) =
      ∫ s in y₀..(-q / 2 - 1), Real.exp (-c * s) * (q + 2 * s) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-c * s) * (q + 2 * s)).intervalIntegrable
        (0 : ℝ) y₀)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-c * s) * (q + 2 * s)).intervalIntegrable
        y₀ (-q / 2 - 1))
    linarith
  have hdiff_ge : 2 * m * (-q / 2 - 1 - y₀) ≤
      cmf2ZeroPIntegral q b (-q / 2 - 1) 0 - cmf2ZeroPIntegral q b y₀ 0 := by
    have hneg : ∫ s in y₀..(-q / 2 - 1), -(Real.exp (-c * s) * (q + 2 * s)) =
        -(∫ s in y₀..(-q / 2 - 1), Real.exp (-c * s) * (q + 2 * s)) :=
      intervalIntegral.integral_neg
    rw [hneg] at hint_mono
    simp only [cmf2ZeroPIntegral_apply, mul_zero, zero_sub]
    dsimp only [c] at hint_mono hsplit
    linarith
  have hy₀_rhs :
      cmf2ZeroPIntegral q b (-q / 2 - 1) 0 - cmf2ZeroPIntegral q b y₁ 0 ≤
        2 * m * (-q / 2 - 1 - y₀) := by
    have hle : y₀ ≤ -q / 2 - 1 -
        (cmf2ZeroPIntegral q b (-q / 2 - 1) 0 - cmf2ZeroPIntegral q b y₁ 0) / (2 * m) :=
      min_le_right _ _
    have h2m : 0 < 2 * m := by linarith
    have hmul := (div_le_iff₀ h2m).mp (by linarith :
      (cmf2ZeroPIntegral q b (-q / 2 - 1) 0 - cmf2ZeroPIntegral q b y₁ 0) / (2 * m) ≤
        -q / 2 - 1 - y₀)
    linarith
  exact exists_liebscher_arc_of_upper hy₁ hy₀_lt (by linarith)

/-- Local existence and uniqueness of Liebscher connecting arcs and time-parametrized heteroclinic
trajectories near $y = -q / 2$ for arbitrary $q, b \in \mathbb{R}$. -/
theorem exists_liebscher_connecting_arc_local (q b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y₁ ∈ Set.Ioo (-q / 2) (-q / 2 + δ),
      ∃! y₂ : ℝ, IsLiebscherConnectingArc q b y₁ y₂ := by
  let I₀ : ℝ → ℝ := fun y ↦ cmf2ZeroPIntegral q b y 0
  have hI_cont : Continuous I₀ := by
    have hfun : I₀ =
        fun y : ℝ ↦ -(∫ s in (0 : ℝ)..y, Real.exp (-(2 / 3 - 2 * b) * s) * (q + 2 * s)) := by
      ext y; simp [I₀, cmf2ZeroPIntegral_apply]
    rw [hfun]
    exact Continuous.neg (continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_zeroPPotential q b y).continuousAt)
  have hgt : I₀ (-q / 2 - 1) < I₀ (-q / 2) := by
    change (fun y : ℝ ↦ cmf2ZeroPIntegral q b y 0) (-q / 2 - 1) <
      (fun y : ℝ ↦ cmf2ZeroPIntegral q b y 0) (-q / 2)
    exact zeroPIntegral_zero_strictMonoOn q b
      (Set.mem_Iic.mpr (by linarith : -q / 2 - 1 ≤ -q / 2))
      (Set.mem_Iic.mpr (by linarith : -q / 2 ≤ -q / 2)) (by linarith)
  have hev : ∀ᶠ y₁ in 𝓝 (-q / 2), I₀ (-q / 2 - 1) < I₀ y₁ :=
    hI_cont.continuousAt.eventually (Ioi_mem_nhds hgt)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ_pos, fun y₁ hy₁ ↦ ?_⟩
  have hdist : dist y₁ (-q / 2) < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy₁.1)]
    linarith [hy₁.2]
  exact exists_liebscher_arc_of_upper hy₁.1 (by linarith) (hδ hdist).le

/-- Counterexample for Section 4.1 (Formalization Note 6): when $b > 1 / 3$, global Liebscher
connecting arcs need not exist. At $q = 0$, $b = 1 > 1 / 3$, and $y_1 = 1 > -q / 2 = 0$, one has
$I_{0,1}(y, 0) = -9 / 8 + e^{(4 / 3) y} (9 / 8 - (3 / 2) y) > -9 / 8$ for all $y \le 0$ whereas
$I_{0,1}(1, 0) = -9 / 8 - (3 / 8) e^{4 / 3} < -9 / 8$; hence no $y_2 < 0$ solves
$I_{0,1}(y_2, 0) = I_{0,1}(1, 0)$ and no solution of `IsTruncatedCMF2Sol 0 0 1` connects
$(1, 0)$ as $t \to -\infty$ to any $(y_2, 0)$ with $y_2 < 0$ as $t \to +\infty$. -/
theorem erratum_liebscher_global_arc_counterexample :
    (-((0 : ℝ) / 2) < 1) ∧
      (∀ y₂ : ℝ, y₂ < -((0 : ℝ) / 2) →
        cmf2ZeroPIntegral 0 1 y₂ 0 ≠ cmf2ZeroPIntegral 0 1 1 0) ∧
      (∀ y₂ : ℝ, y₂ < -((0 : ℝ) / 2) →
        ¬ ∃ y w : ℝ → ℝ, IsTruncatedCMF2Sol 0 0 1 y w ∧
          Tendsto y atBot (𝓝 1) ∧ Tendsto w atBot (𝓝 0) ∧
          Tendsto y atTop (𝓝 y₂) ∧ Tendsto w atTop (𝓝 0)) := by
  have hformula : ∀ y : ℝ,
      cmf2ZeroPIntegral 0 1 y 0 =
        -9 / 8 + Real.exp ((4 / 3 : ℝ) * y) * (9 / 8 - (3 / 2 : ℝ) * y) := by
    intro y
    let F : ℝ → ℝ := fun s ↦ Real.exp ((4 / 3 : ℝ) * s) * ((3 / 2 : ℝ) * s - 9 / 8)
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt F (Real.exp (-(2 / 3 - 2 * 1) * s) * (0 + 2 * s)) s := by
      intro s _
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp ((4 / 3 : ℝ) * u))
          (Real.exp ((4 / 3 : ℝ) * s) * (4 / 3 : ℝ)) s :=
        ((hasDerivAt_id s).const_mul (4 / 3 : ℝ)).congr_deriv (by ring) |>.exp
      have hlin : HasDerivAt (fun u : ℝ ↦ (3 / 2 : ℝ) * u - 9 / 8) (3 / 2 : ℝ) s :=
        ((hasDerivAt_id s).const_mul (3 / 2 : ℝ)).sub_const (9 / 8 : ℝ) |>.congr_deriv (by ring)
      refine (hexp.mul hlin).congr_deriv ?_
      have hcoef : -(2 / 3 - 2 * (1 : ℝ)) = 4 / 3 := by norm_num
      rw [hcoef]
      ring
    have hint : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (-(2 / 3 - 2 * (1 : ℝ)) * s) * (0 + 2 * s)) volume 0 y :=
      (by fun_prop : Continuous fun s : ℝ ↦
        Real.exp (-(2 / 3 - 2 * (1 : ℝ)) * s) * (0 + 2 * s)).intervalIntegrable 0 y
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [cmf2ZeroPIntegral_apply, mul_zero, zero_sub, hftc]
    simp only [F, mul_zero, Real.exp_zero, zero_sub, one_mul]
    ring
  have hne : ∀ y₂ : ℝ, y₂ < -((0 : ℝ) / 2) →
      cmf2ZeroPIntegral 0 1 y₂ 0 ≠ cmf2ZeroPIntegral 0 1 1 0 := by
    intro y₂ hy₂
    rw [hformula y₂, hformula 1]
    have hy₂_neg : y₂ < 0 := by linarith
    have hexp₂ : 0 < Real.exp ((4 / 3 : ℝ) * y₂) := Real.exp_pos _
    have hlin₂ : 0 < 9 / 8 - (3 / 2 : ℝ) * y₂ := by linarith
    have hexp₁ : 0 < Real.exp ((4 / 3 : ℝ) * 1) := Real.exp_pos _
    nlinarith
  refine ⟨by norm_num, hne, ?_⟩
  rintro y₂ hy₂ ⟨y, w, hsol, hbot_y, hbot_w, htop_y, htop_w⟩
  have hI_cont : Continuous (fun z : ℝ × ℝ ↦ cmf2ZeroPIntegral 0 1 z.1 z.2) := by
    have hfun : (fun z : ℝ × ℝ ↦ cmf2ZeroPIntegral 0 1 z.1 z.2) =
        fun z : ℝ × ℝ ↦ Real.exp (-(2 / 3 - 2 * (1 : ℝ)) * z.1) * z.2 -
          ∫ s in (0 : ℝ)..z.1, Real.exp (-(2 / 3 - 2 * (1 : ℝ)) * s) * (0 + 2 * s) := by
      ext z; simp [cmf2ZeroPIntegral_apply]
    rw [hfun]
    have h1 : Continuous (fun z : ℝ × ℝ ↦ Real.exp (-(2 / 3 - 2 * (1 : ℝ)) * z.1) * z.2) := by
      fun_prop
    have h2 : Continuous (fun z : ℝ × ℝ ↦
        ∫ s in (0 : ℝ)..z.1, Real.exp (-(2 / 3 - 2 * (1 : ℝ)) * s) * (0 + 2 * s)) :=
      (continuous_iff_continuousAt.mpr fun u ↦
        (hasDerivAt_zeroPPotential 0 1 u).continuousAt).comp continuous_fst
    exact h1.sub h2
  have hconst : ∀ t : ℝ, cmf2ZeroPIntegral 0 1 (y t) (w t) = cmf2ZeroPIntegral 0 1 (y 0) (w 0) :=
    fun t ↦ cmf2ZeroPIntegral_const_of_sol hsol t 0
  have hlim_bot : Tendsto (fun t ↦ cmf2ZeroPIntegral 0 1 (y t) (w t)) atBot
      (𝓝 (cmf2ZeroPIntegral 0 1 1 0)) :=
    (hI_cont.continuousAt (x := (1, 0))).tendsto.comp (hbot_y.prodMk_nhds hbot_w)
  have hlim_top : Tendsto (fun t ↦ cmf2ZeroPIntegral 0 1 (y t) (w t)) atTop
      (𝓝 (cmf2ZeroPIntegral 0 1 y₂ 0)) :=
    (hI_cont.continuousAt (x := (y₂, 0))).tendsto.comp (htop_y.prodMk_nhds htop_w)
  have hlim_bot_c : cmf2ZeroPIntegral 0 1 (y 0) (w 0) = cmf2ZeroPIntegral 0 1 1 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hconst t).symm) hlim_bot
  have hlim_top_c : cmf2ZeroPIntegral 0 1 (y 0) (w 0) = cmf2ZeroPIntegral 0 1 y₂ 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hconst t).symm) hlim_top
  exact hne y₂ hy₂ (hlim_top_c.symm.trans hlim_bot_c)

end LiebscherArcs

end Papers.arxiv_2110_01850

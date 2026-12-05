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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2110_01850.CenterManifoldDZ

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Qualitative Analysis of the Truncated Center-Manifold ODE Near $\mathbf{DZ}$

Qualitative and slow-fast analysis of the second-order truncated center-manifold ODE
$\ddot{y} = p y + q \dot{y} + 2 y \dot{y} + (2 / 3 - 2 b) \dot{y}^2$ near the double-zero
point $\mathbf{DZ}$ and codimension-three point $\mathbf{DZGH} = (1, -1, 1 / 3)$ studied by
Humphries, Krauskopf, Ruschel, and Sieber (`arXiv:2110.01850v3`), formalized under standard Lean
axioms.

## Main declarations

* Line of equilibria at $p = 0$ and transverse eigenvalue: `cmf2TransverseEig`,
  `cmf2ZeroP_equilibrium_and_jacobian`, `cmf2TransverseEig_neg_iff`,
  `cmf2TransverseEig_pos_iff`, `erratum_lineOfEquilibria_stability_threshold`.
* Invariant first integral and Liebscher connecting arcs at $p = 0$: `cmf2ZeroPIntegral`,
  `hasDerivAt_cmf2ZeroPIntegral_of_sol`, `cmf2ZeroPIntegral_const_of_sol`,
  `exists_liebscher_connecting_arc`, `exists_liebscher_connecting_arc_local`.
* Slow-fast rescaled ODE and slow manifold geometry: `cmf2RescaledAccel`,
  `IsRescaledSlowFastSol`, `isTruncatedCMF2Sol_iff_rescaledSlowFastSol`,
  `isRescaledSlowFastSol_iff_truncatedCMF2Sol`, `cmf2SlowManifold`,
  `mem_criticalManifold_iff_of_ne_zero`, `mem_criticalManifold_zero_iff`,
  `cmf2SlowManifold_pos_iff_of_neg`, `cmf2SlowManifold_neg_iff_of_neg`,
  `cmf2SlowManifold_pos_iff_of_pos`, `cmf2SlowManifold_neg_iff_of_pos`.
* Conservative system at $(q, b) = (0, 1 / 3)$, conserved potential $V$, and Hopf criticality:
  `IsConservativeCMF2Sol`, `isConservativeCMF2Sol_iff_eq_cons2`, `cmf2ConservedV`,
  `cmf2ConservedV_zero_zero`, `hasDerivAt_cmf2ConservedV_of_cons`,
  `cmf2ConservedV_const_of_cons`, `cmf2ConservedV_strict_global_min`,
  `hasDerivAt_cmf2ConservedV_along_sol`, `cmf2HopfFirstLyapunov`,
  `cmf2HopfFirstLyapunov_neg_iff`, `cmf2HopfFirstLyapunov_eq_zero_iff`,
  `cmf2HopfFirstLyapunov_pos_iff`, `cmf2HopfFirstLyapunov_trichotomy`.

## Source correspondence

- Source file: `hkrs_sdDDE_arXiv2.tex` (`arXiv:2110.01850v3`),
  Section 4, Section 4.1, Eqs. (17)–(19), and Figure 11.

See `README.md#formalization-notes` for source formula notes, counterexamples, and the
Liebscher connecting-arc scope clarification (`b ≤ 1 / 3` globally vs. local near `-q / 2`).
-/

public section

namespace Papers.arxiv_2110_01850

open Filter MeasureTheory Real Set
open scoped Topology

/-! ### 1. Line of Equilibria at $p = 0$ and Transverse Stability -/

section ZeroPEquilibria

/-- Nonzero transverse eigenvalue $q + 2 y$ of the planar system $\dot{y} = w$,
$\dot{w} = q w + 2 y w + (2 / 3 - 2 b) w^2$ along the line of equilibria $(y, 0)$ at $p = 0$. -/
def cmf2TransverseEig (q y : ℝ) : ℝ := q + 2 * y

lemma cmf2TransverseEig_def (q y : ℝ) : cmf2TransverseEig q y = q + 2 * y := by rfl

@[simp] lemma cmf2TransverseEig_apply (q y : ℝ) : cmf2TransverseEig q y = q + 2 * y := by rfl

/-- At $p = 0$, every constant state $(y_0, 0)$ is an equilibrium of the truncated center-manifold
ODE, and the planar vector field $(y, w) \mapsto (w, \mathrm{cmf2Accel}\;0\;q\;b\;y\;w)$ has
Jacobian $J = \begin{pmatrix} 0 & 1 \\ 0 & q + 2 y_0 \end{pmatrix}$ at $(y_0, 0)$ with trace
$q + 2 y_0$ and determinant $0$. -/
theorem cmf2ZeroP_equilibrium_and_jacobian (q b y₀ : ℝ) :
    cmf2Accel 0 q b y₀ 0 = 0 ∧
      IsTruncatedCMF2Sol 0 q b (fun _ ↦ y₀) (fun _ ↦ 0) ∧
      (∃ D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ),
        HasFDerivAt (fun z : ℝ × ℝ ↦ (z.2, cmf2Accel 0 q b z.1 z.2)) D (y₀, 0) ∧
        ∀ dz : ℝ × ℝ,
          D dz = ((Matrix.of ![![0, 1], ![0, q + 2 * y₀]]).mulVec ![dz.1, dz.2] 0,
            (Matrix.of ![![0, 1], ![0, q + 2 * y₀]]).mulVec ![dz.1, dz.2] 1)) ∧
      Matrix.trace (Matrix.of ![![0, 1], ![0, q + 2 * y₀]]) = cmf2TransverseEig q y₀ ∧
      Matrix.det (Matrix.of ![![0, 1], ![0, q + 2 * y₀]]) = 0 := by
  have heq : cmf2Accel 0 q b y₀ 0 = 0 := by simp [cmf2Accel_apply]
  have hsol : IsTruncatedCMF2Sol 0 q b (fun _ ↦ y₀) (fun _ ↦ 0) := by
    rw [isTruncatedCMF2Sol_iff]
    intro t
    refine ⟨hasDerivAt_const t y₀, ?_⟩
    simpa [heq] using hasDerivAt_const t (0 : ℝ)
  let fstL : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndL : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst : HasFDerivAt (fun z : ℝ × ℝ ↦ z.1) fstL (y₀, 0) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2) sndL (y₀, 0) := hasFDerivAt_snd
  have hlin : HasFDerivAt (fun z : ℝ × ℝ ↦ q * z.2) (q • sndL) (y₀, 0) := hsnd.const_smul q
  have hbilin : HasFDerivAt (fun z : ℝ × ℝ ↦ 2 * z.1 * z.2)
      ((2 * y₀) • sndL + (0 : ℝ) • ((2 : ℝ) • fstL)) (y₀, 0) :=
    (hfst.const_smul (2 : ℝ)).mul hsnd
  have hquad : HasFDerivAt (fun z : ℝ × ℝ ↦ (2 / 3 - 2 * b) * z.2 ^ 2)
      ((2 / 3 - 2 * b) • ((2 : ℕ) • (0 : ℝ) ^ (2 - 1)) • sndL) (y₀, 0) :=
    (hsnd.pow 2).const_smul (2 / 3 - 2 * b)
  have hacc : HasFDerivAt (fun z : ℝ × ℝ ↦ cmf2Accel 0 q b z.1 z.2)
      ((q • sndL + ((2 * y₀) • sndL + (0 : ℝ) • ((2 : ℝ) • fstL))) +
        ((2 / 3 - 2 * b) • ((2 : ℕ) • (0 : ℝ) ^ (2 - 1)) • sndL)) (y₀, 0) := by
    have hfun : (fun z : ℝ × ℝ ↦ cmf2Accel 0 q b z.1 z.2) =
        fun z : ℝ × ℝ ↦ q * z.2 + 2 * z.1 * z.2 + (2 / 3 - 2 * b) * z.2 ^ 2 := by
      ext z; simp [cmf2Accel_apply]
    rw [hfun]
    exact (hlin.add hbilin).add hquad
  refine ⟨heq, hsol, ⟨sndL.prod _, hsnd.prodMk hacc, fun dz ↦ ?_⟩, ?_, ?_⟩
  · ext
    · simp [sndL, Matrix.mulVec]
    · simp [fstL, sndL, Matrix.mulVec]; ring
  · simp [Matrix.trace, Fin.sum_univ_two, cmf2TransverseEig_apply]
  · simp [Matrix.det_fin_two]

/-- Transverse stability region at $p = 0$: `cmf2TransverseEig q y < 0` iff $y < -q / 2$. -/
theorem cmf2TransverseEig_neg_iff (q y : ℝ) : cmf2TransverseEig q y < 0 ↔ y < -q / 2 := by
  rw [cmf2TransverseEig_apply]
  constructor <;> intro h <;> linarith

/-- Transverse instability region at $p = 0$: `0 < cmf2TransverseEig q y` iff $-q / 2 < y$. -/
theorem cmf2TransverseEig_pos_iff (q y : ℝ) : 0 < cmf2TransverseEig q y ↔ -q / 2 < y := by
  rw [cmf2TransverseEig_apply]
  constructor <;> intro h <;> linarith

/-- Erratum for Section `\label{sec:degDZ}` line 488: the stability threshold along the line of
equilibria $\dot{y} = 0$ at $p = 0$ is $y = -q / 2$ (as stated at line 528), not $y = -q$. Both
$(q, y) = (-2, 3 / 2)$ (where $y < -q$ yet $q + 2 y > 0$) and $(q, y) = (2, -3 / 2)$ (where
$y > -q$ yet $q + 2 y < 0$) provide concrete counterexamples. -/
theorem erratum_lineOfEquilibria_stability_threshold :
    ((-2 : ℝ) < 0 ∧ (3 / 2 : ℝ) < -(-2 : ℝ) ∧ 0 < cmf2TransverseEig (-2) (3 / 2)) ∧
      ((0 : ℝ) < 2 ∧ -(2 : ℝ) < (-3 / 2 : ℝ) ∧ cmf2TransverseEig 2 (-3 / 2) < 0) := by
  simp only [cmf2TransverseEig_apply]
  norm_num

end ZeroPEquilibria

/-! ### 2. First Integral and Liebscher Connecting Arcs at $p = 0$ -/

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

private lemma exists_liebscher_arc_of_upper {q b y₁ y₀ : ℝ} (hy₁ : -q / 2 < y₁)
    (hy₀ : y₀ < -q / 2) (hbound : cmf2ZeroPIntegral q b y₀ 0 ≤ cmf2ZeroPIntegral q b y₁ 0) :
    ∃! y₂ : ℝ, y₂ < -q / 2 ∧ cmf2ZeroPIntegral q b y₂ 0 = cmf2ZeroPIntegral q b y₁ 0 ∧
      let w : ℝ → ℝ := fun y ↦
        Real.exp ((2 / 3 - 2 * b) * y) *
          (cmf2ZeroPIntegral q b y₁ 0 - cmf2ZeroPIntegral q b y 0)
      w y₁ = 0 ∧ w y₂ = 0 ∧ (∀ y ∈ Set.Ioo y₂ y₁, w y < 0) ∧
        ∀ y : ℝ, cmf2ZeroPIntegral q b y (w y) = cmf2ZeroPIntegral q b y₁ 0 := by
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
    refine ⟨by simp, ?_, fun y hy ↦ ?_, fun y ↦ ?_⟩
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

/-- Global existence and uniqueness of Liebscher connecting arcs in $\{w < 0\}$ at $p = 0$ for all
$b \le 1 / 3$: every equilibrium $(y_1, 0)$ with $y_1 > -q / 2$ is connected to a unique
equilibrium $(y_2, 0)$ with $y_2 < -q / 2$ along the level set of `cmf2ZeroPIntegral`. -/
theorem exists_liebscher_connecting_arc {q b y₁ : ℝ} (hb : b ≤ 1 / 3) (hy₁ : -q / 2 < y₁) :
    ∃! y₂ : ℝ, y₂ < -q / 2 ∧ cmf2ZeroPIntegral q b y₂ 0 = cmf2ZeroPIntegral q b y₁ 0 ∧
      let w : ℝ → ℝ := fun y ↦
        Real.exp ((2 / 3 - 2 * b) * y) *
          (cmf2ZeroPIntegral q b y₁ 0 - cmf2ZeroPIntegral q b y 0)
      w y₁ = 0 ∧ w y₂ = 0 ∧ (∀ y ∈ Set.Ioo y₂ y₁, w y < 0) ∧
        ∀ y : ℝ, cmf2ZeroPIntegral q b y (w y) = cmf2ZeroPIntegral q b y₁ 0 := by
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

/-- Local existence and uniqueness of Liebscher connecting arcs near $y = -q / 2$ for arbitrary
$q, b \in \mathbb{R}$. -/
theorem exists_liebscher_connecting_arc_local (q b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y₁ ∈ Set.Ioo (-q / 2) (-q / 2 + δ),
      ∃! y₂ : ℝ, y₂ < -q / 2 ∧ cmf2ZeroPIntegral q b y₂ 0 = cmf2ZeroPIntegral q b y₁ 0 ∧
        let w : ℝ → ℝ := fun y ↦
          Real.exp ((2 / 3 - 2 * b) * y) *
            (cmf2ZeroPIntegral q b y₁ 0 - cmf2ZeroPIntegral q b y 0)
        w y₁ = 0 ∧ w y₂ = 0 ∧ (∀ y ∈ Set.Ioo y₂ y₁, w y < 0) ∧
          ∀ y : ℝ, cmf2ZeroPIntegral q b y (w y) = cmf2ZeroPIntegral q b y₁ 0 := by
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

end LiebscherArcs

/-! ### 3. Slow-Fast Rescaled ODE (`\label{eq:cmf_rescaled}`) and Slow Manifold Geometry -/

section SlowFastRescaling

/-- Right-hand side $-y + q v + 2 y v - (2 / 3 - 2 b) p v^2$ of the fast equation in
`\label{eq:cmf_rescaled}`. -/
noncomputable def cmf2RescaledAccel (p q b y v : ℝ) : ℝ :=
  -y + q * v + 2 * y * v - (2 / 3 - 2 * b) * p * v ^ 2

lemma cmf2RescaledAccel_def (p q b y v : ℝ) :
    cmf2RescaledAccel p q b y v = -y + q * v + 2 * y * v - (2 / 3 - 2 * b) * p * v ^ 2 := by rfl

@[simp] lemma cmf2RescaledAccel_apply (p q b y v : ℝ) :
    cmf2RescaledAccel p q b y v = -y + q * v + 2 * y * v - (2 / 3 - 2 * b) * p * v ^ 2 := by rfl

/-- Solution of the slow-fast rescaled planar system $y' = v$,
$(-p) v' = -y + q v + 2 y v - (2 / 3 - 2 b) p v^2$ (`\label{eq:cmf_rescaled}`). -/
def IsRescaledSlowFastSol (p q b : ℝ) (y v : ℝ → ℝ) : Prop :=
  ∀ τ : ℝ, HasDerivAt y (v τ) τ ∧
    ∃ v' : ℝ, HasDerivAt v v' τ ∧ (-p) * v' = cmf2RescaledAccel p q b (y τ) (v τ)

lemma isRescaledSlowFastSol_def (p q b : ℝ) (y v : ℝ → ℝ) :
    IsRescaledSlowFastSol p q b y v =
      ∀ τ : ℝ, HasDerivAt y (v τ) τ ∧
        ∃ v' : ℝ, HasDerivAt v v' τ ∧ (-p) * v' = cmf2RescaledAccel p q b (y τ) (v τ) := by rfl

@[simp] lemma isRescaledSlowFastSol_iff (p q b : ℝ) (y v : ℝ → ℝ) :
    IsRescaledSlowFastSol p q b y v ↔
      ∀ τ : ℝ, HasDerivAt y (v τ) τ ∧
        ∃ v' : ℝ, HasDerivAt v v' τ ∧ (-p) * v' = cmf2RescaledAccel p q b (y τ) (v τ) := by rfl

/-- For $p \ne 0$, rescaling time via $\tau = (-p) t$ and setting
$\tilde{y}(\tau) = y(\tau / (-p))$, $\tilde{v}(\tau) = w(\tau / (-p)) / (-p)$ establishes an exact
equivalence between `IsTruncatedCMF2Sol` and `IsRescaledSlowFastSol`. -/
theorem isTruncatedCMF2Sol_iff_rescaledSlowFastSol {p : ℝ} (hp : p ≠ 0) (q b : ℝ)
    (y w : ℝ → ℝ) :
    IsTruncatedCMF2Sol p q b y w ↔
      IsRescaledSlowFastSol p q b (fun τ ↦ y (τ / (-p))) (fun τ ↦ w (τ / (-p)) / (-p)) := by
  have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
  rw [isTruncatedCMF2Sol_iff, isRescaledSlowFastSol_iff]
  constructor
  · intro hsol τ
    obtain ⟨hy, hw⟩ := hsol (τ / (-p))
    have hscale : HasDerivAt (fun s : ℝ ↦ s / (-p)) (1 / (-p)) τ :=
      (hasDerivAt_id τ).div_const (-p)
    refine ⟨?_, (cmf2Accel p q b (y (τ / (-p))) (w (τ / (-p))) * (1 / (-p))) / (-p), ?_, ?_⟩
    · exact (hy.comp τ hscale).congr_deriv (by ring)
    · exact (hw.comp τ hscale).div_const (-p)
    · simp only [cmf2Accel_apply, cmf2RescaledAccel_apply]
      field_simp [hp, hnp]
      ring
  · intro hsol t
    obtain ⟨hy, v', hv, hv'⟩ := hsol ((-p) * t)
    have hscale : HasDerivAt (fun s : ℝ ↦ (-p) * s) (-p) t :=
      ((hasDerivAt_id t).const_mul (-p)).congr_deriv (by ring)
    have hcomp_y : HasDerivAt (fun s ↦ y (((-p) * s) / (-p)))
        ((w ((-p) * t / (-p)) / (-p)) * (-p)) t :=
      hy.comp t hscale
    have hfun_y : (fun s ↦ y (((-p) * s) / (-p))) = y := by
      ext s; congr 1; field_simp [hnp]
    rw [hfun_y] at hcomp_y
    have harg_t : ((-p) * t) / (-p) = t := by field_simp [hnp]
    simp only [harg_t] at hcomp_y hv hv'
    refine ⟨hcomp_y.congr_deriv (by field_simp [hnp]), ?_⟩
    have hcomp_w : HasDerivAt (fun s ↦ (-p) * (w (((-p) * s) / (-p)) / (-p))) (-p * (v' * -p)) t :=
      (hv.comp t hscale).const_mul (-p)
    have hfun_w : (fun s ↦ (-p) * (w (((-p) * s) / (-p)) / (-p))) = w := by
      ext s
      have hs : ((-p) * s) / (-p) = s := by field_simp [hnp]
      rw [hs]
      field_simp [hnp]
    rw [hfun_w] at hcomp_w
    refine hcomp_w.congr_deriv ?_
    calc
      -p * (v' * -p) = ((-p) * v') * (-p) := by ring
      _ = cmf2RescaledAccel p q b (y t) (w t / (-p)) * (-p) := by rw [hv']
      _ = cmf2Accel p q b (y t) (w t) := by
          simp only [cmf2RescaledAccel_apply, cmf2Accel_apply]
          field_simp [hp, hnp]
          ring

/-- Forward equivalence: for $p \ne 0$, $(\tilde{y}, \tilde{v})$ solves `IsRescaledSlowFastSol`
iff $y(t) = \tilde{y}((-p) t)$, $w(t) = (-p) \tilde{v}((-p) t)$ solves `IsTruncatedCMF2Sol`. -/
theorem isRescaledSlowFastSol_iff_truncatedCMF2Sol {p : ℝ} (hp : p ≠ 0) (q b : ℝ)
    (y v : ℝ → ℝ) :
    IsRescaledSlowFastSol p q b y v ↔
      IsTruncatedCMF2Sol p q b (fun t ↦ y ((-p) * t)) (fun t ↦ (-p) * v ((-p) * t)) := by
  have hnp : -p ≠ 0 := neg_ne_zero.mpr hp
  have hiff := isTruncatedCMF2Sol_iff_rescaledSlowFastSol hp q b
    (fun t ↦ y ((-p) * t)) (fun t ↦ (-p) * v ((-p) * t))
  have hy_eq : (fun τ ↦ y ((-p) * (τ / (-p)))) = y := by
    ext τ; congr 1; field_simp [hnp]
  have hv_eq : (fun τ ↦ (-p) * v ((-p) * (τ / (-p))) / (-p)) = v := by
    ext τ
    have hτ : (-p) * (τ / (-p)) = τ := by field_simp [hnp]
    rw [hτ]
    field_simp [hnp]
  rw [hy_eq, hv_eq] at hiff
  exact hiff.symm

/-- Critical (slow) manifold $v = y / (q + 2 y)$ of `\label{eq:cmf_rescaled}` at $p = 0$. -/
noncomputable def cmf2SlowManifold (q y : ℝ) : ℝ := y / (q + 2 * y)

lemma cmf2SlowManifold_def (q y : ℝ) : cmf2SlowManifold q y = y / (q + 2 * y) := by rfl

@[simp] lemma cmf2SlowManifold_apply (q y : ℝ) : cmf2SlowManifold q y = y / (q + 2 * y) := by rfl

/-- For $q \ne 0$, the critical manifold $-y + q v + 2 y v = 0$ avoids the pole line $y = -q / 2$
and is the graph $v = \mathrm{cmf2SlowManifold}\;q\;y$. -/
theorem mem_criticalManifold_iff_of_ne_zero {q : ℝ} (hq : q ≠ 0) (y v : ℝ) :
    -y + q * v + 2 * y * v = 0 ↔ y ≠ -q / 2 ∧ v = cmf2SlowManifold q y := by
  rw [cmf2SlowManifold_apply]
  constructor
  · intro h
    have hne : q + 2 * y ≠ 0 := by
      intro h0
      have hy : y = -q / 2 := by linarith
      rw [hy] at h
      ring_nf at h
      exact hq (by linarith)
    have hy_ne : y ≠ -q / 2 := fun hy ↦ hne (by linarith)
    refine ⟨hy_ne, ?_⟩
    rw [eq_div_iff hne]
    linarith
  · rintro ⟨hy_ne, rfl⟩
    have hne : q + 2 * y ≠ 0 := fun h0 ↦ hy_ne (by linarith)
    have hmul := div_mul_cancel₀ y hne
    linarith

/-- At $q = 0$, the critical manifold $-y + 2 y v = 0$ splits into the singular vertical branch
$y = 0$ and the regular horizontal branch $v = 1 / 2$, intersecting at $(0, 1 / 2)$. -/
theorem mem_criticalManifold_zero_iff (y v : ℝ) :
    -y + 0 * v + 2 * y * v = 0 ↔ y = 0 ∨ v = 1 / 2 := by
  have hfac : -y + 0 * v + 2 * y * v = y * (2 * v - 1) := by ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (by ring)

/-- For $q < 0$, the slow vector field $y' = \mathrm{cmf2SlowManifold}\;q\;y$ is positive
(increasing $y$) iff $y < 0$ or $y > -q / 2$. -/
theorem cmf2SlowManifold_pos_iff_of_neg {q : ℝ} (hq : q < 0) (y : ℝ) :
    0 < cmf2SlowManifold q y ↔ y < 0 ∨ -q / 2 < y := by
  rw [cmf2SlowManifold_apply]
  constructor
  · intro h
    rcases lt_trichotomy (q + 2 * y) 0 with hneg | hzero | hpos
    · left
      by_contra hy
      have hy_ge : 0 ≤ y := not_lt.mp hy
      exact not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hy_ge hneg.le) h
    · rw [hzero, div_zero] at h
      exact False.elim (lt_irrefl 0 h)
    · right
      linarith
  · rintro (hy | hy)
    · exact div_pos_of_neg_of_neg hy (by linarith)
    · exact div_pos (by linarith) (by linarith)

/-- For $q < 0$, the slow vector field $y' = \mathrm{cmf2SlowManifold}\;q\;y$ is negative
(decreasing $y$) iff $y \in (0, -q / 2)$. -/
theorem cmf2SlowManifold_neg_iff_of_neg {q : ℝ} (hq : q < 0) (y : ℝ) :
    cmf2SlowManifold q y < 0 ↔ y ∈ Set.Ioo 0 (-q / 2) := by
  rw [cmf2SlowManifold_apply, Set.mem_Ioo]
  constructor
  · intro h
    rcases lt_trichotomy (q + 2 * y) 0 with hneg | hzero | hpos
    · refine ⟨?_, by linarith⟩
      by_contra hy
      have hy_le : y ≤ 0 := not_lt.mp hy
      exact not_lt_of_ge (div_nonneg_of_nonpos hy_le hneg.le) h
    · rw [hzero, div_zero] at h
      exact False.elim (lt_irrefl 0 h)
    · exfalso
      have hy_pos : 0 < y := by linarith
      exact not_lt_of_ge (div_nonneg hy_pos.le hpos.le) h
  · rintro ⟨hy1, hy2⟩
    exact div_neg_of_pos_of_neg hy1 (by linarith)

/-- For $q > 0$, the slow vector field $y' = \mathrm{cmf2SlowManifold}\;q\;y$ is positive
(increasing $y$) iff $y < -q / 2$ or $y > 0$. -/
theorem cmf2SlowManifold_pos_iff_of_pos {q : ℝ} (hq : 0 < q) (y : ℝ) :
    0 < cmf2SlowManifold q y ↔ y < -q / 2 ∨ 0 < y := by
  rw [cmf2SlowManifold_apply]
  constructor
  · intro h
    rcases lt_trichotomy (q + 2 * y) 0 with hneg | hzero | hpos
    · exact Or.inl (by linarith)
    · rw [hzero, div_zero] at h
      exact False.elim (lt_irrefl 0 h)
    · right
      by_contra hy
      have hy_le : y ≤ 0 := not_lt.mp hy
      exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hy_le hpos.le) h
  · rintro (hy | hy)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact div_pos hy (by linarith)

/-- For $q > 0$, the slow vector field $y' = \mathrm{cmf2SlowManifold}\;q\;y$ is negative
(decreasing $y$) iff $y \in (-q / 2, 0)$. -/
theorem cmf2SlowManifold_neg_iff_of_pos {q : ℝ} (hq : 0 < q) (y : ℝ) :
    cmf2SlowManifold q y < 0 ↔ y ∈ Set.Ioo (-q / 2) 0 := by
  rw [cmf2SlowManifold_apply, Set.mem_Ioo]
  constructor
  · intro h
    rcases lt_trichotomy (q + 2 * y) 0 with hneg | hzero | hpos
    · exfalso
      have hy_neg : y < 0 := by linarith
      exact not_lt_of_ge (div_nonneg_of_nonpos hy_neg.le hneg.le) h
    · rw [hzero, div_zero] at h
      exact False.elim (lt_irrefl 0 h)
    · refine ⟨by linarith, ?_⟩
      by_contra hy
      have hy_ge : 0 ≤ y := not_lt.mp hy
      exact not_lt_of_ge (div_nonneg hy_ge hpos.le) h
  · rintro ⟨hy1, hy2⟩
    exact div_neg_of_neg_of_pos hy2 (by linarith)

end SlowFastRescaling

/-! ### 4. Conservative System (`\label{eq:cons2}`), Potential $V$, and Hopf Criticality -/

section ConservativePotentialAndHopf

/-- Solution of the conservative rescaled system $y' = v$, $(-p) v' = -y + 2 y v$
(`\label{eq:cons2}`) at $q = 0$, $b = 1 / 3$. -/
def IsConservativeCMF2Sol (p : ℝ) (y v : ℝ → ℝ) : Prop :=
  IsRescaledSlowFastSol p 0 (1 / 3) y v

lemma isConservativeCMF2Sol_def (p : ℝ) (y v : ℝ → ℝ) :
    IsConservativeCMF2Sol p y v = IsRescaledSlowFastSol p 0 (1 / 3) y v := by rfl

@[simp] lemma isConservativeCMF2Sol_iff (p : ℝ) (y v : ℝ → ℝ) :
    IsConservativeCMF2Sol p y v ↔ IsRescaledSlowFastSol p 0 (1 / 3) y v := by rfl

/-- Equivalence between `IsConservativeCMF2Sol` and the explicit system `\label{eq:cons2}`:
$y' = v$, $(-p) v' = -y + 2 y v$. -/
theorem isConservativeCMF2Sol_iff_eq_cons2 (p : ℝ) (y v : ℝ → ℝ) :
    IsConservativeCMF2Sol p y v ↔
      ∀ τ : ℝ, HasDerivAt y (v τ) τ ∧
        ∃ v' : ℝ, HasDerivAt v v' τ ∧ (-p) * v' = -y τ + 2 * y τ * v τ := by
  rw [isConservativeCMF2Sol_iff, isRescaledSlowFastSol_iff]
  refine forall_congr' fun τ ↦ and_congr_right fun _ ↦ exists_congr fun v' ↦
    and_congr_right fun _ ↦ ?_
  simp only [cmf2RescaledAccel_apply]
  have hring : -y τ + 0 * v τ + 2 * y τ * v τ - (2 / 3 - 2 * (1 / 3 : ℝ)) * p * v τ ^ 2 =
      -y τ + 2 * y τ * v τ := by ring
  rw [hring]

/-- Conserved Lyapunov potential $V(y, v) = -\log(p v - p / 2) - 2 v - 2 y^2 / p$
(`\label{eq:consquant}`) for the conservative system `\label{eq:cons2}` when $p < 0$ and
$v < 1 / 2$. -/
noncomputable def cmf2ConservedV (p y v : ℝ) : ℝ :=
  -Real.log (p * v - p / 2) - 2 * v - 2 * y ^ 2 / p

lemma cmf2ConservedV_def (p y v : ℝ) :
    cmf2ConservedV p y v = -Real.log (p * v - p / 2) - 2 * v - 2 * y ^ 2 / p := by rfl

@[simp] lemma cmf2ConservedV_apply (p y v : ℝ) :
    cmf2ConservedV p y v = -Real.log (p * v - p / 2) - 2 * v - 2 * y ^ 2 / p := by rfl

/-- Value $V(0, 0) = -\log(-p / 2)$ at the center equilibrium $(0, 0)$. -/
theorem cmf2ConservedV_zero_zero (p : ℝ) : cmf2ConservedV p 0 0 = -Real.log (-p / 2) := by
  simp only [cmf2ConservedV_apply]
  ring_nf

/-- Conservation rate along `\label{eq:cons2}`: when $p < 0$ and $v(\tau) < 1 / 2$, the time
derivative of $V(y(\tau), v(\tau))$ vanishes identically. -/
theorem hasDerivAt_cmf2ConservedV_of_cons {p : ℝ} (hp : p < 0) {y v : ℝ → ℝ}
    (hsol : IsConservativeCMF2Sol p y v) {τ : ℝ} (hv : v τ < 1 / 2) :
    HasDerivAt (fun s ↦ cmf2ConservedV p (y s) (v s)) 0 τ := by
  obtain ⟨hy, v', hdv, hv'⟩ := (isConservativeCMF2Sol_iff_eq_cons2 p y v).mp hsol τ
  have hp_ne : p ≠ 0 := hp.ne
  have harg_pos : 0 < p * v τ - p / 2 := by nlinarith
  have harg_ne : p * v τ - p / 2 ≠ 0 := harg_pos.ne'
  have harg_d : HasDerivAt (fun s : ℝ ↦ p * v s - p / 2) (p * v') τ :=
    ((hdv.const_mul p).sub_const (p / 2)).congr_deriv (by ring)
  have hlog : HasDerivAt (fun s : ℝ ↦ -Real.log (p * v s - p / 2))
      (-(p * v' / (p * v τ - p / 2))) τ :=
    (harg_d.log harg_ne).neg
  have hv2 : HasDerivAt (fun s : ℝ ↦ 2 * v s) (2 * v') τ :=
    (hdv.const_mul 2).congr_deriv (by ring)
  have hy2 : HasDerivAt (fun s : ℝ ↦ 2 * (y s) ^ 2 / p) (2 * (2 * (y τ) ^ 1 * v τ) / p) τ :=
    (((hy.pow 2).const_mul 2).div_const p).congr_deriv (by ring)
  have htot := (hlog.sub hv2).sub hy2
  have hfun : (((fun s ↦ -Real.log (p * v s - p / 2)) - fun s ↦ 2 * v s) -
      fun s ↦ 2 * (y s) ^ 2 / p) =
      fun s ↦ cmf2ConservedV p (y s) (v s) := by
    ext s; simp [cmf2ConservedV_apply]
  rw [hfun] at htot
  refine htot.congr_deriv ?_
  have hv'_val : v' = (y τ - 2 * y τ * v τ) / p := by
    rw [eq_div_iff_mul_eq hp_ne]
    linarith
  have h2v : -1 + v τ * 2 ≠ 0 := by linarith
  rw [hv'_val]
  field_simp [hp_ne, harg_ne, h2v]
  have hinv : (-1 + v τ * 2) * (-1 + v τ * 2)⁻¹ = 1 := mul_inv_cancel₀ h2v
  linear_combination (2 * y τ) * hinv

private lemma tendsto_cmf2ConservedV_atTop_of_tendsto_half {p : ℝ} (hp : p < 0)
    {y v : ℝ → ℝ} {τs : ℝ} (hy_cont : ContinuousAt y τs) (hv_cont : ContinuousAt v τs)
    (hv_eq : v τs = 1 / 2) {l : Filter ℝ} (hl_le : l ≤ 𝓝 τs)
    (hl_lt : ∀ᶠ s in l, v s < 1 / 2) :
    Tendsto (fun s ↦ cmf2ConservedV p (y s) (v s)) l atTop := by
  have harg_tendsto : Tendsto (fun s ↦ p * v s - p / 2) l (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have ht := ((tendsto_const_nhds (x := p)).mul (hv_cont.tendsto.mono_left hl_le)).sub
        (tendsto_const_nhds (x := p / 2))
      have hzero : p * v τs - p / 2 = 0 := by rw [hv_eq]; ring
      rwa [hzero] at ht
    · filter_upwards [hl_lt] with s hs
      rw [Set.mem_Ioi]
      nlinarith
  have hlog_tendsto : Tendsto (fun s ↦ -Real.log (p * v s - p / 2)) l atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp harg_tendsto)
  have hrem_tendsto : Tendsto (fun s ↦ -2 * v s - 2 * (y s) ^ 2 / p) l
      (𝓝 (-2 * v τs - 2 * (y τs) ^ 2 / p)) := by
    have h1 := ((tendsto_const_nhds (x := (-2 : ℝ))).mul (hv_cont.tendsto.mono_left hl_le)).sub
      (((tendsto_const_nhds (x := (2 : ℝ))).mul ((hy_cont.tendsto.mono_left hl_le).pow 2)).div_const
        p)
    exact h1
  have hsum := Tendsto.atTop_add hlog_tendsto hrem_tendsto
  refine hsum.congr fun s ↦ ?_
  simp only [cmf2ConservedV_apply]
  ring

/-- Global invariance and barrier theorem for `\label{eq:cons2}`: when $p < 0$, every solution
$(y, v)$ starting with $v(\tau_0) < 1 / 2$ remains strictly below the singular line $v = 1 / 2$
and preserves $V(y(\tau), v(\tau)) = V(y(\tau_0), v(\tau_0))$ for all $\tau \in \mathbb{R}$. -/
theorem cmf2ConservedV_const_of_cons {p : ℝ} (hp : p < 0) {y v : ℝ → ℝ}
    (hsol : IsConservativeCMF2Sol p y v) {τ₀ : ℝ} (hv₀ : v τ₀ < 1 / 2) (τ : ℝ) :
    v τ < 1 / 2 ∧ cmf2ConservedV p (y τ) (v τ) = cmf2ConservedV p (y τ₀) (v τ₀) := by
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun s ↦
    ((isConservativeCMF2Sol_iff_eq_cons2 p y v).mp hsol s).1.continuousAt
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun s ↦ by
    obtain ⟨-, v', hdv, -⟩ := (isConservativeCMF2Sol_iff_eq_cons2 p y v).mp hsol s
    exact hdv.continuousAt
  have hall_lt : ∀ s : ℝ, v s < 1 / 2 := by
    intro τ₁
    by_contra hge
    have hle : 1 / 2 ≤ v τ₁ := not_lt.mp hge
    let S : Set ℝ := {s ∈ Set.uIcc τ₀ τ₁ | 1 / 2 ≤ v s}
    have hS_comp : IsCompact S :=
      isCompact_uIcc.inter_right (isClosed_le continuous_const hv_cont)
    have hS_ne : S.Nonempty := ⟨τ₁, ⟨Set.right_mem_uIcc, hle⟩⟩
    rcases le_total τ₀ τ₁ with h01 | h10
    · obtain ⟨τs, hτs_mem, hτs_least⟩ := hS_comp.exists_isLeast hS_ne
      dsimp only [S] at hτs_mem
      rw [Set.mem_ofPred_eq, Set.uIcc_of_le h01] at hτs_mem
      have hτs_gt : τ₀ < τs := by
        rcases lt_or_eq_of_le hτs_mem.1.1 with hlt | rfl
        · exact hlt
        · linarith [hτs_mem.2]
      have hv_lt_Ico : ∀ s ∈ Set.Ico τ₀ τs, v s < 1 / 2 := by
        intro s hs
        by_contra hs_ge
        have hs_mem : s ∈ S := by
          dsimp only [S]
          rw [Set.mem_ofPred_eq, Set.uIcc_of_le h01]
          exact ⟨⟨hs.1, hs.2.le.trans hτs_mem.1.2⟩, not_lt.mp hs_ge⟩
        exact not_lt_of_ge (hτs_least hs_mem) hs.2
      have hv_τs_eq : v τs = 1 / 2 := by
        refine le_antisymm ?_ hτs_mem.2
        have hnhds : 𝓝[<] τs ≤ 𝓝 τs := nhdsWithin_le_nhds
        have ht := hv_cont.continuousAt.tendsto.mono_left hnhds
        have hev : ∀ᶠ s in 𝓝[<] τs, v s ≤ 1 / 2 := by
          filter_upwards [Ico_mem_nhdsLT hτs_gt] with s hs using (hv_lt_Ico s hs).le
        exact le_of_tendsto ht hev
      have hconst_Ico : ∀ s ∈ Set.Ico τ₀ τs,
          cmf2ConservedV p (y s) (v s) = cmf2ConservedV p (y τ₀) (v τ₀) := by
        intro s hs
        refine (convex_Ico τ₀ τs).is_const_of_fderivWithin_eq_zero
          (fun u hu ↦
            (hasDerivAt_cmf2ConservedV_of_cons hp hsol
              (hv_lt_Ico u hu)).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ ?_) hs ⟨le_rfl, hτs_gt⟩
        have hd := hasDerivAt_cmf2ConservedV_of_cons hp hsol (hv_lt_Ico u hu)
        exact ContinuousLinearMap.ext_ring
          (by simpa [derivWithin] using
            hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico τ₀ τs u hu))
      have ht_top := tendsto_cmf2ConservedV_atTop_of_tendsto_half hp hy_cont.continuousAt
        hv_cont.continuousAt hv_τs_eq nhdsWithin_le_nhds
        (by filter_upwards [Ico_mem_nhdsLT hτs_gt] with s hs using hv_lt_Ico s hs)
      have ht_const : Tendsto (fun s ↦ cmf2ConservedV p (y s) (v s)) (𝓝[<] τs)
          (𝓝 (cmf2ConservedV p (y τ₀) (v τ₀))) :=
        tendsto_const_nhds.congr'
          (by filter_upwards [Ico_mem_nhdsLT hτs_gt] with s hs using (hconst_Ico s hs).symm)
      exact not_tendsto_atTop_of_tendsto_nhds ht_const ht_top
    · obtain ⟨τs, hτs_mem, hτs_greatest⟩ := hS_comp.exists_isGreatest hS_ne
      dsimp only [S] at hτs_mem
      rw [Set.mem_ofPred_eq, Set.uIcc_of_ge h10] at hτs_mem
      have hτs_lt : τs < τ₀ := by
        rcases lt_or_eq_of_le hτs_mem.1.2 with hlt | rfl
        · exact hlt
        · linarith [hτs_mem.2]
      have hv_lt_Ioc : ∀ s ∈ Set.Ioc τs τ₀, v s < 1 / 2 := by
        intro s hs
        by_contra hs_ge
        have hs_mem : s ∈ S := by
          dsimp only [S]
          rw [Set.mem_ofPred_eq, Set.uIcc_of_ge h10]
          exact ⟨⟨hτs_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hs_ge⟩
        exact not_lt_of_ge (hτs_greatest hs_mem) hs.1
      have hv_τs_eq : v τs = 1 / 2 := by
        refine le_antisymm ?_ hτs_mem.2
        have hnhds : 𝓝[>] τs ≤ 𝓝 τs := nhdsWithin_le_nhds
        have ht := hv_cont.continuousAt.tendsto.mono_left hnhds
        have hev : ∀ᶠ s in 𝓝[>] τs, v s ≤ 1 / 2 := by
          filter_upwards [Ioc_mem_nhdsGT hτs_lt] with s hs using (hv_lt_Ioc s hs).le
        exact le_of_tendsto ht hev
      have hconst_Ioc : ∀ s ∈ Set.Ioc τs τ₀,
          cmf2ConservedV p (y s) (v s) = cmf2ConservedV p (y τ₀) (v τ₀) := by
        intro s hs
        refine (convex_Ioc τs τ₀).is_const_of_fderivWithin_eq_zero
          (fun u hu ↦
            (hasDerivAt_cmf2ConservedV_of_cons hp hsol
              (hv_lt_Ioc u hu)).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ ?_) hs ⟨hτs_lt, le_rfl⟩
        have hd := hasDerivAt_cmf2ConservedV_of_cons hp hsol (hv_lt_Ioc u hu)
        exact ContinuousLinearMap.ext_ring
          (by simpa [derivWithin] using
            hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc τs τ₀ u hu))
      have ht_top := tendsto_cmf2ConservedV_atTop_of_tendsto_half hp hy_cont.continuousAt
        hv_cont.continuousAt hv_τs_eq nhdsWithin_le_nhds
        (by filter_upwards [Ioc_mem_nhdsGT hτs_lt] with s hs using hv_lt_Ioc s hs)
      have ht_const : Tendsto (fun s ↦ cmf2ConservedV p (y s) (v s)) (𝓝[>] τs)
          (𝓝 (cmf2ConservedV p (y τ₀) (v τ₀))) :=
        tendsto_const_nhds.congr'
          (by filter_upwards [Ioc_mem_nhdsGT hτs_lt] with s hs using (hconst_Ioc s hs).symm)
      exact not_tendsto_atTop_of_tendsto_nhds ht_const ht_top
  refine ⟨hall_lt τ, ?_⟩
  exact is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_cmf2ConservedV_of_cons hp hsol (hall_lt s)).differentiableAt)
    (fun s ↦ (hasDerivAt_cmf2ConservedV_of_cons hp hsol (hall_lt s)).deriv) τ τ₀

/-- Strict global minimum of $V(y, v)$ on $\mathbb{R} \times (-\infty, 1 / 2)$ for $p < 0$:
$V(0, 0) \le V(y, v)$ with equality if and only if $(y, v) = (0, 0)$, establishing that $(0, 0)$
is a nonlinear center of `\label{eq:cons2}`. -/
theorem cmf2ConservedV_strict_global_min {p : ℝ} (hp : p < 0) {y v : ℝ} (hv : v < 1 / 2) :
    cmf2ConservedV p 0 0 ≤ cmf2ConservedV p y v ∧
      (cmf2ConservedV p 0 0 = cmf2ConservedV p y v ↔ y = 0 ∧ v = 0) := by
  have hnp : 0 < -p := neg_pos.mpr hp
  have hhalf : 0 < -p / 2 := by linarith
  have h12 : 0 < 1 - 2 * v := by linarith
  have hsplit : p * v - p / 2 = (-p / 2) * (1 - 2 * v) := by ring
  have hlog_split : Real.log (p * v - p / 2) = Real.log (-p / 2) + Real.log (1 - 2 * v) := by
    rw [hsplit, Real.log_mul hhalf.ne' h12.ne']
  have hdiff : cmf2ConservedV p y v - cmf2ConservedV p 0 0 =
      (-Real.log (1 - 2 * v) - 2 * v) + 2 * y ^ 2 / (-p) := by
    rw [cmf2ConservedV_zero_zero, cmf2ConservedV_apply, hlog_split]
    have hp_ne : p ≠ 0 := hp.ne
    have hnp_ne : -p ≠ 0 := hnp.ne'
    field_simp [hp_ne, hnp_ne]
    ring
  have hterm1 : 0 ≤ -Real.log (1 - 2 * v) - 2 * v := by
    have hlog := Real.log_le_sub_one_of_pos h12
    linarith
  have hterm2 : 0 ≤ 2 * y ^ 2 / (-p) := div_nonneg (by positivity) hnp.le
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have hsum : (-Real.log (1 - 2 * v) - 2 * v) + 2 * y ^ 2 / (-p) = 0 := by linarith
    have ht1 : -Real.log (1 - 2 * v) - 2 * v = 0 := by linarith
    have ht2 : 2 * y ^ 2 / (-p) = 0 := by linarith
    have hv0 : v = 0 := by
      have h12_eq : 1 - 2 * v = 1 := by
        by_contra hne
        have hlt := Real.log_lt_sub_one_of_pos h12 hne
        linarith
      linarith
    have hy0 : y = 0 := by
      have hy2 : 2 * y ^ 2 = 0 := (div_eq_zero_iff.mp ht2).resolve_right hnp.ne'
      have hsq : y ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    exact ⟨hy0, hv0⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Exact Lyapunov dissipation identity along any solution $(y, w)$ of `IsTruncatedCMF2Sol p q b`
when $p < 0$ and $w(t) < -p / 2$:
$\frac{d}{dt} V(y(t), w(t) / (-p)) = \frac{-4 w(t)^2 (q + (2 / 3 - 2 b) w(t))}{p (-p - 2 w(t))}$. -/
theorem hasDerivAt_cmf2ConservedV_along_sol {p q b : ℝ} (hp : p < 0) {y w : ℝ → ℝ}
    (hsol : IsTruncatedCMF2Sol p q b y w) {t : ℝ} (hw : w t < -p / 2) :
    HasDerivAt (fun s ↦ cmf2ConservedV p (y s) (w s / (-p)))
      (-4 * w t ^ 2 * (q + (2 / 3 - 2 * b) * w t) / (p * (-p - 2 * w t))) t := by
  obtain ⟨hy, hdw⟩ := (isTruncatedCMF2Sol_iff p q b y w).mp hsol t
  have hp_ne : p ≠ 0 := hp.ne
  have hnp_ne : -p ≠ 0 := neg_ne_zero.mpr hp_ne
  have hden_pos : 0 < -p - 2 * w t := by linarith
  have hden_ne : -p - 2 * w t ≠ 0 := hden_pos.ne'
  have harg_ne : p * (w t / (-p)) - p / 2 ≠ 0 := by
    have hval : p * (w t / (-p)) - p / 2 = (-p - 2 * w t) / 2 := by
      field_simp [hp_ne, hnp_ne]
      ring
    rw [hval]
    exact div_ne_zero hden_ne two_ne_zero
  have hv_d : HasDerivAt (fun s : ℝ ↦ w s / (-p)) (cmf2Accel p q b (y t) (w t) / (-p)) t :=
    hdw.div_const (-p)
  have harg_d : HasDerivAt (fun s : ℝ ↦ p * (w s / (-p)) - p / 2)
      (p * (cmf2Accel p q b (y t) (w t) / (-p))) t :=
    ((hv_d.const_mul p).sub_const (p / 2)).congr_deriv (by ring)
  have hlog : HasDerivAt (fun s : ℝ ↦ -Real.log (p * (w s / (-p)) - p / 2))
      (-(p * (cmf2Accel p q b (y t) (w t) / (-p)) / (p * (w t / (-p)) - p / 2))) t :=
    (harg_d.log harg_ne).neg
  have hv2 : HasDerivAt (fun s : ℝ ↦ 2 * (w s / (-p)))
      (2 * (cmf2Accel p q b (y t) (w t) / (-p))) t :=
    (hv_d.const_mul 2).congr_deriv (by ring)
  have hy2 : HasDerivAt (fun s : ℝ ↦ 2 * (y s) ^ 2 / p) (2 * (2 * (y t) ^ 1 * w t) / p) t :=
    (((hy.pow 2).const_mul 2).div_const p).congr_deriv (by ring)
  have htot := (hlog.sub hv2).sub hy2
  have hfun : (((fun s ↦ -Real.log (p * (w s / (-p)) - p / 2)) - fun s ↦ 2 * (w s / (-p))) -
      fun s ↦ 2 * (y s) ^ 2 / p) =
      fun s ↦ cmf2ConservedV p (y s) (w s / (-p)) := by
    ext s; simp [cmf2ConservedV_apply]
  rw [hfun] at htot
  refine htot.congr_deriv ?_
  simp only [cmf2Accel_apply]
  have hden2 : -p - w t * 2 ≠ 0 := by linarith
  field_simp [hp_ne, hnp_ne, harg_ne, hden_ne, hden2]
  have hinv : (-p - w t * 2) * (-p - w t * 2)⁻¹ = 1 := mul_inv_cancel₀ hden2
  linear_combination
    (6 * p ^ 2 * y t + 12 * p * y t * w t + 6 * p * q * w t +
      4 * p * w t ^ 2 - 12 * b * p * w t ^ 2) * hinv

/-- First Hopf criticality coefficient $(b - 1 / 3) / (2 (-p))$ along the Hopf curve $q = 0$,
$p < 0$ (Section `\label{sec:cmfdynamics}` line 544). -/
noncomputable def cmf2HopfFirstLyapunov (p b : ℝ) : ℝ := (b - 1 / 3) / (2 * (-p))

lemma cmf2HopfFirstLyapunov_def (p b : ℝ) :
    cmf2HopfFirstLyapunov p b = (b - 1 / 3) / (2 * (-p)) := by rfl

@[simp] lemma cmf2HopfFirstLyapunov_apply (p b : ℝ) :
    cmf2HopfFirstLyapunov p b = (b - 1 / 3) / (2 * (-p)) := by rfl

/-- For $p < 0$, the Hopf bifurcation is subcritical (`cmf2HopfFirstLyapunov p b < 0`) iff
$b < 1 / 3$. -/
theorem cmf2HopfFirstLyapunov_neg_iff {p b : ℝ} (hp : p < 0) :
    cmf2HopfFirstLyapunov p b < 0 ↔ b < 1 / 3 := by
  rw [cmf2HopfFirstLyapunov_apply, div_neg_iff]
  have hpos : 0 < 2 * (-p) := by linarith
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · linarith
    · linarith
  · intro hb
    exact Or.inr ⟨by linarith, hpos⟩

/-- For $p < 0$, the truncated center-manifold ODE is infinitely degenerate / conservative
(`cmf2HopfFirstLyapunov p b = 0`) iff $b = 1 / 3$. -/
theorem cmf2HopfFirstLyapunov_eq_zero_iff {p b : ℝ} (hp : p < 0) :
    cmf2HopfFirstLyapunov p b = 0 ↔ b = 1 / 3 := by
  rw [cmf2HopfFirstLyapunov_apply, div_eq_zero_iff]
  have hp_ne : p ≠ 0 := hp.ne
  simp [hp_ne, sub_eq_zero]

/-- For $p < 0$, the Hopf bifurcation is supercritical (`0 < cmf2HopfFirstLyapunov p b`) iff
$b > 1 / 3$. -/
theorem cmf2HopfFirstLyapunov_pos_iff {p b : ℝ} (hp : p < 0) :
    0 < cmf2HopfFirstLyapunov p b ↔ 1 / 3 < b := by
  rw [cmf2HopfFirstLyapunov_apply, div_pos_iff]
  have hpos : 0 < 2 * (-p) := by linarith
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · linarith
    · linarith
  · intro hb
    exact Or.inl ⟨by linarith, hpos⟩

/-- Hopf criticality trichotomy across $b = 1 / 3$ for $p < 0$: subcritical for $b < 1 / 3$,
degenerate conservative for $b = 1 / 3$, and supercritical for $b > 1 / 3$. -/
theorem cmf2HopfFirstLyapunov_trichotomy {p : ℝ} (hp : p < 0) (b : ℝ) :
    (b < 1 / 3 → cmf2HopfFirstLyapunov p b < 0) ∧
      (b = 1 / 3 → cmf2HopfFirstLyapunov p b = 0) ∧
      (1 / 3 < b → 0 < cmf2HopfFirstLyapunov p b) :=
  ⟨(cmf2HopfFirstLyapunov_neg_iff hp).mpr,
    (cmf2HopfFirstLyapunov_eq_zero_iff hp).mpr,
    (cmf2HopfFirstLyapunov_pos_iff hp).mpr⟩

end ConservativePotentialAndHopf

end Papers.arxiv_2110_01850

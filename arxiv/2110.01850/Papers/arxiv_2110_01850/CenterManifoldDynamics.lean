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
public import Papers.arxiv_2110_01850.LiebscherArcs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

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
* Invariant first integral and Liebscher connecting arcs at $p = 0$ (via `LiebscherArcs`):
  `cmf2ZeroPIntegral`, `hasDerivAt_cmf2ZeroPIntegral_of_sol`, `cmf2ZeroPIntegral_const_of_sol`,
  `IsLiebscherHeteroclinicSol`, `IsLiebscherConnectingArc`, `exists_liebscher_connecting_arc`,
  `exists_liebscher_connecting_arc_local`, `erratum_liebscher_global_arc_counterexample`.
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
  `hasDerivAt_cmf2ConservedV_along_sol`, `guckenheimerHolmesFirstLyapunov`,
  `cmf2HopfNormalFormG`, `cmf2HopfNormalFormG_eq`, `isRescaledSlowFastSol_hopfNormalForm`,
  `cmf2HopfFirstLyapunov`, `cmf2HopfFirstLyapunov_eq`,
  `cmf2HopfFirstLyapunov_pos_iff`, `cmf2HopfFirstLyapunov_eq_zero_iff`,
  `cmf2HopfFirstLyapunov_neg_iff`, `cmf2HopfFirstLyapunov_trichotomy`,
  `cmf2HopfLyapunovFn`, `cmf2HopfLyapunovFn_zero_zero`, `cmf2HopfLyapunovFn_at_third`,
  `hasDerivAt_cmf2HopfLyapunovFn_of_sol`, `cmf2HopfLyapunovFn_strict_local_min`,
  `cmf2HopfLyapunovFn_deriv_sign_near_zero`.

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

/-- Discrepancy note for Section 4 line 488: the stability threshold along the line of
equilibria $\dot{y} = 0$ at $p = 0$ is $y = -q / 2$ (as stated at line 528), not $y = -q$. Both
$(q, y) = (-2, 3 / 2)$ (where $y < -q$ yet $q + 2 y > 0$) and $(q, y) = (2, -3 / 2)$ (where
$y > -q$ yet $q + 2 y < 0$) provide concrete counterexamples. -/
theorem erratum_lineOfEquilibria_stability_threshold :
    ((-2 : ℝ) < 0 ∧ (3 / 2 : ℝ) < -(-2 : ℝ) ∧ 0 < cmf2TransverseEig (-2) (3 / 2)) ∧
      ((0 : ℝ) < 2 ∧ -(2 : ℝ) < (-3 / 2 : ℝ) ∧ cmf2TransverseEig 2 (-3 / 2) < 0) := by
  simp only [cmf2TransverseEig_apply]
  norm_num

end ZeroPEquilibria

/-! ### 2. Slow-Fast Rescaled ODE (Eq. (17)) and Slow Manifold Geometry -/

section SlowFastRescaling

/-- Right-hand side $-y + q v + 2 y v - (2 / 3 - 2 b) p v^2$ of the fast equation in
Eq. (17). -/
noncomputable def cmf2RescaledAccel (p q b y v : ℝ) : ℝ :=
  -y + q * v + 2 * y * v - (2 / 3 - 2 * b) * p * v ^ 2

lemma cmf2RescaledAccel_def (p q b y v : ℝ) :
    cmf2RescaledAccel p q b y v = -y + q * v + 2 * y * v - (2 / 3 - 2 * b) * p * v ^ 2 := by rfl

@[simp] lemma cmf2RescaledAccel_apply (p q b y v : ℝ) :
    cmf2RescaledAccel p q b y v = -y + q * v + 2 * y * v - (2 / 3 - 2 * b) * p * v ^ 2 := by rfl

/-- Solution of the slow-fast rescaled planar system $y' = v$,
$(-p) v' = -y + q v + 2 y v - (2 / 3 - 2 b) p v^2$ (Eq. (17)). -/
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

/-- Critical (slow) manifold $v = y / (q + 2 y)$ of Eq. (17) at $p = 0$. -/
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

/-! ### 3. Conservative System (Eq. (18)), Potential $V$, and Hopf Criticality -/

section ConservativePotentialAndHopf

/-- Solution of the conservative rescaled system $y' = v$, $(-p) v' = -y + 2 y v$
(Eq. (18)) at $q = 0$, $b = 1 / 3$. -/
def IsConservativeCMF2Sol (p : ℝ) (y v : ℝ → ℝ) : Prop :=
  IsRescaledSlowFastSol p 0 (1 / 3) y v

lemma isConservativeCMF2Sol_def (p : ℝ) (y v : ℝ → ℝ) :
    IsConservativeCMF2Sol p y v = IsRescaledSlowFastSol p 0 (1 / 3) y v := by rfl

@[simp] lemma isConservativeCMF2Sol_iff (p : ℝ) (y v : ℝ → ℝ) :
    IsConservativeCMF2Sol p y v ↔ IsRescaledSlowFastSol p 0 (1 / 3) y v := by rfl

/-- Equivalence between `IsConservativeCMF2Sol` and the explicit system Eq. (18):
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
(Eq. (19)) for the conservative system Eq. (18) when $p < 0$ and
$v < 1 / 2$. -/
noncomputable def cmf2ConservedV (p y v : ℝ) : ℝ :=
  -Real.log (p * v - p / 2) - 2 * v - 2 * y ^ 2 / p

lemma cmf2ConservedV_def (p y v : ℝ) :
    cmf2ConservedV p y v = -Real.log (p * v - p / 2) - 2 * v - 2 * y ^ 2 / p := by rfl

@[simp] lemma cmf2ConservedV_apply (p y v : ℝ) :
    cmf2ConservedV p y v = -Real.log (p * v - p / 2) - 2 * v - 2 * y ^ 2 / p := by rfl

/-- Value $V(0, 0) = -\log(-p / 2)$ at the center equilibrium $(0, 0)$ for $p < 0$. -/
theorem cmf2ConservedV_zero_zero {p : ℝ} (_hp : p < 0) :
    cmf2ConservedV p 0 0 = -Real.log (-p / 2) := by
  simp only [cmf2ConservedV_apply, mul_zero, zero_sub, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  ring_nf

/-- Conservation rate along Eq. (18): when $p < 0$ and $v(\tau) < 1 / 2$, the time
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

/-- Global invariance and barrier theorem for Eq. (18): when $p < 0$, every solution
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
is a nonlinear center of Eq. (18). -/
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
    rw [cmf2ConservedV_zero_zero hp, cmf2ConservedV_apply, hlog_split]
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

/-- Exact Lyapunov dissipation identity along any trajectory $(y, w)$ satisfying the truncated
center-manifold ODE at time $t$ when $p < 0$ and $w(t) < -p / 2$:
$\frac{d}{dt} V(y(t), w(t) / (-p)) = \frac{-4 w(t)^2 (q + (2 / 3 - 2 b) w(t))}{p (-p - 2 w(t))}$. -/
theorem hasDerivAt_cmf2ConservedV_along_sol {p q b : ℝ} (hp : p < 0) {y w : ℝ → ℝ}
    {t : ℝ} (hy : HasDerivAt y (w t) t) (hdw : HasDerivAt w (cmf2Accel p q b (y t) (w t)) t)
    (hw : w t < -p / 2) :
    HasDerivAt (fun s ↦ cmf2ConservedV p (y s) (w s / (-p)))
      (-4 * w t ^ 2 * (q + (2 / 3 - 2 * b) * w t) / (p * (-p - 2 * w t))) t := by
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

/-- Guckenheimer–Holmes (1983) Eq. (3.4.11) first Lyapunov coefficient $a$ for a planar normal
form $\dot{x}_1 = -\omega x_2 + f(x_1, x_2)$, $\dot{x}_2 = \omega x_1 + g(x_1, x_2)$ at $(0, 0)$
with frequency $\omega > 0$, in terms of the partial derivatives of $f$ and $g$ at $(0, 0)$. -/
noncomputable def guckenheimerHolmesFirstLyapunov
    (ω f_xx f_xy f_yy f_xxx f_xyy g_xx g_xy g_yy g_xxy g_yyy : ℝ) : ℝ :=
  (1 / 16) * (f_xxx + f_xyy + g_xxy + g_yyy) +
    (1 / (16 * ω)) *
      (f_xy * (f_xx + f_yy) - g_xy * (g_xx + g_yy) - f_xx * g_xx + f_yy * g_yy)

lemma guckenheimerHolmesFirstLyapunov_def
    (ω f_xx f_xy f_yy f_xxx f_xyy g_xx g_xy g_yy g_xxy g_yyy : ℝ) :
    guckenheimerHolmesFirstLyapunov
        ω f_xx f_xy f_yy f_xxx f_xyy g_xx g_xy g_yy g_xxy g_yyy =
      (1 / 16) * (f_xxx + f_xyy + g_xxy + g_yyy) +
        (1 / (16 * ω)) *
          (f_xy * (f_xx + f_yy) - g_xy * (g_xx + g_yy) - f_xx * g_xx + f_yy * g_yy) := by rfl

@[simp] lemma guckenheimerHolmesFirstLyapunov_apply
    (ω f_xx f_xy f_yy f_xxx f_xyy g_xx g_xy g_yy g_xxy g_yyy : ℝ) :
    guckenheimerHolmesFirstLyapunov
        ω f_xx f_xy f_yy f_xxx f_xyy g_xx g_xy g_yy g_xxy g_yyy =
      (1 / 16) * (f_xxx + f_xyy + g_xxy + g_yyy) +
        (1 / (16 * ω)) *
          (f_xy * (f_xx + f_yy) - g_xy * (g_xx + g_yy) - f_xx * g_xx + f_yy * g_yy) := by rfl

/-- Nonlinearity $g(x_1, x_2)$ of the rescaled center-manifold system Eq. (17) at $q = 0$, $p < 0$
in normal-form coordinates $x_1 = y$, $x_2 = -\sqrt{-p}\, v$ with $\omega = 1 / \sqrt{-p}$,
satisfying $x_1' = -\omega x_2$ and $x_2' = \omega x_1 + g(x_1, x_2)$. -/
noncomputable def cmf2HopfNormalFormG (p b x₁ x₂ : ℝ) : ℝ :=
  -(1 / Real.sqrt (-p)) * (cmf2RescaledAccel p 0 b x₁ (-x₂ / Real.sqrt (-p)) + x₁)

lemma cmf2HopfNormalFormG_def (p b x₁ x₂ : ℝ) :
    cmf2HopfNormalFormG p b x₁ x₂ =
      -(1 / Real.sqrt (-p)) * (cmf2RescaledAccel p 0 b x₁ (-x₂ / Real.sqrt (-p)) + x₁) := by rfl

@[simp] lemma cmf2HopfNormalFormG_apply (p b x₁ x₂ : ℝ) :
    cmf2HopfNormalFormG p b x₁ x₂ =
      -(1 / Real.sqrt (-p)) * (cmf2RescaledAccel p 0 b x₁ (-x₂ / Real.sqrt (-p)) + x₁) := by rfl

/-- Closed-form quadratic expansion of `cmf2HopfNormalFormG p b x₁ x₂` for $p < 0$. -/
theorem cmf2HopfNormalFormG_eq {p : ℝ} (hp : p < 0) (b x₁ x₂ : ℝ) :
    cmf2HopfNormalFormG p b x₁ x₂ =
      (2 / (-p)) * x₁ * x₂ - ((2 / 3 - 2 * b) / Real.sqrt (-p)) * x₂ ^ 2 := by
  set s : ℝ := Real.sqrt (-p)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hp)
  have hs_sq : s ^ 2 = -p := Real.sq_sqrt (neg_pos.mpr hp).le
  have hp_sq : p = -(s ^ 2) := by linarith
  simp only [cmf2HopfNormalFormG, cmf2RescaledAccel_apply]
  change -(1 / s) * (-x₁ + 0 * (-x₂ / s) + 2 * x₁ * (-x₂ / s) -
      (2 / 3 - 2 * b) * p * (-x₂ / s) ^ 2 + x₁) =
    (2 / (-p)) * x₁ * x₂ - ((2 / 3 - 2 * b) / s) * x₂ ^ 2
  rw [hp_sq]
  field_simp [hs_pos.ne']
  ring

/-- Any trajectory $(y, v)$ satisfying the rescaled slow-fast system Eq. (17) at $q = 0$, $p < 0$
at time $\tau$ solves the Hopf normal-form system
$x_1' = -\omega x_2$, $x_2' = \omega x_1 + \mathrm{cmf2HopfNormalFormG}\;p\;b\;x_1\;x_2$ at $\tau$
with $\omega = 1 / \sqrt{-p}$ under $(x_1, x_2) = (y, -\sqrt{-p}\, v)$. -/
theorem isRescaledSlowFastSol_hopfNormalForm {p b : ℝ} (hp : p < 0) {y v : ℝ → ℝ}
    (τ : ℝ) (hy : HasDerivAt y (v τ) τ) {v' : ℝ} (hdv : HasDerivAt v v' τ)
    (hv' : (-p) * v' = cmf2RescaledAccel p 0 b (y τ) (v τ)) :
    let ω := 1 / Real.sqrt (-p)
    let x₁ := y
    let x₂ := fun s ↦ -Real.sqrt (-p) * v s
    HasDerivAt x₁ (-ω * x₂ τ) τ ∧
      HasDerivAt x₂ (ω * x₁ τ + cmf2HopfNormalFormG p b (x₁ τ) (x₂ τ)) τ := by
  set s : ℝ := Real.sqrt (-p)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr hp)
  have hs_sq : s ^ 2 = -p := Real.sq_sqrt (neg_pos.mpr hp).le
  have hp_sq : p = -(s ^ 2) := by linarith
  refine ⟨hy.congr_deriv ?_, ?_⟩
  · change v τ = -(1 / s) * (-s * v τ)
    field_simp [hs_pos.ne']
  · refine (hdv.const_mul (-s)).congr_deriv ?_
    have hv'_val : v' = cmf2RescaledAccel p 0 b (y τ) (v τ) / (-p) := by
      rw [eq_div_iff (neg_pos.mpr hp).ne']
      linarith
    rw [hv'_val, cmf2HopfNormalFormG_eq hp]
    simp only [cmf2RescaledAccel_apply]
    change -s * ((-y τ + 0 * v τ + 2 * y τ * v τ - (2 / 3 - 2 * b) * p * v τ ^ 2) / (-p)) =
      (1 / s) * y τ + ((2 / (-p)) * y τ * (-s * v τ) - ((2 / 3 - 2 * b) / s) * (-s * v τ) ^ 2)
    rw [hp_sq]
    field_simp [hs_pos.ne']
    ring

/-- First Hopf criticality coefficient along the Hopf curve $q = 0$, $p < 0$ (Section 4.1),
defined via the Guckenheimer–Holmes Eq. (3.4.11) formula applied to the normal-form nonlinearity
`cmf2HopfNormalFormG p b` derived from `cmf2RescaledAccel p 0 b`. -/
noncomputable def cmf2HopfFirstLyapunov (p b : ℝ) : ℝ :=
  guckenheimerHolmesFirstLyapunov (1 / Real.sqrt (-p))
    0 0 0 0 0
    (deriv (deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ 0)) 0)
    (deriv (fun x₂ ↦ deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ x₂) 0) 0)
    (deriv (deriv (fun x₂ ↦ cmf2HopfNormalFormG p b 0 x₂)) 0)
    (deriv (fun x₂ ↦ deriv (deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ x₂)) 0) 0)
    (deriv (deriv (deriv (fun x₂ ↦ cmf2HopfNormalFormG p b 0 x₂))) 0)

lemma cmf2HopfFirstLyapunov_def (p b : ℝ) :
    cmf2HopfFirstLyapunov p b =
      guckenheimerHolmesFirstLyapunov (1 / Real.sqrt (-p))
        0 0 0 0 0
        (deriv (deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ 0)) 0)
        (deriv (fun x₂ ↦ deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ x₂) 0) 0)
        (deriv (deriv (fun x₂ ↦ cmf2HopfNormalFormG p b 0 x₂)) 0)
        (deriv (fun x₂ ↦ deriv (deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ x₂)) 0) 0)
        (deriv (deriv (deriv (fun x₂ ↦ cmf2HopfNormalFormG p b 0 x₂))) 0) := by rfl

@[simp] lemma cmf2HopfFirstLyapunov_apply (p b : ℝ) :
    cmf2HopfFirstLyapunov p b =
      guckenheimerHolmesFirstLyapunov (1 / Real.sqrt (-p))
        0 0 0 0 0
        (deriv (deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ 0)) 0)
        (deriv (fun x₂ ↦ deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ x₂) 0) 0)
        (deriv (deriv (fun x₂ ↦ cmf2HopfNormalFormG p b 0 x₂)) 0)
        (deriv (fun x₂ ↦ deriv (deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ x₂)) 0) 0)
        (deriv (deriv (deriv (fun x₂ ↦ cmf2HopfNormalFormG p b 0 x₂))) 0) := by rfl

/-- Exact closed form of the first Lyapunov coefficient of Eq. (17) at $q = 0$, $p < 0$:
`cmf2HopfFirstLyapunov p b = (1 / 3 - b) / (2 * (-p))`. Thus $b < 1 / 3$ gives a positive
coefficient (subcritical Hopf, unstable focus) and $b > 1 / 3$ gives a negative coefficient
(supercritical Hopf, stable focus). -/
theorem cmf2HopfFirstLyapunov_eq {p : ℝ} (hp : p < 0) (b : ℝ) :
    cmf2HopfFirstLyapunov p b = (1 / 3 - b) / (2 * (-p)) := by
  have hs_pos : 0 < Real.sqrt (-p) := Real.sqrt_pos.mpr (neg_pos.mpr hp)
  have hg_xx : deriv (deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ 0)) 0 = 0 := by
    have h0 : (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ 0) = fun _ ↦ 0 := by
      ext x₁; rw [cmf2HopfNormalFormG_eq hp]; ring
    rw [h0]; simp
  have hg_x₁ : ∀ x₂ : ℝ, deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ x₂) =
      fun _ ↦ (2 / (-p)) * x₂ := by
    intro x₂; ext x₁
    have hd : HasDerivAt (fun t ↦ cmf2HopfNormalFormG p b t x₂) ((2 / (-p)) * x₂) x₁ := by
      have hfun : (fun t ↦ cmf2HopfNormalFormG p b t x₂) =
          fun t ↦ (2 / (-p) * x₂) * t - ((2 / 3 - 2 * b) / Real.sqrt (-p)) * x₂ ^ 2 := by
        ext t; rw [cmf2HopfNormalFormG_eq hp]; ring
      rw [hfun]
      exact (((hasDerivAt_id x₁).const_mul (2 / (-p) * x₂)).sub_const _).congr_deriv (by ring)
    exact hd.deriv
  have hg_xy : deriv (fun x₂ ↦ deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ x₂) 0) 0 =
      2 / (-p) := by
    have hfun : (fun x₂ ↦ deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ x₂) 0) =
        fun x₂ ↦ (2 / (-p)) * x₂ := by
      ext x₂; rw [hg_x₁ x₂]
    rw [hfun]
    exact (((hasDerivAt_id (0 : ℝ)).const_mul (2 / (-p))).congr_deriv (by ring)).deriv
  have hg_xxy :
      deriv (fun x₂ ↦ deriv (deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ x₂)) 0) 0 = 0 := by
    have hfun : (fun x₂ ↦ deriv (deriv (fun x₁ ↦ cmf2HopfNormalFormG p b x₁ x₂)) 0) =
        fun _ ↦ 0 := by
      ext x₂; rw [hg_x₁ x₂]; simp
    rw [hfun]; simp
  have hg_d2 : deriv (fun x₂ ↦ cmf2HopfNormalFormG p b 0 x₂) =
      fun x₂ ↦ (-2 * ((2 / 3 - 2 * b) / Real.sqrt (-p))) * x₂ := by
    ext x₂
    have hfun : (fun t ↦ cmf2HopfNormalFormG p b 0 t) =
        fun t ↦ -((2 / 3 - 2 * b) / Real.sqrt (-p)) * t ^ 2 := by
      ext t; rw [cmf2HopfNormalFormG_eq hp]; ring
    rw [hfun]
    have hd := ((hasDerivAt_id x₂).pow 2).const_mul (-((2 / 3 - 2 * b) / Real.sqrt (-p)))
    exact (hd.congr_deriv (by simp only [id_eq]; ring)).deriv
  have hg_yy : deriv (deriv (fun x₂ ↦ cmf2HopfNormalFormG p b 0 x₂)) 0 =
      -2 * ((2 / 3 - 2 * b) / Real.sqrt (-p)) := by
    rw [hg_d2]
    exact (((hasDerivAt_id (0 : ℝ)).const_mul
      (-2 * ((2 / 3 - 2 * b) / Real.sqrt (-p)))).congr_deriv (by ring)).deriv
  have hg_d22 : deriv (deriv (fun x₂ ↦ cmf2HopfNormalFormG p b 0 x₂)) =
      fun _ ↦ -2 * ((2 / 3 - 2 * b) / Real.sqrt (-p)) := by
    ext x₂; rw [hg_d2]
    exact (((hasDerivAt_id x₂).const_mul
      (-2 * ((2 / 3 - 2 * b) / Real.sqrt (-p)))).congr_deriv (by ring)).deriv
  have hg_yyy : deriv (deriv (deriv (fun x₂ ↦ cmf2HopfNormalFormG p b 0 x₂))) 0 = 0 := by
    rw [hg_d22]; simp
  rw [cmf2HopfFirstLyapunov, hg_xx, hg_xy, hg_yy, hg_xxy, hg_yyy, guckenheimerHolmesFirstLyapunov]
  field_simp [hp.ne, hs_pos.ne', (neg_pos.mpr hp).ne']
  ring

/-- For $p < 0$, the Hopf bifurcation is subcritical (`0 < cmf2HopfFirstLyapunov p b`, unstable
focus at the origin) iff $b < 1 / 3$. -/
theorem cmf2HopfFirstLyapunov_pos_iff {p b : ℝ} (hp : p < 0) :
    0 < cmf2HopfFirstLyapunov p b ↔ b < 1 / 3 := by
  rw [cmf2HopfFirstLyapunov_eq hp, div_pos_iff]
  have hpos : 0 < 2 * (-p) := by linarith
  exact ⟨by rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith, fun hb ↦ Or.inl ⟨by linarith, hpos⟩⟩

/-- For $p < 0$, the truncated center-manifold ODE is infinitely degenerate / conservative
(`cmf2HopfFirstLyapunov p b = 0`) iff $b = 1 / 3$. -/
theorem cmf2HopfFirstLyapunov_eq_zero_iff {p b : ℝ} (hp : p < 0) :
    cmf2HopfFirstLyapunov p b = 0 ↔ b = 1 / 3 := by
  have hne : 2 * (-p) ≠ 0 := by linarith
  rw [cmf2HopfFirstLyapunov_eq hp, div_eq_zero_iff, or_iff_left hne]
  constructor <;> intro h <;> linarith

/-- For $p < 0$, the Hopf bifurcation is supercritical (`cmf2HopfFirstLyapunov p b < 0`, stable
focus at the origin) iff $b > 1 / 3$. -/
theorem cmf2HopfFirstLyapunov_neg_iff {p b : ℝ} (hp : p < 0) :
    cmf2HopfFirstLyapunov p b < 0 ↔ 1 / 3 < b := by
  rw [cmf2HopfFirstLyapunov_eq hp, div_neg_iff]
  have hpos : 0 < 2 * (-p) := by linarith
  exact ⟨by rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith, fun hb ↦ Or.inr ⟨by linarith, hpos⟩⟩

/-- Hopf criticality trichotomy across $b = 1 / 3$ for $p < 0$: positive first Lyapunov
coefficient (subcritical, unstable focus) for $b < 1 / 3$, zero (conservative) for $b = 1 / 3$,
and negative (supercritical, stable focus) for $b > 1 / 3$. -/
theorem cmf2HopfFirstLyapunov_trichotomy {p : ℝ} (hp : p < 0) (b : ℝ) :
    (b < 1 / 3 → 0 < cmf2HopfFirstLyapunov p b) ∧
      (b = 1 / 3 → cmf2HopfFirstLyapunov p b = 0) ∧
      (1 / 3 < b → cmf2HopfFirstLyapunov p b < 0) :=
  ⟨(cmf2HopfFirstLyapunov_pos_iff hp).mpr,
    (cmf2HopfFirstLyapunov_eq_zero_iff hp).mpr,
    (cmf2HopfFirstLyapunov_neg_iff hp).mpr⟩

/-- Perturbed Lyapunov function $W_{p,b}(y, w)$ near $(0, 0)$ for the unrescaled truncated
center-manifold ODE at $q = 0$, $p < 0$, agreeing with $V(y, w / (-p))$ at $b = 1 / 3$ and
eliminating cubic and non-sign-definite quartic terms in $\frac{d}{dt} W_{p,b}$. -/
noncomputable def cmf2HopfLyapunovFn (p b y w : ℝ) : ℝ :=
  let c : ℝ := 2 / 3 - 2 * b
  cmf2ConservedV p y (w / (-p)) -
    (4 * c / (-p) ^ 2) * (y * w ^ 2 + (2 / 3) * (-p) * y ^ 3) -
    (c / (-p) ^ 3) * (7 * y * w ^ 3 + (-p) * y ^ 3 * w) -
    (2 * c ^ 2 / (-p) ^ 3) * w ^ 4

lemma cmf2HopfLyapunovFn_def (p b y w : ℝ) :
    cmf2HopfLyapunovFn p b y w =
      let c : ℝ := 2 / 3 - 2 * b
      cmf2ConservedV p y (w / (-p)) -
        (4 * c / (-p) ^ 2) * (y * w ^ 2 + (2 / 3) * (-p) * y ^ 3) -
        (c / (-p) ^ 3) * (7 * y * w ^ 3 + (-p) * y ^ 3 * w) -
        (2 * c ^ 2 / (-p) ^ 3) * w ^ 4 := by rfl

@[simp] lemma cmf2HopfLyapunovFn_apply (p b y w : ℝ) :
    cmf2HopfLyapunovFn p b y w =
      cmf2ConservedV p y (w / (-p)) -
        (4 * (2 / 3 - 2 * b) / (-p) ^ 2) * (y * w ^ 2 + (2 / 3) * (-p) * y ^ 3) -
        ((2 / 3 - 2 * b) / (-p) ^ 3) * (7 * y * w ^ 3 + (-p) * y ^ 3 * w) -
        (2 * (2 / 3 - 2 * b) ^ 2 / (-p) ^ 3) * w ^ 4 := by rfl

/-- Value of `cmf2HopfLyapunovFn` at the origin `(0, 0)` equals `cmf2ConservedV p 0 0`. -/
theorem cmf2HopfLyapunovFn_zero_zero (p b : ℝ) :
    cmf2HopfLyapunovFn p b 0 0 = cmf2ConservedV p 0 0 := by
  simp [cmf2HopfLyapunovFn_apply]

/-- At the conservative threshold $b = 1 / 3$, `cmf2HopfLyapunovFn` reduces identically to
`cmf2ConservedV`. -/
theorem cmf2HopfLyapunovFn_at_third (p y w : ℝ) :
    cmf2HopfLyapunovFn p (1 / 3) y w = cmf2ConservedV p y (w / (-p)) := by
  simp only [cmf2HopfLyapunovFn_apply]
  ring

/-- Exact time derivative of `cmf2HopfLyapunovFn p b (y t) (w t)` along any trajectory
satisfying the truncated center-manifold ODE at $q = 0$ and time $t$ when $p < 0$ and
$w(t) < -p / 2$, factoring directly through `cmf2HopfFirstLyapunov p b`. -/
theorem hasDerivAt_cmf2HopfLyapunovFn_of_sol {p b : ℝ} (hp : p < 0) {y w : ℝ → ℝ}
    {t : ℝ} (hy : HasDerivAt y (w t) t) (hdw : HasDerivAt w (cmf2Accel p 0 b (y t) (w t)) t)
    (hw : w t < -p / 2) :
    HasDerivAt (fun s ↦ cmf2HopfLyapunovFn p b (y s) (w s))
      ((4 * cmf2HopfFirstLyapunov p b / (-p) ^ 2) *
        ((w t ^ 2 + (-p) * y t ^ 2) ^ 2 + 16 * w t ^ 5 / (-p - 2 * w t) -
          42 * y t ^ 2 * w t ^ 3 - 2 * (-p) * y t ^ 4 * w t -
          (2 / 3 - 2 * b) * (-p) * y t ^ 3 * w t ^ 2 -
          37 * (2 / 3 - 2 * b) * y t * w t ^ 4 - 8 * (2 / 3 - 2 * b) ^ 2 * w t ^ 5)) t := by
  let c : ℝ := 2 / 3 - 2 * b
  let yt := y t
  let wt := w t
  have hdV := hasDerivAt_cmf2ConservedV_along_sol hp hy hdw hw
  have hd1 : HasDerivAt (fun s ↦ (4 * c / (-p) ^ 2) * (y s * w s ^ 2 + 2 / 3 * (-p) * y s ^ 3))
      ((4 * c / (-p) ^ 2) *
        ((wt * wt ^ 2 + yt * (2 * wt * cmf2Accel p 0 b yt wt)) +
          2 / 3 * (-p) * (3 * yt ^ 2 * wt))) t := by
    have h1 := ((hy.mul (hdw.pow 2)).add ((hy.pow 3).const_mul (2 / 3 * (-p)))).const_mul
      (4 * c / (-p) ^ 2)
    exact h1.congr_deriv (by dsimp [yt, wt]; ring)
  have hd2 : HasDerivAt (fun s ↦ (c / (-p) ^ 3) * (7 * y s * w s ^ 3 + (-p) * y s ^ 3 * w s))
      ((c / (-p) ^ 3) *
        ((7 * wt * wt ^ 3 + 7 * yt * (3 * wt ^ 2 * cmf2Accel p 0 b yt wt)) +
          ((-p) * (3 * yt ^ 2 * wt) * wt + (-p) * yt ^ 3 * cmf2Accel p 0 b yt wt))) t := by
    have h2 := ((((hy.const_mul 7).mul (hdw.pow 3)).add
      (((hy.pow 3).const_mul (-p)).mul hdw))).const_mul (c / (-p) ^ 3)
    exact h2
  have hd3 : HasDerivAt (fun s ↦ (2 * c ^ 2 / (-p) ^ 3) * w s ^ 4)
      ((2 * c ^ 2 / (-p) ^ 3) * (4 * wt ^ 3 * cmf2Accel p 0 b yt wt)) t := by
    have h3 := (hdw.pow 4).const_mul (2 * c ^ 2 / (-p) ^ 3)
    exact h3
  have htot := ((hdV.sub hd1).sub hd2).sub hd3
  have hfun : (((fun s ↦ cmf2ConservedV p (y s) (w s / (-p))) -
      (fun s ↦ (4 * c / (-p) ^ 2) * (y s * w s ^ 2 + 2 / 3 * (-p) * y s ^ 3))) -
      (fun s ↦ (c / (-p) ^ 3) * (7 * y s * w s ^ 3 + (-p) * y s ^ 3 * w s))) -
      (fun s ↦ (2 * c ^ 2 / (-p) ^ 3) * w s ^ 4) =
      fun s ↦ cmf2HopfLyapunovFn p b (y s) (w s) := by
    ext s; rfl
  rw [hfun] at htot
  refine htot.congr_deriv ?_
  rw [cmf2HopfFirstLyapunov_eq hp]
  have hp_ne : p ≠ 0 := hp.ne
  have hnp_ne : -p ≠ 0 := neg_ne_zero.mpr hp_ne
  have hden : -p - 2 * w t ≠ 0 := by linarith
  have hden2 : -(w t * 2) - p ≠ 0 := by linarith
  simp only [cmf2Accel_apply, c, yt, wt]
  field_simp [hp_ne, hnp_ne, hden, hden2]
  have hinv : (-(w t * 2) - p) * (-(w t * 2) - p)⁻¹ = 1 := mul_inv_cancel₀ hden2
  linear_combination (144 * w t ^ 3 * (p - 2 * w t) * (1 - 3 * b)) * hinv

private lemma neg_log_one_sub_sub_ge_sq_div_three {u : ℝ} (hu : |u| ≤ 1 / 2) :
    u ^ 2 / 3 ≤ -Real.log (1 - u) - u := by
  let ϕ : ℝ → ℝ := fun x ↦ -Real.log (1 - x) - x - x ^ 2 / 3
  have hd : ∀ x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      HasDerivAt ϕ (x * (1 + 2 * x) / (3 * (1 - x))) x := by
    intro x hx
    have h1x : 1 - x ≠ 0 := by linarith [hx.2]
    have hlog := (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log h1x).neg
    have hlin := (hlog.sub (hasDerivAt_id x)).sub (((hasDerivAt_id x).pow 2).div_const 3)
    refine hlin.congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]
    field_simp [h1x]
    ring
  have hcont : ContinuousOn ϕ (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  rcases le_total u 0 with hle | hge
  · have hanti : AntitoneOn ϕ (Set.Icc (-(1 / 2 : ℝ)) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (hcont.mono (Set.Icc_subset_Icc_right (by norm_num : (0 : ℝ) ≤ 1 / 2)))
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Icc] at hx
        exact (hd x ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        rw [(hd x ⟨hx.1.le, hx.2.le.trans (by norm_num)⟩).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hx.2.le (by linarith [hx.1])) (by linarith [hx.2])
    have h0 := hanti ⟨(abs_le.mp hu).1, hle⟩ ⟨by norm_num, le_rfl⟩ hle
    dsimp [ϕ] at h0
    simp only [sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at h0
    linarith
  · have hmono : MonotoneOn ϕ (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (hcont.mono (Set.Icc_subset_Icc_left (by norm_num : -(1 / 2 : ℝ) ≤ 0)))
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Icc] at hx
        exact (hd x ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hx.1.le,
          hx.2.le⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        rw [(hd x ⟨(by norm_num : -(1 / 2 : ℝ) ≤ 0).trans hx.1.le, hx.2.le⟩).deriv]
        exact div_nonneg (mul_nonneg hx.1.le (by linarith [hx.1])) (by linarith [hx.2])
    have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hge, (abs_le.mp hu).2⟩ hge
    dsimp [ϕ] at h0
    simp only [sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div] at h0
    linarith

private lemma hopf_cubic_quartic_poly_bound {P S c R y w : ℝ} (hP : 0 < P) (hS : 0 < S)
    (hR : 0 < R) (hR_lt_1 : R < 1) (hy : |y| ≤ R / S) (hw : |w| ≤ R) :
    |(4 * c / P ^ 2) * (y * w ^ 2 + 2 / 3 * P * y ^ 3) +
        (c / P ^ 3) * (7 * y * w ^ 3 + P * y ^ 3 * w) + (2 * c ^ 2 / P ^ 3) * w ^ 4| ≤
      ((4 * |c| / P ^ 2) * (1 / S + 2 / 3 * P / S ^ 3) +
        (|c| / P ^ 3) * (7 / S + P / S ^ 3) + 2 * c ^ 2 / P ^ 3) * R ^ 3 := by
  have hR3 : R ^ 4 ≤ R ^ 3 := by
    have hmul : R ^ 3 * R ≤ R ^ 3 * 1 := mul_le_mul_of_nonneg_left hR_lt_1.le (pow_nonneg hR.le 3)
    linarith [show R ^ 3 * R = R ^ 4 by ring]
  have hyw2 : |y * w ^ 2| ≤ (1 / S) * R ^ 3 := by
    rw [abs_mul, abs_pow]
    calc |y| * |w| ^ 2 ≤ (R / S) * R ^ 2 :=
          mul_le_mul hy (pow_le_pow_left₀ (abs_nonneg w) hw 2) (by positivity) (by positivity)
      _ = (1 / S) * R ^ 3 := by ring
  have hy3 : |y ^ 3| ≤ (1 / S ^ 3) * R ^ 3 := by
    rw [abs_pow]
    calc |y| ^ 3 ≤ (R / S) ^ 3 := pow_le_pow_left₀ (abs_nonneg y) hy 3
      _ = (1 / S ^ 3) * R ^ 3 := by ring
  have hyw3 : |y * w ^ 3| ≤ (1 / S) * R ^ 3 := by
    rw [abs_mul, abs_pow]
    calc |y| * |w| ^ 3 ≤ (R / S) * R ^ 3 :=
          mul_le_mul hy (pow_le_pow_left₀ (abs_nonneg w) hw 3) (by positivity) (by positivity)
      _ = (1 / S) * R ^ 4 := by ring
      _ ≤ (1 / S) * R ^ 3 := mul_le_mul_of_nonneg_left hR3 (by positivity)
  have hy3w : |y ^ 3 * w| ≤ (1 / S ^ 3) * R ^ 3 := by
    rw [abs_mul, abs_pow]
    calc |y| ^ 3 * |w| ≤ (R / S) ^ 3 * R :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg y) hy 3) hw (abs_nonneg w) (by positivity)
      _ = (1 / S ^ 3) * R ^ 4 := by ring
      _ ≤ (1 / S ^ 3) * R ^ 3 := mul_le_mul_of_nonneg_left hR3 (by positivity)
  have hw4 : |w ^ 4| ≤ R ^ 3 := by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg w) hw 4).trans hR3
  have hterm1 : |(4 * c / P ^ 2) * (y * w ^ 2 + 2 / 3 * P * y ^ 3)| ≤
      (4 * |c| / P ^ 2) * (1 / S + 2 / 3 * P / S ^ 3) * R ^ 3 := by
    rw [abs_mul]
    have hcoeff : |4 * c / P ^ 2| = 4 * |c| / P ^ 2 := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hP]
    have h23 : |2 / 3 * P * y ^ 3| = (2 / 3 * P) * |y ^ 3| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / 3 * P)]
    have hsum : |y * w ^ 2 + 2 / 3 * P * y ^ 3| ≤ (1 / S + 2 / 3 * P / S ^ 3) * R ^ 3 := by
      calc |y * w ^ 2 + 2 / 3 * P * y ^ 3| ≤ |y * w ^ 2| + |2 / 3 * P * y ^ 3| := abs_add_le _ _
        _ = |y * w ^ 2| + (2 / 3 * P) * |y ^ 3| := by rw [h23]
        _ ≤ (1 / S) * R ^ 3 + (2 / 3 * P) * ((1 / S ^ 3) * R ^ 3) := by gcongr
        _ = (1 / S + 2 / 3 * P / S ^ 3) * R ^ 3 := by ring
    rw [hcoeff]
    calc (4 * |c| / P ^ 2) * |y * w ^ 2 + 2 / 3 * P * y ^ 3|
        ≤ (4 * |c| / P ^ 2) * ((1 / S + 2 / 3 * P / S ^ 3) * R ^ 3) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (4 * |c| / P ^ 2) * (1 / S + 2 / 3 * P / S ^ 3) * R ^ 3 := by ring
  have hterm2 : |(c / P ^ 3) * (7 * y * w ^ 3 + P * y ^ 3 * w)| ≤
      (|c| / P ^ 3) * (7 / S + P / S ^ 3) * R ^ 3 := by
    rw [abs_mul]
    have hcoeff : |c / P ^ 3| = |c| / P ^ 3 := by
      rw [abs_div, abs_pow, abs_of_pos hP]
    have hp1 : |7 * y * w ^ 3| = 7 * |y * w ^ 3| := by
      rw [show 7 * y * w ^ 3 = 7 * (y * w ^ 3) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 7)]
    have hp2 : |P * y ^ 3 * w| = P * |y ^ 3 * w| := by
      rw [show P * y ^ 3 * w = P * (y ^ 3 * w) by ring, abs_mul, abs_of_pos hP]
    have hsum : |7 * y * w ^ 3 + P * y ^ 3 * w| ≤ (7 / S + P / S ^ 3) * R ^ 3 := by
      calc |7 * y * w ^ 3 + P * y ^ 3 * w|
          ≤ |7 * y * w ^ 3| + |P * y ^ 3 * w| := abs_add_le _ _
        _ = 7 * |y * w ^ 3| + P * |y ^ 3 * w| := by rw [hp1, hp2]
        _ ≤ 7 * ((1 / S) * R ^ 3) + P * ((1 / S ^ 3) * R ^ 3) := by gcongr
        _ = (7 / S + P / S ^ 3) * R ^ 3 := by ring
    rw [hcoeff]
    calc (|c| / P ^ 3) * |7 * y * w ^ 3 + P * y ^ 3 * w|
        ≤ (|c| / P ^ 3) * ((7 / S + P / S ^ 3) * R ^ 3) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (|c| / P ^ 3) * (7 / S + P / S ^ 3) * R ^ 3 := by ring
  have hterm3 : |(2 * c ^ 2 / P ^ 3) * w ^ 4| ≤ (2 * c ^ 2 / P ^ 3) * R ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * c ^ 2 / P ^ 3)]
    exact mul_le_mul_of_nonneg_left hw4 (by positivity)
  have hadd : |(4 * c / P ^ 2) * (y * w ^ 2 + 2 / 3 * P * y ^ 3) +
        (c / P ^ 3) * (7 * y * w ^ 3 + P * y ^ 3 * w) + (2 * c ^ 2 / P ^ 3) * w ^ 4| ≤
      |(4 * c / P ^ 2) * (y * w ^ 2 + 2 / 3 * P * y ^ 3)| +
        |(c / P ^ 3) * (7 * y * w ^ 3 + P * y ^ 3 * w)| + |(2 * c ^ 2 / P ^ 3) * w ^ 4| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc |(4 * c / P ^ 2) * (y * w ^ 2 + 2 / 3 * P * y ^ 3) +
        (c / P ^ 3) * (7 * y * w ^ 3 + P * y ^ 3 * w) + (2 * c ^ 2 / P ^ 3) * w ^ 4|
      ≤ |(4 * c / P ^ 2) * (y * w ^ 2 + 2 / 3 * P * y ^ 3)| +
          |(c / P ^ 3) * (7 * y * w ^ 3 + P * y ^ 3 * w)| + |(2 * c ^ 2 / P ^ 3) * w ^ 4| := hadd
    _ ≤ (4 * |c| / P ^ 2) * (1 / S + 2 / 3 * P / S ^ 3) * R ^ 3 +
          (|c| / P ^ 3) * (7 / S + P / S ^ 3) * R ^ 3 + (2 * c ^ 2 / P ^ 3) * R ^ 3 :=
        add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = ((4 * |c| / P ^ 2) * (1 / S + 2 / 3 * P / S ^ 3) +
          (|c| / P ^ 3) * (7 / S + P / S ^ 3) + 2 * c ^ 2 / P ^ 3) * R ^ 3 := by ring

/-- Strict local minimum of `cmf2HopfLyapunovFn p b` at the Hopf equilibrium `(0, 0)` for any
$p < 0$ and $b \in \mathbb{R}$. -/
theorem cmf2HopfLyapunovFn_strict_local_min {p : ℝ} (hp : p < 0) (b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y w : ℝ, w ^ 2 + (-p) * y ^ 2 < δ ^ 2 → y ≠ 0 ∨ w ≠ 0 →
      cmf2HopfLyapunovFn p b 0 0 < cmf2HopfLyapunovFn p b y w := by
  let P : ℝ := -p
  have hP : 0 < P := neg_pos.mpr hp
  let S : ℝ := Real.sqrt P
  have hS : 0 < S := Real.sqrt_pos.mpr hP
  have hS_sq : S ^ 2 = P := Real.sq_sqrt hP.le
  let c : ℝ := 2 / 3 - 2 * b
  let K : ℝ := (4 * |c| / P ^ 2) * (1 / S + 2 / 3 * P / S ^ 3) +
    (|c| / P ^ 3) * (7 / S + P / S ^ 3) + 2 * c ^ 2 / P ^ 3
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  let δ : ℝ := min (min (P / 4) 1) (2 / (3 * P ^ 2 * (K + 1)))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun y w hR hne ↦ ?_⟩
  let R : ℝ := Real.sqrt (w ^ 2 + P * y ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by
    rcases hne with hy | hw
    · nlinarith [sq_nonneg w, sq_pos_of_ne_zero hy]
    · nlinarith [sq_nonneg y, sq_pos_of_ne_zero hw])
  have hR_sq : R ^ 2 = w ^ 2 + P * y ^ 2 := Real.sq_sqrt (by positivity)
  have hR_lt_δ : R < δ := by rw [Real.sqrt_lt' hδ]; exact hR
  have hR_lt_1 : R < 1 := hR_lt_δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hw_le_R : |w| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  have hy_le_R : |y| ≤ R / S := by
    rw [le_div_iff₀ hS, ← abs_of_pos hS, ← abs_mul, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, hS_sq]; nlinarith [sq_nonneg w])
  have hw_quarter : |w| ≤ P / 4 :=
    hw_le_R.trans (hR_lt_δ.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hu_le : |2 * w / P| ≤ 1 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos hP, div_le_iff₀ hP]
    linarith
  have hV_lb : 4 / (3 * P ^ 2) * R ^ 2 ≤
      cmf2ConservedV p y (w / P) - cmf2ConservedV p 0 0 := by
    have hlog_split : Real.log (p * (w / P) - p / 2) =
        Real.log (P / 2) + Real.log (1 - 2 * w / P) := by
      have h1 : p * (w / P) - p / 2 = (P / 2) * (1 - 2 * w / P) := by
        dsimp [P]; field_simp [hp.ne, hP.ne']; ring
      rw [h1, Real.log_mul (by linarith) (by linarith [(abs_le.mp hu_le).2])]
    have hdiff : cmf2ConservedV p y (w / P) - cmf2ConservedV p 0 0 =
        (-Real.log (1 - 2 * w / P) - 2 * w / P) + 2 * y ^ 2 / P := by
      rw [cmf2ConservedV_zero_zero hp, cmf2ConservedV_apply, hlog_split]
      dsimp [P]; field_simp [hp.ne, hP.ne']; ring
    have hlog_bd := neg_log_one_sub_sub_ge_sq_div_three hu_le
    have hsq1 : (2 * w / P) ^ 2 / 3 = 4 * w ^ 2 / (3 * P ^ 2) := by ring
    have hsq2 : 4 * P * y ^ 2 / (3 * P ^ 2) ≤ 2 * y ^ 2 / P := by
      rw [div_le_div_iff₀ (by positivity) hP]; nlinarith [sq_nonneg y]
    have hdist : 4 / (3 * P ^ 2) * (w ^ 2 + P * y ^ 2) =
        4 * w ^ 2 / (3 * P ^ 2) + 4 * P * y ^ 2 / (3 * P ^ 2) := by ring
    rw [hdiff, hR_sq, hdist]
    linarith
  have hpoly_ub :
      |cmf2HopfLyapunovFn p b y w - cmf2ConservedV p y (w / P)| ≤ K * R ^ 3 := by
    have hdiff_p : cmf2HopfLyapunovFn p b y w - cmf2ConservedV p y (w / P) =
        -((4 * c / P ^ 2) * (y * w ^ 2 + 2 / 3 * P * y ^ 3) +
          (c / P ^ 3) * (7 * y * w ^ 3 + P * y ^ 3 * w) + (2 * c ^ 2 / P ^ 3) * w ^ 4) := by
      simp only [cmf2HopfLyapunovFn, c, P]; ring
    rw [hdiff_p, abs_neg]
    exact hopf_cubic_quartic_poly_bound hP hS hR_pos hR_lt_1 hy_le_R hw_le_R
  have hKR : K * R < 2 / (3 * P ^ 2) := by
    have hlt : R < 2 / (3 * P ^ 2 * (K + 1)) := hR_lt_δ.trans_le (min_le_right _ _)
    have hpos : 0 < 3 * P ^ 2 * (K + 1) := by positivity
    rw [lt_div_iff₀ hpos] at hlt
    have hmul : (K + 1) * R < 2 / (3 * P ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    nlinarith [hR_pos]
  have h00 : cmf2HopfLyapunovFn p b 0 0 = cmf2ConservedV p 0 0 :=
    cmf2HopfLyapunovFn_zero_zero p b
  have h24 : 2 / (3 * P ^ 2) < 4 / (3 * P ^ 2) :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hsub_pos : 0 < (4 / (3 * P ^ 2) - K * R) * R ^ 2 :=
    mul_pos (by linarith) (sq_pos_of_ne_zero hR_pos.ne')
  have hW_lb : (4 / (3 * P ^ 2) - K * R) * R ^ 2 ≤
      cmf2HopfLyapunovFn p b y w - cmf2HopfLyapunovFn p b 0 0 := by
    have h1 := (abs_le.mp hpoly_ub).1
    have hpow : K * R ^ 3 = (K * R) * R ^ 2 := by ring
    rw [h00]
    linarith [hV_lb]
  linarith

private lemma hopf_deriv_rem_bound {P S c R y w : ℝ} (hP : 0 < P) (hS : 0 < S)
    (hden_ge : P / 2 ≤ P - 2 * w) (hy : |y| ≤ R / S) (hw : |w| ≤ R) :
    |16 * w ^ 5 / (P - 2 * w) - 42 * y ^ 2 * w ^ 3 - 2 * P * y ^ 4 * w -
        c * P * y ^ 3 * w ^ 2 - 37 * c * y * w ^ 4 - 8 * c ^ 2 * w ^ 5| ≤
      (32 / P + 42 / S ^ 2 + 2 * P / S ^ 4 + |c| * P / S ^ 3 + 37 * |c| / S + 8 * c ^ 2) *
        R ^ 5 := by
  have hR_nonneg : 0 ≤ R := (abs_nonneg w).trans hw
  have hw5 : |w ^ 5| ≤ R ^ 5 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hw 5
  have hq1 : |16 * w ^ 5 / (P - 2 * w)| ≤ (32 / P) * R ^ 5 := by
    rw [abs_div, abs_mul, show |(16 : ℝ)| = 16 by norm_num,
      abs_of_pos (by linarith : 0 < P - 2 * w)]
    calc 16 * |w ^ 5| / (P - 2 * w) ≤ 16 * R ^ 5 / (P / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hw5 (by norm_num))
            (by linarith) hden_ge
      _ = (32 / P) * R ^ 5 := by ring
  have hy2w3 : |y ^ 2 * w ^ 3| ≤ (1 / S ^ 2) * R ^ 5 := by
    rw [abs_mul, abs_pow, abs_pow]
    calc |y| ^ 2 * |w| ^ 3 ≤ (R / S) ^ 2 * R ^ 3 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy 2)
            (pow_le_pow_left₀ (abs_nonneg _) hw 3) (by positivity) (by positivity)
      _ = (1 / S ^ 2) * R ^ 5 := by ring
  have hy4w : |y ^ 4 * w| ≤ (1 / S ^ 4) * R ^ 5 := by
    rw [abs_mul, abs_pow]
    calc |y| ^ 4 * |w| ≤ (R / S) ^ 4 * R :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy 4) hw (abs_nonneg _) (by positivity)
      _ = (1 / S ^ 4) * R ^ 5 := by ring
  have hy3w2 : |y ^ 3 * w ^ 2| ≤ (1 / S ^ 3) * R ^ 5 := by
    rw [abs_mul, abs_pow, abs_pow]
    calc |y| ^ 3 * |w| ^ 2 ≤ (R / S) ^ 3 * R ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy 3)
            (pow_le_pow_left₀ (abs_nonneg _) hw 2) (by positivity) (by positivity)
      _ = (1 / S ^ 3) * R ^ 5 := by ring
  have hyw4 : |y * w ^ 4| ≤ (1 / S) * R ^ 5 := by
    rw [abs_mul, abs_pow]
    calc |y| * |w| ^ 4 ≤ (R / S) * R ^ 4 :=
          mul_le_mul hy (pow_le_pow_left₀ (abs_nonneg _) hw 4) (by positivity) (by positivity)
      _ = (1 / S) * R ^ 5 := by ring
  have ht2 : |42 * y ^ 2 * w ^ 3| ≤ 42 * ((1 / S ^ 2) * R ^ 5) := by
    rw [show 42 * y ^ 2 * w ^ 3 = 42 * (y ^ 2 * w ^ 3) by ring, abs_mul,
      show |(42 : ℝ)| = 42 by norm_num]
    gcongr
  have ht3 : |2 * P * y ^ 4 * w| ≤ 2 * P * ((1 / S ^ 4) * R ^ 5) := by
    rw [show 2 * P * y ^ 4 * w = (2 * P) * (y ^ 4 * w) by ring, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * P)]
    gcongr
  have ht4 : |c * P * y ^ 3 * w ^ 2| ≤ |c| * P * ((1 / S ^ 3) * R ^ 5) := by
    rw [show c * P * y ^ 3 * w ^ 2 = (c * P) * (y ^ 3 * w ^ 2) by ring, abs_mul, abs_mul,
      abs_of_pos hP]
    gcongr
  have ht5 : |37 * c * y * w ^ 4| ≤ 37 * |c| * ((1 / S) * R ^ 5) := by
    rw [show 37 * c * y * w ^ 4 = (37 * c) * (y * w ^ 4) by ring, abs_mul, abs_mul,
      show |(37 : ℝ)| = 37 by norm_num]
    gcongr
  have ht6 : |8 * c ^ 2 * w ^ 5| ≤ 8 * c ^ 2 * R ^ 5 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * c ^ 2)]
    gcongr
  let t1 := 16 * w ^ 5 / (P - 2 * w)
  let t2 := 42 * y ^ 2 * w ^ 3
  let t3 := 2 * P * y ^ 4 * w
  let t4 := c * P * y ^ 3 * w ^ 2
  let t5 := 37 * c * y * w ^ 4
  let t6 := 8 * c ^ 2 * w ^ 5
  have hsub : |t1 - t2 - t3 - t4 - t5 - t6| ≤
      |t1| + |t2| + |t3| + |t4| + |t5| + |t6| := by
    have h1 := abs_sub (t1 - t2 - t3 - t4 - t5) t6
    have h2 := abs_sub (t1 - t2 - t3 - t4) t5
    have h3 := abs_sub (t1 - t2 - t3) t4
    have h4 := abs_sub (t1 - t2) t3
    have h5 := abs_sub t1 t2
    linarith
  calc |t1 - t2 - t3 - t4 - t5 - t6|
      ≤ |t1| + |t2| + |t3| + |t4| + |t5| + |t6| := hsub
    _ ≤ (32 / P) * R ^ 5 + 42 * ((1 / S ^ 2) * R ^ 5) +
          2 * P * ((1 / S ^ 4) * R ^ 5) + |c| * P * ((1 / S ^ 3) * R ^ 5) +
          37 * |c| * ((1 / S) * R ^ 5) + 8 * c ^ 2 * R ^ 5 := by linarith
    _ = (32 / P + 42 / S ^ 2 + 2 * P / S ^ 4 + |c| * P / S ^ 3 + 37 * |c| / S + 8 * c ^ 2) *
          R ^ 5 := by ring

/-- Near the Hopf equilibrium $(0, 0)$ ($q = 0$, $p < 0$), the time derivative of
`cmf2HopfLyapunovFn` along any nontrivial trajectory satisfying the truncated center-manifold ODE
at time $t$ has the exact sign of `cmf2HopfFirstLyapunov p b`: strictly positive for $b < 1 / 3$
(subcritical Hopf), zero for $b = 1 / 3$ (conservative center), and strictly negative for
$b > 1 / 3$ (supercritical Hopf). -/
theorem cmf2HopfLyapunovFn_deriv_sign_near_zero {p : ℝ} (hp : p < 0) (b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {y w : ℝ → ℝ} {t : ℝ},
      HasDerivAt y (w t) t → HasDerivAt w (cmf2Accel p 0 b (y t) (w t)) t →
      w t ^ 2 + (-p) * y t ^ 2 < δ ^ 2 → y t ≠ 0 ∨ w t ≠ 0 →
      ∃ dW : ℝ, HasDerivAt (fun s ↦ cmf2HopfLyapunovFn p b (y s) (w s)) dW t ∧
        (0 < cmf2HopfFirstLyapunov p b → 0 < dW) ∧
        (cmf2HopfFirstLyapunov p b = 0 → dW = 0) ∧
        (cmf2HopfFirstLyapunov p b < 0 → dW < 0) := by
  let P : ℝ := -p
  have hP : 0 < P := neg_pos.mpr hp
  let S : ℝ := Real.sqrt P
  have hS : 0 < S := Real.sqrt_pos.mpr hP
  have hS_sq : S ^ 2 = P := Real.sq_sqrt hP.le
  let c : ℝ := 2 / 3 - 2 * b
  let M : ℝ := 32 / P + 42 / S ^ 2 + 2 * P / S ^ 4 + |c| * P / S ^ 3 + 37 * |c| / S + 8 * c ^ 2
  let δ : ℝ := min (P / 4) (1 / (2 * (M + 1)))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun {y w t} hy hdw hR hne ↦ ?_⟩
  let R : ℝ := Real.sqrt (w t ^ 2 + P * y t ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by
    rcases hne with hy0 | hw0
    · nlinarith [sq_nonneg (w t), sq_pos_of_ne_zero hy0]
    · nlinarith [sq_nonneg (y t), sq_pos_of_ne_zero hw0])
  have hR_sq : R ^ 2 = w t ^ 2 + P * y t ^ 2 := Real.sq_sqrt (by positivity)
  have hR_lt_δ : R < δ := by rw [Real.sqrt_lt' hδ]; exact hR
  have hw_le_R : |w t| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y t)])
  have hy_le_R : |y t| ≤ R / S := by
    rw [le_div_iff₀ hS, ← abs_of_pos hS, ← abs_mul, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by rw [mul_pow, hS_sq]; nlinarith [sq_nonneg (w t)])
  have hw_quarter : |w t| ≤ P / 4 := hw_le_R.trans (hR_lt_δ.le.trans (min_le_left _ _))
  have hw_lt : w t < P / 2 := lt_of_le_of_lt ((le_abs_self (w t)).trans hw_quarter) (by linarith)
  have hden_ge : P / 2 ≤ P - 2 * w t := by linarith [(abs_le.mp hw_quarter).2]
  refine ⟨_, hasDerivAt_cmf2HopfLyapunovFn_of_sol hp hy hdw hw_lt, ?_⟩
  let rem : ℝ := 16 * w t ^ 5 / (-p - 2 * w t) - 42 * y t ^ 2 * w t ^ 3 -
    2 * (-p) * y t ^ 4 * w t - c * (-p) * y t ^ 3 * w t ^ 2 -
    37 * c * y t * w t ^ 4 - 8 * c ^ 2 * w t ^ 5
  have hrem_bd : |rem| ≤ M * R ^ 5 := by
    simpa only [rem, M, P] using hopf_deriv_rem_bound hP hS hden_ge hy_le_R hw_le_R
  have hMR : M * R < 1 / 2 := by
    have hlt : R < 1 / (2 * (M + 1)) := hR_lt_δ.trans_le (min_le_right _ _)
    have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
    rw [lt_div_iff₀ (by positivity)] at hlt
    nlinarith [hR_pos]
  have hbr_pos : 0 < (w t ^ 2 + (-p) * y t ^ 2) ^ 2 + rem := by
    have hsq4 : (w t ^ 2 + (-p) * y t ^ 2) ^ 2 = R ^ 4 := by
      dsimp [P] at hR_sq; rw [← hR_sq]; ring
    have h1 := (abs_le.mp hrem_bd).1
    have h2 : R ^ 5 = R * R ^ 4 := by ring
    rw [hsq4]
    nlinarith [pow_pos hR_pos 4]
  have hbr_eq : (w t ^ 2 + (-p) * y t ^ 2) ^ 2 + 16 * w t ^ 5 / (-p - 2 * w t) -
      42 * y t ^ 2 * w t ^ 3 - 2 * (-p) * y t ^ 4 * w t -
      (2 / 3 - 2 * b) * (-p) * y t ^ 3 * w t ^ 2 -
      37 * (2 / 3 - 2 * b) * y t * w t ^ 4 - 8 * (2 / 3 - 2 * b) ^ 2 * w t ^ 5 =
      (w t ^ 2 + (-p) * y t ^ 2) ^ 2 + rem := by
    dsimp [rem, c]; ring
  have hfac_eq : 4 * cmf2HopfFirstLyapunov p b / (-p) ^ 2 =
      (4 / (-p) ^ 2) * cmf2HopfFirstLyapunov p b := by ring
  rw [hbr_eq, hfac_eq]
  have hfac : 0 < 4 / (-p) ^ 2 := by positivity
  refine ⟨fun hL ↦ mul_pos (mul_pos hfac hL) hbr_pos,
    fun hL ↦ by rw [hL]; ring,
    fun hL ↦ mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hfac hL) hbr_pos⟩

end ConservativePotentialAndHopf

end Papers.arxiv_2110_01850

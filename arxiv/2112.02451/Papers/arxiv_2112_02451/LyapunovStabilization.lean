module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horacio Leyva, B. Aguirre-Hernández, Jesús
   F. Espinoza, "Stabilization of affine systems with polytopic control value sets",
   arXiv:2112.02451 (arXiv:2112.02451v2), https://arxiv.org/abs/2112.02451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Optimization.FeedbackLinearization.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Control-Affine Lyapunov Stabilization Foundations

Formalization under standard Lean axioms of the control-Lyapunov stabilization foundations from
`arXiv:2112.02451v2` (Sections 1 and 2.2):

1. **Control-affine vector fields, drift-scaled systems, and Lie derivatives**:
   `affineSystemField` ($\dot{x} = f(x) + \sum_{i=1}^m u_i g_i(x)$), `scaledAffineSystemField`
   ($\dot{x} = M^{-1} f(x) + \sum_{i=1}^m w_i g_i(x)$), `driftLieDeriv` ($a(x) := L_f V(x)$), and
   `inputLieDeriv` ($\beta(x) := (L_{g_1} V(x), \dots, L_{g_m} V(x))$), together with exact Lie
   derivative expansion along arbitrary (not necessarily differentiable) state feedbacks, $C^0$
   regularity when $V$ is $C^1$, and vanishing at local minima (`V 0 = 0`, `∀ x, 0 ≤ V x`).
2. **Proper $C^1$ Lyapunov functions and Barbashin–Krasovskii global asymptotic stability**:
   `IsProperLyapunov`, sublevel compactness, the canonical Euclidean quadratic Lyapunov function
   `quadraticLyapunov` ($V(x) = \frac{1}{2}\|x\|^2$), global forward Cauchy–Peano trajectory
   existence, and `ODE.IsGloballyAsymptoticallyStableIn F Set.univ 0` for continuous autonomous
   vector fields with strict off-origin Lie derivative decrease
   (`globalAsymptoticallyStable_of_properLyapunov`).
3. **Control Lyapunov functions (CLF) and the small control property (SCP)**:
   `IsCLF`, compact infimum characterization (`isCLF_iff_sInf_lt_zero`), constraint-set
   monotonicity (`IsCLF.mono`), `HasSCP`, and gauge monotonicity (`HasSCP.mono_gauge`).

## Main declarations

* `Papers.arxiv_2112_02451.affineSystemField`,
  `Papers.arxiv_2112_02451.scaledAffineSystemField`,
  `Papers.arxiv_2112_02451.driftLieDeriv`,
  `Papers.arxiv_2112_02451.inputLieDeriv`,
  `Papers.arxiv_2112_02451.lieDeriv_affineSystemField`,
  `Papers.arxiv_2112_02451.lieDeriv_scaledAffineSystemField`.
* `Papers.arxiv_2112_02451.IsProperLyapunov`,
  `Papers.arxiv_2112_02451.quadraticLyapunov`,
  `Papers.arxiv_2112_02451.isProperLyapunov_quadraticLyapunov`,
  `Papers.arxiv_2112_02451.globalAsymptoticallyStable_of_properLyapunov`.
* `Papers.arxiv_2112_02451.IsCLF`,
  `Papers.arxiv_2112_02451.isCLF_iff_sInf_lt_zero`,
  `Papers.arxiv_2112_02451.HasSCP`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2112.02451v2`):

* `\label{equation:affine_system}` (lines 75–80) and `\label{equation:M_affine_system}`
  (lines 266–270): `affineSystemField`, `scaledAffineSystemField`, `driftLieDeriv`,
  `inputLieDeriv`, `lieDeriv_affineSystemField`, `lieDeriv_scaledAffineSystemField`.
* Section 2.2, `\label{equation:SCP_eq}` and `\label{equation:CLF}` (lines 160–184):
  `IsProperLyapunov`, `globalAsymptoticallyStable_of_properLyapunov`, `IsCLF`,
  `isCLF_iff_sInf_lt_zero`, `HasSCP`.

## Formalization Notes

None (see `Papers/arxiv_2112_02451/HyperboxFeedback.lean` and `README.md#formalization-notes`
for the asymmetric hyperbox radius note).
-/

@[expose] public section

open Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2112_02451

/-! ### 1. Control-Affine Vector Fields, Scaled Systems, and Lie Derivatives -/

section ControlAffine

/-- Control-affine state vector field $f(x) + \sum_{i=1}^m u_i g_i(x)$ on $\mathbb{R}^n$ driven by
control vector $u \in \mathbb{R}^m$. -/
noncomputable def affineSystemField {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  f x + ∑ i : Fin m, u i • G i x

/-- Definitional equality for `affineSystemField`. -/
theorem affineSystemField_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    affineSystemField f G u x = f x + ∑ i : Fin m, u i • G i x := rfl

@[simp, grind =]
theorem affineSystemField_apply {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    affineSystemField f G u x j = f x j + ∑ i : Fin m, u i * G i x j := by
  simp [affineSystemField_def]

/-- Evaluating `affineSystemField` at zero control recovers the drift vector field `f`. -/
@[simp]
theorem affineSystemField_zero_control {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    affineSystemField f G 0 x = f x := by
  ext j; simp

/-- Drift-scaled control-affine vector field $M^{-1} f(x) + \sum_{i=1}^m w_i g_i(x)$ on
$\mathbb{R}^n$. -/
noncomputable def scaledAffineSystemField {n m : ℕ} (M : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  M⁻¹ • f x + ∑ i : Fin m, w i • G i x

/-- Definitional equality for `scaledAffineSystemField`. -/
theorem scaledAffineSystemField_def {n m : ℕ} (M : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    scaledAffineSystemField M f G w x = M⁻¹ • f x + ∑ i : Fin m, w i • G i x := rfl

@[simp, grind =]
theorem scaledAffineSystemField_apply {n m : ℕ} (M : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    scaledAffineSystemField M f G w x j = M⁻¹ * f x j + ∑ i : Fin m, w i * G i x j := by
  simp [scaledAffineSystemField_def]

/-- `scaledAffineSystemField M f G` coincides with `affineSystemField` for the scaled drift
`fun x ↦ M⁻¹ • f x`. -/
theorem scaledAffineSystemField_eq_affineSystemField {n m : ℕ} (M : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    scaledAffineSystemField M f G w x = affineSystemField (fun y ↦ M⁻¹ • f y) G w x := rfl

@[simp]
theorem scaledAffineSystemField_zero_control {n m : ℕ} (M : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    scaledAffineSystemField M f G 0 x = M⁻¹ • f x := by
  ext j; simp

/-- Continuity of the closed-loop control-affine vector field `x ↦ affineSystemField f G (u x) x`
for continuous drift `f`, input fields `G i`, and feedback `u`. -/
theorem continuous_affineSystemField {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) (hG : ∀ i, Continuous (G i)) (hu : Continuous u) :
    Continuous (fun x ↦ affineSystemField f G (u x) x) := by
  change Continuous (fun x ↦ f x + ∑ i : Fin m, u x i • G i x)
  exact hf.add (continuous_finsetSum _ fun i _ ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).comp hu).smul (hG i))

/-- Continuity of the closed-loop scaled control-affine vector field
`x ↦ scaledAffineSystemField M f G (w x) x` for continuous `f`, `G i`, and `w`. -/
theorem continuous_scaledAffineSystemField {n m : ℕ} (M : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : Continuous f) (hG : ∀ i, Continuous (G i)) (hw : Continuous w) :
    Continuous (fun x ↦ scaledAffineSystemField M f G (w x) x) :=
  continuous_affineSystemField (Continuous.const_smul hf M⁻¹) hG hw

/-- Lie derivative $a(x) := L_f V(x)$ of a scalar candidate Lyapunov function $V$ along the drift
vector field $f$. -/
noncomputable def driftLieDeriv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Dynamics.lieDeriv f V x

/-- Definitional equality for `driftLieDeriv`. -/
@[grind =]
theorem driftLieDeriv_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    driftLieDeriv f V x = Dynamics.lieDeriv f V x := rfl

/-- Evaluation of `driftLieDeriv` via the Fréchet derivative `fderiv ℝ V x (f x)`. -/
theorem driftLieDeriv_eq_fderiv {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    driftLieDeriv f V x = fderiv ℝ V x (f x) := by
  rw [driftLieDeriv_def, Dynamics.lieDeriv_def]

/-- Vector of control-channel Lie derivatives $\beta(x) := (L_{g_1} V(x), \dots, L_{g_m} V(x))$ in
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def inputLieDeriv {n m : ℕ}
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm (fun i ↦ Dynamics.lieDeriv (G i) V x)

/-- Definitional equality for `inputLieDeriv`. -/
theorem inputLieDeriv_def {n m : ℕ}
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    inputLieDeriv G V x =
      (WithLp.equiv 2 (Fin m → ℝ)).symm (fun i ↦ Dynamics.lieDeriv (G i) V x) := rfl

@[simp, grind =]
theorem inputLieDeriv_apply {n m : ℕ}
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    inputLieDeriv G V x i = Dynamics.lieDeriv (G i) V x := rfl

/-- Lie derivative decomposition along a state-feedback control-affine vector field:
$L_{f + G u} V(x) = a(x) + \langle \beta(x), u(x) \rangle_{\mathbb{R}}$, requiring no
differentiability assumptions on the feedback $u$. -/
theorem lieDeriv_affineSystemField {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Dynamics.lieDeriv (fun y ↦ affineSystemField f G (u y) y) V x =
      driftLieDeriv f V x + ⟪inputLieDeriv G V x, u x⟫ := by
  rw [Dynamics.lieDeriv_def, affineSystemField_def, map_add, map_sum, driftLieDeriv_eq_fderiv,
    PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, inputLieDeriv_apply, Dynamics.lieDeriv_def, RCLike.inner_apply,
    conj_trivial]

/-- Lie derivative decomposition along a constant-input control-affine vector field. -/
theorem lieDeriv_affineSystemField_const {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Dynamics.lieDeriv (affineSystemField f G u) V x =
      driftLieDeriv f V x + ⟪inputLieDeriv G V x, u⟫ :=
  lieDeriv_affineSystemField f G (fun _ ↦ u) V x

/-- Lie derivative decomposition along a drift-scaled control-affine vector field:
$L_{M^{-1} f + G w} V(x) = M^{-1} a(x) + \langle \beta(x), w(x) \rangle_{\mathbb{R}}$. -/
theorem lieDeriv_scaledAffineSystemField {n m : ℕ} (M : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Dynamics.lieDeriv (fun y ↦ scaledAffineSystemField M f G (w y) y) V x =
      M⁻¹ * driftLieDeriv f V x + ⟪inputLieDeriv G V x, w x⟫ := by
  have heq : (fun y ↦ scaledAffineSystemField M f G (w y) y) =
      fun y ↦ affineSystemField (fun z ↦ M⁻¹ • f z) G (w y) y := rfl
  rw [heq, lieDeriv_affineSystemField]
  congr 1
  rw [driftLieDeriv_eq_fderiv, driftLieDeriv_eq_fderiv, map_smul, smul_eq_mul]

/-- Continuity of `driftLieDeriv f V` when `f` is continuous and `V` is $C^1$. -/
theorem continuous_driftLieDeriv {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Continuous f) (hV : ContDiff ℝ 1 V) :
    Continuous (driftLieDeriv f V) := by
  have hc : ContDiffOn ℝ 0 (Dynamics.lieDeriv f V) univ :=
    Dynamics.contDiffOn_lieDeriv isOpen_univ (contDiffOn_zero.mpr hf.continuousOn)
      hV.contDiffOn (by simp)
  exact continuousOn_univ.mp (contDiffOn_zero.mp hc)

/-- Continuity of `inputLieDeriv G V` when each input channel `G i` is continuous and `V` is
$C^1$. -/
theorem continuous_inputLieDeriv {n m : ℕ}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG : ∀ i, Continuous (G i)) (hV : ContDiff ℝ 1 V) :
    Continuous (inputLieDeriv G V) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
    (continuous_pi fun i ↦ continuous_driftLieDeriv (hG i) hV)

/-- Any scalar function `V` differentiable at `0` with `V 0 = 0` and `0 ≤ V` everywhere has zero
Fréchet derivative at the origin. -/
theorem fderiv_zero_of_nonneg {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (_hV : DifferentiableAt ℝ V 0) (hV0 : V 0 = 0) (hVnn : ∀ x, 0 ≤ V x) :
    fderiv ℝ V 0 = 0 := by
  have hmin : IsLocalMin V 0 := Filter.Eventually.of_forall fun x ↦ by
    rw [hV0]
    exact hVnn x
  exact hmin.fderiv_eq_zero

/-- If `V 0 = 0` and `0 ≤ V` everywhere, then `driftLieDeriv f V 0 = 0`. -/
theorem driftLieDeriv_zero_of_nonneg {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : DifferentiableAt ℝ V 0) (hV0 : V 0 = 0) (hVnn : ∀ x, 0 ≤ V x) :
    driftLieDeriv f V 0 = 0 := by
  rw [driftLieDeriv_eq_fderiv, fderiv_zero_of_nonneg hV hV0 hVnn]
  simp

/-- If `V 0 = 0` and `0 ≤ V` everywhere, then `inputLieDeriv G V 0 = 0`. -/
theorem inputLieDeriv_zero_of_nonneg {n m : ℕ}
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : DifferentiableAt ℝ V 0) (hV0 : V 0 = 0) (hVnn : ∀ x, 0 ≤ V x) :
    inputLieDeriv G V 0 = 0 := by
  ext i
  simp [Dynamics.lieDeriv_def, fderiv_zero_of_nonneg hV hV0 hVnn]

end ControlAffine

/-! ### 2. Proper $C^1$ Lyapunov Functions and Barbashin–Krasovskii Global Asymptotic Stability -/

section ProperLyapunov

/-- A scalar function $V : \mathbb{R}^n \to \mathbb{R}$ is a **proper $C^1$ Lyapunov function** if
it is continuously differentiable, vanishes at the origin, is strictly positive away from the
origin, and is radially unbounded (`Tendsto V (cocompact _) atTop`). -/
def IsProperLyapunov {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 1 V ∧ V 0 = 0 ∧ (∀ x ≠ 0, 0 < V x) ∧
    Tendsto V (cocompact (EuclideanSpace ℝ (Fin n))) atTop

/-- Definitional equality for `IsProperLyapunov`. -/
theorem isProperLyapunov_def {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsProperLyapunov V = (ContDiff ℝ 1 V ∧ V 0 = 0 ∧ (∀ x ≠ 0, 0 < V x) ∧
      Tendsto V (cocompact (EuclideanSpace ℝ (Fin n))) atTop) := rfl

@[simp, grind =]
theorem isProperLyapunov_iff {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsProperLyapunov V ↔ ContDiff ℝ 1 V ∧ V 0 = 0 ∧ (∀ x ≠ 0, 0 < V x) ∧
      Tendsto V (cocompact (EuclideanSpace ℝ (Fin n))) atTop := Iff.rfl

namespace IsProperLyapunov

variable {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}

theorem contDiff (hV : IsProperLyapunov V) : ContDiff ℝ 1 V := hV.1

theorem continuous (hV : IsProperLyapunov V) : Continuous V := hV.1.continuous

theorem differentiable (hV : IsProperLyapunov V) : Differentiable ℝ V :=
  hV.1.differentiable one_ne_zero

theorem map_zero (hV : IsProperLyapunov V) : V 0 = 0 := hV.2.1

theorem pos_of_ne_zero (hV : IsProperLyapunov V) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < V x := hV.2.2.1 x hx

theorem tendsto_cocompact (hV : IsProperLyapunov V) :
    Tendsto V (cocompact (EuclideanSpace ℝ (Fin n))) atTop := hV.2.2.2

/-- Every proper Lyapunov function is globally nonnegative. -/
theorem nonneg (hV : IsProperLyapunov V) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ V x := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact hV.map_zero.ge
  · exact (hV.pos_of_ne_zero hx).le

/-- A proper Lyapunov function vanishes at `x` if and only if `x = 0`. -/
theorem eq_zero_iff (hV : IsProperLyapunov V) {x : EuclideanSpace ℝ (Fin n)} :
    V x = 0 ↔ x = 0 := by
  refine ⟨fun hx0 ↦ ?_, fun hx ↦ hx ▸ hV.map_zero⟩
  by_contra hne
  exact (hV.pos_of_ne_zero hne).ne' hx0

/-- Every sublevel set `{x | V x ≤ c}` of a proper $C^1$ Lyapunov function is compact. -/
theorem isCompact_sublevel (hV : IsProperLyapunov V) (c : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | V x ≤ c} := by
  have hmem : {x : EuclideanSpace ℝ (Fin n) | c < V x} ∈
      cocompact (EuclideanSpace ℝ (Fin n)) :=
    hV.tendsto_cocompact (Ioi_mem_atTop c)
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.mp hmem
  refine hK.of_isClosed_subset (isClosed_le hV.continuous continuous_const) fun x hx ↦ ?_
  by_contra hxK
  have hgt : c < V x := hKc hxK
  exact not_lt_of_ge hx hgt

theorem fderiv_zero (hV : IsProperLyapunov V) : fderiv ℝ V 0 = 0 :=
  fderiv_zero_of_nonneg (hV.differentiable 0) hV.map_zero hV.nonneg

theorem driftLieDeriv_zero (hV : IsProperLyapunov V)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    driftLieDeriv f V 0 = 0 :=
  driftLieDeriv_zero_of_nonneg f (hV.differentiable 0) hV.map_zero hV.nonneg

theorem inputLieDeriv_zero {m : ℕ} (hV : IsProperLyapunov V)
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    inputLieDeriv G V 0 = 0 :=
  inputLieDeriv_zero_of_nonneg G (hV.differentiable 0) hV.map_zero hV.nonneg

end IsProperLyapunov

/-- Canonical quadratic Lyapunov function $V(x) = \frac{1}{2}\|x\|^2$ on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadraticLyapunov {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional equality for `quadraticLyapunov`. -/
theorem quadraticLyapunov_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    quadraticLyapunov x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

@[simp, grind =]
theorem quadraticLyapunov_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    quadraticLyapunov x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

private lemma hasFDerivAt_quadraticLyapunov {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt quadraticLyapunov (innerSL ℝ x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      ((1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x)) x :=
    (hasFDerivAt_id x).norm_sq.const_mul (1 / 2 : ℝ)
  refine hnorm.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

/-- `quadraticLyapunov` is a proper $C^1$ Lyapunov function on `EuclideanSpace ℝ (Fin n)` for every
dimension `n`. -/
theorem isProperLyapunov_quadraticLyapunov (n : ℕ) :
    IsProperLyapunov (quadraticLyapunov : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have heq : (quadraticLyapunov : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun y ↦ (1 / 2 : ℝ) * ⟪y, y⟫ := by
    ext y; rw [quadraticLyapunov_apply, real_inner_self_eq_norm_sq]
  refine ⟨?_, by simp, fun x hx ↦ ?_, ?_⟩
  · rw [heq]; exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    exact mul_pos (by norm_num) (sq_pos_of_pos hpos)
  · have hsq : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
        (cocompact (EuclideanSpace ℝ (Fin n))) atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hsq

/-- Lie derivative of `quadraticLyapunov` along any vector field `F` equals `⟪x, F x⟫`. -/
@[simp]
theorem lieDeriv_quadraticLyapunov {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    Dynamics.lieDeriv F quadraticLyapunov x = ⟪x, F x⟫ := by
  rw [Dynamics.lieDeriv_def, (hasFDerivAt_quadraticLyapunov x).fderiv, innerSL_apply_apply]

/-- Drift Lie derivative of `quadraticLyapunov` along `f` equals `⟪x, f x⟫`. -/
@[simp]
theorem driftLieDeriv_quadraticLyapunov {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    driftLieDeriv f quadraticLyapunov x = ⟪x, f x⟫ := by
  rw [driftLieDeriv_def, lieDeriv_quadraticLyapunov]

/-- Input Lie derivative coordinates of `quadraticLyapunov` along `G` equal `⟪x, G i x⟫`. -/
theorem inputLieDeriv_quadraticLyapunov_apply {n m : ℕ}
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    inputLieDeriv G quadraticLyapunov x i = ⟪x, G i x⟫ := by
  rw [inputLieDeriv_apply, lieDeriv_quadraticLyapunov]

private lemma antitoneOn_comp_of_isLocalForwardODESol {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 1 V)
    (hdec : ∀ z, Dynamics.lieDeriv F V z ≤ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {T : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ODE.IsLocalForwardODESol F univ x₀ T x) :
    AntitoneOn (fun t ↦ V (x t)) (Icc 0 T) := by
  obtain ⟨_, _, _, hderiv⟩ := ODE.isLocalForwardODESol_iff.mp hx
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (f' := fun s ↦ Dynamics.lieDeriv F V (x s)) ?_ ?_ ?_
  · exact fun s hs ↦
      (((hV.differentiable one_ne_zero (x s)).hasFDerivAt).comp_hasDerivWithinAt s
        (hderiv s hs)).continuousWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have hxs : HasDerivAt x (F (x s)) s :=
      (hderiv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have hVs : HasDerivAt (fun r ↦ V (x r)) (Dynamics.lieDeriv F V (x s)) s := by
      rw [Dynamics.lieDeriv_def]
      exact ((hV.differentiable one_ne_zero (x s)).hasFDerivAt).comp_hasDerivAt s hxs
    exact hVs.hasDerivWithinAt
  · exact fun s _ ↦ hdec (x s)

private lemma antitoneOn_comp_of_isGlobalForwardODESol {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : ContDiff ℝ 1 V)
    (hdec : ∀ z, Dynamics.lieDeriv F V z ≤ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx : ODE.IsGlobalForwardODESol F univ x₀ x) :
    AntitoneOn (fun t ↦ V (x t)) (Ici 0) :=
  fun _ hs _ ht hst ↦
    antitoneOn_comp_of_isLocalForwardODESol hV hdec (hx.restrict_Icc ht) ⟨hs, hst⟩ ⟨ht, le_rfl⟩ hst

/-- Global forward Cauchy–Peano trajectory existence for a continuous autonomous vector field `F`
admitting a proper $C^1$ Lyapunov function with nonpositive Lie derivative. -/
theorem exists_globalForwardODESol_of_properLyapunov {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Continuous F) (hV : IsProperLyapunov V)
    (hdec : ∀ x, Dynamics.lieDeriv F V x ≤ 0)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol F univ x₀ x := by
  let φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := 0
  have hK : IsCompact {x : EuclideanSpace ℝ (Fin n) | φ x = φ x₀ ∧ V x ≤ V x₀} := by
    simpa [φ] using hV.isCompact_sublevel (V x₀)
  obtain ⟨γ, hγ0, hγ⟩ := ODE.exists_globalForward_of_continuous_lyapunov hF
    (fun x ↦ (hV.differentiable x).hasFDerivAt)
    (fun x ↦ by rw [← Dynamics.lieDeriv_def]; exact hdec x) φ (fun _ ↦ rfl) hK
  exact ⟨γ, ODE.isGlobalForwardODESol_iff.mpr
    ⟨hγ0, fun _ _ ↦ mem_univ _, fun t ht ↦ (hγ t ht).2.2.1⟩⟩

/-- Direct Lyapunov stability at `0` for an autonomous vector field `F` with `F 0 = 0` admitting a
proper $C^1$ Lyapunov function with nonpositive Lie derivative everywhere. -/
theorem isLyapunovStable_of_properLyapunov {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF0 : F 0 = 0) (hV : IsProperLyapunov V)
    (hdec : ∀ x, Dynamics.lieDeriv F V x ≤ 0) :
    ODE.IsLyapunovStable F 0 := by
  rw [ODE.isLyapunovStable_iff]
  refine ⟨hF0, fun ε hε ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨1, zero_lt_one, fun T _ x _ _ t _ ↦ ?_⟩
    have hxt : x t - 0 = 0 := Subsingleton.elim _ _
    rw [hxt, norm_zero]; exact hε
  · let r : ℝ := ε / 2
    have hr_pos : 0 < r := half_pos hε
    have hr_lt : r < ε := half_lt_self hε
    let e₀ : EuclideanSpace ℝ (Fin n) :=
      r • EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ (1 : ℝ)
    have he₀_mem : e₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr_pos.le,
        PiLp.norm_single, norm_one, mul_one]
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) r).exists_isMinOn ⟨e₀, he₀_mem⟩
        hV.continuous.continuousOn
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz₀_mem; linarith
    have hm_pos : 0 < V z₀ := hV.pos_of_ne_zero hz₀_ne
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hV.continuous.continuousAt (V z₀) hm_pos
    refine ⟨min δ₁ r, lt_min hδ₁_pos hr_pos, fun T _ x hx hx0 t ht ↦ ?_⟩
    rw [sub_zero] at hx0 ⊢
    have hx0_δ₁ : ‖x 0‖ < δ₁ := hx0.trans_le (min_le_left _ _)
    have hx0_r : ‖x 0‖ < r := hx0.trans_le (min_le_right _ _)
    have hVx0 : V (x 0) < V z₀ := by
      have hd := hδ₁ (x := x 0) (by rwa [dist_zero_right])
      rw [hV.map_zero, Real.dist_0_eq_abs, abs_of_nonneg (hV.nonneg (x 0))] at hd
      exact hd
    have hanti := antitoneOn_comp_of_isLocalForwardODESol hV.contDiff hdec hx
    have hno_sphere : ∀ s ∈ Icc 0 T, ‖x s‖ ≠ r := by
      intro s hs hsr
      have hmin_le : V z₀ ≤ V (x s) := hz₀_min (mem_sphere_zero_iff_norm.mpr hsr)
      have hVs_le : V (x s) ≤ V (x 0) := hanti ⟨le_rfl, hx.nonneg⟩ hs hs.1
      linarith
    by_contra hge
    have hrt : r ≤ ‖x t‖ := le_trans hr_lt.le (not_lt.mp hge)
    have hcont_norm : ContinuousOn (fun s ↦ ‖x s‖) (Icc 0 t) :=
      continuous_norm.comp_continuousOn (hx.continuousOn.mono (Icc_subset_Icc_right ht.2))
    obtain ⟨s, hs_t, hsr⟩ := intermediate_value_Icc ht.1 hcont_norm ⟨hx0_r.le, hrt⟩
    exact hno_sphere s ⟨hs_t.1, hs_t.2.trans ht.2⟩ hsr

/-- **Barbashin–Krasovskii Global Asymptotic Stability Theorem**: for a continuous autonomous vector
field $F : \mathbb{R}^n \to \mathbb{R}^n$ with $F(0) = 0$ and a proper $C^1$ Lyapunov function $V$
satisfying $L_F V(x) < 0$ for all $x \neq 0$, global forward ODE solutions exist from every initial
state $x_0 \in \mathbb{R}^n$ and the origin is globally asymptotically stable on $\mathbb{R}^n$. -/
theorem globalAsymptoticallyStable_of_properLyapunov {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF : Continuous F) (hF0 : F 0 = 0) (hV : IsProperLyapunov V)
    (hdec : ∀ x ≠ 0, Dynamics.lieDeriv F V x < 0) :
    (∀ x₀ : EuclideanSpace ℝ (Fin n),
      ∃ x : ℝ → EuclideanSpace ℝ (Fin n), ODE.IsGlobalForwardODESol F univ x₀ x) ∧
    ODE.IsGloballyAsymptoticallyStableIn F univ 0 := by
  have hdec_le : ∀ x, Dynamics.lieDeriv F V x ≤ 0 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [Dynamics.lieDeriv_def, hF0, map_zero]
    · exact (hdec x hx).le
  refine ⟨exists_globalForwardODESol_of_properLyapunov hF hV hdec_le, ?_⟩
  rw [ODE.isGloballyAsymptoticallyStableIn_iff]
  refine ⟨mem_univ 0, isLyapunovStable_of_properLyapunov hF0 hV hdec_le, fun x hx _ ↦ ?_⟩
  have hanti : AntitoneOn (fun t ↦ V (x t)) (Ici 0) :=
    antitoneOn_comp_of_isGlobalForwardODESol hV.contDiff hdec_le hx
  let g : Ici (0 : ℝ) → ℝ := fun t ↦ V (x t.1)
  have hbdd : BddBelow (range g) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hV.nonneg (x t.1)⟩
  let L : ℝ := ⨅ t : Ici (0 : ℝ), g t
  have hL_nonneg : 0 ≤ L := le_ciInf fun t ↦ hV.nonneg (x t.1)
  have hL_le : ∀ t ≥ (0 : ℝ), L ≤ V (x t) := fun t ht ↦ ciInf_le hbdd ⟨t, ht⟩
  have hVx_le_0 : ∀ t ≥ (0 : ℝ), V (x t) ≤ V (x 0) := fun t ht ↦ hanti le_rfl ht ht
  have hg_tendsto : Tendsto (fun t ↦ V (x t)) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨s₀, hs₀⟩ := exists_lt_of_ciInf_lt (by linarith : L < L + η)
    refine ⟨s₀.1, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := s₀.2.trans ht
    have hle : V (x t) ≤ V (x s₀.1) := hanti s₀.2 ht0 ht
    have hlo : L ≤ V (x t) := hL_le t ht0
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]; linarith
  have hL_zero : L = 0 := by
    by_contra hL_ne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hV.continuous.continuousAt L hL_pos
    have hnorm_ge : ∀ t ≥ (0 : ℝ), r ≤ ‖x t‖ := by
      intro t ht; by_contra hlt
      have hd := hr_ball (x := x t) (by rw [dist_zero_right]; exact not_le.mp hlt)
      rw [hV.map_zero, Real.dist_0_eq_abs, abs_of_nonneg (hV.nonneg (x t))] at hd
      linarith [hL_le t ht]
    let K : Set (EuclideanSpace ℝ (Fin n)) := {z | V z ≤ V (x 0)} ∩ {z | r ≤ ‖z‖}
    have hK_comp : IsCompact K :=
      (hV.isCompact_sublevel (V (x 0))).inter_right (isClosed_le continuous_const continuous_norm)
    have hx_mem_K : ∀ t ≥ (0 : ℝ), x t ∈ K := fun t ht ↦ ⟨hVx_le_0 t ht, hnorm_ge t ht⟩
    obtain ⟨z_max, hz_max_K, hz_max⟩ :=
      hK_comp.exists_isMaxOn ⟨x 0, hx_mem_K 0 le_rfl⟩
        (continuous_driftLieDeriv hF hV.contDiff).continuousOn
    have hz_max_ne : z_max ≠ 0 := by
      intro h0
      have hr0 : r ≤ ‖(0 : EuclideanSpace ℝ (Fin n))‖ := h0 ▸ hz_max_K.2
      rw [norm_zero] at hr0; linarith
    let c : ℝ := -Dynamics.lieDeriv F V z_max
    have hc_pos : 0 < c := neg_pos.mpr (hdec z_max hz_max_ne)
    have hlie_le : ∀ t ≥ (0 : ℝ), Dynamics.lieDeriv F V (x t) ≤ -c := fun t ht ↦ by
      have hm : Dynamics.lieDeriv F V (x t) ≤ Dynamics.lieDeriv F V z_max := hz_max (hx_mem_K t ht)
      linarith
    let T : ℝ := max 1 ((V (x 0) + 1) / c)
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have haux_anti : AntitoneOn (fun s ↦ V (x s) + c * s) (Icc 0 T) := by
      obtain ⟨_, _, _, hderiv⟩ := ODE.isLocalForwardODESol_iff.mp (hx.restrict_Icc hT_pos.le)
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (f' := fun s ↦ Dynamics.lieDeriv F V (x s) + c) ?_ ?_ ?_
      · refine ContinuousOn.add (fun s hs ↦ ?_)
          (continuous_const.mul continuous_id).continuousOn
        exact (((hV.differentiable (x s)).hasFDerivAt).comp_hasDerivWithinAt s
          (hderiv s hs)).continuousWithinAt
      · intro s hs; rw [interior_Icc] at hs
        have hxs : HasDerivAt x (F (x s)) s := hx.hasDerivAt hs.1
        have hVs : HasDerivAt (fun u ↦ V (x u)) (Dynamics.lieDeriv F V (x s)) s := by
          rw [Dynamics.lieDeriv_def]
          exact ((hV.differentiable (x s)).hasFDerivAt).comp_hasDerivAt s hxs
        have hcs : HasDerivAt (fun u ↦ c * u) c s := by
          simpa using (hasDerivAt_id s).const_mul c
        exact (hVs.add hcs).hasDerivWithinAt
      · intro s hs; rw [interior_Icc] at hs; linarith [hlie_le s hs.1.le]
    have hT_ineq : V (x T) + c * T ≤ V (x 0) + c * 0 :=
      haux_anti ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
    have hcT : V (x 0) + 1 ≤ c * T := by
      have hge : (V (x 0) + 1) / c ≤ T := le_max_right _ _
      exact (div_le_iff₀ hc_pos).mp hge |>.trans_eq (mul_comm T c)
    linarith [hV.nonneg (x T)]
  rw [hL_zero] at hg_tendsto
  rw [Metric.tendsto_atTop]
  intro ε hε
  let D : Set (EuclideanSpace ℝ (Fin n)) := {z | V z ≤ V (x 0)} ∩ {z | ε ≤ ‖z‖}
  have hD_comp : IsCompact D :=
    (hV.isCompact_sublevel (V (x 0))).inter_right (isClosed_le continuous_const continuous_norm)
  by_cases hD_ne : D.Nonempty
  · obtain ⟨z_min, hz_min_D, hz_min⟩ :=
      hD_comp.exists_isMinOn hD_ne hV.continuous.continuousOn
    have hz_min_ne : z_min ≠ 0 := by
      intro h0
      have hε0 : ε ≤ ‖(0 : EuclideanSpace ℝ (Fin n))‖ := h0 ▸ hz_min_D.2
      rw [norm_zero] at hε0; linarith
    have hm_pos : 0 < V z_min := hV.pos_of_ne_zero hz_min_ne
    obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hg_tendsto) (V z_min) hm_pos
    refine ⟨max T₁ 0, fun t ht ↦ ?_⟩
    rw [dist_zero_right]; by_contra hge
    have ht0 : 0 ≤ t := (le_max_right T₁ 0).trans ht
    have hmin_le : V z_min ≤ V (x t) := hz_min ⟨hVx_le_0 t ht0, not_lt.mp hge⟩
    have hlt := hT₁ t ((le_max_left T₁ 0).trans ht)
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hV.nonneg (x t))] at hlt
    linarith
  · refine ⟨0, fun t ht ↦ ?_⟩
    rw [dist_zero_right]; by_contra hge
    exact hD_ne ⟨x t, hVx_le_0 t ht, not_lt.mp hge⟩

end ProperLyapunov

/-! ### 3. Control Lyapunov Function (CLF) and Small Control Property (SCP) -/

section CLFAndSCP

/-- **Control Lyapunov Function (CLF)** condition for the control-affine system $(f, G)$ with
control value set $U \subseteq \mathbb{R}^m$: for every nonzero state $x \neq 0$, there exists an
input $u \in U$ making $a(x) + \langle \beta(x), u \rangle_{\mathbb{R}} < 0$. -/
def IsCLF {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ≠ 0, ∃ u ∈ U, driftLieDeriv f V x + ⟪inputLieDeriv G V x, u⟫ < 0

/-- Definitional equality for `IsCLF`. -/
theorem isCLF_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCLF f G U V =
      (∀ x ≠ 0, ∃ u ∈ U, driftLieDeriv f V x + ⟪inputLieDeriv G V x, u⟫ < 0) := rfl

@[simp, grind =]
theorem isCLF_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsCLF f G U V ↔
      ∀ x ≠ 0, ∃ u ∈ U, driftLieDeriv f V x + ⟪inputLieDeriv G V x, u⟫ < 0 := Iff.rfl

/-- On a nonempty compact control value set `U`, `IsCLF f G U V` is equivalent to
$\min_{u \in U} (a(x) + \langle \beta(x), u \rangle_{\mathbb{R}}) < 0$ for all $x \neq 0$. -/
theorem isCLF_iff_sInf_lt_zero {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU_comp : IsCompact U) (hU_ne : U.Nonempty) :
    IsCLF f G U V ↔ ∀ x ≠ 0,
      sInf ((fun u ↦ driftLieDeriv f V x + ⟪inputLieDeriv G V x, u⟫) '' U) < 0 := by
  have hcont : ∀ x, Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦
      driftLieDeriv f V x + ⟪inputLieDeriv G V x, u⟫) :=
    fun x ↦ continuous_const.add (continuous_const.inner continuous_id)
  constructor
  · intro hclf x hx
    obtain ⟨u, hu, hlt⟩ := hclf x hx
    have hbdd : BddBelow
        ((fun v ↦ driftLieDeriv f V x + ⟪inputLieDeriv G V x, v⟫) '' U) :=
      (hU_comp.image (hcont x)).bddBelow
    exact lt_of_le_of_lt (csInf_le hbdd (mem_image_of_mem _ hu)) hlt
  · intro hinf x hx
    have hmem : sInf ((fun v ↦ driftLieDeriv f V x + ⟪inputLieDeriv G V x, v⟫) '' U) ∈
        (fun v ↦ driftLieDeriv f V x + ⟪inputLieDeriv G V x, v⟫) '' U :=
      (hU_comp.image (hcont x)).sInf_mem (hU_ne.image _)
    obtain ⟨u, hu, heq⟩ := hmem
    exact ⟨u, hu, heq.trans_lt (hinf x hx)⟩

/-- Enlarging the control value set preserves the CLF property. -/
theorem IsCLF.mono {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U₁ U₂ : Set (EuclideanSpace ℝ (Fin m))}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsub : U₁ ⊆ U₂) (h : IsCLF f G U₁ V) : IsCLF f G U₂ V :=
  fun x hx ↦ let ⟨u, hu, hlt⟩ := h x hx; ⟨u, hsub hu, hlt⟩

/-- **Small Control Property (SCP)** with respect to a control gauge functional
$\varphi : \mathbb{R}^m \to \mathbb{R}$: for every $\varepsilon > 0$ there exists $\delta > 0$ such
that every nonzero state $x$ with $\|x\| < \delta$ admits $u \in \mathbb{R}^m$ with
$\varphi(u) < \varepsilon$ and $a(x) + \langle \beta(x), u \rangle_{\mathbb{R}} < 0$. -/
def HasSCP {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < ‖x‖ → ‖x‖ < δ →
    ∃ u, φ u < ε ∧ driftLieDeriv f V x + ⟪inputLieDeriv G V x, u⟫ < 0

/-- Definitional equality for `HasSCP`. -/
theorem hasSCP_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin m) → ℝ)
    (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasSCP f G φ V = (∀ ε > 0, ∃ δ > 0, ∀ x, 0 < ‖x‖ → ‖x‖ < δ →
      ∃ u, φ u < ε ∧ driftLieDeriv f V x + ⟪inputLieDeriv G V x, u⟫ < 0) := rfl

@[simp, grind =]
theorem hasSCP_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasSCP f G φ V ↔ ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < ‖x‖ → ‖x‖ < δ →
      ∃ u, φ u < ε ∧ driftLieDeriv f V x + ⟪inputLieDeriv G V x, u⟫ < 0 := Iff.rfl

/-- Decreasing the control gauge preserves `HasSCP` (in particular, enlarging the unit sublevel set
$U_{\varphi_1} \subseteq U_{\varphi_2}$ corresponds to $\varphi_2 \le \varphi_1$). -/
theorem HasSCP.mono_gauge {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {G : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ∀ u, φ₂ u ≤ φ₁ u) (h : HasSCP f G φ₁ V) : HasSCP f G φ₂ V := by
  intro ε hε
  obtain ⟨δ, hδ, hscp⟩ := h ε hε
  refine ⟨δ, hδ, fun x hx0 hxd ↦ ?_⟩
  obtain ⟨u, huφ, hlt⟩ := hscp x hx0 hxd
  exact ⟨u, (hφ u).trans_lt huφ, hlt⟩

end CLFAndSCP

end Papers.arxiv_2112_02451

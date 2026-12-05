module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian, Yunmei Chen, Xiaojing Ye,
   Qingchao Zhang, "An Optimization-Based Meta-Learning Model for MRI Reconstruction with
   Diverse Dataset", arXiv:2110.00715 (v1), https://arxiv.org/abs/2110.00715. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00715.Model
public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smoothed Gradient Formula, Lipschitz Constant, and Descent Lemma

This module establishes the Fréchet differentiability, explicit gradient formula, Lipschitz
continuity of the gradient, and quadratic descent inequality for the smoothed $l_{2,1}$
regularizer $r_\varepsilon$ and smoothed variational objective $\phi_\varepsilon$ on real Hilbert
spaces, proved entirely under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_00715.smoothedFeatureDir`: the smoothed unit-direction vector
  $h_j(x) = (\|g_j(x)\|^2 + \varepsilon^2)^{-1/2} g_j(x)$, together with its norm bound
  `norm_smoothedFeatureDir_lt_one`, $(2/\varepsilon)$-Lipschitz stability
  `norm_smoothedFeatureDir_sub_le`, and limit `tendsto_smoothedFeatureDir_of_ne_zero` as
  $\varepsilon \to 0$ at points with $g_j(\hat{x}) \neq 0$.
- `Papers.arxiv_2110_00715.hasFDerivAt_smoothedFeatureRegComp`,
  `Papers.arxiv_2110_00715.hasGradientAt_smoothedFeatureRegComp`,
  `Papers.arxiv_2110_00715.gradient_smoothedFeatureReg`,
  `Papers.arxiv_2110_00715.gradient_smoothedObj`: exact Fréchet derivatives and gradients of
  $r_{\varepsilon, j}$, $r_\varepsilon$, and $\phi_\varepsilon$.
- `Papers.arxiv_2110_00715.lipschitz_gradient_smoothedFeatureReg`: Lipschitz continuity of
  $\nabla r_\varepsilon$ with constant $m (L_g + 2 M^2 / \varepsilon)$.
- `Papers.arxiv_2110_00715.smoothedObjGradLip`,
  `Papers.arxiv_2110_00715.lipschitz_gradient_smoothedObj`,
  `Papers.arxiv_2110_00715.lipschitz_gradient_smoothedObj_of_le_one`: Lipschitz constant
  $L_\varepsilon = L_f + \kappa m (L_g + 2 M^2 / \varepsilon)$ of $\nabla \phi_\varepsilon$ and
  its specialization for $\kappa \le 1$.
- `Papers.arxiv_2110_00715.descent_lemma_of_lipschitz_gradient`,
  `Papers.arxiv_2110_00715.descent_lemma_smoothedObj`: Hilbert-space descent inequality for
  objectives with Lipschitz continuous gradients, instantiated on $\phi_\varepsilon$.

## Source correspondence

Formalizes the smoothed gradient calculus and Lipschitz estimates from `arXiv:2110.00715v1`
(`template.tex`):
- Appendix A, standing assumptions (a1)–(a3) (lines 992–1000).
- Appendix A, Lemma `r_lips` and its proof, including the gradient formula, normalized vector
  estimate `eq:h1-h2`, and gradient Lipschitz bound (lines 1012–1058).
- Appendix A, Lipschitz constant $L_\varepsilon$ of $\nabla \phi_\varepsilon$ and descent
  inequality `eq:phi` (lines 1083–1086).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2110_00715

/-! ### 1. Smoothed normalized feature map -/

section SmoothedFeatureDir

variable {E F : Type*}

section Seminormed

variable [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- The smoothed normalized feature vector
$h(x) = (\|g(x)\|^2 + \varepsilon^2)^{-1/2} g(x)$. -/
noncomputable def smoothedFeatureDir (g : E → F) (ε : ℝ) (x : E) : F :=
  (Real.sqrt (‖g x‖ ^ 2 + ε ^ 2))⁻¹ • g x

/-- Definitional unfolding of `smoothedFeatureDir`. -/
theorem smoothedFeatureDir_def (g : E → F) (ε : ℝ) :
    smoothedFeatureDir g ε = fun x ↦ (Real.sqrt (‖g x‖ ^ 2 + ε ^ 2))⁻¹ • g x := rfl

/-- Evaluation rule for `smoothedFeatureDir`. -/
@[simp, grind =]
theorem smoothedFeatureDir_apply (g : E → F) (ε : ℝ) (x : E) :
    smoothedFeatureDir g ε x = (Real.sqrt (‖g x‖ ^ 2 + ε ^ 2))⁻¹ • g x := rfl

/-- For $\varepsilon > 0$, the smoothed normalized feature vector has norm strictly less than
$1$. -/
theorem norm_smoothedFeatureDir_lt_one (g : E → F) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖smoothedFeatureDir g ε x‖ < 1 := by
  have hs_pos : 0 < Real.sqrt (‖g x‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hlt : ‖g x‖ < Real.sqrt (‖g x‖ ^ 2 + ε ^ 2) := by
    calc
      ‖g x‖ = Real.sqrt (‖g x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg (g x))).symm
      _ < Real.sqrt (‖g x‖ ^ 2 + ε ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_pos hε))
  rw [smoothedFeatureDir_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs_pos.le),
    inv_mul_eq_div]
  exact (div_lt_one hs_pos).2 hlt

/-- For $\varepsilon > 0$, the smoothed normalized feature vector has norm at most $1$. -/
theorem norm_smoothedFeatureDir_le_one (g : E → F) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖smoothedFeatureDir g ε x‖ ≤ 1 :=
  (norm_smoothedFeatureDir_lt_one g hε x).le

/-- Stability of the smoothed normalized feature map: for $\varepsilon > 0$,
$\|h(x_1) - h(x_2)\| \le \frac{2}{\varepsilon} \|g(x_1) - g(x_2)\|$. -/
theorem norm_smoothedFeatureDir_sub_le (g : E → F) {ε : ℝ} (hε : 0 < ε) (x₁ x₂ : E) :
    ‖smoothedFeatureDir g ε x₁ - smoothedFeatureDir g ε x₂‖ ≤ (2 / ε) * ‖g x₁ - g x₂‖ := by
  let s₁ : ℝ := Real.sqrt (‖g x₁‖ ^ 2 + ε ^ 2)
  let s₂ : ℝ := Real.sqrt (‖g x₂‖ ^ 2 + ε ^ 2)
  have hs₁_ge : ε ≤ s₁ :=
    (Real.sqrt_sq hε.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖g x₁‖]))
  have hs₂_ge : ε ≤ s₂ :=
    (Real.sqrt_sq hε.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖g x₂‖]))
  have hs₁_pos : 0 < s₁ := hε.trans_le hs₁_ge
  have hs₂_pos : 0 < s₂ := hε.trans_le hs₂_ge
  have hsplit :
      smoothedFeatureDir g ε x₁ - smoothedFeatureDir g ε x₂ =
        ((s₂ - s₁) / s₂) • smoothedFeatureDir g ε x₁ + s₂⁻¹ • (g x₁ - g x₂) := by
    simp only [smoothedFeatureDir_apply, smul_smul, smul_sub]
    have hcoeff : ((s₂ - s₁) / s₂) * s₁⁻¹ = s₁⁻¹ - s₂⁻¹ := by
      field_simp [hs₁_pos.ne', hs₂_pos.ne']
    rw [hcoeff, sub_smul, sub_add_sub_cancel]
  have hdiff_sqrt : |s₂ - s₁| ≤ ‖g x₁ - g x₂‖ := by
    have hlip := Optimization.abs_smoothedNorm_sub_le (sq_nonneg ε) (g x₂) (g x₁)
    rw [Optimization.smoothedNorm_apply, Optimization.smoothedNorm_apply,
      add_comm (ε ^ 2), add_comm (ε ^ 2), norm_sub_rev] at hlip
    exact hlip
  have hinv_le : s₂⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hs₂_ge
  have hterm1 : ‖((s₂ - s₁) / s₂) • smoothedFeatureDir g ε x₁‖ ≤ ε⁻¹ * ‖g x₁ - g x₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hs₂_pos, div_eq_inv_mul]
    calc
      s₂⁻¹ * |s₂ - s₁| * ‖smoothedFeatureDir g ε x₁‖
        ≤ s₂⁻¹ * |s₂ - s₁| * 1 := by
            gcongr
            exact norm_smoothedFeatureDir_le_one g hε x₁
      _ = s₂⁻¹ * |s₂ - s₁| := mul_one _
      _ ≤ ε⁻¹ * ‖g x₁ - g x₂‖ := by
            gcongr
  have hterm2 : ‖s₂⁻¹ • (g x₁ - g x₂)‖ ≤ ε⁻¹ * ‖g x₁ - g x₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs₂_pos.le)]
    gcongr
  calc
    ‖smoothedFeatureDir g ε x₁ - smoothedFeatureDir g ε x₂‖
      = ‖((s₂ - s₁) / s₂) • smoothedFeatureDir g ε x₁ + s₂⁻¹ • (g x₁ - g x₂)‖ := by
          rw [hsplit]
    _ ≤ ‖((s₂ - s₁) / s₂) • smoothedFeatureDir g ε x₁‖ + ‖s₂⁻¹ • (g x₁ - g x₂)‖ :=
          norm_add_le _ _
    _ ≤ ε⁻¹ * ‖g x₁ - g x₂‖ + ε⁻¹ * ‖g x₁ - g x₂‖ := add_le_add hterm1 hterm2
    _ = (2 / ε) * ‖g x₁ - g x₂‖ := by ring

end Seminormed

section Limit

variable [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- As $u_p \to \hat{x}$ and $\varepsilon_p \to 0$, the smoothed normalized feature vector
$h_{\varepsilon_p}(u_p)$ converges to $g(\hat{x}) / \|g(\hat{x})\|$ whenever $g$ is continuous
at $\hat{x}$ and $g(\hat{x}) \neq 0$. -/
theorem tendsto_smoothedFeatureDir_of_ne_zero {ι : Type*} {l : Filter ι} {g : E → F}
    {u : ι → E} {ε : ι → ℝ} {xHat : E} (hg : ContinuousAt g xHat) (hgne : g xHat ≠ 0)
    (hu : Tendsto u l (𝓝 xHat)) (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun p ↦ smoothedFeatureDir g (ε p) (u p)) l (𝓝 (‖g xHat‖⁻¹ • g xHat)) := by
  have hg_tend : Tendsto (fun p ↦ g (u p)) l (𝓝 (g xHat)) := hg.tendsto.comp hu
  have hrad : Tendsto (fun p ↦ ‖g (u p)‖ ^ 2 + (ε p) ^ 2) l (𝓝 (‖g xHat‖ ^ 2)) := by
    simpa using (hg_tend.norm.pow 2).add (hε.pow 2)
  have hsqrt :
      Tendsto (fun p ↦ Real.sqrt (‖g (u p)‖ ^ 2 + (ε p) ^ 2)) l (𝓝 ‖g xHat‖) := by
    have hcomp := (Real.continuous_sqrt.tendsto (‖g xHat‖ ^ 2)).comp hrad
    rw [Real.sqrt_sq (norm_nonneg (g xHat))] at hcomp
    exact hcomp
  have hinv :
      Tendsto (fun p ↦ (Real.sqrt (‖g (u p)‖ ^ 2 + (ε p) ^ 2))⁻¹) l (𝓝 ‖g xHat‖⁻¹) :=
    hsqrt.inv₀ (norm_ne_zero_iff.2 hgne)
  simpa only [smoothedFeatureDir_apply] using hinv.smul hg_tend

end Limit

end SmoothedFeatureDir

/-! ### 2. Fréchet derivatives and gradients of the smoothed regularizer and objective -/

section Derivatives

section FDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exact Fréchet derivative of a single smoothed regularizer component
$r_{\varepsilon, j}(x) = \sqrt{\|g(x)\|^2 + \varepsilon^2} - \varepsilon$. -/
theorem hasFDerivAt_smoothedFeatureRegComp {g : E → F} {A : E →L[ℝ] F} {x : E} {ε : ℝ}
    (hg : HasFDerivAt g A x) (hε : 0 < ε) :
    HasFDerivAt (smoothedFeatureRegComp g ε)
      ((innerSL ℝ (smoothedFeatureDir g ε x)).comp A) x := by
  have hnorm := Optimization.hasFDerivAt_smoothedNorm (sq_pos_of_pos hε) (g x)
  have hdir :
      (Real.sqrt (ε ^ 2 + ‖g x‖ ^ 2))⁻¹ • g x = smoothedFeatureDir g ε x := by
    rw [smoothedFeatureDir_apply, add_comm]
  rw [hdir] at hnorm
  rw [smoothedFeatureRegComp_def]
  exact (hnorm.comp x hg).sub_const ε

/-- Fréchet differentiability of a single smoothed regularizer component at a point. -/
theorem differentiableAt_smoothedFeatureRegComp {g : E → F} {x : E} {ε : ℝ}
    (hg : DifferentiableAt ℝ g x) (hε : 0 < ε) :
    DifferentiableAt ℝ (smoothedFeatureRegComp g ε) x :=
  (hasFDerivAt_smoothedFeatureRegComp hg.hasFDerivAt hε).differentiableAt

/-- Global Fréchet differentiability of a single smoothed regularizer component. -/
theorem differentiable_smoothedFeatureRegComp {g : E → F} {ε : ℝ}
    (hg : Differentiable ℝ g) (hε : 0 < ε) :
    Differentiable ℝ (smoothedFeatureRegComp g ε) :=
  fun x ↦ differentiableAt_smoothedFeatureRegComp (hg x) hε

/-- Fréchet differentiability of the smoothed $l_{2,1}$ regularizer at a point. -/
theorem differentiableAt_smoothedFeatureReg {m : ℕ} {g : Fin m → E → F} {x : E} {ε : ℝ}
    (hg : ∀ j : Fin m, DifferentiableAt ℝ (g j) x) (hε : 0 < ε) :
    DifferentiableAt ℝ (smoothedFeatureReg g ε) x := by
  rw [smoothedFeatureReg_def]
  exact DifferentiableAt.fun_sum fun j _ ↦ differentiableAt_smoothedFeatureRegComp (hg j) hε

/-- Global Fréchet differentiability of the smoothed $l_{2,1}$ regularizer. -/
theorem differentiable_smoothedFeatureReg {m : ℕ} {g : Fin m → E → F} {ε : ℝ}
    (hg : ∀ j : Fin m, Differentiable ℝ (g j)) (hε : 0 < ε) :
    Differentiable ℝ (smoothedFeatureReg g ε) :=
  fun x ↦ differentiableAt_smoothedFeatureReg (fun j ↦ hg j x) hε

/-- Fréchet differentiability of the smoothed variational objective at a point. -/
theorem differentiableAt_smoothedObj {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {x : E} {ε : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : ∀ j : Fin m, DifferentiableAt ℝ (g j) x)
    (κ : ℝ) (hε : 0 < ε) :
    DifferentiableAt ℝ (smoothedObj f g κ ε) x := by
  rw [smoothedObj_def]
  exact hf.add ((differentiableAt_smoothedFeatureReg hg hε).const_mul κ)

/-- Global Fréchet differentiability of the smoothed variational objective. -/
theorem differentiable_smoothedObj {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {ε : ℝ}
    (hf : Differentiable ℝ f) (hg : ∀ j : Fin m, Differentiable ℝ (g j))
    (κ : ℝ) (hε : 0 < ε) :
    Differentiable ℝ (smoothedObj f g κ ε) :=
  fun x ↦ differentiableAt_smoothedObj (hf x) (fun j ↦ hg j x) κ hε

end FDeriv

section HilbertGradient

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exact Hilbert-space gradient of the smoothed variational objective. -/
theorem hasGradientAt_smoothedObj {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {x : E} {ε : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : ∀ j : Fin m, DifferentiableAt ℝ (g j) x)
    (κ : ℝ) (hε : 0 < ε) :
    HasGradientAt (smoothedObj f g κ ε)
      (gradient f x + κ • gradient (smoothedFeatureReg g ε) x) x := by
  rw [smoothedObj_def, hasGradientAt_iff_hasFDerivAt, map_add, map_smul]
  have hf' : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f x)) x :=
    hf.hasGradientAt.hasFDerivAt
  have hr' :
      HasFDerivAt (smoothedFeatureReg g ε)
        (InnerProductSpace.toDual ℝ E (gradient (smoothedFeatureReg g ε) x)) x :=
    (differentiableAt_smoothedFeatureReg hg hε).hasGradientAt.hasFDerivAt
  exact hf'.add (hr'.const_mul κ)

/-- Formula for the gradient of the smoothed variational objective. -/
theorem gradient_smoothedObj {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {x : E} {ε : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : ∀ j : Fin m, DifferentiableAt ℝ (g j) x)
    (κ : ℝ) (hε : 0 < ε) :
    gradient (smoothedObj f g κ ε) x =
      gradient f x + κ • gradient (smoothedFeatureReg g ε) x :=
  (hasGradientAt_smoothedObj hf hg κ hε).gradient

section CompleteTarget

variable [CompleteSpace F]

/-- Exact Hilbert-space gradient of a single smoothed regularizer component. -/
theorem hasGradientAt_smoothedFeatureRegComp {g : E → F} {A : E →L[ℝ] F} {x : E} {ε : ℝ}
    (hg : HasFDerivAt g A x) (hε : 0 < ε) :
    HasGradientAt (smoothedFeatureRegComp g ε)
      (A.adjoint (smoothedFeatureDir g ε x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_smoothedFeatureRegComp hg hε).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Formula for the gradient of a single smoothed regularizer component. -/
theorem gradient_smoothedFeatureRegComp {g : E → F} {x : E} {ε : ℝ}
    (hg : DifferentiableAt ℝ g x) (hε : 0 < ε) :
    gradient (smoothedFeatureRegComp g ε) x =
      (fderiv ℝ g x).adjoint (smoothedFeatureDir g ε x) :=
  (hasGradientAt_smoothedFeatureRegComp hg.hasFDerivAt hε).gradient

/-- Exact Hilbert-space gradient of the smoothed $l_{2,1}$ regularizer. -/
theorem hasGradientAt_smoothedFeatureReg {m : ℕ} {g : Fin m → E → F} {x : E} {ε : ℝ}
    (hg : ∀ j : Fin m, DifferentiableAt ℝ (g j) x) (hε : 0 < ε) :
    HasGradientAt (smoothedFeatureReg g ε)
      (∑ j : Fin m, (fderiv ℝ (g j) x).adjoint (smoothedFeatureDir (g j) ε x)) x := by
  rw [smoothedFeatureReg_def, hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun j _ ↦
    (hasGradientAt_smoothedFeatureRegComp (hg j).hasFDerivAt hε).hasFDerivAt

/-- Formula for the gradient of the smoothed $l_{2,1}$ regularizer. -/
theorem gradient_smoothedFeatureReg {m : ℕ} {g : Fin m → E → F} {x : E} {ε : ℝ}
    (hg : ∀ j : Fin m, DifferentiableAt ℝ (g j) x) (hε : 0 < ε) :
    gradient (smoothedFeatureReg g ε) x =
      ∑ j : Fin m, (fderiv ℝ (g j) x).adjoint (smoothedFeatureDir (g j) ε x) :=
  (hasGradientAt_smoothedFeatureReg hg hε).gradient

/-- Expanded sum formula for the gradient of the smoothed variational objective. -/
theorem gradient_smoothedObj_eq_sum {m : ℕ} {f : E → ℝ} {g : Fin m → E → F} {x : E} {ε : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : ∀ j : Fin m, DifferentiableAt ℝ (g j) x)
    (κ : ℝ) (hε : 0 < ε) :
    gradient (smoothedObj f g κ ε) x =
      gradient f x +
        κ • ∑ j : Fin m, (fderiv ℝ (g j) x).adjoint (smoothedFeatureDir (g j) ε x) := by
  rw [gradient_smoothedObj hf hg κ hε, gradient_smoothedFeatureReg hg hε]

end CompleteTarget

end HilbertGradient

end Derivatives

/-! ### 3. Lipschitz continuity of smoothed gradients and descent lemma -/

section LipschitzAndDescent

/-- The gradient Lipschitz constant
$L_\varepsilon = L_f + \kappa m (L_g + 2 M^2 / \varepsilon)$ of $\nabla \phi_\varepsilon$. -/
noncomputable def smoothedObjGradLip (L_f L_g M κ : ℝ) (m : ℕ) (ε : ℝ) : ℝ :=
  L_f + κ * (m : ℝ) * (L_g + 2 * M ^ 2 / ε)

/-- Definitional unfolding of `smoothedObjGradLip`. -/
theorem smoothedObjGradLip_def (L_f L_g M κ : ℝ) (m : ℕ) :
    smoothedObjGradLip L_f L_g M κ m =
      fun ε ↦ L_f + κ * (m : ℝ) * (L_g + 2 * M ^ 2 / ε) := rfl

/-- Evaluation rule for `smoothedObjGradLip`. -/
@[simp, grind =]
theorem smoothedObjGradLip_apply (L_f L_g M κ : ℝ) (m : ℕ) (ε : ℝ) :
    smoothedObjGradLip L_f L_g M κ m ε =
      L_f + κ * (m : ℝ) * (L_g + 2 * M ^ 2 / ε) := rfl

/-- Nonnegativity of `smoothedObjGradLip` under nonnegative constants and $\varepsilon > 0$. -/
theorem smoothedObjGradLip_nonneg {L_f L_g M κ : ℝ} {m : ℕ} {ε : ℝ}
    (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g) (hκ : 0 ≤ κ) (hε : 0 < ε) :
    0 ≤ smoothedObjGradLip L_f L_g M κ m ε := by
  rw [smoothedObjGradLip_apply]
  positivity

/-- Positivity of `smoothedObjGradLip` when $L_f > 0$. -/
theorem smoothedObjGradLip_pos {L_f L_g M κ : ℝ} {m : ℕ} {ε : ℝ}
    (hLf : 0 < L_f) (hLg : 0 ≤ L_g) (hκ : 0 ≤ κ) (hε : 0 < ε) :
    0 < smoothedObjGradLip L_f L_g M κ m ε := by
  rw [smoothedObjGradLip_apply]
  positivity

/-- Positivity of `smoothedObjGradLip` when the regularizer term is strictly positive. -/
theorem smoothedObjGradLip_pos_of_pos_reg {L_f L_g M κ : ℝ} {m : ℕ} {ε : ℝ}
    (hLf : 0 ≤ L_f) (hLg : 0 ≤ L_g) (hM : 0 < M) (hκ : 0 < κ) (hm : 0 < m) (hε : 0 < ε) :
    0 < smoothedObjGradLip L_f L_g M κ m ε := by
  rw [smoothedObjGradLip_apply]
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  positivity

/-- Upper bound on `smoothedObjGradLip` when $\kappa \le 1$. -/
theorem smoothedObjGradLip_le_of_le_one {L_f L_g M κ : ℝ} {m : ℕ} {ε : ℝ}
    (hLg : 0 ≤ L_g) (hκ1 : κ ≤ 1) (hε : 0 < ε) :
    smoothedObjGradLip L_f L_g M κ m ε ≤ L_f + (m : ℝ) * (L_g + 2 * M ^ 2 / ε) := by
  rw [smoothedObjGradLip_apply]
  have hnonneg : 0 ≤ (m : ℝ) * (L_g + 2 * M ^ 2 / ε) := by positivity
  have hmul : κ * ((m : ℝ) * (L_g + 2 * M ^ 2 / ε)) ≤ 1 * ((m : ℝ) * (L_g + 2 * M ^ 2 / ε)) :=
    mul_le_mul_of_nonneg_right hκ1 hnonneg
  linarith

section HilbertLipschitz

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Lipschitz continuity of the gradient of a single smoothed regularizer component
$r_{\varepsilon, j}$ with constant $L_g + 2 M^2 / \varepsilon$. -/
theorem lipschitz_gradient_smoothedFeatureRegComp {g : E → F} {L_g M ε : ℝ}
    (hg : Differentiable ℝ g)
    (hLg : ∀ x₁ x₂ : E, ‖fderiv ℝ g x₁ - fderiv ℝ g x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hM : ∀ x : E, ‖fderiv ℝ g x‖ ≤ M) (hM0 : 0 ≤ M) (hε : 0 < ε) (x₁ x₂ : E) :
    ‖gradient (smoothedFeatureRegComp g ε) x₁ - gradient (smoothedFeatureRegComp g ε) x₂‖ ≤
      (L_g + 2 * M ^ 2 / ε) * ‖x₁ - x₂‖ := by
  rw [gradient_smoothedFeatureRegComp (hg x₁) hε, gradient_smoothedFeatureRegComp (hg x₂) hε]
  let A₁ : E →L[ℝ] F := fderiv ℝ g x₁
  let A₂ : E →L[ℝ] F := fderiv ℝ g x₂
  let h₁ : F := smoothedFeatureDir g ε x₁
  let h₂ : F := smoothedFeatureDir g ε x₂
  have hsplit :
      A₁.adjoint h₁ - A₂.adjoint h₂ = (A₁ - A₂).adjoint h₁ + A₂.adjoint (h₁ - h₂) := by
    rw [map_sub, sub_apply, map_sub, sub_add_sub_cancel]
  have hg_lip : ‖g x₁ - g x₂‖ ≤ M * ‖x₁ - x₂‖ := by
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := g) (s := Set.univ)
      (fun x _ ↦ hg x) (fun x _ ↦ hM x) convex_univ (Set.mem_univ x₂) (Set.mem_univ x₁)
    simpa [norm_sub_rev] using hmv
  have hterm1 : ‖(A₁ - A₂).adjoint h₁‖ ≤ L_g * ‖x₁ - x₂‖ := by
    calc
      ‖(A₁ - A₂).adjoint h₁‖ ≤ ‖(A₁ - A₂).adjoint‖ * ‖h₁‖ :=
        (A₁ - A₂).adjoint.le_opNorm h₁
      _ = ‖A₁ - A₂‖ * ‖h₁‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ ‖A₁ - A₂‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_smoothedFeatureDir_le_one g hε x₁) (norm_nonneg _)
      _ = ‖A₁ - A₂‖ := mul_one _
      _ ≤ L_g * ‖x₁ - x₂‖ := hLg x₁ x₂
  have hterm2 : ‖A₂.adjoint (h₁ - h₂)‖ ≤ (2 * M ^ 2 / ε) * ‖x₁ - x₂‖ := by
    calc
      ‖A₂.adjoint (h₁ - h₂)‖ ≤ ‖A₂.adjoint‖ * ‖h₁ - h₂‖ := A₂.adjoint.le_opNorm _
      _ = ‖A₂‖ * ‖h₁ - h₂‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ M * ((2 / ε) * ‖g x₁ - g x₂‖) :=
        mul_le_mul (hM x₂) (norm_smoothedFeatureDir_sub_le g hε x₁ x₂) (norm_nonneg _) hM0
      _ ≤ M * ((2 / ε) * (M * ‖x₁ - x₂‖)) := by
        have h2 : 0 ≤ 2 / ε := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_lip h2) hM0
      _ = (2 * M ^ 2 / ε) * ‖x₁ - x₂‖ := by ring
  calc
    ‖A₁.adjoint h₁ - A₂.adjoint h₂‖
      = ‖(A₁ - A₂).adjoint h₁ + A₂.adjoint (h₁ - h₂)‖ := by rw [hsplit]
    _ ≤ ‖(A₁ - A₂).adjoint h₁‖ + ‖A₂.adjoint (h₁ - h₂)‖ := norm_add_le _ _
    _ ≤ L_g * ‖x₁ - x₂‖ + (2 * M ^ 2 / ε) * ‖x₁ - x₂‖ := add_le_add hterm1 hterm2
    _ = (L_g + 2 * M ^ 2 / ε) * ‖x₁ - x₂‖ := by ring

/-- Lipschitz continuity of $\nabla r_\varepsilon$ with constant
$m (L_g + 2 M^2 / \varepsilon)$. -/
theorem lipschitz_gradient_smoothedFeatureReg {m : ℕ} {g : Fin m → E → F} {L_g M ε : ℝ}
    (hg : ∀ j : Fin m, Differentiable ℝ (g j))
    (hLg : ∀ j : Fin m, ∀ x₁ x₂ : E, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hM : ∀ j : Fin m, ∀ x : E, ‖fderiv ℝ (g j) x‖ ≤ M) (hM0 : 0 ≤ M) (hε : 0 < ε) (x₁ x₂ : E) :
    ‖gradient (smoothedFeatureReg g ε) x₁ - gradient (smoothedFeatureReg g ε) x₂‖ ≤
      (m : ℝ) * (L_g + 2 * M ^ 2 / ε) * ‖x₁ - x₂‖ := by
  have hsub :
      gradient (smoothedFeatureReg g ε) x₁ - gradient (smoothedFeatureReg g ε) x₂ =
        ∑ j : Fin m,
          (gradient (smoothedFeatureRegComp (g j) ε) x₁ -
            gradient (smoothedFeatureRegComp (g j) ε) x₂) := by
    rw [gradient_smoothedFeatureReg (fun j ↦ hg j x₁) hε,
      gradient_smoothedFeatureReg (fun j ↦ hg j x₂) hε, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gradient_smoothedFeatureRegComp (hg j x₁) hε,
      gradient_smoothedFeatureRegComp (hg j x₂) hε]
  rw [hsub]
  calc
    ‖∑ j : Fin m,
        (gradient (smoothedFeatureRegComp (g j) ε) x₁ -
          gradient (smoothedFeatureRegComp (g j) ε) x₂)‖
      ≤ ∑ j : Fin m,
          ‖gradient (smoothedFeatureRegComp (g j) ε) x₁ -
            gradient (smoothedFeatureRegComp (g j) ε) x₂‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin m, (L_g + 2 * M ^ 2 / ε) * ‖x₁ - x₂‖ :=
        Finset.sum_le_sum fun j _ ↦
          lipschitz_gradient_smoothedFeatureRegComp (hg j) (hLg j) (hM j) hM0 hε x₁ x₂
    _ = (m : ℝ) * (L_g + 2 * M ^ 2 / ε) * ‖x₁ - x₂‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Lipschitz continuity of $\nabla \phi_\varepsilon$ with constant
$L_\varepsilon = L_f + \kappa m (L_g + 2 M^2 / \varepsilon)$. -/
theorem lipschitz_gradient_smoothedObj {m : ℕ} {f : E → ℝ} {g : Fin m → E → F}
    {L_f L_g M κ ε : ℝ}
    (hf : Differentiable ℝ f)
    (hLf : ∀ x₁ x₂ : E, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖)
    (hg : ∀ j : Fin m, Differentiable ℝ (g j))
    (hLg : ∀ j : Fin m, ∀ x₁ x₂ : E, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hM : ∀ j : Fin m, ∀ x : E, ‖fderiv ℝ (g j) x‖ ≤ M) (hM0 : 0 ≤ M)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (x₁ x₂ : E) :
    ‖gradient (smoothedObj f g κ ε) x₁ - gradient (smoothedObj f g κ ε) x₂‖ ≤
      smoothedObjGradLip L_f L_g M κ m ε * ‖x₁ - x₂‖ := by
  rw [gradient_smoothedObj (hf x₁) (fun j ↦ hg j x₁) κ hε,
    gradient_smoothedObj (hf x₂) (fun j ↦ hg j x₂) κ hε]
  have hsplit :
      (gradient f x₁ + κ • gradient (smoothedFeatureReg g ε) x₁) -
          (gradient f x₂ + κ • gradient (smoothedFeatureReg g ε) x₂) =
        (gradient f x₁ - gradient f x₂) +
          κ • (gradient (smoothedFeatureReg g ε) x₁ - gradient (smoothedFeatureReg g ε) x₂) := by
    rw [smul_sub]
    abel
  rw [hsplit]
  have hreg := lipschitz_gradient_smoothedFeatureReg hg hLg hM hM0 hε x₁ x₂
  calc
    ‖(gradient f x₁ - gradient f x₂) +
        κ • (gradient (smoothedFeatureReg g ε) x₁ - gradient (smoothedFeatureReg g ε) x₂)‖
      ≤ ‖gradient f x₁ - gradient f x₂‖ +
          ‖κ • (gradient (smoothedFeatureReg g ε) x₁ - gradient (smoothedFeatureReg g ε) x₂)‖ :=
        norm_add_le _ _
    _ = ‖gradient f x₁ - gradient f x₂‖ +
          κ * ‖gradient (smoothedFeatureReg g ε) x₁ - gradient (smoothedFeatureReg g ε) x₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg hκ]
    _ ≤ L_f * ‖x₁ - x₂‖ + κ * ((m : ℝ) * (L_g + 2 * M ^ 2 / ε) * ‖x₁ - x₂‖) :=
        add_le_add (hLf x₁ x₂) (mul_le_mul_of_nonneg_left hreg hκ)
    _ = smoothedObjGradLip L_f L_g M κ m ε * ‖x₁ - x₂‖ := by
        rw [smoothedObjGradLip_apply]
        ring

/-- When $0 \le \kappa \le 1$ and $0 \le L_g$, $\nabla \phi_\varepsilon$ is Lipschitz continuous
with constant $L_f + m (L_g + 2 M^2 / \varepsilon)$. -/
theorem lipschitz_gradient_smoothedObj_of_le_one {m : ℕ} {f : E → ℝ} {g : Fin m → E → F}
    {L_f L_g M κ ε : ℝ}
    (hf : Differentiable ℝ f)
    (hLf : ∀ x₁ x₂ : E, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖)
    (hg : ∀ j : Fin m, Differentiable ℝ (g j))
    (hLg : ∀ j : Fin m, ∀ x₁ x₂ : E, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hM : ∀ j : Fin m, ∀ x : E, ‖fderiv ℝ (g j) x‖ ≤ M) (hM0 : 0 ≤ M)
    (hLg0 : 0 ≤ L_g) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 < ε) (x₁ x₂ : E) :
    ‖gradient (smoothedObj f g κ ε) x₁ - gradient (smoothedObj f g κ ε) x₂‖ ≤
      (L_f + (m : ℝ) * (L_g + 2 * M ^ 2 / ε)) * ‖x₁ - x₂‖ := by
  refine (lipschitz_gradient_smoothedObj hf hLf hg hLg hM hM0 hκ hε x₁ x₂).trans ?_
  exact mul_le_mul_of_nonneg_right (smoothedObjGradLip_le_of_le_one hLg0 hκ1 hε) (norm_nonneg _)

end HilbertLipschitz

section Descent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global quadratic descent lemma for a differentiable function on a real Hilbert space with
$L$-Lipschitz gradient. -/
theorem descent_lemma_of_lipschitz_gradient {φ : E → ℝ} {L : ℝ}
    (hφ : Differentiable ℝ φ)
    (hL : ∀ x₁ x₂ : E, ‖gradient φ x₁ - gradient φ x₂‖ ≤ L * ‖x₁ - x₂‖)
    (x y : E) :
    φ y ≤ φ x + ⟪gradient φ x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  have h := Optimization.descent_lemma_of_gradient_lipschitzOn_segment
    (f := φ) (S := Set.univ) (x := x) (d := y - x) (α := 1) (L := L)
    zero_le_one (fun _ _ ↦ trivial) (fun z _ ↦ hφ z) (fun u _ v _ ↦ hL u v)
  simpa [one_smul, add_sub_cancel] using h

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Quadratic descent inequality for the smoothed variational objective $\phi_\varepsilon$ with
constant $L_\varepsilon = L_f + \kappa m (L_g + 2 M^2 / \varepsilon)$. -/
theorem descent_lemma_smoothedObj {m : ℕ} {f : E → ℝ} {g : Fin m → E → F}
    {L_f L_g M κ ε : ℝ}
    (hf : Differentiable ℝ f)
    (hLf : ∀ x₁ x₂ : E, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖)
    (hg : ∀ j : Fin m, Differentiable ℝ (g j))
    (hLg : ∀ j : Fin m, ∀ x₁ x₂ : E, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hM : ∀ j : Fin m, ∀ x : E, ‖fderiv ℝ (g j) x‖ ≤ M) (hM0 : 0 ≤ M)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (x y : E) :
    smoothedObj f g κ ε y ≤
      smoothedObj f g κ ε x + ⟪gradient (smoothedObj f g κ ε) x, y - x⟫_ℝ +
        (smoothedObjGradLip L_f L_g M κ m ε / 2) * ‖y - x‖ ^ 2 :=
  descent_lemma_of_lipschitz_gradient
    (differentiable_smoothedObj hf hg κ hε)
    (lipschitz_gradient_smoothedObj hf hLf hg hLg hM hM0 hκ hε) x y

/-- Quadratic descent inequality for the smoothed variational objective $\phi_\varepsilon$ with
constant $L_f + m (L_g + 2 M^2 / \varepsilon)$ when $0 \le \kappa \le 1$ and $0 \le L_g$. -/
theorem descent_lemma_smoothedObj_of_le_one {m : ℕ} {f : E → ℝ} {g : Fin m → E → F}
    {L_f L_g M κ ε : ℝ}
    (hf : Differentiable ℝ f)
    (hLf : ∀ x₁ x₂ : E, ‖gradient f x₁ - gradient f x₂‖ ≤ L_f * ‖x₁ - x₂‖)
    (hg : ∀ j : Fin m, Differentiable ℝ (g j))
    (hLg : ∀ j : Fin m, ∀ x₁ x₂ : E, ‖fderiv ℝ (g j) x₁ - fderiv ℝ (g j) x₂‖ ≤ L_g * ‖x₁ - x₂‖)
    (hM : ∀ j : Fin m, ∀ x : E, ‖fderiv ℝ (g j) x‖ ≤ M) (hM0 : 0 ≤ M)
    (hLg0 : 0 ≤ L_g) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε : 0 < ε) (x y : E) :
    smoothedObj f g κ ε y ≤
      smoothedObj f g κ ε x + ⟪gradient (smoothedObj f g κ ε) x, y - x⟫_ℝ +
        ((L_f + (m : ℝ) * (L_g + 2 * M ^ 2 / ε)) / 2) * ‖y - x‖ ^ 2 :=
  descent_lemma_of_lipschitz_gradient
    (differentiable_smoothedObj hf hg κ hε)
    (lipschitz_gradient_smoothedObj_of_le_one hf hLf hg hLg hM hM0 hLg0 hκ hκ1 hε) x y

end Descent

end LipschitzAndDescent

end Papers.arxiv_2110_00715

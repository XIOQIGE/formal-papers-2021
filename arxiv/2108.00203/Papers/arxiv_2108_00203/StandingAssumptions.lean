module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Aïcha Balhag, Zaki Chbani,
   and Hassan Riahi, "Damped inertial dynamics with vanishing Tikhonov regularization: strong
   asymptotic convergence towards the minimum norm solution", arXiv:2108.00203v1 (2021),
   https://arxiv.org/abs/2108.00203 (J. Differential Equations, 2022, DOI
   https://doi.org/10.1016/j.jde.2021.12.005). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.ConvexTikhonov
public import PaperLib.Optimization.VariationalAnalysis.TikhonovTrajectory
public import Papers.arxiv_2108_00203.ParameterAnalysis
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Standing Assumptions, `(TRIGS)` Dynamics, and Preparatory Lyapunov Estimates

Foundational setup for the damped inertial dynamical system `(TRIGS)` with vanishing Tikhonov
regularization on an arbitrary real Hilbert space `H`:

1. **Standing assumptions `(\mathcal{H}_0)`**:
   - `Papers.arxiv_2108_00203.IsLipschitzOnBounded`: local Lipschitz continuity on every closed
     ball
     centered at the origin, implying global continuity (`IsLipschitzOnBounded.continuous`).
   - `Papers.arxiv_2108_00203.IsConvexC1Min`: global convexity, `C¹` regularity, and nonemptiness
     of
     the global minimizer set, together with gradient, epigraph, lower semicontinuity, and
     minimum-norm accessors.
   - `Papers.arxiv_2108_00203.IsTikhonovSchedule` (imported from
     `Papers.arxiv_2108_00203.ParameterAnalysis`): regularity, positivity, monotonicity, and
     vanishing of `\varepsilon`.
2. **Tikhonov regularized energy and minimum-norm element**:
   - `Papers.arxiv_2108_00203.trigsPhi` (`\varphi_t(x) = f(x) + (\varepsilon(t) / 2) \|x\|^2`),
     strong convexity (`strongConvexOn_trigsPhi`), `C¹` regularity (`contDiff_trigsPhi`), and
     gradient formula (`hasGradientAt_trigsPhi`, `gradient_trigsPhi`).
   - `Papers.arxiv_2108_00203.trigsTikhonovPoint` (`x_{\varepsilon(t)}`) and
     `Papers.arxiv_2108_00203.trigsMinNorm` (`x^*`), together with first-order optimality
     (`gradient_trigsPhi_trigsTikhonovPoint_eq_zero`), quadratic minimality
     (`trigsPhi_sub_trigsPhi_trigsTikhonovPoint_ge`, `isMinOn_trigsPhi_trigsTikhonovPoint`),
     norm domination (`norm_trigsTikhonovPoint_le_norm_trigsMinNorm`), and Browder–Tikhonov
     strong convergence (`tendsto_trigsTikhonovPoint_trigsMinNorm`).
3. **`(TRIGS)` dynamical system and global energy `W`**:
   - `Papers.arxiv_2108_00203.IsTrigsSol`: `C²` solution trajectories of
     `\ddot{x}(t) + \delta \sqrt{\varepsilon(t)} \dot{x}(t) + \nabla f(x(t)) +`
     `\varepsilon(t) x(t) = 0` on `[t_0, +\infty)`, with accessor lemmas.
   - `Papers.arxiv_2108_00203.trigsGlobalEnergy`: global energy
     `W(t) = \frac{1}{2} \|\dot{x}(t)\|^2 + f(x(t)) + \frac{\varepsilon(t)}{2} \|x(t)\|^2`.
4. **Lyapunov energy `E` and preparatory bounds**:
   - `Papers.arxiv_2108_00203.lyapunovVelocity` and `Papers.arxiv_2108_00203.lyapunovEnergy`,
     with
     nonnegativity and objective-gap bounds (`lyapunovEnergy_nonneg`,
     `trigsPhi_sub_le_lyapunovEnergy`).
   - Value and distance estimates (`sub_min_le_lyapunovEnergy_add`,
     `sub_sInf_le_lyapunovEnergy_add`, `norm_sub_trigsTikhonovPoint_sq_le`) and the strong
     convergence criterion (`tendsto_trigsMinNorm_of_tendsto_lyapunovEnergy_div`).
5. **Active sanity witnesses**: verification of `IsConvexC1Min`, `IsLipschitzOnBounded`,
   `IsTikhonovSchedule`, `trigsMinNorm`, and `trigsTikhonovPoint` on quadratic potentials on
   arbitrary real Hilbert spaces and on `\mathbb{R}`.

## Main declarations

* `Papers.arxiv_2108_00203.IsLipschitzOnBounded`,
  `Papers.arxiv_2108_00203.isLipschitzOnBounded_def`,
  `Papers.arxiv_2108_00203.isLipschitzOnBounded_iff`,
  `Papers.arxiv_2108_00203.IsLipschitzOnBounded.continuous`.
* `Papers.arxiv_2108_00203.IsConvexC1Min`, `Papers.arxiv_2108_00203.isConvexC1Min_def`,
  `Papers.arxiv_2108_00203.isConvexC1Min_iff`, `Papers.arxiv_2108_00203.IsConvexC1Min.convexOn`,
  `Papers.arxiv_2108_00203.IsConvexC1Min.contDiff`,
  `Papers.arxiv_2108_00203.IsConvexC1Min.continuous`,
  `Papers.arxiv_2108_00203.IsConvexC1Min.differentiable`,
  `Papers.arxiv_2108_00203.IsConvexC1Min.hasGradientAt`,
  `Papers.arxiv_2108_00203.IsConvexC1Min.continuous_gradient`,
  `Papers.arxiv_2108_00203.IsConvexC1Min.isProper`,
  `Papers.arxiv_2108_00203.IsConvexC1Min.convex_epigraph`,
  `Papers.arxiv_2108_00203.IsConvexC1Min.lowerSemicontinuous`,
  `Papers.arxiv_2108_00203.IsConvexC1Min.argminSet_nonempty`,
  `Papers.arxiv_2108_00203.IsConvexC1Min.isClosed_argminSet`,
  `Papers.arxiv_2108_00203.IsConvexC1Min.isComplete_argminSet`,
  `Papers.arxiv_2108_00203.IsConvexC1Min.convex_argminSet`,
  `Papers.arxiv_2108_00203.IsConvexC1Min.sInf_range_eq`.
* `Papers.arxiv_2108_00203.trigsPhi`, `Papers.arxiv_2108_00203.trigsPhi_def`,
  `Papers.arxiv_2108_00203.trigsPhi_apply`, `Papers.arxiv_2108_00203.strongConvexOn_trigsPhi`,
  `Papers.arxiv_2108_00203.contDiff_trigsPhi`, `Papers.arxiv_2108_00203.hasGradientAt_trigsPhi`,
  `Papers.arxiv_2108_00203.gradient_trigsPhi`.
* `Papers.arxiv_2108_00203.trigsTikhonovPoint`,
  `Papers.arxiv_2108_00203.trigsTikhonovPoint_def`,
  `Papers.arxiv_2108_00203.trigsTikhonovPoint_apply`, `Papers.arxiv_2108_00203.trigsMinNorm`,
  `Papers.arxiv_2108_00203.trigsMinNorm_def`,
  `Papers.arxiv_2108_00203.trigsMinNorm_mem_argminSet`,
  `Papers.arxiv_2108_00203.isMinOn_trigsMinNorm`,
  `Papers.arxiv_2108_00203.norm_trigsMinNorm_le`,
  `Papers.arxiv_2108_00203.sInf_range_eq_trigsMinNorm`,
  `Papers.arxiv_2108_00203.gradient_trigsPhi_trigsTikhonovPoint_eq_zero`,
  `Papers.arxiv_2108_00203.trigsPhi_sub_trigsPhi_trigsTikhonovPoint_ge`,
  `Papers.arxiv_2108_00203.isMinOn_trigsPhi_trigsTikhonovPoint`,
  `Papers.arxiv_2108_00203.norm_trigsTikhonovPoint_le_norm_trigsMinNorm`,
  `Papers.arxiv_2108_00203.tendsto_trigsTikhonovPoint_trigsMinNorm`.
* `Papers.arxiv_2108_00203.IsTrigsSol`, `Papers.arxiv_2108_00203.isTrigsSol_def`,
  `Papers.arxiv_2108_00203.isTrigsSol_iff`,
  `Papers.arxiv_2108_00203.IsTrigsSol.hasDerivWithinAt`,
  `Papers.arxiv_2108_00203.IsTrigsSol.hasDerivWithinAt'`,
  `Papers.arxiv_2108_00203.IsTrigsSol.ode_eq`,
  `Papers.arxiv_2108_00203.IsTrigsSol.continuousOn`,
  `Papers.arxiv_2108_00203.IsTrigsSol.continuousOn'`.
* `Papers.arxiv_2108_00203.trigsGlobalEnergy`, `Papers.arxiv_2108_00203.trigsGlobalEnergy_def`,
  `Papers.arxiv_2108_00203.trigsGlobalEnergy_apply`,
  `Papers.arxiv_2108_00203.trigsGlobalEnergy_eq_half_norm_sq_add_trigsPhi`.
* `Papers.arxiv_2108_00203.lyapunovVelocity`, `Papers.arxiv_2108_00203.lyapunovVelocity_def`,
  `Papers.arxiv_2108_00203.lyapunovVelocity_apply`, `Papers.arxiv_2108_00203.lyapunovEnergy`,
  `Papers.arxiv_2108_00203.lyapunovEnergy_def`, `Papers.arxiv_2108_00203.lyapunovEnergy_apply`,
  `Papers.arxiv_2108_00203.trigsPhi_sub_le_lyapunovEnergy`,
  `Papers.arxiv_2108_00203.lyapunovEnergy_nonneg`.
* `Papers.arxiv_2108_00203.sub_min_le_lyapunovEnergy_add`,
  `Papers.arxiv_2108_00203.sub_sInf_le_lyapunovEnergy_add`,
  `Papers.arxiv_2108_00203.norm_sub_trigsTikhonovPoint_sq_le`,
  `Papers.arxiv_2108_00203.tendsto_trigsMinNorm_of_tendsto_lyapunovEnergy_div`.
* `Papers.arxiv_2108_00203.isConvexC1Min_half_norm_sub_sq`,
  `Papers.arxiv_2108_00203.isLipschitzOnBounded_grad_half_norm_sub_sq`,
  `Papers.arxiv_2108_00203.trigsMinNorm_half_norm_sub_sq`,
  `Papers.arxiv_2108_00203.trigsTikhonovPoint_half_norm_sub_sq`,
  `Papers.arxiv_2108_00203.isConvexC1Min_half_sq_sub_one_real`,
  `Papers.arxiv_2108_00203.isLipschitzOnBounded_grad_half_sq_sub_one_real`,
  `Papers.arxiv_2108_00203.trigsMinNorm_half_sq_sub_one_real`,
  `Papers.arxiv_2108_00203.exists_nontrivial_trigsStanding_witness`.

## Source correspondence

* `ABCR_Strong_Tikhonov_July_30_2021-JDE.tex`:
  - Standing assumptions `(\mathcal{H}_0)` (lines 239–245): `IsLipschitzOnBounded`,
    `IsConvexC1Min`, `IsTikhonovSchedule`.
  - `(TRIGS)` dynamical system (`\eqref{1}`, `\eqref{DynSys-1}`, lines 235, 278, 435–437,
    1204–1214): `IsTrigsSol`, `trigsGlobalEnergy`.
  - Regularized objective and Tikhonov properties (`\eqref{phi}`, `\eqref{opt}`, `\eqref{2a}`,
    `\eqref{2b}`, lines 271–273, 441–458): `trigsPhi`, `trigsTikhonovPoint`, `trigsMinNorm`,
    `gradient_trigsPhi_trigsTikhonovPoint_eq_zero`,
    `trigsPhi_sub_trigsPhi_trigsTikhonovPoint_ge`, `isMinOn_trigsPhi_trigsTikhonovPoint`,
    `norm_trigsTikhonovPoint_le_norm_trigsMinNorm`, `tendsto_trigsTikhonovPoint_trigsMinNorm`.
  - Lyapunov energy (`\eqref{3}`, `\eqref{3b}`, lines 461–468): `lyapunovVelocity`,
    `lyapunovEnergy`.
  - Preparatory Lemma `\label{lem-basic}` (`\eqref{keybb}`, `\eqref{est:basic1}`,
    lines 473–519): `sub_min_le_lyapunovEnergy_add`, `sub_sInf_le_lyapunovEnergy_add`,
    `norm_sub_trigsTikhonovPoint_sq_le`, `tendsto_trigsMinNorm_of_tendsto_lyapunovEnergy_div`.

## Formalization Notes

None.
-/

public noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2108_00203

/-! ### Standing assumptions `(ℋ₀)` -/

section LipschitzOnBounded

/-- A map `g : H → H` on a normed group is *Lipschitz on bounded sets* if on every closed ball
`Metric.closedBall (0 : H) R` it admits a nonnegative Lipschitz constant `L`. -/
@[expose] def IsLipschitzOnBounded {H : Type*} [NormedAddCommGroup H] (g : H → H) : Prop :=
  ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧
    ∀ x ∈ Metric.closedBall (0 : H) R, ∀ y ∈ Metric.closedBall (0 : H) R,
      ‖g x - g y‖ ≤ L * ‖x - y‖

/-- Defining equality for `Papers.arxiv_2108_00203.IsLipschitzOnBounded`. -/
theorem isLipschitzOnBounded_def {H : Type*} [NormedAddCommGroup H] (g : H → H) :
    IsLipschitzOnBounded g =
      (∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧
        ∀ x ∈ Metric.closedBall (0 : H) R, ∀ y ∈ Metric.closedBall (0 : H) R,
          ‖g x - g y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Characterization of `Papers.arxiv_2108_00203.IsLipschitzOnBounded`. -/
@[simp, grind =]
theorem isLipschitzOnBounded_iff {H : Type*} [NormedAddCommGroup H] {g : H → H} :
    IsLipschitzOnBounded g ↔
      ∀ R : ℝ, ∃ L : ℝ, 0 ≤ L ∧
        ∀ x ∈ Metric.closedBall (0 : H) R, ∀ y ∈ Metric.closedBall (0 : H) R,
          ‖g x - g y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

namespace IsLipschitzOnBounded

/-- Every map that is Lipschitz on bounded closed balls centered at `0` is globally continuous. -/
theorem continuous {H : Type*} [NormedAddCommGroup H] {g : H → H}
    (hg : IsLipschitzOnBounded g) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨L, hL, hlip⟩ := (isLipschitzOnBounded_iff.mp hg) (‖x‖ + 1)
  have hlipOn : LipschitzOnWith L.toNNReal g (Metric.closedBall (0 : H) (‖x‖ + 1)) := by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using hlip u hu v hv
  have hmem : Metric.closedBall (0 : H) (‖x‖ + 1) ∈ 𝓝 x :=
    Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (by linarith))
  exact hlipOn.continuousOn.continuousAt hmem

end IsLipschitzOnBounded

end LipschitzOnBounded

section ConvexC1Min

section Core

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Standing objective regularity: `f : H → ℝ` is globally convex on `Set.univ`, of class `C¹`,
and attains its global minimum (`argminSet` is nonempty). -/
@[expose] def IsConvexC1Min (f : H → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ ContDiff ℝ 1 f ∧
    (ConvexTikhonov.argminSet (fun x ↦ (f x : EReal))).Nonempty

/-- Defining equality for `Papers.arxiv_2108_00203.IsConvexC1Min`. -/
theorem isConvexC1Min_def (f : H → ℝ) :
    IsConvexC1Min f =
      (ConvexOn ℝ Set.univ f ∧ ContDiff ℝ 1 f ∧
        (ConvexTikhonov.argminSet (fun x ↦ (f x : EReal))).Nonempty) :=
  rfl

/-- Characterization of `Papers.arxiv_2108_00203.IsConvexC1Min`. -/
@[simp, grind =]
theorem isConvexC1Min_iff {f : H → ℝ} :
    IsConvexC1Min f ↔
      ConvexOn ℝ Set.univ f ∧ ContDiff ℝ 1 f ∧
        (ConvexTikhonov.argminSet (fun x ↦ (f x : EReal))).Nonempty :=
  Iff.rfl

namespace IsConvexC1Min

/-- Global convexity of an objective satisfying `IsConvexC1Min`. -/
theorem convexOn {f : H → ℝ} (hf : IsConvexC1Min f) : ConvexOn ℝ Set.univ f :=
  (isConvexC1Min_iff.mp hf).1

/-- `C¹` regularity of an objective satisfying `IsConvexC1Min`. -/
theorem contDiff {f : H → ℝ} (hf : IsConvexC1Min f) : ContDiff ℝ 1 f :=
  (isConvexC1Min_iff.mp hf).2.1

/-- Global continuity of an objective satisfying `IsConvexC1Min`. -/
theorem continuous {f : H → ℝ} (hf : IsConvexC1Min f) : Continuous f :=
  hf.contDiff.continuous

/-- Global differentiability of an objective satisfying `IsConvexC1Min`. -/
theorem differentiable {f : H → ℝ} (hf : IsConvexC1Min f) : Differentiable ℝ f :=
  hf.contDiff.differentiable_one

/-- Nonemptiness of the global minimizer set for `f` satisfying `IsConvexC1Min`. -/
theorem argminSet_nonempty {f : H → ℝ} (hf : IsConvexC1Min f) :
    (ConvexTikhonov.argminSet (fun x ↦ (f x : EReal))).Nonempty :=
  (isConvexC1Min_iff.mp hf).2.2

/-- Extended-real properness of `x ↦ (f x : EReal)` for `f` satisfying `IsConvexC1Min`. -/
theorem isProper {f : H → ℝ} (hf : IsConvexC1Min f) :
    TauCeti.IsProper (fun x ↦ (f x : EReal)) := by
  obtain ⟨x₀, -⟩ := hf.argminSet_nonempty
  exact TauCeti.isProper_iff.mpr
    ⟨fun x ↦ EReal.coe_ne_bot (f x), ⟨x₀, EReal.coe_ne_top (f x₀)⟩⟩

/-- Convexity of the real epigraph of `x ↦ (f x : EReal)` for `f` satisfying `IsConvexC1Min`. -/
theorem convex_epigraph {f : H → ℝ} (hf : IsConvexC1Min f) :
    Convex ℝ {p : H × ℝ | ((f p.1 : ℝ) : EReal) ≤ p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hcomb := hf.convexOn.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hcomb
  linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

/-- Lower semicontinuity of `x ↦ (f x : EReal)` for `f` satisfying `IsConvexC1Min`. -/
theorem lowerSemicontinuous {f : H → ℝ} (hf : IsConvexC1Min f) :
    LowerSemicontinuous (fun x ↦ (f x : EReal)) :=
  (continuous_coe_real_ereal.comp hf.continuous).lowerSemicontinuous

/-- Closedness of the global minimizer set for `f` satisfying `IsConvexC1Min`. -/
theorem isClosed_argminSet {f : H → ℝ} (hf : IsConvexC1Min f) :
    IsClosed (ConvexTikhonov.argminSet (fun x ↦ (f x : EReal))) :=
  ConvexTikhonov.isClosed_argminSet hf.lowerSemicontinuous

/-- Convexity of the global minimizer set for `f` satisfying `IsConvexC1Min`. -/
theorem convex_argminSet {f : H → ℝ} (hf : IsConvexC1Min f) :
    Convex ℝ (ConvexTikhonov.argminSet (fun x ↦ (f x : EReal))) :=
  ConvexTikhonov.convex_argminSet hf.convex_epigraph

end IsConvexC1Min

end Core

section Complete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace IsConvexC1Min

/-- Pointwise gradient characterization for an objective satisfying `IsConvexC1Min`. -/
theorem hasGradientAt {f : H → ℝ} (hf : IsConvexC1Min f) (x : H) :
    HasGradientAt f (gradient f x) x :=
  (hf.differentiable x).hasGradientAt

/-- Continuity of the gradient field of an objective satisfying `IsConvexC1Min`. -/
theorem continuous_gradient {f : H → ℝ} (hf : IsConvexC1Min f) : Continuous (gradient f) := by
  have hcont_fderiv : Continuous (fderiv ℝ f) := hf.contDiff.continuous_fderiv one_ne_zero
  have hcont_dual : Continuous (fun x ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f x)) :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp hcont_fderiv
  refine hcont_dual.congr fun x ↦ ?_
  rw [← toDual_gradient (𝕜 := ℝ) (f := f) (x := x), LinearIsometryEquiv.symm_apply_apply]

/-- Completeness of the global minimizer set for `f` satisfying `IsConvexC1Min`. -/
theorem isComplete_argminSet {f : H → ℝ} (hf : IsConvexC1Min f) :
    IsComplete (ConvexTikhonov.argminSet (fun x ↦ (f x : EReal))) :=
  ConvexTikhonov.isComplete_argminSet hf.lowerSemicontinuous

/-- Equality between `sInf (Set.range f)` and the value of `f` at its minimum-norm minimizer. -/
theorem sInf_range_eq {f : H → ℝ} (hf : IsConvexC1Min f) :
    sInf (Set.range f) = f (ConvexTikhonov.minNormArgmin (fun x ↦ (f x : EReal))) := by
  have hmem : ConvexTikhonov.minNormArgmin (fun x ↦ (f x : EReal)) ∈
      ConvexTikhonov.argminSet (fun x ↦ (f x : EReal)) :=
    ConvexTikhonov.minNormArgmin_mem hf.argminSet_nonempty hf.isComplete_argminSet
      hf.convex_argminSet
  have hmin : IsMinOn f Set.univ (ConvexTikhonov.minNormArgmin (fun x ↦ (f x : EReal))) :=
    ConvexTikhonov.mem_argminSet_coe_iff.mp hmem
  refine IsLeast.csInf_eq ⟨Set.mem_range_self _, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact hmin (Set.mem_univ y)

end IsConvexC1Min

end Complete

end ConvexC1Min

/-! ### Tikhonov regularized objective and minimum-norm element -/

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : H) : InnerProductSpace.toDual ℝ H v = innerSL ℝ v := by
  ext w
  simp

private lemma isProper_and_epigraph_of_convex_continuous {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f) :
    TauCeti.IsProper (fun x ↦ (f x : EReal)) ∧
      Convex ℝ {p : H × ℝ | ((f p.1 : ℝ) : EReal) ≤ p.2} ∧
      LowerSemicontinuous (fun x ↦ (f x : EReal)) := by
  refine ⟨TauCeti.isProper_coe f, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous⟩
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
  have hcomb := hconv.2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) ha hb hab
  simp only [smul_eq_mul] at hcomb
  linarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]

section TikhonovObjective

/-- The time-dependent Tikhonov regularized objective
`\varphi_t(x) = f(x) + \frac{\varepsilon(t)}{2} \|x\|^2`. -/
@[expose] def trigsPhi {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) (ε : ℝ → ℝ) (t : ℝ)
    (x : H) : ℝ :=
  f x + ε t / 2 * ‖x‖ ^ 2

/-- Function-level defining formula for `Papers.arxiv_2108_00203.trigsPhi`. -/
theorem trigsPhi_def {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) (ε : ℝ → ℝ) (t : ℝ) :
    trigsPhi f ε t = fun x ↦ f x + ε t / 2 * ‖x‖ ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2108_00203.trigsPhi`. -/
@[simp, grind =]
theorem trigsPhi_apply {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) (ε : ℝ → ℝ) (t : ℝ)
    (x : H) :
    trigsPhi f ε t x = f x + ε t / 2 * ‖x‖ ^ 2 :=
  rfl

/-- Strong convexity of `trigsPhi f ε t` with modulus `ε t` when `f` is convex on `Set.univ`. -/
theorem strongConvexOn_trigsPhi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f) (ε : ℝ → ℝ) (t : ℝ) :
    StrongConvexOn Set.univ (ε t) (trigsPhi f ε t) := by
  rw [strongConvexOn_iff_convex]
  simpa only [trigsPhi_def, add_sub_cancel_right] using hf

/-- `C¹` regularity of `trigsPhi f ε t` when `f` is of class `C¹`. -/
theorem contDiff_trigsPhi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : H → ℝ} (hf : ContDiff ℝ 1 f) (ε : ℝ → ℝ) (t : ℝ) :
    ContDiff ℝ 1 (trigsPhi f ε t) := by
  rw [trigsPhi_def]
  exact hf.add (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- Gradient relation `HasGradientAt (trigsPhi f ε t) (gradient f x + ε t • x) x` at any point
where `f` is differentiable. -/
theorem hasGradientAt_trigsPhi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {x : H} (ε : ℝ → ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    HasGradientAt (trigsPhi f ε t) (gradient f x + ε t • x) x := by
  have hquad_raw : HasFDerivAt (fun y : H ↦ ε t / 2 * ‖y‖ ^ 2)
      ((ε t / 2) • (2 • innerSL ℝ x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (ε t / 2)
  have hquad : HasFDerivAt (fun y : H ↦ ε t / 2 * ‖y‖ ^ 2) (innerSL ℝ (ε t • x)) x := by
    refine hquad_raw.congr_fderiv ?_
    ext v
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
      real_inner_smul_left]
    ring
  have hsum : HasFDerivAt (trigsPhi f ε t)
      (InnerProductSpace.toDual ℝ H (gradient f x + ε t • x)) x := by
    rw [map_add, toDual_eq_innerSL, toDual_eq_innerSL]
    have hfd : HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
      simpa only [toDual_eq_innerSL] using hf.hasGradientAt.hasFDerivAt
    exact hfd.add hquad
  exact hasGradientAt_iff_hasFDerivAt.mpr hsum

/-- Explicit gradient formula `gradient (trigsPhi f ε t) x = gradient f x + ε t • x` at any
point where `f` is differentiable. -/
theorem gradient_trigsPhi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {x : H} (ε : ℝ → ℝ) (t : ℝ)
    (hf : DifferentiableAt ℝ f x) :
    gradient (trigsPhi f ε t) x = gradient f x + ε t • x :=
  (hasGradientAt_trigsPhi ε t hf).gradient

end TikhonovObjective

section TikhonovCurve

/-- The Tikhonov regularized trajectory
`x_{\varepsilon(t)} = \mathrm{argmin}_{\mathcal H} \varphi_t`. -/
@[expose] def trigsTikhonovPoint {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) (ε : ℝ → ℝ)
    (t : ℝ) : H :=
  ConvexTikhonov.tikhonovPoint (fun x ↦ (f x : EReal)) (ε t)

/-- Function-level defining formula for `Papers.arxiv_2108_00203.trigsTikhonovPoint`. -/
theorem trigsTikhonovPoint_def {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) (ε : ℝ → ℝ) :
    trigsTikhonovPoint f ε = fun t ↦ ConvexTikhonov.tikhonovPoint (fun x ↦ (f x : EReal)) (ε t) :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2108_00203.trigsTikhonovPoint`. -/
@[simp, grind =]
theorem trigsTikhonovPoint_apply {H : Type*} [NormedAddCommGroup H] (f : H → ℝ) (ε : ℝ → ℝ)
    (t : ℝ) :
    trigsTikhonovPoint f ε t = ConvexTikhonov.tikhonovPoint (fun x ↦ (f x : EReal)) (ε t) :=
  rfl

/-- The minimum-norm global minimizer `x^* = \mathrm{proj}_{\mathrm{argmin} f} 0`. -/
@[expose] def trigsMinNorm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) : H :=
  ConvexTikhonov.minNormArgmin (fun x ↦ (f x : EReal))

/-- Defining formula for `Papers.arxiv_2108_00203.trigsMinNorm`. -/
theorem trigsMinNorm_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) :
    trigsMinNorm f = ConvexTikhonov.minNormArgmin (fun x ↦ (f x : EReal)) :=
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under `IsConvexC1Min f`, `trigsMinNorm f` belongs to the global minimizer set of `f`. -/
theorem trigsMinNorm_mem_argminSet {f : H → ℝ} (hf : IsConvexC1Min f) :
    trigsMinNorm f ∈ ConvexTikhonov.argminSet (fun x ↦ (f x : EReal)) := by
  rw [trigsMinNorm_def]
  exact ConvexTikhonov.minNormArgmin_mem hf.argminSet_nonempty hf.isComplete_argminSet
    hf.convex_argminSet

/-- Under `IsConvexC1Min f`, `trigsMinNorm f` globally minimizes `f` on `Set.univ`. -/
theorem isMinOn_trigsMinNorm {f : H → ℝ} (hf : IsConvexC1Min f) :
    IsMinOn f Set.univ (trigsMinNorm f) :=
  ConvexTikhonov.mem_argminSet_coe_iff.mp (trigsMinNorm_mem_argminSet hf)

/-- Under `IsConvexC1Min f`, `trigsMinNorm f` has minimum norm among all global minimizers of `f`.
-/
theorem norm_trigsMinNorm_le {f : H → ℝ} (hf : IsConvexC1Min f) {y : H}
    (hy : IsMinOn f Set.univ y) :
    ‖trigsMinNorm f‖ ≤ ‖y‖ := by
  rw [trigsMinNorm_def]
  exact ConvexTikhonov.norm_minNormArgmin_le hf.isComplete_argminSet hf.convex_argminSet
    (ConvexTikhonov.mem_argminSet_coe_iff.mpr hy)

/-- Equality `sInf (Set.range f) = f (trigsMinNorm f)` under `IsConvexC1Min f`. -/
theorem sInf_range_eq_trigsMinNorm {f : H → ℝ} (hf : IsConvexC1Min f) :
    sInf (Set.range f) = f (trigsMinNorm f) := by
  rw [trigsMinNorm_def]
  exact hf.sInf_range_eq

/-- First-order optimality condition at `trigsTikhonovPoint f ε t`: when `0 < ε t`,
`\nabla f(x_{\varepsilon(t)}) + \varepsilon(t) x_{\varepsilon(t)} = 0`. -/
theorem gradient_trigsPhi_trigsTikhonovPoint_eq_zero {f : H → ℝ} {ε : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdiff : Differentiable ℝ f) {t : ℝ} (hε : 0 < ε t) :
    gradient f (trigsTikhonovPoint f ε t) + ε t • trigsTikhonovPoint f ε t = 0 := by
  rw [trigsTikhonovPoint_apply]
  exact ConvexTikhonov.grad_add_smul_tikhonovPoint_eq_zero hconv
    (fun x ↦ (hdiff x).hasGradientAt) hε

/-- Strong quadratic minimality gap for `trigsPhi f ε t` at `trigsTikhonovPoint f ε t` when
`0 < ε t`. -/
theorem trigsPhi_sub_trigsPhi_trigsTikhonovPoint_ge {f : H → ℝ} {ε : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f) {t : ℝ} (hε : 0 < ε t) (x : H) :
    ε t / 2 * ‖x - trigsTikhonovPoint f ε t‖ ^ 2 ≤
      trigsPhi f ε t x - trigsPhi f ε t (trigsTikhonovPoint f ε t) := by
  obtain ⟨hprop, hepi, hlsc⟩ := isProper_and_epigraph_of_convex_continuous hconv hcont
  have hval := ConvexTikhonov.tikhonovValue_add_half_mul_norm_sub_sq_le hprop hepi hlsc hε
    (EReal.coe_ne_top (f x))
  rw [ConvexTikhonov.tikhonovValue_eq_toReal_add_half_mul_norm_sq hprop hepi hlsc hε,
    EReal.toReal_coe, EReal.toReal_coe] at hval
  simp only [trigsPhi_apply, trigsTikhonovPoint_apply]
  linarith

/-- Global minimality of `trigsTikhonovPoint f ε t` for `trigsPhi f ε t` when `0 < ε t`. -/
theorem isMinOn_trigsPhi_trigsTikhonovPoint {f : H → ℝ} {ε : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f) {t : ℝ} (hε : 0 < ε t) :
    IsMinOn (trigsPhi f ε t) Set.univ (trigsTikhonovPoint f ε t) := by
  intro x _
  have hge := trigsPhi_sub_trigsPhi_trigsTikhonovPoint_ge hconv hcont hε x
  have hnonneg : 0 ≤ ε t / 2 * ‖x - trigsTikhonovPoint f ε t‖ ^ 2 := by positivity
  exact sub_nonneg.mp (hnonneg.trans hge)

/-- Uniform norm domination `‖trigsTikhonovPoint f ε t‖ ≤ ‖trigsMinNorm f‖` when `0 < ε t`. -/
theorem norm_trigsTikhonovPoint_le_norm_trigsMinNorm {f : H → ℝ} (hf : IsConvexC1Min f)
    {ε : ℝ → ℝ} {t : ℝ} (hε : 0 < ε t) :
    ‖trigsTikhonovPoint f ε t‖ ≤ ‖trigsMinNorm f‖ := by
  rw [trigsTikhonovPoint_apply, trigsMinNorm_def]
  exact ConvexTikhonov.norm_tikhonovPoint_le_norm_minNormArgmin hf.isProper hf.convex_epigraph
    hf.lowerSemicontinuous hf.argminSet_nonempty hε

/-- Strong Browder–Tikhonov convergence along any Tikhonov schedule: `trigsTikhonovPoint f ε t`
converges strongly in `H` to `trigsMinNorm f` as `t → +∞`. -/
theorem tendsto_trigsTikhonovPoint_trigsMinNorm {f : H → ℝ} (hf : IsConvexC1Min f)
    {ε : ℝ → ℝ} {t₀ : ℝ} (hε : IsTikhonovSchedule ε t₀) :
    Tendsto (trigsTikhonovPoint f ε) atTop (𝓝 (trigsMinNorm f)) := by
  have hε_gt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε.tendsto, eventually_atTop.mpr ⟨t₀, fun t ht ↦ hε.pos ht⟩⟩
  rw [trigsTikhonovPoint_def, trigsMinNorm_def]
  exact ConvexTikhonov.tendsto_tikhonovPoint_comp hf.isProper hf.convex_epigraph
    hf.lowerSemicontinuous hf.argminSet_nonempty hε_gt

end TikhonovCurve

/-! ### `(TRIGS)` dynamical system and global energy `W` -/

section TrigsSol

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A trajectory `x : ℝ → H` with velocity `x'` and acceleration `x''` solves the `(TRIGS)`
second-order ODE
`\ddot{x}(t) + \delta \sqrt{\varepsilon(t)} \dot{x}(t) + \nabla f(x(t)) + \varepsilon(t) x(t) = 0`
on `[t_0, +\infty)`. -/
@[expose] def IsTrigsSol (f : H → ℝ) (ε : ℝ → ℝ) (δ : ℝ) (x x' x'' : ℝ → H)
    (t₀ : ℝ) : Prop :=
  (∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
    (∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) ∧
    ∀ t ≥ t₀, x'' t + (δ * Real.sqrt (ε t)) • x' t + gradient f (x t) + ε t • x t = 0

/-- Defining equality for `Papers.arxiv_2108_00203.IsTrigsSol`. -/
theorem isTrigsSol_def (f : H → ℝ) (ε : ℝ → ℝ) (δ : ℝ) (x x' x'' : ℝ → H) (t₀ : ℝ) :
    IsTrigsSol f ε δ x x' x'' t₀ =
      ((∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
        (∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) ∧
        ∀ t ≥ t₀,
          x'' t + (δ * Real.sqrt (ε t)) • x' t + gradient f (x t) + ε t • x t = 0) :=
  rfl

/-- Characterization of `Papers.arxiv_2108_00203.IsTrigsSol`. -/
@[simp, grind =]
theorem isTrigsSol_iff {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ} :
    IsTrigsSol f ε δ x x' x'' t₀ ↔
      (∀ t ≥ t₀, HasDerivWithinAt x (x' t) (Set.Ici t₀) t) ∧
        (∀ t ≥ t₀, HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t) ∧
        ∀ t ≥ t₀,
          x'' t + (δ * Real.sqrt (ε t)) • x' t + gradient f (x t) + ε t • x t = 0 :=
  Iff.rfl

namespace IsTrigsSol

/-- First-order differentiability of `x` within `[t₀, +∞)` along a `(TRIGS)` solution. -/
theorem hasDerivWithinAt {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ}
    (h : IsTrigsSol f ε δ x x' x'' t₀) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt x (x' t) (Set.Ici t₀) t :=
  (isTrigsSol_iff.mp h).1 t ht

/-- Second-order differentiability of `x'` within `[t₀, +∞)` along a `(TRIGS)` solution. -/
theorem hasDerivWithinAt' {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ}
    (h : IsTrigsSol f ε δ x x' x'' t₀) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt x' (x'' t) (Set.Ici t₀) t :=
  (isTrigsSol_iff.mp h).2.1 t ht

/-- Pointwise `(TRIGS)` differential equation satisfied along `[t₀, +∞)`. -/
theorem ode_eq {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ}
    (h : IsTrigsSol f ε δ x x' x'' t₀) {t : ℝ} (ht : t₀ ≤ t) :
    x'' t + (δ * Real.sqrt (ε t)) • x' t + gradient f (x t) + ε t • x t = 0 :=
  (isTrigsSol_iff.mp h).2.2 t ht

/-- Continuity of `x` on `[t₀, +∞)` along a `(TRIGS)` solution. -/
theorem continuousOn {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ}
    (h : IsTrigsSol f ε δ x x' x'' t₀) : ContinuousOn x (Set.Ici t₀) :=
  fun _ ht ↦ (h.hasDerivWithinAt ht).continuousWithinAt

/-- Continuity of the velocity `x'` on `[t₀, +∞)` along a `(TRIGS)` solution. -/
theorem continuousOn' {f : H → ℝ} {ε : ℝ → ℝ} {δ : ℝ} {x x' x'' : ℝ → H} {t₀ : ℝ}
    (h : IsTrigsSol f ε δ x x' x'' t₀) : ContinuousOn x' (Set.Ici t₀) :=
  fun _ ht ↦ (h.hasDerivWithinAt' ht).continuousWithinAt

end IsTrigsSol

end TrigsSol

section GlobalEnergy

variable {H : Type*} [NormedAddCommGroup H]

/-- The global energy functional
`W(t) = \frac{1}{2} \|\dot{x}(t)\|^2 + f(x(t)) + \frac{\varepsilon(t)}{2} \|x(t)\|^2`
associated with `(TRIGS)`. -/
@[expose] def trigsGlobalEnergy (f : H → ℝ) (ε : ℝ → ℝ) (x x' : ℝ → H) (t : ℝ) : ℝ :=
  1 / 2 * ‖x' t‖ ^ 2 + f (x t) + ε t / 2 * ‖x t‖ ^ 2

/-- Function-level defining formula for `Papers.arxiv_2108_00203.trigsGlobalEnergy`. -/
theorem trigsGlobalEnergy_def (f : H → ℝ) (ε : ℝ → ℝ) (x x' : ℝ → H) :
    trigsGlobalEnergy f ε x x' =
      fun t ↦ 1 / 2 * ‖x' t‖ ^ 2 + f (x t) + ε t / 2 * ‖x t‖ ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2108_00203.trigsGlobalEnergy`. -/
@[simp, grind =]
theorem trigsGlobalEnergy_apply (f : H → ℝ) (ε : ℝ → ℝ) (x x' : ℝ → H) (t : ℝ) :
    trigsGlobalEnergy f ε x x' t = 1 / 2 * ‖x' t‖ ^ 2 + f (x t) + ε t / 2 * ‖x t‖ ^ 2 :=
  rfl

/-- Decomposition `W(t) = \frac{1}{2} \|\dot{x}(t)\|^2 + \varphi_t(x(t))`. -/
theorem trigsGlobalEnergy_eq_half_norm_sq_add_trigsPhi (f : H → ℝ) (ε : ℝ → ℝ) (x x' : ℝ → H)
    (t : ℝ) :
    trigsGlobalEnergy f ε x x' t = 1 / 2 * ‖x' t‖ ^ 2 + trigsPhi f ε t (x t) := by
  rw [trigsGlobalEnergy_apply, trigsPhi_apply, add_assoc]

end GlobalEnergy

/-! ### Lyapunov energy `E` and preparatory Lemma -/

section LyapunovEnergy

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The shifted velocity vector
`v(t) = \tau(t) (x(t) - x_{\varepsilon(t)}) + \dot{x}(t)` entering the Lyapunov functional. -/
@[expose] def lyapunovVelocity (f : H → ℝ) (ε : ℝ → ℝ) (τ : ℝ → ℝ) (x x' : ℝ → H)
    (t : ℝ) : H :=
  τ t • (x t - trigsTikhonovPoint f ε t) + x' t

/-- Function-level defining formula for `Papers.arxiv_2108_00203.lyapunovVelocity`. -/
theorem lyapunovVelocity_def (f : H → ℝ) (ε : ℝ → ℝ) (τ : ℝ → ℝ) (x x' : ℝ → H) :
    lyapunovVelocity f ε τ x x' =
      fun t ↦ τ t • (x t - trigsTikhonovPoint f ε t) + x' t :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2108_00203.lyapunovVelocity`. -/
@[simp, grind =]
theorem lyapunovVelocity_apply (f : H → ℝ) (ε : ℝ → ℝ) (τ : ℝ → ℝ) (x x' : ℝ → H) (t : ℝ) :
    lyapunovVelocity f ε τ x x' t = τ t • (x t - trigsTikhonovPoint f ε t) + x' t :=
  rfl

/-- The Lyapunov energy functional
`E(t) = (\varphi_t(x(t)) - \varphi_t(x_{\varepsilon(t)})) + \frac{1}{2} \|v(t)\|^2`. -/
@[expose] def lyapunovEnergy (f : H → ℝ) (ε : ℝ → ℝ) (τ : ℝ → ℝ) (x x' : ℝ → H)
    (t : ℝ) : ℝ :=
  (trigsPhi f ε t (x t) - trigsPhi f ε t (trigsTikhonovPoint f ε t)) +
    (1 / 2 : ℝ) * ‖lyapunovVelocity f ε τ x x' t‖ ^ 2

/-- Function-level defining formula for `Papers.arxiv_2108_00203.lyapunovEnergy`. -/
theorem lyapunovEnergy_def (f : H → ℝ) (ε : ℝ → ℝ) (τ : ℝ → ℝ) (x x' : ℝ → H) :
    lyapunovEnergy f ε τ x x' =
      fun t ↦ (trigsPhi f ε t (x t) - trigsPhi f ε t (trigsTikhonovPoint f ε t)) +
        (1 / 2 : ℝ) * ‖lyapunovVelocity f ε τ x x' t‖ ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2108_00203.lyapunovEnergy`. -/
@[simp, grind =]
theorem lyapunovEnergy_apply (f : H → ℝ) (ε : ℝ → ℝ) (τ : ℝ → ℝ) (x x' : ℝ → H) (t : ℝ) :
    lyapunovEnergy f ε τ x x' t =
      (trigsPhi f ε t (x t) - trigsPhi f ε t (trigsTikhonovPoint f ε t)) +
        (1 / 2 : ℝ) * ‖lyapunovVelocity f ε τ x x' t‖ ^ 2 :=
  rfl

/-- The regularized objective gap is bounded above by the Lyapunov energy `E(t)`. -/
theorem trigsPhi_sub_le_lyapunovEnergy (f : H → ℝ) (ε : ℝ → ℝ) (τ : ℝ → ℝ) (x x' : ℝ → H)
    (t : ℝ) :
    trigsPhi f ε t (x t) - trigsPhi f ε t (trigsTikhonovPoint f ε t) ≤
      lyapunovEnergy f ε τ x x' t := by
  rw [lyapunovEnergy_apply]
  linarith [sq_nonneg ‖lyapunovVelocity f ε τ x x' t‖]

end LyapunovEnergy

section BasicLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Nonnegativity of `lyapunovEnergy f ε τ x x' t` when `f` is convex and continuous and
`0 < ε t`. -/
theorem lyapunovEnergy_nonneg {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f)
    {ε : ℝ → ℝ} (τ : ℝ → ℝ) (x x' : ℝ → H) {t : ℝ} (hε : 0 < ε t) :
    0 ≤ lyapunovEnergy f ε τ x x' t := by
  have hmin := isMinOn_trigsPhi_trigsTikhonovPoint hconv hcont hε (Set.mem_univ (x t))
  have hgap : 0 ≤ trigsPhi f ε t (x t) - trigsPhi f ε t (trigsTikhonovPoint f ε t) :=
    sub_nonneg.mpr hmin
  exact hgap.trans (trigsPhi_sub_le_lyapunovEnergy f ε τ x x' t)

/-- Preparatory value estimate: for `f` satisfying `IsConvexC1Min f` and `0 < ε t`,
`f(x(t)) - f(x^*) \le E(t) + \frac{\varepsilon(t)}{2} \|x^*\|^2`. -/
theorem sub_min_le_lyapunovEnergy_add {f : H → ℝ} (hf : IsConvexC1Min f)
    {ε : ℝ → ℝ} (τ : ℝ → ℝ) (x x' : ℝ → H) {t : ℝ} (hε : 0 < ε t) :
    f (x t) - f (trigsMinNorm f) ≤
      lyapunovEnergy f ε τ x x' t + ε t / 2 * ‖trigsMinNorm f‖ ^ 2 := by
  have hmin : trigsPhi f ε t (trigsTikhonovPoint f ε t) ≤ trigsPhi f ε t (trigsMinNorm f) :=
    isMinOn_trigsPhi_trigsTikhonovPoint hf.convexOn hf.continuous hε
      (Set.mem_univ (trigsMinNorm f))
  have hgap : trigsPhi f ε t (x t) - trigsPhi f ε t (trigsTikhonovPoint f ε t) ≤
      lyapunovEnergy f ε τ x x' t :=
    trigsPhi_sub_le_lyapunovEnergy f ε τ x x' t
  have hnonneg : 0 ≤ ε t / 2 * ‖x t‖ ^ 2 := by positivity
  simp only [trigsPhi_apply] at hmin hgap
  linarith

/-- Infimal value form of the preparatory estimate:
`f(x(t)) - \inf f \le E(t) + \frac{\varepsilon(t)}{2} \|x^*\|^2`. -/
theorem sub_sInf_le_lyapunovEnergy_add {f : H → ℝ} (hf : IsConvexC1Min f)
    {ε : ℝ → ℝ} (τ : ℝ → ℝ) (x x' : ℝ → H) {t : ℝ} (hε : 0 < ε t) :
    f (x t) - sInf (Set.range f) ≤
      lyapunovEnergy f ε τ x x' t + ε t / 2 * ‖trigsMinNorm f‖ ^ 2 := by
  rw [sInf_range_eq_trigsMinNorm hf]
  exact sub_min_le_lyapunovEnergy_add hf τ x x' hε

/-- Preparatory distance-to-Tikhonov-curve estimate: when `f` is convex and continuous and
`0 < ε t`, `\|x(t) - x_{\varepsilon(t)}\|^2 \le 2 E(t) / \varepsilon(t)`. -/
theorem norm_sub_trigsTikhonovPoint_sq_le {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) {ε : ℝ → ℝ} (τ : ℝ → ℝ) (x x' : ℝ → H) {t : ℝ} (hε : 0 < ε t) :
    ‖x t - trigsTikhonovPoint f ε t‖ ^ 2 ≤ 2 * lyapunovEnergy f ε τ x x' t / ε t := by
  have hge := trigsPhi_sub_trigsPhi_trigsTikhonovPoint_ge hconv hcont hε (x t)
  have hle := trigsPhi_sub_le_lyapunovEnergy f ε τ x x' t
  have hquad : ε t / 2 * ‖x t - trigsTikhonovPoint f ε t‖ ^ 2 ≤ lyapunovEnergy f ε τ x x' t :=
    hge.trans hle
  rw [le_div_iff₀ hε]
  linarith

/-- Strong convergence criterion: if `IsConvexC1Min f`, `IsTikhonovSchedule ε t₀`, and
`E(t) / \varepsilon(t) \to 0` as `t \to +\infty`, then `x(t) \to x^*` strongly in `H`. -/
theorem tendsto_trigsMinNorm_of_tendsto_lyapunovEnergy_div {f : H → ℝ} (hf : IsConvexC1Min f)
    {ε : ℝ → ℝ} {t₀ : ℝ} (hε : IsTikhonovSchedule ε t₀) {τ : ℝ → ℝ} {x x' : ℝ → H}
    (hlim : Tendsto (fun t ↦ lyapunovEnergy f ε τ x x' t / ε t) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 (trigsMinNorm f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_lim : Tendsto (fun t ↦ ‖x t - trigsTikhonovPoint f ε t‖ ^ 2) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t ↦ 2 * (lyapunovEnergy f ε τ x x' t / ε t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlim.const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ h2
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hbound := norm_sub_trigsTikhonovPoint_sq_le hf.convexOn hf.continuous τ x x' (hε.pos ht)
    simpa only [mul_div_assoc] using hbound
  have hdiff1 : Tendsto (fun t ↦ ‖x t - trigsTikhonovPoint f ε t‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  have hdiff2 : Tendsto (fun t ↦ ‖trigsTikhonovPoint f ε t - trigsMinNorm f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_trigsTikhonovPoint_trigsMinNorm hf hε)
  have hsum : Tendsto (fun t ↦
      ‖x t - trigsTikhonovPoint f ε t‖ + ‖trigsTikhonovPoint f ε t - trigsMinNorm f‖)
      atTop (𝓝 0) := by
    simpa only [add_zero] using hdiff1.add hdiff2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hsum
  exact norm_sub_le_norm_sub_add_norm_sub (x t) (trigsTikhonovPoint f ε t) (trigsMinNorm f)

end BasicLemma

/-! ### Active sanity witnesses -/

section SanityWitnesses

private lemma argminSet_half_norm_sub_sq {H : Type*} [NormedAddCommGroup H] (x₀ : H) :
    ConvexTikhonov.argminSet (fun x : H ↦ ((1 / 2 * ‖x - x₀‖ ^ 2 : ℝ) : EReal)) = {x₀} := by
  ext x
  rw [ConvexTikhonov.mem_argminSet_coe_iff, isMinOn_univ_iff, Set.mem_singleton_iff]
  constructor
  · intro hmin
    have hle := hmin x₀
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hle
    have hsq : ‖x - x₀‖ ^ 2 ≤ 0 := by linarith
    have h0 : ‖x - x₀‖ = 0 := by nlinarith [norm_nonneg (x - x₀)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · rintro rfl y
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]
    positivity

section HilbertWitness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma convexOn_half_norm_sub_sq (x₀ : H) :
    ConvexOn ℝ Set.univ (fun x : H ↦ 1 / 2 * ‖x - x₀‖ ^ 2) := by
  have hbase : ConvexOn ℝ Set.univ (fun x : H ↦ 1 / 2 * ‖x‖ ^ 2) :=
    (TauCeti.strongConvexOn_half_mul_norm_sq (E := H) 1).convexOn (fun _ ↦ by positivity)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hbase.2 (Set.mem_univ (x - x₀)) (Set.mem_univ (y - x₀)) ha hb hab
  have hid : a • (x - x₀) + b • (y - x₀) = (a • x + b • y) - x₀ := by
    calc a • (x - x₀) + b • (y - x₀)
        = (a • x + b • y) - (a + b) • x₀ := by module
      _ = (a • x + b • y) - x₀ := by rw [hab, one_smul]
  simpa only [hid] using h

/-- The quadratic potential `x ↦ 1 / 2 * ‖x - x₀‖ ^ 2` satisfies `IsConvexC1Min` on any real
inner product space `H`. -/
theorem isConvexC1Min_half_norm_sub_sq (x₀ : H) :
    IsConvexC1Min (fun x : H ↦ 1 / 2 * ‖x - x₀‖ ^ 2) := by
  refine isConvexC1Min_iff.mpr ⟨convexOn_half_norm_sub_sq x₀, ?_, ?_⟩
  · exact contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  · rw [argminSet_half_norm_sub_sq x₀]
    exact Set.singleton_nonempty x₀

/-- The minimum-norm minimizer of `x ↦ 1 / 2 * ‖x - x₀‖ ^ 2` equals `x₀`. -/
theorem trigsMinNorm_half_norm_sub_sq (x₀ : H) :
    trigsMinNorm (fun x : H ↦ 1 / 2 * ‖x - x₀‖ ^ 2) = x₀ := by
  rw [trigsMinNorm_def]
  exact ConvexTikhonov.minNormArgmin_eq_of_singleton (argminSet_half_norm_sub_sq x₀)

variable [CompleteSpace H]

private lemma gradient_half_norm_sub_sq (x₀ x : H) :
    gradient (fun y : H ↦ 1 / 2 * ‖y - x₀‖ ^ 2) x = x - x₀ := by
  have hshift : HasFDerivAt (fun y : H ↦ y - x₀) (ContinuousLinearMap.id ℝ H) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hsq : HasFDerivAt (fun y : H ↦ 1 / 2 * ‖y - x₀‖ ^ 2)
      ((1 / 2 : ℝ) • ((2 • innerSL ℝ (x - x₀)).comp (ContinuousLinearMap.id ℝ H))) x :=
    ((hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt.comp x hshift).const_mul (1 / 2 : ℝ)
  have hfd : HasFDerivAt (fun y : H ↦ 1 / 2 * ‖y - x₀‖ ^ 2) (innerSL ℝ (x - x₀)) x := by
    refine hsq.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply]
    ring
  have hg : HasGradientAt (fun y : H ↦ 1 / 2 * ‖y - x₀‖ ^ 2) (x - x₀) x := by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
    exact hfd
  exact hg.gradient

/-- The gradient of `x ↦ 1 / 2 * ‖x - x₀‖ ^ 2` satisfies `IsLipschitzOnBounded` on any real
Hilbert space `H`. -/
theorem isLipschitzOnBounded_grad_half_norm_sub_sq (x₀ : H) :
    IsLipschitzOnBounded (gradient (fun x : H ↦ 1 / 2 * ‖x - x₀‖ ^ 2)) := by
  refine isLipschitzOnBounded_iff.mpr fun _ ↦ ⟨1, zero_le_one, fun x _ y _ ↦ ?_⟩
  rw [gradient_half_norm_sub_sq, gradient_half_norm_sub_sq, sub_sub_sub_cancel_right, one_mul]

/-- Exact Tikhonov point of `x ↦ 1 / 2 * ‖x - x₀‖ ^ 2` when `0 < ε t`:
`trigsTikhonovPoint f ε t = (1 + ε t)⁻¹ • x₀`. -/
theorem trigsTikhonovPoint_half_norm_sub_sq (x₀ : H) {ε : ℝ → ℝ} {t : ℝ} (hε : 0 < ε t) :
    trigsTikhonovPoint (fun x : H ↦ 1 / 2 * ‖x - x₀‖ ^ 2) ε t = (1 + ε t)⁻¹ • x₀ := by
  rw [trigsTikhonovPoint_apply]
  exact ConvexTikhonov.tikhonovPoint_half_norm_sub_sq x₀ hε

/-- Joint standing-assumption non-vacuity witness on any nontrivial real Hilbert space `H`:
there exists a nonzero target `x₀ ≠ 0` such that `f(x) = 1 / 2 * ‖x - x₀‖ ^ 2` and
`\varepsilon(t) = t⁻¹` on `[1, +∞)` satisfy `IsConvexC1Min f`,
`IsLipschitzOnBounded (gradient f)`, and `IsTikhonovSchedule ε 1` with `trigsMinNorm f = x₀ ≠ 0`.
-/
theorem exists_nontrivial_trigsStanding_witness [Nontrivial H] :
    ∃ x₀ : H, x₀ ≠ 0 ∧
      IsConvexC1Min (fun x : H ↦ 1 / 2 * ‖x - x₀‖ ^ 2) ∧
      IsLipschitzOnBounded (gradient (fun x : H ↦ 1 / 2 * ‖x - x₀‖ ^ 2)) ∧
      IsTikhonovSchedule (fun t : ℝ ↦ t ^ (-(1 : ℝ))) 1 ∧
      trigsMinNorm (fun x : H ↦ 1 / 2 * ‖x - x₀‖ ^ 2) = x₀ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  exact ⟨x₀, hx₀, isConvexC1Min_half_norm_sub_sq x₀,
    isLipschitzOnBounded_grad_half_norm_sub_sq x₀,
    isTikhonovSchedule_rpow_neg zero_lt_one zero_lt_one,
    trigsMinNorm_half_norm_sub_sq x₀⟩

end HilbertWitness

section RealWitness

private lemma half_sq_sub_one_real_eq :
    (fun x : ℝ ↦ 1 / 2 * (x - 1) ^ 2) = fun x : ℝ ↦ 1 / 2 * ‖x - (1 : ℝ)‖ ^ 2 := by
  ext x
  simp [Real.norm_eq_abs, sq_abs]

/-- Sanity witness on `ℝ`: `x ↦ 1 / 2 * (x - 1) ^ 2` satisfies `IsConvexC1Min`. -/
theorem isConvexC1Min_half_sq_sub_one_real :
    IsConvexC1Min (fun x : ℝ ↦ 1 / 2 * (x - 1) ^ 2) := by
  rw [half_sq_sub_one_real_eq]
  exact isConvexC1Min_half_norm_sub_sq (1 : ℝ)

/-- Sanity witness on `ℝ`: the gradient of `x ↦ 1 / 2 * (x - 1) ^ 2` satisfies
`IsLipschitzOnBounded`. -/
theorem isLipschitzOnBounded_grad_half_sq_sub_one_real :
    IsLipschitzOnBounded (gradient (fun x : ℝ ↦ 1 / 2 * (x - 1) ^ 2)) := by
  rw [half_sq_sub_one_real_eq]
  exact isLipschitzOnBounded_grad_half_norm_sub_sq (1 : ℝ)

/-- The minimum-norm minimizer of `x ↦ 1 / 2 * (x - 1) ^ 2` on `ℝ` equals `1`. -/
theorem trigsMinNorm_half_sq_sub_one_real :
    trigsMinNorm (fun x : ℝ ↦ 1 / 2 * (x - 1) ^ 2) = 1 := by
  rw [half_sq_sub_one_real_eq]
  exact trigsMinNorm_half_norm_sub_sq (1 : ℝ)

end RealWitness

end SanityWitnesses

end Papers.arxiv_2108_00203

end

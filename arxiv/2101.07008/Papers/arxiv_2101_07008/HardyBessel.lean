module

/- Source paper attribution (adapted work):
   Adapted from: Michael Ruzhansky and Bolys Sabitbek, "Hardy and Rellich inequalities with Bessel
   pairs", arXiv:2101.07008 (2021-01-18), https://arxiv.org/abs/2101.07008; published in
   Proc. Edinb. Math. Soc. 68 (2025), 825-842, DOI: 10.1017/S0013091524000051.
   Copyright (c) 2021-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2101_07008.AgarwalBohnerLi
public import Papers.arxiv_2101_07008.FirstOrderPicone

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Hardy Inequalities with Bessel Pairs

Formalization of Section 2 of Michael Ruzhansky and Bolys Sabitbek, *"Hardy and
Rellich inequalities with Bessel pairs"* (`arXiv:2101.07008`), establishing the `C^1_0` divergence
theorem for matrix-weighted fluxes, the PDE-to-ODE reduction via the fundamental solution `Φ_p`
of `\mathcal{L}_{p,A} Φ_p = 0` and the quasi-norm `d(x) = Φ_p(x)^{(p-1)/(p-Q)}`, and the
weighted `L^p` Hardy inequality with Bessel pairs `(W, H)` (Theorem 2.2).

## Main declarations

* `Papers.arxiv_2101_07008.matrixApply`, `Papers.arxiv_2101_07008.vecDiv`: action of an
  `n × n` matrix field on `EuclideanSpace ℝ (Fin n)` and Euclidean vector-field divergence, with
  product rule and `C^1_0` divergence theorem
  `setIntegral_inner_gradient_eq_neg_integral_mul_vecDiv`.
* `Papers.arxiv_2101_07008.matrixWeightedFlux`, `Papers.arxiv_2101_07008.matrixPLaplacian`:
  the `A`-weighted `p`-flux `W(x) |∇v|_A^{p-2} A(x) ∇v` and operator `\mathcal{L}_{p,A} f`.
* `Papers.arxiv_2101_07008.quasiNorm`: the fundamental-solution quasi-norm
  `d(x) = Φ_p(x)^{(p-1)/(p-Q)}`.
* `Papers.arxiv_2101_07008.vecDiv_matrixWeightedFlux_comp_quasiNorm`: PDE-to-ODE reduction
  converting (2.5) for `v(x) = y(d(x))` into (2.4) using only `C^1`
  regularity of `y` and `Φ_p` together with `C^1` regularity of the flux
  `|∇Φ_p|_A^{p-2} A ∇Φ_p`.
* `Papers.arxiv_2101_07008.hardy_bessel_of_super`: general supersolution Hardy inequality via
  Picone + divergence theorem.
* `Papers.arxiv_2101_07008.hardy_bessel`, `Papers.arxiv_2101_07008.hardy_bessel_Ici_of_lt`:
  Theorem 2.2, the `L^p` Hardy inequality with Bessel pair `(W, H)`.
* `Papers.arxiv_2101_07008.hardy_bessel_witness_three`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 3)` with `A = I_3`, `p = 2`, `Q = 3`, `W(r) = 1`, and
  `H(r) = 1 / (8 * r ^ 4)`.

## Source correspondence

* `main.tex`, Section 2, lines 179–395:
  operator `\mathcal{L}_{p,A}` ((2.1)), quasi-norm `d` ((2.2)),
  PDE-to-ODE reduction ((2.4) ↔ (2.5)), and Theorem 2.2
  (`hardy_bessel`, `hardy_bessel_Ici_of_lt`).

## Formalization Notes

* Theorem 2.2 in `main.tex` states the integral condition (2.10) `"for some
  r₀ > 0"` without specifying the relation between `r₀` and `d(Ω)`. Since Theorem 2.1
  constructs a positive ODE solution only on `[r₀, ∞)` (and the inequality fails in general when
  `d` drops below `r₀` inside `Ω`), `hardy_bessel` explicitly requires `∀ x ∈ Ω, r₀ < d x` (and
  `hardy_bessel_Ici_of_lt` covers `∀ x ∈ Ω, r₀ ≤ d x` when the integral hypotheses hold on
  `[r₀', ∞)` for some `0 < r₀' < r₀`).
* As recorded in `main.tex` (line 218), the radial weights `W` and `H` are evaluated at the
  quasi-norm `r = d(x)` (`W_rad (d x)`, `H_rad (d x)`), specializing to `W(|x|), H(|x|)` in the
  Euclidean case `d(x) = ‖x‖`.
-/

@[expose] public section

namespace Papers.arxiv_2101_07008

open Filter InnerProductSpace Laplacian MeasureTheory Set Topology
open scoped ContDiff Distributions Gradient Laplacian RealInnerProductSpace

section DivergenceTheorem

variable {n : ℕ}

/-- Matrix-vector product `A *ᵥ ξ` viewed as a vector in `EuclideanSpace ℝ (Fin n)`. -/
def matrixApply (A : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A.mulVec ξ.ofLp)

/-- Function-level unfolding of `matrixApply`. -/
theorem matrixApply_def (A : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    matrixApply A ξ = WithLp.toLp 2 (A.mulVec ξ.ofLp) :=
  rfl

/-- Coordinate evaluation of `matrixApply`. -/
@[simp, grind =]
theorem matrixApply_apply (A : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    matrixApply A ξ i = A.mulVec ξ.ofLp i :=
  rfl

/-- Linearity of `matrixApply` in scalar multiplication of the vector. -/
theorem matrixApply_smul (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    matrixApply A (c • ξ) = c • matrixApply A ξ := by
  ext i
  change A.mulVec (c • ξ.ofLp) i = c * A.mulVec ξ.ofLp i
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Inner product with `matrixApply A ξ` equals `TauCeti.PDE.matrixBilinearForm A η ξ`. -/
theorem inner_matrixApply (A : Matrix (Fin n) (Fin n) ℝ) (η ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪η, matrixApply A ξ⟫_ℝ = TauCeti.PDE.matrixBilinearForm A η ξ := by
  rw [TauCeti.PDE.matrixBilinearForm_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, matrixApply_apply]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]

private lemma continuousOn_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (t : Finset ι) {f : ι → α → ℝ} {s : Set α} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ContinuousOn.add (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `(x ↦ matrixApply (A x) (F x))` from continuity of `A` and `F`. -/
theorem continuousOn_matrixApply {s : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hA : ContinuousOn A s) (hF : ContinuousOn F s) :
    ContinuousOn (fun x ↦ matrixApply (A x) (F x)) s := by
  have hcoord : ContinuousOn (fun x ↦ fun i ↦ (A x).mulVec (F x).ofLp i) s := by
    rw [continuousOn_pi]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    refine continuousOn_finset_sum' Finset.univ fun j _ ↦ ?_
    have hAij : ContinuousOn (fun x ↦ A x i j) s :=
      (continuousOn_pi.mp ((continuousOn_pi.mp hA) i)) j
    have hFj : ContinuousOn (fun x ↦ F x j) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hF
    exact hAij.mul hFj
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.comp_continuousOn
    hcoord

/-- Regularity of `(x ↦ matrixApply (A x) (F x))` from entrywise `C^m` regularity of `A` and
`C^m` regularity of `F`. -/
theorem contDiffOn_matrixApply {m : WithTop ℕ∞} {s : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hA : ∀ i j, ContDiffOn ℝ m (fun x ↦ A x i j) s) (hF : ContDiffOn ℝ m F s) :
    ContDiffOn ℝ m (fun x ↦ matrixApply (A x) (F x)) s := by
  have hcoord : ContDiffOn ℝ m (fun x ↦ fun i ↦ (A x).mulVec (F x).ofLp i) s := by
    rw [contDiffOn_pi]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    refine ContDiffOn.sum fun j _ ↦ ?_
    have hFj : ContDiffOn ℝ m (fun x ↦ F x j) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hF
    exact (hA i j).mul hFj
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.contDiff.comp_contDiffOn hcoord

/-- Euclidean divergence `∑ i, ∂_{e_i} (F_i)(x)` of a vector field
`F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`. -/
noncomputable def vecDiv
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i (1 : ℝ))

/-- Function-level unfolding of `BesselHardy.vecDiv`. -/
theorem vecDiv_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    vecDiv F = fun x ↦
      ∑ i : Fin n, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i (1 : ℝ)) :=
  rfl

/-- Evaluation of `BesselHardy.vecDiv` at a point. -/
@[simp, grind =]
theorem vecDiv_apply (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    vecDiv F x = ∑ i : Fin n, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i (1 : ℝ)) :=
  rfl

/-- Divergence is a local operator. -/
theorem vecDiv_congr_nhds {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hFG : F =ᶠ[𝓝 x] G) :
    vecDiv F x = vecDiv G x := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ F y i) =ᶠ[𝓝 x] fun y ↦ G y i :=
    hFG.mono fun y hy ↦ congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hy
  rw [hi.fderiv_eq]

/-- Divergence scales by constants at differentiable points. -/
theorem vecDiv_const_smul (c : ℝ) {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) :
    vecDiv (fun y ↦ c • F y) x = c * vecDiv F x := by
  simp only [vecDiv_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hFi : DifferentiableAt ℝ (fun y ↦ F y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hF
  rw [fderiv_const_mul hFi, smul_apply, smul_eq_mul]

/-- Divergence product rule `div (g • F) = ⟨∇g, F⟩ + g div F` at differentiable points. -/
theorem vecDiv_smul {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g x) (hF : DifferentiableAt ℝ F x) :
    vecDiv (fun y ↦ g y • F y) x = ⟪gradient g x, F x⟫_ℝ + g x * vecDiv F x := by
  have hsum : ∀ i : Fin n,
      fderiv ℝ (fun y ↦ g y * F y i) x (EuclideanSpace.single i (1 : ℝ)) =
        gradient g x i * F x i +
          g x * fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
    have hFi : DifferentiableAt ℝ (fun y ↦ F y i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hF
    rw [fderiv_fun_mul hg hFi]
    have hgrad : fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) = gradient g x i := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
      simp
    simp only [add_apply, smul_apply, smul_eq_mul, hgrad]
    ring
  rw [vecDiv_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← vecDiv_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- For a `C^2` scalar function `f` at `x`, `vecDiv (gradient f) x = Δ f x`. -/
theorem vecDiv_gradient_eq_laplacian {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    vecDiv (gradient f) x = Δ f x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hdiff,
    vecDiv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : (fun y ↦ gradient f y i) =
      fun y ↦ fderiv ℝ f y (EuclideanSpace.basisFun (Fin n) ℝ i) := by
    ext y
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp
  rw [heq, EuclideanSpace.basisFun_apply]

/-- Continuous divergence of a `C^1` vector field on an open set. -/
theorem continuousOn_vecDiv {s : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hs : IsOpen s) (hF : ContDiffOn ℝ 1 F s) :
    ContinuousOn (vecDiv F) s := by
  rw [vecDiv_def]
  refine continuousOn_finset_sum' Finset.univ fun i _ ↦ ?_
  have hFi : ContDiffOn ℝ 1 (fun y ↦ F y i) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hF
  exact (hFi.continuousOn_fderiv_of_isOpen hs le_rfl).clm_apply continuousOn_const

/-- The integral of the divergence of a compactly supported `C^1` vector field vanishes. -/
theorem integral_vecDiv_eq_zero_of_hasCompactSupport {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [μ.IsAddHaarMeasure] {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∫ x, vecDiv F x ∂μ = 0 := by
  have hi : ∀ i : Fin n,
      Integrable (fun x ↦ fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.single i (1 : ℝ))) μ :=
    fun i ↦ by
      have hFi : ContDiff ℝ 1 (fun y ↦ F y i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF
      have hFic : HasCompactSupport (fun y ↦ F y i) :=
        hFc.comp_left (g := fun v : EuclideanSpace ℝ (Fin n) ↦ v i) rfl
      exact TauCeti.integrable_fderiv_apply_of_hasCompactSupport hFi hFic _
  simp_rw [vecDiv_apply]
  rw [integral_finsetSum _ fun i _ ↦ hi i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hFi : ContDiff ℝ 1 (fun y ↦ F y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF
  have hFic : HasCompactSupport (fun y ↦ F y i) :=
    hFc.comp_left (g := fun v : EuclideanSpace ℝ (Fin n) ↦ v i) rfl
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hFi hFic _

/-- **Divergence theorem / integration by parts on an open domain `Ω`** against a `C^1`
compactly supported test function `φ : 𝓓^{1}(Ω, ℝ)`:
`∫ x in Ω, ⟪∇ φ x, F x⟫ ∂μ = - ∫ x in Ω, φ x * vecDiv F x ∂μ`. -/
theorem setIntegral_inner_gradient_eq_neg_integral_mul_vecDiv
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ 1 F Ω) (φ : 𝓓^{1}(Ω, ℝ)) :
    ∫ x in (Ω : Set _), ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ ∂μ =
      -∫ x in (Ω : Set _), (φ : _ → ℝ) x * vecDiv F x ∂μ := by
  have hK : IsCompact (tsupport (φ : _ → ℝ)) := φ.hasCompactSupport.isCompact
  obtain ⟨χ, hχ, -, hχ1, _, hχΩ⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one Ω.isOpen φ.tsupport_subset
  let F_cut : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ χ x • F x
  have hF_cut_cd : ContDiff ℝ 1 F_cut :=
    hF.contDiff_smul_of_tsupport_subset Ω.isOpen (hχ.of_le (by simp)).contDiffOn hχΩ
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (φ : _ → ℝ) x • F_cut x
  have hG_cd : ContDiff ℝ 1 G := φ.contDiff.smul hF_cut_cd
  have hG_supp : HasCompactSupport G := φ.hasCompactSupport.smul_right
  have hdiv_zero := integral_vecDiv_eq_zero_of_hasCompactSupport (μ := μ) hG_cd hG_supp
  have hG_div : ∀ x, vecDiv G x =
      ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ + (φ : _ → ℝ) x * vecDiv F x := fun x ↦ by
    have h1 := vecDiv_smul (φ.contDiff.differentiable one_ne_zero x)
      (hF_cut_cd.differentiable one_ne_zero x)
    change vecDiv G x = _ at h1
    rw [h1]
    by_cases hx : x ∈ tsupport (φ : _ → ℝ)
    · have hFnear : F_cut =ᶠ[𝓝 x] F := (hχ1 x hx).mono fun y hy ↦ by simp [F_cut, hy]
      rw [hFnear.eq_of_nhds, vecDiv_congr_nhds hFnear]
    · have hφ0 : (φ : _ → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hgrad0 : gradient (φ : _ → ℝ) x = 0 := TauCeti.gradient_of_notMem_tsupport hx
      simp [hφ0, hgrad0]
  have hint1 : Integrable (fun x ↦ ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ) (μ.restrict Ω) := by
    have hcont : ContinuousOn (fun x ↦ ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ) (tsupport (φ : _ → ℝ)) :=
      ((φ.contDiff.continuous_gradient one_ne_zero).continuousOn.mono φ.tsupport_subset).inner
        (hF.continuousOn.mono φ.tsupport_subset)
    have hsupp : Function.support (fun x ↦ ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ) ⊆
        tsupport (φ : _ → ℝ) := by
      intro x hx
      rw [Function.mem_support, ne_eq] at hx
      by_contra hxn
      exact hx (by simp [TauCeti.gradient_of_notMem_tsupport hxn])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict hK.measurableSet,
      Set.inter_eq_self_of_subset_left φ.tsupport_subset]
    exact hcont.integrableOn_compact hK
  have hint2 : Integrable (fun x ↦ (φ : _ → ℝ) x * vecDiv F x) (μ.restrict Ω) := by
    have hcont : ContinuousOn (fun x ↦ (φ : _ → ℝ) x * vecDiv F x) (tsupport (φ : _ → ℝ)) :=
      (φ.contDiff.continuous.continuousOn).mul
        ((continuousOn_vecDiv Ω.isOpen hF).mono φ.tsupport_subset)
    have hsupp : Function.support (fun x ↦ (φ : _ → ℝ) x * vecDiv F x) ⊆
        tsupport (φ : _ → ℝ) := by
      intro x hx
      rw [Function.mem_support, ne_eq] at hx
      by_contra hxn
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hxn])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict hK.measurableSet,
      Set.inter_eq_self_of_subset_left φ.tsupport_subset]
    exact hcont.integrableOn_compact hK
  have hint_all1 : Integrable (fun x ↦ ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ) μ := by
    have hsupp : Function.support (fun x ↦ ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ) ⊆
        tsupport (φ : _ → ℝ) := fun x hx ↦ by
      rw [Function.mem_support, ne_eq] at hx
      by_contra hxn
      exact hx (by simp [TauCeti.gradient_of_notMem_tsupport hxn])
    exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
      (hint1.mono_measure (Measure.restrict_mono φ.tsupport_subset le_rfl))
  have hset1 : ∫ x in (Ω : Set _), ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ ∂μ =
      ∫ x, ⟪gradient (φ : _ → ℝ) x, F x⟫_ℝ ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnx : x ∉ tsupport (φ : _ → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
    simp [TauCeti.gradient_of_notMem_tsupport hnx]
  have hset2 : ∫ x in (Ω : Set _), (φ : _ → ℝ) x * vecDiv F x ∂μ =
      ∫ x, (φ : _ → ℝ) x * vecDiv F x ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnx : x ∉ tsupport (φ : _ → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
    simp [image_eq_zero_of_notMem_tsupport hnx]
  have hint_all2 : Integrable (fun x ↦ (φ : _ → ℝ) x * vecDiv F x) μ := by
    have hsupp : Function.support (fun x ↦ (φ : _ → ℝ) x * vecDiv F x) ⊆
        tsupport (φ : _ → ℝ) := fun x hx ↦ by
      rw [Function.mem_support, ne_eq] at hx
      by_contra hxn
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hxn])
    exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
      (hint2.mono_measure (Measure.restrict_mono φ.tsupport_subset le_rfl))
  simp_rw [hG_div] at hdiv_zero
  rw [integral_add hint_all1 hint_all2] at hdiv_zero
  rw [hset1, hset2]
  linarith

end DivergenceTheorem

section MatrixWeightedFlux

variable {n : ℕ}

/-- The `A`-weighted `p`-flux vector field `W(x) * |∇v|_A^{p-2}(x) • (A(x) *ᵥ ∇v(x))`. -/
noncomputable def matrixWeightedFlux
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (W : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (W x * matrixGradNormReal A v x ^ (p - 2)) • matrixApply (A x) (gradient v x)

/-- Function-level unfolding of `BesselHardy.matrixWeightedFlux`. -/
theorem matrixWeightedFlux_def
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (W : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    matrixWeightedFlux A W p v = fun x ↦
      (W x * matrixGradNormReal A v x ^ (p - 2)) • matrixApply (A x) (gradient v x) :=
  rfl

/-- Evaluation of `BesselHardy.matrixWeightedFlux` at a point. -/
@[simp, grind =]
theorem matrixWeightedFlux_apply
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (W : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixWeightedFlux A W p v x =
      (W x * matrixGradNormReal A v x ^ (p - 2)) • matrixApply (A x) (gradient v x) :=
  rfl

/-- Pairing `∇φ(x)` with the weighted flux recovers `W(x) * |∇v|_A^{p-2} * ⟨A ∇φ, ∇v⟩`. -/
theorem inner_gradient_matrixWeightedFlux
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (W : EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ)
    (φ v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient φ x, matrixWeightedFlux A W p v x⟫_ℝ =
      W x * matrixGradInner A φ v x * matrixGradNormReal A v x ^ (p - 2) := by
  rw [matrixWeightedFlux_apply, inner_smul_right, inner_matrixApply, matrixGradInner_apply]
  ring

/-- The `A`-weighted `p`-Laplacian operator `\mathcal{L}_{p,A} f = -div(|∇f|_A^{p-2} A ∇f)`
from (2.1). -/
noncomputable def matrixPLaplacian
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -vecDiv (matrixWeightedFlux A (fun _ ↦ 1) p f) x

/-- Function-level unfolding of `BesselHardy.matrixPLaplacian`. -/
theorem matrixPLaplacian_def
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    matrixPLaplacian A p f = fun x ↦ -vecDiv (matrixWeightedFlux A (fun _ ↦ 1) p f) x :=
  rfl

/-- Evaluation of `BesselHardy.matrixPLaplacian` at a point. -/
@[simp, grind =]
theorem matrixPLaplacian_apply
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixPLaplacian A p f x = -vecDiv (matrixWeightedFlux A (fun _ ↦ 1) p f) x :=
  rfl

/-- For `p = 2`, `matrixWeightedFlux A W 2 v` simplifies to `W x • matrixApply (A x) (gradient v x)`
and is `C^1` on `Ω` whenever `W`, the entries of `A` are `C^1`, and `v` is `C^2` on `Ω`. -/
theorem contDiffOn_matrixWeightedFlux_two {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {W v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) Ω) (hW : ContDiffOn ℝ 1 W Ω)
    (hv : ContDiffOn ℝ 2 v Ω) (hΩ : IsOpen Ω) :
    ContDiffOn ℝ 1 (matrixWeightedFlux A W 2 v) Ω := by
  have heq : EqOn (matrixWeightedFlux A W 2 v)
      (fun x ↦ W x • matrixApply (A x) (gradient v x)) Ω := fun x _ ↦ by
    simp [matrixWeightedFlux_apply, sub_self, Real.rpow_zero]
  have hgrad : ContDiffOn ℝ 1 (gradient v) Ω := by
    have hv_at : ∀ x ∈ Ω, ContDiffAt ℝ 2 v x := hΩ.contDiffOn_iff.mp hv
    rw [hΩ.contDiffOn_iff]
    exact fun x hx ↦ (hv_at x hx).gradient_right (by norm_num)
  exact (hW.smul (contDiffOn_matrixApply hA hgrad)).congr heq

end MatrixWeightedFlux

section PDEtoODEReduction

variable {n : ℕ}

/-- The fundamental-solution quasi-norm (2.2):
`d(x) = Φ_p(x)^{(p-1)/(p-Q)}` when `0 < Φ_p(x)`, and `0` otherwise. -/
noncomputable def quasiNorm (p Q : ℝ) (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if 0 < Φ x then Φ x ^ ((p - 1) / (p - Q)) else 0

/-- Evaluation of `BesselHardy.quasiNorm` when `0 < Φ x`. -/
@[simp]
theorem quasiNorm_of_pos {p Q : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hΦ : 0 < Φ x) :
    quasiNorm p Q Φ x = Φ x ^ ((p - 1) / (p - Q)) := by
  simp [quasiNorm, hΦ]

/-- Strict positivity of `quasiNorm` where `0 < Φ x`. -/
theorem quasiNorm_pos {p Q : ℝ} {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hΦ : 0 < Φ x) :
    0 < quasiNorm p Q Φ x := by
  rw [quasiNorm_of_pos hΦ]
  exact Real.rpow_pos_of_pos hΦ _

/-- `C^1` regularity of `quasiNorm p Q Φ` on an open set `Ω` where `Φ` is `C^1` and positive. -/
theorem contDiffOn_quasiNorm {p Q : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ_cd : ContDiffOn ℝ 1 Φ Ω)
    (hΦ_pos : ∀ x ∈ Ω, 0 < Φ x) :
    ContDiffOn ℝ 1 (quasiNorm p Q Φ) Ω := by
  have heq : EqOn (quasiNorm p Q Φ) (fun x ↦ Φ x ^ ((p - 1) / (p - Q))) Ω :=
    fun x hx ↦ quasiNorm_of_pos (hΦ_pos x hx)
  exact (ContDiffOn.rpow_const_of_ne hΦ_cd (fun x hx ↦ (hΦ_pos x hx).ne')).congr heq

private lemma matrixGradNormSqReal_smul_vec {A : Matrix (Fin n) (Fin n) ℝ} (c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.matrixBilinearForm A (c • ξ) (c • ξ) =
      c ^ 2 * TauCeti.PDE.matrixBilinearForm A ξ ξ := by
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

private lemma gradient_comp_rpow_at {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ}
    (hΦ_cd : ContDiffOn ℝ 1 Φ Ω) (hΦ_pos : ∀ x ∈ Ω, 0 < Φ x)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    gradient (fun y ↦ Φ y ^ α) x = (α * Φ x ^ (α - 1)) • gradient Φ x := by
  have hΦ_diff : DifferentiableAt ℝ Φ x :=
    (hΦ_cd.differentiableOn one_ne_zero x hx).differentiableAt (Ω.isOpen.mem_nhds hx)
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * Φ x ^ (α - 1)) (Φ x) :=
    Real.hasDerivAt_rpow_const (Or.inl (hΦ_pos x hx).ne')
  have hfd : HasFDerivAt (fun y ↦ Φ y ^ α) ((α * Φ x ^ (α - 1)) • fderiv ℝ Φ x) x :=
    hpow.comp_hasFDerivAt x hΦ_diff.hasFDerivAt
  rw [gradient, hfd.fderiv, map_smul]
  rfl

private lemma gradient_comp_real_at {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {d : EuclideanSpace ℝ (Fin n) → ℝ} {y : ℝ → ℝ}
    (hd_cd : ContDiffOn ℝ 1 d Ω) {x : EuclideanSpace ℝ (Fin n)}
    (hy_diff : DifferentiableAt ℝ y (d x)) (hx : x ∈ Ω) :
    gradient (fun z ↦ y (d z)) x = deriv y (d x) • gradient d x := by
  have hd_diff : DifferentiableAt ℝ d x :=
    (hd_cd.differentiableOn one_ne_zero x hx).differentiableAt (Ω.isOpen.mem_nhds hx)
  have hfd : HasFDerivAt (fun z ↦ y (d z)) (deriv y (d x) • fderiv ℝ d x) x :=
    hy_diff.hasDerivAt.comp_hasFDerivAt x hd_diff.hasFDerivAt
  rw [gradient, hfd.fderiv, map_smul]
  rfl

/-- **PDE-to-ODE reduction** ((2.5) → (2.4)):
given `1 < p < Q`, `0 ≤ r₀`, a `C^1` positive fundamental solution `Φ` with `C^1` unit flux and
`\mathcal{L}_{p,A} Φ = 0` on open `Ω`, and a positive `C^1` solution `y` on `Set.Ioi r₀` of the
ODE `(r^{Q-1} W_rad(r) (y'(r))^{p-1})' + r^{Q-1} H_rad(r) (y(r))^{p-1} = 0` with `y'(r) > 0`,
the radial composite `v(x) = y(d(x))` is `C^1` and positive on `Ω`, has `C^1` flux on `Ω`, and
solves `\nabla \cdot (W_rad(d(x)) |∇v|_A^{p-2} A(x) ∇v) + |∇d|_A^p H_rad(d(x)) v^{p-1} = 0`
everywhere on `Ω`. -/
theorem vecDiv_matrixWeightedFlux_comp_quasiNorm {p Q r₀ : ℝ} (hp : 1 < p) (hpQ : p < Q)
    (hr₀_nn : 0 ≤ r₀)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} {W_rad H_rad y : ℝ → ℝ}
    (hA_psd : ∀ x ∈ Ω, (A x).PosSemidef)
    (hΦ_cd : ContDiffOn ℝ 1 Φ Ω) (hΦ_pos : ∀ x ∈ Ω, 0 < Φ x)
    (hflux_cd : ContDiffOn ℝ 1 (matrixWeightedFlux A (fun _ ↦ 1) p Φ) Ω)
    (hflux_div : ∀ x ∈ Ω, matrixPLaplacian A p Φ x = 0)
    (hH_cont : ContinuousOn H_rad (Set.Ioi r₀))
    (hy_cd : ContDiffOn ℝ 1 y (Set.Ioi r₀))
    (hy_pos : ∀ r ∈ Set.Ioi r₀, 0 < y r)
    (hy_deriv_pos : ∀ r ∈ Set.Ioi r₀, 0 < deriv y r)
    (hg_diff : DifferentiableOn ℝ (fun r ↦ r ^ (Q - 1) * W_rad r * (deriv y r) ^ (p - 1))
      (Set.Ioi r₀))
    (hode : ∀ r ∈ Set.Ioi r₀,
      deriv (fun s ↦ s ^ (Q - 1) * W_rad s * (deriv y s) ^ (p - 1)) r +
        r ^ (Q - 1) * H_rad r * (y r) ^ (p - 1) = 0)
    (hr₀ : ∀ x ∈ Ω, r₀ < quasiNorm p Q Φ x) :
    let d := quasiNorm p Q Φ
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ y (d x)
    ContDiffOn ℝ 1 v Ω ∧
      (∀ x ∈ Ω, 0 < v x) ∧
      ContDiffOn ℝ 1 (matrixWeightedFlux A (fun x ↦ W_rad (d x)) p v) Ω ∧
      ∀ x ∈ Ω,
        vecDiv (matrixWeightedFlux A (fun x ↦ W_rad (d x)) p v) x +
          matrixGradNormReal A d x ^ p * H_rad (d x) * v x ^ (p - 1) = 0 := by
  intro d v
  have hd_cd : ContDiffOn ℝ 1 d Ω := contDiffOn_quasiNorm hΦ_cd hΦ_pos
  have hv_cd : ContDiffOn ℝ 1 v Ω := hy_cd.comp hd_cd hr₀
  have hv_pos : ∀ x ∈ Ω, 0 < v x := fun x hx ↦ hy_pos (d x) (hr₀ x hx)
  let g : ℝ → ℝ := fun r ↦ r ^ (Q - 1) * W_rad r * (deriv y r) ^ (p - 1)
  have hg_cd : ContDiffOn ℝ 1 g (Set.Ioi r₀) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨hg_diff, fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    have hderiv_eq : EqOn (deriv g) (fun r ↦ -(r ^ (Q - 1) * H_rad r * (y r) ^ (p - 1)))
        (Set.Ioi r₀) := fun r hr ↦ by
      have := hode r hr
      linarith
    have hcont_rhs : ContinuousOn (fun r ↦ -(r ^ (Q - 1) * H_rad r * (y r) ^ (p - 1)))
        (Set.Ioi r₀) := by
      refine (((continuousOn_id.rpow_const fun r hr ↦
        Or.inl (lt_of_le_of_lt hr₀_nn hr).ne').mul hH_cont).mul
          (hy_cd.continuousOn.rpow_const fun r hr ↦ Or.inl (hy_pos r hr).ne')).neg
    exact hcont_rhs.congr hderiv_eq
  let α : ℝ := (p - 1) / (p - Q)
  have hpQ_ne : p - Q ≠ 0 := by linarith
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hα_neg : α < 0 := div_neg_of_pos_of_neg hp1_pos (sub_neg.mpr hpQ)
  have hnegα_pos : 0 < -α := neg_pos.mpr hα_neg
  let c₀ : ℝ := (-α) ^ (p - 1)
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    matrixWeightedFlux A (fun _ ↦ 1) p Φ
  have hgrad_d_eq : ∀ x ∈ Ω,
      gradient d x = (α * Φ x ^ (α - 1)) • gradient Φ x := fun x hx ↦ by
    have hnear : d =ᶠ[𝓝 x] fun z ↦ Φ z ^ α := by
      filter_upwards [Ω.isOpen.mem_nhds hx] with z hz
      exact quasiNorm_of_pos (hΦ_pos z hz)
    rw [gradient, hnear.fderiv_eq]
    exact gradient_comp_rpow_at hΦ_cd hΦ_pos hx
  have hnorm_d_eq : ∀ x ∈ Ω,
      matrixGradNormReal A d x = ((-α) * Φ x ^ (α - 1)) * matrixGradNormReal A Φ x :=
    fun x hx ↦ by
      have hk_nn : 0 ≤ (-α) * Φ x ^ (α - 1) :=
        mul_nonneg hnegα_pos.le (Real.rpow_nonneg (hΦ_pos x hx).le _)
      have hsq : matrixGradNormSqReal A d x =
          ((-α) * Φ x ^ (α - 1)) ^ 2 * matrixGradNormSqReal A Φ x := by
        rw [matrixGradNormSqReal_apply, matrixGradNormSqReal_apply, matrixGradInner_apply,
          matrixGradInner_apply, hgrad_d_eq x hx, matrixGradNormSqReal_smul_vec]
        ring
      rw [matrixGradNormReal_apply, matrixGradNormReal_apply, hsq,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk_nn]
  have hflux_eq : EqOn (matrixWeightedFlux A (fun x ↦ W_rad (d x)) p v)
      (fun x ↦ (-c₀) • (g (d x) • F x)) Ω := fun x hx ↦ by
    have hdx_gt : r₀ < d x := hr₀ x hx
    have hy_diff : DifferentiableAt ℝ y (d x) :=
      (hy_cd.differentiableOn one_ne_zero (d x) hdx_gt).differentiableAt
        (isOpen_Ioi.mem_nhds hdx_gt)
    have hyd_pos : 0 < deriv y (d x) := hy_deriv_pos (d x) hdx_gt
    have hgrad_v : gradient v x = deriv y (d x) • gradient d x :=
      gradient_comp_real_at hd_cd hy_diff hx
    have hnorm_v : matrixGradNormReal A v x = deriv y (d x) * matrixGradNormReal A d x := by
      have hsq : matrixGradNormSqReal A v x =
          deriv y (d x) ^ 2 * matrixGradNormSqReal A d x := by
        rw [matrixGradNormSqReal_apply, matrixGradNormSqReal_apply, matrixGradInner_apply,
          matrixGradInner_apply, hgrad_v, matrixGradNormSqReal_smul_vec]
      rw [matrixGradNormReal_apply, matrixGradNormReal_apply, hsq,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hyd_pos.le]
    have hgn_Φ_nn : 0 ≤ matrixGradNormReal A Φ x := matrixGradNormReal_nonneg A Φ x
    have hgn_d_nn : 0 ≤ matrixGradNormReal A d x := matrixGradNormReal_nonneg A d x
    have hk_pos : 0 < (-α) * Φ x ^ (α - 1) :=
      mul_pos hnegα_pos (Real.rpow_pos_of_pos (hΦ_pos x hx) _)
    have hΦ_pow_rel : (Φ x ^ (α - 1)) ^ (p - 1) = d x ^ (Q - 1) := by
      have hd_val : d x = Φ x ^ α := quasiNorm_of_pos (hΦ_pos x hx)
      rw [hd_val, ← Real.rpow_mul (hΦ_pos x hx).le, ← Real.rpow_mul (hΦ_pos x hx).le]
      congr 1
      dsimp [α]
      field_simp
      ring
    have hpow_d_eq : matrixGradNormReal A d x ^ (p - 2) * (α * Φ x ^ (α - 1)) =
        -(c₀ * d x ^ (Q - 1)) * matrixGradNormReal A Φ x ^ (p - 2) := by
      rw [hnorm_d_eq x hx, Real.mul_rpow hk_pos.le hgn_Φ_nn]
      have h1 : ((-α) * Φ x ^ (α - 1)) ^ (p - 2) * (α * Φ x ^ (α - 1)) =
          -((-α) * Φ x ^ (α - 1)) ^ (p - 1) := by
        have hsplit : ((-α) * Φ x ^ (α - 1)) ^ (p - 2) * ((-α) * Φ x ^ (α - 1)) =
            ((-α) * Φ x ^ (α - 1)) ^ (p - 1) := by
          rw [← Real.rpow_add_one hk_pos.ne' (p - 2)]
          congr 1; ring
        calc ((-α) * Φ x ^ (α - 1)) ^ (p - 2) * (α * Φ x ^ (α - 1))
            = -(((-α) * Φ x ^ (α - 1)) ^ (p - 2) * ((-α) * Φ x ^ (α - 1))) := by ring
          _ = -((-α) * Φ x ^ (α - 1)) ^ (p - 1) := by rw [hsplit]
      calc ((-α) * Φ x ^ (α - 1)) ^ (p - 2) * matrixGradNormReal A Φ x ^ (p - 2) *
              (α * Φ x ^ (α - 1))
          = (((-α) * Φ x ^ (α - 1)) ^ (p - 2) * (α * Φ x ^ (α - 1))) *
              matrixGradNormReal A Φ x ^ (p - 2) := by ring
        _ = -((-α) * Φ x ^ (α - 1)) ^ (p - 1) * matrixGradNormReal A Φ x ^ (p - 2) := by rw [h1]
        _ = -(c₀ * (Φ x ^ (α - 1)) ^ (p - 1)) * matrixGradNormReal A Φ x ^ (p - 2) := by
            rw [Real.mul_rpow hnegα_pos.le (Real.rpow_nonneg (hΦ_pos x hx).le _)]
        _ = -(c₀ * d x ^ (Q - 1)) * matrixGradNormReal A Φ x ^ (p - 2) := by rw [hΦ_pow_rel]
    rw [matrixWeightedFlux_apply, hgrad_v, hnorm_v,
      Real.mul_rpow hyd_pos.le hgn_d_nn,
      hgrad_d_eq x hx, matrixApply_smul, matrixApply_smul, smul_smul, smul_smul]
    have hy_pow : deriv y (d x) ^ (p - 2) * deriv y (d x) = deriv y (d x) ^ (p - 1) := by
      rw [← Real.rpow_add_one hyd_pos.ne' (p - 2)]
      congr 1; ring
    have hcoeff : W_rad (d x) * (deriv y (d x) ^ (p - 2) * matrixGradNormReal A d x ^ (p - 2)) *
        (deriv y (d x) * (α * Φ x ^ (α - 1))) =
        (-c₀) * g (d x) * ((1 : ℝ) * matrixGradNormReal A Φ x ^ (p - 2)) := by
      calc W_rad (d x) * (deriv y (d x) ^ (p - 2) * matrixGradNormReal A d x ^ (p - 2)) *
              (deriv y (d x) * (α * Φ x ^ (α - 1)))
          = W_rad (d x) * (deriv y (d x) ^ (p - 2) * deriv y (d x)) *
              (matrixGradNormReal A d x ^ (p - 2) * (α * Φ x ^ (α - 1))) := by ring
        _ = W_rad (d x) * deriv y (d x) ^ (p - 1) *
              (-(c₀ * d x ^ (Q - 1)) * matrixGradNormReal A Φ x ^ (p - 2)) := by
            rw [hy_pow, hpow_d_eq]
        _ = (-c₀) * (d x ^ (Q - 1) * W_rad (d x) * deriv y (d x) ^ (p - 1)) *
              ((1 : ℝ) * matrixGradNormReal A Φ x ^ (p - 2)) := by ring
    dsimp only [F]
    rw [matrixWeightedFlux_apply, smul_smul, smul_smul]
    congr 1
    rw [← hcoeff]
    ring
  have hflux_v_cd : ContDiffOn ℝ 1 (matrixWeightedFlux A (fun x ↦ W_rad (d x)) p v) Ω := by
    have hgd : ContDiffOn ℝ 1 (fun x ↦ g (d x)) Ω := hg_cd.comp hd_cd hr₀
    exact ((hgd.smul hflux_cd).const_smul (-c₀)).congr hflux_eq
  refine ⟨hv_cd, hv_pos, hflux_v_cd, fun x hx ↦ ?_⟩
  have hnear : matrixWeightedFlux A (fun x ↦ W_rad (d x)) p v =ᶠ[𝓝 x]
      fun y ↦ (-c₀) • (g (d y) • F y) := by
    filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
    exact hflux_eq hy
  have hdx_gt : r₀ < d x := hr₀ x hx
  have hdx_pos : 0 < d x := lt_of_le_of_lt hr₀_nn hdx_gt
  have hgd_diff : DifferentiableAt ℝ (fun y ↦ g (d y)) x :=
    ((hg_cd.comp hd_cd hr₀).differentiableOn one_ne_zero x hx).differentiableAt
      (Ω.isOpen.mem_nhds hx)
  have hF_diff : DifferentiableAt ℝ F x :=
    (hflux_cd.differentiableOn one_ne_zero x hx).differentiableAt (Ω.isOpen.mem_nhds hx)
  have hdiv_F : vecDiv F x = 0 := by
    have h := hflux_div x hx
    rw [matrixPLaplacian_apply] at h
    linarith
  have hinner_dF : (-c₀) * ⟪gradient d x, F x⟫_ℝ =
      d x ^ (-(Q - 1)) * matrixGradNormReal A d x ^ p := by
    rw [hgrad_d_eq x hx, inner_smul_left, starRingEnd_apply, star_trivial]
    dsimp only [F]
    rw [inner_gradient_matrixWeightedFlux, one_mul]
    have hgn_sq : matrixGradInner A Φ Φ x = matrixGradNormReal A Φ x ^ 2 := by
      rw [matrixGradNormReal_apply, ← matrixGradNormSqReal_apply,
        Real.sq_sqrt (matrixGradNormSqReal_nonneg (hA_psd x hx) Φ)]
    have hgn_p : matrixGradNormReal A Φ x ^ 2 * matrixGradNormReal A Φ x ^ (p - 2) =
        matrixGradNormReal A Φ x ^ p := by
      by_cases h0 : matrixGradNormReal A Φ x = 0
      · rw [h0, zero_pow two_ne_zero, zero_mul, Real.zero_rpow (zero_lt_one.trans hp).ne']
      · rw [← Real.rpow_natCast (matrixGradNormReal A Φ x) 2,
          ← Real.rpow_add (lt_of_le_of_ne (matrixGradNormReal_nonneg A Φ x) (Ne.symm h0))]
        congr 1; push_cast; ring
    have hc_pow : (-c₀) * α = (-α) ^ p := by
      dsimp [c₀]
      calc -((-α) ^ (p - 1)) * α
          = (-α) ^ (p - 1) * (-α) := by ring
        _ = (-α) ^ p := by rw [← Real.rpow_add_one hnegα_pos.ne' (p - 1)]; congr 1; ring
    have hk_nn : 0 ≤ (-α) * Φ x ^ (α - 1) :=
      mul_nonneg hnegα_pos.le (Real.rpow_nonneg (hΦ_pos x hx).le _)
    have hΦ_pow_lhs : d x ^ (-(Q - 1)) * (Φ x ^ (α - 1)) ^ p = Φ x ^ (α - 1) := by
      have hd_val : d x = Φ x ^ α := quasiNorm_of_pos (hΦ_pos x hx)
      rw [hd_val, ← Real.rpow_mul (hΦ_pos x hx).le, ← Real.rpow_mul (hΦ_pos x hx).le,
        ← Real.rpow_add (hΦ_pos x hx)]
      congr 1
      dsimp [α]
      field_simp
      ring
    rw [hgn_sq, mul_assoc, hgn_p]
    calc (-c₀) * (α * (Φ x ^ (α - 1) * matrixGradNormReal A Φ x ^ p))
        = ((-c₀) * α) * Φ x ^ (α - 1) * matrixGradNormReal A Φ x ^ p := by ring
      _ = (-α) ^ p * (d x ^ (-(Q - 1)) * (Φ x ^ (α - 1)) ^ p) *
            matrixGradNormReal A Φ x ^ p := by rw [hc_pow, hΦ_pow_lhs]
      _ = d x ^ (-(Q - 1)) * (((-α) ^ p * (Φ x ^ (α - 1)) ^ p) *
            matrixGradNormReal A Φ x ^ p) := by ring
      _ = d x ^ (-(Q - 1)) * (((-α) * Φ x ^ (α - 1)) ^ p * matrixGradNormReal A Φ x ^ p) := by
            rw [Real.mul_rpow hnegα_pos.le (Real.rpow_nonneg (hΦ_pos x hx).le _)]
      _ = d x ^ (-(Q - 1)) * (((-α) * Φ x ^ (α - 1) * matrixGradNormReal A Φ x) ^ p) := by
            rw [Real.mul_rpow hk_nn (matrixGradNormReal_nonneg A Φ x)]
      _ = d x ^ (-(Q - 1)) * matrixGradNormReal A d x ^ p := by rw [hnorm_d_eq x hx]
  have hg_diff_at : DifferentiableAt ℝ g (d x) :=
    (hg_diff (d x) hdx_gt).differentiableAt (isOpen_Ioi.mem_nhds hdx_gt)
  have hgrad_gd : gradient (fun y ↦ g (d y)) x = deriv g (d x) • gradient d x :=
    gradient_comp_real_at hd_cd hg_diff_at hx
  have hdiv_prod : vecDiv (matrixWeightedFlux A (fun y ↦ W_rad (d y)) p v) x =
      (-c₀) * (deriv g (d x) * ⟪gradient d x, F x⟫_ℝ + g (d x) * vecDiv F x) := by
    have h1 := vecDiv_const_smul (-c₀) (F := fun y ↦ g (d y) • F y) (hgd_diff.smul hF_diff)
    have h2 := vecDiv_smul hgd_diff hF_diff
    rw [vecDiv_congr_nhds hnear, h1, h2, hgrad_gd, inner_smul_left, starRingEnd_apply,
      star_trivial]
  rw [hdiv_prod, hdiv_F, mul_zero, add_zero]
  have hode_x := hode (d x) hdx_gt
  have hderiv_g : deriv g (d x) = -(d x ^ (Q - 1) * H_rad (d x) * v x ^ (p - 1)) := by
    dsimp [v, g] at hode_x ⊢
    linarith
  have hd_cancel : d x ^ (Q - 1) * d x ^ (-(Q - 1)) = 1 := by
    rw [← Real.rpow_add hdx_pos, add_neg_cancel, Real.rpow_zero]
  calc (-c₀) * (deriv g (d x) * ⟪gradient d x, F x⟫_ℝ) +
        matrixGradNormReal A d x ^ p * H_rad (d x) * v x ^ (p - 1)
      = deriv g (d x) * ((-c₀) * ⟪gradient d x, F x⟫_ℝ) +
          matrixGradNormReal A d x ^ p * H_rad (d x) * v x ^ (p - 1) := by ring
    _ = -(d x ^ (Q - 1) * H_rad (d x) * v x ^ (p - 1)) *
            (d x ^ (-(Q - 1)) * matrixGradNormReal A d x ^ p) +
          matrixGradNormReal A d x ^ p * H_rad (d x) * v x ^ (p - 1) := by
          rw [hderiv_g, hinner_dF]
    _ = -(d x ^ (Q - 1) * d x ^ (-(Q - 1))) *
            (matrixGradNormReal A d x ^ p * H_rad (d x) * v x ^ (p - 1)) +
          matrixGradNormReal A d x ^ p * H_rad (d x) * v x ^ (p - 1) := by ring
    _ = 0 := by rw [hd_cancel]; ring

end PDEtoODEReduction

section HardyBessel

variable {n : ℕ}

private lemma continuousOn_matrixGradNormReal {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : IsOpen s)
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : ContinuousOn A s) (hf : ContDiffOn ℝ 1 f s) :
    ContinuousOn (matrixGradNormReal A f) s := by
  have hgrad : ContinuousOn (gradient f) s := by
    have hfd : ContinuousOn (fderiv ℝ f) s := hf.continuousOn_fderiv_of_isOpen hs le_rfl
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      hfd
  have hsq : ContinuousOn (matrixGradNormSqReal A f) s := by
    rw [matrixGradNormSqReal_def]
    simp_rw [matrixGradInner_def, ← inner_matrixApply]
    exact hgrad.inner (continuousOn_matrixApply hA hgrad)
  exact hsq.sqrt

/-- General supersolution `L^p` Hardy inequality: if `v ∈ C^1(Ω)` is positive and satisfies
`div(W |∇v|_A^{p-2} A ∇v) + c_H v^{p-1} ≤ 0` on `Ω` with `C^1` flux, then for all
`u : 𝓓^{1}(Ω, ℂ)`, `∫ x in Ω, c_H x * ‖u x‖ ^ p ∂μ ≤ ∫ x in Ω, W x * |∇u|_A^p ∂μ`. -/
theorem hardy_bessel_of_super {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {W c_H v : EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ} (hp : 1 < p)
    (hA_psd : ∀ x ∈ Ω, (A x).PosSemidef) (hA_cont : ContinuousOn A Ω)
    (hW_cont : ContinuousOn W Ω) (hW_nn : ∀ x ∈ Ω, 0 ≤ W x)
    (hcH_cont : ContinuousOn c_H Ω)
    (hv_cd : ContDiffOn ℝ 1 v Ω) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (hflux_cd : ContDiffOn ℝ 1 (matrixWeightedFlux A W p v) Ω)
    (hpde : ∀ x ∈ Ω, vecDiv (matrixWeightedFlux A W p v) x + c_H x * v x ^ (p - 1) ≤ 0)
    (u : 𝓓^{1}(Ω, ℂ)) :
    ∫ x in (Ω : Set _), c_H x * ‖u x‖ ^ p ∂μ ≤
      ∫ x in (Ω : Set _), W x * matrixGradNorm A (u : _ → ℂ) x ^ p ∂μ := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := tsupport (u : _ → ℂ)
  have hK_comp : IsCompact K := u.hasCompactSupport.isCompact
  have hK_sub : K ⊆ Ω := u.tsupport_subset
  have hp0 : 0 < p := zero_lt_one.trans hp
  let φFun : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖u x‖ ^ p / v x ^ (p - 1)
  have hnorm_cd : ContDiffOn ℝ 1 (fun x ↦ ‖u x‖ ^ p) Ω :=
    (contDiffOn_norm_rpow hp Ω.isOpen u.contDiff.contDiffOn).1
  have hφ_cd : ContDiff ℝ 1 φFun := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · have hvp : ContDiffOn ℝ 1 (fun y ↦ v y ^ (p - 1)) Ω :=
        hv_cd.rpow_const_of_ne fun y hy ↦ (hv_pos y hy).ne'
      exact (hnorm_cd.div hvp fun y hy ↦ (Real.rpow_pos_of_pos (hv_pos y hy) _).ne').contDiffAt
        (Ω.isOpen.mem_nhds hx)
    · have hnx : x ∈ Kᶜ := fun h ↦ hx (hK_sub h)
      have heq : φFun =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (u : _ → ℂ)).isOpen_compl.mem_nhds hnx] with y hy
        have hu0 : (u : _ → ℂ) y = 0 := image_eq_zero_of_notMem_tsupport hy
        dsimp [φFun]
        rw [hu0, norm_zero, Real.zero_rpow hp0.ne', zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hφ_supp : tsupport φFun ⊆ K := by
    refine closure_minimal (Set.Subset.trans ?_ subset_closure) (isClosed_tsupport (u : _ → ℂ))
    intro y hy
    rw [Function.mem_support, ne_eq] at hy
    by_contra hny
    have hu0 : (u : _ → ℂ) y = 0 := Function.notMem_support.mp hny
    apply hy
    dsimp [φFun]
    rw [hu0, norm_zero, Real.zero_rpow hp0.ne', zero_div]
  let φ : 𝓓^{1}(Ω, ℝ) :=
    ⟨φFun, hφ_cd, u.hasCompactSupport.mono' ((subset_tsupport _).trans hφ_supp),
      hφ_supp.trans hK_sub⟩
  have hdiv := setIntegral_inner_gradient_eq_neg_integral_mul_vecDiv (μ := μ) hflux_cd φ
  have hLHS_int : Integrable (fun x ↦ c_H x * ‖u x‖ ^ p) (μ.restrict Ω) := by
    have hcont : ContinuousOn (fun x ↦ c_H x * ‖u x‖ ^ p) K :=
      (hcH_cont.mono hK_sub).mul
        (u.contDiff.continuous.norm.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn
    have hsupp : Function.support (fun x ↦ c_H x * ‖u x‖ ^ p) ⊆ K := fun x hx ↦ by
      rw [Function.mem_support, ne_eq] at hx
      by_contra hxK
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hxK, Real.zero_rpow hp0.ne'])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict hK_comp.measurableSet, Set.inter_eq_self_of_subset_left hK_sub]
    exact hcont.integrableOn_compact hK_comp
  have hRHS_int : Integrable (fun x ↦ W x * matrixGradNorm A (u : _ → ℂ) x ^ p) (μ.restrict Ω) := by
    have hre : ContDiffOn ℝ 1 (fun y ↦ ((u : _ → ℂ) y).re) Ω :=
      (Complex.reCLM.contDiff.comp u.contDiff).contDiffOn
    have him : ContDiffOn ℝ 1 (fun y ↦ ((u : _ → ℂ) y).im) Ω :=
      (Complex.imCLM.contDiff.comp u.contDiff).contDiffOn
    have hgn_re : ContinuousOn (matrixGradNormReal A fun y ↦ ((u : _ → ℂ) y).re) Ω :=
      continuousOn_matrixGradNormReal Ω.isOpen hA_cont hre
    have hgn_im : ContinuousOn (matrixGradNormReal A fun y ↦ ((u : _ → ℂ) y).im) Ω :=
      continuousOn_matrixGradNormReal Ω.isOpen hA_cont him
    have hgn_cont : ContinuousOn (fun x ↦ matrixGradNorm A (u : _ → ℂ) x ^ p) Ω := by
      have hsq : ContinuousOn (matrixGradNormSq A (u : _ → ℂ)) Ω := by
        rw [matrixGradNormSq_def]
        refine ((hgn_re.pow 2).add (hgn_im.pow 2)).congr fun x hx ↦ ?_
        simp only [Pi.add_apply, Pi.pow_apply]
        rw [matrixGradNormReal_apply, matrixGradNormReal_apply,
          Real.sq_sqrt (matrixGradNormSqReal_nonneg (hA_psd x hx) _),
          Real.sq_sqrt (matrixGradNormSqReal_nonneg (hA_psd x hx) _)]
      exact (hsq.sqrt.rpow_const fun _ _ ↦ Or.inr hp0.le).congr fun _ _ ↦ rfl
    have hsupp : Function.support (fun x ↦ W x * matrixGradNorm A (u : _ → ℂ) x ^ p) ⊆ K := by
      intro x hx
      rw [Function.mem_support, ne_eq] at hx
      by_contra hxK
      have hre0 : gradient (fun y ↦ ((u : _ → ℂ) y).re) x = 0 :=
        TauCeti.gradient_of_notMem_tsupport fun h ↦
          hxK (tsupport_comp_subset (f := (u : _ → ℂ)) Complex.zero_re h)
      have him0 : gradient (fun y ↦ ((u : _ → ℂ) y).im) x = 0 :=
        TauCeti.gradient_of_notMem_tsupport fun h ↦
          hxK (tsupport_comp_subset (f := (u : _ → ℂ)) Complex.zero_im h)
      have hgn0 : matrixGradNorm A (u : _ → ℂ) x = 0 := by
        simp [matrixGradNorm_apply, matrixGradNormSq_apply, matrixGradNormSqReal_apply,
          matrixGradInner_apply, hre0, him0]
      apply hx
      rw [hgn0, Real.zero_rpow hp0.ne', mul_zero]
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict hK_comp.measurableSet, Set.inter_eq_self_of_subset_left hK_sub]
    exact ((hW_cont.mul hgn_cont).mono hK_sub).integrableOn_compact hK_comp
  have hinner_int :
      Integrable (fun x ↦ ⟪gradient (φ : _ → ℝ) x, matrixWeightedFlux A W p v x⟫_ℝ)
        (μ.restrict Ω) := by
    have hKφ : IsCompact (tsupport (φ : _ → ℝ)) := φ.hasCompactSupport.isCompact
    have hcont : ContinuousOn
        (fun x ↦ ⟪gradient (φ : _ → ℝ) x, matrixWeightedFlux A W p v x⟫_ℝ)
        (tsupport (φ : _ → ℝ)) :=
      ((φ.contDiff.continuous_gradient one_ne_zero).continuousOn.mono φ.tsupport_subset).inner
        (hflux_cd.continuousOn.mono φ.tsupport_subset)
    have hsupp : Function.support
        (fun x ↦ ⟪gradient (φ : _ → ℝ) x, matrixWeightedFlux A W p v x⟫_ℝ) ⊆
        tsupport (φ : _ → ℝ) := fun x hx ↦ by
      rw [Function.mem_support, ne_eq] at hx
      by_contra hxn
      exact hx (by simp [TauCeti.gradient_of_notMem_tsupport hxn])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict hKφ.measurableSet,
      Set.inter_eq_self_of_subset_left φ.tsupport_subset]
    exact hcont.integrableOn_compact hKφ
  have hdiv_int :
      Integrable (fun x ↦ (φ : _ → ℝ) x * vecDiv (matrixWeightedFlux A W p v) x)
        (μ.restrict Ω) := by
    have hKφ : IsCompact (tsupport (φ : _ → ℝ)) := φ.hasCompactSupport.isCompact
    have hcont : ContinuousOn (fun x ↦ (φ : _ → ℝ) x * vecDiv (matrixWeightedFlux A W p v) x)
        (tsupport (φ : _ → ℝ)) :=
      (φ.contDiff.continuous.continuousOn).mul
        ((continuousOn_vecDiv Ω.isOpen hflux_cd).mono φ.tsupport_subset)
    have hsupp : Function.support
        (fun x ↦ (φ : _ → ℝ) x * vecDiv (matrixWeightedFlux A W p v) x) ⊆
        tsupport (φ : _ → ℝ) := fun x hx ↦ by
      rw [Function.mem_support, ne_eq] at hx
      by_contra hxn
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hxn])
    rw [← integrableOn_iff_integrable_of_support_subset hsupp, IntegrableOn,
      Measure.restrict_restrict hKφ.measurableSet,
      Set.inter_eq_self_of_subset_left φ.tsupport_subset]
    exact hcont.integrableOn_compact hKφ
  have h1 : 0 ≤ ∫ x in (Ω : Set _),
      (W x * matrixGradNorm A (u : _ → ℂ) x ^ p -
        ⟪gradient (φ : _ → ℝ) x, matrixWeightedFlux A W p v x⟫_ℝ) ∂μ := by
    refine setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦ ?_
    have hv_diff : DifferentiableAt ℝ v x :=
      (hv_cd.differentiableOn one_ne_zero x hx).differentiableAt (Ω.isOpen.mem_nhds hx)
    have hpic := piconeFirstR_nonneg hp Ω.isOpen u.contDiff.contDiffOn hv_diff hx
      (hA_psd x hx) (hv_pos x hx)
    have heq : W x * piconeFirstR A p (u : _ → ℂ) v x =
        W x * matrixGradNorm A (u : _ → ℂ) x ^ p -
          ⟪gradient (φ : _ → ℝ) x, matrixWeightedFlux A W p v x⟫_ℝ := by
      rw [piconeFirstR_apply, inner_gradient_matrixWeightedFlux]
      change W x * (matrixGradNorm A (u : _ → ℂ) x ^ p -
          matrixGradInner A (fun y ↦ ‖(u : _ → ℂ) y‖ ^ p / v y ^ (p - 1)) v x *
            matrixGradNormReal A v x ^ (p - 2)) =
        W x * matrixGradNorm A (u : _ → ℂ) x ^ p -
          W x * matrixGradInner A (fun y ↦ ‖(u : _ → ℂ) y‖ ^ p / v y ^ (p - 1)) v x *
            matrixGradNormReal A v x ^ (p - 2)
      ring
    rw [← heq]
    exact mul_nonneg (hW_nn x hx) hpic
  have h2 : ∫ x in (Ω : Set _), c_H x * ‖u x‖ ^ p ∂μ ≤
      -∫ x in (Ω : Set _), (φ : _ → ℝ) x * vecDiv (matrixWeightedFlux A W p v) x ∂μ := by
    rw [← integral_neg]
    refine integral_mono_ae hLHS_int hdiv_int.neg ?_
    refine (ae_restrict_iff' Ω.isOpen.measurableSet).mpr (ae_of_all _ fun x hx ↦ ?_)
    have hφ_nn : 0 ≤ (φ : _ → ℝ) x := by
      change 0 ≤ ‖u x‖ ^ p / v x ^ (p - 1)
      exact div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (hv_pos x hx).le _)
    have hvp : v x ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos (hv_pos x hx) _).ne'
    have hcalc : c_H x * ‖u x‖ ^ p = (φ : _ → ℝ) x * (c_H x * v x ^ (p - 1)) := by
      change c_H x * ‖u x‖ ^ p = (‖u x‖ ^ p / v x ^ (p - 1)) * (c_H x * v x ^ (p - 1))
      field_simp
    have hle : c_H x * v x ^ (p - 1) ≤ -vecDiv (matrixWeightedFlux A W p v) x := by
      linarith [hpde x hx]
    dsimp only
    rw [hcalc]
    simpa only [mul_neg] using mul_le_mul_of_nonneg_left hle hφ_nn
  rw [integral_sub hRHS_int hinner_int, hdiv] at h1
  linarith

/-- **Theorem 2.2 (Weighted `L^p` Hardy inequality with Bessel pair `(W, H)`)**:
for `1 < p < Q`, `0 < r₀`, a continuous symmetric positive semidefinite matrix field `A(x)` on an
open set `Ω`, a `C^1` positive fundamental solution `Φ` solving `\mathcal{L}_{p,A} Φ = 0` on `Ω`
with `C^1` flux and `d(x) = Φ(x)^{(p-1)/(p-Q)} > r₀` on `Ω`, and positive continuous functions
`W_rad, H_rad` on `[r₀, ∞)` satisfying the Agarwal–Bohner–Li conditions
(2.9)–(2.10),
`∫ x in Ω, |∇d|_A^p H_rad(d(x)) ‖u x‖ ^ p ∂μ ≤ ∫ x in Ω, W_rad(d(x)) |∇u|_A^p ∂μ`
for all `u : 𝓓^{1}(Ω, ℂ)`. -/
theorem hardy_bessel {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} {W_rad H_rad : ℝ → ℝ}
    {p Q r₀ : ℝ} (hp : 1 < p) (hpQ : p < Q) (hr₀ : 0 < r₀)
    (hA_psd : ∀ x ∈ Ω, (A x).PosSemidef) (hA_cont : ContinuousOn A Ω)
    (hΦ_cd : ContDiffOn ℝ 1 Φ Ω) (hΦ_pos : ∀ x ∈ Ω, 0 < Φ x)
    (hflux_cd : ContDiffOn ℝ 1 (matrixWeightedFlux A (fun _ ↦ 1) p Φ) Ω)
    (hflux_div : ∀ x ∈ Ω, matrixPLaplacian A p Φ x = 0)
    (hW_cont : ContinuousOn W_rad (Set.Ici r₀)) (hW_pos : ∀ r ∈ Set.Ici r₀, 0 < W_rad r)
    (hH_cont : ContinuousOn H_rad (Set.Ici r₀)) (hH_pos : ∀ r ∈ Set.Ici r₀, 0 < H_rad r)
    (hH_int : IntegrableOn (fun s ↦ s ^ (Q - 1) * H_rad s) (Set.Ici r₀))
    (hcond_int : IntegrableOn
      (fun s ↦ (ablPhi (fun t ↦ t ^ (Q - 1) * H_rad t) s / (s ^ (Q - 1) * W_rad s)) ^
        (1 / (p - 1))) (Set.Ici r₀))
    (hcond_le : ∫ s in Set.Ici r₀,
      (ablPhi (fun t ↦ t ^ (Q - 1) * H_rad t) s / (s ^ (Q - 1) * W_rad s)) ^ (1 / (p - 1)) ≤
      1 / (2 * (p - 1)))
    (hr₀_dom : ∀ x ∈ Ω, r₀ < quasiNorm p Q Φ x)
    (u : 𝓓^{1}(Ω, ℂ)) :
    let d := quasiNorm p Q Φ
    ∫ x in (Ω : Set _), matrixGradNormReal A d x ^ p * H_rad (d x) * ‖u x‖ ^ p ∂μ ≤
      ∫ x in (Ω : Set _), W_rad (d x) * matrixGradNorm A (u : _ → ℂ) x ^ p ∂μ := by
  intro d
  let a : ℝ → ℝ := fun s ↦ s ^ (Q - 1) * W_rad s
  let b : ℝ → ℝ := fun s ↦ s ^ (Q - 1) * H_rad s
  have ha_cont : ContinuousOn a (Set.Ici r₀) :=
    (continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le hr₀ hs).ne').mul hW_cont
  have ha_pos : ∀ s ∈ Set.Ici r₀, 0 < a s := fun s hs ↦
    mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hr₀ hs) _) (hW_pos s hs)
  have hb_cont : ContinuousOn b (Set.Ici r₀) :=
    (continuousOn_id.rpow_const fun s hs ↦ Or.inl (lt_of_lt_of_le hr₀ hs).ne').mul hH_cont
  have hb_pos : ∀ s ∈ Set.Ici r₀, 0 < b s := fun s hs ↦
    mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le hr₀ hs) _) (hH_pos s hs)
  obtain ⟨y, _, hy_c1, _, hy_pos, hflux_diff, hode⟩ :=
    exists_positive_halfLinear_sol_of_agarwalBohnerLi hp ha_cont ha_pos hb_cont hb_pos hH_int
      hcond_int hcond_le
  obtain ⟨hv_cd, hv_pos, hflux_v_cd, hpde⟩ :=
    vecDiv_matrixWeightedFlux_comp_quasiNorm hp hpQ hr₀.le hA_psd hΦ_cd hΦ_pos hflux_cd hflux_div
      (hH_cont.mono Set.Ioi_subset_Ici_self) hy_c1 (fun r hr ↦ (hy_pos r hr).1)
      (fun r hr ↦ (hy_pos r hr).2) (by simpa [a, mul_assoc] using hflux_diff)
      (by simpa [a, b, mul_assoc] using hode) hr₀_dom
  have hd_cd : ContDiffOn ℝ 1 d Ω := contDiffOn_quasiNorm hΦ_cd hΦ_pos
  have hW_comp_cont : ContinuousOn (fun x ↦ W_rad (d x)) Ω :=
    hW_cont.comp hd_cd.continuousOn fun x hx ↦ (hr₀_dom x hx).le
  have hW_comp_nn : ∀ x ∈ Ω, 0 ≤ W_rad (d x) :=
    fun x hx ↦ (hW_pos (d x) (hr₀_dom x hx).le).le
  have hcH_cont : ContinuousOn (fun x ↦ matrixGradNormReal A d x ^ p * H_rad (d x)) Ω := by
    have hgn := (continuousOn_matrixGradNormReal Ω.isOpen hA_cont hd_cd).rpow_const
      fun _ _ ↦ Or.inr (zero_le_one.trans hp.le)
    exact hgn.mul (hH_cont.comp hd_cd.continuousOn fun x hx ↦ (hr₀_dom x hx).le)
  exact hardy_bessel_of_super hp hA_psd hA_cont hW_comp_cont hW_comp_nn hcH_cont hv_cd hv_pos
    hflux_v_cd (fun x hx ↦ (hpde x hx).le) u

/-- Half-closed `r₀ ≤ d(x)` corollary of `hardy_bessel` when the integral hypotheses hold on a
slightly larger ray `Set.Ici r₀'` (`0 < r₀' < r₀`). -/
theorem hardy_bessel_Ici_of_lt {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} {W_rad H_rad : ℝ → ℝ}
    {p Q r₀' r₀ : ℝ} (hp : 1 < p) (hpQ : p < Q) (hr₀' : 0 < r₀') (hr₀_lt : r₀' < r₀)
    (hA_psd : ∀ x ∈ Ω, (A x).PosSemidef) (hA_cont : ContinuousOn A Ω)
    (hΦ_cd : ContDiffOn ℝ 1 Φ Ω) (hΦ_pos : ∀ x ∈ Ω, 0 < Φ x)
    (hflux_cd : ContDiffOn ℝ 1 (matrixWeightedFlux A (fun _ ↦ 1) p Φ) Ω)
    (hflux_div : ∀ x ∈ Ω, matrixPLaplacian A p Φ x = 0)
    (hW_cont : ContinuousOn W_rad (Set.Ici r₀')) (hW_pos : ∀ r ∈ Set.Ici r₀', 0 < W_rad r)
    (hH_cont : ContinuousOn H_rad (Set.Ici r₀')) (hH_pos : ∀ r ∈ Set.Ici r₀', 0 < H_rad r)
    (hH_int : IntegrableOn (fun s ↦ s ^ (Q - 1) * H_rad s) (Set.Ici r₀'))
    (hcond_int : IntegrableOn
      (fun s ↦ (ablPhi (fun t ↦ t ^ (Q - 1) * H_rad t) s / (s ^ (Q - 1) * W_rad s)) ^
        (1 / (p - 1))) (Set.Ici r₀'))
    (hcond_le : ∫ s in Set.Ici r₀',
      (ablPhi (fun t ↦ t ^ (Q - 1) * H_rad t) s / (s ^ (Q - 1) * W_rad s)) ^ (1 / (p - 1)) ≤
      1 / (2 * (p - 1)))
    (hr₀_dom : ∀ x ∈ Ω, r₀ ≤ quasiNorm p Q Φ x)
    (u : 𝓓^{1}(Ω, ℂ)) :
    let d := quasiNorm p Q Φ
    ∫ x in (Ω : Set _), matrixGradNormReal A d x ^ p * H_rad (d x) * ‖u x‖ ^ p ∂μ ≤
      ∫ x in (Ω : Set _), W_rad (d x) * matrixGradNorm A (u : _ → ℂ) x ^ p ∂μ :=
  hardy_bessel hp hpQ hr₀' hA_psd hA_cont hΦ_cd hΦ_pos hflux_cd hflux_div hW_cont hW_pos
    hH_cont hH_pos hH_int hcond_int hcond_le (fun x hx ↦ lt_of_lt_of_le hr₀_lt (hr₀_dom x hx)) u

end HardyBessel

section Witness

private lemma posSemidef_one_three : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
  refine ⟨Matrix.isHermitian_one, fun z ↦ ?_⟩
  have hsum : (z.sum fun r xr ↦ z.sum fun c xc ↦
      star xr * (1 : Matrix (Fin 3) (Fin 3) ℝ) r c * xc) = ∑ r ∈ z.support, z r * z r := by
    simp only [Finsupp.sum, star_trivial, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp [hr]
  rw [hsum]
  exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (z j)

/-- Concrete non-vacuity witness for Theorem 2.2 (`hardy_bessel`) on
`EuclideanSpace ℝ (Fin 3)` with `A = I_3`, `p = 2`, `Q = 3`, `r₀ = 1`, `Ω = {x | 1 < ‖x‖}`,
`Φ(x) = ‖x‖⁻¹` (so `d(x) = ‖x‖`), `W(r) = 1`, `H(r) = 1 / (8 * r ^ 4)`, and a nontrivial radial
bump `u ∈ 𝓓^{1}(Ω, ℂ)` supported inside `{x | 2 ≤ ‖x‖ ≤ 3}` with `u (5/2, 0, 0) = 1`. -/
theorem hardy_bessel_witness_three
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [μ.IsAddHaarMeasure] :
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨{x | 1 < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩
    ∃ u : 𝓓^{1}(Ω, ℂ),
      0 < ∫ x in (Ω : Set _), (1 / (8 * ‖x‖ ^ 4)) * ‖u x‖ ^ 2 ∂μ ∧
        ∫ x in (Ω : Set _), (1 / (8 * ‖x‖ ^ 4)) * ‖u x‖ ^ 2 ∂μ ≤
          ∫ x in (Ω : Set _), matrixGradNorm (fun _ ↦ 1) (u : _ → ℂ) x ^ 2 ∂μ := by
  intro Ω
  let A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
  let Φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ (-1 : ℝ)
  let W_rad : ℝ → ℝ := fun _ ↦ 1
  let H_rad : ℝ → ℝ := fun r ↦ 1 / (8 * r ^ 4)
  have hΦ_cd2 : ContDiffOn ℝ 2 Φ Ω := by
    rw [Ω.isOpen.contDiffOn_iff]
    intro x hx
    have hx_ne : ‖x‖ ^ 2 ≠ 0 := by
      have : 1 < ‖x‖ := hx
      positivity
    have hcomp : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ (‖y‖ ^ 2) ^ (-1 / 2 : ℝ)) x :=
      (Real.contDiffAt_rpow_const_of_ne hx_ne).comp x (contDiff_norm_sq ℝ).contDiffAt
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    dsimp [Φ]
    rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
    congr 1; push_cast; ring
  have hΦ_cd1 : ContDiffOn ℝ 1 Φ Ω := hΦ_cd2.of_le (by norm_num)
  have hΦ_pos : ∀ x ∈ Ω, 0 < Φ x := fun x hx ↦
    Real.rpow_pos_of_pos (lt_trans zero_lt_one hx) _
  have hd_eq : ∀ x ∈ Ω, quasiNorm 2 3 Φ x = ‖x‖ := fun x hx ↦ by
    rw [quasiNorm_of_pos (hΦ_pos x hx)]
    dsimp [Φ]
    rw [← Real.rpow_mul (norm_nonneg x)]
    norm_num
  have hflux_cd : ContDiffOn ℝ 1 (matrixWeightedFlux A (fun _ ↦ 1) 2 Φ) Ω :=
    contDiffOn_matrixWeightedFlux_two (fun _ _ ↦ contDiffOn_const) contDiffOn_const hΦ_cd2
      Ω.isOpen
  have hflux_div : ∀ x ∈ Ω, matrixPLaplacian A 2 Φ x = 0 := fun x hx ↦ by
    have hnear : matrixWeightedFlux A (fun _ ↦ 1) 2 Φ =ᶠ[𝓝 x] gradient Φ := by
      filter_upwards with y
      rw [matrixWeightedFlux_apply, sub_self, Real.rpow_zero, one_mul, one_smul]
      ext i
      simp [A]
    rw [matrixPLaplacian_apply, vecDiv_congr_nhds hnear,
      vecDiv_gradient_eq_laplacian (hΦ_cd2.contDiffAt (Ω.isOpen.mem_nhds hx))]
    have hx_pos : 0 < ‖x‖ := lt_trans zero_lt_one hx
    have hx2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
    let F : ℝ → ℝ := fun t ↦ t ^ (-1 / 2 : ℝ)
    let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y‖ ^ 2
    have hF : ContDiffAt ℝ 2 F (q x) := Real.contDiffAt_rpow_const_of_ne hx2_pos.ne'
    have hq : ContDiffAt ℝ 2 q x := (contDiff_norm_sq ℝ).contDiffAt
    have hfun : Φ = F ∘ q := by
      ext y
      dsimp [Φ, F, q]
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
      congr 1; push_cast; ring
    have hd1 : deriv F =ᶠ[𝓝 (q x)] fun t ↦ (-1 / 2 : ℝ) * t ^ (-3 / 2 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx2_pos] with t ht
      have := (Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl (ne_of_gt ht))).deriv
      simpa [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num] using this
    have hd2 : deriv (deriv F) (q x) = (3 / 4 : ℝ) * (q x) ^ (-5 / 2 : ℝ) := by
      rw [hd1.deriv_eq]
      have h := (Real.hasDerivAt_rpow_const (p := (-3 / 2 : ℝ))
        (Or.inl hx2_pos.ne')).const_mul (-1 / 2 : ℝ)
      rw [h.deriv]
      dsimp [q]
      norm_num
      ring
    have hgrad_q : ‖gradient q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
      have hg : gradient q x = (2 : ℝ) • x := by
        have hfd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
        rw [gradient, hfd.fderiv]
        apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
        ext w
        simp [InnerProductSpace.toDual_apply_apply]
      rw [hg, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
      ring
    have hΔq : Δ q x = 6 := by
      rw [TauCeti.laplacian_norm_sq x]
      norm_num
    have hpow1 : (q x) ^ (-5 / 2 : ℝ) * ‖x‖ ^ 2 = ‖x‖ ^ (-3 : ℝ) := by
      dsimp [q]
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x), ← Real.rpow_add hx_pos]
      congr 1; push_cast; ring
    have hpow2 : (q x) ^ (-3 / 2 : ℝ) = ‖x‖ ^ (-3 : ℝ) := by
      dsimp [q]
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
      congr 1; push_cast; ring
    rw [hfun, hF.laplacian_comp hq, hd2, hd1.eq_of_nhds, hgrad_q, hΔq]
    calc -((3 / 4 : ℝ) * (q x) ^ (-5 / 2 : ℝ) * (4 * ‖x‖ ^ 2) +
          (-1 / 2 : ℝ) * (q x) ^ (-3 / 2 : ℝ) * 6)
        = -(3 * ((q x) ^ (-5 / 2 : ℝ) * ‖x‖ ^ 2) - 3 * (q x) ^ (-3 / 2 : ℝ)) := by ring
      _ = 0 := by rw [hpow1, hpow2]; ring
  have hH_int : IntegrableOn (fun s ↦ s ^ ((3 : ℝ) - 1) * H_rad s) (Set.Ici (1 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hrpow : IntegrableOn (fun s : ℝ ↦ (1 / 8 : ℝ) * s ^ (-2 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    refine hrpow.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    have hs_pos : 0 < s := lt_trans zero_lt_one hs
    dsimp [H_rad]
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le,
      Real.rpow_natCast, show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
  have hcond_eq : Set.EqOn
      (fun s ↦ (ablPhi (fun t ↦ t ^ ((3 : ℝ) - 1) * H_rad t) s /
        (s ^ ((3 : ℝ) - 1) * W_rad s)) ^ (1 / ((2 : ℝ) - 1)))
      (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ (-3 : ℝ)) (Set.Ioi (1 : ℝ)) := fun s hs ↦ by
    have hs_pos : 0 < s := lt_trans zero_lt_one hs
    have habl : ablPhi (fun t ↦ t ^ ((3 : ℝ) - 1) * H_rad t) s = 1 / (4 * s) := by
      rw [← ablPhi_inv_sq hs_pos, ablPhi_apply, ablPhi_apply]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le hs_pos ht
      dsimp [H_rad]
      rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    dsimp only [W_rad]
    rw [show (1 / ((2 : ℝ) - 1)) = 1 by norm_num, Real.rpow_one, habl,
      show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_one,
      show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs_pos.le, Real.rpow_natCast]
    field_simp
  have hcond_int : IntegrableOn
      (fun s ↦ (ablPhi (fun t ↦ t ^ ((3 : ℝ) - 1) * H_rad t) s /
        (s ^ ((3 : ℝ) - 1) * W_rad s)) ^ (1 / ((2 : ℝ) - 1))) (Set.Ici (1 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hrpow3 : IntegrableOn (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ (-3 : ℝ)) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    exact hrpow3.congr_fun (fun s hs ↦ (hcond_eq hs).symm) measurableSet_Ioi
  have hcond_le : ∫ s in Set.Ici (1 : ℝ),
      (ablPhi (fun t ↦ t ^ ((3 : ℝ) - 1) * H_rad t) s /
        (s ^ ((3 : ℝ) - 1) * W_rad s)) ^ (1 / ((2 : ℝ) - 1)) ≤
      1 / (2 * ((2 : ℝ) - 1)) := by
    rw [integral_Ici_eq_integral_Ioi, setIntegral_congr_fun measurableSet_Ioi hcond_eq,
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  let uFun : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦
    (Real.smoothTransition (1 / 4 - (‖x‖ ^ 2 - 25 / 4) ^ 2) : ℂ)
  have hu_cd : ContDiff ℝ 1 uFun :=
    Complex.ofRealCLM.contDiff.comp
      (Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (((contDiff_norm_sq ℝ).sub contDiff_const).pow 2)))
  have hsupp_sub : Function.support uFun ⊆ Metric.closedBall 0 3 ∩ (Metric.ball 0 2)ᶜ := by
    intro x hx
    rw [Function.mem_support, ne_eq] at hx
    have hpos : 0 < 1 / 4 - (‖x‖ ^ 2 - 25 / 4) ^ 2 := by
      by_contra hle
      have hle' : 1 / 4 - (‖x‖ ^ 2 - 25 / 4) ^ 2 ≤ 0 := not_lt.mp hle
      have h0 : Real.smoothTransition (1 / 4 - (‖x‖ ^ 2 - 25 / 4) ^ 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos hle'
      exact hx (by dsimp [uFun]; rw [h0, Complex.ofReal_zero])
    have hsq_lt : (‖x‖ ^ 2 - 25 / 4) ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith
    have habs : |‖x‖ ^ 2 - 25 / 4| < 1 / 2 := by
      rw [← sq_abs] at hsq_lt
      nlinarith [abs_nonneg (‖x‖ ^ 2 - 25 / 4)]
    rw [abs_sub_lt_iff] at habs
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg x]
    · rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
      nlinarith [norm_nonneg x]
  have hclosed_ring : IsClosed (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3 ∩
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2)ᶜ) :=
    Metric.isClosed_closedBall.inter Metric.isOpen_ball.isClosed_compl
  have hts_ring : tsupport uFun ⊆ Metric.closedBall 0 3 ∩ (Metric.ball 0 2)ᶜ :=
    closure_minimal hsupp_sub hclosed_ring
  have huc : HasCompactSupport uFun :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 3)
      (hsupp_sub.trans Set.inter_subset_left)
  have hts_sub : tsupport uFun ⊆ (Ω : Set _) := by
    intro x hx
    have hmem := (hts_ring hx).2
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hmem
    change 1 < ‖x‖
    linarith
  let u : 𝓓^{1}(Ω, ℂ) := ⟨uFun, hu_cd, huc, hts_sub⟩
  have hineq := hardy_bessel (μ := μ) (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
    zero_lt_one (fun _ _ ↦ posSemidef_one_three) continuousOn_const hΦ_cd1 hΦ_pos hflux_cd
    hflux_div continuousOn_const (fun _ _ ↦ zero_lt_one)
    (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 4)) fun r hr ↦ by
      have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
      exact mul_ne_zero (by positivity) (pow_ne_zero 4 hr0.ne'))
    (fun r hr ↦ by
      have : 0 < r := lt_of_lt_of_le zero_lt_one hr; dsimp [H_rad]; positivity)
    hH_int hcond_int hcond_le (fun x hx ↦ by rw [hd_eq x hx]; exact hx) u
  have hgn_d_eq : ∀ x ∈ Ω, matrixGradNormReal A (quasiNorm 2 3 Φ) x = 1 := fun x hx ↦ by
    have hnear : quasiNorm 2 3 Φ =ᶠ[𝓝 x] fun y ↦ ‖y‖ := by
      filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
      exact hd_eq y hy
    have hx_ne : x ≠ 0 := by
      have : 1 < ‖x‖ := hx
      exact norm_ne_zero_iff.mp (by positivity)
    have hgrad_norm : gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖) x = ‖x‖⁻¹ • x := by
      have hsq_pos : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne)
      have hfd_sq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      have hfd_sqrt := (Real.hasDerivAt_sqrt hsq_pos).comp_hasFDerivAt x hfd_sq
      have hfun_norm : ((fun t : ℝ ↦ Real.sqrt t) ∘ fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) =
          fun y ↦ ‖y‖ := by
        ext y; exact Real.sqrt_sq (norm_nonneg y)
      rw [hfun_norm] at hfd_sqrt
      rw [gradient, hfd_sqrt.fderiv]
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
      ext w
      simp only [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
        smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
      have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
      rw [Real.sqrt_sq (norm_nonneg x), real_inner_comm]
      ring
    rw [matrixGradNormReal_apply, matrixGradNormSqReal_apply, matrixGradInner_apply, gradient,
      hnear.fderiv_eq, ← gradient, hgrad_norm]
    have hinner1 : TauCeti.PDE.matrixBilinearForm (A x) (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) = 1 := by
      rw [← inner_matrixApply, show matrixApply (A x) (‖x‖⁻¹ • x) = ‖x‖⁻¹ • x by
        ext i; simp [A]]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
      field_simp
    rw [hinner1, Real.sqrt_one]
  have hL_eq : ∫ x in (Ω : Set _),
      matrixGradNormReal A (quasiNorm 2 3 Φ) x ^ (2 : ℝ) * H_rad (quasiNorm 2 3 Φ x) *
        ‖(u : _ → ℂ) x‖ ^ (2 : ℝ) ∂μ =
      ∫ x in (Ω : Set _), (1 / (8 * ‖x‖ ^ 4)) * ‖(u : _ → ℂ) x‖ ^ 2 ∂μ := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ ?_
    rw [hgn_d_eq x hx, hd_eq x hx]
    dsimp [H_rad]
    simp
  have hR_eq : ∫ x in (Ω : Set _),
      W_rad (quasiNorm 2 3 Φ x) * matrixGradNorm A (u : _ → ℂ) x ^ (2 : ℝ) ∂μ =
      ∫ x in (Ω : Set _), matrixGradNorm A (u : _ → ℂ) x ^ 2 ∂μ := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    dsimp [W_rad]
    simp
  change ∫ x in (Ω : Set _),
      matrixGradNormReal A (quasiNorm 2 3 Φ) x ^ (2 : ℝ) * H_rad (quasiNorm 2 3 Φ x) *
        ‖(u : _ → ℂ) x‖ ^ (2 : ℝ) ∂μ ≤
      ∫ x in (Ω : Set _),
        W_rad (quasiNorm 2 3 Φ x) * matrixGradNorm A (u : _ → ℂ) x ^ (2 : ℝ) ∂μ at hineq
  rw [hL_eq, hR_eq] at hineq
  refine ⟨u, ?_, hineq⟩
  have hcont_all : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (1 / (8 * ‖x‖ ^ 4)) * ‖(u : _ → ℂ) x‖ ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2
    · have hev : (fun y : EuclideanSpace ℝ (Fin 3) ↦
          (1 / (8 * ‖y‖ ^ 4)) * ‖(u : _ → ℂ) y‖ ^ 2) =ᶠ[𝓝 x] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        have hny : y ∉ tsupport uFun := fun h ↦ (hts_ring h).2 hy
        simp [u, image_eq_zero_of_notMem_tsupport hny]
      exact continuousAt_const.congr hev.symm
    · have hne0 : ‖x‖ ≠ 0 := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
        linarith
      exact (continuousAt_const.div (continuousAt_const.mul (continuous_norm.continuousAt.pow 4))
        (mul_ne_zero (by norm_num) (pow_ne_zero 4 hne0))).mul
        (u.contDiff.continuous.continuousAt.norm.pow 2)
  have hsupp_prod : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (1 / (8 * ‖x‖ ^ 4)) * ‖(u : _ → ℂ) x‖ ^ 2) := by
    refine huc.mono fun x hx ↦ ?_
    rw [Function.mem_support, ne_eq] at hx ⊢
    intro h0
    apply hx
    simp [u, h0]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (1 / (8 * ‖x‖ ^ 4)) * ‖(u : _ → ℂ) x‖ ^ 2) μ :=
    hcont_all.integrable_of_hasCompactSupport hsupp_prod
  have hset_eq : ∫ x in (Ω : Set _), (1 / (8 * ‖x‖ ^ 4)) * ‖(u : _ → ℂ) x‖ ^ 2 ∂μ =
      ∫ x, (1 / (8 * ‖x‖ ^ 4)) * ‖(u : _ → ℂ) x‖ ^ 2 ∂μ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnx : x ∉ tsupport uFun := fun h ↦ hx (hts_sub h)
    simp [u, image_eq_zero_of_notMem_tsupport hnx]
  rw [hset_eq, integral_pos_iff_support_of_nonneg (fun x ↦ mul_nonneg (by positivity)
    (sq_nonneg _)) hint]
  let x₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (5 / 2 : ℝ)
  have hx₀_norm : ‖x₀‖ = 5 / 2 := by
    simp only [x₀, PiLp.norm_single]
    norm_num
  have hx₀_pos : 0 < (1 / (8 * ‖x₀‖ ^ 4)) * ‖(u : _ → ℂ) x₀‖ ^ 2 := by
    have hst : 0 < Real.smoothTransition (1 / 4 - (‖x₀‖ ^ 2 - 25 / 4) ^ 2) := by
      rw [hx₀_norm]
      apply Real.smoothTransition.pos_of_pos
      norm_num
    have hu_pos : 0 < ‖(u : _ → ℂ) x₀‖ := by
      change 0 < ‖(Real.smoothTransition (1 / 4 - (‖x₀‖ ^ 2 - 25 / 4) ^ 2) : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg hst.le]
      exact hst
    refine mul_pos ?_ (sq_pos_of_pos hu_pos)
    rw [hx₀_norm]
    norm_num
  have hopen_supp : IsOpen (Function.support fun x : EuclideanSpace ℝ (Fin 3) ↦
      (1 / (8 * ‖x‖ ^ 4)) * ‖(u : _ → ℂ) x‖ ^ 2) :=
    hcont_all.isOpen_support
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.isOpen_iff.mp hopen_supp x₀ (Function.mem_support.mpr hx₀_pos.ne')
  exact lt_of_lt_of_le (Metric.measure_ball_pos μ x₀ hr_pos) (measure_mono hr_sub)

end Witness

end Papers.arxiv_2101_07008

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tee-How Loo, Avik De, "A classification of
   conformally flat generalized Ricci recurrent pseudo-Riemannian manifolds", arXiv:2107.05389
   (v1), https://arxiv.org/abs/2107.05389, DOI: https://doi.org/10.1142/S0219887822500232.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.ContMDiff.Log
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Cotton
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.LinearAlgebra.BilinearForm.KulkarniNomizu

import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Pseudo-Riemannian Conformal Rescaling and Local Conformal Flatness

Conformal geometry of smooth symmetric nondegenerate metrics (`ContMDiffNondegenerateMetric`) of
arbitrary signature under standard Lean axioms, together with the gradient, Hessian, Laplacian,
Schouten, Weyl, and Cotton tensors and their conformal transformation laws.

## Main declarations

- `Papers.arxiv_2107_05389.rescale`: conformal rescaling `f • g` of a smooth nondegenerate metric
  by a positive smooth function, preserving metric signature (`signature_rescale`).
- `Papers.arxiv_2107_05389.curvatureTensor_leviCivitaConnection_congr_nhds`: germ invariance of
  the Levi-Civita curvature tensor when two smooth nondegenerate metrics agree near a point.
- `Papers.arxiv_2107_05389.IsLocallyConformallyFlat`: local conformal flatness of a smooth
  nondegenerate metric, together with rescaling invariance (`isLocallyConformallyFlat_rescale_iff`)
  and local neighborhood extension (`isLocallyConformallyFlat_of_exists_nhds`).
- `Papers.arxiv_2107_05389.metricGrad`, `metricGradNormSq`, `metricHessian`, `metricLaplacian`:
  pseudo-Riemannian gradient, squared gradient norm, Hessian, and Laplace-Beltrami operator.
- `Papers.arxiv_2107_05389.schoutenTensor`, `weylTensor`, `derivSchoutenTensor`, `cottonTensor`:
  pseudo-Riemannian Schouten, Weyl, differentiated Schouten, and Cotton tensors, with their exact
  conformal transformation laws (`leviCivitaConnection_rescale_apply`, `curvatureTensor_rescale`,
  `ricciTensor_rescale`, `scalarCurvature_rescale`, `schoutenTensor_rescale`,
  `weylTensor_rescale`, `cottonTensor_rescale`).

## Source correspondence

- `main.tex` (`arXiv:2107.05389v1`):
  - Section 2 (conformal flatness background for Eqs. (2) and (3)).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Set TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2107_05389

/-! ### 1. Smoothness Instance for Pseudo-Riemannian Levi-Civita Connections -/

local instance instContMDiffLeviCivitaCF
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-! ### 2. Conformal Rescaling, Germ Locality, and Local Conformal Flatness -/

section RescaleAndLocality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Conformal rescaling `f • g` of a smooth symmetric nondegenerate metric `g` by a smooth positive
function `f : M → ℝ`. -/
def rescale (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) :
    ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection := ⟨fun x ↦ f x • g x, hf.smul_section g.contMDiff⟩
  symm x := ⟨fun v w ↦ by change f x * g x v w = f x * g x w v; rw [g.apply_comm x v w]⟩
  nondegenerate x := by
    have hsep : ∀ u : TangentSpace I x, (∀ v, (f x • g x).toBilinForm u v = 0) → u = 0 :=
      fun u hu ↦ (g.nondegenerate x).1 u fun v ↦
        (mul_eq_zero.mp (hu v : f x * g x u v = 0)).resolve_left (hf_pos x).ne'
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
      change f x * g x v u = 0; rw [g.apply_comm x v u]; exact hv u⟩

/-- Definitional unfolding of `rescale` on the underlying continuous bilinear form field. -/
theorem rescale_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) (x : M) :
    rescale g f hf hf_pos x = f x • g x := by rfl

/-- Pointwise evaluation of a conformally rescaled nondegenerate metric. -/
@[simp, grind =] theorem rescale_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) (x : M)
    (v w : TangentSpace I x) :
    rescale g f hf hf_pos x v w = f x * g x v w := by rfl

/-- Rescaling by the constant function `1` leaves a nondegenerate metric unchanged. -/
@[simp] theorem rescale_one (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    rescale g (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_pos) = g := by ext x v w; simp

/-- Iterated conformal rescaling multiplies the conformal factors. -/
theorem rescale_rescale (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hh_pos : ∀ x, 0 < h x) :
    rescale (rescale g f hf hf_pos) h hh hh_pos =
      rescale g (fun x ↦ h x * f x) (hh.mul hf) (fun x ↦ mul_pos (hh_pos x) (hf_pos x)) := by
  ext x v w; simp [mul_assoc]

/-- Conformal rescaling by `f⁻¹` undoes conformal rescaling by `f`. -/
theorem rescale_inv_rescale (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) :
    rescale (rescale g f hf hf_pos) (fun x ↦ (f x)⁻¹) (hf.inv₀ fun x ↦ (hf_pos x).ne')
      (fun x ↦ inv_pos.2 (hf_pos x)) = g := by
  ext x v w; simp only [rescale_apply]; rw [← mul_assoc, inv_mul_cancel₀ (hf_pos x).ne', one_mul]

/-- Conformal rescaling by a positive function preserves the positive and negative inertia indices
of a smooth nondegenerate metric at every point. -/
@[simp] theorem signature_rescale (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) (x : M) :
    (rescale g f hf hf_pos).signature x = g.signature x := by
  have hQ : ((rescale g f hf hf_pos) x).toBilinForm.toQuadraticMap =
      f x • (g x).toBilinForm.toQuadraticMap := by ext v; rfl
  ext <;> simp only [ContMDiffNondegenerateMetric.signature_fst,
    ContMDiffNondegenerateMetric.signature_snd, hQ,
    QuadraticForm.sigPos_smul_of_pos _ (hf_pos x), QuadraticForm.sigNeg_smul_of_pos _ (hf_pos x)]

section FiniteDimLocality

variable [FiniteDimensional ℝ E]

/-- Two smooth nondegenerate metrics that agree in a neighborhood of `x` have identical Levi-Civita
covariant derivatives at `x` on every vector field differentiable at `x`. -/
theorem leviCivitaConnection_congr_nhds
    {g₁ g₂ : ContMDiffNondegenerateMetric (I := I) (M := M)} {x : M}
    (hg : ∀ᶠ z in 𝓝 x, g₁ z = g₂ z) {Y : Π y : M, TangentSpace I y}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    g₁.leviCivitaConnection Y x v = g₂.leviCivitaConnection Y x v := by
  refine g₂.injective_apply_mdifferentiableAt_vectorField x ?_
  ext Z hZ
  have hv := mdifferentiableAt_extend I E v
  have hk₁ := g₁.two_apply_leviCivitaConnection_eq_koszul hv hY hZ
  have hk₂ := g₂.two_apply_leviCivitaConnection_eq_koszul hv hY hZ
  have hgx : g₁ x = g₂ x := hg.self_of_nhds
  have hpair (A B : Π y : M, TangentSpace I y) :
      mvfderiv I (fun y ↦ g₁ y (A y) (B y)) x = mvfderiv I (fun y ↦ g₂ y (A y) (B y)) x :=
    Filter.EventuallyEq.mvfderiv_eq (hg.mono fun z hz ↦ by simp [hz])
  have hkos : g₁.koszul (extend E v) Y Z x = g₂.koszul (extend E v) Y Z x := by
    simp only [ContMDiffNondegenerateMetric.koszul_apply, hpair, hgx]
  rw [extend_apply_self] at hk₁ hk₂; rw [hgx, hkos] at hk₁; dsimp only; linarith

/-- **Germ locality of the Levi-Civita curvature tensor**: if two smooth nondegenerate metrics
agree on a neighborhood of `x`, their Levi-Civita curvature tensors at `x` coincide. -/
theorem curvatureTensor_leviCivitaConnection_congr_nhds [T2Space M]
    {g₁ g₂ : ContMDiffNondegenerateMetric (I := I) (M := M)} {x : M}
    (hg : ∀ᶠ z in 𝓝 x, g₁ z = g₂ z) :
    g₁.leviCivitaConnection.curvatureTensor x = g₂.leviCivitaConnection.curvatureTensor x := by
  refine (CovariantDerivative.eq_curvatureTensor_iff g₂.leviCivitaConnection x _).2
    fun X Y σ hX hY hσ ↦ ?_
  have hloc : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, g₁ z = g₂ z := eventually_eventually_nhds.2 hg
  have hinner (Z : Π y : M, TangentSpace I y) :
      ∀ᶠ y in 𝓝 x, g₁.leviCivitaConnection σ y (Z y) = g₂.leviCivitaConnection σ y (Z y) := by
    filter_upwards [hloc] with y hy
    exact leviCivitaConnection_congr_nhds hy (hσ.mdifferentiable (by simp) y) (Z y)
  have hd₂ (Z : Π y : M, TangentSpace I y) (hZ : CMDiff ∞ (T% Z)) :
      MDiffAt (T% (fun y ↦ g₂.leviCivitaConnection σ y (Z y))) x :=
    (g₂.leviCivitaConnection.contMDiff_apply hZ hσ).mdifferentiable (by simp) x
  have hd₁ (Z : Π y : M, TangentSpace I y) (hZ : CMDiff ∞ (T% Z)) :
      MDiffAt (T% (fun y ↦ g₁.leviCivitaConnection σ y (Z y))) x :=
    (hd₂ Z hZ).congr_of_eventuallyEq ((hinner Z).mono fun y hy ↦ by simp [hy])
  have hstep (A B : Π y : M, TangentSpace I y) (hB : CMDiff ∞ (T% B)) :
      g₁.leviCivitaConnection (fun y ↦ g₁.leviCivitaConnection σ y (B y)) x (A x) =
        g₂.leviCivitaConnection (fun y ↦ g₂.leviCivitaConnection σ y (B y)) x (A x) := by
    rw [g₁.leviCivitaConnection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hd₁ B hB) (hd₂ B hB) Filter.univ_mem (hinner B)]
    exact leviCivitaConnection_congr_nhds hg (hd₂ B hB) (A x)
  have hthird : g₁.leviCivitaConnection σ x (mlieBracket I X Y x) =
      g₂.leviCivitaConnection σ x (mlieBracket I X Y x) :=
    leviCivitaConnection_congr_nhds hg (hσ.mdifferentiable (by simp) x) (mlieBracket I X Y x)
  rw [g₁.leviCivitaConnection.curvatureTensor_apply x hX hY hσ,
    curvatureOperator_apply, curvatureOperator_apply, hstep X Y hY, hstep Y X hX, hthird]

variable [T2Space M]

/-- A smooth nondegenerate metric `g` is **locally conformally flat** if every point `x : M` admits
a globally defined smooth positive conformal factor `f : M → ℝ` whose rescaled metric `f • g` has
vanishing Levi-Civita curvature tensor in a neighborhood of `x`. -/
def IsLocallyConformallyFlat (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ x : M, ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ y, 0 < f y),
    ∀ᶠ y in 𝓝 x, (rescale g f hf hf_pos).leviCivitaConnection.curvatureTensor y = 0

/-- Definitional unfolding of `IsLocallyConformallyFlat`. -/
theorem isLocallyConformallyFlat_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsLocallyConformallyFlat g ↔
      ∀ x : M, ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ y, 0 < f y),
        ∀ᶠ y in 𝓝 x, (rescale g f hf hf_pos).leviCivitaConnection.curvatureTensor y = 0 := Iff.rfl

/-- Characterization of `IsLocallyConformallyFlat`. -/
@[simp, grind =] theorem isLocallyConformallyFlat_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsLocallyConformallyFlat g ↔
      ∀ x : M, ∃ (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ y, 0 < f y),
        ∀ᶠ y in 𝓝 x, (rescale g f hf hf_pos).leviCivitaConnection.curvatureTensor y = 0 := Iff.rfl

/-- Every flat smooth nondegenerate metric is locally conformally flat. -/
theorem isLocallyConformallyFlat_of_curvatureTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (h : ∀ x, g.leviCivitaConnection.curvatureTensor x = 0) :
    IsLocallyConformallyFlat g := fun _ ↦
  ⟨fun _ ↦ 1, contMDiff_const, fun _ ↦ one_pos, Eventually.of_forall fun y ↦ by
    have heq := curvatureTensor_leviCivitaConnection_congr_nhds
      (g₁ := rescale g (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_pos)) (g₂ := g) (x := y)
      (Eventually.of_forall fun z ↦ by rw [rescale_one])
    exact heq.trans (h y)⟩

/-- Local conformal flatness is preserved under conformal rescaling. -/
theorem IsLocallyConformallyFlat.rescale
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsLocallyConformallyFlat g) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hh_pos : ∀ x, 0 < h x) :
    IsLocallyConformallyFlat (Papers.arxiv_2107_05389.rescale g h hh hh_pos) := by
  intro x; obtain ⟨f, hf, hf_pos, hflat⟩ := hg x
  have hfh : ContMDiff I 𝓘(ℝ) ∞ fun y ↦ f y / h y := hf.div₀ hh fun y ↦ (hh_pos y).ne'
  have hfh_pos (y : M) : 0 < f y / h y := div_pos (hf_pos y) (hh_pos y)
  have heq : Papers.arxiv_2107_05389.rescale
      (Papers.arxiv_2107_05389.rescale g h hh hh_pos) (fun y ↦ f y / h y) hfh hfh_pos =
        Papers.arxiv_2107_05389.rescale g f hf hf_pos := by
    ext y v w; simp only [rescale_apply]; rw [← mul_assoc, div_mul_cancel₀ _ (hh_pos y).ne']
  refine ⟨fun y ↦ f y / h y, hfh, hfh_pos, hflat.mono fun y hy ↦ ?_⟩
  exact (curvatureTensor_leviCivitaConnection_congr_nhds
    (g₁ := Papers.arxiv_2107_05389.rescale
      (Papers.arxiv_2107_05389.rescale g h hh hh_pos) (fun y ↦ f y / h y) hfh hfh_pos)
    (g₂ := Papers.arxiv_2107_05389.rescale g f hf hf_pos) (x := y)
    (Eventually.of_forall fun z ↦ by rw [heq])).trans hy

/-- A conformal rescaling `h • g` is locally conformally flat if and only if `g` is. -/
theorem isLocallyConformallyFlat_rescale_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {h : M → ℝ}
    (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hh_pos : ∀ x, 0 < h x) :
    IsLocallyConformallyFlat (rescale g h hh hh_pos) ↔ IsLocallyConformallyFlat g :=
  ⟨fun hg ↦ by simpa only [rescale_inv_rescale] using
      hg.rescale (hh.inv₀ fun x ↦ (hh_pos x).ne') fun x ↦ inv_pos.2 (hh_pos x),
    fun hg ↦ hg.rescale hh hh_pos⟩

/-- **Local-bump extension criterion for `IsLocallyConformallyFlat`**: if around every point `x`
there exists a local smooth positive function `f` on `U ∈ 𝓝 x` and a smooth metric `g'` agreeing
with `f • g` near `x` whose Levi-Civita curvature tensor vanishes near `x`, then `g` is locally
conformally flat (extending `f` globally via `exp (β · log f)` for a smooth bump `β`). -/
theorem isLocallyConformallyFlat_of_exists_nhds
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hloc : ∀ x : M, ∃ (U : Set M) (_ : U ∈ 𝓝 x) (f : M → ℝ) (_ : ContMDiffOn I 𝓘(ℝ) ∞ f U)
      (_ : ∀ y ∈ U, 0 < f y) (g' : ContMDiffNondegenerateMetric (I := I) (M := M)),
        (∀ᶠ y in 𝓝 x, ∀ v w, g' y v w = f y * g y v w) ∧
          ∀ᶠ y in 𝓝 x, g'.leviCivitaConnection.curvatureTensor y = 0) :
    IsLocallyConformallyFlat g := by
  intro x; obtain ⟨U, hU, f₀, hf₀, hf₀_pos, g', hg', hflat'⟩ := hloc x
  have hU' : interior U ∈ 𝓝 x := interior_mem_nhds.mpr hU
  obtain ⟨β, hβ, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) hU').mem_iff.mp hU'
  let ψ : M → ℝ := fun y ↦ β y * Real.log (f₀ y)
  have hψ : ContMDiff I 𝓘(ℝ) ∞ ψ := contMDiff_of_tsupport fun y hy ↦ by
    have hyU : y ∈ interior U := hβ (tsupport_mul_subset_left hy)
    exact β.contMDiffAt.mul ((hf₀.contMDiffAt (mem_interior_iff_mem_nhds.mp hyU)).log
      (hf₀_pos y (interior_subset hyU)).ne')
  let f : M → ℝ := fun y ↦ Real.exp (ψ y)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := Real.contDiff_exp.comp_contMDiff hψ
  have hf_pos (y : M) : 0 < f y := Real.exp_pos (ψ y)
  have hfeq : f =ᶠ[𝓝 x] f₀ := by
    filter_upwards [β.eventuallyEq_one, hU] with y hβy hyU
    simp [f, ψ, hβy, Real.exp_log (hf₀_pos y hyU)]
  have hg_eq : ∀ᶠ y in 𝓝 x, (rescale g f hf hf_pos) y = g' y := by
    filter_upwards [hfeq, hg'] with y hfy hg'y; ext v w; rw [rescale_apply, hfy, hg'y v w]
  refine ⟨f, hf, hf_pos, ?_⟩
  filter_upwards [eventually_eventually_nhds.2 hg_eq, hflat'] with y hy hflaty
  exact (curvatureTensor_leviCivitaConnection_congr_nhds hy).trans hflaty

end FiniteDimLocality

end RescaleAndLocality

/-! ### 3. Pseudo-Riemannian Gradient, Hessian, Laplacian, and Conformal Connection Tensor -/

section PseudoRiemannianCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local instance instIsNormableSpaceTangentSpaceCF (x : M) :
    IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x

/-- The **pseudo-Riemannian gradient** `grad_g φ` of a function `φ : M → ℝ` with respect to a
smooth nondegenerate metric `g`, defined by raising `dφ` via `g.sharp`. -/
def metricGrad (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (φ : M → ℝ) (x : M) :
    TangentSpace I x := g.sharp x (mvfderiv I φ x)

/-- Definitional unfolding of `metricGrad`. -/
theorem metricGrad_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (φ : M → ℝ) (x : M) :
    metricGrad g φ x = g.sharp x (mvfderiv I φ x) := by rfl

/-- Pairing `metricGrad g φ x` on the left with `g x` recovers `mvfderiv I φ x`. -/
@[simp, grind =] theorem apply_metricGrad_left
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (φ : M → ℝ) (x : M)
    (v : TangentSpace I x) :
    g x (metricGrad g φ x) v = mvfderiv I φ x v := g.apply_sharp_apply x (mvfderiv I φ x) v

/-- Pairing `metricGrad g φ x` on the right with `g x` recovers `mvfderiv I φ x`. -/
@[simp, grind =] theorem apply_metricGrad_right
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (φ : M → ℝ) (x : M)
    (v : TangentSpace I x) :
    g x v (metricGrad g φ x) = mvfderiv I φ x v := by rw [g.apply_comm, apply_metricGrad_left]

/-- Smoothness of `metricGrad g φ` for a smooth function `φ : M → ℝ`. -/
theorem contMDiff_metricGrad (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) : CMDiff ∞ (T% (metricGrad g φ)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  exact g.contMDiff_sharp le_rfl
    (ContMDiff.contMDiff_totalSpaceMk_mvfderiv (n := ∞) (by simpa using hφ))

/-- The metric-induced squared norm `g(grad_g φ, grad_g φ) = dφ(grad_g φ)` of `dφ` (which may have
any sign on an indefinite pseudo-Riemannian manifold). -/
def metricGradNormSq (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (φ : M → ℝ) (x : M) : ℝ :=
  mvfderiv I φ x (metricGrad g φ x)

/-- Definitional unfolding of `metricGradNormSq`. -/
theorem metricGradNormSq_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (x : M) : metricGradNormSq g φ x = mvfderiv I φ x (metricGrad g φ x) := by rfl

/-- `metricGradNormSq` equals the self-pairing `g(grad_g φ, grad_g φ)`. -/
theorem metricGradNormSq_eq_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (x : M) :
    metricGradNormSq g φ x = g x (metricGrad g φ x) (metricGrad g φ x) :=
  (apply_metricGrad_left g φ x _).symm

/-- The **pseudo-Riemannian Hessian** `Hess_g φ(u, v) = g(∇_u grad_g φ, v)` with respect to the
Levi-Civita connection of `g`. -/
def metricHessian (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (φ : M → ℝ) (x : M)
    (u v : TangentSpace I x) : ℝ := g x (g.leviCivitaConnection (metricGrad g φ) x u) v

/-- Definitional unfolding of `metricHessian`. -/
theorem metricHessian_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (φ : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    metricHessian g φ x u v = g x (g.leviCivitaConnection (metricGrad g φ) x u) v := by rfl

/-- Second-derivative formula for `metricHessian`: for smooth `φ` and a differentiable vector field
`W`, `Hess_g φ(V, W) = V(W(φ)) - (∇_V W)(φ)`. -/
theorem metricHessian_apply_eq_mvfderiv_sub
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (x : M) (V W : Π y : M, TangentSpace I y)
    (hW : MDiffAt (T% W) x) :
    metricHessian g φ x (V x) (W x) =
      mvfderiv I (fun y ↦ mvfderiv I φ y (W y)) x (V x) -
        mvfderiv I φ x (g.leviCivitaConnection W x (V x)) := by
  have hG : MDiffAt (T% (metricGrad g φ)) x :=
    (contMDiff_metricGrad g hφ).mdifferentiableAt (by simp)
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    hG hW (V x)
  have hpair : (fun y ↦ g y (metricGrad g φ y) (W y)) = fun y ↦ mvfderiv I φ y (W y) :=
    funext fun y ↦ apply_metricGrad_left g φ y (W y)
  rw [hpair, apply_metricGrad_left] at hm; rw [metricHessian_def]; linarith

/-- Symmetry of the pseudo-Riemannian Hessian of a smooth function `φ`. -/
theorem metricHessian_symm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (x : M) (u v : TangentSpace I x) :
    metricHessian g φ x u v = metricHessian g φ x v u := by
  let U := extend E u; let V := extend E v
  have hU : MDiffAt (T% U) x := mdifferentiableAt_extend I E u
  have hV : MDiffAt (T% V) x := mdifferentiableAt_extend I E v
  have hUV := metricHessian_apply_eq_mvfderiv_sub g hφ x U V hV
  have hVU := metricHessian_apply_eq_mvfderiv_sub g hφ x V U hU
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hbr := mvfderiv_mlieBracket (I := I) (𝕜 := ℝ) (F := ℝ) (n := ∞)
    hφ.contMDiffAt (by simp) hU hV
  have ht := (torsion_eq_zero_iff g.leviCivitaConnection).1
    g.isLeviCivitaConnection_leviCivitaConnection.torsion hU hV
  have hdiff : mvfderiv I φ x (g.leviCivitaConnection V x (U x)) -
      mvfderiv I φ x (g.leviCivitaConnection U x (V x)) =
        mvfderiv I φ x (mlieBracket I U V x) := by rw [← map_sub, ht]
  rw [← hdiff] at hbr
  have hUV' : metricHessian g φ x u v =
      mvfderiv I (fun y ↦ mvfderiv I φ y (V y)) x (U x) -
        mvfderiv I φ x (g.leviCivitaConnection V x (U x)) := by
    simpa only [U, V, extend_apply_self] using hUV
  have hVU' : metricHessian g φ x v u =
      mvfderiv I (fun y ↦ mvfderiv I φ y (U y)) x (V x) -
        mvfderiv I φ x (g.leviCivitaConnection U x (V x)) := by
    simpa only [U, V, extend_apply_self] using hVU
  linarith

/-- The **pseudo-Riemannian Laplace-Beltrami operator** `Δ_g φ = div_g(grad_g φ)`. -/
def metricLaplacian (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (φ : M → ℝ) (x : M) : ℝ :=
  divVec g.leviCivitaConnection (metricGrad g φ) x

/-- Definitional unfolding of `metricLaplacian`. -/
theorem metricLaplacian_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (φ : M → ℝ) (x : M) :
    metricLaplacian g φ x = divVec g.leviCivitaConnection (metricGrad g φ) x := by rfl

/-- Dual-basis expansion of `metricLaplacian` via `metricHessian`. -/
theorem metricLaplacian_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (φ : M → ℝ) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    metricLaplacian g φ x =
      ∑ i, metricHessian g φ x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (b i) := by
  rw [metricLaplacian_def, divVec_def,
    ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
  rfl

/-- **Ricci identity for the pseudo-Riemannian Hessian**:
`(∇_Z Hess_g φ)(X, Y) - (∇_Y Hess_g φ)(X, Z) = g(R(Z, Y) grad_g φ, X)`. -/
theorem mvfderiv_metricHessian_sub_swap [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    let cov := g.leviCivitaConnection
    mvfderiv I (fun y ↦ metricHessian g φ y (X y) (Y y)) x (Z x) -
        mvfderiv I (fun y ↦ metricHessian g φ y (X y) (Z y)) x (Y x) -
        metricHessian g φ x (cov X x (Z x)) (Y x) - metricHessian g φ x (X x) (cov Y x (Z x)) +
        metricHessian g φ x (cov X x (Y x)) (Z x) + metricHessian g φ x (X x) (cov Z x (Y x)) =
      g x (cov.curvatureTensor x (Z x) (Y x) (metricGrad g φ x)) (X x) := by
  dsimp only
  let cov := g.leviCivitaConnection
  have hG : CMDiff ∞ (T% (metricGrad g φ)) := contMDiff_metricGrad g hφ
  have hsym (y : M) (a b : TangentSpace I y) :
      metricHessian g φ y a b = g y (cov (metricGrad g φ) y b) a := by
    rw [metricHessian_symm g hφ y, metricHessian_def]
  have hfun (W : Π y : M, TangentSpace I y) :
      (fun y ↦ metricHessian g φ y (X y) (W y)) =
        fun y ↦ g y (cov (metricGrad g φ) y (W y)) (X y) := funext fun y ↦ hsym y _ _
  have hcovG {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :
      MDiffAt (T% (fun y ↦ cov (metricGrad g φ) y (W y))) x :=
    (cov.contMDiff_apply hW hG).mdifferentiableAt (by simp)
  have hXx : MDiffAt (T% X) x := hX.mdifferentiableAt (by simp)
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hZY := hmc.mvfderiv_eq (hcovG hY) hXx (Z x)
  have hYZ := hmc.mvfderiv_eq (hcovG hZ) hXx (Y x)
  have hR := cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov
    ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).2
      g.isLeviCivitaConnection_leviCivitaConnection.torsion) hG x (Z x) (Y x)
  rw [cov.secondCovariantDerivative_apply cov hG x hY,
    cov.secondCovariantDerivative_apply cov hG x hZ] at hR
  change _ = g x (cov.curvatureTensor x (Z x) (Y x) (metricGrad g φ x)) (X x)
  rw [← hR, hfun, hfun, hZY, hYZ]
  simp only [hsym, map_sub, sub_apply, cov]; ring

/-- The **conformal connection tensor** of a function `f : M → ℝ` for a nondegenerate metric `g`:
`A(v, w) = (2 f(x))⁻¹ • (df(w) v + df(v) w - g(v, w) grad_g f)`. -/
def conformalConnectionTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  (2 * f x)⁻¹ • (ContinuousLinearMap.smulRightL ℝ _ _ (mvfderiv I f x) +
    (mvfderiv I f x).smulRight (ContinuousLinearMap.id ℝ (TangentSpace I x)) -
    ContinuousLinearMap.compL ℝ _ ℝ _ (ContinuousLinearMap.toSpanSingleton ℝ (metricGrad g f x)) ∘L
      g x)

/-- Evaluation of `conformalConnectionTensor`. -/
@[simp, grind =] theorem conformalConnectionTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    conformalConnectionTensor g f x v w =
      (2 * f x)⁻¹ • (mvfderiv I f x w • v + mvfderiv I f x v • w -
        g x v w • metricGrad g f x) := by
  simp only [conformalConnectionTensor, smul_apply, sub_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  rfl

/-- Symmetry of `conformalConnectionTensor` in its two tangent arguments. -/
theorem conformalConnectionTensor_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    conformalConnectionTensor g f x v w = conformalConnectionTensor g f x w v := by
  rw [conformalConnectionTensor_apply, conformalConnectionTensor_apply, g.apply_comm x v w,
    add_comm (mvfderiv I f x w • v)]

/-- Pairing `conformalConnectionTensor` against `g x`. -/
theorem apply_conformalConnectionTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (f : M → ℝ) (x : M) (v w z : TangentSpace I x) :
    g x (conformalConnectionTensor g f x v w) z =
      (2 * f x)⁻¹ * (mvfderiv I f x w * g x v z + mvfderiv I f x v * g x w z -
        mvfderiv I f x z * g x v w) := by
  simp only [conformalConnectionTensor_apply, map_smul, map_sub, map_add, smul_apply, sub_apply,
    add_apply, smul_eq_mul, apply_metricGrad_left]
  ring

/-- Smoothness of `conformalConnectionTensor` applied to two smooth vector fields. -/
theorem contMDiff_conformalConnectionTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf₀ : ∀ x, f x ≠ 0)
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) :
    CMDiff ∞ (T% (fun y ↦ conformalConnectionTensor g f y (Y y) (Z y))) := by
  have hgrad := contMDiff_metricGrad g hf
  have hpair {U W : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) :
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (U y) (W y)) := fun x ↦ by
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hU x) (hW x))).2
  refine (((contMDiff_const.mul hf).inv₀ fun y ↦
      mul_ne_zero two_ne_zero (hf₀ y)).smul_section
    ((((hpair hgrad hZ).smul_section hY).add_section
      ((hpair hgrad hY).smul_section hZ)).sub_section
        ((hpair hY hZ).smul_section hgrad))).congr fun y ↦ ?_
  simp only [conformalConnectionTensor_apply, Pi.smul_apply', Pi.sub_apply, Pi.add_apply,
    Pi.mul_apply, apply_metricGrad_left]

/-- Exponential form of `conformalConnectionTensor` for `f y = Real.exp (2 * φ y)`. -/
theorem conformalConnectionTensor_exp_two_mul_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {φ : M → ℝ} {x : M} (hφ : MDiffAt φ x) (v w : TangentSpace I x) :
    conformalConnectionTensor g (fun y ↦ Real.exp (2 * φ y)) x v w =
      mvfderiv I φ x w • v + mvfderiv I φ x v • w - g x v w • metricGrad g φ x := by
  have hd : ∀ u, mvfderiv I (fun y ↦ Real.exp (2 * φ y)) x u =
      (2 * Real.exp (2 * φ x)) * mvfderiv I φ x u := fun u ↦ by
    have hexp_d : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (Real.exp (2 * φ x) * 2) (φ x) := by
      simpa using ((hasDerivAt_id (φ x)).const_mul 2).exp
    have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt (I := I)
      hexp_d.differentiableAt hφ u
    rw [hexp_d.hasFDerivAt.fderiv] at hcomp
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm (Real.exp (2 * φ x) * 2), mul_comm 2 (Real.exp (2 * φ x))] using hcomp
  have hgrad : metricGrad g (fun y ↦ Real.exp (2 * φ y)) x =
      (2 * Real.exp (2 * φ x)) • metricGrad g φ x := by
    refine g.injective_apply_mdifferentiableAt_vectorField x ?_
    ext Z _; dsimp only
    rw [apply_metricGrad_left, map_smul, smul_apply, smul_eq_mul, apply_metricGrad_left, hd (Z x)]
  simp only [conformalConnectionTensor_apply, hd, hgrad]
  have hexp : Real.exp (2 * φ x) ≠ 0 := (Real.exp_pos _).ne'
  match_scalars <;> field_simp

/-- Adding `conformalConnectionTensor g f` to a Levi-Civita connection of `g` yields a Levi-Civita
connection of `rescale g f hf hf_pos`. -/
theorem isLeviCivitaConnection_rescale_addOneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) :
    (rescale g f hf hf_pos).IsLeviCivitaConnection
      (cov.addOneForm (conformalConnectionTensor g f)) := by
  set A := conformalConnectionTensor g f
  have hA (x : M) (v w z : TangentSpace I x) :
      g x (A x v w) z =
        (2 * f x)⁻¹ * (mvfderiv I f x w * g x v z + mvfderiv I f x v * g x w z -
          mvfderiv I f x z * g x v w) := apply_conformalConnectionTensor g f x v w z
  have hA' (x : M) (v w z : TangentSpace I x) :
      g x z (A x v w) =
        (2 * f x)⁻¹ * (mvfderiv I f x w * g x v z + mvfderiv I f x v * g x w z -
          mvfderiv I f x z * g x v w) := by rw [g.apply_comm, hA]
  have hm : (rescale g f hf hf_pos).IsMetricCompatible (cov.addOneForm A) := by
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_iff]
    intro x X σ τ hX hσ hτ
    have hg_diff : MDiffAt (fun y ↦ g y (σ y) (τ y)) x := g.mdifferentiableAt_apply hσ hτ
    have hfx : MDiffAt f x := hf.mdifferentiableAt (by simp)
    simp only [rescale_apply]
    rw [mvfderiv_fun_mul hfx hg_diff]
    simp only [CovariantDerivative.addOneForm, add_apply, map_add, hA, hA',
      hcov.isMetricCompatible.mvfderiv_eq hσ hτ (X x), smul_apply, smul_eq_mul]
    field_simp [(hf_pos x).ne']
    linear_combination mvfderiv I f x (X x) * g.apply_comm x (σ x) (τ x) -
      mvfderiv I f x (σ x) * g.apply_comm x (X x) (τ x) +
      mvfderiv I f x (τ x) * g.apply_comm x (σ x) (X x)
  have htA : (cov.addOneForm A).torsion = 0 := by
    let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
    exact (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).1
      (CovariantDerivative.isTorsionFree_addOneForm
        ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2 hcov.torsion)
        (conformalConnectionTensor_comm g f))
  exact ⟨hm, htA⟩

/-- **Levi-Civita connection under conformal rescaling** of a smooth nondegenerate metric:
`∇^(f g)_v Y = ∇^g_v Y + A_f(Y, v)` for every vector field `Y` differentiable at `x`. -/
theorem leviCivitaConnection_rescale_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    (rescale g f hf hf_pos).leviCivitaConnection Y x v =
      g.leviCivitaConnection Y x v + conformalConnectionTensor g f x (Y x) v := by
  have h := isLeviCivitaConnection_rescale_addOneForm g hf hf_pos
    g.isLeviCivitaConnection_leviCivitaConnection
  exact ((rescale g f hf hf_pos).isLeviCivitaConnection_leviCivitaConnection.uniqueness h hY
    v).trans rfl

end PseudoRiemannianCalculus

/-! ### 4. Pseudo-Riemannian Schouten, Weyl, and Cotton Tensors & Smoothness -/

section TensorsAndSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Smoothness of `g.scalarCurvature cov` for any smooth connection `cov` and smooth nondegenerate
metric `g`. -/
private theorem contMDiff_scalarCurvature_of_cov_cf
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiff I 𝓘(ℝ) ∞ (g.scalarCurvature cov) := by
  intro a
  let e := trivializationAt E (TangentSpace I : M → Type _) a
  let b := Module.finBasis ℝ E
  have ha : a ∈ e.baseSet := mem_baseSet_trivializationAt E _ a
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b ha
  let c (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap (b.coord i)).comp (e.continuousLinearMapAt ℝ y)
  have hc_on (i : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y (c i y)) e.baseSet := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := e)
      (e' := trivializationAt ℝ (Bundle.Trivial M ℝ) a) b contMDiffOn_id
      (fun y hy ↦ ⟨hy, by simp [Bundle.Trivial.eq_trivialization]⟩) fun j y hy ↦ ?_
    rw [contMDiffWithinAt_totalSpace_iff]
    refine ⟨contMDiffWithinAt_id, ?_⟩
    have hval : ∀ z ∈ e.baseSet, c i z (e.localFrame b j z) = (b.coord i) (b j) := fun z hz ↦ by
      simp [c, TauCeti.Manifold.continuousLinearMapAt_localFrame b hz]
    simpa [Bundle.Trivial.eq_trivialization] using
      (contMDiffOn_const (c := (b.coord i) (b j))).congr hval y hy
  let G (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y := g.sharp y (c i y)
  have hG_at (i : Fin (Module.finrank ℝ E)) : CMDiffAt ∞ (T% (G i)) a :=
    ((g.contMDiffOn_sharp le_rfl (hc_on i)) a ha).contMDiffAt (e.open_baseSet.mem_nhds ha)
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ i, cov.ricciTensor y (F i y) (G i y)) a :=
    contMDiffAt_finsetSum fun i _ ↦ cov.contMDiffAt_ricciTensor_apply ((hF i) a) (hG_at i)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds ha, Filter.eventually_all.2 hFeq] with y hy hFy
  rw [g.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm y) (g.nondegenerate y)
      (cov.ricciTensor y) (e.basisAt b hy) (fun j ↦ G j y)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← e.localFrame_apply_of_mem_baseSet b hy, hFy i]
  · intro i j
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [g.apply_comm, ← e.localFrame_apply_of_mem_baseSet b hy]
    change g y (g.sharp y (c j y)) (e.localFrame b i y) = if i = j then 1 else 0
    rw [g.apply_sharp_apply]
    change ((b.coord j) (e.continuousLinearMapAt ℝ y (e.localFrame b i y))) =
      if i = j then 1 else 0
    rw [TauCeti.Manifold.continuousLinearMapAt_localFrame b hy, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

/-- The **pseudo-Riemannian Schouten tensor**
`P_g = (n - 2)⁻¹ (Ric - (R / (2 (n - 1))) g)` at `x : M`. -/
def schoutenTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  ((Module.finrank ℝ E : ℝ) - 2)⁻¹ •
    (g.leviCivitaConnection.ricciTensor x -
      (g.scalarCurvature g.leviCivitaConnection x /
        (2 * ((Module.finrank ℝ E : ℝ) - 1))) • (g x).toBilinForm)

/-- Definitional unfolding of `schoutenTensor`. -/
theorem schoutenTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    schoutenTensor g x =
      ((Module.finrank ℝ E : ℝ) - 2)⁻¹ •
        (g.leviCivitaConnection.ricciTensor x -
          (g.scalarCurvature g.leviCivitaConnection x /
            (2 * ((Module.finrank ℝ E : ℝ) - 1))) • (g x).toBilinForm) := by rfl

/-- Pointwise evaluation of `schoutenTensor`. -/
@[simp, grind =] theorem schoutenTensor_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v : TangentSpace I x) :
    schoutenTensor g x u v =
      ((Module.finrank ℝ E : ℝ) - 2)⁻¹ *
        (g.leviCivitaConnection.ricciTensor x u v -
          g.scalarCurvature g.leviCivitaConnection x /
            (2 * ((Module.finrank ℝ E : ℝ) - 1)) * g x u v) := by rfl

/-- Symmetry of `schoutenTensor`. -/
theorem schoutenTensor_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (u v : TangentSpace I x) : schoutenTensor g x u v = schoutenTensor g x v u := by
  simp only [schoutenTensor_apply,
    g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x u v, g.apply_comm x u v]

theorem schoutenTensor_isSymm (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    (schoutenTensor g x).IsSymm := ⟨schoutenTensor_comm g x⟩

/-- Vanishing curvature tensor implies vanishing `schoutenTensor`. -/
theorem schoutenTensor_eq_zero_of_curvatureTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (h : g.leviCivitaConnection.curvatureTensor x = 0) : schoutenTensor g x = 0 := by
  ext u v
  simp [g.leviCivitaConnection.ricciTensor_eq_zero_of_curvatureTensor_eq_zero x h,
    g.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ x h]

/-- Metric trace of `schoutenTensor` when `3 ≤ Module.finrank ℝ E`. -/
theorem metricTrace_schoutenTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hn : 3 ≤ Module.finrank ℝ E) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (schoutenTensor g x) =
      g.scalarCurvature g.leviCivitaConnection x / (2 * ((Module.finrank ℝ E : ℝ) - 1)) := by
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  rw [schoutenTensor_def, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace, ← g.scalarCurvature_def]
  field_simp; ring

/-- Differentiability of `schoutenTensor` applied to differentiable vector fields. -/
theorem mdifferentiableAt_schoutenTensor_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {σ τ : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ schoutenTensor g y (σ y) (τ y)) x := by
  simp only [schoutenTensor_apply, div_eq_mul_inv]
  have hS : MDiffAt (g.scalarCurvature g.leviCivitaConnection) x :=
    (contMDiff_scalarCurvature_of_cov_cf g g.leviCivitaConnection).mdifferentiableAt (by simp)
  exact mdifferentiableAt_const.mul
    ((g.leviCivitaConnection.mdifferentiableAt_ricciTensor_apply hσ hτ).sub
      ((hS.mul mdifferentiableAt_const).mul (g.mdifferentiableAt_apply hσ hτ)))

/-- The **pseudo-Riemannian Weyl curvature tensor** `W_g = Rm_g - P_g ⊙ g` at `x : M`, where
`Rm_g(u, v, w, z) = g(R(u, v)w, z)` and `⊙` is the Kulkarni-Nomizu product. -/
def weylTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦
      (g x).toBilinForm.compLeft (g.leviCivitaConnection.curvatureTensor x u v) -
        LinearMap.BilinForm.kulkarniNomizu (schoutenTensor g x) (g x).toBilinForm u v)
    (fun u u' v ↦ by
      ext w z; simp only [LinearMap.BilinForm.compLeft_apply, map_add, LinearMap.add_apply,
        LinearMap.sub_apply, ContinuousLinearMap.toBilinForm_apply]; ring)
    (fun c u v ↦ by
      ext w z; simp only [LinearMap.BilinForm.compLeft_apply, map_smul, LinearMap.smul_apply,
        LinearMap.sub_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]; ring)
    (fun u v v' ↦ by
      ext w z; simp only [LinearMap.BilinForm.compLeft_apply, map_add, LinearMap.add_apply,
        LinearMap.sub_apply, ContinuousLinearMap.toBilinForm_apply]; ring)
    (fun c u v ↦ by
      ext w z; simp only [LinearMap.BilinForm.compLeft_apply, map_smul, LinearMap.smul_apply,
        LinearMap.sub_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]; ring)

/-- Definitional unfolding of `weylTensor`. -/
theorem weylTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (u v : TangentSpace I x) :
    weylTensor g x u v =
      (g x).toBilinForm.compLeft (g.leviCivitaConnection.curvatureTensor x u v) -
        LinearMap.BilinForm.kulkarniNomizu (schoutenTensor g x) (g x).toBilinForm u v := by rfl

/-- Pointwise evaluation of `weylTensor`. -/
@[simp, grind =] theorem weylTensor_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v w z : TangentSpace I x) :
    weylTensor g x u v w z =
      g x (g.leviCivitaConnection.curvatureTensor x u v w) z -
        LinearMap.BilinForm.kulkarniNomizu (schoutenTensor g x) (g x).toBilinForm u v w z := by rfl

/-- Vanishing curvature tensor implies vanishing `weylTensor`. -/
theorem weylTensor_eq_zero_of_curvatureTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (h : g.leviCivitaConnection.curvatureTensor x = 0) : weylTensor g x = 0 := by
  have hP := schoutenTensor_eq_zero_of_curvatureTensor_eq_zero g x h
  ext u v w z; simp [h, hP]

/-- Covariant derivative `∇P` of `schoutenTensor`, with the direction of differentiation last:
`derivSchoutenTensor g x u v w = (∇_w P_g)(u, v)`. -/
def derivSchoutenTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  g.leviCivitaConnection.derivBilinearTensor
    (fun y ↦ (schoutenTensor g y).toContinuousBilinearMap) x

/-- Definitional unfolding of `derivSchoutenTensor`. -/
theorem derivSchoutenTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    derivSchoutenTensor g x =
      g.leviCivitaConnection.derivBilinearTensor
        (fun y ↦ (schoutenTensor g y).toContinuousBilinearMap) x := by rfl

/-- Evaluation of `derivSchoutenTensor` on vector fields differentiable at `x`. -/
theorem derivSchoutenTensor_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {σ τ : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) (v : TangentSpace I x) :
    derivSchoutenTensor g x (σ x) (τ x) v =
      mvfderiv I (fun y ↦ schoutenTensor g y (σ y) (τ y)) x v -
        schoutenTensor g x (g.leviCivitaConnection σ x v) (τ x) -
        schoutenTensor g x (σ x) (g.leviCivitaConnection τ x v) := by
  have hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (schoutenTensor g y).toContinuousBilinearMap (σ y) (τ y)) x :=
    fun σ τ hσ hτ ↦ by
      simpa only [LinearMap.toContinuousBilinearMap_apply] using
        mdifferentiableAt_schoutenTensor_apply g hσ hτ
  rw [derivSchoutenTensor_def, g.leviCivitaConnection.derivBilinearTensor_apply hb hσ hτ]
  simp only [LinearMap.toContinuousBilinearMap_apply]

/-- Explicit expansion of `derivSchoutenTensor` in terms of `derivRicciTensor` and `dR`. -/
theorem derivSchoutenTensor_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v w : TangentSpace I x) :
    derivSchoutenTensor g x u v w =
      ((Module.finrank ℝ E : ℝ) - 2)⁻¹ *
        (g.leviCivitaConnection.derivRicciTensor x u v w -
          mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x w /
            (2 * ((Module.finrank ℝ E : ℝ) - 1)) * g x u v) := by
  obtain ⟨σ, hσ, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hσx : MDiffAt (T% σ) x := hσ.mdifferentiableAt (by simp)
  have hτx : MDiffAt (T% τ) x := hτ.mdifferentiableAt (by simp)
  have hg := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hσx hτx w
  have hS : MDiffAt (g.scalarCurvature g.leviCivitaConnection) x :=
    (contMDiff_scalarCurvature_of_cov_cf g g.leviCivitaConnection).mdifferentiableAt (by simp)
  have hRic := g.leviCivitaConnection.mdifferentiableAt_ricciTensor_apply hσx hτx
  have hin := g.mdifferentiableAt_apply hσx hτx
  have hfun : (fun y ↦ schoutenTensor g y (σ y) (τ y)) =
      (fun _ ↦ ((Module.finrank ℝ E : ℝ) - 2)⁻¹) *
        ((fun y ↦ g.leviCivitaConnection.ricciTensor y (σ y) (τ y)) -
          (g.scalarCurvature g.leviCivitaConnection *
            fun _ ↦ (2 * ((Module.finrank ℝ E : ℝ) - 1))⁻¹) * fun y ↦ g y (σ y) (τ y)) := by
    funext y; simp only [schoutenTensor_apply, div_eq_mul_inv, Pi.mul_apply, Pi.sub_apply]
  rw [derivSchoutenTensor_apply g hσx hτx, g.leviCivitaConnection.derivRicciTensor_apply hσx hτx,
    hfun,
    mvfderiv_mul mdifferentiableAt_const (hRic.sub ((hS.mul mdifferentiableAt_const).mul hin)),
    mvfderiv_sub hRic ((hS.mul mdifferentiableAt_const).mul hin),
    mvfderiv_mul (hS.mul mdifferentiableAt_const) hin, mvfderiv_mul hS mdifferentiableAt_const]
  simp only [mvfderiv_const, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    _root_.zero_apply, hg, schoutenTensor_apply, div_eq_mul_inv, Pi.mul_apply]
  ring

/-- The **pseudo-Riemannian Cotton tensor** `C_g(u, v, w) = (∇_w P_g)(u, v) - (∇_v P_g)(u, w)`. -/
def cottonTensor (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (derivSchoutenTensor g x u v).toLinearMap -
      (ContinuousLinearMap.toLinearMap₁₂ (derivSchoutenTensor g x u)).flip v)
    (fun u u' v ↦ by ext w; simp; ring) (fun c u v ↦ by ext w; simp; ring)
    (fun u v v' ↦ by ext w; simp; ring) (fun c u v ↦ by ext w; simp; ring)

/-- Definitional unfolding of `cottonTensor`. -/
theorem cottonTensor_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (u v : TangentSpace I x) :
    cottonTensor g x u v =
      (derivSchoutenTensor g x u v).toLinearMap -
        (ContinuousLinearMap.toLinearMap₁₂ (derivSchoutenTensor g x u)).flip v := by rfl

/-- Pointwise evaluation of `cottonTensor`: `C_g(u, v, w) = (∇_w P_g)(u, v) - (∇_v P_g)(u, w)`. -/
@[simp, grind =] theorem cottonTensor_apply (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v w : TangentSpace I x) :
    cottonTensor g x u v w = derivSchoutenTensor g x u v w - derivSchoutenTensor g x u w v := by rfl

/-- Evaluation of `cottonTensor` on vector fields differentiable at `x`. -/
theorem cottonTensor_apply_of_mdifferentiableAt
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {σ τ ρ : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) (hρ : MDiffAt (T% ρ) x) :
    cottonTensor g x (σ x) (τ x) (ρ x) =
      mvfderiv I (fun y ↦ schoutenTensor g y (σ y) (τ y)) x (ρ x) -
        mvfderiv I (fun y ↦ schoutenTensor g y (σ y) (ρ y)) x (τ x) -
        schoutenTensor g x (g.leviCivitaConnection σ x (ρ x)) (τ x) -
        schoutenTensor g x (σ x) (g.leviCivitaConnection τ x (ρ x)) +
        schoutenTensor g x (g.leviCivitaConnection σ x (τ x)) (ρ x) +
        schoutenTensor g x (σ x) (g.leviCivitaConnection ρ x (τ x)) := by
  rw [cottonTensor_apply, derivSchoutenTensor_apply g hσ hτ, derivSchoutenTensor_apply g hσ hρ]
  ring

/-- Vanishing curvature tensor near `x` implies vanishing `derivSchoutenTensor` at `x`. -/
theorem derivSchoutenTensor_eq_zero_of_eventually_curvatureTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (h : ∀ᶠ y in 𝓝 x, g.leviCivitaConnection.curvatureTensor y = 0) :
    derivSchoutenTensor g x = 0 := by
  have hb : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (schoutenTensor g y).toContinuousBilinearMap (σ y) (τ y)) x :=
    fun σ τ hσ hτ ↦ by
      simpa only [LinearMap.toContinuousBilinearMap_apply] using
        mdifferentiableAt_schoutenTensor_apply g hσ hτ
  have hP : ∀ᶠ y in 𝓝 x, schoutenTensor g y = 0 :=
    h.mono fun y hy ↦ schoutenTensor_eq_zero_of_curvatureTensor_eq_zero g y hy
  ext u v w
  have hpair : (fun y ↦ schoutenTensor g y (extend E u y) (extend E v y)) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    hP.mono fun y hy ↦ by simp [hy]
  have hd := g.leviCivitaConnection.derivBilinearTensor_apply_eq_extend hb u v w
  simp only [LinearMap.toContinuousBilinearMap_apply] at hd
  rw [derivSchoutenTensor_def, hd, hpair.mvfderiv_eq, mvfderiv_const, hP.self_of_nhds]; simp

/-- Vanishing curvature tensor near `x` implies vanishing `cottonTensor` at `x`. -/
theorem cottonTensor_eq_zero_of_eventually_curvatureTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    (h : ∀ᶠ y in 𝓝 x, g.leviCivitaConnection.curvatureTensor y = 0) : cottonTensor g x = 0 := by
  ext u v w; simp [derivSchoutenTensor_eq_zero_of_eventually_curvatureTensor_eq_zero g h]

end TensorsAndSmoothness

/-! ### 5. Conformal Transformation Laws of Curvature Tensors -/

section ConformalLaws

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local instance instIsNormableSpaceTangentSpaceCFLaws (x : M) :
    IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x

omit [T2Space M] in
private theorem curvatureOperator_rescale_of_contMDiff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    (rescale g f hf hf_pos).leviCivitaConnection.curvatureOperator X Y Z x =
      let cov := g.leviCivitaConnection
      let A := conformalConnectionTensor g f
      cov.curvatureOperator X Y Z x +
        (cov (fun y ↦ A y (Z y) (Y y)) x (X x) - A x (cov Z x (X x)) (Y x) -
          A x (Z x) (cov Y x (X x))) -
        (cov (fun y ↦ A y (Z y) (X y)) x (Y x) - A x (cov Z x (Y x)) (X x) -
          A x (Z x) (cov X x (Y x))) +
        (A x (A x (Z x) (Y x)) (X x) - A x (A x (Z x) (X x)) (Y x)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  set cov := g.leviCivitaConnection; set A := conformalConnectionTensor g f
  have hLC := isLeviCivitaConnection_rescale_addOneForm g hf hf_pos
    g.isLeviCivitaConnection_leviCivitaConnection
  have hcongr : ∀ ⦃σ : Π y : M, TangentSpace I y⦄ ⦃y : M⦄, MDiffAt (T% σ) y →
      (rescale g f hf hf_pos).leviCivitaConnection σ y = cov.addOneForm A σ y :=
    fun σ y hσ ↦ ContinuousLinearMap.ext fun v ↦
      (rescale g f hf hf_pos).isLeviCivitaConnection_leviCivitaConnection.uniqueness hLC hσ v
  have hA_mdiff {V W : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W)) :
      MDiffAt (T% (fun y ↦ A y (V y) (W y))) x :=
    (contMDiff_conformalConnectionTensor_apply g hf (fun y ↦ (hf_pos y).ne') hV
      hW).mdifferentiableAt (by simp)
  have hcov_mdiff {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
      MDiffAt (T% (fun y ↦ cov Z y (V y))) x :=
    (cov.contMDiff_apply hV hZ).mdifferentiableAt (by simp)
  rw [CovariantDerivative.curvatureOperator_congr_covariantDerivative _ hcongr
      (hZ.mdifferentiable (by simp))
      (mdifferentiableAt_add_section (hcov_mdiff hX) (hA_mdiff hZ hX))
      (mdifferentiableAt_add_section (hcov_mdiff hY) (hA_mdiff hZ hY)),
    CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero cov
      g.isLeviCivitaConnection_leviCivitaConnection.torsion A
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
      (hcov_mdiff hX) (hcov_mdiff hY) (hA_mdiff hZ hX) (hA_mdiff hZ hY)]

omit [T2Space M] in
private theorem leviCivitaConnection_conformalConnectionTensor_exp
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {X Y Z : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    let cov := g.leviCivitaConnection
    let A := conformalConnectionTensor g (fun y ↦ Real.exp (2 * φ y))
    cov (fun y ↦ A y (Z y) (Y y)) x (X x) - A x (cov Z x (X x)) (Y x) -
        A x (Z x) (cov Y x (X x)) =
      metricHessian g φ x (X x) (Y x) • Z x + metricHessian g φ x (X x) (Z x) • Y x -
        g x (Z x) (Y x) • cov (metricGrad g φ) x (X x) := by
  let cov := g.leviCivitaConnection
  have hφ' : MDiff φ := hφ.mdifferentiable (by simp)
  have hG : CMDiff ∞ (T% (metricGrad g φ)) := contMDiff_metricGrad g hφ
  have hpair {U W : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) :
      MDiffAt (fun y ↦ g y (U y) (W y)) x :=
    g.mdifferentiableAt_apply (hU.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp))
  have hd {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :
      MDiffAt (fun y ↦ mvfderiv I φ y (W y)) x := by
    simpa only [apply_metricGrad_left] using hpair hG hW
  have hfield :
      (fun y ↦ conformalConnectionTensor g (fun y ↦ Real.exp (2 * φ y)) y (Z y) (Y y)) =
        (fun y ↦ mvfderiv I φ y (Y y)) • Z + (fun y ↦ mvfderiv I φ y (Z y)) • Y +
          (fun y ↦ -g y (Z y) (Y y)) • metricGrad g φ := by
    funext y; simp only [conformalConnectionTensor_exp_two_mul_apply g (hφ' y), Pi.add_apply,
      Pi.smul_apply', neg_smul, sub_eq_add_neg]
  have hYx := hY.mdifferentiableAt (x := x) (by simp)
  have hZx := hZ.mdifferentiableAt (x := x) (by simp)
  have hGx := hG.mdifferentiableAt (x := x) (by simp)
  have hn : MDiffAt (fun y ↦ -g y (Z y) (Y y)) x := (hpair hZ hY).neg
  change cov (fun y ↦ conformalConnectionTensor g (fun y ↦ Real.exp (2 * φ y)) y (Z y) (Y y)) x
      (X x) - _ - _ = _
  rw [hfield, cov.isCovariantDerivativeOnUniv.add
      (mdifferentiableAt_add_section ((hd hY).smul_section hZx) ((hd hZ).smul_section hYx))
      (hn.smul_section hGx),
    cov.isCovariantDerivativeOnUniv.add ((hd hY).smul_section hZx) ((hd hZ).smul_section hYx),
    cov.isCovariantDerivativeOnUniv.leibniz hZx (hd hY),
    cov.isCovariantDerivativeOnUniv.leibniz hYx (hd hZ),
    cov.isCovariantDerivativeOnUniv.leibniz hGx hn]
  have hHY := metricHessian_apply_eq_mvfderiv_sub g hφ x X Y hYx
  have hHZ := metricHessian_apply_eq_mvfderiv_sub g hφ x X Z hZx
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    hZx hYx (X x)
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_fun_neg,
    neg_apply, conformalConnectionTensor_exp_two_mul_apply g (hφ' x), cov, hHY, hHZ, hm]
  module

/-- **Curvature tensor under conformal rescaling** `f = exp(2φ)` of a smooth nondegenerate metric
`g` of any signature. -/
theorem curvatureTensor_rescale
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) {φ : M → ℝ}
    (hfφ : ∀ x, f x = Real.exp (2 * φ x)) (x : M) (u v w : TangentSpace I x) :
    (rescale g f hf hf_pos).leviCivitaConnection.curvatureTensor x u v w =
      g.leviCivitaConnection.curvatureTensor x u v w +
        metricHessian g φ x u w • v - metricHessian g φ x v w • u +
        g x u w • g.leviCivitaConnection (metricGrad g φ) x v -
        g x v w • g.leviCivitaConnection (metricGrad g φ) x u +
        (mvfderiv I φ x v * mvfderiv I φ x w) • u -
        (mvfderiv I φ x u * mvfderiv I φ x w) • v +
        (mvfderiv I φ x u * g x v w - mvfderiv I φ x v * g x u w) • metricGrad g φ x -
        metricGradNormSq g φ x • (g x v w • u - g x u w • v) := by
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := by
    simpa only [hfφ, Real.log_exp, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using
      (hf.log fun y ↦ (hf_pos y).ne').div_const 2
  obtain rfl : f = fun y ↦ Real.exp (2 * φ y) := funext hfφ
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  rw [(rescale g _ hf hf_pos).leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
    curvatureOperator_rescale_of_contMDiff g hf hf_pos hX hY hZ x,
    g.leviCivitaConnection.curvatureTensor_apply x hX hY hZ]
  have hφx : MDiffAt φ x := hφ.mdifferentiableAt (by simp)
  have hXYZ := leviCivitaConnection_conformalConnectionTensor_exp g hφ (X := X) hY hZ x
  have hYXZ := leviCivitaConnection_conformalConnectionTensor_exp g hφ (X := Y) hX hZ x
  dsimp only at hXYZ hYXZ ⊢
  rw [hXYZ, hYXZ, metricHessian_symm g hφ x (Y x) (X x)]
  simp only [conformalConnectionTensor_exp_two_mul_apply g hφx, map_add, map_sub, map_smul,
    add_apply, sub_apply, smul_apply, apply_metricGrad_left, metricGradNormSq_def]
  simp only [g.apply_comm x (Z x) (X x), g.apply_comm x (Z x) (Y x), g.apply_comm x (Y x) (X x)]
  module

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem sum_apply_dualBasis_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (L : TangentSpace I x →ₗ[ℝ] ℝ) (u : TangentSpace I x) :
    ∑ i, L ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) * g x (b i) u = L u := by
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hu : u = ∑ i, g x (b i) u • d i := by
    conv_lhs => rw [← d.sum_repr u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, ContinuousLinearMap.toBilinForm_apply,
      g.apply_comm x u (b i)]
  conv_rhs => rw [hu]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem sum_apply_mul_apply_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (a c : TangentSpace I x) :
    ∑ i, g x (b i) a * g x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) c = g x a c := by
  have h := sum_apply_dualBasis_mul_apply g x b ((g x).toBilinForm.flip c) a
  change ∑ i, g x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) c * g x (b i) a =
      g x a c at h
  refine (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans h

/-- **Ricci tensor under conformal rescaling** `f = exp(2φ)` of a smooth nondegenerate metric. -/
theorem ricciTensor_rescale
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) {φ : M → ℝ}
    (hfφ : ∀ x, f x = Real.exp (2 * φ x)) (x : M) (u v : TangentSpace I x) :
    (rescale g f hf hf_pos).leviCivitaConnection.ricciTensor x u v =
      g.leviCivitaConnection.ricciTensor x u v -
        ((Module.finrank ℝ E : ℝ) - 2) *
          (metricHessian g φ x u v - mvfderiv I φ x u * mvfderiv I φ x v) +
        (-metricLaplacian g φ x - ((Module.finrank ℝ E : ℝ) - 2) * metricGradNormSq g φ x) *
          g x u v := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hRic0 : g.leviCivitaConnection.ricciTensor x u v =
      ∑ i, g x (g.leviCivitaConnection.curvatureTensor x (d i) u v) (b i) := by
    rw [ContMDiffNondegenerateMetric.ricciTensor_eq_metricTrace g g.leviCivitaConnection x u v,
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
    rfl
  rw [ContMDiffNondegenerateMetric.ricciTensor_eq_metricTrace g
      (rescale g f hf hf_pos).leviCivitaConnection x u v,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b, hRic0]
  have hcurv : ∀ i, g x ((rescale g f hf hf_pos).leviCivitaConnection.curvatureTensor x
        (d i) u v) (b i) =
      g x (g.leviCivitaConnection.curvatureTensor x (d i) u v) (b i) +
        metricHessian g φ x (d i) v * g x u (b i) -
        metricHessian g φ x u v * g x (d i) (b i) +
        g x (d i) v * g x (g.leviCivitaConnection (metricGrad g φ) x u) (b i) -
        g x u v * g x (g.leviCivitaConnection (metricGrad g φ) x (d i)) (b i) +
        mvfderiv I φ x u * mvfderiv I φ x v * g x (d i) (b i) -
        mvfderiv I φ x (d i) * mvfderiv I φ x v * g x u (b i) +
        (mvfderiv I φ x (d i) * g x u v - mvfderiv I φ x u * g x (d i) v) *
          g x (metricGrad g φ x) (b i) -
        metricGradNormSq g φ x * (g x u v * g x (d i) (b i) - g x (d i) v * g x u (b i)) := by
    intro i; rw [curvatureTensor_rescale g hf hf_pos hfφ]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  change ∑ i, g x ((rescale g f hf hf_pos).leviCivitaConnection.curvatureTensor x (d i) u v)
      (b i) = _
  simp only [hcurv, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hdim : ∑ i, g x (d i) (b i) = (Module.finrank ℝ E : ℝ) := by
    have h1 : ∀ i, g x (d i) (b i) = 1 := fun i ↦ by
      simpa using LinearMap.BilinForm.apply_dualBasis_left (g.nondegenerate x) b i i
    simp [h1, TauCeti.finrank_tangentSpace]
  have hΔ : ∑ i, g x (g.leviCivitaConnection (metricGrad g φ) x (d i)) (b i) =
      metricLaplacian g φ x := (metricLaplacian_eq_sum_dualBasis g φ x b).symm
  have hH₁ : ∑ i, metricHessian g φ x (d i) v * g x u (b i) = metricHessian g φ x u v := by
    let L : TangentSpace I x →ₗ[ℝ] ℝ :=
      (((g x).flip v).comp (g.leviCivitaConnection (metricGrad g φ) x)).toLinearMap
    have h := sum_apply_dualBasis_mul_apply g x b L u
    simpa only [L, metricHessian_def, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, g.apply_comm x (b _) u]
      using h
  have hH₂ : ∑ i, g x (d i) v * g x (g.leviCivitaConnection (metricGrad g φ) x u) (b i) =
      metricHessian g φ x u v := by
    have h := sum_apply_mul_apply_dualBasis g x b
      (g.leviCivitaConnection (metricGrad g φ) x u) v
    calc ∑ i, g x (d i) v * g x (g.leviCivitaConnection (metricGrad g φ) x u) (b i)
        = ∑ i, g x (b i) (g.leviCivitaConnection (metricGrad g φ) x u) * g x (d i) v :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [g.apply_comm x (g.leviCivitaConnection (metricGrad g φ) x u) (b i), mul_comm]
      _ = g x (g.leviCivitaConnection (metricGrad g φ) x u) v := h
      _ = metricHessian g φ x u v := rfl
  have hP₁ : ∑ i, mvfderiv I φ x (d i) * mvfderiv I φ x v * g x u (b i) =
      mvfderiv I φ x u * mvfderiv I φ x v := by
    have h := sum_apply_dualBasis_mul_apply g x b (mvfderiv I φ x).toLinearMap u
    calc ∑ i, mvfderiv I φ x (d i) * mvfderiv I φ x v * g x u (b i)
        = (∑ i, mvfderiv I φ x (d i) * g x (b i) u) * mvfderiv I φ x v := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [g.apply_comm x u (b i)]; ring
      _ = mvfderiv I φ x u * mvfderiv I φ x v := by simpa using congrArg (· * mvfderiv I φ x v) h
  have hP₂ : ∑ i, (mvfderiv I φ x (d i) * g x u v - mvfderiv I φ x u * g x (d i) v) *
      g x (metricGrad g φ x) (b i) =
        g x u v * metricGradNormSq g φ x - mvfderiv I φ x u * mvfderiv I φ x v := by
    have h₁ : ∑ i, mvfderiv I φ x (d i) * g x (b i) (metricGrad g φ x) =
        metricGradNormSq g φ x := by
      simpa [metricGradNormSq_def] using
        sum_apply_dualBasis_mul_apply g x b (mvfderiv I φ x).toLinearMap (metricGrad g φ x)
    have h₂ : ∑ i, g x (b i) (metricGrad g φ x) * g x (d i) v = mvfderiv I φ x v := by
      rw [sum_apply_mul_apply_dualBasis g x b (metricGrad g φ x) v, apply_metricGrad_left]
    calc ∑ i, (mvfderiv I φ x (d i) * g x u v - mvfderiv I φ x u * g x (d i) v) *
            g x (metricGrad g φ x) (b i)
        = g x u v * (∑ i, mvfderiv I φ x (d i) * g x (b i) (metricGrad g φ x)) -
            mvfderiv I φ x u * ∑ i, g x (b i) (metricGrad g φ x) * g x (d i) v := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [g.apply_comm x (metricGrad g φ x) (b i)]; ring
      _ = g x u v * metricGradNormSq g φ x - mvfderiv I φ x u * mvfderiv I φ x v := by rw [h₁, h₂]
  have hvu : ∑ i, g x (d i) v * g x u (b i) = g x u v := by
    calc ∑ i, g x (d i) v * g x u (b i) = ∑ i, g x (b i) u * g x (d i) v :=
          Finset.sum_congr rfl fun i _ ↦ by rw [g.apply_comm x u (b i), mul_comm]
      _ = g x u v := sum_apply_mul_apply_dualBasis g x b u v
  change ∑ i, g x (g.leviCivitaConnection.curvatureTensor x (d i) u v) (b i) +
      ∑ i, metricHessian g φ x (d i) v * g x u (b i) -
      metricHessian g φ x u v * ∑ i, g x (d i) (b i) +
      ∑ i, g x (d i) v * g x (g.leviCivitaConnection (metricGrad g φ) x u) (b i) -
      g x u v * ∑ i, g x (g.leviCivitaConnection (metricGrad g φ) x (d i)) (b i) +
      mvfderiv I φ x u * mvfderiv I φ x v * ∑ i, g x (d i) (b i) -
      ∑ i, mvfderiv I φ x (d i) * mvfderiv I φ x v * g x u (b i) +
      ∑ i, (mvfderiv I φ x (d i) * g x u v - mvfderiv I φ x u * g x (d i) v) *
        g x (metricGrad g φ x) (b i) -
      metricGradNormSq g φ x * (g x u v * ∑ i, g x (d i) (b i) -
        ∑ i, g x (d i) v * g x u (b i)) = _
  rw [hH₁, hdim, hH₂, hΔ, hP₁, hP₂, hvu]; ring

/-- **Scalar curvature under conformal rescaling** `f = exp(2φ)` of a smooth nondegenerate metric
`g` of dimension `n`. -/
theorem scalarCurvature_rescale
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) {φ : M → ℝ}
    (hfφ : ∀ x, f x = Real.exp (2 * φ x)) (x : M) :
    (rescale g f hf hf_pos).scalarCurvature (rescale g f hf hf_pos).leviCivitaConnection x =
      (f x)⁻¹ *
        (g.scalarCurvature g.leviCivitaConnection x -
          2 * ((Module.finrank ℝ E : ℝ) - 1) * metricLaplacian g φ x -
          ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) *
            metricGradNormSq g φ x) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have htr : ((rescale g f hf hf_pos) x).toBilinForm.metricTrace
      ((rescale g f hf hf_pos).nondegenerate x)
      ((rescale g f hf hf_pos).leviCivitaConnection.ricciTensor x) =
        (f x)⁻¹ * ∑ i, (rescale g f hf hf_pos).leviCivitaConnection.ricciTensor x (d i) (b i) := by
    rw [LinearMap.BilinForm.metricTrace_eq_sum_of_dual ((rescale g f hf hf_pos).symm x)
      ((rescale g f hf hf_pos).nondegenerate x) _ b (fun j ↦ (f x)⁻¹ • d j)]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(rescale g f hf hf_pos).isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x
        (b i), map_smul, LinearMap.smul_apply, smul_eq_mul]
    · intro i j
      simp only [ContinuousLinearMap.toBilinForm_apply, rescale_apply, map_smul, smul_eq_mul]
      have hd : g x (b i) (d j) = if i = j then 1 else 0 :=
        LinearMap.BilinForm.apply_dualBasis_right (g.nondegenerate x) (g.symm x) b i j
      rw [← mul_assoc, inv_mul_cancel₀ (hf_pos x).ne', one_mul, hd]
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def, htr,
    ContMDiffNondegenerateMetric.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
  have hG : ∑ i, mvfderiv I φ x (d i) * mvfderiv I φ x (b i) = metricGradNormSq g φ x := by
    have h := sum_apply_dualBasis_mul_apply g x b (mvfderiv I φ x).toLinearMap (metricGrad g φ x)
    change ∑ i, mvfderiv I φ x (d i) * g x (b i) (metricGrad g φ x) =
        mvfderiv I φ x (metricGrad g φ x) at h
    simpa only [apply_metricGrad_right, metricGradNormSq_def] using h
  have hdim : ∑ i, g x (d i) (b i) = (Module.finrank ℝ E : ℝ) := by
    have h1 : ∀ i, g x (d i) (b i) = 1 := fun i ↦ by
      simpa using LinearMap.BilinForm.apply_dualBasis_left (g.nondegenerate x) b i i
    simp [h1, TauCeti.finrank_tangentSpace]
  have hΔsum : ∑ i, metricHessian g φ x (d i) (b i) = metricLaplacian g φ x :=
    (metricLaplacian_eq_sum_dualBasis g φ x b).symm
  change (f x)⁻¹ * ∑ i, (rescale g f hf hf_pos).leviCivitaConnection.ricciTensor x (d i) (b i) =
    (f x)⁻¹ * (∑ i, g.leviCivitaConnection.ricciTensor x (d i) (b i) -
      2 * ((Module.finrank ℝ E : ℝ) - 1) * metricLaplacian g φ x -
      ((Module.finrank ℝ E : ℝ) - 1) * ((Module.finrank ℝ E : ℝ) - 2) * metricGradNormSq g φ x)
  simp only [ricciTensor_rescale g hf hf_pos hfφ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hG, hdim]
  dsimp only [d]
  rw [hΔsum]
  ring

/-- **Schouten tensor under conformal rescaling** `f = exp(2φ)` in dimension `n ≥ 3`. -/
theorem schoutenTensor_rescale
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) {φ : M → ℝ}
    (hfφ : ∀ x, f x = Real.exp (2 * φ x)) (hn : 3 ≤ Module.finrank ℝ E) (x : M)
    (u v : TangentSpace I x) :
    schoutenTensor (rescale g f hf hf_pos) x u v =
      schoutenTensor g x u v - metricHessian g φ x u v +
        mvfderiv I φ x u * mvfderiv I φ x v - metricGradNormSq g φ x / 2 * g x u v := by
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  have hf0 : f x ≠ 0 := (hf_pos x).ne'
  rw [schoutenTensor_apply, ricciTensor_rescale g hf hf_pos hfφ,
    scalarCurvature_rescale g hf hf_pos hfφ, rescale_apply, schoutenTensor_apply]
  field_simp; ring

/-- **Weyl tensor under conformal rescaling** in dimension `n ≥ 3`:
`W_(f g)(u, v, w, z) = f(x) W_g(u, v, w, z)`. -/
theorem weylTensor_rescale
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hn : 3 ≤ Module.finrank ℝ E) (x : M) (u v w z : TangentSpace I x) :
    weylTensor (rescale g f hf hf_pos) x u v w z = f x * weylTensor g x u v w z := by
  set φ : M → ℝ := fun y ↦ Real.log (f y) / 2
  have hfφ (y : M) : f y = Real.exp (2 * φ y) := by
    simp only [φ, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_log (hf_pos y)]
  simp only [weylTensor_apply, ContinuousLinearMap.toBilinForm_apply,
    LinearMap.BilinForm.kulkarniNomizu_apply, rescale_apply,
    schoutenTensor_rescale g hf hf_pos hfφ hn, curvatureTensor_rescale g hf hf_pos hfφ]
  have hH (a b : TangentSpace I x) :
      g x (g.leviCivitaConnection (metricGrad g φ) x a) b = metricHessian g φ x a b := rfl
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, hH,
    apply_metricGrad_left]
  ring

private theorem mvfderiv_schoutenTensor_sub_metricHessian_add
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {X W : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hW : CMDiff ∞ (T% W)) (V : Π x : M, TangentSpace I x) (x : M) :
    mvfderiv I (fun y ↦ schoutenTensor g y (X y) (W y) - metricHessian g φ y (X y) (W y) +
      mvfderiv I φ y (X y) * mvfderiv I φ y (W y) -
      metricGradNormSq g φ y / 2 * g y (X y) (W y)) x (V x) =
    mvfderiv I (fun y ↦ schoutenTensor g y (X y) (W y)) x (V x) -
      mvfderiv I (fun y ↦ metricHessian g φ y (X y) (W y)) x (V x) +
      (metricHessian g φ x (V x) (X x) +
        mvfderiv I φ x (g.leviCivitaConnection X x (V x))) * mvfderiv I φ x (W x) +
      mvfderiv I φ x (X x) * (metricHessian g φ x (V x) (W x) +
        mvfderiv I φ x (g.leviCivitaConnection W x (V x))) -
      metricHessian g φ x (V x) (metricGrad g φ x) * g x (X x) (W x) -
      metricGradNormSq g φ x / 2 *
        (g x (g.leviCivitaConnection X x (V x)) (W x) +
          g x (X x) (g.leviCivitaConnection W x (V x))) := by
  have hG : CMDiff ∞ (T% (metricGrad g φ)) := contMDiff_metricGrad g hφ
  have hGx : MDiffAt (T% (metricGrad g φ)) x := hG.mdifferentiableAt (by simp)
  have hXx : MDiffAt (T% X) x := hX.mdifferentiableAt (by simp)
  have hWx : MDiffAt (T% W) x := hW.mdifferentiableAt (by simp)
  have hd {U : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x) :
      MDiffAt (fun y ↦ mvfderiv I φ y (U y)) x := by
    simpa only [apply_metricGrad_left] using g.mdifferentiableAt_apply hGx hU
  have hP := mdifferentiableAt_schoutenTensor_apply g hXx hWx
  have hH : MDiffAt (fun y ↦ metricHessian g φ y (X y) (W y)) x := by
    simp only [metricHessian_def]
    exact g.mdifferentiableAt_apply
      ((g.leviCivitaConnection.contMDiff_apply hX hG).mdifferentiableAt (by simp)) hWx
  have hN : (fun y ↦ (metricGradNormSq g φ y / 2 : ℝ)) =
      fun y ↦ (1 / 2 : ℝ) * g y (metricGrad g φ y) (metricGrad g φ y) := by
    funext y; rw [metricGradNormSq_eq_apply]; ring
  have hGG : MDiffAt (fun y ↦ g y (metricGrad g φ y) (metricGrad g φ y)) x :=
    g.mdifferentiableAt_apply hGx hGx
  have hNx : MDiffAt (fun y ↦ (metricGradNormSq g φ y / 2 : ℝ)) x := by
    rw [hN]; exact mdifferentiableAt_const.mul hGG
  have hPH : MDiffAt (fun y ↦ schoutenTensor g y (X y) (W y) - metricHessian g φ y (X y) (W y)) x :=
    hP.sub hH
  have hdd : MDiffAt (fun y ↦ mvfderiv I φ y (X y) * mvfderiv I φ y (W y)) x :=
    (hd hXx).mul (hd hWx)
  have hPHd : MDiffAt (fun y ↦ schoutenTensor g y (X y) (W y) - metricHessian g φ y (X y) (W y) +
      mvfderiv I φ y (X y) * mvfderiv I φ y (W y)) x := hPH.add hdd
  have hNi : MDiffAt (fun y ↦ metricGradNormSq g φ y / 2 * g y (X y) (W y)) x :=
    hNx.mul (g.mdifferentiableAt_apply hXx hWx)
  rw [mvfderiv_fun_sub hPHd hNi, mvfderiv_fun_add hPH hdd, mvfderiv_fun_sub hP hH,
    mvfderiv_fun_mul (hd hXx) (hd hWx), mvfderiv_fun_mul hNx (g.mdifferentiableAt_apply hXx hWx),
    hN, mvfderiv_fun_mul mdifferentiableAt_const hGG, mvfderiv_const]
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hGV := hmc.mvfderiv_eq hGx hGx (V x)
  have hXW := hmc.mvfderiv_eq hXx hWx (V x)
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, zero_apply, hGV, hXW,
    metricHessian_apply_eq_mvfderiv_sub g hφ x V X hXx,
    metricHessian_apply_eq_mvfderiv_sub g hφ x V W hWx]
  rw [metricHessian_def, g.apply_comm x (metricGrad g φ x), ← metricGradNormSq_eq_apply]
  ring

/-- **Cotton tensor under conformal rescaling** `f = exp(2φ)` in dimension `n ≥ 3`:
`C_(f g)(u, v, w) = C_g(u, v, w) + W_g(v, w, grad_g φ, u)`. -/
theorem cottonTensor_rescale
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) {φ : M → ℝ}
    (hfφ : ∀ x, f x = Real.exp (2 * φ x)) (hn : 3 ≤ Module.finrank ℝ E) (x : M)
    (u v w : TangentSpace I x) :
    cottonTensor (rescale g f hf hf_pos) x u v w =
      cottonTensor g x u v w + weylTensor g x v w (metricGrad g φ x) u := by
  have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := by
    simpa only [hfφ, Real.log_exp, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using
      (hf.log fun y ↦ (hf_pos y).ne').div_const 2
  have hP := schoutenTensor_rescale g hf hf_pos hfφ hn
  obtain rfl : f = fun y ↦ Real.exp (2 * φ y) := funext hfφ
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hXx : MDiffAt (T% X) x := hX.mdifferentiableAt (by simp)
  have hYx : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hZx : MDiffAt (T% Z) x := hZ.mdifferentiableAt (by simp)
  simp only [cottonTensor_apply_of_mdifferentiableAt (rescale g _ hf hf_pos) hXx hYx hZx, hP]
  rw [leviCivitaConnection_rescale_apply g hf hf_pos hXx,
    leviCivitaConnection_rescale_apply g hf hf_pos hXx,
    leviCivitaConnection_rescale_apply g hf hf_pos hYx,
    leviCivitaConnection_rescale_apply g hf hf_pos hZx,
    cottonTensor_apply_of_mdifferentiableAt g hXx hYx hZx,
    mvfderiv_schoutenTensor_sub_metricHessian_add g hφ hX hY Z x,
    mvfderiv_schoutenTensor_sub_metricHessian_add g hφ hX hZ Y x]
  have hR := mvfderiv_metricHessian_sub_swap g hφ hX hY hZ x
  dsimp only at hR
  rw [g.leviCivitaConnection.curvatureTensor_antisymm x (Z x) (Y x)] at hR
  have hφx : MDiffAt φ x := hφ.mdifferentiableAt (by simp)
  simp only [weylTensor_apply, LinearMap.BilinForm.kulkarniNomizu_apply,
    ContinuousLinearMap.toBilinForm_apply, conformalConnectionTensor_exp_two_mul_apply g hφx,
    metricHessian_def] at hR ⊢
  simp only [map_add, map_sub, map_smul, map_neg, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, add_apply, sub_apply, smul_apply, neg_apply,
    smul_eq_mul, apply_metricGrad_left, apply_metricGrad_right] at hR ⊢
  have hH (a b : TangentSpace I x) :
      g x (g.leviCivitaConnection (metricGrad g φ) x a) b =
        g x (g.leviCivitaConnection (metricGrad g φ) x b) a := by
    rw [← metricHessian_def, ← metricHessian_def, metricHessian_symm g hφ x]
  have hPs (a b : TangentSpace I x) : schoutenTensor g x a b = schoutenTensor g x b a :=
    schoutenTensor_comm g x a b
  simp only [metricGradNormSq_eq_apply, ← apply_metricGrad_left g φ x,
    g.apply_comm x (Y x) (Z x), g.apply_comm x (X x) (Z x), g.apply_comm x (X x) (Y x),
    g.apply_comm x (metricGrad g φ x) (g.leviCivitaConnection (metricGrad g φ) x (Y x)),
    g.apply_comm x (metricGrad g φ x) (g.leviCivitaConnection (metricGrad g φ) x (Z x)),
    hH (Z x) (X x), hH (Y x) (X x), hH (Z x) (Y x),
    hH (metricGrad g φ x) (Y x), hH (metricGrad g φ x) (Z x),
    hPs (Z x) (X x), hPs (Y x) (X x), hPs (Z x) (Y x),
    hPs (metricGrad g φ x) (Y x), hPs (metricGrad g φ x) (Z x)] at hR ⊢
  linear_combination -hR

end ConformalLaws

end Papers.arxiv_2107_05389

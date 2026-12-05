module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Epstein, "Double groupoids in the
   theory of material uniformity", arXiv:2112.13887 (v1), https://arxiv.org/abs/2112.13887.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13887.UniformityAndLayers
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Existence

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Layered Structures and Frobenius Integrability of `ker(B)`

Formalizes Section 3 of Marcelo Epstein, *Double groupoids in the theory
of material uniformity* (`arXiv:2112.13887v1`), under standard Lean axioms (`main.tex`, lines
214–251):

* `Papers.arxiv_2112_13887.nullDistribution`: the null distribution `ker(B)` (`main.tex:219`).
* `Papers.arxiv_2112_13887.isInvolutiveDistribution_nullDistribution`: Proposition 3.1
  (`main.tex:225`) proving involutivity without assuming constant rank.
* `Papers.arxiv_2112_13887.exists_isIntegralManifold_nullDistribution`: Frobenius local integral
  manifolds for regular distributions (`main.tex:223`).
* `Papers.arxiv_2112_13887.model_nullDistribution_eq8`–`model_eq11`: coordinate derivations
  (`eq8`–`eq11`, `main.tex:233–248`).
* `Papers.arxiv_2112_13887.laminatedScaleFrame_*`: concrete 3D laminated (`m = 2`) witness.
-/

public section

open Bundle FiberBundle CategoryTheory VectorField Module Set
open scoped ContDiff InnerProductSpace Manifold Topology Matrix

namespace Papers.arxiv_2112_13887

noncomputable section

section LayeredStructures

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The null distribution `ker(B)` (`main.tex:219`). -/
def nullDistribution (P₁ P₂ : FrameField I M) (x : M) : Submodule ℝ (TangentSpace I x) where
  carrier := {v | ∀ w, nonUniformityTensor P₁ P₂ x w v = 0}
  zero_mem' w := by simp
  add_mem' ha hb w := by simp [ha w, hb w]
  smul_mem' c a ha w := by simp [ha w]

@[simp]
theorem mem_nullDistribution (P₁ P₂ : FrameField I M) (x : M) (v : TangentSpace I x) :
    v ∈ nullDistribution P₁ P₂ x ↔ ∀ w, nonUniformityTensor P₁ P₂ x w v = 0 := by rfl

/-- Differential characterization of `nullDistribution`: `d(P₂⁻¹ ∘ P₁)(x)(v) = 0`. -/
theorem mem_nullDistribution_iff_mvfderiv (P₁ P₂ : FrameField I M) (x : M)
    (v : TangentSpace I x) :
    v ∈ nullDistribution P₁ P₂ x ↔
      ∀ u : E, mvfderiv I (fun y ↦ (P₂ y).symm (P₁ y u)) x v = 0 := by
  rw [mem_nullDistribution]
  refine ⟨fun hv u ↦ ?_, fun hv w ↦ ?_⟩
  · have h := hv (P₁ x u)
    rw [nonUniformityTensor_apply_eq_mvfderiv, neg_eq_zero] at h
    exact (P₂ x).injective (h.trans (map_zero (P₂ x)).symm)
  · rw [← (P₁ x).apply_symm_apply w, nonUniformityTensor_apply_eq_mvfderiv,
      hv ((P₁ x).symm w), map_zero, neg_zero]

/-- **Proposition 3.1** (`main.tex:225`): `nullDistribution P₁ P₂` is always involutive. -/
theorem isInvolutiveDistribution_nullDistribution (P₁ P₂ : FrameField I M) :
    TauCeti.IsInvolutiveDistribution I (nullDistribution P₁ P₂) := by
  have : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  rw [TauCeti.isInvolutiveDistribution_iff]
  intro U hU V W hV hW hVD hWD x hx
  rw [mem_nullDistribution_iff_mvfderiv]; intro u
  let f : M → E := fun y ↦ (P₂ y).symm (P₁ y u)
  have hf : CMDiffAt ∞ f x :=
    (P₂.contMDiff_pullback (le_refl ∞)
      (P₁.contMDiff_pushforward (le_refl ∞) contMDiff_const)) x
  have hz {Z : ∀ y : M, TangentSpace I y} (hZ : ∀ y ∈ U, Z y ∈ nullDistribution P₁ P₂ y) :
      (fun y ↦ mvfderiv I f y (Z y)) =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (mem_nullDistribution_iff_mvfderiv P₁ P₂ y (Z y)).mp (hZ y hy) u
  rw [mvfderiv_mlieBracket hf (by simp) (hV.mdifferentiableAt (hU.mem_nhds hx))
    (hW.mdifferentiableAt (hU.mem_nhds hx)), (hz hWD).mvfderiv_eq, (hz hVD).mvfderiv_eq,
    mvfderiv_const]; simp

/-- Frobenius local integral manifolds (`main.tex:223`). -/
theorem exists_isIntegralManifold_nullDistribution [I.Boundaryless]
    (P₁ P₂ : FrameField I M) {m : ℕ∞} (hm : 1 ≤ m) {k : ℕ}
    (hD : TauCeti.IsContMDiffDistribution I m k (nullDistribution P₁ P₂)) (x : M) :
    ∃ (W : Submodule ℝ E) (Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E m)
      (U : TopologicalSpace.Opens W) (u : U) (f : U → M),
      Module.finrank ℝ W = k ∧ x ∈ Φ.source ∧
        (∀ y ∈ Φ.source,
          (nullDistribution P₁ P₂ y).map (mfderiv I 𝓘(ℝ, E) Φ y).toLinearMap = W) ∧
        f u = x ∧ range f ⊆ Φ.source ∧ Topology.IsEmbedding f ∧
        TauCeti.IsSliceChart Φ.toOpenPartialHomeomorph
          (range fun w : W ↦ Φ x + (w : E)) (range f) ∧
        TauCeti.IsIntegralManifold 𝓘(ℝ, W) m (nullDistribution P₁ P₂) f := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have hmr : (m : ℕ∞ω) + 1 ≤ ∞ := by cases m with | top => simp | coe n => norm_cast; exact le_top
  exact (isInvolutiveDistribution_nullDistribution P₁ P₂).exists_isIntegralManifold hm hmr hD x

section CoordinateEquations

private theorem contDiff_model_frame_coord {ι : Type*} (P : FrameField 𝓘(ℝ, E) E)
    (b : Basis ι ℝ E) (i α : ι) : ContDiff ℝ ∞ (fun y : E ↦ b.coord i (P y (b α))) :=
  (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.comp <|
    contMDiff_vectorSpace_iff_contDiff.mp (P.contMDiff_pushforward (le_refl ∞) contMDiff_const)

private theorem contDiff_model_invFrame_coord {ι : Type*} (P : FrameField 𝓘(ℝ, E) E)
    (b : Basis ι ℝ E) (α j : ι) : ContDiff ℝ ∞ (fun z : E ↦ b.coord α ((P z).symm (b j))) :=
  (LinearMap.toContinuousLinearMap (b.coord α)).contDiff.comp <| contMDiff_iff_contDiff.mp <|
    P.contMDiff_pullback (le_refl ∞) (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const)

private theorem contDiff_model_invFrame_fderiv {ι : Type*} (P : FrameField 𝓘(ℝ, E) E)
    (b : Basis ι ℝ E) (α j k : ι) :
    ContDiff ℝ ∞ (fun y : E ↦ fderiv ℝ (fun z ↦ b.coord α ((P z).symm (b j))) y (b k)) :=
  ((contDiff_model_invFrame_coord P b α j).contDiff_fderiv_apply (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

private theorem contDiff_model_christoffel {ι : Type*} (P : FrameField 𝓘(ℝ, E) E)
    (b : Basis ι ℝ E) (i j k : ι) :
    ContDiff ℝ ∞ (fun y : E ↦ b.coord i
      (P.covariantDerivative (fun z : E ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) y (b k))) := by
  have : Finite ι := Module.Finite.finite_basis b
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [show (fun y : E ↦ b.coord i
      (P.covariantDerivative (fun z : E ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) y (b k))) =
      fun y : E ↦ ∑ α, b.coord i (P y (b α)) *
        fderiv ℝ (fun z ↦ b.coord α ((P z).symm (b j))) y (b k) from
    funext fun y ↦ P.model_christoffel_eq_pos b y i j k]
  exact ContDiff.sum fun α _ ↦
    (contDiff_model_frame_coord P b i α).mul (contDiff_model_invFrame_fderiv P b α j k)

omit [FiniteDimensional ℝ E] in
private theorem basis_dual_expand {ι : Type*} [Fintype ι] (b : Basis ι ℝ E)
    (F : E →L[ℝ] ℝ) (u : E) : F u = ∑ l, b.coord l u * F (b l) := by
  conv_lhs => rw [← b.sum_repr u, map_sum]
  simp [Basis.coord_apply, mul_comm]

/-- Equation (8) (`main.tex:233`). -/
theorem model_nullDistribution_eq8 {ι : Type*} [Fintype ι]
    (P₁ P₂ : FrameField 𝓘(ℝ, E) E) (b : Basis ι ℝ E) {V W : E → E} {x : E}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hVD : ∀ᶠ y in 𝓝 x, V y ∈ nullDistribution P₁ P₂ y)
    (hWD : ∀ᶠ y in 𝓝 x, W y ∈ nullDistribution P₁ P₂ y) (i j : ι) :
    b.coord i (nonUniformityTensor P₁ P₂ x (b j) (VectorField.mlieBracket 𝓘(ℝ, E) V W x)) =
      ∑ k, b.coord i (nonUniformityTensor P₁ P₂ x (b j) (b k)) *
        ∑ l, (b.coord l (V x) * fderiv ℝ (fun y ↦ b.coord k (W y)) x (b l) -
          b.coord l (W x) * fderiv ℝ (fun y ↦ b.coord k (V y)) x (b l)) ∧
    ∑ k, b.coord i (nonUniformityTensor P₁ P₂ x (b j) (b k)) *
        ∑ l, (b.coord l (V x) * fderiv ℝ (fun y ↦ b.coord k (W y)) x (b l) -
          b.coord l (W x) * fderiv ℝ (fun y ↦ b.coord k (V y)) x (b l)) =
      -∑ k, ∑ l, fderiv ℝ (fun y ↦ b.coord i (nonUniformityTensor P₁ P₂ y (b j) (b k))) x (b l) *
        (b.coord l (V x) * b.coord k (W x) - b.coord l (W x) * b.coord k (V x)) := by
  let Bfn (k : ι) (y : E) : ℝ := b.coord i (nonUniformityTensor P₁ P₂ y (b j) (b k))
  have hB_diff (k : ι) : DifferentiableAt ℝ (Bfn k) x := by
    rw [show Bfn k = fun y ↦
        b.coord i (P₁.covariantDerivative (fun z ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) y (b k)) -
        b.coord i (P₂.covariantDerivative (fun z ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) y (b k))
      from funext fun y ↦ model_nonUniformityTensor_eq_christoffel_sub P₁ P₂ b y i j k]
    exact ((contDiff_model_christoffel P₁ b i j k).differentiable (by simp) x).sub
      ((contDiff_model_christoffel P₂ b i j k).differentiable (by simp) x)
  have hexpand (y u : E) :
      b.coord i (nonUniformityTensor P₁ P₂ y (b j) u) = ∑ k, Bfn k y * b.coord k u := by
    let L : E →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap (b.coord i)).comp
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).toContinuousLinearMap.comp
        ((nonUniformityTensor P₁ P₂ y
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (b j))).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap))
    simpa [Bfn, L, mul_comm, NormedSpace.fromTangentSpace_apply,
      NormedSpace.fromTangentSpace_symm_apply] using basis_dual_expand b L u
  have h1 : b.coord i (nonUniformityTensor P₁ P₂ x (b j)
        (VectorField.mlieBracket 𝓘(ℝ, E) V W x)) =
      ∑ k, Bfn k x * ∑ l, (b.coord l (V x) * fderiv ℝ (fun y ↦ b.coord k (W y)) x (b l) -
          b.coord l (W x) * fderiv ℝ (fun y ↦ b.coord k (V y)) x (b l)) := by
    rw [congrFun (VectorField.mlieBracket_eq_lieBracket (V := V) (W := W)) x,
      congrFun VectorField.lieBracket_eq x, hexpand x]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (Bfn k x * ·) ?_
    have hck {Z : E → E} {u : E} (hZ : DifferentiableAt ℝ Z x) :
        b.coord k (fderiv ℝ Z x u) = fderiv ℝ (fun y ↦ b.coord k (Z y)) x u :=
      (congrArg (fun L : E →L[ℝ] ℝ ↦ L u) ((LinearMap.toContinuousLinearMap
        (b.coord k)).hasFDerivAt.comp x hZ.hasFDerivAt).fderiv).symm
    rw [map_sub, hck hW, hck hV, basis_dual_expand b _ (V x), basis_dual_expand b _ (W x),
      ← Finset.sum_sub_distrib]
  refine ⟨h1, ?_⟩
  have hprod {Z : E → E} (hZ : DifferentiableAt ℝ Z x)
      (hZD : ∀ᶠ y in 𝓝 x, Z y ∈ nullDistribution P₁ P₂ y) (u : E) :
      ∑ k, Bfn k x * fderiv ℝ (fun y ↦ b.coord k (Z y)) x u =
        -∑ k, fderiv ℝ (Bfn k) x u * b.coord k (Z x) := by
    have hzero : (fun y ↦ ∑ k, Bfn k y * b.coord k (Z y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hZD] with y hy
      exact (hexpand y (Z y)).symm.trans <| by
        rw [(mem_nullDistribution P₁ P₂ y (Z y)).mp hy (b j)]; exact map_zero _
    have hd := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      (hB_diff k).hasFDerivAt.fun_mul ((LinearMap.toContinuousLinearMap
        (b.coord k)).differentiableAt.comp x hZ).hasFDerivAt
    have hd0 := congrArg (fun L : E →L[ℝ] ℝ ↦ L u)
      (hd.fderiv.symm.trans (hzero.fderiv_eq.trans (hasFDerivAt_const (0 : ℝ) x).fderiv))
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, zero_apply,
      Finset.sum_add_distrib] at hd0
    rw [eq_neg_iff_add_eq_zero, ← hd0]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  conv_lhs =>
    simp only [Finset.sum_sub_distrib, ← basis_dual_expand b _ (V x),
      ← basis_dual_expand b _ (W x), mul_sub]
    rw [hprod hW hWD (V x), hprod hV hVD (W x), neg_sub_neg, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [basis_dual_expand b _ (V x), basis_dual_expand b _ (W x), Finset.sum_mul,
    Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- Equation (9) (`main.tex:237`). -/
theorem model_christoffel_deriv_eq9 {ι : Type*} [Fintype ι]
    (P : FrameField 𝓘(ℝ, E) E) (b : Basis ι ℝ E) (x : E) (i j k l : ι) :
    fderiv ℝ (fun y ↦ b.coord i
        (P.covariantDerivative (fun z : E ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) y (b k))) x (b l) =
      ∑ α, b.coord i (P x (b α)) *
        fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ b.coord α ((P y).symm (b j))) z (b k)) x (b l) -
      ∑ m, b.coord m (P.covariantDerivative
          (fun z : E ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) x (b k)) *
        b.coord i (P.covariantDerivative
          (fun z : E ↦ (b m : TangentSpace 𝓘(ℝ, E) z)) x (b l)) := by
  rw [show (fun y ↦ b.coord i
      (P.covariantDerivative (fun z : E ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) y (b k))) =
      fun y ↦ ∑ α, b.coord i (P y (b α)) *
        fderiv ℝ (fun z ↦ b.coord α ((P z).symm (b j))) y (b k) from
    funext fun y ↦ P.model_christoffel_eq_pos b y i j k]
  have hdsum := HasFDerivAt.fun_sum (u := Finset.univ) fun α _ ↦
    ((contDiff_model_frame_coord P b i α).differentiable (by simp) x).hasFDerivAt.fun_mul
      ((contDiff_model_invFrame_fderiv P b α j k).differentiable (by simp) x).hasFDerivAt
  have hderiv : fderiv ℝ (fun y ↦ ∑ α, b.coord i (P y (b α)) *
      fderiv ℝ (fun z ↦ b.coord α ((P z).symm (b j))) y (b k)) x (b l) =
      ∑ α, (fderiv ℝ (fun y ↦ b.coord i (P y (b α))) x (b l) *
        fderiv ℝ (fun z ↦ b.coord α ((P z).symm (b j))) x (b k) +
        b.coord i (P x (b α)) *
        fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ b.coord α ((P y).symm (b j))) z (b k)) x (b l)) := by
    have hfd := congrArg (fun L : E →L[ℝ] ℝ ↦ L (b l)) hdsum.fderiv
    simp only [sum_apply, add_apply, smul_apply, smul_eq_mul] at hfd
    rw [hfd]; exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hinv_expand (α : ι) : fderiv ℝ (fun z ↦ b.coord α ((P z).symm (b j))) x (b k) =
      ∑ m, b.coord α ((P x).symm (b m)) * b.coord m (P.covariantDerivative
        (fun z : E ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) x (b k)) := by
    let bj : ∀ z : E, TangentSpace 𝓘(ℝ, E) z :=
      fun z ↦ (NormedSpace.fromTangentSpace z).symm (b j)
    let bk := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (b k)
    have hmd : DifferentiableAt ℝ (fun y : E ↦ (P y).symm (bj y)) x :=
      (P.mdifferentiableAt_pullback
        (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr
          (differentiableAt_const (x := x) (b j)))).differentiableAt
    have hcomp := congrArg (fun L : E →L[ℝ] ℝ ↦ L (b k))
      ((LinearMap.toContinuousLinearMap (b.coord α)).hasFDerivAt.comp x hmd.hasFDerivAt).fderiv
    have hm : b.coord α ((P x).symm (P.covariantDerivative bj x bk)) =
        fderiv ℝ (fun z ↦ b.coord α ((P z).symm (b j))) x (b k) := by
      rw [P.symm_covariantDerivative_apply, TauCeti.mvfderiv_eq_fderiv_apply]; exact hcomp.symm
    rw [← hm]
    nth_rw 1 [← (NormedSpace.fromTangentSpace x).symm_apply_apply (P.covariantDerivative bj x bk),
      ← b.sum_repr (NormedSpace.fromTangentSpace x (P.covariantDerivative bj x bk))]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [mul_comm]; dsimp only [bj, bk]; rfl
  have hswap : ∑ α, fderiv ℝ (fun y ↦ b.coord i (P y (b α))) x (b l) *
      fderiv ℝ (fun z ↦ b.coord α ((P z).symm (b j))) x (b k) =
      -∑ m, b.coord m (P.covariantDerivative
          (fun z : E ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) x (b k)) *
        b.coord i (P.covariantDerivative
          (fun z : E ↦ (b m : TangentSpace 𝓘(ℝ, E) z)) x (b l)) := by
    simp_rw [hinv_expand, Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [P.model_christoffel_eq_neg b x i m l, mul_neg, neg_neg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hderiv, Finset.sum_add_distrib, hswap, add_comm, sub_eq_add_neg]

private theorem contDiff_model_invFrame_sndFDeriv_symm {ι : Type*} (P : FrameField 𝓘(ℝ, E) E)
    (b : Basis ι ℝ E) (x : E) (α j k l : ι) :
    fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ b.coord α ((P y).symm (b j))) z (b k)) x (b l) =
      fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ b.coord α ((P y).symm (b j))) z (b l)) x (b k) := by
  have hf := contDiff_model_invFrame_coord P b α j
  have hc (u : E) : fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ b.coord α ((P y).symm (b j))) z u) x =
      (ContinuousLinearMap.apply ℝ ℝ u).comp
        (fderiv ℝ (fderiv ℝ (fun y ↦ b.coord α ((P y).symm (b j)))) x) :=
    ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
      ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt).fderiv
  rw [hc (b k), hc (b l)]
  exact ((hf.contDiffAt (x := x)).isSymmSndFDerivAt (n := ∞) (by simp)).eq (b l) (b k)

/-- Equation (10) (`main.tex:240`, sign-corrected from `eq8` + `eq9`): mixed second derivatives
cancel by Schwarz's theorem. -/
theorem model_nullDistribution_eq10 {ι : Type*} [Fintype ι]
    (P₁ P₂ : FrameField 𝓘(ℝ, E) E) (b : Basis ι ℝ E) {V W : E → E} {x : E}
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hVD : ∀ᶠ y in 𝓝 x, V y ∈ nullDistribution P₁ P₂ y)
    (hWD : ∀ᶠ y in 𝓝 x, W y ∈ nullDistribution P₁ P₂ y) (i j : ι) :
    b.coord i (nonUniformityTensor P₁ P₂ x (b j) (VectorField.mlieBracket 𝓘(ℝ, E) V W x)) =
      ∑ k, ∑ l,
        ((∑ m, b.coord m (P₁.covariantDerivative
            (fun z : E ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) x (b k)) *
            b.coord i (P₁.covariantDerivative
              (fun z : E ↦ (b m : TangentSpace 𝓘(ℝ, E) z)) x (b l)) -
          ∑ m, b.coord m (P₂.covariantDerivative
            (fun z : E ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) x (b k)) *
            b.coord i (P₂.covariantDerivative
              (fun z : E ↦ (b m : TangentSpace 𝓘(ℝ, E) z)) x (b l))) *
          (b.coord l (V x) * b.coord k (W x) - b.coord l (W x) * b.coord k (V x))) := by
  have heq8 := model_nullDistribution_eq8 P₁ P₂ b hV hW hVD hWD i j
  rw [heq8.1, heq8.2]
  have hB_diff_eq (k l : ι) :
      fderiv ℝ (fun y ↦ b.coord i (nonUniformityTensor P₁ P₂ y (b j) (b k))) x (b l) =
        fderiv ℝ (fun y ↦ b.coord i (P₁.covariantDerivative
          (fun z ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) y (b k))) x (b l) -
        fderiv ℝ (fun y ↦ b.coord i (P₂.covariantDerivative
          (fun z ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) y (b k))) x (b l) := by
    rw [show (fun y ↦ b.coord i (nonUniformityTensor P₁ P₂ y (b j) (b k))) =
        (fun y ↦ b.coord i (P₁.covariantDerivative
          (fun z ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) y (b k))) -
        (fun y ↦ b.coord i (P₂.covariantDerivative
          (fun z ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) y (b k))) from
      funext fun y ↦ model_nonUniformityTensor_eq_christoffel_sub P₁ P₂ b y i j k,
      fderiv_sub ((contDiff_model_christoffel P₁ b i j k).differentiable (by simp) x)
        ((contDiff_model_christoffel P₂ b i j k).differentiable (by simp) x), sub_apply]
  have hskew (P : FrameField 𝓘(ℝ, E) E) :
      ∑ k, ∑ l, (∑ α, b.coord i (P x (b α)) *
        fderiv ℝ (fun z ↦ fderiv ℝ (fun y ↦ b.coord α ((P y).symm (b j))) z (b k)) x (b l)) *
        (b.coord l (V x) * b.coord k (W x) - b.coord l (W x) * b.coord k (V x)) = 0 := by
    refine (by intro S (h : S = -S); linarith : ∀ S : ℝ, S = -S → S = 0) _ ?_
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl fun α _ ↦
      congrArg _ (contDiff_model_invFrame_sndFDeriv_symm P b x α j k l)]; ring
  have hterm (P : FrameField 𝓘(ℝ, E) E) :
      ∑ k, ∑ l, fderiv ℝ (fun y ↦ b.coord i (P.covariantDerivative
          (fun z ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) y (b k))) x (b l) *
        (b.coord l (V x) * b.coord k (W x) - b.coord l (W x) * b.coord k (V x)) =
      -∑ k, ∑ l, (∑ m, b.coord m (P.covariantDerivative
          (fun z ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) x (b k)) *
        b.coord i (P.covariantDerivative
          (fun z ↦ (b m : TangentSpace 𝓘(ℝ, E) z)) x (b l))) *
        (b.coord l (V x) * b.coord k (W x) - b.coord l (W x) * b.coord k (V x)) := by
    simp_rw [model_christoffel_deriv_eq9, sub_mul, Finset.sum_sub_distrib]
    rw [hskew P, zero_sub]
  simp_rw [hB_diff_eq, sub_mul, Finset.sum_sub_distrib, hterm P₁, hterm P₂]
  rw [neg_sub_neg, neg_sub]

/-- Equation (11) (`main.tex:248`). -/
theorem model_eq11 {ι : Type*} (P₁ P₂ : FrameField 𝓘(ℝ, E) E) (b : Basis ι ℝ E)
    (x : E) (i j k l m : ι) :
    let G₁mjk := b.coord m (P₁.covariantDerivative
      (fun z : E ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) x (b k))
    let G₁iml := b.coord i (P₁.covariantDerivative
      (fun z : E ↦ (b m : TangentSpace 𝓘(ℝ, E) z)) x (b l))
    let G₂mjk := b.coord m (P₂.covariantDerivative
      (fun z : E ↦ (b j : TangentSpace 𝓘(ℝ, E) z)) x (b k))
    let G₂iml := b.coord i (P₂.covariantDerivative
      (fun z : E ↦ (b m : TangentSpace 𝓘(ℝ, E) z)) x (b l))
    let Bmjk := b.coord m (nonUniformityTensor P₁ P₂ x (b j) (b k))
    let Biml := b.coord i (nonUniformityTensor P₁ P₂ x (b m) (b l));
    -G₁mjk * G₁iml + G₂mjk * G₂iml = -Bmjk * Biml - Bmjk * G₂iml - G₂mjk * Biml := by
  intro G₁mjk G₁iml G₂mjk G₂iml Bmjk Biml
  dsimp only [G₁mjk, G₁iml, G₂mjk, G₂iml, Bmjk, Biml]
  rw [model_nonUniformityTensor_eq_christoffel_sub P₁ P₂ b x m j k,
    model_nonUniformityTensor_eq_christoffel_sub P₁ P₂ b x i m l]; ring

end CoordinateEquations

section LaminatedWitness

private def laminatedScaleCLM (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
    (Real.exp t - 1) • ((innerSL ℝ (b 0)).smulRight (b 0))

private theorem laminatedScaleCLM_apply (t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    laminatedScaleCLM t v k = if k = 0 then Real.exp t * v 0 else v k := by
  fin_cases k <;> simp [laminatedScaleCLM, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]; ring

private theorem laminatedScaleCLM_comp (s t : ℝ) :
    (laminatedScaleCLM s).comp (laminatedScaleCLM t) = laminatedScaleCLM (s + t) := by
  ext v k; fin_cases k <;> simp [laminatedScaleCLM_apply, Real.exp_add, mul_assoc]

private theorem laminatedScaleCLM_zero :
    laminatedScaleCLM 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext v k; fin_cases k <;> simp [laminatedScaleCLM_apply]

/-- Smooth 3D frame field on `ℝ³` with exponential scaling of `e₀` depending only on `x₂`. -/
def laminatedScaleFrame : FrameField 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  FrameField.ofModelSpace
    (fun x ↦ ContinuousLinearEquiv.equivOfInverse' (laminatedScaleCLM (x 2))
      (laminatedScaleCLM (-x 2))
      (by rw [laminatedScaleCLM_comp, add_neg_cancel, laminatedScaleCLM_zero])
      (by rw [laminatedScaleCLM_comp, neg_add_cancel, laminatedScaleCLM_zero]))
    (by
      let b := EuclideanSpace.basisFun (Fin 3) ℝ
      change ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) ↦ laminatedScaleCLM (x 2))
      rw [show (fun x : EuclideanSpace ℝ (Fin 3) ↦ laminatedScaleCLM (x 2)) =
          fun x ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
            (Real.exp ⟪b 2, x⟫_ℝ - 1) • ((innerSL ℝ (b 0)).smulRight (b 0)) from by
        ext x v; simp [laminatedScaleCLM, b, EuclideanSpace.inner_single_left]]
      exact contDiff_const.add (((Real.contDiff_exp.comp
        (innerSL ℝ (b 2)).contDiff).sub contDiff_const).smul contDiff_const))

/-- Concrete 3D laminated (`m = 2`) body (`main.tex:223`). -/
theorem laminatedScaleFrame_nullDistribution_eq_span (x : EuclideanSpace ℝ (Fin 3)) :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    nullDistribution (FrameField.stdModelFrame _) laminatedScaleFrame x =
      Submodule.comap (NormedSpace.fromTangentSpace x).toLinearMap
        (Submodule.span ℝ {b 0, b 1}) := by
  let E₃ := EuclideanSpace ℝ (Fin 3); let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hdiff (u : E₃) (v : TangentSpace 𝓘(ℝ, E₃) x) :
      mvfderiv 𝓘(ℝ, E₃) (fun y ↦ (laminatedScaleFrame y).symm
        ((FrameField.stdModelFrame E₃ y) u)) x v =
      (-Real.exp (-x 2) * (NormedSpace.fromTangentSpace x v) 2 * u 0) • b 0 := by
    rw [TauCeti.mvfderiv_eq_fderiv_apply]
    have hs (y : E₃) : (laminatedScaleFrame y).symm ((FrameField.stdModelFrame E₃ y) u) =
        laminatedScaleCLM (-y 2) u := by
      rw [FrameField.stdModelFrame_apply]; exact FrameField.ofModelSpace_symm_apply _ _ y u
    rw [show (fun y : E₃ ↦ (laminatedScaleFrame y).symm ((FrameField.stdModelFrame E₃ y) u)) =
        fun y : E₃ ↦ u + (Real.exp (-⟪b 2, y⟫_ℝ) - 1) • (u 0 • b 0) from by
      funext y; rw [hs y]; simp [laminatedScaleCLM, b, EuclideanSpace.inner_single_left]]
    have hexp : HasFDerivAt (fun y : E₃ ↦ Real.exp (-⟪b 2, y⟫_ℝ))
        (Real.exp (-⟪b 2, x⟫_ℝ) • -(innerSL ℝ (b 2))) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-⟪b 2, x⟫_ℝ)).comp_hasFDerivAt x (innerSL ℝ (b 2)).hasFDerivAt.neg
    rw [(((hexp.sub_const 1).smul_const (u 0 • b 0)).const_add u).fderiv]
    change ((Real.exp (-⟪b 2, x⟫_ℝ) • -(innerSL ℝ (b 2))).smulRight (u 0 • b 0))
      (NormedSpace.fromTangentSpace x v) = _
    simp [b, EuclideanSpace.inner_single_left, smul_smul]
  have hmem_iff (v : TangentSpace 𝓘(ℝ, E₃) x) :
      v ∈ nullDistribution (FrameField.stdModelFrame E₃) laminatedScaleFrame x ↔
        (NormedSpace.fromTangentSpace x v) 2 = 0 := by
    rw [mem_nullDistribution_iff_mvfderiv]
    refine ⟨fun hv ↦ ?_, fun hv2 u ↦ by rw [hdiff u v, hv2, mul_zero, zero_mul, zero_smul]⟩
    have h0 := hv (b 0); rw [hdiff (b 0) v, smul_eq_zero] at h0
    rcases h0 with h | h
    · rw [show (b 0) 0 = 1 by simp [b, EuclideanSpace.basisFun_apply], mul_one] at h
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (Real.exp_pos _).ne')
    · exact (b.toBasis.ne_zero 0 h).elim
  ext v; rw [hmem_iff, Submodule.mem_comap]
  change _ = 0 ↔ NormedSpace.fromTangentSpace x v ∈ Submodule.span ℝ {b 0, b 1}
  rw [Submodule.mem_span_pair]
  refine ⟨fun hv2 ↦ ⟨(NormedSpace.fromTangentSpace x v) 0, (NormedSpace.fromTangentSpace x v) 1,
    ?_⟩, fun ⟨c₀, c₁, hc⟩ ↦ ?_⟩
  · ext k; fin_cases k <;> simp [b, EuclideanSpace.basisFun_apply, hv2]
  · rw [← hc]; simp [b, EuclideanSpace.basisFun_apply]

theorem laminatedScaleFrame_isContMDiffDistribution :
    let E₃ := EuclideanSpace ℝ (Fin 3)
    TauCeti.IsContMDiffDistribution 𝓘(ℝ, E₃) ∞ 2
      (nullDistribution (FrameField.stdModelFrame E₃) laminatedScaleFrame) := by
  intro E₃; let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let X : Fin 2 → ∀ y : E₃, TangentSpace 𝓘(ℝ, E₃) y :=
    fun i y ↦ (NormedSpace.fromTangentSpace y).symm (b (Fin.castLE (by norm_num) i))
  refine TauCeti.IsDistributionFrameOn.isContMDiffDistribution (X := X)
    ⟨fun i ↦ contMDiffOn_vectorSpace_iff_contDiffOn.mpr contDiffOn_const,
      fun _ ↦ b.toBasis.linearIndependent.comp _ fun i j hij ↦ by
        ext; simpa [Fin.ext_iff] using hij, fun {y} _ ↦ ?_⟩
  rw [laminatedScaleFrame_nullDistribution_eq_span]
  change Submodule.span ℝ (Set.range (X · y)) = _
  rw [show Set.range (X · y) = (NormedSpace.fromTangentSpace y).symm.toLinearMap '' {b 0, b 1} by
      rw [Set.image_pair]; ext v; simp [X, Fin.exists_fin_two, eq_comm],
    ← Submodule.map_span]
  exact (Submodule.comap_equiv_eq_map_symm (NormedSpace.fromTangentSpace y).toLinearEquiv _).symm

theorem laminatedScaleFrame_nullDistribution_finrank (x : EuclideanSpace ℝ (Fin 3)) :
    Module.finrank ℝ (nullDistribution (FrameField.stdModelFrame _) laminatedScaleFrame x) = 2 :=
  laminatedScaleFrame_isContMDiffDistribution.finrank_eq x

end LaminatedWitness

end LayeredStructures

end

end Papers.arxiv_2112_13887

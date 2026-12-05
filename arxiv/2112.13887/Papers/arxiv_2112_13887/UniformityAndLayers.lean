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

public import Papers.arxiv_2112_13887.Defs

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Measures of Non-Uniformity and Binary Composites

Formalizes Section 2.2 (plus explicit errata counterexamples) of Marcelo Epstein,
*Double groupoids in the theory of material uniformity* (`arXiv:2112.13887v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2112_13887.eq1_printed_formula_counterexample`: refutes the sign-missing printed
  term `P¹₁ ∂₁(P¹₁)` in Equation (1) (`main.tex:155`).
* `Papers.arxiv_2112_13887.nonUniformityTensor`: non-uniformity tensor `B = ∇¹ - ∇²`
  (`eq1`, `eq6`, `main.tex:173–181`), with constancy characterizations.
* `Papers.arxiv_2112_13887.ConstitutiveLaw.composite` and Cases 1–5 (`main.tex:168–205`):
  sharp uniformity criteria (including discrete symmetry groups for Cases 1–3 and calibrated
  two-metric Case 5), uncalibrated counterexamples, `eq198_counterexample` (`main.tex:198`), and
  lower bounds refuting `main.tex:204`.
-/

public section

namespace Papers.arxiv_2112_13887

open Bundle FiberBundle CategoryTheory VectorField Module Set
open scoped ContDiff InnerProductSpace Manifold Topology Matrix

noncomputable section

private def scaleCLE (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse'
    (c • ContinuousLinearMap.id ℝ ℝ) (c⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    (by ext; simp [hc]) (by ext; simp [hc])

@[simp]
private theorem scaleCLE_apply (c : ℝ) (hc : c ≠ 0) (v : ℝ) : scaleCLE c hc v = c * v := rfl

@[simp]
private theorem scaleCLE_symm_apply (c : ℝ) (hc : c ≠ 0) (v : ℝ) :
    (scaleCLE c hc).symm v = c⁻¹ * v := rfl

section Eq1Erratum

/-- Counterexample to printed Equation (1) (`main.tex:155`): for `P(t) = exp(t) • id` on `ℝ`,
`Γ¹₁₁(x) = -1` while `P¹₁(x) ∂₁(P¹₁)(x) = exp(2x) ≠ -1`. -/
theorem eq1_printed_formula_counterexample :
    ∃ P : FrameField 𝓘(ℝ, ℝ) ℝ, ∀ x : ℝ,
      let b := Basis.singleton Unit ℝ
      b.coord () (P.covariantDerivative
          (fun y : ℝ ↦ (b () : TangentSpace 𝓘(ℝ, ℝ) y)) x (b ())) = -1 ∧
        b.coord () (P x (b ())) *
          fderiv ℝ (fun y ↦ b.coord () (P y (b ()))) x (b ()) = Real.exp (2 * x) ∧
        Real.exp (2 * x) ≠ -1 := by
  let mkExp : ℝ → ℝ ≃L[ℝ] ℝ := fun t ↦ scaleCLE (Real.exp t) (Real.exp_pos t).ne'
  let P : FrameField 𝓘(ℝ, ℝ) ℝ := FrameField.ofModelSpace mkExp (by
    rw [show (fun t : ℝ ↦ (mkExp t : ℝ →L[ℝ] ℝ)) =
        fun t ↦ Real.exp t • ContinuousLinearMap.id ℝ ℝ from by funext t; ext; simp [mkExp]]
    exact Real.contDiff_exp.smul contDiff_const)
  refine ⟨P, fun x ↦ ?_⟩
  let b := Basis.singleton Unit ℝ
  have hb0 : b () = (1 : ℝ) := by simp [b]
  have hp (y : ℝ) : b.coord () (P y (b ())) = Real.exp y := by
    rw [show (b () : ℝ) = 1 from hb0, FrameField.ofModelSpace_apply]; simp [mkExp, b]
  have hpi (y : ℝ) : b.coord () ((P y).symm (b ())) = Real.exp (-y) := by
    change b.coord () ((P y).symm ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (b ()))) = _
    rw [FrameField.ofModelSpace_symm_apply, NormedSpace.fromTangentSpace_symm_apply, hb0]
    simp [mkExp, b, Real.exp_neg]
  have h1 : b.coord () (P.covariantDerivative
      (fun y : ℝ ↦ (b () : TangentSpace 𝓘(ℝ, ℝ) y)) x (b ())) = -1 := by
    rw [FrameField.model_christoffel_eq_pos]
    simp only [Finset.univ_unique, Finset.sum_singleton, funext hpi, hp]
    have hd : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
    rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, hb0]
    simp [← Real.exp_add]
  have h2 : b.coord () (P x (b ())) *
      fderiv ℝ (fun y ↦ b.coord () (P y (b ()))) x (b ()) = Real.exp (2 * x) := by
    rw [funext hp, hp, (Real.hasDerivAt_exp x).hasFDerivAt.fderiv,
      ContinuousLinearMap.toSpanSingleton_apply, hb0]; simp [← Real.exp_add, two_mul]
  exact ⟨h1, h2, ne_of_gt (lt_trans (by norm_num : (-1 : ℝ) < 0) (Real.exp_pos _))⟩

end Eq1Erratum

section NonUniformityTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The non-uniformity tensor `B = Γ₁ - Γ₂` (`eq1`, `main.tex:175`). -/
def nonUniformityTensor (P₁ P₂ : FrameField I M) :
    Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  P₁.covariantDerivative.difference P₂.covariantDerivative

theorem nonUniformityTensor_def (P₁ P₂ : FrameField I M) :
    nonUniformityTensor P₁ P₂ = P₁.covariantDerivative.difference P₂.covariantDerivative := by rfl

@[simp]
theorem nonUniformityTensor_apply_section (P₁ P₂ : FrameField I M)
    {σ : ∀ x : M, TangentSpace I x} {x : M} (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    nonUniformityTensor P₁ P₂ x (σ x) v =
      P₁.covariantDerivative σ x v - P₂.covariantDerivative σ x v :=
  congrArg (· v) (CovariantDerivative.difference_apply _ _ hσ)

/-- Intrinsic Equation (6) (`main.tex:179`): `B x (P₁ x u) v = - (∇²_v (P₁ · u))(x)`. -/
theorem nonUniformityTensor_apply_pushforward (P₁ P₂ : FrameField I M) (x : M) (u : E)
    (v : TangentSpace I x) :
    nonUniformityTensor P₁ P₂ x (P₁ x u) v = -P₂.covariantDerivative (fun y ↦ P₁ y u) x v := by
  rw [nonUniformityTensor_apply_section P₁ P₂
      (P₁.mdifferentiableAt_pushforward mdifferentiableAt_const) v,
    P₁.covariantDerivative_pushforward_const u x, zero_apply, zero_sub]

theorem nonUniformityTensor_apply_eq_mvfderiv (P₁ P₂ : FrameField I M) (x : M) (u : E)
    (v : TangentSpace I x) :
    nonUniformityTensor P₁ P₂ x (P₁ x u) v =
      -P₂ x (mvfderiv I (fun y ↦ (P₂ y).symm (P₁ y u)) x v) := by
  rw [nonUniformityTensor_apply_pushforward, P₂.covariantDerivative_apply]

theorem nonUniformityTensor_apply (P₁ P₂ : FrameField I M) (x : M) (w v : TangentSpace I x) :
    nonUniformityTensor P₁ P₂ x w v =
      -P₂.covariantDerivative (fun y ↦ P₁ y ((P₁ x).symm w)) x v := by
  rw [← (P₁ x).apply_symm_apply w, nonUniformityTensor_apply_pushforward]
  simp

/-- General basis form of Equation (6) (`main.tex:179`). -/
theorem nonUniformityTensor_eq_neg_sum {ι : Type*} [Fintype ι] (P₁ P₂ : FrameField I M)
    (b : Basis ι ℝ E) (x : M) (w v : TangentSpace I x) :
    nonUniformityTensor P₁ P₂ x w v =
      -∑ α, b.coord α ((P₁ x).symm w) • P₂.covariantDerivative (fun y ↦ P₁ y (b α)) x v := by
  have hw : w = ∑ α, b.coord α ((P₁ x).symm w) • P₁ x (b α) := by
    simpa only [Basis.coord_apply, map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply]
      using congrArg (P₁ x) (b.sum_repr ((P₁ x).symm w)).symm
  conv_lhs => rw [hw]
  simp [nonUniformityTensor_apply_pushforward]

/-- Coordinate Equation (6) (`main.tex:179`) on the model space `E`. -/
theorem model_nonUniformityTensor_eq_neg {ι : Type*} [Fintype ι]
    (P₁ P₂ : FrameField 𝓘(ℝ, E) E) (b : Basis ι ℝ E) (x : E) (i j k : ι) :
    b.coord i (nonUniformityTensor P₁ P₂ x (b j) (b k)) =
      -∑ α, b.coord α ((P₁ x).symm (b j)) *
        b.coord i (P₂.covariantDerivative (fun y ↦ P₁ y (b α)) x (b k)) := by
  let bj := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (b j)
  let bk := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (b k)
  let ci := (b.coord i).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toLinearMap
  change ci (nonUniformityTensor P₁ P₂ x bj bk) = _
  rw [nonUniformityTensor_eq_neg_sum P₁ P₂ b x bj bk, map_neg, map_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun α _ ↦ ?_)
  rw [map_smul, smul_eq_mul]; rfl

/-- Coordinate Equation (4) (`main.tex:175`): `Bⁱⱼₖ = (Γ₁)ⁱⱼₖ - (Γ₂)ⁱⱼₖ` on `E`. -/
theorem model_nonUniformityTensor_eq_christoffel_sub {ι : Type*}
    (P₁ P₂ : FrameField 𝓘(ℝ, E) E) (b : Basis ι ℝ E) (x : E) (i j k : ι) :
    b.coord i (nonUniformityTensor P₁ P₂ x (b j) (b k)) =
      b.coord i (P₁.covariantDerivative
          (fun y : E ↦ (b j : TangentSpace 𝓘(ℝ, E) y)) x (b k)) -
        b.coord i (P₂.covariantDerivative
          (fun y : E ↦ (b j : TangentSpace 𝓘(ℝ, E) y)) x (b k)) := by
  let bj : ∀ y : E, TangentSpace 𝓘(ℝ, E) y := fun y ↦ (NormedSpace.fromTangentSpace y).symm (b j)
  let bk := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (b k)
  let ci := (b.coord i).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).toLinearMap
  have hbj : MDiffAt (T% bj) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.mpr (differentiableAt_const _)
  change ci (nonUniformityTensor P₁ P₂ x (bj x) bk) =
    ci (P₁.covariantDerivative bj x bk) - ci (P₂.covariantDerivative bj x bk)
  rw [nonUniformityTensor_apply_section P₁ P₂ hbj bk, map_sub]

/-- `B = 0` iff `y ↦ P₂(y)⁻¹ ∘ P₁(y)` is locally constant on `M`. -/
theorem nonUniformityTensor_eq_zero_iff_isLocallyConstant (P₁ P₂ : FrameField I M) :
    nonUniformityTensor P₁ P₂ = 0 ↔
      IsLocallyConstant (fun y : M ↦ (P₁ y).trans (P₂ y).symm) := by
  refine ⟨fun hB ↦ ?_, fun hloc ↦ ?_⟩
  · have hzero (u : E) (y : M) : mvfderiv I (fun z ↦ (P₂ z).symm (P₁ z u)) y = 0 := by
      ext v
      have hv := DFunLike.congr_fun (DFunLike.congr_fun (congrFun hB y) (P₁ y u)) v
      rw [Pi.zero_apply, zero_apply, zero_apply, nonUniformityTensor_apply_eq_mvfderiv,
        neg_eq_zero] at hv
      exact (P₂ y).injective (hv.trans (map_zero (P₂ y)).symm)
    have hloc : ∀ u : E, IsLocallyConstant (fun y : M ↦ (P₂ y).symm (P₁ y u)) := fun u ↦
      MDifferentiable.isLocallyConstant_of_mfderiv_eq_zero
        (fun y ↦ P₂.mdifferentiableAt_pullback
          (P₁.mdifferentiableAt_pushforward mdifferentiableAt_const))
        (fun y ↦ TauCeti.mvfderiv_eq_zero_iff.mp (hzero u y))
    let b := Module.finBasis ℝ E
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    filter_upwards [Filter.eventually_all.mpr fun i : Fin (finrank ℝ E) ↦
      (IsLocallyConstant.iff_eventually_eq _).mp (hloc (b i)) x] with y hy
    ext v; exact LinearMap.congr_fun (b.ext fun i ↦ hy i) v
  · ext x w v; simp only [Pi.zero_apply, zero_apply]
    have hx : (fun y ↦ (P₂ y).symm (P₁ y ((P₁ x).symm w))) =ᶠ[𝓝 x]
        fun _ ↦ (P₂ x).symm (P₁ x ((P₁ x).symm w)) := by
      filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hloc x] with y hy
      exact DFunLike.congr_fun hy ((P₁ x).symm w)
    rw [← (P₁ x).apply_symm_apply w, nonUniformityTensor_apply_eq_mvfderiv,
      Filter.EventuallyEq.mvfderiv_eq hx, mvfderiv_const]; simp

/-- `B = 0` iff the two material connections coincide (`∇¹ = ∇²`). -/
theorem nonUniformityTensor_eq_zero_iff_eq (P₁ P₂ : FrameField I M) :
    nonUniformityTensor P₁ P₂ = 0 ↔ P₁.covariantDerivative = P₂.covariantDerivative := by
  refine ⟨fun hB ↦ FrameField.covariantDerivative_eq_of_isLocallyConstant
      ((nonUniformityTensor_eq_zero_iff_isLocallyConstant P₁ P₂).mp hB),
    fun h ↦ by
      rw [nonUniformityTensor, h]; ext x w v
      rw [CovariantDerivative.difference_apply_eq_extend, sub_self, zero_apply]; simp⟩

/-- On a preconnected manifold, `B = 0` iff `P₂(y)⁻¹ ∘ P₁(y)` is globally constant. -/
theorem nonUniformityTensor_eq_zero_iff_comp_const [PreconnectedSpace M]
    (P₁ P₂ : FrameField I M) :
    nonUniformityTensor P₁ P₂ = 0 ↔ ∃ C : E ≃L[ℝ] E, ∀ y : M, (P₁ y).trans (P₂ y).symm = C := by
  rw [nonUniformityTensor_eq_zero_iff_isLocallyConstant]
  refine ⟨fun hloc ↦ ?_, fun ⟨C, hC⟩ ↦ ?_⟩
  · rcases isEmpty_or_nonempty M with hE | hNE
    · exact ⟨ContinuousLinearEquiv.refl ℝ E, fun y ↦ (hE.false y).elim⟩
    · obtain ⟨x₀⟩ := hNE
      exact ⟨(P₁ x₀).trans (P₂ x₀).symm, fun y ↦ hloc.apply_eq_of_preconnectedSpace y x₀⟩
  · rw [show (fun y : M ↦ (P₁ y).trans (P₂ y).symm) = fun _ ↦ C from funext hC]
    exact IsLocallyConstant.const C

end NonUniformityTensor

section CompositesAndCases

section CompositeDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Binary composite of two simple elastic constitutive laws `T₁` and `T₂` (`main.tex:170`). -/
def ConstitutiveLaw.composite (T₁ : ConstitutiveLaw I M V S₁)
    (T₂ : ConstitutiveLaw I M V S₂) : ConstitutiveLaw I M V (S₁ × S₂) where
  response x F := (T₁.response x F, T₂.response x F)

@[simp]
theorem ConstitutiveLaw.composite_response (T₁ : ConstitutiveLaw I M V S₁)
    (T₂ : ConstitutiveLaw I M V S₂) (x : M) (F : TangentSpace I x ≃L[ℝ] V) :
    (T₁.composite T₂).response x F = (T₁.response x F, T₂.response x F) := by rfl

theorem ConstitutiveLaw.composite_isMaterialIso (T₁ : ConstitutiveLaw I M V S₁)
    (T₂ : ConstitutiveLaw I M V S₂) {x y : OneJetObj I M} (g : x ⟶ y) :
    (T₁.composite T₂).IsMaterialIso g ↔ T₁.IsMaterialIso g ∧ T₂.IsMaterialIso g := by
  simp [ConstitutiveLaw.isMaterialIso_iff, Prod.ext_iff, forall_and]

theorem ConstitutiveLaw.composite_isSymmetryAt (T₁ : ConstitutiveLaw I M V S₁)
    (T₂ : ConstitutiveLaw I M V S₂) (x : M) (g : TangentSpace I x ≃L[ℝ] TangentSpace I x) :
    (T₁.composite T₂).IsSymmetryAt x g ↔ T₁.IsSymmetryAt x g ∧ T₂.IsSymmetryAt x g := by
  simp [ConstitutiveLaw.isSymmetryAt_iff, Prod.ext_iff, forall_and]

/-- Material subgroupoid of a binary composite (`main.tex:170, 204`). -/
theorem ConstitutiveLaw.composite_materialSubgroupoid (T₁ : ConstitutiveLaw I M V S₁)
    (T₂ : ConstitutiveLaw I M V S₂) :
    (T₁.composite T₂).materialSubgroupoid = T₁.materialSubgroupoid ⊓ T₂.materialSubgroupoid := by
  ext x y g
  change g ∈ (T₁.composite T₂).materialSubgroupoid.arrows x y ↔
    g ∈ T₁.materialSubgroupoid.arrows x y ∧ g ∈ T₂.materialSubgroupoid.arrows x y
  simp [ConstitutiveLaw.mem_materialSubgroupoid_arrows, forall_and]

/-- Transitivity predicate on wide subgroupoids of `Π¹(M, M)`. -/
def IsTransitiveSubgroupoid (G : Subgroupoid (OneJetObj I M)) : Prop :=
  ∀ x y : M, ∃ g : OneJetObj.mk x ⟶ OneJetObj.mk y, g ∈ G.arrows (OneJetObj.mk x) (OneJetObj.mk y)

theorem ConstitutiveLaw.isUniform_iff_isTransitiveSubgroupoid (T : ConstitutiveLaw I M V S₁) :
    T.IsUniform ↔ IsTransitiveSubgroupoid T.materialSubgroupoid := by
  rw [T.isUniform_iff_nonempty_hom]
  exact ⟨fun h x y ↦ let ⟨⟨g, hg⟩⟩ := h (OneJetObj.mk x) (OneJetObj.mk y); ⟨g, hg⟩,
    fun h x y ↦ let ⟨g, hg⟩ := h x.as y.as; ⟨⟨g, hg⟩⟩⟩

/-- Vertex subgroup of an intersection of subgroupoids (`main.tex:204`). -/
theorem mem_vertexSubgroup_inf_iff {G₁ G₂ : Subgroupoid (OneJetObj I M)} {x : M}
    (hx₁ : OneJetObj.mk x ∈ G₁.objs) (hx₂ : OneJetObj.mk x ∈ G₂.objs)
    (hx : OneJetObj.mk x ∈ (G₁ ⊓ G₂).objs) (g : OneJetObj.mk x ⟶ OneJetObj.mk x) :
    g ∈ (G₁ ⊓ G₂).vertexSubgroup hx ↔
      g ∈ G₁.vertexSubgroup hx₁ ∧ g ∈ G₂.vertexSubgroup hx₂ := by rfl

end CompositeDef

section TransverselyIsotropicSubgroupoid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Wide subgroupoid of `Π¹(M, M)` for a transversely isotropic solid (`g`, axis `n`). -/
def transverselyIsotropicSubgroupoid
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (n : ∀ x : M, TangentSpace I x) : Subgroupoid (OneJetObj I M) where
  arrows x y :=
    {f | (∀ u v, g.inner y.as (OneJetObj.toCLE f u) (OneJetObj.toCLE f v) = g.inner x.as u v) ∧
      OneJetObj.toCLE f (n x.as) = n y.as}
  inv := fun {x y} {f} hf ↦ by
    rw [Set.mem_ofPred_eq] at hf ⊢
    refine ⟨fun u v ↦ ?_, by simp [Groupoid.inv_eq_inv, OneJetObj.toCLE_inv, ← hf.2]⟩
    simpa [Groupoid.inv_eq_inv] using
      (hf.1 ((OneJetObj.toCLE f).symm u) ((OneJetObj.toCLE f).symm v)).symm
  mul := fun {x y z} {f₁} hf₁ {f₂} hf₂ ↦ by
    rw [Set.mem_ofPred_eq] at hf₁ hf₂ ⊢
    exact ⟨fun u v ↦ (hf₂.1 _ _).trans (hf₁.1 u v),
      by simp [OneJetObj.toCLE_comp, hf₁.2, hf₂.2]⟩

@[simp]
theorem mem_transverselyIsotropicSubgroupoid_arrows
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (n : ∀ x : M, TangentSpace I x) {x y : OneJetObj I M} (f : x ⟶ y) :
    f ∈ (transverselyIsotropicSubgroupoid g n).arrows x y ↔
      (∀ u v, g.inner y.as (OneJetObj.toCLE f u) (OneJetObj.toCLE f v) = g.inner x.as u v) ∧
        OneJetObj.toCLE f (n x.as) = n y.as := by rfl

theorem transverselyIsotropicSubgroupoid_isWide
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (n : ∀ x : M, TangentSpace I x) :
    (transverselyIsotropicSubgroupoid g n).IsWide :=
  ⟨fun _ ↦ ⟨fun _ _ ↦ rfl, rfl⟩⟩

end TransverselyIsotropicSubgroupoid

section Case1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Necessity in Case 1: uniformity of `P₁ ⊓ P₂` forces `B = 0`. -/
theorem case1_eq_zero_of_uniform (P₁ P₂ : FrameField I M)
    (hunif : IsTransitiveSubgroupoid (P₁.materialSubgroupoid ⊓ P₂.materialSubgroupoid)) :
    nonUniformityTensor P₁ P₂ = 0 := by
  rw [nonUniformityTensor_eq_zero_iff_isLocallyConstant, IsLocallyConstant.iff_eventually_eq]
  intro x; refine Filter.Eventually.of_forall fun y ↦ ?_
  obtain ⟨g, hg₁, hg₂⟩ := hunif x y
  rw [FrameField.mem_materialSubgroupoid_arrows] at hg₁ hg₂; ext u
  simpa [FrameField.materialIso_apply] using congrArg
    (fun L : TangentSpace I x ≃L[ℝ] TangentSpace I y ↦ (P₂ y).symm (L (P₁ x u)))
    (hg₁.symm.trans hg₂)

/-- Sufficiency in Case 1 on a preconnected manifold: `B = 0` implies uniformity. -/
theorem case1_uniform_of_eq_zero [PreconnectedSpace M] (P₁ P₂ : FrameField I M)
    (hB : nonUniformityTensor P₁ P₂ = 0) :
    IsTransitiveSubgroupoid (P₁.materialSubgroupoid ⊓ P₂.materialSubgroupoid) := by
  obtain ⟨C, hC⟩ := (nonUniformityTensor_eq_zero_iff_comp_const P₁ P₂).mp hB
  intro x y; refine ⟨OneJetObj.ofCLE (P₁.materialIso x y), by simp, ?_⟩
  rw [FrameField.mem_materialSubgroupoid_arrows, OneJetObj.toCLE_ofCLE]; ext v
  simpa [FrameField.materialIso_apply] using congrArg
    (fun L : E ≃L[ℝ] E ↦ P₂ y (L ((P₁ x).symm v))) ((hC y).trans (hC x).symm)

/-- Case 1 on a preconnected manifold (`main.tex:173`): uniformity iff `B = 0`. -/
theorem case1_uniform_iff_eq_zero [PreconnectedSpace M] (P₁ P₂ : FrameField I M) :
    IsTransitiveSubgroupoid (P₁.materialSubgroupoid ⊓ P₂.materialSubgroupoid) ↔
      nonUniformityTensor P₁ P₂ = 0 :=
  ⟨case1_eq_zero_of_uniform P₁ P₂, case1_uniform_of_eq_zero P₁ P₂⟩

private def scaleModelFrame (c : ℝ) (hc : c ≠ 0) : FrameField 𝓘(ℝ, ℝ) ℝ :=
  FrameField.ofModelSpace (fun _ ↦ scaleCLE c hc) contDiff_const

private theorem stdModelFrame_ne_scale2_metric :
    (FrameField.stdModelFrame ℝ).metric ≠ (scaleModelFrame 2 two_ne_zero).metric := by
  intro h
  let e1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1
  have hin := congrArg
    (fun g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ
        (fun z : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) z) ↦ g.inner (0 : ℝ) e1 e1) h
  rw [FrameField.metric_inner_apply, FrameField.metric_inner_apply,
    FrameField.stdModelFrame_symm_apply, scaleModelFrame,
    FrameField.ofModelSpace_symm_apply] at hin
  simp only [e1, NormedSpace.fromTangentSpace_symm_apply, scaleCLE_symm_apply] at hin
  norm_num at hin

private theorem stdModelFrame_iso_mem_scale2 (x y : ℝ) :
    OneJetObj.ofCLE ((FrameField.stdModelFrame ℝ).materialIso x y) ∈
      (metricSubgroupoid (scaleModelFrame 2 two_ne_zero).metric).arrows
        (OneJetObj.mk x) (OneJetObj.mk y) := by
  rw [mem_metricSubgroupoid_arrows, OneJetObj.toCLE_ofCLE]; intro u v
  have hiso (w : TangentSpace 𝓘(ℝ, ℝ) x) :
      ((scaleModelFrame 2 two_ne_zero y).symm ((FrameField.stdModelFrame ℝ).materialIso x y w)) =
        (scaleModelFrame 2 two_ne_zero x).symm w := by
    dsimp only [scaleModelFrame]
    rw [FrameField.ofModelSpace_symm_apply, FrameField.ofModelSpace_symm_apply,
      FrameField.materialIso_apply, FrameField.stdModelFrame_apply]
    exact congrArg (scaleCLE 2 two_ne_zero).symm (FrameField.stdModelFrame_symm_apply ℝ x w)
  rw [FrameField.metric_inner_apply, FrameField.metric_inner_apply, hiso u, hiso v]

/-- Disconnected counterexample to Case 1 converse on `{x : ℝ | x ≠ 0}`. -/
theorem case1_disconnected_counterexample :
    ∃ (U : TopologicalSpace.Opens ℝ) (P₁ P₂ : FrameField 𝓘(ℝ, ℝ) U),
      nonUniformityTensor P₁ P₂ = 0 ∧
        ¬IsTransitiveSubgroupoid (P₁.materialSubgroupoid ⊓ P₂.materialSubgroupoid) := by
  let U : TopologicalSpace.Opens ℝ := ⟨{x : ℝ | x ≠ 0}, isOpen_ne⟩
  let c : U → ℝ := fun x ↦ if (x : ℝ) < 0 then 1 else 2
  have hc_ne (x : U) : c x ≠ 0 := by dsimp [c]; split_ifs <;> norm_num
  have hc_loc : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ by
    rcases lt_or_gt_of_ne x.2 with hx | hx
    · filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds hx] with y hy
      have hy' : (y : ℝ) < 0 := hy; simp [c, hx, hy']
    · filter_upwards [(isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hx] with y hy
      have hy' : 0 < (y : ℝ) := hy; simp [c, not_lt.mpr hx.le, not_lt.mpr hy'.le]
  let mkOpen (f : U → ℝ) (hf : IsLocallyConstant f) (hne : ∀ x, f x ≠ 0) :
      FrameField 𝓘(ℝ, ℝ) U :=
    { toFun := fun x ↦ (scaleCLE (f x) (hne x)).trans
        ((NormedSpace.fromTangentSpace x.1).symm.trans
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) x).symm)
      contMDiff_toFun := fun x ↦ by
        rw [contMDiffAt_hom_bundle]
        refine ⟨contMDiffAt_id, (contMDiffAt_const
          (c := (scaleCLE (f x) (hne x) : ℝ →L[ℝ] ℝ))).congr_of_eventuallyEq ?_⟩
        let eU := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : U → Type _) x
        filter_upwards [(IsLocallyConstant.iff_eventually_eq f).mp hf x,
          eU.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x),
          TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
            (I := 𝓘(ℝ, ℝ)) x] with y hy hyU hsymm
        ext; rw [ContinuousLinearMap.inCoordinates]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.trans_apply, Bundle.Trivial.fiberBundle_trivializationAt']
        rw [Bundle.Trivialization.symmL_apply (R := ℝ) _ (Set.mem_univ y)]
        simp only [Bundle.Trivial.trivialization_symm_apply, scaleCLE_apply]
        have hsymm' (z : ℝ) : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) y).symm
            ((NormedSpace.fromTangentSpace y.1).symm z) = eU.symmL ℝ y z := by
          have htriv : (NormedSpace.fromTangentSpace y.1).symm z =
              (trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ)) x.1).symmL ℝ y.1 z := by
            rw [TangentBundle.symmL_trivializationAt_eq_core (by simp),
              tangentBundleCore_coordChange_model_space]; rfl
          rw [htriv, ← hsymm z, ContinuousLinearEquiv.symm_apply_apply]
        change eU.continuousLinearMapAt ℝ y ((TauCeti.Manifold.tangentSpaceOpenEquiv
          (I := 𝓘(ℝ, ℝ)) y).symm ((NormedSpace.fromTangentSpace y.1).symm (f y * 1))) = f x * 1
        rw [hsymm', eU.continuousLinearMapAt_symmL (by simpa [eU] using hyU) (f y * 1), hy] }
  let P₁ := mkOpen (fun _ ↦ 1) (IsLocallyConstant.const 1) (fun _ ↦ one_ne_zero)
  let P₂ := mkOpen c hc_loc hc_ne
  have hP₂₁ (z : U) (v : ℝ) : (P₂ z).symm (P₁ z v) = (c z)⁻¹ * v := by
    dsimp [P₁, P₂, mkOpen]; simp only [ContinuousLinearEquiv.apply_symm_apply, one_mul]
  refine ⟨U, P₁, P₂, ?_, fun hunif ↦ ?_⟩
  · rw [nonUniformityTensor_eq_zero_iff_isLocallyConstant, IsLocallyConstant.iff_eventually_eq]
    intro x; filter_upwards [(IsLocallyConstant.iff_eventually_eq c).mp hc_loc x] with y hy
    ext v; exact (hP₂₁ y v).trans (by rw [hy]; exact (hP₂₁ x v).symm)
  · let xm : U := ⟨-1, by simp [U]⟩; let xp : U := ⟨1, by simp [U]⟩
    obtain ⟨g, hg₁, hg₂⟩ := hunif xm xp
    rw [FrameField.mem_materialSubgroupoid_arrows] at hg₁ hg₂
    have hv := congrArg (fun L : TangentSpace 𝓘(ℝ, ℝ) xm ≃L[ℝ] TangentSpace 𝓘(ℝ, ℝ) xp ↦
      (P₂ xp).symm (L (P₁ xm (1 : ℝ)))) (hg₁.symm.trans hg₂)
    simp only [FrameField.materialIso_apply, ContinuousLinearEquiv.symm_apply_apply] at hv
    change (P₂ xp).symm (P₁ xp (1 : ℝ)) = (P₂ xm).symm (P₁ xm (1 : ℝ)) at hv
    rw [hP₂₁ xp 1, hP₂₁ xm 1] at hv; simp only [c, xm, xp] at hv; norm_num at hv

/-- Case 1 necessity for arbitrary discrete symmetry groups (`main.tex:173`): transitivity of
`P₁.symSubgroupoid G₁ ⊓ P₂.symSubgroupoid G₂` forces `B = 0` without connectedness. -/
theorem case1_discrete_eq_zero_of_uniform (P₁ P₂ : FrameField I M)
    (G₁ G₂ : Subgroup (E ≃L[ℝ] E))
    (hG₁ : DiscreteTopology ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) '' (G₁ : Set (E ≃L[ℝ] E))))
    (hG₂ : DiscreteTopology ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) '' (G₂ : Set (E ≃L[ℝ] E))))
    (hunif : IsTransitiveSubgroupoid (P₁.symSubgroupoid G₁ ⊓ P₂.symSubgroupoid G₂)) :
    nonUniformityTensor P₁ P₂ = 0 :=
  (nonUniformityTensor_eq_zero_iff_isLocallyConstant P₁ P₂).mpr
    (FrameField.isLocallyConstant_comp_of_discrete_symSubgroupoid P₁ P₂ G₁ G₂ hG₁ hG₂ hunif)

/-- Case 1 sufficiency for symmetry groups on a preconnected manifold: `B = 0` gives uniformity
of `P₁.symSubgroupoid G₁ ⊓ P₂.symSubgroupoid G₂`. -/
theorem case1_discrete_uniform_of_eq_zero [PreconnectedSpace M] (P₁ P₂ : FrameField I M)
    (G₁ G₂ : Subgroup (E ≃L[ℝ] E)) (hB : nonUniformityTensor P₁ P₂ = 0) :
    IsTransitiveSubgroupoid (P₁.symSubgroupoid G₁ ⊓ P₂.symSubgroupoid G₂) := by
  intro x y
  obtain ⟨f, hf₁, hf₂⟩ := case1_uniform_of_eq_zero P₁ P₂ hB x y
  exact ⟨f, @FrameField.materialSubgroupoid_le_symSubgroupoid E _ _ H _ I M _ _ _ P₁ G₁
      ⟨OneJetObj.mk x, OneJetObj.mk y, f⟩ hf₁,
    @FrameField.materialSubgroupoid_le_symSubgroupoid E _ _ H _ I M _ _ _ P₂ G₂
      ⟨OneJetObj.mk x, OneJetObj.mk y, f⟩ hf₂⟩

/-- Case 1 for discrete symmetry groups on a preconnected manifold (`main.tex:173`): uniformity
holds iff `B = 0`. -/
theorem case1_discrete_uniform_iff_eq_zero [PreconnectedSpace M] (P₁ P₂ : FrameField I M)
    (G₁ G₂ : Subgroup (E ≃L[ℝ] E))
    (hG₁ : DiscreteTopology ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) '' (G₁ : Set (E ≃L[ℝ] E))))
    (hG₂ : DiscreteTopology ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) '' (G₂ : Set (E ≃L[ℝ] E)))) :
    IsTransitiveSubgroupoid (P₁.symSubgroupoid G₁ ⊓ P₂.symSubgroupoid G₂) ↔
      nonUniformityTensor P₁ P₂ = 0 :=
  ⟨case1_discrete_eq_zero_of_uniform P₁ P₂ G₁ G₂ hG₁ hG₂,
    case1_discrete_uniform_of_eq_zero P₁ P₂ G₁ G₂⟩

/-- Case 1 for discrete symmetry groups stated directly as equality of material connections
(`∇¹ = ∇²`, `main.tex:173`). -/
theorem case1_discrete_uniform_iff_covariantDerivative_eq [PreconnectedSpace M]
    (P₁ P₂ : FrameField I M) (G₁ G₂ : Subgroup (E ≃L[ℝ] E))
    (hG₁ : DiscreteTopology ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) '' (G₁ : Set (E ≃L[ℝ] E))))
    (hG₂ : DiscreteTopology ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) '' (G₂ : Set (E ≃L[ℝ] E)))) :
    IsTransitiveSubgroupoid (P₁.symSubgroupoid G₁ ⊓ P₂.symSubgroupoid G₂) ↔
      P₁.covariantDerivative = P₂.covariantDerivative :=
  (case1_discrete_uniform_iff_eq_zero P₁ P₂ G₁ G₂ hG₁ hG₂).trans
    (nonUniformityTensor_eq_zero_iff_eq P₁ P₂)

end Case1

section Cases2And3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Case 2 sufficiency (`main.tex:182`): `g₁ = g₂` gives uniformity of `P₁ ⊓ metric(P₂)`. -/
theorem case2_uniform_of_metric_eq (P₁ P₂ : FrameField I M) (hg : P₁.metric = P₂.metric) :
    IsTransitiveSubgroupoid (P₁.materialSubgroupoid ⊓ metricSubgroupoid P₂.metric) := by
  intro x y; refine ⟨OneJetObj.ofCLE (P₁.materialIso x y), by simp, ?_⟩
  rw [mem_metricSubgroupoid_arrows, OneJetObj.toCLE_ofCLE, ← hg]
  exact fun u v ↦ by simp

/-- Case 2 calibrated necessity: uniformity plus agreement at one point forces `g₁ = g₂`. -/
theorem case2_metric_eq_of_uniform_at (P₁ P₂ : FrameField I M)
    (hcal : ∃ x₀ : M, P₁.metric.inner x₀ = P₂.metric.inner x₀)
    (hunif : IsTransitiveSubgroupoid (P₁.materialSubgroupoid ⊓ metricSubgroupoid P₂.metric)) :
    P₁.metric = P₂.metric := by
  obtain ⟨x₀, hx₀⟩ := hcal; ext x u v; obtain ⟨g, hg₁, hg₂⟩ := hunif x₀ x
  rw [FrameField.mem_materialSubgroupoid_arrows] at hg₁
  rw [mem_metricSubgroupoid_arrows, hg₁] at hg₂
  have hu := hg₂ ((P₁ x₀) ((P₁ x).symm u)) ((P₁ x₀) ((P₁ x).symm v))
  simp only [FrameField.materialIso_apply, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.apply_symm_apply] at hu
  rw [hu, ← hx₀]; simp

/-- Uncalibrated Case 2 counterexample on `ℝ`. -/
theorem case2_uncalibrated_counterexample :
    ∃ (P₁ P₂ : FrameField 𝓘(ℝ, ℝ) ℝ),
      IsTransitiveSubgroupoid (P₁.materialSubgroupoid ⊓ metricSubgroupoid P₂.metric) ∧
        P₁.metric ≠ P₂.metric :=
  ⟨FrameField.stdModelFrame ℝ, scaleModelFrame 2 two_ne_zero,
    fun x y ↦ ⟨OneJetObj.ofCLE ((FrameField.stdModelFrame ℝ).materialIso x y),
      by simp, stdModelFrame_iso_mem_scale2 x y⟩, stdModelFrame_ne_scale2_metric⟩

/-- Case 3 sufficiency on a preconnected manifold (`main.tex:186`). -/
theorem case3_uniform_of_metric_eq_of_parallel [PreconnectedSpace M] (P₁ : FrameField I M)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (n : ∀ x : M, TangentSpace I x) (hg : P₁.metric = g)
    (hn_diff : MDiff (T% n)) (hn_par : ∀ x : M, P₁.covariantDerivative n x = 0) :
    IsTransitiveSubgroupoid (P₁.materialSubgroupoid ⊓ transverselyIsotropicSubgroupoid g n) := by
  have hconst : ∀ x y : M, P₁.materialIso x y (n x) = n y := by
    have hzero (x : M) : mfderiv I 𝓘(ℝ, E) (fun y ↦ (P₁ y).symm (n y)) x = 0 := by
      rw [← TauCeti.mvfderiv_eq_zero_iff]; ext v
      have h := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ (P₁ x).symm (L v))
        (hn_par x)
      rwa [FrameField.symm_covariantDerivative_apply, zero_apply, map_zero] at h
    have hmd : MDifferentiable I 𝓘(ℝ, E) (fun y ↦ (P₁ y).symm (n y)) :=
      fun y ↦ P₁.mdifferentiableAt_pullback (hn_diff y)
    intro x y; rw [FrameField.materialIso_apply, hmd.apply_eq_of_mfderiv_eq_zero hzero x y,
      ContinuousLinearEquiv.apply_symm_apply]
  intro x y; refine ⟨OneJetObj.ofCLE (P₁.materialIso x y), by simp, ?_⟩
  rw [mem_transverselyIsotropicSubgroupoid_arrows, OneJetObj.toCLE_ofCLE, ← hg]
  exact ⟨fun u v ↦ by simp, hconst x y⟩

/-- Case 3 calibrated necessity (`main.tex:186`): forces `g₁ = g` and `∇¹ n = 0`. -/
theorem case3_metric_eq_and_parallel_of_uniform_at (P₁ : FrameField I M)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (n : ∀ x : M, TangentSpace I x) (hcal : ∃ x₀ : M, P₁.metric.inner x₀ = g.inner x₀)
    (hunif : IsTransitiveSubgroupoid
      (P₁.materialSubgroupoid ⊓ transverselyIsotropicSubgroupoid g n)) :
    P₁.metric = g ∧ ∀ x : M, P₁.covariantDerivative n x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hcal; refine ⟨?_, fun x ↦ ?_⟩
  · ext x u v; obtain ⟨f, hf₁, hf₂⟩ := hunif x₀ x
    rw [FrameField.mem_materialSubgroupoid_arrows] at hf₁
    rw [mem_transverselyIsotropicSubgroupoid_arrows, hf₁] at hf₂
    have hu := hf₂.1 ((P₁ x₀) ((P₁ x).symm u)) ((P₁ x₀) ((P₁ x).symm v))
    simp only [FrameField.materialIso_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply] at hu
    rw [hu, ← hx₀]; simp
  · have hconst : (fun y : M ↦ (P₁ y).symm (n y)) = fun _ ↦ (P₁ x).symm (n x) := by
      ext y; obtain ⟨f, hf₁, hf₂⟩ := hunif x y
      rw [FrameField.mem_materialSubgroupoid_arrows] at hf₁
      rw [mem_transverselyIsotropicSubgroupoid_arrows, hf₁] at hf₂
      simpa [FrameField.materialIso_apply] using (congrArg (P₁ y).symm hf₂.2).symm
    ext v; rw [P₁.covariantDerivative_apply, hconst, mvfderiv_const]; simp

/-- Uncalibrated Case 3 counterexample on `ℝ`. -/
theorem case3_uncalibrated_counterexample :
    ∃ (P₁ P₂ : FrameField 𝓘(ℝ, ℝ) ℝ) (n : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x),
      IsTransitiveSubgroupoid
        (P₁.materialSubgroupoid ⊓ transverselyIsotropicSubgroupoid P₂.metric n) ∧
        P₁.metric ≠ P₂.metric := by
  let P₁ := FrameField.stdModelFrame ℝ
  let n : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x := fun x ↦ P₁ x (1 : ℝ)
  refine ⟨P₁, scaleModelFrame 2 two_ne_zero, n, fun x y ↦
    ⟨OneJetObj.ofCLE (P₁.materialIso x y), by simp, ?_⟩, stdModelFrame_ne_scale2_metric⟩
  rw [mem_transverselyIsotropicSubgroupoid_arrows, OneJetObj.toCLE_ofCLE]
  exact ⟨fun u v ↦ (mem_metricSubgroupoid_arrows _ _).mp (stdModelFrame_iso_mem_scale2 x y) u v,
    by simp [n]⟩

/-- Case 2 sufficiency for an arbitrary symmetry group `G₁` (`main.tex:182`): `g₁ = g₂` gives
uniformity of `P₁.symSubgroupoid G₁ ⊓ metricSubgroupoid P₂.metric`. -/
theorem case2_discrete_uniform_of_metric_eq (P₁ P₂ : FrameField I M)
    (G₁ : Subgroup (E ≃L[ℝ] E)) (hg : P₁.metric = P₂.metric) :
    IsTransitiveSubgroupoid (P₁.symSubgroupoid G₁ ⊓ metricSubgroupoid P₂.metric) := by
  intro x y
  obtain ⟨f, hf₁, hf₂⟩ := case2_uniform_of_metric_eq P₁ P₂ hg x y
  exact ⟨f, @FrameField.materialSubgroupoid_le_symSubgroupoid E _ _ H _ I M _ _ _ P₁ G₁
    ⟨OneJetObj.mk x, OneJetObj.mk y, f⟩ hf₁, hf₂⟩

omit [CompleteSpace E] in
private theorem metric_eq_of_metric_uniform_at
    (g₁ g₂ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcal : ∃ x₀ : M, g₁.inner x₀ = g₂.inner x₀)
    (hunif : IsTransitiveSubgroupoid (metricSubgroupoid g₁ ⊓ metricSubgroupoid g₂)) :
    g₁ = g₂ := by
  obtain ⟨x₀, hx₀⟩ := hcal; ext x u v; obtain ⟨f, hf₁, hf₂⟩ := hunif x₀ x
  rw [mem_metricSubgroupoid_arrows] at hf₁ hf₂
  have h1 := hf₁ ((OneJetObj.toCLE f).symm u) ((OneJetObj.toCLE f).symm v)
  have h2 := hf₂ ((OneJetObj.toCLE f).symm u) ((OneJetObj.toCLE f).symm v)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h1 h2; rw [h1, hx₀, ← h2]

/-- Case 2 calibrated necessity for an orthogonal symmetry group `G₁` (`main.tex:162, 182`):
uniformity plus calibration at one point forces `P₁.metric = P₂.metric`. -/
theorem case2_discrete_metric_eq_of_uniform_at (P₁ P₂ : FrameField I M)
    (G₁ : Subgroup (E ≃L[ℝ] E)) (hG₁ : ∀ g ∈ G₁, ∀ u v : E, ⟪g u, g v⟫_ℝ = ⟪u, v⟫_ℝ)
    (hcal : ∃ x₀ : M, P₁.metric.inner x₀ = P₂.metric.inner x₀)
    (hunif : IsTransitiveSubgroupoid (P₁.symSubgroupoid G₁ ⊓ metricSubgroupoid P₂.metric)) :
    P₁.metric = P₂.metric := by
  have hle := FrameField.symSubgroupoid_le_metricSubgroupoid P₁ G₁ hG₁
  exact metric_eq_of_metric_uniform_at P₁.metric P₂.metric hcal fun x y ↦
    let ⟨f, hf₁, hf₂⟩ := hunif x y
    ⟨f, @hle ⟨OneJetObj.mk x, OneJetObj.mk y, f⟩ hf₁, hf₂⟩

/-- Case 2 calibrated equivalence for an orthogonal symmetry group (`main.tex:182`). -/
theorem case2_discrete_uniform_iff_of_calibrated (P₁ P₂ : FrameField I M)
    (G₁ : Subgroup (E ≃L[ℝ] E)) (hG₁ : ∀ g ∈ G₁, ∀ u v : E, ⟪g u, g v⟫_ℝ = ⟪u, v⟫_ℝ)
    (hcal : ∃ x₀ : M, P₁.metric.inner x₀ = P₂.metric.inner x₀) :
    IsTransitiveSubgroupoid (P₁.symSubgroupoid G₁ ⊓ metricSubgroupoid P₂.metric) ↔
      P₁.metric = P₂.metric :=
  ⟨case2_discrete_metric_eq_of_uniform_at P₁ P₂ G₁ hG₁ hcal,
    case2_discrete_uniform_of_metric_eq P₁ P₂ G₁⟩

/-- Case 3 sufficiency on a preconnected manifold for an arbitrary symmetry group `G₁`
(`main.tex:186`). -/
theorem case3_discrete_uniform_of_metric_eq_of_parallel [PreconnectedSpace M]
    (P₁ : FrameField I M) (G₁ : Subgroup (E ≃L[ℝ] E))
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (n : ∀ x : M, TangentSpace I x) (hg : P₁.metric = g)
    (hn_diff : MDiff (T% n)) (hn_par : ∀ x : M, P₁.covariantDerivative n x = 0) :
    IsTransitiveSubgroupoid (P₁.symSubgroupoid G₁ ⊓ transverselyIsotropicSubgroupoid g n) := by
  intro x y
  obtain ⟨f, hf₁, hf₂⟩ := case3_uniform_of_metric_eq_of_parallel P₁ g n hg hn_diff hn_par x y
  exact ⟨f, @FrameField.materialSubgroupoid_le_symSubgroupoid E _ _ H _ I M _ _ _ P₁ G₁
    ⟨OneJetObj.mk x, OneJetObj.mk y, f⟩ hf₁, hf₂⟩

/-- Case 3 calibrated necessity for an orthogonal discrete symmetry group `G₁`
(`main.tex:162, 186`): forces `P₁.metric = g` and `∇¹ n = 0` without connectedness. -/
theorem case3_discrete_metric_eq_and_parallel_of_uniform_at [FiniteDimensional ℝ E]
    (P₁ : FrameField I M) (G₁ : Subgroup (E ≃L[ℝ] E))
    (hG₁_orth : ∀ g ∈ G₁, ∀ u v : E, ⟪g u, g v⟫_ℝ = ⟪u, v⟫_ℝ)
    (hG₁_disc : DiscreteTopology ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) ''
      (G₁ : Set (E ≃L[ℝ] E))))
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (n : ∀ x : M, TangentSpace I x) (hn_diff : MDiff (T% n))
    (hcal : ∃ x₀ : M, P₁.metric.inner x₀ = g.inner x₀)
    (hunif : IsTransitiveSubgroupoid
      (P₁.symSubgroupoid G₁ ⊓ transverselyIsotropicSubgroupoid g n)) :
    P₁.metric = g ∧ ∀ x : M, P₁.covariantDerivative n x = 0 := by
  have hle := FrameField.symSubgroupoid_le_metricSubgroupoid P₁ G₁ hG₁_orth
  have hmet : P₁.metric = g := metric_eq_of_metric_uniform_at P₁.metric g hcal fun x y ↦
    let ⟨f, hf₁, hf₂⟩ := hunif x y
    ⟨f, @hle ⟨OneJetObj.mk x, OneJetObj.mk y, f⟩ hf₁,
      (mem_metricSubgroupoid_arrows g f).mpr
        ((mem_transverselyIsotropicSubgroupoid_arrows g n f).mp hf₂).1⟩
  refine ⟨hmet, fun x ↦ ?_⟩
  have := countable_of_discreteTopology_cle G₁ hG₁_disc
  obtain ⟨x₀, _⟩ := hcal
  let η : M → E := fun y ↦ (P₁ y).symm (n y)
  have hη_cont : Continuous η := MDifferentiable.continuous (I := I) (I' := 𝓘(ℝ, E))
    fun y ↦ P₁.mdifferentiableAt_pullback (hn_diff y)
  have hη_sub : Set.range η ⊆ Set.range (fun g₁ : G₁ ↦ g₁.1 (η x₀)) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨f, hf₁, hf₂⟩ := hunif x₀ y
    obtain ⟨g₁, hg₁, hfg₁⟩ := (FrameField.mem_symSubgroupoid_arrows P₁ G₁ f).mp hf₁
    have hny := ((mem_transverselyIsotropicSubgroupoid_arrows g n f).mp hf₂).2
    refine ⟨⟨g₁, hg₁⟩, ?_⟩
    have hpull := congrArg (P₁ y).symm hny
    rw [hfg₁] at hpull
    simpa [η] using hpull
  have hη_loc : IsLocallyConstant η := isLocallyConstant_of_continuous_of_countable_range (I := I)
    hη_cont ((Set.countable_range _).mono hη_sub)
  ext v
  rw [P₁.covariantDerivative_apply,
    Filter.EventuallyEq.mvfderiv_eq ((IsLocallyConstant.iff_eventually_eq _).mp hη_loc x),
    mvfderiv_const]; simp

/-- Case 3 calibrated equivalence for an orthogonal discrete symmetry group (`main.tex:186`). -/
theorem case3_discrete_uniform_iff_of_calibrated [FiniteDimensional ℝ E] [PreconnectedSpace M]
    (P₁ : FrameField I M) (G₁ : Subgroup (E ≃L[ℝ] E))
    (hG₁_orth : ∀ g ∈ G₁, ∀ u v : E, ⟪g u, g v⟫_ℝ = ⟪u, v⟫_ℝ)
    (hG₁_disc : DiscreteTopology ((fun g : E ≃L[ℝ] E ↦ (g : E →L[ℝ] E)) ''
      (G₁ : Set (E ≃L[ℝ] E))))
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (n : ∀ x : M, TangentSpace I x) (hn_diff : MDiff (T% n))
    (hcal : ∃ x₀ : M, P₁.metric.inner x₀ = g.inner x₀) :
    IsTransitiveSubgroupoid (P₁.symSubgroupoid G₁ ⊓ transverselyIsotropicSubgroupoid g n) ↔
      P₁.metric = g ∧ ∀ x : M, P₁.covariantDerivative n x = 0 :=
  ⟨case3_discrete_metric_eq_and_parallel_of_uniform_at P₁ G₁ hG₁_orth hG₁_disc g n hn_diff hcal,
    fun ⟨hg, hpar⟩ ↦ case3_discrete_uniform_of_metric_eq_of_parallel P₁ G₁ g n hg hn_diff hpar⟩

/-- Non-vacuity witness for discrete Cases 2–3 on `EuclideanSpace ℝ (Fin 3)` with nontrivial
discrete orthogonal point group `G₁ = {±I}` and parallel axis `n = e₀`. -/
theorem case2_case3_discrete_negId_witness :
    let E₃ := EuclideanSpace ℝ (Fin 3)
    let P₁ := FrameField.stdModelFrame E₃
    let n : ∀ x : E₃, TangentSpace 𝓘(ℝ, E₃) x := fun x ↦ P₁ x (EuclideanSpace.basisFun (Fin 3) ℝ 0)
    ∃ (G₁ : Subgroup (E₃ ≃L[ℝ] E₃)) (g₁ : E₃ ≃L[ℝ] E₃),
      g₁ ∈ G₁ ∧ g₁ ≠ 1 ∧
        (∀ g ∈ G₁, ∀ u v : E₃, ⟪g u, g v⟫_ℝ = ⟪u, v⟫_ℝ) ∧
        DiscreteTopology ((fun g : E₃ ≃L[ℝ] E₃ ↦ (g : E₃ →L[ℝ] E₃)) ''
          (G₁ : Set (E₃ ≃L[ℝ] E₃))) ∧
        IsTransitiveSubgroupoid (P₁.symSubgroupoid G₁ ⊓ metricSubgroupoid P₁.metric) ∧
        IsTransitiveSubgroupoid
          (P₁.symSubgroupoid G₁ ⊓ transverselyIsotropicSubgroupoid P₁.metric n) ∧
        (∀ x : E₃, P₁.covariantDerivative n x = 0) := by
  intro E₃ P₁ n
  let negId : E₃ ≃L[ℝ] E₃ := ContinuousLinearEquiv.smulLeft (-1 : ℝˣ)
  have hnegId_sq (v : E₃) : negId (negId v) = v := by
    change (-1 : ℝ) • ((-1 : ℝ) • v) = v; simp
  let G₁ : Subgroup (E₃ ≃L[ℝ] E₃) :=
    { carrier := {1, negId}
      one_mem' := by simp
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl)
        · simp
        · simp
        · simp
        · left; exact DFunLike.ext _ _ fun v ↦ hnegId_sq v
      inv_mem' := by
        rintro a (rfl | rfl)
        · simp
        · right; exact DFunLike.ext _ _ fun v ↦ negId.symm_apply_eq.mpr (hnegId_sq v).symm }
  have hmem : negId ∈ G₁ := Or.inr rfl
  have hne : negId ≠ 1 := by
    intro h
    have h0 := congrArg (fun L : E₃ ≃L[ℝ] E₃ ↦ (L (EuclideanSpace.basisFun (Fin 3) ℝ 0)) 0) h
    have hone : ((1 : E₃ ≃L[ℝ] E₃) (EuclideanSpace.basisFun (Fin 3) ℝ 0)) 0 = 1 := by
      change (EuclideanSpace.basisFun (Fin 3) ℝ 0) 0 = 1
      simp [EuclideanSpace.basisFun_apply]
    have hneg : (negId (EuclideanSpace.basisFun (Fin 3) ℝ 0)) 0 = -1 := by
      change ((-1 : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ 0)) 0 = -1
      rw [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]; norm_num
    rw [hneg, hone] at h0; norm_num at h0
  have horth : ∀ g ∈ G₁, ∀ u v : E₃, ⟪g u, g v⟫_ℝ = ⟪u, v⟫_ℝ := by
    rintro g (rfl | rfl) u v
    · rfl
    · simp [negId, ContinuousLinearEquiv.smulLeft]
  have hfinG : (G₁ : Set (E₃ ≃L[ℝ] E₃)).Finite := (Set.finite_singleton negId).insert 1
  have hfin := hfinG.image (fun g : E₃ ≃L[ℝ] E₃ ↦ (g : E₃ →L[ℝ] E₃))
  have : Finite ((fun g : E₃ ≃L[ℝ] E₃ ↦ (g : E₃ →L[ℝ] E₃)) '' (G₁ : Set (E₃ ≃L[ℝ] E₃))) :=
    hfin.to_subtype
  have hdisc : DiscreteTopology
      ((fun g : E₃ ≃L[ℝ] E₃ ↦ (g : E₃ →L[ℝ] E₃)) '' (G₁ : Set (E₃ ≃L[ℝ] E₃))) := inferInstance
  have hpar : ∀ x : E₃, P₁.covariantDerivative n x = 0 := fun x ↦
    P₁.covariantDerivative_pushforward_const (EuclideanSpace.basisFun (Fin 3) ℝ 0) x
  have hc2 := case2_discrete_uniform_of_metric_eq P₁ P₁ G₁ rfl
  have hc3 := case3_discrete_uniform_of_metric_eq_of_parallel P₁ G₁ P₁.metric n rfl
    ((P₁.contMDiff_pushforward (le_refl ∞) contMDiff_const).mdifferentiable (by simp)) hpar
  have hc3_chk := (case3_discrete_uniform_iff_of_calibrated P₁ G₁ horth hdisc P₁.metric n
    ((P₁.contMDiff_pushforward (le_refl ∞) contMDiff_const).mdifferentiable (by simp))
    ⟨0, rfl⟩).mp hc3
  exact ⟨G₁, negId, hmem, hne, horth, hdisc, hc2, hc3, hc3_chk.2⟩

end Cases2And3

section MetricVecHelper

private def MetricVec
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (_g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) : Type _ := TangentSpace I x

namespace MetricVec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {x : M}

private def mk (v : TangentSpace I x) : MetricVec g x := v
private def toVec (a : MetricVec g x) : TangentSpace I x := a

private scoped instance instAddCommGroup : AddCommGroup (MetricVec g x) :=
  inferInstanceAs (AddCommGroup (TangentSpace I x))
private scoped instance instModule : Module ℝ (MetricVec g x) :=
  inferInstanceAs (Module ℝ (TangentSpace I x))

@[simp] private theorem toVec_add (a b : MetricVec g x) : (a + b).toVec = a.toVec + b.toVec := rfl
@[simp] private theorem toVec_smul (r : ℝ) (a : MetricVec g x) :
    (r • a).toVec = r • a.toVec := rfl

variable (g x)

@[instance_reducible]
private def core : InnerProductSpace.Core ℝ (MetricVec g x) where
  inner a b := g.inner x a.toVec b.toVec
  conj_inner_symm a b := by simp [g.symm]
  re_inner_nonneg a := by
    rcases eq_or_ne a.toVec 0 with h | h <;> [simp [h]; exact (g.pos x a.toVec h).le]
  definite a ha := by by_contra hne; exact (g.pos x a.toVec (fun h ↦ hne h)).ne' ha
  add_left a b c := by change g.inner x (a.toVec + b.toVec) c.toVec = _; simp
  smul_left a b r := by
    change g.inner x (r • a.toVec) b.toVec = r * g.inner x a.toVec b.toVec; simp

private scoped instance instNormedAddCommGroup : NormedAddCommGroup (MetricVec g x) :=
  (core g x).toNormedAddCommGroup

private scoped instance instInnerProductSpace : InnerProductSpace ℝ (MetricVec g x) :=
  let _ : NormedSpace ℝ (MetricVec g x) :=
    { norm_smul_le := fun r a ↦ ((core g x).toNormedSpaceCore.norm_smul r a).le }
  { (core g x).toCore with
    norm_sq_eq_re_inner := fun a ↦ by
      change (√(g.inner x a.toVec a.toVec)) ^ 2 = g.inner x a.toVec a.toVec
      exact Real.sq_sqrt ((core g x).re_inner_nonneg a) }

private def equiv : TangentSpace I x ≃ₗ[ℝ] MetricVec g x where
  toFun := mk; invFun := toVec; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

private scoped instance instFiniteDimensional [FiniteDimensional ℝ E] :
    FiniteDimensional ℝ (MetricVec g x) := (equiv g x).finiteDimensional

end MetricVec

end MetricVecHelper

section Cases4And5AndLowerBounds

open scoped MetricVec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem orthonormal_domRestrict_extend
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {m k : ℕ} (hk : k ≤ m) {u : Fin k → W} (hu : Orthonormal ℝ u) :
    Orthonormal ℝ ((Set.range (Fin.castLE hk)).domRestrict
      (fun j : Fin m ↦ if h : j.1 < k then u ⟨j.1, h⟩ else 0)) := by
  rw [orthonormal_iff_ite]; rintro ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨b, rfl⟩⟩
  simp only [Set.domRestrict_apply, Fin.val_castLE, Fin.isLt, ↓reduceDIte, Fin.eta]
  simpa [Subtype.ext_iff, Fin.ext_iff] using orthonormal_iff_ite.mp hu a b

private theorem exists_isometry_of_orthonormal
    {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [FiniteDimensional ℝ W₂]
    (hdim : finrank ℝ W₁ = finrank ℝ W₂) {k : ℕ} (hk : k ≤ finrank ℝ W₁)
    {u₁ : Fin k → W₁} {u₂ : Fin k → W₂}
    (hu₁ : Orthonormal ℝ u₁) (hu₂ : Orthonormal ℝ u₂) :
    ∃ Φ : W₁ ≃ₗᵢ[ℝ] W₂, ∀ i, Φ (u₁ i) = u₂ i := by
  classical
  obtain ⟨b₁, hb₁⟩ := (orthonormal_domRestrict_extend hk
    hu₁).exists_orthonormalBasis_extension_of_card_eq (Fintype.card_fin _).symm
  obtain ⟨b₂, hb₂⟩ := (orthonormal_domRestrict_extend hk
    hu₂).exists_orthonormalBasis_extension_of_card_eq
      (hdim.symm.trans (Fintype.card_fin _).symm)
  refine ⟨b₁.equiv b₂ (Equiv.refl _), fun i ↦ ?_⟩
  have h1 : b₁ (Fin.castLE hk i) = u₁ i := by simpa using hb₁ (Fin.castLE hk i) ⟨i, rfl⟩
  have h2 : b₂ (Fin.castLE hk i) = u₂ i := by simpa using hb₂ (Fin.castLE hk i) ⟨i, rfl⟩
  rw [← h1, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, h2]

private theorem norm_sub_smul_sq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {u v : W} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖v - ⟪u, v⟫_ℝ • u‖ ^ 2 = 1 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, hv, mul_one, inner_smul_right,
    real_inner_comm u v, sq_abs]; ring

private theorem exists_linearIsometryEquiv_map_pair
    {W₁ W₂ : Type*} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [FiniteDimensional ℝ W₂]
    (hdim : finrank ℝ W₁ = finrank ℝ W₂) {u₁ v₁ : W₁} {u₂ v₂ : W₂}
    (hu₁ : ‖u₁‖ = 1) (hv₁ : ‖v₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hv₂ : ‖v₂‖ = 1)
    (hinn : ⟪u₁, v₁⟫_ℝ = ⟪u₂, v₂⟫_ℝ) :
    ∃ Φ : W₁ ≃ₗᵢ[ℝ] W₂, Φ u₁ = u₂ ∧ Φ v₁ = v₂ := by
  set c := ⟪u₁, v₁⟫_ℝ
  have hn1 : ‖v₁ - c • u₁‖ ^ 2 = 1 - c ^ 2 := norm_sub_smul_sq hu₁ hv₁
  have hn2 : ‖v₂ - c • u₂‖ ^ 2 = 1 - c ^ 2 := by simpa [c, hinn] using norm_sub_smul_sq hu₂ hv₂
  by_cases hcol : 1 - c ^ 2 = 0
  · have hpos : 1 ≤ finrank ℝ W₁ :=
      Module.finrank_pos_iff.mpr ⟨⟨u₁, 0, by simp [← norm_ne_zero_iff, hu₁]⟩⟩
    obtain ⟨Φ, hΦ⟩ := exists_isometry_of_orthonormal hdim hpos (u₁ := ![u₁]) (u₂ := ![u₂])
      (orthonormal_iff_ite.mpr fun i j ↦ by fin_cases i; fin_cases j; simp [hu₁])
      (orthonormal_iff_ite.mpr fun i j ↦ by fin_cases i; fin_cases j; simp [hu₂])
    have hu : Φ u₁ = u₂ := by simpa using hΦ 0
    have hv1 : v₁ = c • u₁ := sub_eq_zero.mp <| norm_eq_zero.mp <| by
      nlinarith [norm_nonneg (v₁ - c • u₁)]
    have hv2 : v₂ = c • u₂ := sub_eq_zero.mp <| norm_eq_zero.mp <| by
      nlinarith [norm_nonneg (v₂ - c • u₂)]
    exact ⟨Φ, hu, by rw [hv1, hv2, map_smul, hu]⟩
  · have hd_pos : 0 < √(1 - c ^ 2) := Real.sqrt_pos.mpr <|
      lt_of_le_of_ne (by nlinarith [norm_nonneg (v₁ - c • u₁)]) (Ne.symm hcol)
    set d := √(1 - c ^ 2)
    let w₁ := d⁻¹ • (v₁ - c • u₁); let w₂ := d⁻¹ • (v₂ - c • u₂)
    have hwn1 : ‖w₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
        ← Real.sqrt_sq (norm_nonneg _), hn1, inv_mul_cancel₀ hd_pos.ne']
    have hwn2 : ‖w₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
        ← Real.sqrt_sq (norm_nonneg _), hn2, inv_mul_cancel₀ hd_pos.ne']
    have ho₁ : Orthonormal ℝ ![u₁, w₁] := orthonormal_iff_ite.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [w₁, hu₁, hwn1, inner_smul_right, inner_sub_right, real_inner_comm, c]
    have ho₂ : Orthonormal ℝ ![u₂, w₂] := orthonormal_iff_ite.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j
      · simp [hu₂]
      · simp [w₂, hu₂, inner_smul_right, inner_sub_right, hinn, c]
      · rw [real_inner_comm]; simp [w₂, hu₂, inner_smul_right, inner_sub_right, hinn, c]
      · simp [hwn2]
    obtain ⟨Φ, hΦ⟩ := exists_isometry_of_orthonormal hdim
      (by simpa using ho₁.linearIndependent.fintype_card_le_finrank) ho₁ ho₂
    have hu : Φ u₁ = u₂ := by simpa using hΦ 0
    have hw : Φ w₁ = w₂ := by simpa using hΦ 1
    refine ⟨Φ, hu, ?_⟩
    rw [show v₁ = c • u₁ + d • w₁ by simp [w₁, smul_smul, mul_inv_cancel₀ hd_pos.ne'],
      show v₂ = c • u₂ + d • w₂ by simp [w₂, smul_smul, mul_inv_cancel₀ hd_pos.ne'],
      map_add, map_smul, map_smul, hu, hw]

/-- Case 4 sufficiency (`main.tex:191`): coincidence of metrics implies transitivity. -/
theorem case4_uniform_of_metric_eq [FiniteDimensional ℝ E]
    (g₁ g₂ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : g₁ = g₂) :
    IsTransitiveSubgroupoid (metricSubgroupoid g₁ ⊓ metricSubgroupoid g₂) := by
  subst hg; intro x y
  let ex := MetricVec.equiv g₁ x; let ey := MetricVec.equiv g₁ y
  have hdim (z : M) : finrank ℝ (MetricVec g₁ z) = finrank ℝ E := by
    rw [← (MetricVec.equiv g₁ z).finrank_eq, TauCeti.finrank_tangentSpace]
  let Φ := ((stdOrthonormalBasis ℝ (MetricVec g₁ x)).reindex (finCongr (hdim x))).equiv
    ((stdOrthonormalBasis ℝ (MetricVec g₁ y)).reindex (finCongr (hdim y))) (Equiv.refl _)
  refine ⟨OneJetObj.ofCLE ((ex.trans Φ.toLinearEquiv).trans ey.symm).toContinuousLinearEquiv,
    ?_, ?_⟩
  all_goals rw [mem_metricSubgroupoid_arrows, OneJetObj.toCLE_ofCLE]; exact fun u v ↦
    Φ.inner_map_map (ex u) (ex v)

/-- Case 4 calibrated necessity (`main.tex:191`): agreement at one point forces `g₁ = g₂`. -/
theorem case4_metric_eq_of_uniform_at
    (g₁ g₂ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hcal : ∃ x₀ : M, g₁.inner x₀ = g₂.inner x₀)
    (hunif : IsTransitiveSubgroupoid (metricSubgroupoid g₁ ⊓ metricSubgroupoid g₂)) :
    g₁ = g₂ := by
  obtain ⟨x₀, hx₀⟩ := hcal; ext x u v; obtain ⟨f, hf₁, hf₂⟩ := hunif x₀ x
  rw [mem_metricSubgroupoid_arrows] at hf₁ hf₂
  have h1 := hf₁ ((OneJetObj.toCLE f).symm u) ((OneJetObj.toCLE f).symm v)
  have h2 := hf₂ ((OneJetObj.toCLE f).symm u) ((OneJetObj.toCLE f).symm v)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at h1 h2; rw [h1, hx₀, ← h2]

/-- Uncalibrated Case 4 counterexample on `ℝ`. -/
theorem case4_uncalibrated_counterexample :
    ∃ (P₁ P₂ : FrameField 𝓘(ℝ, ℝ) ℝ),
      IsTransitiveSubgroupoid (metricSubgroupoid P₁.metric ⊓ metricSubgroupoid P₂.metric) ∧
        P₁.metric ≠ P₂.metric := by
  let P₁ := FrameField.stdModelFrame ℝ
  refine ⟨P₁, scaleModelFrame 2 two_ne_zero, fun x y ↦ ⟨OneJetObj.ofCLE (P₁.materialIso x y),
    ?_, stdModelFrame_iso_mem_scale2 x y⟩, stdModelFrame_ne_scale2_metric⟩
  rw [mem_metricSubgroupoid_arrows, OneJetObj.toCLE_ofCLE]; intro u v; simp

/-- Sharp calibrated Case 5 characterization (`main.tex:196`): for common metric `g` and unit
axes `n₁, n₂`, uniformity holds iff `g.inner x (n₁ x) (n₂ x)` is constant on `M`. -/
theorem case5_uniform_iff_inner_const [FiniteDimensional ℝ E]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (n₁ n₂ : ∀ x : M, TangentSpace I x)
    (hn₁ : ∀ x : M, g.inner x (n₁ x) (n₁ x) = 1)
    (hn₂ : ∀ x : M, g.inner x (n₂ x) (n₂ x) = 1) :
    IsTransitiveSubgroupoid
        (transverselyIsotropicSubgroupoid g n₁ ⊓ transverselyIsotropicSubgroupoid g n₂) ↔
      ∀ x y : M, g.inner x (n₁ x) (n₂ x) = g.inner y (n₁ y) (n₂ y) := by
  refine ⟨fun hunif x y ↦ ?_, fun hinn x y ↦ ?_⟩
  · obtain ⟨f, hf₁, hf₂⟩ := hunif x y
    rw [mem_transverselyIsotropicSubgroupoid_arrows] at hf₁ hf₂
    rw [← hf₁.2, ← hf₂.2, hf₁.1 (n₁ x) (n₂ x)]
  · let ex := MetricVec.equiv g x; let ey := MetricVec.equiv g y
    have hdim : finrank ℝ (MetricVec g x) = finrank ℝ (MetricVec g y) := by
      rw [← ex.finrank_eq, ← ey.finrank_eq, TauCeti.finrank_tangentSpace,
        TauCeti.finrank_tangentSpace]
    have hnrm {z : M} {v : TangentSpace I z} (hv : g.inner z v v = 1) :
        ‖MetricVec.mk (g := g) v‖ = 1 := by
      rw [norm_eq_sqrt_real_inner]; change √(g.inner z v v) = 1; rw [hv, Real.sqrt_one]
    obtain ⟨Φ, hΦ₁, hΦ₂⟩ := exists_linearIsometryEquiv_map_pair hdim
      (hnrm (hn₁ x)) (hnrm (hn₂ x)) (hnrm (hn₁ y)) (hnrm (hn₂ y)) (hinn x y)
    refine ⟨OneJetObj.ofCLE ((ex.trans Φ.toLinearEquiv).trans ey.symm).toContinuousLinearEquiv,
      ?_, ?_⟩
    all_goals rw [mem_transverselyIsotropicSubgroupoid_arrows, OneJetObj.toCLE_ofCLE]
    · exact ⟨fun u v ↦ Φ.inner_map_map (ex u) (ex v), congrArg MetricVec.toVec hΦ₁⟩
    · exact ⟨fun u v ↦ Φ.inner_map_map (ex u) (ex v), congrArg MetricVec.toVec hΦ₂⟩

/-- Full two-metric calibrated Case 5 characterization (`main.tex:196`): for two Riemannian
metrics `g₁, g₂` calibrated at some reference point `x₀`, unit axes `n₁` (w.r.t. `g₁`) and `n₂`
(w.r.t. `g₂`) yield uniformity of the composite iff `g₁ = g₂` and `g₁.inner x (n₁ x) (n₂ x)` is
constant across `M`. -/
theorem case5_uniform_iff_inner_const_of_calibrated [FiniteDimensional ℝ E]
    (g₁ g₂ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (n₁ n₂ : ∀ x : M, TangentSpace I x)
    (hn₁ : ∀ x : M, g₁.inner x (n₁ x) (n₁ x) = 1)
    (hn₂ : ∀ x : M, g₂.inner x (n₂ x) (n₂ x) = 1)
    (hcal : ∃ x₀ : M, g₁.inner x₀ = g₂.inner x₀) :
    IsTransitiveSubgroupoid
        (transverselyIsotropicSubgroupoid g₁ n₁ ⊓ transverselyIsotropicSubgroupoid g₂ n₂) ↔
      g₁ = g₂ ∧ ∀ x y : M, g₁.inner x (n₁ x) (n₂ x) = g₁.inner y (n₁ y) (n₂ y) := by
  constructor
  · intro hunif
    have hg : g₁ = g₂ := case4_metric_eq_of_uniform_at g₁ g₂ hcal fun x y ↦
      let ⟨f, hf₁, hf₂⟩ := hunif x y
      ⟨f, (mem_metricSubgroupoid_arrows g₁ f).mpr
          ((mem_transverselyIsotropicSubgroupoid_arrows g₁ n₁ f).mp hf₁).1,
        (mem_metricSubgroupoid_arrows g₂ f).mpr
          ((mem_transverselyIsotropicSubgroupoid_arrows g₂ n₂ f).mp hf₂).1⟩
    subst hg
    exact ⟨rfl, (case5_uniform_iff_inner_const g₁ n₁ n₂ hn₁ hn₂).mp hunif⟩
  · rintro ⟨rfl, hconst⟩
    exact (case5_uniform_iff_inner_const g₁ n₁ n₂ hn₁ hn₂).mpr hconst

/-- Uncalibrated Case 5 counterexample on `ℝ`: both axes are unit vectors in their respective
metrics and the composite is transitive, yet `g₁ ≠ g₂`. -/
theorem case5_uncalibrated_counterexample :
    ∃ (P₁ P₂ : FrameField 𝓘(ℝ, ℝ) ℝ) (n₁ n₂ : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x),
      (∀ x : ℝ, P₁.metric.inner x (n₁ x) (n₁ x) = 1) ∧
      (∀ x : ℝ, P₂.metric.inner x (n₂ x) (n₂ x) = 1) ∧
      IsTransitiveSubgroupoid
        (transverselyIsotropicSubgroupoid P₁.metric n₁ ⊓
          transverselyIsotropicSubgroupoid P₂.metric n₂) ∧
      P₁.metric ≠ P₂.metric := by
  let P₁ := FrameField.stdModelFrame ℝ
  let P₂ := scaleModelFrame 2 two_ne_zero
  let n₁ : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x := fun x ↦ P₁ x (1 : ℝ)
  let n₂ : ∀ x : ℝ, TangentSpace 𝓘(ℝ, ℝ) x := fun x ↦ P₂ x (1 : ℝ)
  refine ⟨P₁, P₂, n₁, n₂, fun x ↦ by simp [n₁], fun x ↦ by simp [n₂], fun x y ↦ ?_,
    stdModelFrame_ne_scale2_metric⟩
  refine ⟨OneJetObj.ofCLE (P₁.materialIso x y), ?_, ?_⟩
  · rw [mem_transverselyIsotropicSubgroupoid_arrows, OneJetObj.toCLE_ofCLE]
    exact ⟨fun u v ↦ by simp, by simp [n₁]⟩
  · rw [mem_transverselyIsotropicSubgroupoid_arrows, OneJetObj.toCLE_ofCLE]
    refine ⟨fun u v ↦ (mem_metricSubgroupoid_arrows _ _).mp (stdModelFrame_iso_mem_scale2 x y) u v,
      ?_⟩
    have hn₂_eq (z : ℝ) : n₂ z = P₁ z (2 : ℝ) := by
      dsimp only [n₂, P₂, scaleModelFrame, P₁]
      rw [FrameField.ofModelSpace_apply, FrameField.stdModelFrame_apply]
      exact congrArg (NormedSpace.fromTangentSpace z).symm (mul_one (2 : ℝ))
    rw [hn₂_eq x, hn₂_eq y]; simp

/-- Counterexample to literal Equation (198) (`main.tex:198`): on `ℝ³` with `P₁ = id`, `P₂` a
constant `90°` rotation, and constant orthogonal axes `n₁ = e₀`, `n₂ = e₁`, the composite is
homogeneous with `g₁ = g₂` yet literal Equation (198) gives `1 ≠ 0`. -/
theorem eq198_counterexample :
    let E₃ := EuclideanSpace ℝ (Fin 3)
    ∃ (P₁ P₂ : FrameField 𝓘(ℝ, E₃) E₃) (n₁ n₂ : ∀ x : E₃, TangentSpace 𝓘(ℝ, E₃) x),
      P₁.metric = P₂.metric ∧
        IsTransitiveSubgroupoid
          (transverselyIsotropicSubgroupoid P₁.metric n₁ ⊓
            transverselyIsotropicSubgroupoid P₂.metric n₂) ∧
        ∀ x : E₃,
          P₁.metric.inner x (n₁ x) (P₁ x ((P₂ x).symm (n₂ x))) ≠
            P₁.metric.inner x (n₁ x) (n₂ x) := by
  intro E₃; let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hbi : ∀ i j : Fin 3, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  let v : Fin 3 → E₃ := ![b 1, -b 0, b 2]
  have hv_on : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [v, hbi]
  have hv_sp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rw [← b.toBasis.span_eq, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    simp only [OrthonormalBasis.coe_toBasis]; fin_cases i
    · change b 0 ∈ _; rw [show b 0 = -v 1 by simp [v]]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
  let rot : E₃ ≃ₗᵢ[ℝ] E₃ := b.equiv (OrthonormalBasis.mk hv_on hv_sp) (Equiv.refl _)
  let P₁ := FrameField.stdModelFrame E₃
  let P₂ := FrameField.ofModelSpace (fun _ ↦ rot.toContinuousLinearEquiv) contDiff_const
  let n₁ : ∀ x : E₃, TangentSpace 𝓘(ℝ, E₃) x := fun x ↦ P₁ x (b 0)
  let n₂ : ∀ x : E₃, TangentSpace 𝓘(ℝ, E₃) x := fun x ↦ P₂ x (b 0)
  have hg : P₁.metric = P₂.metric := by
    rw [FrameField.metric_eq_iff_norm]; intro x u; rw [FrameField.stdModelFrame_symm_apply]
    simpa [P₂, FrameField.ofModelSpace_symm_apply] using (rot.symm.norm_map u).symm
  have hmet (x y : E₃) (u v : TangentSpace 𝓘(ℝ, E₃) x) :
      P₁.metric.inner y (P₁.materialIso x y u) (P₁.materialIso x y v) =
        P₁.metric.inner x u v := by simp
  refine ⟨P₁, P₂, n₁, n₂, hg, fun x y ↦ ⟨OneJetObj.ofCLE (P₁.materialIso x y), ?_, ?_⟩,
    fun x ↦ ?_⟩
  · rw [mem_transverselyIsotropicSubgroupoid_arrows, OneJetObj.toCLE_ofCLE]
    exact ⟨hmet x y, by simp [n₁]⟩
  · rw [mem_transverselyIsotropicSubgroupoid_arrows, OneJetObj.toCLE_ofCLE, ← hg]
    have hnx (z : E₃) : (P₁ z).symm (n₂ z) = rot (b 0) := by
      dsimp only [P₁, n₂, P₂]
      rw [FrameField.stdModelFrame_symm_apply]; exact FrameField.ofModelSpace_apply _ _ z (b 0)
    refine ⟨hmet x y, (P₁ y).symm.injective ?_⟩
    rw [FrameField.materialIso_apply, ContinuousLinearEquiv.symm_apply_apply, hnx x, hnx y]
  · have hn₂_eq : (P₁ x).symm (n₂ x) = b 1 := by
      dsimp only [P₁, n₂, P₂]
      rw [FrameField.stdModelFrame_symm_apply, FrameField.ofModelSpace_apply]
      dsimp [rot, v]; simp
    have hlhs : P₁.metric.inner x (n₁ x) (P₁ x ((P₂ x).symm (n₂ x))) = 1 := by simp [n₁, n₂]
    have hrhs : P₁.metric.inner x (n₁ x) (n₂ x) = 0 := by
      rw [FrameField.metric_inner_apply, show (P₁ x).symm (n₁ x) = b 0 by simp [n₁], hn₂_eq, hbi]
      norm_num
    rw [hlhs, hrhs]; norm_num

/-- Counterexample in any nontrivial dimension to `main.tex:204`: `-id` always preserves both
`g₁` and `g₂`, so the vertex symmetry group of two isotropic components is never trivial. -/
theorem vertexSubgroup_metric_inter_nontrivial [Nontrivial E]
    (g₁ g₂ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    let hx := (metricSubgroupoid g₁ ⊓ metricSubgroupoid g₂).mem_objs_of_src
      ⟨(metricSubgroupoid_isWide g₁).id_mem (OneJetObj.mk x),
        (metricSubgroupoid_isWide g₂).id_mem (OneJetObj.mk x)⟩
    let negId : OneJetObj.mk x ⟶ OneJetObj.mk x :=
      OneJetObj.ofCLE (ContinuousLinearEquiv.smulLeft (-1 : ℝˣ))
    negId ∈ (metricSubgroupoid g₁ ⊓ metricSubgroupoid g₂).vertexSubgroup hx ∧
      negId ≠ 𝟙 (OneJetObj.mk x) := by
  refine ⟨⟨?_, ?_⟩, fun h ↦ ?_⟩
  all_goals try
    rw [mem_metricSubgroupoid_arrows, OneJetObj.toCLE_ofCLE]
    intro u v; simp [ContinuousLinearEquiv.smulLeft]
  have : Nontrivial (TangentSpace I x) := ‹Nontrivial E›
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  have h0 : (-1 : ℝ) • v = v := by
    simpa [ContinuousLinearEquiv.smulLeft] using
      congrArg (fun f : OneJetObj.mk x ⟶ OneJetObj.mk x ↦ OneJetObj.toCLE f v) h
  rw [neg_one_smul] at h0
  have h2 : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rw 2 [← h0]; exact add_neg_cancel v
  exact hv ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

private theorem exists_simultaneous_metric_diagonal_signs [FiniteDimensional ℝ E]
    (hdim : finrank ℝ E = 3)
    (g₁ g₂ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    ∃ f : (Fin 3 → Bool) → (TangentSpace I x ≃L[ℝ] TangentSpace I x),
      Function.Injective f ∧
      (∀ s, OneJetObj.ofCLE (f s) ∈
        (metricSubgroupoid g₁ ⊓ metricSubgroupoid g₂).arrows (OneJetObj.mk x) (OneJetObj.mk x)) ∧
      (∀ s, LinearMap.det (f s : TangentSpace I x →ₗ[ℝ] TangentSpace I x) =
        ∏ i : Fin 3, if s i then (1 : ℝ) else -1) := by
  let e := MetricVec.equiv g₁ x
  have hWdim : finrank ℝ (MetricVec g₁ x) = 3 :=
    e.finrank_eq.symm.trans ((TauCeti.finrank_tangentSpace x).trans hdim)
  have : CompleteSpace (MetricVec g₁ x) := FiniteDimensional.completeSpace ℝ (MetricVec g₁ x)
  let L : MetricVec g₁ x →ₗ[ℝ] StrongDual ℝ (MetricVec g₁ x) :=
    { toFun := fun w ↦
        ((g₂.inner x w.toVec).toLinearMap.comp e.symm.toLinearMap).toContinuousLinearMap
      map_add' := fun w₁ w₂ ↦ by ext u; simp
      map_smul' := fun r w ↦ by ext u; simp }
  let T : MetricVec g₁ x →ₗ[ℝ] MetricVec g₁ x :=
    (InnerProductSpace.toDual ℝ (MetricVec g₁ x)).symm.toLinearMap.comp L
  have hT_inner (w u : MetricVec g₁ x) : ⟪T w, u⟫_ℝ = g₂.inner x w.toVec u.toVec := by
    simp [T, L, InnerProductSpace.toDual_symm_apply]; rfl
  have hT_symm : T.IsSymmetric := fun w u ↦ by rw [hT_inner, real_inner_comm, hT_inner, g₂.symm]
  let b : OrthonormalBasis (Fin 3) ℝ (MetricVec g₁ x) := hT_symm.eigenvectorBasis hWdim
  let sgn : (Fin 3 → Bool) → Fin 3 → ℝ := fun s i ↦ if s i then 1 else -1
  let Φlin (s : Fin 3 → Bool) : MetricVec g₁ x →ₗ[ℝ] MetricVec g₁ x :=
    { toFun := fun v ↦ ∑ i : Fin 3, (sgn s i * b.repr v i) • b i
      map_add' := fun u v ↦ by simp [mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [map_smul, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul,
          RingHom.id_apply]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • b i) (by ring) }
  have hΦ_basis (s : Fin 3 → Bool) (i : Fin 3) : Φlin s (b i) = sgn s i • b i := by
    simp [Φlin, b.repr_self]
  have hΦ_invol (s : Fin 3 → Bool) : (Φlin s).comp (Φlin s) = LinearMap.id := by
    apply b.toBasis.ext; intro i; change (Φlin s) ((Φlin s) (b i)) = b i
    rw [hΦ_basis, map_smul, hΦ_basis, smul_smul]; by_cases hi : s i <;> simp [sgn, hi]
  let Φequiv (s : Fin 3 → Bool) : MetricVec g₁ x ≃ₗ[ℝ] MetricVec g₁ x :=
    LinearEquiv.ofLinearMap (Φlin s) (Φlin s) (hΦ_invol s) (hΦ_invol s)
  let f (s : Fin 3 → Bool) : TangentSpace I x ≃L[ℝ] TangentSpace I x :=
    ((e.trans (Φequiv s)).trans e.symm).toContinuousLinearEquiv
  refine ⟨f, ?_, ?_, ?_⟩
  · intro s₁ s₂ hs; ext i
    have hi := congrArg (fun g : TangentSpace I x ≃L[ℝ] TangentSpace I x ↦
      b.repr (e (g (e.symm (b i)))) i) hs
    have hval (s) : b.repr (e (f s (e.symm (b i)))) i = sgn s i := by
      simp [f, Φequiv, hΦ_basis, b.repr_self]
    rw [hval s₁, hval s₂] at hi
    rcases Bool.eq_false_or_eq_true (s₁ i) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (s₂ i) with h2 | h2 <;>
      simp only [h1, h2, sgn, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    all_goals norm_num at hi
  · intro s
    have hinner1 (u v : MetricVec g₁ x) : ⟪Φlin s u, Φlin s v⟫_ℝ = ⟪u, v⟫_ℝ := by
      have hrepr (w : MetricVec g₁ x) (i : Fin 3) :
          b.repr (Φlin s w) i = sgn s i * b.repr w i := by
        simp [Φlin, Pi.single_apply]
      rw [← b.repr.inner_map_map (Φlin s u) (Φlin s v), ← b.repr.inner_map_map u v,
        PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hrepr u i, hrepr v i]; simp only [RCLike.inner_apply, conj_trivial]
      by_cases h : s i <;> simp [sgn, h]
    have hcomm (u : MetricVec g₁ x) : T (Φlin s u) = Φlin s (T u) := by
      conv_lhs => rw [← b.sum_repr u]
      conv_rhs => rw [← b.sum_repr u]
      simp only [map_sum, map_smul, hΦ_basis]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show T (b i) = (hT_symm.eigenvalues hWdim i : ℝ) • b i from
        hT_symm.apply_eigenvectorBasis hWdim i, map_smul, hΦ_basis]
      simp only [smul_smul]; congr 1; ring
    refine ⟨?_, ?_⟩
    · rw [mem_metricSubgroupoid_arrows, OneJetObj.toCLE_ofCLE]
      exact fun u v ↦ hinner1 (e u) (e v)
    · rw [mem_metricSubgroupoid_arrows, OneJetObj.toCLE_ofCLE]; intro u v
      change g₂.inner x (Φlin s (e u)).toVec (Φlin s (e v)).toVec = g₂.inner x u v
      rw [← hT_inner, hcomm, hinner1, hT_inner]; rfl
  · intro s
    have hconj : LinearMap.det (f s : TangentSpace I x →ₗ[ℝ] TangentSpace I x) =
        LinearMap.det (Φlin s) := LinearMap.det_conj (Φlin s) e.symm
    have hdiag : LinearMap.toMatrix b.toBasis b.toBasis (Φlin s) = Matrix.diagonal (sgn s) := by
      ext i j; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hΦ_basis, map_smul,
        Finsupp.smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis_repr_apply, b.repr_self,
        PiLp.single_apply, Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp [hij]
    rw [hconj, ← LinearMap.det_toMatrix b.toBasis, hdiag, Matrix.det_diagonal]

/-- In any 3D manifold (`finrank ℝ E = 3`), `O(g₁) ∩ O(g₂)` has at least 8 elements. -/
theorem exists_eight_symmetries_metric_inter [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 3)
    (g₁ g₂ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    let hx := (metricSubgroupoid g₁ ⊓ metricSubgroupoid g₂).mem_objs_of_src
      ⟨(metricSubgroupoid_isWide g₁).id_mem (OneJetObj.mk x),
        (metricSubgroupoid_isWide g₂).id_mem (OneJetObj.mk x)⟩
    ∃ f : (Fin 3 → Bool) → (OneJetObj.mk x ⟶ OneJetObj.mk x), Function.Injective f ∧
      ∀ s, f s ∈ (metricSubgroupoid g₁ ⊓ metricSubgroupoid g₂).vertexSubgroup hx := by
  obtain ⟨f, hinj, hmem, _⟩ := exists_simultaneous_metric_diagonal_signs hdim g₁ g₂ x
  exact ⟨fun s ↦ OneJetObj.ofCLE (f s),
    fun _ _ h ↦ hinj (by simpa using congrArg OneJetObj.toCLE h), hmem⟩

/-- In any 3D manifold (`finrank ℝ E = 3`), `SO(g₁) ∩ SO(g₂)` has at least 4 elements. -/
theorem exists_four_proper_symmetries_metric_inter [FiniteDimensional ℝ E]
    (hdim : finrank ℝ E = 3)
    (g₁ g₂ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    let hx := (metricSubgroupoid g₁ ⊓ metricSubgroupoid g₂).mem_objs_of_src
      ⟨(metricSubgroupoid_isWide g₁).id_mem (OneJetObj.mk x),
        (metricSubgroupoid_isWide g₂).id_mem (OneJetObj.mk x)⟩
    ∃ f : (Fin 2 → Bool) → (OneJetObj.mk x ⟶ OneJetObj.mk x),
      Function.Injective f ∧
      ∀ p, f p ∈ (metricSubgroupoid g₁ ⊓ metricSubgroupoid g₂).vertexSubgroup hx ∧
        LinearMap.det (OneJetObj.toCLE (f p) : TangentSpace I x →ₗ[ℝ] TangentSpace I x) = 1 := by
  obtain ⟨f, hinj, hmem, hdet⟩ := exists_simultaneous_metric_diagonal_signs hdim g₁ g₂ x
  let lift : (Fin 2 → Bool) → (Fin 3 → Bool) := fun p ↦ ![p 0, p 1, decide (p 0 = p 1)]
  refine ⟨fun p ↦ OneJetObj.ofCLE (f (lift p)), fun p₁ p₂ h ↦ ?_, fun p ↦ ⟨hmem _, ?_⟩⟩
  · have h' := hinj (by simpa using congrArg OneJetObj.toCLE h)
    ext i; fin_cases i <;> [exact congrFun h' 0; exact congrFun h' 1]
  · rw [OneJetObj.toCLE_ofCLE, hdet, Fin.prod_univ_three]
    cases hp0 : p 0 <;> cases hp1 : p 1 <;> simp [lift, hp0, hp1]

/-- Specialization of the 8- and 4-element lower bounds to `EuclideanSpace ℝ (Fin 3)`. -/
theorem euclidean3_metric_inter_has_eight_and_four_proper
    (g₁ g₂ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x))
    (x : EuclideanSpace ℝ (Fin 3)) :
    let hx := (metricSubgroupoid g₁ ⊓ metricSubgroupoid g₂).mem_objs_of_src
      ⟨(metricSubgroupoid_isWide g₁).id_mem (OneJetObj.mk x),
        (metricSubgroupoid_isWide g₂).id_mem (OneJetObj.mk x)⟩
    (∃ f : (Fin 3 → Bool) → (OneJetObj.mk x ⟶ OneJetObj.mk x), Function.Injective f ∧
      ∀ s, f s ∈ (metricSubgroupoid g₁ ⊓ metricSubgroupoid g₂).vertexSubgroup hx) ∧
    (∃ f : (Fin 2 → Bool) → (OneJetObj.mk x ⟶ OneJetObj.mk x),
      Function.Injective f ∧
      ∀ p, f p ∈ (metricSubgroupoid g₁ ⊓ metricSubgroupoid g₂).vertexSubgroup hx ∧
        LinearMap.det (OneJetObj.toCLE (f p) :
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →ₗ[ℝ]
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) = 1) :=
  ⟨exists_eight_symmetries_metric_inter finrank_euclideanSpace_fin g₁ g₂ x,
    exists_four_proper_symmetries_metric_inter finrank_euclideanSpace_fin g₁ g₂ x⟩

end Cases4And5AndLowerBounds

end CompositesAndCases

end

end Papers.arxiv_2112_13887

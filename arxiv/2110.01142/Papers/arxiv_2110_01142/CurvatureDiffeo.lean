module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanwen Luo, Xu Xu, "Combinatorial Calabi
   flows on surfaces with boundary", arXiv:2110.01142, https://arxiv.org/abs/2110.01142, DOI:
   https://doi.org/10.1007/s00526-022-02194-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01142.CurvatureAndLaplacian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem

import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Analysis.Convex.SublevelCoercivity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Global Curvature Diffeomorphism and Strictly Convex Energy Functional

Proves Guo's Theorem (parts (1)–(3), including the global $C^\infty$ diffeomorphism
$K : \mathcal{W}(\tilde{l}) \to \mathbb{R}^B_{>0}$) and constructs the smooth strictly convex
energy functional $\mathcal{E}(w) = -\int_0^w \sum_{i \in B} (K_i - \bar{K}_i)\,dw_i$ with
path-independence, exact gradient, positive-definite Hessian, strict convexity, and sublevel
coercivity under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_01142.IdealTriangulation.posCurvatureSpace`: the positive curvature orthant
  $\mathbb{R}^B_{>0}$.
- `Papers.arxiv_2110_01142.IdealTriangulation.energyFunctional`,
  `Papers.arxiv_2110_01142.IdealTriangulation.hasFDerivAt_energyFunctional`,
  `Papers.arxiv_2110_01142.IdealTriangulation.contDiffOn_energyFunctional`,
  `Papers.arxiv_2110_01142.IdealTriangulation.energyFunctional_sub_eq_lineIntegral`,
  `Papers.arxiv_2110_01142.IdealTriangulation.strictConvexOn_energyFunctional`,
  `Papers.arxiv_2110_01142.IdealTriangulation.isBounded_sublevel_energyFunctional`: the smooth
  strictly convex energy functional $\mathcal{E}(w)$ and its sublevel boundedness / coercivity.
- `Papers.arxiv_2110_01142.IdealTriangulation.injOn_scaledCurvature`,
  `Papers.arxiv_2110_01142.IdealTriangulation.surjOn_scaledCurvature`,
  `Papers.arxiv_2110_01142.IdealTriangulation.existsUnique_scaledCurvature_eq`,
  `Papers.arxiv_2110_01142.IdealTriangulation.scaledCurvatureDiffeo`,
  `Papers.arxiv_2110_01142.IdealTriangulation.guo_theorem`: global $C^\infty$ diffeomorphism
  $K : \mathcal{W}(\tilde{l}) \to \mathbb{R}^B_{>0}$ and the full bundled Guo theorem.

## Source correspondence

Read against `main.tex` (`arXiv:2110.01142`):
- Section 1.2, Theorem `\label{negative definiteness of Laplacian}` (`main.tex:223-231`):
  `guo_theorem`, `scaledCurvatureDiffeo`, `existsUnique_scaledCurvature_eq`.
- Section 2.1 (`main.tex:334-342`, equation `(\ref{energy function E})`): `energyFunctional`,
  `hasFDerivAt_energyFunctional`, `contDiffOn_energyFunctional`, `strictConvexOn_energyFunctional`.
- Section 2.2 (`main.tex:395-403`, equation `(\ref{bdd proof eqn 1})`):
  `isBounded_sublevel_energyFunctional`, `tendsto_energyFunctional_atTop_of_norm_atTop`.

## Formalization Notes

None in this module.
-/

public section

open DiscreteConformal Finset Matrix Real Set Filter
open scoped InnerProductSpace Topology ContDiff

namespace Papers.arxiv_2110_01142

open scoped IdealTriangulation

namespace IdealTriangulation

variable (T : IdealTriangulation)

/-! ### 1. Positive Curvature Orthant $\mathbb{R}^B_{>0}$ -/

/-- The positive curvature orthant $\mathbb{R}^B_{>0}$ of strictly positive boundary-length
vectors on `T`. -/
def posCurvatureSpace : Set (EuclideanSpace ℝ T.BoundaryComp) :=
  {k | ∀ i : T.BoundaryComp, 0 < k i}

@[simp, grind =]
theorem mem_posCurvatureSpace_iff (k : EuclideanSpace ℝ T.BoundaryComp) :
    k ∈ T.posCurvatureSpace ↔ ∀ i : T.BoundaryComp, 0 < k i := Iff.rfl

/-- The positive curvature orthant $\mathbb{R}^B_{>0}$ is open. -/
theorem isOpen_posCurvatureSpace : IsOpen T.posCurvatureSpace := by
  have heq : T.posCurvatureSpace =
      ⋂ i : T.BoundaryComp, {k : EuclideanSpace ℝ T.BoundaryComp | 0 < k i} := by
    ext k; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (EuclideanSpace.proj i).continuous

/-- The positive curvature orthant $\mathbb{R}^B_{>0}$ is convex. -/
theorem convex_posCurvatureSpace : Convex ℝ T.posCurvatureSpace := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy i
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hx i
    · have h1 := hx i
      have h2 := hy i
      positivity

/-- The positive curvature orthant $\mathbb{R}^B_{>0}$ is preconnected. -/
theorem isPreconnected_posCurvatureSpace : IsPreconnected T.posCurvatureSpace :=
  T.convex_posCurvatureSpace.isPreconnected

/-- Vertex-scaled curvature maps $\mathcal{W}(\tilde{l})$ into $\mathbb{R}^B_{>0}$. -/
theorem mapsTo_scaledCurvature (l_tilde : T.RedEdge → ℝ) :
    MapsTo (T.scaledCurvature l_tilde) (T.admissibleSpace l_tilde) T.posCurvatureSpace :=
  fun _ hw i ↦ T.scaledCurvature_pos hw i

/-! ### 2. Energy Functional $\mathcal{E}(w) = -\int_0^w \sum_i (K_i - \bar{K}_i)\,dw_i$ -/

/-- The **energy functional**
$\mathcal{E}(w) = -\int_0^w \sum_{i \in B} (K_i - \bar{K}_i)\,dw_i$ evaluated along the radial
segment $[0, w] \subset \mathcal{W}(\tilde{l})$. -/
noncomputable def energyFunctional (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) : ℝ :=
  -∫ t in (0 : ℝ)..1, ∑ i : T.BoundaryComp, (T.scaledCurvature l_tilde (t • w) i - kbar i) * w i

theorem energyFunctional_def (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) :
    T.energyFunctional l_tilde kbar w =
      -∫ t in (0 : ℝ)..1,
        ∑ i : T.BoundaryComp, (T.scaledCurvature l_tilde (t • w) i - kbar i) * w i := by rfl

theorem energyFunctional_zero (l_tilde : T.RedEdge → ℝ)
    (kbar : EuclideanSpace ℝ T.BoundaryComp) :
    T.energyFunctional l_tilde kbar 0 = 0 := by
  simp [energyFunctional_def]

/-- The continuous linear functional $h \mapsto -\sum_i (K_i(w) - \bar{K}_i) h_i$ representing the
differential $d\mathcal{E}(w)$. -/
noncomputable def energyFunctionalDeriv (l_tilde : T.RedEdge → ℝ)
    (kbar w : EuclideanSpace ℝ T.BoundaryComp) : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ :=
  -(∑ i : T.BoundaryComp,
    (T.scaledCurvature l_tilde w i - kbar i) •
      (EuclideanSpace.proj i : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ))

@[simp]
theorem energyFunctionalDeriv_apply (l_tilde : T.RedEdge → ℝ)
    (kbar w h : EuclideanSpace ℝ T.BoundaryComp) :
    T.energyFunctionalDeriv l_tilde kbar w h =
      -∑ i : T.BoundaryComp, (T.scaledCurvature l_tilde w i - kbar i) * h i := by
  simp [energyFunctionalDeriv, smul_eq_mul]

theorem energyFunctionalDeriv_apply_inner (l_tilde : T.RedEdge → ℝ)
    (kbar w h : EuclideanSpace ℝ T.BoundaryComp) :
    T.energyFunctionalDeriv l_tilde kbar w h =
      -⟪T.scaledCurvature l_tilde w - kbar, h⟫_ℝ := by
  rw [energyFunctionalDeriv_apply, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  ring

private lemma contDiffOn_energyFunctionalDeriv (l_tilde : T.RedEdge → ℝ)
    (kbar : EuclideanSpace ℝ T.BoundaryComp) :
    ContDiffOn ℝ ∞ (T.energyFunctionalDeriv l_tilde kbar) (T.admissibleSpace l_tilde) := by
  have heq : T.energyFunctionalDeriv l_tilde kbar = fun v ↦
      -(∑ i : T.BoundaryComp,
        (T.scaledCurvatureVec l_tilde v i - kbar i) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ)) := by
    ext v h; simp [energyFunctionalDeriv, scaledCurvature_apply]
  rw [heq]
  refine ContDiffOn.neg (ContDiffOn.sum fun i _ ↦ ?_)
  exact (((T.contDiffOn_scaledCurvatureVec l_tilde i).of_le le_top).sub
    contDiffOn_const).smul contDiffOn_const

private noncomputable def energyFunctionalHess (l_tilde : T.RedEdge → ℝ)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    EuclideanSpace ℝ T.BoundaryComp →L[ℝ] EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h₁ ↦ -(∑ i : T.BoundaryComp,
        ((T.discreteLaplacianCLM l_tilde w h₁) i) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ))
      map_add' := fun u v ↦ by
        ext h
        simp only [map_add, PiLp.add_apply, neg_apply, add_apply, sum_apply, smul_apply,
          EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c u ↦ by
        ext h
        simp only [map_smul, PiLp.smul_apply, RingHom.id_apply, neg_apply, smul_apply, sum_apply,
          EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, mul_assoc]
        rw [← Finset.mul_sum]
        ring }

private lemma energyFunctionalHess_apply (l_tilde : T.RedEdge → ℝ)
    (w h₁ h₂ : EuclideanSpace ℝ T.BoundaryComp) :
    T.energyFunctionalHess l_tilde w h₁ h₂ =
      -(dotProduct h₂.ofLp (T.discreteLaplacian l_tilde w *ᵥ h₁.ofLp)) := by
  simp only [energyFunctionalHess, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, neg_apply, sum_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
    smul_eq_mul, discreteLaplacianCLM_apply, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma hasFDerivAt_energyFunctionalDeriv {l_tilde : T.RedEdge → ℝ}
    (kbar : EuclideanSpace ℝ T.BoundaryComp) {w : EuclideanSpace ℝ T.BoundaryComp}
    (hw : w ∈ T.admissibleSpace l_tilde) :
    HasFDerivAt (T.energyFunctionalDeriv l_tilde kbar)
      (T.energyFunctionalHess l_tilde w) w := by
  have hsum : HasFDerivAt
      (fun v ↦ -(∑ i : T.BoundaryComp,
        (T.scaledCurvatureVec l_tilde v i - kbar i) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ)))
      (-(∑ i : T.BoundaryComp,
        ((∑ j : T.BoundaryComp, T.discreteLaplacian l_tilde w i j •
            (EuclideanSpace.proj j : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ)).smulRight
          (EuclideanSpace.proj i : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ)))) w := by
    have hpos : HasFDerivAt
        (∑ i : T.BoundaryComp, fun v ↦
          (T.scaledCurvatureVec l_tilde v i - kbar i) •
            (EuclideanSpace.proj i : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ))
        (∑ i : T.BoundaryComp,
          ((∑ j : T.BoundaryComp, T.discreteLaplacian l_tilde w i j •
              (EuclideanSpace.proj j : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ)).smulRight
            (EuclideanSpace.proj i : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ))) w :=
      HasFDerivAt.sum fun i _ ↦
        ((T.hasFDerivAt_scaledCurvatureVec hw i).sub_const (kbar i)).smul_const _
    have heq_pos :
        (∑ i : T.BoundaryComp, fun v ↦
          (T.scaledCurvatureVec l_tilde v i - kbar i) •
            (EuclideanSpace.proj i : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ)) =
        (fun v ↦ ∑ i : T.BoundaryComp,
          (T.scaledCurvatureVec l_tilde v i - kbar i) •
            (EuclideanSpace.proj i : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ)) := by
      ext v h; simp
    rw [heq_pos] at hpos
    exact hpos.neg
  have heq : (fun v ↦ -(∑ i : T.BoundaryComp,
        (T.scaledCurvatureVec l_tilde v i - kbar i) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ))) =
      T.energyFunctionalDeriv l_tilde kbar := by
    ext v h; simp [energyFunctionalDeriv, scaledCurvature_apply]
  rw [heq] at hsum
  refine hsum.congr_fderiv ?_
  ext h₁ h₂
  rw [T.energyFunctionalHess_apply]
  simp only [neg_apply, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Exact Fréchet derivative of $\mathcal{E}(w)$ on $\mathcal{W}(\tilde{l})$:
$D\mathcal{E}(w)(h) = -\sum_i (K_i(w) - \bar{K}_i) h_i$. -/
theorem hasFDerivAt_energyFunctional {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde)
    (kbar : EuclideanSpace ℝ T.BoundaryComp) {w : EuclideanSpace ℝ T.BoundaryComp}
    (hw : w ∈ T.admissibleSpace l_tilde) :
    HasFDerivAt (T.energyFunctional l_tilde kbar) (T.energyFunctionalDeriv l_tilde kbar w) w := by
  have hseg_sub : ∀ t ∈ Icc (0 : ℝ) 1, t • w ∈ T.admissibleSpace l_tilde := fun t ht ↦ by
    have := (T.convex_admissibleSpace l_tilde) (T.zero_mem_admissibleSpace hl) hw
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    simpa using this
  let F : EuclideanSpace ℝ T.BoundaryComp → ℝ → ℝ :=
    fun x t ↦ T.energyFunctionalDeriv l_tilde kbar (t • x) x
  have hE_eq : T.energyFunctional l_tilde kbar = fun x ↦ ∫ t in (0 : ℝ)..1, F x t := by
    ext x
    simp [energyFunctional_def, F, energyFunctionalDeriv_apply, intervalIntegral.integral_neg]
  have hcomp_open : IsOpen {p : EuclideanSpace ℝ T.BoundaryComp × ℝ |
      p.2 • p.1 ∈ T.admissibleSpace l_tilde} :=
    (T.isOpen_admissibleSpace l_tilde).preimage (continuous_snd.smul continuous_fst)
  obtain ⟨U, V, hU_open, _, hwU, hIccV, hUV⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := w)) isCompact_Icc hcomp_open
      (fun p hp ↦ by
        rcases hp with ⟨hp1, hp2⟩
        rw [Set.mem_singleton_iff] at hp1
        change p.2 • p.1 ∈ T.admissibleSpace l_tilde
        rw [hp1]
        exact hseg_sub p.2 hp2)
  have hwU' : w ∈ U := hwU rfl
  have hF_smooth : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ uIcc (0 : ℝ) 1) := by
    have hsub : U ×ˢ uIcc (0 : ℝ) 1 ⊆ U ×ˢ V :=
      Set.prod_mono Subset.rfl (by simpa [Set.uIcc_of_le zero_le_one] using hIccV)
    have h1 : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ T.BoundaryComp × ℝ ↦
        T.energyFunctionalDeriv l_tilde kbar (p.2 • p.1)) (U ×ˢ V) :=
      (T.contDiffOn_energyFunctionalDeriv l_tilde kbar).comp
        (contDiffOn_snd.smul contDiffOn_fst) (fun p hp ↦ hUV hp)
    have h2 : ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ V) := h1.clm_apply contDiffOn_fst
    exact (h2.mono hsub).of_le (by simp)
  have hparam := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (hU_open.mem_nhds hwU') hF_smooth
  rw [hE_eq]
  refine hparam.congr_fderiv ?_
  ext h
  have hdF_each : ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun x ↦ F x t)
        (T.energyFunctionalDeriv l_tilde kbar (t • w) +
          t • (T.energyFunctionalHess l_tilde (t • w)).flip w) w := by
    intro t ht
    have htw := hseg_sub t ht
    have hd1 : HasFDerivAt (fun x ↦ T.energyFunctionalDeriv l_tilde kbar (t • x))
        ((T.energyFunctionalHess l_tilde (t • w)).comp
          (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ T.BoundaryComp))) w :=
      (T.hasFDerivAt_energyFunctionalDeriv kbar htw).comp w ((hasFDerivAt_id w).const_smul t)
    refine (hd1.clm_apply (hasFDerivAt_id w)).congr_fderiv ?_
    ext v
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul, map_smul, id_eq]
  have hclm_int : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fun x ↦ F x t) w) (uIcc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ T.energyFunctionalDeriv l_tilde kbar (t • w))
        (Icc (0 : ℝ) 1) :=
      (T.contDiffOn_energyFunctionalDeriv l_tilde kbar).continuousOn.comp
        (continuous_id.smul continuous_const).continuousOn hseg_sub
    have h2 : ContinuousOn (fun t : ℝ ↦
        fderiv ℝ (T.energyFunctionalDeriv l_tilde kbar) (t • w)) (Icc (0 : ℝ) 1) :=
      ((T.contDiffOn_energyFunctionalDeriv l_tilde kbar).continuousOn_fderiv_of_isOpen
        (T.isOpen_admissibleSpace l_tilde) (by simp)).comp
        (continuous_id.smul continuous_const).continuousOn hseg_sub
    have h2' : ContinuousOn (fun t : ℝ ↦ T.energyFunctionalHess l_tilde (t • w)) (Icc (0 : ℝ) 1) :=
      h2.congr fun t ht ↦ (T.hasFDerivAt_energyFunctionalDeriv kbar (hseg_sub t ht)).fderiv.symm
    have h3 : ContinuousOn (fun t : ℝ ↦ (T.energyFunctionalHess l_tilde (t • w)).flip w)
        (Icc (0 : ℝ) 1) := by
      let flipEval :
          (EuclideanSpace ℝ T.BoundaryComp →L[ℝ] EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ) →ₗ[ℝ]
            (EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ) :=
        { toFun := fun B ↦ B.flip w
          map_add' := fun A B ↦ by ext v; rfl
          map_smul' := fun c A ↦ by ext v; rfl }
      exact (LinearMap.continuous_of_finiteDimensional flipEval).comp_continuousOn h2'
    rw [Set.uIcc_of_le zero_le_one]
    exact (h1.add (continuousOn_id.smul h3)).congr fun t ht ↦ (hdF_each t ht).fderiv
  have hint : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (fun x ↦ F x t) w) MeasureTheory.volume
      0 1 := hclm_int.intervalIntegrable
  have heval := ContinuousLinearMap.intervalIntegral_comp_comm
    (ContinuousLinearMap.apply ℝ ℝ h) hint
  change (∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ F x t) w) h =
    T.energyFunctionalDeriv l_tilde kbar w h
  rw [show (∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ F x t) w) h =
      (ContinuousLinearMap.apply ℝ ℝ h) (∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ F x t) w) from rfl,
    ← heval]
  let g : ℝ → ℝ := fun t ↦ t * T.energyFunctionalDeriv l_tilde kbar (t • w) h
  have hg_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt g (((ContinuousLinearMap.apply ℝ ℝ h) (fderiv ℝ (fun x ↦ F x t) w))) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htw := hseg_sub t ht
    have hd_line : HasDerivAt (fun s : ℝ ↦ s • w) w t := by
      simpa using (hasDerivAt_id t).smul_const w
    have hd_eval : HasDerivAt (fun s : ℝ ↦ T.energyFunctionalDeriv l_tilde kbar (s • w) h)
        (T.energyFunctionalHess l_tilde (t • w) w h) t := by
      have h1 := ((ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp (t • w)
        (T.hasFDerivAt_energyFunctionalDeriv kbar htw)).comp_hasDerivAt t hd_line
      exact h1
    have hd_g : HasDerivAt g (1 * T.energyFunctionalDeriv l_tilde kbar (t • w) h +
        t * T.energyFunctionalHess l_tilde (t • w) w h) t :=
      (hasDerivAt_id t).mul hd_eval
    have hsymm : T.energyFunctionalHess l_tilde (t • w) w h =
        T.energyFunctionalHess l_tilde (t • w) h w := by
      rw [T.energyFunctionalHess_apply, T.energyFunctionalHess_apply]
      congr 1
      have hΔsymm := T.discreteLaplacian_isSymm l_tilde (t • w)
      calc h.ofLp ⬝ᵥ (T.discreteLaplacian l_tilde (t • w) *ᵥ w.ofLp)
          = (h.ofLp ᵥ* T.discreteLaplacian l_tilde (t • w)) ⬝ᵥ w.ofLp :=
            Matrix.dotProduct_mulVec _ _ _
        _ = ((T.discreteLaplacian l_tilde (t • w))ᵀ *ᵥ h.ofLp) ⬝ᵥ w.ofLp := by
            rw [Matrix.mulVec_transpose]
        _ = (T.discreteLaplacian l_tilde (t • w) *ᵥ h.ofLp) ⬝ᵥ w.ofLp := by
            rw [hΔsymm.eq]
        _ = w.ofLp ⬝ᵥ (T.discreteLaplacian l_tilde (t • w) *ᵥ h.ofLp) :=
            dotProduct_comm _ _
    have hmatch : (ContinuousLinearMap.apply ℝ ℝ h) (fderiv ℝ (fun x ↦ F x t) w) =
        1 * T.energyFunctionalDeriv l_tilde kbar (t • w) h +
          t * T.energyFunctionalHess l_tilde (t • w) w h := by
      simp only [ContinuousLinearMap.apply_apply, (hdF_each t ht).fderiv, add_apply, smul_apply,
        ContinuousLinearMap.flip_apply, smul_eq_mul, one_mul, hsymm]
    rw [hmatch]
    exact hd_g
  have hint_eval : IntervalIntegrable
      (fun t : ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ h) (fderiv ℝ (fun x ↦ F x t) w))
      MeasureTheory.volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ ℝ h).continuous.comp_continuousOn hclm_int).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint_eval
  simpa [g] using hftc

theorem fderiv_energyFunctional_apply {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde)
    (kbar : EuclideanSpace ℝ T.BoundaryComp) {w : EuclideanSpace ℝ T.BoundaryComp}
    (hw : w ∈ T.admissibleSpace l_tilde) (h : EuclideanSpace ℝ T.BoundaryComp) :
    fderiv ℝ (T.energyFunctional l_tilde kbar) w h =
      -⟪T.scaledCurvature l_tilde w - kbar, h⟫_ℝ := by
  rw [(T.hasFDerivAt_energyFunctional hl kbar hw).fderiv,
    T.energyFunctionalDeriv_apply_inner]

/-- Smoothness ($C^\infty$) of $\mathcal{E}(w)$ on $\mathcal{W}(\tilde{l})$. -/
theorem contDiffOn_energyFunctional {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde)
    (kbar : EuclideanSpace ℝ T.BoundaryComp) :
    ContDiffOn ℝ ∞ (T.energyFunctional l_tilde kbar) (T.admissibleSpace l_tilde) := by
  rw [contDiffOn_infty_iff_fderiv_of_isOpen (T.isOpen_admissibleSpace l_tilde)]
  refine ⟨fun w hw ↦
    (T.hasFDerivAt_energyFunctional hl kbar hw).differentiableAt.differentiableWithinAt, ?_⟩
  exact (T.contDiffOn_energyFunctionalDeriv l_tilde kbar).congr fun w hw ↦
    (T.hasFDerivAt_energyFunctional hl kbar hw).fderiv

/-- Path-independence of $\mathcal{E}(w)$: along any $C^1$ path $\gamma : \mathbb{R} \to
\mathbb{R}^B$ remaining in $\mathcal{W}(\tilde{l})$ on $[a, b]$,
$\mathcal{E}(\gamma(b)) - \mathcal{E}(\gamma(a)) = -\int_a^b \sum_i (K_i(\gamma(t)) - \bar{K}_i)
\gamma_i'(t)\,dt$. -/
theorem energyFunctional_sub_eq_lineIntegral {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) (kbar : EuclideanSpace ℝ T.BoundaryComp)
    {γ : ℝ → EuclideanSpace ℝ T.BoundaryComp} {a b : ℝ}
    (hγ_mem : ∀ t ∈ uIcc a b, γ t ∈ T.admissibleSpace l_tilde)
    (hγ_diff : ∀ t ∈ uIcc a b, DifferentiableAt ℝ γ t)
    (hγ'_cont : ContinuousOn (deriv γ) (uIcc a b)) :
    T.energyFunctional l_tilde kbar (γ b) - T.energyFunctional l_tilde kbar (γ a) =
      -∫ t in a..b, ∑ i : T.BoundaryComp,
        (T.scaledCurvature l_tilde (γ t) i - kbar i) * deriv γ t i := by
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ T.energyFunctional l_tilde kbar (γ s))
        (-(∑ i : T.BoundaryComp,
          (T.scaledCurvature l_tilde (γ t) i - kbar i) * deriv γ t i)) t := by
    intro t ht
    have h1 := (T.hasFDerivAt_energyFunctional hl kbar (hγ_mem t ht)).comp_hasDerivAt t
      (hγ_diff t ht).hasDerivAt
    exact h1.congr_deriv (T.energyFunctionalDeriv_apply l_tilde kbar (γ t) (deriv γ t))
  have hγ_cont : ContinuousOn γ (uIcc a b) :=
    fun t ht ↦ (hγ_diff t ht).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun t ↦ -(∑ i : T.BoundaryComp,
      (T.scaledCurvature l_tilde (γ t) i - kbar i) * deriv γ t i)) (uIcc a b) := by
    refine ContinuousOn.neg ?_
    have hterm : ∀ i : T.BoundaryComp, ContinuousOn
        (fun t ↦ (T.scaledCurvature l_tilde (γ t) i - kbar i) * deriv γ t i) (uIcc a b) := by
      intro i
      have hK : ContinuousOn (fun t ↦ T.scaledCurvature l_tilde (γ t) i) (uIcc a b) := by
        have hc := (T.contDiffOn_scaledCurvatureVec l_tilde i).continuousOn.comp hγ_cont hγ_mem
        exact hc.congr fun t _ ↦ by simp [scaledCurvature_apply]
      have hd_i : ContinuousOn (fun t ↦ deriv γ t i) (uIcc a b) :=
        (EuclideanSpace.proj i).continuous.comp_continuousOn hγ'_cont
      exact (hK.sub continuousOn_const).mul hd_i
    exact Finset.induction_on (Finset.univ : Finset T.BoundaryComp)
      (by simpa using continuousOn_const)
      fun x s hx hs ↦ by
        have hadd := (hterm x).add hs
        exact hadd.congr fun t _ ↦ by simp [Finset.sum_insert hx]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  rw [intervalIntegral.integral_neg] at hftc
  exact hftc.symm

/-- Exact second Fréchet derivative (Hessian) of $\mathcal{E}(w)$ on $\mathcal{W}(\tilde{l})$:
$D^2 \mathcal{E}(w)(h_1, h_2) = - h_2^\top \Delta(w) h_1$. -/
theorem fderiv_fderiv_energyFunctional_apply {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) (kbar : EuclideanSpace ℝ T.BoundaryComp)
    {w : EuclideanSpace ℝ T.BoundaryComp} (hw : w ∈ T.admissibleSpace l_tilde)
    (h₁ h₂ : EuclideanSpace ℝ T.BoundaryComp) :
    fderiv ℝ (fderiv ℝ (T.energyFunctional l_tilde kbar)) w h₁ h₂ =
      -(dotProduct h₂.ofLp (T.discreteLaplacian l_tilde w *ᵥ h₁.ofLp)) := by
  have hev : fderiv ℝ (T.energyFunctional l_tilde kbar) =ᶠ[𝓝 w]
      T.energyFunctionalDeriv l_tilde kbar := by
    filter_upwards [(T.isOpen_admissibleSpace l_tilde).mem_nhds hw] with v hv
    exact (T.hasFDerivAt_energyFunctional hl kbar hv).fderiv
  rw [hev.fderiv_eq, (T.hasFDerivAt_energyFunctionalDeriv kbar hw).fderiv,
    T.energyFunctionalHess_apply]

/-- Strict convexity of the energy functional $\mathcal{E}(w)$ on $\mathcal{W}(\tilde{l})$
for any discrete hyperbolic metric $\tilde{l}$ and any target vector $\bar{K}$. -/
theorem strictConvexOn_energyFunctional {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) (kbar : EuclideanSpace ℝ T.BoundaryComp) :
    StrictConvexOn ℝ (T.admissibleSpace l_tilde) (T.energyFunctional l_tilde kbar) := by
  refine Convex.strictConvexOn_of_hessian_pos (T.isOpen_admissibleSpace l_tilde)
    (T.convex_admissibleSpace l_tilde)
    ((T.contDiffOn_energyFunctional hl kbar).of_le (by simp)) ?_
  intro z hz v hv
  rw [T.fderiv_fderiv_energyFunctional_apply hl kbar hz v v]
  have hv' : v.ofLp ≠ 0 := by
    intro h0; apply hv; exact (EuclideanSpace.equiv T.BoundaryComp ℝ).injective h0
  have hpd := (T.neg_discreteLaplacian_posDef hz).dotProduct_mulVec_pos hv'
  simpa [Matrix.neg_mulVec, dotProduct_neg] using hpd

/-- Sublevel boundedness of $\mathcal{E}(w)$: whenever $\bar{w} \in \mathcal{W}(\tilde{l})$
satisfies $K(\bar{w}) = \bar{K}$, every sublevel set
$\{w \in \mathcal{W}(\tilde{l}) \mid \mathcal{E}(w) \le C\}$ is bounded. -/
theorem isBounded_sublevel_energyFunctional {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) {kbar wbar : EuclideanSpace ℝ T.BoundaryComp}
    (hwbar : wbar ∈ T.admissibleSpace l_tilde) (hK : T.scaledCurvature l_tilde wbar = kbar)
    (C : ℝ) :
    Bornology.IsBounded
      {w ∈ T.admissibleSpace l_tilde | T.energyFunctional l_tilde kbar w ≤ C} := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (T.isOpen_admissibleSpace l_tilde) wbar hwbar
  have hzero : HasFDerivAt (T.energyFunctional l_tilde kbar)
      (0 : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] ℝ) wbar := by
    refine (T.hasFDerivAt_energyFunctional hl kbar hwbar).congr_fderiv ?_
    ext h
    simp [energyFunctionalDeriv_apply, hK]
  have hstrict_ball : StrictConvexOn ℝ (Metric.ball wbar r) (T.energyFunctional l_tilde kbar) :=
    (T.strictConvexOn_energyFunctional hl kbar).subset hball (convex_ball wbar r)
  exact Convex.isBounded_sublevel_on_convex_of_hasFDerivAt_zero_of_strictConvexOn
    (T.strictConvexOn_energyFunctional hl kbar).convexOn hball hzero hr hstrict_ball C

/-- Coercivity of $\mathcal{E}(w)$ along $\mathcal{W}(\tilde{l})$: if $K(\bar{w}) = \bar{K}$
for some $\bar{w} \in \mathcal{W}(\tilde{l})$, then $\mathcal{E}(w) \to +\infty$ as
$\|w\| \to \infty$ within $\mathcal{W}(\tilde{l})$. -/
theorem tendsto_energyFunctional_atTop_of_norm_atTop {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) {kbar wbar : EuclideanSpace ℝ T.BoundaryComp}
    (hwbar : wbar ∈ T.admissibleSpace l_tilde) (hK : T.scaledCurvature l_tilde wbar = kbar)
    (C : ℝ) :
    ∃ R : ℝ, ∀ w ∈ T.admissibleSpace l_tilde, R < ‖w‖ → C < T.energyFunctional l_tilde kbar w := by
  obtain ⟨R, hR⟩ := (T.isBounded_sublevel_energyFunctional hl hwbar hK C).subset_closedBall 0
  refine ⟨R, fun w hw hnorm ↦ ?_⟩
  by_contra! hle
  have hmem := hR ⟨hw, hle⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith

/-! ### 3. Global $C^\infty$ Diffeomorphism $K : \mathcal{W}(\tilde{l}) \to \mathbb{R}^B_{>0}$ -/

/-- Injectivity of the generalized combinatorial curvature map $K : \mathcal{W}(\tilde{l}) \to
\mathbb{R}^B_{>0}$ (global rigidity). -/
theorem injOn_scaledCurvature (l_tilde : T.RedEdge → ℝ) :
    InjOn (T.scaledCurvature l_tilde) (T.admissibleSpace l_tilde) := by
  intro w₁ hw₁ w₂ hw₂ hEq
  by_contra hne
  let d : EuclideanSpace ℝ T.BoundaryComp := w₂ - w₁
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hd_ofLp : d.ofLp ≠ 0 := fun h0 ↦ hd_ne ((EuclideanSpace.equiv T.BoundaryComp ℝ).injective h0)
  let g : ℝ → ℝ := fun t ↦ ⟪T.scaledCurvature l_tilde (w₁ + t • d), d⟫_ℝ
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, w₁ + t • d ∈ T.admissibleSpace l_tilde := fun t ht ↦ by
    have hconv := (T.convex_admissibleSpace l_tilde) hw₁ hw₂ (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
    convert hconv using 1
    simp only [d]; module
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (dotProduct d.ofLp (T.discreteLaplacian l_tilde (w₁ + t • d) *ᵥ d.ofLp)) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ ↦ w₁ + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add w₁
    have hcomp := ((innerSL ℝ d).hasFDerivAt.comp (w₁ + t • d)
      (T.hasFDerivAt_scaledCurvature (hseg t ht))).comp_hasDerivAt t hline
    have hg_eq : ((innerSL ℝ d) ∘ T.scaledCurvature l_tilde) ∘ (fun s : ℝ ↦ w₁ + s • d) = g := by
      ext s
      exact real_inner_comm (T.scaledCurvature l_tilde (w₁ + s • d)) d
    change HasDerivAt (((innerSL ℝ d) ∘ T.scaledCurvature l_tilde) ∘
      (fun s : ℝ ↦ w₁ + s • d)) _ t at hcomp
    rw [hg_eq] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.inner_apply,
      discreteLaplacianCLM_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hg_anti : StrictAntiOn g (Icc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    rw [(hg_deriv t hmem).deriv]
    have hpd := (T.neg_discreteLaplacian_posDef (hseg t hmem)).dotProduct_mulVec_pos hd_ofLp
    simpa [Matrix.neg_mulVec, dotProduct_neg] using hpd
  have hlt : g 1 < g 0 := hg_anti (by simp) (by simp) zero_lt_one
  have hg01 : g 1 = g 0 := by simp [g, d, hEq]
  linarith

private lemma discreteLaplacianCLM_isInvertible {l_tilde : T.RedEdge → ℝ}
    {w : EuclideanSpace ℝ T.BoundaryComp} (hw : w ∈ T.admissibleSpace l_tilde) :
    (T.discreteLaplacianCLM l_tilde w).IsInvertible := by
  have hinj : Function.Injective (T.discreteLaplacianCLM l_tilde w).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    have hv_ofLp : v.ofLp ≠ 0 := fun h0 ↦
      hv_ne ((EuclideanSpace.equiv T.BoundaryComp ℝ).injective h0)
    have hpd : 0 < star v.ofLp ⬝ᵥ (-T.discreteLaplacian l_tilde w *ᵥ v.ofLp) :=
      (T.neg_discreteLaplacian_posDef hw).dotProduct_mulVec_pos hv_ofLp
    have hzero : T.discreteLaplacian l_tilde w *ᵥ v.ofLp = 0 := by
      have h1 : (T.discreteLaplacianCLM l_tilde w v).ofLp = 0 := by
        change ((T.discreteLaplacianCLM l_tilde w).toLinearMap v).ofLp = 0
        rw [hv]; rfl
      simpa [discreteLaplacianCLM_ofLp] using h1
    simp [Matrix.neg_mulVec, hzero] at hpd
  have hbij : Function.Bijective (T.discreteLaplacianCLM l_tilde w).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : EuclideanSpace ℝ T.BoundaryComp ≃L[ℝ] EuclideanSpace ℝ T.BoundaryComp :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofBijective (T.discreteLaplacianCLM l_tilde w).toLinearMap hbij)
  exact ⟨e, by ext v; rfl⟩

/-- The image $K(\mathcal{W}(\tilde{l}))$ is open in $\mathbb{R}^B$. -/
theorem isOpen_image_scaledCurvature (l_tilde : T.RedEdge → ℝ) :
    IsOpen (T.scaledCurvature l_tilde '' T.admissibleSpace l_tilde) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨e, he⟩ := T.discreteLaplacianCLM_isInvertible hw
  have he' : (e : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] EuclideanSpace ℝ T.BoundaryComp) =
      fderiv ℝ (T.scaledCurvature l_tilde) w :=
    he.trans (T.hasFDerivAt_scaledCurvature hw).fderiv.symm
  obtain ⟨Θ, hΘ, hwΘ, hΘsub, -⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    (n := (∞ : WithTop ℕ∞)) ((T.contDiffOn_scaledCurvature l_tilde).of_le le_top)
    (T.isOpen_admissibleSpace l_tilde) hw (by simp) he'
  have htarget_sub : Θ.target ⊆ T.scaledCurvature l_tilde '' T.admissibleSpace l_tilde := by
    intro y hy
    refine ⟨Θ.symm y, hΘsub (Θ.map_target hy), ?_⟩
    rw [← hΘ]; exact Θ.right_inv hy
  have hmem : T.scaledCurvature l_tilde w ∈ Θ.target := by
    rw [← hΘ]; exact Θ.map_source hwΘ
  exact Filter.mem_of_superset (Θ.open_target.mem_nhds hmem) htarget_sub

/-! #### Elementary uniform bounds for properness of $K$ -/

private lemma lower_bound_hexCosArc_of_admissible {l₀ u : Fin 3 → ℝ}
    (hu : IsHexAdmissible l₀ u) (k : Fin 3) :
    (Real.cosh (l₀ k / 2) ^ 2 /
      (4 * Real.cosh (l₀ (triNext k) / 2) ^ 2 * Real.cosh (l₀ (triPrev k) / 2) ^ 2)) *
      Real.exp (-4 * u k) < hexCosArc (hexCoshLen l₀ u) k := by
  set i := triNext k
  set j := triPrev k
  set yi := Real.exp (u j + u k) * Real.cosh (l₀ i / 2)
  set yj := Real.exp (u k + u i) * Real.cosh (l₀ j / 2)
  set yk := Real.exp (u i + u j) * Real.cosh (l₀ k / 2)
  have hu' : ∀ m : Fin 3,
      1 < Real.exp (u (triNext m) + u (triPrev m)) * Real.cosh (l₀ m / 2) := by
    rwa [isHexAdmissible_def] at hu
  have hyi : 1 < yi := by
    have := hu' i; simpa [yi, i, j, triNext_triNext, triPrev_triNext] using this
  have hyj : 1 < yj := by
    have := hu' j; simpa [yj, i, j, triNext_triPrev, triPrev_triPrev] using this
  have hyk : 1 < yk := hu' k
  have hci_eq : hexCoshLen l₀ u i = 2 * yi ^ 2 - 1 := by
    simp [hexCoshLen_def, yi, i, j, triNext_triNext, triPrev_triNext]
  have hcj_eq : hexCoshLen l₀ u j = 2 * yj ^ 2 - 1 := by
    simp [hexCoshLen_def, yj, i, j, triNext_triPrev, triPrev_triPrev]
  have hck_eq : hexCoshLen l₀ u k = 2 * yk ^ 2 - 1 := hexCoshLen_def l₀ u k
  have hci1 : 1 < hexCoshLen l₀ u i := one_lt_hexCoshLen hu i
  have hcj1 : 1 < hexCoshLen l₀ u j := one_lt_hexCoshLen hu j
  have hck_gt : yk ^ 2 < hexCoshLen l₀ u k := by rw [hck_eq]; nlinarith
  have hci_lt : hexCoshLen l₀ u i < 2 * yi ^ 2 := by rw [hci_eq]; linarith
  have hcj_lt : hexCoshLen l₀ u j < 2 * yj ^ 2 := by rw [hcj_eq]; linarith
  have hden_pos : 0 < Real.sqrt ((hexCoshLen l₀ u i ^ 2 - 1) * (hexCoshLen l₀ u j ^ 2 - 1)) :=
    Real.sqrt_pos.mpr (mul_pos (by nlinarith) (by nlinarith))
  have hden_lt : Real.sqrt ((hexCoshLen l₀ u i ^ 2 - 1) * (hexCoshLen l₀ u j ^ 2 - 1)) <
      4 * yi ^ 2 * yj ^ 2 := by
    rw [Real.sqrt_lt' (by positivity)]
    have h1 : hexCoshLen l₀ u i ^ 2 - 1 < (2 * yi ^ 2) ^ 2 := by nlinarith
    have h2 : hexCoshLen l₀ u j ^ 2 - 1 < (2 * yj ^ 2) ^ 2 := by nlinarith
    have hprod : (hexCoshLen l₀ u i ^ 2 - 1) * (hexCoshLen l₀ u j ^ 2 - 1) <
        (2 * yi ^ 2) ^ 2 * (2 * yj ^ 2) ^ 2 :=
      mul_lt_mul'' h1 h2 (by nlinarith) (by nlinarith)
    linarith [show (2 * yi ^ 2) ^ 2 * (2 * yj ^ 2) ^ 2 = (4 * yi ^ 2 * yj ^ 2) ^ 2 by ring]
  have hnum_gt : yk ^ 2 < hexCoshLen l₀ u i * hexCoshLen l₀ u j + hexCoshLen l₀ u k := by
    nlinarith
  have hdiv : yk ^ 2 / (4 * yi ^ 2 * yj ^ 2) < hexCosArc (hexCoshLen l₀ u) k := by
    rw [hexCosArc_def]
    change yk ^ 2 / (4 * yi ^ 2 * yj ^ 2) <
      (hexCoshLen l₀ u i * hexCoshLen l₀ u j + hexCoshLen l₀ u k) /
        Real.sqrt ((hexCoshLen l₀ u i ^ 2 - 1) * (hexCoshLen l₀ u j ^ 2 - 1))
    calc yk ^ 2 / (4 * yi ^ 2 * yj ^ 2)
        < yk ^ 2 / Real.sqrt ((hexCoshLen l₀ u i ^ 2 - 1) * (hexCoshLen l₀ u j ^ 2 - 1)) :=
          div_lt_div_of_pos_left (by positivity) hden_pos hden_lt
      _ < (hexCoshLen l₀ u i * hexCoshLen l₀ u j + hexCoshLen l₀ u k) /
            Real.sqrt ((hexCoshLen l₀ u i ^ 2 - 1) * (hexCoshLen l₀ u j ^ 2 - 1)) :=
          div_lt_div_of_pos_right hnum_gt hden_pos
  have hratio : yk ^ 2 / (4 * yi ^ 2 * yj ^ 2) =
      (Real.cosh (l₀ k / 2) ^ 2 /
        (4 * Real.cosh (l₀ i / 2) ^ 2 * Real.cosh (l₀ j / 2) ^ 2)) * Real.exp (-4 * u k) := by
    have hAi : 0 < Real.cosh (l₀ i / 2) := Real.cosh_pos _
    have hAj : 0 < Real.cosh (l₀ j / 2) := Real.cosh_pos _
    have hexp_eq : Real.exp (u i + u j) ^ 2 /
        (Real.exp (u j + u k) ^ 2 * Real.exp (u k + u i) ^ 2) = Real.exp (-4 * u k) := by
      have hsq : ∀ x : ℝ, Real.exp x ^ 2 = Real.exp (2 * x) := fun x ↦ by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq, hsq, hsq, ← Real.exp_add, ← Real.exp_sub]
      congr 1; ring
    dsimp only [yi, yj, yk]
    rw [mul_pow, mul_pow, mul_pow]
    calc Real.exp (u i + u j) ^ 2 * Real.cosh (l₀ k / 2) ^ 2 /
          (4 * (Real.exp (u j + u k) ^ 2 * Real.cosh (l₀ i / 2) ^ 2) *
            (Real.exp (u k + u i) ^ 2 * Real.cosh (l₀ j / 2) ^ 2))
        = (Real.cosh (l₀ k / 2) ^ 2 /
            (4 * Real.cosh (l₀ i / 2) ^ 2 * Real.cosh (l₀ j / 2) ^ 2)) *
          (Real.exp (u i + u j) ^ 2 /
            (Real.exp (u j + u k) ^ 2 * Real.exp (u k + u i) ^ 2)) := by
          field_simp [hAi.ne', hAj.ne', (Real.exp_pos (u j + u k)).ne',
            (Real.exp_pos (u k + u i)).ne']
      _ = (Real.cosh (l₀ k / 2) ^ 2 /
            (4 * Real.cosh (l₀ i / 2) ^ 2 * Real.cosh (l₀ j / 2) ^ 2)) *
          Real.exp (-4 * u k) := by rw [hexp_eq]
  rwa [← hratio]

private lemma self_le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.sinh t - t) (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun t _ ↦ ((Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)).differentiableAt
        |>.differentiableWithinAt) fun t _ ↦ ?_
    have hd : HasDerivAt (fun s : ℝ ↦ Real.sinh s - s) (Real.cosh t - 1) t :=
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    rw [hd.deriv]
    linarith [Real.one_le_cosh t]
  have h0 := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hx) hx
  simp only [Real.sinh_zero, sub_self] at h0
  linarith

private lemma upper_bound_sinh_sq_hexScaledArc {l₀ u : Fin 3 → ℝ} {α C₁ Amax : ℝ}
    (hα : 1 < α)
    (hy_ge : ∀ m : Fin 3, α ≤ Real.exp (u (triNext m) + u (triPrev m)) * Real.cosh (l₀ m / 2))
    (hu_ge : ∀ m : Fin 3, -C₁ ≤ u m)
    (hAmax : ∀ m : Fin 3, Real.cosh (l₀ m / 2) ≤ Amax)
    (k : Fin 3) :
    Real.sinh (hexScaledArc l₀ u k) ^ 2 ≤
      (1 / (4 * (1 - α⁻¹ ^ 2) ^ 2)) *
        (2 * Real.exp (4 * C₁ - 4 * u k) + Amax ^ 4 * Real.exp (-8 * u k) +
          4 * Amax ^ 2 * Real.exp (-4 * u k)) := by
  have hu : IsHexAdmissible l₀ u := by
    rw [isHexAdmissible_def]; exact fun m ↦ hα.trans_le (hy_ge m)
  set i := triNext k
  set j := triPrev k
  set yi := Real.exp (u j + u k) * Real.cosh (l₀ i / 2)
  set yj := Real.exp (u k + u i) * Real.cosh (l₀ j / 2)
  set yk := Real.exp (u i + u j) * Real.cosh (l₀ k / 2)
  have hyi : α ≤ yi := by
    have := hy_ge i; simpa [yi, i, j, triNext_triNext, triPrev_triNext] using this
  have hyj : α ≤ yj := by
    have := hy_ge j; simpa [yj, i, j, triNext_triPrev, triPrev_triPrev] using this
  have hyk : α ≤ yk := hy_ge k
  have hyi_pos : 0 < yi := by linarith
  have hyj_pos : 0 < yj := by linarith
  have hyk_pos : 0 < yk := by linarith
  have hci_eq : hexCoshLen l₀ u i = 2 * yi ^ 2 - 1 := by
    simp [hexCoshLen_def, yi, i, j, triNext_triNext, triPrev_triNext]
  have hcj_eq : hexCoshLen l₀ u j = 2 * yj ^ 2 - 1 := by
    simp [hexCoshLen_def, yj, i, j, triNext_triPrev, triPrev_triPrev]
  have hck_eq : hexCoshLen l₀ u k = 2 * yk ^ 2 - 1 := hexCoshLen_def l₀ u k
  have hη_pos : 0 < 1 - α⁻¹ ^ 2 := by
    have hinv : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
    have hinv_pos : 0 < α⁻¹ := inv_pos.mpr (by linarith)
    nlinarith
  have hci_sq_ge : 4 * (1 - α⁻¹ ^ 2) * yi ^ 4 ≤ hexCoshLen l₀ u i ^ 2 - 1 := by
    rw [hci_eq]
    have hαyi : α⁻¹ * yi ≥ 1 := by
      rw [ge_iff_le, inv_mul_eq_div, one_le_div (by linarith)]; exact hyi
    have hsq : α⁻¹ ^ 2 * yi ^ 2 ≥ 1 := by nlinarith
    have hid : (2 * yi ^ 2 - 1) ^ 2 - 1 = 4 * yi ^ 2 * (yi ^ 2 - 1) := by ring
    rw [hid]; nlinarith
  have hcj_sq_ge : 4 * (1 - α⁻¹ ^ 2) * yj ^ 4 ≤ hexCoshLen l₀ u j ^ 2 - 1 := by
    rw [hcj_eq]
    have hαyj : α⁻¹ * yj ≥ 1 := by
      rw [ge_iff_le, inv_mul_eq_div, one_le_div (by linarith)]; exact hyj
    have hsq : α⁻¹ ^ 2 * yj ^ 2 ≥ 1 := by nlinarith
    have hid : (2 * yj ^ 2 - 1) ^ 2 - 1 = 4 * yj ^ 2 * (yj ^ 2 - 1) := by ring
    rw [hid]; nlinarith
  have hG_le : hexGramDet (hexCoshLen l₀ u) ≤
      4 * yi ^ 4 + 4 * yj ^ 4 + 4 * yk ^ 4 + 16 * yi ^ 2 * yj ^ 2 * yk ^ 2 := by
    have hG_ijk : hexGramDet (hexCoshLen l₀ u) =
        hexCoshLen l₀ u i ^ 2 + hexCoshLen l₀ u j ^ 2 + hexCoshLen l₀ u k ^ 2 +
          2 * hexCoshLen l₀ u i * hexCoshLen l₀ u j * hexCoshLen l₀ u k - 1 := by
      fin_cases k <;> simp only [hexGramDet_def, i, j, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        triNext_zero, triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two] <;> ring
    rw [hG_ijk]
    have hci_pos : 0 < hexCoshLen l₀ u i := by linarith [one_lt_hexCoshLen hu i]
    have hcj_pos : 0 < hexCoshLen l₀ u j := by linarith [one_lt_hexCoshLen hu j]
    have hck_pos : 0 < hexCoshLen l₀ u k := by linarith [one_lt_hexCoshLen hu k]
    have hci_lt : hexCoshLen l₀ u i ≤ 2 * yi ^ 2 := by rw [hci_eq]; linarith
    have hcj_lt : hexCoshLen l₀ u j ≤ 2 * yj ^ 2 := by rw [hcj_eq]; linarith
    have hck_lt : hexCoshLen l₀ u k ≤ 2 * yk ^ 2 := by rw [hck_eq]; linarith
    have hprod_le : hexCoshLen l₀ u i * hexCoshLen l₀ u j * hexCoshLen l₀ u k ≤
        (2 * yi ^ 2) * (2 * yj ^ 2) * (2 * yk ^ 2) :=
      mul_le_mul (mul_le_mul hci_lt hcj_lt hcj_pos.le (by positivity)) hck_lt hck_pos.le
        (by positivity)
    have hci2 : hexCoshLen l₀ u i ^ 2 ≤ 4 * yi ^ 4 := by
      calc hexCoshLen l₀ u i ^ 2 ≤ (2 * yi ^ 2) ^ 2 :=
            pow_le_pow_left₀ hci_pos.le hci_lt 2
        _ = 4 * yi ^ 4 := by ring
    have hcj2 : hexCoshLen l₀ u j ^ 2 ≤ 4 * yj ^ 4 := by
      calc hexCoshLen l₀ u j ^ 2 ≤ (2 * yj ^ 2) ^ 2 :=
            pow_le_pow_left₀ hcj_pos.le hcj_lt 2
        _ = 4 * yj ^ 4 := by ring
    have hck2 : hexCoshLen l₀ u k ^ 2 ≤ 4 * yk ^ 4 := by
      calc hexCoshLen l₀ u k ^ 2 ≤ (2 * yk ^ 2) ^ 2 :=
            pow_le_pow_left₀ hck_pos.le hck_lt 2
        _ = 4 * yk ^ 4 := by ring
    linarith [show (2 * yi ^ 2) * (2 * yj ^ 2) * (2 * yk ^ 2) =
      8 * yi ^ 2 * yj ^ 2 * yk ^ 2 by ring]
  have hsinh_sq : Real.sinh (hexScaledArc l₀ u k) ^ 2 =
      hexGramDet (hexCoshLen l₀ u) /
        ((hexCoshLen l₀ u i ^ 2 - 1) * (hexCoshLen l₀ u j ^ 2 - 1)) := by
    rw [hexScaledArc_def, sinh_hexArc (one_lt_hexCoshLen hu) k, div_pow,
      Real.sq_sqrt (hexGramDet_pos (one_lt_hexCoshLen hu)).le,
      Real.sq_sqrt (mul_pos (by nlinarith [one_lt_hexCoshLen hu i])
        (by nlinarith [one_lt_hexCoshLen hu j])).le]
  have hden_ge : 16 * (1 - α⁻¹ ^ 2) ^ 2 * yi ^ 4 * yj ^ 4 ≤
      (hexCoshLen l₀ u i ^ 2 - 1) * (hexCoshLen l₀ u j ^ 2 - 1) := by
    calc 16 * (1 - α⁻¹ ^ 2) ^ 2 * yi ^ 4 * yj ^ 4
        = (4 * (1 - α⁻¹ ^ 2) * yi ^ 4) * (4 * (1 - α⁻¹ ^ 2) * yj ^ 4) := by ring
      _ ≤ (hexCoshLen l₀ u i ^ 2 - 1) * (hexCoshLen l₀ u j ^ 2 - 1) :=
          mul_le_mul hci_sq_ge hcj_sq_ge (by positivity) (by nlinarith [one_lt_hexCoshLen hu i])
  have hstep1 : Real.sinh (hexScaledArc l₀ u k) ^ 2 ≤
      (1 / (4 * (1 - α⁻¹ ^ 2) ^ 2)) *
        (1 / yj ^ 4 + 1 / yi ^ 4 + (yk / (yi * yj)) ^ 4 + 4 * (yk / (yi * yj)) ^ 2) := by
    rw [hsinh_sq]
    have hdiv_le : hexGramDet (hexCoshLen l₀ u) /
          ((hexCoshLen l₀ u i ^ 2 - 1) * (hexCoshLen l₀ u j ^ 2 - 1)) ≤
        (4 * yi ^ 4 + 4 * yj ^ 4 + 4 * yk ^ 4 + 16 * yi ^ 2 * yj ^ 2 * yk ^ 2) /
          (16 * (1 - α⁻¹ ^ 2) ^ 2 * yi ^ 4 * yj ^ 4) := by
      calc hexGramDet (hexCoshLen l₀ u) /
            ((hexCoshLen l₀ u i ^ 2 - 1) * (hexCoshLen l₀ u j ^ 2 - 1))
          ≤ hexGramDet (hexCoshLen l₀ u) / (16 * (1 - α⁻¹ ^ 2) ^ 2 * yi ^ 4 * yj ^ 4) :=
            div_le_div_of_nonneg_left (hexGramDet_pos (one_lt_hexCoshLen hu)).le
              (by positivity) hden_ge
        _ ≤ (4 * yi ^ 4 + 4 * yj ^ 4 + 4 * yk ^ 4 + 16 * yi ^ 2 * yj ^ 2 * yk ^ 2) /
            (16 * (1 - α⁻¹ ^ 2) ^ 2 * yi ^ 4 * yj ^ 4) :=
            div_le_div_of_nonneg_right hG_le (by positivity)
    refine hdiv_le.trans_eq ?_
    field_simp [hη_pos.ne', hyi_pos.ne', hyj_pos.ne']
    ring
  have hyi_lb : Real.exp (-C₁ + u k) ≤ yi := by
    have h1 : Real.exp (-C₁ + u k) ≤ Real.exp (u j + u k) :=
      Real.exp_le_exp.mpr (by linarith [hu_ge j])
    have h2 : 1 ≤ Real.cosh (l₀ i / 2) := Real.one_le_cosh _
    exact (mul_one _).symm.trans_le (mul_le_mul h1 h2 zero_le_one (Real.exp_pos _).le)
  have hyj_lb : Real.exp (-C₁ + u k) ≤ yj := by
    have h1 : Real.exp (-C₁ + u k) ≤ Real.exp (u k + u i) :=
      Real.exp_le_exp.mpr (by linarith [hu_ge i])
    have h2 : 1 ≤ Real.cosh (l₀ j / 2) := Real.one_le_cosh _
    exact (mul_one _).symm.trans_le (mul_le_mul h1 h2 zero_le_one (Real.exp_pos _).le)
  have hexp_pow2 : ∀ x : ℝ, Real.exp x ^ 2 = Real.exp (2 * x) := fun x ↦ by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hexp_pow4 : ∀ x : ℝ, Real.exp x ^ 4 = Real.exp (4 * x) := fun x ↦ by
    calc Real.exp x ^ 4 = (Real.exp x ^ 2) ^ 2 := by ring
      _ = Real.exp (2 * x) ^ 2 := by rw [hexp_pow2]
      _ = Real.exp (2 * (2 * x)) := hexp_pow2 _
      _ = Real.exp (4 * x) := by congr 1; ring
  have h1_yi : 1 / yi ^ 4 ≤ Real.exp (4 * C₁ - 4 * u k) := by
    have hpow : Real.exp (-C₁ + u k) ^ 4 ≤ yi ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hyi_lb 4
    have hexp4 : Real.exp (-C₁ + u k) ^ 4 = Real.exp (-4 * C₁ + 4 * u k) := by
      rw [hexp_pow4]; congr 1; ring
    rw [hexp4] at hpow
    calc 1 / yi ^ 4 ≤ 1 / Real.exp (-4 * C₁ + 4 * u k) :=
          div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) hpow
      _ = Real.exp (4 * C₁ - 4 * u k) := by rw [one_div, ← Real.exp_neg]; congr 1; ring
  have h1_yj : 1 / yj ^ 4 ≤ Real.exp (4 * C₁ - 4 * u k) := by
    have hpow : Real.exp (-C₁ + u k) ^ 4 ≤ yj ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hyj_lb 4
    have hexp4 : Real.exp (-C₁ + u k) ^ 4 = Real.exp (-4 * C₁ + 4 * u k) := by
      rw [hexp_pow4]; congr 1; ring
    rw [hexp4] at hpow
    calc 1 / yj ^ 4 ≤ 1 / Real.exp (-4 * C₁ + 4 * u k) :=
          div_le_div_of_nonneg_left zero_le_one (Real.exp_pos _) hpow
      _ = Real.exp (4 * C₁ - 4 * u k) := by rw [one_div, ← Real.exp_neg]; congr 1; ring
  have hratio_le : yk / (yi * yj) ≤ Amax * Real.exp (-2 * u k) := by
    have hAi : 1 ≤ Real.cosh (l₀ i / 2) := Real.one_le_cosh _
    have hAj : 1 ≤ Real.cosh (l₀ j / 2) := Real.one_le_cosh _
    have hAk : Real.cosh (l₀ k / 2) ≤ Amax := hAmax k
    have hexp_eq : Real.exp (u i + u j) / (Real.exp (u j + u k) * Real.exp (u k + u i)) =
        Real.exp (-2 * u k) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    have hdiv_eq : yk / (yi * yj) =
        (Real.cosh (l₀ k / 2) / (Real.cosh (l₀ i / 2) * Real.cosh (l₀ j / 2))) *
          Real.exp (-2 * u k) := by
      dsimp only [yi, yj, yk]
      rw [← hexp_eq]
      field_simp [(Real.cosh_pos (l₀ i / 2)).ne', (Real.cosh_pos (l₀ j / 2)).ne',
        (Real.exp_pos (u j + u k)).ne', (Real.exp_pos (u k + u i)).ne']
    rw [hdiv_eq]
    have hcoeff : Real.cosh (l₀ k / 2) / (Real.cosh (l₀ i / 2) * Real.cosh (l₀ j / 2)) ≤ Amax := by
      calc Real.cosh (l₀ k / 2) / (Real.cosh (l₀ i / 2) * Real.cosh (l₀ j / 2))
          ≤ Real.cosh (l₀ k / 2) / 1 :=
            div_le_div_of_nonneg_left (Real.cosh_pos _).le zero_lt_one (by nlinarith)
        _ = Real.cosh (l₀ k / 2) := div_one _
        _ ≤ Amax := hAk
    exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
  have hAmax_pos : 0 < Amax := lt_of_lt_of_le (Real.cosh_pos _) (hAmax 0)
  have hratio_nn : 0 ≤ yk / (yi * yj) := by positivity
  have hrat2 : (yk / (yi * yj)) ^ 2 ≤ Amax ^ 2 * Real.exp (-4 * u k) := by
    calc (yk / (yi * yj)) ^ 2 ≤ (Amax * Real.exp (-2 * u k)) ^ 2 :=
          pow_le_pow_left₀ hratio_nn hratio_le 2
      _ = Amax ^ 2 * Real.exp (-4 * u k) := by
          rw [mul_pow, hexp_pow2]; congr 2; ring
  have hrat4 : (yk / (yi * yj)) ^ 4 ≤ Amax ^ 4 * Real.exp (-8 * u k) := by
    calc (yk / (yi * yj)) ^ 4 ≤ (Amax * Real.exp (-2 * u k)) ^ 4 :=
          pow_le_pow_left₀ hratio_nn hratio_le 4
      _ = Amax ^ 4 * Real.exp (-8 * u k) := by
          rw [mul_pow, hexp_pow4]; congr 2; ring
  refine hstep1.trans ?_
  have hfac_nn : 0 ≤ 1 / (4 * (1 - α⁻¹ ^ 2) ^ 2) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) hfac_nn

/-- Closedness of $K(\mathcal{W}(\tilde{l}))$ inside $\mathbb{R}^B_{>0}$ (properness of $K$):
every limit point of $K(\mathcal{W}(\tilde{l}))$ in $\mathbb{R}^B_{>0}$ lies in
$K(\mathcal{W}(\tilde{l}))$. -/
theorem isClosed_image_scaledCurvature_in_pos {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) :
    closure (T.scaledCurvature l_tilde '' T.admissibleSpace l_tilde) ∩ T.posCurvatureSpace ⊆
      T.scaledCurvature l_tilde '' T.admissibleSpace l_tilde := by
  rintro kstar ⟨hk_cl, hk_pos⟩
  obtain ⟨y, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.mp hk_cl
  choose w hw hKw using hy_mem
  have hKw_lim : Tendsto (fun m ↦ T.scaledCurvature l_tilde (w m)) atTop (𝓝 kstar) := by
    simpa only [hKw] using hy_lim
  have hε_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun i : T.BoundaryComp ↦ kstar i) :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ hk_pos i
  set kmin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : T.BoundaryComp ↦ kstar i)
  set kmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : T.BoundaryComp ↦ kstar i)
  have hball_mem : Metric.ball kstar (kmin / 2) ∈ 𝓝 kstar :=
    Metric.ball_mem_nhds kstar (half_pos hε_pos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hKw_lim.eventually hball_mem)
  have hbounds : ∀ m ≥ N, ∀ i : T.BoundaryComp,
      kmin / 2 ≤ T.scaledCurvature l_tilde (w m) i ∧
      T.scaledCurvature l_tilde (w m) i ≤ kmax + kmin / 2 := by
    intro m hm i
    have hdist : ‖T.scaledCurvature l_tilde (w m) - kstar‖ < kmin / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hN m hm
    have hcoord : |T.scaledCurvature l_tilde (w m) i - kstar i| < kmin / 2 :=
      lt_of_le_of_lt
        (by simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (T.scaledCurvature l_tilde (w m) - kstar) i)
        hdist
    have hge : kmin ≤ kstar i :=
      Finset.inf'_le (f := fun j : T.BoundaryComp ↦ kstar j) (Finset.mem_univ i)
    have hle : kstar i ≤ kmax :=
      Finset.le_sup' (f := fun j : T.BoundaryComp ↦ kstar j) (Finset.mem_univ i)
    rw [abs_lt] at hcoord
    exact ⟨by linarith, by linarith⟩
  set Mstar : ℝ := kmax + kmin / 2
  have hMstar_pos : 0 < Mstar := by
    have hkmax_ge : kmin ≤ kmax :=
      (Finset.inf'_le (f := fun j : T.BoundaryComp ↦ kstar j)
          (Finset.mem_univ (Classical.arbitrary _))).trans
        (Finset.le_sup' (f := fun j : T.BoundaryComp ↦ kstar j) (Finset.mem_univ _))
    dsimp only [Mstar]
    linarith
  have hmargin_each : ∀ e : T.RedEdge, ∃ δ > 0, ∀ m ≥ N,
      -Real.log (Real.cosh (l_tilde e / 2)) + δ ≤ T.edgeWeight (w m) e := by
    intro e
    obtain ⟨δ, hδ_pos, hδ⟩ := T.exists_pos_lt_scaledCurvature_of_edgeWeight_lt hl e Mstar
    refine ⟨δ, hδ_pos, fun m hm ↦ ?_⟩
    by_contra! hlt
    obtain ⟨f, k, hfk⟩ := T.exists_hexEdge_eq e
    have hi : T.hexCorner f (triNext k) ∈ T.edgeEnds e := by
      rw [← hfk, T.edgeEnds_hexEdge]; simp
    have hgt := hδ (w m) (hw m) hlt (T.hexCorner f (triNext k)) hi
    have hle := (hbounds m hm (T.hexCorner f (triNext k))).2
    dsimp only [Mstar] at hgt
    linarith
  choose δe hδe_pos hδe using hmargin_each
  set δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δe
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun e _ ↦ hδe_pos e
  have hmargin : ∀ m ≥ N, ∀ e : T.RedEdge,
      -Real.log (Real.cosh (l_tilde e / 2)) + δ ≤ T.edgeWeight (w m) e := fun m hm e ↦ by
    have hle : δ ≤ δe e := Finset.inf'_le (f := δe) (Finset.mem_univ e)
    linarith [hδe e m hm]
  set Amax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun e : T.RedEdge ↦ Real.cosh (l_tilde e / 2))
  have hAmax_ge : ∀ e : T.RedEdge, Real.cosh (l_tilde e / 2) ≤ Amax := fun e ↦
    Finset.le_sup' (f := fun e' : T.RedEdge ↦ Real.cosh (l_tilde e' / 2)) (Finset.mem_univ e)
  have hAmax_pos : 1 ≤ Amax :=
    (Real.one_le_cosh _).trans (hAmax_ge (Classical.arbitrary T.RedEdge))
  set C₁ : ℝ := max 0 ((1 / 4 : ℝ) * Real.log (4 * Amax ^ 4 * Real.cosh Mstar))
  have hw_lower : ∀ m ≥ N, ∀ i : T.BoundaryComp, -C₁ ≤ w m i := by
    intro m hm i
    obtain ⟨f, k, hfk⟩ := T.exists_hexCorner_eq i
    have hu_adm := T.isHexAdmissible_of_mem_admissibleSpace (hw m) f
    have harc_le : hexScaledArc (T.hexFaceLengths l_tilde f) (fun a ↦ w m (T.hexCorner f a)) k ≤
        Mstar := by
      rw [← T.hexFaceCornerArc_vertexScale (hw m) f k]
      have hle := T.hexFaceCornerArc_le_combCurvature (T.isDiscreteMetric_vertexScale (hw m)) f k
      rw [hfk] at hle
      exact hle.trans (by simpa [scaledCurvature_apply, scaledCurvatureVec_apply] using
        (hbounds m hm i).2)
    have hcosh_le : hexCosArc (hexCoshLen (T.hexFaceLengths l_tilde f)
        (fun a ↦ w m (T.hexCorner f a))) k ≤ Real.cosh Mstar := by
      have hc := cosh_hexArc (one_lt_hexCoshLen hu_adm) k
      rw [← hexScaledArc_def] at hc
      rw [← hc]
      exact Real.cosh_le_cosh.mpr (by
        rw [abs_of_pos (hexScaledArc_pos hu_adm k), abs_of_pos hMstar_pos]; exact harc_le)
    have hlb := lower_bound_hexCosArc_of_admissible hu_adm k
    rw [hfk] at hlb
    have hcoeff_ge : 1 / (4 * Amax ^ 4) ≤
        Real.cosh (T.hexFaceLengths l_tilde f k / 2) ^ 2 /
          (4 * Real.cosh (T.hexFaceLengths l_tilde f (triNext k) / 2) ^ 2 *
            Real.cosh (T.hexFaceLengths l_tilde f (triPrev k) / 2) ^ 2) := by
      have h1 : 1 ≤ Real.cosh (T.hexFaceLengths l_tilde f k / 2) ^ 2 := by
        have := Real.one_le_cosh (T.hexFaceLengths l_tilde f k / 2); nlinarith
      have h2 : Real.cosh (T.hexFaceLengths l_tilde f (triNext k) / 2) ≤ Amax := by
        rw [T.hexFaceLengths_apply]; exact hAmax_ge _
      have h3 : Real.cosh (T.hexFaceLengths l_tilde f (triPrev k) / 2) ≤ Amax := by
        rw [T.hexFaceLengths_apply]; exact hAmax_ge _
      have hden : 4 * Real.cosh (T.hexFaceLengths l_tilde f (triNext k) / 2) ^ 2 *
            Real.cosh (T.hexFaceLengths l_tilde f (triPrev k) / 2) ^ 2 ≤ 4 * Amax ^ 4 := by
        have hp1 : Real.cosh (T.hexFaceLengths l_tilde f (triNext k) / 2) ^ 2 ≤ Amax ^ 2 :=
          pow_le_pow_left₀ (Real.cosh_pos _).le h2 2
        have hp2 : Real.cosh (T.hexFaceLengths l_tilde f (triPrev k) / 2) ^ 2 ≤ Amax ^ 2 :=
          pow_le_pow_left₀ (Real.cosh_pos _).le h3 2
        have hmul : Real.cosh (T.hexFaceLengths l_tilde f (triNext k) / 2) ^ 2 *
            Real.cosh (T.hexFaceLengths l_tilde f (triPrev k) / 2) ^ 2 ≤ Amax ^ 2 * Amax ^ 2 :=
          mul_le_mul hp1 hp2 (sq_nonneg _) (by positivity)
        linarith [show Amax ^ 2 * Amax ^ 2 = Amax ^ 4 by ring]
      have hden_pos : 0 < 4 * Real.cosh (T.hexFaceLengths l_tilde f (triNext k) / 2) ^ 2 *
            Real.cosh (T.hexFaceLengths l_tilde f (triPrev k) / 2) ^ 2 := by positivity
      calc 1 / (4 * Amax ^ 4)
          ≤ 1 / (4 * Real.cosh (T.hexFaceLengths l_tilde f (triNext k) / 2) ^ 2 *
              Real.cosh (T.hexFaceLengths l_tilde f (triPrev k) / 2) ^ 2) :=
            div_le_div_of_nonneg_left zero_le_one hden_pos hden
        _ ≤ Real.cosh (T.hexFaceLengths l_tilde f k / 2) ^ 2 /
            (4 * Real.cosh (T.hexFaceLengths l_tilde f (triNext k) / 2) ^ 2 *
              Real.cosh (T.hexFaceLengths l_tilde f (triPrev k) / 2) ^ 2) :=
            div_le_div_of_nonneg_right h1 hden_pos.le
    have hexp_lt : Real.exp (-4 * w m i) ≤ 4 * Amax ^ 4 * Real.cosh Mstar := by
      have hmul := mul_le_mul_of_nonneg_right hcoeff_ge (Real.exp_pos (-4 * w m i)).le
      have hcomb : (1 / (4 * Amax ^ 4)) * Real.exp (-4 * w m i) ≤ Real.cosh Mstar :=
        hmul.trans (hlb.le.trans hcosh_le)
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Amax ^ 4)] at hcomb
      linarith
    have hlog : -4 * w m i ≤ Real.log (4 * Amax ^ 4 * Real.cosh Mstar) := by
      have hpos : 0 < 4 * Amax ^ 4 * Real.cosh Mstar := by positivity [Real.cosh_pos Mstar]
      rw [← Real.exp_le_exp, Real.exp_log hpos]
      exact hexp_lt
    have hC1_ge : (1 / 4 : ℝ) * Real.log (4 * Amax ^ 4 * Real.cosh Mstar) ≤ C₁ := le_max_right _ _
    linarith
  set α : ℝ := Real.exp δ
  have hα : 1 < α := Real.one_lt_exp_iff.mpr hδ_pos
  have hη_pos : 0 < 1 - α⁻¹ ^ 2 := by
    have hinv : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
    have hinv_pos : 0 < α⁻¹ := inv_pos.mpr (by linarith)
    nlinarith
  set nF : ℝ := (3 * Fintype.card T.surface.Face : ℝ)
  have hnF_pos : 0 < nF := by
    have hc : 0 < Fintype.card T.surface.Face := Fintype.card_pos
    positivity
  set Bconst : ℝ := (1 / (4 * (1 - α⁻¹ ^ 2) ^ 2)) *
    (2 * Real.exp (4 * C₁) + Amax ^ 4 + 4 * Amax ^ 2)
  have hBconst_pos : 0 < Bconst := by positivity
  set C₂ : ℝ := max 0 ((1 / 4 : ℝ) * Real.log (Bconst * (2 * nF / kmin) ^ 2 + 1))
  have hw_upper : ∀ m ≥ N, ∀ i : T.BoundaryComp, w m i ≤ C₂ := by
    intro m hm i
    by_contra! hgt
    have hw_pos : 0 < w m i := lt_of_le_of_lt (le_max_left _ _) hgt
    have hexp_ge : Bconst * (2 * nF / kmin) ^ 2 + 1 < Real.exp (4 * w m i) := by
      have h1 : (1 / 4 : ℝ) * Real.log (Bconst * (2 * nF / kmin) ^ 2 + 1) < w m i :=
        lt_of_le_of_lt (le_max_right _ _) hgt
      have h2 : Real.log (Bconst * (2 * nF / kmin) ^ 2 + 1) < 4 * w m i := by linarith
      have hpos : 0 < Bconst * (2 * nF / kmin) ^ 2 + 1 := by positivity
      rw [← Real.exp_lt_exp, Real.exp_log hpos] at h2
      exact h2
    have hcorner_lt : ∀ (f : T.surface.Face) (k : Fin 3), T.hexCorner f k = i →
        T.hexFaceCornerArc (T.vertexScale l_tilde (w m)) f k < kmin / (2 * nF) := by
      intro f k hfk
      rw [T.hexFaceCornerArc_vertexScale (hw m) f k]
      have hy_ge : ∀ a : Fin 3, α ≤
          Real.exp (w m (T.hexCorner f (triNext a)) + w m (T.hexCorner f (triPrev a))) *
            Real.cosh (T.hexFaceLengths l_tilde f a / 2) := by
        intro a
        have hm_a := hmargin m hm (T.hexEdge f a)
        rw [T.edgeWeight_hexEdge] at hm_a
        have hcosh : 0 < Real.cosh (l_tilde (T.hexEdge f a) / 2) := Real.cosh_pos _
        have hexp_le := Real.exp_le_exp.mpr hm_a
        rw [Real.exp_add, Real.exp_neg, Real.exp_log hcosh] at hexp_le
        have hmul := mul_le_mul_of_nonneg_right hexp_le hcosh.le
        have hcancel : (Real.cosh (l_tilde (T.hexEdge f a) / 2))⁻¹ * Real.exp δ *
            Real.cosh (l_tilde (T.hexEdge f a) / 2) = Real.exp δ := by
          field_simp [hcosh.ne']
        rw [hcancel] at hmul
        simpa [α, hexFaceLengths_apply] using hmul
      have hAmax_f : ∀ a : Fin 3, Real.cosh (T.hexFaceLengths l_tilde f a / 2) ≤ Amax := by
        intro a; rw [T.hexFaceLengths_apply]; exact hAmax_ge _
      have hsinh := upper_bound_sinh_sq_hexScaledArc
        (l₀ := T.hexFaceLengths l_tilde f) (u := fun a ↦ w m (T.hexCorner f a))
        hα hy_ge (fun a ↦ hw_lower m hm _) hAmax_f k
      rw [hfk] at hsinh
      have he8_le : Real.exp (-8 * w m i) ≤ Real.exp (-4 * w m i) :=
        Real.exp_le_exp.mpr (by linarith)
      have hsplit : 2 * Real.exp (4 * C₁ - 4 * w m i) + Amax ^ 4 * Real.exp (-8 * w m i) +
            4 * Amax ^ 2 * Real.exp (-4 * w m i) ≤
          (2 * Real.exp (4 * C₁) + Amax ^ 4 + 4 * Amax ^ 2) * Real.exp (-4 * w m i) := by
        have hsub : Real.exp (4 * C₁ - 4 * w m i) = Real.exp (4 * C₁) * Real.exp (-4 * w m i) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsub]
        have hA4 : 0 ≤ Amax ^ 4 := by positivity
        nlinarith
      have hsq_le : Real.sinh (hexScaledArc (T.hexFaceLengths l_tilde f)
          (fun a ↦ w m (T.hexCorner f a)) k) ^ 2 ≤ Bconst * Real.exp (-4 * w m i) := by
        refine hsinh.trans ?_
        have hfac_nn : 0 ≤ 1 / (4 * (1 - α⁻¹ ^ 2) ^ 2) := by positivity
        calc (1 / (4 * (1 - α⁻¹ ^ 2) ^ 2)) *
              (2 * Real.exp (4 * C₁ - 4 * w m i) + Amax ^ 4 * Real.exp (-8 * w m i) +
                4 * Amax ^ 2 * Real.exp (-4 * w m i))
            ≤ (1 / (4 * (1 - α⁻¹ ^ 2) ^ 2)) *
              ((2 * Real.exp (4 * C₁) + Amax ^ 4 + 4 * Amax ^ 2) * Real.exp (-4 * w m i)) :=
              mul_le_mul_of_nonneg_left hsplit hfac_nn
          _ = Bconst * Real.exp (-4 * w m i) := by simp only [Bconst]; ring
      have hsq_lt : Bconst * Real.exp (-4 * w m i) < (kmin / (2 * nF)) ^ 2 := by
        have hneg : Real.exp (-4 * w m i) = (Real.exp (4 * w m i))⁻¹ := by
          rw [show -4 * w m i = -(4 * w m i) by ring, Real.exp_neg]
        rw [hneg, mul_inv_lt_iff₀ (Real.exp_pos _)]
        have hinv_eq : (kmin / (2 * nF)) ^ 2 * (2 * nF / kmin) ^ 2 = 1 := by
          field_simp [hε_pos.ne', hnF_pos.ne']
        have hmul_lt : Bconst < (kmin / (2 * nF)) ^ 2 * Real.exp (4 * w m i) := by
          have h1 : Bconst * (2 * nF / kmin) ^ 2 < Real.exp (4 * w m i) := by linarith
          have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < (kmin / (2 * nF)) ^ 2)
          calc Bconst = (kmin / (2 * nF)) ^ 2 * (Bconst * (2 * nF / kmin) ^ 2) := by
                calc Bconst = 1 * Bconst := (one_mul _).symm
                  _ = ((kmin / (2 * nF)) ^ 2 * (2 * nF / kmin) ^ 2) * Bconst := by rw [hinv_eq]
                  _ = (kmin / (2 * nF)) ^ 2 * (Bconst * (2 * nF / kmin) ^ 2) := by ring
            _ < (kmin / (2 * nF)) ^ 2 * Real.exp (4 * w m i) := h2
        linarith
      have harc_pos := hexScaledArc_pos (T.isHexAdmissible_of_mem_admissibleSpace (hw m) f) k
      have hle_sinh := self_le_sinh_of_nonneg harc_pos.le
      have harc_sq : hexScaledArc (T.hexFaceLengths l_tilde f)
          (fun a ↦ w m (T.hexCorner f a)) k ^ 2 < (kmin / (2 * nF)) ^ 2 :=
        (pow_le_pow_left₀ harc_pos.le hle_sinh 2).trans_lt (hsq_le.trans_lt hsq_lt)
      nlinarith [show 0 < kmin / (2 * nF) by positivity]
    have hK_lt : T.scaledCurvature l_tilde (w m) i < kmin / 2 := by
      rw [scaledCurvature_apply, combCurvature_def]
      have hterm : ∀ f : T.surface.Face, ∀ k : Fin 3,
          (if T.hexCorner f k = i then T.hexFaceCornerArc (T.vertexScale l_tilde (w m)) f k
            else 0) < kmin / (2 * nF) := by
        intro f k
        split_ifs with hfk
        · exact hcorner_lt f k hfk
        · positivity
      have hsum_f : ∀ f : T.surface.Face,
          ∑ k : Fin 3, (if T.hexCorner f k = i then
            T.hexFaceCornerArc (T.vertexScale l_tilde (w m)) f k else 0) <
            ∑ _ : Fin 3, (kmin / (2 * nF)) :=
        fun f ↦ Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hterm f k
      have hsum_all := Finset.sum_lt_sum_of_nonempty
        (Finset.univ_nonempty (α := T.surface.Face)) fun f _ ↦ hsum_f f
      have hrhs : (∑ _ : T.surface.Face, ∑ _ : Fin 3, (kmin / (2 * nF))) = kmin / 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nF]
        field_simp [hnF_pos.ne']
        ring
      rwa [hrhs] at hsum_all
    linarith [(hbounds m hm i).1]
  set R : ℝ := Real.sqrt (Fintype.card T.BoundaryComp) * max C₁ C₂
  have hnorm_le : ∀ m ≥ N, ‖w m‖ ≤ R := by
    intro m hm
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ i : T.BoundaryComp, ‖w m i‖ ^ 2 ≤
        Fintype.card T.BoundaryComp * (max C₁ C₂) ^ 2 := by
      calc ∑ i : T.BoundaryComp, ‖w m i‖ ^ 2
          ≤ ∑ _ : T.BoundaryComp, (max C₁ C₂) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hlo := hw_lower m hm i
            have hhi := hw_upper m hm i
            have habs : |w m i| ≤ max C₁ C₂ :=
              abs_le.mpr ⟨by linarith [le_max_left C₁ C₂], hhi.trans (le_max_right C₁ C₂)⟩
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = Fintype.card T.BoundaryComp * (max C₁ C₂) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hmax_nn : 0 ≤ max C₁ C₂ := le_trans (le_max_left 0 _) (le_max_left C₁ C₂)
    calc Real.sqrt (∑ i : T.BoundaryComp, ‖w m i‖ ^ 2)
        ≤ Real.sqrt (Fintype.card T.BoundaryComp * (max C₁ C₂) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = R := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hmax_nn]
  obtain ⟨hK_comp, hK_sub⟩ := T.isCompact_trappingBox l_tilde R hδ_pos
  have hmem_box : ∀ m : ℕ, w (m + N) ∈
      {x : EuclideanSpace ℝ T.BoundaryComp |
        ‖x‖ ≤ R ∧ ∀ e : T.RedEdge, -Real.log (Real.cosh (l_tilde e / 2)) + δ ≤ T.edgeWeight x e} :=
    fun m ↦ ⟨hnorm_le (m + N) (Nat.le_add_left N m), hmargin (m + N) (Nat.le_add_left N m)⟩
  obtain ⟨wstar, hwstar_box, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hmem_box
  have hwstar_adm : wstar ∈ T.admissibleSpace l_tilde := hK_sub hwstar_box
  have hK_cont : ContinuousAt (T.scaledCurvature l_tilde) wstar :=
    ((T.contDiffOn_scaledCurvature l_tilde).continuousOn.continuousAt
      ((T.isOpen_admissibleSpace l_tilde).mem_nhds hwstar_adm))
  have hlim1 : Tendsto (fun m ↦ T.scaledCurvature l_tilde (w (φ m + N))) atTop
      (𝓝 (T.scaledCurvature l_tilde wstar)) := hK_cont.tendsto.comp hφ_lim
  have hlim2 : Tendsto (fun m ↦ T.scaledCurvature l_tilde (w (φ m + N))) atTop (𝓝 kstar) :=
    hKw_lim.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
  have hEq : T.scaledCurvature l_tilde wstar = kstar := tendsto_nhds_unique hlim1 hlim2
  exact ⟨wstar, hwstar_adm, hEq⟩

/-- Surjectivity of $K : \mathcal{W}(\tilde{l}) \to \mathbb{R}^B_{>0}$ (Guo Theorem part (3)). -/
theorem surjOn_scaledCurvature {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde) :
    SurjOn (T.scaledCurvature l_tilde) (T.admissibleSpace l_tilde) T.posCurvatureSpace := by
  let I : Set (EuclideanSpace ℝ T.BoundaryComp) :=
    T.scaledCurvature l_tilde '' T.admissibleSpace l_tilde
  have hI_open : IsOpen I := T.isOpen_image_scaledCurvature l_tilde
  have hI_ne : (T.posCurvatureSpace ∩ I).Nonempty :=
    ⟨T.scaledCurvature l_tilde 0,
      T.mapsTo_scaledCurvature l_tilde (T.zero_mem_admissibleSpace hl),
      ⟨0, T.zero_mem_admissibleSpace hl, rfl⟩⟩
  have hcompl_open : IsOpen (closure I)ᶜ := isClosed_closure.isOpen_compl
  have hcover : T.posCurvatureSpace ⊆ I ∪ (closure I)ᶜ := fun k hk ↦ by
    by_cases hcl : k ∈ closure I
    · exact Or.inl (T.isClosed_image_scaledCurvature_in_pos hl ⟨hcl, hk⟩)
    · exact Or.inr hcl
  have hdisj : T.posCurvatureSpace ∩ (I ∩ (closure I)ᶜ) = ∅ := by
    ext k; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ hkI hnot; exact hnot (subset_closure hkI)
  have hne_compl : ¬ (T.posCurvatureSpace ∩ (closure I)ᶜ).Nonempty := fun hne ↦ by
    have h := T.isPreconnected_posCurvatureSpace I (closure I)ᶜ hI_open hcompl_open hcover hI_ne hne
    rw [hdisj] at h
    exact Set.not_nonempty_empty h
  intro k hk
  by_contra hnotI
  have hnotcl : k ∉ closure I := fun hcl ↦
    hnotI (T.isClosed_image_scaledCurvature_in_pos hl ⟨hcl, hk⟩)
  exact hne_compl ⟨k, hk, hnotcl⟩

/-- Bijectivity of $K : \mathcal{W}(\tilde{l}) \to \mathbb{R}^B_{>0}$. -/
theorem scaledCurvature_bijective_on {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde) :
    BijOn (T.scaledCurvature l_tilde) (T.admissibleSpace l_tilde) T.posCurvatureSpace :=
  ⟨T.mapsTo_scaledCurvature l_tilde, T.injOn_scaledCurvature l_tilde,
    T.surjOn_scaledCurvature hl⟩

/-- For any prescribed positive boundary lengths $\bar{K} \in \mathbb{R}^B_{>0}$, there exists a
unique admissible conformal factor $\bar{w} \in \mathcal{W}(\tilde{l})$ with
$K(\bar{w}) = \bar{K}$. -/
theorem existsUnique_scaledCurvature_eq {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) {kbar : EuclideanSpace ℝ T.BoundaryComp}
    (hkbar : kbar ∈ T.posCurvatureSpace) :
    ∃! w : EuclideanSpace ℝ T.BoundaryComp,
      w ∈ T.admissibleSpace l_tilde ∧ T.scaledCurvature l_tilde w = kbar := by
  obtain ⟨w, hw, hKw⟩ := T.surjOn_scaledCurvature hl hkbar
  exact ⟨w, ⟨hw, hKw⟩, fun w' ⟨hw', hKw'⟩ ↦
    T.injOn_scaledCurvature l_tilde hw' hw (hKw'.trans hKw.symm)⟩

/-- Global $C^\infty$ diffeomorphism $K : \mathcal{W}(\tilde{l}) \to \mathbb{R}^B_{>0}$ realized as
an `OpenPartialHomeomorph` whose forward and inverse maps are both $C^\infty$. -/
noncomputable def scaledCurvatureDiffeo {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) :
    OpenPartialHomeomorph (EuclideanSpace ℝ T.BoundaryComp) (EuclideanSpace ℝ T.BoundaryComp) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((T.scaledCurvature_bijective_on hl).toPartialEquiv (T.scaledCurvature l_tilde)
      (T.admissibleSpace l_tilde) T.posCurvatureSpace)
    (T.contDiffOn_scaledCurvature l_tilde).continuousOn
    (by
      intro U hU_open
      obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU_open
      have hU' : IsOpen (V ∩ T.admissibleSpace l_tilde) :=
        hV_open.inter (T.isOpen_admissibleSpace l_tilde)
      have himg : (T.admissibleSpace l_tilde).domRestrict (T.scaledCurvature l_tilde) ''
          ((Subtype.val : T.admissibleSpace l_tilde → EuclideanSpace ℝ T.BoundaryComp) ⁻¹' V) =
          T.scaledCurvature l_tilde '' (V ∩ T.admissibleSpace l_tilde) := by
        ext y
        simp only [mem_image, Set.mem_preimage, mem_inter_iff, Subtype.exists]
        exact ⟨fun ⟨w, hw, hwV, hy⟩ ↦ ⟨w, ⟨hwV, hw⟩, hy⟩,
          fun ⟨w, ⟨hwV, hw⟩, hy⟩ ↦ ⟨w, hw, hwV, hy⟩⟩
      change IsOpen ((T.admissibleSpace l_tilde).domRestrict (T.scaledCurvature l_tilde) ''
        ((Subtype.val : T.admissibleSpace l_tilde → EuclideanSpace ℝ T.BoundaryComp) ⁻¹' V))
      rw [himg, isOpen_iff_mem_nhds]
      rintro _ ⟨w, ⟨hwV, hw⟩, rfl⟩
      obtain ⟨e, he⟩ := T.discreteLaplacianCLM_isInvertible hw
      have he' : (e : EuclideanSpace ℝ T.BoundaryComp →L[ℝ] EuclideanSpace ℝ T.BoundaryComp) =
          fderiv ℝ (T.scaledCurvature l_tilde) w :=
        he.trans (T.hasFDerivAt_scaledCurvature hw).fderiv.symm
      obtain ⟨Θ, hΘ, hwΘ, -, -⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
        (n := (∞ : WithTop ℕ∞)) ((T.contDiffOn_scaledCurvature l_tilde).of_le le_top)
        (T.isOpen_admissibleSpace l_tilde) hw (by simp) he'
      let Θ' := Θ.restrOpen (V ∩ T.admissibleSpace l_tilde) hU'
      have hwΘ' : w ∈ Θ'.source := ⟨hwΘ, hwV, hw⟩
      have hmem : T.scaledCurvature l_tilde w ∈ Θ'.target := by
        have h := Θ'.map_source hwΘ'
        simpa [Θ', hΘ] using h
      have hsub_img : Θ'.target ⊆ T.scaledCurvature l_tilde '' (V ∩ T.admissibleSpace l_tilde) := by
        intro y hy
        refine ⟨Θ'.symm y, (Θ'.map_target hy).2, ?_⟩
        have hr := Θ'.right_inv hy
        simpa [Θ', hΘ] using hr
      exact Filter.mem_of_superset (Θ'.open_target.mem_nhds hmem) hsub_img)
    (T.isOpen_admissibleSpace l_tilde)

@[simp]
theorem scaledCurvatureDiffeo_source {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde) :
    (T.scaledCurvatureDiffeo hl).source = T.admissibleSpace l_tilde := by rfl

@[simp]
theorem scaledCurvatureDiffeo_target {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde) :
    (T.scaledCurvatureDiffeo hl).target = T.posCurvatureSpace := by rfl

@[simp]
theorem scaledCurvatureDiffeo_apply {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde)
    (w : EuclideanSpace ℝ T.BoundaryComp) :
    T.scaledCurvatureDiffeo hl w = T.scaledCurvature l_tilde w := by rfl

/-- The forward curvature diffeomorphism `T.scaledCurvatureDiffeo hl` is $C^\infty$ on the
admissible space $\mathcal{W}(\tilde{l})$. -/
theorem contDiffOn_scaledCurvatureDiffeo {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) :
    ContDiffOn ℝ ∞ (T.scaledCurvatureDiffeo hl) (T.admissibleSpace l_tilde) :=
  ((T.contDiffOn_scaledCurvature l_tilde).of_le le_top).congr fun _ _ ↦ rfl

/-- The inverse of `T.scaledCurvatureDiffeo hl` is $C^\infty$ on the positive curvature cone
$\mathbb{R}^B_{>0}$. -/
theorem contDiffOn_scaledCurvatureDiffeo_symm {l_tilde : T.RedEdge → ℝ}
    (hl : T.IsDiscreteMetric l_tilde) :
    ContDiffOn ℝ ∞ (T.scaledCurvatureDiffeo hl).symm T.posCurvatureSpace := by
  have hinv : ∀ w ∈ (T.scaledCurvatureDiffeo hl).source,
      (fderiv ℝ (T.scaledCurvatureDiffeo hl) w).IsInvertible := by
    intro w hw
    have hw' : w ∈ T.admissibleSpace l_tilde := by
      rwa [T.scaledCurvatureDiffeo_source hl] at hw
    have hfd : fderiv ℝ (T.scaledCurvatureDiffeo hl) w = T.discreteLaplacianCLM l_tilde w := by
      have heq : (T.scaledCurvatureDiffeo hl : EuclideanSpace ℝ T.BoundaryComp →
          EuclideanSpace ℝ T.BoundaryComp) = T.scaledCurvature l_tilde :=
        funext (T.scaledCurvatureDiffeo_apply hl)
      rw [heq]
      exact (T.hasFDerivAt_scaledCurvature hw').fderiv
    rw [hfd]
    exact T.discreteLaplacianCLM_isInvertible hw'
  have hsrc : ContDiffOn ℝ ∞ (T.scaledCurvatureDiffeo hl) (T.scaledCurvatureDiffeo hl).source := by
    rw [T.scaledCurvatureDiffeo_source hl]
    exact T.contDiffOn_scaledCurvatureDiffeo hl
  have hres := OpenPartialHomeomorph.contDiffOn_symm_of_isInvertible_fderiv
    (T.scaledCurvatureDiffeo hl) hsrc hinv
  rwa [T.scaledCurvatureDiffeo_target hl] at hres

/-- **Guo's Theorem**: for any ideally triangulated surface with boundary $(\Sigma, \mathcal{T})$
and discrete hyperbolic metric $\tilde{l} \in \mathbb{R}^E_{>0}$:
1. the admissible space $\mathcal{W}(\tilde{l})$ is an open convex polytope equal to
   $\bigcap_{e \in E} \{w \mid w_i + w_j > -\ln\cosh(\tilde{l}_e/2)\}$;
2. the discrete Laplace operator $\Delta = (\partial K_i / \partial w_j)$ is symmetric and
   strictly negative definite on $\mathcal{W}(\tilde{l})$;
3. the generalized combinatorial curvature map $K : \mathcal{W}(\tilde{l}) \to \mathbb{R}^B_{>0}$
   is a global $C^\infty$ diffeomorphism. -/
theorem guo_theorem {l_tilde : T.RedEdge → ℝ} (hl : T.IsDiscreteMetric l_tilde) :
    (Convex ℝ (T.admissibleSpace l_tilde) ∧ IsOpen (T.admissibleSpace l_tilde) ∧
      T.admissibleSpace l_tilde =
        ⋂ e : T.RedEdge, {w | -Real.log (Real.cosh (l_tilde e / 2)) < T.edgeWeight w e}) ∧
    (∀ w ∈ T.admissibleSpace l_tilde,
      (T.discreteLaplacian l_tilde w).IsSymm ∧ (-T.discreteLaplacian l_tilde w).PosDef) ∧
    (∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ T.BoundaryComp)
        (EuclideanSpace ℝ T.BoundaryComp),
      Φ.source = T.admissibleSpace l_tilde ∧
      Φ.target = T.posCurvatureSpace ∧
      (∀ w ∈ T.admissibleSpace l_tilde, Φ w = T.scaledCurvature l_tilde w) ∧
      ContDiffOn ℝ ∞ Φ (T.admissibleSpace l_tilde) ∧
      ContDiffOn ℝ ∞ Φ.symm T.posCurvatureSpace) :=
  ⟨⟨T.convex_admissibleSpace l_tilde, T.isOpen_admissibleSpace l_tilde,
      T.admissibleSpace_eq_iInter l_tilde⟩,
    fun w hw ↦ ⟨T.discreteLaplacian_isSymm l_tilde w, T.neg_discreteLaplacian_posDef hw⟩,
    ⟨T.scaledCurvatureDiffeo hl, T.scaledCurvatureDiffeo_source hl,
      T.scaledCurvatureDiffeo_target hl, fun w _ ↦ T.scaledCurvatureDiffeo_apply hl w,
      T.contDiffOn_scaledCurvatureDiffeo hl, T.contDiffOn_scaledCurvatureDiffeo_symm hl⟩⟩

end IdealTriangulation

end Papers.arxiv_2110_01142

end

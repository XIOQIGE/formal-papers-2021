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
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Pseudo-Riemannian Bianchi Identities, Einstein Constancy, and Parallel Tensor Propagation

Differential curvature and tensor calculus for smooth nondegenerate pseudo-Riemannian metrics
`g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)` of arbitrary signature,
formalized under standard Lean axioms without positivity assumptions:

1. **Smoothness and differential of scalar curvature**: smoothness of `g.scalarCurvature`,
   commutation of `metricTrace` with covariant differentiation of any differentiable bilinear form
   field, and the specialization `tr_g(∇_v Ric) = dR(v)`.
2. **Differentiated curvature symmetries and contracted second Bianchi identities**: pair-swap
   symmetry of the metric-lowered `∇R`, the dual-basis contracted second Bianchi identity, and the
   twice-contracted second Bianchi identity `2 div_g Ric = dR`.
3. **Pseudo-Riemannian Einstein constancy**: vanishing differential and constancy on open
   preconnected subsets (and globally on preconnected manifolds) of the proportionality factor `a`
   whenever `Ric = a g` in dimension `n ≠ 2`.
4. **Ricci commutation identity for `∇² Ric`**: the commutator `(∇_H ∇_W - ∇_W ∇_H) Ric(Y, Z)`
   expressed in terms of the curvature tensor acting on `Y` and `Z`.
5. **Propagation of parallel bilinear tensor fields**: a smooth bilinear tensor field with
   vanishing covariant derivative on a connected open set that vanishes at one point vanishes
   identically on that open set (holding for arbitrary `ModelWithCorners ℝ E H`, with or without
   boundary or corners).

## Main declarations

- `Papers.arxiv_2107_05389.contMDiff_ricciTensor_clm` and
  `Papers.arxiv_2107_05389.contMDiff_scalarCurvature`: smoothness of the bundled Ricci tensor and
  of pseudo-Riemannian scalar curvature (plus `contMDiff_scalarCurvature_of_cov`).
- `Papers.arxiv_2107_05389.metricTrace_derivBilinearTensor_eq_mvfderiv_metricTrace` and
  `Papers.arxiv_2107_05389.metricTrace_derivRicciTensor_eq_mvfderiv_scalarCurvature`.
- `Papers.arxiv_2107_05389.apply_derivCurvatureTensor_swap_pairs`,
  `Papers.arxiv_2107_05389.sum_dualBasis_apply_derivCurvatureTensor_eq_sub`,
  `Papers.arxiv_2107_05389.two_mul_sum_dualBasis_derivRicciTensor_eq_mvfderiv_scalarCurvature`,
  and `Papers.arxiv_2107_05389.two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature`.
- `Papers.arxiv_2107_05389.mfderiv_eq_zero_of_eventually_ricciTensor_eq_smul`,
  `Papers.arxiv_2107_05389.eq_of_isOpen_isPreconnected_ricciTensor_eq_smul`, and
  `Papers.arxiv_2107_05389.eq_of_ricciTensor_eq_smul`.
- `Papers.arxiv_2107_05389.secondDerivRicci_sub_swap`.
- `Papers.arxiv_2107_05389.eq_zero_of_isOpen_isPreconnected_derivBilinearTensor_eq_zero`,
  `eq_zero_of_isOpen_isPreconnected_leviCivita_derivBilinearTensor_eq_zero`, and
  `ricciTensor_eq_zero_of_isOpen_isPreconnected_derivRicciTensor_eq_zero`.

## Source correspondence

`main.tex` (`arXiv:2107.05389v1`), Section 2: differential Bianchi
contractions underlying Eqs. (3), (4), (5), the Einstein constancy step in Theorem 1.1, the second
covariant derivative Ricci commutation identity on lines 274--275, and uniqueness of parallel
bilinear forms on connected open sets.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Set TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2107_05389

/-! ### 1. Smoothness of Scalar Curvature and Derivative of Metric Traces -/

section ScalarCurvatureAndTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Every Levi-Civita connection `g.leviCivitaConnection` of a smooth nondegenerate metric `g` is a
smooth (`C^∞`) covariant derivative on `TangentSpace I`. -/
local instance instContMDiffLeviCivita
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- The Ricci tensor of a smooth connection on a finite-dimensional Hausdorff smooth manifold lifts
to a smooth (`C^∞`) section of the bundle of continuous bilinear forms on `TangentSpace I`. -/
theorem contMDiff_ricciTensor_clm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (cov.ricciTensor x).toContinuousBilinearMap) := by
  let _ : ∀ x : M, NormedAddCommGroup (TangentSpace I x) :=
    fun _ ↦ inferInstanceAs (NormedAddCommGroup E)
  let _ : ∀ x : M, NormedSpace ℝ (TangentSpace I x) :=
    fun _ ↦ inferInstanceAs (NormedSpace ℝ E)
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2
  intro X hX
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2
  intro Y hY x
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  simpa [Trivial.eq_trivialization, LinearMap.toContinuousBilinearMap_apply] using
    cov.contMDiffAt_ricciTensor_apply (hX x) (hY x)

/-- For any smooth nondegenerate metric `g` and any smooth connection `cov` on the tangent bundle,
the pseudo-Riemannian scalar curvature `g.scalarCurvature cov` is smooth (`C^∞`). -/
theorem contMDiff_scalarCurvature_of_cov
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiff I 𝓘(ℝ) ∞ (g.scalarCurvature cov) := by
  have hRic := contMDiff_ricciTensor_clm (I := I) (M := M) cov
  intro x
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E _ x
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) b hx
  have hsharp (i : Fin (Module.finrank ℝ E)) :
      CMDiff ∞ (T% (fun y ↦ g.sharp y ((cov.ricciTensor y).toContinuousBilinearMap (F i y)))) :=
    g.contMDiff_sharp le_rfl (hRic.clm_bundle_apply (hF i))
  have hsum : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ ∑ i, e.localFrameCoeff I b i y
        (g.sharp y ((cov.ricciTensor y).toContinuousBilinearMap (F i y)))) x :=
    contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_localFrameCoeff b hx (hsharp i x) i
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx, Filter.eventually_all.2 hFeq] with y hy hFy
  rw [g.scalarCurvature_eq_trace_ricciOp cov y,
    TauCeti.Manifold.trace_eq_sum_localFrameCoeff I b hy (g.ricciOp cov y)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [← hFy i, ContMDiffNondegenerateMetric.ricciOp_def, LinearMap.BilinForm.metricOp_def,
    LinearMap.comp_apply, LinearEquiv.coe_coe, ← g.sharp_eq_metricSharp y]
  rfl

/-- The pseudo-Riemannian scalar curvature `g.scalarCurvature g.leviCivitaConnection` of a smooth
nondegenerate metric `g` is smooth (`C^∞`). -/
theorem contMDiff_scalarCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiff I 𝓘(ℝ) ∞ (g.scalarCurvature g.leviCivitaConnection) :=
  contMDiff_scalarCurvature_of_cov g g.leviCivitaConnection

omit [T2Space M] in
/-- Local smooth dual-frame construction near any point `x`: given a smooth local frame `F` of
`TangentSpace I` over `e.baseSet`, the `g`-dual fields `D i y = g.sharp y (e.localFrameCoeff ...)`
are `C^∞` at `x`, satisfy `g y (F i y) (D j y) = δ_{ij}` near `x`, and expand every tangent vector
at `x` as `w = ∑ j, g x (D j x) w • F j x = ∑ j, g x w (F j x) • D j x`. -/
private theorem exists_contMDiffAt_dualFrame
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) :
    ∃ (F D : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y),
      (∀ i, CMDiffAt ∞ (T% (F i)) x) ∧
      (∀ i, CMDiffAt ∞ (T% (D i)) x) ∧
      (∀ᶠ y in 𝓝 x, ∀ (B : LinearMap.BilinForm ℝ (TangentSpace I y)),
        (g y).toBilinForm.metricTrace (g.nondegenerate y) B = ∑ i, B (F i y) (D i y)) ∧
      (∀ i j, (fun y ↦ g y (F i y) (D j y)) =ᶠ[𝓝 x] fun _ ↦ if i = j then (1 : ℝ) else 0) ∧
      (∀ w : TangentSpace I x, ∑ j, g x (D j x) w • F j x = w) ∧
      (∀ w : TangentSpace I x, ∑ j, g x w (F j x) • D j x = w) := by
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let b := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E _ x
  have hnhds : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds hx
  let F : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y := fun i y ↦ e.localFrame b i y
  have hF_on (i : Fin (Module.finrank ℝ E)) : CMDiff[e.baseSet] ∞ (T% (F i)) :=
    e.contMDiffOn_localFrame_baseSet ∞ b i
  have hF (i : Fin (Module.finrank ℝ E)) : CMDiffAt ∞ (T% (F i)) x :=
    (hF_on i).contMDiffAt hnhds
  have : ∀ y : M, FiniteDimensional ℝ (TangentSpace I y) :=
    fun y ↦ VectorBundle.finiteDimensional ℝ E (TangentSpace I) y
  let α (j : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y →L[ℝ] ℝ :=
    (e.localFrameCoeff I b j y).toContinuousLinearMap
  have hα_on (j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] ℝ) y (α j y)) e.baseSet := by
    refine TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (e := e)
      (e' := trivializationAt ℝ (Trivial M ℝ) x) b contMDiffOn_id
      (fun y hy ↦ ⟨hy, by simp [Trivial.eq_trivialization]⟩) fun k y hy ↦ ?_
    rw [contMDiffWithinAt_totalSpace_iff]
    refine ⟨contMDiffWithinAt_id, ?_⟩
    have hconst : ContMDiffWithinAt I 𝓘(ℝ) ∞
        (fun _ : M ↦ if j = k then (1 : ℝ) else 0) e.baseSet y := contMDiffWithinAt_const
    refine hconst.congr (fun z hz ↦ ?_) ?_
    · simp [Trivial.eq_trivialization, α, TauCeti.Manifold.localFrameCoeff_localFrame b hz]
    · simp [Trivial.eq_trivialization, α, TauCeti.Manifold.localFrameCoeff_localFrame b hy]
  let D : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y := fun j y ↦ g.sharp y (α j y)
  have hD (j : Fin (Module.finrank ℝ E)) : CMDiffAt ∞ (T% (D j)) x :=
    (g.contMDiffOn_sharp le_rfl (hα_on j)).contMDiffAt hnhds
  have hD_apply (y : M) (j : Fin (Module.finrank ℝ E)) (w : TangentSpace I y) :
      g y (D j y) w = e.localFrameCoeff I b j y w := by
    change g y (g.sharp y (α j y)) w = e.localFrameCoeff I b j y w
    rw [g.sharp_eq_metricSharp y]
    have happ := LinearMap.BilinForm.apply_metricSharp_apply (g y).toBilinForm (g.nondegenerate y)
      (e.localFrameCoeff I b j y) w
    have hcoe : (α j y : TangentSpace I y →ₗ[ℝ] ℝ) = e.localFrameCoeff I b j y := by
      ext v; simp [α]
    rwa [hcoe]
  have hpair_mem {y : M} (hy : y ∈ e.baseSet) (i j : Fin (Module.finrank ℝ E)) :
      g y (F i y) (D j y) = if i = j then 1 else 0 := by
    rw [g.apply_comm y, hD_apply y j (F i y)]
    exact (TauCeti.Manifold.localFrameCoeff_localFrame b hy j i).trans (by simp [eq_comm])
  have hexpF : ∀ w : TangentSpace I x, ∑ j, g x (D j x) w • F j x = w := fun w ↦ by
    simp_rw [hD_apply x _ w]
    have hexp := e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s := extend E w) hx
    simpa only [extend_apply_self, F] using hexp.symm
  refine ⟨F, D, hF, hD, ?_, ?_, hexpF, ?_⟩
  · filter_upwards [hnhds] with y hy B
    have hbasis (i : Fin (Module.finrank ℝ E)) : e.basisAt b hy i = F i y :=
      (e.localFrame_apply_of_mem_baseSet b hy (i := i)).symm
    exact (LinearMap.BilinForm.metricTrace_eq_sum_of_dual (g.symm y) (g.nondegenerate y) B
      (e.basisAt b hy) (fun j ↦ D j y) (fun i j ↦ by
        rw [hbasis i]; exact hpair_mem hy i j)).trans
      (Finset.sum_congr rfl fun i _ ↦ by rw [hbasis i])
  · intro i j
    filter_upwards [hnhds] with y hy using hpair_mem hy i j
  · intro w
    rw [← sub_eq_zero]
    refine (g.nondegenerate x).1 _ fun z ↦ ?_
    have hz : z = ∑ j, g x (D j x) z • F j x := (hexpF z).symm
    have h1 : g x (∑ j, g x w (F j x) • D j x) z = ∑ j, g x w (F j x) * g x (D j x) z := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    have h2 : g x w z = ∑ j, g x (D j x) z * g x w (F j x) := by
      conv_lhs => rw [hz]
      simp only [map_sum, map_smul, smul_eq_mul]
    change g x (∑ j, g x w (F j x) • D j x - w) z = 0
    rw [map_sub, sub_apply, h1, h2, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

omit [T2Space M] in
/-- **Covariant differentiation commutes with the indefinite metric trace**: for any connection
`cov` compatible with a smooth nondegenerate metric `g` and any bilinear form field `B` pairing
differentiable vector fields to differentiable functions at `x`,
`tr_g(∇_v B) = d(tr_g B)(v)`. -/
theorem metricTrace_derivBilinearTensor_eq_mvfderiv_metricTrace
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov)
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x)
    (v : TangentSpace I x) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (LinearMap.mk₂ ℝ (fun u w ↦ cov.derivBilinearTensor B x u w v)
          (fun u₁ u₂ w ↦ by simp) (fun c u w ↦ by simp)
          (fun u w₁ w₂ ↦ by simp) (fun c u w ↦ by simp)) =
      mvfderiv I
        (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (B y).toBilinForm) x v := by
  obtain ⟨F, D, hF, hD, htr, hpair, hexpF, hexpD⟩ := exists_contMDiffAt_dualFrame g x
  have hFd (i : Fin (Module.finrank ℝ E)) : MDiffAt (T% (F i)) x :=
    (hF i).mdifferentiableAt (by simp)
  have hDd (i : Fin (Module.finrank ℝ E)) : MDiffAt (T% (D i)) x :=
    (hD i).mdifferentiableAt (by simp)
  have htr_fun :
      (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y) (B y).toBilinForm) =ᶠ[𝓝 x]
        fun y ↦ ∑ i, B y (F i y) (D i y) := by
    filter_upwards [htr] with y hy using hy (B y).toBilinForm
  have hsum_deriv :
      mvfderiv I (fun y ↦ ∑ i, B y (F i y) (D i y)) x v =
        ∑ i, mvfderiv I (fun y ↦ B y (F i y) (D i y)) x v := by
    have hfn : (fun y ↦ ∑ i, B y (F i y) (D i y)) = ∑ i, fun y ↦ B y (F i y) (D i y) := by
      ext y; simp
    have hH : HasMFDerivAt I 𝓘(ℝ) (∑ i, fun y ↦ B y (F i y) (D i y)) x
        (∑ i, mvfderiv I (fun y ↦ B y (F i y) (D i y)) x) :=
      HasMFDerivAt.sum fun i _ ↦ (hB (hFd i) (hDd i)).hasMFDerivAt
    rw [hfn, mvfderiv_apply_eq_mfderiv_apply, hH.mfderiv]
    exact _root_.sum_apply ..
  have hdual_deriv (i j : Fin (Module.finrank ℝ E)) :
      g x (cov (F i) x v) (D j x) + g x (F i x) (cov (D j) x v) = 0 := by
    have hm := hcov.mvfderiv_eq (hFd i) (hDd j) v
    rw [(hpair i j).mvfderiv_eq, mvfderiv_const, zero_apply] at hm
    exact hm.symm
  have hcancel :
      ∑ i, B x (F i x) (cov (D i) x v) = -∑ i, B x (cov (F i) x v) (D i x) := by
    have h1 (i : Fin (Module.finrank ℝ E)) :
        B x (F i x) (cov (D i) x v) =
          -∑ j, g x (cov (F j) x v) (D i x) * B x (F i x) (D j x) := by
      conv_lhs => rw [← hexpD (cov (D i) x v)]
      have hterm (j : Fin (Module.finrank ℝ E)) :
          g x (cov (D i) x v) (F j x) = -g x (cov (F j) x v) (D i x) := by
        have hd := hdual_deriv j i
        rw [g.apply_comm x (F j x)] at hd
        linarith
      simp only [map_sum, map_smul, smul_eq_mul, hterm, neg_mul, Finset.sum_neg_distrib]
    simp only [h1, Finset.sum_neg_distrib, neg_inj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_rhs => rw [← hexpF (cov (F j) x v)]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, g.apply_comm x (D _ x)]
  let β : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u w ↦ cov.derivBilinearTensor B x u w v)
      (fun u₁ u₂ w ↦ by simp) (fun c u w ↦ by simp)
      (fun u w₁ w₂ ↦ by simp) (fun c u w ↦ by simp)
  have hβ : (g x).toBilinForm.metricTrace (g.nondegenerate x) β =
      ∑ i, cov.derivBilinearTensor B x (F i x) (D i x) v := htr.self_of_nhds β
  have hterm (i : Fin (Module.finrank ℝ E)) := cov.derivBilinearTensor_apply hB (hFd i) (hDd i) v
  rw [hβ, htr_fun.mvfderiv_eq, hsum_deriv]
  simp only [hterm, Finset.sum_sub_distrib, hcancel]
  ring

/-- The metric trace of the covariant derivative of Ricci curvature equals the directional
derivative of the pseudo-Riemannian scalar curvature: `tr_g(∇_v Ric) = dR(v)`. -/
theorem metricTrace_derivRicciTensor_eq_mvfderiv_scalarCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (v : TangentSpace I x) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (LinearMap.mk₂ ℝ (fun u w ↦ g.leviCivitaConnection.derivRicciTensor x u w v)
          (fun u₁ u₂ w ↦ by simp) (fun c u w ↦ by simp)
          (fun u w₁ w₂ ↦ by simp) (fun c u w ↦ by simp)) =
      mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v := by
  have hRicEq : (fun y ↦ (g y).toBilinForm.metricTrace (g.nondegenerate y)
      ((g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap).toBilinForm) =
        g.scalarCurvature g.leviCivitaConnection := by
    funext y
    rw [ContMDiffNondegenerateMetric.scalarCurvature_def]
    congr 1
  simp only [CovariantDerivative.derivRicciTensor_def]
  rw [← hRicEq]
  exact metricTrace_derivBilinearTensor_eq_mvfderiv_metricTrace
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    (fun _ _ h₁ h₂ ↦ by
      simpa only [LinearMap.toContinuousBilinearMap_apply] using
        g.leviCivitaConnection.mdifferentiableAt_ricciTensor_apply h₁ h₂) v

end ScalarCurvatureAndTrace

/-! ### 2. Differentiated Curvature Symmetries and Contracted Second Bianchi Identities -/

section ContractedBianchi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local instance instContMDiffLeviCivitaBianchi
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- For any connection `cov` compatible with a smooth nondegenerate metric `g`, pairing
`(∇_d R)(Y, Z) σ` against `U` via `g` computes the covariant derivative of the lowered curvature
tensor `g(R(Y, Z) σ, U)`. -/
private theorem apply_derivCurvatureTensor_of_isMetricCompatible
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : g.IsMetricCompatible cov)
    (covT : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (x : M) (d : TangentSpace I x) {Y Z σ U : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (hσ : CMDiff ∞ (T% σ)) (hU : CMDiff ∞ (T% U)) :
    g x (cov.derivCurvatureTensor covT x d (Y x) (Z x) (σ x)) (U x) =
      mvfderiv I (fun y ↦ g y (cov.curvatureTensor y (Y y) (Z y) (σ y)) (U y)) x d -
        g x (cov.curvatureTensor x (covT Y x d) (Z x) (σ x)) (U x) -
        g x (cov.curvatureTensor x (Y x) (covT Z x d) (σ x)) (U x) -
        g x (cov.curvatureTensor x (Y x) (Z x) (cov σ x d)) (U x) -
        g x (cov.curvatureTensor x (Y x) (Z x) (σ x)) (cov U x d) := by
  have hfun : (fun y ↦ g y (cov.curvatureTensor y (Y y) (Z y) (σ y)) (U y)) =
      fun y ↦ g y (cov.curvatureOperator Y Z σ y) (U y) :=
    funext fun y ↦ by rw [cov.curvatureTensor_apply y hY hZ hσ]
  have hd : mvfderiv I (fun y ↦ g y (cov.curvatureOperator Y Z σ y) (U y)) x d =
      g x (cov (cov.curvatureOperator Y Z σ) x d) (U x) +
        g x (cov.curvatureOperator Y Z σ x) (cov U x d) :=
    hcov.mvfderiv_eq ((cov.contMDiff_curvatureOperator hY hZ hσ).mdifferentiableAt (by simp))
      (hU.mdifferentiableAt (by simp)) d
  rw [derivCurvatureTensor_apply cov covT x d hY hZ hσ, hfun, hd,
    ← cov.curvatureTensor_apply x hY hZ hσ]
  simp only [map_sub, sub_apply]
  ring

/-- **Pair-interchange symmetry** of the metric-lowered covariant derivative of curvature for the
Levi-Civita connection of a smooth nondegenerate metric `g`:
`g((∇_d R)(u, v)w, z) = g((∇_d R)(w, z)u, v)`. -/
theorem apply_derivCurvatureTensor_swap_pairs
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (d u v w z : TangentSpace I x) :
    g x (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection x d u v w) z =
      g x (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection x d w z u) v := by
  let cov := g.leviCivitaConnection
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_section_eq I E ∞ z
  have hs (y : M) (a b c q : TangentSpace I y) :
      g y (cov.curvatureTensor y a b c) q = g y (cov.curvatureTensor y c q a) b :=
    hlc.apply_curvatureTensor_swap_pairs y a b c q
  have hfun : (fun y ↦ g y (cov.curvatureTensor y (U y) (V y) (W y)) (Z y)) =
      fun y ↦ g y (cov.curvatureTensor y (W y) (Z y) (U y)) (V y) :=
    funext fun y ↦ hs y _ _ _ _
  rw [apply_derivCurvatureTensor_of_isMetricCompatible hlc.isMetricCompatible cov x d hU hV hW hZ,
    apply_derivCurvatureTensor_of_isMetricCompatible hlc.isMetricCompatible cov x d hW hZ hU hV,
    hfun, hs x (cov U x d), hs x (U x) (cov V x d), hs x (U x) (V x) (cov W x d),
    hs x (U x) (V x) (W x) (cov Z x d)]
  ring

/-- Symmetry of `derivRicciTensor` in its first two slots for `g.leviCivitaConnection`. -/
private theorem derivRicciTensor_comm_bianchi
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.derivRicciTensor x u v =
      g.leviCivitaConnection.derivRicciTensor x v u := by
  rw [CovariantDerivative.derivRicciTensor_def]
  exact g.leviCivitaConnection.derivBilinearTensor_apply_comm
    (fun y a b ↦ g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm y a b) u v

/-- Dual-basis trace formula for `derivRicciTensor`: in any finite basis `b` of `TangentSpace I x`
with `g`-dual basis `d = (g x).toBilinForm.dualBasis (g.nondegenerate x) b`,
`∑ i, g((∇_v R)(b i, u)w, d i) = (∇_v Ric)(u, w)`. -/
theorem sum_dualBasis_apply_derivCurvatureTensor_eq_derivRicciTensor
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (u w v : TangentSpace I x) :
    ∑ i, g x
        (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection x v (b i) u w)
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) =
      g.leviCivitaConnection.derivRicciTensor x u w v := by
  let cov := g.leviCivitaConnection
  rw [cov.derivRicciTensor_eq_trace x u w v,
    ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b]
  rfl

/-- **Contracted second Bianchi identity** in an arbitrary basis `b` of `TangentSpace I x` and its
`g`-dual basis `d = (g x).toBilinForm.dualBasis (g.nondegenerate x) b`:
`∑ i, g((∇_{b i} R)(d i, u)v, w) = (∇_w Ric)(u, v) - (∇_v Ric)(u, w)`. -/
theorem sum_dualBasis_apply_derivCurvatureTensor_eq_sub
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (u v w : TangentSpace I x) :
    ∑ i, g x
        (g.leviCivitaConnection.derivCurvatureTensor g.leviCivitaConnection x (b i)
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) u v) w =
      g.leviCivitaConnection.derivRicciTensor x u v w -
        g.leviCivitaConnection.derivRicciTensor x u w v := by
  let cov := g.leviCivitaConnection
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hterm (i : ι) :
      g x (cov.derivCurvatureTensor cov x (b i) (d i) u v) w =
        -g x (cov.derivCurvatureTensor cov x (b i) v w u) (d i) := by
    rw [cov.derivCurvatureTensor_antisymm cov x (b i) (d i) u,
      LinearMap.neg_apply, map_neg, neg_apply,
      apply_derivCurvatureTensor_swap_pairs g x (b i) u (d i) v w,
      g.apply_comm x _ (d i), g.apply_comm x (d i) _]
  have hsum_neg :
      ∑ i, g x (cov.derivCurvatureTensor cov x (b i) (d i) u v) w =
        -∑ i, g x (cov.derivCurvatureTensor cov x (b i) v w u) (d i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  have htrace :
      ∑ i, g x (cov.derivCurvatureTensor cov x (b i) v w u) (d i) =
        cov.derivRicciTensor x w u v - cov.derivRicciTensor x v u w := by
    rw [← cov.trace_derivCurvatureTensor_eq_sub hlc.torsion x v w u,
      ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b]
    rfl
  rw [hsum_neg, htrace, derivRicciTensor_comm_bianchi g x w u,
    derivRicciTensor_comm_bianchi g x v u]
  ring

/-- **Twice-contracted second Bianchi identity** in dual-basis form: for any finite basis `b` of
`TangentSpace I x` with `g`-dual basis `d`,
`2 * ∑ i, (∇_{d i} Ric)(b i, v) = dR(v)`. -/
theorem two_mul_sum_dualBasis_derivRicciTensor_eq_mvfderiv_scalarCurvature
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (v : TangentSpace I x) :
    2 * ∑ i, g.leviCivitaConnection.derivRicciTensor x (b i) v
        ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) =
      mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v := by
  let cov := g.leviCivitaConnection
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  have hdd (i : ι) : (g x).toBilinForm.dualBasis (g.nondegenerate x) d i = b i := by
    rw [LinearMap.BilinForm.dualBasis_dualBasis (g.nondegenerate x) (g.symm x) b]
  have h₁ :
      ∑ j, ∑ i, g x (cov.derivCurvatureTensor cov x (d i)
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) d i) (b j) (d j)) v =
        mvfderiv I (g.scalarCurvature cov) x v -
          ∑ j, cov.derivRicciTensor x (b j) v (d j) := by
    have hinner (j : ι) :
        ∑ i, g x (cov.derivCurvatureTensor cov x (d i)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) d i) (b j) (d j)) v =
          cov.derivRicciTensor x (b j) (d j) v - cov.derivRicciTensor x (b j) v (d j) :=
      sum_dualBasis_apply_derivCurvatureTensor_eq_sub g x d (b j) (d j) v
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_sub_distrib,
      ← metricTrace_derivRicciTensor_eq_mvfderiv_scalarCurvature g x v,
      LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (g.symm x) (g.nondegenerate x) _ b]
    rfl
  have h₂ :
      ∑ j, ∑ i, g x (cov.derivCurvatureTensor cov x (d i)
          ((g x).toBilinForm.dualBasis (g.nondegenerate x) d i) (b j) (d j)) v =
        ∑ i, cov.derivRicciTensor x (b i) v (d i) := by
    have hswap (j i : ι) :
        g x (cov.derivCurvatureTensor cov x (d i)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) d i) (b j) (d j)) v =
          g x (cov.derivCurvatureTensor cov x (d i) (d j) v (b i))
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) d j) := by
      rw [hdd i, hdd j]
      exact apply_derivCurvatureTensor_swap_pairs g x (d i) (b i) (b j) (d j) v
    have hsum_swap :
        ∑ j, ∑ i, g x (cov.derivCurvatureTensor cov x (d i)
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) d i) (b j) (d j)) v =
          ∑ j, ∑ i, g x (cov.derivCurvatureTensor cov x (d i) (d j) v (b i))
            ((g x).toBilinForm.dualBasis (g.nondegenerate x) d j) :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hswap j i
    rw [hsum_swap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_dualBasis_apply_derivCurvatureTensor_eq_derivRicciTensor g x d v (b i) (d i),
      derivRicciTensor_comm_bianchi g x v (b i)]
  linarith

/-- **Twice-contracted second Bianchi identity** (`2 div_g Ric = dR`) for the Levi-Civita
connection of any smooth nondegenerate metric `g`. -/
theorem two_mul_divBilin_ricciTensor_eq_mvfderiv_scalarCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (x : M) (v : TangentSpace I x) :
    2 * g.divBilin g.leviCivitaConnection
        (fun y ↦ (g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap) x v =
      mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [g.divBilin_eq_sum_dualBasis g.leviCivitaConnection _ x b v]
  simpa only [CovariantDerivative.derivRicciTensor_def] using
    two_mul_sum_dualBasis_derivRicciTensor_eq_mvfderiv_scalarCurvature g x b v

end ContractedBianchi

/-! ### 3. Pseudo-Riemannian Einstein Constancy Theorem -/

section EinsteinConstancy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local instance instContMDiffLeviCivitaEinstein
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- If `Ric = a g` at `y`, then `R(y) = n * a(y)` where `n = finrank ℝ E`. -/
theorem scalarCurvature_eq_of_ricciTensor_eq_smul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {y : M} {c : ℝ}
    (h : ∀ u v : TangentSpace I y, g.leviCivitaConnection.ricciTensor y u v = c * g y u v) :
    g.scalarCurvature g.leviCivitaConnection y = (Module.finrank ℝ E : ℝ) * c := by
  have hB : g.leviCivitaConnection.ricciTensor y = c • (g y).toBilinForm := by
    ext u v
    exact h u v
  have hrank : Module.finrank ℝ (TangentSpace I y) = Module.finrank ℝ E := rfl
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def, hB,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    hrank, mul_comm]

/-- If `Ric = a g` near `x` and `dim E ≥ 1`, then `a` is smooth at `x` since
`a(y) = R(y) / dim E` near `x`. -/
private theorem contMDiffAt_of_eventually_ricciTensor_eq_smul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    [Nontrivial E] {a : M → ℝ} {x : M}
    (ha : ∀ᶠ y in 𝓝 x, ∀ u v, g.leviCivitaConnection.ricciTensor y u v = a y * g y u v) :
    ContMDiffAt I 𝓘(ℝ) ∞ a x := by
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hdiv := ((contMDiff_scalarCurvature g).div_const (Module.finrank ℝ E : ℝ)) x
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [ha] with y hy
  rw [scalarCurvature_eq_of_ricciTensor_eq_smul g hy, mul_div_cancel_left₀ _ hn]

/-- If `Ric = a g` near `x` and `a` is differentiable at `x`, then
`(∇_v Ric)(u, w) = da(v) * g(u, w)`. -/
private theorem derivRicciTensor_eq_mvfderiv_mul_of_eventually_ricciTensor_eq_smul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {a : M → ℝ} {x : M}
    (ha : ∀ᶠ y in 𝓝 x, ∀ u v, g.leviCivitaConnection.ricciTensor y u v = a y * g y u v)
    (hax : MDifferentiableAt I 𝓘(ℝ) a x) (u w v : TangentSpace I x) :
    g.leviCivitaConnection.derivRicciTensor x u w v = mvfderiv I a x v * g x u w := by
  let cov := g.leviCivitaConnection
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨C, hC, rfl⟩ := exists_contMDiff_section_eq I E ∞ w
  have hBd : MDiffAt (T% B) x := hB.mdifferentiableAt (by simp)
  have hCd : MDiffAt (T% C) x := hC.mdifferentiableAt (by simp)
  have hfun : (fun y ↦ cov.ricciTensor y (B y) (C y)) =ᶠ[𝓝 x]
      a * fun y ↦ g y (B y) (C y) := by
    filter_upwards [ha] with y hy
    exact hy (B y) (C y)
  have hgBC : MDiffAt (fun y ↦ g y (B y) (C y)) x := g.mdifferentiableAt_apply hBd hCd
  have hx := ha.self_of_nhds
  rw [cov.derivRicciTensor_apply hBd hCd v, hfun.mvfderiv_eq, mvfderiv_mul hax hgBC]
  simp only [add_apply, smul_apply, smul_eq_mul, hlc.isMetricCompatible.mvfderiv_eq hBd hCd v]
  rw [show cov.ricciTensor x (cov B x v) (C x) = a x * g x (cov B x v) (C x) from hx _ _,
    show cov.ricciTensor x (B x) (cov C x v) = a x * g x (B x) (cov C x v) from hx _ _]
  ring

/-- **Local pseudo-Riemannian Einstein constancy**: if `Module.finrank ℝ E ≠ 2` and
`Ric = a g` on a neighborhood of `x`, then `mfderiv I 𝓘(ℝ) a x = 0`. -/
theorem mfderiv_eq_zero_of_eventually_ricciTensor_eq_smul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E ≠ 2) {a : M → ℝ} {x : M}
    (ha : ∀ᶠ y in 𝓝 x, ∀ u v, g.leviCivitaConnection.ricciTensor y u v = a y * g y u v) :
    mfderiv I 𝓘(ℝ) a x = 0 := by
  by_cases hax : MDifferentiableAt I 𝓘(ℝ) a x
  swap
  · exact mfderiv_zero_of_not_mdifferentiableAt hax
  have h2 : ((Module.finrank ℝ E : ℝ) - 2) ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hdim
  have hzero (v : TangentSpace I x) : mvfderiv I a x v = 0 := by
    have hR : mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v =
        (Module.finrank ℝ E : ℝ) * mvfderiv I a x v := by
      have hReq : g.scalarCurvature g.leviCivitaConnection =ᶠ[𝓝 x]
          fun y ↦ (Module.finrank ℝ E : ℝ) * a y := by
        filter_upwards [ha] with y hy using scalarCurvature_eq_of_ricciTensor_eq_smul g hy
      have hconst_mul : (fun y ↦ (Module.finrank ℝ E : ℝ) * a y) =
          (fun _ ↦ (Module.finrank ℝ E : ℝ)) * a := rfl
      rw [hReq.mvfderiv_eq, hconst_mul, mvfderiv_mul mdifferentiableAt_const hax]
      simp only [mvfderiv_const, add_apply, smul_apply, zero_apply, mul_zero, smul_eq_mul, add_zero]
    let b := Module.finBasis ℝ (TangentSpace I x)
    let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
    have hdiv :
        ∑ i, g.leviCivitaConnection.derivRicciTensor x (b i) v (d i) = mvfderiv I a x v := by
      have hD := derivRicciTensor_eq_mvfderiv_mul_of_eventually_ricciTensor_eq_smul g ha hax
      simp_rw [hD]
      have hexp : v = ∑ i, g x (b i) v • d i := by
        conv_lhs => rw [← d.sum_repr v]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [LinearMap.BilinForm.dualBasis_repr_apply, ContinuousLinearMap.toBilinForm_apply,
          g.apply_comm x (b i) v]
      conv_rhs => rw [hexp]
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hbianchi := two_mul_sum_dualBasis_derivRicciTensor_eq_mvfderiv_scalarCurvature g x b v
    change 2 * ∑ i, g.leviCivitaConnection.derivRicciTensor x (b i) v (d i) =
      mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x v at hbianchi
    rw [hdiv, hR] at hbianchi
    have hlin : ((Module.finrank ℝ E : ℝ) - 2) * mvfderiv I a x v = 0 := by linarith
    exact (mul_eq_zero.1 hlin).resolve_left h2
  ext v
  simpa [mvfderiv] using hzero v

/-- **Pseudo-Riemannian Einstein constancy on open preconnected sets**: if `Module.finrank ℝ E ≠ 2`
and `Ric = a g` throughout an open preconnected set `U ⊆ M`, then `a` is constant on `U`. -/
theorem eq_of_isOpen_isPreconnected_ricciTensor_eq_smul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E ≠ 2) {U : Set M} (hU : IsOpen U) (hconn : IsPreconnected U)
    {a : M → ℝ}
    (ha : ∀ y ∈ U, ∀ u v, g.leviCivitaConnection.ricciTensor y u v = a y * g y u v) :
    ∀ x ∈ U, ∀ y ∈ U, a x = a y := by
  intro x hx y hy
  have hloc : ∀ z ∈ U, a =ᶠ[𝓝 z] fun _ ↦ a z := by
    by_cases hE : Nontrivial E
    · have had : MDifferentiableOn I 𝓘(ℝ) a U := fun z hz ↦ by
        have hnear : ∀ᶠ w in 𝓝 z, ∀ u v,
            g.leviCivitaConnection.ricciTensor w u v = a w * g w u v := by
          filter_upwards [hU.mem_nhds hz] with w hw using ha w hw
        exact ((contMDiffAt_of_eventually_ricciTensor_eq_smul g hnear).mdifferentiableAt
          (by simp)).mdifferentiableWithinAt
      have hzero : ∀ z ∈ U, mfderiv I 𝓘(ℝ) a z = 0 := fun z hz ↦ by
        refine mfderiv_eq_zero_of_eventually_ricciTensor_eq_smul g hdim ?_
        filter_upwards [hU.mem_nhds hz] with w hw using ha w hw
      exact fun z hz ↦ had.eventuallyEq_const_of_mfderiv_eq_zero hU hzero hz
    · rw [not_nontrivial_iff_subsingleton] at hE
      intro z _
      filter_upwards [extChartAt_source_mem_nhds (I := I) z] with w hw
      rw [(extChartAt I z).injOn hw (mem_extChartAt_source z) (Subsingleton.elim _ _)]
  have hUopen1 : IsOpen {z | z ∈ U ∧ a z = a x} := by
    rw [isOpen_iff_eventually]
    rintro z ⟨hzU, hzx⟩
    filter_upwards [hU.mem_nhds hzU, hloc z hzU] with w hwU hw_eq
    exact ⟨hwU, hw_eq.trans hzx⟩
  have hUopen2 : IsOpen {z | z ∈ U ∧ a z ≠ a x} := by
    rw [isOpen_iff_eventually]
    rintro z ⟨hzU, hzx⟩
    filter_upwards [hU.mem_nhds hzU, hloc z hzU] with w hwU hw_eq
    exact ⟨hwU, fun hwx ↦ hzx (hw_eq.symm.trans hwx)⟩
  by_contra hy_ne
  have hcovU : U ⊆ {z | z ∈ U ∧ a z = a x} ∪ {z | z ∈ U ∧ a z ≠ a x} := fun z hz ↦
    if h : a z = a x then Or.inl ⟨hz, h⟩ else Or.inr ⟨hz, h⟩
  obtain ⟨z, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ :=
    hconn {z | z ∈ U ∧ a z = a x} {z | z ∈ U ∧ a z ≠ a x} hUopen1 hUopen2 hcovU
      ⟨x, hx, hx, rfl⟩ ⟨y, hy, hy, Ne.symm hy_ne⟩
  exact h2 h1

/-- **Global pseudo-Riemannian Einstein constancy**: on a preconnected manifold of dimension
`Module.finrank ℝ E ≠ 2`, if `Ric = a g` everywhere then `a` is constant. -/
theorem eq_of_ricciTensor_eq_smul [PreconnectedSpace M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E ≠ 2) {a : M → ℝ}
    (ha : ∀ y u v, g.leviCivitaConnection.ricciTensor y u v = a y * g y u v) (x y : M) :
    a x = a y :=
  eq_of_isOpen_isPreconnected_ricciTensor_eq_smul g hdim isOpen_univ isPreconnected_univ
    (fun z _ ↦ ha z) x (mem_univ x) y (mem_univ y)

end EinsteinConstancy

/-! ### 4. Ricci Commutation Identity for the Second Covariant Derivative of Ricci Curvature -/

section SecondDerivRicci

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

local instance instContMDiffLeviCivitaSecondDeriv
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- **Ricci commutation identity for `∇² Ric`**: for smooth vector fields `H`, `W`, `Y`, `Z` on
`M` and `cov := g.leviCivitaConnection`,
`(∇_H ∇_W Ric - ∇_W ∇_H Ric)(Y, Z) = -Ric(R(H, W)Y, Z) - Ric(Y, R(H, W)Z)`. -/
theorem secondDerivRicci_sub_swap
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {H W Y Z : Π y : M, TangentSpace I y}
    (hH : CMDiff ∞ (T% H)) (hW : CMDiff ∞ (T% W))
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    let cov := g.leviCivitaConnection
    (mvfderiv I (fun y ↦ cov.derivRicciTensor y (Y y) (Z y) (W y)) x (H x) -
        cov.derivRicciTensor x (Y x) (Z x) (cov W x (H x)) -
        cov.derivRicciTensor x (cov Y x (H x)) (Z x) (W x) -
        cov.derivRicciTensor x (Y x) (cov Z x (H x)) (W x)) -
      (mvfderiv I (fun y ↦ cov.derivRicciTensor y (Y y) (Z y) (H y)) x (W x) -
        cov.derivRicciTensor x (Y x) (Z x) (cov H x (W x)) -
        cov.derivRicciTensor x (cov Y x (W x)) (Z x) (H x) -
        cov.derivRicciTensor x (Y x) (cov Z x (W x)) (H x)) =
      -cov.ricciTensor x (cov.curvatureTensor x (H x) (W x) (Y x)) (Z x) -
        cov.ricciTensor x (Y x) (cov.curvatureTensor x (H x) (W x) (Z x)) := by
  intro cov
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hHd : ∀ y, MDiffAt (T% H) y := fun y ↦ (hH y).mdifferentiableAt (by simp)
  have hWd : ∀ y, MDiffAt (T% W) y := fun y ↦ (hW y).mdifferentiableAt (by simp)
  have hYd : ∀ y, MDiffAt (T% Y) y := fun y ↦ (hY y).mdifferentiableAt (by simp)
  have hZd : ∀ y, MDiffAt (T% Z) y := fun y ↦ (hZ y).mdifferentiableAt (by simp)
  have hWY : CMDiff ∞ (T% (fun y ↦ cov Y y (W y))) := cov.contMDiff_apply hW hY
  have hWZ : CMDiff ∞ (T% (fun y ↦ cov Z y (W y))) := cov.contMDiff_apply hW hZ
  have hHY : CMDiff ∞ (T% (fun y ↦ cov Y y (H y))) := cov.contMDiff_apply hH hY
  have hHZ : CMDiff ∞ (T% (fun y ↦ cov Z y (H y))) := cov.contMDiff_apply hH hZ
  let fYZ : M → ℝ := fun y ↦ cov.ricciTensor y (Y y) (Z y)
  have hfYZ : ContMDiff I 𝓘(ℝ) ∞ fYZ :=
    fun y ↦ cov.contMDiffAt_ricciTensor_apply (hY y) (hZ y)
  have hfYZ_W : MDiffAt (fun y ↦ mvfderiv I fYZ y (W y)) x :=
    ((hfYZ.contMDiffOn.contMDiffOn_mvfderiv_apply isOpen_univ hW.contMDiffOn
      (by simp)).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  have hfYZ_H : MDiffAt (fun y ↦ mvfderiv I fYZ y (H y)) x :=
    ((hfYZ.contMDiffOn.contMDiffOn_mvfderiv_apply isOpen_univ hH.contMDiffOn
      (by simp)).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  have hexpW : (fun y ↦ cov.derivRicciTensor y (Y y) (Z y) (W y)) =
      (fun y ↦ mvfderiv I fYZ y (W y)) -
        (fun y ↦ cov.ricciTensor y (cov Y y (W y)) (Z y)) -
        fun y ↦ cov.ricciTensor y (Y y) (cov Z y (W y)) :=
    funext fun y ↦ cov.derivRicciTensor_apply (hYd y) (hZd y) (W y)
  have hexpH : (fun y ↦ cov.derivRicciTensor y (Y y) (Z y) (H y)) =
      (fun y ↦ mvfderiv I fYZ y (H y)) -
        (fun y ↦ cov.ricciTensor y (cov Y y (H y)) (Z y)) -
        fun y ↦ cov.ricciTensor y (Y y) (cov Z y (H y)) :=
    funext fun y ↦ cov.derivRicciTensor_apply (hYd y) (hZd y) (H y)
  have hRic_WY_Z : MDiffAt (fun y ↦ cov.ricciTensor y (cov Y y (W y)) (Z y)) x :=
    cov.mdifferentiableAt_ricciTensor_apply (hWY.mdifferentiableAt (by simp)) (hZd x)
  have hRic_Y_WZ : MDiffAt (fun y ↦ cov.ricciTensor y (Y y) (cov Z y (W y))) x :=
    cov.mdifferentiableAt_ricciTensor_apply (hYd x) (hWZ.mdifferentiableAt (by simp))
  have hRic_HY_Z : MDiffAt (fun y ↦ cov.ricciTensor y (cov Y y (H y)) (Z y)) x :=
    cov.mdifferentiableAt_ricciTensor_apply (hHY.mdifferentiableAt (by simp)) (hZd x)
  have hRic_Y_HZ : MDiffAt (fun y ↦ cov.ricciTensor y (Y y) (cov Z y (H y))) x :=
    cov.mdifferentiableAt_ricciTensor_apply (hYd x) (hHZ.mdifferentiableAt (by simp))
  have hdW : mvfderiv I (fun y ↦ cov.derivRicciTensor y (Y y) (Z y) (W y)) x (H x) =
      mvfderiv I (fun y ↦ mvfderiv I fYZ y (W y)) x (H x) -
        mvfderiv I (fun y ↦ cov.ricciTensor y (cov Y y (W y)) (Z y)) x (H x) -
        mvfderiv I (fun y ↦ cov.ricciTensor y (Y y) (cov Z y (W y))) x (H x) := by
    rw [hexpW, mvfderiv_sub (hfYZ_W.sub hRic_WY_Z) hRic_Y_WZ, mvfderiv_sub hfYZ_W hRic_WY_Z]
    simp only [sub_apply]
  have hdH : mvfderiv I (fun y ↦ cov.derivRicciTensor y (Y y) (Z y) (H y)) x (W x) =
      mvfderiv I (fun y ↦ mvfderiv I fYZ y (H y)) x (W x) -
        mvfderiv I (fun y ↦ cov.ricciTensor y (cov Y y (H y)) (Z y)) x (W x) -
        mvfderiv I (fun y ↦ cov.ricciTensor y (Y y) (cov Z y (H y))) x (W x) := by
    rw [hexpH, mvfderiv_sub (hfYZ_H.sub hRic_HY_Z) hRic_Y_HZ, mvfderiv_sub hfYZ_H hRic_HY_Z]
    simp only [sub_apply]
  have hcomm := mvfderiv_mlieBracket (hfYZ x) (by simp) (hHd x) (hWd x)
  have htors : cov W x (H x) - cov H x (W x) = mlieBracket I H W x :=
    (torsion_eq_zero_iff cov).1 hlc.torsion (hHd x) (hWd x)
  have hd_WY_Z := cov.derivRicciTensor_apply (hWY.mdifferentiableAt (by simp)) (hZd x) (H x)
  have hd_Y_WZ := cov.derivRicciTensor_apply (hYd x) (hWZ.mdifferentiableAt (by simp)) (H x)
  have hd_HY_Z := cov.derivRicciTensor_apply (hHY.mdifferentiableAt (by simp)) (hZd x) (W x)
  have hd_Y_HZ := cov.derivRicciTensor_apply (hYd x) (hHZ.mdifferentiableAt (by simp)) (W x)
  have hd_HW := cov.derivRicciTensor_apply (hYd x) (hZd x) (cov W x (H x))
  have hd_WH := cov.derivRicciTensor_apply (hYd x) (hZd x) (cov H x (W x))
  have hcurvY : cov.curvatureTensor x (H x) (W x) (Y x) =
      cov (fun y ↦ cov Y y (W y)) x (H x) - cov (fun y ↦ cov Y y (H y)) x (W x) -
        cov Y x (cov W x (H x) - cov H x (W x)) := by
    rw [cov.curvatureTensor_apply x hH hW hY, curvatureOperator_apply, htors]
  have hcurvZ : cov.curvatureTensor x (H x) (W x) (Z x) =
      cov (fun y ↦ cov Z y (W y)) x (H x) - cov (fun y ↦ cov Z y (H y)) x (W x) -
        cov Z x (cov W x (H x) - cov H x (W x)) := by
    rw [cov.curvatureTensor_apply x hH hW hZ, curvatureOperator_apply, htors]
  change (mvfderiv I (fun y ↦ cov.derivRicciTensor y (Y y) (Z y) (W y)) x (H x) -
      cov.derivRicciTensor x (Y x) (Z x) (cov W x (H x)) -
      cov.derivRicciTensor x (cov Y x (H x)) (Z x) (W x) -
      cov.derivRicciTensor x (Y x) (cov Z x (H x)) (W x)) -
    (mvfderiv I (fun y ↦ cov.derivRicciTensor y (Y y) (Z y) (H y)) x (W x) -
      cov.derivRicciTensor x (Y x) (Z x) (cov H x (W x)) -
      cov.derivRicciTensor x (cov Y x (W x)) (Z x) (H x) -
      cov.derivRicciTensor x (Y x) (cov Z x (W x)) (H x)) = _
  rw [hdW, hdH, hd_HW, hd_WH, hd_HY_Z, hd_Y_HZ, hd_WY_Z, hd_Y_WZ, hcurvY, hcurvZ]
  have hbr_eval : mvfderiv I fYZ x (mlieBracket I H W x) =
      mvfderiv I fYZ x (cov W x (H x)) - mvfderiv I fYZ x (cov H x (W x)) := by
    rw [← htors, map_sub]
  rw [hbr_eval] at hcomm
  change _ at hd_HW hd_WH hcomm ⊢
  simp only [fYZ, map_sub, LinearMap.sub_apply] at hcomm ⊢
  linarith

end SecondDerivRicci

/-! ### 5. Uniqueness and Propagation of Parallel Bilinear Tensor Fields -/

section ParallelPropagation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Uniqueness / propagation of locally parallel bilinear tensor fields**: if a smooth (`C^∞`)
bilinear tensor field `B` on the tangent bundle satisfies `cov.derivBilinearTensor B y = 0` at every
point `y` of an open preconnected set `U ⊆ M` (for a smooth connection `cov`), and `B x₀ = 0` at
some `x₀ ∈ U`, then `B y = 0` for every `y ∈ U`.

This holds on arbitrary smooth manifolds (including manifolds with boundary or corners), since
convexity of `Set.range I` supplies smooth chart segments near each point of `U`. -/
theorem eq_zero_of_isOpen_isPreconnected_derivBilinearTensor_eq_zero
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (B x)))
    {U : Set M} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hpar : ∀ y ∈ U, cov.derivBilinearTensor B y = 0)
    {x₀ : M} (hx₀ : x₀ ∈ U) (hB₀ : B x₀ = 0) :
    ∀ y ∈ U, B y = 0 := by
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := inferInstanceAs (IsManifold I 2 M)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1 + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffVectorBundle ((∞ : ℕ∞ω) + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  -- First, show that `{y ∈ U | B y = 0}` is open: if `z ∈ U` and `B z = 0`, then `B = 0` near `z`.
  have hopen_zero : ∀ z ∈ U, B z = 0 → ∀ᶠ y in 𝓝 z, y ∈ U ∧ B y = 0 := by
    intro z hzU hBz
    let c := extChartAt I z
    let e := trivializationAt E (TangentSpace I : M → Type _) z
    have hze : z ∈ e.baseSet := mem_baseSet_trivializationAt E _ z
    have hcz : c z ∈ c.target ∩ c.symm ⁻¹' (U ∩ e.baseSet) := by
      refine ⟨mem_extChartAt_target z, ?_⟩
      simp only [mem_preimage, c, extChartAt_to_inv]
      exact ⟨hzU, hze⟩
    have hnhdsW : c.target ∩ c.symm ⁻¹' (U ∩ e.baseSet) ∈ 𝓝[range I] c z :=
      inter_mem (extChartAt_target_mem_nhdsWithin z)
        ((continuousAt_extChartAt_symm z).continuousWithinAt.preimage_mem_nhdsWithin
          ((hU.inter e.open_baseSet).mem_nhds hcz.2))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhdsW
    have hsub : range I ∩ Metric.ball (c z) r ⊆ c.target ∩ c.symm ⁻¹' (U ∩ e.baseSet) :=
      fun u hu ↦ hball ⟨hu.2, hu.1⟩
    have hconv : Convex ℝ (range I ∩ Metric.ball (c z) r) :=
      I.convex_range.inter (convex_ball _ _)
    have hcz_mem : c z ∈ range I ∩ Metric.ball (c z) r :=
      ⟨extChartAt_target_subset_range z (mem_extChartAt_target z), Metric.mem_ball_self hr⟩
    let _ : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
      cov.contMDiffCovariantDerivativeOn_of_isOpen e.open_baseSet
    let Γ := christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))
    have hΓ_smooth : CMDiff[e.baseSet] ∞ Γ :=
      contMDiffOn_christoffelMap (Module.finBasis ℝ E)
        (cov.isCovariantDerivativeOn (s := e.baseSet))
    let Φ : M → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
      ((B y).toLinearMap₁₂.compl₁₂ (e.symmₗ ℝ y) (e.symmₗ ℝ y)).toContinuousBilinearMap
    have hΦ_smooth : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ Φ e.baseSet :=
      e.contMDiffOn_compl₁₂_symmₗ hB.contMDiffOn
    have hnear : ∀ᶠ y in 𝓝 z, c y ∈ Metric.ball (c z) r :=
      (continuousAt_extChartAt (I := I) z).preimage_mem_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    filter_upwards [hnear, (isOpen_extChartAt_source (I := I) z).mem_nhds
      (mem_extChartAt_source z)] with y hy hys
    have hy_mem : c y ∈ range I ∩ Metric.ball (c z) r :=
      ⟨extChartAt_target_subset_range z (c.map_source hys), hy⟩
    have hy_in : y ∈ U ∩ e.baseSet := by
      simpa only [mem_preimage, c.left_inv hys] using (hsub hy_mem).2
    refine ⟨hy_in.1, ?_⟩
    let u : ℝ → E := fun t ↦ (1 - t) • c z + t • c y
    have hu_mem : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ range I ∩ Metric.ball (c z) r := fun t ht ↦ by
      have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
      exact hconv hcz_mem hy_mem h1 ht.1 (by ring)
    let γ : ℝ → M := fun t ↦ c.symm (u t)
    have hγ0 : γ 0 = z := by
      simp [γ, u, c]
    have hγ1 : γ 1 = y := by
      simpa [γ, u] using c.left_inv hys
    have hγ_in : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U ∩ e.baseSet := fun t ht ↦
      (hsub (hu_mem t ht)).2
    have hu_smooth : ContDiff ℝ ∞ u := by fun_prop
    have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Icc 0 1) := by
      have hsymm : ContMDiffOn 𝓘(ℝ, E) I 2 c.symm c.target :=
        contMDiffOn_extChartAt_symm (I := I) (n := 2) z
      exact hsymm.comp (hu_smooth.of_le (by simp)).contMDiff.contMDiffOn
        fun t ht ↦ (hsub (hu_mem t ht)).1
    have hγ_mdiff : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Icc 0 1) :=
      hγ_smooth.mdifferentiableOn (by norm_num)
    have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    let ψ : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun t ↦ Φ (γ t)
    have hψ0 : ψ 0 = 0 := by
      rw [show ψ 0 = Φ (γ 0) from rfl, hγ0]
      ext v w
      simp [Φ, hBz]
    let Mv (t : ℝ) : E →L[ℝ] E := (Γ (γ t)).flip (c y - c z)
    let ψ' (t : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
      (ψ t).comp (Mv t) + ((ψ t).flip.comp (Mv t)).flip
    have hψ'_apply (t : ℝ) (v w : E) :
        ψ' t v w = ψ t (Γ (γ t) v (c y - c z)) w + ψ t v (Γ (γ t) w (c y - c z)) := by
      simp only [ψ', Mv, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply]
    have hψ_smooth : ContDiffOn ℝ 1 ψ (Icc 0 1) := by
      have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) 1 ψ (Icc 0 1) :=
        (hΦ_smooth.of_le (by simp)).comp (hγ_smooth.of_le one_le_two)
          (fun t ht ↦ (hγ_in t ht).2)
      exact contMDiffOn_iff_contDiffOn.mp hcomp
    have hψ_diff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        DifferentiableWithinAt ℝ ψ (Icc 0 1) t :=
      (hψ_smooth t ht).differentiableWithinAt one_ne_zero
    have hderiv_eq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        derivWithin ψ (Icc 0 1) t = ψ' t := by
      ext v w
      let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
      have hev : HasDerivWithinAt (fun r ↦ ψ r v w)
          (derivWithin ψ (Icc 0 1) t v w) (Icc 0 1) t :=
        ev.hasFDerivAt.comp_hasDerivWithinAt t (hψ_diff t ht).hasDerivWithinAt
      let V (a : E) (r : ℝ) : TangentSpace I (γ r) := e.symm (γ r) a
      have hcoord_const (a : E) :
          EqOn (sectionCoord ℝ (F := E) γ (V a) z) (fun _ ↦ a) (Icc 0 1) := fun r hr ↦ by
        rw [sectionCoord_apply,
          Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e (hγ_in r hr).2]
        exact congrArg Prod.snd (e.apply_mk_symm (hγ_in r hr).2 a)
      have hV_coord (a : E) :
          DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (V a) (γ t)) (Icc 0 1) t := by
        have hsec : CMDiff[e.baseSet] ∞ (T% (fun q ↦ e.symm q a)) := contMDiffOn_symm_baseSet a
        have hlift : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I.tangent
            (fun r ↦ TotalSpace.mk' E (γ r) (V a r)) (Icc 0 1) t :=
          ((hsec.mdifferentiableOn (by simp)) (γ t) (hγ_in t ht).2).comp t (hγ_mdiff t ht)
            (fun r hr ↦ (hγ_in r hr).2)
        exact differentiableWithinAt_sectionCoord γ (V a) hlift
          (mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
      have hBdiff : ∀ ⦃Y Z : Π q : M, TangentSpace I q⦄, MDiffAt (T% Y) (γ t) →
          MDiffAt (T% Z) (γ t) → MDiffAt (fun q ↦ B q (Y q) (Z q)) (γ t) :=
        fun _ _ hY hZ ↦ by
          have h := ((hB (γ t)).mdifferentiableAt (by simp)).clm_bundle_apply₂ hY hZ
          simpa [mdifferentiableAt_section] using h
      have hBcompat : ∀ ⦃Y Z : Π q : M, TangentSpace I q⦄, MDiffAt (T% Y) (γ t) →
          MDiffAt (T% Z) (γ t) → ∀ ξ : TangentSpace I (γ t),
            mvfderiv I (fun q ↦ B q (Y q) (Z q)) (γ t) ξ =
              B (γ t) (cov Y (γ t) ξ) (Z (γ t)) + B (γ t) (Y (γ t)) (cov Z (γ t) ξ) :=
        fun Y Z hY hZ ξ ↦ by
          have hp := congr($(hpar (γ t) (hγ_in t ht).1) (Y (γ t)) (Z (γ t)) ξ)
          rw [cov.derivBilinearTensor_apply hBdiff hY hZ ξ] at hp
          simp only [zero_apply] at hp
          linarith
      have hprod := CovariantDerivative.hasDerivWithinAt_apply_alongCurveWithin
        (cov := cov) (b := B) hBdiff hBcompat (hγ_mdiff t ht) (hV_coord v) (hV_coord w)
      have hψ_eq : EqOn (fun r ↦ ψ r v w) (fun r ↦ B (γ r) (V v r) (V w r)) (Icc 0 1) :=
        fun r hr ↦ by simp [ψ, Φ, V, e.symmₗ_apply (hγ_in r hr).2]
      have hprod' := hprod.congr hψ_eq (hψ_eq ht)
      have halong (a : E) :
          alongCurveWithin cov γ (V a) (Icc 0 1) t =
            e.symmL ℝ (γ t) (Γ (γ t) a (c y - c z)) := by
        rw [← symmL_alongCurveInChartWithin cov γ (V a) (hγ_in t ht).2
          (hγ_mdiff t ht) (hV_coord a), alongCurveInChartWithin_apply]
        have hd_sec : derivWithin (sectionCoord ℝ (F := E) γ (V a) z) (Icc 0 1) t = 0 :=
          ((hasDerivWithinAt_const t (Icc 0 1) a).congr (hcoord_const a)
            (hcoord_const a ht)).derivWithin (huniq t ht)
        have hc_eq : EqOn (c ∘ γ) u (Icc 0 1) := fun r hr ↦ c.right_inv (hsub (hu_mem r hr)).1
        have hu_deriv : HasDerivWithinAt u (c y - c z) (Icc 0 1) t := by
          have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r) • c z + r • c y)
              (((0 : ℝ) - 1) • c z + (1 : ℝ) • c y) t :=
            HasDerivAt.add (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (c z))
              ((hasDerivAt_id t).smul_const (c y))
          convert h1.hasDerivWithinAt using 1
          simp [sub_eq_add_neg, add_comm]
        have hd_u : derivWithin (c ∘ γ) (Icc 0 1) t = c y - c z :=
          (hu_deriv.congr hc_eq (hc_eq ht)).derivWithin (huniq t ht)
        have hv_at : sectionCoord ℝ (F := E) γ (V a) z t = a := hcoord_const a ht
        change e.symmL ℝ (γ t)
            (derivWithin (sectionCoord ℝ (F := E) γ (V a) z) (Icc 0 1) t +
              Γ (γ t) (sectionCoord ℝ (F := E) γ (V a) z t)
                (derivWithin (c ∘ γ) (Icc 0 1) t)) = _
        rw [hd_sec, zero_add, hv_at, hd_u]
      have hderiv_val : derivWithin ψ (Icc 0 1) t v w =
          B (γ t) (alongCurveWithin cov γ (V v) (Icc 0 1) t) (V w t) +
            B (γ t) (V v t) (alongCurveWithin cov γ (V w) (Icc 0 1) t) :=
        (hev.derivWithin (huniq t ht)).symm.trans (hprod'.derivWithin (huniq t ht))
      rw [hderiv_val, halong v, halong w, hψ'_apply]
      have hsymm_eq (p q : E) :
          B (γ t) (e.symmL ℝ (γ t) p) (e.symmL ℝ (γ t) q) = ψ t p q := by
        simp [ψ, Φ, e.symmL_apply (hγ_in t ht).2, e.symmₗ_apply (hγ_in t ht).2]
      have hV_eq (a : E) : V a t = e.symmL ℝ (γ t) a :=
        (e.symmL_apply (hγ_in t ht).2 a).symm
      rw [hV_eq v, hV_eq w, hsymm_eq, hsymm_eq]
    have hMv_cont : ContinuousOn Mv (Icc 0 1) := by
      have hΓ_cont : ContinuousOn (fun t ↦ Γ (γ t)) (Icc 0 1) :=
        hΓ_smooth.continuousOn.comp hγ_smooth.continuousOn (fun t ht ↦ (hγ_in t ht).2)
      have hflip : ContinuousOn (fun t ↦ (Γ (γ t)).flip) (Icc 0 1) :=
        (ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp_continuousOn hΓ_cont
      exact hflip.clm_apply continuousOn_const
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hMv_cont
    let K : ℝ := 2 * max C 0
    have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖ψ' t‖ ≤ K * ‖ψ t‖ := by
      have hMt : ‖Mv t‖ ≤ max C 0 := (hC t ht).trans (le_max_left C 0)
      have h1 : ‖(ψ t).comp (Mv t)‖ ≤ ‖ψ t‖ * max C 0 :=
        (ContinuousLinearMap.opNorm_comp_le (ψ t) (Mv t)).trans
          (mul_le_mul_of_nonneg_left hMt (norm_nonneg _))
      have hflip_norm : ‖(ψ t).flip‖ = ‖ψ t‖ :=
        (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).norm_map (ψ t)
      have h2 : ‖((ψ t).flip.comp (Mv t)).flip‖ ≤ ‖ψ t‖ * max C 0 := by
        have hiso : ‖((ψ t).flip.comp (Mv t)).flip‖ = ‖(ψ t).flip.comp (Mv t)‖ :=
          (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).norm_map ((ψ t).flip.comp (Mv t))
        rw [hiso]
        exact (ContinuousLinearMap.opNorm_comp_le (ψ t).flip (Mv t)).trans
          (by rw [hflip_norm]; exact mul_le_mul_of_nonneg_left hMt (norm_nonneg _))
      calc ‖ψ' t‖
          ≤ ‖(ψ t).comp (Mv t)‖ + ‖((ψ t).flip.comp (Mv t)).flip‖ := norm_add_le _ _
        _ ≤ ‖ψ t‖ * max C 0 + ‖ψ t‖ * max C 0 := add_le_add h1 h2
        _ = K * ‖ψ t‖ := by simp only [K]; ring
    have hhasDeriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt ψ (ψ' t) (Icc 0 1) t := by
      rw [← hderiv_eq t ht]
      exact (hψ_diff t ht).hasDerivWithinAt
    have hψ1 : ψ 1 = 0 :=
      TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hhasDeriv hbound
        ⟨le_rfl, zero_le_one⟩ hψ0 1 ⟨zero_le_one, le_rfl⟩
    rw [show ψ 1 = Φ y from by simp [ψ, hγ1]] at hψ1
    ext u_vec w_vec
    have hu_vec := e.symmL_continuousLinearMapAt (R := ℝ) hy_in.2 u_vec
    have hw_vec := e.symmL_continuousLinearMapAt (R := ℝ) hy_in.2 w_vec
    rw [← hu_vec, ← hw_vec]
    have hval := congr($hψ1 (e.continuousLinearMapAt ℝ y u_vec)
      (e.continuousLinearMapAt ℝ y w_vec))
    simpa [Φ, e.symmL_apply hy_in.2, e.symmₗ_apply hy_in.2] using hval
  have hopen_ne : IsOpen {y | y ∈ U ∧ B y ≠ 0} := by
    rw [isOpen_iff_eventually]
    rintro z ⟨hzU, hBz⟩
    let e := trivializationAt E (TangentSpace I : M → Type _) z
    have hze : z ∈ e.baseSet := mem_baseSet_trivializationAt E _ z
    let Φ : M → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
      ((B y).toLinearMap₁₂.compl₁₂ (e.symmₗ ℝ y) (e.symmₗ ℝ y)).toContinuousBilinearMap
    have hΦ_cont : ContinuousAt Φ z :=
      (e.contMDiffOn_compl₁₂_symmₗ hB.contMDiffOn).continuousOn.continuousAt
        (e.open_baseSet.mem_nhds hze)
    have hΦz : Φ z ≠ 0 := by
      intro h0
      apply hBz
      ext u_vec w_vec
      rw [← e.symmL_continuousLinearMapAt (R := ℝ) hze u_vec,
        ← e.symmL_continuousLinearMapAt (R := ℝ) hze w_vec]
      have hval := congr($h0 (e.continuousLinearMapAt ℝ z u_vec)
        (e.continuousLinearMapAt ℝ z w_vec))
      simpa [Φ, e.symmL_apply hze, e.symmₗ_apply hze] using hval
    filter_upwards [hU.mem_nhds hzU, e.open_baseSet.mem_nhds hze,
      hΦ_cont.eventually_ne hΦz] with y hyU _ hΦy
    refine ⟨hyU, fun hBy ↦ hΦy ?_⟩
    ext v w
    simp [Φ, hBy]
  have hopen_eq : IsOpen {y | y ∈ U ∧ B y = 0} := by
    rw [isOpen_iff_eventually]
    rintro z ⟨hzU, hBz⟩
    exact hopen_zero z hzU hBz
  intro y hyU
  by_contra hy_ne
  classical
  have hcovU : U ⊆ {z | z ∈ U ∧ B z = 0} ∪ {z | z ∈ U ∧ B z ≠ 0} := fun z hz ↦
    if h : B z = 0 then Or.inl ⟨hz, h⟩ else Or.inr ⟨hz, h⟩
  obtain ⟨z, _, ⟨_, h1⟩, ⟨_, h2⟩⟩ :=
    hconn {z | z ∈ U ∧ B z = 0} {z | z ∈ U ∧ B z ≠ 0} hopen_eq hopen_ne hcovU
      ⟨x₀, hx₀, hx₀, hB₀⟩ ⟨y, hyU, hyU, hy_ne⟩
  exact h2 h1

local instance instContMDiffLeviCivitaParallel
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- Specialization of `eq_zero_of_isOpen_isPreconnected_derivBilinearTensor_eq_zero` to the
Levi-Civita connection `g.leviCivitaConnection` of a smooth nondegenerate metric `g`. -/
theorem eq_zero_of_isOpen_isPreconnected_leviCivita_derivBilinearTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (B x)))
    {U : Set M} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hpar : ∀ y ∈ U, g.leviCivitaConnection.derivBilinearTensor B y = 0)
    {x₀ : M} (hx₀ : x₀ ∈ U) (hB₀ : B x₀ = 0) :
    ∀ y ∈ U, B y = 0 :=
  eq_zero_of_isOpen_isPreconnected_derivBilinearTensor_eq_zero
    g.leviCivitaConnection hB hU hconn hpar hx₀ hB₀

/-- If the Ricci tensor is Levi-Civita parallel (`∇ Ric = 0`) on an open preconnected set `U` and
vanishes at one point `x₀ ∈ U`, then `Ric = 0` throughout `U`. -/
theorem ricciTensor_eq_zero_of_isOpen_isPreconnected_derivRicciTensor_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {U : Set M} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hpar : ∀ y ∈ U, g.leviCivitaConnection.derivRicciTensor y = 0)
    {x₀ : M} (hx₀ : x₀ ∈ U) (hR₀ : g.leviCivitaConnection.ricciTensor x₀ = 0) :
    ∀ y ∈ U, g.leviCivitaConnection.ricciTensor y = 0 := by
  intro y hyU
  have hzero := eq_zero_of_isOpen_isPreconnected_leviCivita_derivBilinearTensor_eq_zero g
    (contMDiff_ricciTensor_clm g.leviCivitaConnection) hU hconn
    (fun z hz ↦ by simpa only [CovariantDerivative.derivRicciTensor_def] using hpar z hz)
    hx₀ (by ext u v; simp [LinearMap.toContinuousBilinearMap_apply, hR₀]) y hyU
  ext u v
  simpa [LinearMap.toContinuousBilinearMap_apply] using congr($hzero u v)

end ParallelPropagation

end Papers.arxiv_2107_05389

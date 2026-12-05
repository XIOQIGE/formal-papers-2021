module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eftekhar Asgharzadeh, Morteza Faghfouri,
   "$\eta-$Ricci solitons on contact pseudo-metric manifolds", arXiv:2103.05052 (v1),
   https://arxiv.org/abs/2103.05052. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05052.ContactBasics
public import Papers.arxiv_2103_05052.YanoCalculus

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# $\eta$-Ricci Solitons on Sasakian and Contact Pseudo-Metric Manifolds

Formalizes the covariant-derivative Ricci identities on `K`-contact pseudo-metric manifolds,
the `η`-Einstein curvature equations for `η`-Ricci solitons on Sasakian pseudo-metric manifolds
(valid for both spacelike `ε = 1` and timelike `ε = -1` Reeb vector fields), the Ricci-norm
contraction identity on `η`-Einstein contact pseudo-metric manifolds, and the unified
classification of non-Killing `η`-Ricci solitons on Sasakian pseudo-metric manifolds.

## Main declarations

- `AlmostContactPseudoMetricStructure.covDerivRicciOp_ξ_of_isKContact`,
  `AlmostContactPseudoMetricStructure.covDerivRicciOp_along_ξ_of_isKContact`,
  `AlmostContactPseudoMetricStructure.IsSasakianPseudoMetric.covDerivRicciOp_along_ξ`:
  covariant derivatives of the Ricci operator `Q` on `K`-contact and Sasakian pseudo-metric
  manifolds.
- `AlmostContactPseudoMetricStructure.IsSasakianPseudoMetric.ricciOp_eq_of_isEtaRicciSoliton`,
  `ricciTensor_eq_of_isEtaRicciSoliton`, `isEtaEinsteinConst_of_isEtaRicciSoliton`,
  `isEtaEinstein_of_isEtaRicciSoliton`, `scalarCurvature_eq_of_isEtaRicciSoliton`, and the
  spacelike specializations `ricciTensor_eq_of_isEtaRicciSoliton_spacelike`,
  `scalarCurvature_eq_of_isEtaRicciSoliton_spacelike`.
- `AlmostContactPseudoMetricStructure.lieDerivConnTensor_eq_of_isEtaEinsteinConst`,
  `AlmostContactPseudoMetricStructure.ricciNormSq_add_eq_zero_of_isEtaEinsteinConst`:
  the Ricci-norm identity `Ric^{ij} Ric_{ij} + λ r + μ (ε a + b) = 0` on `η`-Einstein contact
  pseudo-metric solitons.
- `AlmostContactPseudoMetricStructure.IsSasakianPseudoMetric`:
  `soliton_param_eq_zero_of_isEtaRicciSoliton`, `isKillingField_iff_of_isEtaRicciSoliton`,
  `dHomotheticallyFixed_and_lieDerivPhi_eq_zero_of_not_isKillingField`, and
  `dHomotheticallyFixed_and_lieDerivPhi_eq_zero_of_not_isKillingField_spacelike`:
  characterization of Killing vs. non-Killing `η`-Ricci solitons on Sasakian pseudo-metric
  manifolds.

## Source correspondence

- Eftekhar Asgharzadeh and Morteza Faghfouri, *$\eta$-Ricci solitons on contact pseudo-metric
  manifolds*, `arXiv:2103.05052v1`:
  - Section 2, Lemma 2.1 (`main.tex:103–117`, `\label{pre:kContactCovDiffLemma}`, eqs. (14)–(15)).
  - Section 3, Theorem 3.1 (`main.tex:160–230`, `\label{thRicEq}`, repaired eqs. (18)–(19) valid
    for both `ε = ±1`, plus spacelike `ε = 1` specialization).
  - Section 3, Lemma 3.2 (`main.tex:234–267`, `\label{etaRicciFormula}`, eq. (29)).
  - Section 3, Theorem 3.3 (`main.tex:269–313`, repaired unified statement for both `ε = ±1` and
    spacelike Theorem 3.3(b) specialization).

## Formalization notes

For timelike `ξ` (`ε = -1`), `R(X, ξ)(𝓛_V ξ) = η(𝓛_V ξ) X - ε g(X, 𝓛_V ξ) ξ` carries the
factor `ε`, so `(𝓛_V η)(X)` cancels for both `ε = ±1`. The repaired Theorem 3.1 formulas and
unified Theorem 3.3 statement hold uniformly for `ε = ±1` and specialize to eqs. (18)–(19)
when `ε = 1`. Lemma 3.2 (`ricciNormSq_add_eq_zero_of_isEtaEinsteinConst`) also adds the
implicit `η`-Ricci soliton hypothesis `hsol : S.IsEtaRicciSoliton V lam mu`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_05052

open Bundle CovariantDerivative FiberBundle TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace AlmostContactPseudoMetricStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-! ### Private Utilities -/

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiff_ξ' (S : AlmostContactPseudoMetricStructure g) : CMDiff ∞ (T% S.ξ) :=
  S.contMDiff_ξ

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiff_φ_apply' (S : AlmostContactPseudoMetricStructure g)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun y ↦ S.φ y (X y)) := S.contMDiff_φ_apply hX

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem mdOf {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) (x : M) :
    MDiffAt (T% W) x := hW.contMDiffAt.mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem eq_of_apply_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    {u v : TangentSpace I x} (h : ∀ w : TangentSpace I x, g x u w = g x v w) : u = v :=
  sub_eq_zero.mp ((g.nondegenerate x).1 _ fun w ↦ by
    change g x (u - v) w = 0; rw [map_sub, sub_apply, h w, sub_self])

private theorem eq_of_apply_contMDiff_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {x : M} {u v : TangentSpace I x}
    (h : ∀ ⦃Z : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% Z) → g x u (Z x) = g x v (Z x)) :
    u = v := eq_of_apply_eq g fun w ↦ by
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w; exact h hZ

omit [T2Space M] in
private theorem cov_const_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (c : ℝ)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ c • Y y) x u = c • g.leviCivitaConnection Y x u := by
  change g.leviCivitaConnection ((fun _ : M ↦ c) • Y) x u = _
  rw [(g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)).leibniz hY
    mdifferentiableAt_const (Set.mem_univ x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const,
    zero_apply, zero_smul, add_zero]

omit [T2Space M] in
private theorem cov_sub (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Y Z : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ Y y - Z y) x u =
      g.leviCivitaConnection Y x u - g.leviCivitaConnection Z x u := by
  change g.leviCivitaConnection (Y - Z) x u = _
  simpa only [sub_apply] using congrArg (· u)
    (g.leviCivitaConnection.isCovariantDerivativeOnUniv.sub (x := x) hY hZ)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem sum_smul_metric_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    (σ : ι → ℝ) (hσ : ∀ i, σ i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then σ i else 0)
    (u : TangentSpace I x) : ∑ i, (σ i * g x u (b i)) • b i = u := by
  have hbk (k : ι) : g x (∑ i, (σ i * g x u (b i)) • b i) (b k) = g x u (b k) := by
    rw [map_sum, sum_apply]
    simp only [map_smul, smul_apply, smul_eq_mul, hb, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    linear_combination g x u (b k) * (by simpa [sq] using hσ k : σ k * σ k = 1)
  refine eq_of_apply_eq g fun w ↦ ?_
  rw [← b.sum_repr w, map_sum (g x _), map_sum (g x u)]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul, hbk k]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem sum_metric_mul_metric_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    (σ : ι → ℝ) (hσ : ∀ i, σ i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then σ i else 0)
    (u v : TangentSpace I x) : ∑ i, σ i * g x u (b i) * g x v (b i) = g x u v := by
  conv_rhs => rw [← sum_smul_metric_eq g x b σ hσ hb u]
  rw [map_sum, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_apply, smul_eq_mul, g.apply_comm x (b i) v]

omit [T2Space M] in
private theorem trace_eq_sum_pseudoOrthonormal (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    (σ : ι → ℝ) (hσ : ∀ i, σ i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then σ i else 0)
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) T = ∑ i, σ i * g x (T (b i)) (b i) := by
  rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b σ hσ
      (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)]; rfl

private theorem trace_hom_eq_zero_of_trace_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (A : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y)
    (hA : ∀ ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% fun y ↦ A y (X y)))
    (htr : ∀ y : M, LinearMap.trace ℝ (TangentSpace I y) (A y) = 0) (x : M) (v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (g.leviCivitaConnection.hom g.leviCivitaConnection
      (fun y ↦ (A y).toContinuousLinearMap) x v).toLinearMap = 0 := by
  classical
  set cov := g.leviCivitaConnection
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let fb := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) fb hx
  have hFx (k : Fin (Module.finrank ℝ E)) : F k x = e.localFrame fb k x := (hFeq k).self_of_nhds
  have hAF (k : Fin (Module.finrank ℝ E)) : CMDiff ∞ (T% fun y ↦ A y (F k y)) := hA (hF k)
  have htr_ev : (fun _ : M ↦ (0 : ℝ)) =ᶠ[𝓝 x]
      fun y ↦ ∑ k, e.localFrameCoeff I fb k y (A y (F k y)) := by
    filter_upwards [e.open_baseSet.mem_nhds hx, Filter.eventually_all.2 hFeq] with y hy hFy
    rw [← htr y, trace_eq_sum_localFrameCoeff I fb hy (A y)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hFy k]
  have hV_tr : ∑ k, mvfderiv I (fun y ↦ e.localFrameCoeff I fb k y (A y (F k y))) x v = 0 := by
    have hH : HasMFDerivAt I 𝓘(ℝ) (∑ k, fun y ↦ e.localFrameCoeff I fb k y (A y (F k y))) x
        (∑ k, mvfderiv I (fun y ↦ e.localFrameCoeff I fb k y (A y (F k y))) x) :=
      HasMFDerivAt.sum fun k _ ↦ (mdifferentiableAt_localFrameCoeff fb hx
        (mdOf (hAF k) x) k).hasMFDerivAt
    have h0 : (0 : ℝ) = mvfderiv I (fun y ↦ ∑ k, e.localFrameCoeff I fb k y (A y (F k y))) x v := by
      rw [← htr_ev.mvfderiv_eq, mvfderiv_const, zero_apply]
    have h1 : mvfderiv I (fun y ↦ ∑ k, e.localFrameCoeff I fb k y (A y (F k y))) x v =
        ∑ k, mvfderiv I (fun y ↦ e.localFrameCoeff I fb k y (A y (F k y))) x v := by
      rw [show (fun y ↦ ∑ k, e.localFrameCoeff I fb k y (A y (F k y))) =
        ∑ k, fun y ↦ e.localFrameCoeff I fb k y (A y (F k y)) from by ext y; simp,
        mvfderiv_apply_eq_mfderiv_apply, hH.mfderiv]; exact _root_.sum_apply ..
    linarith
  let A_clm (y : M) := (A y).toContinuousLinearMap
  have hAclm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A_clm y)) := by
    rw [contMDiff_hom_iff]; intro X hX; exact hA hX
  have hcov_coeff {σ : Π y : M, TangentSpace I y} (hσ : MDiffAt (T% σ) x)
      (k : Fin (Module.finrank ℝ E)) : e.localFrameCoeff I fb k x (cov σ x v) =
        mvfderiv I (fun y ↦ e.localFrameCoeff I fb k y (σ y)) x v +
          ∑ j, e.localFrameCoeff I fb j x (σ x) *
            e.localFrameCoeff I fb k x (cov (e.localFrame fb j) x v) := by
    rw [covariantDerivative_eq_frameCovariantDerivative_add_sum fb
      (cov.isCovariantDerivativeOnUniv.mono (Set.subset_univ _)) hx hσ, add_apply,
      frameCovariantDerivative_apply, sum_apply, map_add, map_sum, map_sum]
    simp only [smul_apply, map_smul, localFrameCoeff_localFrame fb hx, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, LinearMap.piApply_apply]
  have hcancel : ∑ k, ∑ j, e.localFrameCoeff I fb j x (A x (F k x)) *
      e.localFrameCoeff I fb k x (cov (e.localFrame fb j) x v) =
      ∑ k, e.localFrameCoeff I fb k x (A x (cov (F k) x v)) := by
    have hFk (k : Fin (Module.finrank ℝ E)) : cov (F k) x v = cov (e.localFrame fb k) x v :=
      congrArg (· v) (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (mdOf (hF k) x) (((e.contMDiffOn_localFrame_baseSet ∞ fb k).contMDiffAt
          (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)) Filter.univ_mem (hFeq k))
    have hstep (k : Fin (Module.finrank ℝ E)) : e.localFrameCoeff I fb k x (A x (cov (F k) x v)) =
        ∑ j, e.localFrameCoeff I fb j x (cov (e.localFrame fb k) x v) *
          e.localFrameCoeff I fb k x (A x (F j x)) := by
      rw [hFk k]; conv_lhs => rw [show cov (e.localFrame fb k) x v =
        ∑ j, e.localFrameCoeff I fb j x (cov (e.localFrame fb k) x v) • e.localFrame fb j x from by
          simpa only [FiberBundle.extend_apply_self] using e.eq_sum_localFrameCoeff_smul (I := I)
            (b := fb) (s := FiberBundle.extend E (cov (e.localFrame fb k) x v)) hx]
      simp only [map_sum, map_smul, smul_eq_mul, ← hFx]
    simp_rw [hstep]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hterm (k : Fin (Module.finrank ℝ E)) :
      e.localFrameCoeff I fb k x ((cov.hom cov A_clm x v).toLinearMap (e.localFrame fb k x)) =
        mvfderiv I (fun y ↦ e.localFrameCoeff I fb k y (A y (F k y))) x v +
          ∑ j, e.localFrameCoeff I fb j x (A x (F k x)) *
            e.localFrameCoeff I fb k x (cov (e.localFrame fb j) x v) -
          e.localFrameCoeff I fb k x (A x (cov (F k) x v)) := by
    rw [ContinuousLinearMap.coe_coe, ← hFx k, cov.hom_apply cov
      ((hAclm x).mdifferentiableAt (by simp)) (mdOf (hF k) x) v, map_sub]
    exact congrArg (· - _) (hcov_coeff (mdOf (hAF k) x) k)
  rw [trace_eq_sum_localFrameCoeff I fb hx, Finset.sum_congr rfl fun k _ ↦ hterm k,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hV_tr, hcancel]; ring

omit [T2Space M] in
private theorem mdifferentiableAt_lieDerivMetric_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {V σ τ : Π x : M, TangentSpace I x} {x : M}
    (hV : CMDiff ∞ (T% V)) (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap
      (σ y) (τ y)) x := by
  set cov := g.leviCivitaConnection
  have hVd := (((inferInstance : ContMDiffCovariantDerivative cov ∞).contMDiff.contMDiff
    hV.contMDiffOn).contMDiffAt Filter.univ_mem).mdifferentiableAt (x := x) (by simp)
  have hfun : (fun y ↦ (g.lieDerivMetric cov V y).toContinuousBilinearMap (σ y) (τ y)) =
      (fun y ↦ g y (cov V y (σ y)) (τ y)) + fun y ↦ g y (σ y) (cov V y (τ y)) :=
    funext fun y ↦ by rw [LinearMap.toContinuousBilinearMap_apply, g.lieDerivMetric_apply]; rfl
  rw [hfun]
  exact (g.mdifferentiableAt_apply (hVd.clm_bundle_apply hσ) hτ).add
    (g.mdifferentiableAt_apply hσ (hVd.clm_bundle_apply hτ))

private theorem covDerivRicciOp_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) {Y Z : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    g x (covDerivRicciOp g X Y x) (Z x) = g x (covDerivRicciOp g X Z x) (Y x) := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hmc := hlc.isMetricCompatible
  have hfun : (fun y ↦ g y (g.ricciOp g.leviCivitaConnection y (Y y)) (Z y)) =
      fun y ↦ g y (Y y) (g.ricciOp g.leviCivitaConnection y (Z y)) :=
    funext fun y ↦ hlc.apply_ricciOp_comm y (Y y) (Z y)
  have h1 := hmc.mvfderiv_eq (mdifferentiableAt_ricciOp_apply g (mdOf hY x)) (mdOf hZ x) (X x)
  have h2 := hmc.mvfderiv_eq (mdOf hY x) (mdifferentiableAt_ricciOp_apply g (mdOf hZ x)) (X x)
  rw [hfun] at h1
  rw [covDerivRicciOp_def, covDerivRicciOp_def, map_sub, sub_apply, map_sub, sub_apply,
    hlc.apply_ricciOp_comm x (g.leviCivitaConnection Y x (X x)) (Z x),
    hlc.apply_ricciOp_comm x (g.leviCivitaConnection Z x (X x)) (Y x),
    g.apply_comm x (g.leviCivitaConnection (fun y ↦ g.ricciOp g.leviCivitaConnection y (Z y))
      x (X x)) (Y x),
    g.apply_comm x (g.leviCivitaConnection Z x (X x)) (g.ricciOp g.leviCivitaConnection x (Y x))]
  linarith

private theorem derivBilinearTensor_lieDerivMetric_of_soliton
    {S : AlmostContactPseudoMetricStructure g} {V : Π x : M, TangentSpace I x} {lam mu : ℝ}
    (hsol : S.IsEtaRicciSoliton V lam mu)
    (X : Π x : M, TangentSpace I x) {Y Z : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    g.leviCivitaConnection.derivBilinearTensor
        (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap)
        x (Y x) (Z x) (X x) =
      -2 * g x (covDerivRicciOp g X Y x) (Z x) -
        2 * mu * (S.covDerivEta X Y x * S.η x (Z x) + S.η x (Y x) * S.covDerivEta X Z x) := by
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hL : ∀ y u v,
      (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap u v =
      (-2 : ℝ) * g y (g.ricciOp g.leviCivitaConnection y u) v + (-2 * lam) * g y u v +
        (-2 * mu) * (S.η y u * S.η y v) := fun y u v ↦ by
    rw [LinearMap.toContinuousBilinearMap_apply, g.apply_ricciOp_apply]
    have hs := hsol.soliton_eq y u v; linarith
  have hfun : (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap
        (Y y) (Z y)) =
      (((-2 : ℝ) • fun y ↦ g y (g.ricciOp g.leviCivitaConnection y (Y y)) (Z y)) +
        ((-2 * lam) • fun y ↦ g y (Y y) (Z y))) +
        ((-2 * mu) • ((fun y ↦ S.η y (Y y)) * (fun y ↦ S.η y (Z y)))) :=
    funext fun y ↦ by simpa [Pi.add_apply, Pi.smul_apply, Pi.mul_apply] using hL y (Y y) (Z y)
  have hdQ := g.mdifferentiableAt_apply (mdifferentiableAt_ricciOp_apply g (mdOf hY x)) (mdOf hZ x)
  have hdG := g.mdifferentiableAt_apply (mdOf hY x) (mdOf hZ x)
  have hdηY := S.mdifferentiableAt_η_apply hY x; have hdηZ := S.mdifferentiableAt_η_apply hZ x
  rw [g.leviCivitaConnection.derivBilinearTensor_apply (fun _ _ hσ hτ ↦
        mdifferentiableAt_lieDerivMetric_apply g hsol.contMDiff hσ hτ)
      (mdOf hY x) (mdOf hZ x) (X x),
    hfun, mvfderiv_add ((hdQ.const_smul (-2)).add (hdG.const_smul (-2 * lam)))
      ((hdηY.mul hdηZ).const_smul (-2 * mu)),
    mvfderiv_add (hdQ.const_smul (-2)) (hdG.const_smul (-2 * lam)),
    TauCeti.mvfderiv_const_smul_field, TauCeti.mvfderiv_const_smul_field,
    TauCeti.mvfderiv_const_smul_field, mvfderiv_mul hdηY hdηZ]
  simp only [add_apply, smul_apply, smul_eq_mul,
    hmc.mvfderiv_eq (mdifferentiableAt_ricciOp_apply g (mdOf hY x)) (mdOf hZ x) (X x),
    hmc.mvfderiv_eq (mdOf hY x) (mdOf hZ x) (X x), hL, covDerivRicciOp_def, covDerivEta_def,
    map_sub, sub_apply]
  ring

/-! ### 1. Covariant Derivatives of the Ricci Operator on `K`-Contact Manifolds (Lemma 2.1) -/

/-- On a `(2n + 1)`-dimensional `K`-contact pseudo-metric manifold,
`(∇_X Q) ξ = -2n φ X + ε Q(φ X)`. -/
theorem covDerivRicciOp_ξ_of_isKContact (S : AlmostContactPseudoMetricStructure g)
    (hk : S.IsKContactPseudoMetric) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    (X : Π x : M, TangentSpace I x) (x : M) :
    covDerivRicciOp g X S.ξ x =
      (-(2 * (n : ℝ))) • S.φ x (X x) +
        S.eps • g.ricciOp g.leviCivitaConnection x (S.φ x (X x)) := by
  have hQξ : (fun y ↦ g.ricciOp g.leviCivitaConnection y (S.ξ y)) =
      fun y ↦ (2 * (n : ℝ) * S.eps) • S.ξ y :=
    funext fun y ↦ S.ricciOp_ξ_of_isKContact hk hdim y
  rw [covDerivRicciOp_def, hQξ, cov_const_smul g (2 * (n : ℝ) * S.eps) (S.mdifferentiableAt_ξ x),
    S.covDeriv_ξ_eq_of_isKContact hk x (X x), map_smul, smul_smul,
    show 2 * (n : ℝ) * S.eps * -S.eps = -(2 * (n : ℝ)) by
      rcases S.eps_eq_one_or_neg_one with h | h <;> rw [h] <;> ring]
  module

/-- On a `K`-contact pseudo-metric manifold, `(∇_ξ Q) X = ε (Q(φ X) - φ(Q X))` for any smooth
vector field `X`. -/
theorem covDerivRicciOp_along_ξ_of_isKContact (S : AlmostContactPseudoMetricStructure g)
    (hk : S.IsKContactPseudoMetric) {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X))
    (x : M) :
    covDerivRicciOp g S.ξ X x =
      S.eps • (g.ricciOp g.leviCivitaConnection x (S.φ x (X x)) -
        S.φ x (g.ricciOp g.leviCivitaConnection x (X x))) := by
  refine eq_of_apply_contMDiff_eq g fun Y hY ↦ ?_
  have h0 := lieDerivRicci_eq_zero_of_isKillingField hk.2 S.contMDiff_ξ' hX hY x
  rw [lieDerivRicci_eq_apply_covDerivRicciOp g S.contMDiff_ξ' hX hY x,
    S.covDeriv_ξ_eq_of_isKContact hk x (X x), S.covDeriv_ξ_eq_of_isKContact hk x (Y x),
    map_smul, map_add, map_smul, map_smul, add_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    S.metric_φ_right x (g.ricciOp g.leviCivitaConnection x (X x)) (Y x)] at h0
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
  linarith

namespace IsSasakianPseudoMetric

/-- On a Sasakian pseudo-metric manifold, the Ricci operator `Q` is parallel along `ξ`:
`(∇_ξ Q) X = 0` for every smooth vector field `X`. -/
theorem covDerivRicciOp_along_ξ {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X))
    (x : M) : covDerivRicciOp g S.ξ X x = 0 := by
  rw [S.covDerivRicciOp_along_ξ_of_isKContact hs.isKContactPseudoMetric hX x, hs.ricciOp_comp_φ,
    sub_self, smul_zero]

/-! ### 2. Sasakian `η`-Ricci Solitons Are `η`-Einstein (Theorem 3.1) -/

private theorem curvatureTensor_ξ_right {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) (x : M) (u w : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u (S.ξ x) w =
      S.η x w • u - (S.eps * g x u w) • S.ξ x := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  refine eq_of_apply_eq g fun z ↦ ?_
  rw [hlc.apply_curvatureTensor_swap_pairs, hlc.apply_curvatureTensor_eq_neg,
    hs.curvatureTensor_ξ x w z]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, S.metric_ξ_left]
  rw [g.apply_comm x u z]
  rcases S.eps_eq_one_or_neg_one with h | h <;> rw [h] <;> ring

private theorem lieDerivConnTensor_ξ_of_isEtaRicciSoliton
    {S : AlmostContactPseudoMetricStructure g} (hs : S.IsSasakianPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    (x : M) (u : TangentSpace I x) :
    lieDerivConnTensor g V x u (S.ξ x) =
      (4 * (n : ℝ) + 2 * mu) • S.φ x u -
        (2 * S.eps) • g.ricciOp g.leviCivitaConnection x (S.φ x u) := by
  have hk := hs.isKContactPseudoMetric
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  refine eq_of_apply_contMDiff_eq g fun Z hZ ↦ ?_
  have h2 := two_mul_apply_lieDerivConnTensor g hsol.contMDiff x (X x) (S.ξ x) (Z x)
  rw [derivBilinearTensor_lieDerivMetric_of_soliton hsol X S.contMDiff_ξ' hZ x,
    derivBilinearTensor_lieDerivMetric_of_soliton hsol S.ξ hZ hX x,
    derivBilinearTensor_lieDerivMetric_of_soliton hsol Z hX S.contMDiff_ξ' x,
    hs.covDerivRicciOp_along_ξ hZ x, covDerivRicciOp_comm g Z hX S.contMDiff_ξ' x,
    S.covDerivRicciOp_ξ_of_isKContact hk hdim Z x,
    S.covDerivRicciOp_ξ_of_isKContact hk hdim X x,
    S.covDerivEta_eq_of_isKContact hk X S.contMDiff_ξ' x,
    S.covDerivEta_eq_of_isKContact hk X hZ x,
    S.covDerivEta_eq_of_isKContact hk S.ξ hZ x,
    S.covDerivEta_eq_of_isKContact hk S.ξ hX x,
    S.covDerivEta_eq_of_isKContact hk Z hX x,
    S.covDerivEta_eq_of_isKContact hk Z S.contMDiff_ξ' x] at h2
  simp only [S.φ_ξ, S.η_ξ, S.metric_ξ_left, S.η_φ, map_zero, zero_apply, map_add, map_smul,
    add_apply, smul_apply, smul_eq_mul, map_sub, sub_apply] at h2 ⊢
  rw [S.metric_φ_left x (Z x) (X x), g.apply_comm x (Z x) (S.φ x (X x)),
    hlc.apply_ricciOp_comm x (S.φ x (Z x)) (X x), S.metric_φ_left x (Z x),
    g.apply_comm x (Z x) (S.φ x (g.ricciOp g.leviCivitaConnection x (X x))),
    ← hs.ricciOp_comp_φ x (X x), S.metric_φ_right x (X x) (Z x)] at h2
  linarith

private theorem covDerivLieDerivConn_ξ_of_isEtaRicciSoliton
    {S : AlmostContactPseudoMetricStructure g} (hs : S.IsSasakianPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    covDerivLieDerivConn g V Y X S.ξ x =
      S.eps • lieDerivConnTensor g V x (X x) (S.φ x (Y x)) +
        (2 * mu * g x (X x) (Y x)) • S.ξ x -
        ((4 * (n : ℝ) + 2 * mu) * S.eps * S.η x (X x)) • Y x -
        (2 * S.eps) • covDerivRicciOp g Y (fun y ↦ S.φ y (X y)) x +
        (2 * S.η x (X x)) • g.ricciOp g.leviCivitaConnection x (Y x) := by
  have hk := hs.isKContactPseudoMetric
  have hfun : (fun y ↦ lieDerivConnTensor g V y (X y) (S.ξ y)) =
      fun y ↦ (4 * (n : ℝ) + 2 * mu) • S.φ y (X y) -
        (2 * S.eps) • g.ricciOp g.leviCivitaConnection y (S.φ y (X y)) :=
    funext fun y ↦ hs.lieDerivConnTensor_ξ_of_isEtaRicciSoliton hdim hsol y (X y)
  have hφX := S.contMDiff_φ_apply' hX
  have hQφX := contMDiff_ricciOp_apply g hφX
  have h1d : MDiffAt (T% fun y ↦ (4 * (n : ℝ) + 2 * mu) • S.φ y (X y)) x :=
    (mdifferentiableAt_const (c := 4 * (n : ℝ) + 2 * mu)).smul_section (mdOf hφX x)
  have h2d : MDiffAt (T% fun y ↦ (2 * S.eps) • g.ricciOp g.leviCivitaConnection y (S.φ y (X y)))
      x := (mdifferentiableAt_const (c := 2 * S.eps)).smul_section (mdOf hQφX x)
  have hcov_φ : g.leviCivitaConnection (fun y ↦ S.φ y (X y)) x (Y x) =
      S.covDerivPhi Y X x + S.φ x (g.leviCivitaConnection X x (Y x)) := by
    rw [covDerivPhi_def]; abel
  have hcov_Qφ : g.leviCivitaConnection (fun y ↦ g.ricciOp g.leviCivitaConnection y (S.φ y (X y)))
      x (Y x) = covDerivRicciOp g Y (fun y ↦ S.φ y (X y)) x +
        g.ricciOp g.leviCivitaConnection x (S.covDerivPhi Y X x) +
        g.ricciOp g.leviCivitaConnection x (S.φ x (g.leviCivitaConnection X x (Y x))) := by
    rw [covDerivRicciOp_def, hcov_φ, map_add]; abel
  rw [covDerivLieDerivConn_def, hfun, cov_sub g h1d h2d (Y x),
    cov_const_smul g (4 * (n : ℝ) + 2 * mu) (mdOf hφX x) (Y x),
    cov_const_smul g (2 * S.eps) (mdOf hQφX x) (Y x),
    hcov_φ, hcov_Qφ, hs.lieDerivConnTensor_ξ_of_isEtaRicciSoliton hdim hsol x _,
    S.covDeriv_ξ_eq_of_isKContact hk x (Y x), lieDerivConnTensor_smul_right,
    hs.covDerivPhi_eq hY hX x, map_sub, map_smul, map_smul,
    S.ricciOp_ξ_of_isKContact hk hdim x, g.apply_comm x (Y x) (X x)]
  simp only [smul_add, smul_sub, smul_smul, neg_smul, sub_neg_eq_add]
  rcases S.eps_eq_one_or_neg_one with h | h <;> simp only [h] <;> module

private theorem lieDerivCurvature_ξ_ξ_eq_ricciOp
    {S : AlmostContactPseudoMetricStructure g} (hs : S.IsSasakianPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivCurvature g V X S.ξ S.ξ x =
      (4 : ℝ) • g.ricciOp g.leviCivitaConnection x (X x) -
        (4 * S.eps * (2 * (n : ℝ) + mu)) • X x +
        (4 * mu * S.eps * S.η x (X x)) • S.ξ x := by
  have hk := hs.isKContactPseudoMetric
  have hφξ0 : covDerivRicciOp g X (fun y ↦ S.φ y (S.ξ y)) x = 0 := by
    rw [covDerivRicciOp_def,
      show (fun y ↦ g.ricciOp g.leviCivitaConnection y (S.φ y (S.ξ y))) = 0 from
        funext fun y ↦ by simp,
      show (fun y ↦ S.φ y (S.ξ y)) = 0 from funext S.φ_ξ, g.leviCivitaConnection.zero]
    simp
  rw [lieDerivCurvature_eq_sub_covDerivLieDerivConn g hsol.contMDiff hX S.contMDiff_ξ'
        S.contMDiff_ξ' x,
    hs.covDerivLieDerivConn_ξ_of_isEtaRicciSoliton hdim hsol S.contMDiff_ξ' hX x,
    hs.covDerivLieDerivConn_ξ_of_isEtaRicciSoliton hdim hsol hX S.contMDiff_ξ' x,
    hs.covDerivRicciOp_along_ξ (S.contMDiff_φ_apply' hX) x, hφξ0,
    lieDerivConnTensor_comm g hsol.contMDiff x (S.ξ x) (S.φ x (X x)),
    hs.lieDerivConnTensor_ξ_of_isEtaRicciSoliton hdim hsol x (S.φ x (X x)),
    S.φ_ξ, lieDerivConnTensor_zero_right, S.η_ξ, S.ricciOp_ξ_of_isKContact hk hdim x,
    S.φ_apply_φ, g.apply_comm x (S.ξ x) (X x), map_add, map_neg, map_smul,
    S.ricciOp_ξ_of_isKContact hk hdim x]
  simp only [smul_zero, sub_zero, smul_sub, smul_add, smul_neg, smul_smul]
  rcases S.eps_eq_one_or_neg_one with h | h <;> simp only [h] <;> module

private theorem lieDerivEta_sub_metric_mlieBracket_ξ
    {S : AlmostContactPseudoMetricStructure g} (hk : S.IsKContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.eps * S.lieDerivEta V X x - g x (X x) (mlieBracket I V S.ξ x) +
      2 * (2 * (n : ℝ) + lam * S.eps + mu) * S.η x (X x) = 0 := by
  have h := hsol.soliton_eq x (X x) (S.ξ x)
  rw [g.isLeviCivitaConnection_leviCivitaConnection.lieDerivMetric_eq_mvfderiv
        (mdOf hsol.contMDiff x) (mdOf hX x) (S.mdifferentiableAt_ξ x),
    show (fun y ↦ g y (X y) (S.ξ y)) = S.eps • fun y ↦ S.η y (X y) from
      funext fun y ↦ S.metric_ξ_right y (X y),
    TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul, S.metric_ξ_right,
    S.ricciTensor_ξ_of_isKContact hk hdim x (X x), S.metric_ξ_right, S.η_ξ] at h
  rw [lieDerivEta_def]; linarith

private theorem η_mlieBracket_ξ_of_isEtaRicciSoliton
    {S : AlmostContactPseudoMetricStructure g} (hk : S.IsKContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    (x : M) :
    S.η x (mlieBracket I V S.ξ x) = 2 * (n : ℝ) * S.eps + lam + mu * S.eps := by
  have h := lieDerivEta_sub_metric_mlieBracket_ξ hk hdim hsol S.contMDiff_ξ' x
  rw [lieDerivEta_def, show (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) from funext S.η_ξ,
    mvfderiv_const, zero_apply, zero_sub, S.metric_ξ_left, S.η_ξ, mul_one] at h
  rcases S.eps_eq_one_or_neg_one with he | he <;> rw [he] at h ⊢ <;> linarith

private theorem lieDerivEta_ξ_of_isEtaRicciSoliton
    {S : AlmostContactPseudoMetricStructure g} (hk : S.IsKContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    (x : M) :
    S.lieDerivEta V S.ξ x = -(2 * (n : ℝ) * S.eps + lam + mu * S.eps) := by
  rw [lieDerivEta_def, show (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) from funext S.η_ξ,
    mvfderiv_const, zero_apply, zero_sub, η_mlieBracket_ξ_of_isEtaRicciSoliton hk hdim hsol x]

private theorem lieDerivCurvature_ξ_ξ_eq_param
    {S : AlmostContactPseudoMetricStructure g} (hs : S.IsSasakianPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivCurvature g V X S.ξ S.ξ x =
      (-2 * (2 * (n : ℝ) * S.eps + lam + mu * S.eps)) • X x +
        (2 * (2 * (n : ℝ) * S.eps + lam + mu * S.eps) * S.η x (X x)) • S.ξ x := by
  have hk := hs.isKContactPseudoMetric
  have hRfun : (fun y ↦ g.leviCivitaConnection.curvatureTensor y (X y) (S.ξ y) (S.ξ y)) =
      X + -((fun y ↦ S.η y (X y)) • S.ξ) :=
    funext fun y ↦ by
      rw [S.curvatureTensor_ξ_ξ_of_isKContact hk y (X y)]; simp [sub_eq_add_neg]
  have h217 := lieDerivEta_sub_metric_mlieBracket_ξ hk hdim hsol hX x
  have h218 := η_mlieBracket_ξ_of_isEtaRicciSoliton hk hdim hsol x
  have hcancel : S.eps * g x (X x) (mlieBracket I V S.ξ x) - S.lieDerivEta V X x =
      2 * (2 * (n : ℝ) * S.eps + lam + mu * S.eps) * S.η x (X x) := by
    rcases S.eps_eq_one_or_neg_one with he | he <;> rw [he] at h217 ⊢ <;> linarith
  rw [lieDerivCurvature_def, hRfun,
    mlieBracket_add_right (mdOf hX x)
      (((S.contMDiff_η_apply hX).smul_section S.contMDiff_ξ').neg_section.mdifferentiableAt
        (by simp)),
    mlieBracket_neg_right,
    mlieBracket_smul_right (S.mdifferentiableAt_η_apply hX x) (S.mdifferentiableAt_ξ x),
    S.curvatureTensor_ξ_ξ_of_isKContact hk x (mlieBracket I V X x),
    hs.curvatureTensor_ξ x (X x) (mlieBracket I V S.ξ x),
    hs.curvatureTensor_ξ_right x (X x) (mlieBracket I V S.ξ x)]
  have hcomb : mlieBracket I V X x +
      -(mvfderiv I (fun y ↦ S.η y (X y)) x (V x) • S.ξ x +
        S.η x (X x) • mlieBracket I V S.ξ x) -
      (mlieBracket I V X x - S.η x (mlieBracket I V X x) • S.ξ x) -
      (S.η x (mlieBracket I V S.ξ x) • X x - S.η x (X x) • mlieBracket I V S.ξ x) -
      (S.η x (mlieBracket I V S.ξ x) • X x -
        (S.eps * g x (X x) (mlieBracket I V S.ξ x)) • S.ξ x) =
      (-2 * S.η x (mlieBracket I V S.ξ x)) • X x +
        (S.eps * g x (X x) (mlieBracket I V S.ξ x) - S.lieDerivEta V X x) • S.ξ x := by
    rw [lieDerivEta_def]; module
  rw [hcomb, h218, hcancel]

/-- **Sasakian `η`-Ricci soliton Ricci operator formula** (valid for both `ε = ±1`): on a
`(2n + 1)`-dimensional Sasakian pseudo-metric manifold admitting an `η`-Ricci soliton
`(g, V, λ, μ)`, `Q u = (n ε + (μ ε - λ) / 2) u + (n ε + (λ - μ ε) / 2) η(u) ξ`. -/
theorem ricciOp_eq_of_isEtaRicciSoliton {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    (x : M) (u : TangentSpace I x) :
    g.ricciOp g.leviCivitaConnection x u =
      ((n : ℝ) * S.eps + (mu * S.eps - lam) / 2) • u +
        ((n : ℝ) * S.eps + (lam - mu * S.eps) / 2) • S.η x u • S.ξ x := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have h1 := hs.lieDerivCurvature_ξ_ξ_eq_ricciOp hdim hsol hX x
  have h2 := hs.lieDerivCurvature_ξ_ξ_eq_param hdim hsol hX x
  have heq : (4 : ℝ) • g.ricciOp g.leviCivitaConnection x (X x) =
      (4 * ((n : ℝ) * S.eps + (mu * S.eps - lam) / 2)) • X x +
        (4 * (((n : ℝ) * S.eps + (lam - mu * S.eps) / 2) * S.η x (X x))) • S.ξ x := by
    have hdiff := h1.symm.trans h2
    linear_combination (norm := module) hdiff
  have h4 := congrArg ((4⁻¹ : ℝ) • ·) heq
  simpa only [smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0),
    one_mul, one_smul] using h4

/-- **Sasakian `η`-Ricci soliton Ricci tensor formula** (valid for both `ε = ±1`): on a
`(2n + 1)`-dimensional Sasakian pseudo-metric manifold admitting an `η`-Ricci soliton
`(g, V, λ, μ)`, `Ric(u, v) = (n ε + (μ ε - λ) / 2) g(u, v) + (n + (λ ε - μ) / 2) η(u) η(v)`. -/
theorem ricciTensor_eq_of_isEtaRicciSoliton {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v =
      ((n : ℝ) * S.eps + (mu * S.eps - lam) / 2) * g x u v +
        ((n : ℝ) + (lam * S.eps - mu) / 2) * S.η x u * S.η x v := by
  rw [← g.apply_ricciOp_apply, hs.ricciOp_eq_of_isEtaRicciSoliton hdim hsol x u]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, S.metric_ξ_left]
  rcases S.eps_eq_one_or_neg_one with h | h <;> rw [h] <;> ring

/-- Every `(2n + 1)`-dimensional Sasakian pseudo-metric manifold admitting an `η`-Ricci soliton
`(g, V, λ, μ)` is `η`-Einstein with constant coefficients
`a = n ε + (μ ε - λ) / 2` and `b = n + (λ ε - μ) / 2`. -/
theorem isEtaEinsteinConst_of_isEtaRicciSoliton {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu) :
    S.IsEtaEinsteinConst ((n : ℝ) * S.eps + (mu * S.eps - lam) / 2)
      ((n : ℝ) + (lam * S.eps - mu) / 2) :=
  fun x u v ↦ hs.ricciTensor_eq_of_isEtaRicciSoliton hdim hsol x u v

/-- Every `(2n + 1)`-dimensional Sasakian pseudo-metric manifold admitting an `η`-Ricci soliton
`(g, V, λ, μ)` is `η`-Einstein. -/
theorem isEtaEinstein_of_isEtaRicciSoliton {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu) :
    S.IsEtaEinstein (fun _ ↦ (n : ℝ) * S.eps + (mu * S.eps - lam) / 2)
      (fun _ ↦ (n : ℝ) + (lam * S.eps - mu) / 2) :=
  (hs.isEtaEinsteinConst_of_isEtaRicciSoliton hdim hsol).isEtaEinstein

/-- **Sasakian `η`-Ricci soliton scalar curvature formula** (valid for both `ε = ±1`):
`r = 2 n² ε + n (μ ε - λ + 2 ε)`. -/
theorem scalarCurvature_eq_of_isEtaRicciSoliton {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu) (x : M) :
    g.scalarCurvature g.leviCivitaConnection x =
      2 * (n : ℝ) ^ 2 * S.eps + (n : ℝ) * (mu * S.eps - lam + 2 * S.eps) := by
  have hQ : g.ricciOp g.leviCivitaConnection x =
      ((n : ℝ) * S.eps + (mu * S.eps - lam) / 2) • LinearMap.id +
        ((n : ℝ) * S.eps + (lam - mu * S.eps) / 2) • (S.η x).smulRight (S.ξ x) := by
    ext u
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply]
    exact hs.ricciOp_eq_of_isEtaRicciSoliton hdim hsol x u
  rw [g.scalarCurvature_eq_trace_ricciOp, hQ, map_add, map_smul, map_smul, LinearMap.trace_id,
    LinearMap.trace_smulRight, S.η_ξ, smul_eq_mul, smul_eq_mul]
  change ((n : ℝ) * S.eps + (mu * S.eps - lam) / 2) * (Module.finrank ℝ E : ℝ) +
    ((n : ℝ) * S.eps + (lam - mu * S.eps) / 2) * 1 = _
  rw [hdim]; push_cast; ring

/-- Spacelike (`ε = 1`) specialization of the Sasakian `η`-Ricci soliton Ricci tensor formula:
`Ric(u, v) = (n + (μ - λ) / 2) g(u, v) + (n + (λ - μ) / 2) η(u) η(v)`. -/
theorem ricciTensor_eq_of_isEtaRicciSoliton_spacelike {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    (heps : S.eps = 1) {V : Π x : M, TangentSpace I x} {lam mu : ℝ}
    (hsol : S.IsEtaRicciSoliton V lam mu) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v =
      ((n : ℝ) + (mu - lam) / 2) * g x u v + ((n : ℝ) + (lam - mu) / 2) * S.η x u * S.η x v := by
  rw [hs.ricciTensor_eq_of_isEtaRicciSoliton hdim hsol x u v, heps]; ring

/-- Spacelike (`ε = 1`) specialization of the Sasakian `η`-Ricci soliton scalar curvature formula:
`r = 2 n² + n (μ - λ + 2)`. -/
theorem scalarCurvature_eq_of_isEtaRicciSoliton_spacelike {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    (heps : S.eps = 1) {V : Π x : M, TangentSpace I x} {lam mu : ℝ}
    (hsol : S.IsEtaRicciSoliton V lam mu) (x : M) :
    g.scalarCurvature g.leviCivitaConnection x =
      2 * (n : ℝ) ^ 2 + (n : ℝ) * (mu - lam + 2) := by
  rw [hs.scalarCurvature_eq_of_isEtaRicciSoliton hdim hsol x, heps]; ring

end IsSasakianPseudoMetric

/-! ### 3. Ricci-Norm Identity on `η`-Einstein Contact Pseudo-Metric Solitons (Lemma 3.2) -/

private theorem metric_φ_hOp_comm {S : AlmostContactPseudoMetricStructure g}
    (hc : S.IsContactPseudoMetric) (x : M) (u v : TangentSpace I x) :
    g x (S.φ x (S.hOp x u)) v = g x u (S.φ x (S.hOp x v)) := by
  rw [S.metric_φ_left, S.metric_hOp_comm hc, S.hOp_φ_eq_neg_φ_hOp hc, map_neg, neg_neg]

private theorem covDerivEta_eq_contact {S : AlmostContactPseudoMetricStructure g}
    (hc : S.IsContactPseudoMetric) (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x = g x (X x) (S.φ x (Y x)) - S.eps * g x (S.φ x (S.hOp x (X x))) (Y x) := by
  rw [S.covDerivEta_eq_apply_covDeriv_ξ X hY x, S.covDeriv_ξ_eq hc x (X x), map_sub, map_smul,
    sub_apply, smul_apply, smul_eq_mul, S.metric_φ_left]
  rcases S.eps_eq_one_or_neg_one with h | h <;> rw [h] <;> ring

private theorem derivBilinearTensor_lieDerivMetric_of_isEtaEinsteinConst
    {S : AlmostContactPseudoMetricStructure g} {a b : ℝ} (hE : S.IsEtaEinsteinConst a b)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    (X : Π x : M, TangentSpace I x) {Y Z : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    g.leviCivitaConnection.derivBilinearTensor
        (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap)
        x (Y x) (Z x) (X x) =
      -2 * (b + mu) * (S.covDerivEta X Y x * S.η x (Z x) + S.η x (Y x) * S.covDerivEta X Z x) := by
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hL : ∀ y u v,
      (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap u v =
      (-2 * (a + lam)) * g y u v + (-2 * (b + mu)) * (S.η y u * S.η y v) := fun y u v ↦ by
    rw [LinearMap.toContinuousBilinearMap_apply]
    have hs := hsol.soliton_eq y u v; have he := hE y u v; linarith
  have hfun : (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap
        (Y y) (Z y)) =
      ((-2 * (a + lam)) • fun y ↦ g y (Y y) (Z y)) +
        ((-2 * (b + mu)) • ((fun y ↦ S.η y (Y y)) * (fun y ↦ S.η y (Z y)))) :=
    funext fun y ↦ by simpa [Pi.add_apply, Pi.smul_apply, Pi.mul_apply] using hL y (Y y) (Z y)
  have hdG := g.mdifferentiableAt_apply (mdOf hY x) (mdOf hZ x)
  have hdηY := S.mdifferentiableAt_η_apply hY x; have hdηZ := S.mdifferentiableAt_η_apply hZ x
  rw [g.leviCivitaConnection.derivBilinearTensor_apply (fun _ _ hσ hτ ↦
        mdifferentiableAt_lieDerivMetric_apply g hsol.contMDiff hσ hτ)
      (mdOf hY x) (mdOf hZ x) (X x),
    hfun, mvfderiv_add (hdG.const_smul (-2 * (a + lam)))
      ((hdηY.mul hdηZ).const_smul (-2 * (b + mu))),
    TauCeti.mvfderiv_const_smul_field, TauCeti.mvfderiv_const_smul_field, mvfderiv_mul hdηY hdηZ]
  simp only [add_apply, smul_apply, smul_eq_mul, hmc.mvfderiv_eq (mdOf hY x) (mdOf hZ x) (X x),
    hL, covDerivEta_def]
  ring

/-- On an `η`-Einstein contact pseudo-metric manifold (`Ric = a g + b η ⊗ η` with `a, b` constant)
admitting an `η`-Ricci soliton `(g, V, λ, μ)`, the Lie derivative of the Levi-Civita connection is
`(𝓛_V ∇)(u, v) = 2(b + μ) (η(u) φ v + η(v) φ u + g(φ h u, v) ξ)`. -/
theorem lieDerivConnTensor_eq_of_isEtaEinsteinConst (S : AlmostContactPseudoMetricStructure g)
    (hc : S.IsContactPseudoMetric) {a b : ℝ} (hE : S.IsEtaEinsteinConst a b)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor g V x u v =
      (2 * (b + mu)) • (S.η x u • S.φ x v + S.η x v • S.φ x u +
        g x (S.φ x (S.hOp x u)) v • S.ξ x) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  refine eq_of_apply_contMDiff_eq g fun Z hZ ↦ ?_
  have h2 := two_mul_apply_lieDerivConnTensor g hsol.contMDiff x (X x) (Y x) (Z x)
  rw [derivBilinearTensor_lieDerivMetric_of_isEtaEinsteinConst hE hsol X hY hZ x,
    derivBilinearTensor_lieDerivMetric_of_isEtaEinsteinConst hE hsol Y hZ hX x,
    derivBilinearTensor_lieDerivMetric_of_isEtaEinsteinConst hE hsol Z hX hY x,
    covDerivEta_eq_contact hc X hY x, covDerivEta_eq_contact hc X hZ x,
    covDerivEta_eq_contact hc Y hZ x, covDerivEta_eq_contact hc Y hX x,
    covDerivEta_eq_contact hc Z hX x, covDerivEta_eq_contact hc Z hY x,
    S.metric_φ_right x (Y x) (X x), g.apply_comm x (S.φ x (Y x)) (X x),
    S.metric_φ_right x (Z x) (X x), g.apply_comm x (S.φ x (Z x)) (X x),
    S.metric_φ_right x (Z x) (Y x), g.apply_comm x (S.φ x (Z x)) (Y x),
    S.metric_φ_right x (X x) (Z x), S.metric_φ_right x (Y x) (Z x),
    metric_φ_hOp_comm hc x (Y x) (X x), g.apply_comm x (Y x) (S.φ x (S.hOp x (X x))),
    metric_φ_hOp_comm hc x (Z x) (X x), g.apply_comm x (Z x) (S.φ x (S.hOp x (X x))),
    metric_φ_hOp_comm hc x (Z x) (Y x), g.apply_comm x (Z x) (S.φ x (S.hOp x (Y x)))] at h2
  simp only [map_smul, map_add, smul_apply, add_apply, smul_eq_mul, S.metric_ξ_left]
  linarith

private theorem covDerivLieDerivConn_eq_of_isEtaEinsteinConst
    {S : AlmostContactPseudoMetricStructure g} (hc : S.IsContactPseudoMetric)
    {a b : ℝ} (hE : S.IsEtaEinsteinConst a b)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    (X : Π x : M, TangentSpace I x) {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    covDerivLieDerivConn g V X Y Z x =
      (2 * (b + mu)) •
        (S.covDerivEta X Y x • S.φ x (Z x) + S.η x (Y x) • S.covDerivPhi X Z x +
          S.covDerivEta X Z x • S.φ x (Y x) + S.η x (Z x) • S.covDerivPhi X Y x +
          g x (g.leviCivitaConnection (fun y ↦ S.φ y (S.hOp y (Y y))) x (X x) -
            S.φ x (S.hOp x (g.leviCivitaConnection Y x (X x)))) (Z x) • S.ξ x +
          g x (S.φ x (S.hOp x (Y x))) (Z x) • g.leviCivitaConnection S.ξ x (X x)) := by
  have hcov := g.leviCivitaConnection.isCovariantDerivativeOnUniv
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hK_Y : CMDiff ∞ (T% fun y ↦ S.φ y (S.hOp y (Y y))) :=
    S.contMDiff_φ_apply' (S.contMDiff_hOp_apply hY)
  have h1s : CMDiff ∞ (T% ((fun y ↦ S.η y (Y y)) • fun y ↦ S.φ y (Z y))) :=
    (S.contMDiff_η_apply hY).smul_section (S.contMDiff_φ_apply' hZ)
  have h2s : CMDiff ∞ (T% ((fun y ↦ S.η y (Z y)) • fun y ↦ S.φ y (Y y))) :=
    (S.contMDiff_η_apply hZ).smul_section (S.contMDiff_φ_apply' hY)
  have hgKZ : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (S.φ y (S.hOp y (Y y))) (Z y)) := fun y ↦ by
    simpa using (contMDiffAt_totalSpace_iff.mp
      ((g.contMDiff y).clm_bundle_apply₂ (hK_Y y) (hZ y))).2
  have h3s := hgKZ.smul_section S.contMDiff_ξ'
  have hfun : (fun y ↦ lieDerivConnTensor g V y (Y y) (Z y)) =
      fun y ↦ (2 * (b + mu)) •
        ((((fun z ↦ S.η z (Y z)) • fun z ↦ S.φ z (Z z)) +
          ((fun z ↦ S.η z (Z z)) • fun z ↦ S.φ z (Y z))) +
          ((fun z ↦ g z (S.φ z (S.hOp z (Y z))) (Z z)) • S.ξ)) y :=
    funext fun y ↦ S.lieDerivConnTensor_eq_of_isEtaEinsteinConst hc hE hsol y (Y y) (Z y)
  rw [covDerivLieDerivConn_def, hfun,
    cov_const_smul g (2 * (b + mu)) (mdOf ((h1s.add_section h2s).add_section h3s) x) (X x),
    hcov.add (mdOf (h1s.add_section h2s) x) (mdOf h3s x) (Set.mem_univ x), add_apply,
    hcov.add (mdOf h1s x) (mdOf h2s x) (Set.mem_univ x), add_apply,
    hcov.leibniz (S.mdifferentiableAt_φ_apply hZ x) (S.mdifferentiableAt_η_apply hY x)
      (Set.mem_univ x),
    hcov.leibniz (S.mdifferentiableAt_φ_apply hY x) (S.mdifferentiableAt_η_apply hZ x)
      (Set.mem_univ x),
    hcov.leibniz (S.mdifferentiableAt_ξ x) (hgKZ.contMDiffAt.mdifferentiableAt (by simp))
      (Set.mem_univ x),
    S.lieDerivConnTensor_eq_of_isEtaEinsteinConst hc hE hsol x _ _,
    S.lieDerivConnTensor_eq_of_isEtaEinsteinConst hc hE hsol x _ _]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    hmc.mvfderiv_eq (mdOf hK_Y x) (mdOf hZ x) (X x), covDerivEta_def, covDerivPhi_def,
    map_sub, sub_apply]
  module

private theorem contMDiff_φ_comp_hOp (S : AlmostContactPseudoMetricStructure g) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
        ((S.φ y).comp (S.hOp y)).toContinuousLinearMap) := by
  rw [contMDiff_hom_iff]; intro W hW; exact S.contMDiff_φ_apply' (S.contMDiff_hOp_apply hW)

omit [T2Space M] in
private theorem trace_φ (S : AlmostContactPseudoMetricStructure g) (y : M) :
    LinearMap.trace ℝ (TangentSpace I y) (S.φ y) = 0 := by
  have hflip : ((g y).toBilinForm.compLeft (S.φ y)).flip =
      -(g y).toBilinForm.compLeft (S.φ y) := by
    ext u v; change g y (S.φ y v) u = -g y (S.φ y u) v; rw [S.metric_φ_left, g.apply_comm]
  have htr := LinearMap.BilinForm.metricTrace_flip (g.symm y) (g.nondegenerate y)
    ((g y).toBilinForm.compLeft (S.φ y))
  rw [hflip, LinearMap.BilinForm.metricTrace_neg, LinearMap.BilinForm.metricTrace_compLeft] at htr
  linarith

private theorem hom_φ_apply_eq (S : AlmostContactPseudoMetricStructure g)
    (X : Π y : M, TangentSpace I y) {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W))
    (x : M) : S.covDerivPhi X W x = (g.leviCivitaConnection.hom g.leviCivitaConnection
      (fun y ↦ (S.φ y).toContinuousLinearMap) x (X x)).toLinearMap (W x) :=
  (g.leviCivitaConnection.hom_apply g.leviCivitaConnection
    ((S.contMDiff_φ x).mdifferentiableAt (by simp)) (mdOf hW x) (X x)).symm

private theorem hom_φ_comp_hOp_apply_eq (S : AlmostContactPseudoMetricStructure g)
    (X : Π y : M, TangentSpace I y) {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W))
    (x : M) : g.leviCivitaConnection (fun y ↦ S.φ y (S.hOp y (W y))) x (X x) -
      S.φ x (S.hOp x (g.leviCivitaConnection W x (X x))) =
      (g.leviCivitaConnection.hom g.leviCivitaConnection
        (fun y ↦ ((S.φ y).comp (S.hOp y)).toContinuousLinearMap) x (X x)).toLinearMap (W x) :=
  (g.leviCivitaConnection.hom_apply g.leviCivitaConnection
    ((S.contMDiff_φ_comp_hOp x).mdifferentiableAt (by simp)) (mdOf hW x) (X x)).symm

private theorem sum_covDerivLieDerivConn_diag_eq_zero
    {S : AlmostContactPseudoMetricStructure g} (hc : S.IsContactPseudoMetric)
    {a b : ℝ} (hE : S.IsEtaEinsteinConst a b)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M) (bas : Module.Basis ι ℝ (TangentSpace I x))
    (σ : ι → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (hb : ∀ i j, g x (bas i) (bas j) = if i = j then σ i else 0)
    (F : ι → Π y : M, TangentSpace I y) (hF : ∀ i, CMDiff ∞ (T% (F i))) (hFeq : ∀ i, F i x = bas i)
    (X : Π y : M, TangentSpace I y) :
    ∑ j, σ j • covDerivLieDerivConn g V X (F j) (F j) x = 0 := by
  let Dφ := (g.leviCivitaConnection.hom g.leviCivitaConnection
    (fun y ↦ (S.φ y).toContinuousLinearMap) x (X x)).toLinearMap
  let K (y : M) := (S.φ y).comp (S.hOp y)
  let DK := (g.leviCivitaConnection.hom g.leviCivitaConnection
    (fun y ↦ (K y).toContinuousLinearMap) x (X x)).toLinearMap
  have htrK : ∀ y : M, LinearMap.trace ℝ (TangentSpace I y) (K y) = 0 := fun y ↦ by
    rw [LinearMap.trace_comp_comm']; exact S.trace_hOp_comp_φ hc y
  have hDφ_ξ : Dφ (S.ξ x) = -S.φ x (g.leviCivitaConnection S.ξ x (X x)) := by
    rw [← S.hom_φ_apply_eq X S.contMDiff_ξ' x, covDerivPhi_def,
      show (fun y ↦ S.φ y (S.ξ y)) = 0 from funext S.φ_ξ, g.leviCivitaConnection.zero]; simp
  have hsum1 : ∑ j, (σ j * S.covDerivEta X (F j) x) • S.φ x (bas j) =
      S.eps • S.φ x (g.leviCivitaConnection S.ξ x (X x)) := by
    have hrew (j) : (σ j * S.covDerivEta X (F j) x) • S.φ x (bas j) =
        S.eps • S.φ x ((σ j * g x (g.leviCivitaConnection S.ξ x (X x)) (bas j)) • bas j) := by
      rw [S.covDerivEta_eq_apply_covDeriv_ξ X (hF j) x, hFeq j, map_smul, smul_smul]; ring_nf
    simp_rw [hrew, ← Finset.smul_sum, ← map_sum, sum_smul_metric_eq g x bas σ hσ hb]
  have hsum2 : ∑ j, (σ j * S.η x (bas j)) • Dφ (bas j) =
      -S.eps • S.φ x (g.leviCivitaConnection S.ξ x (X x)) := by
    have hrew (j) : (σ j * S.η x (bas j)) • Dφ (bas j) =
        S.eps • Dφ ((σ j * g x (S.ξ x) (bas j)) • bas j) := by
      rw [S.η_eq_eps_mul_metric_ξ, map_smul, smul_smul]; ring_nf
    simp_rw [hrew, ← Finset.smul_sum, ← map_sum, sum_smul_metric_eq g x bas σ hσ hb, hDφ_ξ,
      smul_neg, neg_smul]
  have hsum3 : ∑ j, (σ j * g x (DK (bas j)) (bas j)) = 0 := by
    rw [← trace_eq_sum_pseudoOrthonormal g x bas σ hσ hb DK]
    exact trace_hom_eq_zero_of_trace_eq_zero g K
      (fun _ hW ↦ S.contMDiff_φ_apply' (S.contMDiff_hOp_apply hW)) htrK x (X x)
  have hsum4 : ∑ j, (σ j * g x (K x (bas j)) (bas j)) = 0 := by
    rw [← trace_eq_sum_pseudoOrthonormal g x bas σ hσ hb (K x), htrK x]
  have hterm (j) : σ j • covDerivLieDerivConn g V X (F j) (F j) x =
      (2 * (b + mu)) • ((2 : ℝ) • ((σ j * S.covDerivEta X (F j) x) • S.φ x (bas j)) +
        (2 : ℝ) • ((σ j * S.η x (bas j)) • Dφ (bas j)) +
        (σ j * g x (DK (bas j)) (bas j)) • S.ξ x +
        (σ j * g x (K x (bas j)) (bas j)) • g.leviCivitaConnection S.ξ x (X x)) := by
    rw [covDerivLieDerivConn_eq_of_isEtaEinsteinConst hc hE hsol X (hF j) (hF j) x,
      S.hom_φ_apply_eq X (hF j) x, S.hom_φ_comp_hOp_apply_eq X (hF j) x, hFeq j]
    simp only [Dφ, K, DK, LinearMap.comp_apply]; module
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.sum_smul, hsum1, hsum2, hsum3, hsum4]; module

private theorem sum_apply_covDerivLieDerivConn_mid_eq_zero
    {S : AlmostContactPseudoMetricStructure g} (hc : S.IsContactPseudoMetric)
    {a b : ℝ} (hE : S.IsEtaEinsteinConst a b)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M) (bas : Module.Basis ι ℝ (TangentSpace I x))
    (σ : ι → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (hb : ∀ i j, g x (bas i) (bas j) = if i = j then σ i else 0)
    (F : ι → Π y : M, TangentSpace I y) (hF : ∀ i, CMDiff ∞ (T% (F i))) (hFeq : ∀ i, F i x = bas i)
    (Y : Π y : M, TangentSpace I y) {Z : Π y : M, TangentSpace I y} (hZ : CMDiff ∞ (T% Z)) :
    ∑ i, σ i * g x (covDerivLieDerivConn g V Y (F i) Z x) (bas i) = 0 := by
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  let Dφ := (g.leviCivitaConnection.hom g.leviCivitaConnection
    (fun y ↦ (S.φ y).toContinuousLinearMap) x (Y x)).toLinearMap
  let K (y : M) := (S.φ y).comp (S.hOp y)
  let DK := (g.leviCivitaConnection.hom g.leviCivitaConnection
    (fun y ↦ (K y).toContinuousLinearMap) x (Y x)).toLinearMap
  have hξ_DφZ : g x (S.ξ x) (S.covDerivPhi Y Z x) =
      -g x (g.leviCivitaConnection S.ξ x (Y x)) (S.φ x (Z x)) := by
    have hm := hmc.mvfderiv_eq (S.mdifferentiableAt_ξ x) (S.mdifferentiableAt_φ_apply hZ x) (Y x)
    rw [show (fun y ↦ g y (S.ξ y) (S.φ y (Z y))) = fun _ ↦ (0 : ℝ) from
      funext fun y ↦ by rw [S.metric_ξ_left, S.η_φ, mul_zero], mvfderiv_const, zero_apply] at hm
    rw [covDerivPhi_def, map_sub,
      show g x (S.ξ x) (S.φ x (g.leviCivitaConnection Z x (Y x))) = 0 by
        rw [S.metric_ξ_left, S.η_φ, mul_zero], sub_zero]; linarith
  have hDK_ξ : DK (S.ξ x) = -K x (g.leviCivitaConnection S.ξ x (Y x)) := by
    rw [← S.hom_φ_comp_hOp_apply_eq Y S.contMDiff_ξ' x,
      show (fun y ↦ S.φ y (S.hOp y (S.ξ y))) = 0 from funext fun y ↦ by simp,
      g.leviCivitaConnection.zero]; simp [K]
  have hs1 : ∑ i, σ i * S.covDerivEta Y (F i) x * g x (S.φ x (Z x)) (bas i) =
      S.eps * g x (g.leviCivitaConnection S.ξ x (Y x)) (S.φ x (Z x)) := by
    have hrew (i) : σ i * S.covDerivEta Y (F i) x * g x (S.φ x (Z x)) (bas i) =
        S.eps * (σ i * g x (g.leviCivitaConnection S.ξ x (Y x)) (bas i) *
          g x (S.φ x (Z x)) (bas i)) := by
      rw [S.covDerivEta_eq_apply_covDeriv_ξ Y (hF i) x, hFeq i]; ring
    simp_rw [hrew, ← Finset.mul_sum, sum_metric_mul_metric_eq g x bas σ hσ hb]
  have hs2 : ∑ i, σ i * S.η x (bas i) * g x (S.covDerivPhi Y Z x) (bas i) =
      -S.eps * g x (g.leviCivitaConnection S.ξ x (Y x)) (S.φ x (Z x)) := by
    have hrew (i) : σ i * S.η x (bas i) * g x (S.covDerivPhi Y Z x) (bas i) =
        S.eps * (σ i * g x (S.ξ x) (bas i) * g x (S.covDerivPhi Y Z x) (bas i)) := by
      rw [S.η_eq_eps_mul_metric_ξ]; ring
    simp_rw [hrew, ← Finset.mul_sum, sum_metric_mul_metric_eq g x bas σ hσ hb, hξ_DφZ]; ring
  have hs3 : ∑ i, σ i * S.covDerivEta Y Z x * g x (S.φ x (bas i)) (bas i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [S.metric_φ_self, mul_zero]
  have hs4 : ∑ i, σ i * S.η x (Z x) * g x (Dφ (bas i)) (bas i) = 0 := by
    simp_rw [show ∀ i, σ i * S.η x (Z x) * g x (Dφ (bas i)) (bas i) =
        S.η x (Z x) * (σ i * g x (Dφ (bas i)) (bas i)) from fun _ ↦ by ring,
      ← Finset.mul_sum, ← trace_eq_sum_pseudoOrthonormal g x bas σ hσ hb Dφ]
    rw [trace_hom_eq_zero_of_trace_eq_zero g S.φ (fun _ hW ↦ S.contMDiff_φ_apply' hW)
      S.trace_φ x (Y x), mul_zero]
  have hs5 : ∑ i, σ i * g x (DK (bas i)) (Z x) * g x (S.ξ x) (bas i) =
      -g x (K x (g.leviCivitaConnection S.ξ x (Y x))) (Z x) := by
    have hrew : ∑ i, σ i * g x (DK (bas i)) (Z x) * g x (S.ξ x) (bas i) =
        g x (DK (∑ i, (σ i * g x (S.ξ x) (bas i)) • bas i)) (Z x) := by
      rw [map_sum, map_sum, sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, smul_apply, smul_eq_mul]; ring
    rw [hrew, sum_smul_metric_eq g x bas σ hσ hb, hDK_ξ, map_neg, neg_apply]
  have hs6 : ∑ i, σ i * g x (K x (bas i)) (Z x) * g x (g.leviCivitaConnection S.ξ x (Y x)) (bas i) =
      g x (K x (g.leviCivitaConnection S.ξ x (Y x))) (Z x) := by
    have hrew (i) : σ i * g x (K x (bas i)) (Z x) *
          g x (g.leviCivitaConnection S.ξ x (Y x)) (bas i) =
        σ i * g x (g.leviCivitaConnection S.ξ x (Y x)) (bas i) * g x (K x (Z x)) (bas i) := by
      simp only [K, LinearMap.comp_apply]; rw [metric_φ_hOp_comm hc, g.apply_comm x (bas i)]; ring
    simp_rw [hrew, sum_metric_mul_metric_eq g x bas σ hσ hb]
    exact (metric_φ_hOp_comm hc x (g.leviCivitaConnection S.ξ x (Y x)) (Z x)).symm
  have hterm (i) : σ i * g x (covDerivLieDerivConn g V Y (F i) Z x) (bas i) =
      (2 * (b + mu)) * (σ i * S.covDerivEta Y (F i) x * g x (S.φ x (Z x)) (bas i) +
        σ i * S.η x (bas i) * g x (S.covDerivPhi Y Z x) (bas i) +
        σ i * S.covDerivEta Y Z x * g x (S.φ x (bas i)) (bas i) +
        σ i * S.η x (Z x) * g x (Dφ (bas i)) (bas i) +
        σ i * g x (DK (bas i)) (Z x) * g x (S.ξ x) (bas i) +
        σ i * g x (K x (bas i)) (Z x) * g x (g.leviCivitaConnection S.ξ x (Y x)) (bas i)) := by
    rw [covDerivLieDerivConn_eq_of_isEtaEinsteinConst hc hE hsol Y (hF i) hZ x,
      S.hom_φ_apply_eq Y (hF i) x, S.hom_φ_comp_hOp_apply_eq Y (hF i) x, hFeq i]
    simp only [Dφ, K, DK, LinearMap.comp_apply, map_smul, map_add, smul_apply, add_apply,
      smul_eq_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hs1, hs2, hs3, hs4, hs5, hs6]; ring

/-- **Ricci-norm identity on `η`-Einstein contact pseudo-metric solitons**: on any
`(2n + 1)`-dimensional contact pseudo-metric manifold with `Ric = a g + b η ⊗ η` (`a, b` constant)
admitting an `η`-Ricci soliton `(g, V, λ, μ)`, `Ric^{ij} Ric_{ij} + λ r + μ (ε a + b) = 0`. -/
theorem ricciNormSq_add_eq_zero_of_isEtaEinsteinConst (S : AlmostContactPseudoMetricStructure g)
    (hc : S.IsContactPseudoMetric) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {a b : ℝ} (hE : S.IsEtaEinsteinConst a b)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu) (x : M) :
    ricciNormSq g x + lam * g.scalarCurvature g.leviCivitaConnection x +
      mu * (S.eps * a + b) = 0 := by
  obtain ⟨bas, σ, hσ, hb, _, _, _⟩ := S.exists_pseudoOrthonormalPhiBasis hdim x
  choose F hF hFeq using fun i ↦ FiberBundle.exists_contMDiff_section_eq I E ∞ (bas i)
  have htr_Lric : ∑ j, σ j * lieDerivRicci g V (F j) (F j) x = 0 := by
    have hsplit (j) : σ j * lieDerivRicci g V (F j) (F j) x =
        (∑ i, σ j * (σ i * g x (covDerivLieDerivConn g V (F i) (F j) (F j) x) (bas i))) -
          σ j * (∑ i, σ i * g x (covDerivLieDerivConn g V (F j) (F i) (F j) x) (bas i)) := by
      rw [lieDerivRicci_eq_sum_lieDerivCurvature g hsol.contMDiff (hF j) (hF j) x bas σ hσ hb
          F hF hFeq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [lieDerivCurvature_eq_sub_covDerivLieDerivConn g hsol.contMDiff (hF i) (hF j) (hF j) x,
          map_sub, sub_apply]; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have htermB : ∑ j, σ j *
        (∑ i, σ i * g x (covDerivLieDerivConn g V (F j) (F i) (F j) x) (bas i)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [sum_apply_covDerivLieDerivConn_mid_eq_zero hc hE hsol x bas σ hσ hb F hF hFeq
          (F j) (hF j), mul_zero]
    have htermA : ∑ j, ∑ i, σ j * (σ i *
        g x (covDerivLieDerivConn g V (F i) (F j) (F j) x) (bas i)) = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hpull : ∑ j, σ j * (σ i * g x (covDerivLieDerivConn g V (F i) (F j) (F j) x) (bas i)) =
          σ i * g x (∑ j, σ j • covDerivLieDerivConn g V (F i) (F j) (F j) x) (bas i) := by
        rw [map_sum, sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_apply, smul_eq_mul]; ring
      rw [hpull, sum_covDerivLieDerivConn_diag_eq_zero hc hE hsol x bas σ hσ hb F hF hFeq (F i),
        map_zero, zero_apply, mul_zero]
    rw [htermA, htermB, sub_zero]
  have hr_const : g.scalarCurvature g.leviCivitaConnection =
      fun _ ↦ a * (Module.finrank ℝ E : ℝ) + b * S.eps := funext fun y ↦ by
    have hQy : g.ricciOp g.leviCivitaConnection y =
        a • LinearMap.id + (b * S.eps) • (S.η y).smulRight (S.ξ y) := by
      ext u; refine eq_of_apply_eq g fun v ↦ ?_
      rw [g.apply_ricciOp_apply, hE y u v]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        S.metric_ξ_left]
      rcases S.eps_eq_one_or_neg_one with h | h <;> rw [h] <;> ring
    rw [g.scalarCurvature_eq_trace_ricciOp, hQy, map_add, map_smul, map_smul, LinearMap.trace_id,
      LinearMap.trace_smulRight, S.η_ξ, smul_eq_mul, smul_eq_mul]
    change a * (Module.finrank ℝ E : ℝ) + b * S.eps * 1 = _; ring
  have hmain := mvfderiv_scalarCurvature_eq g hsol.contMDiff x bas σ hσ hb F hF hFeq
  rw [show mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (V x) = 0 by
    rw [hr_const, mvfderiv_const, zero_apply], htr_Lric, zero_sub] at hmain
  have hlg (i j) : σ i * σ j * g.lieDerivMetric g.leviCivitaConnection V x (bas i) (bas j) *
      g.leviCivitaConnection.ricciTensor x (bas i) (bas j) =
      -2 * (σ i * σ j * (g.leviCivitaConnection.ricciTensor x (bas i) (bas j)) ^ 2 +
        lam * (σ i * σ j * g x (bas i) (bas j) *
          g.leviCivitaConnection.ricciTensor x (bas i) (bas j)) +
        mu * (σ i * σ j * (S.η x (bas i) * S.η x (bas j)) *
          g.leviCivitaConnection.ricciTensor x (bas i) (bas j))) := by
    linear_combination (σ i * σ j * g.leviCivitaConnection.ricciTensor x (bas i) (bas j)) *
      hsol.soliton_eq x (bas i) (bas j)
  have hsum_g : ∑ i, ∑ j, σ i * σ j * g x (bas i) (bas j) *
      g.leviCivitaConnection.ricciTensor x (bas i) (bas j) =
      g.scalarCurvature g.leviCivitaConnection x := by
    rw [g.scalarCurvature_eq_sum_pseudoOrthonormal _ x bas σ hσ hb]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [hb, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    linear_combination (σ i * g.leviCivitaConnection.ricciTensor x (bas i) (bas i)) *
      (by simpa [sq] using hσ i : σ i * σ i = 1)
  have hsum_η : ∑ i, ∑ j, σ i * σ j * (S.η x (bas i) * S.η x (bas j)) *
      g.leviCivitaConnection.ricciTensor x (bas i) (bas j) = S.eps * a + b := by
    have hinner (i) : ∑ j, σ i * σ j * (S.η x (bas i) * S.η x (bas j)) *
        g.leviCivitaConnection.ricciTensor x (bas i) (bas j) =
        (S.eps * S.eps) * (σ i * g x (S.ξ x) (bas i) *
          g.leviCivitaConnection.ricciTensor x (bas i) (S.ξ x)) := by
      have hrew : ∑ j, σ i * σ j * (S.η x (bas i) * S.η x (bas j)) *
          g.leviCivitaConnection.ricciTensor x (bas i) (bas j) =
          (S.eps * S.eps) * (σ i * g x (S.ξ x) (bas i) * g.leviCivitaConnection.ricciTensor x
            (bas i) (∑ j, (σ j * g x (S.ξ x) (bas j)) • bas j)) := by
        rw [map_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, smul_eq_mul, S.η_eq_eps_mul_metric_ξ, S.η_eq_eps_mul_metric_ξ]; ring
      rw [hrew, sum_smul_metric_eq g x bas σ hσ hb]
    simp_rw [hinner, S.eps_mul_eps, one_mul]
    have houter : ∑ i, σ i * g x (S.ξ x) (bas i) *
        g.leviCivitaConnection.ricciTensor x (bas i) (S.ξ x) =
        g.leviCivitaConnection.ricciTensor x (∑ i, (σ i * g x (S.ξ x) (bas i)) • bas i)
          (S.ξ x) := by
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [houter, sum_smul_metric_eq g x bas σ hσ hb, hE x (S.ξ x) (S.ξ x), S.metric_ξ_ξ, S.η_ξ]; ring
  simp_rw [hlg, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← ricciNormSq_eq_sum_pseudoOrthonormal g x bas σ hσ hb, hsum_g, hsum_η] at hmain
  linarith

/-! ### 4. Classification of Sasakian `η`-Ricci Solitons (Theorem 3.3) -/

namespace IsSasakianPseudoMetric

private theorem lieDerivMetric_eq_of_isEtaRicciSoliton
    {S : AlmostContactPseudoMetricStructure g} (hs : S.IsSasakianPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    (x : M) (u v : TangentSpace I x) :
    g.lieDerivMetric g.leviCivitaConnection V x u v =
      -(S.eps * lam + mu + 2 * (n : ℝ)) * (S.eps * g x u v + S.η x u * S.η x v) := by
  have h1 := hsol.soliton_eq x u v
  have h2 := hs.ricciTensor_eq_of_isEtaRicciSoliton hdim hsol x u v
  rcases S.eps_eq_one_or_neg_one with h | h <;> rw [h] at h2 ⊢ <;> linarith

/-- **Quadratic soliton-parameter identity** on a nonempty `(2n + 1)`-dimensional Sasakian
pseudo-metric manifold (`n > 0`) admitting an `η`-Ricci soliton `(g, V, λ, μ)`:
`(ε λ + μ + 2 n) (-ε λ + μ + 2 n + 4) = 0`. -/
theorem soliton_param_eq_zero_of_isEtaRicciSoliton [Nonempty M]
    {S : AlmostContactPseudoMetricStructure g} (hs : S.IsSasakianPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu) :
    (S.eps * lam + mu + 2 * (n : ℝ)) * (-(S.eps * lam) + mu + 2 * (n : ℝ) + 4) = 0 := by
  let x : M := Classical.arbitrary M
  let a : ℝ := (n : ℝ) * S.eps + (mu * S.eps - lam) / 2
  let c : ℝ := (n : ℝ) * S.eps + (lam - mu * S.eps) / 2
  have hQ2 : (g.ricciOp g.leviCivitaConnection x).comp (g.ricciOp g.leviCivitaConnection x) =
      (a ^ 2) • LinearMap.id + (2 * a * c + c ^ 2) • (S.η x).smulRight (S.ξ x) := by
    ext u
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply]
    rw [hs.ricciOp_eq_of_isEtaRicciSoliton hdim hsol x u]
    simp only [map_add, map_smul]
    rw [hs.ricciOp_eq_of_isEtaRicciSoliton hdim hsol x u,
      hs.ricciOp_eq_of_isEtaRicciSoliton hdim hsol x (S.ξ x), S.η_ξ]
    dsimp only [a, c]; module
  have hnorm : ricciNormSq g x = 2 * (n : ℝ) * a ^ 2 + 4 * (n : ℝ) ^ 2 := by
    rw [ricciNormSq_def, hQ2, map_add, map_smul, map_smul, LinearMap.trace_id,
      LinearMap.trace_smulRight, S.η_ξ, smul_eq_mul, smul_eq_mul]
    change a ^ 2 * (Module.finrank ℝ E : ℝ) + (2 * a * c + c ^ 2) * 1 = _
    rw [hdim]; push_cast
    dsimp only [a, c]; rcases S.eps_eq_one_or_neg_one with h | h <;> rw [h] <;> ring
  have hlem := S.ricciNormSq_add_eq_zero_of_isEtaEinsteinConst hs.1 hdim
    (hs.isEtaEinsteinConst_of_isEtaRicciSoliton hdim hsol) hsol x
  rw [hnorm, hs.scalarCurvature_eq_of_isEtaRicciSoliton hdim hsol x] at hlem
  have hfact : ((n : ℝ) / 2) *
      ((S.eps * lam + mu + 2 * (n : ℝ)) * (-(S.eps * lam) + mu + 2 * (n : ℝ) + 4)) = 0 := by
    dsimp only [a] at hlem
    rcases S.eps_eq_one_or_neg_one with h | h <;> rw [h] at hlem ⊢ <;> linarith
  exact (mul_eq_zero.mp hfact).resolve_left (by positivity)

/-- On a nonempty `(2n + 1)`-dimensional Sasakian pseudo-metric manifold admitting an `η`-Ricci
soliton `(g, V, λ, μ)`, the potential vector field `V` is Killing if and only if
`ε λ + μ + 2 n = 0`. -/
theorem isKillingField_iff_of_isEtaRicciSoliton [Nonempty M]
    {S : AlmostContactPseudoMetricStructure g} (hs : S.IsSasakianPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu) :
    g.IsKillingField g.leviCivitaConnection V ↔ S.eps * lam + mu + 2 * (n : ℝ) = 0 := by
  rw [ContMDiffNondegenerateMetric.isKillingField_iff]
  refine ⟨fun hK ↦ ?_, fun hp x ↦ by
    ext u v; rw [hs.lieDerivMetric_eq_of_isEtaRicciSoliton hdim hsol x u v, hp]; simp⟩
  let x : M := Classical.arbitrary M
  have h0 : g.lieDerivMetric g.leviCivitaConnection V x (S.ξ x) (S.ξ x) = 0 := by rw [hK x]; rfl
  rw [hs.lieDerivMetric_eq_of_isEtaRicciSoliton hdim hsol x (S.ξ x) (S.ξ x), S.metric_ξ_ξ,
    S.η_ξ, S.eps_mul_eps] at h0; linarith

private theorem lieDerivRicci_eq_of_dHomotheticallyFixed_soliton
    {S : AlmostContactPseudoMetricStructure g} (hs : S.IsSasakianPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    (hE : S.IsEtaEinsteinConst (-2 * S.eps) (2 * ((n : ℝ) + 1)))
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    lieDerivRicci g V Y Z x =
      2 * (2 * (n : ℝ) + 2 + mu) *
        (2 * g x (Y x) (Z x) - (4 * (n : ℝ) + 2) * S.eps * S.η x (Y x) * S.η x (Z x)) := by
  have hk := hs.isKContactPseudoMetric
  have hh0 : ∀ y : M, S.hOp y = 0 := (S.isKContactPseudoMetric_iff_hOp_eq_zero.mp hk).2
  obtain ⟨bas, σ, hσ, hb, _, _, _⟩ := S.exists_pseudoOrthonormalPhiBasis hdim x
  choose F hF hFeq using fun i ↦ FiberBundle.exists_contMDiff_section_eq I E ∞ (bas i)
  rw [lieDerivRicci_eq_sum_lieDerivCurvature g hsol.contMDiff hY hZ x bas σ hσ hb F hF hFeq]
  have hsplit (i) : σ i * g x (lieDerivCurvature g V (F i) Y Z x) (bas i) =
      σ i * g x (covDerivLieDerivConn g V (F i) Y Z x) (bas i) -
        σ i * g x (covDerivLieDerivConn g V Y (F i) Z x) (bas i) := by
    rw [lieDerivCurvature_eq_sub_covDerivLieDerivConn g hsol.contMDiff (hF i) hY hZ x,
      map_sub, sub_apply]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib,
    sum_apply_covDerivLieDerivConn_mid_eq_zero hs.1 hE hsol x bas σ hσ hb F hF hFeq Y hZ, sub_zero]
  have hterm (i) : σ i * g x (covDerivLieDerivConn g V (F i) Y Z x) (bas i) =
      2 * (2 * (n : ℝ) + 2 + mu) *
        ((σ i * g x (S.φ x (Y x)) (bas i) * g x (S.φ x (Z x)) (bas i) +
          S.η x (Y x) * (σ i * g x (Z x) (bas i) * g x (S.ξ x) (bas i))) -
          S.eps * S.η x (Y x) * S.η x (Z x) * (σ i * g x (bas i) (bas i)) +
          ((σ i * g x (S.φ x (Z x)) (bas i) * g x (S.φ x (Y x)) (bas i) +
          S.η x (Z x) * (σ i * g x (Y x) (bas i) * g x (S.ξ x) (bas i))) -
          S.eps * S.η x (Z x) * S.η x (Y x) * (σ i * g x (bas i) (bas i)))) := by
    rw [covDerivLieDerivConn_eq_of_isEtaEinsteinConst hs.1 hE hsol (F i) hY hZ x,
      S.covDerivEta_eq_of_isKContact hk (F i) hY x, S.covDerivEta_eq_of_isKContact hk (F i) hZ x,
      hs.covDerivPhi_eq (hF i) hY x, hs.covDerivPhi_eq (hF i) hZ x,
      show (fun y ↦ S.φ y (S.hOp y (Y y))) = 0 from funext fun y ↦ by simp [hh0 y],
      g.leviCivitaConnection.zero, hh0 x, hFeq i]
    simp only [LinearMap.zero_apply, map_zero, Pi.zero_apply, zero_apply, sub_zero, zero_smul,
      add_zero, map_smul, map_add, map_sub, smul_apply, add_apply, sub_apply, smul_eq_mul,
      g.apply_comm x (bas i) (S.φ x (Y x)), g.apply_comm x (bas i) (S.φ x (Z x)),
      g.apply_comm x (bas i) (Y x), g.apply_comm x (bas i) (Z x)]; ring
  have hcard : ∑ i : Fin (2 * n + 1), σ i * g x (bas i) (bas i) = 2 * (n : ℝ) + 1 := by
    simp_rw [show ∀ i : Fin (2 * n + 1), σ i * g x (bas i) (bas i) = 1 from fun i ↦ by
        rw [hb i i]; simp only [ite_true]; simpa [sq] using hσ i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_metric_mul_metric_eq g x bas σ hσ hb, hcard, S.metric_φ_φ',
    S.metric_ξ_right, g.apply_comm x (Z x) (Y x)]; ring

private theorem lieDerivEta_eq_of_dHomotheticallyFixed_soliton
    {S : AlmostContactPseudoMetricStructure g} (hs : S.IsSasakianPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    (hparam : S.eps * lam - mu = 2 * (n : ℝ) + 4)
    (hE : S.IsEtaEinsteinConst (-2 * S.eps) (2 * ((n : ℝ) + 1)))
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.lieDerivEta V Y x = -2 * S.eps * (2 * (n : ℝ) + 2 + mu) * S.η x (Y x) := by
  have h1 := hs.lieDerivRicci_eq_of_dHomotheticallyFixed_soliton hdim hsol hE hY S.contMDiff_ξ' x
  rw [S.metric_ξ_right, S.η_ξ, mul_one] at h1
  have h2 : lieDerivRicci g V Y S.ξ x =
      4 * (2 * (n : ℝ) + 2 + mu) * (2 * S.eps * S.η x (Y x)) +
        2 * ((n : ℝ) + 1) * (S.lieDerivEta V Y x + S.η x (Y x) * S.lieDerivEta V S.ξ x) := by
    have hfun : (fun y ↦ g.leviCivitaConnection.ricciTensor y (Y y) (S.ξ y)) =
        ((-2 * S.eps) • fun y ↦ g y (Y y) (S.ξ y)) +
          ((2 * ((n : ℝ) + 1)) • ((fun y ↦ S.η y (Y y)) * (fun y ↦ S.η y (S.ξ y)))) :=
      funext fun y ↦ by
        simp only [hE y (Y y) (S.ξ y), Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
    have hdG := g.mdifferentiableAt_apply (mdOf hY x) (S.mdifferentiableAt_ξ x)
    have hdηY := S.mdifferentiableAt_η_apply hY x
    have hdηξ := S.mdifferentiableAt_η_apply S.contMDiff_ξ' x
    have hlg := g.isLeviCivitaConnection_leviCivitaConnection.lieDerivMetric_eq_mvfderiv
      (mdOf hsol.contMDiff x) (mdOf hY x) (S.mdifferentiableAt_ξ x)
    have hlg_val := hs.lieDerivMetric_eq_of_isEtaRicciSoliton hdim hsol x (Y x) (S.ξ x)
    rw [S.metric_ξ_right, S.η_ξ, mul_one] at hlg_val
    rw [lieDerivRicci_def, hfun, mvfderiv_add (hdG.const_smul (-2 * S.eps))
        ((hdηY.mul hdηξ).const_smul (2 * ((n : ℝ) + 1))),
      TauCeti.mvfderiv_const_smul_field, TauCeti.mvfderiv_const_smul_field,
      mvfderiv_mul hdηY hdηξ, hE x (mlieBracket I V Y x) (S.ξ x),
      hE x (Y x) (mlieBracket I V S.ξ x)]
    simp only [add_apply, smul_apply, smul_eq_mul, S.η_ξ, lieDerivEta_def]
    rcases S.eps_eq_one_or_neg_one with he | he <;> rw [he] at hparam hlg_val ⊢
    · linear_combination -2 * hlg_val + 2 * hlg + 4 * S.η x (Y x) * hparam
    · linear_combination 2 * hlg_val - 2 * hlg - 4 * S.η x (Y x) * hparam
  have hηξ := lieDerivEta_ξ_of_isEtaRicciSoliton hs.isKContactPseudoMetric hdim hsol x
  have hsum : 2 * ((n : ℝ) + 1) *
      (S.lieDerivEta V Y x - (-2 * S.eps * (2 * (n : ℝ) + 2 + mu) * S.η x (Y x))) = 0 := by
    rcases S.eps_eq_one_or_neg_one with he | he <;> rw [he] at h1 h2 hηξ hparam ⊢
    · linear_combination h1 - h2 - 2 * ((n : ℝ) + 1) * S.η x (Y x) * hηξ +
        2 * ((n : ℝ) + 1) * S.η x (Y x) * hparam
    · linear_combination h1 - h2 - 2 * ((n : ℝ) + 1) * S.η x (Y x) * hηξ -
        2 * ((n : ℝ) + 1) * S.η x (Y x) * hparam
  linarith [(mul_eq_zero.mp hsum).resolve_left (by positivity : (2 * ((n : ℝ) + 1) : ℝ) ≠ 0)]

/-- **Unified classification of non-Killing Sasakian `η`-Ricci solitons** (valid for both spacelike
`ε = 1` and timelike `ε = -1`): on a `(2n + 1)`-dimensional Sasakian pseudo-metric manifold
(`n > 0`) admitting a non-Killing `η`-Ricci soliton `(g, V, λ, μ)`, we have `ε λ - μ = 2n + 4`,
`Ric = -2ε g + 2(n + 1) η ⊗ η` (so `M` is `𝒟`-homothetically fixed), and `𝓛_V φ = 0`. -/
theorem dHomotheticallyFixed_and_lieDerivPhi_eq_zero_of_not_isKillingField
    {S : AlmostContactPseudoMetricStructure g} (hs : S.IsSasakianPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} (hsol : S.IsEtaRicciSoliton V lam mu)
    (hnotK : ¬ g.IsKillingField g.leviCivitaConnection V) :
    S.eps * lam - mu = 2 * (n : ℝ) + 4 ∧
      S.IsEtaEinsteinConst (-2 * S.eps) (2 * ((n : ℝ) + 1)) ∧
      S.IsDHomotheticallyFixed ∧
      ∀ ⦃X : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → ∀ x : M, S.lieDerivPhi V X x = 0 := by
  have hne : Nonempty M := by
    by_contra h
    exact hnotK ((ContMDiffNondegenerateMetric.isKillingField_iff g _ V).mpr fun x ↦ (h ⟨x⟩).elim)
  have hne0 : S.eps * lam + mu + 2 * (n : ℝ) ≠ 0 :=
    mt (hs.isKillingField_iff_of_isEtaRicciSoliton hdim hsol).mpr hnotK
  have hparam : S.eps * lam - mu = 2 * (n : ℝ) + 4 := by
    have hq := hs.soliton_param_eq_zero_of_isEtaRicciSoliton hdim hn hsol
    linarith [(mul_eq_zero.mp hq).resolve_left hne0]
  have hE : S.IsEtaEinsteinConst (-2 * S.eps) (2 * ((n : ℝ) + 1)) := fun x u v ↦ by
    rw [hs.ricciTensor_eq_of_isEtaRicciSoliton hdim hsol x u v]
    rcases S.eps_eq_one_or_neg_one with he | he <;> rw [he] at hparam ⊢
    · linear_combination (-g x u v / 2 + S.η x u * S.η x v / 2) * hparam
    · linear_combination (g x u v / 2 + S.η x u * S.η x v / 2) * hparam
  refine ⟨hparam, hE, ⟨hs.isKContactPseudoMetric, 2 * ((n : ℝ) + 1), hE⟩, fun Y hY x ↦ ?_⟩
  refine eq_of_apply_contMDiff_eq g fun X hX ↦ ?_
  have hcomm := lieDeriv_twoDEta_eq_twoD_lieDerivEta S hsol.contMDiff hX hY x
  have h2 := S.isContactPseudoMetric_iff_twoDEta.mp hs.1
  have hLη : ∀ ⦃W : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% W) →
      (fun y ↦ S.lieDerivEta V W y) =
        (-2 * S.eps * (2 * (n : ℝ) + 2 + mu)) • fun y ↦ S.η y (W y) := fun W hW ↦ funext fun y ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact hs.lieDerivEta_eq_of_dHomotheticallyFixed_soliton hdim hsol hparam hE hW y
  rw [show (fun y ↦ S.twoDEta X Y y) = (2 : ℝ) • fun y ↦ g y (X y) (S.φ y (Y y)) from
        funext fun y ↦ h2 hX hY y,
    TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
    h2 (contMDiff_mlieBracket hsol.contMDiff hX) hY x,
    h2 hX (contMDiff_mlieBracket hsol.contMDiff hY) x, hLη hY, hLη hX,
    TauCeti.mvfderiv_const_smul_field, TauCeti.mvfderiv_const_smul_field,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    hs.lieDerivEta_eq_of_dHomotheticallyFixed_soliton hdim hsol hparam hE
      (contMDiff_mlieBracket hX hY) x] at hcomm
  have hrhs : (-2 * S.eps * (2 * (n : ℝ) + 2 + mu)) *
      mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
      (-2 * S.eps * (2 * (n : ℝ) + 2 + mu)) * mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) -
      -2 * S.eps * (2 * (n : ℝ) + 2 + mu) * S.η x (mlieBracket I X Y x) =
      -4 * S.eps * (2 * (n : ℝ) + 2 + mu) * g x (X x) (S.φ x (Y x)) := by
    have h2xy := h2 hX hY x; rw [twoDEta_def] at h2xy
    linear_combination (-2 * S.eps * (2 * (n : ℝ) + 2 + mu)) * h2xy
  have hlg := g.isLeviCivitaConnection_leviCivitaConnection.lieDerivMetric_eq_mvfderiv
    (mdOf hsol.contMDiff x) (mdOf hX x) (mdOf (S.contMDiff_φ_apply' hY) x)
  have hlg_val := hs.lieDerivMetric_eq_of_isEtaRicciSoliton hdim hsol x (X x) (S.φ x (Y x))
  rw [S.η_φ, mul_zero, add_zero] at hlg_val
  rw [hrhs] at hcomm
  rw [map_zero, zero_apply, g.apply_comm x (S.lieDerivPhi V Y x) (X x), lieDerivPhi_def, map_sub]
  rcases S.eps_eq_one_or_neg_one with he | he <;> rw [he] at hcomm hlg_val hparam
  · linear_combination (1 / 2 : ℝ) * hcomm + hlg - hlg_val + g x (X x) (S.φ x (Y x)) * hparam
  · linear_combination (1 / 2 : ℝ) * hcomm + hlg - hlg_val - g x (X x) (S.φ x (Y x)) * hparam

/-- **Spacelike specialization (`ε = 1`) of the non-Killing Sasakian `η`-Ricci soliton
classification**: on a `(2n + 1)`-dimensional Sasakian pseudo-metric manifold (`n > 0`) with
spacelike Reeb field (`ε = 1`) admitting a non-Killing `η`-Ricci soliton `(g, V, λ, μ)`, we have
`λ - μ = 2n + 4`, `Ric = -2 g + 2(n + 1) η ⊗ η` (`M` is `𝒟`-homothetically fixed), and
`𝓛_V φ = 0`. -/
theorem dHomotheticallyFixed_and_lieDerivPhi_eq_zero_of_not_isKillingField_spacelike
    {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    (heps : S.eps = 1) {V : Π x : M, TangentSpace I x} {lam mu : ℝ}
    (hsol : S.IsEtaRicciSoliton V lam mu)
    (hnotK : ¬ g.IsKillingField g.leviCivitaConnection V) :
    lam - mu = 2 * (n : ℝ) + 4 ∧
      S.IsEtaEinsteinConst (-2) (2 * ((n : ℝ) + 1)) ∧
      S.IsDHomotheticallyFixed ∧
      ∀ ⦃X : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → ∀ x : M, S.lieDerivPhi V X x = 0 := by
  obtain ⟨hp, hE, hD, hφ⟩ :=
    hs.dHomotheticallyFixed_and_lieDerivPhi_eq_zero_of_not_isKillingField hdim hn hsol hnotK
  rw [heps, one_mul] at hp; rw [heps, mul_one] at hE; exact ⟨hp, hE, hD, hφ⟩

end IsSasakianPseudoMetric

end AlmostContactPseudoMetricStructure

end

end Papers.arxiv_2103_05052

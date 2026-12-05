module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punam Gupta, "On Cosymplectic Conformal
   Connections", arXiv:2105.09231 (v1), https://arxiv.org/abs/2105.09231. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09231.CosymplecticConformal
public import Papers.arxiv_2105_09231.CosymplecticBochner

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature Formula for `cosymplecticConformalConnection` (`Sections 4.1–4.2`)

Formalization of Sections 4.1–4.2 (`Equations (4.1)–(4.11)`, lines 512–578) of `arXiv:2105.09231v1`
(*On Cosymplectic Conformal Connections* by Punam Gupta):

- Structural identities and traces for the auxiliary curvature tensors `conformalP2`,
  `conformalQ2`, `conformalAlpha`, `conformalBeta`, and `conformalLambda`.
- Explicit curvature formulas `curvatureTensor_cosymplecticConformalConnection` and
  `riemannCurvatureTensor_cosymplecticConformalConnection` (`Equation (4.1)`) via
  `CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero`.
-/

public section

open Bundle CovariantDerivative TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2105_09231

section Helpers

private theorem exists_smooth_mdiff_section_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {x : M} (v : TangentSpace I x) :
    ∃ X : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) ∧ MDiffAt (T% X) x ∧ X x = v := by
  obtain ⟨X, hX, hXv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  exact ⟨X, hX, hX.contMDiffAt.mdifferentiableAt (by simp), hXv⟩

private theorem contMDiff_mgradient_infty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) : CMDiff ∞ (T% (mgradient I p)) := by
  have hp' : ContMDiff I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) p := by simpa using hp
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using inferInstanceAs (IsManifold I ∞ M)
  exact contMDiff_mgradient (I := I) (n := ∞) hp'

private theorem contMDiff_cosymplecticGradQ_infty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    CMDiff ∞ (T% (cosymplecticGradQ S p)) :=
  (S.contMDiff_φ_apply (contMDiff_mgradient_infty hp)).congr fun x ↦ by
    simp [cosymplecticGradQ_apply, S.φ_def]

private theorem mdifferentiableAt_inner_sections
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {x : M} {σ τ : Π y : M, TangentSpace I y}
    (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) : MDiffAt (fun y ↦ ⟪σ y, τ y⟫) x :=
  TauCeti.Manifold.mdifferentiableAt_inner
    (hσ.contMDiffAt.mdifferentiableAt (by simp)) (hτ.contMDiffAt.mdifferentiableAt (by simp))

private theorem phiForm_phi_right
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (x : M) (a b : TangentSpace I x) :
    phiForm S x a (S.φ x b) = horizInner S x a b := by
  rw [phiForm_apply, S.inner_φ_right, ← phiForm_apply, ← horizInner_phi_left, S.φ_apply_φ,
    horizInner_apply, inner_add_left, inner_neg_left, real_inner_smul_left, S.inner_ξ_left,
    map_add, map_neg, map_smul, S.η_ξ, smul_eq_mul, mul_one, neg_add_cancel, zero_mul,
    sub_zero, horizInner_apply]
  ring

private theorem sum_trace_phi_diag
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (x : M) (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (hη : ∀ v, S.η x (T v) = 0) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ⟪T (S.φ x (b i)), S.φ x (b i)⟫ = ∑ i, ⟪T (b i), b i⟫ := by
  let φLM : TangentSpace I x →ₗ[ℝ] TangentSpace I x := S.φ x
  have htr1 : ∑ i, ⟪T (b i), b i⟫ = LinearMap.trace ℝ (TangentSpace I x) T := by
    rw [LinearMap.trace_eq_sum_inner T b]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm (b i) (T (b i))
  have htr2 : ∑ i, ⟪T (S.φ x (b i)), S.φ x (b i)⟫ =
      LinearMap.trace ℝ (TangentSpace I x) (((-φLM).comp T).comp φLM) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, inner_neg_right, φLM]
    rw [S.inner_φ_right, real_inner_comm]
  have hcomp : φLM.comp ((-φLM).comp T) = T := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, φLM, S.φ_apply_φ, hη v,
      zero_smul, add_zero, neg_neg]
  have htr_comm : LinearMap.trace ℝ (TangentSpace I x) (((-φLM).comp T).comp φLM) =
      LinearMap.trace ℝ (TangentSpace I x) (φLM.comp ((-φLM).comp T)) :=
    LinearMap.trace_mul_comm ℝ ((-φLM).comp T) φLM
  rw [htr2, htr_comm, hcomp, ← htr1]

private theorem sum_eta_sq_basis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) {x : M}
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i : ι, S.η x (b i) * S.η x (b i) = 1 := by
  have hsum := b.sum_inner_mul_inner (S.ξ x) (S.ξ x)
  simpa only [S.inner_ξ_left, S.inner_ξ_right, S.inner_ξ_ξ, S.η_ξ] using hsum

private theorem sum_horizInner_basis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i : ι, horizInner S x (b i) (b i) = 2 * (m : ℝ) := by
  have hcard : (Fintype.card ι : ℝ) = 2 * (m : ℝ) + 1 := by
    exact_mod_cast (Module.finrank_eq_card_basis b.toBasis).symm.trans hdim
  simp only [horizInner_apply, b.inner_eq_one, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, hcard, sum_eta_sq_basis S b]
  ring

end Helpers


/-! ### Section 4.1: Evaluation and Structural Identities (`lines 530–578`) -/

section StructuralIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

theorem inner_conformalBetaOp_left
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M) (u v : TangentSpace I x) :
    ⟪conformalBetaOp S p x u, v⟫ = conformalBeta S p x u v := by
  rw [conformalBetaOp_apply, conformalBeta_apply, two_smul, inner_add_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left]
  ring

theorem conformalBeta_skew
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M) (u v : TangentSpace I x) :
    conformalBeta S p x u v = -conformalBeta S p x v u := by
  simp only [conformalBeta_apply]
  ring

theorem conformalBeta_xi_left
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (hξp : mvfderiv I p x (S.ξ x) = 0) (v : TangentSpace I x) :
    conformalBeta S p x (S.ξ x) v = 0 := by
  have hηq : S.η x (cosymplecticGradQ S p x) = 0 := by rw [cosymplecticGradQ_apply, S.η_φ]
  rw [conformalBeta_apply, inner_mgradient, hξp, S.inner_ξ_right, hηq]
  ring

theorem conformalBeta_xi_right
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (hξp : mvfderiv I p x (S.ξ x) = 0) (u : TangentSpace I x) :
    conformalBeta S p x u (S.ξ x) = 0 := by
  rw [conformalBeta_skew, conformalBeta_xi_left S p x hξp, neg_zero]

theorem sum_phi_conformalBeta
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M)
    (hξp : mvfderiv I p x (S.ξ x) = 0)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, conformalBeta S p x (b i) (S.φ x (b i)) = 4 * conformalLambda I p x := by
  obtain ⟨_, _, hq_norm⟩ := mgradient_eq_neg_phi_cosymplecticGradQ S p x hξp
  have hηp : S.η x (mgradient I p x) = 0 := by
    rw [← S.inner_ξ_left, inner_mgradient_right, hξp]
  have hterm (i : ι) : conformalBeta S p x (b i) (S.φ x (b i)) =
      2 * (⟪mgradient I p x, b i⟫ * ⟪b i, mgradient I p x⟫ +
        ⟪cosymplecticGradQ S p x, b i⟫ * ⟪b i, cosymplecticGradQ S p x⟫) := by
    rw [conformalBeta_apply, cosymplecticGradQ_apply, S.inner_φ_φ', hηp, zero_mul, sub_zero,
      S.inner_φ_right, real_inner_comm (b i) (mgradient I p x),
      real_inner_comm (b i) (S.φ x (mgradient I p x))]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, b.sum_inner_mul_inner,
    ← conformalLambda_apply, ← hq_norm, ← conformalLambda_apply]
  ring

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

theorem inner_conformalPOp_left
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M) (u v : TangentSpace I x) :
    ⟪conformalPOp S p x u, v⟫ = conformalP2 S p x u v := by
  rw [conformalPOp_def, conformalP2_def, inner_add_left, inner_add_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hessian_def,
    inner_horizProj_left]

theorem inner_conformalQOp_left
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M) (u v : TangentSpace I x) :
    ⟪conformalQOp S p x u, v⟫ = conformalQ2 S p x u v := by
  rw [conformalQOp_def, conformalQ2_def, inner_add_left, inner_sub_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, phiForm_apply]
  ring

theorem conformalP2_symm
    (S : AlmostContactMetricStructure I M) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (x : M) (u v : TangentSpace I x) :
    conformalP2 S p x u v = conformalP2 S p x v u := by
  rw [conformalP2_def, conformalP2_def, hessian_symm x (hp.contMDiffAt.of_le (by simp)),
    horizInner_comm]
  ring

theorem conformalAlpha_skew
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M) (u v : TangentSpace I x) :
    conformalAlpha S p x u v = -conformalAlpha S p x v u := by
  simp only [conformalAlpha_apply]
  ring

theorem conformalAlpha_eq_sub_conformalQ2
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M) (u v : TangentSpace I x) :
    conformalAlpha S p x u v =
      -(conformalQ2 S p x u v - conformalQ2 S p x v u -
        conformalLambda I p x * phiForm S x u v) := by
  rw [conformalAlpha_apply, conformalQ2_def, conformalQ2_def, phiForm_swap S x v u]
  ring

theorem trace_conformalP2
    (S : AlmostContactMetricStructure I M) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (p : M → ℝ) (x : M)
    (hξp : mvfderiv I p x (S.ξ x) = 0)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, conformalP2 S p x (b i) (b i) =
      laplaceBeltrami I p x + (m : ℝ) * conformalLambda I p x := by
  obtain ⟨_, _, hq_norm⟩ := mgradient_eq_neg_phi_cosymplecticGradQ S p x hξp
  have hterm (i : ι) : conformalP2 S p x (b i) (b i) =
      hessian I p x (b i) (b i) -
        ⟪mgradient I p x, b i⟫ * ⟪b i, mgradient I p x⟫ +
        ⟪cosymplecticGradQ S p x, b i⟫ * ⟪b i, cosymplecticGradQ S p x⟫ +
        (1 / 2 : ℝ) * conformalLambda I p x * horizInner S x (b i) (b i) := by
    rw [conformalP2_def, real_inner_comm (b i) (mgradient I p x),
      real_inner_comm (b i) (cosymplecticGradQ S p x)]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← laplaceBeltrami_eq_sum_hessian I p x b, b.sum_inner_mul_inner, ← Finset.mul_sum,
    sum_horizInner_basis S hdim x b, ← hq_norm, ← conformalLambda_apply]
  ring

variable [T2Space M]

private theorem leviCivita_cosymplecticGradQ
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (cosymplecticGradQ S p) x u =
      S.φ x (leviCivitaConnection I M (mgradient I p) x u) := by
  obtain ⟨U, hU, -, hUu⟩ := exists_smooth_mdiff_section_eq u
  have h0 := isCosymplectic_covDerivPhi_eq_zero hcos hU (contMDiff_mgradient_infty hp) x
  have hq_eq : (fun y ↦ S.φ y (mgradient I p y)) = cosymplecticGradQ S p :=
    funext fun y ↦ (cosymplecticGradQ_apply S p y).symm
  rw [AlmostContactMetricStructure.covDerivPhi_def, hq_eq, hUu, sub_eq_zero] at h0
  exact h0

private theorem eta_leviCivita_mgradient
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) (u : TangentSpace I x) :
    S.η x (leviCivitaConnection I M (mgradient I p) x u) = 0 := by
  obtain ⟨U, _, -, hUu⟩ := exists_smooth_mdiff_section_eq u
  have hgrad := contMDiff_mgradient_infty hp
  have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    U (hgrad.contMDiffAt.mdifferentiableAt (by simp)) (S.mdifferentiableAt_ξ x)
  have hfun : (fun y ↦ ⟪mgradient I p y, S.ξ y⟫) = 0 := by
    funext y
    rw [inner_mgradient, hξp y, Pi.zero_apply]
  dsimp only at hm
  rw [hfun, mvfderiv_zero, zero_apply, hUu,
    isCosymplectic_covDeriv_xi_eq_zero hcos x u, inner_zero_right, add_zero,
    S.inner_ξ_right] at hm
  exact hm.symm

private theorem leviCivita_mgradient_xi
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) :
    leviCivitaConnection I M (mgradient I p) x (S.ξ x) = 0 := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_zero_left, ← hessian_def, hessian_symm x (hp.contMDiffAt.of_le (by simp)),
    hessian_def, S.inner_ξ_right, eta_leviCivita_mgradient hcos hp hξp x v]

private theorem leviCivita_cosymplecticGradQ_xi
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) :
    leviCivitaConnection I M (cosymplecticGradQ S p) x (S.ξ x) = 0 := by
  rw [leviCivita_cosymplecticGradQ hcos hp, leviCivita_mgradient_xi hcos hp hξp, map_zero]

private theorem eta_leviCivita_cosymplecticGradQ
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M) (u : TangentSpace I x) :
    S.η x (leviCivitaConnection I M (cosymplecticGradQ S p) x u) = 0 := by
  rw [leviCivita_cosymplecticGradQ hcos hp, S.η_φ]

theorem conformalP2_xi_left
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) (v : TangentSpace I x) :
    conformalP2 S p x (S.ξ x) v = 0 := by
  have hηq : S.η x (cosymplecticGradQ S p x) = 0 := by rw [cosymplecticGradQ_apply, S.η_φ]
  rw [conformalP2_def, hessian_def, leviCivita_mgradient_xi hcos hp hξp, inner_zero_left,
    inner_mgradient, hξp x, S.inner_ξ_right, hηq, horizInner_xi_left]
  ring

theorem conformalP2_xi_right
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) (u : TangentSpace I x) :
    conformalP2 S p x u (S.ξ x) = 0 := by
  rw [conformalP2_symm S hp, conformalP2_xi_left hcos hp hξp]

theorem conformalQ2_xi_left
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) (v : TangentSpace I x) :
    conformalQ2 S p x (S.ξ x) v = 0 := by
  have hηq : S.η x (cosymplecticGradQ S p x) = 0 := by rw [cosymplecticGradQ_apply, S.η_φ]
  rw [conformalQ2_def, leviCivita_cosymplecticGradQ_xi hcos hp hξp, inner_zero_left,
    inner_mgradient, hξp x, S.inner_ξ_right, hηq, phiForm_xi_left]
  ring

theorem conformalQ2_xi_right
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) (u : TangentSpace I x) :
    conformalQ2 S p x u (S.ξ x) = 0 := by
  have hηp : ⟪mgradient I p x, S.ξ x⟫ = 0 := by rw [S.inner_ξ_right, ← S.inner_ξ_left,
    inner_mgradient_right, hξp x]
  have hηq : S.η x (cosymplecticGradQ S p x) = 0 := by rw [cosymplecticGradQ_apply, S.η_φ]
  rw [conformalQ2_def, S.inner_ξ_right, eta_leviCivita_cosymplecticGradQ hcos hp, S.inner_ξ_right,
    hηq, hηp, phiForm_xi_right]
  ring

theorem conformalAlpha_xi_left
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) (v : TangentSpace I x) :
    conformalAlpha S p x (S.ξ x) v = 0 := by
  rw [conformalAlpha_apply, leviCivita_cosymplecticGradQ_xi hcos hp hξp, inner_zero_left,
    S.inner_ξ_right, eta_leviCivita_cosymplecticGradQ hcos hp]
  ring

theorem conformalAlpha_xi_right
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) (u : TangentSpace I x) :
    conformalAlpha S p x u (S.ξ x) = 0 := by
  rw [conformalAlpha_skew, conformalAlpha_xi_left hcos hp hξp, neg_zero]

theorem conformalP2_eq_conformalQ2_phi
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) (u v : TangentSpace I x) :
    conformalP2 S p x u v = conformalQ2 S p x u (S.φ x v) := by
  have hηp : S.η x (mgradient I p x) = 0 := by
    rw [← S.inner_ξ_left, inner_mgradient_right, hξp x]
  rw [conformalQ2_def, conformalP2_def, leviCivita_cosymplecticGradQ hcos hp, S.inner_φ_φ',
    eta_leviCivita_mgradient hcos hp hξp, zero_mul, sub_zero, ← hessian_def,
    cosymplecticGradQ_apply, S.inner_φ_φ', hηp, zero_mul, sub_zero, S.inner_φ_right,
    phiForm_phi_right]
  ring

theorem conformalQ2_eq_neg_conformalP2_phi
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) (u v : TangentSpace I x) :
    conformalQ2 S p x u v = -conformalP2 S p x u (S.φ x v) := by
  rw [conformalP2_eq_conformalQ2_phi hcos hp hξp, S.φ_apply_φ]
  have hlin : conformalQ2 S p x u (-v + S.η x v • S.ξ x) =
      -conformalQ2 S p x u v + S.η x v * conformalQ2 S p x u (S.ξ x) := by
    simp only [conformalQ2_def, phiForm_apply, inner_add_right, inner_neg_right,
      real_inner_smul_right]
    ring
  rw [hlin, conformalQ2_xi_right hcos hp hξp, mul_zero, add_zero, neg_neg]

theorem sum_phi_conformalAlpha
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, conformalAlpha S p x (b i) (S.φ x (b i)) = -2 * laplaceBeltrami I p x := by
  let H : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (leviCivitaConnection I M (mgradient I p) x).toLinearMap
  have hφtr : ∑ i, hessian I p x (S.φ x (b i)) (S.φ x (b i)) = laplaceBeltrami I p x := by
    have htr := sum_trace_phi_diag S x H (eta_leviCivita_mgradient hcos hp hξp x) b
    dsimp only [H, ContinuousLinearMap.coe_coe] at htr
    simp_rw [hessian_def]
    exact htr.trans
      (by simp_rw [← hessian_def]; exact (laplaceBeltrami_eq_sum_hessian I p x b).symm)
  have hterm (i : ι) : conformalAlpha S p x (b i) (S.φ x (b i)) =
      -(hessian I p x (b i) (b i) + hessian I p x (S.φ x (b i)) (S.φ x (b i))) := by
    rw [conformalAlpha_apply, leviCivita_cosymplecticGradQ hcos hp,
      leviCivita_cosymplecticGradQ hcos hp, S.inner_φ_φ', eta_leviCivita_mgradient hcos hp hξp,
      zero_mul, sub_zero, S.inner_φ_left, hessian_def, hessian_def]
    ring
  simp_rw [hterm, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    ← laplaceBeltrami_eq_sum_hessian I p x b, hφtr]
  ring

end StructuralIdentities

/-! ### Section 4.2: Curvature Tensor of `cosymplecticConformalConnection` (`eq-R`) -/

section ConformalCurvatureFormula

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem eta_cosymplecticAffineOneForm
    (S : AlmostContactMetricStructure I M) (P Q : Π x : M, TangentSpace I x)
    (hηP : ∀ y : M, S.η y (P y) = 0) (hηQ : ∀ y : M, S.η y (Q y) = 0)
    (x : M) (y₀ x₀ : TangentSpace I x) :
    S.η x (cosymplecticAffineOneForm S P Q x y₀ x₀) = 0 := by
  simp only [cosymplecticAffineOneForm_apply, map_sub, map_add, map_smul, horizProj_apply,
    S.η_ξ, smul_eq_mul, mul_one, sub_self, hηP x, S.η_φ, hηQ x, mul_zero, add_zero]

private theorem inner_cosymplecticAffineOneForm_eval
    (S : AlmostContactMetricStructure I M) (P Q : Π x : M, TangentSpace I x)
    (x : M) (y₀ x₀ z : TangentSpace I x) :
    ⟪cosymplecticAffineOneForm S P Q x y₀ x₀, z⟫ =
      ⟪P x, y₀⟫ * horizInner S x x₀ z + ⟪P x, x₀⟫ * horizInner S x y₀ z -
        horizInner S x x₀ y₀ * ⟪P x, z⟫ +
        ⟪Q x, y₀⟫ * phiForm S x x₀ z + ⟪Q x, x₀⟫ * phiForm S x y₀ z -
        phiForm S x x₀ y₀ * ⟪Q x, z⟫ := by
  simp only [cosymplecticAffineOneForm_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left, inner_horizProj_left, phiForm_apply]

private theorem inner_right_cosymplecticAffineOneForm_eval
    (S : AlmostContactMetricStructure I M) (P Q : Π x : M, TangentSpace I x)
    (x : M) (z y₀ x₀ : TangentSpace I x) :
    ⟪z, cosymplecticAffineOneForm S P Q x y₀ x₀⟫ =
      ⟪P x, y₀⟫ * horizInner S x x₀ z + ⟪P x, x₀⟫ * horizInner S x y₀ z -
        horizInner S x x₀ y₀ * ⟪P x, z⟫ +
        ⟪Q x, y₀⟫ * phiForm S x x₀ z + ⟪Q x, x₀⟫ * phiForm S x y₀ z -
        phiForm S x x₀ y₀ * ⟪Q x, z⟫ := by
  rw [real_inner_comm, inner_cosymplecticAffineOneForm_eval]

private theorem phiForm_cosymplecticAffineOneForm_left
    (S : AlmostContactMetricStructure I M) (P Q : Π x : M, TangentSpace I x)
    (x : M) (y₀ x₀ z : TangentSpace I x) :
    phiForm S x (cosymplecticAffineOneForm S P Q x y₀ x₀) z =
      -(⟪P x, y₀⟫ * (-phiForm S x x₀ z) + ⟪P x, x₀⟫ * (-phiForm S x y₀ z) -
        horizInner S x x₀ y₀ * ⟪P x, S.φ x z⟫ +
        ⟪Q x, y₀⟫ * horizInner S x x₀ z + ⟪Q x, x₀⟫ * horizInner S x y₀ z -
        phiForm S x x₀ y₀ * ⟪Q x, S.φ x z⟫) := by
  rw [phiForm_apply, S.inner_φ_left, inner_cosymplecticAffineOneForm_eval,
    horizInner_phi_right, horizInner_phi_right, phiForm_phi_right, phiForm_phi_right]

private theorem phiForm_cosymplecticAffineOneForm_right
    (S : AlmostContactMetricStructure I M) (P Q : Π x : M, TangentSpace I x)
    (x : M) (z y₀ x₀ : TangentSpace I x) :
    phiForm S x z (cosymplecticAffineOneForm S P Q x y₀ x₀) =
      ⟪P x, y₀⟫ * (-phiForm S x x₀ z) + ⟪P x, x₀⟫ * (-phiForm S x y₀ z) -
        horizInner S x x₀ y₀ * ⟪P x, S.φ x z⟫ +
        ⟪Q x, y₀⟫ * horizInner S x x₀ z + ⟪Q x, x₀⟫ * horizInner S x y₀ z -
        phiForm S x x₀ y₀ * ⟪Q x, S.φ x z⟫ := by
  rw [phiForm_swap, phiForm_cosymplecticAffineOneForm_left, neg_neg]

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contMDiff_cosymplecticAffineOneForm_apply
    (S : AlmostContactMetricStructure I M) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {σ X : Π x : M, TangentSpace I x} (hσ : CMDiff ∞ (T% σ)) (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦
      cosymplecticAffineOneForm S (mgradient I p) (cosymplecticGradQ S p) x (σ x) (X x)) := by
  have hP := contMDiff_mgradient_infty hp
  have hQ := contMDiff_cosymplecticGradQ_infty S hp
  have hηX := S.contMDiff_η_apply hX
  have hησ := S.contMDiff_η_apply hσ
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ.congr fun x ↦ by simp [S.ξ_def]
  have hφX : CMDiff ∞ (T% fun x ↦ S.φ x (X x)) :=
    (S.contMDiff_φ_apply hX).congr fun x ↦ by simp [S.φ_def]
  have hφσ : CMDiff ∞ (T% fun x ↦ S.φ x (σ x)) :=
    (S.contMDiff_φ_apply hσ).congr fun x ↦ by simp [S.φ_def]
  have hprojX : CMDiff ∞ (T% fun x ↦ horizProj S x (X x)) :=
    (hX.sub_section (hηX.smul_section hξ)).congr fun x ↦ by simp [horizProj_apply]
  have hprojσ : CMDiff ∞ (T% fun x ↦ horizProj S x (σ x)) :=
    (hσ.sub_section (hησ.smul_section hξ)).congr fun x ↦ by simp [horizProj_apply]
  have hi {U W : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) :
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ⟪U y, W y⟫) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hU hW
  have hres :=
    (((((hi hP hσ).smul_section hprojX).add_section ((hi hP hX).smul_section hprojσ)).sub_section
      (((hi hX hσ).sub (hηX.mul hησ)).smul_section hP)).add_section
      ((hi hQ hσ).smul_section hφX)).add_section ((hi hQ hX).smul_section hφσ) |>.sub_section
      ((hi hφX hσ).smul_section hQ)
  exact hres.congr fun x ↦ by
    simp only [cosymplecticAffineOneForm_apply, horizInner_apply, phiForm_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply', Pi.mul_apply]

variable [T2Space M]

private theorem leviCivitaConnection_cosymplecticAffineOneForm
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {X Y Z : Π x : M, TangentSpace I x}
    (_hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    let A := cosymplecticAffineOneForm S (mgradient I p) (cosymplecticGradQ S p)
    leviCivitaConnection I M (fun y ↦ A y (Z y) (Y y)) x (X x) -
        A x (leviCivitaConnection I M Z x (X x)) (Y x) -
        A x (Z x) (leviCivitaConnection I M Y x (X x)) =
      hessian I p x (X x) (Z x) • horizProj S x (Y x) +
        hessian I p x (X x) (Y x) • horizProj S x (Z x) -
        horizInner S x (Y x) (Z x) • leviCivitaConnection I M (mgradient I p) x (X x) +
        ⟪leviCivitaConnection I M (cosymplecticGradQ S p) x (X x), Z x⟫ • S.φ x (Y x) +
        ⟪leviCivitaConnection I M (cosymplecticGradQ S p) x (X x), Y x⟫ • S.φ x (Z x) -
        phiForm S x (Y x) (Z x) • leviCivitaConnection I M (cosymplecticGradQ S p) x (X x) := by
  have hP := contMDiff_mgradient_infty hp
  have hQ := contMDiff_cosymplecticGradQ_infty S hp
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ.congr fun y ↦ by simp [S.ξ_def]
  have hφY : CMDiff ∞ (T% fun y ↦ S.φ y (Y y)) :=
    (S.contMDiff_φ_apply hY).congr fun y ↦ by simp [S.φ_def]
  have hφZ : CMDiff ∞ (T% fun y ↦ S.φ y (Z y)) :=
    (S.contMDiff_φ_apply hZ).congr fun y ↦ by simp [S.φ_def]
  have hHP_Y : CMDiff ∞ (T% fun y ↦ horizProj S y (Y y)) :=
    (hY.sub_section ((S.contMDiff_η_apply hY).smul_section hξ)).congr fun y ↦ by
      simp [horizProj_apply]
  have hHP_Z : CMDiff ∞ (T% fun y ↦ horizProj S y (Z y)) :=
    (hZ.sub_section ((S.contMDiff_η_apply hZ).smul_section hξ)).congr fun y ↦ by
      simp [horizProj_apply]
  have hmd {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) : MDiffAt (T% W) x :=
    hW.contMDiffAt.mdifferentiableAt (by simp)
  have hξx := S.mdifferentiableAt_ξ x
  have hm {U W : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x) (hW : MDiffAt (T% W) x) :=
    (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq X hU hW
  have hφpar {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :
      leviCivitaConnection I M (fun y ↦ S.φ y (W y)) x (X x) =
        S.φ x (leviCivitaConnection I M W x (X x)) := by
    have h0 := isCosymplectic_covDerivPhi_eq_zero hcos _hX hW x
    rwa [AlmostContactMetricStructure.covDerivPhi_def, sub_eq_zero] at h0
  have hηderiv {W : Π y : M, TangentSpace I y} (hW : MDiffAt (T% W) x) :
      mvfderiv I (fun y ↦ S.η y (W y)) x (X x) = S.η x (leviCivitaConnection I M W x (X x)) := by
    have hfun : (fun y ↦ S.η y (W y)) = fun y ↦ ⟪W y, S.ξ y⟫ :=
      funext fun y ↦ (S.inner_ξ_right y (W y)).symm
    have h0 := hm hW hξx
    dsimp only at h0
    rw [hfun, h0, isCosymplectic_covDeriv_xi_eq_zero hcos x (X x), inner_zero_right, add_zero,
      S.inner_ξ_right]
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  have hHPpar {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :
      leviCivitaConnection I M (fun y ↦ horizProj S y (W y)) x (X x) =
        horizProj S x (leviCivitaConnection I M W x (X x)) := by
    have hWx := hmd hW
    have hηW := S.mdifferentiableAt_η_apply hW x
    have hsub_eq : (fun y ↦ horizProj S y (W y)) = W - (fun y ↦ S.η y (W y)) • S.ξ :=
      funext fun y ↦ by simp [horizProj_apply]
    rw [hsub_eq, hcov.sub hWx (hηW.smul_section hξx), hcov.leibniz hξx hηW]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      isCosymplectic_covDeriv_xi_eq_zero hcos x (X x), smul_zero, zero_add, hηderiv hWx,
      horizProj_apply]
  let f₁ : M → ℝ := fun y ↦ ⟪mgradient I p y, Z y⟫
  let f₂ : M → ℝ := fun y ↦ ⟪mgradient I p y, Y y⟫
  let f₃ : M → ℝ := -(fun y ↦ ⟪Y y, Z y⟫) + (fun y ↦ S.η y (Y y)) * (fun y ↦ S.η y (Z y))
  let f₄ : M → ℝ := fun y ↦ ⟪cosymplecticGradQ S p y, Z y⟫
  let f₅ : M → ℝ := fun y ↦ ⟪cosymplecticGradQ S p y, Y y⟫
  let f₆ : M → ℝ := -(fun y ↦ ⟪S.φ y (Y y), Z y⟫)
  have hf₁ := mdifferentiableAt_inner_sections (x := x) hP hZ
  have hf₂ := mdifferentiableAt_inner_sections (x := x) hP hY
  have hf₃ : MDiffAt f₃ x := (mdifferentiableAt_inner_sections (x := x) hY hZ).neg.add
    ((S.mdifferentiableAt_η_apply hY x).mul (S.mdifferentiableAt_η_apply hZ x))
  have hf₄ := mdifferentiableAt_inner_sections (x := x) hQ hZ
  have hf₅ := mdifferentiableAt_inner_sections (x := x) hQ hY
  have hf₆ := (mdifferentiableAt_inner_sections (x := x) hφY hZ).neg
  have ht₁ := hf₁.smul_section (hmd hHP_Y)
  have ht₂ := hf₂.smul_section (hmd hHP_Z)
  have ht₃ := hf₃.smul_section (hmd hP)
  have ht₄ := hf₄.smul_section (hmd hφY)
  have ht₅ := hf₅.smul_section (hmd hφZ)
  have ht₆ := hf₆.smul_section (hmd hQ)
  have hfield :
      (fun y ↦ cosymplecticAffineOneForm S (mgradient I p) (cosymplecticGradQ S p)
          y (Z y) (Y y)) =
        f₁ • (fun y ↦ horizProj S y (Y y)) + f₂ • (fun y ↦ horizProj S y (Z y)) +
          f₃ • mgradient I p + f₄ • (fun y ↦ S.φ y (Y y)) +
          f₅ • (fun y ↦ S.φ y (Z y)) + f₆ • cosymplecticGradQ S p := by
    funext y
    simp only [cosymplecticAffineOneForm_apply, horizInner_apply, phiForm_apply,
      Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.smul_apply', f₁, f₂, f₃, f₄, f₅, f₆]
    module
  dsimp only
  rw [hfield,
    hcov.add (mdifferentiableAt_add_section (mdifferentiableAt_add_section
      (mdifferentiableAt_add_section (mdifferentiableAt_add_section ht₁ ht₂) ht₃) ht₄) ht₅) ht₆,
    hcov.add (mdifferentiableAt_add_section (mdifferentiableAt_add_section
      (mdifferentiableAt_add_section ht₁ ht₂) ht₃) ht₄) ht₅,
    hcov.add (mdifferentiableAt_add_section (mdifferentiableAt_add_section ht₁ ht₂) ht₃) ht₄,
    hcov.add (mdifferentiableAt_add_section ht₁ ht₂) ht₃, hcov.add ht₁ ht₂,
    hcov.leibniz (hmd hHP_Y) hf₁, hcov.leibniz (hmd hHP_Z) hf₂, hcov.leibniz (hmd hP) hf₃,
    hcov.leibniz (hmd hφY) hf₄, hcov.leibniz (hmd hφZ) hf₅, hcov.leibniz (hmd hQ) hf₆]
  have hd₁ : mvfderiv I f₁ x (X x) = _ := hm (hmd hP) (hmd hZ)
  have hd₂ : mvfderiv I f₂ x (X x) = _ := hm (hmd hP) (hmd hY)
  have hd₃ : mvfderiv I f₃ x (X x) =
      -(horizInner S x (leviCivitaConnection I M Y x (X x)) (Z x) +
        horizInner S x (Y x) (leviCivitaConnection I M Z x (X x))) := by
    have hηY' := S.mdifferentiableAt_η_apply hY x
    have hηZ' := S.mdifferentiableAt_η_apply hZ x
    dsimp only [f₃]
    rw [mvfderiv_add (mdifferentiableAt_inner_sections hY hZ).neg (hηY'.mul hηZ'),
      add_apply, mvfderiv_neg, neg_apply, mvfderiv_mul hηY' hηZ', add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, hm (hmd hY) (hmd hZ), hηderiv (hmd hY),
      hηderiv (hmd hZ)]
    simp only [horizInner_apply]; ring
  have hd₄ : mvfderiv I f₄ x (X x) = _ := hm (hmd hQ) (hmd hZ)
  have hd₅ : mvfderiv I f₅ x (X x) = _ := hm (hmd hQ) (hmd hY)
  have hd₆ : mvfderiv I f₆ x (X x) =
      -(phiForm S x (leviCivitaConnection I M Y x (X x)) (Z x) +
        phiForm S x (Y x) (leviCivitaConnection I M Z x (X x))) := by
    dsimp only [f₆]
    rw [mvfderiv_neg, neg_apply, hm (hmd hφY) (hmd hZ)]
    dsimp only; rw [hφpar hY, phiForm_apply, phiForm_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hd₁, hd₂, hd₃, hd₄, hd₅,
    hd₆, hφpar hY, hφpar hZ, hHPpar hY, hHPpar hZ, f₁, f₂, f₃, f₄, f₅, f₆, Pi.add_apply,
    Pi.neg_apply, Pi.mul_apply, cosymplecticAffineOneForm_apply, horizInner_apply, phiForm_apply,
    hessian_def]
  rw [real_inner_comm (leviCivitaConnection I M Z x (X x)) (Y x)]
  module

/-- **Curvature tensor of `cosymplecticConformalConnection S p` (`Equation (4.1)`)**:
`R^D(u, v) w = K(u, v) w - (p₂, q₂ curvature terms) - α(u, v) • φ w - φ(u, v) • βOp w`. -/
theorem curvatureTensor_cosymplecticConformalConnection
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) (u v w : TangentSpace I x) :
    let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
    (cosymplecticConformalConnection S p).curvatureTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w -
        conformalP2 S p x v w • horizProj S x u + conformalP2 S p x u w • horizProj S x v -
        horizInner S x v w • conformalPOp S p x u + horizInner S x u w • conformalPOp S p x v -
        conformalQ2 S p x v w • S.φ x u + conformalQ2 S p x u w • S.φ x v -
        phiForm S x v w • conformalQOp S p x u + phiForm S x u w • conformalQOp S p x v -
        conformalAlpha S p x u v • S.φ x w - phiForm S x u v • conformalBetaOp S p x w := by
  intro _
  obtain ⟨X, hX, hXd, hXu⟩ := exists_smooth_mdiff_section_eq u
  obtain ⟨Y, hY, hYd, hYv⟩ := exists_smooth_mdiff_section_eq v
  obtain ⟨Z, hZ, hZd, hZw⟩ := exists_smooth_mdiff_section_eq w
  let A := cosymplecticAffineOneForm S (mgradient I p) (cosymplecticGradQ S p)
  have hXZ : MDiffAt (T% fun y ↦ leviCivitaConnection I M Z y (X y)) x :=
    (CovariantDerivative.contMDiff_apply (leviCivitaConnection I M) hX
      (by simpa using hZ)).mdifferentiableAt (by simp)
  have hYZ : MDiffAt (T% fun y ↦ leviCivitaConnection I M Z y (Y y)) x :=
    (CovariantDerivative.contMDiff_apply (leviCivitaConnection I M) hY
      (by simpa using hZ)).mdifferentiableAt (by simp)
  have hAX : MDiffAt (T% fun y ↦ A y (Z y) (X y)) x :=
    (contMDiff_cosymplecticAffineOneForm_apply S hp hZ hX).mdifferentiableAt (by simp)
  have hAY : MDiffAt (T% fun y ↦ A y (Z y) (Y y)) x :=
    (contMDiff_cosymplecticAffineOneForm_apply S hp hZ hY).mdifferentiableAt (by simp)
  have hcurv := CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero
    (leviCivitaConnection I M) (torsion_leviCivitaConnection_eq_zero I (M := M))
    A hXd hYd hXZ hYZ hAX hAY
  have hd1 := leviCivitaConnection_cosymplecticAffineOneForm hcos hp hX hY hZ x
  have hd2 := leviCivitaConnection_cosymplecticAffineOneForm hcos hp hY hX hZ x
  rw [← hXu, ← hYv, ← hZw,
    (cosymplecticConformalConnection S p).curvatureTensor_apply x hX hY hZ,
    (leviCivitaConnection I M).curvatureTensor_apply x hX hY hZ,
    cosymplecticConformalConnection_def, cosymplecticAffineConnection_def, hcurv]
  dsimp only [A] at hd1 hd2 ⊢
  rw [hd1, hd2, hXu, hYv, hZw]
  refine ext_inner_right ℝ fun z ↦ ?_
  have hηp : ∀ y : M, S.η y (mgradient I p y) = 0 := fun y ↦ by
    rw [← S.inner_ξ_left, inner_mgradient_right, hξp y]
  have hηq : ∀ y : M, S.η y (cosymplecticGradQ S p y) = 0 := fun y ↦ by
    rw [cosymplecticGradQ_apply, S.η_φ]
  have hηA (a b : TangentSpace I x) :
      S.η x (cosymplecticAffineOneForm S (mgradient I p) (cosymplecticGradQ S p) x a b) = 0 :=
    eta_cosymplecticAffineOneForm S _ _ hηp hηq x a b
  have hH_A_left (a b c : TangentSpace I x) :
      horizInner S x (cosymplecticAffineOneForm S (mgradient I p) (cosymplecticGradQ S p) x a b)
        c = ⟪cosymplecticAffineOneForm S (mgradient I p) (cosymplecticGradQ S p) x a b, c⟫ := by
    rw [horizInner_apply, hηA, zero_mul, sub_zero]
  have hH_A_right (c a b : TangentSpace I x) :
      horizInner S x c (cosymplecticAffineOneForm S (mgradient I p) (cosymplecticGradQ S p) x a b)
        = ⟪c, cosymplecticAffineOneForm S (mgradient I p) (cosymplecticGradQ S p) x a b⟫ := by
    rw [horizInner_apply, hηA, mul_zero, sub_zero]
  obtain ⟨_, hpq, hq_lam⟩ := mgradient_eq_neg_phi_cosymplecticGradQ S p x (hξp x)
  have hqp : ⟪cosymplecticGradQ S p x, mgradient I p x⟫ = 0 := by rw [real_inner_comm, hpq]
  have hφp : S.φ x (mgradient I p x) = cosymplecticGradQ S p x :=
    (cosymplecticGradQ_apply S p x).symm
  have hφq : S.φ x (cosymplecticGradQ S p x) = -mgradient I p x := by
    rw [cosymplecticGradQ_apply, S.φ_apply_φ, hηp x, zero_smul, add_zero]
  have hP_φ (a : TangentSpace I x) :
      ⟪mgradient I p x, S.φ x a⟫ = -⟪cosymplecticGradQ S p x, a⟫ := by rw [S.inner_φ_right, hφp]
  have hQ_φ (a : TangentSpace I x) :
      ⟪cosymplecticGradQ S p x, S.φ x a⟫ = ⟪mgradient I p x, a⟫ := by
    rw [S.inner_φ_right, hφq, inner_neg_left, neg_neg]
  have hP_phi_r (a : TangentSpace I x) :
      phiForm S x a (mgradient I p x) = -⟪cosymplecticGradQ S p x, a⟫ := by
    rw [phiForm_swap, phiForm_apply, hφp]
  have hQ_phi_r (a : TangentSpace I x) :
      phiForm S x a (cosymplecticGradQ S p x) = ⟪mgradient I p x, a⟫ := by
    rw [phiForm_swap, phiForm_apply, hφq, inner_neg_left, neg_neg]
  have hH_P_r (a : TangentSpace I x) :
      horizInner S x a (mgradient I p x) = ⟪mgradient I p x, a⟫ := by
    rw [horizInner_apply, hηp x, mul_zero, sub_zero, real_inner_comm]
  have hH_Q_r (a : TangentSpace I x) :
      horizInner S x a (cosymplecticGradQ S p x) = ⟪cosymplecticGradQ S p x, a⟫ := by
    rw [horizInner_apply, hηq x, mul_zero, sub_zero, real_inner_comm]
  have hp_symm := hessian_symm x (hp.contMDiffAt.of_le (by simp)) u v
  rw [hessian_def, hessian_def] at hp_symm
  have hpvu : ⟪leviCivitaConnection I M (mgradient I p) x v, u⟫ =
      ⟪leviCivitaConnection I M (mgradient I p) x u, v⟫ := hp_symm.symm
  have hφ_in (a b : TangentSpace I x) :
      ⟪S.φ x a, b⟫ = phiForm S x a b := (phiForm_apply S x a b).symm
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_horizProj_left, inner_conformalPOp_left, inner_conformalQOp_left,
    inner_conformalBetaOp_left, conformalP2_def, conformalQ2_def, conformalAlpha_apply,
    conformalBeta_apply, conformalLambda_apply, hessian_def, hφ_in]
  simp only [hH_A_left, hH_A_right, inner_cosymplecticAffineOneForm_eval,
    inner_right_cosymplecticAffineOneForm_eval, phiForm_cosymplecticAffineOneForm_left,
    phiForm_cosymplecticAffineOneForm_right]
  simp only [hP_φ, hQ_φ, hP_phi_r, hQ_phi_r, hH_P_r, hH_Q_r,
    phiForm_swap S x v u, phiForm_swap S x w u, phiForm_swap S x w v,
    horizInner_comm S x v u, horizInner_comm S x w u, horizInner_comm S x w v,
    hpq, hqp, ← hq_lam, hpvu]
  ring

theorem riemannCurvatureTensor_cosymplecticConformalConnection
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) (u v w z : TangentSpace I x) :
    let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
    (cosymplecticConformalConnection S p).riemannCurvatureTensor x u v w z =
      (leviCivitaConnection I M).riemannCurvatureTensor x u v w z -
        conformalP2 S p x v w * horizInner S x u z +
        conformalP2 S p x u w * horizInner S x v z -
        horizInner S x v w * conformalP2 S p x u z +
        horizInner S x u w * conformalP2 S p x v z -
        conformalQ2 S p x v w * phiForm S x u z +
        conformalQ2 S p x u w * phiForm S x v z -
        phiForm S x v w * conformalQ2 S p x u z +
        phiForm S x u w * conformalQ2 S p x v z -
        conformalAlpha S p x u v * phiForm S x w z -
        phiForm S x u v * conformalBeta S p x w z := by
  intro _
  rw [riemannCurvatureTensor_apply, riemannCurvatureTensor_apply,
    curvatureTensor_cosymplecticConformalConnection hcos hp hξp]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_horizProj_left, inner_conformalPOp_left, inner_conformalQOp_left,
    inner_conformalBetaOp_left, phiForm_apply]

end ConformalCurvatureFormula

end Papers.arxiv_2105_09231

end

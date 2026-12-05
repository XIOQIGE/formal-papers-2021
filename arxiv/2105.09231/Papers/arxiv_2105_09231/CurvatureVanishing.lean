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

public import Papers.arxiv_2105_09231.CurvatureFormula

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Vanishing of Cosymplectic Bochner Curvature (`Section 4.3`, `Theorem 4.1`)

Formalization of Section 4.3 (`Equations (4.12)–(4.25)` and `Theorem 4.1`, lines 581–718) of
`arXiv:2105.09231v1` (*On Cosymplectic Conformal Connections* by Punam Gupta):

- Repaired zero-curvature reductions (`conformalQ2_skew_of_two_le`,
  `conformalAlpha_sub_conformalBeta_eq`, `conformalBeta_eq_sub_two_conformalQ2_of_two_le`,
  `trace_conformalP2_add_conformalLambda_eq_zero`,
  `conformalLambda_eq_cosymplecticBochnerScalarL_div`,
  `conformalAlpha_eq_of_curvatureTensor_eq_zero`, `conformalBeta_eq_of_curvatureTensor_eq_zero`).
- Sharp theorem `theorem_4_1_of_two_le` (`2 ≤ m`), `theorem_4_1` (`2 < m`), and flat `7`-dimensional
  non-vacuity witness `theorem_4_1_witness_7d` on `standardCosymplecticOdd 3`.

## Source correspondence

- `main.tex` (`arXiv:2105.09231v1`), Section 4 (lines 581–718),
  Equations `\label{eq-ct}`–`\label{eq-LLL}` and `Theorem 4.1`.

## Formalization notes

See `Papers/arxiv_2105_09231/README.md` (`## Formalization Notes`) for the sign changes in
`eq-ct`, `eq-B`, `eq-BB`, `eq-BBB`, `eq-LL`, `eq-LLL`, and the coefficient `L / (m + 2)` in
line 698.
-/

public section

open Bundle CovariantDerivative TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2105_09231

section Helpers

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

private theorem phiForm_phi_left
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (x : M) (a b : TangentSpace I x) :
    phiForm S x (S.φ x a) b = -horizInner S x a b := by
  rw [phiForm_swap, phiForm_phi_right, horizInner_comm]

private theorem sum_inner_mul_linear {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (F : V →ₗ[ℝ] ℝ) (a : V) :
    ∑ i, ⟪a, b i⟫ * F (b i) = F a := by
  conv_rhs => rw [← b.sum_repr' a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, real_inner_comm]

private theorem sum_inner_mul_inner_left {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (a T : V) :
    ∑ i, ⟪a, b i⟫ * ⟪T, b i⟫ = ⟪T, a⟫ := by
  calc ∑ i, ⟪a, b i⟫ * ⟪T, b i⟫
      = ∑ i, ⟪a, b i⟫ * ⟪b i, T⟫ := Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm T (b i)]
    _ = ⟪a, T⟫ := b.sum_inner_mul_inner a T
    _ = ⟪T, a⟫ := real_inner_comm _ _

private theorem sum_inner_mul_phi_linear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) {x : M} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (F : TangentSpace I x →ₗ[ℝ] ℝ)
    (a : TangentSpace I x) : ∑ i, ⟪a, b i⟫ * F (S.φ x (b i)) = F (S.φ x a) :=
  sum_inner_mul_linear b (F.comp (S.φ x)) a

private theorem linearMap_horizProj
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (x : M) (F : TangentSpace I x →ₗ[ℝ] ℝ)
    (hξ : F (S.ξ x) = 0) (v : TangentSpace I x) : F (horizProj S x v) = F v := by
  rw [horizProj_apply, map_sub, map_smul, smul_eq_mul, hξ, mul_zero, sub_zero]

private theorem linearMap_phi_phi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (x : M) (F : TangentSpace I x →ₗ[ℝ] ℝ)
    (hξ : F (S.ξ x) = 0) (v : TangentSpace I x) : F (S.φ x (S.φ x v)) = -F v := by
  rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, hξ, mul_zero, add_zero]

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

/-! ### Section 4.3: Zero-Curvature Reductions and Theorem 4.1 (`lines 581–718`) -/

section ZeroCurvatureReductions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def conformalQ2SymmLM
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M) (w : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] ℝ where
  toFun := fun u ↦ conformalQ2 S p x u w + conformalQ2 S p x w u
  map_add' := fun u₁ u₂ ↦ by
    simp only [conformalQ2_def, phiForm_apply, map_add, inner_add_left, inner_add_right]; ring
  map_smul' := fun c u ↦ by
    simp only [conformalQ2_def, phiForm_apply, map_smul, real_inner_smul_left,
      real_inner_smul_right, RingHom.id_apply]; ring

private def conformalAlphaSubBetaLeftLM
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (x : M) (v : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] ℝ where
  toFun := fun u ↦ conformalAlpha S p x u v - conformalBeta S p x u v
  map_add' := fun u₁ u₂ ↦ by
    simp only [conformalAlpha_apply, conformalBeta_apply, map_add, inner_add_left,
      inner_add_right]; ring
  map_smul' := fun c u ↦ by
    simp only [conformalAlpha_apply, conformalBeta_apply, map_smul, real_inner_smul_left,
      real_inner_smul_right, RingHom.id_apply]; ring

private theorem conformalP2_horizProj_right
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) (u v : TangentSpace I x) :
    conformalP2 S p x u (horizProj S x v) = conformalP2 S p x u v := by
  rw [← inner_conformalPOp_left, horizProj_apply, inner_sub_right, real_inner_smul_right,
    inner_conformalPOp_left, inner_conformalPOp_left, conformalP2_xi_right hcos hp hξp,
    mul_zero, sub_zero]

private theorem sum_phi_conformalP2
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, conformalP2 S p x (S.φ x (b i)) (S.φ x (b i)) =
      ∑ i, conformalP2 S p x (b i) (b i) := by
  let P_lm : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := conformalPOp S p x
      map_add' := fun u₁ u₂ ↦ ext_inner_right ℝ fun v ↦ by
        rw [inner_add_left, inner_conformalPOp_left, inner_conformalPOp_left,
          inner_conformalPOp_left, conformalP2_symm S hp x (u₁ + u₂) v,
          conformalP2_symm S hp x u₁ v, conformalP2_symm S hp x u₂ v,
          ← inner_conformalPOp_left, ← inner_conformalPOp_left, ← inner_conformalPOp_left,
          inner_add_right]
      map_smul' := fun c u ↦ ext_inner_right ℝ fun v ↦ by
        rw [RingHom.id_apply, real_inner_smul_left, inner_conformalPOp_left,
          conformalP2_symm S hp x (c • u) v, ← inner_conformalPOp_left, real_inner_smul_right,
          inner_conformalPOp_left, conformalP2_symm S hp x v u,
          ← inner_conformalPOp_left] }
  have hηP (v : TangentSpace I x) : S.η x (P_lm v) = 0 := by
    rw [← S.inner_ξ_right]
    exact (inner_conformalPOp_left S p x v (S.ξ x)).trans (conformalP2_xi_right hcos hp hξp x v)
  have htr := sum_trace_phi_diag S x P_lm hηP b
  simpa only [P_lm, LinearMap.coe_mk, AddHom.coe_mk, inner_conformalPOp_left] using htr

omit [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem sum_phiForm_phi_basis
    (S : AlmostContactMetricStructure I M) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, phiForm S x (S.φ x (b i)) (b i) = -2 * (m : ℝ) := by
  have hcard : (Fintype.card ι : ℝ) = 2 * (m : ℝ) + 1 := by
    exact_mod_cast (Module.finrank_eq_card_basis b.toBasis).symm.trans hdim
  have hterm (i : ι) : phiForm S x (S.φ x (b i)) (b i) = -1 + S.η x (b i) * S.η x (b i) := by
    rw [phiForm_apply, S.φ_apply_φ, inner_add_left, inner_neg_left, real_inner_smul_left,
      b.inner_eq_one, S.inner_ξ_left]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
    sum_eta_sq_basis S b]
  ring

private theorem sum_conformalQ2_symm_phi
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, (conformalQ2 S p x (S.φ x (b i)) (b i) +
      conformalQ2 S p x (b i) (S.φ x (b i))) = 0 := by
  have hterm (i : ι) :
      conformalQ2 S p x (S.φ x (b i)) (b i) + conformalQ2 S p x (b i) (S.φ x (b i)) =
        -conformalP2 S p x (S.φ x (b i)) (S.φ x (b i)) + conformalP2 S p x (b i) (b i) := by
    rw [conformalQ2_eq_neg_conformalP2_phi hcos hp hξp,
      conformalP2_eq_conformalQ2_phi hcos hp hξp x (b i) (b i)]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_phi_conformalP2 hcos hp hξp x b, neg_add_cancel]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem exists_orthonormal_four_horiz
    (S : AlmostContactMetricStructure I M) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m) (x : M) :
    ∃ e₁ e₃ : TangentSpace I x,
      ‖e₁‖ = 1 ∧ ‖e₃‖ = 1 ∧ S.η x e₁ = 0 ∧ S.η x e₃ = 0 ∧
        ⟪e₁, e₃⟫ = 0 ∧ ⟪S.φ x e₁, e₃⟫ = 0 := by
  have hfin : Module.finrank ℝ (TangentSpace I x) = 2 * m + 1 := hdim
  have hker1 : 4 ≤ Module.finrank ℝ (LinearMap.ker (S.η x)) := by
    have h := LinearMap.finrank_range_add_finrank_ker (S.η x)
    have hle : Module.finrank ℝ (LinearMap.range (S.η x)) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (S.η x))
    omega
  have : Nontrivial (LinearMap.ker (S.η x)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨u₁, hu₁⟩, hu₁0⟩ := exists_ne (0 : LinearMap.ker (S.η x))
  let e₁ : TangentSpace I x := ‖u₁‖⁻¹ • u₁
  have he₁_norm : ‖e₁‖ = 1 := norm_smul_inv_norm fun h ↦ hu₁0 (Subtype.ext h)
  have he₁_η : S.η x e₁ = 0 := by simp [e₁, LinearMap.mem_ker.mp hu₁]
  let L : TangentSpace I x →ₗ[ℝ] ℝ × ℝ × ℝ :=
    { toFun := fun v ↦ (S.η x v, ⟪e₁, v⟫, ⟪S.φ x e₁, v⟫)
      map_add' := fun u v ↦ by simp [map_add, inner_add_right]
      map_smul' := fun c v ↦ by simp [map_smul, real_inner_smul_right] }
  have hker3 : 2 ≤ Module.finrank ℝ (LinearMap.ker L) := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    have hrange3 : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
    have hle : Module.finrank ℝ (LinearMap.range L) ≤ 3 :=
      hrange3 ▸ Submodule.finrank_le (LinearMap.range L)
    omega
  have : Nontrivial (LinearMap.ker L) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨u₃, hu₃⟩, hu₃0⟩ := exists_ne (0 : LinearMap.ker L)
  let e₃ : TangentSpace I x := ‖u₃‖⁻¹ • u₃
  have he₃_norm : ‖e₃‖ = 1 := norm_smul_inv_norm fun h ↦ hu₃0 (Subtype.ext h)
  have hLu₃ : L e₃ = 0 := by
    rw [show e₃ = ‖u₃‖⁻¹ • u₃ from rfl, map_smul, LinearMap.mem_ker.mp hu₃, smul_zero]
  exact ⟨e₁, e₃, he₁_norm, he₃_norm, he₁_η, congrArg Prod.fst hLu₃,
    congrArg (fun t : ℝ × ℝ × ℝ ↦ t.2.1) hLu₃, congrArg (fun t : ℝ × ℝ × ℝ ↦ t.2.2) hLu₃⟩

/-- **Covariant Levi-Civita curvature under `R^D = 0` (repaired `eq-ct`)**:
the sign of `phiForm S x u v * conformalBeta S p x w z` is `+` (correcting `-` in `main.tex`
lines 592 and 602). -/
theorem riemannCurvatureTensor_eq_of_curvatureTensor_eq_zero
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0)
    (u v w z : TangentSpace I x) :
    (leviCivitaConnection I M).riemannCurvatureTensor x u v w z =
      conformalP2 S p x v w * horizInner S x u z -
        conformalP2 S p x u w * horizInner S x v z +
        horizInner S x v w * conformalP2 S p x u z -
        horizInner S x u w * conformalP2 S p x v z +
        conformalQ2 S p x v w * phiForm S x u z -
        conformalQ2 S p x u w * phiForm S x v z +
        phiForm S x v w * conformalQ2 S p x u z -
        phiForm S x u w * conformalQ2 S p x v z +
        conformalAlpha S p x u v * phiForm S x w z +
        phiForm S x u v * conformalBeta S p x w z := by
  let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
  have h := riemannCurvatureTensor_cosymplecticConformalConnection hcos hp hξp x u v w z
  dsimp only at h hR0
  rw [riemannCurvatureTensor_apply, hR0] at h
  simp only [LinearMap.zero_apply, inner_zero_left] at h
  linarith

private theorem curvature_swap_pairs_identity
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0)
    (u v w z : TangentSpace I x) :
    (conformalQ2 S p x v w + conformalQ2 S p x w v) * phiForm S x u z -
        (conformalQ2 S p x u w + conformalQ2 S p x w u) * phiForm S x v z +
        (conformalQ2 S p x u z + conformalQ2 S p x z u) * phiForm S x v w -
        (conformalQ2 S p x v z + conformalQ2 S p x z v) * phiForm S x u w +
        (conformalAlpha S p x u v - conformalBeta S p x u v) * phiForm S x w z -
        (conformalAlpha S p x w z - conformalBeta S p x w z) * phiForm S x u v = 0 := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have htor := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hswap := hmc.riemannCurvatureTensor_swap_pairs _ htor x u v w z
  rw [riemannCurvatureTensor_eq_of_curvatureTensor_eq_zero hcos hp hξp hR0 u v w z,
    riemannCurvatureTensor_eq_of_curvatureTensor_eq_zero hcos hp hξp hR0 w z u v,
    conformalP2_symm S hp x v w, conformalP2_symm S hp x z u, conformalP2_symm S hp x w u,
    conformalP2_symm S hp x z v, conformalP2_symm S hp x w v,
    horizInner_comm S x v w, horizInner_comm S x u w, horizInner_comm S x w v,
    horizInner_comm S x z v, horizInner_comm S x w u, horizInner_comm S x z u,
    phiForm_swap S x w v, phiForm_swap S x z v, phiForm_swap S x z u, phiForm_swap S x w u]
    at hswap
  linarith

/-- **Skew-symmetry of `q₂` under `R^D = 0` for `2 ≤ m` (`Equation (4.14)`, `eq-qij`)**:
`q₂(u, v) + q₂(v, u) = 0`. -/
theorem conformalQ2_skew_of_two_le
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0)
    (v w : TangentSpace I x) :
    conformalQ2 S p x v w + conformalQ2 S p x w v = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum : ∑ i,
      ((conformalQ2 S p x v w + conformalQ2 S p x w v) * phiForm S x (S.φ x (b i)) (b i) -
        (conformalQ2 S p x (S.φ x (b i)) w + conformalQ2 S p x w (S.φ x (b i))) *
          phiForm S x v (b i) +
        (conformalQ2 S p x (S.φ x (b i)) (b i) + conformalQ2 S p x (b i) (S.φ x (b i))) *
          phiForm S x v w -
        (conformalQ2 S p x v (b i) + conformalQ2 S p x (b i) v) *
          phiForm S x (S.φ x (b i)) w +
        (conformalAlpha S p x (S.φ x (b i)) v - conformalBeta S p x (S.φ x (b i)) v) *
          phiForm S x w (b i) -
        (conformalAlpha S p x w (b i) - conformalBeta S p x w (b i)) *
          phiForm S x (S.φ x (b i)) v) = 0 :=
    Finset.sum_eq_zero fun i _ ↦
      curvature_swap_pairs_identity hcos hp hξp hR0 (S.φ x (b i)) v w (b i)
  have h1 : ∑ i, (conformalQ2 S p x v w + conformalQ2 S p x w v) *
      phiForm S x (S.φ x (b i)) (b i) =
      (-2 * (m : ℝ)) * (conformalQ2 S p x v w + conformalQ2 S p x w v) := by
    rw [← Finset.mul_sum, sum_phiForm_phi_basis S hdim x b, mul_comm]
  have h2 : ∑ i, (conformalQ2 S p x (S.φ x (b i)) w + conformalQ2 S p x w (S.φ x (b i))) *
      phiForm S x v (b i) = -(conformalQ2 S p x v w + conformalQ2 S p x w v) := by
    have ht (i) : (conformalQ2 S p x (S.φ x (b i)) w + conformalQ2 S p x w (S.φ x (b i))) *
        phiForm S x v (b i) = ⟪S.φ x v, b i⟫ * conformalQ2SymmLM S p x w (S.φ x (b i)) := by
      rw [phiForm_apply, mul_comm]; rfl
    simp_rw [ht, sum_inner_mul_phi_linear S b]
    have hξ0 : conformalQ2SymmLM S p x w (S.ξ x) = 0 := by
      dsimp [conformalQ2SymmLM]
      rw [conformalQ2_xi_left hcos hp hξp, conformalQ2_xi_right hcos hp hξp, add_zero]
    rw [linearMap_phi_phi S x _ hξ0]
    rfl
  have h3 : ∑ i, (conformalQ2 S p x (S.φ x (b i)) (b i) +
      conformalQ2 S p x (b i) (S.φ x (b i))) * phiForm S x v w = 0 := by
    rw [← Finset.sum_mul, sum_conformalQ2_symm_phi hcos hp hξp x b, zero_mul]
  have h4 : ∑ i, (conformalQ2 S p x v (b i) + conformalQ2 S p x (b i) v) *
      phiForm S x (S.φ x (b i)) w = -(conformalQ2 S p x v w + conformalQ2 S p x w v) := by
    have ht (i) : (conformalQ2 S p x v (b i) + conformalQ2 S p x (b i) v) *
        phiForm S x (S.φ x (b i)) w =
          -(⟪horizProj S x w, b i⟫ * conformalQ2SymmLM S p x v (b i)) := by
      rw [phiForm_phi_left, horizInner_comm, ← inner_horizProj_left]
      dsimp [conformalQ2SymmLM]; ring
    simp_rw [ht, Finset.sum_neg_distrib, sum_inner_mul_linear]
    have hξ0 : conformalQ2SymmLM S p x v (S.ξ x) = 0 := by
      dsimp [conformalQ2SymmLM]
      rw [conformalQ2_xi_left hcos hp hξp, conformalQ2_xi_right hcos hp hξp, add_zero]
    rw [linearMap_horizProj S x _ hξ0]
    dsimp [conformalQ2SymmLM]; ring
  have h5 : ∑ i, ((conformalAlpha S p x (S.φ x (b i)) v - conformalBeta S p x (S.φ x (b i)) v) *
        phiForm S x w (b i) -
      (conformalAlpha S p x w (b i) - conformalBeta S p x w (b i)) *
        phiForm S x (S.φ x (b i)) v) = 0 := by
    have ht (i) : (conformalAlpha S p x (S.φ x (b i)) v - conformalBeta S p x (S.φ x (b i)) v) *
          phiForm S x w (b i) -
        (conformalAlpha S p x w (b i) - conformalBeta S p x w (b i)) *
          phiForm S x (S.φ x (b i)) v =
        ⟪S.φ x w, b i⟫ * conformalAlphaSubBetaLeftLM S p x v (S.φ x (b i)) -
          ⟪horizProj S x v, b i⟫ * conformalAlphaSubBetaLeftLM S p x w (b i) := by
      rw [phiForm_apply, phiForm_phi_left, horizInner_comm, ← inner_horizProj_left,
        conformalAlpha_skew S p x w (b i), conformalBeta_skew S p x w (b i)]
      dsimp [conformalAlphaSubBetaLeftLM]; ring
    simp_rw [ht, Finset.sum_sub_distrib, sum_inner_mul_phi_linear S b, sum_inner_mul_linear]
    have hξv : conformalAlphaSubBetaLeftLM S p x v (S.ξ x) = 0 := by
      dsimp [conformalAlphaSubBetaLeftLM]
      rw [conformalAlpha_xi_left hcos hp hξp, conformalBeta_xi_left S p x (hξp x), sub_zero]
    have hξw : conformalAlphaSubBetaLeftLM S p x w (S.ξ x) = 0 := by
      dsimp [conformalAlphaSubBetaLeftLM]
      rw [conformalAlpha_xi_left hcos hp hξp, conformalBeta_xi_left S p x (hξp x), sub_zero]
    rw [linearMap_phi_phi S x _ hξv, linearMap_horizProj S x _ hξw]
    dsimp [conformalAlphaSubBetaLeftLM]
    rw [conformalAlpha_skew S p x w v, conformalBeta_skew S p x w v]
    ring
  rw [Finset.sum_sub_distrib] at h5
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3, h4] at hsum
  have h2m : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : -(2 * (m : ℝ) - 2) ≠ 0 := fun h ↦ by linarith
  have htot : (-(2 * (m : ℝ) - 2)) * (conformalQ2 S p x v w + conformalQ2 S p x w v) = 0 := by
    linarith
  exact (mul_eq_zero.mp htot).resolve_left hm2

/-- **Repaired difference formula (`lines 618–629`)**:
`α(u, v) - β(u, v) = ((-Δp - 2λ) / m) * φ(u, v)` when `R^D = 0` and `2 ≤ m`. -/
theorem conformalAlpha_sub_conformalBeta_eq
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0)
    (u v : TangentSpace I x) :
    conformalAlpha S p x u v - conformalBeta S p x u v =
      ((-laplaceBeltrami I p x - 2 * conformalLambda I p x) / (m : ℝ)) * phiForm S x u v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hrel (w z : TangentSpace I x) :
      (conformalAlpha S p x u v - conformalBeta S p x u v) * phiForm S x w z =
        (conformalAlpha S p x w z - conformalBeta S p x w z) * phiForm S x u v := by
    have h0 := curvature_swap_pairs_identity hcos hp hξp hR0 u v w z
    rw [conformalQ2_skew_of_two_le hcos hdim hm hp hξp hR0 v w,
      conformalQ2_skew_of_two_le hcos hdim hm hp hξp hR0 u w,
      conformalQ2_skew_of_two_le hcos hdim hm hp hξp hR0 u z,
      conformalQ2_skew_of_two_le hcos hdim hm hp hξp hR0 v z] at h0
    linarith
  have hsum :
      ∑ i, (conformalAlpha S p x u v - conformalBeta S p x u v) *
          phiForm S x (S.φ x (b i)) (b i) =
        ∑ i, (conformalAlpha S p x (S.φ x (b i)) (b i) -
            conformalBeta S p x (S.φ x (b i)) (b i)) * phiForm S x u v :=
    Finset.sum_congr rfl fun i _ ↦ hrel (S.φ x (b i)) (b i)
  have hlhs :
      ∑ i, (conformalAlpha S p x u v - conformalBeta S p x u v) *
          phiForm S x (S.φ x (b i)) (b i) =
        (-2 * (m : ℝ)) * (conformalAlpha S p x u v - conformalBeta S p x u v) := by
    rw [← Finset.mul_sum, sum_phiForm_phi_basis S hdim x b, mul_comm]
  have hskew_sum :
      ∑ i, (conformalAlpha S p x (S.φ x (b i)) (b i) -
          conformalBeta S p x (S.φ x (b i)) (b i)) =
        2 * laplaceBeltrami I p x + 4 * conformalLambda I p x := by
    have h1 (i) := conformalAlpha_skew S p x (S.φ x (b i)) (b i)
    have h2 (i) := conformalBeta_skew S p x (S.φ x (b i)) (b i)
    simp_rw [Finset.sum_sub_distrib, h1, h2, Finset.sum_neg_distrib,
      sum_phi_conformalAlpha hcos hp hξp x b, sum_phi_conformalBeta S p x (hξp x) b]
    ring
  rw [hlhs, ← Finset.sum_mul, hskew_sum] at hsum
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp; linarith

/-- **Repaired `Equation (4.16)` (`eq-B`)**:
`β(u, v) = ((trP + 2λ) / m) * φ(u, v) - 2 * q₂(u, v)` when `R^D = 0` and `2 ≤ m`. -/
theorem conformalBeta_eq_sub_two_conformalQ2_of_two_le
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    conformalBeta S p x u v =
      ((∑ i, conformalP2 S p x (b i) (b i) + 2 * conformalLambda I p x) / (m : ℝ)) *
          phiForm S x u v -
        2 * conformalQ2 S p x u v := by
  have hdiff := conformalAlpha_sub_conformalBeta_eq hcos hdim hm hp hξp hR0 u v
  have hα := conformalAlpha_eq_sub_conformalQ2 S p x u v
  have hq := conformalQ2_skew_of_two_le hcos hdim hm hp hξp hR0 u v
  have htr := trace_conformalP2 S hdim p x (hξp x) b
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [htr]
  field_simp at hdiff ⊢
  linear_combination -hdiff + (m : ℝ) * hα + (m : ℝ) * hq

/-- **Repaired `Equation (4.17)` (`eq-BB`)**:
`tr(p₂) + (m + 2) * λ = 0` when `R^D = 0` and `2 ≤ m`. -/
theorem trace_conformalP2_add_conformalLambda_eq_zero
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, conformalP2 S p x (b i) (b i) + ((m : ℝ) + 2) * conformalLambda I p x = 0 := by
  obtain ⟨e₁, e₃, he₁, he₃, he₁η, he₃η, he₁₃, heφ₁₃⟩ :=
    exists_orthonormal_four_horiz S hdim hm x
  let e₂ := S.φ x e₁
  let e₄ := S.φ x e₃
  have htor := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hcyc := (leviCivitaConnection I M).riemannCurvatureTensor_cyclic_eq_zero htor x e₁ e₂ e₃ e₄
  rw [riemannCurvatureTensor_eq_of_curvatureTensor_eq_zero hcos hp hξp hR0 e₁ e₂ e₃ e₄,
    riemannCurvatureTensor_eq_of_curvatureTensor_eq_zero hcos hp hξp hR0 e₂ e₃ e₁ e₄,
    riemannCurvatureTensor_eq_of_curvatureTensor_eq_zero hcos hp hξp hR0 e₃ e₁ e₂ e₄] at hcyc
  have hα (a c : TangentSpace I x) :
      conformalAlpha S p x a c =
        -2 * conformalQ2 S p x a c + conformalLambda I p x * phiForm S x a c := by
    have ha := conformalAlpha_eq_sub_conformalQ2 S p x a c
    have hq := conformalQ2_skew_of_two_le hcos hdim hm hp hξp hR0 a c
    linarith
  have hβ (a c : TangentSpace I x) :=
    conformalBeta_eq_sub_two_conformalQ2_of_two_le hcos hdim hm hp hξp hR0 b a c
  have hq21 := eq_neg_of_add_eq_zero_right
    (conformalQ2_skew_of_two_le hcos hdim hm hp hξp hR0 e₁ e₂)
  have hq32 := eq_neg_of_add_eq_zero_right
    (conformalQ2_skew_of_two_le hcos hdim hm hp hξp hR0 e₂ e₃)
  have hq13 := eq_neg_of_add_eq_zero_right
    (conformalQ2_skew_of_two_le hcos hdim hm hp hξp hR0 e₃ e₁)
  have h12 : phiForm S x e₁ e₂ = 1 := by
    rw [phiForm_apply]; change ⟪e₂, e₂⟫ = 1
    rw [S.inner_φ_φ', he₁η, mul_zero, sub_zero, real_inner_self_eq_norm_sq, he₁, one_pow]
  have h34 : phiForm S x e₃ e₄ = 1 := by
    rw [phiForm_apply]; change ⟪e₄, e₄⟫ = 1
    rw [S.inner_φ_φ', he₃η, mul_zero, sub_zero, real_inner_self_eq_norm_sq, he₃, one_pow]
  have h23 : phiForm S x e₂ e₃ = 0 := by
    rw [phiForm_apply]; change ⟪S.φ x (S.φ x e₁), e₃⟫ = 0
    rw [S.φ_apply_φ, he₁η, zero_smul, add_zero, inner_neg_left, he₁₃, neg_zero]
  have h31 : phiForm S x e₃ e₁ = 0 := by
    rw [phiForm_apply, S.inner_φ_left, real_inner_comm, heφ₁₃, neg_zero]
  have h14 : phiForm S x e₁ e₄ = 0 := by
    rw [phiForm_apply]; change ⟪e₂, S.φ x e₃⟫ = 0
    rw [S.inner_φ_right]; change -⟪S.φ x (S.φ x e₁), e₃⟫ = 0
    rw [S.φ_apply_φ, he₁η, zero_smul, add_zero, inner_neg_left, he₁₃, neg_zero, neg_zero]
  have h24 : phiForm S x e₂ e₄ = 0 := by
    rw [phiForm_apply]; change ⟪S.φ x (S.φ x e₁), S.φ x e₃⟫ = 0
    rw [S.inner_φ_φ', S.η_φ, zero_mul, sub_zero, heφ₁₃]
  rw [hα e₁ e₂, hα e₂ e₃, hα e₃ e₁, hβ e₃ e₄, hβ e₁ e₄, hβ e₂ e₄,
    conformalP2_symm S hp x e₁ e₂, conformalP2_symm S hp x e₂ e₃, conformalP2_symm S hp x e₃ e₁,
    horizInner_comm S x e₁ e₂, horizInner_comm S x e₂ e₃, horizInner_comm S x e₃ e₁,
    hq21, hq32, hq13, phiForm_swap S x e₂ e₁, phiForm_swap S x e₃ e₂, phiForm_swap S x e₁ e₃]
    at hcyc
  have hcoeff :
      ((∑ i, conformalP2 S p x (b i) (b i) + 2 * conformalLambda I p x) / (m : ℝ) +
        conformalLambda I p x) *
        (phiForm S x e₁ e₂ * phiForm S x e₃ e₄ + phiForm S x e₂ e₃ * phiForm S x e₁ e₄ +
          phiForm S x e₃ e₁ * phiForm S x e₂ e₄) = 0 := by rw [← hcyc]; ring
  rw [h12, h34, h23, h31, h14, h24] at hcoeff
  have h0 : (∑ i, conformalP2 S p x (b i) (b i) + 2 * conformalLambda I p x) / (m : ℝ) +
      conformalLambda I p x = 0 := by linarith
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp at h0; linarith

/-- **Repaired `Equation (4.18)` (`eq-BBB`)**:
`β(u, v) = -2 * q₂(u, v) - λ * φ(u, v)` when `R^D = 0` and `2 ≤ m`. -/
theorem conformalBeta_eq_neg_two_conformalQ2_sub_conformalLambda
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0)
    (u v : TangentSpace I x) :
    conformalBeta S p x u v =
      -2 * conformalQ2 S p x u v - conformalLambda I p x * phiForm S x u v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hB := conformalBeta_eq_sub_two_conformalQ2_of_two_le hcos hdim hm hp hξp hR0 b u v
  have hBB := trace_conformalP2_add_conformalLambda_eq_zero hcos hdim hm hp hξp hR0 b
  have htr : ∑ i, conformalP2 S p x (b i) (b i) = -(((m : ℝ) + 2) * conformalLambda I p x) := by
    linarith
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hB, htr]; field_simp; ring

/-- **Ricci curvature under `R^D = 0` (`Equation (4.21)`, `eq-ct1`)**:
`K(v, w) = (2m + 4) * p₂(v, w) + tr(p₂) * horizInner(v, w)` when `R^D = 0` and `2 ≤ m`. -/
theorem ricciTensor_eq_of_curvatureTensor_eq_zero
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (v w : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x v w =
      (2 * (m : ℝ) + 4) * conformalP2 S p x v w +
        (∑ i, conformalP2 S p x (b i) (b i)) * horizInner S x v w := by
  rw [ricciTensor_eq_sum_riemannCurvatureTensor _ x b]
  simp_rw [riemannCurvatureTensor_eq_of_curvatureTensor_eq_zero hcos hp hξp hR0]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have s1 : ∑ i, conformalP2 S p x v w * horizInner S x (b i) (b i) =
      2 * (m : ℝ) * conformalP2 S p x v w := by
    rw [← Finset.mul_sum, sum_horizInner_basis S hdim x b]; ring
  have s2 : ∑ i, conformalP2 S p x (b i) w * horizInner S x v (b i) = conformalP2 S p x v w := by
    have ht (i) : conformalP2 S p x (b i) w * horizInner S x v (b i) =
        ⟪horizProj S x v, b i⟫ * ⟪conformalPOp S p x w, b i⟫ := by
      rw [conformalP2_symm S hp, ← inner_horizProj_left, ← inner_conformalPOp_left, mul_comm]
    simp_rw [ht, sum_inner_mul_inner_left, inner_conformalPOp_left,
      conformalP2_horizProj_right hcos hp hξp, conformalP2_symm S hp]
  have s3 : ∑ i, horizInner S x v w * conformalP2 S p x (b i) (b i) =
      (∑ i, conformalP2 S p x (b i) (b i)) * horizInner S x v w := by
    rw [← Finset.mul_sum, mul_comm]
  have s4 : ∑ i, horizInner S x (b i) w * conformalP2 S p x v (b i) = conformalP2 S p x v w := by
    have ht (i) : horizInner S x (b i) w * conformalP2 S p x v (b i) =
        ⟪horizProj S x w, b i⟫ * ⟪conformalPOp S p x v, b i⟫ := by
      rw [horizInner_comm, ← inner_horizProj_left, ← inner_conformalPOp_left, mul_comm]
    simp_rw [ht, sum_inner_mul_inner_left, inner_conformalPOp_left,
      conformalP2_horizProj_right hcos hp hξp]
  have s5 : ∑ i, conformalQ2 S p x v w * phiForm S x (b i) (b i) = 0 := by
    simp only [phiForm_self, mul_zero, Finset.sum_const_zero]
  have s6 : ∑ i, conformalQ2 S p x (b i) w * phiForm S x v (b i) = -conformalP2 S p x v w := by
    have ht (i) : conformalQ2 S p x (b i) w * phiForm S x v (b i) =
        -(⟪S.φ x v, b i⟫ * ⟪conformalQOp S p x w, b i⟫) := by
      rw [eq_neg_of_add_eq_zero_right (conformalQ2_skew_of_two_le hcos hdim hm hp hξp hR0 w (b i)),
        phiForm_apply, ← inner_conformalQOp_left]; ring
    simp_rw [ht, Finset.sum_neg_distrib, sum_inner_mul_inner_left, inner_conformalQOp_left,
      ← conformalP2_eq_conformalQ2_phi hcos hp hξp, conformalP2_symm S hp]
  have s7 : ∑ i, phiForm S x v w * conformalQ2 S p x (b i) (b i) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 := conformalQ2_skew_of_two_le hcos hdim hm hp hξp hR0 (b i) (b i)
    have hq : conformalQ2 S p x (b i) (b i) = 0 := by linarith
    rw [hq, mul_zero]
  have s8 : ∑ i, phiForm S x (b i) w * conformalQ2 S p x v (b i) = -conformalP2 S p x v w := by
    have ht (i) : phiForm S x (b i) w * conformalQ2 S p x v (b i) =
        -(⟪S.φ x w, b i⟫ * ⟪conformalQOp S p x v, b i⟫) := by
      rw [phiForm_swap, phiForm_apply, ← inner_conformalQOp_left]; ring
    simp_rw [ht, Finset.sum_neg_distrib, sum_inner_mul_inner_left, inner_conformalQOp_left,
      ← conformalP2_eq_conformalQ2_phi hcos hp hξp]
  have s9 : ∑ i, conformalAlpha S p x (b i) v * phiForm S x w (b i) =
      2 * conformalP2 S p x v w - conformalLambda I p x * horizInner S x v w := by
    have ht (i) : conformalAlpha S p x (b i) v * phiForm S x w (b i) =
        2 * (⟪S.φ x w, b i⟫ * ⟪conformalQOp S p x v, b i⟫) -
          conformalLambda I p x * (⟪S.φ x w, b i⟫ * ⟪S.φ x v, b i⟫) := by
      have ha := conformalAlpha_eq_sub_conformalQ2 S p x (b i) v
      have hq := conformalQ2_skew_of_two_le hcos hdim hm hp hξp hR0 (b i) v
      rw [phiForm_swap S x (b i) v, phiForm_apply] at ha
      have hαi : conformalAlpha S p x (b i) v =
          2 * ⟪conformalQOp S p x v, b i⟫ - conformalLambda I p x * ⟪S.φ x v, b i⟫ := by
        rw [inner_conformalQOp_left]; linarith
      rw [hαi, phiForm_apply]; ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_inner_mul_inner_left,
      inner_conformalQOp_left, ← conformalP2_eq_conformalQ2_phi hcos hp hξp,
      S.inner_φ_φ', ← horizInner_apply]
  have s10 : ∑ i, phiForm S x (b i) v * conformalBeta S p x w (b i) =
      2 * conformalP2 S p x v w + conformalLambda I p x * horizInner S x v w := by
    have ht (i) : phiForm S x (b i) v * conformalBeta S p x w (b i) =
        -(⟪S.φ x v, b i⟫ * ⟪conformalBetaOp S p x w, b i⟫) := by
      rw [phiForm_swap, phiForm_apply, ← inner_conformalBetaOp_left]; ring
    simp_rw [ht, Finset.sum_neg_distrib, sum_inner_mul_inner_left, inner_conformalBetaOp_left,
      conformalBeta_eq_neg_two_conformalQ2_sub_conformalLambda hcos hdim hm hp hξp hR0,
      ← conformalP2_eq_conformalQ2_phi hcos hp hξp, phiForm_phi_right, conformalP2_symm S hp,
      horizInner_comm S x w v]
    ring
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]; ring

/-- **Scalar curvature under `R^D = 0` (`Equations (4.22)–(4.23)`, `eq-ct4`, `eq-a`)**:
`K = (4m + 4) * tr(p₂)` when `R^D = 0` and `2 ≤ m`. -/
theorem scalarCurvature_eq_of_curvatureTensor_eq_zero
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (leviCivitaConnection I M).scalarCurvature x =
      (4 * (m : ℝ) + 4) * ∑ i, conformalP2 S p x (b i) (b i) := by
  rw [scalarCurvature_eq_sum _ x b]
  simp_rw [ricciTensor_eq_of_curvatureTensor_eq_zero hcos hdim hm hp hξp hR0 b,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_horizInner_basis S hdim x b]
  ring

/-- **Identification of `p₂` (`Equation (4.24)`, `eq-L`)**:
`p₂ = -L` when `R^D = 0` and `2 ≤ m`. -/
theorem conformalP2_eq_neg_cosymplecticBochnerL
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0)
    (u v : TangentSpace I x) :
    conformalP2 S p x u v = -cosymplecticBochnerL S m x u v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hK := scalarCurvature_eq_of_curvatureTensor_eq_zero hcos hdim hm hp hξp hR0 b
  have hRic := ricciTensor_eq_of_curvatureTensor_eq_zero hcos hdim hm hp hξp hR0 b u v
  rw [cosymplecticBochnerL_def, cosymplecticBochnerScalarL_def, hK, hRic]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

/-- **Identification of `q₂` (`Equation (4.25)`, `eq-M`)**:
`q₂ = -M` when `R^D = 0` and `2 ≤ m`. -/
theorem conformalQ2_eq_neg_cosymplecticBochnerM
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0)
    (u v : TangentSpace I x) :
    conformalQ2 S p x u v = -cosymplecticBochnerM S m x u v := by
  rw [conformalQ2_eq_neg_conformalP2_phi hcos hp hξp,
    conformalP2_eq_neg_cosymplecticBochnerL hcos hdim hm hp hξp hR0, cosymplecticBochnerM_apply]

/-- **Repaired gradient-norm scalar (`line 698`)**:
`λ = L / (m + 2)` when `R^D = 0` and `2 ≤ m` (correcting `m - 2` in `main.tex`). -/
theorem conformalLambda_eq_cosymplecticBochnerScalarL_div
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0) :
    conformalLambda I p x = cosymplecticBochnerScalarL I M m x / ((m : ℝ) + 2) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hBB := trace_conformalP2_add_conformalLambda_eq_zero hcos hdim hm hp hξp hR0 b
  have htrL : ∑ i, conformalP2 S p x (b i) (b i) = -cosymplecticBochnerScalarL I M m x := by
    simp_rw [conformalP2_eq_neg_cosymplecticBochnerL hcos hdim hm hp hξp hR0,
      Finset.sum_neg_distrib, trace_cosymplecticBochnerL S hdim x b]
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  rw [htrL] at hBB
  field_simp; linarith

/-- **Repaired `α` formula (`eq-LL`, line 702)**:
`α(u, v) = 2 * M(u, v) + (L / (m + 2)) * φ(u, v)` when `R^D = 0` and `2 ≤ m`. -/
theorem conformalAlpha_eq_of_curvatureTensor_eq_zero
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0)
    (u v : TangentSpace I x) :
    conformalAlpha S p x u v =
      2 * cosymplecticBochnerM S m x u v +
        (cosymplecticBochnerScalarL I M m x / ((m : ℝ) + 2)) * phiForm S x u v := by
  rw [conformalAlpha_eq_sub_conformalQ2,
    conformalQ2_eq_neg_cosymplecticBochnerM hcos hdim hm hp hξp hR0 u v,
    conformalQ2_eq_neg_cosymplecticBochnerM hcos hdim hm hp hξp hR0 v u,
    cosymplecticBochnerM_skew hcos m x v u,
    conformalLambda_eq_cosymplecticBochnerScalarL_div hcos hdim hm hp hξp hR0]
  ring

/-- **Repaired `β` formula (`eq-LLL`, line 705)**:
`β(u, v) = 2 * M(u, v) - (L / (m + 2)) * φ(u, v)` when `R^D = 0` and `2 ≤ m`. -/
theorem conformalBeta_eq_of_curvatureTensor_eq_zero
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0)
    (u v : TangentSpace I x) :
    conformalBeta S p x u v =
      2 * cosymplecticBochnerM S m x u v -
        (cosymplecticBochnerScalarL I M m x / ((m : ℝ) + 2)) * phiForm S x u v := by
  rw [conformalBeta_eq_neg_two_conformalQ2_sub_conformalLambda hcos hdim hm hp hξp hR0,
    conformalQ2_eq_neg_cosymplecticBochnerM hcos hdim hm hp hξp hR0,
    conformalLambda_eq_cosymplecticBochnerScalarL_div hcos hdim hm hp hξp hR0]
  ring

/-- Pointwise vanishing of `cosymplecticBochnerTensor` at `x` under `R^D(x) = 0` and `2 ≤ m`. -/
theorem cosymplecticBochnerTensor_eq_zero_of_curvatureTensor_eq_zero
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {x : M}
    (hR0 : let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
      (cosymplecticConformalConnection S p).curvatureTensor x = 0)
    (u v w : TangentSpace I x) :
    cosymplecticBochnerTensor S m x u v w = 0 := by
  refine ext_inner_right ℝ fun z ↦ ?_
  have hφ_in (a b : TangentSpace I x) : ⟪S.φ x a, b⟫ = phiForm S x a b :=
    (phiForm_apply S x a b).symm
  rw [inner_zero_left, cosymplecticBochnerTensor_def]
  simp only [two_smul, inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_horizProj_left, inner_cosymplecticBochnerLOp_left, inner_cosymplecticBochnerMOp_left,
    hφ_in]
  rw [← riemannCurvatureTensor_apply,
    riemannCurvatureTensor_eq_of_curvatureTensor_eq_zero hcos hp hξp hR0]
  simp only [conformalP2_eq_neg_cosymplecticBochnerL hcos hdim hm hp hξp hR0,
    conformalQ2_eq_neg_cosymplecticBochnerM hcos hdim hm hp hξp hR0,
    conformalAlpha_eq_of_curvatureTensor_eq_zero hcos hdim hm hp hξp hR0,
    conformalBeta_eq_of_curvatureTensor_eq_zero hcos hdim hm hp hξp hR0]
  ring

/-- **Sharp `Theorem 4.1` (`2 ≤ m`, `5 ≤ dim M`)**: on a `(2m + 1)`-dimensional cosymplectic
manifold with `2 ≤ m`, if a cosymplectic conformal connection has vanishing curvature tensor
everywhere, then Eum's cosymplectic Bochner curvature tensor vanishes identically. -/
theorem theorem_4_1_of_two_le
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 ≤ m)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : IsCosymplecticConformalConnection S cov)
    (hR0 : ∀ x : M, cov.curvatureTensor x = 0) :
    ∀ x : M, cosymplecticBochnerTensor S m x = 0 := by
  obtain ⟨p, hp, hηp, hcov_eq⟩ := isCosymplecticConformalConnection_iff.mp hcov
  have hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0 := fun y ↦ by
    rw [← inner_mgradient_right, S.inner_ξ_left, hηp y]
  let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S hp
  have hR0' : ∀ x : M, (cosymplecticConformalConnection S p).curvatureTensor x = 0 := fun x ↦ by
    rw [← CovariantDerivative.curvatureTensor_congr (cov := cov)
      (cov' := cosymplecticConformalConnection S p) (fun _ _ y ↦ by rw [hcov_eq]) x, hR0 x]
  intro x
  funext u v w
  exact cosymplecticBochnerTensor_eq_zero_of_curvatureTensor_eq_zero hcos hdim hm hp hξp (hR0' x)
    u v w

/-- **`Theorem 4.1` (`main.tex`, lines 714–718)**: on a `(2m + 1)`-dimensional cosymplectic
manifold with `2 < m`, if `M` admits a flat cosymplectic conformal connection, then the
cosymplectic Bochner curvature tensor vanishes identically. -/
theorem theorem_4_1
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (hm : 2 < m)
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : IsCosymplecticConformalConnection S cov)
    (hR0 : ∀ x : M, cov.curvatureTensor x = 0) :
    ∀ x : M, cosymplecticBochnerTensor S m x = 0 :=
  theorem_4_1_of_two_le hcos hdim hm.le hcov hR0

end ZeroCurvatureReductions

section Witness

private theorem curvatureTensor_cosymplecticConformalConnection_of_flat_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M} (hcos : S.IsCosymplectic)
    (hflat : ∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0)
    (c : ℝ) :
    let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S
      (contMDiff_const (c := c))
    ∀ x : M, (cosymplecticConformalConnection S (fun _ ↦ c)).curvatureTensor x = 0 := by
  intro _ x
  let p : M → ℝ := fun _ ↦ c
  have hp : ContMDiff I 𝓘(ℝ) ∞ p := contMDiff_const
  have hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0 := fun y ↦ by simp [p, mvfderiv_const]
  have hmgrad : mgradient I p = 0 := mgradient_const c
  have hq : cosymplecticGradQ S p = 0 := funext fun y ↦ by
    rw [cosymplecticGradQ_apply, hmgrad]; simp
  ext u v w
  have hcurv := curvatureTensor_cosymplecticConformalConnection hcos hp hξp x u v w
  dsimp only at hcurv
  have hP2 (a b) : conformalP2 S p x a b = 0 := by
    rw [conformalP2_def, hessian_def, conformalLambda_apply, hq, hmgrad,
      (leviCivitaConnection I M).zero]
    simp
  have hQ2 (a b) : conformalQ2 S p x a b = 0 := by
    rw [conformalQ2_def, conformalLambda_apply, hq, hmgrad,
      (leviCivitaConnection I M).zero]
    simp
  have hPOp (a) : conformalPOp S p x a = 0 := by
    rw [conformalPOp_def, conformalLambda_apply, hmgrad, hq,
      (leviCivitaConnection I M).zero]
    simp
  have hQOp (a) : conformalQOp S p x a = 0 := by
    rw [conformalQOp_def, conformalLambda_apply, hq, hmgrad,
      (leviCivitaConnection I M).zero]
    simp
  have hα : conformalAlpha S p x u v = 0 := by
    rw [conformalAlpha_apply, hq, (leviCivitaConnection I M).zero]
    simp
  have hβOp : conformalBetaOp S p x w = 0 := by
    rw [conformalBetaOp_apply, hmgrad, hq]
    simp
  rw [hcurv, hflat x, hP2, hP2, hPOp, hPOp, hQ2, hQ2, hQOp, hQOp, hα, hβOp]
  simp

/-- Non-vacuity witness for `theorem_4_1` on `standardCosymplecticOdd 3` (`m = 3 > 2`,
`dim = 7`, `p = 0`): all hypotheses of `theorem_4_1` are jointly satisfied and the cosymplectic
Bochner curvature tensor vanishes identically. -/
theorem theorem_4_1_witness_7d :
    let E7 := EuclideanSpace ℝ (Fin 7)
    let S := standardCosymplecticOdd 3
    let p : E7 → ℝ := fun _ ↦ 0
    let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S
      (contMDiff_const (c := (0 : ℝ)))
    let cov := cosymplecticConformalConnection S p
    2 < (3 : ℕ) ∧
      Module.finrank ℝ E7 = 2 * 3 + 1 ∧
      S.IsCosymplectic ∧
      IsCosymplecticConformalConnection S cov ∧
      (∀ x : E7, cov.curvatureTensor x = 0) ∧
      (∀ x : E7, cosymplecticBochnerTensor S 3 x = 0) := by
  intro E7 S p _ cov
  have hp : ContMDiff (𝓡 (2 * 3 + 1)) 𝓘(ℝ) ∞ p := contMDiff_const
  have hcos : S.IsCosymplectic := isCosymplectic_standardCosymplecticOdd 3
  have hdim : Module.finrank ℝ E7 = 2 * 3 + 1 := by simp [E7]
  have hξp : ∀ y : E7, mvfderiv (𝓡 (2 * 3 + 1)) p y (S.ξ y) = 0 := fun y ↦ by
    simp [p, mvfderiv_const]
  have hsat := cosymplecticConformalConnection_satisfiesContactConformalConditions hcos hp hξp
  have hR0 : ∀ x : E7, cov.curvatureTensor x = 0 :=
    curvatureTensor_cosymplecticConformalConnection_of_flat_const hcos
      (fun x ↦ curvatureTensor_leviCivitaConnection_model_space x) 0
  exact ⟨by decide, hdim, hcos, hsat.2, hR0,
    theorem_4_1 hcos hdim (by decide) hsat.2 hR0⟩

end Witness

end Papers.arxiv_2105_09231

end

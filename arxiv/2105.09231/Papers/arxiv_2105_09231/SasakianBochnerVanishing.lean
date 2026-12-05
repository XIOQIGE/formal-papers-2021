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

public import Papers.arxiv_2105_09231.SasakianBochner

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Vanishing of the Contact Bochner Curvature Tensor (`Theorem 1.6`)

Formalization of **Theorem 1.6** (`lines 250–273`) of `arXiv:2105.09231v1` (*On Cosymplectic
Conformal Connections* by Punam Gupta), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- `theorem_1_6` and `theorem_1_6_of_conditions` in Yano's `IsAlphaSasakian (fun _ ↦ -1)`
  convention, plus Blair-convention wrappers `theorem_1_6_blair` and
  `theorem_1_6_blair_of_conditions`, showing that on a `(2 * m + 1)`-dimensional Sasakian manifold
  with `4 ≤ dim M` (`2 ≤ m`), a flat contact conformal connection forces `contactBochnerTensor = 0`;
- an independent vanishing check `contactBochnerTensor_stdSphereSasakianStructure_eq_zero` on
  `S^{2m+1}` (whose positive scalar curvature precludes `R^D = 0`; see `SasakianCurvedModel.lean`
  for the genuinely curved `5`-dimensional Heisenberg joint witnesses for `Theorem 1.6`).
-/

public section

open Bundle CovariantDerivative Metric Riemannian.Tensor TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2105_09231

section PrivateHorizUtils

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] in
private theorem inner_horizProj_left (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) : ⟪horizProj S x u, v⟫ = horizInner S x u v := by
  rw [horizProj_apply, horizInner_apply, inner_sub_left, real_inner_smul_left, S.inner_ξ_left]

private theorem eta_mgradient_eq_zero (S : AlmostContactMetricStructure I M)
    {p : M → ℝ} (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0) (x : M) :
    S.η x (mgradient I p x) = 0 := by rw [← S.inner_ξ_left, inner_mgradient_right, hξp x]

end PrivateHorizUtils

/-! ### Theorem 1.6: Vanishing of the Contact Bochner Curvature Tensor -/

section HorizBasisHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem inner_horizProj_comm (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) : ⟪u, horizProj S x v⟫ = ⟪horizProj S x u, v⟫ := by
  simp [horizProj_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, S.inner_ξ_left, S.inner_ξ_right]; ring

private theorem sum_eta_sq_eq_one (S : AlmostContactMetricStructure I M) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i : ι, S.η x (b i) * S.η x (b i) = 1 := by
  have hsum := b.sum_inner_mul_inner (S.ξ x) (S.ξ x)
  simp only [S.inner_ξ_left, S.inner_ξ_right] at hsum; rwa [S.η_ξ] at hsum

private theorem sum_horizProj_smul (S : AlmostContactMetricStructure I M) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (a : TangentSpace I x) :
    ∑ i, ⟪a, horizProj S x (b i)⟫ • horizProj S x (b i) = horizProj S x a := by
  have hs1 : ∑ i, ⟪horizProj S x a, b i⟫ • b i = horizProj S x a := by
    simpa only [real_inner_comm (horizProj S x a)] using b.sum_repr' (horizProj S x a)
  have h0 : ∑ i, ⟪horizProj S x a, b i⟫ * S.η x (b i) = 0 := by
    simp_rw [← S.inner_ξ_right, b.sum_inner_mul_inner, S.inner_ξ_right, horizProj_apply,
      map_sub, map_smul, S.η_ξ, smul_eq_mul, mul_one, sub_self]
  simp_rw [inner_horizProj_comm S x a,
    show ∀ i, horizProj S x (b i) = b i - S.η x (b i) • S.ξ x from fun i ↦ horizProj_apply S x _,
    smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul, h0, zero_smul, sub_zero, hs1]

private theorem sum_mul_bilin {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    [Fintype ι] (F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (c : ι → ℝ) (g : ι → V) (y z : V)
    (h : ∑ i, c i • g i = y) : ∑ i, c i * F (g i) z = F y z := by
  rw [← h]; simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

private theorem sum_inner_mul_bilin_horiz (S : AlmostContactMetricStructure I M) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (F : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) (a c : TangentSpace I x) :
    ∑ i, ⟪a, horizProj S x (b i)⟫ * F (horizProj S x (b i)) c = F (horizProj S x a) c :=
  sum_mul_bilin F _ _ _ _ (sum_horizProj_smul S x b a)

private theorem sum_inner_mul_bilin_horiz_right (S : AlmostContactMetricStructure I M) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (F : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) (a c : TangentSpace I x) :
    ∑ i, ⟪a, horizProj S x (b i)⟫ * F c (horizProj S x (b i)) = F c (horizProj S x a) :=
  sum_inner_mul_bilin_horiz S x b F.flip a c

private theorem sum_inner_mul_bilin_horiz_phi (S : AlmostContactMetricStructure I M) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (F : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) (a c : TangentSpace I x) :
    ∑ i, ⟪a, horizProj S x (b i)⟫ * F (S.φ x (b i)) c = F (S.φ x a) c := by
  refine sum_mul_bilin F _ _ _ _ ?_
  simp_rw [inner_horizProj_comm S x a, ← map_smul, ← map_sum]
  rw [show ∑ i, ⟪horizProj S x a, b i⟫ • b i = horizProj S x a by
      simpa only [real_inner_comm (horizProj S x a)] using b.sum_repr' (horizProj S x a),
    horizProj_apply, map_sub, map_smul, S.φ_ξ, smul_zero, sub_zero]

private theorem sum_inner_mul_bilin_horiz_phi_right (S : AlmostContactMetricStructure I M)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (F : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) (a c : TangentSpace I x) :
    ∑ i, ⟪a, horizProj S x (b i)⟫ * F c (S.φ x (b i)) = F c (S.φ x a) :=
  sum_inner_mul_bilin_horiz_phi S x b F.flip a c

private theorem sum_bilin_phi_diag_eq_horiz (S : AlmostContactMetricStructure I M) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (F : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) :
    ∑ i, F (S.φ x (b i)) (S.φ x (b i)) =
      ∑ i, F (horizProj S x (b i)) (horizProj S x (b i)) := by
  have hexp : ∀ g : ι → TangentSpace I x, ∑ i, F (g i) (g i) =
      ∑ j, ∑ k, (∑ i, ⟪b j, g i⟫ * ⟪b k, g i⟫) * F (b j) (b k) := fun g ↦ by
    have hg : ∀ i, F (g i) (g i) = ∑ j, ∑ k, ⟪b j, g i⟫ * ⟪b k, g i⟫ * F (b j) (b k) := fun i ↦ by
      conv_lhs => rw [show g i = ∑ j, ⟪b j, g i⟫ • b j by
        simpa only [real_inner_comm] using (b.sum_repr' (g i)).symm]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hg, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [hexp (fun i ↦ S.φ x (b i)), hexp (fun i ↦ horizProj S x (b i))]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : ∑ i, ⟪b j, S.φ x (b i)⟫ * ⟪b k, S.φ x (b i)⟫ = horizInner S x (b j) (b k) := by
    simp_rw [show ∀ i, ⟪b j, S.φ x (b i)⟫ * ⟪b k, S.φ x (b i)⟫ =
        ⟪S.φ x (b j), b i⟫ * ⟪b i, S.φ x (b k)⟫ from fun i ↦ by
      rw [S.inner_φ_right, S.inner_φ_right, real_inner_comm (S.φ x (b k)) (b i), neg_mul_neg],
      b.sum_inner_mul_inner, S.inner_φ_φ', horizInner_apply]
  have h2 : ∑ i, ⟪b j, horizProj S x (b i)⟫ * ⟪b k, horizProj S x (b i)⟫ =
      horizInner S x (b j) (b k) := by
    simp_rw [show ∀ i, ⟪b j, horizProj S x (b i)⟫ * ⟪b k, horizProj S x (b i)⟫ =
        ⟪horizProj S x (b j), b i⟫ * ⟪b i, horizProj S x (b k)⟫ from fun i ↦ by
      rw [inner_horizProj_comm S x (b j), inner_horizProj_comm S x (b k),
        real_inner_comm (horizProj S x (b k)) (b i)],
      b.sum_inner_mul_inner, inner_horizProj_comm S x (horizProj S x (b j)),
      show horizProj S x (horizProj S x (b j)) = horizProj S x (b j) by
        rw [horizProj_apply, horizProj_apply, map_sub, map_smul, S.η_ξ, smul_eq_mul, mul_one,
          sub_self, zero_smul, sub_zero], inner_horizProj_left]
  rw [h1, h2]

private theorem sum_one_sub_eta_sq (S : AlmostContactMetricStructure I M) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, (1 - S.η x (b i) * S.η x (b i)) = 2 * (m : ℝ) := by
  have hcard : (Fintype.card ι : ℝ) = 2 * (m : ℝ) + 1 := by
    exact_mod_cast (Module.finrank_eq_card_basis b.toBasis).symm.trans hdim
  simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hcard, sum_eta_sq_eq_one S x b]; ring

private theorem sum_phi_horiz_phi (S : AlmostContactMetricStructure I M) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, phiForm S x (horizProj S x (b i)) (S.φ x (b i)) = 2 * (m : ℝ) := by
  simp_rw [phiForm_apply, horizProj_apply, map_sub, map_smul, S.φ_ξ, smul_zero, sub_zero,
    S.inner_φ_φ', b.inner_eq_one]; exact sum_one_sub_eta_sq S hdim x b

private theorem sum_horiz_inner_self (S : AlmostContactMetricStructure I M) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ⟪horizProj S x (b i), horizProj S x (b i)⟫ = 2 * (m : ℝ) := by
  simp_rw [show ∀ i, ⟪horizProj S x (b i), horizProj S x (b i)⟫ =
      1 - S.η x (b i) * S.η x (b i) from fun i ↦ by
    simp only [horizProj_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, S.inner_ξ_left, S.inner_ξ_right, map_smul,
      smul_eq_mul, S.η_ξ, b.inner_eq_one]; ring]
  exact sum_one_sub_eta_sq S hdim x b

private theorem exists_orthonormal_phi_pair [FiniteDimensional ℝ E]
    {S : AlmostContactMetricStructure I M} {m : ℕ} (hm : 2 ≤ m)
    (hdim : Module.finrank ℝ E = 2 * m + 1) (x : M) :
    ∃ e₀ e₂ : TangentSpace I x, S.η x e₀ = 0 ∧ S.η x e₂ = 0 ∧ ⟪e₀, e₀⟫ = 1 ∧ ⟪e₂, e₂⟫ = 1 ∧
      ⟪e₀, e₂⟫ = 0 ∧ ⟪S.φ x e₀, e₂⟫ = 0 := by
  classical
  have pickUnit : ∀ W : Submodule ℝ (TangentSpace I x), 0 < Module.finrank ℝ W →
      ∃ v ∈ W, ⟪v, v⟫ = 1 := fun W hW ↦ by
    have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℝ) hW
    obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : W)
    refine ⟨‖v‖⁻¹ • v, W.smul_mem _ hv, ?_⟩
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h ↦ hv0 (Subtype.ext h)), one_pow]
  have hker : Module.finrank ℝ (LinearMap.ker (S.η x)) = 2 * m := by
    have h := LinearMap.finrank_range_add_finrank_ker (S.η x)
    have hr : LinearMap.range (S.η x) = ⊤ := eq_top_iff.mpr fun c _ ↦ ⟨c • S.ξ x, by simp⟩
    rw [hr, finrank_top, Module.finrank_self, show Module.finrank ℝ (TangentSpace I x) =
      2 * m + 1 from hdim] at h; omega
  obtain ⟨e₀, he₀, he₀_sq⟩ := pickUnit (LinearMap.ker (S.η x)) (by omega)
  let K : Submodule ℝ (TangentSpace I x) :=
    Submodule.span ℝ (({e₀, S.φ x e₀, S.ξ x} : Finset (TangentSpace I x)) : Set _)
  have hK_le : Module.finrank ℝ K ≤ 3 := (finrank_span_le_card _).trans (by
    simpa [Fintype.card_coe] using (Finset.card_insert_le e₀ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
  have hW_pos : 0 < Module.finrank ℝ Kᗮ := by
    have hsum := K.finrank_add_finrank_orthogonal
    rw [show Module.finrank ℝ (TangentSpace I x) = 2 * m + 1 from hdim] at hsum; omega
  obtain ⟨e₂, he₂, he₂_sq⟩ := pickUnit Kᗮ hW_pos
  have hmem : ∀ z ∈ ({e₀, S.φ x e₀, S.ξ x} : Set (TangentSpace I x)), ⟪z, e₂⟫ = 0 := fun z hz ↦
    he₂ z (Submodule.subset_span (by simpa using hz))
  exact ⟨e₀, e₂, LinearMap.mem_ker.mp he₀,
    by rw [← S.inner_ξ_left]; exact hmem (S.ξ x) (by simp), he₀_sq, he₂_sq,
    hmem e₀ (by simp), hmem (S.φ x e₀) (by simp)⟩

end HorizBasisHelpers

section Theorem16

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem theorem_1_6_pointwise
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    {m : ℕ} (hm : 2 ≤ m) (hdim : Module.finrank ℝ E = 2 * m + 1)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (hcurv : let _ := contMDiffCovariantDerivative_contactConformalConnection S hp
      (contactConformalConnection S p).curvatureTensor = 0)
    (x : M) (u v w z : TangentSpace I x)
    (hu : S.η x u = 0) (hv : S.η x v = 0) (hw : S.η x w = 0) (hz : S.η x z = 0) :
    contactBochnerCov S m x u v w z = 0 := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let _ := contMDiffCovariantDerivative_contactConformalConnection S hp
  have hKeq : ∀ a b c d : TangentSpace I x, S.η x a = 0 → S.η x b = 0 → S.η x c = 0 →
      S.η x d = 0 → (leviCivitaConnection I M).riemannCurvatureTensor x a b c d =
        (conformalP2 S p x b c * ⟪a, d⟫ - conformalP2 S p x a c * ⟪b, d⟫ +
          ⟪b, c⟫ * conformalP2 S p x a d - ⟪a, c⟫ * conformalP2 S p x b d) +
        (conformalQ2 S p x b c * phiForm S x a d - conformalQ2 S p x a c * phiForm S x b d +
          phiForm S x b c * conformalQ2 S p x a d - phiForm S x a c * conformalQ2 S p x b d) +
        conformalAlpha S p x a b * phiForm S x c d + phiForm S x a b * conformalBeta S p x c d -
        (phiForm S x b c * phiForm S x a d - phiForm S x a c * phiForm S x b d -
          2 * (phiForm S x a b * phiForm S x c d)) := fun a b c d ha hb hc hd ↦ by
    have hR0 := congrArg (fun R ↦ ⟪R x a b c, d⟫) hcurv
    simp only [Pi.zero_apply, LinearMap.zero_apply, inner_zero_left] at hR0
    rw [curvatureTensor_contactConformalConnection_horiz hsas hp hξp x a b c ha hb hc] at hR0
    have hP2d : ∀ e, ⟪horizProj S x (conformalPOp S p x e), d⟫ = conformalP2 S p x e d := fun e ↦ by
      rw [inner_horizProj_left, horizInner_apply, hd, mul_zero, sub_zero, conformalPOp_def,
        conformalP2_def, hessian_def, horizProj_apply, horizInner_apply, hd, mul_zero, sub_zero,
        conformalLambda_apply, inner_add_left, inner_add_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
        real_inner_smul_left, S.inner_ξ_left, hd, mul_zero, sub_zero]
    have hQ2d : ∀ e, ⟪horizProj S x (conformalQOp S p x e), d⟫ = conformalQ2 S p x e d := fun e ↦ by
      rw [inner_horizProj_left, horizInner_apply, hd, mul_zero, sub_zero, conformalQOp_def,
        conformalQ2_def, conformalLambda_apply, phiForm_apply, inner_add_left, inner_sub_left,
        inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]
      ring
    have hBetad : ⟪conformalBetaOp S p x c, d⟫ = conformalBeta S p x c d := by
      rw [conformalBetaOp_apply, conformalBeta_apply, two_smul, inner_add_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left]; ring
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, two_smul, hP2d a, hP2d b,
      hQ2d a, hQ2d b, hBetad, ← riemannCurvatureTensor_apply, ← phiForm_apply] at hR0
    linarith [hR0]
  let P2 := LinearMap.mk₂ ℝ (conformalP2 S p x)
    (fun _ _ _ ↦ by
      simp only [conformalP2_def, horizInner_apply, hessian_def, map_add, inner_add_left,
        inner_add_right]; ring)
    (fun _ _ _ ↦ by
      simp only [conformalP2_def, horizInner_apply, hessian_def, map_smul,
        real_inner_smul_left, real_inner_smul_right, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by
      simp only [conformalP2_def, horizInner_apply, hessian_def, map_add,
        inner_add_right]; ring)
    (fun _ _ _ ↦ by
      simp only [conformalP2_def, horizInner_apply, hessian_def, map_smul,
        real_inner_smul_right, smul_eq_mul]; ring)
  let Q2 := LinearMap.mk₂ ℝ (conformalQ2 S p x)
    (fun _ _ _ ↦ by
      simp only [conformalQ2_def, phiForm_apply, map_add, inner_add_left, inner_add_right]; ring)
    (fun _ _ _ ↦ by
      simp only [conformalQ2_def, phiForm_apply, map_smul,
        real_inner_smul_left, real_inner_smul_right, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by
      simp only [conformalQ2_def, phiForm_apply, inner_add_right]; ring)
    (fun _ _ _ ↦ by
      simp only [conformalQ2_def, phiForm_apply, real_inner_smul_right, smul_eq_mul]; ring)
  let AB := LinearMap.mk₂ ℝ (fun a b ↦ conformalAlpha S p x a b - conformalBeta S p x a b)
    (fun _ _ _ ↦ by
      simp only [conformalAlpha_apply, conformalBeta_apply, map_add, inner_add_left,
        inner_add_right]; ring)
    (fun _ _ _ ↦ by
      simp only [conformalAlpha_apply, conformalBeta_apply, map_smul,
        real_inner_smul_left, real_inner_smul_right, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by
      simp only [conformalAlpha_apply, conformalBeta_apply, map_add, inner_add_left,
        inner_add_right]; ring)
    (fun _ _ _ ↦ by
      simp only [conformalAlpha_apply, conformalBeta_apply, map_smul, real_inner_smul_left,
        real_inner_smul_right, smul_eq_mul]; ring)
  have hP2_def : ∀ a b, P2 a b = conformalP2 S p x a b := fun _ _ ↦ rfl
  have hQ2_def : ∀ a b, Q2 a b = conformalQ2 S p x a b := fun _ _ ↦ rfl
  have hAB_def : ∀ a b, AB a b = conformalAlpha S p x a b - conformalBeta S p x a b := fun _ _ ↦ rfl
  let bas := stdOrthonormalBasis ℝ (TangentSpace I x)
  let hi := fun i ↦ horizProj S x (bas i); let fi := fun i ↦ S.φ x (bas i)
  have hηh : ∀ i, S.η x (hi i) = 0 := fun i ↦ by simp [hi, horizProj_apply, S.η_ξ]
  have hηf : ∀ i, S.η x (fi i) = 0 := fun i ↦ by simp [fi, S.η_φ]
  have hphi_skew : ∀ a b, phiForm S x a b = -phiForm S x b a := fun a b ↦ by
    rw [phiForm_apply, phiForm_apply, S.inner_φ_left, real_inner_comm]
  have hP2_symm := sasakian_neg_one_conformalP2_symm S hp x
  have hswap : ∀ a b c d : TangentSpace I x, S.η x a = 0 → S.η x b = 0 → S.η x c = 0 →
      S.η x d = 0 → phiForm S x a d * (conformalQ2 S p x b c + conformalQ2 S p x c b) -
        phiForm S x b d * (conformalQ2 S p x a c + conformalQ2 S p x c a) +
        phiForm S x b c * (conformalQ2 S p x a d + conformalQ2 S p x d a) -
        phiForm S x a c * (conformalQ2 S p x b d + conformalQ2 S p x d b) +
        (conformalAlpha S p x a b - conformalBeta S p x a b) * phiForm S x c d -
        (conformalAlpha S p x c d - conformalBeta S p x c d) * phiForm S x a b = 0 :=
    fun a b c d ha hb hc hd ↦ by
      have hK := hmc.riemannCurvatureTensor_swap_pairs _ ht x a b c d
      rw [hKeq a b c d ha hb hc hd, hKeq c d a b hc hd ha hb, hP2_symm c a, hP2_symm c b,
        hP2_symm d a, hP2_symm d b, real_inner_comm a c, real_inner_comm a d, real_inner_comm b c,
        real_inner_comm b d, hphi_skew d a, hphi_skew c b, hphi_skew c a, hphi_skew d b] at hK
      linarith [hK]
  have hQ_trace0 : ∑ i, (Q2 (hi i) (fi i) + Q2 (fi i) (hi i)) = 0 := by
    have ht1 : ∀ i, Q2 (hi i) (fi i) = P2 (hi i) (hi i) := fun i ↦ by
      rw [hQ2_def, sasakian_neg_one_conformalQ2_eq_neg_conformalP2 S hξp hsas hp, S.η_φ, mul_zero,
        sub_zero, show S.φ x (fi i) = -hi i by
          simp only [fi, hi, S.φ_apply_φ, horizProj_apply]; abel,
        ← hP2_def, map_neg, neg_neg]
    have ht2 : ∀ i, Q2 (fi i) (hi i) = -P2 (fi i) (fi i) := fun i ↦ by
      rw [hQ2_def, sasakian_neg_one_conformalQ2_eq_neg_conformalP2 S hξp hsas hp, hηh i, mul_zero,
        sub_zero, show S.φ x (hi i) = fi i by simp [hi, fi, horizProj_apply], hP2_def]
    simp_rw [Finset.sum_add_distrib, ht1, ht2, Finset.sum_neg_distrib]
    rw [sum_bilin_phi_diag_eq_horiz S x bas P2, add_neg_cancel]
  have hphi_fi : ∀ e, S.η x e = 0 → ∀ i, phiForm S x e (fi i) = ⟪e, hi i⟫ := fun e he i ↦ by
    simp only [fi, hi, phiForm_apply, S.inner_φ_φ', horizProj_apply, inner_sub_right,
      real_inner_smul_right, S.inner_ξ_right, he, mul_zero, zero_mul, sub_zero]
  have hphi_hi : ∀ e i, phiForm S x (hi i) e = -⟪S.φ x e, hi i⟫ := fun e i ↦ by
    rw [phiForm_apply, S.inner_φ_left, real_inner_comm]
  have hQ_skew : ∀ a b : TangentSpace I x, S.η x a = 0 → S.η x b = 0 →
      conformalQ2 S p x a b + conformalQ2 S p x b a = 0 := fun a b ha hb ↦ by
    have h0 : ∑ i, (phiForm S x (hi i) (fi i) * (Q2 a b + Q2 b a) -
        phiForm S x a (fi i) * (Q2 (hi i) b + Q2 b (hi i)) +
        phiForm S x a b * (Q2 (hi i) (fi i) + Q2 (fi i) (hi i)) -
        phiForm S x (hi i) b * (Q2 a (fi i) + Q2 (fi i) a) +
        (AB (hi i) a * phiForm S x b (fi i) - AB b (fi i) * phiForm S x (hi i) a)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        simp only [hQ2_def, hAB_def]; linarith [hswap (hi i) a b (fi i) (hηh i) ha hb (hηf i)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hQ_trace0, mul_zero] at h0
    rw [sum_phi_horiz_phi S hdim x bas,
      show ∑ i, phiForm S x a (fi i) * (Q2 (hi i) b + Q2 b (hi i)) = Q2 a b + Q2 b a by
        simp_rw [hphi_fi a ha, mul_add]; dsimp only [hi]
        rw [Finset.sum_add_distrib, sum_inner_mul_bilin_horiz S x bas Q2 a b,
          sum_inner_mul_bilin_horiz_right S x bas Q2 a b, horizProj_apply, ha, zero_smul, sub_zero],
      show ∑ i, phiForm S x (hi i) b * (Q2 a (fi i) + Q2 (fi i) a) = Q2 a b + Q2 b a by
        simp_rw [hphi_hi b, mul_add, neg_mul]; dsimp only [hi, fi]
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib,
          sum_inner_mul_bilin_horiz_phi_right S x bas Q2 (S.φ x b) a,
          sum_inner_mul_bilin_horiz_phi S x bas Q2 (S.φ x b) a, S.φ_apply_φ, hb, zero_smul,
          add_zero, LinearMap.map_neg, map_neg, LinearMap.neg_apply]; ring,
      show ∑ i, AB (hi i) a * phiForm S x b (fi i) = AB b a by
        simp_rw [hphi_fi b hb, mul_comm (AB _ a)]; dsimp only [hi]
        rw [sum_inner_mul_bilin_horiz S x bas AB b a, horizProj_apply, hb, zero_smul, sub_zero],
      show ∑ i, AB b (fi i) * phiForm S x (hi i) a = AB b a by
        simp_rw [hphi_hi a, mul_neg, mul_comm (AB b _)]; dsimp only [hi, fi]
        rw [Finset.sum_neg_distrib, sum_inner_mul_bilin_horiz_phi_right S x bas AB (S.φ x a) b,
          S.φ_apply_φ, ha, zero_smul, add_zero, map_neg, neg_neg]] at h0
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    exact (mul_eq_zero.mp (show (2 * (m : ℝ) - 2) * (Q2 a b + Q2 b a) = 0 by
      linarith)).resolve_left (by linarith)
  let trH : ℝ := ∑ i, conformalP2 S p x (hi i) (hi i)
  let lam : ℝ := conformalLambda I p x; let mu : ℝ := (trH + 2 * lam) / m
  have hAl_eq : ∀ a b : TangentSpace I x, S.η x a = 0 → S.η x b = 0 →
      conformalAlpha S p x a b = -2 * conformalQ2 S p x a b + lam * phiForm S x a b :=
    fun a b ha hb ↦ by
      have hqba := eq_neg_of_add_eq_zero_right (hQ_skew a b ha hb)
      rw [conformalQ2_def, conformalQ2_def, hphi_skew b a] at hqba
      rw [conformalAlpha_apply, conformalQ2_def]; dsimp only [lam]; linarith
  have hBe_trace : ∑ i, conformalBeta S p x (hi i) (fi i) = 4 * lam := by
    have hηP := eta_mgradient_eq_zero S hξp x
    have hηq : S.η x (cosymplecticGradQ S p x) = 0 := by rw [cosymplecticGradQ_apply, S.η_φ]
    have hhi : ∀ v, S.η x v = 0 → ∀ i, ⟪v, hi i⟫ = ⟪v, bas i⟫ := fun v hv' i ↦ by
      rw [show hi i = horizProj S x (bas i) from rfl, horizProj_apply, inner_sub_right,
        real_inner_smul_right, S.inner_ξ_right, hv', mul_zero, sub_zero]
    have hnorm : ∀ w₀ : TangentSpace I x, ∑ i, ⟪w₀, bas i⟫ * ⟪w₀, bas i⟫ = ⟪w₀, w₀⟫ := fun w₀ ↦ by
      simp_rw [show ∀ i, ⟪w₀, bas i⟫ * ⟪w₀, bas i⟫ = ⟪w₀, bas i⟫ * ⟪bas i, w₀⟫ from
        fun i ↦ by rw [real_inner_comm (bas i)], bas.sum_inner_mul_inner]
    have hterm_be : ∀ i, conformalBeta S p x (hi i) (fi i) =
        2 * (⟪mgradient I p x, bas i⟫ * ⟪mgradient I p x, bas i⟫ +
          ⟪cosymplecticGradQ S p x, bas i⟫ * ⟪cosymplecticGradQ S p x, bas i⟫) := fun i ↦ by
      rw [conformalBeta_apply, hhi _ hηP i, hhi _ hηq i, show ⟪cosymplecticGradQ S p x, fi i⟫ =
        ⟪mgradient I p x, bas i⟫ by
          simp only [fi, cosymplecticGradQ_apply, S.inner_φ_φ', hηP, zero_mul, sub_zero],
        show ⟪mgradient I p x, fi i⟫ = -⟪cosymplecticGradQ S p x, bas i⟫ by
          rw [S.inner_φ_right, ← cosymplecticGradQ_apply]]
      ring
    simp_rw [hterm_be, ← Finset.mul_sum, Finset.sum_add_distrib, hnorm, cosymplecticGradQ_apply,
      S.inner_φ_φ', hηP, mul_zero, sub_zero, ← conformalLambda_apply I p x]
    change 2 * (lam + lam) = 4 * lam; ring
  have hAl_trace : ∑ i, conformalAlpha S p x (hi i) (fi i) = -2 * trH + 2 * (m : ℝ) * lam := by
    have hterm_al : ∀ i, conformalAlpha S p x (hi i) (fi i) =
        -2 * conformalP2 S p x (hi i) (hi i) + lam * phiForm S x (hi i) (fi i) := fun i ↦ by
      rw [hAl_eq (hi i) (fi i) (hηh i) (hηf i),
        sasakian_neg_one_conformalQ2_eq_neg_conformalP2 S hξp hsas hp, S.η_φ, mul_zero, sub_zero,
        show S.φ x (fi i) = -hi i by
          simp only [fi, hi, S.φ_apply_φ, horizProj_apply]; abel,
        ← hP2_def, map_neg, neg_neg, hP2_def]
    simp_rw [hterm_al, Finset.sum_add_distrib, ← Finset.mul_sum]; dsimp only [hi, fi]
    rw [sum_phi_horiz_phi S hdim x bas]; change -2 * trH + lam * (2 * ↑m) = _; ring
  have hBe_eq : ∀ a b : TangentSpace I x, S.η x a = 0 → S.η x b = 0 →
      conformalBeta S p x a b = -2 * conformalQ2 S p x a b + mu * phiForm S x a b :=
    fun a b ha hb ↦ by
      have hsum : ∑ i, ((conformalAlpha S p x a b - conformalBeta S p x a b) *
            phiForm S x (hi i) (fi i) - (conformalAlpha S p x (hi i) (fi i) -
            conformalBeta S p x (hi i) (fi i)) * phiForm S x a b) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hs := hswap a b (hi i) (fi i) ha hb (hηh i) (hηf i)
          rw [hQ_skew b (hi i) hb (hηh i), hQ_skew a (hi i) ha (hηh i),
            hQ_skew a (fi i) ha (hηf i), hQ_skew b (fi i) hb (hηf i)] at hs; linarith
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hAl_trace,
        hBe_trace] at hsum
      dsimp only [hi, fi] at hsum; rw [sum_phi_horiz_phi S hdim x bas] at hsum
      have hmu : (m : ℝ) * mu = trH + 2 * lam := mul_div_cancel₀ _ hm_pos.ne'
      exact mul_left_cancel₀ (by positivity : (2 * (m : ℝ)) ≠ 0) (by
        linear_combination -hsum + 2 * (m : ℝ) * hAl_eq a b ha hb - 2 * phiForm S x a b * hmu)
  have hlam_mu : lam + mu = 0 := by
    obtain ⟨e₀, e₂, he₀η, he₂η, he₀sq, he₂sq, he₀₂, hφ₀₂⟩ :=
      exists_orthonormal_phi_pair (S := S) hm hdim x
    have hcy := (leviCivitaConnection I M).riemannCurvatureTensor_cyclic_eq_zero ht x
      e₀ (S.φ x e₀) e₂ (S.φ x e₂)
    have hQs := fun a b ha hb ↦ eq_neg_of_add_eq_zero_right (hQ_skew a b ha hb)
    rw [hKeq e₀ (S.φ x e₀) e₂ (S.φ x e₂) he₀η (S.η_φ x e₀) he₂η (S.η_φ x e₂),
      hKeq (S.φ x e₀) e₂ e₀ (S.φ x e₂) (S.η_φ x e₀) he₂η he₀η (S.η_φ x e₂),
      hKeq e₂ e₀ (S.φ x e₀) (S.φ x e₂) he₂η he₀η (S.η_φ x e₀) (S.η_φ x e₂),
      hAl_eq e₀ (S.φ x e₀) he₀η (S.η_φ x e₀), hAl_eq (S.φ x e₀) e₂ (S.η_φ x e₀) he₂η,
      hAl_eq e₂ e₀ he₂η he₀η, hBe_eq e₂ (S.φ x e₂) he₂η (S.η_φ x e₂),
      hBe_eq e₀ (S.φ x e₂) he₀η (S.η_φ x e₂), hBe_eq (S.φ x e₀) (S.φ x e₂) (S.η_φ x e₀)
        (S.η_φ x e₂), hP2_symm (S.φ x e₀) e₂, hP2_symm e₂ e₀, hP2_symm e₀ (S.φ x e₀),
      real_inner_comm (S.φ x e₀) e₂, real_inner_comm e₂ e₀, real_inner_comm e₀ (S.φ x e₀),
      hphi_skew (S.φ x e₀) e₀, hphi_skew e₂ (S.φ x e₀), hphi_skew e₀ e₂,
      hQs e₂ (S.φ x e₀) he₂η (S.η_φ x e₀), hQs e₂ e₀ he₂η he₀η,
      hQs (S.φ x e₀) e₀ (S.η_φ x e₀) he₀η] at hcy
    have hunit : ∀ e, S.η x e = 0 → ⟪e, e⟫ = 1 → phiForm S x e (S.φ x e) = 1 :=
      fun e he hsq ↦ by rw [phiForm_apply, S.inner_φ_φ', he, zero_mul, sub_zero, hsq]
    have hred : (lam + mu) * (phiForm S x e₀ (S.φ x e₀) * phiForm S x e₂ (S.φ x e₂) +
        phiForm S x (S.φ x e₀) e₂ * phiForm S x e₀ (S.φ x e₂) +
        phiForm S x e₂ e₀ * phiForm S x (S.φ x e₀) (S.φ x e₂)) = 0 := by linear_combination hcy
    rw [hunit e₀ he₀η he₀sq, hunit e₂ he₂η he₂sq,
      show phiForm S x (S.φ x e₀) e₂ = 0 by rw [phiForm_apply, S.φ_apply_φ, he₀η]; simp [he₀₂],
      show phiForm S x e₂ e₀ = 0 by
        rw [phiForm_apply, S.inner_φ_left, real_inner_comm, hφ₀₂, neg_zero]] at hred
    linarith
  have hRic_horiz : ∀ a c : TangentSpace I x, S.η x a = 0 → S.η x c = 0 →
      (leviCivitaConnection I M).ricciTensor x a c =
        (2 * (m : ℝ) + 4) * conformalP2 S p x a c + (trH - 2) * ⟪a, c⟫ := fun a c ha hc ↦ by
    rw [(leviCivitaConnection I M).ricciTensor_eq_sum_riemannCurvatureTensor x bas a c]
    have hsplit : ∀ i, (leviCivitaConnection I M).riemannCurvatureTensor x (bas i) a c (bas i) =
        (leviCivitaConnection I M).riemannCurvatureTensor x (hi i) a c (hi i) +
          (S.η x (bas i) * S.η x (bas i)) * ⟪a, c⟫ := fun i ↦ by
      have h1 : (leviCivitaConnection I M).riemannCurvatureTensor x (S.ξ x) a c (hi i) = 0 := by
        rw [hmc.riemannCurvatureTensor_swap_pairs _ ht, riemannCurvatureTensor_apply,
          sasakian_neg_one_curvatureTensor_ξ hsas, hηh i, hc]; simp
      have h2 : (leviCivitaConnection I M).riemannCurvatureTensor x (hi i) a c (S.ξ x) = 0 := by
        rw [hmc.riemannCurvatureTensor_antisymm_last, riemannCurvatureTensor_apply,
          sasakian_neg_one_curvatureTensor_ξ hsas, ha, hηh i]; simp
      have h3 : (leviCivitaConnection I M).riemannCurvatureTensor x (S.ξ x) a c (S.ξ x) =
          ⟪a, c⟫ := by
        rw [(leviCivitaConnection I M).riemannCurvatureTensor_antisymm_first,
          hmc.riemannCurvatureTensor_antisymm_last, neg_neg, riemannCurvatureTensor_apply,
          sasakian_neg_one_curvatureTensor_ξ hsas, ha, S.η_ξ]; simp
      conv_lhs => rw [show bas i = hi i + S.η x (bas i) • S.ξ x by simp [hi, horizProj_apply]]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h1, h2, h3]; ring
    have hK_sum : ∑ i, (leviCivitaConnection I M).riemannCurvatureTensor x (hi i) a c (hi i) =
        (2 * (m : ℝ) + 4) * conformalP2 S p x a c + (trH - 3) * ⟪a, c⟫ := by
      have ht_eq : ∀ i, (leviCivitaConnection I M).riemannCurvatureTensor x (hi i) a c (hi i) =
          (P2 a c * ⟪hi i, hi i⟫ - P2 (hi i) c * ⟪a, hi i⟫ +
            ⟪a, c⟫ * P2 (hi i) (hi i) - ⟪hi i, c⟫ * P2 a (hi i)) -
          Q2 (hi i) c * phiForm S x a (hi i) - phiForm S x (hi i) c * Q2 a (hi i) -
          2 * (Q2 (hi i) a * phiForm S x c (hi i) + phiForm S x (hi i) a * Q2 c (hi i)) +
          phiForm S x (hi i) c * phiForm S x a (hi i) +
          2 * (phiForm S x (hi i) a * phiForm S x c (hi i)) := fun i ↦ by
        rw [hKeq (hi i) a c (hi i) (hηh i) ha hc (hηh i), hAl_eq (hi i) a (hηh i) ha,
          hBe_eq c (hi i) hc (hηh i), eq_neg_of_add_eq_zero_right hlam_mu,
          show phiForm S x (hi i) (hi i) = 0 by rw [phiForm_apply, S.inner_φ_self],
          show conformalQ2 S p x (hi i) (hi i) = 0 by
            linarith [hQ_skew (hi i) (hi i) (hηh i) (hηh i)]]
        simp only [hP2_def, hQ2_def]; ring
      have hQ_phi : ∀ x₁ x₂ : TangentSpace I x, S.η x x₁ = 0 → S.η x x₂ = 0 →
          ∑ i, Q2 (hi i) x₂ * phiForm S x x₁ (hi i) = -P2 x₁ x₂ := fun x₁ x₂ hx₁ hx₂ ↦ by
        simp_rw [phiForm_apply, mul_comm (Q2 _ x₂)]; dsimp only [hi]
        rw [sum_inner_mul_bilin_horiz S x bas Q2 (S.φ x x₁) x₂, horizProj_apply, S.η_φ,
          zero_smul, sub_zero, hQ2_def,
          eq_neg_of_add_eq_zero_left (hQ_skew (S.φ x x₁) x₂ (S.η_φ x x₁) hx₂),
          sasakian_neg_one_conformalQ2_eq_neg_conformalP2 S hξp hsas hp, S.η_φ, mul_zero, sub_zero,
          S.φ_apply_φ, hx₁, zero_smul, add_zero, ← hP2_def, map_neg, neg_neg, hP2_def,
          hP2_symm x₂ x₁, ← hP2_def]
      have hQ_phi' : ∀ x₁ x₂ : TangentSpace I x, S.η x x₁ = 0 → S.η x x₂ = 0 →
          ∑ i, phiForm S x (hi i) x₂ * Q2 x₁ (hi i) = -P2 x₁ x₂ := fun x₁ x₂ hx₁ hx₂ ↦ by
        simp_rw [show ∀ i, phiForm S x (hi i) x₂ * Q2 x₁ (hi i) =
            Q2 (hi i) x₁ * phiForm S x x₂ (hi i) from fun i ↦ by
          rw [hphi_skew (hi i) x₂, hQ2_def, hQ2_def,
            eq_neg_of_add_eq_zero_right (hQ_skew x₁ (hi i) hx₁ (hηh i))]; ring]
        rw [hQ_phi x₂ x₁ hx₂ hx₁, hP2_def, hP2_def, hP2_symm x₂ x₁, ← hP2_def]
      have hphi_sum : ∀ x₁ x₂ : TangentSpace I x, S.η x x₁ = 0 → S.η x x₂ = 0 →
          ∑ i, phiForm S x (hi i) x₁ * phiForm S x x₂ (hi i) = -⟪x₁, x₂⟫ := fun x₁ x₂ hx₁ _ ↦ by
        simp_rw [show ∀ i, phiForm S x (hi i) x₁ * phiForm S x x₂ (hi i) =
            -(⟪S.φ x x₁, hi i⟫ * (innerₗ (TangentSpace I x)) (hi i) (S.φ x x₂)) from fun i ↦ by
          rw [phiForm_apply, phiForm_apply, S.inner_φ_left, real_inner_comm (hi i) (S.φ x x₁),
            innerₗ_apply_apply, real_inner_comm (hi i) (S.φ x x₂)]; ring,
          Finset.sum_neg_distrib]; dsimp only [hi]
        rw [sum_inner_mul_bilin_horiz S x bas (innerₗ (TangentSpace I x)) (S.φ x x₁) (S.φ x x₂),
          innerₗ_apply_apply, horizProj_apply, S.η_φ, zero_smul, sub_zero, S.inner_φ_φ', hx₁,
          zero_mul, sub_zero]
      have hca := hphi_sum c a hc ha; rw [real_inner_comm] at hca
      rw [Finset.sum_congr rfl fun i _ ↦ ht_eq i]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [show ∑ i, P2 a c * ⟪hi i, hi i⟫ = 2 * (m : ℝ) * P2 a c by
          rw [← Finset.mul_sum, sum_horiz_inner_self S hdim x bas, mul_comm],
        show ∑ i, P2 (hi i) c * ⟪a, hi i⟫ = P2 a c by
          simp_rw [mul_comm (P2 _ c)]; dsimp only [hi]
          rw [sum_inner_mul_bilin_horiz S x bas P2 a c, horizProj_apply, ha, zero_smul, sub_zero],
        show ∑ i, ⟪a, c⟫ * P2 (hi i) (hi i) = trH * ⟪a, c⟫ by rw [← Finset.mul_sum, mul_comm]; rfl,
        show ∑ i, ⟪hi i, c⟫ * P2 a (hi i) = P2 a c by
          simp_rw [show ∀ i, ⟪hi i, c⟫ = ⟪c, hi i⟫ from fun i ↦ real_inner_comm _ _]
          dsimp only [hi]
          rw [sum_inner_mul_bilin_horiz_right S x bas P2 c a, horizProj_apply, hc, zero_smul,
            sub_zero],
        hQ_phi a c ha hc, hQ_phi' a c ha hc,
        show ∑ i, 2 * (Q2 (hi i) a * phiForm S x c (hi i) + phiForm S x (hi i) a * Q2 c (hi i)) =
            -4 * P2 a c by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hQ_phi c a hc ha, hQ_phi' c a hc ha,
            hP2_def, hP2_def, hP2_symm c a, ← hP2_def]; ring,
        hca, show ∑ i, 2 * (phiForm S x (hi i) a * phiForm S x c (hi i)) = -2 * ⟪a, c⟫ by
          rw [← Finset.mul_sum, hphi_sum a c ha hc]; ring, ← hP2_def a c]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, hK_sum, ← Finset.sum_mul, sum_eta_sq_eq_one S x bas,
      one_mul]; ring
  have hK_scal : (leviCivitaConnection I M).scalarCurvature x =
      (4 * (m : ℝ) + 4) * trH - 2 * (m : ℝ) := by
    rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x bas]
    have hsplit_ric : ∀ i, (leviCivitaConnection I M).ricciTensor x (bas i) (bas i) =
        (leviCivitaConnection I M).ricciTensor x (hi i) (hi i) +
          2 * (m : ℝ) * (S.η x (bas i) * S.η x (bas i)) := fun i ↦ by
      have h1 : (leviCivitaConnection I M).ricciTensor x (hi i) (S.ξ x) = 0 := by
        rw [sasakian_neg_one_ricciTensor_ξ hsas, hηh i, mul_zero]
      have h2 : (leviCivitaConnection I M).ricciTensor x (S.ξ x) (hi i) = 0 := by
        rw [hmc.ricciTensor_comm _ ht, h1]
      have h3 : (leviCivitaConnection I M).ricciTensor x (S.ξ x) (S.ξ x) = 2 * (m : ℝ) := by
        rw [sasakian_neg_one_ricciTensor_ξ hsas, hdim, S.η_ξ]; push_cast; ring
      conv_lhs => rw [show bas i = hi i + S.η x (bas i) • S.ξ x by simp [hi, horizProj_apply]]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h1, h2, h3]; ring
    simp_rw [hsplit_ric, Finset.sum_add_distrib,
      show ∑ i, (leviCivitaConnection I M).ricciTensor x (hi i) (hi i) =
          (2 * (m : ℝ) + 4) * trH + (trH - 2) * (2 * (m : ℝ)) by
        rw [Finset.sum_congr rfl fun i _ ↦ hRic_horiz (hi i) (hi i) (hηh i) (hηh i),
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          sum_horiz_inner_self S hdim x bas],
      ← Finset.mul_sum, sum_eta_sq_eq_one S x bas, mul_one]; ring
  have htrH : trH = -(contactBochnerScalarL I M m x + 1) := by
    rw [contactBochnerScalarL_def, hK_scal]; have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have hP2_eq_negL : ∀ a c : TangentSpace I x, S.η x a = 0 → S.η x c = 0 →
      conformalP2 S p x a c = -contactBochnerL S m x a c := fun a c ha hc ↦ by
    rw [contactBochnerL_def, hRic_horiz a c ha hc, htrH, ha, hc, mul_zero, sub_zero]
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  have hQ2_eq_negM : ∀ a c : TangentSpace I x, S.η x a = 0 → S.η x c = 0 →
      conformalQ2 S p x a c = -contactBochnerM S m x a c := fun a c ha hc ↦ by
    rw [contactBochnerM_apply, sasakian_neg_one_conformalQ2_eq_neg_conformalP2 S hξp hsas hp,
      hc, mul_zero, sub_zero, hP2_eq_negL a (S.φ x c) ha (S.η_φ x c)]
  rw [contactBochnerCov_eq, hKeq u v w z hu hv hw hz, hAl_eq u v hu hv, hBe_eq w z hw hz,
    eq_neg_of_add_eq_zero_right hlam_mu, hP2_eq_negL v w hv hw, hP2_eq_negL u w hu hw,
    hP2_eq_negL u z hu hz, hP2_eq_negL v z hv hz, hQ2_eq_negM v w hv hw, hQ2_eq_negM u w hu hw,
    hQ2_eq_negM u z hu hz, hQ2_eq_negM v z hv hz, hQ2_eq_negM u v hu hv, hQ2_eq_negM w z hw hz]
  simp only [horizInner_apply, hu, hv, hw, hz, mul_zero, sub_zero]; ring

private theorem contactBochnerTensor_eq_zero_of_cov_horiz
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    {m : ℕ} (hdim : Module.finrank ℝ E = 2 * m + 1) (x : M)
    (hcov : ∀ a b c d : TangentSpace I x, S.η x a = 0 → S.η x b = 0 → S.η x c = 0 →
      S.η x d = 0 → contactBochnerCov S m x a b c d = 0)
    (u v w : TangentSpace I x) : contactBochnerTensor S m x u v w = 0 := by
  rw [contactBochnerTensor_horizProj hsas hdim]; refine ext_inner_right ℝ fun z ↦ ?_
  have hη : ∀ t, S.η x (horizProj S x t) = 0 := fun t ↦ by simp [horizProj_apply, S.η_ξ]
  rw [show z = horizProj S x z + S.η x z • S.ξ x by rw [horizProj_apply, sub_add_cancel],
    inner_add_right, real_inner_smul_right, S.inner_ξ_right, eta_contactBochnerTensor hsas hdim,
    mul_zero, add_zero, ← contactBochnerCov_apply, hcov _ _ _ _ (hη u) (hη v) (hη w) (hη z),
    inner_zero_left]

/-- **Theorem 1.6 (`IsAlphaSasakian (-1)`)**: on a `(2m + 1)`-dimensional Sasakian manifold
(`n ≥ 4`, hence `2 ≤ m`), if a contact conformal connection `contactConformalConnection S p` with
`L_ξ p = 0` has zero curvature, then the contact Bochner curvature tensor vanishes identically. -/
theorem theorem_1_6
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    (hdim4 : 4 ≤ Module.finrank ℝ E) {m : ℕ} (hdim : Module.finrank ℝ E = 2 * m + 1)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (hcurv : let _ := contMDiffCovariantDerivative_contactConformalConnection S hp
      (contactConformalConnection S p).curvatureTensor = 0) :
    ∀ x (u v w : TangentSpace I x), contactBochnerTensor S m x u v w = 0 :=
  fun x ↦ contactBochnerTensor_eq_zero_of_cov_horiz hsas hdim x
    (theorem_1_6_pointwise hsas (by omega) hdim hp hξp hcurv x)

/-- **Theorem 1.6 via `SatisfiesContactConformalConditions`**: combining `theorem_1_5` and
`theorem_1_6`, any smooth connection satisfying `SatisfiesContactConformalConditions S p U cov`
with `cov.curvatureTensor = 0` forces `contactBochnerTensor` to vanish. -/
theorem theorem_1_6_of_conditions
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    (hdim4 : 4 ≤ Module.finrank ℝ E) {m : ℕ} (hdim : Module.finrank ℝ E = 2 * m + 1)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) {U : Π x : M, TangentSpace I x}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    (h : SatisfiesContactConformalConditions S p U cov) (hcurv : cov.curvatureTensor = 0) :
    ∀ x (u v w : TangentSpace I x), contactBochnerTensor S m x u v w = 0 := by
  obtain ⟨hξp, _, hcon, _⟩ := theorem_1_5 hsas hdim4 hp h
  let _ := contMDiffCovariantDerivative_contactConformalConnection S hp
  exact theorem_1_6 hsas hdim4 hdim hp hξp (by
    ext x u v w
    rw [← CovariantDerivative.curvatureTensor_congr (cov := cov)
      (cov' := contactConformalConnection S p)
      (fun _ hσ _ ↦ hcon (hσ.contMDiffAt.mdifferentiableAt (by simp))) x, hcurv])

theorem contMDiffCovariantDerivative_blairContactConformalConnection
    (S : AlmostContactMetricStructure I M) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    ContMDiffCovariantDerivative (blairContactConformalConnection S p) ∞ := by
  rw [blairContactConformalConnection_def]
  exact contMDiffCovariantDerivative_contactConformalConnection (negPhiAC S) hp

/-- Blair-convention **Theorem 1.6 (`S.IsSasakian`)**: vanishing curvature of
`blairContactConformalConnection S p` forces `contactBochnerTensor S m` to vanish. -/
theorem theorem_1_6_blair
    {S : AlmostContactMetricStructure I M} (hSas : S.IsSasakian)
    (hdim4 : 4 ≤ Module.finrank ℝ E) {m : ℕ} (hdim : Module.finrank ℝ E = 2 * m + 1)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (hcurv : let _ := contMDiffCovariantDerivative_blairContactConformalConnection S hp
      (blairContactConformalConnection S p).curvatureTensor = 0) :
    ∀ x (u v w : TangentSpace I x), contactBochnerTensor S m x u v w = 0 := by
  intro x u v w; rw [← contactBochnerTensor_negPhiAC S m x u v w]
  let _ := contMDiffCovariantDerivative_blairContactConformalConnection S hp
  let _ := contMDiffCovariantDerivative_contactConformalConnection (negPhiAC S) hp
  exact theorem_1_6 ((negPhiAC_isAlphaSasakian_neg_one_iff S).mpr hSas) hdim4 hdim hp
    (by simpa [negPhiAC_ξ] using hξp) (by
      ext y a b c
      rw [← CovariantDerivative.curvatureTensor_congr
        (cov := blairContactConformalConnection S p)
        (cov' := contactConformalConnection (negPhiAC S) p)
        (fun _ _ _ ↦ by simp [blairContactConformalConnection_def]) y, hcurv]) x u v w

/-- Blair-convention **Theorem 1.6** via `SatisfiesContactConformalConditions (negPhiAC S)`. -/
theorem theorem_1_6_blair_of_conditions
    {S : AlmostContactMetricStructure I M} (hSas : S.IsSasakian)
    (hdim4 : 4 ≤ Module.finrank ℝ E) {m : ℕ} (hdim : Module.finrank ℝ E = 2 * m + 1)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) {U : Π x : M, TangentSpace I x}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞]
    (h : SatisfiesContactConformalConditions (negPhiAC S) p U cov)
    (hcurv : cov.curvatureTensor = 0) :
    ∀ x (u v w : TangentSpace I x), contactBochnerTensor S m x u v w = 0 := by
  intro x u v w; rw [← contactBochnerTensor_negPhiAC S m x u v w]
  exact theorem_1_6_of_conditions ((negPhiAC_isAlphaSasakian_neg_one_iff S).mpr hSas) hdim4 hdim hp
    h hcurv x u v w

end Theorem16

/-! ### Independent Contact Bochner Vanishing Check on `S^{2m+1}` -/

section SphereWitness

private theorem contactBochnerTensor_eq_zero_of_constCurvOne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    {m : ℕ} (hdim : Module.finrank ℝ E = 2 * m + 1) (x : M)
    (hR : ∀ u v w : TangentSpace I x,
      (leviCivitaConnection I M).curvatureTensor x u v w = ⟪v, w⟫ • u - ⟪u, w⟫ • v)
    (hRic : ∀ u v : TangentSpace I x,
      (leviCivitaConnection I M).ricciTensor x u v = (2 * (m : ℝ)) * ⟪u, v⟫)
    (hScal : (leviCivitaConnection I M).scalarCurvature x = (2 * (m : ℝ) + 1) * (2 * (m : ℝ)))
    (u v w : TangentSpace I x) :
    contactBochnerTensor S m x u v w = 0 := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hscalL : contactBochnerScalarL I M m x = -((m : ℝ) + 1) := by
    rw [contactBochnerScalarL_def, hScal]; field_simp; ring
  have hL : ∀ a b : TangentSpace I x, S.η x a = 0 → S.η x b = 0 →
      contactBochnerL S m x a b = -(1 / 2 : ℝ) * ⟪a, b⟫ := fun a b ha hb ↦ by
    rw [contactBochnerL_def, hRic, hscalL, ha, hb, mul_zero, sub_zero]; field_simp; ring
  have hM : ∀ a b : TangentSpace I x, S.η x a = 0 → S.η x b = 0 →
      contactBochnerM S m x a b = -(1 / 2 : ℝ) * phiForm S x a b := fun a b ha hb ↦ by
    rw [contactBochnerM_apply, hL a (S.φ x b) ha (S.η_φ x b), phiForm_apply, S.inner_φ_left]; ring
  refine contactBochnerTensor_eq_zero_of_cov_horiz hsas hdim x (fun a b c d ha hb hc hd ↦ ?_) u v w
  rw [contactBochnerCov_eq, riemannCurvatureTensor_apply, hR, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, hL b c hb hc, hL a c ha hc, hL a d ha hd, hL b d hb hd,
    hM b c hb hc, hM a c ha hc, hM a d ha hd, hM b d hb hd, hM a b ha hb, hM c d hc hd]
  simp only [horizInner_apply, ha, hb, hc, hd, mul_zero, sub_zero]; ring

/-- On the odd-dimensional round sphere `S^{2m+1}` (`negPhiAC (stdSphereSasakianStructure m)`),
the contact Bochner curvature tensor vanishes identically. -/
theorem contactBochnerTensor_negPhiAC_stdSphereSasakianStructure_eq_zero (m : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1)
    (u v w : TangentSpace (𝓡 (2 * m + 1)) x) :
    contactBochnerTensor (negPhiAC (stdSphereSasakianStructure m)) m x u v w = 0 := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * m + 2))) = (2 * m + 1) + 1) :=
    ⟨by simp⟩
  exact contactBochnerTensor_eq_zero_of_constCurvOne
    ((negPhiAC_isAlphaSasakian_neg_one_iff (stdSphereSasakianStructure m)).mpr
      (isSasakian_stdSphereSasakianStructure m))
    (by simp) x (fun a b c ↦ curvatureTensor_sphere x a b c)
    (fun a b ↦ by rw [ricciTensor_sphere]; push_cast; ring)
    (by rw [scalarCurvature_sphere]; push_cast; ring) u v w

/-- On the odd-dimensional round sphere `S^{2m+1}` (`stdSphereSasakianStructure m`), the contact
Bochner curvature tensor vanishes identically. -/
theorem contactBochnerTensor_stdSphereSasakianStructure_eq_zero (m : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1)
    (u v w : TangentSpace (𝓡 (2 * m + 1)) x) :
    contactBochnerTensor (stdSphereSasakianStructure m) m x u v w = 0 := by
  rw [← contactBochnerTensor_negPhiAC]
  exact contactBochnerTensor_negPhiAC_stdSphereSasakianStructure_eq_zero m x u v w

end SphereWitness

end Papers.arxiv_2105_09231

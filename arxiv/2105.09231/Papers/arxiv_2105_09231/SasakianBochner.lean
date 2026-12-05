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

public import Papers.arxiv_2105_09231.SasakianConformal

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Contact Bochner Curvature Tensor and Theorem 1.6

Formalization of the contact Bochner curvature tensor `B_{kji}^h` (`Theorem 1.6`,
`lines 250–273`) of `arXiv:2105.09231v1` (*On Cosymplectic Conformal Connections* by Punam Gupta),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- the Sasakian Reeb curvature and Ricci identities in Yano's `IsAlphaSasakian (fun _ ↦ -1)`
  convention (`sasakian_neg_one_curvatureTensor_ξ`, `sasakian_neg_one_ricciTensor_ξ`), and the
  contact Bochner tensor definitions and symmetry/trace/projection APIs (`contactBochnerScalarL`,
  `contactBochnerL`, `contactBochnerM`, `contactBochnerTensor`, `trace_contactBochnerL`);
- the horizontal curvature formula for `contactConformalConnection S p` derived via
  `CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero`;
- **Theorem 1.6** and the `S^{2m+1}` witness live in `SasakianBochnerVanishing.lean`.
-/

public section

open Bundle CovariantDerivative Metric Riemannian.Tensor TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2105_09231

/-! ### Sasakian `IsAlphaSasakian (-1)` Curvature and Contact Bochner Tensor -/

section ScalarL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Scalar `L = -(K + 2(3m + 2)) / (4(m + 1))` of the contact Bochner curvature tensor on a
`(2m + 1)`-dimensional Sasakian manifold (`Theorem 1.6`, `lines 266–272`). -/
def contactBochnerScalarL (m : ℕ) (x : M) : ℝ :=
  -((leviCivitaConnection I M).scalarCurvature x + 2 * (3 * (m : ℝ) + 2)) /
    (4 * ((m : ℝ) + 1))

theorem contactBochnerScalarL_def (m : ℕ) (x : M) :
    contactBochnerScalarL I M m x =
      -((leviCivitaConnection I M).scalarCurvature x + 2 * (3 * (m : ℝ) + 2)) /
        (4 * ((m : ℝ) + 1)) := by rfl

end ScalarL

section SasakianCurvatureAndBochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- On a Sasakian manifold in Yano's `IsAlphaSasakian (-1)` convention,
`R(u, v) ξ = η(v) u - η(u) v`. -/
theorem sasakian_neg_one_curvatureTensor_ξ
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) =
      S.η x v • u - S.η x u • v := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hcov_ξ : ∀ (Z : Π y : M, TangentSpace I y) (y : M),
      leviCivitaConnection I M S.ξ y (Z y) = S.φ y (Z y) := fun Z y ↦ by
    simpa using hsas.covDeriv_ξ y (Z y)
  have htor : leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) =
      mlieBracket I X Y x :=
    ((leviCivitaConnection I M).torsion_eq_zero_iff.mp
      (torsion_leviCivitaConnection_eq_zero I (M := M)))
      (hX.contMDiffAt.mdifferentiableAt (by simp)) (hY.contMDiffAt.mdifferentiableAt (by simp))
  have hφX : S.covDerivPhi X Y x = S.η x (Y x) • X x - inner ℝ (X x) (Y x) • S.ξ x := by
    simpa [neg_smul, sub_eq_add_neg, add_comm] using hsas.covDerivPhi_eq hX hY x
  have hφY : S.covDerivPhi Y X x = S.η x (X x) • Y x - inner ℝ (Y x) (X x) • S.ξ x := by
    simpa [neg_smul, sub_eq_add_neg, add_comm] using hsas.covDerivPhi_eq hY hX x
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ.congr fun y ↦ by simp [S.ξ_def]
  rw [← hXu, ← hYv, (leviCivitaConnection I M).curvatureTensor_apply x hX hY hξ,
    curvatureOperator_apply, show (fun y ↦ leviCivitaConnection I M S.ξ y (Y y)) =
      fun y ↦ S.φ y (Y y) from funext (hcov_ξ Y),
    show (fun y ↦ leviCivitaConnection I M S.ξ y (X y)) =
      fun y ↦ S.φ y (X y) from funext (hcov_ξ X), hcov_ξ (mlieBracket I X Y) x, ← htor, map_sub]
  rw [AlmostContactMetricStructure.covDerivPhi_def, sub_eq_iff_eq_add] at hφX hφY
  rw [hφX, hφY, real_inner_comm (Y x) (X x)]; module

/-- On a Sasakian manifold in Yano's `IsAlphaSasakian (-1)` convention,
`Ric(u, ξ) = (dim M - 1) η(u)`. -/
theorem sasakian_neg_one_ricciTensor_ξ
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) =
      ((Module.finrank ℝ E : ℝ) - 1) * S.η x u := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b u (S.ξ x)]
  have ht : ∀ i, inner ℝ (b i) ((leviCivitaConnection I M).curvatureTensor x (b i) u (S.ξ x)) =
      S.η x u - inner ℝ (b i) (S.ξ x) * inner ℝ (b i) u := fun i ↦ by
    rw [sasakian_neg_one_curvatureTensor_ξ hsas x (b i) u, inner_sub_right, inner_smul_right,
      inner_smul_right, b.inner_eq_one, mul_one, S.inner_ξ_right x (b i)]
  have hpv : ∑ i, inner ℝ (b i) (S.ξ x) * inner ℝ (b i) u = S.η x u := by
    simp_rw [show ∀ i, inner ℝ (b i) (S.ξ x) * inner ℝ (b i) u =
        inner ℝ (S.ξ x) (b i) * inner ℝ (b i) u from fun i ↦ by rw [real_inner_comm (b i)],
      b.sum_inner_mul_inner (S.ξ x) u, S.inner_ξ_left]
  simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hpv, show (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      (Module.finrank ℝ E : ℝ) from by rw [Fintype.card_fin]; rfl]; ring

/-- Symmetric tensor `L_{ji} = -(1/(2(m + 2))) (K_{ji} + (L + 3) g_{ji} - (L - 1) η_j η_i)`
of the contact Bochner curvature tensor (`Theorem 1.6`, line 266). -/
def contactBochnerL (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  -(1 / (2 * ((m : ℝ) + 2))) *
    ((leviCivitaConnection I M).ricciTensor x u v +
      (contactBochnerScalarL I M m x + 3) * ⟪u, v⟫ -
      (contactBochnerScalarL I M m x - 1) * S.η x u * S.η x v)

theorem contactBochnerL_def (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v : TangentSpace I x) :
    contactBochnerL S m x u v =
      -(1 / (2 * ((m : ℝ) + 2))) *
        ((leviCivitaConnection I M).ricciTensor x u v +
          (contactBochnerScalarL I M m x + 3) * ⟪u, v⟫ -
          (contactBochnerScalarL I M m x - 1) * S.η x u * S.η x v) := by rfl

/-- Metric-raised endomorphism `L_k^h = L_{kt} g^{th}` (`line 270`). -/
def contactBochnerLOp (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u : TangentSpace I x) : TangentSpace I x :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  rieszDual (I := I) x (LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ contactBochnerL S m x u v
      map_add' := fun v₁ v₂ ↦ by simp [contactBochnerL_def, inner_add_right]; ring
      map_smul' := fun c v ↦ by simp [contactBochnerL_def, real_inner_smul_right]; ring })

theorem contactBochnerLOp_def (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u : TangentSpace I x) :
    contactBochnerLOp S m x u =
      let _ : FiniteDimensional ℝ (TangentSpace I x) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
      rieszDual (I := I) x (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ contactBochnerL S m x u v
          map_add' := fun v₁ v₂ ↦ by simp [contactBochnerL_def, inner_add_right]; ring
          map_smul' := fun c v ↦ by
            simp [contactBochnerL_def, real_inner_smul_right]; ring }) := by rfl

@[simp]
theorem inner_contactBochnerLOp_left (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v : TangentSpace I x) :
    ⟪contactBochnerLOp S m x u, v⟫ = contactBochnerL S m x u v := by
  rw [contactBochnerLOp_def]; simp

/-- Skew-symmetric tensor `M_{ji} = -L_{jt} φ_i^t` (`Theorem 1.6`, line 270). -/
def contactBochnerM (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  -contactBochnerL S m x u (S.φ x v)

@[simp]
theorem contactBochnerM_apply (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v : TangentSpace I x) :
    contactBochnerM S m x u v = -contactBochnerL S m x u (S.φ x v) := by rfl

/-- Metric-raised endomorphism `M_k^h = M_{kt} g^{th}` (`line 271`). -/
def contactBochnerMOp (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u : TangentSpace I x) : TangentSpace I x :=
  S.φ x (contactBochnerLOp S m x u)

theorem contactBochnerMOp_def (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u : TangentSpace I x) :
    contactBochnerMOp S m x u = S.φ x (contactBochnerLOp S m x u) := by rfl

@[simp]
theorem inner_contactBochnerMOp_left (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v : TangentSpace I x) :
    ⟪contactBochnerMOp S m x u, v⟫ = contactBochnerM S m x u v := by
  rw [contactBochnerMOp_def, S.inner_φ_left, inner_contactBochnerLOp_left, contactBochnerM_apply]

/-- The `(1, 3)` **contact Bochner curvature tensor** `B_{kji}^h` (`Theorem 1.6`,
lines 254–262). -/
def contactBochnerTensor (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  (leviCivitaConnection I M).curvatureTensor x u v w +
    contactBochnerL S m x v w • horizProj S x u -
    contactBochnerL S m x u w • horizProj S x v +
    horizInner S x v w • contactBochnerLOp S m x u -
    horizInner S x u w • contactBochnerLOp S m x v +
    contactBochnerM S m x v w • S.φ x u -
    contactBochnerM S m x u w • S.φ x v +
    phiForm S x v w • contactBochnerMOp S m x u -
    phiForm S x u w • contactBochnerMOp S m x v -
    2 • (contactBochnerM S m x u v • S.φ x w +
      phiForm S x u v • contactBochnerMOp S m x w) +
    (phiForm S x v w • S.φ x u - phiForm S x u w • S.φ x v -
      2 • (phiForm S x u v • S.φ x w))

theorem contactBochnerTensor_def (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v w : TangentSpace I x) :
    contactBochnerTensor S m x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w +
        contactBochnerL S m x v w • horizProj S x u -
        contactBochnerL S m x u w • horizProj S x v +
        horizInner S x v w • contactBochnerLOp S m x u -
        horizInner S x u w • contactBochnerLOp S m x v +
        contactBochnerM S m x v w • S.φ x u -
        contactBochnerM S m x u w • S.φ x v +
        phiForm S x v w • contactBochnerMOp S m x u -
        phiForm S x u w • contactBochnerMOp S m x v -
        2 • (contactBochnerM S m x u v • S.φ x w +
          phiForm S x u v • contactBochnerMOp S m x w) +
        (phiForm S x v w • S.φ x u - phiForm S x u w • S.φ x v -
          2 • (phiForm S x u v • S.φ x w)) := by rfl

/-- The `(0, 4)` covariant **contact Bochner curvature tensor** `⟪B(u, v) w, z⟫`. -/
def contactBochnerCov (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v w z : TangentSpace I x) : ℝ :=
  ⟪contactBochnerTensor S m x u v w, z⟫

@[simp]
theorem contactBochnerCov_apply (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v w z : TangentSpace I x) :
    contactBochnerCov S m x u v w z = ⟪contactBochnerTensor S m x u v w, z⟫ := by rfl

theorem contactBochnerCov_eq (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v w z : TangentSpace I x) :
    contactBochnerCov S m x u v w z =
      (leviCivitaConnection I M).riemannCurvatureTensor x u v w z +
        contactBochnerL S m x v w * horizInner S x u z -
        contactBochnerL S m x u w * horizInner S x v z +
        horizInner S x v w * contactBochnerL S m x u z -
        horizInner S x u w * contactBochnerL S m x v z +
        contactBochnerM S m x v w * phiForm S x u z -
        contactBochnerM S m x u w * phiForm S x v z +
        phiForm S x v w * contactBochnerM S m x u z -
        phiForm S x u w * contactBochnerM S m x v z -
        2 * (contactBochnerM S m x u v * phiForm S x w z +
          phiForm S x u v * contactBochnerM S m x w z) +
        (phiForm S x v w * phiForm S x u z - phiForm S x u w * phiForm S x v z -
          2 * (phiForm S x u v * phiForm S x w z)) := by
  rw [contactBochnerCov_apply, contactBochnerTensor_def, riemannCurvatureTensor_apply]
  simp only [two_smul, inner_add_left, inner_sub_left, real_inner_smul_left, horizProj_apply,
    horizInner_apply, S.inner_ξ_left, inner_contactBochnerLOp_left, inner_contactBochnerMOp_left,
    phiForm_apply]; ring

theorem contactBochnerL_symm (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v : TangentSpace I x) :
    contactBochnerL S m x u v = contactBochnerL S m x v u := by
  rw [contactBochnerL_def, contactBochnerL_def,
    (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).ricciTensor_comm _
      (torsion_leviCivitaConnection_eq_zero I (M := M)), real_inner_comm]; ring

private theorem contactBochnerL_add_left (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u₁ u₂ v : TangentSpace I x) : contactBochnerL S m x (u₁ + u₂) v =
      contactBochnerL S m x u₁ v + contactBochnerL S m x u₂ v := by
  simp only [contactBochnerL_def, map_add, LinearMap.add_apply, inner_add_left]; ring

private theorem contactBochnerL_smul_left (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (r : ℝ) (u v : TangentSpace I x) :
    contactBochnerL S m x (r • u) v = r * contactBochnerL S m x u v := by
  simp only [contactBochnerL_def, map_smul, LinearMap.smul_apply, real_inner_smul_left,
    smul_eq_mul]; ring

private theorem contactBochnerL_add_right (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v₁ v₂ : TangentSpace I x) : contactBochnerL S m x u (v₁ + v₂) =
      contactBochnerL S m x u v₁ + contactBochnerL S m x u v₂ := by
  rw [contactBochnerL_symm, contactBochnerL_add_left, contactBochnerL_symm S m x v₁,
    contactBochnerL_symm S m x v₂]

private theorem contactBochnerL_smul_right (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (r : ℝ) (u v : TangentSpace I x) :
    contactBochnerL S m x u (r • v) = r * contactBochnerL S m x u v := by
  rw [contactBochnerL_symm, contactBochnerL_smul_left, contactBochnerL_symm S m x v]

theorem contactBochnerL_xi_right {S : AlmostContactMetricStructure I M}
    (hsas : S.IsAlphaSasakian (fun _ ↦ -1)) {m : ℕ} (hdim : Module.finrank ℝ E = 2 * m + 1)
    (x : M) (u : TangentSpace I x) :
    contactBochnerL S m x u (S.ξ x) = -S.η x u := by
  have hric : (leviCivitaConnection I M).ricciTensor x u (S.ξ x) = (2 * (m : ℝ)) * S.η x u := by
    rw [sasakian_neg_one_ricciTensor_ξ hsas, hdim]; push_cast; ring
  rw [contactBochnerL_def, hric, S.inner_ξ_right, S.η_ξ, mul_one]
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

theorem contactBochnerLOp_xi {S : AlmostContactMetricStructure I M}
    (hsas : S.IsAlphaSasakian (fun _ ↦ -1)) {m : ℕ} (hdim : Module.finrank ℝ E = 2 * m + 1)
    (x : M) : contactBochnerLOp S m x (S.ξ x) = -S.ξ x := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_contactBochnerLOp_left, contactBochnerL_symm,
    contactBochnerL_xi_right hsas hdim, inner_neg_left, S.inner_ξ_left]

/-- Tracing `contactBochnerL` over an orthonormal basis yields `contactBochnerScalarL`. -/
theorem trace_contactBochnerL (S : AlmostContactMetricStructure I M) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, contactBochnerL S m x (b i) (b i) = contactBochnerScalarL I M m x := by
  have hcard : (Fintype.card ι : ℝ) = 2 * (m : ℝ) + 1 := by
    exact_mod_cast (Module.finrank_eq_card_basis b.toBasis).symm.trans hdim
  have hη : ∑ i : ι, S.η x (b i) * S.η x (b i) = 1 := by
    have hsum := b.sum_inner_mul_inner (S.ξ x) (S.ξ x)
    simp only [S.inner_ξ_left, S.inner_ξ_right] at hsum; rwa [S.η_ξ] at hsum
  have hK := (scalarCurvature_eq_sum (leviCivitaConnection I M) x b).symm
  have hsum_g : ∑ i : ι, inner ℝ (b i) (b i) = 2 * (m : ℝ) + 1 := by
    simp only [b.inner_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  have hsum_L : ∑ i : ι, contactBochnerL S m x (b i) (b i) =
      -(1 / (2 * ((m : ℝ) + 2))) * ((leviCivitaConnection I M).scalarCurvature x +
        (contactBochnerScalarL I M m x + 3) * (2 * (m : ℝ) + 1) -
        (contactBochnerScalarL I M m x - 1) * 1) := by
    simp only [contactBochnerL_def, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, mul_assoc, hK, hsum_g, hη]
  rw [hsum_L, contactBochnerScalarL_def]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

/-- Horizontal reduction of `contactBochnerTensor` on a `(2m + 1)`-dimensional Sasakian manifold. -/
theorem contactBochnerTensor_horizProj
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    {m : ℕ} (hdim : Module.finrank ℝ E = 2 * m + 1)
    (x : M) (u v w : TangentSpace I x) :
    contactBochnerTensor S m x u v w =
      contactBochnerTensor S m x (horizProj S x u) (horizProj S x v) (horizProj S x w) := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hLξ := contactBochnerL_xi_right hsas hdim x
  have hM_ξ_r : ∀ y, contactBochnerM S m x y (S.ξ x) = 0 := fun y ↦ by
    rw [contactBochnerM_apply, S.φ_ξ, ← inner_contactBochnerLOp_left, inner_zero_right, neg_zero]
  have hM_ξ_l : ∀ y, contactBochnerM S m x (S.ξ x) y = 0 := fun y ↦ by
    rw [contactBochnerM_apply, contactBochnerL_symm, hLξ, S.η_φ, neg_zero, neg_zero]
  have hBξ_third : ∀ a b, contactBochnerTensor S m x a b (S.ξ x) = 0 := fun a b ↦ by
    have hMOp0 : contactBochnerMOp S m x (S.ξ x) = 0 := by
      rw [contactBochnerMOp_def, contactBochnerLOp_xi hsas hdim, map_neg, S.φ_ξ, neg_zero]
    rw [contactBochnerTensor_def, sasakian_neg_one_curvatureTensor_ξ hsas x a b, hLξ b, hLξ a,
      hM_ξ_r b, hM_ξ_r a, hMOp0, horizProj_apply, horizProj_apply]
    simp only [horizInner_apply, S.inner_ξ_right, S.η_ξ, mul_one, sub_self, zero_smul,
      phiForm_apply, S.φ_ξ, S.η_φ, sub_zero, smul_zero, add_zero]; module
  have hBξ_first : ∀ b c, contactBochnerTensor S m x (S.ξ x) b c = 0 := fun b c ↦ by
    refine ext_inner_right ℝ fun z ↦ ?_
    have hK : ⟪(leviCivitaConnection I M).curvatureTensor x (S.ξ x) b c, z⟫ =
        ⟪b, c⟫ * S.η x z - S.η x c * ⟪b, z⟫ := by
      rw [hmc.inner_curvatureTensor_swap_pairs ht x (S.ξ x) b c z,
        sasakian_neg_one_curvatureTensor_ξ hsas x c z, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_comm c b, real_inner_comm z b]; ring
    rw [contactBochnerTensor_def]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hK,
      contactBochnerL_symm S m x (S.ξ x) c, hLξ c, hM_ξ_l c, hM_ξ_l b,
      contactBochnerLOp_xi hsas hdim, horizProj_apply, S.η_ξ, one_smul, sub_self, smul_zero,
      zero_smul, S.φ_ξ, phiForm_apply, inner_zero_left, horizInner_apply, S.inner_ξ_left,
      contactBochnerMOp_def, map_neg, neg_zero, inner_neg_left, add_zero]; ring
  have hBξ_snd : ∀ a c, contactBochnerTensor S m x a (S.ξ x) c = 0 := fun a c ↦ by
    rw [show contactBochnerTensor S m x a (S.ξ x) c = -contactBochnerTensor S m x (S.ξ x) a c by
      rw [contactBochnerTensor_def, contactBochnerTensor_def,
        (leviCivitaConnection I M).curvatureTensor_antisymm x a (S.ξ x), LinearMap.neg_apply,
        hM_ξ_l a, hM_ξ_r a, show phiForm S x (S.ξ x) a = -phiForm S x a (S.ξ x) by
          rw [phiForm_apply, phiForm_apply, S.inner_φ_left, real_inner_comm]]; module,
      hBξ_first a c, neg_zero]
  have hLOp_add : ∀ a₁ a₂, contactBochnerLOp S m x (a₁ + a₂) =
      contactBochnerLOp S m x a₁ + contactBochnerLOp S m x a₂ := fun _ _ ↦
    ext_inner_right ℝ fun _ ↦ by simp [inner_add_left, contactBochnerL_add_left]
  have hLOp_smul : ∀ (r : ℝ) a, contactBochnerLOp S m x (r • a) =
      r • contactBochnerLOp S m x a := fun _ _ ↦
    ext_inner_right ℝ fun _ ↦ by simp [real_inner_smul_left, contactBochnerL_smul_left]
  have haff1 : ∀ (r : ℝ) a₁ a₂ b c, contactBochnerTensor S m x (a₁ + r • a₂) b c =
      contactBochnerTensor S m x a₁ b c + r • contactBochnerTensor S m x a₂ b c :=
    fun _ _ _ _ _ ↦ by
      simp only [contactBochnerTensor_def, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, horizProj_apply, horizInner_apply, phiForm_apply, inner_add_left,
        real_inner_smul_left, contactBochnerL_add_left, contactBochnerL_smul_left, hLOp_add,
        hLOp_smul, contactBochnerM_apply, contactBochnerMOp_def, add_smul, smul_add, smul_smul,
        add_mul]; module
  have haff2 : ∀ (r : ℝ) a b₁ b₂ c, contactBochnerTensor S m x a (b₁ + r • b₂) c =
      contactBochnerTensor S m x a b₁ c + r • contactBochnerTensor S m x a b₂ c :=
    fun _ _ _ _ _ ↦ by
      simp only [contactBochnerTensor_def, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, horizProj_apply, horizInner_apply, phiForm_apply, inner_add_left,
        inner_add_right, real_inner_smul_left, real_inner_smul_right, contactBochnerL_add_left,
        contactBochnerL_smul_left, contactBochnerL_add_right, contactBochnerL_smul_right, hLOp_add,
        hLOp_smul, contactBochnerM_apply, contactBochnerMOp_def, add_smul, smul_add, smul_smul,
        add_mul]; module
  have haff3 : ∀ (r : ℝ) a b c₁ c₂, contactBochnerTensor S m x a b (c₁ + r • c₂) =
      contactBochnerTensor S m x a b c₁ + r • contactBochnerTensor S m x a b c₂ :=
    fun _ _ _ _ _ ↦ by
      simp only [contactBochnerTensor_def, map_add, map_smul, horizProj_apply, horizInner_apply,
        phiForm_apply, inner_add_right, real_inner_smul_right, contactBochnerL_add_right,
        contactBochnerL_smul_right, hLOp_add, hLOp_smul, contactBochnerM_apply,
        contactBochnerMOp_def, add_smul, smul_add, smul_smul, mul_add]; module
  have hdecomp : ∀ t : TangentSpace I x, t = horizProj S x t + S.η x t • S.ξ x := fun t ↦ by
    rw [horizProj_apply, sub_add_cancel]
  conv_lhs => rw [hdecomp u, hdecomp v, hdecomp w]
  rw [haff1, hBξ_first, smul_zero, add_zero, haff2, hBξ_snd, smul_zero, add_zero,
    haff3, hBξ_third, smul_zero, add_zero]

/-- `contactBochnerTensor` is invariant under the sign flip `negPhiAC` (`φ ↦ -φ`). -/
theorem contactBochnerTensor_negPhiAC (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v w : TangentSpace I x) :
    contactBochnerTensor (negPhiAC S) m x u v w = contactBochnerTensor S m x u v w := by
  have hL : ∀ a b, contactBochnerL (negPhiAC S) m x a b = contactBochnerL S m x a b := fun _ _ ↦ by
    simp [contactBochnerL_def]
  have hLOp : ∀ a, contactBochnerLOp (negPhiAC S) m x a = contactBochnerLOp S m x a := fun a ↦
    ext_inner_right ℝ fun _ ↦ by rw [inner_contactBochnerLOp_left, inner_contactBochnerLOp_left, hL]
  have hM : ∀ a b, contactBochnerM (negPhiAC S) m x a b = -contactBochnerM S m x a b := fun a b ↦ by
    rw [contactBochnerM_apply, contactBochnerM_apply, negPhiAC_φ, hL,
      ← neg_one_smul ℝ (S.φ x b), contactBochnerL_smul_right]; ring
  have hMOp : ∀ a, contactBochnerMOp (negPhiAC S) m x a = -contactBochnerMOp S m x a := fun a ↦ by
    rw [contactBochnerMOp_def, contactBochnerMOp_def, negPhiAC_φ, hLOp]
  have hphi : ∀ a b, phiForm (negPhiAC S) x a b = -phiForm S x a b := fun a b ↦ by
    rw [phiForm_apply, phiForm_apply, negPhiAC_φ, inner_neg_left]
  rw [contactBochnerTensor_def, contactBochnerTensor_def]
  simp only [hL, hLOp, hM, hMOp, hphi, horizProj_apply, horizInner_apply, negPhiAC_φ, negPhiAC_η,
    negPhiAC_ξ]; module

theorem eta_contactBochnerTensor {S : AlmostContactMetricStructure I M}
    (hsas : S.IsAlphaSasakian (fun _ ↦ -1)) {m : ℕ} (hdim : Module.finrank ℝ E = 2 * m + 1)
    (x : M) (u v w : TangentSpace I x) :
    S.η x (contactBochnerTensor S m x u v w) = 0 := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  rw [contactBochnerTensor_horizProj hsas hdim, ← S.inner_ξ_right, ← contactBochnerCov_apply,
    contactBochnerCov_eq]
  have hK : (leviCivitaConnection I M).riemannCurvatureTensor x
      (horizProj S x u) (horizProj S x v) (horizProj S x w) (S.ξ x) = 0 := by
    rw [IsMetricCompatible.riemannCurvatureTensor_antisymm_last _ hmc, riemannCurvatureTensor_apply,
      sasakian_neg_one_curvatureTensor_ξ hsas]; simp [horizProj_apply]
  have hL := contactBochnerL_xi_right hsas hdim x
  have hL0 : ∀ a, contactBochnerL S m x a 0 = 0 := fun a ↦ by
    rw [← inner_contactBochnerLOp_left, inner_zero_right]
  rw [hK]; simp [hL, hL0, contactBochnerM_apply, horizInner_apply, phiForm_apply, S.φ_ξ,
    horizProj_apply]

end SasakianCurvatureAndBochner

/-! ### Curvature Tensor of `contactConformalConnection` -/

section ContactConformalCurvature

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

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contMDiff_mgradient_infty' {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    CMDiff ∞ (T% (mgradient I p)) := by
  have hp' : ContMDiff I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) p := by simpa using hp
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using inferInstanceAs (IsManifold I ∞ M)
  exact contMDiff_mgradient (I := I) (n := ∞) hp'

private theorem contMDiff_cosymplecticGradQ' (S : AlmostContactMetricStructure I M)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) : CMDiff ∞ (T% (cosymplecticGradQ S p)) :=
  (S.contMDiff_φ_apply (contMDiff_mgradient_infty' hp)).congr fun x ↦ by
    simp [cosymplecticGradQ_apply, S.φ_def]

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_inner_bundle' {U V : Π x : M, TangentSpace I x}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ⟪U x, V x⟫) :=
  ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hU hV

private theorem contMDiff_cosymplecticAffineOneForm_apply'
    (S : AlmostContactMetricStructure I M) {P Q σ X : Π x : M, TangentSpace I x}
    (hP : CMDiff ∞ (T% P)) (hQ : CMDiff ∞ (T% Q))
    (hσ : CMDiff ∞ (T% σ)) (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ cosymplecticAffineOneForm S P Q x (σ x) (X x)) := by
  have hηX := S.contMDiff_η_apply hX; have hησ := S.contMDiff_η_apply hσ
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ.congr fun x ↦ by simp [S.ξ_def]
  have hφ : ∀ {W : Π x : M, TangentSpace I x}, CMDiff ∞ (T% W) →
      CMDiff ∞ (T% fun x ↦ S.φ x (W x)) := fun hW ↦
    (S.contMDiff_φ_apply hW).congr fun x ↦ by simp [S.φ_def]
  have hproj : ∀ {W : Π x : M, TangentSpace I x}, CMDiff ∞ (T% W) →
      CMDiff ∞ (T% fun x ↦ horizProj S x (W x)) := fun hW ↦
    (hW.sub_section ((S.contMDiff_η_apply hW).smul_section hξ)).congr fun x ↦ by
      simp [horizProj_apply]
  refine ((((((contMDiff_inner_bundle' hP hσ).smul_section (hproj hX)).add_section
    ((contMDiff_inner_bundle' hP hX).smul_section (hproj hσ))).sub_section
    (((contMDiff_inner_bundle' hX hσ).sub (hηX.mul hησ)).smul_section hP)).add_section
    ((contMDiff_inner_bundle' hQ hσ).smul_section (hφ hX))).add_section
    ((contMDiff_inner_bundle' hQ hX).smul_section (hφ hσ))).sub_section
    ((contMDiff_inner_bundle' (hφ hX) hσ).smul_section hQ) |>.congr fun x ↦ by
      simp [cosymplecticAffineOneForm_apply, horizInner_apply, phiForm_apply]

variable [T2Space M]

private theorem mvfderiv_eta_apply {S : AlmostContactMetricStructure I M}
    (hsas : S.IsAlphaSasakian (fun _ ↦ -1)) (X : Π y : M, TangentSpace I y)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (x : M) :
    mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) =
      phiForm S x (X x) (Y x) + S.η x (leviCivitaConnection I M Y x (X x)) := by
  have hcov := hsas.covDerivEta_eq X hY x
  rw [S.covDerivEta_def, sub_eq_iff_eq_add] at hcov; simpa [phiForm_apply] using hcov

private theorem sasakian_neg_one_covDeriv_mgradient_eta {S : AlmostContactMetricStructure I M}
    (hsas : S.IsAlphaSasakian (fun _ ↦ -1)) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0) (x : M) (u : TangentSpace I x) :
    S.η x (leviCivitaConnection I M (mgradient I p) x u) = ⟪cosymplecticGradQ S p x, u⟫ := by
  obtain ⟨X, _, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have h0 : mvfderiv I (fun y ↦ S.η y (mgradient I p y)) x (X x) = 0 := by
    rw [show (fun y ↦ S.η y (mgradient I p y)) = fun _ ↦ (0 : ℝ) from
      funext (eta_mgradient_eq_zero S hξp), mvfderiv_const]; simp
  rw [mvfderiv_eta_apply hsas X (contMDiff_mgradient_infty' hp) x, hXu, phiForm_apply,
    S.inner_φ_left, ← cosymplecticGradQ_apply] at h0
  linarith [real_inner_comm u (cosymplecticGradQ S p x)]

private theorem sasakian_neg_one_covDeriv_cosymplecticGradQ {S : AlmostContactMetricStructure I M}
    (hsas : S.IsAlphaSasakian (fun _ ↦ -1)) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M (cosymplecticGradQ S p) x u =
      S.φ x (leviCivitaConnection I M (mgradient I p) x u) - ⟪u, mgradient I p x⟫ • S.ξ x := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have h0 : S.covDerivPhi X (mgradient I p) x =
      S.η x (mgradient I p x) • X x - ⟪X x, mgradient I p x⟫ • S.ξ x := by
    simpa [neg_smul, sub_eq_add_neg, add_comm] using
      hsas.covDerivPhi_eq hX (contMDiff_mgradient_infty' hp) x
  have hq : cosymplecticGradQ S p = fun y ↦ S.φ y (mgradient I p y) :=
    funext (cosymplecticGradQ_apply S p)
  rw [AlmostContactMetricStructure.covDerivPhi_def, ← hq, eta_mgradient_eq_zero S hξp x,
    zero_smul, zero_sub, hXu, sub_eq_iff_eq_add] at h0; rw [h0, sub_eq_add_neg, add_comm]

omit [T2Space M] in
theorem sasakian_neg_one_conformalP2_symm (S : AlmostContactMetricStructure I M)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M) (u v : TangentSpace I x) :
    conformalP2 S p x u v = conformalP2 S p x v u := by
  rw [conformalP2_def, conformalP2_def, hessian_symm x (hp.contMDiffAt.of_le (by simp)) u v]
  simp only [horizInner_apply, real_inner_comm]; ring

theorem sasakian_neg_one_conformalQ2_eq_neg_conformalP2
    (S : AlmostContactMetricStructure I M) {p : M → ℝ}
    (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (hsas : S.IsAlphaSasakian (fun _ ↦ -1)) (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (x : M) (u v : TangentSpace I x) :
    conformalQ2 S p x u v =
      -conformalP2 S p x u (S.φ x v) - ⟪mgradient I p x, u⟫ * S.η x v := by
  have hηp := eta_mgradient_eq_zero S hξp x
  rw [conformalQ2_def, conformalP2_def, sasakian_neg_one_covDeriv_cosymplecticGradQ hsas hp hξp,
    inner_sub_left, real_inner_smul_left, S.inner_ξ_left, S.inner_φ_left, ← hessian_def,
    horizInner_apply, S.η_φ, mul_zero, sub_zero, cosymplecticGradQ_apply, S.inner_φ_left,
    S.inner_φ_φ', hηp, zero_mul, sub_zero, phiForm_apply, S.inner_φ_right,
    real_inner_comm u (mgradient I p x), S.inner_φ_left x u v]; ring

private theorem covDeriv_cosymplecticAffineOneForm_horiz
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    {x : M} (hv : S.η x (Y x) = 0) (hw : S.η x (Z x) = 0) :
    let P := mgradient I p; let q := cosymplecticGradQ S p; let Q := fun y ↦ q y - S.ξ y
    let A := cosymplecticAffineOneForm S P Q
    leviCivitaConnection I M (fun y ↦ A y (Z y) (Y y)) x (X x) -
      A x (leviCivitaConnection I M Z x (X x)) (Y x) -
      A x (Z x) (leviCivitaConnection I M Y x (X x)) =
      ⟪leviCivitaConnection I M P x (X x), Z x⟫ • Y x +
      ⟪leviCivitaConnection I M P x (X x), Y x⟫ • Z x -
      ⟪Y x, Z x⟫ • horizProj S x (leviCivitaConnection I M P x (X x)) +
      (⟪leviCivitaConnection I M q x (X x), Z x⟫ - phiForm S x (X x) (Z x)) • S.φ x (Y x) +
      (⟪leviCivitaConnection I M q x (X x), Y x⟫ - phiForm S x (X x) (Y x)) • S.φ x (Z x) -
      phiForm S x (Y x) (Z x) •
        (horizProj S x (leviCivitaConnection I M q x (X x)) - S.φ x (X x)) +
      (-⟪P x, Z x⟫ * phiForm S x (X x) (Y x) - ⟪P x, Y x⟫ * phiForm S x (X x) (Z x) -
        ⟪Y x, Z x⟫ * ⟪q x, X x⟫ - ⟪q x, Z x⟫ * ⟪X x, Y x⟫ -
        ⟪q x, Y x⟫ * ⟪X x, Z x⟫ + phiForm S x (Y x) (Z x) * ⟪P x, X x⟫) • S.ξ x := by
  intro P q Q A
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  have hP := contMDiff_mgradient_infty' hp; have hq := contMDiff_cosymplecticGradQ' S hp
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ.congr fun y ↦ by simp [S.ξ_def]
  have hQ : CMDiff ∞ (T% Q) := hq.sub_section hξ
  have mda {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :=
    (hW.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have mdf {f : M → ℝ} (hf : CMDiff ∞ f) := (hf.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hφ_cmd {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :
      CMDiff ∞ (T% fun y ↦ S.φ y (W y)) :=
    (S.contMDiff_φ_apply hW).congr fun y ↦ by simp [S.φ_def]
  have hproj_cmd {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :
      CMDiff ∞ (T% fun y ↦ horizProj S y (W y)) :=
    (hW.sub_section ((S.contMDiff_η_apply hW).smul_section hξ)).congr fun y ↦ by
      simp [horizProj_apply]
  have hφY := hφ_cmd hY; have hφZ := hφ_cmd hZ
  have hηY := S.contMDiff_η_apply hY; have hηZ := S.contMDiff_η_apply hZ
  let t1 : Π y : M, TangentSpace I y := fun y ↦ ⟪P y, Z y⟫ • horizProj S y (Y y)
  let t2 : Π y : M, TangentSpace I y := fun y ↦ ⟪P y, Y y⟫ • horizProj S y (Z y)
  let t3 : Π y : M, TangentSpace I y := fun y ↦ horizInner S y (Y y) (Z y) • P y
  let t4 : Π y : M, TangentSpace I y := fun y ↦ ⟪Q y, Z y⟫ • S.φ y (Y y)
  let t5 : Π y : M, TangentSpace I y := fun y ↦ ⟪Q y, Y y⟫ • S.φ y (Z y)
  let t6 : Π y : M, TangentSpace I y := fun y ↦ phiForm S y (Y y) (Z y) • Q y
  have hf3 : CMDiff ∞ (fun y ↦ horizInner S y (Y y) (Z y)) :=
    ((contMDiff_inner_bundle' hY hZ).sub (hηY.mul hηZ)).congr fun y ↦ by simp [horizInner_apply]
  have hf6 : CMDiff ∞ (fun y ↦ phiForm S y (Y y) (Z y)) :=
    (contMDiff_inner_bundle' hφY hZ).congr fun y ↦ by simp [phiForm_apply]
  have ht1 : CMDiff ∞ (T% t1) := (contMDiff_inner_bundle' hP hZ).smul_section (hproj_cmd hY)
  have ht2 : CMDiff ∞ (T% t2) := (contMDiff_inner_bundle' hP hY).smul_section (hproj_cmd hZ)
  have ht3 : CMDiff ∞ (T% t3) := hf3.smul_section hP
  have ht4 : CMDiff ∞ (T% t4) := (contMDiff_inner_bundle' hQ hZ).smul_section hφY
  have ht5 : CMDiff ∞ (T% t5) := (contMDiff_inner_bundle' hQ hY).smul_section hφZ
  have ht6 : CMDiff ∞ (T% t6) := hf6.smul_section hQ
  have hleib {f : M → ℝ} {W : Π y : M, TangentSpace I y} (hf : CMDiff ∞ f)
      (hW : CMDiff ∞ (T% W)) : leviCivitaConnection I M (fun y ↦ f y • W y) x (X x) =
        mvfderiv I f x (X x) • W x + f x • leviCivitaConnection I M W x (X x) := by
    rw [show (fun y ↦ f y • W y) = f • W from rfl,
      hcov.leibniz (mda hW) (mdf hf) (Set.mem_univ x), add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, add_comm]
  have hcov_proj : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → S.η x (W x) = 0 →
      leviCivitaConnection I M (fun y ↦ horizProj S y (W y)) x (X x) =
        horizProj S x (leviCivitaConnection I M W x (X x)) -
          phiForm S x (X x) (W x) • S.ξ x := fun {W} hW hηW ↦ by
    have hηWd := mdf (S.contMDiff_η_apply hW)
    rw [show (fun y ↦ horizProj S y (W y)) = W - (fun y ↦ S.η y (W y)) • S.ξ from
        funext fun y ↦ horizProj_apply S y (W y),
      hcov.sub (mda hW) (hηWd.smul_section (mda hξ)) (Set.mem_univ x), sub_apply,
      hcov.leibniz (mda hξ) hηWd (Set.mem_univ x), add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, hηW, zero_smul, zero_add,
      mvfderiv_eta_apply hsas X hW x, horizProj_apply]; module
  have hcov_phi : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) → S.η x (W x) = 0 →
      leviCivitaConnection I M (fun y ↦ S.φ y (W y)) x (X x) =
        S.φ x (leviCivitaConnection I M W x (X x)) - ⟪X x, W x⟫ • S.ξ x := fun {W} hW hηW ↦ by
    have h0 : S.covDerivPhi X W x = S.η x (W x) • X x - ⟪X x, W x⟫ • S.ξ x := by
      simpa [neg_smul, sub_eq_add_neg, add_comm] using hsas.covDerivPhi_eq hX hW x
    rw [AlmostContactMetricStructure.covDerivPhi_def, hηW, zero_smul, zero_sub,
      sub_eq_iff_eq_add] at h0; rw [h0, sub_eq_add_neg, add_comm]
  have hderiv_hi : mvfderiv I (fun y ↦ horizInner S y (Y y) (Z y)) x (X x) =
      horizInner S x (leviCivitaConnection I M Y x (X x)) (Z x) +
        horizInner S x (Y x) (leviCivitaConnection I M Z x (X x)) := by
    have hf1 : MDiffAt (fun y ↦ ⟪Y y, Z y⟫) x :=
      TauCeti.Manifold.mdifferentiableAt_inner (mda hY) (mda hZ)
    have hf2 : MDiffAt (fun y ↦ S.η y (Y y) * S.η y (Z y)) x := (mdf hηY).mul (mdf hηZ)
    rw [show (fun y ↦ horizInner S y (Y y) (Z y)) = fun y ↦ ⟪Y y, Z y⟫ - S.η y (Y y) * S.η y (Z y)
        from funext fun y ↦ horizInner_apply S y (Y y) (Z y),
      mvfderiv_fun_sub hf1 hf2, sub_apply, hmc.mvfderiv_inner_eq X (mda hY) (mda hZ),
      mvfderiv_fun_mul (mdf hηY) (mdf hηZ)]; simp [hv, hw, horizInner_apply]
  have hderiv_phi : mvfderiv I (fun y ↦ phiForm S y (Y y) (Z y)) x (X x) =
      phiForm S x (leviCivitaConnection I M Y x (X x)) (Z x) +
        phiForm S x (Y x) (leviCivitaConnection I M Z x (X x)) := by
    rw [show (fun y ↦ phiForm S y (Y y) (Z y)) = fun y ↦ ⟪S.φ y (Y y), Z y⟫ from
        funext fun y ↦ phiForm_apply S y (Y y) (Z y), hmc.mvfderiv_inner_eq X (mda hφY) (mda hZ)]
    dsimp only; rw [hcov_phi hY hv, inner_sub_left, real_inner_smul_left, S.inner_ξ_left, hw,
      mul_zero, sub_zero, phiForm_apply, phiForm_apply]
  have hcov_Q : leviCivitaConnection I M Q x (X x) =
      horizProj S x (leviCivitaConnection I M q x (X x)) - S.φ x (X x) - ⟪P x, X x⟫ • S.ξ x := by
    have hξx : leviCivitaConnection I M S.ξ x (X x) = S.φ x (X x) := by
      simpa using hsas.covDeriv_ξ x (X x)
    rw [show Q = q - S.ξ from rfl, hcov.sub (mda hq) (mda hξ) (Set.mem_univ x), sub_apply, hξx,
      sasakian_neg_one_covDeriv_cosymplecticGradQ hsas hp hξp, horizProj_apply, map_sub,
      map_smul, S.η_φ, S.η_ξ, smul_eq_mul, mul_one, zero_sub, neg_smul, sub_neg_eq_add,
      real_inner_comm (X x) (P x)]; module
  have hQ_eta : ∀ v : TangentSpace I x, S.η x v = 0 → ⟪Q x, v⟫ = ⟪q x, v⟫ := fun v hv' ↦ by
    change ⟪q x - S.ξ x, v⟫ = ⟪q x, v⟫; rw [inner_sub_left, S.inner_ξ_left, hv', sub_zero]
  have hQ_cov : ∀ {W : Π y : M, TangentSpace I y}, S.η x (W x) = 0 →
      ⟪leviCivitaConnection I M Q x (X x), W x⟫ =
        ⟪leviCivitaConnection I M q x (X x), W x⟫ - phiForm S x (X x) (W x) := fun hηW ↦ by
    rw [hcov_Q, inner_sub_left, inner_sub_left, real_inner_smul_left, S.inner_ξ_left, hηW,
      mul_zero, sub_zero, inner_horizProj_left, horizInner_apply, hηW, mul_zero, sub_zero,
      phiForm_apply]
  have ht12 {W₁ W₂ : Π y : M, TangentSpace I y} (hW₁ : CMDiff ∞ (T% W₁))
      (hW₂ : CMDiff ∞ (T% W₂)) (hη₂ : S.η x (W₂ x) = 0) :=
    (hleib (contMDiff_inner_bundle' hP hW₁) (hproj_cmd hW₂)).trans
      (by rw [hmc.mvfderiv_inner_eq X (mda hP) (mda hW₁), hcov_proj hW₂ hη₂])
  have ht45 {W₁ W₂ : Π y : M, TangentSpace I y} (hW₁ : CMDiff ∞ (T% W₁))
      (hW₂ : CMDiff ∞ (T% W₂)) (hη₂ : S.η x (W₂ x) = 0) :=
    (hleib (contMDiff_inner_bundle' hQ hW₁) (hφ_cmd hW₂)).trans
      (by rw [hmc.mvfderiv_inner_eq X (mda hQ) (mda hW₁), hcov_phi hW₂ hη₂])
  have ht3_cov := by
    have h := hleib hf3 hP; rw [hderiv_hi] at h
    rw [show horizInner S x (Y x) (Z x) • leviCivitaConnection I M P x (X x) =
      horizInner S x (Y x) (Z x) • (horizProj S x (leviCivitaConnection I M P x (X x)) +
        ⟪q x, X x⟫ • S.ξ x) from congrArg _ (by
      rw [horizProj_apply, sasakian_neg_one_covDeriv_mgradient_eta hsas hp hξp x (X x),
        sub_add_cancel])] at h
    exact h
  have ht6_cov := (hleib hf6 hQ).trans (by rw [hderiv_phi])
  let s1 := ht1.add_section ht2; let s2 := s1.sub_section ht3
  let s3 := s2.add_section ht4; let s4 := s3.add_section ht5
  rw [show (fun y ↦ A y (Z y) (Y y)) = t1 + t2 - t3 + t4 + t5 - t6 from funext fun y ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, t1, t2, t3, t4, t5, t6, A,
        cosymplecticAffineOneForm_apply],
    hcov.sub (mda s4) (mda ht6) (Set.mem_univ x), sub_apply,
    hcov.add (mda s3) (mda ht5) (Set.mem_univ x), add_apply,
    hcov.add (mda s2) (mda ht4) (Set.mem_univ x), add_apply,
    hcov.sub (mda s1) (mda ht3) (Set.mem_univ x), sub_apply,
    hcov.add (mda ht1) (mda ht2) (Set.mem_univ x), add_apply]
  dsimp only [t1, t2, t3, t4, t5, t6]
  rw [ht12 hZ hY hv, ht12 hY hZ hw, ht3_cov, ht45 hZ hY hv, ht45 hY hZ hw, ht6_cov]
  dsimp only
  rw [hQ_cov hw, hQ_cov hv, hcov_Q]
  simp only [A, cosymplecticAffineOneForm_apply, horizProj_apply, horizInner_apply, phiForm_apply,
    hQ_eta (Z x) hw, hQ_eta (Y x) hv, hv, hw, zero_mul, sub_zero, zero_smul]; module

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem cosymplecticAffineOneForm_quad_horiz
    (S : AlmostContactMetricStructure I M) (P q : Π y : M, TangentSpace I y) (x : M)
    (hηP : S.η x (P x) = 0) (hq : q x = S.φ x (P x))
    (u v w : TangentSpace I x) (hu : S.η x u = 0) (hv : S.η x v = 0) (hw : S.η x w = 0) :
    let Q := fun y ↦ q y - S.ξ y; let A := cosymplecticAffineOneForm S P Q
    A x (A x w v) u - A x (A x w u) v =
      (⟪P x, v⟫ * ⟪P x, w⟫ - ⟪q x, v⟫ * ⟪q x, w⟫ - ⟪P x, P x⟫ * ⟪v, w⟫) • u -
        (⟪P x, u⟫ * ⟪P x, w⟫ - ⟪q x, u⟫ * ⟪q x, w⟫ - ⟪P x, P x⟫ * ⟪u, w⟫) • v +
        (⟪P x, w⟫ * ⟪q x, v⟫ + ⟪P x, v⟫ * ⟪q x, w⟫ - ⟪P x, P x⟫ * phiForm S x v w) • S.φ x u -
        (⟪P x, w⟫ * ⟪q x, u⟫ + ⟪P x, u⟫ * ⟪q x, w⟫ - ⟪P x, P x⟫ * phiForm S x u w) • S.φ x v +
        (⟪P x, u⟫ * ⟪v, w⟫ - ⟪P x, v⟫ * ⟪u, w⟫ + 2 * ⟪q x, w⟫ * phiForm S x u v +
          ⟪q x, u⟫ * phiForm S x v w - ⟪q x, v⟫ * phiForm S x u w) • P x +
        (-(⟪q x, u⟫ * ⟪v, w⟫) + ⟪q x, v⟫ * ⟪u, w⟫ - 2 * ⟪P x, w⟫ * phiForm S x u v +
          ⟪P x, u⟫ * phiForm S x v w - ⟪P x, v⟫ * phiForm S x u w) • q x -
        phiForm S x v w • S.φ x u + phiForm S x u w • S.φ x v +
        (⟪P x, w⟫ * phiForm S x u v + ⟪P x, v⟫ * phiForm S x u w + ⟪v, w⟫ * ⟪q x, u⟫ +
          ⟪q x, w⟫ * ⟪u, v⟫ + ⟪q x, v⟫ * ⟪u, w⟫ - phiForm S x v w * ⟪P x, u⟫ -
          (⟪P x, w⟫ * phiForm S x v u + ⟪P x, u⟫ * phiForm S x v w + ⟪u, w⟫ * ⟪q x, v⟫ +
            ⟪q x, w⟫ * ⟪v, u⟫ + ⟪q x, u⟫ * ⟪v, w⟫ - phiForm S x u w * ⟪P x, v⟫)) • S.ξ x := by
  intro Q A
  have hηq : S.η x (q x) = 0 := by rw [hq, S.η_φ]
  have hPq : ⟪P x, q x⟫ = 0 := by rw [hq, real_inner_comm, S.inner_φ_self]
  have hqP : ⟪q x, P x⟫ = 0 := by rw [real_inner_comm, hPq]
  have hqq : ⟪q x, q x⟫ = ⟪P x, P x⟫ := by rw [hq, S.inner_φ_φ', hηP, mul_zero, sub_zero]
  have hφq : S.φ x (q x) = -P x := by rw [hq, S.φ_apply_φ, hηP, zero_smul, add_zero]
  have hPQ : ∀ z, S.η x z = 0 → ⟪Q x, z⟫ = ⟪q x, z⟫ := fun z hz ↦ by
    change ⟪q x - S.ξ x, z⟫ = ⟪q x, z⟫; rw [inner_sub_left, S.inner_ξ_left, hz, sub_zero]
  have hPφ : ∀ z, ⟪P x, S.φ x z⟫ = -⟪q x, z⟫ := fun z ↦ by rw [S.inner_φ_right, ← hq]
  have hqφ : ∀ z, ⟪q x, S.φ x z⟫ = ⟪P x, z⟫ := fun z ↦ by
    rw [S.inner_φ_right, hφq, inner_neg_left, neg_neg]
  have hηQ : S.η x (Q x) = -1 := by change S.η x (q x - S.ξ x) = -1; simp [hηq, S.η_ξ]
  have hPξ : ⟪P x, S.ξ x⟫ = 0 := by rw [S.inner_ξ_right, hηP]
  have hφ2 : ∀ a, S.η x a = 0 → S.φ x (S.φ x a) = -a := fun a ha ↦ by
    rw [S.φ_apply_φ, ha, zero_smul, add_zero]
  have hphi_skew : ∀ a b, phiForm S x a b = -phiForm S x b a := fun a b ↦ by
    rw [phiForm_apply, phiForm_apply, S.inner_φ_left, real_inner_comm]
  have hA1 : ∀ a b, S.η x a = 0 → S.η x b = 0 → A x a b = (⟪P x, a⟫ • b + ⟪P x, b⟫ • a -
      ⟪b, a⟫ • P x + ⟪q x, a⟫ • S.φ x b + ⟪q x, b⟫ • S.φ x a - phiForm S x b a • q x) +
      phiForm S x b a • S.ξ x := fun a b ha hb ↦ by
    simp only [A, cosymplecticAffineOneForm_apply, horizProj_apply, horizInner_apply, ha, hb,
      zero_smul, sub_zero, mul_zero, hPQ a ha, hPQ b hb, Q]; module
  have hA_xi_r : ∀ b, S.η x b = 0 → A x (S.ξ x) b = -S.φ x b := fun b hb ↦ by
    simp only [A, cosymplecticAffineOneForm_apply, hPξ, zero_smul, horizProj_apply, S.η_ξ,
      one_smul, sub_self, smul_zero, add_zero, horizInner_apply, hb, S.inner_ξ_right, mul_one,
      sub_zero, S.φ_ξ, phiForm_apply, hηQ, S.η_φ]; module
  have hA_aux : ∀ a b c, S.η x a = 0 → S.η x b = 0 → S.η x c = 0 → A x (A x c b) a =
      (2 * ⟪P x, c⟫ * ⟪P x, b⟫ - 2 * ⟪q x, c⟫ * ⟪q x, b⟫ - ⟪P x, P x⟫ * ⟪b, c⟫) • a +
        (⟪P x, a⟫ * ⟪P x, c⟫ - ⟪q x, a⟫ * ⟪q x, c⟫) • b +
        (⟪P x, a⟫ * ⟪P x, b⟫ - ⟪q x, a⟫ * ⟪q x, b⟫) • c +
        (2 * ⟪P x, c⟫ * ⟪q x, b⟫ + 2 * ⟪P x, b⟫ * ⟪q x, c⟫ - ⟪P x, P x⟫ * phiForm S x b c) •
          S.φ x a + (⟪P x, a⟫ * ⟪q x, c⟫ + ⟪q x, a⟫ * ⟪P x, c⟫) • S.φ x b +
        (⟪P x, a⟫ * ⟪q x, b⟫ + ⟪q x, a⟫ * ⟪P x, b⟫) • S.φ x c +
        (-(⟪P x, c⟫ * ⟪a, b⟫) - ⟪P x, b⟫ * ⟪a, c⟫ + ⟪q x, c⟫ * phiForm S x a b +
          ⟪q x, b⟫ * phiForm S x a c + 2 * ⟪q x, a⟫ * phiForm S x b c) • P x +
        (-(⟪P x, a⟫ * phiForm S x b c) - 2 * ⟪q x, a⟫ * ⟪b, c⟫ - ⟪P x, c⟫ * phiForm S x a b -
          ⟪P x, b⟫ * phiForm S x a c - ⟪q x, c⟫ * ⟪a, b⟫ - ⟪q x, b⟫ * ⟪a, c⟫ +
          phiForm S x b c * ⟪P x, a⟫) • q x - phiForm S x b c • S.φ x a +
        (⟪P x, c⟫ * phiForm S x a b + ⟪P x, b⟫ * phiForm S x a c + ⟪b, c⟫ * ⟪q x, a⟫ +
          ⟪q x, c⟫ * ⟪a, b⟫ + ⟪q x, b⟫ * ⟪a, c⟫ - phiForm S x b c * ⟪P x, a⟫) • S.ξ x := by
    intro a b c ha hb hc
    let X₀ := ⟪P x, c⟫ • b + ⟪P x, b⟫ • c - ⟪b, c⟫ • P x +
      ⟪q x, c⟫ • S.φ x b + ⟪q x, b⟫ • S.φ x c - phiForm S x b c • q x
    have hηX₀ : S.η x X₀ = 0 := by simp [X₀, hb, hc, hηP, hηq, S.η_φ]
    rw [hA1 c b hc hb, map_add, add_apply, map_smul, smul_apply, hA_xi_r a ha, hA1 X₀ a hηX₀ ha]
    have hφX₀ : S.φ x X₀ = ⟪P x, c⟫ • S.φ x b + ⟪P x, b⟫ • S.φ x c - ⟪b, c⟫ • q x -
        ⟪q x, c⟫ • b - ⟪q x, b⟫ • c + phiForm S x b c • P x := by
      simp only [X₀, map_add, map_sub, map_smul, ← hq, hφ2 b hb, hφ2 c hc, hφq]; module
    have haφ : ∀ z, ⟪a, S.φ x z⟫ = -phiForm S x a z := fun z ↦ by
      rw [phiForm_apply, S.inner_φ_right]
    rw [show ⟪P x, X₀⟫ = 2 * ⟪P x, c⟫ * ⟪P x, b⟫ - 2 * ⟪q x, c⟫ * ⟪q x, b⟫ -
          ⟪P x, P x⟫ * ⟪b, c⟫ by
        simp only [X₀, inner_add_right, inner_sub_right, real_inner_smul_right, hPφ, hPq]; ring,
      show ⟪q x, X₀⟫ = 2 * ⟪P x, c⟫ * ⟪q x, b⟫ + 2 * ⟪P x, b⟫ * ⟪q x, c⟫ -
          ⟪P x, P x⟫ * phiForm S x b c by
        simp only [X₀, inner_add_right, inner_sub_right, real_inner_smul_right, hqφ, hqP, hqq]
        ring,
      show ⟪a, X₀⟫ = ⟪P x, c⟫ * ⟪a, b⟫ + ⟪P x, b⟫ * ⟪a, c⟫ - ⟪b, c⟫ * ⟪P x, a⟫ -
          ⟪q x, c⟫ * phiForm S x a b - ⟪q x, b⟫ * phiForm S x a c - phiForm S x b c * ⟪q x, a⟫ by
        simp only [X₀, inner_add_right, inner_sub_right, real_inner_smul_right,
          real_inner_comm a (P x), real_inner_comm a (q x), haφ]; ring,
      show phiForm S x a X₀ = ⟪P x, c⟫ * phiForm S x a b + ⟪P x, b⟫ * phiForm S x a c +
          ⟪b, c⟫ * ⟪q x, a⟫ + ⟪q x, c⟫ * ⟪a, b⟫ + ⟪q x, b⟫ * ⟪a, c⟫ -
          phiForm S x b c * ⟪P x, a⟫ by
        rw [phiForm_apply, S.inner_φ_left, hφX₀]
        simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
          real_inner_comm a (P x), real_inner_comm a (q x), haφ]; ring, hφX₀]
    dsimp only [X₀]; module
  rw [hA_aux u v w hu hv hw, hA_aux v u w hv hu hw, real_inner_comm v u, hphi_skew v u]; module

/-- Horizontal curvature tensor of `contactConformalConnection S p` (`u, v, w` horizontal) on a
Sasakian manifold in Yano's `IsAlphaSasakian (-1)` convention with `L_ξ p = 0`. -/
theorem curvatureTensor_contactConformalConnection_horiz
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ y : M, mvfderiv I p y (S.ξ y) = 0)
    (x : M) (u v w : TangentSpace I x) (hu : S.η x u = 0) (hv : S.η x v = 0) (hw : S.η x w = 0) :
    let _ := contMDiffCovariantDerivative_contactConformalConnection S hp
    (contactConformalConnection S p).curvatureTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w -
        (conformalP2 S p x v w • u - conformalP2 S p x u w • v +
          ⟪v, w⟫ • horizProj S x (conformalPOp S p x u) -
          ⟪u, w⟫ • horizProj S x (conformalPOp S p x v)) -
        (conformalQ2 S p x v w • S.φ x u - conformalQ2 S p x u w • S.φ x v +
          phiForm S x v w • horizProj S x (conformalQOp S p x u) -
          phiForm S x u w • horizProj S x (conformalQOp S p x v)) -
        conformalAlpha S p x u v • S.φ x w -
        phiForm S x u v • conformalBetaOp S p x w +
        (phiForm S x v w • S.φ x u - phiForm S x u w • S.φ x v -
          2 • (phiForm S x u v • S.φ x w)) := by
  dsimp only; let _ := contMDiffCovariantDerivative_contactConformalConnection S hp
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, hZw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  let P := mgradient I p; let q := cosymplecticGradQ S p; let Q := fun y ↦ q y - S.ξ y
  let A := cosymplecticAffineOneForm S P Q
  have hP := contMDiff_mgradient_infty' hp; have hq := contMDiff_cosymplecticGradQ' S hp
  have hQ : CMDiff ∞ (T% Q) := hq.sub_section (S.contMDiff_ξ.congr fun y ↦ by simp [S.ξ_def])
  have mda {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) :=
    (hW.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hXZ := mda (CovariantDerivative.contMDiff_apply (leviCivitaConnection I M) hX
    (by simpa using hZ))
  have hYZ := mda (CovariantDerivative.contMDiff_apply (leviCivitaConnection I M) hY
    (by simpa using hZ))
  have hAX := mda (contMDiff_cosymplecticAffineOneForm_apply' S hP hQ hZ hX)
  have hAY := mda (contMDiff_cosymplecticAffineOneForm_apply' S hP hQ hZ hY)
  rw [← hXu, ← hYv, ← hZw, (contactConformalConnection S p).curvatureTensor_apply x hX hY hZ,
    show contactConformalConnection S p = (leviCivitaConnection I M).addOneForm A by
      rw [contactConformalConnection_def, cosymplecticAffineConnection_def],
    CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero _
      (torsion_leviCivitaConnection_eq_zero I (M := M)) A (mda hX) (mda hY) hXZ hYZ hAX hAY,
    ← (leviCivitaConnection I M).curvatureTensor_apply x hX hY hZ,
    covDeriv_cosymplecticAffineOneForm_horiz hsas hp hξp hX hY hZ
      (by simpa [hYv] using hv) (by simpa [hZw] using hw),
    covDeriv_cosymplecticAffineOneForm_horiz hsas hp hξp hY hX hZ
      (by simpa [hXu] using hu) (by simpa [hZw] using hw), hXu, hYv, hZw,
    cosymplecticAffineOneForm_quad_horiz S P q x (eta_mgradient_eq_zero S hξp x)
      (cosymplecticGradQ_apply S p x) u v w hu hv hw]
  have hhes : ∀ a b, ⟪leviCivitaConnection I M P x a, b⟫ =
      ⟪leviCivitaConnection I M P x b, a⟫ := fun a b ↦ by
    rw [← hessian_def, ← hessian_def, hessian_symm x (hp.contMDiffAt.of_le (by simp)) a b]
  have hφ_skew : phiForm S x v u = -phiForm S x u v := by
    rw [phiForm_apply, phiForm_apply, S.inner_φ_left, real_inner_comm]
  have hηP := eta_mgradient_eq_zero S hξp x
  have hηq : S.η x (cosymplecticGradQ S p x) = 0 := by rw [cosymplecticGradQ_apply, S.η_φ]
  have hP2 : ∀ e, S.η x e = 0 → conformalP2 S p x e w = ⟪leviCivitaConnection I M P x e, w⟫ -
      ⟪P x, e⟫ * ⟪P x, w⟫ + ⟪q x, e⟫ * ⟪q x, w⟫ + (1 / 2 : ℝ) * ⟪P x, P x⟫ * ⟪e, w⟫ :=
    fun _ he ↦ by
      simp only [P, q, conformalP2_def, hessian_def, conformalLambda_apply, horizInner_apply,
        he, hw, mul_zero, sub_zero]
  have hQ2 : ∀ e, conformalQ2 S p x e w = ⟪leviCivitaConnection I M q x e, w⟫ -
      ⟪P x, e⟫ * ⟪q x, w⟫ - ⟪P x, w⟫ * ⟪q x, e⟫ + (1 / 2 : ℝ) * ⟪P x, P x⟫ * phiForm S x e w :=
    fun _ ↦ by rw [conformalQ2_def, conformalLambda_apply]
  have hPOp : ∀ e, S.η x e = 0 → horizProj S x (conformalPOp S p x e) =
      horizProj S x (leviCivitaConnection I M P x e) - ⟪P x, e⟫ • P x + ⟪q x, e⟫ • q x +
        ((1 / 2 : ℝ) * ⟪P x, P x⟫) • e := fun _ he ↦ by
    simp only [P, q, conformalPOp_def, conformalLambda_apply, horizProj_apply, map_add, map_sub,
      map_smul, smul_eq_mul, he, hηP, hηq, mul_zero, sub_zero, zero_smul, add_zero]
    module
  have hQOp : ∀ e, horizProj S x (conformalQOp S p x e) =
      horizProj S x (leviCivitaConnection I M q x e) - ⟪P x, e⟫ • q x - ⟪q x, e⟫ • P x +
        ((1 / 2 : ℝ) * ⟪P x, P x⟫) • S.φ x e := fun _ ↦ by
    simp only [P, q, conformalQOp_def, conformalLambda_apply, horizProj_apply, map_add, map_sub,
      map_smul, smul_eq_mul, S.η_φ, hηP, hηq, mul_zero, sub_zero, add_zero]
    module
  rw [hP2 v hv, hP2 u hu, hQ2 v, hQ2 u, hPOp u hu, hPOp v hv, hQOp u, hQOp v, conformalAlpha_apply,
    conformalBetaOp_apply, hhes u w, hhes v w, hhes u v, hφ_skew, real_inner_comm v u]; module

end ContactConformalCurvature

end Papers.arxiv_2105_09231

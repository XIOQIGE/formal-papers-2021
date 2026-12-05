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

public import PaperLib.Geometry.Complex.RiemannianSurface
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import Papers.arxiv_2105_09231.Defs
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# Cosymplectic Manifolds and Cosymplectic Bochner Curvature Tensor (Section 2)

Formalization of Section 2 (`lines 284–395`) of `arXiv:2105.09231v1`:
1. Section 2.1: almost contact metric structure identities (`phiForm`, `horizProj`, `horizInner`)
   and covariant/exterior characterizations of cosymplectic manifolds (`∇φ = 0`, `∇ξ = 0`,
   `∇η = 0`, closure of `η` and `Φ`, and `(∇φ = 0 ∧ ∇ξ = 0) ↔ IsCosymplectic`).
2. Levi-Civita curvature and Ricci tensor symmetries on cosymplectic manifolds (`R(u,v)ξ = 0`,
   `Rm` vanishing on `ξ`, `R(u,v)(φ w) = φ(R(u,v) w)`, `Ric(·, ξ) = 0`, `φ`-invariance of `Ric`).
3. Section 2.2: identities for Eum's cosymplectic Bochner tensors `L`, `M`, `B` (including
   `trace_cosymplecticBochnerL` and all seven displayed Bochner tensor identities).
4. Canonical flat cosymplectic models `standardCosymplecticOdd m` on
   `EuclideanSpace ℝ (Fin (2 * m + 1))` and a curved 7-dimensional (`m = 3`) cosymplectic witness
   on `S² × ℝ⁵` with nonzero Bochner curvature tensor.

## Source correspondence

- `main.tex` (`arXiv:2105.09231v1`), Section 2 (lines 284–395),
  Equations `\label{eq-1}`–`\label{eq-3}` and `\label{eq-Boc}`.

## Formalization notes

None for Section 2; proved entirely under standard Lean axioms.
-/

public section

open Bundle CovariantDerivative Metric TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2105_09231

/-! ### Section 2.1: Almost Contact Metric Tensors and Cosymplectic Characterizations -/

section AlmostContactIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

theorem phiForm_swap (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) : phiForm S x u v = -phiForm S x v u := by
  rw [phiForm_apply, phiForm_apply, S.inner_φ_left, real_inner_comm]

theorem phiForm_self (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    phiForm S x u u = 0 := by
  rw [phiForm_apply, S.inner_φ_self]

theorem phiForm_xi_left (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    phiForm S x (S.ξ x) u = 0 := by
  rw [phiForm_apply, S.φ_ξ, inner_zero_left]

theorem phiForm_xi_right (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    phiForm S x u (S.ξ x) = 0 := by
  rw [phiForm_apply, S.inner_ξ_right, S.η_φ]

theorem phiForm_phi_phi (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) : phiForm S x (S.φ x u) (S.φ x v) = phiForm S x u v := by
  rw [phiForm_apply, phiForm_apply, S.inner_φ_φ', S.η_φ, zero_mul, sub_zero, S.inner_φ_left,
    real_inner_comm, S.inner_φ_left]

theorem horizProj_xi (S : AlmostContactMetricStructure I M) (x : M) :
    horizProj S x (S.ξ x) = 0 := by
  rw [horizProj_apply, S.η_ξ, one_smul, sub_self]

theorem horizProj_horizProj (S : AlmostContactMetricStructure I M) (x : M)
    (u : TangentSpace I x) : horizProj S x (horizProj S x u) = horizProj S x u := by
  rw [horizProj_apply, horizProj_apply, map_sub, map_smul, S.η_ξ, smul_eq_mul, mul_one,
    sub_self, zero_smul, sub_zero]

theorem horizProj_phi (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    horizProj S x (S.φ x u) = S.φ x u := by
  rw [horizProj_apply, S.η_φ, zero_smul, sub_zero]

theorem inner_horizProj_left (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) : ⟪horizProj S x u, v⟫ = horizInner S x u v := by
  rw [horizProj_apply, horizInner_apply, inner_sub_left, real_inner_smul_left, S.inner_ξ_left]

theorem inner_horizProj_right (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) : ⟪u, horizProj S x v⟫ = horizInner S x u v := by
  rw [horizProj_apply, horizInner_apply, inner_sub_right, real_inner_smul_right, S.inner_ξ_right,
    mul_comm]

theorem horizInner_comm (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) : horizInner S x u v = horizInner S x v u := by
  rw [horizInner_apply, horizInner_apply, real_inner_comm, mul_comm]

theorem horizInner_xi_left (S : AlmostContactMetricStructure I M) (x : M)
    (u : TangentSpace I x) : horizInner S x (S.ξ x) u = 0 := by
  rw [horizInner_apply, S.inner_ξ_left, S.η_ξ, one_mul, sub_self]

theorem horizInner_xi_right (S : AlmostContactMetricStructure I M) (x : M)
    (u : TangentSpace I x) : horizInner S x u (S.ξ x) = 0 := by
  rw [horizInner_comm, horizInner_xi_left]

theorem horizInner_phi_phi (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) :
    horizInner S x (S.φ x u) (S.φ x v) = horizInner S x u v := by
  rw [horizInner_apply, S.η_φ, S.η_φ, zero_mul, sub_zero, S.inner_φ_φ', horizInner_apply]

theorem horizInner_phi_left (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) : horizInner S x (S.φ x u) v = phiForm S x u v := by
  rw [horizInner_apply, S.η_φ, zero_mul, sub_zero, phiForm_apply]

theorem horizInner_phi_right (S : AlmostContactMetricStructure I M) (x : M)
    (u v : TangentSpace I x) : horizInner S x u (S.φ x v) = -phiForm S x u v := by
  rw [horizInner_apply, S.η_φ, mul_zero, sub_zero, S.inner_φ_right, phiForm_apply]

private theorem phiForm_phi_right {S : AlmostContactMetricStructure I M} (x : M)
    (a b : TangentSpace I x) : phiForm S x a (S.φ x b) = horizInner S x a b := by
  rw [phiForm_apply, S.inner_φ_right, ← phiForm_apply, ← horizInner_phi_left, S.φ_apply_φ,
    horizInner_apply, inner_add_left, inner_neg_left, real_inner_smul_left, S.inner_ξ_left,
    map_add, map_neg, map_smul, S.η_ξ, smul_eq_mul, mul_one, neg_add_cancel, zero_mul,
    sub_zero, horizInner_apply]
  ring

private theorem sum_eta_sq {S : AlmostContactMetricStructure I M} {x : M}
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i : ι, S.η x (b i) * S.η x (b i) = 1 := by
  have hsum := b.sum_inner_mul_inner (S.ξ x) (S.ξ x)
  simpa only [S.inner_ξ_left, S.inner_ξ_right, S.inner_ξ_ξ, S.η_ξ] using hsum

end AlmostContactIdentities

section CosymplecticChar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

theorem isCosymplectic_covDerivPhi_eq_zero {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) : S.covDerivPhi X Y x = 0 :=
  (AlmostContactMetricStructure.isCosymplectic_iff S).mp hS hX hY x

theorem isCosymplectic_covDeriv_xi_eq_zero [T2Space M] {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M S.ξ x u = 0 := by
  simpa using hS.covDeriv_ξ x u

theorem isCosymplectic_covDerivEta_eq_zero [T2Space M] {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x = 0 := by
  simpa using hS.covDerivEta_eq X hY x

theorem isCosymplectic_iff_covDerivPhi_and_covDeriv_xi [T2Space M]
    (S : AlmostContactMetricStructure I M) :
    S.IsCosymplectic ↔
      (∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.covDerivPhi X Y x = 0) ∧
      (∀ (x : M) (u : TangentSpace I x), leviCivitaConnection I M S.ξ x u = 0) :=
  ⟨fun hS ↦ ⟨fun _ _ hX hY x ↦ isCosymplectic_covDerivPhi_eq_zero hS hX hY x,
      fun x u ↦ isCosymplectic_covDeriv_xi_eq_zero hS x u⟩,
   fun ⟨hφ, _⟩ ↦ (AlmostContactMetricStructure.isCosymplectic_iff S).mpr hφ⟩

theorem isCosymplectic_twoDEta_eq_zero [T2Space M] {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) : S.twoDEta X Y x = 0 := by
  rw [S.twoDEta_eq_covDerivEta hX hY x, isCosymplectic_covDerivEta_eq_zero hS X hY x,
    isCosymplectic_covDerivEta_eq_zero hS Y hX x, sub_zero]

theorem isCosymplectic_extDerivEta_eq_zero [T2Space M] {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) : S.extDerivEta X Y x = 0 := by
  rw [S.extDerivEta_def, isCosymplectic_twoDEta_eq_zero hS hX hY x, mul_zero]

/-- On a cosymplectic manifold, the exterior derivative `dΦ` of the fundamental `2`-form
`Φ(u, v) = ⟪u, φ v⟫` vanishes identically. -/
theorem isCosymplectic_extDerivPhi_eq_zero {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    mvfderiv I (fun y ↦ S.fundamentalForm y (Y y) (Z y)) x (X x) +
      mvfderiv I (fun y ↦ S.fundamentalForm y (Z y) (X y)) x (Y x) +
      mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (Y y)) x (Z x) -
      S.fundamentalForm x (mlieBracket I X Y x) (Z x) -
      S.fundamentalForm x (mlieBracket I Y Z x) (X x) -
      S.fundamentalForm x (mlieBracket I Z X x) (Y x) = 0 := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have htor := torsion_leviCivitaConnection_eq_zero I (M := M)
  have htf {U V : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) :
      mlieBracket I U V x =
        leviCivitaConnection I M V x (U x) - leviCivitaConnection I M U x (V x) :=
    ((leviCivitaConnection I M).torsion_eq_zero_iff.mp htor hU hV).symm
  have hmd {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) : MDiffAt (T% W) x :=
    hW.contMDiffAt.mdifferentiableAt (by simp)
  have hderiv {U V W : Π y : M, TangentSpace I y}
      (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W)) :
      mvfderiv I (fun y ↦ S.fundamentalForm y (V y) (W y)) x (U x) =
        ⟪leviCivitaConnection I M V x (U x), S.φ x (W x)⟫ +
          ⟪V x, S.φ x (leviCivitaConnection I M W x (U x))⟫ := by
    have hmv := hmc.mvfderiv_inner_eq U (hmd hV) (S.mdifferentiableAt_φ_apply hW x)
    have hφ0 := isCosymplectic_covDerivPhi_eq_zero hS hU hW x
    rw [AlmostContactMetricStructure.covDerivPhi_def, sub_eq_zero] at hφ0
    simpa only [AlmostContactMetricStructure.fundamentalForm_def, hφ0] using hmv
  have hs (a b : TangentSpace I x) : ⟪a, S.φ x b⟫ = -⟪b, S.φ x a⟫ := by
    rw [S.inner_φ_right, real_inner_comm]
  rw [hderiv hX hY hZ, hderiv hY hZ hX, hderiv hZ hX hY,
    htf (hmd hX) (hmd hY), htf (hmd hY) (hmd hZ), htf (hmd hZ) (hmd hX)]
  simp only [AlmostContactMetricStructure.fundamentalForm_def, inner_sub_left]
  rw [hs (Y x), hs (Z x), hs (X x)]
  ring

end CosymplecticChar

/-! ### Cosymplectic Levi-Civita Curvature and Ricci Identities -/

section CosymplecticCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

theorem isCosymplectic_curvatureTensor_xi_right {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.ξ x) = 0 := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have h1 : (fun y ↦ leviCivitaConnection I M (fun z ↦ (S.toAlmostContact z).ξ) y (Y y)) = 0 :=
    funext fun y ↦ isCosymplectic_covDeriv_xi_eq_zero hS y (Y y)
  have h2 : (fun y ↦ leviCivitaConnection I M (fun z ↦ (S.toAlmostContact z).ξ) y (X y)) = 0 :=
    funext fun y ↦ isCosymplectic_covDeriv_xi_eq_zero hS y (X y)
  have hξ : S.ξ = fun y ↦ (S.toAlmostContact y).ξ := rfl
  rw [← hXu, ← hYv, hξ, (leviCivitaConnection I M).curvatureTensor_apply x hX hY S.contMDiff_ξ,
    curvatureOperator_apply]
  change leviCivitaConnection I M
      (fun y ↦ leviCivitaConnection I M (fun z ↦ (S.toAlmostContact z).ξ) y (Y y)) x (X x) -
      leviCivitaConnection I M
        (fun y ↦ leviCivitaConnection I M (fun z ↦ (S.toAlmostContact z).ξ) y (X y)) x (Y x) -
      leviCivitaConnection I M S.ξ x (mlieBracket I X Y x) = 0
  rw [h1, h2, (leviCivitaConnection I M).zero,
    isCosymplectic_covDeriv_xi_eq_zero hS x (mlieBracket I X Y x)]
  simp

theorem isCosymplectic_riemannCurvatureTensor_xi_third {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (x : M) (u v z : TangentSpace I x) :
    (leviCivitaConnection I M).riemannCurvatureTensor x u v (S.ξ x) z = 0 := by
  rw [riemannCurvatureTensor_apply, isCosymplectic_curvatureTensor_xi_right hS, inner_zero_left]

theorem isCosymplectic_riemannCurvatureTensor_xi_fourth {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).riemannCurvatureTensor x u v w (S.ξ x) = 0 := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  rw [hmc.riemannCurvatureTensor_antisymm_last, isCosymplectic_riemannCurvatureTensor_xi_third hS,
    neg_zero]

theorem isCosymplectic_riemannCurvatureTensor_xi_first {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (x : M) (v w z : TangentSpace I x) :
    (leviCivitaConnection I M).riemannCurvatureTensor x (S.ξ x) v w z = 0 := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  rw [hmc.riemannCurvatureTensor_swap_pairs _ (torsion_leviCivitaConnection_eq_zero I),
    isCosymplectic_riemannCurvatureTensor_xi_third hS]

theorem isCosymplectic_riemannCurvatureTensor_xi_second {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (x : M) (u w z : TangentSpace I x) :
    (leviCivitaConnection I M).riemannCurvatureTensor x u (S.ξ x) w z = 0 := by
  rw [riemannCurvatureTensor_antisymm_first, isCosymplectic_riemannCurvatureTensor_xi_first hS,
    neg_zero]

theorem isCosymplectic_curvatureTensor_phi_right {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (S.φ x w) =
      S.φ x ((leviCivitaConnection I M).curvatureTensor x u v w) := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, hZw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hφZ : CMDiff ∞ (T% fun y ↦ S.φ y (Z y)) := S.contMDiff_φ_apply hZ
  have hpar (A B : Π y : M, TangentSpace I y) (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) y :
      leviCivitaConnection I M (fun z ↦ S.φ z (B z)) y (A y) =
        S.φ y (leviCivitaConnection I M B y (A y)) := by
    have h0 := isCosymplectic_covDerivPhi_eq_zero hS hA hB y
    rwa [AlmostContactMetricStructure.covDerivPhi_def, sub_eq_zero] at h0
  have h1 : (fun y ↦ leviCivitaConnection I M (fun z ↦ S.φ z (Z z)) y (Y y)) =
      fun y ↦ S.φ y (leviCivitaConnection I M Z y (Y y)) := funext (hpar Y Z hY hZ)
  have h2 : (fun y ↦ leviCivitaConnection I M (fun z ↦ S.φ z (Z z)) y (X y)) =
      fun y ↦ S.φ y (leviCivitaConnection I M Z y (X y)) := funext (hpar X Z hX hZ)
  rw [← hXu, ← hYv, ← hZw,
    (leviCivitaConnection I M).curvatureTensor_apply x hX hY hφZ,
    (leviCivitaConnection I M).curvatureTensor_apply x hX hY hZ,
    curvatureOperator_apply, curvatureOperator_apply, h1, h2,
    hpar X _ hX ((leviCivitaConnection I M).contMDiff_apply hY (by simpa using hZ)) x,
    hpar Y _ hY ((leviCivitaConnection I M).contMDiff_apply hX (by simpa using hZ)) x,
    hpar (mlieBracket I X Y) Z (contMDiff_mlieBracket hX hY) hZ x, map_sub, map_sub]

theorem isCosymplectic_riemannCurvatureTensor_phi_last {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (x : M) (u v w z : TangentSpace I x) :
    (leviCivitaConnection I M).riemannCurvatureTensor x u v (S.φ x w) (S.φ x z) =
      (leviCivitaConnection I M).riemannCurvatureTensor x u v w z := by
  have h4 := isCosymplectic_riemannCurvatureTensor_xi_fourth hS x u v w
  rw [riemannCurvatureTensor_apply, S.inner_ξ_right] at h4
  rw [riemannCurvatureTensor_apply, riemannCurvatureTensor_apply,
    isCosymplectic_curvatureTensor_phi_right hS, S.inner_φ_φ', h4, zero_mul, sub_zero]

theorem isCosymplectic_riemannCurvatureTensor_phi_first {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (x : M) (u v w z : TangentSpace I x) :
    (leviCivitaConnection I M).riemannCurvatureTensor x (S.φ x u) (S.φ x v) w z =
      (leviCivitaConnection I M).riemannCurvatureTensor x u v w z := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have htor := torsion_leviCivitaConnection_eq_zero I (M := M)
  rw [hmc.riemannCurvatureTensor_swap_pairs _ htor,
    isCosymplectic_riemannCurvatureTensor_phi_last hS,
    ← hmc.riemannCurvatureTensor_swap_pairs _ htor]

theorem isCosymplectic_riemannCurvatureTensor_phi_skew_last {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (x : M) (u v w z : TangentSpace I x) :
    (leviCivitaConnection I M).riemannCurvatureTensor x u v w (S.φ x z) =
      -(leviCivitaConnection I M).riemannCurvatureTensor x u v (S.φ x w) z := by
  rw [riemannCurvatureTensor_apply, riemannCurvatureTensor_apply, S.inner_φ_right,
    isCosymplectic_curvatureTensor_phi_right hS]

theorem isCosymplectic_ricciTensor_xi_right {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [ricciTensor_eq_sum_riemannCurvatureTensor _ x b]
  exact Finset.sum_eq_zero fun i _ ↦
    isCosymplectic_riemannCurvatureTensor_xi_third hS x (b i) u (b i)

theorem isCosymplectic_ricciTensor_xi_left {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (S.ξ x) u = 0 := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  rw [hmc.ricciTensor_comm _ (torsion_leviCivitaConnection_eq_zero I),
    isCosymplectic_ricciTensor_xi_right hS]

theorem isCosymplectic_ricciTensor_phi_phi {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (S.φ x u) (S.φ x v) =
      (leviCivitaConnection I M).ricciTensor x u v := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let R := (leviCivitaConnection I M).curvatureTensor x
  let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun w ↦ R w u v
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have htor := torsion_leviCivitaConnection_eq_zero I (M := M)
  have htr1 : (leviCivitaConnection I M).ricciTensor x u v =
      LinearMap.trace ℝ (TangentSpace I x) T := by
    rw [ricciTensor_eq_sum_inner _ x b, LinearMap.trace_eq_sum_inner T b]; rfl
  have htr2 : (leviCivitaConnection I M).ricciTensor x (S.φ x u) (S.φ x v) =
      LinearMap.trace ℝ (TangentSpace I x) (((-S.φ x).comp T).comp (S.φ x)) := by
    rw [ricciTensor_eq_sum_inner _ x b, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, T, inner_neg_right, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [real_inner_comm _ (b i), ← riemannCurvatureTensor_apply, S.inner_φ_right, neg_neg,
      real_inner_comm _ (S.φ x (b i)), ← riemannCurvatureTensor_apply]
    calc (leviCivitaConnection I M).riemannCurvatureTensor x (b i) (S.φ x u) (S.φ x v) (b i)
        = (leviCivitaConnection I M).riemannCurvatureTensor x (S.φ x v) (b i) (b i) (S.φ x u) :=
          hmc.riemannCurvatureTensor_swap_pairs _ htor x _ _ _ _
      _ = (leviCivitaConnection I M).riemannCurvatureTensor x (b i) (S.φ x v) (S.φ x (b i)) u := by
          rw [isCosymplectic_riemannCurvatureTensor_phi_skew_last hS,
            riemannCurvatureTensor_antisymm_first, neg_neg]
      _ = (leviCivitaConnection I M).riemannCurvatureTensor x (S.φ x (b i)) u (b i) (S.φ x v) :=
          hmc.riemannCurvatureTensor_swap_pairs _ htor x _ _ _ _
      _ = (leviCivitaConnection I M).riemannCurvatureTensor x (S.φ x (b i)) u v (S.φ x (b i)) := by
          rw [isCosymplectic_riemannCurvatureTensor_phi_skew_last hS,
            hmc.riemannCurvatureTensor_antisymm_last, neg_neg]
  have hcomp : ((S.φ x).comp ((-S.φ x).comp T)) = T := by
    ext w
    have hη : S.η x (T w) = 0 := by
      change S.η x (R w u v) = 0
      rw [← S.inner_ξ_right, ← riemannCurvatureTensor_apply]
      exact isCosymplectic_riemannCurvatureTensor_xi_fourth hS x w u v
    simp [LinearMap.comp_apply, LinearMap.neg_apply, S.φ_apply_φ, hη]
  rw [htr1, htr2]
  have htr_comm : LinearMap.trace ℝ (TangentSpace I x) (((-S.φ x).comp T).comp (S.φ x)) =
      LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp ((-S.φ x).comp T)) :=
    LinearMap.trace_mul_comm ℝ ((-S.φ x).comp T) (S.φ x)
  rw [htr_comm, hcomp]

theorem isCosymplectic_ricciTensor_phi_skew {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (S.φ x u) v =
      -(leviCivitaConnection I M).ricciTensor x u (S.φ x v) := by
  have h := isCosymplectic_ricciTensor_phi_phi hS x (S.φ x u) v
  rw [S.φ_apply_φ, map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply, map_smul,
    LinearMap.smul_apply, isCosymplectic_ricciTensor_xi_left hS, smul_zero, add_zero] at h
  linarith

end CosymplecticCurvature

/-! ### Section 2.2: Cosymplectic Bochner Curvature Tensor Identities -/

section BochnerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

theorem cosymplecticBochnerL_symm (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v : TangentSpace I x) :
    cosymplecticBochnerL S m x u v = cosymplecticBochnerL S m x v u := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  rw [cosymplecticBochnerL_def, cosymplecticBochnerL_def,
    hmc.ricciTensor_comm _ (torsion_leviCivitaConnection_eq_zero I), horizInner_comm]

theorem cosymplecticBochnerL_xi_right {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u : TangentSpace I x) :
    cosymplecticBochnerL S m x u (S.ξ x) = 0 := by
  rw [cosymplecticBochnerL_def, isCosymplectic_ricciTensor_xi_right hS, horizInner_xi_right,
    mul_zero, add_zero, mul_zero]

theorem cosymplecticBochnerL_xi_left {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u : TangentSpace I x) :
    cosymplecticBochnerL S m x (S.ξ x) u = 0 := by
  rw [cosymplecticBochnerL_symm, cosymplecticBochnerL_xi_right hS]

theorem cosymplecticBochnerL_phi_phi {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u v : TangentSpace I x) :
    cosymplecticBochnerL S m x (S.φ x u) (S.φ x v) = cosymplecticBochnerL S m x u v := by
  rw [cosymplecticBochnerL_def, cosymplecticBochnerL_def,
    isCosymplectic_ricciTensor_phi_phi hS, horizInner_phi_phi]

private theorem card_eq_dim {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {m : ℕ} (hdim : Module.finrank ℝ V = 2 * m + 1) :
    (Fintype.card ι : ℝ) = 2 * (m : ℝ) + 1 := by
  exact_mod_cast (Module.finrank_eq_card_basis b.toBasis).symm.trans hdim

theorem trace_cosymplecticBochnerL (S : AlmostContactMetricStructure I M) {m : ℕ}
    (hdim : Module.finrank ℝ E = 2 * m + 1) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, cosymplecticBochnerL S m x (b i) (b i) = cosymplecticBochnerScalarL I M m x := by
  have hcard := card_eq_dim b hdim
  have hH : ∑ i : ι, horizInner S x (b i) (b i) = 2 * (m : ℝ) := by
    simp only [horizInner_apply, real_inner_self_eq_norm_sq, b.norm_eq_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, sum_eta_sq b]
    ring
  have hK : ∑ i : ι, (leviCivitaConnection I M).ricciTensor x (b i) (b i) =
      (leviCivitaConnection I M).scalarCurvature x := (scalarCurvature_eq_sum _ x b).symm
  simp only [cosymplecticBochnerL_def, ← Finset.mul_sum, Finset.sum_add_distrib, hK, hH]
  rw [cosymplecticBochnerScalarL_def]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

theorem cosymplecticBochnerM_skew {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u v : TangentSpace I x) :
    cosymplecticBochnerM S m x u v = -cosymplecticBochnerM S m x v u := by
  rw [cosymplecticBochnerM_apply, cosymplecticBochnerM_apply]
  have h := cosymplecticBochnerL_phi_phi hS m x (S.φ x u) v
  rw [S.φ_apply_φ] at h
  have hlin : cosymplecticBochnerL S m x (-u + S.η x u • S.ξ x) (S.φ x v) =
      -cosymplecticBochnerL S m x u (S.φ x v) := by
    simp only [cosymplecticBochnerL_def, horizInner_apply, map_add, map_neg, map_smul,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      inner_add_left, inner_neg_left, real_inner_smul_left, S.inner_ξ_left, S.η_φ,
      sub_zero, smul_eq_mul, isCosymplectic_ricciTensor_xi_left hS, mul_zero, add_zero]
    ring
  rw [hlin, cosymplecticBochnerL_symm S m x (S.φ x u) v] at h
  linarith

theorem cosymplecticBochnerM_xi_right (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u : TangentSpace I x) : cosymplecticBochnerM S m x u (S.ξ x) = 0 := by
  rw [cosymplecticBochnerM_apply, S.φ_ξ, cosymplecticBochnerL_def, map_zero, horizInner_apply,
    inner_zero_right, map_zero, mul_zero, sub_zero, mul_zero, add_zero, mul_zero, neg_zero]

theorem cosymplecticBochnerM_xi_left {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u : TangentSpace I x) :
    cosymplecticBochnerM S m x (S.ξ x) u = 0 := by
  rw [cosymplecticBochnerM_skew hS, cosymplecticBochnerM_xi_right, neg_zero]

theorem cosymplecticBochnerM_phi_phi {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u v : TangentSpace I x) :
    cosymplecticBochnerM S m x (S.φ x u) (S.φ x v) = cosymplecticBochnerM S m x u v := by
  rw [cosymplecticBochnerM_apply, cosymplecticBochnerM_apply, cosymplecticBochnerL_phi_phi hS]

private theorem cosymplecticBochnerCov_eq (S : AlmostContactMetricStructure I M) (m : ℕ) (x : M)
    (u v w z : TangentSpace I x) :
    cosymplecticBochnerCov S m x u v w z =
      (leviCivitaConnection I M).riemannCurvatureTensor x u v w z +
        cosymplecticBochnerL S m x v w * horizInner S x u z -
        cosymplecticBochnerL S m x u w * horizInner S x v z +
        horizInner S x v w * cosymplecticBochnerL S m x u z -
        horizInner S x u w * cosymplecticBochnerL S m x v z +
        cosymplecticBochnerM S m x v w * phiForm S x u z -
        cosymplecticBochnerM S m x u w * phiForm S x v z +
        phiForm S x v w * cosymplecticBochnerM S m x u z -
        phiForm S x u w * cosymplecticBochnerM S m x v z -
        2 * (cosymplecticBochnerM S m x u v * phiForm S x w z +
          phiForm S x u v * cosymplecticBochnerM S m x w z) := by
  rw [cosymplecticBochnerCov_apply, cosymplecticBochnerTensor_def, riemannCurvatureTensor_apply]
  simp only [two_smul, inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_horizProj_left, inner_cosymplecticBochnerLOp_left, inner_cosymplecticBochnerMOp_left,
    phiForm_apply]
  ring

theorem cosymplecticBochnerTensor_antisymm {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u v w : TangentSpace I x) :
    cosymplecticBochnerTensor S m x u v w = -cosymplecticBochnerTensor S m x v u w := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_neg_left, ← cosymplecticBochnerCov_apply, ← cosymplecticBochnerCov_apply,
    cosymplecticBochnerCov_eq, cosymplecticBochnerCov_eq, riemannCurvatureTensor_antisymm_first,
    phiForm_swap S x v u, cosymplecticBochnerM_skew hS m x v u]
  ring

theorem cosymplecticBochnerTensor_bianchi {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u v w : TangentSpace I x) :
    cosymplecticBochnerTensor S m x u v w +
      cosymplecticBochnerTensor S m x v w u +
      cosymplecticBochnerTensor S m x w u v = 0 := by
  refine ext_inner_right ℝ fun z ↦ ?_
  simp only [inner_add_left, inner_zero_left, ← cosymplecticBochnerCov_apply,
    cosymplecticBochnerCov_eq]
  have htor := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hcy := (leviCivitaConnection I M).riemannCurvatureTensor_cyclic_eq_zero htor x u v w z
  rw [cosymplecticBochnerL_symm S m x v w, cosymplecticBochnerL_symm S m x w u,
    cosymplecticBochnerL_symm S m x u v, horizInner_comm S x v w, horizInner_comm S x w u,
    horizInner_comm S x u v, cosymplecticBochnerM_skew hS m x v u,
    cosymplecticBochnerM_skew hS m x w v, cosymplecticBochnerM_skew hS m x u w,
    phiForm_swap S x v u, phiForm_swap S x w v, phiForm_swap S x u w]
  linarith

theorem cosymplecticBochnerCov_antisymm_left {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u v w z : TangentSpace I x) :
    cosymplecticBochnerCov S m x u v w z = -cosymplecticBochnerCov S m x v u w z := by
  rw [cosymplecticBochnerCov_apply, cosymplecticBochnerTensor_antisymm hS, inner_neg_left,
    cosymplecticBochnerCov_apply]

theorem cosymplecticBochnerCov_antisymm_right {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u v w z : TangentSpace I x) :
    cosymplecticBochnerCov S m x u v w z = -cosymplecticBochnerCov S m x u v z w := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  rw [cosymplecticBochnerCov_eq, cosymplecticBochnerCov_eq,
    hmc.riemannCurvatureTensor_antisymm_last,
    cosymplecticBochnerL_symm S m x v z, cosymplecticBochnerL_symm S m x u z,
    horizInner_comm S x v z, horizInner_comm S x u z,
    cosymplecticBochnerM_skew hS m x v z, cosymplecticBochnerM_skew hS m x u z,
    cosymplecticBochnerM_skew hS m x z w, phiForm_swap S x v z, phiForm_swap S x u z,
    phiForm_swap S x z w]
  ring

theorem cosymplecticBochnerCov_swap_pairs {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u v w z : TangentSpace I x) :
    cosymplecticBochnerCov S m x u v w z = cosymplecticBochnerCov S m x w z u v := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  rw [cosymplecticBochnerCov_eq, cosymplecticBochnerCov_eq,
    hmc.riemannCurvatureTensor_swap_pairs _ (torsion_leviCivitaConnection_eq_zero I),
    cosymplecticBochnerL_symm S m x w u, cosymplecticBochnerL_symm S m x w v,
    cosymplecticBochnerL_symm S m x z u, cosymplecticBochnerL_symm S m x z v,
    horizInner_comm S x w u, horizInner_comm S x w v, horizInner_comm S x z u,
    horizInner_comm S x z v, cosymplecticBochnerM_skew hS m x w u,
    cosymplecticBochnerM_skew hS m x w v, cosymplecticBochnerM_skew hS m x z u,
    cosymplecticBochnerM_skew hS m x z v, cosymplecticBochnerM_skew hS m x w z,
    phiForm_swap S x w u, phiForm_swap S x w v, phiForm_swap S x z u, phiForm_swap S x z v,
    phiForm_swap S x w z]
  ring

@[simp]
theorem eta_cosymplecticBochnerTensor {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u v w : TangentSpace I x) :
    S.η x (cosymplecticBochnerTensor S m x u v w) = 0 := by
  rw [← S.inner_ξ_right, ← cosymplecticBochnerCov_apply, cosymplecticBochnerCov_eq,
    isCosymplectic_riemannCurvatureTensor_xi_fourth hS, horizInner_xi_right, horizInner_xi_right,
    cosymplecticBochnerL_xi_right hS, cosymplecticBochnerL_xi_right hS, phiForm_xi_right,
    phiForm_xi_right, phiForm_xi_right, cosymplecticBochnerM_xi_right,
    cosymplecticBochnerM_xi_right, cosymplecticBochnerM_xi_right]
  ring

theorem cosymplecticBochnerCov_xi_fourth {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u v w : TangentSpace I x) :
    cosymplecticBochnerCov S m x u v w (S.ξ x) = 0 := by
  rw [cosymplecticBochnerCov_apply, S.inner_ξ_right, eta_cosymplecticBochnerTensor hS]

theorem cosymplecticBochnerCov_xi_third {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u v z : TangentSpace I x) :
    cosymplecticBochnerCov S m x u v (S.ξ x) z = 0 := by
  rw [cosymplecticBochnerCov_antisymm_right hS, cosymplecticBochnerCov_xi_fourth hS, neg_zero]

theorem cosymplecticBochnerCov_xi_first {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (v w z : TangentSpace I x) :
    cosymplecticBochnerCov S m x (S.ξ x) v w z = 0 := by
  rw [cosymplecticBochnerCov_swap_pairs hS, cosymplecticBochnerCov_xi_third hS]

theorem cosymplecticBochnerCov_xi_second {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u w z : TangentSpace I x) :
    cosymplecticBochnerCov S m x u (S.ξ x) w z = 0 := by
  rw [cosymplecticBochnerCov_antisymm_left hS, cosymplecticBochnerCov_xi_first hS, neg_zero]

private theorem cosymplecticBochnerM_phi_right {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (a b : TangentSpace I x) :
    cosymplecticBochnerM S m x a (S.φ x b) = cosymplecticBochnerL S m x a b := by
  rw [cosymplecticBochnerM_apply, S.φ_apply_φ]
  simp only [cosymplecticBochnerL_def, horizInner_apply, map_add, map_neg, map_smul,
    inner_add_right, inner_neg_right, real_inner_smul_right, S.inner_ξ_right, S.η_ξ,
    smul_eq_mul, mul_one, isCosymplectic_ricciTensor_xi_right hS, mul_zero, add_zero]
  ring

theorem cosymplecticBochnerTensor_phi_right {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u v w : TangentSpace I x) :
    cosymplecticBochnerTensor S m x u v (S.φ x w) =
      S.φ x (cosymplecticBochnerTensor S m x u v w) := by
  refine ext_inner_right ℝ fun z ↦ ?_
  have hLφ (a b : TangentSpace I x) :
      cosymplecticBochnerL S m x a (S.φ x b) = -cosymplecticBochnerM S m x a b := by
    rw [cosymplecticBochnerM_apply, neg_neg]
  have hφL (a b : TangentSpace I x) :
      phiForm S x (S.φ x a) b = -horizInner S x a b := by
    rw [phiForm_swap, phiForm_phi_right, horizInner_comm]
  have hφM (a b : TangentSpace I x) :
      cosymplecticBochnerM S m x (S.φ x a) b = -cosymplecticBochnerL S m x a b := by
    rw [cosymplecticBochnerM_skew hS, cosymplecticBochnerM_phi_right hS, cosymplecticBochnerL_symm]
  rw [← cosymplecticBochnerCov_apply, cosymplecticBochnerCov_eq, S.inner_φ_left,
    ← cosymplecticBochnerCov_apply, cosymplecticBochnerCov_eq]
  have hRφ : (leviCivitaConnection I M).riemannCurvatureTensor x u v (S.φ x w) z =
      -(leviCivitaConnection I M).riemannCurvatureTensor x u v w (S.φ x z) := by
    rw [isCosymplectic_riemannCurvatureTensor_phi_skew_last hS, neg_neg]
  rw [hRφ, hLφ v w, hLφ u w, horizInner_phi_right S x v w, horizInner_phi_right S x u w,
    cosymplecticBochnerM_phi_right hS m x v w, cosymplecticBochnerM_phi_right hS m x u w,
    phiForm_phi_right x v w, phiForm_phi_right x u w, phiForm_phi_right x w z,
    cosymplecticBochnerM_phi_right hS m x w z, hLφ v z, hLφ u z, horizInner_phi_right S x v z,
    horizInner_phi_right S x u z, cosymplecticBochnerM_phi_right hS m x v z,
    cosymplecticBochnerM_phi_right hS m x u z, phiForm_phi_right x v z, phiForm_phi_right x u z,
    hφL w z, hφM w z]
  ring

theorem cosymplecticBochnerCov_phi_phi_right {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u v w z : TangentSpace I x) :
    cosymplecticBochnerCov S m x u v (S.φ x w) (S.φ x z) =
      cosymplecticBochnerCov S m x u v w z := by
  rw [cosymplecticBochnerCov_apply, cosymplecticBochnerCov_apply,
    cosymplecticBochnerTensor_phi_right hS, S.inner_φ_φ',
    eta_cosymplecticBochnerTensor hS, zero_mul, sub_zero]

theorem cosymplecticBochnerCov_phi_phi_left {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) (m : ℕ) (x : M) (u v w z : TangentSpace I x) :
    cosymplecticBochnerCov S m x (S.φ x u) (S.φ x v) w z =
      cosymplecticBochnerCov S m x u v w z := by
  rw [cosymplecticBochnerCov_swap_pairs hS, cosymplecticBochnerCov_phi_phi_right hS,
    ← cosymplecticBochnerCov_swap_pairs hS]

theorem sum_cosymplecticBochnerCov_phi {S : AlmostContactMetricStructure I M}
    (hS : S.IsCosymplectic) {m : ℕ} (hdim : Module.finrank ℝ E = 2 * m + 1) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    ∑ i, cosymplecticBochnerCov S m x u v (S.φ x (b i)) (b i) = 0 := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have htor := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hcard := card_eq_dim b hdim
  have hη := sum_eta_sq (S := S) b
  have hsum_inner (a c : TangentSpace I x) : ∑ i : ι, ⟪a, b i⟫ * ⟪b i, c⟫ = ⟪a, c⟫ :=
    b.sum_inner_mul_inner a c
  have hRm : ∑ i : ι, (leviCivitaConnection I M).riemannCurvatureTensor x u v (S.φ x (b i)) (b i) =
      -2 * (leviCivitaConnection I M).ricciTensor x u (S.φ x v) := by
    have h1 (i : ι) :
        (leviCivitaConnection I M).riemannCurvatureTensor x u v (S.φ x (b i)) (b i) =
          -(leviCivitaConnection I M).riemannCurvatureTensor x (b i) u (S.φ x v) (b i) +
            (leviCivitaConnection I M).riemannCurvatureTensor x (b i) v (S.φ x u) (b i) := by
      have hcy := (leviCivitaConnection I M).riemannCurvatureTensor_cyclic_eq_zero htor x
        (S.φ x (b i)) (b i) u v
      rw [hmc.riemannCurvatureTensor_swap_pairs _ htor x u v (S.φ x (b i)) (b i)]
      have ha : (leviCivitaConnection I M).riemannCurvatureTensor x (b i) u (S.φ x (b i)) v =
          (leviCivitaConnection I M).riemannCurvatureTensor x (b i) u (S.φ x v) (b i) := by
        rw [← neg_inj, ← isCosymplectic_riemannCurvatureTensor_phi_skew_last hS x (b i) u (b i) v,
          hmc.riemannCurvatureTensor_antisymm_last]
      have hb : (leviCivitaConnection I M).riemannCurvatureTensor x u (S.φ x (b i)) (b i) v =
          -(leviCivitaConnection I M).riemannCurvatureTensor x (b i) v (S.φ x u) (b i) := by
        rw [hmc.riemannCurvatureTensor_swap_pairs _ htor x u (S.φ x (b i)) (b i) v,
          isCosymplectic_riemannCurvatureTensor_phi_skew_last hS x (b i) v u (b i)]
      linarith
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← ricciTensor_eq_sum_riemannCurvatureTensor _ x b,
      ← ricciTensor_eq_sum_riemannCurvatureTensor _ x b,
      hmc.ricciTensor_comm _ htor x v (S.φ x u),
      isCosymplectic_ricciTensor_phi_skew hS x u v]
    ring
  have htrM : ∑ i : ι, cosymplecticBochnerM S m x (S.φ x (b i)) (b i) =
      -cosymplecticBochnerScalarL I M m x := by
    have h1 (i : ι) : cosymplecticBochnerM S m x (S.φ x (b i)) (b i) =
        -cosymplecticBochnerL S m x (b i) (b i) := by
      rw [cosymplecticBochnerM_apply, cosymplecticBochnerL_phi_phi hS]
    simp_rw [h1, Finset.sum_neg_distrib, trace_cosymplecticBochnerL S hdim x b]
  have htrPhi : ∑ i : ι, phiForm S x (S.φ x (b i)) (b i) = -2 * (m : ℝ) := by
    have h1 (i : ι) : phiForm S x (S.φ x (b i)) (b i) =
        -⟪b i, b i⟫ + S.η x (b i) * S.η x (b i) := by
      rw [phiForm_apply, S.φ_apply_φ, inner_add_left, inner_neg_left, real_inner_smul_left,
        S.inner_ξ_left]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib, real_inner_self_eq_norm_sq,
      b.norm_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, hη]
    ring
  have hsum_L (a c : TangentSpace I x) :
      ∑ i : ι, ⟪a, b i⟫ * cosymplecticBochnerL S m x c (b i) = cosymplecticBochnerL S m x c a := by
    have h1 (i : ι) : ⟪a, b i⟫ * cosymplecticBochnerL S m x c (b i) =
        ⟪a, b i⟫ * ⟪b i, cosymplecticBochnerLOp S m x c⟫ := by
      rw [← inner_cosymplecticBochnerLOp_left, real_inner_comm (cosymplecticBochnerLOp S m x c)]
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, hsum_inner,
      real_inner_comm (cosymplecticBochnerLOp S m x c) a, inner_cosymplecticBochnerLOp_left]
  have hsum_M (a c : TangentSpace I x) :
      ∑ i : ι, ⟪a, b i⟫ * cosymplecticBochnerM S m x c (b i) = cosymplecticBochnerM S m x c a := by
    have h1 (i : ι) : ⟪a, b i⟫ * cosymplecticBochnerM S m x c (b i) =
        ⟪a, b i⟫ * ⟪b i, cosymplecticBochnerMOp S m x c⟫ := by
      rw [← inner_cosymplecticBochnerMOp_left, real_inner_comm (cosymplecticBochnerMOp S m x c)]
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, hsum_inner,
      real_inner_comm (cosymplecticBochnerMOp S m x c) a, inner_cosymplecticBochnerMOp_left]
  have hc1 (a c : TangentSpace I x) :
      ∑ i : ι, cosymplecticBochnerL S m x c (S.φ x (b i)) * horizInner S x a (b i) =
        -cosymplecticBochnerM S m x c a := by
    have h1 (i : ι) : cosymplecticBochnerL S m x c (S.φ x (b i)) * horizInner S x a (b i) =
        -(⟪horizProj S x a, b i⟫ * cosymplecticBochnerM S m x c (b i)) := by
      rw [inner_horizProj_left, cosymplecticBochnerM_apply]; ring
    simp_rw [h1, Finset.sum_neg_distrib, hsum_M, cosymplecticBochnerM_apply, horizProj_apply]
    simp only [cosymplecticBochnerL_def, horizInner_apply, map_sub, map_smul, S.φ_ξ, smul_zero,
      sub_zero]
  have hc2 (a c : TangentSpace I x) :
      ∑ i : ι, horizInner S x c (S.φ x (b i)) * cosymplecticBochnerL S m x a (b i) =
        cosymplecticBochnerM S m x a c := by
    have h1 (i : ι) : horizInner S x c (S.φ x (b i)) * cosymplecticBochnerL S m x a (b i) =
        -(⟪S.φ x c, b i⟫ * cosymplecticBochnerL S m x a (b i)) := by
      rw [horizInner_phi_right, phiForm_apply, S.inner_φ_left]; ring
    simp_rw [h1, Finset.sum_neg_distrib, hsum_L, cosymplecticBochnerM_apply]
  have hc3 (a c : TangentSpace I x) :
      ∑ i : ι, cosymplecticBochnerM S m x c (S.φ x (b i)) * phiForm S x a (b i) =
        -cosymplecticBochnerM S m x c a := by
    have h1 (i : ι) : cosymplecticBochnerM S m x c (S.φ x (b i)) * phiForm S x a (b i) =
        ⟪S.φ x a, b i⟫ * cosymplecticBochnerL S m x c (b i) := by
      rw [cosymplecticBochnerM_phi_right hS m x, phiForm_apply]; ring
    simp_rw [h1, hsum_L, cosymplecticBochnerM_apply, neg_neg]
  have hc4 (a c : TangentSpace I x) :
      ∑ i : ι, phiForm S x c (S.φ x (b i)) * cosymplecticBochnerM S m x a (b i) =
        cosymplecticBochnerM S m x a c := by
    have h1 (i : ι) : phiForm S x c (S.φ x (b i)) * cosymplecticBochnerM S m x a (b i) =
        ⟪horizProj S x c, b i⟫ * cosymplecticBochnerM S m x a (b i) := by
      rw [phiForm_phi_right, inner_horizProj_left]
    simp_rw [h1, hsum_M, cosymplecticBochnerM_apply, horizProj_apply]
    simp only [cosymplecticBochnerL_def, horizInner_apply, map_sub, map_smul, S.φ_ξ, smul_zero,
      sub_zero]
  simp only [cosymplecticBochnerCov_eq, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hRm, hc1 u v, hc1 v u, hc2 v u, hc2 u v, hc3 u v, hc3 v u, hc4 v u, hc4 u v,
    htrPhi, htrM]
  rw [cosymplecticBochnerM_skew hS m x v u, cosymplecticBochnerM_apply, cosymplecticBochnerL_def,
    horizInner_phi_right, cosymplecticBochnerScalarL_def]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

end BochnerIdentities

/-! ### Flat Odd-Dimensional Cosymplectic Model `standardCosymplecticOdd m` -/

section FlatOddModel

private abbrev EO (m : ℕ) := EuclideanSpace ℝ (Fin (2 * m + 1))

private def oddPhiFun (m : ℕ) (v : EO m) : EO m :=
  WithLp.toLp 2 fun k : Fin (2 * m + 1) ↦
    if hk : k.1 = 2 * m then 0
    else if k.1 % 2 = 0 then -v ⟨k.1 + 1, by omega⟩
    else v ⟨k.1 - 1, by omega⟩

private def oddPhiCLM (m : ℕ) : EO m →L[ℝ] EO m :=
  LinearMap.toContinuousLinearMap
    { toFun := oddPhiFun m
      map_add' := fun u v ↦ by
        ext k; simp only [oddPhiFun, PiLp.toLp_apply, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c u ↦ by
        ext k
        simp only [oddPhiFun, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

private theorem oddPhiCLM_apply (m : ℕ) (v : EO m) (k : Fin (2 * m + 1)) :
    oddPhiCLM m v k =
      if hk : k.1 = 2 * m then 0
      else if k.1 % 2 = 0 then -v ⟨k.1 + 1, by omega⟩
      else v ⟨k.1 - 1, by omega⟩ := rfl

private theorem oddPhiCLM_sq (m : ℕ) (v : EO m) :
    oddPhiCLM m (oddPhiCLM m v) =
      -v + v ⟨2 * m, by omega⟩ • EuclideanSpace.single ⟨2 * m, by omega⟩ 1 := by
  ext k
  rw [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
    oddPhiCLM_apply]
  by_cases hk : k.1 = 2 * m
  · have hkf : k = ⟨2 * m, by omega⟩ := Fin.ext hk
    simp [hkf]
  · have hkf : k ≠ (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) := fun h ↦ hk (congrArg Fin.val h)
    simp only [hk, ↓reduceDIte, hkf, ↓reduceIte, mul_zero, add_zero]
    by_cases he : k.1 % 2 = 0
    · have hk1 : k.1 + 1 ≠ 2 * m := by omega
      have ho : (k.1 + 1) % 2 ≠ 0 := by omega
      simp [he, oddPhiCLM_apply, hk1, ho]
    · have hk1 : k.1 - 1 ≠ 2 * m := by omega
      have he1 : (k.1 - 1) % 2 = 0 := by omega
      have hback : (⟨k.1 - 1 + 1, by omega⟩ : Fin (2 * m + 1)) = k := Fin.ext (by dsimp; omega)
      simp only [he, ↓reduceIte, oddPhiCLM_apply, hk1, ↓reduceDIte, he1, hback]

private theorem inner_oddPhiCLM (m : ℕ) (u v : EO m) :
    inner ℝ (oddPhiCLM m u) (oddPhiCLM m v) =
      inner ℝ u v - u ⟨2 * m, by omega⟩ * v ⟨2 * m, by omega⟩ := by
  have hreidx (f : Fin (2 * m + 1) → ℝ) : ∑ k : Fin (2 * m + 1), f k =
      (∑ i : Fin m, (f ⟨2 * i.1, by omega⟩ + f ⟨2 * i.1 + 1, by omega⟩)) + f ⟨2 * m, by omega⟩ := by
    let e : Fin m ⊕ Fin m ⊕ Unit ≃ Fin (2 * m + 1) :=
      { toFun := fun s ↦ match s with
          | Sum.inl i => ⟨2 * i.1, by omega⟩
          | Sum.inr (Sum.inl i) => ⟨2 * i.1 + 1, by omega⟩
          | Sum.inr (Sum.inr _) => ⟨2 * m, by omega⟩
        invFun := fun k ↦ if hk : k.1 = 2 * m then Sum.inr (Sum.inr ())
          else if k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, by omega⟩
          else Sum.inr (Sum.inl ⟨k.1 / 2, by omega⟩)
        left_inv := fun s ↦ by
          rcases s with i | (i | ⟨⟩) <;> dsimp
          · simp only [show 2 * i.1 ≠ 2 * m by omega, ↓reduceDIte,
              show (2 * i.1) % 2 = 0 by omega, ↓reduceIte, Nat.mul_div_right _ two_pos]
          · simp only [show 2 * i.1 + 1 ≠ 2 * m by omega, ↓reduceDIte,
              show (2 * i.1 + 1) % 2 ≠ 0 by omega, ↓reduceIte]
            exact congrArg (fun x ↦ Sum.inr (Sum.inl x)) (Fin.ext (by dsimp; omega))
          · simp
        right_inv := fun k ↦ by dsimp; split_ifs <;> exact Fin.ext (by dsimp; omega) }
    rw [← Fintype.sum_equiv e (fun s ↦ f (e s)) f fun _ ↦ rfl]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, e, Equiv.coe_fn_mk, Finset.sum_add_distrib, add_assoc]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  rw [hreidx (fun k ↦ (oddPhiCLM m v) k * (oddPhiCLM m u) k), hreidx (fun k ↦ v k * u k)]
  have hterm (i : Fin m) :
      oddPhiCLM m v ⟨2 * i.1, by omega⟩ * oddPhiCLM m u ⟨2 * i.1, by omega⟩ +
        oddPhiCLM m v ⟨2 * i.1 + 1, by omega⟩ * oddPhiCLM m u ⟨2 * i.1 + 1, by omega⟩ =
          v ⟨2 * i.1, by omega⟩ * u ⟨2 * i.1, by omega⟩ +
            v ⟨2 * i.1 + 1, by omega⟩ * u ⟨2 * i.1 + 1, by omega⟩ := by
    simp only [oddPhiCLM_apply, show 2 * i.1 ≠ 2 * m by omega,
      show 2 * i.1 + 1 ≠ 2 * m by omega, show (2 * i.1) % 2 = 0 by omega,
      show (2 * i.1 + 1) % 2 ≠ 0 by omega, ↓reduceDIte, ↓reduceIte]
    have hidx : (⟨2 * i.1 + 1 - 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * i.1, by omega⟩ :=
      Fin.ext (by simp)
    rw [hidx]; ring
  simp_rw [hterm]; simp [oddPhiCLM_apply]; ring

/-- The standard flat cosymplectic almost contact metric structure on
`EuclideanSpace ℝ (Fin (2 * m + 1))` (`m : ℕ`), with `ξ = e_{2m}`, `η(v) = v_{2m}`,
`φ(e_{2i}) = e_{2i+1}`, `φ(e_{2i+1}) = -e_{2i}`, and `φ(e_{2m}) = 0`. -/
def standardCosymplecticOdd (m : ℕ) :
    AlmostContactMetricStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m + 1)))
      (EuclideanSpace ℝ (Fin (2 * m + 1))) where
  toAlmostContact _ :=
    { φ := (oddPhiCLM m).toLinearMap
      ξ := (EuclideanSpace.single ⟨2 * m, by omega⟩ (1 : ℝ) : EO m)
      η := (EuclideanSpace.proj (⟨2 * m, by omega⟩ : Fin (2 * m + 1))).toLinearMap
      η_ξ := by change (EuclideanSpace.single (⟨2 * m, by omega⟩ :
        Fin (2 * m + 1)) (1 : ℝ)) ⟨2 * m, by omega⟩ = 1; simp
      φ_apply_φ := oddPhiCLM_sq m }
  contMDiff_ξ := (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun _ : EO m ↦
    (EuclideanSpace.single ⟨2 * m, by omega⟩ (1 : ℝ) : EO m))).2 contDiff_const
  contMDiff_φ_apply X hX :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := fun x : EO m ↦ oddPhiCLM m (X x))).2
      ((oddPhiCLM m).contDiff.comp ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := X)).1 hX))
  inner_φ_φ _ := inner_oddPhiCLM m

theorem isCosymplectic_standardCosymplecticOdd (m : ℕ) :
    (standardCosymplecticOdd m).IsCosymplectic := by
  rw [AlmostContactMetricStructure.isCosymplectic_iff]
  intro X Y _ hY x
  let Y' : EO m → EO m := fun y ↦ Y y
  let u : EO m := X x
  have hY' : DifferentiableAt ℝ Y' x :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := Y)).1 hY).differentiable (by simp) x
  have h1 := leviCivitaConnection_eq_fderiv_model_space (F := EO m)
    (V := fun y : EO m ↦ oddPhiCLM m (Y y)) ((oddPhiCLM m).differentiableAt.comp x hY') u
  have h2 := leviCivitaConnection_eq_fderiv_model_space (F := EO m) (V := Y) hY' u
  apply (tangentSpaceCastModel 𝓘(ℝ, EO m) x).injective
  rw [AlmostContactMetricStructure.covDerivPhi_def, map_sub, map_zero]
  change tangentSpaceCastModel 𝓘(ℝ, EO m) x (leviCivitaConnection 𝓘(ℝ, EO m) (EO m)
      (fun y : EO m ↦ oddPhiCLM m (Y y)) x ((tangentSpaceCastModel 𝓘(ℝ, EO m) x).symm u)) -
    oddPhiCLM m (tangentSpaceCastModel 𝓘(ℝ, EO m) x
      (leviCivitaConnection 𝓘(ℝ, EO m) (EO m) Y x ((tangentSpaceCastModel 𝓘(ℝ, EO m) x).symm u))) =
    0
  rw [h1, h2]
  change (fderiv ℝ (oddPhiCLM m ∘ Y') x) u - oddPhiCLM m ((fderiv ℝ Y' x) u) = 0
  rw [fderiv_comp x (oddPhiCLM m).differentiableAt hY', (oddPhiCLM m).fderiv,
    ContinuousLinearMap.comp_apply, sub_self]

theorem cosymplecticBochnerTensor_standardCosymplecticOdd_eq_zero (m : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * m + 1)))
    (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m + 1))) x) :
    cosymplecticBochnerTensor (standardCosymplecticOdd m) m x u v w = 0 := by
  have hR : (leviCivitaConnection 𝓘(ℝ, EO m) (EO m)).curvatureTensor x = 0 :=
    curvatureTensor_leviCivitaConnection_model_space x
  have hRic : (leviCivitaConnection 𝓘(ℝ, EO m) (EO m)).ricciTensor x = 0 :=
    ricciTensor_leviCivitaConnection_model_space x
  have hK : (leviCivitaConnection 𝓘(ℝ, EO m) (EO m)).scalarCurvature x = 0 :=
    scalarCurvature_leviCivitaConnection_model_space x
  have hSL : cosymplecticBochnerScalarL 𝓘(ℝ, EO m) (EO m) m x = 0 := by
    rw [cosymplecticBochnerScalarL_def, hK, neg_zero, zero_div]
  have hL (a b) : cosymplecticBochnerL (standardCosymplecticOdd m) m x a b = 0 := by
    rw [cosymplecticBochnerL_def, hRic, hSL, zero_mul, add_zero, LinearMap.zero_apply,
      LinearMap.zero_apply, mul_zero]
  have hLOp (a) : cosymplecticBochnerLOp (standardCosymplecticOdd m) m x a = 0 :=
    ext_inner_right ℝ fun c ↦ by rw [inner_cosymplecticBochnerLOp_left, hL, inner_zero_left]
  have hM (a b) : cosymplecticBochnerM (standardCosymplecticOdd m) m x a b = 0 := by
    rw [cosymplecticBochnerM_apply, hL, neg_zero]
  have hMOp (a) : cosymplecticBochnerMOp (standardCosymplecticOdd m) m x a = 0 := by
    rw [cosymplecticBochnerMOp_def, hLOp, map_zero]
  rw [cosymplecticBochnerTensor_def, hR, hL, hL, hLOp, hLOp, hM, hM, hMOp, hMOp, hM, hMOp]
  simp

end FlatOddModel

/-! ### 7-Dimensional Curved Cosymplectic Witness on `S² × ℝ⁵` (`m = 3`) -/

section CurvedWitness7D

private abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev R5 := EuclideanSpace ℝ (Fin 5)
private abbrev M7 := S2 × R5
private abbrev I7 := (𝓡 2).prod 𝓘(ℝ, R5)

attribute [local instance] TauCeti.instRiemannianBundleSphere
  TauCeti.instIsContMDiffRiemannianBundleSphere
  TauCeti.Manifold.instRiemannianBundleProd
  TauCeti.Manifold.instIsContMDiffRiemannianBundleProd

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

private def s2Orient : Manifold.Orientation (𝓡 2) S2 (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation

private def s2Complex : SmoothAlmostComplexStructure (𝓡 2) S2 :=
  s2Orient.almostComplexStructure

private theorem isKahlerStructure_s2Complex : s2Complex.IsKahlerStructure := by
  have hHerm : s2Complex.IsRiemannianHermitian :=
    TauCeti.SmoothAlmostComplexStructure.isRiemannianHermitian_iff.mpr fun x u v ↦
      s2Orient.almostComplexStructure_inner x u v
  refine hHerm.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero.mpr ⟨?_, ?_⟩
  · exact SmoothForm.isClosed_of_finrank_le (E := EuclideanSpace ℝ (Fin 2)) (by simp) _
  · exact s2Orient.almostComplexStructure_nijenhuis_eq_zero

private def s2R5PhiAt (p : M7) : TangentSpace I7 p →ₗ[ℝ] TangentSpace I7 p :=
  ((tangentSpaceProdEquiv p).symm.toLinearEquiv.toLinearMap).comp
    (((s2Complex.toEndomorphism p.1).toLinearMap.prodMap
      ((standardCosymplecticOdd 2).φ p.2)).comp
      (tangentSpaceProdEquiv p).toLinearEquiv.toLinearMap)

private def s2R5Xi (p : M7) : TangentSpace I7 p :=
  (tangentSpaceProdEquiv p).symm (0, (standardCosymplecticOdd 2).ξ p.2)

private def s2R5EtaAt (p : M7) : Module.Dual ℝ (TangentSpace I7 p) :=
  ((standardCosymplecticOdd 2).η p.2).comp
    ((LinearMap.snd ℝ (TangentSpace (𝓡 2) p.1) (TangentSpace 𝓘(ℝ, R5) p.2)).comp
      (tangentSpaceProdEquiv p).toLinearEquiv.toLinearMap)

private theorem s2R5PhiAt_apply (p : M7) (v : TangentSpace I7 p) :
    s2R5PhiAt p v =
      (tangentSpaceProdEquiv p).symm
        (s2Complex p.1 (tangentSpaceProdEquiv p v).1,
          (standardCosymplecticOdd 2).φ p.2 (tangentSpaceProdEquiv p v).2) := by
  simp [s2R5PhiAt, tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_symm_apply]; rfl

private theorem s2R5EtaAt_apply (p : M7) (v : TangentSpace I7 p) :
    s2R5EtaAt p v = (standardCosymplecticOdd 2).η p.2 (tangentSpaceProdEquiv p v).2 := rfl

private def r5PhiCLM : R5 →L[ℝ] R5 := oddPhiCLM 2

private theorem r5Phi_eq (y : R5) (v : TangentSpace 𝓘(ℝ, R5) y) :
    (standardCosymplecticOdd 2).φ y v = r5PhiCLM v := rfl

private def r5Xi : Π y : R5, TangentSpace 𝓘(ℝ, R5) y :=
  fun y ↦ (standardCosymplecticOdd 2).ξ y

private theorem contMDiff_s2R5Phi_apply {X : Π p : M7, TangentSpace I7 p}
    (hX : ContMDiff I7 I7.tangent ∞ (T% X)) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, R5)) ((𝓡 2).prod 𝓘(ℝ, R5)).tangent ∞
      (T% fun p : M7 ↦ s2R5PhiAt p (X p)) := by
  have hsplit := (contMDiff_equivTangentBundleProd (I := 𝓡 2) (M := S2) (I' := 𝓘(ℝ, R5))
    (M' := R5) (n := ∞)).comp hX
  have h1V : ContMDiff I7 (𝓡 2).tangent ∞
      (fun p : M7 ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p.1
        (tangentSpaceProdEquiv p (X p)).1) := by
    refine (contMDiff_fst.comp hsplit).congr fun p ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    exact congrArg Prod.fst (tangentSpaceProdEquiv_apply p (X p))
  have h1 := s2Complex.contMDiff_apply h1V
  have h2V : ContMDiff I7 𝓘(ℝ, R5).tangent ∞
      (fun p : M7 ↦ TotalSpace.mk' R5 p.2 (tangentSpaceProdEquiv p (X p)).2) := by
    refine (contMDiff_snd.comp hsplit).congr fun p ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    exact congrArg Prod.snd (tangentSpaceProdEquiv_apply p (X p))
  have hv : ContMDiff I7 𝓘(ℝ, R5) ∞ (fun p : M7 ↦ (tangentSpaceProdEquiv p (X p)).2) :=
    (contMDiff_snd_tangentBundle_modelSpace R5 𝓘(ℝ, R5)).comp h2V
  have h2 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, R5)) 𝓘(ℝ, R5).tangent ∞
      (fun p : M7 ↦ TotalSpace.mk' R5 p.2
        ((standardCosymplecticOdd 2).φ p.2 (tangentSpaceProdEquiv p (X p)).2)) := by
    intro p
    refine Bundle.contMDiffAt_totalSpace_iff.2 ⟨contMDiffAt_snd, ?_⟩
    have hφv := (ContDiff.contMDiff (r5PhiCLM.contDiff (n := ∞))).contMDiffAt.comp p (hv p)
    refine hφv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
    change (trivializationAt R5 (TangentSpace 𝓘(ℝ, R5)) p.2
      ⟨q.2, (standardCosymplecticOdd 2).φ q.2 (tangentSpaceProdEquiv q (X q)).2⟩).2 =
      r5PhiCLM (tangentSpaceProdEquiv q (X q)).2
    rw [trivializationAt_model_space_apply (I := 𝓘(ℝ, R5))]
    exact r5Phi_eq q.2 (tangentSpaceProdEquiv q (X q)).2
  have hcomb := (contMDiff_equivTangentBundleProd_symm (I := 𝓡 2) (M := S2) (I' := 𝓘(ℝ, R5))
    (M' := R5) (n := ∞)).comp (h1.prodMk h2)
  refine hcomb.congr fun p ↦ TotalSpace.ext rfl (heq_of_eq ?_)
  change (s2R5PhiAt p) (X p) = (s2Complex p.1 (tangentSpaceProdEquiv p (X p)).1,
    (standardCosymplecticOdd 2).φ p.2 (tangentSpaceProdEquiv p (X p)).2)
  rw [s2R5PhiAt_apply, tangentSpaceProdEquiv_symm_apply]

private theorem contMDiff_s2R5Xi : ContMDiff I7 I7.tangent ∞ (T% s2R5Xi) := by
  refine (contMDiff_prodVectorField
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 2)))
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := r5Xi)).2 contDiff_const)).congr fun p ↦ ?_
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  apply (tangentSpaceProdEquiv (I := 𝓡 2) (J := 𝓘(ℝ, R5)) p).injective
  rw [tangentSpaceProdEquiv_prodVectorField]
  change tangentSpaceProdEquiv (I := 𝓡 2) (J := 𝓘(ℝ, R5)) p (s2R5Xi p) = _
  rw [s2R5Xi, ContinuousLinearEquiv.apply_symm_apply]; rfl

private theorem inner_s2R5PhiAt (p : M7) (u v : TangentSpace I7 p) :
    ⟪s2R5PhiAt p u, s2R5PhiAt p v⟫ = ⟪u, v⟫ - s2R5EtaAt p u * s2R5EtaAt p v := by
  rw [inner_tangentSpace_prod (I := 𝓡 2) (J := 𝓘(ℝ, R5)) p,
    inner_tangentSpace_prod (I := 𝓡 2) (J := 𝓘(ℝ, R5)) p,
    s2R5PhiAt_apply, s2R5PhiAt_apply, s2R5EtaAt_apply, s2R5EtaAt_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  dsimp only [s2Complex]
  rw [s2Orient.almostComplexStructure_inner, (standardCosymplecticOdd 2).inner_φ_φ']
  ring

/-- Product cosymplectic structure on `S² × ℝ⁵` (`m = 3`, dimension `7`), combining the Kähler
structure on the unit `2`-sphere `S²` with `standardCosymplecticOdd 2` on `ℝ⁵`. -/
def sphereR5Cosymplectic :
    AlmostContactMetricStructure ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 5)) where
  toAlmostContact p :=
    { φ := s2R5PhiAt p
      ξ := s2R5Xi p
      η := s2R5EtaAt p
      η_ξ := by
        simp only [s2R5EtaAt_apply, s2R5Xi, ContinuousLinearEquiv.apply_symm_apply]
        exact (standardCosymplecticOdd 2).η_ξ p.2
      φ_apply_φ := fun v ↦ by
        apply (tangentSpaceProdEquiv p).injective
        simp only [s2R5PhiAt_apply, s2R5EtaAt_apply, s2R5Xi, map_add, map_neg, map_smul,
          ContinuousLinearEquiv.apply_symm_apply]
        apply Prod.ext
        · simp [s2Complex.apply_apply]; rfl
        · simp [(standardCosymplecticOdd 2).φ_apply_φ]; rfl }
  contMDiff_ξ := contMDiff_s2R5Xi
  contMDiff_φ_apply X hX := contMDiff_s2R5Phi_apply hX
  inner_φ_φ p u v := inner_s2R5PhiAt p u v

private theorem sphereR5Cosymplectic_φ_apply (p : M7) (v : TangentSpace I7 p) :
    sphereR5Cosymplectic.φ p v = s2R5PhiAt p v := rfl

private theorem sphereR5Cosymplectic_φ_prod (p : M7) (w : TangentSpace I7 p) :
    tangentSpaceProdEquiv p (sphereR5Cosymplectic.φ p w) =
      (s2Complex p.1 (tangentSpaceProdEquiv p w).1,
        (standardCosymplecticOdd 2).φ p.2 (tangentSpaceProdEquiv p w).2) := by
  rw [sphereR5Cosymplectic_φ_apply, s2R5PhiAt_apply, ContinuousLinearEquiv.apply_symm_apply]

private theorem sphereR5Cosymplectic_covDerivPhi_prod_left
    (X : Π q : M7, TangentSpace I7 q)
    {Y₁ : Π x : S2, TangentSpace (𝓡 2) x} (hY₁ : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ (T% Y₁))
    (p : M7) :
    sphereR5Cosymplectic.covDerivPhi X
      (prodVectorField Y₁ (0 : Π y : R5, TangentSpace 𝓘(ℝ, R5) y)) p = 0 := by
  have hφG :
      (fun q : M7 ↦ sphereR5Cosymplectic.φ q
        (prodVectorField Y₁ (0 : Π y : R5, TangentSpace 𝓘(ℝ, R5) y) q)) =
      prodVectorField (fun x ↦ s2Complex x (Y₁ x))
        (0 : Π y : R5, TangentSpace 𝓘(ℝ, R5) y) := by
    funext q; apply (tangentSpaceProdEquiv q).injective
    rw [tangentSpaceProdEquiv_prodVectorField, sphereR5Cosymplectic_φ_apply, s2R5PhiAt_apply,
      ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]; simp
  rw [AlmostContactMetricStructure.covDerivPhi_def, hφG]
  apply (tangentSpaceProdEquiv p).injective
  rw [map_sub, map_zero, sphereR5Cosymplectic_φ_prod,
    tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField (I := 𝓡 2) (J := 𝓘(ℝ, R5))
      (Y₁ := fun x ↦ s2Complex x (Y₁ x)) (Y₂ := (0 : Π y : R5, TangentSpace 𝓘(ℝ, R5) y))
      ((s2Complex.contMDiff_apply hY₁ p.1).mdifferentiableAt (by simp))
      (mdifferentiableAt_zeroSection _ _),
    tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField (I := 𝓡 2) (J := 𝓘(ℝ, R5))
      (Y₁ := Y₁) (Y₂ := (0 : Π y : R5, TangentSpace 𝓘(ℝ, R5) y))
      ((hY₁ p.1).mdifferentiableAt (by simp)) (mdifferentiableAt_zeroSection _ _)]
  apply Prod.ext
  · change leviCivitaConnection (𝓡 2) S2 (fun x ↦ s2Complex x (Y₁ x)) p.1 _ -
      s2Complex p.1 (leviCivitaConnection (𝓡 2) S2 Y₁ p.1 _) = 0
    have hJm := s2Complex.toEndomorphism.contMDiff.mdifferentiableAt (x := p.1) (by simp)
    rw [← (leviCivitaConnection (𝓡 2) S2).hom_apply (leviCivitaConnection (𝓡 2) S2) hJm
        ((hY₁ p.1).mdifferentiableAt (by simp)),
      isKahlerStructure_s2Complex.leviCivita_hom_eq_zero]
  · change leviCivitaConnection 𝓘(ℝ, R5) R5 0 p.2 _ -
      (standardCosymplecticOdd 2).φ p.2 (leviCivitaConnection 𝓘(ℝ, R5) R5 0 p.2 _) = 0
    rw [(leviCivitaConnection 𝓘(ℝ, R5) R5).zero]; simp

private theorem sphereR5Cosymplectic_covDerivPhi_prod_right
    (X : Π q : M7, TangentSpace I7 q)
    {Y₂ : Π y : R5, TangentSpace 𝓘(ℝ, R5) y}
    (hY₂ : ContMDiff 𝓘(ℝ, R5) 𝓘(ℝ, R5).tangent ∞ (T% Y₂)) (p : M7) :
    sphereR5Cosymplectic.covDerivPhi X
      (prodVectorField (0 : Π x : S2, TangentSpace (𝓡 2) x) Y₂) p = 0 := by
  let φY₂ : Π y : R5, TangentSpace 𝓘(ℝ, R5) y := fun y ↦ (standardCosymplecticOdd 2).φ y (Y₂ y)
  have hφG :
      (fun q : M7 ↦ sphereR5Cosymplectic.φ q
        (prodVectorField (0 : Π x : S2, TangentSpace (𝓡 2) x) Y₂ q)) =
      prodVectorField (0 : Π x : S2, TangentSpace (𝓡 2) x) φY₂ := by
    funext q; apply (tangentSpaceProdEquiv q).injective
    rw [tangentSpaceProdEquiv_prodVectorField, sphereR5Cosymplectic_φ_apply, s2R5PhiAt_apply,
      ContinuousLinearEquiv.apply_symm_apply, tangentSpaceProdEquiv_prodVectorField]; simp [φY₂]
  have hmd_r5φ : MDifferentiableAt 𝓘(ℝ, R5) 𝓘(ℝ, R5).tangent (T% φY₂) p.2 :=
    ((standardCosymplecticOdd 2).contMDiff_φ_apply hY₂ p.2).mdifferentiableAt (by simp)
  rw [AlmostContactMetricStructure.covDerivPhi_def, hφG]
  apply (tangentSpaceProdEquiv p).injective
  rw [map_sub, map_zero, sphereR5Cosymplectic_φ_prod,
    tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField (I := 𝓡 2) (J := 𝓘(ℝ, R5))
      (Y₁ := (0 : Π x : S2, TangentSpace (𝓡 2) x)) (Y₂ := φY₂)
      (mdifferentiableAt_zeroSection _ _) hmd_r5φ,
    tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField (I := 𝓡 2) (J := 𝓘(ℝ, R5))
      (Y₁ := (0 : Π x : S2, TangentSpace (𝓡 2) x)) (Y₂ := Y₂)
      (mdifferentiableAt_zeroSection _ _) ((hY₂ p.2).mdifferentiableAt (by simp))]
  apply Prod.ext
  · change leviCivitaConnection (𝓡 2) S2 0 p.1 _ -
      s2Complex p.1 (leviCivitaConnection (𝓡 2) S2 0 p.1 _) = 0
    rw [(leviCivitaConnection (𝓡 2) S2).zero]; simp
  · change leviCivitaConnection 𝓘(ℝ, R5) R5 φY₂ p.2 (tangentSpaceProdEquiv p (X p)).2 -
      (standardCosymplecticOdd 2).φ p.2
        (leviCivitaConnection 𝓘(ℝ, R5) R5 Y₂ p.2 (tangentSpaceProdEquiv p (X p)).2) = 0
    have h0 := isCosymplectic_covDerivPhi_eq_zero (isCosymplectic_standardCosymplecticOdd 2)
      (X := fun _ ↦ (tangentSpaceProdEquiv p (X p)).2) (Y := Y₂)
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const) hY₂ p.2
    exact (AlmostContactMetricStructure.covDerivPhi_def (I := 𝓘(ℝ, R5)) (M := R5)
      (standardCosymplecticOdd 2) _ Y₂ p.2).symm.trans h0

private theorem sphereR5Cosymplectic_covDerivPhi_eq_zero_of_sum
    {X Y : Π q : M7, TangentSpace I7 q} (hY : ContMDiff I7 I7.tangent ∞ (T% Y)) (p : M7)
    {ι : Type} [Fintype ι] {c : ι → M7 → ℝ} {G : ι → Π q : M7, TangentSpace I7 q}
    (hc : ∀ i, ContMDiffAt I7 𝓘(ℝ) ∞ (c i) p)
    (hG : ∀ i, ContMDiff I7 I7.tangent ∞ (T% (G i)))
    (hcovG : ∀ i, sphereR5Cosymplectic.covDerivPhi X (G i) p = 0)
    (hY_ev : Y =ᶠ[nhds p] ∑ i, c i • G i) :
    sphereR5Cosymplectic.covDerivPhi X Y p = 0 := by
  classical
  let Yloc : Π q : M7, TangentSpace I7 q := ∑ i, c i • G i
  let φYloc : Π q : M7, TangentSpace I7 q :=
    ∑ i, c i • fun q ↦ sphereR5Cosymplectic.φ q (G i q)
  have hcov := (leviCivitaConnection I7 M7).isCovariantDerivativeOn (s := Set.univ)
  have hmd_smul {f : M7 → ℝ} {Z : Π q : M7, TangentSpace I7 q}
      (hf : ContMDiffAt I7 𝓘(ℝ) ∞ f p) (hZ : MDifferentiableAt I7 I7.tangent (T% Z) p) :
      MDifferentiableAt I7 I7.tangent (T% (f • Z)) p :=
    (hf.mdifferentiableAt (by simp)).smul_section hZ
  have hsum_md (Z : ι → Π q : M7, TangentSpace I7 q)
      (hZ : ∀ i, MDifferentiableAt I7 I7.tangent (T% (Z i)) p) :
      MDifferentiableAt I7 I7.tangent (T% (∑ i, Z i)) p := by
    rw [show (T% (∑ i, Z i)) = (fun q ↦ (⟨q, ∑ i, Z i q⟩ : TangentBundle I7 M7)) from
      funext fun q ↦ TotalSpace.ext rfl (heq_of_eq (Finset.sum_apply q Finset.univ Z))]
    exact MDifferentiableAt.sum_section fun i _ ↦ hZ i
  have hmd_Yloc : MDifferentiableAt I7 I7.tangent (T% Yloc) p :=
    hsum_md (fun i ↦ c i • G i) fun i ↦ hmd_smul (hc i) ((hG i p).mdifferentiableAt (by simp))
  have hφYloc_eq : (fun q ↦ sphereR5Cosymplectic.φ q (Yloc q)) = φYloc := by
    funext q
    simp only [Yloc, φYloc, Finset.sum_apply, Pi.smul_apply', map_sum, map_smul]
  have hmd_φYloc :
      MDifferentiableAt I7 I7.tangent (T% fun q ↦ sphereR5Cosymplectic.φ q (Yloc q)) p := by
    rw [show (T% fun q ↦ sphereR5Cosymplectic.φ q (Yloc q)) = T% φYloc from
      funext fun q ↦ TotalSpace.ext rfl (heq_of_eq (congrFun hφYloc_eq q))]
    exact hsum_md (fun i ↦ c i • fun q ↦ sphereR5Cosymplectic.φ q (G i q)) fun i ↦
      hmd_smul (hc i) (sphereR5Cosymplectic.mdifferentiableAt_φ_apply (hG i) p)
  have hcov_smul (i : ι) :
      leviCivitaConnection I7 M7 (c i • fun q ↦ sphereR5Cosymplectic.φ q (G i q)) p (X p) -
        sphereR5Cosymplectic.φ p (leviCivitaConnection I7 M7 (c i • G i) p (X p)) = 0 := by
    have hf := (hc i).mdifferentiableAt (by simp)
    rw [hcov.leibniz (sphereR5Cosymplectic.mdifferentiableAt_φ_apply (hG i) p) hf,
      hcov.leibniz ((hG i p).mdifferentiableAt (by simp)) hf]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
    have h0 := hcovG i
    rw [AlmostContactMetricStructure.covDerivPhi_def] at h0
    have hlin : ∀ (a b c : TangentSpace I7 p) (r : ℝ),
        (r • a + c) - (r • b + c) = r • (a - b) := fun a b c r ↦ by module
    rw [hlin, h0, smul_zero]
  have hφY_ev : (fun q ↦ sphereR5Cosymplectic.φ q (Y q)) =ᶠ[nhds p]
      (fun q ↦ sphereR5Cosymplectic.φ q (Yloc q)) :=
    hY_ev.mono fun q hq ↦ congrArg (sphereR5Cosymplectic.φ q) hq
  rw [AlmostContactMetricStructure.covDerivPhi_def,
    hcov.congr_of_eventuallyEq (sphereR5Cosymplectic.mdifferentiableAt_φ_apply hY p)
      hmd_φYloc Filter.univ_mem hφY_ev,
    hcov.congr_of_eventuallyEq ((hY p).mdifferentiableAt (by simp)) hmd_Yloc
      Filter.univ_mem hY_ev,
    hφYloc_eq,
    TauCeti.Manifold.covariantDerivative_sum hcov (Set.mem_univ p) fun i _ ↦
      hmd_smul (hc i) (sphereR5Cosymplectic.mdifferentiableAt_φ_apply (hG i) p),
    TauCeti.Manifold.covariantDerivative_sum hcov (Set.mem_univ p) fun i _ ↦
      hmd_smul (hc i) ((hG i p).mdifferentiableAt (by simp))]
  simp only [sum_apply, map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ hcov_smul i

theorem isCosymplectic_sphereR5Cosymplectic : sphereR5Cosymplectic.IsCosymplectic := by
  rw [AlmostContactMetricStructure.isCosymplectic_iff]
  intro X Y _ hY p
  let e₁ := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) p.1
  let b₁ : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hp1 : p.1 ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' p.1
  obtain ⟨F₁, hF₁, hF₁eq⟩ := e₁.exists_contMDiff_eventuallyEq_localFrame (I := 𝓡 2) b₁ hp1
  let b₂ : Module.Basis (Fin 5) ℝ R5 := (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
  let F₂ : Fin 5 → Π y : R5, TangentSpace 𝓘(ℝ, R5) y :=
    fun j y ↦ (tangentSpaceCastModel 𝓘(ℝ, R5) y).symm (b₂ j)
  have hF₂ (j : Fin 5) : ContMDiff 𝓘(ℝ, R5) 𝓘(ℝ, R5).tangent ∞ (T% (F₂ j)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  let G₁ (i : Fin 2) : Π q : M7, TangentSpace I7 q := prodVectorField (F₁ i) 0
  let G₂ (j : Fin 5) : Π q : M7, TangentSpace I7 q := prodVectorField 0 (F₂ j)
  have hG₁ (i : Fin 2) : ContMDiff I7 I7.tangent ∞ (T% (G₁ i)) :=
    contMDiff_prodVectorField (hF₁ i) (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, R5)))
  have hG₂ (j : Fin 5) : ContMDiff I7 I7.tangent ∞ (T% (G₂ j)) :=
    contMDiff_prodVectorField (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 2))) (hF₂ j)
  let c₁ (i : Fin 2) (q : M7) : ℝ :=
    b₁.repr (e₁.continuousLinearMapAt ℝ q.1 (tangentSpaceProdEquiv q (Y q)).1) i
  let c₂ (j : Fin 5) (q : M7) : ℝ :=
    b₂.repr (tangentSpaceCastModel 𝓘(ℝ, R5) q.2 (tangentSpaceProdEquiv q (Y q)).2) j
  have hsplit := (contMDiff_equivTangentBundleProd (I := 𝓡 2) (M := S2) (I' := 𝓘(ℝ, R5))
    (M' := R5) (n := ∞)).comp hY
  let f₁ : M7 → TotalSpace (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) :=
    fun q ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) q.1 (tangentSpaceProdEquiv q (Y q)).1
  have hY₁ : ContMDiff I7 (𝓡 2).tangent ∞ f₁ := by
    refine (contMDiff_fst.comp hsplit).congr fun q ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    exact congrArg Prod.fst (tangentSpaceProdEquiv_apply q (Y q))
  have hcoord₁ : ContMDiffAt I7 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun q ↦ (e₁ (f₁ q)).2) p :=
    ((e₁.contMDiffAt_iff (e₁.mem_source.mpr hp1)).1 (hY₁ p)).2
  have hc₁ (i : Fin 2) : ContMDiffAt I7 𝓘(ℝ) ∞ (c₁ i) p := by
    have hlin : ContMDiffAt I7 𝓘(ℝ) ∞ (fun q ↦ b₁.repr (e₁ (f₁ q)).2 i) p :=
      (ContDiff.contMDiff
        ((LinearMap.toContinuousLinearMap (b₁.coord i)).contDiff (n := ∞))).contMDiffAt.comp p
          hcoord₁
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [(e₁.open_baseSet.preimage continuous_fst).mem_nhds hp1] with q hq
    dsimp only [c₁]; rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e₁ hq]
  have hY₂ : ContMDiff I7 𝓘(ℝ, R5).tangent ∞
      (fun q : M7 ↦ TotalSpace.mk' R5 q.2 (tangentSpaceProdEquiv q (Y q)).2) := by
    refine (contMDiff_snd.comp hsplit).congr fun q ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    exact congrArg Prod.snd (tangentSpaceProdEquiv_apply q (Y q))
  have hv₂ : ContMDiff I7 𝓘(ℝ, R5) ∞ (fun q : M7 ↦ (tangentSpaceProdEquiv q (Y q)).2) :=
    (contMDiff_snd_tangentBundle_modelSpace R5 𝓘(ℝ, R5)).comp hY₂
  have hc₂ (j : Fin 5) : ContMDiffAt I7 𝓘(ℝ) ∞ (c₂ j) p :=
    ((ContDiff.contMDiff
      ((LinearMap.toContinuousLinearMap (b₂.coord j)).contDiff (n := ∞))).comp hv₂) p
  have hY_ev : Y =ᶠ[nhds p] ∑ k : Fin 2 ⊕ Fin 5, Sum.elim c₁ c₂ k • Sum.elim G₁ G₂ k := by
    have hF₁ev : ∀ᶠ q : M7 in nhds p, ∀ i : Fin 2, F₁ i q.1 = e₁.localFrame b₁ i q.1 :=
      Filter.eventually_all.mpr fun i ↦ continuousAt_fst.eventually (hF₁eq i)
    filter_upwards [(e₁.open_baseSet.preimage continuous_fst).mem_nhds hp1, hF₁ev] with q hq hFq
    have hfst_sum {α β ι : Type} [AddCommMonoid α] [AddCommMonoid β] [Fintype ι]
        (f : ι → α × β) : (∑ i, f i).1 = ∑ i, (f i).1 :=
      map_sum (AddMonoidHom.fst α β) f Finset.univ
    have hsnd_sum {α β ι : Type} [AddCommMonoid α] [AddCommMonoid β] [Fintype ι]
        (f : ι → α × β) : (∑ i, f i).2 = ∑ i, (f i).2 :=
      map_sum (AddMonoidHom.snd α β) f Finset.univ
    apply (tangentSpaceProdEquiv q).injective
    have hval : (∑ k : Fin 2 ⊕ Fin 5, Sum.elim c₁ c₂ k • Sum.elim G₁ G₂ k) q =
        (∑ i : Fin 2, c₁ i q • G₁ i q) + ∑ j : Fin 5, c₂ j q • G₂ j q := by
      simp only [Finset.sum_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply']
    have hfst : (tangentSpaceProdEquiv q
        ((∑ k : Fin 2 ⊕ Fin 5, Sum.elim c₁ c₂ k • Sum.elim G₁ G₂ k) q)).1 =
        (tangentSpaceProdEquiv q (Y q)).1 := by
      have h1 (i : Fin 2) : (tangentSpaceProdEquiv q (c₁ i q • G₁ i q)).1 =
          c₁ i q • e₁.localFrame b₁ i q.1 := by
        rw [map_smul]; dsimp only [G₁]; rw [tangentSpaceProdEquiv_prodVectorField, hFq i]; rfl
      have h2 (j : Fin 5) : (tangentSpaceProdEquiv q (c₂ j q • G₂ j q)).1 = 0 := by
        rw [map_smul]; dsimp only [G₂]; rw [tangentSpaceProdEquiv_prodVectorField]
        exact smul_zero (c₂ j q)
      rw [hval, map_add, Prod.fst_add, map_sum, map_sum, hfst_sum, hfst_sum]
      simp only [h1, h2, Finset.sum_const_zero, add_zero]
      exact (b₁.eq_sum_repr_continuousLinearMapAt_smul_localFrame hq _).symm
    have hsnd : (tangentSpaceProdEquiv q
        ((∑ k : Fin 2 ⊕ Fin 5, Sum.elim c₁ c₂ k • Sum.elim G₁ G₂ k) q)).2 =
        (tangentSpaceProdEquiv q (Y q)).2 := by
      have h1 (i : Fin 2) : (tangentSpaceProdEquiv q (c₁ i q • G₁ i q)).2 = 0 := by
        rw [map_smul]; dsimp only [G₁]; rw [tangentSpaceProdEquiv_prodVectorField]
        exact smul_zero (c₁ i q)
      have h2 (j : Fin 5) : (tangentSpaceProdEquiv q (c₂ j q • G₂ j q)).2 =
          c₂ j q • (tangentSpaceCastModel 𝓘(ℝ, R5) q.2).symm (b₂ j) := by
        rw [map_smul]; dsimp only [G₂]; rw [tangentSpaceProdEquiv_prodVectorField]; rfl
      rw [hval, map_add, Prod.snd_add, map_sum, map_sum, hsnd_sum, hsnd_sum]
      simp only [h1, h2, Finset.sum_const_zero, zero_add]
      simp_rw [← map_smul]; rw [← map_sum]
      dsimp only [c₂]
      exact (tangentSpaceCastModel 𝓘(ℝ, R5) q.2).symm_apply_eq.mpr (b₂.sum_repr _)
    exact Prod.ext hfst.symm hsnd.symm
  refine sphereR5Cosymplectic_covDerivPhi_eq_zero_of_sum hY p ?_ ?_ ?_ hY_ev
  · rintro (i | j) <;> [exact hc₁ i; exact hc₂ j]
  · rintro (i | j) <;> [exact hG₁ i; exact hG₂ j]
  · rintro (i | j)
    · exact sphereR5Cosymplectic_covDerivPhi_prod_left X (hF₁ i) p
    · exact sphereR5Cosymplectic_covDerivPhi_prod_right X (hF₂ j) p

private abbrev p7 (p₁ : S2) : M7 := (p₁, (0 : R5))

private abbrev v7 {p₁ : S2} (a₁ : TangentSpace (𝓡 2) p₁) : TangentSpace I7 (p7 p₁) :=
  (tangentSpaceProdEquiv (p7 p₁)).symm (a₁, (0 : TangentSpace 𝓘(ℝ, R5) (p7 p₁).2))

private theorem sphereR5Cosymplectic_horizInner_unit (p₁ : S2)
    (a₁ b₁ : TangentSpace (𝓡 2) p₁) :
    horizInner sphereR5Cosymplectic (p7 p₁) (v7 a₁) (v7 b₁) = ⟪a₁, b₁⟫ := by
  have hp_eq (x₁ : TangentSpace (𝓡 2) p₁) :
      tangentSpaceProdEquiv (p7 p₁) (v7 x₁) = (x₁, (0 : TangentSpace 𝓘(ℝ, R5) (p7 p₁).2)) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have hη (x₁ : TangentSpace (𝓡 2) p₁) : sphereR5Cosymplectic.η (p7 p₁) (v7 x₁) = 0 := by
    change s2R5EtaAt (p7 p₁) (v7 x₁) = 0; rw [s2R5EtaAt_apply, hp_eq]; exact map_zero _
  rw [horizInner_apply, inner_tangentSpace_prod (I := 𝓡 2) (J := 𝓘(ℝ, R5)) (p7 p₁),
    hp_eq, hp_eq, hη, hη, mul_zero, sub_zero]
  change ⟪a₁, b₁⟫ + ⟪(0 : TangentSpace 𝓘(ℝ, R5) (p7 p₁).2), 0⟫ = ⟪a₁, b₁⟫
  rw [inner_zero_left, add_zero]

private theorem sphereR5Cosymplectic_L_unit (p₁ : S2) (a₁ b₁ : TangentSpace (𝓡 2) p₁) :
    cosymplecticBochnerL sphereR5Cosymplectic 3 (p7 p₁) (v7 a₁) (v7 b₁) =
      (-7 / 80 : ℝ) * ⟪a₁, b₁⟫ := by
  have hp_eq (x₁ : TangentSpace (𝓡 2) p₁) :
      tangentSpaceProdEquiv (p7 p₁) (v7 x₁) = (x₁, (0 : TangentSpace 𝓘(ℝ, R5) (p7 p₁).2)) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have hSL : cosymplecticBochnerScalarL I7 M7 3 (p7 p₁) = -1 / 8 := by
    rw [cosymplecticBochnerScalarL_def,
      scalarCurvature_leviCivitaConnection_prod (I := 𝓡 2) (J := 𝓘(ℝ, R5)) (p7 p₁),
      scalarCurvature_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) p₁,
      scalarCurvature_leviCivitaConnection_model_space (F := R5) 0]
    norm_num
  have hRic : (leviCivitaConnection I7 M7).ricciTensor (p7 p₁) (v7 a₁) (v7 b₁) = ⟪a₁, b₁⟫ := by
    rw [ricciTensor_leviCivitaConnection_prod (I := 𝓡 2) (J := 𝓘(ℝ, R5)) (p7 p₁), hp_eq, hp_eq]
    dsimp only [p7]
    rw [ricciTensor_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) p₁,
      ricciTensor_leviCivitaConnection_model_space (F := R5) 0]
    simp only [LinearMap.zero_apply, add_zero]; ring
  rw [cosymplecticBochnerL_def, hRic, hSL, sphereR5Cosymplectic_horizInner_unit]; ring

private theorem sphereR5Cosymplectic_rm_unit (p₁ : S2) (u₁ v₁ : TangentSpace (𝓡 2) p₁)
    (hu₁ : ⟪u₁, u₁⟫ = 1) (hv₁ : ⟪v₁, v₁⟫ = 1) (hvu₁ : ⟪v₁, u₁⟫ = 0) :
    (leviCivitaConnection I7 M7).riemannCurvatureTensor (p7 p₁)
      (v7 u₁) (v7 v₁) (v7 u₁) (v7 v₁) = -1 := by
  rw [riemannCurvatureTensor_apply, inner_tangentSpace_prod (I := 𝓡 2) (J := 𝓘(ℝ, R5)) (p7 p₁),
    tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod
      (I := 𝓡 2) (J := 𝓘(ℝ, R5)) (p7 p₁) (v7 u₁) (v7 v₁) (v7 u₁)]
  dsimp only [p7, v7]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [curvatureTensor_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) p₁,
    hvu₁, hu₁, zero_smul, one_smul, zero_sub, inner_neg_left, hv₁,
    curvatureTensor_leviCivitaConnection_model_space (F := R5) 0]
  simp only [LinearMap.zero_apply, inner_zero_left, add_zero]

private theorem sphereR5Cosymplectic_bochner_eval (p₁ : S2) (u₁ : TangentSpace (𝓡 2) p₁)
    (hu₁ : ⟪u₁, u₁⟫ = 1) :
    cosymplecticBochnerCov sphereR5Cosymplectic 3 (p7 p₁)
      (v7 u₁) (v7 (s2Complex p₁ u₁)) (v7 u₁) (v7 (s2Complex p₁ u₁)) = -3 / 10 := by
  let v₁ : TangentSpace (𝓡 2) p₁ := s2Complex p₁ u₁
  have hv₁ : ⟪v₁, v₁⟫ = 1 := by
    dsimp only [v₁, s2Complex]; rw [s2Orient.almostComplexStructure_inner, hu₁]
  have huv₁ : ⟪u₁, v₁⟫ = 0 := by
    dsimp only [v₁, s2Complex]; rw [real_inner_comm, s2Orient.almostComplexStructure_inner_self]
  have hvu₁ : ⟪v₁, u₁⟫ = 0 := by rw [real_inner_comm, huv₁]
  let u := v7 u₁
  let v := v7 v₁
  have hp_eq (x₁ : TangentSpace (𝓡 2) p₁) :
      tangentSpaceProdEquiv (p7 p₁) (v7 x₁) = (x₁, (0 : TangentSpace 𝓘(ℝ, R5) (p7 p₁).2)) :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have hφu : sphereR5Cosymplectic.φ (p7 p₁) u = v := by
    apply (tangentSpaceProdEquiv (p7 p₁)).injective
    rw [sphereR5Cosymplectic_φ_prod, hp_eq, hp_eq]
    dsimp only [p7, v₁]
    exact Prod.ext rfl (map_zero _)
  have hφv : sphereR5Cosymplectic.φ (p7 p₁) v = -u := by
    apply (tangentSpaceProdEquiv (p7 p₁)).injective
    rw [sphereR5Cosymplectic_φ_prod, map_neg, hp_eq, hp_eq]
    dsimp only [p7]
    exact Prod.ext (s2Complex.apply_apply p₁ u₁) ((map_zero _).trans neg_zero.symm)
  have hη (x₁ : TangentSpace (𝓡 2) p₁) : sphereR5Cosymplectic.η (p7 p₁) (v7 x₁) = 0 := by
    change s2R5EtaAt (p7 p₁) (v7 x₁) = 0; rw [s2R5EtaAt_apply, hp_eq]; exact map_zero _
  have hHI := sphereR5Cosymplectic_horizInner_unit p₁
  have hL := sphereR5Cosymplectic_L_unit p₁
  have hHI_uv : horizInner sphereR5Cosymplectic (p7 p₁) u v = 0 := by rw [hHI u₁ v₁, huv₁]
  have hHI_vu : horizInner sphereR5Cosymplectic (p7 p₁) v u = 0 := by rw [hHI v₁ u₁, hvu₁]
  have hHI_uu : horizInner sphereR5Cosymplectic (p7 p₁) u u = 1 := by rw [hHI u₁ u₁, hu₁]
  have hHI_vv : horizInner sphereR5Cosymplectic (p7 p₁) v v = 1 := by rw [hHI v₁ v₁, hv₁]
  have hL_uv : cosymplecticBochnerL sphereR5Cosymplectic 3 (p7 p₁) u v = 0 := by
    rw [hL u₁ v₁, huv₁, mul_zero]
  have hL_vu : cosymplecticBochnerL sphereR5Cosymplectic 3 (p7 p₁) v u = 0 := by
    rw [hL v₁ u₁, hvu₁, mul_zero]
  have hL_uu : cosymplecticBochnerL sphereR5Cosymplectic 3 (p7 p₁) u u = -7 / 80 := by
    rw [hL u₁ u₁, hu₁, mul_one]
  have hL_vv : cosymplecticBochnerL sphereR5Cosymplectic 3 (p7 p₁) v v = -7 / 80 := by
    rw [hL v₁ v₁, hv₁, mul_one]
  have hΦuv : phiForm sphereR5Cosymplectic (p7 p₁) u v = 1 := by
    have h := hHI_vv
    rw [horizInner_apply, hη v₁, mul_zero, sub_zero] at h
    rw [phiForm_apply, hφu, h]
  have hΦvu : phiForm sphereR5Cosymplectic (p7 p₁) v u = -1 := by
    have h := hHI_uu
    rw [horizInner_apply, hη u₁, mul_zero, sub_zero] at h
    rw [phiForm_apply, hφv, inner_neg_left, h]
  have hMvu : cosymplecticBochnerM sphereR5Cosymplectic 3 (p7 p₁) v u = 7 / 80 := by
    rw [cosymplecticBochnerM_apply, hφu, hL_vv]; norm_num
  have hMuv : cosymplecticBochnerM sphereR5Cosymplectic 3 (p7 p₁) u v = -7 / 80 := by
    rw [cosymplecticBochnerM_skew isCosymplectic_sphereR5Cosymplectic, hMvu]; norm_num
  have hMuu : cosymplecticBochnerM sphereR5Cosymplectic 3 (p7 p₁) u u = 0 :=
    eq_zero_of_neg_eq (cosymplecticBochnerM_skew isCosymplectic_sphereR5Cosymplectic 3 _ u u).symm
  have hMvv : cosymplecticBochnerM sphereR5Cosymplectic 3 (p7 p₁) v v = 0 :=
    eq_zero_of_neg_eq (cosymplecticBochnerM_skew isCosymplectic_sphereR5Cosymplectic 3 _ v v).symm
  have hRm := sphereR5Cosymplectic_rm_unit p₁ u₁ v₁ hu₁ hv₁ hvu₁
  rw [cosymplecticBochnerCov_eq, hRm, hHI_uv, hHI_vu, hHI_uu, hHI_vv,
    hL_uv, hL_vu, hL_uu, hL_vv, hMuu, hMvv, hMuv, hMvu,
    phiForm_self, phiForm_self, hΦuv, hΦvu]
  norm_num

theorem sphereR5Cosymplectic_bochner_nonzero :
    sphereR5Cosymplectic.IsCosymplectic ∧
      ∃ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 5))
        (u v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 5))) p),
        cosymplecticBochnerTensor sphereR5Cosymplectic 3 p u v w ≠ 0 := by
  refine ⟨isCosymplectic_sphereR5Cosymplectic, ?_⟩
  let p₁ : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let e₁ := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) p₁
  have hp1 : p₁ ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' p₁
  let w₀ : TangentSpace (𝓡 2) p₁ := e₁.symmL ℝ p₁ (EuclideanSpace.single 0 1)
  have hw₀ : w₀ ≠ 0 := fun h ↦ by
    have h1 := e₁.continuousLinearMapAt_symmL (R := ℝ) hp1 (EuclideanSpace.single 0 (1 : ℝ))
    rw [show e₁.symmL ℝ p₁ (EuclideanSpace.single 0 (1 : ℝ)) = w₀ from rfl, h, map_zero] at h1
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h1.symm
  let u₁ : TangentSpace (𝓡 2) p₁ := ‖w₀‖⁻¹ • w₀
  have hu₁ : ⟪u₁, u₁⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀), one_pow]
  have hB := sphereR5Cosymplectic_bochner_eval p₁ u₁ hu₁
  refine ⟨p7 p₁, v7 u₁, v7 (s2Complex p₁ u₁), v7 u₁, fun h0 ↦ ?_⟩
  rw [cosymplecticBochnerCov_apply, h0, inner_zero_left] at hB
  norm_num at hB

end CurvedWitness7D

end Papers.arxiv_2105_09231

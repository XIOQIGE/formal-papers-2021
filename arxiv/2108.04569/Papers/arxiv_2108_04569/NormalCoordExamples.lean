module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iva Dokuzova, "Curvature properties of
   Riemannian manifolds with skew-circulant structures", arXiv:2108.04569,
   https://arxiv.org/abs/2108.04569. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04569.NormalCoordMetric

/-!
# Curved Normal-Coordinate Witnesses and Proposition 3.1 Counterexample

This module evaluates the normal-coordinate curvature formula `riemannCurvatureTensor_origin_eq`
on `QuadCurved4 0` and `QuadCurved4 1` to obtain:

* `Papers.arxiv_2108_04569.QuadCurved4.printedL2_counterexample`: for `cfg = 0`,
  `(QuadCurved4 0, g, S)` satisfies full curvature invariance `\eqref{R}` at `0` with
  `R_{1213}(0) = -1 / 1024 ≠ 0 = R_{2313}(0)`, refuting the literal printed component grouping
  `PrintedL2CurvatureComponents` of Proposition 3.1 (`\eqref{L2}`).
* `Papers.arxiv_2108_04569.QuadCurved4.curved_partialCurvatureInvariance_witness`: for `cfg = 1`,
  `(QuadCurved4 1, g, S)` is non-flat (`R_{1212}(0) ≠ 0`), satisfies partial curvature
  invariance `\eqref{R1}` (hence also `\eqref{R}`) at `0`, and has nonzero associated scalar
  curvature `τ*(0) ≠ 0` (strictly almost Einstein, non-Einstein), establishing joint
  non-vacuity of Theorems 3.3, 3.5, 4.1, 4.2, 4.3, 4.5, and Proposition 4.4 on curved manifolds.
-/

public section

open Bundle Manifold CovariantDerivative Real
open scoped Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2108_04569

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ, E4)

namespace QuadCurved4

private def sIdx1 : Fin 4 → Fin 4
  | 0 => 3
  | 1 => 0
  | 2 => 1
  | 3 => 2

private def sSign1 : Fin 4 → ℝ
  | 0 => -1
  | 1 => 1
  | 2 => 1
  | 3 => 1

private def sSign1Z : Fin 4 → ℤ
  | 0 => -1
  | 1 => 1
  | 2 => 1
  | 3 => 1

private def deltaZ (a b : Fin 4) : ℤ :=
  match a.1 == b.1 with
  | true => 1
  | false => 0

private def symZ (i j a b : Fin 4) : ℤ :=
  deltaZ i a * deltaZ j b + deltaZ j a * deltaZ i b

private def pairZ (i j a b : Fin 4) : ℤ :=
  deltaZ i a * deltaZ j b + deltaZ j a * deltaZ i b

private def adjZ (a b : Fin 4) : ℤ :=
  pairZ 0 1 a b + pairZ 1 2 a b + pairZ 2 3 a b - pairZ 3 0 a b

private def quadPairZ (cfg : Fin 2) (i j k l : Fin 4) : ℤ :=
  match cfg with
  | 0 => symZ 0 2 i j * (pairZ 0 1 k l - pairZ 2 3 k l) +
      symZ 1 3 i j * (pairZ 0 3 k l + pairZ 1 2 k l)
  | 1 => 8 * (2 * deltaZ i j * deltaZ k l + adjZ i j * adjZ k l)

private def riemannZ (cfg : Fin 2) (i j k l : Fin 4) : ℤ :=
  quadPairZ cfg j l i k - quadPairZ cfg j k i l - quadPairZ cfg i l j k + quadPairZ cfg i k j l

private lemma sSign1_eq_cast (m : Fin 4) : sSign1 m = (sSign1Z m : ℝ) := by
  fin_cases m <;> norm_num [sSign1, sSign1Z]

private lemma delta_eq_cast (a b : Fin 4) :
    (if a = b then (1 : ℝ) else 0) = (deltaZ a b : ℝ) := by
  fin_cases a <;> fin_cases b <;> norm_num [deltaZ]

private lemma quadPair_single_eq_cast (cfg : Fin 2) (i j k l : Fin 4) :
    quadPair cfg (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) =
    (quadPairZ cfg i j k l : ℝ) / 1024 := by
  fin_cases cfg
  · simp only [Fin.zero_eta, quadPair_zero_apply, symTerm_apply, coordPair_apply,
      PiLp.single_apply, delta_eq_cast, quadPairZ, symZ, pairZ]
    push_cast
    ring
  · simp only [Fin.mk_one, quadPair_one_apply, adjForm_apply, EuclideanSpace.inner_single_left,
      PiLp.single_apply, delta_eq_cast, quadPairZ, adjZ, pairZ, map_one]
    push_cast
    ring

private lemma riemannZeroZ_full_inv :
    ∀ i j k l : Fin 4,
      sSign1Z l * (sSign1Z k * (sSign1Z j * (sSign1Z i *
        riemannZ 0 (sIdx1 i) (sIdx1 j) (sIdx1 k) (sIdx1 l)))) = riemannZ 0 i j k l := by
  decide

private lemma riemannOneZ_right_inv :
    ∀ i j k l : Fin 4,
      sSign1Z l * (sSign1Z k * riemannZ 1 i j (sIdx1 k) (sIdx1 l)) = riemannZ 1 i j k l := by
  decide

/-- **Proposition 3.1 counterexample (`cfg = 0`)**: `(QuadCurved4 0, g, S)` satisfies full
curvature invariance `\eqref{R}` at `0` (`HasSkewCirculantCurvatureComponents`) with
`R_{1213}(0) = -1 / 1024 ≠ 0 = R_{2313}(0)`, refuting the literal printed grouping
`PrintedL2CurvatureComponents` of `\eqref{L2}`. -/
theorem printedL2_counterexample :
    let cov := leviCivitaConnection I4 (QuadCurved4 0)
    let S := skewCirculantStructure 0
    let p := origin 0
    let b := originFrame 0
    HasCurvatureInvarianceAt cov S p ∧
    HasSkewCirculantCurvatureComponents cov p b ∧
    cov.riemannCurvatureTensor p (b 0) (b 1) (b 0) (b 2) = -1 / 1024 ∧
    cov.riemannCurvatureTensor p (b 1) (b 2) (b 0) (b 2) = 0 ∧
    ¬ PrintedL2CurvatureComponents cov p b := by
  let cov := leviCivitaConnection I4 (QuadCurved4 0)
  let S := skewCirculantStructure 0
  let p := origin 0
  let b := originFrame 0
  have hcomp (i j k l : Fin 4) :
      cov.riemannCurvatureTensor p (b i) (b j) (b k) (b l) =
        (riemannZ 0 i j k l : ℝ) / 1024 := by
    simp only [b, p, originFrame_eq_constantField]
    rw [riemannCurvatureTensor_origin_eq 0]
    simp only [quadPair_single_eq_cast, riemannZ]
    push_cast
    ring
  have hR1213 : cov.riemannCurvatureTensor p (b 0) (b 1) (b 0) (b 2) = -1 / 1024 := by
    rw [hcomp]
    have hz : (riemannZ 0 0 1 0 2 : ℝ) = (-1 : ℤ) := by
      exact_mod_cast (by decide : riemannZ 0 0 1 0 2 = -1)
    rw [hz]; norm_num
  have hR2313 : cov.riemannCurvatureTensor p (b 1) (b 2) (b 0) (b 2) = 0 := by
    rw [hcomp]
    have hz : (riemannZ 0 1 2 0 2 : ℝ) = (0 : ℤ) := by
      exact_mod_cast (by decide : riemannZ 0 1 2 0 2 = 0)
    rw [hz]; norm_num
  have hR : HasCurvatureInvarianceAt cov S p := by
    rw [hasCurvatureInvarianceAt_iff]
    have hbasis (i j k l : Fin 4) :
        cov.riemannCurvatureTensor p (S p (b i)) (S p (b j)) (S p (b k)) (S p (b l)) =
          cov.riemannCurvatureTensor p (b i) (b j) (b k) (b l) := by
      have hs (m : Fin 4) : S p (b m) = sSign1 m • b (sIdx1 m) := by
        obtain ⟨hs0, hs1, hs2, hs3⟩ :=
          (isSkewCirculantFrame_iff (S p) b).mp (isSkewCirculantFrame_originFrame 0)
        fin_cases m <;> simp [hs0, hs1, hs2, hs3, sSign1, sIdx1]
      rw [hs i, hs j, hs k, hs l]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hcomp, sSign1_eq_cast]
      have hz : ((sSign1Z l * (sSign1Z k * (sSign1Z j * (sSign1Z i *
          riemannZ 0 (sIdx1 i) (sIdx1 j) (sIdx1 k) (sIdx1 l)))) : ℤ) : ℝ) =
          (riemannZ 0 i j k l : ℝ) := by
        exact_mod_cast riemannZeroZ_full_inv i j k l
      push_cast at hz
      linarith
    intro x y z u
    rw [← b.sum_repr x, ← b.sum_repr y, ← b.sum_repr z, ← b.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hbasis]
  refine ⟨hR, (hasCurvatureInvarianceAt_iff_hasSkewCirculantCurvatureComponents
    (isMetricCompatible_leviCivitaConnection I4 (M := QuadCurved4 0))
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I4 (M := QuadCurved4 0))
    (isSkewCirculantFrame_originFrame 0)).mp hR, hR1213, hR2313, ?_⟩
  intro hL2
  have heq : cov.riemannCurvatureTensor p (b 0) (b 1) (b 0) (b 2) =
      cov.riemannCurvatureTensor p (b 1) (b 2) (b 0) (b 2) :=
    hL2.2.2.1.2.2.1
  rw [hR1213, hR2313] at heq
  norm_num at heq

/-- **Curved partial-curvature-invariance witness (`cfg = 1`)**: `(QuadCurved4 1, g, S)` is
strictly non-flat (`R_{1212}(0) ≠ 0`), satisfies partial curvature invariance `\eqref{R1}`
(hence also `\eqref{R}`) at `0`, and has nonzero associated scalar curvature `τ*(0) ≠ 0`
(strictly almost Einstein, non-Einstein), establishing joint non-vacuity of Theorems 3.3, 3.5,
4.1, 4.2, 4.3, 4.5, and Proposition 4.4 on curved manifolds. -/
theorem curved_partialCurvatureInvariance_witness :
    let cov := leviCivitaConnection I4 (QuadCurved4 1)
    let S := skewCirculantStructure 1
    let p := origin 1
    let b := originFrame 1
    HasPartialCurvatureInvarianceAt cov S p ∧
    HasCurvatureInvarianceAt cov S p ∧
    cov.riemannCurvatureTensor p (b 0) (b 1) (b 0) (b 1) ≠ 0 ∧
    associatedScalarCurvature cov S p ≠ 0 ∧
    IsAlmostEinsteinAt cov S p ∧
    ¬ IsEinsteinAt cov p := by
  let cov := leviCivitaConnection I4 (QuadCurved4 1)
  let S := skewCirculantStructure 1
  let p := origin 1
  let b := originFrame 1
  have hcomp (i j k l : Fin 4) :
      cov.riemannCurvatureTensor p (b i) (b j) (b k) (b l) =
        (riemannZ 1 i j k l : ℝ) / 1024 := by
    simp only [b, p, originFrame_eq_constantField]
    rw [riemannCurvatureTensor_origin_eq 1]
    simp only [quadPair_single_eq_cast, riemannZ]
    push_cast
    ring
  have hR1 : HasPartialCurvatureInvarianceAt cov S p := by
    rw [hasPartialCurvatureInvarianceAt_iff]
    have hbasis (i j k l : Fin 4) :
        cov.riemannCurvatureTensor p (b i) (b j) (S p (b k)) (S p (b l)) =
          cov.riemannCurvatureTensor p (b i) (b j) (b k) (b l) := by
      have hs (m : Fin 4) : S p (b m) = sSign1 m • b (sIdx1 m) := by
        obtain ⟨hs0, hs1, hs2, hs3⟩ :=
          (isSkewCirculantFrame_iff (S p) b).mp (isSkewCirculantFrame_originFrame 1)
        fin_cases m <;> simp [hs0, hs1, hs2, hs3, sSign1, sIdx1]
      rw [hs k, hs l]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hcomp, sSign1_eq_cast]
      have hz : ((sSign1Z l * (sSign1Z k *
          riemannZ 1 i j (sIdx1 k) (sIdx1 l)) : ℤ) : ℝ) =
          (riemannZ 1 i j k l : ℝ) := by
        exact_mod_cast riemannOneZ_right_inv i j k l
      push_cast at hz
      linarith
    intro x y z u
    rw [← b.sum_repr x, ← b.sum_repr y, ← b.sum_repr z, ← b.sum_repr u]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hbasis]
  have hR := hR1.hasCurvatureInvarianceAt
    (isMetricCompatible_leviCivitaConnection I4 (M := QuadCurved4 1))
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I4 (M := QuadCurved4 1))
  have hnonflat : cov.riemannCurvatureTensor p (b 0) (b 1) (b 0) (b 1) ≠ 0 := by
    rw [hcomp]
    have hz : (riemannZ 1 0 1 0 1 : ℝ) = (16 : ℤ) := by
      exact_mod_cast (by decide : riemannZ 1 0 1 0 1 = 16)
    rw [hz]; norm_num
  have htaus_ne : associatedScalarCurvature cov S p ≠ 0 := by
    obtain ⟨hA, hB⟩ := inner_originFrame_one
    obtain ⟨⟨hr00, _, _, _⟩, ⟨hr01, _, _, _⟩, _⟩ :=
      ricciTensor_components_of_hasCurvatureInvarianceAt
        (isMetricCompatible_leviCivitaConnection I4 (M := QuadCurved4 1))
        (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I4 (M := QuadCurved4 1))
        hR (isSkewCirculantFrame_originFrame 1)
    have hR1v : cov.riemannCurvatureTensor p (b 0) (b 2) (b 0) (b 2) = 1 / 32 := by
      rw [hcomp]
      have hz : (riemannZ 1 0 2 0 2 : ℝ) = (32 : ℤ) := by
        exact_mod_cast (by decide : riemannZ 1 0 2 0 2 = 32)
      rw [hz]; norm_num
    have hR2v : cov.riemannCurvatureTensor p (b 0) (b 1) (b 0) (b 1) = 1 / 64 := by
      rw [hcomp]
      have hz : (riemannZ 1 0 1 0 1 : ℝ) = (16 : ℤ) := by
        exact_mod_cast (by decide : riemannZ 1 0 1 0 1 = 16)
      rw [hz]; norm_num
    have hR3v : cov.riemannCurvatureTensor p (b 0) (b 1) (b 1) (b 2) = 1 / 64 := by
      rw [hcomp]
      have hz : (riemannZ 1 0 1 1 2 : ℝ) = (16 : ℤ) := by
        exact_mod_cast (by decide : riemannZ 1 0 1 1 2 = 16)
      rw [hz]; norm_num
    have hR4v : cov.riemannCurvatureTensor p (b 0) (b 1) (b 2) (b 3) = 1 / 64 := by
      rw [hcomp]
      have hz : (riemannZ 1 0 1 2 3 : ℝ) = (16 : ℤ) := by
        exact_mod_cast (by decide : riemannZ 1 0 1 2 3 = 16)
      rw [hz]; norm_num
    have hR5v : cov.riemannCurvatureTensor p (b 0) (b 1) (b 0) (b 2) = 0 := by
      rw [hcomp]
      have hz : (riemannZ 1 0 1 0 2 : ℝ) = (0 : ℤ) := by
        exact_mod_cast (by decide : riemannZ 1 0 1 0 2 = 0)
      rw [hz]; norm_num
    have hR6v : cov.riemannCurvatureTensor p (b 0) (b 1) (b 1) (b 3) = 0 := by
      rw [hcomp]
      have hz : (riemannZ 1 0 1 1 3 : ℝ) = (0 : ℤ) := by
        exact_mod_cast (by decide : riemannZ 1 0 1 1 3 = 0)
      rw [hz]; norm_num
    rw [hR1v, hR2v, hR5v, hR6v] at hr00
    rw [hR2v, hR3v, hR4v, hR5v, hR6v] at hr01
    rw [hA, hB] at hr00 hr01
    have hr00' : cov.ricciTensor p (b 0) (b 0) = -(1 / 14) := by
      dsimp only [cov, p, b]; rw [hr00]; norm_num
    have hr01' : cov.ricciTensor p (b 0) (b 1) = 1 / 56 := by
      dsimp only [cov, p, b]; rw [hr01]; norm_num
    have hAE := ricciTensor_eq_of_hasCurvatureInvarianceAt
      (isMetricCompatible_leviCivitaConnection I4 (M := QuadCurved4 1))
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I4 (M := QuadCurved4 1)) hR
    have h00 := hAE (b 0) (b 0)
    have h01 := hAE (b 0) (b 1)
    have hmat := (isSkewCirculantFrame_originFrame 1).matrix_assocMetric (S.inner_apply_eq p)
    have gt00 : assocMetric (S p) (b 0) (b 0) = 2 * ⟪b 0, b 1⟫ := by
      have h := congrFun (congrFun hmat 0) 0
      simp only [Matrix.of_apply, assocSkewCirculantGram_apply, Fin.isValue,
        Matrix.cons_val_zero] at h
      exact h
    have gt01 : assocMetric (S p) (b 0) (b 1) = ⟪b 0, b 0⟫ := by
      have h := congrFun (congrFun hmat 0) 1
      simp only [Matrix.of_apply, assocSkewCirculantGram_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact h
    rw [gt00, hA, hB] at h00
    rw [gt01, hA, hB] at h01
    dsimp only [cov, S, b, p] at h00 h01 hr00' hr01' ⊢
    rw [hr00'] at h00
    rw [hr01'] at h01
    linarith
  refine ⟨hR1, hR, hnonflat, htaus_ne,
    isAlmostEinsteinAt_of_hasCurvatureInvarianceAt
      (isMetricCompatible_leviCivitaConnection I4 (M := QuadCurved4 1))
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I4 (M := QuadCurved4 1)) hR, ?_⟩
  intro hE
  exact htaus_ne (associatedScalarCurvature_eq_zero_of_isEinsteinAt
    (isMetricCompatible_leviCivitaConnection I4 (M := QuadCurved4 1))
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I4 (M := QuadCurved4 1)) hR hE)

end QuadCurved4

end Papers.arxiv_2108_04569

end

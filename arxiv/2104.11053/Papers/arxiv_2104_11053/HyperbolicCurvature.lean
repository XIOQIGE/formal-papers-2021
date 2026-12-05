module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, Veselina Tavkova, "Almost
   paracontact almost paracomplex Riemannian manifolds as extensions of 2-dimensional
   space-forms", arXiv:2104.11053, https://arxiv.org/abs/2104.11053. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11053.HyperbolicCurvMixed

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Horizontal `(1, 3)`- and `(0, 4)`-Curvature Tensor of `𝒮(𝒩)` (`\eqref{S-Rxyz}`–`\eqref{S-Rxyzw}`)

This module proves the horizontal `(1, 3)`-curvature tensor formula `\eqref{S-Rxyz}` (eq. 1) and
the complete `(0, 4)`-Riemann curvature tensor identities `\eqref{S-Rxyzw}` on the 3-dimensional
hyperbolic extension `(𝒮(𝒩), φ, ξ, η, g)` over a 2-dimensional paracomplex space-form `(𝒩, P, h)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2104_11053

private theorem hyp_hor_hor_hor_combine_alg
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (curvN pi2v nComb lSh PlSh xi : V)
    (sHalf s c A : ℝ) (a1 a2 a3 b1 b2 b3 d1 d2 d3 d4 : ℝ)
    (gYZ gXZ gYPZ gXPZ : ℝ) (nLX nLY nPLX nPLY PX PY w1 w2 w3 : V)
    (hsHalf : sHalf = (1 / 2 : ℝ) * s)
    (hcurv : w1 - w2 - w3 = curvN)
    (hpi2 : gYPZ • PX - gXPZ • PY = pi2v)
    (hnComb : gYZ • nLX - gXZ • nLY - gYPZ • nPLX + gXPZ • nPLY = nComb)
    (hd1 : a1 + d1 - a2 - d3 - a3 = -(1 / 2 : ℝ) * s * A)
    (hd2 : b1 + d2 - b2 - d4 - b3 = -(1 / 2 : ℝ) * c * A) :
    (w1 + sHalf • (a1 • lSh - b1 • PlSh) - b1 • xi +
        (sHalf * d1) • lSh + (sHalf * gYZ) • nLX -
        ((sHalf * d2) • PlSh + (sHalf * gYPZ) • nPLX) - (d2 • xi + gYPZ • PX)) -
      (w2 + sHalf • (a2 • lSh - b2 • PlSh) - b2 • xi +
        (sHalf * d3) • lSh + (sHalf * gXZ) • nLY -
        ((sHalf * d4) • PlSh + (sHalf * gXPZ) • nPLY) - (d4 • xi + gXPZ • PY)) -
      (w3 + sHalf • (a3 • lSh - b3 • PlSh) - b3 • xi) =
      curvN - pi2v + ((1 / 2 : ℝ) * s) • nComb +
        ((1 / 4 : ℝ) * A) • (s • (c • PlSh - s • lSh) + (2 * c) • xi) := by
  subst hsHalf
  rw [← hcurv, ← hpi2, ← hnComb]
  have hL : (1 / 2 : ℝ) * s * (a1 + d1 - a2 - d3 - a3) =
      (1 / 4 : ℝ) * A * (s * (-s)) := by
    rw [hd1]; ring
  have hPL : -(1 / 2 : ℝ) * s * (b1 + d2 - b2 - d4 - b3) =
      (1 / 4 : ℝ) * A * (s * c) := by
    rw [hd2]; ring
  have hXi : -(b1 + d2 - b2 - d4 - b3) = (1 / 4 : ℝ) * A * (2 * c) := by
    rw [hd2]; ring
  calc (w1 + ((1 / 2 : ℝ) * s) • (a1 • lSh - b1 • PlSh) - b1 • xi +
          (((1 / 2 : ℝ) * s) * d1) • lSh + (((1 / 2 : ℝ) * s) * gYZ) • nLX -
          ((((1 / 2 : ℝ) * s) * d2) • PlSh + (((1 / 2 : ℝ) * s) * gYPZ) • nPLX) -
          (d2 • xi + gYPZ • PX)) -
        (w2 + ((1 / 2 : ℝ) * s) • (a2 • lSh - b2 • PlSh) - b2 • xi +
          (((1 / 2 : ℝ) * s) * d3) • lSh + (((1 / 2 : ℝ) * s) * gXZ) • nLY -
          ((((1 / 2 : ℝ) * s) * d4) • PlSh + (((1 / 2 : ℝ) * s) * gXPZ) • nPLY) -
          (d4 • xi + gXPZ • PY)) -
        (w3 + ((1 / 2 : ℝ) * s) • (a3 • lSh - b3 • PlSh) - b3 • xi)
      = (w1 - w2 - w3) - (gYPZ • PX - gXPZ • PY) +
          ((1 / 2 : ℝ) * s) • (gYZ • nLX - gXZ • nLY - gYPZ • nPLX + gXPZ • nPLY) +
          ((1 / 2 : ℝ) * s * (a1 + d1 - a2 - d3 - a3)) • lSh +
          (-(1 / 2 : ℝ) * s * (b1 + d2 - b2 - d4 - b3)) • PlSh +
          (-(b1 + d2 - b2 - d4 - b3)) • xi := by module
    _ = (w1 - w2 - w3) - (gYPZ • PX - gXPZ • PY) +
          ((1 / 2 : ℝ) * s) • (gYZ • nLX - gXZ • nLY - gYPZ • nPLX + gXPZ • nPLY) +
          ((1 / 4 : ℝ) * A * (s * (-s))) • lSh +
          ((1 / 4 : ℝ) * A * (s * c)) • PlSh +
          ((1 / 4 : ℝ) * A * (2 * c)) • xi := by
        rw [hL, hPL, hXi]
    _ = (w1 - w2 - w3) - (gYPZ • PX - gXPZ • PY) +
          ((1 / 2 : ℝ) * s) • (gYZ • nLX - gXZ • nLY - gYPZ • nPLX + gXPZ • nPLY) +
          ((1 / 4 : ℝ) * A) • (s • (c • PlSh - s • lSh) + (2 * c) • xi) := by
        module

section HyperbolicCurv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

private lemma hyp_hor_hor_pi_diff (Q : AlmostParacomplexMetricStructure J N)
    (p : HypManifold Q) (X' Y' Z' : Π y : N, TangentSpace J y) :
    pi1Bilin p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p)
        (hypHorLift (leeSharp Q) p) -
      pi2Bilin (hypApapR Q) p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p)
        (hypHorLift (leeSharp Q) p) =
      inner ℝ (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2) *
          Q.leeFormTheta p.ofWithMetric.2 (X' p.ofWithMetric.2) -
        inner ℝ (X' p.ofWithMetric.2) (Z' p.ofWithMetric.2) *
          Q.leeFormTheta p.ofWithMetric.2 (Y' p.ofWithMetric.2) -
        inner ℝ (Y' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2)) *
          Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (X' p.ofWithMetric.2)) +
        inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2)) *
          Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) := by
  change pi1Bilin p (ofHyp p (0, X' p.ofWithMetric.2)) (ofHyp p (0, Y' p.ofWithMetric.2))
      (ofHyp p (0, Z' p.ofWithMetric.2)) (ofHyp p (0, leeSharp Q p.ofWithMetric.2)) -
    pi2Bilin (hypApapR Q) p (ofHyp p (0, X' p.ofWithMetric.2)) (ofHyp p (0, Y' p.ofWithMetric.2))
      (ofHyp p (0, Z' p.ofWithMetric.2)) (ofHyp p (0, leeSharp Q p.ofWithMetric.2)) = _
  rw [hyp_pi1_sub_pi2_hor_eq,
    real_inner_comm (leeSharp Q p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (X' p.ofWithMetric.2)),
    real_inner_comm (leeSharp Q p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)),
    real_inner_comm (leeSharp Q p.ofWithMetric.2) (X' p.ofWithMetric.2),
    real_inner_comm (leeSharp Q p.ofWithMetric.2) (Y' p.ofWithMetric.2),
    inner_leeSharp, inner_leeSharp, inner_leeSharp, inner_leeSharp]

private lemma hyp_hor_hor_F_diff (Q : AlmostParacomplexMetricStructure J N)
    (hdim2 : Module.finrank ℝ F = 2) (p : HypManifold Q)
    (X' Y' : Π y : N, TangentSpace J y) (w0 : TangentSpace J p.ofWithMetric.2) :
    inner ℝ (Y' p.ofWithMetric.2)
        (Q.covDerivPOp p.ofWithMetric.2 (X' p.ofWithMetric.2) w0) -
      inner ℝ (X' p.ofWithMetric.2)
        (Q.covDerivPOp p.ofWithMetric.2 (Y' p.ofWithMetric.2) w0) =
    (1 / 2 : ℝ) *
      (inner ℝ (X' p.ofWithMetric.2) w0 *
          Q.leeFormTheta p.ofWithMetric.2 (Y' p.ofWithMetric.2) -
        inner ℝ (Y' p.ofWithMetric.2) w0 *
          Q.leeFormTheta p.ofWithMetric.2 (X' p.ofWithMetric.2) -
        inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 w0) *
          Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) +
        inner ℝ (Y' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 w0) *
          Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (X' p.ofWithMetric.2))) := by
  have hW1 := Q.tensorF_eq_W1_of_dim_two hdim2 p.ofWithMetric.2
  rw [real_inner_comm (Q.covDerivPOp p.ofWithMetric.2 (X' p.ofWithMetric.2) w0)
      (Y' p.ofWithMetric.2),
    real_inner_comm (Q.covDerivPOp p.ofWithMetric.2 (Y' p.ofWithMetric.2) w0)
      (X' p.ofWithMetric.2),
    ← Q.tensorF_def, ← Q.tensorF_def, hW1, hW1,
    Q.leeFormThetaStar_eq_neg_leeFormTheta_P, Q.leeFormThetaStar_eq_neg_leeFormTheta_P,
    Q.leeFormThetaStar_eq_neg_leeFormTheta_P,
    real_inner_comm (Y' p.ofWithMetric.2) (X' p.ofWithMetric.2),
    (Q.inner_P_right p.ofWithMetric.2 (Y' p.ofWithMetric.2) (X' p.ofWithMetric.2)).trans
      (real_inner_comm _ _)]
  ring

private lemma P_covDerivPOp_eq_neg_covDerivPOp_P (Q : AlmostParacomplexMetricStructure J N)
    (y : N) (u v : TangentSpace J y) :
    Q.P y (Q.covDerivPOp y u v) = -Q.covDerivPOp y u (Q.P y v) := by
  obtain ⟨X', _hX', hX'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u
  obtain ⟨Y', hY', hY'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ v
  have hPY' : ContMDiff J J.tangent ∞ (T% (fun z ↦ Q.P z (Y' z))) := Q.contMDiff_P_apply hY'
  have hPPY' : (fun z ↦ Q.P z (Q.P z (Y' z))) = Y' := funext fun z ↦ Q.P_apply_P z (Y' z)
  rw [← hX'p, ← hY'p, Q.covDerivPOp_eq_covDerivP X' hY',
    Q.covDerivPOp_eq_covDerivP X' hPY',
    AlmostParacomplexMetricStructure.covDerivP_def,
    AlmostParacomplexMetricStructure.covDerivP_def, hPPY', map_sub, Q.P_apply_P]
  abel

private lemma hyp_dgYZ_sub_dgXZ_sub_br (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : HypManifold Q)
    {X' Y' Z' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X'))
    (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (hZ' : ContMDiff J J.tangent ∞ (T% Z')) :
    inner ℝ (hypHorLift X' p) (hypHorLift (fun y ↦ leviCivitaConnection J N Z' y (Y' y)) p) +
      mvfderiv (𝓘(ℝ).prod J) (fun q : HypManifold Q ↦ inner ℝ (hypHorLift Y' q) (hypHorLift Z' q))
        p (hypHorLift X' p) -
      inner ℝ (hypHorLift Y' p) (hypHorLift (fun y ↦ leviCivitaConnection J N Z' y (X' y)) p) -
      mvfderiv (𝓘(ℝ).prod J) (fun q : HypManifold Q ↦ inner ℝ (hypHorLift X' q) (hypHorLift Z' q))
        p (hypHorLift Y' p) -
      inner ℝ (hypHorLift (mlieBracket J X' Y') p) (hypHorLift Z' p) =
      -(1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1) *
        (pi1Bilin p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p)
            (hypHorLift (leeSharp Q) p) -
          pi2Bilin (hypApapR Q) p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p)
            (hypHorLift (leeSharp Q) p)) := by
  have hmcH := isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ).prod J) (M := HypManifold Q)
  have htorsH := (CovariantDerivative.torsion_eq_zero_iff
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q))).mp
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection
      (I := 𝓘(ℝ).prod J) (M := HypManifold Q)).torsion
    (mdifferentiableAt_hypHorLift hX' p) (mdifferentiableAt_hypHorLift hY' p)
  rw [mlieBracket_hypHorLift_hypHorLift hX' hY'] at htorsH
  have hbr_inner : inner ℝ (hypHorLift (mlieBracket J X' Y') p) (hypHorLift Z' p) =
      inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
          (hypHorLift Y') p (hypHorLift X' p)) (hypHorLift Z' p) -
        inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
          (hypHorLift X') p (hypHorLift Y' p)) (hypHorLift Z' p) := by
    rw [← htorsH, inner_sub_left]
  have hd1 := hmcH.mvfderiv_inner_eq (hypHorLift X')
    (mdifferentiableAt_hypHorLift hY' p) (mdifferentiableAt_hypHorLift hZ' p)
  have hd2 := hmcH.mvfderiv_inner_eq (hypHorLift Y')
    (mdifferentiableAt_hypHorLift hX' p) (mdifferentiableAt_hypHorLift hZ' p)
  dsimp only at hd1 hd2
  rw [hd1, hd2, hbr_inner, hyp_leviCivita_hor_hor Q hX' hZ', hyp_leviCivita_hor_hor Q hY' hZ']
  have hsub :
      inner ℝ (hypHorLift (Q := Q) X' p)
          (hypHorLift (fun y ↦ leviCivitaConnection J N Z' y (Y' y)) p) +
        (inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) (hypHorLift Y') p
            (hypHorLift X' p)) (hypHorLift Z' p) +
          inner ℝ (hypHorLift Y' p)
            (hypHorLift (fun y ↦ leviCivitaConnection J N Z' y (X' y)) p +
              ((1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1)) •
                hypHorLift (fun y ↦
                  inner ℝ (hypHorLift X' p) (hypHorLift Z' p) • leeSharp Q y -
                    inner ℝ (hypHorLift X' p) (hypHorLift (fun z ↦ Q.P z (Z' z)) p) •
                      Q.P y (leeSharp Q y)) p -
              inner ℝ (hypHorLift X' p) (hypHorLift (fun z ↦ Q.P z (Z' z)) p) • hypXi p)) -
        inner ℝ (hypHorLift Y' p)
          (hypHorLift (fun y ↦ leviCivitaConnection J N Z' y (X' y)) p) -
        (inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) (hypHorLift X') p
            (hypHorLift Y' p)) (hypHorLift Z' p) +
          inner ℝ (hypHorLift X' p)
            (hypHorLift (fun y ↦ leviCivitaConnection J N Z' y (Y' y)) p +
              ((1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1)) •
                hypHorLift (fun y ↦
                  inner ℝ (hypHorLift Y' p) (hypHorLift Z' p) • leeSharp Q y -
                    inner ℝ (hypHorLift Y' p) (hypHorLift (fun z ↦ Q.P z (Z' z)) p) •
                      Q.P y (leeSharp Q y)) p -
              inner ℝ (hypHorLift Y' p) (hypHorLift (fun z ↦ Q.P z (Z' z)) p) • hypXi p)) -
        (inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) (hypHorLift Y') p
            (hypHorLift X' p)) (hypHorLift Z' p) -
          inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) (hypHorLift X') p
            (hypHorLift Y' p)) (hypHorLift Z' p)) =
      ((1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1)) *
        (inner ℝ (hypHorLift Y' p) (hypHorLift (fun y ↦
            inner ℝ (hypHorLift X' p) (hypHorLift Z' p) • leeSharp Q y -
              inner ℝ (hypHorLift X' p) (hypHorLift (fun z ↦ Q.P z (Z' z)) p) •
                Q.P y (leeSharp Q y)) p) -
          inner ℝ (hypHorLift X' p) (hypHorLift (fun y ↦
            inner ℝ (hypHorLift Y' p) (hypHorLift Z' p) • leeSharp Q y -
              inner ℝ (hypHorLift Y' p) (hypHorLift (fun z ↦ Q.P z (Z' z)) p) •
                Q.P y (leeSharp Q y)) p)) := by
    have hxiX : inner ℝ (hypHorLift (Q := Q) X' p) (hypXi p) = 0 := by
      simp [hypManifold_inner]
    have hxiY : inner ℝ (hypHorLift (Q := Q) Y' p) (hypXi p) = 0 := by
      simp [hypManifold_inner]
    simp only [inner_sub_right, inner_add_right, inner_smul_right, hxiX, hxiY, mul_zero, sub_zero]
    ring
  rw [hsub]
  have hsplit : ∀ (a b : ℝ) (U : Π y : N, TangentSpace J y),
      inner ℝ (hypHorLift (Q := Q) U p) (hypHorLift (fun y ↦ a • leeSharp Q y -
          b • Q.P y (leeSharp Q y)) p) =
        a * inner ℝ (hypHorLift U p) (hypHorLift (leeSharp Q) p) -
          b * inner ℝ (hypHorLift U p) (hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p) := by
    intro a b U
    have hvec : hypHorLift (Q := Q) (fun y ↦ a • leeSharp Q y - b • Q.P y (leeSharp Q y)) p =
        a • hypHorLift (leeSharp Q) p - b • hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p := by
      apply hyp_ext_tan <;> simp
    rw [hvec, inner_sub_right, inner_smul_right, inner_smul_right]
  have hφZ : (hypApapR Q).φ p (hypHorLift Z' p) = hypHorLift (fun y ↦ Q.P y (Z' y)) p := by
    rw [hypApapR_φ]; apply hyp_ext_tan <;> simp
  have hφL : (hypApapR Q).φ p (hypHorLift (leeSharp Q) p) =
      hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p := by
    rw [hypApapR_φ]; apply hyp_ext_tan <;> simp
  have hPX : inner ℝ (hypHorLift (Q := Q) X' p) (hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p) =
      inner ℝ ((hypApapR Q).φ p (hypHorLift X' p)) (hypHorLift (leeSharp Q) p) := by
    rw [← hφL, (hypApapR Q).inner_φ_right p]
  have hPY : inner ℝ (hypHorLift (Q := Q) Y' p) (hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p) =
      inner ℝ ((hypApapR Q).φ p (hypHorLift Y' p)) (hypHorLift (leeSharp Q) p) := by
    rw [← hφL, (hypApapR Q).inner_φ_right p]
  rw [hsplit, hsplit, hPX, hPY, pi1Bilin_apply, pi2Bilin_apply, hφZ]
  ring

private lemma hyp_dgYPZ_sub_dgXPZ_sub_br (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : HypManifold Q)
    {X' Y' Z' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X'))
    (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (hZ' : ContMDiff J J.tangent ∞ (T% Z')) :
    let PZ' : Π y : N, TangentSpace J y := fun y ↦ Q.P y (Z' y)
    inner ℝ (hypHorLift X' p)
        (hypHorLift (fun y ↦ Q.P y (leviCivitaConnection J N Z' y (Y' y))) p) +
      mvfderiv (𝓘(ℝ).prod J)
        (fun q : HypManifold Q ↦ inner ℝ (hypHorLift Y' q) (hypHorLift PZ' q)) p (hypHorLift X' p) -
      inner ℝ (hypHorLift Y' p)
        (hypHorLift (fun y ↦ Q.P y (leviCivitaConnection J N Z' y (X' y))) p) -
      mvfderiv (𝓘(ℝ).prod J)
        (fun q : HypManifold Q ↦ inner ℝ (hypHorLift X' q) (hypHorLift PZ' q)) p (hypHorLift Y' p) -
      inner ℝ (hypHorLift (mlieBracket J X' Y') p) (hypHorLift PZ' p) =
      -(1 / 2 : ℝ) * Real.cosh (2 * tCoord p.ofWithMetric.1) *
        (pi1Bilin p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p)
            (hypHorLift (leeSharp Q) p) -
          pi2Bilin (hypApapR Q) p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p)
            (hypHorLift (leeSharp Q) p)) := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  dsimp only
  have hPZ' : ContMDiff J J.tangent ∞ (T% (fun y ↦ Q.P y (Z' y))) := Q.contMDiff_P_apply hZ'
  have hmcH := isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ).prod J) (M := HypManifold Q)
  have htorsH := (CovariantDerivative.torsion_eq_zero_iff
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q))).mp
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection
      (I := 𝓘(ℝ).prod J) (M := HypManifold Q)).torsion
    (mdifferentiableAt_hypHorLift hX' p) (mdifferentiableAt_hypHorLift hY' p)
  rw [mlieBracket_hypHorLift_hypHorLift hX' hY'] at htorsH
  have hbr_inner :
      inner ℝ (hypHorLift (mlieBracket J X' Y') p) (hypHorLift (fun y ↦ Q.P y (Z' y)) p) =
      inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
          (hypHorLift Y') p (hypHorLift X' p)) (hypHorLift (fun y ↦ Q.P y (Z' y)) p) -
        inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
          (hypHorLift X') p (hypHorLift Y' p)) (hypHorLift (fun y ↦ Q.P y (Z' y)) p) := by
    rw [← htorsH, inner_sub_left]
  have hd1 := hmcH.mvfderiv_inner_eq (hypHorLift X')
    (mdifferentiableAt_hypHorLift hY' p) (mdifferentiableAt_hypHorLift hPZ' p)
  have hd2 := hmcH.mvfderiv_inner_eq (hypHorLift Y')
    (mdifferentiableAt_hypHorLift hX' p) (mdifferentiableAt_hypHorLift hPZ' p)
  dsimp only at hd1 hd2
  have hPPZ : (fun z ↦ Q.P z (Q.P z (Z' z))) = Z' := funext fun z ↦ Q.P_apply_P z (Z' z)
  rw [hd1, hd2, hbr_inner, hyp_leviCivita_hor_hor Q hX' hPZ',
    hyp_leviCivita_hor_hor Q hY' hPZ', hPPZ]
  have hcovX :
      leviCivitaConnection J N (fun y ↦ Q.P y (Z' y)) p.ofWithMetric.2 (X' p.ofWithMetric.2) =
      Q.covDerivPOp p.ofWithMetric.2 (X' p.ofWithMetric.2) (Z' p.ofWithMetric.2) +
        Q.P p.ofWithMetric.2
          (leviCivitaConnection J N Z' p.ofWithMetric.2 (X' p.ofWithMetric.2)) := by
    rw [Q.covDerivPOp_eq_covDerivP X' hZ', AlmostParacomplexMetricStructure.covDerivP_def]
    abel
  have hcovY :
      leviCivitaConnection J N (fun y ↦ Q.P y (Z' y)) p.ofWithMetric.2 (Y' p.ofWithMetric.2) =
      Q.covDerivPOp p.ofWithMetric.2 (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2) +
        Q.P p.ofWithMetric.2
          (leviCivitaConnection J N Z' p.ofWithMetric.2 (Y' p.ofWithMetric.2)) := by
    rw [Q.covDerivPOp_eq_covDerivP Y' hZ', AlmostParacomplexMetricStructure.covDerivP_def]
    abel
  have hsplit_hor : ∀ (a b : ℝ) (U : Π y : N, TangentSpace J y),
      inner ℝ (hypHorLift (Q := Q) U p) (hypHorLift (fun y ↦ a • leeSharp Q y -
          b • Q.P y (leeSharp Q y)) p) =
        a * inner ℝ (hypHorLift U p) (hypHorLift (leeSharp Q) p) -
          b * inner ℝ (hypHorLift U p) (hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p) := by
    intro a b U
    have hvec : hypHorLift (Q := Q) (fun y ↦ a • leeSharp Q y - b • Q.P y (leeSharp Q y)) p =
        a • hypHorLift (leeSharp Q) p - b • hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p := by
      apply hyp_ext_tan <;> simp
    rw [hvec, inner_sub_right, inner_smul_right, inner_smul_right]
  have hxiX : inner ℝ (hypHorLift (Q := Q) X' p) (hypXi p) = 0 := by simp [hypManifold_inner]
  have hxiY : inner ℝ (hypHorLift (Q := Q) Y' p) (hypXi p) = 0 := by simp [hypManifold_inner]
  have hcov_split :
      inner ℝ (hypHorLift (Q := Q) Y' p)
          (hypHorLift (fun y ↦ leviCivitaConnection J N (fun z ↦ Q.P z (Z' z)) y (X' y)) p) -
        inner ℝ (hypHorLift (Q := Q) X' p)
          (hypHorLift (fun y ↦ leviCivitaConnection J N (fun z ↦ Q.P z (Z' z)) y (Y' y)) p) =
        inner ℝ (hypHorLift Y' p)
            (hypHorLift (fun y ↦ Q.P y (leviCivitaConnection J N Z' y (X' y))) p) -
          inner ℝ (hypHorLift X' p)
            (hypHorLift (fun y ↦ Q.P y (leviCivitaConnection J N Z' y (Y' y))) p) +
          (Real.cosh (2 * tCoord p.ofWithMetric.1) *
              (inner ℝ (Y' p.ofWithMetric.2)
                  (Q.covDerivPOp p.ofWithMetric.2 (X' p.ofWithMetric.2) (Z' p.ofWithMetric.2)) -
                inner ℝ (X' p.ofWithMetric.2)
                  (Q.covDerivPOp p.ofWithMetric.2 (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2))) -
            Real.sinh (2 * tCoord p.ofWithMetric.1) *
              (inner ℝ (Y' p.ofWithMetric.2)
                  (Q.covDerivPOp p.ofWithMetric.2 (X' p.ofWithMetric.2)
                    (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2))) -
                inner ℝ (X' p.ofWithMetric.2)
                  (Q.covDerivPOp p.ofWithMetric.2 (Y' p.ofWithMetric.2)
                    (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2))))) := by
    simp only [hypManifold_inner, toHyp_hypHorLift, zero_mul, zero_add, hcovX, hcovY,
      inner_add_right, map_add, P_covDerivPOp_eq_neg_covDerivPOp_P, inner_neg_right]
    ring
  have hsub :
      inner ℝ (hypHorLift (Q := Q) X' p)
          (hypHorLift (fun y ↦ Q.P y (leviCivitaConnection J N Z' y (Y' y))) p) +
        (inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) (hypHorLift Y') p
            (hypHorLift X' p)) (hypHorLift (fun y ↦ Q.P y (Z' y)) p) +
          inner ℝ (hypHorLift Y' p)
            (hypHorLift (fun y ↦ leviCivitaConnection J N (fun z ↦ Q.P z (Z' z)) y (X' y)) p +
              ((1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1)) •
                hypHorLift (fun y ↦
                  inner ℝ (hypHorLift X' p) (hypHorLift (fun z ↦ Q.P z (Z' z)) p) • leeSharp Q y -
                    inner ℝ (hypHorLift X' p) (hypHorLift Z' p) • Q.P y (leeSharp Q y)) p -
              inner ℝ (hypHorLift X' p) (hypHorLift Z' p) • hypXi p)) -
        inner ℝ (hypHorLift Y' p)
          (hypHorLift (fun y ↦ Q.P y (leviCivitaConnection J N Z' y (X' y))) p) -
        (inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) (hypHorLift X') p
            (hypHorLift Y' p)) (hypHorLift (fun y ↦ Q.P y (Z' y)) p) +
          inner ℝ (hypHorLift X' p)
            (hypHorLift (fun y ↦ leviCivitaConnection J N (fun z ↦ Q.P z (Z' z)) y (Y' y)) p +
              ((1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1)) •
                hypHorLift (fun y ↦
                  inner ℝ (hypHorLift Y' p) (hypHorLift (fun z ↦ Q.P z (Z' z)) p) • leeSharp Q y -
                    inner ℝ (hypHorLift Y' p) (hypHorLift Z' p) • Q.P y (leeSharp Q y)) p -
              inner ℝ (hypHorLift Y' p) (hypHorLift Z' p) • hypXi p)) -
        (inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) (hypHorLift Y') p
            (hypHorLift X' p)) (hypHorLift (fun y ↦ Q.P y (Z' y)) p) -
          inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) (hypHorLift X') p
            (hypHorLift Y' p)) (hypHorLift (fun y ↦ Q.P y (Z' y)) p)) =
      (Real.cosh (2 * tCoord p.ofWithMetric.1) *
          (inner ℝ (Y' p.ofWithMetric.2)
              (Q.covDerivPOp p.ofWithMetric.2 (X' p.ofWithMetric.2) (Z' p.ofWithMetric.2)) -
            inner ℝ (X' p.ofWithMetric.2)
              (Q.covDerivPOp p.ofWithMetric.2 (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2))) -
        Real.sinh (2 * tCoord p.ofWithMetric.1) *
          (inner ℝ (Y' p.ofWithMetric.2)
              (Q.covDerivPOp p.ofWithMetric.2 (X' p.ofWithMetric.2)
                (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2))) -
            inner ℝ (X' p.ofWithMetric.2)
              (Q.covDerivPOp p.ofWithMetric.2 (Y' p.ofWithMetric.2)
                (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2))))) +
      ((1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1)) *
        ((inner ℝ (hypHorLift X' p) (hypHorLift (fun z ↦ Q.P z (Z' z)) p) *
            inner ℝ (hypHorLift Y' p) (hypHorLift (leeSharp Q) p) -
          inner ℝ (hypHorLift X' p) (hypHorLift Z' p) *
            inner ℝ (hypHorLift Y' p) (hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p)) -
         (inner ℝ (hypHorLift Y' p) (hypHorLift (fun z ↦ Q.P z (Z' z)) p) *
            inner ℝ (hypHorLift X' p) (hypHorLift (leeSharp Q) p) -
          inner ℝ (hypHorLift Y' p) (hypHorLift Z' p) *
            inner ℝ (hypHorLift X' p) (hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p))) := by
    simp only [inner_sub_right, inner_add_right, inner_smul_right, hxiX, hxiY, mul_zero, sub_zero,
      hsplit_hor]
    linear_combination hcov_split
  have hXY_inner : ∀ (U V : Π y : N, TangentSpace J y),
      inner ℝ (hypHorLift (Q := Q) U p) (hypHorLift V p) =
        Real.cosh (2 * tCoord p.ofWithMetric.1) *
            inner ℝ (U p.ofWithMetric.2) (V p.ofWithMetric.2) +
          Real.sinh (2 * tCoord p.ofWithMetric.1) *
            inner ℝ (U p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (V p.ofWithMetric.2)) := by
    intro U V; rw [hypManifold_inner]; simp
  have hL_lSh : ∀ (U : Π y : N, TangentSpace J y),
      inner ℝ (U p.ofWithMetric.2) (leeSharp Q p.ofWithMetric.2) =
        Q.leeFormTheta p.ofWithMetric.2 (U p.ofWithMetric.2) := fun U ↦ by
    rw [real_inner_comm, inner_leeSharp]
  have hL_PlSh : ∀ (U : Π y : N, TangentSpace J y),
      inner ℝ (U p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (leeSharp Q p.ofWithMetric.2)) =
        Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (U p.ofWithMetric.2)) := fun U ↦ by
    rw [Q.inner_P_right, real_inner_comm, inner_leeSharp]
  rw [hsub, hyp_hor_hor_F_diff Q hdim2 p X' Y' (Z' p.ofWithMetric.2),
    hyp_hor_hor_F_diff Q hdim2 p X' Y' (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2)),
    hyp_hor_hor_pi_diff,
    hXY_inner X' (leeSharp Q), hXY_inner Y' (leeSharp Q),
    hXY_inner X' (fun y ↦ Q.P y (leeSharp Q y)),
    hXY_inner Y' (fun y ↦ Q.P y (leeSharp Q y)),
    hXY_inner X' Z', hXY_inner Y' Z',
    hXY_inner X' (fun y ↦ Q.P y (Z' y)), hXY_inner Y' (fun y ↦ Q.P y (Z' y))]
  simp only [Q.P_apply_P, hL_lSh, hL_PlSh]
  have hcs : Real.cosh (2 * tCoord p.ofWithMetric.1) ^ 2 -
      Real.sinh (2 * tCoord p.ofWithMetric.1) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  linear_combination
    (1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1) *
      (inner ℝ (X' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2)) *
          Q.leeFormTheta p.ofWithMetric.2 (Y' p.ofWithMetric.2) -
        inner ℝ (Y' p.ofWithMetric.2) (Q.P p.ofWithMetric.2 (Z' p.ofWithMetric.2)) *
          Q.leeFormTheta p.ofWithMetric.2 (X' p.ofWithMetric.2) -
        inner ℝ (X' p.ofWithMetric.2) (Z' p.ofWithMetric.2) *
          Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (Y' p.ofWithMetric.2)) +
        inner ℝ (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2) *
          Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 (X' p.ofWithMetric.2))) * hcs

private lemma hyp_k_pi1_sub_pi2_eq (Q : AlmostParacomplexMetricStructure J N)
    (k' : N → ℝ) (p : HypManifold Q) (u' v' w' : TangentSpace J p.ofWithMetric.2) :
    k' p.ofWithMetric.2 •
        (Real.cosh (2 * tCoord p.ofWithMetric.1) •
            pi1 p (ofHyp p (0, u')) (ofHyp p (0, v')) (ofHyp p (0, w')) -
          Real.sinh (2 * tCoord p.ofWithMetric.1) •
            (hypApapR Q).φ p
              (pi2 (hypApapR Q) p (ofHyp p (0, u')) (ofHyp p (0, v')) (ofHyp p (0, w')))) =
      ofHyp p (0, k' p.ofWithMetric.2 • (inner ℝ v' w' • u' - inner ℝ u' w' • v')) := by
  have hφ : ∀ a : TangentSpace J p.ofWithMetric.2,
      (hypApapR Q).φ p (ofHyp p (0, a)) = ofHyp p (0, Q.P p.ofWithMetric.2 a) := by
    intro a; rw [hypApapR_φ]; apply hyp_ext_tan <;> simp
  have hcs : Real.cosh (2 * tCoord p.ofWithMetric.1) ^ 2 -
      Real.sinh (2 * tCoord p.ofWithMetric.1) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (2 * tCoord p.ofWithMetric.1)
  apply hyp_ext_tan
  · simp [pi1_def, pi2_def]
  · simp only [pi1_def, pi2_def, hφ, map_sub, map_smul, hypManifold_inner, toHyp_sub, toHyp_smul,
      toHyp_ofHyp, Prod.snd_sub, Prod.smul_snd, zero_mul, zero_add, Q.P_apply_P]
    calc k' p.ofWithMetric.2 •
          (Real.cosh (2 * tCoord p.ofWithMetric.1) •
              ((Real.cosh (2 * tCoord p.ofWithMetric.1) * inner ℝ v' w' +
                  Real.sinh (2 * tCoord p.ofWithMetric.1) *
                    inner ℝ v' (Q.P p.ofWithMetric.2 w')) • u' -
                (Real.cosh (2 * tCoord p.ofWithMetric.1) * inner ℝ u' w' +
                  Real.sinh (2 * tCoord p.ofWithMetric.1) *
                    inner ℝ u' (Q.P p.ofWithMetric.2 w')) • v') -
            Real.sinh (2 * tCoord p.ofWithMetric.1) •
              ((Real.cosh (2 * tCoord p.ofWithMetric.1) * inner ℝ v' (Q.P p.ofWithMetric.2 w') +
                  Real.sinh (2 * tCoord p.ofWithMetric.1) * inner ℝ v' w') • u' -
                (Real.cosh (2 * tCoord p.ofWithMetric.1) * inner ℝ u' (Q.P p.ofWithMetric.2 w') +
                  Real.sinh (2 * tCoord p.ofWithMetric.1) * inner ℝ u' w') • v'))
        = (k' p.ofWithMetric.2 * (Real.cosh (2 * tCoord p.ofWithMetric.1) ^ 2 -
            Real.sinh (2 * tCoord p.ofWithMetric.1) ^ 2)) •
            (inner ℝ v' w' • u' - inner ℝ u' w' • v') := by module
      _ = k' p.ofWithMetric.2 • (inner ℝ v' w' • u' - inner ℝ u' w' • v') := by
          rw [hcs, mul_one]

private lemma hyp_hor_hor_cov_expand (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : HypManifold Q)
    {A' U' Z' : Π y : N, TangentSpace J y}
    (hA' : ContMDiff J J.tangent ∞ (T% A'))
    (hU' : ContMDiff J J.tangent ∞ (T% U'))
    (hZ' : ContMDiff J J.tangent ∞ (T% Z')) :
    let sHalf := (1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1)
    let gUZ := inner ℝ (hypHorLift U' p) (hypHorLift Z' p)
    let gUPZ := inner ℝ (hypHorLift U' p) (hypHorLift (fun y ↦ Q.P y (Z' y)) p)
    let dgUZ := mvfderiv (𝓘(ℝ).prod J)
      (fun q : HypManifold Q ↦ inner ℝ (hypHorLift U' q) (hypHorLift Z' q)) p (hypHorLift A' p)
    let dgUPZ := mvfderiv (𝓘(ℝ).prod J)
      (fun q : HypManifold Q ↦
        inner ℝ (hypHorLift U' q) (hypHorLift (fun y ↦ Q.P y (Z' y)) q)) p (hypHorLift A' p)
    leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
      (fun q : HypManifold Q ↦
        leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) (hypHorLift Z') q (hypHorLift U' q))
      p (hypHorLift A' p) =
    hypHorLift (fun z ↦ leviCivitaConnection J N
      (fun w ↦ leviCivitaConnection J N Z' w (U' w)) z (A' z)) p +
    sHalf •
      (inner ℝ (hypHorLift A' p) (hypHorLift (fun w ↦ leviCivitaConnection J N Z' w (U' w)) p) •
          hypHorLift (leeSharp Q) p -
        inner ℝ (hypHorLift A' p)
          (hypHorLift (fun z ↦ Q.P z (leviCivitaConnection J N Z' z (U' z))) p) •
          hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p) -
    inner ℝ (hypHorLift A' p)
      (hypHorLift (fun z ↦ Q.P z (leviCivitaConnection J N Z' z (U' z))) p) • hypXi p +
    (sHalf * dgUZ) • hypHorLift (leeSharp Q) p +
    (sHalf * gUZ) • leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
      (hypHorLift (leeSharp Q)) p (hypHorLift A' p) -
    ((sHalf * dgUPZ) • hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p +
      (sHalf * gUPZ) • leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
        (hypHorLift (fun y ↦ Q.P y (leeSharp Q y))) p (hypHorLift A' p)) -
    (dgUPZ • hypXi p + gUPZ • hypHorLift (fun y ↦ Q.P y (A' y)) p) := by
  have hPZ' : ContMDiff J J.tangent ∞ (T% (fun y ↦ Q.P y (Z' y))) := Q.contMDiff_P_apply hZ'
  let sHalf : HypManifold Q → ℝ :=
    fun q ↦ (1 / 2 : ℝ) * Real.sinh (2 * tCoord q.ofWithMetric.1)
  let gUZ : HypManifold Q → ℝ := fun q ↦ inner ℝ (hypHorLift U' q) (hypHorLift Z' q)
  let gUPZ : HypManifold Q → ℝ :=
    fun q ↦ inner ℝ (hypHorLift U' q) (hypHorLift (fun y ↦ Q.P y (Z' y)) q)
  have hN_UZ : (fun q : HypManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) (hypHorLift Z') q (hypHorLift U' q)) =
      hypHorLift (fun y ↦ leviCivitaConnection J N Z' y (U' y)) +
        (sHalf * gUZ) • hypHorLift (leeSharp Q) -
        (sHalf * gUPZ) • hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) -
        gUPZ • hypXi := by
    funext q
    rw [hyp_leviCivita_hor_hor Q hU' hZ']
    apply hyp_ext_tan
    · simp [gUPZ]
    · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply', Pi.mul_apply, toHyp_sub, toHyp_add,
        toHyp_smul, toHyp_hypHorLift, toHyp_hypXi, Prod.snd_sub, Prod.snd_add, Prod.smul_snd,
        smul_zero, sub_zero, sHalf, gUZ, gUPZ, smul_sub, smul_smul]
      abel
  have hNabla'UZ : ContMDiff J J.tangent ∞ (T% (fun y ↦ leviCivitaConnection J N Z' y (U' y))) :=
    contMDiff_leviCivita_apply_hyp hU' hZ'
  have hsHalf_md : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) sHalf p :=
    contMDiff_sinhHalf_hyp.mdifferentiableAt (by simp)
  have hgUZ_md : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) gUZ p :=
    mdifferentiableAt_hypHorInner hU' hZ' p
  have hgUPZ_md : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) gUPZ p :=
    mdifferentiableAt_hypHorInner hU' hPZ' p
  have hθ_md : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (hypHorLift (Q := Q) (leeSharp Q))) p :=
    mdifferentiableAt_hypHorLift (contMDiff_leeSharp Q) p
  have hPθ_md : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (hypHorLift (Q := Q) (fun y ↦ Q.P y (leeSharp Q y)))) p :=
    mdifferentiableAt_hypHorLift (contMDiff_P_leeSharp Q) p
  have hXi_md : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (hypXi (Q := Q))) p := contMDiff_hypXi.mdifferentiableAt (by simp)
  have hs1_UZ : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (hypHorLift (Q := Q) (fun y ↦ leviCivitaConnection J N Z' y (U' y)))) p :=
    mdifferentiableAt_hypHorLift hNabla'UZ p
  have hs2 := (hsHalf_md.mul hgUZ_md).smul_section hθ_md
  have hs3 := (hsHalf_md.mul hgUPZ_md).smul_section hPθ_md
  have hs4 := hgUPZ_md.smul_section hXi_md
  have hc := (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).isCovariantDerivativeOnUniv
  rw [hN_UZ,
    hc.sub (mdifferentiableAt_sub_section (mdifferentiableAt_add_section hs1_UZ hs2) hs3) hs4
      (Set.mem_univ p),
    hc.sub (mdifferentiableAt_add_section hs1_UZ hs2) hs3 (Set.mem_univ p),
    hc.add hs1_UZ hs2 (Set.mem_univ p),
    sub_apply, sub_apply, add_apply,
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).covariantDerivative_smul_section_apply
      (hsHalf_md.mul hgUZ_md) hθ_md (hypHorLift A' p),
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).covariantDerivative_smul_section_apply
      (hsHalf_md.mul hgUPZ_md) hPθ_md (hypHorLift A' p),
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).covariantDerivative_smul_section_apply
      hgUPZ_md hXi_md (hypHorLift A' p),
    Pi.mul_apply, Pi.mul_apply,
    mvfderiv_mul_hyp hsHalf_md hgUZ_md, mvfderiv_mul_hyp hsHalf_md hgUPZ_md,
    hyp_leviCivita_hor_hor Q hA' hNabla'UZ, hyp_leviCivita_hor_xi hA']
  have hd_sHalf : mvfderiv (𝓘(ℝ).prod J) sHalf p (hypHorLift A' p) = 0 := by
    simpa [sHalf] using mvfderiv_sinhHalf_hyp_apply p (hypHorLift A' p)
  rw [hd_sHalf]
  have hsplit : hypHorLift (Q := Q) (fun y ↦
      inner ℝ (hypHorLift A' p) (hypHorLift (fun w ↦ leviCivitaConnection J N Z' w (U' w)) p) •
        leeSharp Q y -
      inner ℝ (hypHorLift A' p)
        (hypHorLift (fun z ↦ Q.P z (leviCivitaConnection J N Z' z (U' z))) p) •
        Q.P y (leeSharp Q y)) p =
      inner ℝ (hypHorLift A' p) (hypHorLift (fun w ↦ leviCivitaConnection J N Z' w (U' w)) p) •
        hypHorLift (leeSharp Q) p -
      inner ℝ (hypHorLift A' p)
        (hypHorLift (fun z ↦ Q.P z (leviCivitaConnection J N Z' z (U' z))) p) •
        hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p := by
    apply hyp_ext_tan <;> simp
  rw [hsplit]
  dsimp only [sHalf, gUZ, gUPZ]
  simp only [mul_zero, add_zero]
  abel

private lemma hyp_curvature_hor_hor_hor_sections (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] {k' : N → ℝ}
    (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k')
    (p : HypManifold Q) {X' Y' Z' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X'))
    (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (hZ' : ContMDiff J J.tangent ∞ (T% Z')) :
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor p
        (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p) =
      k' p.ofWithMetric.2 •
        (Real.cosh (2 * tCoord p.ofWithMetric.1) •
            pi1 p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p) -
          Real.sinh (2 * tCoord p.ofWithMetric.1) •
            (hypApapR Q).φ p
              (pi2 (hypApapR Q) p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p))) -
      pi2 (hypApapR Q) p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p) +
      ((1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1)) •
        (inner ℝ (hypHorLift Y' p) (hypHorLift Z' p) •
            leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
              (hypHorLift (leeSharp Q)) p (hypHorLift X' p) -
          inner ℝ (hypHorLift X' p) (hypHorLift Z' p) •
            leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
              (hypHorLift (leeSharp Q)) p (hypHorLift Y' p) -
          inner ℝ (hypHorLift Y' p) ((hypApapR Q).φ p (hypHorLift Z' p)) •
            leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
              (hypHorLift (fun y ↦ Q.P y (leeSharp Q y))) p (hypHorLift X' p) +
          inner ℝ (hypHorLift X' p) ((hypApapR Q).φ p (hypHorLift Z' p)) •
            leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
              (hypHorLift (fun y ↦ Q.P y (leeSharp Q y))) p (hypHorLift Y' p)) +
      ((1 / 4 : ℝ) *
        (pi1Bilin p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p)
            (hypHorLift (leeSharp Q) p) -
          pi2Bilin (hypApapR Q) p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p)
            (hypHorLift (leeSharp Q) p))) •
        (Real.sinh (2 * tCoord p.ofWithMetric.1) •
            (hypApapR Q).φ p (hypLeeSharpHor Q p) +
          (2 * Real.cosh (2 * tCoord p.ofWithMetric.1)) • hypXi p) := by
  have hcurv := (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor_apply p
    (contMDiff_hypHorLift hX') (contMDiff_hypHorLift hY') (contMDiff_hypHorLift hZ')
  rw [hcurv, CovariantDerivative.curvatureOperator_apply,
    mlieBracket_hypHorLift_hypHorLift hX' hY']
  have hbrXY : ContMDiff J J.tangent ∞ (T% (mlieBracket J X' Y')) :=
    VectorField.contMDiff_mlieBracket hX' hY'
  have hterm1 := hyp_hor_hor_cov_expand Q p hX' hY' hZ'
  have hterm2 := hyp_hor_hor_cov_expand Q p hY' hX' hZ'
  have hterm3 :
      leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q) (hypHorLift Z') p
          (hypHorLift (mlieBracket J X' Y') p) =
        hypHorLift (fun z ↦ leviCivitaConnection J N Z' z (mlieBracket J X' Y' z)) p +
          ((1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1)) •
            (inner ℝ (hypHorLift (mlieBracket J X' Y') p) (hypHorLift Z' p) •
                hypHorLift (leeSharp Q) p -
              inner ℝ (hypHorLift (mlieBracket J X' Y') p)
                (hypHorLift (fun z ↦ Q.P z (Z' z)) p) •
                hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p) -
          inner ℝ (hypHorLift (mlieBracket J X' Y') p)
            (hypHorLift (fun z ↦ Q.P z (Z' z)) p) • hypXi p := by
    rw [hyp_leviCivita_hor_hor Q hbrXY hZ']
    have hsplit : hypHorLift (Q := Q) (fun y ↦
        inner ℝ (hypHorLift (mlieBracket J X' Y') p) (hypHorLift Z' p) • leeSharp Q y -
        inner ℝ (hypHorLift (mlieBracket J X' Y') p)
          (hypHorLift (fun z ↦ Q.P z (Z' z)) p) • Q.P y (leeSharp Q y)) p =
        inner ℝ (hypHorLift (mlieBracket J X' Y') p) (hypHorLift Z' p) •
          hypHorLift (leeSharp Q) p -
        inner ℝ (hypHorLift (mlieBracket J X' Y') p)
          (hypHorLift (fun z ↦ Q.P z (Z' z)) p) •
          hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p := by
      apply hyp_ext_tan <;> simp
    rw [hsplit]
  have hcurvN_eq :
      hypHorLift (fun z ↦ leviCivitaConnection J N
        (fun w ↦ leviCivitaConnection J N Z' w (Y' w)) z (X' z)) p -
      hypHorLift (fun z ↦ leviCivitaConnection J N
        (fun w ↦ leviCivitaConnection J N Z' w (X' w)) z (Y' z)) p -
      hypHorLift (fun z ↦ leviCivitaConnection J N Z' z (mlieBracket J X' Y' z)) p =
      k' p.ofWithMetric.2 •
        (Real.cosh (2 * tCoord p.ofWithMetric.1) •
            pi1 p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p) -
          Real.sinh (2 * tCoord p.ofWithMetric.1) •
            (hypApapR Q).φ p
              (pi2 (hypApapR Q) p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p))) := by
    have hcurvN := (leviCivitaConnection J N).curvatureTensor_apply p.ofWithMetric.2 hX' hY' hZ'
    rw [CovariantDerivative.curvatureOperator_apply] at hcurvN
    have hsf := hk'.2 p.ofWithMetric.2 (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2)
      (Z' p.ofWithMetric.2)
    rw [hcurvN] at hsf
    change _ = k' p.ofWithMetric.2 •
        (Real.cosh (2 * tCoord p.ofWithMetric.1) •
            pi1 p (ofHyp p (0, X' p.ofWithMetric.2)) (ofHyp p (0, Y' p.ofWithMetric.2))
              (ofHyp p (0, Z' p.ofWithMetric.2)) -
          Real.sinh (2 * tCoord p.ofWithMetric.1) •
            (hypApapR Q).φ p
              (pi2 (hypApapR Q) p (ofHyp p (0, X' p.ofWithMetric.2))
                (ofHyp p (0, Y' p.ofWithMetric.2)) (ofHyp p (0, Z' p.ofWithMetric.2))))
    rw [hyp_k_pi1_sub_pi2_eq Q k' p (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2)
      (Z' p.ofWithMetric.2)]
    apply hyp_ext_tan
    · simp
    · simpa using hsf
  have hpi2_eq :
      inner ℝ (hypHorLift Y' p) (hypHorLift (fun y ↦ Q.P y (Z' y)) p) •
          hypHorLift (fun y ↦ Q.P y (X' y)) p -
        inner ℝ (hypHorLift X' p) (hypHorLift (fun y ↦ Q.P y (Z' y)) p) •
          hypHorLift (fun y ↦ Q.P y (Y' y)) p =
      pi2 (hypApapR Q) p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p) := by
    have hφ : ∀ a : TangentSpace J p.ofWithMetric.2,
        (hypApapR Q).φ p (ofHyp p (0, a)) = ofHyp p (0, Q.P p.ofWithMetric.2 a) := by
      intro a; rw [hypApapR_φ]; apply hyp_ext_tan <;> simp
    change _ = pi2 (hypApapR Q) p (ofHyp p (0, X' p.ofWithMetric.2))
      (ofHyp p (0, Y' p.ofWithMetric.2)) (ofHyp p (0, Z' p.ofWithMetric.2))
    rw [pi2_def, hφ, hφ, hφ]
    rfl
  have hφZ : (hypApapR Q).φ p (hypHorLift Z' p) = hypHorLift (fun y ↦ Q.P y (Z' y)) p := by
    rw [hypApapR_φ]; apply hyp_ext_tan <;> simp
  have hφLee : (hypApapR Q).φ p (hypLeeSharpHor Q p) =
      Real.cosh (2 * tCoord p.ofWithMetric.1) • hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p -
        Real.sinh (2 * tCoord p.ofWithMetric.1) • hypHorLift (leeSharp Q) p := by
    rw [hypLeeSharpHor_eq, map_sub, map_smul, map_smul, hypApapR_φ]
    have h1 : hypPhi p (hypHorLift (Q := Q) (leeSharp Q) p) =
        hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p := by apply hyp_ext_tan <;> simp
    have h2 : hypPhi p (hypHorLift (Q := Q) (fun y ↦ Q.P y (leeSharp Q y)) p) =
        hypHorLift (leeSharp Q) p := by apply hyp_ext_tan <;> simp [Q.P_apply_P]
    rw [h1, h2]
  have hd1 := hyp_dgYZ_sub_dgXZ_sub_br Q p hX' hY' hZ'
  have hd2 := hyp_dgYPZ_sub_dgXPZ_sub_br Q p hX' hY' hZ'
  dsimp only at hd1 hd2 hterm1 hterm2
  rw [hterm1, hterm2, hterm3, hφZ, hφLee]
  exact hyp_hor_hor_hor_combine_alg
    (k' p.ofWithMetric.2 •
      (Real.cosh (2 * tCoord p.ofWithMetric.1) •
          pi1 p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p) -
        Real.sinh (2 * tCoord p.ofWithMetric.1) •
          (hypApapR Q).φ p
            (pi2 (hypApapR Q) p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p))))
    (pi2 (hypApapR Q) p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p))
    (inner ℝ (hypHorLift Y' p) (hypHorLift Z' p) •
        leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
          (hypHorLift (leeSharp Q)) p (hypHorLift X' p) -
      inner ℝ (hypHorLift X' p) (hypHorLift Z' p) •
        leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
          (hypHorLift (leeSharp Q)) p (hypHorLift Y' p) -
      inner ℝ (hypHorLift Y' p) (hypHorLift (fun y ↦ Q.P y (Z' y)) p) •
        leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
          (hypHorLift (fun y ↦ Q.P y (leeSharp Q y))) p (hypHorLift X' p) +
      inner ℝ (hypHorLift X' p) (hypHorLift (fun y ↦ Q.P y (Z' y)) p) •
        leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
          (hypHorLift (fun y ↦ Q.P y (leeSharp Q y))) p (hypHorLift Y' p))
    (hypHorLift (leeSharp Q) p) (hypHorLift (fun y ↦ Q.P y (leeSharp Q y)) p) (hypXi p)
    ((1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1))
    (Real.sinh (2 * tCoord p.ofWithMetric.1)) (Real.cosh (2 * tCoord p.ofWithMetric.1))
    (pi1Bilin p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p)
        (hypHorLift (leeSharp Q) p) -
      pi2Bilin (hypApapR Q) p (hypHorLift X' p) (hypHorLift Y' p) (hypHorLift Z' p)
        (hypHorLift (leeSharp Q) p))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl hcurvN_eq hpi2_eq rfl hd1 hd2

/-- Formula `\eqref{S-Rxyz}` (eq. 1): horizontal `(1, 3)`-curvature tensor `R(x', y') z'` on
`𝒮(𝒩)` over a 2-dimensional paracomplex space-form `(𝒩, P, h)` of curvature `k'`. -/
theorem hyp_curvature_hor_hor_hor (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] {k' : N → ℝ}
    (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k')
    (p : HypManifold Q) (u' v' w' : TangentSpace J p.ofWithMetric.2) :
    let x' := ofHyp p (0, u')
    let y' := ofHyp p (0, v')
    let z' := ofHyp p (0, w')
    (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).curvatureTensor p x' y' z' =
      k' p.ofWithMetric.2 •
        (Real.cosh (2 * tCoord p.ofWithMetric.1) • pi1 p x' y' z' -
          Real.sinh (2 * tCoord p.ofWithMetric.1) •
            (hypApapR Q).φ p (pi2 (hypApapR Q) p x' y' z')) -
      pi2 (hypApapR Q) p x' y' z' +
      ((1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1)) •
        (inner ℝ y' z' •
            leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
              (hypHorLift (leeSharp Q)) p x' -
          inner ℝ x' z' •
            leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
              (hypHorLift (leeSharp Q)) p y' -
          inner ℝ y' ((hypApapR Q).φ p z') •
            leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
              (hypHorLift (fun y ↦ Q.P y (leeSharp Q y))) p x' +
          inner ℝ x' ((hypApapR Q).φ p z') •
            leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
              (hypHorLift (fun y ↦ Q.P y (leeSharp Q y))) p y') +
      ((1 / 4 : ℝ) *
        (pi1Bilin p x' y' z' (hypHorLift (leeSharp Q) p) -
          pi2Bilin (hypApapR Q) p x' y' z' (hypHorLift (leeSharp Q) p))) •
        (Real.sinh (2 * tCoord p.ofWithMetric.1) •
            (hypApapR Q).φ p (hypLeeSharpHor Q p) +
          (2 * Real.cosh (2 * tCoord p.ofWithMetric.1)) • hypXi p) := by
  dsimp only
  obtain ⟨X', hX', hX'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u'
  obtain ⟨Y', hY', hY'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ v'
  obtain ⟨Z', hZ', hZ'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ w'
  have hU : hypHorLift (Q := Q) X' p = ofHyp p (0, u') := by
    apply hyp_ext_tan <;> simp [hX'p]
  have hV : hypHorLift (Q := Q) Y' p = ofHyp p (0, v') := by
    apply hyp_ext_tan <;> simp [hY'p]
  have hW : hypHorLift (Q := Q) Z' p = ofHyp p (0, w') := by
    apply hyp_ext_tan <;> simp [hZ'p]
  rw [← hU, ← hV, ← hW]
  exact hyp_curvature_hor_hor_hor_sections Q hk' p hX' hY' hZ'

/-! ### `(0, 4)`-Riemann Curvature Tensor Formulas (`\eqref{S-Rxyzw}`) -/

/-- Formula `\eqref{S-Rxyzw}`: `(0, 4)`-curvature tensor identities on `𝒮(𝒩)` over a
2-dimensional paracomplex space-form `(𝒩, P, h)` of sectional curvature `k'`. -/
theorem hyp_riemannCurvatureTensor_eq (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] {k' : N → ℝ}
    (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k')
    (p : HypManifold Q) (u' v' w' z' : TangentSpace J p.ofWithMetric.2) :
    let R4 := (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)).riemannCurvatureTensor p
    let x' := ofHyp p (0, u')
    let y' := ofHyp p (0, v')
    let z0 := ofHyp p (0, w')
    let w0 := ofHyp p (0, z')
    R4 x' y' z0 w0 =
      k' p.ofWithMetric.2 *
        (Real.cosh (2 * tCoord p.ofWithMetric.1) * pi1Bilin p x' y' z0 w0 -
          Real.sinh (2 * tCoord p.ofWithMetric.1) *
            pi2Bilin (hypApapR Q) p x' y' z0 ((hypApapR Q).φ p w0)) -
      pi2Bilin (hypApapR Q) p x' y' z0 w0 +
      (1 / 2 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1) *
        (inner ℝ y' z0 *
            inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
              (hypHorLift (leeSharp Q)) p x') w0 -
          inner ℝ x' z0 *
            inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
              (hypHorLift (leeSharp Q)) p y') w0 -
          inner ℝ y' ((hypApapR Q).φ p z0) *
            inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
              (hypHorLift (fun y ↦ Q.P y (leeSharp Q y))) p x') w0 +
          inner ℝ x' ((hypApapR Q).φ p z0) *
            inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)
              (hypHorLift (fun y ↦ Q.P y (leeSharp Q y))) p y') w0) +
      (1 / 4 : ℝ) * Real.sinh (2 * tCoord p.ofWithMetric.1) *
        (pi1Bilin p x' y' z0 (hypHorLift (leeSharp Q) p) -
          pi2Bilin (hypApapR Q) p x' y' z0 (hypHorLift (leeSharp Q) p)) *
        Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 z') ∧
    R4 x' y' z0 (hypXi p) =
      (1 / 2 : ℝ) *
        (pi1Bilin p x' y' z0 (hypLeeSharpHor Q p) -
          pi2Bilin (hypApapR Q) p x' y' z0 (hypLeeSharpHor Q p)) ∧
    R4 x' y' (hypXi p) w0 =
      (1 / 2 : ℝ) *
        (pi1Bilin p x' y' (hypLeeSharpHor Q p) w0 -
          pi2Bilin (hypApapR Q) p x' y' (hypLeeSharpHor Q p) w0) ∧
    R4 x' (hypXi p) z0 w0 =
      (1 / 2 : ℝ) *
        (pi1Bilin p x' (hypLeeSharpHor Q p) z0 w0 -
          pi2Bilin (hypApapR Q) p x' (hypLeeSharpHor Q p) z0 w0) ∧
    R4 (hypXi p) y' z0 w0 =
      (1 / 2 : ℝ) *
        (pi1Bilin p (hypLeeSharpHor Q p) y' z0 w0 -
          pi2Bilin (hypApapR Q) p (hypLeeSharpHor Q p) y' z0 w0) ∧
    R4 (hypXi p) y' z0 (hypXi p) = -inner ℝ y' z0 := by
  dsimp only
  have hmc := isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ).prod J) (M := HypManifold Q)
  have hφ : ∀ a : TangentSpace J p.ofWithMetric.2,
      (hypApapR Q).φ p (ofHyp p (0, a)) = ofHyp p (0, Q.P p.ofWithMetric.2 a) := by
    intro a; rw [hypApapR_φ]; apply hyp_ext_tan <;> simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [CovariantDerivative.riemannCurvatureTensor_apply, hyp_curvature_hor_hor_hor Q hk']
    have hxi_w : inner ℝ (hypXi p) (ofHyp p (0, z')) = 0 := by simp [hypManifold_inner]
    have hφ_pi2 : inner ℝ ((hypApapR Q).φ p
        (pi2 (hypApapR Q) p (ofHyp p (0, u')) (ofHyp p (0, v')) (ofHyp p (0, w'))))
        (ofHyp p (0, z')) =
        pi2Bilin (hypApapR Q) p (ofHyp p (0, u')) (ofHyp p (0, v')) (ofHyp p (0, w'))
          ((hypApapR Q).φ p (ofHyp p (0, z'))) :=
      (hypApapR Q).inner_φ_left p _ _
    have hφ_θ : inner ℝ ((hypApapR Q).φ p (hypLeeSharpHor Q p)) (ofHyp p (0, z')) =
        Q.leeFormTheta p.ofWithMetric.2 (Q.P p.ofWithMetric.2 z') := by
      rw [(hypApapR Q).inner_φ_left p, hφ]
      exact inner_hypLeeSharpHor_hor Q p (Q.P p.ofWithMetric.2 z')
    simp only [inner_add_left, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      pi1Bilin_def, pi2Bilin_def, hxi_w, hφ_pi2, hφ_θ, mul_zero, add_zero]
    ring
  · rw [hmc.riemannCurvatureTensor_antisymm_last
      (cov := leviCivitaConnection (𝓘(ℝ).prod J) (HypManifold Q)),
      CovariantDerivative.riemannCurvatureTensor_apply, hyp_curvature_hor_hor_xi Q]
    simp only [inner_smul_left, inner_sub_left, starRingEnd_apply, star_trivial,
      ← pi1Bilin_def, ← pi2Bilin_def, pi1Bilin_apply, pi2Bilin_apply]
    have hφ_sym : ∀ a b : TangentSpace (𝓘(ℝ).prod J) p,
        inner ℝ a ((hypApapR Q).φ p b) = inner ℝ ((hypApapR Q).φ p a) b :=
      fun a b ↦ (hypApapR Q).inner_φ_right p a b
    simp only [hφ_sym, real_inner_comm (hypLeeSharpHor Q p)]
    ring
  · rw [CovariantDerivative.riemannCurvatureTensor_apply, hyp_curvature_hor_hor_xi Q]
    simp [inner_smul_left, inner_sub_left, pi1Bilin_def, pi2Bilin_def]
  · rw [CovariantDerivative.riemannCurvatureTensor_apply, hyp_curvature_hor_xi_hor Q]
    have hxi_w : inner ℝ (hypXi p) (ofHyp p (0, z')) = 0 := by simp [hypManifold_inner]
    simp only [inner_add_left, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      pi1Bilin_def, pi2Bilin_def, hxi_w, mul_zero, add_zero]
  · rw [CovariantDerivative.riemannCurvatureTensor_apply, hyp_curvature_xi_hor_hor Q]
    have hxi_w : inner ℝ (hypXi p) (ofHyp p (0, z')) = 0 := by simp [hypManifold_inner]
    simp only [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      pi1Bilin_def, pi2Bilin_def, hxi_w, mul_zero, sub_zero]
  · rw [CovariantDerivative.riemannCurvatureTensor_apply, hyp_curvature_xi_hor_hor Q]
    have hxi_xi : inner ℝ (hypXi p) (hypXi p) = 1 := by rw [hypManifold_inner]; simp
    have hφ_xi : ∀ a : TangentSpace (𝓘(ℝ).prod J) p,
        inner ℝ ((hypApapR Q).φ p a) (hypXi p) = 0 := by
      intro a
      rw [(hypApapR Q).inner_φ_left p, ← hypApapR_ξ, (hypApapR Q).φ_ξ, inner_zero_right]
    have hhor_xi : ∀ a : TangentSpace J p.ofWithMetric.2,
        inner ℝ (ofHyp p (0, a)) (hypXi p) = 0 := fun a ↦ by simp [hypManifold_inner]
    simp only [pi1_def, pi2_def, hypLeeSharpHor_def, inner_sub_left, inner_smul_left,
      starRingEnd_apply, star_trivial, hxi_xi, hφ_xi, hhor_xi]
    ring

end HyperbolicCurv

end Papers.arxiv_2104_11053

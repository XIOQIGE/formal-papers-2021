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

public import Papers.arxiv_2103_05052.KappaMuBasics

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curvature Tensor, Ricci Operator, and Scalar Curvature on `(κ, μ)`-Contact Manifolds

Derives the complete eigenbundle curvature formulas, the Ricci operator `Q` (eq. (47)), and the
scalar curvature `r` (eq. (48)) on any `(2n + 1)`-dimensional `(κ, μ)`-contact pseudo-metric
manifold `(M, φ, ξ, η, g)` with `ε κ < 1`, directly from `KappaMuBasics` under standard Lean
axioms.

## Main declarations

- `AlmostContactPseudoMetricStructure.IsKappaMuContactPseudoMetric.curvatureTensor_φ_ker`,
  `curvatureTensor_hOp_ker`: curvature commutation identities with `φ` and `h` on `ker η`.
- `AlmostContactPseudoMetricStructure.IsKappaMuContactPseudoMetric`:
  `apply_curvatureTensor_DPlus_DMinus_DPlus_DMinus`,
  `apply_curvatureTensor_DPlus_DPlus_DMinus_DMinus`,
  `apply_curvatureTensor_DPlus_DPlus_DPlus_DPlus`,
  `apply_curvatureTensor_DMinus_DMinus_DMinus_DMinus`: exact curvature blocks on `𝒟_+` and `𝒟_-`.
- `AlmostContactPseudoMetricStructure.IsKappaMuContactPseudoMetric.ricciOp_eq`,
  `ricciTensor_eq`, `scalarCurvature_eq`: the Ricci operator `Q`, Ricci tensor `Ric`, and scalar
  curvature `r` for `ε κ < 1`.

## Source correspondence

- Eftekhar Asgharzadeh and Morteza Faghfouri, *$\eta$-Ricci solitons on contact pseudo-metric
  manifolds*, `arXiv:2103.05052v1`, Section 4: equations (47) (`main.tex:403–406`,
  `\label{km:condRicciTen}`) and (48) (`main.tex:407`, `\label{km:condScalCurv}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_05052

open Bundle CovariantDerivative FiberBundle TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace AlmostContactPseudoMetricStructure

namespace IsKappaMuContactPseudoMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {S : AlmostContactPseudoMetricStructure g} {κ μ : ℝ}

/-! ### Private Utilities -/

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem mdOf {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) (x : M) :
    MDiffAt (T% W) x :=
  hW.contMDiffAt.mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem smoothξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem smoothφ {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun y ↦ S.φ y (X y)) := S.contMDiff_φ_apply hX

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem eq_of_apply_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    {u v : TangentSpace I x} (h : ∀ w : TangentSpace I x, g x u w = g x v w) : u = v :=
  sub_eq_zero.mp ((g.nondegenerate x).1 _ fun w ↦ by
    change g x (u - v) w = 0; rw [map_sub, sub_apply, h w, sub_self])

omit [T2Space M] in
private theorem torsion_free (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {U V : Π y : M, TangentSpace I y} {x : M} (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) :
    g.leviCivitaConnection V x (U x) - g.leviCivitaConnection U x (V x) =
      mlieBracket I U V x :=
  (g.leviCivitaConnection.torsion_eq_zero_iff.mp
    g.isLeviCivitaConnection_leviCivitaConnection.torsion) hU hV

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiff_metric_apply {U V : Π y : M, TangentSpace I y}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (U y) (V y)) := fun y ↦ by
  simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hU y) (hV y))).2

omit [T2Space M] in
private theorem cov_add (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Y Z : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ Y y + Z y) x u =
      g.leviCivitaConnection Y x u + g.leviCivitaConnection Z x u :=
  congrArg (fun L ↦ L u)
    ((g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)).add hY hZ (Set.mem_univ x))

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
private theorem cov_smul_fun (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} {Y : Π y : M, TangentSpace I y} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ f y • Y y) x u =
      mvfderiv I f x u • Y x + f x • g.leviCivitaConnection Y x u := by
  change g.leviCivitaConnection (f • Y) x u = _
  rw [(g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)).leibniz hY hf
    (Set.mem_univ x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]; rw [add_comm]

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem md_add_fun {U V : Π y : M, TangentSpace I y}
    (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) (x : M) :
    MDiffAt (T% fun y ↦ U y + V y) x :=
  mdOf (hU.add_section hV) x

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem md_const_smul_fun (c : ℝ) {U : Π y : M, TangentSpace I y}
    (hU : CMDiff ∞ (T% U)) (x : M) :
    MDiffAt (T% fun y ↦ c • U y) x :=
  mdOf ((contMDiff_const (c := c)).smul_section hU) x

private theorem covDerivEta_contact_eq (hc : S.IsContactPseudoMetric)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x = g x (X x + S.eps • S.hOp x (X x)) (S.φ x (Y x)) := by
  rw [S.covDerivEta_eq_apply_covDeriv_ξ X hY x, S.covDeriv_ξ_eq hc x (X x)]
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    S.metric_φ_left]
  linear_combination g x (X x) (S.φ x (Y x)) * S.eps_mul_eps

private theorem covDeriv_ξ_eq_neg_eps_φ_A (hc : S.IsContactPseudoMetric) (x : M)
    (u : TangentSpace I x) :
    g.leviCivitaConnection S.ξ x u = (-S.eps) • S.φ x (u + S.eps • S.hOp x u) := by
  rw [S.covDeriv_ξ_eq hc x u, map_add, map_smul, smul_add, smul_smul]
  have h1 : (-S.eps) * S.eps = -1 := by linear_combination -S.eps_mul_eps
  rw [h1]; module

private theorem metric_hOp_φ_symm (hc : S.IsContactPseudoMetric) (x : M)
    (u v : TangentSpace I x) :
    g x (S.hOp x u) (S.φ x v) = g x (S.hOp x v) (S.φ x u) := by
  rw [S.metric_hOp_comm hc, S.hOp_φ_eq_neg_φ_hOp hc, map_neg, S.metric_φ_right, neg_neg,
    g.apply_comm]

/-! ### 1. Curvature Commutation Identities with `φ` and `h` on `ker η` -/

private theorem covDeriv_covDeriv_φ_ker (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    (hκ : S.eps * κ < 1) {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) {x : M}
    (hXη : S.η x (X x) = 0) (hYη : S.η x (Y x) = 0) (hZη : S.η x (Z x) = 0) :
    g.leviCivitaConnection (fun y ↦ g.leviCivitaConnection (fun z ↦ S.φ z (Z z)) y (Y y))
        x (X x) =
      S.φ x (g.leviCivitaConnection (fun y ↦ g.leviCivitaConnection Z y (Y y)) x (X x)) +
        g x (X x + S.eps • S.hOp x (X x)) (g.leviCivitaConnection Z x (Y x)) • S.ξ x -
        (S.eps * S.η x (g.leviCivitaConnection Z x (Y x))) • (X x + S.eps • S.hOp x (X x)) +
        g x (g.leviCivitaConnection Y x (X x) +
          S.eps • S.hOp x (g.leviCivitaConnection Y x (X x))) (Z x) • S.ξ x +
        g x (Y x + S.eps • S.hOp x (Y x)) (g.leviCivitaConnection Z x (X x)) • S.ξ x -
        (S.eps * g x (Y x + S.eps • S.hOp x (Y x)) (Z x)) •
          S.φ x (X x + S.eps • S.hOp x (X x)) -
        (S.eps * g x (X x + S.eps • S.hOp x (X x)) (S.φ x (Z x))) •
          (Y x + S.eps • S.hOp x (Y x)) -
        (S.eps * S.η x (g.leviCivitaConnection Z x (X x))) •
          (Y x + S.eps • S.hOp x (Y x)) := by
  let AY : Π y : M, TangentSpace I y := fun y ↦ Y y + S.eps • S.hOp y (Y y)
  have hAY : CMDiff ∞ (T% AY) :=
    hY.add_section ((contMDiff_const (c := S.eps)).smul_section (S.contMDiff_hOp_apply hY))
  let W : Π y : M, TangentSpace I y := fun y ↦ g.leviCivitaConnection Z y (Y y)
  have hW : CMDiff ∞ (T% W) := g.leviCivitaConnection.contMDiff_apply hY hZ
  let f1 : M → ℝ := fun y ↦ g y (AY y) (Z y)
  have hf1 : ContMDiff I 𝓘(ℝ) ∞ f1 := contMDiff_metric_apply hAY hZ
  let f2 : M → ℝ := fun y ↦ -(S.eps * S.η y (Z y))
  have hf2 : ContMDiff I 𝓘(ℝ) ∞ f2 := (contMDiff_const.mul (S.contMDiff_η_apply hZ)).neg
  have h1s : CMDiff ∞ (T% fun y ↦ f1 y • S.ξ y) := hf1.smul_section (smoothξ (S := S))
  have h2s : CMDiff ∞ (T% fun y ↦ f2 y • AY y) := hf2.smul_section hAY
  have hfun : (fun y ↦ g.leviCivitaConnection (fun z ↦ S.φ z (Z z)) y (Y y)) =
      fun y ↦ S.φ y (W y) + (f1 y • S.ξ y + f2 y • AY y) := funext fun y ↦ by
    have hc := hkm.covDerivPhi_eq hκ hY hZ y
    rw [covDerivPhi_def, sub_eq_iff_eq_add] at hc
    simp only [f1, f2, AY, W, neg_smul]; rw [hc]; abel
  have hcovAY : g.leviCivitaConnection AY x (X x) =
      g.leviCivitaConnection Y x (X x) + S.eps • S.hOp x (g.leviCivitaConnection Y x (X x)) +
        S.eps • S.covDerivHOp X Y x := by
    rw [show AY = fun y ↦ Y y + S.eps • S.hOp y (Y y) from rfl,
      cov_add g (mdOf hY x) (md_const_smul_fun S.eps (S.contMDiff_hOp_apply hY) x),
      cov_const_smul g S.eps (S.mdifferentiableAt_hOp_apply (mdOf hY x)), covDerivHOp_def]
    module
  have hghZ : g x (S.covDerivHOp X Y x) (Z x) = 0 := by
    rw [hkm.covDerivHOp_eq hκ hX hY x, hXη, hYη]
    simp only [mul_zero, zero_smul, add_zero, sub_zero, map_smul, smul_apply, smul_eq_mul,
      S.metric_ξ_left, hZη]
  have hdf1 : mvfderiv I f1 x (X x) =
      g x (g.leviCivitaConnection Y x (X x) +
        S.eps • S.hOp x (g.leviCivitaConnection Y x (X x))) (Z x) +
      g x (AY x) (g.leviCivitaConnection Z x (X x)) := by
    rw [show f1 = fun y ↦ g y (AY y) (Z y) from rfl,
      g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
        (mdOf hAY x) (mdOf hZ x) (X x),
      hcovAY, map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hghZ, mul_zero, add_zero]
  have hdf2 : mvfderiv I f2 x (X x) =
      -(S.eps * (g x (X x + S.eps • S.hOp x (X x)) (S.φ x (Z x)) +
        S.η x (g.leviCivitaConnection Z x (X x)))) := by
    have hneg : f2 = (-S.eps) • fun y ↦ S.η y (Z y) := funext fun y ↦ by
      simp only [f2, Pi.smul_apply, smul_eq_mul]; ring
    rw [hneg, TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
      ← covDerivEta_contact_eq hkm.1 X hZ x, covDerivEta_def]; ring
  rw [hfun, cov_add g (mdOf (smoothφ (S := S) hW) x) (md_add_fun h1s h2s x),
    cov_add g (mdOf h1s x) (mdOf h2s x),
    cov_smul_fun g (hf1.contMDiffAt.mdifferentiableAt (by simp)) (S.mdifferentiableAt_ξ x),
    cov_smul_fun g (hf2.contMDiffAt.mdifferentiableAt (by simp)) (mdOf hAY x),
    show g.leviCivitaConnection (fun y ↦ S.φ y (W y)) x (X x) =
      S.covDerivPhi X W x + S.φ x (g.leviCivitaConnection W x (X x)) by rw [covDerivPhi_def]; abel,
    hkm.covDerivPhi_eq hκ hX hW x, hdf1, hdf2, covDeriv_ξ_eq_neg_eps_φ_A hkm.1 x (X x)]
  simp only [f1, f2, AY, W, hZη, mul_zero, neg_zero, zero_smul, add_zero]
  module

/-- Curvature commutation with `φ` on `ker η` for a `(κ, μ)`-contact pseudo-metric manifold with
`ε κ < 1`. -/
theorem curvatureTensor_φ_ker (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    (hκ : S.eps * κ < 1) {x : M} {u v w : TangentSpace I x}
    (hu : S.η x u = 0) (hv : S.η x v = 0) (hw : S.η x w = 0) :
    g.leviCivitaConnection.curvatureTensor x u v (S.φ x w) -
      S.φ x (g.leviCivitaConnection.curvatureTensor x u v w) =
      (S.eps * g x (u + S.eps • S.hOp x u) w) • S.φ x (v + S.eps • S.hOp x v) -
        (S.eps * g x (v + S.eps • S.hOp x v) w) • S.φ x (u + S.eps • S.hOp x u) +
        (S.eps * g x (v + S.eps • S.hOp x v) (S.φ x w)) • (u + S.eps • S.hOp x u) -
        (S.eps * g x (u + S.eps • S.hOp x u) (S.φ x w)) • (v + S.eps • S.hOp x v) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hbr : g.leviCivitaConnection (fun y ↦ S.φ y (Z y)) x (mlieBracket I X Y x) =
      S.φ x (g.leviCivitaConnection Z x (mlieBracket I X Y x)) +
        g x (mlieBracket I X Y x + S.eps • S.hOp x (mlieBracket I X Y x)) (Z x) • S.ξ x := by
    have hc := hkm.covDerivPhi_eq hκ (contMDiff_mlieBracket hX hY) hZ x
    rw [covDerivPhi_def, hw, mul_zero, zero_smul, sub_zero, sub_eq_iff_eq_add] at hc
    rw [hc]; abel
  rw [g.leviCivitaConnection.curvatureTensor_apply x hX hY (smoothφ (S := S) hZ),
    g.leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
    g.leviCivitaConnection.curvatureOperator_apply, g.leviCivitaConnection.curvatureOperator_apply,
    hkm.covDeriv_covDeriv_φ_ker hκ hX hY hZ hu hv hw,
    hkm.covDeriv_covDeriv_φ_ker hκ hY hX hZ hv hu hw, hbr,
    ← torsion_free g (mdOf hX x) (mdOf hY x)]
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply]
  module

private theorem covDeriv_covDeriv_hOp_ker (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    (hκ : S.eps * κ < 1) {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) {x : M}
    (hXη : S.η x (X x) = 0) (hYη : S.η x (Y x) = 0) (hZη : S.η x (Z x) = 0) :
    g.leviCivitaConnection (fun y ↦ g.leviCivitaConnection (fun z ↦ S.hOp z (Z z)) y (Y y))
        x (X x) =
      S.hOp x (g.leviCivitaConnection (fun y ↦ g.leviCivitaConnection Z y (Y y)) x (X x)) +
        g x ((S.eps - κ) • X x + S.hOp x (X x)) (S.φ x (g.leviCivitaConnection Z x (Y x))) •
          S.ξ x -
        (S.eps * S.η x (g.leviCivitaConnection Z x (Y x))) •
          S.φ x ((S.eps - κ) • X x + S.hOp x (X x)) +
        g x ((S.eps - κ) • g.leviCivitaConnection Y x (X x) +
          S.hOp x (g.leviCivitaConnection Y x (X x))) (S.φ x (Z x)) • S.ξ x +
        g x ((S.eps - κ) • Y x + S.hOp x (Y x)) (S.φ x (g.leviCivitaConnection Z x (X x))) •
          S.ξ x -
        (S.eps * g x ((S.eps - κ) • Y x + S.hOp x (Y x)) (S.φ x (Z x))) •
          S.φ x (X x + S.eps • S.hOp x (X x)) -
        (S.eps * g x (X x + S.eps • S.hOp x (X x)) (S.φ x (Z x))) •
          S.φ x ((S.eps - κ) • Y x + S.hOp x (Y x)) -
        (S.eps * S.η x (g.leviCivitaConnection Z x (X x))) •
          S.φ x ((S.eps - κ) • Y x + S.hOp x (Y x)) -
        (S.eps * μ * g x (X x + S.eps • S.hOp x (X x)) (S.φ x (Y x))) •
          S.φ x (S.hOp x (Z x)) -
        (S.eps * μ * S.η x (g.leviCivitaConnection Y x (X x))) •
          S.φ x (S.hOp x (Z x)) := by
  let BY : Π y : M, TangentSpace I y := fun y ↦ (S.eps - κ) • Y y + S.hOp y (Y y)
  have hBY : CMDiff ∞ (T% BY) :=
    ((contMDiff_const (c := S.eps - κ)).smul_section hY).add_section (S.contMDiff_hOp_apply hY)
  let φBY : Π y : M, TangentSpace I y := fun y ↦ S.φ y (BY y)
  have hφBY : CMDiff ∞ (T% φBY) := smoothφ (S := S) hBY
  let φhZ : Π y : M, TangentSpace I y := fun y ↦ S.φ y (S.hOp y (Z y))
  have hφhZ : CMDiff ∞ (T% φhZ) := smoothφ (S := S) (S.contMDiff_hOp_apply hZ)
  let W : Π y : M, TangentSpace I y := fun y ↦ g.leviCivitaConnection Z y (Y y)
  have hW : CMDiff ∞ (T% W) := g.leviCivitaConnection.contMDiff_apply hY hZ
  let f1 : M → ℝ := fun y ↦ g y (BY y) (S.φ y (Z y))
  have hf1 : ContMDiff I 𝓘(ℝ) ∞ f1 := contMDiff_metric_apply hBY (smoothφ (S := S) hZ)
  let f2 : M → ℝ := fun y ↦ -(S.eps * S.η y (Z y))
  have hf2 : ContMDiff I 𝓘(ℝ) ∞ f2 := (contMDiff_const.mul (S.contMDiff_η_apply hZ)).neg
  let f3 : M → ℝ := fun y ↦ -(S.eps * μ * S.η y (Y y))
  have hf3 : ContMDiff I 𝓘(ℝ) ∞ f3 := (contMDiff_const.mul (S.contMDiff_η_apply hY)).neg
  have h1s : CMDiff ∞ (T% fun y ↦ f1 y • S.ξ y) := hf1.smul_section (smoothξ (S := S))
  have h2s : CMDiff ∞ (T% fun y ↦ f2 y • φBY y) := hf2.smul_section hφBY
  have h3s : CMDiff ∞ (T% fun y ↦ f3 y • φhZ y) := hf3.smul_section hφhZ
  have hC_eq : ∀ (y : M) (u : TangentSpace I y),
      ((S.eps * κ - 1) • S.φ y u - S.eps • S.φ y (S.hOp y u)) =
        (-S.eps) • S.φ y ((S.eps - κ) • u + S.hOp y u) := fun y u ↦ by
    rw [map_add, map_smul, smul_add, smul_smul]
    have hcoeff : (-S.eps) * (S.eps - κ) = S.eps * κ - 1 := by
      linear_combination -S.eps_mul_eps
    rw [hcoeff]; module
  have hfun : (fun y ↦ g.leviCivitaConnection (fun z ↦ S.hOp z (Z z)) y (Y y)) =
      fun y ↦ S.hOp y (W y) + (f1 y • S.ξ y + (f2 y • φBY y + f3 y • φhZ y)) := funext fun y ↦ by
    have hc := hkm.covDerivHOp_eq hκ hY hZ y
    rw [covDerivHOp_def, sub_eq_iff_eq_add, hC_eq] at hc
    have hgBY : (S.eps - κ) * g y (Y y) (S.φ y (Z y)) + g y (S.hOp y (Y y)) (S.φ y (Z y)) =
        f1 y := by
      simp only [f1, BY, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [hgBY] at hc
    simp only [f1, f2, f3, φBY, φhZ, W] at hc ⊢
    rw [hc]; module
  have hcovBY : g.leviCivitaConnection BY x (X x) =
      (S.eps - κ) • g.leviCivitaConnection Y x (X x) +
        S.hOp x (g.leviCivitaConnection Y x (X x)) + S.covDerivHOp X Y x := by
    rw [show BY = fun y ↦ (S.eps - κ) • Y y + S.hOp y (Y y) from rfl,
      cov_add g (md_const_smul_fun (S.eps - κ) hY x)
        (S.mdifferentiableAt_hOp_apply (mdOf hY x)),
      cov_const_smul g (S.eps - κ) (mdOf hY x), covDerivHOp_def]
    module
  have hghφZ : g x (S.covDerivHOp X Y x) (S.φ x (Z x)) = 0 := by
    rw [hkm.covDerivHOp_eq hκ hX hY x, hXη, hYη]
    simp only [mul_zero, zero_smul, add_zero, sub_zero, map_smul, smul_apply, smul_eq_mul,
      S.metric_ξ_left, S.η_φ]
  have hBYη : S.η x (BY x) = 0 := by
    simp only [BY, map_add, map_smul, smul_eq_mul, hYη, mul_zero, S.η_hOp hkm.1, add_zero]
  have hgBYφ : g x (BY x) (S.covDerivPhi X Z x) = 0 := by
    rw [hkm.covDerivPhi_eq hκ hX hZ x, hZη]
    simp only [mul_zero, zero_smul, sub_zero, map_smul, smul_eq_mul, S.metric_ξ_right, hBYη]
  have hdf1 : mvfderiv I f1 x (X x) =
      g x ((S.eps - κ) • g.leviCivitaConnection Y x (X x) +
        S.hOp x (g.leviCivitaConnection Y x (X x))) (S.φ x (Z x)) +
      g x (BY x) (S.φ x (g.leviCivitaConnection Z x (X x))) := by
    rw [show f1 = fun y ↦ g y (BY y) (S.φ y (Z y)) from rfl,
      g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
        (mdOf hBY x) (S.mdifferentiableAt_φ_apply hZ x) (X x),
      hcovBY,
      show g.leviCivitaConnection (fun y ↦ S.φ y (Z y)) x (X x) =
        S.covDerivPhi X Z x + S.φ x (g.leviCivitaConnection Z x (X x)) by
        rw [covDerivPhi_def]; abel]
    simp only [map_add, add_apply, hghφZ, hgBYφ, add_zero, zero_add]
  have hdf2 : mvfderiv I f2 x (X x) =
      -(S.eps * (g x (X x + S.eps • S.hOp x (X x)) (S.φ x (Z x)) +
        S.η x (g.leviCivitaConnection Z x (X x)))) := by
    have hneg : f2 = (-S.eps) • fun y ↦ S.η y (Z y) := funext fun y ↦ by
      simp only [f2, Pi.smul_apply, smul_eq_mul]; ring
    rw [hneg, TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
      ← covDerivEta_contact_eq hkm.1 X hZ x, covDerivEta_def]; ring
  have hdf3 : mvfderiv I f3 x (X x) =
      -(S.eps * μ * (g x (X x + S.eps • S.hOp x (X x)) (S.φ x (Y x)) +
        S.η x (g.leviCivitaConnection Y x (X x)))) := by
    have hneg : f3 = (-(S.eps * μ)) • fun y ↦ S.η y (Y y) := funext fun y ↦ by
      simp only [f3, Pi.smul_apply, smul_eq_mul]; ring
    rw [hneg, TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
      ← covDerivEta_contact_eq hkm.1 X hY x, covDerivEta_def]; ring
  have h23s : CMDiff ∞ (T% fun y ↦ f2 y • φBY y + f3 y • φhZ y) := h2s.add_section h3s
  rw [hfun,
    cov_add g (mdOf (S.contMDiff_hOp_apply hW) x) (md_add_fun h1s h23s x),
    cov_add g (mdOf h1s x) (md_add_fun h2s h3s x),
    cov_add g (mdOf h2s x) (mdOf h3s x),
    cov_smul_fun g (hf1.contMDiffAt.mdifferentiableAt (by simp)) (S.mdifferentiableAt_ξ x),
    cov_smul_fun g (hf2.contMDiffAt.mdifferentiableAt (by simp)) (mdOf hφBY x),
    cov_smul_fun g (hf3.contMDiffAt.mdifferentiableAt (by simp)) (mdOf hφhZ x),
    show g.leviCivitaConnection (fun y ↦ S.hOp y (W y)) x (X x) =
      S.covDerivHOp X W x + S.hOp x (g.leviCivitaConnection W x (X x)) by
      rw [covDerivHOp_def]; abel,
    hkm.covDerivHOp_eq hκ hX hW x, hC_eq, hdf1, hdf2, hdf3,
    covDeriv_ξ_eq_neg_eps_φ_A hkm.1 x (X x)]
  simp only [f1, f2, f3, φBY, BY, φhZ, W, hXη, hYη, hZη, mul_zero, neg_zero, zero_smul,
    add_zero, sub_zero, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  module

/-- Curvature commutation with `h` on `ker η` for a `(κ, μ)`-contact pseudo-metric manifold with
`ε κ < 1`. -/
theorem curvatureTensor_hOp_ker (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    (hκ : S.eps * κ < 1) {x : M} {u v w : TangentSpace I x}
    (hu : S.η x u = 0) (hv : S.η x v = 0) (hw : S.η x w = 0) :
    g.leviCivitaConnection.curvatureTensor x u v (S.hOp x w) -
      S.hOp x (g.leviCivitaConnection.curvatureTensor x u v w) =
      -(S.eps * g x ((S.eps - κ) • v + S.hOp x v) (S.φ x w)) • S.φ x (u + S.eps • S.hOp x u) +
        (S.eps * g x ((S.eps - κ) • u + S.hOp x u) (S.φ x w)) • S.φ x (v + S.eps • S.hOp x v) -
        (S.eps * g x (u + S.eps • S.hOp x u) (S.φ x w)) • S.φ x ((S.eps - κ) • v + S.hOp x v) +
        (S.eps * g x (v + S.eps • S.hOp x v) (S.φ x w)) • S.φ x ((S.eps - κ) • u + S.hOp x u) -
        (2 * S.eps * μ * g x u (S.φ x v)) • S.φ x (S.hOp x w) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hbr : g.leviCivitaConnection (fun y ↦ S.hOp y (Z y)) x (mlieBracket I X Y x) =
      S.hOp x (g.leviCivitaConnection Z x (mlieBracket I X Y x)) +
        (g x ((S.eps - κ) • g.leviCivitaConnection Y x (X x) +
            S.hOp x (g.leviCivitaConnection Y x (X x))) (S.φ x (Z x)) -
          g x ((S.eps - κ) • g.leviCivitaConnection X x (Y x) +
            S.hOp x (g.leviCivitaConnection X x (Y x))) (S.φ x (Z x))) • S.ξ x -
        (S.eps * μ * (S.η x (g.leviCivitaConnection Y x (X x)) -
          S.η x (g.leviCivitaConnection X x (Y x)))) • S.φ x (S.hOp x (Z x)) := by
    have hc := hkm.covDerivHOp_eq hκ (contMDiff_mlieBracket hX hY) hZ x
    rw [covDerivHOp_def, hw, zero_smul, add_zero, sub_eq_iff_eq_add] at hc
    rw [hc, ← torsion_free g (mdOf hX x) (mdOf hY x)]
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul]
    module
  have hskew : g x (X x + S.eps • S.hOp x (X x)) (S.φ x (Y x)) -
      g x (Y x + S.eps • S.hOp x (Y x)) (S.φ x (X x)) =
      2 * g x (X x) (S.φ x (Y x)) := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      S.metric_φ_right x (Y x) (X x), g.apply_comm x (S.φ x (Y x)) (X x),
      metric_hOp_φ_symm hkm.1 x (Y x) (X x)]
    ring
  have hlast : (-(S.eps * μ * g x (X x + S.eps • S.hOp x (X x)) (S.φ x (Y x))) +
      S.eps * μ * g x (Y x + S.eps • S.hOp x (Y x)) (S.φ x (X x))) • S.φ x (S.hOp x (Z x)) =
      -(2 * S.eps * μ * g x (X x) (S.φ x (Y x))) • S.φ x (S.hOp x (Z x)) := by
    congr 1; linear_combination -S.eps * μ * hskew
  rw [g.leviCivitaConnection.curvatureTensor_apply x hX hY (S.contMDiff_hOp_apply hZ),
    g.leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
    g.leviCivitaConnection.curvatureOperator_apply, g.leviCivitaConnection.curvatureOperator_apply,
    hkm.covDeriv_covDeriv_hOp_ker hκ hX hY hZ hu hv hw,
    hkm.covDeriv_covDeriv_hOp_ker hκ hY hX hZ hv hu hw, hbr, map_sub, map_sub]
  calc _ = -(S.eps * g x ((S.eps - κ) • Y x + S.hOp x (Y x)) (S.φ x (Z x))) •
            S.φ x (X x + S.eps • S.hOp x (X x)) +
          (S.eps * g x ((S.eps - κ) • X x + S.hOp x (X x)) (S.φ x (Z x))) •
            S.φ x (Y x + S.eps • S.hOp x (Y x)) -
          (S.eps * g x (X x + S.eps • S.hOp x (X x)) (S.φ x (Z x))) •
            S.φ x ((S.eps - κ) • Y x + S.hOp x (Y x)) +
          (S.eps * g x (Y x + S.eps • S.hOp x (Y x)) (S.φ x (Z x))) •
            S.φ x ((S.eps - κ) • X x + S.hOp x (X x)) +
          (-(S.eps * μ * g x (X x + S.eps • S.hOp x (X x)) (S.φ x (Y x))) +
            S.eps * μ * g x (Y x + S.eps • S.hOp x (Y x)) (S.φ x (X x))) •
            S.φ x (S.hOp x (Z x)) := by module
    _ = _ := by rw [hlast]; module

/-! ### 2. Exact Eigenbundle Curvature Blocks on `𝒟_+` and `𝒟_-` -/

/-- Mixed eigenbundle curvature block: for `u, v, w, z ∈ 𝒟_+`,
`g(R(u, φ v) w, φ z) = κ g(v, w) g(u, z) + ε μ g(u, v) g(w, z)`. -/
theorem apply_curvatureTensor_DPlus_DMinus_DPlus_DMinus
    (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {x : M} {u v w z : TangentSpace I x}
    (huη : S.η x u = 0) (huh : S.hOp x u = Real.sqrt (1 - S.eps * κ) • u)
    (hvη : S.η x v = 0) (hvh : S.hOp x v = Real.sqrt (1 - S.eps * κ) • v)
    (hwη : S.η x w = 0) (hwh : S.hOp x w = Real.sqrt (1 - S.eps * κ) • w)
    (hzη : S.η x z = 0) (hzh : S.hOp x z = Real.sqrt (1 - S.eps * κ) • z) :
    g x (g.leviCivitaConnection.curvatureTensor x u (S.φ x v) w) (S.φ x z) =
      κ * g x v w * g x u z + S.eps * μ * g x u v * g x w z := by
  set lam : ℝ := Real.sqrt (1 - S.eps * κ)
  have hlam : lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hφh : ∀ a : TangentSpace I x, S.hOp x a = lam • a →
      S.hOp x (S.φ x a) = (-lam) • S.φ x a := fun a ha ↦ by
    rw [S.hOp_φ_eq_neg_φ_hOp hkm.1, ha, map_smul]; module
  have horth : ∀ a b : TangentSpace I x, S.hOp x a = lam • a → S.hOp x b = lam • b →
      g x a (S.φ x b) = 0 := fun a b ha hb ↦
    S.metric_eq_zero_of_hOp_eigen hkm.1 hlam ha (hφh b hb)
  have hφv_h := hφh v hvh
  have hφz_h := hφh z hzh
  have hcomm := congrArg (fun q ↦ g x q (S.φ x z))
    (hkm.curvatureTensor_hOp_ker hκ huη (S.η_φ x v) hwη)
  rw [hwh, map_smul, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
    S.metric_hOp_comm hkm.1 _ _ (S.φ x z), hφz_h, map_smul, smul_eq_mul] at hcomm
  have hA_u : u + S.eps • S.hOp x u = (1 + S.eps * lam) • u := by rw [huh]; module
  have hA_φv : S.φ x v + S.eps • S.hOp x (S.φ x v) = (1 - S.eps * lam) • S.φ x v := by
    rw [hφv_h]; module
  have hB_u : (S.eps - κ) • u + S.hOp x u = (S.eps - κ + lam) • u := by rw [huh]; module
  have hB_φv : (S.eps - κ) • S.φ x v + S.hOp x (S.φ x v) = (S.eps - κ - lam) • S.φ x v := by
    rw [hφv_h]; module
  rw [hA_u, hA_φv, hB_u, hB_φv] at hcomm
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    S.φ_apply_φ, zero_smul, add_zero, map_neg,
    S.metric_φ_φ', hvη, hwη, huη, hzη, mul_zero, sub_zero, horth u w huh hwh] at hcomm
  have hmul : (2 * lam) * g x (g.leviCivitaConnection.curvatureTensor x u (S.φ x v) w) (S.φ x z) =
      (2 * lam) * (κ * g x v w * g x u z + S.eps * μ * g x u v * g x w z) := by
    rcases S.eps_eq_one_or_neg_one with hε | hε <;> simp only [hε] at hcomm ⊢ <;>
      linear_combination hcomm
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hlam) hmul

/-- Curvature block `R(u, v)(φ w)` against `φ z` for `u, v, w, z ∈ 𝒟_+`:
`g(R(u, v)(φ w), φ z) = (ε μ - κ) (g(u, w) g(v, z) - g(v, w) g(u, z))`. -/
theorem apply_curvatureTensor_DPlus_DPlus_DMinus_DMinus
    (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {x : M} {u v w z : TangentSpace I x}
    (huη : S.η x u = 0) (huh : S.hOp x u = Real.sqrt (1 - S.eps * κ) • u)
    (hvη : S.η x v = 0) (hvh : S.hOp x v = Real.sqrt (1 - S.eps * κ) • v)
    (hwη : S.η x w = 0) (hwh : S.hOp x w = Real.sqrt (1 - S.eps * κ) • w)
    (hzη : S.η x z = 0) (hzh : S.hOp x z = Real.sqrt (1 - S.eps * κ) • z) :
    g x (g.leviCivitaConnection.curvatureTensor x u v (S.φ x w)) (S.φ x z) =
      (S.eps * μ - κ) * (g x u w * g x v z - g x v w * g x u z) := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hbianchi := congrArg (fun q ↦ g x q (S.φ x z))
    (g.leviCivitaConnection.curvatureTensor_cyclic_eq_zero hlc.torsion x u v (S.φ x w))
  simp only [map_add, add_apply, map_zero, zero_apply] at hbianchi
  have h1 := hkm.apply_curvatureTensor_DPlus_DMinus_DPlus_DMinus hκ hvη hvh hwη hwh huη huh hzη hzh
  have h2 := hkm.apply_curvatureTensor_DPlus_DMinus_DPlus_DMinus hκ huη huh hwη hwh hvη hvh hzη hzh
  have hanti : g x (g.leviCivitaConnection.curvatureTensor x (S.φ x w) u v) (S.φ x z) =
      -g x (g.leviCivitaConnection.curvatureTensor x u (S.φ x w) v) (S.φ x z) := by
    rw [g.leviCivitaConnection.curvatureTensor_antisymm x (S.φ x w) u]; simp
  rw [hanti, h1, h2, g.apply_comm x w u, g.apply_comm x w v] at hbianchi
  linarith

/-- Curvature block on `𝒟_+`: for `u, v, w, z ∈ 𝒟_+`,
`g(R(u, v) w, z) = (2 ε + 2 √(1 - ε κ) - ε μ) (g(v, w) g(u, z) - g(u, w) g(v, z))`. -/
theorem apply_curvatureTensor_DPlus_DPlus_DPlus_DPlus
    (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {x : M} {u v w z : TangentSpace I x}
    (huη : S.η x u = 0) (huh : S.hOp x u = Real.sqrt (1 - S.eps * κ) • u)
    (hvη : S.η x v = 0) (hvh : S.hOp x v = Real.sqrt (1 - S.eps * κ) • v)
    (hwη : S.η x w = 0) (hwh : S.hOp x w = Real.sqrt (1 - S.eps * κ) • w)
    (hzη : S.η x z = 0) (hzh : S.hOp x z = Real.sqrt (1 - S.eps * κ) • z) :
    g x (g.leviCivitaConnection.curvatureTensor x u v w) z =
      (2 * S.eps + 2 * Real.sqrt (1 - S.eps * κ) - S.eps * μ) *
        (g x v w * g x u z - g x u w * g x v z) := by
  set lam : ℝ := Real.sqrt (1 - S.eps * κ)
  have hlam : lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hsq : lam ^ 2 = 1 - S.eps * κ := Real.sq_sqrt (by linarith)
  have horth : ∀ a b : TangentSpace I x, S.hOp x a = lam • a → S.hOp x b = lam • b →
      g x a (S.φ x b) = 0 := fun a b ha hb ↦
    S.metric_eq_zero_of_hOp_eigen hkm.1 hlam ha
      (by rw [S.hOp_φ_eq_neg_φ_hOp hkm.1, hb, map_smul]; module)
  have hcomm := congrArg (fun q ↦ g x q (S.φ x z))
    (hkm.curvatureTensor_φ_ker hκ huη hvη hwη)
  rw [show u + S.eps • S.hOp x u = (1 + S.eps * lam) • u by rw [huh]; module,
    show v + S.eps • S.hOp x v = (1 + S.eps * lam) • v by rw [hvh]; module] at hcomm
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    hkm.apply_curvatureTensor_DPlus_DPlus_DMinus_DMinus hκ huη huh hvη hvh hwη hwh hzη hzh,
    S.metric_φ_φ', huη, hvη, hzη, mul_zero, sub_zero, horth u z huh hzh, horth v z hvh hzh]
    at hcomm
  rcases S.eps_eq_one_or_neg_one with hε | hε <;> simp only [hε] at hcomm hsq ⊢
  · linear_combination -hcomm - (g x u w * g x v z - g x v w * g x u z) * hsq
  · linear_combination -hcomm + (g x u w * g x v z - g x v w * g x u z) * hsq

/-- Curvature block on `𝒟_-`: for `u, v, w, z ∈ 𝒟_+`,
`g(R(φ u, φ v)(φ w), φ z) = (2 ε - 2 √(1 - ε κ) - ε μ) (g(v, w) g(u, z) - g(u, w) g(v, z))`. -/
theorem apply_curvatureTensor_DMinus_DMinus_DMinus_DMinus
    (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {x : M} {u v w z : TangentSpace I x}
    (huη : S.η x u = 0) (huh : S.hOp x u = Real.sqrt (1 - S.eps * κ) • u)
    (hvη : S.η x v = 0) (hvh : S.hOp x v = Real.sqrt (1 - S.eps * κ) • v)
    (hwη : S.η x w = 0) (hwh : S.hOp x w = Real.sqrt (1 - S.eps * κ) • w)
    (hzη : S.η x z = 0) (hzh : S.hOp x z = Real.sqrt (1 - S.eps * κ) • z) :
    g x (g.leviCivitaConnection.curvatureTensor x (S.φ x u) (S.φ x v) (S.φ x w)) (S.φ x z) =
      (2 * S.eps - 2 * Real.sqrt (1 - S.eps * κ) - S.eps * μ) *
        (g x v w * g x u z - g x u w * g x v z) := by
  set lam : ℝ := Real.sqrt (1 - S.eps * κ)
  have hlam : lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hsq : lam ^ 2 = 1 - S.eps * κ := Real.sq_sqrt (by linarith)
  have hφh : ∀ a : TangentSpace I x, S.hOp x a = lam • a →
      S.hOp x (S.φ x a) = (-lam) • S.φ x a := fun a ha ↦ by
    rw [S.hOp_φ_eq_neg_φ_hOp hkm.1, ha, map_smul]; module
  have horth : ∀ a b : TangentSpace I x, S.hOp x a = lam • a → S.hOp x b = lam • b →
      g x (S.φ x a) b = 0 := fun a b ha hb ↦ by
    rw [g.apply_comm]
    exact S.metric_eq_zero_of_hOp_eigen hkm.1 hlam hb (hφh a ha)
  have hcomm := congrArg (fun q ↦ g x q z)
    (hkm.curvatureTensor_φ_ker hκ (S.η_φ x u) (S.η_φ x v) (S.η_φ x w))
  have hswap : g x (g.leviCivitaConnection.curvatureTensor x (S.φ x u) (S.φ x v) w) z =
      (S.eps * μ - κ) * (g x u w * g x v z - g x v w * g x u z) := by
    rw [g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_swap_pairs,
      hkm.apply_curvatureTensor_DPlus_DPlus_DMinus_DMinus hκ hwη hwh hzη hzh huη huh hvη hvh,
      g.apply_comm x w u, g.apply_comm x z v, g.apply_comm x z u, g.apply_comm x w v]
    ring
  rw [show S.φ x u + S.eps • S.hOp x (S.φ x u) = (1 - S.eps * lam) • S.φ x u by
      rw [hφh u huh]; module,
    show S.φ x v + S.eps • S.hOp x (S.φ x v) = (1 - S.eps * lam) • S.φ x v by
      rw [hφh v hvh]; module] at hcomm
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    S.φ_apply_φ, huη, hvη, hwη, zero_smul, add_zero, map_neg, neg_apply,
    S.metric_φ_φ', mul_zero, sub_zero, horth u z huh hzh, horth v z hvh hzh,
    S.metric_φ_left x (g.leviCivitaConnection.curvatureTensor x (S.φ x u) (S.φ x v) (S.φ x w)) z,
    hswap] at hcomm
  rcases S.eps_eq_one_or_neg_one with hε | hε <;> simp only [hε] at hcomm hsq ⊢
  · linear_combination hcomm + (g x v w * g x u z - g x u w * g x v z) * hsq
  · linear_combination hcomm - (g x v w * g x u z - g x u w * g x v z) * hsq

/-! ### 3. Ricci Operator `Q` (eq. (47)) and Scalar Curvature `r` (eq. (48)) -/

private theorem sum_adapted_basis {n : ℕ} (f : Fin (2 * n + 1) → ℝ) :
    ∑ i : Fin (2 * n + 1), f i =
      (∑ k : Fin n, (f ⟨2 * k.1, by omega⟩ + f ⟨2 * k.1 + 1, by omega⟩)) +
        f (Fin.last (2 * n)) := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun i ↦ (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
      left_inv := fun ⟨⟨k, hk⟩, ⟨r, hr⟩⟩ ↦ by
        ext <;> dsimp <;> omega
      right_inv := fun ⟨i, hi⟩ ↦ by
        ext; dsimp; omega }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p).castSucc) (fun i ↦ f i.castSucc) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

private theorem parseval_DPlus {n : ℕ} {x : M}
    (e : Fin n → TangentSpace I x) (σ : Fin n → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (heη : ∀ i, S.η x (e i) = 0)
    (heh : ∀ i, S.hOp x (e i) = Real.sqrt (1 - S.eps * κ) • e i)
    (heg : ∀ i j, g x (e i) (e j) = if i = j then σ i else 0)
    (b : Module.Basis (Fin (2 * n + 1)) ℝ (TangentSpace I x))
    (σb : Fin (2 * n + 1) → ℝ)
    (hbξ : b (Fin.last (2 * n)) = S.ξ x)
    (hbk : ∀ k : Fin n, b ⟨2 * k.1, by omega⟩ = e k ∧
      b ⟨2 * k.1 + 1, by omega⟩ = S.φ x (e k) ∧
      σb ⟨2 * k.1, by omega⟩ = σ k ∧ σb ⟨2 * k.1 + 1, by omega⟩ = σ k)
    (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {u v : TangentSpace I x}
    (huη : S.η x u = 0) (huh : S.hOp x u = Real.sqrt (1 - S.eps * κ) • u) :
    ∑ k : Fin n, σ k * g x (e k) u * g x (e k) v = g x u v := by
  let lam : ℝ := Real.sqrt (1 - S.eps * κ)
  have hlam : lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have horth : ∀ k : Fin n, g x (S.φ x (e k)) u = 0 := fun k ↦ by
    rw [g.apply_comm]
    exact S.metric_eq_zero_of_hOp_eigen hkm.1 hlam huh
      (by rw [S.hOp_φ_eq_neg_φ_hOp hkm.1, heh k, map_smul]; module)
  have hu_exp : u = ∑ k : Fin n, (σ k * g x (e k) u) • e k := by
    refine eq_of_apply_eq g fun w ↦ ?_
    rw [← b.sum_repr w, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul]
    congr 1
    by_cases hi : i.1 < 2 * n
    · have hk_lt : i.1 / 2 < n := by omega
      let k : Fin n := ⟨i.1 / 2, hk_lt⟩
      by_cases hev : i.1 % 2 = 0
      · have hi_eq : i = ⟨2 * k.1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        rw [hi_eq, (hbk k).1, map_sum]
        simp only [map_smul, sum_apply, smul_apply, smul_eq_mul, heg, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, g.apply_comm x (e k) u]
        have hσk : σ k * σ k = 1 := by rcases hσ k with h | h <;> rw [h] <;> norm_num
        linear_combination -g x u (e k) * hσk
      · have hi_eq : i = ⟨2 * k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        rw [hi_eq, (hbk k).2.1, g.apply_comm x u, horth k, map_sum]
        simp only [map_smul, sum_apply, smul_apply, smul_eq_mul]
        exact (Finset.sum_eq_zero fun j _ ↦ by
          have hj := S.metric_eq_zero_of_hOp_eigen hkm.1 hlam (heh j)
            (by rw [S.hOp_φ_eq_neg_φ_hOp hkm.1, heh k, map_smul]; module)
          rw [hj, mul_zero]).symm
    · have hi_eq : i = Fin.last (2 * n) := Fin.ext (by dsimp; omega)
      rw [hi_eq, hbξ, S.metric_ξ_right, huη, mul_zero, map_sum]
      simp only [map_smul, sum_apply, smul_apply, smul_eq_mul, S.metric_ξ_right, heη, mul_zero,
        Finset.sum_const_zero]
  conv_rhs => rw [hu_exp]
  rw [map_sum]
  simp only [map_smul, sum_apply, smul_apply, smul_eq_mul, mul_assoc]

private theorem ricciTensor_DPlus_DPlus (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    (hκ : S.eps * κ < 1) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {x : M} {u v : TangentSpace I x}
    (huη : S.η x u = 0) (huh : S.hOp x u = Real.sqrt (1 - S.eps * κ) • u)
    (hvη : S.η x v = 0) (hvh : S.hOp x v = Real.sqrt (1 - S.eps * κ) • v) :
    g.leviCivitaConnection.ricciTensor x u v =
      (S.eps * (2 * ((n : ℝ) - 1) - (n : ℝ) * μ) +
        (2 * ((n : ℝ) - 1) + μ) * Real.sqrt (1 - S.eps * κ)) * g x u v := by
  let lam : ℝ := Real.sqrt (1 - S.eps * κ)
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨e, σ, b, σb, hσ, heη, heh, heg, hσb, hbg, hbξ, hσξ, hbk⟩ :=
    hkm.exists_pseudoOrthonormalPhiEigenBasis hκ hdim x
  have hσ_sq : ∀ k, σ k * σ k = 1 := fun k ↦ by rcases hσ k with h | h <;> rw [h] <;> norm_num
  have hpars := parseval_DPlus e σ hσ heη heh heg b σb hbξ hbk hkm hκ huη huh (v := v)
  rw [g.ricciTensor_eq_sum_pseudoOrthonormal g.leviCivitaConnection x b σb hσb hbg u v,
    sum_adapted_basis]
  have hsum_k : ∀ k : Fin n,
      σb ⟨2 * k.1, by omega⟩ *
          g x (g.leviCivitaConnection.curvatureTensor x (b ⟨2 * k.1, by omega⟩) u v)
            (b ⟨2 * k.1, by omega⟩) +
        σb ⟨2 * k.1 + 1, by omega⟩ *
          g x (g.leviCivitaConnection.curvatureTensor x (b ⟨2 * k.1 + 1, by omega⟩) u v)
            (b ⟨2 * k.1 + 1, by omega⟩) =
      (2 * S.eps + 2 * lam - S.eps * μ) * g x u v -
        (2 * S.eps + 2 * lam + κ) * (σ k * g x (e k) u * g x (e k) v) := fun k ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hbk k
    rw [h1, h2, h3, h4]
    have hD1 := hkm.apply_curvatureTensor_DPlus_DPlus_DPlus_DPlus hκ
      (heη k) (heh k) huη huh hvη hvh (heη k) (heh k)
    have hD2 : g x (g.leviCivitaConnection.curvatureTensor x (S.φ x (e k)) u v) (S.φ x (e k)) =
        -(κ + S.eps * μ) * (g x (e k) u * g x (e k) v) := by
      rw [g.leviCivitaConnection.curvatureTensor_antisymm x (S.φ x (e k)) u]
      simp only [LinearMap.neg_apply, map_neg, neg_apply,
        hkm.apply_curvatureTensor_DPlus_DMinus_DPlus_DMinus hκ
          huη huh (heη k) (heh k) hvη hvh (heη k) (heh k),
        g.apply_comm x u (e k), g.apply_comm x v (e k)]
      ring
    rw [hD1, hD2, heg k k, ite_eq_left rfl, g.apply_comm x u (e k)]
    linear_combination (2 * S.eps + 2 * lam - S.eps * μ) * g x u v * hσ_sq k
  have hlast : σb (Fin.last (2 * n)) *
      g x (g.leviCivitaConnection.curvatureTensor x (b (Fin.last (2 * n))) u v)
        (b (Fin.last (2 * n))) =
      (κ + μ * lam) * g x u v := by
    rw [hbξ, hσξ, hlc.apply_curvatureTensor_eq_neg,
      g.leviCivitaConnection.curvatureTensor_antisymm x (S.ξ x) u]
    simp only [LinearMap.neg_apply, map_neg, neg_neg, hkm.2 x u (S.ξ x), S.η_ξ, huη,
      one_smul, zero_smul, sub_zero, S.hOp_ξ, huh, map_add, map_smul, smul_eq_mul,
      g.apply_comm x v u]
    linear_combination (κ + μ * lam) * g x u v * S.eps_mul_eps
  rw [Finset.sum_congr rfl fun k _ ↦ hsum_k k, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hpars, hlast]
  ring

private theorem ricciTensor_DMinus_DMinus (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    (hκ : S.eps * κ < 1) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {x : M} {u v : TangentSpace I x}
    (huη : S.η x u = 0) (huh : S.hOp x u = Real.sqrt (1 - S.eps * κ) • u)
    (hvη : S.η x v = 0) (hvh : S.hOp x v = Real.sqrt (1 - S.eps * κ) • v) :
    g.leviCivitaConnection.ricciTensor x (S.φ x u) (S.φ x v) =
      (S.eps * (2 * ((n : ℝ) - 1) - (n : ℝ) * μ) -
        (2 * ((n : ℝ) - 1) + μ) * Real.sqrt (1 - S.eps * κ)) * g x (S.φ x u) (S.φ x v) := by
  let lam : ℝ := Real.sqrt (1 - S.eps * κ)
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨e, σ, b, σb, hσ, heη, heh, heg, hσb, hbg, hbξ, hσξ, hbk⟩ :=
    hkm.exists_pseudoOrthonormalPhiEigenBasis hκ hdim x
  have hσ_sq : ∀ k, σ k * σ k = 1 := fun k ↦ by rcases hσ k with h | h <;> rw [h] <;> norm_num
  have hpars := parseval_DPlus e σ hσ heη heh heg b σb hbξ hbk hkm hκ huη huh (v := v)
  rw [g.ricciTensor_eq_sum_pseudoOrthonormal g.leviCivitaConnection x b σb hσb hbg
      (S.φ x u) (S.φ x v), sum_adapted_basis]
  have hsum_k : ∀ k : Fin n,
      σb ⟨2 * k.1, by omega⟩ *
          g x (g.leviCivitaConnection.curvatureTensor x (b ⟨2 * k.1, by omega⟩)
            (S.φ x u) (S.φ x v)) (b ⟨2 * k.1, by omega⟩) +
        σb ⟨2 * k.1 + 1, by omega⟩ *
          g x (g.leviCivitaConnection.curvatureTensor x (b ⟨2 * k.1 + 1, by omega⟩)
            (S.φ x u) (S.φ x v)) (b ⟨2 * k.1 + 1, by omega⟩) =
      (2 * S.eps - 2 * lam - S.eps * μ) * g x u v -
        (2 * S.eps - 2 * lam + κ) * (σ k * g x (e k) u * g x (e k) v) := fun k ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hbk k
    rw [h1, h2, h3, h4]
    have hD1 : g x (g.leviCivitaConnection.curvatureTensor x (e k) (S.φ x u) (S.φ x v)) (e k) =
        -(κ + S.eps * μ) * (g x (e k) u * g x (e k) v) := by
      rw [hlc.apply_curvatureTensor_eq_neg, g.apply_comm x (S.φ x v),
        hkm.apply_curvatureTensor_DPlus_DMinus_DPlus_DMinus hκ
          (heη k) (heh k) huη huh (heη k) (heh k) hvη hvh,
        g.apply_comm x u (e k)]
      ring
    have hD2 := hkm.apply_curvatureTensor_DMinus_DMinus_DMinus_DMinus hκ
      (heη k) (heh k) huη huh hvη hvh (heη k) (heh k)
    rw [hD1, hD2, heg k k, ite_eq_left rfl, g.apply_comm x u (e k)]
    linear_combination (2 * S.eps - 2 * lam - S.eps * μ) * g x u v * hσ_sq k
  have hlast : σb (Fin.last (2 * n)) *
      g x (g.leviCivitaConnection.curvatureTensor x (b (Fin.last (2 * n))) (S.φ x u) (S.φ x v))
        (b (Fin.last (2 * n))) =
      (κ - μ * lam) * g x u v := by
    rw [hbξ, hσξ, hlc.apply_curvatureTensor_eq_neg,
      g.leviCivitaConnection.curvatureTensor_antisymm x (S.ξ x) (S.φ x u)]
    simp only [LinearMap.neg_apply, map_neg, neg_neg, hkm.2 x (S.φ x u) (S.ξ x), S.η_ξ, S.η_φ,
      one_smul, zero_smul, sub_zero, S.hOp_ξ, S.hOp_φ_eq_neg_φ_hOp hkm.1, huh, map_add, map_smul,
      smul_eq_mul, S.metric_φ_φ', huη, hvη, mul_zero, g.apply_comm x v u]
    linear_combination (κ - μ * lam) * g x u v * S.eps_mul_eps
  rw [Finset.sum_congr rfl fun k _ ↦ hsum_k k, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hpars, hlast,
    S.metric_φ_φ', huη, mul_zero, zero_mul, sub_zero]
  ring

private theorem ricciTensor_DPlus_DMinus (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    (hκ : S.eps * κ < 1) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {x : M} {u v : TangentSpace I x}
    (huη : S.η x u = 0) (huh : S.hOp x u = Real.sqrt (1 - S.eps * κ) • u)
    (hvη : S.η x v = 0) (hvh : S.hOp x v = (-Real.sqrt (1 - S.eps * κ)) • v) :
    g.leviCivitaConnection.ricciTensor x u v = 0 := by
  let lam : ℝ := Real.sqrt (1 - S.eps * κ)
  have hlam : lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨e, σ, b, σb, _, heη, heh, _, hσb, hbg, hbξ, _, hbk⟩ :=
    hkm.exists_pseudoOrthonormalPhiEigenBasis hκ hdim x
  rw [g.ricciTensor_eq_sum_pseudoOrthonormal g.leviCivitaConnection x b σb hσb hbg u v,
    sum_adapted_basis]
  have hsum0 : ∀ k : Fin n,
      σb ⟨2 * k.1, by omega⟩ *
          g x (g.leviCivitaConnection.curvatureTensor x (b ⟨2 * k.1, by omega⟩) u v)
            (b ⟨2 * k.1, by omega⟩) +
        σb ⟨2 * k.1 + 1, by omega⟩ *
          g x (g.leviCivitaConnection.curvatureTensor x (b ⟨2 * k.1 + 1, by omega⟩) u v)
            (b ⟨2 * k.1 + 1, by omega⟩) = 0 := fun k ↦ by
    obtain ⟨h1, h2, _, _⟩ := hbk k
    rw [h1, h2]
    have hD1 : g x (g.leviCivitaConnection.curvatureTensor x (e k) u v) (e k) = 0 := by
      rw [hlc.apply_curvatureTensor_eq_neg, g.apply_comm x v,
        hkm.curvatureTensor_DPlus_DMinus_eq_zero hκ (heη k) (heh k) huη huh (heη k) (heh k) hvh,
        neg_zero]
    have hD2 : g x (g.leviCivitaConnection.curvatureTensor x (S.φ x (e k)) u v) (S.φ x (e k)) =
        0 := by
      have hφek : S.hOp x (S.φ x (e k)) = (-lam) • S.φ x (e k) := by
        rw [S.hOp_φ_eq_neg_φ_hOp hkm.1, heh k, map_smul]; module
      rw [hlc.apply_curvatureTensor_swap_pairs,
        g.leviCivitaConnection.curvatureTensor_antisymm x v (S.φ x (e k)),
        LinearMap.neg_apply, map_neg, neg_apply,
        hkm.curvatureTensor_DMinus_DPlus_eq_zero hκ (S.η_φ x (e k)) hφek hvη hvh
          (S.η_φ x (e k)) hφek huh, neg_zero]
    rw [hD1, hD2]; ring
  have hlast : g x (g.leviCivitaConnection.curvatureTensor x (b (Fin.last (2 * n))) u v)
      (b (Fin.last (2 * n))) = 0 := by
    rw [hbξ, hlc.apply_curvatureTensor_eq_neg,
      g.leviCivitaConnection.curvatureTensor_antisymm x (S.ξ x) u]
    simp only [LinearMap.neg_apply, map_neg, neg_neg, hkm.2 x u (S.ξ x), S.η_ξ, huη,
      one_smul, zero_smul, sub_zero, S.hOp_ξ, huh, map_add, map_smul, smul_eq_mul,
      g.apply_comm x v u, S.metric_eq_zero_of_hOp_eigen hkm.1 hlam huh hvh, mul_zero, add_zero]
  rw [Finset.sum_congr rfl fun k _ ↦ hsum0 k, Finset.sum_const_zero, hlast, mul_zero, add_zero]

/-- Ricci operator on a `(2n + 1)`-dimensional `(κ, μ)`-contact pseudo-metric manifold with
`ε κ < 1`:
`Q u = ε [2(n - 1) - n μ] u + (2(n - 1) + μ) h u + [2(1 - n) ε + 2 n κ + n ε μ] η(u) ξ`. -/
theorem ricciOp_eq (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u : TangentSpace I x) :
    g.ricciOp g.leviCivitaConnection x u =
      (S.eps * (2 * ((n : ℝ) - 1) - (n : ℝ) * μ)) • u +
        (2 * ((n : ℝ) - 1) + μ) • S.hOp x u +
        (2 * (1 - (n : ℝ)) * S.eps + 2 * (n : ℝ) * κ + (n : ℝ) * S.eps * μ) •
          (S.η x u • S.ξ x) := by
  let lam : ℝ := Real.sqrt (1 - S.eps * κ)
  have hlam : lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hQ_plus : ∀ a : TangentSpace I x, S.η x a = 0 → S.hOp x a = lam • a →
      g.ricciOp g.leviCivitaConnection x a =
        (S.eps * (2 * ((n : ℝ) - 1) - (n : ℝ) * μ) + (2 * ((n : ℝ) - 1) + μ) * lam) • a :=
    fun a haη hah ↦ eq_of_apply_eq g fun w ↦ by
      rw [g.apply_ricciOp_apply, S.eq_projPlus_add_projMinus_add_η_smul_ξ κ x w]
      simp only [map_add, map_smul, smul_apply, smul_eq_mul,
        hkm.ricciTensor_DPlus_DPlus hκ hdim haη hah (S.η_projPlus hkm.1 κ x w)
          (hkm.hOp_projPlus hκ x w),
        hkm.ricciTensor_DPlus_DMinus hκ hdim haη hah (S.η_projMinus hkm.1 κ x w)
          (hkm.hOp_projMinus hκ x w),
        hkm.ricciTensor_ξ hdim x a, haη,
        S.metric_eq_zero_of_hOp_eigen hkm.1 hlam hah (hkm.hOp_projMinus hκ x w),
        S.metric_ξ_right]; ring
  have hQ_minus : ∀ a : TangentSpace I x, S.η x a = 0 → S.hOp x a = (-lam) • a →
      g.ricciOp g.leviCivitaConnection x a =
        (S.eps * (2 * ((n : ℝ) - 1) - (n : ℝ) * μ) - (2 * ((n : ℝ) - 1) + μ) * lam) • a :=
    fun a haη hah ↦ eq_of_apply_eq g fun w ↦ by
      have ha' : a = S.φ x (-S.φ x a) := by rw [map_neg, S.φ_apply_φ, haη]; module
      have hφa_η : S.η x (-S.φ x a) = 0 := by simp
      have hφa_h : S.hOp x (-S.φ x a) = lam • (-S.φ x a) := by
        rw [map_neg, S.hOp_φ_eq_neg_φ_hOp hkm.1, hah, map_smul]; module
      have hwp_η : S.η x (-S.φ x (S.projMinus κ x w)) = 0 := by simp
      have hwp_h : S.hOp x (-S.φ x (S.projMinus κ x w)) = lam • (-S.φ x (S.projMinus κ x w)) := by
        rw [map_neg, S.hOp_φ_eq_neg_φ_hOp hkm.1, hkm.hOp_projMinus hκ x w, map_smul]; module
      have hwm : S.projMinus κ x w = S.φ x (-S.φ x (S.projMinus κ x w)) := by
        rw [map_neg, S.φ_apply_φ, S.η_projMinus hkm.1]; module
      rw [g.apply_ricciOp_apply, S.eq_projPlus_add_projMinus_add_η_smul_ξ κ x w]
      simp only [map_add, map_smul, smul_apply, smul_eq_mul,
        g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x a (S.projPlus κ x w),
        hkm.ricciTensor_DPlus_DMinus hκ hdim (S.η_projPlus hkm.1 κ x w)
          (hkm.hOp_projPlus hκ x w) haη hah,
        hkm.ricciTensor_ξ hdim x a, haη,
        g.apply_comm x a (S.projPlus κ x w),
        S.metric_eq_zero_of_hOp_eigen hkm.1 hlam (hkm.hOp_projPlus hκ x w) hah,
        S.metric_ξ_right]
      conv_lhs => rw [ha', hwm]
      rw [hkm.ricciTensor_DMinus_DMinus hκ hdim hφa_η hφa_h hwp_η hwp_h, ← ha', ← hwm]; ring
  conv_lhs => rw [S.eq_projPlus_add_projMinus_add_η_smul_ξ κ x u]
  rw [map_add, map_add, map_smul,
    hQ_plus _ (S.η_projPlus hkm.1 κ x u) (hkm.hOp_projPlus hκ x u),
    hQ_minus _ (S.η_projMinus hkm.1 κ x u) (hkm.hOp_projMinus hκ x u),
    hkm.ricciOp_ξ hdim x]
  conv_rhs => rw [S.eq_projPlus_add_projMinus_add_η_smul_ξ κ x u]
  simp only [map_add, map_smul, hkm.hOp_projPlus hκ x u, hkm.hOp_projMinus hκ x u, S.hOp_ξ,
    S.η_projPlus hkm.1, S.η_projMinus hkm.1, S.η_ξ, smul_zero, add_zero, zero_add]
  module

/-- **Ricci tensor on a `(κ, μ)`-contact pseudo-metric manifold with `ε κ < 1`**:
`Ric(u, v) = ε [2(n - 1) - n μ] g(u, v) + (2(n - 1) + μ) g(h u, v)`
`+ [2(1 - n) + 2 n ε κ + n μ] η(u) η(v)`. -/
theorem ricciTensor_eq (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u v =
      (S.eps * (2 * ((n : ℝ) - 1) - (n : ℝ) * μ)) * g x u v +
        (2 * ((n : ℝ) - 1) + μ) * g x (S.hOp x u) v +
        (2 * (1 - (n : ℝ)) + 2 * (n : ℝ) * S.eps * κ + (n : ℝ) * μ) * S.η x u * S.η x v := by
  rw [← g.apply_ricciOp_apply, hkm.ricciOp_eq hκ hdim x u]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, S.metric_ξ_left]
  linear_combination (2 * (1 - (n : ℝ)) + (n : ℝ) * μ) * S.η x u * S.η x v * S.eps_mul_eps

/-- Scalar curvature on a `(2n + 1)`-dimensional `(κ, μ)`-contact pseudo-metric manifold with
`ε κ < 1`: `r = 2 n (κ - 2 ε) + 2 n² ε (2 - μ)`. -/
theorem scalarCurvature_eq (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    g.scalarCurvature g.leviCivitaConnection x =
      2 * (n : ℝ) * (κ - 2 * S.eps) + 2 * (n : ℝ) ^ 2 * S.eps * (2 - μ) := by
  have hQ : g.ricciOp g.leviCivitaConnection x =
      (S.eps * (2 * ((n : ℝ) - 1) - (n : ℝ) * μ)) • LinearMap.id +
        (2 * ((n : ℝ) - 1) + μ) • S.hOp x +
        (2 * (1 - (n : ℝ)) * S.eps + 2 * (n : ℝ) * κ + (n : ℝ) * S.eps * μ) •
          (S.η x).smulRight (S.ξ x) := by
    ext u; exact hkm.ricciOp_eq hκ hdim x u
  rw [g.scalarCurvature_eq_trace_ricciOp, hQ, map_add, map_add, map_smul, map_smul, map_smul,
    LinearMap.trace_id, LinearMap.trace_smulRight, S.trace_hOp hkm.1 x, S.η_ξ]
  have htx : Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 := hdim
  rw [htx]; simp only [smul_eq_mul]; push_cast; ring

end IsKappaMuContactPseudoMetric

end AlmostContactPseudoMetricStructure

end

end Papers.arxiv_2103_05052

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

public import Papers.arxiv_2103_05052.Defs
public import Papers.arxiv_2103_05052.PhiBasis

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Contact, `K`-Contact, and Sasakian Pseudo-Metric Identities

Develops the Section 2 covariant-derivative, structure-operator `h`, curvature, and Ricci
identities on contact, `K`-contact, and Sasakian pseudo-metric manifolds `(M, φ, ξ, η, g)` with
indefinite nondegenerate metric `g` and causal sign `ε = g(ξ, ξ) ∈ {±1}`.

## Main declarations

- General contact pseudo-metric identities: `η_covDeriv_ξ`, `covDerivEta_eq_apply_covDeriv_ξ`,
  `twoDEta_eq_covDerivEta`, `extDerivEta_eq_covDerivEta`, `nijenhuisTorsion_eq_covDerivPhi`,
  `covDeriv_ξ_ξ`, `hOp_ξ`, `η_hOp`, `hOp_φ_eq_neg_φ_hOp`, `covDerivPhi_ξ`, `metric_hOp_comm`,
  `covDeriv_ξ_eq`, `trace_hOp`, `trace_hOp_comp_φ`, `curvatureTensor_ξ_ξ_eq`,
  `ricciTensor_ξ_ξ_eq`, `ricciTensor_ξ_ξ`, and `isKContactPseudoMetric_iff_hOp_eq_zero`.
- `K`-contact identities: `covDeriv_ξ_eq_of_isKContact`, `covDerivEta_eq_of_isKContact`,
  `curvatureTensor_ξ_ξ_of_isKContact`, `curvatureTensor_ξ_eq_of_isKContact`,
  `ricciTensor_ξ_of_isKContact`, and `ricciOp_ξ_of_isKContact`.
- Sasakian identities and Lemma 2.2: `isSasakianPseudoMetric_iff_covDerivPhi`,
  `IsSasakianPseudoMetric.covDerivPhi_eq`, `IsSasakianPseudoMetric.isKContactPseudoMetric`,
  `IsSasakianPseudoMetric.curvatureTensor_ξ`, `IsSasakianPseudoMetric.curvatureTensor_φ`,
  `IsSasakianPseudoMetric.ricciTensor_ξ`, `IsSasakianPseudoMetric.ricciTensor_φ_φ`,
  `IsSasakianPseudoMetric.ricciTensor_φ_φ_of_finrank`, and
  `IsSasakianPseudoMetric.ricciOp_comp_φ`.

## Source correspondence

- Eftekhar Asgharzadeh and Morteza Faghfouri, *$\eta$-Ricci solitons on contact pseudo-metric
  manifolds*, `arXiv:2103.05052v1`, Section 2: equations (6)–(11) (`main.tex:87–92`), (12)–(13)
  (`main.tex:99–100`), (16)–(17) (`main.tex:121–122`), and Lemma 2.2 (`main.tex:125–147`,
  `\label{pre:qVarphi}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_05052

open Bundle CovariantDerivative FiberBundle TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace AlmostContactPseudoMetricStructure

section BasicCovariant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_ξ' (S : AlmostContactPseudoMetricStructure g) : CMDiff ∞ (T% S.ξ) :=
  S.contMDiff_ξ

omit [FiniteDimensional ℝ E] in
private theorem contMDiff_φ_apply' (S : AlmostContactPseudoMetricStructure g)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun y ↦ S.φ y (X y)) :=
  S.contMDiff_φ_apply hX

omit [FiniteDimensional ℝ E] in
private theorem mdOf {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) (x : M) :
    MDiffAt (T% W) x :=
  hW.contMDiffAt.mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] in
private theorem fun_φ_ξ (S : AlmostContactPseudoMetricStructure g) :
    (fun y ↦ S.φ y (S.ξ y)) = 0 :=
  funext S.φ_ξ

omit [FiniteDimensional ℝ E] in
private theorem fun_η_φ (S : AlmostContactPseudoMetricStructure g)
    (U : Π y : M, TangentSpace I y) : (fun y ↦ S.η y (S.φ y (U y))) = fun _ ↦ (0 : ℝ) :=
  funext fun y ↦ S.η_φ y (U y)

omit [FiniteDimensional ℝ E] in
private theorem eq_of_apply_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    {u v : TangentSpace I x} (h : ∀ w : TangentSpace I x, g x u w = g x v w) : u = v :=
  sub_eq_zero.mp ((g.nondegenerate x).1 _ fun w ↦ by
    change g x (u - v) w = 0; rw [map_sub, sub_apply, h w, sub_self])

private theorem torsion_free (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {U V : Π y : M, TangentSpace I y} {x : M} (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) :
    g.leviCivitaConnection V x (U x) - g.leviCivitaConnection U x (V x) =
      mlieBracket I U V x :=
  (g.leviCivitaConnection.torsion_eq_zero_iff.mp
    g.isLeviCivitaConnection_leviCivitaConnection.torsion) hU hV

private theorem cov_const_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (c : ℝ)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ c • Y y) x u = c • g.leviCivitaConnection Y x u := by
  change g.leviCivitaConnection ((fun _ : M ↦ c) • Y) x u = _
  rw [(g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)).leibniz hY
    mdifferentiableAt_const (Set.mem_univ x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const,
    zero_apply, zero_smul, add_zero]

private theorem cov_sub (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Y Z : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ Y y - Z y) x u =
      g.leviCivitaConnection Y x u - g.leviCivitaConnection Z x u := by
  have hfun : (fun y ↦ Y y - Z y) = Y + (fun _ : M ↦ (-1 : ℝ)) • Z :=
    funext fun y ↦ by simp [sub_eq_add_neg]
  rw [hfun, (g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)).add hY
    ((mdifferentiableAt_const (c := (-1 : ℝ))).smul_section hZ) (Set.mem_univ x), add_apply]
  change g.leviCivitaConnection Y x u + g.leviCivitaConnection (fun y ↦ (-1 : ℝ) • Z y) x u = _
  rw [cov_const_smul g (-1) hZ u]; module

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mlieBracket_self_apply (V : Π y : M, TangentSpace I y) (x : M) :
    mlieBracket I V V x = 0 := by
  have hs := mlieBracket_swap_apply (I := I) (V := V) (W := V) (x := x)
  linear_combination (norm := module) (2⁻¹ : ℝ) • hs

omit [FiniteDimensional ℝ E] in
private theorem fundamentalForm_φ_φ (S : AlmostContactPseudoMetricStructure g) (x : M)
    (u v : TangentSpace I x) :
    S.fundamentalForm x (S.φ x u) (S.φ x v) = S.fundamentalForm x u v := by
  rw [fundamentalForm_def, fundamentalForm_def, S.metric_φ_φ', S.η_φ, mul_zero, sub_zero]

private theorem trace_eq_zero_of_anticomm_φ (S : AlmostContactPseudoMetricStructure g) (x : M)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x) (hξ : A (S.ξ x) = 0)
    (hη : ∀ u, S.η x (A u) = 0) (hanti : ∀ u, A (S.φ x u) = -S.φ x (A u)) :
    LinearMap.trace ℝ (TangentSpace I x) A = 0 := by
  have h1 : (A.comp (-S.φ x)).comp (S.φ x) = A := by ext u; simp [S.φ_apply_φ, hξ]
  have h2 : (S.φ x).comp (A.comp (-S.φ x)) = -A := by ext u; simp [hanti, S.φ_apply_φ, hη]
  have htr := LinearMap.trace_comp_comm' (A.comp (-S.φ x)) (S.φ x)
  rw [h1, h2, map_neg] at htr; linarith

/-- Since `g(ξ, ξ) = ε` is constant, `∇_u ξ` is orthogonal to `ξ`: `η(∇_u ξ) = 0`. -/
@[simp, grind =]
theorem η_covDeriv_ξ (S : AlmostContactPseudoMetricStructure g) (x : M)
    (u : TangentSpace I x) : S.η x (g.leviCivitaConnection S.ξ x u) = 0 := by
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    (S.mdifferentiableAt_ξ x) (S.mdifferentiableAt_ξ x) u
  have hconst : (fun y ↦ g y (S.ξ y) (S.ξ y)) = fun _ ↦ S.eps := funext S.metric_ξ_ξ
  rw [hconst, mvfderiv_const, zero_apply, S.metric_ξ_right, S.metric_ξ_left] at hm
  have h1 : S.eps * (S.eps * S.η x (g.leviCivitaConnection S.ξ x u)) = 0 := by
    linear_combination -(S.eps / 2) * hm
  rwa [← mul_assoc, S.eps_mul_eps, one_mul] at h1

/-- Metric-compatibility identity `(∇_X η)(Y) = ε g(∇_X ξ, Y)` for smooth `Y`. -/
theorem covDerivEta_eq_apply_covDeriv_ξ (S : AlmostContactPseudoMetricStructure g)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x = S.eps * g x (g.leviCivitaConnection S.ξ x (X x)) (Y x) := by
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hfun : (fun y ↦ S.η y (Y y)) = S.eps • fun y ↦ g y (S.ξ y) (Y y) :=
    funext fun y ↦ S.η_eq_eps_mul_metric_ξ y (Y y)
  rw [covDerivEta_def, hfun, TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
    hmc.mvfderiv_eq (S.mdifferentiableAt_ξ x) (mdOf hY x) (X x), S.metric_ξ_left]
  linear_combination S.η x (g.leviCivitaConnection Y x (X x)) * S.eps_mul_eps

/-- Torsion-free identity `2 dη(X, Y) = (∇_X η)(Y) - (∇_Y η)(X)`. -/
theorem twoDEta_eq_covDerivEta (S : AlmostContactPseudoMetricStructure g)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.twoDEta X Y x = S.covDerivEta X Y x - S.covDerivEta Y X x := by
  rw [twoDEta_def, ← torsion_free g (mdOf hX x) (mdOf hY x), map_sub, covDerivEta_def,
    covDerivEta_def]; ring

/-- Torsion-free exterior-derivative identity `dη(X, Y) = (1 / 2) ((∇_X η)(Y) - (∇_Y η)(X))`. -/
theorem extDerivEta_eq_covDerivEta (S : AlmostContactPseudoMetricStructure g)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.extDerivEta X Y x = (1 / 2 : ℝ) * (S.covDerivEta X Y x - S.covDerivEta Y X x) := by
  rw [extDerivEta_def, S.twoDEta_eq_covDerivEta hX hY x]

/-- Torsion-free formula for the Nijenhuis torsion `[φ, φ]` in terms of `covDerivPhi`. -/
theorem nijenhuisTorsion_eq_covDerivPhi (S : AlmostContactPseudoMetricStructure g)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.nijenhuisTorsion X Y x =
      S.covDerivPhi (fun y ↦ S.φ y (X y)) Y x - S.covDerivPhi (fun y ↦ S.φ y (Y y)) X x +
        S.φ x (S.covDerivPhi Y X x) - S.φ x (S.covDerivPhi X Y x) := by
  rw [nijenhuisTorsion_def,
    ← torsion_free g (S.mdifferentiableAt_φ_apply hX x) (S.mdifferentiableAt_φ_apply hY x),
    ← torsion_free g (mdOf hX x) (mdOf hY x),
    ← torsion_free g (S.mdifferentiableAt_φ_apply hX x) (mdOf hY x),
    ← torsion_free g (mdOf hX x) (S.mdifferentiableAt_φ_apply hY x),
    covDerivPhi_def, covDerivPhi_def, covDerivPhi_def, covDerivPhi_def]
  simp only [map_sub]; abel

private def threeDPhi (S : AlmostContactPseudoMetricStructure g)
    (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.fundamentalForm y (Y y) (Z y)) x (X x) +
    mvfderiv I (fun y ↦ S.fundamentalForm y (Z y) (X y)) x (Y x) +
    mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (Y y)) x (Z x) -
    S.fundamentalForm x (mlieBracket I X Y x) (Z x) -
    S.fundamentalForm x (mlieBracket I Y Z x) (X x) -
    S.fundamentalForm x (mlieBracket I Z X x) (Y x)

private def nijenhuisTwo (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  (mvfderiv I (fun y ↦ S.η y (Y y)) x (S.φ x (X x)) -
      S.η x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x)) -
    (mvfderiv I (fun y ↦ S.η y (X y)) x (S.φ x (Y x)) -
      S.η x (mlieBracket I (fun y ↦ S.φ y (Y y)) X x))

private theorem threeDPhi_eq_zero_of_isContactPseudoMetric
    {S : AlmostContactPseudoMetricStructure g} (hc : S.IsContactPseudoMetric)
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) : S.threeDPhi X Y Z x = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 3) M := .of_le (n := ∞) (by simp)
  have h2 := S.isContactPseudoMetric_iff_twoDEta.mp hc
  have hderiv : ∀ {U V W : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% U) → CMDiff ∞ (T% V) → CMDiff ∞ (T% W) →
      2 * mvfderiv I (fun y ↦ S.fundamentalForm y (V y) (W y)) x (U x) =
        mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ S.η z (W z)) y (V y)) x (U x) -
          mvfderiv I (fun y ↦ mvfderiv I (fun z ↦ S.η z (V z)) y (W y)) x (U x) -
          mvfderiv I (fun y ↦ S.η y (mlieBracket I V W y)) x (U x) := fun {U V W} _ hV hW ↦ by
    have hfun : (2 : ℝ) • (fun y ↦ S.fundamentalForm y (V y) (W y)) =
        ((fun y ↦ mvfderiv I (fun z ↦ S.η z (W z)) y (V y)) -
          (fun y ↦ mvfderiv I (fun z ↦ S.η z (V z)) y (W y))) -
          (fun y ↦ S.η y (mlieBracket I V W y)) := funext fun y ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, fundamentalForm_def,
        ← h2 hV hW y, twoDEta_def]
    have h1 := TauCeti.mdifferentiableAt_mvfderiv_apply
      ((S.contMDiff_η_apply hW).contMDiffAt (x := x)) (by simp) (mdOf hV x)
    have h2' := TauCeti.mdifferentiableAt_mvfderiv_apply
      ((S.contMDiff_η_apply hV).contMDiffAt (x := x)) (by simp) (mdOf hW x)
    have hsm : 2 * mvfderiv I (fun y ↦ S.fundamentalForm y (V y) (W y)) x (U x) =
        mvfderiv I ((2 : ℝ) • fun y ↦ S.fundamentalForm y (V y) (W y)) x (U x) := by
      rw [TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    rw [hsm, hfun, mvfderiv_sub (h1.sub h2') (S.mdifferentiableAt_η_apply
      (contMDiff_mlieBracket hV hW) x), mvfderiv_sub h1 h2']; simp
  have hbrX :=
    mvfderiv_mlieBracket (S.contMDiff_η_apply hX).contMDiffAt (by simp) (mdOf hY x) (mdOf hZ x)
  have hbrY :=
    mvfderiv_mlieBracket (S.contMDiff_η_apply hY).contMDiffAt (by simp) (mdOf hZ x) (mdOf hX x)
  have hbrZ :=
    mvfderiv_mlieBracket (S.contMDiff_η_apply hZ).contMDiffAt (by simp) (mdOf hX x) (mdOf hY x)
  have hjac : S.η x (mlieBracket I (mlieBracket I X Y) Z x) +
      S.η x (mlieBracket I (mlieBracket I Y Z) X x) +
      S.η x (mlieBracket I (mlieBracket I Z X) Y x) = 0 := by
    have hηj := congrArg (S.η x) (jacobi_identity_mlieBracket_apply (I := I)
      (hX.contMDiffAt.of_le (by simp)) (hY.contMDiffAt.of_le (by simp))
      (hZ.contMDiffAt.of_le (by simp)))
    rw [mlieBracket_swap_apply (V := mlieBracket I X Y) (W := Z),
      mlieBracket_swap_apply (V := mlieBracket I Y Z) (W := X),
      mlieBracket_swap_apply (V := mlieBracket I Z X) (W := Y)]
    simp only [map_add, map_neg, map_zero] at hηj ⊢; linarith
  have hXY' := h2 (contMDiff_mlieBracket hX hY) hZ x
  have hYZ' := h2 (contMDiff_mlieBracket hY hZ) hX x
  have hZX' := h2 (contMDiff_mlieBracket hZ hX) hY x
  rw [twoDEta_def] at hXY' hYZ' hZX'
  have hd1 := hderiv hX hY hZ; have hd2 := hderiv hY hZ hX; have hd3 := hderiv hZ hX hY
  rw [threeDPhi, fundamentalForm_def, fundamentalForm_def, fundamentalForm_def]; linarith

omit [FiniteDimensional ℝ E] in
private theorem nijenhuisTwo_eq_zero_of_isContactPseudoMetric
    {S : AlmostContactPseudoMetricStructure g} (hc : S.IsContactPseudoMetric)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.nijenhuisTwo X Y x = 0 := by
  have h2 := S.isContactPseudoMetric_iff_twoDEta.mp hc
  have h1 := h2 (S.contMDiff_φ_apply' hX) hY x; have h2' := h2 (S.contMDiff_φ_apply' hY) hX x
  rw [twoDEta_def, S.fun_η_φ X, mvfderiv_const, zero_apply, sub_zero] at h1
  rw [twoDEta_def, S.fun_η_φ Y, mvfderiv_const, zero_apply, sub_zero] at h2'
  rw [nijenhuisTwo, h1, h2', g.apply_comm x (S.φ x (Y x))]; ring

private theorem blair_koszul_identity (S : AlmostContactPseudoMetricStructure g)
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    2 * g x (S.covDerivPhi X Y x) (Z x) =
      S.threeDPhi X (fun y ↦ S.φ y (Y y)) (fun y ↦ S.φ y (Z y)) x - S.threeDPhi X Y Z x +
        g x (S.normalityTensor Y Z x) (S.φ x (X x)) +
        S.eps * S.nijenhuisTwo Y Z x * S.η x (X x) +
        S.eps * S.twoDEta (fun y ↦ S.φ y (Y y)) X x * S.η x (Z x) -
        S.eps * S.twoDEta (fun y ↦ S.φ y (Z y)) X x * S.η x (Y x) := by
  have hηXd := S.mdifferentiableAt_η_apply hX x; have hηYd := S.mdifferentiableAt_η_apply hY x
  have hηZd := S.mdifferentiableAt_η_apply hZ x
  have hcov_lhs : 2 * g x (S.covDerivPhi X Y x) (Z x) =
      g.koszul X (fun y ↦ S.φ y (Y y)) Z x + g.koszul X Y (fun y ↦ S.φ y (Z y)) x := by
    rw [covDerivPhi_def, map_sub, sub_apply, S.metric_φ_left, sub_neg_eq_add, mul_add,
      g.two_apply_leviCivitaConnection_eq_koszul (mdOf hX x) (S.mdifferentiableAt_φ_apply hY x)
        (mdOf hZ x),
      g.two_apply_leviCivitaConnection_eq_koszul (mdOf hX x) (mdOf hY x)
        (S.mdifferentiableAt_φ_apply hZ x)]
  have hΦ_φY_φZ : (fun y ↦ S.fundamentalForm y (S.φ y (Y y)) (S.φ y (Z y))) =
      fun y ↦ S.fundamentalForm y (Y y) (Z y) := funext fun y ↦ S.fundamentalForm_φ_φ y (Y y) (Z y)
  have hΦ_φZ_X : (fun y ↦ S.fundamentalForm y (S.φ y (Z y)) (X y)) =
      (fun y ↦ g y (Z y) (X y)) - S.eps • ((fun y ↦ S.η y (Z y)) * (fun y ↦ S.η y (X y))) :=
    funext fun y ↦ by rw [fundamentalForm_def, S.metric_φ_φ']; simp [mul_assoc]
  have hΦ_X_φY : (fun y ↦ S.fundamentalForm y (X y) (S.φ y (Y y))) =
      -(fun y ↦ g y (X y) (Y y)) + S.eps • ((fun y ↦ S.η y (X y)) * (fun y ↦ S.η y (Y y))) :=
    funext fun y ↦ by
      simp only [fundamentalForm_def, S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul,
        S.metric_ξ_right, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.mul_apply]; ring
  have hd_φZ_X : mvfderiv I (fun y ↦ S.fundamentalForm y (S.φ y (Z y)) (X y)) x (S.φ x (Y x)) =
      mvfderiv I (fun y ↦ g y (Z y) (X y)) x (S.φ x (Y x)) -
        S.eps * S.η x (Z x) * mvfderiv I (fun y ↦ S.η y (X y)) x (S.φ x (Y x)) -
        S.eps * S.η x (X x) * mvfderiv I (fun y ↦ S.η y (Z y)) x (S.φ x (Y x)) := by
    rw [hΦ_φZ_X, mvfderiv_sub (g.mdifferentiableAt_apply (mdOf hZ x) (mdOf hX x))
        ((hηZd.mul hηXd).const_smul S.eps),
      TauCeti.mvfderiv_const_smul_field, mvfderiv_mul hηZd hηXd]
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
  have hd_X_φY : mvfderiv I (fun y ↦ S.fundamentalForm y (X y) (S.φ y (Y y))) x (S.φ x (Z x)) =
      -mvfderiv I (fun y ↦ g y (X y) (Y y)) x (S.φ x (Z x)) +
        S.eps * S.η x (X x) * mvfderiv I (fun y ↦ S.η y (Y y)) x (S.φ x (Z x)) +
        S.eps * S.η x (Y x) * mvfderiv I (fun y ↦ S.η y (X y)) x (S.φ x (Z x)) := by
    rw [hΦ_X_φY, mvfderiv_add (g.mdifferentiableAt_apply (mdOf hX x) (mdOf hY x)).neg
        ((hηXd.mul hηYd).const_smul S.eps),
      mvfderiv_neg, TauCeti.mvfderiv_const_smul_field, mvfderiv_mul hηXd hηYd]
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; ring
  have hK : ∀ (U V : Π y : M, TangentSpace I y),
      (fun y ↦ g y (S.φ y (U y)) (V y)) = -(fun y ↦ S.fundamentalForm y (U y) (V y)) :=
    fun U V ↦ funext fun y ↦ by rw [Pi.neg_apply, fundamentalForm_def, S.metric_φ_left]
  have hdecomp : ∀ w : TangentSpace I x,
      g x w (X x) = g x (S.φ x w) (S.φ x (X x)) + S.eps * S.η x w * S.η x (X x) := fun w ↦ by
    rw [S.metric_φ_φ']; ring
  rw [hcov_lhs, g.koszul_apply, g.koszul_apply, hK Y Z, hK Z X, mvfderiv_neg, mvfderiv_neg,
    threeDPhi, threeDPhi, hΦ_φY_φZ, hd_φZ_X, hd_X_φY, normalityTensor_def, nijenhuisTorsion_def,
    nijenhuisTwo, twoDEta_def, twoDEta_def, twoDEta_def, S.fun_η_φ Y, S.fun_η_φ Z, mvfderiv_const,
    zero_apply]
  simp only [neg_apply, fundamentalForm_def, S.φ_apply_φ, map_add, map_sub, map_neg, map_smul,
    add_apply, sub_apply, smul_apply, smul_eq_mul, S.metric_ξ_right, S.metric_ξ_left, S.η_φ,
    hdecomp (mlieBracket I (fun y ↦ S.φ y (Y y)) Z x),
    hdecomp (mlieBracket I Y (fun y ↦ S.φ y (Z y)) x)]
  rw [mlieBracket_swap_apply (V := fun y ↦ S.φ y (Z y)) (W := X),
    mlieBracket_swap_apply (V := Z) (W := X),
    mlieBracket_swap_apply (V := fun y ↦ S.φ y (Y y)) (W := X),
    mlieBracket_swap_apply (V := fun y ↦ S.φ y (Z y)) (W := Y),
    S.metric_φ_right x (mlieBracket I X Z x) (Y x),
    S.metric_φ_right x (-mlieBracket I X Z x) (Y x)]
  simp only [map_neg, neg_apply, neg_neg]; ring

omit [FiniteDimensional ℝ E] in
private theorem twoDEta_ξ_left {S : AlmostContactPseudoMetricStructure g}
    (hc : S.IsContactPseudoMetric) {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X))
    (x : M) : S.twoDEta S.ξ X x = 0 := by
  rw [(S.isContactPseudoMetric_iff_twoDEta.mp hc) S.contMDiff_ξ' hX x, S.metric_ξ_left, S.η_φ]
  ring

private theorem threeDPhi_eq_covDerivPhi (S : AlmostContactPseudoMetricStructure g)
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.threeDPhi X Y Z x =
      g x (Y x) (S.covDerivPhi X Z x) + g x (Z x) (S.covDerivPhi Y X x) +
        g x (X x) (S.covDerivPhi Z Y x) := by
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hterm : ∀ {U V W : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% U) → CMDiff ∞ (T% V) → CMDiff ∞ (T% W) →
      mvfderiv I (fun y ↦ S.fundamentalForm y (V y) (W y)) x (U x) =
        S.fundamentalForm x (g.leviCivitaConnection V x (U x)) (W x) +
          S.fundamentalForm x (V x) (g.leviCivitaConnection W x (U x)) +
          g x (V x) (S.covDerivPhi U W x) := fun {U V W} _ hV hW ↦ by
    change mvfderiv I (fun y ↦ g y (V y) (S.φ y (W y))) x _ = _
    rw [hmc.mvfderiv_eq (mdOf hV x) (S.mdifferentiableAt_φ_apply hW x), covDerivPhi_def, map_sub,
      fundamentalForm_def, fundamentalForm_def]; ring
  rw [threeDPhi, hterm hX hY hZ, hterm hY hZ hX, hterm hZ hX hY,
    ← torsion_free g (mdOf hX x) (mdOf hY x), ← torsion_free g (mdOf hY x) (mdOf hZ x),
    ← torsion_free g (mdOf hZ x) (mdOf hX x)]
  simp only [fundamentalForm_def, map_sub, sub_apply]
  rw [S.metric_φ_right x (g.leviCivitaConnection X x (Y x)) (Z x),
    g.apply_comm x (S.φ x (g.leviCivitaConnection X x (Y x))) (Z x),
    S.metric_φ_right x (g.leviCivitaConnection Y x (Z x)) (X x),
    g.apply_comm x (S.φ x (g.leviCivitaConnection Y x (Z x))) (X x),
    S.metric_φ_right x (g.leviCivitaConnection Z x (X x)) (Y x),
    g.apply_comm x (S.φ x (g.leviCivitaConnection Z x (X x))) (Y x)]; ring

private theorem covDerivPhi_φ_add (S : AlmostContactPseudoMetricStructure g)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x : M) :
    S.covDerivPhi X (fun y ↦ S.φ y (Y y)) x + S.φ x (S.covDerivPhi X Y x) =
      S.covDerivEta X Y x • S.ξ x + S.η x (Y x) • g.leviCivitaConnection S.ξ x (X x) := by
  have hcov := g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)
  have hφ2 : (fun y ↦ S.φ y (S.φ y (Y y))) =
      (fun _ : M ↦ (-1 : ℝ)) • Y + (fun y ↦ S.η y (Y y)) • S.ξ :=
    funext fun y ↦ by simp [S.φ_apply_φ]
  rw [covDerivPhi_def, covDerivPhi_def, map_sub, hφ2,
    hcov.add ((mdifferentiableAt_const (c := (-1 : ℝ))).smul_section (mdOf hY x))
      ((S.mdifferentiableAt_η_apply hY x).smul_section (S.mdifferentiableAt_ξ x)) (Set.mem_univ x),
    add_apply]
  change (g.leviCivitaConnection (fun y ↦ (-1 : ℝ) • Y y) x (X x) +
    g.leviCivitaConnection ((fun y ↦ S.η y (Y y)) • S.ξ) x (X x)) - _ + _ = _
  rw [cov_const_smul g (-1) (mdOf hY x) (X x),
    hcov.leibniz (S.mdifferentiableAt_ξ x) (S.mdifferentiableAt_η_apply hY x) (Set.mem_univ x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_one_smul,
    S.φ_apply_φ, covDerivEta_def]; module

end BasicCovariant

/-! ### 1. Contact, `K`-Contact, and Sasakian Pseudo-Metric Identities -/

section HausdorffIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

private theorem eq_of_apply_contMDiff_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {x : M} {u v : TangentSpace I x}
    (h : ∀ ⦃Z : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% Z) → g x u (Z x) = g x v (Z x)) :
    u = v :=
  eq_of_apply_eq g fun w ↦ by
    obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w; exact h hZ

/-- The structure operator `h = (1 / 2) 𝓛_ξ φ` annihilates `ξ`: `h ξ = 0`. -/
@[simp, grind =]
theorem hOp_ξ (S : AlmostContactPseudoMetricStructure g) (x : M) : S.hOp x (S.ξ x) = 0 := by
  rw [S.hOp_apply_eq S.contMDiff_ξ' x, lieDerivXiPhi_def, S.fun_φ_ξ, mlieBracket_zero_right,
    mlieBracket_self_apply]; simp

private theorem normalityTensor_ξ_right {S : AlmostContactPseudoMetricStructure g}
    (hc : S.IsContactPseudoMetric) {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y))
    (x : M) : S.normalityTensor Y S.ξ x = (2 : ℝ) • S.φ x (S.hOp x (Y x)) := by
  have h2 := (S.isContactPseudoMetric_iff_twoDEta.mp hc) hY S.contMDiff_ξ' x
  rw [S.φ_ξ, map_zero, mul_zero] at h2
  rw [normalityTensor_def, nijenhuisTorsion_def, h2, zero_smul, add_zero, S.fun_φ_ξ,
    mlieBracket_zero_right, mlieBracket_zero_right, Pi.zero_apply, zero_add, map_zero, sub_zero,
    mlieBracket_swap_apply (V := Y) (W := S.ξ),
    mlieBracket_swap_apply (V := fun y ↦ S.φ y (Y y)) (W := S.ξ),
    S.hOp_apply_eq hY x, lieDerivXiPhi_def]
  simp only [map_neg, map_smul, map_sub]; module

/-- On any contact pseudo-metric manifold, `ξ` is geodesic: `∇_ξ ξ = 0`. -/
theorem covDeriv_ξ_ξ (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    (x : M) : g.leviCivitaConnection S.ξ x (S.ξ x) = 0 := by
  refine eq_of_apply_contMDiff_eq g fun Z hZ ↦ ?_
  have h0 := twoDEta_ξ_left hc hZ x
  rw [S.twoDEta_eq_covDerivEta S.contMDiff_ξ' hZ x,
    S.covDerivEta_eq_apply_covDeriv_ξ S.ξ hZ x,
    S.covDerivEta_eq_apply_covDeriv_ξ Z S.contMDiff_ξ' x,
    S.metric_ξ_right, S.η_covDeriv_ξ] at h0
  have h1 : S.eps * (S.eps * g x (g.leviCivitaConnection S.ξ x (S.ξ x)) (Z x)) = 0 := by
    linear_combination S.eps * h0
  rw [← mul_assoc, S.eps_mul_eps, one_mul] at h1; simpa using h1

/-- On a contact pseudo-metric manifold, `η (h u) = 0` for all tangent vectors `u`. -/
@[simp, grind =]
theorem η_hOp (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    (x : M) (u : TangentSpace I x) : S.η x (S.hOp x u) = 0 := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have h0 := twoDEta_ξ_left hc (S.contMDiff_φ_apply' hX) x
  have hηξ : (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext S.η_ξ
  rw [twoDEta_def, S.fun_η_φ X, hηξ, mvfderiv_const, mvfderiv_const, zero_apply, zero_apply] at h0
  rw [S.hOp_apply_eq hX x, lieDerivXiPhi_def, map_smul, map_sub, S.η_φ, sub_zero, smul_eq_mul]
  linarith

/-- On a contact pseudo-metric manifold, `h` anticommutes with `φ`: `h (φ u) = -φ (h u)`. -/
theorem hOp_φ_eq_neg_φ_hOp (S : AlmostContactPseudoMetricStructure g)
    (hc : S.IsContactPseudoMetric) (x : M) (u : TangentSpace I x) :
    S.hOp x (S.φ x u) = -S.φ x (S.hOp x u) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hφ2 : (fun y ↦ S.φ y (S.φ y (X y))) = -X + (fun y ↦ S.η y (X y)) • S.ξ :=
    funext fun y ↦ by simp [S.φ_apply_φ]
  have hbr : mlieBracket I S.ξ (fun y ↦ S.φ y (S.φ y (X y))) x =
      -mlieBracket I S.ξ X x + mvfderiv I (fun y ↦ S.η y (X y)) x (S.ξ x) • S.ξ x := by
    rw [mlieBracket_swap_apply (V := S.ξ) (W := fun y ↦ S.φ y (S.φ y (X y))), hφ2,
      mlieBracket_add_left (mdOf hX.neg_section x)
        (mdOf ((S.contMDiff_η_apply hX).smul_section S.contMDiff_ξ') x),
      mlieBracket_neg_left,
      mlieBracket_smul_left (S.mdifferentiableAt_η_apply hX x) (S.mdifferentiableAt_ξ x),
      mlieBracket_self_apply, smul_zero, add_zero, mlieBracket_swap_apply (V := X) (W := S.ξ)]
    module
  have h0 := twoDEta_ξ_left hc hX x
  have hηξ : (fun y ↦ S.η y (S.ξ y)) = fun _ ↦ (1 : ℝ) := funext S.η_ξ
  rw [twoDEta_def, hηξ, mvfderiv_const, zero_apply, sub_zero] at h0
  rw [S.hOp_apply_eq (S.contMDiff_φ_apply' hX) x, S.hOp_apply_eq hX x, lieDerivXiPhi_def,
    lieDerivXiPhi_def, hbr, show mvfderiv I (fun y ↦ S.η y (X y)) x (S.ξ x) =
      S.η x (mlieBracket I S.ξ X x) by linarith, map_smul, map_sub, S.φ_apply_φ]; module

/-- On a contact pseudo-metric manifold, `φ` is parallel along `ξ`: `(∇_ξ φ) Y = 0`. -/
theorem covDerivPhi_ξ (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivPhi S.ξ Y x = 0 := by
  refine eq_of_apply_contMDiff_eq g fun Z hZ ↦ ?_
  have hbk := S.blair_koszul_identity S.contMDiff_ξ' hY hZ x
  have h2 := S.isContactPseudoMetric_iff_twoDEta.mp hc
  rw [threeDPhi_eq_zero_of_isContactPseudoMetric hc S.contMDiff_ξ'
        (S.contMDiff_φ_apply' hY) (S.contMDiff_φ_apply' hZ) x,
    threeDPhi_eq_zero_of_isContactPseudoMetric hc S.contMDiff_ξ' hY hZ x,
    nijenhuisTwo_eq_zero_of_isContactPseudoMetric hc hY hZ x,
    h2 (S.contMDiff_φ_apply' hY) S.contMDiff_ξ' x,
    h2 (S.contMDiff_φ_apply' hZ) S.contMDiff_ξ' x, S.φ_ξ] at hbk
  simp only [map_zero, zero_add, mul_zero, zero_mul, sub_zero] at hbk
  rw [map_zero, zero_apply]; linarith

private theorem cov_φ_ξ {S : AlmostContactPseudoMetricStructure g} (hc : S.IsContactPseudoMetric)
    {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) (x : M) :
    g.leviCivitaConnection (fun y ↦ S.φ y (W y)) x (S.ξ x) =
      S.φ x (g.leviCivitaConnection W x (S.ξ x)) :=
  sub_eq_zero.mp (S.covDerivPhi_ξ hc hW x)

private theorem metric_covDeriv_ξ_aux {S : AlmostContactPseudoMetricStructure g}
    (hc : S.IsContactPseudoMetric) (x : M) (u v : TangentSpace I x) :
    g x (g.leviCivitaConnection S.ξ x u) v =
      g x (S.hOp x v) (S.φ x u) - S.eps * g x (S.φ x u) v := by
  have hstep : ∀ a b : TangentSpace I x,
      g x (g.leviCivitaConnection S.ξ x a) (S.φ x b) =
        -g x (S.hOp x b) a - S.eps * (g x b a - S.eps * S.η x b * S.η x a) := fun a b ↦ by
    obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ a
    obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ b
    have hbk := S.blair_koszul_identity hX hY S.contMDiff_ξ' x
    have h2 := S.isContactPseudoMetric_iff_twoDEta.mp hc
    have hconst0 : (fun y ↦ g y (S.φ y (Y y)) (S.ξ y)) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by rw [S.metric_ξ_right, S.η_φ, mul_zero]
    have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      (S.mdifferentiableAt_φ_apply hY x) (S.mdifferentiableAt_ξ x) (X x)
    rw [hconst0, mvfderiv_const, zero_apply] at hm
    have hlhs : g x (S.covDerivPhi X Y x) (S.ξ x) =
        -g x (g.leviCivitaConnection S.ξ x (X x)) (S.φ x (Y x)) := by
      rw [covDerivPhi_def, map_sub, sub_apply,
        show g x (S.φ x (g.leviCivitaConnection Y x (X x))) (S.ξ x) = 0 by
          rw [S.metric_ξ_right, S.η_φ, mul_zero],
        sub_zero, g.apply_comm x (g.leviCivitaConnection S.ξ x (X x))]; linarith
    rw [hlhs, threeDPhi_eq_zero_of_isContactPseudoMetric hc hX
          (S.contMDiff_φ_apply' hY) (S.contMDiff_φ_apply' S.contMDiff_ξ') x,
      threeDPhi_eq_zero_of_isContactPseudoMetric hc hX hY S.contMDiff_ξ' x,
      normalityTensor_ξ_right hc hY x,
      nijenhuisTwo_eq_zero_of_isContactPseudoMetric hc hY S.contMDiff_ξ' x,
      h2 (S.contMDiff_φ_apply' hY) hX x, h2 (S.contMDiff_φ_apply' S.contMDiff_ξ') hX x,
      S.φ_ξ, S.η_ξ, map_smul, smul_apply, smul_eq_mul, S.metric_φ_φ', S.metric_φ_φ',
      S.η_hOp hc] at hbk
    simp only [map_zero, zero_apply, zero_add, mul_zero, zero_mul, sub_zero, mul_one] at hbk
    linarith
  have h := hstep u (S.φ x v)
  rw [S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, S.metric_ξ_right, S.η_covDeriv_ξ,
    mul_zero, mul_zero, add_zero, S.hOp_φ_eq_neg_φ_hOp hc, S.η_φ, mul_zero, zero_mul, sub_zero,
    map_neg, neg_apply, S.metric_φ_left, S.metric_φ_left] at h
  rw [g.apply_comm x (S.φ x u) v]; linarith

/-- The structure operator `h` is `g`-self-adjoint: `g(h u, v) = g(u, h v)`. -/
theorem metric_hOp_comm (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    (x : M) (u v : TangentSpace I x) : g x (S.hOp x u) v = g x u (S.hOp x v) := by
  have hpair : ∀ a b : TangentSpace I x, g x (S.hOp x b) (S.φ x a) = g x (S.hOp x a) (S.φ x b) :=
    fun a b ↦ by
      obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ a
      obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ b
      have h2 := (S.isContactPseudoMetric_iff_twoDEta.mp hc) hX hY x
      rw [S.twoDEta_eq_covDerivEta hX hY x, S.covDerivEta_eq_apply_covDeriv_ξ X hY x,
        S.covDerivEta_eq_apply_covDeriv_ξ Y hX x, metric_covDeriv_ξ_aux hc,
        metric_covDeriv_ξ_aux hc, S.metric_φ_left x (Y x) (X x),
        g.apply_comm x (Y x) (S.φ x (X x)), S.metric_φ_right x (X x) (Y x)] at h2
      have hsub : S.eps * (g x (S.hOp x (Y x)) (S.φ x (X x)) -
          g x (S.hOp x (X x)) (S.φ x (Y x))) = 0 := by
        linear_combination h2 + 2 * g x (S.φ x (X x)) (Y x) * S.eps_mul_eps
      have hmul : S.eps * (S.eps * (g x (S.hOp x (Y x)) (S.φ x (X x)) -
          g x (S.hOp x (X x)) (S.φ x (Y x)))) = 0 := by rw [hsub, mul_zero]
      rw [← mul_assoc, S.eps_mul_eps, one_mul] at hmul; linarith
  have h := hpair u (S.φ x v)
  rw [S.hOp_φ_eq_neg_φ_hOp hc, map_neg, neg_apply, S.metric_φ_φ', S.η_hOp hc, mul_zero,
    zero_mul, sub_zero, S.φ_apply_φ, map_add, map_neg, map_smul, smul_eq_mul, S.metric_ξ_right,
    S.η_hOp hc, mul_zero, mul_zero, add_zero, g.apply_comm x (S.hOp x v) u] at h
  linarith

/-- On a contact pseudo-metric manifold, `∇_u ξ = -ε φ u - φ (h u)`. -/
theorem covDeriv_ξ_eq (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection S.ξ x u = -S.eps • S.φ x u - S.φ x (S.hOp x u) := by
  refine eq_of_apply_eq g fun v ↦ ?_
  rw [metric_covDeriv_ξ_aux hc x u v, S.metric_hOp_comm hc x v (S.φ x u),
    S.hOp_φ_eq_neg_φ_hOp hc x u, g.apply_comm x v]
  simp only [map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring

/-- The structure operator `h` is traceless: `tr(h) = 0`. -/
theorem trace_hOp (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    (x : M) : LinearMap.trace ℝ (TangentSpace I x) (S.hOp x) = 0 :=
  S.trace_eq_zero_of_anticomm_φ x (S.hOp x) (S.hOp_ξ x) (S.η_hOp hc x)
    (S.hOp_φ_eq_neg_φ_hOp hc x)

/-- The composite `h ∘ φ` is traceless: `tr(h ∘ φ) = 0`. -/
theorem trace_hOp_comp_φ (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    (x : M) : LinearMap.trace ℝ (TangentSpace I x) ((S.hOp x).comp (S.φ x)) = 0 :=
  S.trace_eq_zero_of_anticomm_φ x ((S.hOp x).comp (S.φ x)) (by simp [S.φ_ξ])
    (fun u ↦ S.η_hOp hc x (S.φ x u))
    (fun u ↦ by simp only [LinearMap.comp_apply, S.hOp_φ_eq_neg_φ_hOp hc])

/-- Fundamental contact curvature identity `R(X, ξ)ξ = φ((∇_ξ h) X) - φ² X - h² X` for smooth
`X`. -/
theorem curvatureTensor_ξ_ξ_eq (S : AlmostContactPseudoMetricStructure g)
    (hc : S.IsContactPseudoMetric) {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X))
    (x : M) :
    g.leviCivitaConnection.curvatureTensor x (X x) (S.ξ x) (S.ξ x) =
      S.φ x (S.covDerivHOp S.ξ X x) - S.φ x (S.φ x (X x)) - S.hOp x (S.hOp x (X x)) := by
  have hξξ : (fun y ↦ g.leviCivitaConnection S.ξ y (S.ξ y)) = 0 :=
    funext fun y ↦ S.covDeriv_ξ_ξ hc y
  have hXξ : (fun y ↦ g.leviCivitaConnection S.ξ y (X y)) =
      fun y ↦ (-S.eps) • S.φ y (X y) - S.φ y (S.hOp y (X y)) :=
    funext fun y ↦ by rw [S.covDeriv_ξ_eq hc y (X y)]
  have hhX := S.contMDiff_hOp_apply hX
  have h1d : MDiffAt (T% fun y ↦ (-S.eps) • S.φ y (X y)) x :=
    (mdifferentiableAt_const (c := -S.eps)).smul_section (S.mdifferentiableAt_φ_apply hX x)
  have hbr : mlieBracket I X S.ξ x =
      -S.eps • S.φ x (X x) - S.φ x (S.hOp x (X x)) - g.leviCivitaConnection X x (S.ξ x) := by
    rw [← torsion_free g (mdOf hX x) (S.mdifferentiableAt_ξ x), S.covDeriv_ξ_eq hc x (X x)]
  rw [g.leviCivitaConnection.curvatureTensor_apply x hX S.contMDiff_ξ' S.contMDiff_ξ',
    g.leviCivitaConnection.curvatureOperator_apply, hξξ, g.leviCivitaConnection.zero,
    Pi.zero_apply, zero_apply, zero_sub, hXξ,
    cov_sub g h1d (S.mdifferentiableAt_φ_apply hhX x) (S.ξ x),
    cov_const_smul g (-S.eps) (S.mdifferentiableAt_φ_apply hX x) (S.ξ x),
    cov_φ_ξ hc hX x, cov_φ_ξ hc hhX x, S.covDeriv_ξ_eq hc x (mlieBracket I X S.ξ x), hbr,
    covDerivHOp_def]
  simp only [map_sub, map_neg, map_smul, smul_sub, S.hOp_φ_eq_neg_φ_hOp hc, S.φ_apply_φ,
    S.η_hOp hc, zero_smul, add_zero, smul_smul, neg_mul, mul_neg, S.eps_mul_eps, neg_neg, one_smul]
  module

/-- Arbitrary-dimension contact Ricci identity along `ξ`:
`Ric(ξ, ξ) = (dim M - 1) - tr(h²)`. -/
theorem ricciTensor_ξ_ξ_eq (S : AlmostContactPseudoMetricStructure g)
    (hc : S.IsContactPseudoMetric) (x : M) :
    g.leviCivitaConnection.ricciTensor x (S.ξ x) (S.ξ x) =
      ((Module.finrank ℝ E : ℝ) - 1) -
        LinearMap.trace ℝ (TangentSpace I x) ((S.hOp x).comp (S.hOp x)) := by
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    ((g.leviCivitaConnection.curvatureTensor x).flip (S.ξ x)).flip (S.ξ x) +
      (S.φ x).comp (S.φ x) + (S.hOp x).comp (S.hOp x)
  have hA_eval : ∀ ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) →
      A (X x) = S.φ x (S.covDerivHOp S.ξ X x) := fun X hX ↦ by
    change g.leviCivitaConnection.curvatureTensor x (X x) (S.ξ x) (S.ξ x) +
      S.φ x (S.φ x (X x)) + S.hOp x (S.hOp x (X x)) = _
    rw [S.curvatureTensor_ξ_ξ_eq hc hX x]; abel
  have hAξ : A (S.ξ x) = 0 := by
    change g.leviCivitaConnection.curvatureTensor x (S.ξ x) (S.ξ x) (S.ξ x) +
      S.φ x (S.φ x (S.ξ x)) + S.hOp x (S.hOp x (S.ξ x)) = 0
    simp [g.leviCivitaConnection.curvatureTensor_self]
  have hAη : ∀ u, S.η x (A u) = 0 := fun u ↦ by
    obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    rw [hA_eval hX, S.η_φ]
  have hAanti : ∀ u, A (S.φ x u) = -S.φ x (A u) := fun u ↦ by
    obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    have hhX := S.contMDiff_hOp_apply hX
    have hfun : (fun y ↦ S.hOp y (S.φ y (X y))) = fun y ↦ (-1 : ℝ) • S.φ y (S.hOp y (X y)) :=
      funext fun y ↦ by rw [S.hOp_φ_eq_neg_φ_hOp hc]; simp
    rw [hA_eval (S.contMDiff_φ_apply' hX), hA_eval hX, covDerivHOp_def, hfun,
      cov_const_smul g (-1) (S.mdifferentiableAt_φ_apply hhX x) (S.ξ x),
      cov_φ_ξ hc hhX x, cov_φ_ξ hc hX x, S.hOp_φ_eq_neg_φ_hOp hc, covDerivHOp_def]
    simp only [map_sub, map_neg, neg_one_smul]; abel
  have htrA := S.trace_eq_zero_of_anticomm_φ x A hAξ hAη hAanti
  have hφ2 : (S.φ x).comp (S.φ x) = -LinearMap.id + (S.η x).smulRight (S.ξ x) := by
    ext u; simp [S.φ_apply_φ]
  have htrφ2 : LinearMap.trace ℝ (TangentSpace I x) ((S.φ x).comp (S.φ x)) =
      -(Module.finrank ℝ E : ℝ) + 1 := by
    rw [hφ2, map_add, map_neg, LinearMap.trace_id, LinearMap.trace_smulRight, S.η_ξ]; rfl
  dsimp only [A] at htrA
  rw [map_add, map_add, ← g.leviCivitaConnection.ricciTensor_apply x (S.ξ x) (S.ξ x), htrφ2] at htrA
  linarith

/-- On a `(2n + 1)`-dimensional contact pseudo-metric manifold, `Ric(ξ, ξ) = 2n - tr(h²)`. -/
theorem ricciTensor_ξ_ξ (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    g.leviCivitaConnection.ricciTensor x (S.ξ x) (S.ξ x) =
      2 * (n : ℝ) - LinearMap.trace ℝ (TangentSpace I x) ((S.hOp x).comp (S.hOp x)) := by
  rw [S.ricciTensor_ξ_ξ_eq hc x, hdim]; push_cast; ring

/-- A contact pseudo-metric manifold is `K`-contact if and only if `h = 0`. -/
theorem isKContactPseudoMetric_iff_hOp_eq_zero (S : AlmostContactPseudoMetricStructure g) :
    S.IsKContactPseudoMetric ↔ S.IsContactPseudoMetric ∧ ∀ x : M, S.hOp x = 0 := by
  have hlie : ∀ (hc : S.IsContactPseudoMetric) (x : M) (u v : TangentSpace I x),
      g.lieDerivMetric g.leviCivitaConnection S.ξ x u v = -2 * g x (S.φ x (S.hOp x u)) v := by
    intro hc x u v
    rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, S.covDeriv_ξ_eq hc x u,
      S.covDeriv_ξ_eq hc x v]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [S.metric_φ_right x u v, S.metric_φ_right x u (S.hOp x v),
      ← S.metric_hOp_comm hc x (S.φ x u) v, S.hOp_φ_eq_neg_φ_hOp hc x u, map_neg, neg_apply]
    ring
  rw [isKContactPseudoMetric_def, ContMDiffNondegenerateMetric.isKillingField_iff_apply]
  refine ⟨fun ⟨hc, hk⟩ ↦ ⟨hc, fun x ↦ LinearMap.ext fun u ↦ ?_⟩,
    fun ⟨hc, hh⟩ ↦ ⟨hc, fun x u v ↦ ?_⟩⟩
  · have hφh : S.φ x (S.hOp x u) = 0 := eq_of_apply_eq g fun v ↦ by
      have h0 := hk x u v
      rw [← ContMDiffNondegenerateMetric.lieDerivMetric_apply, hlie hc x u v] at h0
      rw [map_zero, zero_apply]; linarith
    have hsq := congrArg (S.φ x) hφh
    simpa [S.φ_apply_φ, S.η_hOp hc] using hsq
  · rw [← ContMDiffNondegenerateMetric.lieDerivMetric_apply, hlie hc x u v, hh x]; simp

/-! ### 2. `K`-Contact Pseudo-Metric Identities -/

private theorem sum_fin_two_mul {A : Type*} [AddCommMonoid A] :
    ∀ (n : ℕ) (f : Fin (2 * n) → A),
      ∑ i : Fin (2 * n), f i = ∑ k : Fin n, (f ⟨2 * k.1, by omega⟩ + f ⟨2 * k.1 + 1, by omega⟩)
  | 0, _ => by simp
  | n + 1, f => by
    let g' : Fin (2 * n + 1 + 1) → A := fun i ↦ f ⟨i.1, by omega⟩
    have heq : ∑ i : Fin (2 * (n + 1)), f i = ∑ i : Fin (2 * n + 1 + 1), g' i :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun i ↦ by simp [g']
    rw [heq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      sum_fin_two_mul n (fun i ↦ g' i.castSucc.castSucc), add_assoc]; rfl

/-- On a `K`-contact pseudo-metric manifold, `∇_u ξ = -ε φ u`. -/
theorem covDeriv_ξ_eq_of_isKContact (S : AlmostContactPseudoMetricStructure g)
    (hk : S.IsKContactPseudoMetric) (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection S.ξ x u = -S.eps • S.φ x u := by
  rw [S.covDeriv_ξ_eq hk.1 x u, (S.isKContactPseudoMetric_iff_hOp_eq_zero.mp hk).2 x]; simp

/-- On a `K`-contact pseudo-metric manifold, `(∇_X η)(Y) = g(X, φ Y)`. -/
theorem covDerivEta_eq_of_isKContact (S : AlmostContactPseudoMetricStructure g)
    (hk : S.IsKContactPseudoMetric) (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivEta X Y x = g x (X x) (S.φ x (Y x)) := by
  rw [S.covDerivEta_eq_apply_covDeriv_ξ X hY x, S.covDeriv_ξ_eq_of_isKContact hk x (X x),
    map_smul, smul_apply, smul_eq_mul, S.metric_φ_left]
  linear_combination g x (X x) (S.φ x (Y x)) * S.eps_mul_eps

/-- On a `K`-contact pseudo-metric manifold, `R(u, ξ) ξ = u - η(u) • ξ`. -/
theorem curvatureTensor_ξ_ξ_of_isKContact (S : AlmostContactPseudoMetricStructure g)
    (hk : S.IsKContactPseudoMetric) (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u (S.ξ x) (S.ξ x) = u - S.η x u • S.ξ x := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have hh := (S.isKContactPseudoMetric_iff_hOp_eq_zero.mp hk).2
  have hh0 : (fun y ↦ S.hOp y (X y)) = 0 := funext fun y ↦ by simp [hh y]
  rw [S.curvatureTensor_ξ_ξ_eq hk.1 hX x, covDerivHOp_def, hh0, g.leviCivitaConnection.zero,
    hh x]; simp [S.φ_apply_φ]; abel

/-- On any `K`-contact pseudo-metric manifold, `R(X, ξ) Y = -ε (∇_X φ) Y` (Kostant's Killing
identity applied to `ξ`). -/
theorem curvatureTensor_ξ_eq_of_isKContact (S : AlmostContactPseudoMetricStructure g)
    (hk : S.IsKContactPseudoMetric) {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    g.leviCivitaConnection.curvatureTensor x (X x) (S.ξ x) (Y x) =
      -S.eps • S.covDerivPhi X Y x := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hkill := (ContMDiffNondegenerateMetric.isKillingField_iff_apply g _ S.ξ).mp hk.2
  have hH : ∀ ⦃U V : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% U) → CMDiff ∞ (T% V) →
      g.leviCivitaConnection (fun y ↦ g.leviCivitaConnection S.ξ y (V y)) x (U x) -
        g.leviCivitaConnection S.ξ x (g.leviCivitaConnection V x (U x)) =
        -S.eps • S.covDerivPhi U V x := fun U V _ hV ↦ by
    have hfun : (fun y ↦ g.leviCivitaConnection S.ξ y (V y)) =
        fun y ↦ (-S.eps) • S.φ y (V y) := funext fun y ↦ by rw [S.covDeriv_ξ_eq_of_isKContact hk]
    rw [hfun, cov_const_smul g (-S.eps) (S.mdifferentiableAt_φ_apply hV x) (U x),
      S.covDeriv_ξ_eq_of_isKContact hk, covDerivPhi_def]; module
  have hskew : ∀ ⦃U V W : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% U) → CMDiff ∞ (T% V) → CMDiff ∞ (T% W) →
      g x (-S.eps • S.covDerivPhi U V x) (W x) +
        g x (-S.eps • S.covDerivPhi U W x) (V x) = 0 := fun U V W hU hV hW ↦ by
    have h0 : (fun y ↦ g y (g.leviCivitaConnection S.ξ y (V y)) (W y) +
        g y (V y) (g.leviCivitaConnection S.ξ y (W y))) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ hkill y (V y) (W y)
    have hξV := mdOf (g.leviCivitaConnection.contMDiff_apply hV S.contMDiff_ξ') x
    have hξW := mdOf (g.leviCivitaConnection.contMDiff_apply hW S.contMDiff_ξ') x
    have hd := congrArg (fun f ↦ mvfderiv I f x (U x)) h0
    rw [mvfderiv_fun_add (g.mdifferentiableAt_apply hξV (mdOf hW x))
        (g.mdifferentiableAt_apply (mdOf hV x) hξW), add_apply,
      hlc.isMetricCompatible.mvfderiv_eq hξV (mdOf hW x) (U x),
      hlc.isMetricCompatible.mvfderiv_eq (mdOf hV x) hξW (U x), mvfderiv_const, zero_apply] at hd
    have hk1 := hkill x (g.leviCivitaConnection V x (U x)) (W x)
    have hk2 := hkill x (V x) (g.leviCivitaConnection W x (U x))
    rw [← hH hU hV, ← hH hU hW, g.apply_comm x _ (V x), map_sub, sub_apply, map_sub]; linarith
  have hcurv : ∀ ⦃U V W : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% U) → CMDiff ∞ (T% V) → CMDiff ∞ (T% W) →
      g x (-S.eps • S.covDerivPhi U V x) (W x) - g x (-S.eps • S.covDerivPhi V U x) (W x) =
        g x (g.leviCivitaConnection.curvatureTensor x (U x) (V x) (S.ξ x)) (W x) :=
    fun U V W hU hV _ ↦ by
      rw [← hH hU hV, ← hH hV hU,
        g.leviCivitaConnection.curvatureTensor_apply x hU hV S.contMDiff_ξ',
        g.leviCivitaConnection.curvatureOperator_apply, ← torsion_free g (mdOf hU x) (mdOf hV x),
        map_sub]; simp only [map_sub, sub_apply]; ring
  refine eq_of_apply_contMDiff_eq g fun Z hZ ↦ ?_
  have hs1 := hskew hX hY hZ; have hs2 := hskew hY hZ hX; have hs3 := hskew hZ hX hY
  have hc1 := hcurv hX hY hZ; have hc2 := hcurv hY hZ hX; have hc3 := hcurv hZ hX hY
  have hbi : g x (g.leviCivitaConnection.curvatureTensor x (X x) (Y x) (S.ξ x)) (Z x) +
      g x (g.leviCivitaConnection.curvatureTensor x (Y x) (Z x) (S.ξ x)) (X x) +
      g x (g.leviCivitaConnection.curvatureTensor x (Z x) (X x) (S.ξ x)) (Y x) = 0 := by
    have hb := congrArg (fun w ↦ g x w (S.ξ x))
      (g.leviCivitaConnection.curvatureTensor_cyclic_eq_zero hlc.torsion x (X x) (Y x) (Z x))
    simp only [map_add, add_apply, map_zero, zero_apply,
      hlc.apply_curvatureTensor_eq_neg x _ _ _ (S.ξ x)] at hb
    rw [g.apply_comm x (Z x), g.apply_comm x (X x), g.apply_comm x (Y x)] at hb; linarith
  have hr : g x (g.leviCivitaConnection.curvatureTensor x (X x) (S.ξ x) (Y x)) (Z x) =
      -g x (g.leviCivitaConnection.curvatureTensor x (Y x) (Z x) (S.ξ x)) (X x) := by
    rw [hlc.apply_curvatureTensor_swap_pairs, hlc.apply_curvatureTensor_eq_neg,
      g.apply_comm x (X x)]
  linarith

/-- On a `(2n + 1)`-dimensional `K`-contact pseudo-metric manifold, `Ric(u, ξ) = 2n η(u)`. -/
theorem ricciTensor_ξ_of_isKContact (S : AlmostContactPseudoMetricStructure g)
    (hk : S.IsKContactPseudoMetric) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u (S.ξ x) = 2 * (n : ℝ) * S.η x u := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  let T : TangentSpace I x → TangentSpace I x → TangentSpace I x :=
    fun a b ↦ g.leviCivitaConnection.curvatureTensor x a (S.ξ x) b
  have hT_skew : ∀ a b c, g x (T a b) c = -g x b (T a c) :=
    fun a b c ↦ hlc.apply_curvatureTensor_eq_neg x a (S.ξ x) b c
  have hT_cyc : ∀ a b c, g x b (T a c) + g x c (T b a) + g x a (T c b) = 0 := fun a b c ↦ by
    obtain ⟨A, hA, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ a
    obtain ⟨B, hB, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ b
    obtain ⟨C, hC, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ c
    have h3 := threeDPhi_eq_zero_of_isContactPseudoMetric hk.1 hA hB hC x
    rw [S.threeDPhi_eq_covDerivPhi hA hB hC x] at h3
    dsimp only [T]
    rw [S.curvatureTensor_ξ_eq_of_isKContact hk hA hC x,
      S.curvatureTensor_ξ_eq_of_isKContact hk hB hA x,
      S.curvatureTensor_ξ_eq_of_isKContact hk hC hB x]
    simp only [map_smul, smul_eq_mul]; linear_combination -S.eps * h3
  have hT_φ : ∀ a b, T a (S.φ x b) + S.φ x (T a b) =
      (-S.eps * g x a (S.φ x b)) • S.ξ x + S.η x b • S.φ x a := fun a b ↦ by
    obtain ⟨A, hA, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ a
    obtain ⟨B, hB, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ b
    have hadd := S.covDerivPhi_φ_add A hB x
    rw [S.covDerivEta_eq_of_isKContact hk A hB x, S.covDeriv_ξ_eq_of_isKContact hk x (A x)] at hadd
    dsimp only [T]
    rw [S.curvatureTensor_ξ_eq_of_isKContact hk hA (S.contMDiff_φ_apply' hB) x,
      S.curvatureTensor_ξ_eq_of_isKContact hk hA hB x, map_smul]
    have h1 := congrArg (fun w ↦ (-S.eps) • w) hadd
    simp only [smul_add, smul_smul, neg_mul, mul_neg, neg_neg] at h1
    rwa [show S.eps * (S.η x (B x) * S.eps) = S.η x (B x) by
      linear_combination S.η x (B x) * S.eps_mul_eps, ← neg_mul] at h1
  have hRic_ker : ∀ w : TangentSpace I x,
      g.leviCivitaConnection.ricciTensor x (S.ξ x) (S.φ x w) = 0 := fun w ↦ by
    obtain ⟨b, σ, hσ, hb, hbξ, _, hφb⟩ := S.exists_pseudoOrthonormalPhiBasis hdim x
    rw [ContMDiffNondegenerateMetric.ricciTensor_eq_sum_pseudoOrthonormal g _ x b σ hσ hb]
    change ∑ i : Fin (2 * n + 1), σ i * g x (T (b i) (S.φ x w)) (b i) = 0
    rw [Fin.sum_univ_castSucc, sum_fin_two_mul n]
    have hlast : g x (T (b (Fin.last (2 * n))) (S.φ x w)) (b (Fin.last (2 * n))) = 0 := by
      have hbl : b (Fin.last (2 * n)) = S.ξ x := hbξ
      simp [T, hbl, g.leviCivitaConnection.curvatureTensor_self]
    rw [hlast, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    obtain ⟨hφ1, hφ2, hσk⟩ := hφb k
    set e := b ⟨2 * k.1, by omega⟩; set f := b ⟨2 * k.1 + 1, by omega⟩
    have hηe : S.η x e = 0 := by rw [← neg_neg e, ← hφ2, map_neg, S.η_φ, neg_zero]
    have hηf : S.η x f = 0 := by rw [← hφ1, S.η_φ]
    have hterm3 : g x e (T w f) = 0 := by
      have h1 := congrArg (fun z ↦ g x e z) (hT_φ w e)
      rw [hφ1, hηe, zero_smul, add_zero, map_add, map_smul, smul_eq_mul, S.metric_ξ_right, hηe,
        mul_zero, mul_zero, S.metric_φ_right, hφ1, g.apply_comm x f (T w e), hT_skew w e f] at h1
      linarith
    have hterm1 : g x f (T e w) = g x (T e (S.φ x w)) e := by
      have h1 := hT_φ e e
      rw [S.metric_φ_right, S.metric_φ_self, neg_zero, mul_zero, zero_smul, hφ1, hηe, zero_smul,
        add_zero] at h1
      rw [g.apply_comm x f, hT_skew e w f, g.apply_comm x w, eq_neg_of_add_eq_zero_left h1,
        map_neg, neg_apply, S.metric_φ_left, hT_skew e (S.φ x w) e, g.apply_comm x (T e e)]; ring
    have hterm2 : g x w (T f e) = g x (T f (S.φ x w)) f := by
      have h1 := hT_φ f f
      rw [S.metric_φ_right, S.metric_φ_self, neg_zero, mul_zero, zero_smul, hφ2, hηf, zero_smul,
        add_zero] at h1
      have hTf : T f e = S.φ x (T f f) := by
        dsimp only [T] at h1 ⊢; rw [map_neg] at h1; exact neg_add_eq_zero.mp h1
      rw [hTf, S.metric_φ_right, hT_skew f (S.φ x w) f]
    have hcyc := hT_cyc e f w; rw [hterm1, hterm2, hterm3] at hcyc
    change σ ⟨2 * k.1, by omega⟩ * g x (T e (S.φ x w)) e +
      σ ⟨2 * k.1 + 1, by omega⟩ * g x (T f (S.φ x w)) f = 0
    rw [hσk]; linear_combination σ ⟨2 * k.1, by omega⟩ * hcyc
  have hRic_ξξ : g.leviCivitaConnection.ricciTensor x (S.ξ x) (S.ξ x) = 2 * (n : ℝ) := by
    rw [S.ricciTensor_ξ_ξ hk.1 hdim x, (S.isKContactPseudoMetric_iff_hOp_eq_zero.mp hk).2 x]; simp
  rw [hlc.ricciTensor_comm x u (S.ξ x)]
  conv_lhs => rw [show u = S.φ x (-S.φ x u) + S.η x u • S.ξ x by rw [map_neg, S.φ_apply_φ]; abel]
  rw [map_add, map_smul, smul_eq_mul, hRic_ker (-S.φ x u), hRic_ξξ, zero_add]; ring

/-- On a `(2n + 1)`-dimensional `K`-contact pseudo-metric manifold, `Q ξ = (2n ε) • ξ`. -/
theorem ricciOp_ξ_of_isKContact (S : AlmostContactPseudoMetricStructure g)
    (hk : S.IsKContactPseudoMetric) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    g.ricciOp g.leviCivitaConnection x (S.ξ x) = (2 * (n : ℝ) * S.eps) • S.ξ x := by
  refine eq_of_apply_eq g fun v ↦ ?_
  rw [g.apply_ricciOp_apply, g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm,
    S.ricciTensor_ξ_of_isKContact hk hdim x v, map_smul, smul_apply, smul_eq_mul, S.metric_ξ_left]
  linear_combination -2 * (n : ℝ) * S.η x v * S.eps_mul_eps

/-! ### 3. Sasakian Pseudo-Metric Identities and Lemma 2.2 -/

private theorem covDeriv_ξ_of_covDerivPhi_eq {S : AlmostContactPseudoMetricStructure g}
    (hφ : ∀ ⦃X Y : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      S.covDerivPhi X Y x = g x (X x) (Y x) • S.ξ x - (S.eps * S.η x (Y x)) • X x)
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection S.ξ x u = -S.eps • S.φ x u := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have h1 := hφ hX S.contMDiff_ξ' x
  rw [covDerivPhi_def, S.fun_φ_ξ, g.leviCivitaConnection.zero, Pi.zero_apply, zero_apply,
    zero_sub, S.metric_ξ_right, S.η_ξ, mul_one] at h1
  have h2 := congrArg (fun w ↦ -S.φ x (-w)) h1
  simpa only [neg_neg, S.φ_apply_φ, S.η_covDeriv_ξ, zero_smul, add_zero, neg_sub, map_sub,
    map_smul, S.φ_ξ, smul_zero, sub_zero, neg_smul] using h2

/-- **Sasakian characterization**: an almost contact pseudo-metric structure is Sasakian if and
only if `(∇_X φ) Y = g(X, Y) ξ - ε η(Y) X` for all smooth vector fields `X, Y`. -/
theorem isSasakianPseudoMetric_iff_covDerivPhi (S : AlmostContactPseudoMetricStructure g) :
    S.IsSasakianPseudoMetric ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.covDerivPhi X Y x =
          g x (X x) (Y x) • S.ξ x - (S.eps * S.η x (Y x)) • X x := by
  refine ⟨fun ⟨hc, hn⟩ X Y hX hY x ↦ eq_of_apply_contMDiff_eq g fun Z hZ ↦ ?_, fun hφ ↦ ?_⟩
  · have hbk := S.blair_koszul_identity hX hY hZ x
    have h2 := S.isContactPseudoMetric_iff_twoDEta.mp hc
    have hφY := S.contMDiff_φ_apply' hY; have hφZ := S.contMDiff_φ_apply' hZ
    rw [threeDPhi_eq_zero_of_isContactPseudoMetric hc hX hφY hφZ x,
      threeDPhi_eq_zero_of_isContactPseudoMetric hc hX hY hZ x,
      hn hY hZ x, nijenhuisTwo_eq_zero_of_isContactPseudoMetric hc hY hZ x,
      h2 hφY hX x, h2 hφZ hX x, S.metric_φ_φ', S.metric_φ_φ'] at hbk
    simp only [map_zero, zero_apply, zero_sub, mul_zero, zero_mul, map_sub, map_smul, sub_apply,
      smul_apply, smul_eq_mul, S.metric_ξ_left] at hbk ⊢
    rw [g.apply_comm x (Y x) (X x), g.apply_comm x (Z x) (X x)] at hbk; linarith
  · have hDη : ∀ (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x},
        CMDiff ∞ (T% Y) → ∀ x : M, S.covDerivEta X Y x = g x (X x) (S.φ x (Y x)) :=
      fun X Y hY x ↦ by
        rw [S.covDerivEta_eq_apply_covDeriv_ξ X hY x, covDeriv_ξ_of_covDerivPhi_eq hφ x (X x),
          map_smul, smul_apply, smul_eq_mul, S.metric_φ_left]
        linear_combination g x (X x) (S.φ x (Y x)) * S.eps_mul_eps
    refine ⟨fun X Y hX hY x ↦ ?_, fun X Y hX hY x ↦ ?_⟩
    · rw [S.extDerivEta_eq_covDerivEta hX hY x, hDη X hY x, hDη Y hX x, fundamentalForm_def,
        S.metric_φ_right x (Y x) (X x), g.apply_comm x (S.φ x (Y x)) (X x)]; ring
    · rw [normalityTensor_def, S.nijenhuisTorsion_eq_covDerivPhi hX hY x,
        S.twoDEta_eq_covDerivEta hX hY x, hφ (S.contMDiff_φ_apply' hX) hY x,
        hφ (S.contMDiff_φ_apply' hY) hX x, hφ hY hX x, hφ hX hY x, hDη X hY x, hDη Y hX x]
      simp only [map_sub, map_smul, S.φ_ξ, smul_zero, zero_sub]
      rw [S.metric_φ_left x (X x) (Y x), S.metric_φ_left x (Y x) (X x),
        g.apply_comm x (Y x) (S.φ x (X x)), S.metric_φ_right x (X x) (Y x),
        S.metric_φ_left x (X x) (Y x)]; module

namespace IsSasakianPseudoMetric

/-- On a Sasakian pseudo-metric manifold, `(∇_X φ) Y = g(X, Y) ξ - ε η(Y) X`. -/
theorem covDerivPhi_eq {S : AlmostContactPseudoMetricStructure g} (hs : S.IsSasakianPseudoMetric)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivPhi X Y x = g x (X x) (Y x) • S.ξ x - (S.eps * S.η x (Y x)) • X x :=
  (S.isSasakianPseudoMetric_iff_covDerivPhi.mp hs) hX hY x

/-- Every Sasakian pseudo-metric manifold is `K`-contact. -/
theorem isKContactPseudoMetric {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) : S.IsKContactPseudoMetric := by
  have hDξ := covDeriv_ξ_of_covDerivPhi_eq (S.isSasakianPseudoMetric_iff_covDerivPhi.mp hs)
  refine ⟨hs.1, (ContMDiffNondegenerateMetric.isKillingField_iff_apply g _ S.ξ).mpr fun x u v ↦ ?_⟩
  rw [hDξ x u, hDξ x v]; simp only [map_smul, smul_apply, smul_eq_mul, S.metric_φ_left]; ring

/-- On a Sasakian pseudo-metric manifold, `R(u, v) ξ = η(v) • u - η(u) • v`. -/
theorem curvatureTensor_ξ {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v (S.ξ x) = S.η x v • u - S.η x u • v := by
  have hk := hs.isKContactPseudoMetric
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hξ : ∀ W : Π y : M, TangentSpace I y,
      (fun y ↦ g.leviCivitaConnection S.ξ y (W y)) = fun y ↦ (-S.eps) • S.φ y (W y) :=
    fun W ↦ funext fun y ↦ by rw [S.covDeriv_ξ_eq_of_isKContact hk]
  rw [g.leviCivitaConnection.curvatureTensor_apply x hX hY S.contMDiff_ξ',
    g.leviCivitaConnection.curvatureOperator_apply, hξ Y, hξ X,
    cov_const_smul g (-S.eps) (S.mdifferentiableAt_φ_apply hY x) (X x),
    cov_const_smul g (-S.eps) (S.mdifferentiableAt_φ_apply hX x) (Y x),
    S.covDeriv_ξ_eq_of_isKContact hk x (mlieBracket I X Y x),
    ← torsion_free g (mdOf hX x) (mdOf hY x)]
  have hsub : (-S.eps) • g.leviCivitaConnection (fun y ↦ S.φ y (Y y)) x (X x) -
      (-S.eps) • g.leviCivitaConnection (fun y ↦ S.φ y (X y)) x (Y x) -
      -S.eps • S.φ x (g.leviCivitaConnection Y x (X x) - g.leviCivitaConnection X x (Y x)) =
      (-S.eps) • (S.covDerivPhi X Y x - S.covDerivPhi Y X x) := by
    rw [covDerivPhi_def, covDerivPhi_def, map_sub]; module
  rw [hsub, hs.covDerivPhi_eq hX hY x, hs.covDerivPhi_eq hY hX x, g.apply_comm x (Y x) (X x)]
  simp only [smul_sub, smul_smul, neg_mul, ← mul_assoc, S.eps_mul_eps, one_mul]; module

private theorem covDeriv_covDeriv_φ {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) {X Y Z : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    g.leviCivitaConnection (fun y ↦ g.leviCivitaConnection (fun z ↦ S.φ z (Z z)) y (Y y))
        x (X x) =
      S.φ x (g.leviCivitaConnection (fun y ↦ g.leviCivitaConnection Z y (Y y)) x (X x)) +
        g x (X x) (g.leviCivitaConnection Z x (Y x)) • S.ξ x -
        (S.eps * S.η x (g.leviCivitaConnection Z x (Y x))) • X x +
        g x (g.leviCivitaConnection Y x (X x)) (Z x) • S.ξ x +
        g x (Y x) (g.leviCivitaConnection Z x (X x)) • S.ξ x -
        (S.eps * g x (Y x) (Z x)) • S.φ x (X x) +
        (S.eps * g x (S.φ x (X x)) (Z x)) • Y x -
        (S.eps * S.η x (g.leviCivitaConnection Z x (X x))) • Y x -
        (S.eps * S.η x (Z x)) • g.leviCivitaConnection Y x (X x) := by
  have hcov := g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)
  have hk := hs.isKContactPseudoMetric
  let W : Π y : M, TangentSpace I y := fun y ↦ g.leviCivitaConnection Z y (Y y)
  have hW : CMDiff ∞ (T% W) := g.leviCivitaConnection.contMDiff_apply hY hZ
  let fYZ : M → ℝ := fun y ↦ g y (Y y) (Z y)
  have hfYZ : ContMDiff I 𝓘(ℝ) ∞ fYZ := fun y ↦ by
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hY y) (hZ y))).2
  let fnegηZ : M → ℝ := fun y ↦ -(S.eps * S.η y (Z y))
  have hfnegηZ : ContMDiff I 𝓘(ℝ) ∞ fnegηZ := (contMDiff_const.mul (S.contMDiff_η_apply hZ)).neg
  have h1s := hfYZ.smul_section S.contMDiff_ξ'; have h2s := hfnegηZ.smul_section hY
  have hfun : (fun y ↦ g.leviCivitaConnection (fun z ↦ S.φ z (Z z)) y (Y y)) =
      (fun y ↦ S.φ y (W y)) + ((fYZ • S.ξ) + (fnegηZ • Y)) := funext fun y ↦ by
    have hc := hs.covDerivPhi_eq hY hZ y; rw [covDerivPhi_def, sub_eq_iff_eq_add] at hc
    simp only [Pi.add_apply, Pi.smul_apply', fYZ, fnegηZ, W, neg_smul]; rw [hc]; abel
  have hderiv_negηZ : mvfderiv I fnegηZ x (X x) =
      -(S.eps * (S.covDerivEta X Z x + S.η x (g.leviCivitaConnection Z x (X x)))) := by
    have hneg : fnegηZ = (-S.eps) • fun y ↦ S.η y (Z y) := funext fun y ↦ by
      simp only [fnegηZ, Pi.smul_apply, smul_eq_mul]; ring
    rw [hneg, TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul, covDerivEta_def]; ring
  rw [hfun, hcov.add (mdOf (S.contMDiff_φ_apply' hW) x) (mdOf (h1s.add_section h2s) x)
      (Set.mem_univ x), add_apply, hcov.add (mdOf h1s x) (mdOf h2s x) (Set.mem_univ x), add_apply,
    hcov.leibniz (S.mdifferentiableAt_ξ x) (hfYZ.contMDiffAt.mdifferentiableAt (by simp))
      (Set.mem_univ x),
    hcov.leibniz (mdOf hY x) (hfnegηZ.contMDiffAt.mdifferentiableAt (by simp)) (Set.mem_univ x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, fYZ, fnegηZ]
  rw [show g.leviCivitaConnection (fun y ↦ S.φ y (W y)) x (X x) =
        S.covDerivPhi X W x + S.φ x (g.leviCivitaConnection W x (X x)) by
        rw [covDerivPhi_def]; abel,
    hs.covDerivPhi_eq hX hW x, S.covDeriv_ξ_eq_of_isKContact hk x (X x),
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
      (mdOf hY x) (mdOf hZ x) (X x),
    hderiv_negηZ, S.covDerivEta_eq_of_isKContact hk X hZ x, S.metric_φ_right]
  dsimp only [W]; module

/-- **Sasakian `φ`-commutation curvature identity** (arbitrary dimension):
`R(u, v) (φ w) = φ (R(u, v) w) - ε g(v, w) φ u + ε g(φ u, w) v + ε g(u, w) φ v - ε g(φ v, w) u`. -/
theorem curvatureTensor_φ {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) (x : M) (u v w : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v (S.φ x w) =
      S.φ x (g.leviCivitaConnection.curvatureTensor x u v w) -
        (S.eps * g x v w) • S.φ x u + (S.eps * g x (S.φ x u) w) • v +
        (S.eps * g x u w) • S.φ x v - (S.eps * g x (S.φ x v) w) • u := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hbr_φ : g.leviCivitaConnection (fun y ↦ S.φ y (Z y)) x (mlieBracket I X Y x) =
      S.φ x (g.leviCivitaConnection Z x (mlieBracket I X Y x)) +
        g x (mlieBracket I X Y x) (Z x) • S.ξ x -
        (S.eps * S.η x (Z x)) • mlieBracket I X Y x := by
    have hc := hs.covDerivPhi_eq (contMDiff_mlieBracket hX hY) hZ x
    rw [covDerivPhi_def, sub_eq_iff_eq_add] at hc; rw [hc]; abel
  rw [g.leviCivitaConnection.curvatureTensor_apply x hX hY (S.contMDiff_φ_apply' hZ),
    g.leviCivitaConnection.curvatureTensor_apply x hX hY hZ,
    g.leviCivitaConnection.curvatureOperator_apply,
    g.leviCivitaConnection.curvatureOperator_apply,
    hs.covDeriv_covDeriv_φ hX hY hZ x, hs.covDeriv_covDeriv_φ hY hX hZ x, hbr_φ,
    ← torsion_free g (mdOf hX x) (mdOf hY x)]
  simp only [map_sub, sub_apply]; module

/-- **Sasakian Ricci curvature along `ξ`** (arbitrary dimension):
`Ric(u, ξ) = (dim M - 1) η(u)`. -/
theorem ricciTensor_ξ {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u (S.ξ x) =
      ((Module.finrank ℝ E : ℝ) - 1) * S.η x u := by
  have hmap : (((g.leviCivitaConnection.curvatureTensor x).flip u).flip (S.ξ x)) =
      S.η x u • LinearMap.id - (S.η x).smulRight u := by
    ext w; change g.leviCivitaConnection.curvatureTensor x w u (S.ξ x) = _
    rw [hs.curvatureTensor_ξ x w u]; simp
  rw [g.leviCivitaConnection.ricciTensor_apply, hmap, map_sub, map_smul, LinearMap.trace_id,
    LinearMap.trace_smulRight, smul_eq_mul]
  change S.η x u * (Module.finrank ℝ E : ℝ) - S.η x u = _; ring

/-- **Sasakian Ricci `φ`-invariance identity** (arbitrary dimension):
`Ric(φ u, φ v) = Ric(u, v) - (dim M - 1) η(u) η(v)`. -/
theorem ricciTensor_φ_φ {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x (S.φ x u) (S.φ x v) =
      g.leviCivitaConnection.ricciTensor x u v -
        ((Module.finrank ℝ E : ℝ) - 1) * S.η x u * S.η x v := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hRφ : ∀ a b c d, S.η x c = 0 → S.η x d = 0 →
      g x (g.leviCivitaConnection.curvatureTensor x a b (S.φ x c)) (S.φ x d) -
        g x (g.leviCivitaConnection.curvatureTensor x a b c) d =
      S.eps * (g x (S.φ x b) c * g x (S.φ x a) d + g x a c * g x b d -
        g x (S.φ x a) c * g x (S.φ x b) d - g x b c * g x a d) := fun a b c d hc _ ↦ by
    have h1 := congrArg (fun z ↦ g x z d) (hs.curvatureTensor_φ x a b (S.φ x c))
    rw [S.φ_apply_φ, hc, zero_smul, add_zero, map_neg, map_neg, neg_apply] at h1
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
      S.metric_φ_φ', hc, mul_zero, sub_zero, S.metric_φ_right x b c, S.metric_φ_right x a c,
      S.metric_φ_left x (g.leviCivitaConnection.curvatureTensor x a b (S.φ x c)) d] at h1
    linarith
  have hR4 : ∀ a b c d, S.η x a = 0 → S.η x b = 0 → S.η x c = 0 → S.η x d = 0 →
      g x (g.leviCivitaConnection.curvatureTensor x (S.φ x a) (S.φ x b) (S.φ x c)) (S.φ x d) =
        g x (g.leviCivitaConnection.curvatureTensor x a b c) d := fun a b c d ha hb hc hd ↦ by
    have h1 := hRφ (S.φ x a) (S.φ x b) c d hc hd; have h2 := hRφ c d a b ha hb
    rw [hlc.apply_curvatureTensor_swap_pairs x (S.φ x a) (S.φ x b) c d] at h1
    rw [hlc.apply_curvatureTensor_swap_pairs x c d a b] at h2
    simp only [S.φ_apply_φ, ha, hb, zero_smul, add_zero, map_neg, neg_apply] at h1
    rw [S.metric_φ_left x d a, S.metric_φ_left x c b, S.metric_φ_left x c a,
      S.metric_φ_left x d b, g.apply_comm x c a, g.apply_comm x d b, g.apply_comm x d a,
      g.apply_comm x c b, g.apply_comm x d (S.φ x a), g.apply_comm x c (S.φ x b),
      g.apply_comm x c (S.φ x a), g.apply_comm x d (S.φ x b)] at h2
    linear_combination h1 + h2
  let J : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x :=
    { toFun := fun w ↦ S.φ x w + S.η x w • S.ξ x, invFun := fun w ↦ -S.φ x w + S.η x w • S.ξ x
      map_add' := fun _ _ ↦ by simp only [map_add, add_smul]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add, smul_smul]
      left_inv := fun _ ↦ by simp [S.φ_apply_φ]
      right_inv := fun _ ↦ by simp [S.φ_apply_φ] }
  have hJ_iso : ∀ a b, g x (J a) (J b) = g x a b := fun a b ↦ by
    simp only [J, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      add_apply, smul_apply, smul_eq_mul, S.metric_φ_φ', S.metric_ξ_right, S.metric_ξ_left,
      S.η_φ, S.η_ξ]; ring
  have hRic_ker : ∀ a b, S.η x a = 0 → S.η x b = 0 →
      g.leviCivitaConnection.ricciTensor x (S.φ x a) (S.φ x b) =
        g.leviCivitaConnection.ricciTensor x a b := fun a b ha hb ↦ by
    have hRξ0 : ∀ p q r, S.η x p = 0 → S.η x q = 0 →
        g x (g.leviCivitaConnection.curvatureTensor x p q r) (S.ξ x) = 0 := fun p q r hp hq ↦ by
      rw [hlc.apply_curvatureTensor_eq_neg, hs.curvatureTensor_ξ, hp, hq]; simp
    have hRξξ : ∀ p q, S.η x p = 0 → S.η x q = 0 →
        g x (g.leviCivitaConnection.curvatureTensor x (S.ξ x) p q) (S.ξ x) = g x p q :=
      fun p q hp _ ↦ by
        rw [hlc.apply_curvatureTensor_eq_neg, hs.curvatureTensor_ξ, hp, S.η_ξ]; simp [g.apply_comm]
    rw [ContMDiffNondegenerateMetric.ricciTensor_eq_metricTrace g _ x (S.φ x a) (S.φ x b),
      ContMDiffNondegenerateMetric.ricciTensor_eq_metricTrace g _ x a b,
      LinearMap.BilinForm.metricTrace_isometry (g.nondegenerate x) (g.nondegenerate x) _ J hJ_iso]
    congr 1; ext p q
    change g x (g.leviCivitaConnection.curvatureTensor x (J p) (S.φ x a) (S.φ x b)) (J q) =
      g x (g.leviCivitaConnection.curvatureTensor x p a b) q
    let p₀ := p - S.η x p • S.ξ x; let q₀ := q - S.η x q • S.ξ x
    have hp₀ : S.η x p₀ = 0 := by simp [p₀]
    have hq₀ : S.η x q₀ = 0 := by simp [q₀]
    have hL1 : g x (g.leviCivitaConnection.curvatureTensor x (S.ξ x) (S.φ x a) (S.φ x b))
        (S.φ x q₀) = 0 := by
      rw [hlc.apply_curvatureTensor_swap_pairs, hs.curvatureTensor_ξ, S.η_φ, S.η_φ]; simp
    have hL2 : g x (g.leviCivitaConnection.curvatureTensor x (S.ξ x) a b) q₀ = 0 := by
      rw [hlc.apply_curvatureTensor_swap_pairs, hs.curvatureTensor_ξ, hb, hq₀]; simp
    rw [show J p = S.φ x p₀ + S.η x p • S.ξ x by simp [J, p₀, S.φ_ξ],
      show J q = S.φ x q₀ + S.η x q • S.ξ x by simp [J, q₀, S.φ_ξ]]
    conv_rhs => rw [show p = p₀ + S.η x p • S.ξ x by simp [p₀],
      show q = q₀ + S.η x q • S.ξ x by simp [q₀]]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, add_apply,
      smul_apply, smul_eq_mul, hR4 p₀ a b q₀ hp₀ ha hb hq₀, hRξξ a b ha hb,
      hRξξ (S.φ x a) (S.φ x b) (S.η_φ x a) (S.η_φ x b), S.metric_φ_φ', ha, mul_zero,
      hRξ0 p₀ a b hp₀ ha, hRξ0 (S.φ x p₀) (S.φ x a) (S.φ x b) (S.η_φ x p₀) (S.η_φ x a),
      hL1, hL2]; ring
  let u₀ := u - S.η x u • S.ξ x; let v₀ := v - S.η x v • S.ξ x
  have hu₀ : S.η x u₀ = 0 := by simp [u₀]
  have hv₀ : S.η x v₀ = 0 := by simp [v₀]
  rw [show S.φ x u = S.φ x u₀ by simp [u₀, S.φ_ξ], show S.φ x v = S.φ x v₀ by simp [v₀, S.φ_ξ],
    hRic_ker u₀ v₀ hu₀ hv₀]
  conv_rhs => rw [show u = u₀ + S.η x u • S.ξ x by simp [u₀],
    show v = v₀ + S.η x v • S.ξ x by simp [v₀]]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hs.ricciTensor_ξ x u₀, hs.ricciTensor_ξ x (S.ξ x), hlc.ricciTensor_comm x (S.ξ x) v₀,
    hs.ricciTensor_ξ x v₀, hu₀, hv₀, S.η_ξ]; ring

/-- **Sasakian Ricci `φ`-invariance in dimension `2n + 1`**:
`Ric(φ u, φ v) = Ric(u, v) - 2n η(u) η(v)`. -/
theorem ricciTensor_φ_φ_of_finrank {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x (S.φ x u) (S.φ x v) =
      g.leviCivitaConnection.ricciTensor x u v - 2 * (n : ℝ) * S.η x u * S.η x v := by
  rw [hs.ricciTensor_φ_φ x u v, hdim]; push_cast; ring

/-- On a Sasakian pseudo-metric manifold, the Ricci operator `Q` commutes with `φ`:
`Q (φ u) = φ (Q u)`. -/
theorem ricciOp_comp_φ {S : AlmostContactPseudoMetricStructure g}
    (hs : S.IsSasakianPseudoMetric) (x : M) (u : TangentSpace I x) :
    g.ricciOp g.leviCivitaConnection x (S.φ x u) =
      S.φ x (g.ricciOp g.leviCivitaConnection x u) := by
  refine eq_of_apply_eq g fun v ↦ ?_
  have hv : v = -S.φ x (S.φ x v) + S.η x v • S.ξ x := by rw [S.φ_apply_φ]; abel
  rw [g.apply_ricciOp_apply, S.metric_φ_left, g.apply_ricciOp_apply]
  conv_lhs => rw [hv]
  rw [map_add, map_neg, map_smul, smul_eq_mul, hs.ricciTensor_φ_φ x u (S.φ x v),
    hs.ricciTensor_ξ x (S.φ x u), S.η_φ, S.η_φ]; ring

end IsSasakianPseudoMetric

end HausdorffIdentities

end AlmostContactPseudoMetricStructure

end

end Papers.arxiv_2103_05052

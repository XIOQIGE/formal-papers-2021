module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipen Ganguly, Nirabhra Basu, Arindam
   Bhattacharyya, "Characteristics of almost conformal Ricci solitons on Sasakian manifold",
   arXiv:2104.04801 (v1), https://arxiv.org/abs/2104.04801. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04801.Basic

import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Curvature Identities, Rigidity, and Concurrent Vector Fields

Section 3 curvature identities, Einstein rigidity, and concurrent vector field characterizations
for almost conformal Ricci solitons on Sasakian manifolds (`arXiv:2104.04801`), under standard
Lean axioms:

- Covariant derivative of the Ricci operator (`covDerivRicciOperator`,
  `inner_covDerivRicciOperator`, `covDerivRicciOperator_eq_covDeriv`).
- Repaired Lemma 3.1 (`curvatureTensor_mgradient_eq`, `curvatureTensor_mgradient_eq_of_sasakian`,
  `curvatureTensor_mgradient_eq_of_const_pressure`), retaining the pressure-gradient term
  `- (1 / 2) ((X p) Y - (Y p) X)`.
- Repaired Theorem 3.2 (`mfderiv_lam_add_potential_sub_half_pressure_eq_zero`,
  `lam_add_potential_sub_half_pressure_const`, `ricciTensor_eq_finrank_sub_one_inner_of_sasakian`,
  `ricciTensor_eq_two_mul_finrank_inner_of_sasakian`): constancy of `λ + f - p / 2` in dimension
  `2n + 1` (`1 ≤ n`) and Einstein rigidity `Ric = 2n g`.
- Repaired Corollary 3.1 (`const_potential_of_const_lam_sub_half_pressure`,
  `const_potential_of_const_lam_const_pressure`).
- Theorem 3.3 (`IsConcurrentVectorField.lieDerivMetric_eq`,
  `IsConcurrentVectorField.contMDiff_half_norm_sq`,
  `hessian_half_norm_sq_of_isConcurrentVectorField`,
  `ricciTensor_eq_of_concurrent_isAlmostConformalRicciSoliton`,
  `isEinstein_of_concurrent_isAlmostConformalRicciSoliton`,
  `isAlmostConformalGradientRicciSoliton_of_concurrent`,
  `lam_eq_and_solitonRegime_of_concurrent_sasakian`, `no_concurrentVectorField_sasakian`).

## Source correspondence
- `main.tex` (`arXiv:2104.04801`):
  Section 3 (Lemma 3.1, Theorem 3.2, Corollary 3.1, Definition 3.1, Theorem 3.3).

## Formalization notes
- See `Papers/arxiv-2104.04801/README.md` (`## Formalization Notes`) for Lemma 3.1,
  Theorem 3.2, Corollary 3.1, and Theorem 3.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_04801

open Bundle CovariantDerivative Metric Riemannian.Tensor TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

section CovDerivRicciOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Unfolding lemma for `covDerivRicciOperator`. -/
theorem covDerivRicciOperator_def (x : M) (u v : TangentSpace I x) :
    covDerivRicciOperator I x u v =
      rieszDual (I := I) x (((leviCivitaConnection I M).derivRicciTensor x v).flip u) :=
  RiemannianGeometry.covDerivRicciOperator_def x u v

/-- Metric duality for the covariant derivative of the Ricci operator:
`⟪(∇_u Q) v, w⟫ = (∇_u Ric)(v, w)`. -/
theorem inner_covDerivRicciOperator (x : M) (u v w : TangentSpace I x) :
    inner ℝ (covDerivRicciOperator I x u v) w =
      (leviCivitaConnection I M).derivRicciTensor x v w u :=
  RiemannianGeometry.inner_covDerivRicciOperator x u v w

/-- Covariant-derivative formula for the Ricci operator along a section differentiable at `x`:
`(∇_u Q)(V x) = ∇_u (Q V) - Q(∇_u V)`. -/
theorem covDerivRicciOperator_eq_covDeriv
    {V : Π y : M, TangentSpace I y} {x : M} (hV : MDiffAt (T% V) x)
    (u : TangentSpace I x) :
    covDerivRicciOperator I x u (V x) =
      leviCivitaConnection I M (fun y ↦ ricciOperator I y (V y)) x u -
        ricciOperator I x (leviCivitaConnection I M V x u) :=
  RiemannianGeometry.covDerivRicciOperator_eq_covDeriv hV u

end CovDerivRicciOperator

section Lemma3_1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Curvature identity for the gradient of an almost conformal gradient Ricci soliton `(f, λ, p)`
with smooth pressure `p` on a Riemannian manifold:
`R(u, v) (grad f) = (u (λ - p / 2)) v - (v (λ - p / 2)) u - (∇_u Q) v + (∇_v Q) u`. -/
theorem curvatureTensor_mgradient_eq
    {f lam p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (hsol : IsAlmostConformalGradientRicciSoliton I f lam p)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (mgradient I f x) =
      mvfderiv I (fun z ↦ lam z - p z / 2) x u • v -
        mvfderiv I (fun z ↦ lam z - p z / 2) x v • u -
        covDerivRicciOperator I x u v + covDerivRicciOperator I x v u :=
  RiemannianGeometry.curvatureTensor_mgradient_eq hp hsol x u v

/-- Gradient curvature identity on a Sasakian manifold without an explicit pressure-smoothness
hypothesis (`ContMDiff I 𝓘(ℝ) ∞ p` follows automatically from `hS` and `hsol`). -/
theorem curvatureTensor_mgradient_eq_of_sasakian
    {S : AlmostContactMetricStructure I M} (hS : S.IsSasakian)
    {f lam p : M → ℝ} (hsol : IsAlmostConformalGradientRicciSoliton I f lam p)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (mgradient I f x) =
      mvfderiv I (fun z ↦ lam z - p z / 2) x u • v -
        mvfderiv I (fun z ↦ lam z - p z / 2) x v • u -
        covDerivRicciOperator I x u v + covDerivRicciOperator I x v u :=
  curvatureTensor_mgradient_eq (hsol.contMDiff_pressure_of_sasakian hS) hsol x u v

/-- Gradient curvature identity for constant conformal pressure `p = p₀`:
`R(u, v) (grad f) = (u λ) v - (v λ) u - (∇_u Q) v + (∇_v Q) u`. -/
theorem curvatureTensor_mgradient_eq_of_const_pressure
    {f lam : M → ℝ} (p₀ : ℝ)
    (hsol : IsAlmostConformalGradientRicciSoliton I f lam (fun _ ↦ p₀))
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (mgradient I f x) =
      mvfderiv I lam x u • v - mvfderiv I lam x v • u -
        covDerivRicciOperator I x u v + covDerivRicciOperator I x v u :=
  RiemannianGeometry.curvatureTensor_mgradient_eq_of_const_pressure p₀ hsol x u v

end Lemma3_1

section Theorem3_2AndCorollary3_1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem derivRicciTensor_ξ_right_of_sasakian
    {S : AlmostContactMetricStructure I M} (hS : S.IsSasakian)
    (x : M) (w z : TangentSpace I x) :
    (leviCivitaConnection I M).derivRicciTensor x w (S.ξ x) z =
      (leviCivitaConnection I M).ricciTensor x w (S.φ x z) -
        ((Module.finrank ℝ E : ℝ) - 1) * inner ℝ w (S.φ x z) := by
  let cov := leviCivitaConnection I M
  let c : ℝ := (Module.finrank ℝ E : ℝ) - 1
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  obtain ⟨W, hW, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hWd : MDiffAt (T% W) x := hW.mdifferentiableAt (by simp)
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hfun : (fun y ↦ cov.ricciTensor y (W y) (S.ξ y)) =
      c • fun y ↦ inner ℝ (W y) (S.ξ y) := by
    funext y
    change cov.ricciTensor y (W y) (S.ξ y) = c * inner ℝ (W y) (S.ξ y)
    rw [hS.ricciTensor_ξ y (W y), S.inner_ξ_right y (W y)]
  have hinner_cont : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (W y) (S.ξ y)) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
      (b := id) hW S.contMDiff_ξ
  have hinner_md : MDiffAt (fun y ↦ inner ℝ (W y) (S.ξ y)) x :=
    hinner_cont.mdifferentiableAt (by simp)
  have hm := hmc.mvfderiv_inner_eq (FiberBundle.extend E z) hWd hξd
  simp only [FiberBundle.extend_apply_self] at hm
  have hd : mvfderiv I (fun y ↦ cov.ricciTensor y (W y) (S.ξ y)) x z =
      c * (inner ℝ (cov W x z) (S.ξ x) + inner ℝ (W x) (cov S.ξ x z)) := by
    rw [hfun, mvfderiv_const_smul_field, smul_apply, smul_eq_mul, hm]
  have hderiv := cov.derivRicciTensor_apply hWd hξd z
  rw [hWx] at hderiv
  rw [hderiv, hd, hWx, hS.ricciTensor_ξ x (cov W x z), S.inner_ξ_right, hS.covDeriv_ξ x z,
    map_neg, inner_neg_right]
  ring

private theorem derivRicciTensor_ξ_ξ_of_sasakian
    {S : AlmostContactMetricStructure I M} (hS : S.IsSasakian)
    (x : M) (z : TangentSpace I x) :
    (leviCivitaConnection I M).derivRicciTensor x (S.ξ x) (S.ξ x) z = 0 := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  rw [derivRicciTensor_ξ_right_of_sasakian hS x (S.ξ x) z,
    hmc.ricciTensor_comm cov ht x (S.ξ x) (S.φ x z),
    hS.ricciTensor_ξ x (S.φ x z), S.η_φ, S.inner_ξ_left, S.η_φ]
  ring

private theorem derivRicciTensor_ξ_dir_ξ_of_sasakian
    {S : AlmostContactMetricStructure I M} (hS : S.IsSasakian)
    (x : M) (w : TangentSpace I x) :
    (leviCivitaConnection I M).derivRicciTensor x w (S.ξ x) (S.ξ x) = 0 := by
  rw [derivRicciTensor_ξ_right_of_sasakian hS x w (S.ξ x), S.φ_ξ, map_zero, inner_zero_right,
    mul_zero, sub_zero]

/-- Vanishing differential of `λ + f - p / 2`: on a `(2n + 1)`-dimensional Sasakian manifold
with `1 ≤ n` admitting an almost conformal gradient Ricci soliton `(f, λ, p)`,
`d(λ + f - p / 2) = 0` everywhere. -/
theorem mfderiv_lam_add_potential_sub_half_pressure_eq_zero
    {S : AlmostContactMetricStructure I M} {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hS : S.IsSasakian)
    {f lam p : M → ℝ} (hsol : IsAlmostConformalGradientRicciSoliton I f lam p) (x : M) :
    mfderiv I 𝓘(ℝ) (fun z ↦ lam z + f z - p z / 2) x = 0 := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hp := hsol.contMDiff_pressure_of_sasakian hS
  have hg : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ lam z + f z - p z / 2) :=
    (hsol.contMDiff_lam.add hsol.contMDiff).sub (hp.div_const 2)
  refine mfderiv_eq_zero_of_mvfderiv_eq_zero_on_contactDistribution hn hdim hS.1 hg ?_ x
  intro y u hu
  have hηu : S.η y u = 0 := (mem_contactDistribution_iff S y u).mp hu
  have hR := congrArg (fun w ↦ inner ℝ w (S.ξ y))
    (curvatureTensor_mgradient_eq_of_sasakian hS hsol y u (S.ξ y))
  have hlhs : inner ℝ (cov.curvatureTensor y u (S.ξ y) (mgradient I f y)) (S.ξ y) =
      -mvfderiv I f y u := by
    rw [hmc.inner_curvatureTensor_eq_neg y u (S.ξ y) (mgradient I f y) (S.ξ y),
      hS.curvatureTensor_ξ y u (S.ξ y), S.η_ξ, hηu, one_smul, zero_smul, sub_zero,
      inner_mgradient]
  have hrhs : inner ℝ (mvfderiv I (fun z ↦ lam z - p z / 2) y u • S.ξ y -
        mvfderiv I (fun z ↦ lam z - p z / 2) y (S.ξ y) • u -
        covDerivRicciOperator I y u (S.ξ y) + covDerivRicciOperator I y (S.ξ y) u) (S.ξ y) =
      mvfderiv I (fun z ↦ lam z - p z / 2) y u := by
    simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    rw [S.inner_ξ_ξ, S.inner_ξ_right, hηu, inner_covDerivRicciOperator,
      inner_covDerivRicciOperator, derivRicciTensor_ξ_ξ_of_sasakian hS y u,
      derivRicciTensor_ξ_dir_ξ_of_sasakian hS y u]
    ring
  have hsum_d : mvfderiv I (fun z ↦ lam z - p z / 2) y u + mvfderiv I f y u = 0 := by
    linarith [hlhs, hrhs, hR]
  have hfun : (fun z ↦ lam z + f z - p z / 2) = (fun z ↦ lam z - p z / 2) + f := by
    funext z; simp only [Pi.add_apply]; ring
  have hmd1 : MDiffAt (fun z ↦ lam z - p z / 2) y :=
    (hsol.contMDiff_lam.sub (hp.div_const 2)).mdifferentiableAt (by simp)
  have hmd2 : MDiffAt f y := hsol.contMDiff.mdifferentiableAt (by simp)
  rw [hfun, mvfderiv_add hmd1 hmd2, add_apply, hsum_d]

/-- Constancy of `λ + f - p / 2`: on a preconnected `(2n + 1)`-dimensional Sasakian manifold
with `1 ≤ n` admitting an almost conformal gradient Ricci soliton `(f, λ, p)`, the combination
`λ + f - p / 2` is constant. -/
theorem lam_add_potential_sub_half_pressure_const
    [PreconnectedSpace M] {S : AlmostContactMetricStructure I M} {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hS : S.IsSasakian)
    {f lam p : M → ℝ} (hsol : IsAlmostConformalGradientRicciSoliton I f lam p) (x y : M) :
    lam x + f x - p x / 2 = lam y + f y - p y / 2 := by
  have hp := hsol.contMDiff_pressure_of_sasakian hS
  have hg : ContMDiff I 𝓘(ℝ) ∞ (fun z ↦ lam z + f z - p z / 2) :=
    (hsol.contMDiff_lam.add hsol.contMDiff).sub (hp.div_const 2)
  exact (hg.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero
    (mfderiv_lam_add_potential_sub_half_pressure_eq_zero hn hdim hS hsol) x y

/-- Constancy of `λ + f` for constant conformal pressure `p₀`: on a preconnected
`(2n + 1)`-dimensional Sasakian manifold with `1 ≤ n` admitting an almost conformal gradient Ricci
soliton `(f, λ, p₀)`, the sum `λ + f` is constant. -/
theorem lam_add_potential_const_of_const_pressure
    [PreconnectedSpace M] {S : AlmostContactMetricStructure I M} {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hS : S.IsSasakian)
    {f lam : M → ℝ} (p₀ : ℝ)
    (hsol : IsAlmostConformalGradientRicciSoliton I f lam (fun _ ↦ p₀)) (x y : M) :
    lam x + f x = lam y + f y := by
  have h := lam_add_potential_sub_half_pressure_const hn hdim hS hsol x y
  linarith

/-- **Einstein rigidity on Sasakian almost conformal gradient Ricci solitons** (arbitrary
dimension): `Ric(u, v) = (dim M - 1) ⟪u, v⟫`. -/
theorem ricciTensor_eq_finrank_sub_one_inner_of_sasakian
    {S : AlmostContactMetricStructure I M} (hS : S.IsSasakian)
    {f lam p : M → ℝ} (hsol : IsAlmostConformalGradientRicciSoliton I f lam p)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      ((Module.finrank ℝ E : ℝ) - 1) * inner ℝ u v := by
  let cov := leviCivitaConnection I M
  let c : ℝ := (Module.finrank ℝ E : ℝ) - 1
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hD_diag : ∀ w : TangentSpace I x, S.η x w = 0 →
      (leviCivitaConnection I M).ricciTensor x w w = c * inner ℝ w w := by
    intro w hw
    let a : TangentSpace I x := -S.φ x w
    have hηa : S.η x a = 0 := by simp [a]
    have hφa : S.φ x a = w := by simp [a, S.φ_apply_φ, hw]
    have hR := congrArg (fun z ↦ inner ℝ z (S.ξ x))
      (curvatureTensor_mgradient_eq_of_sasakian hS hsol x a w)
    have hlhs : inner ℝ (cov.curvatureTensor x a w (mgradient I f x)) (S.ξ x) = 0 := by
      rw [hmc.inner_curvatureTensor_eq_neg x a w (mgradient I f x) (S.ξ x),
        hS.curvatureTensor_ξ x a w, hw, hηa]
      simp
    have hrhs : inner ℝ (mvfderiv I (fun z ↦ lam z - p z / 2) x a • w -
          mvfderiv I (fun z ↦ lam z - p z / 2) x w • a -
          covDerivRicciOperator I x a w + covDerivRicciOperator I x w a) (S.ξ x) =
        -(cov.derivRicciTensor x w (S.ξ x) a - cov.derivRicciTensor x a (S.ξ x) w) := by
      simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      rw [S.inner_ξ_right, S.inner_ξ_right, hw, hηa, inner_covDerivRicciOperator,
        inner_covDerivRicciOperator]
      ring
    have hskew : cov.ricciTensor x a (S.φ x w) = -cov.ricciTensor x w w := by
      have hφ2 := hS.ricciTensor_φ_φ x w w
      simp only [hw, mul_zero, sub_zero] at hφ2
      rw [show a = -S.φ x w from rfl, map_neg, LinearMap.neg_apply, hφ2]
    have hinn : inner ℝ a (S.φ x w) = -inner ℝ w w := by
      rw [show a = -S.φ x w from rfl, inner_neg_left, S.inner_φ_left, S.φ_apply_φ, hw, zero_smul,
        add_zero, inner_neg_right, neg_neg]
    rw [hlhs, hrhs, derivRicciTensor_ξ_right_of_sasakian hS x w a,
      derivRicciTensor_ξ_right_of_sasakian hS x a w, hφa, hskew, hinn] at hR
    dsimp only [cov] at hR ⊢
    linarith
  have hD : ∀ a b : TangentSpace I x, S.η x a = 0 → S.η x b = 0 →
      (leviCivitaConnection I M).ricciTensor x a b = c * inner ℝ a b := by
    intro a b ha hb
    have h1 := hD_diag (a + b) (by simp [ha, hb])
    have h2 := hD_diag a ha
    have h3 := hD_diag b hb
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right] at h1
    have hsym : (leviCivitaConnection I M).ricciTensor x b a =
        (leviCivitaConnection I M).ricciTensor x a b :=
      hmc.ricciTensor_comm cov ht x b a
    have hinn : inner ℝ b a = inner ℝ a b := real_inner_comm a b
    rw [hsym, hinn] at h1
    linarith
  let uD : TangentSpace I x := u - S.η x u • S.ξ x
  let vD : TangentSpace I x := v - S.η x v • S.ξ x
  have huD : S.η x uD = 0 := by simp [uD]
  have hvD : S.η x vD = 0 := by simp [vD]
  have hRic_uD : (leviCivitaConnection I M).ricciTensor x uD (S.ξ x) = 0 := by
    rw [hS.ricciTensor_ξ x uD, huD, mul_zero]
  have hRic_vD : (leviCivitaConnection I M).ricciTensor x (S.ξ x) vD = 0 := by
    rw [hmc.ricciTensor_comm cov ht x (S.ξ x) vD, hS.ricciTensor_ξ x vD, hvD, mul_zero]
  have hRic_ξξ : (leviCivitaConnection I M).ricciTensor x (S.ξ x) (S.ξ x) = c := by
    rw [hS.ricciTensor_ξ x (S.ξ x), S.η_ξ, mul_one]
  have hu : u = uD + S.η x u • S.ξ x := by simp [uD]
  have hv : v = vD + S.η x v • S.ξ x := by simp [vD]
  conv_lhs => rw [hu, hv]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hRic_uD, hRic_vD, hRic_ξξ, hD uD vD huD hvD]
  have hinn_uv : inner ℝ uD vD = inner ℝ u v - S.η x u * S.η x v := by
    simp only [uD, vD, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, S.inner_ξ_right, S.inner_ξ_left, map_sub, map_smul, smul_eq_mul,
      S.η_ξ]
    ring
  rw [hinn_uv]
  ring

/-- **Einstein rigidity in dimension `2n + 1`**: any `(2n + 1)`-dimensional Sasakian manifold
admitting an almost conformal gradient Ricci soliton is Einstein with `Ric = 2n g`. -/
theorem ricciTensor_eq_two_mul_finrank_inner_of_sasakian
    {S : AlmostContactMetricStructure I M} {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hS : S.IsSasakian)
    {f lam p : M → ℝ} (hsol : IsAlmostConformalGradientRicciSoliton I f lam p)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v = (2 * n : ℝ) * inner ℝ u v := by
  rw [ricciTensor_eq_finrank_sub_one_inner_of_sasakian hS hsol x u v, hdim]
  push_cast
  ring

/-- Constancy of `f` under constant `λ - p / 2`: on a preconnected `(2n + 1)`-dimensional Sasakian
manifold with `1 ≤ n` admitting an almost conformal gradient Ricci soliton `(f, λ, p)` such that
`λ - p / 2` is constant, the potential function `f` is constant. -/
theorem const_potential_of_const_lam_sub_half_pressure
    [PreconnectedSpace M] {S : AlmostContactMetricStructure I M} {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hS : S.IsSasakian)
    {f lam p : M → ℝ} (hsol : IsAlmostConformalGradientRicciSoliton I f lam p)
    {c₀ : ℝ} (hc : ∀ x, lam x - p x / 2 = c₀) (x y : M) :
    f x = f y := by
  have h := lam_add_potential_sub_half_pressure_const hn hdim hS hsol x y
  linarith [hc x, hc y]

/-- Constancy of `f` for a conformal gradient Ricci soliton with constant pressure `p₀`: on a
preconnected `(2n + 1)`-dimensional Sasakian manifold with `1 ≤ n`, the potential function `f`
is constant. -/
theorem const_potential_of_const_lam_const_pressure
    [PreconnectedSpace M] {S : AlmostContactMetricStructure I M} {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hS : S.IsSasakian)
    {f : M → ℝ} {lam p₀ : ℝ} (hsol : IsConformalGradientRicciSoliton I f lam (fun _ ↦ p₀))
    (x y : M) :
    f x = f y :=
  const_potential_of_const_lam_sub_half_pressure hn hdim hS
    ((isConformalGradientRicciSoliton_def I).mp hsol) (c₀ := lam - p₀ / 2) (fun _ ↦ rfl) x y

end Theorem3_2AndCorollary3_1

section Theorem3_3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
/-- For a concurrent vector field `V` (`∇_u V = u`), the metric Lie derivative satisfies
`𝓛_V g = 2 g`. -/
theorem IsConcurrentVectorField.lieDerivMetric_eq
    {V : Π x : M, TangentSpace I x} (hV : IsConcurrentVectorField I V)
    (x : M) (u v : TangentSpace I x) :
    lieDerivMetric I V x u v = 2 * inner ℝ u v :=
  RiemannianGeometry.lieDerivMetric_eq_of_isConcurrent hV x u v

omit [T2Space M] in
/-- The half-squared norm `(1 / 2) ‖V‖²` of a concurrent vector field is smooth. -/
theorem IsConcurrentVectorField.contMDiff_half_norm_sq
    {V : Π x : M, TangentSpace I x} (hV : IsConcurrentVectorField I V) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (1 / 2 : ℝ) * ‖V x‖ ^ 2) :=
  RiemannianGeometry.contMDiff_half_norm_sq_of_isConcurrent hV

private theorem secondCovariantDerivative_eq_zero_of_isConcurrentVectorField
    {V : Π x : M, TangentSpace I x} (hV : IsConcurrentVectorField I V)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).secondCovariantDerivative (leviCivitaConnection I M)
        V x u v = 0 := by
  let cov := leviCivitaConnection I M
  obtain ⟨W, hW, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  rw [← hWx, cov.secondCovariantDerivative_apply cov hV.contMDiff x hW]
  have hfun : (fun y ↦ cov V y (W y)) = W := funext fun y ↦ hV.covDeriv_eq y (W y)
  rw [hfun, hV.covDeriv_eq x (cov W x u), sub_self]

/-- For a concurrent vector field `V`, the Hessian of `f = (1 / 2) ‖V‖²` equals the metric:
`Hess((1 / 2) ‖V‖²) = g`. -/
theorem hessian_half_norm_sq_of_isConcurrentVectorField
    {V : Π x : M, TangentSpace I x} (hV : IsConcurrentVectorField I V)
    (x : M) (u v : TangentSpace I x) :
    hessian I (fun y ↦ (1 / 2 : ℝ) * ‖V y‖ ^ 2) x u v = inner ℝ u v :=
  RiemannianGeometry.hessian_half_norm_sq_of_isConcurrent hV x u v

/-- On any Riemannian manifold, an almost conformal Ricci soliton `(V, λ, p)` with concurrent
potential vector field `V` is Einstein: `Ric = (λ - 1 - (p / 2 + 1 / dim M)) g`. -/
theorem ricciTensor_eq_of_concurrent_isAlmostConformalRicciSoliton
    {V : Π x : M, TangentSpace I x} {lam p : M → ℝ}
    (hV : IsConcurrentVectorField I V) (hsol : IsAlmostConformalRicciSoliton I V lam p)
    (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      (lam x - 1 - (p x / 2 + 1 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v :=
  RiemannianGeometry.ricciTensor_eq_of_isConcurrent_isAlmostConformalRicciSoliton hV hsol x u v

/-- On any Riemannian manifold, an almost conformal Ricci soliton `(V, λ, p)` with concurrent
potential vector field `V` is Einstein (`CovariantDerivative.IsEinstein`). -/
theorem isEinstein_of_concurrent_isAlmostConformalRicciSoliton
    {V : Π x : M, TangentSpace I x} {lam p : M → ℝ}
    (hV : IsConcurrentVectorField I V) (hsol : IsAlmostConformalRicciSoliton I V lam p) :
    (leviCivitaConnection I M).IsEinstein :=
  RiemannianGeometry.isEinstein_of_isConcurrent_isAlmostConformalRicciSoliton hV hsol

/-- General Riemannian reduction for concurrent potential fields: an almost conformal Ricci
soliton `(V, λ, p)` with concurrent vector field `V` is an almost conformal gradient Ricci soliton
with potential `f = (1 / 2) ‖V‖²`. -/
theorem isAlmostConformalGradientRicciSoliton_of_concurrent
    {V : Π x : M, TangentSpace I x} {lam p : M → ℝ}
    (hV : IsConcurrentVectorField I V) (hsol : IsAlmostConformalRicciSoliton I V lam p) :
    IsAlmostConformalGradientRicciSoliton I (fun x ↦ (1 / 2 : ℝ) * ‖V x‖ ^ 2) lam p :=
  RiemannianGeometry.isAlmostConformalGradientRicciSoliton_of_isConcurrent hV hsol

/-- Algebraic soliton-parameter and regime characterization on a `(2n + 1)`-dimensional Sasakian
manifold assuming a concurrent vector field `V`: `λ = (2n + 1) + (p / 2 + 1 / (2n + 1))` and
the soliton is shrinking, steady, or expanding according as `m * p + 2 * m² + 2 > 0`, `= 0`,
or `< 0` (`m = 2n + 1`). -/
theorem lam_eq_and_solitonRegime_of_concurrent_sasakian
    {S : AlmostContactMetricStructure I M} {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hS : S.IsSasakian)
    {V : Π x : M, TangentSpace I x} {lam p : M → ℝ}
    (hV : IsConcurrentVectorField I V) (hsol : IsAlmostConformalRicciSoliton I V lam p)
    (x : M) :
    let m : ℝ := 2 * (n : ℝ) + 1
    lam x = (2 * (n : ℝ) + 1) + (p x / 2 + 1 / (2 * (n : ℝ) + 1)) ∧
      (solitonRegimeOfReal (lam x) = .shrinking ↔ 0 < m * p x + 2 * m ^ 2 + 2) ∧
      (solitonRegimeOfReal (lam x) = .steady ↔ m * p x + 2 * m ^ 2 + 2 = 0) ∧
      (solitonRegimeOfReal (lam x) = .expanding ↔ m * p x + 2 * m ^ 2 + 2 < 0) := by
  have hR1 := ricciTensor_eq_of_concurrent_isAlmostConformalRicciSoliton hV hsol x (S.ξ x) (S.ξ x)
  have hR2 := hS.ricciTensor_ξ_of_finrank hdim x (S.ξ x)
  rw [S.η_ξ, mul_one] at hR2
  rw [hR2, S.inner_ξ_ξ, mul_one, hdim] at hR1
  push_cast at hR1
  have hlam : lam x = (2 * (n : ℝ) + 1) + (p x / 2 + 1 / (2 * (n : ℝ) + 1)) := by linarith
  let m : ℝ := 2 * (n : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hrel : 2 * m * lam x = m * p x + 2 * m ^ 2 + 2 := by
    calc 2 * m * lam x
        = 2 * m * (m + (p x / 2 + 1 / m)) := by rw [hlam]
      _ = m * p x + 2 * m ^ 2 + 2 * (m * (1 / m)) := by ring
      _ = m * p x + 2 * m ^ 2 + 2 := by rw [mul_one_div_cancel hm_ne]; ring
  refine ⟨hlam, ?_, ?_, ?_⟩
  · rw [solitonRegimeOfReal_eq_shrinking_iff]
    constructor <;> intro h
    · rw [← hrel]; positivity
    · nlinarith
  · rw [solitonRegimeOfReal_eq_steady_iff]
    constructor <;> intro h
    · rw [← hrel, h, mul_zero]
    · have h0 : 2 * m * lam x = 0 := by rw [hrel, h]
      rcases mul_eq_zero.mp h0 with hm0 | hlam0
      · exfalso; linarith
      · exact hlam0
  · rw [solitonRegimeOfReal_eq_expanding_iff]
    constructor <;> intro h
    · rw [← hrel]; nlinarith
    · nlinarith

/-- Full Theorem 3.3 characterization on a `(2n + 1)`-dimensional Sasakian manifold admitting an
almost conformal Ricci soliton `(V, λ, p)` with concurrent vector field `V`: `(f, λ, p)` with
`f = (1 / 2) ‖V‖²` is an almost conformal gradient Ricci soliton, the manifold is Einstein, and at
each point `λ = (2n + 1) + (p / 2 + 1 / (2n + 1))` with the shrinking, steady, and expanding
soliton regimes determined by the sign of `m * p + 2 * m² + 2` (`m = 2n + 1`). -/
theorem concurrent_sasakian_soliton_characterization
    {S : AlmostContactMetricStructure I M} {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hS : S.IsSasakian)
    {V : Π x : M, TangentSpace I x} {lam p : M → ℝ}
    (hV : IsConcurrentVectorField I V) (hsol : IsAlmostConformalRicciSoliton I V lam p) :
    IsAlmostConformalGradientRicciSoliton I (fun x ↦ (1 / 2 : ℝ) * ‖V x‖ ^ 2) lam p ∧
      (leviCivitaConnection I M).IsEinstein ∧
      ∀ x : M,
        let m : ℝ := 2 * (n : ℝ) + 1
        lam x = (2 * (n : ℝ) + 1) + (p x / 2 + 1 / (2 * (n : ℝ) + 1)) ∧
          (solitonRegimeOfReal (lam x) = .shrinking ↔ 0 < m * p x + 2 * m ^ 2 + 2) ∧
          (solitonRegimeOfReal (lam x) = .steady ↔ m * p x + 2 * m ^ 2 + 2 = 0) ∧
          (solitonRegimeOfReal (lam x) = .expanding ↔ m * p x + 2 * m ^ 2 + 2 < 0) :=
  ⟨isAlmostConformalGradientRicciSoliton_of_concurrent hV hsol,
    isEinstein_of_concurrent_isAlmostConformalRicciSoliton hV hsol,
    fun x ↦ lam_eq_and_solitonRegime_of_concurrent_sasakian hdim hS hV hsol x⟩

/-- **Non-existence of concurrent vector fields on Sasakian manifolds of dimension `≥ 3`**: no
nonempty `(2n + 1)`-dimensional Sasakian manifold with `1 ≤ n` admits a concurrent vector field
(rendering Sasakian concurrent-field soliton hypotheses vacuous whenever `1 ≤ n`). -/
theorem no_concurrentVectorField_sasakian [Nonempty M]
    {S : AlmostContactMetricStructure I M} {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hS : S.IsSasakian) :
    ¬ ∃ V : Π x : M, TangentSpace I x, IsConcurrentVectorField I V := by
  rintro ⟨V, hV⟩
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht : cov.IsTorsionFree :=
    (cov.isTorsionFree_iff_torsion_eq_zero).2 (torsion_leviCivitaConnection_eq_zero I)
  have hcurv_V : ∀ (y : M) (u v : TangentSpace I y), cov.curvatureTensor y u v (V y) = 0 := by
    intro y u v
    have hric := cov.secondCovariantDerivative_sub_swap_of_isTorsionFree cov ht hV.contMDiff y u v
    rw [secondCovariantDerivative_eq_zero_of_isConcurrentVectorField hV y u v,
      secondCovariantDerivative_eq_zero_of_isConcurrentVectorField hV y v u, sub_zero] at hric
    exact hric.symm
  have hV_collinear : ∀ y : M, V y = S.η y (V y) • S.ξ y := by
    intro y
    apply ext_inner_left ℝ
    intro w
    let wD : TangentSpace I y := w - S.η y w • S.ξ y
    have hηwD : S.η y wD = 0 := by simp [wD]
    have hR0 := congrArg (fun z ↦ inner ℝ z (S.ξ y)) (hcurv_V y wD (S.ξ y))
    rw [inner_zero_left, hmc.inner_curvatureTensor_eq_neg y wD (S.ξ y) (V y) (S.ξ y),
      hS.curvatureTensor_ξ y wD (S.ξ y), S.η_ξ, hηwD, one_smul, zero_smul, sub_zero,
      neg_eq_zero, real_inner_comm] at hR0
    have h1 : inner ℝ w (V y) = S.η y w * S.η y (V y) := by
      have hwD : inner ℝ wD (V y) = inner ℝ w (V y) - S.η y w * S.η y (V y) := by
        simp only [wD, inner_sub_left, inner_smul_left, RCLike.conj_to_real, S.inner_ξ_left]
      linarith
    rw [h1, inner_smul_right, S.inner_ξ_right]
    ring
  obtain ⟨x⟩ := ‹Nonempty M›
  have hfinD : Module.finrank ℝ (ContactDistribution S x) = 2 * n :=
    finrank_contactDistribution S hdim x
  have : Nontrivial (ContactDistribution S x) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨⟨u, hu⟩, hu0⟩ := exists_ne (0 : ContactDistribution S x)
  have hu_ne : u ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
  have hηu : S.η x u = 0 := (mem_contactDistribution_iff S x u).mp hu
  let c : M → ℝ := fun y ↦ S.η y (V y)
  have hc : ContMDiff I 𝓘(ℝ) ∞ c := S.contMDiff_η_apply hV.contMDiff
  have hV_eq : V = c • S.ξ := funext hV_collinear
  have hleib := cov.isCovariantDerivativeOnUniv.leibniz (S.mdifferentiableAt_ξ x)
    (hc.mdifferentiableAt (by simp))
  have hcovV := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u) hleib
  rw [← hV_eq] at hcovV
  simp only [add_apply, smul_apply] at hcovV
  change cov V x u = c x • cov S.ξ x u + ((mvfderiv I c x u) • S.ξ x) at hcovV
  rw [hV.covDeriv_eq x u, hS.covDeriv_ξ x u] at hcovV
  have hnorm : inner ℝ u u = 0 := by
    calc inner ℝ u u
        = inner ℝ (c x • (-S.φ x u) + mvfderiv I c x u • S.ξ x) u := by rw [← hcovV]
      _ = c x * (-inner ℝ (S.φ x u) u) + mvfderiv I c x u * inner ℝ (S.ξ x) u := by
          simp only [inner_add_left, inner_smul_left, inner_neg_left, RCLike.conj_to_real]
      _ = 0 := by rw [S.inner_φ_self, S.inner_ξ_left, hηu]; ring
  exact hu_ne (inner_self_eq_zero.mp hnorm)

end Theorem3_3

end Papers.arxiv_2104_04801

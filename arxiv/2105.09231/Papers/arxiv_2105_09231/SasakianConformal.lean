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

public import Papers.arxiv_2105_09231.Defs

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Contact Conformal Connections on Sasakian Manifolds (Section 1, Theorem 1.5)

Formalization of `Theorem 1.5` (Yano's contact conformal connection) from `arXiv:2105.09231v1`
(*On Cosymplectic Conformal Connections* by Punam Gupta), together with:
- the sign-flip equivalence `negPhiAC` bridging Yano's `IsAlphaSasakian (fun _ ↦ -1)` convention
  and Blair/`TauCeti`'s `IsSasakian` (`IsAlphaSasakian (fun _ ↦ 1)`) convention;
- a `3`-dimensional counterexample on `negPhiAC (stdSphereSasakianStructure 1)` showing necessity of
  the repaired dimension hypothesis `4 ≤ dim M` in `Theorem 1.5`.
-/

public section

open Bundle CovariantDerivative Metric Riemannian.Tensor TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2105_09231

/-! ### Yano vs Blair Sasakian Bridge and Smoothness Helpers -/

section BridgeAndSmoothness

private theorem mdifferentiableAt_exp_two_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {p : M → ℝ} {x : M} (hp : MDiffAt p x) :
    MDiffAt (fun y ↦ Real.exp (2 * p y)) x :=
  ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).differentiable
    one_ne_zero _).mdifferentiableAt.comp x hp

private theorem mvfderiv_exp_two_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {p : M → ℝ} {x : M} (hp : MDiffAt p x) (w : TangentSpace I x) :
    mvfderiv I (fun y ↦ Real.exp (2 * p y)) x w =
      2 * Real.exp (2 * p x) * mvfderiv I p x w := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * p x)) (p x) := by
    simpa [mul_comm] using ((hasDerivAt_id (p x)).const_mul 2).exp
  have hcomp := (hd.hasFDerivAt.hasMFDerivAt.comp x hp.hasMFDerivAt).mfderiv
  let f' : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.exp (2 * p x))
  let g' : TangentSpace I x →L[ℝ] ℝ := mvfderiv I p x
  have hcomp' : mfderiv I 𝓘(ℝ) (fun y ↦ Real.exp (2 * p y)) x = f'.comp g' := hcomp
  have hw := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L w) hcomp'
  have hf' (r : ℝ) : f' r = r * (2 * Real.exp (2 * p x)) := by
    simp [f', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  exact (hw.trans (hf' (g' w))).trans (mul_comm _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem contMDiff_inner_bundle
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {U V : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ⟪U x, V x⟫) :=
  ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hU hV

/-- Sign-flipped almost contact metric structure `(−φ, ξ, η, g)`, bridging Yano's Sasakian
convention (`∇_X ξ = φ X`) and Blair/`TauCeti`'s Sasakian convention (`∇_X ξ = -φ X`). -/
def negPhiAC (S : AlmostContactMetricStructure I M) : AlmostContactMetricStructure I M where
  toAlmostContact x := (S.toAlmostContact x).negPhi
  contMDiff_ξ := S.contMDiff_ξ
  contMDiff_φ_apply X hX := by
    refine ((contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M ↦ (-1 : ℝ))).smul_section
      (S.contMDiff_φ_apply hX)).congr fun x ↦ ?_
    exact congrArg (TotalSpace.mk' E x) (by
      change -(S.φ x (X x)) = (-1 : ℝ) • S.φ x (X x)
      rw [neg_one_smul])
  inner_φ_φ x u v := by
    change inner ℝ (-(S.φ x u)) (-(S.φ x v)) = inner ℝ u v - S.η x u * S.η x v
    rw [inner_neg_left, inner_neg_right, neg_neg, S.inner_φ_φ']

@[simp]
theorem negPhiAC_φ (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    (negPhiAC S).φ x u = -S.φ x u := by rfl

@[simp]
theorem negPhiAC_ξ (S : AlmostContactMetricStructure I M) (x : M) :
    (negPhiAC S).ξ x = S.ξ x := by rfl

@[simp]
theorem negPhiAC_η (S : AlmostContactMetricStructure I M) (x : M) (u : TangentSpace I x) :
    (negPhiAC S).η x u = S.η x u := by rfl

theorem negPhiAC_covDerivPhi [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) {X Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    (negPhiAC S).covDerivPhi X Y x = -S.covDerivPhi X Y x := by
  have hneg : (fun y ↦ (negPhiAC S).φ y (Y y)) =
      (fun _ : M ↦ (-1 : ℝ)) • (fun y ↦ S.φ y (Y y)) :=
    funext fun y ↦ by change -(S.φ y (Y y)) = (-1 : ℝ) • S.φ y (Y y); rw [neg_one_smul]
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  have hc : MDiffAt (fun _ : M ↦ (-1 : ℝ)) x :=
    ((contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M ↦ (-1 : ℝ))).contMDiffAt
      (x := x)).mdifferentiableAt (by simp)
  rw [AlmostContactMetricStructure.covDerivPhi_def,
    AlmostContactMetricStructure.covDerivPhi_def, hneg,
    hcov.leibniz (S.mdifferentiableAt_φ_apply hY x) hc (Set.mem_univ x)]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const, zero_apply,
    zero_smul, add_zero, negPhiAC_φ]
  rw [smul_apply, neg_one_smul]
  abel

/-- `(negPhiAC S)` satisfies Yano's Sasakian convention `IsAlphaSasakian (-1)` if and only if
`S` satisfies Blair/`TauCeti`'s `IsSasakian` (`IsAlphaSasakian 1`). -/
theorem negPhiAC_isAlphaSasakian_neg_one_iff [FiniteDimensional ℝ E] [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) :
    (negPhiAC S).IsAlphaSasakian (fun _ ↦ -1) ↔ S.IsSasakian := by
  rw [AlmostContactMetricStructure.isAlphaSasakian_iff, S.isSasakian_iff_covDerivPhi]
  constructor
  · intro ⟨_, hφ⟩ X Y hX hY x
    have h1 := hφ hX hY x
    rw [negPhiAC_covDerivPhi S hY x, negPhiAC_ξ, negPhiAC_η, neg_one_smul] at h1
    exact neg_injective h1
  · intro hφ
    refine ⟨contMDiff_const, fun X Y hX hY x ↦ ?_⟩
    rw [negPhiAC_covDerivPhi S hY x, hφ hX hY x, negPhiAC_ξ, negPhiAC_η, neg_one_smul]

variable [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Yano's **contact conformal connection** (`Theorem 1.5`) on an almost contact metric manifold
`(M, S)` in the `IsAlphaSasakian (-1)` convention, corresponding to `U = φ(∇p) - ξ`. -/
def contactConformalConnection
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  cosymplecticAffineConnection S p (fun x ↦ cosymplecticGradQ S p x - S.ξ x)

theorem contactConformalConnection_def
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) :
    contactConformalConnection S p =
      cosymplecticAffineConnection S p (fun x ↦ cosymplecticGradQ S p x - S.ξ x) := by rfl

@[simp]
theorem contactConformalConnection_apply
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (Y : Π x : M, TangentSpace I x)
    (x : M) (v : TangentSpace I x) :
    contactConformalConnection S p Y x v =
      leviCivitaConnection I M Y x v +
        cosymplecticAffineOneForm S (mgradient I p)
          (fun y ↦ cosymplecticGradQ S p y - S.ξ y) x (Y x) v := by
  simp [contactConformalConnection]

/-- Blair-convention contact conformal connection on `(M, S)`: `contactConformalConnection`
applied to `negPhiAC S`. -/
def blairContactConformalConnection
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  contactConformalConnection (negPhiAC S) p

theorem blairContactConformalConnection_def
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) :
    blairContactConformalConnection S p = contactConformalConnection (negPhiAC S) p := by rfl

private theorem mdifferentiableAt_rescaledMetricCLM
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M) :
    ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ rescaledMetricCLM p y (σ y) (τ y)) x := by
  intro σ τ hσ hτ
  have hfun : (fun y ↦ rescaledMetricCLM p y (σ y) (τ y)) =
      fun y ↦ Real.exp (2 * p y) * ⟪σ y, τ y⟫ :=
    funext fun y ↦ rescaledMetricCLM_apply p y (σ y) (τ y)
  rw [hfun]
  exact (mdifferentiableAt_exp_two_mul ((hp.contMDiffAt (x := x)).mdifferentiableAt (by simp))).mul
    (TauCeti.Manifold.mdifferentiableAt_inner hσ hτ)

private theorem contMDiff_mgradient_infty {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    CMDiff ∞ (T% (mgradient I p)) := by
  have hp' : ContMDiff I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) p := by simpa using hp
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using inferInstanceAs (IsManifold I ∞ M)
  exact contMDiff_mgradient (I := I) (n := ∞) hp'

private theorem contMDiff_cosymplecticAffineOneForm_apply
    (S : AlmostContactMetricStructure I M) {P Q σ X : Π x : M, TangentSpace I x}
    (hP : CMDiff ∞ (T% P)) (hQ : CMDiff ∞ (T% Q))
    (hσ : CMDiff ∞ (T% σ)) (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ cosymplecticAffineOneForm S P Q x (σ x) (X x)) := by
  have hηX := S.contMDiff_η_apply hX
  have hησ := S.contMDiff_η_apply hσ
  have hφX : CMDiff ∞ (T% fun x ↦ S.φ x (X x)) :=
    (S.contMDiff_φ_apply hX).congr fun x ↦ by simp [S.φ_def]
  have hφσ : CMDiff ∞ (T% fun x ↦ S.φ x (σ x)) :=
    (S.contMDiff_φ_apply hσ).congr fun x ↦ by simp [S.φ_def]
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ.congr fun x ↦ by simp [S.ξ_def]
  have hprojX : CMDiff ∞ (T% fun x ↦ horizProj S x (X x)) :=
    (hX.sub_section (hηX.smul_section hξ)).congr fun x ↦ by simp [horizProj_apply]
  have hprojσ : CMDiff ∞ (T% fun x ↦ horizProj S x (σ x)) :=
    (hσ.sub_section (hησ.smul_section hξ)).congr fun x ↦ by simp [horizProj_apply]
  refine ((((((contMDiff_inner_bundle hP hσ).smul_section hprojX).add_section
    ((contMDiff_inner_bundle hP hX).smul_section hprojσ)).sub_section
    (((contMDiff_inner_bundle hX hσ).sub (hηX.mul hησ)).smul_section hP)).add_section
    ((contMDiff_inner_bundle hQ hσ).smul_section hφX)).add_section
    ((contMDiff_inner_bundle hQ hX).smul_section hφσ)).sub_section
    ((contMDiff_inner_bundle hφX hσ).smul_section hQ) |>.congr fun x ↦ ?_
  simp [cosymplecticAffineOneForm_apply, horizInner_apply, phiForm_apply]

/-- Smoothness (`ContMDiffCovariantDerivative`) of `contactConformalConnection S p` for `C^∞`
`p`. -/
theorem contMDiffCovariantDerivative_contactConformalConnection [T2Space M]
    (S : AlmostContactMetricStructure I M) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    ContMDiffCovariantDerivative (contactConformalConnection S p) ∞ := by
  rw [contactConformalConnection_def, cosymplecticAffineConnection_def,
    ← CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff]
  have hP := contMDiff_mgradient_infty hp
  have hQ : CMDiff ∞ (T% fun x ↦ cosymplecticGradQ S p x - S.ξ x) :=
    ((S.contMDiff_φ_apply hP).congr fun x ↦ by simp [cosymplecticGradQ_apply, S.φ_def]).sub_section
      (S.contMDiff_ξ.congr fun x ↦ by simp [S.ξ_def])
  refine ⟨fun {σ} hσ ↦ ?_⟩
  have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (hσ.of_le le_self_add)
  have hcovσ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (leviCivitaConnection I M σ x)) := by
    have hlc := (inferInstance :
      ContMDiffCovariantDerivative (leviCivitaConnection I M) ∞).contMDiff
    exact contMDiffOn_univ.mp (hlc.contMDiff (by simpa using hσ))
  have hAσ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x
        (cosymplecticAffineOneForm S (mgradient I p)
          (fun y ↦ cosymplecticGradQ S p y - S.ξ y) x (σ x))) :=
    (contMDiff_hom_iff (I := I) (M := M) _).mpr fun X hX ↦
      contMDiff_cosymplecticAffineOneForm_apply S hP hQ hσ' hX
  exact (hcovσ.add_section hAσ).contMDiffOn

end BridgeAndSmoothness

/-! ### Theorem 1.5: Contact Conformal Connections (`n ≥ 4`) and 3D Counterexample -/

section Theorem15

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem inner_cosymplecticAffineOneForm
    (S : AlmostContactMetricStructure I M) (P Q : Π x : M, TangentSpace I x)
    (x : M) (y₀ x₀ z : TangentSpace I x) :
    ⟪cosymplecticAffineOneForm S P Q x y₀ x₀, z⟫ =
      ⟪P x, y₀⟫ * horizInner S x x₀ z + ⟪P x, x₀⟫ * horizInner S x y₀ z -
        horizInner S x x₀ y₀ * ⟪P x, z⟫ +
        ⟪Q x, y₀⟫ * phiForm S x x₀ z + ⟪Q x, x₀⟫ * phiForm S x y₀ z -
        phiForm S x x₀ y₀ * ⟪Q x, z⟫ := by
  simp only [cosymplecticAffineOneForm_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left, horizProj_apply, S.inner_ξ_left, horizInner_apply, phiForm_apply]

private theorem affine_derivBilinearTensor_rescaledMetric
    (S : AlmostContactMetricStructure I M) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (q : Π x : M, TangentSpace I x) (x : M) (u v w : TangentSpace I x) :
    (cosymplecticAffineConnection S p q).derivBilinearTensor (rescaledMetricCLM p) x u v w =
      2 * Real.exp (2 * p x) * mvfderiv I p x w * S.η x u * S.η x v := by
  obtain ⟨Y, hY, hYu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, hZ, hZv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, _, hWw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hYd : MDiffAt (T% Y) x := (hY.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := (hZ.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hp' : MDiffAt p x := (hp.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hexp : MDiffAt (fun y ↦ Real.exp (2 * p y)) x := mdifferentiableAt_exp_two_mul hp'
  have hYZ_in : MDiffAt (fun y ↦ ⟪Y y, Z y⟫) x := TauCeti.Manifold.mdifferentiableAt_inner hYd hZd
  have hfun : (fun y ↦ rescaledMetricCLM p y (Y y) (Z y)) =
      fun y ↦ Real.exp (2 * p y) * ⟪Y y, Z y⟫ :=
    funext fun y ↦ rescaledMetricCLM_apply p y (Y y) (Z y)
  have hm := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    W hYd hZd
  rw [← hYu, ← hZv, (cosymplecticAffineConnection S p q).derivBilinearTensor_apply
    (mdifferentiableAt_rescaledMetricCLM hp x) hYd hZd w, hfun, mvfderiv_fun_mul hexp hYZ_in]
  simp only [add_apply, smul_apply, smul_eq_mul, mvfderiv_exp_two_mul hp', rescaledMetricCLM_apply,
    cosymplecticAffineConnection_apply, inner_add_left, inner_add_right, hYu, hZv]
  dsimp only at hm
  rw [hWw, hYu, hZv] at hm
  have hphi : phiForm S x v u = -phiForm S x u v := by
    rw [phiForm_apply, phiForm_apply, S.inner_φ_left, real_inner_comm]
  rw [hm, inner_cosymplecticAffineOneForm, inner_mgradient, inner_mgradient, inner_mgradient,
    real_inner_comm (cosymplecticAffineOneForm _ _ _ _ v w) u, inner_cosymplecticAffineOneForm,
    hphi, inner_mgradient, inner_mgradient, inner_mgradient]
  simp only [horizInner_apply]
  rw [real_inner_comm u v]
  ring

private theorem affine_torsion
    (S : AlmostContactMetricStructure I M) (p : M → ℝ) (q : Π x : M, TangentSpace I x)
    (x : M) (u v : TangentSpace I x) :
    (cosymplecticAffineConnection S p q).torsion x u v = -(2 * phiForm S x u v) • q x := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hXd : MDiffAt (T% X) x := (hX.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := (hY.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have htor_lc : leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) -
      mlieBracket I X Y x = 0 := by
    have h0 := (leviCivitaConnection I M).torsion_eq_zero_iff.mp
      (torsion_leviCivitaConnection_eq_zero I (M := M)) hXd hYd
    rw [h0, sub_self]
  rw [← hXu, ← hYv, (cosymplecticAffineConnection S p q).torsion_apply hXd hYd]
  simp only [cosymplecticAffineConnection_apply, hXu, hYv]
  have hdiff : leviCivitaConnection I M Y x u +
      cosymplecticAffineOneForm S (mgradient I p) q x v u -
      (leviCivitaConnection I M X x v +
        cosymplecticAffineOneForm S (mgradient I p) q x u v) - mlieBracket I X Y x =
      cosymplecticAffineOneForm S (mgradient I p) q x v u -
        cosymplecticAffineOneForm S (mgradient I p) q x u v := by
    rw [hXu, hYv] at htor_lc
    rw [← zero_add (cosymplecticAffineOneForm S (mgradient I p) q x v u - _), ← htor_lc]
    module
  have hhi : horizInner S x u v = horizInner S x v u := by
    simp [horizInner_apply, real_inner_comm, mul_comm]
  have hphi : phiForm S x v u = -phiForm S x u v := by
    rw [phiForm_apply, phiForm_apply, S.inner_φ_left, real_inner_comm]
  rw [hdiff, cosymplecticAffineOneForm_apply, cosymplecticAffineOneForm_apply, hhi, hphi]
  module

private theorem eq_affine_of_metric_torsion
    (S : AlmostContactMetricStructure I M) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {q : Π x : M, TangentSpace I x}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (hmetric : ∀ (x : M) (u v w : TangentSpace I x),
      cov.derivBilinearTensor (rescaledMetricCLM p) x u v w =
        2 * Real.exp (2 * p x) * mvfderiv I p x w * S.η x u * S.η x v)
    (htorsion : ∀ (x : M) (u v : TangentSpace I x),
      cov.torsion x u v = -(2 * phiForm S x u v) • q x) :
    (∀ {Y : Π x : M, TangentSpace I x} {x : M}, MDiffAt (T% Y) x →
        cov Y x = cosymplecticAffineConnection S p q Y x) ∧
      cov.difference (cosymplecticAffineConnection S p q) = 0 := by
  have hp' : ∀ x, MDiffAt p x := fun x ↦ (hp.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hmetric_rel : ∀ (x : M) {U V W : Π y : M, TangentSpace I y},
      MDiffAt (T% U) x → MDiffAt (T% V) x → MDiffAt (T% W) x →
      ⟪cov V x (U x) - leviCivitaConnection I M V x (U x), W x⟫ +
        ⟪V x, cov W x (U x) - leviCivitaConnection I M W x (U x)⟫ =
      2 * mvfderiv I p x (U x) * horizInner S x (V x) (W x) := by
    intro x U V W hU hV hW
    have hm := hmetric x (V x) (W x) (U x)
    have hfun : (fun y ↦ rescaledMetricCLM p y (V y) (W y)) =
        fun y ↦ Real.exp (2 * p y) * ⟪V y, W y⟫ :=
      funext fun y ↦ rescaledMetricCLM_apply p y (V y) (W y)
    have hexp : MDiffAt (fun y ↦ Real.exp (2 * p y)) x := mdifferentiableAt_exp_two_mul (hp' x)
    rw [cov.derivBilinearTensor_apply (mdifferentiableAt_rescaledMetricCLM hp x) hV hW (U x),
      hfun, mvfderiv_fun_mul hexp (TauCeti.Manifold.mdifferentiableAt_inner hV hW)] at hm
    simp only [rescaledMetricCLM_apply, add_apply, smul_apply, smul_eq_mul,
      mvfderiv_exp_two_mul (hp' x)] at hm
    have hmc := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
      U hV hW
    dsimp only at hmc
    rw [hmc] at hm
    have hscaled : Real.exp (2 * p x) *
        (⟪cov V x (U x) - leviCivitaConnection I M V x (U x), W x⟫ +
          ⟪V x, cov W x (U x) - leviCivitaConnection I M W x (U x)⟫ -
          2 * mvfderiv I p x (U x) * horizInner S x (V x) (W x)) = 0 := by
      rw [horizInner_apply]
      simp only [inner_sub_left, inner_sub_right]
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_left (Real.exp_pos _).ne')
  have htor_rel : ∀ (x : M) {U V : Π y : M, TangentSpace I y},
      MDiffAt (T% U) x → MDiffAt (T% V) x →
      (cov V x (U x) - leviCivitaConnection I M V x (U x)) -
        (cov U x (V x) - leviCivitaConnection I M U x (V x)) =
      -(2 * phiForm S x (U x) (V x)) • q x := by
    intro x U V hU hV
    have h1 := cov.torsion_apply hU hV
    have h2 := (leviCivitaConnection I M).torsion_eq_zero_iff.mp
      (torsion_leviCivitaConnection_eq_zero I (M := M)) hU hV
    rw [htorsion x (U x) (V x)] at h1
    have hsub : (cov V x (U x) - leviCivitaConnection I M V x (U x)) -
        (cov U x (V x) - leviCivitaConnection I M U x (V x)) =
        cov V x (U x) - cov U x (V x) - mlieBracket I U V x := by rw [← h2]; abel
    rw [hsub, ← h1]
  have hmain : ∀ {Y : Π x : M, TangentSpace I x} {x : M},
      MDiffAt (T% Y) x → cov Y x = cosymplecticAffineConnection S p q Y x := by
    intro Y x hY
    ext u
    refine ext_inner_right ℝ fun z ↦ ?_
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Z, hZ, hZz⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
    have hXd : MDiffAt (T% X) x := (hX.contMDiffAt (x := x)).mdifferentiableAt (by simp)
    have hZd : MDiffAt (T% Z) x := (hZ.contMDiffAt (x := x)).mdifferentiableAt (by simp)
    have e1 := hmetric_rel x hXd hY hZd
    have e2 := hmetric_rel x hY hXd hZd
    have e3 := hmetric_rel x hZd hXd hY
    have t12 := congrArg (⟪·, Z x⟫) (htor_rel x hXd hY)
    have t31 := congrArg (⟪·, Y x⟫) (htor_rel x hXd hZd)
    have t32 := congrArg (⟪·, X x⟫) (htor_rel x hY hZd)
    simp only [inner_sub_left, real_inner_smul_left] at t12 t31 t32
    rw [real_inner_comm _ (Y x)] at e1
    rw [real_inner_comm _ (X x)] at e2
    rw [real_inner_comm _ (X x)] at e3
    simp only [inner_sub_left] at e1 e2 e3
    have hdiff_inner : 2 * ⟪cov Y x (X x) - leviCivitaConnection I M Y x (X x), Z x⟫ =
        2 * ⟪cosymplecticAffineOneForm S (mgradient I p) q x (Y x) (X x), Z x⟫ := by
      rw [inner_sub_left, inner_cosymplecticAffineOneForm, inner_mgradient, inner_mgradient,
        inner_mgradient]
      linarith
    rw [cosymplecticAffineConnection_apply, inner_add_left]
    rw [hXu, hZz, inner_sub_left] at hdiff_inner
    linarith
  exact ⟨hmain, CovariantDerivative.difference_eq_zero_of_forall fun _ _ hY ↦ hmain hY⟩

omit [T2Space M] in
private theorem sasakian_neg_one_covDerivPhiOf
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    (p : M → ℝ) (U X Y : Π x : M, TangentSpace I x)
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    covDerivPhiOf (cosymplecticAffineConnection S p U) S X Y x =
      (⟪mgradient I p x, S.φ x (Y x)⟫ + ⟪U x + S.ξ x, Y x⟫) • horizProj S x (X x) +
        horizInner S x (X x) (Y x) • (S.φ x (mgradient I p x) - (U x + S.ξ x)) +
        (⟪U x + S.ξ x, S.φ x (Y x)⟫ - ⟪mgradient I p x, Y x⟫) • S.φ x (X x) +
        phiForm S x (X x) (Y x) • (mgradient I p x + S.φ x (U x + S.ξ x)) := by
  have h0 : S.covDerivPhi X Y x = S.η x (Y x) • X x - ⟪X x, Y x⟫ • S.ξ x := by
    simpa [neg_smul, sub_eq_add_neg, add_comm] using hsas.covDerivPhi_eq hX hY x
  have h1 : covDerivPhiOf (cosymplecticAffineConnection S p U) S X Y x =
      S.covDerivPhi X Y x +
        (cosymplecticAffineOneForm S (mgradient I p) U x (S.φ x (Y x)) (X x) -
          S.φ x (cosymplecticAffineOneForm S (mgradient I p) U x (Y x) (X x))) := by
    simp only [covDerivPhiOf_apply, cosymplecticAffineConnection_apply,
      AlmostContactMetricStructure.covDerivPhi_def, map_add]
    abel
  rw [h1, h0]
  simp only [cosymplecticAffineOneForm_apply, map_sub, map_add, map_smul, horizProj_apply,
    horizInner_apply, phiForm_apply, S.φ_apply_φ, S.η_φ, S.φ_ξ, S.inner_φ_φ', S.inner_φ_left,
    inner_add_left, S.inner_ξ_left, sub_zero, smul_zero]
  module

private theorem sasakian_neg_one_covDerivXi
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    (p : M → ℝ) (U : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    cosymplecticAffineConnection S p U S.ξ x u =
      mvfderiv I p x (S.ξ x) • horizProj S x u + (1 + S.η x (U x)) • S.φ x u := by
  have hξ : leviCivitaConnection I M S.ξ x u = S.φ x u := by
    simpa using hsas.covDeriv_ξ x u
  rw [cosymplecticAffineConnection_apply, hξ, cosymplecticAffineOneForm_apply, inner_mgradient]
  simp only [horizProj_apply, S.η_ξ, one_smul, sub_self, smul_zero, horizInner_apply,
    mul_one, S.φ_ξ, phiForm_apply, S.inner_ξ_right, S.η_φ, zero_smul]
  module

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem contraction_sasakian_phi_eq_zero
    (S : AlmostContactMetricStructure I M) (x : M) (P Q : TangentSpace I x)
    (hvan : ∀ u v : TangentSpace I x,
      (⟪P, S.φ x v⟫ + ⟪Q, v⟫) • horizProj S x u +
        horizInner S x u v • (S.φ x P - Q) +
        (⟪Q, S.φ x v⟫ - ⟪P, v⟫) • S.φ x u +
        phiForm S x u v • (P + S.φ x Q) = 0)
    (v : TangentSpace I x) :
    ((Module.finrank ℝ E : ℝ) - 3) * (⟪P, S.φ x v⟫ + ⟪Q, v⟫) + 2 * S.η x v * S.η x Q = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hsum_zero : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪(⟪P, S.φ x v⟫ + ⟪Q, v⟫) • horizProj S x (b i) +
        horizInner S x (b i) v • (S.φ x P - Q) +
        (⟪Q, S.φ x v⟫ - ⟪P, v⟫) • S.φ x (b i) +
        phiForm S x (b i) v • (P + S.φ x Q), b i⟫ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hvan (b i) v, inner_zero_left]
  have hpv : ∀ a₁ a₂ : TangentSpace I x,
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)), ⟪a₁, b i⟫ * ⟪b i, a₂⟫ = ⟪a₁, a₂⟫ :=
    fun a₁ a₂ ↦ b.sum_inner_mul_inner a₁ a₂
  have hcard : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      (Module.finrank ℝ E : ℝ) := by rw [Fintype.card_fin]; rfl
  have h1 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪(⟪P, S.φ x v⟫ + ⟪Q, v⟫) • horizProj S x (b i), b i⟫ =
      ((Module.finrank ℝ E : ℝ) - 1) * (⟪P, S.φ x v⟫ + ⟪Q, v⟫) := by
    have ht : ∀ i, ⟪(⟪P, S.φ x v⟫ + ⟪Q, v⟫) • horizProj S x (b i), b i⟫ =
        (⟪P, S.φ x v⟫ + ⟪Q, v⟫) * (1 - ⟪S.ξ x, b i⟫ * ⟪b i, S.ξ x⟫) := fun i ↦ by
      rw [real_inner_smul_left, horizProj_apply, inner_sub_left, real_inner_smul_left,
        b.inner_eq_one, S.inner_ξ_right, S.inner_ξ_left]
    simp_rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, hpv (S.ξ x) (S.ξ x), S.inner_ξ_ξ, hcard]
    ring
  have h2 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪horizInner S x (b i) v • (S.φ x P - Q), b i⟫ =
      -(⟪P, S.φ x v⟫ + ⟪Q, v⟫) + S.η x v * S.η x Q := by
    have ht : ∀ i, ⟪horizInner S x (b i) v • (S.φ x P - Q), b i⟫ =
        ⟪horizProj S x v, b i⟫ * ⟪b i, S.φ x P - Q⟫ := fun i ↦ by
      simp only [real_inner_smul_left, horizInner_apply, horizProj_apply, inner_sub_left,
        S.inner_ξ_left, real_inner_comm (b i) v, real_inner_comm ((S.φ x) P - Q) (b i)]
      ring
    simp_rw [ht, hpv (horizProj S x v) (S.φ x P - Q), horizProj_apply, inner_sub_left,
      real_inner_smul_left, inner_sub_right, S.inner_ξ_left, S.η_φ]
    rw [real_inner_comm ((S.φ x) P) v, S.inner_φ_left, real_inner_comm Q v]
    ring
  have h3 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪(⟪Q, S.φ x v⟫ - ⟪P, v⟫) • S.φ x (b i), b i⟫ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_smul_left, S.inner_φ_self, mul_zero]
  have h4 : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      ⟪phiForm S x (b i) v • (P + S.φ x Q), b i⟫ =
      -(⟪P, S.φ x v⟫ + ⟪Q, v⟫) + S.η x v * S.η x Q := by
    have ht : ∀ i, ⟪phiForm S x (b i) v • (P + S.φ x Q), b i⟫ =
        -(⟪S.φ x v, b i⟫ * ⟪b i, P + S.φ x Q⟫) := fun i ↦ by
      rw [real_inner_smul_left, phiForm_apply, S.inner_φ_left, neg_mul,
        real_inner_comm (b i) (S.φ x v), real_inner_comm (P + S.φ x Q) (b i)]
    simp_rw [ht, Finset.sum_neg_distrib, hpv (S.φ x v) (P + S.φ x Q), inner_add_right,
      S.inner_φ_φ', real_inner_comm (S.φ x v) P, real_inner_comm v Q]
    ring
  simp only [inner_add_left, Finset.sum_add_distrib] at hsum_zero
  rw [h1, h2, h3, h4] at hsum_zero
  linarith

/-- **Theorem 1.5 (repaired, `4 ≤ dim M`)**: on a Sasakian manifold `(M, S)` in Yano's
`IsAlphaSasakian (-1)` convention with `4 ≤ dim M`, any affine connection `cov` satisfying
`SatisfiesContactConformalConditions S p U cov` for smooth `p` forces `L_ξ p = 0`,
`U = cosymplecticGradQ S p - S.ξ`, and equality with `contactConformalConnection S p`. -/
theorem theorem_1_5
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    (hdim : 4 ≤ Module.finrank ℝ E) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {U : Π x : M, TangentSpace I x}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : SatisfiesContactConformalConditions S p U cov) :
    (∀ x : M, mvfderiv I p x (S.ξ x) = 0) ∧
      (∀ x : M, U x = cosymplecticGradQ S p x - S.ξ x) ∧
      (∀ {Y : Π x : M, TangentSpace I x} {x : M}, MDiffAt (T% Y) x →
        cov Y x = contactConformalConnection S p Y x) ∧
      cov.difference (contactConformalConnection S p) = 0 := by
  rcases satisfiesContactConformalConditions_iff.mp h with ⟨hmetric, hphi, hxi, htor⟩
  have heq := eq_affine_of_metric_torsion S hp hmetric htor
  have hvan : ∀ x (u v : TangentSpace I x),
      (⟪mgradient I p x, S.φ x v⟫ + ⟪U x + S.ξ x, v⟫) • horizProj S x u +
        horizInner S x u v • (S.φ x (mgradient I p x) - (U x + S.ξ x)) +
        (⟪U x + S.ξ x, S.φ x v⟫ - ⟪mgradient I p x, v⟫) • S.φ x u +
        phiForm S x u v • (mgradient I p x + S.φ x (U x + S.ξ x)) = 0 := by
    intro x u v
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    have hφY : MDiffAt (T% fun y ↦ S.φ y (Y y)) x := S.mdifferentiableAt_φ_apply hY x
    have hYd : MDiffAt (T% Y) x := (hY.contMDiffAt (x := x)).mdifferentiableAt (by simp)
    have hcov_phi : covDerivPhiOf cov S X Y x =
        covDerivPhiOf (cosymplecticAffineConnection S p U) S X Y x := by
      simp only [covDerivPhiOf_apply, heq.1 hφY, heq.1 hYd]
    have h0 := hphi hX hY x
    rw [hcov_phi, sasakian_neg_one_covDerivPhiOf hsas p U X Y hX hY x, hXu, hYv] at h0
    exact h0
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  have hn3 : (Module.finrank ℝ E : ℝ) - 3 ≠ 0 := by
    have : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  have hU : ∀ x : M, S.η x (U x + S.ξ x) = 0 ∧ U x = cosymplecticGradQ S p x - S.ξ x := by
    intro x
    have hcon := contraction_sasakian_phi_eq_zero S x (mgradient I p x) (U x + S.ξ x) (hvan x)
    have hξ := hcon (S.ξ x)
    rw [S.φ_ξ, inner_zero_right, zero_add, S.inner_ξ_right, S.η_ξ, mul_one] at hξ
    have hηU : S.η x (U x + S.ξ x) = 0 :=
      (mul_eq_zero.mp (show ((Module.finrank ℝ E : ℝ) - 1) * S.η x (U x + S.ξ x) = 0 by
        linarith)).resolve_left hn1
    have hUX : U x + S.ξ x = cosymplecticGradQ S p x := by
      refine ext_inner_right ℝ fun v ↦ ?_
      have hv := hcon v
      rw [hηU, mul_zero, add_zero] at hv
      have hsum : ⟪mgradient I p x, S.φ x v⟫ + ⟪U x + S.ξ x, v⟫ = 0 :=
        (mul_eq_zero.mp hv).resolve_left hn3
      rw [cosymplecticGradQ_apply, S.inner_φ_left]
      linarith
    exact ⟨hηU, eq_sub_of_add_eq hUX⟩
  have hξp : ∀ x : M, mvfderiv I p x (S.ξ x) = 0 := by
    intro x
    have h1 : ∀ u : TangentSpace I x, mvfderiv I p x (S.ξ x) • horizProj S x u = 0 := by
      intro u
      have hu0 := hxi x u
      have hη1 : 1 + S.η x (U x) = 0 := by
        have := (hU x).1
        rw [map_add, S.η_ξ] at this
        linarith
      rw [heq.1 (S.mdifferentiableAt_ξ x), sasakian_neg_one_covDerivXi hsas p U x u, hη1,
        zero_smul, add_zero] at hu0
      exact hu0
    let b := stdOrthonormalBasis ℝ (TangentSpace I x)
    have hsum : ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        ⟪mvfderiv I p x (S.ξ x) • horizProj S x (b i), b i⟫ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [h1 (b i), inner_zero_left]
    have ht : ∀ i, ⟪mvfderiv I p x (S.ξ x) • horizProj S x (b i), b i⟫ =
        mvfderiv I p x (S.ξ x) * (1 - ⟪S.ξ x, b i⟫ * ⟪b i, S.ξ x⟫) := fun i ↦ by
      rw [real_inner_smul_left, horizProj_apply, inner_sub_left, real_inner_smul_left,
        b.inner_eq_one, S.inner_ξ_right, S.inner_ξ_left]
    have hcard : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
        (Module.finrank ℝ E : ℝ) := by rw [Fintype.card_fin]; rfl
    simp_rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, b.sum_inner_mul_inner (S.ξ x) (S.ξ x), S.inner_ξ_ξ, hcard] at hsum
    exact (mul_eq_zero.mp hsum).resolve_right hn1
  have hU_fun : U = fun x ↦ cosymplecticGradQ S p x - S.ξ x := funext fun x ↦ (hU x).2
  have hcon : ∀ {Y : Π x : M, TangentSpace I x} {x : M},
      MDiffAt (T% Y) x → cov Y x = contactConformalConnection S p Y x := by
    intro Y x hY
    rw [contactConformalConnection_def, ← hU_fun]
    exact heq.1 hY
  exact ⟨hξp, fun x ↦ (hU x).2, hcon,
    CovariantDerivative.difference_eq_zero_of_forall fun _ _ hY ↦ hcon hY⟩

/-- Companion to `theorem_1_5` yielding literal connection equality when `cov` has the form
`(leviCivitaConnection I M).addOneForm A`. -/
theorem theorem_1_5_of_addOneForm
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    (hdim : 4 ≤ Module.finrank ℝ E) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {U : Π x : M, TangentSpace I x}
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (h : SatisfiesContactConformalConditions S p U ((leviCivitaConnection I M).addOneForm A)) :
    (∀ x : M, mvfderiv I p x (S.ξ x) = 0) ∧
      (∀ x : M, U x = cosymplecticGradQ S p x - S.ξ x) ∧
      (leviCivitaConnection I M).addOneForm A = contactConformalConnection S p := by
  obtain ⟨hξp, hU, hcon, _⟩ := theorem_1_5 hsas hdim hp h
  refine ⟨hξp, hU, ?_⟩
  ext σ x v
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (σ x)
  have hYv' := congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L v)
    (hcon ((hY.contMDiffAt (x := x)).mdifferentiableAt (by simp)))
  simpa [CovariantDerivative.addOneForm_apply, contactConformalConnection_apply, hYv] using hYv'

/-- **Theorem 1.5 converse**: for any smooth `p : M → ℝ` with `L_ξ p = 0` on a Sasakian
manifold `(M, S)` in Yano's `IsAlphaSasakian (-1)` convention, `contactConformalConnection S p`
satisfies all four conditions of `SatisfiesContactConformalConditions`. -/
theorem theorem_1_5_converse
    {S : AlmostContactMetricStructure I M} (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (hξp : ∀ x : M, mvfderiv I p x (S.ξ x) = 0) :
    SatisfiesContactConformalConditions S p (fun x ↦ cosymplecticGradQ S p x - S.ξ x)
      (contactConformalConnection S p) := by
  have hηp : ∀ x : M, S.η x (mgradient I p x) = 0 := fun x ↦ by
    rw [← S.inner_ξ_left, inner_mgradient_right, hξp x]
  refine satisfiesContactConformalConditions_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro x u v w
    rw [contactConformalConnection_def]
    exact affine_derivBilinearTensor_rescaledMetric S hp _ x u v w
  · intro X Y hX hY x
    rw [contactConformalConnection_def, sasakian_neg_one_covDerivPhiOf hsas p _ X Y hX hY x]
    have hqx : cosymplecticGradQ S p x - S.ξ x + S.ξ x = cosymplecticGradQ S p x :=
      sub_add_cancel _ _
    have hm : mgradient I p x = -S.φ x (cosymplecticGradQ S p x) := by
      rw [cosymplecticGradQ_apply, S.φ_apply_φ, hηp x, zero_smul, add_zero, neg_neg]
    have h1 : ⟪mgradient I p x, S.φ x (Y x)⟫ + ⟪cosymplecticGradQ S p x, Y x⟫ = 0 := by
      rw [cosymplecticGradQ_apply, S.inner_φ_left]; ring
    have h2 : S.φ x (mgradient I p x) - cosymplecticGradQ S p x = 0 := by
      rw [cosymplecticGradQ_apply, sub_self]
    have h3 : ⟪cosymplecticGradQ S p x, S.φ x (Y x)⟫ - ⟪mgradient I p x, Y x⟫ = 0 := by
      rw [cosymplecticGradQ_apply, S.inner_φ_φ', hηp x, zero_mul, sub_zero, sub_self]
    have h4 : mgradient I p x + S.φ x (cosymplecticGradQ S p x) = 0 := by
      rw [hm, neg_add_cancel]
    rw [hqx, h1, zero_smul, h2, smul_zero, add_zero, h3, zero_smul, zero_add, h4, smul_zero,
      add_zero]
  · intro x u
    have hηu : 1 + S.η x (cosymplecticGradQ S p x - S.ξ x) = 0 := by
      rw [map_sub, cosymplecticGradQ_apply, S.η_φ, S.η_ξ]; ring
    rw [contactConformalConnection_def, sasakian_neg_one_covDerivXi hsas p _ x u, hξp x, hηu,
      zero_smul, zero_smul, add_zero]
  · intro x u v
    rw [contactConformalConnection_def]
    exact affine_torsion S p _ x u v

/-- Blair-convention `Theorem 1.5` (`S.IsSasakian`): via `negPhiAC S`, uniqueness and
characterization hold for `blairContactConformalConnection S p`. -/
theorem theorem_1_5_blair
    {S : AlmostContactMetricStructure I M} (hSas : S.IsSasakian)
    (hdim : 4 ≤ Module.finrank ℝ E) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {U : Π x : M, TangentSpace I x}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : SatisfiesContactConformalConditions (negPhiAC S) p U cov) :
    (∀ x : M, mvfderiv I p x (S.ξ x) = 0) ∧
      (∀ x : M, U x = cosymplecticGradQ (negPhiAC S) p x - S.ξ x) ∧
      (∀ {Y : Π x : M, TangentSpace I x} {x : M}, MDiffAt (T% Y) x →
        cov Y x = blairContactConformalConnection S p Y x) ∧
      cov.difference (blairContactConformalConnection S p) = 0 :=
  theorem_1_5 ((negPhiAC_isAlphaSasakian_neg_one_iff S).mpr hSas) hdim hp h

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem three_dim_phi_affine_eq_zero
    (S : AlmostContactMetricStructure I M) (hdim : Module.finrank ℝ E = 3)
    (x : M) (Q : TangentSpace I x) (hηQ : S.η x Q = 0) (u v : TangentSpace I x) :
    ⟪Q, v⟫ • horizProj S x u - horizInner S x u v • Q +
      ⟪Q, S.φ x v⟫ • S.φ x u + phiForm S x u v • S.φ x Q = 0 := by
  obtain ⟨b, hb2, hb01, hb10, hb20⟩ := S.exists_phiOrthonormalBasis hdim x
  have hpv : ∀ a₁ a₂ : TangentSpace I x,
      ⟪a₁, a₂⟫ = ⟪a₁, b 0⟫ * ⟪b 0, a₂⟫ + ⟪a₁, b 1⟫ * ⟪b 1, a₂⟫ + ⟪a₁, b 2⟫ * ⟪b 2, a₂⟫ :=
    fun a₁ a₂ ↦ by simpa [Fin.sum_univ_three] using (b.sum_inner_mul_inner a₁ a₂).symm
  have hcomm_b : ∀ (a : TangentSpace I x) (j : Fin 3), ⟪a, b j⟫ = ⟪b j, a⟫ :=
    fun a j ↦ real_inner_comm (b j) a
  have hη : ∀ a : TangentSpace I x, S.η x a = ⟪b 2, a⟫ := fun a ↦ by rw [← S.inner_ξ_left, hb2]
  have hφ0 : ∀ a : TangentSpace I x, ⟪b 0, S.φ x a⟫ = -⟪b 1, a⟫ := fun a ↦ by
    rw [S.inner_φ_right, hb01]
  have hφ1 : ∀ a : TangentSpace I x, ⟪b 1, S.φ x a⟫ = ⟪b 0, a⟫ := fun a ↦ by
    rw [S.inner_φ_right, hb10, inner_neg_left, neg_neg]
  have hφ2 : ∀ a : TangentSpace I x, ⟪b 2, S.φ x a⟫ = 0 := fun a ↦ by
    rw [S.inner_φ_right, hb20, inner_zero_left, neg_zero]
  have hQ2 : ⟪b 2, Q⟫ = 0 := by rw [← hη, hηQ]
  have hk : ∀ k : Fin 3,
      ⟪⟪Q, v⟫ • horizProj S x u - horizInner S x u v • Q +
        ⟪Q, S.φ x v⟫ • S.φ x u + phiForm S x u v • S.φ x Q, b k⟫ = 0 := by
    intro k
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left, horizProj_apply,
      horizInner_apply, phiForm_apply]
    rw [hpv Q v, hpv u v, hpv Q (S.φ x v), hpv (S.φ x u) v]
    simp only [hcomm_b]
    rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      simp only [hφ0, hφ1, hφ2, hη, hQ2, ← hb2,
        b.inner_eq_zero (show (0 : Fin 3) ≠ 2 by decide),
        b.inner_eq_zero (show (1 : Fin 3) ≠ 2 by decide), b.inner_eq_one] <;>
      ring
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [← b.sum_repr' z, inner_sum, inner_zero_left]
  exact Finset.sum_eq_zero fun k _ ↦ by rw [real_inner_smul_right, hk k, mul_zero]

private theorem three_dim_satisfiesContactConformalConditions_zero
    (S : AlmostContactMetricStructure I M) (hsas : S.IsAlphaSasakian (fun _ ↦ -1))
    (hdim : Module.finrank ℝ E = 3) (q' : Π x : M, TangentSpace I x)
    (hηq : ∀ x : M, S.η x (q' x) = 0) :
    SatisfiesContactConformalConditions S (fun _ ↦ 0) (fun x ↦ q' x - S.ξ x)
      (cosymplecticAffineConnection S (fun _ ↦ 0) (fun x ↦ q' x - S.ξ x)) := by
  let U : Π x : M, TangentSpace I x := fun x ↦ q' x - S.ξ x
  have hp : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M ↦ (0 : ℝ)) := contMDiff_const
  refine satisfiesContactConformalConditions_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · intro x u v w
    exact affine_derivBilinearTensor_rescaledMetric S hp U x u v w
  · intro A B hA hB x
    rw [sasakian_neg_one_covDerivPhiOf hsas _ U A B hA hB x]
    have hm0 : mgradient I (fun _ : M ↦ (0 : ℝ)) x = 0 := by rw [mgradient_const, Pi.zero_apply]
    have hUq : U x + S.ξ x = q' x := sub_add_cancel _ _
    rw [hUq, hm0, inner_zero_left, zero_add, map_zero, zero_sub, inner_zero_left, sub_zero,
      zero_add]
    convert three_dim_phi_affine_eq_zero S hdim x (q' x) (hηq x) (A x) (B x) using 1
    module
  · intro x u
    have hm0 : mvfderiv I (fun _ : M ↦ (0 : ℝ)) x (S.ξ x) = 0 := by simp [mvfderiv_const]
    have hη1 : 1 + S.η x (U x) = 0 := by
      rw [show U x = q' x - S.ξ x from rfl, map_sub, hηq x, S.η_ξ]; ring
    rw [sasakian_neg_one_covDerivXi hsas _ U x u, hm0, hη1, zero_smul, zero_smul, add_zero]
  · intro x u v
    exact affine_torsion S _ U x u v

section Counterexample3D

private local instance instFinrankEuclidean4 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

private local instance instFinrankEuclidean4' :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * 1 + 2))) = 2 * 1 + 1 + 1) := ⟨by simp⟩

/-- **`3`-dimensional counterexample** (`README.md` `## Formalization Notes`, item 3): on
`S := negPhiAC (stdSphereSasakianStructure 1)` (`dim = 3`, `S.IsAlphaSasakian (-1)`), taking
`p = 0` and a smooth nonzero horizontal field `q' = φ(grad h)` yields `U = q' - ξ` satisfying all
four conditions of `SatisfiesContactConformalConditions` while `U x₀ ≠ -ξ x₀` and
`cosymplecticAffineConnection S 0 U ≠ contactConformalConnection S 0`. -/
theorem counterexample_3d_sasakian_conformal :
    let S := negPhiAC (stdSphereSasakianStructure 1)
    ∃ (U : Π x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% U) ∧
      SatisfiesContactConformalConditions S (fun _ ↦ 0) U
        (cosymplecticAffineConnection S (fun _ ↦ 0) U) ∧
      (∃ x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        U x₀ ≠ cosymplecticGradQ S (fun _ ↦ 0) x₀ - S.ξ x₀) ∧
      cosymplecticAffineConnection S (fun _ ↦ 0) U ≠
        contactConformalConnection S (fun _ ↦ 0) := by
  let S := negPhiAC (stdSphereSasakianStructure 1)
  have hsas : S.IsAlphaSasakian (fun _ ↦ -1) :=
    (negPhiAC_isAlphaSasakian_neg_one_iff (stdSphereSasakianStructure 1)).mpr
      (isSasakian_stdSphereSasakianStructure 1)
  let a0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (0 : Fin 4) 1
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ := fun y ↦ inner ℝ a0 (y : _)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f :=
    ((innerSL ℝ a0).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top
  let X : Π x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x :=
    mgradient (𝓡 3) f
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% X) := contMDiff_mgradient_infty hf
  let q' : Π x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x :=
    fun x ↦ S.φ x (X x)
  let U : Π x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x :=
    fun x ↦ q' x - S.ξ x
  have hU_smooth : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (T% U) :=
    (S.contMDiff_φ_apply hX).sub_section S.contMDiff_ξ
  have hηq : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, S.η x (q' x) = 0 :=
    fun x ↦ S.η_φ x (X x)
  have hsat : SatisfiesContactConformalConditions S (fun _ ↦ 0) U
      (cosymplecticAffineConnection S (fun _ ↦ 0) U) :=
    three_dim_satisfiesContactConformalConditions_zero S hsas (by simp) q' hηq
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨EuclideanSpace.single (2 : Fin 4) 1, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖EuclideanSpace.single (2 : Fin 4) (1 : ℝ)‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]; simp
      have hfac : (‖EuclideanSpace.single (2 : Fin 4) (1 : ℝ)‖ - 1) *
          (‖EuclideanSpace.single (2 : Fin 4) (1 : ℝ)‖ + 1) = 0 := by
        linear_combination hsq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
        (by linarith [norm_nonneg (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))]))⟩
  have hq0_ne : q' x₀ ≠ 0 := by
    have hιX : mvfderiv (𝓡 3) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) x₀ (X x₀) = a0 := by
      dsimp only [X, f]
      rw [mvfderiv_coe_mgradient_inner_coe_sphere]
      have ha : inner ℝ a0 (x₀ : EuclideanSpace ℝ (Fin 4)) = 0 := by
        change inner ℝ (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
          (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = 0
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
        simp
      rw [ha, zero_smul, sub_zero]
    have hηX0 : (stdSphereSasakianStructure 1).η x₀ (X x₀) = 0 := by
      rw [stdSphereSasakianStructure_def, sphereSasakianStructure_η_apply, hιX]
      change inner ℝ (standardComplexStructure 1 (EuclideanSpace.single (0 : Fin 4) 1))
        (EuclideanSpace.single (2 : Fin 4) 1) = 0
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
      simp [standardComplexStructure_apply]
    have hιq : mvfderiv (𝓡 3) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) x₀ (q' x₀) = -standardComplexStructure 1 a0 := by
      change mvfderiv (𝓡 (2 * 1 + 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
          EuclideanSpace ℝ (Fin 4)) x₀ (-((stdSphereSasakianStructure 1).φ x₀ (X x₀))) = _
      rw [map_neg, stdSphereSasakianStructure_def, mvfderiv_coe_sphereSasakianStructure_φ,
        ← stdSphereSasakianStructure_def, hηX0, zero_smul, sub_zero, hιX]
    intro h0
    rw [h0, map_zero] at hιq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) hιq
    simp [a0, standardComplexStructure_apply] at h1
  have hUne : U x₀ ≠ cosymplecticGradQ S (fun _ ↦ 0) x₀ - S.ξ x₀ := by
    have hm0 : cosymplecticGradQ S (fun _ ↦ 0) x₀ = 0 := by
      rw [cosymplecticGradQ_apply, mgradient_const, Pi.zero_apply, map_zero]
    rw [hm0, zero_sub]
    intro heq
    exact hq0_ne (by simpa [U] using congrArg (· + S.ξ x₀) heq)
  have hne : cosymplecticAffineConnection S (fun _ ↦ 0) U ≠
      contactConformalConnection S (fun _ ↦ 0) := by
    intro heq
    obtain ⟨b, -, hb01, -, -⟩ := S.exists_phiOrthonormalBasis (by simp) x₀
    have htor := congrArg (fun cov : CovariantDerivative (𝓡 3) (EuclideanSpace ℝ (Fin 3))
        (TangentSpace (𝓡 3)) ↦ cov.torsion x₀ (b 0) (b 1)) heq
    have hm0 : cosymplecticGradQ S (fun _ ↦ 0) x₀ = 0 := by
      rw [cosymplecticGradQ_apply, mgradient_const, Pi.zero_apply, map_zero]
    rw [contactConformalConnection_def, affine_torsion, affine_torsion, hm0, zero_sub,
      phiForm_apply, hb01, b.inner_eq_one, mul_one] at htor
    have hdot := congrArg (⟪·, q' x₀⟫) htor
    rw [real_inner_smul_left, real_inner_smul_left, inner_neg_left, S.inner_ξ_left,
      hηq x₀, neg_zero, mul_zero] at hdot
    have hq_pos : 0 < ⟪q' x₀, q' x₀⟫ := real_inner_self_pos.mpr hq0_ne
    nlinarith [show ⟪U x₀, q' x₀⟫ = ⟪q' x₀, q' x₀⟫ by
      rw [show U x₀ = q' x₀ - S.ξ x₀ from rfl, inner_sub_left, S.inner_ξ_left, hηq x₀, sub_zero]]
  exact ⟨U, hU_smooth, hsat, ⟨x₀, hUne⟩, hne⟩

end Counterexample3D

end Theorem15

end Papers.arxiv_2105_09231

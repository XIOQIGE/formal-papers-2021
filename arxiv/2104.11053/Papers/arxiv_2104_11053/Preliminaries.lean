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

public import PaperLib.Geometry.Contact.ParaSasakian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Preliminaries: Almost Paracontact Almost Paracomplex and 2D Paracomplex Riemannian Manifolds

Foundational definitions, basis-free tensor identities, 3-dimensional $\phi$-basis decompositions,
and curvature invariants from Section 1 (``) of Mancho Manev and Veselina Tavkova,
*Almost paracontact almost paracomplex Riemannian manifolds as extensions of 2-dimensional
space-forms* (`arXiv:2104.11053`, *Acta Math. Univ. Comenianae* 91(1), 2022, 69–79).

## Main declarations

- **Almost paracomplex Riemannian manifolds (`AlmostParacomplexMetricStructure`)**:
  smooth almost product endomorphism $P$ with $P^2 = I$, $\mathrm{tr}\,P = 0$, and Riemannian metric
  compatibility $h(Px', Py') = h(x', y')$, associated pseudo-Riemannian metric $\tilde{h}$,
  fundamental tensor $F'$, Lee forms $\theta', \theta'^*$, $\mathcal{W}_0$-manifold condition
  `IsW0`, 2-dimensional space-form condition `IsSpaceForm2D`, and the 2-dimensional $\mathcal{W}_1$
  identity (`\eqref{FW1}`).
- **3-dimensional apapR manifolds (`IsApapR`, `IsApapR3`, `PhiBasis3`)**:
  built directly on `TauCeti.Manifold.AlmostParacontactMetricStructure`, with associated metric
  $\tilde{g}$, fundamental tensor $F$ (`\eqref{F-prop}`), Lee forms $\theta, \theta^*, \omega$
  (`\eqref{t}`, `\eqref{t3}`), basic class components $F^1, \dots, F^{11}$ (`\eqref{Fi3}`),
  full decomposition $F = \sum_{s=1}^{11} F^s$, class membership predicates `IsInClassSet`,
  curvature-like tensors $\pi_1, \pi_2$ (`\eqref{pi12}`), Ricci and $*$-Ricci tensors
  $\rho, \rho^*$, scalar and $*$-scalar curvatures $\tau, \tau^*$ (`\eqref{rhotau}`), and
  sectional curvature (`\eqref{sect}`).

## Source correspondence

- `main.tex` (``):
  - `\eqref{str}`, `\eqref{t}`, `\eqref{fbasis}`, `\eqref{t3}`, `\eqref{Fi3}`:
    `IsApapR`, `IsApapR3`, `assocMetric`, `tensorF`, `leeFormTheta`, `leeFormThetaStar`,
    `leeFormOmega`, `PhiBasis3`, `gmgComponent3D`, `sum_gmgComponent3D_eq_tensorF`, `IsInClassSet`.
  - `\eqref{rhotau}`, `\eqref{pi12}`, `\eqref{sect}`:
    `pi1`, `pi2`, `pi1Bilin`, `pi2Bilin`, `ricci`, `starRicci`, `scalarCurv`, `starScalarCurv`,
    `sectionalCurv`.
  - `\eqref{P-comp}`, `\eqref{FW1}`:
    `AlmostParacomplexMetricStructure`, `AlmostParacomplexMetricStructure.IsW0`,
    `AlmostParacomplexMetricStructure.IsSpaceForm2D`,
    `AlmostParacomplexMetricStructure.tensorF_eq_W1_of_dim_two`.

## Formalization Notes

In `\eqref{Fi3}`, the printed relations `\lambda = F_{110} = -F_{220}` and
`\mu = F_{120} = -F_{210}` hold when `\mathcal{M}` lies purely in `\mathcal{F}_8` or
`\mathcal{F}_9` (where `\theta_0 = 0` or `\theta^*_0 = 0`); for the general 11-class projection
`F = \sum_{s=1}^{11} F^s` (`sum_gmgComponent3D_eq_tensorF`), the projections onto `\mathcal{F}_8`
and `\mathcal{F}_9` use `\lambda = \frac{1}{2}(F_{110} - F_{220})` and
`\mu = \frac{1}{2}(F_{120} - F_{210})`. See `README.md#formalization-notes`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Module VectorField
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2104_11053

private theorem sum_orthonormalBasis_bilin_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    ∑ i, B (stdOrthonormalBasis ℝ V i) (stdOrthonormalBasis ℝ V i) = ∑ j, B (b j) (b j) := by
  classical
  let b₀ := stdOrthonormalBasis ℝ V
  calc ∑ i, B (b₀ i) (b₀ i)
      = ∑ i, B (∑ j, inner ℝ (b j) (b₀ i) • b j) (∑ k, inner ℝ (b k) (b₀ i) • b k) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; conv_lhs => rw [← b.sum_repr' (b₀ i)]
    _ = ∑ j, ∑ k, (∑ i, inner ℝ (b j) (b₀ i) * inner ℝ (b k) (b₀ i)) * B (b k) (b j) := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ j, ∑ k, (if j = k then (1 : ℝ) else 0) * B (b k) (b j) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hinner : ∑ i, inner ℝ (b j) (b₀ i) * inner ℝ (b k) (b₀ i) = inner ℝ (b j) (b k) := by
          simpa only [real_inner_comm (b k)] using b₀.sum_inner_mul_inner (b j) (b k)
        rw [hinner]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, b.inner_eq_zero hjk]
    _ = ∑ j, B (b j) (b j) := Finset.sum_congr rfl fun j _ ↦ by simp

/-! ### 1. Almost Paracomplex Riemannian Manifolds (Section 1.2) -/

section AlmostParacomplex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] (J : ModelWithCorners ℝ F G)
  (N : Type*) [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]

/-- A smooth **almost paracomplex Riemannian structure** `(P, h)` on a Riemannian manifold `N`
consists of a smooth `(1, 1)`-tensor field `P` satisfying `P² = I`, `tr P = 0` (equal `+1` and `-1`
eigenmultiplicities), and Riemannian metric compatibility `⟪P x', P y'⟫ = ⟪x', y'⟫`
(`\eqref{P-comp}`). -/
structure AlmostParacomplexMetricStructure where
  /-- The almost paracomplex `(1, 1)`-tensor field `P`. -/
  P : ∀ y : N, TangentSpace J y →ₗ[ℝ] TangentSpace J y
  /-- Smoothness of `P` acting on smooth vector fields. -/
  contMDiff_P_apply : ∀ ⦃X : Π y : N, TangentSpace J y⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% fun y ↦ P y (X y))
  /-- Involution law `P(P(v)) = v`. -/
  P_apply_P : ∀ (y : N) (v : TangentSpace J y), P y (P y v) = v
  /-- Tracelessness `tr(P) = 0`, ensuring equal `+1` and `-1` eigenmultiplicities. -/
  trace_P : ∀ y : N, LinearMap.trace ℝ (TangentSpace J y) (P y) = 0
  /-- Metric compatibility `⟪P u, P v⟫ = ⟪u, v⟫`. -/
  inner_P_P : ∀ (y : N) (u v : TangentSpace J y), inner ℝ (P y u) (P y v) = inner ℝ u v

end AlmostParacomplex

namespace AlmostParacomplexMetricStructure

section Pointwise

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  (Q : AlmostParacomplexMetricStructure J N)

@[simp, grind =] theorem P_apply_P' (y : N) (v : TangentSpace J y) :
    Q.P y (Q.P y v) = v := Q.P_apply_P y v

/-- Self-adjointness of `P` with respect to `h`: `⟪P u, v⟫ = ⟪u, P v⟫`. -/
theorem inner_P_left (y : N) (u v : TangentSpace J y) :
    inner ℝ (Q.P y u) v = inner ℝ u (Q.P y v) := by
  have h := Q.inner_P_P y u (Q.P y v)
  rwa [Q.P_apply_P] at h

/-- Right self-adjointness of `P`: `⟪u, P v⟫ = ⟪P u, v⟫`. -/
theorem inner_P_right (y : N) (u v : TangentSpace J y) :
    inner ℝ u (Q.P y v) = inner ℝ (Q.P y u) v := (Q.inner_P_left y u v).symm

/-- Associated pseudo-Riemannian metric `h̃(x', y') = ⟪x', P y'⟫` of signature `(n, n)`. -/
@[expose] def assocMetric (Q : AlmostParacomplexMetricStructure J N)
    (y : N) (u v : TangentSpace J y) : ℝ :=
  inner ℝ u (Q.P y v)

theorem assocMetric_def (y : N) (u v : TangentSpace J y) :
    Q.assocMetric y u v = inner ℝ u (Q.P y v) := rfl

/-- Symmetry of the associated metric `h̃`. -/
theorem assocMetric_comm (y : N) (u v : TangentSpace J y) :
    Q.assocMetric y u v = Q.assocMetric y v u := by
  rw [assocMetric_def, assocMetric_def, Q.inner_P_right, real_inner_comm]

/-- `P` as a continuous linear endomorphism at each point. -/
@[expose] def PCont [FiniteDimensional ℝ F] (Q : AlmostParacomplexMetricStructure J N)
    (y : N) : TangentSpace J y →L[ℝ] TangentSpace J y :=
  (Q.P y).toContinuousLinearMap

@[simp] theorem PCont_apply [FiniteDimensional ℝ F] (y : N) (v : TangentSpace J y) :
    Q.PCont y v = Q.P y v := rfl

theorem mdifferentiableAt_P_apply {X : Π y : N, TangentSpace J y}
    (hX : CMDiff ∞ (T% X)) (y : N) :
    MDifferentiableAt J J.tangent (T% fun z ↦ Q.P z (X z)) y :=
  (Q.contMDiff_P_apply hX).contMDiffAt.mdifferentiableAt (by simp)

end Pointwise

section Covariant

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
  (Q : AlmostParacomplexMetricStructure J N)

omit [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
theorem contMDiff_PCont [T2Space N] :
    CMDiff ∞ (fun y : N ↦ TotalSpace.mk' (F →L[ℝ] F)
      (E := fun z ↦ TangentSpace J z →L[ℝ] TangentSpace J z) y (Q.PCont y)) :=
  (TauCeti.Manifold.contMDiff_hom_iff Q.PCont).mpr fun _s hs ↦ Q.contMDiff_P_apply hs

/-- Covariant derivative `(∇'_{X'} P)(Y') = ∇'_{X'}(P Y') - P(∇'_{X'} Y')` with respect to the
Levi-Civita connection `∇'` of `h`. -/
@[expose] def covDerivP (Q : AlmostParacomplexMetricStructure J N)
    (X Y : Π y : N, TangentSpace J y) (y : N) : TangentSpace J y :=
  leviCivitaConnection J N (fun z ↦ Q.P z (Y z)) y (X y) -
    Q.P y (leviCivitaConnection J N Y y (X y))

theorem covDerivP_def (X Y : Π y : N, TangentSpace J y) (y : N) :
    Q.covDerivP X Y y = leviCivitaConnection J N (fun z ↦ Q.P z (Y z)) y (X y) -
      Q.P y (leviCivitaConnection J N Y y (X y)) := rfl

/-- Pointwise operator `(∇'_u P)(v)` defined via the induced connection on `End(TN)`. -/
@[expose] def covDerivPOp (Q : AlmostParacomplexMetricStructure J N)
    (y : N) (u v : TangentSpace J y) : TangentSpace J y :=
  ((leviCivitaConnection J N).hom (leviCivitaConnection J N) Q.PCont y u) v

theorem covDerivPOp_eq_covDerivP [T2Space N] (X : Π y : N, TangentSpace J y)
    {Y : Π y : N, TangentSpace J y} (hY : CMDiff ∞ (T% Y)) (y : N) :
    Q.covDerivPOp y (X y) (Y y) = Q.covDerivP X Y y := by
  have hP := (Q.contMDiff_PCont.contMDiffAt (x := y)).mdifferentiableAt (by simp)
  have hYd := hY.mdifferentiableAt (x := y) (by simp)
  have h := CovariantDerivative.hom_apply (leviCivitaConnection J N)
    (leviCivitaConnection J N) hP hYd
  exact h (X y)

@[simp] theorem covDerivPOp_add_left (y : N) (u₁ u₂ v : TangentSpace J y) :
    Q.covDerivPOp y (u₁ + u₂) v = Q.covDerivPOp y u₁ v + Q.covDerivPOp y u₂ v := by
  simp [covDerivPOp, map_add]

@[simp] theorem covDerivPOp_smul_left (y : N) (c : ℝ) (u v : TangentSpace J y) :
    Q.covDerivPOp y (c • u) v = c • Q.covDerivPOp y u v := by
  simp [covDerivPOp, map_smul]

@[simp] theorem covDerivPOp_add_right (y : N) (u v₁ v₂ : TangentSpace J y) :
    Q.covDerivPOp y u (v₁ + v₂) = Q.covDerivPOp y u v₁ + Q.covDerivPOp y u v₂ := by
  simp [covDerivPOp, map_add]

@[simp] theorem covDerivPOp_smul_right (y : N) (c : ℝ) (u v : TangentSpace J y) :
    Q.covDerivPOp y u (c • v) = c • Q.covDerivPOp y u v := by
  simp [covDerivPOp, map_smul]

theorem covDerivPOp_sum_left {ι : Type*} (s : Finset ι) (y : N)
    (u : ι → TangentSpace J y) (v : TangentSpace J y) :
    Q.covDerivPOp y (∑ i ∈ s, u i) v = ∑ i ∈ s, Q.covDerivPOp y (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [covDerivPOp]
  | insert a s ha ih => simp [Finset.sum_insert ha, covDerivPOp_add_left, ih]

theorem covDerivPOp_sum_right {ι : Type*} (s : Finset ι) (y : N)
    (u : TangentSpace J y) (v : ι → TangentSpace J y) :
    Q.covDerivPOp y u (∑ i ∈ s, v i) = ∑ i ∈ s, Q.covDerivPOp y u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [covDerivPOp]
  | insert a s ha ih => simp [Finset.sum_insert ha, covDerivPOp_add_right, ih]

/-- Fundamental `(0, 3)`-tensor `F'(x', y', z') = h((∇'_{x'} P) y', z')` of `(N, P, h)`. -/
@[expose] def tensorF (Q : AlmostParacomplexMetricStructure J N)
    (y : N) (u v w : TangentSpace J y) : ℝ :=
  inner ℝ (Q.covDerivPOp y u v) w

theorem tensorF_def (y : N) (u v w : TangentSpace J y) :
    Q.tensorF y u v w = inner ℝ (Q.covDerivPOp y u v) w := rfl

theorem tensorF_eq_inner_covDerivP [T2Space N] {X Y : Π y : N, TangentSpace J y}
    (hY : CMDiff ∞ (T% Y)) (y : N) (w : TangentSpace J y) :
    Q.tensorF y (X y) (Y y) w = inner ℝ (Q.covDerivP X Y y) w := by
  rw [tensorF_def, Q.covDerivPOp_eq_covDerivP X hY y]

/-- Symmetry of `F'` in its last two arguments: `F'(x', y', z') = F'(x', z', y')`. -/
theorem tensorF_symm_right [T2Space N] (y : N) (u v w : TangentSpace J y) :
    Q.tensorF y u v w = Q.tensorF y u w v := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ v
  obtain ⟨Z, hZ, hZw⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ w
  rw [← hXu, ← hYv, ← hZw, Q.tensorF_eq_inner_covDerivP hY y (Z y),
    Q.tensorF_eq_inner_covDerivP hZ y (Y y), covDerivP_def, covDerivP_def,
    inner_sub_left, inner_sub_left, Q.inner_P_left, Q.inner_P_left]
  have hmc := isMetricCompatible_leviCivitaConnection (I := J) (M := N)
  have h1 := hmc.mvfderiv_inner_eq X (Q.mdifferentiableAt_P_apply hY y)
    (hZ.mdifferentiableAt (by simp))
  have h2 := hmc.mvfderiv_inner_eq X (hY.mdifferentiableAt (by simp))
    (Q.mdifferentiableAt_P_apply hZ y)
  have hfun : (fun z ↦ inner ℝ (Q.P z (Y z)) (Z z)) =
      fun z ↦ inner ℝ (Y z) (Q.P z (Z z)) := funext fun z ↦ Q.inner_P_left z (Y z) (Z z)
  rw [hfun] at h1
  dsimp only at h1 h2
  rw [h1] at h2
  have hcomm1 : inner ℝ (Q.P y (Y y)) (leviCivitaConnection J N Z y (X y)) =
      inner ℝ (leviCivitaConnection J N Z y (X y)) (Q.P y (Y y)) := real_inner_comm _ _
  have hcomm2 : inner ℝ (Y y) (leviCivitaConnection J N (fun z ↦ Q.P z (Z z)) y (X y)) =
      inner ℝ (leviCivitaConnection J N (fun z ↦ Q.P z (Z z)) y (X y)) (Y y) :=
    real_inner_comm _ _
  rw [hcomm1, hcomm2] at h2
  linarith

/-- Anti-invariance of `F'` under `P` in the last two slots:
`F'(x', P y', P z') = -F'(x', y', z')`. -/
theorem tensorF_P_P [T2Space N] (y : N) (u v w : TangentSpace J y) :
    Q.tensorF y u (Q.P y v) (Q.P y w) = -Q.tensorF y u v w := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ v
  obtain ⟨Z, hZ, hZw⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ w
  have hPY : CMDiff ∞ (T% fun z ↦ Q.P z (Y z)) := Q.contMDiff_P_apply hY
  have hPPY : (fun z ↦ Q.P z (Q.P z (Y z))) = Y := funext fun z ↦ Q.P_apply_P z (Y z)
  rw [← hXu, ← hYv, ← hZw, Q.tensorF_eq_inner_covDerivP hPY y (Q.P y (Z y)),
    Q.tensorF_eq_inner_covDerivP hY y (Z y), covDerivP_def, covDerivP_def, hPPY,
    inner_sub_left, inner_sub_left, Q.inner_P_P, Q.inner_P_right]
  ring

/-- The Lee form `θ'(z') = ∑_i F'(e_i, e_i, z')` of `(N, P, h)`. -/
@[expose] def leeFormTheta (Q : AlmostParacomplexMetricStructure J N)
    (y : N) (w : TangentSpace J y) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace J y)
  ∑ i, Q.tensorF y (b i) (b i) w

/-- The associated Lee form `θ'^*(z') = ∑_i F'(e_i, P e_i, z')` of `(N, P, h)`. -/
@[expose] def leeFormThetaStar (Q : AlmostParacomplexMetricStructure J N)
    (y : N) (w : TangentSpace J y) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace J y)
  ∑ i, Q.tensorF y (b i) (Q.P y (b i)) w

@[simp] theorem leeFormTheta_add (y : N) (u v : TangentSpace J y) :
    Q.leeFormTheta y (u + v) = Q.leeFormTheta y u + Q.leeFormTheta y v := by
  simp [leeFormTheta, tensorF_def, inner_add_right, Finset.sum_add_distrib]

@[simp] theorem leeFormTheta_smul (y : N) (c : ℝ) (u : TangentSpace J y) :
    Q.leeFormTheta y (c • u) = c * Q.leeFormTheta y u := by
  simp [leeFormTheta, tensorF_def, inner_smul_right, Finset.mul_sum]

@[simp] theorem leeFormThetaStar_add (y : N) (u v : TangentSpace J y) :
    Q.leeFormThetaStar y (u + v) = Q.leeFormThetaStar y u + Q.leeFormThetaStar y v := by
  simp [leeFormThetaStar, tensorF_def, inner_add_right, Finset.sum_add_distrib]

@[simp] theorem leeFormThetaStar_smul (y : N) (c : ℝ) (u : TangentSpace J y) :
    Q.leeFormThetaStar y (c • u) = c * Q.leeFormThetaStar y u := by
  simp [leeFormThetaStar, tensorF_def, inner_smul_right, Finset.mul_sum]

private theorem sum_tensorF_orthonormalBasis_eq {ι : Type*} [Fintype ι] (y : N)
    (b : OrthonormalBasis ι ℝ (TangentSpace J y))
    (L : TangentSpace J y →ₗ[ℝ] TangentSpace J y) (w : TangentSpace J y) :
    ∑ i, Q.tensorF y (stdOrthonormalBasis ℝ (TangentSpace J y) i)
      (L (stdOrthonormalBasis ℝ (TangentSpace J y) i)) w =
      ∑ j, Q.tensorF y (b j) (L (b j)) w := by
  classical
  let b₀ := stdOrthonormalBasis ℝ (TangentSpace J y)
  calc ∑ i, Q.tensorF y (b₀ i) (L (b₀ i)) w
      = ∑ i, Q.tensorF y (∑ j, inner ℝ (b j) (b₀ i) • b j)
          (∑ k, inner ℝ (b k) (b₀ i) • L (b k)) w := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs =>
          rw [← b.sum_repr' (b₀ i)]
          simp only [map_sum, map_smul]
    _ = ∑ k, ∑ j, (∑ i, inner ℝ (b j) (b₀ i) * inner ℝ (b k) (b₀ i)) *
          Q.tensorF y (b j) (L (b k)) w := by
        simp only [tensorF_def, covDerivPOp_sum_left, covDerivPOp_smul_left,
          covDerivPOp_sum_right, covDerivPOp_smul_right, sum_inner, real_inner_smul_left,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ k, ∑ j, (if j = k then (1 : ℝ) else 0) * Q.tensorF y (b j) (L (b k)) w := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hinner : ∑ i, inner ℝ (b j) (b₀ i) * inner ℝ (b k) (b₀ i) = inner ℝ (b j) (b k) := by
          simpa only [real_inner_comm (b k)] using b₀.sum_inner_mul_inner (b j) (b k)
        rw [hinner]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, b.inner_eq_zero hjk]
    _ = ∑ j, Q.tensorF y (b j) (L (b j)) w := by
        refine Finset.sum_congr rfl fun j _ ↦ by simp

theorem leeFormTheta_eq_sum_of_orthonormalBasis {ι : Type*} [Fintype ι] (y : N)
    (b : OrthonormalBasis ι ℝ (TangentSpace J y)) (w : TangentSpace J y) :
    Q.leeFormTheta y w = ∑ i, Q.tensorF y (b i) (b i) w :=
  sum_tensorF_orthonormalBasis_eq Q y b LinearMap.id w

theorem leeFormThetaStar_eq_sum_of_orthonormalBasis {ι : Type*} [Fintype ι] (y : N)
    (b : OrthonormalBasis ι ℝ (TangentSpace J y)) (w : TangentSpace J y) :
    Q.leeFormThetaStar y w = ∑ i, Q.tensorF y (b i) (Q.P y (b i)) w :=
  sum_tensorF_orthonormalBasis_eq Q y b (Q.P y) w

/-- Relation `θ'^*(z') = -θ'(P z')` on any almost paracomplex Riemannian manifold
(`\eqref{FW1}`). -/
theorem leeFormThetaStar_eq_neg_leeFormTheta_P [T2Space N] (y : N) (w : TangentSpace J y) :
    Q.leeFormThetaStar y w = -Q.leeFormTheta y (Q.P y w) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace J y)
  rw [leeFormThetaStar, leeFormTheta, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := Q.tensorF_P_P y (b i) (b i) (Q.P y w)
  rw [Q.P_apply_P] at h
  linarith

/-- `(N, P, h)` is a **`W₀`-manifold** (locally product / paraholomorphic paracomplex Riemannian
manifold) if `∇' P = 0` everywhere. -/
@[expose] def IsW0 (Q : AlmostParacomplexMetricStructure J N) : Prop :=
  ∀ (y : N) (u v : TangentSpace J y), Q.covDerivPOp y u v = 0

theorem isW0_iff_tensorF_eq_zero :
    Q.IsW0 ↔ ∀ (y : N) (u v w : TangentSpace J y), Q.tensorF y u v w = 0 := by
  refine ⟨fun h y u v w ↦ by rw [tensorF_def, h y u v, inner_zero_left],
    fun h y u v ↦ ext_inner_right ℝ fun w ↦ by rw [inner_zero_left]; exact h y u v w⟩

variable (J N) in
/-- `(N, P, h)` is a **2-dimensional paracomplex Riemannian space-form** of pointwise constant
sectional curvature `k' : N → ℝ` if `dim N = 2` and
`R'(x', y') z' = k'(y) (h(y', z') x' - h(x', z') y')`. -/
@[expose] def IsSpaceForm2D [T2Space N] (k' : N → ℝ) : Prop :=
  Module.finrank ℝ F = 2 ∧
    ∀ (y : N) (u v w : TangentSpace J y),
      (leviCivitaConnection J N).curvatureTensor y u v w =
        k' y • (inner ℝ v w • u - inner ℝ u w • v)

variable (J N) in
/-- Every 2-dimensional Riemannian manifold is automatically a space-form with pointwise Gaussian
curvature `k'(y) = τ'(y) / 2` (Section 1.2). -/
theorem isSpaceForm2D_scalarCurvature_div_two [T2Space N] (hdim : Module.finrank ℝ F = 2) :
    IsSpaceForm2D J N (fun y : N ↦ (leviCivitaConnection J N).scalarCurvature y / 2) := by
  have : IsContMDiffRiemannianBundle J 2 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)
  exact ⟨hdim, fun y u v w ↦
    (leviCivitaConnection J N).curvatureTensor_eq_scalarCurvature_div_two_smul
      (isMetricCompatible_leviCivitaConnection J) hdim u v w⟩

omit [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
/-- Existence of an orthonormal `P`-basis `{e₁, e₂}` with `P e₁ = e₂, P e₂ = e₁` on any
2-dimensional almost paracomplex Riemannian manifold. -/
theorem exists_orthonormalPBasis_of_dim_two (hdim : Module.finrank ℝ F = 2) (y : N) :
    ∃ (e₁ e₂ : TangentSpace J y),
      Q.P y e₁ = e₂ ∧ Q.P y e₂ = e₁ ∧
      inner ℝ e₁ e₁ = 1 ∧ inner ℝ e₂ e₂ = 1 ∧ inner ℝ e₁ e₂ = 0 := by
  have hdimT : Module.finrank ℝ (TangentSpace J y) = 2 := hdim
  let Vp : Submodule ℝ (TangentSpace J y) := LinearMap.ker (Q.P y - LinearMap.id)
  let Vm : Submodule ℝ (TangentSpace J y) := LinearMap.ker (Q.P y + LinearMap.id)
  have hdisj : Disjoint Vp Vm := by
    rw [disjoint_iff]
    refine eq_bot_iff.mpr fun v hv ↦ ?_
    rcases Submodule.mem_inf.mp hv with ⟨hp, hm⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hp
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg] at hm
    have h2 : (2 : ℝ) • v = 0 := by
      rw [two_smul]
      calc v + v = v + (-v) := congrArg (v + ·) (hp.symm.trans hm)
        _ = 0 := add_neg_cancel _
    exact smul_eq_zero.mp h2 |>.resolve_left (by norm_num)
  have hsup : Vp ⊔ Vm = ⊤ := by
    refine eq_top_iff.mpr fun v _ ↦ Submodule.mem_sup.mpr ?_
    refine ⟨(1 / 2 : ℝ) • (v + Q.P y v), ?_, (1 / 2 : ℝ) • (v - Q.P y v), ?_, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
        map_smul, map_add, Q.P_apply_P, add_comm]
    · rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg,
        map_smul, map_sub, Q.P_apply_P, ← smul_neg]
      congr 1; abel
    · rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ v, smul_smul]; norm_num
  have hsum_dim : Module.finrank ℝ Vp + Module.finrank ℝ Vm = 2 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Vp Vm
    rw [hsup, hdisj.eq_bot, finrank_top, finrank_bot, add_zero, hdimT] at h
    exact h.symm
  have hVp_ne : Vp ≠ ⊥ := by
    intro hbot
    have hVm_top : Vm = ⊤ := by simpa [hbot] using hsup
    have hP_neg : ∀ v : TangentSpace J y, Q.P y v = -v := fun v ↦ by
      have hv : v ∈ Vm := by rw [hVm_top]; trivial
      rwa [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
        add_eq_zero_iff_eq_neg] at hv
    have htr : LinearMap.trace ℝ (TangentSpace J y) (Q.P y) = -2 := by
      have hPe : Q.P y = -LinearMap.id := LinearMap.ext hP_neg
      rw [hPe, map_neg, LinearMap.trace_id, hdimT]; norm_num
    rw [Q.trace_P y] at htr; norm_num at htr
  have hVm_ne : Vm ≠ ⊥ := by
    intro hbot
    have hVp_top : Vp = ⊤ := by simpa [hbot] using hsup
    have hP_pos : ∀ v : TangentSpace J y, Q.P y v = v := fun v ↦ by
      have hv : v ∈ Vp := by rw [hVp_top]; trivial
      rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
    have htr : LinearMap.trace ℝ (TangentSpace J y) (Q.P y) = 2 := by
      have hPe : Q.P y = LinearMap.id := LinearMap.ext hP_pos
      rw [hPe, LinearMap.trace_id, hdimT]; norm_num
    rw [Q.trace_P y] at htr; norm_num at htr
  obtain ⟨vp₀, hvp₀_mem, hvp₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVp_ne
  obtain ⟨vm₀, hvm₀_mem, hvm₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVm_ne
  have hvp_eq : Q.P y vp₀ = vp₀ := by
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hvp₀_mem
  have hvm_eq : Q.P y vm₀ = -vm₀ := by
    rwa [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
      add_eq_zero_iff_eq_neg] at hvm₀_mem
  let up : TangentSpace J y := ‖vp₀‖⁻¹ • vp₀
  let um : TangentSpace J y := ‖vm₀‖⁻¹ • vm₀
  have hup_norm : inner ℝ up up = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
    calc ‖vp₀‖⁻¹ * (‖vp₀‖⁻¹ * (‖vp₀‖ * ‖vp₀‖))
        = (‖vp₀‖⁻¹ * ‖vp₀‖) * (‖vp₀‖⁻¹ * ‖vp₀‖) := by ring
      _ = 1 := by simp [norm_ne_zero_iff.mpr hvp₀_ne]
  have hum_norm : inner ℝ um um = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
    calc ‖vm₀‖⁻¹ * (‖vm₀‖⁻¹ * (‖vm₀‖ * ‖vm₀‖))
        = (‖vm₀‖⁻¹ * ‖vm₀‖) * (‖vm₀‖⁻¹ * ‖vm₀‖) := by ring
      _ = 1 := by simp [norm_ne_zero_iff.mpr hvm₀_ne]
  have hup_P : Q.P y up = up := by simp [up, map_smul, hvp_eq]
  have hum_P : Q.P y um = -um := by simp [um, map_smul, hvm_eq]
  have hup_um : inner ℝ up um = 0 := by
    have h := Q.inner_P_P y up um
    rw [hup_P, hum_P, inner_neg_right] at h
    linarith
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c * c = 1 / 2 := by
    dsimp only [c]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hum_up : inner ℝ um up = 0 := by rw [real_inner_comm, hup_um]
  refine ⟨c • (up + um), c • (up - um), ?_, ?_, ?_, ?_, ?_⟩
  · simp [map_smul, map_add, hup_P, hum_P, sub_eq_add_neg]
  · simp [map_smul, map_sub, hup_P, hum_P, sub_neg_eq_add]
  · rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hc2,
      inner_add_left, inner_add_right, inner_add_right, hup_norm, hum_norm, hup_um, hum_up]
    ring
  · rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hc2,
      inner_sub_left, inner_sub_right, inner_sub_right, hup_norm, hum_norm, hup_um, hum_up]
    ring
  · rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hc2,
      inner_add_left, inner_sub_right, inner_sub_right, hup_norm, hum_norm, hup_um, hum_up]
    ring

/-- Every 2-dimensional almost paracomplex Riemannian manifold `(N, P, h)` belongs to the
Staikova–Gribachev class `W₁`, satisfying (`\eqref{FW1}`):
`F'(x', y', z') = ½ (h(x', y') θ'(z') + h(x', z') θ'(y')`
`+ h(x', P y') θ'^*(z') + h(x', P z') θ'^*(y'))`. -/
theorem tensorF_eq_W1_of_dim_two [T2Space N] (hdim : Module.finrank ℝ F = 2) (y : N)
    (u v w : TangentSpace J y) :
    Q.tensorF y u v w =
      (1 / 2 : ℝ) *
        (inner ℝ u v * Q.leeFormTheta y w + inner ℝ u w * Q.leeFormTheta y v +
          inner ℝ u (Q.P y v) * Q.leeFormThetaStar y w +
          inner ℝ u (Q.P y w) * Q.leeFormThetaStar y v) := by
  obtain ⟨e₁, e₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ := Q.exists_orthonormalPBasis_of_dim_two hdim y
  have he₂₁ : inner ℝ e₂ e₁ = 0 := by rw [real_inner_comm, he₁₂]
  have h12 : Q.tensorF y e₁ e₁ e₂ = 0 := by
    have h1 := Q.tensorF_P_P y e₁ e₁ e₂
    rw [hPe₁, hPe₂, Q.tensorF_symm_right y e₁ e₂ e₁] at h1
    linarith
  have h21 : Q.tensorF y e₂ e₁ e₂ = 0 := by
    have h1 := Q.tensorF_P_P y e₂ e₁ e₂
    rw [hPe₁, hPe₂, Q.tensorF_symm_right y e₂ e₂ e₁] at h1
    linarith
  have h122 : Q.tensorF y e₁ e₂ e₂ = -Q.tensorF y e₁ e₁ e₁ := by
    have h1 := Q.tensorF_P_P y e₁ e₁ e₁
    rwa [hPe₁] at h1
  have h211 : Q.tensorF y e₂ e₁ e₁ = -Q.tensorF y e₂ e₂ e₂ := by
    have h1 := Q.tensorF_P_P y e₂ e₂ e₂
    rwa [hPe₂] at h1
  have horth : Orthonormal ℝ ![e₁, e₂] := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · change Real.sqrt (inner ℝ e₁ e₁) = 1; rw [he₁₁, Real.sqrt_one]
      · change Real.sqrt (inner ℝ e₂ e₂) = 1; rw [he₂₂, Real.sqrt_one]
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact he₁₂
      · exact he₂₁
      · exact absurd rfl hij
  let bFin : OrthonormalBasis (Fin 2) ℝ (TangentSpace J y) :=
    OrthonormalBasis.mk horth
      (le_of_eq (horth.linearIndependent.span_eq_top_of_card_eq_finrank
        (by simp only [Fintype.card_fin]; exact hdim.symm)).symm)
  have hb0 : bFin 0 = e₁ := by simp [bFin]
  have hb1 : bFin 1 = e₂ := by simp [bFin]
  have hθ1 : Q.leeFormTheta y e₁ = Q.tensorF y e₁ e₁ e₁ := by
    rw [Q.leeFormTheta_eq_sum_of_orthonormalBasis y bFin e₁, Fin.sum_univ_two, hb0, hb1,
      Q.tensorF_symm_right y e₂ e₂ e₁, h21, add_zero]
  have hθ2 : Q.leeFormTheta y e₂ = Q.tensorF y e₂ e₂ e₂ := by
    rw [Q.leeFormTheta_eq_sum_of_orthonormalBasis y bFin e₂, Fin.sum_univ_two, hb0, hb1,
      h12, zero_add]
  have hθs1 : Q.leeFormThetaStar y e₁ = -Q.tensorF y e₂ e₂ e₂ := by
    rw [Q.leeFormThetaStar_eq_neg_leeFormTheta_P, hPe₁, hθ2]
  have hθs2 : Q.leeFormThetaStar y e₂ = -Q.tensorF y e₁ e₁ e₁ := by
    rw [Q.leeFormThetaStar_eq_neg_leeFormTheta_P, hPe₂, hθ1]
  have hbasis : ∀ (i j k : Fin 2),
      Q.tensorF y (bFin i) (bFin j) (bFin k) =
        (1 / 2 : ℝ) *
          (inner ℝ (bFin i) (bFin j) * Q.leeFormTheta y (bFin k) +
            inner ℝ (bFin i) (bFin k) * Q.leeFormTheta y (bFin j) +
            inner ℝ (bFin i) (Q.P y (bFin j)) * Q.leeFormThetaStar y (bFin k) +
            inner ℝ (bFin i) (Q.P y (bFin k)) * Q.leeFormThetaStar y (bFin j)) := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, hb0, hb1, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂, he₂₁,
        hθ1, hθ2, hθs1, hθs2, h12, h21, h122, h211,
        Q.tensorF_symm_right y e₁ e₂ e₁, Q.tensorF_symm_right y e₂ e₂ e₁]
      ring
  have hu := bFin.sum_repr' u
  have hv := bFin.sum_repr' v
  have hw := bFin.sum_repr' w
  conv_lhs => rw [← hu, ← hv, ← hw]
  conv_rhs => rw [← hu, ← hv, ← hw]
  simp only [Fin.sum_univ_two, tensorF_def, covDerivPOp_add_left, covDerivPOp_smul_left,
    covDerivPOp_add_right, covDerivPOp_smul_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, map_add, map_smul,
    Q.leeFormTheta_add, Q.leeFormTheta_smul, Q.leeFormThetaStar_add, Q.leeFormThetaStar_smul]
  have hb000 := hbasis 0 0 0
  have hb001 := hbasis 0 0 1
  have hb010 := hbasis 0 1 0
  have hb011 := hbasis 0 1 1
  have hb100 := hbasis 1 0 0
  have hb101 := hbasis 1 0 1
  have hb110 := hbasis 1 1 0
  have hb111 := hbasis 1 1 1
  simp only [tensorF_def] at hb000 hb001 hb010 hb011 hb100 hb101 hb110 hb111
  rw [hb000, hb001, hb010, hb011, hb100, hb101, hb110, hb111]
  simp only [real_inner_comm (bFin 1) (bFin 0)]
  ring

end Covariant

end AlmostParacomplexMetricStructure

/-! ### 2. Almost Paracontact Almost Paracomplex Riemannian Manifolds (Section 1.1) -/

section ApapR

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- An almost paracontact metric structure `(φ, ξ, η, g)` is an **almost paracontact almost
paracomplex Riemannian (apapR) structure** if `tr φ = 0` everywhere (`\eqref{str}`). -/
@[expose] def IsApapR (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M) : Prop :=
  ∀ x : M, LinearMap.trace ℝ (TangentSpace I x) (S.φ x) = 0

/-- A **3-dimensional apapR structure** is an apapR structure on a 3-dimensional Riemannian
manifold (`dim M = 3`). -/
@[expose] def IsApapR3 (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M) : Prop :=
  Module.finrank ℝ E = 3 ∧ IsApapR S

omit [FiniteDimensional ℝ E] in
/-- Associated pseudo-Riemannian metric `g̃(x, y) = g(x, φ y) + η(x) η(y)` of signature
`(n + 1, n)` on an apapR manifold. -/
@[expose] def assocMetric (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (u v : TangentSpace I x) : ℝ :=
  inner ℝ u (S.φ x v) + S.η x u * S.η x v

omit [FiniteDimensional ℝ E] in
theorem assocMetric_def (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (u v : TangentSpace I x) :
    assocMetric S x u v = inner ℝ u (S.φ x v) + S.η x u * S.η x v := rfl

omit [FiniteDimensional ℝ E] in
theorem assocMetric_comm (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (u v : TangentSpace I x) :
    assocMetric S x u v = assocMetric S x v u := by
  rw [assocMetric_def, assocMetric_def, S.inner_φ_right, S.inner_φ_right, S.inner_φ_comm, mul_comm]

omit [FiniteDimensional ℝ E] in
/-- Compatibility of the associated metric `g̃` with `(φ, ξ, η)`:
`g̃(φ u, φ v) = g̃(u, v) - η(u) η(v)` (Section 1.1). -/
theorem assocMetric_φ_φ (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (u v : TangentSpace I x) :
    assocMetric S x (S.φ x u) (S.φ x v) = assocMetric S x u v - S.η x u * S.η x v := by
  rw [assocMetric_def, assocMetric_def, S.φ_apply_φ, S.η_φ, zero_mul, add_zero,
    inner_sub_right, real_inner_smul_right, S.inner_ξ_right, S.η_φ, mul_zero, sub_zero,
    S.inner_φ_left]
  ring

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Fundamental `(0, 3)`-tensor `F(x, y, z) = g((∇_x φ) y, z)` of `(M, φ, ξ, η, g)`
(`\eqref{F=nfi}`). -/
@[expose] def tensorF (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) (w : TangentSpace I x) : ℝ :=
  inner ℝ (S.covDerivPhi X Y x) w

theorem tensorF_def (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (X Y : Π x : M, TangentSpace I x) (x : M) (w : TangentSpace I x) :
    tensorF S X Y x w = inner ℝ (S.covDerivPhi X Y x) w := rfl

/-- Pointwise fundamental `(0, 3)`-tensor `F_x(u, v, w)` via `FiberBundle.extend`. -/
@[expose] def tensorFPt (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (u v w : TangentSpace I x) : ℝ :=
  inner ℝ (S.covDerivPhi (FiberBundle.extend E u) (FiberBundle.extend E v) x) w

theorem tensorFPt_eq_tensorF [T2Space M]
    (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) (w : TangentSpace I x) :
    tensorFPt S x (X x) (Y x) w = tensorF S X Y x w := by
  obtain ⟨u₀, hu₀, hext⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E (Y x)
  obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
    (interior_mem_nhds.2 hu₀)
  let Y₁ : Π z : M, TangentSpace I z := (ρ : M → ℝ) • FiberBundle.extend E (Y x)
  have hY₁ : CMDiff ∞ (T% Y₁) :=
    (ρ.contMDiff.of_le ENat.LEInfty.out).contMDiffOn.smul_section_of_tsupport
      isOpen_interior hρ (hext.mono interior_subset)
  have hY₁x : Y₁ x = Y x := by simp [Y₁]
  have hev : ∀ᶠ z in nhds x, Y₁ z = FiberBundle.extend E (Y x) z := by
    filter_upwards [ρ.eventuallyEq_one] with z hz
    simp [Y₁, hz]
  have hevφ : ∀ᶠ z in nhds x, S.φ z (Y₁ z) = S.φ z (FiberBundle.extend E (Y x) z) :=
    hev.mono fun z hz ↦ by rw [hz]
  have hcov_eq : S.covDerivPhi (FiberBundle.extend E (X x)) (FiberBundle.extend E (Y x)) x =
      S.covDerivPhi X Y₁ x := by
    simp only [TauCeti.Manifold.AlmostParacontactMetricStructure.covDerivPhi_def,
      FiberBundle.extend_apply_self]
    have hc := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
    have hcd1 := hc.congr_of_eventuallyEq
      (S.mdifferentiableAt_φ_apply hY₁ x)
      ((S.mdifferentiableAt_φ_apply hY₁ x).congr_of_eventuallyEq
        (hevφ.mono fun z hz ↦ congrArg (TotalSpace.mk' E z) hz.symm))
      Filter.univ_mem hevφ
    have hcd2 := hc.congr_of_eventuallyEq
      (hY₁.mdifferentiableAt (x := x) (by simp))
      ((hY₁.mdifferentiableAt (x := x) (by simp)).congr_of_eventuallyEq
        (hev.mono fun z hz ↦ congrArg (TotalSpace.mk' E z) hz.symm))
      Filter.univ_mem hev
    rw [hcd1, hcd2]
  rw [tensorFPt, hcov_eq]
  let φCLM : Π z : M, TangentSpace I z →L[ℝ] TangentSpace I z :=
    fun z ↦ (S.φ z).toContinuousLinearMap
  have hφCLM : CMDiff ∞ (fun z : M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) z (φCLM z)) :=
    (TauCeti.Manifold.contMDiff_hom_iff φCLM).mpr fun s hs ↦ S.contMDiff_φ_apply hs
  have hφd := (hφCLM.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have h1 : ((leviCivitaConnection I M).hom (leviCivitaConnection I M) φCLM x (X x)) (Y₁ x) =
      S.covDerivPhi X Y₁ x :=
    CovariantDerivative.hom_apply (leviCivitaConnection I M) (leviCivitaConnection I M)
      hφd (hY₁.mdifferentiableAt (x := x) (by simp)) (X x)
  have h2 : ((leviCivitaConnection I M).hom (leviCivitaConnection I M) φCLM x (X x)) (Y x) =
      S.covDerivPhi X Y x :=
    CovariantDerivative.hom_apply (leviCivitaConnection I M) (leviCivitaConnection I M)
      hφd (hY.mdifferentiableAt (x := x) (by simp)) (X x)
  simp only [tensorF_def]
  congr 1
  rw [← h1, ← h2, hY₁x]

/-- Symmetry of `F` in its last two arguments: `F(x, y, z) = F(x, z, y)` (`\eqref{F-prop}`). -/
theorem tensorFPt_symm_right [T2Space M]
    (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (u v w : TangentSpace I x) :
    tensorFPt S x u v w = tensorFPt S x u w v := by
  obtain ⟨X, -, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, hZw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  rw [← hXu, ← hYv, ← hZw, tensorFPt_eq_tensorF S X hY x (Z x),
    tensorFPt_eq_tensorF S X hZ x (Y x), tensorF_def, tensorF_def,
    S.covDerivPhi_def, S.covDerivPhi_def, inner_sub_left, inner_sub_left,
    S.inner_φ_left, S.inner_φ_left]
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have h1 := hmc.mvfderiv_inner_eq X (S.mdifferentiableAt_φ_apply hY x)
    (hZ.mdifferentiableAt (by simp))
  have h2 := hmc.mvfderiv_inner_eq X (hY.mdifferentiableAt (by simp))
    (S.mdifferentiableAt_φ_apply hZ x)
  rw [show (fun z ↦ inner ℝ (S.φ z (Y z)) (Z z)) = fun z ↦ inner ℝ (Y z) (S.φ z (Z z)) from
    funext fun z ↦ S.inner_φ_left z (Y z) (Z z)] at h1
  dsimp only at h1 h2
  rw [h1] at h2
  linarith [real_inner_comm (S.φ x (Y x)) (leviCivitaConnection I M Z x (X x)),
    real_inner_comm (Y x) (leviCivitaConnection I M (fun z ↦ S.φ z (Z z)) x (X x))]

/-- Second fundamental identity (`\eqref{F-prop}`):
`F(x, y, z) = -F(x, φ y, φ z) + η(y) F(x, ξ, z) + η(z) F(x, y, ξ)`. -/
theorem tensorFPt_eq_neg_φ_φ [T2Space M]
    (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (u v w : TangentSpace I x) :
    tensorFPt S x u v w =
      -tensorFPt S x u (S.φ x v) (S.φ x w) +
        S.η x v * tensorFPt S x u (S.ξ x) w +
        S.η x w * tensorFPt S x u v (S.ξ x) := by
  obtain ⟨X, -, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, -, hZw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hφY : CMDiff ∞ (T% fun z ↦ S.φ z (Y z)) := S.contMDiff_φ_apply hY
  have hξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ
  rw [← hXu, ← hYv, ← hZw, tensorFPt_eq_tensorF S X hφY x (S.φ x (Z x)),
    tensorFPt_eq_tensorF S X hξ x (Z x),
    tensorFPt_eq_tensorF S X hY x (S.ξ x), tensorFPt_eq_tensorF S X hY x (Z x)]
  simp only [tensorF_def, S.covDerivPhi_def,
    show (fun z ↦ S.φ z (S.φ z (Y z))) = Y - (fun z ↦ S.η z (Y z)) • S.ξ from
      funext fun z ↦ S.φ_apply_φ z (Y z)]
  have hηYd := S.mdifferentiableAt_η_apply hY x
  have hYd := hY.mdifferentiableAt (x := x) (by simp)
  have hξd := S.mdifferentiableAt_ξ x
  have hc := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  rw [hc.sub hYd (hηYd.smul_section hξd) (Set.mem_univ x), sub_apply,
    (leviCivitaConnection I M).covariantDerivative_smul_section_apply hηYd hξd (X x),
    show (fun z ↦ S.φ z (S.ξ z)) = 0 from funext fun z ↦ S.φ_ξ z,
    hc.zero (Set.mem_univ x), zero_apply, zero_sub]
  simp only [map_sub, map_add, map_smul, S.φ_apply_φ, S.φ_ξ, smul_zero, sub_zero,
    inner_sub_left, inner_add_left, inner_neg_left, inner_zero_left, real_inner_smul_left,
    S.inner_φ_right, S.inner_ξ_left, S.inner_ξ_right, S.η_φ]
  ring

/-- Pointwise representation of `tensorFPt` via the induced connection on `End(TM)`. -/
theorem tensorFPt_eq_inner_hom [T2Space M]
    (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (u v w : TangentSpace I x) :
    tensorFPt S x u v w =
      inner ℝ (((leviCivitaConnection I M).hom (leviCivitaConnection I M)
        (fun z ↦ (S.φ z).toContinuousLinearMap) x u) v) w := by
  obtain ⟨X, -, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  let φCLM : Π z : M, TangentSpace I z →L[ℝ] TangentSpace I z :=
    fun z ↦ (S.φ z).toContinuousLinearMap
  have hφCLM : CMDiff ∞ (fun z : M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y) z (φCLM z)) :=
    (TauCeti.Manifold.contMDiff_hom_iff φCLM).mpr fun s hs ↦ S.contMDiff_φ_apply hs
  have hhom : ((leviCivitaConnection I M).hom (leviCivitaConnection I M) φCLM x (X x)) (Y x) =
      S.covDerivPhi X Y x :=
    CovariantDerivative.hom_apply (leviCivitaConnection I M) (leviCivitaConnection I M)
      ((hφCLM.contMDiffAt (x := x)).mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (x := x) (by simp)) (X x)
  rw [← hXu, ← hYv, tensorFPt_eq_tensorF S X hY x w, tensorF_def, ← hhom]

/-- Lee form `θ(z) = g^{ij} F(e_i, e_j, z)` (`i, j = 1, …, 2n` on `ker η` in `{ξ; e_i}`,
equivalently `(∑_a F(b_a, b_a, z)) - F(ξ, ξ, z)` in any orthonormal basis `b` of `T_x M`,
`\eqref{t}`). -/
@[expose] def leeFormTheta3 (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (w : TangentSpace I x) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  (∑ i, tensorFPt S x (b i) (b i) w) - tensorFPt S x (S.ξ x) (S.ξ x) w

theorem leeFormTheta3_def (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (w : TangentSpace I x) :
    leeFormTheta3 S x w =
      (∑ i, tensorFPt S x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
        (stdOrthonormalBasis ℝ (TangentSpace I x) i) w) -
        tensorFPt S x (S.ξ x) (S.ξ x) w := rfl

/-- Associated Lee form `θ^*(z) = ∑_i F(e_i, φ e_i, z)` (`\eqref{t}`). -/
@[expose] def leeFormThetaStar3 (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (w : TangentSpace I x) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ i, tensorFPt S x (b i) (S.φ x (b i)) w

theorem leeFormThetaStar3_def (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (w : TangentSpace I x) :
    leeFormThetaStar3 S x w =
      ∑ i, tensorFPt S x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
        (S.φ x (stdOrthonormalBasis ℝ (TangentSpace I x) i)) w := rfl

/-- Lee form `ω(z) = F(ξ, ξ, z)` (`\eqref{t}`). -/
@[expose] def leeFormOmega (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (w : TangentSpace I x) : ℝ :=
  tensorFPt S x (S.ξ x) (S.ξ x) w

theorem leeFormOmega_def (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (w : TangentSpace I x) :
    leeFormOmega S x w = tensorFPt S x (S.ξ x) (S.ξ x) w := rfl

private theorem sum_tensorFPt_orthonormalBasis_eq [T2Space M]
    (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (L : TangentSpace I x →ₗ[ℝ] TangentSpace I x) (w : TangentSpace I x) :
    ∑ i, tensorFPt S x (stdOrthonormalBasis ℝ (TangentSpace I x) i)
      (L (stdOrthonormalBasis ℝ (TangentSpace I x) i)) w =
      ∑ j, tensorFPt S x (b j) (L (b j)) w := by
  let D := (leviCivitaConnection I M).hom (leviCivitaConnection I M)
    (fun z ↦ (S.φ z).toContinuousLinearMap) x
  have h1 : ∀ u v, tensorFPt S x u (L v) w = inner ℝ ((D u) (L v)) w :=
    fun u v ↦ tensorFPt_eq_inner_hom S x u (L v) w
  exact (Finset.sum_congr rfl fun i _ ↦ h1 _ _).trans
    ((sum_orthonormalBasis_bilin_eq b
      { toFun := fun u ↦
          { toFun := fun v ↦ inner ℝ ((D u) (L v)) w
            map_add' := fun a c ↦ by simp [map_add, inner_add_left]
            map_smul' := fun r a ↦ by simp [map_smul, real_inner_smul_left] }
        map_add' := fun a c ↦ by ext; simp [map_add, inner_add_left]
        map_smul' := fun r a ↦ by ext; simp [map_smul, real_inner_smul_left] }).trans
      (Finset.sum_congr rfl fun j _ ↦ (h1 _ _).symm))

theorem leeFormTheta3_eq_sum_of_orthonormalBasis [T2Space M]
    (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    leeFormTheta3 S x w =
      (∑ i, tensorFPt S x (b i) (b i) w) - tensorFPt S x (S.ξ x) (S.ξ x) w := by
  have h := sum_tensorFPt_orthonormalBasis_eq S x b LinearMap.id w
  dsimp only [LinearMap.id_apply] at h
  rw [leeFormTheta3_def, h]

theorem leeFormThetaStar3_eq_sum_of_orthonormalBasis [T2Space M]
    (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (w : TangentSpace I x) :
    leeFormThetaStar3 S x w = ∑ i, tensorFPt S x (b i) (S.φ x (b i)) w :=
  sum_tensorFPt_orthonormalBasis_eq S x b (S.φ x) w

/-- An orthonormal `φ`-basis `{e₀, e₁, e₂}` of `T_x M` in dimension 3 (`\eqref{fbasis}`). -/
structure PhiBasis3 (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M) (x : M) where
  /-- The three basis vectors `e₀, e₁, e₂`. -/
  e : Fin 3 → TangentSpace I x
  /-- `e₀ = ξ_x`. -/
  e0_eq_ξ : e 0 = S.ξ x
  /-- `φ e₁ = e₂`. -/
  φ_e1 : S.φ x (e 1) = e 2
  /-- `φ e₂ = e₁`. -/
  φ_e2 : S.φ x (e 2) = e 1
  /-- Orthonormality `g(e_i, e_j) = δ_{ij}`. -/
  orthonormal : Orthonormal ℝ e

namespace PhiBasis3
variable {S : TauCeti.Manifold.AlmostParacontactMetricStructure I M} {x : M} (b : PhiBasis3 S x)
omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp] theorem φ_e0 : S.φ x (b.e 0) = 0 := by rw [b.e0_eq_ξ, S.φ_ξ]
omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp] theorem η_e0 : S.η x (b.e 0) = 1 := by rw [b.e0_eq_ξ, S.η_ξ]
omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp] theorem η_e1 : S.η x (b.e 1) = 0 := by rw [← b.φ_e2, S.η_φ]
omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp] theorem η_e2 : S.η x (b.e 2) = 0 := by rw [← b.φ_e1, S.η_φ]
omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp] theorem norm_e (i : Fin 3) : ‖b.e i‖ = 1 := b.orthonormal.1 i
omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem inner_self (i : Fin 3) : inner ℝ (b.e i) (b.e i) = 1 := by
  rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem inner_ne {i j : Fin 3} (h : i ≠ j) : inner ℝ (b.e i) (b.e j) = 0 := b.orthonormal.2 h
omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The `OrthonormalBasis (Fin 3) ℝ (TangentSpace I x)` associated with a `PhiBasis3`. -/
@[expose] noncomputable def toOrthonormalBasis (hdim : Module.finrank ℝ E = 3) :
    OrthonormalBasis (Fin 3) ℝ (TangentSpace I x) :=
  OrthonormalBasis.mk b.orthonormal
    (le_of_eq (b.orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank
      (by simp only [Fintype.card_fin]; exact hdim.symm)).symm)
omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
@[simp] theorem toOrthonormalBasis_apply (hdim : Module.finrank ℝ E = 3) (i : Fin 3) :
    b.toOrthonormalBasis hdim i = b.e i := by simp [PhiBasis3.toOrthonormalBasis]
omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Coordinate `u^i = g(u, e_i)` of a tangent vector `u` in the `φ`-basis. -/
@[expose] def coord (u : TangentSpace I x) (i : Fin 3) : ℝ := inner ℝ u (b.e i)
omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem coord_def (u : TangentSpace I x) (i : Fin 3) : b.coord u i = inner ℝ u (b.e i) := rfl
end PhiBasis3

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Existence of a 3-dimensional orthonormal `φ`-basis `{e₀, e₁, e₂}` at any point of a
3-dimensional apapR manifold. -/
theorem exists_phiBasis3 {S : TauCeti.Manifold.AlmostParacontactMetricStructure I M}
    (hS : IsApapR3 S) (x : M) : Nonempty (PhiBasis3 S x) := by
  have hdimT : Module.finrank ℝ (TangentSpace I x) = 3 := hS.1
  let Hker : Submodule ℝ (TangentSpace I x) := LinearMap.ker (S.η x)
  have hHdim : Module.finrank ℝ Hker = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker (S.η x)
    have hr : Module.finrank ℝ (LinearMap.range (S.η x)) = 1 := by
      refine le_antisymm (by simpa using Submodule.finrank_le (LinearMap.range (S.η x))) ?_
      refine Submodule.one_le_finrank_iff.mpr fun hbot ↦ (one_ne_zero : (1 : ℝ) ≠ 0) ?_
      rw [← S.η_ξ x]
      exact (Submodule.mem_bot ℝ).mp (hbot ▸ LinearMap.mem_range_self (S.η x) (S.ξ x))
    change Module.finrank ℝ (LinearMap.range (S.η x)) + Module.finrank ℝ Hker =
      Module.finrank ℝ (TangentSpace I x) at h
    omega
  let P₀ : Hker →ₗ[ℝ] Hker := (S.φ x).restrict fun v hv ↦ by rw [LinearMap.mem_ker, S.η_φ]
  have hP₀2 : ∀ v : Hker, P₀ (P₀ v) = v := fun v ↦ by
    ext; simp [P₀, S.φ_apply_φ, LinearMap.mem_ker.mp v.2]
  let Vp : Submodule ℝ Hker := LinearMap.ker (P₀ - LinearMap.id)
  let Vm : Submodule ℝ Hker := LinearMap.ker (P₀ + LinearMap.id)
  have hsup : Vp ⊔ Vm = ⊤ := by
    refine eq_top_iff.mpr fun v _ ↦ Submodule.mem_sup.mpr ?_
    refine ⟨(1 / 2 : ℝ) • (v + P₀ v), ?_, (1 / 2 : ℝ) • (v - P₀ v), ?_, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
        map_smul, map_add, hP₀2, add_comm]
    · rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg,
        map_smul, map_sub, hP₀2, ← smul_neg]
      congr 1; abel
    · rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ v, smul_smul]; norm_num
  let bH := Module.finBasis ℝ Hker
  let v3 : Fin 3 → TangentSpace I x := fun i ↦ match i with
    | 0 => S.ξ x | 1 => (bH ⟨0, by omega⟩).1 | 2 => (bH ⟨1, by omega⟩).1
  have hli : LinearIndependent ℝ v3 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg; rw [Fin.sum_univ_three] at hg; dsimp only [v3] at hg
    have hηg := congrArg (S.η x) hg
    simp only [map_add, map_smul, map_zero, S.η_ξ, LinearMap.mem_ker.mp (bH ⟨0, by omega⟩).2,
      LinearMap.mem_ker.mp (bH ⟨1, by omega⟩).2, smul_eq_mul, mul_one, mul_zero, add_zero] at hηg
    rw [hηg, zero_smul, zero_add] at hg
    let fH : Fin (Module.finrank ℝ Hker) → ℝ := fun i ↦ if i.1 = 0 then g 1 else g 2
    have hlin := Fintype.linearIndependent_iff.mp bH.linearIndependent fH (by
      rw [(Fin.sum_congr' (fun i ↦ fH i • bH i) hHdim.symm).symm, Fin.sum_univ_two]
      exact Subtype.ext hg)
    intro i; fin_cases i
    · exact hηg
    · simpa [fH] using hlin ⟨0, by omega⟩
    · simpa [fH] using hlin ⟨1, by omega⟩
  let b3 : Module.Basis (Fin 3) ℝ (TangentSpace I x) := Module.Basis.mk hli
    (le_of_eq (hli.span_eq_top_of_card_eq_finrank (by simpa using hdimT.symm)).symm)
  have hb3_0 : b3 0 = S.ξ x := Module.Basis.mk_apply _ _ 0
  have hb3_1 : b3 1 = (bH ⟨0, by omega⟩).1 := Module.Basis.mk_apply _ _ 1
  have hb3_2 : b3 2 = (bH ⟨1, by omega⟩).1 := Module.Basis.mk_apply _ _ 2
  have htr_eq (c : ℝ) (hφc : ∀ u : Hker, S.φ x u.1 = c • u.1) : False := by
    have htr : LinearMap.trace ℝ (TangentSpace I x) (S.φ x) = 2 * c := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b3, Matrix.trace, Fin.sum_univ_three]
      simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hb3_0, hb3_1, hb3_2,
        S.φ_ξ, hφc, map_zero, map_smul, Finsupp.coe_zero, Finsupp.coe_smul, Pi.zero_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [← hb3_1, ← hb3_2]
      simp only [Module.Basis.repr_self, Finsupp.single_eq_same]; ring
    rw [hS.2 x] at htr
    rcases (mul_eq_zero.mp htr.symm) with h2 | hc
    · norm_num at h2
    · subst hc
      have hu := hφc (bH ⟨0, by omega⟩)
      have hsq := S.φ_apply_φ x (bH ⟨0, by omega⟩).1
      rw [hu, zero_smul, map_zero, LinearMap.mem_ker.mp (bH ⟨0, by omega⟩).2, zero_smul,
        sub_zero] at hsq
      exact bH.ne_zero ⟨0, by omega⟩ (Subtype.ext hsq.symm)
  have hVp_ne : Vp ≠ ⊥ := fun hbot ↦ htr_eq (-1) fun u ↦ by
    have hu : u ∈ Vm := by rw [show Vm = ⊤ by simpa [hbot] using hsup]; trivial
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg] at hu
    simpa [P₀] using congrArg Subtype.val hu
  have hVm_ne : Vm ≠ ⊥ := fun hbot ↦ htr_eq 1 fun u ↦ by
    have hu : u ∈ Vp := by rw [show Vp = ⊤ by simpa [hbot] using hsup]; trivial
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hu
    simpa [P₀] using congrArg Subtype.val hu
  obtain ⟨vp₀, hvp₀_mem, hvp₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVp_ne
  obtain ⟨vm₀, hvm₀_mem, hvm₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVm_ne
  have hvp_eq : S.φ x vp₀.1 = vp₀.1 := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hvp₀_mem
    exact congrArg Subtype.val hvp₀_mem
  have hvm_eq : S.φ x vm₀.1 = -vm₀.1 := by
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
      add_eq_zero_iff_eq_neg] at hvm₀_mem
    exact congrArg Subtype.val hvm₀_mem
  have hvp1_ne : vp₀.1 ≠ 0 := fun h ↦ hvp₀_ne (Subtype.ext h)
  have hvm1_ne : vm₀.1 ≠ 0 := fun h ↦ hvm₀_ne (Subtype.ext h)
  let up : TangentSpace I x := ‖vp₀.1‖⁻¹ • vp₀.1
  let um : TangentSpace I x := ‖vm₀.1‖⁻¹ • vm₀.1
  have hup_norm : inner ℝ up up = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
    calc ‖vp₀.1‖⁻¹ * (‖vp₀.1‖⁻¹ * (‖vp₀.1‖ * ‖vp₀.1‖))
        = (‖vp₀.1‖⁻¹ * ‖vp₀.1‖) * (‖vp₀.1‖⁻¹ * ‖vp₀.1‖) := by ring
      _ = 1 := by simp [norm_ne_zero_iff.mpr hvp1_ne]
  have hum_norm : inner ℝ um um = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
    calc ‖vm₀.1‖⁻¹ * (‖vm₀.1‖⁻¹ * (‖vm₀.1‖ * ‖vm₀.1‖))
        = (‖vm₀.1‖⁻¹ * ‖vm₀.1‖) * (‖vm₀.1‖⁻¹ * ‖vm₀.1‖) := by ring
      _ = 1 := by simp [norm_ne_zero_iff.mpr hvm1_ne]
  have hup_φ : S.φ x up = up := by simp [up, map_smul, hvp_eq]
  have hum_φ : S.φ x um = -um := by simp [um, map_smul, hvm_eq]
  have hup_η : S.η x up = 0 := by simp [up, map_smul, LinearMap.mem_ker.mp vp₀.2]
  have hum_η : S.η x um = 0 := by simp [um, map_smul, LinearMap.mem_ker.mp vm₀.2]
  have hup_um : inner ℝ up um = 0 := by
    have h := S.inner_φ_φ' x up um
    rw [hup_φ, hum_φ, hup_η, zero_mul, sub_zero, inner_neg_right] at h
    linarith
  have hum_up : inner ℝ um up = 0 := by rw [real_inner_comm, hup_um]
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c * c = 1 / 2 := by
    simp only [c, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  let e1 : TangentSpace I x := c • (up + um)
  let e2 : TangentSpace I x := c • (up - um)
  have he11 : inner ℝ e1 e1 = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hc2,
      inner_add_left, inner_add_right, inner_add_right, hup_norm, hum_norm, hup_um, hum_up]
    ring
  have he22 : inner ℝ e2 e2 = 1 := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hc2,
      inner_sub_left, inner_sub_right, inner_sub_right, hup_norm, hum_norm, hup_um, hum_up]
    ring
  have he12 : inner ℝ e1 e2 = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hc2,
      inner_add_left, inner_sub_right, inner_sub_right, hup_norm, hum_norm, hup_um, hum_up]
    ring
  have he21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, he12]
  have he01 : inner ℝ (S.ξ x) e1 = 0 := by
    rw [S.inner_ξ_left]
    simp [e1, map_smul, map_add, hup_η, hum_η]
  have he02 : inner ℝ (S.ξ x) e2 = 0 := by
    rw [S.inner_ξ_left]
    simp [e2, map_smul, map_sub, hup_η, hum_η]
  have he10 : inner ℝ e1 (S.ξ x) = 0 := by rw [real_inner_comm, he01]
  have he20 : inner ℝ e2 (S.ξ x) = 0 := by rw [real_inner_comm, he02]
  refine ⟨{
    e := ![S.ξ x, e1, e2]
    e0_eq_ξ := rfl
    φ_e1 := by simp [e1, e2, map_smul, map_add, hup_φ, hum_φ, sub_eq_add_neg]
    φ_e2 := by simp [e1, e2, map_smul, map_sub, hup_φ, hum_φ, sub_neg_eq_add]
    orthonormal := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · fin_cases i
        · change Real.sqrt (inner ℝ (S.ξ x) (S.ξ x)) = 1; rw [S.inner_ξ_ξ, Real.sqrt_one]
        · change Real.sqrt (inner ℝ e1 e1) = 1; rw [he11, Real.sqrt_one]
        · change Real.sqrt (inner ℝ e2 e2) = 1; rw [he22, Real.sqrt_one]
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact he01
        · exact he02
        · exact he10
        · exact absurd rfl hij
        · exact he12
        · exact he20
        · exact he21
        · exact absurd rfl hij
  }⟩

/-! ### 3. 3D Component Identities and 11-Class Decomposition (`\eqref{t3}`, `\eqref{Fi3}`) -/

section Dim3

variable (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)

/-- Component `F_{ijk} = F(e_i, e_j, e_k)` with respect to a 3D `φ`-basis. -/
@[expose] def fComp {x : M} (b : PhiBasis3 S x) (i j k : Fin 3) : ℝ :=
  tensorFPt S x (b.e i) (b.e j) (b.e k)

theorem fComp_def {x : M} (b : PhiBasis3 S x) (i j k : Fin 3) :
    fComp S b i j k = tensorFPt S x (b.e i) (b.e j) (b.e k) := rfl

theorem fComp_000 [T2Space M] {x : M} (b : PhiBasis3 S x) : fComp S b 0 0 0 = 0 := by
  have h := tensorFPt_eq_neg_φ_φ S x (b.e 0) (b.e 0) (b.e 0)
  have h0 : tensorFPt S x (b.e 0) 0 0 = 0 := by simp [tensorFPt_eq_inner_hom]
  rw [b.φ_e0, b.η_e0, one_mul, b.e0_eq_ξ] at h
  rw [b.e0_eq_ξ] at h0; linarith [show fComp S b 0 0 0 = tensorFPt S x (S.ξ x) (S.ξ x) (S.ξ x)
    by rw [fComp, b.e0_eq_ξ]]

theorem fComp_100 [T2Space M] {x : M} (b : PhiBasis3 S x) : fComp S b 1 0 0 = 0 := by
  have h := tensorFPt_eq_neg_φ_φ S x (b.e 1) (b.e 0) (b.e 0)
  have h0 : tensorFPt S x (b.e 1) 0 0 = 0 := by simp [tensorFPt_eq_inner_hom]
  rw [b.φ_e0, b.η_e0, one_mul, b.e0_eq_ξ, h0, neg_zero, zero_add] at h
  linarith [show fComp S b 1 0 0 = tensorFPt S x (b.e 1) (S.ξ x) (S.ξ x) by rw [fComp, b.e0_eq_ξ]]

theorem fComp_200 [T2Space M] {x : M} (b : PhiBasis3 S x) : fComp S b 2 0 0 = 0 := by
  have h := tensorFPt_eq_neg_φ_φ S x (b.e 2) (b.e 0) (b.e 0)
  have h0 : tensorFPt S x (b.e 2) 0 0 = 0 := by simp [tensorFPt_eq_inner_hom]
  rw [b.φ_e0, b.η_e0, one_mul, b.e0_eq_ξ, h0, neg_zero, zero_add] at h
  linarith [show fComp S b 2 0 0 = tensorFPt S x (b.e 2) (S.ξ x) (S.ξ x) by rw [fComp, b.e0_eq_ξ]]

theorem fComp_112_eq_neg_111 [T2Space M] {x : M} (b : PhiBasis3 S x) :
    fComp S b 1 2 2 = -fComp S b 1 1 1 := by
  have h := tensorFPt_eq_neg_φ_φ S x (b.e 1) (b.e 1) (b.e 1)
  simp only [b.φ_e1, b.η_e1, zero_mul, add_zero] at h
  linarith [show fComp S b 1 1 1 = tensorFPt S x (b.e 1) (b.e 1) (b.e 1) from rfl,
    show fComp S b 1 2 2 = tensorFPt S x (b.e 1) (b.e 2) (b.e 2) from rfl]

theorem fComp_211_eq_neg_222 [T2Space M] {x : M} (b : PhiBasis3 S x) :
    fComp S b 2 1 1 = -fComp S b 2 2 2 := by
  have h := tensorFPt_eq_neg_φ_φ S x (b.e 2) (b.e 2) (b.e 2)
  simp only [b.φ_e2, b.η_e2, zero_mul, add_zero] at h
  linarith [show fComp S b 2 2 2 = tensorFPt S x (b.e 2) (b.e 2) (b.e 2) from rfl,
    show fComp S b 2 1 1 = tensorFPt S x (b.e 2) (b.e 1) (b.e 1) from rfl]

theorem fComp_112_eq_zero [T2Space M] {x : M} (b : PhiBasis3 S x) : fComp S b 1 1 2 = 0 := by
  have h := tensorFPt_eq_neg_φ_φ S x (b.e 1) (b.e 1) (b.e 2)
  simp only [b.φ_e1, b.φ_e2, b.η_e1, b.η_e2, zero_mul, add_zero] at h
  rw [tensorFPt_symm_right S x (b.e 1) (b.e 2) (b.e 1)] at h
  linarith [show fComp S b 1 1 2 = tensorFPt S x (b.e 1) (b.e 1) (b.e 2) from rfl]

theorem fComp_212_eq_zero [T2Space M] {x : M} (b : PhiBasis3 S x) : fComp S b 2 1 2 = 0 := by
  have h := tensorFPt_eq_neg_φ_φ S x (b.e 2) (b.e 1) (b.e 2)
  simp only [b.φ_e1, b.φ_e2, b.η_e1, b.η_e2, zero_mul, add_zero] at h
  rw [tensorFPt_symm_right S x (b.e 2) (b.e 2) (b.e 1)] at h
  linarith [show fComp S b 2 1 2 = tensorFPt S x (b.e 2) (b.e 1) (b.e 2) from rfl]

theorem fComp_012_eq_zero [T2Space M] {x : M} (b : PhiBasis3 S x) : fComp S b 0 1 2 = 0 := by
  have h := tensorFPt_eq_neg_φ_φ S x (b.e 0) (b.e 1) (b.e 2)
  simp only [b.φ_e1, b.φ_e2, b.η_e1, b.η_e2, zero_mul, add_zero] at h
  rw [tensorFPt_symm_right S x (b.e 0) (b.e 2) (b.e 1)] at h
  linarith [show fComp S b 0 1 2 = tensorFPt S x (b.e 0) (b.e 1) (b.e 2) from rfl]

theorem fComp_022_eq_neg_011 [T2Space M] {x : M} (b : PhiBasis3 S x) :
    fComp S b 0 2 2 = -fComp S b 0 1 1 := by
  have h := tensorFPt_eq_neg_φ_φ S x (b.e 0) (b.e 1) (b.e 1)
  simp only [b.φ_e1, b.η_e1, zero_mul, add_zero] at h
  linarith [show fComp S b 0 1 1 = tensorFPt S x (b.e 0) (b.e 1) (b.e 1) from rfl,
    show fComp S b 0 2 2 = tensorFPt S x (b.e 0) (b.e 2) (b.e 2) from rfl]

/-- Component identities `\eqref{t3}` for the Lee forms `θ, θ^*, ω` in any 3D `φ`-basis. -/
theorem leeForms_phiBasis3 [T2Space M] (hdim : Module.finrank ℝ E = 3) {x : M}
    (b : PhiBasis3 S x) :
    leeFormTheta3 S x (b.e 0) = fComp S b 1 1 0 + fComp S b 2 2 0 ∧
    leeFormTheta3 S x (b.e 1) = fComp S b 1 1 1 ∧
    leeFormTheta3 S x (b.e 2) = fComp S b 2 2 2 ∧
    leeFormThetaStar3 S x (b.e 0) = fComp S b 1 2 0 + fComp S b 2 1 0 ∧
    leeFormThetaStar3 S x (b.e 1) = -leeFormTheta3 S x (b.e 2) ∧
    leeFormThetaStar3 S x (b.e 2) = -leeFormTheta3 S x (b.e 1) ∧
    leeFormOmega S x (b.e 0) = 0 ∧
    leeFormOmega S x (b.e 1) = fComp S b 0 0 1 ∧
    leeFormOmega S x (b.e 2) = fComp S b 0 0 2 := by
  have hθ : ∀ k : Fin 3, leeFormTheta3 S x (b.e k) = fComp S b 1 1 k + fComp S b 2 2 k := fun k ↦ by
    rw [leeFormTheta3_eq_sum_of_orthonormalBasis S x (b.toOrthonormalBasis hdim),
      Fin.sum_univ_three]
    simp only [b.toOrthonormalBasis_apply]
    rw [← b.e0_eq_ξ]; simp only [← fComp_def]; ring
  have hθs : ∀ k : Fin 3, leeFormThetaStar3 S x (b.e k) =
      fComp S b 1 2 k + fComp S b 2 1 k := fun k ↦ by
    rw [leeFormThetaStar3_eq_sum_of_orthonormalBasis S x (b.toOrthonormalBasis hdim),
      Fin.sum_univ_three]
    simp only [b.toOrthonormalBasis_apply, b.φ_e0, b.φ_e1, b.φ_e2]
    have h0 : tensorFPt S x (b.e 0) 0 (b.e k) = 0 := by simp [tensorFPt_eq_inner_hom]
    rw [h0, zero_add]; rfl
  have h221 : fComp S b 2 2 1 = 0 :=
    (tensorFPt_symm_right S x (b.e 2) (b.e 2) (b.e 1)).trans (fComp_212_eq_zero S b)
  have h121 : fComp S b 1 2 1 = 0 :=
    (tensorFPt_symm_right S x (b.e 1) (b.e 2) (b.e 1)).trans (fComp_112_eq_zero S b)
  refine ⟨hθ 0, ?_, ?_, hθs 0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hθ 1, h221, add_zero]
  · rw [hθ 2, fComp_112_eq_zero S b, zero_add]
  · rw [hθs 1, hθ 2, fComp_112_eq_zero S b, h121, fComp_211_eq_neg_222 S b]; ring
  · rw [hθs 2, hθ 1, h221, fComp_212_eq_zero S b, fComp_112_eq_neg_111 S b]; ring
  · rw [leeFormOmega_def, ← b.e0_eq_ξ]; exact fComp_000 S b
  · rw [leeFormOmega_def, ← b.e0_eq_ξ]; rfl
  · rw [leeFormOmega_def, ← b.e0_eq_ξ]; rfl

/-- Basic component `F^(s+1)(u, v, w)` (`s : Fin 11`, indexing `F^1, …, F^{11}`) of `F` in a 3D
orthonormal `φ`-basis (`\eqref{Fi3}`). -/
@[expose] def gmgComponent3D {x : M} (b : PhiBasis3 S x) (s : Fin 11)
    (u v w : TangentSpace I x) : ℝ :=
  let u0 := b.coord u 0; let u1 := b.coord u 1; let u2 := b.coord u 2
  let v0 := b.coord v 0; let v1 := b.coord v 1; let v2 := b.coord v 2
  let w0 := b.coord w 0; let w1 := b.coord w 1; let w2 := b.coord w 2
  let θ0 := fComp S b 1 1 0 + fComp S b 2 2 0
  let θ1 := fComp S b 1 1 1
  let θ2 := fComp S b 2 2 2
  let θs0 := fComp S b 1 2 0 + fComp S b 2 1 0
  let lam := (1 / 2 : ℝ) * (fComp S b 1 1 0 - fComp S b 2 2 0)
  let mu := (1 / 2 : ℝ) * (fComp S b 1 2 0 - fComp S b 2 1 0)
  let nu := fComp S b 0 1 1
  let om1 := fComp S b 0 0 1
  let om2 := fComp S b 0 0 2
  match s with
  | ⟨0, _⟩ => (u1 * θ1 - u2 * θ2) * (v1 * w1 - v2 * w2)
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => (1 / 2 : ℝ) * θ0 * (u1 * (v0 * w1 + v1 * w0) + u2 * (v0 * w2 + v2 * w0))
  | ⟨4, _⟩ => (1 / 2 : ℝ) * θs0 * (u1 * (v0 * w2 + v2 * w0) + u2 * (v0 * w1 + v1 * w0))
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => lam * (u1 * (v0 * w1 + v1 * w0) - u2 * (v0 * w2 + v2 * w0))
  | ⟨8, _⟩ => mu * (u1 * (v0 * w2 + v2 * w0) - u2 * (v0 * w1 + v1 * w0))
  | ⟨9, _⟩ => nu * u0 * (v1 * w1 - v2 * w2)
  | ⟨10, _⟩ => u0 * (om1 * (v0 * w1 + v1 * w0) + om2 * (v0 * w2 + v2 * w0))

theorem gmgComponent3D_def {x : M} (b : PhiBasis3 S x) (s : Fin 11)
    (u v w : TangentSpace I x) :
    gmgComponent3D S b s u v w =
      let u0 := b.coord u 0; let u1 := b.coord u 1; let u2 := b.coord u 2
      let v0 := b.coord v 0; let v1 := b.coord v 1; let v2 := b.coord v 2
      let w0 := b.coord w 0; let w1 := b.coord w 1; let w2 := b.coord w 2
      let θ0 := fComp S b 1 1 0 + fComp S b 2 2 0
      let θ1 := fComp S b 1 1 1
      let θ2 := fComp S b 2 2 2
      let θs0 := fComp S b 1 2 0 + fComp S b 2 1 0
      let lam := (1 / 2 : ℝ) * (fComp S b 1 1 0 - fComp S b 2 2 0)
      let mu := (1 / 2 : ℝ) * (fComp S b 1 2 0 - fComp S b 2 1 0)
      let nu := fComp S b 0 1 1
      let om1 := fComp S b 0 0 1
      let om2 := fComp S b 0 0 2
      match s with
      | ⟨0, _⟩ => (u1 * θ1 - u2 * θ2) * (v1 * w1 - v2 * w2)
      | ⟨1, _⟩ => 0
      | ⟨2, _⟩ => 0
      | ⟨3, _⟩ => (1 / 2 : ℝ) * θ0 * (u1 * (v0 * w1 + v1 * w0) + u2 * (v0 * w2 + v2 * w0))
      | ⟨4, _⟩ => (1 / 2 : ℝ) * θs0 * (u1 * (v0 * w2 + v2 * w0) + u2 * (v0 * w1 + v1 * w0))
      | ⟨5, _⟩ => 0
      | ⟨6, _⟩ => 0
      | ⟨7, _⟩ => lam * (u1 * (v0 * w1 + v1 * w0) - u2 * (v0 * w2 + v2 * w0))
      | ⟨8, _⟩ => mu * (u1 * (v0 * w2 + v2 * w0) - u2 * (v0 * w1 + v1 * w0))
      | ⟨9, _⟩ => nu * u0 * (v1 * w1 - v2 * w2)
      | ⟨10, _⟩ => u0 * (om1 * (v0 * w1 + v1 * w0) + om2 * (v0 * w2 + v2 * w0)) := rfl

/-- Full 11-class decomposition `F(u, v, w) = ∑_{s=1}^{11} F^s(u, v, w)` on any 3-dimensional
apapR manifold (`\eqref{Fi3}`). -/
theorem sum_gmgComponent3D_eq_tensorF [T2Space M] (hdim : Module.finrank ℝ E = 3) {x : M}
    (b : PhiBasis3 S x) (u v w : TangentSpace I x) :
    ∑ s : Fin 11, gmgComponent3D S b s u v w = tensorFPt S x u v w := by
  let ob := b.toOrthonormalBasis hdim
  have hu : u = ∑ i : Fin 3, b.coord u i • b.e i := by
    conv_lhs => rw [← ob.sum_repr' u]
    simp [ob, PhiBasis3.coord, real_inner_comm]
  have hv : v = ∑ j : Fin 3, b.coord v j • b.e j := by
    conv_lhs => rw [← ob.sum_repr' v]
    simp [ob, PhiBasis3.coord, real_inner_comm]
  have hw : w = ∑ k : Fin 3, b.coord w k • b.e k := by
    conv_lhs => rw [← ob.sum_repr' w]
    simp [ob, PhiBasis3.coord, real_inner_comm]
  have htrilin : tensorFPt S x u v w =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        b.coord u i * b.coord v j * b.coord w k * fComp S b i j k := by
    conv_lhs =>
      rw [tensorFPt_eq_inner_hom, hu, hv, hw, Fin.sum_univ_three, Fin.sum_univ_three,
        Fin.sum_univ_three]
    simp only [map_add, map_smul, add_apply, smul_apply,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    simp only [← tensorFPt_eq_inner_hom, ← fComp_def, Fin.sum_univ_three]
    ring
  have h11 : ∑ s : Fin 11, gmgComponent3D S b s u v w =
      ∑ k ∈ Finset.range 11,
        if hk : k < 11 then gmgComponent3D S b ⟨k, hk⟩ u v w else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [s.2]
  rw [htrilin, Fin.sum_univ_three, h11]
  have hk0 : 0 < 11 := by decide
  have hk1 : 1 < 11 := by decide
  have hk2 : 2 < 11 := by decide
  have hk3 : 3 < 11 := by decide
  have hk4 : 4 < 11 := by decide
  have hk5 : 5 < 11 := by decide
  have hk6 : 6 < 11 := by decide
  have hk7 : 7 < 11 := by decide
  have hk8 : 8 < 11 := by decide
  have hk9 : 9 < 11 := by decide
  have hk10 : 10 < 11 := by decide
  simp only [Fin.sum_univ_three, Finset.sum_range_succ, Finset.sum_range_zero,
    hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8, hk9, hk10, dite_true, gmgComponent3D]
  have h101 : fComp S b 1 0 1 = fComp S b 1 1 0 :=
    tensorFPt_symm_right S x (b.e 1) (b.e 0) (b.e 1)
  have h102 : fComp S b 1 0 2 = fComp S b 1 2 0 :=
    tensorFPt_symm_right S x (b.e 1) (b.e 0) (b.e 2)
  have h201 : fComp S b 2 0 1 = fComp S b 2 1 0 :=
    tensorFPt_symm_right S x (b.e 2) (b.e 0) (b.e 1)
  have h202 : fComp S b 2 0 2 = fComp S b 2 2 0 :=
    tensorFPt_symm_right S x (b.e 2) (b.e 0) (b.e 2)
  have h010 : fComp S b 0 1 0 = fComp S b 0 0 1 :=
    tensorFPt_symm_right S x (b.e 0) (b.e 1) (b.e 0)
  have h020 : fComp S b 0 2 0 = fComp S b 0 0 2 :=
    tensorFPt_symm_right S x (b.e 0) (b.e 2) (b.e 0)
  have h121 : fComp S b 1 2 1 = fComp S b 1 1 2 :=
    tensorFPt_symm_right S x (b.e 1) (b.e 2) (b.e 1)
  have h221 : fComp S b 2 2 1 = fComp S b 2 1 2 :=
    tensorFPt_symm_right S x (b.e 2) (b.e 2) (b.e 1)
  have h021 : fComp S b 0 2 1 = fComp S b 0 1 2 :=
    tensorFPt_symm_right S x (b.e 0) (b.e 2) (b.e 1)
  rw [fComp_000, fComp_100, fComp_200, fComp_112_eq_neg_111, fComp_211_eq_neg_222,
    fComp_112_eq_zero, fComp_212_eq_zero, fComp_012_eq_zero, fComp_022_eq_neg_011,
    h101, h102, h201, h202, h010, h020, h121, fComp_112_eq_zero,
    h221, fComp_212_eq_zero, h021, fComp_012_eq_zero]
  ring

/-- Membership of a 3D apapR manifold in a direct sum of basic classes `⨁_{s ∈ C} 𝓕_{s+1}`
(`C : Finset (Fin 11)`): `F = ∑_{s ∈ C} F^{s+1}` everywhere (`\eqref{Fi3}`). -/
@[expose] def IsInClassSet (C : Finset (Fin 11)) : Prop :=
  ∀ (x : M) (b : PhiBasis3 S x) (u v w : TangentSpace I x),
    tensorFPt S x u v w = ∑ s ∈ C, gmgComponent3D S b s u v w

/-! ### 4. Curvature-Like Tensors, Ricci, $*$-Ricci, Scalar, and Sectional Curvature
(`\eqref{rhotau}`, `\eqref{pi12}`, `\eqref{sect}`) -/

section Curv

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Essential curvature-like `(1, 3)`-tensor `π₁(x, y) z = g(y, z) x - g(x, z) y`
(`\eqref{pi12}`). -/
@[expose] def pi1 (x : M) (u v w : TangentSpace I x) : TangentSpace I x :=
  inner ℝ v w • u - inner ℝ u w • v

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem pi1_def (x : M) (u v w : TangentSpace I x) :
    pi1 x u v w = inner ℝ v w • u - inner ℝ u w • v := rfl

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Essential curvature-like `(1, 3)`-tensor `π₂(x, y) z = g(y, φ z) φ x - g(x, φ z) φ y`
(`\eqref{pi12}`). -/
@[expose] def pi2 (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (u v w : TangentSpace I x) : TangentSpace I x :=
  inner ℝ v (S.φ x w) • S.φ x u - inner ℝ u (S.φ x w) • S.φ x v

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem pi2_def (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (u v w : TangentSpace I x) :
    pi2 S x u v w = inner ℝ v (S.φ x w) • S.φ x u - inner ℝ u (S.φ x w) • S.φ x v := rfl

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Lowered `(0, 4)`-tensor `π₁(x, y, z, w) = g(π₁(x, y) z, w)`. -/
@[expose] def pi1Bilin (x : M) (u v w z : TangentSpace I x) : ℝ :=
  inner ℝ (pi1 x u v w) z

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem pi1Bilin_def (x : M) (u v w z : TangentSpace I x) :
    pi1Bilin x u v w z = inner ℝ (pi1 x u v w) z := rfl

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Lowered `(0, 4)`-tensor `π₂(x, y, z, w) = g(π₂(x, y) z, w)`. -/
@[expose] def pi2Bilin (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (u v w z : TangentSpace I x) : ℝ :=
  inner ℝ (pi2 S x u v w) z

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem pi2Bilin_def (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (u v w z : TangentSpace I x) :
    pi2Bilin S x u v w z = inner ℝ (pi2 S x u v w) z := rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem pi1Bilin_apply (x : M) (u v w z : TangentSpace I x) :
    pi1Bilin x u v w z = inner ℝ v w * inner ℝ u z - inner ℝ u w * inner ℝ v z := by
  simp [pi1Bilin, pi1, inner_sub_left, real_inner_smul_left]

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem pi2Bilin_apply (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (u v w z : TangentSpace I x) :
    pi2Bilin S x u v w z =
      inner ℝ v (S.φ x w) * inner ℝ (S.φ x u) z -
        inner ℝ u (S.φ x w) * inner ℝ (S.φ x v) z := by
  simp [pi2Bilin, pi2, inner_sub_left, real_inner_smul_left]

/-- Ricci tensor `ρ(y, z) = g^{ij} R(e_i, y, z, e_j)` (`\eqref{rhotau}`). -/
@[expose] def ricci [T2Space M] (x : M) (u v : TangentSpace I x) : ℝ :=
  (leviCivitaConnection I M).ricciTensor x u v
theorem ricci_def [T2Space M] (x : M) (u v : TangentSpace I x) :
    ricci x u v = (leviCivitaConnection I M).ricciTensor x u v := rfl
omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Associated `$*$`-Ricci tensor `ρ^*(y, z) = g^{ij} R(e_i, y, z, φ e_j)` (`\eqref{rhotau}`). -/
@[expose] def starRicci [T2Space M] (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) (u v : TangentSpace I x) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ i, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) u v (S.φ x (b i))
omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Scalar curvature `τ = g^{ij} ρ(e_i, e_j)` (`\eqref{rhotau}`). -/
@[expose] def scalarCurv [T2Space M] (x : M) : ℝ :=
  (leviCivitaConnection I M).scalarCurvature x
theorem scalarCurv_def [T2Space M] (x : M) :
    scalarCurv (I := I) x = (leviCivitaConnection I M).scalarCurvature x := rfl
omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Associated `$*$`-scalar curvature `τ^* = g^{ij} ρ^*(e_i, e_j)` (`\eqref{rhotau}`). -/
@[expose] def starScalarCurv [T2Space M] (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    (x : M) : ℝ :=
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ i, starRicci S x (b i) (b i)
theorem starRicci_eq_sum_of_orthonormalBasis [T2Space M]
    (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    {ι : Type*} [Fintype ι] (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) (u v : TangentSpace I x) :
    starRicci S x u v =
      ∑ i, (leviCivitaConnection I M).riemannCurvatureTensor x (b i) u v (S.φ x (b i)) :=
  sum_orthonormalBasis_bilin_eq b
    { toFun := fun w₁ ↦
        { toFun := fun w₂ ↦ (leviCivitaConnection I M).riemannCurvatureTensor x w₁ u v (S.φ x w₂)
          map_add' := fun a c ↦ by simp [map_add]
          map_smul' := fun r a ↦ by simp [map_smul] }
      map_add' := fun a c ↦ by ext; simp [map_add]
      map_smul' := fun r a ↦ by ext; simp [map_smul] }
theorem starScalarCurv_eq_sum_of_orthonormalBasis [T2Space M]
    (S : TauCeti.Manifold.AlmostParacontactMetricStructure I M)
    {ι : Type*} [Fintype ι] (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    starScalarCurv S x = ∑ i, starRicci S x (b i) (b i) := by
  have h1 : ∀ w₁ w₂, starRicci S x w₁ w₂ =
      ∑ l, (leviCivitaConnection I M).riemannCurvatureTensor x (b l) w₁ w₂ (S.φ x (b l)) :=
    starRicci_eq_sum_of_orthonormalBasis S x b
  exact (Finset.sum_congr rfl fun i _ ↦ h1 _ _).trans
    ((sum_orthonormalBasis_bilin_eq b
      { toFun := fun w₁ ↦
          { toFun := fun w₂ ↦ ∑ l, (leviCivitaConnection I M).riemannCurvatureTensor x
              (b l) w₁ w₂ (S.φ x (b l))
            map_add' := fun a c ↦ by simp [map_add, Finset.sum_add_distrib]
            map_smul' := fun r a ↦ by simp [map_smul, Finset.mul_sum] }
        map_add' := fun a c ↦ by ext; simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun r a ↦ by ext; simp [map_smul, Finset.mul_sum] }).trans
      (Finset.sum_congr rfl fun j _ ↦ (h1 _ _).symm))
/-- Sectional curvature `k(x, y) = R(x, y, y, x) / π₁(x, y, y, x)` of the 2-plane spanned by
`x, y` (`\eqref{sect}`). -/
@[expose] def sectionalCurv [T2Space M] (x : M) (u v : TangentSpace I x) : ℝ :=
  (leviCivitaConnection I M).riemannCurvatureTensor x u v v u / pi1Bilin x u v v u
theorem sectionalCurv_def [T2Space M] (x : M) (u v : TangentSpace I x) :
    sectionalCurv x u v =
      (leviCivitaConnection I M).riemannCurvatureTensor x u v v u / pi1Bilin x u v v u := rfl
/-- `sectionalCurv` agrees with `CovariantDerivative.sectionalCurvature` of the Levi-Civita
connection (`\eqref{sect}`). -/
theorem sectionalCurv_eq_sectionalCurvature [T2Space M] (x : M) (u v : TangentSpace I x) :
    sectionalCurv x u v =
      (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x u v := by
  rw [sectionalCurv_def, CovariantDerivative.sectionalCurvature_apply,
    CovariantDerivative.riemannCurvatureTensor_apply, pi1Bilin_apply, Matrix.det_fin_two]
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring
end Curv
end Dim3
end ApapR
end Papers.arxiv_2104_11053

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipen Ganguly, Santu Dey, Arindam
   Bhattacharyya, "On trans-Sasakian $3$-manifolds as $\eta$-Einstein solitons",
   arXiv:2104.04791, https://arxiv.org/abs/2104.04791. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.AlmostContactMetric
public import PaperLib.Geometry.Contact.TransSasakianCurvature
public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus

import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# $\eta$-Einstein Solitons on $3$-Dimensional Trans-Sasakian Manifolds: Core Theory

Core definitions and Section 1–3 results of Ganguly, Dey, and Bhattacharyya
(`arXiv:2104.04791`): $\eta$-Einstein solitons $(g, V, \lambda, \mu)$ on almost contact metric
manifolds, soliton type classification (shrinking, steady, expanding), structural and scalar
curvature identities for $\eta$-Einstein solitons along the Reeb vector field $\xi$ on
$3$-dimensional trans-Sasakian manifolds of constant type $(\alpha, \beta)$, and rigidity when
the potential vector field $V = f\xi$ is pointwise collinear with $\xi$.

## Main declarations
- `Papers.arxiv_2104_04791.IsShrinkingSoliton`, `IsSteadySoliton`, `IsExpandingSoliton`:
  soliton classification by sign of $\lambda$.
- `Papers.arxiv_2104_04791.IsEtaEinsteinSoliton`: defining equation
  $\mathcal{L}_V g + 2 S + (2\lambda - r) g + 2\mu \eta \otimes \eta = 0$ and bridges to
  `TauCeti.Manifold.IsEtaRicciSoliton` and Einstein solitons ($\mu = 0$).
- `Papers.arxiv_2104_04791.theorem_3_1`: characterization of $3$-dimensional trans-Sasakian
  manifolds admitting an $\eta$-Einstein soliton $(g, \xi, \lambda, \mu)$ as $\eta$-Einstein
  manifolds of constant scalar curvature $r = 6\lambda + 4\beta + 2\mu$ with
  $\lambda = (\alpha^2 - \beta^2) - \beta$.
- `Papers.arxiv_2104_04791.theorem_3_2`: rigidity of $\eta$-Einstein solitons
  $(g, f\xi, \lambda, \mu)$ collinear with $\xi$ on preconnected $3$-dimensional trans-Sasakian
  manifolds with $\alpha \neq 0$.

## Source correspondence
- `main.tex` (Sections 1–3, Equations (1.2), (2.11)–(2.15),
  (3.1)–(3.13), Theorems 3.1 and 3.2).

## Formalization Notes
See `README.md ## Formalization Notes` for full details:
- In Example 3.1 (`main.tex:310-318`), sign slips in $R(e_3, e_1)e_1$ and $R(e_2, e_1)e_1$ led to
  $S(e_1, e_1) = S(e_2, e_2) = 0$, $r = -8$, and $\mu = 6$, whereas the actual values are
  $S(e_1, e_1) = S(e_2, e_2) = -8$, $r = -24$, and $\mu = -2$.
- In Theorem 3.2 (`main.tex:345-356`), $d^2 f = 0$ yields $\alpha(\frac{r}{2} - \lambda - \mu -
  2(\alpha^2 - \beta^2)) = 0$, so constancy of $f$ requires $\alpha \neq 0$ (and connectedness);
  flat cosymplectic $\mathbb{R}^3$ ($\alpha = \beta = 0$) admits non-constant collinear solitons.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_04791

/-! ### Soliton Classification and $\eta$-Einstein Soliton Definition -/

/-- A soliton with parameter `lam : ℝ` is *shrinking* when `lam < 0`. -/
@[expose, nolint defsWithUnderscore] def IsShrinkingSoliton (lam : ℝ) : Prop := lam < 0

/-- A soliton with parameter `lam : ℝ` is *steady* when `lam = 0`. -/
@[expose, nolint defsWithUnderscore] def IsSteadySoliton (lam : ℝ) : Prop := lam = 0

/-- A soliton with parameter `lam : ℝ` is *expanding* when `0 < lam`. -/
@[expose, nolint defsWithUnderscore] def IsExpandingSoliton (lam : ℝ) : Prop := 0 < lam

/-- Definitional characterization of `IsShrinkingSoliton`. -/
@[simp, grind =]
theorem isShrinkingSoliton_iff (lam : ℝ) : IsShrinkingSoliton lam ↔ lam < 0 := Iff.rfl

/-- Definitional characterization of `IsSteadySoliton`. -/
@[simp, grind =]
theorem isSteadySoliton_iff (lam : ℝ) : IsSteadySoliton lam ↔ lam = 0 := Iff.rfl

/-- Definitional characterization of `IsExpandingSoliton`. -/
@[simp, grind =]
theorem isExpandingSoliton_iff (lam : ℝ) : IsExpandingSoliton lam ↔ 0 < lam := Iff.rfl

section SolitonDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- An **$\eta$-Einstein soliton** `(g, V, λ, μ)` on a smooth Riemannian manifold equipped with an
almost contact metric structure `S = (φ, ξ, η)`: a smooth vector field `V` and real constants
`λ, μ : ℝ` satisfying
`𝓛_V g + 2 Ric + (2 λ - r) g + 2 μ (η ⊗ η) = 0`,
where `r = (leviCivitaConnection I M).scalarCurvature` is the scalar curvature. -/
structure IsEtaEinsteinSoliton (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (V : Π x : M, TangentSpace I x) (lam mu : ℝ) : Prop where
  /-- Smoothness of the potential vector field `V`. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise $\eta$-Einstein soliton equation. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    TauCeti.Manifold.lieDerivMetric I V x u v +
      2 * (leviCivitaConnection I M).ricciTensor x u v +
      (2 * lam - (leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v +
      2 * mu * S.η x u * S.η x v = 0

/-- Unpacked characterization of `IsEtaEinsteinSoliton`. -/
@[simp, grind =]
theorem isEtaEinsteinSoliton_iff {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} :
    IsEtaEinsteinSoliton I S V lam mu ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        TauCeti.Manifold.lieDerivMetric I V x u v +
          2 * (leviCivitaConnection I M).ricciTensor x u v +
          (2 * lam - (leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v +
          2 * mu * S.η x u * S.η x v = 0 :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- When the scalar curvature is identically `r₀`, an $\eta$-Einstein soliton `(g, V, λ, μ)` is
equivalent to an $\eta$-Ricci soliton `(g, V, λ - r₀ / 2, μ)`. -/
theorem isEtaEinsteinSoliton_iff_isEtaRicciSoliton_of_const_scalarCurvature
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {V : Π x : M, TangentSpace I x} {lam mu r₀ : ℝ}
    (hr : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = r₀) :
    IsEtaEinsteinSoliton I S V lam mu ↔
      TauCeti.Manifold.IsEtaRicciSoliton I (fun x u ↦ S.η x u) V (lam - r₀ / 2) mu := by
  simp only [isEtaEinsteinSoliton_iff, TauCeti.Manifold.isEtaRicciSoliton_iff, hr]
  refine and_congr_right fun _ ↦ forall₃_congr fun x u v ↦ ?_
  constructor <;> intro h <;> linarith

/-- Setting `μ = 0` in an $\eta$-Einstein soliton `(g, V, λ, 0)` yields the Einstein soliton
equation `𝓛_V g + 2 Ric + (2 λ - r) g = 0`. -/
theorem isEtaEinsteinSoliton_zero_iff
    {S : TauCeti.Manifold.AlmostContactMetricStructure I M}
    {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsEtaEinsteinSoliton I S V lam 0 ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        TauCeti.Manifold.lieDerivMetric I V x u v +
          2 * (leviCivitaConnection I M).ricciTensor x u v +
          (2 * lam - (leviCivitaConnection I M).scalarCurvature x) * inner ℝ u v = 0 := by
  simp

end SolitonDefs

/-! ### Fundamental $3$-Dimensional Trans-Sasakian Identities -/

section TransSasakian3D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : TauCeti.Manifold.AlmostContactMetricStructure I M} {a b : ℝ}

/-- On a $3$-dimensional trans-Sasakian manifold of constant type `(a, b)`,
`R(ξ, u) v = (a² - b²)(⟪u, v⟫ ξ - η(v) u)` (Equation (2.12)). -/
theorem curvatureTensor_ξ_left
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x (S.ξ x) u v =
      (a ^ 2 - b ^ 2) • (inner ℝ u v • S.ξ x - S.η x v • u) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  apply ext_inner_right ℝ
  intro w
  calc inner ℝ (cov.curvatureTensor x (S.ξ x) u v) w
      = cov.riemannCurvatureTensor x (S.ξ x) u v w :=
        (cov.riemannCurvatureTensor_apply x _ _ _ _).symm
    _ = cov.riemannCurvatureTensor x v w (S.ξ x) u :=
        IsMetricCompatible.riemannCurvatureTensor_swap_pairs cov hmc ht x _ _ _ _
    _ = -cov.riemannCurvatureTensor x w v (S.ξ x) u :=
        cov.riemannCurvatureTensor_antisymm_first x _ _ _ _
    _ = -inner ℝ (cov.curvatureTensor x w v (S.ξ x)) u := by
        rw [cov.riemannCurvatureTensor_apply]
    _ = -inner ℝ ((a ^ 2 - b ^ 2) • (S.η x v • w - S.η x w • v)) u := by
        rw [h.curvatureTensor_ξ_const hdim x w v]
    _ = inner ℝ ((a ^ 2 - b ^ 2) • (inner ℝ u v • S.ξ x - S.η x v • u)) w := by
        simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          S.inner_ξ_left, real_inner_comm w u, real_inner_comm v u]
        ring

/-- On a $3$-dimensional trans-Sasakian manifold of constant type `(a, b)`,
`R(ξ, u) ξ = (a² - b²)(η(u) ξ - u)` (Equation (2.13)). -/
theorem curvatureTensor_ξ_ξ
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x (S.ξ x) u (S.ξ x) =
      (a ^ 2 - b ^ 2) • (S.η x u • S.ξ x - u) := by
  rw [curvatureTensor_ξ_left h hdim x u (S.ξ x), S.inner_ξ_right, S.η_ξ, one_smul]

/-- Metric Lie derivative along the Reeb vector field $\xi$ on a trans-Sasakian manifold of type
`(α, β)`: `(𝓛_ξ g)(u, v) = 2 β(x) (⟪u, v⟫ - η(u) η(v))` (Equation (3.2)). -/
theorem lieDerivMetric_ξ_of_isTransSasakian {α β : M → ℝ}
    (h : S.IsTransSasakian α β) (x : M) (u v : TangentSpace I x) :
    TauCeti.Manifold.lieDerivMetric I S.ξ x u v =
      2 * β x * (inner ℝ u v - S.η x u * S.η x v) := by
  rw [TauCeti.Manifold.lieDerivMetric_apply, h.covDeriv_ξ x u, h.covDeriv_ξ x v,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_sub_right, real_inner_smul_right, S.inner_ξ_left, S.inner_ξ_right, S.inner_φ_left,
    real_inner_comm v u]
  ring

end TransSasakian3D

/-! ### Section 3: $\eta$-Einstein Solitons along $\xi$ and Collinear with $\xi$ -/

section Section3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : TauCeti.Manifold.AlmostContactMetricStructure I M} {a b lam mu : ℝ}

/-- Explicit Ricci tensor formula (Equation (3.3)) on a trans-Sasakian manifold admitting an
$\eta$-Einstein soliton `(g, ξ, λ, μ)`:
`Ric(u, v) = (r(x)/2 - λ - β) ⟪u, v⟫ + (β - μ) η(u) η(v)`. -/
theorem ricciTensor_eq_of_reeb_soliton
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      ((leviCivitaConnection I M).scalarCurvature x / 2 - lam - b) * inner ℝ u v +
        (b - mu) * S.η x u * S.η x v := by
  have heq := hsol.soliton_eq x u v
  rw [lieDerivMetric_ξ_of_isTransSasakian h x u v] at heq
  linarith

/-- Evaluating Equation (3.3) at `v = ξ` yields `Ric(u, ξ) = (r(x)/2 - λ - μ) η(u)`
(Equation (3.4)). -/
theorem ricciTensor_ξ_of_reeb_soliton
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u (S.ξ x) =
      ((leviCivitaConnection I M).scalarCurvature x / 2 - lam - mu) * S.η x u := by
  rw [ricciTensor_eq_of_reeb_soliton h hsol x u (S.ξ x), S.inner_ξ_right, S.η_ξ]
  ring

/-- Comparing `Ric(ξ, ξ)` with `2(a² - b²)` gives `r(x) = 4(a² - b²) + 2λ + 2μ`
(Equation (3.5)). -/
theorem scalarCurvature_eq_four_mul_of_reeb_soliton
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = 4 * (a ^ 2 - b ^ 2) + 2 * lam + 2 * mu := by
  have h1 := ricciTensor_ξ_of_reeb_soliton h hsol x (S.ξ x)
  have h2 := h.ricciTensor_ξ_const hdim x (S.ξ x)
  rw [S.η_ξ, mul_one] at h1 h2
  linarith

/-- Tracing Equation (3.3) over an orthonormal basis of $T_x M$ gives
`r(x) = 6λ + 4β + 2μ` (Equation (3.6)). -/
theorem scalarCurvature_eq_six_mul_of_reeb_soliton
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu) (x : M) :
    (leviCivitaConnection I M).scalarCurvature x = 6 * lam + 4 * b + 2 * mu := by
  obtain ⟨e, he2, -, -, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have htr := (leviCivitaConnection I M).scalarCurvature_eq_sum x e
  rw [Fin.sum_univ_three] at htr
  have h0 : S.η x (e 0) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have h1 : S.η x (e 1) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have h2 : S.η x (e 2) = 1 := by rw [he2, S.η_ξ]
  rw [ricciTensor_eq_of_reeb_soliton h hsol x (e 0) (e 0),
    ricciTensor_eq_of_reeb_soliton h hsol x (e 1) (e 1),
    ricciTensor_eq_of_reeb_soliton h hsol x (e 2) (e 2),
    e.inner_eq_one, e.inner_eq_one, e.inner_eq_one, h0, h1, h2] at htr
  linarith

/-- Combining Equations (3.5) and (3.6) determines `λ = (a² - b²) - b` (Equation (3.7)). -/
theorem lambda_eq_of_reeb_soliton
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu) (x : M) :
    lam = (a ^ 2 - b ^ 2) - b := by
  have h4 := scalarCurvature_eq_four_mul_of_reeb_soliton h hdim hsol x
  have h6 := scalarCurvature_eq_six_mul_of_reeb_soliton h hdim hsol x
  linarith

/-- **Theorem 3.1**: If a nonempty $3$-dimensional trans-Sasakian manifold `(M, g)` of constant
type `(a, b)` admits an $\eta$-Einstein soliton `(g, ξ, λ, μ)`, then:
1. `(M, g)` is an $\eta$-Einstein manifold,
2. `(M, g)` has constant scalar curvature `r = 6λ + 4b + 2μ`, and
3. the soliton is shrinking, steady, or expanding according as `a² < b(b + 1)`, `a² = b(b + 1)`,
   or `a² > b(b + 1)` respectively. -/
theorem theorem_3_1 [Nonempty M]
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu) :
    TauCeti.Manifold.IsEtaEinstein I (fun x u ↦ S.η x u)
      (fun _ ↦ (6 * lam + 4 * b + 2 * mu) / 2 - lam - b) (fun _ ↦ b - mu) ∧
    (∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 6 * lam + 4 * b + 2 * mu) ∧
    (IsShrinkingSoliton lam ↔ a ^ 2 < b * (b + 1)) ∧
    (IsSteadySoliton lam ↔ a ^ 2 = b * (b + 1)) ∧
    (IsExpandingSoliton lam ↔ b * (b + 1) < a ^ 2) := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hlam : lam = (a ^ 2 - b ^ 2) - b := lambda_eq_of_reeb_soliton h hdim hsol x₀
  have hr : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 6 * lam + 4 * b + 2 * mu :=
    scalarCurvature_eq_six_mul_of_reeb_soliton h hdim hsol
  refine ⟨fun x u v ↦ ?_, hr, ?_, ?_, ?_⟩
  · rw [ricciTensor_eq_of_reeb_soliton h hsol x u v, hr x]
  · simp only [isShrinkingSoliton_iff, hlam]; constructor <;> intro hlt <;> nlinarith
  · simp only [isSteadySoliton_iff, hlam]; constructor <;> intro heq <;> nlinarith
  · simp only [isExpandingSoliton_iff, hlam]; constructor <;> intro hgt <;> nlinarith

/-- Metric Lie derivative along a collinear vector field `fn • ξ` on a trans-Sasakian manifold
of type `(α, β)`. -/
private theorem lieDerivMetric_smul_ξ {α β fn : M → ℝ}
    (h : S.IsTransSasakian α β) (hfn : ContMDiff I 𝓘(ℝ) ∞ fn)
    (x : M) (u v : TangentSpace I x) :
    TauCeti.Manifold.lieDerivMetric I (fn • S.ξ) x u v =
      2 * fn x * β x * (inner ℝ u v - S.η x u * S.η x v) +
        mvfderiv I fn x u * S.η x v + mvfderiv I fn x v * S.η x u := by
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOn (s := Set.univ)
  have hξd : MDiffAt (T% S.ξ) x := S.mdifferentiableAt_ξ x
  have hfnd : MDifferentiableAt I 𝓘(ℝ) fn x := hfn.contMDiffAt.mdifferentiableAt (by simp)
  rw [TauCeti.Manifold.lieDerivMetric_apply]
  change inner ℝ ((leviCivitaConnection I M) (fn • S.ξ) x u) v +
    inner ℝ u ((leviCivitaConnection I M) (fn • S.ξ) x v) = _
  rw [hcov.leibniz hξd hfnd (Set.mem_univ x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    h.covDeriv_ξ x u, h.covDeriv_ξ x v, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    S.inner_ξ_left, S.inner_ξ_right, S.inner_φ_left, real_inner_comm v u]
  ring

/-- Differential relation `df(u) = (r(x)/2 - λ - μ - 2(a² - b²)) η(u)` (Equation (3.11)) for a
collinear $\eta$-Einstein soliton `(g, fn • ξ, λ, μ)`. -/
private theorem mvfderiv_eq_of_collinear_soliton
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    {fn : M → ℝ} (hfn : ContMDiff I 𝓘(ℝ) ∞ fn)
    (hsol : IsEtaEinsteinSoliton I S (fn • S.ξ) lam mu)
    (x : M) (u : TangentSpace I x) :
    mvfderiv I fn x u =
      ((leviCivitaConnection I M).scalarCurvature x / 2 - lam - mu - 2 * (a ^ 2 - b ^ 2)) *
        S.η x u := by
  have heq (p q : TangentSpace I x) :
      (2 * fn x * b + 2 * lam - (leviCivitaConnection I M).scalarCurvature x) * inner ℝ p q +
        mvfderiv I fn x p * S.η x q + mvfderiv I fn x q * S.η x p +
        2 * (leviCivitaConnection I M).ricciTensor x p q -
        2 * (fn x * b - mu) * S.η x p * S.η x q = 0 := by
    have hs := hsol.soliton_eq x p q
    rw [lieDerivMetric_smul_ξ h hfn x p q] at hs
    linear_combination hs
  have h1 := heq u (S.ξ x)
  rw [S.η_ξ, S.inner_ξ_right, h.ricciTensor_ξ_const hdim x u] at h1
  have h2 := heq (S.ξ x) (S.ξ x)
  rw [S.η_ξ, S.inner_ξ_right, h.ricciTensor_ξ_const hdim x (S.ξ x), S.η_ξ] at h2
  linear_combination h1 - (1 / 2 : ℝ) * S.η x u * h2

/-- **Theorem 3.2** (with corrected hypothesis `a ≠ 0` and preconnectedness; see
`README.md ## Formalization Notes`):
If a nonempty preconnected $3$-dimensional trans-Sasakian manifold `(M, g)` of constant type
`(a, b)` with `a ≠ 0` admits an $\eta$-Einstein soliton `(g, fn • ξ, λ, μ)` whose potential
vector field is pointwise collinear with $\xi$, then `fn` is constant (`fn = c`) and `(M, g)`
becomes an $\eta$-Einstein manifold of constant scalar curvature
`r = 2λ + 2μ + 4(a² - b²)`. -/
theorem theorem_3_2 [Nonempty M] [PreconnectedSpace M]
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    {fn : M → ℝ} (hfn : ContMDiff I 𝓘(ℝ) ∞ fn)
    (hsol : IsEtaEinsteinSoliton I S (fn • S.ξ) lam mu)
    (ha : a ≠ 0) :
    ∃ c : ℝ,
      (∀ x : M, fn x = c) ∧
      TauCeti.Manifold.IsEtaEinstein I (fun x u ↦ S.η x u)
        (fun _ ↦ (2 * lam + 2 * mu + 4 * (a ^ 2 - b ^ 2)) / 2 - lam - c * b)
        (fun _ ↦ c * b - mu) ∧
      (∀ x : M, (leviCivitaConnection I M).scalarCurvature x =
        2 * lam + 2 * mu + 4 * (a ^ 2 - b ^ 2)) := by
  let cov := leviCivitaConnection I M
  let F : M → ℝ := fun y ↦ cov.scalarCurvature y / 2 - lam - mu - 2 * (a ^ 2 - b ^ 2)
  have hF : ContMDiff I 𝓘(ℝ) ∞ F :=
    (((cov.contMDiff_scalarCurvature.div_const 2).sub contMDiff_const).sub contMDiff_const).sub
      contMDiff_const
  have hF_zero : ∀ x : M, F x = 0 := by
    intro x
    obtain ⟨e, he2, hφ0, -, -⟩ := S.exists_phiOrthonormalBasis hdim x
    have hη0 : S.η x (e 0) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
    have hη1 : S.η x (e 1) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
    obtain ⟨X, hX, hX_at⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (e 0)
    obtain ⟨Y, hY, hY_at⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (e 1)
    have hhess_eval : ∀ (U V : Π y : M, TangentSpace I y),
        CMDiff ∞ (T% U) → CMDiff ∞ (T% V) →
        TauCeti.Manifold.hessian I fn x (U x) (V x) =
          mvfderiv I F x (U x) * S.η x (V x) +
            F x * (-a * inner ℝ (S.φ x (U x)) (V x) +
              b * inner ℝ (S.φ x (U x)) (S.φ x (V x))) := by
      intro U V hU hV
      rw [TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub x (hfn.of_le (by simp)).contMDiffAt U V
        (hV.contMDiffAt.mdifferentiableAt (by simp))]
      have hfun : (fun y ↦ mvfderiv I fn y (V y)) = F * fun y ↦ S.η y (V y) := by
        funext y
        exact mvfderiv_eq_of_collinear_soliton h hdim hfn hsol y (V y)
      have hFd : MDifferentiableAt I 𝓘(ℝ) F x := hF.contMDiffAt.mdifferentiableAt (by simp)
      have hηV : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (V y)) := S.contMDiff_η_apply hV
      have hηVd : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ S.η y (V y)) x :=
        hηV.contMDiffAt.mdifferentiableAt (by simp)
      rw [hfun, mvfderiv_mul (I := I) hFd hηVd,
        mvfderiv_eq_of_collinear_soliton h hdim hfn hsol x (cov V x (U x))]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hcovη := h.covDerivEta_eq U hV x
      rw [TauCeti.Manifold.AlmostContactMetricStructure.covDerivEta_def] at hcovη
      have hsub : mvfderiv I (fun y ↦ S.η y (V y)) x (U x) - S.η x (cov V x (U x)) =
          -a * inner ℝ (S.φ x (U x)) (V x) + b * inner ℝ (S.φ x (U x)) (S.φ x (V x)) := hcovη
      linear_combination F x * hsub
    have hsymm := TauCeti.Manifold.hessian_symm x (hfn.of_le (by simp)).contMDiffAt (X x) (Y x)
    rw [hhess_eval X Y hX hY, hhess_eval Y X hY hX, hX_at, hY_at, hη0, hη1, hφ0,
      S.inner_φ_left (x := x) (u := e 1) (v := e 0), hφ0,
      real_inner_comm (S.φ x (e 1)) (e 1)] at hsymm
    simp only [mul_zero, zero_add, e.inner_eq_one, mul_one, mul_neg] at hsymm
    have h2a : 2 * a * F x = 0 := by linarith
    exact (mul_eq_zero.mp h2a).resolve_left (mul_ne_zero two_ne_zero ha)
  have hr : ∀ x : M, cov.scalarCurvature x = 2 * lam + 2 * mu + 4 * (a ^ 2 - b ^ 2) := by
    intro x
    have hFx : F x = 0 := hF_zero x
    dsimp [cov, F] at hFx
    linarith
  have hmf_zero : ∀ x : M, mfderiv I 𝓘(ℝ) fn x = 0 := by
    intro x
    ext w
    have h1 := mvfderiv_eq_of_collinear_soliton h hdim hfn hsol x w
    have hFx : F x = 0 := hF_zero x
    dsimp [cov, F] at hFx
    simp only [hFx, zero_mul] at h1
    simpa [mvfderiv] using h1
  obtain ⟨x₀⟩ := ‹Nonempty M›
  refine ⟨fn x₀, fun x ↦ (hfn.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hmf_zero x x₀,
    fun x u v ↦ ?_, hr⟩
  have hsolx := hsol.soliton_eq x u v
  rw [lieDerivMetric_smul_ξ h hfn x u v, hr x] at hsolx
  have hFx : F x = 0 := hF_zero x
  dsimp [cov, F] at hFx
  have hdfn_u : mvfderiv I fn x u = 0 := by
    rw [mvfderiv_eq_of_collinear_soliton h hdim hfn hsol x u]
    simp [hFx]
  have hdfn_v : mvfderiv I fn x v = 0 := by
    rw [mvfderiv_eq_of_collinear_soliton h hdim hfn hsol x v]
    simp [hFx]
  have hfnc : fn x = fn x₀ :=
    (hfn.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hmf_zero x x₀
  rw [hdfn_u, hdfn_v, hfnc] at hsolx
  change cov.ricciTensor x u v = _
  linarith

end Section3

end Papers.arxiv_2104_04791

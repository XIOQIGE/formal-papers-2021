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

public import PaperLib.Geometry.Riemannian.TorseForming
public import Papers.arxiv_2104_04791.Defs

/-!
# Curvature Conditions and Torse-Forming Reeb Fields on Trans-Sasakian $3$-Manifolds

Formalization of Sections 5–9 of Ganguly, Dey, and Bhattacharyya (`arXiv:2104.04791`):
$\eta$-Einstein solitons $(g, \xi, \lambda, \mu)$ on $3$-dimensional trans-Sasakian manifolds
of constant type $(a, b)$ under the curvature conditions $R(\xi, X) \cdot S = 0$,
$W_2(\xi, X) \cdot S = 0$, $R \cdot E = 0$ (Einstein semi-symmetry), $B(\xi, X) \cdot S = 0$
($C$-Bochner curvature tensor), and $S(\xi, X) \cdot R = 0$, as well as when the Reeb vector
field $\xi$ is torse-forming.

## Main declarations
- `Papers.arxiv_2104_04791.w2CurvatureTensor`, `w2CurvatureTensor_apply`: Pokhariyal–Mishra
  $W_2$-curvature tensor $W_2(u, v) w = R(u, v) w + \frac{1}{2}(\langle u, w\rangle Q v -
  \langle v, w\rangle Q u)$.
- `Papers.arxiv_2104_04791.einsteinTensor`, `einsteinTensor_apply`, `IsEinsteinSemiSymmetric`,
  `isEinsteinSemiSymmetric_iff`: Einstein tensor $E = \mathrm{Ric} - \frac{r}{3} g$ and
  Einstein semi-symmetry $R \cdot E = 0$.
- `Papers.arxiv_2104_04791.cBochnerCurvatureTensor`, `cBochnerCurvatureTensor_apply`:
  Matsumoto–Chūman $C$-Bochner curvature tensor $B(u, v) w$.
- `Papers.arxiv_2104_04791.ricciCurvatureDerivation`, `ricciCurvatureDerivation_apply`:
  Ricci-curvature derivation $(S(\xi, u) \cdot R)(p, q) w$.
- `Papers.arxiv_2104_04791.IsTorseFormingField`, `isTorseFormingField_iff`: torse-forming
  vector field predicate $\nabla_u V = f u + \gamma(u) V$.
- `Papers.arxiv_2104_04791.theorem_5_1`, `theorem_5_2`, `corollary_5_1`, `lemma_6_1`,
  `theorem_6_1`, `theorem_7_1`, `corollary_7_1`, `theorem_8_1`, `theorem_9_1`: curvature and
  torse-forming classification theorems.

## Source correspondence
- `main.tex` (Sections 5–9, Equations (5.1)–(9.10), Lemma 6.1,
  Corollaries 5.3 and 7.2, Theorems 5.1, 5.2, 6.2, 7.1, 8.1, and 9.1).

## Formalization Notes
See `README.md ## Formalization Notes` for full details:
- In Sections 5 and 6 (`main.tex:461-463`, `561-563`), dividing by
  $\alpha^2 - \beta^2$ requires the non-degeneracy hypothesis $a^2 \neq b^2$ (otherwise
  $R(\xi, \cdot) = 0$ and the curvature conditions hold trivially on non-Einstein cosymplectic
  models such as $S^2 \times \mathbb{R}$).
- In Section 6 (`main.tex:542-563`, Theorem 6.2), a sign flip on $g(Y, W) S(\xi, \xi)$ in Eq. (6.4)
  led to $S(Y, W) = -2(\alpha^2 - \beta^2) g(Y, W) + 4(\alpha^2 - \beta^2)\eta(Y)\eta(W)$, whereas
  the exact identity for $a^2 \neq b^2$ is $\mathrm{Ric} = 2(a^2 - b^2) g$ (Einstein), giving
  $\mu = b$, $r = 6\lambda + 6b$, and soliton thresholds determined by $a^2 \lessgtr b(b + 1)$.
- In Section 7 (`main.tex:622-627`), substituting $\alpha^2 - \beta^2 = \lambda + \beta$ into
  $r = 12(\alpha^2 - \beta^2) + 2\lambda + 2\mu - 8$ gives $r = 14\lambda + 2\mu + 12b - 8$
  rather than $10\lambda + 2\mu + 12b - 8$.
- In Section 8 (`main.tex:634-682`), `ricciCurvatureDerivation` uses the standard tensor-algebra
  derivation `-` signs rather than the printed `+` signs in Eq. (8.1) (`main.tex:636`), and a sign
  flip in Eq. (8.4) led to $\mu = 2\beta$ and $r = 6\lambda + 8\beta$, whereas the exact
  derivation yields $\mu = b$ and $r = 6\lambda + 6b$ (which also holds when $a^2 = b^2$).
- In Section 9 (`main.tex:718-735`), the covariant derivative $\nabla_X \xi = f(X - \eta(X)\xi)$
  produces $-f$ rather than $+f$ in Eq. (9.7), giving $\lambda = (a^2 - b^2) - f(x)$ and
  reversing the soliton classification inequalities.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_04791

/-! ### Curvature Tensors, Derivations, and Torse-Forming Vector Fields -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **Pokhariyal–Mishra $W_2$-curvature tensor** on a Riemannian manifold, defined by
`W₂(u, v) w = R(u, v) w + (1 / 2) (⟪u, w⟫ Q v - ⟪v, w⟫ Q u)`, where `Q` is the Ricci operator. -/
@[expose, nolint defsWithUnderscore]
def w2CurvatureTensor (x : M) (u v w : TangentSpace I x) : TangentSpace I x :=
  (leviCivitaConnection I M).curvatureTensor x u v w +
    (1 / 2 : ℝ) •
      (inner ℝ u w • TauCeti.Manifold.ricciOperator I x v -
        inner ℝ v w • TauCeti.Manifold.ricciOperator I x u)

/-- Unfolding lemma for `w2CurvatureTensor`. -/
@[simp, grind =]
theorem w2CurvatureTensor_apply (x : M) (u v w : TangentSpace I x) :
    w2CurvatureTensor I x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w +
        (1 / 2 : ℝ) •
          (inner ℝ u w • TauCeti.Manifold.ricciOperator I x v -
            inner ℝ v w • TauCeti.Manifold.ricciOperator I x u) := rfl

/-- The $3$-dimensional **Einstein tensor** `E(u, v) = Ric(u, v) - (r / 3) ⟪u, v⟫`, where `r` is
the scalar curvature. -/
@[expose, nolint defsWithUnderscore]
def einsteinTensor (x : M) (u v : TangentSpace I x) : ℝ :=
  (leviCivitaConnection I M).ricciTensor x u v -
    ((leviCivitaConnection I M).scalarCurvature x / 3) * inner ℝ u v

/-- Unfolding lemma for `einsteinTensor`. -/
@[simp, grind =]
theorem einsteinTensor_apply (x : M) (u v : TangentSpace I x) :
    einsteinTensor I x u v =
      (leviCivitaConnection I M).ricciTensor x u v -
        ((leviCivitaConnection I M).scalarCurvature x / 3) * inner ℝ u v := rfl

end Definitions

section EinsteinSemiSymmetricDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- A smooth Riemannian manifold `(M, g)` is **Einstein semi-symmetric** (`R · E = 0`) if the
curvature endomorphism `R(u, v)` annihilates the Einstein tensor `E` as a derivation at every
point. -/
@[expose, nolint defsWithUnderscore]
def IsEinsteinSemiSymmetric (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] : Prop :=
  ∀ (x : M) (u v p q : TangentSpace I x),
    einsteinTensor I x ((leviCivitaConnection I M).curvatureTensor x u v p) q +
      einsteinTensor I x p ((leviCivitaConnection I M).curvatureTensor x u v q) = 0

/-- Definitional characterization of `IsEinsteinSemiSymmetric`. -/
@[simp, grind =]
theorem isEinsteinSemiSymmetric_iff (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsEinsteinSemiSymmetric I M ↔
      ∀ (x : M) (u v p q : TangentSpace I x),
        einsteinTensor I x ((leviCivitaConnection I M).curvatureTensor x u v p) q +
          einsteinTensor I x p ((leviCivitaConnection I M).curvatureTensor x u v q) = 0 :=
  Iff.rfl

end EinsteinSemiSymmetricDef

section CurvatureTensors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **Matsumoto–Chūman $C$-Bochner curvature tensor** `B(u, v) w` on a $3$-dimensional almost
contact metric manifold, with `D = (r + 2) / 4`. -/
@[expose, nolint defsWithUnderscore]
def cBochnerCurvatureTensor (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (x : M) (u v w : TangentSpace I x) : TangentSpace I x :=
  let cov := leviCivitaConnection I M
  let ric := cov.ricciTensor x
  let Q := TauCeti.Manifold.ricciOperator I x
  let D := (cov.scalarCurvature x + 2) / 4
  cov.curvatureTensor x u v w +
    (1 / 6 : ℝ) •
      (inner ℝ u w • Q v - ric v w • u - inner ℝ v w • Q u + ric u w • v +
        inner ℝ (S.φ x u) w • Q (S.φ x v) - ric (S.φ x v) w • S.φ x u -
        inner ℝ (S.φ x v) w • Q (S.φ x u) + ric (S.φ x u) w • S.φ x v +
        (2 * ric (S.φ x u) v) • S.φ x w + (2 * inner ℝ (S.φ x u) v) • Q (S.φ x w) +
        (S.η x v * S.η x w) • Q u - (S.η x v * ric u w) • S.ξ x +
        (S.η x u * ric v w) • S.ξ x - (S.η x u * S.η x w) • Q v) -
    ((D + 2) / 6) •
      (inner ℝ (S.φ x u) w • S.φ x v - inner ℝ (S.φ x v) w • S.φ x u +
        (2 * inner ℝ (S.φ x u) v) • S.φ x w) +
    (D / 6) •
      ((S.η x v * inner ℝ u w) • S.ξ x - (S.η x v * S.η x w) • u +
        (S.η x u * S.η x w) • v - (S.η x u * inner ℝ v w) • S.ξ x) -
    ((D - 4) / 6) • (inner ℝ u w • v - inner ℝ v w • u)

/-- Unfolding lemma for `cBochnerCurvatureTensor`. -/
@[simp, grind =]
theorem cBochnerCurvatureTensor_apply (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (x : M) (u v w : TangentSpace I x) :
    cBochnerCurvatureTensor I S x u v w =
      let cov := leviCivitaConnection I M
      let ric := cov.ricciTensor x
      let Q := TauCeti.Manifold.ricciOperator I x
      let D := (cov.scalarCurvature x + 2) / 4
      cov.curvatureTensor x u v w +
        (1 / 6 : ℝ) •
          (inner ℝ u w • Q v - ric v w • u - inner ℝ v w • Q u + ric u w • v +
            inner ℝ (S.φ x u) w • Q (S.φ x v) - ric (S.φ x v) w • S.φ x u -
            inner ℝ (S.φ x v) w • Q (S.φ x u) + ric (S.φ x u) w • S.φ x v +
            (2 * ric (S.φ x u) v) • S.φ x w + (2 * inner ℝ (S.φ x u) v) • Q (S.φ x w) +
            (S.η x v * S.η x w) • Q u - (S.η x v * ric u w) • S.ξ x +
            (S.η x u * ric v w) • S.ξ x - (S.η x u * S.η x w) • Q v) -
        ((D + 2) / 6) •
          (inner ℝ (S.φ x u) w • S.φ x v - inner ℝ (S.φ x v) w • S.φ x u +
            (2 * inner ℝ (S.φ x u) v) • S.φ x w) +
        (D / 6) •
          ((S.η x v * inner ℝ u w) • S.ξ x - (S.η x v * S.η x w) • u +
            (S.η x u * S.η x w) • v - (S.η x u * inner ℝ v w) • S.ξ x) -
        ((D - 4) / 6) • (inner ℝ u w • v - inner ℝ v w • u) := rfl

/-- The **Ricci-curvature derivation** `(S(ξ, u) · R)(p, q) w = ((ξ ∧_S u) · R)(p, q) w`, where
`(ξ ∧_S u) z = Ric(u, z) ξ - Ric(ξ, z) u` acts as a tensor derivation on the Riemann curvature
tensor `R`. -/
@[expose, nolint defsWithUnderscore]
def ricciCurvatureDerivation (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (x : M) (u p q w : TangentSpace I x) : TangentSpace I x :=
  let cov := leviCivitaConnection I M
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    (cov.ricciTensor x u).smulRight (S.ξ x) -
      (cov.ricciTensor x (S.ξ x)).smulRight u
  A (cov.curvatureTensor x p q w) -
    cov.curvatureTensor x (A p) q w -
    cov.curvatureTensor x p (A q) w -
    cov.curvatureTensor x p q (A w)

/-- Unfolding lemma for `ricciCurvatureDerivation`. -/
@[simp, grind =]
theorem ricciCurvatureDerivation_apply (S : TauCeti.Manifold.AlmostContactMetricStructure I M)
    (x : M) (u p q w : TangentSpace I x) :
    ricciCurvatureDerivation I S x u p q w =
      ((leviCivitaConnection I M).ricciTensor x u
          ((leviCivitaConnection I M).curvatureTensor x p q w) • S.ξ x -
        (leviCivitaConnection I M).ricciTensor x (S.ξ x)
          ((leviCivitaConnection I M).curvatureTensor x p q w) • u) -
      (leviCivitaConnection I M).curvatureTensor x
        ((leviCivitaConnection I M).ricciTensor x u p • S.ξ x -
          (leviCivitaConnection I M).ricciTensor x (S.ξ x) p • u) q w -
      (leviCivitaConnection I M).curvatureTensor x p
        ((leviCivitaConnection I M).ricciTensor x u q • S.ξ x -
          (leviCivitaConnection I M).ricciTensor x (S.ξ x) q • u) w -
      (leviCivitaConnection I M).curvatureTensor x p q
        ((leviCivitaConnection I M).ricciTensor x u w • S.ξ x -
          (leviCivitaConnection I M).ricciTensor x (S.ξ x) w • u) := rfl

end CurvatureTensors

section TorseFormingDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A vector field `V` is **torse-forming** with smooth potential function `f` and smooth $1$-form
`gamma` if `Manifold.IsTorseFormingField I V f gamma` holds (`∇_u V = f(x) u + gamma(x, u) V(x)`
for all `x, u`), and `V`, `f`, and `gamma` are smooth (Definition 9.1). -/
structure IsTorseFormingField (V : Π x : M, TangentSpace I x) (f : M → ℝ)
    (gamma : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- Underlying torse-forming identity from `PaperLib.Geometry.Riemannian.TorseForming`. -/
  toManifold : _root_.Manifold.IsTorseFormingField I V f gamma
  /-- Smoothness of the torse-forming vector field `V`. -/
  contMDiff_V : CMDiff ∞ (T% V)
  /-- Smoothness of the potential function `f`. -/
  contMDiff_f : ContMDiff I 𝓘(ℝ) ∞ f
  /-- Smoothness of `gamma` acting on smooth vector fields. -/
  contMDiff_gamma_apply : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ gamma x (X x))

/-- Unpacked characterization of `IsTorseFormingField`. -/
theorem isTorseFormingField_iff {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    {gamma : Π x : M, TangentSpace I x →L[ℝ] ℝ} :
    IsTorseFormingField I V f gamma ↔
      _root_.Manifold.IsTorseFormingField I V f gamma ∧
        CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧
        ∀ ⦃X : Π x : M, TangentSpace I x⦄,
          CMDiff ∞ (T% X) → ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ gamma x (X x)) :=
  ⟨fun h ↦ ⟨h.toManifold, h.contMDiff_V, h.contMDiff_f, h.contMDiff_gamma_apply⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

end TorseFormingDef

/-! ### Helpers for $3$-Dimensional Trans-Sasakian Solitons -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : TauCeti.Manifold.AlmostContactMetricStructure I M} {a b lam mu : ℝ}

/-- On a $3$-dimensional Riemannian manifold, if `Ric_x(u, v) = c(x) ⟪u, v⟫` everywhere, then the
Levi-Civita connection is Einstein. -/
private theorem isEinstein_of_ricciTensor_eq_smul
    (hdim : Module.finrank ℝ E = 3) {c : M → ℝ}
    (hric : ∀ (x : M) (u v : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x u v = c x * inner ℝ u v) :
    (leviCivitaConnection I M).IsEinstein := by
  let cov := leviCivitaConnection I M
  rw [cov.isEinstein_iff]
  intro x
  have hpos : 1 ≤ Module.finrank ℝ (TangentSpace I x) := by
    have : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
    omega
  rw [cov.isEinsteinAt_iff_exists_ricciTensor_eq_smul x hpos]
  refine ⟨c x, ?_⟩
  ext u v
  exact hric x u v

/-- Explicit Ricci operator `Q u = (r(x)/2 - λ - b) u + (b - μ) η(u) ξ` (Equation (5.9)). -/
private theorem ricciOperator_eq_of_reeb_soliton
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu) (x : M) (u : TangentSpace I x) :
    TauCeti.Manifold.ricciOperator I x u =
      ((leviCivitaConnection I M).scalarCurvature x / 2 - lam - b) • u +
        ((b - mu) * S.η x u) • S.ξ x := by
  apply ext_inner_right ℝ
  intro v
  rw [TauCeti.Manifold.inner_ricciOperator, ricciTensor_eq_of_reeb_soliton h hsol x u v,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, S.inner_ξ_left]

/-- Evaluation of the Ricci operator on `ξ`: `Q ξ = (r(x)/2 - λ - μ) ξ` (Equation (5.10)). -/
private theorem ricciOperator_ξ_of_reeb_soliton
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu) (x : M) :
    TauCeti.Manifold.ricciOperator I x (S.ξ x) =
      ((leviCivitaConnection I M).scalarCurvature x / 2 - lam - mu) • S.ξ x := by
  rw [ricciOperator_eq_of_reeb_soliton h hsol x (S.ξ x), S.η_ξ, mul_one, ← add_smul]
  congr 1
  ring

/-- Key dichotomy for `W₂(ξ, u) · S = 0`: `(b - μ) (r(x) - 2 λ - 2 b) = 0`. -/
private theorem w2_curvature_dichotomy
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hW2S : ∀ (x : M) (u p q : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x
          (w2CurvatureTensor I x (S.ξ x) u p) q +
        (leviCivitaConnection I M).ricciTensor x p
          (w2CurvatureTensor I x (S.ξ x) u q) = 0) (x : M) :
    (b - mu) * ((leviCivitaConnection I M).scalarCurvature x - 2 * lam - 2 * b) = 0 := by
  obtain ⟨e, he2, -, -, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (e 0) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have heq := hW2S x (e 0) (e 0) (S.ξ x)
  rw [w2CurvatureTensor_apply, w2CurvatureTensor_apply,
    curvatureTensor_ξ_left h hdim x (e 0) (e 0),
    curvatureTensor_ξ_ξ h hdim x (e 0),
    S.inner_ξ_left, S.inner_ξ_ξ, S.inner_ξ_right, e.inner_eq_one, hη0,
    ricciOperator_eq_of_reeb_soliton h hsol x (e 0),
    ricciOperator_ξ_of_reeb_soliton h hsol x, hη0] at heq
  simp only [zero_smul, sub_zero, one_smul, zero_sub, map_add, map_smul, map_neg,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul,
    ricciTensor_ξ_of_reeb_soliton h hsol x (S.ξ x),
    ricciTensor_eq_of_reeb_soliton h hsol x (e 0) (e 0),
    S.η_ξ, e.inner_eq_one, hη0] at heq
  have hr4 := scalarCurvature_eq_four_mul_of_reeb_soliton h hdim hsol x
  linear_combination -4 * heq - (b - mu) * hr4

end Helpers

/-! ### Section 5: $R(\xi, X) \cdot S = 0$ and $W_2(\xi, X) \cdot S = 0$ -/

section Section5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : TauCeti.Manifold.AlmostContactMetricStructure I M} {a b lam mu : ℝ}

/-- If a nonempty $3$-dimensional trans-Sasakian manifold `(M, g)` of constant type `(a, b)` with
`a² ≠ b²` admits an $\eta$-Einstein soliton `(g, ξ, λ, μ)` satisfying `R(ξ, u) · S = 0`, then
`(M, g)` is an Einstein manifold of constant scalar curvature `r = 6 λ + 6 b`. -/
theorem theorem_5_1 [Nonempty M]
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hRS : ∀ (x : M) (u p q : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x
          ((leviCivitaConnection I M).curvatureTensor x (S.ξ x) u p) q +
        (leviCivitaConnection I M).ricciTensor x p
          ((leviCivitaConnection I M).curvatureTensor x (S.ξ x) u q) = 0)
    (hab : a ^ 2 ≠ b ^ 2) :
    (leviCivitaConnection I M).IsEinstein ∧
      ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 6 * lam + 6 * b := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨e, he2, -, -, -⟩ := S.exists_phiOrthonormalBasis hdim x₀
  have hη0 : S.η x₀ (e 0) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have heq := hRS x₀ (e 0) (e 0) (S.ξ x₀)
  rw [curvatureTensor_ξ_left h hdim x₀ (e 0) (e 0),
    curvatureTensor_ξ_ξ h hdim x₀ (e 0),
    e.inner_eq_one, hη0] at heq
  simp only [one_smul, zero_smul, sub_zero, zero_sub, map_smul, map_neg,
    LinearMap.smul_apply, smul_eq_mul,
    ricciTensor_ξ_of_reeb_soliton h hsol x₀ (S.ξ x₀),
    ricciTensor_eq_of_reeb_soliton h hsol x₀ (e 0) (e 0),
    S.η_ξ, e.inner_eq_one, hη0] at heq
  have hprod : (a ^ 2 - b ^ 2) * (b - mu) = 0 := by linarith
  have hmu : mu = b := by
    have hbm : b - mu = 0 := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hab)
    linarith
  have hr : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 6 * lam + 6 * b := by
    intro x
    rw [scalarCurvature_eq_six_mul_of_reeb_soliton h hdim hsol x, hmu]
    ring
  refine ⟨isEinstein_of_ricciTensor_eq_smul hdim (c := fun _ ↦ 2 * lam + 2 * b) ?_, hr⟩
  intro x u v
  rw [ricciTensor_eq_of_reeb_soliton h hsol x u v, hr x, hmu]
  ring

/-- If a $3$-dimensional trans-Sasakian manifold `(M, g)` of constant type `(a, b)`
admits an $\eta$-Einstein soliton `(g, ξ, λ, μ)` satisfying `W₂(ξ, u) · S = 0`, then either
`(M, g)` is an Einstein manifold or `(M, g)` has constant scalar curvature `r = 2 λ + 2 b`. -/
theorem theorem_5_2
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hW2S : ∀ (x : M) (u p q : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x
          (w2CurvatureTensor I x (S.ξ x) u p) q +
        (leviCivitaConnection I M).ricciTensor x p
          (w2CurvatureTensor I x (S.ξ x) u q) = 0) :
    (leviCivitaConnection I M).IsEinstein ∨
      ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 2 * lam + 2 * b := by
  by_cases hmu : b - mu = 0
  · left
    refine isEinstein_of_ricciTensor_eq_smul hdim
      (c := fun x ↦ (leviCivitaConnection I M).scalarCurvature x / 2 - lam - b) ?_
    intro x u v
    rw [ricciTensor_eq_of_reeb_soliton h hsol x u v, hmu]
    ring
  · right
    intro x
    have hr := (mul_eq_zero.mp (w2_curvature_dichotomy h hdim hsol hW2S x)).resolve_left hmu
    linarith

/-- **Corollary 5.3** (`corollary_5_1`): If a nonempty $3$-dimensional trans-Sasakian manifold
`(M, g)` of constant type `(a, b)`
admits an $\eta$-Einstein soliton `(g, ξ, λ, μ)` with `μ ≠ b` and `W₂(ξ, u) · S = 0`, then the
soliton is expanding, steady, or shrinking according as `μ < -b`, `μ = -b`, or `-b < μ`
respectively. -/
theorem corollary_5_1 [Nonempty M]
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hW2S : ∀ (x : M) (u p q : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x
          (w2CurvatureTensor I x (S.ξ x) u p) q +
        (leviCivitaConnection I M).ricciTensor x p
          (w2CurvatureTensor I x (S.ξ x) u q) = 0)
    (hmu : mu ≠ b) :
    (IsExpandingSoliton lam ↔ mu < -b) ∧
    (IsSteadySoliton lam ↔ mu = -b) ∧
    (IsShrinkingSoliton lam ↔ -b < mu) := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hbm : b - mu ≠ 0 := sub_ne_zero.mpr hmu.symm
  have hr2 := (mul_eq_zero.mp (w2_curvature_dichotomy h hdim hsol hW2S x₀)).resolve_left hbm
  have hr6 := scalarCurvature_eq_six_mul_of_reeb_soliton h hdim hsol x₀
  refine ⟨?_, ?_, ?_⟩
  · simp only [isExpandingSoliton_iff]; constructor <;> intro hlt <;> linarith
  · simp only [isSteadySoliton_iff]; constructor <;> intro heq <;> linarith
  · simp only [isShrinkingSoliton_iff]; constructor <;> intro hgt <;> linarith

end Section5

/-! ### Section 6: Einstein Semi-Symmetric Trans-Sasakian $3$-Manifolds -/

section Section6

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : TauCeti.Manifold.AlmostContactMetricStructure I M} {a b lam mu : ℝ}

/-- Explicit Ricci tensor formula on an Einstein semi-symmetric $3$-dimensional trans-Sasakian
manifold of constant type `(a, b)` with `a² ≠ b²`: `Ric(v, q) = 2 (a² - b²) ⟪v, q⟫`. -/
private theorem ricciTensor_eq_of_isEinsteinSemiSymmetric
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hES : IsEinsteinSemiSymmetric I M)
    (hab : a ^ 2 ≠ b ^ 2) (x : M) (v q : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x v q = 2 * (a ^ 2 - b ^ 2) * inner ℝ v q := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hcomm : ∀ y z, cov.ricciTensor x y z = cov.ricciTensor x z y :=
    fun y z ↦ IsMetricCompatible.ricciTensor_comm cov hmc ht x y z
  have heq := hES x (S.ξ x) v (S.ξ x) q
  simp only [einsteinTensor_apply, curvatureTensor_ξ_ξ h hdim x v,
    curvatureTensor_ξ_left h hdim x v q, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, S.inner_ξ_left, S.η_ξ] at heq
  rw [hcomm (S.ξ x) q, hcomm (S.ξ x) v,
    h.ricciTensor_ξ_const hdim x q, h.ricciTensor_ξ_const hdim x v,
    h.ricciTensor_ξ_const hdim x (S.ξ x), S.η_ξ] at heq
  have hprod : (a ^ 2 - b ^ 2) *
      (cov.ricciTensor x v q - 2 * (a ^ 2 - b ^ 2) * inner ℝ v q) = 0 := by
    linear_combination -heq
  have hdiff := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hab)
  linarith

/-- Every Einstein semi-symmetric $3$-dimensional trans-Sasakian manifold of constant type `(a, b)`
is an $\eta$-Einstein manifold. -/
theorem lemma_6_1
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hES : IsEinsteinSemiSymmetric I M) :
    ∃ c₁ c₂ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ c₁ ∧ ContMDiff I 𝓘(ℝ) ∞ c₂ ∧
      TauCeti.Manifold.IsEtaEinstein I (fun x u ↦ S.η x u) c₁ c₂ := by
  by_cases hab : a ^ 2 = b ^ 2
  · have hc₁ : ContMDiff I 𝓘(ℝ) ∞
        (fun x ↦ (leviCivitaConnection I M).scalarCurvature x / 2 - (a ^ 2 - b ^ 2)) :=
      ((leviCivitaConnection I M).contMDiff_scalarCurvature.div_const 2).sub contMDiff_const
    have hc₂ : ContMDiff I 𝓘(ℝ) ∞
        (fun x ↦ -((leviCivitaConnection I M).scalarCurvature x / 2 - 3 * (a ^ 2 - b ^ 2))) :=
      (((leviCivitaConnection I M).contMDiff_scalarCurvature.div_const 2).sub contMDiff_const).neg
    refine ⟨fun x ↦ (leviCivitaConnection I M).scalarCurvature x / 2 - (a ^ 2 - b ^ 2),
      fun x ↦ -((leviCivitaConnection I M).scalarCurvature x / 2 - 3 * (a ^ 2 - b ^ 2)),
      hc₁, hc₂, fun x u v ↦ ?_⟩
    rw [h.ricciTensor_const hdim x u v]
    ring
  · refine ⟨fun _ ↦ 2 * (a ^ 2 - b ^ 2), fun _ ↦ 0, contMDiff_const, contMDiff_const,
      fun x u v ↦ ?_⟩
    rw [ricciTensor_eq_of_isEinsteinSemiSymmetric h hdim hES hab x u v]
    ring

/-- **Theorem 6.2** (`theorem_6_1`): If a nonempty $3$-dimensional trans-Sasakian manifold `(M,
g)` of constant type `(a, b)` with
`a² ≠ b²` is Einstein semi-symmetric and admits an $\eta$-Einstein soliton `(g, ξ, λ, μ)`, then
`(M, g)` is an Einstein manifold of constant scalar curvature `r = 6 λ + 6 b` and the soliton is
expanding, steady, or shrinking according as `b (b + 1) < a²`, `a² = b (b + 1)`, or
`a² < b (b + 1)` respectively. -/
theorem theorem_6_1 [Nonempty M]
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hES : IsEinsteinSemiSymmetric I M)
    (hab : a ^ 2 ≠ b ^ 2) :
    (leviCivitaConnection I M).IsEinstein ∧
    (∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 6 * lam + 6 * b) ∧
    (IsExpandingSoliton lam ↔ b * (b + 1) < a ^ 2) ∧
    (IsSteadySoliton lam ↔ a ^ 2 = b * (b + 1)) ∧
    (IsShrinkingSoliton lam ↔ a ^ 2 < b * (b + 1)) := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨e, he2, -, -, -⟩ := S.exists_phiOrthonormalBasis hdim x₀
  have hη0 : S.η x₀ (e 0) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have h1 := ricciTensor_eq_of_isEinsteinSemiSymmetric h hdim hES hab x₀ (e 0) (e 0)
  rw [ricciTensor_eq_of_reeb_soliton h hsol x₀ (e 0) (e 0), e.inner_eq_one, hη0] at h1
  have h2 := ricciTensor_eq_of_isEinsteinSemiSymmetric h hdim hES hab x₀ (S.ξ x₀) (S.ξ x₀)
  rw [ricciTensor_ξ_of_reeb_soliton h hsol x₀ (S.ξ x₀), S.inner_ξ_ξ, S.η_ξ] at h2
  have hmu : mu = b := by linarith
  have hr : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 6 * lam + 6 * b := by
    intro x
    rw [scalarCurvature_eq_six_mul_of_reeb_soliton h hdim hsol x, hmu]
    ring
  have hlam : lam = (a ^ 2 - b ^ 2) - b := lambda_eq_of_reeb_soliton h hdim hsol x₀
  refine ⟨isEinstein_of_ricciTensor_eq_smul hdim (c := fun _ ↦ 2 * (a ^ 2 - b ^ 2))
    (ricciTensor_eq_of_isEinsteinSemiSymmetric h hdim hES hab), hr, ?_, ?_, ?_⟩
  · simp only [isExpandingSoliton_iff, hlam]; constructor <;> intro hgt <;> nlinarith
  · simp only [isSteadySoliton_iff, hlam]; constructor <;> intro heq <;> nlinarith
  · simp only [isShrinkingSoliton_iff, hlam]; constructor <;> intro hlt <;> nlinarith

end Section6

/-! ### Section 7: $C$-Bochner Curvature Condition $B(\xi, X) \cdot S = 0$ -/

section Section7

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : TauCeti.Manifold.AlmostContactMetricStructure I M} {a b lam mu : ℝ}

/-- Evaluation of the $C$-Bochner curvature tensor with first slot `ξ` (Equation (7.6)). -/
private theorem cBochnerCurvatureTensor_ξ_left (x : M) (v w : TangentSpace I x) :
    cBochnerCurvatureTensor I S x (S.ξ x) v w =
      (leviCivitaConnection I M).curvatureTensor x (S.ξ x) v w +
        (1 / 6 : ℝ) •
          ((leviCivitaConnection I M).ricciTensor x (S.ξ x) w • v -
            inner ℝ v w • TauCeti.Manifold.ricciOperator I x (S.ξ x) +
            (S.η x v * S.η x w) • TauCeti.Manifold.ricciOperator I x (S.ξ x) -
            (S.η x v * (leviCivitaConnection I M).ricciTensor x (S.ξ x) w) • S.ξ x) +
        (4 / 6 : ℝ) • (S.η x w • v - inner ℝ v w • S.ξ x) := by
  simp only [cBochnerCurvatureTensor_apply, S.φ_ξ, S.η_ξ, S.inner_ξ_left, map_zero,
    LinearMap.zero_apply, inner_zero_left, zero_smul, one_mul]
  module

/-- Key dichotomy for `B(ξ, u) · S = 0`: `(b - μ) (r(x) - (14 λ + 2 μ + 12 b - 8)) = 0`. -/
private theorem cBochner_dichotomy
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hBS : ∀ (x : M) (u p q : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x
          (cBochnerCurvatureTensor I S x (S.ξ x) u p) q +
        (leviCivitaConnection I M).ricciTensor x p
          (cBochnerCurvatureTensor I S x (S.ξ x) u q) = 0) (x : M) :
    (b - mu) *
      ((leviCivitaConnection I M).scalarCurvature x - (14 * lam + 2 * mu + 12 * b - 8)) = 0 := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  obtain ⟨e, he2, -, -, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (e 0) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have hric_ξ_0 : (leviCivitaConnection I M).ricciTensor x (S.ξ x) (e 0) = 0 := by
    rw [IsMetricCompatible.ricciTensor_comm cov hmc ht,
      ricciTensor_ξ_of_reeb_soliton h hsol x (e 0), hη0, mul_zero]
  have hric_ξ_ξ : (leviCivitaConnection I M).ricciTensor x (S.ξ x) (S.ξ x) =
      (leviCivitaConnection I M).scalarCurvature x / 2 - lam - mu := by
    rw [ricciTensor_ξ_of_reeb_soliton h hsol x (S.ξ x), S.η_ξ, mul_one]
  have heq := hBS x (e 0) (e 0) (S.ξ x)
  rw [cBochnerCurvatureTensor_ξ_left, cBochnerCurvatureTensor_ξ_left,
    curvatureTensor_ξ_left h hdim x (e 0) (e 0),
    curvatureTensor_ξ_ξ h hdim x (e 0),
    e.inner_eq_one, hη0, S.η_ξ, S.inner_ξ_right,
    ricciOperator_ξ_of_reeb_soliton h hsol x, hric_ξ_0, hric_ξ_ξ] at heq
  simp only [one_smul, zero_smul, sub_zero, zero_sub, mul_zero, zero_mul, add_zero,
    map_add, map_smul, map_neg, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply,
    smul_eq_mul, hric_ξ_ξ,
    ricciTensor_eq_of_reeb_soliton h hsol x (e 0) (e 0),
    e.inner_eq_one, hη0] at heq
  have hlam := lambda_eq_of_reeb_soliton h hdim hsol x
  linear_combination -12 * heq - 12 * (b - mu) * hlam

/-- If a $3$-dimensional trans-Sasakian manifold `(M, g)` of constant type `(a, b)`
admits an $\eta$-Einstein soliton `(g, ξ, λ, μ)` satisfying `B(ξ, u) · S = 0`, then either
`(M, g)` is an Einstein manifold or `(M, g)` has constant scalar curvature
`r = 14 λ + 2 μ + 12 b - 8`. -/
theorem theorem_7_1
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hBS : ∀ (x : M) (u p q : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x
          (cBochnerCurvatureTensor I S x (S.ξ x) u p) q +
        (leviCivitaConnection I M).ricciTensor x p
          (cBochnerCurvatureTensor I S x (S.ξ x) u q) = 0) :
    (leviCivitaConnection I M).IsEinstein ∨
      ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 14 * lam + 2 * mu + 12 * b - 8 := by
  by_cases hmu : b - mu = 0
  · left
    refine isEinstein_of_ricciTensor_eq_smul hdim
      (c := fun x ↦ (leviCivitaConnection I M).scalarCurvature x / 2 - lam - b) ?_
    intro x u v
    rw [ricciTensor_eq_of_reeb_soliton h hsol x u v, hmu]
    ring
  · right
    intro x
    have hr := (mul_eq_zero.mp (cBochner_dichotomy h hdim hsol hBS x)).resolve_left hmu
    linarith

/-- **Corollary 7.2** (`corollary_7_1`): If a nonempty $3$-dimensional trans-Sasakian manifold
`(M, g)` of constant type `(a, b)`
admits an $\eta$-Einstein soliton `(g, ξ, λ, μ)` with `μ ≠ b` and `B(ξ, u) · S = 0`, then the
soliton is expanding, steady, or shrinking according as `b < 1`, `b = 1`, or `1 < b`
respectively. -/
theorem corollary_7_1 [Nonempty M]
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hBS : ∀ (x : M) (u p q : TangentSpace I x),
      (leviCivitaConnection I M).ricciTensor x
          (cBochnerCurvatureTensor I S x (S.ξ x) u p) q +
        (leviCivitaConnection I M).ricciTensor x p
          (cBochnerCurvatureTensor I S x (S.ξ x) u q) = 0)
    (hmu : mu ≠ b) :
    (IsExpandingSoliton lam ↔ b < 1) ∧
    (IsSteadySoliton lam ↔ b = 1) ∧
    (IsShrinkingSoliton lam ↔ 1 < b) := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hbm : b - mu ≠ 0 := sub_ne_zero.mpr hmu.symm
  have hr14 := (mul_eq_zero.mp (cBochner_dichotomy h hdim hsol hBS x₀)).resolve_left hbm
  have hr6 := scalarCurvature_eq_six_mul_of_reeb_soliton h hdim hsol x₀
  refine ⟨?_, ?_, ?_⟩
  · simp only [isExpandingSoliton_iff]; constructor <;> intro hlt <;> linarith
  · simp only [isSteadySoliton_iff]; constructor <;> intro heq <;> linarith
  · simp only [isShrinkingSoliton_iff]; constructor <;> intro hgt <;> linarith

end Section7

/-! ### Section 8: Ricci-Curvature Derivation $S(\xi, X) \cdot R = 0$ -/

section Section8

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : TauCeti.Manifold.AlmostContactMetricStructure I M} {a b lam mu : ℝ}

/-- If a $3$-dimensional trans-Sasakian manifold `(M, g)` of constant type `(a, b)` admits an
$\eta$-Einstein soliton `(g, ξ, λ, μ)` satisfying `S(ξ, u) · R = 0`, then `(M, g)` has constant
scalar curvature `r = 6 λ + 6 b`. -/
theorem theorem_8_1
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hSR : ∀ (x : M) (u p q w : TangentSpace I x),
      ricciCurvatureDerivation I S x u p q w = 0) :
    ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 6 * lam + 6 * b := by
  intro x
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero I (M := M)
  obtain ⟨e, he2, -, -, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (e 0) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have hη1 : S.η x (e 1) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have h01 : inner ℝ (e 0) (e 1) = 0 := e.inner_eq_zero (by decide)
  have hric_0ξ : (leviCivitaConnection I M).ricciTensor x (e 0) (S.ξ x) = 0 := by
    rw [ricciTensor_ξ_of_reeb_soliton h hsol x (e 0), hη0, mul_zero]
  have hric_ξ0 : (leviCivitaConnection I M).ricciTensor x (S.ξ x) (e 0) = 0 := by
    rw [IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M) hmc ht, hric_0ξ]
  have hric_1ξ : (leviCivitaConnection I M).ricciTensor x (e 1) (S.ξ x) = 0 := by
    rw [ricciTensor_ξ_of_reeb_soliton h hsol x (e 1), hη1, mul_zero]
  have hric_ξ1 : (leviCivitaConnection I M).ricciTensor x (S.ξ x) (e 1) = 0 := by
    rw [IsMetricCompatible.ricciTensor_comm (leviCivitaConnection I M) hmc ht, hric_1ξ]
  have hric_00 : (leviCivitaConnection I M).ricciTensor x (e 0) (e 0) =
      (leviCivitaConnection I M).scalarCurvature x / 2 - lam - b := by
    rw [ricciTensor_eq_of_reeb_soliton h hsol x (e 0) (e 0), e.inner_eq_one, hη0]; ring
  have hric_01 : (leviCivitaConnection I M).ricciTensor x (e 0) (e 1) = 0 := by
    rw [ricciTensor_eq_of_reeb_soliton h hsol x (e 0) (e 1), h01, hη0, hη1]; ring
  have hric_ξξ : (leviCivitaConnection I M).ricciTensor x (S.ξ x) (S.ξ x) =
      (leviCivitaConnection I M).scalarCurvature x / 2 - lam - mu := by
    rw [ricciTensor_ξ_of_reeb_soliton h hsol x (S.ξ x), S.η_ξ, mul_one]
  have hself : ∀ v z : TangentSpace I x,
      (leviCivitaConnection I M).curvatureTensor x v v z = 0 := by
    intro v z
    have h0 := congrArg (fun L ↦ L z) ((leviCivitaConnection I M).curvatureTensor_antisymm x v v)
    simp only [LinearMap.neg_apply] at h0
    have hsmul : (2 : ℝ) • (leviCivitaConnection I M).curvatureTensor x v v z = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h0
    exact (smul_eq_zero.mp hsmul).resolve_left two_ne_zero
  have hmu : mu = b := by
    by_cases hab : a ^ 2 = b ^ 2
    · have hab0 : a * b = 0 := h.mul_eq_zero_of_const_α hdim x
      have ha0 : a = 0 := by
        rcases mul_eq_zero.mp hab0 with rfl | hb0
        · rfl
        · simpa [hb0] using hab
      have hb0 : b = 0 := by
        rcases mul_eq_zero.mp hab0 with ha0' | rfl
        · simpa [ha0'] using hab.symm
        · rfl
      have hlam0 : lam = 0 := by
        have hlam := lambda_eq_of_reeb_soliton h hdim hsol x
        rw [ha0, hb0] at hlam
        linarith
      have hcos : S.IsCosymplectic := by
        have ha_fun : (fun _ : M ↦ a) = 0 := funext fun _ ↦ ha0
        have hb_fun : (fun _ : M ↦ b) = 0 := funext fun _ ↦ hb0
        rwa [ha_fun, hb_fun] at h
      have hmg0 : TauCeti.Manifold.mgradient I (0 : M → ℝ) x = 0 := by
        apply ext_inner_left ℝ
        intro v
        rw [TauCeti.Manifold.inner_mgradient_right, inner_zero_right]
        change mvfderiv I (fun _ : M ↦ (0 : ℝ)) x v = 0
        rw [mvfderiv_const]
        rfl
      have hR011 : (leviCivitaConnection I M).curvatureTensor x (e 0) (e 1) (e 1) =
          ((leviCivitaConnection I M).scalarCurvature x / 2) • e 0 := by
        have hcur := hcos.curvatureTensor_eq hdim x (e 0) (e 1) (e 1)
        have hmv0 : ∀ v : TangentSpace I x, mvfderiv I (0 : M → ℝ) x v = 0 := fun v ↦ by
          change mvfderiv I (fun _ : M ↦ (0 : ℝ)) x v = 0
          rw [mvfderiv_const]; rfl
        simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          sub_zero, mul_zero, hmv0, hmg0, add_zero, sub_self, zero_smul,
          hη0, hη1, e.inner_eq_one, h01] at hcur
        simpa using hcur
      have hRξ11 : (leviCivitaConnection I M).curvatureTensor x (S.ξ x) (e 1) (e 1) = 0 := by
        rw [curvatureTensor_ξ_left h hdim x (e 1) (e 1), hab, sub_self, zero_smul]
      have heq := congrArg (fun v ↦ inner ℝ v (S.ξ x))
        (hSR x (e 0) (e 0) (e 1) (e 1))
      rw [ricciCurvatureDerivation_apply] at heq
      simp only [hR011, hRξ11, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hric_00, hric_01, hric_ξ0, hric_ξ1, zero_smul, sub_zero,
        map_zero, LinearMap.zero_apply, sub_self, inner_sub_left, inner_smul_left,
        inner_zero_left, RCLike.conj_to_real, S.inner_ξ_ξ, mul_one, mul_zero] at heq
      have hscal : (leviCivitaConnection I M).scalarCurvature x = 2 * mu := by
        rw [scalarCurvature_eq_six_mul_of_reeb_soliton h hdim hsol x, hlam0, hb0]
        ring
      have hsq : mu ^ 2 = 0 := by
        rw [hscal, hlam0, hb0] at heq
        nlinarith
      have hmu0 : mu = 0 := sq_eq_zero_iff.mp hsq
      rw [hmu0, hb0]
    · have heq := congrArg (fun v ↦ inner ℝ v (S.ξ x))
        (hSR x (e 0) (S.ξ x) (e 0) (S.ξ x))
      rw [ricciCurvatureDerivation_apply] at heq
      simp only [curvatureTensor_ξ_ξ h hdim x (e 0),
        curvatureTensor_ξ_left h hdim x (e 0) (e 0), e.inner_eq_one, hη0,
        zero_smul, sub_zero, one_smul, zero_sub, smul_zero, map_sub, map_neg, map_smul,
        map_zero, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
        hric_0ξ, hric_ξ0, hric_00, hric_ξξ, hself,
        S.inner_ξ_right, S.η_ξ] at heq
      have hprod : (a ^ 2 - b ^ 2) * (b - mu) = 0 := by linarith
      have hbm : b - mu = 0 := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hab)
      linarith
  rw [scalarCurvature_eq_six_mul_of_reeb_soliton h hdim hsol x, hmu]
  ring

end Section8

/-! ### Section 9: Torse-Forming Reeb Vector Field -/

section Section9

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : TauCeti.Manifold.AlmostContactMetricStructure I M} {a b lam mu : ℝ}
  {f : M → ℝ} {gamma : Π x : M, TangentSpace I x →L[ℝ] ℝ}

/-- For a torse-forming Reeb vector field `ξ` with potential `f`, `∇_u ξ = f(x) (u - η(u) ξ)`
(Equation (9.5)). -/
private theorem covDeriv_ξ_of_isTorseFormingField
    (htf : IsTorseFormingField I S.ξ f gamma) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M) S.ξ x u = f x • (u - S.η x u • S.ξ x) := by
  have hcov := (_root_.Manifold.isTorseFormingField_iff I S.ξ f gamma).mp htf.toManifold x u
  have hη : S.η x ((leviCivitaConnection I M) S.ξ x u) = 0 := S.η_covDeriv_ξ x u
  rw [hcov, map_add, map_smul, map_smul, S.η_ξ, smul_eq_mul, smul_eq_mul, mul_one] at hη
  have hgam : gamma x u = -f x * S.η x u := by linarith
  rw [hcov, hgam, smul_sub, smul_smul]
  module

/-- Metric Lie derivative along a torse-forming Reeb vector field `ξ` (Equation (9.6)). -/
private theorem lieDerivMetric_ξ_of_isTorseFormingField
    (htf : IsTorseFormingField I S.ξ f gamma) (x : M) (u v : TangentSpace I x) :
    TauCeti.Manifold.lieDerivMetric I S.ξ x u v =
      2 * f x * (inner ℝ u v - S.η x u * S.η x v) := by
  rw [TauCeti.Manifold.lieDerivMetric_apply,
    covDeriv_ξ_of_isTorseFormingField htf x u,
    covDeriv_ξ_of_isTorseFormingField htf x v,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right,
    S.inner_ξ_left, S.inner_ξ_right, real_inner_comm v u]
  ring

/-- Explicit Ricci tensor formula for an $\eta$-Einstein soliton `(g, ξ, λ, μ)` with
torse-forming Reeb vector field `ξ` (Equation (9.7)). -/
private theorem ricciTensor_eq_of_torseForming_soliton
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (htf : IsTorseFormingField I S.ξ f gamma) (x : M) (u v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x u v =
      ((leviCivitaConnection I M).scalarCurvature x / 2 - lam - f x) * inner ℝ u v +
        (f x - mu) * S.η x u * S.η x v := by
  have heq := hsol.soliton_eq x u v
  rw [lieDerivMetric_ξ_of_isTorseFormingField htf x u v] at heq
  linarith

/-- If a $3$-dimensional trans-Sasakian manifold `(M, g)` of constant type `(a, b)`
admits an $\eta$-Einstein soliton `(g, ξ, λ, μ)` whose Reeb vector field `ξ` is torse-forming
with potential function `f`, then `(M, g)` is an $\eta$-Einstein manifold and at every point `x`
the soliton is expanding, steady, or shrinking according as `f(x) < a² - b²`, `f(x) = a² - b²`,
or `a² - b² < f(x)` respectively. -/
theorem theorem_9_1
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (htf : IsTorseFormingField I S.ξ f gamma) :
    (∃ c₁ c₂ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ c₁ ∧ ContMDiff I 𝓘(ℝ) ∞ c₂ ∧
      TauCeti.Manifold.IsEtaEinstein I (fun x u ↦ S.η x u) c₁ c₂) ∧
    ∀ x : M,
      (IsExpandingSoliton lam ↔ f x < a ^ 2 - b ^ 2) ∧
      (IsSteadySoliton lam ↔ f x = a ^ 2 - b ^ 2) ∧
      (IsShrinkingSoliton lam ↔ a ^ 2 - b ^ 2 < f x) := by
  have hc₁ : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ (leviCivitaConnection I M).scalarCurvature x / 2 - lam - f x) :=
    (((leviCivitaConnection I M).contMDiff_scalarCurvature.div_const 2).sub contMDiff_const).sub
      htf.contMDiff_f
  have hc₂ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ f x - mu) := htf.contMDiff_f.sub contMDiff_const
  refine ⟨⟨fun x ↦ (leviCivitaConnection I M).scalarCurvature x / 2 - lam - f x,
    fun x ↦ f x - mu, hc₁, hc₂,
    fun x u v ↦ ricciTensor_eq_of_torseForming_soliton hsol htf x u v⟩, ?_⟩
  intro x
  obtain ⟨e, he2, -, -, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (e 0) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have hη1 : S.η x (e 1) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have hη2 : S.η x (e 2) = 1 := by rw [he2, S.η_ξ]
  have hric_ξ := ricciTensor_eq_of_torseForming_soliton hsol htf x (S.ξ x) (S.ξ x)
  rw [h.ricciTensor_ξ_const hdim x (S.ξ x), S.inner_ξ_ξ, S.η_ξ] at hric_ξ
  have htr := (leviCivitaConnection I M).scalarCurvature_eq_sum x e
  rw [Fin.sum_univ_three,
    ricciTensor_eq_of_torseForming_soliton hsol htf x (e 0) (e 0),
    ricciTensor_eq_of_torseForming_soliton hsol htf x (e 1) (e 1),
    ricciTensor_eq_of_torseForming_soliton hsol htf x (e 2) (e 2),
    e.inner_eq_one, e.inner_eq_one, e.inner_eq_one, hη0, hη1, hη2] at htr
  have hlam : lam = (a ^ 2 - b ^ 2) - f x := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [isExpandingSoliton_iff, hlam]; constructor <;> intro hlt <;> linarith
  · simp only [isSteadySoliton_iff, hlam]; constructor <;> intro heq <;> linarith
  · simp only [isShrinkingSoliton_iff, hlam]; constructor <;> intro hgt <;> linarith

end Section9

end Papers.arxiv_2104_04791

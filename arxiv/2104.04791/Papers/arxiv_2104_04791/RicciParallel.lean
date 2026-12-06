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

public import Papers.arxiv_2104_04791.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# $\eta$-Einstein Solitons with Codazzi and Cyclic Parallel Ricci Tensor

Section 4 results of Ganguly, Dey, and Bhattacharyya (`arXiv:2104.04791`): $\eta$-Einstein
solitons `(g, ξ, λ, μ)` on $3$-dimensional trans-Sasakian manifolds of constant type `(α, β)`
whose Ricci tensor is either of Codazzi type or cyclic parallel.

## Main declarations
- `Papers.arxiv_2104_04791.HasCodazziRicciTensor`: non-vanishing Ricci tensor satisfying the
  Codazzi identity `(∇_u Ric)(v, w) = (∇_v Ric)(u, w)`.
- `Papers.arxiv_2104_04791.HasCyclicParallelRicciTensor`: non-vanishing Ricci tensor satisfying
  the cyclic parallel identity `(∇_u Ric)(v, w) + (∇_v Ric)(w, u) + (∇_w Ric)(u, v) = 0`.
- `Papers.arxiv_2104_04791.derivRicciTensor_eq_of_reeb_soliton`: explicit formula for
  `(∇_u Ric)(v, w)` along a Reeb $\eta$-Einstein soliton (Equations (4.2), (4.3), (4.8)).
- `Papers.arxiv_2104_04791.theorem_4_1` (Theorem 4.1),
  `Papers.arxiv_2104_04791.corollary_4_1` (Corollary 4.2),
  `Papers.arxiv_2104_04791.isCosymplectic_and_isSteadySoliton_of_codazzi`,
  `Papers.arxiv_2104_04791.theorem_4_2` (Theorem 4.3): reduction to $\beta$-Kenmotsu (and sharply
  cosymplectic steady) geometry and soliton classification for `μ ≠ β`, and Einstein rigidity with
  scalar curvature `r = 6λ + 6β` for `α ≠ 0`, in the Codazzi case.
- `Papers.arxiv_2104_04791.theorem_4_3` (Theorem 4.4),
  `Papers.arxiv_2104_04791.corollary_4_2` (Corollary 4.5),
  `Papers.arxiv_2104_04791.theorem_4_4` (Theorem 4.6): reduction to $\alpha$-Sasakian geometry for
  `μ ≠ β`, expanding soliton classification for `μ ≠ β` and `α ≠ 0`, and Einstein rigidity with
  scalar curvature `r = 6λ + 6β` for `β ≠ 0`, in the cyclic parallel case.

## Source correspondence
- `main.tex` (Section 4, Definitions 4.1–4.2, Equations (4.1)–(4.10),
  Theorems 4.1, 4.3, 4.4, 4.6, Corollaries 4.2, 4.5).

## Formalization Notes
See `README.md ## Formalization Notes` for full details:
- In Corollary 4.5 (`main.tex:427-430`, Lean `corollary_4_2`), deducing `λ = α² > 0` from `β = 0`
  requires `α ≠ 0`; when `α = β = 0` (e.g., cosymplectic $S^2 \times \mathbb{R}$), `λ = 0` gives a
  steady soliton.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2104_04791

/-! ### Codazzi and Cyclic Parallel Ricci Tensor Definitions -/

section RicciParallelDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A Riemannian manifold has **Codazzi type Ricci tensor** if its Ricci tensor is non-zero and
satisfies `(∇_u Ric)(v, w) = (∇_v Ric)(u, w)` for all tangent vectors `u, v, w` (Definition 4.1;
note `derivRicciTensor x v w u = (∇_u Ric)(v, w)`). -/
@[expose, nolint defsWithUnderscore] def HasCodazziRicciTensor : Prop :=
  (∃ (x : M) (u v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x u v ≠ 0) ∧
    ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).derivRicciTensor x v w u =
        (leviCivitaConnection I M).derivRicciTensor x u w v

/-- A Riemannian manifold has **cyclic parallel Ricci tensor** if its Ricci tensor is non-zero and
satisfies `(∇_u Ric)(v, w) + (∇_v Ric)(w, u) + (∇_w Ric)(u, v) = 0` for all tangent vectors
`u, v, w` (Definition 4.2). -/
@[expose, nolint defsWithUnderscore] def HasCyclicParallelRicciTensor : Prop :=
  (∃ (x : M) (u v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x u v ≠ 0) ∧
    ∀ (x : M) (u v w : TangentSpace I x),
      (leviCivitaConnection I M).derivRicciTensor x v w u +
        (leviCivitaConnection I M).derivRicciTensor x w u v +
        (leviCivitaConnection I M).derivRicciTensor x u v w = 0

/-- Definitional characterization of `HasCodazziRicciTensor`. -/
@[simp, grind =]
theorem hasCodazziRicciTensor_iff :
    HasCodazziRicciTensor I M ↔
      (∃ (x : M) (u v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x u v ≠ 0) ∧
        ∀ (x : M) (u v w : TangentSpace I x),
          (leviCivitaConnection I M).derivRicciTensor x v w u =
            (leviCivitaConnection I M).derivRicciTensor x u w v :=
  Iff.rfl

/-- Definitional characterization of `HasCyclicParallelRicciTensor`. -/
@[simp, grind =]
theorem hasCyclicParallelRicciTensor_iff :
    HasCyclicParallelRicciTensor I M ↔
      (∃ (x : M) (u v : TangentSpace I x), (leviCivitaConnection I M).ricciTensor x u v ≠ 0) ∧
        ∀ (x : M) (u v w : TangentSpace I x),
          (leviCivitaConnection I M).derivRicciTensor x v w u +
            (leviCivitaConnection I M).derivRicciTensor x w u v +
            (leviCivitaConnection I M).derivRicciTensor x u v w = 0 :=
  Iff.rfl

end RicciParallelDefs

/-! ### Section 4: Codazzi and Cyclic Parallel Ricci Tensor Results -/

section Section4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {S : TauCeti.Manifold.AlmostContactMetricStructure I M} {a b lam mu : ℝ}

/-- Covariant derivative `(∇_u Ric)(v, w)` of the Ricci tensor of an $\eta$-Einstein soliton
`(g, ξ, λ, μ)` on a $3$-dimensional trans-Sasakian manifold of constant type `(a, b)`
(Equations (4.2), (4.3), (4.8)). -/
theorem derivRicciTensor_eq_of_reeb_soliton
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).derivRicciTensor x v w u =
      (b - mu) *
        ((-a * inner ℝ (S.φ x u) v + b * inner ℝ (S.φ x u) (S.φ x v)) * S.η x w +
          S.η x v * (-a * inner ℝ (S.φ x u) w + b * inner ℝ (S.φ x u) (S.φ x w))) := by
  let cov := leviCivitaConnection I M
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  obtain ⟨U, -, hUx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, hVx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W, hW, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hVd : MDiffAt (T% V) x := hV.contMDiffAt.mdifferentiableAt (by simp)
  have hWd : MDiffAt (T% W) x := hW.contMDiffAt.mdifferentiableAt (by simp)
  let c : ℝ := (6 * lam + 4 * b + 2 * mu) / 2 - lam - b
  have hric : ∀ (y : M) (p q : TangentSpace I y),
      cov.ricciTensor y p q = c * inner ℝ p q + (b - mu) * S.η y p * S.η y q := by
    intro y p q
    rw [ricciTensor_eq_of_reeb_soliton h hsol y p q,
      scalarCurvature_eq_six_mul_of_reeb_soliton h hdim hsol y]
  let f₁ : M → ℝ := fun y ↦ c * inner ℝ (V y) (W y)
  let f₂ : M → ℝ := fun y ↦ (b - mu) * (S.η y (V y) * S.η y (W y))
  have hVW : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (V y) (W y)) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y) hV hW
  have hVWd : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ inner ℝ (V y) (W y)) x :=
    hVW.contMDiffAt.mdifferentiableAt (by simp)
  have hηV : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (V y)) := S.contMDiff_η_apply hV
  have hηW : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ S.η y (W y)) := S.contMDiff_η_apply hW
  have hηVd : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ S.η y (V y)) x :=
    hηV.contMDiffAt.mdifferentiableAt (by simp)
  have hηWd : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ S.η y (W y)) x :=
    hηW.contMDiffAt.mdifferentiableAt (by simp)
  have hf₁d : MDifferentiableAt I 𝓘(ℝ) f₁ x := mdifferentiableAt_const.mul hVWd
  have hf₂d : MDifferentiableAt I 𝓘(ℝ) f₂ x := mdifferentiableAt_const.mul (hηVd.mul hηWd)
  have hfun : (fun y ↦ cov.ricciTensor y (V y) (W y)) = f₁ + f₂ := by
    funext y
    change cov.ricciTensor y (V y) (W y) = f₁ y + f₂ y
    rw [hric y (V y) (W y)]
    dsimp only [f₁, f₂]
    ring
  have hdf₁ : mvfderiv I f₁ x (U x) =
      c * (inner ℝ (cov V x (U x)) (W x) + inner ℝ (V x) (cov W x (U x))) := by
    have hf₁_eq : f₁ = (fun _ : M ↦ c) * fun y ↦ inner ℝ (V y) (W y) := rfl
    rw [hf₁_eq, mvfderiv_mul (I := I) mdifferentiableAt_const hVWd]
    simp only [smul_apply, mvfderiv_const, smul_zero, add_zero, smul_eq_mul,
      hmc.mvfderiv_inner_eq U hVd hWd]
    rfl
  have hdf₂ : mvfderiv I f₂ x (U x) =
      (b - mu) * (mvfderiv I (fun y ↦ S.η y (V y)) x (U x) * S.η x (W x) +
        S.η x (V x) * mvfderiv I (fun y ↦ S.η y (W y)) x (U x)) := by
    have hf₂_eq : f₂ =
        (fun _ : M ↦ b - mu) * ((fun y ↦ S.η y (V y)) * fun y ↦ S.η y (W y)) := rfl
    rw [hf₂_eq, mvfderiv_mul (I := I) mdifferentiableAt_const (hηVd.mul hηWd)]
    simp only [add_apply, smul_apply, mvfderiv_const, smul_zero, add_zero,
      smul_eq_mul, mvfderiv_mul (I := I) hηVd hηWd]
    ring
  have hcovηV := h.covDerivEta_eq U hV x
  rw [TauCeti.Manifold.AlmostContactMetricStructure.covDerivEta_def] at hcovηV
  have hcovηW := h.covDerivEta_eq U hW x
  rw [TauCeti.Manifold.AlmostContactMetricStructure.covDerivEta_def] at hcovηW
  have hderiv := cov.derivRicciTensor_apply hVd hWd (U x)
  rw [hfun, mvfderiv_add hf₁d hf₂d, add_apply, hdf₁, hdf₂,
    hric x (cov V x (U x)) (W x), hric x (V x) (cov W x (U x))] at hderiv
  rw [← hUx, ← hVx, ← hWx]
  change cov.derivRicciTensor x (V x) (W x) (U x) = _
  rw [hderiv, hVx, hWx, hUx]
  have hsubV : mvfderiv I (fun y ↦ S.η y (V y)) x u - S.η x (cov V x u) =
      -a * inner ℝ (S.φ x u) v + b * inner ℝ (S.φ x u) (S.φ x v) := by
    simpa only [hUx, hVx] using hcovηV
  have hsubW : mvfderiv I (fun y ↦ S.η y (W y)) x u - S.η x (cov W x u) =
      -a * inner ℝ (S.φ x u) w + b * inner ℝ (S.φ x u) (S.φ x w) := by
    simpa only [hUx, hWx] using hcovηW
  linear_combination (b - mu) * S.η x w * hsubV + (b - mu) * S.η x v * hsubW

/-- Algebraic consequence `a * (mu - b) = 0` of a Codazzi Ricci tensor (Equation (4.4)). -/
private theorem a_mul_mu_sub_b_eq_zero_of_codazzi
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hcod : HasCodazziRicciTensor I M) :
    a * (mu - b) = 0 := by
  obtain ⟨x, -, -, -⟩ := hcod.1
  obtain ⟨e, he2, hφ0, hφ1, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (e 0) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have hη1 : S.η x (e 1) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have h01 : inner ℝ (e 0) (e 1) = 0 := e.inner_eq_zero (by decide)
  have h10 : inner ℝ (e 1) (e 0) = 0 := e.inner_eq_zero (by decide)
  have hc := hcod.2 x (e 0) (e 1) (S.ξ x)
  rw [derivRicciTensor_eq_of_reeb_soliton h hdim hsol,
    derivRicciTensor_eq_of_reeb_soliton h hdim hsol] at hc
  simp only [S.η_ξ, S.φ_ξ, S.inner_ξ_right, inner_zero_right, inner_neg_left, inner_neg_right,
    hφ0, hφ1, hη0, hη1, e.inner_eq_one, h01, h10, neg_zero] at hc
  have h2 : 2 * (a * (mu - b)) = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Evaluating the Codazzi identity `(∇_{e₀} Ric)(ξ, e₀) = (∇_ξ Ric)(e₀, e₀)` yields the
additional algebraic constraint `b * (b - mu) = 0`. -/
private theorem b_mul_b_sub_mu_eq_zero_of_codazzi
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hcod : HasCodazziRicciTensor I M) :
    b * (b - mu) = 0 := by
  obtain ⟨x, -, -, -⟩ := hcod.1
  obtain ⟨e, he2, hφ0, -, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (e 0) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have hη1 : S.η x (e 1) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have h10 : inner ℝ (e 1) (e 0) = 0 := e.inner_eq_zero (by decide)
  have hc := hcod.2 x (e 0) (S.ξ x) (e 0)
  rw [derivRicciTensor_eq_of_reeb_soliton h hdim hsol,
    derivRicciTensor_eq_of_reeb_soliton h hdim hsol] at hc
  simp only [S.η_ξ, S.φ_ξ, S.inner_ξ_right, inner_zero_left,
    hφ0, hη0, hη1, e.inner_eq_one, h10] at hc
  linarith

/-- Algebraic consequence `b * (b - mu) = 0` of a cyclic parallel Ricci tensor
(Equation (4.10)). -/
private theorem b_mul_b_sub_mu_eq_zero_of_cyclic
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hcyc : HasCyclicParallelRicciTensor I M) :
    b * (b - mu) = 0 := by
  obtain ⟨x, -, -, -⟩ := hcyc.1
  obtain ⟨e, he2, hφ0, -, -⟩ := S.exists_phiOrthonormalBasis hdim x
  have hη0 : S.η x (e 0) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have hη1 : S.η x (e 1) = 0 := by rw [← S.inner_ξ_right, ← he2, e.inner_eq_zero (by decide)]
  have h10 : inner ℝ (e 1) (e 0) = 0 := e.inner_eq_zero (by decide)
  have hc := hcyc.2 x (e 0) (e 0) (S.ξ x)
  rw [derivRicciTensor_eq_of_reeb_soliton h hdim hsol,
    derivRicciTensor_eq_of_reeb_soliton h hdim hsol,
    derivRicciTensor_eq_of_reeb_soliton h hdim hsol] at hc
  simp only [S.η_ξ, S.φ_ξ, S.inner_ξ_right, inner_zero_right, inner_zero_left,
    hφ0, hη0, hη1, e.inner_eq_one, h10] at hc
  have h2 : 2 * (b * (b - mu)) = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- When `μ = b`, a $3$-dimensional trans-Sasakian manifold of constant type `(a, b)` admitting
an $\eta$-Einstein soliton `(g, ξ, λ, μ)` is Einstein with constant scalar curvature
`r = 6λ + 6b` (Equations (4.5)–(4.6)). -/
private theorem isEinstein_and_scalarCurvature_of_mu_eq_b
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hmu : mu = b) :
    (leviCivitaConnection I M).IsEinstein ∧
      ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 6 * lam + 6 * b := by
  have hr : ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 6 * lam + 6 * b := by
    intro x
    rw [scalarCurvature_eq_six_mul_of_reeb_soliton h hdim hsol x, hmu]
    ring
  refine ⟨(leviCivitaConnection I M).isEinstein_iff.mpr fun x ↦
    ((leviCivitaConnection I M).isEinsteinAt_iff x).mpr ?_, hr⟩
  ext u v
  rw [tracelessRicciTensor_apply, ricciTensor_eq_of_reeb_soliton h hsol x u v, hr x, hmu,
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq, hdim]
  simp only [LinearMap.zero_apply]
  norm_num
  ring

/-- **Theorem 4.1**: If a $3$-dimensional trans-Sasakian manifold `(M, g)` of constant type
`(a, b)` with `μ ≠ b` admits an $\eta$-Einstein soliton `(g, ξ, λ, μ)` and has Codazzi type
Ricci tensor, then `(M, g)` is a `b`-Kenmotsu manifold (`a = 0`). -/
theorem theorem_4_1
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hcod : HasCodazziRicciTensor I M)
    (hmu : mu ≠ b) :
    S.IsBetaKenmotsu (fun _ ↦ b) := by
  have ha : a = 0 :=
    (mul_eq_zero.mp (a_mul_mu_sub_b_eq_zero_of_codazzi h hdim hsol hcod)).resolve_right
      (sub_ne_zero.mpr hmu)
  have hfun : (fun _ : M ↦ a) = 0 := funext fun _ ↦ ha
  rwa [hfun] at h

/-- **Corollary 4.2** (`corollary_4_1`): If a nonempty $3$-dimensional trans-Sasakian manifold
`(M, g)` of constant
type `(a, b)` with `μ ≠ b` admits an $\eta$-Einstein soliton `(g, ξ, λ, μ)` and has Codazzi type
Ricci tensor, then the soliton is shrinking iff `b < -1 ∨ 0 < b`, steady iff `b = -1 ∨ b = 0`, and
expanding iff `-1 < b ∧ b < 0`. -/
theorem corollary_4_1 [Nonempty M]
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hcod : HasCodazziRicciTensor I M)
    (hmu : mu ≠ b) :
    (IsShrinkingSoliton lam ↔ b < -1 ∨ 0 < b) ∧
      (IsSteadySoliton lam ↔ b = -1 ∨ b = 0) ∧
      (IsExpandingSoliton lam ↔ -1 < b ∧ b < 0) := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have ha : a = 0 :=
    (mul_eq_zero.mp (a_mul_mu_sub_b_eq_zero_of_codazzi h hdim hsol hcod)).resolve_right
      (sub_ne_zero.mpr hmu)
  have hlam : lam = -b * (b + 1) := by
    have h0 := lambda_eq_of_reeb_soliton h hdim hsol x₀
    rw [ha] at h0
    linarith
  refine ⟨?_, ?_, ?_⟩
  · simp only [isShrinkingSoliton_iff, hlam]
    refine ⟨fun hlt ↦ ?_, ?_⟩
    · by_cases hb1 : b < -1
      · exact Or.inl hb1
      · by_cases hb0 : 0 < b
        · exact Or.inr hb0
        · exfalso; nlinarith
    · rintro (hb1 | hb0) <;> nlinarith
  · simp only [isSteadySoliton_iff, hlam]
    refine ⟨fun heq ↦ ?_, ?_⟩
    · rcases mul_eq_zero.mp heq with hb | hb1
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · rintro (rfl | rfl) <;> norm_num
  · simp only [isExpandingSoliton_iff, hlam]
    refine ⟨fun hgt ↦ ?_, fun ⟨hb1, hb0⟩ ↦ ?_⟩
    · refine ⟨?_, ?_⟩
      · by_contra hb1; nlinarith
      · by_contra hb0; nlinarith
    · nlinarith

/-- **Sharpness of Theorem 4.1 and Corollary 4.2**: Under `HasCodazziRicciTensor I M` and
`mu ≠ b`, evaluating `(∇_{e₀} Ric)(ξ, e₀) = (∇_ξ Ric)(e₀, e₀)` forces `b = 0` in addition to
`a = 0`, so `(M, g)` is cosymplectic (`a = 0 ∧ b = 0`) and the soliton is necessarily steady
(`lam = 0`). -/
theorem isCosymplectic_and_isSteadySoliton_of_codazzi
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hcod : HasCodazziRicciTensor I M)
    (hmu : mu ≠ b) :
    a = 0 ∧ b = 0 ∧ S.IsCosymplectic ∧ IsSteadySoliton lam := by
  obtain ⟨x₀, -, -, -⟩ := hcod.1
  have ha : a = 0 :=
    (mul_eq_zero.mp (a_mul_mu_sub_b_eq_zero_of_codazzi h hdim hsol hcod)).resolve_right
      (sub_ne_zero.mpr hmu)
  have hb : b = 0 :=
    (mul_eq_zero.mp (b_mul_b_sub_mu_eq_zero_of_codazzi h hdim hsol hcod)).resolve_right
      (sub_ne_zero.mpr hmu.symm)
  have hlam := lambda_eq_of_reeb_soliton h hdim hsol x₀
  have hcos : S.IsCosymplectic := by
    have ha_fun : (fun _ : M ↦ a) = 0 := funext fun _ ↦ ha
    have hb_fun : (fun _ : M ↦ b) = 0 := funext fun _ ↦ hb
    rwa [ha_fun, hb_fun] at h
  refine ⟨ha, hb, hcos, ?_⟩
  rw [isSteadySoliton_iff]
  rw [ha, hb] at hlam
  linarith

/-- **Theorem 4.3** (`theorem_4_2`): If a $3$-dimensional trans-Sasakian manifold `(M, g)` of
constant type
`(a, b)` with `a ≠ 0` admits an $\eta$-Einstein soliton `(g, ξ, λ, μ)` and has Codazzi type
Ricci tensor, then `(M, g)` is an Einstein manifold of constant scalar curvature `r = 6λ + 6b`. -/
theorem theorem_4_2
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hcod : HasCodazziRicciTensor I M)
    (ha : a ≠ 0) :
    (leviCivitaConnection I M).IsEinstein ∧
      ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 6 * lam + 6 * b := by
  have hmu : mu = b :=
    sub_eq_zero.mp
      ((mul_eq_zero.mp (a_mul_mu_sub_b_eq_zero_of_codazzi h hdim hsol hcod)).resolve_left ha)
  exact isEinstein_and_scalarCurvature_of_mu_eq_b h hdim hsol hmu

/-- **Theorem 4.4** (`theorem_4_3`): If a $3$-dimensional trans-Sasakian manifold `(M, g)` of
constant type
`(a, b)` with `μ ≠ b` admits an $\eta$-Einstein soliton `(g, ξ, λ, μ)` and has cyclic parallel
Ricci tensor, then `(M, g)` is an `a`-Sasakian manifold (`b = 0`). -/
theorem theorem_4_3
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hcyc : HasCyclicParallelRicciTensor I M)
    (hmu : mu ≠ b) :
    S.IsAlphaSasakian (fun _ ↦ a) := by
  have hb : b = 0 :=
    (mul_eq_zero.mp (b_mul_b_sub_mu_eq_zero_of_cyclic h hdim hsol hcyc)).resolve_right
      (sub_ne_zero.mpr hmu.symm)
  have hfun : (fun _ : M ↦ b) = 0 := funext fun _ ↦ hb
  rwa [hfun] at h

/-- **Corollary 4.5** (`corollary_4_2`, with corrected hypothesis `a ≠ 0`; see `README.md ##
Formalization Notes`): If a
nonempty
$3$-dimensional trans-Sasakian manifold `(M, g)` of constant type `(a, b)` with `μ ≠ b` and
`a ≠ 0` admits an $\eta$-Einstein soliton `(g, ξ, λ, μ)` and has cyclic parallel Ricci tensor,
then the soliton is expanding (`λ = a² > 0`). -/
theorem corollary_4_2 [Nonempty M]
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hcyc : HasCyclicParallelRicciTensor I M)
    (hmu : mu ≠ b)
    (ha : a ≠ 0) :
    IsExpandingSoliton lam := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  have hb : b = 0 :=
    (mul_eq_zero.mp (b_mul_b_sub_mu_eq_zero_of_cyclic h hdim hsol hcyc)).resolve_right
      (sub_ne_zero.mpr hmu.symm)
  have hlam : lam = a ^ 2 := by
    have h0 := lambda_eq_of_reeb_soliton h hdim hsol x₀
    rw [hb] at h0
    linarith
  rw [isExpandingSoliton_iff, hlam]
  exact sq_pos_of_ne_zero ha

/-- **Theorem 4.6** (`theorem_4_4`): If a $3$-dimensional trans-Sasakian manifold `(M, g)` of
constant type
`(a, b)` with `b ≠ 0` admits an $\eta$-Einstein soliton `(g, ξ, λ, μ)` and has cyclic parallel
Ricci tensor, then `(M, g)` is an Einstein manifold of constant scalar curvature `r = 6λ + 6b`. -/
theorem theorem_4_4
    (h : S.IsTransSasakian (fun _ ↦ a) (fun _ ↦ b))
    (hdim : Module.finrank ℝ E = 3)
    (hsol : IsEtaEinsteinSoliton I S S.ξ lam mu)
    (hcyc : HasCyclicParallelRicciTensor I M)
    (hb : b ≠ 0) :
    (leviCivitaConnection I M).IsEinstein ∧
      ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = 6 * lam + 6 * b := by
  have hmu : mu = b :=
    (sub_eq_zero.mp
      ((mul_eq_zero.mp (b_mul_b_sub_mu_eq_zero_of_cyclic h hdim hsol hcyc)).resolve_left
        hb)).symm
  exact isEinstein_and_scalarCurvature_of_mu_eq_b h hdim hsol hmu

end Section4

end Papers.arxiv_2104_04791

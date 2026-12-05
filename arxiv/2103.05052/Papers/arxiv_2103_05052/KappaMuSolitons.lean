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

public import Papers.arxiv_2103_05052.Examples
public import Papers.arxiv_2103_05052.GradientAndCollinear
public import Papers.arxiv_2103_05052.KappaMuCurvature

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Gradient $\eta$-Ricci Solitons on `(κ, μ)`-Contact Pseudo-Metric Manifolds

Formalizes Section 4 of `arXiv:2103.05052v1` (Lemma 4.1, Theorem 4.2, and Corollary 1) under
standard Lean axioms, together with concrete manifold witnesses wiring the headline
theorems of Sections 3 and 4 to the concrete `3`-dimensional Sasakian manifold of Example 1 (both
spacelike `ε = 1` and timelike `ε = -1`) and Blair's flat non-`K`-contact `(0, 0)`-contact metric
manifold.

## Main declarations

- `IsKappaMuContactPseudoMetric.covDerivRicciOp_ξ`:
  `(∇_X Q) ξ = Q(ε φ X + φ h X) - 2 n κ (ε φ X + φ h X)` (eq. (50)).
- `IsKappaMuContactPseudoMetric.apply_curvatureTensor_mgradient_ξ`:
  curvature-gradient pairing `g(R(u, v)(Df), ξ)` (eq. (51)).
- `IsKappaMuContactPseudoMetric.ricciOp_comm_relation_of_isGradientEtaRicciSoliton`:
  operator relation on `Q, φ, h` for a gradient `η`-Ricci soliton (eq. (52)).
- `IsKappaMuContactPseudoMetric.param_relation_of_isGradientEtaRicciSoliton`:
  **Lemma 4.1** (`ε κ (-2 + μ) = n μ + μ + τ`, eq. (49)).
- `IsKappaMuContactPseudoMetric.classification_of_isGradientEtaRicciSoliton`:
  **Theorem 4.2** (`μ = 0, τ = -2 ε κ`, or `Ric = -λ g - τ η ⊗ η` with `μ = 2 - 2n` and
  `τ = 2n(-1/n + n - ε κ)`).
- `IsKappaMuContactPseudoMetric.kappa_and_mu_eq_zero_of_isGradientRicciSoliton` and
  `IsKappaMuContactPseudoMetric.curvatureTensor_ξ_eq_zero_of_isGradientRicciSoliton`:
  **Corollary 1** (`R(u, v) ξ = 0` when `τ = 0` and `ε κ < 1`).
- Concrete manifold witnesses: `intendedDomain_section3_example1_spacelike`,
  `intendedDomain_section3_example1_timelike`, `intendedDomain_prop3_4_and_thm3_5_example1`, and
  `intendedDomain_section4_blair`.

## Source correspondence

- Eftekhar Asgharzadeh and Morteza Faghfouri, *$\eta$-Ricci solitons on contact pseudo-metric
  manifolds*, `arXiv:2103.05052v1`, Section 4: Lemma 4.1 (`main.tex:411–450`, containing eq. (49)
  `\label{kmLemma1:1}` and eqs. (50)–(52)), Theorem 4.2 (`main.tex:451–483`, `\label{kmManth1}`),
  and Corollary 1 (`main.tex:484–486`).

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
private theorem eq_of_apply_eq (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {x : M}
    {u v : TangentSpace I x} (h : ∀ w : TangentSpace I x, g x u w = g x v w) : u = v :=
  sub_eq_zero.mp ((g.nondegenerate x).1 _ fun w ↦ by
    change g x (u - v) w = 0; rw [map_sub, sub_apply, h w, sub_self])

omit [T2Space M] in
private theorem cov_add (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Y Z : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ Y y + Z y) x u =
      g.leviCivitaConnection Y x u + g.leviCivitaConnection Z x u :=
  congrArg (fun L ↦ L u)
    ((g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)).add hY hZ (Set.mem_univ x))

omit [T2Space M] in
private theorem cov_sub (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Y Z : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ Y y - Z y) x u =
      g.leviCivitaConnection Y x u - g.leviCivitaConnection Z x u :=
  congrArg (fun L ↦ L u)
    ((g.leviCivitaConnection.isCovariantDerivativeOnUniv).sub hY hZ)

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

private theorem covDerivRicciOp_comm (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : Π x : M, TangentSpace I x) {Y Z : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    g x (covDerivRicciOp g X Y x) (Z x) = g x (covDerivRicciOp g X Z x) (Y x) := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  have hmc := hlc.isMetricCompatible
  have hfun : (fun y ↦ g y (g.ricciOp g.leviCivitaConnection y (Y y)) (Z y)) =
      fun y ↦ g y (Y y) (g.ricciOp g.leviCivitaConnection y (Z y)) :=
    funext fun y ↦ hlc.apply_ricciOp_comm y (Y y) (Z y)
  have h1 := hmc.mvfderiv_eq (mdifferentiableAt_ricciOp_apply g (mdOf hY x)) (mdOf hZ x) (X x)
  have h2 := hmc.mvfderiv_eq (mdOf hY x) (mdifferentiableAt_ricciOp_apply g (mdOf hZ x)) (X x)
  rw [hfun] at h1
  rw [covDerivRicciOp_def, covDerivRicciOp_def, map_sub, sub_apply, map_sub, sub_apply,
    hlc.apply_ricciOp_comm x (g.leviCivitaConnection Y x (X x)) (Z x),
    hlc.apply_ricciOp_comm x (g.leviCivitaConnection Z x (X x)) (Y x),
    g.apply_comm x (g.leviCivitaConnection (fun y ↦ g.ricciOp g.leviCivitaConnection y (Z y))
      x (X x)) (Y x),
    g.apply_comm x (g.leviCivitaConnection Z x (X x)) (g.ricciOp g.leviCivitaConnection x (Y x))]
  linarith

private theorem metric_φ_hOp_comm (hc : S.IsContactPseudoMetric) (x : M)
    (u v : TangentSpace I x) :
    g x (S.φ x (S.hOp x u)) v = g x u (S.φ x (S.hOp x v)) := by
  rw [S.metric_φ_left, S.metric_hOp_comm hc, S.hOp_φ_eq_neg_φ_hOp hc, map_neg, neg_neg]

/-! ### 1. Section 4 Identities and Lemma 4.1 -/

/-- Covariant derivative of the Ricci operator `Q` applied to `ξ` on a `(2n + 1)`-dimensional
`(κ, μ)`-contact pseudo-metric manifold:
`(∇_X Q) ξ = Q(ε φ X + φ h X) - 2 n κ (ε φ X + φ h X)`. -/
theorem covDerivRicciOp_ξ (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    (X : Π x : M, TangentSpace I x) (x : M) :
    covDerivRicciOp g X S.ξ x =
      g.ricciOp g.leviCivitaConnection x (S.eps • S.φ x (X x) + S.φ x (S.hOp x (X x))) -
        (2 * (n : ℝ) * κ) • (S.eps • S.φ x (X x) + S.φ x (S.hOp x (X x))) := by
  have hQξ : (fun y ↦ g.ricciOp g.leviCivitaConnection y (S.ξ y)) =
      fun y ↦ (2 * (n : ℝ) * κ) • S.ξ y :=
    funext fun y ↦ hkm.ricciOp_ξ hdim y
  rw [covDerivRicciOp_def, hQξ, cov_const_smul g (2 * (n : ℝ) * κ) (S.mdifferentiableAt_ξ x),
    S.covDeriv_ξ_eq hkm.1 x (X x), map_sub, map_smul, map_add, map_smul]
  module

/-- Curvature-gradient pairing against `ξ` for a gradient `η`-Ricci soliton `(g, Df, λ, τ)` on a
`(2n + 1)`-dimensional `(κ, μ)`-contact pseudo-metric manifold:
`g(R(u, v)(Df), ξ) = ε g((Q φ + φ Q) v, u) + g((Q φ h + h φ Q) v, u) + (-4 n κ ε - 2 τ) g(φ v, u)`.
-/
theorem apply_curvatureTensor_mgradient_ξ (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {f : M → ℝ} {lam tau : ℝ} (hsol : S.IsGradientEtaRicciSoliton f lam tau)
    (x : M) (u v : TangentSpace I x) :
    g x (g.leviCivitaConnection.curvatureTensor x u v (mgradient g f x)) (S.ξ x) =
      S.eps * g x (g.ricciOp g.leviCivitaConnection x (S.φ x v) +
        S.φ x (g.ricciOp g.leviCivitaConnection x v)) u +
      g x (g.ricciOp g.leviCivitaConnection x (S.φ x (S.hOp x v)) +
        S.hOp x (S.φ x (g.ricciOp g.leviCivitaConnection x v))) u +
      (-4 * (n : ℝ) * κ * S.eps - 2 * tau) * g x (S.φ x v) u := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have h1 := congrArg (fun q ↦ g x q (S.ξ x))
    (S.curvatureTensor_mgradient_eq_of_isGradientEtaRicciSoliton hsol hX hY x)
  have h2d : S.covDerivEta Y X x - S.covDerivEta X Y x = -2 * g x (S.φ x (Y x)) (X x) := by
    rw [← S.twoDEta_eq_covDerivEta hY hX x,
      (S.isContactPseudoMetric_iff_twoDEta.mp hkm.1) hY hX x, S.metric_φ_right]
    ring
  have hQYX : g x (covDerivRicciOp g Y X x) (S.ξ x) =
      S.eps * g x (g.ricciOp g.leviCivitaConnection x (S.φ x (Y x))) (X x) +
        g x (g.ricciOp g.leviCivitaConnection x (S.φ x (S.hOp x (Y x)))) (X x) -
        2 * (n : ℝ) * κ * S.eps * g x (S.φ x (Y x)) (X x) -
        2 * (n : ℝ) * κ * g x (S.φ x (S.hOp x (Y x))) (X x) := by
    rw [covDerivRicciOp_comm g Y hX (smoothξ (S := S)) x, hkm.covDerivRicciOp_ξ hdim Y x]
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul]; ring
  have hQXY : g x (covDerivRicciOp g X Y x) (S.ξ x) =
      -S.eps * g x (S.φ x (g.ricciOp g.leviCivitaConnection x (Y x))) (X x) -
        g x (S.hOp x (S.φ x (g.ricciOp g.leviCivitaConnection x (Y x)))) (X x) +
        2 * (n : ℝ) * κ * S.eps * g x (S.φ x (Y x)) (X x) -
        2 * (n : ℝ) * κ * g x (S.φ x (S.hOp x (Y x))) (X x) := by
    rw [covDerivRicciOp_comm g X hY (smoothξ (S := S)) x, hkm.covDerivRicciOp_ξ hdim X x]
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul]
    rw [hlc.apply_ricciOp_comm x (S.φ x (X x)) (Y x),
      S.metric_φ_left x (X x) (g.ricciOp g.leviCivitaConnection x (Y x)),
      g.apply_comm x (X x) (S.φ x (g.ricciOp g.leviCivitaConnection x (Y x))),
      hlc.apply_ricciOp_comm x (S.φ x (S.hOp x (X x))) (Y x),
      S.metric_φ_left x (S.hOp x (X x)) (g.ricciOp g.leviCivitaConnection x (Y x)),
      S.metric_hOp_comm hkm.1 x (X x) (S.φ x (g.ricciOp g.leviCivitaConnection x (Y x))),
      g.apply_comm x (X x) (S.hOp x (S.φ x (g.ricciOp g.leviCivitaConnection x (Y x)))),
      S.metric_φ_left x (X x) (Y x), g.apply_comm x (X x) (S.φ x (Y x)),
      metric_φ_hOp_comm hkm.1 x (X x) (Y x), g.apply_comm x (X x) (S.φ x (S.hOp x (Y x)))]
    ring
  rw [h1]
  simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul,
    S.metric_ξ_ξ, hQYX, hQXY]
  simp only [S.metric_ξ_right, S.η_covDeriv_ξ, mul_zero, add_zero, sub_zero]
  linear_combination tau * h2d +
    tau * (S.covDerivEta Y X x - S.covDerivEta X Y x) * S.eps_mul_eps

/-- Operator relation satisfied by `Q, φ, h` for any gradient `η`-Ricci soliton `(g, Df, λ, τ)` on
a `(2n + 1)`-dimensional `(κ, μ)`-contact pseudo-metric manifold. -/
theorem ricciOp_comm_relation_of_isGradientEtaRicciSoliton
    (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {f : M → ℝ} {lam tau : ℝ} (hsol : S.IsGradientEtaRicciSoliton f lam tau)
    (x : M) (u : TangentSpace I x) :
    S.eps • (g.ricciOp g.leviCivitaConnection x (S.φ x u) +
      S.φ x (g.ricciOp g.leviCivitaConnection x u)) +
    (g.ricciOp g.leviCivitaConnection x (S.φ x (S.hOp x u)) +
      S.hOp x (S.φ x (g.ricciOp g.leviCivitaConnection x u))) +
    (-4 * (n : ℝ) * κ * S.eps - 2 * tau) • S.φ x u = 0 := by
  let T : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun v ↦
        S.eps • (g.ricciOp g.leviCivitaConnection x (S.φ x v) +
          S.φ x (g.ricciOp g.leviCivitaConnection x v)) +
        (g.ricciOp g.leviCivitaConnection x (S.φ x (S.hOp x v)) +
          S.hOp x (S.φ x (g.ricciOp g.leviCivitaConnection x v))) +
        (-4 * (n : ℝ) * κ * S.eps - 2 * tau) • S.φ x v
      map_add' := fun a b ↦ by simp only [map_add, smul_add]; abel
      map_smul' := fun c a ↦ by simp only [map_smul, RingHom.id_apply, smul_add]; module }
  have hT_ξ : T (S.ξ x) = 0 := by
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, S.φ_ξ, S.hOp_ξ, map_zero, hkm.ricciOp_ξ hdim,
      map_smul, smul_zero, add_zero]
  have hηT : ∀ v : TangentSpace I x, S.η x (T v) = 0 := fun v ↦ by
    have hηQ : ∀ w : TangentSpace I x, S.η x w = 0 →
        S.η x (g.ricciOp g.leviCivitaConnection x w) = 0 := fun w hw ↦ by
      rw [S.η_eq_eps_mul_metric_ξ, g.apply_comm, g.apply_ricciOp_apply,
        hkm.ricciTensor_ξ hdim x w, hw]; ring
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, smul_eq_mul, S.η_φ,
      S.η_hOp hkm.1, hηQ _ (S.η_φ x v), hηQ _ (S.η_φ x (S.hOp x v)), mul_zero, add_zero]
  have hT_φ : ∀ v : TangentSpace I x, T (S.φ x v) = 0 := fun v ↦ by
    refine eq_of_apply_eq g fun w ↦ ?_
    rw [map_zero, zero_apply]
    have hw : w = S.φ x (-S.φ x w) + S.η x w • S.ξ x := by rw [map_neg, S.φ_apply_φ]; abel
    rw [hw, map_add, map_smul, smul_eq_mul, S.metric_ξ_right, hηT (S.φ x v), mul_zero, mul_zero,
      add_zero]
    have h0 := hkm.apply_curvatureTensor_mgradient_ξ hdim hsol x (S.φ x (-S.φ x w)) (S.φ x v)
    have hR0 : g x (g.leviCivitaConnection.curvatureTensor x (S.φ x (-S.φ x w)) (S.φ x v)
        (mgradient g f x)) (S.ξ x) = 0 := by
      rw [g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg,
        hkm.2 x (S.φ x (-S.φ x w)) (S.φ x v), S.η_φ, S.η_φ]
      simp only [zero_smul, sub_self, smul_zero, add_zero, map_zero, neg_zero]
    rw [hR0] at h0
    change g x (T (S.φ x v)) (S.φ x (-S.φ x w)) = 0
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul] at h0 ⊢
    linarith
  have hu : u = S.φ x (-S.φ x u) + S.η x u • S.ξ x := by rw [map_neg, S.φ_apply_φ]; abel
  change T u = 0
  rw [hu, map_add, map_smul, hT_φ (-S.φ x u), hT_ξ, smul_zero, add_zero]

/-- On a nonempty `(2n + 1)`-dimensional `(κ, μ)`-contact pseudo-metric manifold (`n > 0`) with
`ε κ < 1`, any gradient `η`-Ricci soliton `(g, Df, λ, τ)` satisfies
`ε κ (-2 + μ) = n μ + μ + τ`. -/
theorem param_relation_of_isGradientEtaRicciSoliton [Nonempty M]
    (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {f : M → ℝ} {lam tau : ℝ} (hsol : S.IsGradientEtaRicciSoliton f lam tau) :
    S.eps * κ * (-2 + μ) = (n : ℝ) * μ + μ + tau := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨b, σ, hσ, hb, _, _, hφb⟩ := S.exists_pseudoOrthonormalPhiBasis hdim x
  let u : TangentSpace I x := b ⟨0, by omega⟩
  have hφu : S.φ x u = b ⟨1, by omega⟩ := (hφb ⟨0, hn⟩).1
  have hφ2u : S.φ x (b ⟨1, by omega⟩) = -u := (hφb ⟨0, hn⟩).2.1
  have hηu : S.η x u = 0 := by
    have h0 : S.η x (-u) = 0 := by rw [← hφ2u, S.η_φ]
    rwa [map_neg, neg_eq_zero] at h0
  have hrel := hkm.ricciOp_comm_relation_of_isGradientEtaRicciSoliton hdim hsol x u
  let α : ℝ := S.eps * (2 * ((n : ℝ) - 1) - (n : ℝ) * μ)
  let β : ℝ := 2 * ((n : ℝ) - 1) + μ
  have hQ_ker : ∀ w : TangentSpace I x, S.η x w = 0 →
      g.ricciOp g.leviCivitaConnection x w = α • w + β • S.hOp x w := fun w hw ↦ by
    rw [hkm.ricciOp_eq hκ hdim x w, hw, zero_smul, smul_zero, add_zero]
  have hQφu : g.ricciOp g.leviCivitaConnection x (S.φ x u) =
      α • S.φ x u - β • S.φ x (S.hOp x u) := by
    rw [hQ_ker _ (S.η_φ x u), S.hOp_φ_eq_neg_φ_hOp hkm.1]; module
  have hφQu : S.φ x (g.ricciOp g.leviCivitaConnection x u) =
      α • S.φ x u + β • S.φ x (S.hOp x u) := by
    rw [hQ_ker u hηu, map_add, map_smul, map_smul]
  have hQφhu : g.ricciOp g.leviCivitaConnection x (S.φ x (S.hOp x u)) =
      α • S.φ x (S.hOp x u) + (β * (S.eps * κ - 1)) • S.φ x u := by
    rw [hQ_ker _ (S.η_φ x _), S.hOp_φ_eq_neg_φ_hOp hkm.1, hkm.hOp_sq x u, map_smul,
      S.φ_apply_φ, S.η_φ, zero_smul, add_zero]; module
  have hhφQu : S.hOp x (S.φ x (g.ricciOp g.leviCivitaConnection x u)) =
      (-α) • S.φ x (S.hOp x u) + (β * (S.eps * κ - 1)) • S.φ x u := by
    rw [hφQu, map_add, map_smul, map_smul, S.hOp_φ_eq_neg_φ_hOp hkm.1,
      S.hOp_φ_eq_neg_φ_hOp hkm.1, hkm.hOp_sq x u, map_smul, S.φ_apply_φ, S.η_φ, zero_smul,
      add_zero]; module
  rw [hQφu, hhφQu, hφQu, hQφhu] at hrel
  have hcomb : (2 * S.eps * α + 2 * β * (S.eps * κ - 1) - 4 * (n : ℝ) * κ * S.eps - 2 * tau) •
      S.φ x u = 0 := by
    linear_combination (norm := module) hrel
  have hφu_ne : S.φ x u ≠ 0 := by
    intro h0
    have hg0 : g x (S.φ x u) (S.φ x u) = 0 := by rw [h0, map_zero]
    rw [hφu, hb ⟨1, by omega⟩ ⟨1, by omega⟩, ite_eq_left rfl] at hg0
    have hσ1 := hσ ⟨1, by omega⟩
    rw [hg0] at hσ1; norm_num at hσ1
  have hscalar : 2 * S.eps * α + 2 * β * (S.eps * κ - 1) - 4 * (n : ℝ) * κ * S.eps - 2 * tau = 0 :=
    (smul_eq_zero.mp hcomb).resolve_right hφu_ne
  dsimp only [α, β] at hscalar
  rcases S.eps_eq_one_or_neg_one with hε | hε <;> simp only [hε] at hscalar ⊢ <;> linarith

/-! ### 2. Theorem 4.2 and Corollary 1 -/

/-- First gradient relation on a `(2n + 1)`-dimensional `(κ, μ)`-contact pseudo-metric manifold
admitting a gradient `η`-Ricci soliton: `κ (ξ(f) ξ - ε Df) - ε μ h(Df) = 0`. -/
theorem mgradient_relation_of_isGradientEtaRicciSoliton
    (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {f : M → ℝ} {lam tau : ℝ} (hsol : S.IsGradientEtaRicciSoliton f lam tau) (x : M) :
    κ • (mvfderiv I f x (S.ξ x) • S.ξ x - S.eps • mgradient g f x) -
      (S.eps * μ) • S.hOp x (mgradient g f x) = 0 := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  refine eq_of_apply_eq g fun v ↦ ?_
  rw [map_zero, zero_apply]
  have h0 := hkm.apply_curvatureTensor_mgradient_ξ hdim hsol x (S.ξ x) v
  have hRHS0 : S.eps * g x (g.ricciOp g.leviCivitaConnection x (S.φ x v) +
        S.φ x (g.ricciOp g.leviCivitaConnection x v)) (S.ξ x) +
      g x (g.ricciOp g.leviCivitaConnection x (S.φ x (S.hOp x v)) +
        S.hOp x (S.φ x (g.ricciOp g.leviCivitaConnection x v))) (S.ξ x) +
      (-4 * (n : ℝ) * κ * S.eps - 2 * tau) * g x (S.φ x v) (S.ξ x) = 0 := by
    simp only [map_add, add_apply, g.apply_ricciOp_apply, hkm.ricciTensor_ξ hdim,
      S.metric_ξ_right, S.η_φ, S.η_hOp hkm.1]; ring
  rw [hRHS0, hlc.apply_curvatureTensor_eq_neg,
    g.leviCivitaConnection.curvatureTensor_antisymm x (S.ξ x) v] at h0
  simp only [LinearMap.neg_apply, map_neg, neg_neg, hkm.2 x v (S.ξ x), S.η_ξ, one_smul,
    S.hOp_ξ, smul_zero, sub_zero, map_add, map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul, apply_mgradient, S.metric_ξ_left] at h0 ⊢
  rw [S.metric_hOp_comm hkm.1 x (mgradient g f x) v, apply_mgradient]
  linear_combination -h0

/-- Classification of gradient `η`-Ricci solitons on a nonempty `(2n + 1)`-dimensional
`(κ, μ)`-contact pseudo-metric manifold (`n > 0`) with `ε κ < 1`: if `(g, Df, λ, τ)` is a gradient
`η`-Ricci soliton, then either:
1. `μ = 0` and `τ = -2 ε κ`, or
2. `M` is `η`-Einstein with `Ric = -λ g - τ η ⊗ η`, `μ = 2 - 2n`, and
   `τ = 2 n (-1 / n + n - ε κ)`. -/
theorem classification_of_isGradientEtaRicciSoliton [Nonempty M]
    (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {f : M → ℝ} {lam tau : ℝ} (hsol : S.IsGradientEtaRicciSoliton f lam tau) :
    (μ = 0 ∧ tau = -2 * S.eps * κ) ∨
      (S.IsEtaEinsteinConst (-lam) (-tau) ∧
        μ = 2 - 2 * (n : ℝ) ∧
        tau = 2 * (n : ℝ) * (-(1 / (n : ℝ)) + (n : ℝ) - S.eps * κ)) := by
  have hrel := hkm.param_relation_of_isGradientEtaRicciSoliton hκ hdim hn hsol
  by_cases hμ : μ = 0
  · refine Or.inl ⟨hμ, ?_⟩
    rw [hμ] at hrel; linarith
  · refine Or.inr ?_
    have hDf : CMDiff ∞ (T% (mgradient g f)) := contMDiff_mgradient g hsol.contMDiff
    have hcol : ∀ x : M, mgradient g f x = (S.eps * mvfderiv I f x (S.ξ x)) • S.ξ x := fun x ↦ by
      let β : M → ℝ := fun y ↦ κ * mvfderiv I f y (S.ξ y)
      have hβ : ContMDiff I 𝓘(ℝ) ∞ β := contMDiff_const.mul
        ((hsol.contMDiff.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp (smoothξ (S := S)))
      have h1s : CMDiff ∞ (T% fun y ↦ β y • S.ξ y) := hβ.smul_section (smoothξ (S := S))
      have h2s : CMDiff ∞ (T% fun y ↦ (κ * S.eps) • mgradient g f y) :=
        (contMDiff_const (c := κ * S.eps)).smul_section hDf
      have h12s : CMDiff ∞ (T% fun y ↦ β y • S.ξ y - (κ * S.eps) • mgradient g f y) :=
        h1s.sub_section h2s
      have h3s : CMDiff ∞ (T% fun y ↦ (S.eps * μ) • S.hOp y (mgradient g f y)) :=
        (contMDiff_const (c := S.eps * μ)).smul_section (S.contMDiff_hOp_apply hDf)
      have hfun0 : (fun y ↦ (β y • S.ξ y - (κ * S.eps) • mgradient g f y) -
          (S.eps * μ) • S.hOp y (mgradient g f y)) = 0 := funext fun y ↦ by
        have hrel_y := hkm.mgradient_relation_of_isGradientEtaRicciSoliton hdim hsol y
        simpa only [β, smul_sub, smul_smul, Pi.zero_apply] using hrel_y
      have hcov0 : g.leviCivitaConnection (fun y ↦ (β y • S.ξ y - (κ * S.eps) • mgradient g f y) -
          (S.eps * μ) • S.hOp y (mgradient g f y)) x (S.ξ x) = 0 := by
        rw [hfun0, g.leviCivitaConnection.zero]; simp
      have hcovDfξ : g.leviCivitaConnection (mgradient g f) x (S.ξ x) =
          (-(2 * (n : ℝ) * κ + lam + S.eps * tau)) • S.ξ x := by
        rw [S.covDeriv_mgradient_eq_of_isGradientEtaRicciSoliton hsol x (S.ξ x),
          hkm.ricciOp_ξ hdim x, S.η_ξ, mul_one]; module
      have hcovhDf : g.leviCivitaConnection (fun y ↦ S.hOp y (mgradient g f y)) x (S.ξ x) =
          (-(S.eps * μ)) • S.φ x (S.hOp x (mgradient g f x)) := by
        have hch := hkm.covDerivHOp_ξ hDf x
        rw [covDerivHOp_def, hcovDfξ, map_smul, S.hOp_ξ, smul_zero, sub_zero] at hch
        exact hch
      rw [cov_sub g (mdOf h12s x) (mdOf h3s x),
        cov_sub g (mdOf h1s x) (mdOf h2s x),
        cov_smul_fun g (hβ.contMDiffAt.mdifferentiableAt (by simp)) (S.mdifferentiableAt_ξ x),
        cov_const_smul g (κ * S.eps) (mdOf hDf x),
        cov_const_smul g (S.eps * μ) (S.mdifferentiableAt_hOp_apply (mdOf hDf x)),
        S.covDeriv_ξ_ξ hkm.1 x, smul_zero, add_zero, hcovDfξ, hcovhDf] at hcov0
      have hφ0 := congrArg (S.φ x) hcov0
      simp only [map_sub, map_smul, map_zero, S.φ_ξ, smul_zero, zero_smul, zero_sub, sub_zero,
        S.φ_apply_φ, S.η_hOp hkm.1, add_zero, smul_neg, neg_neg, smul_smul] at hφ0
      have hμ2h : (μ ^ 2) • S.hOp x (mgradient g f x) = 0 := by
        have hc : S.eps * μ * -(S.eps * μ) = -(μ ^ 2) := by
          linear_combination -(μ ^ 2) * S.eps_mul_eps
        rw [hc, neg_smul, neg_eq_zero] at hφ0
        exact hφ0
      have hh0 : S.hOp x (mgradient g f x) = 0 :=
        (smul_eq_zero.mp hμ2h).resolve_left (pow_ne_zero 2 hμ)
      have hsq0 := congrArg (S.hOp x) hh0
      rw [hkm.hOp_sq x (mgradient g f x), map_zero, S.φ_apply_φ] at hsq0
      have hvec0 : -mgradient g f x + S.η x (mgradient g f x) • S.ξ x = 0 :=
        (smul_eq_zero.mp hsq0).resolve_left (by linarith)
      have hηDf : S.η x (mgradient g f x) = S.eps * mvfderiv I f x (S.ξ x) := by
        rw [S.η_eq_eps_mul_metric_ξ, apply_right_mgradient]
      rw [hηDf] at hvec0
      exact eq_of_sub_eq_zero (by linear_combination (norm := module) -hvec0)
    have hE : S.IsEtaEinsteinConst (-lam) (-tau) := fun x u v ↦ by
      have hs := hsol.soliton_eq x u v
      rw [S.hessian_eq_zero_of_mgradient_collinear_ξ hkm.1 hdim hn hsol.contMDiff hcol x u v] at hs
      linarith
    obtain ⟨x₀⟩ := ‹Nonempty M›
    have hξ := hE x₀ (S.ξ x₀) (S.ξ x₀)
    rw [hkm.ricciTensor_ξ hdim x₀ (S.ξ x₀), S.metric_ξ_ξ, S.η_ξ] at hξ
    have hQ_E : g.ricciOp g.leviCivitaConnection x₀ =
        (-lam) • LinearMap.id + (-S.eps * tau) • (S.η x₀).smulRight (S.ξ x₀) := by
      ext u; refine eq_of_apply_eq g fun v ↦ ?_
      rw [g.apply_ricciOp_apply, hE x₀ u v]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        S.metric_ξ_left]
      linear_combination tau * S.η x₀ u * S.η x₀ v * S.eps_mul_eps
    have hr1 : g.scalarCurvature g.leviCivitaConnection x₀ =
        (2 * (n : ℝ) + 1) * (-lam) - S.eps * tau := by
      rw [g.scalarCurvature_eq_trace_ricciOp, hQ_E, map_add, map_smul, map_smul,
        LinearMap.trace_id, LinearMap.trace_smulRight, S.η_ξ]
      have htx : Module.finrank ℝ (TangentSpace I x₀) = 2 * n + 1 := hdim
      rw [htx]; simp only [smul_eq_mul]; push_cast; ring
    have hr2 := hkm.scalarCurvature_eq hκ hdim x₀
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hfactor : (n : ℝ) * (1 - S.eps * κ) * (μ - (2 - 2 * (n : ℝ))) = 0 := by
      rcases S.eps_eq_one_or_neg_one with hε | hε <;> simp only [hε] at hξ hr1 hr2 hrel ⊢
      · linear_combination (1 / 2 : ℝ) * (hr1 - hr2) - (2 * (n : ℝ) + 1) / 2 * hξ -
          (n : ℝ) * hrel
      · linear_combination -(1 / 2 : ℝ) * (hr1 - hr2) - (2 * (n : ℝ) + 1) / 2 * hξ -
          (n : ℝ) * hrel
    have hμ_eq : μ = 2 - 2 * (n : ℝ) := by
      have hzero := (mul_eq_zero.mp hfactor).resolve_left
        (mul_ne_zero hnR (by linarith))
      linarith
    refine ⟨hE, hμ_eq, ?_⟩
    rw [hμ_eq] at hrel
    field_simp [hnR]
    linarith

/-- On a nonempty `(2n + 1)`-dimensional `(κ, μ)`-contact pseudo-metric manifold (`n > 0`) with
`ε κ < 1`, any gradient Ricci soliton `(g, Df, λ, 0)` forces `κ = 0` and `μ = 0`. -/
theorem kappa_and_mu_eq_zero_of_isGradientRicciSoliton [Nonempty M]
    (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {f : M → ℝ} {lam : ℝ} (hsol : S.IsGradientEtaRicciSoliton f lam 0) :
    κ = 0 ∧ μ = 0 := by
  rcases hkm.classification_of_isGradientEtaRicciSoliton hκ hdim hn hsol with
    ⟨hμ, hτ⟩ | ⟨_, hμ, hτ⟩
  · refine ⟨?_, hμ⟩
    have h0 : S.eps * κ = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left S.eps_ne_zero
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have h1 : -(1 / (n : ℝ)) + (n : ℝ) - S.eps * κ = 0 := by
      have h2n : 2 * (n : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hnR
      exact (mul_eq_zero.mp hτ.symm).resolve_left h2n
    have hεk : S.eps * κ = (n : ℝ) - 1 / (n : ℝ) := by linarith
    have hn1 : n = 1 := by
      by_contra hne
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
      have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hinv : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
      linarith
    subst hn1
    simp only [Nat.cast_one, div_one, sub_self, mul_one] at hεk hμ
    exact ⟨(mul_eq_zero.mp hεk).resolve_left S.eps_ne_zero, hμ⟩

/-- On a `(2n + 1)`-dimensional `(κ, μ)`-contact pseudo-metric manifold with `ε κ < 1`, if
`(g, Df, λ, 0)` is a gradient Ricci soliton, then `R(u, v) ξ = 0` for all tangent vectors
`u, v`. -/
theorem curvatureTensor_ξ_eq_zero_of_isGradientRicciSoliton
    (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {f : M → ℝ} {lam : ℝ} (hsol : S.IsGradientEtaRicciSoliton f lam 0)
    (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v (S.ξ x) = 0 := by
  by_cases hn : 0 < n
  · have : Nonempty M := ⟨x⟩
    obtain ⟨hκ0, hμ0⟩ := hkm.kappa_and_mu_eq_zero_of_isGradientRicciSoliton hκ hdim hn hsol
    rw [hkm.2 x u v, hκ0, hμ0]; simp
  · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
    have hdim1 : Module.finrank ℝ (TangentSpace I x) = 1 := by
      change Module.finrank ℝ E = 1; omega
    have hker0 : LinearMap.ker (S.η x) = ⊥ := by
      have hrk := LinearMap.finrank_range_add_finrank_ker (S.η x)
      rw [show LinearMap.range (S.η x) = ⊤ from eq_top_iff.mpr fun c _ ↦ ⟨c • S.ξ x, by simp⟩,
        finrank_top, Module.finrank_self, hdim1] at hrk
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hcol : ∀ w : TangentSpace I x, w = S.η x w • S.ξ x := fun w ↦ by
      have hmem : w - S.η x w • S.ξ x ∈ LinearMap.ker (S.η x) := by
        rw [LinearMap.mem_ker]; simp
      rw [hker0, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    rw [hcol u, hcol v, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
      g.leviCivitaConnection.curvatureTensor_self x (S.ξ x)]; simp

end IsKappaMuContactPseudoMetric

end AlmostContactPseudoMetricStructure

/-! ### 3. Concrete Manifold Witnesses -/

section NonVacuity

/-- Concrete manifold witness for spacelike (`ε = 1`) non-Killing Sasakian
`η`-Ricci solitons: the `3`-dimensional Sasakian manifold `example1Structure 1` with `λ = 3` and
`μ = -3` admits a genuinely non-Killing `η`-Ricci soliton, is `𝒟`-homothetically fixed, and
satisfies `𝓛_V φ = 0`. -/
theorem intendedDomain_section3_example1_spacelike :
    let g := example1Metric 1 (by norm_num)
    let S := example1Structure 1 (by norm_num)
    let V := example1Vec 1 3 (-3)
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 * 1 + 1 ∧
      S.IsSasakianPseudoMetric ∧
      S.IsEtaRicciSoliton V 3 (-3) ∧
      ¬ g.IsKillingField g.leviCivitaConnection V ∧
      S.IsDHomotheticallyFixed ∧
      (∀ (X : Π p : EuclideanSpace ℝ (Fin 3),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p),
        CMDiff ∞ (T% X) → ∀ p, S.lieDerivPhi V X p = 0) := by
  intro g S V
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 * 1 + 1 := by
    simp [finrank_euclideanSpace]
  have hs : S.IsSasakianPseudoMetric := example1_isSasakian (by norm_num)
  obtain ⟨hsol, _, hnk⟩ := example1_spacelike_soliton (lam := 3) (mu := -3) (by norm_num)
  have hnotK : ¬ g.IsKillingField g.leviCivitaConnection V := hnk.mpr (by norm_num)
  obtain ⟨_, _, hfix, hLφ⟩ :=
    hs.dHomotheticallyFixed_and_lieDerivPhi_eq_zero_of_not_isKillingField hdim (by omega) hsol hnotK
  exact ⟨hdim, hs, hsol, hnotK, hfix, hLφ⟩

/-- Concrete manifold witness for timelike (`ε = -1`) non-Killing Sasakian
`η`-Ricci solitons: the `3`-dimensional Sasakian manifold `example1Structure (-1)` with
`W = x ∂_x + y ∂_y + 2 z ∂_z`, `λ = -3`, and `μ = -3` admits a genuinely non-Killing `η`-Ricci
soliton, is `𝒟`-homothetically fixed, and satisfies `𝓛_W φ = 0`. -/
theorem intendedDomain_section3_example1_timelike :
    let g := example1Metric (-1) (by norm_num)
    let S := example1Structure (-1) (by norm_num)
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 * 1 + 1 ∧
      S.IsSasakianPseudoMetric ∧
      S.IsEtaRicciSoliton example1TimelikeSolitonVec (-3) (-3) ∧
      ¬ g.IsKillingField g.leviCivitaConnection example1TimelikeSolitonVec ∧
      S.IsDHomotheticallyFixed ∧
      (∀ (X : Π p : EuclideanSpace ℝ (Fin 3),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p),
        CMDiff ∞ (T% X) → ∀ p, S.lieDerivPhi example1TimelikeSolitonVec X p = 0) := by
  intro g S
  obtain ⟨hdim, hs, _, hsol, hnotK, _, _, _, _⟩ := counterexample_thm3_1_and_thm3_3a
  obtain ⟨_, _, hfix, hLφ⟩ :=
    hs.dHomotheticallyFixed_and_lieDerivPhi_eq_zero_of_not_isKillingField hdim (by omega) hsol hnotK
  exact ⟨hdim, hs, hsol, hnotK, hfix, hLφ⟩

/-- Concrete manifold witness for gradient and `ξ`-collinear `η`-Ricci solitons on
`K`-contact manifolds: `example1Structure 1` with `λ = 2`, `μ = -4` admits both the gradient
`η`-Ricci soliton `f = 0` and the nowhere-vanishing `ξ`-collinear `η`-Ricci soliton `V = 1 • ξ`,
with `Q φ = φ Q`, `Ric = -2 g + 4 η ⊗ η`, and `-ε λ - μ = 2`. -/
theorem intendedDomain_prop3_4_and_thm3_5_example1 :
    let g := example1Metric 1 (by norm_num)
    let S := example1Structure 1 (by norm_num)
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 * 1 + 1 ∧
      S.IsKContactPseudoMetric ∧
      S.IsGradientEtaRicciSoliton (fun _ ↦ (0 : ℝ)) 2 (-4) ∧
      S.IsEtaRicciSoliton (fun p ↦ (1 : ℝ) • S.ξ p) 2 (-4) ∧
      (∀ p u, g.ricciOp g.leviCivitaConnection p (S.φ p u) =
        S.φ p (g.ricciOp g.leviCivitaConnection p u)) ∧
      S.IsEtaEinsteinConst (-2) 4 ∧
      -S.eps * 2 - (-4) = 2 * (1 : ℝ) := by
  intro g S
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 * 1 + 1 := by
    simp [finrank_euclideanSpace]
  have hs : S.IsSasakianPseudoMetric := example1_isSasakian (by norm_num)
  have hk : S.IsKContactPseudoMetric := hs.isKContactPseudoMetric
  have hgrad : S.IsGradientEtaRicciSoliton (fun _ ↦ (0 : ℝ)) 2 (-4) := by
    refine ⟨contMDiff_const, fun p u v ↦ ?_⟩
    have hgrad0 : mgradient g (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) = 0 := by
      funext q; apply (g.nondegenerate q).1; intro w
      change g q (mgradient g (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) q) w = 0
      rw [apply_mgradient, mvfderiv_const]; rfl
    rw [hessian_def, hgrad0, g.leviCivitaConnection.zero, Pi.zero_apply, zero_apply, map_zero,
      zero_apply, example1_ricciTensor (by norm_num) p u v]
    ring
  have hcol : S.IsEtaRicciSoliton (fun p ↦ (1 : ℝ) • S.ξ p) 2 (-4) := by
    refine ⟨(contMDiff_const (c := (1 : ℝ))).smul_section S.contMDiff_ξ, fun p u v ↦ ?_⟩
    have h1 : (fun q ↦ (1 : ℝ) • S.ξ q) = S.ξ := funext fun q ↦ one_smul ℝ _
    rw [h1, (ContMDiffNondegenerateMetric.isKillingField_iff g _ S.ξ).mp hk.2 p,
      LinearMap.zero_apply, LinearMap.zero_apply, example1_ricciTensor (by norm_num) p u v]
    ring
  have hcomm : ∀ p u, g.ricciOp g.leviCivitaConnection p (S.φ p u) =
      S.φ p (g.ricciOp g.leviCivitaConnection p u) := fun p u ↦ hs.ricciOp_comp_φ p u
  obtain ⟨_, hE, hp⟩ :=
    S.isEtaEinsteinConst_and_param_eq_of_isKContact_isGradientEtaRicciSoliton hk hdim (by omega)
      hgrad
  exact ⟨hdim, hk, hgrad, hcol, hcomm, by simpa using hE, by simpa using hp⟩

/-- Concrete manifold witness for gradient `η`-Ricci solitons on `(κ, μ)`-contact
pseudo-metric manifolds: Blair's flat `3`-dimensional non-`K`-contact `(0, 0)`-contact metric
manifold (`ε κ = 0 < 1`) with gradient Ricci soliton `(f = 0, λ = 0, τ = 0)` satisfies
`R(u, v) ξ = 0`. -/
theorem intendedDomain_section4_blair :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 * 1 + 1 ∧
      blairStructure.IsKappaMuContactPseudoMetric 0 0 ∧
      ¬ blairStructure.IsKContactPseudoMetric ∧
      blairStructure.eps * 0 < 1 ∧
      blairStructure.IsGradientEtaRicciSoliton (fun _ ↦ (0 : ℝ)) 0 0 ∧
      ∀ (p : EuclideanSpace ℝ (Fin 3))
        (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) p),
        blairMetric.leviCivitaConnection.curvatureTensor p u v (blairStructure.ξ p) = 0 := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 * 1 + 1 := by
    simp [finrank_euclideanSpace]
  obtain ⟨hkm, hκ⟩ := blairStructure_isKappaMu_zero
  have hsol := blairStructure_gradientSoliton_zero
  exact ⟨hdim, hkm, blairStructure_not_isKContactPseudoMetric, hκ, hsol,
    fun p u v ↦ hkm.curvatureTensor_ξ_eq_zero_of_isGradientRicciSoliton hκ hdim hsol p u v⟩

end NonVacuity

end

end Papers.arxiv_2103_05052

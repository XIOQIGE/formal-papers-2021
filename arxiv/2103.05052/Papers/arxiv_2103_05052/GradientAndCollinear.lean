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

public import Papers.arxiv_2103_05052.SasakianSolitons

import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Gradient and `ξ`-Collinear $\eta$-Ricci Solitons on Contact Pseudo-Metric Manifolds

Formalizes the shared gradient `η`-Ricci soliton covariant-derivative and curvature identities, the
vanishing of `ξ`-collinear gradients on contact pseudo-metric manifolds, Proposition 3.4 (gradient
`η`-Ricci solitons on `K`-contact pseudo-metric manifolds are `η`-Einstein with constant potential
and `-ε λ - μ = 2n`), and Theorem 3.5 (`ξ`-collinear `η`-Ricci solitons on contact pseudo-metric
manifolds with `Q φ = φ Q`).

## Main declarations

- `AlmostContactPseudoMetricStructure.covDeriv_mgradient_eq_of_isGradientEtaRicciSoliton`,
  `curvatureTensor_mgradient_eq_of_isGradientEtaRicciSoliton`: covariant derivative and curvature
  identities for gradient `η`-Ricci solitons.
- `AlmostContactPseudoMetricStructure.mvfderiv_ξ_eq_zero_of_mgradient_collinear_ξ`,
  `mgradient_eq_zero_of_collinear_ξ`, `hessian_eq_zero_of_mgradient_collinear_ξ`: vanishing of
  gradients collinear with `ξ` on contact pseudo-metric manifolds of dimension `2n + 1` (`n > 0`).
- `AlmostContactPseudoMetricStructure.isEtaEinsteinConst_of_isKContact_isGradientEtaRicciSoliton`,
  `curvatureTensor_ξ_mgradient_of_isKContact_isGradientEtaRicciSoliton`,
  `param_eq_of_isKContact_isGradientEtaRicciSoliton`,
  `isEtaEinsteinConst_and_param_eq_of_isKContact_isGradientEtaRicciSoliton`: Proposition 3.4.
- `AlmostContactPseudoMetricStructure.lieDerivMetric_smul_ξ_eq`,
  `isEtaEinsteinConst_of_collinear_ξ_comm_φ`,
  `isKContact_and_isEtaEinsteinConst_of_collinear_ξ`,
  `isKContact_and_isEtaEinsteinConst_and_param_eq_of_collinear_ξ`,
  `isKContact_and_isEtaEinsteinConst_of_collinear_ξ_connected`: Theorem 3.5 (pointwise,
  nowhere-vanishing, and connected formulations).

## Source correspondence

- Eftekhar Asgharzadeh and Morteza Faghfouri, *$\eta$-Ricci solitons on contact pseudo-metric
  manifolds*, `arXiv:2103.05052v1`, Section 3: Proposition 3.4 (`main.tex:321–341`, eqs. (35)–(36)
  `\label{preposition1Rev2:formula1}`, `\label{rev:r1:eq1}`) and Theorem 3.5 (`main.tex:344–389`,
  eqs. (37)–(42)).

## Formalization notes

Theorem 3.5 (`main.tex:344–346`) omits the non-vanishing hypothesis on `f` in `V = f • ξ` (used in
its proof at `main.tex:348`). Without `f ≠ 0`, `V = 0` on Blair's flat 3D contact metric manifold
gives a counterexample (`counterexample_thm3_5_zero_potential` in `Examples.lean`). Both the
nowhere-vanishing and connected-non-zero repairs are proved here. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_05052

open Bundle CovariantDerivative FiberBundle TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace AlmostContactPseudoMetricStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-! ### Private Utilities -/

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiff_ξ' (S : AlmostContactPseudoMetricStructure g) : CMDiff ∞ (T% S.ξ) :=
  S.contMDiff_ξ

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem mdOf {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) (x : M) :
    MDiffAt (T% W) x :=
  hW.contMDiffAt.mdifferentiableAt (by simp)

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

omit [T2Space M] in
private theorem cov_const_smul (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (c : ℝ)
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ c • Y y) x u = c • g.leviCivitaConnection Y x u := by
  change g.leviCivitaConnection ((fun _ : M ↦ c) • Y) x u = _
  rw [(g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)).leibniz hY
    mdifferentiableAt_const (Set.mem_univ x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, mvfderiv_const,
    zero_apply, zero_smul, add_zero]

private theorem metric_φ_hOp_comm {S : AlmostContactPseudoMetricStructure g}
    (hc : S.IsContactPseudoMetric) (x : M) (u v : TangentSpace I x) :
    g x (S.φ x (S.hOp x u)) v = g x u (S.φ x (S.hOp x v)) := by
  rw [S.metric_φ_left, S.metric_hOp_comm hc, S.hOp_φ_eq_neg_φ_hOp hc, map_neg, neg_neg]

/-! ### 1. Shared Gradient Soliton and `ξ`-Collinear Gradient Lemmas -/

/-- Operator form of the gradient `η`-Ricci soliton equation:
`∇_u (Df) = -Q u - λ u - (ε μ η(u)) ξ`. -/
theorem covDeriv_mgradient_eq_of_isGradientEtaRicciSoliton
    (S : AlmostContactPseudoMetricStructure g) {f : M → ℝ} {lam mu : ℝ}
    (hsol : S.IsGradientEtaRicciSoliton f lam mu) (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection (mgradient g f) x u =
      -g.ricciOp g.leviCivitaConnection x u - lam • u - (S.eps * mu * S.η x u) • S.ξ x := by
  refine eq_of_apply_eq g fun v ↦ ?_
  have hs := hsol.soliton_eq x u v
  rw [hessian_def] at hs
  simp only [map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply, smul_eq_mul,
    g.apply_ricciOp_apply, S.metric_ξ_left]
  linear_combination hs + mu * S.η x u * S.η x v * S.eps_mul_eps

/-- Curvature identity for a gradient `η`-Ricci soliton:
`R(X, Y)(Df) = (ε μ (∇_Y η) X) ξ + (ε μ η(X)) ∇_Y ξ + (∇_Y Q) X`
`  - (ε μ (∇_X η) Y) ξ - (ε μ η(Y)) ∇_X ξ - (∇_X Q) Y`. -/
theorem curvatureTensor_mgradient_eq_of_isGradientEtaRicciSoliton
    (S : AlmostContactPseudoMetricStructure g) {f : M → ℝ} {lam mu : ℝ}
    (hsol : S.IsGradientEtaRicciSoliton f lam mu)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    g.leviCivitaConnection.curvatureTensor x (X x) (Y x) (mgradient g f x) =
      (S.eps * mu * S.covDerivEta Y X x) • S.ξ x +
        (S.eps * mu * S.η x (X x)) • g.leviCivitaConnection S.ξ x (Y x) +
        covDerivRicciOp g Y X x -
        (S.eps * mu * S.covDerivEta X Y x) • S.ξ x -
        (S.eps * mu * S.η x (Y x)) • g.leviCivitaConnection S.ξ x (X x) -
        covDerivRicciOp g X Y x := by
  have hcov := g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)
  have hDf : CMDiff ∞ (T% (mgradient g f)) := contMDiff_mgradient g hsol.contMDiff
  have hstep : ∀ ⦃A B : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% A) → CMDiff ∞ (T% B) →
      g.leviCivitaConnection (fun y ↦ g.leviCivitaConnection (mgradient g f) y (B y)) x (A x) =
        -g.leviCivitaConnection (fun y ↦ g.ricciOp g.leviCivitaConnection y (B y)) x (A x) -
          lam • g.leviCivitaConnection B x (A x) -
          (S.eps * mu * mvfderiv I (fun y ↦ S.η y (B y)) x (A x)) • S.ξ x -
          (S.eps * mu * S.η x (B x)) • g.leviCivitaConnection S.ξ x (A x) := fun {A B} _ hB ↦ by
    have hQB := contMDiff_ricciOp_apply g hB
    let a : M → ℝ := fun y ↦ S.eps * mu * S.η y (B y)
    have ha : ContMDiff I 𝓘(ℝ) ∞ a := contMDiff_const.mul (S.contMDiff_η_apply hB)
    have ha_eq : a = (S.eps * mu) • fun y ↦ S.η y (B y) := rfl
    have h1s : CMDiff ∞ (T% fun y ↦ (-1 : ℝ) • g.ricciOp g.leviCivitaConnection y (B y)) :=
      (contMDiff_const (c := (-1 : ℝ))).smul_section hQB
    have h2s : CMDiff ∞ (T% fun y ↦ lam • B y) :=
      (contMDiff_const (c := lam)).smul_section hB
    have h3s : CMDiff ∞ (T% (a • S.ξ)) := ha.smul_section S.contMDiff_ξ'
    have hfun : (fun y ↦ g.leviCivitaConnection (mgradient g f) y (B y)) =
        ((fun y ↦ (-1 : ℝ) • g.ricciOp g.leviCivitaConnection y (B y)) -
          (fun y ↦ lam • B y)) - (a • S.ξ) :=
      funext fun y ↦ by
        rw [S.covDeriv_mgradient_eq_of_isGradientEtaRicciSoliton hsol y (B y)]
        simp [a]
    rw [hfun, g.leviCivitaConnection.isCovariantDerivativeOnUniv.sub (x := x)
        (mdOf (h1s.sub_section h2s) x) (mdOf h3s x), sub_apply,
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.sub (x := x) (mdOf h1s x) (mdOf h2s x),
      sub_apply, cov_const_smul g (-1) (mdOf hQB x) (A x), cov_const_smul g lam (mdOf hB x) (A x),
      hcov.leibniz (S.mdifferentiableAt_ξ x) (ha.contMDiffAt.mdifferentiableAt (by simp))
        (Set.mem_univ x)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_one_smul]
    rw [ha_eq, TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul]
    module
  rw [g.leviCivitaConnection.curvatureTensor_apply x hX hY hDf,
    g.leviCivitaConnection.curvatureOperator_apply, hstep hX hY, hstep hY hX,
    S.covDeriv_mgradient_eq_of_isGradientEtaRicciSoliton hsol x (mlieBracket I X Y x),
    ← torsion_free g (mdOf hX x) (mdOf hY x), covDerivEta_def, covDerivEta_def,
    covDerivRicciOp_def, covDerivRicciOp_def]
  simp only [map_sub]
  module

/-- If the gradient `Df` of a smooth function `f` on a `(2n + 1)`-dimensional contact pseudo-metric
manifold (`n > 0`) is collinear with `ξ` (`Df = (ε ξ(f)) ξ`), then `ξ(f) = 0` everywhere. -/
theorem mvfderiv_ξ_eq_zero_of_mgradient_collinear_ξ
    (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hcol : ∀ x : M, mgradient g f x = (S.eps * mvfderiv I f x (S.ξ x)) • S.ξ x) (x : M) :
    mvfderiv I f x (S.ξ x) = 0 := by
  have hcov := g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)
  let β : M → ℝ := fun y ↦ mvfderiv I f y (S.ξ y)
  have hβ : ContMDiff I 𝓘(ℝ) ∞ β :=
    (hf.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp S.contMDiff_ξ
  let α : M → ℝ := S.eps • β
  have hαd : MDiffAt α x :=
    (contMDiff_const.mul hβ).contMDiffAt.mdifferentiableAt (by simp)
  have hfun : mgradient g f = α • S.ξ := funext fun y ↦ hcol y
  have hhess : ∀ u v : TangentSpace I x,
      hessian g f x u v =
        mvfderiv I β x u * S.η x v -
          β x * g x (S.φ x u) v - S.eps * β x * g x (S.φ x (S.hOp x u)) v := fun u v ↦ by
    rw [hessian_def, hfun, hcov.leibniz (S.mdifferentiableAt_ξ x) hαd (Set.mem_univ x)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_eq_mul, S.metric_ξ_left, S.covDeriv_ξ_eq hc x u]
    rw [show mvfderiv I α x u = S.eps * mvfderiv I β x u by
      dsimp only [α]; rw [TauCeti.mvfderiv_const_smul_field, smul_apply, smul_eq_mul]]
    simp only [α, Pi.smul_apply, smul_eq_mul, map_sub, map_smul, sub_apply, smul_apply]
    linear_combination (mvfderiv I β x u * S.η x v - β x * g x (S.φ x u) v) * S.eps_mul_eps
  obtain ⟨b, σ, hσ, hb, _, _, hφb⟩ := S.exists_pseudoOrthonormalPhiBasis hdim x
  obtain ⟨hφ1, hφ2, _⟩ := hφb ⟨0, hn⟩
  let u : TangentSpace I x := b ⟨0, by omega⟩
  let v : TangentSpace I x := b ⟨1, by omega⟩
  have hφu : S.φ x u = v := by simpa [u, v] using hφ1
  have hφv : S.φ x v = -u := by simpa [u, v] using hφ2
  have hηv : S.η x v = 0 := by rw [← hφu, S.η_φ]
  have hηu : S.η x u = 0 := by
    have h0 : S.η x (-u) = 0 := by rw [← hφv, S.η_φ]
    rw [map_neg, neg_eq_zero] at h0; exact h0
  have hgv : g x v v = σ ⟨1, by omega⟩ := by simpa [v] using hb ⟨1, by omega⟩ ⟨1, by omega⟩
  have hsym := hessian_comm g hf x u v
  rw [hhess u v, hhess v u, hηu, hηv, hφu, hφv, hgv,
    metric_φ_hOp_comm hc x v u, g.apply_comm x v (S.φ x (S.hOp x u))] at hsym
  simp only [map_neg, neg_apply, ← hφu, mul_zero, zero_sub] at hsym
  have hmul : 2 * β x * σ ⟨1, by omega⟩ = 0 := by
    have hguu : g x u u = σ ⟨0, by omega⟩ := by simpa [u] using hb ⟨0, by omega⟩ ⟨0, by omega⟩
    have hσ01 : σ ⟨1, by omega⟩ = σ ⟨0, by omega⟩ := (hφb ⟨0, hn⟩).2.2
    rw [hguu, ← hσ01] at hsym
    linarith
  have hσsq : σ ⟨1, by omega⟩ * σ ⟨1, by omega⟩ = 1 := by simpa [sq] using hσ ⟨1, by omega⟩
  have h2 : 2 * β x = 0 := by
    linear_combination σ ⟨1, by omega⟩ * hmul - 2 * β x * hσsq
  change β x = 0
  linarith

/-- If the gradient `Df` of a smooth function `f` on a `(2n + 1)`-dimensional contact pseudo-metric
manifold (`n > 0`) is collinear with `ξ`, then `Df = 0` everywhere. -/
theorem mgradient_eq_zero_of_collinear_ξ
    (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hcol : ∀ x : M, mgradient g f x = (S.eps * mvfderiv I f x (S.ξ x)) • S.ξ x) (x : M) :
    mgradient g f x = 0 := by
  rw [hcol x, S.mvfderiv_ξ_eq_zero_of_mgradient_collinear_ξ hc hdim hn hf hcol x, mul_zero,
    zero_smul]

/-- If the gradient `Df` of a smooth function `f` on a `(2n + 1)`-dimensional contact pseudo-metric
manifold (`n > 0`) is collinear with `ξ`, then `Hess f = 0` everywhere. -/
theorem hessian_eq_zero_of_mgradient_collinear_ξ
    (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hcol : ∀ x : M, mgradient g f x = (S.eps * mvfderiv I f x (S.ξ x)) • S.ξ x)
    (x : M) (u v : TangentSpace I x) :
    hessian g f x u v = 0 := by
  have hzero : mgradient g f = 0 := funext (S.mgradient_eq_zero_of_collinear_ξ hc hdim hn hf hcol)
  rw [hessian_def, hzero, g.leviCivitaConnection.zero]
  simp

/-! ### 2. Proposition 3.4: Gradient `η`-Ricci Solitons on `K`-Contact Manifolds -/

/-- Curvature formula along `ξ` for a gradient `η`-Ricci soliton on a `(2n + 1)`-dimensional
`K`-contact pseudo-metric manifold: `R(u, ξ)(Df) = (μ + 2n) φ u - ε φ (Q u)`. -/
theorem curvatureTensor_ξ_mgradient_of_isKContact_isGradientEtaRicciSoliton
    (S : AlmostContactPseudoMetricStructure g) (hk : S.IsKContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1)
    {f : M → ℝ} {lam mu : ℝ} (hsol : S.IsGradientEtaRicciSoliton f lam mu)
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u (S.ξ x) (mgradient g f x) =
      (mu + 2 * (n : ℝ)) • S.φ x u -
        S.eps • S.φ x (g.ricciOp g.leviCivitaConnection x u) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  rw [S.curvatureTensor_mgradient_eq_of_isGradientEtaRicciSoliton hsol hX S.contMDiff_ξ' x,
    S.covDerivEta_eq_of_isKContact hk S.ξ hX x,
    S.covDerivEta_eq_of_isKContact hk X S.contMDiff_ξ' x,
    S.covDeriv_ξ_ξ hk.1 x, S.covDeriv_ξ_eq_of_isKContact hk x (X x),
    S.covDerivRicciOp_along_ξ_of_isKContact hk hX x,
    S.covDerivRicciOp_ξ_of_isKContact hk hdim X x,
    S.metric_ξ_left, S.η_φ, S.φ_ξ, S.η_ξ]
  simp only [map_zero, mul_zero, zero_smul, smul_zero, add_zero, sub_zero, mul_one, smul_sub,
    neg_smul, smul_neg, smul_smul]
  rw [show S.eps * mu * S.eps = mu by linear_combination mu * S.eps_mul_eps]
  module

/-- On a `(2n + 1)`-dimensional `K`-contact pseudo-metric manifold (`n > 0`), any gradient
`η`-Ricci soliton `(g, Df, λ, μ)` has vanishing gradient `Df = 0` and is `η`-Einstein with
`Ric = -λ g - μ η ⊗ η`. -/
theorem isEtaEinsteinConst_of_isKContact_isGradientEtaRicciSoliton
    (S : AlmostContactPseudoMetricStructure g) (hk : S.IsKContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {f : M → ℝ} {lam mu : ℝ} (hsol : S.IsGradientEtaRicciSoliton f lam mu) :
    (∀ x : M, mgradient g f x = 0) ∧ S.IsEtaEinsteinConst (-lam) (-mu) := by
  have hcol : ∀ x : M, mgradient g f x = (S.eps * mvfderiv I f x (S.ξ x)) • S.ξ x := fun x ↦ by
    refine eq_of_apply_eq g fun u ↦ ?_
    have hR := congrArg (fun w ↦ g x w (S.ξ x))
      (S.curvatureTensor_ξ_mgradient_of_isKContact_isGradientEtaRicciSoliton hk hdim hsol x u)
    rw [g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_eq_neg,
      S.curvatureTensor_ξ_ξ_of_isKContact hk x u, map_sub, map_smul, smul_eq_mul,
      apply_mgradient, apply_mgradient] at hR
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, apply_mgradient,
      S.metric_ξ_right, S.η_φ, mul_zero, sub_self, S.metric_ξ_left] at hR ⊢
    linear_combination -hR - S.η x u * mvfderiv I f x (S.ξ x) * S.eps_mul_eps
  refine ⟨S.mgradient_eq_zero_of_collinear_ξ hk.1 hdim hn hsol.contMDiff hcol, fun x u v ↦ ?_⟩
  have hs := hsol.soliton_eq x u v
  rw [S.hessian_eq_zero_of_mgradient_collinear_ξ hk.1 hdim hn hsol.contMDiff hcol x u v] at hs
  linarith

/-- On a nonempty `(2n + 1)`-dimensional `K`-contact pseudo-metric manifold (`n > 0`) admitting a
gradient `η`-Ricci soliton `(g, Df, λ, μ)`, the soliton constants satisfy `-ε λ - μ = 2n`. -/
theorem param_eq_of_isKContact_isGradientEtaRicciSoliton [Nonempty M]
    (S : AlmostContactPseudoMetricStructure g) (hk : S.IsKContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {f : M → ℝ} {lam mu : ℝ} (hsol : S.IsGradientEtaRicciSoliton f lam mu) :
    -S.eps * lam - mu = 2 * (n : ℝ) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hE := (S.isEtaEinsteinConst_of_isKContact_isGradientEtaRicciSoliton hk hdim hn hsol).2
    x (S.ξ x) (S.ξ x)
  rw [S.ricciTensor_ξ_of_isKContact hk hdim x (S.ξ x), S.metric_ξ_ξ, S.η_ξ] at hE
  linarith

/-- On a nonempty `(2n + 1)`-dimensional `K`-contact pseudo-metric manifold (`n > 0`), any
gradient `η`-Ricci soliton `(g, Df, λ, μ)` has `Df = 0`, `Ric = -λ g - μ η ⊗ η`, and
`-ε λ - μ = 2n`. -/
theorem isEtaEinsteinConst_and_param_eq_of_isKContact_isGradientEtaRicciSoliton [Nonempty M]
    (S : AlmostContactPseudoMetricStructure g) (hk : S.IsKContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {f : M → ℝ} {lam mu : ℝ} (hsol : S.IsGradientEtaRicciSoliton f lam mu) :
    (∀ x : M, mgradient g f x = 0) ∧
      S.IsEtaEinsteinConst (-lam) (-mu) ∧
      -S.eps * lam - mu = 2 * (n : ℝ) :=
  let ⟨hgrad, hE⟩ := S.isEtaEinsteinConst_of_isKContact_isGradientEtaRicciSoliton hk hdim hn hsol
  ⟨hgrad, hE, S.param_eq_of_isKContact_isGradientEtaRicciSoliton hk hdim hn hsol⟩

/-! ### 3. Theorem 3.5: `η`-Ricci Solitons with Potential Collinear to `ξ` -/

/-- Lie derivative of the metric along a `ξ`-collinear vector field `V = f • ξ` on a contact
pseudo-metric manifold: `(𝓛_{f ξ} g)(u, v) = ε u(f) η(v) + ε v(f) η(u) - 2 f g(φ(h u), v)`. -/
theorem lieDerivMetric_smul_ξ_eq (S : AlmostContactPseudoMetricStructure g)
    (hc : S.IsContactPseudoMetric) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) (u v : TangentSpace I x) :
    g.lieDerivMetric g.leviCivitaConnection (fun y ↦ f y • S.ξ y) x u v =
      S.eps * mvfderiv I f x u * S.η x v + S.eps * mvfderiv I f x v * S.η x u -
        2 * f x * g x (S.φ x (S.hOp x u)) v := by
  have hcov := g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)
  have hfd : MDiffAt f x := hf.contMDiffAt.mdifferentiableAt (by simp)
  have hleib : ∀ w : TangentSpace I x,
      g.leviCivitaConnection (fun y ↦ f y • S.ξ y) x w =
        mvfderiv I f x w • S.ξ x + f x • g.leviCivitaConnection S.ξ x w := fun w ↦ by
    change g.leviCivitaConnection (f • S.ξ) x w = _
    rw [hcov.leibniz (S.mdifferentiableAt_ξ x) hfd (Set.mem_univ x)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    exact add_comm _ _
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, hleib u, hleib v,
    S.covDeriv_ξ_eq hc x u, S.covDeriv_ξ_eq hc x v]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
    S.metric_ξ_left, S.metric_ξ_right, S.metric_φ_right x u v,
    ← metric_φ_hOp_comm hc x u v]
  ring

/-- On a `(2n + 1)`-dimensional contact pseudo-metric manifold (`n > 0`), if `(g, f • ξ, λ, μ)`
is an `η`-Ricci soliton for a smooth function `f` and `Q φ = φ Q`, then `Df = 0`,
`Ric = -λ g - μ η ⊗ η`, and `f x • φ (h u) = 0` for all `x` and `u`. -/
theorem isEtaEinsteinConst_of_collinear_ξ_comm_φ
    (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {lam mu : ℝ}
    (hsol : S.IsEtaRicciSoliton (fun x ↦ f x • S.ξ x) lam mu)
    (hcomm : ∀ x u, g.ricciOp g.leviCivitaConnection x (S.φ x u) =
      S.φ x (g.ricciOp g.leviCivitaConnection x u)) :
    (∀ x : M, mgradient g f x = 0) ∧
      S.IsEtaEinsteinConst (-lam) (-mu) ∧
      ∀ (x : M) (u : TangentSpace I x), f x • S.φ x (S.hOp x u) = 0 := by
  have heq : ∀ (x : M) (u v : TangentSpace I x),
      S.eps * mvfderiv I f x u * S.η x v + S.eps * mvfderiv I f x v * S.η x u -
        2 * f x * g x (S.φ x (S.hOp x u)) v +
        2 * g.leviCivitaConnection.ricciTensor x u v +
        2 * lam * g x u v + 2 * mu * S.η x u * S.η x v = 0 := fun x u v ↦ by
    have hs := hsol.soliton_eq x u v
    rwa [S.lieDerivMetric_smul_ξ_eq hc hf x u v] at hs
  have hQξ : ∀ x : M, g.ricciOp g.leviCivitaConnection x (S.ξ x) =
      (S.eps * g.leviCivitaConnection.ricciTensor x (S.ξ x) (S.ξ x)) • S.ξ x := fun x ↦ by
    have hφQξ : S.φ x (g.ricciOp g.leviCivitaConnection x (S.ξ x)) = 0 := by
      rw [← hcomm x (S.ξ x), S.φ_ξ, map_zero]
    have hφ2 := congrArg (S.φ x) hφQξ
    rw [S.φ_apply_φ, map_zero] at hφ2
    have hηQξ : S.η x (g.ricciOp g.leviCivitaConnection x (S.ξ x)) =
        S.eps * g.leviCivitaConnection.ricciTensor x (S.ξ x) (S.ξ x) := by
      rw [S.η_eq_eps_mul_metric_ξ, g.apply_comm, g.apply_ricciOp_apply]
    rw [hηQξ] at hφ2
    exact eq_of_sub_eq_zero (by linear_combination (norm := module) -hφ2)
  have hcol : ∀ x : M, mgradient g f x = (S.eps * mvfderiv I f x (S.ξ x)) • S.ξ x := fun x ↦ by
    have hξξ := heq x (S.ξ x) (S.ξ x)
    rw [S.hOp_ξ, map_zero, map_zero, zero_apply, S.metric_ξ_ξ, S.η_ξ] at hξξ
    refine eq_of_apply_eq g fun u ↦ ?_
    have huξ := heq x u (S.ξ x)
    rw [S.metric_ξ_right, S.η_φ, S.metric_ξ_right, S.η_ξ,
      g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm x u (S.ξ x),
      ← g.apply_ricciOp_apply, hQξ x, map_smul, smul_apply, smul_eq_mul, S.metric_ξ_left] at huξ
    have hric : S.eps * g.leviCivitaConnection.ricciTensor x (S.ξ x) (S.ξ x) *
        (S.eps * S.η x u) = g.leviCivitaConnection.ricciTensor x (S.ξ x) (S.ξ x) * S.η x u := by
      linear_combination g.leviCivitaConnection.ricciTensor x (S.ξ x) (S.ξ x) * S.η x u *
        S.eps_mul_eps
    rw [hric] at huξ
    have hmul : S.eps * (mvfderiv I f x u - S.η x u * mvfderiv I f x (S.ξ x)) = 0 := by
      linear_combination huξ - S.η x u * hξξ
    rw [apply_mgradient, map_smul, smul_apply, smul_eq_mul, S.metric_ξ_left]
    linear_combination S.eps * hmul - mvfderiv I f x u * S.eps_mul_eps
  have hgrad := S.mgradient_eq_zero_of_collinear_ξ hc hdim hn hf hcol
  have hdf0 : ∀ (x : M) (u : TangentSpace I x), mvfderiv I f x u = 0 := fun x u ↦ by
    rw [← apply_mgradient g f x u, hgrad x, map_zero, zero_apply]
  have hop : ∀ (x : M) (u : TangentSpace I x),
      -(f x • S.φ x (S.hOp x u)) + g.ricciOp g.leviCivitaConnection x u + lam • u +
        (S.eps * mu * S.η x u) • S.ξ x = 0 := fun x u ↦ by
    refine eq_of_apply_eq g fun v ↦ ?_
    have hs := heq x u v
    rw [hdf0 x u, hdf0 x v, ← g.apply_ricciOp_apply] at hs
    simp only [map_add, map_neg, map_smul, map_zero, add_apply, neg_apply, smul_apply, zero_apply,
      smul_eq_mul, S.metric_ξ_left]
    linear_combination (1 / 2 : ℝ) * hs + mu * S.η x u * S.η x v * S.eps_mul_eps
  have hQφ : ∀ (x : M) (u : TangentSpace I x),
      g.ricciOp g.leviCivitaConnection x (S.φ x u) = -lam • S.φ x u := fun x u ↦ by
    have h1 := hop x (S.φ x u)
    rw [S.η_φ, mul_zero, zero_smul, add_zero] at h1
    have h2 := congrArg (S.φ x) (hop x u)
    simp only [map_add, map_neg, map_smul, map_zero, S.φ_ξ, smul_zero, add_zero, ← hcomm x u] at h2
    have h3 : S.φ x (S.φ x (S.hOp x u)) = -S.φ x (S.hOp x (S.φ x u)) := by
      rw [S.hOp_φ_eq_neg_φ_hOp hc x u, map_neg, neg_neg]
    rw [h3, smul_neg, neg_neg] at h2
    have hsum : (2 : ℝ) • (g.ricciOp g.leviCivitaConnection x (S.φ x u) + lam • S.φ x u) = 0 := by
      linear_combination (norm := module) h1 + h2
    have hzero : g.ricciOp g.leviCivitaConnection x (S.φ x u) + lam • S.φ x u = 0 := by
      simpa using congrArg ((2⁻¹ : ℝ) • ·) hsum
    exact eq_of_sub_eq_zero (by linear_combination (norm := module) hzero)
  have hQξ' : ∀ x : M,
      g.ricciOp g.leviCivitaConnection x (S.ξ x) = (-lam - S.eps * mu) • S.ξ x := fun x ↦ by
    have h1 := hop x (S.ξ x)
    rw [S.hOp_ξ, map_zero, smul_zero, neg_zero, zero_add, S.η_ξ, mul_one] at h1
    exact eq_of_sub_eq_zero (by linear_combination (norm := module) h1)
  have hQeq : ∀ (x : M) (u : TangentSpace I x),
      g.ricciOp g.leviCivitaConnection x u = -lam • u - (S.eps * mu * S.η x u) • S.ξ x :=
    fun x u ↦ by
      have hu : u = S.φ x (-S.φ x u) + S.η x u • S.ξ x := by
        rw [map_neg, S.φ_apply_φ]; abel
      conv_lhs => rw [hu]
      rw [map_add, map_smul, hQφ x (-S.φ x u), hQξ' x, map_neg, S.φ_apply_φ]
      module
  refine ⟨hgrad, fun x u v ↦ ?_, fun x u ↦ ?_⟩
  · rw [← g.apply_ricciOp_apply, hQeq x u]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, S.metric_ξ_left]
    linear_combination -mu * S.η x u * S.η x v * S.eps_mul_eps
  · have h1 := hop x u
    rw [hQeq x u] at h1
    exact eq_of_sub_eq_zero (by linear_combination (norm := module) -h1)

/-- On a `(2n + 1)`-dimensional contact pseudo-metric manifold (`n > 0`), if `(g, f • ξ, λ, μ)`
is an `η`-Ricci soliton for a nowhere-vanishing smooth function `f` and `Q φ = φ Q`, then `M` is
an `η`-Einstein `K`-contact pseudo-metric manifold with `Ric = -λ g - μ η ⊗ η` and
`-ε λ - μ = 2n` whenever `M` is nonempty. -/
theorem isKContact_and_isEtaEinsteinConst_of_collinear_ξ
    (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf0 : ∀ x : M, f x ≠ 0) {lam mu : ℝ}
    (hsol : S.IsEtaRicciSoliton (fun x ↦ f x • S.ξ x) lam mu)
    (hcomm : ∀ x u, g.ricciOp g.leviCivitaConnection x (S.φ x u) =
      S.φ x (g.ricciOp g.leviCivitaConnection x u)) :
    S.IsKContactPseudoMetric ∧
      S.IsEtaEinsteinConst (-lam) (-mu) ∧
      ∀ [Nonempty M], -S.eps * lam - mu = 2 * (n : ℝ) := by
  obtain ⟨_, hE, hfh⟩ := S.isEtaEinsteinConst_of_collinear_ξ_comm_φ hc hdim hn hf hsol hcomm
  have hk : S.IsKContactPseudoMetric := by
    rw [S.isKContactPseudoMetric_iff_hOp_eq_zero]
    refine ⟨hc, fun x ↦ LinearMap.ext fun u ↦ ?_⟩
    have hφh : S.φ x (S.hOp x u) = 0 :=
      (smul_eq_zero.mp (hfh x u)).resolve_left (hf0 x)
    have hsq := congrArg (S.φ x) hφh
    simpa [S.φ_apply_φ, S.η_hOp hc] using hsq
  refine ⟨hk, hE, fun [Nonempty M] ↦ ?_⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have hx := hE x (S.ξ x) (S.ξ x)
  rw [S.ricciTensor_ξ_of_isKContact hk hdim x (S.ξ x), S.metric_ξ_ξ, S.η_ξ] at hx
  linarith

/-- On a nonempty `(2n + 1)`-dimensional contact pseudo-metric manifold (`n > 0`), if
`(g, f • ξ, λ, μ)` is an `η`-Ricci soliton for a nowhere-vanishing smooth function `f` and
`Q φ = φ Q`, then `M` is an `η`-Einstein `K`-contact pseudo-metric manifold with
`Ric = -λ g - μ η ⊗ η` and `-ε λ - μ = 2n`. -/
theorem isKContact_and_isEtaEinsteinConst_and_param_eq_of_collinear_ξ [Nonempty M]
    (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf0 : ∀ x : M, f x ≠ 0) {lam mu : ℝ}
    (hsol : S.IsEtaRicciSoliton (fun x ↦ f x • S.ξ x) lam mu)
    (hcomm : ∀ x u, g.ricciOp g.leviCivitaConnection x (S.φ x u) =
      S.φ x (g.ricciOp g.leviCivitaConnection x u)) :
    S.IsKContactPseudoMetric ∧
      S.IsEtaEinsteinConst (-lam) (-mu) ∧
      -S.eps * lam - mu = 2 * (n : ℝ) :=
  let ⟨hk, hE, hp⟩ :=
    S.isKContact_and_isEtaEinsteinConst_of_collinear_ξ hc hdim hn hf hf0 hsol hcomm
  ⟨hk, hE, hp⟩

/-- On a connected `(2n + 1)`-dimensional contact pseudo-metric manifold (`n > 0`), if
`(g, f • ξ, λ, μ)` is an `η`-Ricci soliton for a non-zero smooth function `f` (`∃ x, f x ≠ 0`) and
`Q φ = φ Q`, then `f` is constant and nowhere zero, `M` is an `η`-Einstein `K`-contact
pseudo-metric manifold with `Ric = -λ g - μ η ⊗ η`, and `-ε λ - μ = 2n`. -/
theorem isKContact_and_isEtaEinsteinConst_of_collinear_ξ_connected [ConnectedSpace M]
    (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (hn : 0 < n)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf0 : ∃ x : M, f x ≠ 0) {lam mu : ℝ}
    (hsol : S.IsEtaRicciSoliton (fun x ↦ f x • S.ξ x) lam mu)
    (hcomm : ∀ x u, g.ricciOp g.leviCivitaConnection x (S.φ x u) =
      S.φ x (g.ricciOp g.leviCivitaConnection x u)) :
    S.IsKContactPseudoMetric ∧
      S.IsEtaEinsteinConst (-lam) (-mu) ∧
      -S.eps * lam - mu = 2 * (n : ℝ) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨hgrad, _, _⟩ := S.isEtaEinsteinConst_of_collinear_ξ_comm_φ hc hdim hn hf hsol hcomm
  have hmf0 : ∀ x : M, mfderiv I 𝓘(ℝ) f x = 0 := fun x ↦ by
    rw [← TauCeti.mvfderiv_eq_zero_iff]
    ext u
    rw [← apply_mgradient g f x u, hgrad x]
    simp
  obtain ⟨x₀, hx₀⟩ := hf0
  have hf_ne : ∀ x : M, f x ≠ 0 := fun x ↦ by
    have hconst := (hf.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hmf0 x x₀
    rwa [hconst]
  exact S.isKContact_and_isEtaEinsteinConst_and_param_eq_of_collinear_ξ hc hdim hn hf hf_ne hsol
    hcomm

end AlmostContactPseudoMetricStructure

end

end Papers.arxiv_2103_05052

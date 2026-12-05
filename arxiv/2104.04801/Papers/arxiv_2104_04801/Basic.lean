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

public import Papers.arxiv_2104_04801.Defs

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Foundations, Sasakian Preliminaries, and Contact Non-Integrability

Section 1 soliton characterizations, Section 2 Sasakian preliminaries (`Lemma 2.1`,
`Theorem 2.1`, Equations 2.1–2.6), contact-distribution bracket-constancy lemmas, and
automatic smoothness of the conformal pressure `p` for `arXiv:2104.04801`.

## Source correspondence
- `main.tex` (`arXiv:2104.04801v1`):
  Section 1 (Equations 1.7–1.8), Section 2 (Lemma 2.1, Theorem 2.1, Equations 2.1–2.6), and
  Section 3 (Definition 3.1).

## Formalization notes
- See `Papers/arxiv-2104.04801/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_04801

open Bundle CovariantDerivative Metric TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

section SolitonPreliminaries

/-- Unfolding lemma for `solitonRegimeOfReal`. -/
theorem solitonRegimeOfReal_def (lam : ℝ) :
    solitonRegimeOfReal lam =
      if 0 < lam then .shrinking else if lam = 0 then .steady else .expanding :=
  RiemannianGeometry.solitonRegimeOfReal_def lam

/-- A real parameter yields the shrinking regime iff it is positive. -/
theorem solitonRegimeOfReal_eq_shrinking_iff {lam : ℝ} :
    solitonRegimeOfReal lam = .shrinking ↔ 0 < lam :=
  RiemannianGeometry.solitonRegimeOfReal_eq_shrinking_iff

/-- A real parameter yields the steady regime iff it vanishes. -/
theorem solitonRegimeOfReal_eq_steady_iff {lam : ℝ} :
    solitonRegimeOfReal lam = .steady ↔ lam = 0 :=
  RiemannianGeometry.solitonRegimeOfReal_eq_steady_iff

/-- A real parameter yields the expanding regime iff it is negative. -/
theorem solitonRegimeOfReal_eq_expanding_iff {lam : ℝ} :
    solitonRegimeOfReal lam = .expanding ↔ lam < 0 :=
  RiemannianGeometry.solitonRegimeOfReal_eq_expanding_iff

section Concurrent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Unpacked characterization of `IsConcurrentVectorField`. -/
theorem isConcurrentVectorField_iff {V : Π x : M, TangentSpace I x} :
    IsConcurrentVectorField I V ↔
      CMDiff ∞ (T% V) ∧
        ∀ (x : M) (u : TangentSpace I x), leviCivitaConnection I M V x u = u := by
  let g := Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  change g.IsConcurrent V ↔ _
  rw [g.isConcurrent_iff]
  have hmc : IsMetricCompatible (M := M) (V := TangentSpace I) g.leviCivitaConnection := by
    rw [CovariantDerivative.isMetricCompatible_iff]
    intro z X σ τ hX hσ hτ
    have h := g.mvfderiv_inner_eq_leviCivitaConnection hX hσ hτ
    simp only [g, Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner] at h
    exact h
  have hLC1 : g.leviCivitaConnection.IsLeviCivitaConnection := ⟨hmc, g.torsion_leviCivitaConnection⟩
  have hLC2 : (leviCivitaConnection I M).IsLeviCivitaConnection :=
    isLeviCivitaConnection_leviCivitaConnection I
  refine and_congr_right fun hVsmooth ↦ forall₂_congr fun x u ↦ ?_
  rw [hLC1.uniqueness I hLC2 (hVsmooth.mdifferentiableAt (by simp)) u]

/-- Bridge identifying `IsConcurrentVectorField` with
`Bundle.ContMDiffRiemannianMetric.IsConcurrent` on the canonical bundled Riemannian metric. -/
theorem isConcurrentVectorField_iff_isConcurrent {V : Π x : M, TangentSpace I x} :
    IsConcurrentVectorField I V ↔
      (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
        (V := fun x : M ↦ TangentSpace I x)).IsConcurrent V :=
  Iff.rfl

section DotNotation

variable {I}

/-- Smoothness of a concurrent vector field. -/
theorem IsConcurrentVectorField.contMDiff
    {V : Π x : M, TangentSpace I x} (hV : IsConcurrentVectorField I V) :
    CMDiff ∞ (T% V) :=
  ((isConcurrentVectorField_iff I).mp hV).1

/-- Defining covariant-derivative identity `∇_u V = u` of a concurrent vector field. -/
theorem IsConcurrentVectorField.covDeriv_eq
    {V : Π x : M, TangentSpace I x} (hV : IsConcurrentVectorField I V)
    (x : M) (u : TangentSpace I x) :
    leviCivitaConnection I M V x u = u :=
  ((isConcurrentVectorField_iff I).mp hV).2 x u

end DotNotation

end Concurrent

section SolitonEquivalences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Unpacked characterization of `IsAlmostConformalRicciSoliton`. -/
theorem isAlmostConformalRicciSoliton_iff {V : Π x : M, TangentSpace I x} {lam p : M → ℝ} :
    IsAlmostConformalRicciSoliton I V lam p ↔
      CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ lam ∧ ∀ (x : M) (u v : TangentSpace I x),
        lieDerivMetric I V x u v + 2 * (leviCivitaConnection I M).ricciTensor x u v =
          (2 * lam x - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v :=
  RiemannianGeometry.isAlmostConformalRicciSoliton_iff I

/-- Unfolding lemma for `IsConformalRicciSoliton`. -/
theorem isConformalRicciSoliton_def {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ} :
    IsConformalRicciSoliton I V lam p ↔
      IsAlmostConformalRicciSoliton I V (fun _ ↦ lam) p :=
  RiemannianGeometry.isConformalRicciSoliton_def I

/-- Unpacked characterization of `IsConformalRicciSoliton`. -/
theorem isConformalRicciSoliton_iff {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ} :
    IsConformalRicciSoliton I V lam p ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        lieDerivMetric I V x u v + 2 * (leviCivitaConnection I M).ricciTensor x u v =
          (2 * lam - (p x + 2 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v :=
  RiemannianGeometry.isConformalRicciSoliton_iff I

/-- Convention bridge comparing `IsConformalRicciSoliton` with
`TauCeti.Manifold.IsConformalRicciSoliton` (opposite sign of `λ` and shifted pressure `p`). -/
theorem isConformalRicciSoliton_iff_tauCeti {V : Π x : M, TangentSpace I x} {lam : ℝ}
    {p : M → ℝ} :
    IsConformalRicciSoliton I V lam p ↔
      TauCeti.Manifold.IsConformalRicciSoliton I V (-lam)
        (fun x ↦ -(p x + 4 / (Module.finrank ℝ E : ℝ))) :=
  RiemannianGeometry.isConformalRicciSoliton_iff_tauCeti I

/-- Unpacked characterization of `IsAlmostConformalGradientRicciSoliton`. -/
theorem isAlmostConformalGradientRicciSoliton_iff {f lam p : M → ℝ} :
    IsAlmostConformalGradientRicciSoliton I f lam p ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ContMDiff I 𝓘(ℝ) ∞ lam ∧ ∀ (x : M) (u v : TangentSpace I x),
        hessian I f x u v + (leviCivitaConnection I M).ricciTensor x u v =
          (lam x - (p x / 2 + 1 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v :=
  RiemannianGeometry.isAlmostConformalGradientRicciSoliton_iff I

/-- Equivalence between the Hessian equation `IsAlmostConformalGradientRicciSoliton I f lam p` and
the Lie-derivative equation `IsAlmostConformalRicciSoliton I (mgradient I f) lam p`. -/
theorem isAlmostConformalGradientRicciSoliton_iff_isAlmostConformalRicciSoliton
    {f lam p : M → ℝ} :
    IsAlmostConformalGradientRicciSoliton I f lam p ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ IsAlmostConformalRicciSoliton I (mgradient I f) lam p :=
  RiemannianGeometry.isAlmostConformalGradientRicciSoliton_iff_isAlmostConformalRicciSoliton I

/-- Unfolding lemma for `IsConformalGradientRicciSoliton`. -/
theorem isConformalGradientRicciSoliton_def {f : M → ℝ} {lam : ℝ} {p : M → ℝ} :
    IsConformalGradientRicciSoliton I f lam p ↔
      IsAlmostConformalGradientRicciSoliton I f (fun _ ↦ lam) p :=
  RiemannianGeometry.isConformalGradientRicciSoliton_def I

/-- Unpacked characterization of `IsConformalGradientRicciSoliton`. -/
theorem isConformalGradientRicciSoliton_iff {f : M → ℝ} {lam : ℝ} {p : M → ℝ} :
    IsConformalGradientRicciSoliton I f lam p ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u v : TangentSpace I x),
        hessian I f x u v + (leviCivitaConnection I M).ricciTensor x u v =
          (lam - (p x / 2 + 1 / (Module.finrank ℝ E : ℝ))) * inner ℝ u v :=
  RiemannianGeometry.isConformalGradientRicciSoliton_iff I

/-- A conformal gradient Ricci soliton defines a conformal Ricci soliton with `V = grad f`. -/
theorem IsConformalGradientRicciSoliton.toIsConformalRicciSoliton
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ} (h : IsConformalGradientRicciSoliton I f lam p) :
    IsConformalRicciSoliton I (mgradient I f) lam p :=
  RiemannianGeometry.IsConformalGradientRicciSoliton.toIsConformalRicciSoliton (I := I) h

/-- At pressure `p = -2 / dim M`, a conformal gradient Ricci soliton reduces to an ordinary
gradient Ricci soliton `Hess f + Ric = λ g`. -/
theorem isConformalGradientRicciSoliton_neg_two_div_finrank_iff {f : M → ℝ} {lam : ℝ} :
    IsConformalGradientRicciSoliton I f lam (fun _ ↦ -(2 / (Module.finrank ℝ E : ℝ))) ↔
      TauCeti.Manifold.IsGradientRicciSoliton I f lam :=
  RiemannianGeometry.isConformalGradientRicciSoliton_neg_two_div_finrank_iff I

end SolitonEquivalences

end SolitonPreliminaries

section SasakianPreliminaries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Lemma 2.1**: Every smooth almost contact structure on a σ-compact Hausdorff smooth
finite-dimensional manifold admits a compatible smooth Riemannian metric. -/
theorem exists_compatible_metric [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    (S : SmoothAlmostContactStructure I M) :
    ∃ g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      (∀ x u v, g.inner x (S.φ x u) (S.φ x v) = g.inner x u v - S.η x u * S.η x v) ∧
      (∀ x u, S.η x u = g.inner x u (S.ξ x)) :=
  ContactGeometry.SmoothAlmostContactStructure.exists_compatible_metric S

/-- Every smooth almost contact structure on a σ-compact Hausdorff smooth finite-dimensional
manifold induces an `AlmostContactMetricStructure` on `TauCeti.WithMetric g`. -/
theorem exists_almostContactMetricStructure [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] (S : SmoothAlmostContactStructure I M) :
    ∃ (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      (S' : AlmostContactMetricStructure I (TauCeti.WithMetric g)),
      ∀ x : TauCeti.WithMetric g, S'.toAlmostContact x = S.toAlmostContact x.ofWithMetric :=
  ContactGeometry.SmoothAlmostContactStructure.exists_almostContactMetricStructure S

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Membership in `ContactDistribution S x` means `η u = 0`. -/
theorem mem_contactDistribution_iff (S : AlmostContactMetricStructure I M) (x : M)
    (u : TangentSpace I x) :
    u ∈ ContactDistribution S x ↔ S.η x u = 0 :=
  ContactGeometry.mem_contactDistribution_iff S x u

/-- Orthogonal characterization of the contact distribution: `u ∈ D_x ↔ ⟪u, ξ_x⟫ = 0`. -/
theorem mem_contactDistribution_iff_inner_ξ (S : AlmostContactMetricStructure I M) (x : M)
    (u : TangentSpace I x) :
    u ∈ ContactDistribution S x ↔ inner ℝ u (S.ξ x) = 0 :=
  ContactGeometry.mem_contactDistribution_iff_inner_ξ S x u

/-- In dimension `2n + 1`, the contact distribution `D_x` has dimension `2n`. -/
theorem finrank_contactDistribution [FiniteDimensional ℝ E]
    (S : AlmostContactMetricStructure I M) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    Module.finrank ℝ (ContactDistribution S x) = 2 * n :=
  ContactGeometry.finrank_contactDistribution S hdim x

variable [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Theorem 2.1 (Boyer–Galicki curvature characterization)**: a contact metric manifold is
Sasakian if and only if `ξ` is Killing and `R(u, ξ) v = η(v) u - ⟪u, v⟫ ξ`. -/
theorem isSasakian_iff_isKillingField_and_curvatureTensor_ξ
    {S : AlmostContactMetricStructure I M} (hc : S.IsContactMetric) :
    S.IsSasakian ↔ IsKillingField I S.ξ ∧
      ∀ (x : M) (u v : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) v =
          S.η x v • u - inner ℝ u v • S.ξ x :=
  ContactGeometry.isSasakian_iff_isKillingField_and_curvatureTensor_ξ hc

/-- A K-contact manifold is Sasakian if and only if
`R(u, ξ) v = η(v) u - ⟪u, v⟫ ξ` for all tangent vectors `u, v`. -/
theorem isSasakian_iff_curvatureTensor_ξ_of_isKContact
    {S : AlmostContactMetricStructure I M} (hK : S.IsKContact) :
    S.IsSasakian ↔
      ∀ (x : M) (u v : TangentSpace I x),
        (leviCivitaConnection I M).curvatureTensor x u (S.ξ x) v =
          S.η x v • u - inner ℝ u v • S.ξ x :=
  ContactGeometry.isSasakian_iff_curvatureTensor_ξ_of_isKContact hK

/-- On a `(2n + 1)`-dimensional contact metric manifold with `1 ≤ n`, bracket non-integrability
of `D = ker η` forces any smooth function with `dg|_{D} = 0` to have vanishing differential `dg = 0`
everywhere. -/
theorem mfderiv_eq_zero_of_mvfderiv_eq_zero_on_contactDistribution
    {S : AlmostContactMetricStructure I M} {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hc : S.IsContactMetric) {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hD : ∀ (x : M) (u : TangentSpace I x), u ∈ ContactDistribution S x →
      mvfderiv I g x u = 0)
    (x : M) : mfderiv I 𝓘(ℝ) g x = 0 :=
  ContactGeometry.mfderiv_eq_zero_of_mvfderiv_eq_zero_on_contactDistribution hn hdim hc hg hD x

/-- On a preconnected `(2n + 1)`-dimensional contact metric manifold with `1 ≤ n`, bracket
non-integrability of `D = ker η` forces any smooth function with `dg|_{D} = 0` to be constant. -/
theorem eq_const_of_mvfderiv_eq_zero_on_contactDistribution
    [PreconnectedSpace M] {S : AlmostContactMetricStructure I M} {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (hc : S.IsContactMetric) {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hD : ∀ (x : M) (u : TangentSpace I x), u ∈ ContactDistribution S x →
      mvfderiv I g x u = 0)
    (x y : M) : g x = g y :=
  ContactGeometry.eq_const_of_mvfderiv_eq_zero_on_contactDistribution hn hdim hc hg hD x y

/-- On a Sasakian manifold admitting an almost conformal gradient Ricci soliton `(f, λ, p)`, the
conformal pressure field `p` is automatically smooth since
`p / 2 = λ - 1 / dim M - (dim M - 1) - Hess f(ξ, ξ)`. -/
theorem IsAlmostConformalGradientRicciSoliton.contMDiff_pressure_of_sasakian
    {S : AlmostContactMetricStructure I M} (hS : S.IsSasakian) {f lam p : M → ℝ}
    (hsol : IsAlmostConformalGradientRicciSoliton I f lam p) :
    ContMDiff I 𝓘(ℝ) ∞ p := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let hfun : M → ℝ := fun x ↦
    inner ℝ (leviCivitaConnection I M (mgradient I f) x (S.ξ x)) (S.ξ x)
  have hgrad : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient (by simpa using hsol.contMDiff)
  have hcov_grad : CMDiff ∞ (T% (fun x ↦ leviCivitaConnection I M (mgradient I f) x (S.ξ x))) :=
    (leviCivitaConnection I M).contMDiff_apply S.contMDiff_ξ hgrad
  have hhess : ContMDiff I 𝓘(ℝ) ∞ hfun :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun y : M ↦ TangentSpace I y)
      hcov_grad S.contMDiff_ξ
  have hp_eq : p = fun x ↦ 2 * (lam x - hfun x - ((Module.finrank ℝ E : ℝ) - 1) -
      1 / (Module.finrank ℝ E : ℝ)) := by
    funext x
    have h1 := hsol.soliton_eq x (S.ξ x) (S.ξ x)
    rw [hessian_def, hS.ricciTensor_ξ x (S.ξ x), S.η_ξ, mul_one, S.inner_ξ_ξ, mul_one] at h1
    change hfun x + ((Module.finrank ℝ E : ℝ) - 1) =
      lam x - (p x / 2 + 1 / (Module.finrank ℝ E : ℝ)) at h1
    linarith
  rw [hp_eq]
  exact contMDiff_const.mul
    (((hsol.contMDiff_lam.sub hhess).sub contMDiff_const).sub contMDiff_const)

/-- On a `(2n + 1)`-dimensional Sasakian manifold, the Ricci tensor satisfies
`Ric(ξ, u) = 2n ⟪ξ, u⟫` (Equation 2.6). -/
theorem ricciTensor_ξ_eq_two_mul_finrank_inner
    {S : AlmostContactMetricStructure I M} {n : ℕ} (hS : S.IsSasakian)
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x (S.ξ x) u =
      (2 * n : ℝ) * inner ℝ (S.ξ x) u :=
  ContactGeometry.ricciTensor_ξ_eq_two_mul_finrank_inner hS hdim x u

end SasakianPreliminaries

end Papers.arxiv_2104_04801

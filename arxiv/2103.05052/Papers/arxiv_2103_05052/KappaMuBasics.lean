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

public import Papers.arxiv_2103_05052.ContactBasics

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Structure Operator, Eigenbundles, and Covariant Derivatives on `(κ, μ)`-Contact Manifolds

Develops the basic algebraic, spectral, and covariant-derivative identities on a
`(κ, μ)`-contact pseudo-metric manifold `(M, φ, ξ, η, g)` with causal sign `ε = g(ξ, ξ) ∈ {±1}`
under standard Lean axioms:

- Universal `(κ, μ)` identities: `h² = (εκ - 1) φ²`, `(∇_ξ h) X = -εμ φ(h X)`,
  `Ric(u, ξ) = 2nεκ η(u)`, `Q ξ = 2nκ ξ`, and the curvature formula `R(u, ξ) v`.
- Smooth eigenbundle projections `P_±` onto `𝒟_± = ker(h ∓ λ I) ∩ ker η` (`λ = √(1 - εκ)`)
  and existence of an adapted pseudo-orthonormal `h`-eigenbasis `(e_i, φ e_i, ξ)` when `εκ < 1`.
- Exact covariant derivative `(∇_X φ) Y`, total geodesicity and involutivity of `𝒟_±`,
  mixed-eigenbundle curvature vanishing, and the exact covariant derivative `(∇_X h) Y`.

## Main declarations

- `AlmostContactPseudoMetricStructure.projPlus`, `projMinus`: smooth eigenbundle projections.
- `AlmostContactPseudoMetricStructure.IsKappaMuContactPseudoMetric`: `hOp_sq`, `covDerivHOp_ξ`,
  `ricciTensor_ξ_eq`, `ricciTensor_ξ`, `ricciOp_ξ_eq`, `ricciOp_ξ`, `curvatureTensor_ξ_left`,
  `exists_pseudoOrthonormalPhiEigenBasis`, `covDerivPhi_eq`, `covDeriv_mem_DPlus`,
  `covDeriv_mem_DMinus`, `mlieBracket_mem_DPlus`, `mlieBracket_mem_DMinus`,
  `curvatureTensor_DPlus_DMinus_eq_zero`, `curvatureTensor_DMinus_DPlus_eq_zero`, `covDerivHOp_eq`.

## Source correspondence

- Eftekhar Asgharzadeh and Morteza Faghfouri, *$\eta$-Ricci solitons on contact pseudo-metric
  manifolds*, `arXiv:2103.05052v1`, Section 4: equations (44)–(46) (`main.tex:397–399`) and the
  `εκ < 1` structure identities underlying equations (47)–(48) (`main.tex:403–408`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_05052

open Bundle CovariantDerivative FiberBundle TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace AlmostContactPseudoMetricStructure

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

omit [FiniteDimensional ℝ E] in
private theorem mdOf {W : Π y : M, TangentSpace I y} (hW : CMDiff ∞ (T% W)) (x : M) :
    MDiffAt (T% W) x := hW.contMDiffAt.mdifferentiableAt (by simp)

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

private theorem cov_add (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {Y Z : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ Y y + Z y) x u =
      g.leviCivitaConnection Y x u + g.leviCivitaConnection Z x u :=
  congrArg (fun L ↦ L u)
    ((g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)).add hY hZ (Set.mem_univ x))

private theorem cov_smul_fun (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {f : M → ℝ} {Y : Π y : M, TangentSpace I y} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ f y • Y y) x u =
      mvfderiv I f x u • Y x + f x • g.leviCivitaConnection Y x u := by
  change g.leviCivitaConnection (f • Y) x u = _
  rw [(g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)).leibniz hY hf
    (Set.mem_univ x)]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]; rw [add_comm]

private theorem covDerivTensor_add_right (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : ∀ y : M, TangentSpace I y →ₗ[ℝ] TangentSpace I y)
    {Y₁ Y₂ : Π y : M, TangentSpace I y} {x : M}
    (hY₁ : MDiffAt (T% Y₁) x) (hY₂ : MDiffAt (T% Y₂) x)
    (hTY₁ : MDiffAt (T% fun y ↦ T y (Y₁ y)) x) (hTY₂ : MDiffAt (T% fun y ↦ T y (Y₂ y)) x)
    (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ T y (Y₁ y + Y₂ y)) x u -
      T x (g.leviCivitaConnection (fun y ↦ Y₁ y + Y₂ y) x u) =
    (g.leviCivitaConnection (fun y ↦ T y (Y₁ y)) x u - T x (g.leviCivitaConnection Y₁ x u)) +
      (g.leviCivitaConnection (fun y ↦ T y (Y₂ y)) x u - T x (g.leviCivitaConnection Y₂ x u)) := by
  rw [show (fun y ↦ T y (Y₁ y + Y₂ y)) = fun y ↦ T y (Y₁ y) + T y (Y₂ y) from
    funext fun y ↦ map_add _ _ _, cov_add g hTY₁ hTY₂, cov_add g hY₁ hY₂, map_add]; abel

private theorem covDerivTensor_smul_right (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (T : ∀ y : M, TangentSpace I y →ₗ[ℝ] TangentSpace I y)
    {f : M → ℝ} {Y : Π y : M, TangentSpace I y} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hY : MDiffAt (T% Y) x)
    (hTY : MDiffAt (T% fun y ↦ T y (Y y)) x) (u : TangentSpace I x) :
    g.leviCivitaConnection (fun y ↦ T y (f y • Y y)) x u -
      T x (g.leviCivitaConnection (fun y ↦ f y • Y y) x u) =
    f x • (g.leviCivitaConnection (fun y ↦ T y (Y y)) x u -
      T x (g.leviCivitaConnection Y x u)) := by
  rw [show (fun y ↦ T y (f y • Y y)) = fun y ↦ f y • T y (Y y) from
    funext fun y ↦ map_smul _ _ _, cov_smul_fun g hf hTY, cov_smul_fun g hf hY, map_add,
    map_smul, map_smul]; module

end Helpers

/-! ### 1. Smooth Eigenbundle Projections -/

section EigenProjections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- The smooth `(1, 1)`-tensor projection `P_+ = (1 / 2) (-φ² + λ⁻¹ h)` onto the `+λ`-eigenspace
`𝒟_+` of `h`, where `λ = √(1 - εκ)`. -/
@[expose] def projPlus (S : AlmostContactPseudoMetricStructure g) (κ : ℝ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (1 / 2 : ℝ) • (-((S.φ x).comp (S.φ x)) + (Real.sqrt (1 - S.eps * κ))⁻¹ • S.hOp x)

/-- The smooth `(1, 1)`-tensor projection `P_- = (1 / 2) (-φ² - λ⁻¹ h)` onto the `-λ`-eigenspace
`𝒟_-` of `h`, where `λ = √(1 - εκ)`. -/
@[expose] def projMinus (S : AlmostContactPseudoMetricStructure g) (κ : ℝ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (1 / 2 : ℝ) • (-((S.φ x).comp (S.φ x)) - (Real.sqrt (1 - S.eps * κ))⁻¹ • S.hOp x)

/-- Evaluation formula for `projPlus`. -/
theorem projPlus_apply (S : AlmostContactPseudoMetricStructure g) (κ : ℝ) (x : M)
    (u : TangentSpace I x) :
    S.projPlus κ x u =
      (1 / 2 : ℝ) • (-S.φ x (S.φ x u) + (Real.sqrt (1 - S.eps * κ))⁻¹ • S.hOp x u) := rfl

/-- Evaluation formula for `projMinus`. -/
theorem projMinus_apply (S : AlmostContactPseudoMetricStructure g) (κ : ℝ) (x : M)
    (u : TangentSpace I x) :
    S.projMinus κ x u =
      (1 / 2 : ℝ) • (-S.φ x (S.φ x u) - (Real.sqrt (1 - S.eps * κ))⁻¹ • S.hOp x u) := rfl

/-- Smoothness of `x ↦ P_+ (X x)` for any smooth vector field `X`. -/
theorem contMDiff_projPlus_apply (S : AlmostContactPseudoMetricStructure g) (κ : ℝ)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.projPlus κ x (X x)) := by
  have h1 := (S.contMDiff_φ_apply (S.contMDiff_φ_apply hX)).neg_section
  have h2 := (contMDiff_const (c := (Real.sqrt (1 - S.eps * κ))⁻¹)).smul_section
    (S.contMDiff_hOp_apply hX)
  exact ((contMDiff_const (c := (1 / 2 : ℝ))).smul_section (h1.add_section h2)).congr fun x ↦
    TotalSpace.ext rfl (heq_of_eq (S.projPlus_apply κ x (X x)).symm)

/-- Smoothness of `x ↦ P_- (X x)` for any smooth vector field `X`. -/
theorem contMDiff_projMinus_apply (S : AlmostContactPseudoMetricStructure g) (κ : ℝ)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.projMinus κ x (X x)) := by
  have h1 := (S.contMDiff_φ_apply (S.contMDiff_φ_apply hX)).neg_section
  have h2 := (contMDiff_const (c := (Real.sqrt (1 - S.eps * κ))⁻¹)).smul_section
    (S.contMDiff_hOp_apply hX)
  exact ((contMDiff_const (c := (1 / 2 : ℝ))).smul_section (h1.sub_section h2)).congr fun x ↦
    TotalSpace.ext rfl (heq_of_eq (S.projMinus_apply κ x (X x)).symm)

/-- Tangent-space decomposition `u = P_+ u + P_- u + η(u) • ξ`. -/
theorem eq_projPlus_add_projMinus_add_η_smul_ξ (S : AlmostContactPseudoMetricStructure g)
    (κ : ℝ) (x : M) (u : TangentSpace I x) :
    u = S.projPlus κ x u + S.projMinus κ x u + S.η x u • S.ξ x := by
  rw [S.projPlus_apply, S.projMinus_apply, S.φ_apply_φ]; module

/-- On a contact pseudo-metric manifold, `η (P_+ u) = 0`. -/
@[simp, grind =]
theorem η_projPlus (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    (κ : ℝ) (x : M) (u : TangentSpace I x) : S.η x (S.projPlus κ x u) = 0 := by
  rw [S.projPlus_apply, map_smul, map_add, map_neg, map_smul, S.η_φ, S.η_hOp hc]; simp

/-- On a contact pseudo-metric manifold, `η (P_- u) = 0`. -/
@[simp, grind =]
theorem η_projMinus (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    (κ : ℝ) (x : M) (u : TangentSpace I x) : S.η x (S.projMinus κ x u) = 0 := by
  rw [S.projMinus_apply, map_smul, map_sub, map_neg, map_smul, S.η_φ, S.η_hOp hc]; simp

/-- On a contact pseudo-metric manifold, `φ (P_+ u) = P_- (φ u)`. -/
theorem φ_projPlus (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    (κ : ℝ) (x : M) (u : TangentSpace I x) :
    S.φ x (S.projPlus κ x u) = S.projMinus κ x (S.φ x u) := by
  rw [S.projPlus_apply, S.projMinus_apply, map_smul, map_add, map_neg, map_smul,
    S.hOp_φ_eq_neg_φ_hOp hc]; module

/-- On a contact pseudo-metric manifold, `φ (P_- u) = P_+ (φ u)`. -/
theorem φ_projMinus (S : AlmostContactPseudoMetricStructure g) (hc : S.IsContactPseudoMetric)
    (κ : ℝ) (x : M) (u : TangentSpace I x) :
    S.φ x (S.projMinus κ x u) = S.projPlus κ x (S.φ x u) := by
  rw [S.projMinus_apply, S.projPlus_apply, map_smul, map_sub, map_neg, map_smul,
    S.hOp_φ_eq_neg_φ_hOp hc]; module

/-- Opposite `h`-eigenspaces are `g`-orthogonal for any nonzero eigenvalue `lam`. -/
theorem metric_eq_zero_of_hOp_eigen (S : AlmostContactPseudoMetricStructure g)
    (hc : S.IsContactPseudoMetric) {lam : ℝ} (hlam : lam ≠ 0) {x : M}
    {u v : TangentSpace I x} (hu : S.hOp x u = lam • u) (hv : S.hOp x v = (-lam) • v) :
    g x u v = 0 := by
  have hcomm := S.metric_hOp_comm hc x u v
  rw [hu, hv, map_smul, smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hcomm
  exact (mul_eq_zero.mp (by linarith : (2 * lam) * g x u v = 0)).resolve_left
    (mul_ne_zero two_ne_zero hlam)

end EigenProjections

/-! ### 2. Basic `(κ, μ)` Curvature, Structure-Operator, and Ricci Identities -/

namespace IsKappaMuContactPseudoMetric

section BasicIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {S : AlmostContactPseudoMetricStructure g} {κ μ : ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem smoothξ : CMDiff ∞ (T% S.ξ) := S.contMDiff_ξ

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem smoothφ {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun y ↦ S.φ y (X y)) := S.contMDiff_φ_apply hX

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem smoothKer {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun y ↦ X y - S.η y (X y) • S.ξ y) :=
  hX.sub_section ((S.contMDiff_η_apply hX).smul_section (smoothξ (S := S)))

private theorem curvature_ξ_ξ_pair (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    (S.φ x (S.covDerivHOp S.ξ X x) - S.φ x (S.φ x (X x)) - S.hOp x (S.hOp x (X x)) =
      (-(S.eps * κ)) • S.φ x (S.φ x (X x)) + (S.eps * μ) • S.hOp x (X x)) ∧
    (S.φ x (S.covDerivHOp S.ξ X x) + S.φ x (S.φ x (X x)) + S.hOp x (S.hOp x (X x)) =
      (S.eps * κ) • S.φ x (S.φ x (X x)) + (S.eps * μ) • S.hOp x (X x)) := by
  have hcurv : ∀ u : TangentSpace I x,
      g.leviCivitaConnection.curvatureTensor x u (S.ξ x) (S.ξ x) =
        (-(S.eps * κ)) • S.φ x (S.φ x u) + (S.eps * μ) • S.hOp x u := fun u ↦ by
    rw [hkm.2 x u (S.ξ x), S.η_ξ, S.hOp_ξ, one_smul, smul_zero, sub_zero, S.φ_apply_φ]; module
  have h1 := hcurv (X x); rw [S.curvatureTensor_ξ_ξ_eq hkm.1 hX x] at h1
  have hφdh : S.φ x (S.φ x (S.covDerivHOp S.ξ (fun y ↦ S.φ y (X y)) x)) =
      S.φ x (S.covDerivHOp S.ξ X x) := by
    have hhX := S.contMDiff_hOp_apply hX
    have hcov_φ : ∀ {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) →
        g.leviCivitaConnection (fun y ↦ S.φ y (W y)) x (S.ξ x) =
          S.φ x (g.leviCivitaConnection W x (S.ξ x)) := fun hW ↦
      sub_eq_zero.mp (S.covDerivPhi_ξ hkm.1 hW x)
    have hstep : S.covDerivHOp S.ξ (fun y ↦ S.φ y (X y)) x = -S.φ x (S.covDerivHOp S.ξ X x) := by
      rw [covDerivHOp_def, show (fun y ↦ S.hOp y (S.φ y (X y))) =
          fun y ↦ (-1 : ℝ) • S.φ y (S.hOp y (X y)) from
          funext fun y ↦ by rw [S.hOp_φ_eq_neg_φ_hOp hkm.1]; simp,
        cov_const_smul g (-1) (S.mdifferentiableAt_φ_apply hhX x) (S.ξ x),
        hcov_φ hhX, hcov_φ hX, S.hOp_φ_eq_neg_φ_hOp hkm.1, covDerivHOp_def, map_sub]; module
    rw [hstep, map_neg, map_neg, S.φ_apply_φ, S.η_φ, zero_smul, add_zero, neg_neg]
  have hφ4 : S.φ x (S.φ x (S.φ x (S.φ x (X x)))) = -S.φ x (S.φ x (X x)) := by
    rw [S.φ_apply_φ, S.η_φ, zero_smul, add_zero]
  have hφh : S.φ x (S.hOp x (S.hOp x (S.φ x (X x)))) = -S.hOp x (S.hOp x (X x)) := by
    rw [S.hOp_φ_eq_neg_φ_hOp hkm.1, map_neg, S.hOp_φ_eq_neg_φ_hOp hkm.1, map_neg, map_neg,
      neg_neg, S.φ_apply_φ, S.η_hOp hkm.1, zero_smul, add_zero]
  have hφh1 : S.φ x (S.hOp x (S.φ x (X x))) = S.hOp x (X x) := by
    rw [S.hOp_φ_eq_neg_φ_hOp hkm.1, map_neg, S.φ_apply_φ, S.η_hOp hkm.1, zero_smul, add_zero,
      neg_neg]
  have h2 := congrArg (S.φ x) (hcurv (S.φ x (X x)))
  rw [S.curvatureTensor_ξ_ξ_eq hkm.1 (smoothφ (S := S) hX) x] at h2
  simp only [map_sub, map_add, map_smul, hφdh, hφ4, hφh, hφh1] at h2
  refine ⟨h1, ?_⟩
  rw [show S.φ x (S.covDerivHOp S.ξ X x) + S.φ x (S.φ x (X x)) + S.hOp x (S.hOp x (X x)) =
      -(S.eps * κ) • -(S.φ x (S.φ x (X x))) + (S.eps * μ) • S.hOp x (X x) by
    rwa [sub_neg_eq_add, sub_neg_eq_add] at h2]; module

/-- On a `(κ, μ)`-contact pseudo-metric manifold, `h² u = (εκ - 1) φ² u`. -/
theorem hOp_sq (hkm : S.IsKappaMuContactPseudoMetric κ μ) (x : M) (u : TangentSpace I x) :
    S.hOp x (S.hOp x u) = (S.eps * κ - 1) • S.φ x (S.φ x u) := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨h1, h2⟩ := hkm.curvature_ξ_ξ_pair hX x
  have hsum : S.φ x (S.φ x (X x)) + S.hOp x (S.hOp x (X x)) =
      (S.eps * κ) • S.φ x (S.φ x (X x)) := by
    calc _ = (2 : ℝ)⁻¹ • ((S.φ x (S.covDerivHOp S.ξ X x) + S.φ x (S.φ x (X x)) +
          S.hOp x (S.hOp x (X x))) - (S.φ x (S.covDerivHOp S.ξ X x) - S.φ x (S.φ x (X x)) -
          S.hOp x (S.hOp x (X x)))) := by module
      _ = _ := congrArg (fun w ↦ (2 : ℝ)⁻¹ • w) (congrArg₂ (· - ·) h2 h1)
      _ = _ := by module
  calc S.hOp x (S.hOp x (X x)) = (S.φ x (S.φ x (X x)) + S.hOp x (S.hOp x (X x))) -
        S.φ x (S.φ x (X x)) := by abel
    _ = (S.eps * κ) • S.φ x (S.φ x (X x)) - S.φ x (S.φ x (X x)) := by rw [hsum]
    _ = _ := by module

/-- On a `(κ, μ)`-contact pseudo-metric manifold, `(∇_ξ h) X = -εμ φ(h X)`. -/
theorem covDerivHOp_ξ (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.covDerivHOp S.ξ X x = -(S.eps * μ) • S.φ x (S.hOp x (X x)) := by
  obtain ⟨h1, h2⟩ := hkm.curvature_ξ_ξ_pair hX x
  have hφdh : S.φ x (S.covDerivHOp S.ξ X x) = (S.eps * μ) • S.hOp x (X x) := by
    calc _ = (2 : ℝ)⁻¹ • ((S.φ x (S.covDerivHOp S.ξ X x) - S.φ x (S.φ x (X x)) -
          S.hOp x (S.hOp x (X x))) + (S.φ x (S.covDerivHOp S.ξ X x) + S.φ x (S.φ x (X x)) +
          S.hOp x (S.hOp x (X x)))) := by module
      _ = _ := congrArg (fun w ↦ (2 : ℝ)⁻¹ • w) (congrArg₂ (· + ·) h1 h2)
      _ = _ := by module
  have hη_dh : S.η x (S.covDerivHOp S.ξ X x) = 0 := by
    have hDη := S.covDerivEta_eq_apply_covDeriv_ξ S.ξ (S.contMDiff_hOp_apply hX) x
    rw [covDerivEta_def, show (fun y ↦ S.η y (S.hOp y (X y))) = fun _ ↦ (0 : ℝ) from
        funext fun y ↦ S.η_hOp hkm.1 y (X y),
      mvfderiv_const, zero_apply, S.covDeriv_ξ_ξ hkm.1 x, map_zero, zero_apply, mul_zero] at hDη
    rw [covDerivHOp_def, map_sub, S.η_hOp hkm.1]; linarith
  have happly := congrArg (S.φ x) hφdh
  rw [S.φ_apply_φ, hη_dh, zero_smul, add_zero, map_smul] at happly
  rw [← neg_neg (S.covDerivHOp S.ξ X x), happly]; module

/-- Arbitrary-dimension Ricci curvature along `ξ` on a `(κ, μ)`-contact pseudo-metric manifold:
`Ric(u, ξ) = (dim M - 1) ε κ η(u)`. -/
theorem ricciTensor_ξ_eq (hkm : S.IsKappaMuContactPseudoMetric κ μ) (x : M)
    (u : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u (S.ξ x) =
      ((Module.finrank ℝ E : ℝ) - 1) * S.eps * κ * S.η x u := by
  have hmap : (((g.leviCivitaConnection.curvatureTensor x).flip u).flip (S.ξ x)) =
      (S.eps * κ * S.η x u) • LinearMap.id - (S.eps * κ) • (S.η x).smulRight u +
        (S.eps * μ * S.η x u) • S.hOp x - (S.eps * μ) • (S.η x).smulRight (S.hOp x u) := by
    ext w; change g.leviCivitaConnection.curvatureTensor x w u (S.ξ x) = _
    rw [hkm.2 x w u]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply]; module
  rw [g.leviCivitaConnection.ricciTensor_apply, hmap, map_sub, map_add, map_sub, map_smul, map_smul,
    map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight, LinearMap.trace_smulRight,
    S.trace_hOp hkm.1 x, S.η_hOp hkm.1 x u]
  change (S.eps * κ * S.η x u) * (Module.finrank ℝ E : ℝ) - (S.eps * κ) * S.η x u +
    (S.eps * μ * S.η x u) * 0 - (S.eps * μ) * 0 = _
  ring

/-- Ricci curvature along `ξ` in dimension `2n + 1`: `Ric(u, ξ) = 2n ε κ η(u)`. -/
theorem ricciTensor_ξ (hkm : S.IsKappaMuContactPseudoMetric κ μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection.ricciTensor x u (S.ξ x) = 2 * (n : ℝ) * S.eps * κ * S.η x u := by
  rw [hkm.ricciTensor_ξ_eq x u, hdim]; push_cast; ring

/-- Arbitrary-dimension Ricci operator on `ξ`: `Q ξ = ((dim M - 1) κ) • ξ`. -/
theorem ricciOp_ξ_eq (hkm : S.IsKappaMuContactPseudoMetric κ μ) (x : M) :
    g.ricciOp g.leviCivitaConnection x (S.ξ x) = (((Module.finrank ℝ E : ℝ) - 1) * κ) • S.ξ x := by
  refine eq_of_apply_eq g fun v ↦ ?_
  rw [g.apply_ricciOp_apply, g.isLeviCivitaConnection_leviCivitaConnection.ricciTensor_comm,
    hkm.ricciTensor_ξ_eq x v, map_smul, smul_apply, smul_eq_mul, S.metric_ξ_left]; ring

/-- Ricci operator on `ξ` in dimension `2n + 1`: `Q ξ = (2n κ) • ξ`. -/
theorem ricciOp_ξ (hkm : S.IsKappaMuContactPseudoMetric κ μ) {n : ℕ}
    (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    g.ricciOp g.leviCivitaConnection x (S.ξ x) = (2 * (n : ℝ) * κ) • S.ξ x := by
  rw [hkm.ricciOp_ξ_eq x, hdim]; push_cast; ring_nf

/-- Curvature formula `R(u, ξ) v` on a `(κ, μ)`-contact pseudo-metric manifold. -/
theorem curvatureTensor_ξ_left (hkm : S.IsKappaMuContactPseudoMetric κ μ) (x : M)
    (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u (S.ξ x) v =
      (S.eps * κ * S.η x v) • u - (κ * g x u v) • S.ξ x +
        (S.eps * μ * S.η x v) • S.hOp x u - (μ * g x (S.hOp x u) v) • S.ξ x := by
  have hlc := g.isLeviCivitaConnection_leviCivitaConnection
  refine eq_of_apply_eq g fun w ↦ ?_
  rw [hlc.apply_curvatureTensor_swap_pairs, hlc.apply_curvatureTensor_eq_neg,
    g.apply_comm x u, hkm.2 x v w]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
    S.metric_ξ_left]
  rw [S.metric_hOp_comm hkm.1 x v u, S.metric_hOp_comm hkm.1 x w u,
    g.apply_comm x v u, g.apply_comm x w u, g.apply_comm x w (S.hOp x u),
    g.apply_comm x v (S.hOp x u), S.η_eq_eps_mul_metric_ξ x w]; ring

/-! ### 3. Eigenbundle Properties and Adapted `h`-Eigenbasis (`εκ < 1`) -/

private theorem hOp_proj_aux (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {s : ℝ} (hs : s ^ 2 = 1) (x : M) (u : TangentSpace I x) :
    S.hOp x ((1 / 2 : ℝ) • (-S.φ x (S.φ x u) +
      (s * (Real.sqrt (1 - S.eps * κ))⁻¹) • S.hOp x u)) =
    (s * Real.sqrt (1 - S.eps * κ)) •
      ((1 / 2 : ℝ) • (-S.φ x (S.φ x u) + (s * (Real.sqrt (1 - S.eps * κ))⁻¹) • S.hOp x u)) := by
  have hpos : 0 < 1 - S.eps * κ := by linarith
  have hlam : Real.sqrt (1 - S.eps * κ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq := Real.mul_self_sqrt (le_of_lt hpos)
  have hc1 : (1 / 2 : ℝ) * (s * (Real.sqrt (1 - S.eps * κ))⁻¹) * (S.eps * κ - 1) =
      -(s * Real.sqrt (1 - S.eps * κ) * (1 / 2)) := by
    rw [show S.eps * κ - 1 = -(Real.sqrt (1 - S.eps * κ) * Real.sqrt (1 - S.eps * κ)) by linarith]
    field_simp
  have hc2 : s * Real.sqrt (1 - S.eps * κ) * (1 / 2) * (s * (Real.sqrt (1 - S.eps * κ))⁻¹) =
      1 / 2 := by field_simp; linear_combination hs
  rw [map_smul, map_add, map_neg, map_smul, hkm.hOp_sq x u, S.hOp_φ_eq_neg_φ_hOp hkm.1,
    S.hOp_φ_eq_neg_φ_hOp hkm.1, map_neg, neg_neg, S.φ_apply_φ, S.η_hOp hkm.1, zero_smul,
    add_zero, neg_neg, smul_add, smul_smul, smul_smul, smul_smul, smul_add, smul_smul, hc1, hc2]
  module

/-- On a `(κ, μ)`-contact manifold with `εκ < 1`, `h (P_+ u) = √(1 - εκ) • P_+ u`. -/
theorem hOp_projPlus (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1) (x : M)
    (u : TangentSpace I x) :
    S.hOp x (S.projPlus κ x u) = Real.sqrt (1 - S.eps * κ) • S.projPlus κ x u := by
  simpa [S.projPlus_apply] using hkm.hOp_proj_aux hκ (by norm_num : (1 : ℝ) ^ 2 = 1) x u

/-- On a `(κ, μ)`-contact manifold with `εκ < 1`, `h (P_- u) = -√(1 - εκ) • P_- u`. -/
theorem hOp_projMinus (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1) (x : M)
    (u : TangentSpace I x) :
    S.hOp x (S.projMinus κ x u) = (-Real.sqrt (1 - S.eps * κ)) • S.projMinus κ x u := by
  simpa [S.projMinus_apply, sub_eq_add_neg, neg_smul] using
    hkm.hOp_proj_aux hκ (by norm_num : (-1 : ℝ) ^ 2 = 1) x u

/-- A vector `u ∈ 𝒟_+` is fixed by `P_+`. -/
theorem projPlus_eq_self (hκ : S.eps * κ < 1) {x : M} {u : TangentSpace I x}
    (hη : S.η x u = 0) (hh : S.hOp x u = Real.sqrt (1 - S.eps * κ) • u) :
    S.projPlus κ x u = u := by
  rw [S.projPlus_apply, S.φ_apply_φ, hη, zero_smul, add_zero, neg_neg, hh, smul_smul,
    inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by linarith))), one_smul]; module

/-- A vector `u ∈ 𝒟_-` is fixed by `P_-`. -/
theorem projMinus_eq_self (hκ : S.eps * κ < 1) {x : M} {u : TangentSpace I x}
    (hη : S.η x u = 0) (hh : S.hOp x u = (-Real.sqrt (1 - S.eps * κ)) • u) :
    S.projMinus κ x u = u := by
  rw [S.projMinus_apply, S.φ_apply_φ, hη, zero_smul, add_zero, neg_neg, hh, smul_smul,
    mul_neg, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by linarith))), neg_one_smul]; module

/-- **Adapted pseudo-orthonormal `h`-eigenbasis**: at any point `x` of a `(2n + 1)`-dimensional
`(κ, μ)`-contact pseudo-metric manifold with `εκ < 1`, there exist a pseudo-orthonormal basis
`e : Fin n → T_x M` of `𝒟_+` with signs `σ : Fin n → {±1}` and a full adapted pseudo-orthonormal
basis `b : Fin (2n + 1) → T_x M` (`b_{2k} = e_k`, `b_{2k+1} = φ e_k`, `b_{2n} = ξ`) with signs
`σb_{2k} = σb_{2k+1} = σ_k` and `σb_{2n} = ε`. -/
theorem exists_pseudoOrthonormalPhiEigenBasis (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    (hκ : S.eps * κ < 1) {n : ℕ} (hdim : Module.finrank ℝ E = 2 * n + 1) (x : M) :
    ∃ (e : Fin n → TangentSpace I x) (σ : Fin n → ℝ)
      (b : Module.Basis (Fin (2 * n + 1)) ℝ (TangentSpace I x))
      (σb : Fin (2 * n + 1) → ℝ),
      (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (∀ i, S.η x (e i) = 0) ∧
      (∀ i, S.hOp x (e i) = Real.sqrt (1 - S.eps * κ) • e i) ∧
      (∀ i j, g x (e i) (e j) = if i = j then σ i else 0) ∧
      (∀ i, σb i ^ 2 = 1) ∧
      (∀ i j, g x (b i) (b j) = if i = j then σb i else 0) ∧
      b (Fin.last (2 * n)) = S.ξ x ∧
      σb (Fin.last (2 * n)) = S.eps ∧
      ∀ k : Fin n,
        b ⟨2 * k.1, by omega⟩ = e k ∧
        b ⟨2 * k.1 + 1, by omega⟩ = S.φ x (e k) ∧
        σb ⟨2 * k.1, by omega⟩ = σ k ∧
        σb ⟨2 * k.1 + 1, by omega⟩ = σ k := by
  let lam : ℝ := Real.sqrt (1 - S.eps * κ)
  have hlam : lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  let Dp := LinearMap.range (S.projPlus κ x); let Dm := LinearMap.range (S.projMinus κ x)
  have hDp_mem : ∀ u ∈ Dp, S.η x u = 0 ∧ S.hOp x u = lam • u := by
    rintro _ ⟨w, rfl⟩; exact ⟨S.η_projPlus hkm.1 κ x w, hkm.hOp_projPlus hκ x w⟩
  have hDm_mem : ∀ u ∈ Dm, S.η x u = 0 ∧ S.hOp x u = (-lam) • u := by
    rintro _ ⟨w, rfl⟩; exact ⟨S.η_projMinus hkm.1 κ x w, hkm.hOp_projMinus hκ x w⟩
  have hDp_orth : ∀ u ∈ Dp, ∀ v ∈ Dm, g x u v = 0 := fun u hu v hv ↦
    S.metric_eq_zero_of_hOp_eigen hkm.1 hlam (hDp_mem u hu).2 (hDm_mem v hv).2
  have hDp_left : ((g x).toBilinForm.restrict Dp).SeparatingLeft := fun ⟨u, hu⟩ horth ↦
    Subtype.ext ((g.nondegenerate x).1 u fun w ↦ by
      change g x u w = 0
      rw [S.eq_projPlus_add_projMinus_add_η_smul_ξ κ x w, map_add, map_add, map_smul, smul_eq_mul,
        S.metric_ξ_right, (hDp_mem u hu).1, mul_zero, mul_zero, add_zero,
        hDp_orth u hu _ ⟨w, rfl⟩, add_zero]
      exact horth ⟨S.projPlus κ x w, w, rfl⟩)
  have hDp_nd : ((g x).toBilinForm.restrict Dp).Nondegenerate :=
    ⟨hDp_left, fun v hv ↦ hDp_left v fun u ↦ by rw [((g.symm x).restrict Dp).eq]; exact hv u⟩
  let φEquiv : Dp ≃ₗ[ℝ] Dm :=
    { toFun := fun u ↦ ⟨S.φ x u.1, u.2.elim fun w hw ↦
        ⟨S.φ x w, by rw [← S.φ_projPlus hkm.1 κ x w, hw]⟩⟩
      invFun := fun v ↦ ⟨-S.φ x v.1, v.2.elim fun w hw ↦
        ⟨-S.φ x w, by rw [map_neg, ← S.φ_projMinus hkm.1 κ x w, hw]⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun u ↦ Subtype.ext (by simp [S.φ_apply_φ, (hDp_mem u.1 u.2).1])
      right_inv := fun v ↦ Subtype.ext (by simp [S.φ_apply_φ, (hDm_mem v.1 v.2).1]) }
  have hfin_Dp : Module.finrank ℝ Dp = n := by
    have hker_eq : Dp ⊔ Dm = LinearMap.ker (S.η x) := le_antisymm
      (sup_le (fun u hu ↦ LinearMap.mem_ker.mpr (hDp_mem u hu).1)
        (fun u hu ↦ LinearMap.mem_ker.mpr (hDm_mem u hu).1)) fun u hu ↦ by
      have hd := S.eq_projPlus_add_projMinus_add_η_smul_ξ κ x u
      rw [LinearMap.mem_ker.mp hu, zero_smul, add_zero] at hd
      rw [hd]; exact Submodule.add_mem_sup ⟨u, rfl⟩ ⟨u, rfl⟩
    have hdisj : Dp ⊓ Dm = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro u ⟨hup, hum⟩
      exact (smul_eq_zero.mp (calc (2 * lam) • u = lam • u - (-lam) • u := by module
        _ = S.hOp x u - (-lam) • u := by rw [(hDp_mem u hup).2]
        _ = S.hOp x u - S.hOp x u := by rw [(hDm_mem u hum).2]
        _ = 0 := sub_self _)).resolve_left (mul_ne_zero two_ne_zero hlam)
    have hker := LinearMap.finrank_range_add_finrank_ker (S.η x)
    have htx : Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 := hdim
    rw [show LinearMap.range (S.η x) = ⊤ from eq_top_iff.mpr fun c _ ↦ ⟨c • S.ξ x, by simp⟩,
      finrank_top, Module.finrank_self, htx] at hker
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq Dp Dm
    rw [hker_eq, hdisj, finrank_bot, add_zero, φEquiv.finrank_eq.symm] at hsum; omega
  obtain ⟨v₀, hv₀⟩ := LinearMap.BilinForm.exists_orthogonal_basis (K := ℝ) (V := Dp)
    (B := (g x).toBilinForm.restrict Dp)
    (LinearMap.BilinForm.isSymm_iff.mp ((g.symm x).restrict Dp))
  let e₀ : Fin n → Dp := fun i ↦ v₀ ⟨i.1, by omega⟩
  let e : Fin n → TangentSpace I x := fun i ↦ (Real.sqrt |g x (e₀ i).1 (e₀ i).1|)⁻¹ • (e₀ i).1
  let σ : Fin n → ℝ := fun i ↦ if 0 < g x (e₀ i).1 (e₀ i).1 then 1 else -1
  have hσ_val : ∀ i, σ i = 1 ∨ σ i = -1 := fun i ↦ by dsimp only [σ]; split_ifs <;> simp
  have he_Dp : ∀ i, e i ∈ Dp := fun i ↦ Dp.smul_mem _ (e₀ i).2
  have he_η : ∀ i, S.η x (e i) = 0 := fun i ↦ (hDp_mem _ (he_Dp i)).1
  have he_g : ∀ i j, g x (e i) (e j) = if i = j then σ i else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp only [e, map_smul, smul_apply, smul_eq_mul, ↓reduceIte]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (abs_nonneg _)]; dsimp only [σ]
      split_ifs with hp
      · rw [abs_of_pos hp, inv_mul_cancel₀ (ne_of_gt hp)]
      · have hneg : g x (e₀ i).1 (e₀ i).1 < 0 := lt_of_le_of_ne (not_lt.mp hp)
          (LinearMap.BilinForm.iIsOrtho.not_isOrtho_basis_self_of_nondegenerate hv₀ hDp_nd
            ⟨i.1, by omega⟩)
        rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ (ne_of_lt hneg)]
    · have ho : g x (e₀ i).1 (e₀ j).1 = 0 :=
        hv₀ fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin (Module.finrank ℝ Dp) → ℕ) h))
      simp only [e, map_smul, smul_apply, smul_eq_mul, hij, ↓reduceIte, ho, mul_zero]
  let w : Fin (2 * n + 1) → TangentSpace I x := fun i ↦
    if h : i.1 < 2 * n then
      if i.1 % 2 = 0 then e ⟨i.1 / 2, by omega⟩ else S.φ x (e ⟨i.1 / 2, by omega⟩)
    else S.ξ x
  let σb : Fin (2 * n + 1) → ℝ := fun i ↦
    if h : i.1 < 2 * n then σ ⟨i.1 / 2, by omega⟩ else S.eps
  have hσb_sq : ∀ i, σb i ^ 2 = 1 := fun i ↦ by
    dsimp only [σb]; split_ifs
    · rcases hσ_val ⟨i.1 / 2, by omega⟩ with h | h <;> rw [h] <;> norm_num
    · exact S.eps_sq
  have hw_g : ∀ i j, g x (w i) (w j) = if i = j then σb i else 0 := fun i j ↦ by
    have hφDm : ∀ k : Fin n, S.φ x (e k) ∈ Dm := fun k ↦
      (he_Dp k).elim fun u hu ↦ ⟨S.φ x u, by rw [← S.φ_projPlus hkm.1 κ x u, hu]⟩
    by_cases hi : i.1 < 2 * n <;> by_cases hj : j.1 < 2 * n
    · dsimp only [w, σb]; simp only [hi, hj, ↓reduceDIte]
      by_cases hie : i.1 % 2 = 0 <;> by_cases hje : j.1 % 2 = 0
      · simp only [hie, hje, ↓reduceIte, he_g]
        have heq : (⟨i.1 / 2, by omega⟩ : Fin n) = ⟨j.1 / 2, by omega⟩ ↔ i = j := by
          simp only [Fin.ext_iff]; omega
        by_cases hij : i = j <;> simp [hij, mt heq.mp]
      · simp only [hie, hje, show i ≠ j from fun h ↦ hje (h ▸ hie), ↓reduceIte]
        exact hDp_orth _ (he_Dp _) _ (hφDm _)
      · simp only [hie, hje, show i ≠ j from fun h ↦ hie (h ▸ hje), ↓reduceIte]
        rw [g.apply_comm]; exact hDp_orth _ (he_Dp _) _ (hφDm _)
      · simp only [hie, hje, ↓reduceIte, S.metric_φ_φ', he_η, mul_zero, sub_zero, he_g]
        have heq : (⟨i.1 / 2, by omega⟩ : Fin n) = ⟨j.1 / 2, by omega⟩ ↔ i = j := by
          simp only [Fin.ext_iff]; omega
        by_cases hij : i = j <;> simp [hij, mt heq.mp]
    · simp only [w, hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi), ↓reduceDIte, ↓reduceIte]
      by_cases hie : i.1 % 2 = 0 <;> simp [hie, S.metric_ξ_right, he_η]
    · simp only [w, hi, hj, show i ≠ j from fun h ↦ hi (h ▸ hj), ↓reduceDIte, ↓reduceIte]
      by_cases hje : j.1 % 2 = 0 <;> simp [hje, S.metric_ξ_left, he_η]
    · simp [w, σb, hj, show i = j from Fin.ext (by omega), S.metric_ξ_ξ]
  have hli : LinearIndependent ℝ w := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hgi := congrArg (fun z ↦ g x z (w i)) hc
    simp only [map_sum, map_smul, sum_apply, smul_apply, zero_apply, smul_eq_mul, hw_g, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero] at hgi
    have : c i * σb i ^ 2 = 0 := by linear_combination σb i * hgi
    rwa [hσb_sq i, mul_one] at this
  let bas := basisOfLinearIndependentOfCardEqFinrank hli
    (by have htx : Module.finrank ℝ (TangentSpace I x) = 2 * n + 1 := hdim; simp [htx])
  have hbas : (bas : Fin (2 * n + 1) → TangentSpace I x) = w := by ext i; simp [bas]
  refine ⟨e, σ, bas, σb, hσ_val, he_η, fun i ↦ (hDp_mem _ (he_Dp i)).2, he_g, hσb_sq,
    fun i j ↦ hbas ▸ hw_g i j, by simp [hbas, w], by simp [σb], fun k ↦ ?_⟩
  have hdiv2 : (⟨(2 * k.1 + 1) / 2, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
  simp [hbas, w, σb, show 2 * k.1 < 2 * n by omega, show 2 * k.1 + 1 < 2 * n by omega, hdiv2]

/-! ### 4. Covariant Derivative `(∇_X φ) Y`, Total Geodesicity of `𝒟_±`, and `(∇_X h) Y` -/

omit [T2Space M] in
private theorem covDerivPhi_add_left (X₁ X₂ Y : Π x : M, TangentSpace I x) (x : M) :
    S.covDerivPhi (fun y ↦ X₁ y + X₂ y) Y x = S.covDerivPhi X₁ Y x + S.covDerivPhi X₂ Y x := by
  simp only [covDerivPhi_def, map_add]; abel

omit [T2Space M] in
private theorem covDerivPhi_smul_left (f : M → ℝ) (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.covDerivPhi (fun y ↦ f y • X y) Y x = f x • S.covDerivPhi X Y x := by
  simp only [covDerivPhi_def, map_smul, smul_sub]

omit [T2Space M] in
private theorem covDerivPhi_add_right {X Y₁ Y₂ : Π x : M, TangentSpace I x}
    (hY₁ : CMDiff ∞ (T% Y₁)) (hY₂ : CMDiff ∞ (T% Y₂)) (x : M) :
    S.covDerivPhi X (fun y ↦ Y₁ y + Y₂ y) x = S.covDerivPhi X Y₁ x + S.covDerivPhi X Y₂ x :=
  covDerivTensor_add_right g S.φ (mdOf hY₁ x) (mdOf hY₂ x) (S.mdifferentiableAt_φ_apply hY₁ x)
    (S.mdifferentiableAt_φ_apply hY₂ x) (X x)

omit [T2Space M] in
private theorem covDerivPhi_smul_right {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {X Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivPhi X (fun y ↦ f y • Y y) x = f x • S.covDerivPhi X Y x :=
  covDerivTensor_smul_right g S.φ (hf.contMDiffAt.mdifferentiableAt (by simp)) (mdOf hY x)
    (S.mdifferentiableAt_φ_apply hY x) (X x)

private theorem covDerivPhi_ξ_right (hc : S.IsContactPseudoMetric)
    (X : Π x : M, TangentSpace I x) (x : M) :
    S.covDerivPhi X S.ξ x =
      -(S.eps • X x + S.hOp x (X x)) + (S.eps * S.η x (X x)) • S.ξ x := by
  rw [covDerivPhi_def, show (fun y ↦ S.φ y (S.ξ y)) = 0 from funext S.φ_ξ,
    g.leviCivitaConnection.zero, Pi.zero_apply, zero_apply, zero_sub,
    S.covDeriv_ξ_eq hc x (X x), map_sub, map_smul, S.φ_apply_φ, S.φ_apply_φ, S.η_hOp hc]; module

private theorem metric_covDerivPhi_ξ (hc : S.IsContactPseudoMetric)
    (X : Π x : M, TangentSpace I x) {Y : Π x : M, TangentSpace I x}
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    g x (S.covDerivPhi X Y x) (S.ξ x) =
      S.eps * g x (X x + S.eps • S.hOp x (X x)) (Y x) - S.η x (X x) * S.η x (Y x) := by
  have hm := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq
    (S.mdifferentiableAt_φ_apply hY x) (S.mdifferentiableAt_ξ x) (X x)
  rw [show (fun y ↦ g y (S.φ y (Y y)) (S.ξ y)) = fun _ ↦ (0 : ℝ) from
      funext fun y ↦ by rw [S.metric_ξ_right, S.η_φ, mul_zero],
    mvfderiv_const, zero_apply, S.covDeriv_ξ_eq hc x (X x)] at hm
  rw [covDerivPhi_def, map_sub, sub_apply,
    show g x (S.φ x (g.leviCivitaConnection Y x (X x))) (S.ξ x) = 0 by
      rw [S.metric_ξ_right, S.η_φ, mul_zero], sub_zero,
    show g x (g.leviCivitaConnection (fun y ↦ S.φ y (Y y)) x (X x)) (S.ξ x) =
      -g x (S.φ x (Y x)) (-S.eps • S.φ x (X x) - S.φ x (S.hOp x (X x))) by linarith]
  simp only [map_sub, map_smul, map_add, add_apply, smul_apply, smul_eq_mul, S.metric_φ_φ',
    S.η_hOp hc, mul_zero, sub_zero]
  rw [g.apply_comm x (Y x) (X x), g.apply_comm x (Y x) (S.hOp x (X x))]
  linear_combination -(g x (S.hOp x (X x)) (Y x) + S.η x (X x) * S.η x (Y x)) * S.eps_mul_eps

omit [T2Space M] in
private theorem metric_covDerivPhi_skew (X : Π x : M, TangentSpace I x)
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    g x (S.covDerivPhi X Z x) (Y x) = -g x (S.covDerivPhi X Y x) (Z x) := by
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hd := congrArg (fun f ↦ mvfderiv I f x (X x))
    (funext fun y ↦ by rw [S.metric_φ_left]; ring :
      (fun y ↦ g y (S.φ y (Y y)) (Z y) + g y (Y y) (S.φ y (Z y))) = fun _ ↦ (0 : ℝ))
  rw [mvfderiv_fun_add (g.mdifferentiableAt_apply (S.mdifferentiableAt_φ_apply hY x) (mdOf hZ x))
      (g.mdifferentiableAt_apply (mdOf hY x) (S.mdifferentiableAt_φ_apply hZ x)), add_apply,
    hmc.mvfderiv_eq (S.mdifferentiableAt_φ_apply hY x) (mdOf hZ x) (X x),
    hmc.mvfderiv_eq (mdOf hY x) (S.mdifferentiableAt_φ_apply hZ x) (X x),
    mvfderiv_const, zero_apply] at hd
  rw [covDerivPhi_def, covDerivPhi_def, map_sub, map_sub, sub_apply, sub_apply,
    g.apply_comm x (g.leviCivitaConnection (fun y ↦ S.φ y (Z y)) x (X x)) (Y x),
    S.metric_φ_left x (g.leviCivitaConnection Z x (X x)) (Y x),
    g.apply_comm x (g.leviCivitaConnection Z x (X x)) (S.φ x (Y x)),
    S.metric_φ_left x (g.leviCivitaConnection Y x (X x)) (Z x)]
  linarith

omit [T2Space M] in
private theorem metric_covDerivPhi_φ_comm (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) {x : M}
    {z : TangentSpace I x} (hYη : S.η x (Y x) = 0) (hzη : S.η x z = 0) :
    g x (S.covDerivPhi X (fun y ↦ S.φ y (Y y)) x) z =
      g x (S.covDerivPhi X Y x) (S.φ x z) := by
  have hadd : S.covDerivPhi X (fun y ↦ S.φ y (Y y)) x + S.φ x (S.covDerivPhi X Y x) =
      S.covDerivEta X Y x • S.ξ x + S.η x (Y x) • g.leviCivitaConnection S.ξ x (X x) := by
    rw [covDerivPhi_def, covDerivPhi_def, map_sub,
      show (fun y ↦ S.φ y (S.φ y (Y y))) =
        fun y ↦ ((fun _ : M ↦ (-1 : ℝ)) • Y) y + ((fun y ↦ S.η y (Y y)) • S.ξ) y from
        funext fun y ↦ by simp [S.φ_apply_φ],
      cov_add g ((mdifferentiableAt_const (c := (-1 : ℝ))).smul_section (mdOf hY x))
        ((S.mdifferentiableAt_η_apply hY x).smul_section (S.mdifferentiableAt_ξ x))]
    change (g.leviCivitaConnection (fun y ↦ (-1 : ℝ) • Y y) x (X x) +
      g.leviCivitaConnection (fun y ↦ S.η y (Y y) • S.ξ y) x (X x)) - _ + _ = _
    rw [cov_const_smul g (-1) (mdOf hY x),
      cov_smul_fun g (S.mdifferentiableAt_η_apply hY x) (S.mdifferentiableAt_ξ x)]
    simp only [neg_one_smul, S.φ_apply_φ, covDerivEta_def]; module
  have hd := congrArg (fun w ↦ g x w z) hadd
  rw [map_add, add_apply, map_add, add_apply, map_smul, smul_apply, map_smul, smul_apply,
    S.metric_ξ_left, hzη, hYη, mul_zero, smul_eq_mul, smul_eq_mul, mul_zero, zero_mul, add_zero,
    S.metric_φ_left] at hd
  linarith

omit [T2Space M] in
private theorem metric_covDerivPhi_φ_φ (X : Π x : M, TangentSpace I x)
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) {x : M}
    {z : TangentSpace I x} (hYη : S.η x (Y x) = 0) (hzη : S.η x z = 0) :
    g x (S.covDerivPhi X (fun y ↦ S.φ y (Y y)) x) (S.φ x z) =
      -g x (S.covDerivPhi X Y x) z := by
  rw [metric_covDerivPhi_φ_comm X hY hYη (S.η_φ x z), S.φ_apply_φ, hzη, zero_smul, add_zero,
    map_neg]

private theorem braid_eq_zero {α : Type*} (F : α → α → α → ℝ)
    (hsym : ∀ a b c, F a b c = F b a c) (hskew : ∀ a b c, F a b c = -F a c b) (a b c : α) :
    F a b c = 0 := by
  have h1 := hskew a b c; have h2 := hsym a c b; have h3 := hskew c a b
  have h4 := hsym c b a; have h5 := hskew b c a; have h6 := hsym b a c; linarith

private structure DPlusSec (S : AlmostContactPseudoMetricStructure g) (lam : ℝ) where
  vec : Π x : M, TangentSpace I x
  smooth : CMDiff ∞ (T% vec)
  ker : ∀ y, S.η y (vec y) = 0
  eigen : ∀ y, S.hOp y (vec y) = lam • vec y

private abbrev DPlusSec.pvec {lam : ℝ} (U : DPlusSec S lam) : Π x : M, TangentSpace I x :=
  fun y ↦ S.φ y (U.vec y)

private theorem DPlusSec.psmooth {lam : ℝ} (U : DPlusSec S lam) : CMDiff ∞ (T% U.pvec) :=
  smoothφ (S := S) U.smooth

private theorem DPlusSec.covDeriv_ξ {lam : ℝ} (hc : S.IsContactPseudoMetric)
    (U : DPlusSec S lam) (x : M) :
    g.leviCivitaConnection S.ξ x (U.vec x) = (-(S.eps + lam)) • U.pvec x ∧
      g.leviCivitaConnection S.ξ x (U.pvec x) = (S.eps - lam) • U.vec x :=
  ⟨by rw [S.covDeriv_ξ_eq hc x (U.vec x), U.eigen x, map_smul]; module,
   by rw [S.covDeriv_ξ_eq hc x (U.pvec x), S.hOp_φ_eq_neg_φ_hOp hc, U.eigen x, map_smul, map_neg,
     map_smul, S.φ_apply_φ, U.ker x, zero_smul, add_zero]; module⟩

private theorem DPlusSec.covDeriv_φ {lam : ℝ} (A B : DPlusSec S lam) (x : M) :
    g.leviCivitaConnection B.vec x (A.pvec x) =
      -S.covDerivPhi A.pvec B.pvec x - S.φ x (g.leviCivitaConnection B.pvec x (A.pvec x)) := by
  rw [covDerivPhi_def, show (fun y ↦ S.φ y (B.pvec y)) = fun y ↦ (-1 : ℝ) • B.vec y from
    funext fun y ↦ by simp [S.φ_apply_φ, B.ker y], cov_const_smul g (-1) (mdOf B.smooth x)]
  module

private def DPlusSec.ofMinus (hc : S.IsContactPseudoMetric) {lam : ℝ}
    {D : Π y : M, TangentSpace I y} (hD : CMDiff ∞ (T% D))
    (hDh : ∀ y, S.hOp y (D y) = (-lam) • D y) : DPlusSec S lam :=
  ⟨fun y ↦ -S.φ y (D y), (smoothφ (S := S) hD).neg_section, fun y ↦ by simp,
   fun y ↦ by rw [map_neg, S.hOp_φ_eq_neg_φ_hOp hc, hDh y, map_smul]; module⟩

private theorem DPlusSec.ofMinus_pvec (hc : S.IsContactPseudoMetric) {lam : ℝ}
    {D : Π y : M, TangentSpace I y} (hD : CMDiff ∞ (T% D)) (hDη : ∀ y, S.η y (D y) = 0)
    (hDh : ∀ y, S.hOp y (D y) = (-lam) • D y) :
    (fun y ↦ S.φ y ((DPlusSec.ofMinus hc hD hDh).vec y)) = D :=
  funext fun y ↦ by simp [DPlusSec.ofMinus, S.φ_apply_φ, hDη y]

private theorem dplus_R1_R2 (hkm : S.IsKappaMuContactPseudoMetric κ μ) {lam : ℝ}
    (U V W : DPlusSec S lam) (x : M) :
    2 * lam * g x (mlieBracket I U.vec V.vec x) (W.pvec x) =
      (S.eps + lam) *
        (g x (S.covDerivPhi U.vec V.vec x) (W.vec x) -
          g x (S.covDerivPhi V.vec U.vec x) (W.vec x)) ∧
    (S.eps + lam) *
      (g x (S.covDerivPhi U.vec V.vec x) (W.pvec x) -
        g x (S.covDerivPhi V.vec U.vec x) (W.pvec x)) = 0 := by
  have hR0 : g.leviCivitaConnection.curvatureTensor x (U.vec x) (V.vec x) (S.ξ x) = 0 := by
    rw [hkm.2 x (U.vec x) (V.vec x), U.ker x, V.ker x]; simp
  rw [g.leviCivitaConnection.curvatureTensor_apply x U.smooth V.smooth (smoothξ (S := S)),
    g.leviCivitaConnection.curvatureOperator_apply,
    show (fun y ↦ g.leviCivitaConnection S.ξ y (V.vec y)) =
      fun y ↦ (-(S.eps + lam)) • V.pvec y from funext fun y ↦ (V.covDeriv_ξ hkm.1 y).1,
    show (fun y ↦ g.leviCivitaConnection S.ξ y (U.vec y)) =
      fun y ↦ (-(S.eps + lam)) • U.pvec y from funext fun y ↦ (U.covDeriv_ξ hkm.1 y).1,
    cov_const_smul g (-(S.eps + lam)) (mdOf V.psmooth x) (U.vec x),
    cov_const_smul g (-(S.eps + lam)) (mdOf U.psmooth x) (V.vec x),
    S.covDeriv_ξ_eq hkm.1 x (mlieBracket I U.vec V.vec x)] at hR0
  have hvec : (-(S.eps + lam)) • (S.covDerivPhi U.vec V.vec x - S.covDerivPhi V.vec U.vec x) -
      lam • S.φ x (mlieBracket I U.vec V.vec x) +
      S.φ x (S.hOp x (mlieBracket I U.vec V.vec x)) = 0 := by
    calc _ = (-(S.eps + lam)) • g.leviCivitaConnection V.pvec x (U.vec x) -
          (-(S.eps + lam)) • g.leviCivitaConnection U.pvec x (V.vec x) -
          (-S.eps • S.φ x (mlieBracket I U.vec V.vec x) -
            S.φ x (S.hOp x (mlieBracket I U.vec V.vec x))) := by
              rw [covDerivPhi_def, covDerivPhi_def,
                ← torsion_free g (mdOf U.smooth x) (mdOf V.smooth x), map_sub]; module
      _ = 0 := hR0
  refine ⟨?_, ?_⟩
  · have hd := congrArg (fun z ↦ g x z (W.vec x)) hvec
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
      map_zero, zero_apply, S.metric_φ_left x _ (W.vec x),
      S.metric_hOp_comm hkm.1 x _ (W.pvec x), S.hOp_φ_eq_neg_φ_hOp hkm.1, W.eigen x,
      map_neg] at hd; linarith
  · have hd := congrArg (fun z ↦ g x z (W.pvec x)) hvec
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
      map_zero, zero_apply, S.metric_φ_φ', W.ker x, mul_zero, sub_zero,
      S.metric_hOp_comm hkm.1 x _ (W.vec x), W.eigen x] at hd; linarith

private theorem dplus_R3_R4 (hkm : S.IsKappaMuContactPseudoMetric κ μ) {lam : ℝ}
    (U V W : DPlusSec S lam) (x : M) :
    (S.eps - lam) *
      (g x (S.covDerivPhi U.pvec V.pvec x) (W.vec x) -
        g x (S.covDerivPhi V.pvec U.pvec x) (W.vec x)) = 0 ∧
    2 * lam * g x (mlieBracket I U.pvec V.pvec x) (W.vec x) =
      (S.eps - lam) *
        (g x (S.covDerivPhi V.pvec U.vec x) (W.vec x) -
          g x (S.covDerivPhi U.pvec V.vec x) (W.vec x)) := by
  have hR0 : g.leviCivitaConnection.curvatureTensor x (U.pvec x) (V.pvec x) (S.ξ x) = 0 := by
    rw [hkm.2 x (U.pvec x) (V.pvec x), S.η_φ, S.η_φ]; simp
  rw [g.leviCivitaConnection.curvatureTensor_apply x U.psmooth V.psmooth (smoothξ (S := S)),
    g.leviCivitaConnection.curvatureOperator_apply,
    show (fun y ↦ g.leviCivitaConnection S.ξ y (V.pvec y)) =
      fun y ↦ (S.eps - lam) • V.vec y from funext fun y ↦ (V.covDeriv_ξ hkm.1 y).2,
    show (fun y ↦ g.leviCivitaConnection S.ξ y (U.pvec y)) =
      fun y ↦ (S.eps - lam) • U.vec y from funext fun y ↦ (U.covDeriv_ξ hkm.1 y).2,
    cov_const_smul g (S.eps - lam) (mdOf V.smooth x) (U.pvec x),
    cov_const_smul g (S.eps - lam) (mdOf U.smooth x) (V.pvec x),
    S.covDeriv_ξ_eq hkm.1 x (mlieBracket I U.pvec V.pvec x)] at hR0
  have hvec : (-(S.eps - lam)) • (S.covDerivPhi U.pvec V.pvec x - S.covDerivPhi V.pvec U.pvec x) +
      lam • S.φ x (mlieBracket I U.pvec V.pvec x) +
      S.φ x (S.hOp x (mlieBracket I U.pvec V.pvec x)) = 0 := by
    rw [← hR0, U.covDeriv_φ V x, V.covDeriv_φ U x,
      ← torsion_free g (mdOf U.psmooth x) (mdOf V.psmooth x), map_sub]; module
  refine ⟨?_, ?_⟩
  · have hd := congrArg (fun z ↦ g x z (W.vec x)) hvec
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
      map_zero, zero_apply, S.metric_φ_left x _ (W.vec x),
      S.metric_hOp_comm hkm.1 x _ (W.pvec x), S.hOp_φ_eq_neg_φ_hOp hkm.1, W.eigen x,
      map_neg] at hd; linarith
  · have hd := congrArg (fun z ↦ g x z (W.pvec x)) hvec
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
      map_zero, zero_apply, S.metric_φ_φ', W.ker x, mul_zero, sub_zero,
      S.metric_hOp_comm hkm.1 x _ (W.vec x), W.eigen x,
      metric_covDerivPhi_φ_φ (S := S) U.pvec V.smooth (V.ker x) (W.ker x),
      metric_covDerivPhi_φ_φ (S := S) V.pvec U.smooth (U.ker x) (W.ker x)] at hd; linarith

private theorem dplus_EqI_EqII (hkm : S.IsKappaMuContactPseudoMetric κ μ) {lam : ℝ}
    (U V W : DPlusSec S lam) (x : M) :
    2 * lam * g x (g.leviCivitaConnection U.pvec x (V.pvec x)) (W.vec x) =
      (S.eps - lam) *
        (g x (S.covDerivPhi U.vec V.vec x) (W.pvec x) -
          g x (S.covDerivPhi V.pvec U.vec x) (W.vec x)) ∧
    2 * lam * g x (g.leviCivitaConnection V.vec x (U.vec x)) (W.pvec x) =
      (S.eps + lam) *
        (g x (S.covDerivPhi U.vec V.vec x) (W.vec x) +
          g x (S.covDerivPhi V.pvec U.pvec x) (W.vec x)) := by
  have hR0 : g.leviCivitaConnection.curvatureTensor x (U.vec x) (V.pvec x) (S.ξ x) = 0 := by
    rw [hkm.2 x (U.vec x) (V.pvec x), U.ker x, S.η_φ]; simp
  rw [g.leviCivitaConnection.curvatureTensor_apply x U.smooth V.psmooth (smoothξ (S := S)),
    g.leviCivitaConnection.curvatureOperator_apply,
    show (fun y ↦ g.leviCivitaConnection S.ξ y (V.pvec y)) =
      fun y ↦ (S.eps - lam) • V.vec y from funext fun y ↦ (V.covDeriv_ξ hkm.1 y).2,
    show (fun y ↦ g.leviCivitaConnection S.ξ y (U.vec y)) =
      fun y ↦ (-(S.eps + lam)) • U.pvec y from funext fun y ↦ (U.covDeriv_ξ hkm.1 y).1,
    cov_const_smul g (S.eps - lam) (mdOf V.smooth x) (U.vec x),
    cov_const_smul g (-(S.eps + lam)) (mdOf U.psmooth x) (V.pvec x),
    S.covDeriv_ξ_eq hkm.1 x (mlieBracket I U.vec V.pvec x)] at hR0
  have hbr := torsion_free g (mdOf U.smooth x) (mdOf V.psmooth x)
  have hcovφV : g.leviCivitaConnection V.pvec x (U.vec x) =
      S.covDerivPhi U.vec V.vec x + S.φ x (g.leviCivitaConnection V.vec x (U.vec x)) := by
    rw [covDerivPhi_def]; abel
  refine ⟨?_, ?_⟩
  · have hd := congrArg (fun z ↦ g x z (W.vec x)) hR0
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, map_zero, zero_apply,
      S.metric_φ_left x _ (W.vec x), S.metric_hOp_comm hkm.1 x _ (W.pvec x),
      S.hOp_φ_eq_neg_φ_hOp hkm.1, W.eigen x, map_neg] at hd
    have hbr_g : g x (mlieBracket I U.vec V.pvec x) (W.pvec x) =
        g x (S.covDerivPhi U.vec V.vec x) (W.pvec x) +
          g x (g.leviCivitaConnection V.vec x (U.vec x)) (W.vec x) +
          g x (g.leviCivitaConnection U.pvec x (V.pvec x)) (W.vec x) -
          g x (S.covDerivPhi V.pvec U.vec x) (W.vec x) := by
      rw [← hbr, map_sub, sub_apply, hcovφV, map_add, add_apply, S.metric_φ_φ', W.ker x, mul_zero,
        sub_zero]
      have hB : g x (S.covDerivPhi V.pvec U.vec x) (W.vec x) =
          g x (g.leviCivitaConnection U.pvec x (V.pvec x)) (W.vec x) +
            g x (g.leviCivitaConnection U.vec x (V.pvec x)) (W.pvec x) := by
        rw [covDerivPhi_def, map_sub, sub_apply, S.metric_φ_left]; ring
      linarith
    rw [hbr_g] at hd; linarith
  · have hd := congrArg (fun z ↦ g x z (W.pvec x)) hR0
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, map_zero, zero_apply,
      S.metric_φ_φ', W.ker x, mul_zero, sub_zero, S.metric_hOp_comm hkm.1 x _ (W.vec x),
      W.eigen x] at hd
    have hbr_g : g x (mlieBracket I U.vec V.pvec x) (W.vec x) =
        g x (S.covDerivPhi U.vec V.vec x) (W.vec x) -
          g x (g.leviCivitaConnection V.vec x (U.vec x)) (W.pvec x) +
          g x (S.covDerivPhi V.pvec U.pvec x) (W.vec x) -
          g x (g.leviCivitaConnection U.pvec x (V.pvec x)) (W.pvec x) := by
      rw [← hbr, map_sub, sub_apply, hcovφV, V.covDeriv_φ U x]
      simp only [map_add, map_sub, map_neg, add_apply, sub_apply, neg_apply, S.metric_φ_left]; ring
    rw [hbr_g] at hd; linarith

private theorem dplus_vanishing (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    (U V W : DPlusSec S (Real.sqrt (1 - S.eps * κ))) (x : M) :
    g x (S.covDerivPhi U.vec V.vec x) (W.pvec x) = 0 ∧
    g x (S.covDerivPhi U.pvec V.pvec x) (W.vec x) = 0 ∧
    g x (S.covDerivPhi U.vec V.vec x) (W.vec x) = 0 ∧
    g x (g.leviCivitaConnection V.vec x (U.vec x)) (W.pvec x) = 0 ∧
    g x (S.covDerivPhi V.pvec U.vec x) (W.vec x) = 0 ∧
    g x (g.leviCivitaConnection U.pvec x (V.pvec x)) (W.vec x) = 0 := by
  let lam : ℝ := Real.sqrt (1 - S.eps * κ)
  have hlam : lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
  have hF1 : ∀ A B C : DPlusSec S lam, g x (S.covDerivPhi A.vec B.vec x) (C.pvec x) = 0 :=
    braid_eq_zero (fun A B C : DPlusSec S lam ↦ g x (S.covDerivPhi A.vec B.vec x) (C.pvec x))
      (fun A B C ↦ by
        have hbrg := congrArg (fun z ↦ g x z (C.vec x))
          (torsion_free g (mdOf A.psmooth x) (mdOf B.psmooth x))
        rw [map_sub, sub_apply] at hbrg
        have hmul : (2 * lam) * (g x (S.covDerivPhi A.vec B.vec x) (C.pvec x) -
            g x (S.covDerivPhi B.vec A.vec x) (C.pvec x)) = 0 := by
          linear_combination (dplus_R1_R2 hkm A B C x).2 +
            ((dplus_EqI_EqII hkm A B C x).1 - (dplus_EqI_EqII hkm B A C x).1 +
              (dplus_R3_R4 hkm A B C x).2 + 2 * lam * hbrg)
        linarith [(mul_eq_zero.mp hmul).resolve_left h2lam])
      (fun A B C ↦ by
        rw [← metric_covDerivPhi_φ_comm A.vec C.smooth (C.ker x) (B.ker x),
          metric_covDerivPhi_skew A.vec B.smooth C.psmooth x, neg_neg])
  have hF2 : ∀ A B C : DPlusSec S lam, g x (S.covDerivPhi A.pvec B.pvec x) (C.vec x) = 0 :=
    braid_eq_zero (fun A B C : DPlusSec S lam ↦ g x (S.covDerivPhi A.pvec B.pvec x) (C.vec x))
      (fun A B C ↦ by
        have hbrg := congrArg (fun z ↦ g x z (C.pvec x))
          (torsion_free g (mdOf A.smooth x) (mdOf B.smooth x))
        rw [map_sub, sub_apply] at hbrg
        have hmul : (2 * lam) * (g x (S.covDerivPhi A.pvec B.pvec x) (C.vec x) -
            g x (S.covDerivPhi B.pvec A.pvec x) (C.vec x)) = 0 := by
          linear_combination ((dplus_EqI_EqII hkm A B C x).2 - (dplus_EqI_EqII hkm B A C x).2 -
            (dplus_R1_R2 hkm A B C x).1 - 2 * lam * hbrg) - (dplus_R3_R4 hkm A B C x).1
        linarith [(mul_eq_zero.mp hmul).resolve_left h2lam])
      (fun A B C ↦ by
        rw [metric_covDerivPhi_φ_comm A.pvec B.smooth (B.ker x) (C.ker x),
          metric_covDerivPhi_skew A.pvec C.psmooth B.smooth x])
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have horth_p : ∀ A B : DPlusSec S lam, ∀ y, g y (A.vec y) (B.pvec y) = 0 := fun A B y ↦
    S.metric_eq_zero_of_hOp_eigen hkm.1 hlam (A.eigen y)
      (by rw [S.hOp_φ_eq_neg_φ_hOp hkm.1, B.eigen y, map_smul]; module)
  have hdiff_plus : g x (S.covDerivPhi U.vec V.vec x) (W.vec x) =
      g x (g.leviCivitaConnection V.vec x (U.vec x)) (W.pvec x) -
        g x (g.leviCivitaConnection W.vec x (U.vec x)) (V.pvec x) := by
    have hm := hmc.mvfderiv_eq (mdOf V.psmooth x) (mdOf W.smooth x) (U.vec x)
    rw [show (fun y ↦ g y (V.pvec y) (W.vec y)) = fun _ ↦ (0 : ℝ) from
        funext fun y ↦ by rw [g.apply_comm]; exact horth_p W V y,
      mvfderiv_const, zero_apply, g.apply_comm x (V.pvec x)] at hm
    rw [covDerivPhi_def, map_sub, sub_apply, S.metric_φ_left]; linarith
  have hII_VW := (dplus_EqI_EqII hkm U V W x).2; have hII_WV := (dplus_EqI_EqII hkm U W V x).2
  rw [hF2 V U W, add_zero] at hII_VW
  rw [hF2 W U V, add_zero, metric_covDerivPhi_skew U.vec V.smooth W.smooth x] at hII_WV
  have h3 : g x (S.covDerivPhi U.vec V.vec x) (W.vec x) = 0 :=
    (mul_eq_zero.mp (by linear_combination -(hII_VW - hII_WV + 2 * lam * hdiff_plus) :
      (2 * S.eps) * g x (S.covDerivPhi U.vec V.vec x) (W.vec x) = 0)).resolve_left
      (mul_ne_zero two_ne_zero S.eps_ne_zero)
  have h4 : g x (g.leviCivitaConnection V.vec x (U.vec x)) (W.pvec x) = 0 := by
    rw [h3, mul_zero] at hII_VW; exact (mul_eq_zero.mp hII_VW).resolve_left h2lam
  have hdiff_minus : g x (S.covDerivPhi V.pvec U.vec x) (W.vec x) =
      g x (g.leviCivitaConnection U.pvec x (V.pvec x)) (W.vec x) -
        g x (g.leviCivitaConnection W.pvec x (V.pvec x)) (U.vec x) := by
    have hm := hmc.mvfderiv_eq (mdOf U.smooth x) (mdOf W.psmooth x) (V.pvec x)
    rw [show (fun y ↦ g y (U.vec y) (W.pvec y)) = fun _ ↦ (0 : ℝ) from funext (horth_p U W),
      mvfderiv_const, zero_apply, g.apply_comm x (U.vec x)] at hm
    rw [covDerivPhi_def, map_sub, sub_apply, S.metric_φ_left]; linarith
  have hI_UW := (dplus_EqI_EqII hkm U V W x).1; have hI_WU := (dplus_EqI_EqII hkm W V U x).1
  rw [hF1 U V W, zero_sub] at hI_UW
  rw [hF1 W V U, zero_sub, metric_covDerivPhi_skew V.pvec U.smooth W.smooth x] at hI_WU
  have h5 : g x (S.covDerivPhi V.pvec U.vec x) (W.vec x) = 0 :=
    (mul_eq_zero.mp (by linear_combination hI_UW - hI_WU + 2 * lam * hdiff_minus :
      (2 * S.eps) * g x (S.covDerivPhi V.pvec U.vec x) (W.vec x) = 0)).resolve_left
      (mul_ne_zero two_ne_zero S.eps_ne_zero)
  have h6 : g x (g.leviCivitaConnection U.pvec x (V.pvec x)) (W.vec x) = 0 := by
    rw [h5, neg_zero, mul_zero] at hI_UW; exact (mul_eq_zero.mp hI_UW).resolve_left h2lam
  exact ⟨hF1 U V W, hF2 U V W, h3, h4, h5, h6⟩

private theorem ker_bilinear_eq_zero (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    (hκ : S.eps * κ < 1)
    (F : (Π y : M, TangentSpace I y) → (Π y : M, TangentSpace I y) → ℝ)
    (haddL : ∀ A₁ A₂ B : Π y : M, TangentSpace I y, F (fun y ↦ A₁ y + A₂ y) B = F A₁ B + F A₂ B)
    (haddR : ∀ A B₁ B₂ : Π y : M, TangentSpace I y, CMDiff ∞ (T% B₁) → CMDiff ∞ (T% B₂) →
      F A (fun y ↦ B₁ y + B₂ y) = F A B₁ + F A B₂)
    (hblock : ∀ {P Q : Π y : M, TangentSpace I y}, CMDiff ∞ (T% P) → CMDiff ∞ (T% Q) →
      (∀ y, S.η y (P y) = 0) → (∀ y, S.η y (Q y) = 0) →
      ((∀ y, S.hOp y (P y) = Real.sqrt (1 - S.eps * κ) • P y) ∨
        (∀ y, S.hOp y (P y) = (-Real.sqrt (1 - S.eps * κ)) • P y)) →
      ((∀ y, S.hOp y (Q y) = Real.sqrt (1 - S.eps * κ) • Q y) ∨
        (∀ y, S.hOp y (Q y) = (-Real.sqrt (1 - S.eps * κ)) • Q y)) →
      F P Q = 0)
    {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B))
    (hAη : ∀ y, S.η y (A y) = 0) (hBη : ∀ y, S.η y (B y) = 0) :
    F A B = 0 := by
  have hsplit : ∀ {D : Π y : M, TangentSpace I y},
      (∀ y, S.η y (D y) = 0) → D = fun y ↦ S.projPlus κ y (D y) + S.projMinus κ y (D y) :=
    fun {D} hDη ↦ funext fun y ↦ by
      have h := S.eq_projPlus_add_projMinus_add_η_smul_ξ κ y (D y)
      rwa [hDη y, zero_smul, add_zero] at h
  have h1 : ∀ {P : Π y : M, TangentSpace I y}, CMDiff ∞ (T% P) → (∀ y, S.η y (P y) = 0) →
      ((∀ y, S.hOp y (P y) = Real.sqrt (1 - S.eps * κ) • P y) ∨
        (∀ y, S.hOp y (P y) = (-Real.sqrt (1 - S.eps * κ)) • P y)) →
      F P B = 0 := fun {P} hP hPη hPh ↦ by
    rw [hsplit hBη,
      haddR P _ _ (S.contMDiff_projPlus_apply κ hB) (S.contMDiff_projMinus_apply κ hB),
      hblock hP (S.contMDiff_projPlus_apply κ hB) hPη (fun y ↦ S.η_projPlus hkm.1 κ y _)
        hPh (Or.inl fun y ↦ hkm.hOp_projPlus hκ y _),
      hblock hP (S.contMDiff_projMinus_apply κ hB) hPη (fun y ↦ S.η_projMinus hkm.1 κ y _)
        hPh (Or.inr fun y ↦ hkm.hOp_projMinus hκ y _), add_zero]
  rw [hsplit hAη, haddL,
    h1 (S.contMDiff_projPlus_apply κ hA) (fun y ↦ S.η_projPlus hkm.1 κ y _)
      (Or.inl fun y ↦ hkm.hOp_projPlus hκ y _),
    h1 (S.contMDiff_projMinus_apply κ hA) (fun y ↦ S.η_projMinus hkm.1 κ y _)
      (Or.inr fun y ↦ hkm.hOp_projMinus hκ y _), add_zero]

private theorem metric_covDerivPhi_ker_eq_zero (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    (hκ : S.eps * κ < 1) {A B C : Π x : M, TangentSpace I x}
    (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) (hC : CMDiff ∞ (T% C))
    (hAη : ∀ y, S.η y (A y) = 0) (hBη : ∀ y, S.η y (B y) = 0) (hCη : ∀ y, S.η y (C y) = 0)
    (x : M) : g x (S.covDerivPhi A B x) (C x) = 0 := by
  let lam : ℝ := Real.sqrt (1 - S.eps * κ)
  have hblock3 : ∀ {P Q R : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% P) → CMDiff ∞ (T% Q) → CMDiff ∞ (T% R) →
      (∀ y, S.η y (P y) = 0) → (∀ y, S.η y (Q y) = 0) → (∀ y, S.η y (R y) = 0) →
      ((∀ y, S.hOp y (P y) = lam • P y) ∨ (∀ y, S.hOp y (P y) = (-lam) • P y)) →
      ((∀ y, S.hOp y (Q y) = lam • Q y) ∨ (∀ y, S.hOp y (Q y) = (-lam) • Q y)) →
      ((∀ y, S.hOp y (R y) = lam • R y) ∨ (∀ y, S.hOp y (R y) = (-lam) • R y)) →
      g x (S.covDerivPhi P Q x) (R x) = 0 := fun {P _ _} hP hQ hR hPη hQη hRη hPh hQh hRh ↦ by
    rcases hPh with hPp | hPm <;> rcases hQh with hQp | hQm <;> rcases hRh with hRp | hRm
    · exact (dplus_vanishing hkm hκ ⟨_, hP, hPη, hPp⟩ ⟨_, hQ, hQη, hQp⟩ ⟨_, hR, hRη, hRp⟩ x).2.2.1
    · rw [← congrFun (DPlusSec.ofMinus_pvec hkm.1 hR hRη hRm) x]
      exact (dplus_vanishing hkm hκ ⟨_, hP, hPη, hPp⟩ ⟨_, hQ, hQη, hQp⟩
        (DPlusSec.ofMinus hkm.1 hR hRm) x).1
    · rw [← DPlusSec.ofMinus_pvec hkm.1 hQ hQη hQm,
        metric_covDerivPhi_φ_comm P (DPlusSec.ofMinus hkm.1 hQ hQm).smooth
          ((DPlusSec.ofMinus hkm.1 hQ hQm).ker x) (hRη x)]
      exact (dplus_vanishing hkm hκ ⟨_, hP, hPη, hPp⟩ (DPlusSec.ofMinus hkm.1 hQ hQm)
        ⟨_, hR, hRη, hRp⟩ x).1
    · rw [← DPlusSec.ofMinus_pvec hkm.1 hQ hQη hQm,
        ← congrFun (DPlusSec.ofMinus_pvec hkm.1 hR hRη hRm) x,
        metric_covDerivPhi_φ_φ P (DPlusSec.ofMinus hkm.1 hQ hQm).smooth
          ((DPlusSec.ofMinus hkm.1 hQ hQm).ker x) ((DPlusSec.ofMinus hkm.1 hR hRm).ker x),
        (dplus_vanishing hkm hκ ⟨_, hP, hPη, hPp⟩ (DPlusSec.ofMinus hkm.1 hQ hQm)
          (DPlusSec.ofMinus hkm.1 hR hRm) x).2.2.1, neg_zero]
    · rw [← DPlusSec.ofMinus_pvec hkm.1 hP hPη hPm]
      exact (dplus_vanishing hkm hκ ⟨_, hQ, hQη, hQp⟩ (DPlusSec.ofMinus hkm.1 hP hPm)
        ⟨_, hR, hRη, hRp⟩ x).2.2.2.2.1
    · rw [← DPlusSec.ofMinus_pvec hkm.1 hP hPη hPm,
        ← congrFun (DPlusSec.ofMinus_pvec hkm.1 hR hRη hRm) x,
        ← metric_covDerivPhi_φ_comm (DPlusSec.ofMinus hkm.1 hP hPm).pvec hQ (hQη x)
          ((DPlusSec.ofMinus hkm.1 hR hRm).ker x)]
      exact (dplus_vanishing hkm hκ (DPlusSec.ofMinus hkm.1 hP hPm) ⟨_, hQ, hQη, hQp⟩
        (DPlusSec.ofMinus hkm.1 hR hRm) x).2.1
    · rw [← DPlusSec.ofMinus_pvec hkm.1 hP hPη hPm, ← DPlusSec.ofMinus_pvec hkm.1 hQ hQη hQm]
      exact (dplus_vanishing hkm hκ (DPlusSec.ofMinus hkm.1 hP hPm)
        (DPlusSec.ofMinus hkm.1 hQ hQm) ⟨_, hR, hRη, hRp⟩ x).2.1
    · rw [← DPlusSec.ofMinus_pvec hkm.1 hP hPη hPm, ← DPlusSec.ofMinus_pvec hkm.1 hQ hQη hQm,
        ← congrFun (DPlusSec.ofMinus_pvec hkm.1 hR hRη hRm) x,
        metric_covDerivPhi_φ_φ (DPlusSec.ofMinus hkm.1 hP hPm).pvec
          (DPlusSec.ofMinus hkm.1 hQ hQm).smooth
          ((DPlusSec.ofMinus hkm.1 hQ hQm).ker x) ((DPlusSec.ofMinus hkm.1 hR hRm).ker x),
        (dplus_vanishing hkm hκ (DPlusSec.ofMinus hkm.1 hQ hQm)
          (DPlusSec.ofMinus hkm.1 hP hPm) (DPlusSec.ofMinus hkm.1 hR hRm) x).2.2.2.2.1, neg_zero]
  refine hkm.ker_bilinear_eq_zero hκ (fun U V ↦ g x (S.covDerivPhi U V x) (C x))
    (fun A₁ A₂ B ↦ by rw [covDerivPhi_add_left, map_add, add_apply])
    (fun A B₁ B₂ hB₁ hB₂ ↦ by rw [covDerivPhi_add_right hB₁ hB₂, map_add, add_apply])
    (fun {P Q} hP hQ hPη hQη hPh hQh ↦ ?_) hA hB hAη hBη
  have hCsplit := S.eq_projPlus_add_projMinus_add_η_smul_ξ κ x (C x)
  rw [hCη x, zero_smul, add_zero] at hCsplit
  rw [hCsplit, map_add,
    hblock3 hP hQ (S.contMDiff_projPlus_apply κ hC) hPη hQη (fun y ↦ S.η_projPlus hkm.1 κ y _)
      hPh hQh (Or.inl fun y ↦ hkm.hOp_projPlus hκ y _),
    hblock3 hP hQ (S.contMDiff_projMinus_apply κ hC) hPη hQη (fun y ↦ S.η_projMinus hkm.1 κ y _)
      hPh hQh (Or.inr fun y ↦ hkm.hOp_projMinus hκ y _), add_zero]

/-- On a `(κ, μ)`-contact pseudo-metric manifold with `εκ < 1`,
`(∇_X φ) Y = g(X + ε h X, Y) ξ - ε η(Y) (X + ε h X)` for all smooth vector fields `X, Y`. -/
theorem covDerivPhi_eq (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivPhi X Y x =
      g x (X x + S.eps • S.hOp x (X x)) (Y x) • S.ξ x -
        (S.eps * S.η x (Y x)) • (X x + S.eps • S.hOp x (X x)) := by
  refine eq_of_apply_eq g fun z ↦ ?_
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ z
  let X₀ := fun y ↦ X y - S.η y (X y) • S.ξ y
  let Y₀ := fun y ↦ Y y - S.η y (Y y) • S.ξ y
  let Z₀ := fun y ↦ Z y - S.η y (Z y) • S.ξ y
  have hX₀ : CMDiff ∞ (T% X₀) := smoothKer (S := S) hX
  have hY₀ : CMDiff ∞ (T% Y₀) := smoothKer (S := S) hY
  have hZ₀ : CMDiff ∞ (T% Z₀) := smoothKer (S := S) hZ
  have hZ₀η : ∀ y, S.η y (Z₀ y) = 0 := fun y ↦ by simp [Z₀]
  have hmain : g x (S.covDerivPhi X Y x) (Z₀ x) =
      -(S.eps * S.η x (Y x)) * g x (X x + S.eps • S.hOp x (X x)) (Z₀ x) := by
    have hηYξ : CMDiff ∞ (T% fun y ↦ S.η y (Y y) • S.ξ y) :=
      (S.contMDiff_η_apply hY).smul_section (smoothξ (S := S))
    conv_lhs =>
      rw [show Y = fun y ↦ Y₀ y + S.η y (Y y) • S.ξ y from funext fun y ↦ by simp [Y₀],
        covDerivPhi_add_right hY₀ hηYξ,
        covDerivPhi_smul_right (S.contMDiff_η_apply hY) (smoothξ (S := S)),
        covDerivPhi_ξ_right hkm.1 X x]
    have hXsplit : g x (S.covDerivPhi X Y₀ x) (Z₀ x) = 0 := by
      rw [show X = fun y ↦ X₀ y + S.η y (X y) • S.ξ y from funext fun y ↦ by simp [X₀],
        covDerivPhi_add_left, covDerivPhi_smul_left, S.covDerivPhi_ξ hkm.1 hY₀ x,
        smul_zero, add_zero]
      exact hkm.metric_covDerivPhi_ker_eq_zero hκ hX₀ hY₀ hZ₀ (fun y ↦ by simp [X₀])
        (fun y ↦ by simp [Y₀]) hZ₀η x
    simp only [map_add, map_smul, map_neg, add_apply, smul_apply, neg_apply, smul_eq_mul,
      hXsplit, zero_add, S.metric_ξ_left, hZ₀η x, mul_zero, add_zero]
    linear_combination S.η x (Y x) * g x (S.hOp x (X x)) (Z₀ x) * S.eps_mul_eps
  rw [show Z x = Z₀ x + S.η x (Z x) • S.ξ x by simp [Z₀], map_add, map_smul, smul_eq_mul,
    hmain, metric_covDerivPhi_ξ hkm.1 X hY x]
  simp only [map_sub, map_smul, map_add, sub_apply, smul_apply, add_apply, smul_eq_mul,
    S.metric_ξ_left, S.metric_ξ_right, hZ₀η x, S.η_ξ, S.η_hOp hkm.1]
  linear_combination (S.η x (X x) * S.η x (Y x) * S.η x (Z x)) * S.eps_mul_eps

private theorem covDeriv_mem_eigen (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    {U V : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hUη : ∀ y, S.η y (U y) = 0)
    (hUh : ∀ y, S.hOp y (U y) = (s * Real.sqrt (1 - S.eps * κ)) • U y)
    (hVη : ∀ y, S.η y (V y) = 0)
    (hVh : ∀ y, S.hOp y (V y) = (s * Real.sqrt (1 - S.eps * κ)) • V y)
    (x : M) :
    S.η x (g.leviCivitaConnection V x (U x)) = 0 ∧
      S.hOp x (g.leviCivitaConnection V x (U x)) =
        (s * Real.sqrt (1 - S.eps * κ)) • g.leviCivitaConnection V x (U x) := by
  let lam : ℝ := Real.sqrt (1 - S.eps * κ)
  have hlam : lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hslam : s * lam ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hlam
  have hη : S.η x (g.leviCivitaConnection V x (U x)) = 0 := by
    have hDη := S.covDerivEta_eq_apply_covDeriv_ξ U hV x
    rw [covDerivEta_def, show (fun y ↦ S.η y (V y)) = fun _ ↦ (0 : ℝ) from funext hVη,
      mvfderiv_const, zero_apply, S.covDeriv_ξ_eq hkm.1 x (U x), hUh x, map_smul, map_sub,
      sub_apply, map_smul, smul_apply, map_smul, smul_apply, smul_eq_mul, smul_eq_mul,
      g.apply_comm x (S.φ x (U x)) (V x),
      S.metric_eq_zero_of_hOp_eigen hkm.1 hslam (hVh x)
        (by rw [S.hOp_φ_eq_neg_φ_hOp hkm.1, hUh x, map_smul]; module)] at hDη
    linarith
  refine ⟨hη, eq_of_apply_eq g fun z ↦ ?_⟩
  have horth : ∀ w : TangentSpace I x, S.η x w = 0 → S.hOp x w = (-(s * lam)) • w →
      g x (g.leviCivitaConnection V x (U x)) w = 0 := fun w hwη hwh ↦ by
    obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
    rcases hs with rfl | rfl
    · let W : DPlusSec S lam :=
        ⟨fun y ↦ S.projPlus κ y (-S.φ y (Z y)),
          S.contMDiff_projPlus_apply κ (smoothφ (S := S) hZ).neg_section,
          fun y ↦ S.η_projPlus hkm.1 κ y _, fun y ↦ hkm.hOp_projPlus hκ y _⟩
      have hWx : W.pvec x = Z x := by
        dsimp only [DPlusSec.pvec, W]
        rw [projPlus_eq_self hκ (by simp)
          (by rw [map_neg, S.hOp_φ_eq_neg_φ_hOp hkm.1, hwh, map_smul]; module),
          map_neg, S.φ_apply_φ, hwη]; module
      rw [← hWx]
      exact (dplus_vanishing hkm hκ ⟨U, hU, hUη, by simpa using hUh⟩
        ⟨V, hV, hVη, by simpa using hVh⟩ W x).2.2.2.1
    · have hUh' : ∀ y, S.hOp y (U y) = (-lam) • U y := by simpa [neg_smul] using hUh
      have hVh' : ∀ y, S.hOp y (V y) = (-lam) • V y := by simpa [neg_smul] using hVh
      let W : DPlusSec S lam := ⟨fun y ↦ S.projPlus κ y (Z y), S.contMDiff_projPlus_apply κ hZ,
        fun y ↦ S.η_projPlus hkm.1 κ y _, fun y ↦ hkm.hOp_projPlus hκ y _⟩
      rw [← DPlusSec.ofMinus_pvec hkm.1 hU hUη hUh', ← DPlusSec.ofMinus_pvec hkm.1 hV hVη hVh',
        ← projPlus_eq_self hκ hwη (by simpa using hwh)]
      exact (dplus_vanishing hkm hκ (DPlusSec.ofMinus hkm.1 hV hVh')
        (DPlusSec.ofMinus hkm.1 hU hUh') W x).2.2.2.2.2
  have h1 : g x (S.hOp x (g.leviCivitaConnection V x (U x))) (S.projPlus κ x z) =
      s * lam * g x (g.leviCivitaConnection V x (U x)) (S.projPlus κ x z) := by
    rw [S.metric_hOp_comm hkm.1, hkm.hOp_projPlus hκ x z, map_smul, smul_eq_mul]
    rcases hs with rfl | rfl
    · ring
    · rw [horth _ (S.η_projPlus hkm.1 κ x z) (by simpa using hkm.hOp_projPlus hκ x z)]; ring
  have h2 : g x (S.hOp x (g.leviCivitaConnection V x (U x))) (S.projMinus κ x z) =
      s * lam * g x (g.leviCivitaConnection V x (U x)) (S.projMinus κ x z) := by
    rw [S.metric_hOp_comm hkm.1, hkm.hOp_projMinus hκ x z, map_smul, smul_eq_mul]
    rcases hs with rfl | rfl
    · rw [horth _ (S.η_projMinus hkm.1 κ x z) (by simpa [one_mul] using hkm.hOp_projMinus hκ x z)]
      ring
    · ring
  rw [S.eq_projPlus_add_projMinus_add_η_smul_ξ κ x z]
  simp only [map_add, map_smul, smul_apply, smul_eq_mul, h1, h2, S.metric_ξ_right, S.η_hOp hkm.1,
    hη, mul_zero]; rfl

/-- Total geodesicity of `𝒟_+`: for smooth sections `U, V` of `𝒟_+`, `∇_U V` lies in `𝒟_+`. -/
theorem covDeriv_mem_DPlus (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {U V : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hUη : ∀ y, S.η y (U y) = 0) (hUh : ∀ y, S.hOp y (U y) = Real.sqrt (1 - S.eps * κ) • U y)
    (hVη : ∀ y, S.η y (V y) = 0) (hVh : ∀ y, S.hOp y (V y) = Real.sqrt (1 - S.eps * κ) • V y)
    (x : M) :
    S.η x (g.leviCivitaConnection V x (U x)) = 0 ∧
      S.hOp x (g.leviCivitaConnection V x (U x)) =
        Real.sqrt (1 - S.eps * κ) • g.leviCivitaConnection V x (U x) := by
  simpa using hkm.covDeriv_mem_eigen hκ 1 (Or.inl rfl) hU hV hUη
    (by simpa using hUh) hVη (by simpa using hVh) x

/-- Total geodesicity of `𝒟_-`: for smooth sections `U, V` of `𝒟_-`, `∇_U V` lies in `𝒟_-`. -/
theorem covDeriv_mem_DMinus (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {U V : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hUη : ∀ y, S.η y (U y) = 0) (hUh : ∀ y, S.hOp y (U y) = (-Real.sqrt (1 - S.eps * κ)) • U y)
    (hVη : ∀ y, S.η y (V y) = 0) (hVh : ∀ y, S.hOp y (V y) = (-Real.sqrt (1 - S.eps * κ)) • V y)
    (x : M) :
    S.η x (g.leviCivitaConnection V x (U x)) = 0 ∧
      S.hOp x (g.leviCivitaConnection V x (U x)) =
        (-Real.sqrt (1 - S.eps * κ)) • g.leviCivitaConnection V x (U x) := by
  simpa [neg_smul] using hkm.covDeriv_mem_eigen hκ (-1) (Or.inr rfl) hU hV hUη
    (by simpa [neg_smul] using hUh) hVη (by simpa [neg_smul] using hVh) x

/-- Involutivity of `𝒟_+`: the Lie bracket of smooth `𝒟_+`-sections lies in `𝒟_+`. -/
theorem mlieBracket_mem_DPlus (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {U V : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hUη : ∀ y, S.η y (U y) = 0) (hUh : ∀ y, S.hOp y (U y) = Real.sqrt (1 - S.eps * κ) • U y)
    (hVη : ∀ y, S.η y (V y) = 0) (hVh : ∀ y, S.hOp y (V y) = Real.sqrt (1 - S.eps * κ) • V y)
    (x : M) :
    S.η x (mlieBracket I U V x) = 0 ∧
      S.hOp x (mlieBracket I U V x) = Real.sqrt (1 - S.eps * κ) • mlieBracket I U V x := by
  obtain ⟨h1η, h1h⟩ := hkm.covDeriv_mem_DPlus hκ hU hV hUη hUh hVη hVh x
  obtain ⟨h2η, h2h⟩ := hkm.covDeriv_mem_DPlus hκ hV hU hVη hVh hUη hUh x
  rw [← torsion_free g (mdOf hU x) (mdOf hV x), map_sub, map_sub, h1η, h2η, h1h, h2h]
  exact ⟨sub_self 0, by module⟩

/-- Involutivity of `𝒟_-`: the Lie bracket of smooth `𝒟_-`-sections lies in `𝒟_-`. -/
theorem mlieBracket_mem_DMinus (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {U V : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) (hV : CMDiff ∞ (T% V))
    (hUη : ∀ y, S.η y (U y) = 0) (hUh : ∀ y, S.hOp y (U y) = (-Real.sqrt (1 - S.eps * κ)) • U y)
    (hVη : ∀ y, S.η y (V y) = 0) (hVh : ∀ y, S.hOp y (V y) = (-Real.sqrt (1 - S.eps * κ)) • V y)
    (x : M) :
    S.η x (mlieBracket I U V x) = 0 ∧
      S.hOp x (mlieBracket I U V x) = (-Real.sqrt (1 - S.eps * κ)) • mlieBracket I U V x := by
  obtain ⟨h1η, h1h⟩ := hkm.covDeriv_mem_DMinus hκ hU hV hUη hUh hVη hVh x
  obtain ⟨h2η, h2h⟩ := hkm.covDeriv_mem_DMinus hκ hV hU hVη hVh hUη hUh x
  rw [← torsion_free g (mdOf hU x) (mdOf hV x), map_sub, map_sub, h1η, h2η, h1h, h2h]
  exact ⟨sub_self 0, by module⟩

private theorem curvatureTensor_eigen_eq_zero (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    (hκ : S.eps * κ < 1) (s : ℝ) (hs : s = 1 ∨ s = -1)
    {x : M} {u v w z : TangentSpace I x}
    (huη : S.η x u = 0) (huh : S.hOp x u = (s * Real.sqrt (1 - S.eps * κ)) • u)
    (hvη : S.η x v = 0) (hvh : S.hOp x v = (s * Real.sqrt (1 - S.eps * κ)) • v)
    (hwη : S.η x w = 0) (hwh : S.hOp x w = (s * Real.sqrt (1 - S.eps * κ)) • w)
    (hzh : S.hOp x z = (-(s * Real.sqrt (1 - S.eps * κ))) • z) :
    g x (g.leviCivitaConnection.curvatureTensor x u v w) z = 0 := by
  let lam : ℝ := Real.sqrt (1 - S.eps * κ)
  have hslam : s * lam ≠ 0 := mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num)
    (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))
  obtain ⟨U₀, hU₀, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V₀, hV₀, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨W₀, hW₀, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  let P := fun y a ↦ if s = 1 then S.projPlus κ y a else S.projMinus κ y a
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  have hP : ∀ (A₀ : Π y : M, TangentSpace I y), CMDiff ∞ (T% A₀) →
      CMDiff ∞ (T% fun y ↦ P y (A₀ y)) ∧ (∀ y, S.η y (P y (A₀ y)) = 0) ∧
      (∀ y, S.hOp y (P y (A₀ y)) = (s * lam) • P y (A₀ y)) := fun A₀ hA₀ ↦ by
    rcases hs with rfl | rfl
    · simpa [P] using ⟨S.contMDiff_projPlus_apply κ hA₀, fun y ↦ S.η_projPlus hkm.1 κ y _,
        fun y ↦ hkm.hOp_projPlus hκ y _⟩
    · refine ⟨by simpa [P, hne] using S.contMDiff_projMinus_apply κ hA₀,
        fun y ↦ by simpa [P, hne] using S.η_projMinus hkm.1 κ y (A₀ y),
        fun y ↦ by simpa [P, hne, neg_smul] using hkm.hOp_projMinus hκ y (A₀ y)⟩
  have hPself : ∀ {a : TangentSpace I x}, S.η x a = 0 → S.hOp x a = (s * lam) • a → P x a = a := by
    intro a haη hah; rcases hs with rfl | rfl
    · simpa [P] using projPlus_eq_self hκ haη (by simpa using hah)
    · simpa [P, hne] using projMinus_eq_self hκ haη (by simpa [neg_smul] using hah)
  obtain ⟨hU, hUη, hUh⟩ := hP U₀ hU₀; obtain ⟨hV, hVη, hVh⟩ := hP V₀ hV₀
  obtain ⟨hW, hWη, hWh⟩ := hP W₀ hW₀
  have hVW := fun y ↦ hkm.covDeriv_mem_eigen hκ s hs hV hW hVη hVh hWη hWh y
  have hUW := fun y ↦ hkm.covDeriv_mem_eigen hκ s hs hU hW hUη hUh hWη hWh y
  have hbr : ∀ y, S.η y (mlieBracket I (fun z ↦ P z (U₀ z)) (fun z ↦ P z (V₀ z)) y) = 0 ∧
      S.hOp y (mlieBracket I (fun z ↦ P z (U₀ z)) (fun z ↦ P z (V₀ z)) y) =
        (s * lam) • mlieBracket I (fun z ↦ P z (U₀ z)) (fun z ↦ P z (V₀ z)) y := fun y ↦ by
    obtain ⟨h1η, h1h⟩ := hkm.covDeriv_mem_eigen hκ s hs hU hV hUη hUh hVη hVh y
    obtain ⟨h2η, h2h⟩ := hkm.covDeriv_mem_eigen hκ s hs hV hU hVη hVh hUη hUh y
    rw [← torsion_free g (mdOf hU y) (mdOf hV y), map_sub, map_sub, h1η, h2η, h1h, h2h]
    exact ⟨sub_self 0, by module⟩
  have h1 := hkm.covDeriv_mem_eigen hκ s hs hU (g.leviCivitaConnection.contMDiff_apply hV hW)
    hUη hUh (fun y ↦ (hVW y).1) (fun y ↦ (hVW y).2) x
  have h2 := hkm.covDeriv_mem_eigen hκ s hs hV (g.leviCivitaConnection.contMDiff_apply hU hW)
    hVη hVh (fun y ↦ (hUW y).1) (fun y ↦ (hUW y).2) x
  have h3 := hkm.covDeriv_mem_eigen hκ s hs (contMDiff_mlieBracket hU hV) hW
    (fun y ↦ (hbr y).1) (fun y ↦ (hbr y).2) hWη hWh x
  rw [← hPself huη huh, ← hPself hvη hvh, ← hPself hwη hwh,
    g.leviCivitaConnection.curvatureTensor_apply x hU hV hW,
    g.leviCivitaConnection.curvatureOperator_apply, map_sub, map_sub, sub_apply, sub_apply,
    S.metric_eq_zero_of_hOp_eigen hkm.1 hslam h1.2 hzh,
    S.metric_eq_zero_of_hOp_eigen hkm.1 hslam h2.2 hzh,
    S.metric_eq_zero_of_hOp_eigen hkm.1 hslam h3.2 hzh]; ring

/-- Mixed-eigenbundle curvature vanishing: for `u, v, w ∈ 𝒟_+` and `z ∈ 𝒟_-`,
`g(R(u, v) w, z) = 0`. -/
theorem curvatureTensor_DPlus_DMinus_eq_zero (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    (hκ : S.eps * κ < 1) {x : M} {u v w z : TangentSpace I x}
    (huη : S.η x u = 0) (huh : S.hOp x u = Real.sqrt (1 - S.eps * κ) • u)
    (hvη : S.η x v = 0) (hvh : S.hOp x v = Real.sqrt (1 - S.eps * κ) • v)
    (hwη : S.η x w = 0) (hwh : S.hOp x w = Real.sqrt (1 - S.eps * κ) • w)
    (hzh : S.hOp x z = (-Real.sqrt (1 - S.eps * κ)) • z) :
    g x (g.leviCivitaConnection.curvatureTensor x u v w) z = 0 :=
  hkm.curvatureTensor_eigen_eq_zero hκ 1 (Or.inl rfl) huη (by simpa using huh) hvη
    (by simpa using hvh) hwη (by simpa using hwh) (by simpa using hzh)

/-- Mixed-eigenbundle curvature vanishing: for `u, v, w ∈ 𝒟_-` and `z ∈ 𝒟_+`,
`g(R(u, v) w, z) = 0`. -/
theorem curvatureTensor_DMinus_DPlus_eq_zero (hkm : S.IsKappaMuContactPseudoMetric κ μ)
    (hκ : S.eps * κ < 1) {x : M} {u v w z : TangentSpace I x}
    (huη : S.η x u = 0) (huh : S.hOp x u = (-Real.sqrt (1 - S.eps * κ)) • u)
    (hvη : S.η x v = 0) (hvh : S.hOp x v = (-Real.sqrt (1 - S.eps * κ)) • v)
    (hwη : S.η x w = 0) (hwh : S.hOp x w = (-Real.sqrt (1 - S.eps * κ)) • w)
    (hzh : S.hOp x z = Real.sqrt (1 - S.eps * κ) • z) :
    g x (g.leviCivitaConnection.curvatureTensor x u v w) z = 0 :=
  hkm.curvatureTensor_eigen_eq_zero hκ (-1) (Or.inr rfl) huη (by simpa [neg_smul] using huh) hvη
    (by simpa [neg_smul] using hvh) hwη (by simpa [neg_smul] using hwh) (by simpa using hzh)

private theorem covDerivHOp_add_left (X₁ X₂ Y : Π x : M, TangentSpace I x) (x : M) :
    S.covDerivHOp (fun y ↦ X₁ y + X₂ y) Y x = S.covDerivHOp X₁ Y x + S.covDerivHOp X₂ Y x := by
  simp only [covDerivHOp_def, map_add]; abel

private theorem covDerivHOp_smul_left (f : M → ℝ) (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.covDerivHOp (fun y ↦ f y • X y) Y x = f x • S.covDerivHOp X Y x := by
  simp only [covDerivHOp_def, map_smul, smul_sub]

private theorem covDerivHOp_add_right {X Y₁ Y₂ : Π x : M, TangentSpace I x}
    (hY₁ : CMDiff ∞ (T% Y₁)) (hY₂ : CMDiff ∞ (T% Y₂)) (x : M) :
    S.covDerivHOp X (fun y ↦ Y₁ y + Y₂ y) x = S.covDerivHOp X Y₁ x + S.covDerivHOp X Y₂ x :=
  covDerivTensor_add_right g S.hOp (mdOf hY₁ x) (mdOf hY₂ x)
    (S.mdifferentiableAt_hOp_apply (mdOf hY₁ x)) (S.mdifferentiableAt_hOp_apply (mdOf hY₂ x)) (X x)

private theorem covDerivHOp_smul_right {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {X Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivHOp X (fun y ↦ f y • Y y) x = f x • S.covDerivHOp X Y x :=
  covDerivTensor_smul_right g S.hOp (hf.contMDiffAt.mdifferentiableAt (by simp)) (mdOf hY x)
    (S.mdifferentiableAt_hOp_apply (mdOf hY x)) (X x)

/-- Exact covariant derivative `(∇_X h) Y` on a `(κ, μ)`-contact pseudo-metric manifold with
`εκ < 1`. -/
theorem covDerivHOp_eq (hkm : S.IsKappaMuContactPseudoMetric κ μ) (hκ : S.eps * κ < 1)
    {X Y : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.covDerivHOp X Y x =
      ((S.eps - κ) * g x (X x) (S.φ x (Y x)) + g x (S.hOp x (X x)) (S.φ x (Y x))) • S.ξ x +
        S.η x (Y x) • ((S.eps * κ - 1) • S.φ x (X x) - S.eps • S.φ x (S.hOp x (X x))) -
        (S.eps * μ * S.η x (X x)) • S.φ x (S.hOp x (Y x)) := by
  let lam : ℝ := Real.sqrt (1 - S.eps * κ)
  have hsq : lam ^ 2 = 1 - S.eps * κ := Real.sq_sqrt (by linarith)
  have hξ_right : S.covDerivHOp X S.ξ x =
      (S.eps * κ - 1) • S.φ x (X x) - S.eps • S.φ x (S.hOp x (X x)) := by
    rw [covDerivHOp_def, show (fun y ↦ S.hOp y (S.ξ y)) = 0 from funext S.hOp_ξ,
      g.leviCivitaConnection.zero, Pi.zero_apply, zero_apply, zero_sub,
      S.covDeriv_ξ_eq hkm.1 x (X x), map_sub, map_smul, S.hOp_φ_eq_neg_φ_hOp hkm.1,
      S.hOp_φ_eq_neg_φ_hOp hkm.1, hkm.hOp_sq x (X x), map_smul, S.φ_apply_φ, S.η_φ]; module
  have hblock : ∀ {P Q : Π y : M, TangentSpace I y}, CMDiff ∞ (T% P) → CMDiff ∞ (T% Q) →
      (∀ y, S.η y (P y) = 0) → (∀ y, S.η y (Q y) = 0) →
      ((∀ y, S.hOp y (P y) = lam • P y) ∨ (∀ y, S.hOp y (P y) = (-lam) • P y)) →
      ((∀ y, S.hOp y (Q y) = lam • Q y) ∨ (∀ y, S.hOp y (Q y) = (-lam) • Q y)) →
      S.covDerivHOp P Q x =
        ((S.eps - κ) * g x (P x) (S.φ x (Q x)) + g x (S.hOp x (P x)) (S.φ x (Q x))) • S.ξ x := by
    intro P Q hP hQ hPη hQη hPh hQh
    have hlam : lam ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    rcases hPh with hPp | hPm <;> rcases hQh with hQp | hQm
    · rw [covDerivHOp_def, show (fun y ↦ S.hOp y (Q y)) = fun y ↦ lam • Q y from funext hQp,
        cov_const_smul g lam (mdOf hQ x), (hkm.covDeriv_mem_DPlus hκ hP hQ hPη hPp hQη hQp x).2,
        sub_self, hPp x, map_smul, smul_apply, smul_eq_mul,
        S.metric_eq_zero_of_hOp_eigen hkm.1 hlam (hPp x)
          (by rw [S.hOp_φ_eq_neg_φ_hOp hkm.1, hQp x, map_smul]; module)]; simp
    · let V := DPlusSec.ofMinus hkm.1 hQ hQm
      have hPV := hkm.covDeriv_mem_DPlus hκ hP V.smooth hPη hPp V.ker V.eigen x
      have hc := hkm.covDerivPhi_eq hκ hP V.smooth x
      rw [covDerivPhi_def, DPlusSec.ofMinus_pvec hkm.1 hQ hQη hQm, V.ker x, mul_zero, zero_smul,
        sub_zero, hPp x] at hc
      have hcovQ : g.leviCivitaConnection Q x (P x) =
          S.φ x (g.leviCivitaConnection V.vec x (P x)) +
            ((1 + S.eps * lam) * g x (P x) (V.vec x)) • S.ξ x := by
        rw [show g.leviCivitaConnection Q x (P x) =
          (g.leviCivitaConnection Q x (P x) - S.φ x (g.leviCivitaConnection V.vec x (P x))) +
            S.φ x (g.leviCivitaConnection V.vec x (P x)) by abel, hc]
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; module
      rw [covDerivHOp_def, show (fun y ↦ S.hOp y (Q y)) = fun y ↦ (-lam) • Q y from funext hQm,
        cov_const_smul g (-lam) (mdOf hQ x), hcovQ, map_add, map_smul, S.hOp_φ_eq_neg_φ_hOp hkm.1,
        hPV.2, S.hOp_ξ, smul_zero, add_zero, map_smul, hPp x, map_smul, smul_apply, smul_eq_mul,
        show g x (P x) (S.φ x (Q x)) = -g x (P x) (V.vec x) by simp [V, DPlusSec.ofMinus]]
      have hcoeff : (-lam) * ((1 + S.eps * lam) * g x (P x) (V.vec x)) =
          (S.eps - κ) * -g x (P x) (V.vec x) + lam * -g x (P x) (V.vec x) := by
        linear_combination (-S.eps * g x (P x) (V.vec x)) * hsq +
          (κ * g x (P x) (V.vec x)) * S.eps_mul_eps
      calc _ = ((-lam) * ((1 + S.eps * lam) * g x (P x) (V.vec x))) • S.ξ x := by module
        _ = _ := by rw [hcoeff]
    · let W := fun y ↦ S.φ y (Q y)
      have hW : CMDiff ∞ (T% W) := smoothφ (S := S) hQ
      have hPW := hkm.covDeriv_mem_DMinus hκ hP hW hPη hPm (fun y ↦ S.η_φ y _)
        (fun y ↦ by dsimp only [W]; rw [S.hOp_φ_eq_neg_φ_hOp hkm.1, hQp y, map_smul]; module) x
      have hc := hkm.covDerivPhi_eq hκ hP hW x
      rw [covDerivPhi_def, show (fun y ↦ S.φ y (W y)) = fun y ↦ (-1 : ℝ) • Q y from
        funext fun y ↦ by simp [W, S.φ_apply_φ, hQη y],
        cov_const_smul g (-1) (mdOf hQ x), S.η_φ, mul_zero, zero_smul, sub_zero, hPm x] at hc
      simp only [neg_one_smul, map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at hc
      have hcovQ : g.leviCivitaConnection Q x (P x) =
          -S.φ x (g.leviCivitaConnection W x (P x)) -
            ((1 - S.eps * lam) * g x (P x) (W x)) • S.ξ x := by
        calc _ = -(-g.leviCivitaConnection Q x (P x) - S.φ x (g.leviCivitaConnection W x (P x))) -
              S.φ x (g.leviCivitaConnection W x (P x)) := by abel
          _ = _ := by rw [hc]; module
      rw [covDerivHOp_def, show (fun y ↦ S.hOp y (Q y)) = fun y ↦ lam • Q y from funext hQp,
        cov_const_smul g lam (mdOf hQ x), hcovQ, map_sub, map_neg, map_smul,
        S.hOp_φ_eq_neg_φ_hOp hkm.1, hPW.2, S.hOp_ξ, smul_zero, sub_zero, map_smul, hPm x,
        map_smul, smul_apply, smul_eq_mul]
      have hcoeff : -(lam * ((1 - S.eps * lam) * g x (P x) (W x))) =
          (S.eps - κ) * g x (P x) (W x) + -lam * g x (P x) (W x) := by
        linear_combination (S.eps * g x (P x) (W x)) * hsq -
          (κ * g x (P x) (W x)) * S.eps_mul_eps
      calc _ = (-(lam * ((1 - S.eps * lam) * g x (P x) (W x)))) • S.ξ x := by module
        _ = _ := by rw [hcoeff]
    · rw [covDerivHOp_def, show (fun y ↦ S.hOp y (Q y)) = fun y ↦ (-lam) • Q y from funext hQm,
        cov_const_smul g (-lam) (mdOf hQ x), (hkm.covDeriv_mem_DMinus hκ hP hQ hPη hPm hQη hQm x).2,
        sub_self, hPm x, map_smul, smul_apply, smul_eq_mul, g.apply_comm x (P x) (S.φ x (Q x)),
        S.metric_eq_zero_of_hOp_eigen hkm.1 hlam
          (by rw [S.hOp_φ_eq_neg_φ_hOp hkm.1, hQm x, map_smul]; module) (hPm x)]; simp
  let X₀ := fun y ↦ X y - S.η y (X y) • S.ξ y
  let Y₀ := fun y ↦ Y y - S.η y (Y y) • S.ξ y
  have hX₀ : CMDiff ∞ (T% X₀) := smoothKer (S := S) hX
  have hY₀ : CMDiff ∞ (T% Y₀) := smoothKer (S := S) hY
  have hker : S.covDerivHOp X₀ Y₀ x =
      ((S.eps - κ) * g x (X₀ x) (S.φ x (Y₀ x)) + g x (S.hOp x (X₀ x)) (S.φ x (Y₀ x))) • S.ξ x := by
    refine eq_of_apply_eq g fun z ↦ ?_
    have hk := hkm.ker_bilinear_eq_zero hκ
      (F := fun A B ↦ g x (S.covDerivHOp A B x -
        ((S.eps - κ) * g x (A x) (S.φ x (B x)) + g x (S.hOp x (A x)) (S.φ x (B x))) • S.ξ x) z)
      (fun A₁ A₂ B ↦ by
        rw [covDerivHOp_add_left]
        simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul]; ring)
      (fun A B₁ B₂ hB₁ hB₂ ↦ by
        rw [covDerivHOp_add_right hB₁ hB₂]
        simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul]; ring)
      (fun {P Q} hP hQ hPη hQη hPh hQh ↦ by
        rw [hblock hP hQ hPη hQη hPh hQh, sub_self, map_zero, zero_apply])
      hX₀ hY₀ (fun y ↦ by simp [X₀]) (fun y ↦ by simp [Y₀])
    simpa [map_sub, sub_apply, sub_eq_zero] using hk
  have hηYξ : CMDiff ∞ (T% fun y ↦ S.η y (Y y) • S.ξ y) :=
    (S.contMDiff_η_apply hY).smul_section (smoothξ (S := S))
  conv_lhs =>
    rw [show Y = fun y ↦ Y₀ y + S.η y (Y y) • S.ξ y from funext fun y ↦ by simp [Y₀],
      covDerivHOp_add_right hY₀ hηYξ,
      covDerivHOp_smul_right (S.contMDiff_η_apply hY) (smoothξ (S := S)), hξ_right]
  rw [show S.covDerivHOp X Y₀ x = S.covDerivHOp X₀ Y₀ x + S.η x (X x) • S.covDerivHOp S.ξ Y₀ x by
      conv_lhs => rw [show X = fun y ↦ X₀ y + S.η y (X y) • S.ξ y from funext fun y ↦ by simp [X₀]]
      rw [covDerivHOp_add_left, covDerivHOp_smul_left],
    hker, hkm.covDerivHOp_ξ hY₀ x]
  simp only [X₀, Y₀, map_sub, map_smul, S.φ_ξ, S.hOp_ξ, smul_zero, sub_zero, sub_apply, smul_apply,
    S.metric_ξ_left, S.η_φ, mul_zero]; module

end BasicIdentities

end IsKappaMuContactPseudoMetric

end AlmostContactPseudoMetricStructure

end

end Papers.arxiv_2103_05052

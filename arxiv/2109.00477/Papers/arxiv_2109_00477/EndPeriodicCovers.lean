module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christopher L Duston, "Metrics on End-Periodic Manifolds as Models for Dark Matter",
arXiv:2109.00477 (v1), https://arxiv.org/abs/2109.00477.
Original paper copyright (c) 2021 Christopher L Duston, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Geometry.Lorentzian.ProductSpacetime
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Geometry.Diffeomorphism.Group

import PaperLib.Geometry.Lorentzian.OpenSpacetime
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Topology.Circle.Metric

/-!
# End-Periodic Smooth Covers, End-Only Manifolds, and Deck-Group Pullbacks

Formalization of the end-periodic manifold covering construction and deck-group metric pullbacks
from Sections 2 and 3 of Christopher L Duston, *Metrics on End-Periodic Manifolds as Models for
Dark Matter* (`arXiv:2109.00477v1`):

* **Smooth end-periodic covers (`EndPeriodicCover`)**: a smooth covering local diffeomorphism
  `proj : C^∞⟮Itilde, Ytilde; I, Y⟯` (`IsCoveringMap proj` and
  `IsLocalDiffeomorph Itilde I ∞ proj`, excluding critical points) together with a deck
  diffeomorphism `deckShift : Ytilde ≃ₘ⟮Itilde, Itilde⟯ Ytilde` acting freely as `ℤ`
  (`(deckShift ^ n) x ≠ x` for `n ≠ 0`) and satisfying `proj (deckShift x) = proj x`.
* **End-only periodic manifolds (`EndPeriodicManifold`)**: an ambient smooth manifold `M` with an
  open end `endRegion : Opens M` diffeomorphic via `endDiffeomorph` to a shift-invariant open end
  `coverEnd : Opens Ytilde` of an `EndPeriodicCover`, supporting `endShift : endRegion → endRegion`
  and pullback of periodic Lorentzian metrics (`endPeriodicMetric`).
* **Deck-group metric pullbacks (`EndPeriodicCover.deckPullbackMetric`)**: pulling back a smooth
  nondegenerate metric `g` along integer iterates `deckShift ^ n` (`n : ℤ`), proving the group law,
  invariance of pulled-back base metrics, and preservation of Lorentzian signature `(d, 1)`.
* **Concrete 4D cylinder instantiation (`cylinderEndPeriodicCover`,
  `cylinderEndPeriodicManifold`)**: covering `Circle × EuclideanSpace ℝ (Fin 3)` by
  `ℝ × EuclideanSpace ℝ (Fin 3)`, carrying the 4D Lorentzian Minkowski metric
  `cylinderMinkowskiMetric`, the globally non-periodic exponentially warped metric
  `cylinderWarpedLorentzMetric`, and the smooth end-only periodic Lorentzian metric
  `cylinderEndOnlyPeriodicMetric` (equal to Minkowski on `0 ≤ t`, hence end-periodic, while
  failing global periodicity at `t = -1`).

## Main declarations

* `Papers.arxiv_2109_00477.contMDiffMetric_pullbackDiffeomorph_refl`,
  `Papers.arxiv_2109_00477.contMDiffMetric_pullbackDiffeomorph_trans`,
  `Papers.arxiv_2109_00477.contMDiffMetric_conformalRescale`,
  `Papers.arxiv_2109_00477.isLorentzianMetric_conformalRescale`
* `Papers.arxiv_2109_00477.EndPeriodicCover`,
  `Papers.arxiv_2109_00477.EndPeriodicCover.deckShift_ne_self`,
  `Papers.arxiv_2109_00477.EndPeriodicCover.deckShift_zpow_injective`,
  `Papers.arxiv_2109_00477.EndPeriodicCover.infinite_totalSpace`,
  `Papers.arxiv_2109_00477.EndPeriodicCover.isInvertible_mfderiv_proj`,
  `Papers.arxiv_2109_00477.EndPeriodicCover.deckPullbackMetric`,
  `Papers.arxiv_2109_00477.EndPeriodicCover.isLorentzianMetric_deckPullbackMetric`,
  `Papers.arxiv_2109_00477.EndPeriodicCover.deckPullbackMetric_eq_self_of_proj`
* `Papers.arxiv_2109_00477.EndPeriodicManifold`,
  `Papers.arxiv_2109_00477.EndPeriodicManifold.endShift`,
  `Papers.arxiv_2109_00477.EndPeriodicManifold.contMDiff_endShift`,
  `Papers.arxiv_2109_00477.EndPeriodicManifold.proj_endShift`,
  `Papers.arxiv_2109_00477.EndPeriodicManifold.endPeriodicMetric`,
  `Papers.arxiv_2109_00477.EndPeriodicManifold.isLorentzianMetric_endPeriodicMetric`,
  `Papers.arxiv_2109_00477.EndPeriodicManifold.endPeriodicMetric_endShift_apply`
* `Papers.arxiv_2109_00477.cylinderEndPeriodicCover`,
  `Papers.arxiv_2109_00477.isCoveringMap_cylinderEndPeriodicCover_proj`,
  `Papers.arxiv_2109_00477.cylinderEndPeriodicManifold`,
  `Papers.arxiv_2109_00477.cylinderMinkowskiMetric`,
  `Papers.arxiv_2109_00477.isLorentzianMetric_cylinderMinkowskiMetric`,
  `Papers.arxiv_2109_00477.cylinderWarpedLorentzMetric`,
  `Papers.arxiv_2109_00477.cylinderWarpedLorentzMetric_deckPullback_ne`,
  `Papers.arxiv_2109_00477.cylinderEndOnlyPeriodicMetric`,
  `Papers.arxiv_2109_00477.isLorentzianMetric_cylinderEndOnlyPeriodicMetric`,
  `Papers.arxiv_2109_00477.cylinderEndOnlyPeriodicMetric_eq_minkowski_of_nonneg`,
  `Papers.arxiv_2109_00477.cylinderEndOnlyPeriodicMetric_deckPullback_eq_of_nonneg`,
  `Papers.arxiv_2109_00477.cylinderEndOnlyPeriodicMetric_deckPullback_ne`

## Source correspondence

Corresponds to Section 2 (``, L66–70) and Section 3 (``,
L85–88) of `MetricsonEndPeriodicManifolds.tex`
(`arXiv:2109.00477v1`).

## Source discrepancies

None.
-/

public section

namespace Papers.arxiv_2109_00477

open Bundle FiberBundle Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal Real

/-! ### 1. Functoriality and Conformal Rescaling of Smooth Nondegenerate Metrics -/

section MetricOperations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {X' : Type*} [TopologicalSpace X'] [ChartedSpace H' X'] [IsManifold I' ∞ X']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {X'' : Type*} [TopologicalSpace X''] [ChartedSpace H'' X''] [IsManifold I'' ∞ X'']

/-- Pulling back a smooth nondegenerate metric along the identity diffeomorphism returns the
original metric. -/
@[simp]
theorem contMDiffMetric_pullbackDiffeomorph_refl
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := X)) :
    g.pullbackDiffeomorph (Diffeomorph.refl I X ∞) = g := by
  ext x v w
  simp only [TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    Diffeomorph.coe_refl, id_eq, mfderiv_id]
  rfl

/-- Pulling back a smooth nondegenerate metric along a composition of diffeomorphisms equals
iterated pullback. -/
theorem contMDiffMetric_pullbackDiffeomorph_trans
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I'') (M := X''))
    (Φ₁ : X ≃ₘ⟮I, I'⟯ X') (Φ₂ : X' ≃ₘ⟮I', I''⟯ X'') :
    (g.pullbackDiffeomorph Φ₂).pullbackDiffeomorph Φ₁ =
      g.pullbackDiffeomorph (Φ₁.trans Φ₂) := by
  ext x v w
  have h₁ : MDiffAt Φ₁ x := (Φ₁.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
  have h₂ : MDiffAt Φ₂ (Φ₁ x) := (Φ₂.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
  have hv : mfderiv I I'' (Φ₁.trans Φ₂) x v =
      mfderiv I' I'' Φ₂ (Φ₁ x) (mfderiv I I' Φ₁ x v) :=
    mfderiv_comp_apply x h₂ h₁ v
  have hw : mfderiv I I'' (Φ₁.trans Φ₂) x w =
      mfderiv I' I'' Φ₂ (Φ₁ x) (mfderiv I I' Φ₁ x w) :=
    mfderiv_comp_apply x h₂ h₁ w
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply, hv, hw]
  rfl

/-- Positive conformal rescaling `φ • g` of a smooth symmetric nondegenerate metric `g` by a
smooth strictly positive scalar function `φ : X → ℝ`. -/
noncomputable def contMDiffMetric_conformalRescale
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := X))
    (φ : X → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := X) where
  toContMDiffSection :=
    { toFun := fun x ↦ φ x • g x
      contMDiff_toFun := fun x₀ ↦ by
        rw [contMDiffAt_section_iff]
        have hg := g.contMDiff x₀
        rw [contMDiffAt_section_iff] at hg
        refine ((hφ x₀).smul hg).congr_of_eventuallyEq ?_
        filter_upwards with x
        ext v w
        simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
          ContinuousLinearMap.comp_apply, map_smul, Pi.smul_apply', smul_apply, smul_eq_mul] }
  symm x := ⟨fun v w ↦ by change φ x * g x v w = φ x * g x w v; rw [g.apply_comm]⟩
  nondegenerate x := by
    have hne : φ x ≠ 0 := (hφ_pos x).ne'
    refine ⟨fun v hv ↦ (g.nondegenerate x).1 v fun w ↦ ?_,
      fun w hw ↦ (g.nondegenerate x).2 w fun v ↦ ?_⟩
    · exact mul_eq_zero.mp (hv w) |>.resolve_left hne
    · exact mul_eq_zero.mp (hw v) |>.resolve_left hne

/-- Pointwise evaluation of `contMDiffMetric_conformalRescale`. -/
@[simp, grind =]
theorem contMDiffMetric_conformalRescale_apply
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := X))
    (φ : X → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x)
    (x : X) (v w : TangentSpace I x) :
    contMDiffMetric_conformalRescale g φ hφ hφ_pos x v w = φ x * g x v w := by
  change (φ x • g x) v w = φ x * g x v w
  simp

/-- Positive conformal rescaling preserves Lorentzian signature `(d, 1)`. -/
theorem isLorentzianMetric_conformalRescale
    {d : ℕ} {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : TauCeti.Manifold.IsLorentzianMetric d g)
    (φ : X → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφ_pos : ∀ x, 0 < φ x) :
    TauCeti.Manifold.IsLorentzianMetric d (contMDiffMetric_conformalRescale g φ hφ hφ_pos) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff] at hg ⊢
  intro x
  have hq : (contMDiffMetric_conformalRescale g φ hφ hφ_pos x).toBilinForm.toQuadraticMap =
      φ x • (g x).toBilinForm.toQuadraticMap := by
    ext v; simp [LinearMap.BilinMap.toQuadraticMap_apply]
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst, hq,
      QuadraticForm.sigPos_smul_of_pos _ (hφ_pos x),
      ← TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst, hg x]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd, hq,
      QuadraticForm.sigNeg_smul_of_pos _ (hφ_pos x),
      ← TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd, hg x]

end MetricOperations

/-! ### 2. End-Periodic Smooth Covers and Deck-Group Metric Pullbacks -/

section Cover

variable {Etilde : Type*} [NormedAddCommGroup Etilde] [NormedSpace ℝ Etilde]
  {Htilde : Type*} [TopologicalSpace Htilde] (Itilde : ModelWithCorners ℝ Etilde Htilde)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (Ytilde Y : Type*) [TopologicalSpace Ytilde] [ChartedSpace Htilde Ytilde]
  [TopologicalSpace Y] [ChartedSpace H Y]

/-- An **end-periodic smooth cover** modeling a covering space `Ytilde` over a compactified
building block `Y = W / i`: a smooth covering local diffeomorphism
`proj : C^∞⟮Itilde, Ytilde; I, Y⟯` (`IsCoveringMap proj` and
`IsLocalDiffeomorph Itilde I ∞ proj`, ruling out critical points) together with a deck
transformation diffeomorphism `deckShift : Ytilde ≃ₘ⟮Itilde, Itilde⟯ Ytilde` acting freely as `ℤ`
(`(deckShift ^ n) x ≠ x` for all `n ≠ 0`) and satisfying `proj (deckShift x) = proj x`. -/
@[ext]
structure EndPeriodicCover where
  /-- The smooth covering projection `π : Ytilde → Y`. -/
  proj : C^∞⟮Itilde, Ytilde; I, Y⟯
  /-- Topological covering-map property of `proj`. -/
  isCoveringMap_proj : IsCoveringMap proj
  /-- Local diffeomorphism property of `proj` (eliminating critical points). -/
  isLocalDiffeomorph_proj : IsLocalDiffeomorph Itilde I ∞ proj
  /-- The deck transformation diffeomorphism `T : Ytilde ≃ₘ⟮Itilde, Itilde⟯ Ytilde`. -/
  deckShift : Ytilde ≃ₘ⟮Itilde, Itilde⟯ Ytilde
  /-- Free `ℤ`-action of `deckShift`: `(T ^ n) x ≠ x` for every nonzero `n : ℤ`. -/
  deckShift_zpow_ne_self : ∀ {n : ℤ}, n ≠ 0 → ∀ x : Ytilde, (deckShift ^ n) x ≠ x
  /-- Invariance of the covering projection under `deckShift`: `π (T x) = π x`. -/
  proj_deckShift : ∀ x : Ytilde, proj (deckShift x) = proj x

namespace EndPeriodicCover

variable {Itilde I Ytilde Y}

/-- Unfolding lemma for the projection of an `EndPeriodicCover`. -/
theorem proj_def (cover : EndPeriodicCover Itilde I Ytilde Y) :
    (cover.proj : Ytilde → Y) = cover.proj.1 := rfl

/-- Unfolding lemma for the deck shift of an `EndPeriodicCover`. -/
theorem deckShift_def (cover : EndPeriodicCover Itilde I Ytilde Y) :
    (cover.deckShift : Ytilde → Ytilde) = cover.deckShift.toEquiv := rfl

/-- Applying `cover.proj` after `cover.deckShift` leaves the base point unchanged. -/
@[simp, grind =]
theorem proj_deckShift_apply (cover : EndPeriodicCover Itilde I Ytilde Y) (x : Ytilde) :
    cover.proj (cover.deckShift x) = cover.proj x :=
  cover.proj_deckShift x

/-- Applying `cover.proj` after `cover.deckShift.symm` leaves the base point unchanged. -/
@[simp, grind =]
theorem proj_deckShift_symm (cover : EndPeriodicCover Itilde I Ytilde Y) (x : Ytilde) :
    cover.proj (cover.deckShift.symm x) = cover.proj x := by
  conv_rhs => rw [← cover.deckShift.apply_symm_apply x]
  exact (cover.proj_deckShift _).symm

/-- Zeroth integer power of `cover.deckShift` is the identity diffeomorphism. -/
theorem deckShift_zpow_zero (cover : EndPeriodicCover Itilde I Ytilde Y) :
    cover.deckShift ^ (0 : ℤ) = 1 := zpow_zero _

/-- First integer power of `cover.deckShift` is `cover.deckShift`. -/
theorem deckShift_zpow_one (cover : EndPeriodicCover Itilde I Ytilde Y) :
    cover.deckShift ^ (1 : ℤ) = cover.deckShift := zpow_one _

/-- Inverse integer power `(-1 : ℤ)` of `cover.deckShift` is `cover.deckShift.symm`. -/
theorem deckShift_zpow_neg_one (cover : EndPeriodicCover Itilde I Ytilde Y) :
    cover.deckShift ^ (-1 : ℤ) = cover.deckShift.symm := zpow_neg_one _

/-- Composition of integer powers of `cover.deckShift` adds exponents. -/
theorem deckShift_zpow_trans (cover : EndPeriodicCover Itilde I Ytilde Y) (m n : ℤ) :
    (cover.deckShift ^ m).trans (cover.deckShift ^ n) = cover.deckShift ^ (m + n) := by
  rw [← Diffeomorph.mul_def, ← zpow_add, add_comm]

/-- Fixed-point-freeness of `cover.deckShift`, derived from `deckShift_zpow_ne_self` at
`n = 1`. -/
theorem deckShift_ne_self (cover : EndPeriodicCover Itilde I Ytilde Y) (x : Ytilde) :
    cover.deckShift x ≠ x := by
  simpa only [deckShift_zpow_one] using cover.deckShift_zpow_ne_self one_ne_zero x

/-- Each orbit map `n ↦ (cover.deckShift ^ n) x` is injective (`ℤ` acts freely on `Ytilde`). -/
theorem deckShift_zpow_injective (cover : EndPeriodicCover Itilde I Ytilde Y) (x : Ytilde) :
    Function.Injective (fun n : ℤ ↦ (cover.deckShift ^ n) x) := by
  intro m n hmn
  dsimp only at hmn
  have hdiff : (cover.deckShift ^ (m - n)) x = x := by
    calc (cover.deckShift ^ (m - n)) x
        = ((cover.deckShift ^ (-n)) * (cover.deckShift ^ m)) x := by
          rw [← zpow_add, neg_add_eq_sub]
      _ = (cover.deckShift ^ (-n)) ((cover.deckShift ^ m) x) :=
          Diffeomorph.mul_apply _ _ x
      _ = (cover.deckShift ^ (-n)) ((cover.deckShift ^ n) x) := by rw [hmn]
      _ = ((cover.deckShift ^ (-n)) * (cover.deckShift ^ n)) x :=
          (Diffeomorph.mul_apply _ _ x).symm
      _ = (cover.deckShift ^ (0 : ℤ)) x := by rw [← zpow_add, neg_add_cancel]
      _ = x := by simp
  by_contra hne
  exact cover.deckShift_zpow_ne_self (sub_ne_zero.mpr hne) x hdiff

/-- Every nonempty `EndPeriodicCover` has infinite total space `Ytilde`, excluding compact
finite-order covers. -/
theorem infinite_totalSpace (cover : EndPeriodicCover Itilde I Ytilde Y) [Nonempty Ytilde] :
    Infinite Ytilde := by
  obtain ⟨x⟩ := ‹Nonempty Ytilde›
  exact Infinite.of_injective (fun n : ℤ ↦ (cover.deckShift ^ n) x)
    (cover.deckShift_zpow_injective x)

/-- Every differential `mfderiv Itilde I cover.proj x` is invertible (no critical points). -/
theorem isInvertible_mfderiv_proj (cover : EndPeriodicCover Itilde I Ytilde Y) (x : Ytilde) :
    (mfderiv Itilde I cover.proj x).IsInvertible :=
  cover.isLocalDiffeomorph_proj.isInvertible_mfderiv (by simp) x

/-- Applying `cover.proj` after any integer iterate `(cover.deckShift ^ n)` leaves the base
point unchanged. -/
@[simp, grind =]
theorem proj_deckShift_zpow (cover : EndPeriodicCover Itilde I Ytilde Y) (n : ℤ) (x : Ytilde) :
    cover.proj ((cover.deckShift ^ n) x) = cover.proj x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_one_add, Diffeomorph.mul_apply, cover.proj_deckShift_apply, ih]
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Diffeomorph.mul_apply, Diffeomorph.inv_apply,
      cover.proj_deckShift_symm, ih]

/-- The projection of an `EndPeriodicCover` is smooth. -/
theorem contMDiff_proj (cover : EndPeriodicCover Itilde I Ytilde Y) :
    ContMDiff Itilde I ∞ cover.proj := cover.proj.contMDiff

/-- Every integer iterate `cover.deckShift ^ n` is smooth. -/
theorem contMDiff_deckShift_zpow (cover : EndPeriodicCover Itilde I Ytilde Y) (n : ℤ) :
    ContMDiff Itilde Itilde ∞ (cover.deckShift ^ n) := (cover.deckShift ^ n).contMDiff

section MetricPullback

variable [IsManifold Itilde ∞ Ytilde]

/-- Pullback of a smooth nondegenerate metric `g` on `Ytilde` along the `n`-th iterate
`deckShift ^ n` (`n : ℤ`) of the deck transformation, modeling the shifted block metric
`T^n g`. -/
noncomputable def deckPullbackMetric (cover : EndPeriodicCover Itilde I Ytilde Y) (n : ℤ)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde)) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde) :=
  g.pullbackDiffeomorph (cover.deckShift ^ n)

/-- Unfolding lemma for `EndPeriodicCover.deckPullbackMetric`. -/
theorem deckPullbackMetric_def (cover : EndPeriodicCover Itilde I Ytilde Y) (n : ℤ)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde)) :
    cover.deckPullbackMetric n g = g.pullbackDiffeomorph (cover.deckShift ^ n) := by rfl

/-- Pointwise evaluation of `cover.deckPullbackMetric n g` on tangent vectors. -/
@[simp, grind =]
theorem deckPullbackMetric_apply (cover : EndPeriodicCover Itilde I Ytilde Y) (n : ℤ)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde))
    (x : Ytilde) (v w : TangentSpace Itilde x) :
    cover.deckPullbackMetric n g x v w =
      g ((cover.deckShift ^ n) x) (mfderiv Itilde Itilde (cover.deckShift ^ n) x v)
        (mfderiv Itilde Itilde (cover.deckShift ^ n) x w) := by
  rw [deckPullbackMetric_def,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply]

/-- Pulling back along `deckShift ^ (0 : ℤ)` leaves the metric unchanged. -/
@[simp]
theorem deckPullbackMetric_zero (cover : EndPeriodicCover Itilde I Ytilde Y)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde)) :
    cover.deckPullbackMetric 0 g = g := by
  rw [deckPullbackMetric_def, deckShift_zpow_zero, Diffeomorph.one_def,
    contMDiffMetric_pullbackDiffeomorph_refl]

/-- Pulling back along `deckShift ^ (1 : ℤ)` coincides with pulling back along `cover.deckShift`.
-/
@[simp]
theorem deckPullbackMetric_one (cover : EndPeriodicCover Itilde I Ytilde Y)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde)) :
    cover.deckPullbackMetric 1 g = g.pullbackDiffeomorph cover.deckShift := by
  rw [deckPullbackMetric_def, deckShift_zpow_one]

/-- Pulling back along `deckShift ^ (-1 : ℤ)` coincides with pulling back along
`cover.deckShift.symm`. -/
@[simp]
theorem deckPullbackMetric_neg_one (cover : EndPeriodicCover Itilde I Ytilde Y)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde)) :
    cover.deckPullbackMetric (-1) g = g.pullbackDiffeomorph cover.deckShift.symm := by
  rw [deckPullbackMetric_def, deckShift_zpow_neg_one]

/-- Group law for deck-group metric pullbacks: pulling back along `deckShift ^ m` and then
along `deckShift ^ n` equals pulling back along `deckShift ^ (m + n)`. -/
@[simp]
theorem deckPullbackMetric_deckPullbackMetric (cover : EndPeriodicCover Itilde I Ytilde Y)
    (m n : ℤ)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde)) :
    cover.deckPullbackMetric n (cover.deckPullbackMetric m g) =
      cover.deckPullbackMetric (m + n) g := by
  rw [deckPullbackMetric_def, deckPullbackMetric_def, deckPullbackMetric_def,
    contMDiffMetric_pullbackDiffeomorph_trans, deckShift_zpow_trans, add_comm]

/-- Additive form of the deck-group pullback group law. -/
theorem deckPullbackMetric_add (cover : EndPeriodicCover Itilde I Ytilde Y) (m n : ℤ)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde)) :
    cover.deckPullbackMetric (m + n) g =
      cover.deckPullbackMetric n (cover.deckPullbackMetric m g) :=
  (cover.deckPullbackMetric_deckPullbackMetric m n g).symm

/-- Pulling back along `(deckShift ^ m).trans (deckShift ^ n)` equals
`deckPullbackMetric (m + n)`. -/
theorem deckPullbackMetric_trans (cover : EndPeriodicCover Itilde I Ytilde Y) (m n : ℤ)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde)) :
    g.pullbackDiffeomorph ((cover.deckShift ^ m).trans (cover.deckShift ^ n)) =
      cover.deckPullbackMetric (m + n) g := by
  rw [deckShift_zpow_trans, deckPullbackMetric_def]

/-- Pulling back a Lorentzian metric of signature `(d, 1)` along `deckShift ^ n` preserves
Lorentzian signature `(d, 1)`. -/
theorem isLorentzianMetric_deckPullbackMetric (cover : EndPeriodicCover Itilde I Ytilde Y) (n : ℤ)
    {d : ℕ} {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde)}
    (hg : TauCeti.Manifold.IsLorentzianMetric d g) :
    TauCeti.Manifold.IsLorentzianMetric d (cover.deckPullbackMetric n g) :=
  TauCeti.Manifold.isLorentzianMetric_pullbackDiffeomorph hg (cover.deckShift ^ n)

/-- Any smooth nondegenerate metric on `Ytilde` that is a pullback of a metric `gY` on `Y` along
`cover.proj` is invariant under `cover.deckPullbackMetric n` for every `n : ℤ`. -/
theorem deckPullbackMetric_eq_self_of_proj [IsManifold I ∞ Y]
    (cover : EndPeriodicCover Itilde I Ytilde Y) (n : ℤ)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde))
    (gY : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := Y))
    (hg : ∀ x v w, g x v w =
      gY (cover.proj x) (mfderiv Itilde I cover.proj x v) (mfderiv Itilde I cover.proj x w)) :
    cover.deckPullbackMetric n g = g := by
  ext x v w
  have hp : MDiffAt cover.proj ((cover.deckShift ^ n) x) :=
    (cover.proj.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
  have hd : MDiffAt (cover.deckShift ^ n) x :=
    ((cover.deckShift ^ n).contMDiff.mdifferentiable (by simp)).mdifferentiableAt
  have hcomp : (cover.proj : Ytilde → Y) ∘ (cover.deckShift ^ n) = cover.proj :=
    funext fun y ↦ cover.proj_deckShift_zpow n y
  have hcast : ∀ (y₁ y₂ : Y) (hy : y₁ = y₂)
      (u₁ : TangentSpace I y₁) (u₂ : TangentSpace I y₂)
      (w₁ : TangentSpace I y₁) (w₂ : TangentSpace I y₂),
      HEq u₁ u₂ → HEq w₁ w₂ → gY y₁ u₁ w₁ = gY y₂ u₂ w₂ := by
    rintro _ _ rfl _ _ _ _ rfl rfl; rfl
  rw [deckPullbackMetric_apply, hg ((cover.deckShift ^ n) x) _ _]
  refine (hcast _ _ (cover.proj_deckShift_zpow n x) _ _ _ _ ?_ ?_).trans (hg x v w).symm
  · rw [← mfderiv_comp_apply x hp hd v, hcomp]; rfl
  · rw [← mfderiv_comp_apply x hp hd w, hcomp]; rfl

end MetricPullback

end EndPeriodicCover

end Cover

section EndPeriodicManifold

variable {Etilde : Type*} [NormedAddCommGroup Etilde] [NormedSpace ℝ Etilde]
  {Htilde : Type*} [TopologicalSpace Htilde] (Itilde : ModelWithCorners ℝ Etilde Htilde)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
  (Ytilde Y M : Type*) [TopologicalSpace Ytilde] [ChartedSpace Htilde Ytilde]
  [TopologicalSpace Y] [ChartedSpace H Y]
  [TopologicalSpace M] [ChartedSpace HM M]

/-- An **end-periodic manifold**: an ambient smooth manifold `M` equipped with an
`EndPeriodicCover`, an open forward-invariant end `coverEnd : Opens Ytilde` of the periodic cover,
and a smooth diffeomorphism `endDiffeomorph : coverEnd ≃ₘ⟮Itilde, IM⟯ endRegion` onto an open
end region `endRegion : Opens M` (allowing `M` to differ from `Ytilde` off the periodic end). -/
structure EndPeriodicManifold where
  /-- The underlying end-periodic smooth covering space. -/
  cover : EndPeriodicCover Itilde I Ytilde Y
  /-- An open end in the periodic cover `Ytilde`. -/
  coverEnd : Opens Ytilde
  /-- Forward invariance of `coverEnd` under the deck shift `cover.deckShift`. -/
  coverEnd_shift_mem : ∀ ⦃x : Ytilde⦄, x ∈ coverEnd → cover.deckShift x ∈ coverEnd
  /-- The open end region inside the ambient manifold `M`. -/
  endRegion : Opens M
  /-- Smooth diffeomorphism identifying `coverEnd` with `endRegion`. -/
  endDiffeomorph : coverEnd ≃ₘ⟮Itilde, IM⟯ endRegion

namespace EndPeriodicManifold

variable {Itilde I IM Ytilde Y M}

/-- Unfolding lemma for the end diffeomorphism of an `EndPeriodicManifold`. -/
theorem endDiffeomorph_def (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M) :
    (Mfd.endDiffeomorph : Mfd.coverEnd → Mfd.endRegion) = Mfd.endDiffeomorph.toEquiv := rfl

/-- Forward deck shift restricted to the open periodic end `Mfd.coverEnd`. -/
def coverEndShift (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M)
    (x : Mfd.coverEnd) : Mfd.coverEnd :=
  ⟨Mfd.cover.deckShift x.1, Mfd.coverEnd_shift_mem x.2⟩

@[simp, grind =]
theorem coe_coverEndShift (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M)
    (x : Mfd.coverEnd) :
    (Mfd.coverEndShift x : Ytilde) = Mfd.cover.deckShift x.1 := by
  unfold coverEndShift; rfl

/-- The restricted end shift `coverEndShift` is smooth. -/
theorem contMDiff_coverEndShift (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M) :
    ContMDiff Itilde Itilde ∞ Mfd.coverEndShift := by
  intro x
  rw [← contMDiffWithinAt_univ, ← ContMDiffWithinAt.subtypeVal_comp_iff]
  exact ((Mfd.cover.deckShift.contMDiff.comp (contMDiff_subtype_val (n := ∞))) x).contMDiffWithinAt

/-- Forward end-shift map on `Mfd.endRegion`, obtained by conjugating `coverEndShift` along
`Mfd.endDiffeomorph`. -/
noncomputable def endShift (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M)
    (y : Mfd.endRegion) : Mfd.endRegion :=
  Mfd.endDiffeomorph (Mfd.coverEndShift (Mfd.endDiffeomorph.symm y))

/-- Unfolding lemma for `EndPeriodicManifold.endShift`. -/
theorem endShift_def (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M)
    (y : Mfd.endRegion) :
    Mfd.endShift y =
      Mfd.endDiffeomorph ⟨Mfd.cover.deckShift (Mfd.endDiffeomorph.symm y : Ytilde),
        Mfd.coverEnd_shift_mem (Mfd.endDiffeomorph.symm y).2⟩ := by
  unfold endShift coverEndShift; rfl

@[simp, grind =]
theorem endDiffeomorph_symm_endShift (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M)
    (y : Mfd.endRegion) :
    Mfd.endDiffeomorph.symm (Mfd.endShift y) =
      Mfd.coverEndShift (Mfd.endDiffeomorph.symm y) := by
  simp [endShift]

/-- The forward end-shift map `Mfd.endShift : Mfd.endRegion → Mfd.endRegion` is smooth. -/
theorem contMDiff_endShift (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M) :
    ContMDiff IM IM ∞ Mfd.endShift :=
  Mfd.endDiffeomorph.contMDiff.comp
    (Mfd.contMDiff_coverEndShift.comp Mfd.endDiffeomorph.symm.contMDiff)

/-- `Mfd.endShift` preserves `cover.proj ∘ Subtype.val ∘ endDiffeomorph.symm` on
`Mfd.endRegion`. -/
@[grind =]
theorem proj_endShift (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M) (y : Mfd.endRegion) :
    Mfd.cover.proj (Mfd.endDiffeomorph.symm (Mfd.endShift y) : Ytilde) =
      Mfd.cover.proj (Mfd.endDiffeomorph.symm y : Ytilde) := by
  simp

/-- Function-level preservation of `cover.proj ∘ Subtype.val ∘ endDiffeomorph.symm` under
`Mfd.endShift`. -/
theorem proj_comp_endShift (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M) :
    (Mfd.cover.proj ∘ Subtype.val ∘ Mfd.endDiffeomorph.symm) ∘ Mfd.endShift =
      Mfd.cover.proj ∘ Subtype.val ∘ Mfd.endDiffeomorph.symm :=
  funext fun y ↦ Mfd.proj_endShift y

/-- `Mfd.endShift` is injective on `Mfd.endRegion`. -/
theorem injective_endShift (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M) :
    Function.Injective Mfd.endShift := by
  intro y₁ y₂ h
  have h1 := congrArg (fun z ↦ (Mfd.endDiffeomorph.symm z : Ytilde)) h
  simp only [endDiffeomorph_symm_endShift, coe_coverEndShift] at h1
  exact Mfd.endDiffeomorph.symm.injective (Subtype.ext (Mfd.cover.deckShift.injective h1))

/-- `Mfd.endShift` is fixed-point-free on `Mfd.endRegion`. -/
theorem endShift_ne_self (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M)
    (y : Mfd.endRegion) :
    Mfd.endShift y ≠ y := by
  intro h
  have h1 := congrArg (fun z ↦ (Mfd.endDiffeomorph.symm z : Ytilde)) h
  simp only [endDiffeomorph_symm_endShift, coe_coverEndShift] at h1
  exact Mfd.cover.deckShift_ne_self _ h1

section Metric

variable [IsManifold Itilde ∞ Ytilde] [IsManifold IM ∞ M]

/-- Restrict a smooth nondegenerate metric `g` on the cover `Ytilde` to `Mfd.coverEnd` and pull it
back along `Mfd.endDiffeomorph.symm` to `Mfd.endRegion`. -/
noncomputable def endPeriodicMetric (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde)) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := IM) (M := Mfd.endRegion) :=
  (g.restrictOpenTangentSpace Mfd.coverEnd).pullbackDiffeomorph Mfd.endDiffeomorph.symm

/-- Pointwise evaluation of `Mfd.endPeriodicMetric g` via `Subtype.val ∘ Mfd.endDiffeomorph.symm`.
-/
@[simp, grind =]
theorem endPeriodicMetric_apply (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde))
    (y : Mfd.endRegion) (v w : TangentSpace IM y) :
    Mfd.endPeriodicMetric g y v w =
      g (Mfd.endDiffeomorph.symm y : Ytilde)
        (mfderiv IM Itilde (Subtype.val ∘ Mfd.endDiffeomorph.symm) y v)
        (mfderiv IM Itilde (Subtype.val ∘ Mfd.endDiffeomorph.symm) y w) := by
  have hsub : MDiffAt (Subtype.val : Mfd.coverEnd → Ytilde) (Mfd.endDiffeomorph.symm y) :=
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)).mdifferentiableAt
  have hdif : MDiffAt Mfd.endDiffeomorph.symm y :=
    (Mfd.endDiffeomorph.symm.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
  have hv : mfderiv IM Itilde (Subtype.val ∘ Mfd.endDiffeomorph.symm) y v =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := Itilde) (Mfd.endDiffeomorph.symm y)
        (mfderiv IM Itilde Mfd.endDiffeomorph.symm y v) := by
    rw [mfderiv_comp_apply y hsub hdif v,
      TauCeti.Manifold.mfderiv_subtype_val (I := Itilde) (Mfd.endDiffeomorph.symm y)]
    rfl
  have hw : mfderiv IM Itilde (Subtype.val ∘ Mfd.endDiffeomorph.symm) y w =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := Itilde) (Mfd.endDiffeomorph.symm y)
        (mfderiv IM Itilde Mfd.endDiffeomorph.symm y w) := by
    rw [mfderiv_comp_apply y hsub hdif w,
      TauCeti.Manifold.mfderiv_subtype_val (I := Itilde) (Mfd.endDiffeomorph.symm y)]
    rfl
  unfold endPeriodicMetric
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.restrictOpenTangentSpace_apply, hv, hw]

/-- Pulling back a Lorentzian metric of signature `(d, 1)` on `Ytilde` to `Mfd.endRegion` via
`Mfd.endPeriodicMetric` preserves Lorentzian signature `(d, 1)`. -/
theorem isLorentzianMetric_endPeriodicMetric (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M)
    {d : ℕ} {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde)}
    (hg : TauCeti.Manifold.IsLorentzianMetric d g) :
    TauCeti.Manifold.IsLorentzianMetric d (Mfd.endPeriodicMetric g) :=
  TauCeti.Manifold.isLorentzianMetric_pullbackDiffeomorph
    (Manifold.isLorentzianMetric_restrictOpenTangentSpace hg Mfd.coverEnd)
    Mfd.endDiffeomorph.symm

/-- If `g` is invariant under `Mfd.cover.deckPullbackMetric 1` on `Mfd.coverEnd`, then
`Mfd.endPeriodicMetric g` is invariant under the forward end-shift `Mfd.endShift`. -/
theorem endPeriodicMetric_endShift_apply (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde))
    (hg_per : ∀ x ∈ Mfd.coverEnd, ∀ u₁ u₂ : TangentSpace Itilde x,
      Mfd.cover.deckPullbackMetric 1 g x u₁ u₂ = g x u₁ u₂)
    (y : Mfd.endRegion) (v w : TangentSpace IM y) :
    Mfd.endPeriodicMetric g (Mfd.endShift y)
        (mfderiv IM IM Mfd.endShift y v) (mfderiv IM IM Mfd.endShift y w) =
      Mfd.endPeriodicMetric g y v w := by
  let x : Ytilde := (Mfd.endDiffeomorph.symm y : Ytilde)
  have hx : x ∈ Mfd.coverEnd := (Mfd.endDiffeomorph.symm y).2
  have hcomp_fun : (Subtype.val ∘ Mfd.endDiffeomorph.symm) ∘ Mfd.endShift =
      (Mfd.cover.deckShift ^ (1 : ℤ)) ∘ (Subtype.val ∘ Mfd.endDiffeomorph.symm) := by
    funext z
    simp
  have hf_md : MDiffAt (Subtype.val ∘ Mfd.endDiffeomorph.symm) (Mfd.endShift y) :=
    ((contMDiff_subtype_val (n := ∞)).comp Mfd.endDiffeomorph.symm.contMDiff).mdifferentiable
      (by simp) (Mfd.endShift y)
  have hs_md : MDiffAt Mfd.endShift y :=
    (Mfd.contMDiff_endShift.mdifferentiable (by simp)) y
  have hd_md : MDiffAt (Mfd.cover.deckShift ^ (1 : ℤ)) x :=
    ((Mfd.cover.deckShift ^ (1 : ℤ)).contMDiff.mdifferentiable (by simp)) x
  have hse_md : MDiffAt (Subtype.val ∘ Mfd.endDiffeomorph.symm) y :=
    ((contMDiff_subtype_val (n := ∞)).comp Mfd.endDiffeomorph.symm.contMDiff).mdifferentiable
      (by simp) y
  have hv : mfderiv IM Itilde (Subtype.val ∘ Mfd.endDiffeomorph.symm) (Mfd.endShift y)
      (mfderiv IM IM Mfd.endShift y v) =
      mfderiv Itilde Itilde (Mfd.cover.deckShift ^ (1 : ℤ)) x
        (mfderiv IM Itilde (Subtype.val ∘ Mfd.endDiffeomorph.symm) y v) := by
    rw [← mfderiv_comp_apply y hf_md hs_md v, hcomp_fun, mfderiv_comp_apply y hd_md hse_md v]
    rfl
  have hw : mfderiv IM Itilde (Subtype.val ∘ Mfd.endDiffeomorph.symm) (Mfd.endShift y)
      (mfderiv IM IM Mfd.endShift y w) =
      mfderiv Itilde Itilde (Mfd.cover.deckShift ^ (1 : ℤ)) x
        (mfderiv IM Itilde (Subtype.val ∘ Mfd.endDiffeomorph.symm) y w) := by
    rw [← mfderiv_comp_apply y hf_md hs_md w, hcomp_fun, mfderiv_comp_apply y hd_md hse_md w]
    rfl
  have hbase : (Mfd.endDiffeomorph.symm (Mfd.endShift y) : Ytilde) =
      (Mfd.cover.deckShift ^ (1 : ℤ)) x := by
    simp [x]
  have hcast : ∀ (p₁ p₂ : Ytilde) (hp : p₁ = p₂)
      (u₁ : TangentSpace Itilde p₁) (u₂ : TangentSpace Itilde p₂)
      (w₁ : TangentSpace Itilde p₁) (w₂ : TangentSpace Itilde p₂),
      HEq u₁ u₂ → HEq w₁ w₂ → g p₁ u₁ w₁ = g p₂ u₂ w₂ := by
    rintro _ _ rfl _ _ _ _ rfl rfl; rfl
  rw [endPeriodicMetric_apply, endPeriodicMetric_apply]
  refine (hcast _ _ hbase _ _ _ _ (heq_of_eq hv) (heq_of_eq hw)).trans ?_
  rw [← EndPeriodicCover.deckPullbackMetric_apply]
  exact hg_per x hx _ _

/-- If `g` is pulled back from a metric `gY` on the building block `Y` along `Mfd.cover.proj`,
then `Mfd.endPeriodicMetric g` is invariant under `Mfd.endShift`. -/
theorem endPeriodicMetric_endShift_apply_of_proj [IsManifold I ∞ Y]
    (Mfd : EndPeriodicManifold Itilde I IM Ytilde Y M)
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := Itilde) (M := Ytilde))
    (gY : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := Y))
    (hg : ∀ x u₁ u₂, g x u₁ u₂ =
      gY (Mfd.cover.proj x) (mfderiv Itilde I Mfd.cover.proj x u₁)
        (mfderiv Itilde I Mfd.cover.proj x u₂))
    (y : Mfd.endRegion) (v w : TangentSpace IM y) :
    Mfd.endPeriodicMetric g (Mfd.endShift y)
        (mfderiv IM IM Mfd.endShift y v) (mfderiv IM IM Mfd.endShift y w) =
      Mfd.endPeriodicMetric g y v w :=
  Mfd.endPeriodicMetric_endShift_apply g
    (fun x _ u₁ u₂ ↦ by rw [Mfd.cover.deckPullbackMetric_eq_self_of_proj 1 g gY hg])
    y v w

end Metric

end EndPeriodicManifold

end EndPeriodicManifold

/-! ### 3. Concrete Instantiation: Cylinder Cover and 4D Lorentzian Metrics -/

section CylinderInstantiation

noncomputable section

/-- Unit translation `t ↦ t + 1` on `ℝ` as a smooth self-diffeomorphism for `𝓘(ℝ, ℝ)`. -/
def realShiftOneDiffeomorph : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ where
  toEquiv :=
    { toFun := fun t ↦ t + 1
      invFun := fun t ↦ t - 1
      left_inv := fun t ↦ add_sub_cancel_right t 1
      right_inv := fun t ↦ sub_add_cancel t 1 }
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

@[simp]
theorem realShiftOneDiffeomorph_apply (t : ℝ) : realShiftOneDiffeomorph t = t + 1 := by rfl

@[simp]
theorem realShiftOneDiffeomorph_symm_apply (t : ℝ) :
    realShiftOneDiffeomorph.symm t = t - 1 := by rfl

/-- Smooth covering map `ℝ → Circle`, `t ↦ Circle.exp (2 * π * t)`. -/
def circleExpTwoPiMap : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓡 1, Circle⟯ where
  val t := Circle.exp (2 * π * t)
  property := (contMDiff_circleExp (m := ∞)).comp (contDiff_const.mul contDiff_id).contMDiff

@[simp]
theorem circleExpTwoPiMap_apply (t : ℝ) : circleExpTwoPiMap t = Circle.exp (2 * π * t) := by rfl

private lemma isCoveringMap_cylinderProj_aux :
    IsCoveringMap (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (Circle.exp (2 * π * p.1), p.2)) := by
  let projFun : ℝ × EuclideanSpace ℝ (Fin 3) → Circle × EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ (Circle.exp (2 * π * p.1), p.2)
  let hScale : ℝ ≃ₜ ℝ :=
    { toFun := fun t ↦ 2 * π * t
      invFun := fun t ↦ t / (2 * π)
      left_inv := fun t ↦ by field_simp [Real.two_pi_pos.ne']
      right_inv := fun t ↦ by field_simp [Real.two_pi_pos.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hExp : IsCoveringMap (fun t : ℝ ↦ Circle.exp (2 * π * t)) :=
    Circle.isCoveringMap_exp.comp_homeomorph hScale
  intro ⟨z₀, y₀⟩
  obtain ⟨hDisc, U, hzU, hU, hpreU, H, hH⟩ := hExp z₀
  let eFiber : ((fun t : ℝ ↦ Circle.exp (2 * π * t)) ⁻¹' {z₀}) ≃ₜ
      (projFun ⁻¹' {(z₀, y₀)}) :=
    { toFun := fun t ↦ ⟨(t.1, y₀), Prod.ext t.2 rfl⟩
      invFun := fun p ↦ ⟨p.1.1, (Prod.ext_iff.mp p.2).1⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl (Prod.ext_iff.mp h).2.symm)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨eFiber.discreteTopology, U ×ˢ univ, ⟨hzU, trivial⟩, hU.prod isOpen_univ, ?_, ?_, ?_⟩
  · have hpre : (projFun ⁻¹' (U ×ˢ univ)) =
        ((fun t : ℝ ↦ Circle.exp (2 * π * t)) ⁻¹' U) ×ˢ univ := by
      ext ⟨t, x⟩; simp [projFun]
    rw [hpre]
    exact hpreU.prod isOpen_univ
  · let ePre : projFun ⁻¹' (U ×ˢ univ) ≃ₜ
        ((fun t : ℝ ↦ Circle.exp (2 * π * t)) ⁻¹' U) × EuclideanSpace ℝ (Fin 3) :=
      { toFun := fun p ↦ ⟨⟨p.1.1, p.2.1⟩, p.1.2⟩
        invFun := fun q ↦ ⟨(q.1.1, q.2), ⟨q.1.2, trivial⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let ePost : (U × ((fun t : ℝ ↦ Circle.exp (2 * π * t)) ⁻¹' {z₀})) ×
        EuclideanSpace ℝ (Fin 3) ≃ₜ
        (U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 3)))) × (projFun ⁻¹' {(z₀, y₀)}) :=
      { toFun := fun q ↦ ⟨⟨(q.1.1.1, q.2), ⟨q.1.1.2, trivial⟩⟩, eFiber q.1.2⟩
        invFun := fun r ↦ ⟨⟨⟨r.1.1.1, r.1.2.1⟩, eFiber.symm r.2⟩, r.1.1.2⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨⟨_, _⟩, _⟩, ⟨⟨_, _⟩, h⟩⟩ ↦
          Prod.ext rfl (Subtype.ext (Prod.ext rfl (Prod.ext_iff.mp h).2.symm))
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ePre.trans ((H.prodCongr (Homeomorph.refl _)).trans ePost)
  · rintro ⟨⟨t, x⟩, ht, _⟩
    exact Prod.ext (hH ⟨t, ht⟩) rfl

private lemma isLocalDiffeomorph_cylinderProj_aux :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ (Circle.exp (2 * π * p.1), p.2)) := by
  let L : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun t ↦ 2 * π * t
      invFun := fun t ↦ t / (2 * π)
      map_add' := fun x y ↦ by ring
      map_smul' := fun c x ↦ by simp; ring
      left_inv := fun t ↦ by field_simp [Real.two_pi_pos.ne']
      right_inv := fun t ↦ by field_simp [Real.two_pi_pos.ne'] }
  have hfst : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun t : ℝ ↦ Circle.exp (2 * π * t)) := by
    refine TauCeti.isLocalDiffeomorph_of_mfderiv_eq
      ((contMDiff_circleExp (m := ∞)).comp (L.contDiff (n := ∞)).contMDiff) (by simp) fun t ↦ ?_
    let eExp : TangentSpace 𝓘(ℝ, ℝ) (L t) ≃L[ℝ] TangentSpace (𝓡 1) (Circle.exp (L t)) :=
      (LinearEquiv.ofBijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (L t)).toLinearMap
        ⟨TauCeti.injective_mfderiv_circleExp (L t),
          TauCeti.surjective_mfderiv_circleExp (L t)⟩).toContinuousLinearEquiv
    refine ⟨L.trans eExp, ContinuousLinearMap.ext fun v ↦ ?_⟩
    have hc : MDiffAt (Circle.exp : ℝ → Circle) (L t) :=
      ((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp)) (L t)
    have hl : MDiffAt (L : ℝ → ℝ) t := L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    change eExp (L v) = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ ↦ Circle.exp (L s)) t v
    rw [show (fun s : ℝ ↦ Circle.exp (L s)) = Circle.exp ∘ L from rfl,
      mfderiv_comp_apply t hc hl v, L.hasFDerivAt.hasMFDerivAt.mfderiv]
    rfl
  have hsnd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (id : EuclideanSpace ℝ (Fin 3) → _) :=
    (Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞).isLocalDiffeomorph
  exact hfst.prodMap hsnd

/-- Auxiliary deck shift diffeomorphism `(t, x) ↦ (t + 1, x)` on `ℝ × EuclideanSpace ℝ (Fin 3)`.
-/
private def cylinderDeckShift :
    (ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯
      (ℝ × EuclideanSpace ℝ (Fin 3)) where
  toEquiv :=
    { toFun := fun p ↦ (p.1 + 1, p.2)
      invFun := fun p ↦ (p.1 - 1, p.2)
      left_inv := fun p ↦ Prod.ext (add_sub_cancel_right p.1 1) rfl
      right_inv := fun p ↦ Prod.ext (sub_add_cancel p.1 1) rfl }
  contMDiff_toFun :=
    (realShiftOneDiffeomorph.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun :=
    (realShiftOneDiffeomorph.symm.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

private lemma cylinderDeckShift_zpow_apply (n : ℤ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (cylinderDeckShift ^ n) (t, x) = (t + n, x) := by
  have hstep : ∀ a b, cylinderDeckShift (a, b) = (a + 1, b) := fun _ _ ↦ rfl
  have hsymm : ∀ a b, cylinderDeckShift.symm (a, b) = (a - 1, b) := fun _ _ ↦ rfl
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_one_add, Diffeomorph.mul_apply, ih, hstep]
    push_cast; ring_nf
  | pred k ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Diffeomorph.mul_apply, Diffeomorph.inv_apply, ih,
      hsymm]
    push_cast; ring_nf

/-- Concrete end-periodic cover `cylinderEndPeriodicCover` on `ℝ × EuclideanSpace ℝ (Fin 3)`
covering `Circle × EuclideanSpace ℝ (Fin 3)` via `Circle.exp (2 * π * t)` and
`(t, x) ↦ (t + 1, x)`. -/
def cylinderEndPeriodicCover :
    EndPeriodicCover (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3))
      (ℝ × EuclideanSpace ℝ (Fin 3)) (Circle × EuclideanSpace ℝ (Fin 3)) where
  proj :=
    { val := fun p ↦ (Circle.exp (2 * π * p.1), p.2)
      property := (circleExpTwoPiMap.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd }
  isCoveringMap_proj := isCoveringMap_cylinderProj_aux
  isLocalDiffeomorph_proj := isLocalDiffeomorph_cylinderProj_aux
  deckShift := cylinderDeckShift
  deckShift_zpow_ne_self := fun {n} hn p hp ↦ by
    have hfst : p.1 + (n : ℝ) = p.1 := by
      have h := congrArg Prod.fst hp
      rw [← Prod.mk.eta (p := p), cylinderDeckShift_zpow_apply] at h
      exact h
    have h0 : (n : ℝ) = 0 := by linarith
    exact hn (Int.cast_eq_zero.mp h0)
  proj_deckShift p := by
    refine Prod.ext ?_ rfl
    change Circle.exp (2 * π * (p.1 + 1)) = Circle.exp (2 * π * p.1)
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]

@[simp]
theorem cylinderEndPeriodicCover_proj_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cylinderEndPeriodicCover.proj (t, x) = (Circle.exp (2 * π * t), x) := by rfl

@[simp]
theorem cylinderEndPeriodicCover_deckShift_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cylinderEndPeriodicCover.deckShift (t, x) = (t + 1, x) := by rfl

@[simp]
theorem cylinderEndPeriodicCover_deckShift_symm_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    cylinderEndPeriodicCover.deckShift.symm (t, x) = (t - 1, x) := by rfl

/-- Integer iterates of `cylinderEndPeriodicCover.deckShift` shift the first coordinate by `n`. -/
@[simp]
theorem cylinderEndPeriodicCover_deckShift_zpow_apply (n : ℤ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (cylinderEndPeriodicCover.deckShift ^ n) (t, x) = (t + n, x) :=
  cylinderDeckShift_zpow_apply n t x

/-- The projection of `cylinderEndPeriodicCover` is a topological covering map. -/
theorem isCoveringMap_cylinderEndPeriodicCover_proj :
    IsCoveringMap cylinderEndPeriodicCover.proj :=
  cylinderEndPeriodicCover.isCoveringMap_proj

/-- The projection of `cylinderEndPeriodicCover` is a smooth local diffeomorphism. -/
theorem isLocalDiffeomorph_cylinderEndPeriodicCover_proj :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) ∞
      cylinderEndPeriodicCover.proj :=
  cylinderEndPeriodicCover.isLocalDiffeomorph_proj

/-- Concrete end-only periodic manifold `cylinderEndPeriodicManifold` on
`ℝ × EuclideanSpace ℝ (Fin 3)` whose forward periodic end is the open half-space `{p | 0 < p.1}`.
-/
def cylinderEndPeriodicManifold :
    EndPeriodicManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (ℝ × EuclideanSpace ℝ (Fin 3)) (Circle × EuclideanSpace ℝ (Fin 3))
      (ℝ × EuclideanSpace ℝ (Fin 3)) where
  cover := cylinderEndPeriodicCover
  coverEnd := ⟨{p : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < p.1},
    isOpen_lt continuous_const continuous_fst⟩
  coverEnd_shift_mem := fun p hp ↦ by
    have h1 : 0 < p.1 := hp
    change 0 < (cylinderEndPeriodicCover.deckShift (p.1, p.2)).1
    rw [cylinderEndPeriodicCover_deckShift_apply]
    linarith
  endRegion := ⟨{p : ℝ × EuclideanSpace ℝ (Fin 3) | 0 < p.1},
    isOpen_lt continuous_const continuous_fst⟩
  endDiffeomorph := Diffeomorph.refl (𝓘(ℝ, ℝ).prod (𝓡 3)) _ ∞

theorem cylinderEndPeriodicManifold_cover :
    cylinderEndPeriodicManifold.cover = cylinderEndPeriodicCover := by
  unfold cylinderEndPeriodicManifold; rfl

@[simp]
theorem mem_cylinderEndPeriodicManifold_coverEnd (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    p ∈ cylinderEndPeriodicManifold.coverEnd ↔ 0 < p.1 := Iff.rfl

@[simp]
theorem mem_cylinderEndPeriodicManifold_endRegion (p : ℝ × EuclideanSpace ℝ (Fin 3)) :
    p ∈ cylinderEndPeriodicManifold.endRegion ↔ 0 < p.1 := Iff.rfl

@[simp]
theorem cylinderEndPeriodicManifold_endShift_apply
    (p : cylinderEndPeriodicManifold.endRegion) :
    (cylinderEndPeriodicManifold.endShift p : ℝ × EuclideanSpace ℝ (Fin 3)) =
      (p.1.1 + 1, p.1.2) := by
  rw [EndPeriodicManifold.endShift_def]
  change ((cylinderEndPeriodicCover.deckShift (p.1.1, p.1.2)) :
    ℝ × EuclideanSpace ℝ (Fin 3)) = (p.1.1 + 1, p.1.2)
  rw [cylinderEndPeriodicCover_deckShift_apply]

/-- Standard smooth Euclidean Riemannian metric on `EuclideanSpace ℝ (Fin 3)`. -/
def euclidean3RiemannianMetric :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace (𝓡 3) x) where
  inner _ := innerSL ℝ
  symm _ v w := real_inner_comm w v
  pos _ v hv := real_inner_self_pos.mpr hv
  isVonNBounded _ := by
    have hsub : {v : EuclideanSpace ℝ (Fin 3) | inner ℝ v v < 1} ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      intro v hv
      change inner ℝ v v < 1 at hv
      rw [mem_ball_zero_iff]
      have hsq : ‖v‖ ^ 2 < 1 ^ 2 := by rw [real_inner_self_eq_norm_sq] at hv; simpa using hv
      exact (abs_lt_of_sq_lt_sq' hsq zero_le_one).2
    exact (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin 3)) 1).subset hsub
  contMDiff x := by
    rw [contMDiffAt_section_iff]
    let innerBilin : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      innerSL ℝ
    have hconst : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∞
        (fun _ : EuclideanSpace ℝ (Fin 3) ↦ innerBilin) x :=
      contMDiffAt_const (c := innerBilin)
    refine hconst.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
    rfl

/-- Diffeomorphism swapping `(t, x) : ℝ × EuclideanSpace ℝ (Fin 3)` (with `𝓘(ℝ, ℝ).prod (𝓡 3)`)
to `(x, t) : EuclideanSpace ℝ (Fin 3) × ℝ` (with `(𝓡 3).prod 𝓘(ℝ, ℝ)`). -/
def cylinderToProdSpacetimeDiffeomorph :
    (ℝ × EuclideanSpace ℝ (Fin 3)) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), (𝓡 3).prod 𝓘(ℝ, ℝ)⟯
      (EuclideanSpace ℝ (Fin 3) × ℝ) where
  toEquiv := Equiv.prodComm ℝ (EuclideanSpace ℝ (Fin 3))
  contMDiff_toFun :=
    (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3)).prodMk
      (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3))
  contMDiff_invFun :=
    (contMDiff_snd (I := 𝓡 3) (J := 𝓘(ℝ, ℝ))).prodMk
      (contMDiff_fst (I := 𝓡 3) (J := 𝓘(ℝ, ℝ)))

/-- Standard 4-dimensional Minkowski spacetime metric `-dt² + dx₁² + dx₂² + dx₃²` on
`ℝ × EuclideanSpace ℝ (Fin 3)`. -/
def cylinderMinkowskiMetric :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (M := ℝ × EuclideanSpace ℝ (Fin 3)) :=
  (TauCeti.Manifold.lorentzProdMetric euclidean3RiemannianMetric).pullbackDiffeomorph
    cylinderToProdSpacetimeDiffeomorph

/-- Pointwise coordinate formula for `cylinderMinkowskiMetric`: `⟨v.2, w.2⟩ - v.1 * w.1`. -/
@[simp, grind =]
theorem cylinderMinkowskiMetric_apply (p : ℝ × EuclideanSpace ℝ (Fin 3))
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    cylinderMinkowskiMetric p v w =
      inner ℝ (v : ℝ × EuclideanSpace ℝ (Fin 3)).2 (w : ℝ × EuclideanSpace ℝ (Fin 3)).2 -
        (v : ℝ × EuclideanSpace ℝ (Fin 3)).1 * (w : ℝ × EuclideanSpace ℝ (Fin 3)).1 := by
  rw [cylinderMinkowskiMetric,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    TauCeti.Manifold.lorentzProdMetric_apply]
  let L : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p →L[ℝ]
      TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) (cylinderToProdSpacetimeDiffeomorph p) :=
    (ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1) (TangentSpace (𝓡 3) p.2)).prod
      (ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1) (TangentSpace (𝓡 3) p.2))
  have hswap : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 3).prod 𝓘(ℝ, ℝ))
      cylinderToProdSpacetimeDiffeomorph p L :=
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) p).prodMk
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3) p)
  have hL : ∀ u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p, L u =
      (TauCeti.Manifold.tangentSpaceProdEquiv (cylinderToProdSpacetimeDiffeomorph p)).symm
        ((u : ℝ × EuclideanSpace ℝ (Fin 3)).2, (u : ℝ × EuclideanSpace ℝ (Fin 3)).1) := by
    intro u
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply]
    rfl
  rw [hswap.mfderiv, hL v, hL w, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- `cylinderMinkowskiMetric` is a genuine 4-dimensional Lorentzian metric of signature `(3, 1)`.
-/
theorem isLorentzianMetric_cylinderMinkowskiMetric :
    TauCeti.Manifold.IsLorentzianMetric 3 cylinderMinkowskiMetric := by
  have hprod : TauCeti.Manifold.IsLorentzianMetric 3
      (TauCeti.Manifold.lorentzProdMetric euclidean3RiemannianMetric) := by
    simpa [finrank_euclideanSpace_fin] using
      TauCeti.Manifold.isLorentzianMetric_lorentzProdMetric euclidean3RiemannianMetric
  exact TauCeti.Manifold.isLorentzianMetric_pullbackDiffeomorph hprod
    cylinderToProdSpacetimeDiffeomorph

/-- Differential of `cylinderEndPeriodicCover.deckShift ^ n` at any point `p` acts as the
identity on `ℝ × EuclideanSpace ℝ (Fin 3)`. -/
@[simp]
theorem mfderiv_cylinderEndPeriodicCover_deckShift_zpow_apply (n : ℤ)
    (p : ℝ × EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (cylinderEndPeriodicCover.deckShift ^ n) p v :
      ℝ × EuclideanSpace ℝ (Fin 3)) = v := by
  have hshift1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t + (n : ℝ)) p.1
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1)) := by
    have h1 := ((hasDerivAt_id' p.1).add_const (n : ℝ)).hasFDerivAt.hasMFDerivAt
    have hL : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1) := by
      ext; change (1 : ℝ) * 1 = 1; norm_num
    rwa [← hL]
  have hprod0 := hshift1.prodMap (hasMFDerivAt_id (I := 𝓡 3) p.2)
  have hmap_eq : ⇑(cylinderEndPeriodicCover.deckShift ^ n) =
      Prod.map (fun t : ℝ ↦ t + (n : ℝ)) (id : EuclideanSpace ℝ (Fin 3) → _) := by
    ext ⟨t, x⟩ <;> simp
  rw [hmap_eq, hprod0.mfderiv, hshift1.mfderiv, (hasMFDerivAt_id (I := 𝓡 3) p.2).mfderiv]
  exact Prod.ext rfl rfl

/-- `cylinderMinkowskiMetric` is globally periodic under every deck shift `n : ℤ`. -/
@[simp]
theorem cylinderMinkowskiMetric_deckPullback_eq (n : ℤ) :
    cylinderEndPeriodicCover.deckPullbackMetric n cylinderMinkowskiMetric =
      cylinderMinkowskiMetric := by
  ext p v w
  rw [EndPeriodicCover.deckPullbackMetric_apply, cylinderMinkowskiMetric_apply,
    cylinderMinkowskiMetric_apply, mfderiv_cylinderEndPeriodicCover_deckShift_zpow_apply,
    mfderiv_cylinderEndPeriodicCover_deckShift_zpow_apply]

/-- Smoothness of `fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.exp p.1` with respect to
`𝓘(ℝ, ℝ).prod (𝓡 3)`. -/
private lemma contMDiff_exp_fst_cylinder :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ Real.exp p.1) :=
  Real.contDiff_exp.contMDiff.comp contMDiff_fst

/-- Exponentially warped 4-dimensional Lorentzian metric `e^t (-dt² + dx₁² + dx₂² + dx₃²)` on
`ℝ × EuclideanSpace ℝ (Fin 3)`, providing a non-periodic spacetime metric whose deck pullbacks
vary strictly across sheets. -/
def cylinderWarpedLorentzMetric :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (M := ℝ × EuclideanSpace ℝ (Fin 3)) :=
  contMDiffMetric_conformalRescale cylinderMinkowskiMetric (fun p ↦ Real.exp p.1)
    contMDiff_exp_fst_cylinder (fun p ↦ Real.exp_pos p.1)

/-- `cylinderWarpedLorentzMetric` is a genuine 4-dimensional Lorentzian metric of signature
`(3, 1)`. -/
theorem isLorentzianMetric_cylinderWarpedLorentzMetric :
    TauCeti.Manifold.IsLorentzianMetric 3 cylinderWarpedLorentzMetric :=
  isLorentzianMetric_conformalRescale isLorentzianMetric_cylinderMinkowskiMetric _
    contMDiff_exp_fst_cylinder _

/-- Pulling back `cylinderWarpedLorentzMetric` along `cylinderEndPeriodicCover.deckShift ^ 1`
scales the conformal factor from `e^t` to `e^(t + 1)`, separating sheets `n = 0` and `n = 1`.
-/
theorem cylinderWarpedLorentzMetric_deckPullback_ne :
    cylinderEndPeriodicCover.deckPullbackMetric 1 cylinderWarpedLorentzMetric ≠
      cylinderWarpedLorentzMetric := by
  intro heq
  let p : ℝ × EuclideanSpace ℝ (Fin 3) := (0, 0)
  let p₁ : ℝ × EuclideanSpace ℝ (Fin 3) := (1, 0)
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let v₀ : ℝ × EuclideanSpace ℝ (Fin 3) := (0, e₀)
  let v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p := v₀
  let v₁ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p₁ := v₀
  have hval : cylinderEndPeriodicCover.deckPullbackMetric 1 cylinderWarpedLorentzMetric p v v =
      cylinderWarpedLorentzMetric p v v := by rw [heq]
  rw [EndPeriodicCover.deckPullbackMetric_apply] at hval
  have hdv := mfderiv_cylinderEndPeriodicCover_deckShift_zpow_apply 1 p v
  have hshift_eq : (cylinderEndPeriodicCover.deckShift ^ (1 : ℤ)) p = p₁ := by simp [p, p₁]
  have hcast : ∀ (q₁ q₂ : ℝ × EuclideanSpace ℝ (Fin 3)) (hq : q₁ = q₂)
      (u₁ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q₁)
      (u₂ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q₂),
      HEq u₁ u₂ →
      cylinderWarpedLorentzMetric q₁ u₁ u₁ = cylinderWarpedLorentzMetric q₂ u₂ u₂ := by
    rintro _ _ rfl _ _ rfl; rfl
  have hlhs : cylinderWarpedLorentzMetric ((cylinderEndPeriodicCover.deckShift ^ (1 : ℤ)) p)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (cylinderEndPeriodicCover.deckShift ^ (1 : ℤ)) p v)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (cylinderEndPeriodicCover.deckShift ^ (1 : ℤ)) p v) =
      cylinderWarpedLorentzMetric p₁ v₁ v₁ :=
    hcast _ _ hshift_eq _ v₁ (heq_of_eq hdv)
  rw [hlhs] at hval
  dsimp only [cylinderWarpedLorentzMetric] at hval
  rw [contMDiffMetric_conformalRescale_apply, contMDiffMetric_conformalRescale_apply] at hval
  have hmink : ∀ q : ℝ × EuclideanSpace ℝ (Fin 3),
      let vq : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q := v₀
      cylinderMinkowskiMetric q vq vq = 1 := by
    intro q vq
    rw [cylinderMinkowskiMetric_apply]
    change inner ℝ e₀ e₀ - (0 : ℝ) * (0 : ℝ) = 1
    rw [mul_zero, sub_zero, real_inner_self_eq_norm_sq,
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one, one_pow]
  change Real.exp p₁.1 * cylinderMinkowskiMetric p₁ v₁ v₁ =
      Real.exp p.1 * cylinderMinkowskiMetric p v v at hval
  rw [hmink p₁, hmink p, mul_one, mul_one, Real.exp_zero] at hval
  linarith [Real.one_lt_exp_iff.mpr zero_lt_one]

/-- Smoothness of `fun p ↦ 1 + Real.smoothTransition (-p.1)` with respect to
`𝓘(ℝ, ℝ).prod (𝓡 3)`. -/
private lemma contMDiff_endOnlyConformal_cylinder :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ 1 + Real.smoothTransition (-p.1)) :=
  contMDiff_const.add
    (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp contDiff_id.neg).contMDiff.comp
      contMDiff_fst)

/-- Smooth end-only periodic 4-dimensional Lorentzian metric
`(1 + smoothTransition (-t)) (-dt² + dx₁² + dx₂² + dx₃²)` on `ℝ × EuclideanSpace ℝ (Fin 3)`:
it coincides with `cylinderMinkowskiMetric` on the end `0 ≤ t` (hence is periodic there), while
taking conformal factor `2` for `t ≤ -1` (failing global periodicity at `t = -1`). -/
def cylinderEndOnlyPeriodicMetric :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (M := ℝ × EuclideanSpace ℝ (Fin 3)) :=
  contMDiffMetric_conformalRescale cylinderMinkowskiMetric
    (fun p ↦ 1 + Real.smoothTransition (-p.1))
    contMDiff_endOnlyConformal_cylinder
    (fun _ ↦ add_pos_of_pos_of_nonneg one_pos (Real.smoothTransition.nonneg _))

/-- `cylinderEndOnlyPeriodicMetric` is a genuine 4-dimensional Lorentzian metric of signature
`(3, 1)`. -/
theorem isLorentzianMetric_cylinderEndOnlyPeriodicMetric :
    TauCeti.Manifold.IsLorentzianMetric 3 cylinderEndOnlyPeriodicMetric :=
  isLorentzianMetric_conformalRescale isLorentzianMetric_cylinderMinkowskiMetric _
    contMDiff_endOnlyConformal_cylinder _

/-- On the end `0 ≤ p.1`, `cylinderEndOnlyPeriodicMetric` coincides identically with
`cylinderMinkowskiMetric`. -/
theorem cylinderEndOnlyPeriodicMetric_eq_minkowski_of_nonneg
    {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : 0 ≤ p.1)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    cylinderEndOnlyPeriodicMetric p v w = cylinderMinkowskiMetric p v w := by
  dsimp only [cylinderEndOnlyPeriodicMetric]
  rw [contMDiffMetric_conformalRescale_apply,
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr hp), add_zero, one_mul]

/-- For `p.1 ≤ -1`, `cylinderEndOnlyPeriodicMetric` equals `2 * cylinderMinkowskiMetric`. -/
theorem cylinderEndOnlyPeriodicMetric_eq_two_mul_minkowski_of_le_neg_one
    {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : p.1 ≤ -1)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    cylinderEndOnlyPeriodicMetric p v w = 2 * cylinderMinkowskiMetric p v w := by
  dsimp only [cylinderEndOnlyPeriodicMetric]
  rw [contMDiffMetric_conformalRescale_apply,
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- `cylinderEndOnlyPeriodicMetric` is invariant under every forward deck shift `n ≥ 0` on
the end `0 ≤ p.1`. -/
theorem cylinderEndOnlyPeriodicMetric_deckPullback_eq_of_nonneg
    {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : 0 ≤ p.1) {n : ℤ} (hn : 0 ≤ n)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    cylinderEndPeriodicCover.deckPullbackMetric n cylinderEndOnlyPeriodicMetric p v w =
      cylinderEndOnlyPeriodicMetric p v w := by
  rw [EndPeriodicCover.deckPullbackMetric_apply]
  have hshift_nonneg : 0 ≤ ((cylinderEndPeriodicCover.deckShift ^ n) p).1 := by
    rw [← Prod.mk.eta (p := p), cylinderEndPeriodicCover_deckShift_zpow_apply]
    have hnR : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [cylinderEndOnlyPeriodicMetric_eq_minkowski_of_nonneg hshift_nonneg,
    cylinderEndOnlyPeriodicMetric_eq_minkowski_of_nonneg hp,
    ← EndPeriodicCover.deckPullbackMetric_apply, cylinderMinkowskiMetric_deckPullback_eq]

/-- On `cylinderEndPeriodicManifold.endRegion` (`0 < p.1`), the induced end metric of
`cylinderEndOnlyPeriodicMetric` equals that of `cylinderMinkowskiMetric`. -/
theorem cylinderEndPeriodicManifold_endPeriodicMetric_endOnly :
    cylinderEndPeriodicManifold.endPeriodicMetric cylinderEndOnlyPeriodicMetric =
      cylinderEndPeriodicManifold.endPeriodicMetric cylinderMinkowskiMetric := by
  ext y v w
  rw [EndPeriodicManifold.endPeriodicMetric_apply, EndPeriodicManifold.endPeriodicMetric_apply]
  have hy : 0 ≤ (cylinderEndPeriodicManifold.endDiffeomorph.symm y :
      ℝ × EuclideanSpace ℝ (Fin 3)).1 :=
    (cylinderEndPeriodicManifold.endDiffeomorph.symm y).2.le
  exact cylinderEndOnlyPeriodicMetric_eq_minkowski_of_nonneg hy _ _

/-- `cylinderEndOnlyPeriodicMetric` restricted to `cylinderEndPeriodicManifold.endRegion` is
invariant under `cylinderEndPeriodicManifold.endShift`. -/
theorem cylinderEndOnlyPeriodicMetric_endShift_invariant
    (p : cylinderEndPeriodicManifold.endRegion)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p) :
    cylinderEndPeriodicManifold.endPeriodicMetric cylinderEndOnlyPeriodicMetric
        (cylinderEndPeriodicManifold.endShift p)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
          cylinderEndPeriodicManifold.endShift p v)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
          cylinderEndPeriodicManifold.endShift p w) =
      cylinderEndPeriodicManifold.endPeriodicMetric cylinderEndOnlyPeriodicMetric p v w := by
  refine cylinderEndPeriodicManifold.endPeriodicMetric_endShift_apply
    cylinderEndOnlyPeriodicMetric (fun x hx u₁ u₂ ↦ ?_) p v w
  exact cylinderEndOnlyPeriodicMetric_deckPullback_eq_of_nonneg hx.le zero_le_one u₁ u₂

/-- `cylinderEndOnlyPeriodicMetric` is not globally periodic on `ℝ × EuclideanSpace ℝ (Fin 3)`:
at `p = (-1, 0)` its conformal factor is `2`, whereas at `deckShift p = (0, 0)` it is `1`. -/
theorem cylinderEndOnlyPeriodicMetric_deckPullback_ne :
    cylinderEndPeriodicCover.deckPullbackMetric 1 cylinderEndOnlyPeriodicMetric ≠
      cylinderEndOnlyPeriodicMetric := by
  intro heq
  let p : ℝ × EuclideanSpace ℝ (Fin 3) := (-1, 0)
  let p₁ : ℝ × EuclideanSpace ℝ (Fin 3) := (0, 0)
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  let v₀ : ℝ × EuclideanSpace ℝ (Fin 3) := (0, e₀)
  let v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p := v₀
  let v₁ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p₁ := v₀
  have hval : cylinderEndPeriodicCover.deckPullbackMetric 1 cylinderEndOnlyPeriodicMetric p v v =
      cylinderEndOnlyPeriodicMetric p v v := by rw [heq]
  rw [EndPeriodicCover.deckPullbackMetric_apply] at hval
  have hdv := mfderiv_cylinderEndPeriodicCover_deckShift_zpow_apply 1 p v
  have hshift_eq : (cylinderEndPeriodicCover.deckShift ^ (1 : ℤ)) p = p₁ := by
    simp [p, p₁]
  have hcast : ∀ (q₁ q₂ : ℝ × EuclideanSpace ℝ (Fin 3)) (hq : q₁ = q₂)
      (u₁ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q₁)
      (u₂ : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q₂),
      HEq u₁ u₂ →
      cylinderEndOnlyPeriodicMetric q₁ u₁ u₁ = cylinderEndOnlyPeriodicMetric q₂ u₂ u₂ := by
    rintro _ _ rfl _ _ rfl; rfl
  have hlhs : cylinderEndOnlyPeriodicMetric ((cylinderEndPeriodicCover.deckShift ^ (1 : ℤ)) p)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (cylinderEndPeriodicCover.deckShift ^ (1 : ℤ)) p v)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (cylinderEndPeriodicCover.deckShift ^ (1 : ℤ)) p v) =
      cylinderEndOnlyPeriodicMetric p₁ v₁ v₁ :=
    hcast _ _ hshift_eq _ v₁ (heq_of_eq hdv)
  rw [hlhs, cylinderEndOnlyPeriodicMetric_eq_minkowski_of_nonneg (show (0 : ℝ) ≤ p₁.1 by norm_num),
    cylinderEndOnlyPeriodicMetric_eq_two_mul_minkowski_of_le_neg_one
      (show p.1 ≤ -1 by norm_num)] at hval
  have hmink : ∀ q : ℝ × EuclideanSpace ℝ (Fin 3),
      let vq : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) q := v₀
      cylinderMinkowskiMetric q vq vq = 1 := by
    intro q vq
    rw [cylinderMinkowskiMetric_apply]
    change inner ℝ e₀ e₀ - (0 : ℝ) * (0 : ℝ) = 1
    rw [mul_zero, sub_zero, real_inner_self_eq_norm_sq,
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one, one_pow]
  change cylinderMinkowskiMetric p₁ v₁ v₁ = 2 * cylinderMinkowskiMetric p v v at hval
  rw [hmink p₁, hmink p] at hval
  norm_num at hval

end

end CylinderInstantiation

end Papers.arxiv_2109_00477

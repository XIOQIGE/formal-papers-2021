module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ido Ben-Shaul, Shai Dekel, "Sparsity-Probe:
   Analysis tool for Deep Learning Models", arXiv:2105.06849 (v1),
   https://arxiv.org/abs/2105.06849. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06849.Defs

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Separability Characterizations and Geometric Wavelet Identities

Geometric separability characterizations, empirical variance-minimization split identities, finite
decision-tree and random-forest wavelet reconstructions, and continuum binary partition tree
wavelet $L^2$ norm and multiscale telescoping identities for Ben-Shaul and Dekel
(`arXiv:2105.06849v1`).

## Main declarations

* `Papers.arxiv_2105_06849.areLinearlySeparable_iff_exists_hyperplane`,
  `Papers.arxiv_2105_06849.areNonlinearlySeparable_iff_pairwiseDisjoint`,
  `Papers.arxiv_2105_06849.AreLinearlySeparable.areNonlinearlySeparable_of_isCompact`:
  hyperplane and smooth-domain separability characterizations and implication on compact sets.
* `Papers.arxiv_2105_06849.not_areLinearlySeparable_concentricCircles`,
  `Papers.arxiv_2105_06849.areNonlinearlySeparable_concentricCircles`: concentric spheres of
  radii $1$ and $2$ are non-linearly separable yet fail linear separability.
* `Papers.arxiv_2105_06849.empiricalRegionSqError_eq_varianceSplitCost_add`,
  `Papers.arxiv_2105_06849.varianceSplitCost_le_empiricalRegionSqError`: Pythagorean split
  identity and monotonicity of the empirical variance-minimization objective.
* `Papers.arxiv_2105_06849.FinitePartitionTree.waveletDecomp_eq_predict`,
  `Papers.arxiv_2105_06849.randomForestWaveletDecomp_eq_predict`: finite tree and random forest
  geometric wavelet reconstruction identities.
* `Papers.arxiv_2105_06849.toReal_eLpNorm_detailWavelet`,
  `Papers.arxiv_2105_06849.fatherWavelet_add_sum_detailWavelet`: continuum wavelet Bochner $L^2$
  norm formula and depth-$k$ telescoping identity.

## Source correspondence

* `SIMODS_main.tex`, Section 2.4 (``), lines 170–188: linear vs. non-linear
  separability (``) and concentric circles (`\ref{synthetic_dataset_fig}`).
* `SIMODS_main.tex`, Section 3.1.1, lines 205–285: one-hot encodings, `\eqref{dis-eq1}`,
  `\eqref{eq5}`, `\eqref{eq3a}`, and `\eqref{eq6}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_06849

open MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

/-! ### Section 2.4: Linear and Non-Linear Separability -/

section Separability

variable {k n : ℕ}

/-- Linear separability of two subsets of $\mathbb{R}^n$ is symmetric. -/
theorem AreLinearlySeparable.symm {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h : AreLinearlySeparable Ω₁ Ω₂) : AreLinearlySeparable Ω₂ Ω₁ :=
  areLinearlySeparable_iff_disjoint.mpr (areLinearlySeparable_iff_disjoint.mp h).symm

/-- Linear separability is monotone under taking subsets of each class. -/
theorem AreLinearlySeparable.mono {Ω₁ Ω₂ Ω₁' Ω₂' : Set (EuclideanSpace ℝ (Fin n))}
    (h : AreLinearlySeparable Ω₁ Ω₂) (h₁ : Ω₁' ⊆ Ω₁) (h₂ : Ω₂' ⊆ Ω₂) :
    AreLinearlySeparable Ω₁' Ω₂' :=
  areLinearlySeparable_iff_disjoint.mpr <|
    (areLinearlySeparable_iff_disjoint.mp h).mono (convexHull_mono h₁) (convexHull_mono h₂)

/-- Linearly separable subsets of $\mathbb{R}^n$ are disjoint. -/
theorem AreLinearlySeparable.disjoint {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h : AreLinearlySeparable Ω₁ Ω₂) : Disjoint Ω₁ Ω₂ :=
  (areLinearlySeparable_iff_disjoint.mp h).mono (subset_convexHull ℝ Ω₁) (subset_convexHull ℝ Ω₂)

private theorem areLinearlySeparable_of_exists_hyperplane
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h : ∃ (v : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      (∀ x ∈ Ω₁, ⟪v, x⟫ < c) ∧ (∀ y ∈ Ω₂, c < ⟪v, y⟫)) :
    AreLinearlySeparable Ω₁ Ω₂ := by
  rcases h with ⟨v, c, h₁, h₂⟩
  have hlin : IsLinearMap ℝ (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).toLinearMap.isLinear
  have hsub₁ : convexHull ℝ Ω₁ ⊆ {x | ⟪v, x⟫ < c} := convexHull_min h₁ (convex_halfSpace_lt hlin c)
  have hsub₂ : convexHull ℝ Ω₂ ⊆ {y | c < ⟪v, y⟫} := convexHull_min h₂ (convex_halfSpace_gt hlin c)
  rw [areLinearlySeparable_iff_disjoint]
  exact Disjoint.mono hsub₁ hsub₂
    (disjoint_left.mpr fun _ hx₁ hx₂ ↦ lt_asymm (mem_ofPred.mp hx₁) (mem_ofPred.mp hx₂))

/-- Two compact subsets of $\mathbb{R}^n$ are linearly separable if and only if they are strictly
separated by an affine hyperplane. -/
theorem areLinearlySeparable_iff_exists_hyperplane {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsCompact Ω₁) (h₂ : IsCompact Ω₂) :
    AreLinearlySeparable Ω₁ Ω₂ ↔
      ∃ (v : EuclideanSpace ℝ (Fin n)) (c : ℝ),
        (∀ x ∈ Ω₁, ⟪v, x⟫ < c) ∧ (∀ y ∈ Ω₂, c < ⟪v, y⟫) := by
  refine ⟨fun hsep ↦ ?_, areLinearlySeparable_of_exists_hyperplane⟩
  obtain ⟨φ, u, w, hu, huw, hw⟩ :=
    geometric_hahn_banach_compact_closed (convex_convexHull ℝ Ω₁) h₁.convexHull
      (convex_convexHull ℝ Ω₂) h₂.convexHull.isClosed (areLinearlySeparable_iff_disjoint.mp hsep)
  let v : EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ
  have hv_apply (x : EuclideanSpace ℝ (Fin n)) : ⟪v, x⟫ = φ x := by
    change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v x = φ x; simp [v]
  refine ⟨v, u, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hv_apply]; exact hu x (subset_convexHull ℝ Ω₁ hx)
  · rw [hv_apply]; exact huw.trans (hw y (subset_convexHull ℝ Ω₂ hy))

/-- Non-linear separability is equivalent to the existence of pairwise disjoint enclosing open
domains with smooth boundaries. -/
theorem areNonlinearlySeparable_iff_pairwiseDisjoint
    {Ω : Fin k → Set (EuclideanSpace ℝ (Fin n))} :
    AreNonlinearlySeparable Ω ↔
      ∃ M : Fin k → Set (EuclideanSpace ℝ (Fin n)),
        (∀ i, EuclideanGeometry.HasSmoothBoundary ∞ (M i)) ∧ (∀ i, Ω i ⊆ M i) ∧
        Pairwise (fun i j ↦ Disjoint (M i) (M j)) := by
  rw [areNonlinearlySeparable_iff]
  refine exists_congr fun M ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h i j hij ↦ ?_, fun hp i ↦ ?_⟩
  · dsimp; rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro x ⟨hx₁, hx₂⟩
    have hxU : x ∈ M i ∩ ⋃ (j' : Fin k) (_ : j' ≠ i), M j' :=
      ⟨hx₁, mem_iUnion₂.mpr ⟨j, hij.symm, hx₂⟩⟩
    rw [h i] at hxU; exact hxU
  · rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hx₁, hxU⟩
    rcases mem_iUnion₂.mp hxU with ⟨j, hji, hx₂⟩
    exact Disjoint.notMem_of_mem_left (hp hji.symm) hx₁ hx₂

/-- Non-linear separability is monotone under componentwise subset inclusion. -/
theorem AreNonlinearlySeparable.mono {Ω Ω' : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (h : AreNonlinearlySeparable Ω) (hsub : ∀ i, Ω' i ⊆ Ω i) :
    AreNonlinearlySeparable Ω' := by
  rcases areNonlinearlySeparable_iff_pairwiseDisjoint.mp h with ⟨M, hsm, hM, hdisj⟩
  exact areNonlinearlySeparable_iff_pairwiseDisjoint.mpr
    ⟨M, hsm, fun i ↦ (hsub i).trans (hM i), hdisj⟩

/-- Non-linearly separable subsets of $\mathbb{R}^n$ are pairwise disjoint. -/
theorem AreNonlinearlySeparable.pairwise_disjoint {Ω : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (h : AreNonlinearlySeparable Ω) : Pairwise (fun i j ↦ Disjoint (Ω i) (Ω j)) := by
  rcases areNonlinearlySeparable_iff_pairwiseDisjoint.mp h with ⟨M, _, hM, hdisj⟩
  exact fun i j hij ↦ (hdisj hij).mono (hM i) (hM j)

private theorem pairwise_disjoint_pair {α : Type*} {A B : Set α} (hd : Disjoint A B) :
    Pairwise (fun i j : Fin 2 ↦ Disjoint (![A, B] i) (![A, B] j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simpa using hd
  · simpa using hd.symm
  · exact absurd rfl hij

/-- Every open affine half-space `{x | ⟪v, x⟫ < c}` with nonzero normal `v ≠ 0` has smooth
(`C^∞`) boundary. -/
theorem hasSmoothBoundary_openHalfSpace_lt {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (c : ℝ) :
    EuclideanGeometry.HasSmoothBoundary ∞ {x : EuclideanSpace ℝ (Fin n) | ⟪v, x⟫ < c} := by
  let φ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪v, x⟫ - c
  have hρ_eq : ρ = fun x ↦ φ x - c := rfl
  refine EuclideanGeometry.hasSmoothBoundary_iff.mpr
    ⟨isOpen_lt (continuous_const.inner continuous_id) continuous_const, fun x₀ hx₀ ↦ ?_⟩
  refine EuclideanGeometry.hasSmoothBoundaryAt_iff.mpr
    ⟨hx₀, Set.univ, ρ, EuclideanGeometry.isLocalDefiningFun_iff.mpr
      ⟨isOpen_univ, mem_univ x₀, ?_, ?_, fun _ _ ↦ sub_lt_zero.symm⟩⟩
  · rw [hρ_eq]; exact (φ.contDiff.sub contDiff_const).contDiffOn
  · have hgrad : HasGradientAt ρ v x₀ := by
      rw [hasGradientAt_iff_hasFDerivAt, hρ_eq]; simpa [φ] using φ.hasFDerivAt.sub_const c
    rwa [hgrad.gradient]

/-- Every open affine half-space `{x | c < ⟪v, x⟫}` with nonzero normal `v ≠ 0` has smooth
(`C^∞`) boundary. -/
theorem hasSmoothBoundary_openHalfSpace_gt {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) (c : ℝ) :
    EuclideanGeometry.HasSmoothBoundary ∞ {x : EuclideanSpace ℝ (Fin n) | c < ⟪v, x⟫} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | c < ⟪v, x⟫} =
      {x : EuclideanSpace ℝ (Fin n) | ⟪-v, x⟫ < -c} := by
    ext x; simp [inner_neg_left, neg_lt_neg_iff]
  exact heq ▸ hasSmoothBoundary_openHalfSpace_lt (neg_ne_zero.mpr hv) (-c)

/-- Any compact linearly separable pair of subsets in $\mathbb{R}^n$ is non-linearly separable. -/
theorem AreLinearlySeparable.areNonlinearlySeparable_of_isCompact
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsCompact Ω₁) (h₂ : IsCompact Ω₂) (hsep : AreLinearlySeparable Ω₁ Ω₂) :
    AreNonlinearlySeparable ![Ω₁, Ω₂] := by
  rw [areNonlinearlySeparable_iff_pairwiseDisjoint]
  rcases Ω₁.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
  · exact ⟨![∅, Set.univ], fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp,
      pairwise_disjoint_pair (by simp)⟩
  · rcases Ω₂.eq_empty_or_nonempty with rfl | ⟨x₂, hx₂⟩
    · exact ⟨![Set.univ, ∅], fun i ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> simp,
        pairwise_disjoint_pair (by simp)⟩
    · obtain ⟨v, c, hv₁, hv₂⟩ := (areLinearlySeparable_iff_exists_hyperplane h₁ h₂).mp hsep
      have hv : v ≠ 0 := by
        rintro rfl
        have hlt₁ := hv₁ x₁ hx₁; have hlt₂ := hv₂ x₂ hx₂
        simp at hlt₁ hlt₂; linarith
      refine ⟨![{x | ⟪v, x⟫ < c}, {x | c < ⟪v, x⟫}], fun i ↦ ?_, fun i ↦ ?_,
        pairwise_disjoint_pair (disjoint_left.mpr fun _ hxL hxR ↦
          lt_asymm (mem_ofPred.mp hxL) (mem_ofPred.mp hxR))⟩
      · fin_cases i
        · simpa using hasSmoothBoundary_openHalfSpace_lt hv c
        · simpa using hasSmoothBoundary_openHalfSpace_gt hv c
      · fin_cases i
        · exact hv₁
        · exact hv₂

private theorem hasSmoothBoundary_of_isSmoothBoundedDomain
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : TauCeti.PDE.IsSmoothBoundedDomain U) :
    EuclideanGeometry.HasSmoothBoundary ∞ U := by
  rcases TauCeti.PDE.isSmoothBoundedDomain_iff.mp hU with ⟨hopen, _, hcharts⟩
  refine EuclideanGeometry.hasSmoothBoundary_iff.mpr ⟨hopen, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨V, φ, hV, hxV, hφ, _, hgrad, hchart⟩ := hcharts x₀ hx₀
  refine EuclideanGeometry.hasSmoothBoundaryAt_iff.mpr
    ⟨hx₀, V, φ, EuclideanGeometry.isLocalDefiningFun_iff.mpr
      ⟨hV, hxV, hφ.contDiffOn, hgrad, fun x hx ↦ ?_⟩⟩
  have hmem := Set.ext_iff.mp hchart x
  exact ⟨fun hxU ↦ (hmem.mp ⟨hx, hxU⟩).2, fun hxφ ↦ (hmem.mpr ⟨hx, hxφ⟩).2⟩

private theorem center_mem_convexHull_sphere (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 ≤ r) :
    c ∈ convexHull ℝ (Metric.sphere c r) := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have hp : c + r • e₀ ∈ Metric.sphere c r := by
    rw [Metric.mem_sphere, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr, he₀, mul_one]
  have hq : c - r • e₀ ∈ Metric.sphere c r := by
    rw [Metric.mem_sphere, sub_eq_add_neg, dist_self_add_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hr, he₀, mul_one]
  have hmid : (1 / 2 : ℝ) • (c + r • e₀) + (1 / 2 : ℝ) • (c - r • e₀) = c := by module
  have hmem : (1 / 2 : ℝ) • (c + r • e₀) + (1 / 2 : ℝ) • (c - r • e₀) ∈
      convexHull ℝ (Metric.sphere c r) :=
    (convex_convexHull ℝ (Metric.sphere c r)) (subset_convexHull ℝ _ hp)
      (subset_convexHull ℝ _ hq) (by norm_num) (by norm_num) (by norm_num)
  rwa [hmid] at hmem

/-- Concentric spheres of nonnegative radii in $\mathbb{R}^n$ (`n ≥ 1`) share their common center
in both convex hulls and are therefore not linearly separable. -/
theorem not_areLinearlySeparable_concentricSpheres (hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    ¬ AreLinearlySeparable (Metric.sphere c r₁) (Metric.sphere c r₂) := fun hsep ↦
  Disjoint.notMem_of_mem_left (areLinearlySeparable_iff_disjoint.mp hsep)
    (center_mem_convexHull_sphere hn c hr₁) (center_mem_convexHull_sphere hn c hr₂)

/-- Distinct concentric spheres of positive radii `0 < r₁ < r₂` in $\mathbb{R}^n$ are non-linearly
separable via an open ball and a disjoint open spherical shell. -/
theorem areNonlinearlySeparable_concentricSpheres
    (c : EuclideanSpace ℝ (Fin n)) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    AreNonlinearlySeparable ![Metric.sphere c r₁, Metric.sphere c r₂] := by
  rw [areNonlinearlySeparable_iff_pairwiseDisjoint]
  let m₁ : ℝ := (2 * r₁ + r₂) / 3
  let m₂ : ℝ := (r₁ + 2 * r₂) / 3
  let M₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball c m₁
  let M₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball c (r₂ + 1) \ Metric.closedBall c m₂
  have hd : Disjoint M₀ M₁ := by
    refine disjoint_left.mpr fun x hx₀ hx₁ ↦ hx₁.2 ?_
    rw [Metric.mem_ball] at hx₀; rw [Metric.mem_closedBall]
    dsimp [m₁, m₂] at hx₀ ⊢; linarith
  refine ⟨![M₀, M₁], fun i ↦ ?_, fun i ↦ ?_, pairwise_disjoint_pair hd⟩
  · fin_cases i
    · simpa [M₀] using
        (EuclideanGeometry.hasSmoothBoundary_ball c (by dsimp [m₁]; linarith : 0 < m₁)).of_le
          le_top
    · simpa [M₁] using hasSmoothBoundary_of_isSmoothBoundedDomain
        (TauCeti.PDE.isSmoothBoundedDomain_ball_diff_closedBall c
          (by dsimp [m₂]; linarith : 0 < m₂) (by dsimp [m₂]; linarith : m₂ < r₂ + 1))
  · fin_cases i
    · intro x hx
      simp only [Fin.zero_eta, Matrix.cons_val_zero, Metric.mem_sphere] at hx
      simp only [Fin.zero_eta, Matrix.cons_val_zero, M₀, Metric.mem_ball, hx]
      dsimp [m₁]; linarith
    · intro x hx
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Metric.mem_sphere] at hx
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, M₁, Set.mem_sdiff,
        Metric.mem_ball, Metric.mem_closedBall, hx, not_le]
      dsimp [m₂]; exact ⟨by linarith, by linarith⟩

/-- The concentric spheres of radii `1` and `2` centered at the origin in $\mathbb{R}^n$ (`n ≥ 1`)
are not linearly separable. -/
theorem not_areLinearlySeparable_concentricCircles (hn : 1 ≤ n) :
    ¬ AreLinearlySeparable (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 2) :=
  not_areLinearlySeparable_concentricSpheres hn 0 zero_le_one zero_le_two

/-- The concentric spheres of radii `1` and `2` centered at the origin in $\mathbb{R}^n$ are
non-linearly separable. -/
theorem areNonlinearlySeparable_concentricCircles :
    AreNonlinearlySeparable ![Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 2] :=
  areNonlinearlySeparable_concentricSpheres 0 zero_lt_one one_lt_two

/-- Strictness of non-linear over linear separability on compact sets in $\mathbb{R}^n$ (`n ≥ 1`),
witnessed by concentric spheres of radii `1` and `2`. -/
theorem exists_compact_areNonlinearlySeparable_not_areLinearlySeparable (hn : 1 ≤ n) :
    ∃ Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n)), IsCompact Ω₁ ∧ IsCompact Ω₂ ∧
      AreNonlinearlySeparable ![Ω₁, Ω₂] ∧ ¬ AreLinearlySeparable Ω₁ Ω₂ :=
  ⟨Metric.sphere 0 1, Metric.sphere 0 2, isCompact_sphere 0 1, isCompact_sphere 0 2,
    areNonlinearlySeparable_concentricCircles, not_areLinearlySeparable_concentricCircles hn⟩

end Separability

/-! ### Section 3.1.1: One-Hot Encodings, Variance Splitting, and Finite Random Forests -/

section EmpiricalForest

variable {ι : Type*} {n L : ℕ}

/-- Every one-hot class encoding vector in $\mathbb{R}^L$ has unit Euclidean norm. -/
@[simp]
theorem norm_oneHotEncoding (L : ℕ) (c : Fin L) : ‖oneHotEncoding L c‖ = 1 := by
  have hsq : ‖oneHotEncoding L c‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, oneHotEncoding_def, EuclideanSpace.inner_single_left]; simp
  nlinarith [norm_nonneg (oneHotEncoding L c)]

/-- Inner product of two one-hot encoding vectors equals the Kronecker delta of their labels. -/
theorem inner_oneHotEncoding (c₁ c₂ : Fin L) :
    ⟪oneHotEncoding L c₁, oneHotEncoding L c₂⟫ = if c₁ = c₂ then 1 else 0 := by
  rw [oneHotEncoding_def L c₁, EuclideanSpace.inner_single_left, oneHotEncoding_apply]
  by_cases h : c₁ = c₂ <;> simp [h]

private theorem regionSamples_union [DecidableEq ι] (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))) :
    regionSamples I x (Ω₁ ∪ Ω₂) = regionSamples I x Ω₁ ∪ regionSamples I x Ω₂ := by
  ext i; simp [and_or_left]

private theorem disjoint_regionSamples (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n))
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hdisj : Disjoint Ω₁ Ω₂) :
    Disjoint (regionSamples I x Ω₁) (regionSamples I x Ω₂) :=
  Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
    Disjoint.notMem_of_mem_left hdisj (mem_regionSamples.mp hi₁).2 (mem_regionSamples.mp hi₂).2

private theorem card_smul_empiricalRegionMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → E) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ((regionSamples I x Ω).card : ℝ) • empiricalRegionMean I x f Ω =
      ∑ i ∈ regionSamples I x Ω, f (x i) := by
  rw [empiricalRegionMean_def]
  rcases (regionSamples I x Ω).eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  · rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hne.card_pos.ne'), one_smul]

/-- Empirical bias-variance decomposition of squared norm deviations from a reference vector `v`. -/
theorem sum_norm_sub_sq_eq_empiricalRegionSqError_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → E) (Ω : Set (EuclideanSpace ℝ (Fin n))) (v : E) :
    ∑ i ∈ regionSamples I x Ω, ‖f (x i) - v‖ ^ 2 =
      empiricalRegionSqError I x f Ω +
        ((regionSamples I x Ω).card : ℝ) * ‖empiricalRegionMean I x f Ω - v‖ ^ 2 := by
  let S := regionSamples I x Ω
  let m := empiricalRegionMean I x f Ω
  rw [empiricalRegionSqError_def]
  change ∑ i ∈ S, ‖f (x i) - v‖ ^ 2 = (∑ i ∈ S, ‖f (x i) - m‖ ^ 2) + (S.card : ℝ) * ‖m - v‖ ^ 2
  have hsum_zero : ∑ i ∈ S, (f (x i) - m) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    exact sub_eq_zero.mpr (card_smul_empiricalRegionMean I x f Ω).symm
  have hexpand : ∀ i ∈ S, ‖f (x i) - v‖ ^ 2 =
      ‖f (x i) - m‖ ^ 2 + 2 * ⟪f (x i) - m, m - v⟫ + ‖m - v‖ ^ 2 := fun i _ ↦ by
    rw [show f (x i) - v = (f (x i) - m) + (m - v) by abel, norm_add_sq_real]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← sum_inner, hsum_zero, inner_zero_left, mul_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]

/-- Pythagorean variance-split identity: partitioning `Ω` into disjoint subregions `Ω₁` and `Ω₂`
decomposes the empirical squared error on `Ω` into `varianceSplitCost` plus the sample-weighted
squared deviations of the child empirical means from the parent mean. -/
theorem empiricalRegionSqError_eq_varianceSplitCost_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    {Ω Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω = Ω₁ ∪ Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    empiricalRegionSqError I x f Ω =
      varianceSplitCost I x f Ω₁ Ω₂ +
        ((regionSamples I x Ω₁).card : ℝ) *
          ‖empiricalRegionMean I x f Ω₁ - empiricalRegionMean I x f Ω‖ ^ 2 +
        ((regionSamples I x Ω₂).card : ℝ) *
          ‖empiricalRegionMean I x f Ω₂ - empiricalRegionMean I x f Ω‖ ^ 2 := by
  classical
  let m := empiricalRegionMean I x f Ω
  calc
    empiricalRegionSqError I x f Ω
        = ∑ i ∈ regionSamples I x (Ω₁ ∪ Ω₂), ‖f (x i) - m‖ ^ 2 := by
            rw [← hΩ, empiricalRegionSqError_def]
    _ = (∑ i ∈ regionSamples I x Ω₁, ‖f (x i) - m‖ ^ 2) +
          ∑ i ∈ regionSamples I x Ω₂, ‖f (x i) - m‖ ^ 2 := by
            rw [regionSamples_union, Finset.sum_union (disjoint_regionSamples I x hdisj)]
    _ = varianceSplitCost I x f Ω₁ Ω₂ +
          ((regionSamples I x Ω₁).card : ℝ) * ‖empiricalRegionMean I x f Ω₁ - m‖ ^ 2 +
          ((regionSamples I x Ω₂).card : ℝ) * ‖empiricalRegionMean I x f Ω₂ - m‖ ^ 2 := by
            rw [sum_norm_sub_sq_eq_empiricalRegionSqError_add,
              sum_norm_sub_sq_eq_empiricalRegionSqError_add, varianceSplitCost_def]
            ring

/-- Splitting a region `Ω` into disjoint subregions `Ω₁` and `Ω₂` never increases the empirical
squared-error variance objective. -/
theorem varianceSplitCost_le_empiricalRegionSqError
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    {Ω Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω = Ω₁ ∪ Ω₂) (hdisj : Disjoint Ω₁ Ω₂) :
    varianceSplitCost I x f Ω₁ Ω₂ ≤ empiricalRegionSqError I x f Ω := by
  rw [empiricalRegionSqError_eq_varianceSplitCost_add I x f hΩ hdisj]
  have h₁ : 0 ≤ ((regionSamples I x Ω₁).card : ℝ) *
      ‖empiricalRegionMean I x f Ω₁ - empiricalRegionMean I x f Ω‖ ^ 2 := by positivity
  have h₂ : 0 ≤ ((regionSamples I x Ω₂).card : ℝ) *
      ‖empiricalRegionMean I x f Ω₂ - empiricalRegionMean I x f Ω‖ ^ 2 := by positivity
  linarith

/-- Left and right half-spaces of an affine hyperplane split are disjoint. -/
theorem HyperplaneSplit.disjoint_halfSpaces (s : HyperplaneSplit n) :
    Disjoint s.leftHalfSpace s.rightHalfSpace :=
  disjoint_left.mpr fun _ hxL hxR ↦
    not_lt_of_ge (s.mem_leftHalfSpace.mp hxL) (s.mem_rightHalfSpace.mp hxR)

/-- Left and right half-spaces of an affine hyperplane split partition $\mathbb{R}^n$. -/
@[simp]
theorem HyperplaneSplit.union_halfSpaces (s : HyperplaneSplit n) :
    s.leftHalfSpace ∪ s.rightHalfSpace = Set.univ := by
  ext x; simp [le_or_gt]

/-- The left half-space of a hyperplane split is Borel measurable. -/
theorem HyperplaneSplit.measurableSet_leftHalfSpace (s : HyperplaneSplit n) :
    MeasurableSet s.leftHalfSpace := by
  rw [s.leftHalfSpace_def]
  exact (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet

/-- The right half-space of a hyperplane split is Borel measurable. -/
theorem HyperplaneSplit.measurableSet_rightHalfSpace (s : HyperplaneSplit n) :
    MeasurableSet s.rightHalfSpace := by
  rw [s.rightHalfSpace_def]
  exact (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet

/-- The left half-space of a hyperplane split is convex. -/
theorem HyperplaneSplit.convex_leftHalfSpace (s : HyperplaneSplit n) :
    Convex ℝ s.leftHalfSpace := by
  rw [s.leftHalfSpace_def]
  exact convex_halfSpace_le
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s.normal).toLinearMap.isLinear
    s.threshold

/-- The right half-space of a hyperplane split is convex. -/
theorem HyperplaneSplit.convex_rightHalfSpace (s : HyperplaneSplit n) :
    Convex ℝ s.rightHalfSpace := by
  rw [s.rightHalfSpace_def]
  exact convex_halfSpace_gt
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) s.normal).toLinearMap.isLinear
    s.threshold

private theorem indicator_add_detail_eq {E : Type*} [AddCommGroup E]
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (s : HyperplaneSplit n)
    (m mL mR dL dR : E) (p : EuclideanSpace ℝ (Fin n)) :
    Ω.indicator (fun _ ↦ m) p +
        ((Ω ∩ s.leftHalfSpace).indicator (fun _ ↦ mL - m) p +
          (Ω ∩ s.rightHalfSpace).indicator (fun _ ↦ mR - m) p + dL + dR) =
      ((Ω ∩ s.leftHalfSpace).indicator (fun _ ↦ mL) p + dL) +
        ((Ω ∩ s.rightHalfSpace).indicator (fun _ ↦ mR) p + dR) := by
  by_cases hp : p ∈ Ω
  · by_cases hpL : p ∈ s.leftHalfSpace
    · have hpR : p ∉ s.rightHalfSpace :=
        Disjoint.notMem_of_mem_left s.disjoint_halfSpaces hpL
      simp [hp, hpL, hpR]; abel
    · have hpR : p ∈ s.rightHalfSpace :=
        s.mem_rightHalfSpace.mpr (lt_of_not_ge (s.mem_leftHalfSpace.not.mp hpL))
      simp [hp, hpL, hpR]; abel
  · simp [hp]

/-- For every finite hyperplane partition tree `T`, its geometric wavelet decomposition equals its
leaf-mean prediction pointwise on $\mathbb{R}^n$. -/
theorem FinitePartitionTree.waveletDecomp_eq_predict
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : FinitePartitionTree n) (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    (p : EuclideanSpace ℝ (Fin n)) :
    T.waveletDecomp Ω₀ I x f p = T.predict Ω₀ I x f p := by
  induction T generalizing Ω₀ with
  | leaf =>
    rw [FinitePartitionTree.waveletDecomp_def, FinitePartitionTree.detailWaveletSum_leaf,
      add_zero, FinitePartitionTree.predict_leaf]
  | branch s l r ihl ihr =>
    rw [FinitePartitionTree.waveletDecomp_def, FinitePartitionTree.detailWaveletSum_branch,
      indicator_add_detail_eq, ← FinitePartitionTree.waveletDecomp_def,
      ← FinitePartitionTree.waveletDecomp_def, ihl, ihr, FinitePartitionTree.predict_branch]

/-- The geometric wavelet decomposition of any finite random forest equals the ensemble average of
its constituent tree predictions pointwise on $\mathbb{R}^n$. -/
theorem randomForestWaveletDecomp_eq_predict
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : ℕ}
    (F : Fin J → FinitePartitionTree n) (Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (I : Finset ι)
    (x : ι → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → E)
    (p : EuclideanSpace ℝ (Fin n)) :
    randomForestWaveletDecomp F Ω₀ I x f p = randomForestPredict F Ω₀ I x f p := by
  rw [randomForestWaveletDecomp_def, randomForestPredict_def]
  simp [FinitePartitionTree.waveletDecomp_eq_predict]

end EmpiricalForest

/-! ### Section 3.1.1: Continuum Binary Partition Trees and Geometric Wavelets -/

section ContinuumWavelets

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Summing a function over nodes at depth `k + 1` splits into left and right children of nodes at
depth `k`. -/
theorem sum_levelNodes_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (g : List Bool → M) :
    ∑ u ∈ levelNodes (k + 1), g u =
      ∑ u ∈ levelNodes k, (g (false :: u) + g (true :: u)) := by
  rw [levelNodes_succ, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_pair (by simp)
  · intro u _ v _ huv
    change Disjoint {false :: u, true :: u} {false :: v, true :: v}
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁ hw₂
    rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h <;> cases h <;> exact huv rfl

/-- There are `2^k` binary tree node addresses at depth `k`. -/
@[simp]
theorem card_levelNodes (k : ℕ) : (levelNodes k).card = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hcard : (levelNodes (k + 1)).card = ∑ _ ∈ levelNodes (k + 1), 1 := by simp
    rw [hcard, sum_levelNodes_succ, Finset.sum_const, smul_eq_mul, ih, pow_succ]

/-- Every cell region of a `BinaryPartitionTree` is contained in `T.root`. -/
theorem BinaryPartitionTree.cellRegion_subset_root (T : BinaryPartitionTree n) (u : List Bool) :
    T.cellRegion u ⊆ T.root := by
  induction u with
  | nil => rw [T.cellRegion_nil]
  | cons b v ih =>
    cases b <;> simp only [BinaryPartitionTree.cellRegion_false_cons,
      BinaryPartitionTree.cellRegion_true_cons] <;> exact inter_subset_left.trans ih

private theorem cellRegion_cons_subset (T : BinaryPartitionTree n) (b : Bool) (u : List Bool) :
    T.cellRegion (b :: u) ⊆ T.cellRegion u := by
  cases b <;> simp only [BinaryPartitionTree.cellRegion_false_cons,
    BinaryPartitionTree.cellRegion_true_cons] <;> exact inter_subset_left

/-- Left and right child cell regions of any node `u` are disjoint. -/
theorem BinaryPartitionTree.disjoint_children (T : BinaryPartitionTree n) (u : List Bool) :
    Disjoint (T.cellRegion (false :: u)) (T.cellRegion (true :: u)) := by
  rw [T.cellRegion_false_cons, T.cellRegion_true_cons]
  exact (T.split u).disjoint_halfSpaces.mono inter_subset_right inter_subset_right

/-- Left and right child cell regions of any node `u` partition `T.cellRegion u`. -/
theorem BinaryPartitionTree.union_children (T : BinaryPartitionTree n) (u : List Bool) :
    T.cellRegion (false :: u) ∪ T.cellRegion (true :: u) = T.cellRegion u := by
  rw [BinaryPartitionTree.cellRegion_false_cons, BinaryPartitionTree.cellRegion_true_cons,
    ← inter_union_distrib_left, (T.split u).union_halfSpaces, inter_univ]

/-- Every cell region of `T` is measurable whenever `T.root` is measurable. -/
theorem BinaryPartitionTree.measurableSet_cellRegion {T : BinaryPartitionTree n}
    (hroot : MeasurableSet T.root) (u : List Bool) : MeasurableSet (T.cellRegion u) := by
  induction u with
  | nil => simpa using hroot
  | cons b v ih =>
    cases b
    · rw [T.cellRegion_false_cons]; exact ih.inter (T.split v).measurableSet_leftHalfSpace
    · rw [T.cellRegion_true_cons]; exact ih.inter (T.split v).measurableSet_rightHalfSpace

/-- Every cell region of `T` is convex whenever `T.root` is convex. -/
theorem BinaryPartitionTree.convex_cellRegion {T : BinaryPartitionTree n}
    (hroot : Convex ℝ T.root) (u : List Bool) : Convex ℝ (T.cellRegion u) := by
  induction u with
  | nil => simpa using hroot
  | cons b v ih =>
    cases b
    · rw [T.cellRegion_false_cons]; exact ih.inter (T.split v).convex_leftHalfSpace
    · rw [T.cellRegion_true_cons]; exact ih.inter (T.split v).convex_rightHalfSpace

/-- Distinct nodes at the same depth `k` have disjoint cell regions. -/
theorem BinaryPartitionTree.pairwiseDisjoint_levelNodes (T : BinaryPartitionTree n) (k : ℕ) :
    (levelNodes k : Set (List Bool)).PairwiseDisjoint T.cellRegion := by
  induction k with
  | zero =>
    intro u hu v hv huv
    rw [Finset.mem_coe, levelNodes_zero, Finset.mem_singleton] at hu hv
    exact absurd (hu.trans hv.symm) huv
  | succ k ih =>
    intro u hu v hv huv
    rw [Finset.mem_coe, mem_levelNodes] at hu hv
    cases u with
    | nil => simp at hu
    | cons b₁ u₁ =>
      cases v with
      | nil => simp at hv
      | cons b₂ u₂ =>
        have hu₁ : u₁ ∈ (levelNodes k : Set (List Bool)) := by
          rw [Finset.mem_coe, mem_levelNodes]; exact Nat.succ.inj hu
        have hu₂ : u₂ ∈ (levelNodes k : Set (List Bool)) := by
          rw [Finset.mem_coe, mem_levelNodes]; exact Nat.succ.inj hv
        by_cases heq : u₁ = u₂
        · subst heq
          have hb : b₁ ≠ b₂ := fun hb ↦ huv (congrArg (· :: u₁) hb)
          cases b₁ <;> cases b₂
          · exact absurd rfl hb
          · exact T.disjoint_children u₁
          · exact (T.disjoint_children u₁).symm
          · exact absurd rfl hb
        · exact (ih hu₁ hu₂ heq).mono
            (cellRegion_cons_subset T b₁ u₁) (cellRegion_cons_subset T b₂ u₂)

/-- Cell regions at any fixed depth `k` cover `T.root`. -/
theorem BinaryPartitionTree.biUnion_levelNodes_cellRegion (T : BinaryPartitionTree n) (k : ℕ) :
    (⋃ u ∈ levelNodes k, T.cellRegion u) = T.root := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (⋃ u ∈ levelNodes (k + 1), T.cellRegion u) =
        ⋃ v ∈ levelNodes k, (T.cellRegion (false :: v) ∪ T.cellRegion (true :: v)) := by
      ext x
      simp only [levelNodes_succ, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
        mem_iUnion, mem_union]
      exact ⟨fun ⟨u, ⟨v, hv, huv⟩, hxu⟩ ↦ huv.elim (fun h ↦ ⟨v, hv, Or.inl (h ▸ hxu)⟩)
          (fun h ↦ ⟨v, hv, Or.inr (h ▸ hxu)⟩),
        fun ⟨v, hv, hx⟩ ↦ hx.elim (fun h ↦ ⟨false :: v, ⟨v, hv, Or.inl rfl⟩, h⟩)
          (fun h ↦ ⟨true :: v, ⟨v, hv, Or.inr rfl⟩, h⟩)⟩
    rw [hstep]; simp_rw [T.union_children]; exact ih

private theorem waveletL2Norm_nonneg (f : EuclideanSpace ℝ (Fin n) → E)
    (T : BinaryPartitionTree n) (u : List Bool) : 0 ≤ waveletL2Norm f T u := by
  cases u with
  | nil => simp
  | cons b v => rw [waveletL2Norm_cons]; positivity

/-- Extended-real Bochner $L^2$ norm of `detailWavelet f T u` equals
`ENNReal.ofReal (waveletL2Norm f T u)` whenever `T.root` is measurable of finite volume. -/
theorem eLpNorm_detailWavelet_eq_ofReal (f : EuclideanSpace ℝ (Fin n) → E)
    {T : BinaryPartitionTree n} (hroot : MeasurableSet T.root) (hvol : volume T.root ≠ ⊤)
    (u : List Bool) :
    MeasureTheory.eLpNorm (detailWavelet f T u) 2 volume =
      ENNReal.ofReal (waveletL2Norm f T u) := by
  cases u with
  | nil => simp
  | cons b v =>
    let Ω' := T.cellRegion (b :: v)
    let c := cellMean f Ω' - cellMean f (T.cellRegion v)
    have hmeas : NullMeasurableSet Ω' volume :=
      (T.measurableSet_cellRegion hroot (b :: v)).nullMeasurableSet
    have hvol_ne : volume Ω' ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono (T.cellRegion_subset_root (b :: v))) hvol.lt_top).ne
    rw [detailWavelet_cons, waveletL2Norm_cons]
    change MeasureTheory.eLpNorm (Ω'.indicator fun _ ↦ c) 2 volume =
      ENNReal.ofReal (‖c‖ * Real.sqrt (volume.real Ω'))
    rw [MeasureTheory.eLpNorm_indicator_const hmeas (by norm_num) ENNReal.ofNat_ne_top,
      ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm, Real.sqrt_eq_rpow, measureReal_def,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_toReal hvol_ne]
    simp

/-- Real-valued Bochner $L^2$ norm of `detailWavelet f T u` equals `waveletL2Norm f T u` whenever
`T.root` is measurable of finite volume. -/
theorem toReal_eLpNorm_detailWavelet (f : EuclideanSpace ℝ (Fin n) → E)
    {T : BinaryPartitionTree n} (hroot : MeasurableSet T.root) (hvol : volume T.root ≠ ⊤)
    (u : List Bool) :
    (MeasureTheory.eLpNorm (detailWavelet f T u) 2 volume).toReal = waveletL2Norm f T u := by
  rw [eLpNorm_detailWavelet_eq_ofReal f hroot hvol u,
    ENNReal.toReal_ofReal (waveletL2Norm_nonneg f T u)]

/-- Multiscale continuum geometric wavelet telescoping identity up to depth `k`: adding the father
wavelet and all detail wavelets down to depth `k` recovers the piecewise-constant level-`k` cell
mean approximation. -/
theorem fatherWavelet_add_sum_detailWavelet (f : EuclideanSpace ℝ (Fin n) → E)
    (T : BinaryPartitionTree n) (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    fatherWavelet f T x +
        ∑ m ∈ Finset.range k, ∑ u ∈ levelNodes m,
          (detailWavelet f T (false :: u) x + detailWavelet f T (true :: u) x) =
      ∑ u ∈ levelNodes k, (T.cellRegion u).indicator (fun _ ↦ cellMean f (T.cellRegion u)) x := by
  induction k with
  | zero => simp [fatherWavelet_apply]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, ← Finset.sum_add_distrib, sum_levelNodes_succ]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [detailWavelet_cons, detailWavelet_cons, T.cellRegion_false_cons, T.cellRegion_true_cons]
    simpa using indicator_add_detail_eq (T.cellRegion u) (T.split u)
      (cellMean f (T.cellRegion u))
      (cellMean f (T.cellRegion u ∩ (T.split u).leftHalfSpace))
      (cellMean f (T.cellRegion u ∩ (T.split u).rightHalfSpace)) 0 0 x

/-- At any point `x ∈ T.cellRegion u` with `u ∈ levelNodes k`, the level-`k` cell-mean sum
evaluates to `cellMean f (T.cellRegion u)`. -/
theorem sum_levelNodes_indicator_cellMean_of_mem (f : EuclideanSpace ℝ (Fin n) → E)
    (T : BinaryPartitionTree n) {k : ℕ} {u : List Bool} {x : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ levelNodes k) (hx : x ∈ T.cellRegion u) :
    (∑ v ∈ levelNodes k, (T.cellRegion v).indicator (fun _ ↦ cellMean f (T.cellRegion v)) x) =
      cellMean f (T.cellRegion u) := by
  rw [Finset.sum_eq_single u]
  · simp [hx]
  · intro v hv hvu
    have hx_not : x ∉ T.cellRegion v :=
      Disjoint.notMem_of_mem_left (T.pairwiseDisjoint_levelNodes k hu hv hvu.symm) hx
    simp [hx_not]
  · intro hu_not; exact absurd hu hu_not

end ContinuumWavelets

end Papers.arxiv_2105_06849

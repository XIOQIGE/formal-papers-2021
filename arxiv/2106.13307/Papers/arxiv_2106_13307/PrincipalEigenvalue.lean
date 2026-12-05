module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13307.HelmholtzAsymptotics
public import Papers.arxiv_2106_13307.SpectralSemigroup
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2106_13307.DysonPDE
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Principal Eigenvalue, Spectral Gap, and Continuous Eigenfunction Representatives

Formalizes the principal eigenvalue `λ₀ > 0` (`principalEigenvalue`), spectral gap `ϰ > 0`
(`spectralGap`), spectral projection vanishing below `-2λ₀` and on `(-∞, -2(λ₀ - ϰ)) \ {-2λ₀}`,
and continuous pointwise representatives `eigenRep` satisfying `ψ = K_λ ⋆ (v ψ)` from Sections 1–2
(`main.tex` lines 143–145, 213, 360, 616) of Koralov and Vainberg, *Global Limit Theorem for
Parabolic Equations with a Potential* (`arXiv:2106.13307v2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Distributions ENNReal LinearPMap NNReal ZeroAtInfty

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Principal Eigenvalue `λ₀` and Spectral Gap `ϰ` -/

section PrincipalEigenvalueAndGap

variable {d : ℕ}

private abbrev stationaryPVM {v : Space d → ℝ} {R : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R) :
    TauCeti.ProjValMeasure ℝ (Lp ℂ 2 (volume : Measure (Space d))) :=
  (minusTwoStationaryPMap hv_cont hv_supp).realSpectralPVM
    (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp)

/-- Set of strictly positive `H²(ℝᵈ)` eigenvalues of `stationaryOp = (1/2) Δ + v`. -/
def positiveEigenvalues {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) : Set ℝ :=
  {lam : ℝ | 0 < lam ∧ ∃ u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)),
    u ≠ 0 ∧ stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u}

/-- Defining membership characterization of `positiveEigenvalues`. -/
theorem mem_positiveEigenvalues_iff {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) (lam : ℝ) :
    lam ∈ positiveEigenvalues hv_cont hv_supp ↔
      0 < lam ∧ ∃ u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)),
        u ≠ 0 ∧ stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u := by
  unfold positiveEigenvalues; rfl

/-- Principal (largest) positive eigenvalue `λ₀` of `L = (1/2) Δ + v` (`main.tex` line 143). -/
def principalEigenvalue {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) : ℝ :=
  sSup (positiveEigenvalues hv_cont hv_supp)

/-- Defining formula for `principalEigenvalue`. -/
theorem principalEigenvalue_def {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) :
    principalEigenvalue hv_cont hv_supp = sSup (positiveEigenvalues hv_cont hv_supp) := by
  unfold principalEigenvalue; rfl

/-- Under `HasPositiveEigenvalue`, `principalEigenvalue` is positive and is attained as the maximum
element of `positiveEigenvalues`. -/
theorem principalEigenvalue_mem_and_max [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    principalEigenvalue hv_cont hv_supp ∈ positiveEigenvalues hv_cont hv_supp ∧
      ∀ lam ∈ positiveEigenvalues hv_cont hv_supp, lam ≤ principalEigenvalue hv_cont hv_supp := by
  obtain ⟨lam₁, hlam₁_pos, u₁, hu₁_ne, hu₁_eig⟩ :=
    (hasPositiveEigenvalue_iff hv_cont hv_supp).mp hpos
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  let S₁ : Set ℝ := {lam ∈ positiveEigenvalues hv_cont hv_supp | lam₁ ≤ lam}
  have hS₁_fin : S₁.Finite := (finite_stationaryOp_eigenvalues_ge hv_cont hR hv_supp
    hlam₁_pos).subset fun lam h ↦ ⟨h.2, ((mem_positiveEigenvalues_iff hv_cont hv_supp lam).mp
      h.1).2⟩
  have hlam₁_mem : lam₁ ∈ positiveEigenvalues hv_cont hv_supp :=
    (mem_positiveEigenvalues_iff hv_cont hv_supp lam₁).mpr ⟨hlam₁_pos, u₁, hu₁_ne, hu₁_eig⟩
  have hS₁_ne : S₁.Nonempty := ⟨lam₁, hlam₁_mem, le_rfl⟩
  let F₁ : Finset ℝ := hS₁_fin.toFinset
  have hF₁_ne : F₁.Nonempty := hS₁_fin.toFinset_nonempty.mpr hS₁_ne
  let lam₀ : ℝ := F₁.max' hF₁_ne
  have hlam₀_mem : lam₀ ∈ positiveEigenvalues hv_cont hv_supp :=
    ((hS₁_fin.mem_toFinset).mp (F₁.max'_mem hF₁_ne)).1
  have hlam₀_ge₁ : lam₁ ≤ lam₀ := ((hS₁_fin.mem_toFinset).mp (F₁.max'_mem hF₁_ne)).2
  have hmax : ∀ lam ∈ positiveEigenvalues hv_cont hv_supp, lam ≤ lam₀ := fun lam hlam ↦ by
    rcases le_or_gt lam lam₁ with hle | hgt
    · exact hle.trans hlam₀_ge₁
    · exact F₁.le_max' lam ((hS₁_fin.mem_toFinset).mpr ⟨hlam, hgt.le⟩)
  have hbdd : BddAbove (positiveEigenvalues hv_cont hv_supp) := ⟨lam₀, hmax⟩
  have hsup : principalEigenvalue hv_cont hv_supp = lam₀ := by
    rw [principalEigenvalue_def]
    exact le_antisymm (csSup_le ⟨lam₁, hlam₁_mem⟩ hmax) (le_csSup hbdd hlam₀_mem)
  rw [hsup]
  exact ⟨hlam₀_mem, hmax⟩

theorem principalEigenvalue_pos [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    0 < principalEigenvalue hv_cont hv_supp :=
  ((mem_positiveEigenvalues_iff hv_cont hv_supp _).mp
    (principalEigenvalue_mem_and_max hv_cont hv_supp hpos).1).1

theorem principalEigenvalue_le_bound [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R M : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) :
    principalEigenvalue hv_cont hv_supp ≤ M := by
  obtain ⟨_, u, hu_ne, hu_eig⟩ := (mem_positiveEigenvalues_iff hv_cont hv_supp _).mp
    (principalEigenvalue_mem_and_max hv_cont hv_supp hpos).1
  exact stationaryOp_eigenvalue_le hv_cont hv_supp hM hvM ⟨u, hu_ne, hu_eig⟩

/-- All real spectral points of `minusTwoStationaryPMap` lie in `[-2λ₀, ∞)`. -/
theorem preimage_ofReal_spectrum_subset_Ici_neg_two_principal [NeZero d]
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    Complex.ofReal ⁻¹' (minusTwoStationaryPMap hv_cont hv_supp).spectrum ⊆
      Set.Ici (-2 * principalEigenvalue hv_cont hv_supp) := by
  intro r hr
  rw [Set.mem_Ici]
  by_contra! hlt
  have hlam₀_pos : 0 < principalEigenvalue hv_cont hv_supp :=
    principalEigenvalue_pos hv_cont hv_supp hpos
  have hmu_gt : principalEigenvalue hv_cont hv_supp < -r / 2 := by linarith
  have hmu_pos : 0 < -r / 2 := hlam₀_pos.trans hmu_gt
  have hspec : ((-2 * (-r / 2) : ℝ) : ℂ) ∈ (minusTwoStationaryPMap hv_cont hv_supp).spectrum := by
    simpa [show -2 * (-r / 2) = r by ring] using hr
  have heig :=
    ((positive_eigenvalue_iff_neg_two_mul_mem_spectrum hv_cont hv_supp hmu_pos).1).mpr hspec
  have hle := (principalEigenvalue_mem_and_max hv_cont hv_supp hpos).2 (-r / 2)
    ((mem_positiveEigenvalues_iff hv_cont hv_supp (-r / 2)).mpr ⟨hmu_pos, heig⟩)
  linarith

/-- Vanishing of the spectral projection of `minusTwoStationaryPMap` on `(-∞, -2λ₀)`. -/
theorem proj_Iio_principalEigenvalue_eq_zero [NeZero d]
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ} (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    ((minusTwoStationaryPMap hv_cont hv_supp).realSpectralPVM
      (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp)).proj
      (Set.Iio (-2 * principalEigenvalue hv_cont hv_supp)) measurableSet_Iio = 0 := by
  refine LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum
    (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp) measurableSet_Iio ?_
  rw [Set.disjoint_left]
  intro r hr hspec
  have hge := preimage_ofReal_spectrum_subset_Ici_neg_two_principal hv_cont hv_supp hpos hspec
  simp only [Set.mem_Iio, Set.mem_Ici] at hr hge
  linarith

private noncomputable def subPrincipalEigenvalues {v : Space d → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : Space d) R) : Set ℝ :=
  {lam ∈ positiveEigenvalues hv_cont hv_supp | lam < principalEigenvalue hv_cont hv_supp}

/-- Spectral gap `ϰ > 0` between `λ₀` and the rest of the spectrum (`main.tex` lines 360, 616):
`λ₀ - λ₁` if there is a positive eigenvalue `λ₁ < λ₀`, and `λ₀` otherwise. -/
def spectralGap {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R) : ℝ :=
  by
    classical
    exact if (subPrincipalEigenvalues hv_cont hv_supp).Nonempty
      then principalEigenvalue hv_cont hv_supp - sSup (subPrincipalEigenvalues hv_cont hv_supp)
      else principalEigenvalue hv_cont hv_supp

theorem spectralGap_pos_and_le [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    0 < spectralGap hv_cont hv_supp ∧
      spectralGap hv_cont hv_supp ≤ principalEigenvalue hv_cont hv_supp := by
  classical
  have hR : 0 < R := pos_radius_of_hasPositiveEigenvalue hv_cont hv_supp hpos
  have hlam₀_pos : 0 < principalEigenvalue hv_cont hv_supp :=
    principalEigenvalue_pos hv_cont hv_supp hpos
  let T := subPrincipalEigenvalues hv_cont hv_supp
  dsimp only [spectralGap]
  split_ifs with hT
  · obtain ⟨lam₂, hlam₂_mem⟩ := hT
    have hlam₂_pos : 0 < lam₂ :=
      ((mem_positiveEigenvalues_iff hv_cont hv_supp lam₂).mp hlam₂_mem.1).1
    let S₂ : Set ℝ := {lam ∈ T | lam₂ ≤ lam}
    have hS₂_fin : S₂.Finite := (finite_stationaryOp_eigenvalues_ge hv_cont hR hv_supp
      hlam₂_pos).subset fun lam h ↦ ⟨h.2, ((mem_positiveEigenvalues_iff hv_cont hv_supp lam).mp
        h.1.1).2⟩
    have hS₂_ne : S₂.Nonempty := ⟨lam₂, hlam₂_mem, le_rfl⟩
    let F₂ : Finset ℝ := hS₂_fin.toFinset
    have hF₂_ne : F₂.Nonempty := hS₂_fin.toFinset_nonempty.mpr hS₂_ne
    let lam₁ : ℝ := F₂.max' hF₂_ne
    have hlam₁_mem : lam₁ ∈ T := ((hS₂_fin.mem_toFinset).mp (F₂.max'_mem hF₂_ne)).1
    have hlam₁_ge₂ : lam₂ ≤ lam₁ := ((hS₂_fin.mem_toFinset).mp (F₂.max'_mem hF₂_ne)).2
    have hmax : ∀ lam ∈ T, lam ≤ lam₁ := fun lam hlam ↦ by
      rcases le_or_gt lam lam₂ with hle | hgt
      · exact hle.trans hlam₁_ge₂
      · exact F₂.le_max' lam ((hS₂_fin.mem_toFinset).mpr ⟨hlam, hgt.le⟩)
    have hsup : sSup T = lam₁ :=
      le_antisymm (csSup_le ⟨lam₂, hlam₂_mem⟩ hmax) (le_csSup ⟨lam₁, hmax⟩ hlam₁_mem)
    rw [hsup]
    have hlam₁_pos : 0 < lam₁ :=
      ((mem_positiveEigenvalues_iff hv_cont hv_supp lam₁).mp hlam₁_mem.1).1
    exact ⟨sub_pos.mpr hlam₁_mem.2, by linarith⟩
  · exact ⟨hlam₀_pos, le_rfl⟩

theorem spectralGap_pos [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    0 < spectralGap hv_cont hv_supp :=
  (spectralGap_pos_and_le hv_cont hv_supp hpos).1

theorem spectralGap_le_principalEigenvalue [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    spectralGap hv_cont hv_supp ≤ principalEigenvalue hv_cont hv_supp :=
  (spectralGap_pos_and_le hv_cont hv_supp hpos).2

/-- The open spectral interval `(-∞, -2(λ₀ - ϰ))` meets the spectrum of `minusTwoStationaryPMap`
only at `-2λ₀`, so its spectral projection equals the singleton projection `Q({-2λ₀})`. -/
theorem proj_Iio_principal_sub_gap_eq [NeZero d] {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hpos : HasPositiveEigenvalue hv_cont hv_supp) :
    let Q := (minusTwoStationaryPMap hv_cont hv_supp).realSpectralPVM
      (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp)
    let r₁ := -2 * (principalEigenvalue hv_cont hv_supp - spectralGap hv_cont hv_supp)
    Q.proj (Set.Iio r₁) measurableSet_Iio =
      Q.proj {-2 * principalEigenvalue hv_cont hv_supp} (measurableSet_singleton _) := by
  classical
  intro Q r₁
  let lam₀ := principalEigenvalue hv_cont hv_supp
  let gap := spectralGap hv_cont hv_supp
  have hgap_pos : 0 < gap := spectralGap_pos hv_cont hv_supp hpos
  have hgap_le : gap ≤ lam₀ := spectralGap_le_principalEigenvalue hv_cont hv_supp hpos
  have hr₀_lt : -2 * lam₀ < r₁ := by dsimp [r₁, lam₀, gap]; linarith
  let B : Set ℝ := Set.Iio r₁ \ {-2 * lam₀}
  have hB_meas : MeasurableSet B := measurableSet_Iio.diff (measurableSet_singleton _)
  have hB_proj0 : Q.proj B hB_meas = 0 := by
    refine LinearPMap.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum
      (isSelfAdjoint_minusTwoStationaryPMap hv_cont hv_supp) hB_meas ?_
    rw [Set.disjoint_left]
    intro r ⟨hr_lt, hr_ne⟩ hspec
    have hr_neg : r < 0 := by
      have hr₁_le : r₁ ≤ 0 := by dsimp [r₁, lam₀, gap]; linarith
      exact hr_lt.trans_le hr₁_le
    have hmu_pos : 0 < -r / 2 := by linarith
    have hspec' : ((-2 * (-r / 2) : ℝ) : ℂ) ∈ (minusTwoStationaryPMap hv_cont hv_supp).spectrum :=
      by simpa [show -2 * (-r / 2) = r by ring] using hspec
    have heig :=
      ((positive_eigenvalue_iff_neg_two_mul_mem_spectrum hv_cont hv_supp hmu_pos).1).mpr hspec'
    have hmu_mem0 : -r / 2 ∈ positiveEigenvalues hv_cont hv_supp :=
      (mem_positiveEigenvalues_iff hv_cont hv_supp (-r / 2)).mpr ⟨hmu_pos, heig⟩
    have hmu_le := (principalEigenvalue_mem_and_max hv_cont hv_supp hpos).2 (-r / 2) hmu_mem0
    have hmu_ne : -r / 2 ≠ lam₀ := fun hEq ↦ hr_ne (Set.mem_singleton_iff.mpr (by linarith))
    have hmu_mem : -r / 2 ∈ subPrincipalEigenvalues hv_cont hv_supp :=
      ⟨hmu_mem0, lt_of_le_of_ne hmu_le hmu_ne⟩
    have hnon : (subPrincipalEigenvalues hv_cont hv_supp).Nonempty := ⟨-r / 2, hmu_mem⟩
    have hgap_eq : gap = lam₀ - sSup (subPrincipalEigenvalues hv_cont hv_supp) := by
      dsimp [gap]; unfold spectralGap
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hnon h]
    have hr₁_eq : r₁ = -2 * sSup (subPrincipalEigenvalues hv_cont hv_supp) := by
      dsimp [r₁]; change -2 * (lam₀ - gap) = _; rw [hgap_eq]; ring
    have hbdd : BddAbove (subPrincipalEigenvalues hv_cont hv_supp) :=
      ⟨lam₀, fun lam h ↦ h.2.le⟩
    have hle_sup : -r / 2 ≤ sSup (subPrincipalEigenvalues hv_cont hv_supp) := le_csSup hbdd hmu_mem
    rw [Set.mem_Iio] at hr_lt
    linarith
  have hsplit : Set.Iio r₁ = {-2 * lam₀} ∪ B := by
    ext r; simp only [B, Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · intro hr; by_cases heq : r = -2 * lam₀ <;> [exact Or.inl heq; exact Or.inr ⟨hr, heq⟩]
    · rintro (rfl | ⟨hr, _⟩); exacts [hr₀_lt, hr]
  have hdisj : Disjoint ({-2 * lam₀} : Set ℝ) B := disjoint_sdiff_self_right
  rw [Q.proj_congr hsplit measurableSet_Iio ((measurableSet_singleton _).union hB_meas),
    Q.proj_union (measurableSet_singleton _) hB_meas hdisj, hB_proj0, add_zero]

end PrincipalEigenvalueAndGap

/-! ### 2. Continuous Representatives, Semigroup Action, and Helmholtz Identity -/

section ContinuousEigenfunctionRepresentatives

variable {d : ℕ}

private lemma p0_one_sub_le_two {x₀ x y : Space d} (hx : ‖x - x₀‖ ≤ 1) :
    p0 1 (x - y) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / 2) *
      TauCeti.heatKernel 1 (x₀ - y) := by
  rw [p0_eq, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, mul_one,
    show 4 * Real.pi * 1 = 2 * (2 * Real.pi) by ring,
    Real.mul_rpow zero_le_two (by positivity : 0 ≤ 2 * Real.pi)]
  have hpow : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add zero_lt_two, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hexp : Real.exp (-‖x - y‖ ^ 2 / (2 * 1)) ≤
      Real.exp (1 / 2) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * 1)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub x₀ x y
    have hsq0 : ‖x₀ - y‖ ^ 2 ≤ (‖x₀ - x‖ + ‖x - y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq1 : ‖x₀ - x‖ ^ 2 ≤ 1 := by
      have : ‖x₀ - x‖ = ‖x - x₀‖ := norm_sub_rev x₀ x
      nlinarith [norm_nonneg (x - x₀)]
    have hsq2 : ‖x₀ - y‖ ^ 2 ≤ 2 * ‖x₀ - x‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x₀ - x‖ - ‖x - y‖), hsq0]
    linarith
  calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * 1))
      = ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2)) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * 1))) := by
        rw [hpow, one_mul]
    _ ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2)) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
            (Real.exp (1 / 2) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * 1)))) := by gcongr
    _ = _ := by ring

private lemma integrable_heatKernel_one_mul_Lp (x₀ : Space d)
    (φ : Lp ℝ 2 (volume : Measure (Space d))) :
    Integrable (fun y : Space d ↦ TauCeti.heatKernel 1 (x₀ - y) * ‖φ y‖) volume := by
  have hk_sq : Integrable (fun y : Space d ↦ TauCeti.heatKernel 1 (x₀ - y) ^ 2) volume := by
    have h1 : Integrable (fun y ↦ p0 2 (x₀ - y) ^ 2) volume := Integrable.of_integral_ne_zero <| by
      have heq : (fun y : Space d ↦ p0 2 (x₀ - y) ^ 2) = fun y ↦ p0 2 (x₀ - y) * p0 2 (y - x₀) :=
        funext fun y ↦ by rw [sq, p0_eq, p0_eq, norm_sub_rev]
      rw [heq, integral_p0_mul_p0_add zero_lt_two zero_lt_two x₀ x₀, sub_self]
      exact (p0_pos (by positivity) _).ne'
    simpa [p0_def, show (2 : ℝ) / 2 = 1 by norm_num] using h1
  have hk_aesm : AEStronglyMeasurable (fun y : Space d ↦ TauCeti.heatKernel 1 (x₀ - y)) volume :=
    ((TauCeti.contDiff_heatKernel (E := Space d) (k := 2) (1 : ℝ)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact ((memLp_two_iff_integrable_sq hk_aesm).mpr hk_sq).integrable_mul (Lp.memLp φ).norm

private lemma continuous_integral_dysonKernel_one_mul {v : Space d → ℝ} (hv : Measurable v)
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M) (φ : Lp ℝ 2 (volume : Measure (Space d))) :
    Continuous fun x : Space d ↦ ∫ y, dysonKernel v 1 x y * φ y := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let Cdom : ℝ := Real.exp M * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / 2)
  have hCdom : 0 ≤ Cdom := by positivity
  refine (MeasureTheory.continuousOn_of_dominated
    (F := fun x y : Space d ↦ dysonKernel v 1 x y * φ y)
    (s := Metric.closedBall x₀ 1)
    (bound := fun y ↦ Cdom * (TauCeti.heatKernel 1 (x₀ - y) * ‖φ y‖))
    (fun x _ ↦ ((aestronglyMeasurable_dysonKernel_of_pos hv (μ := volume)
      (f := fun y : Space d ↦ (1, x, y)) (by fun_prop)
      (ae_of_all _ fun _ ↦ zero_lt_one)).mul (Lp.aestronglyMeasurable φ)))
    (fun x hx ↦ ae_of_all _ fun y ↦ ?_)
    ((integrable_heatKernel_one_mul_Lp x₀ φ).const_mul Cdom)
    (ae_of_all _ fun y ↦ ?_)).continuousAt (Metric.closedBall_mem_nhds x₀ zero_lt_one)
  · have hx1 : ‖x - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    rw [norm_mul, Real.norm_eq_abs]
    have hk : |dysonKernel v 1 x y| ≤ Real.exp M * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / 2) *
        TauCeti.heatKernel 1 (x₀ - y)) := by
      have hk0 := abs_dysonKernel_le_exp_mul_p0 hv hM hvM zero_lt_one x y
      rw [mul_one] at hk0
      exact hk0.trans (mul_le_mul_of_nonneg_left (p0_one_sub_le_two hx1) (Real.exp_pos M).le)
    calc |dysonKernel v 1 x y| * ‖φ y‖
        ≤ (Real.exp M * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / 2) *
            TauCeti.heatKernel 1 (x₀ - y))) * ‖φ y‖ :=
          mul_le_mul_of_nonneg_right hk (norm_nonneg (φ y))
      _ = Cdom * (TauCeti.heatKernel 1 (x₀ - y) * ‖φ y‖) := by dsimp only [Cdom]; ring
  · exact ((continuousOn_dysonKernel hv hM hvM).comp_continuous
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      fun _ ↦ show (0 : ℝ) < 1 from zero_lt_one).continuousOn.mul continuousOn_const

/-- Canonical continuous representative `x ↦ exp(-λ) ∫ p(1, x, y) u(y) dy` of an `H²(ℝᵈ)`
eigenfunction `u` of `stationaryOp` with eigenvalue `lam`. -/
def eigenRep {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (_hv_cont : Continuous v) (_hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (lam : ℝ) (u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  let φ := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
    (TauCeti.LaplacianH2Space.toL2CLM u)
  fun x ↦ Real.exp (-lam) * ∫ y, dysonKernel v 1 x y * φ y

theorem eigenRep_def {v : EuclideanSpace ℝ (Fin d) → ℝ} {R : ℝ}
    (hv_cont : Continuous v) (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (lam : ℝ) (u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    eigenRep hv_cont hv_supp lam u x =
      Real.exp (-lam) * ∫ y, dysonKernel v 1 x y *
        TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
          (TauCeti.LaplacianH2Space.toL2CLM u) y := by
  unfold eigenRep; rfl

/-- Two continuous functions on `ℝᵈ` that are equal almost everywhere are equal everywhere. -/
theorem continuous_eq_of_ae_eq {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hae : f =ᵐ[volume] g) : ∀ x, f x = g x := by
  have hopen : IsOpen {x : Space d | f x - g x ≠ 0} := isOpen_ne.preimage (hf.sub hg)
  have hzero : volume {x : Space d | f x - g x ≠ 0} = 0 := by
    rw [← ae_iff]
    filter_upwards [hae] with x hx
    simp [hx]
  have hempty : {x : Space d | f x - g x ≠ 0} = ∅ :=
    (hopen.measure_eq_zero_iff (μ := volume)).mp hzero
  intro x
  by_contra hne
  have hx : x ∈ {x : Space d | f x - g x ≠ 0} := sub_ne_zero.mpr hne
  rw [hempty] at hx
  exact hx

/-- Continuity, global boundedness, and `L²` equivalence of `eigenRep` for any `H²(ℝᵈ)`
eigenfunction of `stationaryOp`. -/
theorem eigenRep_continuous_and_ae_eq {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_cont : Continuous v)
    {R M lam : ℝ} (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M)
    (u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)))
    (hu : stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u) :
    let φ := TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (p := 2) (volume_restrict_top_eq (d := d))
      (TauCeti.LaplacianH2Space.toL2CLM u)
    Continuous (eigenRep hv_cont hv_supp lam u) ∧
      (∃ B ≥ 0, ∀ x, |eigenRep hv_cont hv_supp lam u x| ≤ B) ∧
      ((eigenRep hv_cont hv_supp lam u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] φ) := by
  intro φ
  let V₀ := potentialC0 hv_cont hv_supp
  have hvM' : ∀ z, |V₀ z| ≤ M := fun z ↦ by simpa [V₀] using hvM z
  have hv_fun : (⇑V₀.toContinuousMap : Space d → ℝ) = v :=
    funext fun z ↦ potentialC0_apply hv_cont hv_supp z
  have hsch := (stationaryOp_eq_smul_iff hv_cont hv_supp u lam).mp hu
  have hdop := dysonOp_apply_eigenfunction V₀ hM hvM' u lam hsch zero_lt_one
  dsimp only at hdop
  have hdop_ae := dysonOp_ae_eq V₀.continuous.measurable hM hvM' zero_lt_one φ
  have hcont : Continuous (eigenRep hv_cont hv_supp lam u) := by
    rw [show eigenRep hv_cont hv_supp lam u =
        fun x ↦ Real.exp (-lam) * ∫ y, dysonKernel v 1 x y * φ y from
      funext (eigenRep_def hv_cont hv_supp lam u)]
    exact continuous_const.mul (continuous_integral_dysonKernel_one_mul hv_cont.measurable hM hvM φ)
  have hbd : ∃ B ≥ 0, ∀ x, |eigenRep hv_cont hv_supp lam u x| ≤ B := by
    let Ck : ℝ := Real.exp M * Real.sqrt (p0 2 (0 : Space d))
    refine ⟨Real.exp (-lam) * Ck * ‖φ‖, by positivity, fun x ↦ ?_⟩
    rw [eigenRep_def, abs_mul, abs_of_pos (Real.exp_pos (-lam))]
    have hmem := memLp_dysonKernel_right hv_cont.measurable hM hvM zero_lt_one x
    let kx : Lp ℝ 2 volume := hmem.toLp (fun y ↦ dysonKernel v 1 x y)
    have hkx_norm : ‖kx‖ ≤ Ck :=
      (norm_toLp_dysonKernel_right_le hv_cont.measurable hM hvM zero_lt_one x).trans_eq
        (by dsimp [Ck]; norm_num)
    have hinner : ∫ y, dysonKernel v 1 x y * φ y = ⟪kx, φ⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with y hy
      dsimp only [kx]; rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
    have hcs : |∫ y, dysonKernel v 1 x y * φ y| ≤ Ck * ‖φ‖ := by
      rw [hinner]
      exact (abs_real_inner_le_norm kx φ).trans
        (mul_le_mul_of_nonneg_right hkx_norm (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hcs (Real.exp_pos (-lam)).le).trans_eq (by ring)
  have hae : (eigenRep hv_cont hv_supp lam u : Space d → ℝ) =ᵐ[volume] φ := by
    have hsm : ((Real.exp (lam * 1) • φ : Lp ℝ 2 volume) : Space d → ℝ) =ᵐ[volume]
        fun x ↦ Real.exp lam * φ x := by
      filter_upwards [Lp.coeFn_smul (Real.exp (lam * 1)) φ] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_one]
    filter_upwards [hdop_ae, hsm, (congrArg (fun g : Lp ℝ 2 volume ↦ (g : Space d → ℝ))
      hdop).eventuallyEq] with x hx1 hx2 hx3
    rw [eigenRep_def]
    have hx_int_eq : (∫ y, dysonKernel v 1 x y * φ y) =
        ∫ y, dysonKernel (⇑V₀.toContinuousMap) 1 x y * φ y := by rw [hv_fun]
    have hx_int : ∫ y, dysonKernel v 1 x y * φ y = Real.exp lam * φ x := by
      rw [hx_int_eq, ← hx1, hx3, hx2]
    rw [hx_int, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  exact ⟨hcont, hbd, hae⟩

/-- Helmholtz integral equation `f = K_λ ⋆ (v f)` everywhere on `ℝᵈ` for `eigenRep` of an
eigenfunction with `λ > 0`. -/
theorem eigenRep_eq_helmholtzConv {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_cont : Continuous v)
    {R M lam : ℝ} (hlam : 0 < lam) (hR : 0 < R)
    (hv_supp : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hM : 0 ≤ M) (hvM : ∀ z, |v z| ≤ M)
    (u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d)))
    (hu : stationaryOp hv_cont hv_supp u = lam • TauCeti.LaplacianH2Space.toL2CLM u) :
    ∀ x : EuclideanSpace ℝ (Fin d),
      eigenRep hv_cont hv_supp lam u x =
        helmholtzConv lam (fun z ↦ v z * eigenRep hv_cont hv_supp lam u z) x := by
  let f := eigenRep hv_cont hv_supp lam u
  obtain ⟨hf_cont, ⟨B, _, hfB⟩, hf_ae⟩ :=
    eigenRep_continuous_and_ae_eq hv_cont hv_supp hM hvM u hu
  obtain ⟨R₀, _, _, _, _, hv_supp₀, _⟩ :=
    exists_strict_support_radius_and_bound hv_cont hR hv_supp
  let g : Space d → ℝ := fun z ↦ v z * f z
  have hg_meas : Measurable g := hv_cont.measurable.mul hf_cont.measurable
  have hg_bd : ∀ z, |g z| ≤ M * B := fun z ↦ by
    dsimp only [g]; rw [abs_mul]; exact mul_le_mul (hvM z) (hfB z) (abs_nonneg _) hM
  have hg_supp : ∀ z, R₀ < ‖z‖ → g z = 0 := fun z hz ↦ by
    dsimp only [g]; rw [hv_supp₀ z hz, zero_mul]
  let g_L2 := TauCeti.LaplacianH2Space.mulC0CLM (potentialC0 hv_cont hv_supp) u
  have hg_ae : (g_L2 : Space d → ℝ) =ᵐ[volume] g := by
    have hmul := TauCeti.LaplacianH2Space.mulC0CLM_ae (potentialC0 hv_cont hv_supp) u
    filter_upwards [hmul, hf_ae] with z h1 h2
    rw [h1, potentialC0_apply]
    dsimp only [g]
    rw [← TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (volume_restrict_top_eq (d := d)), ← h2]
  have hu_pde : (1 / 2 : ℝ) • TauCeti.LaplacianH2Space.laplacianCLM u -
      lam • TauCeti.LaplacianH2Space.toL2CLM u = -g_L2 := by
    have h1 := stationaryOp_apply hv_cont hv_supp u
    rw [hu] at h1
    change lam • TauCeti.LaplacianH2Space.toL2CLM u =
      (1 / 2 : ℝ) • TauCeti.LaplacianH2Space.laplacianCLM u + g_L2 at h1
    linear_combination (norm := module) -h1
  have hconv_ae := toL2CLM_ae_eq_helmholtzConv hlam hg_meas hg_bd hg_supp hg_ae hu_pde
  have hf_ae' : f =ᵐ[volume] (TauCeti.LaplacianH2Space.toL2CLM u : Space d → ℝ) := by
    filter_upwards [hf_ae] with z hz
    rw [← TauCeti.coeFn_castLpₗᵢ (𝕜 := ℝ) (E := ℝ) (volume_restrict_top_eq (d := d)), ← hz]
  exact continuous_eq_of_ae_eq hf_cont (continuous_helmholtzConv hlam hg_meas hg_bd)
    (hf_ae'.trans hconv_ae)

end ContinuousEigenfunctionRepresentatives

end Papers.arxiv_2106_13307

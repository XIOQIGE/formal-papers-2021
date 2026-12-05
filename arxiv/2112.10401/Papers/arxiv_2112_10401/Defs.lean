module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Pronzato, Anatoly Zhigljavsky,
   "Quasi-uniform designs with optimal and near-optimal uniformity constant", arXiv:2112.10401v1,
   https://arxiv.org/abs/2112.10401v1, DOI: https://doi.org/10.1016/j.jat.2023.105931. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel

import PaperLib.NumericalAnalysis.Approximation.Shepard.MeshPacking

/-!
# Point Designs, Optimal Mesh Criteria, and Quasi-Uniformity Constants

This module formalizes finite $n$-point designs, fill-distance (FD) and separation-radius (SR)
optimal designs, nested design sequences, quasi-uniformity, the uniformity constant, and
mesh-ratio ($\rho$) optimality in general metric and pseudo-metric spaces.

## Main declarations

* **Point designs and basic mesh bounds**:
  `Papers.arxiv_2112_10401.IsPointDesign`,
  `Papers.arxiv_2112_10401.exists_isPointDesign_iff`,
  `Papers.arxiv_2112_10401.exists_isPointDesign_of_infinite`,
  `Papers.arxiv_2112_10401.separationRadius_anti`,
  `Papers.arxiv_2112_10401.separationRadius_insert_of_nontrivial`,
  `Papers.arxiv_2112_10401.separationRadius_pair`,
  `Papers.arxiv_2112_10401.one_le_meshRatio_of_isPreconnected`.
* **FD-optimal and SR-optimal values and designs**:
  `Papers.arxiv_2112_10401.optimalFillDistance`,
  `Papers.arxiv_2112_10401.IsFDOptimalDesign`,
  `Papers.arxiv_2112_10401.exists_isFDOptimalDesign_of_isCompact`,
  `Papers.arxiv_2112_10401.optimalSeparationRadius`,
  `Papers.arxiv_2112_10401.IsSROptimalDesign`,
  `Papers.arxiv_2112_10401.exists_isSROptimalDesign_of_isCompact`.
* **Design sequences, nested designs, quasi-uniformity, and MR-optimality**:
  `Papers.arxiv_2112_10401.designPrefix`,
  `Papers.arxiv_2112_10401.IsDesignSeq`,
  `Papers.arxiv_2112_10401.IsNestedDesignSeq`,
  `Papers.arxiv_2112_10401.existsUnique_isDesignSeq_of_isNestedDesignSeq`,
  `Papers.arxiv_2112_10401.nestedDesignSeqEquiv`,
  `Papers.arxiv_2112_10401.IsQuasiUniform`,
  `Papers.arxiv_2112_10401.IsQuasiUniformNested`,
  `Papers.arxiv_2112_10401.uniformityConstant`,
  `Papers.arxiv_2112_10401.nestedUniformityConstant`,
  `Papers.arxiv_2112_10401.isQuasiUniform_iff_uniformityConstant_lt_top`,
  `Papers.arxiv_2112_10401.isLeast_upperBounds_toReal_uniformityConstant`,
  `Papers.arxiv_2112_10401.IsMROptimal`.

## Source correspondence

`mcom_PZ_hal.tex` (`arXiv:2112.10401`):
* Section 1 (`mcom_PZ_hal.tex:125–175`, `\label{eq:MR_optimal}`):
  `IsPointDesign`, `optimalFillDistance`, `IsFDOptimalDesign`, `optimalSeparationRadius`,
  `IsSROptimalDesign`, `designPrefix`, `IsDesignSeq`, `IsNestedDesignSeq`,
  `nestedDesignSeqEquiv`, `IsQuasiUniform`, `uniformityConstant`, `IsMROptimal`,
  `one_le_meshRatio_of_isPreconnected`.
-/

public section

namespace Papers.arxiv_2112_10401

open Set Function Metric

/-! ### 1. Point designs and basic separation-radius identities -/

section PointDesign

variable {E : Type*}

/-- An $n$-point design in $S \subseteq E$ is a finite subset $X \subseteq S$ of cardinality $n$. -/
def IsPointDesign (n : ℕ) (S X : Set E) : Prop := X ⊆ S ∧ X.Finite ∧ X.ncard = n

theorem isPointDesign_def (n : ℕ) (S X : Set E) :
    IsPointDesign n S X = (X ⊆ S ∧ X.Finite ∧ X.ncard = n) := by rfl

@[grind =]
theorem isPointDesign_iff {n : ℕ} {S X : Set E} :
    IsPointDesign n S X ↔ X ⊆ S ∧ X.Finite ∧ X.ncard = n := by rfl

@[simp, grind =]
theorem isPointDesign_zero_iff {S X : Set E} : IsPointDesign 0 S X ↔ X = ∅ := by
  refine ⟨fun ⟨_, hfin, hcard⟩ ↦ (Set.ncard_eq_zero hfin).mp hcard, ?_⟩
  rintro rfl; exact ⟨Set.empty_subset S, Set.finite_empty, Set.ncard_empty E⟩

@[simp, grind =]
theorem isPointDesign_coe_finset {n : ℕ} {S : Set E} {s : Finset E} :
    IsPointDesign n S (s : Set E) ↔ (s : Set E) ⊆ S ∧ s.card = n := by
  simp [isPointDesign_iff, s.finite_toSet, Set.ncard_coe_finset]

/-- Every point design in $S$ is a subset of $S$. -/
theorem IsPointDesign.subset {n : ℕ} {S X : Set E} (h : IsPointDesign n S X) : X ⊆ S := h.1

/-- Every point design is a finite set. -/
theorem IsPointDesign.finite {n : ℕ} {S X : Set E} (h : IsPointDesign n S X) : X.Finite := h.2.1

/-- An $n$-point design has `Set.ncard` equal to $n$. -/
theorem IsPointDesign.ncard_eq {n : ℕ} {S X : Set E} (h : IsPointDesign n S X) : X.ncard = n :=
  h.2.2

/-- For $n \ge 1$, every $n$-point design is nonempty. -/
theorem IsPointDesign.nonempty {n : ℕ} {S X : Set E} (h : IsPointDesign n S X) (hn : 1 ≤ n) :
    X.Nonempty := by
  have hcard := h.ncard_eq; exact Set.nonempty_of_ncard_ne_zero (by omega)

/-- For $n \ge 2$, every $n$-point design contains at least two distinct elements. -/
theorem IsPointDesign.nontrivial {n : ℕ} {S X : Set E} (h : IsPointDesign n S X) (hn : 2 ≤ n) :
    X.Nontrivial := by
  have hcard := h.ncard_eq; exact (Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by omega)).1

/-- An $n$-point design in $S$ exists if and only if $S$ has extended cardinality at least $n$. -/
theorem exists_isPointDesign_iff {n : ℕ} {S : Set E} :
    (∃ X, IsPointDesign n S X) ↔ (n : ENat) ≤ S.encard := by
  refine ⟨fun ⟨X, hsub, hfin, hcard⟩ ↦ ?_, fun hle ↦ ?_⟩
  · rw [← hcard, hfin.cast_ncard_eq]; exact Set.encard_le_encard hsub
  · obtain ⟨X, hsub, henc⟩ := Set.exists_subset_encard_eq hle
    have hfin : X.Finite := Set.encard_lt_top_iff.mp (by rw [henc]; exact ENat.natCast_lt_top n)
    exact ⟨X, hsub, hfin, Nat.cast_inj (R := ENat).mp (hfin.cast_ncard_eq.trans henc)⟩

/-- Any infinite set $S$ admits $n$-point designs for every $n \in \mathbb{N}$. -/
theorem exists_isPointDesign_of_infinite {n : ℕ} {S : Set E} (hS : S.Infinite) :
    ∃ X, IsPointDesign n S X := hS.exists_subset_ncard_eq n

private lemma exists_superset_isPointDesign {n : ℕ} {S A : Set E} (hAS : A ⊆ S) (hAfin : A.Finite)
    (hAcard : A.ncard ≤ n) (hS : (n : ENat) ≤ S.encard) :
    ∃ X, A ⊆ X ∧ IsPointDesign n S X := by
  rcases S.finite_or_infinite with hSfin | hSinf
  · have hnS : n ≤ S.ncard := by rwa [← Nat.cast_le (α := ENat), hSfin.cast_ncard_eq]
    obtain ⟨X, hAX, hXS, hXcard⟩ := Set.exists_subsuperset_card_eq hAS hAcard hnS
    exact ⟨X, hAX, hXS, hSfin.subset hXS, hXcard⟩
  · obtain ⟨X, hXfin, hAX, hXS, hXcard⟩ := hSinf.exists_superset_ncard_eq hAS hAfin hAcard
    exact ⟨X, hAX, hXS, hXfin, hXcard⟩

private lemma exists_fin_enum_of_isPointDesign {n : ℕ} {S Y : Set E} (hY : IsPointDesign n S Y) :
    ∃ y : Fin n → E, (∀ i, y i ∈ S) ∧ Function.Injective y ∧ Set.range y = Y := by
  classical
  let _ := hY.finite.fintype
  have hcard : Fintype.card Y = n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hY.ncard_eq]
  let e : Fin n ≃ Y := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ (e i).1, fun i ↦ hY.subset (e i).2, Subtype.coe_injective.comp e.injective, ?_⟩
  ext x; exact ⟨by rintro ⟨i, rfl⟩; exact (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

end PointDesign

section SeparationRadiusBasic

variable {E : Type*} [PseudoMetricSpace E]

private lemma bddBelow_offDiagDist (X : Set E) :
    BddBelow ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}) :=
  ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩

private lemma nonempty_offDiagDist_of_nontrivial {X : Set E} (hX : X.Nontrivial) :
    ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}).Nonempty := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hX
  exact ⟨dist x y, (⟨x, hx⟩, ⟨y, hy⟩), by simp [Subtype.ext_iff, hxy], rfl⟩

private lemma meshRatio_nonneg (X S : Set E) : 0 ≤ Metric.meshRatio X S := by
  rw [meshRatio_def]; exact div_nonneg (fillDistance_nonneg X S) (separationRadius_nonneg X)

/-- Enlarging a nontrivial point set $X \subseteq Y$ cannot increase its separation radius. -/
theorem separationRadius_anti {X Y : Set E} (hXY : X ⊆ Y) (hX : X.Nontrivial) :
    separationRadius Y ≤ separationRadius X := by
  rw [separationRadius_def, separationRadius_def]
  refine mul_le_mul_of_nonneg_left (csInf_le_csInf (bddBelow_offDiagDist Y)
    (nonempty_offDiagDist_of_nontrivial hX) ?_) (by norm_num)
  rintro _ ⟨⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩, hne, rfl⟩
  have hne' : x₁ ≠ x₂ := fun h ↦ hne (Subtype.ext h)
  exact ⟨(⟨x₁, hXY hx₁⟩, ⟨x₂, hXY hx₂⟩), by simp [Subtype.ext_iff, hne'], rfl⟩

/-- Inserting a new point $z \notin X$ into a nontrivial set $X$ updates the separation radius by
taking the minimum with $\frac{1}{2}\,\mathrm{dist}(z, X)$. -/
theorem separationRadius_insert_of_nontrivial {X : Set E} (hX : X.Nontrivial) {z : E}
    (hz : z ∉ X) :
    separationRadius (insert z X) =
      min (separationRadius X) ((1 / 2 : ℝ) * Metric.infDist z X) := by
  let DX : Set ℝ := (fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}
  let DZ : Set ℝ := (dist z ·) '' X
  let DY : Set ℝ :=
    (fun p : ↥(insert z X) × ↥(insert z X) ↦ dist p.1.1 p.2.1) ''
      {p : ↥(insert z X) × ↥(insert z X) | p.1 ≠ p.2}
  have hDY : DY = DX ∪ DZ := by
    ext r; simp only [DY, DX, DZ, Set.mem_image, Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, rfl⟩
      dsimp only
      have hab' : a ≠ b := fun h ↦ hab (Subtype.ext h)
      rcases Set.mem_insert_iff.mp ha with ha_eq | haX
      · rcases Set.mem_insert_iff.mp hb with hb_eq | hbX
        · exact (hab' (ha_eq.trans hb_eq.symm)).elim
        · exact Or.inr ⟨b, hbX, by rw [ha_eq]⟩
      · rcases Set.mem_insert_iff.mp hb with hb_eq | hbX
        · exact Or.inr ⟨a, haX, by rw [hb_eq, dist_comm]⟩
        · exact Or.inl ⟨(⟨a, haX⟩, ⟨b, hbX⟩), by simp [Subtype.ext_iff, hab'], rfl⟩
    · rintro (⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, rfl⟩ | ⟨w, hw, rfl⟩)
      · have hab' : a ≠ b := fun h ↦ hab (Subtype.ext h)
        exact ⟨(⟨a, Set.mem_insert_of_mem z ha⟩, ⟨b, Set.mem_insert_of_mem z hb⟩),
          by simp [Subtype.ext_iff, hab'], rfl⟩
      · refine ⟨(⟨z, Set.mem_insert z X⟩, ⟨w, Set.mem_insert_of_mem z hw⟩), ?_, rfl⟩
        simp only [ne_eq, Subtype.ext_iff]; rintro rfl; exact hz hw
  have hDZ_ne : DZ.Nonempty := hX.nonempty.image _
  have hDZ_bdd : BddBelow DZ := ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩
  have hinf : sInf DZ = Metric.infDist z X := by rw [Metric.infDist_eq_iInf, sInf_image']
  rw [separationRadius_def, separationRadius_def]
  change (1 / 2 : ℝ) * sInf DY = min ((1 / 2 : ℝ) * sInf DX) ((1 / 2 : ℝ) * Metric.infDist z X)
  rw [hDY, csInf_union (bddBelow_offDiagDist X) (nonempty_offDiagDist_of_nontrivial hX)
    hDZ_bdd hDZ_ne, hinf]
  exact mul_min_of_nonneg _ _ (by norm_num)

/-- The separation radius of a two-point set $\{x, y\}$ with $x \ne y$ is $\frac{1}{2}\,d(x, y)$. -/
theorem separationRadius_pair {x y : E} (hxy : x ≠ y) :
    separationRadius ({x, y} : Set E) = (1 / 2 : ℝ) * dist x y := by
  have himg : ((fun p : ↥({x, y} : Set E) × ↥({x, y} : Set E) ↦ dist p.1.1 p.2.1) ''
      {p : ↥({x, y} : Set E) × ↥({x, y} : Set E) | p.1 ≠ p.2}) = {dist x y} := by
    ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, rfl⟩
      dsimp only
      have hab' : a ≠ b := fun h ↦ hab (Subtype.ext h)
      rcases Set.mem_insert_iff.mp ha with ha_eq | ha_mem <;>
        rcases Set.mem_insert_iff.mp hb with hb_eq | hb_mem
      · exact (hab' (ha_eq.trans hb_eq.symm)).elim
      · rw [ha_eq, Set.mem_singleton_iff.mp hb_mem]
      · rw [Set.mem_singleton_iff.mp ha_mem, hb_eq, dist_comm]
      · exact (hab' ((Set.mem_singleton_iff.mp ha_mem).trans
          (Set.mem_singleton_iff.mp hb_mem).symm)).elim
    · rintro rfl
      exact ⟨(⟨x, Or.inl rfl⟩, ⟨y, Or.inr rfl⟩), by simp [Subtype.ext_iff, hxy], rfl⟩
  rw [separationRadius_def, himg, csInf_singleton]

end SeparationRadiusBasic

section ConnectedMeshRatio

variable {E : Type*} [MetricSpace E]

/-- On a preconnected bounded subset $S \subseteq E$, every $n$-point design $X \subseteq S$ with
$n \ge 2$ has mesh ratio at least $1$. -/
theorem one_le_meshRatio_of_isPreconnected {S X : Set E} (hS_conn : IsPreconnected S)
    (hS_bdd : Bornology.IsBounded S) {n : ℕ} (hn : 2 ≤ n) (hX : IsPointDesign n S X) :
    1 ≤ Metric.meshRatio X S := by
  have hq_pos : 0 < separationRadius X := separationRadius_pos hX.finite (hX.nontrivial hn)
  have hle : separationRadius X ≤ fillDistance X S :=
    Metric.separationRadius_le_fillDistance hS_conn hS_bdd (hX.subset.trans subset_closure)
      (hX.nontrivial hn)
  rwa [meshRatio_def, one_le_div hq_pos]

end ConnectedMeshRatio

/-! ### 2. FD-optimal and SR-optimal values and designs -/

section OptimalDesignsPseudoMetric

variable {E : Type*} [PseudoMetricSpace E]

/-- The optimal $n$-point fill distance $h_n^* = \inf \{h_{X, S} : X \text{ is an } n\text{-point
design in } S\}$. -/
noncomputable def optimalFillDistance (n : ℕ) (S : Set E) : ℝ :=
  sInf ((fun X ↦ Metric.fillDistance X S) '' {X | IsPointDesign n S X})

theorem optimalFillDistance_def (n : ℕ) (S : Set E) :
    optimalFillDistance n S =
      sInf ((fun X ↦ Metric.fillDistance X S) '' {X | IsPointDesign n S X}) := by rfl

/-- The optimal fill distance is nonnegative. -/
theorem optimalFillDistance_nonneg (n : ℕ) (S : Set E) : 0 ≤ optimalFillDistance n S := by
  rw [optimalFillDistance_def]; refine Real.sInf_nonneg ?_
  rintro _ ⟨X, -, rfl⟩; exact fillDistance_nonneg X S

/-- Every $n$-point design in $S$ has fill distance at least `optimalFillDistance n S`. -/
theorem optimalFillDistance_le_of_isPointDesign {n : ℕ} {S X : Set E} (hX : IsPointDesign n S X) :
    optimalFillDistance n S ≤ Metric.fillDistance X S := by
  rw [optimalFillDistance_def]; refine csInf_le ⟨0, ?_⟩ ⟨X, hX, rfl⟩
  rintro _ ⟨Y, -, rfl⟩; exact fillDistance_nonneg Y S

/-- Greatest-lower-bound criterion for `optimalFillDistance` when $S$ has at least $n$ points. -/
theorem le_optimalFillDistance {n : ℕ} {S : Set E} {r : ℝ} (hn : (n : ENat) ≤ S.encard)
    (hr : ∀ X, IsPointDesign n S X → r ≤ Metric.fillDistance X S) :
    r ≤ optimalFillDistance n S := by
  obtain ⟨X₀, hX₀⟩ := exists_isPointDesign_iff.mpr hn
  rw [optimalFillDistance_def]; refine le_csInf ⟨_, X₀, hX₀, rfl⟩ ?_
  rintro _ ⟨X, hX, rfl⟩; exact hr X hX

/-- An $n$-point design $X \subseteq S$ is fill-distance optimal (FD-optimal) if it minimizes
`Metric.fillDistance · S` among all $n$-point designs in $S$. -/
def IsFDOptimalDesign (n : ℕ) (S X : Set E) : Prop :=
  IsPointDesign n S X ∧
    ∀ Y, IsPointDesign n S Y → Metric.fillDistance X S ≤ Metric.fillDistance Y S

theorem isFDOptimalDesign_def (n : ℕ) (S X : Set E) :
    IsFDOptimalDesign n S X =
      (IsPointDesign n S X ∧
        ∀ Y, IsPointDesign n S Y → Metric.fillDistance X S ≤ Metric.fillDistance Y S) := by rfl

@[simp, grind =]
theorem isFDOptimalDesign_iff {n : ℕ} {S X : Set E} :
    IsFDOptimalDesign n S X ↔
      IsPointDesign n S X ∧
        ∀ Y, IsPointDesign n S Y → Metric.fillDistance X S ≤ Metric.fillDistance Y S := by rfl

/-- The fill distance of any FD-optimal $n$-point design equals `optimalFillDistance n S`. -/
theorem IsFDOptimalDesign.fillDistance_eq {n : ℕ} {S X : Set E} (h : IsFDOptimalDesign n S X) :
    Metric.fillDistance X S = optimalFillDistance n S :=
  le_antisymm (le_optimalFillDistance (exists_isPointDesign_iff.mp ⟨X, h.1⟩) h.2)
    (optimalFillDistance_le_of_isPointDesign h.1)

/-- The optimal $n$-point separation radius $q_n^* = \sup \{q_X : X \text{ is an } n\text{-point
design in } S\}$. -/
noncomputable def optimalSeparationRadius (n : ℕ) (S : Set E) : ℝ :=
  sSup (Metric.separationRadius '' {X | IsPointDesign n S X})

theorem optimalSeparationRadius_def (n : ℕ) (S : Set E) :
    optimalSeparationRadius n S = sSup (Metric.separationRadius '' {X | IsPointDesign n S X}) := by
  rfl

/-- The optimal separation radius is nonnegative. -/
theorem optimalSeparationRadius_nonneg (n : ℕ) (S : Set E) : 0 ≤ optimalSeparationRadius n S := by
  rw [optimalSeparationRadius_def]; refine Real.sSup_nonneg ?_
  rintro _ ⟨X, -, rfl⟩; exact separationRadius_nonneg X

private lemma separationRadius_le_diam_of_subset {S X : Set E} (hS : Bornology.IsBounded S)
    (hX : X ⊆ S) : separationRadius X ≤ Metric.diam S := by
  rcases Set.subsingleton_or_nontrivial X with hsub | hnt
  · rw [separationRadius_of_subsingleton hsub]; exact Metric.diam_nonneg
  · obtain ⟨x, hx, y, hy, hxy⟩ := hnt
    have hle : sInf ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}) ≤ dist x y :=
      csInf_le (bddBelow_offDiagDist X) ⟨(⟨x, hx⟩, ⟨y, hy⟩), by simp [Subtype.ext_iff, hxy], rfl⟩
    have hdiam : dist x y ≤ Metric.diam S := Metric.dist_le_diam_of_mem hS (hX hx) (hX hy)
    rw [separationRadius_def]; linarith [Metric.diam_nonneg (s := S)]

/-- On a bounded domain $S$, every $n$-point design has separation radius at most
`optimalSeparationRadius n S`. -/
theorem le_optimalSeparationRadius_of_isPointDesign {n : ℕ} {S X : Set E}
    (hS : Bornology.IsBounded S) (hX : IsPointDesign n S X) :
    Metric.separationRadius X ≤ optimalSeparationRadius n S := by
  rw [optimalSeparationRadius_def]; refine le_csSup ⟨Metric.diam S, ?_⟩ ⟨X, hX, rfl⟩
  rintro _ ⟨Y, hY, rfl⟩; exact separationRadius_le_diam_of_subset hS hY.subset

/-- Least-upper-bound criterion for `optimalSeparationRadius`. -/
theorem optimalSeparationRadius_le {n : ℕ} {S : Set E} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ X, IsPointDesign n S X → Metric.separationRadius X ≤ r) :
    optimalSeparationRadius n S ≤ r := by
  rw [optimalSeparationRadius_def]; refine Real.sSup_le ?_ hr0
  rintro _ ⟨X, hX, rfl⟩; exact hr X hX

/-- An $n$-point design $X \subseteq S$ is separation-radius optimal (SR-optimal) if it maximizes
`Metric.separationRadius` among all $n$-point designs in $S$. -/
def IsSROptimalDesign (n : ℕ) (S X : Set E) : Prop :=
  IsPointDesign n S X ∧
    ∀ Y, IsPointDesign n S Y → Metric.separationRadius Y ≤ Metric.separationRadius X

theorem isSROptimalDesign_def (n : ℕ) (S X : Set E) :
    IsSROptimalDesign n S X =
      (IsPointDesign n S X ∧
        ∀ Y, IsPointDesign n S Y → Metric.separationRadius Y ≤ Metric.separationRadius X) := by rfl

@[simp, grind =]
theorem isSROptimalDesign_iff {n : ℕ} {S X : Set E} :
    IsSROptimalDesign n S X ↔
      IsPointDesign n S X ∧
        ∀ Y, IsPointDesign n S Y → Metric.separationRadius Y ≤ Metric.separationRadius X := by rfl

/-- On a bounded domain $S$, the separation radius of any SR-optimal $n$-point design equals
`optimalSeparationRadius n S`. -/
theorem IsSROptimalDesign.separationRadius_eq {n : ℕ} {S X : Set E}
    (hS : Bornology.IsBounded S) (h : IsSROptimalDesign n S X) :
    Metric.separationRadius X = optimalSeparationRadius n S :=
  le_antisymm (le_optimalSeparationRadius_of_isPointDesign hS h.1)
    (optimalSeparationRadius_le (separationRadius_nonneg X) h.2)

end OptimalDesignsPseudoMetric

section OptimalDesignsCompact

variable {E : Type*} [MetricSpace E]

/-- On a compact subset $S$ of a metric space with at least $n \ge 1$ points, an FD-optimal
$n$-point design exists. -/
theorem exists_isFDOptimalDesign_of_isCompact {S : Set E} (hS : IsCompact S) {n : ℕ}
    (hn : 1 ≤ n) (hcard : (n : ENat) ≤ S.encard) : ∃ X, IsFDOptimalDesign n S X := by
  have hFin_ne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨X₀, hX₀⟩ := exists_isPointDesign_iff.mpr hcard
  obtain ⟨y₀, hy₀S, -, -⟩ := exists_fin_enum_of_isPointDesign hX₀
  have hS_ne : S.Nonempty := ⟨y₀ ⟨0, hn⟩, hy₀S _⟩
  have hlip : LipschitzWith 1 (fun x : Fin n → E ↦ fillDistance (Set.range x) S) := by
    refine LipschitzWith.of_le_add fun x y ↦ ?_
    rw [fillDistance_le_iff hS_ne hS.isBounded]; intro z hz
    have hle : ∀ w ∈ Set.range y, Metric.infDist z (Set.range x) - dist x y ≤ dist z w := by
      rintro _ ⟨i, rfl⟩
      linarith [Metric.infDist_le_dist_of_mem (x := z) (s := Set.range x) ⟨i, rfl⟩,
        dist_le_pi_dist x y i, dist_triangle z (y i) (x i), dist_comm (y i) (x i)]
    linarith [(Metric.le_infDist (Set.range_nonempty y)).mpr hle,
      le_fillDistance_of_mem (X := Set.range y) hS.isBounded hz]
  obtain ⟨xStar, hxStarT, hmin⟩ := (isCompact_univ_pi fun _ : Fin n ↦ hS).exists_isMinOn
    ⟨y₀, fun i _ ↦ hy₀S i⟩ hlip.continuous.continuousOn
  have hrange_sub : Set.range xStar ⊆ S := by rintro _ ⟨i, rfl⟩; exact hxStarT i trivial
  have hrange_card : (Set.range xStar).ncard ≤ n := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.finite_univ (α := Fin n))).trans_eq
      (by rw [Set.ncard_univ, Nat.card_fin])
  obtain ⟨X, hsubX, hX⟩ := exists_superset_isPointDesign hrange_sub (Set.finite_range xStar)
    hrange_card hcard
  refine ⟨X, hX, fun Y hY ↦ ?_⟩
  obtain ⟨y, hyS, -, rfl⟩ := exists_fin_enum_of_isPointDesign hY
  exact (fillDistance_anti_left (Set.range_nonempty xStar) hsubX hS.isBounded).trans
    (isMinOn_iff.mp hmin y fun i _ ↦ hyS i)

/-- On a compact subset $S$ of a metric space with at least $n \ge 2$ points, an SR-optimal
$n$-point design exists. -/
theorem exists_isSROptimalDesign_of_isCompact {S : Set E} (hS : IsCompact S) {n : ℕ}
    (hn : 2 ≤ n) (hcard : (n : ENat) ≤ S.encard) : ∃ X, IsSROptimalDesign n S X := by
  let O : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag
  have hoff : O.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [O, Fin.ext_iff]⟩
  let G : (Fin n → E) → ℝ := fun x ↦ (1 / 2 : ℝ) * O.inf' hoff fun p ↦ dist (x p.1) (x p.2)
  have hG_cont : Continuous G := by
    refine continuous_const.mul ?_
    suffices ∀ (s : Finset (Fin n × Fin n)) (hs : s.Nonempty),
        Continuous (fun x : Fin n → E ↦ s.inf' hs fun p ↦ dist (x p.1) (x p.2)) from this O hoff
    intro s hs; classical
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simp only [Finset.inf'_singleton]; exact (continuous_apply a.1).dist (continuous_apply a.2)
    | cons a t hat hne ih =>
      simp_rw [Finset.inf'_cons hne]
      exact ((continuous_apply a.1).dist (continuous_apply a.2)).inf ih
  have hG_eq_of_inj : ∀ x : Fin n → E, Function.Injective x →
      G x = separationRadius (Set.range x) := by
    intro x hxj
    have himg : ((fun p : ↥(Set.range x) × ↥(Set.range x) ↦ dist p.1.1 p.2.1) ''
        {p : ↥(Set.range x) × ↥(Set.range x) | p.1 ≠ p.2}) =
        ((fun p : Fin n × Fin n ↦ dist (x p.1) (x p.2)) '' (O : Set (Fin n × Fin n))) := by
      ext r; simp only [O, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_offDiag,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨_, ⟨i, rfl⟩⟩, ⟨_, ⟨j, rfl⟩⟩⟩, hne, rfl⟩
        exact ⟨(i, j), fun hij ↦ hne (Subtype.ext (congrArg x hij)), rfl⟩
      · rintro ⟨⟨i, j⟩, hij, rfl⟩
        exact ⟨(⟨x i, i, rfl⟩, ⟨x j, j, rfl⟩), by simp [Subtype.ext_iff, hxj.eq_iff, hij], rfl⟩
    have hbdd : BddBelow ((fun p : Fin n × Fin n ↦ dist (x p.1) (x p.2)) ''
        (O : Set (Fin n × Fin n))) := ⟨0, by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg⟩
    have hinf_eq : O.inf' hoff (fun p ↦ dist (x p.1) (x p.2)) =
        sInf ((fun p : Fin n × Fin n ↦ dist (x p.1) (x p.2)) '' (O : Set (Fin n × Fin n))) := by
      refine le_antisymm (le_csInf ((Finset.coe_nonempty.mpr hoff).image _) ?_) ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact Finset.inf'_le (fun p : Fin n × Fin n ↦ dist (x p.1) (x p.2)) hp
      · obtain ⟨p, hp, hp_eq⟩ :=
          Finset.exists_mem_eq_inf' hoff (fun p : Fin n × Fin n ↦ dist (x p.1) (x p.2))
        exact (csInf_le hbdd ⟨p, hp, rfl⟩).trans hp_eq.symm.le
    rw [separationRadius_def, himg, ← hinf_eq]
  obtain ⟨X₀, hX₀⟩ := exists_isPointDesign_iff.mpr hcard
  obtain ⟨y₀, hy₀S, hy₀_inj, hy₀_eq⟩ := exists_fin_enum_of_isPointDesign hX₀
  obtain ⟨xStar, hxStarT, hmax⟩ := (isCompact_univ_pi fun _ : Fin n ↦ hS).exists_isMaxOn
    ⟨y₀, fun i _ ↦ hy₀S i⟩ hG_cont.continuousOn
  have hpos : 0 < G xStar := by
    have hq₀ : 0 < separationRadius X₀ := separationRadius_pos hX₀.finite (hX₀.nontrivial hn)
    rw [← hy₀_eq, ← hG_eq_of_inj y₀ hy₀_inj] at hq₀
    exact hq₀.trans_le (isMaxOn_iff.mp hmax y₀ fun i _ ↦ hy₀S i)
  have hxStar_inj : Function.Injective xStar := by
    intro i j hij; by_contra hne
    have hmem : (i, j) ∈ O := Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hne⟩
    have hle : O.inf' hoff (fun p ↦ dist (xStar p.1) (xStar p.2)) ≤ dist (xStar i) (xStar j) :=
      Finset.inf'_le _ hmem
    rw [hij, dist_self] at hle
    have hG_le : G xStar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by norm_num) hle
    linarith
  have hXStar : IsPointDesign n S (Set.range xStar) := by
    refine ⟨by rintro _ ⟨i, rfl⟩; exact hxStarT i trivial, Set.finite_range xStar, ?_⟩
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hxStar_inj, Set.ncard_univ, Nat.card_fin]
  refine ⟨Set.range xStar, hXStar, fun Y hY ↦ ?_⟩
  obtain ⟨y, hyS, hy_inj, rfl⟩ := exists_fin_enum_of_isPointDesign hY
  rw [← hG_eq_of_inj y hy_inj, ← hG_eq_of_inj xStar hxStar_inj]
  exact isMaxOn_iff.mp hmax y fun i _ ↦ hyS i

end OptimalDesignsCompact

/-! ### 3. Point sequences, nested designs, quasi-uniformity, and MR-optimality -/

section DesignSequences

variable {E : Type*}

/-- The $n$-point prefix $\{x_0, \dots, x_{n-1}\}$ of a sequence $x : \mathbb{N} \to E$. -/
def designPrefix (x : ℕ → E) (n : ℕ) : Set E := x '' Set.Iio n

theorem designPrefix_def (x : ℕ → E) (n : ℕ) : designPrefix x n = x '' Set.Iio n := by rfl

@[simp, grind =]
theorem mem_designPrefix_iff {x : ℕ → E} {n : ℕ} {y : E} :
    y ∈ designPrefix x n ↔ ∃ k < n, x k = y := by
  rw [designPrefix_def, Set.mem_image]; rfl

@[simp, grind =]
theorem designPrefix_zero (x : ℕ → E) : designPrefix x 0 = ∅ := by simp [designPrefix_def]

@[grind =]
theorem designPrefix_one (x : ℕ → E) : designPrefix x 1 = {x 0} := by ext y; simp [designPrefix_def]

@[simp, grind =]
theorem designPrefix_succ (x : ℕ → E) (n : ℕ) :
    designPrefix x (n + 1) = insert (x n) (designPrefix x n) := by
  have hIio : Set.Iio (n + 1) = insert n (Set.Iio n) := by
    ext k; simp only [Set.mem_Iio, Set.mem_insert_iff]; omega
  rw [designPrefix_def, designPrefix_def, hIio, Set.image_insert_eq]

/-- Prefix sets grow monotonically with the truncation length $n$. -/
theorem designPrefix_mono {x : ℕ → E} {m n : ℕ} (h : m ≤ n) :
    designPrefix x m ⊆ designPrefix x n := Set.image_mono (Set.Iio_subset_Iio h)

/-- Every prefix `designPrefix x n` is finite. -/
theorem finite_designPrefix (x : ℕ → E) (n : ℕ) : (designPrefix x n).Finite :=
  (Set.finite_Iio n).image x

/-- For $n \ge 1$, the prefix `designPrefix x n` is nonempty. -/
theorem designPrefix_nonempty (x : ℕ → E) {n : ℕ} (hn : 1 ≤ n) : (designPrefix x n).Nonempty :=
  ⟨x 0, 0, hn, rfl⟩

/-- When $x$ is injective on $\{0, \dots, n-1\}$, `designPrefix x n` has cardinality $n$. -/
theorem ncard_designPrefix_of_injOn {x : ℕ → E} {n : ℕ} (h : Set.InjOn x (Set.Iio n)) :
    (designPrefix x n).ncard = n := by
  rw [designPrefix_def, h.ncard_image, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]

/-- A design sequence in $S$ is an injective sequence of points $x : \mathbb{N} \to E$ taking
values in $S$. -/
def IsDesignSeq (S : Set E) (x : ℕ → E) : Prop := Set.range x ⊆ S ∧ Function.Injective x

theorem isDesignSeq_def (S : Set E) (x : ℕ → E) :
    IsDesignSeq S x = (Set.range x ⊆ S ∧ Function.Injective x) := by rfl

@[simp, grind =]
theorem isDesignSeq_iff {S : Set E} {x : ℕ → E} :
    IsDesignSeq S x ↔ Set.range x ⊆ S ∧ Function.Injective x := by rfl

/-- Every $n$-element prefix of a design sequence in $S$ is an $n$-point design in $S$. -/
theorem IsDesignSeq.isPointDesign_designPrefix {S : Set E} {x : ℕ → E}
    (hx : IsDesignSeq S x) (n : ℕ) : IsPointDesign n S (designPrefix x n) :=
  ⟨(Set.image_subset_range x _).trans hx.1, finite_designPrefix x n,
    ncard_designPrefix_of_injOn hx.2.injOn⟩

/-- A sequence of nested designs in $S$ is an indexed family $(X_n)_{n \in \mathbb{N}}$ such that
for every $n \ge 1$, $X_n$ is an $n$-point design in $S$ and $X_n \subseteq X_{n+1}$. -/
def IsNestedDesignSeq (S : Set E) (X : ℕ → Set E) : Prop :=
  (∀ n ≥ 1, IsPointDesign n S (X n)) ∧ ∀ n ≥ 1, X n ⊆ X (n + 1)

theorem isNestedDesignSeq_def (S : Set E) (X : ℕ → Set E) :
    IsNestedDesignSeq S X =
      ((∀ n ≥ 1, IsPointDesign n S (X n)) ∧ ∀ n ≥ 1, X n ⊆ X (n + 1)) := by rfl

@[simp, grind =]
theorem isNestedDesignSeq_iff {S : Set E} {X : ℕ → Set E} :
    IsNestedDesignSeq S X ↔
      (∀ n ≥ 1, IsPointDesign n S (X n)) ∧ ∀ n ≥ 1, X n ⊆ X (n + 1) := by rfl

/-- The prefixes of any design sequence form a nested design sequence. -/
theorem IsDesignSeq.isNestedDesignSeq_designPrefix {S : Set E} {x : ℕ → E}
    (hx : IsDesignSeq S x) : IsNestedDesignSeq S (designPrefix x) :=
  ⟨fun n _ ↦ hx.isPointDesign_designPrefix n, fun n _ ↦ designPrefix_mono (Nat.le_succ n)⟩

/-- Every nested design sequence $(X_n)_{n \ge 1}$ in $S$ is realized as `designPrefix x n` for a
unique design sequence $x : \mathbb{N} \to E$. -/
theorem existsUnique_isDesignSeq_of_isNestedDesignSeq {S : Set E} {X : ℕ → Set E}
    (hX : IsNestedDesignSeq S X) :
    ∃! x : ℕ → E, IsDesignSeq S x ∧ ∀ n ≥ 1, designPrefix x n = X n := by
  have hstep0 : (X 1).Nonempty := (hX.1 1 le_rfl).nonempty le_rfl
  have hstep_succ : ∀ m : ℕ, (X (m + 2) \ X (m + 1)).ncard = 1 := fun m ↦ by
    have hsub : X (m + 1) ⊆ X (m + 2) := hX.2 (m + 1) (by omega)
    have hadd := Set.ncard_sdiff_add_ncard_of_subset hsub (hX.1 (m + 2) (by omega)).finite
    have hc1 : (X (m + 1)).ncard = m + 1 := (hX.1 (m + 1) (by omega)).ncard_eq
    have hc2 : (X (m + 2)).ncard = m + 2 := (hX.1 (m + 2) (by omega)).ncard_eq
    omega
  have hstep_ne : ∀ m : ℕ, (X (m + 2) \ X (m + 1)).Nonempty := fun m ↦
    Set.nonempty_of_ncard_ne_zero (by rw [hstep_succ m]; exact one_ne_zero)
  let x : ℕ → E := fun k ↦ match k with
    | 0 => hstep0.some
    | m + 1 => (hstep_ne m).some
  have hdiff_eq : ∀ m : ℕ, {x (m + 1)} = X (m + 2) \ X (m + 1) := fun m ↦
    Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr (hstep_ne m).some_mem)
      (by rw [hstep_succ m, Set.ncard_singleton])
      ((hX.1 (m + 2) (by omega)).finite.subset Set.sdiff_subset)
  have hx_pref : ∀ n ≥ 1, designPrefix x n = X n := by
    intro n hn; obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero =>
      rw [designPrefix_one]
      exact Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hstep0.some_mem)
        (by rw [(hX.1 1 le_rfl).ncard_eq, Set.ncard_singleton]) (hX.1 1 le_rfl).finite
    | succ k ih =>
      rw [designPrefix_succ, ih (by omega), ← Set.singleton_union, hdiff_eq k,
        Set.sdiff_union_of_subset (hX.2 (k + 1) (by omega))]
  have hx_seq : IsDesignSeq S x := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      have hmem : x k ∈ designPrefix x (k + 1) := ⟨k, Nat.lt_succ_self k, rfl⟩
      rw [hx_pref (k + 1) (by omega)] at hmem
      exact (hX.1 (k + 1) (by omega)).subset hmem
    · have hlt_ne : ∀ {i j : ℕ}, i < j → x i ≠ x j := by
        rintro i (_ | m) hm hij
        · omega
        · have hxi : x i ∈ X (m + 1) := by rw [← hx_pref (m + 1) (by omega)]; exact ⟨i, hm, rfl⟩
          have hxj : x (m + 1) ∉ X (m + 1) := ((hstep_ne m).some_mem).2
          exact hxj (hij ▸ hxi)
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact (hlt_ne hlt hij).elim
      · rfl
      · exact (hlt_ne hgt hij.symm).elim
  refine ⟨x, ⟨hx_seq, hx_pref⟩, fun y ⟨_, hy_pref⟩ ↦ funext fun k ↦ ?_⟩
  cases k with
  | zero =>
    have h1 : ({y 0} : Set E) = {x 0} := by
      rw [← designPrefix_one y, ← designPrefix_one x, hy_pref 1 le_rfl, hx_pref 1 le_rfl]
    exact Set.singleton_eq_singleton_iff.mp h1
  | succ m =>
    have hins : insert (y (m + 1)) (X (m + 1)) = X (m + 2) := by
      rw [← hy_pref (m + 1) (by omega), ← designPrefix_succ, hy_pref (m + 2) (by omega)]
    have hynot : y (m + 1) ∉ X (m + 1) := fun hym ↦ by
      rw [Set.insert_eq_of_mem hym] at hins
      have hc1 : (X (m + 1)).ncard = m + 1 := (hX.1 (m + 1) (by omega)).ncard_eq
      have hc2 : (X (m + 2)).ncard = m + 2 := (hX.1 (m + 2) (by omega)).ncard_eq
      rw [← hins, hc1] at hc2; omega
    have hymem : y (m + 1) ∈ X (m + 2) \ X (m + 1) := ⟨hins ▸ Set.mem_insert _ _, hynot⟩
    rw [← hdiff_eq m] at hymem; exact Set.mem_singleton_iff.mp hymem

/-- The unique design sequence $x : \mathbb{N} \to E$ associated with a nested design sequence
`hX : IsNestedDesignSeq S X`. -/
noncomputable def IsNestedDesignSeq.toDesignSeq {S : Set E} {X : ℕ → Set E}
    (hX : IsNestedDesignSeq S X) : ℕ → E :=
  (existsUnique_isDesignSeq_of_isNestedDesignSeq hX).choose

/-- `hX.toDesignSeq` is a valid design sequence in $S$. -/
theorem IsNestedDesignSeq.isDesignSeq_toDesignSeq {S : Set E} {X : ℕ → Set E}
    (hX : IsNestedDesignSeq S X) : IsDesignSeq S hX.toDesignSeq :=
  (existsUnique_isDesignSeq_of_isNestedDesignSeq hX).choose_spec.1.1

/-- For every $n \ge 1$, the $n$-point prefix of `hX.toDesignSeq` recovers $X_n$. -/
theorem IsNestedDesignSeq.designPrefix_toDesignSeq {S : Set E} {X : ℕ → Set E}
    (hX : IsNestedDesignSeq S X) {n : ℕ} (hn : 1 ≤ n) : designPrefix hX.toDesignSeq n = X n :=
  (existsUnique_isDesignSeq_of_isNestedDesignSeq hX).choose_spec.1.2 n hn

/-- Uniqueness characterization of `hX.toDesignSeq`. -/
theorem IsNestedDesignSeq.eq_toDesignSeq {S : Set E} {X : ℕ → Set E}
    (hX : IsNestedDesignSeq S X) {y : ℕ → E} (hy : IsDesignSeq S y)
    (hpref : ∀ n ≥ 1, designPrefix y n = X n) : y = hX.toDesignSeq :=
  (existsUnique_isDesignSeq_of_isNestedDesignSeq hX).choose_spec.2 y ⟨hy, hpref⟩

/-- Bijection between injective point sequences in $S$ and nested sequences of designs in $S$
normalized by $X_0 = \emptyset$. -/
noncomputable def nestedDesignSeqEquiv (S : Set E) :
    {x : ℕ → E // IsDesignSeq S x} ≃ {X : ℕ → Set E // X 0 = ∅ ∧ IsNestedDesignSeq S X} where
  toFun x := ⟨designPrefix x.1, designPrefix_zero x.1, x.2.isNestedDesignSeq_designPrefix⟩
  invFun X := ⟨X.2.2.toDesignSeq, X.2.2.isDesignSeq_toDesignSeq⟩
  left_inv x := Subtype.ext
    (x.2.isNestedDesignSeq_designPrefix.eq_toDesignSeq x.2 fun _ _ ↦ rfl).symm
  right_inv X := Subtype.ext <| funext fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (designPrefix_zero _).trans X.2.1.symm
    · exact X.2.2.designPrefix_toDesignSeq hn

@[simp, grind =]
theorem nestedDesignSeqEquiv_apply (S : Set E) (x : {x : ℕ → E // IsDesignSeq S x}) :
    (nestedDesignSeqEquiv S x).1 = designPrefix x.1 := by rfl

@[simp, grind =]
theorem nestedDesignSeqEquiv_symm_apply (S : Set E)
    (X : {X : ℕ → Set E // X 0 = ∅ ∧ IsNestedDesignSeq S X}) :
    ((nestedDesignSeqEquiv S).symm X).1 = X.2.2.toDesignSeq := by rfl

end DesignSequences

section QuasiUniformity

variable {E : Type*} [PseudoMetricSpace E]

/-- A point sequence $x : \mathbb{N} \to E$ is quasi-uniform in $S$ if the mesh ratios of its
prefixes `designPrefix x n` ($n \ge 2$) are uniformly bounded above. -/
def IsQuasiUniform (S : Set E) (x : ℕ → E) : Prop :=
  ∃ b : ℝ, ∀ n ≥ 2, Metric.meshRatio (designPrefix x n) S ≤ b

theorem isQuasiUniform_def (S : Set E) (x : ℕ → E) :
    IsQuasiUniform S x = ∃ b : ℝ, ∀ n ≥ 2, Metric.meshRatio (designPrefix x n) S ≤ b := by rfl

@[grind =]
theorem isQuasiUniform_iff {S : Set E} {x : ℕ → E} :
    IsQuasiUniform S x ↔ ∃ b : ℝ, ∀ n ≥ 2, Metric.meshRatio (designPrefix x n) S ≤ b := by rfl

/-- A nested sequence of designs $X : \mathbb{N} \to \mathrm{Set}\,E$ is quasi-uniform in $S$ if
the mesh ratios `Metric.meshRatio (X n) S` ($n \ge 2$) are uniformly bounded above. -/
def IsQuasiUniformNested (S : Set E) (X : ℕ → Set E) : Prop :=
  ∃ b : ℝ, ∀ n ≥ 2, Metric.meshRatio (X n) S ≤ b

theorem isQuasiUniformNested_def (S : Set E) (X : ℕ → Set E) :
    IsQuasiUniformNested S X = ∃ b : ℝ, ∀ n ≥ 2, Metric.meshRatio (X n) S ≤ b := by rfl

@[grind =]
theorem isQuasiUniformNested_iff {S : Set E} {X : ℕ → Set E} :
    IsQuasiUniformNested S X ↔ ∃ b : ℝ, ∀ n ≥ 2, Metric.meshRatio (X n) S ≤ b := by rfl

/-- The extended-real uniformity constant $\sup_{n \ge 2} \rho(\mathbf{X}_n, S) \in [0, \infty]$
of a point sequence $x : \mathbb{N} \to E$ in $S$. -/
noncomputable def uniformityConstant (S : Set E) (x : ℕ → E) : ENNReal :=
  ⨆ (n : ℕ) (_ : 2 ≤ n), ENNReal.ofReal (Metric.meshRatio (designPrefix x n) S)

theorem uniformityConstant_def (S : Set E) (x : ℕ → E) :
    uniformityConstant S x =
      ⨆ (n : ℕ) (_ : 2 ≤ n), ENNReal.ofReal (Metric.meshRatio (designPrefix x n) S) := by rfl

/-- The extended-real uniformity constant $\sup_{n \ge 2} \rho(X_n, S) \in [0, \infty]$ of an
indexed family of point sets $X : \mathbb{N} \to \mathrm{Set}\,E$. -/
noncomputable def nestedUniformityConstant (S : Set E) (X : ℕ → Set E) : ENNReal :=
  ⨆ (n : ℕ) (_ : 2 ≤ n), ENNReal.ofReal (Metric.meshRatio (X n) S)

theorem nestedUniformityConstant_def (S : Set E) (X : ℕ → Set E) :
    nestedUniformityConstant S X =
      ⨆ (n : ℕ) (_ : 2 ≤ n), ENNReal.ofReal (Metric.meshRatio (X n) S) := by rfl

@[simp, grind =]
theorem nestedUniformityConstant_designPrefix (S : Set E) (x : ℕ → E) :
    nestedUniformityConstant S (designPrefix x) = uniformityConstant S x := by rfl

/-- A sequence $x$ is quasi-uniform in $S$ if and only if its uniformity constant is finite. -/
@[simp]
theorem isQuasiUniform_iff_uniformityConstant_lt_top {S : Set E} {x : ℕ → E} :
    IsQuasiUniform S x ↔ uniformityConstant S x < ⊤ := by
  rw [isQuasiUniform_iff, uniformityConstant_def]
  refine ⟨fun ⟨b, hb⟩ ↦ lt_of_le_of_lt (iSup₂_le fun n hn ↦ ENNReal.ofReal_le_ofReal (hb n hn))
    ENNReal.ofReal_lt_top, fun hlt ↦ ?_⟩
  refine ⟨(⨆ (n : ℕ) (_ : 2 ≤ n), ENNReal.ofReal (Metric.meshRatio (designPrefix x n) S)).toReal,
    fun n hn ↦ (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp ?_⟩
  exact le_iSup₂ (f := fun (k : ℕ) (_ : 2 ≤ k) ↦
    ENNReal.ofReal (Metric.meshRatio (designPrefix x k) S)) n hn

/-- A nested design sequence $X$ is quasi-uniform in $S$ if and only if its uniformity constant is
finite. -/
@[simp]
theorem isQuasiUniformNested_iff_nestedUniformityConstant_lt_top {S : Set E} {X : ℕ → Set E} :
    IsQuasiUniformNested S X ↔ nestedUniformityConstant S X < ⊤ := by
  rw [isQuasiUniformNested_iff, nestedUniformityConstant_def]
  refine ⟨fun ⟨b, hb⟩ ↦ lt_of_le_of_lt (iSup₂_le fun n hn ↦ ENNReal.ofReal_le_ofReal (hb n hn))
    ENNReal.ofReal_lt_top, fun hlt ↦ ?_⟩
  refine ⟨(⨆ (n : ℕ) (_ : 2 ≤ n), ENNReal.ofReal (Metric.meshRatio (X n) S)).toReal,
    fun n hn ↦ (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp ?_⟩
  exact le_iSup₂ (f := fun (k : ℕ) (_ : 2 ≤ k) ↦
    ENNReal.ofReal (Metric.meshRatio (X k) S)) n hn

/-- For a quasi-uniform sequence $x$, `(uniformityConstant S x).toReal` is the least upper bound
of the prefix mesh ratios $\{\rho(\mathbf{X}_n, S) : n \ge 2\}$. -/
theorem isLeast_upperBounds_toReal_uniformityConstant {S : Set E} {x : ℕ → E}
    (hx : IsQuasiUniform S x) :
    IsLeast (upperBounds {r : ℝ | ∃ n ≥ 2, Metric.meshRatio (designPrefix x n) S = r})
      (uniformityConstant S x).toReal := by
  have hlt : uniformityConstant S x < ⊤ := isQuasiUniform_iff_uniformityConstant_lt_top.mp hx
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro r ⟨n, hn, rfl⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hlt.ne, uniformityConstant_def]
    exact le_iSup₂ (f := fun (k : ℕ) (_ : 2 ≤ k) ↦
      ENNReal.ofReal (Metric.meshRatio (designPrefix x k) S)) n hn
  · have hb0 : 0 ≤ b := (meshRatio_nonneg (designPrefix x 2) S).trans (hb ⟨2, le_rfl, rfl⟩)
    have hle : uniformityConstant S x ≤ ENNReal.ofReal b := by
      rw [uniformityConstant_def]
      exact iSup₂_le fun n hn ↦ ENNReal.ofReal_le_ofReal (hb ⟨n, hn, rfl⟩)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hb0)

/-- For a quasi-uniform nested sequence $X$, `(nestedUniformityConstant S X).toReal` is the least
upper bound of the mesh ratios $\{\rho(X_n, S) : n \ge 2\}$. -/
theorem isLeast_upperBounds_toReal_nestedUniformityConstant {S : Set E} {X : ℕ → Set E}
    (hX : IsQuasiUniformNested S X) :
    IsLeast (upperBounds {r : ℝ | ∃ n ≥ 2, Metric.meshRatio (X n) S = r})
      (nestedUniformityConstant S X).toReal := by
  have hlt : nestedUniformityConstant S X < ⊤ :=
    isQuasiUniformNested_iff_nestedUniformityConstant_lt_top.mp hX
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro r ⟨n, hn, rfl⟩
    rw [← ENNReal.ofReal_le_iff_le_toReal hlt.ne, nestedUniformityConstant_def]
    exact le_iSup₂ (f := fun (k : ℕ) (_ : 2 ≤ k) ↦
      ENNReal.ofReal (Metric.meshRatio (X k) S)) n hn
  · have hb0 : 0 ≤ b := (meshRatio_nonneg (X 2) S).trans (hb ⟨2, le_rfl, rfl⟩)
    have hle : nestedUniformityConstant S X ≤ ENNReal.ofReal b := by
      rw [nestedUniformityConstant_def]
      exact iSup₂_le fun n hn ↦ ENNReal.ofReal_le_ofReal (hb ⟨n, hn, rfl⟩)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hb0)

/-- A design sequence $x$ in $S$ is mesh-ratio optimal (MR-optimal) if it minimizes
`uniformityConstant S` among all design sequences in $S$. -/
def IsMROptimal (S : Set E) (x : ℕ → E) : Prop :=
  IsDesignSeq S x ∧ ∀ y, IsDesignSeq S y → uniformityConstant S x ≤ uniformityConstant S y

theorem isMROptimal_def (S : Set E) (x : ℕ → E) :
    IsMROptimal S x =
      (IsDesignSeq S x ∧ ∀ y, IsDesignSeq S y → uniformityConstant S x ≤ uniformityConstant S y) :=
  by rfl

@[simp, grind =]
theorem isMROptimal_iff {S : Set E} {x : ℕ → E} :
    IsMROptimal S x ↔
      IsDesignSeq S x ∧ ∀ y, IsDesignSeq S y → uniformityConstant S x ≤ uniformityConstant S y :=
  by rfl

end QuasiUniformity

end Papers.arxiv_2112_10401

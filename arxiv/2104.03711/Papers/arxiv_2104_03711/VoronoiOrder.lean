module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Stegehuis, Lotte Weedage, "Degree
   distributions in AB random geometric graphs", arXiv:2104.03711,
   https://arxiv.org/abs/2104.03711, DOI: https://doi.org/10.1016/j.physa.2021.126460. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Higher-Order Voronoi Cells, Areas, and AB Random Geometric Graph Degrees

Higher-order metric Voronoi cells and cumulative Voronoi regions, Borel measurability and
measure-theoretic areas, Poisson and mixed-Poisson degree laws of $k$-nearest $AB$ random geometric
graphs, coefficients of variation, and exact one-dimensional characterizations on $\mathbb{R}$.

## Main declarations

- `voronoiCellOrder`, `voronoiCellLe`: $k$-th order and $\le k$-th order Voronoi
  cells, order-$1$ agreement with `Metric.openVoronoiCell`, cumulative union decomposition,
  disjointness, isometric equivariance, Borel measurability, and finite site-set partitioning.
- `voronoiAreaOrder`, `voronoiAreaLe`,
  `voronoiAreaLe_eq_sum_voronoiAreaOrder`,
  `voronoiAreaOrder_image_isometryEquiv`,
  `voronoiAreaLe_image_isometryEquiv`: areas $X_k(b)$ and $X_{\le k}(b)$, finite
  additivity, and invariance under measure-preserving isometries.
- `abPointCount`, `abDegree`,
  `hasLaw_abPointCount`, `prob_abPointCount_eq`,
  `hasLaw_abDegree`, `prob_abDegree_eq`,
  `mixedPoissonMeasure_map_mul_real_singleton`,
  `mixedPoissonMeasure_withDensity_real_singleton`,
  `hasLaw_abPointCount_prod`, `measurable_measure_Ioo`,
  `measurable_abPointCount_Ioo`: $AB$-graph degree laws and interval
  measurability.
- `coeffOfVariation`,
  `coeffOfVariation_id_map_cast_poissonMeasure`,
  `coeffOfVariation_id_map_cast_negativeBinomialMeasure`: coefficient of
  variation and Poisson / negative-binomial closed forms.
- `voronoiCellOrder_range_one`, `voronoiCellOrder_range_of_two_le`,
  `voronoiCellLe_range_subset_Ioo`, `Ioo_sdiff_voronoiCellLe_range_subset`,
  `voronoiCellLe_range_ae_eq_Ioo`, `existsUnique_mem_voronoiCellOrder_range`,
  `voronoiAreaOrder_volume_range`, `voronoiAreaLe_volume_range`:
  exact one-dimensional bi-infinite Voronoi cell and Lebesgue length formulas.

## Source correspondence

- `main.tex` (`arXiv:2104.03711v1`):
  - `\label{eq:number_of_points}` (`main.tex:209–211`): `abPointCount`,
    `hasLaw_abPointCount`, `prob_abPointCount_eq`,
    `abDegree`, `hasLaw_abDegree`,
    `prob_abDegree_eq`.
  - `\label{eq:degree_distribution}` (`main.tex:215–217`):
    `mixedPoissonMeasure_map_mul_real_singleton`,
    `mixedPoissonMeasure_withDensity_real_singleton`,
    `hasLaw_abPointCount_prod`, `measurable_measure_Ioo`,
    `measurable_abPointCount_Ioo`.
  - `\label{def:areas}` (`main.tex:225–227`): `voronoiCellOrder`,
    `voronoiAreaOrder`, `voronoiCellOrder_one_eq_openVoronoiCell`,
    `disjoint_voronoiCellOrder_of_ne_order`, `disjoint_voronoiCellOrder_of_ne_site`,
    `existsUnique_mem_voronoiCellOrder_of_finite`, `voronoiCellOrder_range_one`,
    `voronoiCellOrder_range_of_two_le`, `voronoiAreaOrder_volume_range`.
  - `\label{def:k-tharea}` (`main.tex:229–231`): `voronoiCellLe`,
    `voronoiAreaLe`, `voronoiCellLe_eq_biUnion_voronoiCellOrder`,
    `voronoiAreaLe_eq_sum_voronoiAreaOrder`,
    `voronoiCellLe_range_subset_Ioo`, `voronoiCellLe_range_ae_eq_Ioo`,
    `voronoiAreaLe_volume_range`.
  - `\label{eq:cv1}`, `\label{eq:cv3}` (`main.tex:336–340, 422–427, 516–521`):
    `coeffOfVariation`, `coeffOfVariation_eq_of_hasLaw`,
    `coeffOfVariation_id_map_cast_poissonMeasure`,
    `coeffOfVariation_id_map_cast_poissonMeasure_eq_one_div_sqrt`,
    `coeffOfVariation_id_map_cast_negativeBinomialMeasure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_03711

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat ProbabilityTheory Topology

/-! ### 1. Higher-Order and Cumulative Voronoi Cells -/


section PseudoMetricSpace

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- The $k$-th order Voronoi cell of $b \in E$ relative to $B \subseteq E$: points $y \in E$ off
equidistant bisectors of $b$ with $1 \le k$, $b \in B$, and exactly $k - 1$ closer sites in $B$. -/
def voronoiCellOrder (B : Set E) (k : ℕ) (b : E) : Set E :=
  {y | 1 ≤ k ∧ b ∈ B ∧ (∀ b' ∈ B, b' ≠ b → dist y b' ≠ dist y b) ∧
    ENat.card {b' : E // b' ∈ B ∧ dist y b' < dist y b} = ((k - 1 : ℕ) : ℕ∞)}

lemma voronoiCellOrder_def (B : Set E) (k : ℕ) (b : E) :
    voronoiCellOrder B k b =
      {y | 1 ≤ k ∧ b ∈ B ∧ (∀ b' ∈ B, b' ≠ b → dist y b' ≠ dist y b) ∧
        ENat.card {b' : E // b' ∈ B ∧ dist y b' < dist y b} = ((k - 1 : ℕ) : ℕ∞)} := by rfl

@[simp, grind =]
lemma mem_voronoiCellOrder_iff {B : Set E} {k : ℕ} {b y : E} :
    y ∈ voronoiCellOrder B k b ↔
      1 ≤ k ∧ b ∈ B ∧ (∀ b' ∈ B, b' ≠ b → dist y b' ≠ dist y b) ∧
        ENat.card {b' : E // b' ∈ B ∧ dist y b' < dist y b} = ((k - 1 : ℕ) : ℕ∞) := by rfl

@[simp]
lemma voronoiCellOrder_zero (B : Set E) (b : E) : voronoiCellOrder B 0 b = ∅ := by ext y; simp

/-- If $b \notin B$, then `voronoiCellOrder B k b` is empty for every order $k$. -/
lemma voronoiCellOrder_of_notMem {B : Set E} {b : E} (hb : b ∉ B) (k : ℕ) :
    voronoiCellOrder B k b = ∅ := by ext y; simp [hb]

/-- For $b \in B$, `voronoiCellOrder B 1 b` coincides with `Metric.openVoronoiCell B b`. -/
theorem voronoiCellOrder_one_eq_openVoronoiCell {B : Set E} {b : E} (hb : b ∈ B) :
    voronoiCellOrder B 1 b = Metric.openVoronoiCell B b := by
  ext y
  rw [mem_voronoiCellOrder_iff, Metric.mem_openVoronoiCell_iff, ← Set.encard_ofPred]
  simp only [le_refl, hb, tsub_self, Nat.cast_zero, Set.encard_eq_zero,
    Set.eq_empty_iff_forall_notMem, Set.mem_ofPred_eq, not_and, not_lt, true_and]
  refine ⟨fun ⟨hne, hle⟩ b' hb' hbb' ↦ lt_of_le_of_ne (hle b' hb') (hne b' hb' hbb').symm,
    fun hlt ↦ ⟨fun b' hb' hbb' ↦ (hlt b' hb' hbb').ne', fun b' hb' ↦ ?_⟩⟩
  rcases eq_or_ne b' b with rfl | hbb'
  · exact le_rfl
  · exact (hlt b' hb' hbb').le

/-- Distinct orders $j \ne j'$ yield disjoint higher-order Voronoi cells for the same site $b$. -/
theorem disjoint_voronoiCellOrder_of_ne_order (B : Set E) (b : E) {j j' : ℕ} (h : j ≠ j') :
    Disjoint (voronoiCellOrder B j b) (voronoiCellOrder B j' b) := by
  refine Set.disjoint_left.2 fun y hy hy' ↦ h ?_
  have hj : 1 ≤ j := hy.1
  have hj' : 1 ≤ j' := hy'.1
  have heq : (j - 1 : ℕ) = j' - 1 := Nat.cast_injective (hy.2.2.2.symm.trans hy'.2.2.2)
  omega

private lemma not_mem_voronoiCellOrder_both_of_dist_lt {B : Set E} {k : ℕ} {b₁ b₂ y : E}
    (hy₁ : y ∈ voronoiCellOrder B k b₁) (hy₂ : y ∈ voronoiCellOrder B k b₂)
    (hlt : dist y b₁ < dist y b₂) : False := by
  rw [mem_voronoiCellOrder_iff, ← Set.encard_ofPred] at hy₁ hy₂
  have hb₁_not : b₁ ∉ {b' : E | b' ∈ B ∧ dist y b' < dist y b₁} := fun h ↦ lt_irrefl _ h.2
  have hsub : insert b₁ {b' : E | b' ∈ B ∧ dist y b' < dist y b₁} ⊆
      {b' : E | b' ∈ B ∧ dist y b' < dist y b₂} := fun x hx ↦
    (Set.mem_insert_iff.1 hx).elim (fun h ↦ h ▸ ⟨hy₁.2.1, hlt⟩) (fun h ↦ ⟨h.1, h.2.trans hlt⟩)
  have hle := Set.encard_le_encard hsub
  rw [Set.encard_insert_of_notMem hb₁_not, hy₁.2.2.2, hy₂.2.2.2] at hle
  norm_cast at hle; omega

/-- Distinct sites $b_1 \ne b_2$ have disjoint $k$-th order Voronoi cells for every $k$. -/
theorem disjoint_voronoiCellOrder_of_ne_site (B : Set E) (k : ℕ) {b₁ b₂ : E} (h : b₁ ≠ b₂) :
    Disjoint (voronoiCellOrder B k b₁) (voronoiCellOrder B k b₂) := by
  refine Set.disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
  rcases (hy₁.2.2.1 b₂ hy₂.2.1 h.symm).lt_or_gt with hlt | hgt
  · exact not_mem_voronoiCellOrder_both_of_dist_lt hy₂ hy₁ hlt
  · exact not_mem_voronoiCellOrder_both_of_dist_lt hy₁ hy₂ hgt

private lemma encard_closer_image_isometryEquiv (e : E ≃ᵢ F) (B : Set E) (b y : E) :
    ENat.card {b' : F // b' ∈ e '' B ∧ dist (e y) b' < dist (e y) (e b)} =
      ENat.card {b' : E // b' ∈ B ∧ dist y b' < dist y b} := by
  simp_rw [← Set.encard_ofPred]
  have himg : {b' : F | b' ∈ e '' B ∧ dist (e y) b' < dist (e y) (e b)} =
      e '' {b' : E | b' ∈ B ∧ dist y b' < dist y b} := by
    ext z; constructor
    · rintro ⟨⟨x, hxB, rfl⟩, hlt⟩; exact ⟨x, ⟨hxB, by simpa only [e.dist_eq] using hlt⟩, rfl⟩
    · rintro ⟨x, ⟨hxB, hlt⟩, rfl⟩; exact ⟨⟨x, hxB, rfl⟩, by simpa only [e.dist_eq] using hlt⟩
  rw [himg, e.injective.encard_image]

/-- Equivariance of $k$-th order Voronoi cells under isometric equivalences $e : E \simeq_i F$. -/
theorem voronoiCellOrder_image_isometryEquiv (e : E ≃ᵢ F) (B : Set E) (k : ℕ) (b : E) :
    e '' voronoiCellOrder B k b = voronoiCellOrder (e '' B) k (e b) := by
  ext z; obtain ⟨y, rfl⟩ := e.surjective z
  rw [e.injective.mem_set_image, mem_voronoiCellOrder_iff, mem_voronoiCellOrder_iff,
    encard_closer_image_isometryEquiv, e.injective.mem_set_image]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ⟨?_, ?_⟩
  · rintro h _ ⟨b', hb', rfl⟩ hne
    simpa only [e.dist_eq] using h b' hb' (fun h' ↦ hne (congrArg e h'))
  · intro h b' hb' hne
    simpa only [e.dist_eq] using h (e b') ⟨b', hb', rfl⟩ (e.injective.ne hne)

/-- Preimage of a $k$-th order Voronoi cell under an isometric equivalence $e : E \simeq_i F$. -/
theorem voronoiCellOrder_preimage_isometryEquiv (e : E ≃ᵢ F) (B : Set F) (k : ℕ) (b : F) :
    e ⁻¹' voronoiCellOrder B k b = voronoiCellOrder (e ⁻¹' B) k (e.symm b) := by
  have heq := voronoiCellOrder_image_isometryEquiv e.symm B k b
  have hpre : ∀ S : Set F, (e.symm : F → E) '' S = e ⁻¹' S := e.toEquiv.image_symm_eq_preimage
  rwa [hpre, hpre] at heq

/-- The cumulative ($\le k$-th order) Voronoi cell of $b \in E$ relative to $B \subseteq E$: points
$y \in E$ off equidistant bisectors of $b$ with $b \in B$ and fewer than $k$ closer sites in $B$. -/
def voronoiCellLe (B : Set E) (k : ℕ) (b : E) : Set E :=
  {y | b ∈ B ∧ (∀ b' ∈ B, b' ≠ b → dist y b' ≠ dist y b) ∧
    ENat.card {b' : E // b' ∈ B ∧ dist y b' < dist y b} < (k : ℕ∞)}

lemma voronoiCellLe_def (B : Set E) (k : ℕ) (b : E) :
    voronoiCellLe B k b =
      {y | b ∈ B ∧ (∀ b' ∈ B, b' ≠ b → dist y b' ≠ dist y b) ∧
        ENat.card {b' : E // b' ∈ B ∧ dist y b' < dist y b} < (k : ℕ∞)} := by rfl

@[simp, grind =]
lemma mem_voronoiCellLe_iff {B : Set E} {k : ℕ} {b y : E} :
    y ∈ voronoiCellLe B k b ↔
      b ∈ B ∧ (∀ b' ∈ B, b' ≠ b → dist y b' ≠ dist y b) ∧
        ENat.card {b' : E // b' ∈ B ∧ dist y b' < dist y b} < (k : ℕ∞) := by rfl

@[simp]
lemma voronoiCellLe_zero (B : Set E) (b : E) : voronoiCellLe B 0 b = ∅ := by ext y; simp

/-- If $b \notin B$, then `voronoiCellLe B k b` is empty for every $k$. -/
lemma voronoiCellLe_of_notMem {B : Set E} {b : E} (hb : b ∉ B) (k : ℕ) :
    voronoiCellLe B k b = ∅ := by ext y; simp [hb]

/-- Cumulative Voronoi cell decomposition into $j$-th order cells over $1 \le j \le k$. -/
theorem voronoiCellLe_eq_biUnion_voronoiCellOrder (B : Set E) (k : ℕ) (b : E) :
    voronoiCellLe B k b = ⋃ j ∈ Finset.Icc 1 k, voronoiCellOrder B j b := by
  ext y
  simp only [mem_voronoiCellLe_iff, Set.mem_iUnion, Finset.mem_Icc, mem_voronoiCellOrder_iff]
  constructor
  · rintro ⟨hb, hne, hlt⟩
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (hlt.trans_le le_top).ne
    rw [← hm] at hlt ⊢
    have hmk : m < k := Nat.cast_lt.1 hlt
    exact ⟨m + 1, ⟨by omega, by omega⟩, by omega, hb, hne, by simp⟩
  · rintro ⟨j, ⟨hj1, hjk⟩, _, hb, hne, hcard⟩
    exact ⟨hb, hne, hcard.trans_lt (Nat.cast_lt.2 (by omega))⟩

@[simp]
lemma voronoiCellLe_one (B : Set E) (b : E) :
    voronoiCellLe B 1 b = voronoiCellOrder B 1 b := by
  simp [voronoiCellLe_eq_biUnion_voronoiCellOrder]

/-- For $b \in B$, `voronoiCellLe B 1 b` coincides with `Metric.openVoronoiCell B b`. -/
theorem voronoiCellLe_one_eq_openVoronoiCell {B : Set E} {b : E} (hb : b ∈ B) :
    voronoiCellLe B 1 b = Metric.openVoronoiCell B b := by
  rw [voronoiCellLe_one, voronoiCellOrder_one_eq_openVoronoiCell hb]

/-- Monotonicity of `voronoiCellLe` in the connectivity order $k$. -/
theorem voronoiCellLe_mono {B : Set E} {b : E} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    voronoiCellLe B k₁ b ⊆ voronoiCellLe B k₂ b := fun _ hy ↦
  ⟨hy.1, hy.2.1, hy.2.2.trans_le (Nat.cast_le.2 h)⟩

/-- Equivariance of cumulative Voronoi cells under isometric equivalences $e : E \simeq_i F$. -/
theorem voronoiCellLe_image_isometryEquiv (e : E ≃ᵢ F) (B : Set E) (k : ℕ) (b : E) :
    e '' voronoiCellLe B k b = voronoiCellLe (e '' B) k (e b) := by
  simp only [voronoiCellLe_eq_biUnion_voronoiCellOrder, Set.image_iUnion,
    voronoiCellOrder_image_isometryEquiv]

/-- Preimage of a cumulative Voronoi cell under an isometric equivalence $e : E \simeq_i F$. -/
theorem voronoiCellLe_preimage_isometryEquiv (e : E ≃ᵢ F) (B : Set F) (k : ℕ) (b : F) :
    e ⁻¹' voronoiCellLe B k b = voronoiCellLe (e ⁻¹' B) k (e.symm b) := by
  simp only [voronoiCellLe_eq_biUnion_voronoiCellOrder, Set.preimage_iUnion,
    voronoiCellOrder_preimage_isometryEquiv]

/-- The set of points $y \in E$ for which at least $m$ points of $B$ lie strictly closer to $y$
than $b$ is topologically open. -/
theorem isOpen_le_card_closer (B : Set E) (b : E) (m : ℕ) :
    IsOpen {y : E | (m : ℕ∞) ≤ ENat.card {b' : E // b' ∈ B ∧ dist y b' < dist y b}} := by
  have heq : {y : E | (m : ℕ∞) ≤ ENat.card {b' : E // b' ∈ B ∧ dist y b' < dist y b}} =
      ⋃ (f : {f : Fin m → E // (∀ i, f i ∈ B) ∧ Function.Injective f}),
        ⋂ i : Fin m, {y : E | dist y (f.1 i) < dist y b} := by
    ext y
    simp only [Set.mem_ofPred_eq, ← Set.encard_ofPred, Set.le_encard_iff_exists_fin_injective,
      Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
    exact ⟨fun ⟨f, hf, hfi⟩ ↦ ⟨f, ⟨fun i ↦ (hf i).1, hfi⟩, fun i ↦ (hf i).2⟩,
      fun ⟨f, ⟨hfB, hfi⟩, hd⟩ ↦ ⟨f, fun i ↦ ⟨hfB i, hd i⟩, hfi⟩⟩
  rw [heq]
  exact isOpen_iUnion fun _ ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt (by fun_prop) (by fun_prop)

/-- Whenever $B \subseteq E$ is countable, `voronoiCellOrder B k b` is Borel measurable. -/
theorem measurableSet_voronoiCellOrder_of_countable [MeasurableSpace E] [OpensMeasurableSpace E]
    {B : Set E} (hB : B.Countable) (k : ℕ) (b : E) :
    MeasurableSet (voronoiCellOrder B k b) := by
  by_cases hk : 1 ≤ k
  · by_cases hb : b ∈ B
    · let m : ℕ := k - 1
      have heq : voronoiCellOrder B k b =
          (⋂ b' ∈ B \ {b}, {y : E | dist y b' ≠ dist y b}) ∩
            ({y : E | (m : ℕ∞) ≤ ENat.card {b' : E // b' ∈ B ∧ dist y b' < dist y b}} \
              {y : E | ((m + 1 : ℕ) : ℕ∞) ≤
                ENat.card {b' : E // b' ∈ B ∧ dist y b' < dist y b}}) := by
        ext y; rw [mem_voronoiCellOrder_iff]
        simp only [hk, hb, true_and, Set.mem_inter_iff, Set.mem_iInter, Set.mem_sdiff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq, and_imp]
        refine and_congr_right fun _ ↦ ?_
        change ENat.card {b' : E // b' ∈ B ∧ dist y b' < dist y b} = (m : ℕ∞) ↔ _
        generalize ENat.card {b' : E // b' ∈ B ∧ dist y b' < dist y b} = c
        cases c with
        | top =>
          simp only [le_top, not_true_eq_false, and_false, iff_false]
          exact ENat.top_ne_natCast m
        | coe n => norm_cast; omega
      rw [heq]
      refine MeasurableSet.inter ?_
        ((isOpen_le_card_closer B b m).measurableSet.diff
          (isOpen_le_card_closer B b (m + 1)).measurableSet)
      exact MeasurableSet.biInter (hB.mono Set.sdiff_subset) fun _ _ ↦
        (isOpen_ne_fun (by fun_prop) (by fun_prop)).measurableSet
    · rw [voronoiCellOrder_of_notMem hb]; exact MeasurableSet.empty
  · rw [show k = 0 by omega, voronoiCellOrder_zero]; exact MeasurableSet.empty

/-- Whenever $B \subseteq E$ is countable, `voronoiCellLe B k b` is Borel measurable. -/
theorem measurableSet_voronoiCellLe_of_countable [MeasurableSpace E] [OpensMeasurableSpace E]
    {B : Set E} (hB : B.Countable) (k : ℕ) (b : E) :
    MeasurableSet (voronoiCellLe B k b) := by
  rw [voronoiCellLe_eq_biUnion_voronoiCellOrder]
  exact Finset.measurableSet_biUnion _ fun j _ ↦ measurableSet_voronoiCellOrder_of_countable hB j b

/-- If $B \subseteq E$ is finite, $1 \le k \le \lvert B \rvert$, and $y \in E$ has pairwise distinct
distances to $B$, there is a unique $b \in B$ with $y \in \mathrm{voronoiCellOrder}(B, k, b)$. -/
theorem existsUnique_mem_voronoiCellOrder_of_finite {B : Set E} (hB : B.Finite) {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ B.ncard) {y : E}
    (hdist : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → dist y b₁ ≠ dist y b₂) :
    ∃! b, b ∈ B ∧ y ∈ voronoiCellOrder B k b := by
  classical
  let F : Finset E := hB.toFinset
  have hinjB : Set.InjOn (dist y) B := fun b₁ hb₁ b₂ hb₂ heq ↦
    by_contra fun hne ↦ hdist b₁ hb₁ b₂ hb₂ hne heq
  have hinjF : Set.InjOn (dist y) (F : Set E) := by
    simpa only [F, Set.Finite.coe_toFinset] using hinjB
  let D : Finset ℝ := F.image (dist y)
  have hDcard : D.card = B.ncard :=
    (Finset.card_image_of_injOn hinjF).trans (Set.ncard_eq_toFinset_card B hB).symm
  let e : Fin B.ncard ↪o ℝ := D.orderEmbOfFin hDcard
  let i₀ : Fin B.ncard := ⟨k - 1, by omega⟩
  obtain ⟨b, hbF, hdist_b⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem D hDcard i₀)
  have hbB : b ∈ B := hB.mem_toFinset.1 hbF
  have hyb : y ∈ voronoiCellOrder B k b := by
    rw [mem_voronoiCellOrder_iff, ← Set.encard_ofPred]
    refine ⟨hk1, hbB, fun b' hb' hne ↦ hdist b' hb' b hbB hne, ?_⟩
    have hsub_B : {b' : E | b' ∈ B ∧ dist y b' < dist y b} ⊆ B := fun _ h ↦ h.1
    rw [← (hinjB.mono hsub_B).encard_image]
    have himg : dist y '' {b' : E | b' ∈ B ∧ dist y b' < dist y b} =
        e '' ((Finset.Iio i₀ : Finset (Fin B.ncard)) : Set (Fin B.ncard)) := by
      ext r
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Iio]
      constructor
      · rintro ⟨b', ⟨hb'B, hlt⟩, rfl⟩
        have hmemD : dist y b' ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin D hDcard, Finset.coe_image, Set.Finite.coe_toFinset]
          exact ⟨b', hb'B, rfl⟩
        obtain ⟨j, hj⟩ := hmemD
        exact ⟨j, by rwa [← e.lt_iff_lt, hj, ← hdist_b], hj⟩
      · rintro ⟨j, hji₀, rfl⟩
        obtain ⟨b', hb'F, hb'eq⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem D hDcard j)
        exact ⟨b', ⟨hB.mem_toFinset.1 hb'F, by rw [hb'eq, hdist_b, e.lt_iff_lt]; exact hji₀⟩, hb'eq⟩
    rw [himg, e.injective.encard_image, Set.encard_coe_eq_coe_finsetCard, Fin.card_Iio]
  refine ⟨b, ⟨hbB, hyb⟩, fun b' ⟨_, hyb'⟩ ↦ by_contra fun hne ↦ ?_⟩
  exact Set.disjoint_left.1 (disjoint_voronoiCellOrder_of_ne_site B k hne) hyb' hyb

/-- If $B \subseteq E$ is finite, $1 \le k \le \lvert B \rvert$, and $y \in E$ has pairwise distinct
distances to $B$, then $y \in \bigcup_{b \in B} \mathrm{voronoiCellOrder}(B, k, b)$. -/
theorem mem_biUnion_voronoiCellOrder_of_finite {B : Set E} (hB : B.Finite) {k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ B.ncard) {y : E}
    (hdist : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → dist y b₁ ≠ dist y b₂) :
    y ∈ ⋃ b ∈ B, voronoiCellOrder B k b := by
  obtain ⟨b, ⟨hbB, hyb⟩, _⟩ := existsUnique_mem_voronoiCellOrder_of_finite hB hk1 hkN hdist
  exact Set.mem_biUnion hbB hyb

end PseudoMetricSpace


/-! ### 2. Higher-Order Voronoi Areas -/


section Areas

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
  [MeasurableSpace E] [MeasurableSpace F]

/-- The real-valued measure $X_k(b) = \mu(\mathrm{voronoiCellOrder}(B, k, b))$. -/
noncomputable def voronoiAreaOrder (μ : Measure E) (B : Set E) (k : ℕ) (b : E) : ℝ :=
  μ.real (voronoiCellOrder B k b)

lemma voronoiAreaOrder_def (μ : Measure E) (B : Set E) (k : ℕ) (b : E) :
    voronoiAreaOrder μ B k b = μ.real (voronoiCellOrder B k b) := by rfl

/-- The real-valued measure $X_{\le k}(b) = \mu(\mathrm{voronoiCellLe}(B, k, b))$. -/
noncomputable def voronoiAreaLe (μ : Measure E) (B : Set E) (k : ℕ) (b : E) : ℝ :=
  μ.real (voronoiCellLe B k b)

lemma voronoiAreaLe_def (μ : Measure E) (B : Set E) (k : ℕ) (b : E) :
    voronoiAreaLe μ B k b = μ.real (voronoiCellLe B k b) := by rfl

/-- Nonnegativity of `voronoiAreaOrder`. -/
lemma voronoiAreaOrder_nonneg (μ : Measure E) (B : Set E) (k : ℕ) (b : E) :
    0 ≤ voronoiAreaOrder μ B k b := measureReal_nonneg

/-- Nonnegativity of `voronoiAreaLe`. -/
lemma voronoiAreaLe_nonneg (μ : Measure E) (B : Set E) (k : ℕ) (b : E) :
    0 ≤ voronoiAreaLe μ B k b := measureReal_nonneg

@[simp]
lemma voronoiAreaOrder_zero (μ : Measure E) (B : Set E) (b : E) :
    voronoiAreaOrder μ B 0 b = 0 := by simp [voronoiAreaOrder_def]

/-- If $b \notin B$, then `voronoiAreaOrder μ B k b = 0`. -/
lemma voronoiAreaOrder_of_notMem (μ : Measure E) {B : Set E} {b : E} (hb : b ∉ B) (k : ℕ) :
    voronoiAreaOrder μ B k b = 0 := by
  simp [voronoiAreaOrder_def, voronoiCellOrder_of_notMem hb]

@[simp]
lemma voronoiAreaLe_zero (μ : Measure E) (B : Set E) (b : E) :
    voronoiAreaLe μ B 0 b = 0 := by simp [voronoiAreaLe_def]

/-- If $b \notin B$, then `voronoiAreaLe μ B k b = 0`. -/
lemma voronoiAreaLe_of_notMem (μ : Measure E) {B : Set E} {b : E} (hb : b ∉ B) (k : ℕ) :
    voronoiAreaLe μ B k b = 0 := by simp [voronoiAreaLe_def, voronoiCellLe_of_notMem hb]

/-- At order $k = 1$, `voronoiAreaLe μ B 1 b` equals `voronoiAreaOrder μ B 1 b`. -/
theorem voronoiAreaLe_one_eq_voronoiAreaOrder_one (μ : Measure E) (B : Set E) (b : E) :
    voronoiAreaLe μ B 1 b = voronoiAreaOrder μ B 1 b := by
  simp [voronoiAreaLe_def, voronoiAreaOrder_def]

/-- Additivity of cumulative Voronoi areas: $X_{\le k}(b) = \sum_{j=1}^k X_j(b)$. -/
theorem voronoiAreaLe_eq_sum_voronoiAreaOrder [OpensMeasurableSpace E] (μ : Measure E)
    {B : Set E} (hB : B.Countable) (k : ℕ) (b : E)
    (hfin : ∀ j ∈ Finset.Icc 1 k, μ (voronoiCellOrder B j b) ≠ ⊤) :
    voronoiAreaLe μ B k b = ∑ j ∈ Finset.Icc 1 k, voronoiAreaOrder μ B j b := by
  rw [voronoiAreaLe_def, voronoiCellLe_eq_biUnion_voronoiCellOrder,
    measureReal_biUnion_finset
      (fun j _ j' _ hne ↦ disjoint_voronoiCellOrder_of_ne_order B b hne)
      (fun j _ ↦ measurableSet_voronoiCellOrder_of_countable hB j b) hfin]
  rfl

/-- Additivity of cumulative Voronoi areas under a finite measure $\mu$. -/
theorem voronoiAreaLe_eq_sum_voronoiAreaOrder_of_isFiniteMeasure [OpensMeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {B : Set E} (hB : B.Countable) (k : ℕ) (b : E) :
    voronoiAreaLe μ B k b = ∑ j ∈ Finset.Icc 1 k, voronoiAreaOrder μ B j b :=
  voronoiAreaLe_eq_sum_voronoiAreaOrder μ hB k b fun _ _ ↦ measure_ne_top μ _

private lemma measureReal_eq_preimage_isometryEquiv [BorelSpace E] [BorelSpace F]
    {μ : Measure E} {ν : Measure F} (e : E ≃ᵢ F) (he : MeasurePreserving e μ ν) (S : Set F) :
    ν.real S = μ.real (e ⁻¹' S) := by
  rw [measureReal_def, measureReal_def, ← he.map_eq, ← e.coe_toHomeomorph,
    ← e.toHomeomorph.toMeasurableEquiv_coe, MeasurableEquiv.map_apply,
    Homeomorph.toMeasurableEquiv_coe, e.coe_toHomeomorph]

/-- Invariance of $k$-th order Voronoi areas under a measure-preserving isometry on Borel spaces. -/
theorem voronoiAreaOrder_image_isometryEquiv [BorelSpace E] [BorelSpace F]
    {μ : Measure E} {ν : Measure F} (e : E ≃ᵢ F) (he : MeasurePreserving e μ ν)
    (B : Set E) (k : ℕ) (b : E) :
    voronoiAreaOrder ν (e '' B) k (e b) = voronoiAreaOrder μ B k b := by
  rw [voronoiAreaOrder_def, voronoiAreaOrder_def, measureReal_eq_preimage_isometryEquiv e he,
    voronoiCellOrder_preimage_isometryEquiv, e.symm_apply_apply,
    Set.preimage_image_eq B e.injective]

/-- Invariance of cumulative Voronoi areas under a measure-preserving isometry on Borel spaces. -/
theorem voronoiAreaLe_image_isometryEquiv [BorelSpace E] [BorelSpace F]
    {μ : Measure E} {ν : Measure F} (e : E ≃ᵢ F) (he : MeasurePreserving e μ ν)
    (B : Set E) (k : ℕ) (b : E) :
    voronoiAreaLe ν (e '' B) k (e b) = voronoiAreaLe μ B k b := by
  rw [voronoiAreaLe_def, voronoiAreaLe_def, measureReal_eq_preimage_isometryEquiv e he,
    voronoiCellLe_preimage_isometryEquiv, e.symm_apply_apply,
    Set.preimage_image_eq B e.injective]

/-- Invariance of $k$-th order Voronoi areas under a measure-preserving isometry for countable
$B$. -/
theorem voronoiAreaOrder_image_isometryEquiv_of_countable [OpensMeasurableSpace F]
    {μ : Measure E} {ν : Measure F} (e : E ≃ᵢ F) (he : MeasurePreserving e μ ν)
    {B : Set E} (hB : B.Countable) (k : ℕ) (b : E) :
    voronoiAreaOrder ν (e '' B) k (e b) = voronoiAreaOrder μ B k b := by
  rw [voronoiAreaOrder_def, voronoiAreaOrder_def, measureReal_def, measureReal_def,
    ← he.measure_preimage
      (measurableSet_voronoiCellOrder_of_countable (hB.image e) k (e b)).nullMeasurableSet,
    voronoiCellOrder_preimage_isometryEquiv, e.symm_apply_apply,
    Set.preimage_image_eq B e.injective]

/-- Invariance of cumulative Voronoi areas under a measure-preserving isometry for countable $B$. -/
theorem voronoiAreaLe_image_isometryEquiv_of_countable [OpensMeasurableSpace F]
    {μ : Measure E} {ν : Measure F} (e : E ≃ᵢ F) (he : MeasurePreserving e μ ν)
    {B : Set E} (hB : B.Countable) (k : ℕ) (b : E) :
    voronoiAreaLe ν (e '' B) k (e b) = voronoiAreaLe μ B k b := by
  rw [voronoiAreaLe_def, voronoiAreaLe_def, measureReal_def, measureReal_def,
    ← he.measure_preimage
      (measurableSet_voronoiCellLe_of_countable (hB.image e) k (e b)).nullMeasurableSet,
    voronoiCellLe_preimage_isometryEquiv, e.symm_apply_apply,
    Set.preimage_image_eq B e.injective]

/-- Symmetry invariance of `voronoiAreaOrder` under a measure-preserving self-isometry fixing
$B$. -/
theorem voronoiAreaOrder_isometryEquiv_self [BorelSpace E] {μ : Measure E} (e : E ≃ᵢ E)
    (he : MeasurePreserving e μ μ) {B : Set E} (hB : e '' B = B) (k : ℕ) (b : E) :
    voronoiAreaOrder μ B k (e b) = voronoiAreaOrder μ B k b := by
  simpa only [hB] using voronoiAreaOrder_image_isometryEquiv e he B k b

/-- Symmetry invariance of `voronoiAreaLe` under a measure-preserving self-isometry fixing $B$. -/
theorem voronoiAreaLe_isometryEquiv_self [BorelSpace E] {μ : Measure E} (e : E ≃ᵢ E)
    (he : MeasurePreserving e μ μ) {B : Set E} (hB : e '' B = B) (k : ℕ) (b : E) :
    voronoiAreaLe μ B k (e b) = voronoiAreaLe μ B k b := by
  simpa only [hB] using voronoiAreaLe_image_isometryEquiv e he B k b

end Areas


/-! ### 3. AB Random Geometric Graph Degrees and Coefficient of Variation -/


section PointCount

variable {Ω E : Type*} [MeasurableSpace E]

/-- Natural-valued point count $\lfloor N_A(\omega)(S) \rfloor_{\mathbb{N}}$ of $N_A$ in $S$. -/
noncomputable def abPointCount (N_A : Ω → Measure E) (S : Set E) (ω : Ω) : ℕ :=
  ⌊(N_A ω S).toNNReal⌋₊

lemma abPointCount_def (N_A : Ω → Measure E) (S : Set E) (ω : Ω) :
    abPointCount N_A S ω = ⌊(N_A ω S).toNNReal⌋₊ := by rfl

@[simp]
lemma abPointCount_empty (N_A : Ω → Measure E) (ω : Ω) : abPointCount N_A ∅ ω = 0 := by
  simp [abPointCount_def]

/-- Measurability of `abPointCount N_A S` when $N_A$ and $S$ are measurable. -/
@[fun_prop]
theorem measurable_abPointCount [MeasurableSpace Ω] {N_A : Ω → Measure E} (hN : Measurable N_A)
    {S : Set E} (hS : MeasurableSet S) :
    Measurable (abPointCount N_A S) :=
  ((Measure.measurable_coe hS).comp hN).ennreal_toNNReal.nat_floor

/-- For a Poisson random measure $N_A$ with intensity $\lambda_A \mu$ ($\lambda_A \ge 0$), the point
count in any measurable region $S$ with $\mu(S) < \infty$ has law
$\mathrm{Poisson}(\lambda_A \mu(S))$. -/
theorem hasLaw_abPointCount [MeasurableSpace Ω] {P : Measure Ω} {N_A : Ω → Measure E}
    {μ : Measure E} {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 ≤ lam_A) {S : Set E} (hS : MeasurableSet S) (hfin : μ S ≠ ⊤) :
    HasLaw (abPointCount N_A S) (poissonMeasure (Real.toNNReal (lam_A * μ.real S))) P := by
  have hΛfin : (ENNReal.ofReal lam_A • μ) S < ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top
  have hrate : ((ENNReal.ofReal lam_A • μ) S).toNNReal = Real.toNNReal (lam_A * μ.real S) := by
    apply NNReal.coe_inj.1
    change ((ENNReal.ofReal lam_A • μ) S).toReal = _
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hlam, measureReal_def,
      Real.coe_toNNReal _ (mul_nonneg hlam ENNReal.toReal_nonneg)]
  have hfn : abPointCount N_A S = fun ω ↦ ⌊(N_A ω S).toNNReal⌋₊ := funext (abPointCount_def N_A S)
  rw [hfn, ← hrate]
  exact hN.hasLaw_natFloor hS hΛfin

/-- Point-count probability mass formula:
$\mathbb{P}(N_A(S) = n) = \frac{(\lambda_A \mu(S))^n}{n!} e^{-\lambda_A \mu(S)}$. -/
theorem prob_abPointCount_eq [MeasurableSpace Ω] {P : Measure Ω} {N_A : Ω → Measure E}
    {μ : Measure E} {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 ≤ lam_A) {S : Set E} (hS : MeasurableSet S) (hfin : μ S ≠ ⊤) (n : ℕ) :
    P.real {ω | abPointCount N_A S ω = n} =
      (lam_A * μ.real S) ^ n / n.factorial * Real.exp (-(lam_A * μ.real S)) := by
  have hlaw := hasLaw_abPointCount hN hlam hS hfin
  have hmeas := measurable_abPointCount hN.measurable hS
  change P.real (abPointCount N_A S ⁻¹' {n}) = _
  rw [← map_measureReal_apply hmeas (measurableSet_singleton n), hlaw.map_eq,
    poissonMeasure_real_singleton,
    Real.coe_toNNReal _ (mul_nonneg hlam measureReal_nonneg)]
  ring

end PointCount

section Degree

variable {Ω E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- The $k$-connectivity degree of $b \in E$ relative to $B \subseteq E$ under $N_A$, defined as
`abPointCount N_A (voronoiCellLe B k b) ω`. -/
noncomputable def abDegree (N_A : Ω → Measure E) (B : Set E) (k : ℕ) (b : E) (ω : Ω) : ℕ :=
  abPointCount N_A (voronoiCellLe B k b) ω

lemma abDegree_def (N_A : Ω → Measure E) (B : Set E) (k : ℕ) (b : E) (ω : Ω) :
    abDegree N_A B k b ω = abPointCount N_A (voronoiCellLe B k b) ω := by rfl

@[simp]
lemma abDegree_zero (N_A : Ω → Measure E) (B : Set E) (b : E) (ω : Ω) :
    abDegree N_A B 0 b ω = 0 := by simp [abDegree_def]

/-- If $b \notin B$, then `abDegree N_A B k b ω = 0`. -/
lemma abDegree_of_notMem (N_A : Ω → Measure E) {B : Set E} {b : E} (hb : b ∉ B) (k : ℕ) (ω : Ω) :
    abDegree N_A B k b ω = 0 := by simp [abDegree_def, voronoiCellLe_of_notMem hb]

/-- Measurability of `abDegree N_A B k b` for measurable $N_A$ and countable $B$. -/
theorem measurable_abDegree [MeasurableSpace Ω] [OpensMeasurableSpace E]
    {N_A : Ω → Measure E} (hN : Measurable N_A) {B : Set E} (hB : B.Countable) (k : ℕ) (b : E) :
    Measurable (abDegree N_A B k b) :=
  measurable_abPointCount hN (measurableSet_voronoiCellLe_of_countable hB k b)

/-- Deterministic-site $AB$-graph degree law: `abDegree N_A B k b` has law
$\mathrm{Poisson}(\lambda_A X_{\le k}(b))$. -/
theorem hasLaw_abDegree [MeasurableSpace Ω] [OpensMeasurableSpace E] {P : Measure Ω}
    {N_A : Ω → Measure E} {μ : Measure E} {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 ≤ lam_A) {B : Set E} (hB : B.Countable) (k : ℕ) (b : E)
    (hfin : μ (voronoiCellLe B k b) ≠ ⊤) :
    HasLaw (abDegree N_A B k b)
      (poissonMeasure (Real.toNNReal (lam_A * voronoiAreaLe μ B k b))) P :=
  hasLaw_abPointCount hN hlam (measurableSet_voronoiCellLe_of_countable hB k b) hfin

/-- Deterministic-site $AB$-graph degree probability mass formula:
$\mathbb{P}(D_B = n) = \frac{(\lambda_A X_{\le k}(b))^n}{n!} e^{-\lambda_A X_{\le k}(b)}$. -/
theorem prob_abDegree_eq [MeasurableSpace Ω] [OpensMeasurableSpace E] {P : Measure Ω}
    {N_A : Ω → Measure E} {μ : Measure E} {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 ≤ lam_A) {B : Set E} (hB : B.Countable) (k : ℕ) (b : E)
    (hfin : μ (voronoiCellLe B k b) ≠ ⊤) (n : ℕ) :
    P.real {ω | abDegree N_A B k b ω = n} =
      (lam_A * voronoiAreaLe μ B k b) ^ n / n.factorial *
        Real.exp (-(lam_A * voronoiAreaLe μ B k b)) :=
  prob_abPointCount_eq hN hlam (measurableSet_voronoiCellLe_of_countable hB k b) hfin n

end Degree

section MixedDegreeLaw

/-- Singleton mass of a mixed-Poisson law obtained by scaling a $[0, \infty)$-supported area
measure $\mu_X$ by intensity $\lambda_A \ge 0$. -/
theorem mixedPoissonMeasure_map_mul_real_singleton {μ_X : Measure ℝ}
    (hsupp : ∀ᵐ x ∂μ_X, 0 ≤ x) {lam_A : ℝ} (hlam : 0 ≤ lam_A) (n : ℕ) :
    (TauCeti.Probability.mixedPoissonMeasure
        (μ_X.map fun x ↦ Real.toNNReal (lam_A * x))).real {n} =
      ∫ x, ((lam_A * x) ^ n / n.factorial * Real.exp (-(lam_A * x))) ∂μ_X := by
  rw [TauCeti.Probability.mixedPoissonMeasure_real_singleton,
    integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with x hx
  rw [Real.coe_toNNReal _ (mul_nonneg hlam hx)]; ring

/-- Density specialization of the mixed-Poisson degree mass formula on $(0, \infty)$. -/
theorem mixedPoissonMeasure_withDensity_real_singleton {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_zero : ∀ x ≤ 0, f x = 0) {lam_A : ℝ} (hlam : 0 ≤ lam_A)
    (n : ℕ) :
    (TauCeti.Probability.mixedPoissonMeasure
        ((volume.withDensity fun x ↦ ENNReal.ofReal (f x)).map
          fun x ↦ Real.toNNReal (lam_A * x))).real {n} =
      ∫ x in Set.Ioi (0 : ℝ),
        ((lam_A * x) ^ n / n.factorial * Real.exp (-(lam_A * x))) * f x := by
  have hdens_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f x)) := hf_meas.ennreal_ofReal
  have hsupp : ∀ᵐ x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)), 0 ≤ x := by
    rw [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 by ext; simp,
      withDensity_apply _ measurableSet_Iio]
    exact lintegral_eq_zero_of_ae_eq_zero (ae_restrict_of_forall_mem measurableSet_Iio
      fun x hx ↦ by simp [hf_zero x (Set.mem_Iio.1 hx).le])
  rw [mixedPoissonMeasure_map_mul_real_singleton hsupp hlam n,
    integral_withDensity_eq_integral_toReal_smul hdens_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [hf_zero x (not_lt.1 hx)]]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hf_nonneg x), smul_eq_mul, mul_comm]

/-- Product-space $AB$ random geometric graph degree law under independent random regions $V$. -/
theorem hasLaw_abPointCount_prod {Ω_A Ω_B E : Type*} [MeasurableSpace Ω_A] [MeasurableSpace Ω_B]
    [MeasurableSpace E] {P_A : Measure Ω_A} {P_B : Measure Ω_B} [IsProbabilityMeasure P_B]
    {N_A : Ω_A → Measure E} {μ : Measure E} {lam_A : ℝ}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P_A N_A (ENNReal.ofReal lam_A • μ))
    (hlam : 0 ≤ lam_A) {V : Ω_B → Set E} (hV : ∀ ω_B, MeasurableSet (V ω_B) ∧ μ (V ω_B) ≠ ⊤)
    (hX : AEMeasurable (fun ω_B ↦ μ.real (V ω_B)) P_B)
    {D : Ω_A × Ω_B → ℕ} (hD_meas : Measurable D)
    (hD_ae : D =ᵐ[P_A.prod P_B] fun p ↦ abPointCount N_A (V p.2) p.1) :
    HasLaw D
      (TauCeti.Probability.mixedPoissonMeasure
        ((P_B.map fun ω_B ↦ μ.real (V ω_B)).map fun x ↦ Real.toNNReal (lam_A * x)))
      (P_A.prod P_B) := by
  let _ : IsProbabilityMeasure P_A := hN.isProbabilityMeasure
  refine ⟨hD_meas.aemeasurable, Measure.ext_of_singleton fun n ↦ ?_⟩
  have hswap_ae : (fun q : Ω_B × Ω_A ↦ D q.swap) =ᵐ[P_B.prod P_A]
      fun q ↦ abPointCount N_A (V q.1) q.2 :=
    (Measure.measurePreserving_swap (μ := P_B) (ν := P_A)).quasiMeasurePreserving.ae_eq_comp hD_ae
  have hae_B : ∀ᵐ ω_B ∂P_B, ∀ᵐ ω_A ∂P_A, D (ω_A, ω_B) = abPointCount N_A (V ω_B) ω_A :=
    Measure.ae_ae_of_ae_prod hswap_ae
  rw [Measure.map_apply hD_meas (measurableSet_singleton n),
    Measure.prod_apply_symm (hD_meas (measurableSet_singleton n)),
    TauCeti.Probability.mixedPoissonMeasure_singleton,
    lintegral_map (by fun_prop) (by fun_prop),
    lintegral_map' (by fun_prop) hX]
  refine lintegral_congr_ae ?_
  filter_upwards [hae_B] with ω_B hω_B
  have hset_ae : ((fun ω_A : Ω_A ↦ (ω_A, ω_B)) ⁻¹' (D ⁻¹' {n})) =ᵐ[P_A]
      (abPointCount N_A (V ω_B) ⁻¹' {n}) := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hω_B] with ω_A h_eq
    simp [h_eq]
  rw [measure_congr hset_ae]
  have hlaw := hasLaw_abPointCount hN hlam (hV ω_B).1 (hV ω_B).2
  rw [← Measure.map_apply (measurable_abPointCount hN.measurable (hV ω_B).1)
    (measurableSet_singleton n), hlaw.map_eq, poissonMeasure_singleton]

/-- Joint Giry–Borel measurability of $(\mu, a, b) \mapsto \mu((a, b))$ on
`Measure ℝ × ℝ × ℝ`. -/
theorem measurable_measure_Ioo :
    Measurable (fun p : Measure ℝ × ℝ × ℝ ↦ p.1 (Set.Ioo p.2.1 p.2.2)) := by
  have heq : (fun p : Measure ℝ × ℝ × ℝ ↦ p.1 (Set.Ioo p.2.1 p.2.2)) =
      fun p ↦ ⨆ q : ℚ × ℚ,
        if p.2.1 < (q.1 : ℝ) ∧ (q.2 : ℝ) < p.2.2 then p.1 (Set.Ioo (q.1 : ℝ) (q.2 : ℝ))
        else 0 := by
    funext ⟨μ, a, b⟩
    let t : Set (ℚ × ℚ) := {q | a < (q.1 : ℝ) ∧ (q.2 : ℝ) < b}
    have hIoo : Set.Ioo a b = ⋃ q ∈ t, Set.Ioo (q.1 : ℝ) (q.2 : ℝ) := by
      ext x; simp only [Set.mem_Ioo, Set.mem_iUnion, t, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hax, hxb⟩ ↦ ?_, fun ⟨q, ⟨haq₁, hq₂b⟩, hq₁x, hxq₂⟩ ↦
        ⟨haq₁.trans hq₁x, hxq₂.trans hq₂b⟩⟩
      obtain ⟨q₁, haq₁, hq₁x⟩ := exists_rat_btwn hax
      obtain ⟨q₂, hxq₂, hq₂b⟩ := exists_rat_btwn hxb
      exact ⟨(q₁, q₂), ⟨haq₁, hq₂b⟩, hq₁x, hxq₂⟩
    have hdir : DirectedOn ((· ⊆ ·) on fun q : ℚ × ℚ ↦ Set.Ioo (q.1 : ℝ) (q.2 : ℝ)) t := by
      rintro ⟨q₁, q₂⟩ ⟨hq₁, hq₂⟩ ⟨r₁, r₂⟩ ⟨hr₁, hr₂⟩
      refine ⟨(min q₁ r₁, max q₂ r₂), ?_, ?_, ?_⟩
      · simp only [t, Set.mem_ofPred_eq, Rat.cast_min, Rat.cast_max, lt_min_iff, max_lt_iff]
        exact ⟨⟨hq₁, hr₁⟩, hq₂, hr₂⟩
      · exact Set.Ioo_subset_Ioo (by exact_mod_cast min_le_left q₁ r₁)
          (by exact_mod_cast le_max_left q₂ r₂)
      · exact Set.Ioo_subset_Ioo (by exact_mod_cast min_le_right q₁ r₁)
          (by exact_mod_cast le_max_right q₂ r₂)
    rw [hIoo, measure_biUnion_eq_iSup (Set.to_countable t) hdir]
    apply le_antisymm
    · refine iSup₂_le fun q hq ↦ le_iSup_of_le q ?_
      have hcond : a < (q.1 : ℝ) ∧ (q.2 : ℝ) < b := hq
      rw [ite_eq_left hcond]
    · refine iSup_le fun q ↦ ?_
      by_cases hcond : a < (q.1 : ℝ) ∧ (q.2 : ℝ) < b
      · rw [ite_eq_left hcond]
        exact le_iSup₂ (f := fun q (_ : q ∈ t) ↦ μ (Set.Ioo (q.1 : ℝ) (q.2 : ℝ))) q hcond
      · rw [ite_eq_right hcond]; exact bot_le
  rw [heq]
  refine Measurable.iSup fun _ ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
  · exact (Measure.measurable_coe measurableSet_Ioo).comp measurable_fst

/-- Joint measurability of $(\omega_A, \omega_B) \mapsto
\mathrm{abPointCount}(N_A, (L(\omega_B), R(\omega_B)), \omega_A)$ for measurable $N_A, L, R$. -/
theorem measurable_abPointCount_Ioo {Ω_A Ω_B : Type*} [MeasurableSpace Ω_A] [MeasurableSpace Ω_B]
    {N_A : Ω_A → Measure ℝ} {L R : Ω_B → ℝ} (hN : Measurable N_A)
    (hL : Measurable L) (hR : Measurable R) :
    Measurable (fun p : Ω_A × Ω_B ↦ abPointCount N_A (Set.Ioo (L p.2) (R p.2)) p.1) :=
  (measurable_measure_Ioo.comp ((hN.comp measurable_fst).prodMk
    ((hL.comp measurable_snd).prodMk (hR.comp measurable_snd)))).ennreal_toNNReal.nat_floor

end MixedDegreeLaw

section CoeffOfVariation

/-- The coefficient of variation $c_V(X) = \sqrt{\mathrm{Var}(X)} / \mathbb{E}[X]$. -/
noncomputable def coeffOfVariation {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (P : Measure Ω) : ℝ :=
  Real.sqrt (variance X P) / P[X]

lemma coeffOfVariation_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (P : Measure Ω) :
    coeffOfVariation X P = Real.sqrt (variance X P) / P[X] := by rfl

/-- If $X$ has law $\mu$ under $P$, its coefficient of variation equals `coeffOfVariation id μ`. -/
theorem coeffOfVariation_eq_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hX : HasLaw X μ P) :
    coeffOfVariation X P = coeffOfVariation id μ := by
  rw [coeffOfVariation_def, coeffOfVariation_def, hX.variance_eq, hX.integral_eq]; rfl

/-- Identically distributed real random variables have equal coefficients of variation. -/
theorem coeffOfVariation_eq_of_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} (h : IdentDistrib X Y P P') :
    coeffOfVariation X P = coeffOfVariation Y P' := by
  rw [coeffOfVariation_def, coeffOfVariation_def, h.variance_eq, h.integral_eq]

/-- For $r > 0$, the coefficient of variation of $\mathrm{Poisson}(r)$ equals $1 / \sqrt{r}$. -/
theorem coeffOfVariation_id_map_cast_poissonMeasure_eq_one_div_sqrt {r : ℝ≥0} (hr : 0 < r) :
    coeffOfVariation id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) = 1 / Real.sqrt (r : ℝ) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  rw [coeffOfVariation_def, TauCeti.Probability.variance_id_map_cast_poissonMeasure]
  have hmean : ((poissonMeasure r).map (Nat.cast : ℕ → ℝ))[id] = (r : ℝ) :=
    TauCeti.Probability.integral_id_map_cast_poissonMeasure r
  rw [hmean]
  have hsqrt : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.2 hrR).ne'
  nth_rw 2 [← Real.mul_self_sqrt hrR.le]
  field_simp [hsqrt]

/-- For $r > 0$, the coefficient of variation of $\mathrm{Poisson}(r)$ equals $r^{-1/2}$. -/
theorem coeffOfVariation_id_map_cast_poissonMeasure {r : ℝ≥0} (hr : 0 < r) :
    coeffOfVariation id ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) =
      ((r : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  rw [coeffOfVariation_id_map_cast_poissonMeasure_eq_one_div_sqrt hr, Real.sqrt_eq_rpow,
    one_div, Real.rpow_neg hrR.le]

/-- For $r > 0$ and $0 < p < 1$, the coefficient of variation of
$\mathrm{NegativeBinomial}(r, p)$ equals $\sqrt{\frac{1}{r(1 - p)/p} + \frac{1}{r}}$. -/
theorem coeffOfVariation_id_map_cast_negativeBinomialMeasure {r p : ℝ}
    (hr : 0 < r) (hp : 0 < p) (hp1 : p < 1) :
    coeffOfVariation id ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ)) =
      Real.sqrt (1 / (r * (1 - p) / p) + 1 / r) := by
  have h1mp : 0 < 1 - p := sub_pos.2 hp1
  have hmean_pos : 0 < r * (1 - p) / p := div_pos (mul_pos hr h1mp) hp
  rw [coeffOfVariation_def,
    TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure hr.le hp hp1.le]
  have hmean :
      ((TauCeti.Probability.negativeBinomialMeasure r p).map (Nat.cast : ℕ → ℝ))[id] =
        r * (1 - p) / p :=
    TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure hr.le hp hp1.le
  rw [hmean]
  calc
    Real.sqrt (r * (1 - p) / p ^ 2) / (r * (1 - p) / p) =
        Real.sqrt (r * (1 - p) / p ^ 2) / Real.sqrt ((r * (1 - p) / p) ^ 2) := by
          rw [Real.sqrt_sq hmean_pos.le]
    _ = Real.sqrt ((r * (1 - p) / p ^ 2) / (r * (1 - p) / p) ^ 2) :=
          (Real.sqrt_div (by positivity) _).symm
    _ = Real.sqrt (1 / (r * (1 - p) / p) + 1 / r) := by
          congr 1; field_simp [hr.ne', hp.ne', h1mp.ne']; ring

end CoeffOfVariation


/-! ### 4. Exact One-Dimensional Bi-Infinite Voronoi Cell and Area Characterizations -/


section RealOneDim

private lemma real_dist_eq_dist_iff_eq_midpoint {a b y : ℝ} (hab : a ≠ b) :
    dist y a = dist y b ↔ y = (a + b) / 2 := by
  rw [Real.dist_eq, Real.dist_eq, abs_eq_abs]
  exact ⟨fun h ↦ h.elim (fun h' ↦ False.elim (hab (by linarith))) (fun h' ↦ by linarith),
    fun hy ↦ Or.inr (by linarith)⟩

private lemma real_dist_lt_dist_of_lt {a b y : ℝ} (hab : a < b) :
    dist y a < dist y b ↔ y < (a + b) / 2 := by
  rw [Real.dist_eq, Real.dist_eq, ← sq_lt_sq]; constructor <;> intro h <;> nlinarith

private lemma real_dist_lt_dist_of_gt {a b y : ℝ} (hba : b < a) :
    dist y a < dist y b ↔ (b + a) / 2 < y := by
  rw [Real.dist_eq, Real.dist_eq, ← sq_lt_sq]; constructor <;> intro h <;> nlinarith

private lemma encard_closer_range_eq {B : ℤ → ℝ} (hmono : StrictMono B) (i : ℤ) (y : ℝ) :
    ENat.card {b' : ℝ // b' ∈ Set.range B ∧ dist y b' < dist y (B i)} =
      {j : ℤ | dist y (B j) < dist y (B i)}.encard := by
  rw [← Set.encard_ofPred]
  have himg : {b' : ℝ | b' ∈ Set.range B ∧ dist y b' < dist y (B i)} =
      B '' {j : ℤ | dist y (B j) < dist y (B i)} := by
    ext b'; constructor
    · rintro ⟨⟨j, rfl⟩, hlt⟩; exact ⟨j, hlt, rfl⟩
    · rintro ⟨j, hlt, rfl⟩; exact ⟨⟨j, rfl⟩, hlt⟩
  rw [himg, hmono.injective.encard_image]

private lemma card_le_encard_closer_of_lt_left {B : ℤ → ℝ} (hmono : StrictMono B)
    {i : ℤ} {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : y < (B (i - (m : ℤ)) + B i) / 2) :
    (m : ℕ∞) ≤ {j : ℤ | dist y (B j) < dist y (B i)}.encard := by
  have hsub : ((Finset.Icc (i - (m : ℤ)) (i - 1) : Finset ℤ) : Set ℤ) ⊆
      {j : ℤ | dist y (B j) < dist y (B i)} := fun j hj ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hj
    rw [Set.mem_ofPred_eq, real_dist_lt_dist_of_lt (hmono (by omega : j < i))]
    linarith [hmono.monotone hj.1]
  have hle := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc] at hle
  rwa [show ((i - 1 + 1 - (i - (m : ℤ))).toNat : ℕ∞) = (m : ℕ∞) by congr 1; omega] at hle

private lemma card_le_encard_closer_of_gt_right {B : ℤ → ℝ} (hmono : StrictMono B)
    {i : ℤ} {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : (B i + B (i + (m : ℤ))) / 2 < y) :
    (m : ℕ∞) ≤ {j : ℤ | dist y (B j) < dist y (B i)}.encard := by
  have hsub : ((Finset.Icc (i + 1) (i + (m : ℤ)) : Finset ℤ) : Set ℤ) ⊆
      {j : ℤ | dist y (B j) < dist y (B i)} := fun j hj ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hj
    rw [Set.mem_ofPred_eq, real_dist_lt_dist_of_gt (hmono (by omega : i < j))]
    linarith [hmono.monotone hj.2]
  have hle := Set.encard_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc] at hle
  rwa [show ((i + (m : ℤ) + 1 - (i + 1)).toNat : ℕ∞) = (m : ℕ∞) by congr 1; omega] at hle

private lemma encard_closer_le_pred_of_mem_Ioo {B : ℤ → ℝ} (hmono : StrictMono B)
    {i : ℤ} {k : ℕ} (hk : 1 ≤ k) {y : ℝ}
    (hy : y ∈ Set.Ioo ((B (i - (k : ℤ)) + B i) / 2) ((B i + B (i + (k : ℤ))) / 2)) :
    {j : ℤ | dist y (B j) < dist y (B i)}.encard ≤ ((k - 1 : ℕ) : ℕ∞) := by
  rcases le_or_gt y (B i) with hyle | hygt
  · have hsub : {j : ℤ | dist y (B j) < dist y (B i)} ⊆
        ((Finset.Icc (i - (k : ℤ) + 1) (i - 1) : Finset ℤ) : Set ℤ) := fun j hj ↦ by
      rw [Set.mem_ofPred_eq] at hj; rw [Finset.mem_coe, Finset.mem_Icc]
      rcases lt_trichotomy j i with hji | rfl | hij
      · rw [real_dist_lt_dist_of_lt (hmono hji)] at hj
        have hij' : i - (k : ℤ) < j := hmono.lt_iff_lt.1 (by linarith [hy.1])
        omega
      · exact False.elim (lt_irrefl _ hj)
      · rw [real_dist_lt_dist_of_gt (hmono hij)] at hj; linarith [hmono hij]
    have hle := Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc] at hle
    rwa [show ((i - 1 + 1 - (i - (k : ℤ) + 1)).toNat : ℕ∞) = ((k - 1 : ℕ) : ℕ∞) by
      congr 1; omega] at hle
  · have hsub : {j : ℤ | dist y (B j) < dist y (B i)} ⊆
        ((Finset.Icc (i + 1) (i + (k : ℤ) - 1) : Finset ℤ) : Set ℤ) := fun j hj ↦ by
      rw [Set.mem_ofPred_eq] at hj; rw [Finset.mem_coe, Finset.mem_Icc]
      rcases lt_trichotomy j i with hji | rfl | hij
      · rw [real_dist_lt_dist_of_lt (hmono hji)] at hj; linarith [hmono hji]
      · exact False.elim (lt_irrefl _ hj)
      · rw [real_dist_lt_dist_of_gt (hmono hij)] at hj
        have hij' : j < i + (k : ℤ) := hmono.lt_iff_lt.1 (by linarith [hy.2])
        omega
    have hle := Set.encard_le_encard hsub
    rw [Set.encard_coe_eq_coe_finsetCard, Int.card_Icc] at hle
    rwa [show ((i + (k : ℤ) - 1 + 1 - (i + 1)).toNat : ℕ∞) = ((k - 1 : ℕ) : ℕ∞) by
      congr 1; omega] at hle

/-- For strictly monotone $B : \mathbb{Z} \to \mathbb{R}$ and $k \ge 1$,
`voronoiCellLe (Set.range B) k (B i)` is contained in $((B_{i-k} + B_i)/2,\, (B_i + B_{i+k})/2)$. -/
theorem voronoiCellLe_range_subset_Ioo {B : ℤ → ℝ} (hmono : StrictMono B) {k : ℕ} (hk : 1 ≤ k)
    (i : ℤ) :
    voronoiCellLe (Set.range B) k (B i) ⊆
      Set.Ioo ((B (i - (k : ℤ)) + B i) / 2) ((B i + B (i + (k : ℤ))) / 2) := by
  intro y hy
  rw [mem_voronoiCellLe_iff, encard_closer_range_eq hmono] at hy
  rcases hy with ⟨_, hbis, hlt⟩
  constructor
  · by_contra! hle
    rcases hle.lt_or_eq with hylt | hyeq
    · exact not_le_of_gt hlt (card_le_encard_closer_of_lt_left hmono hk hylt)
    · have hne : B (i - (k : ℤ)) ≠ B i := hmono.injective.ne (by omega)
      exact hbis _ ⟨i - (k : ℤ), rfl⟩ hne ((real_dist_eq_dist_iff_eq_midpoint hne).2 hyeq)
  · by_contra! hge
    rcases hge.lt_or_eq with hygt | hyeq
    · exact not_le_of_gt hlt (card_le_encard_closer_of_gt_right hmono hk hygt)
    · have hne : B (i + (k : ℤ)) ≠ B i := hmono.injective.ne (by omega)
      exact hbis _ ⟨i + (k : ℤ), rfl⟩ hne
        ((real_dist_eq_dist_iff_eq_midpoint hne).2 (by linarith))

/-- For strictly monotone $B : \mathbb{Z} \to \mathbb{R}$ and $k \ge 1$, the points of
$((B_{i-k} + B_i)/2,\, (B_i + B_{i+k})/2)$ outside `voronoiCellLe (Set.range B) k (B i)` lie in
the finite midpoint set $\{(B_m + B_i)/2 : i - k \le m \le i + k\}$. -/
theorem Ioo_sdiff_voronoiCellLe_range_subset {B : ℤ → ℝ} (hmono : StrictMono B) {k : ℕ}
    (hk : 1 ≤ k) (i : ℤ) :
    Set.Ioo ((B (i - (k : ℤ)) + B i) / 2) ((B i + B (i + (k : ℤ))) / 2) \
        voronoiCellLe (Set.range B) k (B i) ⊆
      (fun m : ℤ ↦ (B m + B i) / 2) '' ↑(Finset.Icc (i - (k : ℤ)) (i + (k : ℤ))) := by
  rintro y ⟨hyIoo, hynot⟩
  rw [mem_voronoiCellLe_iff, encard_closer_range_eq hmono] at hynot
  have hcard : {j : ℤ | dist y (B j) < dist y (B i)}.encard < (k : ℕ∞) :=
    (encard_closer_le_pred_of_mem_Ioo hmono hk hyIoo).trans_lt (Nat.cast_lt.2 (by omega))
  have hnot_bis : ¬ ∀ b' ∈ Set.range B, b' ≠ B i → dist y b' ≠ dist y (B i) :=
    fun hbis ↦ hynot ⟨⟨i, rfl⟩, hbis, hcard⟩
  push Not at hnot_bis
  obtain ⟨_, ⟨m, rfl⟩, hne, hdist_eq⟩ := hnot_bis
  have hy_eq : y = (B m + B i) / 2 := (real_dist_eq_dist_iff_eq_midpoint hne).1 hdist_eq
  refine ⟨m, Finset.mem_coe.2 (Finset.mem_Icc.2 ?_), hy_eq.symm⟩
  exact ⟨(hmono.lt_iff_lt.1 (by linarith [hyIoo.1])).le,
    (hmono.lt_iff_lt.1 (by linarith [hyIoo.2])).le⟩

/-- Finiteness of $((B_{i-k} + B_i)/2,\, (B_i + B_{i+k})/2) \setminus
\mathrm{voronoiCellLe}(\mathrm{range}(B), k, B_i)$ for $k \ge 1$. -/
theorem finite_Ioo_sdiff_voronoiCellLe_range {B : ℤ → ℝ} (hmono : StrictMono B) {k : ℕ}
    (hk : 1 ≤ k) (i : ℤ) :
    (Set.Ioo ((B (i - (k : ℤ)) + B i) / 2) ((B i + B (i + (k : ℤ))) / 2) \
      voronoiCellLe (Set.range B) k (B i)).Finite :=
  ((Finset.finite_toSet _).image (fun m : ℤ ↦ (B m + B i) / 2)).subset
    (Ioo_sdiff_voronoiCellLe_range_subset hmono hk i)

/-- Under any atomless (`NullSingletonClass`) measure $\mu$ on $\mathbb{R}$,
`voronoiCellLe (Set.range B) k (B i)` ($k \ge 1$) coincides $\mu$-almost everywhere with
$((B_{i-k} + B_i)/2,\, (B_i + B_{i+k})/2)$. -/
theorem voronoiCellLe_range_ae_eq_Ioo {B : ℤ → ℝ} (hmono : StrictMono B) {k : ℕ} (hk : 1 ≤ k)
    (i : ℤ) (μ : Measure ℝ) [NullSingletonClass μ] :
    (voronoiCellLe (Set.range B) k (B i) : Set ℝ) =ᵐ[μ]
      Set.Ioo ((B (i - (k : ℤ)) + B i) / 2) ((B i + B (i + (k : ℤ))) / 2) := by
  rw [Filter.eventuallyEqSet_iff, eventually_iff_exists_mem]
  refine ⟨(Set.Ioo ((B (i - (k : ℤ)) + B i) / 2) ((B i + B (i + (k : ℤ))) / 2) \
      voronoiCellLe (Set.range B) k (B i))ᶜ, ?_, fun y hy ↦ ?_⟩
  · rw [mem_ae_iff, compl_compl]
    exact (finite_Ioo_sdiff_voronoiCellLe_range hmono hk i).measure_zero μ
  · rw [Set.mem_compl_iff, Set.mem_sdiff, not_and] at hy
    exact ⟨fun h ↦ voronoiCellLe_range_subset_Ioo hmono hk i h,
      fun h ↦ by_contra fun hnot ↦ hy h hnot⟩

/-- Exact first-order Voronoi cell on $\mathbb{R}$ for strictly monotone
$B : \mathbb{Z} \to \mathbb{R}$. -/
theorem voronoiCellOrder_range_one {B : ℤ → ℝ} (hmono : StrictMono B) (i : ℤ) :
    voronoiCellOrder (Set.range B) 1 (B i) =
      Set.Ioo ((B (i - 1) + B i) / 2) ((B i + B (i + 1)) / 2) := by
  rw [← voronoiCellLe_one]
  refine Set.Subset.antisymm (by simpa using voronoiCellLe_range_subset_Ioo hmono le_rfl i) ?_
  intro y hy; by_contra hnot
  obtain ⟨m, hm, hy_eq⟩ := Ioo_sdiff_voronoiCellLe_range_subset hmono (k := 1) le_rfl i ⟨hy, hnot⟩
  rw [Finset.mem_coe, Finset.mem_Icc] at hm
  rcases (show m = i - 1 ∨ m = i ∨ m = i + 1 by omega) with hm1 | hmi | hm2
  · subst hm1; linarith [hy.1]
  · subst hmi
    have hyBi : y = B m := by linarith
    refine hnot ?_
    rw [voronoiCellLe_one, mem_voronoiCellOrder_iff, encard_closer_range_eq hmono]
    refine ⟨le_rfl, ⟨m, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩ hne; rw [hyBi, dist_self]; exact dist_ne_zero.2 hne.symm
    · simp [hyBi, not_lt_of_ge dist_nonneg]
  · subst hm2; linarith [hy.2]

/-- Exact $k$-th order Voronoi cell on $\mathbb{R}$ ($k \ge 2$) for strictly monotone
$B : \mathbb{Z} \to \mathbb{R}$ as the union of two open intervals. -/
theorem voronoiCellOrder_range_of_two_le {B : ℤ → ℝ} (hmono : StrictMono B) {k : ℕ} (hk : 2 ≤ k)
    (i : ℤ) :
    voronoiCellOrder (Set.range B) k (B i) =
      Set.Ioo ((B (i - (k : ℤ)) + B i) / 2) ((B (i - (k : ℤ) + 1) + B i) / 2) ∪
        Set.Ioo ((B i + B (i + (k : ℤ) - 1)) / 2) ((B i + B (i + (k : ℤ))) / 2) := by
  have hk1 : 1 ≤ k := by omega
  have hkp1 : 1 ≤ k - 1 := by omega
  ext y; constructor
  · intro hy
    have hyIoo : y ∈ Set.Ioo ((B (i - (k : ℤ)) + B i) / 2) ((B i + B (i + (k : ℤ))) / 2) := by
      apply voronoiCellLe_range_subset_Ioo hmono hk1 i
      rw [voronoiCellLe_eq_biUnion_voronoiCellOrder]
      exact Set.mem_biUnion (Finset.mem_Icc.2 ⟨hk1, le_rfl⟩) hy
    rw [mem_voronoiCellOrder_iff, encard_closer_range_eq hmono] at hy
    rcases hy with ⟨_, _, hbis, hcard⟩
    have hnot_L : y ≠ (B (i - (k : ℤ) + 1) + B i) / 2 := fun heq ↦ by
      have hne : B (i - (k : ℤ) + 1) ≠ B i := hmono.injective.ne (by omega)
      exact hbis _ ⟨i - (k : ℤ) + 1, rfl⟩ hne ((real_dist_eq_dist_iff_eq_midpoint hne).2 heq)
    have hnot_R : y ≠ (B i + B (i + (k : ℤ) - 1)) / 2 := fun heq ↦ by
      have hne : B (i + (k : ℤ) - 1) ≠ B i := hmono.injective.ne (by omega)
      exact hbis _ ⟨i + (k : ℤ) - 1, rfl⟩ hne
        ((real_dist_eq_dist_iff_eq_midpoint hne).2 (by linarith))
    by_cases hyL : y < (B (i - (k : ℤ) + 1) + B i) / 2
    · exact Or.inl ⟨hyIoo.1, hyL⟩
    · by_cases hyR : (B i + B (i + (k : ℤ) - 1)) / 2 < y
      · exact Or.inr ⟨hyR, hyIoo.2⟩
      · exfalso
        have hy_in : y ∈ Set.Ioo ((B (i - ((k - 1 : ℕ) : ℤ)) + B i) / 2)
            ((B i + B (i + ((k - 1 : ℕ) : ℤ))) / 2) := by
          rw [show i - ((k - 1 : ℕ) : ℤ) = i - (k : ℤ) + 1 by omega,
            show i + ((k - 1 : ℕ) : ℤ) = i + (k : ℤ) - 1 by omega]
          exact ⟨lt_of_le_of_ne (not_lt.1 hyL) hnot_L.symm, lt_of_le_of_ne (not_lt.1 hyR) hnot_R⟩
        have hle := encard_closer_le_pred_of_mem_Ioo hmono hkp1 hy_in
        rw [hcard] at hle; norm_cast at hle; omega
  · rintro (hyL | hyR)
    · rw [mem_voronoiCellOrder_iff, encard_closer_range_eq hmono]
      have hyIoo : y ∈ Set.Ioo ((B (i - (k : ℤ)) + B i) / 2) ((B i + B (i + (k : ℤ))) / 2) :=
        ⟨hyL.1, hyL.2.trans_le (by
          linarith [hmono.monotone (by omega : i - (k : ℤ) + 1 ≤ i),
            hmono.monotone (by omega : i ≤ i + (k : ℤ))])⟩
      refine ⟨hk1, ⟨i, rfl⟩, ?_,
        le_antisymm (encard_closer_le_pred_of_mem_Ioo hmono hk1 hyIoo) ?_⟩
      · rintro _ ⟨j, rfl⟩ hne hd
        have hy_eq := (real_dist_eq_dist_iff_eq_midpoint hne).1 hd
        rcases le_or_gt j (i - (k : ℤ)) with hjle | hjgt
        · linarith [hyL.1, hmono.monotone hjle]
        · linarith [hyL.2, hmono.monotone (by omega : i - (k : ℤ) + 1 ≤ j)]
      · apply card_le_encard_closer_of_lt_left hmono hkp1
        rw [show i - ((k - 1 : ℕ) : ℤ) = i - (k : ℤ) + 1 by omega]; exact hyL.2
    · rw [mem_voronoiCellOrder_iff, encard_closer_range_eq hmono]
      have hyIoo : y ∈ Set.Ioo ((B (i - (k : ℤ)) + B i) / 2) ((B i + B (i + (k : ℤ))) / 2) :=
        ⟨lt_of_le_of_lt (by
          linarith [hmono.monotone (by omega : i - (k : ℤ) ≤ i),
            hmono.monotone (by omega : i ≤ i + (k : ℤ) - 1)]) hyR.1, hyR.2⟩
      refine ⟨hk1, ⟨i, rfl⟩, ?_,
        le_antisymm (encard_closer_le_pred_of_mem_Ioo hmono hk1 hyIoo) ?_⟩
      · rintro _ ⟨j, rfl⟩ hne hd
        have hy_eq := (real_dist_eq_dist_iff_eq_midpoint hne).1 hd
        rcases le_or_gt j (i + (k : ℤ) - 1) with hjle | hjgt
        · linarith [hyR.1, hmono.monotone hjle]
        · linarith [hyR.2, hmono.monotone (by omega : i + (k : ℤ) ≤ j)]
      · apply card_le_encard_closer_of_gt_right hmono hkp1
        rw [show i + ((k - 1 : ℕ) : ℤ) = i + (k : ℤ) - 1 by omega]; exact hyR.1

/-- Bi-infinite one-dimensional Voronoi partition off midpoints when $B(\pm\infty) = \pm\infty$. -/
theorem existsUnique_mem_voronoiCellOrder_range {B : ℤ → ℝ} (hmono : StrictMono B)
    (hbot : Tendsto B atBot atBot) (htop : Tendsto B atTop atTop) {k : ℕ} (hk : 1 ≤ k) {y : ℝ}
    (hdist : ∀ i j : ℤ, i ≠ j → y ≠ (B i + B j) / 2) :
    ∃! i : ℤ, y ∈ voronoiCellOrder (Set.range B) k (B i) := by
  let M : ℝ := max (dist y (B 0)) (dist y (B (k : ℤ)))
  obtain ⟨a₀, ha₀⟩ := Filter.tendsto_atBot_atBot.1 hbot (y - M - 1)
  obtain ⟨c₀, hc₀⟩ := Filter.tendsto_atTop_atTop.1 htop (y + M + 1)
  let I : Finset ℤ := Finset.Icc (min a₀ 0) (max c₀ (k : ℤ))
  let W : Set ℝ := B '' (I : Set ℤ)
  have hWfin : W.Finite := (Finset.finite_toSet I).image B
  have hWcard : k ≤ W.ncard := by
    rw [Set.ncard_image_of_injective _ hmono.injective, Set.ncard_coe_finset, Int.card_Icc]
    have h0 : min a₀ 0 ≤ 0 ∧ (k : ℤ) ≤ max c₀ (k : ℤ) := ⟨min_le_right _ _, le_max_right _ _⟩
    omega
  have hdistW : ∀ b₁ ∈ W, ∀ b₂ ∈ W, b₁ ≠ b₂ → dist y b₁ ≠ dist y b₂ := by
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hne h_eq
    exact hdist i j (fun h ↦ hne (congrArg B h))
      ((real_dist_eq_dist_iff_eq_midpoint hne).1 h_eq)
  obtain ⟨_, ⟨⟨i, _, rfl⟩, hyW⟩, _⟩ :=
    existsUnique_mem_voronoiCellOrder_of_finite hWfin hk hWcard hdistW
  have hdist_le_M : dist y (B i) ≤ M := by
    by_contra! hgt
    rw [mem_voronoiCellOrder_iff, ← Set.encard_ofPred] at hyW
    have hsub : B '' ((Finset.Icc 0 ((k : ℤ) - 1) : Finset ℤ) : Set ℤ) ⊆
        {b' : ℝ | b' ∈ W ∧ dist y b' < dist y (B i)} := by
      rintro _ ⟨j, hj, rfl⟩
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      refine ⟨⟨j, Finset.mem_Icc.2 ⟨(min_le_right a₀ 0).trans hj.1,
          hj.2.trans ((by omega : (k : ℤ) - 1 ≤ (k : ℤ)).trans (le_max_right c₀ (k : ℤ)))⟩, rfl⟩,
        ?_⟩
      have hleM : dist y (B j) ≤ M := by
        have hB0 : B 0 ≤ B j := hmono.monotone hj.1
        have hBk : B j ≤ B (k : ℤ) := hmono.monotone (by omega)
        simp only [M, Real.dist_eq, le_max_iff]
        rcases le_total y (B j) with hyj | hjy
        · right; rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · left; rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      exact hleM.trans_lt hgt
    have hle := Set.encard_le_encard hsub
    rw [hmono.injective.encard_image, Set.encard_coe_eq_coe_finsetCard, Int.card_Icc,
      hyW.2.2.2, show (((k : ℤ) - 1 + 1 - 0).toNat : ℕ∞) = (k : ℕ∞) by congr 1; omega] at hle
    norm_cast at hle; omega
  have hy_range : y ∈ voronoiCellOrder (Set.range B) k (B i) := by
    rw [mem_voronoiCellOrder_iff, ← Set.encard_ofPred] at hyW ⊢
    refine ⟨hk, ⟨i, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨j, rfl⟩ hne h_eq
      exact hdist j i (fun h ↦ hne (congrArg B h))
        ((real_dist_eq_dist_iff_eq_midpoint hne).1 h_eq)
    · have heq_set : {b' : ℝ | b' ∈ Set.range B ∧ dist y b' < dist y (B i)} =
          {b' : ℝ | b' ∈ W ∧ dist y b' < dist y (B i)} := by
        ext b'; simp only [Set.mem_ofPred_eq]; constructor
        · rintro ⟨⟨j, rfl⟩, hlt⟩
          refine ⟨⟨j, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨?_, ?_⟩), rfl⟩, hlt⟩
          · by_contra! hlt_a
            have hBa := ha₀ j (hlt_a.le.trans (min_le_left a₀ 0))
            have hM0 : 0 ≤ M := le_trans dist_nonneg (le_max_left _ _)
            have hgt : M < dist y (B j) := by
              rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
            exact not_lt_of_ge (hdist_le_M.trans hgt.le) hlt
          · by_contra! hgt_c
            have hBc := hc₀ j ((le_max_left c₀ (k : ℤ)).trans hgt_c.le)
            have hM0 : 0 ≤ M := le_trans dist_nonneg (le_max_left _ _)
            have hgt : M < dist y (B j) := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
            exact not_lt_of_ge (hdist_le_M.trans hgt.le) hlt
        · rintro ⟨⟨j, _, rfl⟩, hlt⟩; exact ⟨⟨j, rfl⟩, hlt⟩
      rw [heq_set]; exact hyW.2.2.2
  refine ⟨i, hy_range, fun j hyj ↦ by_contra fun hne ↦ ?_⟩
  exact Set.disjoint_left.1
    (disjoint_voronoiCellOrder_of_ne_site (Set.range B) k (hmono.injective.ne hne)) hyj hy_range

/-- Sanity check on $\mathbb{Z} \subset \mathbb{R}$: the first-order Voronoi cell of $0$ is
$(-1/2,\, 1/2)$. -/
theorem voronoiCellOrder_range_intCast_one_zero :
    voronoiCellOrder (Set.range (Int.cast : ℤ → ℝ)) 1 0 = Set.Ioo (-1 / 2) (1 / 2) := by
  simpa using voronoiCellOrder_range_one Int.cast_strictMono 0

/-- Sanity check on $\mathbb{Z} \subset \mathbb{R}$: the second-order Voronoi cell of $0$ is
$(-1,\, -1/2) \cup (1/2,\, 1)$. -/
theorem voronoiCellOrder_range_intCast_two_zero :
    voronoiCellOrder (Set.range (Int.cast : ℤ → ℝ)) 2 0 =
      Set.Ioo (-1) (-1 / 2) ∪ Set.Ioo (1 / 2) 1 := by
  have h := voronoiCellOrder_range_of_two_le Int.cast_strictMono (le_rfl : 2 ≤ 2) 0
  convert h using 2 <;> norm_num

end RealOneDim



section RealOneDimAreas

/-- Exact Lebesgue length of `voronoiCellLe (Set.range B) k (B i)` ($k \ge 1$) for strictly
monotone $B : \mathbb{Z} \to \mathbb{R}$: $X_{\le k}(B_i) = (B_{i+k} - B_{i-k}) / 2$. -/
theorem voronoiAreaLe_volume_range {B : ℤ → ℝ} (hmono : StrictMono B) {k : ℕ} (hk : 1 ≤ k)
    (i : ℤ) :
    voronoiAreaLe volume (Set.range B) k (B i) =
      (B (i + (k : ℤ)) - B (i - (k : ℤ))) / 2 := by
  rw [voronoiAreaLe_def,
    measureReal_congr (voronoiCellLe_range_ae_eq_Ioo hmono hk i volume),
    Real.volume_real_Ioo_of_le
      (by linarith [hmono.monotone (by omega : i - (k : ℤ) ≤ i + (k : ℤ))])]
  ring

/-- Exact Lebesgue length of `voronoiAreaOrder volume (Set.range B) k (B i)` ($k \ge 1$) for
strictly monotone $B : \mathbb{Z} \to \mathbb{R}$. -/
theorem voronoiAreaOrder_volume_range {B : ℤ → ℝ} (hmono : StrictMono B) {k : ℕ} (hk : 1 ≤ k)
    (i : ℤ) :
    voronoiAreaOrder volume (Set.range B) k (B i) =
      ((B (i - (k : ℤ) + 1) - B (i - (k : ℤ))) +
        (B (i + (k : ℤ)) - B (i + (k : ℤ) - 1))) / 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [← voronoiAreaLe_one_eq_voronoiAreaOrder_one, voronoiAreaLe_volume_range hmono le_rfl]
    simp only [Nat.cast_one, sub_add_cancel, add_sub_cancel_right]; ring
  · rw [voronoiAreaOrder_def, voronoiCellOrder_range_of_two_le hmono hk2 i]
    have hle_mid : (B (i - (k : ℤ) + 1) + B i) / 2 ≤ (B i + B (i + (k : ℤ) - 1)) / 2 := by
      linarith [hmono.monotone (by omega : i - (k : ℤ) + 1 ≤ i),
        hmono.monotone (by omega : i ≤ i + (k : ℤ) - 1)]
    have hdisj : Disjoint
        (Set.Ioo ((B (i - (k : ℤ)) + B i) / 2) ((B (i - (k : ℤ) + 1) + B i) / 2))
        (Set.Ioo ((B i + B (i + (k : ℤ) - 1)) / 2) ((B i + B (i + (k : ℤ))) / 2)) :=
      Set.disjoint_left.2 fun _ hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1]
    rw [measureReal_union hdisj measurableSet_Ioo (by simp [Real.volume_Ioo])
        (by simp [Real.volume_Ioo]),
      Real.volume_real_Ioo_of_le
        (by linarith [hmono.monotone (by omega : i - (k : ℤ) ≤ i - (k : ℤ) + 1)]),
      Real.volume_real_Ioo_of_le
        (by linarith [hmono.monotone (by omega : i + (k : ℤ) - 1 ≤ i + (k : ℤ))])]
    ring

/-- Every $k$-th order Voronoi cell ($k \ge 1$) of $\mathbb{Z} \subset \mathbb{R}$ has length
$1$. -/
theorem voronoiAreaOrder_volume_range_intCast {k : ℕ} (hk : 1 ≤ k) (i : ℤ) :
    voronoiAreaOrder volume (Set.range (Int.cast : ℤ → ℝ)) k (i : ℝ) = 1 := by
  have h := voronoiAreaOrder_volume_range Int.cast_strictMono hk i
  push_cast at h ⊢; linarith

/-- Every cumulative $\le k$-th order Voronoi cell of $\mathbb{Z} \subset \mathbb{R}$ has length
$k$. -/
theorem voronoiAreaLe_volume_range_intCast (k : ℕ) (i : ℤ) :
    voronoiAreaLe volume (Set.range (Int.cast : ℤ → ℝ)) k (i : ℝ) = (k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := voronoiAreaLe_volume_range Int.cast_strictMono hk i
    push_cast at h ⊢; linarith

end RealOneDimAreas


end Papers.arxiv_2104_03711

end

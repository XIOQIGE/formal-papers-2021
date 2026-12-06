module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Floris van Doorn, "Formalized Haar
   Measure", arXiv:2102.07636 (v1), https://arxiv.org/abs/2102.07636. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Content
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Existence of the Haar Measure

This module formalizes Section 5 ("Existence of The Haar Measure") of Floris van Doorn,
*Formalized Haar Measure* (`arXiv:2102.07636v1`), under standard Lean axioms.

Starting from left invariance of set functions and regularity of Borel measures on locally
compact topological groups, we formalize the covering index `(K : V)`, the weighted pre-Haar
approximation `prehaar K₀ U`, the Tychonoff product space `haarProduct K₀` and neighborhood
closures `clPrehaar K₀ V`, the compact-set limit `chaar K₀`, the extension from a content on
compact sets to an inner content on open sets, an outer measure, and the normalized left Haar
measure `haarMeasure K₀`. We also formalize positivity of nonzero left-invariant regular
measures on nonempty open sets and nonzero nonnegative continuous functions, together with the
inverted measure `invMeasure μ` and the construction of a right Haar measure.

## Main declarations

- `Papers.arxiv_2102_07636.isLeftInvariant`: left invariance of a set function
  `μ : Set G → ℝ≥0∞` under left multiplication preimages on measurable sets.
- `Papers.arxiv_2102_07636.isLeftInvariant_def`: definitional unfolding of `isLeftInvariant`.
- `Papers.arxiv_2102_07636.isLeftInvariant_iff_isMulLeftInvariant`: equivalence between
  `isLeftInvariant` and `MeasureTheory.Measure.IsMulLeftInvariant`.
- `Papers.arxiv_2102_07636.preimage_mul_left_eq_image_inv_mul`: equality between the preimage
  `(fun h ↦ g * h) ⁻¹' A` and the image `(fun h ↦ g⁻¹ * h) '' A`.
- `Papers.arxiv_2102_07636.measurableSet_preimage_mul_left`: measurability of left-translation
  preimages of measurable sets.
- `Papers.arxiv_2102_07636.regular_lt_top_of_isCompact`: a regular measure is finite on compact
  sets.
- `Papers.arxiv_2102_07636.regular_outer_le`: outer regularity inequality for a regular measure.
- `Papers.arxiv_2102_07636.regular_outer_eq`: outer regularity equality for a regular measure.
- `Papers.arxiv_2102_07636.regular_inner_le`: inner regularity inequality on open sets for a
  regular measure.
- `Papers.arxiv_2102_07636.regular_inner_eq`: inner regularity equality on open sets for a
  regular measure.
- `Papers.arxiv_2102_07636.exists_finite_mul_left_cover`: every compact set can be covered by
  finitely many left translates of a set with nonempty interior.
- `Papers.arxiv_2102_07636.index`: the Haar covering index `(K : V)`, defined as the smallest
  number of left translates of `V` needed to cover `K`.
- `Papers.arxiv_2102_07636.index_def`: definitional unfolding of `index`.
- `Papers.arxiv_2102_07636.index_eq_haar_index`: agreement of `index` with
  `MeasureTheory.Measure.haar.index`.
- `Papers.arxiv_2102_07636.index_empty`: `(∅ : V) = 0`.
- `Papers.arxiv_2102_07636.prehaar`: the weighted pre-Haar ratio `(K : U) / (K₀ : U)`.
- `Papers.arxiv_2102_07636.prehaar_def`: definitional unfolding of `prehaar`.
- `Papers.arxiv_2102_07636.prehaar_eq_haar_prehaar`: agreement of `prehaar` with
  `MeasureTheory.Measure.haar.prehaar`.
- `Papers.arxiv_2102_07636.translateCompact`: left translation of a bundled compact set
  `K : Compacts G` by `x : G`.
- `Papers.arxiv_2102_07636.coe_translateCompact`: carrier of `translateCompact x K`.
- `Papers.arxiv_2102_07636.index_le_mul`: submultiplicativity `(K : U) ≤ (K : K₀) * (K₀ : U)`.
- `Papers.arxiv_2102_07636.prehaar_nonneg`: nonnegativity `0 ≤ prehaar K₀ U K`.
- `Papers.arxiv_2102_07636.prehaar_le_index`: upper bound `prehaar K₀ U K ≤ (K : K₀)`.
- `Papers.arxiv_2102_07636.prehaar_mem_Icc`: interval bound
  `prehaar K₀ U K ∈ Set.Icc 0 (index K K₀)`.
- `Papers.arxiv_2102_07636.prehaar_self`: normalization `prehaar K₀ U K₀ = 1`.
- `Papers.arxiv_2102_07636.prehaar_translate`: left-translation invariance of `prehaar`.
- `Papers.arxiv_2102_07636.prehaar_mono`: monotonicity of `prehaar`.
- `Papers.arxiv_2102_07636.prehaar_sup_le`: subadditivity of `prehaar`.
- `Papers.arxiv_2102_07636.prehaar_sup_eq`: separated additivity of `prehaar` when
  `K * U⁻¹` and `K' * U⁻¹` are disjoint.
- `Papers.arxiv_2102_07636.haarProduct`: the Tychonoff product space
  `∏_{K : Compacts G} [0, (K : K₀)]`.
- `Papers.arxiv_2102_07636.haarProduct_def`: definitional unfolding of `haarProduct`.
- `Papers.arxiv_2102_07636.haarProduct_eq_haar_haarProduct`: agreement of `haarProduct` with
  `MeasureTheory.Measure.haar.haarProduct`.
- `Papers.arxiv_2102_07636.isCompact_haarProduct`: compactness of `haarProduct K₀` by
  Tychonoff's theorem.
- `Papers.arxiv_2102_07636.prehaar_mem_haarProduct`: membership
  `prehaar K₀ U ∈ haarProduct K₀`.
- `Papers.arxiv_2102_07636.clPrehaar`: closure of the image of open neighborhoods of `1`
  contained in `V` under `prehaar K₀`.
- `Papers.arxiv_2102_07636.clPrehaar_def`: definitional unfolding of `clPrehaar`.
- `Papers.arxiv_2102_07636.clPrehaar_eq_haar_clPrehaar`: agreement of `clPrehaar` with
  `MeasureTheory.Measure.haar.clPrehaar`.
- `Papers.arxiv_2102_07636.nonempty_Inter_cl_prehaar`: nonemptiness of the intersection of
  `haarProduct K₀` with `⋂ V, clPrehaar K₀ V`.
- `Papers.arxiv_2102_07636.chaar`: the limit function on compact sets chosen from
  `haarProduct K₀ ∩ ⋂ V, clPrehaar K₀ V`.
- `Papers.arxiv_2102_07636.chaar_eq_haar_chaar`: agreement of `chaar` with
  `MeasureTheory.Measure.haar.chaar`.
- `Papers.arxiv_2102_07636.chaar_mem_haarProduct`: membership `chaar K₀ ∈ haarProduct K₀`.
- `Papers.arxiv_2102_07636.chaar_mem_clPrehaar`: membership `chaar K₀ ∈ clPrehaar K₀ V`.
- `Papers.arxiv_2102_07636.chaar_nonneg`: nonnegativity `0 ≤ chaar K₀ K`.
- `Papers.arxiv_2102_07636.chaar_empty`: `chaar K₀ ⊥ = 0`.
- `Papers.arxiv_2102_07636.chaar_self`: normalization `chaar K₀ K₀ = 1`.
- `Papers.arxiv_2102_07636.chaar_translate`: left-translation invariance of `chaar`.
- `Papers.arxiv_2102_07636.chaar_mono`: monotonicity of `chaar`.
- `Papers.arxiv_2102_07636.chaar_sup_le`: subadditivity of `chaar`.
- `Papers.arxiv_2102_07636.chaar_sup_eq_of_isClosed`: disjoint additivity of `chaar` when the
  second compact set is closed.
- `Papers.arxiv_2102_07636.chaar_sup_eq`: disjoint additivity of `chaar` in a Hausdorff
  topological group.
- `Papers.arxiv_2102_07636.innerContent`: the inner content associated to a content `h` on
  open sets `U : Opens G`.
- `Papers.arxiv_2102_07636.innerContent_eq`: agreement of `innerContent` with
  `MeasureTheory.Content.innerContent`.
- `Papers.arxiv_2102_07636.innerContent_mono`: monotonicity of `innerContent`.
- `Papers.arxiv_2102_07636.innerContent_iSup_nat`: countable subadditivity of `innerContent`.
- `Papers.arxiv_2102_07636.innerContent_of_isCompact_isOpen`: agreement of `innerContent h`
  with `h` on compact open sets.
- `Papers.arxiv_2102_07636.content_outerMeasure_eq_iInf`: infimum formula for the outer measure
  associated to a content.
- `Papers.arxiv_2102_07636.content_outerMeasure_opens`: agreement of the outer measure of a
  content with its inner content on open sets.
- `Papers.arxiv_2102_07636.content_outerMeasure_interior_le`: upper bound
  `h.outerMeasure (interior K) ≤ h K` on compact sets.
- `Papers.arxiv_2102_07636.le_content_outerMeasure_compacts`: lower bound
  `h K ≤ h.outerMeasure K` on compact sets.
- `Papers.arxiv_2102_07636.content_outerMeasure_sandwich`: Halmos sandwich bounds
  `h.outerMeasure (interior K) ≤ h K ≤ h.outerMeasure K` on compact sets.
- `Papers.arxiv_2102_07636.haarOuterMeasure`: the Haar outer measure induced by `chaar K₀`.
- `Papers.arxiv_2102_07636.haar_borel_le_caratheodory`: every Borel set is Carathéodory
  measurable with respect to `haarOuterMeasure K₀`.
- `Papers.arxiv_2102_07636.haarMeasure`: the normalized left Haar measure on `G` assigning
  measure `1` to `K₀`.
- `Papers.arxiv_2102_07636.haarMeasure_eq_mathlib_haarMeasure`: agreement of `haarMeasure` with
  `MeasureTheory.Measure.haarMeasure`.
- `Papers.arxiv_2102_07636.haarMeasure_eq_smul_toMeasure`: explicit rescaled Carathéodory
  measure formula for `haarMeasure K₀` in a Hausdorff topological group.
- `Papers.arxiv_2102_07636.haarMeasure_isMulLeftInvariant`: `haarMeasure K₀` is left-invariant
  (`IsMulLeftInvariant`).
- `Papers.arxiv_2102_07636.haarMeasure_isLeftInvariant`: `haarMeasure K₀` satisfies
  `isLeftInvariant`.
- `Papers.arxiv_2102_07636.haarMeasure_regular`: `haarMeasure K₀` is regular.
- `Papers.arxiv_2102_07636.haarMeasure_self`: `haarMeasure K₀ K₀ = 1`.
- `Papers.arxiv_2102_07636.haarMeasure_isLeftInvariant_regular_and_normalized`: combined
  existence theorem asserting that `haarMeasure K₀` is left-invariant, regular, and normalized.
- `Papers.arxiv_2102_07636.regular_leftInvariant_measure_pos_of_isOpen`: any nonzero
  left-invariant regular measure assigns positive measure to every nonempty open set.
- `Papers.arxiv_2102_07636.regular_leftInvariant_lintegral_pos_of_continuous`: any nonzero
  left-invariant regular measure assigns positive lower Lebesgue integral to every nonnegative
  continuous function not identically zero.
- `Papers.arxiv_2102_07636.invMeasure`: the inverted measure `μ̌(A) = μ(A⁻¹)`.
- `Papers.arxiv_2102_07636.invMeasure_eq_inv`: agreement of `invMeasure` with
  `MeasureTheory.Measure.inv`.
- `Papers.arxiv_2102_07636.invMeasure_apply`: evaluation `invMeasure μ A = μ A⁻¹`.
- `Papers.arxiv_2102_07636.invMeasure_involutive`: involutivity of `invMeasure`.
- `Papers.arxiv_2102_07636.invMeasure_invMeasure`: `invMeasure (invMeasure μ) = μ`.
- `Papers.arxiv_2102_07636.isMulRightInvariant_invMeasure_iff`: `invMeasure μ` is
  right-invariant if and only if `μ` is left-invariant.
- `Papers.arxiv_2102_07636.regular_invMeasure_iff`: `invMeasure μ` is regular if and only if
  `μ` is regular.
- `Papers.arxiv_2102_07636.invMeasure_haarMeasure_isRightHaar`: `invMeasure (haarMeasure K₀)`
  is a right Haar measure (nonzero, regular, and right-invariant).

## Source correspondence

- Section 5 (`haar.tex:760-825`):
  - Left invariance snippet and preimage/image translation identity (`haar.tex:780-791`) ↔
    `isLeftInvariant`, `isLeftInvariant_def`, `isLeftInvariant_iff_isMulLeftInvariant`,
    `preimage_mul_left_eq_image_inv_mul`, `measurableSet_preimage_mul_left`.
  - Regular measure structure and equality characterizations (`haar.tex:792-808`) ↔
    `regular_lt_top_of_isCompact`, `regular_outer_le`, `regular_outer_eq`, `regular_inner_le`,
    `regular_inner_eq`.
  - Finite covering by left translates and covering index `(K : V)` (`haar.tex:809-825`) ↔
    `exists_finite_mul_left_cover`, `index`, `index_def`, `index_eq_haar_index`, `index_empty`.
- Section 5, Weighted pre-Haar function and Lemma 4 (`haar.tex:826-844`):
  - Definition of `prehaar` (`haar.tex:829-831`) ↔ `prehaar`, `prehaar_def`,
    `prehaar_eq_haar_prehaar`, `translateCompact`, `coe_translateCompact`.
  - Lemma 4, Item 1 (`haar.tex:836`) ↔ `index_le_mul`.
  - Lemma 4, Item 2 (`haar.tex:837`) ↔ `prehaar_nonneg`, `prehaar_le_index`, `prehaar_mem_Icc`.
  - Lemma 4, Item 3 (`haar.tex:838`) ↔ `prehaar_self`.
  - Lemma 4, Item 4 (`haar.tex:839`) ↔ `prehaar_translate`.
  - Lemma 4, Item 5 (`haar.tex:840`) ↔ `prehaar_mono`.
  - Lemma 4, Item 6 (`haar.tex:841-842`) ↔ `prehaar_sup_le`, `prehaar_sup_eq`.
- Section 5, Product space, Tychonoff compactness, and Lemma 5 (`haar.tex:846-905`):
  - Product space `haar_product` and Tychonoff compactness (`haar.tex:852-862`) ↔ `haarProduct`,
    `haarProduct_def`, `haarProduct_eq_haar_haarProduct`, `isCompact_haarProduct`,
    `prehaar_mem_haarProduct`.
  - Neighborhood closures `cl_prehaar`, nonemptiness of intersection, and `chaar`
    (`haar.tex:864-889`) ↔ `clPrehaar`, `clPrehaar_def`, `clPrehaar_eq_haar_clPrehaar`,
    `nonempty_Inter_cl_prehaar`, `chaar`, `chaar_eq_haar_chaar`, `chaar_mem_haarProduct`,
    `chaar_mem_clPrehaar`.
  - Lemma 5, Item 1 (`haar.tex:895`) ↔ `chaar_nonneg`, `chaar_empty`, `chaar_self`.
  - Lemma 5, Item 2 (`haar.tex:896`) ↔ `chaar_translate`.
  - Lemma 5, Item 3 (`haar.tex:897`) ↔ `chaar_mono`.
  - Lemma 5, Item 4 (`haar.tex:898-899`) ↔ `chaar_sup_le`, `chaar_sup_eq_of_isClosed`,
    `chaar_sup_eq`.
- Section 5, Content, inner content, outer measure, and Theorem 6 (`haar.tex:906-950`):
  - Inner content and its properties (`haar.tex:911-919`) ↔ `innerContent`, `innerContent_eq`,
    `innerContent_mono`, `innerContent_iSup_nat`, `innerContent_of_isCompact_isOpen`.
  - Outer measure from a content and Halmos compact bounds (`haar.tex:920-933`) ↔
    `content_outerMeasure_eq_iInf`, `content_outerMeasure_opens`,
    `content_outerMeasure_interior_le`, `le_content_outerMeasure_compacts`,
    `content_outerMeasure_sandwich`.
  - Haar outer measure, Carathéodory measurability of Borel sets, and normalized left Haar
    measure (`haar.tex:934-944`) ↔ `haarOuterMeasure`, `haar_borel_le_caratheodory`, `haarMeasure`,
    `haarMeasure_eq_mathlib_haarMeasure`, `haarMeasure_eq_smul_toMeasure`.
  - Theorem 6 (`haar.tex:946-949`) ↔ `haarMeasure_isMulLeftInvariant`,
    `haarMeasure_isLeftInvariant`, `haarMeasure_regular`, `haarMeasure_self`,
    `haarMeasure_isLeftInvariant_regular_and_normalized`.
- Section 5, Theorem 7 (`haar.tex:955-962`):
  - Theorem 7, Item 1 (`haar.tex:958`) ↔ `regular_leftInvariant_measure_pos_of_isOpen`.
  - Theorem 7, Item 2 (`haar.tex:959-960`) ↔ `regular_leftInvariant_lintegral_pos_of_continuous`.
- Section 5, Inverted measure and Theorem 8 (`haar.tex:964-979`):
  - Definition of `μ̌` (`haar.tex:967`) ↔ `invMeasure`, `invMeasure_eq_inv`, `invMeasure_apply`.
  - Theorem 8, Item 1 (`haar.tex:971`) ↔ `invMeasure_involutive`, `invMeasure_invMeasure`.
  - Theorem 8, Item 2 (`haar.tex:972`) ↔ `isMulRightInvariant_invMeasure_iff`.
  - Theorem 8, Item 3 (`haar.tex:973`) ↔ `regular_invMeasure_iff`.
  - Right Haar measure corollary (`haar.tex:977-978`) ↔ `invMeasure_haarMeasure_isRightHaar`.

## Formalization Notes

- `arXiv:2102.07636v1` describes the Haar measure existence construction that was incorporated into
  `mathlib` (`haar.tex:167, 760-979`). Accordingly, `index`, `prehaar`, `haarProduct`,
  `clPrehaar`, `chaar`, `innerContent`, `haarOuterMeasure`, `haarMeasure`, `invMeasure`, Lemma 4,
  Lemma 5, Theorem 6, Theorem 7, and Theorem 8 in this module alias and recall the corresponding
  kernel-checked Mathlib4 declarations rather than re-proving them from scratch.
-/

public section

namespace Papers.arxiv_2102_07636

open Set Function TopologicalSpace MeasurableSpace MeasureTheory
open scoped NNReal ENNReal Pointwise Topology

/-! ### Left invariance and translations -/

/-- A set function `μ : Set G → ℝ≥0∞` on a group `G` equipped with a measurable space is left
invariant if taking the preimage under left multiplication by any `g : G` preserves the value of
`μ` on every measurable set `A`. -/
def isLeftInvariant {G : Type*} [Group G] [MeasurableSpace G] (μ : Set G → ℝ≥0∞) : Prop :=
  ∀ (g : G) ⦃A : Set G⦄, MeasurableSet A → μ ((fun h ↦ g * h) ⁻¹' A) = μ A

/-- Definitional characterization of `isLeftInvariant`. -/
theorem isLeftInvariant_def {G : Type*} [Group G] [MeasurableSpace G] (μ : Set G → ℝ≥0∞) :
    isLeftInvariant μ ↔
      ∀ (g : G) ⦃A : Set G⦄, MeasurableSet A → μ ((fun h ↦ g * h) ⁻¹' A) = μ A := by
  rfl

/-- For a measure `μ` on a group with measurable multiplication, `isLeftInvariant` is equivalent
to the typeclass `MeasureTheory.Measure.IsMulLeftInvariant`. -/
theorem isLeftInvariant_iff_isMulLeftInvariant {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) :
    isLeftInvariant (fun A ↦ μ A) ↔ μ.IsMulLeftInvariant :=
  forall_measure_preimage_mul_iff μ

/-- The preimage of a set `A` under left multiplication by `g` coincides with the image of `A`
under left multiplication by `g⁻¹`. -/
theorem preimage_mul_left_eq_image_inv_mul {G : Type*} [Group G] (g : G) (A : Set G) :
    (fun h : G ↦ g * h) ⁻¹' A = (fun h : G ↦ g⁻¹ * h) '' A := by
  ext x
  simp

/-- The preimage of a measurable set under left multiplication by `g` is measurable whenever
multiplication is measurable. -/
theorem measurableSet_preimage_mul_left {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (g : G) {A : Set G} (hA : MeasurableSet A) :
    MeasurableSet ((fun h ↦ g * h) ⁻¹' A) :=
  measurable_const_mul g hA

/-! ### Regular measures -/

/-- A regular measure assigns finite measure to every compact set. -/
theorem regular_lt_top_of_isCompact {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.Regular] {K : Set X} (hK : IsCompact K) :
    μ K < ⊤ :=
  hK.measure_lt_top

/-- Outer regularity inequality for a regular measure: on any set `A`, the infimum of
`μ U` over open supersets `U ⊇ A` is at most `μ A`. -/
theorem regular_outer_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.Regular] (A : Set X) :
    (⨅ (U : Set X) (_ : IsOpen U) (_ : A ⊆ U), μ U) ≤ μ A := by
  rw [A.measure_eq_iInf_isOpen μ]
  exact le_of_eq (iInf_congr fun U ↦ iInf_comm)

/-- Outer regularity equality for a regular measure: the measure of any set `A` equals the
infimum of `μ U` over all open sets `U` containing `A`. -/
theorem regular_outer_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.Regular] (A : Set X) :
    μ A = ⨅ (U : Set X) (_ : IsOpen U) (_ : A ⊆ U), μ U := by
  rw [A.measure_eq_iInf_isOpen μ]
  exact iInf_congr fun U ↦ iInf_comm

/-- Inner regularity inequality on open sets for a regular measure: for any open set `U`, `μ U`
is at most the supremum of `μ K` over compact subsets `K ⊆ U`. -/
theorem regular_inner_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.Regular] {U : Set X} (hU : IsOpen U) :
    μ U ≤ ⨆ (K : Set X) (_ : IsCompact K) (_ : K ⊆ U), μ K := by
  rw [hU.measure_eq_iSup_isCompact μ]
  exact le_of_eq (iSup_congr fun K ↦ iSup_comm)

/-- Inner regularity equality on open sets for a regular measure: for any open set `U`, `μ U`
equals the supremum of `μ K` over all compact subsets `K ⊆ U`. -/
theorem regular_inner_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.Regular] {U : Set X} (hU : IsOpen U) :
    μ U = ⨆ (K : Set X) (_ : IsCompact K) (_ : K ⊆ U), μ K := by
  rw [hU.measure_eq_iSup_isCompact μ]
  exact iSup_congr fun K ↦ iSup_comm

/-! ### Covering index `(K : V)` -/

/-- Any compact subset `K` of a topological group can be covered by finitely many left translates
of a set `V` with nonempty interior. -/
theorem exists_finite_mul_left_cover {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K V : Set G} (hK : IsCompact K) (hV : (interior V).Nonempty) :
    ∃ t : Finset G, K ⊆ ⋃ g ∈ t, (fun h ↦ g * h) ⁻¹' V :=
  compact_covered_by_mul_left_translates hK hV

/-- The Haar covering index `index K V`, denoted `(K : V)`, is the smallest cardinality of a
finite set `t : Finset G` such that `K` is covered by the left translates `(fun h ↦ g * h) ⁻¹' V`
for `g ∈ t` (and `0` if no such finite cover exists). -/
noncomputable def index {G : Type*} [Group G] (K V : Set G) : ℕ :=
  sInf (Finset.card '' {t : Finset G | K ⊆ ⋃ g ∈ t, (fun h ↦ g * h) ⁻¹' V})

/-- Definitional unfolding of `index`. -/
theorem index_def {G : Type*} [Group G] (K V : Set G) :
    index K V = sInf (Finset.card '' {t : Finset G | K ⊆ ⋃ g ∈ t, (fun h ↦ g * h) ⁻¹' V}) := by
  rfl

/-- `index` coincides definitionally with `MeasureTheory.Measure.haar.index`. -/
theorem index_eq_haar_index {G : Type*} [Group G] (K V : Set G) :
    index K V = MeasureTheory.Measure.haar.index K V := by
  rfl

/-- The covering index of the empty set with respect to any set `V` is `0`. -/
@[simp, grind =]
theorem index_empty {G : Type*} [Group G] (V : Set G) :
    index (∅ : Set G) V = 0 :=
  MeasureTheory.Measure.haar.index_empty

/-! ### Weighted pre-Haar function `prehaar` and its properties -/

/-- The weighted pre-Haar approximation `prehaar K₀ U K = (K : U) / (K₀ : U)` for a reference
set `K₀`, neighborhood `U`, and bundled compact set `K : Compacts G`. -/
noncomputable def prehaar {G : Type*} [Group G] [TopologicalSpace G]
    (K₀ U : Set G) (K : Compacts G) : ℝ :=
  (index (K : Set G) U : ℝ) / index K₀ U

/-- Definitional unfolding of `prehaar`. -/
theorem prehaar_def {G : Type*} [Group G] [TopologicalSpace G]
    (K₀ U : Set G) (K : Compacts G) :
    prehaar K₀ U K = (index (K : Set G) U : ℝ) / index K₀ U := by
  rfl

/-- `prehaar` coincides definitionally with `MeasureTheory.Measure.haar.prehaar`. -/
@[simp, grind =]
theorem prehaar_eq_haar_prehaar {G : Type*} [Group G] [TopologicalSpace G]
    (K₀ U : Set G) (K : Compacts G) :
    prehaar K₀ U K = MeasureTheory.Measure.haar.prehaar K₀ U K := by
  rfl

/-- Left translation of a bundled compact set `K : Compacts G` by `x : G`. -/
def translateCompact {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (x : G) (K : Compacts G) : Compacts G :=
  K.map (fun h ↦ x * h) (continuous_const_mul x)

/-- The underlying set of `translateCompact x K` is the left translate `(fun h ↦ x * h) '' K`. -/
@[simp, grind =]
theorem coe_translateCompact {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (x : G) (K : Compacts G) :
    (translateCompact x K : Set G) = (fun h ↦ x * h) '' (K : Set G) := by
  rfl

/-- **Lemma 4, Item 1** (`haar.tex:832-836`): submultiplicativity of the covering index,
`(K : U) ≤ (K : K₀) * (K₀ : U)` for any compact set `K`, compact set with nonempty interior `K₀`,
and set `U` with nonempty interior. -/
theorem index_le_mul {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) (K : Compacts G) {U : Set G} (hU : (interior U).Nonempty) :
    index (K : Set G) U ≤ index (K : Set G) K₀ * index (K₀ : Set G) U :=
  MeasureTheory.Measure.haar.le_index_mul K₀ K hU

/-- **Lemma 4, Item 2** (`haar.tex:832-837`): the weighted pre-Haar approximation `prehaar K₀ U K`
is nonnegative. -/
theorem prehaar_nonneg {G : Type*} [Group G] [TopologicalSpace G]
    (K₀ : PositiveCompacts G) {U : Set G} (K : Compacts G) :
    0 ≤ prehaar K₀ U K :=
  MeasureTheory.Measure.haar.prehaar_nonneg K₀ K

/-- **Lemma 4, Item 2** (`haar.tex:832-837`): the weighted pre-Haar approximation `prehaar K₀ U K`
is bounded above by `(K : K₀)` whenever `U` has nonempty interior. -/
theorem prehaar_le_index {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) {U : Set G} (K : Compacts G) (hU : (interior U).Nonempty) :
    prehaar K₀ U K ≤ index (K : Set G) K₀ :=
  MeasureTheory.Measure.haar.prehaar_le_index K₀ K hU

/-- **Lemma 4, Item 2** (`haar.tex:832-837`): for any set `U` with nonempty interior,
`prehaar K₀ U K` lies in the closed interval `[0, (K : K₀)]`. -/
theorem prehaar_mem_Icc {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) {U : Set G} (K : Compacts G) (hU : (interior U).Nonempty) :
    prehaar K₀ U K ∈ Set.Icc (0 : ℝ) (index (K : Set G) K₀) :=
  ⟨prehaar_nonneg K₀ K, prehaar_le_index K₀ K hU⟩

/-- **Lemma 4, Item 3** (`haar.tex:832-838`): the weighted pre-Haar approximation is normalized so
that `prehaar K₀ U K₀ = 1` whenever `U` has nonempty interior. -/
theorem prehaar_self {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) {U : Set G} (hU : (interior U).Nonempty) :
    prehaar K₀ U K₀.toCompacts = 1 :=
  MeasureTheory.Measure.haar.prehaar_self hU

/-- **Lemma 4, Item 4** (`haar.tex:832-839`): the weighted pre-Haar approximation is invariant
under left translation of `K` by `x : G`. -/
theorem prehaar_translate {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) {U : Set G} (hU : (interior U).Nonempty) (x : G) (K : Compacts G) :
    prehaar K₀ U (translateCompact x K) = prehaar K₀ U K :=
  MeasureTheory.Measure.haar.is_left_invariant_prehaar hU x K

/-- **Lemma 4, Item 5** (`haar.tex:832-840`): monotonicity of `prehaar`: if `K ⊆ K'`, then
`prehaar K₀ U K ≤ prehaar K₀ U K'`. -/
theorem prehaar_mono {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) {U : Set G} (hU : (interior U).Nonempty)
    {K K' : Compacts G} (h : (K : Set G) ⊆ K') :
    prehaar K₀ U K ≤ prehaar K₀ U K' :=
  MeasureTheory.Measure.haar.prehaar_mono hU h

/-- **Lemma 4, Item 6** (`haar.tex:832-842`): subadditivity of `prehaar` on binary unions of
compact sets: `prehaar K₀ U (K ⊔ K') ≤ prehaar K₀ U K + prehaar K₀ U K'`. -/
theorem prehaar_sup_le {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) {U : Set G} (K K' : Compacts G) (hU : (interior U).Nonempty) :
    prehaar K₀ U (K ⊔ K') ≤ prehaar K₀ U K + prehaar K₀ U K' :=
  MeasureTheory.Measure.haar.prehaar_sup_le K K' hU

/-- **Lemma 4, Item 6** (`haar.tex:832-842`): additivity of `prehaar` on separated compact sets:
if `K * U⁻¹` and `K' * U⁻¹` are disjoint, then
`prehaar K₀ U (K ⊔ K') = prehaar K₀ U K + prehaar K₀ U K'`. -/
theorem prehaar_sup_eq {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) {U : Set G} {K K' : Compacts G}
    (hU : (interior U).Nonempty) (h : Disjoint ((K : Set G) * U⁻¹) ((K' : Set G) * U⁻¹)) :
    prehaar K₀ U (K ⊔ K') = prehaar K₀ U K + prehaar K₀ U K' :=
  MeasureTheory.Measure.haar.prehaar_sup_eq hU h

/-! ### Tychonoff product space `haarProduct`, `clPrehaar`, and `chaar` -/

/-- The Tychonoff product space `∏_{K : Compacts G} [0, (K : K₀)]` inside `Compacts G → ℝ`. -/
noncomputable def haarProduct {G : Type*} [Group G] [TopologicalSpace G] (K₀ : Set G) :
    Set (Compacts G → ℝ) :=
  Set.pi Set.univ (fun K : Compacts G ↦ Set.Icc (0 : ℝ) (index (K : Set G) K₀))

/-- Definitional unfolding of `haarProduct`. -/
theorem haarProduct_def {G : Type*} [Group G] [TopologicalSpace G] (K₀ : Set G) :
    haarProduct K₀ =
      Set.pi Set.univ (fun K : Compacts G ↦ Set.Icc (0 : ℝ) (index (K : Set G) K₀)) := by
  rfl

/-- `haarProduct` coincides definitionally with `MeasureTheory.Measure.haar.haarProduct`. -/
@[simp, grind =]
theorem haarProduct_eq_haar_haarProduct {G : Type*} [Group G] [TopologicalSpace G] (K₀ : Set G) :
    haarProduct K₀ = MeasureTheory.Measure.haar.haarProduct K₀ := by
  rfl

/-- By Tychonoff's theorem, `haarProduct K₀` is compact in the product topology on
`Compacts G → ℝ`. -/
theorem isCompact_haarProduct {G : Type*} [Group G] [TopologicalSpace G] (K₀ : Set G) :
    IsCompact (haarProduct K₀) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every function `prehaar K₀ U` with `(interior U).Nonempty` defines a point in
`haarProduct K₀`. -/
theorem prehaar_mem_haarProduct {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) {U : Set G} (hU : (interior U).Nonempty) :
    prehaar K₀ U ∈ haarProduct K₀ :=
  MeasureTheory.Measure.haar.prehaar_mem_haarProduct K₀ hU

/-- For an open neighborhood `V` of `1 : G`, `clPrehaar K₀ V` is the closure in `Compacts G → ℝ`
of the set of functions `prehaar K₀ U` as `U` ranges over open neighborhoods of `1` contained in
`V`. -/
noncomputable def clPrehaar {G : Type*} [Group G] [TopologicalSpace G]
    (K₀ : Set G) (V : OpenNhdsOf (1 : G)) : Set (Compacts G → ℝ) :=
  closure (prehaar K₀ '' {U : Set G | U ⊆ V.1 ∧ IsOpen U ∧ (1 : G) ∈ U})

/-- Definitional unfolding of `clPrehaar`. -/
theorem clPrehaar_def {G : Type*} [Group G] [TopologicalSpace G]
    (K₀ : Set G) (V : OpenNhdsOf (1 : G)) :
    clPrehaar K₀ V = closure (prehaar K₀ '' {U : Set G | U ⊆ V.1 ∧ IsOpen U ∧ (1 : G) ∈ U}) := by
  rfl

/-- `clPrehaar` coincides definitionally with `MeasureTheory.Measure.haar.clPrehaar`. -/
@[simp, grind =]
theorem clPrehaar_eq_haar_clPrehaar {G : Type*} [Group G] [TopologicalSpace G]
    (K₀ : Set G) (V : OpenNhdsOf (1 : G)) :
    clPrehaar K₀ V = MeasureTheory.Measure.haar.clPrehaar K₀ V := by
  rfl

/-- The intersection of `haarProduct K₀` with `clPrehaar K₀ V` over all open neighborhoods `V` of
`1 : G` is nonempty. -/
theorem nonempty_Inter_cl_prehaar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K₀ : PositiveCompacts G) :
    (haarProduct (K₀ : Set G) ∩ ⋂ (V : OpenNhdsOf (1 : G)), clPrehaar (K₀ : Set G) V).Nonempty :=
  MeasureTheory.Measure.haar.nonempty_iInter_clPrehaar K₀

/-- The function `chaar K₀ : Compacts G → ℝ` obtained by choosing an element in
`haarProduct K₀ ∩ ⋂ V, clPrehaar K₀ V`. -/
noncomputable def chaar {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) (K : Compacts G) : ℝ :=
  MeasureTheory.Measure.haar.chaar K₀ K

/-- `chaar` coincides definitionally with `MeasureTheory.Measure.haar.chaar`. -/
@[simp, grind =]
theorem chaar_eq_haar_chaar {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) (K : Compacts G) :
    chaar K₀ K = MeasureTheory.Measure.haar.chaar K₀ K := by
  rfl

/-- The chosen limit function `chaar K₀` belongs to `haarProduct K₀`. -/
theorem chaar_mem_haarProduct {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) :
    chaar K₀ ∈ haarProduct K₀ :=
  MeasureTheory.Measure.haar.chaar_mem_haarProduct K₀

/-- For every open neighborhood `V` of `1 : G`, `chaar K₀` belongs to `clPrehaar K₀ V`. -/
theorem chaar_mem_clPrehaar {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) (V : OpenNhdsOf (1 : G)) :
    chaar K₀ ∈ clPrehaar K₀ V :=
  MeasureTheory.Measure.haar.chaar_mem_clPrehaar K₀ V

/-- **Lemma 5, Item 1** (`haar.tex:891-895`): `chaar K₀` is nonnegative on every compact set `K`. -/
theorem chaar_nonneg {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) (K : Compacts G) :
    0 ≤ chaar K₀ K :=
  MeasureTheory.Measure.haar.chaar_nonneg K₀ K

/-- **Lemma 5, Item 1** (`haar.tex:891-895`): `chaar K₀` vanishes on the empty compact set `⊥`. -/
theorem chaar_empty {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) :
    chaar K₀ ⊥ = 0 :=
  MeasureTheory.Measure.haar.chaar_empty K₀

/-- **Lemma 5, Item 1** (`haar.tex:891-895`): `chaar K₀` is normalized so that
`chaar K₀ K₀ = 1`. -/
theorem chaar_self {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) :
    chaar K₀ K₀.toCompacts = 1 :=
  MeasureTheory.Measure.haar.chaar_self K₀

/-- **Lemma 5, Item 2** (`haar.tex:891-896`): `chaar K₀` is invariant under left translation of a
compact set `K` by `x : G`. -/
theorem chaar_translate {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) (x : G) (K : Compacts G) :
    chaar K₀ (translateCompact x K) = chaar K₀ K :=
  MeasureTheory.Measure.haar.is_left_invariant_chaar x K

/-- **Lemma 5, Item 3** (`haar.tex:891-897`): monotonicity of `chaar K₀`: if `K ⊆ K'`, then
`chaar K₀ K ≤ chaar K₀ K'`. -/
theorem chaar_mono {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) {K K' : Compacts G} (h : (K : Set G) ⊆ K') :
    chaar K₀ K ≤ chaar K₀ K' :=
  MeasureTheory.Measure.haar.chaar_mono h

/-- **Lemma 5, Item 4** (`haar.tex:891-898`): subadditivity of `chaar K₀`:
`chaar K₀ (K ⊔ K') ≤ chaar K₀ K + chaar K₀ K'`. -/
theorem chaar_sup_le {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K₀ : PositiveCompacts G) (K K' : Compacts G) :
    chaar K₀ (K ⊔ K') ≤ chaar K₀ K + chaar K₀ K' :=
  MeasureTheory.Measure.haar.chaar_sup_le K K'

/-- **Lemma 5, Item 4** (`haar.tex:891-899`): additivity of `chaar K₀` on disjoint compact sets
when the second compact set is closed. -/
theorem chaar_sup_eq_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K₀ : PositiveCompacts G) {K K' : Compacts G}
    (h : Disjoint (K : Set G) K') (hK' : IsClosed (K' : Set G)) :
    chaar K₀ (K ⊔ K') = chaar K₀ K + chaar K₀ K' :=
  MeasureTheory.Measure.haar.chaar_sup_eq h hK'

/-- **Lemma 5, Item 4** (`haar.tex:891-899`): additivity of `chaar K₀` on disjoint compact sets
in a Hausdorff topological group: if `Disjoint (K : Set G) K'`, then
`chaar K₀ (K ⊔ K') = chaar K₀ K + chaar K₀ K'`. -/
theorem chaar_sup_eq {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalGroup G] (K₀ : PositiveCompacts G) {K K' : Compacts G}
    (h : Disjoint (K : Set G) K') :
    chaar K₀ (K ⊔ K') = chaar K₀ K + chaar K₀ K' :=
  MeasureTheory.Measure.haar.chaar_sup_eq h K'.isCompact.isClosed

/-! ### Content, inner content, outer measure, and the left Haar measure -/

/-- The inner content associated to a content `h : Content G`, defined on open sets `U : Opens G`
by `⨆ (K : Compacts G) (_ : (K : Set G) ⊆ U), h K`. -/
noncomputable def innerContent {G : Type*} [TopologicalSpace G]
    (h : Content G) (U : Opens G) : ℝ≥0∞ :=
  ⨆ (K : Compacts G) (_ : (K : Set G) ⊆ U), h K

/-- `innerContent` coincides definitionally with `MeasureTheory.Content.innerContent`. -/
@[simp, grind =]
theorem innerContent_eq {G : Type*} [TopologicalSpace G] (h : Content G) (U : Opens G) :
    innerContent h U = h.innerContent U := by
  rfl

/-- The inner content of a content `h` is monotone with respect to inclusion of open sets. -/
theorem innerContent_mono {G : Type*} [TopologicalSpace G] (h : Content G)
    {U V : Opens G} (hUV : (U : Set G) ⊆ V) :
    innerContent h U ≤ innerContent h V :=
  h.innerContent_mono U.isOpen V.isOpen hUV

/-- The inner content of a content `h` is countably subadditive on open sets. -/
theorem innerContent_iSup_nat {G : Type*} [TopologicalSpace G] [R1Space G]
    (h : Content G) (U : ℕ → Opens G) :
    innerContent h (⨆ i : ℕ, U i) ≤ ∑' i : ℕ, innerContent h (U i) :=
  h.innerContent_iSup_nat U

/-- On any set `K` that is both compact and open, `innerContent h` agrees with `h`. -/
theorem innerContent_of_isCompact_isOpen {G : Type*} [TopologicalSpace G]
    (h : Content G) {K : Set G} (h1K : IsCompact K) (h2K : IsOpen K) :
    innerContent h ⟨K, h2K⟩ = h ⟨K, h1K⟩ :=
  h.innerContent_of_isCompact h1K h2K

/-- The outer measure associated to a content `h` is given on any set `A` by the infimum of
`innerContent h ⟨U, hU⟩` over all open sets `U` containing `A`. -/
theorem content_outerMeasure_eq_iInf {G : Type*} [TopologicalSpace G] [R1Space G]
    (h : Content G) (A : Set G) :
    h.outerMeasure A = ⨅ (U : Set G) (hU : IsOpen U) (_ : A ⊆ U), innerContent h ⟨U, hU⟩ :=
  h.outerMeasure_eq_iInf A

/-- On open sets `U : Opens G`, the outer measure `h.outerMeasure` agrees with
`innerContent h U`. -/
theorem content_outerMeasure_opens {G : Type*} [TopologicalSpace G] [R1Space G]
    (h : Content G) (U : Opens G) :
    h.outerMeasure U = innerContent h U :=
  h.outerMeasure_opens U

/-- For any compact set `K`, the outer measure of `interior K` is at most the content `h K`. -/
theorem content_outerMeasure_interior_le {G : Type*} [TopologicalSpace G] [R1Space G]
    (h : Content G) (K : Compacts G) :
    h.outerMeasure (interior (K : Set G)) ≤ h K :=
  h.outerMeasure_interior_compacts K

/-- For any compact set `K`, the content `h K` is at most the outer measure `h.outerMeasure K`. -/
theorem le_content_outerMeasure_compacts {G : Type*} [TopologicalSpace G] [R1Space G]
    (h : Content G) (K : Compacts G) :
    h K ≤ h.outerMeasure K :=
  h.le_outerMeasure_compacts K

/-- Halmos bounds comparing a content `h` and its induced outer measure on a compact set `K`:
`h.outerMeasure (interior K) ≤ h K ≤ h.outerMeasure K`. -/
theorem content_outerMeasure_sandwich {G : Type*} [TopologicalSpace G] [R1Space G]
    (h : Content G) (K : Compacts G) :
    h.outerMeasure (interior (K : Set G)) ≤ h K ∧ h K ≤ h.outerMeasure K :=
  ⟨h.outerMeasure_interior_compacts K, h.le_outerMeasure_compacts K⟩

/-- The Haar outer measure on `G` obtained from the Haar content `haarContent K₀`. -/
noncomputable def haarOuterMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (K₀ : PositiveCompacts G) : OuterMeasure G :=
  (MeasureTheory.Measure.haar.haarContent K₀).outerMeasure

/-- Every Borel measurable set in `G` is Carathéodory measurable with respect to
`haarOuterMeasure K₀`. -/
theorem haar_borel_le_caratheodory {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (K₀ : PositiveCompacts G) :
    ‹MeasurableSpace G› ≤ (haarOuterMeasure K₀).caratheodory :=
  (MeasureTheory.Measure.haar.haarContent K₀).borel_le_caratheodory

/-- The left Haar measure on `G`, normalized so that `haarMeasure K₀ K₀ = 1`. -/
noncomputable def haarMeasure {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (K₀ : PositiveCompacts G) : Measure G :=
  MeasureTheory.Measure.haarMeasure K₀

/-- `haarMeasure` coincides definitionally with `MeasureTheory.Measure.haarMeasure`. -/
@[simp, grind =]
theorem haarMeasure_eq_mathlib_haarMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (K₀ : PositiveCompacts G) :
    haarMeasure K₀ = MeasureTheory.Measure.haarMeasure K₀ := by
  rfl

/-- In a Hausdorff topological group, `haarMeasure K₀` is given explicitly by rescaling the
Carathéodory measure of `haarOuterMeasure K₀` by `(haarOuterMeasure K₀ K₀)⁻¹`. -/
theorem haarMeasure_eq_smul_toMeasure {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (K₀ : PositiveCompacts G) :
    haarMeasure K₀ =
      (haarOuterMeasure K₀ K₀)⁻¹ •
        (haarOuterMeasure K₀).toMeasure (haar_borel_le_caratheodory K₀) := by
  change ((MeasureTheory.Measure.haar.haarContent K₀).measure K₀)⁻¹ •
      (MeasureTheory.Measure.haar.haarContent K₀).measure = _
  rw [Content.measure_apply _ K₀.isCompact.isClosed.measurableSet]
  rfl

/-- **Theorem 6** (`haar.tex:946-949`): the left Haar measure `haarMeasure K₀` is left-invariant
under multiplication. -/
instance haarMeasure_isMulLeftInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (K₀ : PositiveCompacts G) :
    (haarMeasure K₀).IsMulLeftInvariant :=
  MeasureTheory.Measure.isMulLeftInvariant_haarMeasure K₀

/-- **Theorem 6** (`haar.tex:946-949`): the left Haar measure `haarMeasure K₀` satisfies the
set-function predicate `isLeftInvariant`. -/
theorem haarMeasure_isLeftInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (K₀ : PositiveCompacts G) :
    isLeftInvariant (fun A ↦ haarMeasure K₀ A) := by
  intro g A _hA
  exact measure_preimage_mul (haarMeasure K₀) g A

/-- **Theorem 6** (`haar.tex:946-949`): the left Haar measure `haarMeasure K₀` is a regular
measure. -/
instance haarMeasure_regular {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (K₀ : PositiveCompacts G) :
    (haarMeasure K₀).Regular :=
  MeasureTheory.Measure.regular_haarMeasure

/-- **Theorem 6** (`haar.tex:946-949`): the left Haar measure `haarMeasure K₀` assigns measure `1`
to the reference set `K₀`. -/
theorem haarMeasure_self {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (K₀ : PositiveCompacts G) :
    haarMeasure K₀ K₀ = 1 :=
  MeasureTheory.Measure.haarMeasure_self

/-- **Theorem 6** (`haar.tex:946-949`): existence and main properties of the left Haar measure:
`haarMeasure K₀` is a left-invariant regular measure on `G` satisfying `haarMeasure K₀ K₀ = 1`. -/
theorem haarMeasure_isLeftInvariant_regular_and_normalized {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (K₀ : PositiveCompacts G) :
    (haarMeasure K₀).IsMulLeftInvariant ∧
      (haarMeasure K₀).Regular ∧
      haarMeasure K₀ K₀ = 1 :=
  ⟨inferInstance, inferInstance, haarMeasure_self K₀⟩

/-! ### Properties of nonzero left-invariant regular measures -/

/-- **Theorem 7, Item 1** (`haar.tex:955-958`): if `μ` is a nonzero left-invariant regular measure
on a topological group `G`, then every nonempty open set `U` has strictly positive measure
`0 < μ U`. -/
theorem regular_leftInvariant_measure_pos_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.Regular] (hμ : μ ≠ 0)
    {U : Set G} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < μ U :=
  (measure_pos_iff_nonempty_of_isMulLeftInvariant hμ hU).mpr hne

/-- **Theorem 7, Item 2** (`haar.tex:955-962`): if `μ` is a nonzero left-invariant regular measure
on a topological group `G` and `f : G → ℝ` is a nonnegative continuous function that is not
identically zero, then the lower Lebesgue integral `∫⁻ x, ENNReal.ofReal (f x) ∂μ` is strictly
positive. -/
theorem regular_leftInvariant_lintegral_pos_of_continuous {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.Regular] (hμ : μ ≠ 0)
    {f : G → ℝ} (hf : Continuous f) (hnonneg : ∀ x, 0 ≤ f x) (hne : f ≠ 0) :
    0 < ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  rw [lintegral_pos_iff_support hf.measurable.ennreal_ofReal]
  have hsupp_open : IsOpen (Function.support fun x ↦ ENNReal.ofReal (f x)) := by
    have h_eq : (Function.support fun x ↦ ENNReal.ofReal (f x)) = {x : G | 0 < f x} := by
      ext x
      simp [Function.mem_support, ENNReal.ofReal_eq_zero, not_le]
    rw [h_eq]
    exact isOpen_lt continuous_const hf
  have hsupp_ne : (Function.support fun x ↦ ENNReal.ofReal (f x)).Nonempty := by
    have h_ex : ∃ x, f x ≠ 0 := by
      by_contra h_all
      push Not at h_all
      exact hne (funext h_all)
    rcases h_ex with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact lt_of_le_of_ne (hnonneg x) (Ne.symm hx)
  exact regular_leftInvariant_measure_pos_of_isOpen μ hμ hsupp_open hsupp_ne

/-! ### Inverted measure `μ̌` and right Haar measure -/

/-- The inverted measure `μ̌` on a group `G`, defined by `μ̌(A) = μ(A⁻¹)` (`haar.tex:967`). -/
noncomputable def invMeasure {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) : Measure G :=
  μ.inv

/-- `invMeasure` coincides definitionally with `MeasureTheory.Measure.inv`. -/
theorem invMeasure_eq_inv {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G) :
    invMeasure μ = μ.inv := by
  rfl

/-- Evaluation of `invMeasure μ` on any set `A`: `invMeasure μ A = μ A⁻¹` (`haar.tex:967`). -/
@[simp, grind =]
theorem invMeasure_apply {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
    (μ : Measure G) (A : Set G) :
    invMeasure μ A = μ A⁻¹ :=
  MeasureTheory.Measure.inv_apply μ A

/-- **Theorem 8, Item 1** (`haar.tex:969-971`): the operation `μ ↦ invMeasure μ` is
involutive. -/
theorem invMeasure_involutive {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G] :
    Function.Involutive (invMeasure (G := G)) :=
  MeasureTheory.Measure.inv_inv

/-- **Theorem 8, Item 1** (`haar.tex:969-971`): applying `invMeasure` twice returns the original
measure `μ`. -/
@[simp, grind =]
theorem invMeasure_invMeasure {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]
    (μ : Measure G) :
    invMeasure (invMeasure μ) = μ :=
  MeasureTheory.Measure.inv_inv μ

/-- **Theorem 8, Item 2** (`haar.tex:969-972`): a measure `μ` is left-invariant if and only if its
inverted measure `invMeasure μ` is right-invariant. -/
theorem isMulRightInvariant_invMeasure_iff {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] [MeasurableInv G] (μ : Measure G) :
    (invMeasure μ).IsMulRightInvariant ↔ μ.IsMulLeftInvariant := by
  constructor
  · intro h
    rw [← Measure.inv_inv μ]
    exact @Measure.inv.instIsMulLeftInvariant G _ _ _ _ μ.inv h
  · intro h
    exact @Measure.inv.instIsMulRightInvariant G _ _ _ _ μ h

/-- **Theorem 8, Item 3** (`haar.tex:969-973`): a measure `μ` on a topological group is regular if
and only if its inverted measure `invMeasure μ` is regular. -/
theorem regular_invMeasure_iff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) :
    (invMeasure μ).Regular ↔ μ.Regular :=
  MeasureTheory.regular_inv_iff

/-- **Theorem 8 corollary** (`haar.tex:977-978`): if `μ = haarMeasure K₀` is the left Haar measure
on `G`, then `invMeasure (haarMeasure K₀)` is a right Haar measure on `G`: it is nonzero, regular,
and right-invariant. -/
theorem invMeasure_haarMeasure_isRightHaar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (K₀ : PositiveCompacts G) :
    invMeasure (haarMeasure K₀) ≠ 0 ∧
      (invMeasure (haarMeasure K₀)).Regular ∧
      (invMeasure (haarMeasure K₀)).IsMulRightInvariant := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 : haarMeasure K₀ = 0 := by
      calc
        haarMeasure K₀ = invMeasure (invMeasure (haarMeasure K₀)) :=
          (invMeasure_invMeasure (haarMeasure K₀)).symm
        _ = invMeasure 0 := by rw [h0]
        _ = 0 := by simp [invMeasure, Measure.inv_def]
    have hself := haarMeasure_self K₀
    rw [h1] at hself
    simp at hself
  · exact (regular_invMeasure_iff (haarMeasure K₀)).mpr inferInstance
  · exact (isMulRightInvariant_invMeasure_iff (haarMeasure K₀)).mpr inferInstance

end Papers.arxiv_2102_07636

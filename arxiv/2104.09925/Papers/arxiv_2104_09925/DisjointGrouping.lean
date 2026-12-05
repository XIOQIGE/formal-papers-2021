module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rosen, Adnan M. Abu-Mahfouz, Ling
   Cheng, "A Note on Slepian-Wolf Bounds for Several Node Grouping Configurations",
   arXiv:2104.09925 (v1), https://arxiv.org/abs/2104.09925. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MarkovChain
public import Papers.arxiv_2104_09925.PrefixRateBounds
public import Papers.arxiv_2104_09925.RateRegion

/-!
# Disjoint Node Groupings and Total Rate Bound

Formalization of the disjoint-grouping part of Section V (``) of Rosen,
Abu-Mahfouz, and Cheng (`arXiv:2104.09925v1`): disjoint node groupings (`IsDisjointGrouping`,
Fig. 4 ``) and repaired Theorem 4 (``,
`disjointTotalRateBound`, `disjointCornerPoint`, and corner-point achievability).

## Main declarations

- `Papers.arxiv_2104_09925.groupNodeIndex`,
  `Papers.arxiv_2104_09925.groupNodeIndex_mem`,
  `Papers.arxiv_2104_09925.groupNodeIndex_strictMono`,
  `Papers.arxiv_2104_09925.groupSources`,
  `Papers.arxiv_2104_09925.measurable_groupSources`,
  `Papers.arxiv_2104_09925.aemeasurable_groupSources`,
  `Papers.arxiv_2104_09925.shannonEntropyRVReal_groupSources_eq`.
- `Papers.arxiv_2104_09925.IsDisjointGrouping`,
  `Papers.arxiv_2104_09925.disjointTotalRateBound`,
  `Papers.arxiv_2104_09925.disjointTotalRateBound_eq_sum_coordBlock`,
  `Papers.arxiv_2104_09925.disjointTotalRateBound_eq_shannonEntropyRVReal`,
  `Papers.arxiv_2104_09925.disjointTotalRateBound_le_totalRate`,
  `Papers.arxiv_2104_09925.disjointCornerPoint`,
  `Papers.arxiv_2104_09925.totalRate_disjointCornerPoint`,
  `Papers.arxiv_2104_09925.isSlepianWolfAdmissible_disjointCornerPoint`,
  `Papers.arxiv_2104_09925.exists_isSlepianWolfAdmissible_of_disjointTotalRateBound_le`.

## Source correspondence

In `bounds_paper.tex` (`arXiv:2104.09925v1`), Section V
(``):
- Theorem 4 (``) and Fig. 4 (``):
  `groupNodeIndex`, `groupSources`, `IsDisjointGrouping`, `disjointTotalRateBound`,
  `disjointTotalRateBound_eq_shannonEntropyRVReal`, `disjointTotalRateBound_le_totalRate`,
  `disjointCornerPoint`, `totalRate_disjointCornerPoint`,
  `isSlepianWolfAdmissible_disjointCornerPoint`,
  `exists_isSlepianWolfAdmissible_of_disjointTotalRateBound_le`.

## Formalization Notes

Theorem 4 (``) in `arXiv:2104.09925v1` omitted the `+` operator between
$H(X_{i,1})$ and $\sum_{j=2}^{|T_i|}$ in its displayed equation despite summing the per-group
bounds in its proof, and is formalized here in its repaired additive form; see
`Papers/arxiv_2104_09925/ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Function
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2104_09925

/-! ### Internal cast and group-indexing helpers -/

private lemma cast_comp_pi_apply {ι κ : Type*} (φ : ι → κ) {β : κ → Type*}
    (f : ∀ k, β (φ k)) {i j : ι} (h : i = j) :
    cast (congrArg β (congrArg φ h)) (f i) = f j := by
  subst h
  rfl

private lemma cast_sub_apply {ι : Type*} {P : ι → Prop} {β : ι → Type*}
    (f : ∀ k : Subtype P, β k.1) {i j : ι} (hi : P i) (hj : P j) (h : i = j) :
    cast (congrArg β h) (f ⟨i, hi⟩) = f ⟨j, hj⟩ := by
  subst h
  rfl

private lemma cast_comp_sub_apply {ι κ : Type*} (φ : ι → κ) {P : ι → Prop} {β : κ → Type*}
    (f : ∀ k : Subtype P, β (φ k.1)) {i j : ι} (hi : P i) (hj : P j) (h : i = j) :
    cast (congrArg β (congrArg φ h)) (f ⟨i, hi⟩) = f ⟨j, hj⟩ := by
  subst h
  rfl

private lemma measurable_cast_eq {κ : Type*} {β : κ → Type*} [∀ k, MeasurableSpace (β k)]
    {a b : κ} (h : a = b) :
    Measurable (cast (congrArg β h)) := by
  subst h
  exact measurable_id

/-! ### Disjoint node grouping and repaired Theorem 4 -/

/-- Node index in `Fin N` at position `j : Fin T.card` in the increasing enumeration of `T`. -/
def groupNodeIndex {N : ℕ} (T : Finset (Fin N)) (j : Fin T.card) : Fin N :=
  (T.orderIsoOfFin rfl j).1

/-- Definitional unfolding of `groupNodeIndex`. -/
lemma groupNodeIndex_def {N : ℕ} (T : Finset (Fin N)) (j : Fin T.card) :
    groupNodeIndex T j = (T.orderIsoOfFin rfl j).1 := by rfl

/-- Evaluation of `groupNodeIndex`. -/
@[simp, grind =] theorem groupNodeIndex_apply {N : ℕ} (T : Finset (Fin N)) (j : Fin T.card) :
    groupNodeIndex T j = (T.orderIsoOfFin rfl j).1 := by rfl

/-- Every index returned by `groupNodeIndex T` belongs to `T`. -/
theorem groupNodeIndex_mem {N : ℕ} (T : Finset (Fin N)) (j : Fin T.card) :
    groupNodeIndex T j ∈ T := by
  rw [groupNodeIndex_apply]
  exact (T.orderIsoOfFin rfl j).2

/-- The enumeration `groupNodeIndex T` is strictly increasing. -/
theorem groupNodeIndex_strictMono {N : ℕ} (T : Finset (Fin N)) :
    StrictMono (groupNodeIndex T) := by
  intro a b hab
  rw [groupNodeIndex_apply, groupNodeIndex_apply]
  exact (T.orderIsoOfFin rfl).strictMono hab

/-- Every subset enumeration `groupNodeIndex T` has image `T`. -/
theorem image_groupNodeIndex_univ {N : ℕ} (T : Finset (Fin N)) :
    Finset.univ.image (groupNodeIndex T) = T := by
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, fun hm ↦ ⟨(T.orderIsoOfFin rfl).symm ⟨m, hm⟩, ?_⟩⟩
  · rintro ⟨j, rfl⟩
    exact groupNodeIndex_mem T j
  · rw [groupNodeIndex_apply]
    exact congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply ⟨m, hm⟩)

/-- Initial image of `groupNodeIndex T` up to `j` equals `T ∩ Finset.Iio (groupNodeIndex T j)`. -/
theorem image_groupNodeIndex_Iio {N : ℕ} (T : Finset (Fin N)) (j : Fin T.card) :
    (Finset.Iio j).image (groupNodeIndex T) = T ∩ Finset.Iio (groupNodeIndex T j) := by
  ext m
  simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_inter]
  constructor
  · rintro ⟨j', hj', rfl⟩
    exact ⟨groupNodeIndex_mem T j', groupNodeIndex_strictMono T hj'⟩
  · rintro ⟨hmT, hm_lt⟩
    refine ⟨(T.orderIsoOfFin rfl).symm ⟨m, hmT⟩, ?_, ?_⟩
    · rw [← (groupNodeIndex_strictMono T).lt_iff_lt, groupNodeIndex_apply]
      have happ : (T.orderIsoOfFin rfl ((T.orderIsoOfFin rfl).symm ⟨m, hmT⟩)).1 = m :=
        congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply ⟨m, hmT⟩)
      simpa [happ] using hm_lt
    · rw [groupNodeIndex_apply]
      exact congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply ⟨m, hmT⟩)

/-- Ordered tuple of random variables $(X_{i,1}, \dots, X_{i,|T_i|})$ in node group `T`. -/
def groupSources {Ω : Type*} {N : ℕ} {α : Fin N → Type*} (X : ∀ m : Fin N, Ω → α m)
    (T : Finset (Fin N)) (j : Fin T.card) (ω : Ω) : α (groupNodeIndex T j) :=
  X (groupNodeIndex T j) ω

/-- Definitional unfolding of `groupSources`. -/
lemma groupSources_def {Ω : Type*} {N : ℕ} {α : Fin N → Type*} (X : ∀ m : Fin N, Ω → α m)
    (T : Finset (Fin N)) (j : Fin T.card) :
    groupSources X T j = fun ω ↦ X (groupNodeIndex T j) ω := by rfl

/-- Pointwise evaluation of `groupSources`. -/
@[simp, grind =] theorem groupSources_apply {Ω : Type*} {N : ℕ} {α : Fin N → Type*}
    (X : ∀ m : Fin N, Ω → α m) (T : Finset (Fin N)) (j : Fin T.card) (ω : Ω) :
    groupSources X T j ω = X (groupNodeIndex T j) ω := by rfl

/-- Measurability of `groupSources X T j` from coordinate measurability. -/
theorem measurable_groupSources {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ m, MeasurableSpace (α m)] {X : ∀ m : Fin N, Ω → α m} (hX : ∀ m, Measurable (X m))
    (T : Finset (Fin N)) (j : Fin T.card) :
    Measurable (groupSources X T j) := by
  rw [groupSources_def]
  exact hX (groupNodeIndex T j)

/-- Almost-everywhere measurability of `groupSources X T j` from coordinate
a.e.-measurability. -/
theorem aemeasurable_groupSources {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {α : Fin N → Type*}
    [∀ m, MeasurableSpace (α m)] {X : ∀ m : Fin N, Ω → α m} {P : Measure Ω}
    (hX : ∀ m, AEMeasurable (X m) P) (T : Finset (Fin N)) (j : Fin T.card) :
    AEMeasurable (groupSources X T j) P := by
  rw [groupSources_def]
  exact hX (groupNodeIndex T j)

private def groupCoordBlockEquiv {N : ℕ} (α : Fin N → Type*) [∀ m, MeasurableSpace (α m)]
    (T : Finset (Fin N)) :
    (∀ j : Fin T.card, α (groupNodeIndex T j)) ≃ᵐ (∀ m : ↥T, α m.1) where
  toEquiv :=
    { toFun := fun f m ↦
        cast (congrArg α (congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply m)))
          (f ((T.orderIsoOfFin rfl).symm m))
      invFun := fun g j ↦ g ⟨groupNodeIndex T j, groupNodeIndex_mem T j⟩
      left_inv := fun f ↦ by
        ext j
        exact cast_comp_pi_apply (groupNodeIndex T) f ((T.orderIsoOfFin rfl).symm_apply_apply j)
      right_inv := fun g ↦ by
        ext ⟨m, hm⟩
        exact cast_sub_apply g _ hm
          (congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply ⟨m, hm⟩)) }
  measurable_toFun := measurable_pi_iff.mpr fun m ↦
    (measurable_cast_eq
      (congrArg Subtype.val ((T.orderIsoOfFin rfl).apply_symm_apply m))).comp
      (measurable_pi_apply ((T.orderIsoOfFin rfl).symm m))
  measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

private def groupPrefixEquiv {N : ℕ} (α : Fin N → Type*) [∀ m, MeasurableSpace (α m)]
    (T : Finset (Fin N)) (j : Fin T.card) :
    (∀ x : ↥((Finset.Iio j).image (groupNodeIndex T)), α x.1) ≃ᵐ
      (∀ r : ↥(Finset.Iio j), α (groupNodeIndex T r.1)) where
  toEquiv :=
    { toFun := fun f r ↦
        f ⟨groupNodeIndex T r.1, Finset.mem_image_of_mem (groupNodeIndex T) r.2⟩
      invFun := fun g x ↦
        cast (congrArg α (Finset.mem_image.mp x.2).choose_spec.2)
          (g ⟨(Finset.mem_image.mp x.2).choose, (Finset.mem_image.mp x.2).choose_spec.1⟩)
      left_inv := fun f ↦ by
        ext ⟨x, hx⟩
        exact cast_sub_apply f
          (Finset.mem_image_of_mem (groupNodeIndex T) (Finset.mem_image.mp hx).choose_spec.1) hx
          (Finset.mem_image.mp hx).choose_spec.2
      right_inv := fun g ↦ by
        ext ⟨r, hr⟩
        exact cast_comp_sub_apply (groupNodeIndex T) g
          (Finset.mem_image.mp
            (Finset.mem_image_of_mem (groupNodeIndex T) hr)).choose_spec.1
          hr
          ((groupNodeIndex_strictMono T).injective
            (Finset.mem_image.mp
              (Finset.mem_image_of_mem (groupNodeIndex T) hr)).choose_spec.2) }
  measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun x ↦
    (measurable_cast_eq (Finset.mem_image.mp x.2).choose_spec.2).comp
      (measurable_pi_apply (⟨(Finset.mem_image.mp x.2).choose,
        (Finset.mem_image.mp x.2).choose_spec.1⟩ : ↥(Finset.Iio j)))

private lemma condEntropyRVReal_groupSources_Iio {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    [∀ m, MeasurableSingletonClass (α m)] (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω)
    (hX : ∀ m, AEMeasurable (X m) P) (T : Finset (Fin N)) (j : Fin T.card) :
    condEntropyRVReal (groupSources X T j) (coordBlock (groupSources X T) (Finset.Iio j)) P =
      condEntropyRVReal (X (groupNodeIndex T j))
        (coordBlock X (T ∩ Finset.Iio (groupNodeIndex T j))) P := by
  have hcomp : (groupPrefixEquiv α T j) ∘
      coordBlock X ((Finset.Iio j).image (groupNodeIndex T)) =
      coordBlock (groupSources X T) (Finset.Iio j) := by
    funext ω ⟨r, hr⟩
    simp [groupPrefixEquiv, coordBlock_apply, groupSources_apply]
  rw [← hcomp, condEntropyRVReal_comp_equiv_right (groupPrefixEquiv α T j)
    (aemeasurable_groupSources hX T j) (aemeasurable_coordBlock hX _)]
  rw [groupSources_def]
  exact condEntropyRVReal_coordBlock_congr X P (hX (groupNodeIndex T j)) hX
    (image_groupNodeIndex_Iio T j)

/-- Joint Shannon entropy of the ordered group tuple `groupSources X T` equals the joint Shannon
entropy of `coordBlock X T`. -/
theorem shannonEntropyRVReal_groupSources_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    [∀ m, MeasurableSingletonClass (α m)] (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω)
    (hX : ∀ m, AEMeasurable (X m) P) (T : Finset (Fin N)) :
    shannonEntropyRVReal (fun ω (j : Fin T.card) ↦ groupSources X T j ω) P =
      shannonEntropyRVReal (coordBlock X T) P := by
  have hcomp : (groupCoordBlockEquiv α T).symm ∘ coordBlock X T =
      fun ω (j : Fin T.card) ↦ groupSources X T j ω := by
    funext ω j
    change coordBlock X T ω ⟨groupNodeIndex T j, groupNodeIndex_mem T j⟩ = groupSources X T j ω
    rw [coordBlock_apply, groupSources_apply]
  rw [← hcomp]
  exact shannonEntropyRVReal_comp_equiv (groupCoordBlockEquiv α T).symm
    (aemeasurable_coordBlock hX T)

/-- A family of subsets `T : Fin k → Finset (Fin N)` forms a *disjoint grouping* of the sources
`X` under `P` if every `T i` is nonempty, the subsets are pairwise disjoint, their union covers
all `N` nodes, and the restricted source blocks `coordBlock X (T i)` are mutually independent. -/
def IsDisjointGrouping {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*}
    [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω)
    (T : Fin k → Finset (Fin N)) : Prop :=
  (∀ i : Fin k, (T i).Nonempty) ∧
    Pairwise (Disjoint on T) ∧
    Finset.univ.biUnion T = Finset.univ ∧
    iIndepFun (fun i : Fin k ↦ coordBlock X (T i)) P

/-- Definitional unfolding of `IsDisjointGrouping`. -/
lemma isDisjointGrouping_def {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*}
    [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω)
    (T : Fin k → Finset (Fin N)) :
    IsDisjointGrouping X P T =
      ((∀ i : Fin k, (T i).Nonempty) ∧
        Pairwise (Disjoint on T) ∧
        Finset.univ.biUnion T = Finset.univ ∧
        iIndepFun (fun i : Fin k ↦ coordBlock X (T i)) P) := by rfl

/-- Characterization of `IsDisjointGrouping`. -/
@[simp, grind =] theorem isDisjointGrouping_iff {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m)
    (P : Measure Ω) (T : Fin k → Finset (Fin N)) :
    IsDisjointGrouping X P T ↔
      (∀ i : Fin k, (T i).Nonempty) ∧
        Pairwise (Disjoint on T) ∧
        Finset.univ.biUnion T = Finset.univ ∧
        iIndepFun (fun i : Fin k ↦ coordBlock X (T i)) P := by
  rw [isDisjointGrouping_def]

/-- Nonemptiness of each group extracted from `IsDisjointGrouping`. -/
theorem IsDisjointGrouping.nonempty {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, MeasurableSpace (α m)] {X : ∀ m : Fin N, Ω → α m}
    {P : Measure Ω} {T : Fin k → Finset (Fin N)} (hG : IsDisjointGrouping X P T) :
    ∀ i : Fin k, (T i).Nonempty := by
  rw [isDisjointGrouping_iff] at hG
  exact hG.1

/-- Pairwise disjointness extracted from `IsDisjointGrouping`. -/
theorem IsDisjointGrouping.pairwise_disjoint {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, MeasurableSpace (α m)] {X : ∀ m : Fin N, Ω → α m}
    {P : Measure Ω} {T : Fin k → Finset (Fin N)} (hG : IsDisjointGrouping X P T) :
    Pairwise (Disjoint on T) := by
  rw [isDisjointGrouping_iff] at hG
  exact hG.2.1

/-- Covering property extracted from `IsDisjointGrouping`. -/
theorem IsDisjointGrouping.biUnion_eq {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, MeasurableSpace (α m)] {X : ∀ m : Fin N, Ω → α m}
    {P : Measure Ω} {T : Fin k → Finset (Fin N)} (hG : IsDisjointGrouping X P T) :
    Finset.univ.biUnion T = Finset.univ := by
  rw [isDisjointGrouping_iff] at hG
  exact hG.2.2.1

/-- Mutual independence of group blocks extracted from `IsDisjointGrouping`. -/
theorem IsDisjointGrouping.iIndepFun {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, MeasurableSpace (α m)] {X : ∀ m : Fin N, Ω → α m}
    {P : Measure Ω} {T : Fin k → Finset (Fin N)} (hG : IsDisjointGrouping X P T) :
    iIndepFun (fun i : Fin k ↦ coordBlock X (T i)) P := by
  rw [isDisjointGrouping_iff] at hG
  exact hG.2.2.2

/-- Total rate bound $\sum_{i=1}^k \left(H_{P,\mathbb{R}}(X_{i,1}) + \sum_{j=2}^{|T_i|}
H_{P,\mathbb{R}}(X_{i,j} \mid X_{i,j-1}, \dots, X_{i,1})\right)$ for a disjoint grouping `T`. -/
def disjointTotalRateBound {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*}
    [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m)
    (P : Measure Ω) (T : Fin k → Finset (Fin N)) (hT : ∀ i : Fin k, (T i).Nonempty) : ℝ :=
  ∑ i : Fin k,
    (shannonEntropyRVReal (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P +
      ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
        condEntropyRVReal (groupSources X (T i) j)
          (coordBlock (groupSources X (T i)) (Finset.Iio j)) P)

/-- Definitional unfolding of `disjointTotalRateBound`. -/
lemma disjointTotalRateBound_def {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*}
    [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m)
    (P : Measure Ω) (T : Fin k → Finset (Fin N)) (hT : ∀ i : Fin k, (T i).Nonempty) :
    disjointTotalRateBound X P T hT =
      ∑ i : Fin k,
        (shannonEntropyRVReal (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P +
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVReal (groupSources X (T i) j)
              (coordBlock (groupSources X (T i)) (Finset.Iio j)) P) := by rfl

/-- Evaluation of `disjointTotalRateBound`. -/
@[simp, grind =] theorem disjointTotalRateBound_apply {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    disjointTotalRateBound X P T hT =
      ∑ i : Fin k,
        (shannonEntropyRVReal (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P +
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVReal (groupSources X (T i) j)
              (coordBlock (groupSources X (T i)) (Finset.Iio j)) P) := by rfl

/-- Rewriting `disjointTotalRateBound` as the sum of group joint Shannon entropies. -/
theorem disjointTotalRateBound_eq_sum_coordBlock {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)]
    [∀ m, MeasurableSpace (α m)] [∀ m, MeasurableSingletonClass (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ m, AEMeasurable (X m) P) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    disjointTotalRateBound X P T hT = ∑ i : Fin k, shannonEntropyRVReal (coordBlock X (T i)) P := by
  rw [disjointTotalRateBound_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : NeZero (T i).card := ⟨Nat.ne_of_gt ((T i).card_pos.mpr (hT i))⟩
  have hchain :
      shannonEntropyRVReal (groupSources X (T i) 0) P +
        ∑ j ∈ Finset.univ.erase (0 : Fin (T i).card),
          condEntropyRVReal (groupSources X (T i) j)
            (coordBlock (groupSources X (T i)) (Finset.Iio j)) P =
        shannonEntropyRVReal (fun ω (j : Fin (T i).card) ↦ groupSources X (T i) j ω) P :=
    (shannonEntropyRVReal_eq_add_sum_erase_zero (groupSources X (T i)) P
      (aemeasurable_groupSources hX (T i))).symm
  rw [show (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card) = 0 from rfl, hchain]
  exact shannonEntropyRVReal_groupSources_eq X P hX (T i)

/-- Under `IsDisjointGrouping X P T`, `disjointTotalRateBound X P T hG.nonempty` equals the joint
Shannon entropy $H_{P,\mathbb{R}}(X_0, \dots, X_{N-1})$. -/
theorem disjointTotalRateBound_eq_shannonEntropyRVReal {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)]
    [∀ m, MeasurableSpace (α m)] [∀ m, MeasurableSingletonClass (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ m, Measurable (X m)) (T : Fin k → Finset (Fin N))
    (hG : IsDisjointGrouping X P T) :
    disjointTotalRateBound X P T hG.nonempty = shannonEntropyRVReal (fun ω m ↦ X m ω) P := by
  rw [disjointTotalRateBound_eq_sum_coordBlock X P (fun m ↦ (hX m).aemeasurable) T hG.nonempty]
  exact (shannonEntropyRVReal_eq_sum_of_iIndepFun hX T
    hG.pairwise_disjoint hG.biUnion_eq hG.iIndepFun).symm

/-- Disjoint node grouping total rate bound: under `IsDisjointGrouping X P T`, every Slepian–Wolf
admissible rate tuple `R` satisfies `disjointTotalRateBound X P T hG.nonempty ≤ totalRate R`. -/
theorem disjointTotalRateBound_le_totalRate {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} [NeZero N] {α : Fin N → Type*} [∀ m, Fintype (α m)]
    [∀ m, MeasurableSpace (α m)] [∀ m, MeasurableSingletonClass (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ m, Measurable (X m)) (T : Fin k → Finset (Fin N))
    (hG : IsDisjointGrouping X P T) (R : Fin N → ℝ) (hR : IsSlepianWolfAdmissible X P R) :
    disjointTotalRateBound X P T hG.nonempty ≤ totalRate R := by
  rw [disjointTotalRateBound_eq_shannonEntropyRVReal X P hX T hG]
  exact shannonEntropyRVReal_le_totalRate_of_isSlepianWolfAdmissible X P
    (fun m ↦ (hX m).aemeasurable) R hR

/-- Corner-point rate tuple associated with a covering family of node groups `T`. -/
def disjointCornerPoint {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*}
    [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m)
    (P : Measure Ω) (T : Fin k → Finset (Fin N)) (hcov : Finset.univ.biUnion T = Finset.univ)
    (m : Fin N) : ℝ :=
  condEntropyRVReal (X m)
    (coordBlock X
      (T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩ Finset.Iio m)) P

/-- Definitional unfolding of `disjointCornerPoint`. -/
lemma disjointCornerPoint_def {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*}
    [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m)
    (P : Measure Ω) (T : Fin k → Finset (Fin N)) (hcov : Finset.univ.biUnion T = Finset.univ)
    (m : Fin N) :
    disjointCornerPoint X P T hcov m =
      condEntropyRVReal (X m)
        (coordBlock X
          (T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩ Finset.Iio m)) P := by
  rfl

/-- Coordinate evaluation of `disjointCornerPoint`. -/
@[simp, grind =] theorem disjointCornerPoint_apply {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hcov : Finset.univ.biUnion T = Finset.univ) (m : Fin N) :
    disjointCornerPoint X P T hcov m =
      condEntropyRVReal (X m)
        (coordBlock X
          (T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩ Finset.Iio m)) P := by
  rfl

/-- Total encoding rate of `disjointCornerPoint X P T hcov` equals
`disjointTotalRateBound X P T hT`. -/
theorem totalRate_disjointCornerPoint {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    [∀ m, MeasurableSingletonClass (α m)] (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ m, AEMeasurable (X m) P)
    (T : Fin k → Finset (Fin N)) (hT : ∀ i : Fin k, (T i).Nonempty)
    (hdisj : Pairwise (Disjoint on T)) (hcov : Finset.univ.biUnion T = Finset.univ) :
    totalRate (disjointCornerPoint X P T hcov) = disjointTotalRateBound X P T hT := by
  rw [totalRate_apply, ← hcov,
    Finset.sum_biUnion fun i _ j _ hij ↦ hdisj hij, disjointTotalRateBound_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgroup : ∀ m ∈ T i,
      disjointCornerPoint X P T hcov m =
        condEntropyRVReal (X m) (coordBlock X (T i ∩ Finset.Iio m)) P := fun m hm ↦ by
    rw [disjointCornerPoint_apply]
    have hchoose : (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne)
        (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose_spec.2 hm
    rw [hchoose]
  rw [Finset.sum_congr rfl hgroup]
  conv_lhs => arg 1; rw [← image_groupNodeIndex_univ (T i)]
  rw [Finset.sum_image fun a _ b _ hab ↦ (groupNodeIndex_strictMono (T i)).injective hab]
  let j₀ : Fin (T i).card := ⟨0, (T i).card_pos.mpr (hT i)⟩
  rw [← Finset.add_sum_erase Finset.univ
    (fun j : Fin (T i).card ↦
      condEntropyRVReal (X (groupNodeIndex (T i) j))
        (coordBlock X (T i ∩ Finset.Iio (groupNodeIndex (T i) j))) P)
    (Finset.mem_univ j₀)]
  congr 1
  · rw [← condEntropyRVReal_groupSources_Iio X P hX (T i) j₀]
    have hiio : Finset.Iio j₀ = ∅ := by ext r; simp [j₀, Fin.le_def]
    rw [condEntropyRVReal_coordBlock_congr (groupSources X (T i)) P
      (aemeasurable_groupSources hX (T i) j₀) (aemeasurable_groupSources hX (T i)) hiio]
    exact condEntropyRVReal_coordBlock_empty (groupSources X (T i))
      (aemeasurable_groupSources hX (T i) j₀)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (condEntropyRVReal_groupSources_Iio X P hX (T i) j).symm

/-- For any covering family `T : Fin k → Finset (Fin N)`, `disjointCornerPoint X P T hcov` is
Slepian–Wolf admissible. -/
theorem isSlepianWolfAdmissible_disjointCornerPoint {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    [∀ m, MeasurableSingletonClass (α m)] (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ m, AEMeasurable (X m) P)
    (T : Fin k → Finset (Fin N)) (hcov : Finset.univ.biUnion T = Finset.univ) :
    IsSlepianWolfAdmissible X P (disjointCornerPoint X P T hcov) := by
  refine isSlepianWolfAdmissible_of_subset_prefix_le X P hX
    (fun m ↦ T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩ Finset.Iio m)
    (fun _ ↦ Finset.inter_subset_right) (disjointCornerPoint X P T hcov) fun m ↦ ?_
  rw [disjointCornerPoint_apply]

/-- For any pairwise disjoint cover `T : Fin k → Finset (Fin N)` of `Finset.univ` by nonempty
sets `hT`, any total rate `R_T ≥ disjointTotalRateBound X P T hT` is realized by an admissible
Slepian–Wolf rate tuple. -/
theorem exists_isSlepianWolfAdmissible_of_disjointTotalRateBound_le {Ω : Type*}
    [MeasurableSpace Ω] {N k : ℕ} [NeZero N] {α : Fin N → Type*} [∀ m, Fintype (α m)]
    [∀ m, MeasurableSpace (α m)] [∀ m, MeasurableSingletonClass (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ m, AEMeasurable (X m) P) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) (hdisj : Pairwise (Disjoint on T))
    (hcov : Finset.univ.biUnion T = Finset.univ) (R_T : ℝ)
    (hRT : disjointTotalRateBound X P T hT ≤ R_T) :
    ∃ R : Fin N → ℝ, IsSlepianWolfAdmissible X P R ∧ totalRate R = R_T := by
  let S : Fin N → Finset (Fin N) := fun m ↦
    T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩ Finset.Iio m
  have hS : ∀ m, S m ⊆ Finset.Iio m := fun _ ↦ Finset.inter_subset_right
  have hB : shannonEntropyRVReal (X 0) P +
      ∑ m ∈ Finset.univ.erase (0 : Fin N), condEntropyRVReal (X m) (coordBlock X (S m)) P =
      disjointTotalRateBound X P T hT := by
    rw [← totalRate_disjointCornerPoint X P hX T hT hdisj hcov, totalRate_apply,
      ← Finset.add_sum_erase Finset.univ (disjointCornerPoint X P T hcov)
        (Finset.mem_univ (0 : Fin N))]
    congr 1
    · rw [disjointCornerPoint_apply]
      have hS0 :
          T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ (0 : Fin N))).choose ∩
            Finset.Iio (0 : Fin N) = ∅ := by
        ext r; simp
      rw [condEntropyRVReal_coordBlock_congr X P (hX 0) hX hS0]
      exact (condEntropyRVReal_coordBlock_empty X (hX 0)).symm
  exact exists_isSlepianWolfAdmissible_of_subset_prefix_bound_le X P hX S hS R_T (hB ▸ hRT)

end Papers.arxiv_2104_09925

end

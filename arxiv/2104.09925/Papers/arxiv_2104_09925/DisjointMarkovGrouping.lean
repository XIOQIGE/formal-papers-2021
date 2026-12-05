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

public import Papers.arxiv_2104_09925.DisjointGrouping

/-!
# Disjoint Markov Node Groupings and Rate Bound

Formalization of Lemma 2 (``) in Section V
(``) of Rosen, Abu-Mahfouz, and Cheng (`arXiv:2104.09925v1`): disjoint
Markov node groupings (`IsDisjointMarkovGrouping`), the repaired additive disjoint Markov total
rate bound (`disjointMarkovTotalRateBound`), corner-point achievability
(`disjointMarkovCornerPoint`), and a concrete four-node, two-group correlated witness.

## Main declarations

- `Papers.arxiv_2104_09925.IsDisjointMarkovGrouping`,
  `Papers.arxiv_2104_09925.disjointMarkovTotalRateBound`,
  `Papers.arxiv_2104_09925.disjointMarkovTotalRateBound_eq_shannonEntropyRVReal`,
  `Papers.arxiv_2104_09925.disjointMarkovTotalRateBound_le_totalRate`,
  `Papers.arxiv_2104_09925.disjointMarkovCornerPoint`,
  `Papers.arxiv_2104_09925.totalRate_disjointMarkovCornerPoint`,
  `Papers.arxiv_2104_09925.isSlepianWolfAdmissible_disjointMarkovCornerPoint`,
  `Papers.arxiv_2104_09925.exists_isSlepianWolfAdmissible_of_disjointMarkovTotalRateBound_le`,
  `Papers.arxiv_2104_09925.exists_nontrivial_disjointMarkovGrouping_witness`.

## Source correspondence

In `bounds_paper.tex` (`arXiv:2104.09925v1`), Section V
(``):
- Lemma 2 (``):
  `IsDisjointMarkovGrouping`, `disjointMarkovTotalRateBound`,
  `disjointMarkovTotalRateBound_eq_shannonEntropyRVReal`,
  `disjointMarkovTotalRateBound_le_totalRate`, `disjointMarkovCornerPoint`,
  `totalRate_disjointMarkovCornerPoint`, `isSlepianWolfAdmissible_disjointMarkovCornerPoint`,
  `exists_isSlepianWolfAdmissible_of_disjointMarkovTotalRateBound_le`,
  `exists_nontrivial_disjointMarkovGrouping_witness`.

## Formalization Notes

Lemma 2 (``) in `arXiv:2104.09925v1` omitted the `+` operator
between $H(X_{i,1})$ and $\sum_{j=2}^{|T_i|}$ in its displayed equation despite reducing each
group sum via Lemma 1 (``), and is formalized here in its repaired
additive form; see `Papers/arxiv_2104_09925/ErrataCounterexamples.lean` and
`README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Function
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2104_09925

/-! ### Disjoint Markov node grouping and repaired Lemma 2 -/

/-- A family `T : Fin k → Finset (Fin N)` forms a *disjoint Markov grouping* of `X` under `P`
if it is a disjoint grouping and the ordered sequence `groupSources X (T i)` within each group
forms a discrete Markov chain. -/
def IsDisjointMarkovGrouping {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*}
    [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω)
    (T : Fin k → Finset (Fin N)) : Prop :=
  IsDisjointGrouping X P T ∧ ∀ i : Fin k, IsDiscreteMarkovChain (groupSources X (T i)) P

/-- Definitional unfolding of `IsDisjointMarkovGrouping`. -/
lemma isDisjointMarkovGrouping_def {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*}
    [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω)
    (T : Fin k → Finset (Fin N)) :
    IsDisjointMarkovGrouping X P T =
      (IsDisjointGrouping X P T ∧ ∀ i : Fin k, IsDiscreteMarkovChain (groupSources X (T i)) P) :=
  by rfl

/-- Characterization of `IsDisjointMarkovGrouping`. -/
@[simp, grind =] theorem isDisjointMarkovGrouping_iff {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m)
    (P : Measure Ω) (T : Fin k → Finset (Fin N)) :
    IsDisjointMarkovGrouping X P T ↔
      IsDisjointGrouping X P T ∧ ∀ i : Fin k, IsDiscreteMarkovChain (groupSources X (T i)) P := by
  rw [isDisjointMarkovGrouping_def]

/-- Extract the underlying `IsDisjointGrouping` from `IsDisjointMarkovGrouping`. -/
theorem IsDisjointMarkovGrouping.isDisjointGrouping {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, MeasurableSpace (α m)] {X : ∀ m : Fin N, Ω → α m}
    {P : Measure Ω} {T : Fin k → Finset (Fin N)} (hGM : IsDisjointMarkovGrouping X P T) :
    IsDisjointGrouping X P T := by
  rw [isDisjointMarkovGrouping_iff] at hGM
  exact hGM.1

/-- Extract the per-group Markov property from `IsDisjointMarkovGrouping`. -/
theorem IsDisjointMarkovGrouping.markov {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, MeasurableSpace (α m)] {X : ∀ m : Fin N, Ω → α m}
    {P : Measure Ω} {T : Fin k → Finset (Fin N)} (hGM : IsDisjointMarkovGrouping X P T) :
    ∀ i : Fin k, IsDiscreteMarkovChain (groupSources X (T i)) P := by
  rw [isDisjointMarkovGrouping_iff] at hGM
  exact hGM.2

/-- Total rate bound $\sum_{i=1}^k \left(H_{P,\mathbb{R}}(X_{i,1}) + \sum_{j=2}^{|T_i|}
H_{P,\mathbb{R}}(X_{i,j} \mid X_{i,j-1})\right)$ for a disjoint Markov node grouping `T`. -/
def disjointMarkovTotalRateBound {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*}
    [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m)
    (P : Measure Ω) (T : Fin k → Finset (Fin N)) (hT : ∀ i : Fin k, (T i).Nonempty) : ℝ :=
  ∑ i : Fin k,
    (shannonEntropyRVReal (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P +
      ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
        condEntropyRVReal (groupSources X (T i) j)
          (groupSources X (T i) ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P)

/-- Definitional unfolding of `disjointMarkovTotalRateBound`. -/
lemma disjointMarkovTotalRateBound_def {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    disjointMarkovTotalRateBound X P T hT =
      ∑ i : Fin k,
        (shannonEntropyRVReal (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P +
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVReal (groupSources X (T i) j)
              (groupSources X (T i)
                ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P) := by rfl

/-- Evaluation of `disjointMarkovTotalRateBound`. -/
@[simp, grind =] theorem disjointMarkovTotalRateBound_apply {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    disjointMarkovTotalRateBound X P T hT =
      ∑ i : Fin k,
        (shannonEntropyRVReal (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P +
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVReal (groupSources X (T i) j)
              (groupSources X (T i)
                ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P) := by rfl

private lemma disjointTotalRateBound_le_disjointMarkovTotalRateBound {Ω : Type*}
    [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)]
    [∀ m, MeasurableSpace (α m)] [∀ m, MeasurableSingletonClass (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ m, AEMeasurable (X m) P) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    disjointTotalRateBound X P T hT ≤ disjointMarkovTotalRateBound X P T hT := by
  rw [disjointTotalRateBound_apply, disjointMarkovTotalRateBound_apply]
  refine Finset.sum_le_sum fun i _ ↦ add_le_add le_rfl (Finset.sum_le_sum fun j hj ↦ ?_)
  let jPrev : Fin (T i).card := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩
  have hj_ne : j ≠ ⟨0, (T i).card_pos.mpr (hT i)⟩ := Finset.ne_of_mem_erase hj
  have hj_pos : 0 < j.val := Nat.pos_of_ne_zero fun h0 ↦ hj_ne (Fin.ext h0)
  have hsub : ({jPrev} : Finset (Fin (T i).card)) ⊆ Finset.Iio j :=
    Finset.singleton_subset_iff.mpr
      (Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Nat.sub_lt hj_pos one_pos)))
  calc
    condEntropyRVReal (groupSources X (T i) j)
        (coordBlock (groupSources X (T i)) (Finset.Iio j)) P
      ≤ condEntropyRVReal (groupSources X (T i) j)
          (coordBlock (groupSources X (T i)) {jPrev}) P :=
          condEntropyRVReal_coordBlock_mono_right (aemeasurable_groupSources hX (T i) j)
            (aemeasurable_groupSources hX (T i)) hsub
    _ = condEntropyRVReal (groupSources X (T i) j) (groupSources X (T i) jPrev) P :=
          condEntropyRVReal_coordBlock_singleton (groupSources X (T i)) jPrev
            (aemeasurable_groupSources hX (T i) j) (aemeasurable_groupSources hX (T i) jPrev)

/-- Under `IsDisjointMarkovGrouping X P T`, `disjointMarkovTotalRateBound` equals
the joint Shannon entropy $H_{P,\mathbb{R}}(X_0, \dots, X_{N-1})$. -/
theorem disjointMarkovTotalRateBound_eq_shannonEntropyRVReal {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)]
    [∀ m, MeasurableSpace (α m)] [∀ m, MeasurableSingletonClass (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ m, Measurable (X m)) (T : Fin k → Finset (Fin N))
    (hGM : IsDisjointMarkovGrouping X P T) :
    disjointMarkovTotalRateBound X P T hGM.isDisjointGrouping.nonempty =
      shannonEntropyRVReal (fun ω m ↦ X m ω) P := by
  have hsum :
      disjointMarkovTotalRateBound X P T hGM.isDisjointGrouping.nonempty =
        ∑ i : Fin k, shannonEntropyRVReal (coordBlock X (T i)) P := by
    rw [disjointMarkovTotalRateBound_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : NeZero (T i).card :=
      ⟨Nat.ne_of_gt ((T i).card_pos.mpr (hGM.isDisjointGrouping.nonempty i))⟩
    have hmc := (shannonEntropyRVReal_eq_of_isDiscreteMarkovChain_erase_zero
      (measurable_groupSources hX (T i)) (hGM.markov i)).symm
    rw [show (⟨0, (T i).card_pos.mpr (hGM.isDisjointGrouping.nonempty i)⟩ : Fin (T i).card) = 0
      from rfl, hmc]
    exact shannonEntropyRVReal_groupSources_eq X P (fun m ↦ (hX m).aemeasurable) (T i)
  rw [hsum, ← disjointTotalRateBound_eq_sum_coordBlock X P
    (fun m ↦ (hX m).aemeasurable) T hGM.isDisjointGrouping.nonempty]
  exact disjointTotalRateBound_eq_shannonEntropyRVReal X P hX T hGM.isDisjointGrouping

/-- Disjoint Markov node grouping total rate bound: under `IsDisjointMarkovGrouping X P T`,
every Slepian–Wolf admissible rate tuple `R` satisfies
`disjointMarkovTotalRateBound X P T hGM.isDisjointGrouping.nonempty ≤ totalRate R`. -/
theorem disjointMarkovTotalRateBound_le_totalRate {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} [NeZero N] {α : Fin N → Type*} [∀ m, Fintype (α m)]
    [∀ m, MeasurableSpace (α m)] [∀ m, MeasurableSingletonClass (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ m, Measurable (X m)) (T : Fin k → Finset (Fin N))
    (hGM : IsDisjointMarkovGrouping X P T) (R : Fin N → ℝ)
    (hR : IsSlepianWolfAdmissible X P R) :
    disjointMarkovTotalRateBound X P T hGM.isDisjointGrouping.nonempty ≤ totalRate R := by
  rw [disjointMarkovTotalRateBound_eq_shannonEntropyRVReal X P hX T hGM]
  exact shannonEntropyRVReal_le_totalRate_of_isSlepianWolfAdmissible X P
    (fun m ↦ (hX m).aemeasurable) R hR

/-- Immediate-predecessor subset `{prev}` inside the group containing `m` when `(T i ∩ Iio m)` is
nonempty, and `∅` otherwise. -/
private def disjointMarkovPredSet {N k : ℕ} (T : Fin k → Finset (Fin N))
    (hcov : Finset.univ.biUnion T = Finset.univ) (m : Fin N) : Finset (Fin N) :=
  let S := T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩ Finset.Iio m
  if h : S.Nonempty then {S.max' h} else ∅

private lemma disjointMarkovPredSet_subset_Iio {N k : ℕ} (T : Fin k → Finset (Fin N))
    (hcov : Finset.univ.biUnion T = Finset.univ) (m : Fin N) :
    disjointMarkovPredSet T hcov m ⊆ Finset.Iio m := by
  dsimp only [disjointMarkovPredSet]
  split_ifs with h
  · exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp (Finset.max'_mem _ h)).2
  · exact Finset.empty_subset _

/-- Corner-point rate tuple associated with the immediate-predecessor Markov bound on a covering
family of node groups `T`. -/
def disjointMarkovCornerPoint {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*}
    [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m)
    (P : Measure Ω) (T : Fin k → Finset (Fin N)) (hcov : Finset.univ.biUnion T = Finset.univ)
    (m : Fin N) : ℝ :=
  if h : (T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩ Finset.Iio m).Nonempty
  then condEntropyRVReal (X m) (X ((T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩
    Finset.Iio m).max' h)) P
  else shannonEntropyRVReal (X m) P

/-- Definitional unfolding of `disjointMarkovCornerPoint`. -/
lemma disjointMarkovCornerPoint_def {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*}
    [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m)
    (P : Measure Ω) (T : Fin k → Finset (Fin N)) (hcov : Finset.univ.biUnion T = Finset.univ)
    (m : Fin N) :
    disjointMarkovCornerPoint X P T hcov m =
      if h : (T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩
        Finset.Iio m).Nonempty
      then condEntropyRVReal (X m) (X ((T (Finset.mem_biUnion.mp
        (hcov ▸ Finset.mem_univ m)).choose ∩ Finset.Iio m).max' h)) P
      else shannonEntropyRVReal (X m) P := by rfl

/-- Coordinate evaluation of `disjointMarkovCornerPoint`. -/
@[simp, grind =] theorem disjointMarkovCornerPoint_apply {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hcov : Finset.univ.biUnion T = Finset.univ) (m : Fin N) :
    disjointMarkovCornerPoint X P T hcov m =
      if h : (T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩
        Finset.Iio m).Nonempty
      then condEntropyRVReal (X m) (X ((T (Finset.mem_biUnion.mp
        (hcov ▸ Finset.mem_univ m)).choose ∩ Finset.Iio m).max' h)) P
      else shannonEntropyRVReal (X m) P := by rfl

private lemma disjointMarkovCornerPoint_eq_condEntropy_predSet {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    [∀ m, MeasurableSingletonClass (α m)] (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ m, AEMeasurable (X m) P)
    (T : Fin k → Finset (Fin N)) (hcov : Finset.univ.biUnion T = Finset.univ) (m : Fin N) :
    condEntropyRVReal (X m) (coordBlock X (disjointMarkovPredSet T hcov m)) P =
      disjointMarkovCornerPoint X P T hcov m := by
  rw [disjointMarkovCornerPoint_apply]
  set S := T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩ Finset.Iio m
  by_cases h : S.Nonempty
  · have hpred : disjointMarkovPredSet T hcov m = {S.max' h} := by
      dsimp only [disjointMarkovPredSet]
      change (if h' : S.Nonempty then {S.max' h'} else (∅ : Finset (Fin N))) = {S.max' h}
      simp only [h, ↓reduceDIte]
    rw [condEntropyRVReal_coordBlock_congr X P (hX m) hX hpred,
      condEntropyRVReal_coordBlock_singleton X (S.max' h) (hX m) (hX (S.max' h))]
    simp only [h, ↓reduceDIte]
  · have hpred : disjointMarkovPredSet T hcov m = ∅ := by
      dsimp only [disjointMarkovPredSet]
      change (if h' : S.Nonempty then {S.max' h'} else (∅ : Finset (Fin N))) = ∅
      simp only [h, ↓reduceDIte]
    rw [condEntropyRVReal_coordBlock_congr X P (hX m) hX hpred,
      condEntropyRVReal_coordBlock_empty X (hX m)]
    simp only [h, ↓reduceDIte]

/-- Unconditional Slepian–Wolf admissibility of `disjointMarkovCornerPoint X P T hcov`. -/
theorem isSlepianWolfAdmissible_disjointMarkovCornerPoint {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    [∀ m, MeasurableSingletonClass (α m)] (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω)
    [IsProbabilityMeasure P] (hX : ∀ m, AEMeasurable (X m) P)
    (T : Fin k → Finset (Fin N)) (hcov : Finset.univ.biUnion T = Finset.univ) :
    IsSlepianWolfAdmissible X P (disjointMarkovCornerPoint X P T hcov) := by
  refine isSlepianWolfAdmissible_of_subset_prefix_le X P hX
    (disjointMarkovPredSet T hcov) (disjointMarkovPredSet_subset_Iio T hcov)
    (disjointMarkovCornerPoint X P T hcov) fun m ↦ ?_
  rw [disjointMarkovCornerPoint_eq_condEntropy_predSet X P hX T hcov m]

private lemma condEntropyRVReal_congr_idx {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) {a b c d : Fin N} (hac : a = c) (hbd : b = d) :
    condEntropyRVReal (X a) (X b) P = condEntropyRVReal (X c) (X d) P := by
  subst hac hbd
  rfl

/-- Total encoding rate of `disjointMarkovCornerPoint X P T hcov` equals
`disjointMarkovTotalRateBound X P T hT`. -/
theorem totalRate_disjointMarkovCornerPoint {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω)
    (T : Fin k → Finset (Fin N)) (hT : ∀ i : Fin k, (T i).Nonempty)
    (hdisj : Pairwise (Disjoint on T)) (hcov : Finset.univ.biUnion T = Finset.univ) :
    totalRate (disjointMarkovCornerPoint X P T hcov) = disjointMarkovTotalRateBound X P T hT := by
  rw [totalRate_apply, ← hcov,
    Finset.sum_biUnion fun i _ j _ hij ↦ hdisj hij, disjointMarkovTotalRateBound_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hgroup : ∀ j : Fin (T i).card,
      disjointMarkovCornerPoint X P T hcov (groupNodeIndex (T i) j) =
        if j.val = 0 then shannonEntropyRVReal (groupSources X (T i) j) P
        else condEntropyRVReal (groupSources X (T i) j)
          (groupSources X (T i) ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩)
          P := by
    intro j
    let m := groupNodeIndex (T i) j
    have hm : m ∈ T i := groupNodeIndex_mem (T i) j
    have hchoose : (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose = i := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne)
        (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose_spec.2 hm
    have hS_eq :
        T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩ Finset.Iio m =
          (Finset.Iio j).image (groupNodeIndex (T i)) := by
      rw [hchoose]
      exact (image_groupNodeIndex_Iio (T i) j).symm
    rw [disjointMarkovCornerPoint_apply]
    change (if h : (T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩
        Finset.Iio m).Nonempty
      then condEntropyRVReal (X m) (X ((T (Finset.mem_biUnion.mp
        (hcov ▸ Finset.mem_univ m)).choose ∩ Finset.Iio m).max' h)) P
      else shannonEntropyRVReal (X m) P) = _
    by_cases hj0 : j.val = 0
    · have hnot : ¬ (T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩
          Finset.Iio m).Nonempty := by
        rw [hS_eq]
        have hiio : Finset.Iio j = ∅ := by
          ext r; simp [Fin.lt_def, hj0]
        simp [hiio]
      simp only [hnot, ↓reduceDIte, hj0, ↓reduceIte]
      rw [groupSources_def (X := X) (T := T i) (j := j)]
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
      let jPrev : Fin (T i).card :=
        ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩
      have hne : (T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩
          Finset.Iio m).Nonempty := by
        rw [hS_eq]
        exact ⟨groupNodeIndex (T i) jPrev,
          Finset.mem_image_of_mem _
            (Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Nat.sub_lt hj_pos one_pos)))⟩
      have hmax :
          (T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩
            Finset.Iio m).max' hne = groupNodeIndex (T i) jPrev := by
        refine le_antisymm ?_ ?_
        · refine Finset.max'_le _ _ _ fun x hx ↦ ?_
          rw [hS_eq] at hx
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
          have hr_lt : r.val < j.val := Fin.lt_def.mp (Finset.mem_Iio.mp hr)
          have hr_le : r ≤ jPrev := Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hr_lt)
          exact (groupNodeIndex_strictMono (T i)).monotone hr_le
        · refine Finset.le_max' _ _ ?_
          rw [hS_eq]
          exact Finset.mem_image_of_mem _
            (Finset.mem_Iio.mpr (Fin.mk_lt_mk.mpr (Nat.sub_lt hj_pos one_pos)))
      have hmax' :
          ∀ h', (T (Finset.mem_biUnion.mp (hcov ▸ Finset.mem_univ m)).choose ∩
            Finset.Iio m).max' h' = groupNodeIndex (T i) jPrev := fun _ ↦ hmax
      simp only [hne, ↓reduceDIte, hj0, ↓reduceIte]
      rw [groupSources_def (X := X) (T := T i) (j := j),
        groupSources_def (X := X) (T := T i) (j := jPrev)]
      exact condEntropyRVReal_congr_idx X P rfl (hmax' _)
  conv_lhs => arg 1; rw [← image_groupNodeIndex_univ (T i)]
  rw [Finset.sum_image fun a _ b _ hab ↦ (groupNodeIndex_strictMono (T i)).injective hab]
  let j₀ : Fin (T i).card := ⟨0, (T i).card_pos.mpr (hT i)⟩
  rw [← Finset.add_sum_erase Finset.univ
    (fun j : Fin (T i).card ↦ disjointMarkovCornerPoint X P T hcov (groupNodeIndex (T i) j))
    (Finset.mem_univ j₀)]
  congr 1
  · rw [hgroup j₀]
    simp [j₀]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hgroup j]
    have hj_ne : j.val ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
    simp [hj_ne]

/-- Unconditional achievability of the disjoint Markov grouping bound: for any pairwise disjoint
cover `T : Fin k → Finset (Fin N)` of `Finset.univ` by nonempty sets `hT`, any total rate
`R_T ≥ disjointMarkovTotalRateBound X P T hT` is realized by an admissible Slepian–Wolf rate
tuple. -/
theorem exists_isSlepianWolfAdmissible_of_disjointMarkovTotalRateBound_le {Ω : Type*}
    [MeasurableSpace Ω] {N k : ℕ} [NeZero N] {α : Fin N → Type*} [∀ m, Fintype (α m)]
    [∀ m, MeasurableSpace (α m)] [∀ m, MeasurableSingletonClass (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ m, AEMeasurable (X m) P) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) (hdisj : Pairwise (Disjoint on T))
    (hcov : Finset.univ.biUnion T = Finset.univ) (R_T : ℝ)
    (hRT : disjointMarkovTotalRateBound X P T hT ≤ R_T) :
    ∃ R : Fin N → ℝ, IsSlepianWolfAdmissible X P R ∧ totalRate R = R_T :=
  exists_isSlepianWolfAdmissible_of_disjointTotalRateBound_le X P hX T hT hdisj hcov R_T
    ((disjointTotalRateBound_le_disjointMarkovTotalRateBound X P hX T hT).trans hRT)

/-! ### Four-node, two-group correlated witness for Lemma 2 -/

private def twoNodeCorrMeasureD : Measure (Fin 4) :=
  (PMF.uniformFintype (Fin 4)).toMeasure

private instance : IsProbabilityMeasure twoNodeCorrMeasureD :=
  PMF.toMeasure.isProbabilityMeasure _

private def twoNodeSrc0D : Fin 4 → Bool :=
  fun z ↦ decide (z.val < 2)

private def twoNodeSrc1D : Fin 4 → Bool :=
  fun z ↦ decide (z.val = 0)

private lemma twoNodeCorrMeasureD_singleton (z : Fin 4) :
    twoNodeCorrMeasureD {z} = (4 : ℝ≥0∞)⁻¹ := by
  rw [twoNodeCorrMeasureD, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
    PMF.uniformFintype_apply, Fintype.card_fin]
  norm_num

private lemma twoNodeCorrMeasureD_real_singleton (z : Fin 4) :
    twoNodeCorrMeasureD.real {z} = (4 : ℝ)⁻¹ := by
  rw [Measure.real, twoNodeCorrMeasureD_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private lemma condEntropyRVReal_twoNodeD_lt :
    condEntropyRVReal twoNodeSrc1D twoNodeSrc0D twoNodeCorrMeasureD <
      shannonEntropyRVReal twoNodeSrc1D twoNodeCorrMeasureD := by
  have hle : condEntropyRVReal twoNodeSrc1D twoNodeSrc0D twoNodeCorrMeasureD ≤
      shannonEntropyRVReal twoNodeSrc1D twoNodeCorrMeasureD :=
    condEntropyRVReal_le_shannonEntropyRVReal
      (Measurable.of_discrete : Measurable twoNodeSrc1D).aemeasurable
      (Measurable.of_discrete : Measurable twoNodeSrc0D).aemeasurable
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hind : twoNodeSrc1D ⟂ᵢ[twoNodeCorrMeasureD] twoNodeSrc0D :=
    (condEntropyRVReal_eq_shannonEntropyRVReal_iff
      (Measurable.of_discrete : Measurable twoNodeSrc1D).aemeasurable
      (Measurable.of_discrete : Measurable twoNodeSrc0D).aemeasurable).mp heq
  have hinter : twoNodeCorrMeasureD (twoNodeSrc1D ⁻¹' {true} ∩ twoNodeSrc0D ⁻¹' {false}) =
      twoNodeCorrMeasureD (twoNodeSrc1D ⁻¹' {true}) *
        twoNodeCorrMeasureD (twoNodeSrc0D ⁻¹' {false}) :=
    hind.meas_inter ⟨{true}, measurableSet_singleton true, rfl⟩
      ⟨{false}, measurableSet_singleton false, rfl⟩
  have h0 : twoNodeSrc1D ⁻¹' {true} ∩ twoNodeSrc0D ⁻¹' {false} = ∅ := by
    ext z; fin_cases z <;> simp [twoNodeSrc1D, twoNodeSrc0D]
  have h1 : twoNodeSrc1D ⁻¹' {true} = ({0} : Set (Fin 4)) := by
    ext z; fin_cases z <;> simp [twoNodeSrc1D]
  have h2 : twoNodeSrc0D ⁻¹' {false} = ({2} ∪ {3} : Set (Fin 4)) := by
    ext z; fin_cases z <;> simp [twoNodeSrc0D]
  rw [h0, measure_empty, h1, h2,
    measure_union (by simp) (measurableSet_singleton _),
    twoNodeCorrMeasureD_singleton, twoNodeCorrMeasureD_singleton, twoNodeCorrMeasureD_singleton]
    at hinter
  have hne : (4 : ℝ≥0∞)⁻¹ * ((4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹) ≠ 0 := by norm_num
  exact hne hinter.symm

private lemma condEntropyRVReal_twoNodeD_pos :
    0 < condEntropyRVReal twoNodeSrc1D twoNodeSrc0D twoNodeCorrMeasureD := by
  refine lt_of_le_of_ne (condEntropyRVReal_nonneg twoNodeSrc1D twoNodeSrc0D twoNodeCorrMeasureD)
    (Ne.symm fun hzero ↦ ?_)
  have hcond := (condEntropyRVReal_eq_zero_iff_measureReal
    (Measurable.of_discrete : Measurable twoNodeSrc1D).aemeasurable
    (Measurable.of_discrete : Measurable twoNodeSrc0D).aemeasurable).mp hzero true
  have hsrc0 : twoNodeSrc0D ⁻¹' {true} = ({0} ∪ {1} : Set (Fin 4)) := by
    ext z; fin_cases z <;> simp [twoNodeSrc0D]
  have hm0 : twoNodeCorrMeasureD.real (twoNodeSrc0D ⁻¹' {true}) = (2 : ℝ)⁻¹ := by
    rw [hsrc0, measureReal_union (by simp) (measurableSet_singleton _)
      (measure_ne_top twoNodeCorrMeasureD _) (measure_ne_top twoNodeCorrMeasureD _),
      twoNodeCorrMeasureD_real_singleton, twoNodeCorrMeasureD_real_singleton]
    norm_num
  obtain ⟨x, hx⟩ := hcond (by rw [hm0]; norm_num)
  rw [hm0] at hx
  cases x
  · have hfalse : twoNodeSrc1D ⁻¹' {false} ∩ twoNodeSrc0D ⁻¹' {true} = ({1} : Set (Fin 4)) := by
      ext z; fin_cases z <;> simp [twoNodeSrc1D, twoNodeSrc0D]
    rw [hfalse, twoNodeCorrMeasureD_real_singleton] at hx
    norm_num at hx
  · have htrue : twoNodeSrc1D ⁻¹' {true} ∩ twoNodeSrc0D ⁻¹' {true} = ({0} : Set (Fin 4)) := by
      ext z; fin_cases z <;> simp [twoNodeSrc1D, twoNodeSrc0D]
    rw [htrue, twoNodeCorrMeasureD_real_singleton] at hx
    norm_num at hx

private lemma iIndepFun_fin_two_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {β : Fin 2 → Type*} [∀ i, MeasurableSpace (β i)] {Y : ∀ i : Fin 2, Ω → β i}
    {P : Measure Ω} [IsProbabilityMeasure P] (h01 : Y 0 ⟂ᵢ[P] Y 1) :
    iIndepFun Y P := by
  rw [iIndepFun_iff]
  intro s f' hf'
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
  · have hs : s = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hs
    rw [show (⋂ i ∈ ({0, 1} : Finset (Fin 2)), f' i) = f' 0 ∩ f' 1 by ext ω; simp,
      Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    exact h01.meas_inter (hf' 0 (by simp)) (hf' 1 (by simp))
  · have hs : s = {0} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hs; simp
  · have hs : s = {1} := by ext i; fin_cases i <;> simp [h0, h1]
    subst hs; simp
  · have hs : s = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
    subst hs; simp

private lemma isDiscreteMarkovChain_of_card_eq_two {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : n = 2) {β : Fin n → Type*} [∀ j, MeasurableSpace (β j)]
    {Y : ∀ j : Fin n, Ω → β j} (hY : ∀ j, Measurable (Y j)) {P : Measure Ω}
    [IsFiniteMeasure P] :
    IsDiscreteMarkovChain Y P := by
  subst hn
  rw [isDiscreteMarkovChain_iff]
  intro k hk
  have hk0 : k = 0 := by omega
  subst hk0
  have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ j.val < 0) = ∅ := by ext j; simp
  rw [hfilt, Finset.coe_empty, blockCondIndep_iff, blockSigma_empty]
  exact subsigmaCondIndep_bot_right _ _ (blockSigma_le _ fun j _ ↦ hY j)

private lemma mutualInfoRV_comp {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {π : Ω → Ω'}
    (hπ : Measurable π) {f : Ω' → α} (hf : Measurable f) {g : Ω' → β} (hg : Measurable g) :
    mutualInfoRV (f ∘ π) (g ∘ π) P = mutualInfoRV f g (P.map π) := by
  rw [mutualInfoRV_def, mutualInfoRV_def,
    show (fun ω ↦ ((f ∘ π) ω, (g ∘ π) ω)) = (fun z ↦ (f z, g z)) ∘ π from rfl,
    ← Measure.map_map (hf.prodMk hg) hπ]

private lemma condEntropyRVReal_comp {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {π : Ω → Ω'} (hπ : Measurable π) {f : Ω' → α} (hf : Measurable f)
    {g : Ω' → β} (hg : Measurable g) :
    condEntropyRVReal (f ∘ π) (g ∘ π) P = condEntropyRVReal f g (P.map π) := by
  rw [condEntropyRVReal_def, condEntropyRVReal_def,
    show (fun ω ↦ ((f ∘ π) ω, (g ∘ π) ω)) = (fun z ↦ (f z, g z)) ∘ π from rfl,
    ← Measure.map_map (hf.prodMk hg) hπ]

/-- Concrete four-node, two-group non-degenerate witness with `T 0 = {0, 1}` and `T 1 = {2, 3}`
satisfying `IsDisjointMarkovGrouping X P T`, strictly positive within-group mutual information,
and strictly positive within-group conditional entropy. -/
theorem exists_nontrivial_disjointMarkovGrouping_witness :
    ∃ (P : Measure (Fin 4 × Fin 4)) (X : ∀ _ : Fin 4, Fin 4 × Fin 4 → Bool)
      (T : Fin 2 → Finset (Fin 4)),
      IsProbabilityMeasure P ∧ (∀ m, Measurable (X m)) ∧
      T 0 = {0, 1} ∧ T 1 = {2, 3} ∧
      IsDisjointMarkovGrouping X P T ∧
      0 < (mutualInfoRV (X 0) (X 1) P).toReal ∧
      0 < (mutualInfoRV (X 2) (X 3) P).toReal ∧
      0 < condEntropyRVReal (X 1) (X 0) P ∧
      0 < condEntropyRVReal (X 3) (X 2) P := by
  let P : Measure (Fin 4 × Fin 4) := twoNodeCorrMeasureD.prod twoNodeCorrMeasureD
  let X : ∀ _ : Fin 4, Fin 4 × Fin 4 → Bool := fun m ↦ match m with
    | ⟨0, _⟩ => twoNodeSrc0D ∘ Prod.fst
    | ⟨1, _⟩ => twoNodeSrc1D ∘ Prod.fst
    | ⟨2, _⟩ => twoNodeSrc0D ∘ Prod.snd
    | ⟨3, _⟩ => twoNodeSrc1D ∘ Prod.snd
  let T : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {2, 3}
  have hX : ∀ m, Measurable (X m) := fun _ ↦ Measurable.of_discrete
  have hT0 : T 0 = {0, 1} := rfl
  have hT1 : T 1 = {2, 3} := by simp [T]
  have hne : ∀ i : Fin 2, (T i).Nonempty := fun i ↦ by fin_cases i <;> decide
  have hdisj : Pairwise (Disjoint on T) := fun i j hij ↦ by
    dsimp only [Function.onFun]
    fin_cases i <;> fin_cases j <;> simp_all [T]
  have hcov : Finset.univ.biUnion T = Finset.univ := by
    ext m; fin_cases m <;> decide
  have hind : iIndepFun (fun i : Fin 2 ↦ coordBlock X (T i)) P := by
    let φ₀ : Fin 4 → (∀ m : ↥(T 0), Bool) := fun z m ↦
      if m.1 = 0 then twoNodeSrc0D z else twoNodeSrc1D z
    let φ₁ : Fin 4 → (∀ m : ↥(T 1), Bool) := fun z m ↦
      if m.1 = 2 then twoNodeSrc0D z else twoNodeSrc1D z
    have hcomp0 : coordBlock X (T 0) = φ₀ ∘ Prod.fst := by
      funext ω ⟨m, hm⟩
      rw [hT0] at hm
      fin_cases m <;> simp_all [coordBlock_apply, φ₀, X]
    have hcomp1 : coordBlock X (T 1) = φ₁ ∘ Prod.snd := by
      funext ω ⟨m, hm⟩
      rw [hT1] at hm
      fin_cases m <;> simp_all [coordBlock_apply, φ₁, X]
    refine iIndepFun_fin_two_of_indepFun ?_
    rw [hcomp0, hcomp1]
    exact (indepFun_prod measurable_id measurable_id).comp
      Measurable.of_discrete Measurable.of_discrete
  have hMC : ∀ i : Fin 2, IsDiscreteMarkovChain (groupSources X (T i)) P := fun i ↦ by
    have hcard : (T i).card = 2 := by fin_cases i <;> decide
    exact isDiscreteMarkovChain_of_card_eq_two hcard (measurable_groupSources hX (T i))
  have hfst : P.map Prod.fst = twoNodeCorrMeasureD := by
    change (twoNodeCorrMeasureD.prod twoNodeCorrMeasureD).map Prod.fst = twoNodeCorrMeasureD
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : P.map Prod.snd = twoNodeCorrMeasureD := by
    change (twoNodeCorrMeasureD.prod twoNodeCorrMeasureD).map Prod.snd = twoNodeCorrMeasureD
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmi_base : 0 < (mutualInfoRV twoNodeSrc1D twoNodeSrc0D twoNodeCorrMeasureD).toReal := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      (Measurable.of_discrete : Measurable twoNodeSrc1D).aemeasurable
      (Measurable.of_discrete : Measurable twoNodeSrc0D).aemeasurable]
    exact sub_pos.mpr condEntropyRVReal_twoNodeD_lt
  have hmi01 : 0 < (mutualInfoRV (X 0) (X 1) P).toReal := by
    change 0 < (mutualInfoRV (twoNodeSrc0D ∘ Prod.fst) (twoNodeSrc1D ∘ Prod.fst) P).toReal
    rw [mutualInfoRV_comp measurable_fst Measurable.of_discrete Measurable.of_discrete, hfst,
      mutualInfoRV_comm (Measurable.of_discrete : Measurable twoNodeSrc0D).aemeasurable
        (Measurable.of_discrete : Measurable twoNodeSrc1D).aemeasurable]
    exact hmi_base
  have hmi23 : 0 < (mutualInfoRV (X 2) (X 3) P).toReal := by
    change 0 < (mutualInfoRV (twoNodeSrc0D ∘ Prod.snd) (twoNodeSrc1D ∘ Prod.snd) P).toReal
    rw [mutualInfoRV_comp measurable_snd Measurable.of_discrete Measurable.of_discrete, hsnd,
      mutualInfoRV_comm (Measurable.of_discrete : Measurable twoNodeSrc0D).aemeasurable
        (Measurable.of_discrete : Measurable twoNodeSrc1D).aemeasurable]
    exact hmi_base
  have hce10 : 0 < condEntropyRVReal (X 1) (X 0) P := by
    change 0 < condEntropyRVReal (twoNodeSrc1D ∘ Prod.fst) (twoNodeSrc0D ∘ Prod.fst) P
    rw [condEntropyRVReal_comp measurable_fst Measurable.of_discrete Measurable.of_discrete, hfst]
    exact condEntropyRVReal_twoNodeD_pos
  have hce32 : 0 < condEntropyRVReal (X 3) (X 2) P := by
    change 0 < condEntropyRVReal (twoNodeSrc1D ∘ Prod.snd) (twoNodeSrc0D ∘ Prod.snd) P
    rw [condEntropyRVReal_comp measurable_snd Measurable.of_discrete Measurable.of_discrete, hsnd]
    exact condEntropyRVReal_twoNodeD_pos
  have hG : IsDisjointGrouping X P T :=
    (isDisjointGrouping_iff X P T).mpr ⟨hne, hdisj, hcov, hind⟩
  have hGM : IsDisjointMarkovGrouping X P T :=
    (isDisjointMarkovGrouping_iff X P T).mpr ⟨hG, hMC⟩
  exact ⟨P, X, T, inferInstance, hX, hT0, hT1, hGM, hmi01, hmi23, hce10, hce32⟩

end Papers.arxiv_2104_09925

end

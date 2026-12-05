module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zur Luria, Michael Simkin, "A lower bound
   for the $n$-queens problem", arXiv:2105.11431 (v2), https://arxiv.org/abs/2105.11431.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11431.BalancedPositions
public import PaperLib.Probability.Concentration.BernoulliBoundedDifferencesExtra
public import Mathlib.Probability.Distributions.SetBernoulli

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial Safe-Absorber Lower Bounds and Concentration for $\widetilde{R}$

Formalization of Section 4 of Luria and Simkin (`arXiv:2105.11431v2`, `torus.tex:424-458, 524-606`):
- Non-threatened subset $\widetilde{R}$: `nonThreatenedSet` (`torus.tex:524`),
  `isPartialToroidalNQueens_nonThreatenedSet`, `safeAbsorbers_nonThreatenedSet_subset`.
- Safe-absorber probability (`clm:safe absorber probability`, `torus.tex:424-458`):
  `goodSafeAbsorberTuples`, `card_goodSafeAbsorberTuples_add_le`, `clm_safe_absorber_probability`.
- Lipschitz bounds (`clm:tR Lipschitz`, `torus.tex:544-578`):
  `safeAbsorbers_sdiff_card_le`, `clm_tR_lipschitz`,
  `abs_safeAbsorbers_nonThreatenedSet_insert_sub_le`.
- Concentration for $\widetilde{R}$ (`clm:tR has lots of absorbers`, `torus.tex:538-606`):
  `safeAbsorberBeta`, `tRProb`, `integral_card_safeAbsorbers_nonThreatenedSet_ge`,
  `clm_tR_has_lots_of_absorbers`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_11431

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### Non-Threatened Subset `nonThreatenedSet` -/

/-- The subset $\widetilde{R} \subseteq R$ of positions in $R$ not sharing any toroidal line
with any other element of $R$ (`torus.tex:524`). -/
def nonThreatenedSet {n : ℕ} (R : Finset (Board n)) : Finset (Board n) :=
  R.filter fun x => ∀ y ∈ R, y ≠ x → ¬ShareLine x y

/-- Definitional unfolding of `nonThreatenedSet`. -/
theorem nonThreatenedSet_def {n : ℕ} (R : Finset (Board n)) :
    nonThreatenedSet R = R.filter fun x => ∀ y ∈ R, y ≠ x → ¬ShareLine x y := by rfl

@[simp, grind =]
theorem mem_nonThreatenedSet_iff {n : ℕ} {R : Finset (Board n)} {x : Board n} :
    x ∈ nonThreatenedSet R ↔ x ∈ R ∧ ∀ y ∈ R, y ≠ x → ¬ShareLine x y := by
  simp [nonThreatenedSet]

/-- Every element of `nonThreatenedSet R` belongs to `R`. -/
theorem nonThreatenedSet_subset {n : ℕ} (R : Finset (Board n)) : nonThreatenedSet R ⊆ R :=
  Finset.filter_subset _ R

/-- `nonThreatenedSet R` is always a partial toroidal $n$-queens configuration. -/
theorem isPartialToroidalNQueens_nonThreatenedSet {n : ℕ} (R : Finset (Board n)) :
    IsPartialToroidalNQueens n (nonThreatenedSet R) := by
  rw [isPartialToroidalNQueens_iff]
  intro p hp q hq hne; rw [mem_nonThreatenedSet_iff] at hp hq; exact hp.2 q hq.1 hne.symm

/-- Every safe absorber in `nonThreatenedSet R` is also a safe absorber in `R`. -/
theorem safeAbsorbers_nonThreatenedSet_subset {n : ℕ} (R : Finset (Board n)) (rc : Board n) :
    safeAbsorbers (nonThreatenedSet R) rc ⊆ safeAbsorbers R rc := by
  intro xy hxy; rw [mem_safeAbsorbers_iff] at hxy ⊢
  rcases hxy with ⟨hxy_nt, hdiag, a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂,
    ha₁_nt, ha₂_nt, hb₁_nt, hb₂_nt, _⟩
  refine ⟨nonThreatenedSet_subset R hxy_nt, hdiag, a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂,
    nonThreatenedSet_subset R ha₁_nt, nonThreatenedSet_subset R ha₂_nt,
    nonThreatenedSet_subset R hb₁_nt, nonThreatenedSet_subset R hb₂_nt, fun z hzR hznot => ?_⟩
  rw [mem_nonThreatenedSet_iff] at hxy_nt ha₁_nt ha₂_nt hb₁_nt hb₂_nt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hznot
  have hz : ∀ {w : Board n}, (∀ y ∈ R, y ≠ w → ¬ShareLine w y) → z ≠ w → ¬ShareLine z w :=
    fun hw hne h => hw z hzR hne (shareLine_symm h)
  exact ⟨hz hxy_nt.2 hznot.1, hz ha₁_nt.2 hznot.2.1, hz ha₂_nt.2 hznot.2.2.1,
    hz hb₁_nt.2 hznot.2.2.2.1, hz hb₂_nt.2 hznot.2.2.2.2⟩

/-! ### Safe-Absorber Tuples and `clm:safe absorber probability` -/

/-- Good 4-tuples `(a₁, a₂, b₁, b₂)` in the four far diagonals associated to `(rc, xy)` such
that `{xy, a₁, a₂, b₁, b₂}` are pairwise non-line-sharing. -/
def goodSafeAbsorberTuples {n : ℕ} (rc xy : Board n) :
    Finset (Board n × Board n × Board n × Board n) :=
  (farDiag1 (rc.1, xy.2) ×ˢ farDiag2 (rc.1, xy.2) ×ˢ
      farDiag1 (xy.1, rc.2) ×ˢ farDiag2 (xy.1, rc.2)).filter
    fun t => ¬ShareLine xy t.1 ∧ ¬ShareLine xy t.2.1 ∧ ¬ShareLine xy t.2.2.1 ∧
      ¬ShareLine xy t.2.2.2 ∧ ¬ShareLine t.1 t.2.1 ∧ ¬ShareLine t.1 t.2.2.1 ∧
      ¬ShareLine t.1 t.2.2.2 ∧ ¬ShareLine t.2.1 t.2.2.1 ∧ ¬ShareLine t.2.1 t.2.2.2 ∧
      ¬ShareLine t.2.2.1 t.2.2.2

/-- Definitional unfolding of `goodSafeAbsorberTuples`. -/
theorem goodSafeAbsorberTuples_def {n : ℕ} (rc xy : Board n) :
    goodSafeAbsorberTuples rc xy =
      (farDiag1 (rc.1, xy.2) ×ˢ farDiag2 (rc.1, xy.2) ×ˢ
          farDiag1 (xy.1, rc.2) ×ˢ farDiag2 (xy.1, rc.2)).filter
        fun t => ¬ShareLine xy t.1 ∧ ¬ShareLine xy t.2.1 ∧ ¬ShareLine xy t.2.2.1 ∧
          ¬ShareLine xy t.2.2.2 ∧ ¬ShareLine t.1 t.2.1 ∧ ¬ShareLine t.1 t.2.2.1 ∧
          ¬ShareLine t.1 t.2.2.2 ∧ ¬ShareLine t.2.1 t.2.2.1 ∧ ¬ShareLine t.2.1 t.2.2.2 ∧
          ¬ShareLine t.2.2.1 t.2.2.2 := by rfl

@[simp, grind =]
theorem mem_goodSafeAbsorberTuples_iff {n : ℕ} {rc xy : Board n}
    {t : Board n × Board n × Board n × Board n} :
    t ∈ goodSafeAbsorberTuples rc xy ↔
      (t.1 ∈ farDiag1 (rc.1, xy.2) ∧ t.2.1 ∈ farDiag2 (rc.1, xy.2) ∧
        t.2.2.1 ∈ farDiag1 (xy.1, rc.2) ∧ t.2.2.2 ∈ farDiag2 (xy.1, rc.2)) ∧
        (¬ShareLine xy t.1 ∧ ¬ShareLine xy t.2.1 ∧ ¬ShareLine xy t.2.2.1 ∧
          ¬ShareLine xy t.2.2.2 ∧ ¬ShareLine t.1 t.2.1 ∧ ¬ShareLine t.1 t.2.2.1 ∧
          ¬ShareLine t.1 t.2.2.2 ∧ ¬ShareLine t.2.1 t.2.2.1 ∧ ¬ShareLine t.2.1 t.2.2.2 ∧
          ¬ShareLine t.2.2.1 t.2.2.2) := by
  simp [goodSafeAbsorberTuples, Finset.mem_product, and_assoc]

/-- The 5-element witness finset `{xy, t.1, t.2.1, t.2.2.1, t.2.2.2}` for a tuple `t`. -/
def tupleSquareSet {n : ℕ} (xy : Board n)
    (t : Board n × Board n × Board n × Board n) : Finset (Board n) :=
  {xy, t.1, t.2.1, t.2.2.1, t.2.2.2}

/-- Definitional unfolding of `tupleSquareSet`. -/
theorem tupleSquareSet_def {n : ℕ} (xy : Board n)
    (t : Board n × Board n × Board n × Board n) :
    tupleSquareSet xy t = {xy, t.1, t.2.1, t.2.2.1, t.2.2.2} := by rfl

@[simp, grind =]
theorem mem_tupleSquareSet_iff {n : ℕ} {xy : Board n}
    {t : Board n × Board n × Board n × Board n} {w : Board n} :
    w ∈ tupleSquareSet xy t ↔ w = xy ∨ w = t.1 ∨ w = t.2.1 ∨ w = t.2.2.1 ∨ w = t.2.2.2 := by
  simp [tupleSquareSet]

/-- Squares outside `tupleSquareSet xy t` sharing a toroidal line with some square of
`tupleSquareSet xy t`. -/
def tupleForbiddenSet {n : ℕ} (xy : Board n)
    (t : Board n × Board n × Board n × Board n) : Finset (Board n) :=
  ((tupleSquareSet xy t).biUnion fun w => (linesOfSquare w).biUnion (lineSquares n)) \
    tupleSquareSet xy t

/-- Definitional unfolding of `tupleForbiddenSet`. -/
theorem tupleForbiddenSet_def {n : ℕ} (xy : Board n)
    (t : Board n × Board n × Board n × Board n) :
    tupleForbiddenSet xy t =
      ((tupleSquareSet xy t).biUnion fun w => (linesOfSquare w).biUnion (lineSquares n)) \
        tupleSquareSet xy t := by rfl

@[simp, grind =]
theorem mem_tupleForbiddenSet_iff {n : ℕ} {xy : Board n}
    {t : Board n × Board n × Board n × Board n} {z : Board n} :
    z ∈ tupleForbiddenSet xy t ↔
      (∃ w ∈ tupleSquareSet xy t, ShareLine w z) ∧ z ∉ tupleSquareSet xy t := by
  rw [tupleForbiddenSet_def, Finset.mem_sdiff, Finset.mem_biUnion]; constructor
  · rintro ⟨⟨w, hw, hz⟩, hnot⟩; obtain ⟨ℓ, hℓ, hzℓ⟩ := Finset.mem_biUnion.mp hz
    exact ⟨⟨w, hw, (shareLine_iff_exists_line w z).mpr
      ⟨ℓ, mem_lineSquares_iff_mem_linesOfSquare.mpr hℓ, hzℓ⟩⟩, hnot⟩
  · rintro ⟨⟨w, hw, hshare⟩, hnot⟩
    obtain ⟨ℓ, hwℓ, hzℓ⟩ := (shareLine_iff_exists_line w z).mp hshare
    exact ⟨⟨w, hw, Finset.mem_biUnion.mpr
      ⟨ℓ, mem_lineSquares_iff_mem_linesOfSquare.mp hwℓ, hzℓ⟩⟩, hnot⟩

private theorem tupleSquareSet_pairwise_not_shareLine {n : ℕ} {rc xy : Board n}
    {t : Board n × Board n × Board n × Board n} (ht : t ∈ goodSafeAbsorberTuples rc xy) :
    ∀ u ∈ tupleSquareSet xy t, ∀ v ∈ tupleSquareSet xy t, u ≠ v → ¬ShareLine u v := by
  rw [mem_goodSafeAbsorberTuples_iff] at ht
  rcases ht with ⟨_, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
  intro u hu v hv hne; rw [mem_tupleSquareSet_iff] at hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne | exact h01 | exact h02 | exact h03 | exact h04 | exact h12
    | exact h13 | exact h14 | exact h23 | exact h24 | exact h34 | exact mt shareLine_symm h01
    | exact mt shareLine_symm h02 | exact mt shareLine_symm h03 | exact mt shareLine_symm h04
    | exact mt shareLine_symm h12 | exact mt shareLine_symm h13 | exact mt shareLine_symm h14
    | exact mt shareLine_symm h23 | exact mt shareLine_symm h24 | exact mt shareLine_symm h34

private theorem card_tupleSquareSet_eq {n : ℕ} {rc xy : Board n}
    {t : Board n × Board n × Board n × Board n} (ht : t ∈ goodSafeAbsorberTuples rc xy) :
    (tupleSquareSet xy t).card = 5 := by
  rw [mem_goodSafeAbsorberTuples_iff] at ht
  rcases ht with ⟨_, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
  have hne : ∀ {u v : Board n}, ¬ShareLine u v → u ≠ v := fun h e => h (e ▸ shareLine_refl _)
  rw [tupleSquareSet_def,
    Finset.card_insert_of_notMem (by simp [hne h01, hne h02, hne h03, hne h04]),
    Finset.card_insert_of_notMem (by simp [hne h12, hne h13, hne h14]),
    Finset.card_insert_of_notMem (by simp [hne h23, hne h24]),
    Finset.card_insert_of_notMem (by simp [hne h34]), Finset.card_singleton]

private theorem card_tupleForbiddenSet_le {n : ℕ} {rc xy : Board n}
    {t : Board n × Board n × Board n × Board n} (ht : t ∈ goodSafeAbsorberTuples rc xy) :
    (tupleForbiddenSet xy t).card ≤ 20 * n := by
  refine (Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le).trans (le_of_eq ?_)
  simp only [show ∀ w : Board n, ∑ ℓ ∈ linesOfSquare w, (lineSquares n ℓ).card = 4 * n from
    fun w => by simp [card_lineSquares], Finset.sum_const, smul_eq_mul,
    card_tupleSquareSet_eq ht]; ring

private def tupleEvent {n : ℕ} (xy : Board n)
    (t : Board n × Board n × Board n × Board n) : Set (Set (Board n)) :=
  {R : Set (Board n) | (tupleSquareSet xy t : Set (Board n)) ⊆ R ∧
      Disjoint (tupleForbiddenSet xy t : Set (Board n)) R}

private theorem measurableSet_tupleEvent {n : ℕ} (xy : Board n)
    (t : Board n × Board n × Board n × Board n) : MeasurableSet (tupleEvent xy t) :=
  (measurableSet_subset_finset (tupleSquareSet xy t)).inter
    (measurableSet_disjoint_finset (tupleForbiddenSet xy t))

private theorem measureReal_tupleEvent_ge {n : ℕ} (p : unitInterval) {rc xy : Board n}
    {t : Board n × Board n × Board n × Board n} (ht : t ∈ goodSafeAbsorberTuples rc xy) :
    (p : ℝ) ^ 5 * (1 - (p : ℝ)) ^ (20 * n) ≤
      (setBer((Set.univ : Set (Board n)), p)).real (tupleEvent xy t) := by
  have hprob := setBernoulli_real_subset_inter_disjoint_finset (u := (Set.univ : Set (Board n))) p
    (Set.subset_univ (tupleSquareSet xy t : Set (Board n)))
    (Set.subset_univ (tupleForbiddenSet xy t : Set (Board n)))
    (disjoint_sdiff_self_right : Disjoint (tupleSquareSet xy t) (tupleForbiddenSet xy t))
  rw [show {S : Set (Board n) | (tupleSquareSet xy t : Set (Board n)) ⊆ S ∧
      Disjoint (tupleForbiddenSet xy t : Set (Board n)) S} = tupleEvent xy t from rfl,
    card_tupleSquareSet_eq ht] at hprob
  rw [hprob]; exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2)
    (sub_le_self 1 p.2.1) (card_tupleForbiddenSet_le ht)) (pow_nonneg p.2.1 5)

private theorem eq_of_shareLine_mem_tupleEvent {n : ℕ} {rc xy : Board n}
    {t' : Board n × Board n × Board n × Board n} (ht' : t' ∈ goodSafeAbsorberTuples rc xy)
    {R : Set (Board n)} (hR : R ∈ tupleEvent xy t') {w w' : Board n}
    (hwR : w ∈ R) (hw' : w' ∈ tupleSquareSet xy t') (hsh : ShareLine w' w) : w = w' := by
  have hnotF : w ∉ tupleForbiddenSet xy t' := by
    simpa [Finset.mem_coe] using Set.disjoint_right.mp hR.2 hwR
  rw [mem_tupleForbiddenSet_iff, not_and_or, not_not] at hnotF
  by_contra hne; exact tupleSquareSet_pairwise_not_shareLine ht' w' hw' w
    (hnotF.resolve_left fun h => h ⟨w', hw', hsh⟩) (Ne.symm hne) hsh

private theorem pairwiseDisjoint_tupleEvent {n : ℕ} (rc xy : Board n) :
    (goodSafeAbsorberTuples rc xy : Set (Board n × Board n × Board n × Board n)).PairwiseDisjoint
      (tupleEvent xy) := by
  intro t₁ ht₁ t₂ ht₂ hne
  rw [Finset.mem_coe] at ht₁ ht₂; rw [Function.onFun, Set.disjoint_left]; intro R hR₁ hR₂
  have hm₁ := (mem_goodSafeAbsorberTuples_iff.mp ht₁).1
  have hm₂ := (mem_goodSafeAbsorberTuples_iff.mp ht₂).1
  have h1 : ∀ {s a b : Board n}, a ∈ farDiag1 s → b ∈ farDiag1 s → ShareLine b a := fun ha hb =>
    (shareLine_iff _ _).mpr <| Or.inr <| Or.inr <| Or.inl <|
      (mem_farDiag1_iff.mp hb).1.trans (mem_farDiag1_iff.mp ha).1.symm
  have h2 : ∀ {s a b : Board n}, a ∈ farDiag2 s → b ∈ farDiag2 s → ShareLine b a := fun ha hb =>
    (shareLine_iff _ _).mpr <| Or.inr <| Or.inr <| Or.inr <|
      (mem_farDiag2_iff.mp hb).1.trans (mem_farDiag2_iff.mp ha).1.symm
  have heq := fun {w₁ w₂} (hsh : ShareLine w₂ w₁) hw₁ hw₂ =>
    eq_of_shareLine_mem_tupleEvent ht₂ hR₂ (hR₁.1 hw₁) hw₂ hsh
  exact hne (Prod.ext (heq (h1 hm₁.1 hm₂.1) (by simp) (by simp)) (Prod.ext
    (heq (h2 hm₁.2.1 hm₂.2.1) (by simp) (by simp)) (Prod.ext
    (heq (h1 hm₁.2.2.1 hm₂.2.2.1) (by simp) (by simp))
    (heq (h2 hm₁.2.2.2 hm₂.2.2.2) (by simp) (by simp)))))

private theorem mem_safeAbsorbers_nonThreatenedSet_of_mem_tupleEvent {n : ℕ}
    {rc xy : Board n} (hxy : ¬ShareLine rc xy)
    {t : Board n × Board n × Board n × Board n} (ht : t ∈ goodSafeAbsorberTuples rc xy)
    {R : Set (Board n)} (hR : R ∈ tupleEvent xy t) :
    xy ∈ safeAbsorbers (nonThreatenedSet (by classical exact R.toFinset)) rc := by
  classical
  have hdiag : ¬ShareDiag xy rc := fun h => hxy (shareLine_symm (shareLine_of_shareNonToroidalLine
    ((shareNonToroidalLine_iff xy rc).mpr (Or.inr (Or.inr h)))))
  have hsub_nt : ∀ w ∈ tupleSquareSet xy t, w ∈ nonThreatenedSet R.toFinset := fun w hw => by
    rw [mem_nonThreatenedSet_iff]
    refine ⟨Set.mem_toFinset.mpr (hR.1 hw), fun z hz hzw hsh => ?_⟩
    by_cases hzS : z ∈ tupleSquareSet xy t
    · exact tupleSquareSet_pairwise_not_shareLine ht w hw z hzS hzw.symm hsh
    · exact Set.disjoint_right.mp hR.2 (Set.mem_toFinset.mp hz)
        (mem_tupleForbiddenSet_iff.mpr ⟨⟨w, hw, hsh⟩, hzS⟩)
  have hm := (mem_goodSafeAbsorberTuples_iff.mp ht).1; rw [mem_safeAbsorbers_iff]
  refine ⟨hsub_nt xy (by simp), hdiag, t.1, hm.1, t.2.1, hm.2.1, t.2.2.1, hm.2.2.1, t.2.2.2,
    hm.2.2.2, hsub_nt t.1 (by simp), hsub_nt t.2.1 (by simp), hsub_nt t.2.2.1 (by simp),
    hsub_nt t.2.2.2 (by simp), fun z hz_nt hznot => ?_⟩
  have hz_not_F : z ∉ tupleForbiddenSet xy t := by
    simpa [Finset.mem_coe] using
      Set.disjoint_right.mp hR.2 (Set.mem_toFinset.mp (nonThreatenedSet_subset _ hz_nt))
  rw [mem_tupleForbiddenSet_iff, not_and_or, not_not] at hz_not_F
  have hno := hz_not_F.resolve_right (by simpa [tupleSquareSet] using hznot); push Not at hno
  have hns : ∀ w ∈ tupleSquareSet xy t, ¬ShareLine z w :=
    fun w hw h => hno w hw (shareLine_symm h)
  exact ⟨hns _ (by simp), hns _ (by simp), hns _ (by simp), hns _ (by simp), hns _ (by simp)⟩

private theorem card_filter_shareLine_lineSquares_le {n : ℕ} (u : Board n) {L : Line n}
    (hL : u ∉ lineSquares n L) : ((lineSquares n L).filter (ShareLine u)).card ≤ 6 := by
  have hL_not : L ∉ linesOfSquare u := by rwa [← mem_lineSquares_iff_mem_linesOfSquare]
  have hne : ∀ {ℓ : Line n}, ℓ ∈ linesOfSquare u → ℓ ≠ L := fun h h' => hL_not (h' ▸ h)
  have hsub : (lineSquares n L).filter (ShareLine u) ⊆
      (lineSquares n (.row, u.1) ∩ lineSquares n L) ∪
      (lineSquares n (.col, u.2) ∩ lineSquares n L) ∪
      (lineSquares n (.torAdd, u.1 + u.2) ∩ lineSquares n L) ∪
      (lineSquares n (.torSub, u.1 - u.2) ∩ lineSquares n L) := by
    intro v hv; rw [Finset.mem_filter] at hv
    obtain ⟨ℓ, huℓ, hvℓ⟩ := (shareLine_iff_exists_line u v).mp hv.2
    rw [mem_lineSquares_iff_mem_linesOfSquare, mem_linesOfSquare_iff] at huℓ
    simp only [Finset.mem_union, Finset.mem_inter]
    rcases huℓ with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl ⟨hvℓ, hv.1⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hvℓ, hv.1⟩))
    · exact Or.inl (Or.inr ⟨hvℓ, hv.1⟩)
    · exact Or.inr ⟨hvℓ, hv.1⟩
  have hr := card_inter_lineSquares_le_one
    (hne (mem_linesOfSquare_iff.mpr (Or.inl rfl))) (Or.inl rfl)
  have hc := card_inter_lineSquares_le_one
    (hne (mem_linesOfSquare_iff.mpr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inl rfl))
  have ha := card_inter_lineSquares_le
    (hne (mem_linesOfSquare_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))))
  have hs := card_inter_lineSquares_le
    (hne (mem_linesOfSquare_iff.mpr (Or.inr (Or.inr (Or.inr rfl)))))
  refine (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
    (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans <|
    (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _).trans
      (by omega)

private theorem card_filter_shareLine_prod_le {n : ℕ} {F₁ F₂ : Finset (Board n)}
    {L₁ L₂ : Line n} (hF₁ : F₁ ⊆ lineSquares n L₁) (hF₂ : F₂ ⊆ lineSquares n L₂)
    (hne : L₁ ≠ L₂) : ((F₁ ×ˢ F₂).filter fun p => ShareLine p.1 p.2).card ≤ 8 * n := by
  let B₁ := (F₁.filter fun u => u ∈ lineSquares n L₂) ×ˢ F₂
  let B₂ := (F₁.filter fun u => u ∉ lineSquares n L₂).biUnion
    fun u => {u} ×ˢ ((lineSquares n L₂).filter (ShareLine u))
  have hsub : (F₁ ×ˢ F₂).filter (fun p => ShareLine p.1 p.2) ⊆ B₁ ∪ B₂ := by
    intro p hp; rw [Finset.mem_filter, Finset.mem_product] at hp
    by_cases hp1 : p.1 ∈ lineSquares n L₂
    · exact Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp.1.1, hp1⟩, hp.1.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_filter.mpr
        ⟨hp.1.1, hp1⟩, Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr rfl,
        Finset.mem_filter.mpr ⟨hF₂ hp.1.2, hp.2⟩⟩⟩)
  have hF₁_le : F₁.card ≤ n := (Finset.card_le_card hF₁).trans (card_lineSquares n L₁).le
  have hF₂_le : F₂.card ≤ n := (Finset.card_le_card hF₂).trans (card_lineSquares n L₂).le
  have hB₁ : B₁.card ≤ 2 * n := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul ((Finset.card_le_card fun u hu => Finset.mem_inter.mpr
      ⟨hF₁ (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩).trans
      (card_inter_lineSquares_le hne)) hF₂_le
  have hB₂ : B₂.card ≤ 6 * n := Finset.card_biUnion_le.trans <|
    (Finset.sum_le_sum (g := fun _ => 6) fun u hu => by
      rw [Finset.card_product, Finset.card_singleton, one_mul]
      exact card_filter_shareLine_lineSquares_le u (Finset.mem_filter.mp hu).2).trans <| by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left 6 ((Finset.card_filter_le _ _).trans hF₁_le)
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)

private theorem card_filter_prod4_single_le {n : ℕ}
    {U : Finset (Board n × Board n × Board n × Board n)}
    {A B C D : Finset (Board n)} {L : Line n} {xy : Board n}
    (e : (Board n × Board n × Board n × Board n) → Board n × Board n × Board n × Board n)
    (he_inj : Function.Injective e)
    (he : ∀ t ∈ U, (e t).1 ∈ A ∧ (e t).2.1 ∈ B ∧ (e t).2.2.1 ∈ C ∧ (e t).2.2.2 ∈ D)
    (hA : A ⊆ lineSquares n L) (hB : B.card ≤ n) (hC : C.card ≤ n) (hD : D.card ≤ n)
    (hL : xy ∉ lineSquares n L) : (U.filter fun t => ShareLine xy (e t).1).card ≤ 6 * n ^ 3 := by
  refine (Finset.card_le_card_of_injOn (t := ((lineSquares n L).filter (ShareLine xy)) ×ˢ
      (B ×ˢ C ×ˢ D)) e (fun t ht => ?_) (fun _ _ _ _ h => he_inj h)).trans ?_
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht ⊢
    obtain ⟨h1, h2, h3, h4⟩ := he t ht.1; exact ⟨⟨hA h1, ht.2⟩, h2, h3, h4⟩
  · rw [Finset.card_product, Finset.card_product, Finset.card_product]
    exact (Nat.mul_le_mul (card_filter_shareLine_lineSquares_le xy hL)
      (Nat.mul_le_mul hB (Nat.mul_le_mul hC hD))).trans (le_of_eq (by ring))

private theorem card_filter_prod4_pair_le {n : ℕ}
    {U : Finset (Board n × Board n × Board n × Board n)}
    {A B C D : Finset (Board n)} {L₁ L₂ : Line n}
    (e : (Board n × Board n × Board n × Board n) → (Board n × Board n) × (Board n × Board n))
    (he_inj : Function.Injective e)
    (he : ∀ t ∈ U, (e t).1.1 ∈ A ∧ (e t).1.2 ∈ B ∧ (e t).2.1 ∈ C ∧ (e t).2.2 ∈ D)
    (hA : A ⊆ lineSquares n L₁) (hB : B ⊆ lineSquares n L₂)
    (hC : C.card ≤ n) (hD : D.card ≤ n) (hne : L₁ ≠ L₂) :
    (U.filter fun t => ShareLine (e t).1.1 (e t).1.2).card ≤ 8 * n ^ 3 := by
  refine (Finset.card_le_card_of_injOn
      (t := ((A ×ˢ B).filter fun p => ShareLine p.1 p.2) ×ˢ (C ×ˢ D)) e
      (fun t ht => ?_) (fun _ _ _ _ h => he_inj h)).trans ?_
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht ⊢
    obtain ⟨h1, h2, h3, h4⟩ := he t ht.1; exact ⟨⟨⟨h1, h2⟩, ht.2⟩, h3, h4⟩
  · rw [Finset.card_product, Finset.card_product]
    exact (Nat.mul_le_mul (card_filter_shareLine_prod_le hA hB hne)
      (Nat.mul_le_mul hC hD)).trans (le_of_eq (by ring))

private theorem card_filter_or_le {α : Type*} (U : Finset α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (U.filter fun x => P x ∨ Q x).card ≤ (U.filter P).card + (U.filter Q).card := by
  classical
  refine (Finset.card_le_card fun x hx => ?_).trans (Finset.card_union_le _ _)
  rw [Finset.mem_filter] at hx; rcases hx.2 with hp | hq
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx.1, hp⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx.1, hq⟩)

/-- Pairwise non-line-sharing tuples are abundant among the four far diagonals whenever `rc` and
`xy` do not share a toroidal line (`torus.tex:439-444`). -/
theorem card_goodSafeAbsorberTuples_add_le {n : ℕ} {rc xy : Board n} (hxy : ¬ShareLine rc xy) :
    (farDiag1 (rc.1, xy.2)).card * (farDiag2 (rc.1, xy.2)).card *
        (farDiag1 (xy.1, rc.2)).card * (farDiag2 (xy.1, rc.2)).card ≤
      (goodSafeAbsorberTuples rc xy).card + 76 * n ^ 3 := by
  have : NeZero n := ⟨Nat.ne_of_gt rc.1.pos⟩
  let F₁ := farDiag1 (rc.1, xy.2); let F₂ := farDiag2 (rc.1, xy.2)
  let F₃ := farDiag1 (xy.1, rc.2); let F₄ := farDiag2 (xy.1, rc.2)
  let L₁ : Line n := (.torAdd, rc.1 + xy.2); let L₂ : Line n := (.torSub, rc.1 - xy.2)
  let L₃ : Line n := (.torAdd, xy.1 + rc.2); let L₄ : Line n := (.torSub, xy.1 - rc.2)
  have hF₁ : F₁ ⊆ lineSquares n L₁ := (farDiag1_subset_torDiag1 _).trans_eq (torDiag1_def _)
  have hF₂ : F₂ ⊆ lineSquares n L₂ := (farDiag2_subset_torDiag2 _).trans_eq (torDiag2_def _)
  have hF₃ : F₃ ⊆ lineSquares n L₃ := (farDiag1_subset_torDiag1 _).trans_eq (torDiag1_def _)
  have hF₄ : F₄ ⊆ lineSquares n L₄ := (farDiag2_subset_torDiag2 _).trans_eq (torDiag2_def _)
  have hcle : ∀ {F : Finset (Board n)} {L : Line n}, F ⊆ lineSquares n L → F.card ≤ n :=
    fun h => (Finset.card_le_card h).trans (card_lineSquares n _).le
  have hc₁ := hcle hF₁; have hc₂ := hcle hF₂; have hc₃ := hcle hF₃; have hc₄ := hcle hF₄
  have hxyL₁ : xy ∉ lineSquares n L₁ := fun h =>
    hxy ((shareLine_iff _ _).mpr (Or.inl (add_right_cancel ((mem_lineSquares_torAdd).mp h)).symm))
  have hxyL₂ : xy ∉ lineSquares n L₂ := fun h =>
    hxy ((shareLine_iff _ _).mpr (Or.inl (sub_left_inj.mp ((mem_lineSquares_torSub).mp h)).symm))
  have hxyL₃ : xy ∉ lineSquares n L₃ := fun h => hxy ((shareLine_iff _ _).mpr
    (Or.inr (Or.inl (add_left_cancel ((mem_lineSquares_torAdd).mp h)).symm)))
  have hxyL₄ : xy ∉ lineSquares n L₄ := fun h => hxy ((shareLine_iff _ _).mpr
    (Or.inr (Or.inl (sub_right_inj.mp ((mem_lineSquares_torSub).mp h)).symm)))
  have hL₁₃ : L₁ ≠ L₃ := fun h => hxy ((shareLine_iff _ _).mpr (Or.inr (Or.inr (Or.inr
    (sub_eq_sub_iff_add_eq_add.mpr (Prod.ext_iff.mp h).2)))))
  have hL₂₄ : L₂ ≠ L₄ := fun h => hxy ((shareLine_iff _ _).mpr (Or.inr (Or.inr (Or.inl
    (sub_eq_sub_iff_add_eq_add.mp (Prod.ext_iff.mp h).2)))))
  let U := F₁ ×ˢ F₂ ×ˢ F₃ ×ˢ F₄
  have hm : ∀ {t}, t ∈ U → t.1 ∈ F₁ ∧ t.2.1 ∈ F₂ ∧ t.2.2.1 ∈ F₃ ∧ t.2.2.2 ∈ F₄ := by
    intro t ht; simp only [U, Finset.mem_product] at ht; exact ht
  have hB01 := card_filter_prod4_single_le id Function.injective_id
    (fun _ h => hm h) hF₁ hc₂ hc₃ hc₄ hxyL₁
  have hB02 := card_filter_prod4_single_le (U := U) (fun t => (t.2.1, t.1, t.2.2.1, t.2.2.2))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl)
    (fun _ h => let ⟨a, b, c, d⟩ := hm h; ⟨b, a, c, d⟩) hF₂ hc₁ hc₃ hc₄ hxyL₂
  have hB03 := card_filter_prod4_single_le (U := U) (fun t => (t.2.2.1, t.1, t.2.1, t.2.2.2))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl)
    (fun _ h => let ⟨a, b, c, d⟩ := hm h; ⟨c, a, b, d⟩) hF₃ hc₁ hc₂ hc₄ hxyL₃
  have hB04 := card_filter_prod4_single_le (U := U) (fun t => (t.2.2.2, t.1, t.2.1, t.2.2.1))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl)
    (fun _ h => let ⟨a, b, c, d⟩ := hm h; ⟨d, a, b, c⟩) hF₄ hc₁ hc₂ hc₃ hxyL₄
  have hB12 := card_filter_prod4_pair_le (U := U) (fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl)
    (fun _ h => let ⟨a, b, c, d⟩ := hm h; ⟨a, b, c, d⟩) hF₁ hF₂ hc₃ hc₄ (by simp [L₁, L₂])
  have hB13 := card_filter_prod4_pair_le (U := U) (fun t => ((t.1, t.2.2.1), (t.2.1, t.2.2.2)))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl)
    (fun _ h => let ⟨a, b, c, d⟩ := hm h; ⟨a, c, b, d⟩) hF₁ hF₃ hc₂ hc₄ hL₁₃
  have hB14 := card_filter_prod4_pair_le (U := U) (fun t => ((t.1, t.2.2.2), (t.2.1, t.2.2.1)))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl)
    (fun _ h => let ⟨a, b, c, d⟩ := hm h; ⟨a, d, b, c⟩) hF₁ hF₄ hc₂ hc₃ (by simp [L₁, L₄])
  have hB23 := card_filter_prod4_pair_le (U := U) (fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2)))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl)
    (fun _ h => let ⟨a, b, c, d⟩ := hm h; ⟨b, c, a, d⟩) hF₂ hF₃ hc₁ hc₄ (by simp [L₂, L₃])
  have hB24 := card_filter_prod4_pair_le (U := U) (fun t => ((t.2.1, t.2.2.2), (t.1, t.2.2.1)))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl)
    (fun _ h => let ⟨a, b, c, d⟩ := hm h; ⟨b, d, a, c⟩) hF₂ hF₄ hc₁ hc₃ hL₂₄
  have hB34 := card_filter_prod4_pair_le (U := U) (fun t => ((t.2.2.1, t.2.2.2), (t.1, t.2.1)))
    (by rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h; cases h; rfl)
    (fun _ h => let ⟨a, b, c, d⟩ := hm h; ⟨c, d, a, b⟩) hF₃ hF₄ hc₁ hc₂ (by simp [L₃, L₄])
  let Bad (t : Board n × Board n × Board n × Board n) : Prop :=
    ShareLine xy t.1 ∨ ShareLine xy t.2.1 ∨ ShareLine xy t.2.2.1 ∨ ShareLine xy t.2.2.2 ∨
      ShareLine t.1 t.2.1 ∨ ShareLine t.1 t.2.2.1 ∨ ShareLine t.1 t.2.2.2 ∨
      ShareLine t.2.1 t.2.2.1 ∨ ShareLine t.2.1 t.2.2.2 ∨ ShareLine t.2.2.1 t.2.2.2
  have hcov : U ⊆ goodSafeAbsorberTuples rc xy ∪ U.filter Bad := by
    intro t ht; by_cases hbad : Bad t
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, hbad⟩)
    · refine Finset.mem_union_left _ ?_; rw [goodSafeAbsorberTuples_def, Finset.mem_filter]
      dsimp only [Bad] at hbad; push Not at hbad; exact ⟨ht, hbad⟩
  have hBad : (U.filter Bad).card ≤ 76 * n ^ 3 := by
    have hs : ∀ {P Q : _ → Prop} [DecidablePred P] [DecidablePred Q] {a b : ℕ},
        (U.filter P).card ≤ a → (U.filter Q).card ≤ b →
        (U.filter fun t => P t ∨ Q t).card ≤ a + b :=
      fun hP hQ => (card_filter_or_le U _ _).trans (Nat.add_le_add hP hQ)
    dsimp only [Bad]
    exact (hs hB01 (hs hB02 (hs hB03 (hs hB04 (hs hB12 (hs hB13
      (hs hB14 (hs hB23 (hs hB24 hB34))))))))).trans (by omega)
  have hU_card : U.card = F₁.card * F₂.card * F₃.card * F₄.card := by
    simp only [U, Finset.card_product]; ring
  rw [← hU_card]
  exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (by omega))

private theorem mul_one_sub_pow_le {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    (p : ℝ) * (1 - (p : ℝ)) ^ (4 * n) ≤ 1 / (4 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow : (1 - (p : ℝ)) ^ (4 * n) ≤ Real.exp (-(4 * (n : ℝ) * (p : ℝ))) := by
    have h1 := pow_le_pow_left₀ (sub_nonneg.mpr p.2.2)
      (by linarith [Real.add_one_le_exp (-(p : ℝ))] : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ))) (4 * n)
    rw [← Real.exp_nat_mul] at h1; simpa [Nat.cast_mul, mul_neg, mul_assoc] using h1
  have h4np : 4 * (n : ℝ) * (p : ℝ) ≤ Real.exp (4 * (n : ℝ) * (p : ℝ)) := by
    linarith [Real.add_one_le_exp (4 * (n : ℝ) * (p : ℝ))]
  have hprod := mul_le_mul h4np hpow (pow_nonneg (sub_nonneg.mpr p.2.2) _) (Real.exp_pos _).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hprod
  rw [le_div_iff₀ (by positivity)]; linarith

private theorem error_term_le_inv_sq {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    76 * (n : ℝ) ^ 3 * (p : ℝ) ^ 5 * (1 - (p : ℝ)) ^ (20 * n) ≤ 1 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow5 := pow_le_pow_left₀
    (mul_nonneg p.2.1 (pow_nonneg (sub_nonneg.mpr p.2.2) _)) (mul_one_sub_pow_le hn p) 5
  rw [mul_pow, ← pow_mul, show 4 * n * 5 = 20 * n by ring] at hpow5
  have h1 := mul_le_mul_of_nonneg_left hpow5 (by positivity : 0 ≤ 76 * (n : ℝ) ^ 3)
  rw [← mul_assoc, show 76 * (n : ℝ) ^ 3 * (1 / (4 * (n : ℝ))) ^ 5 =
    (76 / 1024 : ℝ) * (1 / (n : ℝ) ^ 2) by field_simp; ring] at h1
  nlinarith [show (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2 by positivity]

/-- Claim `clm:safe absorber probability` (`torus.tex:424-458`): lower bound on the probability
that `xy` is a safe absorber for `rc` in `nonThreatenedSet R.toFinset` under
`setBer(Set.univ, p)`. -/
theorem clm_safe_absorber_probability {n : ℕ} (hn : 1 ≤ n) (p : unitInterval)
    {rc xy : Board n} (hxy : ¬ShareLine rc xy) :
    ((farDiag1 (rc.1, xy.2)).card : ℝ) * ((farDiag2 (rc.1, xy.2)).card : ℝ) *
        ((farDiag1 (xy.1, rc.2)).card : ℝ) * ((farDiag2 (xy.1, rc.2)).card : ℝ) *
        (p : ℝ) ^ 5 * (1 - (p : ℝ)) ^ (20 * n) - 1 / (n : ℝ) ^ 2 ≤
      (setBer((Set.univ : Set (Board n)), p)).real
        {R : Set (Board n) |
          xy ∈ safeAbsorbers (nonThreatenedSet (by classical exact R.toFinset)) rc} := by
  let G := goodSafeAbsorberTuples rc xy
  let q : ℝ := (p : ℝ) ^ 5 * (1 - (p : ℝ)) ^ (20 * n)
  let P : ℝ := ((farDiag1 (rc.1, xy.2)).card : ℝ) * ((farDiag2 (rc.1, xy.2)).card : ℝ) *
    ((farDiag1 (xy.1, rc.2)).card : ℝ) * ((farDiag2 (xy.1, rc.2)).card : ℝ)
  have hcard_real : P ≤ (G.card : ℝ) + 76 * (n : ℝ) ^ 3 := by
    dsimp only [P, G]; exact_mod_cast card_goodSafeAbsorberTuples_add_le hxy
  have hmul : P * q - 76 * (n : ℝ) ^ 3 * q ≤ (G.card : ℝ) * q := by
    have hq : 0 ≤ q := mul_nonneg (pow_nonneg p.2.1 5) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
    have := mul_le_mul_of_nonneg_right hcard_real hq; linarith
  have herr : 76 * (n : ℝ) ^ 3 * q ≤ 1 / (n : ℝ) ^ 2 := by
    dsimp only [q]; rw [← mul_assoc]; exact error_term_le_inv_sq hn p
  have hsum : (G.card : ℝ) * q ≤ (setBer((Set.univ : Set (Board n)), p)).real
      {R : Set (Board n) |
        xy ∈ safeAbsorbers (nonThreatenedSet (by classical exact R.toFinset)) rc} := by
    refine le_trans ?_ (measureReal_mono (s₁ := ⋃ t ∈ G, tupleEvent xy t) fun R hR => ?_)
    · rw [← nsmul_eq_mul, ← Finset.sum_const, measureReal_biUnion_finset
        (pairwiseDisjoint_tupleEvent rc xy) (fun t _ => measurableSet_tupleEvent xy t)]
      exact Finset.sum_le_sum fun t ht => measureReal_tupleEvent_ge p ht
    · rw [Set.mem_iUnion₂] at hR; rcases hR with ⟨t, ht, hRt⟩
      exact mem_safeAbsorbers_nonThreatenedSet_of_mem_tupleEvent hxy ht hRt
  have hP : P * q = ((farDiag1 (rc.1, xy.2)).card : ℝ) * ((farDiag2 (rc.1, xy.2)).card : ℝ) *
      ((farDiag1 (xy.1, rc.2)).card : ℝ) * ((farDiag2 (xy.1, rc.2)).card : ℝ) *
      (p : ℝ) ^ 5 * (1 - (p : ℝ)) ^ (20 * n) := by dsimp [P, q]; ring
  linarith

/-- Corollary of `clm_safe_absorber_probability` for `safeAbsorbers R.toFinset rc`. -/
theorem clm_safe_absorber_probability_raw {n : ℕ} (hn : 1 ≤ n) (p : unitInterval)
    {rc xy : Board n} (hxy : ¬ShareLine rc xy) :
    ((farDiag1 (rc.1, xy.2)).card : ℝ) * ((farDiag2 (rc.1, xy.2)).card : ℝ) *
        ((farDiag1 (xy.1, rc.2)).card : ℝ) * ((farDiag2 (xy.1, rc.2)).card : ℝ) *
        (p : ℝ) ^ 5 * (1 - (p : ℝ)) ^ (20 * n) - 1 / (n : ℝ) ^ 2 ≤
      (setBer((Set.univ : Set (Board n)), p)).real
        {R : Set (Board n) | xy ∈ safeAbsorbers (by classical exact R.toFinset) rc} :=
  (clm_safe_absorber_probability hn p hxy).trans
    (measureReal_mono fun _ hR => safeAbsorbers_nonThreatenedSet_subset _ rc hR)

/-! ### Lipschitz Bounds (`clm:tR Lipschitz`) -/

private noncomputable def badAbsorberWitnesses {n : ℕ} (Q : Finset (Board n))
    (rc q : Board n) : Finset (Board n) :=
  {q} ∪ (Q.filter fun xy => q.1 + q.2 = rc.1 + xy.2) ∪
    (Q.filter fun xy => q.1 - q.2 = rc.1 - xy.2) ∪
    (Q.filter fun xy => q.1 + q.2 = xy.1 + rc.2) ∪
    (Q.filter fun xy => q.1 - q.2 = xy.1 - rc.2)

private theorem card_badAbsorberWitnesses_le {n : ℕ} {Q : Finset (Board n)}
    (hQ : IsPartialToroidalNQueens n Q) (rc q : Board n) :
    (badAbsorberWitnesses Q rc q).card ≤ 5 := by
  have : NeZero n := ⟨Nat.ne_of_gt rc.1.pos⟩
  have hp := hQ.isPartialNQueens
  have hle : ∀ (g : Board n → Fin n) (_ : ∀ x y, g x = g y → x.1 = y.1 ∨ x.2 = y.2) c,
      (Q.filter fun xy => c = g xy).card ≤ 1 := fun g inj c => Finset.card_le_one.mpr
    fun x hx y hy => by
      have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
      rcases inj x y (hx'.2.symm.trans hy'.2) with h | h
      · exact hp.inj_fst hx'.1 hy'.1 h
      · exact hp.inj_snd hx'.1 hy'.1 h
  have h1 := hle (fun xy => rc.1 + xy.2) (fun _ _ h => Or.inr (add_left_cancel h)) (q.1 + q.2)
  have h2 := hle (fun xy => rc.1 - xy.2) (fun _ _ h => Or.inr (sub_right_inj.mp h)) (q.1 - q.2)
  have h3 := hle (fun xy => xy.1 + rc.2) (fun _ _ h => Or.inl (add_right_cancel h)) (q.1 + q.2)
  have h4 := hle (fun xy => xy.1 - rc.2) (fun _ _ h => Or.inl (sub_left_inj.mp h)) (q.1 - q.2)
  have hu : ∀ {s t : Finset (Board n)} {a b : ℕ}, s.card ≤ a → t.card ≤ b →
      (s ∪ t).card ≤ a + b :=
    fun ha hb => (Finset.card_union_le _ _).trans (Nat.add_le_add ha hb)
  rw [badAbsorberWitnesses]; exact hu (hu (hu (hu (by simp) h1) h2) h3) h4

/-- Removing queens from `Q₂` to `Q₁ ⊆ Q₂` removes at most `5 * (Q₂ \ Q₁).card` safe
absorbers when `Q₂` is a partial toroidal $n$-queens configuration. -/
theorem safeAbsorbers_sdiff_card_le {n : ℕ} {Q₁ Q₂ : Finset (Board n)}
    (hQ₂ : IsPartialToroidalNQueens n Q₂) (hsub : Q₁ ⊆ Q₂) (rc : Board n) :
    (safeAbsorbers Q₂ rc \ safeAbsorbers Q₁ rc).card ≤ 5 * (Q₂ \ Q₁).card := by
  have hcov : safeAbsorbers Q₂ rc \ safeAbsorbers Q₁ rc ⊆
      (Q₂ \ Q₁).biUnion (badAbsorberWitnesses Q₂ rc) := by
    intro xy hxy; rw [Finset.mem_sdiff, mem_safeAbsorbers_iff] at hxy
    rcases hxy with ⟨⟨hxyQ₂, hdiag, a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂,
      ha₁Q₂, ha₂Q₂, hb₁Q₂, hb₂Q₂, hno⟩, hnot⟩
    have hex : xy ∈ Q₂ \ Q₁ ∨ a₁ ∈ Q₂ \ Q₁ ∨ a₂ ∈ Q₂ \ Q₁ ∨ b₁ ∈ Q₂ \ Q₁ ∨ b₂ ∈ Q₂ \ Q₁ := by
      by_contra hnone; simp only [Finset.mem_sdiff, not_or, not_and, not_not] at hnone
      exact hnot (mem_safeAbsorbers_iff.mpr ⟨hnone.1 hxyQ₂, hdiag, a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂,
        hb₂, hnone.2.1 ha₁Q₂, hnone.2.2.1 ha₂Q₂, hnone.2.2.2.1 hb₁Q₂, hnone.2.2.2.2 hb₂Q₂,
        fun z hzQ₁ => hno z (hsub hzQ₁)⟩)
    rw [Finset.mem_biUnion]; rcases hex with h | h | h | h | h
    · exact ⟨xy, h, by simp [badAbsorberWitnesses]⟩
    all_goals refine ⟨_, h, ?_⟩; simp only [badAbsorberWitnesses, Finset.mem_union,
      Finset.mem_filter]
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hxyQ₂, (mem_farDiag1_iff.mp ha₁).1⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hxyQ₂, (mem_farDiag2_iff.mp ha₂).1⟩))
    · exact Or.inl (Or.inr ⟨hxyQ₂, (mem_farDiag1_iff.mp hb₁).1⟩)
    · exact Or.inr ⟨hxyQ₂, (mem_farDiag2_iff.mp hb₂).1⟩
  refine (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_sum fun q _ => card_badAbsorberWitnesses_le hQ₂ rc q).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

private theorem abs_card_safeAbsorbers_sub_le_of_subset {n : ℕ} {A B : Finset (Board n)}
    (hB : IsPartialToroidalNQueens n B) (hAB : A ⊆ B) (rc : Board n) {k : ℕ}
    (hk : (B \ A).card ≤ k) :
    |((safeAbsorbers A rc).card : ℝ) - ((safeAbsorbers B rc).card : ℝ)| ≤ 5 * (k : ℝ) := by
  have hmono := safeAbsorbers_mono_of_toroidal hB hAB rc
  have hdiff := (safeAbsorbers_sdiff_card_le hB hAB rc).trans (Nat.mul_le_mul_left 5 hk)
  rw [Finset.card_sdiff_of_subset hmono] at hdiff
  have hcard : (safeAbsorbers A rc).card ≤ (safeAbsorbers B rc).card := Finset.card_le_card hmono
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hcard)), ← Nat.cast_sub hcard]
  exact_mod_cast (by omega : (safeAbsorbers B rc).card - (safeAbsorbers A rc).card ≤ 5 * k)

/-- Claim `clm:tR Lipschitz` (`torus.tex:544-565`): adding or removing one queen between partial
toroidal $n$-queens configurations changes $|\mathcal{S}_Q(r, c)|$ by at most $5$. -/
theorem clm_tR_lipschitz {n : ℕ} {Q₁ Q₂ : Finset (Board n)}
    (hQ₁ : IsPartialToroidalNQueens n Q₁) (hQ₂ : IsPartialToroidalNQueens n Q₂)
    (hsym : (symmDiff Q₁ Q₂).card = 1) (rc : Board n) :
    |((safeAbsorbers Q₁ rc).card : ℝ) - ((safeAbsorbers Q₂ rc).card : ℝ)| ≤ 5 := by
  have hsum : (Q₁ \ Q₂).card + (Q₂ \ Q₁).card = 1 := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_sdiff, ← Finset.symmDiff_def, hsym]
  rcases Nat.eq_zero_or_pos (Q₁ \ Q₂).card with h12 | h12
  · simpa using abs_card_safeAbsorbers_sub_le_of_subset hQ₂
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h12)) rc (k := 1) (by omega)
  · rw [abs_sub_comm]; simpa using abs_card_safeAbsorbers_sub_le_of_subset hQ₁
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega)))
      rc (k := 1) (by omega)

/-- Dichotomy for inserting a square into `nonThreatenedSet`: either `nonThreatenedSet R` grows
by at most `{q}`, or it shrinks by at most `4` squares. -/
theorem nonThreatenedSet_insert_dichotomy {n : ℕ} (R : Finset (Board n)) (q : Board n) :
    (nonThreatenedSet R ⊆ nonThreatenedSet (insert q R) ∧
        nonThreatenedSet (insert q R) \ nonThreatenedSet R ⊆ {q}) ∨
      (nonThreatenedSet (insert q R) ⊆ nonThreatenedSet R ∧
        (nonThreatenedSet R \ nonThreatenedSet (insert q R)).card ≤ 4) := by
  by_cases hqR : q ∈ R
  · left; rw [Finset.insert_eq_of_mem hqR]; exact ⟨Finset.Subset.refl _, by simp⟩
  by_cases hfree : ∀ y ∈ R, ¬ShareLine q y
  · left; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rw [mem_nonThreatenedSet_iff] at hx ⊢
      exact ⟨Finset.mem_insert_of_mem hx.1, fun y hy hyx => (Finset.mem_insert.mp hy).elim
        (fun h => h ▸ fun h' => hfree x hx.1 (shareLine_symm h')) (fun hyR => hx.2 y hyR hyx)⟩
    · rw [Finset.mem_sdiff, mem_nonThreatenedSet_iff] at hx; rw [Finset.mem_singleton]
      by_contra hxq
      exact hx.2 (mem_nonThreatenedSet_iff.mpr ⟨(Finset.mem_insert.mp hx.1.1).resolve_left hxq,
        fun y hyR hyx => hx.1.2 y (Finset.mem_insert_of_mem hyR) hyx⟩)
  right; push Not at hfree; rcases hfree with ⟨y₀, hy₀R, hq_y₀⟩
  refine ⟨fun x hx => ?_, (Finset.card_le_card (t := (linesOfSquare q).biUnion fun ℓ =>
      lineSquares n ℓ ∩ nonThreatenedSet R) ?_).trans (Finset.card_biUnion_le.trans ?_)⟩
  · rw [mem_nonThreatenedSet_iff] at hx ⊢
    have hxq : x ≠ q := fun h =>
      hx.2 y₀ (Finset.mem_insert_of_mem hy₀R) (fun h' => hqR (h ▸ h' ▸ hy₀R)) (h ▸ hq_y₀)
    exact ⟨(Finset.mem_insert.mp hx.1).resolve_left hxq,
      fun y hyR hyx => hx.2 y (Finset.mem_insert_of_mem hyR) hyx⟩
  · intro x hx; rw [Finset.mem_sdiff, mem_nonThreatenedSet_iff] at hx; by_contra hnot
    exact hx.2 (mem_nonThreatenedSet_iff.mpr ⟨Finset.mem_insert_of_mem hx.1.1,
      fun y hy hyx hxy => by
        rcases Finset.mem_insert.mp hy with rfl | hyR
        · obtain ⟨ℓ, hqℓ, hxℓ⟩ := (shareLine_iff_exists_line y x).mp (shareLine_symm hxy)
          exact hnot (Finset.mem_biUnion.mpr ⟨ℓ, mem_lineSquares_iff_mem_linesOfSquare.mp hqℓ,
            Finset.mem_inter.mpr ⟨hxℓ, mem_nonThreatenedSet_iff.mpr hx.1⟩⟩)
        · exact absurd hxy (hx.1.2 y hyR hyx)⟩)
  · exact (Finset.sum_le_sum fun ℓ _ =>
      (isPartialToroidalNQueens_nonThreatenedSet R).card_inter_lineSquares_le_one ℓ).trans
      (by simp)

/-- Inserting one square into `R` changes `|(safeAbsorbers (nonThreatenedSet R) rc).card|` by
at most `20` (`torus.tex:578`). -/
theorem abs_safeAbsorbers_nonThreatenedSet_insert_sub_le {n : ℕ}
    (R : Finset (Board n)) (q rc : Board n) :
    |((safeAbsorbers (nonThreatenedSet (insert q R)) rc).card : ℝ) -
      ((safeAbsorbers (nonThreatenedSet R) rc).card : ℝ)| ≤ 20 := by
  rcases nonThreatenedSet_insert_dichotomy R q with ⟨hsub, hsdiff⟩ | ⟨hsub, hcard⟩
  · have h := abs_card_safeAbsorbers_sub_le_of_subset
      (isPartialToroidalNQueens_nonThreatenedSet (insert q R)) hsub rc (k := 1)
      ((Finset.card_le_card hsdiff).trans (by simp))
    rw [abs_sub_comm] at h; norm_num at h; exact h.trans (by norm_num)
  · have h := abs_card_safeAbsorbers_sub_le_of_subset
      (isPartialToroidalNQueens_nonThreatenedSet R) hsub rc (k := 4) hcard
    norm_num at h; exact h

/-! ### Concentration of Absorbers in `nonThreatenedSet` (`clm:tR has lots of absorbers`) -/

/-- The constant $\beta = (40 e)^{-5}$ from Claim `clm:tR has lots of absorbers`
(`torus.tex:568`). -/
noncomputable def safeAbsorberBeta : ℝ := ((40 * Real.exp 1) ^ 5)⁻¹

/-- Definitional unfolding of `safeAbsorberBeta`. -/
theorem safeAbsorberBeta_def : safeAbsorberBeta = ((40 * Real.exp 1) ^ 5)⁻¹ := by rfl

/-- Positivity of `safeAbsorberBeta`. -/
theorem safeAbsorberBeta_pos : 0 < safeAbsorberBeta := by rw [safeAbsorberBeta_def]; positivity

/-- The sampling probability $p = 1 / (4n)$ in `[0, 1]` (defaulting to `0` for `n = 0`). -/
noncomputable def tRProb (n : ℕ) : unitInterval :=
  if hn : 1 ≤ n then ⟨1 / (4 * (n : ℝ)), by positivity, by
    rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]⟩
  else 0

/-- Definitional unfolding of `tRProb`. -/
theorem tRProb_def (n : ℕ) :
    tRProb n = if hn : 1 ≤ n then ⟨1 / (4 * (n : ℝ)), by positivity, by
      rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]⟩
    else 0 := by rfl

@[simp]
theorem tRProb_coe {n : ℕ} (hn : 1 ≤ n) : (tRProb n : ℝ) = 1 / (4 * (n : ℝ)) := by
  simp [tRProb, hn]

private theorem one_sub_tRProb_pow_ge {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-5) * (1 - 5 / (4 * (n : ℝ) - 1)) ≤ (1 - (tRProb n : ℝ)) ^ (20 * n) := by
  rw [tRProb_coe hn]; have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 4 * (n : ℝ) - 1 := by linarith
  have hbase : Real.exp (-(1 / (4 * (n : ℝ) - 1))) ≤ 1 - 1 / (4 * (n : ℝ)) := by
    rw [Real.exp_neg, ← show (1 + 1 / (4 * (n : ℝ) - 1))⁻¹ = 1 - 1 / (4 * (n : ℝ)) by
      field_simp; ring]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (4 * (n : ℝ) - 1))])
  have hpow : Real.exp (-((20 * n : ℕ) : ℝ) / (4 * (n : ℝ) - 1)) ≤
      (1 - 1 / (4 * (n : ℝ))) ^ (20 * n) := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hbase (20 * n); rw [← Real.exp_nat_mul] at h1
    exact (le_of_eq (by congr 1; push_cast; ring)).trans h1
  have hsplit : -((20 * n : ℕ) : ℝ) / (4 * (n : ℝ) - 1) = -5 + -(5 / (4 * (n : ℝ) - 1)) := by
    field_simp; push_cast; ring
  have hlin : 1 - 5 / (4 * (n : ℝ) - 1) ≤ Real.exp (-(5 / (4 * (n : ℝ) - 1))) := by
    linarith [Real.add_one_le_exp (-(5 / (4 * (n : ℝ) - 1)))]
  exact (mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le).trans
    ((le_of_eq (by rw [← Real.exp_add, ← hsplit])).trans hpow)

private theorem integral_card_safeAbsorbers_eq {n : ℕ} (μ : Measure (Set (Board n)))
    [IsFiniteMeasure μ] (f : Set (Board n) → Finset (Board n)) (rc : Board n) :
    (∫ R', ((safeAbsorbers (f R') rc).card : ℝ) ∂μ) =
      ∑ xy : Board n, μ.real {R : Set (Board n) | xy ∈ safeAbsorbers (f R) rc} := by
  have hsum_fn : (fun R' : Set (Board n) => ((safeAbsorbers (f R') rc).card : ℝ)) =
      fun R' : Set (Board n) => ∑ xy : Board n, ({R : Set (Board n) |
        xy ∈ safeAbsorbers (f R) rc} : Set (Set (Board n))).indicator (fun _ => (1 : ℝ)) R' := by
    ext R'; rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine (Finset.sum_congr rfl fun xy hxy => by
      rw [Nat.cast_one, Set.indicator_of_mem]; exact hxy).trans
      (Finset.sum_subset (Finset.subset_univ _) fun xy _ hnot =>
        Set.indicator_of_notMem (by exact hnot) _)
  rw [hsum_fn, MeasureTheory.integral_finsetSum Finset.univ (fun _ _ => Integrable.of_finite)]
  exact Finset.sum_congr rfl fun xy _ =>
    MeasureTheory.integral_indicator_one (Set.toFinite _).measurableSet

/-- Expectation lower bound for $|\mathcal{S}_{\widetilde{R}}(r, c)|$ when $n \ge 60$
(`torus.tex:596-599`). -/
theorem integral_card_safeAbsorbers_nonThreatenedSet_ge {n : ℕ} (hn : 60 ≤ n) (rc : Board n) :
    2 * safeAbsorberBeta * (n : ℝ) - (10 / 3 * safeAbsorberBeta + 1) ≤
      ∫ R', ((safeAbsorbers (nonThreatenedSet (by classical exact R'.toFinset)) rc).card : ℝ)
        ∂setBer((Set.univ : Set (Board n)), tRProb n) := by
  rw [integral_card_safeAbsorbers_eq]
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let A : ℝ := 10 * safeAbsorberBeta / (n : ℝ) * (1 - 5 / (4 * (n : ℝ) - 1))
  let q : ℝ := (tRProb n : ℝ) ^ 5 * (1 - (tRProb n : ℝ)) ^ (20 * n)
  have hq : 0 ≤ q :=
    mul_nonneg (pow_nonneg (tRProb n).2.1 5) (pow_nonneg (sub_nonneg.mpr (tRProb n).2.2) _)
  have hprob_t : A ≤ ((n : ℝ) / 10) ^ 4 * q := by
    calc A = ((n : ℝ) / 10) ^ 4 * (tRProb n : ℝ) ^ 5 *
          (Real.exp (-5) * (1 - 5 / (4 * (n : ℝ) - 1))) := by
          dsimp [A]; rw [tRProb_coe hn1, safeAbsorberBeta_def, Real.exp_neg,
            show Real.exp (5 : ℝ) = (Real.exp 1) ^ 5 by rw [← Real.exp_nat_mul]; norm_num]
          field_simp; ring
      _ ≤ ((n : ℝ) / 10) ^ 4 * (tRProb n : ℝ) ^ 5 * (1 - (tRProb n : ℝ)) ^ (20 * n) :=
        mul_le_mul_of_nonneg_left (one_sub_tRProb_pow_ge hn1)
          (mul_nonneg (by positivity) (pow_nonneg (tRProb n).2.1 5))
      _ = ((n : ℝ) / 10) ^ 4 * q := by dsimp only [q]; ring
  have hsub_sum := Finset.sum_le_univ_sum_of_nonneg (s := balancedCandidates rc)
    (f := fun xy : Board n => (setBer((Set.univ : Set (Board n)), tRProb n)).real
      {R : Set (Board n) |
        xy ∈ safeAbsorbers (nonThreatenedSet (by classical exact R.toFinset)) rc})
    (fun _ => measureReal_nonneg)
  have hpoint : ∀ xy ∈ balancedCandidates rc, A - 1 / (n : ℝ) ^ 2 ≤
      (setBer((Set.univ : Set (Board n)), tRProb n)).real {R : Set (Board n) |
        xy ∈ safeAbsorbers (nonThreatenedSet (by classical exact R.toFinset)) rc} := by
    intro xy hxy; rw [mem_balancedCandidates_iff] at hxy
    rcases hxy with ⟨hb1, hb2, hnl⟩; rw [isBalanced_iff] at hb1 hb2
    have hprod : ((n : ℝ) / 10) ^ 4 ≤ ((farDiag1 (rc.1, xy.2)).card : ℝ) *
        ((farDiag2 (rc.1, xy.2)).card : ℝ) * ((farDiag1 (xy.1, rc.2)).card : ℝ) *
        ((farDiag2 (xy.1, rc.2)).card : ℝ) := by
      have := mul_le_mul (mul_le_mul hb1.1 hb1.2 (by positivity) (by positivity))
        (mul_le_mul hb2.1 hb2.2 (by positivity) (by positivity)) (by positivity) (by positivity)
      linarith [show ((n : ℝ) / 10) ^ 4 =
        ((n : ℝ) / 10 * ((n : ℝ) / 10)) * ((n : ℝ) / 10 * ((n : ℝ) / 10)) by ring]
    have hge1 := mul_le_mul_of_nonneg_right hprod hq
    have hprob := clm_safe_absorber_probability hn1 (tRProb n) hnl
    dsimp only [q] at hge1 hprob_t; linarith
  have hsum_cand : ((balancedCandidates rc).card : ℝ) * A -
      ((balancedCandidates rc).card : ℝ) * (1 / (n : ℝ) ^ 2) ≤
      ∑ xy ∈ balancedCandidates rc, (setBer((Set.univ : Set (Board n)), tRProb n)).real
        {R : Set (Board n) |
          xy ∈ safeAbsorbers (nonThreatenedSet (by classical exact R.toFinset)) rc} := by
    rw [← mul_sub, ← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hpoint
  have hfirst : (n : ℝ) ^ 2 / 5 * A ≤ ((balancedCandidates rc).card : ℝ) * A := by
    have h60 : (60 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hbeta := safeAbsorberBeta_pos
    exact mul_le_mul_of_nonneg_right (card_balancedCandidates_ge hn rc)
      (mul_nonneg (by positivity) (sub_nonneg.mpr (by rw [div_le_one (by linarith)]; linarith)))
  have hsecond : ((balancedCandidates rc).card : ℝ) * (1 / (n : ℝ) ^ 2) ≤ 1 := by
    have hle : ((balancedCandidates rc).card : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast (Finset.card_le_univ (balancedCandidates rc)).trans_eq (card_board n)
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans (le_of_eq (by field_simp))
  have hmain_ge : 2 * safeAbsorberBeta * (n : ℝ) - 10 / 3 * safeAbsorberBeta ≤
      (n : ℝ) ^ 2 / 5 * A := by
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hbeta := safeAbsorberBeta_pos
    have hrem : 10 * safeAbsorberBeta * (n : ℝ) / (4 * (n : ℝ) - 1) ≤
        10 / 3 * safeAbsorberBeta := by rw [div_le_iff₀ (by linarith)]; nlinarith
    rw [show (n : ℝ) ^ 2 / 5 * A = 2 * safeAbsorberBeta * (n : ℝ) -
      10 * safeAbsorberBeta * (n : ℝ) / (4 * (n : ℝ) - 1) by dsimp [A]; field_simp; ring]
    linarith
  linarith

/-- Strong safe-absorber form of Claim `clm:tR has lots of absorbers` (`torus.tex:538-606`): under
`setBer(Set.univ, tRProb n)`, every square has at least `safeAbsorberBeta * n` safe absorbers in
`nonThreatenedSet R.toFinset` with probability `1 - O(n^2 * exp (-c * n))`. -/
theorem clm_tR_has_lots_of_safe_absorbers :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (setBer((Set.univ : Set (Board n)), tRProb n)).real
          {R : Set (Board n) |
            ¬∀ rc : Board n, safeAbsorberBeta * n ≤
              ((safeAbsorbers (nonThreatenedSet (by classical exact R.toFinset)) rc).card : ℝ)} ≤
        2 * (n : ℝ) ^ 2 * Real.exp (-c * n) := by
  let C : ℝ := 10 / 3 * safeAbsorberBeta + 1
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C / safeAbsorberBeta)
  let D : ℝ := 200 + 20 / 3 * safeAbsorberBeta
  let c : ℝ := (safeAbsorberBeta / 2) ^ 2 / D
  have hD_pos : 0 < D := by positivity [safeAbsorberBeta_pos]
  refine ⟨c, by positivity [safeAbsorberBeta_pos], max 60 N₁, fun n hn => ?_⟩
  have hn60 : 60 ≤ n := (le_max_left 60 N₁).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let t : ℝ := (safeAbsorberBeta / 2) * (n : ℝ)
  have hC_lt : C < t := by
    have hlt : 2 * C / safeAbsorberBeta < (n : ℝ) :=
      hN₁.trans_le (by exact_mod_cast (le_max_right 60 N₁).trans hn)
    rw [div_lt_iff₀ safeAbsorberBeta_pos] at hlt; dsimp [t]; linarith
  let E (rc : Board n) : Set (Set (Board n)) := {R : Set (Board n) |
    t ≤ |((safeAbsorbers (nonThreatenedSet (by classical exact R.toFinset)) rc).card : ℝ) -
      ∫ R', ((safeAbsorbers (nonThreatenedSet (by classical exact R'.toFinset)) rc).card : ℝ)
        ∂setBer((Set.univ : Set (Board n)), tRProb n)|}
  have hcov : {R : Set (Board n) |
      ¬∀ rc : Board n, safeAbsorberBeta * n ≤
        ((safeAbsorbers (nonThreatenedSet (by classical exact R.toFinset)) rc).card : ℝ)} ⊆
      ⋃ rc : Board n, E rc := by
    intro R hR; rw [Set.mem_ofPred_eq, not_forall] at hR
    rcases hR with ⟨rc, hrc⟩; rw [not_le] at hrc
    have hint_ge := integral_card_safeAbsorbers_nonThreatenedSet_ge hn60 rc
    have hdiff : t ≤ (∫ R', ((safeAbsorbers (nonThreatenedSet
        (by classical exact R'.toFinset)) rc).card : ℝ)
          ∂setBer((Set.univ : Set (Board n)), tRProb n)) -
        ((safeAbsorbers (nonThreatenedSet (by classical exact R.toFinset)) rc).card : ℝ) := by
      dsimp [C, t] at hC_lt ⊢; linarith
    rw [Set.mem_iUnion]; refine ⟨rc, ?_⟩
    dsimp only [E]; rw [Set.mem_ofPred_eq, abs_sub_comm]; exact hdiff.trans (le_abs_self _)
  let den : ℝ := 2 * (Fintype.card (Board n) : ℝ) *
    (1 - (tRProb n : ℝ)) * (tRProb n : ℝ) * (20 : ℝ) ^ 2 + 2 * 20 * t / 3
  have hcard : (Fintype.card (Board n) : ℝ) = (n : ℝ) ^ 2 := by rw [card_board]; push_cast; rfl
  have hden_pos : 0 < den := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h1p : 0 < 1 - 1 / (4 * (n : ℝ)) :=
      sub_pos.mpr (by rw [div_lt_one (by positivity)]; linarith)
    dsimp only [den]; rw [hcard, tRProb_coe hn1]; positivity [safeAbsorberBeta_pos]
  have hden_le : den ≤ D * (n : ℝ) := by
    dsimp only [den]; rw [hcard, tRProb_coe hn1]
    have hterm1 : 2 * (n : ℝ) ^ 2 * (1 - 1 / (4 * (n : ℝ))) * (1 / (4 * (n : ℝ))) * 20 ^ 2 ≤
        2 * (n : ℝ) ^ 2 * 1 * (1 / (4 * (n : ℝ))) * 20 ^ 2 := by
      gcongr; exact sub_le_self 1 (by positivity)
    rw [show 2 * (n : ℝ) ^ 2 * 1 * (1 / (4 * (n : ℝ))) * 20 ^ 2 =
      200 * (n : ℝ) by field_simp; ring] at hterm1
    dsimp [D, t]; linarith
  have hexp_le : -t ^ 2 / den ≤ -c * (n : ℝ) := by
    rw [neg_div, neg_mul, neg_le_neg_iff]
    have hfrac := div_le_div_of_nonneg_left (sq_nonneg t) hden_pos hden_le
    have hc_eq : c * (n : ℝ) = t ^ 2 / (D * (n : ℝ)) := by dsimp [c, t]; field_simp
    linarith
  have htail : ∀ rc : Board n,
      (setBer((Set.univ : Set (Board n)), tRProb n)).real (E rc) ≤ 2 * Real.exp (-c * (n : ℝ)) :=
    fun rc => (measureReal_abs_sub_integral_ge_le_setBernoulli (tRProb n)
      (fun S : Finset (Board n) => ((safeAbsorbers (nonThreatenedSet S) rc).card : ℝ))
      (K := 20) (t := t) (by norm_num)
      (fun S i => abs_safeAbsorbers_nonThreatenedSet_insert_sub_le S i rc)
      (by positivity [safeAbsorberBeta_pos])).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))
  refine (measureReal_mono hcov).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  refine (Finset.sum_le_sum fun rc _ => htail rc).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, card_board, nsmul_eq_mul]; push_cast; ring

/-- Pure exponential form of `clm_tR_has_lots_of_safe_absorbers`. -/
theorem clm_tR_has_lots_of_safe_absorbers_exp :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (setBer((Set.univ : Set (Board n)), tRProb n)).real
          {R : Set (Board n) |
            ¬∀ rc : Board n, safeAbsorberBeta * n ≤
              ((safeAbsorbers (nonThreatenedSet (by classical exact R.toFinset)) rc).card : ℝ)} ≤
        Real.exp (-c * n) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := clm_tR_has_lots_of_safe_absorbers
  have hc2 : 0 < c / 2 := half_pos hc
  have hlim : Filter.Tendsto (fun n : ℕ => 2 * (n : ℝ) ^ 2 * Real.exp (-(c / 2) * (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc2)).const_mul (2 / (c / 2) ^ 2)
    rw [mul_zero] at h0; refine h0.congr fun n => ?_
    have hc0 : (c / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hc2.ne'
    simp only [Function.comp_def]; field_simp
  rw [Metric.tendsto_atTop] at hlim; obtain ⟨N₁, hN₁⟩ := hlim 1 zero_lt_one
  refine ⟨c / 2, hc2, max N₀ N₁, fun n hn => ?_⟩
  have h2 := hN₁ n ((le_max_right N₀ N₁).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  refine (hN₀ n ((le_max_left N₀ N₁).trans hn)).trans ?_
  rw [show -c * (n : ℝ) = -(c / 2) * (n : ℝ) + -(c / 2) * (n : ℝ) by ring, Real.exp_add,
    ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le h2.le

/-- Claim `clm:tR has lots of absorbers` (`torus.tex:538-606`): under
`setBer(Set.univ, tRProb n)`, `nonThreatenedSet R.toFinset` is `(safeAbsorberBeta * n)`-absorbing
with probability `1 - O(n^2 * exp (-c * n))`. -/
theorem clm_tR_has_lots_of_absorbers :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (setBer((Set.univ : Set (Board n)), tRProb n)).real
          {R : Set (Board n) |
            ¬IsAbsorbing n (safeAbsorberBeta * n)
              (nonThreatenedSet (by classical exact R.toFinset))} ≤
        2 * (n : ℝ) ^ 2 * Real.exp (-c * n) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := clm_tR_has_lots_of_safe_absorbers
  refine ⟨c, hc, N₀, fun n hn => (measureReal_mono ?_).trans (hN₀ n hn)⟩
  intro R hR; rw [Set.mem_ofPred_eq, isAbsorbing_iff] at hR
  exact fun hsafe => hR fun rc => (hsafe rc).trans <| by
    exact_mod_cast Finset.card_le_card (safeAbsorbers_subset_absorbers_of_toroidal
      (isPartialToroidalNQueens_nonThreatenedSet _) rc)

/-- Pure exponential form of `clm_tR_has_lots_of_absorbers`. -/
theorem clm_tR_has_lots_of_absorbers_exp :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (setBer((Set.univ : Set (Board n)), tRProb n)).real
          {R : Set (Board n) |
            ¬IsAbsorbing n (safeAbsorberBeta * n)
              (nonThreatenedSet (by classical exact R.toFinset))} ≤
        Real.exp (-c * n) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := clm_tR_has_lots_of_safe_absorbers_exp
  refine ⟨c, hc, N₀, fun n hn => (measureReal_mono ?_).trans (hN₀ n hn)⟩
  intro R hR; rw [Set.mem_ofPred_eq, isAbsorbing_iff] at hR
  exact fun hsafe => hR fun rc => (hsafe rc).trans <| by
    exact_mod_cast Finset.card_le_card (safeAbsorbers_subset_absorbers_of_toroidal
      (isPartialToroidalNQueens_nonThreatenedSet _) rc)

/-- Asymptotic w.h.p. convergence form of `clm_tR_has_lots_of_absorbers`. -/
theorem clm_tR_has_lots_of_absorbers_tendsto :
    Filter.Tendsto
      (fun n : ℕ => (setBer((Set.univ : Set (Board n)), tRProb n)).real
        {R : Set (Board n) | ¬IsAbsorbing n (safeAbsorberBeta * n)
          (nonThreatenedSet (by classical exact R.toFinset))})
      Filter.atTop (nhds 0) := by
  obtain ⟨c, hc, N₀, hN₀⟩ := clm_tR_has_lots_of_absorbers_exp
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
    (Filter.eventually_atTop.mpr ⟨N₀, hN₀⟩) ?_
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)

end Papers.arxiv_2105_11431

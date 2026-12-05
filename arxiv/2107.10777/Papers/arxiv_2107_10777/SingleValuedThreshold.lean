module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Towards a Practical,
   Budget-Oblivious Algorithm for the Adwords Problem under Small Bids", arXiv:2107.10777,
   https://arxiv.org/abs/2107.10777, DOI: https://doi.org/10.1007/s00453-026-01369-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10777.SingleValuedRun

/-!
# Deleted-Bidder Runs $\mathcal{R}_j$, Multiset Subset Lemmas, Truncated Thresholds, and $j$-Stars

Comparison between the full run $\mathcal{R}$ of Algorithm $\mathcal{A}_2$ on $G$ and the reduced
run $\mathcal{R}_j$ on $G_j$ (with advertiser $j$ removed) for `SINGLE-VALUED` (`arXiv:2107.10777`):
1. **Multisets (`Single-Valued.tex`, line 102)**: `svMultisetOfCount`, `svMultisetCount`,
   `svMultisetInter`.
2. **Run $\mathcal{R}_j$ and subset lemmas**:
   `svWithoutBidderCap`, `svWithoutBidderEdges`, `svHigherBidMultiset`, `svLowerBidMultiset`,
   `svMatchingWithout`, `svMatchingAtWithout`, `svUtilityWithout`, `svAvailMultiset*`, and
   `svNeighborMultiset*`, proving equality on $F_1$, containment on $F_2$, and $S_j \subseteq S$.
3. **Truncated threshold & $j$-stars**:
   `svTruncThreshold`, `IsJStar`, `IsSubJStar`, `SVNoSurpassing`, `svNoSurpassing_of_injOn`,
   `ae_rankMeasure_svNoSurpassing`, and `svTruncThreshold_le_svUtility`.

## Main declarations

- `svMultisetOfCount`, `svMultisetCount`, `svMultisetInter`, `svWithoutBidderCap`,
  `svWithoutBidderEdges`, `svHigherBidMultiset`, `svLowerBidMultiset`, `svMatchingWithout`,
  `svMatchingAtWithout`, `svUtilityWithout`, `svAvailMultiset*`, `svNeighborMultiset*`.
- `svAvailMultisetWithout_inter_higher`, `svAvailMultisetWithout_inter_lower_le`,
  `svNeighborMultisetWithout_inter_higher`, `svNeighborMultisetWithout_inter_lower_le`,
  `svNeighborMultisetWithout_le`, `svTruncThreshold`, `svTruncThreshold_mergeRankCoord_eq`,
  `measurable_svTruncThreshold`, `integrable_svTruncThreshold`.
- `IsJStar`, `IsSubJStar`, `svSubStarContribution`, `svStarContribution`, `SVNoSurpassing`,
  `svNoSurpassing_of_injOn`, `ae_rankMeasure_svNoSurpassing`, `svTruncThreshold_le_svUtility`.

## Source correspondence

- Multisets & runs $\mathcal{R}, \mathcal{R}_j$ (`Single-Valued.tex`, line 102 & ll. 96–107):
  `svMultisetOfCount`, `svWithoutBidderCap`, `svWithoutBidderEdges`, `svMatchingWithout`,
  `svAvailMultiset*`, `svNeighborMultiset*`, `svHigherBidMultiset`, `svLowerBidMultiset`.
- `\label{lem.S-subset-j}`, `\label{cor.S-subset-j}` (`Single-Valued.tex`, ll. 110–143):
  `svAvailMultisetWithout_inter_higher`, `svAvailMultisetWithout_inter_lower_le`,
  `svNeighborMultisetWithout_inter_higher`, `svNeighborMultisetWithout_inter_lower_le`,
  `svNeighborMultisetWithout_le`.
- `\label{def.threshold-Single}`, `\label{lem.u_e-Single}` (`Single-Valued.tex`, ll. 151–205):
  `svTruncThreshold`, `IsJStar`, `IsSubJStar`, `svStarContribution`, `SVNoSurpassing`,
  `svNoSurpassing_of_injOn`, `ae_rankMeasure_svNoSurpassing`, `svTruncThreshold_le_svUtility`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_10777

open MeasureTheory ProbabilityTheory Set Finset

/-! ### Advertiser-Multiplicity Multiset Operations (`Single-Valued.tex`, line 102) -/

section MultisetOps
variable {A : Type*}
/-- Constructs a `Multiset A` with prescribed multiplicity `c l` at each advertiser `l : A`. -/
def svMultisetOfCount [Fintype A] (c : A → ℕ) : Multiset A :=
  Finset.univ.val.bind fun l ↦ Multiset.replicate (c l) l
/-- Definitional unfolding of `svMultisetOfCount`. -/
theorem svMultisetOfCount_def [Fintype A] (c : A → ℕ) :
    svMultisetOfCount c = Finset.univ.val.bind fun l ↦ Multiset.replicate (c l) l := by rfl
/-- Multiplicity of `a : A` in a multiset `s : Multiset A` without requiring `[DecidableEq A]`. -/
def svMultisetCount (a : A) (s : Multiset A) : ℕ := @Multiset.count A (Classical.decEq A) a s
/-- Definitional unfolding of `svMultisetCount`. -/
theorem svMultisetCount_def (a : A) (s : Multiset A) :
    svMultisetCount a s = @Multiset.count A (Classical.decEq A) a s := by rfl
/-- Multiset intersection `s ∩ t` without requiring `[DecidableEq A]`. -/
def svMultisetInter (s t : Multiset A) : Multiset A :=
  @Inter.inter (Multiset A) (@Multiset.instInter A (Classical.decEq A)) s t
/-- Definitional unfolding of `svMultisetInter`. -/
theorem svMultisetInter_def (s t : Multiset A) : svMultisetInter s t =
    @Inter.inter (Multiset A) (@Multiset.instInter A (Classical.decEq A)) s t := by rfl

/-- Multiplicity of `a` in `svMultisetOfCount c` equals `c a`. -/
@[simp, grind =] theorem svMultisetCount_svMultisetOfCount [Fintype A] (c : A → ℕ) (a : A) :
    svMultisetCount a (svMultisetOfCount c) = c a := by
  classical
  let dec : DecidableEq A := inferInstance
  rw [svMultisetCount_def, svMultisetOfCount_def,
    show Classical.decEq A = dec from Subsingleton.elim _ _, Multiset.count_bind]
  simp only [Multiset.count_replicate]; change (∑ l : A, if l = a then c l else 0) = c a; simp

/-- Multiplicity in `svMultisetInter s t` is the minimum of the multiplicities in `s` and `t`. -/
@[simp, grind =] theorem svMultisetCount_svMultisetInter (a : A) (s t : Multiset A) :
    svMultisetCount a (svMultisetInter s t) =
      min (svMultisetCount a s) (svMultisetCount a t) := by
  classical
  let dec : DecidableEq A := inferInstance
  rw [svMultisetCount_def, svMultisetInter_def,
    show Classical.decEq A = dec from Subsingleton.elim _ _]; exact Multiset.count_inter a s t

/-- Positive multiplicity in `s` characterizes membership `a ∈ s`. -/
@[simp, grind =] theorem svMultisetCount_pos_iff_mem {a : A} {s : Multiset A} :
    0 < svMultisetCount a s ↔ a ∈ s := by
  classical
  let dec : DecidableEq A := inferInstance
  simpa only [svMultisetCount_def, show Classical.decEq A = dec from Subsingleton.elim _ _] using
    Multiset.count_pos

private lemma svMultiset_ext {s t : Multiset A} :
    (∀ a : A, svMultisetCount a s = svMultisetCount a t) → s = t := by
  classical
  let dec : DecidableEq A := inferInstance
  exact fun h ↦ Multiset.ext.mpr fun a ↦ by
    simpa only [svMultisetCount_def, show Classical.decEq A = dec from Subsingleton.elim _ _]
      using h a

private lemma svMultiset_le_iff {s t : Multiset A} :
    s ≤ t ↔ ∀ a : A, svMultisetCount a s ≤ svMultisetCount a t := by
  classical
  let dec : DecidableEq A := inferInstance
  simpa only [svMultisetCount_def, show Classical.decEq A = dec from Subsingleton.elim _ _] using
    Multiset.le_iff_count (s := s) (t := t)
end MultisetOps

/-! ### Deleted-Bidder Run $\mathcal{R}_j$ and Subset Lemmas -/

section RunsAndMultisets
variable {Q A : Type*}

/-- Capacity function for the reduced run $\mathcal{R}_j$: advertiser `j` has capacity `0`. -/
def svWithoutBidderCap (k : A → ℕ) (j l : A) : ℕ :=
  @ite ℕ (l = j) (Classical.propDecidable _) 0 (k l)
/-- Definitional unfolding of `svWithoutBidderCap`. -/
theorem svWithoutBidderCap_def (k : A → ℕ) (j l : A) :
    svWithoutBidderCap k j l = @ite ℕ (l = j) (Classical.propDecidable _) 0 (k l) := by rfl
/-- In `svWithoutBidderCap k j`, advertiser `j` has capacity `0`. -/
@[simp, grind =] theorem svWithoutBidderCap_self (k : A → ℕ) (j : A) :
    svWithoutBidderCap k j j = 0 := by simp [svWithoutBidderCap_def]
/-- For `l ≠ j`, `svWithoutBidderCap k j l` equals `k l`. -/
@[simp, grind =] theorem svWithoutBidderCap_of_ne (k : A → ℕ) {j l : A} (hlj : l ≠ j) :
    svWithoutBidderCap k j l = k l := by simp [svWithoutBidderCap_def, hlj]

/-- Edge set of the subgraph $G_j$ obtained by deleting advertiser `j : A`. -/
def svWithoutBidderEdges (E : Set (Q × A)) (j : A) : Set (Q × A) := {e ∈ E | e.2 ≠ j}
/-- Definitional unfolding of `svWithoutBidderEdges`. -/
theorem svWithoutBidderEdges_def (E : Set (Q × A)) (j : A) :
    svWithoutBidderEdges E j = {e ∈ E | e.2 ≠ j} := by rfl
/-- Membership characterization for `svWithoutBidderEdges`. -/
@[simp, grind =] theorem mem_svWithoutBidderEdges {E : Set (Q × A)} {j : A} {e : Q × A} :
    e ∈ svWithoutBidderEdges E j ↔ e ∈ E ∧ e.2 ≠ j := by rfl

section FiniteRuns
variable [Fintype Q] [Fintype A]

/-- Multiset $F_1$ containing `k l` copies of each advertiser `l` strictly beating `j`. -/
def svHigherBidMultiset (b k : A → ℕ) (w : A → ℝ) (j : A) : Multiset A :=
  svMultisetOfCount fun l ↦
    @ite ℕ (svEffectiveBid b w j < svEffectiveBid b w l) (Classical.propDecidable _) (k l) 0
/-- Definitional unfolding of `svHigherBidMultiset`. -/
theorem svHigherBidMultiset_def (b k : A → ℕ) (w : A → ℝ) (j : A) :
    svHigherBidMultiset b k w j = svMultisetOfCount fun l ↦
      @ite ℕ (svEffectiveBid b w j < svEffectiveBid b w l) (Classical.propDecidable _) (k l) 0 := by
  rfl

/-- Multiset $F_2$ containing `k l` copies of each advertiser `l` strictly below `j`. -/
def svLowerBidMultiset (b k : A → ℕ) (w : A → ℝ) (j : A) : Multiset A :=
  svMultisetOfCount fun l ↦
    @ite ℕ (svEffectiveBid b w l < svEffectiveBid b w j) (Classical.propDecidable _) (k l) 0
/-- Definitional unfolding of `svLowerBidMultiset`. -/
theorem svLowerBidMultiset_def (b k : A → ℕ) (w : A → ℝ) (j : A) :
    svLowerBidMultiset b k w j = svMultisetOfCount fun l ↦
      @ite ℕ (svEffectiveBid b w l < svEffectiveBid b w j) (Classical.propDecidable _) (k l) 0 := by
  rfl

section FixedRun
variable (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ) (w : A → ℝ)
  (ρ : Fin (Fintype.card Q) ≃ Q)

/-- Full matching produced by the reduced run $\mathcal{R}_j$ on $G_j$ (without advertiser `j`). -/
def svMatchingWithout (j : A) : Finset (Q × A) :=
  svMatching tie (svWithoutBidderEdges E j) b (svWithoutBidderCap k j) w ρ
/-- Definitional unfolding of `svMatchingWithout`. -/
theorem svMatchingWithout_def (j : A) :
    svMatchingWithout tie E b k w ρ j =
      svMatching tie (svWithoutBidderEdges E j) b (svWithoutBidderCap k j) w ρ := by rfl

/-- Prefix matching produced by the reduced run $\mathcal{R}_j$ just before step `m`. -/
def svMatchingAtWithout (j : A) (m : ℕ) : Finset (Q × A) :=
  svMatchingAt tie (svWithoutBidderEdges E j) b (svWithoutBidderCap k j) w ρ m
/-- Definitional unfolding of `svMatchingAtWithout`. -/
theorem svMatchingAtWithout_def (j : A) (m : ℕ) :
    svMatchingAtWithout tie E b k w ρ j m =
      svMatchingAt tie (svWithoutBidderEdges E j) b (svWithoutBidderCap k j) w ρ m := by rfl

/-- Utility `ut_i` accrued by query `i : Q` in the reduced run $\mathcal{R}_j$. -/
def svUtilityWithout (j : A) (i : Q) : ℝ :=
  svMatchingUtility b w (svMatchingWithout tie E b k w ρ j) i
/-- Definitional unfolding of `svUtilityWithout`. -/
theorem svUtilityWithout_def (j : A) (i : Q) :
    svUtilityWithout tie E b k w ρ j i =
      svMatchingUtility b w (svMatchingWithout tie E b k w ρ j) i := by rfl

/-- Zeroing advertiser `j`'s capacity on `E` yields the exact same prefix execution as $G_j$. -/
theorem svMatchingAt_withoutCap_eq_without (j : A) (m : ℕ) :
    svMatchingAt tie E b (svWithoutBidderCap k j) w ρ m =
      svMatchingAtWithout tie E b k w ρ j m := by
  induction m with
  | zero => simp [svMatchingAtWithout_def]
  | succ m ih =>
      by_cases hm : m < Fintype.card Q
      · rw [svMatchingAtWithout_def, svMatchingAt_succ_of_lt _ _ _ _ _ _ hm,
          svMatchingAt_succ_of_lt _ _ _ _ _ _ hm, ← svMatchingAtWithout_def, ih, svStep_def,
          svStep_def]
        have hch : svStepChoice tie b w {a : A | (ρ ⟨m, hm⟩, a) ∈ E}
              (fun a ↦ svWithoutBidderCap k j a -
                (matchedQueriesFor (svMatchingAtWithout tie E b k w ρ j m) a).card) =
            svStepChoice tie b w {a : A | (ρ ⟨m, hm⟩, a) ∈ svWithoutBidderEdges E j}
              (fun a ↦ svWithoutBidderCap k j a -
                (matchedQueriesFor (svMatchingAtWithout tie E b k w ρ j m) a).card) := by
          rw [svStepChoice_def, svStepChoice_def]
          exact chooseBest_congr tie (fun a ↦ by
            simp only [Set.mem_ofPred_eq, mem_svWithoutBidderEdges]
            by_cases haj : a = j <;> simp [haj]) fun _ _ ↦ rfl
        rw [hch]
      · rw [svMatchingAtWithout_def, svMatchingAt_succ_of_ge _ _ _ _ _ _ (Nat.le_of_not_lt hm),
          svMatchingAt_succ_of_ge _ _ _ _ _ _ (Nat.le_of_not_lt hm), ← svMatchingAtWithout_def, ih]

/-- Multiset $T(t)$ of available advertiser copies just before query `ρ t` in run $\mathcal{R}$. -/
def svAvailMultiset (t : Fin (Fintype.card Q)) : Multiset A :=
  svMultisetOfCount fun l ↦ k l - (matchedQueriesFor (svMatchingAt tie E b k w ρ t.val) l).card
/-- Definitional unfolding of `svAvailMultiset`. -/
theorem svAvailMultiset_def (t : Fin (Fintype.card Q)) :
    svAvailMultiset tie E b k w ρ t = svMultisetOfCount fun l ↦
      k l - (matchedQueriesFor (svMatchingAt tie E b k w ρ t.val) l).card := by rfl

/-- Multiset $T_j(t)$ of available advertiser copies just before query `ρ t` in $\mathcal{R}_j$. -/
def svAvailMultisetWithout (j : A) (t : Fin (Fintype.card Q)) : Multiset A :=
  svMultisetOfCount fun l ↦ svWithoutBidderCap k j l -
    (matchedQueriesFor (svMatchingAtWithout tie E b k w ρ j t.val) l).card
/-- Definitional unfolding of `svAvailMultisetWithout`. -/
theorem svAvailMultisetWithout_def (j : A) (t : Fin (Fintype.card Q)) :
    svAvailMultisetWithout tie E b k w ρ j t = svMultisetOfCount fun l ↦
      svWithoutBidderCap k j l -
        (matchedQueriesFor (svMatchingAtWithout tie E b k w ρ j t.val) l).card := by rfl

/-- Multiset $S(t)$ of available neighbor copies of query `ρ t` in run $\mathcal{R}$. -/
def svNeighborMultiset (t : Fin (Fintype.card Q)) : Multiset A :=
  svMultisetOfCount fun l ↦ @ite ℕ ((ρ t, l) ∈ E) (Classical.propDecidable _)
    (k l - (matchedQueriesFor (svMatchingAt tie E b k w ρ t.val) l).card) 0
/-- Definitional unfolding of `svNeighborMultiset`. -/
theorem svNeighborMultiset_def (t : Fin (Fintype.card Q)) :
    svNeighborMultiset tie E b k w ρ t = svMultisetOfCount fun l ↦
      @ite ℕ ((ρ t, l) ∈ E) (Classical.propDecidable _)
        (k l - (matchedQueriesFor (svMatchingAt tie E b k w ρ t.val) l).card) 0 := by rfl

/-- Multiset $S_j(t)$ of available neighbor copies of query `ρ t` in run $\mathcal{R}_j$. -/
def svNeighborMultisetWithout (j : A) (t : Fin (Fintype.card Q)) : Multiset A :=
  svMultisetOfCount fun l ↦ @ite ℕ ((ρ t, l) ∈ svWithoutBidderEdges E j) (Classical.propDecidable _)
    (svWithoutBidderCap k j l -
      (matchedQueriesFor (svMatchingAtWithout tie E b k w ρ j t.val) l).card) 0
/-- Definitional unfolding of `svNeighborMultisetWithout`. -/
theorem svNeighborMultisetWithout_def (j : A) (t : Fin (Fintype.card Q)) :
    svNeighborMultisetWithout tie E b k w ρ j t = svMultisetOfCount fun l ↦
      @ite ℕ ((ρ t, l) ∈ svWithoutBidderEdges E j) (Classical.propDecidable _)
        (svWithoutBidderCap k j l -
          (matchedQueriesFor (svMatchingAtWithout tie E b k w ρ j t.val) l).card) 0 := by rfl

/-- `svNeighborMultisetWithout` equals `svNeighborMultiset` on $G_j$ with `svWithoutBidderCap`. -/
theorem svNeighborMultisetWithout_eq_svNeighborMultiset (j : A) (t : Fin (Fintype.card Q)) :
    svNeighborMultisetWithout tie E b k w ρ j t =
      svNeighborMultiset tie (svWithoutBidderEdges E j) b (svWithoutBidderCap k j) w ρ t := by
  rw [svNeighborMultisetWithout_def, svNeighborMultiset_def]; simp_rw [svMatchingAtWithout_def]

/-- Membership characterization for `svNeighborMultiset`. -/
theorem mem_svNeighborMultiset_iff (t : Fin (Fintype.card Q)) (l : A) :
    l ∈ svNeighborMultiset tie E b k w ρ t ↔
      (ρ t, l) ∈ E ∧ (matchedQueriesFor (svMatchingAt tie E b k w ρ t.val) l).card < k l := by
  rw [← svMultisetCount_pos_iff_mem, svNeighborMultiset_def, svMultisetCount_svMultisetOfCount]
  split_ifs with hE <;> simp [hE]

/-- Membership characterization for `svNeighborMultisetWithout`. -/
theorem mem_svNeighborMultisetWithout_iff (j : A) (t : Fin (Fintype.card Q)) (l : A) :
    l ∈ svNeighborMultisetWithout tie E b k w ρ j t ↔
      (ρ t, l) ∈ svWithoutBidderEdges E j ∧
        (matchedQueriesFor (svMatchingAtWithout tie E b k w ρ j t.val) l).card <
          svWithoutBidderCap k j l := by
  rw [← svMultisetCount_pos_iff_mem, svNeighborMultisetWithout_def,
    svMultisetCount_svMultisetOfCount]
  split_ifs with hE <;> simp [hE]
end FixedRun

omit [Fintype Q] in
private lemma svStepChoice_eq_some_iff_of_injOn (tie : A → ℕ) (E : Set (Q × A)) (b cap : A → ℕ)
    (w : A → ℝ) (heb : Set.InjOn (svEffectiveBid b w) {l : A | 0 < cap l})
    (M : Finset (Q × A)) (i : Q) (a : A) :
    svStepChoice tie b w {l : A | (i, l) ∈ E}
        (fun l ↦ cap l - (matchedQueriesFor M l).card) = some a ↔
      ((i, a) ∈ E ∧ (matchedQueriesFor M a).card < cap a) ∧
        ∀ l : A, (i, l) ∈ E → (matchedQueriesFor M l).card < cap l → l ≠ a →
          svEffectiveBid b w l < svEffectiveBid b w a := by
  rw [svStepChoice_def]; constructor
  · intro h
    have hmem := mem_of_chooseBest_eq_some h
    have haPos : 0 < cap a := lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_sub_pos hmem.2)
    refine ⟨⟨hmem.1, Nat.lt_of_sub_pos hmem.2⟩, fun l hlE hlC hne ↦ lt_of_le_of_ne
      (score_le_of_chooseBest_eq_some h (k := l) (by simp [Set.mem_ofPred_eq, hlE, hlC])) ?_⟩
    exact fun hEq ↦ hne (heb (lt_of_le_of_lt (Nat.zero_le _) hlC) haPos hEq)
  · rintro ⟨⟨haE, haC⟩, hall⟩
    refine chooseBest_eq_some_of_forall_lt tie (j := a)
      (by simp [Set.mem_ofPred_eq, haE, haC]) fun l hl hne ↦ ?_
    simp only [Set.mem_ofPred_eq] at hl; exact hall l hl.1 (Nat.lt_of_sub_pos hl.2) hne

section SubsetProofs
variable (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ) (w : A → ℝ)
  (ρ : Fin (Fintype.card Q) ≃ Q)

private lemma svMatchingAt_without_induction (j : A)
    (heb : Set.InjOn (svEffectiveBid b w) {a : A | 0 < k a}) (m : ℕ) :
    (∀ l, svEffectiveBid b w j < svEffectiveBid b w l →
      (matchedQueriesFor (svMatchingAtWithout tie E b k w ρ j m) l).card =
        (matchedQueriesFor (svMatchingAt tie E b k w ρ m) l).card) ∧
    (∀ l, svEffectiveBid b w l < svEffectiveBid b w j →
      (matchedQueriesFor (svMatchingAt tie E b k w ρ m) l).card ≤
        (matchedQueriesFor (svMatchingAtWithout tie E b k w ρ j m) l).card) := by
  by_cases hkj : k j = 0
  · have hcap : svWithoutBidderCap k j = k := funext fun l ↦ by
      by_cases h : l = j <;> simp [h, hkj]
    have hEq : svMatchingAtWithout tie E b k w ρ j m = svMatchingAt tie E b k w ρ m := by
      rw [← svMatchingAt_withoutCap_eq_without, hcap]
    rw [hEq]; exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ le_rfl⟩
  · have hkjPos : 0 < k j := Nat.pos_of_ne_zero hkj
    have hebWj : Set.InjOn (svEffectiveBid b w) {a : A | 0 < svWithoutBidderCap k j a} :=
      heb.mono fun a ha ↦ by
        by_cases haj : a = j <;> [ (subst haj; simp at ha);
          simpa [svWithoutBidderCap_of_ne k haj] using ha ]
    induction m with
    | zero => simp [svMatchingAtWithout_def]
    | succ m ih =>
        by_cases hm : m < Fintype.card Q
        · let i := ρ ⟨m, hm⟩; let M := svMatchingAt tie E b k w ρ m
          let Mj := svMatchingAtWithout tie E b k w ρ j m
          have hSt : ∀ a, svEffectiveBid b w j < svEffectiveBid b w a →
              (svStepChoice tie b w {l | (i, l) ∈ svWithoutBidderEdges E j}
                  (fun l ↦ svWithoutBidderCap k j l - (matchedQueriesFor Mj l).card) = some a ↔
                svStepChoice tie b w {l | (i, l) ∈ E}
                  (fun l ↦ k l - (matchedQueriesFor M l).card) = some a) := fun a haH ↦ by
            have haj : a ≠ j := fun h ↦ by subst h; exact lt_irrefl _ haH
            rw [svStepChoice_eq_some_iff_of_injOn tie _ _ _ _ hebWj,
              svStepChoice_eq_some_iff_of_injOn tie _ _ _ _ heb]
            refine and_congr (by simp [M, Mj, mem_svWithoutBidderEdges, haj, ih.1 a haH])
              ⟨fun hall l hlE hlC hne ↦ ?_, fun hall l hlE hlC hne ↦ ?_⟩ <;>
              by_cases hh : svEffectiveBid b w j < svEffectiveBid b w l
            · have hlj : l ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hh
              exact hall l ⟨hlE, hlj⟩
                (by rw [svWithoutBidderCap_of_ne k hlj, ih.1 l hh]; exact hlC) hne
            · exact lt_of_le_of_lt (not_lt.mp hh) haH
            · exact hall l hlE.1
                (by rw [svWithoutBidderCap_of_ne k hlE.2, ih.1 l hh] at hlC; exact hlC) hne
            · exact lt_of_le_of_lt (not_lt.mp hh) haH
          rw [svMatchingAt_succ_of_lt tie E b k w ρ hm,
            show svMatchingAtWithout tie E b k w ρ j (m + 1) =
                svStep tie (svWithoutBidderEdges E j) b (svWithoutBidderCap k j) w i Mj from by
              rw [svMatchingAtWithout_def]; exact svMatchingAt_succ_of_lt tie _ b _ w ρ hm]
          refine ⟨fun l hlH ↦ ?_, fun l hlL ↦ ?_⟩
          · have bM := matchedQueriesFor_svStep_card tie E b k w i M
              (notMem_svMatchingAt_step tie E b k w ρ m hm) l
            have bMj := matchedQueriesFor_svStep_card tie (svWithoutBidderEdges E j) b
              (svWithoutBidderCap k j) w i Mj (notMem_svMatchingAt_step tie _ b _ w ρ m hm) l
            by_cases hch : svStepChoice tie b w {a | (i, a) ∈ E}
                (fun a ↦ k a - (matchedQueriesFor M a).card) = some l
            · rw [bMj.2.2.1 ((hSt l hlH).mpr hch), bM.2.2.1 hch, ih.1 l hlH]
            · rw [bMj.2.2.2 (fun h ↦ hch ((hSt l hlH).mp h)), bM.2.2.2 hch, ih.1 l hlH]
          · have bM := matchedQueriesFor_svStep_card tie E b k w i M
              (notMem_svMatchingAt_step tie E b k w ρ m hm) l
            have bMj := matchedQueriesFor_svStep_card tie (svWithoutBidderEdges E j) b
              (svWithoutBidderCap k j) w i Mj (notMem_svMatchingAt_step tie _ b _ w ρ m hm) l
            rcases lt_or_eq_of_le (ih.2 l hlL) with hlt | heq
            · exact le_trans bM.2.1 (le_trans hlt bMj.1)
            · by_cases hch : svStepChoice tie b w {a | (i, a) ∈ E}
                  (fun a ↦ k a - (matchedQueriesFor M a).card) = some l
              · have hlj : l ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlL
                have hlAv := (svStepChoice_eq_some_iff_of_injOn tie _ _ _ _ heb M i l).mp hch
                have hchMj : svStepChoice tie b w {a | (i, a) ∈ svWithoutBidderEdges E j}
                    (fun a ↦ svWithoutBidderCap k j a - (matchedQueriesFor Mj a).card) =
                      some l := by
                  rw [svStepChoice_eq_some_iff_of_injOn tie _ _ _ _ hebWj]
                  refine ⟨⟨⟨hlAv.1.1, hlj⟩, by
                    rw [svWithoutBidderCap_of_ne k hlj, ← heq]; exact hlAv.1.2⟩,
                    fun a haE haC hne ↦ ?_⟩
                  have haPos : 0 < k a := by
                    have hltC := lt_of_le_of_lt (Nat.zero_le _) haC
                    rwa [svWithoutBidderCap_of_ne k haE.2] at hltC
                  have haNH : ¬ svEffectiveBid b w j < svEffectiveBid b w a := fun haH ↦ by
                    have haM : (matchedQueriesFor M a).card < k a := by
                      rw [← ih.1 a haH]; simpa [svWithoutBidderCap_of_ne k haE.2] using haC
                    linarith [hlAv.2 a haE.1 haM fun h ↦ by
                      subst h; exact lt_irrefl _ (lt_trans hlL haH)]
                  exact hlAv.2 a haE.1 (lt_of_le_of_lt
                    (ih.2 a (lt_of_le_of_ne (not_lt.mp haNH)
                      fun h ↦ haE.2 (heb haPos hkjPos h)))
                    (by simpa [svWithoutBidderCap_of_ne k haE.2] using haC)) hne
                rw [bM.2.2.1 hch, bMj.2.2.1 hchMj, heq]
              · rw [bM.2.2.2 hch, heq]; exact bMj.1
        · rw [svMatchingAtWithout_def, svMatchingAt_succ_of_ge _ _ _ _ _ _ (Nat.le_of_not_lt hm),
            svMatchingAt_succ_of_ge _ _ _ _ _ _ (Nat.le_of_not_lt hm), ← svMatchingAtWithout_def]
          exact ih

private lemma svWithoutCount_higher (j : A) (t : Fin (Fintype.card Q))
    (heb : Set.InjOn (svEffectiveBid b w) {a : A | 0 < k a}) {l : A}
    (hh : svEffectiveBid b w j < svEffectiveBid b w l) :
    svWithoutBidderCap k j l -
        (matchedQueriesFor (svMatchingAtWithout tie E b k w ρ j t.val) l).card =
      k l - (matchedQueriesFor (svMatchingAt tie E b k w ρ t.val) l).card := by
  have hlj : l ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hh
  rw [svWithoutBidderCap_of_ne k hlj,
    (svMatchingAt_without_induction tie E b k w ρ j heb t.val).1 l hh]

private lemma svWithoutCount_lower (j : A) (t : Fin (Fintype.card Q))
    (heb : Set.InjOn (svEffectiveBid b w) {a : A | 0 < k a}) {l : A}
    (hl : svEffectiveBid b w l < svEffectiveBid b w j) :
    svWithoutBidderCap k j l -
        (matchedQueriesFor (svMatchingAtWithout tie E b k w ρ j t.val) l).card ≤
      k l - (matchedQueriesFor (svMatchingAt tie E b k w ρ t.val) l).card := by
  have hlj : l ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hl
  rw [svWithoutBidderCap_of_ne k hlj]
  exact Nat.sub_le_sub_left ((svMatchingAt_without_induction tie E b k w ρ j heb t.val).2 l hl) _

/-- Lemma `\label{lem.S-subset-j}` (part 1): `(T_j(t) ∩ F_1) = (T(t) ∩ F_1)`. -/
theorem svAvailMultisetWithout_inter_higher (j : A) (t : Fin (Fintype.card Q))
    (heb : Set.InjOn (svEffectiveBid b w) {a : A | 0 < k a}) :
    svMultisetInter (svAvailMultisetWithout tie E b k w ρ j t) (svHigherBidMultiset b k w j) =
      svMultisetInter (svAvailMultiset tie E b k w ρ t) (svHigherBidMultiset b k w j) := by
  refine svMultiset_ext fun l ↦ ?_
  simp only [svMultisetCount_svMultisetInter, svAvailMultisetWithout_def, svAvailMultiset_def,
    svHigherBidMultiset_def, svMultisetCount_svMultisetOfCount]
  split_ifs with hh <;> [rw [svWithoutCount_higher tie E b k w ρ j t heb hh]; simp]

/-- Lemma `\label{lem.S-subset-j}` (part 2): `(T_j(t) ∩ F_2) ⊆ (T(t) ∩ F_2)`. -/
theorem svAvailMultisetWithout_inter_lower_le (j : A) (t : Fin (Fintype.card Q))
    (heb : Set.InjOn (svEffectiveBid b w) {a : A | 0 < k a}) :
    svMultisetInter (svAvailMultisetWithout tie E b k w ρ j t) (svLowerBidMultiset b k w j) ≤
      svMultisetInter (svAvailMultiset tie E b k w ρ t) (svLowerBidMultiset b k w j) := by
  rw [svMultiset_le_iff]; intro l
  simp only [svMultisetCount_svMultisetInter, svAvailMultisetWithout_def, svAvailMultiset_def,
    svLowerBidMultiset_def, svMultisetCount_svMultisetOfCount]
  split_ifs with hl <;> [exact min_le_min_right _ (svWithoutCount_lower tie E b k w ρ j t heb hl);
    simp]

/-- Corollary `\label{cor.S-subset-j}` (part 1): `(S_j(t) ∩ F_1) = (S(t) ∩ F_1)`. -/
theorem svNeighborMultisetWithout_inter_higher (j : A) (t : Fin (Fintype.card Q))
    (heb : Set.InjOn (svEffectiveBid b w) {a : A | 0 < k a}) :
    svMultisetInter (svNeighborMultisetWithout tie E b k w ρ j t) (svHigherBidMultiset b k w j) =
      svMultisetInter (svNeighborMultiset tie E b k w ρ t) (svHigherBidMultiset b k w j) := by
  refine svMultiset_ext fun l ↦ ?_
  simp only [svMultisetCount_svMultisetInter, svNeighborMultisetWithout_def, svNeighborMultiset_def,
    svHigherBidMultiset_def, svMultisetCount_svMultisetOfCount]
  by_cases hh : svEffectiveBid b w j < svEffectiveBid b w l
  · have hlj : l ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hh
    by_cases hE : (ρ t, l) ∈ E <;> simp [hh, hE, hlj,
      (svMatchingAt_without_induction tie E b k w ρ j heb t.val).1 l hh]
  · simp [hh]

/-- Corollary `\label{cor.S-subset-j}` (part 2): `(S_j(t) ∩ F_2) ⊆ (S(t) ∩ F_2)`. -/
theorem svNeighborMultisetWithout_inter_lower_le (j : A) (t : Fin (Fintype.card Q))
    (heb : Set.InjOn (svEffectiveBid b w) {a : A | 0 < k a}) :
    svMultisetInter (svNeighborMultisetWithout tie E b k w ρ j t) (svLowerBidMultiset b k w j) ≤
      svMultisetInter (svNeighborMultiset tie E b k w ρ t) (svLowerBidMultiset b k w j) := by
  rw [svMultiset_le_iff]; intro l
  simp only [svMultisetCount_svMultisetInter, svNeighborMultisetWithout_def, svNeighborMultiset_def,
    svLowerBidMultiset_def, svMultisetCount_svMultisetOfCount]
  by_cases hl : svEffectiveBid b w l < svEffectiveBid b w j
  · have hlj : l ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hl
    by_cases hE : (ρ t, l) ∈ E
    · simp [hE, hlj, hl]
      have hle := (svMatchingAt_without_induction tie E b k w ρ j heb t.val).2 l hl; omega
    · simp [hE, hl, mem_svWithoutBidderEdges]
  · simp [hl]

/-- Corollary `\label{cor.S-subset-j}` (part 3): `S_j(t) ⊆ S(t)`. -/
theorem svNeighborMultisetWithout_le (j : A) (t : Fin (Fintype.card Q))
    (heb : Set.InjOn (svEffectiveBid b w) {a : A | 0 < k a}) :
    svNeighborMultisetWithout tie E b k w ρ j t ≤ svNeighborMultiset tie E b k w ρ t := by
  rw [svMultiset_le_iff]; intro l
  simp only [svNeighborMultisetWithout_def, svNeighborMultiset_def,
    svMultisetCount_svMultisetOfCount]
  by_cases hkj : k j = 0
  · have hcap : svWithoutBidderCap k j = k := funext fun a ↦ by
      by_cases h : a = j <;> simp [h, hkj]
    have hEq : svMatchingAtWithout tie E b k w ρ j t.val = svMatchingAt tie E b k w ρ t.val := by
      rw [← svMatchingAt_withoutCap_eq_without, hcap]
    by_cases hlj : l = j
    · subst hlj; simp [mem_svWithoutBidderEdges]
    · split_ifs with h1 h2
      · rw [svWithoutBidderCap_of_ne k hlj, hEq]
      · exact absurd (mem_svWithoutBidderEdges.mp h1).1 h2
      · exact Nat.zero_le _
      · exact Nat.zero_le _
  · have hkjPos : 0 < k j := Nat.pos_of_ne_zero hkj
    by_cases hlj : l = j
    · subst hlj; simp [mem_svWithoutBidderEdges]
    · split_ifs with h1 h2
      · by_cases hkl : k l = 0
        · simp [svWithoutBidderCap_of_ne k hlj, hkl]
        · have hklPos : 0 < k l := Nat.pos_of_ne_zero hkl
          rcases lt_trichotomy (svEffectiveBid b w l) (svEffectiveBid b w j) with hl | heq | hh
          · exact svWithoutCount_lower tie E b k w ρ j t heb hl
          · exact absurd (heb hklPos hkjPos heq) hlj
          · rw [svWithoutCount_higher tie E b k w ρ j t heb hh]
      · exact absurd (mem_svWithoutBidderEdges.mp h1).1 h2
      · exact Nat.zero_le _
      · exact Nat.zero_le _
end SubsetProofs
end FiniteRuns
end RunsAndMultisets

/-! ### $j$-Stars, Truncated Thresholds, No-Surpassing, and Utility Domination -/

section JStarDefinitions
/-- A `j`-star `(j; i_1, ..., i_{k j})`. -/
def IsJStar {Q A : Type*} (E : Set (Q × A)) (k : A → ℕ) (j : A) (iSeq : Fin (k j) → Q) : Prop :=
  Function.Injective iSeq ∧ ∀ l : Fin (k j), (iSeq l, j) ∈ E
/-- Equivalence unfolding `IsJStar`. -/
@[simp, grind =] theorem isJStar_iff {Q A : Type*} {E : Set (Q × A)} {k : A → ℕ} {j : A}
    {iSeq : Fin (k j) → Q} :
    IsJStar E k j iSeq ↔ Function.Injective iSeq ∧ ∀ l : Fin (k j), (iSeq l, j) ∈ E := by rfl
/-- A partial `j`-star of size `m ≤ k j`: `m` pairwise distinct queries adjacent to `j` in `E`. -/
def IsSubJStar {Q A : Type*} (E : Set (Q × A)) (k : A → ℕ) (j : A) (m : ℕ)
    (iSeq : Fin m → Q) : Prop :=
  m ≤ k j ∧ Function.Injective iSeq ∧ ∀ l : Fin m, (iSeq l, j) ∈ E
/-- Equivalence unfolding `IsSubJStar`. -/
@[simp, grind =] theorem isSubJStar_iff {Q A : Type*} {E : Set (Q × A)} {k : A → ℕ} {j : A} {m : ℕ}
    {iSeq : Fin m → Q} :
    IsSubJStar E k j m iSeq ↔
      m ≤ k j ∧ Function.Injective iSeq ∧ ∀ l : Fin m, (iSeq l, j) ∈ E := by rfl
/-- Every full `j`-star (`IsJStar`) is an `IsSubJStar` of size `m = k j`. -/
theorem IsJStar.isSubJStar {Q A : Type*} {E : Set (Q × A)} {k : A → ℕ} {j : A}
    {iSeq : Fin (k j) → Q} (h : IsJStar E k j iSeq) : IsSubJStar E k j (k j) iSeq := by
  rw [isJStar_iff] at h; exact isSubJStar_iff.mpr ⟨le_rfl, h.1, h.2⟩
end JStarDefinitions

section ThresholdAndNoSurpassing
variable {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ)

section StarContribution
variable (ρ : Fin (Fintype.card Q) ≃ Q)
/-- Expected contribution `E[r_j] + ∑ l : Fin m, E[u_{i_l}]` of `m` queries adjacent to `j`. -/
def svSubStarContribution (j : A) (m : ℕ) (iSeq : Fin m → Q) : ℝ :=
  (∫ w, svRevenue tie E b k w ρ j ∂rankMeasure A) +
    ∑ l : Fin m, ∫ w, svUtility tie E b k w ρ (iSeq l) ∂rankMeasure A
/-- Definitional unfolding of `svSubStarContribution`. -/
theorem svSubStarContribution_def (j : A) (m : ℕ) (iSeq : Fin m → Q) :
    svSubStarContribution tie E b k ρ j m iSeq =
      (∫ w, svRevenue tie E b k w ρ j ∂rankMeasure A) +
        ∑ l : Fin m, ∫ w, svUtility tie E b k w ρ (iSeq l) ∂rankMeasure A := by rfl
/-- Expected contribution `E[X_j]` of a `j`-star. -/
def svStarContribution (j : A) (iSeq : Fin (k j) → Q) : ℝ :=
  svSubStarContribution tie E b k ρ j (k j) iSeq
/-- Definitional unfolding of `svStarContribution`. -/
theorem svStarContribution_def (j : A) (iSeq : Fin (k j) → Q) :
    svStarContribution tie E b k ρ j iSeq =
      (∫ w, svRevenue tie E b k w ρ j ∂rankMeasure A) +
        ∑ l : Fin (k j), ∫ w, svUtility tie E b k w ρ (iSeq l) ∂rankMeasure A := by rfl
end StarContribution

section PointwiseProperties
variable (w : A → ℝ) (ρ : Fin (Fintype.card Q) ≃ Q)
/-- Truncated threshold `u_e = min {ut_i, b_j * (1 - e⁻¹)}`. -/
def svTruncThreshold (j : A) (i : Q) : ℝ :=
  min (svUtilityWithout tie E b k w ρ j i) ((b j : ℝ) * (1 - (Real.exp 1)⁻¹))
/-- Definitional unfolding of `svTruncThreshold`. -/
theorem svTruncThreshold_def (j : A) (i : Q) :
    svTruncThreshold tie E b k w ρ j i =
      min (svUtilityWithout tie E b k w ρ j i) ((b j : ℝ) * (1 - (Real.exp 1)⁻¹)) := by rfl
/-- No-Surpassing property for advertiser `j`. -/
def SVNoSurpassing (j : A) : Prop :=
  ∀ t : Fin (Fintype.card Q),
    (∀ l ∈ svNeighborMultisetWithout tie E b k w ρ j t,
      svEffectiveBid b w l < svEffectiveBid b w j) →
    ∀ l ∈ svNeighborMultiset tie E b k w ρ t, svEffectiveBid b w l ≤ svEffectiveBid b w j
/-- Equivalence unfolding `SVNoSurpassing`. -/
@[simp, grind =] theorem svNoSurpassing_iff (j : A) :
    SVNoSurpassing tie E b k w ρ j ↔
      ∀ t : Fin (Fintype.card Q),
        (∀ l ∈ svNeighborMultisetWithout tie E b k w ρ j t,
          svEffectiveBid b w l < svEffectiveBid b w j) →
        ∀ l ∈ svNeighborMultiset tie E b k w ρ t,
          svEffectiveBid b w l ≤ svEffectiveBid b w j := by rfl

/-- Lemma `\label{lem.SV-no-surpassing}`: under distinct effective bids on `{a | 0 < k a}`,
`SVNoSurpassing` holds for advertiser `j`. -/
theorem svNoSurpassing_of_injOn (j : A)
    (heb : Set.InjOn (svEffectiveBid b w) {a : A | 0 < k a}) :
    SVNoSurpassing tie E b k w ρ j := by
  rw [svNoSurpassing_iff]; intro t hbest l hl; by_contra hnot
  have hhigh : svEffectiveBid b w j < svEffectiveBid b w l := lt_of_not_ge hnot
  have hlMem := (mem_svNeighborMultiset_iff tie E b k w ρ t l).mp hl
  have hinter : l ∈ svMultisetInter (svNeighborMultiset tie E b k w ρ t)
      (svHigherBidMultiset b k w j) := by
    rw [← svMultisetCount_pos_iff_mem, svMultisetCount_svMultisetInter, svNeighborMultiset_def,
      svHigherBidMultiset_def, svMultisetCount_svMultisetOfCount, svMultisetCount_svMultisetOfCount]
    simp only [hlMem.1, ↓reduceIte, hhigh]
    exact lt_min (Nat.sub_pos_of_lt hlMem.2) (lt_of_le_of_lt (Nat.zero_le _) hlMem.2)
  rw [← svNeighborMultisetWithout_inter_higher tie E b k w ρ j t heb,
    ← svMultisetCount_pos_iff_mem, svMultisetCount_svMultisetInter] at hinter
  exact lt_irrefl _
    (lt_trans hhigh (hbest l (svMultisetCount_pos_iff_mem.mp (lt_min_iff.mp hinter).1)))

/-- Under globally distinct effective bids (`Function.Injective`), `SVNoSurpassing` holds. -/
theorem svNoSurpassing_of_injective (j : A) (heb : Function.Injective (svEffectiveBid b w)) :
    SVNoSurpassing tie E b k w ρ j := by exact svNoSurpassing_of_injOn tie E b k w ρ j heb.injOn
end PointwiseProperties

/-- Lemma `\label{lem.SV-no-surpassing}` (almost-everywhere form under `rankMeasure A`). -/
theorem ae_rankMeasure_svNoSurpassing {b : A → ℕ} (hb : ∀ a : A, 0 < b a)
    (ρ : Fin (Fintype.card Q) ≃ Q) (j : A) :
    ∀ᵐ w ∂rankMeasure A, SVNoSurpassing tie E b k w ρ j := by
  filter_upwards [ae_rankMeasure_injective_svEffectiveBid hb] with w heb
  exact svNoSurpassing_of_injective tie E b k w ρ j heb

private lemma svMatchingWithout_eq_of_eq_on_ne {w₁ w₂ : A → ℝ} (ρ : Fin (Fintype.card Q) ≃ Q)
    (j : A) (hw : ∀ l, l ≠ j → w₁ l = w₂ l) :
    svMatchingWithout tie E b k w₁ ρ j = svMatchingWithout tie E b k w₂ ρ j := by
  suffices h : ∀ m, svMatchingAtWithout tie E b k w₁ ρ j m =
      svMatchingAtWithout tie E b k w₂ ρ j m by
    rw [svMatchingWithout_def, svMatchingWithout_def, ← svMatchingAt_card, ← svMatchingAt_card]
    exact h _
  intro m; induction m with
  | zero => simp [svMatchingAtWithout_def]
  | succ m ih =>
      rw [svMatchingAtWithout_def, svMatchingAtWithout_def]
      by_cases hm : m < Fintype.card Q
      · rw [svMatchingAt_succ_of_lt _ _ _ _ _ _ hm, svMatchingAt_succ_of_lt _ _ _ _ _ _ hm,
          ← svMatchingAtWithout_def, ← svMatchingAtWithout_def, ih, svStep_def, svStep_def]
        have hch : svStepChoice tie b w₁ {a : A | (ρ ⟨m, hm⟩, a) ∈ svWithoutBidderEdges E j}
              (fun a ↦ svWithoutBidderCap k j a -
                (matchedQueriesFor (svMatchingAtWithout tie E b k w₂ ρ j m) a).card) =
            svStepChoice tie b w₂ {a : A | (ρ ⟨m, hm⟩, a) ∈ svWithoutBidderEdges E j}
              (fun a ↦ svWithoutBidderCap k j a -
                (matchedQueriesFor (svMatchingAtWithout tie E b k w₂ ρ j m) a).card) := by
          rw [svStepChoice_def, svStepChoice_def]
          exact chooseBest_congr tie (fun _ ↦ Iff.rfl) fun a ha ↦ by
            simp only [Set.mem_ofPred_eq, mem_svWithoutBidderEdges] at ha
            simp [svEffectiveBid_def, rankPrice_def, hw a ha.1.2]
        rw [hch]
      · rw [svMatchingAt_succ_of_ge _ _ _ _ _ _ (Nat.le_of_not_lt hm),
          svMatchingAt_succ_of_ge _ _ _ _ _ _ (Nat.le_of_not_lt hm)]
        simpa [svMatchingAtWithout_def] using ih

/-- Coordinate-`j` independence of `svTruncThreshold`. -/
theorem svTruncThreshold_eq_of_eq_on_ne {w₁ w₂ : A → ℝ} (ρ : Fin (Fintype.card Q) ≃ Q) (j : A)
    (i : Q) (hw : ∀ l, l ≠ j → w₁ l = w₂ l) :
    svTruncThreshold tie E b k w₁ ρ j i = svTruncThreshold tie E b k w₂ ρ j i := by
  classical
  have hBM := isOfflineBMatching_iff.mp
    (isOfflineBMatching_svMatching tie (svWithoutBidderEdges E j) b (svWithoutBidderCap k j) w₂ ρ)
  have hnoJ : (i, j) ∉ svMatchingWithout tie E b k w₂ ρ j := fun h ↦ by
    rw [svMatchingWithout_def] at h
    exact (mem_svWithoutBidderEdges.mp ((isQueryMatching_iff.mp hBM.1).1 (i, j) h)).2 rfl
  rw [svTruncThreshold_def, svTruncThreshold_def]
  have hutEq : svUtilityWithout tie E b k w₁ ρ j i = svUtilityWithout tie E b k w₂ ρ j i := by
    rw [svUtilityWithout_def, svUtilityWithout_def,
      svMatchingWithout_eq_of_eq_on_ne tie E b k ρ j hw, svMatchingUtility_def,
      svMatchingUtility_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlj : l = j <;> [ (subst hlj; simp [hnoJ]);
      simp only [svEffectiveBid_def, rankPrice_def, hw l hlj] ]
  rw [hutEq]

/-- Coordinate-`j` independence of `svTruncThreshold` expressed via `mergeRankCoord`. -/
theorem svTruncThreshold_mergeRankCoord_eq [DecidableEq A] (ρ : Fin (Fintype.card Q) ≃ Q)
    (j : A) (i : Q) (x y : ℝ) (wRest : {a : A // a ≠ j} → ℝ) :
    svTruncThreshold tie E b k (mergeRankCoord j x wRest) ρ j i =
      svTruncThreshold tie E b k (mergeRankCoord j y wRest) ρ j i := by
  exact svTruncThreshold_eq_of_eq_on_ne tie E b k ρ j i fun l hl ↦ by simp [mergeRankCoord_of_ne hl]

/-- Whenever `∀ l, w l ≤ 1`, `svTruncThreshold` lies in `[0, b j * (1 - e⁻¹)]`. -/
theorem svTruncThreshold_mem_Icc {w : A → ℝ} (hw : ∀ l, w l ≤ 1)
    (ρ : Fin (Fintype.card Q) ≃ Q) (j : A) (i : Q) :
    svTruncThreshold tie E b k w ρ j i ∈ Set.Icc (0 : ℝ) ((b j : ℝ) * (1 - (Real.exp 1)⁻¹)) := by
  rw [svTruncThreshold_def, svUtilityWithout_def]
  exact ⟨le_min (svMatchingUtility_nonneg b hw _ i)
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simp)))),
    min_le_right _ _⟩

/-- Measurability of `w ↦ svTruncThreshold tie E b k w ρ j i` on `A → ℝ`. -/
@[fun_prop] theorem measurable_svTruncThreshold (ρ : Fin (Fintype.card Q) ≃ Q) (j : A) (i : Q) :
    Measurable (fun w ↦ svTruncThreshold tie E b k w ρ j i) := by
  classical
  simp_rw [svTruncThreshold_def, svUtilityWithout_def, svMatchingWithout_def]
  refine (isDiscreteMeasurable_svMatching tie (svWithoutBidderEdges E j) b
    (svWithoutBidderCap k j) ρ).measurable_real
    (F := fun M w ↦ min (svMatchingUtility b w M i) ((b j : ℝ) * (1 - (Real.exp 1)⁻¹))) fun M ↦ ?_
  simp_rw [svMatchingUtility_def]
  refine Measurable.min (Finset.measurable_sum Finset.univ fun l _ ↦ ?_) measurable_const
  split_ifs <;> [exact measurable_svEffectiveBid b (fun a ↦ measurable_pi_apply a) l;
    exact measurable_const]

/-- `svTruncThreshold ... w ρ j i` is Bochner integrable under `rankMeasure A`. -/
theorem integrable_svTruncThreshold (ρ : Fin (Fintype.card Q) ≃ Q) (j : A) (i : Q) :
    Integrable (fun w ↦ svTruncThreshold tie E b k w ρ j i) (rankMeasure A) := by
  refine integrable_rankMeasure_of_ae_bound (measurable_svTruncThreshold tie E b k ρ j i)
    (b j : ℝ) ?_
  filter_upwards [ae_rankMeasure_mem_Ioc] with w hw
  have hIcc := svTruncThreshold_mem_Icc tie E b k (fun l ↦ (hw l).2) ρ j i
  rw [Real.norm_of_nonneg hIcc.1]
  exact hIcc.2.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith [inv_pos.mpr (Real.exp_pos 1)]))

/-- Per-step optimality and matching characterization for `svUtility` at query `ρ t`. -/
theorem svUtility_step_spec (w : A → ℝ) (ρ : Fin (Fintype.card Q) ≃ Q)
    (t : Fin (Fintype.card Q)) :
    (∀ a ∈ svNeighborMultiset tie E b k w ρ t,
      svEffectiveBid b w a ≤ svUtility tie E b k w ρ (ρ t)) ∧
    ((∃ a, a ∈ svNeighborMultiset tie E b k w ρ t) →
      ∃ a ∈ svNeighborMultiset tie E b k w ρ t, (ρ t, a) ∈ svMatching tie E b k w ρ ∧
        svUtility tie E b k w ρ (ρ t) = svEffectiveBid b w a) ∧
    ((∀ a, a ∉ svNeighborMultiset tie E b k w ρ t) →
      ∀ a, (ρ t, a) ∉ svMatching tie E b k w ρ) := by
  classical
  have hNext : svMatchingAt tie E b k w ρ (t.val + 1) =
      svStep tie E b k w (ρ t) (svMatchingAt tie E b k w ρ t.val) := by
    have h := svMatchingAt_succ_of_lt tie E b k w ρ t.isLt; simp only [Fin.eta] at h; exact h
  cases hch : svStepChoice tie b w {a | (ρ t, a) ∈ E}
      (fun a ↦ k a - (matchedQueriesFor (svMatchingAt tie E b k w ρ t.val) a).card) with
  | none =>
      have hch' : chooseBest tie
          {a | (ρ t, a) ∈ E ∧
            0 < k a - (matchedQueriesFor (svMatchingAt tie E b k w ρ t.val) a).card}
          (svEffectiveBid b w) = none := (svStepChoice_def _ _ _ _ _).symm.trans hch
      have hno : ∀ a, a ∉ svNeighborMultiset tie E b k w ρ t := fun a ha ↦ by
        have ha' := (mem_svNeighborMultiset_iff tie E b k w ρ t a).mp ha
        exact chooseBest_eq_none_iff.mp hch' a ⟨ha'.1, Nat.sub_pos_of_lt ha'.2⟩
      refine ⟨fun a ha ↦ absurd ha (hno a), fun ⟨a, ha⟩ ↦ absurd ha (hno a), fun _ a hmem ↦ ?_⟩
      rw [mem_svMatching_iff_mem_svMatchingAt_succ, hNext, svStep_def] at hmem
      exact notMem_svMatchingAt_step tie E b k w ρ t.val t.isLt a (by simpa [hch] using hmem)
  | some a0 =>
      have hch' : chooseBest tie
          {a | (ρ t, a) ∈ E ∧
            0 < k a - (matchedQueriesFor (svMatchingAt tie E b k w ρ t.val) a).card}
          (svEffectiveBid b w) = some a0 := (svStepChoice_def _ _ _ _ _).symm.trans hch
      have haMem := mem_of_chooseBest_eq_some hch'
      have haS : a0 ∈ svNeighborMultiset tie E b k w ρ t :=
        (mem_svNeighborMultiset_iff tie E b k w ρ t a0).mpr ⟨haMem.1, Nat.lt_of_sub_pos haMem.2⟩
      have haEdge : (ρ t, a0) ∈ svMatching tie E b k w ρ := by
        rw [mem_svMatching_iff_mem_svMatchingAt_succ, hNext, svStep_def]
        simp only [hch]; rw [@Finset.mem_insert]; exact Or.inl rfl
      have hutil : svUtility tie E b k w ρ (ρ t) = svEffectiveBid b w a0 := by
        rw [svUtility_def]
        exact svMatchingUtility_eq_of_mem b w
          (isOfflineBMatching_iff.mp (isOfflineBMatching_svMatching tie E b k w ρ)).1 haEdge
      refine ⟨fun a ha ↦ ?_, fun _ ↦ ⟨a0, haS, haEdge, hutil⟩, fun hno ↦ absurd haS (hno a0)⟩
      have ha' := (mem_svNeighborMultiset_iff tie E b k w ρ t a).mp ha
      rw [hutil]; exact score_le_of_chooseBest_eq_some hch' ⟨ha'.1, Nat.sub_pos_of_lt ha'.2⟩

/-- Lemma `\label{lem.u_e-Single}`: for any query `i`,
`svTruncThreshold ... j i ≤ svUtility ...`. -/
theorem svTruncThreshold_le_svUtility {w : A → ℝ} (hw : ∀ l, w l ≤ 1)
    (ρ : Fin (Fintype.card Q) ≃ Q) (j : A) (i : Q)
    (heb : Set.InjOn (svEffectiveBid b w) {a : A | 0 < k a}) :
    svTruncThreshold tie E b k w ρ j i ≤ svUtility tie E b k w ρ i := by
  let t := ρ.symm i; rw [← ρ.apply_symm_apply i, svTruncThreshold_def]
  refine le_trans (min_le_left _ _) ?_
  by_cases hex : ∃ a, a ∈ svNeighborMultisetWithout tie E b k w ρ j t
  · rw [svNeighborMultisetWithout_eq_svNeighborMultiset] at hex
    obtain ⟨a0, ha0S, _, ha0Ut⟩ := (svUtility_step_spec tie (svWithoutBidderEdges E j) b
      (svWithoutBidderCap k j) w ρ t).2.1 hex
    rw [svUtility_def, ← svMatchingWithout_def, ← svUtilityWithout_def] at ha0Ut
    rw [← svNeighborMultisetWithout_eq_svNeighborMultiset] at ha0S
    exact ha0Ut ▸ (svUtility_step_spec tie E b k w ρ t).1 a0
      (Multiset.subset_of_le (svNeighborMultisetWithout_le tie E b k w ρ j t heb) ha0S)
  · push Not at hex
    rw [svUtilityWithout_def, svMatchingUtility_eq_zero_of_forall_not_mem b w (by
      rw [svMatchingWithout_def]
      exact (svUtility_step_spec tie (svWithoutBidderEdges E j) b (svWithoutBidderCap k j) w
        ρ t).2.2 fun a ↦ by rw [← svNeighborMultisetWithout_eq_svNeighborMultiset]; exact hex a)]
    exact svUtility_nonneg tie E b k hw ρ (ρ t)
end ThresholdAndNoSurpassing

end Papers.arxiv_2107_10777

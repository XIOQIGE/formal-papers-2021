module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paritosh Garg, Linus Jordan, Ola Svensson,
   "Semi-Streaming Algorithms for Submodular Matroid Intersection", arXiv:2102.04348,
   https://arxiv.org/abs/2102.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.Kernel
public import Papers.arxiv_2102_04348.Stream

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reverse-Greedy Counterexample and Matroid-Kernel Two-Approximation Analysis

This module formalizes the reverse-greedy failure counterexample (`\ref{sec:counterexample}`), the
weight-nonincreasing strict total order `Papers.arxiv_2102_04348.ltWeight`, and the matroid-kernel
approximation analysis of `Papers.arxiv_2102_04348.runLocalRatioTwo` (`\ref{gee}`, `\ref{nfty}`,
`\ref{lemma:atleastgain}`, and `\ref{k2}`).

## Main declarations

- `Papers.arxiv_2102_04348.reverseGreedy`, `Papers.arxiv_2102_04348.counterexampleM₁`,
  `Papers.arxiv_2102_04348.counterexampleM₂`,
  `Papers.arxiv_2102_04348.counterexample_reverseGreedy_explicit`,
  `Papers.arxiv_2102_04348.counterexample_no_constant_approx`: reverse-greedy failure on matroid
  intersection (`\ref{sec:counterexample}`).
- `Papers.arxiv_2102_04348.ltWeight`,
  `Papers.arxiv_2102_04348.sum_le_card_mul_alpha_accepted_gain`,
  `Papers.arxiv_2102_04348.gee`, `Papers.arxiv_2102_04348.nfty`,
  `Papers.arxiv_2102_04348.atleastgain_subset`, `Papers.arxiv_2102_04348.atleastgain`,
  `Papers.arxiv_2102_04348.k2`, `Papers.arxiv_2102_04348.k2_alpha`,
  `Papers.arxiv_2102_04348.exists_k2_nontrivial_witness`: weighted local-ratio and Fleiner
  matroid-kernel analysis.

## Source correspondence

In `arxiv.tex`:

- Section `\ref{sec:counterexample}` (``, lines 472–495):
  `Papers.arxiv_2102_04348.reverseGreedy`,
  `Papers.arxiv_2102_04348.counterexample_reverseGreedy_explicit`,
  `Papers.arxiv_2102_04348.counterexample_no_constant_approx`.
- Lemma `\ref{gee}` (``, lines 540–548) & Lemma `\ref{nfty}` (``,
  lines 675–681): `Papers.arxiv_2102_04348.sum_le_card_mul_alpha_accepted_gain`,
  `Papers.arxiv_2102_04348.gee`, `Papers.arxiv_2102_04348.nfty`.
- Lemma `\ref{lemma:atleastgain}` (``, lines 552–566) & subset extension
  in `\ref{mainresult}`/`\ref{submodular_lem5}`: `Papers.arxiv_2102_04348.atleastgain_subset`,
  `Papers.arxiv_2102_04348.atleastgain`.
- Theorem `\ref{k2}` (``, lines 504–507): `Papers.arxiv_2102_04348.k2`,
  `Papers.arxiv_2102_04348.k2_alpha`, `Papers.arxiv_2102_04348.exists_k2_nontrivial_witness`.

## Formalization notes

- **Note 1 (`arxiv.tex`, line 386)**: All general theorems here handle loops safely via
  `Papers.arxiv_2102_04348.thresholdWeight` and `e ∉ (M i).closure ∅` (which holds automatically
  for elements of any `M i`-independent set).
-/

@[expose] public section

namespace Papers.arxiv_2102_04348

open scoped BigOperators Function
open Set Function Matroid

/-! ### 1. Counterexample to Reverse-Greedy Unwinding (`\ref{sec:counterexample}`) -/

section ReverseGreedyCounterexample

variable {α : Type*}

/-- Reverse-order unweighted greedy matroid intersection on a list `S_list`: traverses
`S_list.reverse`, inserting element `e` whenever `insert e acc` remains independent in all `M i`.
-/
noncomputable def reverseGreedy [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α)
    (S_list : List α) : Finset α :=
  S_list.reverse.foldl
    (fun acc e ↦
      let _ := Classical.propDecidable (∀ i, (M i).Indep (insert e (acc : Set α)))
      if ∀ i, (M i).Indep (insert e (acc : Set α)) then insert e acc else acc)
    ∅

@[simp]
lemma reverseGreedy_nil [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) :
    reverseGreedy M [] = ∅ := rfl

/-- Every set returned by `Papers.arxiv_2102_04348.reverseGreedy` is independent in every matroid
`M i`. -/
lemma reverseGreedy_indep [DecidableEq α] {k : ℕ} (M : Fin k → Matroid α) (S_list : List α)
    (i : Fin k) :
    (M i).Indep (reverseGreedy M S_list : Set α) := by
  have hfold : ∀ (L : List α) (acc : Finset α),
      (∀ j, (M j).Indep (acc : Set α)) →
      ∀ j, (M j).Indep
        ((L.foldl (fun a e ↦
          let _ := Classical.propDecidable (∀ i, (M i).Indep (insert e (a : Set α)))
          if ∀ i, (M i).Indep (insert e (a : Set α)) then insert e a else a) acc : Finset α) :
            Set α) := by
    intro L
    induction L with
    | nil => intro acc h _; exact h _
    | cons e L ih =>
      intro acc h j
      dsimp only [List.foldl]
      split_ifs with hins
      · exact ih _ (fun m ↦ by simpa [Finset.coe_insert] using hins m) j
      · exact ih _ h j
  exact hfold S_list.reverse ∅ (fun _ ↦ by simp) i

/-- Partition blocks `{0, 1}`, `{2}`, and `{3}` defining
`Papers.arxiv_2102_04348.counterexampleM₁`. -/
def counterexampleBlocks (i : Fin 3) : Set (Fin 4) :=
  if i = 0 then {0, 1} else if i = 1 then {2} else {3}

/-- Pairwise disjointness of `Papers.arxiv_2102_04348.counterexampleBlocks`. -/
lemma counterexampleBlocks_pairwiseDisjoint :
    Pairwise (Disjoint on counterexampleBlocks) := by
  intro i j hij
  change Disjoint (counterexampleBlocks i) (counterexampleBlocks j)
  rw [Set.disjoint_left]
  intro x hxi hxj
  fin_cases i <;> fin_cases j <;> simp_all [counterexampleBlocks]

/-- First matroid on `Fin 4` for the reverse-greedy failure witness: partition matroid with
blocks `{0, 1}`, `{2}`, `{3}` of capacity `1` (independent iff `¬ ({0, 1} ⊆ I)`). -/
def counterexampleM₁ : Matroid (Fin 4) :=
  partitionMatroid univ counterexampleBlocks (fun _ ↦ 1) counterexampleBlocks_pairwiseDisjoint

/-- Second matroid on `Fin 4` for the reverse-greedy failure witness: rank-`2` uniform matroid
`unifOn univ 2`. -/
def counterexampleM₂ : Matroid (Fin 4) :=
  unifOn univ 2

@[simp]
lemma counterexampleM₁_ground : counterexampleM₁.E = univ := rfl

@[simp]
lemma counterexampleM₂_ground : counterexampleM₂.E = univ := rfl

/-- Independence characterization of `Papers.arxiv_2102_04348.counterexampleM₁`. -/
@[simp, grind =]
lemma counterexampleM₁_indep_iff {I : Set (Fin 4)} :
    counterexampleM₁.Indep I ↔ ¬ ({(0 : Fin 4), 1} ⊆ I) := by
  dsimp only [counterexampleM₁]
  have hcov : (univ : Set (Fin 4)) ⊆ ⋃ i : Fin 3, counterexampleBlocks i := by
    intro x _
    fin_cases x
    · exact mem_iUnion.mpr ⟨0, by simp [counterexampleBlocks]⟩
    · exact mem_iUnion.mpr ⟨0, by simp [counterexampleBlocks]⟩
    · exact mem_iUnion.mpr ⟨1, by simp [counterexampleBlocks]⟩
    · exact mem_iUnion.mpr ⟨2, by simp [counterexampleBlocks]⟩
  rw [partitionMatroid_indep_iff_of_subset hcov]
  simp only [subset_univ, true_and]
  constructor
  · intro h h01
    have hle := h 0
    have hsub : ({(0 : Fin 4), 1} : Set (Fin 4)) ⊆ I ∩ counterexampleBlocks 0 :=
      fun x hx ↦ ⟨h01 hx, by simpa [counterexampleBlocks] using hx⟩
    have h2 : (2 : ℕ∞) ≤ (I ∩ counterexampleBlocks 0).encard := by
      have hcard := encard_le_encard hsub
      rwa [encard_pair (by decide : (0 : Fin 4) ≠ 1)] at hcard
    exact absurd (h2.trans hle) (by decide)
  · intro h i
    fin_cases i
    · rw [Nat.cast_one, Set.encard_le_one_iff]
      intro a b ha hb
      have ha' : a = 0 ∨ a = 1 := by simpa [counterexampleBlocks] using ha.2
      have hb' : b = 0 ∨ b = 1 := by simpa [counterexampleBlocks] using hb.2
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · rfl
      · exact False.elim (h (insert_subset ha.1 (singleton_subset_iff.mpr hb.1)))
      · exact False.elim (h (insert_subset hb.1 (singleton_subset_iff.mpr ha.1)))
      · rfl
    · simp only [counterexampleBlocks, Fin.isValue, Nat.cast_one, Set.encard_le_one_iff]
      intro a b ha hb
      exact (mem_singleton_iff.mp ha.2).trans (mem_singleton_iff.mp hb.2).symm
    · simp only [counterexampleBlocks, Fin.isValue, Nat.cast_one, Set.encard_le_one_iff]
      intro a b ha hb
      exact (mem_singleton_iff.mp ha.2).trans (mem_singleton_iff.mp hb.2).symm

/-- Independence characterization of `Papers.arxiv_2102_04348.counterexampleM₂`. -/
@[simp, grind =]
lemma counterexampleM₂_indep_iff {I : Set (Fin 4)} :
    counterexampleM₂.Indep I ↔ I.encard ≤ 2 := by
  simp [counterexampleM₂]

private lemma notMem_counterexampleM₁_closure_empty (e : Fin 4) :
    e ∉ counterexampleM₁.closure ∅ := by
  intro hcl
  have hind : counterexampleM₁.Indep {e} := by
    rw [counterexampleM₁_indep_iff]
    intro hsub
    fin_cases e
    · exact absurd (hsub (mem_insert_of_mem 0 (mem_singleton 1))) (by decide)
    · exact absurd (hsub (mem_insert 0 {1})) (by decide)
    · exact absurd (hsub (mem_insert 0 {1})) (by decide)
    · exact absurd (hsub (mem_insert 0 {1})) (by decide)
  exact (counterexampleM₁.empty_indep.notMem_closure_iff_of_notMem
    (notMem_empty e) (counterexampleM₁_ground ▸ mem_univ e)).mpr (by simpa using hind) hcl

private lemma notMem_counterexampleM₂_closure_empty (e : Fin 4) :
    e ∉ counterexampleM₂.closure ∅ := by
  intro hcl
  have hind : counterexampleM₂.Indep {e} := by
    rw [counterexampleM₂_indep_iff, encard_singleton]; decide
  exact (counterexampleM₂.empty_indep.notMem_closure_iff_of_notMem
    (notMem_empty e) (counterexampleM₂_ground ▸ mem_univ e)).mpr
      (by rw [insert_empty_eq]; exact hind) hcl

private lemma realThreshold_counterexampleM₁_ge2 {S : Finset (Fin 4)} {w' : Fin 4 → ℝ} {e : Fin 4}
    (he0 : e ≠ 0) (he1 : e ≠ 1) (heS : e ∉ S) :
    realThreshold counterexampleM₁ S w' e = 0 := by
  refine le_antisymm ?_ (realThreshold_nonneg _ _ _ _)
  by_contra! hpos
  have he_nl := notMem_counterexampleM₁_closure_empty e
  have he_cl := ((le_realThreshold_iff he_nl _).mp le_rfl).resolve_left hpos.not_ge
  let A : Finset (Fin 4) := S.filter fun f ↦ realThreshold counterexampleM₁ S w' e ≤ w' f
  have heA : e ∉ (A : Set (Fin 4)) := fun h ↦ heS (Finset.filter_subset _ S h)
  obtain ⟨B, hB⟩ := counterexampleM₁.exists_isBasis (A : Set (Fin 4))
  have hins : counterexampleM₁.Indep (insert e B) := by
    rw [counterexampleM₁_indep_iff]
    intro hsub
    have hBind := hB.indep
    rw [counterexampleM₁_indep_iff] at hBind
    refine hBind fun x hx ↦ ?_
    have hxe : x ≠ e := by
      rcases mem_insert_iff.mp hx with rfl | hx1
      · exact he0.symm
      · exact (mem_singleton_iff.mp hx1) ▸ he1.symm
    exact (mem_insert_iff.mp (hsub hx)).resolve_left hxe
  have hclB : e ∈ counterexampleM₁.closure B := by rwa [← hB.closure_eq_closure] at he_cl
  exact ((hB.indep.notMem_closure_iff_of_notMem (fun h ↦ heA (hB.subset h))
    (counterexampleM₁_ground ▸ mem_univ e)).mpr hins) hclB

private lemma counterexampleM₂_mem_closure_iff {A : Finset (Fin 4)} {e : Fin 4} (heA : e ∉ A) :
    e ∈ counterexampleM₂.closure (A : Set (Fin 4)) ↔ 2 ≤ A.card := by
  constructor
  · intro hecl
    by_contra! hlt
    have hind : counterexampleM₂.Indep (A : Set (Fin 4)) := by
      rw [counterexampleM₂_indep_iff, encard_coe_eq_coe_finsetCard]
      exact_mod_cast (show A.card ≤ 2 by omega)
    have hins : counterexampleM₂.Indep (insert e (A : Set (Fin 4))) := by
      rw [counterexampleM₂_indep_iff, encard_insert_of_notMem heA, encard_coe_eq_coe_finsetCard]
      exact_mod_cast (show A.card + 1 ≤ 2 by omega)
    exact ((hind.notMem_closure_iff_of_notMem heA
      (counterexampleM₂_ground ▸ mem_univ e)).mpr hins) hecl
  · intro h2
    obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq h2
    have hB_ind : counterexampleM₂.Indep (B : Set (Fin 4)) := by
      rw [counterexampleM₂_indep_iff, encard_coe_eq_coe_finsetCard, hBcard]
      norm_num
    have hB_not : ¬ counterexampleM₂.Indep (insert e (B : Set (Fin 4))) := by
      have heB : e ∉ B := fun h ↦ heA (hBA h)
      rw [counterexampleM₂_indep_iff, encard_insert_of_notMem heB, encard_coe_eq_coe_finsetCard,
        hBcard]
      decide
    have heclB : e ∈ counterexampleM₂.closure (B : Set (Fin 4)) := by
      by_contra hnc
      exact hB_not ((hB_ind.notMem_closure_iff_of_notMem (fun h ↦ heA (hBA h))
        (counterexampleM₂_ground ▸ mem_univ e)).mp hnc)
    exact counterexampleM₂.closure_mono (Finset.coe_subset.mpr hBA) heclB

private lemma counterexampleM₂_realThreshold_iff {S : Finset (Fin 4)} {w' : Fin 4 → ℝ}
    {e : Fin 4} (heS : e ∉ S) (r : ℝ) :
    r ≤ realThreshold counterexampleM₂ S w' e ↔
      r ≤ 0 ∨ 2 ≤ (S.filter fun f ↦ r ≤ w' f).card := by
  rw [le_realThreshold_iff (notMem_counterexampleM₂_closure_empty e) r,
    counterexampleM₂_mem_closure_iff (fun h ↦ heS (Finset.filter_subset _ S h))]

/-- **Explicit reverse-greedy counterexample trace**: for any `0 < ε < 1 / 2` with weights
`[1, 1 + ε, 2ε, 3ε]` on `[0, 1, 2, 3]`, `runLocalRatioTwo` accepts all `4` elements, whereas
`reverseGreedy` selects `{2, 3}` of weight `5ε` while `{1, 3}` is common-independent of weight
`1 + 4ε`. -/
theorem counterexample_reverseGreedy_explicit {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 1 / 2) :
    let w : Fin 4 → ℝ := ![1, 1 + ε, 2 * ε, 3 * ε]
    let st := runLocalRatioTwo counterexampleM₁ counterexampleM₂ w 1 ⊤ [0, 1, 2, 3]
    let S_list := [0, 1, 2, 3].filter (· ∈ st.accepted)
    st.accepted = Finset.univ ∧
      reverseGreedy (twoMatroids counterexampleM₁ counterexampleM₂) S_list = {2, 3} ∧
      ∑ x ∈ ({2, 3} : Finset (Fin 4)), w x = 5 * ε ∧
      counterexampleM₁.Indep ({1, 3} : Set (Fin 4)) ∧
      counterexampleM₂.Indep ({1, 3} : Set (Fin 4)) ∧
      ∑ x ∈ ({1, 3} : Finset (Fin 4)), w x = 1 + 4 * ε := by
  intro w st S_list
  let M : Fin 2 → Matroid (Fin 4) := twoMatroids counterexampleM₁ counterexampleM₂
  have hM0 : M 0 = counterexampleM₁ := twoMatroids_zero _ _
  have hM1 : M 1 = counterexampleM₂ := twoMatroids_one _ _
  have hnl : ∀ i : Fin 2, ∀ e : Fin 4, e ∉ (M i).closure ∅ := fun i e ↦ by
    fin_cases i
    · exact notMem_counterexampleM₁_closure_empty e
    · exact notMem_counterexampleM₂_closure_empty e
  have hstep1 : runLocalRatio M w 1 ⊤ [0] =
      ⟨{0}, {0}, {0}, (fun _ ↦ {0}), (fun _ x ↦ if x = 0 then 1 else 0),
        (fun x ↦ if x = 0 then 1 else 0)⟩ := by
    rw [← List.nil_append [0], runLocalRatio_snoc, runLocalRatio_nil]
    have hacc : LocalRatioAccepts M w 1 (LocalRatioState.empty 2 (Fin 4)) 0 := by
      rw [localRatioAccepts_iff]; exact ⟨fun i ↦ hnl i 0, by simp [w]⟩
    rw [localRatioStep_of_accept hacc]
    ext1
    · rfl
    · rfl
    · simp [localRatioMemNext_top]
    · funext i
      dsimp only
      have hind_i : (M i).Indep (insert (0 : Fin 4) ((∅ : Finset (Fin 4)) : Set (Fin 4))) := by
        rcases i with ⟨_ | _ | _, hi⟩
        · simp [hM0]
        · simp [hM1]
        · omega
      rw [LocalRatioState.empty_protectedSet, updateThresholdBasis_eq_insert_of_indep _ hind_i]
      rfl
    · funext i x; simp [w]
    · funext x; simp [w]
  set st1 := runLocalRatio M w 1 ⊤ [0]
  have hst1_mem : st1.mem = {0} := by simp [st1, hstep1]
  have hst1_w : ∀ i x, st1.wMat i x = if x = 0 then 1 else 0 := fun i x ↦ by
    simp [st1, hstep1]
  have h01 : realThreshold counterexampleM₁ {0} (st1.wMat 0) 1 = 1 := by
    have he_nl := notMem_counterexampleM₁_closure_empty 1
    refine le_antisymm ?_ ((le_realThreshold_iff he_nl 1).mpr (Or.inr ?_))
    · by_contra! hgt
      have hcl := ((le_realThreshold_iff he_nl _).mp le_rfl).resolve_left
        (show ¬ realThreshold counterexampleM₁ {0} (st1.wMat 0) 1 ≤ 0 by linarith)
      have hemp : (({0} : Finset (Fin 4)).filter fun f ↦
          realThreshold counterexampleM₁ {0} (st1.wMat 0) 1 ≤ st1.wMat 0 f) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun f hf ↦ by
          rw [Finset.mem_singleton.mp hf, hst1_w]
          simp only [↓reduceIte]
          exact hgt.not_ge
      rw [hemp, Finset.coe_empty] at hcl
      exact he_nl hcl
    · have hf0 : (({0} : Finset (Fin 4)).filter fun f ↦ (1 : ℝ) ≤ st1.wMat 0 f) = {0} := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_singleton, hst1_w, and_iff_left_iff_imp]
        intro h
        simp [h]
      rw [hf0]
      by_contra hnc
      have h0_ind : counterexampleM₁.Indep (({0} : Finset (Fin 4)) : Set (Fin 4)) := by simp
      have hins := (h0_ind.notMem_closure_iff_of_notMem (by simp)
        (counterexampleM₁_ground ▸ mem_univ 1)).mp hnc
      rw [Finset.coe_singleton, counterexampleM₁_indep_iff] at hins
      exact hins fun x hx ↦ by
        rcases mem_insert_iff.mp hx with rfl | hx1
        · exact mem_insert_of_mem _ (mem_singleton _)
        · rw [mem_singleton_iff.mp hx1]; exact mem_insert (1 : Fin 4) _
  have h12 : realThreshold counterexampleM₂ {0} (st1.wMat 1) 1 = 0 := by
    refine realThreshold_eq_zero_of_insert_indep (by decide) ?_
    rw [counterexampleM₂_indep_iff, Finset.coe_singleton, encard_pair (by decide)]
  have hstep2_acc : LocalRatioAccepts M w 1 st1 1 := by
    rw [localRatioAccepts_iff]
    refine ⟨fun i ↦ hnl i 1, ?_⟩
    rw [Fin.sum_univ_two, hM0, hM1, hst1_mem, h01, h12]; simpa [w] using hε0
  set st2 := runLocalRatio M w 1 ⊤ [0, 1]
  have hst2_eq : st2 = localRatioStep M w 1 ⊤ st1 1 := runLocalRatio_snoc M w 1 ⊤ [0] 1
  have hst2_mem : st2.mem = {0, 1} := by
    rw [hst2_eq, localRatioStep_mem_top_of_accept hstep2_acc, hst1_mem, Finset.pair_comm]
  have hst2_acc : st2.accepted = {0, 1} := by
    rw [hst2_eq, localRatioStep_accepted_of_accept hstep2_acc]; simp [st1, hstep1, Finset.pair_comm]
  have hst2_w : ∀ i x, st2.wMat i x =
      if x = 1 then (if i = 0 then 1 + ε else ε) else if x = 0 then 1 else 0 := fun i x ↦ by
    rw [hst2_eq]
    by_cases hx1 : x = 1
    · subst hx1
      rw [localRatioStep_wMat_self_of_accept hstep2_acc i, Fin.sum_univ_two,
        hst1_mem, hM0, hM1, h01, h12]
      fin_cases i <;> simp [hM0, hM1, h01, h12, w]
    · rw [localRatioStep_wMat_of_ne M w 1 ⊤ st1 hx1 i, hst1_w]
      simp [hx1]
  have h2_thr0 : realThreshold counterexampleM₁ {0, 1} (st2.wMat 0) 2 = 0 :=
    realThreshold_counterexampleM₁_ge2 (by decide) (by decide) (by decide)
  have h2_thr1 : realThreshold counterexampleM₂ {0, 1} (st2.wMat 1) 2 = ε := by
    refine le_antisymm (not_lt.mp fun hlt ↦ ?_)
      ((counterexampleM₂_realThreshold_iff (by decide : (2 : Fin 4) ∉ ({0, 1} : Finset _)) ε).mpr
        (Or.inr ?_))
    · rcases (counterexampleM₂_realThreshold_iff
        (by decide : (2 : Fin 4) ∉ ({0, 1} : Finset _)) _).mp le_rfl with hle0 | h2
      · linarith
      · have hsub : ({0, 1} : Finset (Fin 4)).filter
            (fun f ↦ realThreshold counterexampleM₂ {0, 1} (st2.wMat 1) 2 ≤ st2.wMat 1 f) ⊆
            {0} := fun f hf ↦ by
          have hle := (Finset.mem_filter.mp hf).2
          fin_cases f
          · exact Finset.mem_singleton_self 0
          · have h1 : st2.wMat 1 (1 : Fin 4) = ε := by rw [hst2_w]; simp
            have hle1 : realThreshold counterexampleM₂ {0, 1} (st2.wMat 1) 2 ≤ ε := h1 ▸ hle
            linarith
          · exact absurd (Finset.mem_filter.mp hf).1 (by decide)
          · exact absurd (Finset.mem_filter.mp hf).1 (by decide)
        have hle1 := (Finset.card_le_card hsub).trans (Finset.card_singleton 0).le
        omega
    · have hsub : ({0, 1} : Finset (Fin 4)) ⊆
          ({0, 1} : Finset (Fin 4)).filter (fun f ↦ ε ≤ st2.wMat 1 f) := fun f hf ↦ by
        refine Finset.mem_filter.mpr ⟨hf, ?_⟩
        rcases Finset.mem_insert.mp hf with rfl | hf1
        · have h0 : st2.wMat 1 (0 : Fin 4) = 1 := by rw [hst2_w]; simp
          linarith
        · rcases Finset.mem_singleton.mp hf1 with rfl
          have h1 : st2.wMat 1 (1 : Fin 4) = ε := by rw [hst2_w]; simp
          linarith
      exact (show (2 : ℕ) ≤ ({0, 1} : Finset (Fin 4)).card from by decide).trans
        (Finset.card_le_card hsub)
  have hstep3_acc : LocalRatioAccepts M w 1 st2 2 := by
    rw [localRatioAccepts_iff]
    refine ⟨fun i ↦ hnl i 2, ?_⟩
    rw [Fin.sum_univ_two, hM0, hM1, hst2_mem, h2_thr0, h2_thr1]; simp [w]; linarith
  set st3 := runLocalRatio M w 1 ⊤ [0, 1, 2]
  have hst3_eq : st3 = localRatioStep M w 1 ⊤ st2 2 := runLocalRatio_snoc M w 1 ⊤ [0, 1] 2
  have hst3_mem : st3.mem = {0, 1, 2} := by
    rw [hst3_eq, localRatioStep_mem_top_of_accept hstep3_acc, hst2_mem]
    ext x; simp [or_comm, or_assoc]
  have hst3_acc : st3.accepted = {0, 1, 2} := by
    rw [hst3_eq, localRatioStep_accepted_of_accept hstep3_acc, hst2_acc]
    ext x; simp [or_comm, or_assoc]
  have hst3_w : ∀ i x, st3.wMat i x =
      if x = 2 then (if i = 0 then ε else 2 * ε) else st2.wMat i x := fun i x ↦ by
    rw [hst3_eq]
    by_cases hx2 : x = 2
    · subst hx2
      rw [localRatioStep_wMat_self_of_accept hstep3_acc i, Fin.sum_univ_two,
        hst2_mem, hM0, hM1, h2_thr0, h2_thr1]
      fin_cases i
      · simp [hM0, h2_thr0, w]; ring
      · simp [hM1, h2_thr1, w]
    · rw [localRatioStep_wMat_of_ne M w 1 ⊤ st2 hx2 i]; simp [hx2]
  have h3_thr0 : realThreshold counterexampleM₁ {0, 1, 2} (st3.wMat 0) 3 = 0 :=
    realThreshold_counterexampleM₁_ge2 (by decide) (by decide) (by decide)
  have h3_thr1 : realThreshold counterexampleM₂ {0, 1, 2} (st3.wMat 1) 3 = 2 * ε := by
    refine le_antisymm (not_lt.mp fun hlt ↦ ?_)
      ((counterexampleM₂_realThreshold_iff
        (by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset _)) (2 * ε)).mpr (Or.inr ?_))
    · rcases (counterexampleM₂_realThreshold_iff
        (by decide : (3 : Fin 4) ∉ ({0, 1, 2} : Finset _)) _).mp le_rfl with hle0 | h2
      · linarith
      · have hsub : ({0, 1, 2} : Finset (Fin 4)).filter
            (fun f ↦ realThreshold counterexampleM₂ {0, 1, 2} (st3.wMat 1) 3 ≤ st3.wMat 1 f) ⊆
            {0} := fun f hf ↦ by
          have hle := (Finset.mem_filter.mp hf).2
          fin_cases f
          · exact Finset.mem_singleton_self 0
          · have h1 : st3.wMat 1 (1 : Fin 4) = ε := by rw [hst3_w, hst2_w]; simp
            have hle1 : realThreshold counterexampleM₂ {0, 1, 2} (st3.wMat 1) 3 ≤ ε := h1 ▸ hle
            linarith
          · have h2' : st3.wMat 1 (2 : Fin 4) = 2 * ε := by rw [hst3_w]; simp
            have hle2 : realThreshold counterexampleM₂ {0, 1, 2} (st3.wMat 1) 3 ≤ 2 * ε :=
              h2' ▸ hle
            linarith
          · exact absurd (Finset.mem_filter.mp hf).1 (by decide)
        have hle1 := (Finset.card_le_card hsub).trans (Finset.card_singleton 0).le
        omega
    · have hsub : ({0, 2} : Finset (Fin 4)) ⊆
          ({0, 1, 2} : Finset (Fin 4)).filter (fun f ↦ 2 * ε ≤ st3.wMat 1 f) := fun f hf ↦ by
        refine Finset.mem_filter.mpr
          ⟨by rcases Finset.mem_insert.mp hf with rfl | hf1 <;> simp_all, ?_⟩
        rcases Finset.mem_insert.mp hf with rfl | hf1
        · have h0 : st3.wMat 1 (0 : Fin 4) = 1 := by rw [hst3_w, hst2_w]; simp
          linarith
        · rcases Finset.mem_singleton.mp hf1 with rfl
          have h2' : st3.wMat 1 (2 : Fin 4) = 2 * ε := by rw [hst3_w]; simp
          linarith
      exact (show (2 : ℕ) ≤ ({0, 2} : Finset (Fin 4)).card from by decide).trans
        (Finset.card_le_card hsub)
  have hstep4_acc : LocalRatioAccepts M w 1 st3 3 := by
    rw [localRatioAccepts_iff]
    refine ⟨fun i ↦ hnl i 3, ?_⟩
    rw [Fin.sum_univ_two, hM0, hM1, hst3_mem, h3_thr0, h3_thr1]; simp [w]; linarith
  have hst_eq : st = localRatioStep M w 1 ⊤ st3 3 := runLocalRatio_snoc M w 1 ⊤ [0, 1, 2] 3
  have hacc_all : st.accepted = Finset.univ := by
    rw [hst_eq, localRatioStep_accepted_of_accept hstep4_acc, hst3_acc]
    ext x; fin_cases x <;> simp
  have hS_list : S_list = [0, 1, 2, 3] := by simp [S_list, hacc_all]
  have hrg : reverseGreedy M S_list = {2, 3} := by
    rw [hS_list]
    let step : Finset (Fin 4) → Fin 4 → Finset (Fin 4) := fun acc e ↦
      let _ := Classical.propDecidable (∀ i, (M i).Indep (insert e (acc : Set (Fin 4))))
      if ∀ i, (M i).Indep (insert e (acc : Set (Fin 4))) then insert e acc else acc
    change List.foldl step ∅ ([0, 1, 2, 3] : List (Fin 4)).reverse = {2, 3}
    rw [show ([0, 1, 2, 3] : List (Fin 4)).reverse = [3, 2, 1, 0] from rfl]
    have hstep3 : step ∅ 3 = {3} := by
      dsimp only [step]; split_ifs with h
      · simp
      · refine False.elim (h fun i ↦ ?_)
        rcases i with ⟨_ | _ | _, hi⟩
        · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, hM0, counterexampleM₁_indep_iff]
          intro hsub; exact absurd (hsub (mem_insert (0 : Fin 4) _)) (by simp)
        · rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl, hM1, counterexampleM₂_indep_iff]; simp
        · omega
    have hstep2 : step {3} 2 = {2, 3} := by
      dsimp only [step]; split_ifs with h
      · rfl
      · refine False.elim (h fun i ↦ ?_)
        rcases i with ⟨_ | _ | _, hi⟩
        · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, hM0, counterexampleM₁_indep_iff]
          intro hsub; exact absurd (hsub (mem_insert (0 : Fin 4) _)) (by simp)
        · rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl, hM1, counterexampleM₂_indep_iff,
            Finset.coe_singleton, encard_pair (by decide : (2 : Fin 4) ≠ 3)]
        · omega
    have hstep1 : step {2, 3} 1 = {2, 3} := by
      dsimp only [step]; split_ifs with h
      · exfalso
        have h1 := h 1
        rw [hM1, counterexampleM₂_indep_iff, Finset.coe_insert, Finset.coe_singleton,
          encard_insert_of_notMem (by decide), encard_pair (by decide : (2 : Fin 4) ≠ 3)] at h1
        exact absurd h1 (by decide)
      · rfl
    have hstep0 : step {2, 3} 0 = {2, 3} := by
      dsimp only [step]; split_ifs with h
      · exfalso
        have h1 := h 1
        rw [hM1, counterexampleM₂_indep_iff, Finset.coe_insert, Finset.coe_singleton,
          encard_insert_of_notMem (by decide), encard_pair (by decide : (2 : Fin 4) ≠ 3)] at h1
        exact absurd h1 (by decide)
      · rfl
    rw [List.foldl_cons, hstep3, List.foldl_cons, hstep2, List.foldl_cons, hstep1,
      List.foldl_cons, hstep0, List.foldl_nil]
  refine ⟨hacc_all, hrg, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]; simp [w]; ring
  · rw [counterexampleM₁_indep_iff]
    intro hsub; exact absurd (hsub (mem_insert (0 : Fin 4) _)) (by simp)
  · rw [counterexampleM₂_indep_iff, encard_pair (by decide)]
  · rw [Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)]; simp [w]; ring

/-- **Unbounded approximation ratio for `reverseGreedy`**: on `Fin 4` with `counterexampleM₁`,
`counterexampleM₂` and stream `[0, 1, 2, 3]`, for every `C : ℝ` there exist nonnegative weights
`w` such that the optimum intersection weight strictly exceeds `C` times the `reverseGreedy`
weight. -/
theorem counterexample_no_constant_approx :
    ∃ (M₁ M₂ : Matroid (Fin 4)) (L : List (Fin 4)),
      L.Nodup ∧ (∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) ∧
      ∀ C : ℝ, ∃ w : Fin 4 → ℝ, (∀ x, 0 ≤ w x) ∧
        let st := runLocalRatioTwo M₁ M₂ w 1 ⊤ L
        ∃ I : Finset (Fin 4), M₁.Indep (I : Set (Fin 4)) ∧ M₂.Indep (I : Set (Fin 4)) ∧
          C * ∑ x ∈ reverseGreedy (twoMatroids M₁ M₂) (L.filter (· ∈ st.accepted)), w x <
            ∑ x ∈ I, w x := by
  refine ⟨counterexampleM₁, counterexampleM₂, [0, 1, 2, 3], by decide,
    fun e _ ↦ ⟨by simp, by simp⟩, fun C ↦ ?_⟩
  let ε : ℝ := 1 / (6 * max C 1 + 4)
  have hden : 0 < 6 * max C 1 + 4 := by linarith [le_max_right C 1]
  have hε0 : 0 < ε := div_pos zero_lt_one hden
  have hε2 : ε < 1 / 2 := by
    rw [div_lt_div_iff₀ hden two_pos]
    linarith [le_max_right C 1]
  let w : Fin 4 → ℝ := ![1, 1 + ε, 2 * ε, 3 * ε]
  have hw_nn : ∀ x : Fin 4, 0 ≤ w x := fun x ↦ by
    fin_cases x <;> simp [w] <;> linarith
  obtain ⟨_, hrg, hsum_rg, hI1, hI2, hsum_opt⟩ := counterexample_reverseGreedy_explicit hε0 hε2
  refine ⟨w, hw_nn, {1, 3}, by simpa using hI1, by simpa using hI2, ?_⟩
  rw [hrg, hsum_rg, hsum_opt]
  have hCε : C * (5 * ε) ≤ max C 1 * (5 * ε) :=
    mul_le_mul_of_nonneg_right (le_max_left C 1) (by linarith)
  have hlt1 : max C 1 * (5 * ε) < 1 := by
    have hmul : max C 1 * (5 * ε) = (5 * max C 1) / (6 * max C 1 + 4) := by
      simp [ε]; ring
    rw [hmul, div_lt_one hden]
    linarith [le_max_right C 1]
  linarith

end ReverseGreedyCounterexample

/-! ### 2. Weight-Decreasing Dominance Order, `\ref{gee}`, `\ref{nfty}`, `\ref{lemma:atleastgain}`,
and `\ref{k2}` -/

section KernelAnalysis

variable {α : Type*}

/-- Weight-nonincreasing strict order with strict tie-breaker `lt_tie`: `x` precedes `y` iff
`w y < w x` or `w x = w y ∧ lt_tie x y`. -/
def ltWeight (w : α → ℝ) (lt_tie : α → α → Prop) (x y : α) : Prop :=
  w y < w x ∨ (w x = w y ∧ lt_tie x y)

lemma ltWeight_def (w : α → ℝ) (lt_tie : α → α → Prop) (x y : α) :
    ltWeight w lt_tie x y ↔ w y < w x ∨ (w x = w y ∧ lt_tie x y) := Iff.rfl

lemma ltWeight_anti {w : α → ℝ} {lt_tie : α → α → Prop} {x y : α}
    (h : ltWeight w lt_tie x y) : w y ≤ w x := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.ge

instance instIsStrictTotalOrderLtWeight (w : α → ℝ) (lt_tie : α → α → Prop)
    [IsStrictTotalOrder α lt_tie] :
    IsStrictTotalOrder α (ltWeight w lt_tie) where
  irrefl _ h := by
    rcases h with hlt | ⟨_, ht⟩
    · exact lt_irrefl _ hlt
    · exact irrefl_of lt_tie _ ht
  trans _ _ _ hxy hyz := by
    rcases hxy with h1 | ⟨he1, ht1⟩ <;> rcases hyz with h2 | ⟨he2, ht2⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, IsTrans.trans _ _ _ ht1 ht2⟩
  trichotomous x y hxy hyx := by
    simp only [ltWeight, not_or, not_and, not_lt] at hxy hyx
    have hweq : w x = w y := le_antisymm hxy.1 hyx.1
    exact Std.Trichotomous.trichotomous x y (hxy.2 hweq) (hyx.2 hweq.symm)

/-- **Generalized weighted local-ratio gain bound**: for any `k ≥ 1`, `1 ≤ α_thr`,
`y : WithTop ℝ`, and common-independent `I ⊆ L`,
`∑ e ∈ I, w e ≤ (k : ℝ) * α_thr * ∑ x ∈ st.accepted, st.gain x`. -/
theorem sum_le_card_mul_alpha_accepted_gain [DecidableEq α] {k : ℕ} [NeZero k]
    (M : Fin k → Matroid α) (w : α → ℝ) {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ i, ∀ e ∈ L, e ∈ (M i).E)
    {I : Finset α} (hIL : ∀ e ∈ I, e ∈ L) (hI : ∀ i, (M i).Indep (I : Set α)) :
    ∑ e ∈ I, w e ≤ (k : ℝ) * α_thr *
      ∑ x ∈ (runLocalRatio M w α_thr y L).accepted, (runLocalRatio M w α_thr y L).gain x := by
  set st := runLocalRatio M w α_thr y L
  have hinv := runLocalRatio_invariant M w hα y hNodup hLE
  have hle_e : ∀ e ∈ I, w e ≤ ∑ i : Fin k, α_thr * st.wMat i e := fun e heI ↦ by
    have he_seen : e ∈ st.seen := by
      change e ∈ (runLocalRatio M w α_thr y L).seen
      rw [runLocalRatio_seen, List.mem_toFinset]
      exact hIL e heI
    have he_nl : ∀ i, e ∉ (M i).closure ∅ := fun i ↦
      ((M i).empty_indep.notMem_closure_iff_of_notMem (notMem_empty e)
        ((hI i).subset_ground heI)).mpr
          (by simpa using (hI i).subset (singleton_subset_iff.mpr heI))
    rw [← Finset.mul_sum]
    exact hinv.w_le_alpha_mul_sum_wMat hα he_seen he_nl
  have hsum_w : ∑ e ∈ I, w e ≤ ∑ i : Fin k, α_thr * ∑ e ∈ I, st.wMat i e := by
    calc
      ∑ e ∈ I, w e ≤ ∑ e ∈ I, ∑ i : Fin k, α_thr * st.wMat i e := Finset.sum_le_sum hle_e
      _ = ∑ i : Fin k, ∑ e ∈ I, α_thr * st.wMat i e := Finset.sum_comm
      _ = ∑ i : Fin k, α_thr * ∑ e ∈ I, st.wMat i e := by simp_rw [← Finset.mul_sum]
  have hi_le : ∀ i : Fin k, α_thr * ∑ e ∈ I, st.wMat i e ≤
      α_thr * ∑ x ∈ st.accepted, st.gain x := fun i ↦
    mul_le_mul_of_nonneg_left
      (goodsubset_global_sum_le_accepted_gain M w hα y hNodup hLE i (hI i) hIL)
      (zero_le_one.trans hα)
  calc
    ∑ e ∈ I, w e
      ≤ ∑ i : Fin k, α_thr * ∑ e ∈ I, st.wMat i e := hsum_w
    _ ≤ ∑ _i : Fin k, α_thr * ∑ x ∈ st.accepted, st.gain x :=
        Finset.sum_le_sum fun i _ ↦ hi_le i
    _ = (k : ℝ) * α_thr * ∑ x ∈ st.accepted, st.gain x := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Unweighted `α_thr = 1` gain bound**: for `runLocalRatioTwo M₁ M₂ w 1 ⊤ L`, every
common-independent subset `I ⊆ L` satisfies `w(I) ≤ 2 * g(S)` (`mem = accepted` at `y = ⊤`). -/
theorem gee [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E)
    {I : Finset α} (hIL : ∀ e ∈ I, e ∈ L) (hI₁ : M₁.Indep (I : Set α))
    (hI₂ : M₂.Indep (I : Set α)) :
    ∑ e ∈ I, w e ≤ 2 *
      ∑ x ∈ (runLocalRatioTwo M₁ M₂ w 1 ⊤ L).mem, (runLocalRatioTwo M₁ M₂ w 1 ⊤ L).gain x := by
  let M := twoMatroids M₁ M₂
  have hLE' : ∀ i : Fin 2, ∀ e ∈ L, e ∈ (M i).E := fun i e he ↦ by
    fin_cases i
    · exact (hLE e he).1
    · exact (hLE e he).2
  have hI' : ∀ i : Fin 2, (M i).Indep (I : Set α) := fun i ↦ by
    fin_cases i
    · exact hI₁
    · exact hI₂
  have hmain := sum_le_card_mul_alpha_accepted_gain M w le_rfl ⊤ hNodup hLE' hIL hI'
  have htop := runLocalRatio_eq_y_top M w le_rfl ⊤ hNodup hLE'
  have hmem_eq : (runLocalRatio M w 1 ⊤ L).mem = (runLocalRatio M w 1 ⊤ L).accepted :=
    htop.2.2.1
  rw [runLocalRatioTwo_def]
  change ∑ e ∈ I, w e ≤
    2 * ∑ x ∈ (runLocalRatio M w 1 ⊤ L).mem, (runLocalRatio M w 1 ⊤ L).gain x
  rw [hmem_eq]
  simpa using hmain

/-- **Weighted `α_thr`-thresholded local-ratio gain bound**: for
`runLocalRatioTwo M₁ M₂ w α_thr ⊤ L` with `1 ≤ α_thr`, every common-independent subset `I ⊆ L`
satisfies `w(I) ≤ 2 * α_thr * g(S)`. -/
theorem nfty [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ) {α_thr : ℝ} (hα : 1 ≤ α_thr)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E)
    {I : Finset α} (hIL : ∀ e ∈ I, e ∈ L) (hI₁ : M₁.Indep (I : Set α))
    (hI₂ : M₂.Indep (I : Set α)) :
    ∑ e ∈ I, w e ≤ 2 * α_thr *
      ∑ x ∈ (runLocalRatioTwo M₁ M₂ w α_thr ⊤ L).mem,
        (runLocalRatioTwo M₁ M₂ w α_thr ⊤ L).gain x := by
  let M := twoMatroids M₁ M₂
  have hLE' : ∀ i : Fin 2, ∀ e ∈ L, e ∈ (M i).E := fun i e he ↦ by
    fin_cases i
    · exact (hLE e he).1
    · exact (hLE e he).2
  have hI' : ∀ i : Fin 2, (M i).Indep (I : Set α) := fun i ↦ by
    fin_cases i
    · exact hI₁
    · exact hI₂
  have hmain := sum_le_card_mul_alpha_accepted_gain M w hα ⊤ hNodup hLE' hIL hI'
  have htop := runLocalRatio_eq_y_top M w hα ⊤ hNodup hLE'
  have hmem_eq : (runLocalRatio M w α_thr ⊤ L).mem = (runLocalRatio M w α_thr ⊤ L).accepted :=
    htop.2.2.1
  rw [runLocalRatioTwo_def]
  change ∑ e ∈ I, w e ≤
    2 * α_thr * ∑ x ∈ (runLocalRatio M w α_thr ⊤ L).mem, (runLocalRatio M w α_thr ⊤ L).gain x
  rw [hmem_eq]
  simpa using hmain

/-- **Subset matroid-kernel extraction**: any subset `S₀ ⊆ st.accepted` contains a
common-independent subset `T ⊆ S₀` with `∑ x ∈ S₀, st.gain x ≤ ∑ x ∈ T, w x`. -/
theorem atleastgain_subset [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E)
    {S₀ : Finset α} (hS₀ : S₀ ⊆ (runLocalRatioTwo M₁ M₂ w α_thr y L).accepted) :
    ∃ T ⊆ S₀, M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α) ∧
      ∑ x ∈ S₀, (runLocalRatioTwo M₁ M₂ w α_thr y L).gain x ≤ ∑ x ∈ T, w x := by
  let M := twoMatroids M₁ M₂
  have hLE' : ∀ i : Fin 2, ∀ e ∈ L, e ∈ (M i).E := fun i e he ↦ by
    fin_cases i
    · exact (hLE e he).1
    · exact (hLE e he).2
  set st := runLocalRatio M w α_thr y L
  have hinv := runLocalRatio_invariant M w hα y hNodup hLE'
  have hS₀_seen : S₀ ⊆ st.seen := hS₀.trans hinv.accepted_subset_seen
  have hS₀E₁ : (S₀ : Set α) ⊆ M₁.E := fun x hx ↦ hinv.seen_subset_ground 0 (hS₀_seen hx)
  have hS₀E₂ : (S₀ : Set α) ⊆ M₂.E := fun x hx ↦ hinv.seen_subset_ground 1 (hS₀_seen hx)
  let lt₁ := ltWeight (st.wMat 0) WellOrderingRel
  let lt₂ := ltWeight (st.wMat 1) WellOrderingRel
  obtain ⟨T, hK⟩ := exists_isMatroidKernelOn_finset M₁ M₂ lt₁ lt₂ hS₀E₁ hS₀E₂
  obtain ⟨S₁, S₂, hS₀_eq, hTS₁, hTS₂, hdom₁, hdom₂⟩ := hK.exists_finset_union_partition
  have hKS₀ : T ⊆ S₀ := Finset.coe_subset.mp hK.subset
  have hS₁_sub : S₁ ⊆ S₀ := hS₀_eq ▸ Finset.subset_union_left
  have hS₂_sub : S₂ ⊆ S₀ := hS₀_eq ▸ Finset.subset_union_right
  obtain ⟨T₁', hT₁'S₁, hT₁'_bas, hsum₁⟩ :=
    goodsubset_subset M w hα y hNodup hLE' 0 (hS₁_sub.trans hS₀)
  obtain ⟨T₂', hT₂'S₂, hT₂'_bas, hsum₂⟩ :=
    goodsubset_subset M w hα y hNodup hLE' 1 (hS₂_sub.trans hS₀)
  have hw₁_opt : ∑ x ∈ T₁', st.wMat 0 x ≤ ∑ x ∈ T, st.wMat 0 x :=
    hK.indep_left.sum_le_sum_of_subset_domSet hTS₁ hT₁'S₁ hT₁'_bas.indep hdom₁
      (fun x _ ↦ hinv.wMat_nonneg 0 x) (fun _ _ _ _ hlt ↦ ltWeight_anti hlt)
  have hw₂_opt : ∑ x ∈ T₂', st.wMat 1 x ≤ ∑ x ∈ T, st.wMat 1 x :=
    hK.indep_right.sum_le_sum_of_subset_domSet hTS₂ hT₂'S₂ hT₂'_bas.indep hdom₂
      (fun x _ ↦ hinv.wMat_nonneg 1 x) (fun _ _ _ _ hlt ↦ ltWeight_anti hlt)
  have hgain_nn : ∀ x ∈ S₁ ∩ S₂, 0 ≤ st.gain x := fun x hx ↦
    (hinv.gain_pos x (hS₀ (hS₁_sub (Finset.mem_inter.mp hx).1))).le
  have hT_inter : T ⊆ S₁ ∩ S₂ := Finset.subset_inter hTS₁ hTS₂
  have hsum_T_le : ∑ x ∈ T, st.gain x ≤ ∑ x ∈ S₁ ∩ S₂, st.gain x :=
    Finset.sum_le_sum_of_subset_of_nonneg hT_inter fun x hx _ ↦ hgain_nn x hx
  have hsum_union : ∑ x ∈ S₀, st.gain x + ∑ x ∈ S₁ ∩ S₂, st.gain x =
      ∑ x ∈ S₁, st.gain x + ∑ x ∈ S₂, st.gain x := by
    rw [hS₀_eq]
    exact Finset.sum_union_inter
  have hsum_wT : ∑ x ∈ T, st.wMat 0 x + ∑ x ∈ T, st.wMat 1 x =
      ∑ x ∈ T, w x + ∑ x ∈ T, st.gain x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hxT ↦ ?_
    have hsum2 := hinv.sum_wMat_accepted x (hS₀ (hKS₀ hxT))
    rw [Fin.sum_univ_two] at hsum2
    norm_num [Nat.cast_ofNat] at hsum2
    exact hsum2
  refine ⟨T, hKS₀, hK.indep_left, hK.indep_right, ?_⟩
  change ∑ x ∈ S₀, st.gain x ≤ ∑ x ∈ T, w x
  change ∑ x ∈ S₁, st.gain x ≤ ∑ x ∈ T₁', st.wMat 0 x at hsum₁
  change ∑ x ∈ S₂, st.gain x ≤ ∑ x ∈ T₂', st.wMat 1 x at hsum₂
  linarith [hsum₁, hsum₂, hw₁_opt, hw₂_opt]

/-- **Matroid-kernel extraction on retained elements**: for any `1 ≤ α_thr` and `y : WithTop ℝ`,
the retained set `st.mem` contains a common-independent subset `T ⊆ st.mem` satisfying
`∑ x ∈ st.mem, st.gain x ≤ ∑ x ∈ T, w x`. -/
theorem atleastgain [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ)
    {α_thr : ℝ} (hα : 1 ≤ α_thr) (y : WithTop ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    let st := runLocalRatioTwo M₁ M₂ w α_thr y L
    ∃ T ⊆ st.mem, M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α) ∧
      ∑ x ∈ st.mem, st.gain x ≤ ∑ x ∈ T, w x := by
  let M := twoMatroids M₁ M₂
  have hLE' : ∀ i : Fin 2, ∀ e ∈ L, e ∈ (M i).E := fun i e he ↦ by
    fin_cases i
    · exact (hLE e he).1
    · exact (hLE e he).2
  have hinv := runLocalRatio_invariant M w hα y hNodup hLE'
  exact atleastgain_subset M₁ M₂ w hα y hNodup hLE hinv.mem_subset_accepted

/-- **Weighted 2-matroid intersection 2-approximation**: `runLocalRatioTwo M₁ M₂ w 1 ⊤ L` outputs
a subset `S = st.mem` containing a common-independent subset `T ⊆ S` whose `w`-weight is at
least half of the weight of any common-independent subset `I ⊆ L`. -/
theorem k2 [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    let st := runLocalRatioTwo M₁ M₂ w 1 ⊤ L
    ∃ T ⊆ st.mem, M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α) ∧
      ∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
        ∑ e ∈ I, w e ≤ 2 * ∑ x ∈ T, w x := by
  obtain ⟨T, hTS, hT₁, hT₂, hgain⟩ := atleastgain M₁ M₂ w le_rfl ⊤ hNodup hLE
  refine ⟨T, hTS, hT₁, hT₂, fun I hIL hI₁ hI₂ ↦ ?_⟩
  have hgee := gee M₁ M₂ w hNodup hLE hIL hI₁ hI₂
  linarith

/-- **`2α`-approximation without element deletion (`y = ⊤`, `1 ≤ α_thr`)**: combines the
thresholded local-ratio gain bound and matroid-kernel extraction. -/
theorem k2_alpha [DecidableEq α] (M₁ M₂ : Matroid α) (w : α → ℝ) {α_thr : ℝ} (hα : 1 ≤ α_thr)
    {L : List α} (hNodup : L.Nodup) (hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) :
    let st := runLocalRatioTwo M₁ M₂ w α_thr ⊤ L
    ∃ T ⊆ st.mem, M₁.Indep (T : Set α) ∧ M₂.Indep (T : Set α) ∧
      ∀ I : Finset α, (∀ e ∈ I, e ∈ L) → M₁.Indep (I : Set α) → M₂.Indep (I : Set α) →
        ∑ e ∈ I, w e ≤ 2 * α_thr * ∑ x ∈ T, w x := by
  obtain ⟨T, hTS, hT₁, hT₂, hgain⟩ := atleastgain M₁ M₂ w hα ⊤ hNodup hLE
  refine ⟨T, hTS, hT₁, hT₂, fun I hIL hI₁ hI₂ ↦ ?_⟩
  have hnfty := nfty M₁ M₂ w hα hNodup hLE hIL hI₁ hI₂
  have h2α : 0 ≤ 2 * α_thr := by linarith
  exact hnfty.trans (mul_le_mul_of_nonneg_left hgain h2α)

/-- Non-degenerate unconditional non-vacuity witness for `Papers.arxiv_2102_04348.k2`: on
`Fin 4` with distinct non-free matroids `Papers.arxiv_2102_04348.counterexampleM₁` and
`Papers.arxiv_2102_04348.counterexampleM₂` of rank at least `2`, non-constant strictly positive
weights `![1, 5 / 4, 1 / 2, 3 / 4]`, and stream `[0, 1, 2, 3]`, `runLocalRatioTwo` produces a
nonempty common-independent subset `T ⊆ st.mem` of strictly positive weight satisfying the
two-approximation guarantee. -/
theorem exists_k2_nontrivial_witness :
    ∃ (M₁ M₂ : Matroid (Fin 4)) (w : Fin 4 → ℝ) (L : List (Fin 4)),
      M₁ ≠ M₂ ∧ M₁.E = univ ∧ M₂.E = univ ∧
      ¬ M₁.Indep univ ∧ ¬ M₂.Indep univ ∧
      2 ≤ M₁.rank ∧ 2 ≤ M₂.rank ∧
      (∀ x, 0 < w x) ∧ (∃ x y, w x ≠ w y) ∧
      3 ≤ L.length ∧ L.Nodup ∧ (∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E) ∧
      ∃ T ⊆ (runLocalRatioTwo M₁ M₂ w 1 ⊤ L).mem,
        M₁.Indep (T : Set (Fin 4)) ∧ M₂.Indep (T : Set (Fin 4)) ∧
        T.Nonempty ∧ 0 < ∑ x ∈ T, w x ∧
        ∀ I : Finset (Fin 4), (∀ e ∈ I, e ∈ L) →
          M₁.Indep (I : Set (Fin 4)) → M₂.Indep (I : Set (Fin 4)) →
          ∑ e ∈ I, w e ≤ 2 * ∑ x ∈ T, w x := by
  let M₁ : Matroid (Fin 4) := counterexampleM₁
  let M₂ : Matroid (Fin 4) := counterexampleM₂
  let w : Fin 4 → ℝ := ![1, 5 / 4, 1 / 2, 3 / 4]
  let L : List (Fin 4) := [0, 1, 2, 3]
  have hM_ne : M₁ ≠ M₂ := fun heq ↦ by
    have h01_2 : M₂.Indep ({0, 1} : Set (Fin 4)) := by
      rw [show M₂ = counterexampleM₂ from rfl, counterexampleM₂_indep_iff,
        encard_pair (by decide : (0 : Fin 4) ≠ 1)]
    have h01_1 : M₁.Indep ({0, 1} : Set (Fin 4)) := heq ▸ h01_2
    rw [show M₁ = counterexampleM₁ from rfl, counterexampleM₁_indep_iff] at h01_1
    exact h01_1 Subset.rfl
  have hE₁ : M₁.E = univ := counterexampleM₁_ground
  have hE₂ : M₂.E = univ := counterexampleM₂_ground
  have hnf₁ : ¬ M₁.Indep univ := by
    rw [show M₁ = counterexampleM₁ from rfl, counterexampleM₁_indep_iff]
    simp
  have hnf₂ : ¬ M₂.Indep univ := by
    rw [show M₂ = counterexampleM₂ from rfl, counterexampleM₂_indep_iff]
    simp only [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]
    decide
  let I₀ : Finset (Fin 4) := {1, 3}
  have hI₀L : ∀ e ∈ I₀, e ∈ L := by decide
  have hI₀₁ : M₁.Indep (I₀ : Set (Fin 4)) := by
    rw [show M₁ = counterexampleM₁ from rfl, counterexampleM₁_indep_iff]
    intro hsub
    exact absurd (hsub (mem_insert (0 : Fin 4) _)) (by simp [I₀])
  have hI₀₂ : M₂.Indep (I₀ : Set (Fin 4)) := by
    rw [show M₂ = counterexampleM₂ from rfl, counterexampleM₂_indep_iff]
    simp [I₀, encard_pair (by decide : (1 : Fin 4) ≠ 3)]
  have hrk₁ : 2 ≤ M₁.rank := by
    have h2e : (2 : ℕ∞) ≤ M₁.eRank := by
      simpa [I₀, encard_pair (by decide : (1 : Fin 4) ≠ 3)] using hI₀₁.encard_le_eRank
    rw [Matroid.rank_def]
    exact ENat.toNat_le_toNat h2e ((Matroid.eRank_ne_top_iff M₁).mpr inferInstance)
  have hrk₂ : 2 ≤ M₂.rank := by
    rw [Matroid.rank_def, show M₂ = counterexampleM₂ from rfl, counterexampleM₂,
      Matroid.unifOn_eRank_eq]
    simp only [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]
    decide
  have hw_pos : ∀ x : Fin 4, 0 < w x := fun x ↦ by
    fin_cases x <;> norm_num [w]
  have hw_nc : ∃ x y : Fin 4, w x ≠ w y := ⟨0, 1, by norm_num [w]⟩
  have hL_len : 3 ≤ L.length := by decide
  have hNodup : L.Nodup := by decide
  have hLE : ∀ e ∈ L, e ∈ M₁.E ∧ e ∈ M₂.E := fun e _ ↦ ⟨hE₁ ▸ mem_univ e, hE₂ ▸ mem_univ e⟩
  obtain ⟨T, hT_sub, hT₁, hT₂, hbound⟩ := k2 M₁ M₂ w hNodup hLE
  have hI₀_sum : ∑ e ∈ I₀, w e = 2 := by
    rw [show I₀ = {1, 3} from rfl, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3)]
    norm_num [w]
  have hI₀_bd := hbound I₀ hI₀L hI₀₁ hI₀₂
  have hT_pos : 0 < ∑ x ∈ T, w x := by
    rw [hI₀_sum] at hI₀_bd
    linarith
  have hT_ne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hT_pos
  exact ⟨M₁, M₂, w, L, hM_ne, hE₁, hE₂, hnf₁, hnf₂, hrk₁, hrk₂, hw_pos, hw_nc,
    hL_len, hNodup, hLE, T, hT_sub, hT₁, hT₂, hT_ne, hT_pos, hbound⟩

end KernelAnalysis

end Papers.arxiv_2102_04348

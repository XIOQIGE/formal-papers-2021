module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.Defs
public import Papers.arxiv_2102_08476.Sketches
public import Papers.arxiv_2102_08476.TopKKernels
public import CslibFrontier.Computability.Streaming.Basic
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching Kernel and `(1 + ε)`-Approximation Algorithms (`arXiv:2102.08476`, Section 4.1)

This module formalizes Section 4.1 of McGregor, Tench, and Vu (`arXiv:2102.08476`):

1. **Matching Kernel Lemmas** (`lem:matching` and `lem:matching2`, `main.tex:362-374`): any
   truncated maximal matching `M'_i ⊆ M_i` of size `min (k + d k) |M_i|` per set size `i ∈ [1, d]`
   together with all intersecting sets `D_i` contains an exact optimum for both `Max Coverage` and
   `Max Unique Coverage`.
2. **Case-1 Source Note Counterexample** (`matchingKernel_space_counterexample`, `main.tex:382`):
   storing `D_d ∪ M'_d` already requires `d * (k + d * k) * (1 + d * (r - 1)) = Θ(d³ k r)` stored
   elements (and `Θ(d⁴ k r)` summed over `i = 1..d`), refuting the `Õ(d² k r)` prose claim.
3. **Section 4.1 Main Theorem (`main.tex:384-386`)**: combining `topK_uc_kernel` / `topK_mc_kernel`
   and `topKMaintain` (`TopKKernels.lean`) with the multi-guess subsampling framework of
   `Sketches.lean` yields concrete one-pass randomized streaming algorithms achieving a
   `(1 + ε)`-approximation to both `Max Unique Coverage` and `Max Coverage` in
   `Õ(ε⁻³ k³ r) ≤ Õ(ε⁻⁴ k³ r)` bits.

## Main results

* `lemma_matching`, `lemma_matching2`: matching kernel lemmas (`lem:matching`, `lem:matching2`).
* `matchingKernel_space_counterexample`: counterexample to the `Õ(d² k r)` prose claim.
* `theorem_matching_approx_uc`, `theorem_matching_approx_mc`: Section 4.1 streaming theorems.
-/

public section

namespace Papers.arxiv_2102_08476

open Finset Cslib.Streaming Cslib.Probability

/-! ### Matching Kernel Lemmas (`lem:matching`, `lem:matching2`, `main.tex:361-379`) -/

section MatchingLemmas

variable {α : Type*}

/-- A sub-collection `M` is a **matching** if its sets are pairwise disjoint (`main.tex:361`). -/
@[expose] def IsMatching (M : Finset (Finset α)) : Prop :=
  (M : Set (Finset α)).PairwiseDisjoint id

/-- `M` is a **maximal matching** in `C` if `M ⊆ C`, `M` is a matching, and no set in `C \ M` is
disjoint from all sets in `M` (`main.tex:361`). -/
@[expose] def IsMaximalMatching (M C : Finset (Finset α)) : Prop :=
  M ⊆ C ∧ IsMatching M ∧ ∀ S ∈ C, S ∉ M → ∃ T ∈ M, ¬Disjoint S T

/-- **Lemma `lem:matching` (`main.tex:362-364`)**: If `M_i` is a maximal matching among the sets
of size `i ≥ 1` in `C`, then every set of size `i` in `C` (and in particular every size-`i` set in
any optimal solution `O ⊆ C`) intersects some set in `M_i`. -/
theorem lemma_matching {C M : Finset (Finset α)} {i : ℕ} (hi : 1 ≤ i)
    (hmax : IsMaximalMatching M (C.filter fun S => S.card = i))
    {S : Finset α} (hSC : S ∈ C) (hSi : S.card = i) :
    ∃ T ∈ M, ¬Disjoint S T := by
  by_cases hSM : S ∈ M
  · refine ⟨S, hSM, ?_⟩
    rw [Finset.not_disjoint_iff]
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < S.card)
    exact ⟨x, hx, hx⟩
  · exact hmax.2.2 S (mem_filter.mpr ⟨hSC, hSi⟩) hSM

variable [DecidableEq α]

private theorem card_union_matching_of_disjoint {O' P : Finset (Finset α)}
    (hmatch : IsMatching P) (hdisj : ∀ T ∈ P, Disjoint T (covered O')) :
    (covered (O' ∪ P)).card = (covered O').card + ∑ T ∈ P, T.card ∧
    (uniquelyCovered (O' ∪ P)).card = (uniquelyCovered O').card + ∑ T ∈ P, T.card := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert S P hSP ih =>
    have hmatchP : IsMatching P := fun A hA B hB hne =>
      hmatch (mem_insert_of_mem hA) (mem_insert_of_mem hB) hne
    have hdisjP : ∀ T ∈ P, Disjoint T (covered O') := fun T hT => hdisj T (mem_insert_of_mem hT)
    obtain ⟨ih_mc, ih_uc⟩ := ih hmatchP hdisjP
    have hSdisj : Disjoint S (covered (O' ∪ P)) := by
      rw [covered_union, disjoint_union_right]
      refine ⟨hdisj S (mem_insert_self S P), ?_⟩
      rw [disjoint_left]
      intro x hxS hxP
      obtain ⟨T, hTP, hxT⟩ := mem_covered.mp hxP
      have hne : S ≠ T := fun h => hSP (h ▸ hTP)
      exact disjoint_left.mp
        (hmatch (mem_insert_self S P) (mem_insert_of_mem hTP) hne) hxS hxT
    rw [union_insert, sum_insert hSP, card_covered_insert_of_disjoint hSdisj,
      card_uniquelyCovered_insert_of_disjoint hSdisj, ih_mc, ih_uc]
    omega

private theorem card_filter_not_disjoint_le_of_matching {M : Finset (Finset α)}
    (hmatch : IsMatching M) (E : Finset α) :
    (M.filter fun T => ¬Disjoint T E).card ≤ E.card := by
  classical
  have hwit : ∀ T ∈ M.filter fun T => ¬Disjoint T E, ∃ x ∈ E, x ∈ T := by
    intro T hT
    obtain ⟨x, hxT, hxE⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp hT).2
    exact ⟨x, hxE, hxT⟩
  choose f hfE hfT using hwit
  by_cases hE : E.Nonempty
  · obtain ⟨x₀, _⟩ := hE
    refine Finset.card_le_card_of_injOn (fun T => if h : T ∈ M.filter fun T => ¬Disjoint T E
        then f T h else x₀) ?_ ?_
    · intro T hT
      rw [mem_coe] at hT ⊢
      dsimp only
      rw [dite_eq_left hT]
      exact hfE T hT
    · intro T₁ hT₁ T₂ hT₂ hEq
      rw [mem_coe] at hT₁ hT₂
      dsimp only at hEq
      rw [dite_eq_left hT₁, dite_eq_left hT₂] at hEq
      by_contra hne
      have h1 := hfT T₁ hT₁
      have h2 : f T₁ hT₁ ∈ T₂ := hEq ▸ hfT T₂ hT₂
      exact disjoint_left.mp
        (hmatch (mem_filter.mp hT₁).1 (mem_filter.mp hT₂).1 hne) h1 h2
  · rw [not_nonempty_iff_eq_empty] at hE
    subst hE
    simp

/-- **Lemma `lem:matching2` (`main.tex:372-374`)**: For any collection `C` of sets of size at most
`d`, maximal matchings `M i` of size-`i` sets (`1 ≤ i ≤ d`), subsets `M' i ⊆ M i` of size
`min (k + d * k) #(M i)`, and intersecting families `D i = {S ∈ C | ∃ T ∈ M' i, ¬Disjoint S T}`,
the kernel `K = ⋃_{i=1}^d (D i ∪ M' i)` is a subset of `C` containing an exact optimum for both
`Max Coverage` and `Max Unique Coverage`. -/
theorem lemma_matching2 {C : Finset (Finset α)} {d k : ℕ}
    (hd : ∀ S ∈ C, S.card ≤ d)
    (M M' : ℕ → Finset (Finset α))
    (hmax : ∀ i ∈ Icc 1 d, IsMaximalMatching (M i) (C.filter fun S => S.card = i))
    (hM'sub : ∀ i ∈ Icc 1 d, M' i ⊆ M i)
    (hM'card : ∀ i ∈ Icc 1 d, (M' i).card = min (k + d * k) (M i).card) :
    let D (i : ℕ) := C.filter fun S => ∃ T ∈ M' i, ¬Disjoint S T
    let K := (Icc 1 d).biUnion fun i => D i ∪ M' i
    K ⊆ C ∧ maxCoverage k K = maxCoverage k C ∧
      maxUniqueCoverage k K = maxUniqueCoverage k C := by
  let D (i : ℕ) := C.filter fun S => ∃ T ∈ M' i, ¬Disjoint S T
  let K := (Icc 1 d).biUnion fun i => D i ∪ M' i
  have hKC : K ⊆ C := by
    intro S hS
    obtain ⟨i, hi, hSD⟩ := mem_biUnion.mp hS
    rcases mem_union.mp hSD with hD | hM'
    · exact (mem_filter.mp hD).1
    · exact (mem_filter.mp ((hmax i hi).1 (hM'sub i hi hM'))).1
  have hreplace : ∀ O : Finset (Finset α), O ⊆ C → O.card ≤ k →
      ∃ O' : Finset (Finset α), O' ⊆ K ∧ O'.card ≤ k ∧
        (covered O).card ≤ (covered O').card ∧
        (uniquelyCovered O).card ≤ (uniquelyCovered O').card := by
    intro O hOC hOk
    let O₀ := O.erase ∅
    have hO₀C : O₀ ⊆ C := (erase_subset ∅ O).trans hOC
    have hO₀k : O₀.card ≤ k := (card_erase_le).trans hOk
    have hO₀_pos : ∀ S ∈ O₀, 1 ≤ S.card := fun S hS =>
      Nat.pos_of_ne_zero fun h0 => (ne_of_mem_erase hS) (card_eq_zero.mp h0)
    have hcov₀ : (covered O).card = (covered O₀).card := by rw [covered_erase_empty]
    have huc₀ : (uniquelyCovered O).card = (uniquelyCovered O₀).card := by
      rw [uniquelyCovered_erase_empty]
    rw [hcov₀, huc₀]
    let trunc := (Icc 1 d).filter fun i => (M' i).card < (M i).card
    by_cases htr : trunc = ∅
    · have hO₀K : O₀ ⊆ K := by
        intro S hS
        have hSi : S.card ∈ Icc 1 d := mem_Icc.mpr ⟨hO₀_pos S hS, hd S (hO₀C hS)⟩
        have hnot : ¬(M' S.card).card < (M S.card).card := fun hlt =>
          notMem_empty S.card (htr ▸ mem_filter.mpr ⟨hSi, hlt⟩)
        have hEqM : M' S.card = M S.card :=
          eq_of_subset_of_card_le (hM'sub S.card hSi) (not_lt.mp hnot)
        obtain ⟨T, hTM, hnd⟩ := lemma_matching (hO₀_pos S hS) (hmax S.card hSi) (hO₀C hS) rfl
        exact mem_biUnion.mpr ⟨S.card, hSi,
          mem_union_left _ (mem_filter.mpr ⟨hO₀C hS, T, hEqM.symm ▸ hTM, hnd⟩)⟩
      exact ⟨O₀, hO₀K, hO₀k, le_rfl, le_rfl⟩
    · have htr_ne : trunc.Nonempty := nonempty_iff_ne_empty.mpr htr
      let j := trunc.max' htr_ne
      have hj_mem : j ∈ trunc := max'_mem trunc htr_ne
      have hj_Icc : j ∈ Icc 1 d := (mem_filter.mp hj_mem).1
      have hj_lt : (M' j).card < (M j).card := (mem_filter.mp hj_mem).2
      have hj_card : (M' j).card = k + d * k := by
        have hmin := hM'card j hj_Icc
        rw [min_eq_left] at hmin
        · exact hmin
        · omega
      let O_hi := O₀.filter fun S => j < S.card
      let O_lo := O₀.filter fun S => S.card ≤ j
      have hO_hiK : O_hi ⊆ K := by
        intro S hS
        have hSO₀ : S ∈ O₀ := (mem_filter.mp hS).1
        have hSj : j < S.card := (mem_filter.mp hS).2
        have hSi : S.card ∈ Icc 1 d := mem_Icc.mpr ⟨hO₀_pos S hSO₀, hd S (hO₀C hSO₀)⟩
        have hnot : ¬(M' S.card).card < (M S.card).card := fun hlt =>
          not_le.mpr hSj (le_max' trunc S.card (mem_filter.mpr ⟨hSi, hlt⟩))
        have hEqM : M' S.card = M S.card :=
          eq_of_subset_of_card_le (hM'sub S.card hSi) (not_lt.mp hnot)
        obtain ⟨T, hTM, hnd⟩ := lemma_matching (hO₀_pos S hSO₀) (hmax S.card hSi) (hO₀C hSO₀) rfl
        exact mem_biUnion.mpr ⟨S.card, hSi,
          mem_union_left _ (mem_filter.mpr ⟨hO₀C hSO₀, T, hEqM.symm ▸ hTM, hnd⟩)⟩
      have hO_split : O₀ = O_hi ∪ O_lo := by
        ext S
        simp only [O_hi, O_lo, mem_union, mem_filter]
        constructor
        · intro hS
          rcases lt_or_ge j S.card with h | h
          · exact Or.inl ⟨hS, h⟩
          · exact Or.inr ⟨hS, h⟩
        · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
      have hO_disj : Disjoint O_hi O_lo :=
        disjoint_left.mpr fun S h1 h2 => not_lt.mpr (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hcard_split : O₀.card = O_hi.card + O_lo.card := by
        rw [hO_split, card_union_of_disjoint hO_disj]
      have hM'j_match : IsMatching (M' j) := fun A hA B hB hne =>
        (hmax j hj_Icc).2.1 (hM'sub j hj_Icc hA) (hM'sub j hj_Icc hB) hne
      have hcov_hi_le : (covered O_hi).card ≤ d * k := by
        calc (covered O_hi).card ≤ ∑ S ∈ O_hi, S.card := card_covered_le_sum_card O_hi
          _ ≤ ∑ _S ∈ O_hi, d := sum_le_sum fun S hS => hd S (hO₀C (mem_filter.mp hS).1)
          _ = O_hi.card * d := by simp
          _ ≤ k * d := Nat.mul_le_mul_right d (by omega)
          _ = d * k := mul_comm _ _
      let avail := (M' j).filter fun T => Disjoint T (covered O_hi)
      have havail_ge : O_lo.card ≤ avail.card := by
        have hbad := card_filter_not_disjoint_le_of_matching hM'j_match (covered O_hi)
        have hpart : avail.card + ((M' j).filter fun T => ¬Disjoint T (covered O_hi)).card =
            (M' j).card := card_filter_add_card_filter_not (fun T => Disjoint T (covered O_hi))
        omega
      obtain ⟨P, hPsub, hPcard⟩ := exists_subset_card_eq havail_ge
      have hPM' : P ⊆ M' j := hPsub.trans (filter_subset _ _)
      have hPmatch : IsMatching P := fun A hA B hB hne =>
        hM'j_match (hPM' hA) (hPM' hB) hne
      have hPdisj : ∀ T ∈ P, Disjoint T (covered O_hi) := fun T hT => (mem_filter.mp (hPsub hT)).2
      have hPsize : ∀ T ∈ P, T.card = j := fun T hT =>
        (mem_filter.mp ((hmax j hj_Icc).1 (hM'sub j hj_Icc (hPM' hT)))).2
      obtain ⟨hcov_new, huc_new⟩ := card_union_matching_of_disjoint hPmatch hPdisj
      have hsumP : ∑ T ∈ P, T.card = O_lo.card * j := by
        rw [sum_congr rfl fun T hT => hPsize T hT, sum_const, smul_eq_mul, hPcard]
      have hsumLo : ∑ S ∈ O_lo, S.card ≤ O_lo.card * j := by
        calc ∑ S ∈ O_lo, S.card ≤ ∑ _S ∈ O_lo, j := sum_le_sum fun S hS => (mem_filter.mp hS).2
          _ = O_lo.card * j := by simp
      refine ⟨O_hi ∪ P, union_subset hO_hiK (hPM'.trans fun T hT =>
        mem_biUnion.mpr ⟨j, hj_Icc, mem_union_right _ hT⟩), ?_, ?_, ?_⟩
      · calc (O_hi ∪ P).card ≤ O_hi.card + P.card := card_union_le _ _
          _ = O₀.card := by rw [hPcard, hcard_split]
          _ ≤ k := hO₀k
      · rw [hcov_new, hsumP, hO_split, covered_union]
        calc (covered O_hi ∪ covered O_lo).card
            ≤ (covered O_hi).card + (covered O_lo).card := card_union_le _ _
          _ ≤ (covered O_hi).card + ∑ S ∈ O_lo, S.card :=
              Nat.add_le_add_left (card_covered_le_sum_card O_lo) _
          _ ≤ (covered O_hi).card + O_lo.card * j := Nat.add_le_add_left hsumLo _
      · rw [huc_new, hsumP, hO_split]
        exact (card_uniquelyCovered_union_le O_hi O_lo).trans (Nat.add_le_add_left hsumLo _)
  refine ⟨hKC, ?_, ?_⟩
  · apply le_antisymm (maxCoverage_mono hKC)
    obtain ⟨O, hOC, hOk, hOeq⟩ := exists_opt_maxCoverage k C
    obtain ⟨O', hO'K, hO'k, hmc, _⟩ := hreplace O hOC hOk
    exact hOeq ▸ hmc.trans (card_covered_le_maxCoverage hO'K hO'k)
  · apply le_antisymm (maxUniqueCoverage_mono hKC)
    obtain ⟨O, hOC, hOk, hOeq⟩ := exists_opt_maxUniqueCoverage k C
    obtain ⟨O', hO'K, hO'k, _, huc⟩ := hreplace O hOC hOk
    exact hOeq ▸ huc.trans (card_uniquelyCovered_le_maxUniqueCoverage hO'K hO'k)

/-- **Case-1 Source Note Counterexample (`main.tex:382`)**: for every `d ≥ 2`, `k`, and `r ≥ 1`,
there exists a `d`-uniform collection `C` of maximum multiplicity `≤ r` and a maximal matching
`M_d ⊆ C` of size `k + d * k` such that `D_d ∪ M_d` contains `(k + d * k) * (1 + d * (r - 1))`
sets and `d * (k + d * k) * (1 + d * (r - 1)) = Θ(d³ k r)` total elements, refuting the
`Õ(d² k r)` prose space claim in `main.tex:382` as `d → ∞`. -/
theorem matchingKernel_space_counterexample {d k r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    ∃ (α : Type) (_ : DecidableEq α) (C M_d : Finset (Finset α)),
      (∀ S ∈ C, S.card = d) ∧
      (∀ x : α, multiplicity C x ≤ r) ∧
      IsMaximalMatching M_d C ∧
      M_d.card = k + d * k ∧
      let D_d := C.filter fun S => ∃ T ∈ M_d, ¬Disjoint S T
      (D_d ∪ M_d).card = (k + d * k) * (1 + d * (r - 1)) ∧
      ∑ S ∈ D_d ∪ M_d, S.card = d * (k + d * k) * (1 + d * (r - 1)) := by
  let α := Bool × ℕ × ℕ × ℕ × ℕ
  let core (m : ℕ) : Finset α := (range d).image fun p => (false, m, p, 0, 0)
  let petal (m p t : ℕ) : Finset α :=
    insert (false, m, p, 0, 0) ((range (d - 1)).image fun q => (true, m, p, t, q))
  have hcore_card (m : ℕ) : (core m).card = d := by
    rw [card_image_of_injective _ (fun _ _ h => by
      injection h with _ h1; injection h1 with _ h2; exact (Prod.mk.inj h2).1), card_range]
  have hpetal_card (m p t : ℕ) : (petal m p t).card = d := by
    have hnot : (false, m, p, 0, 0) ∉ (range (d - 1)).image fun q => (true, m, p, t, q) := by
      intro h; obtain ⟨_, _, hEq⟩ := mem_image.mp h; cases hEq
    rw [card_insert_of_notMem hnot, card_image_of_injective _ (fun _ _ h => by
      injection h with _ h1; injection h1 with _ h2; injection h2 with _ h3
      exact (Prod.mk.inj h3).2), card_range]
    omega
  let M_d : Finset (Finset α) := (range (k + d * k)).image core
  let idxP : Finset ((ℕ × ℕ) × ℕ) := (range (k + d * k) ×ˢ range d) ×ˢ range (r - 1)
  let petals : Finset (Finset α) := idxP.image fun x => petal x.1.1 x.1.2 x.2
  let C : Finset (Finset α) := M_d ∪ petals
  have hcore_inj : Function.Injective core := by
    intro m₁ m₂ hEq
    have h0 : (false, m₁, 0, 0, 0) ∈ core m₁ := mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
    rw [hEq] at h0
    obtain ⟨_, _, h⟩ := mem_image.mp h0
    injection h with _ h1
    exact (Prod.mk.inj h1).1.symm
  have hpetal_inj : Set.InjOn (fun x : (ℕ × ℕ) × ℕ => petal x.1.1 x.1.2 x.2) idxP := by
    intro ⟨⟨m₁, p₁⟩, t₁⟩ _ ⟨⟨m₂, p₂⟩, t₂⟩ _ hEq
    dsimp only at hEq
    have h0 : (false, m₁, p₁, 0, 0) ∈ petal m₁ p₁ t₁ := mem_insert_self _ _
    rw [hEq] at h0
    rcases mem_insert.mp h0 with h | h
    · injection h with _ h1; injection h1 with hm h2; injection h2 with hp _
      subst hm; subst hp
      have hq0 : (true, m₁, p₁, t₁, 0) ∈ petal m₁ p₁ t₁ :=
        mem_insert_of_mem (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩)
      rw [hEq] at hq0
      rcases mem_insert.mp hq0 with h' | h'
      · cases h'
      · obtain ⟨_, _, h'⟩ := mem_image.mp h'
        injection h' with _ h1; injection h1 with _ h2; injection h2 with _ h3
        have ht : t₂ = t₁ := (Prod.mk.inj h3).1
        subst ht; rfl
    · obtain ⟨_, _, h'⟩ := mem_image.mp h; cases h'
  have hdisj_MP : Disjoint M_d petals := by
    refine disjoint_left.mpr fun S hSM hSP => ?_
    obtain ⟨m, _, rfl⟩ := mem_image.mp hSM
    obtain ⟨⟨⟨m', p'⟩, t'⟩, _, hEq⟩ := mem_image.mp hSP
    have htrue : (true, m', p', t', 0) ∈ petal m' p' t' :=
      mem_insert_of_mem (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩)
    rw [hEq] at htrue
    obtain ⟨_, _, h⟩ := mem_image.mp htrue
    cases h
  have hC_card : ∀ S ∈ C, S.card = d := by
    intro S hS
    rcases mem_union.mp hS with hM | hP
    · obtain ⟨m, _, rfl⟩ := mem_image.mp hM; exact hcore_card m
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hP; exact hpetal_card x.1.1 x.1.2 x.2
  have hmult : ∀ x : α, multiplicity C x ≤ r := by
    intro ⟨b, m, p, t, q⟩
    rw [multiplicity_union_of_disjoint hdisj_MP]
    cases b
    · have hm1 : multiplicity M_d (false, m, p, t, q) ≤ 1 := by
        rw [multiplicity_eq_card_filter]
        have hsub : (M_d.filter fun S => (false, m, p, t, q) ∈ S) ⊆ {core m} := by
          intro S hS
          obtain ⟨hSM, hxS⟩ := mem_filter.mp hS
          obtain ⟨m', _, rfl⟩ := mem_image.mp hSM
          obtain ⟨_, _, h⟩ := mem_image.mp hxS
          injection h with _ h1
          have hm' : m' = m := (Prod.mk.inj h1).1
          rw [hm', mem_singleton]
        exact (card_le_card hsub).trans (by simp)
      have hp1 : multiplicity petals (false, m, p, t, q) ≤ r - 1 := by
        rw [multiplicity_eq_card_filter]
        have hsub : (petals.filter fun S => (false, m, p, t, q) ∈ S) ⊆
            (range (r - 1)).image fun t' => petal m p t' := by
          intro S hS
          obtain ⟨hSP, hxS⟩ := mem_filter.mp hS
          obtain ⟨⟨⟨m', p'⟩, t'⟩, hxidx, rfl⟩ := mem_image.mp hSP
          have ht' : t' ∈ range (r - 1) := (mem_product.mp hxidx).2
          rcases mem_insert.mp hxS with h | h
          · injection h with _ h1; injection h1 with hm' h2; injection h2 with hp' _
            rw [← hm', ← hp']
            exact mem_image_of_mem _ ht'
          · obtain ⟨_, _, h'⟩ := mem_image.mp h; cases h'
        exact (card_le_card hsub).trans (card_image_le.trans (by simp))
      omega
    · have hm0 : multiplicity M_d (true, m, p, t, q) = 0 := by
        rw [multiplicity_eq_zero_of_notMem_covered]
        intro hx
        obtain ⟨S, hSM, hxS⟩ := mem_covered.mp hx
        obtain ⟨m', _, rfl⟩ := mem_image.mp hSM
        obtain ⟨_, _, h⟩ := mem_image.mp hxS
        cases h
      have hp1 : multiplicity petals (true, m, p, t, q) ≤ 1 := by
        rw [multiplicity_eq_card_filter]
        have hsub : (petals.filter fun S => (true, m, p, t, q) ∈ S) ⊆ {petal m p t} := by
          intro S hS
          obtain ⟨hSP, hxS⟩ := mem_filter.mp hS
          obtain ⟨⟨⟨m', p'⟩, t'⟩, _, rfl⟩ := mem_image.mp hSP
          rcases mem_insert.mp hxS with h | h
          · cases h
          · obtain ⟨_, _, h'⟩ := mem_image.mp h
            injection h' with _ h1; injection h1 with hm' h2
            injection h2 with hp' h3; injection h3 with ht' _
            rw [hm', hp', ht', mem_singleton]
        exact (card_le_card hsub).trans (by simp)
      omega
  have hM_match : IsMatching M_d := by
    intro S₁ hS₁ S₂ hS₂ hne
    obtain ⟨m₁, _, rfl⟩ := mem_image.mp hS₁
    obtain ⟨m₂, _, rfl⟩ := mem_image.mp hS₂
    have hmne : m₁ ≠ m₂ := fun h => hne (by rw [h])
    refine disjoint_left.mpr fun x hx₁ hx₂ => ?_
    obtain ⟨_, _, rfl⟩ := mem_image.mp hx₁
    obtain ⟨_, _, h⟩ := mem_image.mp hx₂
    injection h with _ h1
    exact hmne (Prod.mk.inj h1).1.symm
  have hall_hit : ∀ S ∈ C, ∃ T ∈ M_d, ¬Disjoint S T := by
    intro S hS
    rcases mem_union.mp hS with hM | hP
    · refine ⟨S, hM, Finset.not_disjoint_iff.mpr ?_⟩
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [hC_card S hS]; omega)
      exact ⟨x, hx, hx⟩
    · obtain ⟨⟨⟨m, p⟩, t⟩, hidx, rfl⟩ := mem_image.mp hP
      have hm : m ∈ range (k + d * k) := (mem_product.mp (mem_product.mp hidx).1).1
      have hp : p ∈ range d := (mem_product.mp (mem_product.mp hidx).1).2
      refine ⟨core m, mem_image_of_mem core hm, Finset.not_disjoint_iff.mpr ?_⟩
      exact ⟨(false, m, p, 0, 0), mem_insert_self _ _, mem_image_of_mem _ hp⟩
  have hmax : IsMaximalMatching M_d C :=
    ⟨subset_union_left, hM_match, fun S hSC _ => hall_hit S hSC⟩
  have hMcard : M_d.card = k + d * k := by
    rw [card_image_of_injective _ hcore_inj, card_range]
  have hPcard : petals.card = (k + d * k) * d * (r - 1) := by
    rw [card_image_of_injOn hpetal_inj, card_product, card_product, card_range, card_range,
      card_range]
  have hDC : (C.filter fun S => ∃ T ∈ M_d, ¬Disjoint S T) ∪ M_d = C := by
    ext S
    simp only [mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left (mem_union_left _), fun hSC => Or.inl ⟨hSC, hall_hit S hSC⟩⟩
  have hCard_tot : C.card = (k + d * k) * (1 + d * (r - 1)) := by
    rw [card_union_of_disjoint hdisj_MP, hMcard, hPcard]; ring
  have hSum_tot : ∑ S ∈ C, S.card = d * (k + d * k) * (1 + d * (r - 1)) := by
    rw [sum_congr rfl hC_card, sum_const, smul_eq_mul, hCard_tot]; ring
  exact ⟨α, inferInstance, C, M_d, hC_card, hmult, hmax, hMcard, by rw [hDC]; exact hCard_tot,
    by rw [hDC]; exact hSum_tot⟩

end MatchingLemmas

/-! ### Section 4.1 Streaming Algorithms (`main.tex:384-386`) -/

section MatchingStreaming

/-- Single-guess state for the Section 4.1 top-`L` subsampling algorithm: either `none` (aborted
because a subsampled set exceeded `cap`) or `some (cnt, top)` maintaining the `L` largest
subsampled sets of size `≤ cap`. -/
abbrev TopKGuessState (n : ℕ) : Type :=
  Option (TopKState (Finset (Fin n)))

/-- Update one guess level of the Section 4.1 algorithm with subsampled set `S'`. -/
noncomputable def topKGuessUpdate {n : ℕ} (cap L : ℕ) (st : TopKGuessState n)
    (S' : Finset (Fin n)) : TopKGuessState n :=
  match st with
  | none => none
  | some t => if S'.card ≤ cap then some (topKStep L t S'.card S') else none

/-- Lookup helper for stored `(idx, size, set)` triples. -/
noncomputable def lookupStoredSet {n : ℕ} (kept : Finset (ℕ × ℕ × Finset (Fin n))) (i : ℕ) :
    Finset (Fin n) :=
  if h : ∃ p ∈ kept, p.1 = i then (Classical.choose h).2.2 else ∅

/-- Given stored triples `kept`, choose a `≤ k`-subset of `kept.image Prod.fst` maximizing
`score`. -/
noncomputable def bestStoredIdxSubset {n : ℕ} (k : ℕ)
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (kept : Finset (ℕ × ℕ × Finset (Fin n))) : Finset ℕ :=
  let F := (kept.image Prod.fst).powerset.filter fun (J : Finset ℕ) => J.card ≤ k
  let hne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
  Classical.choose (exists_mem_eq_sup F hne fun I => (score (lookupStoredSet kept) I).card)

private theorem bestStoredIdxSubset_spec {n : ℕ} (k : ℕ)
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (kept : Finset (ℕ × ℕ × Finset (Fin n))) :
    bestStoredIdxSubset k score kept ⊆ kept.image Prod.fst ∧
    (bestStoredIdxSubset k score kept).card ≤ k ∧
    (score (lookupStoredSet kept) (bestStoredIdxSubset k score kept)).card =
      ((kept.image Prod.fst).powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
        fun I => (score (lookupStoredSet kept) I).card := by
  have hspec := Classical.choose_spec (exists_mem_eq_sup
    ((kept.image Prod.fst).powerset.filter fun (J : Finset ℕ) => J.card ≤ k)
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩⟩
    fun I => (score (lookupStoredSet kept) I).card)
  exact ⟨mem_powerset.mp (mem_filter.mp hspec.1).1, (mem_filter.mp hspec.1).2, hspec.2.symm⟩

/-- Deterministic one-pass algorithm for a fixed hash seed `θ`, running `topKGuessUpdate` across
all `L + 1` doubling guesses and returning `bestStoredIdxSubset` from the smallest non-aborted
guess. -/
noncomputable def topKSubsamplingDet {n : ℕ} (P : MultiGuessParams n) (k L : ℕ)
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (θ : Fin (2 * P.ell) → ZMod P.q) :
    Algorithm (Fin (P.levels + 1) → TopKGuessState n) (Finset (Fin n)) (Finset ℕ) where
  init := fun _ => some (0, ∅)
  update st S := fun j =>
    have : NeZero P.q := ⟨P.hq_prime.ne_zero⟩
    topKGuessUpdate P.cap L (st j) (S ∩ subsampledUniverse P.hash (P.acceptSet j) θ)
  output st :=
    if h : ∃ j : Fin (P.levels + 1), (st j).isSome then
      let jmin := Finset.min' (Finset.univ.filter fun j => (st j).isSome)
        (let ⟨j, hj⟩ := h; ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩)
      match st jmin with
      | some (_, kept) => bestStoredIdxSubset k score kept
      | none => ∅
    else ∅

/-- Randomized one-pass algorithm for Section 4.1 (`main.tex:384-386`). -/
noncomputable def topKSubsamplingAlg {n : ℕ} (P : MultiGuessParams n) (k L : ℕ)
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n)) :
    Randomized (Fin (P.levels + 1) → TopKGuessState n) (Finset (Fin n)) (Finset ℕ) :=
  have : NeZero P.q := ⟨P.hq_prime.ne_zero⟩
  (PMF.uniformOfFintype (Fin (2 * P.ell) → ZMod P.q)).map (topKSubsamplingDet P k L score)

private theorem state_topKSubsamplingDet {n : ℕ} (P : MultiGuessParams n) (k L : ℕ)
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (θ : Fin (2 * P.ell) → ZMod P.q) (s : List (Finset (Fin n))) (j : Fin (P.levels + 1)) :
    (topKSubsamplingDet P k L score θ).state s j =
      if ∀ S ∈ s, (S ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap then
        some (topKMaintain L (s.map fun S =>
          ((S ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card,
           S ∩ subsampledUniverse P.hash (P.acceptSet j) θ)))
      else none := by
  induction s using List.reverseRecOn with
  | nil => simp [Algorithm.state, Algorithm.stateFrom, topKSubsamplingDet, topKMaintain_nil]
  | append_singleton s S ih =>
    rw [Algorithm.state_append]
    simp only [Algorithm.stateFrom_cons, Algorithm.stateFrom_nil]
    change topKGuessUpdate P.cap L ((topKSubsamplingDet P k L score θ).state s j)
      (S ∩ subsampledUniverse P.hash (P.acceptSet j) θ) = _
    rw [ih]
    by_cases hall : ∀ T ∈ s, (T ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap
    · rw [ite_eq_left hall]
      simp only [topKGuessUpdate]
      by_cases hS : (S ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap
      · have hall' : ∀ T ∈ s ++ [S],
            (T ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap := by
          intro T hT
          rcases List.mem_append.mp hT with hTs | hTS
          · exact hall T hTs
          · rw [List.mem_singleton.mp hTS]; exact hS
        rw [ite_eq_left hS, ite_eq_left hall']
        simp [List.map_append, topKMaintain_append_singleton]
      · have hall' : ¬∀ T ∈ s ++ [S],
            (T ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap :=
          fun h => hS (h S (List.mem_append_right s (List.mem_singleton_self S)))
        rw [ite_eq_right hS, ite_eq_right hall']
    · have hall' : ¬∀ T ∈ s ++ [S],
          (T ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card ≤ P.cap :=
        fun h => hall fun T hT => h T (List.mem_append_left [S] hT)
      rw [ite_eq_right hall, ite_eq_right hall', topKGuessUpdate]

private theorem spaceLE_topKSubsamplingDet {n : ℕ} (P : MultiGuessParams n)
    (k L : ℕ) (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (θ : Fin (2 * P.ell) → ZMod P.q) {m b : ℕ}
    (hb : (1 + (m + 1) * (m * (n + 1) ^ P.cap + 1) ^ L) ^ (P.levels + 1) ≤ 2 ^ b) :
    (topKSubsamplingDet P k L score θ).SpaceLE m b := by
  classical
  let small : Finset (Finset (Fin n)) := Finset.univ.filter fun E => E.card ≤ P.cap
  have hsmall : small.card ≤ (n + 1) ^ P.cap := by
    rw [card_filter_card_le_eq_sum_choose, Fintype.card_fin]
    exact Cslib.sum_range_choose_le_add_one_pow n P.cap
  let itemPool : Finset (ℕ × ℕ × Finset (Fin n)) :=
    (range m ×ˢ small).image fun p => (p.1, p.2.card, p.2)
  have hpool : itemPool.card ≤ m * (n + 1) ^ P.cap := by
    calc itemPool.card ≤ (range m ×ˢ small).card := card_image_le
      _ = m * small.card := by rw [card_product, card_range]
      _ ≤ m * (n + 1) ^ P.cap := Nat.mul_le_mul_left m hsmall
  let validKept : Finset (Finset (ℕ × ℕ × Finset (Fin n))) :=
    itemPool.powerset.filter fun K => K.card ≤ L
  have hkept : validKept.card ≤ (m * (n + 1) ^ P.cap + 1) ^ L := by
    calc validKept.card = ∑ j ∈ range (L + 1), itemPool.card.choose j :=
          card_filter_powerset_card_le_eq_sum_choose itemPool L
      _ ≤ (itemPool.card + 1) ^ L := Cslib.sum_range_choose_le_add_one_pow itemPool.card L
      _ ≤ (m * (n + 1) ^ P.cap + 1) ^ L :=
          Nat.pow_le_pow_left (Nat.add_le_add_right hpool 1) L
  let oneGuess : Finset (TopKGuessState n) :=
    insert none ((range (m + 1) ×ˢ validKept).image some)
  let T : Finset (Fin (P.levels + 1) → TopKGuessState n) :=
    Fintype.piFinset fun _ : Fin (P.levels + 1) => oneGuess
  refine Algorithm.spaceLE_of_subset_finset (T := T) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    refine Fintype.mem_piFinset.mpr fun j => ?_
    rw [state_topKSubsamplingDet]
    split_ifs with hall
    · refine mem_insert_of_mem (mem_image.mpr ⟨_, mem_product.mpr ⟨?_, ?_⟩, rfl⟩)
      · set items := s.map fun S =>
          ((S ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card,
           S ∩ subsampledUniverse P.hash (P.acceptSet j) θ)
        rw [(topKMaintain_spec L items).1]
        exact mem_range.mpr (by simp [items]; omega)
      · set items := s.map fun S =>
          ((S ∩ subsampledUniverse P.hash (P.acceptSet j) θ).card,
           S ∩ subsampledUniverse P.hash (P.acceptSet j) θ)
        have hspec := topKMaintain_spec L items
        refine mem_filter.mpr ⟨mem_powerset.mpr fun p hp => ?_,
          hspec.2.2.2.1.trans_le (min_le_left _ _)⟩
        obtain ⟨hlt, heq⟩ := hspec.2.1 p hp
        have hlt_s : p.1 < s.length := by simpa [items] using hlt
        have hp2 : p.2.2 = s[p.1]'hlt_s ∩ subsampledUniverse P.hash (P.acceptSet j) θ ∧
            p.2.1 = p.2.2.card := by
          have h2 := congrArg Prod.snd heq
          have h1 := congrArg Prod.fst heq
          simp only [items, List.getElem_map] at h2 h1
          exact ⟨h2, by rw [h1, h2]⟩
        refine mem_image.mpr ⟨(p.1, p.2.2), mem_product.mpr ⟨mem_range.mpr (by omega),
          mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, ?_⟩
        · rw [hp2.1]; exact hall _ (List.getElem_mem hlt_s)
        · exact Prod.ext rfl (Prod.ext hp2.2.symm rfl)
    · exact mem_insert_self _ _
  · have hone : oneGuess.card ≤ 1 + (m + 1) * (m * (n + 1) ^ P.cap + 1) ^ L := by
      calc oneGuess.card ≤ ((range (m + 1) ×ˢ validKept).image some).card + 1 :=
            card_insert_le _ _
        _ ≤ (range (m + 1) ×ˢ validKept).card + 1 := Nat.add_le_add_right card_image_le 1
        _ = (m + 1) * validKept.card + 1 := by rw [card_product, card_range]
        _ ≤ (m + 1) * (m * (n + 1) ^ P.cap + 1) ^ L + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left _ hkept) 1
        _ = 1 + (m + 1) * (m * (n + 1) ^ P.cap + 1) ^ L := by omega
    calc T.card = oneGuess.card ^ (P.levels + 1) := by
          rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      _ ≤ (1 + (m + 1) * (m * (n + 1) ^ P.cap + 1) ^ L) ^ (P.levels + 1) :=
          Nat.pow_le_pow_left hone _
      _ ≤ 2 ^ b := hb

private theorem topKSubsamplingDet_valid_output {n : ℕ} (P : MultiGuessParams n)
    (k L : ℕ) (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (θ : Fin (2 * P.ell) → ZMod P.q) (s : List (Finset (Fin n))) :
    (∀ i ∈ (topKSubsamplingDet P k L score θ).run s, i < s.length) ∧
      ((topKSubsamplingDet P k L score θ).run s).card ≤ k := by
  set st := (topKSubsamplingDet P k L score θ).state s with hst_def
  change (∀ i ∈ (topKSubsamplingDet P k L score θ).output st, i < s.length) ∧
    ((topKSubsamplingDet P k L score θ).output st).card ≤ k
  unfold topKSubsamplingDet
  dsimp only
  split_ifs with hex
  · set jmin := Finset.min' (Finset.univ.filter fun j => (st j).isSome) _
    cases hstj : st jmin with
    | none => simp
    | some pr =>
      rcases pr with ⟨cnt, kept⟩
      obtain ⟨hsub, hcard, _⟩ := bestStoredIdxSubset_spec k score kept
      refine ⟨fun i hi => ?_, hcard⟩
      obtain ⟨p, hpkept, rfl⟩ := mem_image.mp (hsub hi)
      rw [hst_def, state_topKSubsamplingDet] at hstj
      split_ifs at hstj with hall
      · injection hstj with hpr
        set items := s.map fun T =>
          ((T ∩ subsampledUniverse P.hash (P.acceptSet jmin) θ).card,
           T ∩ subsampledUniverse P.hash (P.acceptSet jmin) θ)
        have hkept_eq : kept = (topKMaintain L items).2 := (congrArg Prod.snd hpr).symm
        obtain ⟨hlt, _⟩ := (topKMaintain_spec L items).2.1 p (hkept_eq ▸ hpkept)
        simpa [items] using hlt
  · simp

/-- Generic subsampling + top-`L` streaming framework: combines a `α`-preserving top-`L` kernel
(`0 < α ≤ 1`) with `MultiGuessParams` subsampling to obtain a `c`-approximation in one pass. -/
theorem topKSubsampling_core (n m k r L : ℕ) {c α ε' δ : ℝ}
    (hc_pos : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1) (hε'_pos : 0 < ε') (hε'_le1 : ε' ≤ 1)
    (hratio : 1 ≤ c * (α - 2 * ε'))
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hδ : ((Nat.clog 2 n : ℝ) + 1) * ((m + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ)) ≤ δ)
    {b : ℕ}
    (hb : (1 + (m + 1) * (m * (n + 1) ^
      ⌈8 * (6 * (ℓ : ℝ) / ε' ^ 2)⌉₊ + 1) ^ L) ^
        (Nat.clog 2 n + 1) ≤ 2 ^ b)
    (score : (ℕ → Finset (Fin n)) → Finset ℕ → Finset (Fin n))
    (hcomm : ∀ (S : ℕ → Finset (Fin n)) (I : Finset ℕ) (U' : Finset (Fin n)),
      score (fun i => S i ∩ U') I = score S I ∩ U')
    (hempty : ∀ S, score S ∅ = ∅)
    (hsing : ∀ S i, score S {i} = S i)
    (hcongr : ∀ {S₁ S₂ : ℕ → Finset (Fin n)} {I : Finset ℕ},
      (∀ i ∈ I, S₁ i = S₂ i) → score S₁ I = score S₂ I)
    (hkernel : ∀ (S : ℕ → Finset (Fin n)) (Ω K : Finset ℕ),
      K ⊆ Ω → (∀ x, indexedMultiplicity S Ω x ≤ r) →
      (∀ i ∈ K, ∀ j ∈ Ω \ K, (S j).card ≤ (S i).card) → K.card = min L Ω.card →
      α * (((Ω.powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
          fun I => (score S I).card : ℕ) : ℝ) ≤
        ((K.powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
          fun I => (score S I).card : ℕ))
    (R : List (Finset (Fin n)) → Finset ℕ → Prop)
    (hR : ∀ s I, StreamMultLE r s → (∀ i ∈ I, i < s.length) → I.card ≤ k →
      ((((Finset.range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
          fun J => (score (fun i => s.getD i ∅) J).card : ℕ) : ℝ) ≤
        c * (score (fun i => s.getD i ∅) I).card → R s I) :
    ∃ (σ : Type) (μ : Randomized σ (Finset (Fin n)) (Finset ℕ)),
      μ.SpaceLE m b ∧ μ.Solves δ (fun s I => StreamMultLE r s → R s I) m := by
  classical
  obtain ⟨q, hq_prime, hq_gt, _⟩ := exists_prime_gt_max n (2 ^ Nat.clog 2 n)
  let P : MultiGuessParams n :=
    { ell := ℓ, hell := hℓ, eps := ε', heps := hε'_pos, heps1 := hε'_le1,
      q := q, hq_prime := hq_prime, hq_gt := hq_gt }
  have : NeZero P.q := ⟨hq_prime.ne_zero⟩
  refine ⟨Fin (P.levels + 1) → TopKGuessState n, topKSubsamplingAlg P k L score, ?_, ?_⟩
  · intro A hA
    rw [topKSubsamplingAlg, PMF.support_map] at hA
    obtain ⟨θ, -, rfl⟩ := hA
    refine spaceLE_topKSubsamplingDet P k L score θ ?_
    rw [P.cap_eq]
    exact hb
  · intro s hs
    rw [topKSubsamplingAlg, Randomized.errorProb_map_uniformOfFintype]
    have hmono : ((P.levels : ℝ) + 1) * ((s.length + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ P.ell)) ≤
        δ := by
      have hsl : (s.length + 1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hs 1
      have hlev : P.levels = Nat.clog 2 n := rfl
      rw [hlev]
      calc ((Nat.clog 2 n : ℝ) + 1) * ((s.length + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ))
          ≤ ((Nat.clog 2 n : ℝ) + 1) * ((m + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ)) := by gcongr
        _ ≤ δ := hδ
    refine (NNRat.cast_le.mpr (dens_le_dens ?_)).trans
      ((P.multiGuess_uniform_score score hcomm s k).trans hmono)
    intro θ hθ
    simp only [mem_filter, mem_univ, true_and] at hθ ⊢
    by_contra hgood
    push Not at hgood
    apply hθ
    intro hmult_s
    set S : ℕ → Finset (Fin n) := fun i => s.getD i ∅
    set Ω : Finset ℕ := Finset.range s.length
    let F : Finset (Finset ℕ) := Ω.powerset.filter fun J => J.card ≤ k
    set opt := F.sup fun I => (score S I).card
    by_cases hopt0 : opt = 0
    · obtain ⟨h1, h2⟩ := topKSubsamplingDet_valid_output P k L score θ s
      refine hR s _ hmult_s h1 h2 ?_
      rw [show (((Finset.range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
        fun J => (score (fun i => s.getD i ∅) J).card) = opt from rfl, hopt0, Nat.cast_zero]
      positivity
    · have hopt_pos : 0 < opt := Nat.pos_of_ne_zero hopt0
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        have hzero : opt = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun I hI => by
          have hIe : I = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk' ▸ (mem_filter.mp hI).2))
          simp [hIe, hempty])
        exact hopt0 hzero
      have hopt_le_n : opt ≤ n := Finset.sup_le fun I _ => (card_le_univ _).trans (by simp)
      obtain ⟨jstar, hjstar_le, _, hjstar_rate⟩ := P.exists_good_guess hopt_pos hopt_le_n
      have hcons_jstar := subsampling_consequences_of_uniform
        (fun I => (score S I).card)
        (fun I => (score (fun i => S i ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ) I).card)
        Ω k (P.rate_pos jstar) P.heps.le
        (fun I hI => (hgood jstar hjstar_le I (mem_filter.mp hI)).le)
      have hopt'_cap :
          (F.sup fun I =>
            (score (fun i => S i ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ) I).card) ≤
          P.cap := P.opt'_le_cap_of_good_guess hjstar_rate hcons_jstar.2.1
      have hjstar_ok : ∀ T ∈ s,
          (T ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ).card ≤ P.cap := by
        intro T hTs
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hTs
        have hTi : S i = s[i] := getD_eq_getElem_of_lt _ _ hi
        have h1 : (s[i] ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ).card =
            (score (fun l => S l ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ) {i}).card := by
          rw [hsing, hTi]
        rw [h1]
        have hsingF : ({i} : Finset ℕ) ∈ F :=
          mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (mem_range.mpr hi)),
            by simpa using Nat.succ_le_of_lt hk_pos⟩
        exact (le_sup (f := fun J =>
          (score (fun l => S l ∩ subsampledUniverse P.hash (P.acceptSet jstar) θ) J).card)
          hsingF).trans hopt'_cap
      have hjstar_some : ((topKSubsamplingDet P k L score θ).state s jstar).isSome = true := by
        rw [state_topKSubsamplingDet, ite_eq_left hjstar_ok]; rfl
      have hex : ∃ j : Fin (P.levels + 1),
          ((topKSubsamplingDet P k L score θ).state s j).isSome = true := ⟨jstar, hjstar_some⟩
      let Sgood : Finset (Fin (P.levels + 1)) :=
        Finset.univ.filter fun j => ((topKSubsamplingDet P k L score θ).state s j).isSome = true
      have hSgood_ne : Sgood.Nonempty := ⟨jstar, mem_filter.mpr ⟨mem_univ jstar, hjstar_some⟩⟩
      let jmin : Fin (P.levels + 1) := Finset.min' Sgood hSgood_ne
      have hjmin_le_jstar : jmin ≤ jstar :=
        Finset.min'_le Sgood jstar (mem_filter.mpr ⟨mem_univ jstar, hjstar_some⟩)
      have hjmin_some : ((topKSubsamplingDet P k L score θ).state s jmin).isSome = true :=
        (mem_filter.mp (Finset.min'_mem Sgood hSgood_ne)).2
      have hjmin_ok : ∀ T ∈ s,
          (T ∩ subsampledUniverse P.hash (P.acceptSet jmin) θ).card ≤ P.cap := by
        rw [state_topKSubsamplingDet] at hjmin_some
        by_contra hnot
        simp [hnot] at hjmin_some
      have hjmin_le_opt : 2 ^ jmin.val ≤ opt :=
        (Nat.pow_le_pow_right (by decide : 0 < 2) hjmin_le_jstar).trans hjstar_le
      set U' := subsampledUniverse P.hash (P.acceptSet jmin) θ
      set items := s.map fun T => ((T ∩ U').card, T ∩ U')
      set kept := (topKMaintain L items).2
      have hrun : (topKSubsamplingDet P k L score θ).run s = bestStoredIdxSubset k score kept := by
        set st := (topKSubsamplingDet P k L score θ).state s with hst_def
        change (topKSubsamplingDet P k L score θ).output st = _
        unfold topKSubsamplingDet
        dsimp only
        rw [dite_eq_left hex]
        have hst : st jmin = some (topKMaintain L items) := by
          rw [hst_def, state_topKSubsamplingDet, ite_eq_left hjmin_ok]
        change (match st jmin with
          | some (_, kpt) => bestStoredIdxSubset k score kpt
          | none => ∅) = _
        rw [hst]
      have hspec := topKMaintain_spec L items
      set Kidx := kept.image Prod.fst
      have hKsubΩ : Kidx ⊆ Ω := by
        intro i hi
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
        obtain ⟨hlt, _⟩ := hspec.2.1 p hp
        exact mem_range.mpr (by simpa [items] using hlt)
      have hKcard : Kidx.card = min L Ω.card := by
        rw [hspec.2.2.1, hspec.2.2.2.1, card_range]; simp [items]
      have hlookup_eq : ∀ i ∈ Kidx, lookupStoredSet kept i = S i ∩ U' := by
        intro i hi
        obtain ⟨p₀, hp₀, hp₀1⟩ := mem_image.mp hi
        have hexp : ∃ p ∈ kept, p.1 = i := ⟨p₀, hp₀, hp₀1⟩
        unfold lookupStoredSet
        rw [dite_eq_left hexp]
        have hch := Classical.choose_spec hexp
        obtain ⟨hlt, heq⟩ := hspec.2.1 (Classical.choose hexp) hch.1
        have hlt_s : (Classical.choose hexp).1 < s.length := by simpa [items] using hlt
        have h2 := congrArg Prod.snd heq
        simp only [items, List.getElem_map] at h2
        rw [h2, ← getD_eq_getElem_of_lt s ∅ hlt_s, hch.2]
      have hKlarge : ∀ i ∈ Kidx, ∀ j ∈ Ω \ Kidx, (S j ∩ U').card ≤ (S i ∩ U').card := by
        intro i hi j hj
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
        obtain ⟨hjΩ, hjnot⟩ := mem_sdiff.mp hj
        have hjlt : j < s.length := mem_range.mp hjΩ
        have hjlt_it : j < items.length := by simpa [items] using hjlt
        have hle := hspec.2.2.2.2 p hp j hjlt_it hjnot
        obtain ⟨hplt, hpeq⟩ := hspec.2.1 p hp
        have hplt_s : p.1 < s.length := by simpa [items] using hplt
        have hp1 := congrArg Prod.fst hpeq
        simp only [items, List.getElem_map] at hle hp1
        rw [hp1] at hle
        simpa only [S, getD_eq_getElem_of_lt _ _ hjlt, getD_eq_getElem_of_lt _ _ hplt_s] using hle
      have hmult_sub : ∀ x, indexedMultiplicity (fun i => S i ∩ U') Ω x ≤ r := fun x =>
        (indexedMultiplicity_inter_le S Ω U' x).trans (indexedMultiplicity_stream_le hmult_s x)
      have hkern_bound := hkernel (fun i => S i ∩ U') Ω Kidx hKsubΩ hmult_sub hKlarge hKcard
      set Iout := bestStoredIdxSubset k score kept
      obtain ⟨hIout_subK, hIout_card, hIout_sup⟩ := bestStoredIdxSubset_spec k score kept
      have hIout_eq_Kopt :
          (score (fun i => S i ∩ U') Iout).card =
            (Kidx.powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
              fun I => (score (fun i => S i ∩ U') I).card := by
        have h1 : (score (fun i => S i ∩ U') Iout).card =
            (score (lookupStoredSet kept) Iout).card := by
          congr 1; exact hcongr fun i hi => (hlookup_eq i (hIout_subK hi)).symm
        rw [h1, hIout_sup]
        refine Finset.sup_congr rfl fun I hI => ?_
        congr 1; exact hcongr fun i hi => hlookup_eq i (mem_powerset.mp (mem_filter.mp hI).1 hi)
      have hcons_jmin := subsampling_consequences_of_uniform
        (fun I => (score S I).card)
        (fun I => (score (fun i => S i ∩ U') I).card)
        Ω k (P.rate_pos jmin) P.heps.le
        (fun I hI => (hgood jmin hjmin_le_opt I (mem_filter.mp hI)).le)
      have ht_ge1 : (1 : ℝ) ≤ 1 / α := by
        rw [one_le_div hα0]; exact hα1
      have hIout_val :
          P.rate jmin * opt * (1 - P.eps) / (1 / α) ≤
            (score (fun i => S i ∩ U') Iout).card := by
        rw [div_div_eq_mul_div, div_one, mul_comm _ α, hIout_eq_Kopt]
        exact (mul_le_mul_of_nonneg_left hcons_jmin.1 hα0.le).trans hkern_bound
      have hIout_inF : Iout ∈ F :=
        mem_filter.mpr ⟨mem_powerset.mpr (hIout_subK.trans hKsubΩ), hIout_card⟩
      have horig : (opt : ℝ) * (α - 2 * P.eps) ≤ (score S Iout).card := by
        have h := hcons_jmin.2.2 ht_ge1 Iout hIout_inF hIout_val
        rwa [one_div_one_div] at h
      rw [hrun]
      refine hR s Iout hmult_s (fun i hi => mem_range.mp (hKsubΩ (hIout_subK hi))) hIout_card ?_
      have hmul : (opt : ℝ) * 1 ≤ (opt : ℝ) * (c * (α - 2 * P.eps)) :=
        mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
      nlinarith

/-- **Section 4.1 Main Theorem (`main.tex:384-386`) for `Max Unique Coverage`**:
one-pass randomized streaming algorithm achieving a `(1 + ε)`-approximation to `Max Unique
Coverage` on `StreamMultLE r` streams in `Õ(ε⁻³ k³ r) ≤ Õ(ε⁻⁴ k³ r)` bits. -/
theorem theorem_matching_approx_uc (n m k r : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hδ : ((Nat.clog 2 n : ℝ) + 1) * ((m + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ)) ≤ δ)
    {b : ℕ}
    (hb :
      let ε₁ : ℝ := ε / (2 * (1 + ε))
      let ε' : ℝ := min (1 / 4 : ℝ) ((1 - ε₁ - 1 / (1 + ε)) / 2)
      let L : ℕ := max k ⌈4 * (k : ℝ) ^ 2 * r / ε₁⌉₊
      (1 + (m + 1) * (m * (n + 1) ^ ⌈8 * (6 * (ℓ : ℝ) / ε' ^ 2)⌉₊ + 1) ^ L) ^
        (Nat.clog 2 n + 1) ≤ 2 ^ b) :
    ∃ (σ : Type) (μ : Randomized σ (Finset (Fin n)) (Finset ℕ)),
      μ.SpaceLE m b ∧
      μ.Solves δ (MaxUniqueCoverageIdxApproxRel k (1 + ε) (StreamMultLE r)) m := by
  classical
  set ε₁ : ℝ := ε / (2 * (1 + ε))
  have h1e_pos : 0 < 1 + ε := by linarith
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_lt1 : ε₁ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hgap : 1 - ε₁ - 1 / (1 + ε) = ε / (2 * (1 + ε)) := by
    simp only [ε₁]; field_simp; ring
  have hε'_pos : 0 < min (1 / 4 : ℝ) ((1 - ε₁ - 1 / (1 + ε)) / 2) := by
    rw [hgap]; exact lt_min (by norm_num) (by positivity)
  have hε'_le1 : min (1 / 4 : ℝ) ((1 - ε₁ - 1 / (1 + ε)) / 2) ≤ 1 :=
    (min_le_left _ _).trans (by norm_num)
  have hratio : 1 ≤ (1 + ε) * (1 - ε₁ - 2 * min (1 / 4 : ℝ) ((1 - ε₁ - 1 / (1 + ε)) / 2)) := by
    have hle : min (1 / 4 : ℝ) ((1 - ε₁ - 1 / (1 + ε)) / 2) ≤ (1 - ε₁ - 1 / (1 + ε)) / 2 :=
      min_le_right _ _
    have h1 : 1 / (1 + ε) ≤ 1 - ε₁ - 2 * min (1 / 4 : ℝ) ((1 - ε₁ - 1 / (1 + ε)) / 2) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h1e_pos.le
    rwa [mul_one_div_cancel h1e_pos.ne'] at h2
  set L : ℕ := max k ⌈4 * (k : ℝ) ^ 2 * r / ε₁⌉₊
  obtain ⟨σ, μ, hsp, hsol⟩ := topKSubsampling_core n m k r L (c := 1 + ε) (α := 1 - ε₁)
    h1e_pos (by linarith) (by linarith) hε'_pos hε'_le1 hratio
    hℓ hδ hb indexedUniquelyCovered indexedUniquelyCovered_inter indexedUniquelyCovered_empty
    indexedUniquelyCovered_singleton
    (fun {S₁ S₂ I} hEq => by
      ext x
      simp only [mem_indexedUniquelyCovered, indexedMultiplicity_eq_card_filter]
      have hfil : (I.filter fun i => x ∈ S₁ i) = I.filter fun i => x ∈ S₂ i :=
        filter_congr fun i hi => by rw [hEq i hi]
      rw [hfil])
    (fun S Ω K hKsub hmult hlarge hKcard => by
      rw [← indexedMaxUniqueCoverage_eq_sup, ← indexedMaxUniqueCoverage_eq_sup]
      refine topK_uc_kernel S hε₁_pos hKsub hmult hlarge ?_
      rcases le_total Ω.card L with hle | hle
      · left; exact eq_of_subset_of_card_le hKsub (by rw [hKcard, min_eq_right hle])
      · right
        rw [hKcard, min_eq_left hle]
        have hceil : ⌈4 * (k : ℝ) ^ 2 * r / ε₁⌉₊ ≤ L := le_max_right k _
        exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hceil), le_max_left k _⟩)
    (fun s I =>
      (∀ i ∈ I, i < s.length) ∧ I.card ≤ k ∧
        (maxUniqueCoverage k s.toFinset : ℝ) ≤
          (1 + ε) * (uniquelyCovered (streamSubcollection s I)).card)
    (fun s I _ hlt hcard hval => by
      have hopt_eq : maxUniqueCoverage k s.toFinset =
          ((Finset.range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
            fun J => (indexedUniquelyCovered (fun i => s.getD i ∅) J).card := by
        rw [← image_range_getD_eq_toFinset s,
          ← indexedMaxUniqueCoverage_eq_maxUniqueCoverage_image, indexedMaxUniqueCoverage_eq_sup]
      have hdedup : ((indexedUniquelyCovered (fun i => s.getD i ∅) I).card : ℝ) ≤
          (uniquelyCovered (streamSubcollection s I)).card := by
        exact_mod_cast
          card_le_card (indexedUniquelyCovered_subset_uniquelyCovered_streamSubcollection s I)
      refine ⟨hlt, hcard, ?_⟩
      rw [hopt_eq]
      nlinarith)
  exact ⟨σ, μ, hsp, hsol⟩

/-- **Section 4.1 Main Theorem (`main.tex:384-386`) for `Max Coverage`**:
one-pass randomized streaming algorithm achieving a `(1 + ε)`-approximation to `Max Coverage` on
`StreamMultLE r` streams in `Õ(ε⁻³ k² r) ≤ Õ(ε⁻⁴ k³ r)` bits. -/
theorem theorem_matching_approx_mc (n m k r : ℕ) {ε δ : ℝ} (hε : 0 < ε)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hδ : ((Nat.clog 2 n : ℝ) + 1) * ((m + 1 : ℝ) ^ k * (2 * ((1 : ℝ) / 2) ^ ℓ)) ≤ δ)
    {b : ℕ}
    (hb :
      let ε₁ : ℝ := ε / (2 * (1 + ε))
      let ε' : ℝ := min (1 / 4 : ℝ) ((1 - ε₁ - 1 / (1 + ε)) / 2)
      let L : ℕ := max k ⌈(r : ℝ) * k / ε₁⌉₊
      (1 + (m + 1) * (m * (n + 1) ^ ⌈8 * (6 * (ℓ : ℝ) / ε' ^ 2)⌉₊ + 1) ^ L) ^
        (Nat.clog 2 n + 1) ≤ 2 ^ b) :
    ∃ (σ : Type) (μ : Randomized σ (Finset (Fin n)) (Finset ℕ)),
      μ.SpaceLE m b ∧
      μ.Solves δ (MaxCoverageIdxApproxRel k (1 + ε) (StreamMultLE r)) m := by
  classical
  set ε₁ : ℝ := ε / (2 * (1 + ε))
  have h1e_pos : 0 < 1 + ε := by linarith
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_lt1 : ε₁ < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hgap : 1 - ε₁ - 1 / (1 + ε) = ε / (2 * (1 + ε)) := by
    simp only [ε₁]; field_simp; ring
  have hε'_pos : 0 < min (1 / 4 : ℝ) ((1 - ε₁ - 1 / (1 + ε)) / 2) := by
    rw [hgap]; exact lt_min (by norm_num) (by positivity)
  have hε'_le1 : min (1 / 4 : ℝ) ((1 - ε₁ - 1 / (1 + ε)) / 2) ≤ 1 :=
    (min_le_left _ _).trans (by norm_num)
  have hratio : 1 ≤ (1 + ε) * (1 - ε₁ - 2 * min (1 / 4 : ℝ) ((1 - ε₁ - 1 / (1 + ε)) / 2)) := by
    have hle : min (1 / 4 : ℝ) ((1 - ε₁ - 1 / (1 + ε)) / 2) ≤ (1 - ε₁ - 1 / (1 + ε)) / 2 :=
      min_le_right _ _
    have h1 : 1 / (1 + ε) ≤ 1 - ε₁ - 2 * min (1 / 4 : ℝ) ((1 - ε₁ - 1 / (1 + ε)) / 2) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 h1e_pos.le
    rwa [mul_one_div_cancel h1e_pos.ne'] at h2
  set L : ℕ := max k ⌈(r : ℝ) * k / ε₁⌉₊
  obtain ⟨σ, μ, hsp, hsol⟩ := topKSubsampling_core n m k r L (c := 1 + ε) (α := 1 - ε₁)
    h1e_pos (by linarith) (by linarith) hε'_pos hε'_le1 hratio
    hℓ hδ hb indexedCovered indexedCovered_inter indexedCovered_empty indexedCovered_singleton
    (fun hEq => by ext x; simp only [mem_indexedCovered]; exact exists_congr fun i =>
      and_congr_right fun hi => by rw [hEq i hi])
    (fun S Ω K hKsub hmult hlarge hKcard => by
      rw [← indexedMaxCoverage_eq_sup, ← indexedMaxCoverage_eq_sup]
      refine topK_mc_kernel S hε₁_pos hKsub hmult hlarge ?_
      rcases le_total Ω.card L with hle | hle
      · left; exact eq_of_subset_of_card_le hKsub (by rw [hKcard, min_eq_right hle])
      · right
        rw [hKcard, min_eq_left hle]
        have hceil : ⌈(r : ℝ) * k / ε₁⌉₊ ≤ L := le_max_right k _
        exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hceil), le_max_left k _⟩)
    (fun s I =>
      (∀ i ∈ I, i < s.length) ∧ I.card ≤ k ∧
        (maxCoverage k s.toFinset : ℝ) ≤ (1 + ε) * (covered (streamSubcollection s I)).card)
    (fun s I _ hlt hcard hval => by
      have hopt_eq : maxCoverage k s.toFinset =
          ((Finset.range s.length).powerset.filter fun (J : Finset ℕ) => J.card ≤ k).sup
            fun J => (indexedCovered (fun i => s.getD i ∅) J).card := by
        rw [← image_range_getD_eq_toFinset s,
          ← indexedMaxCoverage_eq_maxCoverage_image, indexedMaxCoverage_eq_sup]
      refine ⟨hlt, hcard, ?_⟩
      rw [hopt_eq, covered_streamSubcollection]
      exact hval)
  exact ⟨σ, μ, hsp, hsol⟩

end MatchingStreaming

end Papers.arxiv_2102_08476

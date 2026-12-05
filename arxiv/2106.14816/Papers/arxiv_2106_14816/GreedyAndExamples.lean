module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Kurt Mehlhorn, Golnoosh Shahkarami, Quentin Vermande, "Nash Social Welfare for 2-value
   Instances", arXiv:2106.14816, https://arxiv.org/abs/2106.14816. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14816.OptimalProperties
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Greedy Light-Good Allocation, Example 1, and Counterexample Remarks

Formalizes Lemma 4 (`\label{greedy}`, `main.tex:562-563`), Example 1 (`main.tex:343-349`), and the
two counterexample remarks (`main.tex:124`, `main.tex:569`).

## Main definitions

* `IsGreedyLightSeq`: inductive relation capturing any greedy sequence assigning a list of light
  goods one by one to an arbitrary agent attaining `minUtility` (Lemma 4 `greedy`, `main.tex:562`).

## Main results

* `example_1_symmDiff`: concrete verification of Example 1 (`main.tex:343-349`).
* `lemma_4_greedy_light_allocation` (`\label{greedy}`, `main.tex:562-563`): greedy light-good
  allocation preserves optimality and the sorted utility profile.
* `remark_heavysim_fails_three_halves` (`main.tex:569`, `p = 3/2`): Theorem 1 fails for
  non-integral `p = 3/2`.
* `remark_nsw_not_leximax` (`main.tex:124`, `p = 5`): MNW-optimal allocations on 2-value instances
  need not be leximax.
-/

public section

namespace Papers.arxiv_2106_14816

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Example 1 (`main.tex:343-349`) -/

section Example1

/-- Concrete verification of Example 1 (`main.tex:343-349`) on Figure 1's 2-agent, 3-good instance:
for `A^H = {(a_1, g_1), (a_2, g_2)}` and `B^H = {(a_1, g_1), (a_1, g_2)}`, the symmetric difference
is `{(a_2, g_2), (a_1, g_2)}` and the unique alternating path is `(a_1, g_2, a_2)`. -/
theorem example_1_symmDiff :
    let AH : BundleAllocation 2 3 := {
      bundle := fun i => if i = (0 : Fin 2) then {(0 : Fin 3)} else {(1 : Fin 3)}
      pairwiseDisjoint := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
    }
    let BH : BundleAllocation 2 3 := {
      bundle := fun i => if i = (0 : Fin 2) then {(0 : Fin 3), (1 : Fin 3)} else ∅
      pairwiseDisjoint := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
    }
    let P : List (Fin 2 ⊕ Fin 3) := [Sum.inl 0, Sum.inr 1, Sum.inl 1]
    symmDiffEdges AH BH = {((1 : Fin 2), (1 : Fin 3)), ((0 : Fin 2), (1 : Fin 3))} ∧
      allocDist AH BH = 2 ∧
      IsTwoAllocAltPath AH BH P := by
  intro AH BH P
  have hsd : symmDiffEdges AH BH = {((1 : Fin 2), (1 : Fin 3)), ((0 : Fin 2), (1 : Fin 3))} := by
    ext ⟨i, g⟩
    rw [mem_symmDiffEdges]
    fin_cases i <;> fin_cases g <;> simp [AH, BH]
  refine ⟨hsd, by rw [allocDist_eq_card, hsd]; decide, ?_⟩
  rw [isTwoAllocAltPath_iff, isBipartitePath_iff]
  refine ⟨⟨?_, by decide, by decide⟩, ?_, ?_⟩
  · simp [P, isBipartiteWalk_cons_cons]
  · intro e he
    rw [hsd]
    simp only [P, walkEdges_cons_cons, bipEdge_inl_inr, bipEdge_inr_inl, walkEdges_singleton,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp
  · simp only [P, walkEdges_cons_cons, bipEdge_inl_inr, bipEdge_inr_inl, walkEdges_singleton,
      edgesAlternate_cons_cons, edgesAlternate_singleton, and_true]
    simp [AH, BH]

end Example1

/-! ### Lemma 4 (`greedy`, `main.tex:562-563`) -/

section GreedyLight

variable {n m : ℕ}

/-- Inductive relation capturing any greedy sequence of allocating goods `gs` one by one to an
arbitrary minimum-utility agent starting from `A₀` and finishing at `A_final`
(Lemma 4 `greedy`, `main.tex:562-563`). -/
inductive IsGreedyLightSeq (W : AdditiveValuation n m ℤ) (hn : 0 < n) :
    BundleAllocation n m → List (Fin m) → BundleAllocation n m → Prop
  | nil (A : BundleAllocation n m) : IsGreedyLightSeq W hn A [] A
  | cons {A B : BundleAllocation n m} {g : Fin m} {gs : List (Fin m)}
      (hg : g ∉ A.allocatedGoods) (i : Fin n)
      (hmin : W.bundleVal i (A.bundle i) = minUtility W A hn)
      (hrest : IsGreedyLightSeq W hn (A.giveGood i g hg) gs B) :
      IsGreedyLightSeq W hn A (g :: gs) B

/-- **Lemma 4** (`\label{greedy}`, `main.tex:562-563`): Starting from `OPT^H` and allocating the
goods of `OPT^L` in any order, always assigning each good to an arbitrary agent of current minimum
utility, produces an optimal allocation with the exact same heavy part and utility profile as
`OPT`. -/
theorem lemma_4_greedy_light_allocation {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p) (hn : 0 < n)
    {OPT A_final : BundleAllocation n m} (hOPT : W.IsMaxNashWelfare OPT)
    {gs : List (Fin m)} (hgs_nd : gs.Nodup)
    (hgs_eq : gs.toFinset = lightGoods W p OPT)
    (hseq : IsGreedyLightSeq W hn (heavyPart W p OPT) gs A_final) :
    W.IsMaxNashWelfare A_final ∧
      heavyPart W p A_final = heavyPart W p OPT ∧
      utilityProfile W A_final = utilityProfile W OPT := by
  classical
  let m₀ := minUtility W OPT hn
  -- Key step: any intermediate state X with heavyPart X = OPT^H, strict subset of lightGoods OPT,
  -- guarantees that any next good g ∈ lightGoods OPT is LIGHT for any minimum-utility agent i of X.
  have hstep_light : ∀ (X : BundleAllocation n m) (g : Fin m) (i : Fin n),
      heavyPart W p X = heavyPart W p OPT →
      lightGoods W p X ⊂ lightGoods W p OPT →
      g ∈ lightGoods W p OPT →
      g ∉ X.allocatedGoods →
      W.bundleVal i (X.bundle i) = minUtility W X hn →
      W.weight i g ≠ p := by
    intro X g i hXH hXLsub hgL _ hi_min hheavy
    have hcard_lt : lightCard W p X < lightCard W p OPT := by
      rw [← lightGoods_card_eq_lightCard, ← lightGoods_card_eq_lightCard]
      exact Finset.card_lt_card hXLsub
    have hdegX (a : Fin n) : heavyDegree W p X a = heavyDegree W p OPT a := by
      rw [heavyDegree_eq_card_heavyPart, hXH, ← heavyDegree_eq_card_heavyPart]
    have hmin_le : minUtility W X hn ≤ m₀ := by
      by_contra hgt
      have hm_ge : m₀ + 1 ≤ minUtility W X hn := by omega
      have hX_ge : ∀ a : Fin n,
          m₀ + 1 - (heavyDegree W p OPT a : ℤ) * p ≤
            ((lightBundle W p X a).card : ℤ) := fun a => by
        have h1 := minUtility_le W X hn a
        rw [bundleVal_eq_heavy_add_light h2v X a, hdegX a] at h1
        linarith
      have hOPT_le : ∀ a : Fin n,
          ((lightBundle W p OPT a).card : ℤ) ≤
            max 0 (m₀ + 1 - (heavyDegree W p OPT a : ℤ) * p) := fun a => by
        by_cases hne : (lightBundle W p OPT a).Nonempty
        · have hcor := corollary_1_light_bundles h2v hp hn hOPT hne
          rw [bundleVal_eq_heavy_add_light h2v OPT a] at hcor
          rcases hcor with h | h <;> simp [le_max_iff] <;> omega
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
          exact le_max_left _ _
      obtain ⟨a₀, ha₀⟩ := exists_eq_minUtility W OPT hn
      have hOPT_lt_a₀ : ((lightBundle W p OPT a₀).card : ℤ) <
          max 0 (m₀ + 1 - (heavyDegree W p OPT a₀ : ℤ) * p) := by
        rw [bundleVal_eq_heavy_add_light h2v OPT a₀] at ha₀
        have h1 : (heavyDegree W p OPT a₀ : ℤ) * p ≤ m₀ := by omega
        rw [max_eq_right (by omega)]
        omega
      have hsum_lt : (∑ a : Fin n, ((lightBundle W p OPT a).card : ℤ)) <
          ∑ a : Fin n, ((lightBundle W p X a).card : ℤ) := by
        calc (∑ a : Fin n, ((lightBundle W p OPT a).card : ℤ))
            < ∑ a : Fin n, max 0 (m₀ + 1 - (heavyDegree W p OPT a : ℤ) * p) :=
              Finset.sum_lt_sum (fun a _ => hOPT_le a) ⟨a₀, Finset.mem_univ a₀, hOPT_lt_a₀⟩
          _ ≤ ∑ a : Fin n, ((lightBundle W p X a).card : ℤ) :=
              Finset.sum_le_sum fun a _ => max_le (Nat.cast_nonneg _) (hX_ge a)
      simp only [← Nat.cast_sum, Nat.cast_lt] at hsum_lt
      rw [← lightCard_eq_sum W p OPT, ← lightCard_eq_sum W p X] at hsum_lt
      exact absurd hsum_lt (not_lt_of_ge hcard_lt.le)
    obtain ⟨w, hwg⟩ := mem_lightGoods.1 hgL
    have hp1 : 1 < p := by
      have h1 := (isTwoValueValuation_iff.1 h2v w g).resolve_right (mem_lightBundle.1 hwg).2
      have h2 := (mem_lightBundle.1 hwg).2
      omega
    by_cases hi_has_light : (lightBundle W p OPT i).Nonempty
    · obtain ⟨g', hg'⟩ := hi_has_light
      exact lemma_3_not_optimal_of_light_heavy_swap h2v hp hwg hheavy hg' hOPT
    · rw [Finset.not_nonempty_iff_eq_empty] at hi_has_light
      have hui_OPT : W.bundleVal i (OPT.bundle i) = (heavyDegree W p OPT i : ℤ) * p := by
        rw [bundleVal_eq_heavy_add_light h2v OPT i, hi_has_light, Finset.card_empty]; simp
      have hui_le_X : W.bundleVal i (OPT.bundle i) ≤ W.bundleVal i (X.bundle i) := by
        rw [hui_OPT, bundleVal_eq_heavy_add_light h2v X i, hdegX i]
        have : (0 : ℤ) ≤ ((lightBundle W p X i).card : ℤ) := Nat.cast_nonneg _
        linarith
      have hm_eq : minUtility W X hn = m₀ :=
        le_antisymm hmin_le ((minUtility_le W OPT hn i).trans (hui_le_X.trans hi_min.le))
      have hui_eq_m₀ : W.bundleVal i (OPT.bundle i) = m₀ :=
        le_antisymm (hui_le_X.trans (hi_min.trans hm_eq).le) (minUtility_le W OPT hn i)
      have hex_top : ∃ (w' : Fin n) (g' : Fin m),
          g' ∈ lightBundle W p OPT w' ∧ W.bundleVal w' (OPT.bundle w') = m₀ + 1 := by
        by_contra hnot
        push Not at hnot
        have hOPT_le_X : ∀ a : Fin n,
            ((lightBundle W p OPT a).card : ℤ) ≤
              ((lightBundle W p X a).card : ℤ) := fun a => by
          by_cases hne : (lightBundle W p OPT a).Nonempty
          · obtain ⟨g', hg'⟩ := hne
            have hcor := corollary_1_light_bundles h2v hp hn hOPT ⟨g', hg'⟩
            have hu_eq : W.bundleVal a (OPT.bundle a) = m₀ :=
              hcor.resolve_right (hnot a g' hg')
            have hX_ge : m₀ ≤ W.bundleVal a (X.bundle a) := hm_eq ▸ minUtility_le W X hn a
            rw [bundleVal_eq_heavy_add_light h2v OPT a] at hu_eq
            rw [bundleVal_eq_heavy_add_light h2v X a, hdegX a] at hX_ge
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
            exact Nat.cast_nonneg _
        have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hOPT_le_X a
        simp only [← Nat.cast_sum, Nat.cast_le] at hsum
        rw [← lightCard_eq_sum W p OPT, ← lightCard_eq_sum W p X] at hsum
        exact not_le_of_gt hcard_lt hsum
      obtain ⟨w', g', hg'w', huw'⟩ := hex_top
      have hiw' : i ≠ w' := fun hEq => by subst hEq; omega
      have hwgA : g ∈ OPT.bundle w := (mem_lightBundle.1 hwg).1
      have hwg_val : W.weight w g = 1 :=
        (isTwoValueValuation_iff.1 h2v w g).resolve_right (mem_lightBundle.1 hwg).2
      have hg'A : g' ∈ OPT.bundle w' := (mem_lightBundle.1 hg'w').1
      have hg'_val : W.weight w' g' = 1 :=
        (isTwoValueValuation_iff.1 h2v w' g').resolve_right (mem_lightBundle.1 hg'w').2
      by_cases hww' : w = w'
      · subst hww'
        let OPT' := OPT.transferGood w i g hwgA
        have hcomp' : OPT'.IsComplete :=
          BundleAllocation.isComplete_transferGood w i g hwgA hOPT.1
        have hgi_not : g ∉ OPT.bundle i := fun h => hiw' (OPT.eq_of_mem_bundle h hwgA)
        have hle : ∀ k : Fin n,
            W.bundleVal (Equiv.swap i w k) (OPT.bundle (Equiv.swap i w k)) ≤
              W.bundleVal k (OPT'.bundle k) := fun k => by
          by_cases hki : k = i
          · subst k; simp only [Equiv.swap_apply_left]
            rw [BundleAllocation.transferGood_bundle_target, W.bundleVal_insert hgi_not, hheavy]
            linarith
          · by_cases hkw : k = w
            · subst k; simp only [Equiv.swap_apply_right]
              rw [BundleAllocation.transferGood_bundle_source OPT g hwgA hiw'.symm]
              have := W.bundleVal_sdiff_singleton_add (i := w) hwgA
              linarith
            · rw [Equiv.swap_apply_of_ne_of_ne hki hkw,
                BundleAllocation.transferGood_bundle_other OPT g hwgA hki hkw]
        have hlt_i : W.bundleVal (Equiv.swap i w i) (OPT.bundle (Equiv.swap i w i)) <
            W.bundleVal i (OPT'.bundle i) := by
          simp only [Equiv.swap_apply_left]
          rw [BundleAllocation.transferGood_bundle_target, W.bundleVal_insert hgi_not, hheavy]
          linarith
        exact not_isMaxNashWelfare_of_ltMNW hcomp'
          (ltMNW_of_perm_le_of_exists_lt (Equiv.swap i w) hle hlt_i) hOPT
      · have hiw : i ≠ w := fun hEq => by
          subst hEq; exact Finset.notMem_empty g (hi_has_light ▸ hwg)
        let OPT1 := OPT.transferGood w i g hwgA
        have hg'1 : g' ∈ OPT1.bundle w' := by
          rw [BundleAllocation.transferGood_bundle_other OPT g hwgA hiw'.symm (Ne.symm hww')]
          exact hg'A
        let OPT2 := OPT1.transferGood w' w g' hg'1
        have hcomp2 : OPT2.IsComplete :=
          BundleAllocation.isComplete_transferGood w' w g' hg'1
            (BundleAllocation.isComplete_transferGood w i g hwgA hOPT.1)
        have hgi_not : g ∉ OPT.bundle i := fun h => hiw (OPT.eq_of_mem_bundle h hwgA)
        have hg'_not_w1 : g' ∉ OPT1.bundle w := fun h =>
          hww' (OPT1.eq_of_mem_bundle h hg'1)
        have hu_i2 : W.bundleVal i (OPT2.bundle i) = W.bundleVal i (OPT.bundle i) + p := by
          rw [BundleAllocation.transferGood_bundle_other OPT1 g' hg'1 hiw hiw',
            BundleAllocation.transferGood_bundle_target, W.bundleVal_insert hgi_not, hheavy]
        have hu_w'2 : W.bundleVal w' (OPT2.bundle w') = W.bundleVal w' (OPT.bundle w') - 1 := by
          rw [BundleAllocation.transferGood_bundle_source OPT1 g' hg'1 (Ne.symm hww')]
          have h1 := W.bundleVal_sdiff_singleton_add (i := w') hg'1
          have h2 : OPT1.bundle w' = OPT.bundle w' :=
            BundleAllocation.transferGood_bundle_other OPT g hwgA hiw'.symm (Ne.symm hww')
          rw [h2] at h1 ⊢; linarith
        have hu_w2 : W.bundleVal w (OPT.bundle w) ≤ W.bundleVal w (OPT2.bundle w) := by
          rw [BundleAllocation.transferGood_bundle_target, W.bundleVal_insert hg'_not_w1,
            BundleAllocation.transferGood_bundle_source OPT g hwgA hiw.symm]
          have h1 := W.bundleVal_sdiff_singleton_add (i := w) hwgA
          have hw' : 1 ≤ W.weight w g' := by
            rcases isTwoValueValuation_iff.1 h2v w g' with h | h <;> linarith
          linarith
        have hle : ∀ k : Fin n,
            W.bundleVal (Equiv.swap i w' k) (OPT.bundle (Equiv.swap i w' k)) ≤
              W.bundleVal k (OPT2.bundle k) := fun k => by
          by_cases hki : k = i
          · subst k; simp only [Equiv.swap_apply_left]; linarith
          · by_cases hkw' : k = w'
            · subst k; simp only [Equiv.swap_apply_right]; linarith
            · rw [Equiv.swap_apply_of_ne_of_ne hki hkw']
              by_cases hkw : k = w
              · subst k; exact hu_w2
              · rw [BundleAllocation.transferGood_bundle_other OPT1 g' hg'1 hkw hkw',
                  BundleAllocation.transferGood_bundle_other OPT g hwgA hki hkw]
        have hlt_i : W.bundleVal (Equiv.swap i w' i) (OPT.bundle (Equiv.swap i w' i)) <
            W.bundleVal i (OPT2.bundle i) := by
          simp only [Equiv.swap_apply_left]; linarith
        exact not_isMaxNashWelfare_of_ltMNW hcomp2
          (ltMNW_of_perm_le_of_exists_lt (Equiv.swap i w') hle hlt_i) hOPT
  have hind : ∀ {X B : BundleAllocation n m} {rem : List (Fin m)},
      IsGreedyLightSeq W hn X rem B →
      rem.Nodup →
      heavyPart W p X = heavyPart W p OPT →
      Disjoint (lightGoods W p X) rem.toFinset →
      lightGoods W p X ∪ rem.toFinset = lightGoods W p OPT →
      (∀ a : Fin n, (lightBundle W p X a).Nonempty →
        W.bundleVal a (X.bundle a) ≤ minUtility W X hn + 1) →
      heavyPart W p B = heavyPart W p OPT ∧
        lightGoods W p B = lightGoods W p OPT ∧
        (∀ a : Fin n, (lightBundle W p B a).Nonempty →
          W.bundleVal a (B.bundle a) ≤ minUtility W B hn + 1) := by
    intro X B rem hseq'
    induction hseq' with
    | nil A =>
      intro _ hXH _ hU hwf
      simp only [List.toFinset_nil, Finset.union_empty] at hU
      exact ⟨hXH, hU, hwf⟩
    | @cons X B g rest hg i hi_min hrest ih =>
      intro hnd hXH hdisj hU hwf
      have hnd_cons := List.nodup_cons.1 hnd
      have hg_in_OPT : g ∈ lightGoods W p OPT := by
        rw [← hU]; exact Finset.mem_union_right _ (List.mem_toFinset.2 List.mem_cons_self)
      have hg_not_LX : g ∉ lightGoods W p X := fun h =>
        Finset.disjoint_left.1 hdisj h (List.mem_toFinset.2 List.mem_cons_self)
      have hsub_lt : lightGoods W p X ⊂ lightGoods W p OPT :=
        Finset.ssubset_iff_subset_ne.2
          ⟨hU ▸ Finset.subset_union_left, fun hEq => hg_not_LX (hEq ▸ hg_in_OPT)⟩
      have hg_light : W.weight i g ≠ p := hstep_light X g i hXH hsub_lt hg_in_OPT hg hi_min
      have hwg1 : W.weight i g = 1 :=
        (isTwoValueValuation_iff.1 h2v i g).resolve_right hg_light
      let X' := X.giveGood i g hg
      have hXH' : heavyPart W p X' = heavyPart W p OPT := by
        rw [← hXH]; ext a x
        simp only [mem_heavyPart_bundle, X']
        by_cases hai : a = i
        · subst a
          simp only [BundleAllocation.giveGood_bundle_self, Finset.mem_insert]
          exact ⟨fun ⟨hx, hw⟩ => ⟨hx.resolve_left (fun h => hg_light (h ▸ hw)), hw⟩,
            fun ⟨hx, hw⟩ => ⟨Or.inr hx, hw⟩⟩
        · rw [BundleAllocation.giveGood_bundle_of_ne X g hg hai]
      have hLX' : lightGoods W p X' = insert g (lightGoods W p X) := by
        ext x
        simp only [mem_lightGoods, mem_lightBundle, Finset.mem_insert, X']
        constructor
        · rintro ⟨a, ha, hw⟩
          by_cases hai : a = i
          · subst a
            rw [BundleAllocation.giveGood_bundle_self, Finset.mem_insert] at ha
            exact ha.imp_right fun h => ⟨i, h, hw⟩
          · rw [BundleAllocation.giveGood_bundle_of_ne X g hg hai] at ha
            exact Or.inr ⟨a, ha, hw⟩
        · rintro (rfl | ⟨a, ha, hw⟩)
          · exact ⟨i, by simp, hg_light⟩
          · refine ⟨a, ?_, hw⟩
            by_cases hai : a = i
            · subst a
              rw [BundleAllocation.giveGood_bundle_self]
              exact Finset.mem_insert_of_mem ha
            · rw [BundleAllocation.giveGood_bundle_of_ne X g hg hai]; exact ha
      have hdisj' : Disjoint (lightGoods W p X') rest.toFinset := by
        rw [hLX', Finset.disjoint_insert_left]
        exact ⟨by simpa using hnd_cons.1,
          hdisj.mono_right fun x hx =>
            List.mem_toFinset.2 (List.mem_cons_of_mem g (List.mem_toFinset.1 hx))⟩
      have hU' : lightGoods W p X' ∪ rest.toFinset = lightGoods W p OPT := by
        rw [hLX', ← hU]; ext x; simp [or_comm]
      have hmin_mono : minUtility W X hn ≤ minUtility W X' hn := by
        obtain ⟨a, ha⟩ := exists_eq_minUtility W X' hn
        rw [← ha]
        by_cases hai : a = i
        · subst a
          have hgi_not : g ∉ X.bundle i := fun h =>
            hg (BundleAllocation.mem_allocatedGoods.2 ⟨i, h⟩)
          rw [show X'.bundle i = insert g (X.bundle i) from
              BundleAllocation.giveGood_bundle_self X i g hg,
            W.bundleVal_insert hgi_not, hwg1]
          have := minUtility_le W X hn i; linarith
        · rw [show X'.bundle a = X.bundle a from
              BundleAllocation.giveGood_bundle_of_ne X g hg hai]
          exact minUtility_le W X hn a
      have hwf' : ∀ a : Fin n, (lightBundle W p X' a).Nonempty →
          W.bundleVal a (X'.bundle a) ≤ minUtility W X' hn + 1 := by
        intro a ha
        by_cases hai : a = i
        · subst a
          have hgi_not : g ∉ X.bundle i := fun h =>
            hg (BundleAllocation.mem_allocatedGoods.2 ⟨i, h⟩)
          rw [show X'.bundle i = insert g (X.bundle i) from
              BundleAllocation.giveGood_bundle_self X i g hg,
            W.bundleVal_insert hgi_not, hwg1, hi_min]
          linarith
        · have hbe : X'.bundle a = X.bundle a :=
            BundleAllocation.giveGood_bundle_of_ne X g hg hai
          have hle : lightBundle W p X' a = lightBundle W p X a := by
            ext x; simp [mem_lightBundle, hbe]
          rw [hbe]
          exact (hwf a (hle ▸ ha)).trans (by linarith)
      exact ih hnd_cons.2 hXH' hdisj' hU' hwf'
  have hL_init : lightGoods W p (heavyPart W p OPT) = ∅ := by
    ext g; simp only [mem_lightGoods, mem_lightBundle, mem_heavyPart_bundle, Finset.notMem_empty,
      iff_false, not_exists]
    intro a ⟨⟨_, hw⟩, hnw⟩; exact hnw hw
  obtain ⟨hH_fin, hL_fin, hwf_fin⟩ := hind hseq hgs_nd (heavyPart_heavyPart W p OPT)
    (by rw [hL_init]; exact Finset.disjoint_empty_left _)
    (by rw [hL_init, Finset.empty_union, hgs_eq])
    (fun a ⟨g, hg⟩ => absurd (mem_lightGoods.2 ⟨a, hg⟩) (by rw [hL_init]; simp))
  have hcomp_fin : A_final.IsComplete := by
    rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ,
      ← union_heavyPart_lightGoods W p A_final, hH_fin, hL_fin, union_heavyPart_lightGoods,
      BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 hOPT.1]
  have hp_cast : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
  let hNat : Fin n → ℕ := fun i => heavyDegree W p OPT i * p.toNat
  let l1 : Fin n → ℕ := fun i => (lightBundle W p A_final i).card
  let l2 : Fin n → ℕ := fun i => (lightBundle W p OPT i).card
  have hval1 (i : Fin n) : W.bundleVal i (A_final.bundle i) = ((hNat i + l1 i : ℕ) : ℤ) := by
    rw [bundleVal_eq_heavy_add_light h2v A_final i, heavyDegree_eq_card_heavyPart, hH_fin,
      ← heavyDegree_eq_card_heavyPart]
    simp [hNat, l1, hp_cast]
  have hval2 (i : Fin n) : W.bundleVal i (OPT.bundle i) = ((hNat i + l2 i : ℕ) : ℤ) := by
    rw [bundleVal_eq_heavy_add_light h2v OPT i]
    simp [hNat, l2, hp_cast]
  have hmin_cast (X : BundleAllocation n m) (f : Fin n → ℕ)
      (hf : ∀ i, W.bundleVal i (X.bundle i) = (f i : ℤ)) :
      minUtility W X hn = ((Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f : ℕ) : ℤ) := by
    apply le_antisymm
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin n)))
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩ f
      rw [hi, ← hf i]; exact minUtility_le W X hn i
    · obtain ⟨i, hi⟩ := exists_eq_minUtility W X hn
      rw [← hi, hf i]
      exact Nat.cast_le.2 (Finset.inf'_le f (Finset.mem_univ i))
  have hsum_l : ∑ i : Fin n, l1 i = ∑ i : Fin n, l2 i := by
    rw [← lightCard_eq_sum W p A_final, ← lightCard_eq_sum W p OPT,
      ← lightGoods_card_eq_lightCard, ← lightGoods_card_eq_lightCard, hL_fin]
  have hwf_nat1 : ∀ i, 0 < l1 i →
      hNat i + l1 i ≤
        (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j => hNat j + l1 j) + 1 := by
    intro i hi
    have h1 := hwf_fin i (Finset.card_pos.1 hi)
    rw [hval1 i, hmin_cast A_final (fun j => hNat j + l1 j) hval1] at h1
    omega
  have hwf_nat2 : ∀ i, 0 < l2 i →
      hNat i + l2 i ≤
        (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j => hNat j + l2 j) + 1 := by
    intro i hi
    have h1 := corollary_1_light_bundles h2v hp hn hOPT (Finset.card_pos.1 hi)
    rw [hval2 i, hmin_cast OPT (fun j => hNat j + l2 j) hval2] at h1
    rcases h1 with h | h <;> omega
  have hsorted_nat := waterFilling_sortedVec_eq hn hNat l1 l2 hsum_l hwf_nat1 hwf_nat2
  have hprof : utilityProfile W A_final = utilityProfile W OPT := by
    rw [utilityProfile_eq_sortedVec, utilityProfile_eq_sortedVec]
    have hf1 : (fun i => W.bundleVal i (A_final.bundle i)) =
        fun i => ((hNat i + l1 i : ℕ) : ℤ) := funext hval1
    have hf2 : (fun i => W.bundleVal i (OPT.bundle i)) =
        fun i => ((hNat i + l2 i : ℕ) : ℤ) := funext hval2
    rw [hf1, hf2,
      sortedVec_map_strictMono (fun k : ℕ => (k : ℤ)) (fun _ _ h => Nat.cast_lt.2 h),
      sortedVec_map_strictMono (fun k : ℕ => (k : ℤ)) (fun _ _ h => Nat.cast_lt.2 h),
      hsorted_nat]
  have hprof' :
      sortedVec (fun i => W.bundleVal i (A_final.bundle i)) =
        sortedVec (fun i => W.bundleVal i (OPT.bundle i)) := by
    rwa [utilityProfile_eq_sortedVec, utilityProfile_eq_sortedVec] at hprof
  obtain ⟨σ, hσ⟩ := exists_perm_of_sortedVec_eq hprof'
  have hopt_fin : W.IsMaxNashWelfare A_final :=
    isMaxNashWelfare_of_leMNW hOPT hcomp_fin (leMNW_of_perm_le σ fun k => (hσ k).ge)
  exact ⟨hopt_fin, hH_fin, hprof⟩

end GreedyLight

/-! ### Counterexample remarks (`main.tex:124` and `main.tex:569`) -/

section Counterexamples

/-- **Remark (`main.tex:569`)**: Theorem 1 (`heavysim`) fails for non-integral `p = 3/2`.
With 2 agents, 2 goods heavy (`3/2`) for both agents, and 3 goods light (`1`) for both agents,
every MNW-optimal allocation gives both agents utility `3` (one gets the 2 heavy goods, the other
gets the 3 light goods), so its heavy part has profile `[0, 2]` and is NOT leximax among heavy-only
allocations of cardinality `2` (where `[1, 1]` dominates `[0, 2]`). -/
theorem remark_heavysim_fails_three_halves :
    let W : AdditiveValuation 2 5 ℚ := {
      weight := fun _ g => if g.1 < 2 then (3 / 2 : ℚ) else 1
      weight_nonneg := fun _ g => by split_ifs <;> norm_num
    }
    IsTwoValueValuation W (3 / 2 : ℚ) ∧
      ∀ A : BundleAllocation 2 5, W.IsMaxNashWelfare A →
        ¬ IsLeximaxHeavyOfCard W (3 / 2 : ℚ) (heavyPart W (3 / 2 : ℚ) A) := by
  intro W
  refine ⟨isTwoValueValuation_iff.2 fun _ g => by dsimp only [W]; split_ifs <;> simp,
    fun A hA hlex => ?_⟩
  let OPT0 : BundleAllocation 2 5 :=
    BundleAllocation.ofAssignment fun g : Fin 5 => if g.1 < 2 then 0 else 1
  have hOPT0_comp : OPT0.IsComplete := BundleAllocation.isComplete_ofAssignment _
  have hOPT0_v0 : W.bundleVal 0 (OPT0.bundle 0) = 3 := by
    have : OPT0.bundle 0 = {(0 : Fin 5), (1 : Fin 5)} := by decide
    rw [this]; norm_num [AdditiveValuation.bundleVal, W]
  have hOPT0_v1 : W.bundleVal 1 (OPT0.bundle 1) = 3 := by
    have : OPT0.bundle 1 = {(2 : Fin 5), (3 : Fin 5), (4 : Fin 5)} := by decide
    rw [this]; norm_num [AdditiveValuation.bundleVal, W]
  have hOPT0_pos : (W.posAgents OPT0).card = 2 := by
    have : W.posAgents OPT0 = Finset.univ := by
      ext i; fin_cases i <;> simp [AdditiveValuation.mem_posAgents, hOPT0_v0, hOPT0_v1]
    rw [this]; decide
  have hOPT0_prod : W.nashProduct OPT0 = 9 := by
    have hpos : ∀ i : Fin 2, 0 < W.bundleVal i (OPT0.bundle i) := by
      intro i; fin_cases i <;> simp [hOPT0_v0, hOPT0_v1]
    rw [W.nashProduct_eq_prod_univ hpos, Fin.prod_univ_two, hOPT0_v0, hOPT0_v1]; norm_num
  have hApos : (W.posAgents A).card = 2 := by
    have hge := hA.2.1 OPT0 hOPT0_comp
    rw [hOPT0_pos] at hge
    exact le_antisymm (by simpa using Finset.card_le_univ (W.posAgents A)) hge
  have hAuniv : W.posAgents A = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hApos)
  have hAprod : 9 ≤ W.bundleVal 0 (A.bundle 0) * W.bundleVal 1 (A.bundle 1) := by
    have h1 := hA.2.2 OPT0 hOPT0_comp (hOPT0_pos.trans hApos.symm)
    rw [hOPT0_prod, AdditiveValuation.nashProduct, hAuniv, Fin.prod_univ_two] at h1
    exact h1
  have hsum6 : W.bundleVal 0 (A.bundle 0) + W.bundleVal 1 (A.bundle 1) = 6 := by
    have hdisj := A.pairwiseDisjoint (show (0 : Fin 2) ≠ 1 by decide)
    have huniv : A.bundle 0 ∪ A.bundle 1 = Finset.univ := by
      ext g; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := hA.1 g; fin_cases i <;> [exact Or.inl hi; exact Or.inr hi]
    have hw_eq (g : Fin 5) : W.weight 1 g = W.weight 0 g := rfl
    rw [AdditiveValuation.bundleVal, AdditiveValuation.bundleVal]
    conv_lhs => arg 2; rw [Finset.sum_congr rfl fun g _ => hw_eq g]
    rw [← Finset.sum_union hdisj, huniv, Fin.sum_univ_five]
    norm_num [W]
  have hu0 : W.bundleVal 0 (A.bundle 0) = 3 := by nlinarith
  have hH_card : (heavyPart W (3 / 2 : ℚ) A).allocatedGoods.card = 2 := by
    have heq : (heavyPart W (3 / 2 : ℚ) A).allocatedGoods = {(0 : Fin 5), (1 : Fin 5)} := by
      ext g
      simp only [BundleAllocation.mem_allocatedGoods, mem_heavyPart_bundle, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases g
      · exact ⟨fun _ => Or.inl rfl, fun _ =>
          let ⟨i, hi⟩ := hA.1 (0 : Fin 5); ⟨i, hi, by norm_num [W]⟩⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ =>
          let ⟨i, hi⟩ := hA.1 (1 : Fin 5); ⟨i, hi, by norm_num [W]⟩⟩
      · exact ⟨fun ⟨i, _, hw⟩ => by norm_num [W] at hw, fun h => by simp at h⟩
      · exact ⟨fun ⟨i, _, hw⟩ => by norm_num [W] at hw, fun h => by simp at h⟩
      · exact ⟨fun ⟨i, _, hw⟩ => by norm_num [W] at hw, fun h => by simp at h⟩
    rw [heq]; decide
  have hdeg0_ne1 : heavyDegree W (3 / 2 : ℚ) A 0 ≠ 1 := by
    intro h1
    have hv := bundleVal_eq_heavy_add_light (W := W) (p := 3 / 2)
      (isTwoValueValuation_iff.2 fun _ g => by dsimp only [W]; split_ifs <;> simp) A 0
    rw [hu0, h1] at hv
    have hmul : (2 : ℚ) * ((lightBundle W (3 / 2 : ℚ) A 0).card : ℚ) = 3 := by linarith
    have hnat : 2 * (lightBundle W (3 / 2 : ℚ) A 0).card = 3 := by exact_mod_cast hmul
    omega
  let B : BundleAllocation 2 5 := {
    bundle := fun i => if i = 0 then {(0 : Fin 5)} else {(1 : Fin 5)}
    pairwiseDisjoint := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  }
  have hBH : IsHeavyOnly W (3 / 2 : ℚ) B := by
    rw [isHeavyOnly_iff]; intro i g hg
    fin_cases i <;> fin_cases g <;> simp [B, W] at hg ⊢
  have hBcard : B.allocatedGoods.card = 2 := by
    have : B.allocatedGoods = {(0 : Fin 5), (1 : Fin 5)} := by
      ext g
      simp only [BundleAllocation.mem_allocatedGoods, Finset.mem_insert, Finset.mem_singleton]
      fin_cases g <;> simp [B]
    rw [this]; decide
  have hdeg_sum : heavyDegree W (3 / 2 : ℚ) A 0 + heavyDegree W (3 / 2 : ℚ) A 1 = 2 := by
    have := heavyCard_eq_sum_heavyDegree W (3 / 2 : ℚ) A
    rw [Fin.sum_univ_two, heavyCard_eq_card_heavyPart, hH_card] at this
    exact this.symm
  have hprofA : heavyProfile W (3 / 2 : ℚ) (heavyPart W (3 / 2 : ℚ) A) = [0, 2] := by
    rw [heavyProfile_eq_sortedVec, sortedVec_eq_mergeSort]
    have hdeg_eq (i : Fin 2) :
        heavyDegree W (3 / 2 : ℚ) (heavyPart W (3 / 2 : ℚ) A) i =
          heavyDegree W (3 / 2 : ℚ) A i := heavyDegree_heavyPart W (3 / 2 : ℚ) A i
    simp only [hdeg_eq, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil]
    have h02 : heavyDegree W (3 / 2 : ℚ) A 0 = 0 ∧ heavyDegree W (3 / 2 : ℚ) A 1 = 2 ∨
        heavyDegree W (3 / 2 : ℚ) A 0 = 2 ∧ heavyDegree W (3 / 2 : ℚ) A 1 = 0 := by omega
    rcases h02 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
  have hprofB : heavyProfile W (3 / 2 : ℚ) B = [1, 1] := by
    rw [heavyProfile_eq_sortedVec, sortedVec_eq_mergeSort]
    have hd0 : heavyDegree W (3 / 2 : ℚ) B 0 = 1 := by
      rw [heavyDegree_of_isHeavyOnly hBH]; decide
    have hd1 : heavyDegree W (3 / 2 : ℚ) B 1 = 1 := by
      rw [heavyDegree_of_isHeavyOnly hBH]; decide
    simp [hd0, hd1, List.finRange_succ]
  have hgt : LexGt (heavyProfile W (3 / 2 : ℚ) B)
      (heavyProfile W (3 / 2 : ℚ) (heavyPart W (3 / 2 : ℚ) A)) := by
    rw [hprofB, hprofA, lexGt_iff]
    exact ⟨rfl, List.Lex.rel (by decide)⟩
  exact (isLeximaxHeavyOfCard_iff.1 hlex).2 B hBH (hBcard.trans hH_card.symm) hgt

/-- **Remark (`main.tex:124`)**: Unlike binary instances, an MNW-maximizing allocation on a
2-value instance (`p = 5`) need not be leximax: with 2 agents, 5 goods, `a_1` valuing `{g_1, g_2}`
at `5` and `{g_3, g_4, g_5}` at `1`, and `a_2` valuing all goods at `1`, the allocation
`A = ({g_1, g_2}, {g_3, g_4, g_5})` maximizes NSW (`10 * 3 = 30`), yet is lexicographically
dominated by `B = ({g_1}, {g_2, g_3, g_4, g_5})` (profile `[4, 5]` vs `[3, 10]`). -/
theorem remark_nsw_not_leximax :
    let W : AdditiveValuation 2 5 ℤ := {
      weight := fun i g => if i = 0 ∧ g.1 < 2 then 5 else 1
      weight_nonneg := fun _ _ => by split_ifs <;> omega
    }
    let A : BundleAllocation 2 5 :=
      BundleAllocation.ofAssignment fun g : Fin 5 => if g.1 < 2 then 0 else 1
    let B : BundleAllocation 2 5 :=
      BundleAllocation.ofAssignment fun g : Fin 5 => if g.1 = 0 then 0 else 1
    IsTwoValueValuation W 5 ∧
      W.IsMaxNashWelfare A ∧
      B.IsComplete ∧
      LexGt (utilityProfile W B) (utilityProfile W A) := by
  intro W A B
  have h2v : IsTwoValueValuation W 5 :=
    isTwoValueValuation_iff.2 fun i g => by dsimp only [W]; split_ifs <;> simp
  have hAcomp : A.IsComplete := BundleAllocation.isComplete_ofAssignment _
  have hBcomp : B.IsComplete := BundleAllocation.isComplete_ofAssignment _
  have hAv0 : W.bundleVal 0 (A.bundle 0) = 10 := by
    have : A.bundle 0 = {(0 : Fin 5), (1 : Fin 5)} := by decide
    rw [this]; decide
  have hAv1 : W.bundleVal 1 (A.bundle 1) = 3 := by
    have : A.bundle 1 = {(2 : Fin 5), (3 : Fin 5), (4 : Fin 5)} := by decide
    rw [this]; decide
  have hBv0 : W.bundleVal 0 (B.bundle 0) = 5 := by
    have : B.bundle 0 = {(0 : Fin 5)} := by decide
    rw [this]; decide
  have hBv1 : W.bundleVal 1 (B.bundle 1) = 4 := by
    have : B.bundle 1 = {(1 : Fin 5), (2 : Fin 5), (3 : Fin 5), (4 : Fin 5)} := by decide
    rw [this]; decide
  have hApos : (W.posAgents A).card = 2 := by
    have : W.posAgents A = Finset.univ := by
      ext i; fin_cases i <;> simp [AdditiveValuation.mem_posAgents, hAv0, hAv1]
    rw [this]; decide
  have hAprod : W.nashProduct A = 30 := by
    have hpos : ∀ i : Fin 2, 0 < W.bundleVal i (A.bundle i) := by
      intro i; fin_cases i <;> simp [hAv0, hAv1]
    rw [W.nashProduct_eq_prod_univ hpos, Fin.prod_univ_two, hAv0, hAv1]; norm_num
  have hAopt : W.IsMaxNashWelfare A := by
    refine ⟨hAcomp, fun C _ => ?_, ?_⟩
    · rw [hApos]; simpa using Finset.card_le_univ (W.posAgents C)
    intro C hC hCpos
    rw [hApos] at hCpos
    have hCuniv : W.posAgents C = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hCpos)
    rw [hAprod, AdditiveValuation.nashProduct, hCuniv, Fin.prod_univ_two]
    have hsum_card : (C.bundle 0).card + (C.bundle 1).card = 5 := by
      have h1 := card_allocatedGoods_eq_sum_card C
      rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 hC, Fin.sum_univ_two] at h1
      simpa using h1.symm
    have hH0_le : heavyDegree W 5 C 0 ≤ 2 := by
      rw [heavyDegree_eq_card_heavyPart]
      have hsub : (heavyPart W 5 C).bundle 0 ⊆ {(0 : Fin 5), (1 : Fin 5)} := fun g hg => by
        have hw := (mem_heavyPart_bundle.1 hg).2
        fin_cases g <;> simp [W] at hw ⊢
      exact (Finset.card_le_card hsub).trans (by decide)
    have hH1_eq : heavyDegree W 5 C 1 = 0 := by
      rw [heavyDegree_eq_card_heavyPart, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro g hg; have hw := (mem_heavyPart_bundle.1 hg).2; simp [W] at hw
    have hC0 : W.bundleVal 0 (C.bundle 0) =
        4 * (heavyDegree W 5 C 0 : ℤ) + ((C.bundle 0).card : ℤ) := by
      have hv := bundleVal_eq_heavy_add_light h2v C 0
      have hc := card_bundle_eq_heavy_add_light W 5 C 0
      omega
    have hC1 : W.bundleVal 1 (C.bundle 1) = ((C.bundle 1).card : ℤ) := by
      have hv := bundleVal_eq_heavy_add_light h2v C 1
      have hc := card_bundle_eq_heavy_add_light W 5 C 1
      rw [hH1_eq] at hv hc; omega
    have hH0_le_c0 : heavyDegree W 5 C 0 ≤ (C.bundle 0).card := by
      have := card_bundle_eq_heavy_add_light W 5 C 0; omega
    rw [hC0, hC1]
    set h := heavyDegree W 5 C 0
    set c0 := (C.bundle 0).card
    set c1 := (C.bundle 1).card
    have hcZ : (c0 : ℤ) + (c1 : ℤ) = 5 := by exact_mod_cast hsum_card
    have hhZ : (h : ℤ) ≤ (c0 : ℤ) := by exact_mod_cast hH0_le_c0
    have hc1Z : (0 : ℤ) ≤ (c1 : ℤ) := Nat.cast_nonneg _
    have hh : h = 0 ∨ h = 1 ∨ h = 2 := by omega
    rcases hh with h0 | h1 | h2
    · rw [h0]; norm_num; nlinarith
    · rw [h1]; norm_num; nlinarith
    · rw [h2]; norm_num; nlinarith
  have hlex : LexGt (utilityProfile W B) (utilityProfile W A) := by
    have hpA : utilityProfile W A = [3, 10] := by
      rw [utilityProfile_eq_sortedVec, sortedVec_eq_mergeSort]
      simp [hAv0, hAv1, List.finRange_succ]
    have hpB : utilityProfile W B = [4, 5] := by
      rw [utilityProfile_eq_sortedVec, sortedVec_eq_mergeSort]
      simp [hBv0, hBv1, List.finRange_succ]
    rw [hpA, hpB, lexGt_iff]
    exact ⟨rfl, List.Lex.rel (by decide)⟩
  exact ⟨h2v, hAopt, hBcomp, hlex⟩

end Counterexamples

end Papers.arxiv_2106_14816

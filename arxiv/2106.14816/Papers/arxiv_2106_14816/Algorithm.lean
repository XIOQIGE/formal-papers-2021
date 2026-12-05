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

public import Papers.arxiv_2106_14816.BinaryAlg
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Leximax Heavy Removal and Algorithm 2 (`TwoValueMaxNSW`)

Formalizes the remainder of Section 4 (`main.tex:638-705`): Lemma 5,
Corollary 3, and Algorithm 2 (`\label{alg2}`, `TwoValueMaxNSW`).

## Main definitions

* `minUtilityAgent`: deterministic agent attaining `minUtility W A hn`.
* `phase1Alloc`, `phase2Step`, `phase2Alloc`, `phase3Order`, `maxMinIdx`, `minMaxIdx`,
  `phase3Step`, `phase3State`, `twoValueMaxNSW`: computable Algorithm 2.

## Main results

* `lemma_5_remove_max_heavy_leximax` (`\label{lemmaOne}`, `main.tex:640-642`): removing a good
  from a maximum-degree bundle preserves leximax optimality among heavy-only allocations of the
  same cardinality.
* `corollary_3_leximax_heavy_monotone` (`\label{subset}`, `main.tex:654-656`): componentwise
  monotonicity of leximax heavy profiles in cardinality.
* `phase2Alloc_spec`: Phase 2 completes the allocation with globally light goods, preserves
  `heavyPart = phase1Alloc`, and establishes the `oneStep` invariant.
-/

public section

namespace Papers.arxiv_2106_14816

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Lemma 5 (`lemmaOne`) and Corollary 3 (`subset`, `main.tex:640-660`) -/

section LeximaxRemoval

variable {n m : ℕ} {R : Type*} [CommRing R] [LinearOrder R] [DecidableEq R]

/-- **Lemma 5** (`\label{lemmaOne}`, `main.tex:640-642`): Let `CH` be leximax among all heavy-only
allocations of cardinality `|CH|`, let `i_max` be an agent attaining the maximum heavy degree in
`CH`, and let `g ∈ CH.bundle i_max`. Removing `g` yields a heavy-only allocation `CH'` of
cardinality `|CH| - 1` that is leximax among all heavy-only allocations of cardinality `|CH| - 1`.
-/
theorem lemma_5_remove_max_heavy_leximax {W : AdditiveValuation n m R} {p : R}
    {CH : BundleAllocation n m} (hCH : IsLeximaxHeavyOfCard W p CH)
    {i_max : Fin n} (hmax : ∀ j : Fin n, (CH.bundle j).card ≤ (CH.bundle i_max).card)
    {g : Fin m} (hg : g ∈ CH.bundle i_max) :
    let CH' := removeGood CH g
    IsLeximaxHeavyOfCard W p CH' ∧
      CH'.allocatedGoods.card + 1 = CH.allocatedGoods.card := by
  classical
  obtain ⟨hCHH, hCHlex⟩ := isLeximaxHeavyOfCard_iff.1 hCH
  let CH' := removeGood CH g
  have hCH'H : IsHeavyOnly W p CH' := by
    rw [isHeavyOnly_iff]; intro i x hx
    rw [removeGood_bundle, Finset.mem_sdiff] at hx
    exact isHeavyOnly_iff.1 hCHH i x hx.1
  have hCH'card : CH'.allocatedGoods.card + 1 = CH.allocatedGoods.card := by
    rw [removeGood_allocatedGoods,
      Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2
        (BundleAllocation.mem_allocatedGoods.2 ⟨i_max, hg⟩)), Finset.card_singleton]
    have := Finset.card_pos.2 ⟨g, BundleAllocation.mem_allocatedGoods.2 ⟨i_max, hg⟩⟩; omega
  refine ⟨isLeximaxHeavyOfCard_iff.2 ⟨hCH'H, fun DH hDHH hDHcard hgt => ?_⟩, hCH'card⟩
  have hCH'card' : (removeGood CH g).allocatedGoods.card + 1 = CH.allocatedGoods.card := hCH'card
  have hlt_card : DH.allocatedGoods.card < CH.allocatedGoods.card := by omega
  have hex_g0 : ∃ g₀ : Fin m, g₀ ∈ CH.allocatedGoods ∧ g₀ ∉ DH.allocatedGoods := by
    by_contra hnot
    push Not at hnot
    exact not_le_of_gt hlt_card (Finset.card_le_card fun x hx => hnot x hx)
  obtain ⟨g₀, hg₀CH, hg₀nDH⟩ := hex_g0
  obtain ⟨a, haCH⟩ := BundleAllocation.mem_allocatedGoods.1 hg₀CH
  have hwa : W.weight a g₀ = p := isHeavyOnly_iff.1 hCHH a g₀ haCH
  let DH_plus := DH.giveGood a g₀ hg₀nDH
  have hDHpH : IsHeavyOnly W p DH_plus := by
    rw [isHeavyOnly_iff]; intro i x hx
    by_cases hi : i = a
    · subst i; rw [BundleAllocation.giveGood_bundle_self, Finset.mem_insert] at hx
      exact hx.elim (fun h => h ▸ hwa) (isHeavyOnly_iff.1 hDHH a x)
    · rw [BundleAllocation.giveGood_bundle_of_ne DH g₀ hg₀nDH hi] at hx
      exact isHeavyOnly_iff.1 hDHH i x hx
  have hDHp_card : DH_plus.allocatedGoods.card = CH.allocatedGoods.card := by
    have hgoods : DH_plus.allocatedGoods = insert g₀ DH.allocatedGoods := by
      ext x; simp only [BundleAllocation.mem_allocatedGoods, Finset.mem_insert, DH_plus]
      constructor
      · rintro ⟨i, hi⟩
        by_cases hia : i = a
        · subst i; rw [BundleAllocation.giveGood_bundle_self, Finset.mem_insert] at hi
          exact hi.imp_right fun h => ⟨a, h⟩
        · rw [BundleAllocation.giveGood_bundle_of_ne DH g₀ hg₀nDH hia] at hi
          exact Or.inr ⟨i, hi⟩
      · rintro (rfl | ⟨i, hi⟩)
        · exact ⟨a, by simp⟩
        · refine ⟨i, ?_⟩
          by_cases hia : i = a
          · subst i; rw [BundleAllocation.giveGood_bundle_self]; exact Finset.mem_insert_of_mem hi
          · rw [BundleAllocation.giveGood_bundle_of_ne DH g₀ hg₀nDH hia]; exact hi
    rw [hgoods, Finset.card_insert_of_notMem hg₀nDH]; omega
  set c := heavyProfile W p CH
  set c' := heavyProfile W p CH'
  set d := heavyProfile W p DH
  set M := (CH.bundle i_max).card
  have hMpos : 0 < M := Finset.card_pos.2 ⟨g, hg⟩
  have hclen : c.length = n := heavyProfile_length W p CH
  have hc'len : c'.length = n := heavyProfile_length W p CH'
  have hdlen : d.length = n := heavyProfile_length W p DH
  have hc_sorted : c.Pairwise (· ≤ ·) := by
    rw [show c = sortedVec (heavyDegree W p CH) from heavyProfile_eq_sortedVec W p CH]
    exact sortedVec_pairwise _
  have hd_sorted : d.Pairwise (· ≤ ·) := by
    rw [show d = sortedVec (heavyDegree W p DH) from heavyProfile_eq_sortedVec W p DH]
    exact sortedVec_pairwise _
  have hc_perm : c.Perm ((List.finRange n).map fun i => (CH.bundle i).card) := by
    have h1 := sortedVec_perm (heavyDegree W p CH)
    have h2 : heavyDegree W p CH = fun i => (CH.bundle i).card :=
      funext (heavyDegree_of_isHeavyOnly hCHH)
    rwa [← heavyProfile_eq_sortedVec, h2] at h1
  have hc'_perm : c'.Perm ((List.finRange n).map fun i => (CH'.bundle i).card) := by
    have h1 := sortedVec_perm (heavyDegree W p CH')
    have h2 : heavyDegree W p CH' = fun i => (CH'.bundle i).card :=
      funext (heavyDegree_of_isHeavyOnly hCH'H)
    rwa [← heavyProfile_eq_sortedVec, h2] at h1
  have hc_le_M : ∀ r (hr : r < c.length), c[r]'hr ≤ M := by
    intro r hr
    have hmem : c[r]'hr ∈ (List.finRange n).map fun i => (CH.bundle i).card :=
      hc_perm.subset (List.getElem_mem hr)
    obtain ⟨j, _, hj⟩ := List.mem_map.1 hmem
    exact hj ▸ hmax j
  have hM_in_c : M ∈ c :=
    hc_perm.symm.subset (List.mem_map.2 ⟨i_max, List.mem_finRange i_max, rfl⟩)
  obtain ⟨rM, hrM, hcrM⟩ := List.mem_iff_getElem.1 hM_in_c
  have hexM : ∃ r, ∃ hr : r < c.length, c[r]'hr = M := ⟨rM, hrM, hcrM⟩
  let t := Nat.find hexM
  have ht_spec : ∃ ht : t < c.length, c[t]'ht = M := Nat.find_spec hexM
  obtain ⟨ht_lt, hct_eq⟩ := ht_spec
  have ht_min : ∀ r (hr : r < t), c[r]'(by omega) < M := by
    intro r hr
    have hne : c[r]'(by omega) ≠ M := fun heq => Nat.find_min hexM hr ⟨by omega, heq⟩
    exact lt_of_le_of_ne (hc_le_M r (by omega)) hne
  have hc_ge_t : ∀ r (hr : r < c.length), t ≤ r → c[r]'hr = M := by
    intro r hr htr
    rcases eq_or_lt_of_le htr with rfl | hlt
    · exact hct_eq
    · have h1 := List.pairwise_iff_getElem.1 hc_sorted t r ht_lt hr hlt
      have h2 := hc_le_M r hr
      omega
  have hc'_eq_set : c' = c.set t (M - 1) := by
    have hset_sorted : (c.set t (M - 1)).Pairwise (· ≤ ·) := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      rw [List.length_set] at ha hb
      rw [List.getElem_set, List.getElem_set]
      split_ifs with hat hbt hbt
      · omega
      · have := hc_ge_t b hb (by omega); omega
      · have := ht_min a (by omega); omega
      · exact List.pairwise_iff_getElem.1 hc_sorted a b ha hb hab
    have hset_perm : c'.Perm (c.set t (M - 1)) := by
      rw [List.perm_iff_count]
      intro x
      rw [hc'_perm.count_eq x, List.count_set ht_lt]
      have hct_count : c.count x = ((List.finRange n).map fun i => (CH.bundle i).card).count x :=
        hc_perm.count_eq x
      rw [hct_count]
      have hcard_map (f : Fin n → ℕ) :
          ((List.finRange n).map f).count x =
            (Finset.univ.filter fun i : Fin n => f i = x).card := by
        rw [List.count_eq_length_filter, List.filter_map, List.length_map,
          ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
        congr 1; ext i; simp [beq_iff_eq]
      rw [hcard_map, hcard_map, hct_eq]
      have hi_c' : (CH'.bundle i_max).card = M - 1 := by
        rw [removeGood_bundle,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hg), Finset.card_singleton]
      have hother_c' (i : Fin n) (hi : i ≠ i_max) : (CH'.bundle i).card = (CH.bundle i).card := by
        have hnot : g ∉ CH.bundle i := fun h => hi (CH.eq_of_mem_bundle h hg)
        rw [removeGood_bundle, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnot]
      have hsplit (f : Fin n → ℕ) :
          (Finset.univ.filter fun i : Fin n => f i = x).card =
            ((Finset.univ.erase i_max).filter fun i => f i = x).card +
              (if f i_max = x then 1 else 0) := by
        have h1 : Finset.univ = insert i_max (Finset.univ.erase i_max) :=
          (Finset.insert_erase (Finset.mem_univ i_max)).symm
        conv_lhs => rw [h1, Finset.filter_insert]
        by_cases hfx : f i_max = x
        · rw [ite_eq_left hfx, ite_eq_left hfx, Finset.card_insert_of_notMem (by simp)]
        · rw [ite_eq_right hfx, ite_eq_right hfx, add_zero]
      rw [hsplit, hsplit, Finset.filter_congr fun i hi => by
          rw [hother_c' i (Finset.mem_erase.1 hi).1]]
      rw [hi_c', show (CH.bundle i_max).card = M from rfl]
      simp only [beq_iff_eq]
      by_cases hxM : M = x <;> by_cases hxM1 : M - 1 = x <;> simp_all
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) (by
      rw [show c' = sortedVec (heavyDegree W p CH') from heavyProfile_eq_sortedVec W p CH']
      exact sortedVec_pairwise _) hset_sorted hset_perm
  have hc'_get (j : ℕ) (hj : j < c'.length) :
      c'[j]'hj = if t = j then M - 1 else c[j]'(by omega) := by
    simp only [hc'_eq_set, List.getElem_set]
  obtain ⟨_, idx, hidx1, hidx2, hprev, hlt_idx⟩ := lexGt_iff_exists_first_diff.1 hgt
  by_cases hidx_t : idx < t
  · have hd_gt_c : LexGt d c := by
      refine lexGt_iff_exists_first_diff.2
        ⟨hdlen.trans hclen.symm, idx, hidx1, by omega, fun j hj1 hj2 hjk => ?_, ?_⟩
      · have h1 := hprev j hj1 (by omega) hjk
        rw [hc'_get j (by omega), ite_eq_right (by omega)] at h1
        exact h1
      · rw [hc'_get idx hidx2, ite_eq_right (by omega)] at hlt_idx
        exact hlt_idx
    have hDHp_gt_d : LexGt (heavyProfile W p DH_plus) d := by
      rw [heavyProfile_eq_sortedVec, show d = sortedVec (heavyDegree W p DH) from
        heavyProfile_eq_sortedVec W p DH]
      refine lexGt_sortedVec_of_le_of_lt (fun k => ?_) ⟨a, ?_⟩
      · rw [heavyDegree_of_isHeavyOnly hDHH, heavyDegree_of_isHeavyOnly hDHpH]
        by_cases hka : k = a
        · subst k
          have hga : g₀ ∉ DH.bundle a := fun h =>
            hg₀nDH (BundleAllocation.mem_allocatedGoods.2 ⟨a, h⟩)
          rw [BundleAllocation.giveGood_bundle_self, Finset.card_insert_of_notMem hga]; omega
        · rw [BundleAllocation.giveGood_bundle_of_ne DH g₀ hg₀nDH hka]
      · rw [heavyDegree_of_isHeavyOnly hDHH, heavyDegree_of_isHeavyOnly hDHpH]
        have hga : g₀ ∉ DH.bundle a := fun h =>
          hg₀nDH (BundleAllocation.mem_allocatedGoods.2 ⟨a, h⟩)
        rw [BundleAllocation.giveGood_bundle_self, Finset.card_insert_of_notMem hga]; omega
    exact hCHlex DH_plus hDHpH hDHp_card (hDHp_gt_d.trans hd_gt_c)
  · have hsum_eq : d.sum = c'.sum := by
      have hsum_alloc (X : BundleAllocation n m) (hX : IsHeavyOnly W p X) :
          (heavyProfile W p X).sum = X.allocatedGoods.card := by
        have hp := sortedVec_perm (heavyDegree W p X)
        rw [← heavyProfile_eq_sortedVec] at hp
        rw [hp.sum_eq, ← Fin.sum_univ_def]
        simp_rw [heavyDegree_of_isHeavyOnly hX]
        exact (card_allocatedGoods_eq_sum_card X).symm
      rw [hsum_alloc DH hDHH, hsum_alloc CH' hCH'H, hDHcard]
    have hsum_d : d.sum = ∑ r : Fin n, d[r.1]'(by omega) := by
      rw [Fin.sum_univ_def]
      congr 1
      apply List.ext_getElem (by simp [hdlen])
      intro r hr1 hr2; simp
    have hsum_c' : c'.sum = ∑ r : Fin n, c'[r.1]'(by omega) := by
      rw [Fin.sum_univ_def]
      congr 1
      apply List.ext_getElem (by simp [hc'len])
      intro r hr1 hr2; simp
    have hle_all : ∀ r : Fin n, c'[r.1]'(by omega) ≤ d[r.1]'(by omega) := fun r => by
      by_cases hr_lt : r.1 < idx
      · exact (hprev r.1 (by omega) (by omega) hr_lt).ge
      · by_cases hr_eq : r.1 = idx
        · subst hr_eq; exact hlt_idx.le
        · have hidx_lt_r : idx < r.1 := by omega
          have hd_mono :=
            List.pairwise_iff_getElem.1 hd_sorted idx r.1 (by omega) (by omega) hidx_lt_r
          have hc'_r : c'[r.1]'(by omega) = M := by
            rw [hc'_get r.1 (by omega), ite_eq_right (by omega)]
            exact hc_ge_t r.1 (by omega) (by omega)
          have hc'_idx : M - 1 ≤ c'[idx]'(by omega) := by
            rw [hc'_get idx (by omega)]
            split_ifs with hit
            · exact le_rfl
            · rw [hc_ge_t idx (by omega) (by omega)]; omega
          omega
    have hlt_sum : ∑ r : Fin n, c'[r.1]'(by omega) < ∑ r : Fin n, d[r.1]'(by omega) :=
      Finset.sum_lt_sum (fun r _ => hle_all r) ⟨⟨idx, by omega⟩, Finset.mem_univ _, hlt_idx⟩
    rw [← hsum_c', ← hsum_d] at hlt_sum
    omega

/-- **Corollary 3** (`\label{subset}`, `main.tex:654-656`): If `A` and `B` are leximax among
heavy-only allocations of their respective cardinalities and `|A| ≤ |B|`, then the sorted heavy
degree profile of `A` is componentwise `≤` that of `B`. -/
theorem corollary_3_leximax_heavy_monotone {W : AdditiveValuation n m R} {p : R}
    {A B : BundleAllocation n m}
    (hA : IsLeximaxHeavyOfCard W p A) (hB : IsLeximaxHeavyOfCard W p B)
    (hcard : A.allocatedGoods.card ≤ B.allocatedGoods.card) :
    ∀ (i : ℕ) (hi : i < n),
      (heavyProfile W p A)[i]'(by rw [heavyProfile_length]; exact hi) ≤
        (heavyProfile W p B)[i]'(by rw [heavyProfile_length]; exact hi) := by
  suffices h : ∀ (d : ℕ) (B : BundleAllocation n m),
      IsLeximaxHeavyOfCard W p B →
      B.allocatedGoods.card = A.allocatedGoods.card + d →
      ∀ (i : ℕ) (hi : i < n),
        (heavyProfile W p A)[i]'(by rw [heavyProfile_length]; exact hi) ≤
          (heavyProfile W p B)[i]'(by rw [heavyProfile_length]; exact hi) by
    exact h (B.allocatedGoods.card - A.allocatedGoods.card) B hB (by omega)
  intro d
  induction d with
  | zero =>
    intro B hB hBeq i hi
    have hprof := heavyProfile_eq_of_isLeximaxHeavyOfCard hA hB (by omega)
    simp [hprof]
  | succ d ih =>
    intro B hB hBeq i hi
    have hBpos : 0 < B.allocatedGoods.card := by omega
    have hBH := (isLeximaxHeavyOfCard_iff.1 hB).1
    have hn : 0 < n := Nat.zero_lt_of_lt hi
    obtain ⟨i_max, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun j => (B.bundle j).card) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hi_pos : 0 < (B.bundle i_max).card := by
      by_contra h0
      have hall0 : ∀ j : Fin n, (B.bundle j).card = 0 := fun j =>
        Nat.le_zero.1 ((hmax j (Finset.mem_univ j)).trans (by omega))
      rw [card_allocatedGoods_eq_sum_card] at hBpos
      simp [hall0] at hBpos
    obtain ⟨g, hg⟩ := Finset.card_pos.1 hi_pos
    obtain ⟨hB'lex, hB'card⟩ := lemma_5_remove_max_heavy_leximax hB
      (fun j => hmax j (Finset.mem_univ j)) hg
    let B' := removeGood B g
    have hB'card' : B'.allocatedGoods.card + 1 = B.allocatedGoods.card := hB'card
    have hstep : (heavyProfile W p B')[i]'(by rw [heavyProfile_length]; exact hi) ≤
        (heavyProfile W p B)[i]'(by rw [heavyProfile_length]; exact hi) := by
      have hB'H := (isLeximaxHeavyOfCard_iff.1 hB'lex).1
      have hle_deg : ∀ j : Fin n, heavyDegree W p B' j ≤ heavyDegree W p B j := fun j => by
        rw [heavyDegree_of_isHeavyOnly hB'H, heavyDegree_of_isHeavyOnly hBH, removeGood_bundle]
        exact Finset.card_le_card Finset.sdiff_subset
      by_contra hgt
      set x := (heavyProfile W p B')[i]'(by rw [heavyProfile_length]; exact hi)
      have hx_gt : (heavyProfile W p B)[i]'(by rw [heavyProfile_length]; exact hi) < x :=
        Nat.lt_of_not_ge hgt
      have hcount_B : i + 1 ≤ ((heavyProfile W p B).filter fun y => decide (y < x)).length := by
        have hlenB : (heavyProfile W p B).length = n := heavyProfile_length W p B
        have htake : ((heavyProfile W p B).take (i + 1)).length = i + 1 := by simp [hlenB]; omega
        have hsub : ∀ r (hr : r < ((heavyProfile W p B).take (i + 1)).length),
            decide (((heavyProfile W p B).take (i + 1))[r]'hr < x) = true := by
          intro r hr
          rw [List.getElem_take]
          have hle_r : (heavyProfile W p B)[r]'(by omega) ≤
              (heavyProfile W p B)[i]'(by omega) := by
            simp_rw [heavyProfile_eq_sortedVec]
            exact sortedVec_mono (heavyDegree W p B) (by rw [sortedVec_length]; omega)
              (by rw [sortedVec_length]; omega) (by omega)
          exact decide_eq_true (hle_r.trans_lt hx_gt)
        have hfilt_take : ((heavyProfile W p B).take (i + 1)).filter (fun y => decide (y < x)) =
            (heavyProfile W p B).take (i + 1) := by
          rw [List.filter_eq_self]
          intro y hy
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hy
          exact hsub r hr
        have hprefix : (heavyProfile W p B).take (i + 1) <+: heavyProfile W p B :=
          List.take_prefix _ _
        have hsublist := hprefix.sublist.filter (fun y => decide (y < x))
        rw [hfilt_take] at hsublist
        exact htake ▸ hsublist.length_le
      have hcount_B' : ((heavyProfile W p B').filter fun y => decide (y < x)).length ≤ i := by
        have hlenB' : (heavyProfile W p B').length = n := heavyProfile_length W p B'
        have hsplit : heavyProfile W p B' =
            (heavyProfile W p B').take i ++ (heavyProfile W p B').drop i :=
          (List.take_append_drop i _).symm
        rw [hsplit, List.filter_append, List.length_append]
        have hdrop0 : ((heavyProfile W p B').drop i).filter (fun y => decide (y < x)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hy
          rw [List.getElem_drop]
          have hr' : i + r < (heavyProfile W p B').length := by
            rw [List.length_drop] at hr; omega
          have hge_r : x ≤ (heavyProfile W p B')[i + r]'hr' := by
            simp_rw [x, heavyProfile_eq_sortedVec]
            exact sortedVec_mono (heavyDegree W p B') (by rw [sortedVec_length]; omega)
              (by rw [sortedVec_length]; omega) (by omega)
          simp [Nat.not_lt.2 hge_r]
        rw [hdrop0, List.length_nil, add_zero]
        exact (List.length_filter_le _ _).trans (by simp [hlenB'])
      have hperm_cnt (X : BundleAllocation n m) :
          ((heavyProfile W p X).filter fun y => decide (y < x)).length =
            (Finset.univ.filter fun j : Fin n => heavyDegree W p X j < x).card := by
        have hp := (sortedVec_perm (heavyDegree W p X)).filter (fun y => decide (y < x))
        rw [← heavyProfile_eq_sortedVec] at hp
        rw [hp.length_eq, List.filter_map, List.length_map,
          ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
        congr 1; ext j; simp
      rw [hperm_cnt B] at hcount_B
      rw [hperm_cnt B'] at hcount_B'
      have hmono_card :
          (Finset.univ.filter fun j : Fin n => heavyDegree W p B j < x).card ≤
            (Finset.univ.filter fun j : Fin n => heavyDegree W p B' j < x).card :=
        Finset.card_le_card fun j hj => Finset.mem_filter.2
          ⟨Finset.mem_univ j, (hle_deg j).trans_lt (Finset.mem_filter.1 hj).2⟩
      omega
    exact (ih B' hB'lex (by omega) i hi).trans hstep

end LeximaxRemoval

/-! ### Algorithm 2 (`TwoValueMaxNSW`, `main.tex:675-704`) -/

section TwoValueAlgorithm

variable {n m : ℕ}

/-- Deterministic minimum-utility agent: the largest index in `Fin n` attaining `minUtility W A hn`.
-/
def minUtilityAgent (W : AdditiveValuation n m ℤ) (A : BundleAllocation n m) (hn : 0 < n) : Fin n :=
  ((List.finRange n).reverse.find? fun i =>
    decide (W.bundleVal i (A.bundle i) = minUtility W A hn)).getD ⟨0, hn⟩

theorem minUtilityAgent_spec (W : AdditiveValuation n m ℤ) (A : BundleAllocation n m) (hn : 0 < n) :
    W.bundleVal (minUtilityAgent W A hn) (A.bundle (minUtilityAgent W A hn)) =
      minUtility W A hn := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_minUtility W A hn
  have hne : ((List.finRange n).reverse.find? fun i =>
      decide (W.bundleVal i (A.bundle i) = minUtility W A hn)) ≠ none := by
    intro hnone
    have h1 := List.find?_eq_none.1 hnone i₀ (List.mem_reverse.2 (List.mem_finRange i₀))
    exact h1 (decide_eq_true hi₀)
  cases hf : ((List.finRange n).reverse.find? fun i =>
      decide (W.bundleVal i (A.bundle i) = minUtility W A hn)) with
  | none => exact absurd hf hne
  | some k =>
    have hEq : minUtilityAgent W A hn = k := by simp [minUtilityAgent, hf]
    rw [hEq]
    have hdec := List.find?_some hf
    exact of_decide_eq_true hdec

/-- Phase 1 of Algorithm 2 (`main.tex:681-684`): heavy-only allocation maximizing NSW. -/
def phase1Alloc (W : AdditiveValuation n m ℤ) (p : ℤ) : BundleAllocation n m :=
  binaryMaxNSW W p

/-- Single greedy light-good step of Phase 2 (`main.tex:687-691`). -/
def phase2Step (W : AdditiveValuation n m ℤ) (hn : 0 < n)
    (A : BundleAllocation n m) (g : Fin m) : BundleAllocation n m :=
  if h : g ∉ A.allocatedGoods then A.giveGood (minUtilityAgent W A hn) g h else A

/-- Phase 2 of Algorithm 2 (`main.tex:686-691`): greedily allocate all remaining goods to
minimum-utility agents. -/
def phase2Alloc (W : AdditiveValuation n m ℤ) (p : ℤ) (hn : 0 < n) : BundleAllocation n m :=
  (List.finRange m).foldl (phase2Step W hn) (phase1Alloc W p)

/-- Agent ordering `σ` fixed at the beginning of Phase 3 (`main.tex:720`) such that
`u_{σ 0}(A₂) ≤ u_{σ 1}(A₂) ≤ ... ≤ u_{σ(n-1)}(A₂)`. -/
def phase3Order (W : AdditiveValuation n m ℤ) (p : ℤ) (hn : 0 < n) : Equiv.Perm (Fin n) :=
  Tuple.sort fun i : Fin n => W.bundleVal i ((phase2Alloc W p hn).bundle i)

theorem phase3Order_monotone (W : AdditiveValuation n m ℤ) (p : ℤ) (hn : 0 < n) :
    Monotone fun idx : Fin n =>
      W.bundleVal (phase3Order W p hn idx)
        ((phase2Alloc W p hn).bundle (phase3Order W p hn idx)) :=
  Tuple.monotone_sort fun i : Fin n => W.bundleVal i ((phase2Alloc W p hn).bundle i)

/-- Maximum index `k : Fin n` with `u_{σ k}(A) = u_{σ 0}(A)` (line 16 of Algorithm 2). -/
def maxMinIdx (W : AdditiveValuation n m ℤ) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (A : BundleAllocation n m) : Fin n :=
  ((List.finRange n).reverse.find? fun idx =>
    decide (W.bundleVal (σ idx) (A.bundle (σ idx)) =
      W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)))).getD ⟨0, hn⟩

/-- Minimum index `t : Fin n` with `u_{σ t}(A) = u_{σ(n-1)}(A)` (line 17 of Algorithm 2). -/
def minMaxIdx (W : AdditiveValuation n m ℤ) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (A : BundleAllocation n m) : Fin n :=
  ((List.finRange n).find? fun idx =>
    decide (W.bundleVal (σ idx) (A.bundle (σ idx)) =
      W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)))).getD
    ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- Single iteration of Phase 3 (`main.tex:695-701`) using fixed ordering `σ`. -/
def phase3Step (W : AdditiveValuation n m ℤ) (p : ℤ) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (A : BundleAllocation n m) : BundleAllocation n m :=
  let u0 := W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩))
  let uMax := W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))
  if p * u0 + p < uMax then
    let k := maxMinIdx W hn σ A
    let t := minMaxIdx W hn σ A
    match (List.finRange m).find? fun g => decide (g ∈ A.bundle (σ t)) with
    | some g => if h : g ∈ A.bundle (σ t) then A.transferGood (σ t) (σ k) g h else A
    | none => A
  else A

/-- State after `r` iterations of Phase 3 of Algorithm 2. -/
def phase3State (W : AdditiveValuation n m ℤ) (p : ℤ) (hn : 0 < n) (r : ℕ) :
    BundleAllocation n m :=
  (phase3Step W p hn (phase3Order W p hn))^[r] (phase2Alloc W p hn)

/-- **Algorithm 2 (`TwoValueMaxNSW`, `main.tex:675-704`)**: three-phase exact polynomial-time
algorithm computing an MNW-maximizing allocation for integral 2-value instances `(1, p)`. -/
def twoValueMaxNSW (W : AdditiveValuation n m ℤ) (p : ℤ) (hn : 0 < n) :
    BundleAllocation n m :=
  phase3State W p hn m

theorem phase1Alloc_eq_binaryMaxNSW (W : AdditiveValuation n m ℤ) (p : ℤ) :
    phase1Alloc W p = binaryMaxNSW W p := by rfl

theorem phase3State_zero (W : AdditiveValuation n m ℤ) (p : ℤ) (hn : 0 < n) :
    phase3State W p hn 0 = phase2Alloc W p hn := by rfl

theorem phase3State_succ (W : AdditiveValuation n m ℤ) (p : ℤ) (hn : 0 < n) (r : ℕ) :
    phase3State W p hn (r + 1) =
      phase3Step W p hn (phase3Order W p hn) (phase3State W p hn r) := by
  simp [phase3State, Function.iterate_succ_apply']

theorem twoValueMaxNSW_eq_phase3State (W : AdditiveValuation n m ℤ) (p : ℤ) (hn : 0 < n) :
    twoValueMaxNSW W p hn = phase3State W p hn m := by rfl

theorem maxMinIdx_spec (W : AdditiveValuation n m ℤ) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (A : BundleAllocation n m) :
    W.bundleVal (σ (maxMinIdx W hn σ A)) (A.bundle (σ (maxMinIdx W hn σ A))) =
      W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) ∧
    ∀ idx : Fin n,
      W.bundleVal (σ idx) (A.bundle (σ idx)) =
        W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) →
      idx ≤ maxMinIdx W hn σ A := by
  let pred : Fin n → Bool := fun idx =>
    decide (W.bundleVal (σ idx) (A.bundle (σ idx)) =
      W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)))
  have hne : (List.finRange n).reverse.find? pred ≠ none := by
    intro hnone
    exact List.find?_eq_none.1 hnone ⟨0, hn⟩
      (List.mem_reverse.2 (List.mem_finRange _)) (decide_eq_true rfl)
  cases hf : (List.finRange n).reverse.find? pred with
  | none => exact absurd hf hne
  | some k =>
    have hEq : maxMinIdx W hn σ A = k := by simp [maxMinIdx, pred, hf]
    rw [hEq]
    have hdec := List.find?_some hf
    refine ⟨of_decide_eq_true hdec, fun idx hidx => ?_⟩
    by_contra hlt
    have hk_lt : k.1 < idx.1 := by omega
    obtain ⟨_, l1, l2, hsplit, hnone1⟩ := List.find?_eq_some_iff_append.1 hf
    have hidx_mem : idx ∈ l1 ++ k :: l2 := hsplit ▸ List.mem_reverse.2 (List.mem_finRange idx)
    rcases List.mem_append.1 hidx_mem with h1 | h2
    · have hf1 := hnone1 idx h1
      simp [pred, hidx] at hf1
    · rcases List.mem_cons.1 h2 with rfl | h2'
      · omega
      · have hpw : (List.finRange n).reverse.Pairwise (· > ·) := by
          rw [List.pairwise_reverse]
          exact List.pairwise_lt_finRange n
        rw [hsplit] at hpw
        have hpw2 := (List.pairwise_append.1 hpw).2.1
        have hgt := (List.pairwise_cons.1 hpw2).1 idx h2'
        exact not_lt_of_gt hgt hk_lt

theorem minMaxIdx_spec (W : AdditiveValuation n m ℤ) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (A : BundleAllocation n m) :
    W.bundleVal (σ (minMaxIdx W hn σ A)) (A.bundle (σ (minMaxIdx W hn σ A))) =
      W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) ∧
    ∀ idx : Fin n,
      W.bundleVal (σ idx) (A.bundle (σ idx)) =
        W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
          (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) →
      minMaxIdx W hn σ A ≤ idx := by
  let pred : Fin n → Bool := fun idx =>
    decide (W.bundleVal (σ idx) (A.bundle (σ idx)) =
      W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)))
  have hne : (List.finRange n).find? pred ≠ none := by
    intro hnone
    exact List.find?_eq_none.1 hnone ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      (List.mem_finRange _) (decide_eq_true rfl)
  cases hf : (List.finRange n).find? pred with
  | none => exact absurd hf hne
  | some t =>
    have hEq : minMaxIdx W hn σ A = t := by simp [minMaxIdx, pred, hf]
    rw [hEq]
    have hdec := List.find?_some hf
    refine ⟨of_decide_eq_true hdec, fun idx hidx => ?_⟩
    by_contra hlt
    have hidx_lt : idx.1 < t.1 := by omega
    obtain ⟨_, l1, l2, hsplit, hnone1⟩ := List.find?_eq_some_iff_append.1 hf
    have hidx_mem : idx ∈ l1 ++ t :: l2 := hsplit ▸ List.mem_finRange idx
    rcases List.mem_append.1 hidx_mem with h1 | h2
    · have hf1 := hnone1 idx h1
      simp [pred, hidx] at hf1
    · rcases List.mem_cons.1 h2 with rfl | h2'
      · omega
      · have hpw : (List.finRange n).Pairwise (· < ·) := List.pairwise_lt_finRange n
        rw [hsplit] at hpw
        have hpw2 := (List.pairwise_append.1 hpw).2.1
        have hlt' := (List.pairwise_cons.1 hpw2).1 idx h2'
        exact not_lt_of_gt hlt' hidx_lt

/-- Phase 2 completes the allocation with only globally light goods (`W.weight i g = 1`),
preserving `heavyPart = phase1Alloc`, and satisfies the `oneStep` invariant (`u_i ≤ min + 1`
whenever agent `i` has a light good). -/
theorem phase2Alloc_spec {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hn : 0 < n) :
    (phase2Alloc W p hn).IsComplete ∧
      heavyPart W p (phase2Alloc W p hn) = phase1Alloc W p ∧
      (∀ i : Fin n, (lightBundle W p (phase2Alloc W p hn) i).Nonempty →
        W.bundleVal i ((phase2Alloc W p hn).bundle i) ≤
          minUtility W (phase2Alloc W p hn) hn + 1) := by
  have hP1 := binaryMaxNSW_spec W p
  have hstep : ∀ (gs : List (Fin m)) (A : BundleAllocation n m),
      heavyPart W p A = phase1Alloc W p →
      (∀ i : Fin n, (lightBundle W p A i).Nonempty →
        W.bundleVal i (A.bundle i) ≤ minUtility W A hn + 1) →
      let B := gs.foldl (phase2Step W hn) A
      heavyPart W p B = phase1Alloc W p ∧
      (∀ g ∈ gs, g ∈ B.allocatedGoods) ∧
      (∀ g ∈ A.allocatedGoods, g ∈ B.allocatedGoods) ∧
      (∀ i : Fin n, (lightBundle W p B i).Nonempty →
        W.bundleVal i (B.bundle i) ≤ minUtility W B hn + 1) := by
    intro gs
    induction gs with
    | nil =>
      intro A hH hwf
      exact ⟨hH, fun _ h => by simp at h, fun _ h => h, hwf⟩
    | cons g rest ih =>
      intro A hH hwf
      simp only [List.foldl_cons]
      have h1 : heavyPart W p (phase2Step W hn A g) = phase1Alloc W p ∧
          g ∈ (phase2Step W hn A g).allocatedGoods ∧
          (∀ x ∈ A.allocatedGoods, x ∈ (phase2Step W hn A g).allocatedGoods) ∧
          (∀ i : Fin n, (lightBundle W p (phase2Step W hn A g) i).Nonempty →
            W.bundleVal i ((phase2Step W hn A g).bundle i) ≤
              minUtility W (phase2Step W hn A g) hn + 1) := by
        by_cases hg : g ∈ A.allocatedGoods
        · have hEq : phase2Step W hn A g = A := dite_eq_right (not_not.2 hg)
          rw [hEq]; exact ⟨hH, hg, fun _ h => h, hwf⟩
        · have hEq : phase2Step W hn A g = A.giveGood (minUtilityAgent W A hn) g hg :=
            dite_eq_left hg
          rw [hEq]
          set k := minUtilityAgent W A hn
          have hk_min : W.bundleVal k (A.bundle k) = minUtility W A hn :=
            minUtilityAgent_spec W A hn
          have hg_light_all : ∀ i : Fin n, W.weight i g ≠ p := fun i hi =>
            hg (by
              have hgP1 : g ∈ (phase1Alloc W p).allocatedGoods := hP1.2.1 g ⟨i, hi⟩
              rw [← hH] at hgP1
              obtain ⟨j, hj⟩ := BundleAllocation.mem_allocatedGoods.1 hgP1
              exact BundleAllocation.mem_allocatedGoods.2 ⟨j, (mem_heavyPart_bundle.1 hj).1⟩)
          have hwg1 : W.weight k g = 1 :=
            (isTwoValueValuation_iff.1 h2v k g).resolve_right (hg_light_all k)
          have hH' : heavyPart W p (A.giveGood k g hg) = phase1Alloc W p := by
            rw [← hH]; ext i x; simp only [mem_heavyPart_bundle]
            by_cases hik : i = k
            · subst i
              rw [BundleAllocation.giveGood_bundle_self, Finset.mem_insert]
              exact ⟨fun ⟨hx, hw⟩ => ⟨hx.resolve_left (fun h => hg_light_all k (h ▸ hw)), hw⟩,
                fun ⟨hx, hw⟩ => ⟨Or.inr hx, hw⟩⟩
            · rw [BundleAllocation.giveGood_bundle_of_ne A g hg hik]
          have hg_in : g ∈ (A.giveGood k g hg).allocatedGoods :=
            BundleAllocation.mem_allocatedGoods.2 ⟨k, by simp⟩
          have hsub : ∀ x ∈ A.allocatedGoods, x ∈ (A.giveGood k g hg).allocatedGoods := by
            intro x hx
            obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hx
            refine BundleAllocation.mem_allocatedGoods.2 ⟨i, ?_⟩
            by_cases hik : i = k
            · subst i; rw [BundleAllocation.giveGood_bundle_self]; exact Finset.mem_insert_of_mem hi
            · rw [BundleAllocation.giveGood_bundle_of_ne A g hg hik]; exact hi
          have hmin_mono : minUtility W A hn ≤ minUtility W (A.giveGood k g hg) hn := by
            obtain ⟨i, hi⟩ := exists_eq_minUtility W (A.giveGood k g hg) hn
            rw [← hi]
            by_cases hik : i = k
            · subst i
              have hgk : g ∉ A.bundle k := fun h =>
                hg (BundleAllocation.mem_allocatedGoods.2 ⟨k, h⟩)
              rw [BundleAllocation.giveGood_bundle_self, W.bundleVal_insert hgk, hwg1]
              have := minUtility_le W A hn k; linarith
            · rw [BundleAllocation.giveGood_bundle_of_ne A g hg hik]
              exact minUtility_le W A hn i
          have hwf' : ∀ i : Fin n, (lightBundle W p (A.giveGood k g hg) i).Nonempty →
              W.bundleVal i ((A.giveGood k g hg).bundle i) ≤
                minUtility W (A.giveGood k g hg) hn + 1 := by
            intro i hi
            by_cases hik : i = k
            · subst i
              have hgk : g ∉ A.bundle k := fun h =>
                hg (BundleAllocation.mem_allocatedGoods.2 ⟨k, h⟩)
              rw [BundleAllocation.giveGood_bundle_self, W.bundleVal_insert hgk, hwg1, hk_min]
              linarith
            · have hb : (A.giveGood k g hg).bundle i = A.bundle i :=
                BundleAllocation.giveGood_bundle_of_ne A g hg hik
              have hl : lightBundle W p (A.giveGood k g hg) i = lightBundle W p A i := by
                ext x; simp [mem_lightBundle, hb]
              rw [hb]
              exact (hwf i (hl ▸ hi)).trans (by linarith)
          exact ⟨hH', hg_in, hsub, hwf'⟩
      obtain ⟨hH1, hg1, hsub1, hwf1⟩ := h1
      obtain ⟨hH2, hrest2, hsub2, hwf2⟩ := ih (phase2Step W hn A g) hH1 hwf1
      refine ⟨hH2, fun x hx => ?_, fun x hx => hsub2 x (hsub1 x hx), hwf2⟩
      rcases List.mem_cons.1 hx with hxg | hx'
      · exact hxg ▸ hsub2 g hg1
      · exact hrest2 x hx'
  have hP1H : heavyPart W p (phase1Alloc W p) = phase1Alloc W p := heavyPart_eq_self hP1.1
  have hP1wf : ∀ i : Fin n, (lightBundle W p (phase1Alloc W p) i).Nonempty →
      W.bundleVal i ((phase1Alloc W p).bundle i) ≤ minUtility W (phase1Alloc W p) hn + 1 := by
    intro i ⟨g, hg⟩
    exact absurd (lightBundle_eq_empty_of_isHeavyOnly hP1.1 i ▸ hg) (Finset.notMem_empty g)
  obtain ⟨hH, hall, _, hwf⟩ := hstep (List.finRange m) (phase1Alloc W p) hP1H hP1wf
  refine ⟨?_, hH, hwf⟩
  rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ]
  ext g; simp only [Finset.mem_univ, iff_true]
  exact hall g (List.mem_finRange g)

theorem phase3Step_of_cond {W : AdditiveValuation n m ℤ} {p : ℤ}
    (hp : 1 ≤ p) (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (A : BundleAllocation n m)
    (hcond : p * W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) + p <
      W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))) :
    ∃ (g : Fin m) (hg : g ∈ A.bundle (σ (minMaxIdx W hn σ A))),
      phase3Step W p hn σ A =
        A.transferGood (σ (minMaxIdx W hn σ A)) (σ (maxMinIdx W hn σ A)) g hg := by
  set k := maxMinIdx W hn σ A
  set t := minMaxIdx W hn σ A
  have ht_val : W.bundleVal (σ t) (A.bundle (σ t)) =
      W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) := (minMaxIdx_spec W hn σ A).1
  have hu0_nn : 0 ≤ W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) := W.bundleVal_nonneg _ _
  have ht_pos : 0 < W.bundleVal (σ t) (A.bundle (σ t)) := by nlinarith
  have hne_bundle : (A.bundle (σ t)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, W.bundleVal_empty] at ht_pos
    exact lt_irrefl 0 ht_pos
  obtain ⟨g₀, hg₀⟩ := hne_bundle
  have hfind_ne : ((List.finRange m).find? fun g => decide (g ∈ A.bundle (σ t))) ≠ none := by
    intro hnone
    exact List.find?_eq_none.1 hnone g₀ (List.mem_finRange g₀) (decide_eq_true hg₀)
  cases hf : (List.finRange m).find? fun g => decide (g ∈ A.bundle (σ t)) with
  | none => exact absurd hf hfind_ne
  | some g =>
    have hdec := List.find?_some hf
    have hg : g ∈ A.bundle (σ t) := of_decide_eq_true hdec
    refine ⟨g, hg, ?_⟩
    dsimp only [phase3Step]
    rw [ite_eq_left hcond]
    change (match (List.finRange m).find? fun g => decide (g ∈ A.bundle (σ t)) with
      | some g => if h : g ∈ A.bundle (σ t) then A.transferGood (σ t) (σ k) g h else A
      | none => A) = A.transferGood (σ t) (σ k) g hg
    rw [hf]
    exact dite_eq_left hg

theorem phase3Step_of_not_cond {W : AdditiveValuation n m ℤ} {p : ℤ}
    (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (A : BundleAllocation n m)
    (hcond : ¬ p * W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) + p <
      W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))) :
    phase3Step W p hn σ A = A := by
  dsimp only [phase3Step]
  exact ite_eq_right hcond

end TwoValueAlgorithm

end Papers.arxiv_2106_14816

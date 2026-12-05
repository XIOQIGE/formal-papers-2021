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

public import Papers.arxiv_2106_14816.Algorithm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Correctness of Algorithm 2 (`TwoValueMaxNSW`)

Formalizes Section 5 (`main.tex:708-824`): Lemma 6, Theorem 9, Lemma 7, Corollary 4, and
exact MNW-optimality of Algorithm 2 (`twoValueMaxNSW_isMaxNashWelfare`,
`twoValueMaxNSW_maximizes_nsw`).

## Main definitions

* `IsPhase3Step`: one valid Phase 3 reallocation step (allowing any good `g ∈ A.bundle (σ t)`).
* `Phase3Inv`: the three inductive invariants of Lemma 6 (`neatOrder`, `oneStep`, `lexmax`)
  together with completeness.

## Main results

* `phase3Step_invariants` and `lemma_6_phase3_invariants` (`\label{importantLemma}`,
  `main.tex:720-729`): all four Phase 3 invariants hold across every iteration.
* `theorem_9_oneCase` (`\label{oneCase}`, `main.tex:753-755`): at termination, `|A^H| ≤ |OPT^H|`
  for any MNW-optimal `OPT` maximizing `|OPT^H|`.
* `lemma_7_phase1_heavy_card_ge` (`\label{thisLemma}`, `main.tex:795-797`): after Phase 1,
  `|OPT^H| ≤ |A_1^H|` for every allocation `OPT`.
* `corollary_4_meetingOPT` (`\label{meetingOPT}`, `main.tex:805-807`): some Phase 3 iterate `A_r`
  shares the exact heavy part (and utility profile) of an optimal allocation `OPT`.
* `phase3_final_isMaxNashWelfare`, `twoValueMaxNSW_isMaxNashWelfare`, and
  `twoValueMaxNSW_maximizes_nsw`: Algorithm 2 outputs an exact MNW-optimal allocation maximizing
  real Nash social welfare for every integral 2-value instance (`1 ≤ p`, `0 < n`).
-/

public section

namespace Papers.arxiv_2106_14816

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Phase 3 Invariants and Lemma 6 (`importantLemma`, `main.tex:720-751`) -/

section Phase3Invariants

variable {n m : ℕ}

/-- One valid Phase 3 move under fixed agent ordering `σ` (lines 15–21 of Algorithm 2,
`main.tex:695-701`), permitting any good `g ∈ A.bundle (σ t)`. -/
def IsPhase3Step (W : AdditiveValuation n m ℤ) (p : ℤ) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (A A' : BundleAllocation n m) : Prop :=
  let u0 := W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩))
  let uMax := W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
    (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))
  if p * u0 + p < uMax then
    let k := maxMinIdx W hn σ A
    let t := minMaxIdx W hn σ A
    ∃ (g : Fin m) (hg : g ∈ A.bundle (σ t)), A' = A.transferGood (σ t) (σ k) g hg
  else A' = A

theorem isPhase3Step_of_cond {W : AdditiveValuation n m ℤ} {p : ℤ} {hn : 0 < n}
    {σ : Equiv.Perm (Fin n)} {A A' : BundleAllocation n m}
    (hcond : p * W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) + p <
      W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)))
    {g : Fin m} (hg : g ∈ A.bundle (σ (minMaxIdx W hn σ A)))
    (hEq : A' = A.transferGood (σ (minMaxIdx W hn σ A)) (σ (maxMinIdx W hn σ A)) g hg) :
    IsPhase3Step W p hn σ A A' := by
  dsimp only [IsPhase3Step]
  rw [ite_eq_left hcond]
  exact ⟨g, hg, hEq⟩

theorem isPhase3Step_of_not_cond {W : AdditiveValuation n m ℤ} {p : ℤ} {hn : 0 < n}
    {σ : Equiv.Perm (Fin n)} {A A' : BundleAllocation n m}
    (hcond : ¬ p * W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) + p <
      W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)))
    (hEq : A' = A) :
    IsPhase3Step W p hn σ A A' := by
  dsimp only [IsPhase3Step]
  rw [ite_eq_right hcond]
  exact hEq

/-- Inductive invariants maintained throughout Phase 3 (Lemma 6, `main.tex:720-729`). -/
structure Phase3Inv (W : AdditiveValuation n m ℤ) (p : ℤ) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (A : BundleAllocation n m) : Prop where
  complete : A.IsComplete
  neatOrder : Monotone fun idx : Fin n => W.bundleVal (σ idx) (A.bundle (σ idx))
  oneStep : ∀ i : Fin n, (lightBundle W p A i).Nonempty →
    W.bundleVal i (A.bundle i) ≤ W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) + 1
  lexmax : IsLeximaxHeavyOfCard W p (heavyPart W p A)

theorem minUtility_eq_first_of_monotone {W : AdditiveValuation n m ℤ} {hn : 0 < n}
    {σ : Equiv.Perm (Fin n)} {A : BundleAllocation n m}
    (hmono : Monotone fun idx : Fin n => W.bundleVal (σ idx) (A.bundle (σ idx))) :
    minUtility W A hn = W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) := by
  apply le_antisymm
  · exact minUtility_le W A hn (σ ⟨0, hn⟩)
  · obtain ⟨i, hi⟩ := exists_eq_minUtility W A hn
    rw [← hi]
    have h1 := hmono (show (⟨0, hn⟩ : Fin n) ≤ σ.symm i from Fin.le_def.2 (Nat.zero_le _))
    simpa using h1

private theorem monotone_fin_of_succ {f : Fin n → ℤ}
    (h : ∀ (i : ℕ) (hi : i + 1 < n), f ⟨i, by omega⟩ ≤ f ⟨i + 1, hi⟩) :
    Monotone f := by
  intro a b hab
  suffices ∀ d : ℕ, ∀ (a b : Fin n), b.1 = a.1 + d → f a ≤ f b from
    this (b.1 - a.1) a b (by omega)
  intro d
  induction d with
  | zero =>
    intro a b hEq
    have : a = b := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ d ih =>
    intro a b hEq
    have hlt : a.1 + d < n := by omega
    have h1 : f a ≤ f ⟨a.1 + d, hlt⟩ := ih a ⟨a.1 + d, hlt⟩ rfl
    have h2 : f ⟨a.1 + d, hlt⟩ ≤ f ⟨a.1 + d + 1, by omega⟩ := h (a.1 + d) (by omega)
    have hb : (⟨a.1 + d + 1, by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
    exact h1.trans (hb ▸ h2)

theorem isPhase3Step_phase3Step {W : AdditiveValuation n m ℤ} {p : ℤ}
    (hp : 1 ≤ p) (hn : 0 < n) {σ : Equiv.Perm (Fin n)} {A : BundleAllocation n m} :
    IsPhase3Step W p hn σ A (phase3Step W p hn σ A) := by
  dsimp only [IsPhase3Step]
  split_ifs with hcond
  · exact phase3Step_of_cond hp hn σ A hcond
  · exact phase3Step_of_not_cond hn σ A hcond

/-- Core single-step invariant theorem for Phase 3 (inductive step of Lemma 6, `main.tex:733-751`).
-/
theorem phase3Step_invariants {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p) (hn : 0 < n)
    {σ : Equiv.Perm (Fin n)} {A A' : BundleAllocation n m}
    (hinv : Phase3Inv W p hn σ A) (hstep : IsPhase3Step W p hn σ A A') :
    Phase3Inv W p hn σ A' ∧
      LeMNW W A A' ∧
      (let u0 := W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩))
       let uMax := W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
         (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))
       p * u0 + p < uMax →
         (∀ g ∈ A.bundle (σ (minMaxIdx W hn σ A)),
           W.weight (σ (minMaxIdx W hn σ A)) g = p ∧
             W.weight (σ (maxMinIdx W hn σ A)) g ≠ p) ∧
         heavyCard W p A' + 1 = heavyCard W p A ∧
         LtMNW W A A') := by
  dsimp only [IsPhase3Step] at hstep
  split_ifs at hstep with hcond
  · set u0 := W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩))
    set uMax := W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))
    set k := maxMinIdx W hn σ A
    set t := minMaxIdx W hn σ A
    obtain ⟨g, hg, rfl⟩ := hstep
    obtain ⟨hk_val, hk_max⟩ := maxMinIdx_spec W hn σ A
    obtain ⟨ht_val, ht_min⟩ := minMaxIdx_spec W hn σ A
    have hu0_nn : 0 ≤ u0 := W.bundleVal_nonneg _ _
    have hkt : k < t := by
      by_contra hge
      have h1 := hinv.neatOrder (le_of_not_gt hge)
      nlinarith
    have hσkt : σ k ≠ σ t := fun h => hkt.ne (σ.injective h)
    -- Part (d): all goods in A.bundle (σ t) are heavy for σ t and light for σ k!
    have hpart_d : ∀ x ∈ A.bundle (σ t), W.weight (σ t) x = p ∧ W.weight (σ k) x ≠ p := by
      intro x hx
      have hheavy_t : W.weight (σ t) x = p := by
        by_contra hnl
        have h1 := hinv.oneStep (σ t) ⟨x, mem_lightBundle.2 ⟨hx, hnl⟩⟩
        nlinarith
      refine ⟨hheavy_t, fun hheavy_k => ?_⟩
      -- If x is also heavy for σ k, shifting x from σ t to σ k in heavyPart W p A
      -- contradicts hinv.lexmax!
      have ht_all_heavy : lightBundle W p A (σ t) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have h1 := hinv.oneStep (σ t) ⟨y, hy⟩
        nlinarith
      have hut_eq : W.bundleVal (σ t) (A.bundle (σ t)) = (heavyDegree W p A (σ t) : ℤ) * p := by
        rw [bundleVal_eq_heavy_add_light h2v A (σ t), ht_all_heavy, Finset.card_empty]; simp
      have huk_ge : (heavyDegree W p A (σ k) : ℤ) * p ≤ W.bundleVal (σ k) (A.bundle (σ k)) := by
        rw [bundleVal_eq_heavy_add_light h2v A (σ k)]
        have : (0 : ℤ) ≤ ((lightBundle W p A (σ k)).card : ℤ) := Nat.cast_nonneg _
        linarith
      have hdeg_gap : heavyDegree W p A (σ k) + 2 ≤ heavyDegree W p A (σ t) := by
        have h1 : (heavyDegree W p A (σ k) : ℤ) * p + p < (heavyDegree W p A (σ t) : ℤ) * p := by
          nlinarith
        have h2 : ((heavyDegree W p A (σ k) : ℤ) + 1) * p < (heavyDegree W p A (σ t) : ℤ) * p := by
          linarith
        have h3 : (heavyDegree W p A (σ k) : ℤ) + 1 < (heavyDegree W p A (σ t) : ℤ) :=
          lt_of_mul_lt_mul_right h2 (by omega)
        omega
      have hxH : x ∈ (heavyPart W p A).bundle (σ t) := mem_heavyPart_bundle.2 ⟨hx, hheavy_t⟩
      let H' := (heavyPart W p A).transferGood (σ t) (σ k) x hxH
      have hH'H : IsHeavyOnly W p H' := by
        rw [isHeavyOnly_iff]; intro i y hy
        by_cases hik : i = σ k
        · subst i; rw [BundleAllocation.transferGood_bundle_target, Finset.mem_insert] at hy
          exact hy.elim (fun h => h ▸ hheavy_k) fun h => (mem_heavyPart_bundle.1 h).2
        · by_cases hit : i = σ t
          · subst i
            rw [BundleAllocation.transferGood_bundle_source _ x hxH hσkt.symm,
              Finset.mem_sdiff] at hy
            exact (mem_heavyPart_bundle.1 hy.1).2
          · rw [BundleAllocation.transferGood_bundle_other _ x hxH hik hit] at hy
            exact (mem_heavyPart_bundle.1 hy).2
      have hH'goods : H'.allocatedGoods = (heavyPart W p A).allocatedGoods := by
        ext y; simp only [BundleAllocation.mem_allocatedGoods, H']
        constructor
        · rintro ⟨i, hi⟩
          by_cases hik : i = σ k
          · subst i; rw [BundleAllocation.transferGood_bundle_target, Finset.mem_insert] at hi
            exact hi.elim (fun h => ⟨σ t, h ▸ hxH⟩) fun h => ⟨σ k, h⟩
          · by_cases hit : i = σ t
            · subst i
              rw [BundleAllocation.transferGood_bundle_source _ x hxH hσkt.symm,
                Finset.mem_sdiff] at hi
              exact ⟨σ t, hi.1⟩
            · rw [BundleAllocation.transferGood_bundle_other _ x hxH hik hit] at hi
              exact ⟨i, hi⟩
        · rintro ⟨i, hi⟩
          by_cases hyx : y = x
          · subst y; exact ⟨σ k, by simp⟩
          · by_cases hik : i = σ k
            · subst i; exact ⟨σ k, by simp [hi]⟩
            · by_cases hit : i = σ t
              · subst i; refine ⟨σ t, ?_⟩
                rw [BundleAllocation.transferGood_bundle_source _ x hxH hσkt.symm]
                exact Finset.mem_sdiff.2 ⟨hi, Finset.notMem_singleton.2 hyx⟩
              · refine ⟨i, ?_⟩
                rw [BundleAllocation.transferGood_bundle_other _ x hxH hik hit]; exact hi
      have hxk_not : x ∉ (heavyPart W p A).bundle (σ k) := fun h =>
        hσkt ((heavyPart W p A).eq_of_mem_bundle h hxH)
      have hHk : (H'.bundle (σ k)).card = ((heavyPart W p A).bundle (σ k)).card + 1 := by
        rw [BundleAllocation.transferGood_bundle_target, Finset.card_insert_of_notMem hxk_not]
      have hHt : (H'.bundle (σ t)).card + 1 = ((heavyPart W p A).bundle (σ t)).card := by
        rw [BundleAllocation.transferGood_bundle_source _ x hxH hσkt.symm,
          Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hxH), Finset.card_singleton]
        have := Finset.card_pos.2 ⟨x, hxH⟩; omega
      have hHother : ∀ i, i ≠ σ k → i ≠ σ t →
          (H'.bundle i).card = ((heavyPart W p A).bundle i).card := fun i hik hit => by
        rw [BundleAllocation.transferGood_bundle_other _ x hxH hik hit]
      have hgt : LexGt (heavyProfile W p H') (heavyProfile W p (heavyPart W p A)) := by
        rw [heavyProfile_eq_sortedVec, heavyProfile_eq_sortedVec]
        have h1 : heavyDegree W p H' = fun i => (H'.bundle i).card :=
          funext (heavyDegree_of_isHeavyOnly hH'H)
        have h2 : heavyDegree W p (heavyPart W p A) = fun i => ((heavyPart W p A).bundle i).card :=
          funext (heavyDegree_of_isHeavyOnly (isHeavyOnly_heavyPart W p A))
        rw [h1, h2]
        rw [heavyDegree_eq_card_heavyPart, heavyDegree_eq_card_heavyPart] at hdeg_gap
        exact lexGt_sortedVec_of_transfer hσkt hHk hHt hHother hdeg_gap
      exact (isLeximaxHeavyOfCard_iff.1 hinv.lexmax).2 H' hH'H (congrArg Finset.card hH'goods) hgt
    -- Now compute A' := A.transferGood (σ t) (σ k) g hg!
    let A' := A.transferGood (σ t) (σ k) g hg
    have ⟨hg_heavy_t, hg_light_k⟩ := hpart_d g hg
    have hg_val_k : W.weight (σ k) g = 1 :=
      (isTwoValueValuation_iff.1 h2v (σ k) g).resolve_right hg_light_k
    have hgk_not : g ∉ A.bundle (σ k) := fun h => hσkt (A.eq_of_mem_bundle h hg)
    have hu_k' : W.bundleVal (σ k) (A'.bundle (σ k)) = W.bundleVal (σ k) (A.bundle (σ k)) + 1 := by
      rw [BundleAllocation.transferGood_bundle_target, W.bundleVal_insert hgk_not, hg_val_k]
    have hu_t' : W.bundleVal (σ t) (A'.bundle (σ t)) = W.bundleVal (σ t) (A.bundle (σ t)) - p := by
      rw [BundleAllocation.transferGood_bundle_source A g hg hσkt.symm]
      have h1 := W.bundleVal_sdiff_singleton_add (i := σ t) hg
      linarith
    have hu_other' (i : Fin n) (hik : i ≠ σ k) (hit : i ≠ σ t) :
        W.bundleVal i (A'.bundle i) = W.bundleVal i (A.bundle i) := by
      rw [BundleAllocation.transferGood_bundle_other A g hg hik hit]
    have hH_eq : heavyPart W p A' = removeGood (heavyPart W p A) g := by
      ext i x
      simp only [mem_heavyPart_bundle, removeGood_bundle, Finset.mem_sdiff, Finset.mem_singleton]
      by_cases hik : i = σ k
      · subst i
        rw [BundleAllocation.transferGood_bundle_target, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxA, hw⟩
          · exact absurd hw hg_light_k
          · exact ⟨⟨hxA, hw⟩, fun h => hgk_not (h ▸ hxA)⟩
        · rintro ⟨⟨hxA, hw⟩, _⟩
          exact ⟨Or.inr hxA, hw⟩
      · by_cases hit : i = σ t
        · subst i
          rw [BundleAllocation.transferGood_bundle_source A g hg hσkt.symm,
            Finset.mem_sdiff, Finset.mem_singleton]
          tauto
        · rw [BundleAllocation.transferGood_bundle_other A g hg hik hit]
          exact ⟨fun ⟨hxA, hw⟩ => ⟨⟨hxA, hw⟩, fun h => hit (A.eq_of_mem_bundle (h ▸ hxA) hg)⟩,
            fun ⟨⟨hxA, hw⟩, _⟩ => ⟨hxA, hw⟩⟩
    -- σ t attains the maximum heavy degree in heavyPart W p A!
    have hmax_t : ∀ j : Fin n,
        ((heavyPart W p A).bundle j).card ≤ ((heavyPart W p A).bundle (σ t)).card := by
      intro j
      have ht_all : lightBundle W p A (σ t) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx; exact (mem_lightBundle.1 hx).2 (hpart_d x (mem_lightBundle.1 hx).1).1
      have hut : W.bundleVal (σ t) (A.bundle (σ t)) =
          (((heavyPart W p A).bundle (σ t)).card : ℤ) * p := by
        rw [bundleVal_eq_heavy_add_light h2v A (σ t), ht_all, Finset.card_empty,
          heavyDegree_eq_card_heavyPart]; simp
      have huj : (((heavyPart W p A).bundle j).card : ℤ) * p ≤ W.bundleVal j (A.bundle j) := by
        rw [bundleVal_eq_heavy_add_light h2v A j, heavyDegree_eq_card_heavyPart]
        have : (0 : ℤ) ≤ ((lightBundle W p A j).card : ℤ) := Nat.cast_nonneg _
        linarith
      have hle_max : W.bundleVal j (A.bundle j) ≤ W.bundleVal (σ t) (A.bundle (σ t)) := by
        rw [ht_val]
        have h1 := hinv.neatOrder (show σ.symm j ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ by
          exact Fin.le_def.2 (Nat.le_sub_one_of_lt (σ.symm j).2))
        simpa using h1
      have hmul : (((heavyPart W p A).bundle j).card : ℤ) * p ≤
          (((heavyPart W p A).bundle (σ t)).card : ℤ) * p := huj.trans (hle_max.trans hut.le)
      have hleZ := le_of_mul_le_mul_right hmul (by omega)
      exact_mod_cast hleZ
    have hgH : g ∈ (heavyPart W p A).bundle (σ t) := mem_heavyPart_bundle.2 ⟨hg, hg_heavy_t⟩
    obtain ⟨hlex', hHcard'⟩ := lemma_5_remove_max_heavy_leximax hinv.lexmax hmax_t hgH
    have hcard_drop : heavyCard W p A' + 1 = heavyCard W p A := by
      rw [heavyCard_eq_card_heavyPart, heavyCard_eq_card_heavyPart, hH_eq]
      exact hHcard'
    -- Part (a): neatOrder is preserved!
    have hneat' : Monotone fun idx : Fin n => W.bundleVal (σ idx) (A'.bundle (σ idx)) := by
      refine monotone_fin_of_succ fun idx hidx => ?_
      set a : Fin n := ⟨idx, by omega⟩
      set b : Fin n := ⟨idx + 1, hidx⟩
      have hab : a < b := Fin.lt_def.2 (Nat.lt_succ_self idx)
      have hval_b_ge_a : W.bundleVal (σ a) (A.bundle (σ a)) ≤ W.bundleVal (σ b) (A.bundle (σ b)) :=
        hinv.neatOrder hab.le
      -- Case split on whether a or b equals k or t!
      by_cases hak : a = k
      · rw [hak, hu_k', hk_val]
        by_cases hbt : b = t
        · rw [hbt, hu_t', ht_val]; nlinarith
        · have hbk : b ≠ k := by rw [← hak]; exact hab.ne'
          rw [hu_other' (σ b) (fun h => hbk (σ.injective h)) (fun h => hbt (σ.injective h))]
          have hgt : u0 < W.bundleVal (σ b) (A.bundle (σ b)) := by
            by_contra hle
            have heq : W.bundleVal (σ b) (A.bundle (σ b)) = u0 := by
              have hge : u0 ≤ W.bundleVal (σ b) (A.bundle (σ b)) := by
                have := hval_b_ge_a; rw [hak] at this; linarith
              omega
            have h1 : b ≤ k := hk_max b heq
            have h2 : k < b := hak ▸ hab
            exact not_le_of_gt h2 h1
          omega
      · by_cases hbt : b = t
        · rw [hbt, hu_t', ht_val]
          have hat : a ≠ t := by rw [← hbt]; exact hab.ne
          rw [hu_other' (σ a) (fun h => hak (σ.injective h)) (fun h => hat (σ.injective h))]
          have halt : W.bundleVal (σ a) (A.bundle (σ a)) < uMax := by
            by_contra hge
            have heq : W.bundleVal (σ a) (A.bundle (σ a)) = uMax := by
              have hle : W.bundleVal (σ a) (A.bundle (σ a)) ≤ uMax := by
                have := hval_b_ge_a; rw [hbt] at this; linarith
              omega
            have h1 : t ≤ a := ht_min a heq
            have h2 : a < t := hbt ▸ hab
            exact not_le_of_gt h2 h1
          by_cases ha_light : (lightBundle W p A (σ a)).Nonempty
          · have h1 := hinv.oneStep (σ a) ha_light
            have ha_gt_u0 : u0 < W.bundleVal (σ a) (A.bundle (σ a)) := by
              by_cases hka : k < a
              · by_contra hle
                have heq : W.bundleVal (σ a) (A.bundle (σ a)) = u0 := by
                  have hge := hinv.neatOrder hka.le
                  linarith
                exact not_le_of_gt hka (hk_max a heq)
              · exfalso
                have ha_lt_k : a < k := lt_of_le_of_ne (not_lt.1 hka) hak
                have : a.1 + 1 = t.1 := by rw [← hbt]
                omega
            have ha_eq : W.bundleVal (σ a) (A.bundle (σ a)) = u0 + 1 := by omega
            nlinarith
          · rw [Finset.not_nonempty_iff_eq_empty] at ha_light
            have hua : W.bundleVal (σ a) (A.bundle (σ a)) =
                (heavyDegree W p A (σ a) : ℤ) * p := by
              rw [bundleVal_eq_heavy_add_light h2v A (σ a), ha_light, Finset.card_empty]; simp
            have ht_all : lightBundle W p A (σ t) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx; exact (mem_lightBundle.1 hx).2 (hpart_d x (mem_lightBundle.1 hx).1).1
            have hut : uMax = (heavyDegree W p A (σ t) : ℤ) * p := by
              have h1 := bundleVal_eq_heavy_add_light h2v A (σ t)
              rw [ht_all, Finset.card_empty, Nat.cast_zero, add_zero] at h1
              linarith
            have hlt_deg : (heavyDegree W p A (σ a) : ℤ) < (heavyDegree W p A (σ t) : ℤ) :=
              lt_of_mul_lt_mul_right (a := p) (by linarith) (by omega)
            have hle_deg : (heavyDegree W p A (σ a) : ℤ) + 1 ≤ (heavyDegree W p A (σ t) : ℤ) := by
              omega
            nlinarith
        · have hle_a :
              W.bundleVal (σ a) (A'.bundle (σ a)) ≤ W.bundleVal (σ a) (A.bundle (σ a)) := by
            by_cases hat : a = t
            · rw [hat, hu_t']; linarith
            · rw [hu_other' (σ a) (fun h => hak (σ.injective h)) (fun h => hat (σ.injective h))]
          have hge_b :
              W.bundleVal (σ b) (A.bundle (σ b)) ≤ W.bundleVal (σ b) (A'.bundle (σ b)) := by
            by_cases hbk : b = k
            · rw [hbk, hu_k']; linarith
            · rw [hu_other' (σ b) (fun h => hbk (σ.injective h)) (fun h => hbt (σ.injective h))]
          exact hle_a.trans (hval_b_ge_a.trans hge_b)
    -- Part (b): oneStep is preserved!
    have hu0_mono : u0 ≤ W.bundleVal (σ ⟨0, hn⟩) (A'.bundle (σ ⟨0, hn⟩)) := by
      by_cases h0k : (⟨0, hn⟩ : Fin n) = k
      · rw [h0k, hu_k', hk_val]; linarith
      · have h0t : (⟨0, hn⟩ : Fin n) ≠ t := fun h => by
          have : k < ⟨0, hn⟩ := h ▸ hkt
          exact Nat.not_lt_zero k.1 this
        rw [hu_other' (σ ⟨0, hn⟩) (fun h => h0k (σ.injective h)) (fun h => h0t (σ.injective h))]
    have honeStep' : ∀ i : Fin n, (lightBundle W p A' i).Nonempty →
        W.bundleVal i (A'.bundle i) ≤ W.bundleVal (σ ⟨0, hn⟩) (A'.bundle (σ ⟨0, hn⟩)) + 1 := by
      intro i hi
      by_cases hik : i = σ k
      · subst i; rw [hu_k', hk_val]; linarith
      · by_cases hit : i = σ t
        · subst i
          obtain ⟨x, hx⟩ := hi
          obtain ⟨hxA', hxw⟩ := mem_lightBundle.1 hx
          rw [BundleAllocation.transferGood_bundle_source A g hg hσkt.symm,
            Finset.mem_sdiff] at hxA'
          exact absurd (hpart_d x hxA'.1).1 hxw
        · rw [hu_other' i hik hit]
          have hlb : lightBundle W p A' i = lightBundle W p A i := by
            ext x
            rw [mem_lightBundle, mem_lightBundle,
              show A'.bundle i = A.bundle i from
                BundleAllocation.transferGood_bundle_other A g hg hik hit]
          exact (hinv.oneStep i (hlb ▸ hi)).trans (by linarith)
    -- Strict MNW improvement LtMNW W A A'!
    have hlt_mnw : LtMNW W A A' := by
      refine ltMNW_of_pair_improve hσkt (fun i hik hit => (hu_other' i hik hit).ge)
        (by linarith) (by nlinarith) ?_
      by_cases hu0z : u0 = 0
      · exact Or.inl (hk_val.trans hu0z)
      · right; right
        rw [hu_k', hu_t', hk_val, ht_val]
        nlinarith
    have hcomp' : A'.IsComplete := BundleAllocation.isComplete_transferGood (σ t) (σ k) g hg
      hinv.complete
    refine ⟨⟨hcomp', hneat', honeStep', hH_eq.symm ▸ hlex'⟩, hlt_mnw.le, fun _ =>
      ⟨hpart_d, hcard_drop, hlt_mnw⟩⟩
  · rw [hstep]
    exact ⟨hinv, LeMNW.refl W A, fun h => absurd h hcond⟩

/-- **Lemma 6** (`\label{importantLemma}`, `main.tex:720-729`): Every iteration `r` of Phase 3 of
Algorithm 2 maintains:
(a) `neatOrder`: `u_{σ 0}(A_r) ≤ ... ≤ u_{σ(n-1)}(A_r)`;
(b) `oneStep`: if `A_r` gives agent `i` a light good, then `u_i(A_r) ≤ u_{σ 0}(A_r) + 1`;
(c) `lexmax`: `(A_r)^H` is leximax among heavy-only allocations of the same cardinality;
(d) whenever a good is moved in step `r`, all goods in `A_r.bundle (σ t)` are heavy for `σ t`
    and light for `σ k`. -/
theorem lemma_6_phase3_invariants {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p) (hn : 0 < n) (r : ℕ) :
    Phase3Inv W p hn (phase3Order W p hn) (phase3State W p hn r) ∧
      (let A := phase3State W p hn r
       let σ := phase3Order W p hn
       p * W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) + p <
           W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
             (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) →
         ∀ g ∈ A.bundle (σ (minMaxIdx W hn σ A)),
           W.weight (σ (minMaxIdx W hn σ A)) g = p ∧
             W.weight (σ (maxMinIdx W hn σ A)) g ≠ p) := by
  have hbase : Phase3Inv W p hn (phase3Order W p hn) (phase2Alloc W p hn) := by
    obtain ⟨hcomp, hH, hwf⟩ := phase2Alloc_spec h2v hn
    have hmono := phase3Order_monotone W p hn
    have hmin := minUtility_eq_first_of_monotone (hn := hn) hmono
    refine ⟨hcomp, hmono, fun i hi => hmin ▸ hwf i hi, ?_⟩
    rw [hH, phase1Alloc_eq_binaryMaxNSW]
    exact isLeximaxHeavyOfCard_of_isLeximaxHeavy (theorem_8_binaryNSW W p).2.1
  have hind : ∀ k : ℕ, Phase3Inv W p hn (phase3Order W p hn) (phase3State W p hn k) := by
    intro k
    induction k with
    | zero => rw [phase3State_zero]; exact hbase
    | succ k ih =>
      have hst : IsPhase3Step W p hn (phase3Order W p hn)
          (phase3State W p hn k) (phase3State W p hn (k + 1)) := by
        rw [phase3State_succ]
        exact isPhase3Step_phase3Step (W := W) (p := p) hp hn
          (σ := phase3Order W p hn) (A := phase3State W p hn k)
      exact (phase3Step_invariants h2v hp hn ih hst).1
  have hinv := hind r
  refine ⟨hinv, fun hcond => ?_⟩
  have hst := isPhase3Step_phase3Step (W := W) (p := p) hp hn
    (σ := phase3Order W p hn) (A := phase3State W p hn r)
  exact ((phase3Step_invariants h2v hp hn hinv hst).2.2 hcond).1

end Phase3Invariants

/-! ### Theorem 9 (`oneCase`), Lemma 7 (`thisLemma`), Corollary 4 (`meetingOPT`) -/

section MainCorrectness

variable {n m : ℕ}

/-- Partition a finite set `U` into pairwise-disjoint subsets `L i` of prescribed sizes `c i`
whose sum equals `U.card`. -/
private theorem exists_partition_of_sum_card {α : Type*} :
    ∀ (k : ℕ) (U : Finset α) (c : Fin k → ℕ),
      (∑ i : Fin k, c i) = U.card →
      ∃ L : Fin k → Finset α,
        (Pairwise fun i j => Disjoint (L i) (L j)) ∧
        (∀ i : Fin k, (L i).card = c i) ∧
        (∀ i : Fin k, L i ⊆ U) ∧
        (∀ x ∈ U, ∃ i : Fin k, x ∈ L i) := by
  classical
  intro k
  induction k with
  | zero =>
    intro U c hsum
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    have hU : U = ∅ := Finset.card_eq_zero.1 hsum.symm
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun x hx => absurd (hU ▸ hx) (Finset.notMem_empty x)⟩
  | succ k ih =>
    intro U c hsum
    rw [Fin.sum_univ_succ] at hsum
    have hc0 : c 0 ≤ U.card := by omega
    obtain ⟨S0, hS0sub, hS0card⟩ := Finset.exists_subset_card_eq hc0
    have hrest_sum : (∑ i : Fin k, c i.succ) = (U \ S0).card := by
      rw [Finset.card_sdiff_of_subset hS0sub, hS0card]; omega
    obtain ⟨L', hdisj', hcard', hsub', hcov'⟩ := ih (U \ S0) (fun i => c i.succ) hrest_sum
    let L : Fin (k + 1) → Finset α := Fin.cases S0 L'
    refine ⟨L, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      refine Fin.cases (motive := fun a => a ≠ b → Disjoint (L a) (L b)) ?_ ?_ a hab
      · refine Fin.cases (motive := fun b => 0 ≠ b → Disjoint (L 0) (L b)) (fun h => absurd rfl h)
          (fun j _ => Finset.disjoint_left.2 fun x hx0 hxj =>
            (Finset.mem_sdiff.1 (hsub' j hxj)).2 hx0) b
      · intro i
        refine Fin.cases (motive := fun b => i.succ ≠ b → Disjoint (L i.succ) (L b))
          (fun _ => Finset.disjoint_left.2 fun x hxi hx0 =>
            (Finset.mem_sdiff.1 (hsub' i hxi)).2 hx0)
          (fun j hij => hdisj' (fun h => hij (congrArg Fin.succ h))) b
    · intro i; refine Fin.cases hS0card hcard' i
    · intro i
      refine Fin.cases hS0sub (fun j => (hsub' j).trans Finset.sdiff_subset) i
    · intro x hx
      by_cases hx0 : x ∈ S0
      · exact ⟨0, hx0⟩
      · obtain ⟨j, hj⟩ := hcov' x (Finset.mem_sdiff.2 ⟨hx, hx0⟩)
        exact ⟨j.succ, hj⟩

/-- Iterated Lemma 5: from any leximax heavy-only allocation `H` and any target cardinality
`c ≤ |H|`, there exists a sub-allocation `CH` (`∀ i, CH.bundle i ⊆ H.bundle i`) that is leximax
of cardinality `c`. -/
private theorem exists_sub_leximaxHeavyOfCard {W : AdditiveValuation n m ℤ} {p : ℤ}
    {H : BundleAllocation n m} (hH : IsLeximaxHeavyOfCard W p H) (hn : 0 < n)
    {c : ℕ} (hc : c ≤ H.allocatedGoods.card) :
    ∃ CH : BundleAllocation n m,
      IsLeximaxHeavyOfCard W p CH ∧
      CH.allocatedGoods.card = c ∧
      (∀ i : Fin n, CH.bundle i ⊆ H.bundle i) := by
  suffices h : ∀ (d : ℕ) (H : BundleAllocation n m),
      IsLeximaxHeavyOfCard W p H →
      H.allocatedGoods.card = c + d →
      ∃ CH : BundleAllocation n m,
        IsLeximaxHeavyOfCard W p CH ∧
        CH.allocatedGoods.card = c ∧
        (∀ i : Fin n, CH.bundle i ⊆ H.bundle i) by
    exact h (H.allocatedGoods.card - c) H hH (by omega)
  intro d
  induction d with
  | zero =>
    intro H hH hcard
    exact ⟨H, hH, by omega, fun _ => Finset.Subset.rfl⟩
  | succ d ih =>
    intro H hH hcard
    have hHpos : 0 < H.allocatedGoods.card := by omega
    obtain ⟨i_max, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
      (fun j => (H.bundle j).card) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hi_pos : 0 < (H.bundle i_max).card := by
      by_contra h0
      have hall0 : ∀ j : Fin n, (H.bundle j).card = 0 := fun j =>
        Nat.le_zero.1 ((hmax j (Finset.mem_univ j)).trans (by omega))
      rw [card_allocatedGoods_eq_sum_card] at hHpos
      simp [hall0] at hHpos
    obtain ⟨g, hg⟩ := Finset.card_pos.1 hi_pos
    obtain ⟨hH'lex, hH'card⟩ :=
      lemma_5_remove_max_heavy_leximax hH (fun j => hmax j (Finset.mem_univ j)) hg
    obtain ⟨CH, hCHlex, hCHcard, hCHsub⟩ := ih (removeGood H g) hH'lex (by omega)
    refine ⟨CH, hCHlex, hCHcard, fun i => (hCHsub i).trans ?_⟩
    rw [removeGood_bundle]; exact Finset.sdiff_subset

/-- Given any MNW-optimal `OPT` and any leximax heavy-only `CH` of cardinality `|OPT^H|`, there
exists an MNW-optimal allocation `C` whose heavy part is identically `CH` (when `1 < p`, and
when `p = 1` every complete allocation has heavy part equal to itself). -/
private theorem exists_opt_with_heavyPart {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p)
    {OPT CH : BundleAllocation n m} (hOPT : W.IsMaxNashWelfare OPT)
    (hCH : IsLeximaxHeavyOfCard W p CH) (hcard : CH.allocatedGoods.card = heavyCard W p OPT) :
    ∃ C : BundleAllocation n m,
      W.IsMaxNashWelfare C ∧ heavyPart W p C = CH := by
  obtain ⟨OPT₀, hOPT₀, hcard₀, hlex₀⟩ := theorem_1_heavysim_card h2v hp hOPT
  have hCHH := (isLeximaxHeavyOfCard_iff.1 hCH).1
  have hprof : heavyProfile W p CH = heavyProfile W p (heavyPart W p OPT₀) := by
    apply heavyProfile_eq_of_isLeximaxHeavyOfCard hCH hlex₀
    rw [hcard, ← hcard₀, heavyCard_eq_card_heavyPart]
  have hprof' :
      sortedVec (heavyDegree W p CH) = sortedVec (heavyDegree W p (heavyPart W p OPT₀)) := by
    rwa [← heavyProfile_eq_sortedVec, ← heavyProfile_eq_sortedVec]
  obtain ⟨π, hπ⟩ := exists_perm_of_sortedVec_eq hprof'
  have hdeg_eq (i : Fin n) : (CH.bundle i).card = heavyDegree W p OPT₀ (π i) := by
    have h1 := hπ i
    rw [heavyDegree_of_isHeavyOnly hCHH, heavyDegree_heavyPart] at h1
    exact h1
  let U : Finset (Fin m) := Finset.univ \ CH.allocatedGoods
  have hU_card : (∑ i : Fin n, (lightBundle W p OPT₀ (π i)).card) = U.card := by
    have hsum_perm : (∑ i : Fin n, (lightBundle W p OPT₀ (π i)).card) = lightCard W p OPT₀ := by
      rw [lightCard_eq_sum]
      exact Equiv.sum_comp π fun j => (lightBundle W p OPT₀ j).card
    rw [hsum_perm, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hcard, ← hcard₀]
    have := heavyCard_add_lightCard_of_isComplete W p hOPT₀.1
    omega
  obtain ⟨L, hL_disj, hL_card, hL_sub, hL_cov⟩ :=
    exists_partition_of_sum_card n U (fun i => (lightBundle W p OPT₀ (π i)).card) hU_card
  have hHL : ∀ i : Fin n, Disjoint CH.allocatedGoods (L i) := fun i =>
    Finset.disjoint_left.2 fun x hxH hxL => (Finset.mem_sdiff.1 (hL_sub i hxL)).2 hxH
  have hcov : ∀ g : Fin m, g ∈ CH.allocatedGoods ∨ ∃ i : Fin n, g ∈ L i := fun g => by
    by_cases hg : g ∈ CH.allocatedGoods
    · exact Or.inl hg
    · exact Or.inr (hL_cov g (Finset.mem_sdiff.2 ⟨Finset.mem_univ g, hg⟩))
  have hle : ∀ k : Fin n,
      W.bundleVal (π k) (OPT₀.bundle (π k)) ≤ ((CH.bundle k).card : ℤ) * p + ((L k).card : ℤ) := by
    intro k
    rw [bundleVal_eq_heavy_add_light h2v OPT₀ (π k), hdeg_eq k, hL_card k]
  obtain ⟨hoptC, _, hhpC⟩ :=
    combineDisjoint_isOpt_and_heavyPart_eq h2v hp hOPT₀ hCHH hL_disj hHL hcov π hle
  refine ⟨combineDisjoint CH L hL_disj hHL, hoptC, ?_⟩
  rcases (eq_or_lt_of_le hp).imp_left Eq.symm with rfl | hp1
  · refine heavyPart_combineDisjoint_of_all_light hCHH hL_disj hHL fun i g hg => ?_
    have hzero : (L i).card = 0 := by
      rw [hL_card i, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases isTwoValueValuation_iff.1 h2v (π i) x with h | h <;> exact (mem_lightBundle.1 hx).2 h
    exact absurd (Finset.card_pos.2 ⟨g, hg⟩) (by omega)
  · exact hhpC hp1

/-- Generic **Theorem 9** (`\label{oneCase}`, `main.tex:753-755`): for any complete allocation `A`
satisfying `Phase3Inv W p hn σ A` and the Phase 3 stopping condition
`u_{σ(n-1)}(A) ≤ p * u_{σ 0}(A) + p`, if `OPT` maximizes MNW and subject to that maximizes
`|OPT^H|`, then `|A^H| ≤ |OPT^H|`. -/
theorem theorem_9_oneCase_gen {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p) (hn : 0 < n)
    {σ : Equiv.Perm (Fin n)} {A OPT : BundleAllocation n m}
    (hinv : Phase3Inv W p hn σ A)
    (hstop : W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) ≤
      p * W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) + p)
    (hOPT : W.IsMaxNashWelfare OPT)
    (hOPT_maxH : ∀ B : BundleAllocation n m, W.IsMaxNashWelfare B →
      heavyCard W p B ≤ heavyCard W p OPT) :
    heavyCard W p A ≤ heavyCard W p OPT := by
  by_contra hlt_H
  have hlt : heavyCard W p OPT < heavyCard W p A := Nat.lt_of_not_ge hlt_H
  have hp1 : 1 < p := by
    rcases (eq_or_lt_of_le hp).imp_left Eq.symm with rfl | hgt
    · exfalso
      have hcard_m (X : BundleAllocation n m) (hX : X.IsComplete) : heavyCard W 1 X = m := by
        have h1 := heavyCard_add_lightCard_of_isComplete W 1 hX
        have hL0 : lightCard W 1 X = 0 := by
          rw [lightCard_eq_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro g hg
          rcases isTwoValueValuation_iff.1 h2v i g with h | h <;> exact (mem_lightBundle.1 hg).2 h
        omega
      rw [hcard_m OPT hOPT.1, hcard_m A hinv.complete] at hlt
      exact lt_irrefl m hlt
    · exact hgt
  -- Build leximax sub-allocation CH ⊆ A^H with |CH| = |OPT^H| and optimal C with C^H = CH!
  obtain ⟨CH, hCHlex, hCHcard, hCHsub⟩ :=
    exists_sub_leximaxHeavyOfCard hinv.lexmax hn (c := heavyCard W p OPT) (by
      rw [← heavyCard_eq_card_heavyPart]; exact hlt.le)
  obtain ⟨C, hCopt, hCH_eq⟩ := exists_opt_with_heavyPart h2v hp hOPT hCHlex hCHcard
  have hC_heavyCard : heavyCard W p C = heavyCard W p OPT := by
    rw [heavyCard_eq_card_heavyPart, hCH_eq, hCHcard]
  have hA_not_opt : ¬ W.IsMaxNashWelfare A := fun hAopt =>
    not_le_of_gt hlt (hOPT_maxH A hAopt)
  -- Some agent k must satisfy u_k(C) > u_k(A), hence owns a light good g' in C!
  have hex_k : ∃ k : Fin n, W.bundleVal k (A.bundle k) < W.bundleVal k (C.bundle k) := by
    by_contra hnot
    push Not at hnot
    exact hA_not_opt (isMaxNashWelfare_of_leMNW hCopt hinv.complete
      (leMNW_of_perm_le (Equiv.refl (Fin n)) hnot))
  obtain ⟨k, hk_gt⟩ := hex_k
  have hk_light : (lightBundle W p C k).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have huC : W.bundleVal k (C.bundle k) = ((CH.bundle k).card : ℤ) * p := by
      rw [bundleVal_eq_heavy_add_light h2v C k, hemp, Finset.card_empty,
        heavyDegree_eq_card_heavyPart, hCH_eq]; simp
    have huA : (((heavyPart W p A).bundle k).card : ℤ) * p ≤ W.bundleVal k (A.bundle k) := by
      rw [bundleVal_eq_heavy_add_light h2v A k, heavyDegree_eq_card_heavyPart]
      have : (0 : ℤ) ≤ ((lightBundle W p A k).card : ℤ) := Nat.cast_nonneg _
      linarith
    have hdeg_le : ((CH.bundle k).card : ℤ) ≤ (((heavyPart W p A).bundle k).card : ℤ) :=
      Nat.cast_le.2 (Finset.card_le_card (hCHsub k))
    nlinarith
  obtain ⟨g', hg'⟩ := hk_light
  -- Pick a good g ∈ A^H_t \ CH_t (guaranteed since |CH| < |A^H| and CH_i ⊆ A^H_i for all i)!
  have hex_tg : ∃ (t : Fin n) (g : Fin m),
      g ∈ (heavyPart W p A).bundle t ∧ g ∉ CH.bundle t := by
    by_contra hnot
    push Not at hnot
    have hsub_all : (heavyPart W p A).allocatedGoods ⊆ CH.allocatedGoods := by
      intro x hx
      obtain ⟨t, ht⟩ := BundleAllocation.mem_allocatedGoods.1 hx
      exact BundleAllocation.mem_allocatedGoods.2 ⟨t, hnot t x ht⟩
    have hle := Finset.card_le_card hsub_all
    rw [← heavyCard_eq_card_heavyPart, hCHcard] at hle
    omega
  obtain ⟨t, g, hgtA, hgnCHt⟩ := hex_tg
  have hgnCH : g ∉ CH.allocatedGoods := by
    intro hgCH
    obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hgCH
    have hiA : g ∈ (heavyPart W p A).bundle i := hCHsub i hi
    have hit : i = t := (heavyPart W p A).eq_of_mem_bundle hiA hgtA
    exact hgnCHt (hit ▸ hi)
  have hwt_g : W.weight t g = p := (mem_heavyPart_bundle.1 hgtA).2
  -- Since C is complete and heavyPart C = CH, g is a light good in C for some agent j!
  obtain ⟨j, hjC⟩ := hCopt.1 g
  have hjg : g ∈ lightBundle W p C j := mem_lightBundle.2 ⟨hjC, fun hw =>
    hgnCH (hCH_eq ▸ BundleAllocation.mem_allocatedGoods.2 ⟨j, mem_heavyPart_bundle.2 ⟨hjC, hw⟩⟩)⟩
  -- By Lemma 3 (prop3), t has NO light goods in C!
  have ht_no_light : lightBundle W p C t = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    exact lemma_3_not_optimal_of_light_heavy_swap h2v hp hjg hwt_g hx hCopt
  have htj : t ≠ j := fun h => Finset.notMem_empty g (ht_no_light ▸ (h ▸ hjg))
  have htk : t ≠ k := fun h => Finset.notMem_empty g' (ht_no_light ▸ (h ▸ hg'))
  -- Core inequality: u_t(C) + p ≤ u_t(A) ≤ u_{σ(n-1)}(A) ≤ p * u_{σ 0}(A) + p ≤ p * u_k(C)!
  have hut_C : W.bundleVal t (C.bundle t) + p ≤ W.bundleVal t (A.bundle t) := by
    have h1 : W.bundleVal t (C.bundle t) = ((CH.bundle t).card : ℤ) * p := by
      rw [bundleVal_eq_heavy_add_light h2v C t, ht_no_light, Finset.card_empty,
        heavyDegree_eq_card_heavyPart, hCH_eq]; simp
    have h2 : (((heavyPart W p A).bundle t).card : ℤ) * p ≤ W.bundleVal t (A.bundle t) := by
      rw [bundleVal_eq_heavy_add_light h2v A t, heavyDegree_eq_card_heavyPart]
      have : (0 : ℤ) ≤ ((lightBundle W p A t).card : ℤ) := Nat.cast_nonneg _
      linarith
    have hssub : CH.bundle t ⊂ (heavyPart W p A).bundle t :=
      Finset.ssubset_iff_subset_ne.2 ⟨hCHsub t, fun hEq => hgnCHt (hEq ▸ hgtA)⟩
    have hlt_c : (CH.bundle t).card + 1 ≤ ((heavyPart W p A).bundle t).card :=
      Finset.card_lt_card hssub
    have hlt_Z : ((CH.bundle t).card : ℤ) + 1 ≤ (((heavyPart W p A).bundle t).card : ℤ) := by
      exact_mod_cast hlt_c
    nlinarith
  have hut_le_max : W.bundleVal t (A.bundle t) ≤
      W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        (A.bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) := by
    have h1 := hinv.neatOrder (show σ.symm t ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ from
      Fin.le_def.2 (Nat.le_sub_one_of_lt (σ.symm t).2))
    simpa using h1
  have huk_ge_min : W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) + 1 ≤
      W.bundleVal k (C.bundle k) := by
    have h1 := hinv.neatOrder (show (⟨0, hn⟩ : Fin n) ≤ σ.symm k from Fin.le_def.2 (Nat.zero_le _))
    simp only [Equiv.apply_symm_apply] at h1
    omega
  have hineq : W.bundleVal t (C.bundle t) + p ≤ p * W.bundleVal k (C.bundle k) := by nlinarith
  have huk_pos : 1 ≤ W.bundleVal k (C.bundle k) := by
    have : 0 ≤ W.bundleVal (σ ⟨0, hn⟩) (A.bundle (σ ⟨0, hn⟩)) := W.bundleVal_nonneg _ _
    omega
  have hut_nn : 0 ≤ W.bundleVal t (C.bundle t) := W.bundleVal_nonneg _ _
  -- Helper proving LeMNW W C C' when u_t increases by +p, u_k decreases by -1, others ≥!
  have hle_mnw_of_shift (C' : BundleAllocation n m)
      (ht' : W.bundleVal t (C'.bundle t) = W.bundleVal t (C.bundle t) + p)
      (hk' : W.bundleVal k (C'.bundle k) = W.bundleVal k (C.bundle k) - 1)
      (hoth : ∀ i : Fin n, i ≠ t → i ≠ k →
        W.bundleVal i (C.bundle i) ≤ W.bundleVal i (C'.bundle i)) :
      LeMNW W C C' := by
    by_cases huk1 : W.bundleVal k (C.bundle k) = 1
    · have hut0 : W.bundleVal t (C.bundle t) = 0 := by nlinarith
      refine leMNW_of_perm_le (Equiv.swap t k) fun i => ?_
      by_cases hit : i = t
      · subst i; simp only [Equiv.swap_apply_left]; linarith
      · by_cases hik : i = k
        · subst i; simp only [Equiv.swap_apply_right]; linarith
        · rw [Equiv.swap_apply_of_ne_of_ne hit hik]; exact hoth i hit hik
    · have huk_ge2 : 2 ≤ W.bundleVal k (C.bundle k) := by omega
      by_cases hut0 : W.bundleVal t (C.bundle t) = 0
      · exact (ltMNW_of_pair_improve htk hoth (by linarith) (by linarith) (Or.inl hut0)).le
      · have hprod_ge : W.bundleVal t (C.bundle t) * W.bundleVal k (C.bundle k) ≤
            W.bundleVal t (C'.bundle t) * W.bundleVal k (C'.bundle k) := by
          rw [ht', hk']; nlinarith
        rcases eq_or_lt_of_le hprod_ge with heq_p | hlt_p
        · -- Equal product and all other agents ≥, both t and k positive in both C and C'!
          have hsub : W.posAgents C ⊆ W.posAgents C' := fun i hi => by
            rw [AdditiveValuation.mem_posAgents] at hi ⊢
            by_cases hit : i = t
            · subst i; linarith
            · by_cases hik : i = k
              · subst i; linarith
              · exact hi.trans_le (hoth i hit hik)
          rw [leMNW_iff]
          rcases lt_or_eq_of_le (Finset.card_le_card hsub) with hlt_c | heq_c
          · exact Or.inl hlt_c
          · right; refine ⟨heq_c, ?_⟩
            have hpeq : W.posAgents C = W.posAgents C' :=
              Finset.eq_of_subset_of_card_le hsub heq_c.ge
            have htS : t ∈ W.posAgents C := W.mem_posAgents.2 (by omega)
            have hkS : k ∈ (W.posAgents C).erase t :=
              Finset.mem_erase.2 ⟨htk.symm, W.mem_posAgents.2 (by omega)⟩
            have hexp (X : BundleAllocation n m) (hX : W.posAgents X = W.posAgents C) :
                W.nashProduct X = (W.bundleVal t (X.bundle t) * W.bundleVal k (X.bundle k)) *
                  ∏ i ∈ ((W.posAgents C).erase t).erase k, W.bundleVal i (X.bundle i) := by
              rw [AdditiveValuation.nashProduct, hX, ← Finset.mul_prod_erase _ _ htS,
                ← Finset.mul_prod_erase _ _ hkS, mul_assoc]
            rw [hexp C rfl, hexp C' hpeq.symm, ← heq_p]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by omega) (by omega))
            exact Finset.prod_le_prod₀ (fun i _ => W.bundleVal_nonneg i _) fun i hi =>
              hoth i (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1 (Finset.mem_erase.1 hi).1
        · exact (ltMNW_of_pair_improve htk hoth (by linarith) (by linarith)
            (Or.inr (Or.inr hlt_p))).le
  have hgj_val : W.weight j g = 1 :=
    (isTwoValueValuation_iff.1 h2v j g).resolve_right (mem_lightBundle.1 hjg).2
  have hgt_not : g ∉ C.bundle t := fun h => htj (C.eq_of_mem_bundle h hjC)
  by_cases hkj : k = j
  · subst k
    let C' := C.transferGood j t g hjC
    have hcomp' : C'.IsComplete := BundleAllocation.isComplete_transferGood j t g hjC hCopt.1
    have hleC : LeMNW W C C' := hle_mnw_of_shift C'
      (by rw [BundleAllocation.transferGood_bundle_target, W.bundleVal_insert hgt_not, hwt_g])
      (by rw [BundleAllocation.transferGood_bundle_source C g hjC htj.symm]
          have := W.bundleVal_sdiff_singleton_add (i := j) hjC; linarith)
      (fun i hit hij => by rw [BundleAllocation.transferGood_bundle_other C g hjC hit hij])
    have hC'opt : W.IsMaxNashWelfare C' := isMaxNashWelfare_of_leMNW hCopt hcomp' hleC
    have hH_gt : heavyCard W p C < heavyCard W p C' := by
      rw [heavyCard_eq_card_heavyPart, heavyCard_eq_card_heavyPart]
      have hssub : (heavyPart W p C).allocatedGoods ⊂ (heavyPart W p C').allocatedGoods := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun hEq => ?_⟩
        · obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hx
          obtain ⟨hiC, hiw⟩ := mem_heavyPart_bundle.1 hi
          have hxg : x ≠ g := fun h => (mem_lightBundle.1 hjg).2
            (by have := C.eq_of_mem_bundle (h ▸ hiC) hjC; subst this; exact h ▸ hiw)
          refine BundleAllocation.mem_allocatedGoods.2 ⟨i, mem_heavyPart_bundle.2 ⟨?_, hiw⟩⟩
          by_cases hit : i = t
          · subst i; exact by simp [C', hiC]
          · by_cases hij : i = j
            · subst i; rw [BundleAllocation.transferGood_bundle_source C g hjC htj.symm]
              exact Finset.mem_sdiff.2 ⟨hiC, Finset.notMem_singleton.2 hxg⟩
            · rw [BundleAllocation.transferGood_bundle_other C g hjC hit hij]; exact hiC
        · have hgC' : g ∈ (heavyPart W p C').allocatedGoods :=
            BundleAllocation.mem_allocatedGoods.2
              ⟨t, mem_heavyPart_bundle.2 ⟨by simp [C'], hwt_g⟩⟩
          rw [← hEq, hCH_eq] at hgC'
          exact hgnCH hgC'
      exact Finset.card_lt_card hssub
    have := hOPT_maxH C' hC'opt
    omega
  · have hg'C : g' ∈ C.bundle k := (mem_lightBundle.1 hg').1
    have hg'_val : W.weight k g' = 1 :=
      (isTwoValueValuation_iff.1 h2v k g').resolve_right (mem_lightBundle.1 hg').2
    let C1 := C.transferGood j t g hjC
    have hg'1 : g' ∈ C1.bundle k := by
      rw [BundleAllocation.transferGood_bundle_other C g hjC htk.symm hkj]
      exact hg'C
    let C2 := C1.transferGood k j g' hg'1
    have hcomp2 : C2.IsComplete :=
      BundleAllocation.isComplete_transferGood k j g' hg'1
        (BundleAllocation.isComplete_transferGood j t g hjC hCopt.1)
    have hg'_not_j1 : g' ∉ C1.bundle j := fun h => hkj (C1.eq_of_mem_bundle hg'1 h)
    have ht2 : W.bundleVal t (C2.bundle t) = W.bundleVal t (C.bundle t) + p := by
      rw [BundleAllocation.transferGood_bundle_other C1 g' hg'1 htj htk,
        BundleAllocation.transferGood_bundle_target, W.bundleVal_insert hgt_not, hwt_g]
    have hk2 : W.bundleVal k (C2.bundle k) = W.bundleVal k (C.bundle k) - 1 := by
      rw [BundleAllocation.transferGood_bundle_source C1 g' hg'1 hkj]
      have h1 := W.bundleVal_sdiff_singleton_add (i := k) hg'1
      have h2 : C1.bundle k = C.bundle k :=
        BundleAllocation.transferGood_bundle_other C g hjC htk.symm hkj
      rw [h2] at h1 ⊢; linarith
    have hj2 : W.bundleVal j (C.bundle j) ≤ W.bundleVal j (C2.bundle j) := by
      rw [BundleAllocation.transferGood_bundle_target, W.bundleVal_insert hg'_not_j1,
        BundleAllocation.transferGood_bundle_source C g hjC htj.symm]
      have h1 := W.bundleVal_sdiff_singleton_add (i := j) hjC
      have hw : 1 ≤ W.weight j g' := by
        rcases isTwoValueValuation_iff.1 h2v j g' with h | h <;> linarith
      linarith
    have hleC : LeMNW W C C2 := hle_mnw_of_shift C2 ht2 hk2 fun i hit hik => by
      by_cases hij : i = j
      · subst i; exact hj2
      · rw [BundleAllocation.transferGood_bundle_other C1 g' hg'1 hij hik,
          BundleAllocation.transferGood_bundle_other C g hjC hit hij]
    have hC2opt : W.IsMaxNashWelfare C2 := isMaxNashWelfare_of_leMNW hCopt hcomp2 hleC
    have hH_gt : heavyCard W p C < heavyCard W p C2 := by
      rw [heavyCard_eq_card_heavyPart, heavyCard_eq_card_heavyPart]
      have hssub : (heavyPart W p C).allocatedGoods ⊂ (heavyPart W p C2).allocatedGoods := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun hEq => ?_⟩
        · obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hx
          obtain ⟨hiC, hiw⟩ := mem_heavyPart_bundle.1 hi
          have hxg : x ≠ g := fun h => (mem_lightBundle.1 hjg).2
            (by have := C.eq_of_mem_bundle (h ▸ hiC) hjC; subst this; exact h ▸ hiw)
          have hxg' : x ≠ g' := fun h => (mem_lightBundle.1 hg').2
            (by have := C.eq_of_mem_bundle (h ▸ hiC) hg'C; subst this; exact h ▸ hiw)
          have hiC1 : x ∈ C1.bundle i := by
            by_cases hit : i = t
            · subst i; exact by simp [C1, hiC]
            · by_cases hij : i = j
              · subst i; rw [BundleAllocation.transferGood_bundle_source C g hjC htj.symm]
                exact Finset.mem_sdiff.2 ⟨hiC, Finset.notMem_singleton.2 hxg⟩
              · rw [BundleAllocation.transferGood_bundle_other C g hjC hit hij]; exact hiC
          refine BundleAllocation.mem_allocatedGoods.2 ⟨i, mem_heavyPart_bundle.2 ⟨?_, hiw⟩⟩
          by_cases hij : i = j
          · subst i; exact by simp [C2, hiC1]
          · by_cases hik : i = k
            · subst i; rw [BundleAllocation.transferGood_bundle_source C1 g' hg'1 hkj]
              exact Finset.mem_sdiff.2 ⟨hiC1, Finset.notMem_singleton.2 hxg'⟩
            · rw [BundleAllocation.transferGood_bundle_other C1 g' hg'1 hij hik]; exact hiC1
        · have hgC2 : g ∈ (heavyPart W p C2).allocatedGoods := by
            refine BundleAllocation.mem_allocatedGoods.2 ⟨t, mem_heavyPart_bundle.2 ⟨?_, hwt_g⟩⟩
            rw [BundleAllocation.transferGood_bundle_other C1 g' hg'1 htj htk]
            simp [C1]
          rw [← hEq, hCH_eq] at hgC2
          exact hgnCH hgC2
      exact Finset.card_lt_card hssub
    have := hOPT_maxH C2 hC2opt
    omega

/-- **Lemma 7** (`\label{thisLemma}`, `main.tex:795-797`): The partial allocation `phase1Alloc W p`
after Phase 1 has at least as many heavy edges as any allocation `OPT`. -/
theorem lemma_7_phase1_heavy_card_ge {W : AdditiveValuation n m ℤ} {p : ℤ}
    (OPT : BundleAllocation n m) :
    heavyCard W p OPT ≤ heavyCard W p (phase1Alloc W p) := by
  have hP1 := binaryMaxNSW_spec W p
  rw [phase1Alloc_eq_binaryMaxNSW, heavyCard_eq_card_heavyPart, heavyCard_of_isHeavyOnly hP1.1]
  refine Finset.card_le_card fun g hg => ?_
  obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hg
  exact hP1.2.1 g ⟨i, (mem_heavyPart_bundle.1 hi).2⟩

/-- General sequence-level correctness of Phase 3 (`Corollary 4` + optimality): given any sequence
`seq : ℕ → BundleAllocation n m` starting from a complete allocation `seq 0` satisfying `Phase3Inv`
with `∀ g, (∃ i, W.weight i g = p) → g ∈ (heavyPart W p (seq 0)).allocatedGoods`, where every step
satisfies `IsPhase3Step W p hn σ (seq r) (seq (r + 1))`, we obtain:
1. termination `u_{σ(n-1)}(seq m) ≤ p * u_{σ 0}(seq m) + p`,
2. meeting `OPT`: there exist `r ≤ m` and optimal `OPT` with
   `heavyPart W p (seq r) = heavyPart W p OPT`,
3. `W.IsMaxNashWelfare (seq m)`. -/
theorem phase3_seq_correct {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p) (hn : 0 < n)
    {σ : Equiv.Perm (Fin n)} {seq : ℕ → BundleAllocation n m}
    (hinit : Phase3Inv W p hn σ (seq 0))
    (hinit_all : ∀ g : Fin m, (∃ i : Fin n, W.weight i g = p) →
      g ∈ (heavyPart W p (seq 0)).allocatedGoods)
    (hsteps : ∀ r : ℕ, IsPhase3Step W p hn σ (seq r) (seq (r + 1))) :
    (W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        ((seq m).bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) ≤
      p * W.bundleVal (σ ⟨0, hn⟩) ((seq m).bundle (σ ⟨0, hn⟩)) + p) ∧
    (∃ r ≤ m, ∃ OPT : BundleAllocation n m,
      W.IsMaxNashWelfare OPT ∧ heavyPart W p (seq r) = heavyPart W p OPT) ∧
    W.IsMaxNashWelfare (seq m) := by
  classical
  -- Step 1: By induction, every seq r satisfies Phase3Inv and LeMNW (seq r) (seq s) for r ≤ s,
  -- and either the while-condition fails at r or heavyCard drops by 1!
  have hinv_all : ∀ r : ℕ, Phase3Inv W p hn σ (seq r) := by
    intro r
    induction r with
    | zero => exact hinit
    | succ r ih => exact (phase3Step_invariants h2v hp hn ih (hsteps r)).1
  have hle_step : ∀ r : ℕ, LeMNW W (seq r) (seq (r + 1)) := fun r =>
    (phase3Step_invariants h2v hp hn (hinv_all r) (hsteps r)).2.1
  have hle_mono : ∀ {r s : ℕ}, r ≤ s → LeMNW W (seq r) (seq s) := by
    intro r s hrs
    induction hrs with
    | refl => exact LeMNW.refl W (seq r)
    | step _ ih => exact ih.trans (hle_step _)
  have hstep_card : ∀ r : ℕ,
      (p * W.bundleVal (σ ⟨0, hn⟩) ((seq r).bundle (σ ⟨0, hn⟩)) + p <
          W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
            ((seq r).bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) ∧
        heavyCard W p (seq (r + 1)) + 1 = heavyCard W p (seq r)) ∨
      (W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
          ((seq r).bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) ≤
        p * W.bundleVal (σ ⟨0, hn⟩) ((seq r).bundle (σ ⟨0, hn⟩)) + p ∧
        seq (r + 1) = seq r) := by
    intro r
    by_cases hcond : p * W.bundleVal (σ ⟨0, hn⟩) ((seq r).bundle (σ ⟨0, hn⟩)) + p <
        W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
          ((seq r).bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))
    · left
      exact ⟨hcond, ((phase3Step_invariants h2v hp hn (hinv_all r) (hsteps r)).2.2 hcond).2.1⟩
    · right
      have hst := hsteps r
      dsimp only [IsPhase3Step] at hst
      rw [ite_eq_right hcond] at hst
      exact ⟨not_lt.1 hcond, hst⟩
  -- Once stopped at r, seq s = seq r for all s ≥ r!
  have hfixed_of_stop : ∀ {r : ℕ},
      W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
          ((seq r).bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) ≤
        p * W.bundleVal (σ ⟨0, hn⟩) ((seq r).bundle (σ ⟨0, hn⟩)) + p →
      ∀ s ≥ r, seq s = seq r := by
    intro r hstop s hrs
    induction hrs with
    | refl => rfl
    | @step k _ ih =>
      rcases hstep_card k with ⟨hc, _⟩ | ⟨_, heq⟩
      · rw [ih] at hc; exact absurd hc (not_lt_of_ge hstop)
      · exact heq.trans ih
  -- Step 2: Termination by round m!
  have hstop_m : W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
      ((seq m).bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) ≤
      p * W.bundleVal (σ ⟨0, hn⟩) ((seq m).bundle (σ ⟨0, hn⟩)) + p := by
    by_contra hnot
    have hdrop : ∀ r ≤ m, heavyCard W p (seq r) + r = heavyCard W p (seq 0) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        rcases hstep_card r with ⟨_, hd⟩ | ⟨hstop_r, _⟩
        · have := ih (by omega); omega
        · have heq := hfixed_of_stop hstop_r m (by omega)
          rw [heq] at hnot
          exact absurd hstop_r hnot
    have hm_drop := hdrop m le_rfl
    have h0_le : heavyCard W p (seq 0) ≤ m := by
      rw [heavyCard_eq_card_heavyPart]
      simpa using Finset.card_le_univ (heavyPart W p (seq 0)).allocatedGoods
    have hcond_m : p * W.bundleVal (σ ⟨0, hn⟩) ((seq m).bundle (σ ⟨0, hn⟩)) + p <
        W.bundleVal (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
          ((seq m).bundle (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) := lt_of_not_ge hnot
    have hm1 := ((phase3Step_invariants h2v hp hn (hinv_all m) (hsteps m)).2.2 hcond_m).2.1
    omega
  -- Step 3: Pick OPT maximizing MNW and subject to that maximizing heavyCard!
  have _ : Finite (BundleAllocation n m) := finite_bundleAllocation n m
  have _ : Fintype (BundleAllocation n m) := Fintype.ofFinite _
  let Sopt := Finset.univ.filter fun B : BundleAllocation n m => W.IsMaxNashWelfare B
  have hSopt_ne : Sopt.Nonempty := by
    obtain ⟨B₀, hB₀⟩ := W.exists_isMaxNashWelfare (Or.inl hn)
    exact ⟨B₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hB₀⟩⟩
  obtain ⟨OPT, hOPT_mem, hOPT_maxH⟩ := Finset.exists_max_image Sopt (heavyCard W p) hSopt_ne
  have hOPT : W.IsMaxNashWelfare OPT := (Finset.mem_filter.1 hOPT_mem).2
  have hOPT_max : ∀ B : BundleAllocation n m, W.IsMaxNashWelfare B →
      heavyCard W p B ≤ heavyCard W p OPT := fun B hB =>
    hOPT_maxH B (Finset.mem_filter.2 ⟨Finset.mem_univ _, hB⟩)
  -- |A_m^H| ≤ |OPT^H| ≤ |A_0^H|!
  have hle_m : heavyCard W p (seq m) ≤ heavyCard W p OPT :=
    theorem_9_oneCase_gen h2v hp hn (hinv_all m) hstop_m hOPT hOPT_max
  have hge_0 : heavyCard W p OPT ≤ heavyCard W p (seq 0) := by
    rw [heavyCard_eq_card_heavyPart, heavyCard_eq_card_heavyPart]
    refine Finset.card_le_card fun g hg => ?_
    obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hg
    exact hinit_all g ⟨i, (mem_heavyPart_bundle.1 hi).2⟩
  -- Discrete intermediate value theorem: ∃ r ≤ m with heavyCard (seq r) = heavyCard OPT!
  have hex_r : ∃ r ≤ m, heavyCard W p (seq r) = heavyCard W p OPT := by
    suffices h : ∀ k ≤ m, heavyCard W p (seq k) ≤ heavyCard W p OPT →
        ∃ r ≤ k, heavyCard W p (seq r) = heavyCard W p OPT from h m le_rfl hle_m
    intro k
    induction k with
    | zero => intro _ hle0; exact ⟨0, le_rfl, le_antisymm hle0 hge_0⟩
    | succ k ih =>
      intro hk hle_succ
      by_cases hle_k : heavyCard W p (seq k) ≤ heavyCard W p OPT
      · obtain ⟨r, hrk, heq⟩ := ih (by omega) hle_k
        exact ⟨r, by omega, heq⟩
      · rcases hstep_card k with ⟨_, hdrop⟩ | ⟨_, heq⟩
        · exact ⟨k + 1, le_rfl, by omega⟩
        · rw [heq] at hle_succ; exact absurd hle_succ hle_k
  obtain ⟨r, hrm, hr_card⟩ := hex_r
  -- By exists_opt_with_heavyPart, there is an optimal OPT' with heavyPart OPT' = heavyPart (seq r)!
  obtain ⟨OPT', hOPT', hH_eq⟩ := exists_opt_with_heavyPart h2v hp hOPT (hinv_all r).lexmax
    (by rw [← heavyCard_eq_card_heavyPart, hr_card])
  -- Both seq r and OPT' have the exact same heavyPart and satisfy water-filling → same profile!
  have hp_cast : (p.toNat : ℤ) = p := Int.toNat_of_nonneg (by omega)
  let hNat : Fin n → ℕ := fun i => heavyDegree W p OPT' i * p.toNat
  let l1 : Fin n → ℕ := fun i => (lightBundle W p (seq r) i).card
  let l2 : Fin n → ℕ := fun i => (lightBundle W p OPT' i).card
  have hval1 (i : Fin n) : W.bundleVal i ((seq r).bundle i) = ((hNat i + l1 i : ℕ) : ℤ) := by
    rw [bundleVal_eq_heavy_add_light h2v (seq r) i, heavyDegree_eq_card_heavyPart, ← hH_eq,
      ← heavyDegree_eq_card_heavyPart]
    simp [hNat, l1, hp_cast]
  have hval2 (i : Fin n) : W.bundleVal i (OPT'.bundle i) = ((hNat i + l2 i : ℕ) : ℤ) := by
    rw [bundleVal_eq_heavy_add_light h2v OPT' i]
    simp [hNat, l2, hp_cast]
  have hsum_l : ∑ i : Fin n, l1 i = ∑ i : Fin n, l2 i := by
    rw [← lightCard_eq_sum W p (seq r), ← lightCard_eq_sum W p OPT']
    have h1 := heavyCard_add_lightCard_of_isComplete W p (hinv_all r).complete
    have h2 := heavyCard_add_lightCard_of_isComplete W p hOPT'.1
    have hHcard_eq : heavyCard W p (seq r) = heavyCard W p OPT' := by
      rw [heavyCard_eq_card_heavyPart, heavyCard_eq_card_heavyPart, hH_eq]
    omega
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
  have hwf1 : ∀ i : Fin n, 0 < l1 i →
      hNat i + l1 i ≤
        (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j => hNat j + l1 j) + 1 := by
    intro i hi
    have h1 := (hinv_all r).oneStep i (Finset.card_pos.1 hi)
    rw [← minUtility_eq_first_of_monotone (hinv_all r).neatOrder, hval1 i,
      hmin_cast (seq r) (fun j => hNat j + l1 j) hval1] at h1
    omega
  have hwf2 : ∀ i : Fin n, 0 < l2 i →
      hNat i + l2 i ≤
        (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j => hNat j + l2 j) + 1 := by
    intro i hi
    have h1 := corollary_1_light_bundles h2v hp hn hOPT' (Finset.card_pos.1 hi)
    rw [hval2 i, hmin_cast OPT' (fun j => hNat j + l2 j) hval2] at h1
    rcases h1 with h | h <;> omega
  have hsorted := waterFilling_sortedVec_eq hn hNat l1 l2 hsum_l hwf1 hwf2
  have hprof' :
      sortedVec (fun i => W.bundleVal i ((seq r).bundle i)) =
        sortedVec (fun i => W.bundleVal i (OPT'.bundle i)) := by
    have hf1 : (fun i => W.bundleVal i ((seq r).bundle i)) = fun i => ((hNat i + l1 i : ℕ) : ℤ) :=
      funext hval1
    have hf2 : (fun i => W.bundleVal i (OPT'.bundle i)) = fun i => ((hNat i + l2 i : ℕ) : ℤ) :=
      funext hval2
    rw [hf1, hf2,
      sortedVec_map_strictMono (fun k : ℕ => (k : ℤ)) (fun _ _ h => Nat.cast_lt.2 h),
      sortedVec_map_strictMono (fun k : ℕ => (k : ℤ)) (fun _ _ h => Nat.cast_lt.2 h), hsorted]
  obtain ⟨τ, hτ⟩ := exists_perm_of_sortedVec_eq hprof'
  have hseq_r_opt : W.IsMaxNashWelfare (seq r) :=
    isMaxNashWelfare_of_leMNW hOPT' (hinv_all r).complete
      (leMNW_of_perm_le τ fun i => (hτ i).ge)
  have hseq_m_opt : W.IsMaxNashWelfare (seq m) :=
    isMaxNashWelfare_of_leMNW hseq_r_opt (hinv_all m).complete (hle_mono hrm)
  exact ⟨hstop_m, ⟨r, hrm, OPT', hOPT', hH_eq.symm⟩, hseq_m_opt⟩

private theorem phase3State_seq_correct {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p) (hn : 0 < n) :
    (W.bundleVal (phase3Order W p hn ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        ((phase3State W p hn m).bundle (phase3Order W p hn ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) ≤
      p * W.bundleVal (phase3Order W p hn ⟨0, hn⟩)
        ((phase3State W p hn m).bundle (phase3Order W p hn ⟨0, hn⟩)) + p) ∧
    (∃ r ≤ m, ∃ OPT : BundleAllocation n m,
      W.IsMaxNashWelfare OPT ∧
        heavyPart W p (phase3State W p hn r) = heavyPart W p OPT) ∧
    W.IsMaxNashWelfare (phase3State W p hn m) := by
  have hbase : Phase3Inv W p hn (phase3Order W p hn) (phase3State W p hn 0) :=
    (lemma_6_phase3_invariants h2v hp hn 0).1
  have hinit_all : ∀ g : Fin m, (∃ i : Fin n, W.weight i g = p) →
      g ∈ (heavyPart W p (phase3State W p hn 0)).allocatedGoods := by
    intro g hg
    have hH := (phase2Alloc_spec h2v hn).2.1
    rw [phase3State_zero, hH, phase1Alloc_eq_binaryMaxNSW]
    exact (binaryMaxNSW_spec W p).2.1 g hg
  have hsteps : ∀ r : ℕ, IsPhase3Step W p hn (phase3Order W p hn)
      (phase3State W p hn r) (phase3State W p hn (r + 1)) := fun r => by
    rw [phase3State_succ]
    exact isPhase3Step_phase3Step (W := W) (p := p) hp hn
      (σ := phase3Order W p hn) (A := phase3State W p hn r)
  exact phase3_seq_correct h2v hp hn hbase hinit_all hsteps

/-- **Theorem 9** (`\label{oneCase}`, `main.tex:753-755`): If `OPT` maximizes Nash social welfare
and subject to that maximizes `|OPT^H|`, then the output `A = twoValueMaxNSW W p hn` of
Algorithm 2 satisfies `|A^H| ≤ |OPT^H|`. -/
theorem theorem_9_oneCase {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p) (hn : 0 < n)
    {OPT : BundleAllocation n m} (hOPT : W.IsMaxNashWelfare OPT)
    (hOPT_maxH : ∀ B : BundleAllocation n m, W.IsMaxNashWelfare B →
      heavyCard W p B ≤ heavyCard W p OPT) :
    heavyCard W p (twoValueMaxNSW W p hn) ≤ heavyCard W p OPT := by
  rw [twoValueMaxNSW_eq_phase3State]
  exact theorem_9_oneCase_gen h2v hp hn (lemma_6_phase3_invariants h2v hp hn m).1
    (phase3State_seq_correct h2v hp hn).1 hOPT hOPT_maxH

/-- **Corollary 4** (`\label{meetingOPT}`, `main.tex:805-807`): There exists a round `r ≤ m` of
Phase 3 of Algorithm 2 and an MNW-optimal allocation `OPT` such that
`(phase3State W p hn r)^H = OPT^H`. -/
theorem corollary_4_meetingOPT {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p) (hn : 0 < n) :
    ∃ r ≤ m, ∃ OPT : BundleAllocation n m,
      W.IsMaxNashWelfare OPT ∧
        heavyPart W p (phase3State W p hn r) = heavyPart W p OPT :=
  (phase3State_seq_correct h2v hp hn).2.1

/-- **Main Exactness Theorem (Algorithm 2)**: For every integral 2-value instance (`1 ≤ p`,
`0 < n`), `twoValueMaxNSW W p hn` outputs an allocation maximizing Nash social welfare
(`IsMaxNashWelfare`). -/
theorem twoValueMaxNSW_isMaxNashWelfare {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p) (hn : 0 < n) :
    W.IsMaxNashWelfare (twoValueMaxNSW W p hn) := by
  rw [twoValueMaxNSW_eq_phase3State]
  exact (phase3State_seq_correct h2v hp hn).2.2

/-- Real geometric-mean NSW optimality of `twoValueMaxNSW`: for every complete allocation `B`,
`nashSocialWelfare (toRealValuation W) B` is at most
`nashSocialWelfare (toRealValuation W) (twoValueMaxNSW W p hn)`. -/
theorem twoValueMaxNSW_maximizes_nsw {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) (hp : 1 ≤ p) (hn : 0 < n)
    {B : BundleAllocation n m} (hB : B.IsComplete) :
    nashSocialWelfare (toRealValuation W) B ≤
      nashSocialWelfare (toRealValuation W) (twoValueMaxNSW W p hn) :=
  nashSocialWelfare_le_of_isMaxNashWelfare hn
    (isMaxNashWelfare_toReal_iff.2 (twoValueMaxNSW_isMaxNashWelfare h2v hp hn)) hB

end MainCorrectness

end Papers.arxiv_2106_14816

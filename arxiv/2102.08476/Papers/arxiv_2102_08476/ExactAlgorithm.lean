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
public import CslibFrontier.Computability.Streaming.Basic
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Exact Streaming Algorithm (`arXiv:2102.08476`, Section 3)

This module formalizes Section 3 of McGregor, Tench, and Vu (`arXiv:2102.08476`), proving that
both `Max Coverage` and `Max Unique Coverage` admit deterministic single-pass streaming algorithms
using `Õ(d^{d+1} k^d)` bits of memory when every input set has size at most `d`.

## Source note (threshold exponent repair)

Step 3 of the algorithm (`main.tex:254`) and the proof of the space lemma (`main.tex:337`) write
threshold `(b + 1) ^ (d - |T|)` for sets of size `a ≤ d`, whereas `lem:supsub` (`main.tex:264`)
uses `(b + 1) ^ (a - |T|)`. Under the literal exponent `d - |T|`, the stored kernel can contain
`d * (b + 1) ^ d` sets (`(d * (d + 1) / 2) * (b + 1) ^ d` total elements), exceeding the claimed
`|X| = O(d^d k^d)` and `Õ(d^{d+1} k^d)` bounds as `d → ∞` (witnessed by
`literalExactKernel_counterexample`). Replacing `d - |T|` with `a - |T|` makes `lem:supsub` apply
literally, bounds `|X| ≤ ∑_{a=0}^d (b + 1)^a ≤ 2 (b + 1)^d` (for `b ≥ 1`), achieves `Õ(d^{d+1} k^d)`
space, and preserves exact optimality for both `Max Coverage` and `Max Unique Coverage`.

## Main definitions

* `exactKernelStep`, `exactKernel`: deterministic one-pass exact kernelizer (repaired `a - |T|`).
* `exactMCAlg`, `exactUCAlg`: deterministic `Cslib.Streaming.Algorithm` realizations.
* `literalExactKernelStep`, `literalExactKernel`: literal `d - |T|` variant from `main.tex:254`.

## Main results

* `lemma_supsub`: combinatorial superset/avoidance lemma (`lem:supsub`, `main.tex:262-265`).
* `claim_exact_mc`, `claim_exact_uc`: replacement step (`claim:exact`, `main.tex:291-293`).
* `theorem_exact_kernel_mc`, `theorem_exact_kernel_uc`: exact kernel optimality (`thm:exact`,
  `main.tex:279-282`).
* `exactKernel_card_le`, `exactKernel_space_bound`: space lemma (`main.tex:334-336`).
* `theorem_exact_mc`, `theorem_exact_uc`: deterministic streaming theorems (`theorem:exact`,
  `main.tex:342-344`).
* `literalExactKernel_counterexample`: public counterexample to the literal `d - |T|` space bound.
-/

public section

namespace Papers.arxiv_2102_08476

open Finset Cslib.Streaming

section CombinatorialLemma

variable {α : Type*} [DecidableEq α]

/-- **Lemma `lem:supsub` (`main.tex:262-265`)**: Let `W` be a collection of distinct `a`-element
sets such that every `T ⊆ covered W` with `#T ≤ a` is contained in at most `(b + 1) ^ (a - #T)`
sets of `W`, and let `Tstar ⊆ covered W` (`#Tstar ≤ a`) attain equality. Then for every set `B`
disjoint from `Tstar` with `#B ≤ b`, there exists `Y ∈ W` containing `Tstar` and disjoint from `B`.
-/
theorem lemma_supsub {W : Finset (Finset α)} {a b : ℕ}
    (hW : ∀ S ∈ W, S.card = a)
    (hupper : ∀ T : Finset α, T ⊆ covered W → T.card ≤ a →
      (W.filter fun S => T ⊆ S).card ≤ (b + 1) ^ (a - T.card))
    {Tstar : Finset α} (hTsub : Tstar ⊆ covered W) (hTcard : Tstar.card ≤ a)
    (hTtight : (W.filter fun S => Tstar ⊆ S).card = (b + 1) ^ (a - Tstar.card))
    {B : Finset α} (hBdisj : Disjoint B Tstar) (hBcard : B.card ≤ b) :
    ∃ Y ∈ W, Tstar ⊆ Y ∧ Disjoint Y B := by
  by_cases hTa : Tstar.card = a
  · have h1 : (W.filter fun S => Tstar ⊆ S).card = 1 := by
      rw [hTtight, hTa, Nat.sub_self, pow_zero]
    obtain ⟨Y, hY⟩ := card_pos.mp (by omega : 0 < (W.filter fun S => Tstar ⊆ S).card)
    obtain ⟨hYW, hTY⟩ := mem_filter.mp hY
    have hEq : Tstar = Y := eq_of_subset_of_card_le hTY (by rw [hW Y hYW, hTa])
    exact ⟨Y, hYW, hTY, hEq ▸ hBdisj.symm⟩
  · have hTlt : Tstar.card < a := lt_of_le_of_ne hTcard hTa
    let W' := W.filter fun S => Tstar ⊆ S
    let bad := W'.filter fun Y => ¬Disjoint Y B
    have hbad_sub : bad ⊆ B.biUnion fun x => W.filter fun S => insert x Tstar ⊆ S := by
      intro Y hY
      obtain ⟨hYW', hnd⟩ := mem_filter.mp hY
      obtain ⟨hYW, hTY⟩ := mem_filter.mp hYW'
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨x, hxY, hxB⟩ := hnd
      exact mem_biUnion.mpr ⟨x, hxB, mem_filter.mpr ⟨hYW, insert_subset hxY hTY⟩⟩
    have hper : ∀ x ∈ B, (W.filter fun S => insert x Tstar ⊆ S).card ≤
        (b + 1) ^ (a - Tstar.card - 1) := by
      intro x hxB
      have hxT : x ∉ Tstar := disjoint_left.mp hBdisj hxB
      have hcard_ins : (insert x Tstar).card = Tstar.card + 1 := card_insert_of_notMem hxT
      by_cases hxW : x ∈ covered W
      · have hsub : insert x Tstar ⊆ covered W := insert_subset hxW hTsub
        have hle := hupper (insert x Tstar) hsub (by omega)
        rwa [hcard_ins, show a - (Tstar.card + 1) = a - Tstar.card - 1 by omega] at hle
      · have hempty : (W.filter fun S => insert x Tstar ⊆ S) = ∅ := by
          rw [filter_eq_empty_iff]
          intro S hSW hsub
          exact hxW (mem_covered.mpr ⟨S, hSW, hsub (mem_insert_self x Tstar)⟩)
        rw [hempty, card_empty]
        exact Nat.zero_le _
    have hbad_card : bad.card ≤ b * (b + 1) ^ (a - Tstar.card - 1) := by
      calc bad.card
          ≤ (B.biUnion fun x => W.filter fun S => insert x Tstar ⊆ S).card := card_le_card hbad_sub
        _ ≤ ∑ x ∈ B, (W.filter fun S => insert x Tstar ⊆ S).card := card_biUnion_le
        _ ≤ ∑ _x ∈ B, (b + 1) ^ (a - Tstar.card - 1) := sum_le_sum hper
        _ = B.card * (b + 1) ^ (a - Tstar.card - 1) := by simp
        _ ≤ b * (b + 1) ^ (a - Tstar.card - 1) := Nat.mul_le_mul_right _ hBcard
    have hW'_card : W'.card = (b + 1) * (b + 1) ^ (a - Tstar.card - 1) := by
      have hsub_eq : (a - Tstar.card - 1) + 1 = a - Tstar.card := by omega
      change (W.filter fun S => Tstar ⊆ S).card = (b + 1) * (b + 1) ^ (a - Tstar.card - 1)
      rw [hTtight]
      conv_lhs => rw [← hsub_eq]
      exact pow_succ' (b + 1) (a - Tstar.card - 1)
    have hpos_pow : 0 < (b + 1) ^ (a - Tstar.card - 1) := Nat.pow_pos (Nat.succ_pos b)
    have hbad_lt : bad.card < W'.card := by
      calc bad.card ≤ b * (b + 1) ^ (a - Tstar.card - 1) := hbad_card
        _ < (b + 1) * (b + 1) ^ (a - Tstar.card - 1) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b) hpos_pow
        _ = W'.card := hW'_card.symm
    have hdiff_pos : 0 < (W' \ bad).card := by
      have hsub : bad ⊆ W' := filter_subset _ _
      rw [card_sdiff_of_subset hsub]
      omega
    obtain ⟨Y, hY⟩ := card_pos.mp hdiff_pos
    obtain ⟨hYW', hYnbad⟩ := mem_sdiff.mp hY
    obtain ⟨hYW, hTY⟩ := mem_filter.mp hYW'
    have hdisj : Disjoint Y B := by
      by_contra hnd
      exact hYnbad (mem_filter.mpr ⟨hYW', hnd⟩)
    exact ⟨Y, hYW, hTY, hdisj⟩

/-- Helper decomposition for `Max Coverage`: inserting `Z` into `O'` adds `#(Z \ covered O')`
newly covered elements. -/
private theorem card_covered_insert_eq (O' : Finset (Finset α)) (Z : Finset α) :
    (covered (insert Z O')).card = (covered O').card + (Z \ covered O').card := by
  have hunion : covered (insert Z O') = covered O' ∪ (Z \ covered O') := by
    ext x
    simp only [mem_covered, mem_insert, mem_union, mem_sdiff]
    constructor
    · rintro ⟨T, rfl | hTO', hxT⟩
      · by_cases hx : ∃ U ∈ O', x ∈ U
        · exact Or.inl hx
        · exact Or.inr ⟨hxT, hx⟩
      · exact Or.inl ⟨T, hTO', hxT⟩
    · rintro (⟨T, hTO', hxT⟩ | ⟨hxZ, _⟩)
      · exact ⟨T, Or.inr hTO', hxT⟩
      · exact ⟨Z, Or.inl rfl, hxZ⟩
  rw [hunion, card_union_of_disjoint disjoint_sdiff_self_right]

/-- Helper decomposition for `Max Unique Coverage`: inserting `Z ∉ O'` into `O'` produces the
disjoint union `(uniquelyCovered O' \ Z) ∪ (Z \ covered O')`. -/
private theorem card_uniquelyCovered_insert_eq {O' : Finset (Finset α)} {Z : Finset α}
    (hZO' : Z ∉ O') :
    (uniquelyCovered (insert Z O')).card =
      (uniquelyCovered O' \ Z).card + (Z \ covered O').card := by
  have hunion : uniquelyCovered (insert Z O') =
      (uniquelyCovered O' \ Z) ∪ (Z \ covered O') := by
    ext x
    simp only [mem_uniquelyCovered, multiplicity_insert_of_notMem hZO', mem_union, mem_sdiff]
    by_cases hxZ : x ∈ Z
    · simp only [hxZ, ↓reduceIte, not_true_eq_false, and_false, false_or, true_and]
      constructor
      · intro hcard hxO'
        obtain ⟨T, hTO', hxT⟩ := mem_covered.mp hxO'
        have hpos : 0 < multiplicity O' x := by
          have h1 : 1 ≤ multiplicity O' x := by
            by_contra h0
            have hz : multiplicity O' x = 0 := by omega
            have hmem : x ∈ covered O' := mem_covered.mpr ⟨T, hTO', hxT⟩
            have : multiplicity (insert T (O'.erase T)) x =
                multiplicity (O'.erase T) x + 1 := by
              rw [multiplicity_insert_of_notMem (notMem_erase T O'), ite_eq_left hxT]
            rw [insert_erase hTO'] at this
            omega
          exact h1
        omega
      · intro hno
        rw [multiplicity_eq_zero_of_notMem_covered hno]
    · simp only [hxZ, ↓reduceIte, add_zero, not_false_eq_true, and_true, false_and, or_false]
  have hdisj : Disjoint (uniquelyCovered O' \ Z) (Z \ covered O') :=
    disjoint_left.mpr fun _ hx₁ hx₂ => (mem_sdiff.mp hx₁).2 (mem_sdiff.mp hx₂).1
  rw [hunion, card_union_of_disjoint hdisj]

/-- **Claim `claim:exact` (`main.tex:291-293`)** (simultaneous replacement for both `Max Coverage`
and `Max Unique Coverage`): given a collection `O` of at most `k` sets of size `≤ d`, a set
`S ∈ O` of size `a`, and an `a`-uniform collection `Xa` satisfying the `(b + 1) ^ (a - |T|)`
invariant (`b = d * (k - 1)`) with a tight subset `Tstar ⊆ S`, there exists `Y ∈ Xa` such that
replacing `S` by `Y` in `O` neither decreases `covered` nor decreases `uniquelyCovered`. -/
theorem claim_exact {O Xa : Finset (Finset α)} {d k a : ℕ}
    (hOk : O.card ≤ k) (hOd : ∀ U ∈ O, U.card ≤ d)
    {S : Finset α} (hSO : S ∈ O) (hSa : S.card = a)
    (hXa : ∀ U ∈ Xa, U.card = a)
    (hupper : ∀ T : Finset α, T ⊆ covered Xa → T.card ≤ a →
      (Xa.filter fun U => T ⊆ U).card ≤ (d * (k - 1) + 1) ^ (a - T.card))
    {Tstar : Finset α} (hTsubS : Tstar ⊆ S)
    (hTtight : (Xa.filter fun U => Tstar ⊆ U).card = (d * (k - 1) + 1) ^ (a - Tstar.card)) :
    ∃ Y ∈ Xa,
      (covered O).card ≤ (covered (insert Y (O.erase S))).card ∧
      (uniquelyCovered O).card ≤ (uniquelyCovered (insert Y (O.erase S))).card := by
  let O' := O.erase S
  have hSO' : S ∉ O' := notMem_erase S O
  have hOeq : insert S O' = O := insert_erase hSO
  have hTcard : Tstar.card ≤ a := hSa ▸ card_le_card hTsubS
  have hTsubXa : Tstar ⊆ covered Xa := by
    have hpos : 0 < (Xa.filter fun U => Tstar ⊆ U).card := by
      rw [hTtight]
      exact Nat.pow_pos (Nat.succ_pos _)
    obtain ⟨U, hU⟩ := card_pos.mp hpos
    obtain ⟨hUXa, hTU⟩ := mem_filter.mp hU
    exact hTU.trans fun x hx => mem_covered.mpr ⟨U, hUXa, hx⟩
  let B := covered O' \ S
  have hBdisj : Disjoint B Tstar :=
    disjoint_left.mpr fun x hxB hxT => (mem_sdiff.mp hxB).2 (hTsubS hxT)
  have hBcard : B.card ≤ d * (k - 1) := by
    have hO'card : O'.card ≤ k - 1 := by
      have h1 : O'.card = O.card - 1 := card_erase_of_mem hSO
      omega
    calc B.card ≤ (covered O').card := card_le_card sdiff_subset
      _ ≤ ∑ U ∈ O', U.card := card_covered_le_sum_card O'
      _ ≤ ∑ _U ∈ O', d := sum_le_sum fun U hU => hOd U (mem_of_mem_erase hU)
      _ = O'.card * d := by simp
      _ ≤ (k - 1) * d := Nat.mul_le_mul_right d hO'card
      _ = d * (k - 1) := mul_comm _ _
  obtain ⟨Y, hYXa, _, hYB⟩ :=
    lemma_supsub hXa hupper hTsubXa hTcard hTtight hBdisj hBcard
  have hYa : Y.card = a := hXa Y hYXa
  -- Any element in `Y ∩ covered O'` must lie in `S` (otherwise it would lie in `B`).
  have hinter_sub : Y ∩ covered O' ⊆ S ∩ covered O' := by
    intro x hx
    obtain ⟨hxY, hxO'⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨?_, hxO'⟩
    by_contra hxS
    exact disjoint_left.mp hYB hxY (mem_sdiff.mpr ⟨hxO', hxS⟩)
  -- Consequently `Y ∉ O'` (otherwise `Y ⊆ S` with `#Y = #S`, forcing `Y = S ∈ O'`, contradiction).
  have hYO' : Y ∉ O' := by
    intro hmem
    have hYsubO' : Y ⊆ covered O' := fun x hx => mem_covered.mpr ⟨Y, hmem, hx⟩
    have hYsubS : Y ⊆ S := fun x hx =>
      (mem_inter.mp (hinter_sub (mem_inter.mpr ⟨hx, hYsubO' hx⟩))).1
    have hYS : Y = S := eq_of_subset_of_card_le hYsubS (by rw [hYa, hSa])
    exact hSO' (hYS ▸ hmem)
  -- Compare `#(S \ covered O')` vs `#(Y \ covered O')`.
  have hsdiff_le : (S \ covered O').card ≤ (Y \ covered O').card := by
    have h1 : (S \ covered O').card + (S ∩ covered O').card = S.card :=
      card_sdiff_add_card_inter S (covered O')
    have h2 : (Y \ covered O').card + (Y ∩ covered O').card = Y.card :=
      card_sdiff_add_card_inter Y (covered O')
    have h3 : (Y ∩ covered O').card ≤ (S ∩ covered O').card := card_le_card hinter_sub
    omega
  -- Compare `#(uniquelyCovered O' \ S)` vs `#(uniquelyCovered O' \ Y)`.
  have huc_sdiff_le : (uniquelyCovered O' \ S).card ≤ (uniquelyCovered O' \ Y).card := by
    refine card_le_card fun x hx => ?_
    obtain ⟨hxuc, hxS⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hxuc, fun hxY => hxS ?_⟩
    have hxO' : x ∈ covered O' := uniquelyCovered_subset_covered O' hxuc
    exact (mem_inter.mp (hinter_sub (mem_inter.mpr ⟨hxY, hxO'⟩))).1
  refine ⟨Y, hYXa, ?_, ?_⟩
  · change (covered O).card ≤ (covered (insert Y O')).card
    rw [← hOeq, card_covered_insert_eq, card_covered_insert_eq]
    omega
  · change (uniquelyCovered O).card ≤ (uniquelyCovered (insert Y O')).card
    rw [← hOeq, card_uniquelyCovered_insert_eq hSO', card_uniquelyCovered_insert_eq hYO']
    omega

end CombinatorialLemma

/-! ### Exact One-Pass Kernel Algorithm (Repaired Exponent `a - |T|`) -/

section ExactKernel

variable {α : Type*} [DecidableEq α]

/-- Single-step update of the deterministic exact kernelizer (Section 3, repaired threshold
`(b + 1) ^ (|S| - |T|)` matching `lem:supsub`). -/
def exactKernelStep (d k : ℕ) (X : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  let b := d * (k - 1)
  let a := S.card
  let Xa := X.filter fun U => U.card = a
  if a ≤ d ∧ ∀ T ∈ S.powerset, (Xa.filter fun U => T ⊆ U).card < (b + 1) ^ (a - T.card) then
    insert S X
  else X

/-- The stored kernel `X` produced by running `exactKernelStep d k` over stream `s`. -/
def exactKernel (d k : ℕ) (s : List (Finset α)) : Finset (Finset α) :=
  s.foldl (exactKernelStep d k) ∅

theorem exactKernel_nil (d k : ℕ) : exactKernel d k ([] : List (Finset α)) = ∅ := by
  simp [exactKernel]

theorem exactKernel_append_singleton (d k : ℕ) (s : List (Finset α)) (S : Finset α) :
    exactKernel d k (s ++ [S]) = exactKernelStep d k (exactKernel d k s) S := by
  simp [exactKernel, List.foldl_append]

/-- Every set in `exactKernel d k s` came from `s` and has cardinality at most `d`. -/
theorem exactKernel_subset_and_card_le (d k : ℕ) (s : List (Finset α)) :
    exactKernel d k s ⊆ s.toFinset ∧ ∀ U ∈ exactKernel d k s, U.card ≤ d := by
  induction s using List.reverseRecOn with
  | nil => simp [exactKernel]
  | append_singleton s S ih =>
    rw [exactKernel_append_singleton, exactKernelStep]
    split_ifs with h
    · refine ⟨?_, ?_⟩
      · intro U hU
        rcases mem_insert.mp hU with rfl | hUX
        · simp
        · exact List.mem_toFinset.mpr
            (List.mem_append_left [S] (List.mem_toFinset.mp (ih.1 hUX)))
      · intro U hU
        rcases mem_insert.mp hU with rfl | hUX
        · exact h.1
        · exact ih.2 U hUX
    · refine ⟨fun U hU => List.mem_toFinset.mpr
        (List.mem_append_left [S] (List.mem_toFinset.mp (ih.1 hU))), ih.2⟩

/-- Key invariant maintained by `exactKernel`: for every size `a` and every `T`, at most
`(d * (k - 1) + 1) ^ (a - #T)` sets of size `a` in `exactKernel d k s` contain `T`. -/
theorem exactKernel_invariant (d k : ℕ) (s : List (Finset α)) (a : ℕ) (T : Finset α) :
    (((exactKernel d k s).filter fun U => U.card = a).filter fun U => T ⊆ U).card ≤
      (d * (k - 1) + 1) ^ (a - T.card) := by
  induction s using List.reverseRecOn with
  | nil => simp [exactKernel]
  | append_singleton s S ih =>
    rw [exactKernel_append_singleton, exactKernelStep]
    split_ifs with h
    · by_cases hcond : S.card = a ∧ T ⊆ S
      · obtain ⟨hSa, hTS⟩ := hcond
        have hlt := h.2 T (mem_powerset.mpr hTS)
        rw [hSa] at hlt
        have hfil : (((insert S (exactKernel d k s)).filter fun U => U.card = a).filter
            fun U => T ⊆ U) =
            insert S (((exactKernel d k s).filter fun U => U.card = a).filter fun U => T ⊆ U) := by
          ext U
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨⟨rfl | hUX, hUa⟩, hTU⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨⟨hUX, hUa⟩, hTU⟩
          · rintro (rfl | ⟨⟨hUX, hUa⟩, hTU⟩)
            · exact ⟨⟨Or.inl rfl, hSa⟩, hTS⟩
            · exact ⟨⟨Or.inr hUX, hUa⟩, hTU⟩
        rw [hfil]
        exact (card_insert_le _ _).trans hlt
      · have hfil : (((insert S (exactKernel d k s)).filter fun U => U.card = a).filter
            fun U => T ⊆ U) =
            ((exactKernel d k s).filter fun U => U.card = a).filter fun U => T ⊆ U := by
          ext U
          simp only [mem_filter, mem_insert]
          constructor
          · rintro ⟨⟨rfl | hUX, hUa⟩, hTU⟩
            · exact False.elim (hcond ⟨hUa, hTU⟩)
            · exact ⟨⟨hUX, hUa⟩, hTU⟩
          · rintro ⟨⟨hUX, hUa⟩, hTU⟩
            · exact ⟨⟨Or.inr hUX, hUa⟩, hTU⟩
        rw [hfil]
        exact ih
    · exact ih

private theorem exactKernel_prefix_invariant (d k : ℕ) {s : List (Finset α)} (hs : StreamSizeLE d s)
    (j : ℕ) (hj : j ≤ s.length) :
    maxCoverage k (exactKernel d k (s.take j) ∪ (s.drop j).toFinset) =
      maxCoverage k s.toFinset ∧
    maxUniqueCoverage k (exactKernel d k (s.take j) ∪ (s.drop j).toFinset) =
      maxUniqueCoverage k s.toFinset := by
  induction j with
  | zero => simp [exactKernel]
  | succ j ih =>
    have hjlt : j < s.length := Nat.lt_of_succ_le hj
    obtain ⟨ih_mc, ih_uc⟩ := ih (Nat.le_of_lt hjlt)
    set S := s[j]
    have htake : s.take (j + 1) = s.take j ++ [S] := List.take_succ_eq_append_getElem hjlt
    have hdrop : s.drop j = S :: s.drop (j + 1) := List.drop_eq_getElem_cons hjlt
    have hSd : S.card ≤ d := hs S (List.getElem_mem hjlt)
    set Xj := exactKernel d k (s.take j)
    set R := (s.drop (j + 1)).toFinset
    have hMj : exactKernel d k (s.take j) ∪ (s.drop j).toFinset = insert S (Xj ∪ R) := by
      rw [hdrop, List.toFinset_cons]
      ext U
      simp [Xj, R]
    rw [htake, exactKernel_append_singleton, exactKernelStep]
    split_ifs with hadmit
    · -- `S` was added to `X`, so `M_{j+1} = M_j`.
      have hEq : insert S Xj ∪ R = insert S (Xj ∪ R) := by ext U; simp
      rw [hEq, ← hMj]
      exact ⟨ih_mc, ih_uc⟩
    · -- `S` was rejected: there exists a tight `Tstar ⊆ S` in `Xa`.
      have hM_sub : Xj ∪ R ⊆ insert S (Xj ∪ R) := subset_insert S _
      have hTexists : ∃ Tstar ⊆ S,
          ((Xj.filter fun U => U.card = S.card).filter fun U => Tstar ⊆ U).card =
            (d * (k - 1) + 1) ^ (S.card - Tstar.card) := by
        have hnotall : ¬∀ T ∈ S.powerset,
            ((Xj.filter fun U => U.card = S.card).filter fun U => T ⊆ U).card <
              (d * (k - 1) + 1) ^ (S.card - T.card) := fun hall => hadmit ⟨hSd, hall⟩
        push Not at hnotall
        obtain ⟨Tstar, hTp, hge⟩ := hnotall
        have hTsub : Tstar ⊆ S := mem_powerset.mp hTp
        have hle := exactKernel_invariant d k (s.take j) S.card Tstar
        exact ⟨Tstar, hTsub, le_antisymm hle hge⟩
      obtain ⟨Tstar, hTsubS, hTtight⟩ := hTexists
      have hM_le_d : ∀ U ∈ insert S (Xj ∪ R), U.card ≤ d := by
        intro U hU
        rcases mem_insert.mp hU with rfl | hU'
        · exact hSd
        · rcases mem_union.mp hU' with hUX | hUR
          · exact (exactKernel_subset_and_card_le d k (s.take j)).2 U hUX
          · exact hs U (List.mem_of_mem_drop (List.mem_toFinset.mp hUR))
      have hXa_card : ∀ U ∈ Xj.filter fun U => U.card = S.card, U.card = S.card :=
        fun U hU => (mem_filter.mp hU).2
      have hXa_upper : ∀ T : Finset α, T ⊆ covered (Xj.filter fun U => U.card = S.card) →
          T.card ≤ S.card →
          ((Xj.filter fun U => U.card = S.card).filter fun U => T ⊆ U).card ≤
            (d * (k - 1) + 1) ^ (S.card - T.card) :=
        fun T _ _ => exactKernel_invariant d k (s.take j) S.card T
      refine ⟨?_, ?_⟩
      · rw [← ih_mc, hMj]
        apply le_antisymm
        · exact maxCoverage_mono hM_sub
        · obtain ⟨O, hOsub, hOk, hOeq⟩ := exists_opt_maxCoverage k (insert S (Xj ∪ R))
          rw [← hOeq]
          by_cases hSO : S ∈ O
          · obtain ⟨Y, hYXa, hmc, _⟩ :=
              claim_exact hOk (fun U hU => hM_le_d U (hOsub hU)) hSO rfl hXa_card hXa_upper
                hTsubS hTtight
            have hYsub : insert Y (O.erase S) ⊆ Xj ∪ R := by
              intro U hU
              rcases mem_insert.mp hU with rfl | hUe
              · exact mem_union_left R (mem_filter.mp hYXa).1
              · have hUin := hOsub (mem_of_mem_erase hUe)
                rcases mem_insert.mp hUin with rfl | hU'
                · exact False.elim ((ne_of_mem_erase hUe) rfl)
                · exact hU'
            have hYcard : (insert Y (O.erase S)).card ≤ k := by
              calc (insert Y (O.erase S)).card ≤ (O.erase S).card + 1 := card_insert_le _ _
                _ = O.card := by rw [card_erase_of_mem hSO]; have := card_pos.mpr ⟨S, hSO⟩; omega
                _ ≤ k := hOk
            exact hmc.trans (card_covered_le_maxCoverage hYsub hYcard)
          · have hOsub' : O ⊆ Xj ∪ R := fun U hU => by
              rcases mem_insert.mp (hOsub hU) with rfl | hU'
              · exact False.elim (hSO hU)
              · exact hU'
            exact card_covered_le_maxCoverage hOsub' hOk
      · rw [← ih_uc, hMj]
        apply le_antisymm
        · exact maxUniqueCoverage_mono hM_sub
        · obtain ⟨O, hOsub, hOk, hOeq⟩ := exists_opt_maxUniqueCoverage k (insert S (Xj ∪ R))
          rw [← hOeq]
          by_cases hSO : S ∈ O
          · obtain ⟨Y, hYXa, _, huc⟩ :=
              claim_exact hOk (fun U hU => hM_le_d U (hOsub hU)) hSO rfl hXa_card hXa_upper
                hTsubS hTtight
            have hYsub : insert Y (O.erase S) ⊆ Xj ∪ R := by
              intro U hU
              rcases mem_insert.mp hU with rfl | hUe
              · exact mem_union_left R (mem_filter.mp hYXa).1
              · have hUin := hOsub (mem_of_mem_erase hUe)
                rcases mem_insert.mp hUin with rfl | hU'
                · exact False.elim ((ne_of_mem_erase hUe) rfl)
                · exact hU'
            have hYcard : (insert Y (O.erase S)).card ≤ k := by
              calc (insert Y (O.erase S)).card ≤ (O.erase S).card + 1 := card_insert_le _ _
                _ = O.card := by rw [card_erase_of_mem hSO]; have := card_pos.mpr ⟨S, hSO⟩; omega
                _ ≤ k := hOk
            exact huc.trans (card_uniquelyCovered_le_maxUniqueCoverage hYsub hYcard)
          · have hOsub' : O ⊆ Xj ∪ R := fun U hU => by
              rcases mem_insert.mp (hOsub hU) with rfl | hU'
              · exact False.elim (hSO hU)
              · exact hU'
            exact card_uniquelyCovered_le_maxUniqueCoverage hOsub' hOk

/-- **Theorem `thm:exact` (`main.tex:279-282`)**: the exact kernel `exactKernel d k s` preserves
the exact optimal value for both `Max Coverage` and `Max Unique Coverage` on every `d`-bounded
stream `s`. -/
theorem theorem_exact_kernel (d k : ℕ) {s : List (Finset α)} (hs : StreamSizeLE d s) :
    maxCoverage k (exactKernel d k s) = maxCoverage k s.toFinset ∧
    maxUniqueCoverage k (exactKernel d k s) = maxUniqueCoverage k s.toFinset := by
  have h := exactKernel_prefix_invariant d k hs s.length le_rfl
  simpa using h

/-- **Space Lemma (`main.tex:334-336`) — kernel cardinality bound**: for each size `a ≤ d`, the
kernel stores at most `(d * (k - 1) + 1) ^ a` sets of size `a`, hence at most
`∑ a ∈ range (d + 1), (d * (k - 1) + 1) ^ a` sets in total (which is `≤ 2 * (d * (k - 1) + 1) ^ d`
whenever `d * (k - 1) ≥ 1`, i.e. `O((d k)^d)` sets and `Õ(d^{d+1} k^d)` bits). -/
theorem exactKernel_card_size_le (d k : ℕ) (s : List (Finset α)) (a : ℕ) :
    ((exactKernel d k s).filter fun U => U.card = a).card ≤ (d * (k - 1) + 1) ^ a := by
  have h := exactKernel_invariant d k s a ∅
  simpa only [empty_subset, filter_true, card_empty, Nat.sub_zero] using h

theorem exactKernel_card_le (d k : ℕ) (s : List (Finset α)) :
    (exactKernel d k s).card ≤ ∑ a ∈ range (d + 1), (d * (k - 1) + 1) ^ a := by
  have hsub : exactKernel d k s ⊆
      (range (d + 1)).biUnion fun a => (exactKernel d k s).filter fun U => U.card = a := by
    intro U hU
    exact mem_biUnion.mpr ⟨U.card,
      mem_range.mpr (Nat.lt_succ_of_le ((exactKernel_subset_and_card_le d k s).2 U hU)),
      mem_filter.mpr ⟨hU, rfl⟩⟩
  calc (exactKernel d k s).card
      ≤ ((range (d + 1)).biUnion fun a => (exactKernel d k s).filter fun U => U.card = a).card :=
        card_le_card hsub
    _ ≤ ∑ a ∈ range (d + 1), ((exactKernel d k s).filter fun U => U.card = a).card :=
        card_biUnion_le
    _ ≤ ∑ a ∈ range (d + 1), (d * (k - 1) + 1) ^ a :=
        sum_le_sum fun a _ => exactKernel_card_size_le d k s a

/-- Elementary geometric bound: for `B ≥ 2` (in particular `B = d * (k - 1) + 1` whenever
`d ≥ 1` and `k ≥ 2`), `∑ a ∈ range (d + 1), B ^ a ≤ 2 * B ^ d`. -/
theorem sum_pow_le_two_mul_pow {B : ℕ} (hB : 2 ≤ B) (d : ℕ) :
    ∑ a ∈ range (d + 1), B ^ a ≤ 2 * B ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, pow_succ]
    have hmul : 2 * B ^ d ≤ B ^ d * B := by
      calc 2 * B ^ d = B ^ d * 2 := mul_comm _ _
        _ ≤ B ^ d * B := Nat.mul_le_mul_left _ hB
    omega

/-- Deterministic one-pass streaming algorithm for exact `Max Coverage` on `d`-bounded streams. -/
noncomputable def exactMCAlg (d k : ℕ) :
    Algorithm (Finset (Finset α)) (Finset α) (Finset (Finset α)) where
  init := ∅
  update := exactKernelStep d k
  output X := Classical.choose (exists_opt_maxCoverage k X)

/-- Deterministic one-pass streaming algorithm for exact `Max Unique Coverage` on `d`-bounded
streams. -/
noncomputable def exactUCAlg (d k : ℕ) :
    Algorithm (Finset (Finset α)) (Finset α) (Finset (Finset α)) where
  init := ∅
  update := exactKernelStep d k
  output X := Classical.choose (exists_opt_maxUniqueCoverage k X)

/-- Concrete space bound for both `exactMCAlg` and `exactUCAlg` over universe `Fin n`: every
reachable state is a collection of at most `K_max = ∑ a ≤ d, (d * (k - 1) + 1) ^ a` subsets of
`Fin n` each of size at most `d`, giving `b`-bit space whenever
`((n + 1) ^ d + 1) ^ K_max ≤ 2 ^ b` (i.e. `b = O(K_max * d * log n) = Õ(d^{d+1} k^d)` bits). -/
theorem exactKernel_spaceLE (n d k m b : ℕ)
    (hb : ((n + 1) ^ d + 1) ^ (∑ a ∈ range (d + 1), (d * (k - 1) + 1) ^ a) ≤ 2 ^ b) :
    (exactMCAlg (α := Fin n) d k).SpaceLE m b ∧ (exactUCAlg (α := Fin n) d k).SpaceLE m b := by
  classical
  set Kmax := ∑ a ∈ range (d + 1), (d * (k - 1) + 1) ^ a
  let small : Finset (Finset (Fin n)) := Finset.univ.filter fun S => S.card ≤ d
  have hsmall : small.card ≤ (n + 1) ^ d := by
    rw [card_filter_card_le_eq_sum_choose, Fintype.card_fin]
    exact Cslib.sum_range_choose_le_add_one_pow n d
  let T : Finset (Finset (Finset (Fin n))) := small.powerset.filter fun X => X.card ≤ Kmax
  have hTcard : T.card ≤ 2 ^ b := by
    calc T.card = ∑ j ∈ range (Kmax + 1), small.card.choose j :=
          card_filter_powerset_card_le_eq_sum_choose small Kmax
      _ ≤ (small.card + 1) ^ Kmax := Cslib.sum_range_choose_le_add_one_pow small.card Kmax
      _ ≤ ((n + 1) ^ d + 1) ^ Kmax := Nat.pow_le_pow_left (Nat.add_le_add_right hsmall 1) Kmax
      _ ≤ 2 ^ b := hb
  have hreach (s : List (Finset (Fin n))) : exactKernel d k s ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr fun U hU => ?_, exactKernel_card_le d k s⟩
    exact mem_filter.mpr ⟨mem_univ U, (exactKernel_subset_and_card_le d k s).2 U hU⟩
  refine ⟨Algorithm.spaceLE_of_subset_finset (T := T) ?_ hTcard,
    Algorithm.spaceLE_of_subset_finset (T := T) ?_ hTcard⟩
  · rintro _ ⟨s, -, rfl⟩
    exact Finset.mem_coe.mpr (hreach s)
  · rintro _ ⟨s, -, rfl⟩
    exact Finset.mem_coe.mpr (hreach s)

/-- **Theorem `theorem:exact` (`main.tex:342-344`)**: deterministic single-pass streaming
algorithms for exact `Max Coverage` and exact `Max Unique Coverage` on `d`-bounded streams using
`Õ(k^d d^{d+1})` bits of memory. -/
theorem theorem_exact (n d k m b : ℕ)
    (hb : ((n + 1) ^ d + 1) ^ (∑ a ∈ range (d + 1), (d * (k - 1) + 1) ^ a) ≤ 2 ^ b) :
    ((exactMCAlg (α := Fin n) d k).SpaceLE m b ∧
      ∀ s : List (Finset (Fin n)), MaxCoverageExactRel k (StreamSizeLE d) s
        ((exactMCAlg d k).run s)) ∧
    ((exactUCAlg (α := Fin n) d k).SpaceLE m b ∧
      ∀ s : List (Finset (Fin n)), MaxUniqueCoverageExactRel k (StreamSizeLE d) s
        ((exactUCAlg d k).run s)) := by
  obtain ⟨hsp_mc, hsp_uc⟩ := exactKernel_spaceLE n d k m b hb
  refine ⟨⟨hsp_mc, fun s hs => ?_⟩, ⟨hsp_uc, fun s hs => ?_⟩⟩
  · have hspec := Classical.choose_spec (exists_opt_maxCoverage k (exactKernel d k s))
    have hopt := (theorem_exact_kernel d k hs).1
    exact ⟨hspec.1.trans (exactKernel_subset_and_card_le d k s).1, hspec.2.1,
      hspec.2.2.trans hopt⟩
  · have hspec := Classical.choose_spec (exists_opt_maxUniqueCoverage k (exactKernel d k s))
    have hopt := (theorem_exact_kernel d k hs).2
    exact ⟨hspec.1.trans (exactKernel_subset_and_card_le d k s).1, hspec.2.1,
      hspec.2.2.trans hopt⟩

end ExactKernel

/-! ### Literal Threshold Counterexample (`main.tex:254, 337`) -/

section LiteralCounterexample

/-- Literal Step 3 update from `main.tex:254` using threshold `(b + 1) ^ (d - |T|)` instead of
`(b + 1) ^ (|S| - |T|)`. -/
def literalExactKernelStep {α : Type*} [DecidableEq α] (d k : ℕ) (X : Finset (Finset α))
    (S : Finset α) : Finset (Finset α) :=
  let b := d * (k - 1)
  let a := S.card
  let Xa := X.filter fun U => U.card = a
  if a ≤ d ∧ ∀ T ∈ S.powerset, (Xa.filter fun U => T ⊆ U).card < (b + 1) ^ (d - T.card) then
    insert S X
  else X

/-- Kernel stored by the literal `main.tex:254` update rule. -/
def literalExactKernel {α : Type*} [DecidableEq α] (d k : ℕ) (s : List (Finset α)) :
    Finset (Finset α) :=
  s.foldl (literalExactKernelStep d k) ∅

/-- **Counterexample to the literal `main.tex:254, 337` space bound**: for every `d ≥ 1` and
`k ≥ 2` (with `b = d * (k - 1) ≥ 1`), there exists a stream `s` of `d * (b + 1) ^ d` pairwise
disjoint sets of sizes `1, ..., d` on which `literalExactKernel d k s` stores all
`d * (b + 1) ^ d` sets, with total element count
`∑ S ∈ X, #S = (d * (d + 1) / 2) * (b + 1) ^ d` (refuting the `O((b+1)^d)` set count and
`O(d * (b+1)^d)` total-element bound claimed in `main.tex:334-338` as `d → ∞`). -/
theorem literalExactKernel_counterexample (d k : ℕ) :
    let b := d * (k - 1)
    ∃ (α : Type) (_ : DecidableEq α) (s : List (Finset α)),
      StreamSizeLE d s ∧
      (literalExactKernel d k s).card = d * (b + 1) ^ d ∧
      ∑ S ∈ literalExactKernel d k s, S.card = (d * (d + 1) / 2) * (b + 1) ^ d := by
  let b := d * (k - 1)
  let M := (b + 1) ^ d
  -- Universe elements are triples `(a, idx, pos)` with `1 ≤ a ≤ d`, `0 ≤ idx < M`, `0 ≤ pos < a`.
  let α := ℕ × ℕ × ℕ
  let mkSet (a idx : ℕ) : Finset α := (range a).image fun pos => (a, idx, pos)
  have hmk_card (a idx : ℕ) : (mkSet a idx).card = a := by
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2), card_range]
  have hmk_disj {a₁ idx₁ a₂ idx₂ : ℕ} (hne : (a₁, idx₁) ≠ (a₂, idx₂)) :
      Disjoint (mkSet a₁ idx₁) (mkSet a₂ idx₂) := by
    refine disjoint_left.mpr fun x hx₁ hx₂ => ?_
    obtain ⟨_, _, rfl⟩ := mem_image.mp hx₁
    obtain ⟨_, _, hEq⟩ := mem_image.mp hx₂
    exact hne (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj (Prod.mk.inj hEq).2).1).symm
  let pairs : List (ℕ × ℕ) :=
    (List.range d).flatMap fun r => (List.range M).map fun idx => (r + 1, idx)
  let s : List (Finset α) := pairs.map fun p => mkSet p.1 p.2
  have hpairs_nodup : pairs.Nodup := by
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro r _
      exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) List.nodup_range
    · refine List.Pairwise.imp (fun hne x hx₁ hx₂ => ?_) List.nodup_range
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
      obtain ⟨_, _, hEq⟩ := List.mem_map.mp hx₂
      exact hne (by have := (Prod.mk.inj hEq).1; omega)
  have hs_size : StreamSizeLE d s := by
    intro S hS
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hS
    obtain ⟨r, hr, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hp'
    rw [hmk_card]
    have := List.mem_range.mp hr
    omega
  -- Every prefix admits every set in `s` because sets of size `a` are pairwise disjoint and total
  -- count of size `a` is `M = (b + 1) ^ d`.
  have hall_kept : ∀ pref : List (ℕ × ℕ), pref.Nodup →
      (∀ p ∈ pref, 1 ≤ p.1 ∧ p.1 ≤ d ∧ p.2 < M) →
      literalExactKernel d k (pref.map fun p => mkSet p.1 p.2) =
        (pref.map fun p => mkSet p.1 p.2).toFinset := by
    intro pref
    induction pref using List.reverseRecOn with
    | nil => intros; simp [literalExactKernel]
    | append_singleton pref p ih =>
      intro hnodup hmem
      have hpref_nodup : pref.Nodup := (List.nodup_append.mp hnodup).1
      have hp_not_pref : p ∉ pref := fun hp =>
        (List.nodup_append.mp hnodup).2.2 p hp p (List.mem_singleton_self p) rfl
      have hpref_mem : ∀ q ∈ pref, 1 ≤ q.1 ∧ q.1 ≤ d ∧ q.2 < M :=
        fun q hq => hmem q (List.mem_append_left [p] hq)
      have hp_mem := hmem p (List.mem_append_right pref (List.mem_singleton_self p))
      rw [List.map_append, List.map_singleton, literalExactKernel, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      change literalExactKernelStep d k
        (literalExactKernel d k (pref.map fun q => mkSet q.1 q.2)) (mkSet p.1 p.2) = _
      rw [ih hpref_nodup hpref_mem, literalExactKernelStep]
      have hadmit : (mkSet p.1 p.2).card ≤ d ∧
          ∀ T ∈ (mkSet p.1 p.2).powerset,
            ((((pref.map fun q => mkSet q.1 q.2).toFinset.filter
                fun U => U.card = (mkSet p.1 p.2).card)).filter fun U => T ⊆ U).card <
              (b + 1) ^ (d - T.card) := by
        refine ⟨by rw [hmk_card]; exact hp_mem.2.1, fun T hTp => ?_⟩
        by_cases hTe : T = ∅
        · rw [hTe, card_empty, Nat.sub_zero]
          have hsub : (((pref.map fun q => mkSet q.1 q.2).toFinset.filter
                fun U => U.card = (mkSet p.1 p.2).card).filter fun U => ∅ ⊆ U) ⊆
              ((range M).erase p.2).image fun idx => mkSet p.1 idx := by
            intro U hU
            obtain ⟨hU1, _⟩ := mem_filter.mp hU
            obtain ⟨hUin, hUcard⟩ := mem_filter.mp hU1
            obtain ⟨q, hqpref, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hUin)
            rw [hmk_card, hmk_card] at hUcard
            have hq2 : q.2 ≠ p.2 := fun h => hp_not_pref (by
              have hEq : q = p := Prod.ext hUcard h
              exact hEq ▸ hqpref)
            exact mem_image.mpr ⟨q.2, mem_erase.mpr ⟨hq2, mem_range.mpr (hpref_mem q hqpref).2.2⟩,
              by rw [hUcard]⟩
          calc _ ≤ (((range M).erase p.2).image fun idx => mkSet p.1 idx).card := card_le_card hsub
            _ ≤ ((range M).erase p.2).card := card_image_le
            _ = M - 1 := by rw [card_erase_of_mem (mem_range.mpr hp_mem.2.2), card_range]
            _ < (b + 1) ^ d := by
                have hMpos : 0 < M := Nat.pow_pos (Nat.succ_pos b)
                omega
        · obtain ⟨x, hxT⟩ := nonempty_iff_ne_empty.mpr hTe
          have hxS : x ∈ mkSet p.1 p.2 := mem_powerset.mp hTp hxT
          have hempty : (((pref.map fun q => mkSet q.1 q.2).toFinset.filter
                fun U => U.card = (mkSet p.1 p.2).card).filter fun U => T ⊆ U) = ∅ := by
            rw [filter_eq_empty_iff]
            intro U hU hTU
            obtain ⟨q, hqpref, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp hU).1)
            have hne : q ≠ p := fun h => hp_not_pref (h ▸ hqpref)
            exact disjoint_left.mp (hmk_disj hne) (hTU hxT) hxS
          rw [hempty, card_empty]
          exact Nat.pow_pos (Nat.succ_pos b)
      rw [ite_eq_left hadmit]
      simp [List.toFinset_append]
  have hpairs_mem : ∀ p ∈ pairs, 1 ≤ p.1 ∧ p.1 ≤ d ∧ p.2 < M := by
    intro p hp
    obtain ⟨r, hr, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hp'
    have := List.mem_range.mp hr
    have := List.mem_range.mp hidx
    omega
  have hkern : literalExactKernel d k s = s.toFinset := hall_kept pairs hpairs_nodup hpairs_mem
  have hinj_on : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, mkSet p₁.1 p₁.2 = mkSet p₂.1 p₂.2 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hEq
    by_contra hne
    have h1 : (p₁.1, p₁.2, 0) ∈ mkSet p₁.1 p₁.2 :=
      mem_image.mpr ⟨0, mem_range.mpr (hpairs_mem p₁ hp₁).1, rfl⟩
    exact disjoint_left.mp (hmk_disj hne) h1 (hEq ▸ h1)
  have hs_nodup' : s.Nodup := List.Nodup.map_on hinj_on hpairs_nodup
  have hStoFin : s.toFinset = pairs.toFinset.image fun p => mkSet p.1 p.2 := by
    ext U; simp [s]
  have hpairs_fin : pairs.toFinset = (Icc 1 d) ×ˢ range M := by
    ext ⟨a, idx⟩
    simp only [pairs, List.mem_toFinset, List.mem_flatMap, List.mem_range, List.mem_map,
      mem_product, mem_Icc, mem_range]
    constructor
    · rintro ⟨r, hr, idx', hidx', hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨⟨by omega, by omega⟩, hidx'⟩
    · rintro ⟨⟨ha1, had⟩, hidx⟩
      exact ⟨a - 1, by omega, idx, hidx, Prod.ext (by omega) rfl⟩
  have hcard_eq : (literalExactKernel d k s).card = d * (b + 1) ^ d := by
    rw [hkern, List.toFinset_card_of_nodup hs_nodup', List.length_map]
    rw [← List.toFinset_card_of_nodup hpairs_nodup, hpairs_fin, card_product, Nat.card_Icc,
      card_range]
    simp [M]
  have hsum_eq : ∑ S ∈ literalExactKernel d k s, S.card = (d * (d + 1) / 2) * (b + 1) ^ d := by
    rw [hkern, hStoFin, sum_image (fun p₁ hp₁ p₂ hp₂ hEq =>
      hinj_on p₁ (List.mem_toFinset.mp hp₁) p₂ (List.mem_toFinset.mp hp₂) hEq), hpairs_fin,
      sum_product]
    simp_rw [hmk_card, sum_const, card_range, smul_eq_mul]
    rw [← mul_sum, mul_comm]
    congr 1
    have h1 : ∑ a ∈ range (d + 1), a = d * (d + 1) / 2 := by
      simpa [Nat.mul_comm] using Finset.sum_range_id (d + 1)
    have h2 : (range (d + 1)).filter (fun a => a ≠ 0) = Icc 1 d := by
      ext a; simp only [mem_filter, mem_range, mem_Icc]; omega
    have h3 : ∑ a ∈ range (d + 1), a = ∑ a ∈ Icc 1 d, a := by
      rw [← h2, sum_filter]
      exact sum_congr rfl fun a _ => by split_ifs with h <;> simp_all
    omega
  exact ⟨α, inferInstance, s, hs_size, hcard_eq, hsum_eq⟩

end LiteralCounterexample

end Papers.arxiv_2102_08476

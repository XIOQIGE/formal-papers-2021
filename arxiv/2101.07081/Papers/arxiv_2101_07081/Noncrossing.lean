module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fufa Beyene, Roberto Mantaci, "Merging-Free
   Partitions and Run-Sorted Permutations", arXiv:2101.07081, https://arxiv.org/abs/2101.07081.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.PatternOccurrence
public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2101_07081.Basic
public import TauCeti.Combinatorics.NoncrossingPartition.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Sum

/-!
# Non-Crossing Merging-Free Partitions

Block-enumerating polynomial and exact cardinality of non-crossing merging-free set partitions,
concrete crossing and non-crossing examples, and characterization of canonical forms via pattern
`212` avoidance and weak unimodality from Fufa Beyene and Roberto Mantaci,
*Merging-Free Partitions and Run-Sorted Permutations* (`arXiv:2101.07081v2`).

## Main declarations

* `Papers.arxiv_2101_07081.firstBlock_eq_of_noncrossing_isMergingFree_not_same_block`: Case 2
  first-block structure in the block-count polynomial recursion.
* `Papers.arxiv_2101_07081.noncrossingMergingFree_blockPoly` and
  `Papers.arxiv_2101_07081.tauCeti_noncrossingPartition_isMergingFree_blockPoly`: block-count
  generating polynomial of non-crossing merging-free partitions of `Fin n`.
* `Papers.arxiv_2101_07081.card_noncrossingMergingFree_one`,
  `Papers.arxiv_2101_07081.card_noncrossingMergingFree`,
  `Papers.arxiv_2101_07081.card_tauCeti_noncrossingPartition_isMergingFree_one`, and
  `Papers.arxiv_2101_07081.card_tauCeti_noncrossingPartition_isMergingFree`: enumeration by
  powers of `2` on `SetPartition` and `TauCeti.NoncrossingPartition`.
* `Papers.arxiv_2101_07081.Avoids212`, `Papers.arxiv_2101_07081.IsWeaklyUnimodal`,
  `Papers.arxiv_2101_07081.isNoncrossing_iff_avoids212`,
  `Papers.arxiv_2101_07081.avoids212_iff_isWeaklyUnimodal`, and
  `Papers.arxiv_2101_07081.isNoncrossing_iff_isWeaklyUnimodal_of_isMergingFree`:
  characterization via `212`-avoidance (`List.AvoidsWordPattern`) and weak unimodality
  (`IsUnimodalFin`) of canonical forms.
* `Papers.arxiv_2101_07081.exampleCrossingPartition10` and
  `Papers.arxiv_2101_07081.exampleNoncrossingPartition10`: concrete 10-element crossing and
  non-crossing merging-free partitions.

## Source correspondence

* Section 5 (`MFPRSP.tex`, lines 489–553, `arXiv:2101.07081v2`): Example 39, Theorem 40
  (``), Corollary 41, and Proposition 42.

## Formalization notes

None.
-/

namespace Papers.arxiv_2101_07081

open Finset

public section

/-! ### Pattern `212` avoidance, weak unimodality, and RGF characterizations -/

/-- A word `f : Fin n → ℕ` avoids the pattern `212` when `List.ofFn f` avoids `[2, 1, 2]` in the
sense of `List.AvoidsWordPattern`. -/
abbrev Avoids212 {n : ℕ} (f : Fin n → ℕ) : Prop :=
  List.AvoidsWordPattern ([2, 1, 2] : List ℕ) (List.ofFn f)

lemma avoids212_iff {n : ℕ} {f : Fin n → ℕ} :
    Avoids212 f ↔ ∀ a b c : Fin n, a < b → b < c → f a = f c → f b < f a → False := by
  rw [Avoids212, List.avoidsWordPattern_iff_forall]
  constructor
  · intro h a b c hab hbc hfac hfba
    let g0 : Fin 3 → Fin n := fun
      | 0 => a
      | 1 => b
      | 2 => c
    have hg0 : StrictMono g0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.reduceLT] at hij
      · exact hab
      · exact hab.trans hbc
      · exact hbc
    let g1 : Fin ([2, 1, 2] : List ℕ).length → Fin (List.ofFn f).length := fun k =>
      ⟨(g0 k).1, by rw [List.length_ofFn]; exact (g0 k).2⟩
    have hg1 : StrictMono g1 := fun _ _ hk => hg0 hk
    let g : Fin ([2, 1, 2] : List ℕ).length ↪o Fin (List.ofFn f).length :=
      OrderEmbedding.ofStrictMono g1 hg1
    have hget : ∀ k : Fin 3, (List.ofFn f).get (g k) = f (g0 k) := fun k => by
      simp [g, g1]
    have hp : ∀ k : Fin 3, ([2, 1, 2] : List ℕ).get k = match k with
        | 0 => 2 | 1 => 1 | 2 => 2 := fun k => by
      fin_cases k <;> rfl
    refine h g ((List.isOrderIsomorphic_iff_lt_and_eq _ _).2 ⟨?_, ?_⟩)
    · intro i j
      fin_cases i <;> fin_cases j <;> simp only [hget, hp, g0, hfac] <;>
        exact ⟨fun h1 => by omega, fun h2 => by omega⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp only [hget, hp, g0, hfac] <;>
        exact ⟨fun h1 => by omega, fun h2 => by omega⟩
  · intro h g hiso
    have h_lt_eq := (List.isOrderIsomorphic_iff_lt_and_eq _ _).1 hiso
    have hlen : (List.ofFn f).length = n := List.length_ofFn
    let a : Fin n := (g 0).cast hlen
    let b : Fin n := (g 1).cast hlen
    let c : Fin n := (g 2).cast hlen
    have hab : a < b := g.strictMono (by decide : (0 : Fin 3) < 1)
    have hbc : b < c := g.strictMono (by decide : (1 : Fin 3) < 2)
    have h02 := (h_lt_eq.2 0 2).2 rfl
    have h10 := (h_lt_eq.1 1 0).2 (by decide)
    simp only [List.get_eq_getElem, List.getElem_ofFn] at h02 h10
    exact h a b c hab hbc h02 h10

/-- A word `f : Fin n → ℕ` is weakly unimodal if whenever `0 < n`, `f` is unimodal in the sense
of `IsUnimodalFin`. -/
abbrev IsWeaklyUnimodal {n : ℕ} (f : Fin n → ℕ) : Prop :=
  0 < n → IsUnimodalFin f

lemma isWeaklyUnimodal_iff {n : ℕ} {f : Fin n → ℕ} :
    IsWeaklyUnimodal f ↔
      (0 < n → ∃ m : Fin n,
        (∀ i j : Fin n, i ≤ j → j ≤ m → f i ≤ f j) ∧
        (∀ i j : Fin n, m ≤ i → i ≤ j → f j ≤ f i)) := by
  simp only [IsWeaklyUnimodal, isUnimodalFin_iff, isModeOfFin_iff]

private lemma part_eq_of_mem {n : ℕ} {P : SetPartition n} {a b : Fin n} (h : a ∈ P.part b) :
    P.part a = P.part b :=
  P.eq_of_mem_parts (P.part_mem.2 (mem_univ a)) (P.part_mem.2 (mem_univ b))
    (P.mem_part_self.2 (mem_univ a)) h

private lemma partitionOfWord_canonicalForm {n : ℕ} (P : SetPartition n) :
    partitionOfWord (canonicalForm P) = P := by
  refine Finpartition.ext_of_part fun a _ => ?_
  rw [part_partitionOfWord]; ext b
  simp only [mem_filter, mem_univ, true_and, canonicalForm_eq_iff]
  exact ⟨fun h => h ▸ P.mem_part_self.2 (mem_univ b), part_eq_of_mem⟩

/-- A set partition `P` of `Fin n` is non-crossing if and only if its canonical form avoids the
pattern `212`. -/
theorem isNoncrossing_iff_avoids212 {n : ℕ} (P : SetPartition n) :
    P.IsNoncrossing ↔ Avoids212 (canonicalForm P) := by
  rw [Finpartition.isNoncrossing_iff_part, avoids212_iff]
  constructor
  · intro hnc a b c hab hbc hfac hfba
    set d := (P.part b).min' (P.part_nonempty.2 (mem_univ b))
    set ma := (P.part a).min' (P.part_nonempty.2 (mem_univ a))
    have hdma : d < ma := by
      by_contra hge; push Not at hge
      have hle : canonicalForm P a ≤ canonicalForm P b := by
        rw [canonicalForm_def, canonicalForm_def]
        exact card_le_card fun x hx => by
          simp only [mem_filter] at hx ⊢; exact ⟨hx.1, lt_of_lt_of_le hx.2 hge⟩
      exact not_lt_of_ge hle hfba
    have hda : d < a := lt_of_lt_of_le hdma (min'_le _ a (P.mem_part_self.2 (mem_univ a)))
    have hpd : P.part d = P.part b := part_eq_of_mem (min'_mem _ _)
    have hbd : b ∈ P.part d := hpd ▸ P.mem_part_self.2 (mem_univ b)
    have hca : c ∈ P.part a := (canonicalForm_eq_iff P a c).1 hfac ▸ P.mem_part_self.2 (mem_univ c)
    have heq := hnc d (mem_univ d) a (mem_univ a) b hbd c hca hda hab hbc
    exact ne_of_lt hfba ((canonicalForm_eq_iff P b a).2 (hpd.symm.trans heq))
  · intro hav a _ b _ c hc d hd hab hbc hcd
    have hfac : canonicalForm P a = canonicalForm P c :=
      (canonicalForm_eq_iff P a c).2 (part_eq_of_mem hc).symm
    have hfbd : canonicalForm P b = canonicalForm P d :=
      (canonicalForm_eq_iff P b d).2 (part_eq_of_mem hd).symm
    by_contra hne
    have hfne : canonicalForm P a ≠ canonicalForm P b :=
      fun h => hne ((canonicalForm_eq_iff P a b).1 h)
    rcases lt_or_gt_of_ne hfne with hlt | hgt
    · exact hav b c d hbc hcd hfbd (by omega)
    · exact hav a b c hab hbc hfac hgt

private lemma isWeaklyUnimodal_iff_no_valley {n : ℕ} (f : Fin n → ℕ) :
    IsWeaklyUnimodal f ↔
      ∀ i j k : Fin n, i < j → j < k → f j < f i → f j < f k → False := by
  rw [isWeaklyUnimodal_iff]
  constructor
  · intro huni i j k hij hjk hji hjk_val
    rcases huni i.pos with ⟨m, hinc, hdec⟩
    rcases le_total j m with hjm | hmj
    · exact not_lt_of_ge (hinc i j (le_of_lt hij) hjm) hji
    · exact not_lt_of_ge (hdec j k hmj (le_of_lt hjk)) hjk_val
  · intro hnov hn
    have hne : (univ.image f).Nonempty := ⟨f ⟨0, hn⟩, mem_image_of_mem f (mem_univ _)⟩
    rcases mem_image.1 (max'_mem (univ.image f) hne) with ⟨m, _, hfm⟩
    have hmax : ∀ x : Fin n, f x ≤ f m := fun x =>
      hfm ▸ le_max' _ (f x) (mem_image_of_mem f (mem_univ x))
    refine ⟨m, fun i j hij hjm => ?_, fun i j hmi hij => ?_⟩
    · by_contra hgt; push Not at hgt
      exact hnov i j m (lt_of_le_of_ne hij fun h => lt_irrefl _ (h ▸ hgt))
        (lt_of_le_of_ne hjm fun h => not_lt_of_ge (hmax i) (h ▸ hgt))
        hgt (lt_of_lt_of_le hgt (hmax i))
    · by_contra hgt; push Not at hgt
      exact hnov m i j (lt_of_le_of_ne hmi fun h => not_lt_of_ge (hmax j) (h ▸ hgt))
        (lt_of_le_of_ne hij fun h => lt_irrefl _ (h ▸ hgt))
        (lt_of_lt_of_le hgt (hmax j)) hgt

private def IsMergingFreeWord {n : ℕ} (f : Fin n → ℕ) : Prop :=
  ∀ b : Fin n, 1 ≤ f b → (∀ x < b, f x < f b) → ∃ c : Fin n, b < c ∧ f c = f b - 1

private lemma isMergingFree_iff_word {n : ℕ} (P : SetPartition n) :
    IsMergingFree P ↔ IsMergingFreeWord (canonicalForm P) := by
  constructor
  · intro hP b hfb hlr
    have hb_min : b ∈ blockMins P := mem_blockMins_iff.2 fun y hy => by
      by_contra hlt; push Not at hlt
      exact ne_of_lt (hlr y hlt) ((canonicalForm_eq_iff P y b).2 (part_eq_of_mem hy))
    have hb_pmin : (P.part b).min' (P.part_nonempty.2 (mem_univ b)) = b :=
      le_antisymm (min'_le _ b (P.mem_part_self.2 (mem_univ b)))
        (le_min' _ _ _ fun y hy => (mem_blockMins_iff.1 hb_min) y hy)
    set S := {m ∈ blockMins P | m < b}
    have hcardS : canonicalForm P b = #S := by rw [canonicalForm_def, hb_pmin]
    have hSne : S.Nonempty := card_pos.1 (by omega)
    set m₁ := S.max' hSne
    have hm₁S : m₁ ∈ S := max'_mem S hSne
    have hm₁_min : m₁ ∈ blockMins P := (mem_filter.1 hm₁S).1
    have hm₁b : m₁ < b := (mem_filter.1 hm₁S).2
    have hcons : ∀ m ∈ blockMins P, m ≤ m₁ ∨ b ≤ m := fun m hm =>
      (lt_or_ge m b).imp (fun hlt => le_max' S m (mem_filter.2 ⟨hm, hlt⟩)) id
    set c := (P.part m₁).max' (P.part_nonempty.2 (mem_univ m₁))
    have hbc : b < c := (isMergingFree_iff.1 hP) m₁ hm₁_min b hb_min hm₁b hcons
    have hfc_eq : canonicalForm P c = canonicalForm P m₁ :=
      (canonicalForm_eq_iff P c m₁).2 (part_eq_of_mem (max'_mem _ _))
    have hm₁_pmin : (P.part m₁).min' (P.part_nonempty.2 (mem_univ m₁)) = m₁ :=
      le_antisymm (min'_le _ m₁ (P.mem_part_self.2 (mem_univ m₁)))
        (le_min' _ _ _ fun y hy => (mem_blockMins_iff.1 hm₁_min) y hy)
    have herase : S.erase m₁ = {m ∈ blockMins P | m < m₁} := by
      ext x; simp only [S, mem_erase, mem_filter]
      exact ⟨fun ⟨hne, hm, hxb⟩ =>
          ⟨hm, lt_of_le_of_ne (le_max' S x (mem_filter.2 ⟨hm, hxb⟩)) hne⟩,
        fun ⟨hm, hxm₁⟩ => ⟨ne_of_lt hxm₁, hm, lt_trans hxm₁ hm₁b⟩⟩
    have hfm₁ : canonicalForm P m₁ = #S - 1 := by
      rw [canonicalForm_def, hm₁_pmin, ← herase, card_erase_of_mem hm₁S]
    exact ⟨c, hbc, by omega⟩
  · intro hw
    rw [isMergingFree_iff]
    intro m₁ hm₁ m₂ hm₂ hm₁₂ hcons
    have hm₁_pmin : (P.part m₁).min' (P.part_nonempty.2 (mem_univ m₁)) = m₁ :=
      le_antisymm (min'_le _ m₁ (P.mem_part_self.2 (mem_univ m₁)))
        (le_min' _ _ _ fun y hy => (mem_blockMins_iff.1 hm₁) y hy)
    have hm₂_pmin : (P.part m₂).min' (P.part_nonempty.2 (mem_univ m₂)) = m₂ :=
      le_antisymm (min'_le _ m₂ (P.mem_part_self.2 (mem_univ m₂)))
        (le_min' _ _ _ fun y hy => (mem_blockMins_iff.1 hm₂) y hy)
    have hset : {m ∈ blockMins P | m < m₂} = insert m₁ {m ∈ blockMins P | m < m₁} := by
      ext m; simp only [mem_filter, mem_insert]
      exact ⟨fun ⟨hm, hmm₂⟩ => (hcons m hm).elim
          (fun hle => (eq_or_lt_of_le hle).imp id fun hlt => ⟨hm, hlt⟩)
          (fun hge => False.elim (not_lt_of_ge hge hmm₂)),
        by rintro (rfl | ⟨hm, hmm₁⟩); exacts [⟨hm₁, hm₁₂⟩, ⟨hm, lt_trans hmm₁ hm₁₂⟩]⟩
    have hm₁_notMem : m₁ ∉ {m ∈ blockMins P | m < m₁} := fun h => lt_irrefl m₁ (mem_filter.1 h).2
    have hfm₂_eq : canonicalForm P m₂ = canonicalForm P m₁ + 1 := by
      rw [canonicalForm_def, canonicalForm_def, hm₁_pmin, hm₂_pmin, hset,
        card_insert_of_notMem hm₁_notMem]
    have hlr : ∀ x < m₂, canonicalForm P x < canonicalForm P m₂ := fun x hxm₂ => by
      set mx := (P.part x).min' (P.part_nonempty.2 (mem_univ x))
      have hmx_lt : mx < m₂ := lt_of_le_of_lt (min'_le _ x (P.mem_part_self.2 (mem_univ x))) hxm₂
      rw [canonicalForm_def, canonicalForm_def, hm₂_pmin]
      exact card_lt_card ((ssubset_iff_of_subset fun z hz => by
        simp only [mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hmx_lt⟩).2
        ⟨mx, mem_filter.2 ⟨partMin_mem_blockMins P x, hmx_lt⟩,
          fun h => lt_irrefl _ (mem_filter.1 h).2⟩)
    rcases hw m₂ (by omega) hlr with ⟨c, hm₂c, hfc⟩
    have hcp : c ∈ P.part m₁ :=
      (canonicalForm_eq_iff P c m₁).1 (by omega) ▸ P.mem_part_self.2 (mem_univ c)
    exact lt_of_lt_of_le hm₂c (le_max' _ c hcp)

private lemma card_parts_eq_card_image_canonicalForm {n : ℕ} (P : SetPartition n) :
    #P.parts = #(univ.image (canonicalForm P)) := by
  rw [← card_blockMins]
  have himg : (blockMins P).image (canonicalForm P) = univ.image (canonicalForm P) := by
    ext v; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨m, _, hv⟩ => ⟨m, hv⟩, fun ⟨x, hv⟩ =>
      ⟨(P.part x).min' (P.part_nonempty.2 (mem_univ x)), partMin_mem_blockMins P x,
        ((canonicalForm_eq_iff P _ x).2 (part_eq_of_mem (min'_mem _ _))).trans hv⟩⟩
  have hinj : Set.InjOn (canonicalForm P) (blockMins P) := fun m₁ hm₁ m₂ hm₂ heq => by
    rw [mem_coe, mem_blockMins_iff] at hm₁ hm₂
    have hp := (canonicalForm_eq_iff P m₁ m₂).1 heq
    exact le_antisymm (hm₁ m₂ (hp ▸ P.mem_part_self.2 (mem_univ m₂)))
      (hm₂ m₁ (hp.symm ▸ P.mem_part_self.2 (mem_univ m₁)))
  rw [← himg, card_image_of_injOn hinj]

/-- For any merging-free partition `P`, its canonical form avoids `212` if and only if it is
weakly unimodal. -/
theorem avoids212_iff_isWeaklyUnimodal {n : ℕ} {P : SetPartition n} (hP : IsMergingFree P) :
    Avoids212 (canonicalForm P) ↔ IsWeaklyUnimodal (canonicalForm P) := by
  rw [isWeaklyUnimodal_iff_no_valley]
  constructor
  · intro hav i j k hij hjk hji hjk_val
    have hrgf := (isRestrictedGrowth_iff.1 (canonicalForm_isRestrictedGrowth P)).2
    have hmf_w := (isMergingFree_iff_word P).1 hP
    have hno312 : ∀ u v w : Fin n, u < v → v < w →
        canonicalForm P v < canonicalForm P w → canonicalForm P w < canonicalForm P u → False := by
      intro u v w huv hvw hvw_f hwu_f
      rcases hrgf u (canonicalForm P w) hwu_f with ⟨d, hdu, hfd⟩
      exact (avoids212_iff.1 hav) d v w (lt_trans hdu huv) hvw hfd (by omega)
    set S_left := univ.filter fun x : Fin n => x < j ∧ canonicalForm P j < canonicalForm P x
    have hS_ne : S_left.Nonempty := ⟨i, by simp [S_left, hij, hji]⟩
    set a₀ := S_left.max' hS_ne
    have ha₀_mem : a₀ ∈ S_left := max'_mem S_left hS_ne
    simp only [S_left, mem_filter, mem_univ, true_and] at ha₀_mem
    have ha₀_lt_j : a₀.1 < j.1 := ha₀_mem.1
    have hj_lt_k : j.1 < k.1 := hjk
    set a₀' : Fin n := ⟨a₀.1 + 1, by omega⟩
    have ha₀'_le : canonicalForm P a₀' ≤ canonicalForm P j := by
      rcases eq_or_lt_of_le (show a₀.1 + 1 ≤ j.1 by omega) with h_eq | hlt
      · rw [show a₀' = j from Fin.ext h_eq]
      · by_contra hgt; push Not at hgt
        have hlt_fin : a₀' < j := hlt
        exact Nat.not_succ_le_self a₀.1
          (le_max' S_left a₀' (mem_filter.2 ⟨mem_univ _, hlt_fin, hgt⟩))
    have ha₀'_lt_a₀ : canonicalForm P a₀' < canonicalForm P a₀ :=
      lt_of_le_of_lt ha₀'_le ha₀_mem.2
    have ha₀'_lt_k : canonicalForm P a₀' < canonicalForm P k := lt_of_le_of_lt ha₀'_le hjk_val
    have ha₀_lt_k : a₀.1 + 1 < k.1 := by omega
    have hfa₀_lt_fk : canonicalForm P a₀ < canonicalForm P k := by
      rcases lt_trichotomy (canonicalForm P a₀) (canonicalForm P k) with hlt | heq | hgt
      · exact hlt
      · exact False.elim ((avoids212_iff.1 hav) a₀ a₀' k (Nat.lt_succ_self _) ha₀_lt_k heq
          ha₀'_lt_a₀)
      · exact False.elim (hno312 a₀ a₀' k (Nat.lt_succ_self _) ha₀_lt_k ha₀'_lt_k hgt)
    set B_set := univ.filter fun b : Fin n =>
      ∃ a : Fin n, ∃ h : a.1 + 1 < b.1,
        canonicalForm P ⟨a.1 + 1, lt_trans h b.2⟩ < canonicalForm P a ∧
        canonicalForm P a < canonicalForm P b
    have hB_ne : B_set.Nonempty := ⟨k, mem_filter.2 ⟨mem_univ _, a₀, ha₀_lt_k, ha₀'_lt_a₀,
      hfa₀_lt_fk⟩⟩
    set b := B_set.min' hB_ne
    have hb_mem : b ∈ B_set := min'_mem B_set hB_ne
    rcases (mem_filter.1 hb_mem).2 with ⟨a, hab1, hfa1, hfab⟩
    set a' : Fin n := ⟨a.1 + 1, lt_trans hab1 b.2⟩
    have ha_lt_a' : a < a' := Nat.lt_succ_self a.1
    have ha'_lt_b : a' < b := hab1
    have hfa1' : canonicalForm P a' < canonicalForm P a := hfa1
    by_cases hb_lr : ∀ x < b, canonicalForm P x < canonicalForm P b
    · rcases hmf_w b (by omega) hb_lr with ⟨c, hbc, hfc⟩
      rcases eq_or_lt_of_le (show canonicalForm P a ≤ canonicalForm P c by omega) with
        hfac_eq | hfac_lt
      · exact (avoids212_iff.1 hav) a a' c ha_lt_a' (lt_trans ha'_lt_b hbc) hfac_eq hfa1'
      · rcases hrgf b (canonicalForm P c) (by omega) with ⟨d, hdb, hfd⟩
        have hd_le_a' : d.1 ≤ a.1 + 1 := by
          by_contra hgt; push Not at hgt
          exact not_lt_of_ge (min'_le B_set d (mem_filter.2 ⟨mem_univ _, a, hgt, hfa1, by omega⟩))
            hdb
        have hda : d < a := by
          have hne1 : d.1 ≠ a.1 + 1 := fun h => by
            have hda' : d = a' := Fin.ext h
            rw [hda'] at hfd; omega
          have hne0 : d.1 ≠ a.1 := fun h => by
            have hda0 : d = a := Fin.ext h
            rw [hda0] at hfd; omega
          change d.1 < a.1; omega
        exact (avoids212_iff.1 hav) d a' c (lt_trans hda ha_lt_a') (lt_trans ha'_lt_b hbc) hfd
          (by omega)
    · push Not at hb_lr
      rcases hb_lr with ⟨e, heb, hfbe⟩
      have he_le_a' : e.1 ≤ a.1 + 1 := by
        by_contra hgt; push Not at hgt
        exact not_lt_of_ge
          (min'_le B_set e (mem_filter.2 ⟨mem_univ _, a, hgt, hfa1, lt_of_lt_of_le hfab hfbe⟩)) heb
      have hea : e < a := by
        have hne1 : e.1 ≠ a.1 + 1 := fun h => by
          have hea' : e = a' := Fin.ext h
          rw [hea'] at hfbe; omega
        have hne0 : e.1 ≠ a.1 := fun h => by
          have hea0 : e = a := Fin.ext h
          rw [hea0] at hfbe; omega
        change e.1 < a.1; omega
      rcases eq_or_lt_of_le hfbe with hfeb | hfeb_lt
      · exact (avoids212_iff.1 hav) e a' b (lt_trans hea ha_lt_a') ha'_lt_b hfeb.symm (by omega)
      · rcases hrgf e (canonicalForm P b) hfeb_lt with ⟨e', he'e, hfe'⟩
        exact (avoids212_iff.1 hav) e' a' b (lt_trans (lt_trans he'e hea) ha_lt_a') ha'_lt_b
          hfe' (by omega)
  · intro hnov
    rw [avoids212_iff]
    exact fun a b c hab hbc hfac hfba => hnov a b c hab hbc hfba (by omega)

/-- A merging-free partition `P` is non-crossing if and only if `canonicalForm P` is weakly
unimodal. -/
theorem isNoncrossing_iff_isWeaklyUnimodal_of_isMergingFree {n : ℕ} {P : SetPartition n}
    (hP : IsMergingFree P) : P.IsNoncrossing ↔ IsWeaklyUnimodal (canonicalForm P) :=
  (isNoncrossing_iff_avoids212 P).trans (avoids212_iff_isWeaklyUnimodal hP)

/-! ### Enumeration of non-crossing merging-free partitions -/

private def IsNCMFWord {n : ℕ} (f : Fin n → ℕ) : Prop :=
  IsRestrictedGrowth f ∧ Avoids212 f ∧ IsMergingFreeWord f

private def extWord1 {m : ℕ} (g : Fin (m + 1) → ℕ) : Fin (m + 2) → ℕ :=
  Fin.snoc g (g (Fin.last m))

private lemma extWord1_castSucc {m : ℕ} (g : Fin (m + 1) → ℕ) (x : Fin (m + 1)) :
    extWord1 g x.castSucc = g x := Fin.snoc_castSucc _ _ _

private lemma extWord1_last {m : ℕ} (g : Fin (m + 1) → ℕ) :
    extWord1 g (Fin.last (m + 1)) = g (Fin.last m) := Fin.snoc_last _ _

private lemma isNCMFWord_extWord1_iff {m : ℕ} (g : Fin (m + 1) → ℕ) :
    IsNCMFWord (extWord1 g) ↔ IsNCMFWord g := by
  have hcast : ∀ x : Fin (m + 1), extWord1 g x.castSucc = g x := extWord1_castSucc g
  have hlast : extWord1 g (Fin.last (m + 1)) = g (Fin.last m) := extWord1_last g
  constructor
  · rintro ⟨hrgf, hav, hmf⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [isRestrictedGrowth_iff] at hrgf ⊢
      refine ⟨fun _ => by simpa [extWord1] using hrgf.1 (Nat.zero_lt_succ _), fun i v hv => ?_⟩
      rw [← hcast i] at hv
      rcases hrgf.2 i.castSucc v hv with ⟨j, hji, hfj⟩
      obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last
        (ne_of_lt (lt_trans hji (Fin.castSucc_lt_last i)))
      exact ⟨j', Fin.castSucc_lt_castSucc_iff.1 hji, by rwa [hcast] at hfj⟩
    · rw [avoids212_iff] at hav ⊢
      intro a b c hab hbc hfac hfba
      exact hav a.castSucc b.castSucc c.castSucc
        (Fin.castSucc_lt_castSucc_iff.2 hab) (Fin.castSucc_lt_castSucc_iff.2 hbc)
        (by rw [hcast, hcast]; exact hfac) (by rw [hcast, hcast]; exact hfba)
    · intro b hgb hlr
      have hlr' : ∀ x < b.castSucc, extWord1 g x < extWord1 g b.castSucc := fun x hxb => by
        obtain ⟨x', rfl⟩ := Fin.eq_castSucc_of_ne_last
          (ne_of_lt (lt_trans hxb (Fin.castSucc_lt_last b)))
        rw [hcast, hcast]; exact hlr x' (Fin.castSucc_lt_castSucc_iff.1 hxb)
      rcases hmf b.castSucc (by rwa [hcast]) hlr' with ⟨c, hbc, hfc⟩
      by_cases hc : c = Fin.last (m + 1)
      · rw [hc, hlast, hcast] at hfc
        have hb_ne : b ≠ Fin.last m := fun h => by rw [h] at hfc hgb; omega
        exact ⟨Fin.last m, lt_of_le_of_ne (Fin.le_last b) hb_ne, hfc⟩
      · obtain ⟨c', rfl⟩ := Fin.eq_castSucc_of_ne_last hc
        exact ⟨c', Fin.castSucc_lt_castSucc_iff.1 hbc, by rwa [hcast, hcast] at hfc⟩
  · rintro ⟨hrgf, hav, hmf⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [isRestrictedGrowth_iff] at hrgf ⊢
      refine ⟨fun _ => by simpa [extWord1] using hrgf.1 (Nat.zero_lt_succ _), fun i v hv => ?_⟩
      by_cases hi : i = Fin.last (m + 1)
      · rw [hi, hlast] at hv
        rcases hrgf.2 (Fin.last m) v hv with ⟨j, hj, hgj⟩
        exact ⟨j.castSucc, hi ▸ lt_trans (Fin.castSucc_lt_castSucc_iff.2 hj)
          (Fin.castSucc_lt_last _), by rw [hcast]; exact hgj⟩
      · obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last hi
        rw [hcast] at hv
        rcases hrgf.2 i' v hv with ⟨j, hj, hgj⟩
        exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.2 hj, by rw [hcast]; exact hgj⟩
    · rw [avoids212_iff] at hav ⊢
      intro a b c hab hbc hfac hfba
      obtain ⟨a', rfl⟩ := Fin.eq_castSucc_of_ne_last
        (ne_of_lt (lt_of_lt_of_le (lt_trans hab hbc) (Fin.le_last c)))
      obtain ⟨b', rfl⟩ := Fin.eq_castSucc_of_ne_last
        (ne_of_lt (lt_of_lt_of_le hbc (Fin.le_last c)))
      by_cases hc : c = Fin.last (m + 1)
      · rw [hc, hcast, hlast] at hfac
        rw [hcast, hcast] at hfba
        have hb_ne : b' ≠ Fin.last m := fun h => by rw [h] at hfba; omega
        exact hav a' b' (Fin.last m) (Fin.castSucc_lt_castSucc_iff.1 hab)
          (lt_of_le_of_ne (Fin.le_last b') hb_ne) hfac hfba
      · obtain ⟨c', rfl⟩ := Fin.eq_castSucc_of_ne_last hc
        exact hav a' b' c' (Fin.castSucc_lt_castSucc_iff.1 hab)
          (Fin.castSucc_lt_castSucc_iff.1 hbc)
          (by rwa [hcast, hcast] at hfac) (by rwa [hcast, hcast] at hfba)
    · intro b hfb hlr
      have hb_ne : b ≠ Fin.last (m + 1) := fun h => by
        have hlt := hlr (Fin.last m).castSucc (h ▸ Fin.castSucc_lt_last _)
        rw [h, hcast, hlast] at hlt
        exact lt_irrefl _ hlt
      obtain ⟨b', rfl⟩ := Fin.eq_castSucc_of_ne_last hb_ne
      rw [hcast] at hfb
      rcases hmf b' hfb (fun x hx => by
        have h := hlr x.castSucc (Fin.castSucc_lt_castSucc_iff.2 hx)
        rwa [hcast, hcast] at h) with ⟨c', hbc', hgc'⟩
      exact ⟨c'.castSucc, Fin.castSucc_lt_castSucc_iff.2 hbc', by rw [hcast, hcast]; exact hgc'⟩

private lemma card_image_extWord1 {m : ℕ} (g : Fin (m + 1) → ℕ) :
    #(univ.image (extWord1 g)) = #(univ.image g) := by
  congr 1; ext v; simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x = Fin.last (m + 1)
    · exact ⟨Fin.last m, hx ▸ (extWord1_last g).symm⟩
    · obtain ⟨x', rfl⟩ := Fin.eq_castSucc_of_ne_last hx
      exact ⟨x', (extWord1_castSucc g x').symm⟩
  · exact fun ⟨y, hv⟩ => ⟨y.castSucc, (extWord1_castSucc g y).trans hv⟩

private def extWord2 {n : ℕ} (i : ℕ) (g : Fin (n - i - 1) → ℕ) (x : Fin n) : ℕ :=
  if hx : i ≤ x.1 ∧ x.1 < n - 1 then g ⟨x.1 - i, by omega⟩ + 1 else 0

private lemma extWord2_mid {n : ℕ} (i : ℕ) (g : Fin (n - i - 1) → ℕ) {x : Fin n}
    (hx : i ≤ x.1 ∧ x.1 < n - 1) : extWord2 i g x = g ⟨x.1 - i, by omega⟩ + 1 := by
  rw [extWord2]; split_ifs; rfl

private lemma extWord2_out {n : ℕ} (i : ℕ) (g : Fin (n - i - 1) → ℕ) {x : Fin n}
    (hx : ¬ (i ≤ x.1 ∧ x.1 < n - 1)) : extWord2 i g x = 0 := by
  rw [extWord2]; split_ifs; rfl

private lemma isNCMFWord_extWord2_iff {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i)
    (g : Fin (n - i - 1) → ℕ) :
    IsNCMFWord (extWord2 i g) ↔ IsNCMFWord g := by
  constructor
  · rintro ⟨hrgf, hav, hmf⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [isRestrictedGrowth_iff] at hrgf ⊢
      refine ⟨fun h0 => ?_, fun y m hm => ?_⟩
      · have hfi : extWord2 i g ⟨i, by omega⟩ = g ⟨0, h0⟩ + 1 := by
          simpa using extWord2_mid i g (x := ⟨i, by omega⟩) ⟨le_rfl, by simp; omega⟩
        by_contra hne0
        rcases hrgf.2 ⟨i, by omega⟩ 1 (by omega) with ⟨j, hji, hfj⟩
        have hj_lt : j.1 < i := hji
        rw [extWord2_out i g (by omega)] at hfj; omega
      · have hy2 := y.2
        have hfy : extWord2 i g ⟨y.1 + i, by omega⟩ = g y + 1 := by
          simpa [Nat.add_sub_cancel] using
            extWord2_mid i g (x := ⟨y.1 + i, by omega⟩) ⟨by simp, by simp; omega⟩
        rcases hrgf.2 ⟨y.1 + i, by omega⟩ (m + 1) (by omega) with ⟨j, hjlt, hfj⟩
        have hj_in : i ≤ j.1 ∧ j.1 < n - 1 := by
          by_contra hout; rw [extWord2_out i g hout] at hfj; omega
        rw [extWord2_mid i g hj_in] at hfj
        have hj_lt_yi : j.1 < y.1 + i := hjlt
        exact ⟨⟨j.1 - i, by omega⟩, by change j.1 - i < y.1; omega, by omega⟩
    · rw [avoids212_iff] at hav ⊢
      intro a b c hab hbc hfac hfba
      have ha2 := a.2; have hb2 := b.2; have hc2 := c.2
      exact hav ⟨a.1 + i, by omega⟩ ⟨b.1 + i, by omega⟩ ⟨c.1 + i, by omega⟩
        (Nat.add_lt_add_right hab i) (Nat.add_lt_add_right hbc i)
        (by
          rw [extWord2_mid i g ⟨by simp, by simp; omega⟩,
            extWord2_mid i g ⟨by simp, by simp; omega⟩]
          simp [hfac])
        (by
          rw [extWord2_mid i g ⟨by simp, by simp; omega⟩,
            extWord2_mid i g ⟨by simp, by simp; omega⟩]
          simpa [Nat.add_sub_cancel] using Nat.add_lt_add_right hfba 1)
    · intro b hgb hlr
      have hb2 := b.2
      have hfb : extWord2 i g ⟨b.1 + i, by omega⟩ = g b + 1 := by
        simpa [Nat.add_sub_cancel] using
          extWord2_mid i g (x := ⟨b.1 + i, by omega⟩) ⟨by simp, by simp; omega⟩
      have hlr_f : ∀ x < (⟨b.1 + i, by omega⟩ : Fin n),
          extWord2 i g x < extWord2 i g ⟨b.1 + i, by omega⟩ := fun x hxb => by
        by_cases hx_in : i ≤ x.1 ∧ x.1 < n - 1
        · rw [extWord2_mid i g hx_in, hfb]
          have hx_lt_bi : x.1 < b.1 + i := hxb
          have hlt := hlr ⟨x.1 - i, by omega⟩ (by change x.1 - i < b.1; omega)
          omega
        · rw [extWord2_out i g hx_in, hfb]; omega
      rcases hmf ⟨b.1 + i, by omega⟩ (by omega) hlr_f with ⟨c, hbc, hfc⟩
      have hc_in : i ≤ c.1 ∧ c.1 < n - 1 := by
        by_contra hout; rw [extWord2_out i g hout, hfb] at hfc; omega
      rw [extWord2_mid i g hc_in, hfb] at hfc
      have hbi_lt_c : b.1 + i < c.1 := hbc
      exact ⟨⟨c.1 - i, by omega⟩, by change b.1 < c.1 - i; omega, by omega⟩
  · rintro ⟨hrgf, hav, hmf⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [isRestrictedGrowth_iff] at hrgf ⊢
      refine ⟨fun _ => extWord2_out i g (by simp; omega), fun x m hm => ?_⟩
      by_cases hx_in : i ≤ x.1 ∧ x.1 < n - 1
      · rw [extWord2_mid i g hx_in] at hm
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
        · exact ⟨⟨0, by omega⟩, by change 0 < x.1; omega, extWord2_out i g (by simp; omega)⟩
        · rcases hrgf.2 ⟨x.1 - i, by omega⟩ (m - 1) (by omega) with ⟨y, hylt, hgy⟩
          have hy2 := y.2; have hy_lt : y.1 < x.1 - i := hylt
          refine ⟨⟨y.1 + i, by omega⟩, by change y.1 + i < x.1; omega, ?_⟩
          rw [extWord2_mid i g ⟨by simp, by simp; omega⟩]
          simp only [Nat.add_sub_cancel, hgy]; omega
      · rw [extWord2_out i g hx_in] at hm; omega
    · rw [avoids212_iff] at hav ⊢
      intro a b c hab hbc hfac hfba
      have ha_in : i ≤ a.1 ∧ a.1 < n - 1 := by
        by_contra hout; rw [extWord2_out i g hout] at hfba; omega
      have hc_in : i ≤ c.1 ∧ c.1 < n - 1 := by
        by_contra hout; rw [extWord2_out i g hout] at hfac; rw [hfac] at hfba; omega
      have hb_in : i ≤ b.1 ∧ b.1 < n - 1 :=
        ⟨le_trans ha_in.1 (le_of_lt hab), lt_trans hbc hc_in.2⟩
      rw [extWord2_mid i g ha_in, extWord2_mid i g hc_in] at hfac
      rw [extWord2_mid i g hb_in, extWord2_mid i g ha_in] at hfba
      have hab_v : a.1 < b.1 := hab; have hbc_v : b.1 < c.1 := hbc
      exact hav ⟨a.1 - i, by omega⟩ ⟨b.1 - i, by omega⟩ ⟨c.1 - i, by omega⟩
        (by change a.1 - i < b.1 - i; omega) (by change b.1 - i < c.1 - i; omega)
        (by omega) (by omega)
    · intro b hfb hlr
      have hb_in : i ≤ b.1 ∧ b.1 < n - 1 := by
        by_contra hout; rw [extWord2_out i g hout] at hfb; omega
      rw [extWord2_mid i g hb_in] at hfb
      rcases eq_or_lt_of_le (Nat.zero_le (g ⟨b.1 - i, by omega⟩)) with hg0 | hg_pos
      · refine ⟨⟨n - 1, by omega⟩, hb_in.2, ?_⟩
        rw [extWord2_out i g (by simp), extWord2_mid i g hb_in, ← hg0]
      · have hlr_g : ∀ y < (⟨b.1 - i, by omega⟩ : Fin (n - i - 1)),
            g y < g ⟨b.1 - i, by omega⟩ := fun y hylt => by
          have hy2 := y.2; have hy_lt : y.1 < b.1 - i := hylt
          have h := hlr ⟨y.1 + i, by omega⟩ (by change y.1 + i < b.1; omega)
          rw [extWord2_mid i g ⟨by simp, by simp; omega⟩, extWord2_mid i g hb_in] at h
          have heq_y : (⟨y.1 + i - i, by omega⟩ : Fin (n - i - 1)) = y :=
            Fin.ext (Nat.add_sub_cancel _ _)
          rw [heq_y] at h; omega
        rcases hmf ⟨b.1 - i, by omega⟩ hg_pos hlr_g with ⟨c, hbc, hgc⟩
        have hc2 := c.2; have hbc_v : b.1 - i < c.1 := hbc
        refine ⟨⟨c.1 + i, by omega⟩, by change b.1 < c.1 + i; omega, ?_⟩
        rw [extWord2_mid i g ⟨by simp, by simp; omega⟩, extWord2_mid i g hb_in]
        have heq_c : (⟨c.1 + i - i, by omega⟩ : Fin (n - i - 1)) = c :=
          Fin.ext (Nat.add_sub_cancel _ _)
        rw [heq_c, hgc]; omega

private lemma card_image_extWord2 {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 2)
    (g : Fin (n - i - 1) → ℕ) :
    #(univ.image (extWord2 i g)) = #(univ.image g) + 1 := by
  have heq : univ.image (extWord2 i g) = insert 0 ((univ.image g).image (· + 1)) := by
    ext v; simp only [mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : i ≤ x.1 ∧ x.1 < n - 1
      · exact Or.inr ⟨g ⟨x.1 - i, by omega⟩, ⟨⟨x.1 - i, by omega⟩, rfl⟩,
          (extWord2_mid i g hx).symm⟩
      · exact Or.inl (extWord2_out i g hx)
    · rintro (rfl | ⟨w, ⟨y, rfl⟩, rfl⟩)
      · exact ⟨⟨0, by omega⟩, extWord2_out i g (by simp; omega)⟩
      · have hy2 := y.2
        exact ⟨⟨y.1 + i, by omega⟩, by
          simpa [Nat.add_sub_cancel] using
            extWord2_mid i g (x := ⟨y.1 + i, by omega⟩) ⟨by simp, by simp; omega⟩⟩
  rw [heq, card_insert_of_notMem (by simp),
    card_image_of_injective _ (fun _ _ h => Nat.succ.inj h), add_comm]

private lemma lt_min_part_prev_of_noncrossing {m : ℕ} {P : SetPartition (m + 2)}
    (hnc : P.IsNoncrossing) (hnsame : Fin.last (m + 1) ∉ P.part (Fin.last m).castSucc)
    {i j : Fin (m + 2)} (hi_lt_prev : i < (Fin.last m).castSucc)
    (hi_mem : i ∈ P.part (Fin.last (m + 1))) (hj_lt_i : j < i)
    (hmax_j : (P.part j).max' (P.part_nonempty.2 (mem_univ j)) = j)
    (hmem_of_gt : ∀ z : Fin (m + 2), j < z → z ≤ i → z ∈ P.part i) :
    i < (P.part (Fin.last m).castSucc).min' (P.part_nonempty.2 (mem_univ _)) := by
  let nLast : Fin (m + 2) := Fin.last (m + 1)
  let nPrev : Fin (m + 2) := (Fin.last m).castSucc
  have hnc_part := Finpartition.isNoncrossing_iff_part.1 hnc
  have hpart_i : P.part i = P.part nLast := part_eq_of_mem hi_mem
  have hnLast_mem_i : nLast ∈ P.part i := hpart_i ▸ P.mem_part_self.2 (mem_univ nLast)
  have hpart_prev_ne : P.part nPrev ≠ P.part i := fun h =>
    hnsame ((h.trans hpart_i) ▸ P.mem_part_self.2 (mem_univ nLast))
  set mLast := (P.part nPrev).min' (P.part_nonempty.2 (mem_univ nPrev))
  have hmLast_part : P.part mLast = P.part nPrev := part_eq_of_mem (min'_mem _ _)
  by_contra hle; push Not at hle
  rcases lt_trichotomy mLast j with hlt_j | hmEq | hgt_j
  · have hnPrev_mem : nPrev ∈ P.part mLast := by
      rw [hmLast_part]; exact P.mem_part_self.2 (mem_univ nPrev)
    exact hpart_prev_ne (hmLast_part.symm.trans (hnc_part mLast (mem_univ mLast) i (mem_univ i)
      nPrev hnPrev_mem nLast hnLast_mem_i (lt_trans hlt_j hj_lt_i) hi_lt_prev
      (Fin.castSucc_lt_last _)))
  · have hmLast_mem_j : mLast ∈ P.part j := hmEq ▸ P.mem_part_self.2 (mem_univ _)
    have hpart_j_prev : P.part j = P.part nPrev :=
      (part_eq_of_mem hmLast_mem_j).symm.trans hmLast_part
    have hnPrev_mem_j : nPrev ∈ P.part j := hpart_j_prev ▸ P.mem_part_self.2 (mem_univ nPrev)
    have hnPrev_le_j : nPrev ≤ j := hmax_j ▸ le_max' (P.part j) nPrev hnPrev_mem_j
    exact not_lt_of_ge hnPrev_le_j (lt_trans hj_lt_i hi_lt_prev)
  · exact hpart_prev_ne (hmLast_part.symm.trans (part_eq_of_mem (hmem_of_gt mLast hgt_j hle)))

private lemma not_max_part_eq_of_noncrossing_isMergingFree {m : ℕ} {P : SetPartition (m + 2)}
    (hnc : P.IsNoncrossing) (hmf : IsMergingFree P)
    {i j : Fin (m + 2)} (hj_lt_i : j < i) (hj_notMem : j ∉ P.part i)
    (hnLast_mem_i : Fin.last (m + 1) ∈ P.part i)
    (hmax_j : (P.part j).max' (P.part_nonempty.2 (mem_univ j)) = j)
    (hmem_of_gt : ∀ z : Fin (m + 2), j < z → z ≤ i → z ∈ P.part i)
    {mUp : Fin (m + 2)} (hmUp_min : mUp ∈ blockMins P) (hj_lt_mUp : j < mUp) : False := by
  let nLast : Fin (m + 2) := Fin.last (m + 1)
  have hnc_part := Finpartition.isNoncrossing_iff_part.1 hnc
  have hj_ne_part : P.part j ≠ P.part i := fun h =>
    hj_notMem (h ▸ P.mem_part_self.2 (mem_univ j))
  let T : Finset (Fin (m + 2)) := (blockMins P).filter (· ≤ j)
  set mj := (P.part j).min' (P.part_nonempty.2 (mem_univ j))
  have hmj_memT : mj ∈ T :=
    mem_filter.2 ⟨partMin_mem_blockMins P j, min'_le _ j (P.mem_part_self.2 (mem_univ j))⟩
  have hTne : T.Nonempty := ⟨mj, hmj_memT⟩
  set mq := T.max' hTne
  have hmq_mem := mem_filter.1 (max'_mem T hTne)
  let U : Finset (Fin (m + 2)) := (blockMins P).filter (j < ·)
  have hUne : U.Nonempty := ⟨mUp, mem_filter.2 ⟨hmUp_min, hj_lt_mUp⟩⟩
  set mNext := U.min' hUne
  have hmNext_mem := mem_filter.1 (min'_mem U hUne)
  have hcons : ∀ m' ∈ blockMins P, m' ≤ mq ∨ mNext ≤ m' := fun m' hm' =>
    (le_or_gt m' j).imp (fun hle => le_max' T m' (mem_filter.2 ⟨hm', hle⟩))
      (fun hgt => min'_le U m' (mem_filter.2 ⟨hm', hgt⟩))
  set k := (P.part mq).max' (P.part_nonempty.2 (mem_univ mq))
  have hmNext_lt_k : mNext < k :=
    (isMergingFree_iff.1 hmf) mq hmq_mem.1 mNext hmNext_mem.1
      (lt_of_le_of_lt hmq_mem.2 hmNext_mem.2) hcons
  have hj_lt_k : j < k := lt_trans hmNext_mem.2 hmNext_lt_k
  have hmq_lt_j : mq < j := lt_of_le_of_ne hmq_mem.2 fun h => by
    have hk_eq : k = (P.part j).max' (P.part_nonempty.2 (mem_univ j)) := by simp [k, h]
    exact not_lt_of_ge (hk_eq ▸ le_of_eq hmax_j) hj_lt_k
  by_cases hmq_eq_i : P.part mq = P.part i
  · have hmj_le_mq : mj ≤ mq := le_max' T mj hmj_memT
    have hmj_part : P.part mj = P.part j := part_eq_of_mem (min'_mem _ _)
    have hmj_lt_mq : mj < mq := lt_of_le_of_ne hmj_le_mq fun h => by
      have hji : P.part j = P.part i := by rw [← hmj_part, h, hmq_eq_i]
      exact hj_ne_part hji
    have hj_mem_mj : j ∈ P.part mj := by rw [hmj_part]; exact P.mem_part_self.2 (mem_univ j)
    have hi_mem_mq : i ∈ P.part mq := by rw [hmq_eq_i]; exact P.mem_part_self.2 (mem_univ i)
    have hmj_eq_mq := hnc_part mj (mem_univ mj) mq (mem_univ mq) j hj_mem_mj i hi_mem_mq
      hmj_lt_mq hmq_lt_j hj_lt_i
    exact hj_ne_part (hmj_part.symm.trans (hmj_eq_mq.trans hmq_eq_i))
  · have hk_lt_last : k < nLast := lt_of_le_of_ne (Fin.le_last k) fun h => by
      have hk_mem : k ∈ P.part mq := max'_mem _ _
      rw [h] at hk_mem
      exact hmq_eq_i ((part_eq_of_mem hk_mem).symm.trans (part_eq_of_mem hnLast_mem_i))
    have hi_lt_k : i < k := by
      by_contra hle; push Not at hle
      exact hmq_eq_i ((part_eq_of_mem (max'_mem _ _)).symm.trans
        (part_eq_of_mem (hmem_of_gt k hj_lt_k hle)))
    exact hmq_eq_i (hnc_part mq (mem_univ mq) i (mem_univ i) k (max'_mem _ _) nLast
      hnLast_mem_i (lt_trans hmq_lt_j hj_lt_i) hi_lt_k hk_lt_last)

/-- In Case 2 of Theorem 40, if `P` is a non-crossing merging-free partition of `Fin (m + 2)` in
which `Fin.last (m + 1)` is not in the same block as `(Fin.last m).castSucc`, and `i` is the
largest element `< Fin.last (m + 1)` in the block of `Fin.last (m + 1)`, then the first block
`P.part 0` equals `insert (Fin.last (m + 1)) (Finset.Iic i)`. -/
theorem firstBlock_eq_of_noncrossing_isMergingFree_not_same_block {m : ℕ}
    {P : SetPartition (m + 2)} (hnc : P.IsNoncrossing) (hmf : IsMergingFree P)
    (hnsame : Fin.last (m + 1) ∉ P.part (Fin.last m).castSucc)
    {i : Fin (m + 2)} (hi_lt : i < Fin.last (m + 1))
    (hi_mem : i ∈ P.part (Fin.last (m + 1)))
    (hi_max : ∀ x < Fin.last (m + 1), x ∈ P.part (Fin.last (m + 1)) → x ≤ i) :
    P.part 0 = insert (Fin.last (m + 1)) (Finset.Iic i) := by
  let nLast : Fin (m + 2) := Fin.last (m + 1)
  let nPrev : Fin (m + 2) := (Fin.last m).castSucc
  have hnc_part := Finpartition.isNoncrossing_iff_part.1 hnc
  have hi_ne_prev : i ≠ nPrev := fun h => by
    have hmem := hi_mem
    rw [h] at hmem
    exact hnsame (part_eq_of_mem hmem ▸ P.mem_part_self.2 (mem_univ nLast))
  have hi_lt_prev : i < nPrev :=
    lt_of_le_of_ne (Fin.le_castSucc_iff.2 hi_lt) hi_ne_prev
  have hpart_i : P.part i = P.part nLast := part_eq_of_mem hi_mem
  have hnLast_mem_i : nLast ∈ P.part i :=
    hpart_i ▸ P.mem_part_self.2 (mem_univ nLast)
  have hsub : ∀ x : Fin (m + 2), x ≤ i → x ∈ P.part i := by
    by_contra hnot
    push Not at hnot
    let S : Finset (Fin (m + 2)) := univ.filter fun x => x ≤ i ∧ x ∉ P.part i
    have hSne : S.Nonempty := by
      rcases hnot with ⟨x, hxi, hxnot⟩
      exact ⟨x, mem_filter.2 ⟨mem_univ _, hxi, hxnot⟩⟩
    set j := S.max' hSne
    have hjS := mem_filter.1 (max'_mem S hSne)
    have hj_le : j ≤ i := hjS.2.1
    have hj_notMem : j ∉ P.part i := hjS.2.2
    have hj_lt_i : j < i := lt_of_le_of_ne hj_le fun h => by
      rw [h] at hj_notMem
      exact hj_notMem (P.mem_part_self.2 (mem_univ i))
    have hmem_of_gt : ∀ z : Fin (m + 2), j < z → z ≤ i → z ∈ P.part i := by
      intro z hjz hzi
      by_contra hz_not
      exact not_lt_of_ge (le_max' S z (mem_filter.2 ⟨mem_univ _, hzi, hz_not⟩)) hjz
    have hj_ne_part : P.part j ≠ P.part i := fun h =>
      hj_notMem (h ▸ P.mem_part_self.2 (mem_univ j))
    set MB := (P.part j).max' (P.part_nonempty.2 (mem_univ j))
    have hj_le_MB : j ≤ MB := le_max' _ j (P.mem_part_self.2 (mem_univ j))
    have hMB_notMem : MB ∉ P.part i := fun h =>
      hj_ne_part ((part_eq_of_mem (max'_mem _ _)).symm.trans (part_eq_of_mem h))
    rcases lt_or_eq_of_le hj_le_MB with hj_lt_MB | hMB_eq_j
    · have hMB_lt_last : MB < nLast :=
        lt_of_le_of_ne (Fin.le_last MB) fun h => hMB_notMem (h ▸ hnLast_mem_i)
      have hi_lt_MB : i < MB := by
        by_contra hle; push Not at hle
        exact hMB_notMem (hmem_of_gt MB hj_lt_MB hle)
      exact hj_ne_part (hnc_part j (mem_univ j) i (mem_univ i)
        MB (max'_mem _ _) nLast hnLast_mem_i hj_lt_i hi_lt_MB hMB_lt_last)
    · have hi_lt_mLast := lt_min_part_prev_of_noncrossing hnc hnsame hi_lt_prev hi_mem hj_lt_i
        hMB_eq_j.symm hmem_of_gt
      exact not_max_part_eq_of_noncrossing_isMergingFree hnc hmf hj_lt_i hj_notMem hnLast_mem_i
        hMB_eq_j.symm hmem_of_gt (partMin_mem_blockMins P nPrev) (lt_trans hj_lt_i hi_lt_mLast)
  have hpart0 : P.part 0 = P.part nLast :=
    (part_eq_of_mem (hsub 0 (Fin.zero_le i))).trans hpart_i
  ext x
  simp only [mem_insert, mem_Iic]
  constructor
  · intro hx
    rw [hpart0] at hx
    rcases lt_or_eq_of_le (Fin.le_last x) with hx_lt | rfl
    · exact Or.inr (hi_max x hx_lt hx)
    · exact Or.inl rfl
  · rintro (rfl | hx_le)
    · exact hpart0 ▸ P.mem_part_self.2 (mem_univ nLast)
    · exact hpart0 ▸ hpart_i ▸ hsub x hx_le

private lemma exists_extWord2_of_ne {n : ℕ} (hn : 2 ≤ n) {P : SetPartition n}
    (hnc : P.IsNoncrossing) (hmf : IsMergingFree P)
    (hne : canonicalForm P ⟨n - 1, by omega⟩ ≠ canonicalForm P ⟨n - 2, by omega⟩) :
    ∃ i ∈ Finset.Icc 1 (n - 2),
      ∀ x : Fin n, canonicalForm P x = 0 ↔ x.1 < i ∨ x.1 = n - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := Fin.ext (by simp)
  have h2 : (⟨m + 2 - 2, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc := Fin.ext (by simp)
  rw [h1, h2] at hne
  have hnsame : Fin.last (m + 1) ∉ P.part (Fin.last m).castSucc := fun hmem =>
    hne ((canonicalForm_eq_iff P _ _).2 (part_eq_of_mem hmem))
  let nLast : Fin (m + 2) := Fin.last (m + 1)
  let A : Finset (Fin (m + 2)) :=
    univ.filter fun x => x < nLast ∧ x ∈ P.part nLast
  have hA_ne : A.Nonempty := by
    by_contra hA_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hA_empty
    have hnLast_min : nLast ∈ blockMins P := by
      rw [mem_blockMins_iff]
      intro y hy
      by_contra hlt; push Not at hlt
      have hyA : y ∈ A := mem_filter.2 ⟨mem_univ _, hlt, hy⟩
      simp [hA_empty] at hyA
    have h0_ne : (0 : Fin (m + 2)) ≠ nLast :=
      Fin.ne_of_lt (Fin.mk_lt_mk.2 (Nat.zero_lt_succ _))
    have h0_min : (0 : Fin (m + 2)) ∈ blockMins P :=
      mem_blockMins_iff.2 fun y _ => Fin.zero_le y
    have hprev_mins_ne : ((blockMins P).erase nLast).Nonempty :=
      ⟨0, mem_erase.2 ⟨h0_ne, h0_min⟩⟩
    set m₁ := ((blockMins P).erase nLast).max' hprev_mins_ne
    have hm₁_mem := mem_erase.1 (max'_mem _ hprev_mins_ne)
    have hm₁_lt : m₁ < nLast := lt_of_le_of_ne (Fin.le_last m₁) hm₁_mem.1
    have hcons : ∀ m' ∈ blockMins P, m' ≤ m₁ ∨ nLast ≤ m' := fun m' hm' => by
      by_cases hm'_eq : m' = nLast
      · exact Or.inr (le_of_eq hm'_eq.symm)
      · exact Or.inl (le_max' _ m' (mem_erase.2 ⟨hm'_eq, hm'⟩))
    have hmax_gt := (isMergingFree_iff.1 hmf) m₁ hm₁_mem.2 nLast hnLast_min hm₁_lt hcons
    exact not_lt_of_ge (Fin.le_last _) hmax_gt
  set i₀ := A.max' hA_ne
  have hi₀A := mem_filter.1 (max'_mem A hA_ne)
  have hi₀_ne_prev : i₀ ≠ (Fin.last m).castSucc := fun h => by
    have hmem : i₀ ∈ P.part nLast := hi₀A.2.2
    rw [h] at hmem
    exact hnsame (part_eq_of_mem hmem ▸ P.mem_part_self.2 (mem_univ nLast))
  have hi₀_lt_prev : i₀ < (Fin.last m).castSucc :=
    lt_of_le_of_ne (Fin.le_castSucc_iff.2 hi₀A.2.1) hi₀_ne_prev
  have hpart0 := firstBlock_eq_of_noncrossing_isMergingFree_not_same_block
    hnc hmf hnsame hi₀A.2.1 hi₀A.2.2 fun x hx_lt hx_mem =>
      le_max' A x (mem_filter.2 ⟨mem_univ _, hx_lt, hx_mem⟩)
  refine ⟨i₀.1 + 1, mem_Icc.2 ⟨Nat.succ_pos _, hi₀_lt_prev⟩, fun x => ?_⟩
  have hcf0 : canonicalForm P x = 0 ↔ x ∈ P.part 0 := by
    have h0 : canonicalForm P 0 = 0 :=
      (isRestrictedGrowth_iff.1 (canonicalForm_isRestrictedGrowth P)).1 (Nat.zero_lt_succ _)
    rw [← h0, canonicalForm_eq_iff]
    exact ⟨fun h => h ▸ P.mem_part_self.2 (mem_univ x), part_eq_of_mem⟩
  rw [hcf0, hpart0, mem_insert, mem_Iic]
  simp only [Fin.ext_iff, Fin.val_last]
  have hle : i₀.1 + 1 ≤ m + 1 := by have := hi₀A.2.1; exact this
  omega

private lemma sum_range_choose_hockey (M r : ℕ) :
    ∑ m ∈ Finset.range M, m.choose r = M.choose (r + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, add_comm, Nat.choose_succ_succ]

private lemma sum_Icc_blockPoly_extend (m N : ℕ) (hN : (m + 2) / 2 ≤ N) :
    ∑ t ∈ Finset.Icc 1 ((m + 2) / 2),
      m.choose (2 * (t - 1)) • (Polynomial.X : Polynomial ℕ) ^ t =
    ∑ t ∈ Finset.Icc 1 N,
      m.choose (2 * (t - 1)) • (Polynomial.X : Polynomial ℕ) ^ t := by
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right hN)
  intro t ht hnot
  rw [mem_Icc] at ht hnot
  simp [Nat.choose_eq_zero_of_lt (show m < 2 * (t - 1) by omega)]

private def ncmfFinset (n : ℕ) : Finset (SetPartition n) :=
  univ.filter fun P => P.IsNoncrossing ∧ IsMergingFree P

private lemma mem_ncmfFinset_iff {n : ℕ} {P : SetPartition n} :
    P ∈ ncmfFinset n ↔ IsNCMFWord (canonicalForm P) := by
  simp only [ncmfFinset, mem_filter, mem_univ, true_and, IsNCMFWord,
    isNoncrossing_iff_avoids212, isMergingFree_iff_word]
  exact ⟨fun h => ⟨canonicalForm_isRestrictedGrowth P, h.1, h.2⟩, fun h => ⟨h.2.1, h.2.2⟩⟩

private lemma ncmfFinset_sum_recurrence (m : ℕ) :
    ∑ P ∈ ncmfFinset (m + 2), (Polynomial.X : Polynomial ℕ) ^ #P.parts =
      (∑ P' ∈ ncmfFinset (m + 1), (Polynomial.X : Polynomial ℕ) ^ #P'.parts) +
      ∑ i ∈ Finset.Icc 1 m,
        (Polynomial.X : Polynomial ℕ) *
          ∑ P'' ∈ ncmfFinset (m + 2 - i - 1), (Polynomial.X : Polynomial ℕ) ^ #P''.parts := by
  rw [← Finset.sum_filter_add_sum_filter_not (ncmfFinset (m + 2))
    (fun P => canonicalForm P (Fin.last (m + 1)) = canonicalForm P (Fin.last m).castSucc)]
  set lift1 : SetPartition (m + 1) → SetPartition (m + 2) :=
    fun P' => partitionOfWord (extWord1 (canonicalForm P'))
  have hcf1 : ∀ {P'}, P' ∈ ncmfFinset (m + 1) →
      canonicalForm (lift1 P') = extWord1 (canonicalForm P') := fun hP' =>
    canonicalForm_partitionOfWord
      ((isNCMFWord_extWord1_iff _).2 (mem_ncmfFinset_iff.1 hP')).1
  have himg1 :
      (ncmfFinset (m + 2)).filter
          (fun P => canonicalForm P (Fin.last (m + 1)) =
            canonicalForm P (Fin.last m).castSucc) =
        (ncmfFinset (m + 1)).image lift1 := by
    ext P; simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hP, hsame⟩
      set g : Fin (m + 1) → ℕ := fun x => canonicalForm P x.castSucc
      have hsnoc : extWord1 g = canonicalForm P := by
        ext x
        by_cases hx : x = Fin.last (m + 1)
        · exact hx ▸ (extWord1_last g).trans hsame.symm
        · obtain ⟨x', rfl⟩ := Fin.eq_castSucc_of_ne_last hx
          exact extWord1_castSucc g x'
      have hg : IsNCMFWord g :=
        (isNCMFWord_extWord1_iff g).1 (hsnoc ▸ mem_ncmfFinset_iff.1 hP)
      refine ⟨partitionOfWord g, ?_, ?_⟩
      · rw [mem_ncmfFinset_iff, canonicalForm_partitionOfWord hg.1]; exact hg
      · dsimp only [lift1]
        rw [canonicalForm_partitionOfWord hg.1, hsnoc, partitionOfWord_canonicalForm]
    · rintro ⟨P', hP', rfl⟩
      rw [mem_ncmfFinset_iff, hcf1 hP']
      exact ⟨(isNCMFWord_extWord1_iff _).2 (mem_ncmfFinset_iff.1 hP'),
        (extWord1_last (canonicalForm P')).trans
          (extWord1_castSucc (canonicalForm P') (Fin.last m)).symm⟩
  have hinj1 : Set.InjOn lift1 (ncmfFinset (m + 1)) := fun P₁ hP₁ P₂ hP₂ heq => by
    rw [← partitionOfWord_canonicalForm P₁, ← partitionOfWord_canonicalForm P₂]
    congr 1; ext x
    have := congrFun ((hcf1 hP₁).symm.trans ((congrArg canonicalForm heq).trans (hcf1 hP₂)))
      x.castSucc
    simpa [extWord1] using this
  have hcase1 :
      ∑ P ∈ (ncmfFinset (m + 2)).filter
          (fun P => canonicalForm P (Fin.last (m + 1)) =
            canonicalForm P (Fin.last m).castSucc),
        (Polynomial.X : Polynomial ℕ) ^ #P.parts =
      ∑ P' ∈ ncmfFinset (m + 1), (Polynomial.X : Polynomial ℕ) ^ #P'.parts := by
    rw [himg1, Finset.sum_image hinj1]
    refine Finset.sum_congr rfl fun P' hP' => ?_
    rw [card_parts_eq_card_image_canonicalForm, card_parts_eq_card_image_canonicalForm,
      hcf1 hP', card_image_extWord1]
  set lift2 : ∀ i : ℕ, SetPartition (m + 2 - i - 1) → SetPartition (m + 2) :=
    fun i P'' => partitionOfWord (extWord2 i (canonicalForm P''))
  set fib : ℕ → Finset (SetPartition (m + 2)) :=
    fun i => (ncmfFinset (m + 2 - i - 1)).image (lift2 i)
  have hcf2 : ∀ {i} {P'' : SetPartition (m + 2 - i - 1)}, 1 ≤ i →
      P'' ∈ ncmfFinset (m + 2 - i - 1) →
      canonicalForm (lift2 i P'') = extWord2 i (canonicalForm P'') :=
    fun hi1 hP'' => canonicalForm_partitionOfWord
      ((isNCMFWord_extWord2_iff _ hi1 _).2 (mem_ncmfFinset_iff.1 hP'')).1
  have hfib_eq :
      (ncmfFinset (m + 2)).filter
          (fun P => canonicalForm P (Fin.last (m + 1)) ≠
            canonicalForm P (Fin.last m).castSucc) =
        (Finset.Icc 1 m).biUnion fib := by
    ext P; simp only [fib, mem_filter, mem_biUnion, mem_Icc, mem_image]
    constructor
    · rintro ⟨hP, hne⟩
      have hPm := hP; rw [ncmfFinset, mem_filter] at hPm
      rcases exists_extWord2_of_ne (by omega) hPm.2.1 hPm.2.2 hne with ⟨i, hiIcc, hz0⟩
      rw [mem_Icc] at hiIcc
      set g : Fin (m + 2 - i - 1) → ℕ := fun y =>
        canonicalForm P ⟨y.1 + i, by have := y.2; omega⟩ - 1
      have hext : extWord2 i g = canonicalForm P := by
        ext x
        by_cases hx : i ≤ x.1 ∧ x.1 < m + 2 - 1
        · rw [extWord2_mid i g hx]
          have hne0 : canonicalForm P x ≠ 0 := fun h0 => by have := (hz0 x).1 h0; omega
          have hsub : (⟨x.1 - i + i, by omega⟩ : Fin (m + 2)) = x :=
            Fin.ext (Nat.sub_add_cancel hx.1)
          dsimp only [g]; rw [hsub]; omega
        · rw [extWord2_out i g hx]; exact ((hz0 x).2 (by omega)).symm
      have hg : IsNCMFWord g :=
        (isNCMFWord_extWord2_iff i hiIcc.1 g).1 (hext ▸ mem_ncmfFinset_iff.1 hP)
      refine ⟨i, hiIcc, partitionOfWord g, ?_, ?_⟩
      · rw [mem_ncmfFinset_iff, canonicalForm_partitionOfWord hg.1]; exact hg
      · dsimp only [lift2]
        rw [canonicalForm_partitionOfWord hg.1, hext, partitionOfWord_canonicalForm]
    · rintro ⟨i, hi, P'', hP'', rfl⟩
      have hcf := hcf2 hi.1 hP''
      refine ⟨?_, ?_⟩
      · rw [mem_ncmfFinset_iff, hcf]
        exact (isNCMFWord_extWord2_iff i hi.1 _).2 (mem_ncmfFinset_iff.1 hP'')
      · rw [hcf, extWord2_out i _ (by simp),
          extWord2_mid i _ ⟨by simp; omega, by simp⟩]
        omega
  have hfib_disj : (Finset.Icc 1 m : Set ℕ).PairwiseDisjoint fib := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hP₁ hP₂
    rw [mem_coe, mem_Icc] at hi₁ hi₂
    simp only [fib, mem_image] at hP₁ hP₂
    rcases hP₁ with ⟨P₁, hP₁m, hP₁eq⟩
    rcases hP₂ with ⟨P₂, hP₂m, hP₂eq⟩
    wlog hlt : i₁ < i₂ generalizing i₁ i₂ P₁ P₂
    · exact this hi₂ hi₁ hne.symm P₂ hP₂m hP₂eq P₁ hP₁m hP₁eq (by omega)
    have heval : extWord2 i₁ (canonicalForm P₁) ⟨i₁, by omega⟩ =
        extWord2 i₂ (canonicalForm P₂) ⟨i₁, by omega⟩ := by
      rw [← hcf2 hi₁.1 hP₁m, ← hcf2 hi₂.1 hP₂m, hP₁eq, hP₂eq]
    rw [extWord2_mid i₁ _ ⟨by simp, by simp; omega⟩,
      extWord2_out i₂ _ (by simp; omega)] at heval
    omega
  rw [hcase1]; congr 1
  rw [hfib_eq, Finset.sum_biUnion hfib_disj]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_Icc] at hi
  have hinj2 : Set.InjOn (lift2 i) (ncmfFinset (m + 2 - i - 1)) :=
    fun P₁ hP₁ P₂ hP₂ heq => by
      rw [← partitionOfWord_canonicalForm P₁, ← partitionOfWord_canonicalForm P₂]
      congr 1; ext y; have hy2 := y.2
      have hy := congrFun
        ((hcf2 hi.1 hP₁).symm.trans
          ((congrArg canonicalForm heq).trans (hcf2 hi.1 hP₂)))
        ⟨y.1 + i, by omega⟩
      rw [extWord2_mid i _ ⟨by simp, by simp; omega⟩,
        extWord2_mid i _ ⟨by simp, by simp; omega⟩] at hy
      have heq_y : (⟨y.1 + i - i, by omega⟩ : Fin (m + 2 - i - 1)) = y :=
        Fin.ext (Nat.add_sub_cancel _ _)
      rw [heq_y] at hy
      exact Nat.succ.inj hy
  rw [Finset.sum_image hinj2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P'' hP'' => ?_
  rw [card_parts_eq_card_image_canonicalForm, card_parts_eq_card_image_canonicalForm,
    hcf2 hi.1 hP'', card_image_extWord2 i hi.1 (by omega), pow_succ']

/-- Generating polynomial of non-crossing merging-free partitions of `Fin n` by number of
blocks. -/
theorem noncrossingMergingFree_blockPoly (n : ℕ) (hn : 1 ≤ n) :
    ∑ P ∈ Finset.univ.filter (fun P : SetPartition n => P.IsNoncrossing ∧ IsMergingFree P),
      (Polynomial.X : Polynomial ℕ) ^ #P.parts =
    ∑ t ∈ Finset.Icc 1 ((n + 1) / 2),
      Nat.choose (n - 1) (2 * (t - 1)) • (Polynomial.X : Polynomial ℕ) ^ t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · omega
    · rcases m with _ | m
      · have htop_nc : (⊤ : SetPartition 1).IsNoncrossing := Finpartition.isNoncrossing_top
        have htop_mf : IsMergingFree (⊤ : SetPartition 1) := by
          rw [isMergingFree_iff]; intro m₁ _ m₂ _ hlt _; omega
        have heq_top : ∀ P : SetPartition 1, P = ⊤ := fun P => by
          refine Finpartition.ext_of_part fun a _ => ?_
          rw [Finpartition.part_top (mem_univ a)]; ext x
          rw [Subsingleton.elim x a]
          exact ⟨fun _ => mem_univ a, fun _ => P.mem_part_self.2 (mem_univ a)⟩
        have huniv : (univ.filter fun P : SetPartition 1 => P.IsNoncrossing ∧ IsMergingFree P) =
            {⊤} := by
          ext P; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          rw [heq_top P]; exact ⟨fun _ => rfl, fun _ => ⟨htop_nc, htop_mf⟩⟩
        rw [huniv, sum_singleton, (Finpartition.card_parts_eq_one_iff (by simp)).2 rfl]; simp
      · change ∑ P ∈ ncmfFinset (m + 2), (Polynomial.X : Polynomial ℕ) ^ #P.parts = _
        rw [ncmfFinset_sum_recurrence m]
        have hih1 : ∑ P' ∈ ncmfFinset (m + 1), (Polynomial.X : Polynomial ℕ) ^ #P'.parts =
            ∑ t ∈ Finset.Icc 1 (m + 2),
              m.choose (2 * (t - 1)) • (Polynomial.X : Polynomial ℕ) ^ t := by
          rw [ncmfFinset, ih (m + 1) (by omega) (by omega)]
          exact sum_Icc_blockPoly_extend m (m + 2) (by omega)
        have hih2 :
            ∑ i ∈ Finset.Icc 1 m,
              (Polynomial.X : Polynomial ℕ) *
                ∑ P'' ∈ ncmfFinset (m + 2 - i - 1), (Polynomial.X : Polynomial ℕ) ^ #P''.parts =
            ∑ t ∈ Finset.Icc 2 (m + 2),
              m.choose (2 * t - 3) • (Polynomial.X : Polynomial ℕ) ^ t := by
          have hstep1 :
              ∑ i ∈ Finset.Icc 1 m,
                (Polynomial.X : Polynomial ℕ) *
                  ∑ P'' ∈ ncmfFinset (m + 2 - i - 1), (Polynomial.X : Polynomial ℕ) ^ #P''.parts =
              ∑ i ∈ Finset.Icc 1 m,
                ∑ t ∈ Finset.Icc 2 (m + 2),
                  (m - i).choose (2 * t - 4) • (Polynomial.X : Polynomial ℕ) ^ t := by
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [mem_Icc] at hi
            rw [ncmfFinset, ih (m + 2 - i - 1) (by omega) (by omega)]
            have hext := sum_Icc_blockPoly_extend (m - i) (m + 1) (by omega)
            have hsub : m + 2 - i - 1 - 1 = m - i := by omega
            have hadd : (m - i + 2) / 2 = (m + 2 - i - 1 + 1) / 2 := by congr 1; omega
            rw [hsub, ← hadd, hext, Finset.mul_sum]
            refine Finset.sum_bij (fun s _ => s + 1) ?_ ?_ ?_ ?_
            · intro s hs; rw [mem_Icc] at hs ⊢; omega
            · intro _ _ _ _ h; omega
            · intro t ht; rw [mem_Icc] at ht
              exact ⟨t - 1, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
            · intro s hs; rw [mem_Icc] at hs
              rw [show 2 * (s - 1) = 2 * (s + 1) - 4 by omega, mul_smul_comm, ← pow_succ']
          rw [hstep1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [mem_Icc] at ht
          rw [← Finset.sum_smul]
          have hbij : ∑ i ∈ Finset.Icc 1 m, (m - i).choose (2 * t - 4) =
              ∑ r ∈ Finset.range m, r.choose (2 * t - 4) := by
            refine Finset.sum_bij (fun i _ => m - i) ?_ ?_ ?_ ?_
            · intro i hi; rw [mem_Icc] at hi; rw [mem_range]; omega
            · intro i₁ hi₁ i₂ hi₂ h; rw [mem_Icc] at hi₁ hi₂; omega
            · intro r hr; rw [mem_range] at hr
              exact ⟨m - r, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
          rw [hbij, sum_range_choose_hockey, show 2 * t - 4 + 1 = 2 * t - 3 by omega]
        rw [hih1, hih2]
        have hsplit1 : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
          ext t; simp only [mem_Icc, mem_insert]; omega
        have hlhs :
            (∑ t ∈ Finset.Icc 1 (m + 2),
              m.choose (2 * (t - 1)) • (Polynomial.X : Polynomial ℕ) ^ t) +
            (∑ t ∈ Finset.Icc 2 (m + 2),
              m.choose (2 * t - 3) • (Polynomial.X : Polynomial ℕ) ^ t) =
            ∑ t ∈ Finset.Icc 1 (m + 2),
              (m + 1).choose (2 * (t - 1)) • (Polynomial.X : Polynomial ℕ) ^ t := by
          have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 (m + 2) := by simp only [mem_Icc]; omega
          rw [hsplit1, Finset.sum_insert hnot1, Finset.sum_insert hnot1, add_assoc,
            ← Finset.sum_add_distrib]
          congr 1
          · simp
          · refine Finset.sum_congr rfl fun t ht => ?_
            rw [mem_Icc] at ht
            rw [← add_smul, show 2 * (t - 1) = (2 * t - 3) + 1 by omega,
              add_comm (m.choose _), Nat.choose_succ_succ]
        rw [hlhs, ← sum_Icc_blockPoly_extend (m + 1) (m + 2) (by omega)]
        rfl

/-- There is exactly `1` non-crossing merging-free partition of `Fin 1`. -/
theorem card_noncrossingMergingFree_one :
    Fintype.card {P : SetPartition 1 // P.IsNoncrossing ∧ IsMergingFree P} = 1 := by
  have hpoly := congrArg (Polynomial.evalRingHom 1) (noncrossingMergingFree_blockPoly 1 le_rfl)
  simp only [map_sum, map_pow, map_nsmul, Polynomial.coe_evalRingHom, Polynomial.eval_X,
    one_pow, sum_const, smul_eq_mul, mul_one] at hpoly
  rw [Fintype.card_subtype]
  simpa using hpoly

private lemma sum_choose_even_succ (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2), (m + 1).choose (2 * k) = 2 ^ m := by
  have hsplit : Finset.range (m + 2) = insert 0 ((Finset.range (m + 1)).image (· + 1)) := by
    ext k; simp only [mem_range, mem_insert, mem_image]
    exact ⟨fun hk => by rcases k with _ | k; exacts [Or.inl rfl, Or.inr ⟨k, by omega, rfl⟩],
      by rintro (rfl | ⟨j, hj, rfl⟩) <;> omega⟩
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  simp only [mul_zero, Nat.choose_zero_right]
  have hpas : ∑ x ∈ Finset.range (m + 1), (m + 1).choose (2 * (x + 1)) =
      ∑ x ∈ Finset.range (m + 1), (m.choose (2 * x + 1) + m.choose (2 * x + 2)) :=
    Finset.sum_congr rfl fun x _ => by
      rw [show 2 * (x + 1) = (2 * x + 1) + 1 by omega, Nat.choose_succ_succ]
  have h1 : ∀ N, 1 + ∑ x ∈ Finset.range N, (m.choose (2 * x + 1) + m.choose (2 * x + 2)) =
      ∑ j ∈ Finset.range (2 * N + 1), m.choose j := by
    intro N; induction N with
    | zero => simp
    | succ N ihN =>
      calc 1 + ∑ x ∈ Finset.range (N + 1), (m.choose (2 * x + 1) + m.choose (2 * x + 2))
          = (1 + ∑ x ∈ Finset.range N, (m.choose (2 * x + 1) + m.choose (2 * x + 2))) +
              m.choose (2 * N + 1) + m.choose (2 * N + 2) := by
                rw [Finset.sum_range_succ]; omega
        _ = (∑ j ∈ Finset.range (2 * N + 1), m.choose j + m.choose (2 * N + 1)) +
              m.choose (2 * N + 2) := by rw [ihN]
        _ = ∑ j ∈ Finset.range (2 * N + 2), m.choose j + m.choose (2 * N + 2) := by
              rw [← Finset.sum_range_succ]
        _ = ∑ j ∈ Finset.range (2 * (N + 1) + 1), m.choose j := by
              rw [Nat.mul_succ, ← Finset.sum_range_succ]
  rw [hpas, h1 (m + 1), ← Nat.sum_range_choose m]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j _ hjnot; rw [mem_range] at hjnot
  exact Nat.choose_eq_zero_of_lt (by omega)

/-- For all `n ≥ 2`, the number of non-crossing merging-free partitions of `Fin n` equals
`2 ^ (n - 2)`. -/
theorem card_noncrossingMergingFree (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card {P : SetPartition n // P.IsNoncrossing ∧ IsMergingFree P} = 2 ^ (n - 2) := by
  have hpoly := congrArg (Polynomial.evalRingHom 1)
    (noncrossingMergingFree_blockPoly n (by omega))
  simp only [map_sum, map_pow, map_nsmul, Polynomial.coe_evalRingHom, Polynomial.eval_X,
    one_pow, sum_const, smul_eq_mul, mul_one] at hpoly
  rw [Fintype.card_subtype, hpoly]
  set m := n - 2
  rw [show n - 1 = m + 1 by omega, ← sum_choose_even_succ m]
  have hbij : ∑ t ∈ Finset.Icc 1 ((n + 1) / 2), (m + 1).choose (2 * (t - 1)) =
      ∑ k ∈ Finset.range ((n + 1) / 2), (m + 1).choose (2 * k) := by
    refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
    · intro t ht; rw [mem_Icc] at ht; rw [mem_range]; omega
    · intro t₁ ht₁ t₂ ht₂ h; rw [mem_Icc] at ht₁ ht₂; omega
    · intro k hk; rw [mem_range] at hk; exact ⟨k + 1, mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hbij]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k _ hknot; rw [mem_range] at hknot
  exact Nat.choose_eq_zero_of_lt (by omega)

private def tauCetiNoncrossingMergingFreeEquiv (n : ℕ) :
    {P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n)) // IsMergingFree P.1} ≃
      {P : SetPartition n // P.IsNoncrossing ∧ IsMergingFree P} where
  toFun P := ⟨P.1.1, P.1.2, P.2⟩
  invFun P := ⟨⟨P.1, P.2.1⟩, P.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Block-count generating polynomial of merging-free `TauCeti.NoncrossingPartition`s of `Fin n`. -/
theorem tauCeti_noncrossingPartition_isMergingFree_blockPoly (n : ℕ) (hn : 1 ≤ n) :
    ∑ P ∈ Finset.univ.filter
        (fun P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n)) => IsMergingFree P.1),
      (Polynomial.X : Polynomial ℕ) ^ #P.1.parts =
    ∑ t ∈ Finset.Icc 1 ((n + 1) / 2),
      Nat.choose (n - 1) (2 * (t - 1)) • (Polynomial.X : Polynomial ℕ) ^ t := by
  rw [← noncrossingMergingFree_blockPoly n hn]
  refine Finset.sum_bij (fun P _ => P.1) ?_ ?_ ?_ ?_
  · intro P hP
    rw [mem_filter] at hP ⊢
    exact ⟨mem_univ _, P.2, hP.2⟩
  · intro P₁ _ P₂ _ h
    exact Subtype.ext h
  · intro P hP
    rw [mem_filter] at hP
    exact ⟨⟨P, hP.2.1⟩, mem_filter.2 ⟨mem_univ _, hP.2.2⟩, rfl⟩
  · intro _ _
    rfl

/-- There is exactly `1` merging-free `TauCeti.NoncrossingPartition` of `Fin 1`. -/
theorem card_tauCeti_noncrossingPartition_isMergingFree_one :
    Fintype.card
      {P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin 1)) // IsMergingFree P.1} =
      1 :=
  (Fintype.card_congr (tauCetiNoncrossingMergingFreeEquiv 1)).trans
    card_noncrossingMergingFree_one

/-- For all `n ≥ 2`, the number of merging-free `TauCeti.NoncrossingPartition`s of `Fin n`
equals `2 ^ (n - 2)`. -/
theorem card_tauCeti_noncrossingPartition_isMergingFree (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card
      {P : TauCeti.NoncrossingPartition (Finset.univ : Finset (Fin n)) // IsMergingFree P.1} =
      2 ^ (n - 2) :=
  (Fintype.card_congr (tauCetiNoncrossingMergingFreeEquiv n)).trans
    (card_noncrossingMergingFree n hn)

/-! ### Concrete crossing and non-crossing examples -/

private lemma supIndep_of_three {a b c : Finset (Fin 10)}
    (h12 : Disjoint a b) (h13 : Disjoint a c) (h23 : Disjoint b c) :
    ({a, b, c} : Finset (Finset (Fin 10))).SupIndep id := by
  rw [Finset.supIndep_iff_pairwiseDisjoint]; intro x hx y hy hxy
  simp only [mem_coe, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact (hxy rfl).elim | assumption | exact Disjoint.symm ‹_›

/-- The 10-element set partition `1 2 5 7 / 3 9 10 / 4 6 8`
(0-indexed `{0, 1, 4, 6} / {2, 8, 9} / {3, 5, 7}`). -/
def exampleCrossingPartition10 : SetPartition 10 where
  parts := {{0, 1, 4, 6}, {2, 8, 9}, {3, 5, 7}}
  supIndep := supIndep_of_three (by decide) (by decide) (by decide)
  sup_parts := by decide
  bot_notMem := by decide

/-- The 10-element set partition `1 2 3 9 10 / 4 6 7 8 / 5`
(0-indexed `{0, 1, 2, 8, 9} / {3, 5, 6, 7} / {4}`). -/
def exampleNoncrossingPartition10 : SetPartition 10 where
  parts := {{0, 1, 2, 8, 9}, {3, 5, 6, 7}, {4}}
  supIndep := supIndep_of_three (by decide) (by decide) (by decide)
  sup_parts := by decide
  bot_notMem := by decide

private def wordCrossing10 (i : Fin 10) : ℕ :=
  ([0, 0, 1, 2, 0, 2, 0, 2, 1, 1] : List ℕ)[i.1]'(by simp [i.2])

private def wordNoncrossing10 (i : Fin 10) : ℕ :=
  ([0, 0, 0, 1, 2, 1, 1, 1, 0, 0] : List ℕ)[i.1]'(by simp [i.2])

private lemma eq_partitionOfWord_crossing10 :
    exampleCrossingPartition10 = partitionOfWord wordCrossing10 := by
  refine Finpartition.ext_of_part fun a _ => ?_
  rw [part_partitionOfWord]
  fin_cases a <;>
    exact exampleCrossingPartition10.eq_of_mem_parts
      (exampleCrossingPartition10.part_mem.2 (mem_univ _)) (by decide)
      (exampleCrossingPartition10.mem_part_self.2 (mem_univ _)) (by decide)

private lemma eq_partitionOfWord_noncrossing10 :
    exampleNoncrossingPartition10 = partitionOfWord wordNoncrossing10 := by
  refine Finpartition.ext_of_part fun a _ => ?_
  rw [part_partitionOfWord]
  fin_cases a <;>
    exact exampleNoncrossingPartition10.eq_of_mem_parts
      (exampleNoncrossingPartition10.part_mem.2 (mem_univ _)) (by decide)
      (exampleNoncrossingPartition10.mem_part_self.2 (mem_univ _)) (by decide)

/-- Verification that `exampleCrossingPartition10` is merging-free and crossing, whereas
`exampleNoncrossingPartition10` is merging-free and non-crossing. -/
theorem exampleCrossing_and_noncrossing_partition10 :
    exampleCrossingPartition10.parts = {{0, 1, 4, 6}, {2, 8, 9}, {3, 5, 7}} ∧
    IsMergingFree exampleCrossingPartition10 ∧
    ¬exampleCrossingPartition10.IsNoncrossing ∧
    exampleNoncrossingPartition10.parts = {{0, 1, 2, 8, 9}, {3, 5, 6, 7}, {4}} ∧
    IsMergingFree exampleNoncrossingPartition10 ∧
    exampleNoncrossingPartition10.IsNoncrossing := by
  have hcf1 : canonicalForm exampleCrossingPartition10 = wordCrossing10 := by
    rw [eq_partitionOfWord_crossing10]
    exact canonicalForm_partitionOfWord (by rw [isRestrictedGrowth_iff]; decide)
  have hcf2 : canonicalForm exampleNoncrossingPartition10 = wordNoncrossing10 := by
    rw [eq_partitionOfWord_noncrossing10]
    exact canonicalForm_partitionOfWord (by rw [isRestrictedGrowth_iff]; decide)
  have hmf1 : IsMergingFree exampleCrossingPartition10 := by
    rw [isMergingFree_iff_word, hcf1]; dsimp only [IsMergingFreeWord]; decide
  have hmf2 : IsMergingFree exampleNoncrossingPartition10 := by
    rw [isMergingFree_iff_word, hcf2]; dsimp only [IsMergingFreeWord]; decide
  refine ⟨rfl, hmf1, ?_, rfl, hmf2, ?_⟩
  · rw [isNoncrossing_iff_avoids212, hcf1, avoids212_iff]
    intro hav
    exact hav 2 4 8 (by decide) (by decide) (by decide) (by decide)
  · rw [isNoncrossing_iff_avoids212, avoids212_iff_isWeaklyUnimodal hmf2, hcf2,
      isWeaklyUnimodal_iff]
    intro _
    exact ⟨4, by decide, by decide⟩

end

end Papers.arxiv_2101_07081

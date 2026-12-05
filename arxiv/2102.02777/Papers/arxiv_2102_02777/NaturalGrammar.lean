module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph L. Childress, "Recursive Prime
   Factorizations: Dyck Words as Numbers", arXiv:2102.02777 (v4),
   https://arxiv.org/abs/2102.02777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02777.NaturalRPF
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Set.Basic

import PaperLib.Computability.ContextFree.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Squarefree
import TauCeti.NumberTheory.PrimeCounting

/-!
# Formal-Language Characterizations and Automata for Minimal Natural RPFs

Language-theoretic results on `𝒟_{r_min}` from Childress, *Recursive Prime Factorizations: Dyck
Words as Numbers* (`arXiv:2102.02777v4`), proved unconditionally under standard Lean axioms.

## Main declarations

* `stdMinNatRPFLang_ssubset_dyckLanguage`: proper inclusion `𝒟_{r_min} ⊂ 𝒟` via `(())()`.
* `toList_mem_stdMinNatRPFLang_iff_chunks`, `toList_mem_stdMinNatRPFLang_iff_of_two_le_semilength`:
  structural chunk and first-return characterizations of `stdMinNatRPFLang`.
* `AvoidsMinNatPatterns`, `mem_stdMinNatRPFLang_iff_avoids`, `rpfAvoidDFA`,
  `rpfAvoidDFA_accepts_eq`, `stdMinNatRPFLang_isContextFree`: pattern avoidance, 5-state DFA, and
  context-freeness of `𝒟_{r_min}` via intersection with a regular language.
* `StdMinNatNT`, `stdMinNatCFG`, `stdMinNatCFG_language_eq`: unconditional proof of the 7-rule CFG
  retained from `v1`.
* `stdMinNatRPFLang_not_isRegular`, `primeDyckDFA`, `primeDyckDFA_accepts_eq`, `primeDyckRegex`,
  `semiprimeDyckRegex`, `primeDyckRegex_map_matches_eq`, `semiprimeDyckRegex_map_matches_eq`:
  non-regularity of `𝒟_{r_min}`, 6-state prime DFA, and prime/semiprime binary regular expressions.

## Source correspondence & notes

* `RPFs.tex` Section 2.4 (`thm:StdMinNaturalRPFIsProperSubsetOfD`, lines 675–698), Section 2.8
  (`thm:EquivalentDefinitionsOfRPFNMin`, `thm:RPFChomskySch`, lines 1084–1180), Section 5.4
  (`RPFs.tex` lines 2027, 2046–2047), plus `stdMinNatCFG` retained from `v1`.
-/

public section

namespace Papers.arxiv_2102_02777

open scoped Computability

/-! ### Semilength helpers, structural chunk characterizations, and proper inclusion -/

private lemma toList_zero_eq : ((0 : DyckWord) : List DyckStep) = [] := rfl
private lemma toList_add_eq (p q : DyckWord) : (p + q).toList = p.toList ++ q.toList := rfl
private lemma toList_nest_eq (p : DyckWord) :
    p.nest.toList = [DyckStep.U] ++ p.toList ++ [DyckStep.D] := rfl

private lemma nest_insidePart_of_isNested {c : DyckWord} (hc : c.IsNested) :
    c.insidePart.nest = c := by
  have h2 : c.outsidePart = 0 := by rw [← DyckWord.nest_denest c hc, DyckWord.outsidePart_nest]
  simpa [h2] using DyckWord.nest_insidePart_add_outsidePart hc.1

/-- A `DyckWord` has semilength `0` iff it is `0`. -/
theorem dyckWord_semilength_eq_zero_iff (d : DyckWord) : d.semilength = 0 ↔ d = 0 := by
  refine ⟨fun h ↦ DyckWord.toList_eq_nil.mp ?_, fun h ↦ h ▸ DyckWord.semilength_zero⟩
  have hlen := d.two_mul_semilength_eq_length
  exact List.length_eq_zero_iff.mp (by omega)

/-- A `DyckWord` has semilength `1` iff it is the empty pair `(0 : DyckWord).nest`. -/
theorem dyckWord_semilength_eq_one_iff (d : DyckWord) :
    d.semilength = 1 ↔ d = (0 : DyckWord).nest := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hd0 : d ≠ 0 := fun h0 ↦ by simp [h0] at h
  have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hd0
  have hin : d.insidePart = 0 := (dyckWord_semilength_eq_zero_iff _).mp (by omega)
  have hout : d.outsidePart = 0 := (dyckWord_semilength_eq_zero_iff _).mp (by omega)
  simpa [hin, hout] using (DyckWord.nest_insidePart_add_outsidePart hd0).symm

/-- Structural chunk characterization of `stdMinNatRPFLang`. -/
theorem toList_mem_stdMinNatRPFLang_iff_chunks (d : DyckWord) :
    d.toList ∈ stdMinNatRPFLang ↔
      d = 0 ∨ d = (0 : DyckWord).nest ∨
        ((∀ c ∈ dyckChunks d, c.insidePart.toList ∈ stdMinNatRPFLang) ∧
          ∃ hne : dyckChunks d ≠ [], (dyckChunks d).getLast hne ≠ (0 : DyckWord).nest) := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (mem_stdMinNatRPFLang_iff _).mp hd
    obtain rfl : rpfNatSpellWord n = d := DyckWord.ext hn
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
    · obtain rfl : n = 0 := by omega
      exact Or.inl rpfNatSpellWord_zero
    · exact Or.inr (Or.inl rpfNatSpellWord_one)
    · right; right
      have hcs : dyckChunks (rpfNatSpellWord n) = (List.range (maxPrimeCount n)).map fun i ↦
          (rpfNatSpellWord (n.factorization (Nat.nth Nat.Prime i))).nest := by
        rw [rpfNatSpellWord_of_one_lt hn1, dyckChunks_sum_nest]
      refine ⟨fun c hc ↦ ?_, ?_⟩
      · rcases List.mem_map.mp (hcs ▸ hc) with ⟨i, _, rfl⟩
        rw [DyckWord.insidePart_nest]; exact rpfNatSpellWord_mem_stdMinNatRPFLang _
      · have hm : 0 < maxPrimeCount n := maxPrimeCount_pos_of_one_lt hn1
        have hne : dyckChunks (rpfNatSpellWord n) ≠ [] := by simp [hcs, hm.ne']
        refine ⟨hne, fun hlast ↦ last_prime_factorization_ne_zero hn1 ?_⟩
        have hget : (dyckChunks (rpfNatSpellWord n)).getLast hne =
            (rpfNatSpellWord (n.factorization (Nat.nth Nat.Prime (maxPrimeCount n - 1)))).nest := by
          simp [hcs, List.getLast_eq_getElem]
        simpa using congrArg DyckWord.insidePart (hget.symm.trans hlast)
  · rcases hd with rfl | rfl | ⟨hall, hne, hlast⟩
    · exact rpfNatSpellWord_zero ▸ rpfNatSpellWord_mem_stdMinNatRPFLang 0
    · exact rpfNatSpellWord_one ▸ rpfNatSpellWord_mem_stdMinNatRPFLang 1
    · set cs := dyckChunks d
      let exps : List ℕ := cs.map fun c ↦ rpfNatEval c.insidePart
      have hexps_ne : exps ≠ [] := by simp [exps, hne]
      have hexps_last : exps.getLast hexps_ne ≠ 0 := by
        rw [show exps.getLast hexps_ne = rpfNatEval (cs.getLast hne).insidePart by
          simp [exps, List.getLast_map]]
        refine (rpfNatEval_pos fun h0 ↦ hlast ?_).ne'
        exact (h0 ▸ nest_insidePart_of_isNested
          (mem_dyckChunks_isNested (List.getLast_mem hne))).symm
      have hspell := rpfNatSpellWord_prod_nthPrime hexps_ne hexps_last
      have hmap : (exps.map fun e ↦ (rpfNatSpellWord e).nest) = cs := by
        refine List.ext_getElem (by simp [exps]) fun i _ hi ↦ ?_
        simp only [exps, List.getElem_map,
          rpfNatSpellWord_rpfNatEval (hall cs[i] (List.getElem_mem hi))]
        exact nest_insidePart_of_isNested (mem_dyckChunks_isNested (List.getElem_mem hi))
      rw [hmap, dyckChunks_sum] at hspell
      exact hspell ▸ rpfNatSpellWord_mem_stdMinNatRPFLang _

/-- The word `[U, U, D, D, U, D]` (`(())()`) belongs to `dyckLanguage`. -/
theorem counterexample_uuddud_mem_dyckLanguage :
    [DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D, DyckStep.U, DyckStep.D] ∈ dyckLanguage :=
  toList_mem_dyckLanguage ((0 : DyckWord).nest.nest + (0 : DyckWord).nest)

/-- The Dyck word `[U, U, D, D, U, D]` (`(())()`) does not belong to `stdMinNatRPFLang`. -/
theorem counterexample_uuddud_notMem_stdMinNatRPFLang :
    [DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D, DyckStep.U, DyckStep.D] ∉
      stdMinNatRPFLang := by
  let d₀ : DyckWord := (0 : DyckWord).nest.nest + (0 : DyckWord).nest
  change d₀.toList ∉ stdMinNatRPFLang; rw [toList_mem_stdMinNatRPFLang_iff_chunks]
  have hd0 : d₀ ≠ 0 := fun h ↦ by have := congrArg DyckWord.semilength h; simp [d₀] at this
  have hd1 : d₀ ≠ (0 : DyckWord).nest := fun h ↦ by
    have := congrArg DyckWord.semilength h; simp [d₀] at this
  have hcs : dyckChunks d₀ = [(0 : DyckWord).nest.nest, (0 : DyckWord).nest] := by simp [d₀]
  simp [hd0, hd1, hcs]

/-- `stdMinNatRPFLang` is a strict sublanguage of `dyckLanguage`. -/
theorem stdMinNatRPFLang_ssubset_dyckLanguage : stdMinNatRPFLang < dyckLanguage :=
  lt_of_le_not_ge stdMinNatRPFLang_le_dyckLanguage fun hge ↦
    counterexample_uuddud_notMem_stdMinNatRPFLang (hge counterexample_uuddud_mem_dyckLanguage)

/-- Set-inclusion form of `stdMinNatRPFLang_ssubset_dyckLanguage`. -/
theorem stdMinNatRPFLang_set_ssubset_dyckLanguage :
    ({ w | w ∈ stdMinNatRPFLang } : Set (List DyckStep)) ⊂ { w | w ∈ dyckLanguage } := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun w hw ↦ stdMinNatRPFLang_le_dyckLanguage hw, fun h ↦ ?_⟩
  have hmem : [DyckStep.U, DyckStep.U, DyckStep.D, DyckStep.D, DyckStep.U, DyckStep.D] ∈
      ({ w | w ∈ dyckLanguage } : Set (List DyckStep)) := counterexample_uuddud_mem_dyckLanguage
  rw [← h] at hmem; exact counterexample_uuddud_notMem_stdMinNatRPFLang hmem

/-- First-return recursive characterization of `stdMinNatRPFLang` when `2 ≤ d.semilength`. -/
theorem toList_mem_stdMinNatRPFLang_iff_of_two_le_semilength {d : DyckWord}
    (hd : 2 ≤ d.semilength) :
    d.toList ∈ stdMinNatRPFLang ↔
      d.insidePart.toList ∈ stdMinNatRPFLang ∧
        (d.outsidePart = 0 ∨
          2 ≤ d.outsidePart.semilength ∧ d.outsidePart.toList ∈ stdMinNatRPFLang) := by
  have hd0 : d ≠ 0 := fun h ↦ by simp [h] at hd
  have hd1 : d ≠ (0 : DyckWord).nest := fun h ↦ by simp [h] at hd
  have hcs : dyckChunks d = d.insidePart.nest :: dyckChunks d.outsidePart :=
    dyckChunks_of_ne_zero hd0
  rw [toList_mem_stdMinNatRPFLang_iff_chunks]; simp only [hd0, hd1, false_or]
  by_cases hout0 : d.outsidePart = 0
  · have hcs1 : dyckChunks d = [d.insidePart.nest] := by simp [hcs, hout0]
    have hin_ne : d.insidePart ≠ 0 := fun h0 ↦ hd1 <| by
      simpa [h0, hout0] using (DyckWord.nest_insidePart_add_outsidePart hd0).symm
    simp only [hout0, true_or, and_true]
    refine ⟨fun ⟨hall, _⟩ ↦ ?_, fun hin ↦ ⟨?_, by simp [hcs1], ?_⟩⟩
    · have hm := hall d.insidePart.nest (by simp [hcs1]); rwa [DyckWord.insidePart_nest] at hm
    · intro c hc; obtain rfl := List.mem_singleton.mp (hcs1 ▸ hc); rwa [DyckWord.insidePart_nest]
    · simp only [hcs1, List.getLast_singleton]
      exact fun heq ↦ hin_ne (by simpa using congrArg DyckWord.insidePart heq)
  · have hout_cs_ne : dyckChunks d.outsidePart ≠ [] := by simpa using hout0
    simp only [hout0, false_or]
    by_cases hout2 : 2 ≤ d.outsidePart.semilength
    · have hout1 : d.outsidePart ≠ (0 : DyckWord).nest := fun h ↦ by simp [h] at hout2
      rw [toList_mem_stdMinNatRPFLang_iff_chunks d.outsidePart]
      simp only [hout2, true_and, hout0, hout1, false_or]
      refine ⟨fun ⟨hall, _, hlast⟩ ↦ ⟨?_, fun c hc ↦ hall c (by simp [hcs, hc]), hout_cs_ne, ?_⟩,
        fun ⟨hin, hall, _, hlast⟩ ↦ ⟨?_, by simp [hcs], ?_⟩⟩
      · have hm := hall d.insidePart.nest (by simp [hcs]); rwa [DyckWord.insidePart_nest] at hm
      · simpa [hcs, List.getLast_cons hout_cs_ne] using hlast
      · intro c hc
        rcases List.mem_cons.mp (hcs ▸ hc) with rfl | hc'
        · rwa [DyckWord.insidePart_nest]
        · exact hall c hc'
      · simpa [hcs, List.getLast_cons hout_cs_ne] using hlast
    · simp only [hout2, false_and, and_false, iff_false, not_and, not_exists]; intro _ _
      have hout_sem1 : d.outsidePart.semilength = 1 := by
        have : d.outsidePart.semilength ≠ 0 := by
          simpa [dyckWord_semilength_eq_zero_iff] using hout0
        omega
      rw [(dyckWord_semilength_eq_one_iff _).mp hout_sem1] at hcs; simp [hcs]

/-! ### Non-numerical pattern avoidance characterization -/

/-- Pattern-avoidance predicate: `w` avoids infix `[D, U, D, D]` and suffix `[D, U, D]`. -/
def AvoidsMinNatPatterns (w : List DyckStep) : Prop :=
  ¬ ([DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] <:+: w) ∧
    ¬ ([DyckStep.D, DyckStep.U, DyckStep.D] <:+ w)

theorem avoidsMinNatPatterns_def (w : List DyckStep) :
    AvoidsMinNatPatterns w = (¬ ([DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] <:+: w) ∧
      ¬ ([DyckStep.D, DyckStep.U, DyckStep.D] <:+ w)) := by rfl

@[simp, grind =]
theorem avoidsMinNatPatterns_iff (w : List DyckStep) :
    AvoidsMinNatPatterns w ↔ ¬ ([DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] <:+: w) ∧
      ¬ ([DyckStep.D, DyckStep.U, DyckStep.D] <:+ w) := by rfl

private lemma dudd_infix_append_dyckWord_iff (u : List DyckStep) (q : DyckWord) :
    [DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] <:+: u ++ q.toList ↔
      [DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] <:+: u ∨
        [DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] <:+: q.toList := by
  refine ⟨fun ⟨s, t, hst⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases h1 : u.length ≤ s.length
    · right; refine ⟨s.drop u.length, t, ?_⟩
      have hd := congrArg (List.drop u.length) hst
      rw [List.append_assoc, List.drop_append_of_le_length h1, List.drop_left] at hd
      simpa [List.append_assoc] using hd
    · by_cases h2 : s.length + 4 ≤ u.length
      · left; refine ⟨s, t.take (u.length - (s.length + 4)), ?_⟩
        have ht := congrArg (List.take u.length) hst
        have hsp : (s ++ [DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D]).length =
            s.length + 4 := by simp
        rwa [List.take_append, List.take_of_length_le (by omega), hsp, List.take_left] at ht
      · exfalso
        have hd := congrArg (List.drop u.length) hst
        rw [List.append_assoc, List.drop_append, List.drop_of_length_le (by omega),
          List.nil_append, List.drop_append_of_le_length (by simp; omega), List.drop_left] at hd
        rcases (by omega : u.length - s.length = 1 ∨ u.length - s.length = 2 ∨
            u.length - s.length = 3) with hk | hk | hk
        · have hbad := q.count_D_le_count_U 3; rw [← hd, hk] at hbad; simp at hbad
        · have hbad := q.count_D_le_count_U 1; rw [← hd, hk] at hbad; simp at hbad
        · have hbad := q.count_D_le_count_U 1; rw [← hd, hk] at hbad; simp at hbad
  · rcases h with ⟨s, t, hst⟩ | ⟨s, t, hst⟩
    · exact ⟨s, t ++ q.toList, by simp [← hst, List.append_assoc]⟩
    · exact ⟨u ++ s, t, by simp [← hst, List.append_assoc]⟩

private lemma not_dud_suffix_nest (a : DyckWord) :
    ¬ ([DyckStep.D, DyckStep.U, DyckStep.D] <:+ a.nest.toList) := by
  rintro ⟨s, hs⟩; rw [toList_nest_eq] at hs
  by_cases ha : a = 0
  · subst ha; have := congrArg List.length hs; simp [toList_zero_eq] at this
  · have hne : a.toList ≠ [] := DyckWord.toList_ne_nil.mpr ha
    have ha_eq : a.toList = a.toList.dropLast ++ [DyckStep.D] := by
      conv_lhs => rw [← List.dropLast_append_getLast hne, a.getLast_eq_D hne]
    rw [ha_eq] at hs
    have hs1 : (s ++ [DyckStep.D, DyckStep.U]) ++ [DyckStep.D] =
        ([DyckStep.U] ++ a.toList.dropLast ++ [DyckStep.D]) ++ [DyckStep.D] := by
      simpa [List.append_assoc] using hs
    have hs2 : (s ++ [DyckStep.D]) ++ [DyckStep.U] =
        ([DyckStep.U] ++ a.toList.dropLast) ++ [DyckStep.D] := by
      simpa [List.append_assoc] using (List.append_inj' hs1 rfl).1
    exact absurd (List.append_inj' hs2 rfl).2 (by decide)

private lemma dudd_infix_nest_iff (a : DyckWord) :
    [DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] <:+: a.nest.toList ↔
      [DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] <:+: a.toList ∨
        [DyckStep.D, DyckStep.U, DyckStep.D] <:+ a.toList := by
  rw [toList_nest_eq]
  refine ⟨fun ⟨s, t, hst⟩ ↦ ?_, fun h ↦ ?_⟩
  · cases s with
    | nil => simp at hst
    | cons c s' =>
      rcases List.cons.inj hst with ⟨rfl, hst'⟩
      by_cases ht : t = []
      · subst ht; right; refine ⟨s', ?_⟩
        have : (s' ++ [DyckStep.D, DyckStep.U, DyckStep.D]) ++ [DyckStep.D] =
            a.toList ++ [DyckStep.D] := by simpa [List.append_assoc] using hst'
        exact (List.append_inj' this rfl).1
      · left; refine ⟨s', t.dropLast, ?_⟩
        rw [(List.dropLast_append_getLast ht).symm] at hst'
        have : (s' ++ [DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] ++ t.dropLast) ++
            [t.getLast ht] = a.toList ++ [DyckStep.D] := by simpa [List.append_assoc] using hst'
        exact (List.append_inj' this rfl).1
  · rcases h with ⟨s, t, hst⟩ | ⟨s, hs⟩
    · exact ⟨DyckStep.U :: s, t ++ [DyckStep.D], by simp [← hst, List.append_assoc]⟩
    · exact ⟨DyckStep.U :: s, [], by simp [← hs, List.append_assoc]⟩

private lemma avoidsMinNatPatterns_nest_iff (a : DyckWord) :
    AvoidsMinNatPatterns a.nest.toList ↔ AvoidsMinNatPatterns a.toList := by
  simp only [avoidsMinNatPatterns_iff, dudd_infix_nest_iff, not_dud_suffix_nest, not_false_eq_true,
    and_true, not_or]

private lemma suffix_append_iff_of_length_le {α : Type*} {u v w : List α}
    (hlen : u.length ≤ w.length) : u <:+ v ++ w ↔ u <:+ w := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨v ++ s, by rw [List.append_assoc, hs]⟩⟩
  have hv_le : v.length ≤ s.length := by
    have := congrArg List.length hs; simp only [List.length_append] at this; omega
  have hd := congrArg (List.drop v.length) hs
  exact ⟨s.drop v.length, by rwa [List.drop_append_of_le_length hv_le, List.drop_left] at hd⟩

private lemma not_dud_suffix_add_iff {p q : DyckWord} (hp : p ≠ 0) (hq : q ≠ 0) :
    ¬ ([DyckStep.D, DyckStep.U, DyckStep.D] <:+ (p + q).toList) ↔
      2 ≤ q.semilength ∧ ¬ ([DyckStep.D, DyckStep.U, DyckStep.D] <:+ q.toList) := by
  rw [toList_add_eq]
  by_cases hq2 : 2 ≤ q.semilength
  · simp only [hq2, true_and]; refine not_congr (suffix_append_iff_of_length_le ?_)
    have := q.two_mul_semilength_eq_length; simp; omega
  · simp only [hq2, false_and, iff_false, not_not]
    have hq0 : q.semilength ≠ 0 := (dyckWord_semilength_eq_zero_iff q).not.mpr hq
    have hq1 : q.semilength = 1 := by omega
    have hp_ne : p.toList ≠ [] := DyckWord.toList_ne_nil.mpr hp
    have hp_eq : p.toList = p.toList.dropLast ++ [DyckStep.D] := by
      conv_lhs => rw [← List.dropLast_append_getLast hp_ne, p.getLast_eq_D hp_ne]
    refine ⟨p.toList.dropLast, ?_⟩
    rw [hp_eq, (dyckWord_semilength_eq_one_iff _).mp hq1, toList_nest_eq, toList_zero_eq]
    simp [List.append_assoc]

private lemma avoids_add_of_two_le {p q : DyckWord} (hp : p ≠ 0) (hq2 : 2 ≤ q.semilength)
    (havp : ¬ ([DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] <:+: p.toList))
    (havq : AvoidsMinNatPatterns q.toList) : AvoidsMinNatPatterns (p + q).toList := by
  have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hq2
  rw [avoidsMinNatPatterns_iff, not_dud_suffix_add_iff hp hq0, toList_add_eq,
    dudd_infix_append_dyckWord_iff]
  exact ⟨not_or.mpr ⟨havp, havq.1⟩, hq2, havq.2⟩

private lemma toList_mem_stdMinNatRPFLang_iff_avoids (d : DyckWord) :
    d.toList ∈ stdMinNatRPFLang ↔ AvoidsMinNatPatterns d.toList := by
  have main : ∀ k : ℕ, ∀ d : DyckWord, d.semilength = k →
      (d.toList ∈ stdMinNatRPFLang ↔ AvoidsMinNatPatterns d.toList) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro d hk; subst hk
      by_cases hd2 : 2 ≤ d.semilength
      · have hd0 : d ≠ 0 := fun h ↦ by simp [h] at hd2
        rw [toList_mem_stdMinNatRPFLang_iff_of_two_le_semilength hd2,
          ih _ (DyckWord.semilength_insidePart_lt hd0) d.insidePart rfl]
        have hd_eq := (DyckWord.nest_insidePart_add_outsidePart hd0).symm
        by_cases hout0 : d.outsidePart = 0
        · simp only [hout0, true_or, and_true]
          conv_rhs => rw [show d = d.insidePart.nest by simpa [hout0] using hd_eq]
          exact (avoidsMinNatPatterns_nest_iff d.insidePart).symm
        · rw [ih _ (DyckWord.semilength_outsidePart_lt hd0) d.outsidePart rfl]
          simp only [hout0, false_or]; conv_rhs => rw [hd_eq]
          rw [← avoidsMinNatPatterns_nest_iff d.insidePart]
          refine ⟨fun ⟨h1, h2, h3⟩ ↦ avoids_add_of_two_le DyckWord.nest_ne_zero h2 h1.1 h3,
            fun h ↦ ?_⟩
          rw [avoidsMinNatPatterns_iff, not_dud_suffix_add_iff DyckWord.nest_ne_zero hout0,
            toList_add_eq, dudd_infix_append_dyckWord_iff, not_or] at h
          exact ⟨⟨h.1.1, not_dud_suffix_nest _⟩, h.2.1, h.1.2, h.2.2⟩
      · rcases (by omega : d.semilength = 0 ∨ d.semilength = 1) with h0 | h1
        · rw [(dyckWord_semilength_eq_zero_iff _).mp h0]
          exact ⟨fun _ ↦ by simp [avoidsMinNatPatterns_iff, toList_zero_eq],
            fun _ ↦ rpfNatSpellWord_zero ▸ rpfNatSpellWord_mem_stdMinNatRPFLang 0⟩
        · rw [(dyckWord_semilength_eq_one_iff _).mp h1]
          exact ⟨fun _ ↦ (avoidsMinNatPatterns_nest_iff 0).mpr
              (by rw [avoidsMinNatPatterns_iff]; decide),
            fun _ ↦ rpfNatSpellWord_one ▸ rpfNatSpellWord_mem_stdMinNatRPFLang 1⟩
  exact main d.semilength d rfl

/-- Equivalence of the numerical spelling definition and the non-numerical pattern-avoidance
definition of `stdMinNatRPFLang`. -/
theorem mem_stdMinNatRPFLang_iff_avoids (w : List DyckStep) :
    w ∈ stdMinNatRPFLang ↔ w ∈ dyckLanguage ∧ AvoidsMinNatPatterns w := by
  refine ⟨fun hw ↦ ?_, fun ⟨hdyck, hav⟩ ↦ ?_⟩
  · have hdyck : w ∈ dyckLanguage := stdMinNatRPFLang_le_dyckLanguage hw
    rw [dyckLanguage_def] at hdyck; obtain ⟨d, rfl⟩ := hdyck
    exact ⟨toList_mem_dyckLanguage d, (toList_mem_stdMinNatRPFLang_iff_avoids d).mp hw⟩
  · rw [dyckLanguage_def] at hdyck; obtain ⟨d, rfl⟩ := hdyck
    exact (toList_mem_stdMinNatRPFLang_iff_avoids d).mpr hav

/-- Set equality between `stdMinNatRPFLang` and the pattern-avoiding sublanguage of `𝒟`. -/
theorem stdMinNatRPFLang_eq_avoids :
    stdMinNatRPFLang = { w ∈ dyckLanguage | AvoidsMinNatPatterns w } :=
  Language.ext mem_stdMinNatRPFLang_iff_avoids

/-! ### Five-state pattern-avoidance DFA and context-freeness of `𝒟_{r_min}` -/

private abbrev rpfAvoidStepImpl : Fin 5 → DyckStep → Fin 5
  | 0, .U => 0 | 0, .D => 1 | 1, .U => 2 | 1, .D => 1
  | 2, .U => 0 | 2, .D => 3 | 3, .U => 2 | 3, .D => 4 | 4, _ => 4

/-- Transition function for the five-state DFA recognizing `AvoidsMinNatPatterns`. -/
def rpfAvoidStep : Fin 5 → DyckStep → Fin 5 := rpfAvoidStepImpl

theorem rpfAvoidStep_def (q : Fin 5) (a : DyckStep) :
    rpfAvoidStep q a = match q, a with
      | 0, .U => 0 | 0, .D => 1 | 1, .U => 2 | 1, .D => 1
      | 2, .U => 0 | 2, .D => 3 | 3, .U => 2 | 3, .D => 4 | 4, _ => 4 := by rfl

private abbrev rpfAvoidDFAImpl : DFA DyckStep (Fin 5) where
  step := rpfAvoidStepImpl
  start := 0
  accept := {0, 1, 2}

/-- Five-state DFA recognizing words avoiding `[D, U, D, D]` and suffix `[D, U, D]`. -/
def rpfAvoidDFA : DFA DyckStep (Fin 5) := rpfAvoidDFAImpl

theorem rpfAvoidDFA_def :
    rpfAvoidDFA = { step := rpfAvoidStep, start := 0, accept := {0, 1, 2} } := by rfl

private lemma infix_append_singleton_iff {α : Type*} (p w : List α) (a : α) :
    p <:+: w ++ [a] ↔ p <:+: w ∨ p <:+ w ++ [a] := by
  refine ⟨fun ⟨s, t, hst⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases ht : t = []
    · subst ht; exact Or.inr ⟨s, by simpa using hst⟩
    · left; refine ⟨s, t.dropLast, ?_⟩
      rw [(List.dropLast_append_getLast ht).symm] at hst
      have : (s ++ p ++ t.dropLast) ++ [t.getLast ht] = w ++ [a] := by
        simpa [List.append_assoc] using hst
      exact (List.append_inj' this rfl).1
  · rcases h with ⟨s, t, rfl⟩ | ⟨s, hs⟩
    · exact ⟨s, t ++ [a], by simp [List.append_assoc]⟩
    · exact ⟨s, [], by simpa [List.append_assoc] using hs⟩

private lemma suffix_append_singleton_iff {α : Type*} (u w : List α) (b a : α) :
    u ++ [b] <:+ w ++ [a] ↔ b = a ∧ u <:+ w := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨rfl, s, hs⟩ ↦ ⟨s, by simp [← hs, List.append_assoc]⟩⟩
  have hs' : (s ++ u) ++ [b] = w ++ [a] := by simpa [List.append_assoc] using hs
  obtain ⟨h1, h2⟩ := List.append_inj' hs' rfl
  exact ⟨by simpa using h2, s, h1⟩

private noncomputable def rpfAvoidState (w : List DyckStep) : Fin 5 := by
  classical
  exact if [DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] <:+: w then 4
    else if [DyckStep.D, DyckStep.U, DyckStep.D] <:+ w then 3
    else if [DyckStep.D, DyckStep.U] <:+ w then 2
    else if [DyckStep.D] <:+ w then 1 else 0

private lemma rpfAvoidDFA_eval_eq_state (w : List DyckStep) :
    rpfAvoidDFAImpl.eval w = rpfAvoidState w := by
  classical
  induction w using List.reverseRecOn with
  | nil => simp [rpfAvoidState, DFA.eval_nil]
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton, ih]
    have hinf := infix_append_singleton_iff [DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] w a
    have hs4 := suffix_append_singleton_iff [DyckStep.D, DyckStep.U, DyckStep.D] w DyckStep.D a
    have hs3 := suffix_append_singleton_iff [DyckStep.D, DyckStep.U] w DyckStep.D a
    have hs2 := suffix_append_singleton_iff [DyckStep.D] w DyckStep.U a
    have hs1 : [DyckStep.D] <:+ w ++ [a] ↔ DyckStep.D = a := by simp
    have hd_of_dud : [DyckStep.D, DyckStep.U, DyckStep.D] <:+ w → [DyckStep.D] <:+ w :=
      fun ⟨s, hs⟩ ↦ ⟨s ++ [DyckStep.D, DyckStep.U], by simp [← hs, List.append_assoc]⟩
    have hnot_du_of_d : [DyckStep.D] <:+ w → ¬ ([DyckStep.D, DyckStep.U] <:+ w) := by
      rintro ⟨s, hs⟩ ⟨t, ht⟩; rw [← hs] at ht
      exact absurd ((suffix_append_singleton_iff [DyckStep.D] s .U .D).mp ⟨t, ht⟩).1 (by decide)
    dsimp only [rpfAvoidDFAImpl, rpfAvoidState]
    split_ifs at * <;> cases a <;> simp_all [rpfAvoidStepImpl]

/-- `rpfAvoidDFA` reaches sink state `4` iff `w` contains `[D, U, D, D]` as an infix. -/
theorem rpfAvoidDFA_eval_eq_four_iff (w : List DyckStep) :
    rpfAvoidDFA.eval w = 4 ↔ [DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] <:+: w := by
  classical
  change rpfAvoidDFAImpl.eval w = 4 ↔ _
  rw [rpfAvoidDFA_eval_eq_state]; dsimp [rpfAvoidState]; split_ifs <;> simp_all

/-- `rpfAvoidDFA` ends in state `3` iff `w` avoids `[D, U, D, D]` and ends with `[D, U, D]`. -/
theorem rpfAvoidDFA_eval_eq_three_iff (w : List DyckStep) :
    rpfAvoidDFA.eval w = 3 ↔
      ¬ ([DyckStep.D, DyckStep.U, DyckStep.D, DyckStep.D] <:+: w) ∧
        [DyckStep.D, DyckStep.U, DyckStep.D] <:+ w := by
  classical
  change rpfAvoidDFAImpl.eval w = 3 ↔ _
  rw [rpfAvoidDFA_eval_eq_state]; dsimp [rpfAvoidState]; split_ifs <;> simp_all

/-- `rpfAvoidDFA` accepts precisely the words over `DyckStep` satisfying `AvoidsMinNatPatterns`. -/
theorem rpfAvoidDFA_accepts_eq :
    rpfAvoidDFA.accepts = { w : List DyckStep | AvoidsMinNatPatterns w } := by
  classical
  refine Language.ext fun w ↦ ?_
  change rpfAvoidDFAImpl.eval w ∈ ({0, 1, 2} : Set (Fin 5)) ↔ AvoidsMinNatPatterns w
  rw [rpfAvoidDFA_eval_eq_state, avoidsMinNatPatterns_iff]
  dsimp [rpfAvoidState]; split_ifs <;> simp_all

/-- The language accepted by `rpfAvoidDFA` is regular. -/
theorem rpfAvoidDFA_accepts_isRegular : rpfAvoidDFA.accepts.IsRegular :=
  Language.isRegular_iff.{0, 0}.mpr ⟨Fin 5, inferInstance, rpfAvoidDFA, rfl⟩

/-- `stdMinNatRPFLang` equals the intersection of `dyckLanguage` with `rpfAvoidDFA.accepts`. -/
theorem stdMinNatRPFLang_eq_dyck_inf_regular :
    stdMinNatRPFLang = dyckLanguage ⊓ rpfAvoidDFA.accepts := by
  rw [stdMinNatRPFLang_eq_avoids, rpfAvoidDFA_accepts_eq]; rfl

/-- Homomorphic-image Chomsky–Schützenberger representation of `stdMinNatRPFLang`. -/
theorem stdMinNatRPFLang_eq_map_id_dyck_inf_regular :
    Language.map id (dyckLanguage ⊓ rpfAvoidDFA.accepts) = stdMinNatRPFLang := by
  rw [Language.map_id, stdMinNatRPFLang_eq_dyck_inf_regular]

/-- The standard minimal natural RPF language `stdMinNatRPFLang` is context-free. -/
theorem stdMinNatRPFLang_isContextFree : stdMinNatRPFLang.IsContextFree := by
  rw [stdMinNatRPFLang_eq_dyck_inf_regular]
  exact dyckLanguage_isContextFree.inf_isRegular rpfAvoidDFA_accepts_isRegular

/-! ### Seven-production context-free grammar for `𝒟_{r_min}` -/

/-- Nonterminal alphabet `{N, S}` for the seven-production CFG generating `stdMinNatRPFLang`. -/
inductive StdMinNatNT | N | S deriving DecidableEq

instance instFintypeStdMinNatNT : Fintype StdMinNatNT where
  elems := {.N, .S}
  complete x := by cases x <;> simp

private abbrev stdMinNatCFGImpl : ContextFreeGrammar DyckStep where
  NT := StdMinNatNT
  initial := .N
  rules :=
    { ⟨.N, []⟩, ⟨.N, [.terminal .U, .terminal .D]⟩, ⟨.N, [.nonterminal .S]⟩,
      ⟨.S, [.nonterminal .S, .nonterminal .S]⟩,
      ⟨.S, [.terminal .U, .terminal .D, .nonterminal .S]⟩,
      ⟨.S, [.terminal .U, .nonterminal .S, .terminal .D]⟩,
      ⟨.S, [.terminal .U, .terminal .U, .terminal .D, .terminal .D]⟩ }

/-- The seven-production CFG `N → ε | () | S`, `S → S S | () S | ( S ) | (())`. -/
def stdMinNatCFG : ContextFreeGrammar DyckStep := stdMinNatCFGImpl

theorem stdMinNatCFG_def :
    stdMinNatCFG =
      { NT := StdMinNatNT, initial := .N,
        rules :=
          { ⟨.N, []⟩, ⟨.N, [.terminal .U, .terminal .D]⟩, ⟨.N, [.nonterminal .S]⟩,
            ⟨.S, [.nonterminal .S, .nonterminal .S]⟩,
            ⟨.S, [.terminal .U, .terminal .D, .nonterminal .S]⟩,
            ⟨.S, [.terminal .U, .nonterminal .S, .terminal .D]⟩,
            ⟨.S, [.terminal .U, .terminal .U, .terminal .D, .terminal .D]⟩ } } := by rfl

private lemma stdMinNatCFG_rule_derives (nt : StdMinNatNT)
    (out : List (Symbol DyckStep StdMinNatNT)) (hmem : ⟨nt, out⟩ ∈ stdMinNatCFGImpl.rules) :
    stdMinNatCFGImpl.Derives [.nonterminal nt] out :=
  Relation.ReflTransGen.single ⟨⟨nt, out⟩, hmem, ContextFreeRule.Rewrites.input_output⟩

private lemma stdMinNatCFG_derives_S_of_two_le :
    ∀ k : ℕ, ∀ d : DyckWord, d.semilength = k → 2 ≤ d.semilength →
      d.toList ∈ stdMinNatRPFLang →
      stdMinNatCFGImpl.Derives [.nonterminal .S] (d.toList.map Symbol.terminal) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro d hk hd2 hd_mem; subst hk
    have hd0 : d ≠ 0 := fun h ↦ by simp [h] at hd2
    obtain ⟨hin_mem, hout_cases⟩ :=
      (toList_mem_stdMinNatRPFLang_iff_of_two_le_semilength hd2).mp hd_mem
    have hd_eq : d.toList = [DyckStep.U] ++ d.insidePart.toList ++ [DyckStep.D] ++
        d.outsidePart.toList := by
      conv_lhs => rw [← DyckWord.nest_insidePart_add_outsidePart hd0]
      simp [toList_add_eq, toList_nest_eq, List.append_assoc]
    rcases hout_cases with hout0 | ⟨hout2, hout_mem⟩
    · have hd_nest : d = d.insidePart.nest := by
        simpa [hout0] using (DyckWord.nest_insidePart_add_outsidePart hd0).symm
      by_cases hin2 : 2 ≤ d.insidePart.semilength
      · have hder_in := ih _ (DyckWord.semilength_insidePart_lt hd0) d.insidePart rfl hin2 hin_mem
        have hr := stdMinNatCFG_rule_derives .S ([.terminal .U] ++ [.nonterminal .S] ++
          [.terminal .D]) (by simp)
        rw [hd_nest, toList_nest_eq]
        simpa [List.map_append, List.append_assoc] using
          hr.trans ((hder_in.append_left [.terminal .U]).append_right [.terminal .D])
      · have hin1 : d.insidePart.semilength = 1 := by
          have : d.semilength = d.insidePart.semilength + 1 := by
            conv_lhs => rw [hd_nest]; rw [DyckWord.semilength_nest]
          omega
        rw [hd_nest, (dyckWord_semilength_eq_one_iff _).mp hin1, toList_nest_eq, toList_nest_eq,
          toList_zero_eq]
        exact stdMinNatCFG_rule_derives .S [.terminal .U, .terminal .U, .terminal .D, .terminal .D]
          (by simp)
    · have hder_out := ih _ (DyckWord.semilength_outsidePart_lt hd0) d.outsidePart rfl
        hout2 hout_mem
      by_cases hin0 : d.insidePart = 0
      · have hr := stdMinNatCFG_rule_derives .S ([.terminal .U, .terminal .D] ++ [.nonterminal .S])
          (by simp)
        rw [hd_eq, hin0, toList_zero_eq]
        simpa [List.map_append, List.append_assoc] using
          hr.trans (hder_out.append_left [.terminal .U, .terminal .D])
      · have hc_lt : d.insidePart.nest.semilength < d.semilength := by
          have := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hd0
          simp only [DyckWord.semilength_nest]; omega
        have hc2 : 2 ≤ d.insidePart.nest.semilength := by
          have : d.insidePart.semilength ≠ 0 := by
            simpa [dyckWord_semilength_eq_zero_iff] using hin0
          simp only [DyckWord.semilength_nest]; omega
        have hc_mem : d.insidePart.nest.toList ∈ stdMinNatRPFLang := by
          rw [toList_mem_stdMinNatRPFLang_iff_of_two_le_semilength hc2]; simp [hin_mem]
        have hder_c := ih _ hc_lt d.insidePart.nest rfl hc2 hc_mem
        have hr := stdMinNatCFG_rule_derives .S ([.nonterminal .S] ++ [.nonterminal .S]) (by simp)
        rw [hd_eq, ← toList_nest_eq]
        simpa [List.map_append, List.append_assoc] using hr.trans
          ((hder_c.append_right [.nonterminal .S]).trans
            (hder_out.append_left (d.insidePart.nest.toList.map Symbol.terminal)))

private def cfgSymLang : Symbol DyckStep StdMinNatNT → Language DyckStep
  | .terminal a => {[a]}
  | .nonterminal .S => { w | ∃ d : DyckWord, d.toList = w ∧ 2 ≤ d.semilength ∧
      AvoidsMinNatPatterns d.toList }
  | .nonterminal .N => stdMinNatRPFLang

private def cfgSentLang : List (Symbol DyckStep StdMinNatNT) → Language DyckStep
  | [] => 1 | s :: u => cfgSymLang s * cfgSentLang u

private lemma cfgSentLang_append (u v : List (Symbol DyckStep StdMinNatNT)) :
    cfgSentLang (u ++ v) = cfgSentLang u * cfgSentLang v := by
  induction u with | nil => simp [cfgSentLang] | cons s u ih => simp [cfgSentLang, ih, mul_assoc]

private lemma mem_cfgSentLang_map_terminal (w : List DyckStep) :
    w ∈ cfgSentLang (w.map Symbol.terminal) := by
  induction w with
  | nil => exact Language.nil_mem_one
  | cons a w ih => exact Language.mem_mul.mpr ⟨[a], rfl, w, ih, rfl⟩

private lemma singleton_mul_singleton {α : Type*} (u v : List α) :
    ({u} : Language α) * {v} = {u ++ v} :=
  Language.ext fun w ↦ by
    rw [Language.mem_mul]
    exact ⟨fun ⟨_, rfl, _, rfl, h⟩ ↦ h.symm, fun hw ↦ ⟨u, rfl, v, rfl, hw.symm⟩⟩

private lemma cfgSentLang_rule_le {r : ContextFreeRule DyckStep StdMinNatNT}
    (hr : r ∈ stdMinNatCFGImpl.rules) :
    cfgSentLang r.output ≤ cfgSymLang (.nonterminal r.input) := by
  simp only [stdMinNatCFGImpl, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro w hw
    rw [(Language.mem_one w).mp hw, ← toList_zero_eq, ← rpfNatSpellWord_zero]
    exact rpfNatSpellWord_mem_stdMinNatRPFLang 0
  · intro w hw
    simp only [cfgSentLang, cfgSymLang, mul_one, singleton_mul_singleton, List.cons_append,
      List.nil_append] at hw
    have h1 : (rpfNatSpellWord 1).toList = [DyckStep.U, DyckStep.D] := by
      simp [toList_nest_eq, toList_zero_eq]
    change w ∈ stdMinNatRPFLang; rw [hw, ← h1]; exact rpfNatSpellWord_mem_stdMinNatRPFLang 1
  · intro w hw
    simp only [cfgSentLang, mul_one] at hw
    rcases hw with ⟨d, rfl, _, hav⟩
    exact (toList_mem_stdMinNatRPFLang_iff_avoids d).mpr hav
  · intro w hw
    simp only [cfgSentLang, mul_one] at hw
    rcases Language.mem_mul.mp hw with ⟨_, ⟨d₁, rfl, hd₁2, hav₁⟩, _, ⟨d₂, rfl, hd₂2, hav₂⟩, rfl⟩
    have hd₁0 : d₁ ≠ 0 := fun h ↦ by simp [h] at hd₁2
    exact ⟨d₁ + d₂, rfl, by simp; omega, avoids_add_of_two_le hd₁0 hd₂2 hav₁.1 hav₂⟩
  · intro w hw
    simp only [cfgSentLang, mul_one] at hw
    rcases Language.mem_mul.mp hw with ⟨u₁, hu₁, rest, hrest, rfl⟩
    rcases Language.mem_mul.mp hrest with ⟨u₂, hu₂, _, ⟨d, rfl, hd2, hav⟩, rfl⟩
    obtain rfl : u₁ = [DyckStep.U] := hu₁; obtain rfl : u₂ = [DyckStep.D] := hu₂
    exact ⟨(0 : DyckWord).nest + d, by simp [toList_add_eq, toList_nest_eq, toList_zero_eq],
      by simp; omega, avoids_add_of_two_le DyckWord.nest_ne_zero hd2 (by decide) hav⟩
  · intro w hw
    simp only [cfgSentLang, cfgSymLang, mul_one] at hw
    rcases Language.mem_mul.mp hw with ⟨_, rfl, rest, hrest, rfl⟩
    rcases Language.mem_mul.mp hrest with ⟨_, ⟨d, rfl, hd2, hav⟩, _, rfl, rfl⟩
    exact ⟨d.nest, by simp [toList_nest_eq], by simp; omega,
      (avoidsMinNatPatterns_nest_iff d).mpr hav⟩
  · intro w hw
    simp only [cfgSentLang, cfgSymLang, mul_one, singleton_mul_singleton, List.cons_append,
      List.nil_append] at hw
    rw [hw]
    exact ⟨(0 : DyckWord).nest.nest, rfl, by simp, by rw [avoidsMinNatPatterns_iff]; decide⟩

private lemma cfgSentLang_derives_le {u v : List (Symbol DyckStep StdMinNatNT)}
    (h : stdMinNatCFGImpl.Derives u v) : cfgSentLang v ≤ cfgSentLang u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | head hp _ ih =>
    rcases hp with ⟨r, hr, hrew⟩
    obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.rewrites_iff.mp hrew
    refine ih.trans fun w hw ↦ ?_
    simp only [cfgSentLang_append, cfgSentLang, mul_one] at hw ⊢
    rcases Language.mem_mul.mp hw with ⟨w₁₂, hw₁₂, w₃, hw₃, rfl⟩
    rcases Language.mem_mul.mp hw₁₂ with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    exact Language.mem_mul.mpr ⟨w₁ ++ w₂,
      Language.mem_mul.mpr ⟨w₁, hw₁, w₂, cfgSentLang_rule_le hr hw₂, rfl⟩, w₃, hw₃, rfl⟩

/-- The seven-production context-free grammar `stdMinNatCFG` generates `stdMinNatRPFLang`
exactly. -/
theorem stdMinNatCFG_language_eq : stdMinNatCFG.language = stdMinNatRPFLang := by
  change stdMinNatCFGImpl.language = stdMinNatRPFLang
  refine Language.ext fun w ↦ ?_
  rw [ContextFreeGrammar.mem_language_iff]
  refine ⟨fun hder ↦ ?_, fun hw ↦ ?_⟩
  · have hle := cfgSentLang_derives_le hder (mem_cfgSentLang_map_terminal w)
    simp only [cfgSentLang, cfgSymLang, mul_one] at hle; exact hle
  · have hdyck : w ∈ dyckLanguage := stdMinNatRPFLang_le_dyckLanguage hw
    rw [dyckLanguage_def] at hdyck; obtain ⟨d, rfl⟩ := hdyck
    by_cases hd2 : 2 ≤ d.semilength
    · exact (stdMinNatCFG_rule_derives .N [.nonterminal .S] (by simp)).trans
        (stdMinNatCFG_derives_S_of_two_le d.semilength d rfl hd2 hw)
    · rcases (by omega : d.semilength = 0 ∨ d.semilength = 1) with h0 | h1
      · rw [(dyckWord_semilength_eq_zero_iff _).mp h0, toList_zero_eq, List.map_nil]
        exact stdMinNatCFG_rule_derives .N [] (by simp)
      · rw [(dyckWord_semilength_eq_one_iff _).mp h1, toList_nest_eq, toList_zero_eq]
        exact stdMinNatCFG_rule_derives .N [.terminal .U, .terminal .D] (by simp)

/-! ### Non-regularity of `𝒟_{r_min}` -/

/-- Every balanced power `U^k D^k` belongs to `stdMinNatRPFLang`. -/
theorem replicate_U_append_replicate_D_mem_stdMinNatRPFLang (k : ℕ) :
    List.replicate k DyckStep.U ++ List.replicate k DyckStep.D ∈ stdMinNatRPFLang := by
  induction k with
  | zero => simpa [toList_zero_eq] using rpfNatSpellWord_mem_stdMinNatRPFLang 0
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simpa [toList_nest_eq, toList_zero_eq] using rpfNatSpellWord_mem_stdMinNatRPFLang 1
    · obtain ⟨n, hn⟩ := (mem_stdMinNatRPFLang_iff _).mp ih
      have hn0 : n ≠ 0 := fun h0 ↦ by simp [h0, toList_zero_eq, hk0] at hn
      have hspell := rpfNatSpellWord_prod_nthPrime (exps := [n]) (by simp) (by simp [hn0])
      have hmem := rpfNatSpellWord_mem_stdMinNatRPFLang
        (∏ i : Fin ([n] : List ℕ).length, (Nat.nth Nat.Prime i.1) ^ ([n] : List ℕ)[i])
      rw [hspell] at hmem
      have hlist : ((([n] : List ℕ).map fun e ↦ (rpfNatSpellWord e).nest).sum).toList =
          List.replicate (k + 1) DyckStep.U ++ List.replicate (k + 1) DyckStep.D := by
        rw [List.replicate_succ, List.replicate_succ']; simp [toList_nest_eq, hn, List.append_assoc]
      rwa [← hlist]

/-- The standard minimal natural RPF language `stdMinNatRPFLang` is not regular. -/
theorem stdMinNatRPFLang_not_isRegular : ¬ stdMinNatRPFLang.IsRegular := by
  intro hreg
  obtain ⟨σ, _, M, hM⟩ := Language.isRegular_iff.{0, 0}.mp hreg
  let k := Fintype.card σ + 1
  let x := List.replicate k DyckStep.U ++ List.replicate k DyckStep.D
  have hx : x ∈ M.accepts := hM.symm ▸ replicate_U_append_replicate_D_mem_stdMinNatRPFLang k
  obtain ⟨a, b, c, hx_eq, hab_len, hb_ne, hpump⟩ := M.pumping_lemma hx (by simp [x, k]; omega)
  have hab_le_k : (a ++ b).length ≤ k := by simp; omega
  have hab_rep : a ++ b = List.replicate (a ++ b).length DyckStep.U := by
    have ht := congrArg (List.take (a ++ b).length) hx_eq
    rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
      min_eq_left hab_le_k, List.take_left] at ht
    exact ht.symm
  have hb_D : b.count DyckStep.D = 0 := by
    have h0 := congrArg (List.count DyckStep.D) hab_rep
    simp only [List.count_append, List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte] at h0
    omega
  have hb_U_pos : 0 < b.count DyckStep.U := by
    cases b with
    | nil => exact absurd rfl hb_ne
    | cons d bs => cases d with | U => simp | D => simp at hb_D
  have hac_mem : a ++ c ∈ M.accepts := hpump <| Language.mem_mul.mpr
    ⟨a, Language.mem_mul.mpr ⟨a, rfl, [], Language.nil_mem_kstar _, List.append_nil a⟩, c, rfl, rfl⟩
  have hac_cnt := ((mem_dyckLanguage_iff (a ++ c)).mp
    (stdMinNatRPFLang_le_dyckLanguage (hM ▸ hac_mem))).2
  have hx_U : x.count DyckStep.U = k := by
    simp only [x, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte]
    have : (DyckStep.D == DyckStep.U) = false := rfl; simp [this]
  have hx_D : x.count DyckStep.D = k := by
    simp only [x, List.count_append, List.count_replicate, beq_self_eq_true, ↓reduceIte]
    have : (DyckStep.U == DyckStep.D) = false := rfl; simp [this]
  rw [hx_eq, List.count_append, List.count_append] at hx_U hx_D
  rw [List.count_append, List.count_append] at hac_cnt
  omega

/-! ### Six-state DFA and regular expressions for prime and semiprime Dyck naturals -/

private abbrev primeDyckStepImpl : Fin 6 → DyckStep → Fin 6
  | 0, .U => 1 | 0, .D => 5 | 1, .D => 0 | 1, .U => 2 | 2, .U => 5 | 2, .D => 3
  | 3, .U => 5 | 3, .D => 4 | 4, _ => 5 | 5, _ => 5

/-- Transition function for the six-state DFA recognizing prime Dyck naturals. -/
def primeDyckStep : Fin 6 → DyckStep → Fin 6 := primeDyckStepImpl

theorem primeDyckStep_def (q : Fin 6) (a : DyckStep) :
    primeDyckStep q a = match q, a with
      | 0, .U => 1 | 0, .D => 5 | 1, .D => 0 | 1, .U => 2 | 2, .U => 5 | 2, .D => 3
      | 3, .U => 5 | 3, .D => 4 | 4, _ => 5 | 5, _ => 5 := by rfl

private abbrev primeDyckDFAImpl : DFA DyckStep (Fin 6) where
  step := primeDyckStepImpl
  start := 0
  accept := {4}

/-- Six-state deterministic finite automaton recognizing prime Dyck natural numbers. -/
def primeDyckDFA : DFA DyckStep (Fin 6) := primeDyckDFAImpl

theorem primeDyckDFA_def :
    primeDyckDFA = { step := primeDyckStep, start := 0, accept := {4} } := by rfl

private lemma primeDyckDFA_evalFrom_five (w : List DyckStep) :
    primeDyckDFAImpl.evalFrom 5 w = 5 := by
  induction w with | nil => rfl | cons a _ ih => cases a <;> exact ih

private lemma primeDyckDFA_evalFrom_zero_nsmul (k : ℕ) :
    primeDyckDFAImpl.evalFrom 0 (k • (0 : DyckWord).nest).toList = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [succ_nsmul', toList_add_eq, DFA.evalFrom_of_append]; exact ih

private lemma mem_primeDyckDFA_iff_nsmul (w : List DyckStep) :
    w ∈ primeDyckDFA.accepts ↔
      ∃ k : ℕ, w = (k • (0 : DyckWord).nest + (0 : DyckWord).nest.nest).toList := by
  change primeDyckDFAImpl.evalFrom 0 w ∈ ({4} : Set (Fin 6)) ↔ _
  rw [Set.mem_singleton_iff]
  refine ⟨?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have main : ∀ m : ℕ, ∀ w : List DyckStep, w.length = m → primeDyckDFAImpl.evalFrom 0 w = 4 →
        ∃ k : ℕ, w = (k • (0 : DyckWord).nest + (0 : DyckWord).nest.nest).toList := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro w hm heval; subst hm
        match w with
        | [] | [.U] | [.U, .U] | [.U, .U, .D] => exact absurd heval (by decide)
        | .D :: tail =>
          rw [DFA.evalFrom_cons, primeDyckDFA_evalFrom_five] at heval
          exact absurd heval (by decide)
        | .U :: .D :: w2 =>
          obtain ⟨k, rfl⟩ := ih w2.length (by simp) w2 rfl heval
          exact ⟨k + 1, by rw [succ_nsmul', add_assoc, toList_add_eq]; rfl⟩
        | .U :: .U :: .U :: tail =>
          rw [DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons,
            primeDyckDFA_evalFrom_five] at heval; exact absurd heval (by decide)
        | .U :: .U :: .D :: .U :: tail =>
          rw [DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons,
            primeDyckDFA_evalFrom_five] at heval; exact absurd heval (by decide)
        | [.U, .U, .D, .D] => exact ⟨0, rfl⟩
        | .U :: .U :: .D :: .D :: _ :: tail =>
          rw [DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons,
            DFA.evalFrom_cons, primeDyckDFA_evalFrom_five] at heval
          exact absurd heval (by decide)
    exact main w.length w rfl
  · rw [hk, toList_add_eq, DFA.evalFrom_of_append, primeDyckDFA_evalFrom_zero_nsmul]; rfl

private abbrev primeExps (k : ℕ) : List ℕ := List.replicate k 0 ++ [1]

private lemma getElem_primeExps {k i : ℕ} (hi : i < (primeExps k).length) :
    (primeExps k)[i] = if i = k then 1 else 0 := by
  by_cases hik : i = k
  · subst hik; simp [primeExps]
  · have hlt : i < (List.replicate k 0).length := by simp at hi ⊢; omega
    simp only [hik, ↓reduceIte, primeExps, List.getElem_append_left hlt, List.getElem_replicate]

private lemma sum_nest_primeExps (k : ℕ) :
    ((primeExps k).map fun e ↦ (rpfNatSpellWord e).nest).sum =
      k • (0 : DyckWord).nest + (0 : DyckWord).nest.nest := by
  simp [primeExps, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate]

private lemma rpfNatSpellWord_nthPrime_eq (k : ℕ) :
    rpfNatSpellWord (Nat.nth Nat.Prime k) = k • (0 : DyckWord).nest + (0 : DyckWord).nest.nest := by
  have hk_lt : k < (primeExps k).length := by simp
  have hprod : (∏ i : Fin (primeExps k).length, (Nat.nth Nat.Prime i.1) ^ (primeExps k)[i]) =
      Nat.nth Nat.Prime k := by
    rw [Finset.prod_eq_single ⟨k, hk_lt⟩]
    · simp [getElem_primeExps hk_lt]
    · intro i _ hi; simp [getElem_primeExps i.2, show i.1 ≠ k from fun h ↦ hi (Fin.ext h)]
    · simp
  have hspell := rpfNatSpellWord_prod_nthPrime (exps := primeExps k) (by simp) (by simp)
  rwa [hprod, sum_nest_primeExps] at hspell

/-- `primeDyckDFA` accepts precisely those minimal natural RPF words whose evaluation is prime. -/
theorem primeDyckDFA_accepts_eq :
    primeDyckDFA.accepts =
      { w : List DyckStep | ∃ hw : w ∈ stdMinNatRPFLang, (rpfNatEvalMin ⟨w, hw⟩).Prime } := by
  refine Language.ext fun w ↦ ?_
  rw [mem_primeDyckDFA_iff_nsmul]
  refine ⟨fun ⟨k, h⟩ ↦ ?_, fun ⟨hw, hp⟩ ↦ ?_⟩
  · rw [h, ← rpfNatSpellWord_nthPrime_eq k]
    exact ⟨rpfNatSpellWord_mem_stdMinNatRPFLang _, by
      rw [rpfNatEvalMin_apply, rpfNatEval_rpfNatSpellWord]; exact Nat.prime_nth_prime k⟩
  · set n := rpfNatEvalMin ⟨w, hw⟩
    have hsp : rpfNatSpell n = ⟨w, hw⟩ := rpfNatSpell_rpfNatEvalMin ⟨w, hw⟩
    have hw_eq : w = (rpfNatSpellWord n).toList := by
      simpa [rpfNatSpell_coe] using (congrArg Subtype.val hsp).symm
    exact ⟨Nat.count Nat.Prime n, by rw [← rpfNatSpellWord_nthPrime_eq, Nat.nth_count hp, hw_eq]⟩

/-- The language of prime Dyck natural numbers accepted by `primeDyckDFA` is regular. -/
theorem primeDyckDFA_accepts_isRegular : primeDyckDFA.accepts.IsRegular :=
  Language.isRegular_iff.{0, 0}.mpr ⟨Fin 6, inferInstance, primeDyckDFA, rfl⟩

/-- Binary-to-Dyck alphabet bijection (`true ↦ U`, `false ↦ D`). -/
def boolToDyckStep : Bool → DyckStep | true => .U | false => .D

theorem boolToDyckStep_def (b : Bool) :
    boolToDyckStep b = match b with | true => .U | false => .D := by rfl

@[simp] theorem boolToDyckStep_true : boolToDyckStep true = .U := by rfl
@[simp] theorem boolToDyckStep_false : boolToDyckStep false = .D := by rfl

/-- Binary regular expression `(10)*1100` for prime Dyck natural numbers. -/
def primeDyckRegex : RegularExpression Bool :=
  (RegularExpression.char true * RegularExpression.char false).star *
    (RegularExpression.char true * RegularExpression.char true *
      RegularExpression.char false * RegularExpression.char false)

theorem primeDyckRegex_def :
    primeDyckRegex = (RegularExpression.char true * RegularExpression.char false).star *
      (RegularExpression.char true * RegularExpression.char true *
        RegularExpression.char false * RegularExpression.char false) := by rfl

/-- Binary regular expression `(10)*1100(10)*1100` for squarefree semiprime Dyck natural numbers. -/
def semiprimeDyckRegex : RegularExpression Bool := primeDyckRegex * primeDyckRegex

theorem semiprimeDyckRegex_def : semiprimeDyckRegex = primeDyckRegex * primeDyckRegex := by rfl

private lemma mem_ud_kstar_iff (u : List DyckStep) :
    u ∈ ({[DyckStep.U, DyckStep.D]} : Language DyckStep)∗ ↔
      ∃ k : ℕ, u = (k • (0 : DyckWord).nest).toList := by
  rw [Language.mem_kstar]; refine ⟨?_, ?_⟩
  · rintro ⟨L, rfl, hL⟩; refine ⟨L.length, ?_⟩
    induction L with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatten_cons, show y = [.U, .D] from hL y List.mem_cons_self,
        ih fun z hz ↦ hL z (List.mem_cons_of_mem y hz), List.length_cons, succ_nsmul']; rfl
  · rintro ⟨k, rfl⟩
    refine ⟨List.replicate k [.U, .D], ?_, fun y hy ↦ (List.mem_replicate.mp hy).2⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ← ih, succ_nsmul', toList_add_eq]; rfl

/-- Mapping `primeDyckRegex` (`(10)*1100`) under `boolToDyckStep` matches `primeDyckDFA.accepts`. -/
theorem primeDyckRegex_map_matches_eq :
    (primeDyckRegex.map boolToDyckStep).matches' = primeDyckDFA.accepts := by
  refine Language.ext fun w ↦ ?_
  have hmap : primeDyckRegex.map boolToDyckStep =
      (RegularExpression.char DyckStep.U * RegularExpression.char DyckStep.D).star *
        (RegularExpression.char DyckStep.U * RegularExpression.char DyckStep.U *
          RegularExpression.char DyckStep.D * RegularExpression.char DyckStep.D) := by
    simp [primeDyckRegex_def, RegularExpression.map]
  rw [hmap, RegularExpression.matches'_mul, RegularExpression.matches'_star]
  simp only [RegularExpression.matches'_mul, RegularExpression.matches'_char,
    singleton_mul_singleton, List.cons_append, List.nil_append]
  rw [mem_primeDyckDFA_iff_nsmul, Language.mem_mul]
  refine ⟨fun ⟨u, hu, _, hv, hw⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨(k • (0 : DyckWord).nest).toList,
      (mem_ud_kstar_iff _).mpr ⟨k, rfl⟩, [.U, .U, .D, .D], rfl, hk.symm⟩⟩
  obtain ⟨k, rfl⟩ := (mem_ud_kstar_iff u).mp hu
  exact ⟨k, hw.symm.trans (by rw [hv]; rfl)⟩

private lemma rpfNatSpellWord_mul_nthPrime (a b : ℕ) :
    rpfNatSpellWord (Nat.nth Nat.Prime a * Nat.nth Nat.Prime (a + 1 + b)) =
      (a • (0 : DyckWord).nest + (0 : DyckWord).nest.nest) +
        (b • (0 : DyckWord).nest + (0 : DyckWord).nest.nest) := by
  let exps : List ℕ := primeExps a ++ primeExps b
  have hlen : exps.length = a + 1 + b + 1 := by simp [exps]; omega
  let i₁ : Fin exps.length := ⟨a, by omega⟩
  let i₂ : Fin exps.length := ⟨a + 1 + b, by omega⟩
  have hi_ne : i₁ ≠ i₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
  have hget : ∀ i : Fin exps.length, exps[i] = if i.1 = a ∨ i.1 = a + 1 + b then 1 else 0 := by
    intro i; change (primeExps a ++ primeExps b)[i.1] = _
    by_cases hlt : i.1 < (primeExps a).length
    · rw [List.getElem_append_left hlt, getElem_primeExps hlt]
      have hne2 : i.1 ≠ a + 1 + b := by simp [primeExps] at hlt; omega
      simp [hne2]
    · have hge : (primeExps a).length ≤ i.1 := Nat.le_of_not_lt hlt
      have hlt2 : i.1 - (primeExps a).length < (primeExps b).length := by
        have := i.2; simp [exps] at this ⊢; omega
      rw [List.getElem_append_right hge, getElem_primeExps hlt2]
      have hlen_a : (primeExps a).length = a + 1 := by simp [primeExps]
      rw [hlen_a] at hge ⊢
      have hne1 : i.1 ≠ a := by omega
      have hiff : (i.1 - (a + 1) = b) ↔ i.1 = a + 1 + b := by omega
      simp [hne1, hiff]
  have hprod : (∏ i : Fin exps.length, (Nat.nth Nat.Prime i.1) ^ exps[i]) =
      Nat.nth Nat.Prime a * Nat.nth Nat.Prime (a + 1 + b) := by
    rw [← Finset.prod_subset (Finset.subset_univ ({i₁, i₂} : Finset (Fin exps.length)))]
    · rw [Finset.prod_pair hi_ne, hget i₁, hget i₂]; simp [i₁, i₂]
    · intro i _ hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [hget i, show i.1 ≠ a from fun h ↦ hnot.1 (Fin.ext h),
        show i.1 ≠ a + 1 + b from fun h ↦ hnot.2 (Fin.ext h)]
  have hspell := rpfNatSpellWord_prod_nthPrime (exps := exps) (by simp [exps]) (by simp [exps])
  rw [hprod] at hspell; dsimp only [exps] at hspell
  rwa [List.map_append, List.sum_append, sum_nest_primeExps, sum_nest_primeExps] at hspell

private lemma squarefree_semiprime_iff (n : ℕ) :
    (Squarefree n ∧ n.primeFactors.card = 2) ↔
      ∃ a b : ℕ, n = Nat.nth Nat.Prime a * Nat.nth Nat.Prime (a + 1 + b) := by
  refine ⟨fun ⟨hsf, hcard⟩ ↦ ?_, fun ⟨a, b, hn⟩ ↦ ?_⟩
  · have hn0 : n ≠ 0 := fun h0 ↦ by simp [h0] at hcard
    have hpair : ∃ p q : ℕ, p < q ∧ n.primeFactors = {p, q} := by
      obtain ⟨u, v, huv, hpf⟩ := Finset.card_eq_two.mp hcard
      rcases lt_or_gt_of_ne huv with h | h
      · exact ⟨u, v, h, hpf⟩
      · exact ⟨v, u, h, by simpa [Finset.pair_comm] using hpf⟩
    obtain ⟨p, q, hpq_lt, hpf⟩ := hpair
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (hpf ▸ Finset.mem_insert_self p {q})
    have hq : q.Prime := Nat.prime_of_mem_primeFactors
      (hpf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
    have hfz_one : ∀ r ∈ n.primeFactors, n.factorization r = 1 := fun r hr ↦ by
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
      by_contra hne1
      exact hrp.not_isUnit <| hsf r <| by
        simpa [sq] using dvd_trans (Nat.pow_dvd_pow r (by omega : 2 ≤ _)) (Nat.ordProj_dvd n r)
    have hn_eq : n = p * q := by
      calc n = ∏ r ∈ n.primeFactors, r ^ n.factorization r :=
            Nat.prod_primeFactors_pow_factorization hn0
        _ = ∏ r ∈ n.primeFactors, r :=
            Finset.prod_congr rfl fun r hr ↦ by rw [hfz_one r hr, pow_one]
        _ = p * q := by rw [hpf, Finset.prod_pair hpq_lt.ne]
    have ha : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
    have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
    have hac : Nat.count Nat.Prime p < Nat.count Nat.Prime q := by
      rwa [← (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt, ha, hc]
    refine ⟨Nat.count Nat.Prime p, Nat.count Nat.Prime q - (Nat.count Nat.Prime p + 1), ?_⟩
    rw [show Nat.count Nat.Prime p + 1 + (Nat.count Nat.Prime q - (Nat.count Nat.Prime p + 1)) =
      Nat.count Nat.Prime q by omega, ha, hc, hn_eq]
  · subst hn
    have hp := Nat.prime_nth_prime a
    have hq := Nat.prime_nth_prime (a + 1 + b)
    have hpq_lt := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (by omega : a < a + 1 + b)
    refine ⟨Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr hpq_lt.ne,
      hp.squarefree, hq.squarefree⟩, ?_⟩
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    exact Finset.card_pair hpq_lt.ne

/-- Mapping `semiprimeDyckRegex` (`(10)*1100(10)*1100`) under `boolToDyckStep` matches the
language of minimal natural RPF words whose evaluation is a squarefree semiprime. -/
theorem semiprimeDyckRegex_map_matches_eq :
    (semiprimeDyckRegex.map boolToDyckStep).matches' =
      { w : List DyckStep | ∃ hw : w ∈ stdMinNatRPFLang,
        Squarefree (rpfNatEvalMin ⟨w, hw⟩) ∧ (rpfNatEvalMin ⟨w, hw⟩).primeFactors.card = 2 } := by
  refine Language.ext fun w ↦ ?_
  have hmap : semiprimeDyckRegex.map boolToDyckStep =
      primeDyckRegex.map boolToDyckStep * primeDyckRegex.map boolToDyckStep := by
    rw [semiprimeDyckRegex_def]; rfl
  rw [hmap, RegularExpression.matches'_mul, primeDyckRegex_map_matches_eq, Language.mem_mul]
  change (∃ a ∈ primeDyckDFA.accepts, ∃ b ∈ primeDyckDFA.accepts, a ++ b = w) ↔
    ∃ hw : w ∈ stdMinNatRPFLang,
      Squarefree (rpfNatEvalMin ⟨w, hw⟩) ∧ (rpfNatEvalMin ⟨w, hw⟩).primeFactors.card = 2
  refine ⟨fun ⟨u, hu, v, hv, hw⟩ ↦ ?_, fun ⟨hw, hsf, hcard⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := (mem_primeDyckDFA_iff_nsmul u).mp hu
    obtain ⟨b, rfl⟩ := (mem_primeDyckDFA_iff_nsmul v).mp hv
    rw [← hw, ← toList_add_eq, ← rpfNatSpellWord_mul_nthPrime a b]
    exact ⟨rpfNatSpellWord_mem_stdMinNatRPFLang _, by
      rw [rpfNatEvalMin_apply, rpfNatEval_rpfNatSpellWord]
      exact (squarefree_semiprime_iff _).mpr ⟨a, b, rfl⟩⟩
  · set n := rpfNatEvalMin ⟨w, hw⟩
    obtain ⟨a, b, hn⟩ := (squarefree_semiprime_iff n).mp ⟨hsf, hcard⟩
    have hsp : rpfNatSpell n = ⟨w, hw⟩ := rpfNatSpell_rpfNatEvalMin ⟨w, hw⟩
    have hw_eq : w = (rpfNatSpellWord n).toList := by
      simpa [rpfNatSpell_coe] using (congrArg Subtype.val hsp).symm
    rw [hw_eq, hn, rpfNatSpellWord_mul_nthPrime, toList_add_eq]
    exact ⟨_, (mem_primeDyckDFA_iff_nsmul _).mpr ⟨a, rfl⟩,
      _, (mem_primeDyckDFA_iff_nsmul _).mpr ⟨b, rfl⟩, rfl⟩

end Papers.arxiv_2102_02777

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Bulteau, Michael R. Fellows,
   Christian Komusiewicz, Frances Rosamond, "Parameterized String Equations", arXiv:2104.14171,
   https://arxiv.org/abs/2104.14171. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14171.ConstantBlocks

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.Sublists

/-!
# Section 3 (Part II): Hardness of `StringEquationsWithDeletions` for `k = 1` (`arXiv:2104.14171`)

Formalization of **Theorem 3 (`prop:del-hard-k=1`)** of *Parameterized String Equations*
(`arXiv:2104.14171`):

* `thm_3a_StringEquationsWithDeletions_k1_npHard`: `NP`-hardness for `k = 1`.
* `thm_3b_StringEquationsWithDeletions_kc1_wTwoHard`: `W[2]`-hardness for parameter `r` at
  `k = c = 1`.
* `thm_3c_StringEquationsWithDeletions_kr1_wTwoHard`: `W[2]`-hardness for parameter `c` at
  `k = r = 1`.
-/

public section

namespace Papers.arxiv_2104_14171

open PaperLib PaperLib.Complexity
open Cslib Cslib.Complexity Turing.MultiTapeTM
open scoped List

/-! ### Theorem 3 (`prop:del-hard-k=1`): `NP`-hardness for `k = 1` and `W[2]`-hardness -/

private def yesDelKC1 : StringEquationsWithDeletionsInstance :=
  ⟨⟨[⟨[0], [0]⟩]⟩, 0⟩

private def noDelKC1 : StringEquationsWithDeletionsInstance :=
  ⟨⟨[⟨[0], [0]⟩, ⟨[1], [0]⟩]⟩, 0⟩

private def noDelKR1 : StringEquationsWithDeletionsInstance :=
  ⟨⟨[⟨[0], [0, 0]⟩]⟩, 0⟩

private def lcsIsTrivialYes (x : LCSInstance) : Bool :=
  decide (x.targetLen = 0) || decide (x.strings.length = 0)

private def lcsHasShortString (x : LCSInstance) : Bool :=
  x.strings.any fun T ↦ decide (T.length < x.targetLen)

private def lcsToDelKC1 (x : LCSInstance) : StringEquationsWithDeletionsInstance :=
  if lcsIsTrivialYes x then yesDelKC1
  else if lcsHasShortString x then noDelKC1
  else
    let r := x.strings.length
    let d := (x.strings.map List.length).sum - r * x.targetLen
    ⟨⟨x.strings.map fun T ↦ ⟨T, [0]⟩⟩, d⟩

private def lcsToDelKR1 (x : LCSInstance) : StringEquationsWithDeletionsInstance :=
  if lcsIsTrivialYes x then yesDelKC1
  else if lcsHasShortString x then noDelKR1
  else
    let r := x.strings.length
    let d := (x.strings.map List.length).sum - r * x.targetLen
    let P := List.replicate (d + 1) 0
    let target := x.strings.flatMap fun T ↦ P ++ T.map (· + 1)
    ⟨⟨[⟨target, List.replicate r 0⟩]⟩, d⟩

private theorem yesDelKC1_mem : yesDelKC1 ∈ StringEquationsWithDeletions := by
  refine ⟨by simp [yesDelKC1, StringEquationsSystem.wellFormed_iff, StringEquation.wellFormed_iff],
    fun _ ↦ [0], ?_, ?_, ?_⟩
  · intro b hb; simp [yesDelKC1] at hb ⊢
  · intro eq heq
    simp only [yesDelKC1, List.mem_cons, List.not_mem_nil, or_false] at heq
    subst heq; exact List.Sublist.refl [0]
  · decide

private theorem noDelKC1_not_mem : noDelKC1 ∉ StringEquationsWithDeletions := by
  rintro ⟨_, σ, hne, hsub, hdel⟩
  have h0 : σ 0 ≠ [] := hne 0 (by simp [noDelKC1])
  have hs0 : σ 0 <+ [0] := by
    simpa [evalBlocks_eq_flatMap] using hsub ⟨[0], [0]⟩ (by simp [noDelKC1])
  have hs1 : σ 0 <+ [1] := by
    simpa [evalBlocks_eq_flatMap] using hsub ⟨[1], [0]⟩ (by simp [noDelKC1])
  have hlen0 : (σ 0).length = 1 := le_antisymm hs0.length_le (List.length_pos_iff_ne_nil.2 h0)
  have heq0 : σ 0 = [0] := hs0.eq_of_length hlen0
  have heq1 : σ 0 = [1] := hs1.eq_of_length hlen0
  have : ([0] : List ℕ) = [1] := heq0.symm.trans heq1
  simp at this

private theorem noDelKR1_not_mem : noDelKR1 ∉ StringEquationsWithDeletions := by
  rintro ⟨_, σ, hne, hsub, _⟩
  have h0 : σ 0 ≠ [] := hne 0 (by simp [noDelKR1])
  have hs : σ 0 ++ σ 0 <+ [0] := by
    simpa [evalBlocks_eq_flatMap] using hsub ⟨[0], [0, 0]⟩ (by simp [noDelKR1])
  have hpos : 1 ≤ (σ 0).length := List.length_pos_iff_ne_nil.2 h0
  have hlen := hs.length_le
  simp only [List.length_append, List.length_singleton] at hlen
  omega

private theorem distinctBlocks_replicate_zero {n : ℕ} (hn : 0 < n) :
    distinctBlocks (List.replicate n 0) = [0] := by
  have hnd := nodup_distinctBlocks (List.replicate n 0)
  have h0 : 0 ∈ distinctBlocks (List.replicate n 0) :=
    mem_distinctBlocks.2 (List.mem_replicate.2 ⟨by omega, rfl⟩)
  rcases hdb : distinctBlocks (List.replicate n 0) with _ | ⟨a, rest⟩
  · rw [hdb] at h0; simp at h0
  · have ha : a = 0 := by
      have := mem_distinctBlocks.1 (hdb ▸ List.mem_cons_self)
      exact (List.mem_replicate.1 this).2
    subst ha
    have hnil : rest = [] := by
      rcases rest with _ | ⟨b, _⟩
      · rfl
      · exfalso
        have hb : b = 0 := by
          have := mem_distinctBlocks.1 (hdb ▸ List.mem_cons_of_mem 0 List.mem_cons_self)
          exact (List.mem_replicate.1 this).2
        subst hb
        rw [hdb] at hnd
        simp at hnd
    rw [hnil]

private theorem mul_le_sum_lengths {ts : List (List ℕ)} {m : ℕ}
    (hle : ∀ T ∈ ts, m ≤ T.length) :
    ts.length * m ≤ (ts.map List.length).sum := by
  induction ts with
  | nil => simp
  | cons T rest ih =>
    have hT := hle T List.mem_cons_self
    have := ih fun S hS ↦ hle S (List.mem_cons_of_mem T hS)
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem sum_sub_eq_sum_sub_mul {ts : List (List ℕ)} {m : ℕ}
    (hle : ∀ T ∈ ts, m ≤ T.length) :
    (ts.map fun T ↦ T.length - m).sum = (ts.map List.length).sum - ts.length * m := by
  induction ts with
  | nil => simp
  | cons T rest ih =>
    have hT := hle T List.mem_cons_self
    have hrest : ∀ S ∈ rest, m ≤ S.length := fun S hS ↦ hle S (List.mem_cons_of_mem T hS)
    have hsum_ge := mul_le_sum_lengths hrest
    rw [List.map_cons, List.sum_cons, ih hrest, List.map_cons, List.sum_cons, List.length_cons]
    simp only [Nat.add_mul, Nat.one_mul]
    omega

private theorem lcsToDelKC1_props (x : LCSInstance) :
    (lcsToDelKC1 x).system.numBlocks = 1 ∧
      (lcsToDelKC1 x).system.maxEqSize = 1 ∧
      (lcsToDelKC1 x).system.numEquations ≤ x.strings.length + 2 := by
  unfold lcsToDelKC1
  split_ifs with htriv hshort
  · refine ⟨by decide, by decide, ?_⟩
    simp [yesDelKC1, StringEquationsSystem.numEquations_eq]
  · refine ⟨by decide, by decide, ?_⟩
    simp [noDelKC1, StringEquationsSystem.numEquations_eq]
  · simp only [lcsIsTrivialYes, Bool.or_eq_true, decide_eq_true_eq, not_or] at htriv
    have hr_pos : 0 < x.strings.length := Nat.pos_of_ne_zero htriv.2
    have hflat : ((x.strings.map fun T ↦ (⟨T, [0]⟩ : StringEquation)).flatMap
        StringEquation.blocks) = List.replicate x.strings.length 0 := by
      induction x.strings with
      | nil => simp
      | cons _ ts ih => simp [List.replicate_succ, ih]
    refine ⟨?_, ?_, ?_⟩
    · simp only [StringEquationsSystem.numBlocks_eq, StringEquationsSystem.blockVars_eq, hflat,
        distinctBlocks_replicate_zero hr_pos, List.length_singleton]
    · simp only [StringEquationsSystem.maxEqSize_eq]
      have hmap : ((x.strings.map fun T ↦ (⟨T, [0]⟩ : StringEquation)).map
          fun eq ↦ eq.blocks.length) = List.replicate x.strings.length 1 := by
        induction x.strings with
        | nil => simp
        | cons _ ts ih => simp [List.replicate_succ, ih]
      rw [hmap]
      have hfold : ∀ (n : ℕ), 0 < n → (List.replicate n 1).foldl max 0 = 1 := by
        intro n hn
        cases n with
        | zero => omega
        | succ m =>
          rw [List.replicate_succ, List.foldl_cons, Nat.max_eq_right (Nat.zero_le 1)]
          clear hn
          induction m with
          | zero => simp
          | succ m ihm => simpa [List.replicate_succ] using ihm
      exact hfold _ hr_pos
    · simp only [StringEquationsSystem.numEquations_eq, List.length_map]; omega

private theorem lcsToDelKC1_mem_iff (x : LCSInstance) :
    x ∈ LongestCommonSubsequence ↔ lcsToDelKC1 x ∈ StringEquationsWithDeletions := by
  rw [mem_LongestCommonSubsequence_iff]
  unfold lcsToDelKC1
  split_ifs with htriv hshort
  · simp only [yesDelKC1_mem, iff_true]
    simp only [lcsIsTrivialYes, Bool.or_eq_true, decide_eq_true_eq] at htriv
    rcases htriv with h0 | hnil
    · exact ⟨[], by omega, fun T _ ↦ List.nil_sublist T⟩
    · refine ⟨List.replicate x.targetLen 0, by simp, fun T hT ↦ ?_⟩
      have : x.strings = [] := List.eq_nil_of_length_eq_zero hnil
      rw [this] at hT; simp at hT
  · simp only [noDelKC1_not_mem, iff_false]
    simp only [lcsHasShortString, List.any_eq_true, decide_eq_true_eq] at hshort
    obtain ⟨T, hT, hlt⟩ := hshort
    rintro ⟨s, hslen, hsub⟩
    have := (hsub T hT).length_le
    omega
  · simp only [lcsIsTrivialYes, Bool.or_eq_true, decide_eq_true_eq, not_or] at htriv
    simp only [lcsHasShortString, List.any_eq_true, decide_eq_true_eq, not_exists, not_and,
      not_lt] at hshort
    have hℓ_pos : 1 ≤ x.targetLen := Nat.pos_of_ne_zero htriv.1
    have hr_pos : 0 < x.strings.length := Nat.pos_of_ne_zero htriv.2
    have hflat : ((x.strings.map fun T ↦ (⟨T, [0]⟩ : StringEquation)).flatMap
        StringEquation.blocks) = List.replicate x.strings.length 0 := by
      induction x.strings with
      | nil => simp
      | cons _ ts ih => simp [List.replicate_succ, ih]
    have hbv : (⟨x.strings.map fun T ↦ ⟨T, [0]⟩⟩ : StringEquationsSystem).blockVars = [0] := by
      simp [StringEquationsSystem.blockVars_eq, hflat, distinctBlocks_replicate_zero hr_pos]
    have hsum_ge : x.strings.length * x.targetLen ≤ (x.strings.map List.length).sum :=
      mul_le_sum_lengths hshort
    constructor
    · rintro ⟨s, hslen, hsub⟩
      refine ⟨?_, fun _ ↦ s, ?_, ?_, ?_⟩
      · intro eq heq
        obtain ⟨T, hT, rfl⟩ := List.mem_map.1 heq
        have hT_pos : 0 < T.length := by have := hshort T hT; omega
        exact ⟨List.ne_nil_of_length_pos hT_pos, by simp⟩
      · intro b hb
        rw [hbv] at hb
        exact List.ne_nil_of_length_pos (show 0 < s.length by omega)
      · intro eq heq
        obtain ⟨T, hT, rfl⟩ := List.mem_map.1 heq
        simpa [evalBlocks_eq_flatMap] using hsub T hT
      · simp only [List.map_map]
        have hfn : ((fun eq : StringEquation ↦ eq.target.length -
            (evalBlocks (fun _ ↦ s) eq.blocks).length) ∘
            fun T ↦ (⟨T, [0]⟩ : StringEquation)) = fun T ↦ T.length - s.length := by
          funext T; simp [evalBlocks_eq_flatMap]
        rw [hfn, sum_sub_eq_sum_sub_mul fun T hT ↦ (hsub T hT).length_le]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hslen) _
    · rintro ⟨_, σ, hne, hsub, hdel⟩
      have hsub' : ∀ T ∈ x.strings, σ 0 <+ T := fun T hT ↦ by
        simpa [evalBlocks_eq_flatMap] using hsub ⟨T, [0]⟩ (List.mem_map.2 ⟨T, hT, rfl⟩)
      simp only [List.map_map] at hdel
      have hfn : ((fun eq : StringEquation ↦ eq.target.length -
          (evalBlocks σ eq.blocks).length) ∘
          fun T ↦ (⟨T, [0]⟩ : StringEquation)) = fun T ↦ T.length - (σ 0).length := by
        funext T; simp [evalBlocks_eq_flatMap]
      rw [hfn, sum_sub_eq_sum_sub_mul fun T hT ↦ (hsub' T hT).length_le] at hdel
      have hσ_le : x.strings.length * (σ 0).length ≤ (x.strings.map List.length).sum :=
        mul_le_sum_lengths fun T hT ↦ (hsub' T hT).length_le
      have hmul_le : x.strings.length * x.targetLen ≤ x.strings.length * (σ 0).length := by omega
      exact ⟨σ 0, Nat.le_of_mul_le_mul_left hmul_le hr_pos, hsub'⟩

private theorem computableInPolyTime_lcsFlags :
    ComputableInPolyTime lcsIsTrivialYes encLCSInstance encBool ∧
      ComputableInPolyTime lcsHasShortString encLCSInstance encBool := by
  have hstrs := computableInPolyTime_lcs_strings ComputableInPolyTime.id'
  have htgt := computableInPolyTime_lcs_targetLen ComputableInPolyTime.id'
  refine ⟨?_, ?_⟩
  · unfold lcsIsTrivialYes
    have h0 := ComputableInPolyTime.decide_eq' htgt (ComputableInPolyTime.const 0)
    have hr0 := ComputableInPolyTime.decide_eq'
      ((ComputableInPolyTime.length_list (encList encNat)).comp hstrs)
      (ComputableInPolyTime.const 0)
    exact ComputableInPolyTime.bool_or' h0 hr0
  · unfold lcsHasShortString
    refine ComputableInPolyTime.anyWithInput hstrs ?_
    exact ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encNat).comp
          (.snd encLCSInstance (encList encNat))))
      (htgt.comp (.fst encLCSInstance (encList encNat)))

private theorem computableInPolyTime_lcsToDelKC1 :
    ComputableInPolyTime lcsToDelKC1 encLCSInstance encStringEquationsDel := by
  obtain ⟨htriv, hshort⟩ := computableInPolyTime_lcsFlags
  have hstrs := computableInPolyTime_lcs_strings ComputableInPolyTime.id'
  have htgt := computableInPolyTime_lcs_targetLen ComputableInPolyTime.id'
  have hmain : ComputableInPolyTime
      (fun x : LCSInstance ↦
        (⟨⟨x.strings.map fun T ↦ ⟨T, [0]⟩⟩,
          (x.strings.map List.length).sum - x.strings.length * x.targetLen⟩ :
          StringEquationsWithDeletionsInstance))
      encLCSInstance encStringEquationsDel := by
    have heqs : ComputableInPolyTime
        (fun x : LCSInstance ↦ x.strings.map fun T ↦ (⟨T, [0]⟩ : StringEquation))
        encLCSInstance (encList encStringEquation) :=
      ComputableInPolyTime.mapWithInput hstrs
        (computableInPolyTime_eq_mk (.snd encLCSInstance (encList encNat))
          (ComputableInPolyTime.const [0]))
    have hsum : ComputableInPolyTime (fun x : LCSInstance ↦ (x.strings.map List.length).sum)
        encLCSInstance encUnary :=
      computableInPolyTime_listSumUnary
        (ComputableInPolyTime.mapWithInput hstrs
          ((ComputableInPolyTime.length_list encNat).comp (.snd encLCSInstance (encList encNat))))
    have hr_bin := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list (encList encNat)).comp hstrs)
    have hd := ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.unary_to_binary.comp hsum)
      (ComputableInPolyTime.binary_mul' hr_bin htgt)
    exact computableInPolyTime_del_mk (computableInPolyTime_sys_mk heqs) hd
  unfold lcsToDelKC1
  exact ComputableInPolyTime.ite' htriv (ComputableInPolyTime.const yesDelKC1)
    (ComputableInPolyTime.ite' hshort (ComputableInPolyTime.const noDelKC1) hmain)

/-! #### Structural sublist lemmas for Theorem 3c (`k = r = 1`, parameter `c`) -/

private theorem sublist_of_append_replicate_zero {c : ℕ} (hc : c ≠ 0) {u rest : List ℕ} {M : ℕ}
    (h : c :: u <+ List.replicate M 0 ++ rest) : c :: u <+ rest := by
  induction M with
  | zero => simpa using h
  | succ M ih =>
    rw [List.replicate_succ, List.cons_append] at h
    cases h with
    | cons _ h' => exact ih h'
    | cons_cons _ _ => exact absurd rfl hc

private theorem not_nonzero_zero_sublist_block {M c : ℕ} (hc : c ≠ 0) {T : List ℕ} :
    ¬([c, 0] <+ List.replicate M 0 ++ T.map (· + 1)) := by
  intro h
  have h1 : [c, 0] <+ T.map (· + 1) := sublist_of_append_replicate_zero hc h
  have h0 : (0 : ℕ) ∈ T.map (· + 1) := h1.subset (by simp)
  obtain ⟨a, _, ha⟩ := List.mem_map.1 h0
  omega

private theorem replicate_flatten_succ (n : ℕ) (w : List ℕ) :
    (List.replicate (n + 1) w).flatten = w ++ (List.replicate n w).flatten := by
  simp [List.replicate_succ]

private theorem not_rep_sublist_of_nonzero_zero {M c : ℕ} (hc : c ≠ 0) {w : List ℕ}
    (hcw : [c, 0] <+ w) :
    ∀ (Ts : List (List ℕ)), Ts ≠ [] →
      ¬((List.replicate Ts.length w).flatten <+
        Ts.flatMap fun T ↦ List.replicate M 0 ++ T.map (· + 1))
  | [], hne => absurd rfl hne
  | T :: Ts', _ => fun hsub ↦ by
    rw [List.length_cons, replicate_flatten_succ, List.flatMap_cons] at hsub
    obtain ⟨u₁, u₂, heq, hu₁, hu₂⟩ := List.sublist_append_iff.1 hsub
    by_cases hlen : w.length ≤ u₁.length
    · have hpref : w <+ u₁ := by
        have htake := congrArg (List.take w.length) heq
        rw [List.take_append_of_le_length le_rfl, List.take_length,
          List.take_append_of_le_length hlen] at htake
        rw [htake]; exact List.take_sublist _ _
      exact not_nonzero_zero_sublist_block hc (hcw.trans (hpref.trans hu₁))
    · rcases Ts' with _ | ⟨T₂, Ts''⟩
      · simp only [List.flatMap_nil, List.sublist_nil] at hu₂
        subst hu₂
        simp only [List.length_nil, List.replicate_zero, List.flatten_nil, List.append_nil] at heq
        have := congrArg List.length heq
        omega
      · have hsuf : (List.replicate (T₂ :: Ts'').length w).flatten <+ u₂ := by
          have hdrop := congrArg (List.drop u₁.length) heq
          rw [List.drop_left, List.drop_append, show u₁.length - w.length = 0 by omega,
            List.drop_zero] at hdrop
          rw [← hdrop]
          exact List.sublist_append_right _ _
        exact not_rep_sublist_of_nonzero_zero hc hcw (T₂ :: Ts'') (by simp) (hsuf.trans hu₂)

private theorem eq_replicate_zero_append_nonzero {w : List ℕ}
    (h0 : w.head? = some 0) (hnz : ∃ a ∈ w, a ≠ 0)
    (hno : ∀ c ≠ 0, ¬([c, 0] <+ w)) :
    ∃ (p : ℕ) (s : List ℕ), 1 ≤ p ∧ s ≠ [] ∧ (∀ a ∈ s, a ≠ 0) ∧
      w = List.replicate p 0 ++ s := by
  induction w with
  | nil => simp at h0
  | cons x xs ih =>
    simp only [List.head?_cons, Option.some.injEq] at h0
    subst h0
    rcases xs with _ | ⟨y, ys⟩
    · obtain ⟨a, ha, hane⟩ := hnz
      simp only [List.mem_singleton] at ha
      exact absurd ha hane
    · by_cases hy : y = 0
      · subst hy
        have hnz' : ∃ a ∈ (0 :: ys), a ≠ 0 := by
          obtain ⟨a, ha, hane⟩ := hnz
          rcases List.mem_cons.1 ha with rfl | h'
          · exact absurd rfl hane
          · exact ⟨a, h', hane⟩
        have hno' : ∀ c ≠ 0, ¬([c, 0] <+ 0 :: ys) := fun c hc hsub ↦
          hno c hc (hsub.trans (List.sublist_cons_self 0 _))
        obtain ⟨p, s, hp, hs, hs_nz, hEq⟩ := ih rfl hnz' hno'
        exact ⟨p + 1, s, by omega, hs, hs_nz, by rw [List.replicate_succ, List.cons_append, ← hEq]⟩
      · refine ⟨1, y :: ys, le_rfl, by simp, ?_, by simp⟩
        intro a ha
        rcases List.mem_cons.1 ha with rfl | hys
        · exact hy
        · intro ha0
          subst ha0
          have hsub : [y, 0] <+ 0 :: y :: ys :=
            List.Sublist.cons 0 (List.Sublist.cons_cons y (List.singleton_sublist.2 hys))
          exact hno y hy hsub

private theorem not_pow_sublist_target_of_lt {M p : ℕ} (hp : 1 ≤ p) {s : List ℕ}
    (hs_ne : s ≠ []) (hs_nz : ∀ a ∈ s, a ≠ 0) :
    ∀ (Ts : List (List ℕ)) (m : ℕ), Ts.length < m →
      ¬((List.replicate m (List.replicate p 0 ++ s)).flatten <+
        Ts.flatMap fun T ↦ List.replicate M 0 ++ T.map (· + 1))
  | [], m, hm => fun hsub ↦ by
    cases m with
    | zero => omega
    | succ m' =>
      rw [replicate_flatten_succ, List.flatMap_nil, List.sublist_nil] at hsub
      have := congrArg List.length hsub
      simp only [List.length_append, List.length_replicate, List.length_nil] at this
      omega
  | T :: Ts', m, hm => fun hsub ↦ by
    cases m with
    | zero => omega
    | succ m' =>
      set w := List.replicate p 0 ++ s with hw_def
      rw [replicate_flatten_succ, List.flatMap_cons] at hsub
      obtain ⟨u₁, u₂, heq, hu₁, hu₂⟩ := List.sublist_append_iff.1 hsub
      by_cases hgt : w.length < u₁.length
      · have hm'_pos : 0 < m' := by
          rcases Nat.eq_zero_or_pos m' with rfl | hpos
          · exfalso
            have := congrArg List.length heq
            simp only [List.length_append, List.replicate_zero, List.flatten_nil,
              List.length_nil, add_zero] at this
            omega
          · exact hpos
        obtain ⟨c, cs, rfl⟩ : ∃ c cs, s = c :: cs := List.exists_cons_of_ne_nil hs_ne
        have hc_nz : c ≠ 0 := hs_nz c List.mem_cons_self
        have hpref : w ++ [0] <+ u₁ := by
          have hnext : (List.replicate m' w).flatten =
              0 :: ((List.replicate m' w).flatten).tail := by
            cases m' with
            | zero => omega
            | succ m'' =>
              rw [replicate_flatten_succ]
              cases p with
              | zero => omega
              | succ p' => simp [w, List.replicate_succ]
          have htake := congrArg (List.take (w.length + 1)) heq
          rw [List.take_append_of_le_length hgt, hnext, List.take_append,
            List.take_of_length_le (by omega), show w.length + 1 - w.length = 1 by omega,
            List.take_succ_cons, List.take_zero] at htake
          rw [htake]; exact List.take_sublist _ _
        have hc0 : [c, 0] <+ w ++ [0] := by
          have hcs : [c] <+ w := List.singleton_sublist.2 (by simp [w])
          exact hcs.append (List.Sublist.refl [0])
        exact not_nonzero_zero_sublist_block hc_nz (hc0.trans (hpref.trans hu₁))
      · have hsuf : (List.replicate m' w).flatten <+ u₂ := by
          have hdrop := congrArg (List.drop u₁.length) heq
          rw [List.drop_left, List.drop_append, show u₁.length - w.length = 0 by omega,
            List.drop_zero] at hdrop
          rw [← hdrop]
          exact List.sublist_append_right _ _
        exact not_pow_sublist_target_of_lt hp hs_ne hs_nz Ts' m'
          (by simp only [List.length_cons] at hm; omega) (hsuf.trans hu₂)

private theorem align_pow_target {M p : ℕ} (hp : 1 ≤ p) {s : List ℕ}
    (hs_ne : s ≠ []) (hs_nz : ∀ a ∈ s, a ≠ 0) :
    ∀ (Ts : List (List ℕ)),
      (List.replicate Ts.length (List.replicate p 0 ++ s)).flatten <+
        (Ts.flatMap fun T ↦ List.replicate M 0 ++ T.map (· + 1)) →
      (Ts ≠ [] → p ≤ M) ∧ ∀ T ∈ Ts, s <+ T.map (· + 1)
  | [], _ => ⟨fun h ↦ absurd rfl h, fun _ h ↦ by simp at h⟩
  | T :: Ts', hsub => by
    set w := List.replicate p 0 ++ s with hw_def
    rw [List.length_cons, replicate_flatten_succ, List.flatMap_cons] at hsub
    obtain ⟨u₁, u₂, heq, hu₁, hu₂⟩ := List.sublist_append_iff.1 hsub
    have hle : u₁.length ≤ w.length := by
      by_contra hgt
      push Not at hgt
      have hTs'_pos : 0 < Ts'.length := by
        rcases Nat.eq_zero_or_pos Ts'.length with h0 | hpos
        · exfalso
          have := congrArg List.length heq
          simp only [h0, List.replicate_zero, List.flatten_nil, List.append_nil,
            List.length_append] at this
          omega
        · exact hpos
      obtain ⟨c, cs, rfl⟩ : ∃ c cs, s = c :: cs := List.exists_cons_of_ne_nil hs_ne
      have hc_nz : c ≠ 0 := hs_nz c List.mem_cons_self
      have hnext : (List.replicate Ts'.length w).flatten =
          0 :: ((List.replicate Ts'.length w).flatten).tail := by
        rcases Ts' with _ | ⟨_, _⟩
        · simp at hTs'_pos
        · rw [List.length_cons, replicate_flatten_succ]
          cases p with
          | zero => omega
          | succ p' => simp [w, List.replicate_succ]
      have htake := congrArg (List.take (w.length + 1)) heq
      rw [List.take_append_of_le_length hgt, hnext, List.take_append,
        List.take_of_length_le (by omega), show w.length + 1 - w.length = 1 by omega,
        List.take_succ_cons, List.take_zero] at htake
      have hpref : w ++ [0] <+ u₁ := htake ▸ List.take_sublist _ _
      have hc0 : [c, 0] <+ w ++ [0] :=
        (List.singleton_sublist.2 (by simp [w])).append (List.Sublist.refl [0])
      exact not_nonzero_zero_sublist_block hc_nz (hc0.trans (hpref.trans hu₁))
    have hge : w.length ≤ u₁.length := by
      by_contra hlt
      push Not at hlt
      rcases Ts' with _ | ⟨T₂, Ts''⟩
      · simp only [List.flatMap_nil, List.sublist_nil] at hu₂
        subst hu₂
        simp only [List.append_nil, List.length_nil, List.replicate_zero, List.flatten_nil] at heq
        have := congrArg List.length heq
        omega
      · have hdrop := congrArg (List.drop u₁.length) heq
        rw [List.drop_left, List.drop_append, show u₁.length - w.length = 0 by omega,
          List.drop_zero] at hdrop
        have hdrop_ne : w.drop u₁.length ≠ [] :=
          List.ne_nil_of_length_pos (by simp; omega)
        have hlast_mem : (w.drop u₁.length).getLast hdrop_ne ∈ s := by
          have hlast_eq : (w.drop u₁.length).getLast? = s.getLast? := by
            have h1 : (w.take u₁.length ++ w.drop u₁.length).getLast? =
                (w.drop u₁.length).getLast? := List.getLast?_append_of_ne_nil _ hdrop_ne
            rw [List.take_append_drop] at h1
            rw [← h1]
            exact List.getLast?_append_of_ne_nil _ hs_ne
          rw [List.getLast?_eq_some_getLast hdrop_ne, List.getLast?_eq_some_getLast hs_ne,
            Option.some.injEq] at hlast_eq
          rw [hlast_eq]
          exact List.getLast_mem hs_ne
        set c := (w.drop u₁.length).getLast hdrop_ne
        have hc_nz : c ≠ 0 := hs_nz c hlast_mem
        have hc_sub : c :: (List.replicate (T₂ :: Ts'').length w).flatten <+ u₂ := by
          rw [← hdrop]
          exact (List.singleton_sublist.2 (List.getLast_mem hdrop_ne)).append (List.Sublist.refl _)
        have hsub2 : c :: (List.replicate (T₂ :: Ts'').length w).flatten <+
            List.replicate M 0 ++ (T₂.map (· + 1) ++
              Ts''.flatMap fun U ↦ List.replicate M 0 ++ U.map (· + 1)) := by
          simpa [List.flatMap_cons, List.append_assoc] using hc_sub.trans hu₂
        have hskipP : c :: (List.replicate (T₂ :: Ts'').length w).flatten <+
            T₂.map (· + 1) ++ Ts''.flatMap fun U ↦ List.replicate M 0 ++ U.map (· + 1) :=
          sublist_of_append_replicate_zero hc_nz hsub2
        have htail_sub : (List.replicate (T₂ :: Ts'').length w).flatten <+
            T₂.map (· + 1) ++ Ts''.flatMap fun U ↦ List.replicate M 0 ++ U.map (· + 1) :=
          (List.sublist_cons_self c _).trans hskipP
        have hskipT : ∀ (u rest : List ℕ), u.head? = some 0 →
            ∀ (T₀ : List ℕ), u <+ T₀.map (· + 1) ++ rest → u <+ rest := by
          intro u rest hu0 T₀ h
          cases u with
          | nil => exact List.nil_sublist _
          | cons z zs =>
            simp only [List.head?_cons, Option.some.injEq] at hu0
            subst hu0
            induction T₀ with
            | nil => simpa using h
            | cons a as iha =>
              rw [List.map_cons, List.cons_append] at h
              cases h with
              | cons _ h' => exact iha h'
        have hhead0 : ((List.replicate (T₂ :: Ts'').length w).flatten).head? = some 0 := by
          rw [List.length_cons, replicate_flatten_succ]
          cases p with
          | zero => omega
          | succ p' => simp [w, List.replicate_succ]
        have hboom := hskipT _ _ hhead0 T₂ htail_sub
        exact not_pow_sublist_target_of_lt hp hs_ne hs_nz Ts'' (T₂ :: Ts'').length
          (by simp) hboom
    have hlen_eq : u₁.length = w.length := le_antisymm hle hge
    have hu1_eq : u₁ = w := by
      have htake := congrArg (List.take w.length) heq
      rw [List.take_append_of_le_length le_rfl, List.take_length,
        List.take_append_of_le_length hlen_eq.ge, ← hlen_eq, List.take_length] at htake
      exact htake.symm
    have hu2_eq : u₂ = (List.replicate Ts'.length w).flatten := by
      have hdrop := congrArg (List.drop w.length) heq
      rw [List.drop_left, ← hlen_eq, List.drop_left] at hdrop
      exact hdrop.symm
    subst hu1_eq; subst hu2_eq
    have hp_le : p ≤ M := by
      have hfilt := hu₁.filter (· == 0)
      have hl : (w.filter (· == 0)).length = p := by
        have hs0 : s.filter (· == 0) = [] :=
          List.filter_eq_nil_iff.2 fun a ha ↦ by simp [hs_nz a ha]
        simp [w, List.filter_append, hs0]
      have hr : ((List.replicate M 0 ++ T.map (· + 1)).filter (· == 0)).length = M := by
        have ht0 : (T.map (· + 1)).filter (· == 0) = [] :=
          List.filter_eq_nil_iff.2 fun a ha ↦ by
            obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha; simp
        simp [List.filter_append, ht0]
      have := hfilt.length_le
      omega
    have hs_T : s <+ T.map (· + 1) := by
      have hfilt := hu₁.filter (· != 0)
      have hl : w.filter (· != 0) = s := by
        have hs_all : s.filter (· != 0) = s :=
          List.filter_eq_self.2 fun a ha ↦ by simp [hs_nz a ha]
        simp [w, List.filter_append, hs_all]
      have hr : (List.replicate M 0 ++ T.map (· + 1)).filter (· != 0) = T.map (· + 1) := by
        have ht_all : (T.map (· + 1)).filter (· != 0) = T.map (· + 1) :=
          List.filter_eq_self.2 fun a ha ↦ by
            obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha; simp
        simp [List.filter_append, ht_all]
      rwa [hl, hr] at hfilt
    have hrec := align_pow_target hp hs_ne hs_nz Ts' hu₂
    refine ⟨fun _ ↦ hp_le, fun U hU ↦ ?_⟩
    rcases List.mem_cons.1 hU with rfl | hU'
    · exact hs_T
    · exact hrec.2 U hU'

private theorem lcsToDelKR1_props (x : LCSInstance) :
    (lcsToDelKR1 x).system.numBlocks = 1 ∧
      (lcsToDelKR1 x).system.numEquations = 1 ∧
      (lcsToDelKR1 x).system.maxEqSize ≤ x.strings.length + 2 := by
  unfold lcsToDelKR1
  split_ifs with htriv hshort
  · refine ⟨by decide, by decide, ?_⟩
    have : yesDelKC1.system.maxEqSize = 1 := by decide
    omega
  · refine ⟨by decide, by decide, ?_⟩
    have : noDelKR1.system.maxEqSize = 2 := by decide
    omega
  · simp only [lcsIsTrivialYes, Bool.or_eq_true, decide_eq_true_eq, not_or] at htriv
    have hr_pos : 0 < x.strings.length := Nat.pos_of_ne_zero htriv.2
    refine ⟨?_, rfl, ?_⟩
    · simp only [StringEquationsSystem.numBlocks_eq, StringEquationsSystem.blockVars_eq,
        List.flatMap_singleton, distinctBlocks_replicate_zero hr_pos, List.length_singleton]
    · simp only [StringEquationsSystem.maxEqSize_eq, List.map_singleton, List.foldl_cons,
        List.foldl_nil, List.length_replicate, Nat.zero_max]
      omega

private theorem lcsToDelKR1_mem_iff (x : LCSInstance) :
    x ∈ LongestCommonSubsequence ↔ lcsToDelKR1 x ∈ StringEquationsWithDeletions := by
  rw [mem_LongestCommonSubsequence_iff]
  unfold lcsToDelKR1
  split_ifs with htriv hshort
  · simp only [yesDelKC1_mem, iff_true]
    simp only [lcsIsTrivialYes, Bool.or_eq_true, decide_eq_true_eq] at htriv
    rcases htriv with h0 | hnil
    · exact ⟨[], by omega, fun T _ ↦ List.nil_sublist T⟩
    · refine ⟨List.replicate x.targetLen 0, by simp, fun T hT ↦ ?_⟩
      have : x.strings = [] := List.eq_nil_of_length_eq_zero hnil
      rw [this] at hT; simp at hT
  · simp only [noDelKR1_not_mem, iff_false]
    simp only [lcsHasShortString, List.any_eq_true, decide_eq_true_eq] at hshort
    obtain ⟨T, hT, hlt⟩ := hshort
    rintro ⟨s, hslen, hsub⟩
    have := (hsub T hT).length_le
    omega
  · simp only [lcsIsTrivialYes, Bool.or_eq_true, decide_eq_true_eq, not_or] at htriv
    simp only [lcsHasShortString, List.any_eq_true, decide_eq_true_eq, not_exists, not_and,
      not_lt] at hshort
    set r := x.strings.length
    set ℓ := x.targetLen
    set d := (x.strings.map List.length).sum - r * ℓ
    set P := List.replicate (d + 1) 0
    set target := x.strings.flatMap fun T ↦ P ++ T.map (· + 1)
    have hℓ_pos : 1 ≤ ℓ := Nat.pos_of_ne_zero htriv.1
    have hr_pos : 0 < r := Nat.pos_of_ne_zero htriv.2
    have hxs_ne : x.strings ≠ [] := List.ne_nil_of_length_pos hr_pos
    have hsum_ge : r * ℓ ≤ (x.strings.map List.length).sum := mul_le_sum_lengths hshort
    have htgt_len : target.length = r * (d + 1) + (x.strings.map List.length).sum := by
      have hgen : ∀ (Ts : List (List ℕ)),
          (Ts.flatMap fun T ↦ P ++ T.map (· + 1)).length =
            Ts.length * (d + 1) + (Ts.map List.length).sum := by
        intro Ts
        induction Ts with
        | nil => simp
        | cons T ts ih =>
          have hP_len : P.length = d + 1 := List.length_replicate
          simp only [List.flatMap_cons, List.length_append, hP_len, List.length_map,
            List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul, ih]
          omega
      exact hgen x.strings
    have hev_rep : ∀ (σ : ℕ → List ℕ),
        evalBlocks σ (List.replicate r 0) = (List.replicate r (σ 0)).flatten := by
      intro σ
      simp only [evalBlocks_eq_flatMap]
      clear *-
      induction r with
      | zero => simp
      | succ n ih => simp [List.replicate_succ, ih]
    constructor
    · rintro ⟨s, hslen, hsub⟩
      let σ : ℕ → List ℕ := fun _ ↦ P ++ s.map (· + 1)
      refine ⟨?_, σ, ?_, ?_, ?_⟩
      · intro eq heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
        subst heq
        refine ⟨List.ne_nil_of_length_pos (by rw [htgt_len]; nlinarith),
          List.ne_nil_of_length_pos (by simp only [List.length_replicate]; exact hr_pos)⟩
      · intro b _; simp [σ, P]
      · intro eq heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
        subst heq
        rw [hev_rep]
        have hgen : ∀ (Ts : List (List ℕ)), (∀ T ∈ Ts, s <+ T) →
            (List.replicate Ts.length (P ++ s.map (· + 1))).flatten <+
              Ts.flatMap fun T ↦ P ++ T.map (· + 1) := by
          intro Ts hTs
          induction Ts with
          | nil => simp
          | cons T ts ih =>
            rw [List.length_cons, replicate_flatten_succ, List.flatMap_cons]
            exact ((List.Sublist.refl P).append ((hTs T List.mem_cons_self).map _)).append
              (ih fun U hU ↦ hTs U (List.mem_cons_of_mem T hU))
        exact hgen x.strings hsub
      · simp only [List.map_singleton, List.sum_singleton, hev_rep, List.length_flatten,
          List.map_replicate, List.sum_replicate, smul_eq_mul]
        change target.length - r * (σ 0).length ≤ d
        have hσ_len : (σ 0).length = d + 1 + s.length := by simp [σ, P]
        have hmul : r * (d + 1 + s.length) = r * (d + 1) + r * s.length :=
          Nat.mul_add r (d + 1) s.length
        rw [htgt_len, hσ_len, hmul]
        have : r * ℓ ≤ r * s.length := Nat.mul_le_mul_left r hslen
        omega
    · rintro ⟨_, σ, hne, hsub, hdel⟩
      set w := σ 0
      have hw_ne : w ≠ [] := hne 0 (by
        simp [StringEquationsSystem.blockVars_eq, distinctBlocks_replicate_zero hr_pos])
      have hw_sub : (List.replicate r w).flatten <+ target := by
        have := hsub ⟨target, List.replicate r 0⟩ List.mem_cons_self
        rwa [hev_rep] at this
      simp only [List.map_singleton, List.sum_singleton, hev_rep, List.length_flatten,
        List.map_replicate, List.sum_replicate, smul_eq_mul] at hdel
      change target.length - r * w.length ≤ d at hdel
      rw [htgt_len] at hdel
      have hw_len_ge : d + 1 + ℓ ≤ w.length := by
        have h1 : r * (d + 1 + ℓ) ≤ r * w.length := by
          have hmul : r * (d + 1 + ℓ) = r * (d + 1) + r * ℓ := Nat.mul_add r (d + 1) ℓ
          have hsum_eq : (x.strings.map List.length).sum = r * ℓ + d := by omega
          omega
        exact Nat.le_of_mul_le_mul_left h1 hr_pos
      have hw_head0 : w.head? = some 0 := by
        rcases hw : w with _ | ⟨c, cs⟩
        · exact absurd hw hw_ne
        · by_cases hc : c = 0
          · subst hc; rfl
          · exfalso
            obtain ⟨T₀, ts', hxs_eq⟩ := List.exists_cons_of_ne_nil hxs_ne
            have hrep_cons : (List.replicate r (c :: cs)).flatten =
                c :: (cs ++ (List.replicate (r - 1) (c :: cs)).flatten) := by
              have : r = (r - 1) + 1 := by omega
              conv_lhs => rw [this, replicate_flatten_succ]
              rfl
            have htgt_cons : target = P ++ (T₀.map (· + 1) ++
                ts'.flatMap fun U : List ℕ ↦ P ++ U.map (· + 1)) := by
              simp [target, hxs_eq, List.flatMap_cons, List.append_assoc]
            rw [hw, hrep_cons, htgt_cons] at hw_sub
            have hskip := sublist_of_append_replicate_zero hc hw_sub
            have hskip_len := hskip.length_le
            have hleft_len : (c :: (cs ++ (List.replicate (r - 1) (c :: cs)).flatten)).length =
                r * w.length := by
              rw [← hrep_cons, ← hw, List.length_flatten, List.map_replicate, List.sum_replicate,
                smul_eq_mul]
            have hright_len : (T₀.map (· + 1) ++
                ts'.flatMap fun U : List ℕ ↦ P ++ U.map (· + 1)).length =
                  target.length - (d + 1) := by
              have hlen := congrArg List.length htgt_cons
              rw [List.length_append] at hlen
              have hP_len : P.length = d + 1 := List.length_replicate
              omega
            have hr1 : d + 1 ≤ r * (d + 1) := Nat.le_mul_of_pos_left _ hr_pos
            rw [hleft_len, hright_len, htgt_len] at hskip_len
            omega
      have hw_nz : ∃ a ∈ w, a ≠ 0 := by
        by_contra hall0
        push Not at hall0
        have hfilt := hw_sub.filter (· == 0)
        have hl : ((List.replicate r w).flatten.filter (· == 0)).length = r * w.length := by
          have hall_eq : (List.replicate r w).flatten.filter (· == 0) =
              (List.replicate r w).flatten :=
            List.filter_eq_self.2 fun a ha ↦ by
              rw [List.mem_flatten] at ha
              obtain ⟨u, hu, hau⟩ := ha
              rw [(List.mem_replicate.1 hu).2] at hau
              simp [hall0 a hau]
          rw [hall_eq, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
        have hr_0 : (target.filter (· == 0)).length = r * (d + 1) := by
          have hgen : ∀ (Ts : List (List ℕ)),
              ((Ts.flatMap fun T ↦ P ++ T.map (· + 1)).filter (· == 0)).length =
                Ts.length * (d + 1) := by
            intro Ts
            induction Ts with
            | nil => simp
            | cons T ts ih =>
              have ht0 : (T.map (· + 1)).filter (· == 0) = [] :=
                List.filter_eq_nil_iff.2 fun a ha ↦ by
                  obtain ⟨b, _, rfl⟩ := List.mem_map.1 ha; simp
              simp only [List.flatMap_cons, List.filter_append, List.length_append, ht0,
                List.length_nil, add_zero, ih, List.length_cons, Nat.add_mul, Nat.one_mul, P]
              have hP0 : (List.replicate (d + 1) 0).filter (· == 0) = List.replicate (d + 1) 0 :=
                List.filter_eq_self.2 fun a ha ↦ by rw [(List.mem_replicate.1 ha).2]; rfl
              rw [hP0, List.length_replicate]; omega
          exact hgen x.strings
        have := hfilt.length_le
        rw [hl, hr_0] at this
        have : w.length ≤ d + 1 := Nat.le_of_mul_le_mul_left this hr_pos
        omega
      have hw_no : ∀ c ≠ 0, ¬([c, 0] <+ w) := fun c hc hcw ↦
        not_rep_sublist_of_nonzero_zero hc hcw x.strings hxs_ne hw_sub
      obtain ⟨p, s, hp, hs_ne, hs_nz, hw_eq⟩ :=
        eq_replicate_zero_append_nonzero hw_head0 hw_nz hw_no
      rw [hw_eq] at hw_sub
      obtain ⟨hp_le, hs_sub⟩ := align_pow_target hp hs_ne hs_nz x.strings hw_sub
      have hp_bound : p ≤ d + 1 := hp_le hxs_ne
      have hs_len : ℓ ≤ s.length := by
        have := congrArg List.length hw_eq
        simp only [List.length_append, List.length_replicate] at this
        omega
      refine ⟨s.map (· - 1), by simpa using hs_len, fun T hT ↦ ?_⟩
      have hmap := (hs_sub T hT).map (· - 1)
      have hcancel : (T.map (· + 1)).map (· - 1) = T := by
        rw [List.map_map]
        have : ((· - 1) ∘ (· + 1)) = id := by funext a; simp
        rw [this, List.map_id]
      rwa [hcancel] at hmap

private theorem computableInPolyTime_lcsToDelKR1 :
    ComputableInPolyTime lcsToDelKR1 encLCSInstance encStringEquationsDel := by
  obtain ⟨htriv, hshort⟩ := computableInPolyTime_lcsFlags
  have hstrs := computableInPolyTime_lcs_strings ComputableInPolyTime.id'
  have htgt := computableInPolyTime_lcs_targetLen ComputableInPolyTime.id'
  have hmain : ComputableInPolyTime
      (fun x : LCSInstance ↦
        let r := x.strings.length
        let d := (x.strings.map List.length).sum - r * x.targetLen
        let P := List.replicate (d + 1) 0
        let target := x.strings.flatMap fun T ↦ P ++ T.map (· + 1)
        (⟨⟨[⟨target, List.replicate r 0⟩]⟩, d⟩ : StringEquationsWithDeletionsInstance))
      encLCSInstance encStringEquationsDel := by
    have hr := (ComputableInPolyTime.length_list (encList encNat)).comp hstrs
    have hsum : ComputableInPolyTime (fun x : LCSInstance ↦ (x.strings.map List.length).sum)
        encLCSInstance encUnary :=
      computableInPolyTime_listSumUnary
        (ComputableInPolyTime.mapWithInput hstrs
          ((ComputableInPolyTime.length_list encNat).comp (.snd encLCSInstance (encList encNat))))
    have hd_bin := ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.unary_to_binary.comp hsum)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.unary_to_binary.comp hr) htgt)
    have hd_u : ComputableInPolyTime
        (fun x : LCSInstance ↦ (x.strings.map List.length).sum - x.strings.length * x.targetLen)
        encLCSInstance encUnary := by
      have hmin := ComputableInPolyTime.binary_min_unary' hsum hd_bin
      exact hmin.of_enc_eq fun x ↦ by
        congr 1; exact (Nat.min_eq_right (Nat.sub_le _ _)).symm
    have hP : ComputableInPolyTime
        (fun x : LCSInstance ↦
          List.replicate ((x.strings.map List.length).sum - x.strings.length * x.targetLen + 1) 0)
        encLCSInstance (encList encNat) :=
      ComputableInPolyTime.replicate
        (ComputableInPolyTime.unary_add' hd_u (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const 0)
    have htarget : ComputableInPolyTime
        (fun x : LCSInstance ↦
          x.strings.flatMap fun T ↦
            List.replicate ((x.strings.map List.length).sum - x.strings.length * x.targetLen +
              1) 0 ++
              T.map (· + 1))
        encLCSInstance (encList encNat) := by
      refine ComputableInPolyTime.flatMapWithInput hstrs ?_
      let encQ := encPair encLCSInstance (encList encNat)
      have hT_shift : ComputableInPolyTime
          (fun z : LCSInstance × List ℕ ↦ z.2.map (· + 1)) encQ (encList encNat) :=
        ComputableInPolyTime.mapWithInput (.snd encLCSInstance (encList encNat))
          (ComputableInPolyTime.binary_add' (.snd encQ encNat) (ComputableInPolyTime.const 1))
      exact ComputableInPolyTime.listAppend'
        (hP.comp (.fst encLCSInstance (encList encNat))) hT_shift
    have hblks : ComputableInPolyTime
        (fun x : LCSInstance ↦ List.replicate x.strings.length 0)
        encLCSInstance (encList encNat) :=
      ComputableInPolyTime.replicate hr (ComputableInPolyTime.const 0)
    have hsys := computableInPolyTime_sys_mk
      (ComputableInPolyTime.cons' (computableInPolyTime_eq_mk htarget hblks)
        (ComputableInPolyTime.const []))
    exact computableInPolyTime_del_mk hsys hd_bin
  unfold lcsToDelKR1
  exact ComputableInPolyTime.ite' htriv (ComputableInPolyTime.const yesDelKC1)
    (ComputableInPolyTime.ite' hshort (ComputableInPolyTime.const noDelKR1) hmain)

/-- **Theorem 3 (Part 1, `prop:del-hard-k=1`, `arXiv:2104.14171`, §3)**:
`StringEquationsWithDeletions` is `NP`-hard even when restricted to `k = 1` block variable
(and hence in the ambient class as well). -/
theorem thm_3a_StringEquationsWithDeletions_k1_npHard :
    NPHard (encRestricted encStringEquationsDel fun inst ↦ inst.system.numBlocks = 1)
      {inst | inst.1 ∈ StringEquationsWithDeletions} ∧
    NPHard encStringEquationsDel
      {inst | inst.system.numBlocks = 1 ∧ inst ∈ StringEquationsWithDeletions} ∧
    NPHard encStringEquationsDel StringEquationsWithDeletions := by
  have hres : NPHard (encRestricted encStringEquationsDel fun inst ↦ inst.system.numBlocks = 1)
      {inst | inst.1 ∈ StringEquationsWithDeletions} :=
    LongestCommonSubsequence_npHard.trans
      ⟨fun x ↦ ⟨lcsToDelKC1 x, (lcsToDelKC1_props x).1⟩,
        computableInPolyTime_restricted_mk (fun x ↦ (lcsToDelKC1_props x).1)
          computableInPolyTime_lcsToDelKC1,
        fun x ↦ lcsToDelKC1_mem_iff x⟩
  have hsub : NPHard encStringEquationsDel
      {inst | inst.system.numBlocks = 1 ∧ inst ∈ StringEquationsWithDeletions} :=
    hres.trans ⟨Subtype.val, computableInPolyTime_restricted_val ComputableInPolyTime.id',
      fun y ↦ ⟨fun hy ↦ ⟨y.2, hy⟩, fun hy ↦ hy.2⟩⟩
  have hamb : NPHard encStringEquationsDel StringEquationsWithDeletions :=
    hres.trans ⟨Subtype.val, computableInPolyTime_restricted_val ComputableInPolyTime.id',
      fun _ ↦ Iff.rfl⟩
  exact ⟨hres, hsub, hamb⟩

/-- **Theorem 3 (Part 2, `prop:del-hard-k=1`, `arXiv:2104.14171`, §3)**:
`StringEquationsWithDeletions` is `W[2]`-hard for parameter `r` (`numEquations`) when restricted to
`k = c = 1` (and hence in the ambient class as well). -/
theorem thm_3b_StringEquationsWithDeletions_kc1_wTwoHard :
    WHard 2 (encRestricted encStringEquationsDel
        fun inst ↦ inst.system.numBlocks = 1 ∧ inst.system.maxEqSize = 1)
      (fun inst ↦ inst.1.system.numEquations)
      {inst | inst.1 ∈ StringEquationsWithDeletions} ∧
    WHard 2 encStringEquationsDel (fun inst ↦ inst.system.numEquations)
      {inst | inst.system.numBlocks = 1 ∧ inst.system.maxEqSize = 1 ∧
        inst ∈ StringEquationsWithDeletions} ∧
    WHard 2 encStringEquationsDel (fun inst ↦ inst.system.numEquations)
      StringEquationsWithDeletions := by
  have hred : FPTReducible encLCSInstance
      (encRestricted encStringEquationsDel
        fun inst ↦ inst.system.numBlocks = 1 ∧ inst.system.maxEqSize = 1)
      (fun x ↦ x.strings.length) (fun inst ↦ inst.1.system.numEquations)
      LongestCommonSubsequence {inst | inst.1 ∈ StringEquationsWithDeletions} :=
    FPTReducible.of_computableInPolyTime
      (computableInPolyTime_restricted_mk
        (fun x ↦ ⟨(lcsToDelKC1_props x).1, (lcsToDelKC1_props x).2.1⟩)
        computableInPolyTime_lcsToDelKC1)
      (h := fun r ↦ r + 2)
      (fun x ↦ (lcsToDelKC1_props x).2.2)
      lcsToDelKC1_mem_iff
  have hres : WHard 2
      (encRestricted encStringEquationsDel
        fun inst ↦ inst.system.numBlocks = 1 ∧ inst.system.maxEqSize = 1)
      (fun inst ↦ inst.1.system.numEquations)
      {inst | inst.1 ∈ StringEquationsWithDeletions} :=
    LongestCommonSubsequence_wTwoHard.trans hred
  obtain ⟨hsub, hamb⟩ := wHard_ambient_of_restricted
    (κB := fun inst : StringEquationsWithDeletionsInstance ↦ inst.system.numEquations) hres
  refine ⟨hres, ?_, hamb⟩
  simpa only [and_assoc] using hsub

/-- **Theorem 3 (Part 3, `prop:del-hard-k=1`, `arXiv:2104.14171`, §3)**:
`StringEquationsWithDeletions` is `W[2]`-hard for parameter `c` (`maxEqSize`) when restricted to
`k = r = 1` (and hence in the ambient class as well). -/
theorem thm_3c_StringEquationsWithDeletions_kr1_wTwoHard :
    WHard 2 (encRestricted encStringEquationsDel
        fun inst ↦ inst.system.numBlocks = 1 ∧ inst.system.numEquations = 1)
      (fun inst ↦ inst.1.system.maxEqSize)
      {inst | inst.1 ∈ StringEquationsWithDeletions} ∧
    WHard 2 encStringEquationsDel (fun inst ↦ inst.system.maxEqSize)
      {inst | inst.system.numBlocks = 1 ∧ inst.system.numEquations = 1 ∧
        inst ∈ StringEquationsWithDeletions} ∧
    WHard 2 encStringEquationsDel (fun inst ↦ inst.system.maxEqSize)
      StringEquationsWithDeletions := by
  have hred : FPTReducible encLCSInstance
      (encRestricted encStringEquationsDel
        fun inst ↦ inst.system.numBlocks = 1 ∧ inst.system.numEquations = 1)
      (fun x ↦ x.strings.length) (fun inst ↦ inst.1.system.maxEqSize)
      LongestCommonSubsequence {inst | inst.1 ∈ StringEquationsWithDeletions} :=
    FPTReducible.of_computableInPolyTime
      (computableInPolyTime_restricted_mk
        (fun x ↦ ⟨(lcsToDelKR1_props x).1, (lcsToDelKR1_props x).2.1⟩)
        computableInPolyTime_lcsToDelKR1)
      (h := fun r ↦ r + 2)
      (fun x ↦ (lcsToDelKR1_props x).2.2)
      lcsToDelKR1_mem_iff
  have hres : WHard 2
      (encRestricted encStringEquationsDel
        fun inst ↦ inst.system.numBlocks = 1 ∧ inst.system.numEquations = 1)
      (fun inst ↦ inst.1.system.maxEqSize)
      {inst | inst.1 ∈ StringEquationsWithDeletions} :=
    LongestCommonSubsequence_wTwoHard.trans hred
  obtain ⟨hsub, hamb⟩ := wHard_ambient_of_restricted
    (κB := fun inst : StringEquationsWithDeletionsInstance ↦ inst.system.maxEqSize) hres
  refine ⟨hres, ?_, hamb⟩
  simpa only [and_assoc] using hsub


/-- Non-vacuity witness for Theorem 3: concrete satisfiable `LCS` instance
`[[0, 1, 2], [1, 0, 2]]` (`ℓ = 2`) yields non-degenerate satisfiable instances of
`StringEquationsWithDeletions` in both restricted fragments (`k = c = 1, r = 2` and
`k = r = 1, c = 2`). -/
theorem thm_3_nonvacuous :
    (∃ inst : StringEquationsWithDeletionsInstance,
        inst.system.numBlocks = 1 ∧ inst.system.maxEqSize = 1 ∧
          inst.system.numEquations = 2 ∧ inst ∈ StringEquationsWithDeletions) ∧
      (∃ inst : StringEquationsWithDeletionsInstance,
        inst.system.numBlocks = 1 ∧ inst.system.numEquations = 1 ∧
          inst.system.maxEqSize = 2 ∧ inst ∈ StringEquationsWithDeletions) := by
  let x : LCSInstance := ⟨[[0, 1, 2], [1, 0, 2]], 2⟩
  have hx : x ∈ LongestCommonSubsequence := by
    rw [mem_LongestCommonSubsequence_iff]
    refine ⟨[0, 2], le_rfl, fun T hT ↦ ?_⟩
    simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact List.Sublist.cons_cons 0 (List.Sublist.cons 1 (List.Sublist.refl [2]))
    · exact List.Sublist.cons 1 (List.Sublist.refl [0, 2])
  exact ⟨⟨lcsToDelKC1 x, (lcsToDelKC1_props x).1, (lcsToDelKC1_props x).2.1, by decide,
      (lcsToDelKC1_mem_iff x).1 hx⟩,
    ⟨lcsToDelKR1 x, (lcsToDelKR1_props x).1, (lcsToDelKR1_props x).2.1, by decide,
      (lcsToDelKR1_mem_iff x).1 hx⟩⟩

end Papers.arxiv_2104_14171

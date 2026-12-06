module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Atserias, Víctor Dalmau, "Promise
   Constraint Satisfaction and Width", arXiv:2107.05886, https://arxiv.org/abs/2107.05886.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05886.AlgorithmPolyTime
public import Papers.arxiv_2107_05886.Defs

import Papers.arxiv_2107_05886.Minions
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Strategy Soundness and Candidate Extraction for Theorem 7

Proves the mathematical soundness of the executable `k`-strategy computation and the two
`3`-colorable subset extractors (Candidate A via majority list-2-coloring / 2-SAT, and Candidate B
via greedy disjoint packing) defined in `Papers.arxiv_2107_05886.AlgorithmPolyTime`:

* `mem_initPartialCols_iff`: when `P ≥ (3 G.n + 1)^{min k G.n}`, `initPartialCols G k P` contains
  precisely the valid vertex-sorted partial proper `3`-colorings of size at most `min k G.n`.
* `computeStrategy_isKStrategy`: when `G.graph` is `3`-colorable and `P ≥ (3 G.n + 1)^{min k G.n}`,
  `computeStrategy G k P` decodes to a valid `k`-strategy `IsKStrategy G K_3 k`.
* `colorClosedNbhd_sound`: Candidate A (`colorClosedNbhd G Y h`) produces a proper `3`-coloring of
  `S ∪ N_Y(S)` of size `(closedNbhd G Y h).length` via `Cslib.Complexity.TwoSAT.assignment`.
* `greedyPack_sound_and_size`: Candidate B (`greedyPack G H Y s`) produces a proper `3`-coloring of
  a subset of `Y` satisfying the greedy packing size lower bound.
-/

public section

namespace Papers.arxiv_2107_05886

open Cslib Cslib.Complexity Cslib.Logic.PL
open scoped List

/-! ### Sorted Partial Colorings and Bijection with `Fin G.n → Option (Fin 3)` -/

/-- A `PartialCol` is valid for `G` if its vertices are strictly increasing, all vertices lie below
`G.n`, all colors lie below `3`, and adjacent vertices receive distinct colors. -/
@[expose] def IsValidPartialCol (G : UGraphInstance) (h : PartialCol) : Prop :=
  h.Pairwise (fun p q ↦ p.1 < q.1) ∧
  (∀ p ∈ h, p.1 < G.n ∧ p.2 < 3) ∧
  (∀ p ∈ h, ∀ q ∈ h, G.adjN p.1 q.1 = true → p.2 ≠ q.2)

/-- A `PartialCol` is a proper `3`-colored part of `Y` if its vertices are duplicate-free, lie in
`Y`, carry colors below `3`, and respect all edges of `G`. -/
@[expose] def IsProperPart (G : UGraphInstance) (Y : List ℕ) (part : PartialCol) : Prop :=
  (part.map Prod.fst).Nodup ∧
  (∀ p ∈ part, p.1 ∈ Y ∧ p.2 < 3) ∧
  (∀ p ∈ part, ∀ q ∈ part, G.adjN p.1 q.1 = true → p.2 ≠ q.2)

theorem isProperPart_nil (G : UGraphInstance) (Y : List ℕ) : IsProperPart G Y [] := by
  simp [IsProperPart]

/-- Canonical vertex-sorted encoding of a partial `3`-coloring `Fin G.n → Option (Fin 3)`. -/
@[expose] def encodePartial (G : UGraphInstance) (f : Fin G.n → Option (Fin 3)) : PartialCol :=
  (List.range G.n).filterMap fun v ↦
    if hv : v < G.n then (f ⟨v, hv⟩).map fun c ↦ (v, c.1) else none

/-- Decode a `PartialCol` to a partial `3`-coloring `Fin G.n → Option (Fin 3)`. -/
@[expose] def decodePartial (G : UGraphInstance) (h : PartialCol) : Fin G.n → Option (Fin 3) :=
  fun v ↦
    match h.find? fun p ↦ decide (p.1 = v.1) with
    | some p => if hc : p.2 < 3 then some ⟨p.2, hc⟩ else none
    | none => none

private theorem pairwise_lt_unique {h : PartialCol} (hpw : h.Pairwise (fun p q ↦ p.1 < q.1))
    {p q : ℕ × ℕ} (hp : p ∈ h) (hq : q ∈ h) (h1 : p.1 = q.1) : p = q := by
  induction h with
  | nil => simp at hp
  | cons a t ih =>
    rcases List.pairwise_cons.mp hpw with ⟨ha, ht⟩
    rcases List.mem_cons.mp hp with rfl | hp' <;>
      rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd h1 (Nat.ne_of_lt (ha q hq'))
    · exact absurd h1.symm (Nat.ne_of_lt (ha p hp'))
    · exact ih ht hp' hq'

private theorem eq_of_pairwise_lt_of_mem_iff {h₁ h₂ : PartialCol}
    (hp1 : h₁.Pairwise (fun p q ↦ p.1 < q.1)) (hp2 : h₂.Pairwise (fun p q ↦ p.1 < q.1))
    (hmem : ∀ p, p ∈ h₁ ↔ p ∈ h₂) : h₁ = h₂ := by
  induction h₁ generalizing h₂ with
  | nil =>
    cases h₂ with
    | nil => rfl
    | cons b t => exact absurd ((hmem b).mpr List.mem_cons_self) (by simp)
  | cons a t₁ ih =>
    cases h₂ with
    | nil => exact absurd ((hmem a).mp List.mem_cons_self) (by simp)
    | cons b t₂ =>
      rcases List.pairwise_cons.mp hp1 with ⟨ha, ht1⟩
      rcases List.pairwise_cons.mp hp2 with ⟨hb, ht2⟩
      have hab : a = b := by
        have ha2 : a ∈ b :: t₂ := (hmem a).mp List.mem_cons_self
        have hb1 : b ∈ a :: t₁ := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha2 with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb1 with rfl | hb'
          · rfl
          · have h1 := hb a ha'
            have h2 := ha b hb'
            omega
      subst hab
      congr 1
      refine ih ht1 ht2 fun p ↦ ?_
      constructor
      · intro hp
        have hpa : p ≠ a := fun h ↦ by subst h; exact Nat.lt_irrefl _ (ha p hp)
        exact (List.mem_cons.mp ((hmem p).mp (List.mem_cons_of_mem _ hp))).resolve_left hpa
      · intro hp
        have hpa : p ≠ a := fun h ↦ by subst h; exact Nat.lt_irrefl _ (hb p hp)
        exact (List.mem_cons.mp ((hmem p).mpr (List.mem_cons_of_mem _ hp))).resolve_left hpa

theorem mem_encodePartial (G : UGraphInstance) (f : Fin G.n → Option (Fin 3)) (p : ℕ × ℕ) :
    p ∈ encodePartial G f ↔
      ∃ (hv : p.1 < G.n) (hc : p.2 < 3), f ⟨p.1, hv⟩ = some ⟨p.2, hc⟩ := by
  simp only [encodePartial, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨v, hv, h⟩
    simp only [hv, dite_true, Option.map_eq_some_iff] at h
    rcases h with ⟨c, hfc, rfl⟩
    exact ⟨hv, c.2, hfc⟩
  · rintro ⟨hv, hc, hfc⟩
    exact ⟨p.1, hv, by simp [hv, hfc]⟩

theorem pairwise_encodePartial (G : UGraphInstance) (f : Fin G.n → Option (Fin 3)) :
    (encodePartial G f).Pairwise (fun p q ↦ p.1 < q.1) := by
  have hgen : ∀ l : List ℕ, l.Pairwise (· < ·) →
      (l.filterMap fun v ↦
        if hv : v < G.n then (f ⟨v, hv⟩).map fun c ↦ (v, c.1) else none).Pairwise
          (fun p q ↦ p.1 < q.1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hpw
      rcases List.pairwise_cons.mp hpw with ⟨ha, ht⟩
      simp only [List.filterMap_cons]
      split
      · exact ih ht
      · rename_i p hp
        refine List.pairwise_cons.mpr ⟨?_, ih ht⟩
        intro q hq
        rw [List.mem_filterMap] at hq
        rcases hq with ⟨v, hv, hqv⟩
        have hp1 : p.1 = a := by
          by_cases haG : a < G.n
          · simp only [haG, dite_true, Option.map_eq_some_iff] at hp
            rcases hp with ⟨c, _, rfl⟩; rfl
          · simp [haG] at hp
        have hq1 : q.1 = v := by
          by_cases hvG : v < G.n
          · simp only [hvG, dite_true, Option.map_eq_some_iff] at hqv
            rcases hqv with ⟨c, _, rfl⟩; rfl
          · simp [hvG] at hqv
        rw [hp1, hq1]
        exact ha v hv
  exact hgen (List.range G.n) List.pairwise_lt_range

theorem nodup_map_fst_of_pairwise_lt {h : PartialCol}
    (hpw : h.Pairwise (fun p q ↦ p.1 < q.1)) : (h.map Prod.fst).Nodup :=
  (List.pairwise_map.mpr (hpw.imp fun hlt ↦ hlt)).imp fun hlt ↦ Nat.ne_of_lt hlt

theorem length_encodePartial (G : UGraphInstance) (f : Fin G.n → Option (Fin 3)) :
    (encodePartial G f).length = (partialDom f).card := by
  have hnodup : ((encodePartial G f).map Prod.fst).Nodup :=
    nodup_map_fst_of_pairwise_lt (pairwise_encodePartial G f)
  have hcard1 : (encodePartial G f).length = ((encodePartial G f).map Prod.fst).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map]
  rw [hcard1]
  refine Finset.card_bij (fun v hv ↦ ⟨v, ?_⟩) ?_ ?_ ?_
  · rw [List.mem_toFinset, List.mem_map] at hv
    rcases hv with ⟨p, hp, rfl⟩
    exact ((mem_encodePartial G f p).mp hp).1
  · intro v hv
    rw [List.mem_toFinset, List.mem_map] at hv
    rcases hv with ⟨p, hp, rfl⟩
    rcases (mem_encodePartial G f p).mp hp with ⟨hv', hc, hfc⟩
    exact mem_partialDom.mpr (by simp [hfc])
  · intro v₁ _ v₂ _ heq
    exact congrArg Fin.val heq
  · intro v hv
    obtain ⟨c, hfc⟩ := Option.isSome_iff_exists.mp (mem_partialDom.mp hv)
    refine ⟨v.1, ?_, Fin.ext rfl⟩
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨(v.1, c.1), (mem_encodePartial G f (v.1, c.1)).mpr ⟨v.2, c.2, hfc⟩, rfl⟩

theorem decodePartial_eq_some_iff {G : UGraphInstance} {h : PartialCol}
    (hv : IsValidPartialCol G h) (v : Fin G.n) (c : Fin 3) :
    decodePartial G h v = some c ↔ (v.1, c.1) ∈ h := by
  unfold decodePartial
  cases hfind : h.find? (fun p ↦ decide (p.1 = v.1)) with
  | none =>
    simp only [reduceCtorEq, false_iff]
    intro hmem
    have hnone := List.find?_eq_none.mp hfind (v.1, c.1) hmem
    simp at hnone
  | some p =>
    have hpmem : p ∈ h := List.mem_of_find?_eq_some hfind
    have hsome := List.find?_some hfind
    have hp1 : p.1 = v.1 := of_decide_eq_true hsome
    have hp2 : p.2 < 3 := (hv.2.1 p hpmem).2
    simp only [hp2, dite_true, Option.some.injEq]
    constructor
    · intro heq
      have hpc : p = (v.1, c.1) := Prod.ext hp1 (congrArg Fin.val heq)
      exact hpc ▸ hpmem
    · intro hmem
      have hpeq := pairwise_lt_unique hv.1 hpmem hmem hp1
      exact Fin.ext (congrArg Prod.snd hpeq)

theorem encode_decodePartial {G : UGraphInstance} {h : PartialCol}
    (hv : IsValidPartialCol G h) : encodePartial G (decodePartial G h) = h := by
  refine eq_of_pairwise_lt_of_mem_iff (pairwise_encodePartial G _) hv.1 fun p ↦ ?_
  rw [mem_encodePartial]
  constructor
  · rintro ⟨h1, h2, heq⟩
    exact (decodePartial_eq_some_iff hv ⟨p.1, h1⟩ ⟨p.2, h2⟩).mp heq
  · intro hp
    have ⟨h1, h2⟩ := hv.2.1 p hp
    exact ⟨h1, h2, (decodePartial_eq_some_iff hv ⟨p.1, h1⟩ ⟨p.2, h2⟩).mpr hp⟩

private theorem pairwise_eraseVertex {h : PartialCol} (hpw : h.Pairwise (fun p q ↦ p.1 < q.1))
    (v : ℕ) : (eraseVertex h v).Pairwise (fun p q ↦ p.1 < q.1) :=
  hpw.filter _

private theorem mem_insertSorted_of_notMem {h : PartialCol} {vc : ℕ × ℕ}
    (hnot : ∀ p ∈ h, p.1 ≠ vc.1) {p : ℕ × ℕ} :
    p ∈ insertSorted h vc ↔ p = vc ∨ p ∈ h := by
  rw [mem_insertSorted]
  constructor
  · rintro (⟨hp, _⟩ | rfl | ⟨hp, _⟩)
    · exact Or.inr hp
    · exact Or.inl rfl
    · exact Or.inr hp
  · rintro (rfl | hp)
    · exact Or.inr (Or.inl rfl)
    · rcases lt_or_gt_of_ne (hnot p hp) with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr (Or.inr ⟨hp, hgt⟩)

/-! ### Completeness of `initPartialCols` and Fixed-Point Soundness of `computeStrategy` -/

private theorem flatMap_extensions_length_le (G : UGraphInstance) (L : List PartialCol) :
    (L.flatMap fun h ↦
      ((List.range G.n).filter fun v ↦ h.all fun p ↦ decide (p.1 < v)).flatMap fun v ↦
        (([0, 1, 2] : List ℕ).filter fun c ↦
          h.all fun p ↦ !G.adjN p.1 v || decide (p.2 ≠ c)).map fun c ↦
            h ++ [(v, c)]).length ≤ L.length * (3 * G.n) := by
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (3 * G.n) ?_).trans (by simp)
  intro m hm
  rw [List.mem_map] at hm
  rcases hm with ⟨h, _, rfl⟩
  rw [List.length_flatMap]
  have hstep : ∀ m' ∈ List.map (fun v ↦
      ((([0, 1, 2] : List ℕ).filter fun c ↦
        h.all fun p ↦ !G.adjN p.1 v || decide (p.2 ≠ c)).map fun c ↦
          h ++ [(v, c)]).length)
      ((List.range G.n).filter fun v ↦ h.all fun p ↦ decide (p.1 < v)), m' ≤ 3 := by
    intro m' hm'
    rw [List.mem_map] at hm'
    rcases hm' with ⟨v, _, rfl⟩
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by decide)
  calc
    _ ≤ ((List.range G.n).filter fun v ↦ h.all fun p ↦ decide (p.1 < v)).length * 3 := by
      simpa [List.length_map] using List.sum_le_length_nsmul _ 3 hstep
    _ ≤ (List.range G.n).length * 3 := Nat.mul_le_mul_right 3 (List.length_filter_le _ _)
    _ = 3 * G.n := by rw [List.length_range, Nat.mul_comm]

private theorem extendPartialColsStep_card_le (G : UGraphInstance) (P : ℕ) :
    ∀ i, let st := (extendPartialColsStep G P)^[i] ([], [[]])
      st.1.length + st.2.length ≤ (3 * G.n + 1) ^ i := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    set st := (extendPartialColsStep G P)^[i] ([], [[]])
    dsimp only
    rw [extendPartialColsStep_fst, extendPartialColsStep_snd]
    have h1 : ((st.1 ++ st.2).take P).length ≤ st.1.length + st.2.length := by
      rw [List.length_take, List.length_append]
      exact Nat.min_le_right _ _
    have h2 :
        ((st.2.flatMap fun h ↦
          ((List.range G.n).filter fun v ↦ h.all fun p ↦ decide (p.1 < v)).flatMap fun v ↦
            (([0, 1, 2] : List ℕ).filter fun c ↦
              h.all fun p ↦ !G.adjN p.1 v || decide (p.2 ≠ c)).map fun c ↦
                h ++ [(v, c)]).take P).length ≤ st.2.length * (3 * G.n) := by
      rw [List.length_take]
      exact (Nat.min_le_right _ _).trans (flatMap_extensions_length_le G st.2)
    calc
      ((st.1 ++ st.2).take P).length + ((st.2.flatMap _).take P).length
          ≤ (st.1.length + st.2.length) + st.2.length * (3 * G.n) := Nat.add_le_add h1 h2
      _ ≤ (st.1.length + st.2.length) * (3 * G.n + 1) := by nlinarith
      _ ≤ (3 * G.n + 1) ^ i * (3 * G.n + 1) := Nat.mul_le_mul_right _ ih
      _ = (3 * G.n + 1) ^ (i + 1) := by rw [pow_succ]

private theorem extendPartialColsStep_exact (G : UGraphInstance) {k P : ℕ}
    (hP : (3 * G.n + 1) ^ min k G.n ≤ P) :
    ∀ i ≤ min k G.n,
      let st := (extendPartialColsStep G P)^[i] ([], [[]])
      (∀ h, h ∈ st.1 ↔ IsValidPartialCol G h ∧ h.length < i) ∧
      (∀ h, h ∈ st.2 ↔ IsValidPartialCol G h ∧ h.length = i) := by
  intro i hi
  induction i with
  | zero =>
    refine ⟨fun h ↦ by simp, fun h ↦ ?_⟩
    simp only [Function.iterate_zero_apply, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨⟨by simp, by simp, by simp⟩, rfl⟩
    · rintro ⟨_, hlen⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ i ih =>
    rcases ih (Nat.le_of_succ_le hi) with ⟨h1iff, h2iff⟩
    set st := (extendPartialColsStep G P)^[i] ([], [[]]) with hst_def
    have hcard_next : (st.1 ++ st.2).length ≤ P := by
      rw [List.length_append]
      exact (extendPartialColsStep_card_le G P i).trans
        ((Nat.pow_le_pow_right (by omega) (Nat.le_of_succ_le hi)).trans hP)
    have hcard_front :
        (st.2.flatMap fun h ↦
          ((List.range G.n).filter fun v ↦ h.all fun p ↦ decide (p.1 < v)).flatMap fun v ↦
            (([0, 1, 2] : List ℕ).filter fun c ↦
              h.all fun p ↦ !G.adjN p.1 v || decide (p.2 ≠ c)).map fun c ↦
                h ++ [(v, c)]).length ≤ P := by
      have hst_le : st.1.length + st.2.length ≤ (3 * G.n + 1) ^ i :=
        extendPartialColsStep_card_le G P i
      calc
        _ ≤ st.2.length * (3 * G.n) := flatMap_extensions_length_le G st.2
        _ ≤ (st.1.length + st.2.length) * (3 * G.n + 1) := by nlinarith
        _ ≤ (3 * G.n + 1) ^ i * (3 * G.n + 1) := Nat.mul_le_mul_right _ hst_le
        _ = (3 * G.n + 1) ^ (i + 1) := by rw [pow_succ]
        _ ≤ (3 * G.n + 1) ^ min k G.n := Nat.pow_le_pow_right (by omega) hi
        _ ≤ P := hP
    rw [Function.iterate_succ_apply', ← hst_def]
    dsimp only
    rw [extendPartialColsStep_fst, extendPartialColsStep_snd,
      List.take_of_length_le hcard_next, List.take_of_length_le hcard_front]
    constructor
    · intro h
      rw [List.mem_append, h1iff, h2iff]
      constructor
      · rintro (⟨hv, hlt⟩ | ⟨hv, heq⟩) <;> exact ⟨hv, by omega⟩
      · rintro ⟨hv, hlt⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
        · exact Or.inl ⟨hv, hlt'⟩
        · exact Or.inr ⟨hv, heq⟩
    · intro h'
      simp only [List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
        List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      constructor
      · rintro ⟨h, hh, v, ⟨hvG, hvgt⟩, c, ⟨hc3, hcadj⟩, rfl⟩
        rcases (h2iff h).mp hh with ⟨⟨hpw, hdom, hprop⟩, hlen⟩
        have hc_lt : c < 3 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc3; omega
        refine ⟨⟨?_, ?_, ?_⟩, by simp [hlen]⟩
        · exact List.pairwise_append.mpr
            ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ↦ by
              simp only [List.mem_singleton] at hb; subst hb; exact hvgt a ha⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact hdom p hp1
          · simp only [List.mem_singleton] at hp2; subst hp2; exact ⟨hvG, hc_lt⟩
        · intro p hp q hq hadj
          rcases List.mem_append.mp hp with hp1 | hp2 <;>
            rcases List.mem_append.mp hq with hq1 | hq2
          · exact hprop p hp1 q hq1 hadj
          · simp only [List.mem_singleton] at hq2; subst hq2
            rcases hcadj p hp1 with hno | hne
            · exact absurd hadj (by simp [hno])
            · exact hne
          · simp only [List.mem_singleton] at hp2; subst hp2
            have hadj' : G.adjN q.1 v = true := by rw [G.adjN_comm]; exact hadj
            rcases hcadj q hq1 with hno | hne
            · exact absurd hadj' (by simp [hno])
            · exact hne.symm
          · simp only [List.mem_singleton] at hp2 hq2; subst hp2; subst hq2
            have hloop : G.adjN v v = false := by
              simp [UGraphInstance.adjN, hvG, G.loopless]
            exact absurd hadj (by simp [hloop])
      · rintro ⟨⟨hpw, hdom, hprop⟩, hlen⟩
        have hne : h' ≠ [] := by intro h0; subst h0; simp at hlen
        have hsplit : h' = h'.dropLast ++ [h'.getLast hne] :=
          (List.dropLast_append_getLast hne).symm
        set h := h'.dropLast
        set vc := h'.getLast hne
        have hlen' : h.length = i := by
          have := congrArg List.length hsplit
          simp only [List.length_append, List.length_singleton] at this
          omega
        rw [hsplit] at hpw hdom hprop
        rcases List.pairwise_append.mp hpw with ⟨hpw_h, _, hgt_v⟩
        have hv_dom := hdom vc (by simp)
        refine ⟨h, (h2iff h).mpr ⟨⟨hpw_h, fun p hp ↦ hdom p (by simp [hp]),
          fun p hp q hq ↦ hprop p (by simp [hp]) q (by simp [hq])⟩, hlen'⟩,
          vc.1, ⟨hv_dom.1, fun p hp ↦ hgt_v p hp vc List.mem_cons_self⟩,
          vc.2, ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, fun p hp ↦ ?_⟩,
          by simpa using hsplit.symm⟩
        by_cases hadj : G.adjN p.1 vc.1 = true
        · exact Or.inr (hprop p (by simp [hp]) vc (by simp) hadj)
        · exact Or.inl (Bool.eq_false_iff.mpr hadj)

/-- When `P ≥ (3 G.n + 1)^{min k G.n}`, `initPartialCols G k P` contains exactly the valid
vertex-sorted partial proper `3`-colorings of size at most `min k G.n`. -/
theorem mem_initPartialCols_iff (G : UGraphInstance) {k P : ℕ}
    (hP : (3 * G.n + 1) ^ min k G.n ≤ P) (h : PartialCol) :
    h ∈ initPartialCols G k P ↔ IsValidPartialCol G h ∧ h.length ≤ min k G.n := by
  rw [mem_initPartialCols_iff_take]
  have hcard :
      (((extendPartialColsStep G P)^[min k G.n] ([], [[]])).1 ++
        ((extendPartialColsStep G P)^[min k G.n] ([], [[]])).2).length ≤ P := by
    rw [List.length_append]
    exact (extendPartialColsStep_card_le G P (min k G.n)).trans hP
  rw [List.take_of_length_le hcard, List.mem_append]
  rcases extendPartialColsStep_exact G hP (min k G.n) le_rfl with ⟨h1, h2⟩
  rw [h1, h2]
  constructor
  · rintro (⟨hv, hlt⟩ | ⟨hv, heq⟩) <;> exact ⟨hv, by omega⟩
  · rintro ⟨hv, hle⟩
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨hv, hlt⟩
    · exact Or.inr ⟨hv, heq⟩

private theorem pruneStrategyStep_fixed_of_le (G : UGraphInstance) (k : ℕ)
    (H₀ : List PartialCol) {P : ℕ} (hP : H₀.length ≤ P) :
    pruneStrategyStep G k ((pruneStrategyStep G k)^[P] H₀) =
      (pruneStrategyStep G k)^[P] H₀ := by
  have haux : ∀ m (H : List PartialCol), H.length ≤ m →
      pruneStrategyStep G k ((pruneStrategyStep G k)^[m] H) =
        (pruneStrategyStep G k)^[m] H := by
    intro m
    induction m with
    | zero =>
      intro H hH
      have hnil : H = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hH)
      subst hnil
      exact List.eq_nil_of_length_eq_zero
        (Nat.eq_zero_of_le_zero (pruneStrategyStep_sublist G k []).length_le)
    | succ m ih =>
      intro H hH
      by_cases hfix : pruneStrategyStep G k H = H
      · have hconst : ∀ j, (pruneStrategyStep G k)^[j] H = H := fun j ↦ by
          induction j with
          | zero => rfl
          | succ j ihj => rw [Function.iterate_succ_apply', ihj, hfix]
        rw [hconst, hfix]
      · have hsub : pruneStrategyStep G k H <+ H := pruneStrategyStep_sublist G k H
        have hlt : (pruneStrategyStep G k H).length < H.length := by
          have hle := hsub.length_le
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · exact hlt
          · exact absurd (List.Sublist.eq_of_length hsub heq) hfix
        rw [Function.iterate_succ_apply]
        exact ih (pruneStrategyStep G k H) (by omega)
  exact haux P H₀ hP

private theorem computeStrategy_mem_of_colorable (G : UGraphInstance) {k P : ℕ}
    (hP : (3 * G.n + 1) ^ min k G.n ≤ P) (f : Fin G.n → Fin 3)
    (hf : ∀ u v : Fin G.n, G.graph.Adj u v → f u ≠ f v) :
    ∀ i (S : Finset (Fin G.n)), S.card ≤ min k G.n →
      encodePartial G (fun v ↦ if v ∈ S then some (f v) else none) ∈
        (pruneStrategyStep G k)^[i] (initPartialCols G k P) := by
  intro i
  induction i with
  | zero =>
    intro S hS
    rw [Function.iterate_zero_apply, mem_initPartialCols_iff G hP]
    refine ⟨⟨pairwise_encodePartial G _, ?_, ?_⟩, ?_⟩
    · intro p hp
      rcases (mem_encodePartial G _ p).mp hp with ⟨h1, h2, _⟩
      exact ⟨h1, h2⟩
    · intro p hp q hq hadj
      rcases (mem_encodePartial G _ p).mp hp with ⟨hp1, hp2, hfp⟩
      rcases (mem_encodePartial G _ q).mp hq with ⟨hq1, hq2, hfq⟩
      have hG : G.graph.Adj ⟨p.1, hp1⟩ ⟨q.1, hq1⟩ := by
        simpa [UGraphInstance.adjN, hp1, hq1] using hadj
      by_cases hpS : (⟨p.1, hp1⟩ : Fin G.n) ∈ S
      · by_cases hqS : (⟨q.1, hq1⟩ : Fin G.n) ∈ S
        · simp only [hpS, hqS, ite_true, Option.some.injEq] at hfp hfq
          intro heq
          exact hf ⟨p.1, hp1⟩ ⟨q.1, hq1⟩ hG (hfp.trans ((Fin.ext heq).trans hfq.symm))
        · simp [hqS] at hfq
      · simp [hpS] at hfp
    · rw [length_encodePartial]
      have hdom : partialDom (fun v ↦ if v ∈ S then some (f v) else none) = S := by
        ext v; by_cases hv : v ∈ S <;> simp [mem_partialDom, hv]
      rw [hdom]
      exact hS
  | succ i ih =>
    intro S hS
    rw [Function.iterate_succ_apply']
    set H := (pruneStrategyStep G k)^[i] (initPartialCols G k P)
    set h := encodePartial G (fun v ↦ if v ∈ S then some (f v) else none)
    have hh : h ∈ H := ih S hS
    have hdom_len : h.length = S.card := by
      rw [length_encodePartial]
      have hdom : partialDom (fun v ↦ if v ∈ S then some (f v) else none) = S := by
        ext v; by_cases hv : v ∈ S <;> simp [mem_partialDom, hv]
      rw [hdom]
    rw [mem_pruneStrategyStep]
    refine ⟨hh, ?_, ?_⟩
    · intro p hp
      rcases (mem_encodePartial G _ p).mp hp with ⟨hvG, hc, hfp⟩
      have heq : eraseVertex h p.1 =
          encodePartial G (fun w ↦ if w ∈ S.erase ⟨p.1, hvG⟩ then some (f w) else none) := by
        refine eq_of_pairwise_lt_of_mem_iff
          (pairwise_eraseVertex (pairwise_encodePartial G _) _)
          (pairwise_encodePartial G _) fun q ↦ ?_
        rw [mem_eraseVertex, mem_encodePartial, mem_encodePartial]
        constructor
        · rintro ⟨⟨hq1, hq2, hfq⟩, hne⟩
          refine ⟨hq1, hq2, ?_⟩
          have hneF : (⟨q.1, hq1⟩ : Fin G.n) ≠ ⟨p.1, hvG⟩ := fun h0 ↦ hne (congrArg Fin.val h0)
          by_cases hqS : (⟨q.1, hq1⟩ : Fin G.n) ∈ S
          · simpa [Finset.mem_erase, hneF, hqS] using hfq
          · simp [hqS] at hfq
        · rintro ⟨hq1, hq2, hfq⟩
          by_cases hqE : (⟨q.1, hq1⟩ : Fin G.n) ∈ S.erase ⟨p.1, hvG⟩
          · rcases Finset.mem_erase.mp hqE with ⟨hneF, hqS⟩
            refine ⟨⟨hq1, hq2, by simpa [hqS, hqE] using hfq⟩,
              fun h0 ↦ hneF (Fin.ext h0)⟩
          · simp [hqE] at hfq
      rw [heq]
      exact ih (S.erase ⟨p.1, hvG⟩) ((Finset.card_erase_le).trans hS)
    · by_cases hlen : min k G.n ≤ h.length
      · exact Or.inl hlen
      · right
        intro v hvG
        by_cases hvS : (⟨v, hvG⟩ : Fin G.n) ∈ S
        · left
          rw [inDom_eq_true_iff]
          refine ⟨(v, (f ⟨v, hvG⟩).1), ?_, rfl⟩
          exact (mem_encodePartial G _ _).mpr ⟨hvG, (f ⟨v, hvG⟩).2, by simp [hvS]⟩
        · right
          refine ⟨(f ⟨v, hvG⟩).1, ?_, ?_⟩
          · have hlt := (f ⟨v, hvG⟩).2
            simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          · have hnot : ∀ p ∈ h, p.1 ≠ v := fun p hp h0 ↦ by
              rcases (mem_encodePartial G _ p).mp hp with ⟨hp1, _, hfp⟩
              have hEq : (⟨p.1, hp1⟩ : Fin G.n) = ⟨v, hvG⟩ := Fin.ext h0
              rw [hEq] at hfp
              simp [hvS] at hfp
            have heq : insertSorted h (v, (f ⟨v, hvG⟩).1) =
                encodePartial G (fun w ↦
                  if w ∈ insert ⟨v, hvG⟩ S then some (f w) else none) := by
              refine eq_of_pairwise_lt_of_mem_iff
                (pairwise_insertSorted (pairwise_encodePartial G _) _)
                (pairwise_encodePartial G _) fun q ↦ ?_
              rw [mem_insertSorted_of_notMem hnot, mem_encodePartial, mem_encodePartial]
              constructor
              · rintro (rfl | ⟨hq1, hq2, hfq⟩)
                · exact ⟨hvG, (f ⟨v, hvG⟩).2, by simp⟩
                · by_cases hqS : (⟨q.1, hq1⟩ : Fin G.n) ∈ S
                  · exact ⟨hq1, hq2, by simpa [hqS] using hfq⟩
                  · simp [hqS] at hfq
              · rintro ⟨hq1, hq2, hfq⟩
                by_cases hqv : (⟨q.1, hq1⟩ : Fin G.n) = ⟨v, hvG⟩
                · left
                  simp only [hqv, Finset.mem_insert_self, ite_true, Option.some.injEq] at hfq
                  exact Prod.ext (congrArg Fin.val hqv) (congrArg Fin.val hfq.symm)
                · right
                  have hqmem : (⟨q.1, hq1⟩ : Fin G.n) ∈ S := by
                    by_contra hqS
                    have : (⟨q.1, hq1⟩ : Fin G.n) ∉ insert ⟨v, hvG⟩ S := by
                      simp [hqv, hqS]
                    simp [this] at hfq
                  exact ⟨hq1, hq2, by simpa [hqv, hqmem] using hfq⟩
            rw [heq]
            have hcard_ins : (insert ⟨v, hvG⟩ S).card ≤ min k G.n := by
              rw [Finset.card_insert_of_notMem hvS]; omega
            exact ih (insert ⟨v, hvG⟩ S) hcard_ins

/-- Whenever `G.graph` is `3`-colorable and `P ≥ (3 G.n + 1)^{min k G.n}`, `computeStrategy G k P`
decodes to a valid `k`-strategy `IsKStrategy G K_3 k`. -/
theorem computeStrategy_isKStrategy (G : UGraphInstance) {k P : ℕ}
    (hP : (3 * G.n + 1) ^ min k G.n ≤ P)
    (hcol : HasHom (RelStructure.ofSimpleGraph G.graph) (completeGraphStruct 3)) :
    let H := computeStrategy G k P
    (∀ h ∈ H, IsValidPartialCol G h ∧ h.length ≤ min k G.n) ∧
    IsKStrategy (RelStructure.ofSimpleGraph G.graph) (completeGraphStruct 3) k
      {f | ∃ h ∈ H, decodePartial G h = f} := by
  classical
  rcases hcol with ⟨f⟩
  have hf : ∀ u v : Fin G.n, G.graph.Adj u v → f u ≠ f v := fun u v huv ↦ by
    have hrel := f.map_rel () ![u, v] huv
    rw [mem_completeGraphStruct_rel] at hrel
    change f.toFun u ≠ f.toFun v
    simpa only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hrel
  set H := computeStrategy G k P with hH_def
  have hsub : H <+ initPartialCols G k P := iterate_pruneStrategyStep_sublist G k _ P
  have hvalid : ∀ h ∈ H, IsValidPartialCol G h ∧ h.length ≤ min k G.n := fun h hh ↦
    (mem_initPartialCols_iff G hP h).mp (hsub.subset hh)
  have hfix : pruneStrategyStep G k H = H :=
    pruneStrategyStep_fixed_of_le G k (initPartialCols G k P) (List.length_take_le _ _)
  have hempty : [] ∈ H := by
    have h0 := computeStrategy_mem_of_colorable G hP f hf P ∅ (by simp)
    have hnil : encodePartial G (fun v ↦ if v ∈ (∅ : Finset (Fin G.n)) then some (f v) else none) =
        [] := by
      refine eq_of_pairwise_lt_of_mem_iff (pairwise_encodePartial G _) (by simp) fun p ↦ ?_
      rw [mem_encodePartial]; simp
    rwa [hnil] at h0
  refine ⟨hvalid, ?_, ?_, ?_, ?_⟩
  · exact ⟨decodePartial G [], [], hempty, rfl⟩
  · rintro _ ⟨h, hh, rfl⟩ ⟨⟩ e s he hes
    have hvh := (hvalid h hh).1
    have h0 : ((e 0).1, (s 0).1) ∈ h := (decodePartial_eq_some_iff hvh (e 0) (s 0)).mp (hes 0)
    have h1 : ((e 1).1, (s 1).1) ∈ h := (decodePartial_eq_some_iff hvh (e 1) (s 1)).mp (hes 1)
    have hadj : G.adjN (e 0).1 (e 1).1 = true := by
      simpa [UGraphInstance.adjN, (e 0).2, (e 1).2] using he
    rw [mem_completeGraphStruct_rel]
    intro heq
    exact hvh.2.2 _ h0 _ h1 hadj (congrArg Fin.val heq)
  · -- Restriction closure for arbitrary `X : Set (Fin G.n)` by removing vertices outside `X`.
    rintro _ ⟨h, hh, rfl⟩ X
    have hdrop1 : ∀ (h' : PartialCol), h' ∈ H → ∀ v : Fin G.n,
        ∃ h'' ∈ H, decodePartial G h'' =
          restrictPartial (decodePartial G h') ({v}ᶜ : Set (Fin G.n)) := by
      intro h' hh' v
      by_cases hv : v ∈ partialDom (decodePartial G h')
      · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (mem_partialDom.mp hv)
        have hvh' := (hvalid h' hh').1
        have hp_mem : (v.1, c.1) ∈ h' := (decodePartial_eq_some_iff hvh' v c).mp hc
        have hfilt := mem_pruneStrategyStep.mp (hfix ▸ hh')
        have herase_mem : eraseVertex h' v.1 ∈ H := hfilt.2.1 (v.1, c.1) hp_mem
        have hvh'' := (hvalid _ herase_mem).1
        refine ⟨eraseVertex h' v.1, herase_mem, ?_⟩
        funext w
        by_cases hwv : w = v
        · subst hwv
          rw [restrictPartial_of_notMem _ (by simp)]
          cases hd : decodePartial G (eraseVertex h' w.1) w with
          | none => rfl
          | some c' =>
            exact absurd rfl (mem_eraseVertex.mp ((decodePartial_eq_some_iff hvh'' w c').mp hd)).2
        · rw [restrictPartial_of_mem _ (by simp [hwv])]
          cases hdw : decodePartial G h' w with
          | none =>
            cases hd : decodePartial G (eraseVertex h' v.1) w with
            | none => rfl
            | some c' =>
              have hm := (mem_eraseVertex.mp ((decodePartial_eq_some_iff hvh'' w c').mp hd)).1
              have hwc := (decodePartial_eq_some_iff hvh' w c').mpr hm
              rw [hdw] at hwc; cases hwc
          | some c' =>
            exact (decodePartial_eq_some_iff hvh'' w c').mpr
              (mem_eraseVertex.mpr ⟨(decodePartial_eq_some_iff hvh' w c').mp hdw,
                fun h0 ↦ hwv (Fin.ext h0)⟩)
      · refine ⟨h', hh', ?_⟩
        funext w
        by_cases hwv : w = v
        · subst hwv
          rw [restrictPartial_of_notMem _ (by simp)]
          exact Option.not_isSome_iff_eq_none.mp (mt mem_partialDom.mpr hv)
        · rw [restrictPartial_of_mem _ (by simp [hwv])]
    have hind : ∀ (D : Finset (Fin G.n)) (h' : PartialCol), h' ∈ H →
        ∃ h'' ∈ H, decodePartial G h'' =
          restrictPartial (decodePartial G h') ((↑D : Set (Fin G.n))ᶜ) := by
      intro D
      induction D using Finset.induction_on with
      | empty =>
        intro h' hh'
        refine ⟨h', hh', ?_⟩
        funext w; rw [restrictPartial_of_mem _ (by simp)]
      | @insert v D _ ihD =>
        intro h' hh'
        obtain ⟨h1, hh1, heq1⟩ := ihD h' hh'
        obtain ⟨h2, hh2, heq2⟩ := hdrop1 h1 hh1 v
        refine ⟨h2, hh2, ?_⟩
        rw [heq2, heq1]
        funext w
        by_cases hwv : w = v
        · subst hwv
          rw [restrictPartial_of_notMem _ (by simp), restrictPartial_of_notMem _ (by simp)]
        · by_cases hwD : w ∈ D
          · rw [restrictPartial_of_mem _ (by simp [hwv]),
            restrictPartial_of_notMem _ (by simp [hwD]),
              restrictPartial_of_notMem _ (by simp [hwD])]
          · rw [restrictPartial_of_mem _ (by simp [hwv]), restrictPartial_of_mem _ (by simp [hwD]),
              restrictPartial_of_mem _ (by simp [hwv, hwD])]
    let D : Finset (Fin G.n) := Finset.univ.filter fun w ↦ w ∉ X
    obtain ⟨h'', hh'', heq''⟩ := hind D h hh
    refine ⟨h'', hh'', ?_⟩
    rw [heq'']
    funext w
    by_cases hwX : w ∈ X
    · rw [restrictPartial_of_mem _ (by simp [D, hwX]), restrictPartial_of_mem _ hwX]
    · rw [restrictPartial_of_notMem _ (by simp [D, hwX]), restrictPartial_of_notMem _ hwX]
  · -- Single-vertex extension closure: `updatePartial (decodePartial G h) v c ∈ S_H`.
    rintro _ ⟨h, hh, rfl⟩ hlt v hnone
    have hvh := (hvalid h hh).1
    have hv : v ∉ partialDom (decodePartial G h) := by simp [mem_partialDom, hnone]
    have hcard_lt_n : (partialDom (decodePartial G h)).card < G.n := by
      have hss : partialDom (decodePartial G h) ⊂ Finset.univ :=
        Finset.ssubset_univ_iff.mpr fun heq ↦ hv (heq ▸ Finset.mem_univ v)
      simpa using Finset.card_lt_card hss
    have hlen_eq : h.length = (partialDom (decodePartial G h)).card := by
      rw [← length_encodePartial G (decodePartial G h), encode_decodePartial hvh]
    have hnot_ge : ¬ min k G.n ≤ h.length := by omega
    have hfilt := mem_pruneStrategyStep.mp (hfix ▸ hh)
    have hext := hfilt.2.2.resolve_left hnot_ge v.1 v.2
    have hnot_v : ∀ p ∈ h, p.1 ≠ v.1 := fun p hp h0 ↦ by
      have hp2 := (hvh.2.1 p hp).2
      have hpv : (v.1, p.2) ∈ h := (Prod.ext h0 rfl : p = (v.1, p.2)) ▸ hp
      have hsome := (decodePartial_eq_some_iff hvh v ⟨p.2, hp2⟩).mpr hpv
      rw [hnone] at hsome; cases hsome
    have hnotDom : inDom h v.1 = false := inDom_eq_false_iff.mpr hnot_v
    rcases hext.resolve_left (by simp [hnotDom]) with ⟨c, hc3, hins_mem⟩
    have hvh' := (hvalid _ hins_mem).1
    have hc_lt : c < 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc3; omega
    refine ⟨⟨c, hc_lt⟩, insertSorted h (v.1, c), hins_mem, ?_⟩
    funext w
    by_cases hwv : w = v
    · subst hwv
      rw [updatePartial_self]
      exact (decodePartial_eq_some_iff hvh' w ⟨c, hc_lt⟩).mpr
        ((mem_insertSorted_of_notMem hnot_v).mpr (Or.inl rfl))
    · rw [updatePartial_of_ne _ hwv]
      cases hdw : decodePartial G h w with
      | none =>
        cases hd : decodePartial G (insertSorted h (v.1, c)) w with
        | none => rfl
        | some a =>
          rcases (mem_insertSorted_of_notMem hnot_v).mp
              ((decodePartial_eq_some_iff hvh' w a).mp hd) with heq | hmem
          · exact absurd (Fin.ext (congrArg Prod.fst heq)) hwv
          · have hsome := (decodePartial_eq_some_iff hvh w a).mpr hmem
            rw [hdw] at hsome; cases hsome
      | some a =>
        exact (decodePartial_eq_some_iff hvh' w a).mpr
          ((mem_insertSorted_of_notMem hnot_v).mpr
            (Or.inr ((decodePartial_eq_some_iff hvh w a).mp hdw)))

/-! ### Candidate A Soundness: Majority Extension + 2-SAT Witness -/

/-- Majority width-3 extension from a *given* partial coloring `hS` belonging to a `k`-strategy
`S_H` (`|dom(hS)| + 3 ≤ k`): extends `hS` to a proper `3`-coloring of `N ⊆ Fin G.n` respecting the
forbidden colors of neighbors in `dom(hS)`. -/
theorem exists_list2Coloring_extension (G : UGraphInstance) {k : ℕ}
    {S_H : Set (Fin G.n → Option (Fin 3))}
    (hH : IsKStrategy (RelStructure.ofSimpleGraph G.graph) (completeGraphStruct 3) k S_H)
    {hS : Fin G.n → Option (Fin 3)} (hhS : hS ∈ S_H)
    (hSk : (partialDom hS).card + 3 ≤ k)
    (N : Finset (Fin G.n))
    (hdisj : Disjoint (partialDom hS) N)
    (hnb : ∀ v ∈ N, ∃ u ∈ partialDom hS, G.graph.Adj u v) :
    ∃ g : N → Fin 3,
      (∀ (v : N) (u : Fin G.n) (c : Fin 3), hS u = some c → G.graph.Adj u v.1 → g v ≠ c) ∧
      (∀ u v : N, G.graph.Adj u.1 v.1 → g u ≠ g v) := by
  classical
  let S := partialDom hS
  let L : N → Finset (Fin 3) := fun v ↦
    Finset.univ.filter fun c : Fin 3 ↦ ∀ (u : Fin G.n) (c₀ : Fin 3),
      hS u = some c₀ → G.graph.Adj u v.1 → c ≠ c₀
  have hLcard : ∀ v : N, (L v).card ≤ 2 := fun v ↦ by
    obtain ⟨u, huS, huv⟩ := hnb v.1 v.2
    obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp (mem_partialDom.mp huS)
    have hnot : c₀ ∉ L v := by
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
      exact ⟨u, c₀, hc₀, huv, fun h ↦ h rfl⟩
    have hsub : L v ⊆ (Finset.univ : Finset (Fin 3)).erase c₀ :=
      fun c hc ↦ Finset.mem_erase.mpr ⟨fun h ↦ hnot (h ▸ hc), Finset.mem_univ c⟩
    calc
      (L v).card ≤ ((Finset.univ : Finset (Fin 3)).erase c₀).card := Finset.card_le_card hsub
      _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
  let σL : RelSignature := { Sym := N × N, fintypeSym := inferInstance, arity := fun _ ↦ 2 }
  let A : RelStructure σL N := { rel := fun p ↦ {![p.1, p.2]} }
  let B : RelStructure σL (Fin 3) :=
    { rel := fun p ↦ {t : Fin 2 → Fin 3 | t 0 ∈ L p.1 ∧ t 1 ∈ L p.2 ∧
        (G.graph.Adj p.1.1 p.2.1 → t 0 ≠ t 1)} }
  let φ : (Fin 3 → Fin 3) → Fin 3 := fun a ↦ if a 0 = a 1 then a 0 else a 2
  have hmaj : IsMajority φ := fun x y ↦ by
    refine ⟨?_, ?_, ?_⟩
    · simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one]; split_ifs with h <;> simp [h]
    · simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one]; split_ifs with h <;> simp [h]
    · simp [φ]
  have hpol : IsPCSPPolymorphism B B φ := by
    intro ⟨u, v⟩ a ha
    have hmem_L : ∀ (w : N) (x : Fin 3 → Fin 3), (∀ j, x j ∈ L w) → φ x ∈ L w := fun w x hx ↦ by
      dsimp only [φ]
      split_ifs
      · exact hx 0
      · exact hx 2
    refine ⟨hmem_L u _ (fun j ↦ (ha j).1), hmem_L v _ (fun j ↦ (ha j).2.1), fun huv heq ↦ ?_⟩
    have htwice : ∀ (w : N) (x : Fin 3 → Fin 3), (∀ j, x j ∈ L w) →
        2 ≤ (Finset.univ.filter fun j : Fin 3 ↦ x j = φ x).card := fun w x hx ↦ by
      have hdup : x 0 = x 1 ∨ x 0 = x 2 ∨ x 1 = x 2 := by
        by_contra hno
        push Not at hno
        have h3 : ({x 0, x 1, x 2} : Finset (Fin 3)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hno.2.2]
          simp [hno.1, hno.2.1]
        have hsub : ({x 0, x 1, x 2} : Finset (Fin 3)) ⊆ L w := by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> exact hx _
        have hle := (Finset.card_le_card hsub).trans (hLcard w)
        omega
      by_cases h01 : x 0 = x 1
      · have hval : φ x = x 0 := by simp [φ, h01]
        have hsub : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ.filter fun j ↦ x j = φ x := by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [hval, h01]
        exact (by decide : 2 ≤ ({0, 1} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
      · have hval : φ x = x 2 := by simp [φ, h01]
        rcases hdup with h | h02 | h12
        · exact False.elim (h01 h)
        · have hsub : ({0, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter fun j ↦ x j = φ x := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> simp [hval, h02]
          exact (by decide : 2 ≤ ({0, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
        · have hsub : ({1, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter fun j ↦ x j = φ x := by
            intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> simp [hval, h12]
          exact (by decide : 2 ≤ ({1, 2} : Finset (Fin 3)).card).trans (Finset.card_le_card hsub)
    let J0 := Finset.univ.filter fun j : Fin 3 ↦ a j 0 = φ (fun j ↦ a j 0)
    let J1 := Finset.univ.filter fun j : Fin 3 ↦ a j 1 = φ (fun j ↦ a j 1)
    have h0 : 2 ≤ J0.card := htwice u (fun j ↦ a j 0) (fun j ↦ (ha j).1)
    have h1 : 2 ≤ J1.card := htwice v (fun j ↦ a j 1) (fun j ↦ (ha j).2.1)
    have hinter : (J0 ∩ J1).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hu := Finset.card_union_add_card_inter J0 J1
      have hle3 : (J0 ∪ J1).card ≤ 3 := by
        simpa using Finset.card_le_card (Finset.subset_univ (J0 ∪ J1))
      omega
    obtain ⟨j, hj⟩ := hinter
    have hj0 : a j 0 = φ (fun l ↦ a l 0) := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
    have hj1 : a j 1 = φ (fun l ↦ a l 1) := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
    exact (ha j).2.2 huv (hj0.trans (heq.trans hj1.symm))
  let lift : (N → Option (Fin 3)) → (Fin G.n → Option (Fin 3)) := fun f x ↦
    if x ∈ S then hS x
    else if hxN : x ∈ N then f ⟨x, hxN⟩
    else none
  have hdom_lift : ∀ f : N → Option (Fin 3),
      (partialDom (lift f)).card = S.card + (partialDom f).card := fun f ↦ by
    have hset : partialDom (lift f) = S ∪ (partialDom f).image Subtype.val := by
      ext x
      simp only [mem_partialDom, lift, Finset.mem_union, Finset.mem_image]
      by_cases hxS : x ∈ S
      · simp [hxS, mem_partialDom.mp hxS]
      · by_cases hxN : x ∈ N
        · simp only [hxS, hxN, ite_false, dite_true, false_or]
          exact ⟨fun h ↦ ⟨⟨x, hxN⟩, h, rfl⟩, fun ⟨⟨y, hy⟩, h, hyx⟩ ↦ by subst hyx; exact h⟩
        · simp only [hxS, hxN, ite_false, dite_false, Option.isSome_none, false_or,
            Bool.false_eq_true, false_iff, not_exists]
          rintro ⟨y, hy⟩ ⟨_, hyx⟩
          exact hxN (hyx ▸ hy)
    have hdisj' : Disjoint S ((partialDom f).image Subtype.val) :=
      Finset.disjoint_left.mpr fun x hxS hxIm ↦ by
        rcases Finset.mem_image.mp hxIm with ⟨y, _, rfl⟩
        exact Finset.disjoint_left.mp hdisj hxS y.2
    rw [hset, Finset.card_union_of_disjoint hdisj',
      Finset.card_image_of_injective _ Subtype.val_injective]
  have hAcons : KConsistent A B 3 := by
    refine ⟨{f : N → Option (Fin 3) | lift f ∈ S_H}, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun _ ↦ none, ?_⟩
      change lift (fun _ ↦ none) ∈ S_H
      have heq : lift (fun _ ↦ none) = hS := by
        funext x
        dsimp only [lift]
        split_ifs with hxS hxN
        · rfl
        · exact (Option.not_isSome_iff_eq_none.mp (mt mem_partialDom.mpr hxS)).symm
        · exact (Option.not_isSome_iff_eq_none.mp (mt mem_partialDom.mpr hxS)).symm
      rw [heq]
      exact hhS
    · intro f hf ⟨u, v⟩ e s he hes
      simp only [A, Set.mem_singleton_iff] at he
      subst he
      have huS : u.1 ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj h u.2
      have hvS : v.1 ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj h v.2
      have hfu : lift f u.1 = some (s 0) := by simpa [lift, huS, u.2] using hes 0
      have hfv : lift f v.1 = some (s 1) := by simpa [lift, hvS, v.2] using hes 1
      have hmemL : ∀ (w : N) (c : Fin 3), lift f w.1 = some c → c ∈ L w := fun w c hfw ↦ by
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        intro x c₀ hx hxw
        have hxS : x ∈ S := mem_partialDom.mpr (by simp [hx])
        have hfx : lift f x = some c₀ := by simp [lift, hxS, hx]
        have hrel := hH.isPartialHom (lift f) hf () ![x, w.1] ![c₀, c] hxw fun i ↦ by
          fin_cases i
          · exact hfx
          · exact hfw
        rw [mem_completeGraphStruct_rel] at hrel
        exact hrel.symm
      refine ⟨hmemL u (s 0) hfu, hmemL v (s 1) hfv, fun huv ↦ ?_⟩
      have hrel := hH.isPartialHom (lift f) hf () ![u.1, v.1] s huv fun i ↦ by
        fin_cases i
        · exact hfu
        · exact hfv
      rwa [mem_completeGraphStruct_rel] at hrel
    · intro f hf X
      have heq : lift (restrictPartial f X) =
          restrictPartial (lift f) ((↑S : Set (Fin G.n)) ∪ Subtype.val '' X) := by
        funext x
        by_cases hxS : x ∈ S
        · rw [restrictPartial_of_mem _ (Set.mem_union_left _ (Finset.mem_coe.mpr hxS))]
          simp [lift, hxS]
        · by_cases hxN : x ∈ N
          · by_cases hxX : (⟨x, hxN⟩ : N) ∈ X
            · have hmem : x ∈ (↑S : Set (Fin G.n)) ∪ Subtype.val '' X :=
                Set.mem_union_right _ ⟨⟨x, hxN⟩, hxX, rfl⟩
              rw [restrictPartial_of_mem _ hmem]
              simp only [lift, hxS, hxN, ite_false, dite_true, restrictPartial_of_mem _ hxX]
            · have hnot : x ∉ (↑S : Set (Fin G.n)) ∪ Subtype.val '' X := by
                rintro (h1 | ⟨⟨y, hyN⟩, hyX, rfl⟩)
                · exact hxS (Finset.mem_coe.mp h1)
                · exact hxX hyX
              rw [restrictPartial_of_notMem _ hnot]
              simp only [lift, hxS, hxN, ite_false, dite_true, restrictPartial_of_notMem _ hxX]
          · by_cases hmem : x ∈ (↑S : Set (Fin G.n)) ∪ Subtype.val '' X
            · rw [restrictPartial_of_mem _ hmem]; simp [lift, hxS, hxN]
            · rw [restrictPartial_of_notMem _ hmem]; simp [lift, hxS, hxN]
      rw [Set.mem_ofPred_eq, heq]
      exact hH.restrict_mem (lift f) hf _
    · intro f hf hlt u hu
      have hlt_k : (partialDom (lift f)).card < k := by rw [hdom_lift]; dsimp only [S]; omega
      have huS : u.1 ∉ S := fun h ↦ Finset.disjoint_left.mp hdisj h u.2
      have hnone : lift f u.1 = none := by simp [lift, huS, hu]
      obtain ⟨c, hc⟩ := hH.extend_mem (lift f) hf hlt_k u.1 hnone
      refine ⟨c, ?_⟩
      have heq : lift (updatePartial f u c) = updatePartial (lift f) u.1 c := by
        ext x
        by_cases hxu : x = u.1
        · subst hxu; simp [lift, huS]
        · rw [updatePartial_of_ne _ hxu]
          simp only [lift]
          by_cases hxS : x ∈ S
          · simp [hxS]
          · simp only [hxS, ite_false]
            by_cases hxN : x ∈ N
            · have hne : (⟨x, hxN⟩ : N) ≠ u := fun h ↦ hxu (congrArg Subtype.val h)
              simp [hxN, updatePartial_of_ne f hne]
            · simp [hxN]
      rw [Set.mem_ofPred_eq, heq]
      exact hc
  obtain ⟨gN⟩ :=
    (hasWidth_three_of_majority B (fun _ ↦ le_rfl) φ hmaj hpol).hasHom_of_fintype A hAcons
  refine ⟨fun v ↦ gN v, ?_, ?_⟩
  · intro v u c hSu huv
    have hrel := gN.map_rel (v, v) ![v, v] (by simp [A])
    simp only [B] at hrel
    exact (Finset.mem_filter.mp hrel.1).2 u c hSu huv
  · intro u v huv
    have hrel := gN.map_rel (u, v) ![u, v] (by simp [A])
    simp only [B] at hrel
    exact hrel.2.2 huv

/-- Soundness and exact size of Candidate A (`colorClosedNbhd G Y h`) via `TwoSAT.assignment`. -/
theorem colorClosedNbhd_sound (G : UGraphInstance) {k P : ℕ}
    (hP : (3 * G.n + 1) ^ min k G.n ≤ P)
    (hcol : HasHom (RelStructure.ofSimpleGraph G.graph) (completeGraphStruct 3))
    {Y : List ℕ} (hYsub : Y <+ List.range G.n)
    {h : PartialCol} (hh : h ∈ computeStrategy G k P)
    (hhY : ∀ p ∈ h, p.1 ∈ Y) (hhk : h.length + 3 ≤ k) :
    IsProperPart G Y (colorClosedNbhd G Y h) ∧
    (colorClosedNbhd G Y h).length = (closedNbhd G Y h).length := by
  rcases computeStrategy_isKStrategy G hP hcol with ⟨hvalid, hstrat⟩
  have hvh := (hvalid h hh).1
  set N := openNbhd G Y h with hN_def
  set φ := list2ColorCNF G h N with hφ_def
  have hYnodup : Y.Nodup := hYsub.nodup List.nodup_range
  have hYlt : ∀ v ∈ Y, v < G.n := fun v hv ↦ List.mem_range.mp (hYsub.subset hv)
  have hNsubY : N <+ Y := List.filter_sublist
  have hNnodup : N.Nodup := hNsubY.nodup hYnodup
  let N_fin : Finset (Fin G.n) := Finset.univ.filter fun v : Fin G.n ↦ v.1 ∈ N
  have hdomS : partialDom (decodePartial G h) =
      Finset.univ.filter fun v : Fin G.n ↦ inDom h v.1 = true := by
    ext v
    simp only [mem_partialDom, Finset.mem_filter, Finset.mem_univ, true_and,
      Option.isSome_iff_exists, inDom_eq_true_iff]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨(v.1, c.1), (decodePartial_eq_some_iff hvh v c).mp hc, rfl⟩
    · rintro ⟨p, hpmem, hp1⟩
      have hp2 := (hvh.2.1 p hpmem).2
      have hpv : (v.1, p.2) ∈ h := (Prod.ext hp1 rfl : p = (v.1, p.2)) ▸ hpmem
      exact ⟨⟨p.2, hp2⟩, (decodePartial_eq_some_iff hvh v ⟨p.2, hp2⟩).mpr hpv⟩
  have hdisj : Disjoint (partialDom (decodePartial G h)) N_fin := by
    rw [hdomS]
    refine Finset.disjoint_left.mpr fun v hvS hvN ↦ ?_
    have h1 := (Finset.mem_filter.mp hvS).2
    have h2 := (List.mem_filter.mp (Finset.mem_filter.mp hvN).2).2
    simp [h1] at h2
  have hnb : ∀ v ∈ N_fin, ∃ u ∈ partialDom (decodePartial G h), G.graph.Adj u v := by
    intro v hv
    have hvN := (List.mem_filter.mp (Finset.mem_filter.mp hv).2).2
    simp only [Bool.and_eq_true, List.any_eq_true] at hvN
    rcases hvN.2 with ⟨p, hpmem, hadj⟩
    have ⟨hp1, hp2⟩ := hvh.2.1 p hpmem
    refine ⟨⟨p.1, hp1⟩, ?_, ?_⟩
    · have hsome := (decodePartial_eq_some_iff hvh ⟨p.1, hp1⟩ ⟨p.2, hp2⟩).mpr hpmem
      exact mem_partialDom.mpr (by simp [hsome])
    · simpa [UGraphInstance.adjN, hp1, v.2] using hadj
  have hScard : (partialDom (decodePartial G h)).card + 3 ≤ k := by
    rw [← length_encodePartial G (decodePartial G h), encode_decodePartial hvh]
    exact hhk
  obtain ⟨gN, hgN_forbid, hgN_adj⟩ :=
    exists_list2Coloring_extension G hstrat ⟨h, hh, rfl⟩ hScard N_fin hdisj hnb
  have hall_props : ∀ v (hv : v ∈ N),
      (allowedColors G h v).length ≤ 2 ∧
      (gN ⟨⟨v, hYlt v (hNsubY.subset hv)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).1 ∈ allowedColors G h v := by
    intro v hv
    have hvG := hYlt v (hNsubY.subset hv)
    have hvN := (List.mem_filter.mp hv).2
    simp only [Bool.and_eq_true, List.any_eq_true] at hvN
    rcases hvN.2 with ⟨p₀, hp₀mem, hp₀adj⟩
    have hp₀2 := (hvh.2.1 p₀ hp₀mem).2
    have hforb : p₀.2 ∉ allowedColors G h v := by
      rw [mem_allowedColors]
      rintro ⟨_, hall⟩
      exact hall p₀ hp₀mem hp₀adj rfl
    have hlen_le2 : (allowedColors G h v).length ≤ 2 := by
      have hp₀in : p₀.2 ∈ ([0, 1, 2] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hlt3 : (allowedColors G h v).length < ([0, 1, 2] : List ℕ).length := by
        refine List.length_filter_lt_length_iff_exists.mpr ⟨p₀.2, hp₀in, ?_⟩
        intro htrue
        exact hforb (List.mem_filter.mpr ⟨hp₀in, htrue⟩)
      simpa using Nat.lt_succ_iff.mp hlt3
    let v' : N_fin := ⟨⟨v, hvG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hgmem : (gN v').1 ∈ allowedColors G h v := by
      rw [mem_allowedColors]
      refine ⟨by have := (gN v').2; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega,
        fun p hpmem hadj ↦ ?_⟩
      have ⟨hp1, hp2⟩ := hvh.2.1 p hpmem
      have hS : decodePartial G h ⟨p.1, hp1⟩ = some ⟨p.2, hp2⟩ :=
        (decodePartial_eq_some_iff hvh ⟨p.1, hp1⟩ ⟨p.2, hp2⟩).mpr hpmem
      have hG : G.graph.Adj ⟨p.1, hp1⟩ v'.1 := by
        simpa [UGraphInstance.adjN, hp1, hvG, v'] using hadj
      have hne := hgN_forbid v' ⟨p.1, hp1⟩ ⟨p.2, hp2⟩ hS hG
      exact fun heq ↦ hne (Fin.ext heq.symm)
    exact ⟨hlen_le2, hgmem⟩
  have hwidth : ∀ c ∈ φ, c.length ≤ 2 := by
    intro c hc
    rw [hφ_def, mem_list2ColorCNF] at hc
    rcases hc with ⟨_, _, _, _, _, _, _, _, rfl⟩
    simp
  have hsat : φ.Satisfiable := by
    let σ : ℕ → Bool := fun v ↦
      if hv : v ∈ N then
        decide ((gN ⟨⟨v, hYlt v (hNsubY.subset hv)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).1 ≠ (allowedColors G h v).headD 0)
      else
        false
    have hopt_eq : ∀ v (hv : v ∈ N),
        optColor G h v (σ v) =
          (gN ⟨⟨v, hYlt v (hNsubY.subset hv)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).1 := by
      intro v hv
      rcases hall_props v hv with ⟨hlen2, hgmem⟩
      set c := (gN ⟨⟨v, hYlt v (hNsubY.subset hv)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).1 with hc_def
      rw [optColor_eq]
      dsimp only [σ]
      simp only [hv, dite_true, ← hc_def]
      rcases hL : allowedColors G h v with _ | ⟨a, _ | ⟨b, _ | ⟨d, ds⟩⟩⟩
      · rw [hL] at hgmem; simp at hgmem
      · rw [hL] at hgmem
        have hca : c = a := List.mem_singleton.mp hgmem
        simp [hca]
      · rw [hL] at hgmem
        rcases List.mem_cons.mp hgmem with rfl | hb
        · simp
        · have hcb : c = b := List.mem_singleton.mp hb
          by_cases hca : c = a
          · simp [hca]
          · have hba : b ≠ a := hcb ▸ hca
            simp [hcb, hba]
      · rw [hL] at hlen2; simp at hlen2
    refine ⟨σ, (CNF.eval_eq_true_iff σ φ).mpr fun c hc ↦ ?_⟩
    rw [hφ_def, mem_list2ColorCNF] at hc
    rcases hc with ⟨u, hu, v, hv, huv, b₁, b₂, hcol_eq', rfl⟩
    rw [Clause.eval_eq_true_iff]
    by_cases h1 : σ u = !b₁
    · exact ⟨(u, !b₁), List.mem_cons_self, by simp [h1]⟩
    · have hσu : σ u = b₁ := by cases hsu : σ u <;> cases b₁ <;> simp_all
      by_cases h2 : σ v = !b₂
      · exact ⟨(v, !b₂), List.mem_cons_of_mem _ List.mem_cons_self, by simp [h2]⟩
      · have hσv : σ v = b₂ := by cases hsv : σ v <;> cases b₂ <;> simp_all
        exfalso
        have huG := hYlt u (hNsubY.subset hu)
        have hvG := hYlt v (hNsubY.subset hv)
        have hG : G.graph.Adj ⟨u, huG⟩ ⟨v, hvG⟩ := by
          simpa [UGraphInstance.adjN, huG, hvG] using huv
        have heq_g : (gN ⟨⟨u, huG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩).1 =
            (gN ⟨⟨v, hvG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).1 := by
          rw [← hopt_eq u hu, ← hopt_eq v hv, hσu, hσv, hcol_eq']
        exact hgN_adj _ _ hG (Fin.ext heq_g)
  have hτ_sat : φ.eval (TwoSAT.assignment φ) = true :=
    TwoSAT.eval_assignment_of_satisfiable hwidth hsat
  have hopt_mem : ∀ v (hv : v ∈ N) (b : Bool), optColor G h v b ∈ allowedColors G h v := by
    intro v hv b
    rcases hall_props v hv with ⟨_, hgmem⟩
    rw [optColor_eq]
    rcases hL : allowedColors G h v with _ | ⟨a, _ | ⟨b', ts⟩⟩
    · rw [hL] at hgmem; simp at hgmem
    · cases b <;> simp
    · cases b <;> simp
  have hpart_nodup : ((colorClosedNbhd G Y h).map Prod.fst).Nodup := by
    rw [colorClosedNbhd_eq_append, ← hN_def]
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_id', List.nodup_append]
    refine ⟨nodup_map_fst_of_pairwise_lt hvh.1, hNnodup, ?_⟩
    intro v hv1 w hw2 hvw
    subst hvw
    rw [List.mem_map] at hv1
    rcases hv1 with ⟨p, hpmem, rfl⟩
    have hwN := (mem_openNbhd.mp hw2).2.1
    have hin : inDom h p.1 = true := inDom_eq_true_iff.mpr ⟨p, hpmem, rfl⟩
    rw [hin] at hwN
    cases hwN
  refine ⟨⟨hpart_nodup, ?_, ?_⟩, ?_⟩
  · intro p hp
    rw [colorClosedNbhd_eq_append, ← hN_def, ← hφ_def, List.mem_append, List.mem_map] at hp
    rcases hp with hp1 | ⟨v, hv, rfl⟩
    · exact ⟨hhY p hp1, (hvh.2.1 p hp1).2⟩
    · have hmem := hopt_mem v hv (TwoSAT.assignment φ v)
      have hc3 : optColor G h v (TwoSAT.assignment φ v) ∈ ([0, 1, 2] : List ℕ) :=
        (mem_allowedColors.mp hmem).1
      refine ⟨hNsubY.subset hv, ?_⟩
      change optColor G h v (TwoSAT.assignment φ v) < 3
      rcases List.mem_cons.mp hc3 with h0 | h12
      · rw [h0]; omega
      · rcases List.mem_cons.mp h12 with h1 | h2
        · rw [h1]; omega
        · rw [List.mem_singleton.mp h2]; omega
  · intro p hp q hq hadj
    rw [colorClosedNbhd_eq_append, ← hN_def, ← hφ_def, List.mem_append, List.mem_map] at hp hq
    rcases hp with hp1 | ⟨u, hu, rfl⟩ <;> rcases hq with hq1 | ⟨v, hv, rfl⟩
    · exact hvh.2.2 p hp1 q hq1 hadj
    · have hmem := hopt_mem v hv (TwoSAT.assignment φ v)
      exact (mem_allowedColors.mp hmem).2 p hp1 hadj
    · have hmem := hopt_mem u hu (TwoSAT.assignment φ u)
      have hadj' : G.adjN q.1 u = true := by rw [G.adjN_comm]; exact hadj
      exact ((mem_allowedColors.mp hmem).2 q hq1 hadj').symm
    · intro heq
      set τ := TwoSAT.assignment φ
      have hclause : [(u, !(τ u)), (v, !(τ v))] ∈ φ := by
        rw [hφ_def, mem_list2ColorCNF]
        exact ⟨u, hu, v, hv, hadj, τ u, τ v, heq, rfl⟩
      have heval := (CNF.eval_eq_true_iff τ φ).mp hτ_sat _ hclause
      rw [Clause.eval_eq_true_iff] at heval
      rcases heval with ⟨l, hl, hle⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp at hle
  · have hcl_nodup : (closedNbhd G Y h).Nodup := (List.filter_sublist).nodup hYnodup
    have hset_eq : ((colorClosedNbhd G Y h).map Prod.fst).toFinset =
        (closedNbhd G Y h).toFinset := by
      ext v
      rw [colorClosedNbhd_eq_append]
      simp only [List.mem_toFinset, List.map_append, List.map_map, Function.comp_def, List.map_id',
        List.mem_append, List.mem_map, mem_openNbhd, mem_closedNbhd, inDom_eq_false_iff]
      constructor
      · rintro (⟨p, hp, rfl⟩ | ⟨hvY, _, ⟨p, hp, hadj⟩⟩)
        · exact ⟨hhY p hp, p, hp, Or.inl rfl⟩
        · exact ⟨hvY, p, hp, Or.inr hadj⟩
      · rintro ⟨hvY, p, hp, rfl | hadj⟩
        · exact Or.inl ⟨p, hp, rfl⟩
        · by_cases hin : ∃ q ∈ h, q.1 = v
          · exact Or.inl hin
          · exact Or.inr ⟨hvY, fun q hq heq ↦ hin ⟨q, hq, heq⟩, ⟨p, hp, hadj⟩⟩
    rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hpart_nodup,
      ← List.toFinset_card_of_nodup hcl_nodup, hset_eq]

/-- Specification of `pickBestA`: returns either `[]` or an `s`-element member of `H` supported in
`Y`, and maximizes `(closedNbhd G Y h).length` over all such `h ∈ H`. -/
theorem pickBestA_spec (G : UGraphInstance) (H : List PartialCol) (Y : List ℕ) (s : ℕ) :
    let best := pickBestA G H Y s
    (best = [] ∨ (best ∈ H ∧ best.length = s ∧ ∀ p ∈ best, p.1 ∈ Y)) ∧
    ∀ h ∈ H, h.length = s → (∀ p ∈ h, p.1 ∈ Y) →
      (closedNbhd G Y h).length ≤ (closedNbhd G Y best).length := by
  have hgen : ∀ l : List PartialCol, (∀ h ∈ l, h ∈ H) →
      ∀ init : PartialCol,
        (init = [] ∨ (init ∈ H ∧ init.length = s ∧ ∀ p ∈ init, p.1 ∈ Y)) →
        let res := l.foldl (fun best h ↦
          if decide (h.length = s) && (h.all fun p ↦ Y.contains p.1) &&
              decide ((closedNbhd G Y best).length < (closedNbhd G Y h).length) then
            h
          else best) init
        (res = [] ∨ (res ∈ H ∧ res.length = s ∧ ∀ p ∈ res, p.1 ∈ Y)) ∧
        (closedNbhd G Y init).length ≤ (closedNbhd G Y res).length ∧
        ∀ h ∈ l, h.length = s → (∀ p ∈ h, p.1 ∈ Y) →
          (closedNbhd G Y h).length ≤ (closedNbhd G Y res).length := by
    intro l
    induction l with
    | nil => intro _ init hi; exact ⟨hi, le_rfl, by simp⟩
    | cons a t ih =>
      intro hsub init hi
      simp only [List.foldl_cons]
      set nxt := if decide (a.length = s) && (a.all fun p ↦ Y.contains p.1) &&
          decide ((closedNbhd G Y init).length < (closedNbhd G Y a).length) then a else init
      have hnxt_ok : nxt = [] ∨ (nxt ∈ H ∧ nxt.length = s ∧ ∀ p ∈ nxt, p.1 ∈ Y) := by
        dsimp only [nxt]
        split_ifs with hc
        · simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
            decide_eq_true_eq] at hc
          exact Or.inr ⟨hsub a List.mem_cons_self, hc.1.1, hc.1.2⟩
        · exact hi
      have hinit_le : (closedNbhd G Y init).length ≤ (closedNbhd G Y nxt).length := by
        dsimp only [nxt]
        split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2.le
        · exact le_rfl
      rcases ih (fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)) nxt hnxt_ok with
        ⟨hres_ok, hmono, hrest⟩
      refine ⟨hres_ok, hinit_le.trans hmono, fun h hh hl hY' ↦ ?_⟩
      rcases List.mem_cons.mp hh with rfl | ht
      · have ha_le : (closedNbhd G Y h).length ≤ (closedNbhd G Y nxt).length := by
          dsimp only [nxt]
          have hcond1 : (decide (h.length = s) && h.all fun p ↦ Y.contains p.1) = true := by
            simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
              decide_eq_true_eq]
            exact ⟨hl, hY'⟩
          by_cases hlt : (closedNbhd G Y init).length < (closedNbhd G Y h).length
          · rw [hcond1, Bool.true_and, decide_eq_true hlt]; exact le_rfl
          · rw [hcond1, Bool.true_and, decide_eq_false hlt]; simp; omega
        exact ha_le.trans hmono
      · exact hrest h ht hl hY'
  rcases hgen H (fun _ hh ↦ hh) [] (Or.inl rfl) with ⟨hok, _, hmax⟩
  exact ⟨hok, hmax⟩

/-! ### Candidate B Soundness and Size Lower Bound -/

/-- Soundness and greedy packing size bound for Candidate B (`greedyPack G H Y s`). -/
theorem greedyPack_sound_and_size (G : UGraphInstance) {k P : ℕ}
    (hP : (3 * G.n + 1) ^ min k G.n ≤ P)
    (hcol : HasHom (RelStructure.ofSimpleGraph G.graph) (completeGraphStruct 3))
    {Y : List ℕ} (hYsub : Y <+ List.range G.n) {s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    let H := computeStrategy G k P
    IsProperPart G Y (greedyPack G H Y s) ∧
    ∀ M : ℝ, (∀ h ∈ H, h.length = s → (∀ p ∈ h, p.1 ∈ Y) →
        ((closedNbhd G Y h).length : ℝ) ≤ M) →
      ∃ t : ℕ, (greedyPack G H Y s).length = t * s ∧
        (Y.length : ℝ) < (s : ℝ) + (t : ℝ) * M := by
  set H := computeStrategy G k P
  rcases computeStrategy_isKStrategy G hP hcol with ⟨hvalid, hstrat⟩
  have hYnodup : Y.Nodup := hYsub.nodup List.nodup_range
  have hYlt : ∀ v ∈ Y, v < G.n := fun v hv ↦ List.mem_range.mp (hYsub.subset hv)
  have hex_h : ∀ Yrem : List ℕ, Yrem <+ Y → s ≤ Yrem.length →
      ∃ h ∈ H, h.length = s ∧ ∀ p ∈ h, p.1 ∈ Yrem := by
    intro Yrem hsub hlen
    have hnodup : Yrem.Nodup := hsub.nodup hYnodup
    let S_list := Yrem.take s
    have hSlen : S_list.length = s := List.length_take_of_le hlen
    have hSnodup : S_list.Nodup := (List.take_sublist s Yrem).nodup hnodup
    let S_fin : Finset (Fin G.n) := Finset.univ.filter fun v : Fin G.n ↦ v.1 ∈ S_list
    have hScard : S_fin.card = s := by
      have hcard_eq : S_fin.card = S_list.toFinset.card := by
        refine Finset.card_bij (fun v _ ↦ v.1)
          (fun v hv ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2)
          (fun v₁ _ v₂ _ h ↦ Fin.ext h)
          (fun x hx ↦ ?_)
        have hxS := List.mem_toFinset.mp hx
        have hxY : x ∈ Y := hsub.subset ((List.take_sublist s Yrem).subset hxS)
        exact ⟨⟨x, hYlt x hxY⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩, rfl⟩
      rw [hcard_eq, List.toFinset_card_of_nodup hSnodup, hSlen]
    obtain ⟨g, ⟨h, hh, rfl⟩, _, hdom⟩ :=
      hstrat.extend_finset hstrat.empty_mem S_fin (by simp; omega)
    rw [partialDom_none, Finset.empty_union] at hdom
    have hvh := (hvalid h hh).1
    refine ⟨h, hh, ?_, ?_⟩
    · have h1 := length_encodePartial G (decodePartial G h)
      rw [encode_decodePartial hvh, hdom, hScard] at h1
      exact h1
    · intro p hp
      have ⟨hp1, hp2⟩ := hvh.2.1 p hp
      have hsome := (decodePartial_eq_some_iff hvh ⟨p.1, hp1⟩ ⟨p.2, hp2⟩).mpr hp
      have hmemS : (⟨p.1, hp1⟩ : Fin G.n) ∈ S_fin :=
        hdom ▸ mem_partialDom.mpr (by simp [hsome])
      exact (List.take_sublist s Yrem).subset (Finset.mem_filter.mp hmemS).2
  have hinv : ∀ i,
      let st := (greedyPackStep G H s)^[i] (Y, [])
      st.1 <+ Y ∧
      IsProperPart G Y st.2 ∧
      (∀ p ∈ st.2, ∀ v ∈ st.1, p.1 ≠ v ∧ G.adjN p.1 v = false) ∧
      (st.1.length + st.2.length ≤ Y.length) ∧
      (st.1.length < s ∨ i * s ≤ st.2.length) ∧
      (∃ t : ℕ, st.2.length = t * s ∧
        ∀ M : ℝ, (∀ h ∈ H, h.length = s → (∀ p ∈ h, p.1 ∈ Y) →
            ((closedNbhd G Y h).length : ℝ) ≤ M) →
          (Y.length : ℝ) ≤ (st.1.length : ℝ) + (t : ℝ) * M) := by
    intro i
    induction i with
    | zero =>
      refine ⟨List.Sublist.refl _, ⟨by simp, by simp, by simp⟩, by simp, by simp,
        Or.inr (by simp), ⟨0, by simp, fun M _ ↦ by simp⟩⟩
    | succ i ih =>
      rcases ih with ⟨hsub, ⟨hnodup, hdom, hprop⟩, hnoedge, hsum_le, hprog, ⟨t, htlen, htbound⟩⟩
      set st := (greedyPackStep G H s)^[i] (Y, []) with hst_def
      rw [Function.iterate_succ_apply', ← hst_def]
      cases hfind : H.find? (fun h ↦
          decide (h.length = s) && (h.all fun p ↦ st.1.contains p.1) &&
          decide (st.2.length + h.length ≤ G.n)) with
      | none =>
        rw [greedyPackStep_of_find?_none hfind]
        have hlt_s : st.1.length < s := by
          by_contra hge
          push Not at hge
          obtain ⟨h, hh, hlen, hhYrem⟩ := hex_h st.1 hsub hge
          have hYleG : Y.length ≤ G.n := by simpa [List.length_range] using hYsub.length_le
          have hfit : st.2.length + h.length ≤ G.n := by omega
          have htrue : (decide (h.length = s) && (h.all fun p ↦ st.1.contains p.1) &&
              decide (st.2.length + h.length ≤ G.n)) = true := by
            simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq]
            exact ⟨⟨hlen, hhYrem⟩, hfit⟩
          have hfalse := List.find?_eq_none.mp hfind h hh
          rw [htrue] at hfalse
          exact hfalse rfl
        exact ⟨hsub, ⟨hnodup, hdom, hprop⟩, hnoedge, hsum_le, Or.inl hlt_s, ⟨t, htlen, htbound⟩⟩
      | some h =>
        rw [greedyPackStep_of_find?_some hfind]
        have hh : h ∈ H := List.mem_of_find?_eq_some hfind
        have hvh := (hvalid h hh).1
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
          decide_eq_true_eq] at hpred
        rcases hpred with ⟨⟨hlen, hhYrem⟩, hfit⟩
        set kill := closedNbhd G st.1 h
        set Yrem' := st.1.filter fun v ↦ !kill.contains v
        have hsub' : Yrem' <+ Y := List.filter_sublist.trans hsub
        have hhnodup : (h.map Prod.fst).Nodup := nodup_map_fst_of_pairwise_lt hvh.1
        have hdisj_dom : ∀ v ∈ st.2.map Prod.fst, ∀ w ∈ h.map Prod.fst, v ≠ w := by
          intro v hv w hw
          rw [List.mem_map] at hv hw
          rcases hv with ⟨p, hp, rfl⟩
          rcases hw with ⟨q, hq, rfl⟩
          exact (hnoedge p hp q.1 (hhYrem q hq)).1
        have hproper' : IsProperPart G Y (st.2 ++ h) := by
          refine ⟨?_, ?_, ?_⟩
          · rw [List.map_append, List.nodup_append]
            exact ⟨hnodup, hhnodup, hdisj_dom⟩
          · intro p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact hdom p hp1
            · exact ⟨hsub.subset (hhYrem p hp2), (hvh.2.1 p hp2).2⟩
          · intro p hp q hq hadj
            rcases List.mem_append.mp hp with hp1 | hp2 <;>
              rcases List.mem_append.mp hq with hq1 | hq2
            · exact hprop p hp1 q hq1 hadj
            · exact absurd hadj (by simp [(hnoedge p hp1 q.1 (hhYrem q hq2)).2])
            · have hadj' : G.adjN q.1 p.1 = true := by rw [G.adjN_comm]; exact hadj
              exact absurd hadj' (by simp [(hnoedge q hq1 p.1 (hhYrem p hp2)).2])
            · exact hvh.2.2 p hp2 q hq2 hadj
        have hnoedge' : ∀ p ∈ st.2 ++ h, ∀ v ∈ Yrem', p.1 ≠ v ∧ G.adjN p.1 v = false := by
          intro p hp v hv
          have hv1 := List.mem_filter.mp hv
          have hnotkill : v ∉ kill := by simpa [List.contains_iff_mem] using hv1.2
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact hnoedge p hp1 v hv1.1
          · refine ⟨fun heq ↦ hnotkill ?_, Bool.eq_false_iff.mpr fun hadj ↦ hnotkill ?_⟩
            · exact mem_closedNbhd.mpr ⟨hv1.1, p, hp2, Or.inl heq⟩
            · exact mem_closedNbhd.mpr ⟨hv1.1, p, hp2, Or.inr hadj⟩
        have hsum_le' : Yrem'.length + (st.2 ++ h).length ≤ Y.length := by
          have hnodup_all : (Yrem' ++ (st.2 ++ h).map Prod.fst).Nodup := by
            rw [List.nodup_append]
            refine ⟨hsub'.nodup hYnodup, hproper'.1, fun v hv w hw heq ↦ ?_⟩
            subst heq
            rw [List.mem_map] at hw
            rcases hw with ⟨p, hp, rfl⟩
            exact (hnoedge' p hp p.1 hv).1 rfl
          have hsub_all : (Yrem' ++ (st.2 ++ h).map Prod.fst).toFinset ⊆ Y.toFinset := by
            intro v hv
            rw [List.mem_toFinset] at hv ⊢
            rcases List.mem_append.mp hv with hv1 | hv2
            · exact hsub'.subset hv1
            · rw [List.mem_map] at hv2
              rcases hv2 with ⟨p, hp, rfl⟩
              exact (hproper'.2.1 p hp).1
          have hcard := Finset.card_le_card hsub_all
          rw [List.toFinset_card_of_nodup hnodup_all, List.toFinset_card_of_nodup hYnodup,
            List.length_append, List.length_map] at hcard
          exact hcard
        have hkill_add : st.1.length ≤ Yrem'.length + kill.length := by
          have hsub_u : st.1.toFinset ⊆ Yrem'.toFinset ∪ kill.toFinset := by
            intro v hv
            rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
            rw [List.mem_toFinset] at hv
            by_cases hk : v ∈ kill
            · exact Or.inr hk
            · exact Or.inl (List.mem_filter.mpr ⟨hv, by simp [hk]⟩)
          have hkill_nodup : kill.Nodup :=
            List.filter_sublist.nodup (hsub.nodup hYnodup)
          have hcard := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
          rw [List.toFinset_card_of_nodup (hsub.nodup hYnodup),
            List.toFinset_card_of_nodup (hsub'.nodup hYnodup),
            List.toFinset_card_of_nodup hkill_nodup] at hcard
          exact hcard
        have hkill_le_Y : kill.length ≤ (closedNbhd G Y h).length := (hsub.filter _).length_le
        refine ⟨hsub', hproper', hnoedge', hsum_le', ?_, ⟨t + 1, ?_, ?_⟩⟩
        · rcases hprog with hlt | hge
          · exact Or.inl (lt_of_le_of_lt (List.length_filter_le _ _) hlt)
          · right
            rw [List.length_append, hlen, Nat.succ_mul]
            omega
        · rw [List.length_append, htlen, hlen, Nat.succ_mul]
        · intro M hM
          have h1 := htbound M hM
          have h2 : (kill.length : ℝ) ≤ M :=
            le_trans (by exact_mod_cast hkill_le_Y)
              (hM h hh hlen fun p hp ↦ hsub.subset (hhYrem p hp))
          have h3 : (st.1.length : ℝ) ≤ (Yrem'.length : ℝ) + (kill.length : ℝ) := by
            exact_mod_cast hkill_add
          push_cast
          linarith
  rcases hinv G.n with ⟨_, hproper, _, hsum_le, hprog, ⟨t, htlen, htbound⟩⟩
  refine ⟨hproper, fun M hM ↦ ⟨t, htlen, ?_⟩⟩
  have hYrem_lt : ((greedyPackStep G H s)^[G.n] (Y, [])).1.length < s := by
    rcases hprog with hlt | hge
    · exact hlt
    · have hYleG : Y.length ≤ G.n := by simpa [List.length_range] using hYsub.length_le
      have hG_le : G.n ≤ ((greedyPackStep G H s)^[G.n] (Y, [])).2.length :=
        (Nat.le_mul_of_pos_right G.n hs1).trans hge
      omega
  have h1 := htbound M hM
  have h2 : (((greedyPackStep G H s)^[G.n] (Y, [])).1.length : ℝ) < (s : ℝ) := by
    exact_mod_cast hYrem_lt
  linarith

end Papers.arxiv_2107_05886

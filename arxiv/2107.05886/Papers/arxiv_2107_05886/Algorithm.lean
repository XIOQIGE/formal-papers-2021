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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds

import Papers.arxiv_2107_05886.AlgorithmStrategy
import Papers.arxiv_2107_05886.ApproxColoring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subexponential-Time Approximate Graph Coloring Algorithm (Theorem 7)

Formalizes Theorem 7 (`thm:algorithm`) of Albert Atserias and Víctor Dalmau, *Promise Constraint
Satisfaction and Width* (`arXiv:2107.05886`, `main.tex:2224–2269`):

* `IsProperColoringList G c col`: the output list `col : List ℕ` has length `G.n`, uses colors
  strictly below `c`, and assigns distinct colors to adjacent vertices of `G.graph`.
* `approxColoring_subexp_uniform`: uniform multi-tape Turing machine taking `(G, k)` in time and
  space `2^{O((k + 1) · log(n + k + 2))}` that outputs a proper `q(n)`-coloring of any `3`-colorable
  graph `G` whenever `k ≥ k_{ε, q}(n)` (with `k_{ε, q}(n) = Θ(n^{1 - 2ε})`).
* `approxColoring_subexp_of_schedule`: for any real `ε ∈ (0, 1/2)`, any `q(n) = Ω(n^ε)` with
  `q(n) ≥ 3`, and any polynomial-time unary width schedule `k₀(n) = Θ(n^{1 - 2ε})`, a standalone
  multi-tape Turing machine (`UGraphInstance → List ℕ`) properly `q(n)`-coloring every `3`-colorable
  `n`-vertex graph in time and space `2^{O((n^{1 - 2ε} + 1) · log(n + 2))}`.
* `approxColoring_subexp_rat`: unconditional standalone multi-tape Turing machine theorem for every
  rational `ε = a / b ∈ (0, 1/2)` and every `q(n) = Ω(n^{a/b})` with `q(n) ≥ 3` (no computability
  assumption on `q`), running in time and space `2^{O((n^{1 - 2a/b} + 1) · log(n + 2))}`.
-/

public section

namespace Papers.arxiv_2107_05886

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open scoped List

/-! ### Output Specification and Padding Exponent -/

/-- A list `col : List ℕ` is a proper `c`-coloring of `G : UGraphInstance` if it has length `G.n`,
every entry is strictly less than `c`, and adjacent vertices receive distinct colors. -/
@[expose] def IsProperColoringList (G : UGraphInstance) (c : ℕ) (col : List ℕ) : Prop :=
  col.length = G.n ∧
  (∀ v : Fin G.n, col.getD v.1 0 < c) ∧
  (∀ u v : Fin G.n, G.graph.Adj u v → col.getD u.1 0 ≠ col.getD v.1 0)

/-- Padding exponent `(min k G.n) * (Nat.log 2 (3 * G.n + 1) + 1)` ensuring
`(3 * G.n + 1) ^ (min k G.n) ≤ 2 ^ padExp G k`. -/
@[expose] def padExp (G : UGraphInstance) (k : ℕ) : ℕ :=
  min k G.n * (Nat.log 2 (3 * G.n + 1) + 1)

/-- The unary pad `2 ^ padExp G k` dominates `(3 G.n + 1)^{min k G.n}`. -/
theorem pow_le_two_pow_padExp (G : UGraphInstance) (k : ℕ) :
    (3 * G.n + 1) ^ min k G.n ≤ 2 ^ padExp G k := by
  have hbase : 3 * G.n + 1 ≤ 2 ^ (Nat.log 2 (3 * G.n + 1) + 1) :=
    le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (3 * G.n + 1))
  calc
    (3 * G.n + 1) ^ min k G.n
        ≤ (2 ^ (Nat.log 2 (3 * G.n + 1) + 1)) ^ min k G.n :=
          Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((Nat.log 2 (3 * G.n + 1) + 1) * min k G.n) := (Nat.pow_mul _ _ _).symm
    _ = 2 ^ padExp G k := by rw [padExp, Nat.mul_comm]

/-- Uniform approximate coloring function on `(G, k)` using padding `2 ^ padExp G k`. -/
@[expose] def colorGraphUniform (p : UGraphInstance × ℕ) : List ℕ :=
  colorGraphPadded p.1 p.2 (2 ^ padExp p.1 p.2)

/-! ### Round Soundness and Halving Bound for `colorGraphPadded` -/

private theorem selectRoundPart_proper_and_nonempty (G : UGraphInstance) {k P : ℕ}
    (hP : (3 * G.n + 1) ^ min k G.n ≤ P)
    (hcol : HasHom (RelStructure.ofSimpleGraph G.graph) (completeGraphStruct 3))
    {Y : List ℕ} (hYsub : Y <+ List.range G.n) (hYne : Y ≠ []) :
    IsProperPart G Y (selectRoundPart G k (computeStrategy G k P) Y) ∧
    1 ≤ (selectRoundPart G k (computeStrategy G k P) Y).length := by
  set H := computeStrategy G k P
  rcases computeStrategy_isKStrategy G hP hcol with ⟨hvalid, hstrat⟩
  have hYnodup : Y.Nodup := hYsub.nodup List.nodup_range
  have hYlt : ∀ v ∈ Y, v < G.n := fun v hv ↦ List.mem_range.mp (hYsub.subset hv)
  have hhead : Y.headD 0 ∈ Y := by
    cases Y with
    | nil => exact absurd rfl hYne
    | cons a t => simp
  have hfallback_ok : IsProperPart G Y [(Y.headD 0, 0)] := by
    refine ⟨by simp, fun p hp ↦ ?_, fun p hp q hq hadj ↦ ?_⟩
    · simp only [List.mem_singleton] at hp; subst hp; exact ⟨hhead, by omega⟩
    · simp only [List.mem_singleton] at hp hq; subst hp; subst hq
      have hloop : G.adjN (Y.headD 0) (Y.headD 0) = false := by
        simp [UGraphInstance.adjN, G.loopless]
      exact absurd hadj (by simpa [List.headD_eq_head?_getD] using hloop)
  by_cases hYk : Y.length ≤ k
  · let Y_fin : Finset (Fin G.n) := Finset.univ.filter fun v : Fin G.n ↦ v.1 ∈ Y
    have hYcard : Y_fin.card = Y.length := by
      have hcard_eq : Y_fin.card = Y.toFinset.card := by
        refine Finset.card_bij (fun v _ ↦ v.1)
          (fun v hv ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2)
          (fun v₁ _ v₂ _ h ↦ Fin.ext h)
          (fun x hx ↦ ⟨⟨x, hYlt x (List.mem_toFinset.mp hx)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hx⟩, rfl⟩)
      rw [hcard_eq, List.toFinset_card_of_nodup hYnodup]
    obtain ⟨g, ⟨h₀, hh₀, rfl⟩, _, hdom⟩ :=
      hstrat.extend_finset hstrat.empty_mem Y_fin (by simp [hYcard]; omega)
    rw [partialDom_none, Finset.empty_union] at hdom
    have hvh₀ := (hvalid h₀ hh₀).1
    have hfind_ex : ∃ h ∈ H,
        (decide (h.length = Y.length) && h.all fun p ↦ Y.contains p.1) = true := by
      refine ⟨h₀, hh₀, ?_⟩
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq]
      refine ⟨by
        have h1 := length_encodePartial G (decodePartial G h₀)
        rw [encode_decodePartial hvh₀, hdom, hYcard] at h1
        exact h1, ?_⟩
      intro p hp
      have ⟨hp1, hp2⟩ := hvh₀.2.1 p hp
      have hsome := (decodePartial_eq_some_iff hvh₀ ⟨p.1, hp1⟩ ⟨p.2, hp2⟩).mpr hp
      have hmem : (⟨p.1, hp1⟩ : Fin G.n) ∈ partialDom (decodePartial G h₀) :=
        mem_partialDom.mpr (by rw [hsome]; rfl)
      rw [hdom] at hmem
      exact (Finset.mem_filter.mp hmem).2
    cases hfind : H.find? (fun h ↦ decide (h.length = Y.length) && h.all fun p ↦ Y.contains p.1)
        with
    | none =>
      rcases hfind_ex with ⟨h, hh, htrue⟩
      have hfalse := List.find?_eq_none.mp hfind h hh
      rw [htrue] at hfalse
      exact absurd rfl hfalse
    | some h =>
      have hh := List.mem_of_find?_eq_some hfind
      have hvh := (hvalid h hh).1
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
        decide_eq_true_eq] at hpred
      have hne : h ≠ [] := fun h0 ↦ hYne (List.eq_nil_of_length_eq_zero (hpred.1 ▸ h0 ▸ rfl))
      rw [selectRoundPart_of_le_of_find?_some hYk hne hfind]
      refine ⟨⟨nodup_map_fst_of_pairwise_lt hvh.1,
        fun p hp ↦ ⟨hpred.2 p hp, (hvh.2.1 p hp).2⟩, hvh.2.2⟩,
        by rw [hpred.1]; exact List.length_pos_of_ne_nil hYne⟩
  · by_cases hk3 : 3 ≤ k
    · set s := k - 3
      set bestA := pickBestA G H Y s
      set partA := colorClosedNbhd G Y bestA
      set partB := greedyPack G H Y s
      have hpartA_ok : IsProperPart G Y partA := by
        rcases (pickBestA_spec G H Y s).1 with h0 | ⟨hhA, _, hdomA⟩
        · have hbest0 : bestA = [] := h0
          rw [show partA = colorClosedNbhd G Y bestA from rfl, hbest0, colorClosedNbhd_nil]
          exact isProperPart_nil G Y
        · exact (colorClosedNbhd_sound G hP hcol hYsub hhA hdomA (by omega)).1
      have hpartB_ok : IsProperPart G Y partB := by
        by_cases hs0 : s = 0
        · rw [show partB = greedyPack G H Y s from rfl, hs0, greedyPack_zero]
          exact isProperPart_nil G Y
        · exact (greedyPack_sound_and_size G hP hcol hYsub (by omega) (by omega)).1
      rw [selectRoundPart_of_gt_ge_three (by omega) hk3]
      change IsProperPart G Y
          (let rawPart := if decide (partB.length ≤ partA.length) then partA else partB
           if rawPart.isEmpty then [(Y.headD 0, 0)] else rawPart) ∧
        1 ≤ (let rawPart := if decide (partB.length ≤ partA.length) then partA else partB
             if rawPart.isEmpty then [(Y.headD 0, 0)] else rawPart).length
      dsimp only
      split_ifs with hAB hE1 hE2
      · exact ⟨hfallback_ok, by simp⟩
      · exact ⟨hpartA_ok, List.length_pos_of_ne_nil fun h0 ↦ hE1 (by rw [h0]; rfl)⟩
      · exact ⟨hfallback_ok, by simp⟩
      · exact ⟨hpartB_ok, List.length_pos_of_ne_nil fun h0 ↦ hE2 (by rw [h0]; rfl)⟩
    · rw [selectRoundPart_of_gt_lt_three (by omega) (by omega)]
      exact ⟨hfallback_ok, by simp⟩

/-- When `G` is `3`-colorable and `P ≥ (3 n + 1)^{min k n}`, `colorGraphPadded G k P` ALWAYS
produces a proper coloring of `G` within the final offset bound. -/
theorem colorGraphPadded_proper (G : UGraphInstance) {k P : ℕ}
    (hP : (3 * G.n + 1) ^ min k G.n ≤ P)
    (hcol : HasHom (RelStructure.ofSimpleGraph G.graph) (completeGraphStruct 3)) :
    let H := computeStrategy G k P
    let finalSt := (colorRoundStep G k H)^[G.n] ((List.range G.n, []), 0)
    finalSt.1.1 = [] ∧
    IsProperColoringList G finalSt.2 (colorGraphPadded G k P) := by
  set H := computeStrategy G k P
  have hinv : ∀ i,
      let st := (colorRoundStep G k H)^[i] ((List.range G.n, []), 0)
      st.1.1 <+ List.range G.n ∧
      (st.1.2.map Prod.fst).Nodup ∧
      st.1.1.length + st.1.2.length = G.n ∧
      (∀ v < G.n, v ∈ st.1.1 ↔ ∀ p ∈ st.1.2, p.1 ≠ v) ∧
      (∀ p ∈ st.1.2, p.1 < G.n ∧ p.2 < st.2) ∧
      (∀ p ∈ st.1.2, ∀ q ∈ st.1.2, G.adjN p.1 q.1 = true → p.2 ≠ q.2) ∧
      (st.1.1 = [] ∨ st.1.1.length + i ≤ G.n) := by
    intro i
    induction i with
    | zero =>
      refine ⟨List.Sublist.refl _, by simp, by simp, fun v hv ↦ by simp [hv],
        by simp, by simp, Or.inr (by simp)⟩
    | succ i ih =>
      rcases ih with ⟨hYsub, hcnodup, hsum, hpart_iff, hcbnd, hcprop, hshrink⟩
      set st := (colorRoundStep G k H)^[i] ((List.range G.n, []), 0) with hst_def
      rw [Function.iterate_succ_apply', ← hst_def]
      by_cases hE : st.1.1 = []
      · have heq : st = (([], st.1.2), st.2) := Prod.ext (Prod.ext hE rfl) rfl
        rw [heq, colorRoundStep_nil, ← heq]
        exact ⟨hYsub, hcnodup, hsum, hpart_iff, hcbnd, hcprop, Or.inl hE⟩
      · have hYne : st.1.1 ≠ [] := hE
        rw [show st = ((st.1.1, st.1.2), st.2) from rfl, colorRoundStep_of_ne_nil G k H hYne]
        dsimp only
        rcases selectRoundPart_proper_and_nonempty G hP hcol hYsub hYne with
          ⟨⟨hpnodup, hpdom, hpprop⟩, hplen⟩
        set part := selectRoundPart G k H st.1.1
        have hfilt_eq : part.filter (fun p ↦ st.1.1.contains p.1) = part :=
          List.filter_eq_self.mpr fun p hp ↦ List.contains_iff_mem.mpr (hpdom p hp).1
        set shifted := (part.filter fun p ↦ st.1.1.contains p.1).map
          fun p ↦ (p.1, st.2 + (p.2 % 3))
        have hsh_eq : shifted = part.map fun p ↦ (p.1, st.2 + p.2) := by
          have h1 : shifted = part.map fun p ↦ (p.1, st.2 + (p.2 % 3)) := by
            dsimp only [shifted]; rw [hfilt_eq]
          rw [h1]
          refine List.map_congr_left fun p hp ↦ ?_
          rw [Nat.mod_eq_of_lt (hpdom p hp).2]
        have hYnodup : st.1.1.Nodup := hYsub.nodup List.nodup_range
        have hYlt : ∀ v ∈ st.1.1, v < G.n := fun v hv ↦ List.mem_range.mp (hYsub.subset hv)
        have hsh_nodup : (shifted.map Prod.fst).Nodup := by
          rw [hsh_eq, List.map_map]; simpa [Function.comp_def] using hpnodup
        have hdisj_col : ∀ v ∈ st.1.2.map Prod.fst, ∀ w ∈ shifted.map Prod.fst, v ≠ w := by
          intro v hv w hw heq
          subst heq
          rw [List.mem_map] at hv
          rcases hv with ⟨p, hp, rfl⟩
          rw [hsh_eq, List.map_map, List.mem_map] at hw
          rcases hw with ⟨q, hq, hqp⟩
          exact (hpart_iff p.1 (hcbnd p hp).1).mp (hqp ▸ (hpdom q hq).1) p hp rfl
        have hcol_len : (st.1.2 ++ shifted).length ≤ G.n := by
          have hsub_part : (part.map Prod.fst).toFinset ⊆ st.1.1.toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            rcases hv with ⟨p, hp, rfl⟩
            exact List.mem_toFinset.mpr (hpdom p hp).1
          have hle_Y : part.length ≤ st.1.1.length := by
            have := Finset.card_le_card hsub_part
            rw [List.toFinset_card_of_nodup hpnodup, List.length_map,
              List.toFinset_card_of_nodup hYnodup] at this
            exact this
          rw [List.length_append, hsh_eq, List.length_map]
          omega
        rw [List.take_of_length_le hcol_len]
        set Y' := st.1.1.filter fun v ↦ !(shifted.any fun p ↦ decide (p.1 = v))
        have hY'_mem : ∀ v, v ∈ Y' ↔ v ∈ st.1.1 ∧ ∀ p ∈ part, p.1 ≠ v := fun v ↦ by
          simp only [Y', List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            List.any_eq_true, decide_eq_true_eq, hsh_eq, List.mem_map, not_exists, not_and]
          constructor
          · rintro ⟨hv, hno⟩
            exact ⟨hv, fun p hp heq ↦ hno (p.1, st.2 + p.2) ⟨p, hp, rfl⟩ heq⟩
          · rintro ⟨hv, hno⟩
            refine ⟨hv, ?_⟩
            rintro _ ⟨p, hp, rfl⟩ heq
            exact hno p hp heq
        have hY'_card : Y'.length + part.length = st.1.1.length := by
          have hY'nodup : Y'.Nodup := List.filter_sublist.nodup hYnodup
          have hu : Y'.toFinset ∪ (part.map Prod.fst).toFinset = st.1.1.toFinset := by
            ext v
            simp only [Finset.mem_union, List.mem_toFinset, hY'_mem, List.mem_map]
            constructor
            · rintro (⟨hv, _⟩ | ⟨p, hp, rfl⟩)
              · exact hv
              · exact (hpdom p hp).1
            · intro hv
              by_cases hex : ∃ p ∈ part, p.1 = v
              · exact Or.inr hex
              · exact Or.inl ⟨hv, fun p hp heq ↦ hex ⟨p, hp, heq⟩⟩
          have hd : Disjoint Y'.toFinset (part.map Prod.fst).toFinset := by
            refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
            rw [List.mem_toFinset, hY'_mem] at hv1
            rw [List.mem_toFinset, List.mem_map] at hv2
            rcases hv2 with ⟨p, hp, rfl⟩
            exact hv1.2 p hp rfl
          have hc := congrArg Finset.card hu
          rw [Finset.card_union_of_disjoint hd, List.toFinset_card_of_nodup hY'nodup,
            List.toFinset_card_of_nodup hpnodup, List.length_map,
            List.toFinset_card_of_nodup hYnodup] at hc
          exact hc
        refine ⟨List.filter_sublist.trans hYsub, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.map_append, List.nodup_append]
          exact ⟨hcnodup, hsh_nodup, hdisj_col⟩
        · rw [List.length_append, hsh_eq, List.length_map]; omega
        · intro v hvG
          rw [hY'_mem, hpart_iff v hvG]
          constructor
          · rintro ⟨h1, h2⟩ p hp
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact h1 p hp1
            · rw [hsh_eq, List.mem_map] at hp2
              rcases hp2 with ⟨q, hq, rfl⟩
              exact h2 q hq
          · intro hall
            refine ⟨fun p hp ↦ hall p (List.mem_append_left _ hp), fun q hq ↦ ?_⟩
            exact hall (q.1, st.2 + q.2)
              (List.mem_append_right _ (hsh_eq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩))
        · intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact ⟨(hcbnd p hp1).1, by have := (hcbnd p hp1).2; omega⟩
          · rw [hsh_eq, List.mem_map] at hp2
            rcases hp2 with ⟨q, hq, rfl⟩
            exact ⟨hYlt q.1 (hpdom q hq).1, by have := (hpdom q hq).2; omega⟩
        · intro p hp q hq hadj
          rcases List.mem_append.mp hp with hp1 | hp2 <;>
            rcases List.mem_append.mp hq with hq1 | hq2
          · exact hcprop p hp1 q hq1 hadj
          · rw [hsh_eq, List.mem_map] at hq2
            rcases hq2 with ⟨r, hr, rfl⟩
            have := (hcbnd p hp1).2; omega
          · rw [hsh_eq, List.mem_map] at hp2
            rcases hp2 with ⟨r, hr, rfl⟩
            have := (hcbnd q hq1).2; omega
          · rw [hsh_eq, List.mem_map] at hp2 hq2
            rcases hp2 with ⟨r₁, hr₁, rfl⟩
            rcases hq2 with ⟨r₂, hr₂, rfl⟩
            have hne := hpprop r₁ hr₁ r₂ hr₂ hadj
            omega
        · rcases hshrink with h0 | hle
          · exact absurd h0 hYne
          · right; omega
  rcases hinv G.n with ⟨_, hcnodup, hsum, hpart_iff, hcbnd, hcprop, hshrink⟩
  have hYempty : ((colorRoundStep G k H)^[G.n] ((List.range G.n, []), 0)).1.1 = [] := by
    rcases hshrink with h0 | hle
    · exact h0
    · exact List.eq_nil_of_length_eq_zero (by omega)
  refine ⟨hYempty, ?_, ?_, ?_⟩
  · exact length_colorGraphPadded G k P
  · intro v
    set finalCol := ((colorRoundStep G k H)^[G.n] ((List.range G.n, []), 0)).1.2
    have hex : ∃ p ∈ finalCol, p.1 = v.1 := by
      by_contra hno
      push Not at hno
      have hmem : v.1 ∈ ((colorRoundStep G k H)^[G.n] ((List.range G.n, []), 0)).1.1 :=
        (hpart_iff v.1 v.2).mpr hno
      rw [hYempty] at hmem
      simp at hmem
    rcases hex with ⟨p, hp, hp1⟩
    have hlkp : lookupColor finalCol v.1 = p.2 := by
      rw [← hp1]; exact lookupColor_eq_of_mem_of_nodup hcnodup hp
    rw [getD_colorGraphPadded G k P v.2, hlkp]
    exact (hcbnd p hp).2
  · intro u v huv
    set finalCol := ((colorRoundStep G k H)^[G.n] ((List.range G.n, []), 0)).1.2
    have hlookup_mem : ∀ w : Fin G.n, (w.1, lookupColor finalCol w.1) ∈ finalCol := by
      intro w
      refine pair_lookupColor_mem ?_
      by_contra hno
      push Not at hno
      have hmem := (hpart_iff w.1 w.2).mpr hno
      rw [hYempty] at hmem; simp at hmem
    rw [getD_colorGraphPadded G k P u.2, getD_colorGraphPadded G k P v.2]
    have hadj : G.adjN u.1 v.1 = true := by simpa [UGraphInstance.adjN, u.2, v.2] using huv
    exact hcprop (u.1, lookupColor finalCol u.1) (hlookup_mem u)
      (v.1, lookupColor finalCol v.1) (hlookup_mem v) hadj

private theorem selectRoundPart_size_lower_bound (G : UGraphInstance) {ε : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) {C : ℕ} (hC1 : 1 ≤ C) {k P : ℕ}
    (hk1 : 3 + ⌈2 * (C : ℝ) ^ 2 * (G.n : ℝ) ^ (1 - 2 * ε)⌉₊ ≤ k)
    (hk2 : ⌈(2 * (C : ℝ)) ^ (1 / ε)⌉₊ ≤ k)
    (hP : (3 * G.n + 1) ^ min k G.n ≤ P)
    (hcol : HasHom (RelStructure.ofSimpleGraph G.graph) (completeGraphStruct 3))
    {Y : List ℕ} (hYsub : Y <+ List.range G.n) (hYne : Y ≠ []) :
    min (Y.length : ℝ) ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε)) ≤
      ((selectRoundPart G k (computeStrategy G k P) Y).length : ℝ) := by
  set H := computeStrategy G k P
  rcases computeStrategy_isKStrategy G hP hcol with ⟨hvalid, hstrat⟩
  have hYnodup : Y.Nodup := hYsub.nodup List.nodup_range
  have hYlt : ∀ v ∈ Y, v < G.n := fun v hv ↦ List.mem_range.mp (hYsub.subset hv)
  have hm_le_n : Y.length ≤ G.n := by simpa [List.length_range] using hYsub.length_le
  by_cases hYk : Y.length ≤ k
  · let Y_fin : Finset (Fin G.n) := Finset.univ.filter fun v : Fin G.n ↦ v.1 ∈ Y
    have hYcard : Y_fin.card = Y.length := by
      have hcard_eq : Y_fin.card = Y.toFinset.card := by
        refine Finset.card_bij (fun v _ ↦ v.1)
          (fun v hv ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2)
          (fun v₁ _ v₂ _ h ↦ Fin.ext h)
          (fun x hx ↦ ⟨⟨x, hYlt x (List.mem_toFinset.mp hx)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hx⟩, rfl⟩)
      rw [hcard_eq, List.toFinset_card_of_nodup hYnodup]
    obtain ⟨g, ⟨h₀, hh₀, rfl⟩, _, hdom⟩ :=
      hstrat.extend_finset hstrat.empty_mem Y_fin (by simp [hYcard]; omega)
    rw [partialDom_none, Finset.empty_union] at hdom
    have hvh₀ := (hvalid h₀ hh₀).1
    have hfind_ex : ∃ h ∈ H,
        (decide (h.length = Y.length) && h.all fun p ↦ Y.contains p.1) = true := by
      refine ⟨h₀, hh₀, ?_⟩
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq]
      refine ⟨by
        have h1 := length_encodePartial G (decodePartial G h₀)
        rw [encode_decodePartial hvh₀, hdom, hYcard] at h1
        exact h1, ?_⟩
      intro p hp
      have ⟨hp1, hp2⟩ := hvh₀.2.1 p hp
      have hsome := (decodePartial_eq_some_iff hvh₀ ⟨p.1, hp1⟩ ⟨p.2, hp2⟩).mpr hp
      have hmem : (⟨p.1, hp1⟩ : Fin G.n) ∈ partialDom (decodePartial G h₀) :=
        mem_partialDom.mpr (by rw [hsome]; rfl)
      rw [hdom] at hmem
      exact (Finset.mem_filter.mp hmem).2
    cases hfind : H.find? (fun h ↦ decide (h.length = Y.length) && h.all fun p ↦ Y.contains p.1)
        with
    | none =>
      rcases hfind_ex with ⟨h, hh, htrue⟩
      have hfalse := List.find?_eq_none.mp hfind h hh
      rw [htrue] at hfalse
      exact absurd rfl hfalse
    | some h =>
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
      have hne : h ≠ [] := fun h0 ↦ hYne (List.eq_nil_of_length_eq_zero (hpred.1 ▸ h0 ▸ rfl))
      rw [selectRoundPart_of_le_of_find?_some hYk hne hfind, hpred.1]
      exact min_le_left _ _
  · push Not at hYk
    have hm_gt_k : k < Y.length := hYk
    have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC1
    have hn_pos : (0 : ℝ) < (G.n : ℝ) := by exact_mod_cast (show 0 < G.n by omega)
    have hm_pos : (0 : ℝ) < (Y.length : ℝ) := by exact_mod_cast (show 0 < Y.length by omega)
    have hceil1 : 2 * (C : ℝ) ^ 2 * (G.n : ℝ) ^ (1 - 2 * ε) ≤ ((k - 3 : ℕ) : ℝ) := by
      have h1 : ⌈2 * (C : ℝ) ^ 2 * (G.n : ℝ) ^ (1 - 2 * ε)⌉₊ ≤ k - 3 := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    set s := k - 3
    have hs1 : 1 ≤ s := by
      have : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by positivity) hceil1
      exact_mod_cast this
    have hk3 : 3 ≤ k := by omega
    have hm_ge_2C : (2 * (C : ℝ)) ^ (1 / ε) < (Y.length : ℝ) := by
      have hceil2 : (2 * (C : ℝ)) ^ (1 / ε) ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hk2)
      have hkm : (k : ℝ) < (Y.length : ℝ) := by exact_mod_cast hm_gt_k
      linarith
    have hCm_lt_half : (C : ℝ) * (Y.length : ℝ) ^ (1 - ε) < (Y.length : ℝ) / 2 := by
      have hpow : 2 * (C : ℝ) < (Y.length : ℝ) ^ ε := by
        have h1 := Real.rpow_lt_rpow (by positivity) hm_ge_2C hε0
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hε0.ne', Real.rpow_one] at h1
      have hsplit : (Y.length : ℝ) = (Y.length : ℝ) ^ (1 - ε) * (Y.length : ℝ) ^ ε := by
        rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_one]
      have hpos1 : 0 < (Y.length : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hm_pos _
      nlinarith
    set bestA := pickBestA G H Y s
    set partA := colorClosedNbhd G Y bestA
    set partB := greedyPack G H Y s
    have hsel_ge : max partA.length partB.length ≤ (selectRoundPart G k H Y).length := by
      rw [selectRoundPart_of_gt_ge_three hm_gt_k hk3]
      change max partA.length partB.length ≤
        (let rawPart := if decide (partB.length ≤ partA.length) then partA else partB
         if rawPart.isEmpty then [(Y.headD 0, 0)] else rawPart).length
      dsimp only
      split_ifs with hAB hE1 hE2
      · have hAB' : partB.length ≤ partA.length := of_decide_eq_true hAB
        have h0 : partA = [] := List.isEmpty_iff.mp hE1
        have hB0 : partB.length = 0 := by rw [h0] at hAB'; simpa using hAB'
        simp [h0, hB0]
      · exact max_le le_rfl (of_decide_eq_true hAB)
      · have hAB' : ¬ partB.length ≤ partA.length := fun h ↦ hAB (decide_eq_true h)
        have h0 : partB = [] := List.isEmpty_iff.mp hE2
        rw [h0] at hAB'
        simp at hAB'
      · have hAB' : ¬ partB.length ≤ partA.length := fun h ↦ hAB (decide_eq_true h)
        exact max_le (le_of_not_ge hAB') le_rfl
    suffices hgoal : (C : ℝ) * (Y.length : ℝ) ^ (1 - ε) ≤
        ((max partA.length partB.length : ℕ) : ℝ) by
      exact (min_le_right _ _).trans (hgoal.trans (by exact_mod_cast hsel_ge))
    by_cases hcaseA : ∃ h ∈ H, h.length = s ∧ (∀ p ∈ h, p.1 ∈ Y) ∧
        (C : ℝ) * (Y.length : ℝ) ^ (1 - ε) < ((closedNbhd G Y h).length : ℝ)
    · rcases hcaseA with ⟨h₀, hh₀, hlen₀, hh₀Y, hbig⟩
      rcases pickBestA_spec G H Y s with ⟨hbest_ok, hbest_ge⟩
      have hbest_pos : 0 < (closedNbhd G Y bestA).length :=
        lt_of_lt_of_le (by
          have : (0 : ℝ) < ((closedNbhd G Y h₀).length : ℝ) := lt_trans (by positivity) hbig
          exact_mod_cast this) (hbest_ge h₀ hh₀ hlen₀ hh₀Y)
      have hbest_mem : bestA ∈ H ∧ bestA.length = s ∧ ∀ p ∈ bestA, p.1 ∈ Y := by
        rcases hbest_ok with h0 | hok
        · have hbest0 : bestA = [] := h0
          rw [hbest0, closedNbhd_nil] at hbest_pos; simp at hbest_pos
        · exact hok
      have hlenA := (colorClosedNbhd_sound G hP hcol hYsub hbest_mem.1 hbest_mem.2.2 (by omega)).2
      have hle_A : (closedNbhd G Y h₀).length ≤ partA.length := by
        rw [hlenA]; exact hbest_ge h₀ hh₀ hlen₀ hh₀Y
      have hle_max : partA.length ≤ max partA.length partB.length := le_max_left _ _
      exact le_trans hbig.le (by exact_mod_cast (hle_A.trans hle_max))
    · push Not at hcaseA
      by_cases hsmall : Y.length ≤ 2 * s
      · rcases (greedyPack_sound_and_size G hP hcol hYsub hs1 (by omega)).2
            ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε)) hcaseA with ⟨t, htlen, htbound⟩
        have ht1 : 1 ≤ t := by
          by_contra ht0
          have ht0' : t = 0 := by omega
          rw [ht0'] at htbound
          simp only [Nat.cast_zero, zero_mul, add_zero] at htbound
          have : (s : ℝ) < (Y.length : ℝ) := by exact_mod_cast (show s < Y.length by omega)
          linarith
        have hpartB_ge_s : s ≤ partB.length := by rw [htlen]; exact Nat.le_mul_of_pos_left s ht1
        have hs_half : (Y.length : ℝ) / 2 ≤ (s : ℝ) := by
          have : (Y.length : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hsmall
          linarith
        have hle_max : partB.length ≤ max partA.length partB.length := le_max_right _ _
        have hR : (s : ℝ) ≤ ((max partA.length partB.length : ℕ) : ℝ) := by
          exact_mod_cast (hpartB_ge_s.trans hle_max)
        linarith
      · push Not at hsmall
        rcases (greedyPack_sound_and_size G hP hcol hYsub hs1 (by omega)).2
            ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε)) hcaseA with ⟨t, htlen, htbound⟩
        have hhalf_lt : (Y.length : ℝ) / 2 < (t : ℝ) * ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε)) := by
          have hs_lt : (s : ℝ) < (Y.length : ℝ) / 2 := by
            have : 2 * (s : ℝ) < (Y.length : ℝ) := by exact_mod_cast hsmall
            linarith
          linarith
        have hpow_le : (Y.length : ℝ) ^ (1 - 2 * ε) ≤ (G.n : ℝ) ^ (1 - 2 * ε) :=
          Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hm_le_n) (by linarith)
        have hs_ge_m : 2 * (C : ℝ) ^ 2 * (Y.length : ℝ) ^ (1 - 2 * ε) ≤ (s : ℝ) :=
          (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans hceil1
        have hts_ge : (C : ℝ) * (Y.length : ℝ) ^ (1 - ε) ≤ (t : ℝ) * (s : ℝ) := by
          have h1 : (Y.length : ℝ) / 2 * (2 * (C : ℝ) ^ 2 * (Y.length : ℝ) ^ (1 - 2 * ε)) ≤
              (t : ℝ) * ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε)) * (s : ℝ) :=
            mul_le_mul hhalf_lt.le hs_ge_m (by positivity) (by positivity)
          have hpow_eq : (Y.length : ℝ) * (Y.length : ℝ) ^ (1 - 2 * ε) =
              (Y.length : ℝ) ^ (1 - ε) * (Y.length : ℝ) ^ (1 - ε) := by
            rw [← Real.rpow_add hm_pos,
              show (Y.length : ℝ) * (Y.length : ℝ) ^ (1 - 2 * ε) =
                (Y.length : ℝ) ^ (1 : ℝ) * (Y.length : ℝ) ^ (1 - 2 * ε) by rw [Real.rpow_one],
              ← Real.rpow_add hm_pos]
            congr 1; ring
          have hpos_fac : 0 < (C : ℝ) * (Y.length : ℝ) ^ (1 - ε) := by positivity
          have h2 : ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε)) * ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε)) ≤
              ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε)) * ((t : ℝ) * (s : ℝ)) := by
            calc
              ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε)) * ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε))
                  = (C : ℝ) ^ 2 * ((Y.length : ℝ) ^ (1 - ε) * (Y.length : ℝ) ^ (1 - ε)) := by ring
              _ = (C : ℝ) ^ 2 * ((Y.length : ℝ) * (Y.length : ℝ) ^ (1 - 2 * ε)) := by rw [hpow_eq]
              _ = (Y.length : ℝ) / 2 * (2 * (C : ℝ) ^ 2 * (Y.length : ℝ) ^ (1 - 2 * ε)) := by ring
              _ ≤ (t : ℝ) * ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε)) * (s : ℝ) := h1
              _ = ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε)) * ((t : ℝ) * (s : ℝ)) := by ring
          exact le_of_mul_le_mul_left h2 hpos_fac
        have hle_max : partB.length ≤ max partA.length partB.length := le_max_right _ _
        have hB_eq : (partB.length : ℝ) = (t : ℝ) * (s : ℝ) := by
          rw [htlen]; push_cast; ring
        have hR : (partB.length : ℝ) ≤ ((max partA.length partB.length : ℕ) : ℝ) := by
          exact_mod_cast hle_max
        linarith

private theorem colorRoundStep_offset_bound (G : UGraphInstance) {ε : ℝ}
    (hε0 : 0 < ε) (hεhalf : ε < 1 / 2) {C : ℕ} (hC1 : 1 ≤ C) {k P : ℕ}
    (hk1 : 3 + ⌈2 * (C : ℝ) ^ 2 * (G.n : ℝ) ^ (1 - 2 * ε)⌉₊ ≤ k)
    (hk2 : ⌈(2 * (C : ℝ)) ^ (1 / ε)⌉₊ ≤ k)
    (hP : (3 * G.n + 1) ^ min k G.n ≤ P)
    (hcol : HasHom (RelStructure.ofSimpleGraph G.graph) (completeGraphStruct 3)) :
    let H := computeStrategy G k P
    ∀ (steps : ℕ) (Y : List ℕ) (col : PartialCol) (off : ℕ),
      Y <+ List.range G.n → Y ≠ [] →
      (((colorRoundStep G k H)^[steps] ((Y, col), off)).2 : ℝ) - (off : ℝ) ≤
        3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) * (Y.length : ℝ) ^ ε +
          3 * ((Nat.log 2 Y.length : ℝ) + 2) := by
  set H := computeStrategy G k P
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC1
  have h2ε_gt : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε0
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ε - 1 := sub_pos.mpr h2ε_gt
  have hstep : ∀ (Y : List ℕ) (col : PartialCol) (off : ℕ),
      Y <+ List.range G.n → Y ≠ [] →
      let st' := colorRoundStep G k H ((Y, col), off)
      st'.1.1 <+ List.range G.n ∧
      st'.1.1.length < Y.length ∧
      (st'.1.1.length : ℝ) ≤
        (Y.length : ℝ) - min (Y.length : ℝ) ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε)) ∧
      st'.2 = off + 3 := by
    intro Y col off hYsub hYne
    rw [colorRoundStep_of_ne_nil G k H hYne]
    dsimp only
    have hYnodup : Y.Nodup := hYsub.nodup List.nodup_range
    have hsz := selectRoundPart_size_lower_bound G hε0 hεhalf hC1 hk1 hk2 hP hcol hYsub hYne
    rcases selectRoundPart_proper_and_nonempty G hP hcol hYsub hYne with
      ⟨⟨hpnodup, hpdom, _⟩, hpart_pos⟩
    set part := selectRoundPart G k H Y
    have hfilt_eq : part.filter (fun p ↦ Y.contains p.1) = part :=
      List.filter_eq_self.mpr fun p hp ↦ List.contains_iff_mem.mpr (hpdom p hp).1
    set Y' := Y.filter fun v ↦
      !(((part.filter fun p ↦ Y.contains p.1).map fun p ↦ (p.1, off + p.2 % 3)).any
        fun p ↦ decide (p.1 = v))
    have hY'card : Y'.length + part.length = Y.length := by
      have hY'nodup : Y'.Nodup := List.filter_sublist.nodup hYnodup
      have hY'_mem : ∀ v, v ∈ Y' ↔ v ∈ Y ∧ ∀ p ∈ part, p.1 ≠ v := fun v ↦ by
        simp only [Y', hfilt_eq, List.mem_filter, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          List.any_eq_true, List.mem_map, decide_eq_true_eq, not_exists, not_and]
        constructor
        · rintro ⟨hv, hno⟩; exact ⟨hv, fun p hp heq ↦ hno (p.1, off + p.2 % 3) ⟨p, hp, rfl⟩ heq⟩
        · rintro ⟨hv, hno⟩; refine ⟨hv, ?_⟩; rintro _ ⟨p, hp, rfl⟩ heq; exact hno p hp heq
      have hu : Y'.toFinset ∪ (part.map Prod.fst).toFinset = Y.toFinset := by
        ext v
        simp only [Finset.mem_union, List.mem_toFinset, hY'_mem, List.mem_map]
        constructor
        · rintro (⟨hv, _⟩ | ⟨p, hp, rfl⟩)
          · exact hv
          · exact (hpdom p hp).1
        · intro hv
          by_cases hex : ∃ p ∈ part, p.1 = v
          · exact Or.inr hex
          · exact Or.inl ⟨hv, fun p hp heq ↦ hex ⟨p, hp, heq⟩⟩
      have hd : Disjoint Y'.toFinset (part.map Prod.fst).toFinset := by
        refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
        rw [List.mem_toFinset, hY'_mem] at hv1
        rw [List.mem_toFinset, List.mem_map] at hv2
        rcases hv2 with ⟨p, hp, rfl⟩
        exact hv1.2 p hp rfl
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, List.toFinset_card_of_nodup hY'nodup,
        List.toFinset_card_of_nodup hpnodup, List.length_map,
        List.toFinset_card_of_nodup hYnodup] at hc
      exact hc
    refine ⟨List.filter_sublist.trans hYsub, by omega, ?_, rfl⟩
    have hR : (Y'.length : ℝ) + (part.length : ℝ) = (Y.length : ℝ) := by exact_mod_cast hY'card
    linarith
  have hhalve : ∀ (m₀ : ℕ), 1 ≤ m₀ → ∀ (steps : ℕ) (Y : List ℕ) (col : PartialCol) (off : ℕ),
      Y <+ List.range G.n → Y.length ≤ m₀ →
      ∃ (steps' : ℕ) (Y' : List ℕ) (col' : PartialCol) (off' : ℕ),
        steps' ≤ steps ∧
        ((colorRoundStep G k H)^[steps] ((Y, col), off) =
          (colorRoundStep G k H)^[steps'] ((Y', col'), off')) ∧
        Y' <+ List.range G.n ∧
        (steps' = 0 ∨ Y'.length ≤ m₀ / 2) ∧
        (off' : ℝ) - (off : ℝ) ≤
          3 * (max 0 ((Y.length : ℝ) - (m₀ : ℝ) / 2) /
            ((C : ℝ) * ((m₀ : ℝ) / 2) ^ (1 - ε))) +
          (if Y.length ≤ m₀ / 2 then (0 : ℝ) else 3) := by
    intro m₀ hm₀ steps
    induction steps with
    | zero =>
      intro Y col off hYsub _
      refine ⟨0, Y, col, off, le_rfl, rfl, hYsub, Or.inl rfl, ?_⟩
      have hstep_pos : (0 : ℝ) < (C : ℝ) * ((m₀ : ℝ) / 2) ^ (1 - ε) := by
        have : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
        positivity
      have hnn : 0 ≤ max 0 ((Y.length : ℝ) - (m₀ : ℝ) / 2) /
          ((C : ℝ) * ((m₀ : ℝ) / 2) ^ (1 - ε)) :=
        div_nonneg (le_max_left _ _) hstep_pos.le
      split_ifs <;> linarith
    | succ steps ih =>
      intro Y col off hYsub hYm₀
      have hm₀pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm₀
      let step : ℝ := (C : ℝ) * ((m₀ : ℝ) / 2) ^ (1 - ε)
      have hstep_pos : 0 < step := by dsimp only [step]; positivity
      by_cases hhalf : Y.length ≤ m₀ / 2
      · refine ⟨steps + 1, Y, col, off, le_rfl, rfl, hYsub, Or.inr hhalf, ?_⟩
        simp only [hhalf, ite_true, sub_self, add_zero]
        have hnn : 0 ≤ max 0 ((Y.length : ℝ) - (m₀ : ℝ) / 2) / step :=
          div_nonneg (le_max_left _ _) hstep_pos.le
        linarith
      · push Not at hhalf
        have hYne : Y ≠ [] := fun h0 ↦ by rw [h0] at hhalf; simp at hhalf
        rcases hstep Y col off hYsub hYne with ⟨hY1sub, hY1lt, hY1drop, hoff1⟩
        set st1 := colorRoundStep G k H ((Y, col), off) with hst1_def
        have hiter_eq : (colorRoundStep G k H)^[steps + 1] ((Y, col), off) =
            (colorRoundStep G k H)^[steps] ((st1.1.1, st1.1.2), st1.2) := by
          rw [Function.iterate_succ_apply, ← hst1_def]
        obtain ⟨steps', Y', col', off', hst_le, heq', hY'sub, hdone, hoff'⟩ :=
          ih st1.1.1 st1.1.2 st1.2 hY1sub (by omega)
        refine ⟨steps', Y', col', off', Nat.le_succ_of_le hst_le, hiter_eq.trans heq',
          hY'sub, hdone, ?_⟩
        have hnotY : ¬ Y.length ≤ m₀ / 2 := by omega
        simp only [hnotY, ite_false]
        have hoff1R : (st1.2 : ℝ) = (off : ℝ) + 3 := by exact_mod_cast hoff1
        by_cases hY1half : st1.1.1.length ≤ m₀ / 2
        · simp only [hY1half, ite_true, add_zero] at hoff'
          have hY1R : (st1.1.1.length : ℝ) ≤ (m₀ : ℝ) / 2 := by
            have hnat : 2 * st1.1.1.length ≤ m₀ := by omega
            have hR : (2 : ℝ) * (st1.1.1.length : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hnat
            linarith
          have hmax0 : max (0 : ℝ) ((st1.1.1.length : ℝ) - (m₀ : ℝ) / 2) = 0 :=
            max_eq_left (by linarith)
          rw [hmax0, zero_div, mul_zero] at hoff'
          have hnn : 0 ≤ max 0 ((Y.length : ℝ) - (m₀ : ℝ) / 2) / step :=
            div_nonneg (le_max_left _ _) hstep_pos.le
          linarith
        · simp only [hY1half, ite_false] at hoff'
          have hYR : (m₀ : ℝ) / 2 < (Y.length : ℝ) := by
            have hnat : m₀ < 2 * Y.length := by omega
            have hR : (m₀ : ℝ) < 2 * (Y.length : ℝ) := by exact_mod_cast hnat
            linarith
          have hY1R : (m₀ : ℝ) / 2 < (st1.1.1.length : ℝ) := by
            have hnat : m₀ < 2 * st1.1.1.length := by omega
            have hR : (m₀ : ℝ) < 2 * (st1.1.1.length : ℝ) := by exact_mod_cast hnat
            linarith
          have hmin_ge : step ≤ min (Y.length : ℝ) ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε)) := by
            rcases min_cases (Y.length : ℝ) ((C : ℝ) * (Y.length : ℝ) ^ (1 - ε)) with
              ⟨heq, _⟩ | ⟨heq, _⟩
            · rw [heq] at hY1drop
              have : (st1.1.1.length : ℝ) ≤ 0 := by linarith
              linarith
            · rw [heq]
              have hpow : ((m₀ : ℝ) / 2) ^ (1 - ε) ≤ (Y.length : ℝ) ^ (1 - ε) :=
                Real.rpow_le_rpow (by positivity) hYR.le (by linarith)
              exact mul_le_mul_of_nonneg_left hpow hCpos.le
          have hmaxY : max (0 : ℝ) ((Y.length : ℝ) - (m₀ : ℝ) / 2) =
              (Y.length : ℝ) - (m₀ : ℝ) / 2 := max_eq_right (by linarith)
          have hmaxY1 : max (0 : ℝ) ((st1.1.1.length : ℝ) - (m₀ : ℝ) / 2) =
              (st1.1.1.length : ℝ) - (m₀ : ℝ) / 2 := max_eq_right (by linarith)
          rw [hmaxY]
          rw [hmaxY1] at hoff'
          have hdiv_le : ((st1.1.1.length : ℝ) - (m₀ : ℝ) / 2) / step ≤
              ((Y.length : ℝ) - (m₀ : ℝ) / 2) / step - 1 := by
            rw [show ((Y.length : ℝ) - (m₀ : ℝ) / 2) / step - 1 =
              ((Y.length : ℝ) - (m₀ : ℝ) / 2 - step) / step by field_simp [hstep_pos.ne']]
            exact div_le_div_of_nonneg_right (by linarith) hstep_pos.le
          linarith
  have hmain : ∀ (m : ℕ), 1 ≤ m → ∀ (steps : ℕ) (Y : List ℕ) (col : PartialCol) (off : ℕ),
      Y <+ List.range G.n → Y.length = m →
      (((colorRoundStep G k H)^[steps] ((Y, col), off)).2 : ℝ) - (off : ℝ) ≤
        3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) * (m : ℝ) ^ ε +
          3 * ((Nat.log 2 m : ℝ) + 2) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm1 steps Y col off hYsub hYm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      obtain ⟨steps', Y', col', off', _, heq', hY'sub, hdone, hoff1⟩ :=
        hhalve m hm1 steps Y col off hYsub (le_of_eq hYm)
      rw [hYm] at hoff1
      have hnotm : ¬ m ≤ m / 2 := by omega
      simp only [hnotm, ite_false] at hoff1
      have hmax_m : max (0 : ℝ) ((m : ℝ) - (m : ℝ) / 2) = (m : ℝ) / 2 := by
        rw [show (m : ℝ) - (m : ℝ) / 2 = (m : ℝ) / 2 by ring]
        exact max_eq_right (by positivity)
      rw [hmax_m] at hoff1
      have hstep_simp : ((m : ℝ) / 2) / ((C : ℝ) * ((m : ℝ) / 2) ^ (1 - ε)) =
          (m : ℝ) ^ ε / ((C : ℝ) * (2 : ℝ) ^ ε) := by
        have hhalf_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
        have hsplit : (m : ℝ) / 2 = ((m : ℝ) / 2) ^ ε * ((m : ℝ) / 2) ^ (1 - ε) := by
          rw [← Real.rpow_add hhalf_pos, add_sub_cancel, Real.rpow_one]
        have hdiv : ((m : ℝ) / 2) ^ ε = (m : ℝ) ^ ε / (2 : ℝ) ^ ε :=
          Real.div_rpow hmpos.le (by norm_num) ε
        have hpow_ne : ((m : ℝ) / 2) ^ (1 - ε) ≠ 0 :=
          (Real.rpow_pos_of_pos hhalf_pos (1 - ε)).ne'
        calc
          ((m : ℝ) / 2) / ((C : ℝ) * ((m : ℝ) / 2) ^ (1 - ε))
              = (((m : ℝ) / 2) ^ ε * ((m : ℝ) / 2) ^ (1 - ε)) /
                  ((C : ℝ) * ((m : ℝ) / 2) ^ (1 - ε)) := by rw [← hsplit]
          _ = ((m : ℝ) / 2) ^ ε / (C : ℝ) := mul_div_mul_right _ _ hpow_ne
          _ = ((m : ℝ) ^ ε / (2 : ℝ) ^ ε) / (C : ℝ) := by rw [hdiv]
          _ = (m : ℝ) ^ ε / ((C : ℝ) * (2 : ℝ) ^ ε) := by
                rw [div_div, mul_comm ((2 : ℝ) ^ ε)]
      rw [hstep_simp] at hoff1
      rw [heq']
      have hfrac_le : 3 * ((m : ℝ) ^ ε / ((C : ℝ) * (2 : ℝ) ^ ε)) ≤
          3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) * (m : ℝ) ^ ε := by
        rw [show 3 * ((m : ℝ) ^ ε / ((C : ℝ) * (2 : ℝ) ^ ε)) =
          3 / ((C : ℝ) * (2 : ℝ) ^ ε) * (m : ℝ) ^ ε by ring]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hCpos hden_pos) ?_
        exact mul_le_mul_of_nonneg_left (by linarith) hCpos.le
      rcases hdone with rfl | hY'half
      · simp only [Function.iterate_zero_apply]
        have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
        linarith
      · rcases Nat.eq_zero_or_pos Y'.length with hY'0 | hY'pos
        · have hnil : Y' = [] := List.eq_nil_of_length_eq_zero hY'0
          have hconst : ∀ j, ((colorRoundStep G k H)^[j] (([], col'), off')).2 = off' := fun j ↦ by
            induction j with
            | zero => rfl
            | succ j ihj =>
              rw [Function.iterate_succ_apply, colorRoundStep_nil]
              exact ihj
          rw [hnil, hconst]
          have hlog_nn : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
          linarith
        · have hY'lt : Y'.length < m := by omega
          have hoff2 := ih Y'.length hY'lt hY'pos steps' Y' col' off' hY'sub rfl
          have hY'R : (Y'.length : ℝ) ≤ (m : ℝ) / 2 := by
            have hnat : 2 * Y'.length ≤ m := by omega
            have hR : (2 : ℝ) * (Y'.length : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
            linarith
          have hY'pow : (Y'.length : ℝ) ^ ε ≤ (m : ℝ) ^ ε / (2 : ℝ) ^ ε := by
            calc
              (Y'.length : ℝ) ^ ε ≤ ((m : ℝ) / 2) ^ ε :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hY'R hε0.le
              _ = (m : ℝ) ^ ε / (2 : ℝ) ^ ε := Real.div_rpow hmpos.le (by norm_num) ε
          have hlog_step : Nat.log 2 Y'.length + 1 ≤ Nat.log 2 m := by
            refine Nat.le_log_of_pow_le (by norm_num) ?_
            calc
              2 ^ (Nat.log 2 Y'.length + 1) = 2 * 2 ^ (Nat.log 2 Y'.length) := by rw [pow_succ']
              _ ≤ 2 * Y'.length := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
              _ ≤ m := by omega
          have hlog_R : (Nat.log 2 Y'.length : ℝ) + 1 ≤ (Nat.log 2 m : ℝ) := by
            exact_mod_cast hlog_step
          have hcoeff : 3 * ((m : ℝ) ^ ε / ((C : ℝ) * (2 : ℝ) ^ ε)) +
              3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) * ((m : ℝ) ^ ε / (2 : ℝ) ^ ε) =
              3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) * (m : ℝ) ^ ε := by
            have h2ε_ne : (2 : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) ε).ne'
            field_simp [hCpos.ne', hden_pos.ne', h2ε_ne]
            ring
          have hoff2' : (((colorRoundStep G k H)^[steps'] ((Y', col'), off')).2 : ℝ) -
              (off' : ℝ) ≤
              3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) * ((m : ℝ) ^ ε / (2 : ℝ) ^ ε) +
              3 * ((Nat.log 2 Y'.length : ℝ) + 2) := by
            have hmul := mul_le_mul_of_nonneg_left hY'pow
              (by positivity : (0 : ℝ) ≤ 3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)))
            linarith
          linarith
  dsimp only
  intro steps Y col off hYsub hYne
  exact hmain Y.length (List.length_pos_of_ne_nil hYne) steps Y col off hYsub rfl

private theorem colorGraphPadded_proper_q {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (q : ℕ → ℕ) (hq3 : ∀ n, 1 ≤ n → 3 ≤ q n)
    (hq_lower : ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N_q : ℕ, ∀ n ≥ N_q, c₁ * (n : ℝ) ^ ε ≤ (q n : ℝ)) :
    ∃ (A B : ℕ), 1 ≤ A ∧
      ∀ (G : UGraphInstance) (k P : ℕ),
        A * ⌈(G.n : ℝ) ^ (1 - 2 * ε)⌉₊ + B ≤ k →
        (3 * G.n + 1) ^ min k G.n ≤ P →
        HasHom (RelStructure.ofSimpleGraph G.graph) (completeGraphStruct 3) →
        IsProperColoringList G (q G.n) (colorGraphPadded G k P) := by
  rcases hq_lower with ⟨c₁, hc₁, N_q, hNq⟩
  have h2ε_gt : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε0
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ε - 1 := sub_pos.mpr h2ε_gt
  let C : ℕ := max 1 (⌈6 / (c₁ * ((2 : ℝ) ^ ε - 1))⌉₊ + 1)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC1
  have hC_bound : 3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) ≤ c₁ / 2 := by
    have hCge : 6 / (c₁ * ((2 : ℝ) ^ ε - 1)) ≤ (C : ℝ) := by
      have h1 : ⌈6 / (c₁ * ((2 : ℝ) ^ ε - 1))⌉₊ ≤ C :=
        le_trans (Nat.le_succ _) (le_max_right _ _)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hmul : 6 ≤ (C : ℝ) * (c₁ * ((2 : ℝ) ^ ε - 1)) := by
      have hpos : 0 < c₁ * ((2 : ℝ) ^ ε - 1) := mul_pos hc₁ hden_pos
      have := (div_le_iff₀ hpos).mp hCge
      linarith
    rw [div_le_div_iff₀ (mul_pos hCpos hden_pos) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlog_asymp : ∃ N₁ : ℕ, ∀ n ≥ N₁,
      3 * ((Nat.log 2 n : ℝ) + 2) ≤ (c₁ / 2) * (n : ℝ) ^ ε := by
    let K : ℝ := 3 * (4 / (ε * Real.log 2) + 2)
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * K / c₁) ^ (2 / ε))
    refine ⟨max N₁ 2, fun n hn ↦ ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog_le : (Nat.log 2 n : ℝ) ≤ (4 / (ε * Real.log 2)) * (n : ℝ) ^ (ε / 2) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        have h := Real.log_le_log (by positivity) hpow
        rwa [Real.log_pow] at h
      have hlog2 := log_le_rpow_div hnpos (show 0 < ε / 2 by linarith)
      have h1 : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr hlog1
      have h2 : Real.log (n : ℝ) / Real.log 2 ≤ (n : ℝ) ^ (ε / 2) / (ε / 2) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog2 hlog2_pos.le
      have h3 : (n : ℝ) ^ (ε / 2) / (ε / 2) / Real.log 2 ≤
          4 / (ε * Real.log 2) * (n : ℝ) ^ (ε / 2) := by
        have heq : (n : ℝ) ^ (ε / 2) / (ε / 2) / Real.log 2 =
            2 / (ε * Real.log 2) * (n : ℝ) ^ (ε / 2) := by
          field_simp [hε0.ne', hlog2_pos.ne']
        rw [heq]
        have hpos : 0 ≤ (n : ℝ) ^ (ε / 2) / (ε * Real.log 2) := by positivity
        have : 2 / (ε * Real.log 2) * (n : ℝ) ^ (ε / 2) =
            2 * ((n : ℝ) ^ (ε / 2) / (ε * Real.log 2)) := by ring
        have : 4 / (ε * Real.log 2) * (n : ℝ) ^ (ε / 2) =
            4 * ((n : ℝ) ^ (ε / 2) / (ε * Real.log 2)) := by ring
        linarith
      linarith
    have h1_le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 2) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
    have hK_le : 3 * ((Nat.log 2 n : ℝ) + 2) ≤ K * (n : ℝ) ^ (ε / 2) := by
      dsimp only [K]; nlinarith
    have hn_gt : (2 * K / c₁) ^ (2 / ε) < (n : ℝ) :=
      lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (le_max_left _ _) hn)
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    have hpow_gt : 2 * K / c₁ < (n : ℝ) ^ (ε / 2) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hn_gt (show 0 < ε / 2 by linarith)
      rwa [← Real.rpow_mul (by positivity),
        show 2 / ε * (ε / 2) = 1 by field_simp [hε0.ne'], Real.rpow_one] at h1
    have hK_c1 : K ≤ (c₁ / 2) * (n : ℝ) ^ (ε / 2) := by
      have h1 := (div_lt_iff₀ hc₁).mp hpow_gt
      linarith
    have hsplit : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
      rw [← Real.rpow_add hnpos]; congr 1; ring
    calc
      3 * ((Nat.log 2 n : ℝ) + 2) ≤ K * (n : ℝ) ^ (ε / 2) := hK_le
      _ ≤ ((c₁ / 2) * (n : ℝ) ^ (ε / 2)) * (n : ℝ) ^ (ε / 2) :=
            mul_le_mul_of_nonneg_right hK_c1 (by positivity)
      _ = (c₁ / 2) * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
      _ = (c₁ / 2) * (n : ℝ) ^ ε := by rw [hsplit]
  rcases hlog_asymp with ⟨N₁, hN₁⟩
  let n₀ : ℕ := max (max N_q N₁) (max 2 ⌈(2 * (C : ℝ)) ^ (1 / ε)⌉₊)
  refine ⟨2 * C ^ 2 + 1, n₀ + 3, by omega, fun G k P hk hP hcol ↦ ?_⟩
  rcases colorGraphPadded_proper G hP hcol with ⟨hYempty, hlen_eq, hlt_off, hadj_ne⟩
  rcases Nat.eq_zero_or_pos G.n with hn0 | hnpos
  · refine ⟨hlen_eq, fun v ↦ absurd v.2 (by omega), fun u _ _ ↦ absurd u.2 (by omega)⟩
  by_cases hn_small : G.n < n₀
  · set H := computeStrategy G k P
    have hY0k : (List.range G.n).length ≤ k := by rw [List.length_range]; omega
    have hround1 : (colorRoundStep G k H ((List.range G.n, []), 0)).1.1 = [] ∧
        (colorRoundStep G k H ((List.range G.n, []), 0)).2 = 3 := by
      have hYne : List.range G.n ≠ [] := by
        intro h0; have := congrArg List.length h0; simp at this; omega
      have hE : (List.range G.n).isEmpty = false := by cases hR : List.range G.n <;> simp_all
      rcases computeStrategy_isKStrategy G hP hcol with ⟨hvalid, hstrat⟩
      obtain ⟨g, ⟨h₀, hh₀, rfl⟩, _, hdom⟩ :=
        hstrat.extend_finset hstrat.empty_mem Finset.univ (by simp; omega)
      rw [partialDom_none, Finset.empty_union] at hdom
      have hvh₀ := (hvalid h₀ hh₀).1
      have hfind_ex : ∃ h ∈ H,
          (decide (h.length = (List.range G.n).length) &&
            h.all fun p ↦ (List.range G.n).contains p.1) = true := by
        refine ⟨h₀, hh₀, ?_⟩
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq,
          List.length_range, List.mem_range]
        exact ⟨by
          have h1 := length_encodePartial G (decodePartial G h₀)
          rw [encode_decodePartial hvh₀, hdom, Finset.card_univ, Fintype.card_fin] at h1
          exact h1, fun p hp ↦ (hvh₀.2.1 p hp).1⟩
      rw [colorRoundStep_of_ne_nil G k H hYne]
      dsimp only
      cases hfind : H.find? (fun h ↦ decide (h.length = (List.range G.n).length) &&
          h.all fun p ↦ (List.range G.n).contains p.1) with
      | none =>
        rcases hfind_ex with ⟨h, hh, htrue⟩
        have hfalse := List.find?_eq_none.mp hfind h hh
        rw [htrue] at hfalse
        exact absurd rfl hfalse
      | some h =>
        have hh := List.mem_of_find?_eq_some hfind
        have hvh := (hvalid h hh).1
        have hpred := List.find?_some hfind
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
          decide_eq_true_eq, List.length_range, List.mem_range] at hpred
        have hne : h ≠ [] := fun h0 ↦ by rw [h0] at hpred; simp at hpred; omega
        rw [selectRoundPart_of_le_of_find?_some hY0k hne hfind]
        refine ⟨?_, rfl⟩
        have hnodup : (h.map Prod.fst).Nodup := nodup_map_fst_of_pairwise_lt hvh.1
        have hsub : (h.map Prod.fst).toFinset ⊆ (List.range G.n).toFinset := by
          intro v hv
          rw [List.mem_toFinset, List.mem_map] at hv
          rcases hv with ⟨p, hp, rfl⟩
          exact List.mem_toFinset.mpr (List.mem_range.mpr (hpred.2 p hp))
        have hcard_eq : (h.map Prod.fst).toFinset.card = (List.range G.n).toFinset.card := by
          rw [List.toFinset_card_of_nodup hnodup, List.length_map, hpred.1,
            List.toFinset_card_of_nodup List.nodup_range, List.length_range]
        have hfin_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
        refine List.filter_eq_nil_iff.mpr fun v hv ↦ ?_
        have hv_in : v ∈ h.map Prod.fst :=
          List.mem_toFinset.mp (hfin_eq.symm ▸ List.mem_toFinset.mpr hv)
        rw [List.mem_map] at hv_in
        rcases hv_in with ⟨p, hp, rfl⟩
        simp only [Bool.not_eq_true', Bool.eq_false_iff, not_not, List.any_eq_true,
          List.mem_map, List.mem_filter, List.contains_iff_mem, decide_eq_true_eq]
        exact ⟨(p.1, 0 + p.2 % 3), ⟨p, ⟨hp, hv⟩, rfl⟩, rfl⟩
    have hoff_eq3 : ((colorRoundStep G k H)^[G.n] ((List.range G.n, []), 0)).2 = 3 := by
      have hGn : G.n = (G.n - 1) + 1 := by omega
      have hconst : ∀ j (col : PartialCol) (off : ℕ),
          ((colorRoundStep G k H)^[j] (([], col), off)).2 = off := fun j ↦ by
        induction j with
        | zero => intro _ _; rfl
        | succ j ihj =>
          intro col off
          rw [Function.iterate_succ_apply, colorRoundStep_nil]
          exact ihj col off
      have h1eq : colorRoundStep G k H ((List.range G.n, []), 0) =
          (([], (colorRoundStep G k H ((List.range G.n, []), 0)).1.2), 3) := by
        ext <;> simp [hround1.1, hround1.2]
      calc
        ((colorRoundStep G k H)^[G.n] ((List.range G.n, []), 0)).2
            = ((colorRoundStep G k H)^[(G.n - 1) + 1] ((List.range G.n, []), 0)).2 := by
              rw [← hGn]
        _ = ((colorRoundStep G k H)^[G.n - 1]
              (colorRoundStep G k H ((List.range G.n, []), 0))).2 := by
              rw [Function.iterate_succ_apply]
        _ = 3 := by rw [h1eq, hconst]
    refine ⟨hlen_eq, fun v ↦ ?_, hadj_ne⟩
    have hlt := hlt_off v
    rw [hoff_eq3] at hlt
    exact lt_of_lt_of_le hlt (hq3 G.n hnpos)
  · push Not at hn_small
    have hk1 : 3 + ⌈2 * (C : ℝ) ^ 2 * (G.n : ℝ) ^ (1 - 2 * ε)⌉₊ ≤ k := by
      have hceil_le : ⌈2 * (C : ℝ) ^ 2 * (G.n : ℝ) ^ (1 - 2 * ε)⌉₊ ≤
          2 * C ^ 2 * ⌈(G.n : ℝ) ^ (1 - 2 * ε)⌉₊ := by
        refine Nat.ceil_le.mpr ?_
        push_cast
        have := Nat.le_ceil ((G.n : ℝ) ^ (1 - 2 * ε))
        nlinarith [sq_nonneg (C : ℝ)]
      have h1 : 2 * C ^ 2 * ⌈(G.n : ℝ) ^ (1 - 2 * ε)⌉₊ ≤
          (2 * C ^ 2 + 1) * ⌈(G.n : ℝ) ^ (1 - 2 * ε)⌉₊ :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hk2 : ⌈(2 * (C : ℝ)) ^ (1 / ε)⌉₊ ≤ k := by
      have : ⌈(2 * (C : ℝ)) ^ (1 / ε)⌉₊ ≤ n₀ :=
        le_trans (le_max_right 2 _) (le_max_right _ _)
      omega
    have hYne : List.range G.n ≠ [] := by
      intro h0; have := congrArg List.length h0; simp at this; omega
    have hoff_bound := colorRoundStep_offset_bound G hε0 hεhalf hC1 hk1 hk2 hP hcol
      G.n (List.range G.n) [] 0 (List.Sublist.refl _) hYne
    simp only [Nat.cast_zero, sub_zero, List.length_range] at hoff_bound
    have hnNq : N_q ≤ G.n := by omega
    have hnN1 : N₁ ≤ G.n := by omega
    have hterm1 : 3 / ((C : ℝ) * ((2 : ℝ) ^ ε - 1)) * (G.n : ℝ) ^ ε ≤ (c₁ / 2) * (G.n : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_right hC_bound (by positivity)
    have hterm2 : 3 * ((Nat.log 2 G.n : ℝ) + 2) ≤ (c₁ / 2) * (G.n : ℝ) ^ ε := hN₁ G.n hnN1
    have hqn_ge : c₁ * (G.n : ℝ) ^ ε ≤ (q G.n : ℝ) := hNq G.n hnNq
    have hoff_le_q :
        ((colorRoundStep G k (computeStrategy G k P))^[G.n] ((List.range G.n, []), 0)).2 ≤
          q G.n := by
      have hR :
          (((colorRoundStep G k (computeStrategy G k P))^[G.n] ((List.range G.n, []), 0)).2 : ℝ) ≤
            (q G.n : ℝ) := by linarith
      exact_mod_cast hR
    exact ⟨hlen_eq, fun v ↦ lt_of_lt_of_le (hlt_off v) hoff_le_q, hadj_ne⟩

/-! ### Multi-Tape Turing-Machine Subexponential Time & Space Theorems (Theorem 7) -/

private theorem mul_two_pow_mul_poly_le {C D E L : ℕ} :
    C * 2 ^ (D * E) * (L + 1) ^ D ≤
      2 ^ (C + D * E + D * (Nat.log 2 (L + 1) + 1)) := by
  have hC : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
  have hL : (L + 1) ^ D ≤ 2 ^ (D * (Nat.log 2 (L + 1) + 1)) := by
    calc
      (L + 1) ^ D ≤ (2 ^ (Nat.log 2 (L + 1) + 1)) ^ D :=
        Nat.pow_le_pow_left (le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (L + 1))) D
      _ = 2 ^ ((Nat.log 2 (L + 1) + 1) * D) := (Nat.pow_mul _ _ _).symm
      _ = 2 ^ (D * (Nat.log 2 (L + 1) + 1)) := by rw [Nat.mul_comm]
  calc
    C * 2 ^ (D * E) * (L + 1) ^ D
        ≤ 2 ^ C * 2 ^ (D * E) * 2 ^ (D * (Nat.log 2 (L + 1) + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) hL
    _ = 2 ^ (C + D * E + D * (Nat.log 2 (L + 1) + 1)) := by
          rw [← Nat.pow_add, ← Nat.pow_add]

private theorem computableInPolyTime_padExp :
    ComputableInPolyTime (fun p : UGraphInstance × ℕ ↦ padExp p.1 p.2)
      (encPair encUGraph encUnary) encUnary := by
  unfold padExp
  fun_prop

/-- **Theorem 7, Uniform Multi-Tape Form (`thm:algorithm`, `main.tex:2224–2269`)**:
There is a single uniform multi-tape Turing machine computing `colorGraphUniform (G, k)` in time
and space `2^{O((k + 1) · log(n + k + 2))}` such that for EVERY real `ε ∈ (0, 1/2)` and EVERY
`q(n) = Ω(n^ε)` with `q(n) ≥ 3`, there exist constants `A, B` (`k_{ε, q}(n) = A ⌈n^{1 - 2ε}⌉ + B`)
such that whenever `G` is `3`-colorable and `k ≥ A ⌈n^{1 - 2ε}⌉ + B`, `colorGraphUniform (G, k)`
outputs a proper `q(n)`-coloring of `G`. -/
theorem approxColoring_subexp_uniform :
    (∃ K : ℕ,
      ComputableInO colorGraphUniform (encPair encUGraph encUnary) (encList encNat)
        (fun p ↦ 2 ^ (K * (p.2 + 1) * (Nat.log 2 (p.1.n + p.2 + 2) + 1)))
        (fun p ↦ 2 ^ (K * (p.2 + 1) * (Nat.log 2 (p.1.n + p.2 + 2) + 1)))) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
      ∀ (q : ℕ → ℕ), (∀ n, 1 ≤ n → 3 ≤ q n) →
        (∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N_q : ℕ, ∀ n ≥ N_q, c₁ * (n : ℝ) ^ ε ≤ (q n : ℝ)) →
        ∃ (A B : ℕ), 1 ≤ A ∧
          ∀ (G : UGraphInstance) (k : ℕ),
            A * ⌈(G.n : ℝ) ^ (1 - 2 * ε)⌉₊ + B ≤ k →
            HasHom (RelStructure.ofSimpleGraph G.graph) (completeGraphStruct 3) →
            IsProperColoringList G (q G.n) (colorGraphUniform (G, k))) := by
  constructor
  · obtain ⟨C, D, hO⟩ :=
      ComputableInPolyTime.exists_computableInO_pad computableInPolyTime_colorGraphPadded
        computableInPolyTime_padExp
    have hbound : ∀ p : UGraphInstance × ℕ,
        C * 2 ^ (D * padExp p.1 p.2) * ((encPair encUGraph encUnary p).length + 1) ^ D ≤
          2 ^ ((C + 6 * D + 2) * (p.2 + 1) * (Nat.log 2 (p.1.n + p.2 + 2) + 1)) := by
      rintro ⟨G, k⟩
      suffices hexp : C + D * padExp G k +
          D * (Nat.log 2 ((encPair encUGraph encUnary (G, k)).length + 1) + 1) ≤
          (C + 6 * D + 2) * (k + 1) * (Nat.log 2 (G.n + k + 2) + 1) by
        exact (mul_two_pow_mul_poly_le (C := C) (D := D) (E := padExp G k)
          (L := (encPair encUGraph encUnary (G, k)).length)).trans
          (Nat.pow_le_pow_right (by norm_num) hexp)
      have hlog1 : Nat.log 2 (3 * G.n + 1) + 1 ≤ 2 * (Nat.log 2 (G.n + k + 2) + 1) := by
        have hle : 3 * G.n + 1 ≤ (G.n + k + 2) ^ 2 := by rw [sq]; nlinarith
        have h1 : Nat.log 2 (3 * G.n + 1) ≤ Nat.log 2 ((G.n + k + 2) ^ 2) :=
          Nat.log_mono_right hle
        have h2 : Nat.log 2 ((G.n + k + 2) ^ 2) < 2 * (Nat.log 2 (G.n + k + 2) + 1) := by
          refine Nat.log_lt_of_lt_pow (pow_ne_zero 2 (by omega)) ?_
          rw [Nat.mul_comm, Nat.pow_mul]
          exact Nat.pow_lt_pow_left
            (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _) (by norm_num)
        omega
      have hlen_le : (encPair encUGraph encUnary (G, k)).length + 1 ≤
          4 * (G.n + k + 2) ^ 2 := by
        simp only [length_encPair, encUGraph_apply, G.length_encode, encUnary_apply,
          List.length_replicate]
        rw [sq]; nlinarith
      have hlog2 : Nat.log 2 ((encPair encUGraph encUnary (G, k)).length + 1) + 1 ≤
          4 * (Nat.log 2 (G.n + k + 2) + 1) := by
        have h1 : Nat.log 2 ((encPair encUGraph encUnary (G, k)).length + 1) ≤
            Nat.log 2 (4 * (G.n + k + 2) ^ 2) := Nat.log_mono_right hlen_le
        have h2 : Nat.log 2 (4 * (G.n + k + 2) ^ 2) < 4 * (Nat.log 2 (G.n + k + 2) + 1) := by
          refine Nat.log_lt_of_lt_pow (Nat.mul_ne_zero (by norm_num) (pow_ne_zero 2 (by omega))) ?_
          have hpow := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (G.n + k + 2)
          have hpow2 : (G.n + k + 2) ^ 2 < 2 ^ (2 * (Nat.log 2 (G.n + k + 2) + 1)) := by
            rw [Nat.mul_comm, Nat.pow_mul]
            exact Nat.pow_lt_pow_left hpow (by norm_num)
          have h4 : 4 ≤ 2 ^ (2 * (Nat.log 2 (G.n + k + 2) + 1)) :=
            (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
          have hmul := Nat.mul_lt_mul_of_le_of_lt h4 hpow2 (by norm_num)
          rwa [← Nat.pow_add, show 2 * (Nat.log 2 (G.n + k + 2) + 1) +
            2 * (Nat.log 2 (G.n + k + 2) + 1) = 4 * (Nat.log 2 (G.n + k + 2) + 1) by ring] at hmul
        omega
      set X := (k + 1) * (Nat.log 2 (G.n + k + 2) + 1)
      have hX1 : 1 ≤ X := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos _)
      have hpad_le : padExp G k ≤ 2 * X := by
        dsimp only [padExp]
        have hmin : min k G.n ≤ k + 1 := (Nat.min_le_left _ _).trans (Nat.le_succ _)
        calc
          min k G.n * (Nat.log 2 (3 * G.n + 1) + 1)
              ≤ (k + 1) * (2 * (Nat.log 2 (G.n + k + 2) + 1)) := Nat.mul_le_mul hmin hlog1
          _ = 2 * X := by dsimp only [X]; ring
      have hD1 : D * padExp G k ≤ 2 * D * X := by
        calc
          D * padExp G k ≤ D * (2 * X) := Nat.mul_le_mul_left D hpad_le
          _ = 2 * D * X := by ring
      have hD2 : D * (Nat.log 2 ((encPair encUGraph encUnary (G, k)).length + 1) + 1) ≤
          4 * D * X := by
        have hlogX : 4 * (Nat.log 2 (G.n + k + 2) + 1) ≤ 4 * X := by
          calc
            4 * (Nat.log 2 (G.n + k + 2) + 1)
                ≤ 4 * ((k + 1) * (Nat.log 2 (G.n + k + 2) + 1)) :=
                  Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
            _ = 4 * X := rfl
        calc
          D * (Nat.log 2 ((encPair encUGraph encUnary (G, k)).length + 1) + 1)
              ≤ D * (4 * (Nat.log 2 (G.n + k + 2) + 1)) := Nat.mul_le_mul_left D hlog2
          _ ≤ D * (4 * X) := Nat.mul_le_mul_left D hlogX
          _ = 4 * D * X := by ring
      have hC_le : C ≤ C * X := Nat.le_mul_of_pos_right C hX1
      calc
        C + D * padExp G k +
            D * (Nat.log 2 ((encPair encUGraph encUnary (G, k)).length + 1) + 1)
            ≤ C * X + 2 * D * X + 4 * D * X :=
              Nat.add_le_add (Nat.add_le_add hC_le hD1) hD2
        _ = (C + 6 * D) * X := by ring
        _ ≤ (C + 6 * D + 2) * X := Nat.mul_le_mul_right X (by omega)
        _ = (C + 6 * D + 2) * (k + 1) * (Nat.log 2 (G.n + k + 2) + 1) := by
              dsimp only [X]; ring
    exact ⟨C + 6 * D + 2, hO.mono_le hbound hbound⟩
  · intro ε hε0 hεhalf q hq3 hq_lower
    obtain ⟨A, B, hA1, hok⟩ := colorGraphPadded_proper_q hε0 hεhalf q hq3 hq_lower
    exact ⟨A, B, hA1, fun G k hk hcol ↦
      hok G k (2 ^ padExp G k) hk (pow_le_two_pow_padExp G k) hcol⟩

private theorem computableInPolyTime_affine_unary {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f enc encUnary) (M D : ℕ) :
    ComputableInPolyTime (fun x ↦ M * f x + D) enc encUnary :=
  ComputableInPolyTime.unary_add.comp
    ((ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const M).prod hf)).prod
      (ComputableInPolyTime.const D))

/-- **Theorem 7, Real Exponent with Polynomial-Time Width Schedule (`thm:algorithm`,
`main.tex:2224–2269`)**: Fix any real `ε ∈ (0, 1/2)`, any `q(n) = Ω(n^ε)` with `q(n) ≥ 3`, and any
polynomial-time unary width schedule `k₀(n) = Θ(n^{1 - 2ε})`. Then there is a standalone multi-tape
Turing machine `alg : UGraphInstance → List ℕ` that properly `q(n)`-colors every `3`-colorable
`n`-vertex graph in time and space `2^{O((n^{1 - 2ε} + 1) · log(n + 2))}`. -/
theorem approxColoring_subexp_of_schedule {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε < 1 / 2)
    (q : ℕ → ℕ) (hq3 : ∀ n, 1 ≤ n → 3 ≤ q n)
    (hq_lower : ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N_q : ℕ, ∀ n ≥ N_q, c₁ * (n : ℝ) ^ ε ≤ (q n : ℝ))
    (k₀ : ℕ → ℕ) (hk₀_poly : ComputableInPolyTime k₀ encUnary encUnary)
    (hk₀_theta : ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ ∀ n : ℕ, 1 ≤ n →
      a₁ * (n : ℝ) ^ (1 - 2 * ε) ≤ (k₀ n : ℝ) ∧ (k₀ n : ℝ) ≤ a₂ * (n : ℝ) ^ (1 - 2 * ε)) :
    ∃ (alg : UGraphInstance → List ℕ) (K : ℕ),
      ComputableInO alg encUGraph (encList encNat)
        (fun G ↦ 2 ^ (K * ⌈((G.n : ℝ) ^ (1 - 2 * ε) + 1) * ((Nat.log 2 (G.n + 2) : ℝ) + 1)⌉₊))
        (fun G ↦ 2 ^ (K * ⌈((G.n : ℝ) ^ (1 - 2 * ε) + 1) * ((Nat.log 2 (G.n + 2) : ℝ) + 1)⌉₊)) ∧
      (∀ G : UGraphInstance,
        HasHom (RelStructure.ofSimpleGraph G.graph) (completeGraphStruct 3) →
        IsProperColoringList G (q G.n) (alg G)) := by
  rcases hk₀_theta with ⟨a₁, a₂, ha₁, ha₂, hk₀_bnd⟩
  obtain ⟨A, B, hA1, hok⟩ := colorGraphPadded_proper_q hε0 hεhalf q hq3 hq_lower
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = ⌈(A : ℝ) / a₁⌉₊ + 1 := ⟨_, rfl⟩
  let kFn : ℕ → ℕ := fun n ↦ M * k₀ n + (A + B)
  let ν : UGraphInstance → ℕ := fun G ↦ padExp G (kFn G.n)
  let alg : UGraphInstance → List ℕ := fun G ↦ colorGraphPadded G (kFn G.n) (2 ^ ν G)
  have hkFn_poly : ComputableInPolyTime (fun G : UGraphInstance ↦ kFn G.n) encUGraph encUnary :=
    computableInPolyTime_affine_unary (hk₀_poly.comp computableInPolyTime_ugraph_n) M (A + B)
  have hf_poly : ComputableInPolyTime
      (fun p : UGraphInstance × ℕ ↦ colorGraphPadded p.1 (kFn p.1.n) p.2)
      (encPair encUGraph encUnary) (encList encNat) := by
    simpa only [Function.comp_def] using computableInPolyTime_colorGraphPadded.comp
      (((ComputableInPolyTime.fst encUGraph encUnary).prod
        (hkFn_poly.comp (ComputableInPolyTime.fst encUGraph encUnary))).prod
        (ComputableInPolyTime.snd encUGraph encUnary))
  have hν_poly : ComputableInPolyTime ν encUGraph encUnary := by
    have hid : ComputableInPolyTime (fun G : UGraphInstance ↦ G) encUGraph encUGraph := by fun_prop
    simpa only [Function.comp_def, ν] using computableInPolyTime_padExp.comp (hid.prod hkFn_poly)
  obtain ⟨C, D, hO⟩ := ComputableInPolyTime.exists_computableInO_pad hf_poly hν_poly
  obtain ⟨R, hR_def⟩ : ∃ R : ℕ, R = ⌈(M : ℝ) * a₂⌉₊ + M * k₀ 0 + A + B + 1 := ⟨_, rfl⟩
  have hbound : ∀ G : UGraphInstance,
      C * 2 ^ (D * ν G) * ((encUGraph G).length + 1) ^ D ≤
        2 ^ ((C + (2 * R + 4) * D + 2) *
          ⌈((G.n : ℝ) ^ (1 - 2 * ε) + 1) * ((Nat.log 2 (G.n + 2) : ℝ) + 1)⌉₊) := by
    intro G
    suffices hexp : C + D * ν G + D * (Nat.log 2 ((encUGraph G).length + 1) + 1) ≤
        (C + (2 * R + 4) * D + 2) *
          ⌈((G.n : ℝ) ^ (1 - 2 * ε) + 1) * ((Nat.log 2 (G.n + 2) : ℝ) + 1)⌉₊ by
      exact (mul_two_pow_mul_poly_le (C := C) (D := D) (E := ν G)
        (L := (encUGraph G).length)).trans (Nat.pow_le_pow_right (by norm_num) hexp)
    have hlog1 : Nat.log 2 (3 * G.n + 1) + 1 ≤ 2 * (Nat.log 2 (G.n + 2) + 1) := by
      have hle : 3 * G.n + 1 ≤ (G.n + 2) ^ 2 := by rw [sq]; nlinarith
      have h1 : Nat.log 2 (3 * G.n + 1) ≤ Nat.log 2 ((G.n + 2) ^ 2) := Nat.log_mono_right hle
      have h2 : Nat.log 2 ((G.n + 2) ^ 2) < 2 * (Nat.log 2 (G.n + 2) + 1) := by
        refine Nat.log_lt_of_lt_pow (pow_ne_zero 2 (by omega)) ?_
        rw [Nat.mul_comm, Nat.pow_mul]
        exact Nat.pow_lt_pow_left
          (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _) (by norm_num)
      omega
    have hlen_le : (encUGraph G).length + 1 ≤ 4 * (G.n + 2) ^ 2 := by
      simp only [encUGraph_apply, G.length_encode]; rw [sq]; nlinarith
    have hlog2 : Nat.log 2 ((encUGraph G).length + 1) + 1 ≤ 4 * (Nat.log 2 (G.n + 2) + 1) := by
      have h1 : Nat.log 2 ((encUGraph G).length + 1) ≤ Nat.log 2 (4 * (G.n + 2) ^ 2) :=
        Nat.log_mono_right hlen_le
      have h2 : Nat.log 2 (4 * (G.n + 2) ^ 2) < 4 * (Nat.log 2 (G.n + 2) + 1) := by
        refine Nat.log_lt_of_lt_pow (Nat.mul_ne_zero (by norm_num) (pow_ne_zero 2 (by omega))) ?_
        have hpow := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (G.n + 2)
        have hpow2 : (G.n + 2) ^ 2 < 2 ^ (2 * (Nat.log 2 (G.n + 2) + 1)) := by
          rw [Nat.mul_comm, Nat.pow_mul]
          exact Nat.pow_lt_pow_left hpow (by norm_num)
        have h4 : 4 ≤ 2 ^ (2 * (Nat.log 2 (G.n + 2) + 1)) :=
          (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
        have hmul := Nat.mul_lt_mul_of_le_of_lt h4 hpow2 (by norm_num)
        rwa [← Nat.pow_add, show 2 * (Nat.log 2 (G.n + 2) + 1) +
          2 * (Nat.log 2 (G.n + 2) + 1) = 4 * (Nat.log 2 (G.n + 2) + 1) by ring] at hmul
      omega
    have hkFn_le : (kFn G.n : ℝ) ≤ (R : ℝ) * ((G.n : ℝ) ^ (1 - 2 * ε) + 1) := by
      rcases Nat.eq_zero_or_pos G.n with h0 | hpos
      · rw [h0]
        have hnonneg : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ (1 - 2 * ε) :=
          Real.rpow_nonneg (Nat.cast_nonneg 0) _
        have hkR : (kFn 0 : ℝ) ≤ (R : ℝ) := by
          dsimp only [kFn]; rw [hR_def]; push_cast
          linarith [Nat.cast_nonneg (α := ℝ) ⌈(M : ℝ) * a₂⌉₊]
        have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
        have hmul : (R : ℝ) * 1 ≤ (R : ℝ) * (((0 : ℕ) : ℝ) ^ (1 - 2 * ε) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hRnn
        linarith
      · have hle := (hk₀_bnd G.n hpos).2
        have hceil := Nat.le_ceil ((M : ℝ) * a₂)
        have hpow_nn : (0 : ℝ) ≤ (G.n : ℝ) ^ (1 - 2 * ε) :=
          Real.rpow_nonneg (Nat.cast_nonneg G.n) _
        have h1 : (M : ℝ) * (k₀ G.n : ℝ) ≤ (⌈(M : ℝ) * a₂⌉₊ : ℝ) * (G.n : ℝ) ^ (1 - 2 * ε) := by
          calc
            (M : ℝ) * (k₀ G.n : ℝ)
                ≤ (M : ℝ) * (a₂ * (G.n : ℝ) ^ (1 - 2 * ε)) :=
                  mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg M)
            _ = ((M : ℝ) * a₂) * (G.n : ℝ) ^ (1 - 2 * ε) := by ring
            _ ≤ (⌈(M : ℝ) * a₂⌉₊ : ℝ) * (G.n : ℝ) ^ (1 - 2 * ε) :=
                  mul_le_mul_of_nonneg_right hceil hpow_nn
        have hR1 : (⌈(M : ℝ) * a₂⌉₊ : ℝ) ≤ (R : ℝ) := by
          exact_mod_cast (by omega : ⌈(M : ℝ) * a₂⌉₊ ≤ R)
        have hR2 : (A : ℝ) + (B : ℝ) ≤ (R : ℝ) := by
          exact_mod_cast (by omega : A + B ≤ R)
        have h2 : (⌈(M : ℝ) * a₂⌉₊ : ℝ) * (G.n : ℝ) ^ (1 - 2 * ε) ≤
            (R : ℝ) * (G.n : ℝ) ^ (1 - 2 * ε) :=
          mul_le_mul_of_nonneg_right hR1 hpow_nn
        dsimp only [kFn]
        push_cast
        linarith
    set E := ⌈((G.n : ℝ) ^ (1 - 2 * ε) + 1) * ((Nat.log 2 (G.n + 2) : ℝ) + 1)⌉₊
    have hE1 : 1 ≤ E := by
      have hpos : (0 : ℝ) < ((G.n : ℝ) ^ (1 - 2 * ε) + 1) * ((Nat.log 2 (G.n + 2) : ℝ) + 1) := by
        have hnn : (0 : ℝ) ≤ (G.n : ℝ) ^ (1 - 2 * ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        have hln : (0 : ℝ) ≤ (Nat.log 2 (G.n + 2) : ℝ) := Nat.cast_nonneg _
        nlinarith
      exact Nat.ceil_pos.mpr hpos
    have hlog_le_E : Nat.log 2 (G.n + 2) + 1 ≤ E := by
      have h1 : ((Nat.log 2 (G.n + 2) + 1 : ℕ) : ℝ) ≤
          ((G.n : ℝ) ^ (1 - 2 * ε) + 1) * ((Nat.log 2 (G.n + 2) : ℝ) + 1) := by
        have hnn : (0 : ℝ) ≤ (G.n : ℝ) ^ (1 - 2 * ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
        push_cast
        nlinarith
      have h2 : ((Nat.log 2 (G.n + 2) + 1 : ℕ) : ℝ) ≤ (E : ℝ) := h1.trans (Nat.le_ceil _)
      exact_mod_cast h2
    have hν_le : ν G ≤ 2 * R * E := by
      have hν1 : ν G ≤ kFn G.n * (2 * (Nat.log 2 (G.n + 2) + 1)) := by
        dsimp only [ν, padExp]
        exact Nat.mul_le_mul (Nat.min_le_left _ _) hlog1
      have hR : (ν G : ℝ) ≤ ((2 * R * E : ℕ) : ℝ) := by
        have h1 : (ν G : ℝ) ≤ (kFn G.n : ℝ) * (2 * ((Nat.log 2 (G.n + 2) : ℝ) + 1)) := by
          exact_mod_cast hν1
        have hfac_nn : (0 : ℝ) ≤ 2 * ((Nat.log 2 (G.n + 2) : ℝ) + 1) := by
          have := Nat.cast_nonneg (α := ℝ) (Nat.log 2 (G.n + 2)); linarith
        have h2 : (kFn G.n : ℝ) * (2 * ((Nat.log 2 (G.n + 2) : ℝ) + 1)) ≤
            (R : ℝ) * ((G.n : ℝ) ^ (1 - 2 * ε) + 1) * (2 * ((Nat.log 2 (G.n + 2) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hkFn_le hfac_nn
        have h3 := Nat.le_ceil (((G.n : ℝ) ^ (1 - 2 * ε) + 1) * ((Nat.log 2 (G.n + 2) : ℝ) + 1))
        push_cast
        nlinarith
      exact_mod_cast hR
    have hD1 : D * ν G ≤ 2 * R * D * E := by
      calc
        D * ν G ≤ D * (2 * R * E) := Nat.mul_le_mul_left D hν_le
        _ = 2 * R * D * E := by ring
    have hD2 : D * (Nat.log 2 ((encUGraph G).length + 1) + 1) ≤ 4 * D * E := by
      calc
        D * (Nat.log 2 ((encUGraph G).length + 1) + 1)
            ≤ D * (4 * (Nat.log 2 (G.n + 2) + 1)) := Nat.mul_le_mul_left D hlog2
        _ ≤ D * (4 * E) := Nat.mul_le_mul_left D (Nat.mul_le_mul_left 4 hlog_le_E)
        _ = 4 * D * E := by ring
    have hC_le : C ≤ C * E := Nat.le_mul_of_pos_right C hE1
    calc
      C + D * ν G + D * (Nat.log 2 ((encUGraph G).length + 1) + 1)
          ≤ C * E + 2 * R * D * E + 4 * D * E :=
            Nat.add_le_add (Nat.add_le_add hC_le hD1) hD2
      _ = (C + (2 * R + 4) * D) * E := by ring
      _ ≤ (C + (2 * R + 4) * D + 2) * E := Nat.mul_le_mul_right E (by omega)
  have hO' : ComputableInO alg encUGraph (encList encNat)
      (fun G ↦ 2 ^ ((C + (2 * R + 4) * D + 2) *
        ⌈((G.n : ℝ) ^ (1 - 2 * ε) + 1) * ((Nat.log 2 (G.n + 2) : ℝ) + 1)⌉₊))
      (fun G ↦ 2 ^ ((C + (2 * R + 4) * D + 2) *
        ⌈((G.n : ℝ) ^ (1 - 2 * ε) + 1) * ((Nat.log 2 (G.n + 2) : ℝ) + 1)⌉₊)) :=
    hO.mono_le hbound hbound
  have halg_ok : ∀ G : UGraphInstance,
      HasHom (RelStructure.ofSimpleGraph G.graph) (completeGraphStruct 3) →
      IsProperColoringList G (q G.n) (alg G) := by
    intro G hcol
    have hk_ge : A * ⌈(G.n : ℝ) ^ (1 - 2 * ε)⌉₊ + B ≤ kFn G.n := by
      rcases Nat.eq_zero_or_pos G.n with h0 | hpos
      · have hceil0 : ⌈((G.n : ℝ) ^ (1 - 2 * ε))⌉₊ = 0 := by
          rw [h0, Nat.cast_zero, Real.zero_rpow (by linarith)]
          exact Nat.ceil_zero
        rw [hceil0]; dsimp only [kFn]; omega
      · have hlow := (hk₀_bnd G.n hpos).1
        have hM : (A : ℝ) / a₁ ≤ (M : ℝ) := by
          rw [hM_def]
          exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
        have hMA : (A : ℝ) ≤ (M : ℝ) * a₁ := (div_le_iff₀ ha₁).mp hM
        have hpow_nn : (0 : ℝ) ≤ (G.n : ℝ) ^ (1 - 2 * ε) :=
          Real.rpow_nonneg (Nat.cast_nonneg G.n) _
        have hceil_lt : (⌈(G.n : ℝ) ^ (1 - 2 * ε)⌉₊ : ℝ) ≤ (G.n : ℝ) ^ (1 - 2 * ε) + 1 :=
          le_of_lt (Nat.ceil_lt_add_one hpow_nn)
        have hR : ((A * ⌈(G.n : ℝ) ^ (1 - 2 * ε)⌉₊ + B : ℕ) : ℝ) ≤ (kFn G.n : ℝ) := by
          dsimp only [kFn]
          push_cast
          have h1 : (A : ℝ) * (G.n : ℝ) ^ (1 - 2 * ε) ≤ (M : ℝ) * (k₀ G.n : ℝ) := by
            calc
              (A : ℝ) * (G.n : ℝ) ^ (1 - 2 * ε)
                  ≤ ((M : ℝ) * a₁) * (G.n : ℝ) ^ (1 - 2 * ε) :=
                    mul_le_mul_of_nonneg_right hMA hpow_nn
              _ = (M : ℝ) * (a₁ * (G.n : ℝ) ^ (1 - 2 * ε)) := by ring
              _ ≤ (M : ℝ) * (k₀ G.n : ℝ) :=
                    mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg M)
          nlinarith [mul_le_mul_of_nonneg_left hceil_lt (Nat.cast_nonneg A)]
        exact_mod_cast hR
    exact hok G (kFn G.n) (2 ^ ν G) hk_ge (pow_le_two_pow_padExp G (kFn G.n)) hcol
  exact ⟨alg, C + (2 * R + 4) * D + 2, hO', halg_ok⟩

/-- **Theorem 7, Unconditional Rational Exponent Form (`thm:algorithm`, `main.tex:2224–2269`)**:
For every rational `ε = a / b ∈ (0, 1/2)` (`0 < a`, `2 * a < b`) and every integer function `q`
satisfying `q(n) ≥ 3` for `n ≥ 1` and `q(n) = Ω(n^{a/b})` (with no computability hypothesis on
`q`), there is a standalone multi-tape Turing machine `alg : UGraphInstance → List ℕ` that properly
`q(n)`-colors every `3`-colorable `n`-vertex graph in time and space
`2^{O((n^{1 - 2a/b} + 1) · log(n + 2))}`. -/
theorem approxColoring_subexp_rat {a b : ℕ} (ha : 0 < a) (hab : 2 * a < b)
    (q : ℕ → ℕ) (hq3 : ∀ n, 1 ≤ n → 3 ≤ q n)
    (hq_lower : ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N_q : ℕ,
      ∀ n ≥ N_q, c₁ * (n : ℝ) ^ ((a : ℝ) / (b : ℝ)) ≤ (q n : ℝ)) :
    ∃ (alg : UGraphInstance → List ℕ) (K : ℕ),
      ComputableInO alg encUGraph (encList encNat)
        (fun G ↦ 2 ^ (K * ⌈((G.n : ℝ) ^ (1 - 2 * ((a : ℝ) / (b : ℝ))) + 1) *
          ((Nat.log 2 (G.n + 2) : ℝ) + 1)⌉₊))
        (fun G ↦ 2 ^ (K * ⌈((G.n : ℝ) ^ (1 - 2 * ((a : ℝ) / (b : ℝ))) + 1) *
          ((Nat.log 2 (G.n + 2) : ℝ) + 1)⌉₊)) ∧
      (∀ G : UGraphInstance,
        HasHom (RelStructure.ofSimpleGraph G.graph) (completeGraphStruct 3) →
        IsProperColoringList G (q G.n) (alg G)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hε0 : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos (by exact_mod_cast ha) hbpos
  have hεhalf : (a : ℝ) / (b : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hbpos (by norm_num : (0 : ℝ) < 2)]
    have : 2 * (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
    linarith
  exact approxColoring_subexp_of_schedule hε0 hεhalf q hq3 hq_lower
    (ratWidth a b) (computableInPolyTime_ratWidth a b)
    ⟨1, 2, zero_lt_one, by norm_num, fun n hn ↦ by
      have h := ratWidth_bounds ha hab hn
      exact ⟨by linarith, h.2⟩⟩

end Papers.arxiv_2107_05886

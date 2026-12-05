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

public import Papers.arxiv_2104_14171.ConstantEquationsEmptyWall

import CslibFrontier.Computability.Complexity.Problems.Clique
import CslibFrontier.Computability.Complexity.Problems.Graph
import Mathlib.Data.List.Infix

/-!
# Section 4 (Part IIIb): Empty-Blocks `W[1]`-Hardness & Counterexample (`arXiv:2104.14171`)

Formalization of:
* `thm_7_paper_gadget_counterexample`: explicit counterexample showing that the literal 2-block
  inversion gadget `Φ₁ Φ₂` / `Φ₂ Φ₁` of `main.tex:454-482` admits a spurious empty-block solution
  for a 3-vertex non-clique graph (`K₃` minus two edges).
* **Theorem 7 (`prop:W-hard-2eq-emptyBlocks`)**: `StringEquationsEmptyBlocks` with `r = 2`
  duplicate-free joker-free equations is `W[1]`-hard for `c` (`maxEqSize`) and `k` (`numBlocks`),
  proved via the repaired reversal-wall reduction `cliqueTo2EqEmpty`.
-/

public section

namespace Papers.arxiv_2104_14171

open Cslib Cslib.Complexity Turing.MultiTapeTM
open scoped List

/-! ### Counterexample to the literal 2-block `Φ₁ Φ₂` gadget (`main.tex:454-482`) -/

/-- The literal 2-block `Φ₁ Φ₂` / `Φ₂ Φ₁` system of `main.tex:454-482` instantiated on the
3-vertex 1-edge graph `G = ({0, 1, 2}, {(0, 1)})` with `κ = 3` (which has no `3`-clique).
Characters: vertices `0, 1, 2`; separators `x₀..x₃ = 3..6`; `y₀, y₁ = 7, 8`; `z = 9`; `γ = 10`;
`φ₁ = 11`, `φ₂ = 12`.
Blocks: `Γ = 0..6`, `Φ₁ = 7`, `Φ₂ = 8`, `Z = 9`, `Γ' = 10..16`, `A = 17..20`, `X = 21..26`,
`Z' = 27`, `B = 28..31`, `X' = 32..37`. -/
@[expose] def paperThm7GadgetSystem : StringEquationsSystem :=
  let suffix : List ℕ :=
    [9, 10, 3, 10, 0, 0, 10, 4, 10, 1, 1, 10, 5, 10, 2, 2, 10, 6, 9, 7, 0, 1, 8]
  let tgt1 : List ℕ := List.replicate 7 10 ++ [11, 12] ++ suffix
  let tgt2 : List ℕ := List.replicate 7 10 ++ [12, 11] ++ suffix
  let blks1 : List ℕ :=
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 17, 11, 21, 22, 12, 18, 13, 23, 24, 14, 19,
      15, 25, 26, 16, 20, 27, 28, 32, 33, 29, 34, 35, 30, 36, 37, 31]
  let blks2 : List ℕ :=
    [10, 11, 12, 13, 14, 15, 16, 8, 7, 27, 0, 17, 1, 32, 33, 2, 18, 3, 34, 35, 4, 19,
      5, 36, 37, 6, 20, 9, 28, 21, 22, 29, 23, 24, 30, 25, 26, 31]
  ⟨[⟨tgt1, blks1⟩, ⟨tgt2, blks2⟩]⟩

/-- **Counterexample to the literal 2-block `Φ₁ Φ₂` gadget (`main.tex:454-482`)**:
The graph `G = ({0, 1, 2}, {(0, 1)})` has no `3`-clique, yet the literal 2-block `Φ₁ Φ₂` / `Φ₂ Φ₁`
equation system of `main.tex:454-482` is well-formed, `r = 2`, duplicate-free, joker-free, and
satisfiable with empty blocks via `σ(Φ₁) = γ⁷`, `σ(Z) = [φ₁]`, `σ(Z') = [φ₂]`, `σ(B₀) = suffix`,
and `σ(b) = []` for all other blocks. -/
theorem thm_7_paper_gadget_counterexample :
    (⟨⟨[0, 1, 2], [(0, 1)]⟩, 3⟩ : CliqueInstance) ∉ Clique ∧
    paperThm7GadgetSystem.numEquations = 2 ∧
    paperThm7GadgetSystem.IsDuplicateFree ∧
    paperThm7GadgetSystem.HasNoJokers ∧
    paperThm7GadgetSystem ∈ StringEquationsEmptyBlocks := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · rw [mem_Clique_iff]
    rintro ⟨S, hSsub, hSclq, hScard⟩
    have hsub : S ⊆ {0, 1, 2} := by
      intro v hv
      have := hSsub v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      simp [this]
    have hEq : S = {0, 1, 2} := Finset.eq_of_subset_of_card_le hsub (by simp [hScard])
    subst hEq
    have hadj := hSclq (by simp) (by simp) (by decide : (0 : ℕ) ≠ 2)
    rw [Graph.toSimpleGraph_adj] at hadj
    simp at hadj
  · intro eq heq
    simp only [paperThm7GadgetSystem, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl | rfl <;> (simp only [StringEquation.isDuplicateFree_iff]; decide)
  · have hall : (paperThm7GadgetSystem.equations.flatMap StringEquation.blocks).all
        (fun b ↦ decide (paperThm7GadgetSystem.occCount b ≠ 1)) = true := by decide
    intro b hb
    have hmem : b ∈ paperThm7GadgetSystem.equations.flatMap StringEquation.blocks := by
      obtain ⟨eq, heq, hbm⟩ := StringEquationsSystem.mem_blockVars_iff.1 hb
      exact List.mem_flatMap.2 ⟨eq, heq, hbm⟩
    have hne1 : paperThm7GadgetSystem.occCount b ≠ 1 :=
      of_decide_eq_true (List.all_eq_true.1 hall b hmem)
    exact hne1
  · let suffix : List ℕ :=
      [9, 10, 3, 10, 0, 0, 10, 4, 10, 1, 1, 10, 5, 10, 2, 2, 10, 6, 9, 7, 0, 1, 8]
    let σ : ℕ → List ℕ := fun b ↦
      if b = 7 then List.replicate 7 10
      else if b = 9 then [11]
      else if b = 27 then [12]
      else if b = 28 then suffix
      else []
    refine ⟨?_, σ, ?_⟩
    · intro eq heq
      simp only [paperThm7GadgetSystem, List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · intro eq heq
      simp only [paperThm7GadgetSystem, List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with rfl | rfl <;> rfl

/-! ### Helper lemmas for the repaired reversal-wall reduction -/

private theorem no_double_gamma_in_tail {n m z γ : ℕ} {es : List (ℕ × ℕ)}
    (hm : 1 ≤ m) (hes_lt : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hγ : 2 * n + es.length + 3 ≤ γ) (hz : z < γ) :
    ¬([γ, γ] <:+: [z] ++ mkVertSecGamma n m γ ++ [z] ++ mkEdgeSec (2 * n + 1) es) := by
  have hnot_edge : γ ∉ mkEdgeSec (2 * n + 1) es := by
    simp only [mkEdgeSec_eq, List.mem_append, List.mem_singleton, List.mem_flatMap]
    rintro (h | ⟨⟨e, idx⟩, hmem, hm'⟩)
    · omega
    · have hidx : idx < es.length := by
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
        simp only [List.length_zipIdx] at hk
        simp only [List.getElem_zipIdx, Nat.zero_add] at hget
        rw [← (Prod.mk.inj hget).2]; exact hk
      obtain ⟨h1, h2⟩ := hes_lt e (mem_of_mem_zipIdx hmem)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
      rcases hm' with h | h | h <;> omega
  have hnot_append : ∀ {l₁ l₂ : List ℕ},
      ¬([γ, γ] <:+: l₁) → ¬([γ, γ] <:+: l₂) →
      (l₁.getLast? ≠ some γ ∨ l₂.head? ≠ some γ) → ¬([γ, γ] <:+: l₁ ++ l₂) := by
    rintro l₁ l₂ h1 h2 hbd ⟨pre, suf, heq⟩
    by_cases hlt : pre.length + 2 ≤ l₁.length
    · apply h1
      have ht := congrArg (List.take l₁.length) heq
      rw [List.take_left, List.take_append,
        List.take_of_length_le (by simp; omega)] at ht
      exact ⟨pre, suf.take (l₁.length - (pre ++ [γ, γ]).length), ht⟩
    · by_cases hge : l₁.length ≤ pre.length
      · apply h2
        rw [List.append_assoc] at heq
        have hd := congrArg (List.drop l₁.length) heq
        rw [List.drop_left, List.drop_append_of_le_length hge] at hd
        exact ⟨pre.drop l₁.length, suf, by simpa [List.append_assoc] using hd⟩
      · have hpeq : pre.length + 1 = l₁.length := by omega
        rw [List.append_assoc] at heq
        have hl1_last : l₁.getLast? = some γ := by
          have hne : l₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
          rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne]
          have hg := congrArg (fun x ↦ x[pre.length]?) heq
          rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.cons_append,
            List.getElem?_cons_zero, List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega)] at hg
          simpa [show l₁.length - 1 = pre.length by omega] using hg.symm
        have hl2_head : l₂.head? = some γ := by
          have hg := congrArg (fun x ↦ x[l₁.length]?) heq
          rw [List.getElem?_append_right (by omega), show l₁.length - pre.length = 1 by omega,
            List.cons_append, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
            List.getElem?_append_right le_rfl, Nat.sub_self, ← List.head?_eq_getElem?] at hg
          exact hg.symm
        rcases hbd with h | h
        · exact h hl1_last
        · exact h hl2_head
  have hnot_of_not_mem : ∀ {l : List ℕ}, γ ∉ l → ¬([γ, γ] <:+: l) :=
    fun h hinf ↦ h (hinf.subset List.mem_cons_self)
  have hvert_no : ∀ (l : List ℕ), (∀ v ∈ l, v < n) →
      ¬([γ, γ] <:+: l.flatMap fun v ↦ [γ] ++ List.replicate m v ++ [γ, n + v + 1]) := by
    intro l
    induction l with
    | nil => intro _; exact hnot_of_not_mem (by simp)
    | cons v vs ih =>
      intro hv
      rw [List.flatMap_cons]
      have hv_lt : v < n := hv v List.mem_cons_self
      have hitem : ¬([γ, γ] <:+: [γ] ++ List.replicate m v ++ [γ, n + v + 1]) := by
        have hm1 : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        obtain ⟨m', rfl⟩ := hm1
        have h1 : ¬([γ, γ] <:+: [γ] ++ List.replicate (m' + 1) v) := by
          refine hnot_append
            (by rintro ⟨p, s, h⟩; have := congrArg List.length h; simp at this; omega)
            (hnot_of_not_mem (by simp only [List.mem_replicate, not_and]; intro _; omega))
            (Or.inr (by simp [List.head?_replicate, show v ≠ γ by omega]))
        have h2 : ¬([γ, γ] <:+: [γ, n + v + 1]) := by
          rintro ⟨p, s, h⟩
          have hlen := congrArg List.length h
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          cases p with
          | nil => simp at h; omega
          | cons _ _ => simp only [List.length_cons] at hlen; omega
        refine hnot_append h1 h2 (Or.inl ?_)
        rw [List.getLast?_append_of_ne_nil _ (by simp)]
        simp [List.getLast?_replicate, show v ≠ γ by omega]
      refine hnot_append hitem (ih fun w hw ↦ hv w (List.mem_cons_of_mem _ hw)) (Or.inl ?_)
      rw [List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)]
      simp [show n + v + 1 ≠ γ by omega]
  have hvs_no : ¬([γ, γ] <:+: mkVertSecGamma n m γ) := by
    simp only [mkVertSecGamma_eq]
    refine hnot_append ?_ (hvert_no (List.range n) fun v hv ↦ List.mem_range.1 hv)
      (Or.inl (by simp; omega))
    rintro ⟨p, s, h⟩
    have hlen := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    cases p with
    | nil => simp at h; omega
    | cons _ _ => simp only [List.length_cons] at hlen; omega
  have h1 : ¬([γ, γ] <:+: [z] ++ mkVertSecGamma n m γ) :=
    hnot_append (hnot_of_not_mem (by simp; omega)) hvs_no (Or.inl (by simp; omega))
  have h2 : ¬([γ, γ] <:+: [z] ++ mkEdgeSec (2 * n + 1) es) :=
    hnot_of_not_mem (by simp [hnot_edge, show γ ≠ z by omega])
  rw [List.append_assoc]
  exact hnot_append h1 h2 (Or.inr (by simp; omega))

private theorem mkVertSecGamma_gamma_bracket {n m γ : ℕ} (hγ : 2 * n + 1 ≤ γ)
    {U : List ℕ} (hinf : [γ] ++ U ++ [γ] <:+: mkVertSecGamma n m γ) (hU : ∀ a ∈ U, a < n) :
    ∃ v < n, U = List.replicate m v := by
  have haux : ∀ (l : List ℕ), (∀ v ∈ l, v < n) →
      ∀ {U : List ℕ},
        [γ] ++ U ++ [γ] <:+: (l.flatMap fun v ↦ [γ] ++ List.replicate m v ++ [γ, n + v + 1]) →
        (∀ a ∈ U, a < n) → ∃ v ∈ l, U = List.replicate m v := by
    intro l
    induction l with
    | nil =>
      intro _ U hinf' _
      obtain ⟨p, s, heq⟩ := hinf'
      have := congrArg List.length heq; simp at this
    | cons v vs ih =>
      intro hv U hinf' hU'
      rw [List.flatMap_cons] at hinf'
      obtain ⟨pre, suf, heq⟩ := hinf'
      have hv_lt : v < n := hv v List.mem_cons_self
      cases pre with
      | nil =>
        simp only [List.nil_append, List.append_assoc, List.cons_append, List.cons.injEq] at heq
        have heq' : U ++ γ :: suf = List.replicate m v ++ γ :: ((n + v + 1) ::
            vs.flatMap fun w ↦ [γ] ++ List.replicate m w ++ [γ, n + w + 1]) := by
          simpa [List.append_assoc] using heq
        have hγ_U : γ ∉ U := fun hm' ↦ by have := hU' γ hm'; omega
        have hγ_rep : γ ∉ List.replicate m v := by
          simp only [List.mem_replicate, not_and]; intro _; omega
        exact ⟨v, List.mem_cons_self, (list_split_unique_char hγ_U hγ_rep heq').1⟩
      | cons p0 pre' =>
        simp only [List.cons_append, List.append_assoc, List.cons.injEq] at heq
        have heq' : pre' ++ (γ :: (U ++ γ :: suf)) =
            List.replicate m v ++ γ :: ((n + v + 1) ::
              vs.flatMap fun w ↦ [γ] ++ List.replicate m w ++ [γ, n + w + 1]) := by
          simpa [List.append_assoc] using heq.2
        by_cases hlt : pre'.length < m
        · exfalso
          have hg := congrArg (fun x ↦ x[pre'.length]?) heq'
          rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_append_left (by simp [hlt]), List.getElem?_eq_getElem (by simp [hlt]),
            List.getElem_replicate, Option.some.injEq] at hg
          omega
        · by_cases hpeq : pre'.length = m
          · exfalso
            have hd := congrArg (List.drop m) heq'
            rw [List.drop_append_of_le_length (by omega)] at hd
            have hdrop_pre : pre'.drop m = [] := List.drop_eq_nil_of_le (by omega)
            rw [hdrop_pre, List.nil_append, List.drop_append_of_le_length (by simp),
              List.drop_replicate, Nat.sub_self, List.replicate_zero, List.nil_append,
              List.cons.injEq] at hd
            have hd2 := hd.2
            cases U with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at hd2
              omega
            | cons u0 us =>
              simp only [List.cons_append, List.cons.injEq] at hd2
              have := hU' u0 List.mem_cons_self
              omega
          · have hge2 : m + 2 ≤ pre'.length := by
              by_contra hlt2
              have hpeq1 : pre'.length = m + 1 := by omega
              have hg := congrArg (fun x ↦ x[m + 1]?) heq'
              rw [List.getElem?_append_right (by omega), show m + 1 - pre'.length = 0 by omega,
                List.getElem?_cons_zero, List.getElem?_append_right (by simp),
                List.length_replicate, show m + 1 - m = 1 by omega, List.getElem?_cons_succ,
                List.getElem?_cons_zero, Option.some.injEq] at hg
              omega
            have hd := congrArg (List.drop (m + 2)) heq'
            rw [List.drop_append_of_le_length hge2, List.drop_append] at hd
            simp only [List.length_replicate, show m + 2 - m = 2 by omega,
              List.drop_replicate, show m - (m + 2) = 0 by omega, List.replicate_zero,
              List.nil_append, List.drop_succ_cons] at hd
            obtain ⟨w, hw, hUw⟩ := ih (fun w hw ↦ hv w (List.mem_cons_of_mem _ hw))
              ⟨pre'.drop (m + 2), suf, by simpa [List.append_assoc] using hd⟩ hU'
            exact ⟨w, List.mem_cons_of_mem _ hw, hUw⟩
  simp only [mkVertSecGamma_eq] at hinf
  obtain ⟨pre, suf, heq⟩ := hinf
  cases pre with
  | nil =>
    exfalso
    simp only [List.nil_append, List.append_assoc, List.cons_append, List.cons.injEq] at heq
    cases U with
    | nil => simp only [List.nil_append, List.cons.injEq] at heq; omega
    | cons u0 us =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have := hU u0 List.mem_cons_self; omega
  | cons p0 pre' =>
    cases pre' with
    | nil =>
      exfalso
      simp only [List.cons_append, List.nil_append, List.append_assoc, List.cons.injEq] at heq
      omega
    | cons p1 pre'' =>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at heq
      obtain ⟨v, hv, hUv⟩ := haux (List.range n) (fun v hv ↦ List.mem_range.1 hv)
        ⟨pre'', suf, by simpa [List.append_assoc] using heq.2.2⟩ hU
      exact ⟨v, List.mem_range.1 hv, hUv⟩

private theorem sum_eq_length_of_le_one {l : List ℕ} (hle : ∀ a ∈ l, a ≤ 1)
    (hsum : l.sum = l.length) : ∀ a ∈ l, a = 1 := by
  induction l with
  | nil => intro _ h; simp at h
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons] at hsum
    have hx : x ≤ 1 := hle x List.mem_cons_self
    have hxs_le : xs.sum ≤ xs.length := by
      simpa [smul_eq_mul] using List.sum_le_length_nsmul xs 1
        (fun a ha ↦ hle a (List.mem_cons_of_mem _ ha))
    have hx1 : x = 1 := by omega
    have hxs_eq : xs.sum = xs.length := by omega
    intro a ha
    rcases List.mem_cons.1 ha with rfl | hmem
    · exact hx1
    · exact ih (fun b hb ↦ hle b (List.mem_cons_of_mem _ hb)) hxs_eq a hmem

/-! ### Correctness of `cliqueTo2EqEmpty` and Theorem 7 -/

/-- Exact reduction correctness: `x ∈ Clique ↔ cliqueTo2EqEmpty x ∈ StringEquationsEmptyBlocks`. -/
theorem cliqueTo2EqEmpty_mem_iff (x : CliqueInstance) :
    x ∈ Clique ↔ cliqueTo2EqEmpty x ∈ StringEquationsEmptyBlocks := by
  simp only [cliqueTo2EqEmpty_eq]
  by_cases hm2 : x.m ≤ 2
  · simp only [hm2, decide_true, ↓reduceIte]
    rw [← cliqueSmallDecide_eq_true_iff hm2]
    cases cliqueSmallDecide x
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      rintro ⟨_, σ, hsat⟩
      have h1 := hsat ⟨[0, 1], [0, 1]⟩ List.mem_cons_self
      have h2 := hsat ⟨[1, 0], [0, 1]⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [satisfiesEquation_iff] at h1 h2
      rw [h1] at h2; simp at h2
    · simp only [↓reduceIte, true_iff]
      refine ⟨by simp [yes2Empty_eq, StringEquationsSystem.wellFormed_iff,
        StringEquation.wellFormed_iff],
        fun b ↦ if b = 0 then [0] else [1], fun eq heq ↦ ?_⟩
      simp only [yes2Empty_eq, List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with rfl | rfl <;> rfl
  · simp only [hm2, decide_false, Bool.false_eq_true, ↓reduceIte]
    set n := x.graph.distinctVertices.length
    set es := cliqueOrderedEdges x.graph
    by_cases hbad : n < x.m ∨ es.length = 0
    · have hcond : (decide (n < x.m) || decide (es.length = 0)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hbad
      simp only [hcond, ↓reduceIte]
      have hx_not : x ∉ Clique := by
        intro hx
        rw [mem_Clique_iff_strict_chain] at hx
        obtain ⟨f, hflt, hfedge⟩ := hx
        rcases hbad with hn_lt | hes0
        · have hcard := Graph.le_card_of_mem_Clique
            (mem_Clique_iff_strict_chain x |>.2 ⟨f, hflt, hfedge⟩)
          rw [← Graph.length_distinctVertices] at hcard; omega
        · have := List.length_pos_of_mem (hfedge 0 1 (by omega) (by omega)).2
          dsimp only [es] at hes0; omega
      have hno : no2Empty ∉ StringEquationsEmptyBlocks := by
        rintro ⟨_, σ, hsat⟩
        have h1 := hsat ⟨[0, 1], [0, 1]⟩ List.mem_cons_self
        have h2 := hsat ⟨[1, 0], [0, 1]⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        simp only [satisfiesEquation_iff] at h1 h2
        rw [h1] at h2; simp at h2
      exact ⟨fun hx ↦ absurd hx hx_not, fun h ↦ absurd h hno⟩
    · have hcond : (decide (n < x.m) || decide (es.length = 0)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact not_or.1 hbad
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      push Not at hbad
      have hκ : cliqueCappedM x = x.m := Nat.min_eq_left (by omega)
      simp only [hκ]
      set κ := x.m
      set ps := orderedPairs κ
      set pLen := ps.length
      set K := wallLen7 κ
      set z := 2 * n + es.length + 2
      set γ := 2 * n + es.length + 3
      set phiBase := 2 * n + es.length + 4
      set vertSecG := mkVertSecGamma n (κ - 1) γ
      set edgeSec := mkEdgeSec (2 * n + 1) es
      set tail := [z] ++ vertSecG ++ [z] ++ edgeSec
      set tgt1 := List.replicate (2 * κ + 1) γ ++
        (List.range K).map (fun t ↦ phiBase + t) ++ tail
      set tgt2 := List.replicate (2 * κ + 1) γ ++
        (List.range K).map (fun t ↦ phiBase + (K - 1 - t)) ++ tail
      set blks1 := gammaBlocks7 (idG7 κ pLen) κ ++ phiBlocks7 κ pLen ++
        [idZ7] ++ vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) ++
        [idZ7'] ++ edgeBlocks7 κ ps (idX7' κ pLen)
      set blks2 := gammaBlocks7 (idG7' κ pLen) κ ++ phiBlocks7Rev κ pLen ++
        [idZ7'] ++ vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen) ++
        [idZ7] ++ edgeBlocks7 κ ps (idX7 κ pLen)
      have hK_ge2 : 2 ≤ K := by dsimp only [K, wallLen7_eq]; omega
      rw [mem_Clique_iff_strict_chain]
      constructor
      · rintro ⟨f, hflt, hfedge⟩
        -- Build vertex gaps around `[γ] ++ v^{κ-1} ++ [γ]` inside `vertSecG`
        let fullV : List (ℕ × List ℕ) := (List.range n).map fun v ↦ (v, [n + v + 1])
        let subV : List (ℕ × List ℕ) := (List.range κ).map fun i ↦ (f i, [n + f i + 1])
        have hsubV : subV <+ fullV := by
          have hsub_nat : (List.range κ).map f <+ List.range n := by
            refine sublist_of_pairwise_subset (R := (· < ·)) (fun _ _ _ h1 h2 ↦ lt_trans h1 h2)
              lt_irrefl ?_ List.pairwise_lt_range ?_
            · rw [List.pairwise_map]
              exact List.pairwise_lt_range.imp_of_mem fun {i j} _ hj hij ↦
                (hfedge i j hij (List.mem_range.1 hj)).1
            · intro v hv
              obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
              exact List.mem_range.2 (hflt i (List.mem_range.1 hi))
          have hcomp : ((fun v ↦ (v, [n + v + 1])) ∘ f) = fun i ↦ (f i, [n + f i + 1]) := rfl
          simpa [subV, fullV, List.map_map, hcomp] using hsub_nat.map fun v ↦ (v, [n + v + 1])
        obtain ⟨gapsA, hgapsA_len, _, hgapsA_eq⟩ := exists_gaps_of_sublist
          (fun v : ℕ ↦ [γ] ++ List.replicate (κ - 1) v ++ [γ]) [n] hsubV (by simp) fun p hp ↦ by
            obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; simp
        -- Build edge gaps around `[e.1, e.2]` inside `edgeSec`
        let fullE : List ((ℕ × ℕ) × List ℕ) :=
          es.zipIdx.map fun (e, idx) ↦ (e, [2 * n + 1 + idx + 1])
        let subPairs : List (ℕ × ℕ) := ps.map fun p ↦ (f p.1, f p.2)
        have hsub_pw : subPairs.Pairwise pairLexLt := by
          rw [List.pairwise_map]
          refine (pairLexLt_orderedPairs κ).imp_of_mem fun {p₁ p₂} hp₁ hp₂ hlt ↦ ?_
          obtain ⟨h1a, h1b, _⟩ := mem_orderedPairs_iff.1 hp₁
          obtain ⟨h2a, h2b, _⟩ := mem_orderedPairs_iff.1 hp₂
          rcases hlt with h1 | ⟨heq1, h2⟩
          · exact Or.inl (hfedge _ _ h1 h2a).1
          · exact Or.inr ⟨congrArg f heq1, (hfedge _ _ h2 h2b).1⟩
        have hsub_es : subPairs <+ es :=
          sublist_of_pairwise_subset (R := pairLexLt) (fun _ _ _ h1 h2 ↦ pairLexLt_trans h1 h2)
            pairLexLt_irrefl hsub_pw (pairLexLt_cliqueOrderedEdges x.graph) fun e he ↦ by
              obtain ⟨⟨i, j⟩, hp, rfl⟩ := List.mem_map.1 he
              obtain ⟨_, hj, hij⟩ := mem_orderedPairs_iff.1 hp
              exact (hfedge i j hij hj).2
        have hlift : ∀ {l₁ : List (ℕ × ℕ)} {l₂ : List ((ℕ × ℕ) × List ℕ)},
            l₁ <+ l₂.map Prod.fst →
              ∃ s : List ((ℕ × ℕ) × List ℕ), s <+ l₂ ∧ s.map Prod.fst = l₁ := by
          intro l₁ l₂ h
          induction l₂ generalizing l₁ with
          | nil =>
            simp only [List.map_nil, List.sublist_nil] at h
            exact ⟨[], List.nil_sublist _, h.symm⟩
          | cons q qs ih =>
            rw [List.map_cons] at h
            cases h with
            | cons _ h' =>
              obtain ⟨s, hs, hmap⟩ := ih h'
              exact ⟨s, List.Sublist.cons q hs, hmap⟩
            | cons_cons _ h' =>
              obtain ⟨s, hs, hmap⟩ := ih h'
              exact ⟨q :: s, List.Sublist.cons_cons q hs, by simp [hmap]⟩
        have hfullE_fst : fullE.map Prod.fst = es :=
          List.ext_getElem (by simp [fullE]) fun idx h1 _ ↦ by simp [fullE]
        obtain ⟨subE, hsubE_full, hsubE_map⟩ := hlift (hfullE_fst.symm ▸ hsub_es)
        obtain ⟨gapsB, hgapsB_len, _, hgapsB_eq⟩ := exists_gaps_of_sublist
          (fun e : ℕ × ℕ ↦ [e.1, e.2]) [2 * n + 1] hsubE_full (by simp) fun p hp ↦ by
            obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp; simp
        let σ : ℕ → List ℕ := fun b ↦
          if b < 2 then [z]
          else if b < κ + 3 then gapsA.getD (b - 2) []
          else if b < κ + pLen + 4 then gapsB.getD (b - (κ + 3)) []
          else if b < 5 * κ + pLen + 6 then [γ]
          else if b < 5 * κ + pLen + 6 + K then [phiBase + (b - (5 * κ + pLen + 6))]
          else if b < 5 * κ + pLen + 6 + K + κ * κ then
            [f ((b - (5 * κ + pLen + 6 + K)) / κ)]
          else [f ((b - (5 * κ + pLen + 6 + K + κ * κ)) / κ)]
        have hσ_Z : σ idZ7 = [z] := by simp [σ, idZ7_eq]
        have hσ_Z' : σ idZ7' = [z] := by simp [σ, idZ7'_eq]
        have hσ_A : ∀ i ≤ κ, σ (idA7 i) = gapsA.getD i [] := by
          intro i hi
          simp only [σ, idA7_eq, show ¬(2 + i < 2) by omega, show 2 + i < κ +
            3 by omega, ↓reduceIte,
            Nat.add_sub_cancel_left]
        have hσ_B : ∀ idx ≤ pLen, σ (idB7 κ idx) = gapsB.getD idx [] := by
          intro idx hidx
          simp only [σ, idB7_eq, show ¬(κ + 3 + idx < 2) by omega,
            show ¬(κ + 3 + idx < κ + 3) by omega, show κ + 3 + idx < κ + pLen + 4 by omega,
            ↓reduceIte, Nat.add_sub_cancel_left]
        have hσ_G : ∀ s < 2 * κ + 1, σ (idG7 κ pLen s) = [γ] := by
          intro s hs
          simp only [σ, idG7_eq, show ¬(κ + pLen + 4 + s < 2) by omega,
            show ¬(κ + pLen + 4 + s < κ + 3) by omega,
            show ¬(κ + pLen + 4 + s < κ + pLen + 4) by omega,
            show κ + pLen + 4 + s < 5 * κ + pLen + 6 by omega, ↓reduceIte]
        have hσ_G' : ∀ s < 2 * κ + 1, σ (idG7' κ pLen s) = [γ] := by
          intro s hs
          simp only [σ, idG7'_eq, show ¬(3 * κ + pLen + 5 + s < 2) by omega,
            show ¬(3 * κ + pLen + 5 + s < κ + 3) by omega,
            show ¬(3 * κ + pLen + 5 + s < κ + pLen + 4) by omega,
            show 3 * κ + pLen + 5 + s < 5 * κ + pLen + 6 by omega, ↓reduceIte]
        have hσ_Phi : ∀ t < K, σ (idPhi7 κ pLen t) = [phiBase + t] := by
          intro t ht
          simp only [σ, idPhi7_eq, show ¬(5 * κ + pLen + 6 + t < 2) by omega,
            show ¬(5 * κ + pLen + 6 + t < κ + 3) by omega,
            show ¬(5 * κ + pLen + 6 + t < κ + pLen + 4) by omega,
            show ¬(5 * κ + pLen + 6 + t < 5 * κ + pLen + 6) by omega,
            show 5 * κ + pLen + 6 + t < 5 * κ + pLen + 6 + K by omega, ↓reduceIte,
            Nat.add_sub_cancel_left]
        have hσ_X : ∀ i < κ, ∀ j < κ, σ (idX7 κ pLen i j) = [f i] := by
          intro i hi j hj
          have hlt_sq : i * κ + j < κ * κ := by
            calc i * κ + j < i * κ + κ := by omega
              _ = (i + 1) * κ := by ring
              _ ≤ κ * κ := Nat.mul_le_mul_right κ hi
          have hdiv : (i * κ + j) / κ = i := by
            rw [Nat.mul_comm i κ, Nat.mul_add_div (by omega : 0 < κ), Nat.div_eq_of_lt hj,
              Nat.add_zero]
          simp only [σ, idX7_eq, K, show ¬(5 * κ + pLen + 6 + wallLen7 κ + (i * κ +
            j) < 2) by omega,
            show ¬(5 * κ + pLen + 6 + wallLen7 κ + (i * κ + j) < κ + 3) by omega,
            show ¬(5 * κ + pLen + 6 + wallLen7 κ + (i * κ + j) < κ + pLen + 4) by omega,
            show ¬(5 * κ + pLen + 6 + wallLen7 κ + (i * κ + j) < 5 * κ + pLen + 6) by omega,
            show ¬(5 * κ + pLen + 6 + wallLen7 κ + (i * κ + j) <
              5 * κ + pLen + 6 + wallLen7 κ) by omega,
            show 5 * κ + pLen + 6 + wallLen7 κ + (i * κ + j) <
              5 * κ + pLen + 6 + wallLen7 κ + κ * κ by omega,
            ↓reduceIte, Nat.add_sub_cancel_left, hdiv]
        have hσ_X' : ∀ i < κ, ∀ j < κ, σ (idX7' κ pLen i j) = [f i] := by
          intro i hi j hj
          have hdiv : (i * κ + j) / κ = i := by
            rw [Nat.mul_comm i κ, Nat.mul_add_div (by omega : 0 < κ), Nat.div_eq_of_lt hj,
              Nat.add_zero]
          simp only [σ, idX7'_eq, K,
            show ¬(5 * κ + pLen + 6 + wallLen7 κ + κ * κ + (i * κ + j) < 2) by omega,
            show ¬(5 * κ + pLen + 6 + wallLen7 κ + κ * κ + (i * κ + j) < κ + 3) by omega,
            show ¬(5 * κ + pLen + 6 + wallLen7 κ + κ * κ + (i * κ + j) < κ + pLen + 4) by omega,
            show ¬(5 * κ + pLen + 6 + wallLen7 κ + κ * κ + (i * κ + j) <
              5 * κ + pLen + 6) by omega,
            show ¬(5 * κ + pLen + 6 + wallLen7 κ + κ * κ + (i * κ + j) <
              5 * κ + pLen + 6 + wallLen7 κ) by omega,
            show ¬(5 * κ + pLen + 6 + wallLen7 κ + κ * κ + (i * κ + j) <
              5 * κ + pLen + 6 + wallLen7 κ + κ * κ) by omega,
            ↓reduceIte, Nat.add_sub_cancel_left, hdiv]
        have heval_G : ∀ mkG : ℕ → ℕ, (∀ s < 2 * κ + 1, σ (mkG s) = [γ]) →
            evalBlocks σ (gammaBlocks7 mkG κ) = List.replicate (2 * κ + 1) γ := by
          intro mkG hmkG
          simp only [evalBlocks_eq_flatMap, gammaBlocks7_eq]
          rw [List.flatMap_map,
            List.flatMap_def]
          have hmap : ((List.range (2 * κ + 1)).map fun s ↦ σ (mkG s)) =
              List.replicate (2 * κ + 1) [γ] :=
            List.ext_getElem (by simp) fun s hs _ ↦ by
              simp only [List.length_map, List.length_range] at hs
              simp [hmkG s hs]
          rw [hmap, List.flatten_replicate_singleton]
        have heval_Phi1 : evalBlocks σ (phiBlocks7 κ pLen) =
            (List.range K).map fun t ↦ phiBase + t := by
          simp only [evalBlocks_eq_flatMap, phiBlocks7_eq]
          rw [List.flatMap_map,
            List.flatMap_def]
          have hmap : ((List.range K).map fun t ↦ σ (idPhi7 κ pLen t)) =
              (List.range K).map fun t ↦ [phiBase + t] :=
            List.ext_getElem (by simp) fun t ht _ ↦ by
              simp only [List.length_map, List.length_range] at ht
              simp [hσ_Phi t ht]
          rw [hmap]
          clear hmap
          induction (List.range K) with
          | nil => rfl
          | cons a as ih => simp [ih]
        have heval_Phi2 : evalBlocks σ (phiBlocks7Rev κ pLen) =
            (List.range K).map fun t ↦ phiBase + (K - 1 - t) := by
          simp only [evalBlocks_eq_flatMap, phiBlocks7Rev_eq]
          rw [List.flatMap_map,
            List.flatMap_def]
          have hmap : ((List.range K).map fun t ↦ σ (idPhi7 κ pLen (K - 1 - t))) =
              (List.range K).map fun t ↦ [phiBase + (K - 1 - t)] :=
            List.ext_getElem (by simp) fun t ht _ ↦ by
              simp only [List.length_map, List.length_range] at ht
              simp [hσ_Phi (K - 1 - t) (by omega)]
          rw [hmap]
          clear hmap
          induction (List.range K) with
          | nil => rfl
          | cons a as ih => simp [ih]
        have heval_vert : ∀ (mkG : ℕ → ℕ) (mkX : ℕ → ℕ → ℕ),
            (∀ s < 2 * κ + 1, σ (mkG s) = [γ]) →
            (∀ i < κ, ∀ j < κ, σ (mkX i j) = [f i]) →
            evalBlocks σ (vertBlocks7 κ mkG mkX) = vertSecG := by
          intro mkG mkX hmkG hmkX
          simp only [vertBlocks7_eq]
          rw [evalBlocks_append, evalBlocks_cons,
            evalBlocks_cons, evalBlocks_nil,
            List.append_nil, hmkG 0 (by omega), hσ_A 0 (Nat.zero_le _), List.append_assoc]
          have hflat : evalBlocks σ ((List.range κ).flatMap fun i ↦
              [mkG (2 * i + 1)] ++ ((List.range κ).filter fun j ↦ decide (j ≠ i)).map (mkX i) ++
                [mkG (2 * i + 2), idA7 (i + 1)]) =
              subV.zipIdx.flatMap fun (p, idx) ↦
                ([γ] ++ List.replicate (κ - 1) p.1 ++ [γ]) ++ gapsA.getD (idx + 1) [] := by
            simp only [evalBlocks_eq_flatMap]
            rw [List.flatMap_assoc, List.flatMap_def,
              List.flatMap_def]
            congr 1
            refine List.ext_getElem (by simp [subV]) fun i h1 _ ↦ ?_
            simp only [List.length_map, List.length_range] at h1
            have hfilt_len : ((List.range κ).filter fun j ↦ decide (j ≠ i)).length = κ - 1 := by
              have hcard := List.toFinset_card_of_nodup
                ((List.nodup_range (n := κ)).filter (fun j ↦ decide (j ≠ i)))
              have hset : ((List.range κ).filter fun j ↦ decide (j ≠ i)).toFinset =
                  (Finset.range κ).erase i := by ext a; simp [and_comm]
              rw [hset, Finset.card_erase_of_mem (Finset.mem_range.2 h1),
                Finset.card_range] at hcard
              exact hcard.symm
            have hrep : (((List.range κ).filter fun j ↦ decide (j ≠ i)).map (mkX i)).flatMap σ =
                List.replicate (κ - 1) (f i) := by
              rw [List.flatMap_map, List.flatMap_def]
              have hmap : (((List.range κ).filter fun j ↦ decide (j ≠ i)).map fun j ↦
                  σ (mkX i j)) = List.replicate (κ - 1) [f i] := by
                refine List.ext_getElem
                  (by simp only [List.length_map, List.length_replicate, hfilt_len])
                  fun idx hidx _ ↦ ?_
                simp only [List.length_map] at hidx
                have hj_mem : ((List.range κ).filter fun j ↦ decide (j ≠ i))[idx] < κ :=
                  List.mem_range.1 (List.mem_filter.1 (List.getElem_mem hidx)).1
                simp only [List.getElem_map, List.getElem_replicate]
                exact hmkX i h1 _ hj_mem
              rw [hmap, List.flatten_replicate_singleton]
            simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, Nat.zero_add,
              subV, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
              hmkG (2 * i + 1) (by omega), hmkG (2 * i + 2) (by omega), hrep, hσ_A (i + 1) h1,
              List.append_assoc]
          rw [hflat, ← hgapsA_eq]
          simp only [vertSecG, mkVertSecGamma_eq, fullV, List.flatMap_map, List.append_assoc]
          rfl
        have heval_edge : ∀ mkX : ℕ → ℕ → ℕ, (∀ i < κ, ∀ j < κ, σ (mkX i j) = [f i]) →
            evalBlocks σ (edgeBlocks7 κ ps mkX) = edgeSec := by
          intro mkX hmkX
          have hsubE_len : subE.length = ps.length := by
            have := congrArg List.length hsubE_map; simpa [subPairs] using this
          have hsubE_get : ∀ idx (h : idx < ps.length),
              (subE[idx]'(hsubE_len ▸ h)).1 = (f ps[idx].1, f ps[idx].2) := by
            intro idx h
            have := congrArg (fun l ↦ l[idx]?) hsubE_map
            simp only [List.getElem?_map, List.getElem?_eq_getElem (hsubE_len ▸ h), Option.map_some,
              subPairs, List.getElem?_eq_getElem h, Option.some.injEq] at this
            exact this
          simp only [edgeBlocks7_eq]
          rw [evalBlocks_append, evalBlocks_cons,
            evalBlocks_nil, List.append_nil,
            hσ_B 0 (Nat.zero_le _)]
          have hflat : evalBlocks σ (ps.zipIdx.flatMap fun (p, idx) ↦
              [mkX p.1 p.2, mkX p.2 p.1, idB7 κ (idx + 1)]) =
              subE.zipIdx.flatMap fun (p, idx) ↦ [p.1.1, p.1.2] ++ gapsB.getD (idx + 1) [] := by
            simp only [evalBlocks_eq_flatMap]
            rw [List.flatMap_assoc, List.flatMap_def,
              List.flatMap_def]
            congr 1
            refine List.ext_getElem (by simp [hsubE_len]) fun idx h1 _ ↦ ?_
            simp only [List.length_map, List.length_zipIdx] at h1
            obtain ⟨h1a, h1b, _⟩ := mem_orderedPairs_iff.1 (List.getElem_mem h1)
            have h1a' : ps[idx].1 < κ := h1a
            have h1b' : ps[idx].2 < κ := h1b
            simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, hσ_B (idx + 1) h1, hsubE_get idx h1]
            rw [hmkX _ h1a' _ h1b', hmkX _ h1b' _ h1a']
            rfl
          rw [hflat, ← hgapsB_eq]
          simp only [edgeSec, mkEdgeSec_eq, fullE, List.flatMap_map]
          rfl
        refine ⟨?_, σ, ?_⟩
        · intro eq heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
          rcases heq with rfl | rfl <;>
            exact ⟨by simp [tgt1, tgt2, tail], by simp [blks1, blks2, gammaBlocks7_eq]⟩
        · intro eq heq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
          rcases heq with rfl | rfl
          · simp only [satisfiesEquation_iff, blks1, evalBlocks_append, evalBlocks_cons,
              evalBlocks_nil, List.append_nil, heval_G (idG7 κ pLen) hσ_G, heval_Phi1,
              hσ_Z, hσ_Z', heval_vert (idG7' κ pLen) (idX7 κ pLen) hσ_G' hσ_X,
              heval_edge (idX7' κ pLen) hσ_X', tgt1, tail, List.append_assoc]
          · simp only [satisfiesEquation_iff, blks2, evalBlocks_append, evalBlocks_cons,
              evalBlocks_nil, List.append_nil, heval_G (idG7' κ pLen) hσ_G', heval_Phi2,
              hσ_Z, hσ_Z', heval_vert (idG7 κ pLen) (idX7' κ pLen) hσ_G hσ_X',
              heval_edge (idX7 κ pLen) hσ_X, tgt2, tail, List.append_assoc]
      · -- Backward direction `(⇐)`: reversal-wall pinning ⇒ `σ(Γ)=[γ]` ⇒ `σ(Z)=[z]` ⇒ clique!
        rintro ⟨_, σ, hsat⟩
        have hsat1 : evalBlocks σ blks1 = tgt1 := hsat ⟨tgt1, blks1⟩ List.mem_cons_self
        have hsat2 : evalBlocks σ blks2 = tgt2 :=
          hsat ⟨tgt2, blks2⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        -- Helper: every element of `tail` is strictly less than `phiBase`
        have htail_lt : ∀ a ∈ tail, a < phiBase := by
          intro a ha
          simp only [tail, vertSecG, mkVertSecGamma_eq, edgeSec, mkEdgeSec_eq, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range,
            List.mem_replicate] at ha
          rcases ha with (((rfl | ((rfl | rfl) | ⟨v, hv, (rfl | ⟨_, rfl⟩) | rfl | rfl⟩)) | rfl) |
            (rfl | ⟨⟨e, idx⟩, hmem, hm⟩))
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · have hidx : idx < es.length := by
              obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
              simp only [List.length_zipIdx] at hk
              simp only [List.getElem_zipIdx, Nat.zero_add] at hget
              rw [← (Prod.mk.inj hget).2]; exact hk
            obtain ⟨he1, he2, _⟩ := mem_cliqueOrderedEdges_iff.1 (mem_of_mem_zipIdx hmem)
            dsimp only at he1 he2 hm
            rcases hm with rfl | rfl | rfl <;> omega
        have hprops := cliqueTo2EqEmpty_props x
        have hsys_eq : cliqueTo2EqEmpty x = ⟨[⟨tgt1, blks1⟩, ⟨tgt2, blks2⟩]⟩ := by
          simp only [cliqueTo2EqEmpty_eq]
          have hm2' : ¬x.m ≤ 2 := hm2
          have hcond' : (decide (x.graph.distinctVertices.length < x.m) ||
              decide ((cliqueOrderedEdges x.graph).length = 0)) = false := hcond
          simp only [hm2', decide_false, Bool.false_eq_true, ↓reduceIte, hcond', hκ]
          rfl
        have hnd1 : blks1.Nodup := by
          have := hprops.2.1; rw [hsys_eq] at this
          exact this ⟨tgt1, blks1⟩ List.mem_cons_self
        have hnd2 : blks2.Nodup := by
          have := hprops.2.1; rw [hsys_eq] at this
          exact this ⟨tgt2, blks2⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hblks_same : ∀ b, b ∈ blks1 ↔ b ∈ blks2 := by
          intro b
          have hnj := hprops.2.2.1; rw [hsys_eq] at hnj
          constructor
          · intro hm
            have hnot1 : ¬(⟨[⟨tgt1, blks1⟩, ⟨tgt2, blks2⟩]⟩ : StringEquationsSystem).IsJoker b :=
              hnj b (StringEquationsSystem.mem_blockVars_iff.2 ⟨⟨tgt1, blks1⟩, List.mem_cons_self,
                hm⟩)
            simp only [StringEquationsSystem.isJoker_iff, StringEquationsSystem.occCount_eq,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append] at hnot1
            have hc1 : blks1.count b = 1 := List.count_eq_one_of_mem hnd1 hm
            by_contra hm2'
            have hc2 : blks2.count b = 0 := List.count_eq_zero.2 hm2'
            omega
          · intro hm
            have hnot1 : ¬(⟨[⟨tgt1, blks1⟩, ⟨tgt2, blks2⟩]⟩ : StringEquationsSystem).IsJoker b :=
              hnj b (StringEquationsSystem.mem_blockVars_iff.2
                ⟨⟨tgt2, blks2⟩, List.mem_cons_of_mem _ List.mem_cons_self, hm⟩)
            simp only [StringEquationsSystem.isJoker_iff, StringEquationsSystem.occCount_eq,
              List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append] at hnot1
            have hc2 : blks2.count b = 1 := List.count_eq_one_of_mem hnd2 hm
            by_contra hm1'
            have hc1 : blks1.count b = 0 := List.count_eq_zero.2 hm1'
            omega
        obtain ⟨heval_G1, heval_G2, heval_tail1, heval_tail2⟩ :=
          reversal_wall_extract (by omega) htail_lt hnd1 hnd2 hblks_same hsat1 hsat2
        -- Force `σ (idG7 s) = [γ]` and `σ (idG7' s) = [γ]` for all `s < 2κ + 1`!
        have hno_gg : ¬([γ, γ] <:+: tail) :=
          no_double_gamma_in_tail (by omega)
            (fun e he ↦ ⟨(mem_cliqueOrderedEdges_iff.1 he).1,
              (mem_cliqueOrderedEdges_iff.1 he).2.1⟩)
            le_rfl (by omega)
        have hG_pin : ∀ (mkG : ℕ → ℕ),
            evalBlocks σ (gammaBlocks7 mkG κ) = List.replicate (2 * κ + 1) γ →
            (∀ s < 2 * κ + 1, σ (mkG s) <:+: tail) →
            ∀ s < 2 * κ + 1, σ (mkG s) = [γ] := by
          intro mkG hrep hinf_tail
          have hall_γ : ∀ s < 2 * κ + 1, ∀ a ∈ σ (mkG s), a = γ := by
            intro s hs a ha
            have hm : a ∈ List.replicate (2 * κ + 1) γ := by
              rw [← hrep]
              exact List.mem_flatMap.2 ⟨mkG s, List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩, ha⟩
            exact (List.mem_replicate.1 hm).2
          have hle1 : ∀ s < 2 * κ + 1, (σ (mkG s)).length ≤ 1 := by
            intro s hs
            by_contra hgt; push Not at hgt
            rcases h : σ (mkG s) with _ | ⟨a, _ | ⟨b, rest⟩⟩
            · simp [h] at hgt
            · simp [h] at hgt
            · have ha := hall_γ s hs a (by simp [h])
              have hb := hall_γ s hs b (by simp [h])
              subst ha; subst hb
              exact hno_gg (List.IsInfix.trans (⟨[], rest, by simp [h]⟩ : [γ, γ] <:+: σ (mkG s))
                (hinf_tail s hs))
          have hsum_eq : ((List.range (2 * κ + 1)).map fun s ↦ (σ (mkG s)).length).sum =
              ((List.range (2 * κ + 1)).map fun s ↦ (σ (mkG s)).length).length := by
            have hl := congrArg List.length hrep
            simp only [evalBlocks_eq_flatMap, gammaBlocks7_eq, List.flatMap_map,
              List.length_flatMap,
              List.length_replicate] at hl
            simpa using hl
          have heq1 := sum_eq_length_of_le_one
            (fun y hy ↦ by obtain ⟨s, hs, rfl⟩ :=
              List.mem_map.1 hy; exact hle1 s (List.mem_range.1 hs))
            hsum_eq
          intro s hs
          have hlen1 : (σ (mkG s)).length = 1 :=
            heq1 _ (List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩)
          rcases h : σ (mkG s) with _ | ⟨a, rest⟩
          · simp [h] at hlen1
          · cases rest with
            | cons _ _ => simp [h] at hlen1
            | nil => rw [hall_γ s hs a (by simp [h])]
        have hG_inf_tail : ∀ (mkG : ℕ → ℕ) (mkX : ℕ → ℕ → ℕ) (z₁ z₂ : ℕ) (mkE : ℕ → ℕ → ℕ),
            evalBlocks σ ([z₁] ++ vertBlocks7 κ mkG mkX ++ [z₂] ++ edgeBlocks7 κ ps mkE) = tail →
            ∀ s < 2 * κ + 1, σ (mkG s) <:+: tail := by
          intro mkG mkX z₁ z₂ mkE hteq s hs
          obtain ⟨preV, sufV, hVeq, _⟩ := vertBlocks7_gamma_order κ mkG mkX s hs
          refine ⟨evalBlocks σ ([z₁] ++ preV),
            evalBlocks σ (sufV ++ [z₂] ++ edgeBlocks7 κ ps mkE), ?_⟩
          rw [← hteq, hVeq]; simp [evalBlocks_append, evalBlocks_cons, List.append_assoc]
        have hσ_G_eq : ∀ s < 2 * κ + 1, σ (idG7 κ pLen s) = [γ] :=
          hG_pin (idG7 κ pLen) heval_G1 (hG_inf_tail _ _ _ _ _ heval_tail2)
        have hσ_G'_eq : ∀ s < 2 * κ + 1, σ (idG7' κ pLen s) = [γ] :=
          hG_pin (idG7' κ pLen) heval_G2 (hG_inf_tail _ _ _ _ _ heval_tail1)
        -- Now `σ idZ7` and `σ idZ7'` MUST start with `z` (since `σ (idG7' 0) = [γ] ≠ [z]`)!
        have hZ_head : (σ idZ7).head? = some z := by
          have h := congrArg List.head? heval_tail1
          have hG0 : σ (idG7' κ (orderedPairs κ).length 0) = [γ] := hσ_G'_eq 0 (by omega)
          simp only [vertBlocks7_eq, evalBlocks_append, evalBlocks_cons, evalBlocks_nil,
            List.append_nil, hG0, tail, List.cons_append, List.nil_append] at h
          cases hz0 : σ idZ7 with
          | nil =>
            simp only [hz0, List.nil_append, List.head?_cons, Option.some.injEq] at h; omega
          | cons a as =>
            simp only [hz0, List.cons_append, List.head?_cons, Option.some.injEq] at h
            simp [h]
        have hZ'_head : (σ idZ7').head? = some z := by
          have h := congrArg List.head? heval_tail2
          have hG0 : σ (idG7 κ (orderedPairs κ).length 0) = [γ] := hσ_G_eq 0 (by omega)
          simp only [vertBlocks7_eq, evalBlocks_append, evalBlocks_cons, evalBlocks_nil,
            List.append_nil, hG0, tail, List.cons_append, List.nil_append] at h
          cases hz0 : σ idZ7' with
          | nil =>
            simp only [hz0, List.nil_append, List.head?_cons, Option.some.injEq] at h; omega
          | cons a as =>
            simp only [hz0, List.cons_append, List.head?_cons, Option.some.injEq] at h
            simp [h]
        -- Split `tail` at `z`, identical to Theorem 6!
        have hz_not_vert : z ∉ vertSecG := by
          simp only [vertSecG, mkVertSecGamma_eq, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false, List.mem_flatMap, List.mem_range, List.mem_replicate]
          rintro (h | h | ⟨v, hv, h | ⟨_, rfl⟩ | h | h⟩) <;> omega
        have hz_not_edge : z ∉ edgeSec := by
          simp only [edgeSec, mkEdgeSec_eq, List.mem_append, List.mem_singleton, List.mem_flatMap]
          rintro (h | ⟨⟨e, idx⟩, hmem, hm⟩)
          · omega
          · have hidx : idx < es.length := by
              obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
              simp only [List.length_zipIdx] at hk
              simp only [List.getElem_zipIdx, Nat.zero_add] at hget
              rw [← (Prod.mk.inj hget).2]; exact hk
            obtain ⟨he1, he2, _⟩ := mem_cliqueOrderedEdges_iff.1 (mem_of_mem_zipIdx hmem)
            dsimp only at he1 he2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with h | h | h <;> omega
        have hz_split : ∀ (u v : List ℕ), u ≠ [] → u ++ z :: v = tail →
            u = z :: vertSecG ∧ v = edgeSec := by
          intro u v hu heq
          rcases hu_eq : u with _ | ⟨u0, us⟩
          · exact absurd hu_eq hu
          · rw [hu_eq] at heq
            simp only [tail, List.append_assoc, List.cons_append, List.nil_append,
              List.cons.injEq] at heq
            rcases heq with ⟨rfl, heq'⟩
            have hus_nz : z ∉ us := by
              intro hmem
              have hcnt := congrArg (List.count z) heq'
              have h1 : (us ++ z :: v).count z ≥ 2 := by
                rw [List.count_append, List.count_cons_self]
                have := List.count_pos_iff.2 hmem; omega
              have h2 : (vertSecG ++ z :: edgeSec).count z = 1 := by
                rw [List.count_append, List.count_cons_self,
                  List.count_eq_zero.2 hz_not_vert, List.count_eq_zero.2 hz_not_edge]
              omega
            obtain ⟨h1, h2⟩ := list_split_unique_char hus_nz hz_not_vert heq'
            exact ⟨congrArg (z :: ·) h1, h2⟩
        rcases hZe : σ idZ7 with _ | ⟨a, restZ⟩
        · simp [hZe] at hZ_head
        rcases hZ'e : σ idZ7' with _ | ⟨b, restZ'⟩
        · simp [hZ'e] at hZ'_head
        rw [hZe] at hZ_head; rw [hZ'e] at hZ'_head
        simp only [List.head?_cons, Option.some.injEq] at hZ_head hZ'_head
        subst hZ_head; subst hZ'_head
        have hsplit1 : (z :: restZ ++ evalBlocks σ (vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen))) =
            z :: vertSecG ∧ restZ' ++ evalBlocks σ (edgeBlocks7 κ ps (idX7' κ pLen)) = edgeSec := by
          refine hz_split _ _ (by simp) ?_
          simpa [evalBlocks_append, evalBlocks_cons, evalBlocks_nil, hZe, hZ'e,
            List.append_assoc] using heval_tail1
        have hsplit2 : (z :: restZ' ++ evalBlocks σ (vertBlocks7 κ (idG7 κ pLen) (idX7' κ pLen))) =
            z :: vertSecG ∧ restZ ++ evalBlocks σ (edgeBlocks7 κ ps (idX7 κ pLen)) = edgeSec := by
          refine hz_split _ _ (by simp) ?_
          simpa [evalBlocks_append, evalBlocks_cons, evalBlocks_nil, hZe, hZ'e,
            List.append_assoc] using heval_tail2
        have hrestZ : restZ = [] := by
          rcases hr' : restZ with _ | ⟨c, cs⟩
          · rfl
          · exfalso
            have h1 := congrArg List.head? (List.cons.inj hsplit1.1).2
            have h2 := congrArg List.head? hsplit2.2
            simp [hr', vertSecG, mkVertSecGamma_eq, edgeSec, mkEdgeSec_eq] at h1 h2
            omega
        subst hrestZ
        have hvert_eq : evalBlocks σ (vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen)) = vertSecG :=
          (List.cons.inj hsplit1.1).2
        have hedge_eq : evalBlocks σ (edgeBlocks7 κ ps (idX7 κ pLen)) = edgeSec := by
          simpa using hsplit2.2
        -- Each vertex group `U_i` is bracketed by `[γ] ++ U_i ++ [γ] <:+: vertSecG`!
        have hX_inf_vert_gamma : ∀ i < κ,
            [γ] ++ evalBlocks σ (((List.range κ).filter fun j ↦ decide (j ≠
              i)).map (idX7 κ pLen i)) ++
              [γ] <:+: vertSecG := by
          intro i hi
          obtain ⟨pre, suf, hsp⟩ := List.append_of_mem (List.mem_range.2 hi)
          have hinf_b : [idG7' κ pLen (2 * i + 1)] ++
              ((List.range κ).filter fun j ↦ decide (j ≠ i)).map (idX7 κ pLen i) ++
              [idG7' κ pLen (2 * i + 2)] <:+: vertBlocks7 κ (idG7' κ pLen) (idX7 κ pLen) := by
            refine ⟨[idG7' κ pLen 0, idA7 0] ++ pre.flatMap (fun r ↦
                [idG7' κ pLen (2 * r + 1)] ++
                  ((List.range κ).filter fun j ↦ decide (j ≠ r)).map (idX7 κ pLen r) ++
                  [idG7' κ pLen (2 * r + 2), idA7 (r + 1)]),
              [idA7 (i + 1)] ++ suf.flatMap (fun r ↦
                [idG7' κ pLen (2 * r + 1)] ++
                  ((List.range κ).filter fun j ↦ decide (j ≠ r)).map (idX7 κ pLen r) ++
                  [idG7' κ pLen (2 * r + 2), idA7 (r + 1)]), ?_⟩
            simp [vertBlocks7_eq, hsp, List.flatMap_append, List.flatMap_cons, List.append_assoc]
          obtain ⟨pb, sb, hbeq⟩ := hinf_b
          refine ⟨evalBlocks σ pb, evalBlocks σ sb, ?_⟩
          rw [← hvert_eq, ← hbeq]
          simp only [evalBlocks_append, evalBlocks_cons, evalBlocks_nil, List.append_nil,
            hσ_G'_eq (2 * i + 1) (by omega), hσ_G'_eq (2 * i + 2) (by omega), List.append_assoc]
        have hX_inf_edge : ∀ i j, i < j → j < κ →
            σ (idX7 κ pLen i j) ++ σ (idX7 κ pLen j i) <:+: edgeSec := by
          intro i j hij hj
          have hp : (i, j) ∈ ps := mem_orderedPairs_iff.2 ⟨hij.trans hj, hj, hij⟩
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hp
          have hmem_z : ((i, j), idx) ∈ ps.zipIdx := by
            have hmem' : ps.zipIdx[idx]'(by simp [hidx]) ∈ ps.zipIdx := List.getElem_mem _
            simpa [hget] using hmem'
          obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hmem_z
          have hinf_b : [idX7 κ pLen i j, idX7 κ pLen j i] <:+: edgeBlocks7 κ ps (idX7 κ pLen) := by
            refine ⟨[idB7 κ 0] ++ pre.flatMap (fun (p, r) ↦
                [idX7 κ pLen p.1 p.2, idX7 κ pLen p.2 p.1, idB7 κ (r + 1)]),
              [idB7 κ (idx + 1)] ++ suf.flatMap (fun (p, r) ↦
                [idX7 κ pLen p.1 p.2, idX7 κ pLen p.2 p.1, idB7 κ (r + 1)]), ?_⟩
            simp [edgeBlocks7_eq, hsp, List.flatMap_append, List.flatMap_cons, List.append_assoc]
          obtain ⟨pb, sb, hbeq⟩ := hinf_b
          refine ⟨evalBlocks σ pb, evalBlocks σ sb, ?_⟩
          rw [← hedge_eq, ← hbeq, evalBlocks_append, evalBlocks_append]
          simp [evalBlocks_eq_flatMap]
        have hX_single_inf : ∀ i < κ, ∀ j < κ, j ≠ i →
            σ (idX7 κ pLen i j) <:+: vertSecG ∧ σ (idX7 κ pLen i j) <:+: edgeSec := by
          intro i hi j hj hji
          constructor
          · have hmem : idX7 κ pLen i j ∈
                ((List.range κ).filter fun r ↦ decide (r ≠ i)).map (idX7 κ pLen i) :=
              List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, decide_eq_true hji⟩, rfl⟩
            obtain ⟨pre, suf, hsp⟩ := List.append_of_mem hmem
            have h1 : σ (idX7 κ pLen i j) <:+:
                evalBlocks σ (((List.range κ).filter fun r ↦ decide (r ≠ i)).map (idX7 κ pLen i)) :=
              ⟨evalBlocks σ pre, evalBlocks σ suf, by
                rw [hsp, evalBlocks_append, evalBlocks_cons, List.append_assoc]⟩
            exact h1.trans (List.IsInfix.trans (⟨[γ], [γ], rfl⟩ : _ <:+: _)
              (hX_inf_vert_gamma i hi))
          · rcases lt_trichotomy i j with hij | rfl | hlt
            · exact (List.prefix_append _ _).isInfix.trans (hX_inf_edge i j hij hj)
            · exact absurd rfl hji
            · exact (List.suffix_append _ _).isInfix.trans (hX_inf_edge j i hlt hi)
        have hX_lt_n : ∀ i < κ, ∀ j < κ, j ≠ i → ∀ a ∈ σ (idX7 κ pLen i j), a < n := by
          intro i hi j hj hji a ha
          obtain ⟨hv, he⟩ := hX_single_inf i hi j hj hji
          have hav : a ∈ vertSecG := hv.subset ha
          have hae : a ∈ edgeSec := he.subset ha
          have h1 : a < 2 * n + 1 ∨ a = γ := by
            simp only [vertSecG, mkVertSecGamma_eq, List.mem_append, List.mem_cons,
              List.not_mem_nil,
              or_false, List.mem_flatMap, List.mem_range, List.mem_replicate] at hav
            rcases hav with (rfl | rfl) | ⟨v, hvv, (rfl | ⟨_, rfl⟩) | rfl | rfl⟩ <;> omega
          have h2 : a < n ∨ (2 * n + 1 ≤ a ∧ a ≤ 2 * n + 1 + es.length) := by
            simp only [edgeSec, mkEdgeSec_eq, List.mem_append, List.mem_singleton,
              List.mem_flatMap] at hae
            rcases hae with rfl | ⟨⟨e, idx⟩, hmem, hm⟩
            · exact Or.inr ⟨le_rfl, by omega⟩
            · have hidx : idx < es.length := by
                obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
                simp only [List.length_zipIdx] at hk
                simp only [List.getElem_zipIdx, Nat.zero_add] at hget
                rw [← (Prod.mk.inj hget).2]; exact hk
              obtain ⟨he1, he2, _⟩ := mem_cliqueOrderedEdges_iff.1 (mem_of_mem_zipIdx hmem)
              dsimp only at he1 he2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl <;> omega
          omega
        -- Pin every `U_i = List.replicate (κ - 1) v` and hence every `σ (idX7 i j) = [v]`!
        have hgroup_const : ∀ i < κ, ∃ v < n, ∀ j < κ, j ≠ i → σ (idX7 κ pLen i j) = [v] := by
          intro i hi
          have hall_lt : ∀ a ∈ evalBlocks σ
              (((List.range κ).filter fun j ↦ decide (j ≠ i)).map (idX7 κ pLen i)), a < n := by
            intro a ha
            simp only [evalBlocks_eq_flatMap, List.mem_flatMap, List.mem_map, List.mem_filter,
              List.mem_range,
              decide_eq_true_eq] at ha
            obtain ⟨_, ⟨j, ⟨hj, hji⟩, rfl⟩, ha_mem⟩ := ha
            exact hX_lt_n i hi j hj hji a ha_mem
          obtain ⟨v, hv_lt, hU_eq⟩ := mkVertSecGamma_gamma_bracket (by omega)
            (hX_inf_vert_gamma i hi) hall_lt
          have hfilt_len : ((List.range κ).filter fun j ↦ decide (j ≠ i)).length = κ - 1 := by
            have hcard := List.toFinset_card_of_nodup
              ((List.nodup_range (n := κ)).filter (fun j ↦ decide (j ≠ i)))
            have hset : ((List.range κ).filter fun j ↦ decide (j ≠ i)).toFinset =
                (Finset.range κ).erase i := by ext a; simp [and_comm]
            rw [hset, Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range] at hcard
            exact hcard.symm
          have hX_all_v : ∀ j < κ, j ≠ i → ∀ a ∈ σ (idX7 κ pLen i j), a = v := by
            intro j hj hji a ha
            have hm : a ∈ List.replicate (κ - 1) v := by
              rw [← hU_eq]
              exact List.mem_flatMap.2 ⟨idX7 κ pLen i j, List.mem_map.2
                ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, decide_eq_true hji⟩, rfl⟩, ha⟩
            exact (List.mem_replicate.1 hm).2
          have hX_le1 : ∀ j < κ, j ≠ i → (σ (idX7 κ pLen i j)).length ≤ 1 := by
            intro j hj hji
            by_contra hgt; push Not at hgt
            rcases h : σ (idX7 κ pLen i j) with _ | ⟨a, _ | ⟨b, rest⟩⟩
            · simp [h] at hgt
            · simp [h] at hgt
            · have ha := hX_all_v j hj hji a (by simp [h])
              have hb := hX_all_v j hj hji b (by simp [h])
              rw [ha, hb] at h
              have h2inf : [v, v] <:+: edgeSec :=
                List.IsInfix.trans (⟨[], rest, by simp [h]⟩ : [v, v] <:+: σ (idX7 κ pLen i j))
                  (hX_single_inf i hi j hj hji).2
              have hv_lt_v := (mem_cliqueOrderedEdges_iff.1
                (mkEdgeSec_infix_two_mem h2inf (by omega) (by omega))).2.2.1
              omega
          have hsum_eq : ((((List.range κ).filter fun j ↦ decide (j ≠ i)).map
              fun j ↦ (σ (idX7 κ pLen i j)).length)).sum =
              ((((List.range κ).filter fun j ↦ decide (j ≠ i)).map
                fun j ↦ (σ (idX7 κ pLen i j)).length)).length := by
            have hl := congrArg List.length hU_eq
            simp only [evalBlocks_eq_flatMap, List.flatMap_map, List.length_flatMap,
              List.length_replicate] at hl
            simp only [List.length_map, hfilt_len, hl]
          have heq1 := sum_eq_length_of_le_one (fun y hy ↦ by
            obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
            simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
            exact hX_le1 j hj.1 hj.2) hsum_eq
          refine ⟨v, hv_lt, fun j hj hji ↦ ?_⟩
          have hl1 : (σ (idX7 κ pLen i j)).length = 1 :=
            heq1 _ (List.mem_map.2 ⟨j, List.mem_filter.2
              ⟨List.mem_range.2 hj, decide_eq_true hji⟩, rfl⟩)
          rcases h : σ (idX7 κ pLen i j) with _ | ⟨a, rest⟩
          · simp [h] at hl1
          · cases rest with
            | cons _ _ => simp [h] at hl1
            | nil => rw [hX_all_v j hj hji a (by simp [h])]
        classical
        choose! f hflt hfσ using hgroup_const
        refine ⟨f, hflt, fun i j hij hj ↦ ?_⟩
        have hinf := hX_inf_edge i j hij hj
        rw [hfσ i (hij.trans hj) j hj (by omega), hfσ j hj i (hij.trans hj) (by omega)] at hinf
        have hmem := mkEdgeSec_infix_two_mem hinf (by have := hflt i (hij.trans hj); omega)
          (by have := hflt j hj; omega)
        exact ⟨(mem_cliqueOrderedEdges_iff.1 hmem).2.2.1, hmem⟩

/-- **Theorem 7 (`prop:W-hard-2eq-emptyBlocks`, `arXiv:2104.14171`, §4)**:
`StringEquationsEmptyBlocks` with `r = 2` duplicate-free (and joker-free) equations is `W[1]`-hard
for parameter `c` (`maxEqSize`), and hence also for parameter `k` (`numBlocks`). -/
theorem thm_7_StringEquationsEmptyBlocks_r2_dupFree_noJokers_wOneHard :
    WHard 1 (encRestricted encStringEquations fun sys ↦
        sys.numEquations = 2 ∧ sys.IsDuplicateFree ∧ sys.HasNoJokers)
      (fun sys ↦ sys.1.maxEqSize) {sys | sys.1 ∈ StringEquationsEmptyBlocks} ∧
    WHard 1 encStringEquations StringEquationsSystem.maxEqSize
      {sys | sys.numEquations = 2 ∧ sys.IsDuplicateFree ∧ sys.HasNoJokers ∧
        sys ∈ StringEquationsEmptyBlocks} ∧
    WHard 1 encStringEquations StringEquationsSystem.maxEqSize StringEquationsEmptyBlocks ∧
    WHard 1 (encRestricted encStringEquations fun sys ↦
        sys.numEquations = 2 ∧ sys.IsDuplicateFree ∧ sys.HasNoJokers)
      (fun sys ↦ sys.1.numBlocks) {sys | sys.1 ∈ StringEquationsEmptyBlocks} := by
  have hred : FPTReducible encCliqueInstance
      (encRestricted encStringEquations fun sys ↦
        sys.numEquations = 2 ∧ sys.IsDuplicateFree ∧ sys.HasNoJokers)
      (·.m) (fun sys ↦ sys.1.maxEqSize) Clique {sys | sys.1 ∈ StringEquationsEmptyBlocks} :=
    FPTReducible.of_computableInPolyTime
      (computableInPolyTime_restricted_mk
        (fun x ↦ ⟨(cliqueTo2EqEmpty_props x).1, (cliqueTo2EqEmpty_props x).2.1,
          (cliqueTo2EqEmpty_props x).2.2.1⟩)
        computableInPolyTime_cliqueTo2EqEmpty)
      (h := fun κ ↦ 6 * κ * κ + 10 * κ + 13)
      (fun x ↦ (cliqueTo2EqEmpty_props x).2.2.2)
      cliqueTo2EqEmpty_mem_iff
  have hres : WHard 1 (encRestricted encStringEquations fun sys ↦
        sys.numEquations = 2 ∧ sys.IsDuplicateFree ∧ sys.HasNoJokers)
      (fun sys ↦ sys.1.maxEqSize) {sys | sys.1 ∈ StringEquationsEmptyBlocks} :=
    Clique_wHard.trans hred
  obtain ⟨hsub, hamb⟩ := wHard_ambient_of_restricted
    (κB := StringEquationsSystem.maxEqSize) hres
  have hk : WHard 1 (encRestricted encStringEquations fun sys ↦
        sys.numEquations = 2 ∧ sys.IsDuplicateFree ∧ sys.HasNoJokers)
      (fun sys ↦ sys.1.numBlocks) {sys | sys.1 ∈ StringEquationsEmptyBlocks} :=
    hres.trans (FPTReducible.of_computableInPolyTime ComputableInPolyTime.id'
      (h := fun c ↦ 2 * c) (fun sys ↦ by
        have hle := sys.1.numBlocks_le_mul
        rw [sys.2.1] at hle
        exact hle) fun _ ↦ Iff.rfl)
  refine ⟨hres, ?_, hamb, hk⟩
  simpa only [and_assoc] using hsub

/-- Non-vacuity witness for Theorem 7: a concrete 2-equation, 3-block duplicate-free, joker-free
satisfiable instance in `StringEquationsEmptyBlocks`. -/
theorem thm_7_nonvacuous :
    ∃ sys : StringEquationsSystem,
      sys.numEquations = 2 ∧ sys.IsDuplicateFree ∧ sys.HasNoJokers ∧
        3 ≤ sys.numBlocks ∧ sys ∈ StringEquationsEmptyBlocks := by
  let sys : StringEquationsSystem :=
    ⟨[⟨[0, 1, 2], [0, 1, 2]⟩, ⟨[2, 1, 0], [2, 1, 0]⟩]⟩
  refine ⟨sys, rfl, ?_, ?_, by decide, ?_⟩
  · intro eq heq
    simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at heq
    rcases heq with rfl | rfl <;> (simp only [StringEquation.isDuplicateFree_iff]; decide)
  · intro b hb
    simp only [sys, StringEquationsSystem.mem_blockVars_iff, List.mem_cons,
      List.not_mem_nil, or_false] at hb
    obtain ⟨_, rfl | rfl, hm⟩ := hb <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false] at hm;
       rcases hm with rfl | rfl | rfl <;>
         simp [sys, StringEquationsSystem.isJoker_iff, StringEquationsSystem.occCount_eq])
  · refine ⟨?_, fun b ↦ [b], ?_⟩
    · intro eq heq
      simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · intro eq heq
      simp only [sys, List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with rfl | rfl <;> rfl

end Papers.arxiv_2104_14171

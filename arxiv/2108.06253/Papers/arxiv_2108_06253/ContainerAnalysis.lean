module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo Campos, Matthew Coulson, Oriol
   Serra, Maximilian Wötzel, "The Typical Approximate Structure of Sets with Bounded Sumset",
   arXiv:2108.06253, https://arxiv.org/abs/2108.06253, DOI: https://doi.org/10.1137/22m1511801.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06253.ContainerRound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Codegree Preservation Across a Container Round

This module formalizes the single-round codegree analysis of Subsection 5.3 of Campos, Coulson,
Serra, and Wötzel (`arXiv:2108.06253`), proving codegree bound preservation across a container
round for nonzero shifted profiles together with a counterexample at the empty shifted profile,
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».lemma_alg_analysis_degrees`:
  codegree bound preservation from `G` to `roundOut` for nonzero shifted profiles.
* `Papers.«arxiv-2108.06253».not_lemma_alg_analysis_degrees_at_basisVec`:
  counterexample on three disjoint two-edge stars when `v = basisVec i'` (`v' = 0`).

## Source correspondence

* `main.tex:1041-1073` — `\label{lemma:alg-analysis-degrees}` (`lemma_alg_analysis_degrees`).

## Formalization notes

In `arXiv:2108.06253` (`main.tex:1041-1043`, `\label{lemma:alg-analysis-degrees}`), the statement
ranges over all `v ∈ \mathcal{V}(x)` with `v_{i'} > 0` without excluding `v = e_{i'}` (`v' = 0`).
Step `(S4)(b)` (`main.tex:998-1002`) only removes active hyperedges containing some `T ∈ M_v^{x'}`
with `v ∈ \mathcal{V}(x')` (hence `v ≠ 0`); on three disjoint two-edge stars (`9` vertices, `6`
edges) with `r = 1, r₀ = 2, m = 9, b = 3` and `I` equal to the three star centers, `v = e_0`
satisfies `\Delta_v(G) = 2 ≤ 2 = \Delta_v^x` while `\Delta_0(G_*) = 6 > 4 = \Delta_0^{x'}`
(`not_lemma_alg_analysis_degrees_at_basisVec`). Requiring `v - e_{i'} ∈ \mathcal{V}(x')` matches
`\label{dfn:Delta}` (`main.tex:913`) and every downstream use in Subsection 5.4 (`main.tex:1245`).
-/

public section

namespace Papers.arxiv_2108_06253

open Finset

/-! ### Subhypergraph monotonicity and codegree preservation -/

private lemma codegree_le_of_isSubhypergraph {V E : Type*} [DecidableEq V]
    {H₁ H₂ : MultiHypergraph V E} (hsub : H₁.IsSubhypergraph H₂) (L : Finset V) :
    codegree H₁ L ≤ codegree H₂ L := by
  rw [codegree_def, codegree_def]
  refine card_le_card fun e he ↦ ?_
  rw [mem_filter] at he ⊢
  exact ⟨hsub.2.1 he.1, (hsub.2.2 he.1).symm ▸ he.2⟩

private lemma maxCodegree_le_of_isSubhypergraph {V E : Type*} [DecidableEq V] {r : ℕ}
    {H₁ H₂ : MultiHypergraph V E} (hsub : H₁.IsSubhypergraph H₂)
    (parts : Fin r → Finset V) (v : Fin r → ℕ) :
    maxCodegree H₁ parts v ≤ maxCodegree H₂ parts v := by
  rw [maxCodegree_le_iff]
  intro L hL hv
  exact (codegree_le_of_isSubhypergraph hsub L).trans (codegree_le_maxCodegree (hL.trans hsub.1) hv)

private lemma codegree_extendOutHypergraph_le {V E : Type*} [DecidableEq V]
    {out active G : MultiHypergraph V E} {u : V}
    (hasub : active.IsSubhypergraph G) (T : Finset V) :
    codegree (extendOutHypergraph out active u) T ≤ codegree out T + codegree G (insert u T) := by
  classical
  rw [codegree_def, codegree_def, codegree_def]
  have hsub : (extendOutHypergraph out active u).edges.filter
      (fun e ↦ T ⊆ (extendOutHypergraph out active u).inc e) ⊆
      out.edges.filter (fun e ↦ T ⊆ out.inc e) ∪
        G.edges.filter (fun e ↦ insert u T ⊆ G.inc e) := by
    intro e he
    rw [mem_filter, mem_extendOutHypergraph_edges_iff] at he
    rw [mem_union, mem_filter, mem_filter]
    by_cases he_out : e ∈ out.edges
    · left
      exact ⟨he_out, (extendOutHypergraph_inc_of_mem_left he_out) ▸ he.2⟩
    · right
      have he_inc := he.1.resolve_left he_out
      obtain ⟨he_act, hu_act⟩ := MultiHypergraph.mem_incEdges_iff.mp he_inc
      have hinc_eq := extendOutHypergraph_inc_of_mem_right he_out he_inc
      rw [hinc_eq, hasub.2.2 he_act] at he
      refine ⟨hasub.2.1 he_act, insert_subset (hasub.2.2 he_act ▸ hu_act) ?_⟩
      exact he.2.trans sdiff_subset
  exact (card_le_card hsub).trans (card_union_le _ _)

private lemma codegree_extendOutHypergraph_eq_of_not_subset {V E : Type*} [DecidableEq V]
    {out active : MultiHypergraph V E} {u : V} {T : Finset V}
    (hnot : ∀ e ∈ active.edges, ¬ (T ⊆ active.inc e)) :
    codegree (extendOutHypergraph out active u) T = codegree out T := by
  rw [codegree_def, codegree_def]
  refine congrArg card (Subset.antisymm (fun e he ↦ ?_) (fun e he ↦ ?_))
  · rw [mem_filter, mem_extendOutHypergraph_edges_iff] at he
    rw [mem_filter]
    by_cases he_out : e ∈ out.edges
    · exact ⟨he_out, (extendOutHypergraph_inc_of_mem_left he_out) ▸ he.2⟩
    · have he_inc := he.1.resolve_left he_out
      have he_act := (MultiHypergraph.mem_incEdges_iff.mp he_inc).1
      rw [extendOutHypergraph_inc_of_mem_right he_out he_inc] at he
      exact False.elim (hnot e he_act (he.2.trans sdiff_subset))
  · rw [mem_filter] at he ⊢
    exact ⟨mem_extendOutHypergraph_edges_iff.mpr (Or.inl he.1),
      (extendOutHypergraph_inc_of_mem_left he.1).symm ▸ he.2⟩

/-- If every `v`-profile subset of `G` has codegree at most `deltaBound H parts r₀ m b x v` and
`v' = v - basisVec i'` remains a nonzero profile in `codegreeProfiles (x - basisVec i')`, then
every `v'`-profile subset of the round output hypergraph has codegree at most
`deltaBound H parts r₀ m b (x - basisVec i') v'`. -/
theorem lemma_alg_analysis_degrees {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) {G : MultiHypergraph V E} {parts : Fin r → Finset V}
    (r₀ m b : ℕ) {x : Fin r → ℕ} (hx : x ∈ edgeProfiles r r₀)
    (hbdd : IsPartiteBounded G parts x) (I : Finset V)
    {v : Fin r → ℕ} (hv : v ∈ codegreeProfiles x)
    (hv_pos : 0 < v (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1))
    (hv' : v - basisVec (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1) ∈
      codegreeProfiles (x - basisVec (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1)))
    (hdeg : (maxCodegree G parts v : ℝ) ≤ deltaBound H parts r₀ m b x v) :
    let i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
    let x' := x - basisVec i'
    (maxCodegree (roundOut H G parts r₀ m b x' i' I) parts (v - basisVec i') : ℝ) ≤
      deltaBound H parts r₀ m b x' (v - basisVec i') := by
  dsimp only
  set i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
  set x' := x - basisVec i'
  set v' := v - basisVec i'
  have hv'_mem : v' ∈ codegreeProfiles x' :=
    mem_codegreeProfiles_iff.mpr
      ⟨fun k ↦ Nat.sub_le_sub_right ((mem_codegreeProfiles_iff.mp hv).1 k) _,
        (mem_codegreeProfiles_iff.mp hv').2⟩
  set Δ' := deltaBound H parts r₀ m b x' v'
  have hv_add : v' + basisVec i' = v := by
    ext k
    by_cases hk : k = i'
    · subst hk; simp only [v', Pi.add_apply, Pi.sub_apply, basisVec_self]; omega
    · simp [v', hk]
  have hΔ_rec : 2 * deltaBound H parts r₀ m b x v ≤ Δ' := by
    have hrec := deltaBound_sub_basisVec H parts r₀ m b hx v'
    dsimp only at hrec
    rw [hv_add] at hrec
    exact (le_max_left _ _).trans_eq hrec.symm
  have hΔ'_nonneg : 0 ≤ Δ' := deltaBound_nonneg H parts r₀ m b x' v'
  set L := roundStopStep H G parts r₀ m b x' i' I
  set st := roundStateAt H G parts r₀ m b x' i' I
  have hinvL := roundStateAt_invariants H G parts r₀ m b x' i' I L
  by_contra hgt
  rw [not_le] at hgt
  have hsup_pos : 0 < maxCodegree (roundOut H G parts r₀ m b x' i' I) parts v' := by
    by_contra h0
    have h0' : maxCodegree (roundOut H G parts r₀ m b x' i' I) parts v' = 0 := by omega
    rw [h0', Nat.cast_zero] at hgt
    linarith
  obtain ⟨T, hT_mem, hT_eq⟩ : ∃ T ∈ profileSubsets (roundOut H G parts r₀ m b x' i' I) parts v',
      codegree (roundOut H G parts r₀ m b x' i' I) T =
        maxCodegree (roundOut H G parts r₀ m b x' i' I) parts v' := by
    rw [maxCodegree_def] at hsup_pos ⊢
    have hne : (profileSubsets (roundOut H G parts r₀ m b x' i' I) parts v').Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty.mp hemp, sup_empty] at hsup_pos
      exact lt_irrefl 0 hsup_pos
    obtain ⟨T, hT, hmax⟩ := exists_max_image _ (codegree (roundOut H G parts r₀ m b x' i' I)) hne
    refine ⟨T, hT, le_antisymm (le_sup hT) ?_⟩
    rw [Finset.sup_le_iff]
    exact hmax
  have hT_gt : Δ' < (codegree (st L).out T : ℝ) := by
    rw [← roundOut_def, hT_eq]; exact hgt
  have hT_verts : T ⊆ G.verts := by
    have h1 := (mem_profileSubsets_iff.mp hT_mem).1
    rwa [roundOut_def, hinvL.2.2.1] at h1
  have hT_prof : ∀ k : Fin r, #(T ∩ parts k) = v' k := (mem_profileSubsets_iff.mp hT_mem).2
  have h0_codeg : codegree (st 0).out T = 0 := by
    rw [codegree_def]
    simp [st]
  have hL_pos : 0 < L := by
    by_contra hL0
    have hL0' : L = 0 := by omega
    rw [hL0', h0_codeg, Nat.cast_zero] at hT_gt
    linarith
  have hex_j : ∃ j, Δ' / 2 < (codegree (st (j + 1)).out T : ℝ) := by
    refine ⟨L - 1, ?_⟩
    rw [Nat.sub_add_cancel hL_pos]
    linarith
  classical
  let j := Nat.find hex_j
  have hj_spec : Δ' / 2 < (codegree (st (j + 1)).out T : ℝ) := Nat.find_spec hex_j
  have hj_le_pred : j ≤ L - 1 := Nat.find_min' hex_j (m := L - 1) (by
    rw [Nat.sub_add_cancel hL_pos]; linarith)
  have hj_lt_L : j < L := by omega
  have hj_prev : (codegree (st j).out T : ℝ) ≤ Δ' / 2 := by
    rcases j.eq_zero_or_pos with hj0 | hj_pos
    · rw [hj0, h0_codeg, Nat.cast_zero]; linarith
    · have hmin := Nat.find_min hex_j (Nat.sub_lt hj_pos Nat.one_pos)
      rw [Nat.sub_add_cancel hj_pos, not_lt] at hmin
      exact hmin
  have hnot_stop : ¬ shouldStopRound b parts i' (st j) :=
    not_shouldStopRound_of_lt_roundStopStep hj_lt_L
  have hu_in_I : pickMaxDegVert (st j).active G.verts (parts i' \ (st j).used)
      (rem_nonempty_of_not_shouldStopRound hnot_stop) ∈ I := by
    by_contra hu_not
    have heq : (st (j + 1)).out = (st j).out := by
      change (roundStateAt H G parts r₀ m b x' i' I (j + 1)).out = _
      rw [roundStateAt_succ_of_not_stop hnot_stop, roundStep_def]
      simp [st, hu_not]
    rw [heq] at hj_spec
    linarith
  set u := pickMaxDegVert (st j).active G.verts (parts i' \ (st j).used)
    (rem_nonempty_of_not_shouldStopRound hnot_stop)
  have hu_part : u ∈ parts i' := (mem_sdiff.mp (pickMaxDegVert_mem _ _ _ _)).1
  have hinv_j := roundStateAt_invariants H G parts r₀ m b x' i' I j
  have hstep_out : (st (j + 1)).out = extendOutHypergraph (st j).out (st j).active u := by
    change (roundStateAt H G parts r₀ m b x' i' I (j + 1)).out = _
    rw [roundStateAt_succ_of_not_stop hnot_stop, roundStep_def]
    simp [st, u, hu_in_I]
  have hinc_bound : (codegree (st (j + 1)).out T : ℝ) ≤
      (codegree (st j).out T : ℝ) + deltaBound H parts r₀ m b x v := by
    have hle_nat := codegree_extendOutHypergraph_le (out := (st j).out) (u := u) hinv_j.2.1 T
    rw [← hstep_out] at hle_nat
    by_cases huT : u ∈ T
    · have heq_no_u : codegree (st (j + 1)).out T = codegree (st j).out T := by
        rw [hstep_out, codegree_def, codegree_def]
        refine congrArg card (Subset.antisymm (fun e he ↦ ?_) (fun e he ↦ ?_))
        · rw [mem_filter, mem_extendOutHypergraph_edges_iff] at he
          rw [mem_filter]
          by_cases he_out : e ∈ (st j).out.edges
          · exact ⟨he_out, (extendOutHypergraph_inc_of_mem_left he_out) ▸ he.2⟩
          · have he_inc := he.1.resolve_left he_out
            rw [extendOutHypergraph_inc_of_mem_right he_out he_inc] at he
            exact False.elim ((mem_sdiff.mp (he.2 huT)).2 (mem_singleton_self u))
        · rw [mem_filter] at he ⊢
          exact ⟨mem_extendOutHypergraph_edges_iff.mpr (Or.inl he.1),
            (extendOutHypergraph_inc_of_mem_left he.1).symm ▸ he.2⟩
      rw [heq_no_u]
      linarith [deltaBound_nonneg H parts r₀ m b x v]
    · have hins_verts : insert u T ⊆ G.verts :=
        insert_subset (hbdd.isPartite.part_subset_verts i' hu_part) hT_verts
      have hins_prof : ∀ k : Fin r, #(insert u T ∩ parts k) = v k := fun k ↦ by
        by_cases hk : k = i'
        · subst hk
          have hins_eq : insert u T ∩ parts i' = insert u (T ∩ parts i') := by
            ext w; simp only [mem_inter, mem_insert]
            exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun hT ↦ Or.inr ⟨hT, h2⟩,
              fun h ↦ h.elim (fun hwu ↦ ⟨Or.inl hwu, hwu ▸ hu_part⟩)
                fun ⟨hT, h2⟩ ↦ ⟨Or.inr hT, h2⟩⟩
          have hu_not_inter : u ∉ T ∩ parts i' := fun hm ↦ huT (mem_inter.mp hm).1
          rw [hins_eq, card_insert_of_notMem hu_not_inter, hT_prof i']
          simp only [v', Pi.sub_apply, basisVec_self]; omega
        · have hu_not_k : u ∉ parts k :=
            Finset.disjoint_left.mp (hbdd.isPartite.disjoint (Ne.symm hk)) hu_part
          have hins_eq : insert u T ∩ parts k = T ∩ parts k := by
            ext w; simp only [mem_inter, mem_insert]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (by rintro rfl; exact hu_not_k h2), h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
          rw [hins_eq, hT_prof k]
          simp [v', hk]
      have hcodeg_le : codegree G (insert u T) ≤ maxCodegree G parts v :=
        codegree_le_maxCodegree hins_verts hins_prof
      have hle_real : (codegree (st (j + 1)).out T : ℝ) ≤
          (codegree (st j).out T : ℝ) + (maxCodegree G parts v : ℝ) := by
        exact_mod_cast hle_nat.trans (Nat.add_le_add_left hcodeg_le _)
      linarith
  have hinv_j1 := roundStateAt_invariants H G parts r₀ m b x' i' I (j + 1)
  have hT_large : T ∈ largeCodegreeSets H (st (j + 1)).out parts r₀ m b x' v' := by
    rw [mem_largeCodegreeSets_iff, mem_profileSubsets_iff]
    exact ⟨⟨hinv_j1.2.2.1.symm ▸ hT_verts, hT_prof⟩, le_of_lt hj_spec⟩
  have hact_clean : ∀ e ∈ (st (j + 1)).active.edges, ¬ (T ⊆ (st (j + 1)).active.inc e) := by
    intro e he
    have hstep_act : (st (j + 1)).active =
        cleanupActiveHypergraph H (st (j + 1)).out (st j).active parts r₀ m b x' u := by
      change (roundStateAt H G parts r₀ m b x' i' I (j + 1)).active = _
      rw [roundStateAt_succ_of_not_stop hnot_stop, roundStep_def]
      simp [st, u, hu_in_I, hstep_out]
    rw [hstep_act] at he ⊢
    have hsub := isSubhypergraph_cleanupActiveHypergraph H (st (j + 1)).out (st j).active
      parts r₀ m b x' u
    rw [hsub.2.2 he]
    exact (mem_cleanupActiveHypergraph_edges_iff.mp he).2.2 v' hv'_mem T hT_large
  have hfreeze : ∀ k, j + 1 ≤ k → codegree (st k).out T = codegree (st (j + 1)).out T := by
    intro k hk
    induction hk with
    | refl => rfl
    | @step s hjs ih =>
      by_cases hstop_s : shouldStopRound b parts i' (st s)
      · have heq : st (s + 1) = st s := roundStateAt_succ_of_stop hstop_s
        rw [heq, ih]
      · have hsub_act := (roundStateAt_mono H G parts r₀ m b x' i' I hjs).1
        have hclean_s : ∀ e ∈ (st s).active.edges, ¬ (T ⊆ (st s).active.inc e) := fun e he ↦ by
          rw [hsub_act.2.2 he]
          exact hact_clean e (hsub_act.2.1 he)
        have hstep_s : st (s + 1) = roundStep H G parts r₀ m b x' i' I s (st s) hstop_s :=
          roundStateAt_succ_of_not_stop hstop_s
        rw [hstep_s, roundStep_def]
        dsimp only
        split_ifs
        · rw [codegree_extendOutHypergraph_eq_of_not_subset hclean_s, ih]
        · exact ih
  have hfinal_eq : codegree (st L).out T = codegree (st (j + 1)).out T := hfreeze L hj_lt_L
  rw [hfinal_eq] at hT_gt
  linarith

/-! ### Counterexample at the unit basis profile (`v = basisVec i'`, `v' = 0`) -/

/-- Three disjoint two-edge stars on `Fin 3 ⊕ (Fin 3 × Bool)` (`9` vertices, `6` edges). -/
def threeStarsHypergraph : MultiHypergraph (Fin 3 ⊕ (Fin 3 × Bool)) (Fin 3 × Bool) where
  verts := univ
  edges := univ
  inc e := {Sum.inl e.1, Sum.inr e}
  inc_subset_verts _ _ := subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (mem_univ _))

private lemma threeStars_degree_inl (c : Fin 3) :
    threeStarsHypergraph.degree (Sum.inl c) = 2 := by
  rw [MultiHypergraph.degree_def]
  have heq : threeStarsHypergraph.incEdges (Sum.inl c) = {(c, false), (c, true)} := by
    ext ⟨c', bit⟩
    simp only [MultiHypergraph.mem_incEdges_iff, threeStarsHypergraph, mem_univ, true_and,
      mem_insert, mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false, Prod.mk.injEq]
    cases bit <;> simp [eq_comm]
  rw [heq, card_insert_of_notMem (by simp), card_singleton]

private lemma threeStars_degree_inr (p : Fin 3 × Bool) :
    threeStarsHypergraph.degree (Sum.inr p) = 1 := by
  rw [MultiHypergraph.degree_def]
  have heq : threeStarsHypergraph.incEdges (Sum.inr p) = {p} := by
    ext p'
    simp [MultiHypergraph.mem_incEdges_iff, threeStarsHypergraph, eq_comm]
  rw [heq, card_singleton]

private lemma threeStars_maxCodegree_basisVec :
    maxCodegree threeStarsHypergraph (fun _ : Fin 1 ↦ univ) (basisVec 0) = 2 := by
  apply le_antisymm
  · rw [maxCodegree_le_iff]
    intro L _ hL
    have hcard : #L = 1 := by
      have h0 := hL 0
      simpa using h0
    obtain ⟨w, rfl⟩ := card_eq_one.mp hcard
    rw [codegree_singleton]
    rcases w with c | p
    · rw [threeStars_degree_inl]
    · rw [threeStars_degree_inr]; decide
  · refine (threeStars_degree_inl 0).symm.trans_le ?_
    rw [← codegree_singleton]
    exact codegree_le_maxCodegree (subset_univ _) fun i ↦ by
      rw [Subsingleton.elim i 0]; simp

private lemma threeStars_maxCodegree_two :
    maxCodegree threeStarsHypergraph (fun _ : Fin 1 ↦ univ) (fun _ ↦ 2) = 1 := by
  apply le_antisymm
  · rw [maxCodegree_le_iff]
    intro L _ hL
    have hcard : #L = 2 := by simpa using hL 0
    rw [codegree_def]
    refine card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    rw [mem_filter] at he₁ he₂
    have hcard₁ : #(threeStarsHypergraph.inc e₁) = 2 := by
      simp [threeStarsHypergraph]
    have hcard₂ : #(threeStarsHypergraph.inc e₂) = 2 := by
      simp [threeStarsHypergraph]
    have heq₁ : L = threeStarsHypergraph.inc e₁ := eq_of_subset_of_card_le he₁.2 (by omega)
    have heq₂ : L = threeStarsHypergraph.inc e₂ := eq_of_subset_of_card_le he₂.2 (by omega)
    have hinc : threeStarsHypergraph.inc e₁ = threeStarsHypergraph.inc e₂ := heq₁.symm.trans heq₂
    have hmem : Sum.inr e₁ ∈ threeStarsHypergraph.inc e₂ := by
      rw [← hinc]; simp [threeStarsHypergraph]
    simpa [threeStarsHypergraph] using hmem
  · have hmem : ({Sum.inl (0 : Fin 3), Sum.inr ((0 : Fin 3), false)} :
        Finset (Fin 3 ⊕ (Fin 3 × Bool))) ∈
        profileSubsets threeStarsHypergraph (fun _ : Fin 1 ↦ univ) (fun _ ↦ 2) := by
      rw [mem_profileSubsets_iff]
      exact ⟨subset_univ _, fun _ ↦ by simp⟩
    rw [maxCodegree_def]
    refine le_trans ?_ (le_sup hmem)
    rw [codegree_def]
    exact card_pos.mpr ⟨(0, false), mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩⟩

/-- When `v = basisVec i'`, the shifted profile `v - basisVec i' = 0` lies outside
`codegreeProfiles (x - basisVec i')` and the output hypergraph can violate the unguarded bound
`maxCodegree G_* parts 0 ≤ deltaBound H parts r₀ m b (x - basisVec i') 0`, even when `(H, parts)`
is a simple hypergraph satisfying all hypotheses of the container theorem and `I` belongs to
`indepSetsLastBounded H parts m`. -/
theorem not_lemma_alg_analysis_degrees_at_basisVec :
    let H := threeStarsHypergraph
    let parts : Fin 1 → Finset (Fin 3 ⊕ (Fin 3 × Bool)) := fun _ ↦ univ
    let x : Fin 1 → ℕ := topProfile 1 2
    let v : Fin 1 → ℕ := basisVec 0
    let I : Finset (Fin 3 ⊕ (Fin 3 × Bool)) := univ.image Sum.inl
    let hx_ne : x ≠ 0 := fun h0 ↦ by
      have h : topProfile 1 2 0 = 0 := congrFun h0 0
      rw [topProfile_apply_of_eq (r := 1) (r₀ := 2) (i := 0) rfl] at h
      omega
    let i' := minPosIndex x hx_ne
    let x' := x - basisVec i'
    H.edges.Nonempty ∧
      IsPartiteBounded H parts x ∧
      x ∈ edgeProfiles 1 2 ∧
      I ∈ indepSetsLastBounded H parts 9 ∧
      v ∈ codegreeProfiles x ∧
      0 < v i' ∧
      (∀ y : Fin 1 → ℕ, (∀ i, y i ≤ topProfile 1 2 i) →
        (maxCodegree H parts y : ℝ) ≤
          (9 : ℝ) * (∏ i : Fin 1, partWeight parts 9 i ^ y i)⁻¹ *
            (3 : ℝ) ^ ((∑ i : Fin 1, y i) - 1) * (#H.edges : ℝ) *
            (if ∃ hr : 0 < 1, 0 < y ⟨0, Nat.sub_lt hr Nat.one_pos⟩ then (9 : ℝ) / 9 else 1)) ∧
      (maxCodegree H parts v : ℝ) ≤ deltaBound H parts 2 9 3 x v ∧
      deltaBound H parts 2 9 3 x' (v - basisVec i') = 4 ∧
      (maxCodegree (roundOut H H parts 2 9 3 x' i' I) parts (v - basisVec i') : ℝ) = 6 ∧
      ¬ ((maxCodegree (roundOut H H parts 2 9 3 x' i' I) parts (v - basisVec i') : ℝ) ≤
          deltaBound H parts 2 9 3 x' (v - basisVec i')) := by
  intro H parts x v I hx_ne i' x'
  have hx0 : x 0 = 2 := topProfile_apply_of_eq (r := 1) (r₀ := 2) (i := 0) rfl
  have hv0 : v 0 = 1 := basisVec_self 0
  have hi'0 : i' = 0 := Subsingleton.elim i' 0
  have hx_mem : x ∈ edgeProfiles 1 2 := by
    rw [mem_edgeProfiles_iff_of_pos Nat.one_pos (by decide)]
    exact ⟨fun _ hi ↦ by omega, by simp [hx0], by simp [hx0],
      fun i j _ ↦ by rw [Subsingleton.elim i j], fun _ hi ↦ by omega⟩
  have hcard_edges : #H.edges = 6 := by simp [H, threeStarsHypergraph]
  have hbdd : IsPartiteBounded H parts x := by
    rw [isPartiteBounded_iff, isPartite_def]
    refine ⟨⟨fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      by simp [parts, H, threeStarsHypergraph]⟩, fun e _ i ↦ ?_⟩
    rw [Subsingleton.elim i 0, hx0]
    simp [H, threeStarsHypergraph, parts]
  have hI_mem : I ∈ indepSetsLastBounded H parts 9 := by
    rw [mem_indepSetsLastBounded_iff, isIndepSet_iff]
    refine ⟨⟨subset_univ _, fun e _ hsub ↦ ?_⟩, fun _ ↦ by simp [parts]⟩
    have hinr : Sum.inr e ∈ I := hsub (by simp [H, threeStarsHypergraph])
    simp [I] at hinr
  have hv_mem : v ∈ codegreeProfiles x := by
    rw [mem_codegreeProfiles_iff]
    exact ⟨fun i ↦ by rw [Subsingleton.elim i 0, hv0, hx0]; decide, basisVec_ne_zero 0⟩
  have hv_sub_zero : v - basisVec i' = 0 := by
    rw [hi'0]; ext j; rw [Subsingleton.elim j 0]; simp [v]
  have hdb_v : deltaBound H parts 2 9 3 x v = 2 := by
    change deltaBound H parts 2 9 3 (topProfile 1 2) (basisVec 0) = 2
    rw [deltaBound_topProfile, threeStars_maxCodegree_basisVec]
    norm_num
  have hdb_zero_x : deltaBound H parts 2 9 3 x 0 = 6 := by
    change deltaBound H parts 2 9 3 (topProfile 1 2) 0 = 6
    rw [deltaBound_topProfile, maxCodegree_zero, hcard_edges]
    norm_num
  have hdb_two_x : deltaBound H parts 2 9 3 x (fun _ ↦ 2) = 1 := by
    change deltaBound H parts 2 9 3 (topProfile 1 2) (fun _ ↦ 2) = 1
    rw [deltaBound_topProfile, threeStars_maxCodegree_two]
    norm_num
  have hdb_zero : deltaBound H parts 2 9 3 x' (v - basisVec i') = 4 := by
    rw [hv_sub_zero]
    have hrec := deltaBound_sub_basisVec H parts 2 9 3 hx_mem 0
    dsimp only at hrec
    have hi'_eq : minPosIndex x (mem_edgeProfiles_iff.mp hx_mem).2.1 = 0 :=
      Subsingleton.elim _ 0
    change deltaBound H parts 2 9 3 x' 0 = _ at hrec
    rw [hrec, zero_add, hi'_eq, partWeight_of_eq parts 9 rfl,
      show basisVec (0 : Fin 1) = v from rfl, hdb_v, hdb_zero_x]
    norm_num
  set st := roundStateAt H H parts 2 9 3 x' i' I
  have hx'_one : x' 0 = 1 := by
    simp [x', hi'0, hx0]
  have hcp_x' : codegreeProfiles x' = {basisVec 0} := by
    ext w
    rw [mem_codegreeProfiles_iff, mem_singleton]
    constructor
    · rintro ⟨hle, hne⟩
      ext j; rw [Subsingleton.elim j 0]
      have hw0 := hle 0; rw [hx'_one] at hw0
      have hw_pos : 0 < w 0 := by
        by_contra h0
        have hwz : w 0 = 0 := by omega
        exact hne (funext fun k ↦ by rw [Subsingleton.elim k 0]; exact hwz)
      rw [basisVec_self]; omega
    · rintro rfl
      exact ⟨fun j ↦ by rw [Subsingleton.elim j 0, hx'_one, basisVec_self], basisVec_ne_zero 0⟩
  have hloop : ∀ j ≤ 3, ∃ C : Finset (Fin 3), #C = 3 - j ∧
      (st j).active.edges = C ×ˢ univ ∧
      #(st j).out.edges = 2 * j ∧
      #(st j).sigSteps = j ∧
      (st j).used = (univ \ C).image Sum.inl := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨univ, by decide, ?_, by simp [st], by simp [st], by simp [st]⟩
      ext ⟨c, bit⟩; simp [st, H, threeStarsHypergraph]
    | succ j ih =>
      obtain ⟨C, hC_card, hact_edges, hout_card, hsig_card, hused_eq⟩ := ih (by omega)
      have hj_lt : j < 3 := by omega
      have hC_ne : C.Nonempty := card_pos.mp (by omega)
      have hinv := roundStateAt_invariants H H parts 2 9 3 x' i' I j
      have hnot_stop : ¬ shouldStopRound 3 parts i' (st j) := by
        rw [shouldStopRound_def]
        push Not
        obtain ⟨c₀, hc₀⟩ := hC_ne
        refine ⟨by omega, ⟨(c₀, false), ?_⟩, ⟨Sum.inl c₀, ?_⟩⟩
        · rw [hact_edges]; exact mem_product.mpr ⟨hc₀, mem_univ _⟩
        · rw [mem_sdiff, hused_eq]
          exact ⟨mem_univ _, by simp [hc₀]⟩
      have hdeg_inl_mem : ∀ c ∈ C, (st j).active.degree (Sum.inl c) = 2 := fun c hc ↦ by
        rw [MultiHypergraph.degree_def]
        have heq : (st j).active.incEdges (Sum.inl c) = {(c, false), (c, true)} := by
          ext p
          rw [MultiHypergraph.mem_incEdges_iff]
          constructor
          · rintro ⟨he, hinc⟩
            rcases p with ⟨c', bit⟩
            rw [hinv.2.1.2.2 he] at hinc
            simp only [H, threeStarsHypergraph, mem_insert, mem_singleton, Sum.inl.injEq,
              reduceCtorEq, or_false] at hinc
            subst hinc
            cases bit <;> simp
          · intro hmem
            simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · have he : (c, false) ∈ (st j).active.edges := by
                rw [hact_edges]; exact mem_product.mpr ⟨hc, mem_univ _⟩
              exact ⟨he, by rw [hinv.2.1.2.2 he]; simp [H, threeStarsHypergraph]⟩
            · have he : (c, true) ∈ (st j).active.edges := by
                rw [hact_edges]; exact mem_product.mpr ⟨hc, mem_univ _⟩
              exact ⟨he, by rw [hinv.2.1.2.2 he]; simp [H, threeStarsHypergraph]⟩
        rw [heq, card_insert_of_notMem (by simp), card_singleton]
      have hdeg_inl_notMem : ∀ c ∉ C, (st j).active.degree (Sum.inl c) = 0 := fun c hc ↦ by
        rw [MultiHypergraph.degree_def, card_eq_zero, eq_empty_iff_forall_notMem]
        rintro ⟨c', bit⟩ hmem
        rw [MultiHypergraph.mem_incEdges_iff] at hmem
        rw [hinv.2.1.2.2 hmem.1] at hmem
        simp only [H, threeStarsHypergraph, mem_insert, mem_singleton, Sum.inl.injEq,
          reduceCtorEq, or_false] at hmem
        rw [hact_edges, mem_product] at hmem
        exact hc (hmem.2 ▸ hmem.1.1)
      have hdeg_inr_le : ∀ p : Fin 3 × Bool, (st j).active.degree (Sum.inr p) ≤ 1 := fun p ↦
        (hinv.2.1.degree_le (Sum.inr p)).trans (threeStars_degree_inr p).le
      set u := pickMaxDegVert (st j).active H.verts (parts i' \ (st j).used)
        (rem_nonempty_of_not_shouldStopRound hnot_stop)
      obtain ⟨c₀, hc₀⟩ := hC_ne
      have hc₀_rem : Sum.inl c₀ ∈ parts i' \ (st j).used := by
        rw [mem_sdiff, hused_eq]
        exact ⟨mem_univ _, by simp [hc₀]⟩
      have hu_deg_ge : 2 ≤ (st j).active.degree u :=
        (hdeg_inl_mem c₀ hc₀).symm.trans_le (degree_le_pickMaxDegVert _ _ _ _ hc₀_rem)
      obtain ⟨cStar, hcStar_C, hu_eq⟩ : ∃ cStar ∈ C, u = Sum.inl cStar := by
        rcases h : u with cStar | p
        · refine ⟨cStar, ?_, rfl⟩
          by_contra hnotC
          rw [h, hdeg_inl_notMem cStar hnotC] at hu_deg_ge
          omega
        · have hle := hdeg_inr_le p
          rw [h] at hu_deg_ge
          omega
      have hu_in_I : u ∈ I := by rw [hu_eq]; exact mem_image_of_mem _ (mem_univ _)
      have hstep : st (j + 1) = roundStep H H parts 2 9 3 x' i' I j (st j) hnot_stop :=
        roundStateAt_succ_of_not_stop hnot_stop
      have hout'_eq : (st (j + 1)).out = extendOutHypergraph (st j).out (st j).active u := by
        rw [hstep, roundStep_def]; simp [u, hu_in_I]
      have hout'_card : #(st (j + 1)).out.edges = 2 * (j + 1) := by
        rw [hout'_eq, card_extendOutHypergraph_edges hinv.2.2.2.1, hout_card, hu_eq,
          hdeg_inl_mem cStar hcStar_C]
        omega
      have hsig'_card : #(st (j + 1)).sigSteps = j + 1 := by
        have hj_not_sig : j ∉ (st j).sigSteps :=
          fun hm ↦ (mem_range.mp (hinv.2.2.2.2.2.2.2.1 hm)).ne rfl
        rw [hstep, roundStep_def]; dsimp only
        simp only [show pickMaxDegVert (st j).active H.verts (parts i' \ (st j).used)
          (rem_nonempty_of_not_shouldStopRound hnot_stop) = u from rfl, hu_in_I, ↓reduceIte]
        rw [card_insert_of_notMem hj_not_sig, hsig_card]
      have hused'_eq : (st (j + 1)).used = (univ \ C.erase cStar).image Sum.inl := by
        rw [hstep, roundStep_def]; dsimp only
        change insert u (st j).used = _
        rw [hu_eq, hused_eq, ← image_insert]
        congr 1
        ext c; simp only [mem_insert, mem_sdiff, mem_univ, true_and, mem_erase, not_and]
        tauto
      refine ⟨C.erase cStar, by rw [card_erase_of_mem hcStar_C, hC_card]; omega, ?_,
        hout'_card, hsig'_card, hused'_eq⟩
      have hact'_eq : (st (j + 1)).active =
          cleanupActiveHypergraph H (st (j + 1)).out (st j).active parts 2 9 3 x' u := by
        rw [hout'_eq, hstep, roundStep_def]; simp [u, hu_in_I]
      have hinv1 := roundStateAt_invariants H H parts 2 9 3 x' i' I (j + 1)
      have hdb_b0 : 0 < deltaBound H parts 2 9 3 x' (basisVec 0) / 2 := by
        have hrec := deltaBound_sub_basisVec H parts 2 9 3 hx_mem (basisVec 0)
        dsimp only at hrec
        have hi'_eq : minPosIndex x (mem_edgeProfiles_iff.mp hx_mem).2.1 = 0 :=
          Subsingleton.elim _ 0
        change deltaBound H parts 2 9 3 x' (basisVec 0) = _ at hrec
        have hadd2 : basisVec (0 : Fin 1) + basisVec 0 = fun _ ↦ 2 := by
          ext k; rw [Subsingleton.elim k 0]; simp
        rw [hrec, hi'_eq, hadd2, hdb_two_x]
        have hpos : (2 : ℝ) * 1 ≤ max ((2 : ℝ) * 1)
            ((3 : ℝ) / partWeight parts 9 0 * deltaBound H parts 2 9 3 x (basisVec 0)) :=
          le_max_left _ _
        linarith
      ext ⟨c', bit⟩
      rw [hact'_eq, mem_cleanupActiveHypergraph_edges_iff, mem_product]
      simp only [mem_erase, mem_univ, and_true]
      constructor
      · rintro ⟨he_act, hu_not, _⟩
        have hc'C : c' ∈ C := (mem_product.mp (hact_edges ▸ he_act)).1
        refine ⟨fun hcc ↦ hu_not ?_, hc'C⟩
        rw [hinv.2.1.2.2 he_act, hu_eq, hcc]
        simp [H, threeStarsHypergraph]
      · rintro ⟨hne, hc'C⟩
        have he_act : (c', bit) ∈ (st j).active.edges := by
          rw [hact_edges]; exact mem_product.mpr ⟨hc'C, mem_univ _⟩
        refine ⟨he_act, ?_, ?_⟩
        · rw [hinv.2.1.2.2 he_act, hu_eq]
          simp [H, threeStarsHypergraph, Ne.symm hne]
        · intro w hw T hT hT_sub
          rw [hcp_x', mem_singleton] at hw
          subst hw
          rw [mem_largeCodegreeSets_iff] at hT
          have hpos_cod : 0 < codegree (st (j + 1)).out T := by
            by_contra h0
            have h0' : codegree (st (j + 1)).out T = 0 := by omega
            rw [h0', Nat.cast_zero] at hT
            linarith [hT.2]
          rw [codegree_def, card_pos] at hpos_cod
          obtain ⟨e₀, he₀⟩ := hpos_cod
          rw [mem_filter] at he₀
          have hcard_T : #T = 1 := by
            have := (mem_profileSubsets_iff.mp hT.1).2 0
            simpa [parts] using this
          obtain ⟨t, rfl⟩ := card_eq_one.mp hcard_T
          obtain ⟨_, u₀, hu₀, hu₀_inc, hinc₀⟩ := hinv1.2.2.2.2.1 e₀ he₀.1
          have hu₀_used : u₀ ∈ (st (j + 1)).used := (mem_inter.mp hu₀).1
          rw [hused'_eq, mem_image] at hu₀_used
          obtain ⟨c₀', hc₀', rfl⟩ := hu₀_used
          have hc₀'_ne : c₀' ≠ c' := fun heq ↦ by
            rw [heq] at hc₀'
            simp [hne, hc'C] at hc₀'
          have hc₀'_eq : c₀' = e₀.1 := by
            simpa [H, threeStarsHypergraph] using hu₀_inc
          have ht_mem := he₀.2 (mem_singleton_self t)
          rw [hinc₀, hc₀'_eq] at ht_mem
          obtain ⟨ht1, ht2⟩ := mem_sdiff.mp ht_mem
          simp only [H, threeStarsHypergraph, mem_insert, mem_singleton] at ht1 ht2
          have ht_eq : t = Sum.inr e₀ := ht1.resolve_left ht2
          have ht_in_act := hT_sub (mem_singleton_self t)
          rw [hinv.2.1.2.2 he_act, ht_eq] at ht_in_act
          have he₀_eq : e₀ = (c', bit) := by
            simpa [H, threeStarsHypergraph] using ht_in_act
          exact hc₀'_ne (hc₀'_eq.trans (congrArg Prod.fst he₀_eq))
  obtain ⟨_, _, _, hout3, hsig3, _⟩ := hloop 3 le_rfl
  have hstop3 : shouldStopRound 3 parts i' (st 3) :=
    shouldStopRound_def _ _ _ _ |>.mpr (Or.inl (hsig3.symm.trans_le le_rfl))
  have hcard_part : 3 ≤ #(parts i') := by simp [parts]
  have hst_end : st #(parts i') = st 3 :=
    (roundStateAt_mono H H parts 2 9 3 x' i' I hcard_part).2.2.2 hstop3
  have hout_round : roundOut H H parts 2 9 3 x' i' I = (st 3).out := by
    rw [roundOut_def, roundStateAt_roundStopStep_eq_card_part]
    exact congrArg RoundState.out hst_end
  have hmax_out :
      (maxCodegree (roundOut H H parts 2 9 3 x' i' I) parts (v - basisVec i') : ℝ) = 6 := by
    rw [hv_sub_zero, maxCodegree_zero, hout_round, hout3]
    norm_num
  refine ⟨⟨(0, false), mem_univ _⟩, hbdd, hx_mem, hI_mem, hv_mem,
    by rw [hi'0, hv0]; exact Nat.one_pos, ?_, ?_, hdb_zero, hmax_out,
    by rw [hmax_out, hdb_zero]; norm_num⟩
  · intro y hy
    have hy0 : y 0 ≤ 2 := by
      have := hy 0
      rwa [topProfile_apply_of_eq (r := 1) (r₀ := 2) (i := 0) rfl] at this
    have hu1 : (univ : Finset (Fin 1)) = {0} := rfl
    have hpw : ∏ k : Fin 1, partWeight parts 9 k ^ y k = (9 : ℝ) ^ y 0 := by
      rw [hu1, prod_singleton, partWeight_of_eq parts 9 rfl]; norm_num
    have hsum_y : ∑ k : Fin 1, y k = y 0 := by rw [hu1, sum_singleton]
    rw [hpw, hsum_y, hcard_edges]
    rcases (show y 0 = 0 ∨ y 0 = 1 ∨ y 0 = 2 by omega) with hy_eq | hy_eq | hy_eq
    · have hy_zero : y = 0 := funext fun k ↦ by rw [Subsingleton.elim k 0]; exact hy_eq
      rw [hy_zero, maxCodegree_zero, hcard_edges,
        ite_eq_right_iff.mpr fun ⟨_, hp⟩ ↦ False.elim (Nat.lt_irrefl 0 hp)]
      norm_num
    · have hy_one : y = basisVec 0 := funext fun k ↦ by
        rw [Subsingleton.elim k 0, hy_eq, basisVec_self]
      rw [hy_one, threeStars_maxCodegree_basisVec]
      have hex : ∃ hr : 0 < 1, 0 < basisVec (0 : Fin 1) ⟨0, Nat.sub_lt hr Nat.one_pos⟩ :=
        ⟨Nat.one_pos, by simp⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hex), basisVec_self]
      norm_num
    · have hy_two : y = fun _ ↦ 2 := funext fun k ↦ by
        rw [Subsingleton.elim k 0]; exact hy_eq
      rw [hy_two, threeStars_maxCodegree_two]
      have hex : ∃ hr : 0 < 1, 0 < (2 : ℕ) := ⟨Nat.one_pos, by decide⟩
      rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hex)]
      norm_num
  · rw [hdb_v, show v = basisVec 0 from rfl, threeStars_maxCodegree_basisVec]
    norm_num

end Papers.arxiv_2108_06253

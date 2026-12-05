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
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density-or-Waste Progress Dichotomy for a Container Round

This module formalizes the single-round density-or-waste progress lemma of Subsection 5.3 of
Campos, Coulson, Serra, and Wötzel (`arXiv:2108.06253`), proving both a sharp exponent form and
the paper's stated bound together with a counterexample when `i' < r` and active hyperedges do
not meet `V_{i'}`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2108.06253».lemma_alg_analysis_progress_sharp`:
  sharp single-round progress dichotomy with exponents `-(i'.val + 1)` and `-(r + r₀ - 1)`.
* `Papers.«arxiv-2108.06253».lemma_alg_analysis_progress`:
  single-round progress dichotomy matching the exponents `-(i'.val + 2)` and `-(r + r₀ + 1)`.
* `Papers.«arxiv-2108.06253».not_lemma_alg_analysis_progress_without_part_nonempty`:
  counterexample on `Fin 2` when `i' < r` and hyperedges of `G` are disjoint from `parts i'`.

## Source correspondence

* `main.tex:1077-1200` — `\label{lemma:alg-analysis-progress}` (`lemma_alg_analysis_progress`,
  `lemma_alg_analysis_progress_sharp`).

## Formalization notes

In `arXiv:2108.06253` (`main.tex:1159-1160`, proof of `\label{lemma:alg-analysis-progress}`),
the inequality `\Delta_{e_{i'}}(\mathcal{A}) \ge e(\mathcal{A}) / |V_{i'}|` for `i' < r` uses that
every hyperedge of `\mathcal{A}` meets `V_{i'}`. Because `x`-boundedness (`main.tex:185`) only
imposes the upper bound `|E \cap V_i| \le x_i`, a `(1, 1)`-bounded `2`-partite hypergraph on
`Fin 2` (`V₁ = {0}`, `V₂ = {1}`) with single edge `{1}`, `m = b = q = 1`, `R = α = 1`, and
`I = {0}` satisfies all hypotheses of `\label{lemma:alg-analysis-progress}` while producing
`e(\mathcal{G}_*) = 0` and `|W| = 0` (`not_lemma_alg_analysis_progress_without_part_nonempty`).
Assuming `(G.inc e ∩ parts i').Nonempty` for `e ∈ G.edges` when `i'.val + 1 < r` supplies the
exact incidence lower bound required at `main.tex:1159`.
-/

public section

namespace Papers.arxiv_2108_06253

open Finset

/-! ### Active degree bounds and global edge accounting -/

private lemma degree_le_of_isSubhypergraph {V E : Type*}
    {H₁ H₂ : MultiHypergraph V E} (hsub : H₁.IsSubhypergraph H₂) (w : V) :
    H₁.degree w ≤ H₂.degree w := by
  classical
  rw [← codegree_singleton, ← codegree_singleton, codegree_def, codegree_def]
  refine card_le_card fun e he ↦ ?_
  rw [mem_filter] at he ⊢
  exact ⟨hsub.2.1 he.1, (hsub.2.2 he.1).symm ▸ he.2⟩

private lemma degree_eq_zero_of_forall_notMem {V E : Type*} {A : MultiHypergraph V E} {w : V}
    (h : ∀ e ∈ A.edges, w ∉ A.inc e) : A.degree w = 0 := by
  rw [MultiHypergraph.degree_def, card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨heA, hwA⟩ := MultiHypergraph.mem_incEdges_iff.mp he
  exact h e heA hwA

private lemma maxCodegree_basisVec_eq_sup_degree {V E : Type*} [DecidableEq V] {r : ℕ}
    {G A : MultiHypergraph V E} {parts : Fin r → Finset V} (hp : IsPartite G parts)
    (hverts : A.verts = G.verts) (i' : Fin r) :
    maxCodegree A parts (basisVec i') = (parts i').sup A.degree := by
  apply le_antisymm
  · rw [maxCodegree_le_iff]
    intro L hL hv
    have hL_sub : L ⊆ L ∩ parts i' := fun w hw ↦ by
      have hwV : w ∈ univ.biUnion parts := hp.biUnion_eq.symm ▸ (hverts ▸ hL hw)
      obtain ⟨k, _, hwk⟩ := mem_biUnion.mp hwV
      by_cases hki : k = i'
      · exact mem_inter.mpr ⟨hw, hki ▸ hwk⟩
      · have h0 : #(L ∩ parts k) = 0 := (hv k).trans (basisVec_ne hki)
        exact False.elim (notMem_empty w (card_eq_zero.mp h0 ▸ mem_inter.mpr ⟨hw, hwk⟩))
    have hL_eq : L = L ∩ parts i' := Subset.antisymm hL_sub inter_subset_left
    have hcard1 : #L = 1 := by rw [hL_eq, hv i', basisVec_self]
    obtain ⟨w, rfl⟩ := card_eq_one.mp hcard1
    have hwp : w ∈ parts i' := (mem_inter.mp (hL_sub (mem_singleton_self w))).2
    rw [codegree_singleton]
    exact le_sup hwp
  · refine Finset.sup_le fun w hw ↦ ?_
    rw [← codegree_singleton]
    refine codegree_le_maxCodegree (singleton_subset_iff.mpr (hverts ▸ hp.part_subset_verts i' hw))
      fun k ↦ ?_
    by_cases hki : k = i'
    · subst hki
      rw [basisVec_self, inter_eq_left.mpr (singleton_subset_iff.mpr hw), card_singleton]
    · rw [basisVec_ne hki, card_eq_zero, eq_empty_iff_forall_notMem]
      intro z hz
      rw [mem_inter, mem_singleton] at hz
      exact Finset.disjoint_left.mp (hp.disjoint (Ne.symm hki)) hw (hz.1 ▸ hz.2)

private lemma mul_maxCodegree_roundActive_le_roundOut {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) {G : MultiHypergraph V E} {parts : Fin r → Finset V}
    (hp : IsPartite G parts) (r₀ m b : ℕ) (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) :
    b * maxCodegree (roundActive H G parts r₀ m b x' i' I) parts (basisVec i') ≤
      #(roundOut H G parts r₀ m b x' i' I).edges := by
  set L := roundStopStep H G parts r₀ m b x' i' I
  set st := roundStateAt H G parts r₀ m b x' i' I
  set M := maxCodegree (st L).active parts (basisVec i')
  have hinvL := roundStateAt_invariants H G parts r₀ m b x' i' I L
  have hM_eq : M = (parts i').sup (st L).active.degree :=
    maxCodegree_basisVec_eq_sup_degree hp hinvL.1 i'
  have hM_step : ∀ j < L, ∀ hnot : ¬ shouldStopRound b parts i' (st j),
      M ≤ (st j).active.degree
        (pickMaxDegVert (st j).active G.verts (parts i' \ (st j).used)
          (rem_nonempty_of_not_shouldStopRound hnot)) := by
    intro j hj hnot
    rw [hM_eq]
    refine Finset.sup_le fun w hw ↦ ?_
    have hmono := roundStateAt_mono H G parts r₀ m b x' i' I (le_of_lt hj)
    by_cases hwu : w ∈ (st j).used
    · have hwuL : w ∈ (st L).used := hmono.2.2.1 hwu
      rw [degree_eq_zero_of_forall_notMem (hinvL.2.2.2.2.2.2.1 w hwuL)]
      exact Nat.zero_le _
    · exact (degree_le_of_isSubhypergraph hmono.1 w).trans
        (degree_le_pickMaxDegVert _ _ _ _ (mem_sdiff.mpr ⟨hw, hwu⟩))
  have hloop : ∀ k ≤ L, #(st k).sigSteps * M ≤ #(st k).out.edges := by
    intro k hk
    induction k with
    | zero => simp [st]
    | succ k ih =>
      have hk_lt : k < L := Nat.lt_of_succ_le hk
      have hnot : ¬ shouldStopRound b parts i' (st k) :=
        not_shouldStopRound_of_lt_roundStopStep hk_lt
      have hinvk := roundStateAt_invariants H G parts r₀ m b x' i' I k
      have hk_not_sig : k ∉ (st k).sigSteps :=
        fun hm ↦ (mem_range.mp (hinvk.2.2.2.2.2.2.2.1 hm)).ne rfl
      have hstep : st (k + 1) = roundStep H G parts r₀ m b x' i' I k (st k) hnot :=
        roundStateAt_succ_of_not_stop hnot
      rw [hstep, roundStep_def]
      dsimp only
      split_ifs with huI
      · rw [card_insert_of_notMem hk_not_sig, Nat.succ_mul,
          card_extendOutHypergraph_edges hinvk.2.2.2.1]
        exact Nat.add_le_add (ih (le_of_lt hk_lt)) (hM_step k hk_lt hnot)
      · exact ih (le_of_lt hk_lt)
  have hstop := (shouldStopRound_def b parts i' (st L)).mp
    (shouldStopRound_roundStopStep H G parts r₀ m b x' i' I)
  rw [roundActive_def, roundOut_def]
  change b * M ≤ #(st L).out.edges
  rcases hstop with hsig | hempty | hrem
  · exact (Nat.mul_le_mul_right M hsig).trans (hloop L le_rfl)
  · have hM0 : M = 0 := by
      rw [hM_eq]
      exact Nat.eq_zero_of_le_zero (Finset.sup_le fun w _ ↦
        (degree_eq_zero_of_forall_notMem fun _ he ↦ False.elim (notMem_empty _ (hempty ▸ he))).le)
    rw [hM0]; exact Nat.zero_le _
  · have hM0 : M = 0 := by
      rw [hM_eq]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun w hw ↦ ?_)
      have hwu : w ∈ (st L).used := by
        by_contra hnot
        exact notMem_empty w (hrem ▸ mem_sdiff.mpr ⟨hw, hnot⟩)
      exact (degree_eq_zero_of_forall_notMem (hinvL.2.2.2.2.2.2.1 w hwu)).le
    rw [hM0]; exact Nat.zero_le _

private lemma card_edges_le_round_decomp {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (x' : Fin r → ℕ) (i' : Fin r) (I : Finset V) :
    #G.edges ≤ #(roundActive H G parts r₀ m b x' i' I).edges +
      #(roundOut H G parts r₀ m b x' i' I).edges +
      (∑ u ∈ roundWasteVerts H G parts r₀ m b x' i' I, G.degree u) +
      ∑ v ∈ codegreeProfiles x',
        ∑ T ∈ largeCodegreeSets H (roundOut H G parts r₀ m b x' i' I) parts r₀ m b x' v,
          codegree G T := by
  classical
  set L := roundStopStep H G parts r₀ m b x' i' I
  set st := roundStateAt H G parts r₀ m b x' i' I
  set act := roundActive H G parts r₀ m b x' i' I
  set out := roundOut H G parts r₀ m b x' i' I
  set W := roundWasteVerts H G parts r₀ m b x' i' I
  have hact_eq : act = (st L).active := roundActive_def H G parts r₀ m b x' i' I
  have hout_eq : out = (st L).out := roundOut_def H G parts r₀ m b x' i' I
  have hW_eq : W = (st L).used \ I := roundWasteVerts_def H G parts r₀ m b x' i' I
  set bad := (codegreeProfiles x').biUnion fun v ↦
    (largeCodegreeSets H out parts r₀ m b x' v).biUnion fun T ↦
      G.edges.filter (fun e ↦ T ⊆ G.inc e)
  have hcov : G.edges ⊆ act.edges ∪ out.edges ∪ W.biUnion G.incEdges ∪ bad := by
    intro e heG
    by_cases heL : e ∈ (st L).active.edges
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (hact_eq.symm ▸ heL)))
    · have hex : ∃ k, e ∉ (st k).active.edges := ⟨L, heL⟩
      let k := Nat.find hex
      have hk_spec : e ∉ (st k).active.edges := Nat.find_spec hex
      have hk_le_L : k ≤ L := Nat.find_min' hex heL
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        exact hk_spec (by simpa [st, hk0'] using heG)
      set j := k - 1
      have hj_succ : j + 1 = k := Nat.sub_add_cancel hk_pos
      have hj_lt_L : j < L := by omega
      have he_j : e ∈ (st j).active.edges := by
        by_contra hnot
        exact Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos) hnot
      have he_not_j1 : e ∉ (st (j + 1)).active.edges := hj_succ.symm ▸ hk_spec
      have hnot_stop : ¬ shouldStopRound b parts i' (st j) :=
        not_shouldStopRound_of_lt_roundStopStep hj_lt_L
      have hstep : st (j + 1) = roundStep H G parts r₀ m b x' i' I j (st j) hnot_stop :=
        roundStateAt_succ_of_not_stop hnot_stop
      set u := pickMaxDegVert (st j).active G.verts (parts i' \ (st j).used)
        (rem_nonempty_of_not_shouldStopRound hnot_stop)
      have hinv_j := roundStateAt_invariants H G parts r₀ m b x' i' I j
      have hmono_j1 := roundStateAt_mono H G parts r₀ m b x' i' I (Nat.succ_le_of_lt hj_lt_L)
      have hact_j1 : (st (j + 1)).active =
          cleanupActiveHypergraph H (st (j + 1)).out (st j).active parts r₀ m b x' u := by
        rw [hstep, roundStep_def]
      rw [hact_j1, mem_cleanupActiveHypergraph_edges_iff] at he_not_j1
      by_cases hu_inc : u ∈ (st j).active.inc e
      · by_cases huI : u ∈ I
        · have hout_j1 : (st (j + 1)).out = extendOutHypergraph (st j).out (st j).active u := by
            rw [hstep, roundStep_def]; simp [u, huI]
          have he_out_j1 : e ∈ (st (j + 1)).out.edges := by
            rw [hout_j1, mem_extendOutHypergraph_edges_iff]
            exact Or.inr (MultiHypergraph.mem_incEdges_iff.mpr ⟨he_j, hu_inc⟩)
          have he_out : e ∈ out.edges := by
            rw [hout_eq]
            exact hmono_j1.2.1.2.1 he_out_j1
          exact mem_union_left _ (mem_union_left _ (mem_union_right _ he_out))
        · have hu_used_j1 : u ∈ (st (j + 1)).used := by
            rw [hstep, roundStep_def]; exact mem_insert_self u _
          have hu_W : u ∈ W := by
            rw [hW_eq]
            exact mem_sdiff.mpr ⟨hmono_j1.2.2.1 hu_used_j1, huI⟩
          have he_incG : e ∈ G.incEdges u :=
            MultiHypergraph.mem_incEdges_iff.mpr ⟨heG, hinv_j.2.1.2.2 he_j ▸ hu_inc⟩
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨u, hu_W, he_incG⟩))
      · have hnot_all : ¬ ∀ v ∈ codegreeProfiles x',
            ∀ T ∈ largeCodegreeSets H (st (j + 1)).out parts r₀ m b x' v,
              ¬ (T ⊆ (st j).active.inc e) :=
          fun hall ↦ he_not_j1 ⟨he_j, hu_inc, hall⟩
        push Not at hnot_all
        obtain ⟨v, hv, T, hT_j1, hT_sub⟩ := hnot_all
        have hinv_j1 := roundStateAt_invariants H G parts r₀ m b x' i' I (j + 1)
        have hinv_L := roundStateAt_invariants H G parts r₀ m b x' i' I L
        rw [mem_largeCodegreeSets_iff, mem_profileSubsets_iff] at hT_j1
        have hcodeg_mono : codegree (st (j + 1)).out T ≤ codegree out T := by
          rw [hout_eq, codegree_def, codegree_def]
          refine card_le_card fun e' he' ↦ ?_
          rw [mem_filter] at he' ⊢
          exact ⟨hmono_j1.2.1.2.1 he'.1, (hmono_j1.2.1.2.2 he'.1).symm ▸ he'.2⟩
        have hT_out : T ∈ largeCodegreeSets H out parts r₀ m b x' v := by
          rw [mem_largeCodegreeSets_iff, mem_profileSubsets_iff]
          have hout_v : out.verts = G.verts := by rw [hout_eq]; exact hinv_L.2.2.1
          refine ⟨⟨?_, hT_j1.1.2⟩, hT_j1.2.trans (Nat.cast_le.mpr hcodeg_mono)⟩
          rw [hout_v, ← hinv_j1.2.2.1]
          exact hT_j1.1.1
        have he_bad : e ∈ bad := by
          refine mem_biUnion.mpr ⟨v, hv, mem_biUnion.mpr ⟨T, hT_out, mem_filter.mpr ⟨heG, ?_⟩⟩⟩
          exact (hinv_j.2.1.2.2 he_j) ▸ hT_sub
        exact mem_union_right _ he_bad
  have h1 := (card_le_card hcov).trans (card_union_le _ _)
  have h2 := (card_union_le (act.edges ∪ out.edges) (W.biUnion G.incEdges)).trans
    (Nat.add_le_add_right (card_union_le act.edges out.edges) _)
  have h3 : #(W.biUnion G.incEdges) ≤ ∑ u ∈ W, G.degree u := by
    refine card_biUnion_le.trans (le_of_eq (sum_congr rfl fun u _ ↦ ?_))
    rw [MultiHypergraph.degree_def]
  have h4 : #bad ≤ ∑ v ∈ codegreeProfiles x',
      ∑ T ∈ largeCodegreeSets H out parts r₀ m b x' v, codegree G T := by
    refine card_biUnion_le.trans (sum_le_sum fun v _ ↦ ?_)
    refine card_biUnion_le.trans (le_of_eq (sum_congr rfl fun T _ ↦ ?_))
    rw [← codegree_def]
  omega

/-! ### Large-codegree family summation and active-edge lower bounds -/

private lemma sum_codegree_profileSubsets_le {V E : Type*} [DecidableEq V] {r : ℕ}
    {out : MultiHypergraph V E} {parts : Fin r → Finset V} {r₀ : ℕ}
    {x x' : Fin r → ℕ} (v : Fin r → ℕ) (hr : 0 < r) (hbdd' : IsPartiteBounded out parts x')
    (hx_top : ∀ j : Fin r, x j ≤ topProfile r r₀ j) (hx'_le : ∀ j : Fin r, x' j ≤ x j) :
    ∑ T ∈ profileSubsets out parts v, codegree out T ≤
      2 ^ (x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩) * #out.edges := by
  classical
  let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hswap : ∑ T ∈ profileSubsets out parts v, codegree out T =
      ∑ e ∈ out.edges, #((profileSubsets out parts v).filter (fun T ↦ T ⊆ out.inc e)) := by
    simp only [codegree_def, card_filter]
    exact sum_comm
  rw [hswap]
  have hedge_le : ∀ e ∈ out.edges,
      #((profileSubsets out parts v).filter (fun T ↦ T ⊆ out.inc e)) ≤ 2 ^ (x last) := by
    intro e he
    let P := Fintype.piFinset fun j : Fin r ↦ (out.inc e ∩ parts j).powersetCard (v j)
    have hinj : ∀ T₁ ∈ (profileSubsets out parts v).filter (fun T ↦ T ⊆ out.inc e),
        ∀ T₂ ∈ (profileSubsets out parts v).filter (fun T ↦ T ⊆ out.inc e),
        (fun j : Fin r ↦ T₁ ∩ parts j) = (fun j : Fin r ↦ T₂ ∩ parts j) → T₁ = T₂ := by
      intro T₁ hT₁ T₂ hT₂ hfun
      have hsub₁ := (mem_profileSubsets_iff.mp (mem_filter.mp hT₁).1).1
      have hsub₂ := (mem_profileSubsets_iff.mp (mem_filter.mp hT₂).1).1
      ext w
      constructor <;> intro hw
      · have hwV : w ∈ univ.biUnion parts := hbdd'.isPartite.biUnion_eq.symm ▸ hsub₁ hw
        obtain ⟨j, _, hwj⟩ := mem_biUnion.mp hwV
        have hmem : w ∈ T₁ ∩ parts j := mem_inter.mpr ⟨hw, hwj⟩
        exact (mem_inter.mp (congrFun hfun j ▸ hmem)).1
      · have hwV : w ∈ univ.biUnion parts := hbdd'.isPartite.biUnion_eq.symm ▸ hsub₂ hw
        obtain ⟨j, _, hwj⟩ := mem_biUnion.mp hwV
        have hmem : w ∈ T₂ ∩ parts j := mem_inter.mpr ⟨hw, hwj⟩
        exact (mem_inter.mp (congrFun hfun j ▸ hmem)).1
    have hmaps : ∀ T ∈ (profileSubsets out parts v).filter (fun T ↦ T ⊆ out.inc e),
        (fun j : Fin r ↦ T ∩ parts j) ∈ P := by
      intro T hT
      obtain ⟨hTp, hTe⟩ := mem_filter.mp hT
      have hcard := (mem_profileSubsets_iff.mp hTp).2
      rw [Fintype.mem_piFinset]
      intro j
      exact mem_powersetCard.mpr ⟨inter_subset_inter_right hTe, hcard j⟩
    have hcard_le_P :
        #((profileSubsets out parts v).filter (fun T ↦ T ⊆ out.inc e)) ≤ #P :=
      card_le_card_of_injOn (fun T ↦ fun j : Fin r ↦ T ∩ parts j) hmaps hinj
    have hP_card : #P = ∏ j : Fin r, Nat.choose #(out.inc e ∩ parts j) (v j) := by
      simp [P, Fintype.card_piFinset, card_powersetCard]
    rw [hP_card, ← mul_prod_erase univ _ (mem_univ last)] at hcard_le_P
    have hchoose_pow :
        Nat.choose #(out.inc e ∩ parts last) (v last) ≤ 2 ^ #(out.inc e ∩ parts last) := by
      by_cases hle_c : v last ≤ #(out.inc e ∩ parts last)
      · rw [← Nat.sum_range_choose]
        exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hle_c))
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp hle_c)]
        exact Nat.zero_le _
    have hlast_le : Nat.choose #(out.inc e ∩ parts last) (v last) ≤ 2 ^ (x last) :=
      hchoose_pow.trans
        (Nat.pow_le_pow_right (by decide) ((hbdd'.card_inter_le he last).trans (hx'_le last)))
    have herase_le :
        ∏ j ∈ univ.erase last, Nat.choose #(out.inc e ∩ parts j) (v j) ≤ 1 := by
      refine (Finset.prod_le_prod fun j hj ↦ ?_).trans_eq Finset.prod_const_one
      have hjne : j ≠ last := (mem_erase.mp hj).1
      have hjlt : j.val + 1 < r := by
        have := j.isLt
        have : j.val ≠ r - 1 := fun h ↦ hjne (Fin.ext h)
        omega
      have hc_le1 : #(out.inc e ∩ parts j) ≤ 1 :=
        (hbdd'.card_inter_le he j).trans
          ((hx'_le j).trans ((hx_top j).trans_eq (topProfile_apply_of_lt hjlt)))
      rcases (show #(out.inc e ∩ parts j) = 0 ∨ #(out.inc e ∩ parts j) = 1 by omega) with h0 | h1
      · rw [h0]
        cases v j <;> simp
      · rw [h1]
        rcases (show v j = 0 ∨ v j = 1 ∨ 2 ≤ v j by omega) with hv0 | hv1 | hv2
        · simp [hv0]
        · simp [hv1]
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le 1
    exact hcard_le_P.trans ((Nat.mul_le_mul hlast_le herase_le).trans (by simp))
  exact (sum_le_card_nsmul _ _ _ hedge_le).trans_eq (Nat.mul_comm _ _)

private lemma sum_largeCodegreeSets_mul_deltaBound_le {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b : ℕ)
    (hb : 1 ≤ b) (hparts_b : ∀ j : Fin r, j.val + 1 < r → b ≤ #(parts j)) (hbm : b ≤ m)
    {x : Fin r → ℕ} (hx : x ∈ edgeProfiles r r₀) (hbdd : IsPartiteBounded G parts x)
    (I : Finset V) :
    let i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
    let hr : 0 < r := i'.pos
    let last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
    let x' := x - basisVec i'
    let out := roundOut H G parts r₀ m b x' i' I
    ∑ v ∈ codegreeProfiles x',
        (#(largeCodegreeSets H out parts r₀ m b x' v) : ℝ) *
          deltaBound H parts r₀ m b x v ≤
      ((2 : ℝ) ^ ((∑ j : Fin r, x j) + x last) - (2 : ℝ) ^ (x last + 1)) *
        (#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ)) := by
  dsimp only
  set i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
  have hr : 0 < r := i'.pos
  set last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  set x' := x - basisVec i'
  set out := roundOut H G parts r₀ m b x' i' I
  have hbdd' : IsPartiteBounded out parts x' := isPartiteBounded_roundOut H r₀ m b hbdd i' I
  have hx_top := (mem_edgeProfiles_iff.mp hx).1
  have hx'_le : ∀ j : Fin r, x' j ≤ x j := fun j ↦ Nat.sub_le _ _
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hw_pos : 0 < partWeight parts m i' := by
    by_cases hi' : i'.val + 1 < r
    · rw [partWeight_of_lt parts m hi']
      exact_mod_cast hb.trans (hparts_b i' hi')
    · have hi'_eq : i'.val + 1 = r := by omega
      rw [partWeight_of_eq parts m hi'_eq]
      exact_mod_cast hb.trans hbm
  have hterm : ∀ v ∈ codegreeProfiles x',
      (#(largeCodegreeSets H out parts r₀ m b x' v) : ℝ) * deltaBound H parts r₀ m b x v ≤
        (2 : ℝ) ^ (x last + 1) * (#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ)) := by
    intro v _
    set Mv := largeCodegreeSets H out parts r₀ m b x' v
    have hsum_Mv : (#Mv : ℝ) * (deltaBound H parts r₀ m b x' v / 2) ≤
        ∑ T ∈ profileSubsets out parts v, (codegree out T : ℝ) := by
      have h1 : (#Mv : ℝ) * (deltaBound H parts r₀ m b x' v / 2) ≤
          ∑ T ∈ Mv, (codegree out T : ℝ) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun T hT ↦ (mem_largeCodegreeSets_iff.mp hT).2
      have h2 : ∑ T ∈ Mv, (codegree out T : ℝ) ≤
          ∑ T ∈ profileSubsets out parts v, (codegree out T : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (fun T hT ↦ (mem_largeCodegreeSets_iff.mp hT).1)
          fun _ _ _ ↦ Nat.cast_nonneg _
      exact h1.trans h2
    have hprof_le : ∑ T ∈ profileSubsets out parts v, (codegree out T : ℝ) ≤
        (2 : ℝ) ^ (x last) * (#out.edges : ℝ) := by
      exact_mod_cast sum_codegree_profileSubsets_le v hr hbdd' hx_top hx'_le
    have hMv_x' : (#Mv : ℝ) * deltaBound H parts r₀ m b x' v ≤
        (2 : ℝ) ^ (x last + 1) * (#out.edges : ℝ) := by
      rw [pow_succ']
      linarith
    have hrec : (b : ℝ) / partWeight parts m i' * deltaBound H parts r₀ m b x v ≤
        deltaBound H parts r₀ m b x' v :=
      (le_max_right _ _).trans_eq (deltaBound_sub_basisVec H parts r₀ m b hx v).symm
    have hdb_le : deltaBound H parts r₀ m b x v ≤
        (partWeight parts m i' / (b : ℝ)) * deltaBound H parts r₀ m b x' v := by
      have hm := mul_le_mul_of_nonneg_left hrec (div_nonneg hw_pos.le hb_pos.le)
      have hcancel : (partWeight parts m i' / (b : ℝ)) *
          ((b : ℝ) / partWeight parts m i' * deltaBound H parts r₀ m b x v) =
          deltaBound H parts r₀ m b x v := by
        field_simp [hb_pos.ne', hw_pos.ne']
      rwa [hcancel] at hm
    calc (#Mv : ℝ) * deltaBound H parts r₀ m b x v
        ≤ (#Mv : ℝ) * ((partWeight parts m i' / (b : ℝ)) * deltaBound H parts r₀ m b x' v) :=
          mul_le_mul_of_nonneg_left hdb_le (Nat.cast_nonneg _)
      _ = ((#Mv : ℝ) * deltaBound H parts r₀ m b x' v) * (partWeight parts m i' / (b : ℝ)) := by
          ring
      _ ≤ ((2 : ℝ) ^ (x last + 1) * (#out.edges : ℝ)) * (partWeight parts m i' / (b : ℝ)) :=
          mul_le_mul_of_nonneg_right hMv_x' (div_nonneg hw_pos.le hb_pos.le)
      _ = _ := by ring
  have hsum_le : ∑ v ∈ codegreeProfiles x',
      (#(largeCodegreeSets H out parts r₀ m b x' v) : ℝ) * deltaBound H parts r₀ m b x v ≤
      (#(codegreeProfiles x') : ℝ) *
        ((2 : ℝ) ^ (x last + 1) * (#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ))) := by
    refine (sum_le_card_nsmul _ _ _ hterm).trans_eq ?_
    rw [nsmul_eq_mul]
  have hcard_x' : (#(codegreeProfiles x') : ℝ) ≤ (2 : ℝ) ^ (∑ j : Fin r, x' j) - 1 := by
    have hnat := card_codegreeProfiles_le x'
    have h1le : 1 ≤ 2 ^ (∑ j : Fin r, x' j) := Nat.one_le_two_pow
    have hcast : (#(codegreeProfiles x') : ℝ) ≤ ((2 ^ (∑ j : Fin r, x' j) - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
  have hsum_x' : (∑ j : Fin r, x' j) + 1 = ∑ j : Fin r, x j := by
    have hpos : 0 < x i' := minPosIndex_pos (mem_edgeProfiles_iff.mp hx).2.1
    rw [← add_sum_erase univ x' (mem_univ i')]
    conv_rhs => rw [← add_sum_erase univ x (mem_univ i')]
    have herase : ∑ j ∈ univ.erase i', x' j = ∑ j ∈ univ.erase i', x j :=
      sum_congr rfl fun j hj ↦ by simp [x', ne_of_mem_erase hj]
    have hi'val : x' i' = x i' - 1 := by simp [x']
    rw [herase, hi'val]
    omega
  have hrhs_nonneg : 0 ≤ (2 : ℝ) ^ (x last + 1) * (#out.edges : ℝ) *
      (partWeight parts m i' / (b : ℝ)) := by positivity
  calc ∑ v ∈ codegreeProfiles x',
        (#(largeCodegreeSets H out parts r₀ m b x' v) : ℝ) * deltaBound H parts r₀ m b x v
      ≤ ((2 : ℝ) ^ (∑ j : Fin r, x' j) - 1) *
          ((2 : ℝ) ^ (x last + 1) * (#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ))) :=
        hsum_le.trans (mul_le_mul_of_nonneg_right hcard_x' hrhs_nonneg)
    _ = ((2 : ℝ) ^ (∑ j : Fin r, x' j) * (2 : ℝ) ^ (x last + 1) - (2 : ℝ) ^ (x last + 1)) *
          (#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ)) := by ring
    _ = ((2 : ℝ) ^ ((∑ j : Fin r, x j) + x last) - (2 : ℝ) ^ (x last + 1)) *
          (#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ)) := by
        rw [← pow_add, show (∑ j : Fin r, x' j) + (x last + 1) =
          (∑ j : Fin r, x j) + x last by omega]

private lemma card_roundActive_edges_le_partWeight {V E : Type*} [DecidableEq V] {r : ℕ}
    (H : MultiHypergraph V E) {G : MultiHypergraph V E} {parts : Fin r → Finset V}
    (r₀ m b : ℕ) {x : Fin r → ℕ} (hx : x ∈ edgeProfiles r r₀)
    (hbdd : IsPartiteBounded G parts x) {I : Finset V} (hI : I ∈ indepSetsLastBounded G parts m)
    (hpart_hit : (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1).val + 1 < r →
      ∀ e ∈ G.edges,
        (G.inc e ∩ parts (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1)).Nonempty) :
    let i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
    let x' := x - basisVec i'
    let act := roundActive H G parts r₀ m b x' i' I
    (#act.edges : ℝ) ≤ partWeight parts m i' * (maxCodegree act parts (basisVec i') : ℝ) := by
  classical
  dsimp only
  set i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
  set x' := x - basisVec i'
  set act := roundActive H G parts r₀ m b x' i' I
  have hinvL := roundStateAt_invariants H G parts r₀ m b x' i' I
    (roundStopStep H G parts r₀ m b x' i' I)
  have hact_eq : act =
      (roundStateAt H G parts r₀ m b x' i' I (roundStopStep H G parts r₀ m b x' i' I)).active :=
    roundActive_def H G parts r₀ m b x' i' I
  have hasub : act.IsSubhypergraph G := by rw [hact_eq]; exact hinvL.2.1
  have haverts : act.verts = G.verts := by rw [hact_eq]; exact hinvL.1
  have hM_eq := maxCodegree_basisVec_eq_sup_degree hbdd.isPartite haverts i'
  by_cases hi' : i'.val + 1 < r
  · rw [partWeight_of_lt parts m hi']
    have hcov : act.edges ⊆ (parts i').biUnion act.incEdges := by
      intro e he
      obtain ⟨w, hw⟩ := hpart_hit hi' e (hasub.2.1 he)
      rw [mem_inter] at hw
      exact mem_biUnion.mpr ⟨w, hw.2,
        MultiHypergraph.mem_incEdges_iff.mpr ⟨he, (hasub.2.2 he).symm ▸ hw.1⟩⟩
    have hnat : #act.edges ≤ #(parts i') * maxCodegree act parts (basisVec i') := by
      refine (card_le_card hcov).trans (card_biUnion_le.trans ?_)
      rw [hM_eq]
      exact sum_le_card_nsmul _ _ _ fun w hw ↦
        (MultiHypergraph.degree_def act w).symm.trans_le (le_sup hw)
    exact_mod_cast hnat
  · have hi'_eq : i'.val + 1 = r := by omega
    have hr : 0 < r := i'.pos
    rw [partWeight_of_eq parts m hi'_eq]
    obtain ⟨hI_indep, hI_last⟩ := mem_indepSetsLastBounded_iff.mp hI
    have hi'_last : i' = ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ :=
      Fin.ext (show i'.val = r - 1 by omega)
    have hcard_sdiff : #(parts i' \ I) ≤ m := by
      have hlast := hi'_last ▸ hI_last hr
      have hsd := card_sdiff_add_card_inter (parts i') I
      rw [inter_comm] at hsd
      omega
    have hcov : act.edges ⊆ (parts i' \ I).biUnion act.incEdges := by
      intro e he
      have heG : e ∈ G.edges := hasub.2.1 he
      have hinc_sub : G.inc e ⊆ parts i' := by
        intro w hw
        have hwV : w ∈ univ.biUnion parts :=
          hbdd.isPartite.biUnion_eq.symm ▸ G.inc_subset_verts heG hw
        obtain ⟨j, _, hwj⟩ := mem_biUnion.mp hwV
        by_cases hji : j = i'
        · exact hji ▸ hwj
        · have hjlt : j < i' := Fin.lt_def.mpr (by
            have := j.isLt; have : j.val ≠ i'.val := fun h ↦ hji (Fin.ext h); omega)
          have hx0 : x j = 0 := eq_zero_of_lt_minPosIndex (mem_edgeProfiles_iff.mp hx).2.1 hjlt
          have hc0 : #(G.inc e ∩ parts j) = 0 :=
            Nat.eq_zero_of_le_zero (hx0 ▸ hbdd.card_inter_le heG j)
          exact False.elim (notMem_empty w (card_eq_zero.mp hc0 ▸ mem_inter.mpr ⟨hw, hwj⟩))
      have hnot_sub : ¬ (G.inc e ⊆ I) := (isIndepSet_iff.mp hI_indep).2 e heG
      obtain ⟨w, hw_inc, hw_notI⟩ := not_subset.mp hnot_sub
      exact mem_biUnion.mpr ⟨w, mem_sdiff.mpr ⟨hinc_sub hw_inc, hw_notI⟩,
        MultiHypergraph.mem_incEdges_iff.mpr ⟨he, (hasub.2.2 he).symm ▸ hw_inc⟩⟩
    have hnat : #act.edges ≤ m * maxCodegree act parts (basisVec i') := by
      have h1 : #act.edges ≤ #(parts i' \ I) * maxCodegree act parts (basisVec i') := by
        refine (card_le_card hcov).trans (card_biUnion_le.trans ?_)
        rw [hM_eq]
        exact sum_le_card_nsmul _ _ _ fun w hw ↦
          (MultiHypergraph.degree_def act w).symm.trans_le (le_sup (mem_sdiff.mp hw).1)
      exact h1.trans (Nat.mul_le_mul_right _ hcard_sdiff)
    exact_mod_cast hnat

/-! ### Progress dichotomy theorems and counterexample -/

private lemma prod_deficit_lt_last {V : Type*} {r : ℕ} (parts : Fin r → Finset V) (r₀ m b : ℕ)
    {x : Fin r → ℕ} (hx : x ∈ edgeProfiles r r₀)
    (hi' : (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1).val + 1 < r) :
    let i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
    (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j)) =
      ∏ j ∈ univ.filter (fun j : Fin r ↦ j < i'), ((b : ℝ) / (#(parts j) : ℝ)) := by
  dsimp only
  obtain ⟨htop, hx0, hmono, hbound⟩ := mem_edgeProfiles_iff.mp hx
  set i' := minPosIndex x hx0
  have hpos : 0 < x i' := minPosIndex_pos hx0
  rw [← prod_subset (filter_subset (fun j : Fin r ↦ j < i') univ)]
  · refine prod_congr rfl fun j hj ↦ ?_
    have hjlt_i : j < i' := (mem_filter.mp hj).2
    have hjlt_r : j.val + 1 < r := by omega
    rw [eq_zero_of_lt_minPosIndex hx0 hjlt_i, topProfile_apply_of_lt hjlt_r,
      partWeight_of_lt parts m hjlt_r, Nat.sub_zero, pow_one]
  · intro j _ hjnot
    have hij : i' ≤ j := le_of_not_gt (by simpa using hjnot)
    have hsub0 : topProfile r r₀ j - x j = 0 := by
      by_cases hjlt : j.val + 1 < r
      · have := (Nat.succ_le_of_lt hpos).trans (hmono i' j hij hjlt)
        rw [topProfile_apply_of_lt hjlt]; omega
      · have hjlast : j.val + 1 = r := by omega
        have := hbound i' j hi' hjlast
        rw [topProfile_apply_of_eq hjlast]; exact Nat.sub_eq_zero_of_le (by nlinarith)
    rw [hsub0, pow_zero]

private lemma prod_deficit_eq_last {V : Type*} {r : ℕ} (parts : Fin r → Finset V) (r₀ m b : ℕ)
    {x : Fin r → ℕ} (hx : x ∈ edgeProfiles r r₀)
    (hi' : (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1).val + 1 = r) :
    let i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
    (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j)) =
      (∏ j ∈ univ.filter (fun j : Fin r ↦ j.val + 1 < r), ((b : ℝ) / (#(parts j) : ℝ))) *
        ((b : ℝ) / (m : ℝ)) ^ (r₀ - x i') := by
  dsimp only
  have hx0 := (mem_edgeProfiles_iff.mp hx).2.1
  set i' := minPosIndex x hx0
  rw [← mul_prod_erase univ _ (mem_univ i'), mul_comm]
  congr 1
  · have herase : univ.erase i' = univ.filter (fun j : Fin r ↦ j.val + 1 < r) := by
      ext j; simp only [mem_erase, mem_univ, and_true, mem_filter, true_and]
      exact ⟨fun hne ↦ by
        have := j.isLt; have : j.val ≠ i'.val := fun h ↦ hne (Fin.ext h); omega,
        fun hjlt heq ↦ absurd hi' (ne_of_lt (heq ▸ hjlt))⟩
    rw [herase]
    refine prod_congr rfl fun j hj ↦ ?_
    have hjlt : j.val + 1 < r := (mem_filter.mp hj).2
    have hjlt_i : j < i' := Fin.lt_def.mpr (by omega)
    rw [eq_zero_of_lt_minPosIndex hx0 hjlt_i, topProfile_apply_of_lt hjlt,
      partWeight_of_lt parts m hjlt, Nat.sub_zero, pow_one]
  · rw [topProfile_apply_of_eq hi', partWeight_of_eq parts m hi']

/-- Sharp single-round progress dichotomy: under the edge lower bound and profile codegree bounds
on `G`, either the output hypergraph `roundOut` retains the required fraction of hyperedges, or
`roundWasteVerts` has cardinality at least `(2 : ℝ)⁻¹ ^ (i'.val + 1) * R⁻¹ * α * #(parts i')`
when `i'.val + 1 < r` (respectively `(2 : ℝ)⁻¹ ^ (r + r₀ - 1) * R⁻¹ * α * q` when
`i'.val + 1 = r`). -/
theorem lemma_alg_analysis_progress_sharp {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b q : ℕ)
    (hb : 1 ≤ b) (hq : 1 ≤ q)
    (hparts_b : ∀ j : Fin r, j.val + 1 < r → b ≤ #(parts j))
    (hbm : b ≤ m) {R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    {x : Fin r → ℕ} (hx : x ∈ edgeProfiles r r₀)
    (hbdd : IsPartiteBounded G parts x)
    {I : Finset V} (hI : I ∈ indepSetsLastBounded G parts m)
    (hpart_hit : (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1).val + 1 < r →
      ∀ e ∈ G.edges,
        (G.inc e ∩ parts (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1)).Nonempty)
    (hdeg : ∀ y : Fin r → ℕ, (∀ j : Fin r, y j ≤ topProfile r r₀ j) → y ≠ 0 →
      (maxCodegree H parts y : ℝ) ≤
        R * (∏ j : Fin r, partWeight parts m j ^ y j)⁻¹ *
          (b : ℝ) ^ ((∑ j : Fin r, y j) - 1) * (#H.edges : ℝ) *
          (if ∃ hr : 0 < r, 0 < y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ then (m : ℝ) / q else 1))
    (hA1 : α * (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j)) *
        (#H.edges : ℝ) ≤ (#G.edges : ℝ))
    (hA2 : ∀ v ∈ codegreeProfiles x,
      (maxCodegree G parts v : ℝ) ≤ deltaBound H parts r₀ m b x v) :
    let i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
    let hr : 0 < r := i'.pos
    let x' := x - basisVec i'
    ((2 : ℝ)⁻¹ ^ ((∑ j : Fin r, x j) + x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ + 1) * α *
        (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x' j)) *
        (#H.edges : ℝ) ≤ (#(roundOut H G parts r₀ m b x' i' I).edges : ℝ)) ∨
      (i'.val + 1 < r ∧
        (2 : ℝ)⁻¹ ^ (i'.val + 1) * R⁻¹ * α * (#(parts i') : ℝ) ≤
          (#(roundWasteVerts H G parts r₀ m b x' i' I) : ℝ)) ∨
      (i'.val + 1 = r ∧
        (2 : ℝ)⁻¹ ^ (r + r₀ - 1) * R⁻¹ * α * (q : ℝ) ≤
          (#(roundWasteVerts H G parts r₀ m b x' i' I) : ℝ)) := by
  dsimp only
  set i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
  have hr : 0 < r := i'.pos
  set last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  set x' := x - basisVec i'
  set out := roundOut H G parts r₀ m b x' i' I
  set act := roundActive H G parts r₀ m b x' i' I
  set W := roundWasteVerts H G parts r₀ m b x' i' I
  rcases Nat.eq_zero_or_pos #H.edges with hH0 | hH_pos
  · left
    rw [hH0, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hw_le : (b : ℝ) ≤ partWeight parts m i' := by
    by_cases hi' : i'.val + 1 < r
    · rw [partWeight_of_lt parts m hi']; exact_mod_cast hparts_b i' hi'
    · rw [partWeight_of_eq parts m (by omega)]; exact_mod_cast hbm
  have hw_pos : 0 < partWeight parts m i' := hb_pos.trans_le hw_le
  have hparts_pos : ∀ j : Fin r, j.val + 1 < r → 0 < #(parts j) :=
    fun j hj ↦ hb.trans (hparts_b j hj)
  have hdecomp_nat := card_edges_le_round_decomp H G parts r₀ m b x' i' I
  have hdecomp_real : (#G.edges : ℝ) ≤ (#act.edges : ℝ) + (#out.edges : ℝ) +
      (∑ u ∈ W, (G.degree u : ℝ)) +
      ∑ v ∈ codegreeProfiles x',
        ∑ T ∈ largeCodegreeSets H out parts r₀ m b x' v, (codegree G T : ℝ) := by
    exact_mod_cast hdecomp_nat
  have hbv_mem : basisVec i' ∈ codegreeProfiles x := by
    rw [mem_codegreeProfiles_iff]
    refine ⟨fun k ↦ ?_, basisVec_ne_zero i'⟩
    by_cases hk : k = i'
    · subst hk; rw [basisVec_self]; exact minPosIndex_pos (mem_edgeProfiles_iff.mp hx).2.1
    · rw [basisVec_ne hk]; exact Nat.zero_le _
  have hW_sum : ∑ u ∈ W, (G.degree u : ℝ) ≤
      (#W : ℝ) * deltaBound H parts r₀ m b x (basisVec i') := by
    have hM_G := maxCodegree_basisVec_eq_sup_degree hbdd.isPartite rfl i'
    have hu_le : ∀ u ∈ W, (G.degree u : ℝ) ≤ deltaBound H parts r₀ m b x (basisVec i') := by
      intro u hu
      have hup : u ∈ parts i' :=
        (mem_sdiff.mp (roundWasteVerts_subset H G parts r₀ m b x' i' I hu)).1
      have hnat : G.degree u ≤ maxCodegree G parts (basisVec i') := by
        rw [hM_G]; exact le_sup hup
      exact (Nat.cast_le.mpr hnat).trans (hA2 (basisVec i') hbv_mem)
    exact (sum_le_card_nsmul _ _ _ hu_le).trans_eq (nsmul_eq_mul _ _)
  have hinvL := roundStateAt_invariants H G parts r₀ m b x' i' I
    (roundStopStep H G parts r₀ m b x' i' I)
  have hbad_sum : (∑ v ∈ codegreeProfiles x',
      ∑ T ∈ largeCodegreeSets H out parts r₀ m b x' v, (codegree G T : ℝ)) ≤
      ∑ v ∈ codegreeProfiles x',
        (#(largeCodegreeSets H out parts r₀ m b x' v) : ℝ) * deltaBound H parts r₀ m b x v := by
    have hout_eq : out =
        (roundStateAt H G parts r₀ m b x' i' I (roundStopStep H G parts r₀ m b x' i' I)).out :=
      roundOut_def H G parts r₀ m b x' i' I
    have hout_v : out.verts = G.verts := by rw [hout_eq]; exact hinvL.2.2.1
    refine sum_le_sum fun v hv ↦ ?_
    have hv_x : v ∈ codegreeProfiles x := mem_codegreeProfiles_iff.mpr
      ⟨fun k ↦ ((mem_codegreeProfiles_iff.mp hv).1 k).trans (Nat.sub_le _ _),
        (mem_codegreeProfiles_iff.mp hv).2⟩
    have hT_le : ∀ T ∈ largeCodegreeSets H out parts r₀ m b x' v,
        (codegree G T : ℝ) ≤ deltaBound H parts r₀ m b x v := by
      intro T hT
      have hTp := (mem_largeCodegreeSets_iff.mp hT).1
      rw [mem_profileSubsets_iff, hout_v] at hTp
      exact (Nat.cast_le.mpr (codegree_le_maxCodegree hTp.1 hTp.2)).trans (hA2 v hv_x)
    exact (sum_le_card_nsmul _ _ _ hT_le).trans_eq (nsmul_eq_mul _ _)
  have hM_sum := sum_largeCodegreeSets_mul_deltaBound_le H G parts r₀ m b hb hparts_b hbm
    hx hbdd I
  have hact_le : (#act.edges : ℝ) ≤ (partWeight parts m i' / (b : ℝ)) * (#out.edges : ℝ) := by
    have h1 := card_roundActive_edges_le_partWeight H r₀ m b hx hbdd hI hpart_hit
    have h2 : (b : ℝ) * (maxCodegree act parts (basisVec i') : ℝ) ≤ (#out.edges : ℝ) := by
      exact_mod_cast mul_maxCodegree_roundActive_le_roundOut H hbdd.isPartite r₀ m b x' i' I
    have h2' : (maxCodegree act parts (basisVec i') : ℝ) ≤ (#out.edges : ℝ) / (b : ℝ) :=
      (le_div_iff₀' hb_pos).mpr h2
    exact h1.trans ((mul_le_mul_of_nonneg_left h2' hw_pos.le).trans_eq (by ring))
  have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (x last + 1) := by
    have h1 : 1 ≤ x last + 1 := Nat.succ_le_succ (Nat.zero_le _)
    exact (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) h1)
  have hG_combined : (#G.edges : ℝ) ≤
      (#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ)) *
        (2 : ℝ) ^ ((∑ j : Fin r, x j) + x last) +
      (#W : ℝ) * deltaBound H parts r₀ m b x (basisVec i') := by
    have hcoef : (#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ)) + (#out.edges : ℝ) +
        ((2 : ℝ) ^ ((∑ j : Fin r, x j) + x last) - (2 : ℝ) ^ (x last + 1)) *
          (#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ)) ≤
        (#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ)) *
          (2 : ℝ) ^ ((∑ j : Fin r, x j) + x last) := by
      have hbw_le : (#out.edges : ℝ) ≤
          (#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ)) := by
        have hdiv : 1 ≤ partWeight parts m i' / (b : ℝ) := (one_le_div hb_pos).mpr hw_le
        exact (mul_one (#out.edges : ℝ)).symm.trans_le
          (mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _))
      have h2m : 2 * ((#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ))) ≤
          (2 : ℝ) ^ (x last + 1) * ((#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ))) :=
        mul_le_mul_of_nonneg_right hpow_ge2 (by positivity)
      linarith
    linarith [hdecomp_real, hW_sum, hbad_sum, hM_sum, hact_le, hcoef]
  by_cases hbranch :
      (#G.edges : ℝ) / 2 ≤
        (#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ)) *
          (2 : ℝ) ^ ((∑ j : Fin r, x j) + x last)
  · left
    have hprod_step :
        (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x' j)) =
          ((b : ℝ) / partWeight parts m i') *
            ∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j) := by
      rw [← mul_prod_erase univ _ (mem_univ i')]
      conv_rhs => rw [← mul_prod_erase univ _ (mem_univ i'), ← mul_assoc]
      have hpos_i : 0 < x i' := minPosIndex_pos (mem_edgeProfiles_iff.mp hx).2.1
      have htop_i := (mem_edgeProfiles_iff.mp hx).1 i'
      have hexp : topProfile r r₀ i' - x' i' = (topProfile r r₀ i' - x i') + 1 := by
        simp only [x', Pi.sub_apply, basisVec_self]; omega
      have herase :
          (∏ j ∈ univ.erase i', ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x' j)) =
            ∏ j ∈ univ.erase i', ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j) :=
        prod_congr rfl fun j hj ↦ by simp [x', ne_of_mem_erase hj]
      rw [hexp, pow_succ', herase]
    set E := (∑ j : Fin r, x j) + x last
    have hc_pos : 0 < (2 : ℝ)⁻¹ ^ (E + 1) * ((b : ℝ) / partWeight parts m i') := by positivity
    calc (2 : ℝ)⁻¹ ^ (E + 1) * α *
          (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x' j)) *
          (#H.edges : ℝ)
        = ((2 : ℝ)⁻¹ ^ (E + 1) * ((b : ℝ) / partWeight parts m i')) *
            (α * (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j)) *
              (#H.edges : ℝ)) := by rw [hprod_step]; ring
      _ ≤ ((2 : ℝ)⁻¹ ^ (E + 1) * ((b : ℝ) / partWeight parts m i')) * (#G.edges : ℝ) :=
          mul_le_mul_of_nonneg_left hA1 hc_pos.le
      _ ≤ ((2 : ℝ)⁻¹ ^ (E + 1) * ((b : ℝ) / partWeight parts m i')) *
            (2 * ((#out.edges : ℝ) * (partWeight parts m i' / (b : ℝ)) * (2 : ℝ) ^ E)) :=
          mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      _ = (#out.edges : ℝ) := by
          rw [pow_succ', inv_pow]; field_simp [hb_pos.ne', hw_pos.ne']
  · right
    have hW_half : (#G.edges : ℝ) ≤ 2 * (#W : ℝ) * deltaBound H parts r₀ m b x (basisVec i') := by
      linarith
    by_cases hi' : i'.val + 1 < r
    · left
      refine ⟨hi', ?_⟩
      have hdb := deltaBound_basisVec_lt_last H parts r₀ m b q hR.le hparts_pos hdeg hx hi'
      have hprod_eq := prod_deficit_lt_last parts r₀ m b hx hi'
      set P := (∏ j ∈ univ.filter (fun j : Fin r ↦ j < i'), ((b : ℝ) / (#(parts j) : ℝ))) *
        (#H.edges : ℝ)
      have hP_pos : 0 < P := mul_pos
        (Finset.prod_pos fun j hj ↦ by
          have hjlt : j.val + 1 < r := by have := (mem_filter.mp hj).2; omega
          exact div_pos hb_pos (Nat.cast_pos.mpr (hparts_pos j hjlt)))
        (Nat.cast_pos.mpr hH_pos)
      have hV_pos : (0 : ℝ) < (#(parts i') : ℝ) := Nat.cast_pos.mpr (hparts_pos i' hi')
      have hA1' : α * P ≤ (#G.edges : ℝ) := by simpa [P, hprod_eq, mul_assoc] using hA1
      have hdb' : deltaBound H parts r₀ m b x (basisVec i') ≤
          (2 : ℝ) ^ i'.val * R * P / (#(parts i') : ℝ) := by
        refine hdb.trans_eq ?_
        dsimp only [P]
        ring
      have hmul : α * P ≤
          (#W : ℝ) * ((2 : ℝ) ^ (i'.val + 1) * R * P / (#(parts i') : ℝ)) := by
        calc α * P ≤ (#G.edges : ℝ) := hA1'
          _ ≤ 2 * (#W : ℝ) * deltaBound H parts r₀ m b x (basisVec i') := hW_half
          _ ≤ 2 * (#W : ℝ) * ((2 : ℝ) ^ i'.val * R * P / (#(parts i') : ℝ)) :=
              mul_le_mul_of_nonneg_left hdb' (by positivity)
          _ = (#W : ℝ) * ((2 : ℝ) ^ (i'.val + 1) * R * P / (#(parts i') : ℝ)) := by
              rw [pow_succ']; ring
      have hcancel := mul_le_mul_of_nonneg_left hmul
        (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ (i'.val + 1) * R⁻¹ * (#(parts i') : ℝ) * P⁻¹)
      have hlhs : ((2 : ℝ)⁻¹ ^ (i'.val + 1) * R⁻¹ * (#(parts i') : ℝ) * P⁻¹) * (α * P) =
          (2 : ℝ)⁻¹ ^ (i'.val + 1) * R⁻¹ * α * (#(parts i') : ℝ) := by
        field_simp [hP_pos.ne', hR.ne']
      have hrhs : ((2 : ℝ)⁻¹ ^ (i'.val + 1) * R⁻¹ * (#(parts i') : ℝ) * P⁻¹) *
          ((#W : ℝ) * ((2 : ℝ) ^ (i'.val + 1) * R * P / (#(parts i') : ℝ))) = (#W : ℝ) := by
        rw [inv_pow]
        field_simp [hP_pos.ne', hR.ne', hV_pos.ne']
      rwa [hlhs, hrhs] at hcancel
    · right
      have hi'_eq : i'.val + 1 = r := by omega
      refine ⟨hi'_eq, ?_⟩
      have hm_pos : 0 < m := hb.trans hbm
      have hdb := deltaBound_basisVec_last H parts r₀ m b q hR.le hm_pos hq hparts_pos hdeg
        hx hi'_eq
      have hprod_eq := prod_deficit_eq_last parts r₀ m b hx hi'_eq
      set P := (∏ j ∈ univ.filter (fun j : Fin r ↦ j.val + 1 < r), ((b : ℝ) / (#(parts j) : ℝ))) *
        ((b : ℝ) / (m : ℝ)) ^ (r₀ - x i') * (#H.edges : ℝ)
      have hP_pos : 0 < P := mul_pos
        (mul_pos
          (Finset.prod_pos fun j hj ↦
            div_pos hb_pos (Nat.cast_pos.mpr (hparts_pos j (mem_filter.mp hj).2)))
          (pow_pos (div_pos hb_pos (Nat.cast_pos.mpr hm_pos)) _))
        (Nat.cast_pos.mpr hH_pos)
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hA1' : α * P ≤ (#G.edges : ℝ) := by
        have : α * (((∏ j ∈ univ.filter (fun j : Fin r ↦ j.val + 1 < r),
            ((b : ℝ) / (#(parts j) : ℝ))) * ((b : ℝ) / (m : ℝ)) ^ (r₀ - x i')) *
            (#H.edges : ℝ)) ≤ (#G.edges : ℝ) := by
          rw [← hprod_eq]; linarith
        simpa [P, mul_assoc] using this
      have hpos_i : 0 < x i' := minPosIndex_pos (mem_edgeProfiles_iff.mp hx).2.1
      have hxi_le_r0 : x i' ≤ r₀ := by
        simpa [topProfile_apply_of_eq hi'_eq] using (mem_edgeProfiles_iff.mp hx).1 i'
      have hexp_le : (r - 1) + (r₀ - x i') + 1 ≤ r + r₀ - 1 := by omega
      have h2pow_le : (2 : ℝ) ^ ((r - 1) + (r₀ - x i') + 1) ≤ (2 : ℝ) ^ (r + r₀ - 1) :=
        pow_le_pow_right₀ (by norm_num) hexp_le
      have hdb' : 2 * deltaBound H parts r₀ m b x (basisVec i') ≤
          (2 : ℝ) ^ (r + r₀ - 1) * R * P / (q : ℝ) := by
        calc 2 * deltaBound H parts r₀ m b x (basisVec i')
            ≤ 2 * ((2 : ℝ) ^ ((r - 1) + (r₀ - x i')) * R *
                (∏ j ∈ univ.filter (fun j : Fin r ↦ j.val + 1 < r),
                  ((b : ℝ) / (#(parts j) : ℝ))) *
                ((b : ℝ) / (m : ℝ)) ^ (r₀ - x i') * ((#H.edges : ℝ) / (q : ℝ))) :=
              mul_le_mul_of_nonneg_left hdb (by positivity)
          _ = (2 : ℝ) ^ ((r - 1) + (r₀ - x i') + 1) * (R * P / (q : ℝ)) := by
              rw [pow_succ']; dsimp only [P]; ring
          _ ≤ (2 : ℝ) ^ (r + r₀ - 1) * (R * P / (q : ℝ)) :=
              mul_le_mul_of_nonneg_right h2pow_le (by positivity)
          _ = (2 : ℝ) ^ (r + r₀ - 1) * R * P / (q : ℝ) := by ring
      have hmul : α * P ≤ (#W : ℝ) * ((2 : ℝ) ^ (r + r₀ - 1) * R * P / (q : ℝ)) := by
        calc α * P ≤ (#G.edges : ℝ) := hA1'
          _ ≤ (#W : ℝ) * (2 * deltaBound H parts r₀ m b x (basisVec i')) := by linarith
          _ ≤ (#W : ℝ) * ((2 : ℝ) ^ (r + r₀ - 1) * R * P / (q : ℝ)) :=
              mul_le_mul_of_nonneg_left hdb' (Nat.cast_nonneg _)
      have hcancel := mul_le_mul_of_nonneg_left hmul
        (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ (r + r₀ - 1) * R⁻¹ * (q : ℝ) * P⁻¹)
      have hlhs : ((2 : ℝ)⁻¹ ^ (r + r₀ - 1) * R⁻¹ * (q : ℝ) * P⁻¹) * (α * P) =
          (2 : ℝ)⁻¹ ^ (r + r₀ - 1) * R⁻¹ * α * (q : ℝ) := by
        field_simp [hP_pos.ne', hR.ne']
      have hrhs : ((2 : ℝ)⁻¹ ^ (r + r₀ - 1) * R⁻¹ * (q : ℝ) * P⁻¹) *
          ((#W : ℝ) * ((2 : ℝ) ^ (r + r₀ - 1) * R * P / (q : ℝ))) = (#W : ℝ) := by
        rw [inv_pow]
        field_simp [hP_pos.ne', hR.ne', hq_pos.ne']
      rwa [hlhs, hrhs] at hcancel

/-- Single-round progress dichotomy between output edge density and examined non-signature
vertices (`roundWasteVerts`) with the exponents `-(i'.val + 2)` and `-(r + r₀ + 1)`. -/
theorem lemma_alg_analysis_progress {V E : Type*} [DecidableEq V] {r : ℕ}
    (H G : MultiHypergraph V E) (parts : Fin r → Finset V) (r₀ m b q : ℕ)
    (hb : 1 ≤ b) (hq : 1 ≤ q)
    (hparts_b : ∀ j : Fin r, j.val + 1 < r → b ≤ #(parts j))
    (hbm : b ≤ m) {R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    {x : Fin r → ℕ} (hx : x ∈ edgeProfiles r r₀)
    (hbdd : IsPartiteBounded G parts x)
    {I : Finset V} (hI : I ∈ indepSetsLastBounded G parts m)
    (hpart_hit : (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1).val + 1 < r →
      ∀ e ∈ G.edges,
        (G.inc e ∩ parts (minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1)).Nonempty)
    (hdeg : ∀ y : Fin r → ℕ, (∀ j : Fin r, y j ≤ topProfile r r₀ j) → y ≠ 0 →
      (maxCodegree H parts y : ℝ) ≤
        R * (∏ j : Fin r, partWeight parts m j ^ y j)⁻¹ *
          (b : ℝ) ^ ((∑ j : Fin r, y j) - 1) * (#H.edges : ℝ) *
          (if ∃ hr : 0 < r, 0 < y ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ then (m : ℝ) / q else 1))
    (hA1 : α * (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x j)) *
        (#H.edges : ℝ) ≤ (#G.edges : ℝ))
    (hA2 : ∀ v ∈ codegreeProfiles x,
      (maxCodegree G parts v : ℝ) ≤ deltaBound H parts r₀ m b x v) :
    let i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
    let hr : 0 < r := i'.pos
    let x' := x - basisVec i'
    ((2 : ℝ)⁻¹ ^ ((∑ j : Fin r, x j) + x ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ + 1) * α *
        (∏ j : Fin r, ((b : ℝ) / partWeight parts m j) ^ (topProfile r r₀ j - x' j)) *
        (#H.edges : ℝ) ≤ (#(roundOut H G parts r₀ m b x' i' I).edges : ℝ)) ∨
      (i'.val + 1 < r ∧
        (2 : ℝ)⁻¹ ^ (i'.val + 2) * R⁻¹ * α * (#(parts i') : ℝ) ≤
          (#(roundWasteVerts H G parts r₀ m b x' i' I) : ℝ)) ∨
      (i'.val + 1 = r ∧
        (2 : ℝ)⁻¹ ^ (r + r₀ + 1) * R⁻¹ * α * (q : ℝ) ≤
          (#(roundWasteVerts H G parts r₀ m b x' i' I) : ℝ)) := by
  dsimp only
  have hsharp := lemma_alg_analysis_progress_sharp H G parts r₀ m b q hb hq hparts_b hbm hR hα
    hx hbdd hI hpart_hit hdeg hA1 hA2
  dsimp only at hsharp
  rcases hsharp with h1 | ⟨hi', h2⟩ | ⟨hi', h3⟩
  · exact Or.inl h1
  · refine Or.inr (Or.inl ⟨hi', le_trans ?_ h2⟩)
    have hpow : (2 : ℝ)⁻¹ ^ ((minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1).val + 2) ≤
        (2 : ℝ)⁻¹ ^ ((minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1).val + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) hα.le)
      (Nat.cast_nonneg _)
  · refine Or.inr (Or.inr ⟨hi', le_trans ?_ h3⟩)
    have hpow : (2 : ℝ)⁻¹ ^ (r + r₀ + 1) ≤ (2 : ℝ)⁻¹ ^ (r + r₀ - 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity)) hα.le)
      (Nat.cast_nonneg _)

/-- Two-vertex, one-edge `(1, 1)`-bounded hypergraph witnessing the necessity of `hpart_hit` in
`lemma_alg_analysis_progress`. -/
def progressMissCounterexampleHypergraph : MultiHypergraph (Fin 2) Unit where
  verts := univ
  edges := {()}
  inc _ := {1}
  inc_subset_verts _ _ := subset_univ _
  inc_eq_empty_of_notMem _ h := False.elim (h (mem_singleton_self ()))

/-- Without requiring hyperedges of `G` to meet `parts i'` when `i'.val + 1 < r`, a `2`-partite
`(1, 1)`-bounded hypergraph on `Fin 2` satisfies all remaining assumptions of
`lemma_alg_analysis_progress` while both `roundOut` and `roundWasteVerts` are empty. -/
theorem not_lemma_alg_analysis_progress_without_part_nonempty :
    let H := progressMissCounterexampleHypergraph
    let parts : Fin 2 → Finset (Fin 2) := fun j ↦ {j}
    let x : Fin 2 → ℕ := topProfile 2 1
    let I : Finset (Fin 2) := {0}
    ∃ hx : x ∈ edgeProfiles 2 1,
      let i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
      let x' := x - basisVec i'
      H.edges.Nonempty ∧ IsPartiteBounded H parts x ∧ I ∈ indepSetsLastBounded H parts 1 ∧
        (∀ j : Fin 2, j.val + 1 < 2 → 1 ≤ #(parts j)) ∧
        (∀ y : Fin 2 → ℕ, (∀ j : Fin 2, y j ≤ topProfile 2 1 j) →
          (maxCodegree H parts y : ℝ) ≤
            (1 : ℝ) * (∏ j : Fin 2, partWeight parts 1 j ^ y j)⁻¹ *
              (1 : ℝ) ^ ((∑ j : Fin 2, y j) - 1) * (#H.edges : ℝ) *
              (if ∃ hr : 0 < 2, 0 < y ⟨1, Nat.sub_lt hr Nat.one_pos⟩ then (1 : ℝ) / 1 else 1)) ∧
        ((1 : ℝ) * (∏ j : Fin 2, ((1 : ℝ) / partWeight parts 1 j) ^ (topProfile 2 1 j - x j)) *
          (#H.edges : ℝ) ≤ (#H.edges : ℝ)) ∧
        (∀ v ∈ codegreeProfiles x, (maxCodegree H parts v : ℝ) ≤ deltaBound H parts 1 1 1 x v) ∧
        #(roundOut H H parts 1 1 1 x' i' I).edges = 0 ∧
        #(roundWasteVerts H H parts 1 1 1 x' i' I) = 0 ∧
        ¬ (((2 : ℝ)⁻¹ ^ ((∑ j : Fin 2, x j) + x 1 + 1) * 1 *
              (∏ j : Fin 2, ((1 : ℝ) / partWeight parts 1 j) ^ (topProfile 2 1 j - x' j)) *
              (#H.edges : ℝ) ≤ (#(roundOut H H parts 1 1 1 x' i' I).edges : ℝ)) ∨
            (i'.val + 1 < 2 ∧
              (2 : ℝ)⁻¹ ^ (i'.val + 2) * (1 : ℝ)⁻¹ * 1 * (#(parts i') : ℝ) ≤
                (#(roundWasteVerts H H parts 1 1 1 x' i' I) : ℝ)) ∨
            (i'.val + 1 = 2 ∧
              (2 : ℝ)⁻¹ ^ (2 + 1 + 1) * (1 : ℝ)⁻¹ * 1 * (1 : ℝ) ≤
                (#(roundWasteVerts H H parts 1 1 1 x' i' I) : ℝ))) := by
  intro H parts x I
  have hx0_val : x 0 = 1 := topProfile_apply_of_lt (by decide)
  have hx1_val : x 1 = 1 := topProfile_apply_of_eq rfl
  have hx : x ∈ edgeProfiles 2 1 := by
    rw [mem_edgeProfiles_iff]
    refine ⟨fun _ ↦ le_rfl,
      fun h0 ↦ by have h00 : x 0 = 0 := congrFun h0 0; omega,
      fun i j _ hj ↦ ?_, fun i j hi hj ↦ ?_⟩
    · have hi0 : i = 0 := Fin.ext (by omega)
      have hj0 : j = 0 := Fin.ext (by omega)
      rw [hi0, hj0]
    · have hi0 : i = 0 := Fin.ext (by omega)
      have hj1 : j = 1 := Fin.ext (by omega)
      rw [hi0, hj1, hx0_val, hx1_val]
  refine ⟨hx, ?_⟩
  dsimp only
  set i' := minPosIndex x (mem_edgeProfiles_iff.mp hx).2.1
  set x' := x - basisVec i'
  have hi'0 : i' = 0 := by
    by_contra hne
    have hi'1 : i' = 1 := Fin.ext (by
      have := i'.isLt; have : i'.val ≠ 0 := fun h ↦ hne (Fin.ext h); omega)
    have hlt01 : (0 : Fin 2) < i' := by rw [hi'1]; decide
    have h0eq : x 0 = 0 := eq_zero_of_lt_minPosIndex (mem_edgeProfiles_iff.mp hx).2.1 hlt01
    omega
  have hmax_le_one : ∀ y : Fin 2 → ℕ, maxCodegree H parts y ≤ 1 := fun y ↦
    maxCodegree_le_iff.mpr fun L _ _ ↦ by
      rw [codegree_def]
      exact (card_filter_le _ _).trans (by simp [H, progressMissCounterexampleHypergraph])
  have hpw_one : ∀ j : Fin 2, partWeight parts 1 j = 1 := fun j ↦ by
    fin_cases j
    · rw [partWeight_of_lt parts 1 (by decide)]; simp [parts]
    · rw [partWeight_of_eq parts 1 rfl]; norm_num
  have hhedges : #H.edges = 1 := by simp [H, progressMissCounterexampleHypergraph]
  set st := roundStateAt H H parts 1 1 1 x' i' I
  have hnot0 : ¬ shouldStopRound 1 parts i' (st 0) := by
    rw [shouldStopRound_def, hi'0]
    simp [st, H, progressMissCounterexampleHypergraph, parts]
  set u0 := pickMaxDegVert (st 0).active H.verts (parts i' \ (st 0).used)
    (rem_nonempty_of_not_shouldStopRound hnot0)
  have hu0 : u0 = 0 := by
    have hmem := pickMaxDegVert_mem (st 0).active H.verts (parts i' \ (st 0).used)
      (rem_nonempty_of_not_shouldStopRound hnot0)
    change u0 ∈ parts i' \ (st 0).used at hmem
    simpa [hi'0, parts, st] using hmem
  have hu0_I : u0 ∈ I := by simp [hu0, I]
  have hdeg0 : (st 0).active.degree u0 = 0 := by
    rw [hu0]
    have hact0 : (st 0).active = H := by simp [st]
    rw [hact0, MultiHypergraph.degree_def, card_eq_zero, eq_empty_iff_forall_notMem]
    intro e he
    simp [MultiHypergraph.mem_incEdges_iff, H, progressMissCounterexampleHypergraph] at he
  have hdisj0 : ∀ e, e ∈ (st 0).out.edges → e ∉ (st 0).active.edges := by
    intro e he
    simp [st] at he
  have hst1_out : #(st 1).out.edges = 0 := by
    have hs1 : st 1 = roundStep H H parts 1 1 1 x' i' I 0 (st 0) hnot0 :=
      roundStateAt_succ_of_not_stop hnot0
    rw [hs1, roundStep_def]
    dsimp only
    change #(if u0 ∈ I then extendOutHypergraph (st 0).out (st 0).active u0 else (st 0).out).edges
      = 0
    rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hu0_I),
      card_extendOutHypergraph_edges hdisj0, hdeg0]
    simp [st]
  have hst1_used : (st 1).used = {0} := by
    have hs1 : st 1 = roundStep H H parts 1 1 1 x' i' I 0 (st 0) hnot0 :=
      roundStateAt_succ_of_not_stop hnot0
    rw [hs1, roundStep_def]
    change insert u0 (st 0).used = {0}
    simp [hu0, st]
  have hcard_part : #(parts i') = 1 := by simp [hi'0, parts]
  have hout0 : #(roundOut H H parts 1 1 1 x' i' I).edges = 0 := by
    rw [roundOut_def, roundStateAt_roundStopStep_eq_card_part, hcard_part]
    exact hst1_out
  have hW0 : #(roundWasteVerts H H parts 1 1 1 x' i' I) = 0 := by
    rw [roundWasteVerts_def, roundStateAt_roundStopStep_eq_card_part, hcard_part]
    change #((st 1).used \ I) = 0
    simp [hst1_used, I]
  refine ⟨⟨(), by simp [H, progressMissCounterexampleHypergraph]⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    hout0, hW0, ?_⟩
  · rw [isPartiteBounded_iff, isPartite_def]
    refine ⟨⟨fun j₁ j₂ hne ↦ by fin_cases j₁ <;> fin_cases j₂ <;> simp_all [parts], ?_⟩,
      fun e _ j ↦ ?_⟩
    · ext w; fin_cases w <;> simp [parts, H, progressMissCounterexampleHypergraph]
    · rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
      · rw [hx0_val]; simp [H, progressMissCounterexampleHypergraph, parts]
      · rw [hx1_val]; simp [H, progressMissCounterexampleHypergraph, parts]
  · rw [mem_indepSetsLastBounded_iff, isIndepSet_iff]
    refine ⟨⟨subset_univ _, fun _ _ hsub ↦ ?_⟩, fun _ ↦ by simp [parts, I]⟩
    have h1 := hsub (show (1 : Fin 2) ∈ H.inc () by simp [H, progressMissCounterexampleHypergraph])
    simp [I] at h1
  · intro j _; fin_cases j <;> simp [parts]
  · intro y _
    have hmle : (maxCodegree H parts y : ℝ) ≤ 1 := by exact_mod_cast hmax_le_one y
    simp only [hpw_one, one_pow, Finset.prod_const_one, inv_one, mul_one, hhedges,
      Nat.cast_one, div_one, ite_self]
    exact hmle
  · simp [x]
  · intro v _
    rw [show x = topProfile 2 1 from rfl, deltaBound_topProfile]
  · rw [hout0, hW0, hhedges]
    simp only [hpw_one, div_one, one_pow, Finset.prod_const_one, hi'0, parts, card_singleton,
      Nat.cast_zero, Nat.cast_one, Fin.val_zero]
    norm_num

end Papers.arxiv_2108_06253

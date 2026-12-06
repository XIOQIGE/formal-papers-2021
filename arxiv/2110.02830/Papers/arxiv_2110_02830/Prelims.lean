module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sugyani Mahapatra, Manikandan Narayanan, N
   S Narayanaswamy, "Parameterized Algorithms for the Steiner Arborescence Problem on a
   Hypercube", arXiv:2110.02830, https://arxiv.org/abs/2110.02830. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Papers.arxiv_2110_02830.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Section 2 Preliminaries: LCA, Conflict Graphs, Supersets, and Cost Lower Bounds

Formalization of all definitions, observations, claims, lemmas, and Algorithm 1 in Section 2
(plus the polynomial-time special cases in Sections 1.1 and 3) of Mahapatra, Narayanan,
Narayanaswamy, and Ramamoorthi (`arXiv:2110.02830`, `main.tex:211-215, 380-613, 641`).

## Main definitions

* `Papers.arxiv_2110_02830.IsConflicting`, `Papers.arxiv_2110_02830.HasThreeGametes`,
  `Papers.arxiv_2110_02830.conflictGraph`: conflicting characters and the conflict graph `CG(R)`
  (`main.tex:414-457`).
* `Papers.arxiv_2110_02830.superset`, `Papers.arxiv_2110_02830.supernode`,
  `Papers.arxiv_2110_02830.constructSupersets`: supersets, supernodes, and Algorithm 1
  (`subroutine:superSets`, `main.tex:489-528`).

## Main results

* `Papers.arxiv_2110_02830.lca_min_hammingDist`, `Papers.arxiv_2110_02830.lca_unique`,
  `Papers.arxiv_2110_02830.optCostFrom_eq_dist_add_optCostFrom_lca`,
  `Papers.arxiv_2110_02830.obs_lca`: LCA optimality (`obs:lca`, `main.tex:395-407`).
* `Papers.arxiv_2110_02830.claim_conflictGraphCondition`,
  `Papers.arxiv_2110_02830.isConflicting_iff_hasThreeGametes`: 3-gamete / 4-gamete conflict
  criterion (`lemma:conflictGraphCondition`, `main.tex:418-448, 561`).
* `Papers.arxiv_2110_02830.exists_arborescence_good_on_indep`: laminar perfect-phylogeny
  arborescence on any conflict-free character set `I` extended to `R`.
* `Papers.arxiv_2110_02830.lemma_vc_cg_relation_forward`,
  `Papers.arxiv_2110_02830.lemma_vc_cg_relation_backward`: bad characters vs. vertex covers
  of `CG(R)` (`lemma:vc-cg-relation`, `main.tex:460-487`).
* `Papers.arxiv_2110_02830.lemma_optCost`: `max (|R| - 1) m ≤ COST(OPT)` (`lemma:optCost`,
  `main.tex:563-573`).
* `Papers.arxiv_2110_02830.obs_param_char_penalty`,
  `Papers.arxiv_2110_02830.obs_param_char_level1_counterexample`,
  `Papers.arxiv_2110_02830.obs_param_char_level1_repaired`: Observation `obs:param-char`
  (`main.tex:589-592`), including the verified boundary counterexample and sharp repair for the
  level-1 node count.
* `Papers.arxiv_2110_02830.lemma_q_opt_ge_mvc`: `|MVC| ≤ q_opt` (`lemma:q-optAndMVC`,
  `main.tex:596-612`).
* `Papers.arxiv_2110_02830.specialCase1_optCost`,
  `Papers.arxiv_2110_02830.specialCase2_optCost`,
  `Papers.arxiv_2110_02830.level1_optCost`: exact characterizations of the polynomial-time
  special cases (`main.tex:211-215, 586, 641`).
-/

public section

namespace Papers.arxiv_2110_02830

/-! ### Least Common Ancestor (`LCA`, `main.tex:395-407`) -/

/-- `lca S` minimizes Hamming distance to every `t ∈ S` among all common ancestors of `S`
(`main.tex:399`). -/
theorem lca_min_hammingDist {m : ℕ} {S : Finset (QVertex m)} {t t_a : QVertex m}
    (ht : t ∈ S) (ha : ∀ s ∈ S, IsAncestor t_a s) :
    hammingDist (lca S) t ≤ hammingDist t_a t := by
  have h1 : IsAncestor t_a (lca S) := isAncestor_lca_of_forall ha
  have h2 : IsAncestor (lca S) t := lca_isAncestor ht
  have h3 : IsAncestor t_a t := isAncestor_trans h1 h2
  rw [hammingDist_eq_level_sub_of_isAncestor h2, hammingDist_eq_level_sub_of_isAncestor h3]
  have := level_le_of_isAncestor h1
  omega

/-- For non-empty `S`, `lca S` is the unique common ancestor minimizing Hamming distance to every
terminal in `S` (`main.tex:395-401`). -/
theorem lca_unique {m : ℕ} {S : Finset (QVertex m)} (hS : S.Nonempty) {t' : QVertex m}
    (ht'_anc : ∀ s ∈ S, IsAncestor t' s)
    (hmin : ∀ t ∈ S, ∀ t_a : QVertex m, (∀ s ∈ S, IsAncestor t_a s) →
      hammingDist t' t ≤ hammingDist t_a t) :
    t' = lca S := by
  obtain ⟨t, ht⟩ := hS
  have h1 : IsAncestor t' (lca S) := isAncestor_lca_of_forall ht'_anc
  have h2 : IsAncestor (lca S) t := lca_isAncestor ht
  have h3 : IsAncestor t' t := isAncestor_trans h1 h2
  have hd := hmin t ht (lca S) (fun s hs ↦ lca_isAncestor hs)
  rw [hammingDist_eq_level_sub_of_isAncestor h3, hammingDist_eq_level_sub_of_isAncestor h2] at hd
  have hle1 := level_le_of_isAncestor h1
  have hle2 := level_le_of_isAncestor h2
  have heq_lev : level t' = level (lca S) := by omega
  have hsub : (Finset.univ.filter fun c : Fin m ↦ t' c = true) ⊆
      (Finset.univ.filter fun c : Fin m ↦ lca S c = true) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact h1 c hc
  have hset := Finset.eq_of_subset_of_card_le hsub heq_lev.ge
  funext c
  have hmem := Finset.ext_iff.mp hset c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  cases htc : t' c <;> cases hlc : lca S c <;> simp_all

/-- Core projection bound: any Steiner arborescence `T` rooted at `r` spanning non-empty `S`
satisfies `d(r, lca S) + optCostFrom m (lca S) S ≤ T.cost`. -/
theorem dist_lca_add_optCostFrom_le {m : ℕ} {r : QVertex m} {S : Finset (QVertex m)}
    (hS : S.Nonempty) (T : SteinerArborescence m r S) :
    hammingDist r (lca S) + optCostFrom m (lca S) S ≤ T.cost := by
  classical
  let L := lca S
  have hrL : IsAncestor r L := isAncestor_lca_of_forall fun t ht ↦
    T.isAncestor_of_mem_verts (T.terminals_subset ht)
  let E_in := T.edges.filter fun e ↦
    ∃ c : Fin m, L c = true ∧ SteinerArborescence.edgeFlipsBit e c = true
  let E_out := T.edges.filter fun e ↦
    ∃ c : Fin m, L c = false ∧ SteinerArborescence.edgeFlipsBit e c = true
  have hdisj : Disjoint E_in E_out := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨he, c₁, hc₁L, hc₁f⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, c₂, hc₂L, hc₂f⟩ := Finset.mem_filter.mp h2
    obtain ⟨c, _, huniq⟩ := directedHypercube_adj_existsUnique_bit (T.edges_directed e he)
    rw [SteinerArborescence.edgeFlipsBit_eq_true_iff] at hc₁f hc₂f
    have h12 : c₁ = c₂ := (huniq c₁ hc₁f).trans (huniq c₂ hc₂f).symm
    subst h12
    simp [hc₁L] at hc₂L
  have hunion : E_in ∪ E_out = T.edges := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, E_in, E_out]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      obtain ⟨c, ⟨h0, h1⟩, _⟩ := directedHypercube_adj_existsUnique_bit (T.edges_directed e he)
      have hf := SteinerArborescence.edgeFlipsBit_eq_true_iff.mpr ⟨h0, h1⟩
      cases hLc : L c
      · exact Or.inr ⟨he, c, hLc, hf⟩
      · exact Or.inl ⟨he, c, hLc, hf⟩
  have hsum : E_in.card + E_out.card = T.cost := by
    calc E_in.card + E_out.card = (E_in ∪ E_out).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = T.edges.card := by rw [hunion]
      _ = T.cost := rfl
  -- Lower bound `hammingDist r L ≤ E_in.card`: each differing bit `c` flips on some edge in `E_in`.
  have hdist_le : hammingDist r L ≤ E_in.card := by
    obtain ⟨t₀, ht₀⟩ := hS
    have hmem_t₀ : t₀ ∈ T.verts := T.terminals_subset ht₀
    have hreach_t₀ := T.reachable_of_mem_verts hmem_t₀
    have hdiff_sub : ∀ c ∈ Finset.univ.filter (fun c : Fin m ↦ r c ≠ L c),
        ∃ e ∈ E_in, SteinerArborescence.edgeFlipsBit e c = true := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hrc : r c = false := by
        cases h : r c
        · rfl
        · exact absurd (hrL c h).symm (by simpa [h] using hc)
      have hLc : L c = true := by
        cases h : L c
        · exact absurd (hrc.trans h.symm) hc
        · rfl
      have ht₀c : t₀ c = true := lca_isAncestor ht₀ c hLc
      obtain ⟨e, he, _, _⟩ := T.exists_mutationEdge_along_path hreach_t₀ hrc ht₀c
      obtain ⟨heT, he0, he1⟩ := T.mem_mutationEdges_iff.mp he
      have hf : SteinerArborescence.edgeFlipsBit e c = true :=
        SteinerArborescence.edgeFlipsBit_eq_true_iff.mpr ⟨he0, he1⟩
      exact ⟨e, Finset.mem_filter.mpr ⟨heT, c, hLc, hf⟩, hf⟩
    rw [hammingDist]
    let f : Fin m → QVertex m × QVertex m := fun c ↦
      if h : c ∈ Finset.univ.filter (fun c : Fin m ↦ r c ≠ L c) then
        Classical.choose (hdiff_sub c h)
      else (r, r)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro c hc
      have hc' : c ∈ Finset.univ.filter (fun c : Fin m ↦ r c ≠ L c) := Finset.mem_coe.mp hc
      change f c ∈ E_in
      dsimp only [f]
      rw [dite_eq_left hc']
      exact (Classical.choose_spec (hdiff_sub c hc')).1
    · intro c₁ hc₁ c₂ hc₂ heq
      have hc₁' : c₁ ∈ Finset.univ.filter (fun c : Fin m ↦ r c ≠ L c) := Finset.mem_coe.mp hc₁
      have hc₂' : c₂ ∈ Finset.univ.filter (fun c : Fin m ↦ r c ≠ L c) := Finset.mem_coe.mp hc₂
      let e₁ := Classical.choose (hdiff_sub c₁ hc₁')
      let e₂ := Classical.choose (hdiff_sub c₂ hc₂')
      have h1 : e₁ ∈ E_in ∧ SteinerArborescence.edgeFlipsBit e₁ c₁ = true :=
        Classical.choose_spec (hdiff_sub c₁ hc₁')
      have h2 : e₂ ∈ E_in ∧ SteinerArborescence.edgeFlipsBit e₂ c₂ = true :=
        Classical.choose_spec (hdiff_sub c₂ hc₂')
      have heq' : e₁ = e₂ := by
        dsimp only [f] at heq
        rw [dite_eq_left hc₁', dite_eq_left hc₂'] at heq
        exact heq
      have heT : e₁ ∈ T.edges := (Finset.mem_filter.mp h1.1).1
      obtain ⟨c, _, huniq⟩ := directedHypercube_adj_existsUnique_bit (T.edges_directed e₁ heT)
      have hf1 := SteinerArborescence.edgeFlipsBit_eq_true_iff.mp h1.2
      have hf2 := SteinerArborescence.edgeFlipsBit_eq_true_iff.mp (heq' ▸ h2.2)
      exact (huniq c₁ hf1).trans (huniq c₂ hf2).symm
  -- Upper bound `optCostFrom m L S ≤ E_out.card`: project `T` via `v ↦ bitOr v L`.
  let E' : Finset (QVertex m × QVertex m) := E_out.image fun e ↦ (bitOr e.1 L, bitOr e.2 L)
  have hE'_dir : ∀ e' ∈ E', (directedHypercube m).Adj e'.1 e'.2 := by
    intro e' he'
    obtain ⟨e, heOut, rfl⟩ := Finset.mem_image.mp he'
    obtain ⟨heT, c, hLc, hfc⟩ := Finset.mem_filter.mp heOut
    obtain ⟨c', hc'0, hc'upd⟩ := directedHypercube_adj_iff_exists_update.mp (T.edges_directed e heT)
    obtain ⟨c₀, _, huniq⟩ := directedHypercube_adj_existsUnique_bit (T.edges_directed e heT)
    rw [SteinerArborescence.edgeFlipsBit_eq_true_iff] at hfc
    have hcc' : c = c' := (huniq c hfc).trans (huniq c' ⟨hc'0, by simp [hc'upd]⟩).symm
    subst hcc'
    refine directedHypercube_adj_iff_exists_update.mpr ⟨c, by simp [hfc.1, hLc], ?_⟩
    funext j
    by_cases hjc : j = c
    · subst hjc; simp [hc'upd]
    · simp [hc'upd, Function.update_of_ne hjc]
  have hE'_reach : ∀ t ∈ S, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E') L t := by
    have hmap : ∀ {v : QVertex m},
        Relation.ReflTransGen (fun x y ↦ (x, y) ∈ T.edges) r v →
        Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E') (bitOr r L) (bitOr v L) := by
      intro v hv
      induction hv with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y _ hxy ih =>
        obtain ⟨c, hc0, hcupd⟩ :=
          directedHypercube_adj_iff_exists_update.mp (T.edges_directed (x, y) hxy)
        dsimp only at hc0 hcupd
        cases hLc : L c
        · have hmem : (x, y) ∈ E_out := Finset.mem_filter.mpr
            ⟨hxy, c, hLc, SteinerArborescence.edgeFlipsBit_eq_true_iff.mpr
              ⟨hc0, by simp [hcupd]⟩⟩
          exact Relation.ReflTransGen.tail ih (Finset.mem_image.mpr ⟨(x, y), hmem, rfl⟩)
        · have heq : bitOr x L = bitOr y L := by
            funext j
            by_cases hjc : j = c
            · subst hjc; simp [hLc]
            · simp [hcupd, hjc]
          rwa [← heq]
    have hbitOr_r : bitOr r L = L := by
      funext c
      cases hrc : r c
      · simp [hrc]
      · simp [hrc, hrL c hrc]
    intro t ht
    have hbitOr_t : bitOr t L = t := by
      funext c
      cases hLc : L c
      · simp [hLc]
      · simp [hLc, lca_isAncestor ht c hLc]
    have hr := hmap (T.reachable_of_mem_verts (T.terminals_subset ht))
    rwa [hbitOr_r, hbitOr_t] at hr
  obtain ⟨T', hT'_sub, _⟩ := exists_arborescence_of_arcs E' hE'_dir hE'_reach
  have hopt_le : optCostFrom m L S ≤ E_out.card :=
    (optCostFrom_le T').trans ((Finset.card_le_card hT'_sub).trans Finset.card_image_le)
  dsimp only [L] at hdist_le hopt_le
  omega

/-- Exact shift formula: for any common ancestor `r` of non-empty `S`,
`optCostFrom m r S = d(r, lca S) + optCostFrom m (lca S) S`. -/
theorem optCostFrom_eq_dist_add_optCostFrom_lca {m : ℕ} {r : QVertex m} {S : Finset (QVertex m)}
    (hS : S.Nonempty) (hr : ∀ t ∈ S, IsAncestor r t) :
    optCostFrom m r S = hammingDist r (lca S) + optCostFrom m (lca S) S := by
  obtain ⟨T₁, hT₁⟩ := exists_opt_arborescence_from hr
  have hge := hT₁ ▸ dist_lca_add_optCostFrom_le hS T₁
  obtain ⟨T_L, hT_L⟩ := exists_opt_arborescence_from (r := lca S) (R := S)
    (fun t ht ↦ lca_isAncestor ht)
  have hrL : IsAncestor r (lca S) := isAncestor_lca_of_forall hr
  let E_path : Finset (QVertex m × QVertex m) :=
    (pathArcs (osePath r (lca S) (Equiv.refl (Fin m)))).toFinset
  let E := E_path ∪ T_L.edges
  have hE_dir : ∀ e ∈ E, (directedHypercube m).Adj e.1 e.2 := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact osePath_arcs_directed r (lca S) (Equiv.refl (Fin m)) e (List.mem_toFinset.mp h1)
    · exact T_L.edges_directed e h2
  have hE_reach : ∀ t ∈ S, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) r t := by
    intro t ht
    have h1 : Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) r (lca S) :=
      osePath_reachable hrL (Equiv.refl (Fin m)) fun e he ↦
        Finset.mem_union_left _ (List.mem_toFinset.mpr he)
    have h2 : Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) (lca S) t :=
      Relation.ReflTransGen.mono (fun x y hxy ↦ Finset.mem_union_right _ hxy) (lca S) t
        (T_L.reachable_of_mem_verts (T_L.terminals_subset ht))
    exact h1.trans h2
  obtain ⟨T₂, hT₂_sub, _⟩ := exists_arborescence_of_arcs E hE_dir hE_reach
  have hle : optCostFrom m r S ≤ hammingDist r (lca S) + optCostFrom m (lca S) S := by
    calc optCostFrom m r S ≤ T₂.cost := optCostFrom_le T₂
      _ ≤ E.card := Finset.card_le_card hT₂_sub
      _ ≤ E_path.card + T_L.edges.card := Finset.card_union_le _ _
      _ ≤ (pathArcs (osePath r (lca S) (Equiv.refl (Fin m)))).length + optCostFrom m (lca S) S := by
        have hTL_e : T_L.edges.card = optCostFrom m (lca S) S := hT_L
        rw [← hTL_e]
        exact Nat.add_le_add_right (List.toFinset_card_le _) _
      _ = hammingDist r (lca S) + optCostFrom m (lca S) S := by
        rw [osePath_arcs_length hrL]
  omega

/-- **Observation (`obs:lca`, `main.tex:404-407`)**: `lca S` is the root of any valid optimal
Steiner arborescence spanning a non-empty terminal set `S`. -/
theorem obs_lca {m : ℕ} {S : Finset (QVertex m)} (hS : S.Nonempty) {r : QVertex m}
    (T : SteinerArborescence m r S)
    (hopt : ∀ (r' : QVertex m) (T' : SteinerArborescence m r' S), T.cost ≤ T'.cost) :
    r = lca S := by
  obtain ⟨T_L, hT_L⟩ := exists_opt_arborescence_from (r := lca S) (R := S)
    (fun t ht ↦ lca_isAncestor ht)
  have h1 := dist_lca_add_optCostFrom_le hS T
  have h2 : T.cost ≤ optCostFrom m (lca S) S := hT_L ▸ hopt (lca S) T_L
  have hdist0 : hammingDist r (lca S) = 0 := by omega
  exact hammingDist_eq_zero.mp hdist0

/-! ### Conflicting Characters, 3-Gamete Test, and Conflict Graphs (`main.tex:409-487`) -/

/-- Two characters `u, v ∈ [m]` are *conflicting* on `R` if they cannot both be good in any valid
Steiner arborescence rooted at `0^m` spanning `R` (`main.tex:414-416`). -/
def IsConflicting {m : ℕ} (R : Finset (QVertex m)) (u v : Fin m) : Prop :=
  ¬ ∃ T : SteinerArborescence m (zeroVertex m) R, u ∈ T.goodChars ∧ v ∈ T.goodChars

/-- The 3-gamete condition `{01, 10, 11}` for characters `u, v` on `R` (`main.tex:418-421`). -/
@[expose] def HasThreeGametes {m : ℕ} (R : Finset (QVertex m)) (u v : Fin m) : Prop :=
  (∃ t ∈ R, t u = false ∧ t v = true) ∧
  (∃ t ∈ R, t u = true ∧ t v = false) ∧
  (∃ t ∈ R, t u = true ∧ t v = true)

instance instDecidableHasThreeGametes {m : ℕ} (R : Finset (QVertex m)) (u v : Fin m) :
    Decidable (HasThreeGametes R u v) := by
  unfold HasThreeGametes
  infer_instance

/-- **Claim (`lemma:conflictGraphCondition`, `main.tex:418-447`)**: If a pair of characters `u, v`
appears in all three combinations `{01, 10, 11}` in `R`, then `u` and `v` are conflicting. -/
theorem claim_conflictGraphCondition {m : ℕ} {R : Finset (QVertex m)} {u v : Fin m}
    (h : HasThreeGametes R u v) : IsConflicting R u v := by
  rintro ⟨T, hu_good, hv_good⟩
  obtain ⟨⟨t01, ht01, ht01u, ht01v⟩, ⟨t10, ht10, ht10u, ht10v⟩, ⟨t11, ht11, ht11u, ht11v⟩⟩ := h
  have hmu : T.mutationCount u = 1 := T.mem_goodChars_iff.mp hu_good
  have hmv : T.mutationCount v = 1 := T.mem_goodChars_iff.mp hv_good
  obtain ⟨eu, heu_eq⟩ := Finset.card_eq_one.mp hmu
  obtain ⟨ev, hev_eq⟩ := Finset.card_eq_one.mp hmv
  have hreach11 := T.reachable_of_mem_verts (T.terminals_subset ht11)
  obtain ⟨eu', heu', _, heu'11⟩ :=
    T.exists_mutationEdge_along_path hreach11 (zeroVertex_apply u) ht11u
  obtain ⟨ev', hev', _, hev'11⟩ :=
    T.exists_mutationEdge_along_path hreach11 (zeroVertex_apply v) ht11v
  have heu_is : eu' = eu := Finset.mem_singleton.mp (heu_eq ▸ heu')
  have hev_is : ev' = ev := Finset.mem_singleton.mp (hev_eq ▸ hev')
  rw [heu_is] at heu' heu'11
  rw [hev_is] at hev' hev'11
  have heu_mem : eu ∈ T.mutationEdges u := heu_eq ▸ Finset.mem_singleton_self eu
  have hev_mem : ev ∈ T.mutationEdges v := hev_eq ▸ Finset.mem_singleton_self ev
  have heu_bit : eu.2 u = true := (T.mem_mutationEdges_iff.mp heu_mem).2.2
  have hev_bit : ev.2 v = true := (T.mem_mutationEdges_iff.mp hev_mem).2.2
  rcases T.reachable_total_of_common_descendant heu'11 hev'11 with huv | hvu
  · -- `eu.2` reaches `ev.2`, so every vertex reaching from `ev.2` has bit `u = 1`
    have hreach01 := T.reachable_of_mem_verts (T.terminals_subset ht01)
    obtain ⟨ev0, hev0, _, hev0_01⟩ :=
      T.exists_mutationEdge_along_path hreach01 (zeroVertex_apply v) ht01v
    have hev0_eq : ev0 = ev := Finset.mem_singleton.mp (hev_eq ▸ hev0)
    rw [hev0_eq] at hev0_01
    have hanc : IsAncestor eu.2 t01 := T.isAncestor_of_reachable (huv.trans hev0_01)
    exact Bool.noConfusion ((hanc u heu_bit).symm.trans ht01u)
  · -- `ev.2` reaches `eu.2`, so every vertex reaching from `eu.2` has bit `v = 1`
    have hreach10 := T.reachable_of_mem_verts (T.terminals_subset ht10)
    obtain ⟨eu0, heu0, _, heu0_10⟩ :=
      T.exists_mutationEdge_along_path hreach10 (zeroVertex_apply u) ht10u
    have heu0_eq : eu0 = eu := Finset.mem_singleton.mp (heu_eq ▸ heu0)
    rw [heu0_eq] at heu0_10
    have hanc : IsAncestor ev.2 t10 := T.isAncestor_of_reachable (hvu.trans heu0_10)
    exact Bool.noConfusion ((hanc v hev_bit).symm.trans ht10v)

/-- The subset of terminals in `R` having `1` at character `c`. -/
@[expose] def charSupport {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) : Finset (QVertex m) :=
  R.filter fun t ↦ t c = true

/-- Strict total ordering on characters by decreasing support size, breaking ties by index. -/
private def charLt {m : ℕ} (R : Finset (QVertex m)) (c₁ c₂ : Fin m) : Prop :=
  (charSupport R c₂).card < (charSupport R c₁).card ∨
    ((charSupport R c₁).card = (charSupport R c₂).card ∧ c₁.val < c₂.val)

private instance instDecidableCharLt {m : ℕ} (R : Finset (QVertex m)) :
    DecidableRel (charLt R) := fun c₁ c₂ ↦ by
  unfold charLt; infer_instance

private theorem charLt_irrefl {m : ℕ} (R : Finset (QVertex m)) (c : Fin m) :
    ¬ charLt R c c := by
  unfold charLt; omega

private theorem charLt_trans {m : ℕ} (R : Finset (QVertex m)) {a b c : Fin m}
    (hab : charLt R a b) (hbc : charLt R b c) : charLt R a c := by
  unfold charLt at *
  omega

private theorem charLt_total {m : ℕ} (R : Finset (QVertex m)) {a b : Fin m} (hne : a ≠ b) :
    charLt R a b ∨ charLt R b a := by
  unfold charLt
  have hval : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
  omega

/-- Projection of a vertex onto a character subset `I` (zeroing out coordinates outside `I`). -/
@[expose] def projOnChars {m : ℕ} (I : Finset (Fin m)) (t : QVertex m) : QVertex m :=
  fun j ↦ if j ∈ I then t j else false

/-- Laminar perfect-phylogeny construction extended to `R`: if `I : Finset (Fin m)` has no
3-gamete conflicts on `R`, there exists a valid Steiner arborescence `T` rooted at `0^m` spanning
`R` such that:
1. every character `c ∈ I` mutates at most once (and exactly once if `(charSupport R c).Nonempty`),
2. `T.cost ≤ |{c ∈ I | ∃ t ∈ R, t c = true}| + ∑ t ∈ R, d(projOnChars I t, t)`. -/
theorem exists_arborescence_good_on_indep {m : ℕ} (R : Finset (QVertex m)) (I : Finset (Fin m))
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ HasThreeGametes R u v) :
    ∃ T : SteinerArborescence m (zeroVertex m) R,
      (∀ c ∈ I, T.mutationCount c ≤ 1) ∧
      (∀ c ∈ I, (charSupport R c).Nonempty → c ∈ T.goodChars) ∧
      T.cost ≤ (I.filter fun c ↦ (charSupport R c).Nonempty).card +
        ∑ t ∈ R, hammingDist (projOnChars I t) t := by
  classical
  let actI := I.filter fun c ↦ (charSupport R c).Nonempty
  let parentNode : Fin m → QVertex m := fun c j ↦
    decide (j ∈ I ∧ charLt R j c ∧ charSupport R c ⊆ charSupport R j)
  let edgeOf : Fin m → QVertex m × QVertex m := fun c ↦
    (parentNode c, Function.update (parentNode c) c true)
  let E_I : Finset (QVertex m × QVertex m) := actI.image edgeOf
  let E_ext : Finset (QVertex m × QVertex m) :=
    R.biUnion fun t ↦ (pathArcs (osePath (projOnChars I t) t (Equiv.refl (Fin m)))).toFinset
  let E := E_I ∪ E_ext
  have hedgeOf_dir : ∀ c ∈ actI, (directedHypercube m).Adj (edgeOf c).1 (edgeOf c).2 := by
    intro c _
    refine directedHypercube_adj_iff_exists_update.mpr ⟨c, ?_, rfl⟩
    simp [edgeOf, parentNode, charLt_irrefl]
  have hE_dir : ∀ e ∈ E, (directedHypercube m).Adj e.1 e.2 := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h1
      exact hedgeOf_dir c hc
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp h2
      exact osePath_arcs_directed _ _ _ e (List.mem_toFinset.mp ht)
  -- Reachability of `projOnChars I t` from `0^m` via `E_I`.
  have hreach_proj : ∀ t ∈ R,
      Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E_I) (zeroVertex m) (projOnChars I t) := by
    intro t ht
    let S_t : Finset (Fin m) := I.filter fun c ↦ t c = true
    let r_le : Fin m → Fin m → Prop := fun a b ↦ a = b ∨ charLt R a b
    have hr_trans : IsTrans (Fin m) r_le := ⟨fun a b c h1 h2 ↦ by
      rcases h1 with rfl | h1
      · exact h2
      · rcases h2 with rfl | h2
        · exact Or.inr h1
        · exact Or.inr (charLt_trans R h1 h2)⟩
    have hr_antisymm : Std.Antisymm r_le := ⟨fun a b h1 h2 ↦ by
      rcases h1 with rfl | h1
      · rfl
      · rcases h2 with rfl | h2
        · rfl
        · exact absurd (charLt_trans R h1 h2) (charLt_irrefl R a)⟩
    have hr_total : Std.Total r_le := ⟨fun a b ↦ by
      by_cases hab : a = b
      · exact Or.inl (Or.inl hab)
      · rcases charLt_total R hab with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)⟩
    let sorted : List (Fin m) := S_t.sort r_le
    have hsorted_nd : sorted.Nodup := S_t.sort_nodup r_le
    have hsorted_pair : sorted.Pairwise r_le := S_t.pairwise_sort r_le
    have hsorted_mem : ∀ c : Fin m, c ∈ sorted ↔ c ∈ S_t := fun c ↦ S_t.mem_sort r_le
    -- Laminar prefix lemma: for `c ∈ S_t`, `j ∈ S_t` with `charLt R j c` iff
    -- `j ∈ I ∧ charLt R j c ∧ charSupport R c ⊆ charSupport R j`.
    have hlaminar : ∀ c ∈ S_t, ∀ j : Fin m,
        (j ∈ S_t ∧ charLt R j c) ↔
          (j ∈ I ∧ charLt R j c ∧ charSupport R c ⊆ charSupport R j) := by
      intro c hc j
      have hcI : c ∈ I := (Finset.mem_filter.mp hc).1
      have htc : t c = true := (Finset.mem_filter.mp hc).2
      constructor
      · rintro ⟨hjS, hjlt⟩
        have hjI : j ∈ I := (Finset.mem_filter.mp hjS).1
        have htj : t j = true := (Finset.mem_filter.mp hjS).2
        refine ⟨hjI, hjlt, ?_⟩
        by_contra hnsub
        rw [Finset.not_subset] at hnsub
        obtain ⟨t01, ht01c, ht01nj⟩ := hnsub
        have ht01R : t01 ∈ R := (Finset.mem_filter.mp ht01c).1
        have ht01_c : t01 c = true := (Finset.mem_filter.mp ht01c).2
        have ht01_j : t01 j = false := by
          cases h : t01 j
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨ht01R, h⟩) ht01nj
        -- Now `(j, c)` has `01` at `t01` and `11` at `t`. Since `card(supp c) ≤ card(supp j)` and
        -- `t01 ∈ supp c \ supp j`, there must be `t10 ∈ supp j \ supp c`.
        have hcard_le : (charSupport R c).card ≤ (charSupport R j).card := by
          rcases hjlt with hlt | ⟨heq, _⟩ <;> omega
        have hnot_sub_jc : ¬ charSupport R j ⊆ charSupport R c := by
          intro hsub_jc
          have hssub : charSupport R j ⊂ charSupport R c :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hsub_jc, fun heq ↦ ht01nj (heq ▸ ht01c)⟩
          exact absurd (Finset.card_lt_card hssub) (by omega)
        rw [Finset.not_subset] at hnot_sub_jc
        obtain ⟨t10, ht10j, ht10nc⟩ := hnot_sub_jc
        have ht10R : t10 ∈ R := (Finset.mem_filter.mp ht10j).1
        have ht10_j : t10 j = true := (Finset.mem_filter.mp ht10j).2
        have ht10_c : t10 c = false := by
          cases h : t10 c
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨ht10R, h⟩) ht10nc
        exact hind j hjI c hcI ⟨⟨t01, ht01R, ht01_j, ht01_c⟩,
          ⟨t10, ht10R, ht10_j, ht10_c⟩, ⟨t, ht, htj, htc⟩⟩
      · rintro ⟨hjI, hjlt, hsub⟩
        have ht_in_c : t ∈ charSupport R c := Finset.mem_filter.mpr ⟨ht, htc⟩
        have ht_in_j : t ∈ charSupport R j := hsub ht_in_c
        exact ⟨Finset.mem_filter.mpr ⟨hjI, (Finset.mem_filter.mp ht_in_j).2⟩, hjlt⟩
    -- Walk along prefixes of `sorted`.
    have hprefix : ∀ k : ℕ, k ≤ sorted.length →
        Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E_I) (zeroVertex m)
          (fun j ↦ decide (j ∈ sorted.take k)) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hzero : (fun j : Fin m ↦ decide (j ∈ sorted.take 0)) = zeroVertex m := by
          funext j; simp
        rw [hzero]
      | succ k ih =>
        intro hk
        have ih' := ih (Nat.le_of_succ_le hk)
        let c := sorted[k]'(Nat.lt_of_succ_le hk)
        have hc_mem : c ∈ sorted := List.getElem_mem _
        have hc_S : c ∈ S_t := (hsorted_mem c).mp hc_mem
        have hc_act : c ∈ actI := Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hc_S).1,
            ⟨t, Finset.mem_filter.mpr ⟨ht, (Finset.mem_filter.mp hc_S).2⟩⟩⟩
        have hprev : (fun j ↦ decide (j ∈ sorted.take k)) = parentNode c := by
          funext j
          simp only [parentNode, decide_eq_decide]
          rw [← hlaminar c hc_S j]
          constructor
          · intro hj_take
            obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hj_take
            rw [List.length_take, Nat.min_eq_left (Nat.le_of_succ_le hk)] at hi_lt
            have hget : (sorted.take k)[i]'(by simp; omega) = sorted[i]'(by omega) :=
              List.getElem_take
            rw [hget]
            have hrel := List.pairwise_iff_getElem.mp hsorted_pair i k (by omega) (by omega) hi_lt
            have hne : sorted[i]'(by omega) ≠ sorted[k]'(Nat.lt_of_succ_le hk) :=
              fun heq ↦ by
                have := (List.nodup_iff_injective_getElem.mp hsorted_nd) (a₁ := ⟨i, by omega⟩)
                  (a₂ := ⟨k, Nat.lt_of_succ_le hk⟩) heq
                simp only [Fin.mk.injEq] at this
                omega
            exact ⟨(hsorted_mem _).mp (List.getElem_mem _), hrel.resolve_left hne⟩
          · rintro ⟨hj_S, hj_lt⟩
            obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp ((hsorted_mem j).mpr hj_S)
            have hik : i < k := by
              by_contra hge
              push Not at hge
              rcases Nat.eq_or_lt_of_le hge with rfl | hki
              · exact charLt_irrefl R _ hj_lt
              · have hrel := List.pairwise_iff_getElem.mp hsorted_pair k i (by omega) hi_lt hki
                rcases hrel with heq | hlt'
                · dsimp only [c] at hj_lt; rw [heq] at hj_lt; exact charLt_irrefl R _ hj_lt
                · exact charLt_irrefl R _ (charLt_trans R hj_lt hlt')
            refine List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, ?_⟩
            exact List.getElem_take
        have hnext : (fun j ↦ decide (j ∈ sorted.take (k + 1))) =
            Function.update (parentNode c) c true := by
          rw [← hprev]
          funext j
          have htake : sorted.take (k + 1) = sorted.take k ++ [c] :=
            List.take_succ_eq_append_getElem (Nat.lt_of_succ_le hk)
          by_cases hjc : j = c
          · subst hjc; simp [htake]
          · simp [htake, hjc]
        rw [hnext]
        have hedge : (parentNode c, Function.update (parentNode c) c true) ∈ E_I :=
          Finset.mem_image.mpr ⟨c, hc_act, rfl⟩
        rw [hprev] at ih'
        exact Relation.ReflTransGen.tail ih' hedge
    have hfull : (fun j ↦ decide (j ∈ sorted.take sorted.length)) = projOnChars I t := by
      funext j
      rw [List.take_length, projOnChars]
      by_cases hjI : j ∈ I
      · cases htj : t j <;> simp [hsorted_mem, S_t, hjI, htj]
      · simp [hsorted_mem, S_t, hjI]
    have hp := hprefix sorted.length le_rfl
    rwa [hfull] at hp
  have hE_reach : ∀ t ∈ R, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) (zeroVertex m) t := by
    intro t ht
    have h1 : Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) (zeroVertex m) (projOnChars I t) :=
      Relation.ReflTransGen.mono (fun x y hxy ↦ Finset.mem_union_left _ hxy)
        (zeroVertex m) (projOnChars I t) (hreach_proj t ht)
    have hanc : IsAncestor (projOnChars I t) t := by
      intro c hc
      simp only [projOnChars] at hc
      split_ifs at hc
      exact hc
    have h2 : Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) (projOnChars I t) t :=
      osePath_reachable hanc (Equiv.refl (Fin m)) fun e he ↦
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, ht, List.mem_toFinset.mpr he⟩)
    exact h1.trans h2
  obtain ⟨T, hT_sub, _⟩ := exists_arborescence_of_arcs E hE_dir hE_reach
  -- Show no edge in `E_ext` flips any bit `c ∈ I`.
  have hExt_no_flip : ∀ e ∈ E_ext, ∀ c ∈ I, SteinerArborescence.edgeFlipsBit e c = false := by
    intro e he c hcI
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp he
    exact osePath_no_flip_of_eq (by simp [projOnChars, hcI]) (Equiv.refl (Fin m)) e
      (List.mem_toFinset.mp ht)
  have hmut_le : ∀ c ∈ I, T.mutationCount c ≤ 1 := by
    intro c hcI
    have hsub_mut : T.mutationEdges c ⊆ {edgeOf c} := by
      intro e he
      obtain ⟨heT, he0, he1⟩ := T.mem_mutationEdges_iff.mp he
      have hflip : SteinerArborescence.edgeFlipsBit e c = true :=
        SteinerArborescence.edgeFlipsBit_eq_true_iff.mpr ⟨he0, he1⟩
      rcases Finset.mem_union.mp (hT_sub heT) with h1 | h2
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h1
        have hdc : d = c := by
          obtain ⟨c₀, _, huniq⟩ := directedHypercube_adj_existsUnique_bit (hedgeOf_dir d hd)
          exact (huniq d ⟨by simp [edgeOf, parentNode, charLt_irrefl], by simp [edgeOf]⟩).trans
            (huniq c ⟨he0, he1⟩).symm
        subst hdc
        exact Finset.mem_singleton_self _
      · exact absurd (hExt_no_flip e h2 c hcI) (by simp [hflip])
    exact (Finset.card_le_card hsub_mut).trans (by simp)
  have hmut_good : ∀ c ∈ I, (charSupport R c).Nonempty → c ∈ T.goodChars := by
    intro c hcI ⟨t, ht⟩
    have htR : t ∈ R := (Finset.mem_filter.mp ht).1
    have htc : t c = true := (Finset.mem_filter.mp ht).2
    obtain ⟨e, he, _, _⟩ := T.exists_mutationEdge_along_path
      (T.reachable_of_mem_verts (T.terminals_subset htR)) (zeroVertex_apply c) htc
    have hge1 : 1 ≤ T.mutationCount c := Finset.card_pos.mpr ⟨e, he⟩
    have hle1 := hmut_le c hcI
    exact T.mem_goodChars_iff.mpr (by omega)
  have hcost : T.cost ≤ actI.card + ∑ t ∈ R, hammingDist (projOnChars I t) t := by
    calc T.cost ≤ E.card := Finset.card_le_card hT_sub
      _ ≤ E_I.card + E_ext.card := Finset.card_union_le _ _
      _ ≤ actI.card + ∑ t ∈ R,
            ((pathArcs (osePath (projOnChars I t) t (Equiv.refl (Fin m)))).toFinset).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_biUnion_le
      _ ≤ actI.card + ∑ t ∈ R,
            (pathArcs (osePath (projOnChars I t) t (Equiv.refl (Fin m)))).length :=
        Nat.add_le_add_left (Finset.sum_le_sum fun t _ ↦ List.toFinset_card_le _) _
      _ = actI.card + ∑ t ∈ R, hammingDist (projOnChars I t) t := by
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ osePath_arcs_length ?_ (Equiv.refl (Fin m))
        intro c hc
        simp only [projOnChars] at hc
        split_ifs at hc
        exact hc
  exact ⟨T, hmut_le, hmut_good, hcost⟩

/-- **4-Gamete Test (`main.tex:448, 561`)**: Under Assumption 1, two characters `u, v ∈ [m]` are
conflicting if and only if they are distinct and exhibit all three combinations `{01, 10, 11}`
in `R`. -/
theorem isConflicting_iff_hasThreeGametes {m : ℕ} {R : Finset (QVertex m)}
    (hA : HasAssumption1 R) {u v : Fin m} :
    IsConflicting R u v ↔ u ≠ v ∧ HasThreeGametes R u v := by
  have hA' := hasAssumption1_iff.mp hA
  constructor
  · intro hconf
    have huv : u ≠ v := by
      intro heq
      subst heq
      obtain ⟨T, _, hgood, _⟩ := exists_arborescence_good_on_indep R {u} (by
        intro a ha b hb h3
        rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at h3
        obtain ⟨⟨t, _, h0, h1⟩, _, _⟩ := h3
        exact Bool.noConfusion (h0.symm.trans h1))
      obtain ⟨_, t₂, ht₂, ht₂u⟩ := hA' u
      have hgu : u ∈ T.goodChars :=
        hgood u (Finset.mem_singleton_self u) ⟨t₂, Finset.mem_filter.mpr ⟨ht₂, ht₂u⟩⟩
      exact hconf ⟨T, hgu, hgu⟩
    refine ⟨huv, ?_⟩
    by_contra hno3
    have hind : ∀ a ∈ ({u, v} : Finset (Fin m)), ∀ b ∈ ({u, v} : Finset (Fin m)),
        ¬ HasThreeGametes R a b := by
      intro a ha b hb h3
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · obtain ⟨⟨t, _, h0, h1⟩, _, _⟩ := h3; exact Bool.noConfusion (h0.symm.trans h1)
      · exact hno3 h3
      · exact hno3 ⟨by obtain ⟨t, ht, h1, h2⟩ := h3.2.1; exact ⟨t, ht, h2, h1⟩,
          by obtain ⟨t, ht, h1, h2⟩ := h3.1; exact ⟨t, ht, h2, h1⟩,
          by obtain ⟨t, ht, h1, h2⟩ := h3.2.2; exact ⟨t, ht, h2, h1⟩⟩
      · obtain ⟨⟨t, _, h0, h1⟩, _, _⟩ := h3; exact Bool.noConfusion (h0.symm.trans h1)
    obtain ⟨T, _, hgood, _⟩ := exists_arborescence_good_on_indep R {u, v} hind
    obtain ⟨_, tu, htu, htu1⟩ := hA' u
    obtain ⟨_, tv, htv, htv1⟩ := hA' v
    exact hconf ⟨T, hgood u (by simp) ⟨tu, Finset.mem_filter.mpr ⟨htu, htu1⟩⟩,
      hgood v (by simp) ⟨tv, Finset.mem_filter.mpr ⟨htv, htv1⟩⟩⟩
  · rintro ⟨_, h3⟩
    exact claim_conflictGraphCondition h3

/-- The **Conflict Graph** `CG(R)` (`main.tex:450-457`): an undirected simple graph on `[m]`
joining distinct conflicting characters. -/
def conflictGraph {m : ℕ} (R : Finset (QVertex m)) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ IsConflicting R u v
  symm := ⟨fun _ _ ⟨hne, hconf⟩ ↦ ⟨hne.symm, fun ⟨T, hv, hu⟩ ↦ hconf ⟨T, hu, hv⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Under Assumption 1, adjacency in `conflictGraph R` is decidably given by the 3-gamete test. -/
theorem conflictGraph_adj_iff {m : ℕ} {R : Finset (QVertex m)} (hA : HasAssumption1 R)
    {u v : Fin m} :
    (conflictGraph R).Adj u v ↔ u ≠ v ∧ HasThreeGametes R u v := by
  simp only [conflictGraph, isConflicting_iff_hasThreeGametes hA]
  tauto

/-- **Lemma (`lemma:vc-cg-relation`, part 1, `main.tex:460-469`)**: The set of bad characters of
any valid Steiner arborescence on `R` forms a vertex cover of the conflict graph `CG(R)`. -/
theorem lemma_vc_cg_relation_forward {m : ℕ} {R : Finset (QVertex m)}
    (T : SteinerArborescence m (zeroVertex m) R) :
    (conflictGraph R).IsVertexCover (T.badChars : Set (Fin m)) := by
  intro u v huv
  by_contra hnot
  push Not at hnot
  simp only [Finset.mem_coe, SteinerArborescence.mem_badChars_iff, not_not] at hnot
  exact huv.2 ⟨T, T.mem_goodChars_iff.mpr hnot.1, T.mem_goodChars_iff.mpr hnot.2⟩

/-- **Lemma (`lemma:vc-cg-relation`, part 2, `main.tex:460-487`)**: Under Assumption 1, every
minimal vertex cover `VC` of `CG(R)` equals the set of bad characters `BAD(T)` of some valid
Steiner arborescence `T` on `R`. -/
theorem lemma_vc_cg_relation_backward {m : ℕ} {R : Finset (QVertex m)}
    (hA : HasAssumption1 R) {VC : Finset (Fin m)}
    (hVC : (conflictGraph R).IsVertexCover (VC : Set (Fin m)))
    (hmin : ∀ VC' : Finset (Fin m), VC' ⊂ VC →
      ¬ (conflictGraph R).IsVertexCover (VC' : Set (Fin m))) :
    ∃ T : SteinerArborescence m (zeroVertex m) R, T.badChars = VC := by
  let I : Finset (Fin m) := Finset.univ \ VC
  have hind : ∀ u ∈ I, ∀ v ∈ I, ¬ HasThreeGametes R u v := by
    intro u hu v hv h3
    have huVC : u ∉ VC := (Finset.mem_sdiff.mp hu).2
    have hvVC : v ∉ VC := (Finset.mem_sdiff.mp hv).2
    have huv : u ≠ v := by
      intro heq; subst heq
      obtain ⟨⟨t, _, h0, h1⟩, _, _⟩ := h3
      exact Bool.noConfusion (h0.symm.trans h1)
    have hadj : (conflictGraph R).Adj u v := (conflictGraph_adj_iff hA).mpr ⟨huv, h3⟩
    rcases hVC hadj with h1 | h2
    · exact huVC h1
    · exact hvVC h2
  obtain ⟨T, _, hgood, _⟩ := exists_arborescence_good_on_indep R I hind
  have hA' := hasAssumption1_iff.mp hA
  refine ⟨T, ?_⟩
  ext u
  constructor
  · intro hu_bad
    by_contra hu_not_VC
    have huI : u ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not_VC⟩
    obtain ⟨_, t₂, ht₂, ht₂u⟩ := hA' u
    have hgu := hgood u huI ⟨t₂, Finset.mem_filter.mpr ⟨ht₂, ht₂u⟩⟩
    exact (T.mem_badChars_iff.mp hu_bad) (T.mem_goodChars_iff.mp hgu)
  · intro hu_VC
    have hssub : VC.erase u ⊂ VC := Finset.erase_ssubset hu_VC
    have hnotcov := hmin (VC.erase u) hssub
    have hex : ∃ v : Fin m, (conflictGraph R).Adj u v ∧ v ∉ VC := by
      by_contra hno
      push Not at hno
      apply hnotcov
      intro a b hab
      rcases hVC hab with ha | hb
      · by_cases hau : a = u
        · subst hau
          have hbVC : b ∈ VC := hno b hab
          have hbu : b ≠ a := hab.1.symm
          exact Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbu, hbVC⟩))
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hau, ha⟩))
      · by_cases hbu : b = u
        · subst hbu
          have haVC : a ∈ VC := hno a hab.symm
          have hau : a ≠ b := hab.1
          exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hau, haVC⟩))
        · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbu, hb⟩))
    obtain ⟨v, huv, hv_not_VC⟩ := hex
    have hvI : v ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not_VC⟩
    obtain ⟨_, tv, htv, htv1⟩ := hA' v
    have hgv : v ∈ T.goodChars := hgood v hvI ⟨tv, Finset.mem_filter.mpr ⟨htv, htv1⟩⟩
    rw [T.mem_badChars_iff]
    intro hu1
    exact huv.2 ⟨T, T.mem_goodChars_iff.mpr hu1, hgv⟩

/-! ### Supersets, Supernodes, and Algorithm 1 (`main.tex:489-528`) -/

/-- A character assignment on a subset of characters `C¹ ⊆ [m]`, represented as a list of
`(character, bit)` pairs (`main.tex:491`). -/
abbrev CharAssignment (m : ℕ) : Type := Finset (Fin m × Bool)

/-- The **Superset** `SUPER^C` of terminals in `R` matching every `(c, b) ∈ C`
(`main.tex:492-496`). -/
@[expose] def superset {m : ℕ} (R : Finset (QVertex m)) (C : CharAssignment m) :
    Finset (QVertex m) :=
  R.filter fun t ↦ ∀ p ∈ C, t p.1 = p.2

/-- The **Supernode** `SN^C` of a functional character assignment `C`: equals `b` if `(c, b) ∈ C`
and `false` otherwise (`main.tex:499-507`). -/
@[expose] def supernode {m : ℕ} (C : CharAssignment m) : QVertex m :=
  fun c ↦ decide ((c, true) ∈ C)

/-- Restriction assignment `{(c, t[c]) | c ∈ C¹}` for a terminal `t` and character set `C¹`. -/
@[expose] def terminalAssignment {m : ℕ} (C₁ : Finset (Fin m)) (t : QVertex m) :
    CharAssignment m :=
  C₁.image fun c ↦ (c, t c)

/-- **Algorithm 1 (`subroutine:superSets`, `main.tex:512-528`)**: Partition `R` into pairs
`(SN^C, SUPER^C)` induced by a character subset `C¹ ⊆ [m]`. -/
@[expose] def constructSupersets {m : ℕ} (R : Finset (QVertex m)) (C₁ : Finset (Fin m)) :
    Finset (QVertex m × Finset (QVertex m)) :=
  (R.image (terminalAssignment C₁)).image fun C ↦ (supernode C, superset R C)

/-- `supernode (terminalAssignment C₁ t)` coincides with `projOnChars C₁ t`. -/
theorem supernode_terminalAssignment {m : ℕ} (C₁ : Finset (Fin m)) (t : QVertex m) :
    supernode (terminalAssignment C₁ t) = projOnChars C₁ t := by
  funext c
  simp only [supernode, terminalAssignment, projOnChars, Finset.mem_image]
  by_cases hc : c ∈ C₁
  · cases htc : t c <;> simp [hc, htc]
  · simp [hc]

/-- Correctness of Algorithm 1 (`subroutine:superSets`): the supersets returned by
`constructSupersets R C₁` are non-empty, pairwise disjoint, and partition `R`, and each supernode
is an ancestor of every terminal in its superset. -/
theorem constructSupersets_spec {m : ℕ} (R : Finset (QVertex m)) (C₁ : Finset (Fin m)) :
    (∀ p ∈ constructSupersets R C₁, p.2.Nonempty ∧ ∀ t ∈ p.2, IsAncestor p.1 t) ∧
    ((constructSupersets R C₁).biUnion Prod.snd = R) ∧
    (∀ p₁ ∈ constructSupersets R C₁, ∀ p₂ ∈ constructSupersets R C₁,
      p₁ ≠ p₂ → Disjoint p₁.2 p₂.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨⟨t₀, Finset.mem_filter.mpr ⟨ht₀, ?_⟩⟩, ?_⟩
    · intro q hq
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
      rfl
    · intro t ht c hc
      rw [supernode_terminalAssignment] at hc
      simp only [projOnChars] at hc
      split_ifs at hc with hcC
      have hmem : (c, t₀ c) ∈ terminalAssignment C₁ t₀ :=
        Finset.mem_image.mpr ⟨c, hcC, rfl⟩
      exact ((Finset.mem_filter.mp ht).2 (c, t₀ c) hmem).trans hc
  · ext t
    simp only [Finset.mem_biUnion, constructSupersets, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨C, _, rfl⟩, htC⟩
      exact (Finset.mem_filter.mp htC).1
    · intro htR
      refine ⟨(supernode (terminalAssignment C₁ t), superset R (terminalAssignment C₁ t)),
        ⟨terminalAssignment C₁ t, ⟨t, htR, rfl⟩, rfl⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨htR, fun q hq ↦ ?_⟩
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
      rfl
  · intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hp₂
    obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hC'
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    apply hne
    have heqA : terminalAssignment C₁ t₁ = terminalAssignment C₁ t₂ := by
      have hsame : ∀ c ∈ C₁, t₁ c = t₂ c := by
        intro c hc
        have h1 := (Finset.mem_filter.mp ht₁).2 (c, t₁ c) (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
        have h2 := (Finset.mem_filter.mp ht₂).2 (c, t₂ c) (Finset.mem_image.mpr ⟨c, hc, rfl⟩)
        exact h1.symm.trans h2
      ext q
      simp only [terminalAssignment, Finset.mem_image]
      constructor <;> (rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, by simp [hsame c hc]⟩)
    rw [heqA]

/-! ### Assumption 1 Reduction, Cost Lower Bounds, and Observation `obs:param-char` -/

/-- Under Assumption 1, every character `c : Fin m` mutates at least once in any valid Steiner
arborescence rooted at `0^m` spanning `R`. -/
theorem one_le_mutationCount_of_assumption1 {m : ℕ} {R : Finset (QVertex m)}
    (hA : HasAssumption1 R) (T : SteinerArborescence m (zeroVertex m) R) (c : Fin m) :
    1 ≤ T.mutationCount c := by
  obtain ⟨_, t₂, ht₂, ht₂c⟩ := hasAssumption1_iff.mp hA c
  obtain ⟨e, he, _, _⟩ := T.exists_mutationEdge_along_path
    (T.reachable_of_mem_verts (T.terminals_subset ht₂)) (zeroVertex_apply c) ht₂c
  exact Finset.card_pos.mpr ⟨e, he⟩

/-- **Lemma (`lemma:optCost`, `main.tex:563-573`)**: Under Assumption 1, the optimal cost of a
Steiner arborescence on `⟨m, R⟩` is at least `max (|R| - 1) m`. -/
theorem lemma_optCost {m : ℕ} {R : Finset (QVertex m)} (hA : HasAssumption1 R) :
    max (R.card - 1) m ≤ optCost m R := by
  obtain ⟨T, hT⟩ := exists_opt_arborescence m R
  rw [← hT]
  refine max_le ?_ ?_
  · have h1 := T.cost_eq_verts_card_sub_one
    have h2 : R.card ≤ T.verts.card := Finset.card_le_card T.terminals_subset
    omega
  · calc m = ∑ _c : Fin m, (1 : ℕ) := by simp
      _ ≤ ∑ c : Fin m, T.mutationCount c :=
        Finset.sum_le_sum fun c _ ↦ one_le_mutationCount_of_assumption1 hA T c
      _ = T.cost := T.sum_mutationCount_eq_cost

/-- **Observation (`obs:param-char`, penalty part, `main.tex:589-592`)**: Under Assumption 1, for
any valid Steiner arborescence `T` on `⟨m, R⟩`, its penalty `COST(T) - m` is at least `|BAD(T)|`
(and `m + |BAD(T)| ≤ COST(T)`). -/
theorem obs_param_char_penalty {m : ℕ} {R : Finset (QVertex m)} (hA : HasAssumption1 R)
    (T : SteinerArborescence m (zeroVertex m) R) :
    T.badChars.card ≤ T.cost - m := by
  have hge : m + T.badChars.card ≤ T.cost := by
    have hsum := T.sum_mutationCount_eq_cost
    have hsplit : ∑ c : Fin m, T.mutationCount c =
        (∑ c ∈ T.goodChars, T.mutationCount c) + (∑ c ∈ T.badChars, T.mutationCount c) := by
      have hunion : T.goodChars ∪ T.badChars = Finset.univ := by
        ext c; simp [T.mem_goodChars_iff, T.mem_badChars_iff, em]
      have hdisj : Disjoint T.goodChars T.badChars := by
        rw [Finset.disjoint_left]
        intro c h1 h2
        exact (T.mem_badChars_iff.mp h2) (T.mem_goodChars_iff.mp h1)
      rw [← Finset.sum_union hdisj, hunion]
    have hgood : ∑ c ∈ T.goodChars, T.mutationCount c = T.goodChars.card := by
      rw [Finset.sum_congr rfl fun c hc ↦ T.mem_goodChars_iff.mp hc]
      simp
    have hbad : 2 * T.badChars.card ≤ ∑ c ∈ T.badChars, T.mutationCount c := by
      calc 2 * T.badChars.card = ∑ _c ∈ T.badChars, (2 : ℕ) := by simp [mul_comm]
        _ ≤ ∑ c ∈ T.badChars, T.mutationCount c := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          have h1 := one_le_mutationCount_of_assumption1 hA T c
          have hne := T.mem_badChars_iff.mp hc
          omega
    have htot := T.card_goodChars_add_badChars
    omega
  omega

/-- **Formalization Note 1 (counterexample to level-1 claim of `obs:param-char`, `main.tex:591`)**:
Even under all standing assumptions (`m = 2 ≥ 2`, `0^m ∈ R`, `R \ {0^m} ≠ ∅`, `HasAssumption1 R`),
the instance `R = {00, 10, 11}` admits a valid (and optimal) Steiner arborescence having only `1`
node at level `1`, refuting the literal claim that every valid Steiner arborescence has at least
`2` nodes at level `1`. -/
theorem obs_param_char_level1_counterexample :
    ∃ (m : ℕ) (R : Finset (QVertex m)) (T : SteinerArborescence m (zeroVertex m) R),
      2 ≤ m ∧ zeroVertex m ∈ R ∧ (R.erase (zeroVertex m)).Nonempty ∧ HasAssumption1 R ∧
      T.cost = optCost m R ∧ (T.verts.filter fun v ↦ level v = 1).card = 1 := by
  let v00 : QVertex 2 := zeroVertex 2
  let v10 : QVertex 2 := unitVertex 2 0
  let v11 : QVertex 2 := fun _ ↦ true
  let R : Finset (QVertex 2) := {v00, v10, v11}
  have hA : HasAssumption1 R := hasAssumption1_iff.mpr fun c ↦ by
    fin_cases c
    · exact ⟨⟨v00, by simp [R, v00], rfl⟩, ⟨v10, by simp [R, v10], rfl⟩⟩
    · exact ⟨⟨v00, by simp [R, v00], rfl⟩, ⟨v11, by simp [R, v11], rfl⟩⟩
  let E : Finset (QVertex 2 × QVertex 2) := {(v00, v10), (v10, v11)}
  have hdir : ∀ e ∈ E, (directedHypercube 2).Adj e.1 e.2 := by
    intro e he
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact adj_zero_unitVertex 0
    · refine directedHypercube_adj_iff_exists_update.mpr ⟨1, by decide, ?_⟩
      funext j; fin_cases j <;> rfl
  have hreach : ∀ t ∈ R, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) v00 t := by
    intro t ht
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by simp [E])
    · exact Relation.ReflTransGen.tail
        (Relation.ReflTransGen.single (b := v10) (by simp [E])) (by simp [E])
  obtain ⟨T, hTsub, hTreach⟩ := exists_arborescence_of_arcs E hdir hreach
  have hV_sub : T.verts ⊆ R := by
    intro v hv
    have hr := hTreach v hv
    rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨u, _, huv⟩
    · simp [R]
    · simp only [E, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
      rcases huv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [R]
  have hV_eq : T.verts = R := Finset.Subset.antisymm hV_sub T.terminals_subset
  have hcost_le : T.cost ≤ 2 := (Finset.card_le_card hTsub).trans Finset.card_le_two
  have hopt_ge : 2 ≤ optCost 2 R := (le_max_right _ _).trans (lemma_optCost hA)
  have hcost_opt : T.cost = optCost 2 R := by
    have := optCost_le T
    omega
  have hlev1 : (T.verts.filter fun v ↦ level v = 1) = {v10} := by
    rw [hV_eq]
    ext v
    simp only [R, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    have h0 : level v00 = 0 := level_zero 2
    have h1 : level v10 = 1 := level_unitVertex 0
    have h2 : level v11 = 2 := by decide
    constructor
    · rintro ⟨rfl | rfl | rfl, hl⟩
      · exact absurd (h0.symm.trans hl) (by decide)
      · rfl
      · exact absurd (h2.symm.trans hl) (by decide)
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), h1⟩
  refine ⟨2, R, T, le_rfl, by simp [R, v00], ⟨v10, ?_⟩, hA, hcost_opt, ?_⟩
  · refine Finset.mem_erase.mpr ⟨?_, by simp [R]⟩
    intro heq
    have := congrFun heq 0
    simp [v10] at this
  · rw [hlev1, Finset.card_singleton]

/-- **Sharp repair of `obs:param-char` (level-1 node count, `main.tex:591`)**: If `R \ {0^m}` is
non-empty and no single character is `1` on every non-root terminal (i.e. `lca (R \ {0^m}) = 0^m`),
then every valid Steiner arborescence on `R` has at least `2` nodes at level `1`. -/
theorem obs_param_char_level1_repaired {m : ℕ} {R : Finset (QVertex m)}
    (hne : (R.erase (zeroVertex m)).Nonempty)
    (hno_common : ∀ c : Fin m, ∃ t ∈ R.erase (zeroVertex m), t c = false)
    (T : SteinerArborescence m (zeroVertex m) R) :
    2 ≤ (T.verts.filter fun v ↦ level v = 1).card := by
  -- Every non-root terminal in `R \ {0^m}` reaches from `0^m` via a level-1 vertex in `T.verts`.
  have hex_lev1 : ∀ t ∈ R.erase (zeroVertex m),
      ∃ u ∈ T.verts.filter (fun v ↦ level v = 1), IsAncestor u t := by
    intro t ht
    have htR : t ∈ R := (Finset.mem_erase.mp ht).2
    have htne : t ≠ zeroVertex m := (Finset.mem_erase.mp ht).1
    have hr := T.reachable_of_mem_verts (T.terminals_subset htR)
    rcases Relation.ReflTransGen.cases_head hr with hEq | ⟨u, h0u, hut⟩
    · exact absurd hEq.symm htne
    · have huV : u ∈ T.verts := (T.edges_mem_verts (zeroVertex m, u) h0u).2
      have hlev : level u = 1 := by
        have := level_eq_add_one_of_adj (T.edges_directed (zeroVertex m, u) h0u)
        rw [level_zero] at this
        exact this
      exact ⟨u, Finset.mem_filter.mpr ⟨huV, hlev⟩, T.isAncestor_of_reachable hut⟩
  obtain ⟨t₁, ht₁⟩ := hne
  obtain ⟨u₁, hu₁, _⟩ := hex_lev1 t₁ ht₁
  have hlev_u₁ : level u₁ = 1 := (Finset.mem_filter.mp hu₁).2
  obtain ⟨c, hc_eq⟩ : ∃ c : Fin m, u₁ = unitVertex m c := by
    have hcard : (Finset.univ.filter fun j : Fin m ↦ u₁ j = true).card = 1 := hlev_u₁
    obtain ⟨c, hset⟩ := Finset.card_eq_one.mp hcard
    refine ⟨c, ?_⟩
    funext j
    have hmem := Finset.ext_iff.mp hset j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hmem
    by_cases hjc : j = c
    · subst hjc; simp [hmem.mpr rfl]
    · cases hj : u₁ j
      · simp [hjc]
      · exact absurd (hmem.mp hj) hjc
  obtain ⟨t₂, ht₂, ht₂c⟩ := hno_common c
  obtain ⟨u₂, hu₂, hu₂_anc⟩ := hex_lev1 t₂ ht₂
  have hne_u : u₁ ≠ u₂ := by
    intro heq
    subst heq
    have hu₁c : u₁ c = true := by rw [hc_eq]; simp
    exact Bool.noConfusion ((hu₂_anc c hu₁c).symm.trans ht₂c)
  have hpair : ({u₁, u₂} : Finset (QVertex m)) ⊆ T.verts.filter (fun v ↦ level v = 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({u₁, u₂} : Finset (QVertex m)).card := (Finset.card_pair hne_u).symm
    _ ≤ (T.verts.filter fun v ↦ level v = 1).card := Finset.card_le_card hpair

/-- **Lemma (`lemma:q-optAndMVC`, `main.tex:596-612`)**: Under Assumption 1, the optimal penalty
`q_opt = COST(OPT) - m` is at least the minimum vertex cover size of `CG(R)`. -/
theorem lemma_q_opt_ge_mvc {m : ℕ} {R : Finset (QVertex m)} (hA : HasAssumption1 R) :
    (conflictGraph R).vertexCoverNum ≤ (optPenalty m R : ℕ∞) := by
  obtain ⟨T, hT⟩ := exists_opt_arborescence m R
  have hvc : (conflictGraph R).IsVertexCover (T.badChars : Set (Fin m)) :=
    lemma_vc_cg_relation_forward T
  have hpen : T.badChars.card ≤ optPenalty m R := by
    rw [optPenalty_eq_sub, ← hT]
    exact obs_param_char_penalty hA T
  have hnum : (conflictGraph R).vertexCoverNum ≤ (T.badChars.card : ℕ∞) := by
    have := SimpleGraph.IsVertexCover.vertexCoverNum_le hvc
    simpa [Set.encard_coe_eq_coe_finsetCard] using this
  exact hnum.trans (Nat.cast_le.mpr hpen)

/-! ### Assumption 1 Coordinate Reduction (`main.tex:533-558`) -/

/-- Active coordinates of `R`: bits taking both `0` and `1` across `R`. -/
@[expose] def activeChars {m : ℕ} (R : Finset (QVertex m)) : Finset (Fin m) :=
  Finset.univ.filter fun c ↦ (∃ t₁ ∈ R, t₁ c = false) ∧ (∃ t₂ ∈ R, t₂ c = true)

theorem mem_activeChars_iff {m : ℕ} {R : Finset (QVertex m)} {c : Fin m} :
    c ∈ activeChars R ↔ (∃ t₁ ∈ R, t₁ c = false) ∧ (∃ t₂ ∈ R, t₂ c = true) := by
  simp [activeChars]

/-- Coordinates constantly `1` across all terminals of `R`. -/
@[expose] def constOneChars {m : ℕ} (R : Finset (QVertex m)) : Finset (Fin m) :=
  Finset.univ.filter fun c ↦ ∀ t ∈ R, t c = true

theorem mem_constOneChars_iff {m : ℕ} {R : Finset (QVertex m)} {c : Fin m} :
    c ∈ constOneChars R ↔ ∀ t ∈ R, t c = true := by
  simp [constOneChars]

/-- Restriction of a vertex `t : QVertex m` to a coordinate subset `A ⊆ Fin m`, indexed by
`Fin A.card` via `A.orderEmbOfFin rfl`. -/
@[expose] def restrictVertex {m : ℕ} (A : Finset (Fin m)) (t : QVertex m) : QVertex A.card :=
  fun i ↦ t (A.orderEmbOfFin rfl i)

theorem restrictVertex_apply {m : ℕ} (A : Finset (Fin m)) (t : QVertex m) (i : Fin A.card) :
    restrictVertex A t i = t (A.orderEmbOfFin rfl i) := rfl

/-- Restricting a terminal set `R` to its active coordinates yields an instance satisfying
Assumption 1 (`main.tex:552-557`). -/
theorem hasAssumption1_restrict_active {m : ℕ} (R : Finset (QVertex m)) :
    HasAssumption1 (R.image (restrictVertex (activeChars R))) := by
  refine hasAssumption1_iff.mpr fun i ↦ ?_
  have hi : (activeChars R).orderEmbOfFin rfl i ∈ activeChars R :=
    Finset.orderEmbOfFin_mem (activeChars R) rfl i
  obtain ⟨⟨t₁, ht₁, h0⟩, ⟨t₂, ht₂, h1⟩⟩ := (Finset.mem_filter.mp hi).2
  exact ⟨⟨restrictVertex (activeChars R) t₁, Finset.mem_image_of_mem _ ht₁, h0⟩,
    ⟨restrictVertex (activeChars R) t₂, Finset.mem_image_of_mem _ ht₂, h1⟩⟩

/-- **Coordinate Reduction (`main.tex:533-557`)**: Removing constant-0 and constant-1 coordinates
reduces `optCost m R` by exactly `|constOneChars R|` when `R` is non-empty. -/
theorem optCost_eq_constOne_add_active {m : ℕ} {R : Finset (QVertex m)} (hR : R.Nonempty) :
    optCost m R = (constOneChars R).card + optCost (activeChars R).card
      (R.image (restrictVertex (activeChars R))) := by
  classical
  -- First shift from `0^m` to `lca R`; `level (lca R) = (constOneChars R).card`.
  rw [optCost_eq_optCostFrom,
    optCostFrom_eq_dist_add_optCostFrom_lca hR (fun _ _ ↦ isAncestor_zero _)]
  have hdist : hammingDist (zeroVertex m) (lca R) = (constOneChars R).card := by
    rw [hammingDist, constOneChars]
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zeroVertex_apply, ne_eq,
      Bool.false_eq, Bool.not_eq_false, lca_apply_eq_true]
  rw [hdist]
  congr 1
  -- Bijection between `optCostFrom m (lca R) R` and `optCost A.card (R.image (restrictVertex A))`.
  let A := activeChars R
  let L := lca R
  let R' := R.image (restrictVertex A)
  -- Helper: lift a vertex `w : QVertex A.card` back to `QVertex m` above `L`.
  let lift : QVertex A.card → QVertex m := fun w c ↦
    if hc : c ∈ A then w ((A.orderIsoOfFin rfl).symm ⟨c, hc⟩) else L c
  have hlift_zero : lift (zeroVertex A.card) = L := by
    funext c
    simp only [lift]
    split_ifs with hc
    · have h0 : L c = false := by
        obtain ⟨⟨t₁, ht₁, ht₁0⟩, _⟩ := (Finset.mem_filter.mp hc).2
        exact lca_apply_eq_false.mpr ⟨t₁, ht₁, ht₁0⟩
      simp [h0]
    · rfl
  have hlift_restrict : ∀ t ∈ R, lift (restrictVertex A t) = t := by
    intro t ht
    funext c
    simp only [lift, restrictVertex]
    split_ifs with hc
    · have heq : (A.orderEmbOfFin rfl) ((A.orderIsoOfFin rfl).symm ⟨c, hc⟩) = c := by
        have := (A.orderIsoOfFin rfl).apply_symm_apply ⟨c, hc⟩
        exact congrArg Subtype.val this
      rw [heq]
    · -- `c ∉ activeChars R`, so `c` is constant on `R`, hence `L c = t c`.
      cases htc : t c
      · exact lca_apply_eq_false.mpr ⟨t, ht, htc⟩
      · have hall : ∀ s ∈ R, s c = true := by
          intro s hs
          by_contra hsf
          have hs0 : s c = false := by cases h : s c <;> simp_all
          exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨s, hs, hs0⟩, ⟨t, ht, htc⟩⟩)
        exact lca_apply_eq_true.mpr hall
  -- Direction 1: `optCostFrom m L R ≤ optCost A.card R'`.
  obtain ⟨T', hT'⟩ := exists_opt_arborescence A.card R'
  let E_lift : Finset (QVertex m × QVertex m) := T'.edges.image fun e ↦ (lift e.1, lift e.2)
  have hElift_dir : ∀ e ∈ E_lift, (directedHypercube m).Adj e.1 e.2 := by
    intro e he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨i, hui, hv_eq⟩ := directedHypercube_adj_iff_exists_update.mp (T'.edges_directed _ huv)
    dsimp only at hui hv_eq
    subst hv_eq
    let c := A.orderEmbOfFin rfl i
    have hcA : c ∈ A := Finset.orderEmbOfFin_mem A rfl i
    have hsymm : (A.orderIsoOfFin rfl).symm ⟨c, hcA⟩ = i :=
      (A.orderIsoOfFin rfl).symm_apply_apply i
    refine directedHypercube_adj_iff_exists_update.mpr ⟨c, by simp [lift, hcA, hsymm, hui], ?_⟩
    funext j
    by_cases hjc : j = c
    · subst hjc; simp [lift, hcA, hsymm]
    · simp only [Function.update_of_ne hjc, lift]
      split_ifs with hjA
      · have hne : (A.orderIsoOfFin rfl).symm ⟨j, hjA⟩ ≠ i := by
          intro heq
          apply hjc
          have := congrArg (fun x ↦ (A.orderIsoOfFin rfl x).val) heq
          simpa [c] using this
        simp [Function.update_of_ne hne]
      · rfl
  have hElift_reach : ∀ t ∈ R, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E_lift) L t := by
    have hmap : ∀ {v : QVertex A.card},
        Relation.ReflTransGen (fun x y ↦ (x, y) ∈ T'.edges) (zeroVertex A.card) v →
        Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E_lift) (lift (zeroVertex A.card)) (lift v) := by
      intro v hv
      induction hv with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.tail ih (Finset.mem_image.mpr ⟨_, hstep, rfl⟩)
    intro t ht
    have hr := hmap (T'.reachable_of_mem_verts (T'.terminals_subset (Finset.mem_image_of_mem _ ht)))
    rwa [hlift_zero, hlift_restrict t ht] at hr
  obtain ⟨T_up, hTup_sub, _⟩ := exists_arborescence_of_arcs E_lift hElift_dir hElift_reach
  have hle1 : optCostFrom m L R ≤ optCost A.card R' :=
    (optCostFrom_le T_up).trans ((Finset.card_le_card hTup_sub).trans
      (Finset.card_image_le.trans (le_of_eq hT')))
  -- Direction 2: `optCost A.card R' ≤ optCostFrom m L R`.
  obtain ⟨T, hT⟩ := exists_opt_arborescence_from (r := L) (R := R) (fun t ht ↦ lca_isAncestor ht)
  let E_A := T.edges.filter fun e ↦
    ∃ c ∈ A, SteinerArborescence.edgeFlipsBit e c = true
  let E_proj : Finset (QVertex A.card × QVertex A.card) :=
    E_A.image fun e ↦ (restrictVertex A e.1, restrictVertex A e.2)
  have hEproj_dir : ∀ e ∈ E_proj, (directedHypercube A.card).Adj e.1 e.2 := by
    intro e he
    obtain ⟨⟨u, v⟩, huvA, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨huv, c, hcA, hfc⟩ := Finset.mem_filter.mp huvA
    obtain ⟨c', hc'0, hc'upd⟩ := directedHypercube_adj_iff_exists_update.mp (T.edges_directed _ huv)
    obtain ⟨c₀, _, huniq⟩ := directedHypercube_adj_existsUnique_bit (T.edges_directed _ huv)
    dsimp only at hc'0 hc'upd
    rw [SteinerArborescence.edgeFlipsBit_eq_true_iff] at hfc
    have hcc' : c = c' := (huniq c hfc).trans (huniq c' ⟨hc'0, by simp [hc'upd]⟩).symm
    subst hcc'
    let i := (A.orderIsoOfFin rfl).symm ⟨c, hcA⟩
    have hi_eq : A.orderEmbOfFin rfl i = c := by
      have := (A.orderIsoOfFin rfl).apply_symm_apply ⟨c, hcA⟩
      exact congrArg Subtype.val this
    refine directedHypercube_adj_iff_exists_update.mpr
      ⟨i, by simp [restrictVertex, hi_eq, hc'0], ?_⟩
    funext j
    by_cases hji : j = i
    · subst hji; simp [restrictVertex, hi_eq, hc'upd]
    · have hne : A.orderEmbOfFin rfl j ≠ c := by
        rw [← hi_eq]; exact fun h ↦ hji ((A.orderEmbOfFin rfl).injective h)
      simp [restrictVertex, hc'upd, hji, hne]
  have hres_L : restrictVertex A L = zeroVertex A.card := by
    funext i
    have hiA : A.orderEmbOfFin rfl i ∈ A := Finset.orderEmbOfFin_mem A rfl i
    obtain ⟨⟨t₁, ht₁, h0⟩, _⟩ := (Finset.mem_filter.mp hiA).2
    rw [restrictVertex, zeroVertex_apply]
    exact lca_apply_eq_false.mpr ⟨t₁, ht₁, h0⟩
  have hEproj_reach : ∀ t' ∈ R',
      Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E_proj) (zeroVertex A.card) t' := by
    have hmap : ∀ {v : QVertex m},
        Relation.ReflTransGen (fun x y ↦ (x, y) ∈ T.edges) L v →
        Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E_proj)
          (restrictVertex A L) (restrictVertex A v) := by
      intro v hv
      induction hv with
      | refl => exact Relation.ReflTransGen.refl
      | @tail x y _ hxy ih =>
        obtain ⟨c, hc0, hcupd⟩ :=
          directedHypercube_adj_iff_exists_update.mp (T.edges_directed _ hxy)
        dsimp only at hc0 hcupd
        by_cases hcA : c ∈ A
        · have hmem : (x, y) ∈ E_A := Finset.mem_filter.mpr
            ⟨hxy, c, hcA, SteinerArborescence.edgeFlipsBit_eq_true_iff.mpr
              ⟨hc0, by simp [hcupd]⟩⟩
          exact Relation.ReflTransGen.tail ih (Finset.mem_image.mpr ⟨(x, y), hmem, rfl⟩)
        · have heq : restrictVertex A x = restrictVertex A y := by
            funext i
            have hne : A.orderEmbOfFin rfl i ≠ c :=
              fun h ↦ hcA (h ▸ Finset.orderEmbOfFin_mem A rfl i)
            simp [restrictVertex, hcupd, hne]
          rwa [← heq]
    intro t' ht'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
    have hr := hmap (T.reachable_of_mem_verts (T.terminals_subset ht))
    rwa [hres_L] at hr
  obtain ⟨T_dn, hTdn_sub, _⟩ := exists_arborescence_of_arcs E_proj hEproj_dir hEproj_reach
  have hle2 : optCost A.card R' ≤ optCostFrom m L R :=
    (optCost_le T_dn).trans ((Finset.card_le_card hTdn_sub).trans
      (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (le_of_eq hT))))
  dsimp only [A, L, R'] at hle1 hle2
  omega

/-! ### Polynomial-Time Special Cases (`main.tex:211-215, 586, 641`) -/

/-- **Special Case 1 (`main.tex:213, 586`)**: If `0^m ∈ R` and every non-root terminal `t ∈ R` has
a parent `t₁ ∈ R` with `(t₁, t) ∈ E(Q⃗_m)`, then `COST(OPT) = |R| - 1` (`p_opt = 0`) and an optimal
Steiner arborescence uses only terminal vertices. -/
theorem specialCase1_optCost {m : ℕ} {R : Finset (QVertex m)}
    (h0 : zeroVertex m ∈ R)
    (hpar : ∀ t ∈ R, t ≠ zeroVertex m → ∃ t₁ ∈ R, (directedHypercube m).Adj t₁ t) :
    optCost m R = R.card - 1 ∧ optSteinerNodes m R = 0 := by
  classical
  let E : Finset (QVertex m × QVertex m) :=
    (R.product R).filter fun e ↦ (directedHypercube m).Adj e.1 e.2
  have hdir : ∀ e ∈ E, (directedHypercube m).Adj e.1 e.2 :=
    fun e he ↦ (Finset.mem_filter.mp he).2
  have hreach : ∀ t ∈ R, Relation.ReflTransGen (fun x y ↦ (x, y) ∈ E) (zeroVertex m) t := by
    intro t
    suffices ∀ k : ℕ, ∀ x ∈ R, level x = k →
        Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E) (zeroVertex m) x from
      fun ht ↦ this (level t) t ht rfl
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro x hxR hkx
      by_cases hx0 : x = zeroVertex m
      · subst hx0; exact Relation.ReflTransGen.refl
      · obtain ⟨t₁, ht₁R, hadj⟩ := hpar x hxR hx0
        have hlt : level t₁ < k := hkx ▸ level_lt_of_adj hadj
        have ih' := ih (level t₁) hlt t₁ ht₁R rfl
        have hmem : (t₁, x) ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht₁R, hxR⟩, hadj⟩
        exact Relation.ReflTransGen.tail ih' hmem
  obtain ⟨T, hTsub, hTreach⟩ := exists_arborescence_of_arcs E hdir hreach
  have hV_sub : T.verts ⊆ R := by
    intro v hv
    rcases Relation.ReflTransGen.cases_tail (hTreach v hv) with rfl | ⟨_, _, huv⟩
    · exact h0
    · exact (Finset.mem_product.mp (Finset.mem_filter.mp huv).1).2
  have hV_eq : T.verts = R := Finset.Subset.antisymm hV_sub T.terminals_subset
  have hTcost : T.cost = R.card - 1 := by rw [T.cost_eq_verts_card_sub_one, hV_eq]
  have hge : R.card - 1 ≤ optCost m R := by
    obtain ⟨Topt, hopt⟩ := exists_opt_arborescence m R
    rw [← hopt, Topt.cost_eq_verts_card_sub_one]
    have := Finset.card_le_card Topt.terminals_subset
    omega
  have hle : optCost m R ≤ R.card - 1 := hTcost ▸ optCost_le T
  have heq : optCost m R = R.card - 1 := by omega
  exact ⟨heq, by rw [optSteinerNodes_eq_sub, heq]; omega⟩

/-- **Special Case 2 (`main.tex:214, 586`)**: Under Assumption 1, if the conflict graph `CG(R)`
has no edges, then `COST(OPT) = m` (`q_opt = 0`) and an optimal Steiner arborescence mutates
every character exactly once. -/
theorem specialCase2_optCost {m : ℕ} {R : Finset (QVertex m)}
    (hA : HasAssumption1 R) (hno : ∀ u v : Fin m, ¬ (conflictGraph R).Adj u v) :
    optCost m R = m ∧ optPenalty m R = 0 := by
  have hind : ∀ u ∈ (Finset.univ : Finset (Fin m)), ∀ v ∈ (Finset.univ : Finset (Fin m)),
      ¬ HasThreeGametes R u v := by
    intro u _ v _ h3
    by_cases huv : u = v
    · subst huv
      obtain ⟨⟨t, _, h0, h1⟩, _, _⟩ := h3
      exact Bool.noConfusion (h0.symm.trans h1)
    · exact hno u v ((conflictGraph_adj_iff hA).mpr ⟨huv, h3⟩)
  obtain ⟨T, _, _, hcost⟩ := exists_arborescence_good_on_indep R Finset.univ hind
  have hproj_id : ∀ t ∈ R, projOnChars Finset.univ t = t := by
    intro t _; funext c; simp [projOnChars]
  have hdist0 : ∑ t ∈ R, hammingDist (projOnChars Finset.univ t) t = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [hproj_id t ht, hammingDist_self]
  have hact_le : ((Finset.univ : Finset (Fin m)).filter fun c ↦ (charSupport R c).Nonempty).card ≤
      m := (Finset.card_filter_le _ _).trans (by simp)
  have hle : optCost m R ≤ m := (optCost_le T).trans (by omega)
  have hge : m ≤ optCost m R := (le_max_right _ _).trans (lemma_optCost hA)
  have heq : optCost m R = m := by omega
  exact ⟨heq, by rw [optPenalty_eq_sub, heq]; omega⟩

/-- **Level-1 Special Case (`main.tex:641`)**: If `0^m ∈ R` and all non-root terminals in `R` are
at level `1`, then `COST(OPT) = |R| - 1` (`p_opt = 0`). -/
theorem level1_optCost {m : ℕ} {R : Finset (QVertex m)}
    (h0 : zeroVertex m ∈ R)
    (hlev1 : ∀ t ∈ R, t ≠ zeroVertex m → level t = 1) :
    optCost m R = R.card - 1 ∧ optSteinerNodes m R = 0 := by
  refine specialCase1_optCost h0 fun t ht htne ↦ ⟨zeroVertex m, h0, ?_⟩
  have hl : level t = 1 := hlev1 t ht htne
  refine ⟨?_, by rw [hl, level_zero]⟩
  rw [SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one, ← level_eq_hammingDist_zero]
  exact hl

end Papers.arxiv_2110_02830

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Yang, Xiao-xiao Li, Meng-yuan Jin, Long
   Li, Hua Wang, Xiao-Dong Zhang, "Subtrees and BC-subtrees of maximum degree no more than k in
   trees", arXiv:2110.03307 (v1), https://arxiv.org/abs/2110.03307. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03307.Defs
public import Papers.arxiv_2110_03307.EdgeSplit

import Mathlib.Data.Finset.Card


/-!
# Path Base Cases, Isomorphism Invariance, and Exact-Degree Differences for BC-Subtrees

Path-tree base-case formulas (`\label{equ:bctwoverticeslongformule}`,
`\label{equ:bc2twoverticeslongformule}`), single-vertex vanishing, graph-isomorphism
invariance, and exact-degree count differences for BC-subtrees of maximum degree at most `k`
(`ESandBCsdegk.tex`, `arXiv:2110.03307v1`).

## Main declarations

- `bcGenFunTwoVerts_of_eq_path_even`, `bcGenFunTwoVerts_of_eq_path_odd`
  (`\label{equ:bctwoverticeslongformule}`, `\label{equ:bc2twoverticeslongformule}`, L952–964).
- `bcGenFun_of_subsingleton`, `bcGenFunVert_of_subsingleton`.
- `bcGenFunContaining_congr_iso`, `bcGenFun_congr_iso`, `bcGenFunVert_congr_iso`,
  `bcGenFunTwoVerts_congr_iso`.
- `bcCount_succ_sub`, `bcCountContaining_succ_sub`, `bcGenFun_init_succ_sub`,
  `bcGenFunContaining_init_succ_sub` (L1017).
-/

public section

namespace Papers.arxiv_2110_03307

open SimpleGraph

/-! ### 3. Path Base-Case Formulas (`equ:bctwoverticeslongformule`,
`equ:bc2twoverticeslongformule`) -/

section PathBaseCase

variable {V : Type*} {T : SimpleGraph V} {R : Type*} [CommSemiring R]

private noncomputable def bcHalfTerm [Finite V] {T : SimpleGraph V} (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (H : T.Subgraph) (isEven : V → Prop) : R :=
  bcHalfWeight k fo fe H isEven * ∏ e ∈ edgeFinset H, g e

private lemma bcWeight_eq_add_bcHalfTerm [Finite V] (hT : T.IsTree) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) {H : T.Subgraph} (hH : H.verts.Nonempty)
    (r : V) :
    bcWeight k fo fe g H =
      bcHalfTerm k fo fe g H (fun w ↦ Even (T.dist r w)) +
        bcHalfTerm k fo fe g H (fun w ↦ ¬ Even (T.dist r w)) := by
  rw [bcWeight_eq_of_base hT k fo fe g hH r, add_mul]
  rfl


private lemma two_le_ncard_of_subset [Finite V] {s t : Set V} (hs : s.Nontrivial) (hst : s ⊆ t) :
    2 ≤ t.ncard := by
  have h1 : 1 < s.ncard := Set.one_lt_ncard_iff_nontrivial.mpr hs
  have h2 : s.ncard ≤ t.ncard := Set.ncard_le_ncard hst (Set.toFinite t)
  omega

private lemma card_vertFinset_eq_ncard [Finite V] (H : T.Subgraph) :
    (vertFinset H).card = H.verts.ncard := by
  classical
  have _ : Fintype H.verts := Fintype.ofFinite H.verts
  rw [Set.ncard_eq_toFinset_card' H.verts]
  congr 1
  ext x
  simp [mem_vertFinset]



private theorem bcGenFunTwoVerts_of_eq_path_aux [Finite V] (hT : T.IsTree) {v_i v_j : V}
    (hvij : v_i ≠ v_j) (hpath : ∀ w : V, w ∈ (hT.uniquePath v_i v_j).support) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    let p := hT.uniquePath v_i v_j
    bcGenFunTwoVerts T k fo fe g v_i v_j =
      (∏ r ∈ Finset.range p.length, g s(p.getVert r, p.getVert (r + 1))) *
        (sumPosLe (fo v_i) 1 *
          (if Even p.length then sumPosLe (fo v_j) 1 else sumLe (fe v_j) 1) *
          (∏ r ∈ Finset.Ico 1 p.length,
            if Even r then sumLe (fo (p.getVert r)) 2 else sumLe (fe (p.getVert r)) 2) +
         sumLe (fe v_i) 1 *
          (if Even p.length then sumLe (fe v_j) 1 else sumPosLe (fo v_j) 1) *
          (∏ r ∈ Finset.Ico 1 p.length,
            if Even r then sumLe (fe (p.getVert r)) 2 else sumLe (fo (p.getVert r)) 2)) := by
  classical
  dsimp only
  set p := hT.uniquePath v_i v_j
  have hp : p.IsPath := hT.uniquePath_isPath v_i v_j
  have hl_pos : 1 ≤ p.length := by
    by_contra h0
    have hl0 : p.length = 0 := by omega
    have hvi : p.getVert 0 = v_i := p.getVert_zero
    have hvj : p.getVert p.length = v_j := p.getVert_length
    rw [hl0, hvi] at hvj
    exact hvij hvj
  have hdist : ∀ r ≤ p.length, T.dist v_i (p.getVert r) = r := by
    intro r hr
    have h1 : T.dist v_i (p.getVert r) ≤ (p.take r).length := dist_le (p.take r)
    have h2 : T.dist (p.getVert r) v_j ≤ (p.drop r).length := dist_le (p.drop r)
    rw [Walk.take_length, Nat.min_eq_left hr] at h1
    rw [Walk.drop_length] at h2
    have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support r)
    change T.dist v_i (p.getVert r) + T.dist (p.getVert r) v_j = T.dist v_i v_j at hsum
    rw [← hT.uniquePath_length_eq_dist v_i v_j] at hsum
    change T.dist v_i (p.getVert r) + T.dist (p.getVert r) v_j = p.length at hsum
    omega
  have hsurj : ∀ w : V, ∃ r ≤ p.length, p.getVert r = w := by
    intro w
    obtain ⟨r, hr_eq, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp (hpath w)
    exact ⟨r, hr_le, hr_eq⟩
  have hinj : ∀ r₁ ≤ p.length, ∀ r₂ ≤ p.length, p.getVert r₁ = p.getVert r₂ → r₁ = r₂ :=
    fun r₁ hr₁ r₂ hr₂ heq ↦ hp.getVert_injOn hr₁ hr₂ heq
  have hadj_iff : ∀ r ≤ p.length, ∀ s ≤ p.length,
      T.Adj (p.getVert r) (p.getVert s) ↔ s = r + 1 ∨ r = s + 1 := by
    intro r hr s hs
    constructor
    · intro hadj
      rcases hT.dist_eq_dist_add_one_of_adj v_i hadj with h | h
      · rw [hdist s hs, hdist r hr] at h; exact Or.inr h
      · rw [hdist s hs, hdist r hr] at h; exact Or.inl h
    · rintro (rfl | rfl)
      · exact p.adj_getVert_succ (by omega)
      · exact (p.adj_getVert_succ (by omega)).symm
  have hdeg_vi : subgraphDegree (⊤ : T.Subgraph) v_i = 1 := by
    have hnb : (⊤ : T.Subgraph).neighborSet v_i = {p.getVert 1} := by
      ext w
      simp only [Subgraph.mem_neighborSet, Subgraph.top_adj, Set.mem_singleton_iff]
      obtain ⟨s, hs, rfl⟩ := hsurj w
      have hadj0 : T.Adj v_i (p.getVert s) ↔ T.Adj (p.getVert 0) (p.getVert s) := by
        rw [p.getVert_zero]
      rw [hadj0, hadj_iff 0 (by omega) s hs]
      constructor
      · rintro (h | h)
        · rw [h]
        · omega
      · intro h
        have hs1 : s = 1 := hinj s hs 1 hl_pos h
        exact Or.inl hs1
    rw [subgraphDegree_def, hnb, Set.ncard_singleton]
  have hdeg_vj : subgraphDegree (⊤ : T.Subgraph) v_j = 1 := by
    have hnb : (⊤ : T.Subgraph).neighborSet v_j = {p.getVert (p.length - 1)} := by
      ext w
      simp only [Subgraph.mem_neighborSet, Subgraph.top_adj, Set.mem_singleton_iff]
      obtain ⟨s, hs, rfl⟩ := hsurj w
      have hadjl : T.Adj v_j (p.getVert s) ↔ T.Adj (p.getVert p.length) (p.getVert s) := by
        rw [p.getVert_length]
      rw [hadjl, hadj_iff p.length le_rfl s hs]
      constructor
      · rintro (h | h)
        · omega
        · have hs_eq : s = p.length - 1 := by omega
          rw [hs_eq]
      · intro h
        have hs_eq : s = p.length - 1 := hinj s hs (p.length - 1) (by omega) h
        exact Or.inr (by omega)
    rw [subgraphDegree_def, hnb, Set.ncard_singleton]
  have hdeg_mid : ∀ r ∈ Finset.Ico 1 p.length,
      subgraphDegree (⊤ : T.Subgraph) (p.getVert r) = 2 := by
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hnb : (⊤ : T.Subgraph).neighborSet (p.getVert r) =
        {p.getVert (r - 1), p.getVert (r + 1)} := by
      ext w
      simp only [Subgraph.mem_neighborSet, Subgraph.top_adj, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      obtain ⟨s, hs, rfl⟩ := hsurj w
      rw [hadj_iff r (by omega) s hs]
      constructor
      · rintro (h | h)
        · exact Or.inr (by rw [h])
        · have hs_eq : s = r - 1 := by omega
          exact Or.inl (by rw [hs_eq])
      · rintro (h | h)
        · have hs_eq : s = r - 1 := hinj s hs (r - 1) (by omega) h
          exact Or.inr (by omega)
        · have hs_eq : s = r + 1 := hinj s hs (r + 1) (by omega) h
          exact Or.inl hs_eq
    have hne : p.getVert (r - 1) ≠ p.getVert (r + 1) := fun h ↦ by
      have := hinj (r - 1) (by omega) (r + 1) (by omega) h
      omega
    rw [subgraphDegree_def, hnb, Set.ncard_pair hne]
  have hvert_prod : ∀ f : V → R,
      (∏ w ∈ vertFinset (⊤ : T.Subgraph), f w) =
        f v_i * f v_j * ∏ r ∈ Finset.Ico 1 p.length, f (p.getVert r) := by
    intro f
    have hbij : (∏ w ∈ vertFinset (⊤ : T.Subgraph), f w) =
        ∏ r ∈ Finset.range (p.length + 1), f (p.getVert r) := by
      symm
      refine Finset.prod_bij (fun r _ ↦ p.getVert r) (fun _ _ ↦ by simp [mem_vertFinset])
        (fun r₁ hr₁ r₂ hr₂ heq ↦ hinj r₁ (by simp at hr₁; omega) r₂ (by simp at hr₂; omega) heq)
        (fun w _ ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨r, hr, rfl⟩ := hsurj w
      exact ⟨r, Finset.mem_range.mpr (by omega), rfl⟩
    have hrange : Finset.range (p.length + 1) =
      insert 0 (insert p.length (Finset.Ico 1 p.length)) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0_not : (0 : ℕ) ∉ insert p.length (Finset.Ico 1 p.length) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    have hl_not : p.length ∉ Finset.Ico 1 p.length := by
      simp only [Finset.mem_Ico]
      omega
    rw [hbij, hrange, Finset.prod_insert h0_not, Finset.prod_insert hl_not,
      p.getVert_zero, p.getVert_length, mul_assoc]
  have hedge_prod : (∏ e ∈ edgeFinset (⊤ : T.Subgraph), g e) =
      ∏ r ∈ Finset.range p.length, g s(p.getVert r, p.getVert (r + 1)) := by
    symm
    refine Finset.prod_bij (fun r _ ↦ s(p.getVert r, p.getVert (r + 1)))
      (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_) (fun e he ↦ ?_) (fun _ _ ↦ rfl)
    · rw [mem_edgeFinset, Subgraph.mem_edgeSet, Subgraph.top_adj]
      exact p.adj_getVert_succ (Finset.mem_range.mp hr)
    · rw [Finset.mem_range] at hr₁ hr₂
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hinj r₁ (by omega) r₂ (by omega) h1
      · have e1 := hinj r₁ (by omega) (r₂ + 1) (by omega) h1
        have e2 := hinj (r₁ + 1) (by omega) r₂ (by omega) h2
        omega
    · induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeFinset, Subgraph.mem_edgeSet, Subgraph.top_adj] at he
        obtain ⟨r, hr, rfl⟩ := hsurj a
        obtain ⟨s, hs, rfl⟩ := hsurj b
        rcases (hadj_iff r hr s hs).mp he with rfl | rfl
        · exact ⟨r, Finset.mem_range.mpr (by omega), rfl⟩
        · exact ⟨s, Finset.mem_range.mpr (by omega), Sym2.eq_swap⟩
  have htop_weight : bcWeight k fo fe g (⊤ : T.Subgraph) =
      (∏ r ∈ Finset.range p.length, g s(p.getVert r, p.getVert (r + 1))) *
        (sumPosLe (fo v_i) 1 *
          (if Even p.length then sumPosLe (fo v_j) 1 else sumLe (fe v_j) 1) *
          (∏ r ∈ Finset.Ico 1 p.length,
            if Even r then sumLe (fo (p.getVert r)) 2 else sumLe (fe (p.getVert r)) 2) +
         sumLe (fe v_i) 1 *
          (if Even p.length then sumLe (fe v_j) 1 else sumPosLe (fo v_j) 1) *
          (∏ r ∈ Finset.Ico 1 p.length,
            if Even r then sumLe (fe (p.getVert r)) 2 else sumLe (fo (p.getVert r)) 2)) := by
    have htop_ne : (⊤ : T.Subgraph).verts.Nonempty := ⟨v_i, trivial⟩
    rw [bcWeight_eq_add_bcHalfTerm hT k fo fe g htop_ne v_i]
    simp only [bcHalfTerm]
    rw [← add_mul, mul_comm, hedge_prod]
    congr 1
    have hhalf1 : bcHalfWeight k fo fe (⊤ : T.Subgraph) (fun w ↦ ¬ Even (T.dist v_i w)) =
        sumPosLe (fo v_i) 1 *
          (if Even p.length then sumPosLe (fo v_j) 1 else sumLe (fe v_j) 1) *
          (∏ r ∈ Finset.Ico 1 p.length,
            if Even r then sumLe (fo (p.getVert r)) 2 else sumLe (fe (p.getVert r)) 2) := by
      rw [bcHalfWeight_def, hvert_prod]
      congr 1
      · congr 1
        · rw [hdeg_vi]
          exact bcVertFactor_neg_leaf _ _ _ (by simp)
        · have hdl : T.dist v_i v_j = p.length := by
            simpa [p] using (hT.uniquePath_length_eq_dist v_i v_j).symm
          rw [hdeg_vj]
          by_cases hev : Even p.length
          · simp only [hev, ↓reduceIte]
            exact bcVertFactor_neg_leaf _ _ _ (fun h ↦ h (hdl ▸ hev))
          · simp only [hev, ↓reduceIte]
            exact bcVertFactor_pos _ _ _ _ (fun h ↦ hev (hdl ▸ h))
      · refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hr_le : r ≤ p.length := by rw [Finset.mem_Ico] at hr; omega
        rw [hdeg_mid r hr]
        by_cases hev : Even r
        · simp only [hev, ↓reduceIte]
          exact bcVertFactor_neg_nonleaf _ _ _ (fun h ↦ h ((hdist r hr_le).symm ▸ hev)) (by omega)
        · simp only [hev, ↓reduceIte]
          exact bcVertFactor_pos _ _ _ _ (fun h ↦ hev (hdist r hr_le ▸ h))
    have hhalf2 : bcHalfWeight k fo fe (⊤ : T.Subgraph) (fun w ↦ Even (T.dist v_i w)) =
        sumLe (fe v_i) 1 *
          (if Even p.length then sumLe (fe v_j) 1 else sumPosLe (fo v_j) 1) *
          (∏ r ∈ Finset.Ico 1 p.length,
            if Even r then sumLe (fe (p.getVert r)) 2 else sumLe (fo (p.getVert r)) 2) := by
      rw [bcHalfWeight_def, hvert_prod]
      congr 1
      · congr 1
        · rw [hdeg_vi]
          exact bcVertFactor_pos _ _ _ _ (by simp)
        · have hdl : T.dist v_i v_j = p.length := by
            simpa [p] using (hT.uniquePath_length_eq_dist v_i v_j).symm
          rw [hdeg_vj]
          by_cases hev : Even p.length
          · simp only [hev, ↓reduceIte]
            exact bcVertFactor_pos _ _ _ _ (hdl ▸ hev)
          · simp only [hev, ↓reduceIte]
            exact bcVertFactor_neg_leaf _ _ _ (fun h ↦ hev (hdl ▸ h))
      · refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hr_le : r ≤ p.length := by rw [Finset.mem_Ico] at hr; omega
        rw [hdeg_mid r hr]
        by_cases hev : Even r
        · simp only [hev, ↓reduceIte]
          exact bcVertFactor_pos _ _ _ _ ((hdist r hr_le).symm ▸ hev)
        · simp only [hev, ↓reduceIte]
          exact bcVertFactor_neg_nonleaf _ _ _ (fun h ↦ hev (hdist r hr_le ▸ h)) (by omega)
    rw [hhalf1, hhalf2, add_comm]
  have hunique_sub : ∀ H : T.Subgraph, H.IsSubtree → ({v_i, v_j} : Set V) ⊆ H.verts → H = ⊤ := by
    intro H hH hsub
    refine eq_of_isSubtree_verts_eq hT hH (Subgraph.isSubtree_top_iff.mpr hT) ?_
    ext w
    simp only [Subgraph.verts_top, Set.mem_univ, iff_true]
    exact (hT.pathSubgraph_le_of_isSubtree hH
      (hsub (Set.mem_insert v_i _)) (hsub (Set.mem_insert_of_mem v_i (Set.mem_singleton v_j)))).1
      ((hT.mem_verts_pathSubgraph_iff).mpr (hpath w))
  rw [bcGenFunTwoVerts_def, bcGenFunContaining_def]
  by_cases hmax : maxDegLe k (⊤ : T.Subgraph)
  · have hset_eq : subgraphFinset {H : T.Subgraph |
        IsSubtreeMaxDegContaining T k {v_i, v_j} H ∧ 2 ≤ H.verts.ncard} = {⊤} := by
      ext H
      simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
      constructor
      · intro hmem
        have hcont := (isSubtreeMaxDegContaining_def _ _ _ _).mp hmem.1
        have hsub := (isSubtreeMaxDeg_def _ _ _).mp hcont.1
        exact hunique_sub H hsub.1 hcont.2
      · rintro rfl
        have hnt : ({v_i, v_j} : Set V).Nontrivial := ⟨v_i, by simp, v_j, by simp, hvij⟩
        rw [isSubtreeMaxDegContaining_def, isSubtreeMaxDeg_def]
        refine ⟨⟨⟨Subgraph.isSubtree_top_iff.mpr hT, hmax⟩, Set.subset_univ _⟩,
          two_le_ncard_of_subset hnt (Set.subset_univ _)⟩
    rw [hset_eq, Finset.sum_singleton, htop_weight]
  · have hset_empty : subgraphFinset {H : T.Subgraph |
        IsSubtreeMaxDegContaining T k {v_i, v_j} H ∧ 2 ≤ H.verts.ncard} = ∅ := by
      ext H
      simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
      intro hmem
      have hcont := (isSubtreeMaxDegContaining_def _ _ _ _).mp hmem.1
      have hsub := (isSubtreeMaxDeg_def _ _ _).mp hcont.1
      exact hmax (hunique_sub H hsub.1 hcont.2 ▸ hsub.2)
    rw [hset_empty, Finset.sum_empty]
    by_cases hk0 : k = 0
    · subst hk0
      simp [sumPosLe_of_le]
    · have hk1 : 1 ≤ k := by omega
      have hbad : ¬ ∀ w ∈ (⊤ : T.Subgraph).verts, subgraphDegree (⊤ : T.Subgraph) w ≤ k :=
        mt (maxDegLe_def k (⊤ : T.Subgraph)).mpr hmax
      push Not at hbad
      obtain ⟨w, _, hw_gt⟩ := hbad
      obtain ⟨r, hr, rfl⟩ := hsurj w
      have hl2 : 2 ≤ p.length := by
        by_contra hl1
        have hrl : r = 0 ∨ r = p.length := by omega
        rcases hrl with rfl | rfl
        · rw [p.getVert_zero, hdeg_vi] at hw_gt; omega
        · rw [p.getVert_length, hdeg_vj] at hw_gt; omega
      have hk_lt2 : k < 2 := by
        by_cases hr0 : r = 0
        · subst hr0; rw [p.getVert_zero, hdeg_vi] at hw_gt; omega
        · by_cases hrl : r = p.length
          · subst hrl; rw [p.getVert_length, hdeg_vj] at hw_gt; omega
          · rw [hdeg_mid r (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)] at hw_gt; omega
      have h1_mem : (1 : ℕ) ∈ Finset.Ico 1 p.length := Finset.mem_Ico.mpr ⟨le_refl 1, by omega⟩
      have hzero_prod1 : (∏ r ∈ Finset.Ico 1 p.length,
          if Even r then sumLe (fo (p.getVert r)) 2 else sumLe (fe (p.getVert r)) 2) = 0 := by
        refine Finset.prod_eq_zero h1_mem ?_
        have hne : ¬ Even (1 : ℕ) := by decide
        simp [hne, sumLe_of_lt _ hk_lt2]
      have hzero_prod2 : (∏ r ∈ Finset.Ico 1 p.length,
          if Even r then sumLe (fe (p.getVert r)) 2 else sumLe (fo (p.getVert r)) 2) = 0 := by
        refine Finset.prod_eq_zero h1_mem ?_
        have hne : ¬ Even (1 : ℕ) := by decide
        simp [hne, sumLe_of_lt _ hk_lt2]
      rw [hzero_prod1, hzero_prod2, mul_zero, mul_zero, add_zero, mul_zero]

/-- Path base-case formula (`\label{equ:bctwoverticeslongformule}`, L952–958): when `T` equals the
unique path between `v_i` and `v_j` of even length, `F_{BC_{≤ k}}(T; f, g; v_i, v_j)` evaluates
directly as an alternating path product. -/
theorem bcGenFunTwoVerts_of_eq_path_even {V : Type*} {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) {v_i v_j : V} (hvij : v_i ≠ v_j)
    (hpath : ∀ w : V, w ∈ (hT.uniquePath v_i v_j).support)
    (heven : Even (hT.uniquePath v_i v_j).length) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    bcGenFunTwoVerts T k fo fe g v_i v_j =
      (∏ r ∈ Finset.range (hT.uniquePath v_i v_j).length,
        g s((hT.uniquePath v_i v_j).getVert r, (hT.uniquePath v_i v_j).getVert (r + 1))) *
        (sumPosLe (fo v_i) 1 * sumPosLe (fo v_j) 1 *
          (∏ r ∈ Finset.Ico 1 (hT.uniquePath v_i v_j).length,
            if Even r then sumLe (fo ((hT.uniquePath v_i v_j).getVert r)) 2
            else sumLe (fe ((hT.uniquePath v_i v_j).getVert r)) 2) +
         sumLe (fe v_i) 1 * sumLe (fe v_j) 1 *
          (∏ r ∈ Finset.Ico 1 (hT.uniquePath v_i v_j).length,
            if Even r then sumLe (fe ((hT.uniquePath v_i v_j).getVert r)) 2
            else sumLe (fo ((hT.uniquePath v_i v_j).getVert r)) 2)) := by
  simpa [heven] using bcGenFunTwoVerts_of_eq_path_aux hT hvij hpath k fo fe g

/-- Path base-case formula (`\label{equ:bc2twoverticeslongformule}`, L960–964): when `T` equals the
unique path between `v_i` and `v_j` of odd length, `F_{BC_{≤ k}}(T; f, g; v_i, v_j)` evaluates
directly as an alternating path product. -/
theorem bcGenFunTwoVerts_of_eq_path_odd {V : Type*} {T : SimpleGraph V} [Finite V]
    (hT : T.IsTree) {v_i v_j : V} (hvij : v_i ≠ v_j)
    (hpath : ∀ w : V, w ∈ (hT.uniquePath v_i v_j).support)
    (hodd : Odd (hT.uniquePath v_i v_j).length) (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    bcGenFunTwoVerts T k fo fe g v_i v_j =
      (∏ r ∈ Finset.range (hT.uniquePath v_i v_j).length,
        g s((hT.uniquePath v_i v_j).getVert r, (hT.uniquePath v_i v_j).getVert (r + 1))) *
        (sumPosLe (fo v_i) 1 * sumLe (fe v_j) 1 *
          (∏ r ∈ Finset.Ico 1 (hT.uniquePath v_i v_j).length,
            if Even r then sumLe (fo ((hT.uniquePath v_i v_j).getVert r)) 2
            else sumLe (fe ((hT.uniquePath v_i v_j).getVert r)) 2) +
         sumLe (fe v_i) 1 * sumPosLe (fo v_j) 1 *
          (∏ r ∈ Finset.Ico 1 (hT.uniquePath v_i v_j).length,
            if Even r then sumLe (fe ((hT.uniquePath v_i v_j).getVert r)) 2
            else sumLe (fo ((hT.uniquePath v_i v_j).getVert r)) 2)) := by
  have hne : ¬ Even (hT.uniquePath v_i v_j).length := Nat.not_even_iff_odd.mpr hodd
  simpa [hne] using bcGenFunTwoVerts_of_eq_path_aux hT hvij hpath k fo fe g

end PathBaseCase

/-! ### 4. Base Cases, Isomorphism Congruence, and Exact-Degree Differences -/

section BaseAndIso

variable {V : Type*} {T : SimpleGraph V} {R : Type*}

/-- Every BC-subtree has at least two vertices, so `bcGenFun` vanishes on a subsingleton vertex
type. -/
theorem bcGenFun_of_subsingleton [Subsingleton V] [CommSemiring R] (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) :
    bcGenFun T k fo fe g = 0 := by
  rw [bcGenFun_def]
  have hempty : subgraphFinset {H : T.Subgraph | IsSubtreeMaxDeg T k H ∧
    2 ≤ H.verts.ncard} = ∅ := by
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    rintro ⟨_, hcard⟩
    have hsub : H.verts.Subsingleton := Set.subsingleton_of_subsingleton
    have h1 : H.verts.ncard ≤ 1 := (Set.ncard_le_one_iff_subsingleton).mpr hsub
    omega
  rw [hempty, Finset.sum_empty]

/-- Every BC-subtree has at least two vertices, so `bcGenFunVert` vanishes on a subsingleton
vertex type. -/
theorem bcGenFunVert_of_subsingleton [Subsingleton V] [CommSemiring R] (k : ℕ)
    (fo fe : V → Fin (k + 1) → R) (g : Sym2 V → R) (v : V) :
    bcGenFunVert T k fo fe g v = 0 := by
  rw [bcGenFunVert_def, bcGenFunContaining_def]
  have hempty : subgraphFinset {H : T.Subgraph |
      IsSubtreeMaxDegContaining T k {v} H ∧ 2 ≤ H.verts.ncard} = ∅ := by
    ext H
    simp only [mem_subgraphFinset, Set.mem_ofPred_eq, Finset.notMem_empty, iff_false]
    rintro ⟨_, hcard⟩
    have hsub : H.verts.Subsingleton := Set.subsingleton_of_subsingleton
    have h1 : H.verts.ncard ≤ 1 := (Set.ncard_le_one_iff_subsingleton).mpr hsub
    omega
  rw [hempty, Finset.sum_empty]

private lemma bcWeight_map_iso [Finite V] {W : Type*} [Finite W] {T' : SimpleGraph W}
    [CommSemiring R] (hT : T.IsTree) (e : T ≃g T') (k : ℕ)
    (fo fe : W → Fin (k + 1) → R) (g : Sym2 W → R) {H : T.Subgraph} (hH : H.verts.Nonempty) :
    bcWeight k (fun v ↦ fo (e v)) (fun v ↦ fe (e v)) (fun ed ↦ g (ed.map e)) H =
      bcWeight k fo fe g (H.map e.toHom) := by
  classical
  have hT' : T'.IsTree := e.isTree_iff.mp hT
  obtain ⟨r, hr⟩ := hH
  have hH' : (H.map e.toHom).verts.Nonempty := ⟨e r, ⟨r, hr, rfl⟩⟩
  rw [bcWeight_eq_of_base hT k _ _ _ ⟨r, hr⟩ r, bcWeight_eq_of_base hT' k _ _ _ hH' (e r)]
  have hverts : vertFinset (H.map e.toHom) =
      (vertFinset H).map e.toEmbedding.toEmbedding := by
    ext w
    simp only [mem_vertFinset, Subgraph.map_verts, Set.mem_image, Finset.mem_map]
    rfl
  have hedges : edgeFinset (H.map e.toHom) =
      (edgeFinset H).map ⟨Sym2.map e, Sym2.map.injective e.injective⟩ := by
    ext ed
    induction ed using Sym2.ind with | _ a b =>
      simp only [mem_edgeFinset, Subgraph.mem_edgeSet, Subgraph.map_adj, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨x, y, hxy, rfl, rfl⟩
        exact ⟨s(x, y), hxy, rfl⟩
      · rintro ⟨ed', hed', hmap⟩
        induction ed' using Sym2.ind with | _ x y =>
          change s(e x, e y) = s(a, b) at hmap
          rw [Sym2.eq_iff] at hmap
          rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨x, y, hed', rfl, rfl⟩
          · exact ⟨y, x, hed'.symm, rfl, rfl⟩
  have hhalf1 : bcHalfWeight k (fun v ↦ fo (e v)) (fun v ↦ fe (e v)) H
      (fun u ↦ Even (T.dist r u)) =
      bcHalfWeight k fo fe (H.map e.toHom) (fun u ↦ Even (T'.dist (e r) u)) := by
    rw [bcHalfWeight_def, bcHalfWeight_def, hverts, Finset.prod_map]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hdeg : subgraphDegree (H.map e.toHom) (e u) = subgraphDegree H u :=
      subgraphDegree_map_embedding e.toEmbedding H u
    have hdist_e : T'.dist (e r) (e u) = T.dist r u := e.dist_eq r u
    change bcVertFactor (fun v ↦ fo (e v)) (fun v ↦ fe (e v)) u
        (subgraphDegree H u) (Even (T.dist r u)) =
      bcVertFactor fo fe (e u) (subgraphDegree (H.map e.toHom) (e u))
        (Even (T'.dist (e r) (e u)))
    rw [hdeg, hdist_e]
    by_cases hev : Even (T.dist r u)
    · rw [bcVertFactor_pos _ _ _ _ hev, bcVertFactor_pos _ _ _ _ hev]
    · by_cases hd : subgraphDegree H u = 1
      · rw [hd, bcVertFactor_neg_leaf _ _ _ hev, bcVertFactor_neg_leaf _ _ _ hev]
      · rw [bcVertFactor_neg_nonleaf _ _ _ hev hd, bcVertFactor_neg_nonleaf _ _ _ hev hd]
  have hhalf2 : bcHalfWeight k (fun v ↦ fo (e v)) (fun v ↦ fe (e v)) H
      (fun u ↦ ¬ Even (T.dist r u)) =
      bcHalfWeight k fo fe (H.map e.toHom) (fun u ↦ ¬ Even (T'.dist (e r) u)) := by
    rw [bcHalfWeight_def, bcHalfWeight_def, hverts, Finset.prod_map]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    have hdeg : subgraphDegree (H.map e.toHom) (e u) = subgraphDegree H u :=
      subgraphDegree_map_embedding e.toEmbedding H u
    have hdist_e : T'.dist (e r) (e u) = T.dist r u := e.dist_eq r u
    change bcVertFactor (fun v ↦ fo (e v)) (fun v ↦ fe (e v)) u
        (subgraphDegree H u) (¬ Even (T.dist r u)) =
      bcVertFactor fo fe (e u) (subgraphDegree (H.map e.toHom) (e u))
        (¬ Even (T'.dist (e r) (e u)))
    rw [hdeg, hdist_e]
    by_cases hev : ¬ Even (T.dist r u)
    · rw [bcVertFactor_pos _ _ _ _ hev, bcVertFactor_pos _ _ _ _ hev]
    · by_cases hd : subgraphDegree H u = 1
      · rw [hd, bcVertFactor_neg_leaf _ _ _ hev, bcVertFactor_neg_leaf _ _ _ hev]
      · rw [bcVertFactor_neg_nonleaf _ _ _ hev hd, bcVertFactor_neg_nonleaf _ _ _ hev hd]
  rw [hhalf1, hhalf2, hedges, Finset.prod_map]
  rfl

/-- Graph-isomorphism invariance of `bcGenFunContaining`. -/
theorem bcGenFunContaining_congr_iso {W : Type*} {T' : SimpleGraph W} [Finite V] [Finite W]
    [CommSemiring R] (hT : T.IsTree) (e : T ≃g T') (k : ℕ)
    (fo fe : W → Fin (k + 1) → R) (g : Sym2 W → R) (V_S : Set V) :
    bcGenFunContaining T k (fun v ↦ fo (e v)) (fun v ↦ fe (e v)) (fun ed ↦ g (ed.map e)) V_S =
      bcGenFunContaining T' k fo fe g (e '' V_S) := by
  rw [bcGenFunContaining_def, bcGenFunContaining_def]
  refine Finset.sum_nbij' (fun H ↦ H.map e.toHom) (fun H' ↦ H'.map e.symm.toHom) ?_ ?_ ?_ ?_ ?_
  · intro H hH
    have hmem := mem_subgraphFinset.mp hH
    have hcont := (isSubtreeMaxDegContaining_def _ _ _ _).mp hmem.1
    have hsub := (isSubtreeMaxDeg_def _ _ _).mp hcont.1
    rw [mem_subgraphFinset, Set.mem_ofPred_eq, isSubtreeMaxDegContaining_def,
      isSubtreeMaxDeg_def, maxDegLe_def]
    refine ⟨⟨⟨(isSubtree_map_embedding e.toEmbedding).mpr hsub.1, ?_⟩, ?_⟩, ?_⟩
    · intro w hw
      obtain ⟨u, hu, rfl⟩ := hw
      have hdeg := subgraphDegree_map_embedding e.toEmbedding H u
      change subgraphDegree (H.map e.toHom) (e u) = subgraphDegree H u at hdeg
      change subgraphDegree (H.map e.toHom) (e u) ≤ k
      rw [hdeg]
      exact (maxDegLe_def _ _).mp hsub.2 u hu
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨u, hcont.2 hu, rfl⟩
    · have hverts : vertFinset (H.map e.toHom) =
          (vertFinset H).map e.toEmbedding.toEmbedding := by
        ext w
        simp only [mem_vertFinset, Subgraph.map_verts, Set.mem_image, Finset.mem_map]
        rfl
      have hcard := hmem.2
      rw [← card_vertFinset_eq_ncard, hverts, Finset.card_map, card_vertFinset_eq_ncard]
      exact hcard
  · intro H' hH'
    have hmem := mem_subgraphFinset.mp hH'
    have hcont := (isSubtreeMaxDegContaining_def _ _ _ _).mp hmem.1
    have hsub := (isSubtreeMaxDeg_def _ _ _).mp hcont.1
    rw [mem_subgraphFinset, Set.mem_ofPred_eq, isSubtreeMaxDegContaining_def,
      isSubtreeMaxDeg_def, maxDegLe_def]
    refine ⟨⟨⟨(isSubtree_map_embedding e.symm.toEmbedding).mpr hsub.1, ?_⟩, ?_⟩, ?_⟩
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := hu
      have hdeg := subgraphDegree_map_embedding e.symm.toEmbedding H' w
      change subgraphDegree (H'.map e.symm.toHom) (e.symm w) = subgraphDegree H' w at hdeg
      change subgraphDegree (H'.map e.symm.toHom) (e.symm w) ≤ k
      rw [hdeg]
      exact (maxDegLe_def _ _).mp hsub.2 w hw
    · intro u hu
      have himg : e u ∈ e '' V_S := ⟨u, hu, rfl⟩
      have heu : e u ∈ H'.verts := hcont.2 himg
      exact ⟨e u, heu, e.symm_apply_apply u⟩
    · have hverts : vertFinset (H'.map e.symm.toHom) =
          (vertFinset H').map e.symm.toEmbedding.toEmbedding := by
        ext u
        simp only [mem_vertFinset, Subgraph.map_verts, Set.mem_image, Finset.mem_map]
        rfl
      have hcard := hmem.2
      rw [← card_vertFinset_eq_ncard, hverts, Finset.card_map, card_vertFinset_eq_ncard]
      exact hcard
  · intro H _
    have hcomp : e.symm.toHom.comp e.toHom = SimpleGraph.Hom.id := by
      ext x
      exact e.symm_apply_apply x
    rw [← Subgraph.map_comp, hcomp, Subgraph.map_id]
  · intro H' _
    have hcomp : e.toHom.comp e.symm.toHom = SimpleGraph.Hom.id := by
      ext x
      exact e.apply_symm_apply x
    rw [← Subgraph.map_comp, hcomp, Subgraph.map_id]
  · intro H hH
    have hmem := mem_subgraphFinset.mp hH
    have hcont := (isSubtreeMaxDegContaining_def _ _ _ _).mp hmem.1
    have hsub := (isSubtreeMaxDeg_def _ _ _).mp hcont.1
    exact bcWeight_map_iso hT e k fo fe g hsub.1.nonempty_verts

/-- Graph-isomorphism invariance of `bcGenFun`. -/
theorem bcGenFun_congr_iso {W : Type*} {T' : SimpleGraph W} [Finite V] [Finite W]
    [CommSemiring R] (hT : T.IsTree) (e : T ≃g T') (k : ℕ)
    (fo fe : W → Fin (k + 1) → R) (g : Sym2 W → R) :
    bcGenFun T k (fun v ↦ fo (e v)) (fun v ↦ fe (e v)) (fun ed ↦ g (ed.map e)) =
      bcGenFun T' k fo fe g := by
  have h1 : bcGenFun T k (fun v ↦ fo (e v)) (fun v ↦ fe (e v)) (fun ed ↦ g (ed.map e)) =
      bcGenFunContaining T k (fun v ↦ fo (e v)) (fun v ↦ fe (e v)) (fun ed ↦ g (ed.map e)) ∅ := by
    rw [bcGenFun_def, bcGenFunContaining_def]
    congr 1
    ext H
    simp [isSubtreeMaxDegContaining_def]
  have h2 : bcGenFun T' k fo fe g = bcGenFunContaining T' k fo fe g (e '' ∅) := by
    rw [bcGenFun_def, bcGenFunContaining_def]
    congr 1
    ext H'
    simp [isSubtreeMaxDegContaining_def]
  rw [h1, h2]
  exact bcGenFunContaining_congr_iso hT e k fo fe g ∅

/-- Graph-isomorphism invariance of `bcGenFunVert`. -/
theorem bcGenFunVert_congr_iso {W : Type*} {T' : SimpleGraph W} [Finite V] [Finite W]
    [CommSemiring R] (hT : T.IsTree) (e : T ≃g T') (k : ℕ)
    (fo fe : W → Fin (k + 1) → R) (g : Sym2 W → R) (v : V) :
    bcGenFunVert T k (fun u ↦ fo (e u)) (fun u ↦ fe (e u)) (fun ed ↦ g (ed.map e)) v =
      bcGenFunVert T' k fo fe g (e v) := by
  rw [bcGenFunVert_def, bcGenFunVert_def, ← Set.image_singleton]
  exact bcGenFunContaining_congr_iso hT e k fo fe g {v}

/-- Graph-isomorphism invariance of `bcGenFunTwoVerts`. -/
theorem bcGenFunTwoVerts_congr_iso {W : Type*} {T' : SimpleGraph W} [Finite V] [Finite W]
    [CommSemiring R] (hT : T.IsTree) (e : T ≃g T') (k : ℕ)
    (fo fe : W → Fin (k + 1) → R) (g : Sym2 W → R) (v₁ v₂ : V) :
    bcGenFunTwoVerts T k (fun u ↦ fo (e u)) (fun u ↦ fe (e u)) (fun ed ↦ g (ed.map e)) v₁ v₂ =
      bcGenFunTwoVerts T' k fo fe g (e v₁) (e v₂) := by
  have himg : e '' ({v₁, v₂} : Set V) = {e v₁, e v₂} := by
    ext w
    simp
  rw [bcGenFunTwoVerts_def, bcGenFunTwoVerts_def, ← himg]
  exact bcGenFunContaining_congr_iso hT e k fo fe g {v₁, v₂}

private lemma bcCount_eq_card [Finite V] (hT : T.IsTree) (k : ℕ) :
    bcCount T k = (subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T k H}).card := by
  have h := bcGenFun_init_eq_count (R := ℕ) hT k
  rw [bcGenFun_init_eq_lit hT, bcGenFunLit_def] at h
  have hsum :
      (∑ H ∈ subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T k H},
        bcWeight (R := ℕ) k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) H) =
      (subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T k H}).card := by
    calc
      ∑ H ∈ subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T k H},
          bcWeight (R := ℕ) k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) H
          = ∑ _H ∈ subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T k H}, (1 : ℕ) :=
            Finset.sum_congr rfl fun H hH ↦ bcWeight_init_one hT (mem_subgraphFinset.mp hH)
      _ = (subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T k H}).card := by simp
  simpa [hsum] using h.symm

private lemma bcCountContaining_eq_card [Finite V] (hT : T.IsTree) (k : ℕ) (V_S : Set V) :
    bcCountContaining T k V_S =
      (subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T k V_S H}).card := by
  have h := bcGenFunContaining_init_eq_count (R := ℕ) hT k V_S
  rw [bcGenFunContaining_init_eq_lit hT, bcGenFunLitContaining_def] at h
  have hsum :
      (∑ H ∈ subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T k V_S H},
        bcWeight (R := ℕ) k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) H) =
      (subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T k V_S H}).card := by
    calc
      ∑ H ∈ subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T k V_S H},
          bcWeight (R := ℕ) k (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) H
          = ∑ _H ∈ subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T k V_S H},
              (1 : ℕ) :=
            Finset.sum_congr rfl fun H hH ↦
              bcWeight_init_one hT
                ((isBCSubtreeMaxDegContaining_def _ _ _ _).mp (mem_subgraphFinset.mp hH)).1
      _ = (subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T k V_S H}).card := by
            simp
  simpa [hsum] using h.symm

/-- Exact-degree BC-subtree count difference (L1017): `η_{BC_{≤ k + 1}}(T) - η_{BC_{≤ k}}(T)`
equals the number of BC-subtrees of `T` with maximum degree equal to `k + 1`. -/
theorem bcCount_succ_sub [Finite V] (hT : T.IsTree) (k : ℕ) :
    bcCount T (k + 1) - bcCount T k =
      (subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T (k + 1) H ∧ ¬ maxDegLe k H}).card := by
  classical
  rw [bcCount_eq_card hT (k + 1), bcCount_eq_card hT k]
  set S_succ := subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T (k + 1) H}
  set S_k := subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T k H}
  have hsub : S_k ⊆ S_succ := by
    intro H hH
    have hmem := (isBCSubtreeMaxDeg_def _ _ _).mp (mem_subgraphFinset.mp hH)
    rw [mem_subgraphFinset, Set.mem_ofPred_eq, isBCSubtreeMaxDeg_def, maxDegLe_def]
    exact ⟨hmem.1, fun w hw ↦ Nat.le_succ_of_le ((maxDegLe_def _ _).mp hmem.2 w hw)⟩
  have hsdiff : S_succ \ S_k =
      subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDeg T (k + 1) H ∧ ¬ maxDegLe k H} := by
    ext H
    simp only [S_succ, S_k, Finset.mem_sdiff, mem_subgraphFinset, Set.mem_ofPred_eq,
      isBCSubtreeMaxDeg_def]
    tauto
  rw [← hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]

/-- Exact-degree BC-subtree count difference containing `V_S` (L1017):
`η_{BC_{≤ k + 1}}(T; V_S) - η_{BC_{≤ k}}(T; V_S)` equals the number of BC-subtrees containing `V_S`
with maximum degree equal to `k + 1`. -/
theorem bcCountContaining_succ_sub [Finite V] (hT : T.IsTree) (k : ℕ) (V_S : Set V) :
    bcCountContaining T (k + 1) V_S - bcCountContaining T k V_S =
      (subgraphFinset {H : T.Subgraph |
        IsBCSubtreeMaxDegContaining T (k + 1) V_S H ∧ ¬ maxDegLe k H}).card := by
  classical
  rw [bcCountContaining_eq_card hT (k + 1) V_S, bcCountContaining_eq_card hT k V_S]
  set S_succ := subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T (k + 1) V_S H}
  set S_k := subgraphFinset {H : T.Subgraph | IsBCSubtreeMaxDegContaining T k V_S H}
  have hsub : S_k ⊆ S_succ := by
    intro H hH
    have hmem := (isBCSubtreeMaxDegContaining_def _ _ _ _).mp (mem_subgraphFinset.mp hH)
    have hbc := (isBCSubtreeMaxDeg_def _ _ _).mp hmem.1
    rw [mem_subgraphFinset, Set.mem_ofPred_eq, isBCSubtreeMaxDegContaining_def,
      isBCSubtreeMaxDeg_def, maxDegLe_def]
    exact ⟨⟨hbc.1, fun w hw ↦ Nat.le_succ_of_le ((maxDegLe_def _ _).mp hbc.2 w hw)⟩, hmem.2⟩
  have hsdiff : S_succ \ S_k = subgraphFinset {H : T.Subgraph |
      IsBCSubtreeMaxDegContaining T (k + 1) V_S H ∧ ¬ maxDegLe k H} := by
    ext H
    simp only [S_succ, S_k, Finset.mem_sdiff, mem_subgraphFinset, Set.mem_ofPred_eq,
      isBCSubtreeMaxDegContaining_def, isBCSubtreeMaxDeg_def]
    tauto
  rw [← hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]

/-- Generating-function exact-degree difference (L1017) over a commutative ring `R`. -/
theorem bcGenFun_init_succ_sub [Finite V] [CommRing R] (hT : T.IsTree) (k : ℕ) :
    bcGenFun (R := R) T (k + 1)
        (fun _ ↦ initVec (k + 1) 1) (fun _ ↦ initVec (k + 1) 1) (fun _ ↦ 1) -
      bcGenFun (R := R) T k
        (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) =
      ((subgraphFinset {H : T.Subgraph |
        IsBCSubtreeMaxDeg T (k + 1) H ∧ ¬ maxDegLe k H}).card : R) := by
  rw [bcGenFun_init_eq_count hT (k + 1), bcGenFun_init_eq_count hT k, ← bcCount_succ_sub hT k]
  have hle : bcCount T k ≤ bcCount T (k + 1) := by
    rw [bcCount_eq_card hT k, bcCount_eq_card hT (k + 1)]
    refine Finset.card_le_card fun H hH ↦ ?_
    have hmem := (isBCSubtreeMaxDeg_def _ _ _).mp (mem_subgraphFinset.mp hH)
    rw [mem_subgraphFinset, Set.mem_ofPred_eq, isBCSubtreeMaxDeg_def, maxDegLe_def]
    exact ⟨hmem.1, fun w hw ↦ Nat.le_succ_of_le ((maxDegLe_def _ _).mp hmem.2 w hw)⟩
  exact (Nat.cast_sub hle).symm

/-- Generating-function exact-degree difference containing `V_S` (L1017) over a commutative ring
`R`. -/
theorem bcGenFunContaining_init_succ_sub [Finite V] [CommRing R] (hT : T.IsTree) (k : ℕ)
    (V_S : Set V) :
    bcGenFunContaining (R := R) T (k + 1)
        (fun _ ↦ initVec (k + 1) 1) (fun _ ↦ initVec (k + 1) 1) (fun _ ↦ 1) V_S -
      bcGenFunContaining (R := R) T k
        (fun _ ↦ initVec k 1) (fun _ ↦ initVec k 1) (fun _ ↦ 1) V_S =
      ((subgraphFinset {H : T.Subgraph |
        IsBCSubtreeMaxDegContaining T (k + 1) V_S H ∧ ¬ maxDegLe k H}).card : R) := by
  rw [bcGenFunContaining_init_eq_count hT (k + 1) V_S,
    bcGenFunContaining_init_eq_count hT k V_S, ← bcCountContaining_succ_sub hT k V_S]
  have hle : bcCountContaining T k V_S ≤ bcCountContaining T (k + 1) V_S := by
    rw [bcCountContaining_eq_card hT k V_S, bcCountContaining_eq_card hT (k + 1) V_S]
    refine Finset.card_le_card fun H hH ↦ ?_
    have hmem := (isBCSubtreeMaxDegContaining_def _ _ _ _).mp (mem_subgraphFinset.mp hH)
    have hbc := (isBCSubtreeMaxDeg_def _ _ _).mp hmem.1
    rw [mem_subgraphFinset, Set.mem_ofPred_eq, isBCSubtreeMaxDegContaining_def,
      isBCSubtreeMaxDeg_def, maxDegLe_def]
    exact ⟨⟨hbc.1, fun w hw ↦ Nat.le_succ_of_le ((maxDegLe_def _ _).mp hbc.2 w hw)⟩, hmem.2⟩
  exact (Nat.cast_sub hle).symm

end BaseAndIso

end Papers.arxiv_2110_03307

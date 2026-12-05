module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "Inertia indices of a
   complex unit gain graph in terms of matching number", arXiv:2108.01443 (v1),
   https://arxiv.org/abs/2108.01443. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01443.MainBounds

/-!
# Pendant-Cycle Structure and Edge-Joined Decomposition

This module develops disjoint-sum optimality and the cycle-quotient pendant dichotomy for finite
graphs with pairwise vertex-disjoint cycles from Lu and Wu (*Inertia indices of a complex unit gain
graph in terms of matching number*, `arXiv:2108.01443v1`), all inside `Papers.arxiv_2108_01443`.

## Main declarations

* `Papers.arxiv_2108_01443.isPLowerOptimal_unitGainSum_iff`,
  `Papers.arxiv_2108_01443.isPUpperOptimal_unitGainSum_iff`.
* `Papers.arxiv_2108_01443.degree_le_degree_cycleQuotient_of_not_mem`,
  `Papers.arxiv_2108_01443.connected_cycleQuotient_of_connected`,
  `Papers.arxiv_2108_01443.isTree_cycleQuotient_of_connected`,
  `Papers.arxiv_2108_01443.isPendantCycle_of_isPendant_cycleQuotient`.
* `Papers.arxiv_2108_01443.exists_isPendant_or_isPendantCycle_or_iso_cycleGraph_of_connected`,
  `Papers.arxiv_2108_01443.exists_isPendant_or_isPendantCycle_of_isClassG_of_connected`,
  `Papers.arxiv_2108_01443.iso_joinByEdge_of_isPendantCycle`.

## Source correspondence

Supports the structural decomposition used in Lemma 3.7, Lemma 3.8, and Theorems 3.9–3.10
(`main.tex:312-528`) of `main.tex`.

## Formalization notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2108_01443

/-! ### 1. Disjoint-Sum Optimality and Cycle-Quotient Pendant-Cycle Dichotomy -/

section CycleQuotientPendantDichotomy

private lemma cycleGraph_degree_eq_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

/-- `unitGainSum φ₁ φ₂` is `p`-lower optimal iff both summands `φ₁` and `φ₂` are `p`-lower
optimal. -/
theorem isPLowerOptimal_unitGainSum_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) [DecidableRel (G₁ ⊕g G₂).Adj] :
    IsPLowerOptimal (unitGainSum φ₁ φ₂) ↔ IsPLowerOptimal φ₁ ∧ IsPLowerOptimal φ₂ := by
  have hp := posInertiaIndex_unitGainSum φ₁ φ₂
  have hm := maxMatchingSize_sum G₁ G₂
  have hc : (G₁ ⊕g G₂).cyclomaticNumber = G₁.cyclomaticNumber + G₂.cyclomaticNumber := by
    classical
    convert cyclomaticNumber_sum G₁ G₂
  have h1 := (theorem_3_1_a φ₁).1
  have h2 := (theorem_3_1_a φ₂).1
  rw [isPLowerOptimal_def, isPLowerOptimal_def, isPLowerOptimal_def]
  constructor
  · intro h; exact ⟨by omega, by omega⟩
  · rintro ⟨hL, hR⟩; omega

/-- `unitGainSum φ₁ φ₂` is `p`-upper optimal iff both summands `φ₁` and `φ₂` are `p`-upper
optimal. -/
theorem isPUpperOptimal_unitGainSum_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) [DecidableRel (G₁ ⊕g G₂).Adj] :
    IsPUpperOptimal (unitGainSum φ₁ φ₂) ↔ IsPUpperOptimal φ₁ ∧ IsPUpperOptimal φ₂ := by
  have hp := posInertiaIndex_unitGainSum φ₁ φ₂
  have hm := maxMatchingSize_sum G₁ G₂
  have hc : (G₁ ⊕g G₂).cyclomaticNumber = G₁.cyclomaticNumber + G₂.cyclomaticNumber := by
    classical
    convert cyclomaticNumber_sum G₁ G₂
  have h1 := (theorem_3_1_a φ₁).2
  have h2 := (theorem_3_1_a φ₂).2
  rw [isPUpperOptimal_def, isPUpperOptimal_def, isPUpperOptimal_def]
  constructor
  · intro h; exact ⟨by omega, by omega⟩
  · rintro ⟨hL, hR⟩; omega

private lemma disjoint_cycleQuotientFiber_of_ne {V : Type*} {G : SimpleGraph V}
    (hdisj : PairwiseDisjointCycles G) {p q : CycleQuotientVert G} (hne : p ≠ q) :
    Disjoint (cycleQuotientFiber G p) (cycleQuotientFiber G q) := by
  rcases p with v | C <;> rcases q with w | D <;>
    simp only [cycleQuotientFiber_nonCyclic, cycleQuotientFiber_cyclic]
  · exact Set.disjoint_singleton.mpr fun h ↦ hne (congrArg _ (Subtype.ext h))
  · exact Set.disjoint_singleton_left.mpr fun h ↦ v.2 (mem_cycleVertSet_iff.mpr ⟨D, h⟩)
  · exact Set.disjoint_singleton_right.mpr fun h ↦ w.2 (mem_cycleVertSet_iff.mpr ⟨C, h⟩)
  · exact (pairwiseDisjointCycles_iff.mp hdisj) _ _ fun h ↦ hne (congrArg _ h)

private lemma eq_of_mem_cycleQuotientFiber {V : Type*} {G : SimpleGraph V}
    (hdisj : PairwiseDisjointCycles G) {p q : CycleQuotientVert G} {z : V}
    (hp : z ∈ cycleQuotientFiber G p) (hq : z ∈ cycleQuotientFiber G q) : p = q :=
  by_contra fun hne ↦ Set.disjoint_left.mp (disjoint_cycleQuotientFiber_of_ne hdisj hne) hp hq

private noncomputable def repVert {V : Type*} {G : SimpleGraph V} (v : V) :
    CycleQuotientVert G := by
  classical
  exact if hv : v ∈ cycleVertSet G then .cyclic (mem_cycleVertSet_iff.mp hv).choose
  else .nonCyclic ⟨v, hv⟩

private lemma mem_cycleQuotientFiber_repVert {V : Type*} {G : SimpleGraph V} (v : V) :
    v ∈ cycleQuotientFiber G (repVert v) := by
  classical
  by_cases hv : v ∈ cycleVertSet G
  · simp [repVert, hv, (mem_cycleVertSet_iff.mp hv).choose_spec]
  · simp [repVert, hv]

private lemma mem_cycleQuotientFiber_nonempty {V : Type*} {G : SimpleGraph V}
    (p : CycleQuotientVert G) : (cycleQuotientFiber G p).Nonempty := by
  rcases p with v | C
  · exact ⟨v.1, by simp⟩
  · obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    rw [cycleQuotientFiber_cyclic]
    exact ⟨u, (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mpr (Walk.start_mem_support _)⟩

private lemma exists_isPath_cycleQuotientFiber {V : Type*} {G : SimpleGraph V}
    (p : CycleQuotientVert G) {u v : V} (hu : u ∈ cycleQuotientFiber G p)
    (hv : v ∈ cycleQuotientFiber G p) :
    ∃ q : G.Walk u v, q.IsPath ∧ ∀ x ∈ q.support, x ∈ cycleQuotientFiber G p := by
  classical
  rcases p with _ | C
  · rw [cycleQuotientFiber_nonCyclic, Set.mem_singleton_iff] at hu hv; subst hu hv
    exact ⟨.nil, .nil, by simp⟩
  · rw [cycleQuotientFiber_cyclic] at hu hv
    obtain ⟨c, hc, rfl⟩ := exists_cycle_walk_start_eq C hu
    have hv' := (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mp hv
    exact ⟨c.takeUntil v hv', hc.isPath_takeUntil hv', fun _ hx ↦
      (cycleQuotientFiber_cyclic G _).symm ▸ (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mpr
        (Walk.support_takeUntil_subset_support c hv' hx)⟩

/-- For any vertex `v ∉ O(G)`, `deg_G(v) ≤ deg_{T_G}([v])`. -/
theorem degree_le_degree_cycleQuotient_of_not_mem {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hv : v ∉ cycleVertSet G) [DecidableRel (cycleQuotient G).Adj] :
    G.degree v ≤ (cycleQuotient G).degree (.nonCyclic ⟨v, hv⟩) := by
  let _ : DecidableEq V := Classical.decEq V
  let toQuot : G.neighborFinset v → (cycleQuotient G).neighborFinset (.nonCyclic ⟨v, hv⟩) :=
    fun ⟨w, hw⟩ ↦ by
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      by_cases hwc : w ∈ cycleVertSet G
      · let C := (mem_cycleVertSet_iff.mp hwc).choose
        have hC : w ∈ C.vertSet := (mem_cycleVertSet_iff.mp hwc).choose_spec
        refine ⟨.cyclic C, ((cycleQuotient G).mem_neighborFinset _ _).mpr
          (cycleQuotient_adj_iff.mpr ⟨by rintro ⟨⟩, v,
            (cycleQuotientFiber_nonCyclic G _).symm ▸ rfl, w,
            (cycleQuotientFiber_cyclic G C).symm ▸ hC, hadj⟩)⟩
      · refine ⟨.nonCyclic ⟨w, hwc⟩, ((cycleQuotient G).mem_neighborFinset _ _).mpr
          (cycleQuotient_adj_iff.mpr ⟨fun heq ↦ hadj.ne (congrArg (fun
            | .nonCyclic z => z.1 | .cyclic _ => v) heq), v,
            (cycleQuotientFiber_nonCyclic G _).symm ▸ rfl, w,
            (cycleQuotientFiber_nonCyclic G _).symm ▸ rfl, hadj⟩)⟩
  have hinj : Function.Injective toQuot := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq ↦ by
    have hval : (toQuot ⟨w₁, hw₁⟩).1 = (toQuot ⟨w₂, hw₂⟩).1 := congrArg Subtype.val heq
    by_cases h1 : w₁ ∈ cycleVertSet G <;> by_cases h2 : w₂ ∈ cycleVertSet G <;>
      simp only [toQuot, h1, h2, ↓reduceDIte] at hval
    · let C := (mem_cycleVertSet_iff.mp h1).choose
      have hw1C : w₁ ∈ C.vertSet := (mem_cycleVertSet_iff.mp h1).choose_spec
      have hC_eq := CycleQuotientVert.cyclic.inj hval
      have hw2C : w₂ ∈ C.vertSet := by
        dsimp only [C]; rw [hC_eq]; exact (mem_cycleVertSet_iff.mp h2).choose_spec
      by_contra hne
      have hne' : w₁ ≠ w₂ := fun h ↦ hne (Subtype.ext h)
      obtain ⟨c, hc, hC_eq'⟩ := exists_cycle_walk_start_eq C hw1C
      have hw2_supp : w₂ ∈ c.support :=
        (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mp (hC_eq'.symm ▸ hw2C)
      let p : G.Walk w₁ w₂ := c.takeUntil w₂ hw2_supp
      have hp_path : p.IsPath := hc.isPath_takeUntil hw2_supp
      have hv_not : v ∉ p.support := fun hvs ↦ hv (mem_cycleVertSet_iff.mpr
        ⟨SimpleCycle.ofWalk c hc, (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mpr
          (Walk.support_takeUntil_subset_support c hw2_supp hvs)⟩)
      have hvw1 : G.Adj v w₁ := (G.mem_neighborFinset v w₁).mp hw₁
      have hw2v : G.Adj w₂ v := ((G.mem_neighborFinset v w₂).mp hw₂).symm
      have hcyc : (Walk.cons hvw1 (p.concat hw2v)).IsCycle := by
        rw [Walk.cons_isCycle_iff]
        refine ⟨hp_path.concat hv_not hw2v, fun hm ↦ ?_⟩
        rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hm
        rcases hm with hmem | hsym
        · exact hv_not (Walk.fst_mem_support_of_mem_edges _ hmem)
        · rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h⟩
          · exact hvw1.ne h.symm
          · exact hne' h
      exact hv (mem_cycleVertSet_iff_exists_walk.mpr ⟨v, _, hcyc, Walk.start_mem_support _⟩)
    · cases hval
    · cases hval
    · rw [CycleQuotientVert.nonCyclic.injEq, Subtype.ext_iff] at hval
      exact Subtype.ext hval
  simpa only [← card_neighborFinset_eq_degree, Fintype.card_coe] using
    Fintype.card_le_of_injective toQuot hinj

/-- If `G` is connected and has pairwise vertex-disjoint cycles, then `cycleQuotient G` is
connected. -/
theorem connected_cycleQuotient_of_connected {V : Type*} {G : SimpleGraph V}
    (hConn : G.Connected) (hdisj : PairwiseDisjointCycles G) : (cycleQuotient G).Connected := by
  have _ : Nonempty (CycleQuotientVert G) := ⟨repVert hConn.nonempty.some⟩
  refine Connected.mk fun p q ↦ ?_
  obtain ⟨u, hu⟩ := mem_cycleQuotientFiber_nonempty p
  obtain ⟨v, hv⟩ := mem_cycleQuotientFiber_nonempty q
  obtain ⟨w⟩ := hConn u v
  have hreach : ∀ {a b : V} (r : G.Walk a b),
      (cycleQuotient G).Reachable (repVert a) (repVert b) := fun r ↦ by
    induction r with
    | nil => exact .refl _
    | @cons x y _ hxy _ ih =>
      refine Reachable.trans ?_ ih
      by_cases heq : repVert (G := G) x = repVert (G := G) y
      · rw [heq]
      · exact Adj.reachable (cycleQuotient_adj_iff.mpr
          ⟨heq, x, mem_cycleQuotientFiber_repVert x, y, mem_cycleQuotientFiber_repVert y, hxy⟩)
  rw [eq_of_mem_cycleQuotientFiber hdisj hu (mem_cycleQuotientFiber_repVert u),
    eq_of_mem_cycleQuotientFiber hdisj hv (mem_cycleQuotientFiber_repVert v)]
  exact hreach w

/-- If `G` is connected with pairwise vertex-disjoint cycles, then `T_G = cycleQuotient G` is a
tree. -/
theorem isTree_cycleQuotient_of_connected {V : Type*} {G : SimpleGraph V}
    (hConn : G.Connected) (hdisj : PairwiseDisjointCycles G) : (cycleQuotient G).IsTree :=
  (isTree_iff _).mpr ⟨connected_cycleQuotient_of_connected hConn hdisj,
    isAcyclic_cycleQuotient_of_pairwiseDisjointCycles hdisj⟩

private lemma unique_adj_between_cycleQuotientFiber {V : Type*} {G : SimpleGraph V}
    (hdisj : PairwiseDisjointCycles G) {p q : CycleQuotientVert G} (hne : p ≠ q)
    {u₁ u₂ v₁ v₂ : V} (hu₁ : u₁ ∈ cycleQuotientFiber G p) (hu₂ : u₂ ∈ cycleQuotientFiber G p)
    (hv₁ : v₁ ∈ cycleQuotientFiber G q) (hv₂ : v₂ ∈ cycleQuotientFiber G q)
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  by_contra hnot
  obtain ⟨pq, hpq_path, hpq_supp⟩ := exists_isPath_cycleQuotientFiber q hv₁ hv₂
  obtain ⟨pp, hpp_path, hpp_supp⟩ := exists_isPath_cycleQuotientFiber p hu₂ hu₁
  have hdisj_fib := disjoint_cycleQuotientFiber_of_ne hdisj hne
  let w : G.Walk v₁ u₁ := pq.append (Walk.cons h₂.symm pp)
  have hw_path : w.IsPath := by
    rw [Walk.isPath_def]
    change (pq.append (Walk.cons h₂.symm pp)).support.Nodup
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
    exact ⟨hpq_path.support_nodup, hpp_path.support_nodup, fun _ hx₁ _ hx₂ hab ↦
      Set.disjoint_left.mp hdisj_fib (hpp_supp _ (hab ▸ hx₂)) (hpq_supp _ hx₁)⟩
  have he_not : s(u₁, v₁) ∉ w.edges := by
    change s(u₁, v₁) ∉ (pq.append (Walk.cons h₂.symm pp)).edges
    rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
    rintro (hm | hsym | hm)
    · exact Set.disjoint_left.mp hdisj_fib hu₁
        (hpq_supp _ (Walk.fst_mem_support_of_mem_edges _ hm))
    · rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
      · exact Set.disjoint_left.mp hdisj_fib hu₁ hv₂
      · exact hnot ⟨rfl, rfl⟩
    · exact Set.disjoint_right.mp hdisj_fib hv₁
        (hpp_supp _ (Walk.snd_mem_support_of_mem_edges _ hm))
  have hcyc : (Walk.cons h₁ w).IsCycle := (Walk.cons_isCycle_iff w h₁).mpr ⟨hw_path, he_not⟩
  let C'' := SimpleCycle.ofWalk (Walk.cons h₁ w) hcyc
  have hu1_C'' : u₁ ∈ C''.vertSet :=
    (SimpleCycle.mem_vertSet_ofWalk_iff _ hcyc).mpr (Walk.start_mem_support _)
  have hv1_C'' : v₁ ∈ C''.vertSet :=
    (SimpleCycle.mem_vertSet_ofWalk_iff _ hcyc).mpr (.tail _ (Walk.start_mem_support _))
  rcases p with ⟨x, hx⟩ | C
  · rw [cycleQuotientFiber_nonCyclic, Set.mem_singleton_iff] at hu₁
    change u₁ = x at hu₁
    exact hx (mem_cycleVertSet_iff.mpr ⟨C'', hu₁ ▸ hu1_C''⟩)
  · rw [cycleQuotientFiber_cyclic] at hu₁
    have hC_ne : C'' ≠ C := fun h ↦ Set.disjoint_right.mp hdisj_fib hv₁
      ((cycleQuotientFiber_cyclic G _).symm ▸ (h ▸ hv1_C''))
    exact Set.disjoint_left.mp ((pairwiseDisjointCycles_iff.mp hdisj) C'' C hC_ne) hu1_C'' hu₁

/-- If `(cycleQuotient G).IsPendant (.cyclic C)` under `PairwiseDisjointCycles G`, then `C` is a
pendant cycle of `G`. -/
theorem isPendantCycle_of_isPendant_cycleQuotient {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdisj : PairwiseDisjointCycles G)
    [DecidableRel (cycleQuotient G).Adj] {C : SimpleCycle G}
    (hp : (cycleQuotient G).IsPendant (.cyclic C)) :
    IsPendantCycle G C := by
  classical
  have hchord := isChordless_of_pairwiseDisjointCycles hdisj C
  obtain ⟨q, hq, hq_uniq⟩ := hp.existsUnique_adj
  obtain ⟨hq_ne, u, hu_fib, v, hv_fib, huv⟩ := cycleQuotient_adj_iff.mp hq
  rw [cycleQuotientFiber_cyclic] at hu_fib
  have hdeg_ind : ∀ w : C.vertSet, (G.induce C.vertSet).degree w = 2 := fun w ↦ by
    obtain ⟨eC⟩ := C.nonempty_cycleGraph_iso_induce hchord
    rw [← eC.symm.degree_eq]
    exact cycleGraph_degree_eq_two C.three_le_length _
  have hnbr_sub : ∀ w ∈ C.vertSet, ∀ z : V, G.Adj w z →
      z ∈ C.vertSet ∨ (w = u ∧ z = v) := fun w hw z hwz ↦ by
    by_cases hzC : z ∈ C.vertSet
    · exact Or.inl hzC
    · right
      let rz := repVert (G := G) z
      have hrz_fib : z ∈ cycleQuotientFiber G rz := mem_cycleQuotientFiber_repVert z
      have hne_rz : CycleQuotientVert.cyclic C ≠ rz := fun h ↦
        hzC (by rw [← cycleQuotientFiber_cyclic G C, h]; exact hrz_fib)
      have hadj_rz : (cycleQuotient G).Adj (.cyclic C) rz :=
        cycleQuotient_adj_iff.mpr ⟨hne_rz, w, (cycleQuotientFiber_cyclic G C).symm ▸ hw,
          z, hrz_fib, hwz⟩
      have hrz_eq : rz = q := hq_uniq rz hadj_rz
      exact unique_adj_between_cycleQuotientFiber hdisj hq_ne
        ((cycleQuotientFiber_cyclic G C).symm ▸ hw) ((cycleQuotientFiber_cyclic G C).symm ▸ hu_fib)
        (hrz_eq ▸ hrz_fib) hv_fib hwz huv
  have hv_not : v ∉ C.vertSet := fun hvC ↦
    Set.disjoint_right.mp (disjoint_cycleQuotientFiber_of_ne hdisj hq_ne) hv_fib
      ((cycleQuotientFiber_cyclic G C).symm ▸ hvC)
  refine isPendantCycle_iff.mpr ⟨hchord, u, hu_fib, ?_, ?_⟩
  · let C_nbr : Finset V :=
      ((G.induce C.vertSet).neighborFinset ⟨u, hu_fib⟩).map ⟨Subtype.val, Subtype.val_injective⟩
    have hsub_u : G.neighborFinset u = insert v C_nbr := by
      ext z
      rw [G.mem_neighborFinset, Finset.mem_insert, Finset.mem_map]
      constructor
      · intro huz
        rcases hnbr_sub u hu_fib z huz with hzC | ⟨_, rfl⟩
        · exact Or.inr ⟨⟨z, hzC⟩, ((G.induce C.vertSet).mem_neighborFinset _ _).mpr huz, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨⟨z, hzC⟩, hmem, rfl⟩)
        · exact huv
        · exact ((G.induce C.vertSet).mem_neighborFinset _ _).mp hmem
    have hv_not_C : v ∉ C_nbr := fun hmem ↦ by
      obtain ⟨⟨z, hzC⟩, _, rfl⟩ := Finset.mem_map.mp hmem
      exact hv_not hzC
    rw [← G.card_neighborFinset_eq_degree, hsub_u, Finset.card_insert_of_notMem hv_not_C,
      Finset.card_map, card_neighborFinset_eq_degree, hdeg_ind ⟨u, hu_fib⟩]
  · intro w hw hwu
    let C_nbr : Finset V :=
      ((G.induce C.vertSet).neighborFinset ⟨w, hw⟩).map ⟨Subtype.val, Subtype.val_injective⟩
    have heq_w : G.neighborFinset w = C_nbr := by
      ext z
      rw [G.mem_neighborFinset, Finset.mem_map]
      constructor
      · intro hwz
        rcases hnbr_sub w hw z hwz with hzC | ⟨heq, _⟩
        · exact ⟨⟨z, hzC⟩, ((G.induce C.vertSet).mem_neighborFinset _ _).mpr hwz, rfl⟩
        · exact absurd heq hwu
      · rintro ⟨⟨z, hzC⟩, hmem, rfl⟩
        exact ((G.induce C.vertSet).mem_neighborFinset _ _).mp hmem
    rw [← G.card_neighborFinset_eq_degree, heq_w, Finset.card_map, card_neighborFinset_eq_degree,
      hdeg_ind ⟨w, hw⟩]

private lemma isTree_exists_isPendant_of_two_le_card {W : Type*} [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree) (hcard2 : 2 ≤ Fintype.card W) :
    ∃ x : W, T.IsPendant x := by
  by_contra! hnopend
  have hdeg_pos : ∀ x : W, 1 ≤ T.degree x := fun x ↦ by
    obtain ⟨y, hy⟩ : ∃ y : W, y ≠ x := by
      by_contra! huniq
      have : Fintype.card W ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (huniq a).trans (huniq b).symm
      omega
    obtain ⟨w, hw⟩ := (hT.connected x y).exists_isPath
    cases w with
    | nil => exact absurd rfl hy
    | @cons _ z _ hxz _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨z, (T.mem_neighborFinset x z).mpr hxz⟩
  have hdeg2 : ∀ x : W, 2 ≤ T.degree x := fun x ↦ by
    have h1 := hdeg_pos x
    have hne : T.degree x ≠ 1 := fun h ↦ hnopend x (isPendant_iff.mpr h)
    omega
  have hhand := T.sum_degrees_eq_twice_card_edges
  have hsum : ∑ x : W, 2 ≤ ∑ x : W, T.degree x := Finset.sum_le_sum fun x _ ↦ hdeg2 x
  have hedge : T.edgeFinset.card + 1 = Fintype.card W := by
    classical
    simpa only [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] using
      hT.ncard_edgeSet_add_one
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

/-- Dichotomy for connected graphs with pairwise vertex-disjoint cycles and at least one cycle:
`G` has a pendant vertex, or a pendant cycle, or is itself a single cycle `cycleGraph C.length`. -/
theorem exists_isPendant_or_isPendantCycle_or_iso_cycleGraph_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected)
    (hdisj : PairwiseDisjointCycles G) (hnot : ¬ G.IsAcyclic) :
    (∃ u : V, G.IsPendant u) ∨ (∃ C : SimpleCycle G, IsPendantCycle G C) ∨
      (∃ C : SimpleCycle G, Nonempty (G ≃g cycleGraph C.length)) := by
  by_cases hpend : ∃ u : V, G.IsPendant u
  · exact Or.inl hpend
  · push Not at hpend
    right
    have _ : DecidableRel (cycleQuotient G).Adj := Classical.decRel _
    have hT := isTree_cycleQuotient_of_connected hConn hdisj
    by_cases hcard2 : 2 ≤ Fintype.card (CycleQuotientVert G)
    · obtain ⟨p, hp⟩ := isTree_exists_isPendant_of_two_le_card hT hcard2
      rcases p with ⟨v, hv⟩ | C
      · exfalso
        have h1 : (cycleQuotient G).degree (.nonCyclic ⟨v, hv⟩) = 1 := isPendant_iff.mp hp
        have hle := (degree_le_degree_cycleQuotient_of_not_mem hv).trans_eq h1
        have hpos : 0 < G.degree v := by
          have hp' : 0 < (cycleQuotient G).degree (.nonCyclic ⟨v, hv⟩) := h1 ▸ Nat.zero_lt_one
          rw [← (cycleQuotient G).card_neighborFinset_eq_degree, Finset.card_pos] at hp'
          obtain ⟨q, hq⟩ := hp'
          obtain ⟨_, a, ha, b, _, hab⟩ :=
            cycleQuotient_adj_iff.mp (((cycleQuotient G).mem_neighborFinset _ _).mp hq)
          rw [cycleQuotientFiber_nonCyclic, Set.mem_singleton_iff] at ha
          subst ha
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset _ _).mpr hab⟩
        exact hpend v (isPendant_iff.mpr (by omega))
      · exact Or.inl ⟨C, isPendantCycle_of_isPendant_cycleQuotient hdisj hp⟩
    · right
      rw [isAcyclic_iff_forall_not_isCycle] at hnot
      push Not at hnot
      obtain ⟨u₀, c₀, hc₀⟩ := hnot
      let C := SimpleCycle.ofWalk c₀ hc₀
      have huniv : ∀ x : V, x ∈ C.vertSet := fun x ↦ by
        have hrep : repVert (G := G) x = .cyclic C :=
          Fintype.card_le_one_iff.mp (by omega) (repVert (G := G) x) (.cyclic C)
        have hx := mem_cycleQuotientFiber_repVert (G := G) x
        rwa [hrep, cycleQuotientFiber_cyclic] at hx
      let hiso : G ≃g G.induce C.vertSet :=
        ⟨⟨fun x ↦ ⟨x, huniv x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
      obtain ⟨eC⟩ :=
        C.nonempty_cycleGraph_iso_induce (isChordless_of_pairwiseDisjointCycles hdisj C)
      exact ⟨C, ⟨hiso.trans eC.symm⟩⟩

/-- Every connected graph in `𝔊` (`IsClassG`) contains either a pendant vertex or a pendant cycle.
-/
theorem exists_isPendant_or_isPendantCycle_of_isClassG_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hConn : G.Connected) (hG : IsClassG G) :
    (∃ u : V, G.IsPendant u) ∨ (∃ C : SimpleCycle G, IsPendantCycle G C) := by
  obtain ⟨hnot, hdisj, hnot_unions⟩ := isClassG_iff.mp hG
  rcases exists_isPendant_or_isPendantCycle_or_iso_cycleGraph_of_connected hConn hdisj hnot with
    h | h | ⟨C, ⟨eC⟩⟩
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    refine hnot_unions fun c ↦ Or.inr ⟨C.length, C.three_le_length, ?_⟩
    obtain ⟨u₀, hu₀⟩ := c.exists_rep
    have hc_univ : ∀ v : V, v ∈ c := fun v ↦ by
      rw [← hu₀]
      exact ConnectedComponent.sound (hConn v u₀)
    let hiso : c.toSimpleGraph ≃g G :=
      ⟨⟨Subtype.val, fun v ↦ ⟨v, hc_univ v⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
        fun {a b} ↦ c.toSimpleGraph_adj a.2 b.2⟩
    exact ⟨hiso.trans eC⟩

private lemma exists_bridge_of_isPendantCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {C : SimpleCycle G} (hC : IsPendantCycle G C) :
    ∃ u ∈ C.vertSet, ∃ v ∉ C.vertSet, G.Adj u v ∧
      ∀ w ∈ C.vertSet, ∀ z ∉ C.vertSet, G.Adj w z ↔ w = u ∧ z = v := by
  classical
  obtain ⟨hchord, u, hu, hdeg3, hdeg2⟩ := isPendantCycle_iff.mp hC
  have hdeg_ind : ∀ w : C.vertSet, (G.induce C.vertSet).degree w = 2 := fun w ↦ by
    obtain ⟨eC⟩ := C.nonempty_cycleGraph_iso_induce hchord
    rw [← eC.symm.degree_eq]
    exact cycleGraph_degree_eq_two C.three_le_length _
  let C_nbr : V → Finset V := fun w ↦
    if hw : w ∈ C.vertSet then
      ((G.induce C.vertSet).neighborFinset ⟨w, hw⟩).map ⟨Subtype.val, Subtype.val_injective⟩
    else ∅
  have hC_nbr_sub : ∀ w ∈ C.vertSet, C_nbr w ⊆ G.neighborFinset w := fun w hw z hz ↦ by
    simp only [C_nbr, hw, ↓reduceDIte, Finset.mem_map] at hz
    obtain ⟨⟨z', _⟩, hmem, rfl⟩ := hz
    exact (G.mem_neighborFinset w z').mpr (((G.induce C.vertSet).mem_neighborFinset _ _).mp hmem)
  have hC_nbr_card : ∀ w ∈ C.vertSet, (C_nbr w).card = 2 := fun w hw ↦ by
    simp only [C_nbr, hw, ↓reduceDIte, Finset.card_map, card_neighborFinset_eq_degree]
    exact hdeg_ind ⟨w, hw⟩
  have hdiff_card : (G.neighborFinset u \ C_nbr u).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card (hC_nbr_sub u hu)
    rw [G.card_neighborFinset_eq_degree, hdeg3, hC_nbr_card u hu] at this
    omega
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hv_mem : v ∈ G.neighborFinset u \ C_nbr u := by rw [hv_eq]; exact Finset.mem_singleton_self v
  have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (Finset.mem_sdiff.mp hv_mem).1
  have hv_not_C : v ∉ C.vertSet := fun hvC ↦ (Finset.mem_sdiff.mp hv_mem).2 (by
    simp only [C_nbr, hu, ↓reduceDIte, Finset.mem_map]
    exact ⟨⟨v, hvC⟩, ((G.induce C.vertSet).mem_neighborFinset _ _).mpr huv, rfl⟩)
  refine ⟨u, hu, v, hv_not_C, huv, fun w hw z hz ↦ ⟨fun hwz ↦ ?_, ?_⟩⟩
  · by_cases hwu : w = u
    · refine ⟨hwu, ?_⟩
      subst hwu
      have hz_mem : z ∈ G.neighborFinset w \ C_nbr w := Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset w z).mpr hwz, fun hm ↦ by
          simp only [C_nbr, hw, ↓reduceDIte, Finset.mem_map] at hm
          obtain ⟨⟨z', hz'⟩, _, rfl⟩ := hm
          exact hz hz'⟩
      rw [hv_eq, Finset.mem_singleton] at hz_mem
      exact hz_mem
    · exfalso
      have heq_w : G.neighborFinset w = C_nbr w := Finset.eq_of_subset_of_card_le
        (fun a ha ↦ by_contra fun hnot ↦ by
          have := (G.mem_neighborFinset w a).mp ha
          have hsub' : C_nbr w ⊆ G.neighborFinset w := hC_nbr_sub w hw
          have hcard' : (C_nbr w).card = 2 := hC_nbr_card w hw
          have := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨ha, hsub'⟩)
          rw [Finset.card_insert_of_notMem hnot, hcard', G.card_neighborFinset_eq_degree,
            hdeg2 w hw hwu] at this
          omega)
        (by rw [G.card_neighborFinset_eq_degree, hdeg2 w hw hwu, hC_nbr_card w hw])
      have hz_in : z ∈ C_nbr w := heq_w ▸ ((G.mem_neighborFinset w z).mpr hwz)
      simp only [C_nbr, hw, ↓reduceDIte, Finset.mem_map] at hz_in
      obtain ⟨⟨z', hz'⟩, _, rfl⟩ := hz_in
      exact hz hz'
  · rintro ⟨rfl, rfl⟩
    exact huv

/-- Decompose a graph `G` with a pendant cycle `C` as `joinByEdge C_G (G - C) u v` together with
pullback of the unit gain `φ`. -/
theorem iso_joinByEdge_of_isPendantCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (φ : G.UnitGain) {C : SimpleCycle G} (hC : IsPendantCycle G C) :
    ∃ (u : C.vertSet) (v : (C.vertSetᶜ : Set V)) (z : Circle)
      (iso : joinByEdge (G.induce C.vertSet) (G.induce (C.vertSetᶜ : Set V)) u v ≃g G),
      φ.pullback iso.toHom =
        joinByEdgeGain (unitGainInduce φ C.vertSet) (unitGainInduce φ (C.vertSetᶜ : Set V))
          u v z := by
  classical
  obtain ⟨u, hu, v, hv, huv, hbridge⟩ := exists_bridge_of_isPendantCycle hC
  let u' : C.vertSet := ⟨u, hu⟩
  let v' : (C.vertSetᶜ : Set V) := ⟨v, hv⟩
  let eqv : (C.vertSet : Set V) ⊕ (C.vertSetᶜ : Set V) ≃ V :=
    { toFun := fun | .inl x => x.1 | .inr y => y.1
      invFun := fun x ↦ if hx : x ∈ C.vertSet then .inl ⟨x, hx⟩ else .inr ⟨x, hx⟩
      left_inv := fun
        | .inl x => by simp [x.2]
        | .inr y => by have hy : y.1 ∉ C.vertSet := y.2; simp [hy]
      right_inv := fun x ↦ by by_cases hx : x ∈ C.vertSet <;> simp [hx] }
  let iso : joinByEdge (G.induce C.vertSet) (G.induce (C.vertSetᶜ : Set V)) u' v' ≃g G :=
    { toEquiv := eqv
      map_rel_iff' := by
        rintro (a | a) (b | b)
        · simp [eqv]
        · simp only [joinByEdge_adj_inl_inr, Equiv.coe_fn_mk, eqv]
          exact ⟨fun hab ↦ have hb := (hbridge a.1 a.2 b.1 b.2).mp hab
              ⟨Subtype.ext hb.1, Subtype.ext hb.2⟩,
            fun ⟨ha, hb⟩ ↦ by subst ha hb; exact huv⟩
        · simp only [joinByEdge_adj_inr_inl, Equiv.coe_fn_mk, eqv]
          exact ⟨fun hab ↦ have hb := (hbridge b.1 b.2 a.1 a.2).mp hab.symm
              ⟨Subtype.ext hb.2, Subtype.ext hb.1⟩,
            fun ⟨ha, hb⟩ ↦ by subst ha hb; exact huv.symm⟩
        · simp [eqv] }
  refine ⟨u', v', φ.toFun u v huv, iso, UnitGain.ext_apply_iff.mpr fun a b hab ↦ ?_⟩
  rcases a with a | a <;> rcases b with b | b
  · have h' : (G.induce C.vertSet).Adj a b := (joinByEdge_adj_inl_inl _ _ _ _ a b).mp hab
    rw [UnitGain.pullback_apply, joinByEdgeGain_apply_inl_inl]
    exact (unitGainInduce_apply φ C.vertSet h').symm
  · obtain ⟨ha, hb⟩ := (joinByEdge_adj_inl_inr _ _ _ _ a b).mp hab
    have h₁ : a.1 = u := congrArg Subtype.val ha
    have h₂ : b.1 = v := congrArg Subtype.val hb
    rw [UnitGain.pullback_apply, joinByEdgeGain_apply_inl_inr]
    subst h₁ h₂; rfl
  · obtain ⟨ha, hb⟩ := (joinByEdge_adj_inr_inl _ _ _ _ a b).mp hab
    have h₁ : a.1 = v := congrArg Subtype.val ha
    have h₂ : b.1 = u := congrArg Subtype.val hb
    rw [UnitGain.pullback_apply, joinByEdgeGain_apply_inr_inl]
    change φ.toFun a.1 b.1 _ = (φ.toFun u v huv)⁻¹
    subst h₁ h₂
    exact φ.apply_symm huv
  · have h' : (G.induce (C.vertSet : Set V)ᶜ).Adj a b :=
      (joinByEdge_adj_inr_inr _ _ _ _ a b).mp hab
    rw [UnitGain.pullback_apply, joinByEdgeGain_apply_inr_inr]
    exact (unitGainInduce_apply φ (C.vertSet : Set V)ᶜ h').symm

end CycleQuotientPendantDichotomy

end Papers.arxiv_2108_01443

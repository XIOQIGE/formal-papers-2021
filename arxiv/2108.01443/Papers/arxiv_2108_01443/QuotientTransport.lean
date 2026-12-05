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

public import Papers.arxiv_2108_01443.PendantCycleReduction

/-!
# Cycle and Cycle-Quotient Transport Under Isomorphisms and Disjoint Sums

This module develops graph-isomorphism and disjoint-sum transport for simple cycles, cycle
types, cycle quotients `T_G`, and `F(G)`-disjoint maximum matchings, supporting Lemma 3.8 and
Theorems 3.9–3.12 of Lu and Wu (*Inertia indices of a complex unit gain graph in terms of
matching number*, `arXiv:2108.01443v1`), all inside `Papers.arxiv_2108_01443`.

## Main declarations

1. **Cycle-graph simple-cycle basics**:
   `simpleCycle_cycleGraph_vertSet_eq_univ`, `exists_isCycle_cycleGraph`,
   `subsingleton_simpleCycle_cycleGraph`.
2. **Isomorphism transport**:
   `mapSimpleCycleIso`, `mem_vertSet_mapSimpleCycleIso`, `mem_cycleVertSet_iso_iff`,
   `pairwiseDisjointCycles_iso_iff`, `cycleType_mapSimpleCycleIso`,
   `forall_cycleType_pullback_iso_iff`, `cycleQuotient_congr`,
   `maxMatchingSize_cycleQuotient_eq_compl_iso_iff`,
   `exists_maxMatching_disjoint_cycleIncidentEdgeSet_iso_iff`.
3. **Disjoint-sum transport**:
   `simpleCycleSumEquiv`, `mem_cycleVertSet_sum_inl`, `mem_cycleVertSet_sum_inr`,
   `pairwiseDisjointCycles_sum_iff`, `forall_cycleType_unitGainSum_iff`,
   `cycleQuotient_sum_iso`, `maxMatchingSize_cycleQuotient_eq_compl_sum_iff`,
   `exists_compl_sum_iso_of_not_connected`.

## Source correspondence

Supports Lemma 3.8 (`\label{le:3.8}`, `main.tex:358-376`) and Theorems 3.9–3.12
(`main.tex:377-551`) of `main.tex`.

## Formalization notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2108_01443

/-! ### 1. Isomorphism and Disjoint-Sum Cycle / Quotient Transport -/

section IsomorphismAndSumTransport

private abbrev mapSym2Emb {V W : Type*} (f : V ↪ W) : Sym2 V ↪ Sym2 W :=
  ⟨Sym2.map f, Sym2.map.injective f.injective⟩

private lemma cycleGraph_degree_eq_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

/-- Every simple cycle in `cycleGraph n` (`3 ≤ n`) spans all vertices. -/
theorem simpleCycle_cycleGraph_vertSet_eq_univ {n : ℕ} (hn : 3 ≤ n)
    (γ : SimpleCycle (cycleGraph n)) : γ.vertSet = Set.univ := by
  classical
  have hdeg2 : ∀ i : Fin n, (cycleGraph n).degree i = 2 :=
    fun i ↦ cycleGraph_degree_eq_two hn i
  have hstep : ∀ {i j : Fin n}, (cycleGraph n).Adj i j → i ∈ γ.vertSet → j ∈ γ.vertSet :=
    fun {i j} hij hi ↦ by
      obtain ⟨e, he, hie⟩ := γ.mem_vertSet_iff.mp hi
      have hcard := γ.card_edges_incident_of_mem ⟨e, he, hie⟩
      let S : Finset (Fin n) := Finset.univ.filter fun w ↦ s(i, w) ∈ γ.edges
      have hsub : S ⊆ (cycleGraph n).neighborFinset i := fun w hw ↦
        ((cycleGraph n).mem_neighborFinset i w).mpr
          (γ.edges_subset_edgeSet (Finset.mem_filter.mp hw).2)
      have hcard_S : S.card = 2 := by
        rw [← hcard]
        refine Finset.card_bij (fun w _ ↦ s(i, w))
          (fun w hw ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hw).2, Sym2.mem_mk_left _ _⟩)
          (fun w₁ hw₁ w₂ hw₂ heq ↦ by
            have hadj := ((cycleGraph n).mem_neighborFinset i w₁).mp (hsub hw₁)
            rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
            · exact h
            · exact absurd h hadj.ne.symm)
          fun f hf ↦ by
            obtain ⟨hf_ed, hif⟩ := Finset.mem_filter.mp hf
            induction f using Sym2.ind with | _ a b =>
            rcases Sym2.mem_iff.mp hif with rfl | rfl
            · exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ed⟩, rfl⟩
            · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.eq_swap ▸ hf_ed⟩,
                Sym2.eq_swap⟩
      have heq : S = (cycleGraph n).neighborFinset i := Finset.eq_of_subset_of_card_le hsub
        (by rw [hcard_S, card_neighborFinset_eq_degree, hdeg2 i])
      have hj_in : j ∈ S := heq ▸ ((cycleGraph n).mem_neighborFinset i j).mpr hij
      exact γ.mem_vertSet_iff.mpr
        ⟨s(i, j), (Finset.mem_filter.mp hj_in).2, Sym2.mem_mk_right _ _⟩
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    subst hm; exact connected_cycleGraph_add_one
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  have hu : u ∈ (SimpleCycle.ofWalk c hc).vertSet :=
    (SimpleCycle.mem_vertSet_ofWalk_iff c hc).mpr (Walk.start_mem_support _)
  exact Set.eq_univ_iff_forall.mpr fun j ↦ by
    obtain ⟨p⟩ := hconn u j
    suffices ∀ {a b : Fin n} (q : (cycleGraph n).Walk a b),
        a ∈ (SimpleCycle.ofWalk c hc).vertSet → b ∈ (SimpleCycle.ofWalk c hc).vertSet from
      this p hu
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y _ hxy _ ih => exact fun hx ↦ ih (hstep hxy hx)

/-- `cycleGraph n` (`3 ≤ n`) contains at least one cycle walk. -/
theorem exists_isCycle_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    ∃ (u : Fin n) (c : (cycleGraph n).Walk u u), c.IsCycle := by
  classical
  have hnot_acyc : ¬ (cycleGraph n).IsAcyclic := not_isAcyclic_of_card_le_card_edgeFinset
    (by obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; subst hm
        exact connected_cycleGraph_add_one)
    (by
      have hhand := (cycleGraph n).sum_degrees_eq_twice_card_edges
      have hdeg : ∑ x : Fin n, (cycleGraph n).degree x = 2 * n := by
        calc ∑ x : Fin n, (cycleGraph n).degree x
            = ∑ _x : Fin n, 2 := Finset.sum_congr rfl fun x _ ↦ cycleGraph_degree_eq_two hn x
          _ = 2 * n := by simp [mul_comm]
      rw [Fintype.card_fin]; omega)
  rw [isAcyclic_iff_forall_not_isCycle] at hnot_acyc; push Not at hnot_acyc
  exact hnot_acyc

/-- `SimpleCycle (cycleGraph n)` (`3 ≤ n`) is a subsingleton. -/
theorem subsingleton_simpleCycle_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    Subsingleton (SimpleCycle (cycleGraph n)) := by
  classical
  have hcyc : (cycleGraph n).cyclomaticNumber = 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hhand := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
    have hdeg :
        ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 * Fintype.card (Fin (m + 3)) :=
      (Finset.sum_congr rfl fun _ _ ↦ cycleGraph_degree_three_le).trans (by simp [mul_comm])
    have hconn : (cycleGraph (m + 3)).Connected := connected_cycleGraph_add_one
    have hc := hconn.cyclomaticNumber_eq
    omega
  exact subsingleton_simpleCycle_of_cyclomaticNumber_eq_one (cycleGraph n) hcyc

private def mapSimpleCycle {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (C : SimpleCycle G₁) : SimpleCycle G₂ :=
  ⟨C.edges.map (mapSym2Emb e.toEquiv.toEmbedding), by
    classical
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    refine ⟨e u, c.map e.toHom, hc.map e.injective, fun f ↦ ?_⟩
    rw [Finset.mem_map, Walk.edges_map, List.mem_map]
    exact exists_congr fun a ↦ and_congr (SimpleCycle.mem_edges_ofWalk_iff c hc a) Iff.rfl⟩

private lemma mapSimpleCycle_symm_self {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (C : SimpleCycle G₁) :
    mapSimpleCycle e.symm (mapSimpleCycle e C) = C := by
  refine SimpleCycle.ext (Finset.ext fun f ↦ ?_)
  simp only [mapSimpleCycle, SimpleCycle.edges_mk, Finset.mem_map]
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    induction a using Sym2.ind
    simpa [mapSym2Emb] using ha
  · refine ⟨mapSym2Emb e.toEquiv.toEmbedding f, ⟨f, hf, rfl⟩, ?_⟩
    induction f using Sym2.ind
    simp [mapSym2Emb]

/-- Canonical equivalence between `SimpleCycle G₁` and `SimpleCycle G₂` induced by `G₁ ≃g G₂`. -/
def mapSimpleCycleIso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : SimpleCycle G₁ ≃ SimpleCycle G₂ where
  toFun := mapSimpleCycle e
  invFun := mapSimpleCycle e.symm
  left_inv := mapSimpleCycle_symm_self e
  right_inv := mapSimpleCycle_symm_self e.symm

/-- Vertex-set membership for `mapSimpleCycleIso`. -/
@[simp]
theorem mem_vertSet_mapSimpleCycleIso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (C : SimpleCycle G₁) (x : W) :
    x ∈ (mapSimpleCycleIso e C).vertSet ↔ e.symm x ∈ C.vertSet := by
  rw [SimpleCycle.mem_vertSet_iff, SimpleCycle.mem_vertSet_iff,
    show (mapSimpleCycleIso e C).edges = C.edges.map (mapSym2Emb e.toEquiv.toEmbedding) from rfl]
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, hxf⟩
    obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.mp hxf
    exact ⟨f, hf, by simpa [← hyx] using hy⟩
  · rintro ⟨f, hf, hxf⟩
    exact ⟨mapSym2Emb e.toEquiv.toEmbedding f, ⟨f, hf, rfl⟩,
      Sym2.mem_map.mpr ⟨e.symm x, hxf, e.apply_symm_apply x⟩⟩

/-- Graph isomorphisms preserve `cycleVertSet`. -/
theorem mem_cycleVertSet_iso_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (x : V) : x ∈ cycleVertSet G₁ ↔ e x ∈ cycleVertSet G₂ := by
  simp only [mem_cycleVertSet_iff]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨mapSimpleCycleIso e C, (mem_vertSet_mapSimpleCycleIso e C (e x)).mpr
      (by simpa using hC)⟩,
    fun ⟨C', hC'⟩ ↦ ⟨(mapSimpleCycleIso e).symm C', by
      have h := (mem_vertSet_mapSimpleCycleIso e ((mapSimpleCycleIso e).symm C') (e x)).mp
      rw [(mapSimpleCycleIso e).apply_symm_apply] at h
      simpa using h hC'⟩⟩

/-- Graph isomorphisms preserve `PairwiseDisjointCycles`. -/
theorem pairwiseDisjointCycles_iso_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : PairwiseDisjointCycles G₁ ↔ PairwiseDisjointCycles G₂ := by
  rw [pairwiseDisjointCycles_iff, pairwiseDisjointCycles_iff]
  constructor
  · intro h C₁ C₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hdisj := h ((mapSimpleCycleIso e).symm C₁) ((mapSimpleCycleIso e).symm C₂)
      ((mapSimpleCycleIso e).symm.injective.ne hne)
    have h₁ : e.symm x ∈ ((mapSimpleCycleIso e).symm C₁).vertSet := by
      have hm := mem_vertSet_mapSimpleCycleIso e ((mapSimpleCycleIso e).symm C₁) x
      rw [(mapSimpleCycleIso e).apply_symm_apply] at hm
      exact hm.mp hx₁
    have h₂ : e.symm x ∈ ((mapSimpleCycleIso e).symm C₂).vertSet := by
      have hm := mem_vertSet_mapSimpleCycleIso e ((mapSimpleCycleIso e).symm C₂) x
      rw [(mapSimpleCycleIso e).apply_symm_apply] at hm
      exact hm.mp hx₂
    exact Set.disjoint_left.mp hdisj h₁ h₂
  · intro h C₁ C₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hdisj := h (mapSimpleCycleIso e C₁) (mapSimpleCycleIso e C₂)
      ((mapSimpleCycleIso e).injective.ne hne)
    have h₁ : e x ∈ (mapSimpleCycleIso e C₁).vertSet :=
      (mem_vertSet_mapSimpleCycleIso e C₁ (e x)).mpr (by simpa using hx₁)
    have h₂ : e x ∈ (mapSimpleCycleIso e C₂).vertSet :=
      (mem_vertSet_mapSimpleCycleIso e C₂ (e x)).mpr (by simpa using hx₂)
    exact Set.disjoint_left.mp hdisj h₁ h₂

/-- Pullback along a graph isomorphism transports `cycleType` via `mapSimpleCycleIso`. -/
theorem cycleType_mapSimpleCycleIso {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (φ : G₂.UnitGain) (C : SimpleCycle G₁) :
    cycleType (φ.pullback e.toHom) C = cycleType φ (mapSimpleCycleIso e C) := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have heq : mapSimpleCycleIso e (SimpleCycle.ofWalk c hc) =
      SimpleCycle.ofWalk (c.map e.toHom) (hc.map e.injective) := by
    refine SimpleCycle.ext (Finset.ext fun f ↦ ?_)
    rw [show (mapSimpleCycleIso e (SimpleCycle.ofWalk c hc)).edges =
        (SimpleCycle.ofWalk c hc).edges.map (mapSym2Emb e.toEquiv.toEmbedding) from rfl,
      Finset.mem_map, SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map]
    exact exists_congr fun a ↦ and_congr (SimpleCycle.mem_edges_ofWalk_iff c hc a) Iff.rfl
  rw [heq]
  exact cycleType_pullback_embedding e.toEmbedding φ c hc

/-- Universal cycle-type predicates are invariant under pullback along a graph isomorphism. -/
theorem forall_cycleType_pullback_iso_iff {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (φ : G₂.UnitGain) (P : CycleType → Prop) :
    (∀ C : SimpleCycle G₁, P (cycleType (φ.pullback e.toHom) C)) ↔
      ∀ C' : SimpleCycle G₂, P (cycleType φ C') := by
  constructor
  · intro h C'
    have hC := h ((mapSimpleCycleIso e).symm C')
    rwa [cycleType_mapSimpleCycleIso, (mapSimpleCycleIso e).apply_symm_apply] at hC
  · intro h C
    rw [cycleType_mapSimpleCycleIso]
    exact h (mapSimpleCycleIso e C)

/-- Graph isomorphisms induce isomorphisms of cycle-quotient graphs `T_G`. -/
def cycleQuotient_congr {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) : cycleQuotient G₁ ≃g cycleQuotient G₂ := by
  let toFun : CycleQuotientVert G₁ → CycleQuotientVert G₂ := fun
    | .nonCyclic v => .nonCyclic ⟨e v.1, fun h ↦ v.2 ((mem_cycleVertSet_iso_iff e v.1).mpr h)⟩
    | .cyclic C => .cyclic (mapSimpleCycleIso e C)
  let invFun : CycleQuotientVert G₂ → CycleQuotientVert G₁ := fun
    | .nonCyclic w =>
        .nonCyclic ⟨e.symm w.1, fun h ↦ w.2 (by simpa using (mem_cycleVertSet_iso_iff e _).mp h)⟩
    | .cyclic C' => .cyclic ((mapSimpleCycleIso e).symm C')
  have hleft : Function.LeftInverse invFun toFun := fun
    | .nonCyclic v => congrArg CycleQuotientVert.nonCyclic (Subtype.ext (e.symm_apply_apply v.1))
    | .cyclic C => congrArg CycleQuotientVert.cyclic ((mapSimpleCycleIso e).symm_apply_apply C)
  have hright : Function.RightInverse invFun toFun := fun
    | .nonCyclic w => congrArg CycleQuotientVert.nonCyclic (Subtype.ext (e.apply_symm_apply w.1))
    | .cyclic C' => congrArg CycleQuotientVert.cyclic ((mapSimpleCycleIso e).apply_symm_apply C')
  have hfib : ∀ (p : CycleQuotientVert G₁) (y : W),
      y ∈ cycleQuotientFiber G₂ (toFun p) ↔ e.symm y ∈ cycleQuotientFiber G₁ p := fun p y ↦ by
    rcases p with v | C
    · simp only [toFun, cycleQuotientFiber_nonCyclic, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by rw [h, e.symm_apply_apply], fun h ↦ by rw [← h, e.apply_symm_apply]⟩
    · simp only [toFun, cycleQuotientFiber_cyclic]
      exact mem_vertSet_mapSimpleCycleIso e C y
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun {p q} ↦ ?_⟩
  simp only [Equiv.coe_fn_mk, cycleQuotient_adj_iff]
  constructor
  · rintro ⟨hne, x', hx', y', hy', hadj⟩
    refine ⟨fun h ↦ hne (congrArg toFun h), e.symm x', (hfib p x').mp hx',
      e.symm y', (hfib q y').mp hy', e.symm.map_rel_iff.mpr hadj⟩
  · rintro ⟨hne, x, hx, y, hy, hadj⟩
    refine ⟨fun h ↦ hne (hleft.injective h), e x, ?_, e y, ?_, e.map_rel_iff.mpr hadj⟩
    · rw [hfib]; simpa using hx
    · rw [hfib]; simpa using hy

/-- Graph isomorphisms preserve `m(T_G) = m(G - O(G))`. -/
theorem maxMatchingSize_cycleQuotient_eq_compl_iso_iff {V W : Type*} [Finite V] [Finite W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    [Fintype ((cycleVertSet G₁)ᶜ : Set V)] [Fintype ((cycleVertSet G₂)ᶜ : Set W)] :
    (cycleQuotient G₁).maxMatchingSize = (G₁.induce (cycleVertSet G₁)ᶜ).maxMatchingSize ↔
      (cycleQuotient G₂).maxMatchingSize = (G₂.induce (cycleVertSet G₂)ᶜ).maxMatchingSize := by
  have hT := maxMatchingSize_congr (cycleQuotient_congr e)
  let hG : G₁.induce (cycleVertSet G₁)ᶜ ≃g G₂.induce (cycleVertSet G₂)ᶜ :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, fun h ↦ hx ((mem_cycleVertSet_iso_iff e x).mpr h)⟩
      invFun := fun ⟨y, hy⟩ ↦
        ⟨e.symm y, fun h ↦ hy (by simpa using (mem_cycleVertSet_iso_iff e _).mp h)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := e.map_rel_iff }
  have hO := maxMatchingSize_congr hG
  rw [hT, hO]

private lemma exists_maxMatching_disjoint_cycleIncidentEdgeSet_mp {A B : Type*}
    [Fintype A] [Fintype B] {GA : SimpleGraph A} {GB : SimpleGraph B} (f : GA ≃g GB) :
    (∃ M : Finset (Sym2 A), GA.IsMatchingSet (M : Set (Sym2 A)) ∧ M.card = GA.maxMatchingSize ∧
        Disjoint (M : Set (Sym2 A)) (cycleIncidentEdgeSet GA)) →
      (∃ M : Finset (Sym2 B), GB.IsMatchingSet (M : Set (Sym2 B)) ∧ M.card = GB.maxMatchingSize ∧
        Disjoint (M : Set (Sym2 B)) (cycleIncidentEdgeSet GB)) := by
  classical
  rintro ⟨M, hM, hcard, hdisj⟩
  let g := mapSym2Emb f.toEquiv.toEmbedding
  refine ⟨M.map g, isMatchingSet_map_emb f.toEmbedding hM,
    by rw [Finset.card_map, hcard, maxMatchingSize_congr f], ?_⟩
  rw [Set.disjoint_left]
  rintro _ heM heF
  obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp heM)
  obtain ⟨_, C', ⟨u', hu', hu'e⟩, ⟨v', hv', hv'e⟩⟩ := mem_cycleIncidentEdgeSet_iff.mp heF
  obtain ⟨u, hu_e, rfl⟩ := Sym2.mem_map.mp hu'e
  obtain ⟨v, hv_e, rfl⟩ := Sym2.mem_map.mp hv'e
  let C := (mapSimpleCycleIso f).symm C'
  have hmem_C : ∀ x : A, x ∈ C.vertSet ↔ f x ∈ C'.vertSet := fun x ↦ by
    have hm := mem_vertSet_mapSimpleCycleIso f C (f x)
    rw [(mapSimpleCycleIso f).apply_symm_apply, f.symm_apply_apply] at hm
    exact hm.symm
  exact Set.disjoint_left.mp hdisj he' (mem_cycleIncidentEdgeSet_iff.mpr
    ⟨hM.1 he', C, ⟨u, (hmem_C u).mpr hu', hu_e⟩, ⟨v, fun h ↦ hv' ((hmem_C v).mp h), hv_e⟩⟩)

/-- Graph isomorphisms preserve existence of a maximum matching disjoint from `F(G)`. -/
theorem exists_maxMatching_disjoint_cycleIncidentEdgeSet_iso_iff {V W : Type*}
    [Fintype V] [Fintype W] {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    (∃ M : Finset (Sym2 V), G₁.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = G₁.maxMatchingSize ∧
        Disjoint (M : Set (Sym2 V)) (cycleIncidentEdgeSet G₁)) ↔
      (∃ M : Finset (Sym2 W), G₂.IsMatchingSet (M : Set (Sym2 W)) ∧
        M.card = G₂.maxMatchingSize ∧
        Disjoint (M : Set (Sym2 W)) (cycleIncidentEdgeSet G₂)) :=
  ⟨exists_maxMatching_disjoint_cycleIncidentEdgeSet_mp e,
   exists_maxMatching_disjoint_cycleIncidentEdgeSet_mp e.symm⟩

private lemma walk_mem_support_inl_of_sum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {a : V₁} {x : V₁ ⊕ V₂} (w : (G₁ ⊕g G₂).Walk (.inl a) x) :
    (∃ b, x = .inl b) ∧ ∀ z ∈ w.support, ∃ z₁, z = .inl z₁ := by
  suffices ∀ {p q : V₁ ⊕ V₂} (w : (G₁ ⊕g G₂).Walk p q), (∃ a, p = .inl a) →
      (∃ b, q = .inl b) ∧ ∀ z ∈ w.support, ∃ z₁, z = .inl z₁ from
    this w ⟨a, rfl⟩
  intro p q w hp
  induction w with
  | nil =>
    obtain ⟨a, rfl⟩ := hp
    refine ⟨⟨a, rfl⟩, fun _ hz ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact ⟨a, hz⟩
  | @cons p' v y huv q ih =>
    obtain ⟨a, rfl⟩ := hp
    rcases v with b | b
    · obtain ⟨hx, hsupp⟩ := ih ⟨b, rfl⟩
      refine ⟨hx, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hq
      · exact ⟨_, rfl⟩
      · exact hsupp z hq
    · simp at huv

private lemma walk_mem_support_inr_of_sum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {a : V₂} {x : V₁ ⊕ V₂} (w : (G₁ ⊕g G₂).Walk (.inr a) x) :
    (∃ b, x = .inr b) ∧ ∀ z ∈ w.support, ∃ z₂, z = .inr z₂ := by
  suffices ∀ {p q : V₁ ⊕ V₂} (w : (G₁ ⊕g G₂).Walk p q), (∃ a, p = .inr a) →
      (∃ b, q = .inr b) ∧ ∀ z ∈ w.support, ∃ z₂, z = .inr z₂ from
    this w ⟨a, rfl⟩
  intro p q w hp
  induction w with
  | nil =>
    obtain ⟨a, rfl⟩ := hp
    refine ⟨⟨a, rfl⟩, fun _ hz ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact ⟨a, hz⟩
  | @cons p' v y huv q ih =>
    obtain ⟨a, rfl⟩ := hp
    rcases v with b | b
    · simp at huv
    · obtain ⟨hx, hsupp⟩ := ih ⟨b, rfl⟩
      refine ⟨hx, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hq
      · exact ⟨_, rfl⟩
      · exact hsupp z hq

private def embSumInl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁ ↪g (G₁ ⊕g G₂) :=
  ⟨⟨Sum.inl, Sum.inl_injective⟩, Iff.rfl⟩

private def embSumInr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₂ ↪g (G₁ ⊕g G₂) :=
  ⟨⟨Sum.inr, Sum.inr_injective⟩, Iff.rfl⟩

private def mapCycleSumInl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (C : SimpleCycle G₁) : SimpleCycle (G₁ ⊕g G₂) :=
  ⟨C.edges.map (mapSym2Emb (embSumInl G₁ G₂).toEmbedding), by
    classical
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    refine ⟨Sum.inl u, c.map (embSumInl G₁ G₂).toHom, hc.map Sum.inl_injective, fun e ↦ ?_⟩
    rw [Finset.mem_map]
    change (∃ a ∈ (SimpleCycle.ofWalk c hc).edges, Sym2.map Sum.inl a = e) ↔
      e ∈ (c.map (embSumInl G₁ G₂).toHom).edges
    rw [Walk.edges_map, List.mem_map]
    exact exists_congr fun a ↦ and_congr (SimpleCycle.mem_edges_ofWalk_iff c hc a) Iff.rfl⟩

private def mapCycleSumInr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (C : SimpleCycle G₂) : SimpleCycle (G₁ ⊕g G₂) :=
  ⟨C.edges.map (mapSym2Emb (embSumInr G₁ G₂).toEmbedding), by
    classical
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    refine ⟨Sum.inr u, c.map (embSumInr G₁ G₂).toHom, hc.map Sum.inr_injective, fun e ↦ ?_⟩
    rw [Finset.mem_map]
    change (∃ a ∈ (SimpleCycle.ofWalk c hc).edges, Sym2.map Sum.inr a = e) ↔
      e ∈ (c.map (embSumInr G₁ G₂).toHom).edges
    rw [Walk.edges_map, List.mem_map]
    exact exists_congr fun a ↦ and_congr (SimpleCycle.mem_edges_ofWalk_iff c hc a) Iff.rfl⟩

private lemma mapCycleSum_bijective {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    Function.Bijective (Sum.elim (mapCycleSumInl (G₂ := G₂)) (mapCycleSumInr (G₁ := G₁))) := by
  classical
  constructor
  · rintro (C₁ | C₁) (C₂ | C₂) h
    · congr 1
      exact SimpleCycle.ext (Finset.map_injective (mapSym2Emb (embSumInl G₁ G₂).toEmbedding)
        (congrArg SimpleCycle.edges h))
    · obtain ⟨u, c, hc, rfl⟩ := C₁.exists_ofWalk_eq
      have h' : mapCycleSumInl (G₂ := G₂) (SimpleCycle.ofWalk c hc) = mapCycleSumInr C₂ := h
      have he : s(Sum.inl u, Sum.inl (c.getVert 1)) ∈ (mapCycleSumInl (G₂ := G₂)
          (SimpleCycle.ofWalk c hc)).edges := by
        rw [mapCycleSumInl, SimpleCycle.edges_mk, Finset.mem_map]
        refine ⟨s(u, c.getVert 1), (SimpleCycle.mem_edges_ofWalk_iff c hc _).mpr ?_, rfl⟩
        have hlen := three_le_length_of_isCycle hc
        cases c with
        | nil => simp at hlen
        | cons _ _ => simp
      rw [h', mapCycleSumInr, SimpleCycle.edges_mk, Finset.mem_map] at he
      obtain ⟨e', _, heq⟩ := he
      induction e' using Sym2.ind
      obtain ⟨h1, _⟩ | ⟨h1, _⟩ := Sym2.eq_iff.mp heq <;> cases h1
    · obtain ⟨u, c, hc, rfl⟩ := C₁.exists_ofWalk_eq
      have h' : mapCycleSumInr (G₁ := G₁) (SimpleCycle.ofWalk c hc) = mapCycleSumInl C₂ := h
      have he : s(Sum.inr u, Sum.inr (c.getVert 1)) ∈ (mapCycleSumInr (G₁ := G₁)
          (SimpleCycle.ofWalk c hc)).edges := by
        rw [mapCycleSumInr, SimpleCycle.edges_mk, Finset.mem_map]
        refine ⟨s(u, c.getVert 1), (SimpleCycle.mem_edges_ofWalk_iff c hc _).mpr ?_, rfl⟩
        have hlen := three_le_length_of_isCycle hc
        cases c with
        | nil => simp at hlen
        | cons _ _ => simp
      rw [h', mapCycleSumInl, SimpleCycle.edges_mk, Finset.mem_map] at he
      obtain ⟨e', _, heq⟩ := he
      induction e' using Sym2.ind
      obtain ⟨h1, _⟩ | ⟨h1, _⟩ := Sym2.eq_iff.mp heq <;> cases h1
    · congr 1
      exact SimpleCycle.ext (Finset.map_injective (mapSym2Emb (embSumInr G₁ G₂).toEmbedding)
        (congrArg SimpleCycle.edges h))
  · intro C
    obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
    rcases u with u₁ | u₂
    · have hsupp := (walk_mem_support_inl_of_sum c).2
      let c₁ := c.induce (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂)) fun z hz ↦
        let ⟨a, ha⟩ := hsupp z hz; ⟨a, ha.symm⟩
      let isoInl : (G₁ ⊕g G₂).induce (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂)) ≃g G₁ :=
        { toFun := fun ⟨_, hx⟩ ↦ Classical.choose hx
          invFun := fun a ↦ ⟨.inl a, ⟨a, rfl⟩⟩
          left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (Classical.choose_spec hx)
          right_inv := fun a ↦
            Sum.inl.inj (Classical.choose_spec (⟨a, rfl⟩ : Sum.inl a ∈ Set.range Sum.inl))
          map_rel_iff' := by
            rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
            have h1 := Classical.choose_spec hx₁
            have h2 := Classical.choose_spec hx₂
            change G₁.Adj (Classical.choose hx₁) (Classical.choose hx₂) ↔
              (G₁ ⊕g G₂).Adj x₁ x₂
            have hadj : (G₁ ⊕g G₂).Adj x₁ x₂ ↔
                G₁.Adj (Classical.choose hx₁) (Classical.choose hx₂) := by
              conv_lhs => rw [← h1, ← h2]
              exact Iff.rfl
            exact hadj.symm }
      let c₁' := c₁.map isoInl.toHom
      have hc₁' : c₁'.IsCycle :=
        (Walk.IsCycle.of_map (by rw [Walk.map_induce]; exact hc)).map isoInl.injective
      refine ⟨.inl (SimpleCycle.ofWalk c₁' hc₁'), SimpleCycle.ext (Finset.ext fun e ↦ ?_)⟩
      have hed : c₁'.edges.map (Sym2.map Sum.inl) = c.edges := by
        calc c₁'.edges.map (Sym2.map Sum.inl)
            = c₁.edges.map (Sym2.map Sum.inl ∘ Sym2.map isoInl.toHom) := by
              rw [show c₁' = c₁.map isoInl.toHom from rfl, Walk.edges_map, List.map_map]
          _ = c₁.edges.map (Sym2.map (Embedding.induce (Set.range Sum.inl)).toHom) := by
              refine List.map_congr_left fun a _ ↦ ?_
              induction a using Sym2.ind with | _ x y =>
              change s(Sum.inl (Classical.choose x.2), Sum.inl (Classical.choose y.2)) =
                s(x.1, y.1)
              rw [Classical.choose_spec x.2, Classical.choose_spec y.2]
          _ = (c₁.map (Embedding.induce (Set.range Sum.inl)).toHom).edges :=
              (Walk.edges_map _ _).symm
          _ = c.edges := congrArg Walk.edges (c.map_induce _)
      simp only [Sum.elim_inl, mapCycleSumInl, SimpleCycle.edges_mk, Finset.mem_map,
        SimpleCycle.mem_edges_ofWalk_iff, ← hed, List.mem_map]
      exact exists_congr fun a ↦ Iff.rfl
    · have hsupp := (walk_mem_support_inr_of_sum c).2
      let c₂ := c.induce (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)) fun z hz ↦
        let ⟨a, ha⟩ := hsupp z hz; ⟨a, ha.symm⟩
      let isoInr : (G₁ ⊕g G₂).induce (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)) ≃g G₂ :=
        { toFun := fun ⟨_, hx⟩ ↦ Classical.choose hx
          invFun := fun a ↦ ⟨.inr a, ⟨a, rfl⟩⟩
          left_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (Classical.choose_spec hx)
          right_inv := fun a ↦
            Sum.inr.inj (Classical.choose_spec (⟨a, rfl⟩ : Sum.inr a ∈ Set.range Sum.inr))
          map_rel_iff' := by
            rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
            have h1 := Classical.choose_spec hx₁
            have h2 := Classical.choose_spec hx₂
            change G₂.Adj (Classical.choose hx₁) (Classical.choose hx₂) ↔
              (G₁ ⊕g G₂).Adj x₁ x₂
            have hadj : (G₁ ⊕g G₂).Adj x₁ x₂ ↔
                G₂.Adj (Classical.choose hx₁) (Classical.choose hx₂) := by
              conv_lhs => rw [← h1, ← h2]
              exact Iff.rfl
            exact hadj.symm }
      let c₂' := c₂.map isoInr.toHom
      have hc₂' : c₂'.IsCycle :=
        (Walk.IsCycle.of_map (by rw [Walk.map_induce]; exact hc)).map isoInr.injective
      refine ⟨.inr (SimpleCycle.ofWalk c₂' hc₂'), SimpleCycle.ext (Finset.ext fun e ↦ ?_)⟩
      have hed : c₂'.edges.map (Sym2.map Sum.inr) = c.edges := by
        calc c₂'.edges.map (Sym2.map Sum.inr)
            = c₂.edges.map (Sym2.map Sum.inr ∘ Sym2.map isoInr.toHom) := by
              rw [show c₂' = c₂.map isoInr.toHom from rfl, Walk.edges_map, List.map_map]
          _ = c₂.edges.map (Sym2.map (Embedding.induce (Set.range Sum.inr)).toHom) := by
              refine List.map_congr_left fun a _ ↦ ?_
              induction a using Sym2.ind with | _ x y =>
              change s(Sum.inr (Classical.choose x.2), Sum.inr (Classical.choose y.2)) =
                s(x.1, y.1)
              rw [Classical.choose_spec x.2, Classical.choose_spec y.2]
          _ = (c₂.map (Embedding.induce (Set.range Sum.inr)).toHom).edges :=
              (Walk.edges_map _ _).symm
          _ = c.edges := congrArg Walk.edges (c.map_induce _)
      simp only [Sum.elim_inr, mapCycleSumInr, SimpleCycle.edges_mk, Finset.mem_map,
        SimpleCycle.mem_edges_ofWalk_iff, ← hed, List.mem_map]
      exact exists_congr fun a ↦ Iff.rfl

/-- Canonical equivalence between `SimpleCycle (G₁ ⊕g G₂)` and `SimpleCycle G₁ ⊕ SimpleCycle G₂`.
-/
noncomputable def simpleCycleSumEquiv {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) : SimpleCycle (G₁ ⊕g G₂) ≃ SimpleCycle G₁ ⊕ SimpleCycle G₂ :=
  (Equiv.ofBijective _ (mapCycleSum_bijective G₁ G₂)).symm

private lemma simpleCycleSumEquiv_symm_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (C : SimpleCycle G₁) :
    (simpleCycleSumEquiv G₁ G₂).symm (.inl C) = mapCycleSumInl C := rfl

private lemma simpleCycleSumEquiv_symm_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (C : SimpleCycle G₂) :
    (simpleCycleSumEquiv G₁ G₂).symm (.inr C) = mapCycleSumInr C := rfl

private lemma mem_vertSet_mapCycleSumInl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (C : SimpleCycle G₁) (x : V₁ ⊕ V₂) :
    x ∈ (mapCycleSumInl (G₂ := G₂) C).vertSet ↔ ∃ a ∈ C.vertSet, x = .inl a := by
  simp only [SimpleCycle.mem_vertSet_iff]
  rw [show (mapCycleSumInl (G₂ := G₂) C).edges =
      C.edges.map (mapSym2Emb (embSumInl G₁ G₂).toEmbedding) from rfl]
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hxe⟩
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hxe
    exact ⟨a, ⟨e, he, ha⟩, rfl⟩
  · rintro ⟨a, ⟨e, he, ha⟩, rfl⟩
    exact ⟨mapSym2Emb (embSumInl G₁ G₂).toEmbedding e, ⟨e, he, rfl⟩,
      Sym2.mem_map.mpr ⟨a, ha, rfl⟩⟩

private lemma mem_vertSet_mapCycleSumInr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (C : SimpleCycle G₂) (x : V₁ ⊕ V₂) :
    x ∈ (mapCycleSumInr (G₁ := G₁) C).vertSet ↔ ∃ b ∈ C.vertSet, x = .inr b := by
  simp only [SimpleCycle.mem_vertSet_iff]
  rw [show (mapCycleSumInr (G₁ := G₁) C).edges =
      C.edges.map (mapSym2Emb (embSumInr G₁ G₂).toEmbedding) from rfl]
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hxe⟩
    obtain ⟨b, hb, rfl⟩ := Sym2.mem_map.mp hxe
    exact ⟨b, ⟨e, he, hb⟩, rfl⟩
  · rintro ⟨b, ⟨e, he, hb⟩, rfl⟩
    exact ⟨mapSym2Emb (embSumInr G₁ G₂).toEmbedding e, ⟨e, he, rfl⟩,
      Sym2.mem_map.mpr ⟨b, hb, rfl⟩⟩

/-- Vertex-set membership for the left inclusion into `simpleCycleSumEquiv`. -/
@[simp]
theorem mem_vertSet_simpleCycleSumEquiv_symm_inl {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (C : SimpleCycle G₁) (x : V₁ ⊕ V₂) :
    x ∈ ((simpleCycleSumEquiv G₁ G₂).symm (.inl C)).vertSet ↔ ∃ a ∈ C.vertSet, x = .inl a :=
  mem_vertSet_mapCycleSumInl C x

/-- Vertex-set membership for the right inclusion into `simpleCycleSumEquiv`. -/
@[simp]
theorem mem_vertSet_simpleCycleSumEquiv_symm_inr {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (C : SimpleCycle G₂) (x : V₁ ⊕ V₂) :
    x ∈ ((simpleCycleSumEquiv G₁ G₂).symm (.inr C)).vertSet ↔ ∃ b ∈ C.vertSet, x = .inr b :=
  mem_vertSet_mapCycleSumInr C x

/-- Left-vertex membership in `cycleVertSet (G₁ ⊕g G₂)`. -/
theorem mem_cycleVertSet_sum_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (u : V₁) : Sum.inl u ∈ cycleVertSet (G₁ ⊕g G₂) ↔ u ∈ cycleVertSet G₁ := by
  simp only [mem_cycleVertSet_iff]
  constructor
  · rintro ⟨C, huC⟩
    have hC := (simpleCycleSumEquiv G₁ G₂).symm_apply_apply C
    rcases h : simpleCycleSumEquiv G₁ G₂ C with C₁ | C₂ <;> rw [h] at hC
    · rw [← hC, simpleCycleSumEquiv_symm_inl, mem_vertSet_mapCycleSumInl] at huC
      obtain ⟨a, ha, heq⟩ := huC
      exact ⟨C₁, Sum.inl.inj heq ▸ ha⟩
    · rw [← hC, simpleCycleSumEquiv_symm_inr, mem_vertSet_mapCycleSumInr] at huC
      obtain ⟨_, _, heq⟩ := huC; cases heq
  · rintro ⟨C₁, huC₁⟩
    exact ⟨mapCycleSumInl C₁, (mem_vertSet_mapCycleSumInl C₁ _).mpr ⟨u, huC₁, rfl⟩⟩

/-- Right-vertex membership in `cycleVertSet (G₁ ⊕g G₂)`. -/
theorem mem_cycleVertSet_sum_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (v : V₂) : Sum.inr v ∈ cycleVertSet (G₁ ⊕g G₂) ↔ v ∈ cycleVertSet G₂ := by
  simp only [mem_cycleVertSet_iff]
  constructor
  · rintro ⟨C, hvC⟩
    have hC := (simpleCycleSumEquiv G₁ G₂).symm_apply_apply C
    rcases h : simpleCycleSumEquiv G₁ G₂ C with C₁ | C₂ <;> rw [h] at hC
    · rw [← hC, simpleCycleSumEquiv_symm_inl, mem_vertSet_mapCycleSumInl] at hvC
      obtain ⟨_, _, heq⟩ := hvC; cases heq
    · rw [← hC, simpleCycleSumEquiv_symm_inr, mem_vertSet_mapCycleSumInr] at hvC
      obtain ⟨b, hb, heq⟩ := hvC
      exact ⟨C₂, Sum.inr.inj heq ▸ hb⟩
  · rintro ⟨C₂, hvC₂⟩
    exact ⟨mapCycleSumInr C₂, (mem_vertSet_mapCycleSumInr C₂ _).mpr ⟨v, hvC₂, rfl⟩⟩

/-- `PairwiseDisjointCycles (G₁ ⊕g G₂)` holds iff both summands have pairwise disjoint cycles. -/
theorem pairwiseDisjointCycles_sum_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} :
    PairwiseDisjointCycles (G₁ ⊕g G₂) ↔ PairwiseDisjointCycles G₁ ∧ PairwiseDisjointCycles G₂ := by
  rw [pairwiseDisjointCycles_iff, pairwiseDisjointCycles_iff, pairwiseDisjointCycles_iff]
  constructor
  · intro h
    refine ⟨fun C₁ C₂ hne ↦ Set.disjoint_left.mpr fun x h1 h2 ↦ ?_,
      fun C₁ C₂ hne ↦ Set.disjoint_left.mpr fun x h1 h2 ↦ ?_⟩
    · have hne' : mapCycleSumInl (G₂ := G₂) C₁ ≠ mapCycleSumInl (G₂ := G₂) C₂ := fun heq ↦
        hne ((simpleCycleSumEquiv G₁ G₂).symm.injective heq |> Sum.inl.inj)
      exact Set.disjoint_left.mp (h _ _ hne')
        ((mem_vertSet_mapCycleSumInl C₁ _).mpr ⟨x, h1, rfl⟩)
        ((mem_vertSet_mapCycleSumInl C₂ _).mpr ⟨x, h2, rfl⟩)
    · have hne' : mapCycleSumInr (G₁ := G₁) C₁ ≠ mapCycleSumInr (G₁ := G₁) C₂ := fun heq ↦
        hne ((simpleCycleSumEquiv G₁ G₂).symm.injective heq |> Sum.inr.inj)
      exact Set.disjoint_left.mp (h _ _ hne')
        ((mem_vertSet_mapCycleSumInr C₁ _).mpr ⟨x, h1, rfl⟩)
        ((mem_vertSet_mapCycleSumInr C₂ _).mpr ⟨x, h2, rfl⟩)
  · rintro ⟨h₁, h₂⟩ C₁ C₂ hne
    rw [← (simpleCycleSumEquiv G₁ G₂).symm_apply_apply C₁,
      ← (simpleCycleSumEquiv G₁ G₂).symm_apply_apply C₂]
    rcases hC₁ : simpleCycleSumEquiv G₁ G₂ C₁ with A₁ | B₁ <;>
      rcases hC₂ : simpleCycleSumEquiv G₁ G₂ C₂ with A₂ | B₂
    · have hne' : A₁ ≠ A₂ := fun heq ↦ hne ((simpleCycleSumEquiv G₁ G₂).injective
        (hC₁.trans ((congrArg Sum.inl heq).trans hC₂.symm)))
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [simpleCycleSumEquiv_symm_inl, mem_vertSet_mapCycleSumInl] at hx1 hx2
      obtain ⟨a, ha1, rfl⟩ := hx1; obtain ⟨a', ha2, heq⟩ := hx2
      exact Set.disjoint_left.mp (h₁ _ _ hne') ha1 (Sum.inl.inj heq ▸ ha2)
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [simpleCycleSumEquiv_symm_inl, mem_vertSet_mapCycleSumInl] at hx1
      rw [simpleCycleSumEquiv_symm_inr, mem_vertSet_mapCycleSumInr] at hx2
      obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, heq⟩ := hx2; cases heq
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [simpleCycleSumEquiv_symm_inr, mem_vertSet_mapCycleSumInr] at hx1
      rw [simpleCycleSumEquiv_symm_inl, mem_vertSet_mapCycleSumInl] at hx2
      obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, heq⟩ := hx2; cases heq
    · have hne' : B₁ ≠ B₂ := fun heq ↦ hne ((simpleCycleSumEquiv G₁ G₂).injective
        (hC₁.trans ((congrArg Sum.inr heq).trans hC₂.symm)))
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [simpleCycleSumEquiv_symm_inr, mem_vertSet_mapCycleSumInr] at hx1 hx2
      obtain ⟨b, hb1, rfl⟩ := hx1; obtain ⟨b', hb2, heq⟩ := hx2
      exact Set.disjoint_left.mp (h₂ _ _ hne') hb1 (Sum.inr.inj heq ▸ hb2)

private lemma cycleType_mapCycleSumInl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) (C : SimpleCycle G₁) :
    cycleType (unitGainSum φ₁ φ₂) (mapCycleSumInl (G₂ := G₂) C) = cycleType φ₁ C := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have heq : mapCycleSumInl (G₂ := G₂) (SimpleCycle.ofWalk c hc) =
      SimpleCycle.ofWalk (c.map (embSumInl G₁ G₂).toHom) (hc.map Sum.inl_injective) := by
    refine SimpleCycle.ext (Finset.ext fun e ↦ ?_)
    dsimp only [mapCycleSumInl]
    rw [SimpleCycle.edges_mk, Finset.mem_map, SimpleCycle.mem_edges_ofWalk_iff]
    change (∃ a ∈ (SimpleCycle.ofWalk c hc).edges, Sym2.map Sum.inl a = e) ↔
      e ∈ (c.map (embSumInl G₁ G₂).toHom).edges
    rw [Walk.edges_map, List.mem_map]
    exact exists_congr fun a ↦ and_congr (SimpleCycle.mem_edges_ofWalk_iff c hc a) Iff.rfl
  have hpb : (unitGainSum φ₁ φ₂).pullback (embSumInl G₁ G₂).toHom = φ₁ :=
    UnitGain.ext_apply_iff.mpr fun _ _ _ ↦ by
      rw [UnitGain.pullback_apply]
      exact unitGainSum_apply_inl φ₁ φ₂ _
  rw [heq, ← cycleType_pullback_embedding (embSumInl G₁ G₂) (unitGainSum φ₁ φ₂) c hc, hpb]

private lemma cycleType_mapCycleSumInr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) (C : SimpleCycle G₂) :
    cycleType (unitGainSum φ₁ φ₂) (mapCycleSumInr (G₁ := G₁) C) = cycleType φ₂ C := by
  classical
  obtain ⟨u, c, hc, rfl⟩ := C.exists_ofWalk_eq
  have heq : mapCycleSumInr (G₁ := G₁) (SimpleCycle.ofWalk c hc) =
      SimpleCycle.ofWalk (c.map (embSumInr G₁ G₂).toHom) (hc.map Sum.inr_injective) := by
    refine SimpleCycle.ext (Finset.ext fun e ↦ ?_)
    dsimp only [mapCycleSumInr]
    rw [SimpleCycle.edges_mk, Finset.mem_map, SimpleCycle.mem_edges_ofWalk_iff]
    change (∃ a ∈ (SimpleCycle.ofWalk c hc).edges, Sym2.map Sum.inr a = e) ↔
      e ∈ (c.map (embSumInr G₁ G₂).toHom).edges
    rw [Walk.edges_map, List.mem_map]
    exact exists_congr fun a ↦ and_congr (SimpleCycle.mem_edges_ofWalk_iff c hc a) Iff.rfl
  have hpb : (unitGainSum φ₁ φ₂).pullback (embSumInr G₁ G₂).toHom = φ₂ :=
    UnitGain.ext_apply_iff.mpr fun _ _ _ ↦ by
      rw [UnitGain.pullback_apply]
      exact unitGainSum_apply_inr φ₁ φ₂ _
  rw [heq, ← cycleType_pullback_embedding (embSumInr G₁ G₂) (unitGainSum φ₁ φ₂) c hc, hpb]

/-- Universal cycle-type conditions split across `unitGainSum φ₁ φ₂`. -/
theorem forall_cycleType_unitGainSum_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ₁ : G₁.UnitGain) (φ₂ : G₂.UnitGain) (P : CycleType → Prop) :
    (∀ C : SimpleCycle (G₁ ⊕g G₂), P (cycleType (unitGainSum φ₁ φ₂) C)) ↔
      (∀ C₁ : SimpleCycle G₁, P (cycleType φ₁ C₁)) ∧
        (∀ C₂ : SimpleCycle G₂, P (cycleType φ₂ C₂)) := by
  constructor
  · intro h
    refine ⟨fun C₁ ↦ ?_, fun C₂ ↦ ?_⟩
    · rw [← cycleType_mapCycleSumInl φ₁ φ₂ C₁]; exact h _
    · rw [← cycleType_mapCycleSumInr φ₁ φ₂ C₂]; exact h _
  · rintro ⟨h₁, h₂⟩ C
    rw [← (simpleCycleSumEquiv G₁ G₂).symm_apply_apply C]
    rcases simpleCycleSumEquiv G₁ G₂ C with C₁ | C₂
    · rw [simpleCycleSumEquiv_symm_inl, cycleType_mapCycleSumInl]; exact h₁ C₁
    · rw [simpleCycleSumEquiv_symm_inr, cycleType_mapCycleSumInr]; exact h₂ C₂

/-- Cycle quotient of `G₁ ⊕g G₂` is canonically isomorphic to
`cycleQuotient G₁ ⊕g cycleQuotient G₂`. -/
noncomputable def cycleQuotient_sum_iso {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) :
    cycleQuotient (G₁ ⊕g G₂) ≃g cycleQuotient G₁ ⊕g cycleQuotient G₂ := by
  let toFun : CycleQuotientVert (G₁ ⊕g G₂) →
      CycleQuotientVert G₁ ⊕ CycleQuotientVert G₂ := fun
    | .nonCyclic ⟨.inl a, ha⟩ =>
        .inl (.nonCyclic ⟨a, fun h ↦ ha ((mem_cycleVertSet_sum_inl a).mpr h)⟩)
    | .nonCyclic ⟨.inr b, hb⟩ =>
        .inr (.nonCyclic ⟨b, fun h ↦ hb ((mem_cycleVertSet_sum_inr b).mpr h)⟩)
    | .cyclic C => match simpleCycleSumEquiv G₁ G₂ C with
        | .inl C₁ => .inl (.cyclic C₁)
        | .inr C₂ => .inr (.cyclic C₂)
  let invFun : CycleQuotientVert G₁ ⊕ CycleQuotientVert G₂ →
      CycleQuotientVert (G₁ ⊕g G₂) := fun
    | .inl (.nonCyclic a) =>
        .nonCyclic ⟨.inl a.1, fun h ↦ a.2 ((mem_cycleVertSet_sum_inl a.1).mp h)⟩
    | .inr (.nonCyclic b) =>
        .nonCyclic ⟨.inr b.1, fun h ↦ b.2 ((mem_cycleVertSet_sum_inr b.1).mp h)⟩
    | .inl (.cyclic C₁) => .cyclic (mapCycleSumInl C₁)
    | .inr (.cyclic C₂) => .cyclic (mapCycleSumInr C₂)
  have hleft : Function.LeftInverse invFun toFun := fun p ↦ by
    rcases p with ⟨a | b, hab⟩ | C
    · rfl
    · rfl
    · dsimp only [toFun]
      rcases h : simpleCycleSumEquiv G₁ G₂ C with C₁ | C₂
      · dsimp only [invFun]
        have heq := (simpleCycleSumEquiv G₁ G₂).symm_apply_apply C
        rw [h, simpleCycleSumEquiv_symm_inl] at heq
        exact congrArg CycleQuotientVert.cyclic heq
      · dsimp only [invFun]
        have heq := (simpleCycleSumEquiv G₁ G₂).symm_apply_apply C
        rw [h, simpleCycleSumEquiv_symm_inr] at heq
        exact congrArg CycleQuotientVert.cyclic heq
  have hright : Function.RightInverse invFun toFun := fun q ↦ by
    rcases q with (a | C₁) | (b | C₂)
    · rfl
    · dsimp only [invFun, toFun]
      change (match simpleCycleSumEquiv G₁ G₂ ((simpleCycleSumEquiv G₁ G₂).symm (.inl C₁)) with
        | .inl C₁' => Sum.inl (CycleQuotientVert.cyclic C₁')
        | .inr C₂' => Sum.inr (CycleQuotientVert.cyclic C₂')) =
        Sum.inl (CycleQuotientVert.cyclic C₁)
      rw [(simpleCycleSumEquiv G₁ G₂).apply_symm_apply]
    · rfl
    · dsimp only [invFun, toFun]
      change (match simpleCycleSumEquiv G₁ G₂ ((simpleCycleSumEquiv G₁ G₂).symm (.inr C₂)) with
        | .inl C₁' => Sum.inl (CycleQuotientVert.cyclic C₁')
        | .inr C₂' => Sum.inr (CycleQuotientVert.cyclic C₂')) =
        Sum.inr (CycleQuotientVert.cyclic C₂)
      rw [(simpleCycleSumEquiv G₁ G₂).apply_symm_apply]
  have hfib_inv : ∀ q : CycleQuotientVert G₁ ⊕ CycleQuotientVert G₂, ∀ z : V₁ ⊕ V₂,
      z ∈ cycleQuotientFiber (G₁ ⊕g G₂) (invFun q) ↔
        match q, z with
        | .inl q₁, .inl x => x ∈ cycleQuotientFiber G₁ q₁
        | .inr q₂, .inr y => y ∈ cycleQuotientFiber G₂ q₂
        | _, _ => False := fun q z ↦ by
    rcases q with (a | C₁) | (b | C₂) <;> rcases z with x | y
    · simp [invFun]
    · simp [invFun]
    · simp [invFun, mem_vertSet_mapCycleSumInl]
    · simp [invFun, mem_vertSet_mapCycleSumInl]
    · simp [invFun]
    · simp [invFun]
    · simp [invFun, mem_vertSet_mapCycleSumInr]
    · simp [invFun, mem_vertSet_mapCycleSumInr]
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun {p₁ p₂} ↦ ?_⟩
  have heqv : (cycleQuotient (G₁ ⊕g G₂)).Adj (invFun (toFun p₁)) (invFun (toFun p₂)) ↔
      (cycleQuotient G₁ ⊕g cycleQuotient G₂).Adj (toFun p₁) (toFun p₂) := by
    rcases toFun p₁ with q₁ | q₁ <;> rcases toFun p₂ with q₂ | q₂
    · simp only [sum_adj, cycleQuotient_adj_iff]
      constructor
      · rintro ⟨hne, x, hx, y, hy, hadj⟩
        rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
        · refine ⟨fun h ↦ hne (congrArg _ (congrArg Sum.inl h)), x₁, (hfib_inv _ _).mp hx,
            y₁, (hfib_inv _ _).mp hy, hadj⟩
        · cases hadj
        · cases hadj
        · exact absurd ((hfib_inv (.inl q₁) (.inr x₂)).mp hx) id
      · rintro ⟨hne, x₁, hx₁, y₁, hy₁, hadj⟩
        refine ⟨fun h ↦ hne (Sum.inl.inj (hright.injective h)), .inl x₁,
          (hfib_inv _ _).mpr hx₁, .inl y₁, (hfib_inv _ _).mpr hy₁, hadj⟩
    · simp only [sum_adj, iff_false, cycleQuotient_adj_iff]
      rintro ⟨_, x, hx, y, hy, hadj⟩
      rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
      · exact (hfib_inv (.inr q₂) (.inl y₁)).mp hy
      · cases hadj
      · cases hadj
      · exact (hfib_inv (.inl q₁) (.inr x₂)).mp hx
    · simp only [sum_adj, iff_false, cycleQuotient_adj_iff]
      rintro ⟨_, x, hx, y, hy, hadj⟩
      rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
      · exact (hfib_inv (.inr q₁) (.inl x₁)).mp hx
      · cases hadj
      · cases hadj
      · exact (hfib_inv (.inl q₂) (.inr y₂)).mp hy
    · simp only [sum_adj, cycleQuotient_adj_iff]
      constructor
      · rintro ⟨hne, x, hx, y, hy, hadj⟩
        rcases x with x₁ | x₂ <;> rcases y with y₁ | y₂
        · exact absurd ((hfib_inv (.inr q₁) (.inl x₁)).mp hx) id
        · cases hadj
        · cases hadj
        · refine ⟨fun h ↦ hne (congrArg _ (congrArg Sum.inr h)), x₂, (hfib_inv _ _).mp hx,
            y₂, (hfib_inv _ _).mp hy, hadj⟩
      · rintro ⟨hne, x₂, hx₂, y₂, hy₂, hadj⟩
        refine ⟨fun h ↦ hne (Sum.inr.inj (hright.injective h)), .inr x₂,
          (hfib_inv _ _).mpr hx₂, .inr y₂, (hfib_inv _ _).mpr hy₂, hadj⟩
  rw [hleft p₁, hleft p₂] at heqv
  exact heqv.symm

private def induceComplCycleVertSetSumIso {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) :
    (G₁ ⊕g G₂).induce (cycleVertSet (G₁ ⊕g G₂))ᶜ ≃g
      G₁.induce (cycleVertSet G₁)ᶜ ⊕g G₂.induce (cycleVertSet G₂)ᶜ where
  toFun := fun
    | ⟨.inl a, ha⟩ => .inl ⟨a, fun h ↦ ha ((mem_cycleVertSet_sum_inl a).mpr h)⟩
    | ⟨.inr b, hb⟩ => .inr ⟨b, fun h ↦ hb ((mem_cycleVertSet_sum_inr b).mpr h)⟩
  invFun := fun
    | .inl ⟨a, ha⟩ => ⟨.inl a, fun h ↦ ha ((mem_cycleVertSet_sum_inl a).mp h)⟩
    | .inr ⟨b, hb⟩ => ⟨.inr b, fun h ↦ hb ((mem_cycleVertSet_sum_inr b).mp h)⟩
  left_inv := fun
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, _⟩ => rfl
  right_inv := fun
    | .inl _ => rfl
    | .inr _ => rfl
  map_rel_iff' := by
    rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ <;> simp

/-- The condition `m(T_G) = m(G - O(G))` splits across disjoint sums `G₁ ⊕g G₂`. -/
theorem maxMatchingSize_cycleQuotient_eq_compl_sum_iff {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    [Fintype ((cycleVertSet G₁)ᶜ : Set V₁)] [Fintype ((cycleVertSet G₂)ᶜ : Set V₂)]
    [Fintype ((cycleVertSet (G₁ ⊕g G₂))ᶜ : Set (V₁ ⊕ V₂))] :
    (cycleQuotient (G₁ ⊕g G₂)).maxMatchingSize =
        ((G₁ ⊕g G₂).induce (cycleVertSet (G₁ ⊕g G₂))ᶜ).maxMatchingSize ↔
      (cycleQuotient G₁).maxMatchingSize = (G₁.induce (cycleVertSet G₁)ᶜ).maxMatchingSize ∧
        (cycleQuotient G₂).maxMatchingSize = (G₂.induce (cycleVertSet G₂)ᶜ).maxMatchingSize := by
  classical
  have h1 := maxMatchingSize_induce_compl_cycleVertSet_le_cycleQuotient G₁
  have h2 := maxMatchingSize_induce_compl_cycleVertSet_le_cycleQuotient G₂
  have hT : (cycleQuotient (G₁ ⊕g G₂)).maxMatchingSize =
      (cycleQuotient G₁).maxMatchingSize + (cycleQuotient G₂).maxMatchingSize := by
    have hcongr := maxMatchingSize_congr (cycleQuotient_sum_iso G₁ G₂)
    have hsum := maxMatchingSize_sum (cycleQuotient G₁) (cycleQuotient G₂)
    convert hcongr.trans hsum
  have hO : ((G₁ ⊕g G₂).induce (cycleVertSet (G₁ ⊕g G₂))ᶜ).maxMatchingSize =
      (G₁.induce (cycleVertSet G₁)ᶜ).maxMatchingSize +
        (G₂.induce (cycleVertSet G₂)ᶜ).maxMatchingSize := by
    have hcongr := maxMatchingSize_congr (induceComplCycleVertSetSumIso G₁ G₂)
    have hsum := maxMatchingSize_sum (G₁.induce (cycleVertSet G₁)ᶜ) (G₂.induce (cycleVertSet G₂)ᶜ)
    convert hcongr.trans hsum
  rw [hT, hO]
  omega

/-- Every nonempty disconnected finite graph decomposes into two strictly smaller induced subgraphs
whose disjoint union is isomorphic to the original graph together with its unit gain. -/
theorem exists_compl_sum_iso_of_not_connected {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hnot : ¬ G.Connected) (φ : G.UnitGain) :
    ∃ (S : Set V) (_ : Fintype S) (_ : Fintype (Sᶜ : Set V))
      (iso : G.induce S ⊕g G.induce (Sᶜ : Set V) ≃g G),
      Fintype.card S < Fintype.card V ∧ Fintype.card (Sᶜ : Set V) < Fintype.card V ∧
        φ.pullback iso.toHom =
          unitGainSum (unitGainInduce φ S) (unitGainInduce φ (Sᶜ : Set V)) := by
  classical
  let u₀ : V := Classical.arbitrary V
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, ¬ G.Reachable u₀ v₀ := by
    by_contra! hr
    exact hnot (Connected.mk fun a b ↦ (hr a).symm.trans (hr b))
  let S : Set V := {x : V | G.Reachable u₀ x}
  let _ : Fintype S := Fintype.ofFinite _
  let _ : Fintype (Sᶜ : Set V) := Fintype.ofFinite _
  have hS_lt : Fintype.card S < Fintype.card V :=
    Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective
      (b := v₀) fun ⟨x, hx⟩ ↦ hv₀ (hx ▸ x.2)
  have hSc_lt : Fintype.card (Sᶜ : Set V) < Fintype.card V :=
    Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective
      (b := u₀) fun ⟨x, hx⟩ ↦ x.2 (hx ▸ Reachable.refl u₀)
  let eqv : S ⊕ (Sᶜ : Set V) ≃ V :=
    { toFun := fun | .inl x => x.1 | .inr y => y.1
      invFun := fun x ↦ if hx : x ∈ S then .inl ⟨x, hx⟩ else .inr ⟨x, hx⟩
      left_inv := fun
        | .inl x => by simp [x.2]
        | .inr y => by have hy : y.1 ∉ S := y.2; simp [hy]
      right_inv := fun x ↦ by by_cases hx : x ∈ S <;> simp [hx] }
  let iso : G.induce S ⊕g G.induce (Sᶜ : Set V) ≃g G :=
    { toEquiv := eqv
      map_rel_iff' := by
        rintro (a | a) (b | b)
        · rfl
        · simp only [sum_adj, Equiv.coe_fn_mk, eqv, iff_false]
          intro hadj
          exact b.2 (a.2.trans hadj.reachable)
        · simp only [sum_adj, Equiv.coe_fn_mk, eqv, iff_false]
          intro hadj
          exact a.2 (b.2.trans hadj.symm.reachable)
        · rfl }
  have hpb : φ.pullback iso.toHom =
      unitGainSum (unitGainInduce φ S) (unitGainInduce φ (Sᶜ : Set V)) := by
    refine UnitGain.ext_apply_iff.mpr fun a b hab ↦ ?_
    rcases a with a | a <;> rcases b with b | b
    · have h' : (G.induce S).Adj a b := hab
      rw [UnitGain.pullback_apply, unitGainSum_apply_inl]
      exact (unitGainInduce_apply φ S h').symm
    · cases hab
    · cases hab
    · have h' : (G.induce (Sᶜ : Set V)).Adj a b := hab
      rw [UnitGain.pullback_apply, unitGainSum_apply_inr]
      exact (unitGainInduce_apply φ (Sᶜ : Set V) h').symm
  exact ⟨S, inferInstance, inferInstance, iso, hS_lt, hSc_lt, hpb⟩

end IsomorphismAndSumTransport

end Papers.arxiv_2108_01443

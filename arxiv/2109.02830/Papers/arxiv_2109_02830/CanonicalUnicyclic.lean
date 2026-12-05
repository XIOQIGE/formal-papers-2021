module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "The rank of a signed graph
   in terms of girth", arXiv:2109.02830 (v1), https://arxiv.org/abs/2109.02830. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2109_02830.Defs
public import Papers.arxiv_2109_02830.GraphFamilies
public import Papers.arxiv_2109_02830.PathCyclePendant

/-!
# Canonical Unicyclic Graphs and Girth-Rank Characterization (Lemma 3.7)

This module establishes girth and connectivity properties of `cycleGraph` and
`SimpleGraph.attachPendants`, and formalizes Lemma 3.7 of Yong Lu and Qi Wu, *"The rank of a
signed graph in terms of girth"* (`arXiv:2109.02830v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_02830.cycleGraph_girth`, `isCycleGraph_girth`, `attachPendants_girth`:
  exact girth formulas for cycle graphs and pendant-attached unicyclic graphs.
* `Papers.arxiv_2109_02830.attachPendants_cycleGraph_isCycleGraph_iff`,
  `isCanonicalUnicyclic_not_isAcyclic`, `inCanonicalF2WithOddGaps_inCanonicalF2`: structural lemmas
  for canonical unicyclic classes $F_1$ and $F_2$.
* `Papers.arxiv_2109_02830.lemma_3_7`: a canonical unicyclic signed graph other than a cycle has
  $r(G, \sigma) = g$ if and only if $g$ is even and either $G \in F_1$ or $G \in F_2$ with an odd
  number of cycle vertices between any two consecutive star centers.

## Source correspondence

* Section 3, Lemma 3.7 (`\label{le:3.7}`, lines 325–340) of
  `The_rank_of_a_signed_graph_in_terms_of_girth.tex`, `arXiv:2109.02830v1`.
-/

public section

namespace Papers.arxiv_2109_02830

open SimpleGraph

/-! ### 1. Girth of Cycle Graphs and `attachPendants` -/

section CycleAndPendantGirth

private lemma cycleGraph_step_eq_one_or_neg_one {m : ℕ} {u v : Fin (m + 3)}
    (hadj : (cycleGraph (m + 3)).Adj u v) : v - u = 1 ∨ v - u = -1 := by
  change (cycleGraph ((m + 1) + 2)).Adj u v at hadj
  rw [cycleGraph_adj] at hadj
  rcases hadj with h | h
  · right
    rw [← neg_sub u v]
    exact congrArg Neg.neg (Fin.ext (by simpa [Fin.ext_iff] using h))
  · left
    exact Fin.ext (by simpa [Fin.ext_iff] using h)

private lemma cycleGraph_walk_step_const (m : ℕ) {a : Fin (m + 3)}
    {c : (cycleGraph (m + 3)).Walk a a} (hc : c.IsCycle) :
    ∀ i : ℕ, i < c.length →
      c.getVert (i + 1) - c.getVert i = c.getVert 1 - c.getVert 0 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ k ih =>
    have hk : k < c.length := Nat.lt_of_succ_lt hi
    have hprev := ih hk
    have hadj0 := cycleGraph_step_eq_one_or_neg_one (c.adj_getVert_succ hk)
    have hadj1 := cycleGraph_step_eq_one_or_neg_one (c.adj_getVert_succ hi)
    have hdiff : c.getVert (k + 2) ≠ c.getVert k := by
      intro heq
      have hlen : 3 ≤ c.length := hc.three_le_length
      by_cases hlt : k + 2 < c.length
      · have hk2_mem : k + 2 ∈ {i | i ≤ c.length - 1} := by simp; omega
        have hk_mem : k ∈ {i | i ≤ c.length - 1} := by simp; omega
        have hidx := hc.getVert_injOn' hk2_mem hk_mem heq
        omega
      · have hk2 : k + 2 = c.length := by omega
        rw [hk2, Walk.getVert_length] at heq
        have heq0 : c.getVert 0 = c.getVert k := (Walk.getVert_zero (w := c)).trans heq
        have h0_mem : 0 ∈ {i | i ≤ c.length - 1} := by simp
        have hk_mem : k ∈ {i | i ≤ c.length - 1} := by simp; omega
        have hidx := hc.getVert_injOn' h0_mem hk_mem heq0
        omega
    have heq_step : ∀ {d₁ d₂ : Fin (m + 3)}, (d₁ = 1 ∨ d₁ = -1) → (d₂ = 1 ∨ d₂ = -1) →
        d₁ + d₂ ≠ 0 → d₂ = d₁ := by
      intro d₁ d₂ h1 h2 hne
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · rfl
      · exact False.elim (hne (by simp))
      · exact False.elim (hne (by simp))
      · rfl
    have hne0 :
        (c.getVert (k + 1) - c.getVert k) + (c.getVert (k + 2) - c.getVert (k + 1)) ≠ 0 := by
      intro h0
      apply hdiff
      open Fin.CommRing in
      have : c.getVert (k + 2) - c.getVert k = 0 := by linear_combination h0
      exact sub_eq_zero.mp this
    rw [← hprev]
    exact heq_step (hprev ▸ hadj0) hadj1 hne0

private lemma cycleGraph_getVert_eq_add_mul (m : ℕ) {a : Fin (m + 3)}
    {c : (cycleGraph (m + 3)).Walk a a} (hc : c.IsCycle) (d : Fin (m + 3))
    (hd : c.getVert 1 - c.getVert 0 = d) :
    open Fin.CommRing in
    ∀ k : ℕ, k ≤ c.length → c.getVert k = a + (↑k : Fin (m + 3)) * d := by
  open Fin.CommRing in
  intro k hk
  induction k with
  | zero => simp [Walk.getVert_zero]
  | succ n ih =>
    have hn : n < c.length := by omega
    have hstep := cycleGraph_walk_step_const m hc n hn
    rw [hd] at hstep
    have heq := ih (Nat.le_of_lt hn)
    push_cast
    linear_combination hstep + heq

/-- For $g \ge 3$, `SimpleGraph.cycleGraph g` is not acyclic and has girth $g$. -/
theorem cycleGraph_girth {g : ℕ} (hg : 3 ≤ g) :
    ¬ (SimpleGraph.cycleGraph g).IsAcyclic ∧ (SimpleGraph.cycleGraph g).girth = g := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
  have hcyc : (cycleGraph.cycle m).IsCycle := cycleGraph.isCycle_cycle
  have hna : ¬ (cycleGraph (m + 3)).IsAcyclic := fun ha ↦ ha _ hcyc
  have hle : (cycleGraph (m + 3)).girth ≤ m + 3 := by
    simpa [cycleGraph.length_cycle] using hcyc.girth_le_length
  refine ⟨hna, le_antisymm hle ?_⟩
  obtain ⟨a, c, hc, hlen⟩ := exists_girth_eq_length.mpr hna
  rw [hlen]
  have hpos : 0 < c.length := by have := hc.three_le_length; omega
  have hadj0 := cycleGraph_step_eq_one_or_neg_one (c.adj_getVert_succ hpos)
  set d := c.getVert 1 - c.getVert 0
  have hlast := cycleGraph_getVert_eq_add_mul m hc d rfl c.length le_rfl
  rw [Walk.getVert_length] at hlast
  open Fin.CommRing in
  have hmul : (↑c.length : Fin (m + 3)) * d = 0 := by linear_combination -hlast
  open Fin.CommRing in
  have hcast : (↑c.length : Fin (m + 3)) = 0 := by
    rcases hadj0 with h1 | h1
    · simpa [h1] using hmul
    · have : -(↑c.length : Fin (m + 3)) = 0 := by simpa [h1] using hmul
      exact neg_eq_zero.mp this
  have hdvd : (m + 3) ∣ c.length := by
    open Fin.CommRing in
    rwa [Fin.ext_iff, Fin.val_natCast, Fin.val_zero, ← Nat.dvd_iff_mod_eq_zero] at hcast
  exact Nat.le_of_dvd hpos hdvd

/-- Any `IsCycleGraph G` on a finite vertex type is not acyclic and has girth `Fintype.card V`. -/
theorem isCycleGraph_girth {V : Type*} [Fintype V] {G : SimpleGraph V} (hC : IsCycleGraph G) :
    ¬ G.IsAcyclic ∧ G.girth = Fintype.card V := by
  rw [isCycleGraph_def] at hC
  rcases hC with ⟨hn, ⟨e⟩⟩
  have hcg := cycleGraph_girth hn
  refine ⟨fun ha ↦ hcg.1 ?_, ?_⟩
  · intro u c hc
    exact ha (c.map e.symm.toHom) (hc.map e.symm.injective)
  · rw [e.girth_eq, hcg.2]

private def pullAttachedWalk {W : Type*} {B : SimpleGraph W} {count : W → ℕ} :
    ∀ {u v : W ⊕ Σ w : W, Fin (count w)} (w : (B.attachPendants count).Walk u v) {a b : W},
      u = Sum.inl a → v = Sum.inl b →
      (∀ z ∈ w.support, ∃ w₀ : W, z = Sum.inl w₀) →
      { q : B.Walk a b // q.length = w.length ∧ q.support.map Sum.inl = w.support ∧
        q.edges.map (Sym2.map Sum.inl) = w.edges }
  | _, _, .nil, a, b, hu, hv, _ => by
    cases hu; cases hv
    exact ⟨.nil, rfl, rfl, rfl⟩
  | _, _, .cons (v := Sum.inl y₀) hadj rest, a, b, hu, hv, hsupp => by
    cases hu
    have hadjB : B.Adj a y₀ := (attachPendants_adj_inl_inl B count a y₀).mp hadj
    obtain ⟨q, hqlen, hqsupp, hqedges⟩ := pullAttachedWalk rest rfl hv fun z hz ↦
      hsupp z (List.mem_cons_of_mem _ hz)
    exact ⟨.cons hadjB q, by simp [hqlen], by simp [hqsupp], by simp [hqedges]⟩
  | _, _, .cons (v := Sum.inr p) hadj rest, a, b, hu, hv, hsupp =>
    False.elim <| by
      have hmem : (Sum.inr p : W ⊕ Σ w : W, Fin (count w)) ∈
          (Walk.cons hadj rest).support :=
        Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ rest.start_mem_support
      rcases hsupp (Sum.inr p) hmem with ⟨w₀, h0⟩
      cases h0
termination_by _ _ w => w.length
decreasing_by simp [Walk.length_cons]

private lemma pullAttachedWalk_isCycle {W : Type*} {B : SimpleGraph W} {count : W → ℕ}
    {a : W} {w : (B.attachPendants count).Walk (Sum.inl a) (Sum.inl a)} (hw : w.IsCycle)
    (hsupp : ∀ z ∈ w.support, ∃ w₀ : W, z = Sum.inl w₀) :
    ∃ q : B.Walk a a, q.IsCycle ∧ q.length = w.length := by
  obtain ⟨q, hqlen, hqsupp, hqedges⟩ := pullAttachedWalk w rfl rfl hsupp
  refine ⟨q, ?_, hqlen⟩
  rw [Walk.isCycle_def, Walk.isTrail_def]
  have htr : w.IsTrail := hw.isTrail
  have hedges : q.edges.Nodup :=
    List.Nodup.of_map (Sym2.map Sum.inl) (hqedges ▸ htr.edges_nodup)
  have hne : q ≠ .nil := by
    intro hq0
    have hl : q.length = 0 := by simp [hq0]
    have h3 : 3 ≤ w.length := hw.three_le_length
    omega
  have htail : q.support.tail.Nodup := by
    refine List.Nodup.of_map (Sum.inl : W → W ⊕ Σ w : W, Fin (count w)) ?_
    rw [List.map_tail, hqsupp]
    exact hw.support_nodup
  exact ⟨hedges, hne, htail⟩

/-- Attaching pendants preserves non-acyclicity and exact girth:
`girth (B.attachPendants count) = B.girth`. -/
theorem attachPendants_girth {W : Type*} [Finite W] (B : SimpleGraph W)
    (hAcyc : ¬ B.IsAcyclic) (count : W → ℕ) :
    ¬ (B.attachPendants count).IsAcyclic ∧ (B.attachPendants count).girth = B.girth := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let f : B.Copy (B.attachPendants count) :=
    { toHom := { toFun := Sum.inl
                 map_rel' := fun h ↦ (attachPendants_adj_inl_inl B count _ _).mpr h }
      injective' := Sum.inl_injective }
  have hcon : B ⊑ B.attachPendants count := ⟨f⟩
  have hna : ¬ (B.attachPendants count).IsAcyclic := fun ha ↦ hAcyc fun u c hc ↦
    ha (c.map f.toHom) (hc.map f.injective')
  refine ⟨hna, le_antisymm (hcon.girth_le hAcyc) ?_⟩
  obtain ⟨x, c, hc, hlen⟩ := exists_girth_eq_length.mpr hna
  have hsupp : ∀ z ∈ c.support, ∃ w₀ : W, z = Sum.inl w₀ := fun z hz ↦ by
    cases z with
    | inl w => exact ⟨w, rfl⟩
    | inr p =>
      have hdeg2 := two_le_degree_of_mem_cycle_support hc hz
      have hdeg1 := degree_attachPendants_inr B count p
      omega
  obtain ⟨x₀, rfl⟩ := hsupp x c.start_mem_support
  obtain ⟨q, hqc, hqlen⟩ := pullAttachedWalk_isCycle hc hsupp
  rw [hlen, ← hqlen]
  exact hqc.girth_le_length

/-- `(cycleGraph g).attachPendants count` is a cycle graph iff all pendant counts vanish. -/
theorem attachPendants_cycleGraph_isCycleGraph_iff {g : ℕ} (hg : 3 ≤ g) (count : Fin g → ℕ) :
    IsCycleGraph ((SimpleGraph.cycleGraph g).attachPendants count) ↔ ∀ u : Fin g, count u = 0 := by
  classical
  constructor
  · intro hC u
    have hcard := (isCycleGraph_girth hC).2
    have hgt := (attachPendants_girth (cycleGraph g) (cycleGraph_girth hg).1 count).2
    rw [hgt, (cycleGraph_girth hg).2] at hcard
    have hsum : Fintype.card (Fin g ⊕ Σ w : Fin g, Fin (count w)) = g + ∑ w : Fin g, count w := by
      simp [Fintype.card_sum, Fintype.card_sigma]
    rw [hsum] at hcard
    have h0 : ∑ w : Fin g, count w = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp h0 u (Finset.mem_univ u)
  · intro h0
    have hiso : (cycleGraph g).attachPendants count ≃g cycleGraph g :=
      (attachPendantsCongr Iso.refl fun w ↦ h0 w).trans (attachPendantsZeroIso (cycleGraph g))
    rw [isCycleGraph_def]
    have hcard : Fintype.card (Fin g ⊕ Σ w : Fin g, Fin (count w)) = g := by
      simp [Fintype.card_sum, h0]
    rw [hcard]
    exact ⟨hg, ⟨hiso⟩⟩

/-- Any canonical unicyclic graph is non-acyclic. -/
theorem isCanonicalUnicyclic_not_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hCanon : IsCanonicalUnicyclic G) : ¬ G.IsAcyclic := by
  rw [isCanonicalUnicyclic_def] at hCanon
  rcases hCanon with ⟨g, hg, count, ⟨e⟩⟩
  intro ha
  have hc := (cycleGraph_girth hg).1
  apply hc
  intro u c hcy
  exact ha ((c.map { toFun := Sum.inl, map_rel' := fun h ↦
      (attachPendants_adj_inl_inl (cycleGraph g) count _ _).mpr h }).map e.symm.toHom)
    ((hcy.map Sum.inl_injective).map e.symm.injective)

/-- `InCanonicalF2WithOddGaps` implies `InCanonicalF2`. -/
theorem inCanonicalF2WithOddGaps_inCanonicalF2 {V : Type*} {G : SimpleGraph V}
    (h : InCanonicalF2WithOddGaps G) : InCanonicalF2 G := by
  rw [inCanonicalF2WithOddGaps_def] at h
  rw [inCanonicalF2_def]
  rcases h with ⟨g, hg, count, htwo, _, he⟩
  exact ⟨g, hg, count, htwo, he⟩

end CycleAndPendantGirth

/-! ### 2. Signed Rank of Pendant-Attached Subgraphs and Consecutive Cycle Gaps -/

section CanonicalReduction

private lemma signedRank_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G₁ : SimpleGraph V}
    {σ₁ : Sym2 V → ℤˣ} {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ} (e : G₁ ≃g G₂)
    (hσ : ∀ ⦃u v : V⦄, G₁.Adj u v → σ₂ s(e u, e v) = σ₁ s(u, v)) :
    signedRank G₁ σ₁ = signedRank G₂ σ₂ :=
  IsSwitchingEquiv.signedRank_eq <| by
    rw [isSwitchingEquiv_def]
    exact ⟨e, fun _ ↦ 1, fun _ _ huv ↦ by simp [hσ huv]⟩

private lemma signedRank_eq_zero_of_bot {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) (hbot : ∀ u v : V, ¬ G.Adj u v) : signedRank G σ = 0 := by
  have hzero : signedAdjMatrix G σ = 0 := by
    ext u v
    exact signedAdjMatrix_apply_of_not_adj (hbot u v)
  rw [signedRank_def, hzero, Matrix.rank_zero]

private abbrev AttachVert (g : ℕ) (count : Fin g → ℕ) : Type :=
  Fin g ⊕ Σ w : Fin g, Fin (count w)

private def attachVertIn {g : ℕ} (count : Fin g → ℕ) (T : Finset (Fin g)) :
    AttachVert g count → Prop
  | Sum.inl w => w ∈ T
  | Sum.inr p => p.1 ∈ T

private lemma signedRank_attachSub_eq {g : ℕ} (_hg : 3 ≤ g) (count : Fin g → ℕ)
    (σ : Sym2 (AttachVert g count) → ℤˣ) :
    ∀ (k : ℕ) (T : Finset (Fin g)) [Fintype { v : AttachVert g count | attachVertIn count T v }],
      (T.filter fun u ↦ 0 < count u).card = k →
      ∃ τ : Sym2 { u : Fin g // u ∈ T ∧ count u = 0 } → ℤˣ,
        signedRank (((cycleGraph g).attachPendants count).induce
            { v : AttachVert g count | attachVertIn count T v })
          (induceSign σ _) =
          2 * k + signedRank ((cycleGraph g).induce { u : Fin g | u ∈ T ∧ count u = 0 }) τ := by
  classical
  intro k
  induction k with
  | zero =>
    intro T _ hk
    have h0 : ∀ u ∈ T, count u = 0 := fun u hu ↦ by
      by_contra hpos
      have hmem : u ∈ T.filter (fun w ↦ 0 < count w) :=
        Finset.mem_filter.mpr ⟨hu, Nat.pos_of_ne_zero hpos⟩
      have hposc : 0 < (T.filter fun w ↦ 0 < count w).card := Finset.card_pos.mpr ⟨u, hmem⟩
      omega
    let e : (((cycleGraph g).attachPendants count).induce
          { v : AttachVert g count | attachVertIn count T v }) ≃g
        (cycleGraph g).induce { u : Fin g | u ∈ T ∧ count u = 0 } :=
      { toFun := fun v ↦ match v with
          | ⟨Sum.inl w, hw⟩ => ⟨w, ⟨hw, h0 w hw⟩⟩
          | ⟨Sum.inr p, hp⟩ => False.elim (by
              have := h0 p.1 hp
              exact absurd p.2.2 (by omega))
        invFun := fun u ↦ ⟨Sum.inl u.1, u.2.1⟩
        left_inv := fun v ↦ by
          rcases v with ⟨w | p, hw⟩
          · rfl
          · exact False.elim (by have := h0 p.1 hw; exact absurd p.2.2 (by omega))
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {a b} ↦ by
          rcases a with ⟨va | pa, ha⟩ <;> rcases b with ⟨vb | pb, hb⟩
          · exact attachPendants_adj_inl_inl (cycleGraph g) count va vb
          · exact False.elim (by have := h0 pb.1 hb; exact absurd pb.2.2 (by omega))
          · exact False.elim (by have := h0 pa.1 ha; exact absurd pa.2.2 (by omega))
          · exact False.elim (by have := h0 pa.1 ha; exact absurd pa.2.2 (by omega)) }
    let τ : Sym2 { u : Fin g // u ∈ T ∧ count u = 0 } → ℤˣ :=
      fun ed ↦ induceSign σ _ (ed.map e.symm)
    refine ⟨τ, ?_⟩
    rw [Nat.mul_zero, zero_add]
    exact signedRank_eq_of_iso e fun a b _ ↦ by
      change induceSign σ _ (Sym2.map e.symm (Sym2.map e s(a, b))) = induceSign σ _ s(a, b)
      rw [Sym2.map_map]; simp
  | succ k ih =>
    intro T _ hk
    have hne : (T.filter fun u ↦ 0 < count u).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨u₀, hu₀f⟩
    rw [Finset.mem_filter] at hu₀f
    rcases hu₀f with ⟨hu₀T, hcu₀⟩
    let S : Set (AttachVert g count) := { v | attachVertIn count T v }
    let H := ((cycleGraph g).attachPendants count).induce S
    let l₀ : S := ⟨Sum.inr ⟨u₀, ⟨0, hcu₀⟩⟩, hu₀T⟩
    let c₀ : S := ⟨Sum.inl u₀, hu₀T⟩
    have hl₀ : ∀ w : S, H.Adj l₀ w ↔ w = c₀ := fun w ↦ by
      rcases w with ⟨vw | pw, hvw⟩
      · change ((cycleGraph g).attachPendants count).Adj (Sum.inr ⟨u₀, ⟨0, hcu₀⟩⟩) (Sum.inl vw) ↔
          (⟨Sum.inl vw, hvw⟩ : S) = c₀
        rw [attachPendants_adj_inr_inl]
        constructor
        · intro h; subst h; rfl
        · intro h; exact Sum.inl.inj (congrArg Subtype.val h)
      · change ((cycleGraph g).attachPendants count).Adj (Sum.inr ⟨u₀, ⟨0, hcu₀⟩⟩) (Sum.inr pw) ↔
          (⟨Sum.inr pw, hvw⟩ : S) = c₀
        rw [attachPendants_adj_inr_inr]
        refine iff_of_false not_false fun h ↦ ?_
        have hv := congrArg Subtype.val h
        simp [c₀] at hv
    have hred := lemma_2_3 H (induceSign σ S) hl₀
    let I : Set ({l₀, c₀}ᶜ : Set S) :=
      { z | ∃ p : Σ w : Fin g, Fin (count w), z.1.1 = Sum.inr p ∧ p.1 = u₀ }
    have hdisc : ∀ a ∈ I, ∀ b ∉ I, ¬ (H.induce ({l₀, c₀}ᶜ : Set S)).Adj a b := by
      intro a ha b _ hadj
      rcases ha with ⟨p, hp, rfl⟩
      rcases b with ⟨⟨vb | pb, hvb⟩, hbc⟩
      · have hadj1 : ((cycleGraph g).attachPendants count).Adj (Sum.inr p) (Sum.inl vb) := by
          simpa [H, hp] using hadj
        rw [attachPendants_adj_inr_inl] at hadj1
        subst hadj1
        apply hbc
        right
        exact Subtype.ext rfl
      · have hadj1 : ((cycleGraph g).attachPendants count).Adj (Sum.inr p) (Sum.inr pb) := by
          simp [H, hp] at hadj
        rw [attachPendants_adj_inr_inr] at hadj1
        exact hadj1
    have hI0 : signedRank ((H.induce ({l₀, c₀}ᶜ : Set S)).induce I)
        (induceSign (induceSign (induceSign σ S) _) I) = 0 := by
      refine signedRank_eq_zero_of_bot _ _ fun a b hadj ↦ ?_
      rcases a.2 with ⟨pa, hpa, rfl⟩
      rcases b.2 with ⟨pb, hpb, _⟩
      have hadj1 : ((cycleGraph g).attachPendants count).Adj (Sum.inr pa) (Sum.inr pb) := by
        simp [H, hpa, hpb] at hadj
      rw [attachPendants_adj_inr_inr] at hadj1
      exact hadj1
    have hsplit := signedRank_eq_add_of_disconnect (H.induce ({l₀, c₀}ᶜ : Set S))
      (induceSign (induceSign σ S) ({l₀, c₀}ᶜ : Set S)) I hdisc
    rw [hI0, zero_add] at hsplit
    let T' := T.erase u₀
    have hk' : (T'.filter fun u ↦ 0 < count u).card = k := by
      rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu₀T, hcu₀⟩)]
      omega
    obtain ⟨τ, hih⟩ := ih T' hk'
    have hcompl_eq :
        { u : Fin g | u ∈ T' ∧ count u = 0 } = { u : Fin g | u ∈ T ∧ count u = 0 } := by
      ext u
      simp only [Set.mem_ofPred_eq, T', Finset.mem_erase]
      refine ⟨fun ⟨⟨_, huT⟩, h0⟩ ↦ ⟨huT, h0⟩, fun ⟨huT, h0⟩ ↦ ⟨⟨?_, huT⟩, h0⟩⟩
      intro heq
      subst heq
      omega
    let e' : ((H.induce ({l₀, c₀}ᶜ : Set S)).induce (Iᶜ : Set ({l₀, c₀}ᶜ : Set S))) ≃g
        ((cycleGraph g).attachPendants count).induce
          { v : AttachVert g count | attachVertIn count T' v } :=
      { toFun := fun z ↦ ⟨z.1.1.1, by
          rcases z with ⟨⟨⟨vw | pw, hvw⟩, hlc⟩, hzI⟩
          · refine Finset.mem_erase.mpr ⟨?_, hvw⟩
            intro heq
            apply hlc
            right
            exact Subtype.ext (congrArg Sum.inl heq)
          · refine Finset.mem_erase.mpr ⟨?_, hvw⟩
            intro heq
            apply hzI
            exact ⟨pw, rfl, heq⟩⟩
        invFun := fun z ↦ by
          have hzT : attachVertIn count T z.1 := by
            rcases z with ⟨vz | pz, hz⟩
            · exact (Finset.mem_erase.mp hz).2
            · exact (Finset.mem_erase.mp hz).2
          refine ⟨⟨⟨z.1, hzT⟩, fun hlc ↦ ?_⟩, fun hI ↦ ?_⟩
          · rcases z with ⟨vz | pz, hz⟩ <;> rcases hlc with h1 | h2
            · exact absurd (congrArg Subtype.val h1) (by simp [l₀])
            · exact (Finset.mem_erase.mp hz).1 (Sum.inl.inj (congrArg Subtype.val h2))
            · have hp1 : pz.1 = u₀ := by
                have := congrArg (fun x : AttachVert g count ↦ match x with
                  | Sum.inl _ => none | Sum.inr p => some p.1) (congrArg Subtype.val h1)
                simpa [l₀] using this
              exact (Finset.mem_erase.mp hz).1 hp1
            · exact absurd (congrArg Subtype.val h2) (by simp [c₀])
          · rcases hI with ⟨p, hp, hpu⟩
            rcases z with ⟨vz | pz, hz⟩
            · exact absurd hp (by simp)
            · have hp' : pz = p := Sum.inr.inj hp
              exact (Finset.mem_erase.mp hz).1 (hp' ▸ hpu)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hiso : signedRank ((H.induce ({l₀, c₀}ᶜ : Set S)).induce (Iᶜ : Set _))
        (induceSign (induceSign (induceSign σ S) _) _) =
        signedRank (((cycleGraph g).attachPendants count).induce
          { v : AttachVert g count | attachVertIn count T' v }) (induceSign σ _) :=
      signedRank_eq_of_iso e' fun a b _ ↦ by
        simp only [induceSign_mk]
        rfl
    let fEmb : { u : Fin g | u ∈ T ∧ count u = 0 } → { u : Fin g | u ∈ T' ∧ count u = 0 } :=
      fun u ↦ ⟨u.1,
        ⟨Finset.mem_erase.mpr ⟨fun heq ↦ by have h0 := u.2.2; rw [heq] at h0; omega, u.2.1⟩,
          u.2.2⟩⟩
    let τ' : Sym2 { u : Fin g | u ∈ T ∧ count u = 0 } → ℤˣ := fun ed ↦ τ (ed.map fEmb)
    have hretype : signedRank ((cycleGraph g).induce { u : Fin g | u ∈ T' ∧ count u = 0 }) τ =
        signedRank ((cycleGraph g).induce { u : Fin g | u ∈ T ∧ count u = 0 }) τ' :=
      signedRank_eq_of_iso
        { toFun := fun u ↦ ⟨u.1, ⟨(Finset.mem_erase.mp u.2.1).2, u.2.2⟩⟩
          invFun := fEmb
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl } fun _ _ _ ↦ rfl
    refine ⟨τ', ?_⟩
    rw [hred, hsplit, hiso, hih, hretype]
    omega

private lemma cycleGraph_induce_compl_singleton_iso {g : ℕ} (hg : 3 ≤ g) (u₀ : Fin g) :
    Nonempty ((cycleGraph g).induce ({u₀}ᶜ : Set (Fin g)) ≃g pathGraph (g - 1)) := by
  have hg1 : 0 < g := by omega
  let f : Fin (g - 1) → ({u₀}ᶜ : Set (Fin g)) := fun i ↦
    ⟨⟨(u₀.1 + (i.1 + 1)) % g, Nat.mod_lt _ hg1⟩, by
      intro hmem
      have hv : (u₀.1 + (i.1 + 1)) % g = u₀.1 := congrArg Fin.val hmem
      have hi := i.2
      have hu := u₀.2
      by_cases hlt : u₀.1 + (i.1 + 1) < g
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega⟩
  have hfinj : Function.Injective f := fun i j hij ↦ by
    have hv : (u₀.1 + (i.1 + 1)) % g = (u₀.1 + (j.1 + 1)) % g := congrArg (fun x ↦ x.1.1) hij
    have hi := i.2; have hj := j.2; have hu := u₀.2
    have hmod (a : ℕ) (ha : a < g - 1) : (u₀.1 + (a + 1)) % g =
        if u₀.1 + (a + 1) < g then u₀.1 + (a + 1) else u₀.1 + (a + 1) - g := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod i.1 hi, hmod j.1 hj] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  have hfsurj : Function.Surjective f := fun ⟨v, hv⟩ ↦ by
    have hne : v.1 ≠ u₀.1 := fun h ↦ hv (Fin.ext h)
    let d := if u₀.1 < v.1 then v.1 - u₀.1 else g + v.1 - u₀.1
    have hd : 1 ≤ d ∧ d ≤ g - 1 := by
      have hvlt := v.2; have hult := u₀.2
      dsimp only [d]; split_ifs <;> omega
    refine ⟨⟨d - 1, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
    change (u₀.1 + (d - 1 + 1)) % g = v.1
    have hult := u₀.2; have hvlt := v.2
    dsimp only [d]; split_ifs with hlt
    · rw [show u₀.1 + (v.1 - u₀.1 - 1 + 1) = v.1 by omega, Nat.mod_eq_of_lt hvlt]
    · rw [show u₀.1 + (g + v.1 - u₀.1 - 1 + 1) = v.1 + g by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hvlt]
  refine ⟨({
    toEquiv := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
    map_rel_iff' := fun {i j} ↦ by
      rw [pathGraph_adj]
      obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
      change (cycleGraph ((m + 1) + 2)).Adj (f i).1 (f j).1 ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
      rw [cycleGraph_adj]
      have hdiff (a b : Fin (m + 3 - 1)) : (f a).1 - (f b).1 = 1 ↔ b.1 + 1 = a.1 := by
        have hval : ((f a).1 : Fin (m + 3)) = u₀ + ⟨a.1 + 1, by omega⟩ := by
          ext; simp [f, Fin.val_add]
        have hvalb : ((f b).1 : Fin (m + 3)) = u₀ + ⟨b.1 + 1, by omega⟩ := by
          ext; simp [f, Fin.val_add]
        rw [hval, hvalb, sub_eq_iff_eq_add', eq_comm, Fin.ext_iff]
        have ha := a.2; have hb := b.2
        simp only [Fin.val_add, Fin.val_one]
        rw [Nat.mod_add_mod, Nat.add_assoc u₀.1]
        have hmod3 (x : ℕ) (hx : x ≤ m + 3) :
            (u₀.1 + x) % (m + 3) = if u₀.1 + x < m + 3 then u₀.1 + x else u₀.1 + x - (m + 3) := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod3 (b.1 + 1 + 1) (by omega), hmod3 (a.1 + 1) (by omega)]
        split_ifs <;> omega
      rw [hdiff j i, hdiff i j]
      exact or_comm
  } : pathGraph (g - 1) ≃g (cycleGraph g).induce ({u₀}ᶜ : Set (Fin g))).symm⟩

private lemma nextGap_exists {g : ℕ} (hg : 0 < g) (count : Fin g → ℕ)
    (hnon : ∃ w : Fin g, 0 < count w) (u : Fin g) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ g ∧
      0 < count ⟨(u.1 + d) % g, Nat.mod_lt _ hg⟩ ∧
      ∀ t : ℕ, 1 ≤ t → t < d → count ⟨(u.1 + t) % g, Nat.mod_lt _ hg⟩ = 0 := by
  classical
  let P : ℕ → Prop := fun d ↦ 1 ≤ d ∧ d ≤ g ∧ 0 < count ⟨(u.1 + d) % g, Nat.mod_lt _ hg⟩
  have hex : ∃ d, P d := by
    rcases hnon with ⟨w, hw⟩
    by_cases hwu : w = u
    · refine ⟨g, by omega, le_rfl, ?_⟩
      simpa [hwu, Nat.mod_eq_of_lt u.2] using hw
    · let d := if u.1 < w.1 then w.1 - u.1 else g + w.1 - u.1
      have hult := u.2; have hwlt := w.2
      have hne : u.1 ≠ w.1 := fun h ↦ hwu (Fin.ext h.symm)
      refine ⟨d, by dsimp [d]; split_ifs <;> omega, by dsimp [d]; split_ifs <;> omega, ?_⟩
      have hval : (u.1 + d) % g = w.1 := by
        dsimp [d]; split_ifs with h
        · rw [show u.1 + (w.1 - u.1) = w.1 by omega, Nat.mod_eq_of_lt hwlt]
        · rw [show u.1 + (g + w.1 - u.1) = w.1 + g by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hwlt]
      simpa [Fin.ext_iff, hval] using hw
  let d₀ := Nat.find hex
  have hd₀ := Nat.find_spec hex
  refine ⟨d₀, hd₀.1, hd₀.2.1, hd₀.2.2, fun t ht1 htd ↦ ?_⟩
  by_contra hpos
  have hnot : ¬ P t := Nat.find_min hex htd
  exact hnot ⟨ht1, by omega, Nat.pos_of_ne_zero hpos⟩

private noncomputable def nextGap {g : ℕ} (hg : 0 < g) (count : Fin g → ℕ)
    (hnon : ∃ w : Fin g, 0 < count w) (u : Fin g) : ℕ :=
  Classical.choose (nextGap_exists hg count hnon u)

private lemma nextGap_spec {g : ℕ} (hg : 0 < g) (count : Fin g → ℕ)
    (hnon : ∃ w : Fin g, 0 < count w) (u : Fin g) :
    1 ≤ nextGap hg count hnon u ∧ nextGap hg count hnon u ≤ g ∧
      0 < count ⟨(u.1 + nextGap hg count hnon u) % g, Nat.mod_lt _ hg⟩ ∧
      ∀ t : ℕ, 1 ≤ t → t < nextGap hg count hnon u →
        count ⟨(u.1 + t) % g, Nat.mod_lt _ hg⟩ = 0 :=
  Classical.choose_spec (nextGap_exists hg count hnon u)

private lemma nextGap_lt_of_two {g : ℕ} (hg : 0 < g) (count : Fin g → ℕ)
    (htwo : ∃ u v : Fin g, u ≠ v ∧ 0 < count u ∧ 0 < count v) (u : Fin g)
    (hu : 0 < count u) : nextGap hg count ⟨u, hu⟩ u < g := by
  have hs := nextGap_spec hg count ⟨u, hu⟩ u
  rcases htwo with ⟨a, b, hab, ha, hb⟩
  let v : Fin g := if a = u then b else a
  have hvu : v ≠ u := by dsimp [v]; split_ifs with h <;> [exact h ▸ hab.symm; exact h]
  have hcv : 0 < count v := by dsimp [v]; split_ifs <;> assumption
  let d := if u.1 < v.1 then v.1 - u.1 else g + v.1 - u.1
  have hult := u.2; have hvlt := v.2; have hne : v.1 ≠ u.1 := fun h ↦ hvu (Fin.ext h)
  have hd1 : 1 ≤ d ∧ d < g := by dsimp [d]; split_ifs <;> omega
  have hval : (u.1 + d) % g = v.1 := by
    dsimp [d]; split_ifs with h
    · rw [show u.1 + (v.1 - u.1) = v.1 by omega, Nat.mod_eq_of_lt hvlt]
    · rw [show u.1 + (g + v.1 - u.1) = v.1 + g by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hvlt]
  by_contra hge
  have hdg : nextGap hg count ⟨u, hu⟩ u = g := by omega
  have h0 := hs.2.2.2 d hd1.1 (by omega)
  have heq : (⟨(u.1 + d) % g, Nat.mod_lt _ hg⟩ : Fin g) = v := Fin.ext hval
  rw [heq] at h0
  omega

private lemma cycleGraph_induce_arc_iso {g : ℕ} (hg : 3 ≤ g) (u : Fin g) {d : ℕ}
    (hd2 : 2 ≤ d) (hdg : d < g) :
    Nonempty ((cycleGraph g).induce { w : Fin g | ∃ t : ℕ, 1 ≤ t ∧ t < d ∧
      w.1 = (u.1 + t) % g } ≃g pathGraph (d - 1)) := by
  have hg1 : 0 < g := by omega
  let S : Set (Fin g) := { w | ∃ t : ℕ, 1 ≤ t ∧ t < d ∧ w.1 = (u.1 + t) % g }
  let f : Fin (d - 1) → S := fun i ↦
    ⟨⟨(u.1 + (i.1 + 1)) % g, Nat.mod_lt _ hg1⟩, ⟨i.1 + 1, by omega, by omega, rfl⟩⟩
  have hfinj : Function.Injective f := fun i j hij ↦ by
    have hv : (u.1 + (i.1 + 1)) % g = (u.1 + (j.1 + 1)) % g := congrArg (fun x ↦ x.1.1) hij
    have hi := i.2; have hj := j.2; have hu := u.2
    have hmod (a : ℕ) (ha : a < d - 1) :
        (u.1 + (a + 1)) % g = if u.1 + (a + 1) < g then u.1 + (a + 1) else u.1 + (a + 1) - g := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod i.1 hi, hmod j.1 hj] at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  have hfsurj : Function.Surjective f := fun ⟨w, t, ht1, htd, hwt⟩ ↦
    ⟨⟨t - 1, by omega⟩, Subtype.ext (Fin.ext (by
      change (u.1 + (t - 1 + 1)) % g = w.1
      rw [show t - 1 + 1 = t by omega, ← hwt]))⟩
  refine ⟨({
    toEquiv := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
    map_rel_iff' := fun {i j} ↦ by
      rw [pathGraph_adj]
      obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
      change (cycleGraph ((m + 1) + 2)).Adj (f i).1 (f j).1 ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
      rw [cycleGraph_adj]
      have hdiff (a b : Fin (d - 1)) : (f a).1 - (f b).1 = 1 ↔ b.1 + 1 = a.1 := by
        have hval : ((f a).1 : Fin (m + 3)) = u + ⟨a.1 + 1, by omega⟩ := by
          ext; simp [f, Fin.val_add]
        have hvalb : ((f b).1 : Fin (m + 3)) = u + ⟨b.1 + 1, by omega⟩ := by
          ext; simp [f, Fin.val_add]
        rw [hval, hvalb, sub_eq_iff_eq_add', eq_comm, Fin.ext_iff]
        have ha := a.2; have hb := b.2
        simp only [Fin.val_add, Fin.val_one]
        rw [Nat.mod_add_mod, Nat.add_assoc u.1]
        have hmod3 (x : ℕ) (hx : x < m + 3) :
            (u.1 + x) % (m + 3) = if u.1 + x < m + 3 then u.1 + x else u.1 + x - (m + 3) := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod3 (b.1 + 1 + 1) (by omega), hmod3 (a.1 + 1) (by omega)]
        split_ifs <;> omega
      rw [hdiff j i, hdiff i j]
      exact or_comm
  } : pathGraph (d - 1) ≃g (cycleGraph g).induce S).symm⟩

private lemma cycleGraph_compl_sum_arcs {g : ℕ} (hg : 3 ≤ g) (count : Fin g → ℕ)
    (htwo : ∃ a b : Fin g, a ≠ b ∧ 0 < count a ∧ 0 < count b)
    (τ : Sym2 { u : Fin g // count u = 0 } → ℤˣ) :
    let hnon : ∃ w : Fin g, 0 < count w := ⟨htwo.choose, htwo.choose_spec.choose_spec.2.1⟩
    let S : Finset (Fin g) := Finset.univ.filter fun u ↦ 0 < count u
    (∑ u ∈ S, nextGap (by omega) count hnon u = g) ∧
    (signedRank ((cycleGraph g).induce { u : Fin g | count u = 0 }) τ =
      ∑ u ∈ S, (if Odd (nextGap (by omega) count hnon u - 1) then
        nextGap (by omega) count hnon u - 2 else nextGap (by omega) count hnon u - 1)) := by
  classical
  intro hnon S
  have hg0 : 0 < g := by omega
  let nextC (u : Fin g) : Fin g := ⟨(u.1 + nextGap hg0 count hnon u) % g, Nat.mod_lt _ hg0⟩
  let arc (u : Fin g) : Set (Fin g) :=
    { w | ∃ t : ℕ, 1 ≤ t ∧ t < nextGap hg0 count hnon u ∧ w.1 = (u.1 + t) % g }
  let block (u : Fin g) : Set (Fin g) := insert u (arc u)
  have hblock_card (u : Fin g) (hu : u ∈ S) :
      (Finset.univ.filter fun w : Fin g ↦ w ∈ block u).card = nextGap hg0 count hnon u := by
    have hu0 : 0 < count u := (Finset.mem_filter.mp hu).2
    have hlt := nextGap_lt_of_two hg0 count htwo u hu0
    let f : Fin (nextGap hg0 count hnon u) → { w : Fin g // w ∈ block u } := fun i ↦
      ⟨⟨(u.1 + i.1) % g, Nat.mod_lt _ hg0⟩, by
        rcases eq_or_ne i.1 0 with h0 | hpos
        · left; exact Fin.ext (by simp [h0, Nat.mod_eq_of_lt u.2])
        · right; exact ⟨i.1, Nat.pos_of_ne_zero hpos, i.2, rfl⟩⟩
    have hbij : Function.Bijective f := ⟨fun i j hij ↦ by
      have hv : (u.1 + i.1) % g = (u.1 + j.1) % g := congrArg (fun x ↦ x.1.1) hij
      have hi := i.2; have hj := j.2; have hu2 := u.2
      have hmod (a : ℕ) (ha : a < nextGap hg0 count hnon u) :
          (u.1 + a) % g = if u.1 + a < g then u.1 + a else u.1 + a - g := by
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod i.1 hi, hmod j.1 hj] at hv
      split_ifs at hv <;> exact Fin.ext (by omega), fun ⟨w, hw⟩ ↦ by
      rcases hw with hweq | ⟨t, _, htd, hwt⟩
      · have hpos : 0 < nextGap hg0 count hnon u := (nextGap_spec hg0 count hnon u).1
        refine ⟨⟨0, hpos⟩, Subtype.ext (Fin.ext ?_)⟩
        change (u.1 + 0) % g = w.1
        rw [hweq, add_zero, Nat.mod_eq_of_lt u.2]
      · exact ⟨⟨t, htd⟩, Subtype.ext (Fin.ext hwt.symm)⟩⟩
    have hfc := Fintype.card_congr (Equiv.ofBijective f hbij)
    rw [Fintype.card_fin, Fintype.card_of_subtype (Finset.univ.filter fun w : Fin g ↦ w ∈ block u)
      (fun _ ↦ by simp)] at hfc
    exact hfc.symm
  have hdisj_or_eq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (block u) (block v) := by
    intro u hu v hv huv
    rw [Set.disjoint_left]
    intro w hwu hwv
    have hu0 : 0 < count u := (Finset.mem_filter.mp hu).2
    have hv0 : 0 < count v := (Finset.mem_filter.mp hv).2
    have hgu := nextGap_lt_of_two hg0 count htwo u hu0
    have hgv := nextGap_lt_of_two hg0 count htwo v hv0
    have hspu := nextGap_spec hg0 count hnon u
    have hspv := nextGap_spec hg0 count hnon v
    have hcu_mem (z : Fin g) (hz : z ∈ arc u) : count z = 0 := by
      rcases hz with ⟨t, ht1, htd, hzt⟩
      have hzeq : z = ⟨(u.1 + t) % g, Nat.mod_lt _ hg0⟩ := Fin.ext hzt
      rw [hzeq]
      exact hspu.2.2.2 t ht1 htd
    have hcv_mem (z : Fin g) (hz : z ∈ arc v) : count z = 0 := by
      rcases hz with ⟨t, ht1, htd, hzt⟩
      have hzeq : z = ⟨(v.1 + t) % g, Nat.mod_lt _ hg0⟩ := Fin.ext hzt
      rw [hzeq]
      exact hspv.2.2.2 t ht1 htd
    rcases hwu with hwequ | hwu
    · subst hwequ
      rcases hwv with hweqv | hwv
      · exact huv hweqv
      · have := hcv_mem w hwv; omega
    · rcases hwv with hweqv | hwv
      · subst hweqv
        have := hcu_mem w hwu; omega
      · rcases hwu with ⟨tu, htu1, htud, hwtu⟩
        rcases hwv with ⟨tv, htv1, htvd, hwtv⟩
        by_cases hle : tu ≤ tv
        · have hsub : (v.1 + (tv - tu)) % g = u.1 := by
            have h1 : (v.1 + (tv - tu) + tu) % g = (u.1 + tu) % g := by
              rw [show v.1 + (tv - tu) + tu = v.1 + tv by omega, ← hwtu, ← hwtv]
            have h2 : (v.1 + (tv - tu)) % g = u.1 % g := Nat.ModEq.add_right_cancel' tu h1
            rwa [Nat.mod_eq_of_lt u.2] at h2
          rcases eq_or_lt_of_le hle with hteq | hlt
          · have hveq : v.1 = u.1 := by simpa [hteq, Nat.mod_eq_of_lt v.2] using hsub
            exact huv (Fin.ext hveq.symm)
          · have h0 := hspv.2.2.2 (tv - tu) (by omega) (by omega)
            rw [show (⟨(v.1 + (tv - tu)) % g, Nat.mod_lt _ hg0⟩ : Fin g) = u from
              Fin.ext hsub] at h0
            omega
        · have hsub : (u.1 + (tu - tv)) % g = v.1 := by
            have h1 : (u.1 + (tu - tv) + tv) % g = (v.1 + tv) % g := by
              rw [show u.1 + (tu - tv) + tv = u.1 + tu by omega, ← hwtu, ← hwtv]
            have h2 : (u.1 + (tu - tv)) % g = v.1 % g := Nat.ModEq.add_right_cancel' tv h1
            rwa [Nat.mod_eq_of_lt v.2] at h2
          have h0 := hspu.2.2.2 (tu - tv) (by omega) (by omega)
          rw [show (⟨(u.1 + (tu - tv)) % g, Nat.mod_lt _ hg0⟩ : Fin g) = v from Fin.ext hsub] at h0
          omega
  have hcover : ∀ w : Fin g, ∃ u ∈ S, w ∈ block u := by
    intro w
    by_cases hcw : 0 < count w
    · exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hcw⟩, Or.inl rfl⟩
    · let P : ℕ → Prop := fun t ↦ 1 ≤ t ∧ t ≤ g ∧ 0 < count ⟨(w.1 + g - t) % g, Nat.mod_lt _ hg0⟩
      have hex : ∃ t, P t := by
        rcases hnon with ⟨u₀, hu₀⟩
        let t := if u₀.1 < w.1 then w.1 - u₀.1 else g + w.1 - u₀.1
        have hne : u₀ ≠ w := fun h ↦ hcw (h ▸ hu₀)
        have hult := u₀.2; have hwlt := w.2; have : u₀.1 ≠ w.1 := fun h ↦ hne (Fin.ext h)
        refine ⟨t, by dsimp [t]; split_ifs <;> omega, by dsimp [t]; split_ifs <;> omega, ?_⟩
        have hval : (w.1 + g - t) % g = u₀.1 := by
          dsimp [t]; split_ifs with h
          · rw [show w.1 + g - (w.1 - u₀.1) = u₀.1 + g by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hult]
          · rw [show w.1 + g - (g + w.1 - u₀.1) = u₀.1 by omega, Nat.mod_eq_of_lt hult]
        simpa [Fin.ext_iff, hval] using hu₀
      let t₀ := Nat.find hex
      have ht₀ := Nat.find_spec hex
      let u : Fin g := ⟨(w.1 + g - t₀) % g, Nat.mod_lt _ hg0⟩
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, ht₀.2.2⟩
      have htg : t₀ < g := by
        by_contra hge
        have htg_eq : t₀ = g := by omega
        have heqw : u = w := Fin.ext (by
          change (w.1 + g - t₀) % g = w.1
          rw [htg_eq, show w.1 + g - g = w.1 by omega, Nat.mod_eq_of_lt w.2])
        have hcw' := ht₀.2.2
        rw [show (⟨(w.1 + g - t₀) % g, Nat.mod_lt _ hg0⟩ : Fin g) = w from heqw] at hcw'
        exact hcw hcw'
      have hwu : w.1 = (u.1 + t₀) % g := by
        have hwlt := w.2
        change w.1 = ((w.1 + g - t₀) % g + t₀) % g
        rw [Nat.mod_add_mod, show w.1 + g - t₀ + t₀ = w.1 + g by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hwlt]
      have ht_lt : t₀ < nextGap hg0 count hnon u := by
        by_contra hge
        have hsp := nextGap_spec hg0 count hnon u
        rcases eq_or_lt_of_le (not_lt.mp hge) with hdeq | hdlt
        · have heq : (⟨(u.1 + nextGap hg0 count hnon u) % g, Nat.mod_lt _ hg0⟩ : Fin g) = w :=
            Fin.ext (show (u.1 + nextGap hg0 count hnon u) % g = w.1 by rw [hdeq, ← hwu])
          have hcw' := hsp.2.2.1
          rw [heq] at hcw'
          exact hcw hcw'
        · let d := nextGap hg0 count hnon u
          let t' := t₀ - d
          have ht' : ¬ P t' := Nat.find_min hex (by omega : t' < t₀)
          apply ht'
          refine ⟨by omega, by omega, ?_⟩
          have heqd : (⟨(w.1 + g - t') % g, Nat.mod_lt _ hg0⟩ : Fin g) =
              ⟨(u.1 + d) % g, Nat.mod_lt _ hg0⟩ := by
            ext
            change (w.1 + g - t') % g = ((w.1 + g - t₀) % g + d) % g
            rw [Nat.mod_add_mod, show w.1 + g - t₀ + d = w.1 + g - t' by omega]
          rw [heqd]
          exact hsp.2.2.1
      exact ⟨u, huS, Or.inr ⟨t₀, ht₀.1, ht_lt, hwu⟩⟩
  have hsum_g : ∑ u ∈ S, nextGap hg0 count hnon u = g := by
    have hbi :
        (Finset.univ : Finset (Fin g)) = S.biUnion fun u ↦ Finset.univ.filter (· ∈ block u) := by
      ext w
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact hcover w
    have hdisj_fin : Set.PairwiseDisjoint (S : Set (Fin g)) fun u ↦
        Finset.univ.filter (· ∈ block u) := by
      intro u hu v hv huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [Finset.mem_filter] at hwu hwv
      exact Set.disjoint_left.mp (hdisj_or_eq u hu v hv huv) hwu.2 hwv.2
    have hcard := congrArg Finset.card hbi
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hdisj_fin] at hcard
    conv_rhs => rw [hcard]
    refine Finset.sum_congr rfl fun u hu ↦ (hblock_card u hu).symm
  refine ⟨hsum_g, ?_⟩
  let V₀ := { u : Fin g // count u = 0 }
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
  have harc_mem (u : Fin (m + 3)) (w : V₀) (hw : w.1 ∈ arc u) : u ∈ S →
      ∀ z : V₀, ((cycleGraph (m + 3)).induce { u : Fin (m + 3) | count u = 0 }).Adj w z →
        z.1 ∈ arc u := by
    intro hu z hadj
    have hu0 : 0 < count u := (Finset.mem_filter.mp hu).2
    have hlt := nextGap_lt_of_two hg0 count htwo u hu0
    have hsp := nextGap_spec hg0 count hnon u
    rcases hw with ⟨t, ht1, htd, hwt⟩
    have hadj' : (cycleGraph (m + 3)).Adj w.1 z.1 := hadj
    rcases cycleGraph_step_eq_one_or_neg_one hadj' with h1 | h1
    · have hz1 : z.1 = w.1 + 1 := (eq_add_of_sub_eq h1).trans (add_comm 1 w.1)
      have hzt : z.1.1 = (u.1 + (t + 1)) % (m + 3) := by
        have hval := congrArg Fin.val hz1
        simpa [Fin.val_add, Fin.val_one, hwt, Nat.add_assoc, Nat.mod_add_mod] using hval
      by_cases htd1 : t + 1 = nextGap hg0 count hnon u
      · have hcz : 0 < count z.1 := by
          have : z.1 = ⟨(u.1 + nextGap hg0 count hnon u) % (m + 3), Nat.mod_lt _ hg0⟩ :=
            Fin.ext (htd1 ▸ hzt)
          rw [this]; exact hsp.2.2.1
        have hz0 : count z.1 = 0 := z.2
        omega
      · exact ⟨t + 1, by omega, by omega, hzt⟩
    · open Fin.CommRing in
      have hz1 : z.1 + 1 = w.1 := by linear_combination h1
      by_cases ht1eq : t = 1
      · have hzw : z.1 = u := by
          have hwv : w.1 = u + 1 := by
            ext; change _ = (u.1 + 1 % (m + 3)) % (m + 3)
            rw [Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
            simpa [ht1eq] using hwt
          rw [hwv] at hz1
          exact add_right_cancel hz1
        have hz0 : count z.1 = 0 := z.2
        rw [hzw] at hz0
        omega
      · have hzt : z.1.1 = (u.1 + (t - 1)) % (m + 3) := by
          have hval : (z.1.1 + 1) % (m + 3) = (u.1 + t) % (m + 3) := by
            have := congrArg Fin.val hz1
            simpa [Fin.val_add, Fin.val_one, hwt] using this
          have hltg : (u.1 + (t - 1) + 1) % (m + 3) = (u.1 + t) % (m + 3) := by
            rw [show u.1 + (t - 1) + 1 = u.1 + t by omega]
          have heqz : z.1 = ⟨(u.1 + (t - 1)) % (m + 3), Nat.mod_lt _ hg0⟩ := by
            have hadd : z.1 + 1 = ⟨(u.1 + (t - 1)) % (m + 3), Nat.mod_lt _ hg0⟩ + 1 := by
              ext; simpa [Fin.val_add, Fin.val_one, Nat.mod_add_mod] using hval.trans hltg.symm
            exact add_right_cancel hadd
          exact congrArg Fin.val heqz
        exact ⟨t - 1, by omega, by omega, hzt⟩
  have hsum_ind : ∀ (T : Finset (Fin (m + 3))), T ⊆ S →
      ∀ (U : Set V₀) [Fintype U]
        (hU : ∀ w : V₀, w ∈ U ↔ ∃ u ∈ T, w.1 ∈ arc u)
        (σU : Sym2 U → ℤˣ),
        signedRank (((cycleGraph (m + 3)).induce { u : Fin (m + 3) | count u = 0 }).induce U) σU =
          ∑ u ∈ T, (if Odd (nextGap hg0 count hnon u - 1) then
            nextGap hg0 count hnon u - 2 else nextGap hg0 count hnon u - 1) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _ U _ hU σU
      rw [Finset.sum_empty]
      refine signedRank_eq_zero_of_bot _ _ fun a _ _ ↦ ?_
      rcases (hU a.1).mp a.2 with ⟨u, hu, _⟩
      exact absurd hu (Finset.notMem_empty u)
    | @insert u₀ T hu₀T ih =>
      intro hsub U _ hU σU
      have hu₀S : u₀ ∈ S := hsub (Finset.mem_insert_self u₀ T)
      have hTsub : T ⊆ S := fun v hv ↦ hsub (Finset.mem_insert_of_mem hv)
      let Au : Set U := { w : U | w.1.1 ∈ arc u₀ }
      have hdiscU : ∀ a ∈ Au, ∀ b ∉ Au,
          ¬ (((cycleGraph (m + 3)).induce { u : Fin (m + 3) | count u = 0 }).induce U).Adj a b := by
        intro a ha b hb hadj
        apply hb
        exact harc_mem u₀ a.1 ha hu₀S b.1 hadj
      have hspl := signedRank_eq_add_of_disconnect _ σU Au hdiscU
      have hrAu :
          signedRank
            ((((cycleGraph (m + 3)).induce { u : Fin (m + 3) | count u = 0 }).induce U).induce Au)
            (induceSign σU Au) =
            if Odd (nextGap hg0 count hnon u₀ - 1) then
              nextGap hg0 count hnon u₀ - 2 else nextGap hg0 count hnon u₀ - 1 := by
        by_cases hd1 : nextGap hg0 count hnon u₀ = 1
        · have hif : (if Odd (nextGap hg0 count hnon u₀ - 1) then
              nextGap hg0 count hnon u₀ - 2 else nextGap hg0 count hnon u₀ - 1) = 0 := by
            rw [hd1]; simp
          rw [hif]
          refine signedRank_eq_zero_of_bot _ _ fun a _ _ ↦ ?_
          rcases a.2 with ⟨t, ht1, htd, _⟩
          omega
        · have hd2 : 2 ≤ nextGap hg0 count hnon u₀ := by
            have := (nextGap_spec hg0 count hnon u₀).1; omega
          have hdg : nextGap hg0 count hnon u₀ < m + 3 :=
            nextGap_lt_of_two hg0 count htwo u₀ (Finset.mem_filter.mp hu₀S).2
          obtain ⟨eArc⟩ := cycleGraph_induce_arc_iso hg u₀ hd2 hdg
          let eSub :
              ((((cycleGraph (m + 3)).induce { u : Fin (m + 3) | count u = 0 }).induce U).induce
                Au) ≃g (cycleGraph (m + 3)).induce (arc u₀) :=
            { toFun := fun x ↦ ⟨x.1.1.1, x.2⟩
              invFun := fun x ↦
                let hx0 : count x.1 = 0 := by
                  rcases x.2 with ⟨t, ht1, htd, hxt⟩
                  rw [show x.1 = ⟨(u₀.1 + t) % (m + 3), Nat.mod_lt _ hg0⟩ from Fin.ext hxt]
                  exact (nextGap_spec hg0 count hnon u₀).2.2.2 t ht1 htd
                let xv : V₀ := ⟨x.1, hx0⟩
                ⟨⟨xv, (hU xv).mpr ⟨u₀, Finset.mem_insert_self u₀ T, x.2⟩⟩, x.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_rel_iff' := Iff.rfl }
          let eTot := eSub.trans eArc
          let σP : Sym2 (Fin (nextGap hg0 count hnon u₀ - 1)) → ℤˣ :=
            fun ed ↦ induceSign σU Au (ed.map eTot.symm)
          rw [signedRank_eq_of_iso eTot (σ₂ := σP) fun a b _ ↦ by
            simp only [σP, Sym2.map_mk, RelIso.symm_apply_apply]]
          rw [lemma_2_1_pathGraph (nextGap hg0 count hnon u₀ - 1) (by omega) σP]
          split_ifs <;> omega
      have hAc : ∀ w : V₀,
          w ∈ { w : V₀ | ∃ x : (Auᶜ : Set U), x.1.1 = w } ↔ ∃ u ∈ T, w.1 ∈ arc u := by
        intro w
        constructor
        · rintro ⟨⟨⟨xw, hxwU⟩, hxAu⟩, rfl⟩
          rcases (hU xw).mp hxwU with ⟨u, huins, hxw⟩
          rcases Finset.mem_insert.mp huins with rfl | huT
          · exact False.elim (hxAu hxw)
          · exact ⟨u, huT, hxw⟩
        · rintro ⟨u, huT, hwu⟩
          have huS : u ∈ S := hTsub huT
          have hdisj := hdisj_or_eq u₀ hu₀S u huS (fun heq ↦ hu₀T (heq ▸ huT))
          have hnot : w.1 ∉ arc u₀ := fun hmem ↦
            Set.disjoint_left.mp hdisj (Or.inr hmem) (Or.inr hwu)
          have hwU : w ∈ U := (hU w).mpr ⟨u, Finset.mem_insert_of_mem huT, hwu⟩
          exact ⟨⟨⟨w, hwU⟩, hnot⟩, rfl⟩
      let Vc : Set V₀ := { w : V₀ | ∃ x : (Auᶜ : Set U), x.1.1 = w }
      let eVc : ((((cycleGraph (m + 3)).induce { u : Fin (m + 3) | count u = 0 }).induce U).induce
          (Auᶜ : Set U)) ≃g
          (((cycleGraph (m + 3)).induce { u : Fin (m + 3) | count u = 0 }).induce Vc) :=
        { toFun := fun x ↦ ⟨x.1.1, x, rfl⟩
          invFun := fun y ↦ Classical.choose y.2
          left_inv := fun x ↦ by
            have hx : ∃ x' : (Auᶜ : Set U), x'.1.1 = x.1.1 := ⟨x, rfl⟩
            exact Subtype.ext (Subtype.ext (Classical.choose_spec hx))
          right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2)
          map_rel_iff' := Iff.rfl }
      have hrAc :
          signedRank ((((cycleGraph (m + 3)).induce { u : Fin (m + 3) | count u = 0 }).induce
            U).induce (Auᶜ : Set U)) (induceSign σU (Auᶜ : Set U)) =
            ∑ u ∈ T, (if Odd (nextGap hg0 count hnon u - 1) then
              nextGap hg0 count hnon u - 2 else nextGap hg0 count hnon u - 1) := by
        let σVc : Sym2 Vc → ℤˣ := fun ed ↦ induceSign σU (Auᶜ : Set U) (ed.map eVc.symm)
        rw [signedRank_eq_of_iso eVc (σ₂ := σVc) fun a b _ ↦ by
          simp only [σVc, Sym2.map_mk, RelIso.symm_apply_apply]]
        exact ih hTsub Vc hAc σVc
      rw [hspl, hrAu, hrAc, Finset.sum_insert hu₀T]
  let eAll : ((cycleGraph (m + 3)).induce { u : Fin (m + 3) | count u = 0 }) ≃g
      (((cycleGraph (m + 3)).induce { u : Fin (m + 3) | count u = 0 }).induce
        (Set.univ : Set V₀)) :=
    { toFun := fun w ↦ ⟨w, trivial⟩
      invFun := fun w ↦ w.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hall : ∀ w : V₀, w ∈ (Set.univ : Set V₀) ↔ ∃ u ∈ S, w.1 ∈ arc u := fun w ↦ by
    refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
    rcases hcover w.1 with ⟨u, huS, hw⟩
    rcases hw with hwu | hwa
    · have h0 : count w.1 = 0 := w.2
      have hpos : 0 < count u := (Finset.mem_filter.mp huS).2
      rw [hwu] at h0
      omega
    · exact ⟨u, huS, hwa⟩
  let σAll : Sym2 (Set.univ : Set V₀) → ℤˣ := fun ed ↦ τ (ed.map eAll.symm)
  rw [signedRank_eq_of_iso eAll (σ₂ := σAll) fun a b _ ↦ by
    dsimp only [σAll]
    simp only [Sym2.map_mk, RelIso.symm_apply_apply]
    rfl]
  exact hsum_ind S Set.Subset.rfl Set.univ hall σAll

end CanonicalReduction

/-! ### 3. Main Characterization: Lemma 3.7 -/

section Lemma37

private lemma hasConsecutiveOddGaps_iff_nextGap {g : ℕ} (hg : 3 ≤ g) (count : Fin g → ℕ)
    (htwo : ∃ a b : Fin g, a ≠ b ∧ 0 < count a ∧ 0 < count b) :
    let hnon : ∃ w : Fin g, 0 < count w := ⟨htwo.choose, htwo.choose_spec.choose_spec.2.1⟩
    HasConsecutiveOddGaps count ↔
      ∀ u ∈ Finset.univ.filter (fun u : Fin g ↦ 0 < count u),
        Odd (nextGap (by omega) count hnon u - 1) := by
  intro hnon
  have hg0 : 0 < g := by omega
  rw [hasConsecutiveOddGaps_def]
  constructor
  · intro hgaps u hu
    have hcu : 0 < count u := (Finset.mem_filter.mp hu).2
    have hsp := nextGap_spec hg0 count hnon u
    have hlt := nextGap_lt_of_two hg0 count htwo u hcu
    exact hgaps u (nextGap hg0 count hnon u) hsp.1 hlt hcu hsp.2.2.1 hsp.2.2.2
  · intro hodd u d hd1 hdg hcu hcd hmid
    have hu : u ∈ Finset.univ.filter (fun u : Fin g ↦ 0 < count u) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩
    have hsp := nextGap_spec hg0 count hnon u
    have hlt := nextGap_lt_of_two hg0 count htwo u hcu
    have hd_le : nextGap hg0 count hnon u ≤ d := by
      by_contra hdn
      have hdlt : d < nextGap hg0 count hnon u := Nat.lt_of_not_le hdn
      have := hsp.2.2.2 d hd1 hdlt
      omega
    have hd_ge : d ≤ nextGap hg0 count hnon u := by
      by_contra hdn
      have hnglt : nextGap hg0 count hnon u < d := Nat.lt_of_not_le hdn
      have := hmid (nextGap hg0 count hnon u) hsp.1 hnglt
      have := hsp.2.2.1
      omega
    have hdeq : d = nextGap hg0 count hnon u := by omega
    rw [hdeq]
    exact hodd u hu

private lemma canonical_signedRank_attach {g : ℕ} (hg : 3 ≤ g) (count : Fin g → ℕ)
    (hpos : ∃ u : Fin g, 0 < count u) (σ : Sym2 (AttachVert g count) → ℤˣ) :
    signedRank ((SimpleGraph.cycleGraph g).attachPendants count) σ = g ↔
      Even g ∧ ((∃! u : Fin g, 0 < count u) ∨
        ((∃ u v : Fin g, u ≠ v ∧ 0 < count u ∧ 0 < count v) ∧ HasConsecutiveOddGaps count)) := by
  classical
  let S := Finset.univ.filter fun u : Fin g ↦ 0 < count u
  let _ : DecidablePred (attachVertIn count Finset.univ) := fun
    | Sum.inl w => inferInstanceAs (Decidable (w ∈ (Finset.univ : Finset (Fin g))))
    | Sum.inr p => inferInstanceAs (Decidable (p.1 ∈ (Finset.univ : Finset (Fin g))))
  let eUniv : (cycleGraph g).attachPendants count ≃g
      ((cycleGraph g).attachPendants count).induce
        { v : AttachVert g count | attachVertIn count Finset.univ v } :=
    { toFun := fun v ↦ ⟨v, by cases v <;> simp [attachVertIn]⟩
      invFun := fun v ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hred := signedRank_attachSub_eq hg count σ S.card Finset.univ (by simp [S])
  have hisoU : signedRank ((cycleGraph g).attachPendants count) σ =
      signedRank (((cycleGraph g).attachPendants count).induce
        { v : AttachVert g count | attachVertIn count Finset.univ v }) (induceSign σ _) :=
    signedRank_eq_of_iso eUniv fun a b _ ↦ by
      simp only [induceSign_mk]
      rfl
  rcases hred with ⟨τ, hred⟩
  rw [hisoU, hred]
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨hpos.choose,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos.choose_spec⟩⟩
  by_cases h1 : S.card = 1
  · rcases Finset.card_eq_one.mp h1 with ⟨u₀, hu₀S⟩
    have hm₀S : u₀ ∈ S := by rw [hu₀S]; exact Finset.mem_singleton_self u₀
    have hu₀pos : 0 < count u₀ := (Finset.mem_filter.mp hm₀S).2
    have huniq : ∃! u : Fin g, 0 < count u := ⟨u₀, hu₀pos, fun y hy ↦ by
      have hm : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      rw [hu₀S, Finset.mem_singleton] at hm
      exact hm⟩
    have hnot2 : ¬ ∃ u v : Fin g, u ≠ v ∧ 0 < count u ∧ 0 < count v := by
      rintro ⟨u, v, huv, hu, hv⟩
      exact huv ((huniq.unique hu hv))
    have hset : { u : Fin g | u ∈ (Finset.univ : Finset (Fin g)) ∧ count u = 0 } = {u₀}ᶜ := by
      ext u
      simp only [Set.mem_ofPred_eq, Finset.mem_univ, true_and, Set.mem_compl_iff,
        Set.mem_singleton_iff]
      refine ⟨fun h0 heq ↦ ?_, fun hne ↦ ?_⟩
      · subst heq; omega
      · by_contra h0
        exact hne (huniq.unique (Nat.pos_of_ne_zero h0) hu₀pos)
    obtain ⟨eC⟩ := cycleGraph_induce_compl_singleton_iso hg u₀
    let eR :
        (cycleGraph g).induce { u : Fin g | u ∈ (Finset.univ : Finset (Fin g)) ∧ count u = 0 } ≃g
        pathGraph (g - 1) :=
      { toFun := fun u ↦ eC ⟨u.1, hset ▸ u.2⟩
        invFun := fun i ↦ ⟨(eC.symm i).1, ⟨Finset.mem_univ _, by
          by_contra hpos
          exact (eC.symm i).2 (huniq.unique (Nat.pos_of_ne_zero hpos) hu₀pos)⟩⟩
        left_inv := fun u ↦ Subtype.ext
          (congrArg (Subtype.val : ({u₀}ᶜ : Set (Fin g)) → Fin g)
            (eC.symm_apply_apply ⟨u.1, hset ▸ u.2⟩))
        right_inv := fun i ↦ eC.apply_symm_apply i
        map_rel_iff' := fun {a b} ↦ eC.map_rel_iff }
    let σP : Sym2 (Fin (g - 1)) → ℤˣ := fun ed ↦ τ (ed.map eR.symm)
    have hrkR : signedRank ((cycleGraph g).induce
        { u : Fin g | u ∈ (Finset.univ : Finset (Fin g)) ∧ count u = 0 }) τ =
        if Odd (g - 1) then g - 2 else g - 1 := by
      rw [signedRank_eq_of_iso eR (σ₂ := σP) fun a b _ ↦ by
        dsimp only [σP]
        simp only [Sym2.map_mk, RelIso.symm_apply_apply]
        rfl,
        lemma_2_1_pathGraph (g - 1) (by omega) σP]
      split_ifs <;> omega
    rw [h1, hrkR]
    have hpar : Odd (g - 1) ↔ Even g := by
      rcases Nat.even_or_odd g with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · refine ⟨fun _ ↦ ⟨k, rfl⟩, fun _ ↦ ⟨k - 1, by omega⟩⟩
      · refine ⟨fun ⟨m, hm⟩ ↦ absurd (by omega : Even (2 * k + 1 - 1)) (by
          rw [hm]; exact Nat.not_even_two_mul_add_one m),
          fun hev ↦ absurd hev (by rintro ⟨m, hm⟩; omega)⟩
    constructor
    · intro h
      have hod : Odd (g - 1) := by by_contra hno; simp [hno] at h; omega
      exact ⟨hpar.mp hod, Or.inl huniq⟩
    · rintro ⟨hev, _⟩
      simp [hpar.mpr hev]; omega
  · have h2 : 2 ≤ S.card := by omega
    rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨a, haS, b, hbS, hab⟩
    have htwo : ∃ u v : Fin g, u ≠ v ∧ 0 < count u ∧ 0 < count v :=
      ⟨a, b, hab, (Finset.mem_filter.mp haS).2, (Finset.mem_filter.mp hbS).2⟩
    have hnot1 : ¬ (∃! u : Fin g, 0 < count u) := by
      rintro ⟨u, _, huq⟩
      exact hab ((huq a (Finset.mem_filter.mp haS).2).trans
        (huq b (Finset.mem_filter.mp hbS).2).symm)
    let τ' : Sym2 { u : Fin g // count u = 0 } → ℤˣ :=
      fun ed ↦ τ (ed.map fun u ↦ ⟨u.1, ⟨Finset.mem_univ u.1, u.2⟩⟩)
    have hre : signedRank ((cycleGraph g).induce
        { u : Fin g | u ∈ (Finset.univ : Finset (Fin g)) ∧ count u = 0 }) τ =
        signedRank ((cycleGraph g).induce { u : Fin g | count u = 0 }) τ' :=
      signedRank_eq_of_iso
        { toFun := fun u ↦ ⟨u.1, u.2.2⟩
          invFun := fun u ↦ ⟨u.1, ⟨Finset.mem_univ u.1, u.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl } fun _ _ _ ↦ rfl
    obtain ⟨hsum_g, hrk_sum⟩ := cycleGraph_compl_sum_arcs hg count htwo τ'
    have hsp := hasConsecutiveOddGaps_iff_nextGap hg count htwo
    dsimp only at hsp
    set hnon : ∃ w : Fin g, 0 < count w := ⟨htwo.choose, htwo.choose_spec.choose_spec.2.1⟩
    rw [hre, hrk_sum]
    have hterm : ∀ u ∈ S,
        2 + (if Odd (nextGap (by omega) count hnon u - 1) then
          nextGap (by omega) count hnon u - 2 else nextGap (by omega) count hnon u - 1) =
        nextGap (by omega) count hnon u +
          (if Odd (nextGap (by omega) count hnon u - 1) then 0 else 1) := by
      intro u hu
      have h1 : 1 ≤ nextGap (by omega) count hnon u := (nextGap_spec (by omega) count hnon u).1
      split_ifs with hod
      · have h2 : 2 ≤ nextGap (by omega) count hnon u := by
          rcases hod with ⟨m, hm⟩; omega
        omega
      · omega
    have hsum_eq : 2 * S.card + ∑ u ∈ S,
        (if Odd (nextGap (by omega) count hnon u - 1) then
          nextGap (by omega) count hnon u - 2 else nextGap (by omega) count hnon u - 1) =
        g + ∑ u ∈ S, (if Odd (nextGap (by omega) count hnon u - 1) then 0 else 1) := by
      calc 2 * S.card + ∑ u ∈ S,
            (if Odd (nextGap (by omega) count hnon u - 1) then
              nextGap (by omega) count hnon u - 2 else nextGap (by omega) count hnon u - 1)
          = ∑ u ∈ S, (2 + (if Odd (nextGap (by omega) count hnon u - 1) then
              nextGap (by omega) count hnon u - 2 else nextGap (by omega) count hnon u - 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ u ∈ S, (nextGap (by omega) count hnon u +
              (if Odd (nextGap (by omega) count hnon u - 1) then 0 else 1)) :=
            Finset.sum_congr rfl hterm
        _ = (∑ u ∈ S, nextGap (by omega) count hnon u) +
              ∑ u ∈ S, (if Odd (nextGap (by omega) count hnon u - 1) then 0 else 1) :=
            Finset.sum_add_distrib
        _ = g + ∑ u ∈ S, (if Odd (nextGap (by omega) count hnon u - 1) then 0 else 1) := by
            rw [hsum_g]
    rw [hsum_eq]
    constructor
    · intro h
      have hz : ∑ u ∈ S, (if Odd (nextGap (by omega) count hnon u - 1) then 0 else 1) = 0 := by
        omega
      have hodd : ∀ u ∈ S, Odd (nextGap (by omega) count hnon u - 1) := fun u hu ↦ by
        have h0 := Finset.sum_eq_zero_iff.mp hz u hu
        by_contra hno
        simp [hno] at h0
      have hev_each : ∀ u ∈ S, Even (nextGap (by omega) count hnon u) := fun u hu ↦ by
        have h1 : 1 ≤ nextGap (by omega) count hnon u := (nextGap_spec (by omega) count hnon u).1
        rcases hodd u hu with ⟨m, hm⟩
        exact ⟨m + 1, by omega⟩
      have hev_g : Even g := by
        rw [← hsum_g]
        exact Finset.sum_induction _ Even (fun _ _ ha hb ↦ ha.add hb) Even.zero hev_each
      exact ⟨hev_g, Or.inr ⟨htwo, hsp.mpr hodd⟩⟩
    · rintro ⟨_, h1' | ⟨_, hgaps⟩⟩
      · exact False.elim (hnot1 h1')
      · have hodd := hsp.mp hgaps
        have hz : ∑ u ∈ S, (if Odd (nextGap (by omega) count hnon u - 1) then 0 else 1) = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by simp [hodd u hu]
        omega

/-- **Lemma 3.7** (`\label{le:3.7}`, lines 327–340): a signed canonical unicyclic graph other
than a cycle has `signedRank G σ = G.girth` if and only if `Even G.girth` and either `G ∈ F₁` or
`G ∈ F₂` with an odd number of cycle vertices between any two consecutive star centers. -/
theorem lemma_3_7 {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hCanon : IsCanonicalUnicyclic G) (hNotCyc : ¬ IsCycleGraph G) :
    signedRank G σ = G.girth ↔
      Even G.girth ∧ (InCanonicalF1 G ∨ InCanonicalF2WithOddGaps G) := by
  classical
  rw [isCanonicalUnicyclic_def] at hCanon
  rcases hCanon with ⟨g, hg, count, ⟨e⟩⟩
  have hgt_attach := (attachPendants_girth (cycleGraph g) (cycleGraph_girth hg).1 count).2
  have hgirth : G.girth = g := by rw [e.girth_eq, hgt_attach, (cycleGraph_girth hg).2]
  have hNotCycA : ¬ IsCycleGraph ((cycleGraph g).attachPendants count) := fun hC ↦ by
    apply hNotCyc
    rw [isCycleGraph_def] at hC ⊢
    rw [Fintype.card_congr e.toEquiv]
    exact ⟨hC.1, ⟨e.trans hC.2.some⟩⟩
  have hpos : ∃ u : Fin g, 0 < count u := by
    by_contra hno
    push Not at hno
    exact hNotCycA ((attachPendants_cycleGraph_isCycleGraph_iff hg count).mpr
      fun u ↦ Nat.eq_zero_of_le_zero (hno u))
  let σ' : Sym2 (AttachVert g count) → ℤˣ := fun ed ↦ σ (ed.map e.symm)
  have hrk : signedRank G σ = signedRank ((cycleGraph g).attachPendants count) σ' :=
    signedRank_eq_of_iso e fun a b _ ↦ by
      change σ (Sym2.map e.symm (Sym2.map e s(a, b))) = σ s(a, b)
      rw [Sym2.map_map]; simp
  rw [hrk, hgirth, canonical_signedRank_attach hg count hpos σ']
  constructor
  · rintro ⟨hev, huniq | ⟨htwo, hgaps⟩⟩
    · refine ⟨hev, Or.inl ?_⟩
      rw [inCanonicalF1_def]
      exact ⟨g, hg, count, huniq, ⟨e⟩⟩
    · refine ⟨hev, Or.inr ?_⟩
      rw [inCanonicalF2WithOddGaps_def]
      exact ⟨g, hg, count, htwo, hgaps, ⟨e⟩⟩
  · rintro ⟨hev, hF1 | hF2⟩
    · refine ⟨hev, Or.inl ?_⟩
      rw [inCanonicalF1_def] at hF1
      rcases hF1 with ⟨g', hg', count', huniq', ⟨e'⟩⟩
      let eIso : (cycleGraph g).attachPendants count ≃g (cycleGraph g').attachPendants count' :=
        e.symm.trans e'
      have hgt' := (attachPendants_girth (cycleGraph g') (cycleGraph_girth hg').1 count').2
      have hgeq : g = g' := by
        have := eIso.girth_eq
        rw [hgt_attach, (cycleGraph_girth hg).2, hgt', (cycleGraph_girth hg').2] at this
        exact this
      subst hgeq
      obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
      have hMapInl : ∀ w : Fin (m + 3), ∃ w' : Fin (m + 3), eIso (Sum.inl w) = Sum.inl w' ∧
          count w = count' w' := fun w ↦ by
        have hdeg := eIso.degree_eq (Sum.inl w)
        cases himg : eIso (Sum.inl w) with
        | inl w' =>
          rw [himg, degree_attachPendants_inl, degree_attachPendants_inl,
            cycleGraph_degree_three_le, cycleGraph_degree_three_le] at hdeg
          exact ⟨w', rfl, by omega⟩
        | inr p' =>
          exfalso
          rw [himg, degree_attachPendants_inr, degree_attachPendants_inl,
            cycleGraph_degree_three_le] at hdeg
          omega
      rcases huniq' with ⟨u', hu', huniq''⟩
      rcases hpos with ⟨w₀, hw₀⟩
      refine ⟨w₀, hw₀, fun w hw ↦ ?_⟩
      rcases hMapInl w with ⟨w', hweq, hwc⟩
      rcases hMapInl w₀ with ⟨w₀', hw₀eq, hw₀c⟩
      exact Sum.inl.inj (eIso.injective
        (by rw [hweq, hw₀eq, huniq'' w' (by omega), huniq'' w₀' (by omega)]))
    · refine ⟨hev, Or.inr ?_⟩
      rw [inCanonicalF2WithOddGaps_def] at hF2
      rcases hF2 with ⟨g', hg', count', htwo', hgaps', ⟨e'⟩⟩
      let eIso : (cycleGraph g).attachPendants count ≃g (cycleGraph g').attachPendants count' :=
        e.symm.trans e'
      have hgt' := (attachPendants_girth (cycleGraph g') (cycleGraph_girth hg').1 count').2
      have hgeq : g = g' := by
        have := eIso.girth_eq
        rw [hgt_attach, (cycleGraph_girth hg).2, hgt', (cycleGraph_girth hg').2] at this
        exact this
      subst hgeq
      obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := ⟨g - 3, by omega⟩
      have hMapInl : ∀ w : Fin (m + 3), ∃ w' : Fin (m + 3), eIso (Sum.inl w) = Sum.inl w' ∧
          count w = count' w' := fun w ↦ by
        have hdeg := eIso.degree_eq (Sum.inl w)
        cases himg : eIso (Sum.inl w) with
        | inl w' =>
          rw [himg, degree_attachPendants_inl, degree_attachPendants_inl,
            cycleGraph_degree_three_le, cycleGraph_degree_three_le] at hdeg
          exact ⟨w', rfl, by omega⟩
        | inr p' =>
          exfalso
          rw [himg, degree_attachPendants_inr, degree_attachPendants_inl,
            cycleGraph_degree_three_le] at hdeg
          omega
      let φFun (w : Fin (m + 3)) : Fin (m + 3) := Classical.choose (hMapInl w)
      have hφ_spec (w : Fin (m + 3)) :
          eIso (Sum.inl w) = Sum.inl (φFun w) ∧ count w = count' (φFun w) :=
        Classical.choose_spec (hMapInl w)
      have hφ_bij : Function.Bijective φFun := Finite.injective_iff_bijective.mp fun a b hab ↦
        Sum.inl.inj <| eIso.injective <| by rw [(hφ_spec a).1, (hφ_spec b).1, hab]
      let φ : cycleGraph (m + 3) ≃g cycleGraph (m + 3) :=
        { toEquiv := Equiv.ofBijective φFun hφ_bij
          map_rel_iff' := fun {a b} ↦ by
            have hadj : ((cycleGraph (m + 3)).attachPendants count').Adj (eIso (Sum.inl a))
                (eIso (Sum.inl b)) ↔ ((cycleGraph (m + 3)).attachPendants count).Adj
                (Sum.inl a) (Sum.inl b) := eIso.map_rel_iff
            rw [(hφ_spec a).1, (hφ_spec b).1, attachPendants_adj_inl_inl,
              attachPendants_adj_inl_inl] at hadj
            exact hadj }
      have htwo : ∃ a b : Fin (m + 3), a ≠ b ∧ 0 < count a ∧ 0 < count b := by
        rcases htwo' with ⟨a', b', hab', ha', hb'⟩
        rcases hφ_bij.2 a' with ⟨a, ha⟩; rcases hφ_bij.2 b' with ⟨b, hb⟩
        exact ⟨a, b, fun h ↦ hab' (by rw [← ha, ← hb, h]),
          by rw [(hφ_spec a).2, ha]; exact ha', by rw [(hφ_spec b).2, hb]; exact hb'⟩
      have hsucc (u : Fin (m + 3)) :
          (⟨(u.1 + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) = u + 1 := Fin.ext <| by
        change (u.1 + 1) % (m + 3) = (u.1 + 1 % (m + 3)) % (m + 3)
        rw [Nat.mod_eq_of_lt (by omega : 1 < m + 3)]
      have hstep_adj : ∀ u : Fin (m + 3),
          (cycleGraph (m + 3)).Adj u ⟨(u.1 + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ := fun u ↦ by
        rw [hsucc u, cycleGraph_adj]; right
        rw [add_sub_cancel_left]
      open Fin.CommRing in
      have hrot_gen (s : Fin (m + 3)) (hs : s = 1 ∨ s = -1) (h1 : φ 1 - φ 0 = s) :
          ∀ u : Fin (m + 3), φ (u + 1) = φ u + s := by
        have hstep : ∀ (k : ℕ) (hk : k + 1 < m + 3),
            φ ⟨k + 1, hk⟩ - φ ⟨k, by omega⟩ = s := by
          intro k hk
          induction k with
          | zero =>
            have h0eq : (⟨0, by omega⟩ : Fin (m + 3)) = 0 := Fin.ext rfl
            have h1eq : (⟨1, hk⟩ : Fin (m + 3)) = 1 :=
              Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < m + 3)).symm
            rw [h0eq, h1eq]
            exact h1
          | succ n ih =>
            have hm1 := ih (by omega)
            have hadj : (cycleGraph (m + 3)).Adj ⟨n + 1, by omega⟩ ⟨n + 2, hk⟩ := by
              have hq := hstep_adj ⟨n + 1, by omega⟩
              exact (Fin.ext (Nat.mod_eq_of_lt hk) :
                ⟨((n + 1) + 1) % (m + 3), Nat.mod_lt _ (by omega)⟩ = ⟨n + 2, hk⟩) ▸ hq
            rcases cycleGraph_step_eq_one_or_neg_one (φ.map_rel_iff.mpr hadj) with h2 | h2 <;>
              rcases hs with rfl | rfl
            · exact h2
            · exfalso; have hinj := congrArg Fin.val (φ.injective
                (by linear_combination h2 + hm1 : φ ⟨n + 2, hk⟩ = φ ⟨n, by omega⟩))
              dsimp at hinj; omega
            · exfalso; have hinj := congrArg Fin.val (φ.injective
                (by linear_combination h2 + hm1 : φ ⟨n + 2, hk⟩ = φ ⟨n, by omega⟩))
              dsimp at hinj; omega
            · exact h2
        have hlin : ∀ (k : ℕ) (hk : k < m + 3),
            φ ⟨k, hk⟩ = φ 0 + (↑k : Fin (m + 3)) * s := by
          intro k hk
          induction k with
          | zero => simp
          | succ n ih =>
            have hst := hstep n hk; have ihm := ih (by omega)
            push_cast; linear_combination hst + ihm
        intro u
        by_cases hu : u.1 + 1 < m + 3
        · have heq : u + 1 = ⟨u.1 + 1, hu⟩ := (hsucc u).symm.trans (Fin.ext (Nat.mod_eq_of_lt hu))
          rw [heq, hlin (u.1 + 1) hu, hlin u.1 u.2]; push_cast; ring
        · have hug : u.1 = m + 3 - 1 := by omega
          have hu1 : u + 1 = 0 := Fin.ext <| by
            rw [← hsucc u, hug]; change (m + 3 - 1 + 1) % (m + 3) = 0
            rw [show m + 3 - 1 + 1 = m + 3 by omega, Nat.mod_self]
          have hg0 : (↑(m + 3) : Fin (m + 3)) = 0 := Fin.ext (by simp)
          have h0eq : φ u + s = φ 0 := by
            rw [show u = ⟨m + 3 - 1, by omega⟩ from Fin.ext hug, hlin (m + 3 - 1) (by omega),
              add_assoc, show (↑(m + 3 - 1) : Fin (m + 3)) * s + s =
                (↑(m + 3 - 1 + 1) : Fin (m + 3)) * s by push_cast; ring,
              show m + 3 - 1 + 1 = m + 3 by omega, hg0, zero_mul, add_zero]
          rw [hu1, h0eq]
      have hcyc_rot : (∀ u : Fin (m + 3), φ (u + 1) = φ u + 1) ∨
          (∀ u : Fin (m + 3), φ (u + 1) = φ u - 1) := by
        have h0 := φ.map_rel_iff.mpr (hstep_adj 0)
        rw [hsucc 0, zero_add] at h0
        rcases cycleGraph_step_eq_one_or_neg_one h0 with h1 | h1
        · exact Or.inl (hrot_gen 1 (Or.inl rfl) h1)
        · exact Or.inr fun u ↦ by simpa [sub_eq_add_neg] using hrot_gen (-1) (Or.inr rfl) h1 u
      open Fin.CommRing in
      refine ⟨htwo, ?_⟩
      rw [hasConsecutiveOddGaps_def] at hgaps' ⊢
      have hfin_add (w : Fin (m + 3)) (t : ℕ) :
          (⟨(w.1 + t) % (m + 3), Nat.mod_lt _ (by omega)⟩ : Fin (m + 3)) =
            w + (↑t : Fin (m + 3)) :=
        Fin.ext <| by simp [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
      rcases hcyc_rot with hpos_rot | hneg_rot
      · have hfwd : ∀ (u : Fin (m + 3)) (t : ℕ),
            φ (u + (↑t : Fin (m + 3))) = φ u + (↑t : Fin (m + 3)) := by
          intro u t
          induction t with
          | zero => simp
          | succ n ih =>
            rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hpos_rot (u + (↑n : Fin (m + 3))), ih,
              add_assoc]
        intro u d hd1 hdg hcu hcd hmid
        simp_rw [hfin_add] at hcd hmid ⊢
        have hu' : 0 < count' (φ u) := by
          change 0 < count' (φFun u)
          rw [← (hφ_spec u).2]; exact hcu
        have hd' : 0 < count' (⟨((φ u).1 + d) % (m + 3), Nat.mod_lt _ (by omega)⟩) := by
          rw [hfin_add, ← hfwd u d]; change 0 < count' (φFun (u + (↑d : Fin (m + 3))))
          rw [← (hφ_spec (u + (↑d : Fin (m + 3)))).2]; exact hcd
        refine hgaps' (φ u) d hd1 hdg hu' hd' fun t ht1 htd ↦ ?_
        rw [hfin_add, ← hfwd u t]; change count' (φFun (u + (↑t : Fin (m + 3)))) = 0
        rw [← (hφ_spec (u + (↑t : Fin (m + 3)))).2]; exact hmid t ht1 htd
      · have hbwd : ∀ (w : Fin (m + 3)) (s : ℕ),
            φ w = φ (w + (↑s : Fin (m + 3))) + (↑s : Fin (m + 3)) := by
          intro w s
          induction s with
          | zero => simp
          | succ n ih =>
            have hs := hneg_rot (w + (↑n : Fin (m + 3)))
            rw [Nat.cast_add, Nat.cast_one,
              show w + ((↑n : Fin (m + 3)) + 1) = w + ↑n + 1 from (add_assoc _ _ _).symm,
              hs, ih]
            ring
        intro u d hd1 hdg hcu hcd hmid
        simp_rw [hfin_add] at hcd hmid ⊢
        let u' : Fin (m + 3) := φ (u + (↑d : Fin (m + 3)))
        have hu' : 0 < count' u' := by
          change 0 < count' (φFun (u + (↑d : Fin (m + 3))))
          rw [← (hφ_spec (u + (↑d : Fin (m + 3)))).2]; exact hcd
        have hd' : 0 < count' ⟨(u'.1 + d) % (m + 3), Nat.mod_lt _ (by omega)⟩ := by
          rw [hfin_add, show u' + (↑d : Fin (m + 3)) = φ u from (hbwd u d).symm]
          change 0 < count' (φFun u)
          rw [← (hφ_spec u).2]; exact hcu
        refine hgaps' u' d hd1 hdg hu' hd' fun s hs1 hsd ↦ ?_
        have hstep_s : u + (↑(d - s) : Fin (m + 3)) + (↑s : Fin (m + 3)) =
            u + (↑d : Fin (m + 3)) := by
          rw [add_assoc, ← Nat.cast_add, show d - s + s = d by omega]
        have heq_u' : u' + (↑s : Fin (m + 3)) = φ (u + (↑(d - s) : Fin (m + 3))) := by
          have := hbwd (u + (↑(d - s) : Fin (m + 3))) s
          rw [hstep_s] at this
          exact this.symm
        rw [hfin_add, heq_u']
        change count' (φFun (u + (↑(d - s) : Fin (m + 3)))) = 0
        rw [← (hφ_spec (u + (↑(d - s) : Fin (m + 3)))).2]
        exact hmid (d - s) (by omega) (by omega)

end Lemma37

end Papers.arxiv_2109_02830

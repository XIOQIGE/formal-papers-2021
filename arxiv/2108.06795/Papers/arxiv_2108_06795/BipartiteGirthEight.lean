module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grahame Erskine, Terry Griggs, Jozef Širáň,
   "Fragments in symmetric configurations with block size 3", arXiv:2108.06795,
   https://arxiv.org/abs/2108.06795. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06795.Fragments
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

import Mathlib.Data.Finset.Powerset

/-!
# Cubic Bipartite Girth-8 Graphs and the Cremona–Richmond Configuration

Formalization in Lean under standard Lean axioms of the bidirectional correspondence between
triangle-free symmetric configurations $v_3$ and cubic bipartite graphs of girth at least `8`,
embedded `10`-cycles, the symplectic quadrangle `W(2)` witness, and the explicit Cremona–Richmond
configuration $15_3$ (`GQ(2, 2)`) on a `6`-element set from Section 2 of Erskine, Griggs, and
Širáň, *"Fragments in symmetric configurations with block size 3"* (`arXiv:2108.06795v1`,
`arXiv:2108.06795`).

## Main declarations

- `Papers.arxiv_2108_06795.TenCycle`, `Papers.arxiv_2108_06795.HasTenCycle`,
  `Papers.arxiv_2108_06795.Iso.hasTenCycle_iff`:
  embedded `10`-cycles in simple graphs and invariance under graph isomorphism.
- `Papers.arxiv_2108_06795.BipPoint`, `Papers.arxiv_2108_06795.BipLine`,
  `Papers.arxiv_2108_06795.instMembershipBipPointLine`,
  `Papers.arxiv_2108_06795.leviGraphBipIso`, `Papers.arxiv_2108_06795.fintypeCard_bipPoint`,
  `Papers.arxiv_2108_06795.fintypeCard_bipLine`,
  `Papers.arxiv_2108_06795.partialLinear_of_six_le_egirth`,
  `Papers.arxiv_2108_06795.isSymmetricConfig_of_isRegularOfDegree_three`,
  `Papers.arxiv_2108_06795.hasNoTriangles_iff_eight_le_egirth_leviGraph`,
  `Papers.arxiv_2108_06795.hasNoTriangles_iff_eight_le_egirth`,
  `Papers.arxiv_2108_06795.partialLinear_and_hasNoTriangles_iff_eight_le_egirth`:
  point-line configuration associated with a `Bool`-colored bipartite graph and equivalence
  between triangle-free symmetric configurations $v_3$ and cubic bipartite graphs of girth `≥ 8`.
- `Papers.arxiv_2108_06795.CremonaRichmondPoint`,
  `Papers.arxiv_2108_06795.CremonaRichmondLine`,
  `Papers.arxiv_2108_06795.isConnectedSymmetricConfig_cremonaRichmond`,
  `Papers.arxiv_2108_06795.hasNoTriangles_cremonaRichmond`,
  `Papers.arxiv_2108_06795.egirth_leviGraph_cremonaRichmond`,
  `Papers.arxiv_2108_06795.hasTenCycle_leviGraph_cremonaRichmond`:
  explicit `6`-element subset/partition model of the Cremona–Richmond configuration $15_3$ and
  its Tutte `8`-cage Levi graph invariants.

## Source correspondence

- `Fragments.tex` (`arXiv:2108.06795v1`), Section
  ``: correspondence between triangle-free symmetric configurations $v_3$ and
  cubic bipartite graphs of girth at least `8`, and the explicit `6`-set pair/partition
  construction of the Cremona–Richmond configuration $15_3$ in the proof of ``.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_06795

/-! ### Embedded `10`-cycles -/

section TenCycles

/-- An embedded `10`-cycle in a simple graph `G`: a sequence `c : Fin 10 → V` of pairwise
distinct vertices in which consecutive vertices modulo `10` are adjacent in `G`. -/
@[ext]
structure TenCycle {V : Type*} (G : SimpleGraph V) where
  /-- The cyclic `10`-tuple of vertices. -/
  toFun : Fin 10 → V
  /-- Injectivity of the vertex map. -/
  injective' : Function.Injective toFun
  /-- Adjacency of consecutive vertices modulo `10`. -/
  adj' : ∀ i : Fin 10, G.Adj (toFun i) (toFun (i + 1))

instance {V : Type*} {G : SimpleGraph V} : CoeFun (TenCycle G) (fun _ ↦ Fin 10 → V) :=
  ⟨TenCycle.toFun⟩

/-- The vertices of an embedded `10`-cycle are pairwise distinct. -/
lemma TenCycle.injective {V : Type*} {G : SimpleGraph V} (c : TenCycle G) :
    Function.Injective c := c.injective'

/-- Consecutive vertices modulo `10` in an embedded `10`-cycle are adjacent in `G`. -/
lemma TenCycle.adj {V : Type*} {G : SimpleGraph V} (c : TenCycle G) (i : Fin 10) :
    G.Adj (c i) (c (i + 1)) := c.adj' i

/-- Transport an embedded `10`-cycle forward along a graph embedding. -/
@[expose] def TenCycle.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (c : TenCycle G) : TenCycle H :=
  ⟨f ∘ c, f.injective.comp c.injective, fun i ↦ f.map_rel_iff.mpr (c.adj i)⟩

/-- Definitional unfolding of `TenCycle.map`. -/
lemma TenCycle.map_def {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (c : TenCycle G) : (c.map f : Fin 10 → W) = f ∘ c := rfl

/-- Evaluation of `TenCycle.map` at an index `i : Fin 10`. -/
@[simp, grind =] lemma TenCycle.map_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (c : TenCycle G) (i : Fin 10) : c.map f i = f (c i) := rfl

/-- Existence of an embedded `10`-cycle in a simple graph `G`. -/
@[expose] def HasTenCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : Fin 10 → V, Function.Injective c ∧ ∀ i : Fin 10, G.Adj (c i) (c (i + 1))

/-- Definitional unfolding of `HasTenCycle`. -/
lemma hasTenCycle_def {V : Type*} (G : SimpleGraph V) :
    HasTenCycle G =
      ∃ c : Fin 10 → V, Function.Injective c ∧ ∀ i : Fin 10, G.Adj (c i) (c (i + 1)) := rfl

/-- Explicit characterization of `HasTenCycle`. -/
@[simp, grind =] lemma hasTenCycle_iff {V : Type*} {G : SimpleGraph V} :
    HasTenCycle G ↔
      ∃ c : Fin 10 → V, Function.Injective c ∧ ∀ i : Fin 10, G.Adj (c i) (c (i + 1)) := Iff.rfl

/-- `HasTenCycle G` holds if and only if `TenCycle G` is nonempty. -/
lemma hasTenCycle_iff_nonempty_tenCycle {V : Type*} {G : SimpleGraph V} :
    HasTenCycle G ↔ Nonempty (TenCycle G) :=
  ⟨fun ⟨c, hinj, hadj⟩ ↦ ⟨⟨c, hinj, hadj⟩⟩, fun ⟨c⟩ ↦ ⟨c.toFun, c.injective', c.adj'⟩⟩

/-- Existence of an embedded `10`-cycle is invariant under graph isomorphism. -/
lemma Iso.hasTenCycle_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : HasTenCycle G ↔ HasTenCycle H := by
  rw [hasTenCycle_iff_nonempty_tenCycle, hasTenCycle_iff_nonempty_tenCycle]
  exact ⟨fun ⟨c⟩ ↦ ⟨c.map e.toEmbedding⟩, fun ⟨c⟩ ↦ ⟨c.map e.symm.toEmbedding⟩⟩

end TenCycles

/-! ### Bipartite girth-`8` configuration bridge -/

section BipartiteConfigurationBridge

/-- Point carrier of the incidence configuration associated with a `Bool`-colored bipartite graph
`G`, consisting of the vertices colored `false`. -/
@[ext]
structure BipPoint {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool) where
  /-- Underlying graph vertex. -/
  val : V
  /-- Proof that the vertex lies in the `false` color class. -/
  color_eq : col val = false

/-- Line carrier of the incidence configuration associated with a `Bool`-colored bipartite graph
`G`, consisting of the vertices colored `true`. -/
@[ext]
structure BipLine {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool) where
  /-- Underlying graph vertex. -/
  val : V
  /-- Proof that the vertex lies in the `true` color class. -/
  color_eq : col val = true

/-- Canonical equivalence between `BipPoint col` and `{x : V // col x = false}`. -/
@[expose] def bipPointEquivSubtype {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool) :
    BipPoint col ≃ {x : V // col x = false} :=
  ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical equivalence between `BipLine col` and `{y : V // col y = true}`. -/
@[expose] def bipLineEquivSubtype {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool) :
    BipLine col ≃ {y : V // col y = true} :=
  ⟨fun l ↦ ⟨l.1, l.2⟩, fun y ↦ ⟨y.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `bipPointEquivSubtype`. -/
lemma bipPointEquivSubtype_def {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool) :
    (bipPointEquivSubtype col : BipPoint col → {x : V // col x = false}) =
      fun p ↦ ⟨p.1, p.2⟩ := rfl

/-- Definitional unfolding of `bipLineEquivSubtype`. -/
lemma bipLineEquivSubtype_def {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool) :
    (bipLineEquivSubtype col : BipLine col → {y : V // col y = true}) = fun l ↦ ⟨l.1, l.2⟩ := rfl

/-- Finite type instance on `BipPoint col` when `V` is finite. -/
instance instFintypeBipPoint {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool)
    [Fintype V] : Fintype (BipPoint col) :=
  Fintype.ofEquiv {x : V // col x = false} (bipPointEquivSubtype col).symm

/-- Finite type instance on `BipLine col` when `V` is finite. -/
instance instFintypeBipLine {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool)
    [Fintype V] : Fintype (BipLine col) :=
  Fintype.ofEquiv {y : V // col y = true} (bipLineEquivSubtype col).symm

/-- Decidable equality on `BipPoint col`. -/
instance instDecidableEqBipPoint {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool)
    [DecidableEq V] : DecidableEq (BipPoint col) :=
  fun p q ↦ decidable_of_iff (p.1 = q.1) ⟨fun h ↦ BipPoint.ext h, congrArg BipPoint.val⟩

/-- Decidable equality on `BipLine col`. -/
instance instDecidableEqBipLine {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool)
    [DecidableEq V] : DecidableEq (BipLine col) :=
  fun l₁ l₂ ↦ decidable_of_iff (l₁.1 = l₂.1) ⟨fun h ↦ BipLine.ext h, congrArg BipLine.val⟩

/-- Point-line incidence on `(BipPoint col, BipLine col)` induced by adjacency in `G`. -/
instance instMembershipBipPointLine {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool) :
    Membership (BipPoint col) (BipLine col) := ⟨fun l p ↦ G.Adj p.1 l.1⟩

/-- Definitional unfolding of point-line incidence in `(BipPoint col, BipLine col)`. -/
lemma bipPoint_mem_bipLine_def {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool) :
    (Membership.mem : BipLine col → BipPoint col → Prop) = fun l p ↦ G.Adj p.1 l.1 := rfl

/-- A point `p : BipPoint col` is incident to a line `l : BipLine col` iff `G.Adj p.1 l.1`. -/
@[simp, grind =] lemma bipPoint_mem_bipLine_iff {V : Type*} {G : SimpleGraph V}
    {col : G.Coloring Bool} (p : BipPoint col) (l : BipLine col) :
    p ∈ l ↔ G.Adj p.1 l.1 := Iff.rfl

/-- Decidable incidence on `(BipPoint col, BipLine col)` from decidable adjacency on `G`. -/
instance instDecidableMemBipPointLine {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool)
    [DecidableRel G.Adj] (p : BipPoint col) (l : BipLine col) : Decidable (p ∈ l) :=
  ‹DecidableRel G.Adj› p.1 l.1

/-- Graph isomorphism between `Configuration.leviGraph (BipPoint col) (BipLine col)` and `G`. -/
def leviGraphBipIso {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool) :
    Configuration.leviGraph (BipPoint col) (BipLine col) ≃g G where
  toFun := Sum.elim BipPoint.val BipLine.val
  invFun x :=
    if h : col x = false then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, Bool.eq_true_of_not_eq_false h⟩
  left_inv u := by rcases u with ⟨x, hx⟩ | ⟨y, hy⟩ <;> simp_all
  right_inv x := by dsimp; split_ifs <;> rfl
  map_rel_iff' {u v} := by
    rcases u with p | l <;> rcases v with q | m
    · exact ⟨fun hadj ↦ False.elim (col.valid hadj (p.2.trans q.2.symm)),
        fun h ↦ False.elim (Configuration.not_leviGraph_adj_inl_inl h)⟩
    · simp [Configuration.leviGraph_adj_inl_inr]
    · simp [Configuration.leviGraph_adj_inr_inl, G.adj_comm]
    · exact ⟨fun hadj ↦ False.elim (col.valid hadj (l.2.trans m.2.symm)),
        fun h ↦ False.elim (Configuration.not_leviGraph_adj_inr_inr h)⟩

/-- Definitional unfolding of the underlying map of `leviGraphBipIso`. -/
lemma leviGraphBipIso_def {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool) :
    (leviGraphBipIso col : BipPoint col ⊕ BipLine col → V) =
      Sum.elim BipPoint.val BipLine.val := by ext u; cases u <;> rfl

/-- Evaluation of `leviGraphBipIso` on a point vertex `Sum.inl p`. -/
@[simp, grind =] lemma leviGraphBipIso_apply_inl {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring Bool) (p : BipPoint col) : leviGraphBipIso col (Sum.inl p) = p.1 := by
  rfl

/-- Evaluation of `leviGraphBipIso` on a line vertex `Sum.inr l`. -/
@[simp, grind =] lemma leviGraphBipIso_apply_inr {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring Bool) (l : BipLine col) : leviGraphBipIso col (Sum.inr l) = l.1 := by
  rfl

/-- Double-counting edges across a `Bool`-coloring of a `k`-regular graph (`0 < k`) of order
`2 * v` shows that each color class has cardinality `v`. -/
theorem fintypeCard_bipPoint_and_bipLine {V : Type*} {G : SimpleGraph V}
    [Fintype V] [G.LocallyFinite] {k v : ℕ} (hk : 0 < k) (hreg : G.IsRegularOfDegree k)
    (col : G.Coloring Bool) (hcard : Fintype.card V = 2 * v) :
    Fintype.card (BipPoint col) = v ∧ Fintype.card (BipLine col) = v := by
  classical
  let s : Finset V := Finset.univ.filter (fun x ↦ col x = false)
  let t : Finset V := Finset.univ.filter (fun y ↦ col y = true)
  have hdisj : Disjoint (s : Set V) (t : Set V) := by
    rw [Set.disjoint_left]
    intro x hxs hxt
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, s, t] at hxs hxt
    exact Bool.false_ne_true (hxs.symm.trans hxt)
  have hbip : G.IsBipartiteWith (s : Set V) (t : Set V) := by
    refine ⟨hdisj, fun {x y} hxy ↦ ?_⟩
    have hne : col x ≠ col y := col.valid hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, s, t]
    cases hx : col x <;> cases hy : col y <;> simp_all
  have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq hbip
  have hs_sum : ∑ x ∈ s, G.degree x = #s * k := by
    simp_rw [hreg.degree_eq, Finset.sum_const, smul_eq_mul]
  have ht_sum : ∑ y ∈ t, G.degree y = #t * k := by
    simp_rw [hreg.degree_eq, Finset.sum_const, smul_eq_mul]
  have hst_eq : #s = #t := Nat.eq_of_mul_eq_mul_right hk (hs_sum.symm.trans (hsum.trans ht_sum))
  have hunion : s ∪ t = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, s, t]
    cases col x <;> simp
  have hst_add : #s + #t = 2 * v := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_coe.mp hdisj), hunion,
      Finset.card_univ, hcard]
  have h1 : Fintype.card (BipPoint col) = #s :=
    (Fintype.card_congr (bipPointEquivSubtype col)).trans (Fintype.card_subtype _)
  have h2 : Fintype.card (BipLine col) = #t :=
    (Fintype.card_congr (bipLineEquivSubtype col)).trans (Fintype.card_subtype _)
  omega

/-- Each point class of a finite `3`-regular bipartite graph of order `2 * v` has size `v`. -/
theorem fintypeCard_bipPoint {V : Type*} {G : SimpleGraph V}
    [Fintype V] [G.LocallyFinite] {v : ℕ} (hreg : G.IsRegularOfDegree 3)
    (col : G.Coloring Bool) (hcard : Fintype.card V = 2 * v) :
    Fintype.card (BipPoint col) = v :=
  (fintypeCard_bipPoint_and_bipLine (by decide) hreg col hcard).1

/-- Each line class of a finite `3`-regular bipartite graph of order `2 * v` has size `v`. -/
theorem fintypeCard_bipLine {V : Type*} {G : SimpleGraph V}
    [Fintype V] [G.LocallyFinite] {v : ℕ} (hreg : G.IsRegularOfDegree 3)
    (col : G.Coloring Bool) (hcard : Fintype.card V = 2 * v) :
    Fintype.card (BipLine col) = v :=
  (fintypeCard_bipPoint_and_bipLine (by decide) hreg col hcard).2

/-- Extract an explicit `Bool`-coloring from `G.IsBipartite`. -/
noncomputable def coloringBoolOfIsBipartite {V : Type*} {G : SimpleGraph V}
    (hbip : G.IsBipartite) : G.Coloring Bool :=
  let col := Classical.choice hbip
  SimpleGraph.Coloring.mk (fun v ↦ decide (col v = 0)) fun {u v} huv ↦ by
    have hne := col.valid huv
    have hu2 : (col u).1 = 0 ∨ (col u).1 = 1 := by omega
    have hv2 : (col v).1 = 0 ∨ (col v).1 = 1 := by omega
    rcases hu2 with hu0 | hu1 <;> rcases hv2 with hv0 | hv1
    · exact absurd (Fin.ext (hu0.trans hv0.symm)) hne
    · have hu' : col u = 0 := Fin.ext hu0; have hv' : col v = 1 := Fin.ext hv1; simp [hu', hv']
    · have hu' : col u = 1 := Fin.ext hu1; have hv' : col v = 0 := Fin.ext hv0; simp [hu', hv']
    · exact absurd (Fin.ext (hu1.trans hv1.symm)) hne

/-- If `G` has extended girth at least `6`, then `(BipPoint col, BipLine col)` is partial
linear. -/
theorem partialLinear_of_six_le_egirth {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring Bool) (hg : 6 ≤ G.egirth) :
    Configuration.PartialLinear (BipPoint col) (BipLine col) := by
  rw [← Configuration.six_le_egirth_leviGraph_iff_partialLinear, (leviGraphBipIso col).egirth_eq]
  exact hg

private def leviBipNeighborEquiv {V : Type*} {G : SimpleGraph V} (col : G.Coloring Bool)
    (u : BipPoint col ⊕ BipLine col) :
    (Configuration.leviGraph (BipPoint col) (BipLine col)).neighborSet u ≃
      G.neighborSet (leviGraphBipIso col u) where
  toFun y := ⟨leviGraphBipIso col y.1, (leviGraphBipIso col).map_rel_iff.mpr y.2⟩
  invFun z := ⟨(leviGraphBipIso col).symm z.1, by
    have hz : G.Adj (leviGraphBipIso col u) z.1 := z.2
    rw [← (leviGraphBipIso col).apply_symm_apply z.1, (leviGraphBipIso col).map_rel_iff] at hz
    exact hz⟩
  left_inv y := Subtype.ext ((leviGraphBipIso col).symm_apply_apply y.1)
  right_inv z := Subtype.ext ((leviGraphBipIso col).apply_symm_apply z.1)

/-- If `G` is `k`-regular, then `(BipPoint col, BipLine col)` is a `k`-symmetric
configuration. -/
theorem isSymmetricConfig_of_isRegularOfDegree {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (col : G.Coloring Bool) (hreg : G.IsRegularOfDegree k) :
    Configuration.IsSymmetricConfig (BipPoint col) (BipLine col) k := by
  let _ : (Configuration.leviGraph (BipPoint col) (BipLine col)).LocallyFinite :=
    fun u ↦ Fintype.ofEquiv _ (leviBipNeighborEquiv col u).symm
  rw [← Configuration.isRegularOfDegree_leviGraph_iff]
  intro u
  rw [← SimpleGraph.card_neighborSet_eq_degree,
    Fintype.card_congr (leviBipNeighborEquiv col u), SimpleGraph.card_neighborSet_eq_degree,
    hreg (leviGraphBipIso col u)]

/-- If `G` is cubic (`3`-regular), then `(BipPoint col, BipLine col)` is a `3`-symmetric
configuration. -/
theorem isSymmetricConfig_of_isRegularOfDegree_three {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (col : G.Coloring Bool) (hreg : G.IsRegularOfDegree 3) :
    Configuration.IsSymmetricConfig (BipPoint col) (BipLine col) 3 :=
  isSymmetricConfig_of_isRegularOfDegree col hreg

private lemma not_six_cycle_leviGraph_inl {P L : Type*} [Membership P L]
    (hnt : Configuration.HasNoTriangles P L) {p₁ : P}
    {w : (Configuration.leviGraph P L).Walk (Sum.inl p₁) (Sum.inl p₁)} (hw : w.IsCycle) :
    w.length ≠ 6 := by
  intro hlen
  rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, _ | ⟨h₆, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  rename_i v₁ v₂ v₃ v₄ v₅
  have hnd := hw.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases v₁ with _ | l₁; · exact h₁
  rcases v₂ with p₂ | _; swap; · exact h₂
  rcases v₃ with _ | l₂; · exact h₃
  rcases v₄ with p₃ | _; swap; · exact h₄
  rcases v₅ with _ | l₃; · exact h₅
  obtain ⟨_, hl₁₂, _, hl₁₃, _⟩ := hnd.1
  obtain ⟨_, hp₂₃, _, hp₂₁⟩ := hnd.2.1
  obtain ⟨_, hl₂₃, _⟩ := hnd.2.2.1
  have hp₃₁ := hnd.2.2.2.1.2
  exact hnt p₁ p₂ p₃ l₁ l₂ l₃ (fun h ↦ hp₂₁ (congrArg Sum.inl h.symm))
    (fun h ↦ hp₃₁ (congrArg Sum.inl h.symm)) (fun h ↦ hp₂₃ (congrArg Sum.inl h))
    (fun h ↦ hl₁₂ (congrArg Sum.inr h)) (fun h ↦ hl₁₃ (congrArg Sum.inr h))
    (fun h ↦ hl₂₃ (congrArg Sum.inr h)) h₁ h₂ h₃ h₄ h₅ h₆

private lemma not_six_cycle_leviGraph_inr {P L : Type*} [Membership P L]
    (hnt : Configuration.HasNoTriangles P L) {l₁ : L}
    {w : (Configuration.leviGraph P L).Walk (Sum.inr l₁) (Sum.inr l₁)} (hw : w.IsCycle) :
    w.length ≠ 6 := by
  intro hlen
  rcases w with _ | ⟨h₁, _ | ⟨h₂, _ | ⟨h₃, _ | ⟨h₄, _ | ⟨h₅, _ | ⟨h₆, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
  rename_i v₁ v₂ v₃ v₄ v₅
  have hnd := hw.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases v₁ with p₁ | _; swap; · exact h₁
  rcases v₂ with _ | l₃; · exact h₂
  rcases v₃ with p₂ | _; swap; · exact h₃
  rcases v₄ with _ | l₂; · exact h₄
  rcases v₅ with p₃ | _; swap; · exact h₅
  obtain ⟨_, hp₁₂, _, hp₁₃, _⟩ := hnd.1
  obtain ⟨_, hl₃₂, _, hl₃₁⟩ := hnd.2.1
  obtain ⟨_, hp₂₃, _⟩ := hnd.2.2.1
  have hl₂₁ := hnd.2.2.2.1.2
  exact hnt p₁ p₃ p₂ l₁ l₂ l₃ (fun h ↦ hp₁₃ (congrArg Sum.inl h))
    (fun h ↦ hp₁₂ (congrArg Sum.inl h)) (fun h ↦ hp₂₃ (congrArg Sum.inl h.symm))
    (fun h ↦ hl₂₁ (congrArg Sum.inr h.symm)) (fun h ↦ hl₃₁ (congrArg Sum.inr h.symm))
    (fun h ↦ hl₃₂ (congrArg Sum.inr h.symm)) h₁ h₆ h₅ h₄ h₃ h₂

/-- A partial linear configuration `(P, L)` has no triangles if and only if its Levi incidence
graph has extended girth at least `8`. -/
theorem hasNoTriangles_iff_eight_le_egirth_leviGraph {P L : Type*} [Membership P L]
    [Configuration.PartialLinear P L] :
    Configuration.HasNoTriangles P L ↔ 8 ≤ (Configuration.leviGraph P L).egirth := by
  constructor
  · intro hnt
    rw [SimpleGraph.le_egirth]
    intro u w hw
    have h4 := Configuration.four_le_length_of_isCycle_leviGraph hw
    obtain ⟨m, hm⟩ := Configuration.even_length_walk_leviGraph_self w
    have hne4 :=
      Configuration.forall_isCycle_length_ne_four_leviGraph_iff_partialLinear.mpr
        inferInstance u w hw
    have hne6 : w.length ≠ 6 := by
      rcases u with p₁ | l₁
      · exact not_six_cycle_leviGraph_inl hnt hw
      · exact not_six_cycle_leviGraph_inr hnt hw
    change ((8 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞)
    exact Nat.cast_le.mpr (by omega)
  · intro hg
    rw [Configuration.hasNoTriangles_iff]
    intro p₁ p₂ p₃ l₁ l₂ l₃ hp₁₂ hp₁₃ hp₂₃ hl₁₂ hl₁₃ hl₂₃ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃
    let w : (Configuration.leviGraph P L).Walk (Sum.inl p₁) (Sum.inl p₁) :=
      .cons (Configuration.leviGraph_adj_inl_inr.mpr h₁₁)
        (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₂₁)
          (.cons (Configuration.leviGraph_adj_inl_inr.mpr h₂₂)
            (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₃₂)
              (.cons (Configuration.leviGraph_adj_inl_inr.mpr h₃₃)
                (.cons (Configuration.leviGraph_adj_inr_inl.mpr h₁₃) .nil)))))
    have hw : w.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp [w, SimpleGraph.Walk.isPath_def, hp₁₂.symm, hp₁₃.symm, hp₂₃,
        hl₁₂, hl₁₃, hl₂₃], by simp [w]⟩
    exact absurd (Nat.cast_le.mp (hg.trans hw.egirth_le_length : (8 : ℕ∞) ≤ 6)) (by decide)

/-- When `6 ≤ G.egirth`, `(BipPoint col, BipLine col)` has no triangles if and only if
`8 ≤ G.egirth`. -/
theorem hasNoTriangles_iff_eight_le_egirth {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring Bool) (hg : 6 ≤ G.egirth) :
    Configuration.HasNoTriangles (BipPoint col) (BipLine col) ↔ 8 ≤ G.egirth := by
  have hpl : Configuration.PartialLinear (BipPoint col) (BipLine col) :=
    partialLinear_of_six_le_egirth col hg
  rw [hasNoTriangles_iff_eight_le_egirth_leviGraph, (leviGraphBipIso col).egirth_eq]

/-- `(BipPoint col, BipLine col)` is partial linear and triangle-free if and only if
`8 ≤ G.egirth`. -/
theorem partialLinear_and_hasNoTriangles_iff_eight_le_egirth {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring Bool) :
    (Configuration.PartialLinear (BipPoint col) (BipLine col) ∧
      Configuration.HasNoTriangles (BipPoint col) (BipLine col)) ↔ 8 ≤ G.egirth := by
  constructor
  · rintro ⟨_, hnt⟩
    rw [← (leviGraphBipIso col).egirth_eq]
    exact hasNoTriangles_iff_eight_le_egirth_leviGraph.mp hnt
  · intro hg8
    have hg6 : 6 ≤ G.egirth := le_trans (by decide) hg8
    exact ⟨partialLinear_of_six_le_egirth col hg6,
      (hasNoTriangles_iff_eight_le_egirth col hg6).mpr hg8⟩

/-- If `G` is a connected cubic bipartite graph of girth at least `8`, then `(BipPoint col,
BipLine col)` is a connected symmetric configuration of block size `3` with no triangles. -/
theorem isConnectedSymmetricConfig_of_bipartite_eight_le_egirth {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (col : G.Coloring Bool) (hreg : G.IsRegularOfDegree 3)
    (hconn : G.Connected) (hg8 : 8 ≤ G.egirth) :
    IsConnectedSymmetricConfig (BipPoint col) (BipLine col) ∧
      Configuration.HasNoTriangles (BipPoint col) (BipLine col) := by
  have hg6 : 6 ≤ G.egirth := le_trans (by decide) hg8
  exact ⟨⟨partialLinear_of_six_le_egirth col hg6,
    isSymmetricConfig_of_isRegularOfDegree_three col hreg,
    (leviGraphBipIso col).connected_iff.mpr hconn⟩,
    (hasNoTriangles_iff_eight_le_egirth col hg6).mpr hg8⟩

end BipartiteConfigurationBridge

/-! ### Bounded Boolean quantifier helpers -/

section BoolSearchHelpers

private def anyNatB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, P => P n || anyNatB n P

private lemma anyNatB_eq_true :
    ∀ (n : ℕ) (P : ℕ → Bool), anyNatB n P = true ↔ ∃ k, k < n ∧ P k = true
  | 0, P => by simp [anyNatB]
  | n + 1, P => by
    simp only [anyNatB, Bool.or_eq_true, anyNatB_eq_true n P]
    constructor
    · rintro (h | ⟨k, hk, hPk⟩)
      · exact ⟨n, Nat.lt_succ_self n, h⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, hPk⟩
    · rintro ⟨k, hk, hPk⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inr ⟨k, hlt, hPk⟩
      · exact Or.inl hPk

private lemma allNatB_eq_true {n : ℕ} {P : ℕ → Bool}
    (h : anyNatB n (fun k ↦ !(P k)) = false) {k : ℕ} (hk : k < n) : P k = true := by
  by_contra hne
  have hnot : !(P k) = true := by cases hpk : P k <;> simp_all
  exact Bool.false_ne_true (h.symm.trans ((anyNatB_eq_true n (fun k ↦ !(P k))).mpr ⟨k, hk, hnot⟩))

end BoolSearchHelpers

/-! ### Symplectic `W(2)` (`15_3`) witness -/

section SymplecticTwoWitness

private def w2LineEquiv : Configuration.SymplecticTwoLine ≃ Fin 15 :=
  ⟨fun l ↦ l.idx, fun i ↦ ⟨i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instFintypeSymplecticTwoLineLocal : Fintype Configuration.SymplecticTwoLine :=
  Fintype.ofEquiv (Fin 15) w2LineEquiv.symm

private def w2LeviBool : SimpleGraph (Fin 15 ⊕ Fin 15) where
  Adj
    | Sum.inl p, Sum.inr l => Configuration.symplecticTwoInc p l = true
    | Sum.inr l, Sum.inl p => Configuration.symplecticTwoInc p l = true
    | _, _ => False
  symm := ⟨fun u v ↦ by rcases u with p | l <;> rcases v with q | m <;> simp⟩
  loopless := ⟨fun u ↦ by rcases u with p | l <;> simp⟩

private def w2LeviIso :
    Configuration.leviGraph Configuration.SymplecticTwoPoint Configuration.SymplecticTwoLine ≃g
      w2LeviBool where
  toFun := Sum.map id w2LineEquiv
  invFun := Sum.map id w2LineEquiv.symm
  left_inv u := by rcases u with p | ⟨l⟩ <;> rfl
  right_inv u := by rcases u with p | l <;> rfl
  map_rel_iff' {u v} := by
    rcases u with p | ⟨l⟩ <;> rcases v with q | ⟨m⟩ <;> simp [w2LeviBool] <;> rfl

private def w2TenCycleBool : Fin 10 → Fin 15 ⊕ Fin 15 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inl 4, Sum.inr 12, Sum.inl 10,
    Sum.inr 5, Sum.inl 2, Sum.inr 14, Sum.inl 11, Sum.inr 4]

private lemma w2TenCycleBool_inj : Function.Injective w2TenCycleBool := by decide

private def w2AdjB : Fin 15 ⊕ Fin 15 → Fin 15 ⊕ Fin 15 → Bool
  | Sum.inl p, Sum.inr l => Configuration.symplecticTwoInc p l
  | Sum.inr l, Sum.inl p => Configuration.symplecticTwoInc p l
  | _, _ => false

private lemma w2AdjB_eq_true {u v : Fin 15 ⊕ Fin 15} :
    w2AdjB u v = true → w2LeviBool.Adj u v := by
  rcases u with p | l <;> rcases v with q | m <;> simp [w2AdjB, w2LeviBool]

private lemma w2TenCycleBool_adj_b :
    ∀ i : Fin 10, w2AdjB (w2TenCycleBool i) (w2TenCycleBool (i + 1)) = true := by decide

private def w2Path2 (u v : Fin 15 ⊕ Fin 15) : Bool :=
  anyNatB 15 (fun x ↦ w2AdjB u (Sum.inl (Fin.ofNat 15 x)) &&
      w2AdjB (Sum.inl (Fin.ofNat 15 x)) v) ||
    anyNatB 15 (fun y ↦ w2AdjB u (Sum.inr (Fin.ofNat 15 y)) && w2AdjB (Sum.inr (Fin.ofNat 15 y)) v)

private lemma w2Path2_reachable {u v : Fin 15 ⊕ Fin 15} (h : w2Path2 u v = true) :
    w2LeviBool.Reachable u v := by
  simp only [w2Path2, Bool.or_eq_true, anyNatB_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨x, _, h1, h2⟩ | ⟨y, _, h1, h2⟩
  · exact (SimpleGraph.Adj.reachable (w2AdjB_eq_true h1)).trans
      (SimpleGraph.Adj.reachable (w2AdjB_eq_true h2))
  · exact (SimpleGraph.Adj.reachable (w2AdjB_eq_true h1)).trans
      (SimpleGraph.Adj.reachable (w2AdjB_eq_true h2))

private def w2Path4 (u v : Fin 15 ⊕ Fin 15) : Bool :=
  w2AdjB u v || w2Path2 u v ||
    anyNatB 15 (fun x ↦ w2Path2 u (Sum.inl (Fin.ofNat 15 x)) &&
      (w2AdjB (Sum.inl (Fin.ofNat 15 x)) v || w2Path2 (Sum.inl (Fin.ofNat 15 x)) v))

private lemma w2Path4_reachable {u v : Fin 15 ⊕ Fin 15} (h : w2Path4 u v = true) :
    w2LeviBool.Reachable u v := by
  simp only [w2Path4, Bool.or_eq_true, anyNatB_eq_true, Bool.and_eq_true] at h
  rcases h with (h1 | h2) | ⟨x, _, hx1, hx2 | hx2⟩
  · exact SimpleGraph.Adj.reachable (w2AdjB_eq_true h1)
  · exact w2Path2_reachable h2
  · exact (w2Path2_reachable hx1).trans (SimpleGraph.Adj.reachable (w2AdjB_eq_true hx2))
  · exact (w2Path2_reachable hx1).trans (w2Path2_reachable hx2)

private lemma w2Reach4_all :
    (anyNatB 15 (fun p ↦ !(w2Path4 (Sum.inl 0) (Sum.inl (Fin.ofNat 15 p)))) == false &&
      anyNatB 15 (fun l ↦ !(w2Path4 (Sum.inl 0) (Sum.inr (Fin.ofNat 15 l)))) == false) = true := by
  decide

/-- The symplectic generalized quadrangle `W(2)` furnishes a connected, triangle-free
`3`-symmetric configuration on `15` points whose Levi graph contains a `10`-cycle. -/
theorem exists_connected_triangleFree_fifteen_symplectic :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      Configuration.PartialLinear P L ∧
      Configuration.IsSymmetricConfig P L 3 ∧
      Fintype.card P = 15 ∧
      Fintype.card L = 15 ∧
      (Configuration.leviGraph P L).Connected ∧
      Configuration.HasNoTriangles P L ∧
      HasTenCycle (Configuration.leviGraph P L) := by
  classical
  have hsymm : Configuration.IsSymmetricConfig Configuration.SymplecticTwoPoint
      Configuration.SymplecticTwoLine 3 := by
    rw [Configuration.isSymmetricConfig_iff]
    refine ⟨⟨fun _ ↦ inferInstance, fun p ↦ ?_⟩, ⟨fun _ ↦ inferInstance, fun l ↦ ?_⟩⟩
    · have hcard : ((Finset.univ : Finset (Fin 15)).filter
          (Configuration.symplecticTwoInc p ·)).card = 3 := by revert p; decide
      rw [Configuration.lineCount, Nat.card_eq_fintype_card, ← hcard, ← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun ⟨l, hl⟩ ↦ ⟨l.idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩,
          fun ⟨i, hi⟩ ↦ ⟨⟨i⟩, (Finset.mem_filter.mp hi).2⟩,
          fun ⟨⟨_⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    · rcases l with ⟨i⟩
      have hcard : ((Finset.univ : Finset (Fin 15)).filter
          (Configuration.symplecticTwoInc · i)).card = 3 := by revert i; decide
      rw [Configuration.pointCount, Nat.card_eq_fintype_card, ← hcard, ← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩,
          fun ⟨p, hp⟩ ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩,
          fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hconn : (Configuration.leviGraph Configuration.SymplecticTwoPoint
      Configuration.SymplecticTwoLine).Connected := by
    rw [w2LeviIso.connected_iff]
    have hall := w2Reach4_all
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    have hr0 : ∀ u, w2LeviBool.Reachable (Sum.inl 0) u := by
      rintro (⟨p, hp⟩ | ⟨l, hl⟩)
      · have hp' : Fin.ofNat 15 p = ⟨p, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
        exact hp' ▸ w2Path4_reachable (allNatB_eq_true hall.1 hp)
      · have hl' : Fin.ofNat 15 l = ⟨l, hl⟩ := Fin.ext (Nat.mod_eq_of_lt hl)
        exact hl' ▸ w2Path4_reachable (allNatB_eq_true hall.2 hl)
    exact ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩
  have hnt : Configuration.HasNoTriangles Configuration.SymplecticTwoPoint
      Configuration.SymplecticTwoLine :=
    Configuration.IsGeneralizedQuadrangle.hasNoTriangles
  have hten : HasTenCycle (Configuration.leviGraph Configuration.SymplecticTwoPoint
      Configuration.SymplecticTwoLine) :=
    (Iso.hasTenCycle_iff w2LeviIso).mpr
      ⟨w2TenCycleBool, w2TenCycleBool_inj, fun i ↦ w2AdjB_eq_true (w2TenCycleBool_adj_b i)⟩
  exact ⟨Configuration.SymplecticTwoPoint, Configuration.SymplecticTwoLine,
    inferInstance, inferInstance, inferInstance, inferInstance, hsymm,
    Fintype.card_fin 15, Fintype.card_congr w2LineEquiv, hconn, hnt, hten⟩

end SymplecticTwoWitness

/-! ### Explicit Cremona–Richmond configuration $15_3$ on a `6`-element set -/

section CremonaRichmond

/-- Points of the Cremona–Richmond configuration $15_3$: unordered pairs (`2`-element subsets) of
the `6`-element set `Fin 6`. -/
abbrev CremonaRichmondPoint : Type :=
  {s : Finset (Fin 6) // s.card = 2}

/-- Predicate characterizing partitions of `Fin 6` into `3` pairwise-disjoint `2`-element subsets
(syntheme / 1-factor of $K_6$). -/
@[expose] def IsSyntheme (P : Finset (Finset (Fin 6))) : Prop :=
  P.card = 3 ∧ (∀ s ∈ P, s.card = 2) ∧ (P : Set (Finset (Fin 6))).PairwiseDisjoint id

/-- Definitional unfolding of `IsSyntheme`. -/
lemma isSyntheme_def (P : Finset (Finset (Fin 6))) :
    IsSyntheme P =
      (P.card = 3 ∧ (∀ s ∈ P, s.card = 2) ∧ (P : Set (Finset (Fin 6))).PairwiseDisjoint id) := rfl

/-- Explicit characterization of `IsSyntheme`. -/
@[simp, grind =] lemma isSyntheme_iff {P : Finset (Finset (Fin 6))} :
    IsSyntheme P ↔
      P.card = 3 ∧ (∀ s ∈ P, s.card = 2) ∧ (P : Set (Finset (Fin 6))).PairwiseDisjoint id :=
  Iff.rfl

/-- Decidability of `IsSyntheme`. -/
instance instDecidablePredIsSyntheme : DecidablePred IsSyntheme :=
  fun P ↦ decidable_of_iff
    (P.card = 3 ∧ (∀ s ∈ P, s.card = 2) ∧ ∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t)
    (by
      rw [isSyntheme_iff]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      simp [Set.PairwiseDisjoint, Set.Pairwise, Finset.disjoint_iff_inter_eq_empty])

/-- Lines of the Cremona–Richmond configuration $15_3$: partitions of `Fin 6` into three pairwise
disjoint `2`-element subsets. -/
abbrev CremonaRichmondLine : Type :=
  {P : Finset (Finset (Fin 6)) // IsSyntheme P}

/-- Natural point-line incidence on `(CremonaRichmondPoint, CremonaRichmondLine)`: a `2`-element
subset `p` lies on a partition `l` iff `p.1 ∈ l.1`. -/
instance instMembershipCremonaRichmond :
    Membership CremonaRichmondPoint CremonaRichmondLine :=
  ⟨fun l p ↦ p.1 ∈ l.1⟩

/-- Incidence characterization in the Cremona–Richmond configuration. -/
@[simp, grind =] lemma cremonaRichmond_mem_iff {p : CremonaRichmondPoint}
    {l : CremonaRichmondLine} : p ∈ l ↔ p.1 ∈ l.1 := Iff.rfl

/-- Decidable incidence on `(CremonaRichmondPoint, CremonaRichmondLine)`. -/
instance instDecidableMemCremonaRichmond (p : CremonaRichmondPoint) (l : CremonaRichmondLine) :
    Decidable (p ∈ l) :=
  inferInstanceAs <| Decidable (p.1 ∈ l.1)

/-- Cardinality of `CremonaRichmondPoint` is `15` (`6.choose 2 = 15`). -/
theorem card_cremonaRichmondPoint : Fintype.card CremonaRichmondPoint = 15 := by
  have heq : Fintype.card CremonaRichmondPoint =
      ((Finset.univ : Finset (Fin 6)).powersetCard 2).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      ⟨fun p ↦ ⟨p.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, p.2⟩⟩,
       fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

private def crPair (a b : Fin 6) : Finset (Fin 6) := {a, b}

private def crPointTable : Fin 15 → Finset (Fin 6) :=
  ![crPair 0 1, crPair 0 2, crPair 0 3, crPair 0 4, crPair 0 5,
    crPair 1 2, crPair 1 3, crPair 1 4, crPair 1 5,
    crPair 2 3, crPair 2 4, crPair 2 5,
    crPair 3 4, crPair 3 5,
    crPair 4 5]

private lemma crPointTable_card : ∀ i : Fin 15, (crPointTable i).card = 2 := by decide

private lemma crPointTable_inj : Function.Injective crPointTable := by decide

/-- Explicit enumeration equivalence `Fin 15 ≃ CremonaRichmondPoint`. -/
noncomputable def cremonaRichmondPointEquiv : Fin 15 ≃ CremonaRichmondPoint :=
  Equiv.ofBijective (fun i ↦ ⟨crPointTable i, crPointTable_card i⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ crPointTable_inj (Subtype.ext_iff.mp h),
       (Fintype.card_fin 15).trans card_cremonaRichmondPoint.symm⟩

private def crTriple (p₁ p₂ p₃ : Finset (Fin 6)) : Finset (Finset (Fin 6)) := {p₁, p₂, p₃}

private lemma isSyntheme_crTriple {a₁ b₁ a₂ b₂ a₃ b₃ : Fin 6}
    (h12 : a₁ ≠ b₁) (h34 : a₂ ≠ b₂) (h56 : a₃ ≠ b₃)
    (hd12 : Disjoint (crPair a₁ b₁) (crPair a₂ b₂))
    (hd23 : Disjoint (crPair a₂ b₂) (crPair a₃ b₃))
    (hd31 : Disjoint (crPair a₃ b₃) (crPair a₁ b₁)) :
    IsSyntheme (crTriple (crPair a₁ b₁) (crPair a₂ b₂) (crPair a₃ b₃)) := by
  have hne12 : crPair a₁ b₁ ≠ crPair a₂ b₂ := fun h ↦
    Finset.disjoint_left.mp hd12 (Finset.mem_insert_self a₁ {b₁})
      (h ▸ Finset.mem_insert_self a₁ {b₁})
  have hne23 : crPair a₂ b₂ ≠ crPair a₃ b₃ := fun h ↦
    Finset.disjoint_left.mp hd23 (Finset.mem_insert_self a₂ {b₂})
      (h ▸ Finset.mem_insert_self a₂ {b₂})
  have hne31 : crPair a₁ b₁ ≠ crPair a₃ b₃ := fun h ↦
    Finset.disjoint_left.mp hd31.symm (Finset.mem_insert_self a₁ {b₁})
      (h ▸ Finset.mem_insert_self a₁ {b₁})
  refine ⟨?_, ?_, ?_⟩
  · dsimp [crTriple]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne12, hne31⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact Finset.card_pair h12
    · rcases Finset.mem_insert.mp hs with rfl | hs
      · exact Finset.card_pair h34
      · rw [Finset.mem_singleton.mp hs]; exact Finset.card_pair h56
  · intro x hx y hy hxy
    simp only [crTriple, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hd12
    · exact hd31.symm
    · exact hd12.symm
    · exact absurd rfl hxy
    · exact hd23
    · exact hd31
    · exact hd23.symm
    · exact absurd rfl hxy

private def crLineIdx : Fin 15 → Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 :=
  ![(0, 1, 2, 3, 4, 5),
    (0, 1, 2, 4, 3, 5),
    (0, 1, 2, 5, 3, 4),
    (0, 2, 1, 3, 4, 5),
    (0, 2, 1, 4, 3, 5),
    (0, 2, 1, 5, 3, 4),
    (0, 3, 1, 2, 4, 5),
    (0, 3, 1, 4, 2, 5),
    (0, 3, 1, 5, 2, 4),
    (0, 4, 1, 2, 3, 5),
    (0, 4, 1, 3, 2, 5),
    (0, 4, 1, 5, 2, 3),
    (0, 5, 1, 2, 3, 4),
    (0, 5, 1, 3, 2, 4),
    (0, 5, 1, 4, 2, 3)]

private def crLineTable (j : Fin 15) : Finset (Finset (Fin 6)) :=
  let (a₁, b₁, a₂, b₂, a₃, b₃) := crLineIdx j
  crTriple (crPair a₁ b₁) (crPair a₂ b₂) (crPair a₃ b₃)

private lemma crLineIdx_valid : ∀ j : Fin 15,
    let (a₁, b₁, a₂, b₂, a₃, b₃) := crLineIdx j
    a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₃ ≠ b₃ ∧
      Disjoint (crPair a₁ b₁) (crPair a₂ b₂) ∧
      Disjoint (crPair a₂ b₂) (crPair a₃ b₃) ∧
      Disjoint (crPair a₃ b₃) (crPair a₁ b₁) := by decide

private lemma crLineTable_isSyntheme (j : Fin 15) : IsSyntheme (crLineTable j) := by
  obtain ⟨h1, h2, h3, hd12, hd23, hd31⟩ := crLineIdx_valid j
  exact isSyntheme_crTriple h1 h2 h3 hd12 hd23 hd31

private lemma crLineTable_inj : Function.Injective crLineTable := by decide

private lemma syntheme_biUnion_eq_univ {P : Finset (Finset (Fin 6))} (hP : IsSyntheme P) :
    P.biUnion id = Finset.univ := by
  have hcard : (P.biUnion id).card = 6 := by
    rw [Finset.card_biUnion hP.2.2,
      show ∑ s ∈ P, (id s).card = ∑ _s ∈ P, 2 from Finset.sum_congr rfl fun s hs ↦ hP.2.1 s hs,
      Finset.sum_const, hP.1, smul_eq_mul]
  exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hcard])

private lemma syntheme_eq_of_two_mem {P Q : Finset (Finset (Fin 6))}
    (hP : IsSyntheme P) (hQ : IsSyntheme Q) {s₁ s₂ : Finset (Fin 6)}
    (hne : s₁ ≠ s₂) (h1P : s₁ ∈ P) (h2P : s₂ ∈ P) (h1Q : s₁ ∈ Q) (h2Q : s₂ ∈ Q) :
    P = Q := by
  have hsub : ∀ {A B : Finset (Finset (Fin 6))}, IsSyntheme A → IsSyntheme B →
      s₁ ∈ A → s₂ ∈ A → s₁ ∈ B → s₂ ∈ B → A ⊆ B := by
    intro A B hA hB hs1A hs2A hs1B hs2B s₃ hs3A
    by_cases h31 : s₃ = s₁
    · exact h31 ▸ hs1B
    · by_cases h32 : s₃ = s₂
      · exact h32 ▸ hs2B
      · have hA_eq : A = {s₁, s₂, s₃} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hs1A
            · rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hs2A
              · exact (Finset.mem_singleton.mp hx) ▸ hs3A
          · rw [hA.1, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm h32)]
            rw [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne, Ne.symm h31⟩
        obtain ⟨t₃, ht3B, ht31, ht32⟩ : ∃ t₃ ∈ B, t₃ ≠ s₁ ∧ t₃ ≠ s₂ := by
          have hcard2 : ({s₁, s₂} : Finset (Finset (Fin 6))).card < B.card := by
            rw [Finset.card_pair hne, hB.1]; decide
          obtain ⟨t₃, ht3B, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact ⟨t₃, ht3B, hnot.1, hnot.2⟩
        have hB_eq : B = {s₁, s₂, t₃} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hs1B
            · rcases Finset.mem_insert.mp hx with rfl | hx
              · exact hs2B
              · exact (Finset.mem_singleton.mp hx) ▸ ht3B
          · rw [hB.1, Finset.card_insert_of_notMem, Finset.card_pair ht32.symm]
            rw [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hne, ht31.symm⟩
        have hs3_eq : s₃ = Finset.univ \ (s₁ ∪ s₂) := by
          ext x
          have hu : x ∈ A.biUnion id := by
            rw [syntheme_biUnion_eq_univ hA]; exact Finset.mem_univ x
          rw [hA_eq] at hu
          rw [Finset.mem_sdiff, Finset.mem_union, not_or]
          refine ⟨fun hx3 ↦ ⟨Finset.mem_univ x,
            fun hx1 ↦ Finset.disjoint_left.mp (hA.2.2 hs3A hs1A h31) hx3 hx1,
            fun hx2 ↦ Finset.disjoint_left.mp (hA.2.2 hs3A hs2A h32) hx3 hx2⟩, ?_⟩
          rintro ⟨_, hn1, hn2⟩
          obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hu
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact absurd hxt hn1
          · rcases Finset.mem_insert.mp ht with rfl | ht
            · exact absurd hxt hn2
            · rwa [Finset.mem_singleton.mp ht] at hxt
        have ht3_eq : t₃ = Finset.univ \ (s₁ ∪ s₂) := by
          ext x
          have hu : x ∈ B.biUnion id := by
            rw [syntheme_biUnion_eq_univ hB]; exact Finset.mem_univ x
          rw [hB_eq] at hu
          rw [Finset.mem_sdiff, Finset.mem_union, not_or]
          refine ⟨fun hx3 ↦ ⟨Finset.mem_univ x,
            fun hx1 ↦ Finset.disjoint_left.mp (hB.2.2 ht3B hs1B ht31) hx3 hx1,
            fun hx2 ↦ Finset.disjoint_left.mp (hB.2.2 ht3B hs2B ht32) hx3 hx2⟩, ?_⟩
          rintro ⟨_, hn1, hn2⟩
          obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hu
          rcases Finset.mem_insert.mp ht with rfl | ht
          · exact absurd hxt hn1
          · rcases Finset.mem_insert.mp ht with rfl | ht
            · exact absurd hxt hn2
            · rwa [Finset.mem_singleton.mp ht] at hxt
        exact (hs3_eq.trans ht3_eq.symm) ▸ ht3B
  exact Finset.Subset.antisymm (hsub hP hQ h1P h2P h1Q h2Q) (hsub hQ hP h1Q h2Q h1P h2P)

/-- The Cremona–Richmond configuration is partial linear: two distinct pairs in `Fin 6` lie in at
most one partition (`syntheme_eq_of_two_mem`). -/
instance instPartialLinearCremonaRichmond :
    Configuration.PartialLinear CremonaRichmondPoint CremonaRichmondLine where
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    by_cases hp : p₁ = p₂
    · exact Or.inl hp
    · exact Or.inr (Subtype.ext (syntheme_eq_of_two_mem l₁.2 l₂.2
        (fun h ↦ hp (Subtype.ext h)) h₁₁ h₂₁ h₁₂ h₂₂))

private lemma exists_crLineTable_eq (P : Finset (Finset (Fin 6))) (hP : IsSyntheme P) :
    ∃ j : Fin 15, crLineTable j = P := by
  have hu0 : (0 : Fin 6) ∈ P.biUnion id := by
    rw [syntheme_biUnion_eq_univ hP]; exact Finset.mem_univ 0
  obtain ⟨s₁, hs₁P, h0s₁⟩ := Finset.mem_biUnion.mp hu0
  obtain ⟨x, y, hxy, hs₁_eq⟩ := Finset.card_eq_two.mp (hP.2.1 s₁ hs₁P)
  have hb : ∃ b : Fin 6, b ≠ 0 ∧ s₁ = crPair 0 b := by
    have h0xy : (0 : Fin 6) ∈ ({x, y} : Finset (Fin 6)) := hs₁_eq ▸ h0s₁
    rcases Finset.mem_insert.mp h0xy with rfl | h0y
    · exact ⟨y, hxy.symm, hs₁_eq⟩
    · obtain rfl : 0 = y := Finset.mem_singleton.mp h0y
      exact ⟨x, hxy, hs₁_eq.trans (Finset.pair_comm x 0)⟩
  obtain ⟨b, hb0, rfl⟩ := hb
  have hmin : ∃ c : Fin 6, c ≠ 0 ∧ c ≠ b ∧ c ∈ P.biUnion id := by
    have hcard : ({0, b} : Finset (Fin 6)).card < (P.biUnion id).card := by
      rw [Finset.card_pair hb0.symm, syntheme_biUnion_eq_univ hP]; decide
    obtain ⟨c, hc, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨c, hnot.1, hnot.2, hc⟩
  obtain ⟨c, hc0, hcb, hcU⟩ := hmin
  obtain ⟨s₂, hs₂P, hcs₂⟩ := Finset.mem_biUnion.mp hcU
  have hs₂_ne : s₂ ≠ crPair 0 b := by
    rintro rfl
    have hc_mem : c ∈ ({0, b} : Finset (Fin 6)) := hcs₂
    rcases Finset.mem_insert.mp hc_mem with rfl | hcb'
    · exact hc0 rfl
    · exact hcb (Finset.mem_singleton.mp hcb')
  have hdisj₁₂ := Finset.disjoint_left.mp (hP.2.2 hs₂P hs₁P hs₂_ne)
  obtain ⟨u, v, huv, hs₂_eq⟩ := Finset.card_eq_two.mp (hP.2.1 s₂ hs₂P)
  have hd : ∃ d : Fin 6, d ≠ 0 ∧ d ≠ b ∧ d ≠ c ∧ s₂ = crPair c d := by
    have hcuv : c ∈ ({u, v} : Finset (Fin 6)) := hs₂_eq ▸ hcs₂
    rcases Finset.mem_insert.mp hcuv with rfl | hcv
    · have hv_mem : v ∈ s₂ := hs₂_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      refine ⟨v, ?_, ?_, huv.symm, hs₂_eq⟩
      · rintro rfl; exact hdisj₁₂ hv_mem (Finset.mem_insert_self 0 {b})
      · intro hvb; subst v
        exact hdisj₁₂ hv_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    · obtain rfl : c = v := Finset.mem_singleton.mp hcv
      have hu_mem : u ∈ s₂ := hs₂_eq ▸ Finset.mem_insert_self u {c}
      refine ⟨u, ?_, ?_, huv, hs₂_eq.trans (Finset.pair_comm u c)⟩
      · rintro rfl; exact hdisj₁₂ hu_mem (Finset.mem_insert_self 0 {b})
      · intro hub; subst u
        exact hdisj₁₂ hu_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  obtain ⟨d, hd0, hdb, hdc, rfl⟩ := hd
  have htable : ∀ b c d : Fin 6, b ≠ 0 → c ≠ 0 → c ≠ b → d ≠ 0 → d ≠ b → d ≠ c →
      ∃ j : Fin 15, crPair 0 b ∈ crLineTable j ∧ crPair c d ∈ crLineTable j := by decide
  obtain ⟨j, hj1, hj2⟩ := htable b c d hb0 hc0 hcb hd0 hdb hdc
  exact ⟨j, syntheme_eq_of_two_mem (crLineTable_isSyntheme j) hP hs₂_ne.symm
    hj1 hj2 hs₁P hs₂P⟩

/-- Explicit enumeration equivalence `Fin 15 ≃ CremonaRichmondLine`. -/
noncomputable def cremonaRichmondLineEquiv : Fin 15 ≃ CremonaRichmondLine :=
  Equiv.ofBijective (fun j ↦ ⟨crLineTable j, crLineTable_isSyntheme j⟩)
    ⟨fun _ _ h ↦ crLineTable_inj (Subtype.ext_iff.mp h),
     fun ⟨P, hP⟩ ↦ let ⟨j, hj⟩ := exists_crLineTable_eq P hP; ⟨j, Subtype.ext hj⟩⟩

private lemma cremonaRichmondPointEquiv_val (i : Fin 15) :
    (cremonaRichmondPointEquiv i).1 = crPointTable i := rfl

private lemma cremonaRichmondLineEquiv_val (j : Fin 15) :
    (cremonaRichmondLineEquiv j).1 = crLineTable j := rfl

/-- Cardinality of `CremonaRichmondLine` is `15`. -/
theorem card_cremonaRichmondLine : Fintype.card CremonaRichmondLine = 15 :=
  Fintype.card_congr cremonaRichmondLineEquiv.symm |>.trans (Fintype.card_fin 15)

private def crIncB (i j : Fin 15) : Bool :=
  decide (crPointTable i ∈ crLineTable j)

private def crLeviBool : SimpleGraph (Fin 15 ⊕ Fin 15) where
  Adj
    | Sum.inl i, Sum.inr j => crIncB i j = true
    | Sum.inr j, Sum.inl i => crIncB i j = true
    | _, _ => False
  symm := ⟨fun u v ↦ by rcases u with _ | _ <;> rcases v with _ | _ <;> simp⟩
  loopless := ⟨fun u ↦ by rcases u with _ | _ <;> simp⟩

private noncomputable def crLeviIso :
    crLeviBool ≃g Configuration.leviGraph CremonaRichmondPoint CremonaRichmondLine where
  toFun := Sum.map cremonaRichmondPointEquiv cremonaRichmondLineEquiv
  invFun := Sum.map cremonaRichmondPointEquiv.symm cremonaRichmondLineEquiv.symm
  left_inv u := by rcases u with _ | _ <;> simp
  right_inv u := by rcases u with _ | _ <;> simp
  map_rel_iff' {u v} := by
    rcases u with i | j <;> rcases v with i' | j'
    · simp [crLeviBool]
    · simp [crLeviBool, crIncB, cremonaRichmondPointEquiv_val, cremonaRichmondLineEquiv_val]
    · simp [crLeviBool, crIncB, cremonaRichmondPointEquiv_val, cremonaRichmondLineEquiv_val]
    · simp [crLeviBool]

/-- The Cremona–Richmond configuration on `Fin 6` is a `3`-symmetric configuration (`15_3`). -/
instance instIsSymmetricConfigCremonaRichmond :
    Configuration.IsSymmetricConfig CremonaRichmondPoint CremonaRichmondLine 3 := by
  classical
  rw [Configuration.isSymmetricConfig_iff]
  refine ⟨⟨fun _ ↦ inferInstance, fun p ↦ ?_⟩, ⟨fun _ ↦ inferInstance, fun l ↦ ?_⟩⟩
  · obtain ⟨i, rfl⟩ := cremonaRichmondPointEquiv.surjective p
    have hcard : ((Finset.univ : Finset (Fin 15)).filter (crIncB i ·)).card = 3 := by
      revert i; decide
    rw [Configuration.lineCount, Nat.card_eq_fintype_card, ← hcard, ← Fintype.card_coe]
    refine Fintype.card_congr
      ⟨fun ⟨l, hl⟩ ↦ ⟨cremonaRichmondLineEquiv.symm l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        decide_eq_true_eq.mpr <| by
          rw [← cremonaRichmondLineEquiv_val, cremonaRichmondLineEquiv.apply_symm_apply]
          exact hl⟩⟩,
       fun ⟨j, hj⟩ ↦ ⟨cremonaRichmondLineEquiv j, by
        have hj' := (Finset.mem_filter.mp hj).2
        simpa [crIncB, cremonaRichmondPointEquiv_val, cremonaRichmondLineEquiv_val] using hj'⟩,
       fun ⟨l, _⟩ ↦ Subtype.ext (cremonaRichmondLineEquiv.apply_symm_apply l),
       fun ⟨j, _⟩ ↦ Subtype.ext (cremonaRichmondLineEquiv.symm_apply_apply j)⟩
  · obtain ⟨j, rfl⟩ := cremonaRichmondLineEquiv.surjective l
    have hcard : ((Finset.univ : Finset (Fin 15)).filter (crIncB · j)).card = 3 := by
      revert j; decide
    rw [Configuration.pointCount, Nat.card_eq_fintype_card, ← hcard, ← Fintype.card_coe]
    refine Fintype.card_congr
      ⟨fun ⟨p, hp⟩ ↦ ⟨cremonaRichmondPointEquiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        decide_eq_true_eq.mpr <| by
          rw [← cremonaRichmondPointEquiv_val, cremonaRichmondPointEquiv.apply_symm_apply]
          exact hp⟩⟩,
       fun ⟨i, hi⟩ ↦ ⟨cremonaRichmondPointEquiv i, by
        have hi' := (Finset.mem_filter.mp hi).2
        simpa [crIncB, cremonaRichmondPointEquiv_val, cremonaRichmondLineEquiv_val] using hi'⟩,
       fun ⟨p, _⟩ ↦ Subtype.ext (cremonaRichmondPointEquiv.apply_symm_apply p),
       fun ⟨i, _⟩ ↦ Subtype.ext (cremonaRichmondPointEquiv.symm_apply_apply i)⟩

private def crAdjB : Fin 15 ⊕ Fin 15 → Fin 15 ⊕ Fin 15 → Bool
  | Sum.inl i, Sum.inr j => crIncB i j
  | Sum.inr j, Sum.inl i => crIncB i j
  | _, _ => false

private lemma crAdjB_eq_true {u v : Fin 15 ⊕ Fin 15} :
    crAdjB u v = true → crLeviBool.Adj u v := by
  rcases u with _ | _ <;> rcases v with _ | _ <;> simp [crAdjB, crLeviBool]

private def crPath2 (u v : Fin 15 ⊕ Fin 15) : Bool :=
  anyNatB 15 (fun x ↦ crAdjB u (Sum.inl (Fin.ofNat 15 x)) &&
      crAdjB (Sum.inl (Fin.ofNat 15 x)) v) ||
    anyNatB 15 (fun y ↦ crAdjB u (Sum.inr (Fin.ofNat 15 y)) &&
      crAdjB (Sum.inr (Fin.ofNat 15 y)) v)

private lemma crPath2_reachable {u v : Fin 15 ⊕ Fin 15} (h : crPath2 u v = true) :
    crLeviBool.Reachable u v := by
  simp only [crPath2, Bool.or_eq_true, anyNatB_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨x, _, h1, h2⟩ | ⟨y, _, h1, h2⟩
  · exact (SimpleGraph.Adj.reachable (crAdjB_eq_true h1)).trans
      (SimpleGraph.Adj.reachable (crAdjB_eq_true h2))
  · exact (SimpleGraph.Adj.reachable (crAdjB_eq_true h1)).trans
      (SimpleGraph.Adj.reachable (crAdjB_eq_true h2))

private def crPath4 (u v : Fin 15 ⊕ Fin 15) : Bool :=
  crAdjB u v || crPath2 u v ||
    anyNatB 15 (fun x ↦ crPath2 u (Sum.inl (Fin.ofNat 15 x)) &&
      (crAdjB (Sum.inl (Fin.ofNat 15 x)) v || crPath2 (Sum.inl (Fin.ofNat 15 x)) v))

private lemma crPath4_reachable {u v : Fin 15 ⊕ Fin 15} (h : crPath4 u v = true) :
    crLeviBool.Reachable u v := by
  simp only [crPath4, Bool.or_eq_true, anyNatB_eq_true, Bool.and_eq_true] at h
  rcases h with (h1 | h2) | ⟨x, _, hx1, hx2 | hx2⟩
  · exact SimpleGraph.Adj.reachable (crAdjB_eq_true h1)
  · exact crPath2_reachable h2
  · exact (crPath2_reachable hx1).trans (SimpleGraph.Adj.reachable (crAdjB_eq_true hx2))
  · exact (crPath2_reachable hx1).trans (crPath2_reachable hx2)

private lemma crReach4_all :
    (anyNatB 15 (fun p ↦ !(crPath4 (Sum.inl 0) (Sum.inl (Fin.ofNat 15 p)))) == false &&
      anyNatB 15 (fun l ↦ !(crPath4 (Sum.inl 0) (Sum.inr (Fin.ofNat 15 l)))) == false) = true := by
  decide

/-- The Cremona–Richmond configuration $15_3$ is connected (`IsConnectedSymmetricConfig`). -/
theorem isConnectedSymmetricConfig_cremonaRichmond :
    IsConnectedSymmetricConfig CremonaRichmondPoint CremonaRichmondLine := by
  refine ⟨inferInstance, inferInstance, crLeviIso.connected_iff.mp ?_⟩
  have hall := crReach4_all
  simp only [Bool.and_eq_true, beq_iff_eq] at hall
  have hr0 : ∀ u, crLeviBool.Reachable (Sum.inl 0) u := by
    rintro (⟨p, hp⟩ | ⟨l, hl⟩)
    · have hp' : Fin.ofNat 15 p = ⟨p, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      exact hp' ▸ crPath4_reachable (allNatB_eq_true hall.1 hp)
    · have hl' : Fin.ofNat 15 l = ⟨l, hl⟩ := Fin.ext (Nat.mod_eq_of_lt hl)
      exact hl' ▸ crPath4_reachable (allNatB_eq_true hall.2 hl)
  exact ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩

/-- Conceptual proof that the Cremona–Richmond configuration on `Fin 6` has no triangles: three
pairwise-disjoint `2`-element subsets `p₁, p₂, p₃` in a triangle of partitions would force
`l₁, l₂, l₃` to share `{p₁, p₂, p₃}`, whereas any overlap between `p₁, p₂, p₃` forces two of the
pairs to share an element and yet lie in a common partition of `Fin 6`. -/
theorem hasNoTriangles_cremonaRichmond :
    Configuration.HasNoTriangles CremonaRichmondPoint CremonaRichmondLine := by
  rw [Configuration.hasNoTriangles_iff]
  intro p₁ p₂ p₃ l₁ l₂ l₃ hp₁₂ hp₁₃ hp₂₃ hl₁₂ _ _ h₁₁ h₂₁ h₂₂ h₃₂ h₃₃ h₁₃
  have hd12 : Disjoint p₁.1 p₂.1 := l₁.2.2.2 h₁₁ h₂₁ (fun h ↦ hp₁₂ (Subtype.ext h))
  have hd23 : Disjoint p₂.1 p₃.1 := l₂.2.2.2 h₂₂ h₃₂ (fun h ↦ hp₂₃ (Subtype.ext h))
  have hd31 : Disjoint p₃.1 p₁.1 := l₃.2.2.2 h₃₃ h₁₃ (fun h ↦ hp₁₃.symm (Subtype.ext h))
  have hsynt : IsSyntheme {p₁.1, p₂.1, p₃.1} := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_pair (fun h ↦ hp₂₃ (Subtype.ext h))]
      rw [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hp₁₂ (Subtype.ext h), fun h ↦ hp₁₃ (Subtype.ext h)⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact p₁.2
      · rcases Finset.mem_insert.mp hs with rfl | hs
        · exact p₂.2
        · rw [Finset.mem_singleton.mp hs]; exact p₃.2
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hd12
      · exact hd31.symm
      · exact hd12.symm
      · exact absurd rfl hxy
      · exact hd23
      · exact hd31
      · exact hd23.symm
      · exact absurd rfl hxy
  have hl1_eq : l₁.1 = {p₁.1, p₂.1, p₃.1} :=
    syntheme_eq_of_two_mem l₁.2 hsynt (fun h ↦ hp₁₂ (Subtype.ext h)) h₁₁ h₂₁
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hl2_eq : l₂.1 = {p₁.1, p₂.1, p₃.1} :=
    syntheme_eq_of_two_mem l₂.2 hsynt (fun h ↦ hp₂₃ (Subtype.ext h)) h₂₂ h₃₂
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  exact hl₁₂ (Subtype.ext (hl1_eq.trans hl2_eq.symm))

private def crEightCycleBool : Fin 8 → Fin 15 ⊕ Fin 15 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inl 9, Sum.inr 11,
    Sum.inl 3, Sum.inr 9, Sum.inl 13, Sum.inr 1]

private lemma crEightCycleBool_inj : Function.Injective crEightCycleBool := by decide

private lemma crEightCycleBool_adj :
    ∀ k : Fin 8, crAdjB (crEightCycleBool k) (crEightCycleBool (k + 1)) = true := by decide

/-- The Levi incidence graph of the Cremona–Richmond configuration $15_3$ (Tutte's `8`-cage) has
extended girth equal to `8`. -/
theorem egirth_leviGraph_cremonaRichmond :
    (Configuration.leviGraph CremonaRichmondPoint CremonaRichmondLine).egirth = 8 := by
  refine le_antisymm ?_ (hasNoTriangles_iff_eight_le_egirth_leviGraph.mp
    hasNoTriangles_cremonaRichmond)
  rw [← crLeviIso.egirth_eq]
  have hadj : ∀ k : Fin 8, crLeviBool.Adj (crEightCycleBool k) (crEightCycleBool (k + 1)) :=
    fun k ↦ crAdjB_eq_true (crEightCycleBool_adj k)
  let w : crLeviBool.Walk (crEightCycleBool 0) (crEightCycleBool 0) :=
    .cons (hadj 0) (.cons (hadj 1) (.cons (hadj 2) (.cons (hadj 3)
      (.cons (hadj 4) (.cons (hadj 5) (.cons (hadj 6) (.cons (hadj 7) .nil)))))))
  have hw : w.IsCycle := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by
      have hinj := crEightCycleBool_inj
      have hne : ∀ i j : Fin 8, i ≠ j → crEightCycleBool i ≠ crEightCycleBool j :=
        fun _ _ h ↦ hinj.ne h
      simp [w, SimpleGraph.Walk.isPath_def,
        hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide), hne 1 5 (by decide),
        hne 1 6 (by decide), hne 1 7 (by decide), hne 1 0 (by decide),
        hne 2 3 (by decide), hne 2 4 (by decide), hne 2 5 (by decide),
        hne 2 6 (by decide), hne 2 7 (by decide), hne 2 0 (by decide),
        hne 3 4 (by decide), hne 3 5 (by decide), hne 3 6 (by decide),
        hne 3 7 (by decide), hne 3 0 (by decide),
        hne 4 5 (by decide), hne 4 6 (by decide), hne 4 7 (by decide), hne 4 0 (by decide),
        hne 5 6 (by decide), hne 5 7 (by decide), hne 5 0 (by decide),
        hne 6 7 (by decide), hne 6 0 (by decide), hne 7 0 (by decide)],
     by simp [w]⟩
  exact hw.egirth_le_length

private def crTenCycleBool : Fin 10 → Fin 15 ⊕ Fin 15 :=
  ![Sum.inl 0, Sum.inr 0, Sum.inl 9, Sum.inr 11, Sum.inl 3,
    Sum.inr 9, Sum.inl 5, Sum.inr 12, Sum.inl 12, Sum.inr 2]

private lemma crTenCycleBool_inj : Function.Injective crTenCycleBool := by decide

private lemma crTenCycleBool_adj :
    ∀ k : Fin 10, crAdjB (crTenCycleBool k) (crTenCycleBool (k + 1)) = true := by decide

/-- The Levi incidence graph of the Cremona–Richmond configuration $15_3$ contains an embedded
`10`-cycle. -/
theorem hasTenCycle_leviGraph_cremonaRichmond :
    HasTenCycle (Configuration.leviGraph CremonaRichmondPoint CremonaRichmondLine) :=
  (Iso.hasTenCycle_iff crLeviIso).mp
    ⟨crTenCycleBool, crTenCycleBool_inj, fun k ↦ crAdjB_eq_true (crTenCycleBool_adj k)⟩

/-- Summary existence theorem for `v = 15` via the Cremona–Richmond `6`-element construction. -/
theorem exists_connected_triangleFree_fifteen :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      Fintype.card P = 15 ∧
      Fintype.card L = 15 ∧
      IsConnectedSymmetricConfig P L ∧
      Configuration.HasNoTriangles P L ∧
      HasTenCycle (Configuration.leviGraph P L) :=
  ⟨CremonaRichmondPoint, CremonaRichmondLine, inferInstance, inferInstance, inferInstance,
    card_cremonaRichmondPoint, card_cremonaRichmondLine,
    isConnectedSymmetricConfig_cremonaRichmond, hasNoTriangles_cremonaRichmond,
    hasTenCycle_leviGraph_cremonaRichmond⟩

end CremonaRichmond

end Papers.arxiv_2108_06795

end

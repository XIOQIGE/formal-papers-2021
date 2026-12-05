module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Millichap, Fabian Salinas,
   "Embedding Grid Graphs on Surfaces", arXiv:2104.12270, https://arxiv.org/abs/2104.12270, DOI:
   https://doi.org/10.1007/s00373-022-02488-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12270.Defs
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.TriangleFreeGenus

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Minor Models and Genus Lower Bounds for 3-Dimensional Grid Graphs

Formalizes the Section 4 (`subsec:lowerbounds`) minor-model constructions and orientable genus
lower bounds of Millichap and Salinas (*Embedding Grid Graphs on Surfaces*, `arXiv:2104.12270`):
`iteratedSumGraph`, `gammaSubgraph`, `gammaCopyEmb`, and the `K_{3, 4α}` minor of `G(α, 2, 2)`.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2104_12270

section IteratedSum

/-- The disjoint union of `m` vertex-disjoint copies of a simple graph `H` on `Fin m × W`. -/
def iteratedSumGraph {W : Type*} (H : SimpleGraph W) (m : ℕ) : SimpleGraph (Fin m × W) where
  Adj x y := x.1 = y.1 ∧ H.Adj x.2 y.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := H.loopless.irrefl _ h.2

/-- Definitional unfolding of `iteratedSumGraph`. -/
theorem iteratedSumGraph_def {W : Type*} (H : SimpleGraph W) (m : ℕ) :
    iteratedSumGraph H m =
      { Adj := fun x y ↦ x.1 = y.1 ∧ H.Adj x.2 y.2
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩
        loopless.irrefl := fun _ h ↦ H.loopless.irrefl _ h.2 } := by rfl

/-- Adjacency characterization for `iteratedSumGraph`. -/
@[simp, grind =]
theorem iteratedSumGraph_adj {W : Type*} (H : SimpleGraph W) (m : ℕ) (x y : Fin m × W) :
    (iteratedSumGraph H m).Adj x y ↔ x.1 = y.1 ∧ H.Adj x.2 y.2 := by rfl

/-- `iteratedSumGraph H 0` is isomorphic to the empty graph on `Empty`. -/
def iteratedSumGraph_zero_iso {W : Type*} (H : SimpleGraph W) :
    iteratedSumGraph H 0 ≃g (⊥ : SimpleGraph Empty) where
  toFun p := Fin.elim0 p.1
  invFun e := Empty.elim e
  left_inv p := Fin.elim0 p.1
  right_inv e := Empty.elim e
  map_rel_iff' {p _} := Fin.elim0 p.1

/-- `iteratedSumGraph H (m + 1)` is isomorphic to `iteratedSumGraph H m ⊕g H`. -/
def iteratedSumGraph_succ_iso {W : Type*} (H : SimpleGraph W) (m : ℕ) :
    iteratedSumGraph H (m + 1) ≃g iteratedSumGraph H m ⊕g H where
  toEquiv :=
    { toFun := fun p ↦ if h : p.1.val < m then Sum.inl (⟨p.1.val, h⟩, p.2) else Sum.inr p.2
      invFun := Sum.elim (fun q ↦ (⟨q.1.val, by omega⟩, q.2))
        (fun u ↦ (⟨m, Nat.lt_succ_self m⟩, u))
      left_inv := fun ⟨⟨i, hi⟩, u⟩ ↦ by
        by_cases h : i < m
        · simp [h]
        · have him : i = m := (by omega)
          subst him; simp
      right_inv := by rintro (⟨⟨j, hj⟩, u⟩ | u) <;> [simp [hj]; simp] }
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨i₁, hi₁⟩, u₁⟩; rcases y with ⟨⟨i₂, hi₂⟩, u₂⟩
    simp only [Equiv.coe_fn_mk]
    split_ifs with h₁ h₂ <;> simp only [SimpleGraph.sum_adj, iteratedSumGraph_adj, Fin.ext_iff]
    · exact ⟨False.elim, fun ⟨_, _⟩ ↦ by omega⟩
    · exact ⟨False.elim, fun ⟨_, _⟩ ↦ by omega⟩
    · have hi : i₁ = m := (by omega)
      have hj : i₂ = m := (by omega)
      simp [hi, hj]

/-- The combinatorial genus of `iteratedSumGraph H m` equals `m * H.graphGenus`. -/
theorem graphGenus_iteratedSumGraph {W : Type*} [Finite W] (H : SimpleGraph W) (m : ℕ) :
    (iteratedSumGraph H m).graphGenus = m * H.graphGenus := by
  induction m with
  | zero => rw [(iteratedSumGraph_zero_iso H).graphGenus_eq, SimpleGraph.graphGenus_bot, zero_mul]
  | succ m ih =>
    rw [(iteratedSumGraph_succ_iso H m).graphGenus_eq, SimpleGraph.graphGenus_sum, ih,
      Nat.succ_mul]

/-- Pairwise vertex-disjoint injective homomorphisms `Fin m → H →g G` exhibit
`iteratedSumGraph H m` as a minor of `G`. -/
theorem isMinor_iteratedSumGraph_of_disjoint {W V : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} {m : ℕ} (φ : Fin m → H →g G)
    (hinj : ∀ i, Function.Injective (φ i))
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.range (φ i)) (Set.range (φ j))) :
    SimpleGraph.IsMinor (iteratedSumGraph H m) G := by
  refine SimpleGraph.IsMinor.of_injective_of_adj (f := fun p ↦ φ p.1 p.2) ?_ ?_
  · rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ heq
    by_cases hi : i₁ = i₂
    · subst hi; exact congrArg (Prod.mk i₁) (hinj i₁ heq)
    · exact False.elim (Set.disjoint_left.mp (hdisj hi) ⟨u₁, rfl⟩ ⟨u₂, heq.symm⟩)
  · rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ hadj
    obtain ⟨rfl, hadjH⟩ := (iteratedSumGraph_adj H m _ _).mp hadj; exact (φ i₁).map_rel hadjH

private lemma isMinor_iteratedSumGraph {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (m : ℕ) (h : SimpleGraph.IsMinor H G) :
    SimpleGraph.IsMinor (iteratedSumGraph H m) (iteratedSumGraph G m) := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun p ↦ Prod.mk p.1 '' B p.2, ?_, ?_, ?_, ?_⟩
  · intro p; obtain ⟨x, hx⟩ := hB.nonempty p.2; exact ⟨(p.1, x), x, hx, rfl⟩
  · intro p; rw [SimpleGraph.connected_iff]; obtain ⟨x₀, hx₀⟩ := hB.nonempty p.2
    refine ⟨fun ⟨_, xa, hxa, rfl⟩ ⟨_, xb, hxb, rfl⟩ ↦ ?_, ⟨⟨(p.1, x₀), x₀, hx₀, rfl⟩⟩⟩
    obtain ⟨w⟩ := (hB.connected p.2).preconnected ⟨xa, hxa⟩ ⟨xb, hxb⟩
    let f : G.induce (B p.2) →g (iteratedSumGraph G m).induce (Prod.mk p.1 '' B p.2) :=
      { toFun := fun z ↦ ⟨(p.1, z.1), z.1, z.2, rfl⟩, map_rel' := fun hz ↦ ⟨rfl, hz⟩ }
    exact ⟨w.map f⟩
  · rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ hne; rw [Set.disjoint_left]
    rintro ⟨j, y⟩ ⟨x₁, hx₁, h1⟩ ⟨x₂, hx₂, h2⟩
    obtain ⟨h1a, h1b⟩ := Prod.ext_iff.mp h1; obtain ⟨h2a, h2b⟩ := Prod.ext_iff.mp h2
    dsimp only at h1a h1b h2a h2b; subst h1b; subst h2b; obtain rfl : i₁ = i₂ := h1a.trans h2a.symm
    exact Set.disjoint_left.mp (hB.disjoint fun hu ↦ hne (congrArg (Prod.mk i₁) hu)) hx₁ hx₂
  · rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ hadj
    obtain ⟨rfl, hadjH⟩ := (iteratedSumGraph_adj H m _ _).mp hadj
    obtain ⟨x, hx, y, hy, hadjG⟩ := hB.exists_adj hadjH
    exact ⟨(i₁, x), ⟨x, hx, rfl⟩, (i₁, y), ⟨y, hy, rfl⟩, ⟨rfl, hadjG⟩⟩

end IteratedSum

section GammaSubgraph

/-- Vertex subset of `G(α, 2, 1)` supporting the subgraph `Γ` from Figure `fig:SubG-in-Ga21`. -/
def gammaSubgraphVertexSet (α : ℕ) : Set (∀ i : Fin 3, Fin (![α, 2, 1] i + 1)) :=
  {v | (v 0).val ≤ 2 * (α / 2) ∧ ((v 2).val = 1 ∨ (v 1).val = 1)}

/-- Definitional unfolding of `gammaSubgraphVertexSet`. -/
theorem gammaSubgraphVertexSet_def (α : ℕ) : gammaSubgraphVertexSet α =
    {v : ∀ i : Fin 3, Fin (![α, 2, 1] i + 1) |
      (v 0).val ≤ 2 * (α / 2) ∧ ((v 2).val = 1 ∨ (v 1).val = 1)} := by rfl

/-- Membership characterization for `gammaSubgraphVertexSet`. -/
@[simp, grind =]
theorem mem_gammaSubgraphVertexSet_iff (α : ℕ) (v : ∀ i : Fin 3, Fin (![α, 2, 1] i + 1)) :
    v ∈ gammaSubgraphVertexSet α ↔
      (v 0).val ≤ 2 * (α / 2) ∧ ((v 2).val = 1 ∨ (v 1).val = 1) := by rfl

/-- The subgraph `Γ` of `G(α, 2, 1)` used to extract the `T_{⌊α/2⌋}` minor. -/
def gammaSubgraph (α : ℕ) : SimpleGraph (gammaSubgraphVertexSet α) where
  Adj u v :=
    (((u.1 0).val + 1 = (v.1 0).val ∨ (v.1 0).val + 1 = (u.1 0).val) ∧ u.1 1 = v.1 1 ∧
        u.1 2 = v.1 2 ∧ (((u.1 2).val = 1 ∧ ((u.1 1).val = 0 ∨ (u.1 1).val = 2)) ∨
          ((u.1 2).val = 0 ∧ (u.1 1).val = 1))) ∨
      (u.1 0 = v.1 0 ∧ ((u.1 1).val + 1 = (v.1 1).val ∨ (v.1 1).val + 1 = (u.1 1).val) ∧
        u.1 2 = v.1 2 ∧ (u.1 2).val = 1) ∨
      (u.1 0 = v.1 0 ∧ u.1 1 = v.1 1 ∧
        ((u.1 2).val + 1 = (v.1 2).val ∨ (v.1 2).val + 1 = (u.1 2).val) ∧ (u.1 1).val = 1)
  symm.symm _ _ h := by
    rcases h with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · exact Or.inl ⟨h0.symm, h1.symm, h2.symm, by rwa [← h1, ← h2]⟩
    · exact Or.inr (Or.inl ⟨h0.symm, h1.symm, h2.symm, by rwa [← h2]⟩)
    · exact Or.inr (Or.inr ⟨h0.symm, h1.symm, h2.symm, by rwa [← h1]⟩)
  loopless.irrefl _ h := by rcases h with ⟨h0, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h2, _⟩ <;> omega

/-- Adjacency characterization in `gammaSubgraph α`. -/
theorem gammaSubgraph_adj {α : ℕ} {u v : gammaSubgraphVertexSet α} :
    (gammaSubgraph α).Adj u v ↔
      (((u.1 0).val + 1 = (v.1 0).val ∨ (v.1 0).val + 1 = (u.1 0).val) ∧ u.1 1 = v.1 1 ∧
        u.1 2 = v.1 2 ∧ (((u.1 2).val = 1 ∧ ((u.1 1).val = 0 ∨ (u.1 1).val = 2)) ∨
          ((u.1 2).val = 0 ∧ (u.1 1).val = 1))) ∨
      (u.1 0 = v.1 0 ∧ ((u.1 1).val + 1 = (v.1 1).val ∨ (v.1 1).val + 1 = (u.1 1).val) ∧
        u.1 2 = v.1 2 ∧ (u.1 2).val = 1) ∨
      (u.1 0 = v.1 0 ∧ u.1 1 = v.1 1 ∧
        ((u.1 2).val + 1 = (v.1 2).val ∨ (v.1 2).val + 1 = (u.1 2).val) ∧ (u.1 1).val = 1) := by
  rfl

/-- Canonical injective graph homomorphism from `gammaSubgraph α` into `gridGraph ![α, 2, 1]`. -/
def gammaSubgraphHom (α : ℕ) : gammaSubgraph α →g Combinatorics.Grid.gridGraph ![α, 2, 1] where
  toFun := Subtype.val
  map_rel' {u v} h := by
    rw [Combinatorics.Grid.gridGraph_adj]
    rcases (gammaSubgraph_adj.mp h) with ⟨h0, h1, h2, _⟩ | ⟨h0, h1, h2, _⟩ | ⟨h0, h1, h2, _⟩
    · refine ⟨0, SimpleGraph.pathGraph_adj.mpr h0, fun j hj ↦ ?_⟩
      fin_cases j <;> [exact False.elim (hj rfl); exact h1; exact h2]
    · refine ⟨1, SimpleGraph.pathGraph_adj.mpr h1, fun j hj ↦ ?_⟩
      fin_cases j <;> [exact h0; exact False.elim (hj rfl); exact h2]
    · refine ⟨2, SimpleGraph.pathGraph_adj.mpr h2, fun j hj ↦ ?_⟩
      fin_cases j <;> [exact h0; exact h1; exact False.elim (hj rfl)]

/-- Application lemma for `gammaSubgraphHom`. -/
@[simp, grind =]
theorem gammaSubgraphHom_apply (α : ℕ) (v : gammaSubgraphVertexSet α) :
    gammaSubgraphHom α v = v.val := by rfl

/-- `gammaSubgraphHom α` is injective. -/
theorem gammaSubgraphHom_injective (α : ℕ) : Function.Injective (gammaSubgraphHom α) :=
  Subtype.val_injective

private def gammaPt (α x y z : ℕ) (hx : x ≤ 2 * (α / 2)) (hy : y ≤ 2) (hz : z ≤ 1)
    (hm : z = 1 ∨ y = 1) : gammaSubgraphVertexSet α :=
  ⟨fun
    | ⟨0, _⟩ => ⟨x, by change x < α + 1; omega⟩
    | ⟨1, _⟩ => ⟨y, Nat.lt_succ_of_le hy⟩
    | ⟨2, _⟩ => ⟨z, Nat.lt_succ_of_le hz⟩, ⟨hx, hm⟩⟩
private lemma gammaPt_zero {α x y z : ℕ} {hx : x ≤ 2 * (α / 2)} {hy : y ≤ 2} {hz : z ≤ 1}
    {hm : z = 1 ∨ y = 1} : ((gammaPt α x y z hx hy hz hm).1 0).val = x := rfl
private lemma gammaPt_one {α x y z : ℕ} {hx : x ≤ 2 * (α / 2)} {hy : y ≤ 2} {hz : z ≤ 1}
    {hm : z = 1 ∨ y = 1} : ((gammaPt α x y z hx hy hz hm).1 1).val = y := rfl
private lemma gammaPt_two {α x y z : ℕ} {hx : x ≤ 2 * (α / 2)} {hy : y ≤ 2} {hz : z ≤ 1}
    {hm : z = 1 ∨ y = 1} : ((gammaPt α x y z hx hy hz hm).1 2).val = z := rfl

private def gammaBranch (α : ℕ) (u : Fin (5 * (α / 2) + 1)) : Set (gammaSubgraphVertexSet α) :=
  {v | if u.val % 5 = 0 then (v.1 0).val = 2 * (u.val / 5)
    else (v.1 0).val = 2 * (u.val / 5) + 1 ∧
      (v.1 1).val = (if u.val % 5 = 1 then 1 else if u.val % 5 = 2 then 2
        else if u.val % 5 = 3 then 1 else 0) ∧
      (v.1 2).val = if u.val % 5 = 3 then 0 else 1}

private lemma gammaBranch_nonempty (α : ℕ) (u : Fin (5 * (α / 2) + 1)) :
    (gammaBranch α u).Nonempty := by
  by_cases h0 : u.val % 5 = 0
  · have hj : 2 * (u.val / 5) ≤ 2 * (α / 2) := (by have := u.isLt; omega)
    exact ⟨gammaPt α (2 * (u.val / 5)) 1 1 hj (Nat.le_succ 1) le_rfl (Or.inl rfl),
      by change if _ then _ else _; simp [h0, gammaPt_zero]⟩
  · have hj : 2 * (u.val / 5) + 1 ≤ 2 * (α / 2) := (by have := u.isLt; omega)
    let y := if u.val % 5 = 1 then 1 else if u.val % 5 = 2 then 2
      else if u.val % 5 = 3 then 1 else 0
    let z := if u.val % 5 = 3 then 0 else 1
    refine ⟨gammaPt α (2 * (u.val / 5) + 1) y z hj (by dsimp [y]; split_ifs <;> omega)
      (by dsimp [z]; split_ifs <;> omega) (by dsimp [y, z]; split_ifs <;> simp; omega), ?_⟩
    change if _ then _ else _; simp [h0, gammaPt_zero, gammaPt_one, gammaPt_two, y, z]

private lemma gammaBranch_connected (α : ℕ) (u : Fin (5 * (α / 2) + 1)) :
    ((gammaSubgraph α).induce (gammaBranch α u)).Connected := by
  rw [SimpleGraph.connected_iff]
  by_cases h0 : u.val % 5 = 0
  · have hj : 2 * (u.val / 5) ≤ 2 * (α / 2) := (by have := u.isLt; omega)
    let c := gammaPt α (2 * (u.val / 5)) 1 1 hj (Nat.le_succ 1) le_rfl (Or.inl rfl)
    have hc : c ∈ gammaBranch α u := by change if _ then _ else _; simp [h0, c, gammaPt_zero]
    have hreach : ∀ v (hv : v ∈ gammaBranch α u),
        ((gammaSubgraph α).induce (gammaBranch α u)).Reachable ⟨c, hc⟩ ⟨v, hv⟩ := by
      intro v hv; simp only [gammaBranch, Set.mem_ofPred_eq, h0, ↓reduceIte] at hv
      have hv1 : (v.1 1).val < 3 := (v.1 1).isLt; have hv2 : (v.1 2).val < 2 := (v.1 2).isLt
      have hmem := v.2.2; have h0c : c.1 0 = v.1 0 := Fin.ext (by simp [c, gammaPt_zero, hv])
      rcases (by omega : (v.1 2).val = 0 ∨ (v.1 1).val = 0 ∨
          ((v.1 1).val = 1 ∧ (v.1 2).val = 1) ∨ (v.1 1).val = 2) with h2 | h1 | ⟨h1, h2⟩ | h1
      · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr (Or.inr (Or.inr
          ⟨h0c, Fin.ext (by simp [c, gammaPt_one]; omega),
            Or.inr (by simp [c, gammaPt_two, h2]), rfl⟩)))
      · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr (Or.inr (Or.inl
          ⟨h0c, Or.inr (by simp [c, gammaPt_one, h1]),
            Fin.ext (by simp [c, gammaPt_two]; omega), rfl⟩)))
      · have heq : v = c := Subtype.ext (funext fun i ↦ by fin_cases i <;> exact Fin.ext (by
          dsimp; simp [c, gammaPt_zero, gammaPt_one, gammaPt_two, hv, h1, h2]))
        subst heq; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr (Or.inr (Or.inl
          ⟨h0c, Or.inl (by simp [c, gammaPt_one, h1]),
            Fin.ext (by simp [c, gammaPt_two]; omega), rfl⟩)))
    exact ⟨fun a b ↦ (hreach a.1 a.2).symm.trans (hreach b.1 b.2), ⟨⟨c, hc⟩⟩⟩
  · obtain ⟨p, hp⟩ := gammaBranch_nonempty α u
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨p, hp⟩⟩⟩
    change if _ then _ else _ at ha hb; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)] at ha hb
    have hab : a = b := Subtype.ext (funext fun i ↦ by
      fin_cases i <;> exact Fin.ext (by dsimp; omega))
    subst hab; exact SimpleGraph.Reachable.refl _

private lemma gammaBranch_disjoint (α : ℕ) :
    Pairwise fun u v : Fin (5 * (α / 2) + 1) ↦ Disjoint (gammaBranch α u) (gammaBranch α v) := by
  intro u v hne; rw [Set.disjoint_left]; intro p hpu hpv
  change if _ then _ else _ at hpu hpv
  split_ifs at hpu <;> split_ifs at hpv <;> exact hne (Fin.ext (by omega))

private lemma gammaBranch_mem_of_mod_zero {α : ℕ} {u : Fin (5 * (α / 2) + 1)}
    {v : gammaSubgraphVertexSet α} (hm : u.val % 5 = 0) (hx : (v.1 0).val = 2 * (u.val / 5)) :
    v ∈ gammaBranch α u := by change if _ then _ else _; simp [hm, hx]
private lemma gammaBranch_mem_of_mod_pos {α : ℕ} {u : Fin (5 * (α / 2) + 1)} {r : ℕ}
    {v : gammaSubgraphVertexSet α} (hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) (hm : u.val % 5 = r)
    (hx : (v.1 0).val = 2 * (u.val / 5) + 1)
    (hy : (v.1 1).val = if r = 1 then 1 else if r = 2 then 2 else if r = 3 then 1 else 0)
    (hz : (v.1 2).val = if r = 3 then 0 else 1) : v ∈ gammaBranch α u := by
  change if _ then _ else _; rcases hr with rfl | rfl | rfl | rfl <;> simp [hm, hx, hy, hz]

private def gammaSidePt (α x : ℕ) (hx : x ≤ 2 * (α / 2)) : Fin 3 → gammaSubgraphVertexSet α
  | ⟨0, _⟩ => gammaPt α x 2 1 hx le_rfl le_rfl (Or.inl rfl)
  | ⟨1, _⟩ => gammaPt α x 1 0 hx (Nat.le_succ 1) (Nat.zero_le 1) (Or.inr rfl)
  | ⟨2, _⟩ => gammaPt α x 0 1 hx (Nat.zero_le 2) le_rfl (Or.inl rfl)
private lemma gammaSidePt_adj {α x₁ x₂ : ℕ} (hx₁ : x₁ ≤ 2 * (α / 2)) (hx₂ : x₂ ≤ 2 * (α / 2))
    (hx : x₁ + 1 = x₂ ∨ x₂ + 1 = x₁) (r : Fin 3) :
    (gammaSubgraph α).Adj (gammaSidePt α x₁ hx₁ r) (gammaSidePt α x₂ hx₂ r) := by
  fin_cases r <;> exact Or.inl ⟨hx, rfl, rfl, by simp [gammaSidePt, gammaPt_one, gammaPt_two]⟩
private lemma gammaSidePt_mem_inr (α : ℕ) (j : Fin (α / 2)) (r : Fin 3) :
    gammaSidePt α (2 * j.val + 1) (by have := j.isLt; omega) r ∈
      gammaBranch α (chainK33CopyMap (α / 2) j (.inr r)) := by
  have hm : (chainK33CopyMap (α / 2) j (.inr r)).val % 5 = 2 + r.val := (by
    have := r.isLt; simp; omega)
  have hd : (chainK33CopyMap (α / 2) j (.inr r)).val / 5 = j.val := (by
    have := r.isLt; simp; omega)
  fin_cases r <;> refine gammaBranch_mem_of_mod_pos (by simp) hm (by rw [hd]; rfl)
    (by simp [gammaSidePt, gammaPt_one]) (by simp [gammaSidePt, gammaPt_two])
private lemma gammaBranch_adj_inl_inr (α : ℕ) (j : Fin (α / 2)) (i r : Fin 3) :
    ∃ x ∈ gammaBranch α (chainK33CopyMap (α / 2) j (.inl i)),
      ∃ y ∈ gammaBranch α (chainK33CopyMap (α / 2) j (.inr r)),
        (gammaSubgraph α).Adj x y := by
  have hj2 : 2 * j.val ≤ 2 * (α / 2) := (by have := j.isLt; omega)
  have hj2s : 2 * (j.val + 1) ≤ 2 * (α / 2) := (by have := j.isLt; omega)
  have hj2o : 2 * j.val + 1 ≤ 2 * (α / 2) := (by have := j.isLt; omega)
  fin_cases i
  · refine ⟨gammaSidePt α (2 * j.val) hj2 r, gammaBranch_mem_of_mod_zero (by simp) ?_,
        _, gammaSidePt_mem_inr α j r, gammaSidePt_adj hj2 hj2o (Or.inl rfl) r⟩
    fin_cases r <;> simp [gammaSidePt, gammaPt_zero]
  · have hmem : gammaPt α (2 * j.val + 1) 1 1 hj2o (Nat.le_succ 1) le_rfl (Or.inl rfl) ∈
        gammaBranch α (chainK33CopyMap (α / 2) j (.inl 1)) :=
      gammaBranch_mem_of_mod_pos (Or.inl rfl) (by simp) (by simp [gammaPt_zero]; omega)
        (by simp [gammaPt_one]) (by simp [gammaPt_two])
    fin_cases r
    · exact ⟨_, hmem, _, gammaSidePt_mem_inr α j 0, Or.inr (Or.inl ⟨rfl, Or.inl rfl, rfl, rfl⟩)⟩
    · exact ⟨_, hmem, _, gammaSidePt_mem_inr α j 1, Or.inr (Or.inr ⟨rfl, rfl, Or.inr rfl, rfl⟩)⟩
    · exact ⟨_, hmem, _, gammaSidePt_mem_inr α j 2, Or.inr (Or.inl ⟨rfl, Or.inr rfl, rfl, rfl⟩)⟩
  · refine ⟨gammaSidePt α (2 * (j.val + 1)) hj2s r, gammaBranch_mem_of_mod_zero (by simp) ?_,
        _, gammaSidePt_mem_inr α j r, gammaSidePt_adj hj2s hj2o (Or.inr (by omega)) r⟩
    fin_cases r <;> simp [gammaSidePt, gammaPt_zero]

/-- `T_{⌊α/2⌋}` is a minor of `gammaSubgraph α`. -/
theorem isMinor_chainK33Graph_gammaSubgraph (α : ℕ) :
    SimpleGraph.IsMinor (chainK33Graph (α / 2)) (gammaSubgraph α) := by
  refine ⟨gammaBranch α, gammaBranch_nonempty α, gammaBranch_connected α,
    gammaBranch_disjoint α, fun u v hadj ↦ ?_⟩
  obtain ⟨j, a, b, rfl, rfl, hab⟩ := chainK33Graph_adj.mp hadj
  rcases a with i | r <;> rcases b with i' | r'
  · simp at hab
  · exact gammaBranch_adj_inl_inr α j i r'
  · obtain ⟨x, hx, y, hy, hxy⟩ := gammaBranch_adj_inl_inr α j i' r; exact ⟨y, hy, x, hx, hxy.symm⟩
  · simp at hab

/-- Genus lower bound `γ(T_{⌊α/2⌋}) ≤ γ(Γ)` (Lemma `lem:genuslowerbound`). -/
theorem graphGenus_chainK33_le_gammaSubgraph (α : ℕ) :
    (chainK33Graph (α / 2)).graphGenus ≤ (gammaSubgraph α).graphGenus :=
  (isMinor_chainK33Graph_gammaSubgraph α).graphGenus_le

/-- Genus monotonicity `γ(Γ) ≤ γ(G(α, 2, 1))`. -/
theorem graphGenus_gammaSubgraph_le_gridGraph (α : ℕ) :
    (gammaSubgraph α).graphGenus ≤ (Combinatorics.Grid.gridGraph ![α, 2, 1]).graphGenus :=
  (SimpleGraph.IsMinor.of_injective_of_adj (gammaSubgraphHom_injective α)
    (fun _ _ h ↦ (gammaSubgraphHom α).map_rel h)).graphGenus_le

end GammaSubgraph

section GammaCopy

private def gammaCopyFun (α₁ α₂ : ℕ) (j : Fin (α₂ / 2)) (v : gammaSubgraphVertexSet α₁) :
    ∀ i : Fin 3, Fin (![α₁, α₂, 1] i + 1)
  | ⟨0, _⟩ => v.1 0
  | ⟨1, _⟩ => ⟨2 * j.val + (v.1 1).val, by
      have hj := j.isLt; have hv : (v.1 1).val < 3 := (v.1 1).isLt; change _ < α₂ + 1; omega⟩
  | ⟨2, _⟩ => ⟨if j.val % 2 = 0 then (v.1 2).val else 1 - (v.1 2).val, by
      have hv : (v.1 2).val < 2 := (v.1 2).isLt; change _ < 2; split_ifs <;> omega⟩
private lemma gammaCopyFun_0 {α₁ α₂ : ℕ} {j : Fin (α₂ / 2)} {v : gammaSubgraphVertexSet α₁} :
    (gammaCopyFun α₁ α₂ j v 0).val = (v.1 0).val := rfl
private lemma gammaCopyFun_1 {α₁ α₂ : ℕ} {j : Fin (α₂ / 2)} {v : gammaSubgraphVertexSet α₁} :
    (gammaCopyFun α₁ α₂ j v 1).val = 2 * j.val + (v.1 1).val := rfl
private lemma gammaCopyFun_2 {α₁ α₂ : ℕ} {j : Fin (α₂ / 2)} {v : gammaSubgraphVertexSet α₁} :
    (gammaCopyFun α₁ α₂ j v 2).val =
      if j.val % 2 = 0 then (v.1 2).val else 1 - (v.1 2).val := rfl

/-- The `j`-th alternating `z`-flipped embedding of `Γ` into `G(α₁, α₂, 1)`
(Figure `fig:Glued-Da21-in-Dab1`). -/
def gammaCopyEmb (α₁ α₂ : ℕ) (j : Fin (α₂ / 2)) :
    gammaSubgraph α₁ →g Combinatorics.Grid.gridGraph ![α₁, α₂, 1] where
  toFun := gammaCopyFun α₁ α₂ j
  map_rel' {u v} h := by
    rw [Combinatorics.Grid.gridGraph_adj]
    rcases (gammaSubgraph_adj.mp h) with ⟨h0, h1, h2, _⟩ | ⟨h0, h1, h2, _⟩ | ⟨h0, h1, h2, _⟩
    · refine ⟨0, SimpleGraph.pathGraph_adj.mpr h0, fun i hi ↦ ?_⟩
      fin_cases i <;> [exact False.elim (hi rfl);
        exact Fin.ext (by dsimp; rw [gammaCopyFun_1, gammaCopyFun_1, h1]);
        exact Fin.ext (by dsimp; rw [gammaCopyFun_2, gammaCopyFun_2, h2])]
    · refine ⟨1, by rw [SimpleGraph.pathGraph_adj, gammaCopyFun_1, gammaCopyFun_1]; omega,
        fun i hi ↦ ?_⟩
      fin_cases i <;> [exact Fin.ext (by dsimp; rw [gammaCopyFun_0, gammaCopyFun_0, h0]);
        exact False.elim (hi rfl);
        exact Fin.ext (by dsimp; rw [gammaCopyFun_2, gammaCopyFun_2, h2])]
    · refine ⟨2, ?_, fun i hi ↦ ?_⟩
      · rw [SimpleGraph.pathGraph_adj, gammaCopyFun_2, gammaCopyFun_2]
        have hu2 : (u.1 2).val < 2 := (u.1 2).isLt; have hv2 : (v.1 2).val < 2 := (v.1 2).isLt
        split_ifs <;> omega
      · fin_cases i <;> [exact Fin.ext (by dsimp; rw [gammaCopyFun_0, gammaCopyFun_0, h0]);
          exact Fin.ext (by dsimp; rw [gammaCopyFun_1, gammaCopyFun_1, h1]);
          exact False.elim (hi rfl)]

/-- Coordinate evaluation of `gammaCopyEmb`. -/
@[simp, grind =]
theorem gammaCopyEmb_apply (α₁ α₂ : ℕ) (j : Fin (α₂ / 2))
    (v : gammaSubgraphVertexSet α₁) (i : Fin 3) : (gammaCopyEmb α₁ α₂ j v i).val = match i with
    | ⟨0, _⟩ => (v.1 0).val | ⟨1, _⟩ => 2 * j.val + (v.1 1).val
    | ⟨2, _⟩ => if j.val % 2 = 0 then (v.1 2).val else 1 - (v.1 2).val := by fin_cases i <;> rfl

/-- Each copy map `gammaCopyEmb α₁ α₂ j` is injective. -/
theorem gammaCopyEmb_injective (α₁ α₂ : ℕ) (j : Fin (α₂ / 2)) :
    Function.Injective (gammaCopyEmb α₁ α₂ j) := by
  intro u v heq
  have hk (i : Fin 3) := congrArg (fun f : ∀ k, Fin (![α₁, α₂, 1] k + 1) ↦ (f i).val) heq
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; simp only [gammaCopyEmb_apply] at h0 h1 h2
  have hu2 : (u.1 2).val < 2 := (u.1 2).isLt; have hv2 : (v.1 2).val < 2 := (v.1 2).isLt
  refine Subtype.ext (funext fun i ↦ ?_); fin_cases i
  · exact Fin.ext h0
  · exact Fin.ext (by dsimp; omega)
  · split_ifs at h2 <;> exact Fin.ext (by dsimp; omega)

/-- Distinct copies `gammaCopyEmb α₁ α₂ j₁` and `gammaCopyEmb α₁ α₂ j₂` have disjoint vertex
ranges in `G(α₁, α₂, 1)`. -/
theorem disjoint_range_gammaCopyEmb {α₁ α₂ : ℕ} {j₁ j₂ : Fin (α₂ / 2)} (hne : j₁ ≠ j₂) :
    Disjoint (Set.range (gammaCopyEmb α₁ α₂ j₁)) (Set.range (gammaCopyEmb α₁ α₂ j₂)) := by
  rw [Set.disjoint_left]; rintro x ⟨v₁, rfl⟩ ⟨v₂, hv₂⟩
  have h1 := congrArg (fun f : ∀ i : Fin 3, Fin (![α₁, α₂, 1] i + 1) ↦ (f 1).val) hv₂
  have h2 := congrArg (fun f : ∀ i : Fin 3, Fin (![α₁, α₂, 1] i + 1) ↦ (f 2).val) hv₂
  simp only [gammaCopyEmb_apply] at h1 h2
  have hy₁ : (v₁.1 1).val < 3 := (v₁.1 1).isLt; have hy₂ : (v₂.1 1).val < 3 := (v₂.1 1).isLt
  have hm₁ := v₁.2.2; have hm₂ := v₂.2.2; have hjne : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
  have hz1 : (v₁.1 2).val = 1 := (by omega); have hz2 : (v₂.1 2).val = 1 := (by omega)
  rw [hz1, hz2] at h2; split_ifs at h2 <;> omega

/-- The disjoint union of `α₂ / 2` copies of `T_{⌊α₁/2⌋}` is a minor of `G(α₁, α₂, 1)`. -/
theorem isMinor_iteratedSum_chainK33_gridGraph (α₁ α₂ : ℕ) :
    SimpleGraph.IsMinor (iteratedSumGraph (chainK33Graph (α₁ / 2)) (α₂ / 2))
      (Combinatorics.Grid.gridGraph ![α₁, α₂, 1]) :=
  (isMinor_iteratedSumGraph (α₂ / 2) (isMinor_chainK33Graph_gammaSubgraph α₁)).trans
    (isMinor_iteratedSumGraph_of_disjoint (gammaCopyEmb α₁ α₂)
      (gammaCopyEmb_injective α₁ α₂) (fun _ _ hne ↦ disjoint_range_gammaCopyEmb hne))

/-- Product genus lower bound `⌊α₂/2⌋ * γ(T_{⌊α₁/2⌋}) ≤ γ(G(α₁, α₂, 1))`. -/
theorem mul_graphGenus_chainK33_le_gridGraph (α₁ α₂ : ℕ) :
    (α₂ / 2) * (chainK33Graph (α₁ / 2)).graphGenus ≤
      (Combinatorics.Grid.gridGraph ![α₁, α₂, 1]).graphGenus :=
  (graphGenus_iteratedSumGraph (chainK33Graph (α₁ / 2)) (α₂ / 2)).symm.trans_le
    (isMinor_iteratedSum_chainK33_gridGraph α₁ α₂).graphGenus_le

end GammaCopy

section K3_4a

private def gridVert22 (α x y z : ℕ) (hx : x ≤ α) (hy : y ≤ 2) (hz : z ≤ 2) :
    ∀ i : Fin 3, Fin (![α, 2, 2] i + 1)
  | ⟨0, _⟩ => ⟨x, Nat.lt_succ_of_le hx⟩
  | ⟨1, _⟩ => ⟨y, Nat.lt_succ_of_le hy⟩
  | ⟨2, _⟩ => ⟨z, Nat.lt_succ_of_le hz⟩
private lemma gridVert22_ext {α : ℕ} {u v : ∀ i : Fin 3, Fin (![α, 2, 2] i + 1)}
    (h0 : (u 0).val = (v 0).val) (h1 : (u 1).val = (v 1).val) (h2 : (u 2).val = (v 2).val) :
    u = v :=
  funext fun j ↦ by fin_cases j <;> exact Fin.ext (by dsimp; assumption)

private def k34aTarget (α : ℕ) (k : Fin (4 * α)) : ∀ i : Fin 3, Fin (![α, 2, 2] i + 1) :=
  let t := k.val / 4; let r := k.val % 4
  have ht : t < α := (by have := k.isLt; omega)
  if r = 0 then gridVert22 α t 0 1 ht.le (Nat.zero_le 2) (Nat.le_succ 1)
  else if r = 1 then gridVert22 α (t + 1) 1 0 ht (Nat.le_succ 1) (Nat.zero_le 2)
  else if r = 2 then gridVert22 α t 1 2 ht.le (Nat.le_succ 1) le_rfl
  else if t = 0 then gridVert22 α α 0 1 le_rfl (Nat.zero_le 2) (Nat.le_succ 1)
  else gridVert22 α t 2 1 ht.le le_rfl (Nat.le_succ 1)

private def k34aBranch (α : ℕ) :
    Fin 3 ⊕ Fin (4 * α) → Set (∀ i : Fin 3, Fin (![α, 2, 2] i + 1))
  | .inl 0 => {v | (v 1).val = 1 ∧ (v 2).val = 1}
  | .inl 1 => {v | ((v 1).val = 0 ∧ (v 2).val = 0) ∨
      ((v 0).val = 0 ∧ (((v 1).val = 1 ∧ (v 2).val = 0) ∨ ((v 1).val = 2 ∧ (v 2).val ≤ 1))) ∨
      ((v 0).val < α ∧ (v 1).val = 2 ∧ (v 2).val = 2)}
  | .inl 2 => {v | ((v 1).val = 0 ∧ (v 2).val = 2) ∨
      ((v 0).val = α ∧ (((v 1).val = 1 ∧ (v 2).val = 2) ∨ ((v 1).val = 2 ∧ 1 ≤ (v 2).val))) ∨
      (1 ≤ (v 0).val ∧ (v 1).val = 2 ∧ (v 2).val = 0)}
  | .inr k => {k34aTarget α k}

private lemma k34aBranch_nonempty (α : ℕ) (w : Fin 3 ⊕ Fin (4 * α)) :
    (k34aBranch α w).Nonempty := by
  rcases w with i | k
  · fin_cases i
    · exact ⟨gridVert22 α 0 1 1 (Nat.zero_le _) (Nat.le_succ 1) (Nat.le_succ 1), ⟨rfl, rfl⟩⟩
    · exact ⟨gridVert22 α 0 0 0 (Nat.zero_le _) (Nat.zero_le 2) (Nat.zero_le 2),
        Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨gridVert22 α α 0 2 le_rfl (Nat.zero_le 2) le_rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact Set.singleton_nonempty _

private lemma grid22_adj_y {α x y₁ y₂ z : ℕ} (hx : x ≤ α) (hy₁ : y₁ ≤ 2) (hy₂ : y₂ ≤ 2)
    (hz : z ≤ 2) (h : y₁ + 1 = y₂ ∨ y₂ + 1 = y₁) : (Combinatorics.Grid.gridGraph ![α, 2, 2]).Adj
      (gridVert22 α x y₁ z hx hy₁ hz) (gridVert22 α x y₂ z hx hy₂ hz) :=
  Combinatorics.Grid.gridGraph_adj.mpr ⟨1, SimpleGraph.pathGraph_adj.mpr h, fun i hi ↦ by
    fin_cases i <;> [rfl; exact False.elim (hi rfl); rfl]⟩
private lemma grid22_adj_z {α x y z₁ z₂ : ℕ} (hx : x ≤ α) (hy : y ≤ 2) (hz₁ : z₁ ≤ 2)
    (hz₂ : z₂ ≤ 2) (h : z₁ + 1 = z₂ ∨ z₂ + 1 = z₁) : (Combinatorics.Grid.gridGraph ![α, 2, 2]).Adj
      (gridVert22 α x y z₁ hx hy hz₁) (gridVert22 α x y z₂ hx hy hz₂) :=
  Combinatorics.Grid.gridGraph_adj.mpr ⟨2, SimpleGraph.pathGraph_adj.mpr h, fun i hi ↦ by
    fin_cases i <;> [rfl; rfl; exact False.elim (hi rfl)]⟩
private lemma k34a_adj_reach {α : ℕ} {s : Set (∀ i : Fin 3, Fin (![α, 2, 2] i + 1))}
    {u v : ∀ i : Fin 3, Fin (![α, 2, 2] i + 1)} (hu : u ∈ s) (hv : v ∈ s)
    (h : (Combinatorics.Grid.gridGraph ![α, 2, 2]).Adj u v) :
    ((Combinatorics.Grid.gridGraph ![α, 2, 2]).induce s).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr h)
private lemma k34a_reach_of_coords {α : ℕ} {s : Set (∀ i : Fin 3, Fin (![α, 2, 2] i + 1))}
    {a : s} {x y z : ℕ} {hx : x ≤ α} {hy : y ≤ 2} {hz : z ≤ 2}
    {hm : gridVert22 α x y z hx hy hz ∈ s}
    (hr : ((Combinatorics.Grid.gridGraph ![α, 2, 2]).induce s).Reachable a
      ⟨gridVert22 α x y z hx hy hz, hm⟩)
    {v : ∀ i : Fin 3, Fin (![α, 2, 2] i + 1)} (hv : v ∈ s)
    (h0 : (v 0).val = x) (h1 : (v 1).val = y) (h2 : (v 2).val = z) :
    ((Combinatorics.Grid.gridGraph ![α, 2, 2]).induce s).Reachable a ⟨v, hv⟩ := by
  convert hr using 2; exact gridVert22_ext h0 h1 h2
private lemma k34a_reach_x {α : ℕ} (s : Set (∀ i : Fin 3, Fin (![α, 2, 2] i + 1)))
    (y z x₀ : ℕ) (hy : y ≤ 2) (hz : z ≤ 2) (hx0 : x₀ ≤ α) (x : ℕ) (hx0' : x₀ ≤ x) (hx : x ≤ α)
    (hmem : ∀ t, x₀ ≤ t → t ≤ x → ∀ (ht : t ≤ α), gridVert22 α t y z ht hy hz ∈ s) :
    ((Combinatorics.Grid.gridGraph ![α, 2, 2]).induce s).Reachable
      ⟨gridVert22 α x₀ y z hx0 hy hz, hmem x₀ le_rfl hx0' hx0⟩
      ⟨gridVert22 α x y z hx hy hz, hmem x hx0' le_rfl hx⟩ := by
  let R := (Combinatorics.Grid.gridGraph ![α, 2, 2]).induce s
  suffices h : ∀ k (hk : x₀ + k ≤ x) (hxk : x₀ + k ≤ α), R.Reachable
      ⟨gridVert22 α x₀ y z hx0 hy hz, hmem x₀ le_rfl hx0' hx0⟩
      ⟨gridVert22 α (x₀ + k) y z hxk hy hz, hmem (x₀ + k) (by omega) hk hxk⟩ from
    k34a_reach_of_coords (h (x - x₀) (by omega) (by omega))
      (hmem x hx0' le_rfl hx) (by change x = _; omega) rfl rfl
  intro k; induction k with
  | zero => intro _ _; exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    intro hk hxk
    refine (ih (by omega) (by omega)).trans (k34a_adj_reach _ _ ?_)
    exact Combinatorics.Grid.gridGraph_adj.mpr ⟨0, SimpleGraph.pathGraph_adj.mpr (Or.inl rfl),
      fun i hi ↦ by fin_cases i <;> [exact False.elim (hi rfl); rfl; rfl]⟩

private lemma k34aBranch_connected (α : ℕ) (hα : 1 ≤ α) (w : Fin 3 ⊕ Fin (4 * α)) :
    ((Combinatorics.Grid.gridGraph ![α, 2, 2]).induce (k34aBranch α w)).Connected := by
  rw [SimpleGraph.connected_iff]
  let l1 := Nat.le_succ 1; let z2 := Nat.zero_le 2; let a0 := Nat.zero_le α
  rcases w with i | k
  · fin_cases i
    · let s := k34aBranch α (.inl 0)
      have h0 : gridVert22 α 0 1 1 a0 l1 l1 ∈ s := ⟨rfl, rfl⟩
      have hreach : ∀ v (hv : v ∈ s),
          ((Combinatorics.Grid.gridGraph ![α, 2, 2]).induce s).Reachable ⟨_, h0⟩ ⟨v, hv⟩ :=
        fun v hv ↦ k34a_reach_of_coords (k34a_reach_x s 1 1 0 l1 l1 a0 (v 0).val (Nat.zero_le _)
          (Nat.le_of_lt_succ (v 0).isLt) (fun _ _ _ _ ↦ ⟨rfl, rfl⟩)) hv rfl hv.1 hv.2
      exact ⟨fun a b ↦ (hreach a.1 a.2).symm.trans (hreach b.1 b.2), ⟨⟨_, h0⟩⟩⟩
    · let s := k34aBranch α (.inl 1)
      have h000 : gridVert22 α 0 0 0 a0 z2 z2 ∈ s := Or.inl ⟨rfl, rfl⟩
      let G := (Combinatorics.Grid.gridGraph ![α, 2, 2]).induce s
      have r010 := k34a_adj_reach h000 (Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩))
        (grid22_adj_y a0 z2 l1 z2 (Or.inl rfl))
      have r020 := r010.trans (k34a_adj_reach _
        (Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, Nat.zero_le 1⟩⟩))
        (grid22_adj_y a0 l1 le_rfl z2 (Or.inl rfl)))
      have r021 := r020.trans (k34a_adj_reach _ (Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩))
        (grid22_adj_z a0 le_rfl z2 l1 (Or.inl rfl)))
      have r022 := r021.trans (k34a_adj_reach _ (Or.inr (Or.inr ⟨hα, rfl, rfl⟩))
        (grid22_adj_z a0 le_rfl l1 le_rfl (Or.inl rfl)))
      have hreach : ∀ v (hv : v ∈ s), G.Reachable ⟨_, h000⟩ ⟨v, hv⟩ := by
        intro v hv; have hx := Nat.le_of_lt_succ (v 0).isLt
        rcases (id hv) with ⟨h1, h2⟩ | ⟨h0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hlt, h1, h2⟩
        · exact k34a_reach_of_coords (k34a_reach_x s 0 0 0 z2 z2 a0 (v 0).val (Nat.zero_le _) hx
            (fun _ _ _ _ ↦ Or.inl ⟨rfl, rfl⟩)) hv rfl h1 h2
        · exact k34a_reach_of_coords r010 hv h0 h1 h2
        · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h2' | h2' <;>
            [exact k34a_reach_of_coords r020 hv h0 h1 h2';
             exact k34a_reach_of_coords r021 hv h0 h1 h2']
        · exact k34a_reach_of_coords (r022.trans (k34a_reach_x s 2 2 0 le_rfl le_rfl a0
            (v 0).val (Nat.zero_le _) hx
            (fun t _ htx _ ↦ Or.inr (Or.inr ⟨by change t < α; omega, rfl, rfl⟩)))) hv rfl h1 h2
      exact ⟨fun a b ↦ (hreach a.1 a.2).symm.trans (hreach b.1 b.2), ⟨⟨_, h000⟩⟩⟩
    · let s := k34aBranch α (.inl 2)
      have h02 : gridVert22 α α 0 2 le_rfl z2 le_rfl ∈ s := Or.inl ⟨rfl, rfl⟩
      let G := (Combinatorics.Grid.gridGraph ![α, 2, 2]).induce s
      have r12 := k34a_adj_reach h02 (Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩))
        (grid22_adj_y le_rfl z2 l1 le_rfl (Or.inl rfl))
      have r22 := r12.trans (k34a_adj_reach _ (Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, l1⟩⟩))
        (grid22_adj_y le_rfl l1 le_rfl le_rfl (Or.inl rfl)))
      have r21 := r22.trans (k34a_adj_reach _ (Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩))
        (grid22_adj_z le_rfl le_rfl le_rfl l1 (Or.inr rfl)))
      have r20 := r21.trans (k34a_adj_reach _ (Or.inr (Or.inr ⟨hα, rfl, rfl⟩))
        (grid22_adj_z le_rfl le_rfl l1 z2 (Or.inr rfl)))
      have hreach : ∀ v (hv : v ∈ s), G.Reachable ⟨_, h02⟩ ⟨v, hv⟩ := by
        intro v hv; have hx := Nat.le_of_lt_succ (v 0).isLt
        rcases (id hv) with ⟨h1, h2⟩ | ⟨h0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨hge, h1, h2⟩
        · exact k34a_reach_of_coords (k34a_reach_x s 0 2 (v 0).val z2 le_rfl hx α hx le_rfl
            (fun _ _ _ _ ↦ Or.inl ⟨rfl, rfl⟩)).symm hv rfl h1 h2
        · exact k34a_reach_of_coords r12 hv h0 h1 h2
        · have hz : (v 2).val < 3 := (v 2).isLt
          rcases (by omega : (v 2).val = 1 ∨ (v 2).val = 2) with h2' | h2' <;>
            [exact k34a_reach_of_coords r21 hv h0 h1 h2';
             exact k34a_reach_of_coords r22 hv h0 h1 h2']
        · exact k34a_reach_of_coords (r20.trans (k34a_reach_x s 2 0 (v 0).val le_rfl z2 hx α hx
            le_rfl (fun t hvt _ _ ↦ Or.inr (Or.inr ⟨by change 1 ≤ t; omega, rfl, rfl⟩))).symm)
            hv rfl h1 h2
      exact ⟨fun a b ↦ (hreach a.1 a.2).symm.trans (hreach b.1 b.2), ⟨⟨_, h02⟩⟩⟩
  · refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨⟨_, Set.mem_singleton _⟩⟩⟩
    dsimp only [k34aBranch] at ha hb; rw [Set.mem_singleton_iff] at ha hb
    subst ha; subst hb; exact SimpleGraph.Reachable.refl _

private lemma k34aBranch_disjoint (α : ℕ) (hα : 1 ≤ α) :
    Pairwise fun u v : Fin 3 ⊕ Fin (4 * α) ↦ Disjoint (k34aBranch α u) (k34aBranch α v) := by
  have hL : ∀ (i : Fin 3) (k : Fin (4 * α)), Disjoint (k34aBranch α (.inl i))
      (k34aBranch α (.inr k)) := fun i k ↦ Set.disjoint_left.mpr fun v hvi hvk ↦ by
    dsimp only [k34aBranch] at hvk; rw [Set.mem_singleton_iff] at hvk; subst hvk
    have ht : k.val / 4 < α := (by have := k.isLt; omega)
    fin_cases i <;> dsimp only [k34aBranch, Set.mem_ofPred_eq, k34aTarget] at hvi <;>
      split_ifs at hvi <;> simp only [gridVert22] at hvi <;> omega
  intro u v hne; rcases u with i₁ | k₁ <;> rcases v with i₂ | k₂
  · rw [Set.disjoint_left]; intro v h1 h2
    fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [k34aBranch, Set.mem_ofPred_eq] at h1 h2 <;>
      first | exact hne rfl | omega
  · exact hL i₁ k₂
  · exact (hL i₂ k₁).symm
  · dsimp only [k34aBranch]; rw [Set.disjoint_singleton]; intro heq
    have hk (i : Fin 3) := congrArg (fun f : ∀ j, Fin (![α, 2, 2] j + 1) ↦ (f i).val) heq
    have h0 := hk 0; have h1 := hk 1; have h2 := hk 2
    have hr₁ := Nat.mod_lt k₁.val (by decide : 0 < 4)
    have hr₂ := Nat.mod_lt k₂.val (by decide : 0 < 4)
    have ht₁ : k₁.val / 4 < α := (by have := k₁.isLt; omega)
    have ht₂ : k₂.val / 4 < α := (by have := k₂.isLt; omega)
    dsimp only [k34aTarget] at h0 h1 h2; split_ifs at h0 h1 h2 <;>
      simp only [gridVert22] at h0 h1 h2 <;>
      first | omega | exact hne (congrArg Sum.inr (Fin.ext (by omega)))

private lemma k34a_adj_zero_one {α x : ℕ} (hx : x ≤ α) (i : Fin 3) :
    ∃ u ∈ k34aBranch α (.inl i), (Combinatorics.Grid.gridGraph ![α, 2, 2]).Adj u
      (gridVert22 α x 0 1 hx (Nat.zero_le 2) (Nat.le_succ 1)) := by
  fin_cases i
  · exact ⟨gridVert22 α x 1 1 hx (Nat.le_succ 1) (Nat.le_succ 1), ⟨rfl, rfl⟩,
      grid22_adj_y hx (Nat.le_succ 1) (Nat.zero_le 2) (Nat.le_succ 1) (Or.inr rfl)⟩
  · exact ⟨gridVert22 α x 0 0 hx (Nat.zero_le 2) (Nat.zero_le 2), Or.inl ⟨rfl, rfl⟩,
      grid22_adj_z hx (Nat.zero_le 2) (Nat.zero_le 2) (Nat.le_succ 1) (Or.inl rfl)⟩
  · exact ⟨gridVert22 α x 0 2 hx (Nat.zero_le 2) le_rfl, Or.inl ⟨rfl, rfl⟩,
      grid22_adj_z hx (Nat.zero_le 2) le_rfl (Nat.le_succ 1) (Or.inr rfl)⟩
private lemma k34aBranch_adj_inl_inr (α : ℕ) (i : Fin 3) (k : Fin (4 * α)) :
    ∃ x ∈ k34aBranch α (.inl i), ∃ y ∈ k34aBranch α (.inr k),
      (Combinatorics.Grid.gridGraph ![α, 2, 2]).Adj x y := by
  suffices h : ∃ u ∈ k34aBranch α (.inl i),
      (Combinatorics.Grid.gridGraph ![α, 2, 2]).Adj u (k34aTarget α k) from
    let ⟨u, hu, hadj⟩ := h; ⟨u, hu, k34aTarget α k, Set.mem_singleton _, hadj⟩
  have hr : k.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have ht : k.val / 4 < α := (by have := k.isLt; omega); have hts : k.val / 4 + 1 ≤ α := ht
  let l1 := Nat.le_succ 1; let z2 := Nat.zero_le 2
  interval_cases hr' : k.val % 4
  · obtain ⟨u, hu, hadj⟩ := k34a_adj_zero_one ht.le i
    exact ⟨u, hu, by convert hadj using 1; dsimp only [k34aTarget]; simp [hr']⟩
  · rw [show k34aTarget α k = gridVert22 α (k.val / 4 + 1) 1 0 hts l1 z2 by
      dsimp only [k34aTarget]; simp [hr']]; fin_cases i
    · exact ⟨_, ⟨rfl, rfl⟩, grid22_adj_z hts l1 l1 z2 (Or.inr rfl)⟩
    · exact ⟨_, Or.inl ⟨rfl, rfl⟩, grid22_adj_y hts z2 l1 z2 (Or.inl rfl)⟩
    · exact ⟨_, Or.inr (Or.inr ⟨by change 1 ≤ k.val / 4 + 1; omega, rfl, rfl⟩),
        grid22_adj_y hts le_rfl l1 z2 (Or.inr rfl)⟩
  · rw [show k34aTarget α k = gridVert22 α (k.val / 4) 1 2 ht.le l1 le_rfl by
      dsimp only [k34aTarget]; simp [hr']]; fin_cases i
    · exact ⟨_, ⟨rfl, rfl⟩, grid22_adj_z ht.le l1 l1 le_rfl (Or.inl rfl)⟩
    · exact ⟨_, Or.inr (Or.inr ⟨ht, rfl, rfl⟩),
        grid22_adj_y ht.le le_rfl l1 le_rfl (Or.inr rfl)⟩
    · exact ⟨_, Or.inl ⟨rfl, rfl⟩, grid22_adj_y ht.le z2 l1 le_rfl (Or.inl rfl)⟩
  · by_cases ht0 : k.val / 4 = 0
    · obtain ⟨u, hu, hadj⟩ := k34a_adj_zero_one le_rfl i
      exact ⟨u, hu, by convert hadj using 1; dsimp only [k34aTarget]; simp [hr', ht0]⟩
    · rw [show k34aTarget α k = gridVert22 α (k.val / 4) 2 1 ht.le le_rfl l1 by
        dsimp only [k34aTarget]; simp [hr', ht0]]; fin_cases i
      · exact ⟨_, ⟨rfl, rfl⟩, grid22_adj_y ht.le l1 le_rfl l1 (Or.inl rfl)⟩
      · exact ⟨_, Or.inr (Or.inr ⟨ht, rfl, rfl⟩),
          grid22_adj_z ht.le le_rfl le_rfl l1 (Or.inr rfl)⟩
      · exact ⟨_, Or.inr (Or.inr ⟨by change 1 ≤ k.val / 4; omega, rfl, rfl⟩),
          grid22_adj_z ht.le le_rfl z2 l1 (Or.inl rfl)⟩

/-- `K_{3, 4α}` is a minor of `G(α, 2, 2)` for `1 ≤ α` (Figure `fig:Da22-contract-to-K3,4a`). -/
theorem isMinor_k3_4a_gridGraph (α : ℕ) (hα : 1 ≤ α) :
    SimpleGraph.IsMinor (completeBipartiteGraph (Fin 3) (Fin (4 * α)))
      (Combinatorics.Grid.gridGraph ![α, 2, 2]) := by
  refine ⟨k34aBranch α, k34aBranch_nonempty α, k34aBranch_connected α hα,
    k34aBranch_disjoint α hα, ?_⟩
  rintro (i | k) (i' | k') hadj
  · simp at hadj
  · exact k34aBranch_adj_inl_inr α i k'
  · obtain ⟨x, hx, y, hy, hxy⟩ := k34aBranch_adj_inl_inr α i' k; exact ⟨y, hy, x, hx, hxy.symm⟩
  · simp at hadj

/-- Bipartite Euler genus lower bound `α ≤ γ(K_{3, 4α})` for `1 ≤ α`. -/
theorem le_graphGenus_completeBipartiteGraph_three (α : ℕ) (hα : 1 ≤ α) :
    α ≤ (completeBipartiteGraph (Fin 3) (Fin (4 * α))).graphGenus := by
  classical
  have hV : 3 ≤ Fintype.card (Fin 3 ⊕ Fin (4 * α)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; linarith
  have hE : (completeBipartiteGraph (Fin 3) (Fin (4 * α))).edgeFinset.card = 12 * α := by
    have h := @SimpleGraph.encard_edgeSet_completeBipartiteGraph (Fin 3) (Fin (4 * α))
    rw [← SimpleGraph.coe_edgeFinset, Set.encard_coe_eq_coe_finsetCard] at h
    simp only [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, Fintype.card_fin] at h
    norm_cast at h; omega
  have heul := SimpleGraph.card_edgeFinset_add_four_le_of_isBipartite_of_graphGenus _
    (SimpleGraph.IsBipartite.completeBipartiteGraph (Fin 3) (Fin (4 * α))) hV
  rw [hE, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at heul; omega

/-- Genus lower bound `α ≤ γ(G(α, 2, 2))` for `1 ≤ α` (Theorem `thm:Da22`). -/
theorem le_graphGenus_gridGraph_da_two_two (α : ℕ) (hα : 1 ≤ α) :
    α ≤ (Combinatorics.Grid.gridGraph ![α, 2, 2]).graphGenus :=
  (le_graphGenus_completeBipartiteGraph_three α hα).trans
    (isMinor_k3_4a_gridGraph α hα).graphGenus_le

end K3_4a

end Papers.arxiv_2104_12270

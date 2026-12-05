module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Hertz, Anaelle Hertz, Hadrien Mélot,
   "Using Graph Theory to Derive Inequalities for the Bell Numbers", arXiv:2104.00552,
   https://arxiv.org/abs/2104.00552. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.TailTriangle
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Contraction
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Cycles
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.DisjointUnion
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Families
import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2104_00552.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Tadpole Graphs $H_{n,r}$ and Linear Decompositions for `arXiv:2104.00552`

This module defines the tadpole (lollipop) graph $H_{n,r}$ (`tadpoleGraph n r`) obtained by joining
one endpoint of $P_r$ to one vertex of $C_n$, establishes its deletion-contraction and
leaf-attachment recurrences, proves monotonicity of $\mathcal{A}(H_{3,r} \oplus_g p K_1)$ and
path/cycle deletion bounds, and proves both Lemma `lem:16` (in its repaired unit-coefficient form)
and Lemma `lem:15` of Hertz–Hertz–Mélot (`arXiv:2104.00552`).

## Main declarations

* `Papers.arxiv_2104_00552.tadpoleGraph`: the tadpole graph $H_{n, r}$ on `Fin n ⊕ Fin r`.
* `Papers.arxiv_2104_00552.isoTadpoleZero`, `Papers.arxiv_2104_00552.isoTadpoleThree`:
  canonical isomorphisms $H_{n, 0} \simeq_g C_n$ and $H_{3, r} \simeq_g Q_{3 + r}$.
* `Papers.arxiv_2104_00552.graphicalBell_tadpoleGraph_three_sum`,
  `Papers.arxiv_2104_00552.graphicalTwoBell_tadpoleGraph_three_sum`,
  `Papers.arxiv_2104_00552.graphicalBell_tadpoleGraph_sum_of_four_le`,
  `Papers.arxiv_2104_00552.graphicalTwoBell_tadpoleGraph_sum_of_four_le`: deletion-contraction
  identities for $H_{n,r} \oplus_g H$.
* `Papers.arxiv_2104_00552.lem_sixteen_repaired`,
  `Papers.arxiv_2104_00552.graphicalBell_tadpoleGraph_sum_bot_of_odd`,
  `Papers.arxiv_2104_00552.graphicalTwoBell_tadpoleGraph_sum_bot_of_odd`,
  `Papers.arxiv_2104_00552.graphicalBell_tadpoleGraph_sum_bot_of_even`,
  `Papers.arxiv_2104_00552.graphicalTwoBell_tadpoleGraph_sum_bot_of_even`: repaired linear
  expansion of $H_{n, r} \oplus_g p K_1$ in terms of $H_{3, i} \oplus_g p K_1$ (and $P_{2+r}$).
* `Papers.arxiv_2104_00552.lem_fifteen`: two-step leaf-attachment expansion of
  $C_n \oplus_g (p + 2) K_1$.

## Source correspondence

* Section 3 (`H_{n,r}` definition): `tadpoleGraph`, `isoTadpoleZero`, `isoTadpoleThree`.
* `lem:16`: `lem_sixteen_repaired` (and parity specializations).
* `lem:15`: `lem_fifteen`.

## Formalization Notes

* `lem:16` in `arXiv:2104.00552` states binomial coefficients $\binom{(n-3)/2}{i}$ (for odd $n$)
  and $\binom{(n-4)/2}{i}$ (for even $n$), whereas the paper's two-step recurrence actually yields
  all coefficients equal to $1$ (`lem_sixteen_repaired`; see `Errata`).
-/

@[expose] public section

open scoped Nat Finset

namespace Papers.arxiv_2104_00552

section TadpoleDef

/-- The tadpole graph $H_{n, r}$ on `Fin n ⊕ Fin r`, linking vertex `0` of `cycleGraph n` to
vertex `0` of `pathGraph r`. -/
def tadpoleGraph (n r : ℕ) : SimpleGraph (Fin n ⊕ Fin r) where
  Adj x y := match x, y with
    | .inl a, .inl b => (SimpleGraph.cycleGraph n).Adj a b
    | .inr i, .inr j => (SimpleGraph.pathGraph r).Adj i j
    | .inl a, .inr i => a.val = 0 ∧ i.val = 0
    | .inr i, .inl a => a.val = 0 ∧ i.val = 0
  symm.symm x y h := by
    rcases x with a | i <;> rcases y with b | j
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm
  loopless.irrefl x h := by
    rcases x with a | i
    · exact (SimpleGraph.cycleGraph n).loopless.irrefl a h
    · exact (SimpleGraph.pathGraph r).loopless.irrefl i h

/-- Decidable adjacency instance for `tadpoleGraph`. -/
instance instDecidableRelTadpoleGraph (n r : ℕ) : DecidableRel (tadpoleGraph n r).Adj
  | .inl _, .inl _ => inferInstanceAs (Decidable ((SimpleGraph.cycleGraph n).Adj _ _))
  | .inr _, .inr _ => inferInstanceAs (Decidable ((SimpleGraph.pathGraph r).Adj _ _))
  | .inl _, .inr _ => inferInstanceAs (Decidable (_ ∧ _))
  | .inr _, .inl _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Definitional expansion of `tadpoleGraph`. -/
theorem tadpoleGraph_def (n r : ℕ) :
    tadpoleGraph n r =
      { Adj := fun x y ↦ match x, y with
          | .inl a, .inl b => (SimpleGraph.cycleGraph n).Adj a b
          | .inr i, .inr j => (SimpleGraph.pathGraph r).Adj i j
          | .inl a, .inr i => a.val = 0 ∧ i.val = 0
          | .inr i, .inl a => a.val = 0 ∧ i.val = 0
        symm.symm := fun x y h ↦ by
          rcases x with a | i <;> rcases y with b | j
          · exact h.symm
          · exact h
          · exact h
          · exact h.symm
        loopless.irrefl := fun x h ↦ by
          rcases x with a | i
          · exact (SimpleGraph.cycleGraph n).loopless.irrefl a h
          · exact (SimpleGraph.pathGraph r).loopless.irrefl i h } :=
  rfl

/-- Adjacency characterization of `tadpoleGraph` on `Sum.inl` vertices. -/
@[simp, grind =]
theorem tadpoleGraph_adj_inl_inl {n r : ℕ} {a b : Fin n} :
    (tadpoleGraph n r).Adj (.inl a) (.inl b) ↔ (SimpleGraph.cycleGraph n).Adj a b :=
  Iff.rfl

/-- Adjacency characterization of `tadpoleGraph` on `Sum.inr` vertices. -/
@[simp, grind =]
theorem tadpoleGraph_adj_inr_inr {n r : ℕ} {i j : Fin r} :
    (tadpoleGraph n r).Adj (.inr i) (.inr j) ↔ (SimpleGraph.pathGraph r).Adj i j :=
  Iff.rfl

/-- Adjacency characterization of `tadpoleGraph` between `Sum.inl` and `Sum.inr`. -/
@[simp, grind =]
theorem tadpoleGraph_adj_inl_inr {n r : ℕ} {a : Fin n} {i : Fin r} :
    (tadpoleGraph n r).Adj (.inl a) (.inr i) ↔ a.val = 0 ∧ i.val = 0 :=
  Iff.rfl

/-- Adjacency characterization of `tadpoleGraph` between `Sum.inr` and `Sum.inl`. -/
@[simp, grind =]
theorem tadpoleGraph_adj_inr_inl {n r : ℕ} {i : Fin r} {a : Fin n} :
    (tadpoleGraph n r).Adj (.inr i) (.inl a) ↔ a.val = 0 ∧ i.val = 0 :=
  Iff.rfl

/-- Canonical graph isomorphism $H_{n, 0} \simeq_g C_n$. -/
def isoTadpoleZero (n : ℕ) : tadpoleGraph n 0 ≃g SimpleGraph.cycleGraph n where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv := by rintro (a | i); exacts [rfl, Fin.elim0 i]
  right_inv _ := rfl
  map_rel_iff' := by
    rintro (a | i) <;> rintro (b | j)
    · rfl
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i

@[simp]
theorem isoTadpoleZero_apply_inl (n : ℕ) (a : Fin n) :
    isoTadpoleZero n (.inl a) = a := rfl

@[simp]
theorem isoTadpoleZero_symm_apply (n : ℕ) (a : Fin n) :
    (isoTadpoleZero n).symm a = .inl a := rfl

/-- Canonical graph isomorphism $H_{3, r} \simeq_g Q_{3 + r}$ (`SimpleGraph.tailTriangleGraph`). -/
def isoTadpoleThree (r : ℕ) :
    tadpoleGraph 3 r ≃g SimpleGraph.tailTriangleGraph (3 + r) where
  toFun :=
    Sum.elim
      (fun a ↦ if a.val = 0 then ⟨2, by omega⟩
        else if a.val = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩)
      (fun j ↦ ⟨j.val + 3, by omega⟩)
  invFun x :=
    if h : x.val < 3 then
      .inl (if x.val = 2 then ⟨0, by omega⟩
        else if x.val = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩)
    else .inr ⟨x.val - 3, by omega⟩
  left_inv := by
    rintro (a | j)
    · fin_cases a <;> simp
    · have hj : ¬ j.val + 3 < 3 := by omega
      simp [hj]
  right_inv x := by
    by_cases hx : x.val < 3
    · apply Fin.ext
      rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · simp [h2]
    · simp only [hx, ↓reduceDIte, Sum.elim_inr]
      apply Fin.ext
      dsimp
      omega
  map_rel_iff' {x y} := by
    rcases x with a | i <;> rcases y with b | j
    · fin_cases a <;> fin_cases b <;>
        (simp only [Equiv.coe_fn_mk, Sum.elim_inl, SimpleGraph.tailTriangleGraph_adj,
          SimpleGraph.pathGraph_adj, tadpoleGraph_adj_inl_inl, apply_ite Fin.val]
         decide)
    · rcases (by omega : a.val = 0 ∨ a.val = 1 ∨ a.val = 2) with ha | ha | ha
      · simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, SimpleGraph.tailTriangleGraph_adj,
          SimpleGraph.pathGraph_adj, tadpoleGraph_adj_inl_inr, ha, ↓reduceIte, true_and]
        omega
      · simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, SimpleGraph.tailTriangleGraph_adj,
          SimpleGraph.pathGraph_adj, tadpoleGraph_adj_inl_inr, ha, one_ne_zero, ↓reduceIte,
          false_and, iff_false]
        omega
      · simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, SimpleGraph.tailTriangleGraph_adj,
          SimpleGraph.pathGraph_adj, tadpoleGraph_adj_inl_inr, ha,
          (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, false_and, iff_false]
        omega
    · rcases (by omega : b.val = 0 ∨ b.val = 1 ∨ b.val = 2) with hb | hb | hb
      · simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, SimpleGraph.tailTriangleGraph_adj,
          SimpleGraph.pathGraph_adj, tadpoleGraph_adj_inr_inl, hb, ↓reduceIte, true_and]
        omega
      · simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, SimpleGraph.tailTriangleGraph_adj,
          SimpleGraph.pathGraph_adj, tadpoleGraph_adj_inr_inl, hb, one_ne_zero, ↓reduceIte,
          false_and, iff_false]
        omega
      · simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, SimpleGraph.tailTriangleGraph_adj,
          SimpleGraph.pathGraph_adj, tadpoleGraph_adj_inr_inl, hb,
          (by decide : (2 : ℕ) ≠ 0), (by decide : (2 : ℕ) ≠ 1), ↓reduceIte, false_and, iff_false]
        omega
    · simp only [Equiv.coe_fn_mk, Sum.elim_inr, SimpleGraph.tailTriangleGraph_adj,
        SimpleGraph.pathGraph_adj, tadpoleGraph_adj_inr_inr]
      omega

@[simp]
theorem isoTadpoleThree_apply_inl (r : ℕ) (a : Fin 3) :
    isoTadpoleThree r (.inl a) =
      if a.val = 0 then ⟨2, by omega⟩
      else if a.val = 1 then ⟨0, by omega⟩ else ⟨1, by omega⟩ := rfl

@[simp]
theorem isoTadpoleThree_apply_inr (r : ℕ) (j : Fin r) :
    isoTadpoleThree r (.inr j) = ⟨j.val + 3, by omega⟩ := rfl

end TadpoleDef

section Helpers

private def isoSumCongr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) :
    (G₁ ⊕g H₁) ≃g (G₂ ⊕g H₂) where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {x y} := by
    rcases x with x | x <;> rcases y with y | y
    · exact e₁.map_rel_iff
    · simp
    · simp
    · exact e₂.map_rel_iff

private lemma deleteEdges_sum_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (u v : V) :
    (G ⊕g H).deleteEdges {s(Sum.inl u, Sum.inl v)} = G.deleteEdges {s(u, v)} ⊕g H := by
  ext x y
  rcases x with a | i <;> rcases y with b | j
  · simp [SimpleGraph.deleteEdges_adj]
  · simp [SimpleGraph.deleteEdges_adj]
  · simp [SimpleGraph.deleteEdges_adj]
  · simp [SimpleGraph.deleteEdges_adj]

private lemma graphicalBell_eq_sum_range_of_card_le {V : Type*} [Finite V] (G : SimpleGraph V)
    {N : ℕ} (hN : Nat.card V ≤ N) :
    G.graphicalBell = ∑ k ∈ Finset.range (N + 1), G.colorPartitionCount k := by
  rw [SimpleGraph.graphicalBell_eq_sum_colorPartitionCount]
  have hsplit : N + 1 = (Nat.card V + 1) + (N - Nat.card V) := by omega
  have hzero : ∑ k ∈ Finset.range (N - Nat.card V),
      G.colorPartitionCount (Nat.card V + 1 + k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ SimpleGraph.colorPartitionCount_eq_zero_of_lt (by omega)
  conv_rhs => rw [hsplit, Finset.sum_range_add, hzero, add_zero]

private lemma graphicalTwoBell_eq_sum_range_of_card_le {V : Type*} [Finite V] (G : SimpleGraph V)
    {N : ℕ} (hN : Nat.card V ≤ N) :
    G.graphicalTwoBell = ∑ k ∈ Finset.range (N + 1), k * G.colorPartitionCount k := by
  rw [SimpleGraph.graphicalTwoBell_eq_sum_mul_colorPartitionCount]
  have hsplit : N + 1 = (Nat.card V + 1) + (N - Nat.card V) := by omega
  have hzero : ∑ k ∈ Finset.range (N - Nat.card V),
      (Nat.card V + 1 + k) * G.colorPartitionCount (Nat.card V + 1 + k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [SimpleGraph.colorPartitionCount_eq_zero_of_lt (by omega), mul_zero]
  conv_rhs => rw [hsplit, Finset.sum_range_add, hzero, add_zero]

private def isoSumInduceComplLeft {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (v₀ : V) :
    ((G ⊕g H).induce ({Sum.inl v₀}ᶜ : Set (V ⊕ W))) ≃g
      (G.induce ({v₀}ᶜ : Set V)) ⊕g H where
  toFun := fun
    | ⟨.inl a, ha⟩ => .inl ⟨a, fun h ↦ ha (congrArg Sum.inl h)⟩
    | ⟨.inr b, _⟩ => .inr b
  invFun := fun
    | .inl a => ⟨.inl a.1, fun h ↦ a.2 (Sum.inl.inj h)⟩
    | .inr b => ⟨.inr b, Sum.inr_ne_inl⟩
  left_inv := by rintro ⟨a | b, _⟩ <;> rfl
  right_inv := by rintro (⟨a, _⟩ | b) <;> rfl
  map_rel_iff' {x y} := by rcases x with ⟨a₁ | b₁, _⟩ <;> rcases y with ⟨a₂ | b₂, _⟩ <;> simp

private def isoPathInduceComplLast (n : ℕ) :
    ((SimpleGraph.pathGraph (n + 1)).induce ({Fin.last n}ᶜ : Set (Fin (n + 1)))) ≃g
      SimpleGraph.pathGraph n where
  toFun x := ⟨x.1.val, by
    have hlt := x.1.isLt
    have hne : x.1.val ≠ n := fun h ↦ x.2 (Fin.ext (h.trans (Fin.val_last n).symm))
    omega⟩
  invFun y := ⟨y.castSucc, (Fin.castSucc_lt_last y).ne⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]
    rfl

private def isoCycleThreeInduceComplTwo :
    ((SimpleGraph.cycleGraph 3).induce ({(2 : Fin 3)}ᶜ : Set (Fin 3))) ≃g
      SimpleGraph.pathGraph 2 where
  toFun x := ⟨x.1.val, by
    have hlt := x.1.isLt
    have hne : x.1.val ≠ 2 := fun h ↦ x.2 (Fin.ext (by simpa using h))
    omega⟩
  invFun y := ⟨y.castSucc, fun h ↦ by
    have hv := congrArg Fin.val h
    rw [Fin.val_castSucc] at hv
    have hy := y.isLt
    change y.val = 2 at hv
    omega⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨a, ha⟩
    rcases y with ⟨b, hb⟩
    fin_cases a <;> fin_cases b
    all_goals
      try exact False.elim (ha rfl)
      try exact False.elim (hb rfl)
    all_goals
      simp only [Equiv.coe_fn_mk, SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]
      clear ha hb
      decide

end Helpers

section TadpoleDeletionContraction

private lemma add_one_eq_zero_iff_fin {m : ℕ} (u : Fin (m + 3)) :
    u + 1 = 0 ↔ u = Fin.last (m + 2) := by
  have h1 : (1 : Fin (m + 3)).val = 1 := by simp
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_add, h1, Fin.val_zero] at hv
    have hu : u.val < m + 3 := u.isLt
    have hu_eq : u.val = m + 2 := by
      rcases lt_or_eq_of_le (by omega : u.val ≤ m + 2) with hlt | heq
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · exact heq
    exact Fin.ext (hu_eq.trans (Fin.val_last (m + 2)).symm)
  · intro h
    subst h
    apply Fin.ext
    change (Fin.last (m + 2) + 1).val = 0
    rw [Fin.val_add, h1, Fin.val_last, show m + 2 + 1 = m + 3 by omega, Nat.mod_self]

private lemma add_one_val_of_ne_last {m : ℕ} {u : Fin (m + 3)} (hu : u ≠ Fin.last (m + 2)) :
    (u + 1).val = u.val + 1 := by
  have h1 : (1 : Fin (m + 3)).val = 1 := by simp
  have hne : u.val ≠ m + 2 := fun h ↦ hu (Fin.ext (h.trans (Fin.val_last (m + 2)).symm))
  have hlt : u.val < m + 3 := u.isLt
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]

private lemma cycleGraph_adj_iff_val {m : ℕ} (x y : Fin (m + 3)) :
    (SimpleGraph.cycleGraph (m + 3)).Adj x y ↔
      (x.val + 1 = y.val ∨ (x.val = m + 2 ∧ y.val = 0)) ∨
      (y.val + 1 = x.val ∨ (y.val = m + 2 ∧ x.val = 0)) := by
  constructor
  · intro h
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
    · left
      by_cases hx : x = Fin.last (m + 2)
      · right
        rw [hx, (add_one_eq_zero_iff_fin (Fin.last (m + 2))).2 rfl, Fin.val_last, Fin.val_zero]
        exact ⟨rfl, rfl⟩
      · left
        exact (add_one_val_of_ne_last hx).symm
    · right
      by_cases hy : y = Fin.last (m + 2)
      · right
        rw [hy, (add_one_eq_zero_iff_fin (Fin.last (m + 2))).2 rfl, Fin.val_last, Fin.val_zero]
        exact ⟨rfl, rfl⟩
      · left
        exact (add_one_val_of_ne_last hy).symm
  · intro h
    rcases h with (hxy | ⟨hx, hy⟩) | (hyx | ⟨hy, hx⟩)
    · have hy_eq : y = x + 1 := Fin.ext (by
        have hlt : x.val + 1 < m + 3 := hxy ▸ y.isLt
        rw [add_one_val_of_ne_last (fun hx ↦ by
          have := (congrArg Fin.val hx).trans (Fin.val_last _)
          omega)]
        exact hxy.symm)
      exact hy_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) x
    · have hx_eq : x = Fin.last (m + 2) := Fin.ext (hx.trans (Fin.val_last _).symm)
      have hy_eq : y = x + 1 := by
        rw [hx_eq, (add_one_eq_zero_iff_fin (Fin.last (m + 2))).2 rfl]
        exact Fin.ext hy
      exact hy_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) x
    · have hx_eq : x = y + 1 := Fin.ext (by
        have hlt : y.val + 1 < m + 3 := hyx ▸ x.isLt
        rw [add_one_val_of_ne_last (fun hy ↦ by
          have := (congrArg Fin.val hy).trans (Fin.val_last _)
          omega)]
        exact hyx.symm)
      exact (hx_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) y).symm
    · have hy_eq : y = Fin.last (m + 2) := Fin.ext (hy.trans (Fin.val_last _).symm)
      have hx_eq : x = y + 1 := by
        rw [hy_eq, (add_one_eq_zero_iff_fin (Fin.last (m + 2))).2 rfl]
        exact Fin.ext hx
      exact (hx_eq ▸ TauCeti.cycleGraph_adj_add_one (by omega) y).symm

private lemma tadpoleGraph_adj_zero_last {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    (tadpoleGraph n r).Adj (.inl ⟨0, by omega⟩) (.inl ⟨n - 1, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [tadpoleGraph_adj_inl_inl, cycleGraph_adj_iff_val]
  right; right; exact ⟨rfl, rfl⟩

private lemma cycleGraph_adj_and_ne_zero_last {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    ((SimpleGraph.cycleGraph n).Adj a b ∧
      s(a, b) ≠ s((⟨0, by omega⟩ : Fin n), (⟨n - 1, by omega⟩ : Fin n))) ↔
      a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h0 : (⟨0, by omega⟩ : Fin (m + 3)) = 0 := Fin.ext rfl
  have hl : (⟨m + 3 - 1, by omega⟩ : Fin (m + 3)) = Fin.last (m + 2) :=
    Fin.ext (by simp [Fin.val_last])
  rw [h0, hl]
  have h := congrArg (fun G : SimpleGraph (Fin (m + 3)) ↦ G.Adj a b)
    (SimpleGraph.deleteEdges_cycleGraph_zero_last m)
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, SimpleGraph.pathGraph_adj] at h
  exact h.to_iff

private def isoTadpoleDeleteEdge {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    (tadpoleGraph n r).deleteEdges {s(.inl ⟨0, by omega⟩, .inl ⟨n - 1, by omega⟩)} ≃g
      SimpleGraph.pathGraph (n + r) where
  toFun :=
    Sum.elim
      (fun a ↦ ⟨r + a.val, by omega⟩)
      (fun j ↦ ⟨r - 1 - j.val, by omega⟩)
  invFun k :=
    if h : k.val < r then .inr ⟨r - 1 - k.val, by omega⟩
    else .inl ⟨k.val - r, by omega⟩
  left_inv := by
    rintro (a | j)
    · have h : ¬ r + a.val < r := by omega
      simp [h]
    · have hj : j.val < r := j.isLt
      have h : r - 1 - j.val < r := by omega
      dsimp only [Sum.elim]
      simp only [h, ↓reduceDIte]
      apply congrArg Sum.inr
      apply Fin.ext
      dsimp
      omega
  right_inv k := by
    by_cases hk : k.val < r
    · simp only [hk, ↓reduceDIte, Sum.elim_inr]
      apply Fin.ext
      dsimp
      omega
    · simp only [hk, ↓reduceDIte, Sum.elim_inl]
      apply Fin.ext
      dsimp
      omega
  map_rel_iff' {x y} := by
    rcases x with a | i <;> rcases y with b | j
    · simp only [Equiv.coe_fn_mk, Sum.elim_inl, SimpleGraph.pathGraph_adj,
        SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, tadpoleGraph_adj_inl_inl]
      have hs : s((Sum.inl a : Fin n ⊕ Fin r), Sum.inl b) =
          s(Sum.inl ⟨0, by omega⟩, Sum.inl ⟨n - 1, by omega⟩) ↔
          s(a, b) = s((⟨0, by omega⟩ : Fin n), (⟨n - 1, by omega⟩ : Fin n)) := by
        simp
      rw [hs]
      change _ ↔ (SimpleGraph.cycleGraph n).Adj a b ∧
        s(a, b) ≠ s((⟨0, by omega⟩ : Fin n), (⟨n - 1, by omega⟩ : Fin n))
      rw [cycleGraph_adj_and_ne_zero_last hn a b]
      omega
    · simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, SimpleGraph.pathGraph_adj,
        SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, tadpoleGraph_adj_inl_inr]
      have hs : s((Sum.inl a : Fin n ⊕ Fin r), Sum.inr j) ≠
          s(Sum.inl ⟨0, by omega⟩, Sum.inl ⟨n - 1, by omega⟩) := by
        simp
      simp only [hs, not_false_eq_true, and_true]
      omega
    · simp only [Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl, SimpleGraph.pathGraph_adj,
        SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, tadpoleGraph_adj_inr_inl]
      have hs : s((Sum.inr i : Fin n ⊕ Fin r), Sum.inl b) ≠
          s(Sum.inl ⟨0, by omega⟩, Sum.inl ⟨n - 1, by omega⟩) := by
        simp
      simp only [hs, not_false_eq_true, and_true]
      omega
    · simp only [Equiv.coe_fn_mk, Sum.elim_inr, SimpleGraph.pathGraph_adj,
        SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, tadpoleGraph_adj_inr_inr]
      have hs : s((Sum.inr i : Fin n ⊕ Fin r), Sum.inr j) ≠
          s(Sum.inl ⟨0, by omega⟩, Sum.inl ⟨n - 1, by omega⟩) := by
        simp
      simp only [hs, not_false_eq_true, and_true]
      omega

private def isoTadpoleThreeMerge (r : ℕ) :
    (tadpoleGraph 3 r).mergeVertices (.inl 0) (.inl (Fin.last 2)) ≃g
      SimpleGraph.pathGraph (2 + r) where
  toFun x :=
    match x.1 with
    | .inl a => if a.val = 0 then ⟨r, by omega⟩ else ⟨r + 1, by omega⟩
    | .inr j => ⟨r - 1 - j.val, by omega⟩
  invFun k :=
    if h : k.val < r then ⟨.inr ⟨r - 1 - k.val, by omega⟩, Sum.inr_ne_inl⟩
    else if k.val = r then ⟨.inl 0, by simp [Fin.ext_iff]⟩
    else ⟨.inl 1, by simp [Fin.ext_iff]⟩
  left_inv x := by
    rcases x with ⟨a | j, hx⟩
    · fin_cases a
      · simp
      · simp [show ¬ r + 1 < r by omega]
      · exact False.elim (hx rfl)
    · have h : r - 1 - j.val < r := by omega
      simp only [h, ↓reduceDIte]
      apply Subtype.ext
      apply congrArg Sum.inr
      apply Fin.ext
      dsimp
      omega
  right_inv k := by
    apply Fin.ext
    dsimp
    by_cases hk : k.val < r
    · simp [hk]
      omega
    · by_cases hkr : k.val = r
      · simp [hkr]
      · have : k.val = r + 1 := by omega
        simp [this]
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]
    have h02 : (Sum.inl 0 : Fin 3 ⊕ Fin r) ≠ Sum.inl (Fin.last 2) := by simp [Fin.ext_iff]
    rcases x with ⟨a | i, ha⟩ <;> rcases y with ⟨b | j, hb⟩
    · fin_cases a <;> fin_cases b
      · simp
      · conv_rhs =>
          rw [show (⟨_, ha⟩ : {z : Fin 3 ⊕ Fin r // z ≠ Sum.inl (Fin.last 2)}) = ⟨Sum.inl 0, h02⟩
              from Subtype.ext (by simp),
            SimpleGraph.mergeVertices_adj_left h02 (by simp)]
        simp only [SimpleGraph.pathGraph_adj, tadpoleGraph_adj_inl_inl, one_ne_zero, ↓reduceIte,
          true_or]
        exact iff_of_true trivial (by decide)
      · exact False.elim (hb rfl)
      · conv_rhs =>
          rw [show (⟨_, hb⟩ : {z : Fin 3 ⊕ Fin r // z ≠ Sum.inl (Fin.last 2)}) = ⟨Sum.inl 0, h02⟩
              from Subtype.ext (by simp),
            SimpleGraph.mergeVertices_adj_right h02 (by simp)]
        simp only [SimpleGraph.pathGraph_adj, tadpoleGraph_adj_inl_inl, one_ne_zero, ↓reduceIte,
          or_true]
        exact iff_of_true trivial (by decide)
      · simp
      · exact False.elim (hb rfl)
      · exact False.elim (ha rfl)
      · exact False.elim (ha rfl)
      · exact False.elim (ha rfl)
    · fin_cases a
      · conv_rhs =>
          rw [show (⟨_, ha⟩ : {z : Fin 3 ⊕ Fin r // z ≠ Sum.inl (Fin.last 2)}) = ⟨Sum.inl 0, h02⟩
              from Subtype.ext (by simp),
            SimpleGraph.mergeVertices_adj_left h02 Sum.inr_ne_inl]
        simp only [Fin.val_zero, Fin.val_last, ↓reduceIte, SimpleGraph.pathGraph_adj,
          tadpoleGraph_adj_inl_inr]
        have hlt : j.val < r := j.isLt
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · simp [hj0]; omega
        · have hne : j.val ≠ 0 := by omega
          simp only [hne, and_false, or_self, iff_false]
          omega
      · conv_rhs => rw [SimpleGraph.mergeVertices_adj_of_ne (by simp) Sum.inr_ne_inl]
        simp only [one_ne_zero, ↓reduceIte, SimpleGraph.pathGraph_adj,
          tadpoleGraph_adj_inl_inr, false_and, iff_false]
        have hlt : j.val < r := j.isLt
        omega
      · exact False.elim (ha rfl)
    · fin_cases b
      · conv_rhs =>
          rw [show (⟨_, hb⟩ : {z : Fin 3 ⊕ Fin r // z ≠ Sum.inl (Fin.last 2)}) = ⟨Sum.inl 0, h02⟩
              from Subtype.ext (by simp),
            SimpleGraph.mergeVertices_adj_right h02 Sum.inr_ne_inl]
        simp only [Fin.val_zero, Fin.val_last, ↓reduceIte, SimpleGraph.pathGraph_adj,
          tadpoleGraph_adj_inr_inl]
        have hlt : i.val < r := i.isLt
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · simp [hi0]; omega
        · have hne : i.val ≠ 0 := by omega
          simp only [hne, and_false, or_self, iff_false]
          omega
      · conv_rhs => rw [SimpleGraph.mergeVertices_adj_of_ne Sum.inr_ne_inl (by simp)]
        simp only [one_ne_zero, ↓reduceIte, SimpleGraph.pathGraph_adj,
          tadpoleGraph_adj_inr_inl, false_and, iff_false]
        have hlt : i.val < r := i.isLt
        omega
      · exact False.elim (hb rfl)
    · conv_rhs => rw [SimpleGraph.mergeVertices_adj_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]
      simp only [SimpleGraph.pathGraph_adj, tadpoleGraph_adj_inr_inr]
      omega

private lemma mergeVertices_tadpole_inl {m r : ℕ} {a b : Fin (m + 4)}
    (ha : (Sum.inl a : Fin (m + 4) ⊕ Fin r) ≠ Sum.inl (Fin.last (m + 3)))
    (hb : (Sum.inl b : Fin (m + 4) ⊕ Fin r) ≠ Sum.inl (Fin.last (m + 3))) :
    ((tadpoleGraph (m + 4) r).mergeVertices (.inl 0) (.inl (Fin.last (m + 3)))).Adj
        ⟨.inl a, ha⟩ ⟨.inl b, hb⟩ ↔
      ((SimpleGraph.cycleGraph (m + 4)).mergeVertices 0 (Fin.last (m + 3))).Adj
        ⟨a, fun h ↦ ha (congrArg Sum.inl h)⟩ ⟨b, fun h ↦ hb (congrArg Sum.inl h)⟩ := by
  simp only [SimpleGraph.mergeVertices_adj, ne_eq, Subtype.mk.injEq, Sum.inl.injEq,
    tadpoleGraph_adj_inl_inl]

private def isoTadpoleSuccMergeAux (m r : ℕ) :
    (tadpoleGraph (m + 4) r).mergeVertices (.inl 0) (.inl (Fin.last (m + 3))) ≃g
      tadpoleGraph (m + 3) r where
  toFun
    | ⟨.inl a, ha⟩ => .inl ⟨a.val, by
        have hlt := a.isLt
        have hne : a ≠ Fin.last (m + 3) := fun h ↦ ha (congrArg Sum.inl h)
        have hv : a.val ≠ m + 3 := fun h ↦ hne (Fin.ext (h.trans (Fin.val_last (m + 3)).symm))
        omega⟩
    | ⟨.inr j, _⟩ => .inr j
  invFun :=
    Sum.elim
      (fun a ↦ ⟨.inl a.castSucc, fun h ↦ (Fin.castSucc_lt_last a).ne (Sum.inl.inj h)⟩)
      (fun j ↦ ⟨.inr j, Sum.inr_ne_inl⟩)
  left_inv := by
    rintro ⟨a | j, ha⟩
    · apply Subtype.ext; apply congrArg Sum.inl; exact Fin.ext rfl
    · rfl
  right_inv := by
    rintro (a | j)
    · apply congrArg Sum.inl; exact Fin.ext rfl
    · rfl
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]
    have h0l : (Sum.inl 0 : Fin (m + 4) ⊕ Fin r) ≠ Sum.inl (Fin.last (m + 3)) := by
      simp [Fin.ext_iff]
    have h0l' : (0 : Fin (m + 4)) ≠ Fin.last (m + 3) := by simp [Fin.ext_iff]
    have h0v : (0 : Fin (m + 4)).val = 0 := rfl
    have hlv : (Fin.last (m + 3)).val = m + 3 := Fin.val_last (m + 3)
    rcases x with ⟨a | i, ha⟩ <;> rcases y with ⟨b | j, hb⟩
    · rw [mergeVertices_tadpole_inl]
      have ha_lt : a.val < m + 3 := by
        have h1 := a.isLt
        have h2 : a ≠ Fin.last (m + 3) := fun h ↦ ha (congrArg Sum.inl h)
        have h3 : a.val ≠ m + 3 := fun h ↦ h2 (Fin.ext (h.trans (Fin.val_last (m + 3)).symm))
        omega
      have hb_lt : b.val < m + 3 := by
        have h1 := b.isLt
        have h2 : b ≠ Fin.last (m + 3) := fun h ↦ hb (congrArg Sum.inl h)
        have h3 : b.val ≠ m + 3 := fun h ↦ h2 (Fin.ext (h.trans (Fin.val_last (m + 3)).symm))
        omega
      simp only [tadpoleGraph_adj_inl_inl]
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
      · subst ha0 hb0
        simp
      · conv_rhs =>
          rw [show (⟨a, fun h ↦ ha (congrArg Sum.inl h)⟩ :
              {z : Fin (m + 4) // z ≠ Fin.last (m + 3)}) = ⟨0, h0l'⟩ from Subtype.ext ha0,
            SimpleGraph.mergeVertices_adj_left h0l' hb0]
        subst ha0
        rw [cycleGraph_adj_iff_val, cycleGraph_adj_iff_val, cycleGraph_adj_iff_val]
        have hb0' : b.val ≠ 0 := fun h ↦ hb0 (Fin.ext h)
        dsimp only
        rw [h0v, hlv]
        omega
      · conv_rhs =>
          rw [show (⟨b, fun h ↦ hb (congrArg Sum.inl h)⟩ :
              {z : Fin (m + 4) // z ≠ Fin.last (m + 3)}) = ⟨0, h0l'⟩ from Subtype.ext hb0,
            SimpleGraph.mergeVertices_adj_right h0l' ha0]
        subst hb0
        rw [cycleGraph_adj_iff_val, cycleGraph_adj_iff_val, cycleGraph_adj_iff_val]
        have ha0' : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
        dsimp only
        rw [h0v, hlv]
        omega
      · rw [SimpleGraph.mergeVertices_adj_of_ne ha0 hb0,
          cycleGraph_adj_iff_val, cycleGraph_adj_iff_val]
        have ha0' : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
        have hb0' : b.val ≠ 0 := fun h ↦ hb0 (Fin.ext h)
        dsimp only
        omega
    · by_cases ha0 : a = 0
      · have heq : (⟨Sum.inl a, ha⟩ : {z : Fin (m + 4) ⊕ Fin r //
            z ≠ Sum.inl (Fin.last (m + 3))}) = ⟨Sum.inl 0, h0l⟩ :=
          Subtype.ext (congrArg Sum.inl ha0)
        conv_rhs => rw [heq, SimpleGraph.mergeVertices_adj_left h0l Sum.inr_ne_inl]
        subst ha0
        simp [Fin.val_last]
      · conv_rhs =>
          rw [SimpleGraph.mergeVertices_adj_of_ne (fun h ↦ ha0 (Sum.inl.inj h)) Sum.inr_ne_inl]
        have ha0' : a.val ≠ 0 := fun h ↦ ha0 (Fin.ext h)
        simp [ha0']
    · by_cases hb0 : b = 0
      · have heq : (⟨Sum.inl b, hb⟩ : {z : Fin (m + 4) ⊕ Fin r //
            z ≠ Sum.inl (Fin.last (m + 3))}) = ⟨Sum.inl 0, h0l⟩ :=
          Subtype.ext (congrArg Sum.inl hb0)
        conv_rhs => rw [heq, SimpleGraph.mergeVertices_adj_right h0l Sum.inr_ne_inl]
        subst hb0
        simp [Fin.val_last]
      · conv_rhs =>
          rw [SimpleGraph.mergeVertices_adj_of_ne Sum.inr_ne_inl (fun h ↦ hb0 (Sum.inl.inj h))]
        have hb0' : b.val ≠ 0 := fun h ↦ hb0 (Fin.ext h)
        simp [hb0']
    · conv_rhs => rw [SimpleGraph.mergeVertices_adj_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]
      simp

private lemma tadpoleGraph_three_sum_adj {W : Type*} (r : ℕ) (H : SimpleGraph W) :
    (tadpoleGraph 3 r ⊕g H).Adj (.inl (.inl (0 : Fin 3))) (.inl (.inl (Fin.last 2))) :=
  SimpleGraph.sum_adj_inl.2 (tadpoleGraph_adj_zero_last (n := 3) (by omega) r)

private def isoTadpoleThreeSumDeleteEdge {W : Type*} (r : ℕ) (H : SimpleGraph W) :
    (tadpoleGraph 3 r ⊕g H).deleteEdges
        {s(.inl (.inl (0 : Fin 3)), .inl (.inl (Fin.last 2)))} ≃g
      SimpleGraph.pathGraph (3 + r) ⊕g H := by
  rw [deleteEdges_sum_inl]
  exact isoSumCongr (isoTadpoleDeleteEdge (by omega : 3 ≤ 3) r) SimpleGraph.Iso.refl

private def isoTadpoleThreeSumMerge {W : Type*} (r : ℕ) (H : SimpleGraph W) :
    (tadpoleGraph 3 r ⊕g H).mergeVertices
        (.inl (.inl (0 : Fin 3))) (.inl (.inl (Fin.last 2))) ≃g
      SimpleGraph.pathGraph (2 + r) ⊕g H :=
  (SimpleGraph.Iso.sumMergeVerticesLeft (tadpoleGraph 3 r) H (.inl 0) (.inl (Fin.last 2))).trans
    (isoSumCongr (isoTadpoleThreeMerge r) SimpleGraph.Iso.refl)

private lemma tadpoleGraph_succ_sum_adj {W : Type*} (m r : ℕ) (H : SimpleGraph W) :
    (tadpoleGraph (m + 4) r ⊕g H).Adj
      (.inl (.inl (0 : Fin (m + 4)))) (.inl (.inl (Fin.last (m + 3)))) := by
  refine SimpleGraph.sum_adj_inl.2 ?_
  rw [show (0 : Fin (m + 4)) = ⟨0, by omega⟩ from Fin.ext rfl,
    show Fin.last (m + 3) = (⟨m + 4 - 1, by omega⟩ : Fin (m + 4)) from
      Fin.ext (by simp [Fin.val_last])]
  exact tadpoleGraph_adj_zero_last (n := m + 4) (by omega) r

private def isoTadpoleSuccSumDeleteEdge {W : Type*} (m r : ℕ) (H : SimpleGraph W) :
    (tadpoleGraph (m + 4) r ⊕g H).deleteEdges
        {s(.inl (.inl (0 : Fin (m + 4))), .inl (.inl (Fin.last (m + 3))))} ≃g
      SimpleGraph.pathGraph (m + 4 + r) ⊕g H := by
  rw [deleteEdges_sum_inl, show (0 : Fin (m + 4)) = ⟨0, by omega⟩ from Fin.ext rfl,
    show Fin.last (m + 3) = (⟨m + 4 - 1, by omega⟩ : Fin (m + 4)) from
      Fin.ext (by simp [Fin.val_last])]
  exact isoSumCongr (isoTadpoleDeleteEdge (by omega : 3 ≤ m + 4) r) SimpleGraph.Iso.refl

private def isoTadpoleSuccSumMerge {W : Type*} (m r : ℕ) (H : SimpleGraph W) :
    (tadpoleGraph (m + 4) r ⊕g H).mergeVertices
        (.inl (.inl (0 : Fin (m + 4)))) (.inl (.inl (Fin.last (m + 3)))) ≃g
      tadpoleGraph (m + 3) r ⊕g H :=
  (SimpleGraph.Iso.sumMergeVerticesLeft (tadpoleGraph (m + 4) r) H
    (.inl (0 : Fin (m + 4))) (.inl (Fin.last (m + 3)))).trans
    (isoSumCongr (isoTadpoleSuccMergeAux m r) SimpleGraph.Iso.refl)

/-- Deletion-contraction for $H_{3, r} \oplus_g H$ at `colorPartitionCount`:
$S(H_{3, r} \oplus_g H, k) + S(P_{2 + r} \oplus_g H, k) = S(P_{3 + r} \oplus_g H, k)$. -/
theorem colorPartitionCount_tadpoleGraph_three_sum {W : Type*} [Finite W]
    (r : ℕ) (H : SimpleGraph W) (k : ℕ) :
    (tadpoleGraph 3 r ⊕g H).colorPartitionCount k +
        (SimpleGraph.pathGraph (2 + r) ⊕g H).colorPartitionCount k =
      (SimpleGraph.pathGraph (3 + r) ⊕g H).colorPartitionCount k := by
  have h := SimpleGraph.colorPartitionCount_add_mergeVertices_eq_deleteEdges
    (tadpoleGraph 3 r ⊕g H) (tadpoleGraph_three_sum_adj r H) k
  rwa [(isoTadpoleThreeSumDeleteEdge r H).colorPartitionCount_eq,
    (isoTadpoleThreeSumMerge r H).colorPartitionCount_eq] at h

/-- Deletion-contraction for $H_{3, r} \oplus_g H$ at `graphicalBell`:
$\mathcal{B}(H_{3, r} \oplus_g H) + \mathcal{B}(P_{2 + r} \oplus_g H) =
\mathcal{B}(P_{3 + r} \oplus_g H)$. -/
theorem graphicalBell_tadpoleGraph_three_sum {W : Type*} [Finite W]
    (r : ℕ) (H : SimpleGraph W) :
    (tadpoleGraph 3 r ⊕g H).graphicalBell + (SimpleGraph.pathGraph (2 + r) ⊕g H).graphicalBell =
      (SimpleGraph.pathGraph (3 + r) ⊕g H).graphicalBell := by
  have h := SimpleGraph.graphicalBell_add_mergeVertices_eq_deleteEdges
    (tadpoleGraph 3 r ⊕g H) (tadpoleGraph_three_sum_adj r H)
  rwa [(isoTadpoleThreeSumDeleteEdge r H).graphicalBell_eq,
    (isoTadpoleThreeSumMerge r H).graphicalBell_eq] at h

/-- Deletion-contraction for $H_{3, r} \oplus_g H$ at `graphicalTwoBell`:
$\mathcal{T}(H_{3, r} \oplus_g H) + \mathcal{T}(P_{2 + r} \oplus_g H) =
\mathcal{T}(P_{3 + r} \oplus_g H)$. -/
theorem graphicalTwoBell_tadpoleGraph_three_sum {W : Type*} [Finite W]
    (r : ℕ) (H : SimpleGraph W) :
    (tadpoleGraph 3 r ⊕g H).graphicalTwoBell +
        (SimpleGraph.pathGraph (2 + r) ⊕g H).graphicalTwoBell =
      (SimpleGraph.pathGraph (3 + r) ⊕g H).graphicalTwoBell := by
  have h := SimpleGraph.graphicalTwoBell_add_mergeVertices_eq_deleteEdges
    (tadpoleGraph 3 r ⊕g H) (tadpoleGraph_three_sum_adj r H)
  rwa [(isoTadpoleThreeSumDeleteEdge r H).graphicalTwoBell_eq,
    (isoTadpoleThreeSumMerge r H).graphicalTwoBell_eq] at h

/-- Deletion-contraction for $H_{n, r} \oplus_g H$ (`4 ≤ n`) at `colorPartitionCount`:
$S(H_{n, r} \oplus_g H, k) + S(H_{n - 1, r} \oplus_g H, k) = S(P_{n + r} \oplus_g H, k)$. -/
theorem colorPartitionCount_tadpoleGraph_sum_of_four_le {W : Type*} [Finite W]
    {n : ℕ} (hn : 4 ≤ n) (r : ℕ) (H : SimpleGraph W) (k : ℕ) :
    (tadpoleGraph n r ⊕g H).colorPartitionCount k +
        (tadpoleGraph (n - 1) r ⊕g H).colorPartitionCount k =
      (SimpleGraph.pathGraph (n + r) ⊕g H).colorPartitionCount k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega]
  have h := SimpleGraph.colorPartitionCount_add_mergeVertices_eq_deleteEdges
    (tadpoleGraph (m + 4) r ⊕g H) (tadpoleGraph_succ_sum_adj m r H) k
  rwa [(isoTadpoleSuccSumDeleteEdge m r H).colorPartitionCount_eq,
    (isoTadpoleSuccSumMerge m r H).colorPartitionCount_eq] at h

/-- Deletion-contraction for $H_{n, r} \oplus_g H$ (`4 ≤ n`) at `graphicalBell`:
$\mathcal{B}(H_{n, r} \oplus_g H) + \mathcal{B}(H_{n - 1, r} \oplus_g H) =
\mathcal{B}(P_{n + r} \oplus_g H)$. -/
theorem graphicalBell_tadpoleGraph_sum_of_four_le {W : Type*} [Finite W]
    {n : ℕ} (hn : 4 ≤ n) (r : ℕ) (H : SimpleGraph W) :
    (tadpoleGraph n r ⊕g H).graphicalBell + (tadpoleGraph (n - 1) r ⊕g H).graphicalBell =
      (SimpleGraph.pathGraph (n + r) ⊕g H).graphicalBell := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega]
  have h := SimpleGraph.graphicalBell_add_mergeVertices_eq_deleteEdges
    (tadpoleGraph (m + 4) r ⊕g H) (tadpoleGraph_succ_sum_adj m r H)
  rwa [(isoTadpoleSuccSumDeleteEdge m r H).graphicalBell_eq,
    (isoTadpoleSuccSumMerge m r H).graphicalBell_eq] at h

/-- Deletion-contraction for $H_{n, r} \oplus_g H$ (`4 ≤ n`) at `graphicalTwoBell`:
$\mathcal{T}(H_{n, r} \oplus_g H) + \mathcal{T}(H_{n - 1, r} \oplus_g H) =
\mathcal{T}(P_{n + r} \oplus_g H)$. -/
theorem graphicalTwoBell_tadpoleGraph_sum_of_four_le {W : Type*} [Finite W]
    {n : ℕ} (hn : 4 ≤ n) (r : ℕ) (H : SimpleGraph W) :
    (tadpoleGraph n r ⊕g H).graphicalTwoBell + (tadpoleGraph (n - 1) r ⊕g H).graphicalTwoBell =
      (SimpleGraph.pathGraph (n + r) ⊕g H).graphicalTwoBell := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega]
  have h := SimpleGraph.graphicalTwoBell_add_mergeVertices_eq_deleteEdges
    (tadpoleGraph (m + 4) r ⊕g H) (tadpoleGraph_succ_sum_adj m r H)
  rwa [(isoTadpoleSuccSumDeleteEdge m r H).graphicalTwoBell_eq,
    (isoTadpoleSuccSumMerge m r H).graphicalTwoBell_eq] at h

end TadpoleDeletionContraction

section LemmaSixteenAndFifteen

private lemma colorPartitionCount_pathGraph_sum_eq_tadpole {W : Type*} [Finite W]
    {m : ℕ} (hm : 3 ≤ m) (H : SimpleGraph W) (k : ℕ) :
    (SimpleGraph.pathGraph m ⊕g H).colorPartitionCount k =
      (tadpoleGraph 3 (m - 3) ⊕g H).colorPartitionCount k +
        (SimpleGraph.pathGraph (m - 1) ⊕g H).colorPartitionCount k := by
  have h := SimpleGraph.colorPartitionCount_pathGraph_sum_eq_tailTriangleGraph_add hm H k
  have hiso : (tadpoleGraph 3 (m - 3) ⊕g H) ≃g (SimpleGraph.tailTriangleGraph m ⊕g H) := by
    have e := isoSumCongr (isoTadpoleThree (m - 3)) (SimpleGraph.Iso.refl (G := H))
    rwa [show 3 + (m - 3) = m by omega] at e
  rwa [← hiso.colorPartitionCount_eq] at h

private lemma colorPartitionCount_tadpoleGraph_four_sum {W : Type*} [Finite W]
    (r : ℕ) (H : SimpleGraph W) (k : ℕ) :
    (tadpoleGraph 4 r ⊕g H).colorPartitionCount k =
      (tadpoleGraph 3 (r + 1) ⊕g H).colorPartitionCount k +
        (SimpleGraph.pathGraph (2 + r) ⊕g H).colorPartitionCount k := by
  have h4 := colorPartitionCount_tadpoleGraph_sum_of_four_le (n := 4) (by omega) r H k
  have hp := colorPartitionCount_pathGraph_sum_eq_tadpole (m := 4 + r) (by omega) H k
  have h3 := colorPartitionCount_tadpoleGraph_three_sum r H k
  rw [show 4 - 1 = 3 by omega] at h4
  rw [show 4 + r - 3 = r + 1 by omega, show 4 + r - 1 = 3 + r by omega] at hp
  omega

private lemma colorPartitionCount_tadpoleGraph_two_step {W : Type*} [Finite W]
    {n : ℕ} (hn : 5 ≤ n) (r : ℕ) (H : SimpleGraph W) (k : ℕ) :
    (tadpoleGraph n r ⊕g H).colorPartitionCount k =
      (tadpoleGraph 3 (n - 3 + r) ⊕g H).colorPartitionCount k +
        (tadpoleGraph (n - 2) r ⊕g H).colorPartitionCount k := by
  have h1 := colorPartitionCount_tadpoleGraph_sum_of_four_le (n := n) (by omega) r H k
  have h2 := colorPartitionCount_tadpoleGraph_sum_of_four_le (n := n - 1) (by omega) r H k
  have hp := colorPartitionCount_pathGraph_sum_eq_tadpole (m := n + r) (by omega) H k
  rw [show n + r - 3 = n - 3 + r by omega, show n + r - 1 = n - 1 + r by omega] at hp
  rw [show n - 1 - 1 = n - 2 by omega] at h2
  omega

private lemma colorPartitionCount_tadpoleGraph_congr_right {W : Type*} [Finite W]
    {n r₁ r₂ : ℕ} (h : r₁ = r₂) (H : SimpleGraph W) (k : ℕ) :
    (tadpoleGraph n r₁ ⊕g H).colorPartitionCount k =
      (tadpoleGraph n r₂ ⊕g H).colorPartitionCount k := by
  subst h
  rfl

private lemma colorPartitionCount_tadpoleGraph_congr_left {W : Type*} [Finite W]
    {n₁ n₂ r : ℕ} (h : n₁ = n₂) (H : SimpleGraph W) (k : ℕ) :
    (tadpoleGraph n₁ r ⊕g H).colorPartitionCount k =
      (tadpoleGraph n₂ r ⊕g H).colorPartitionCount k := by
  subst h
  rfl

/-- Repaired Lemma `lem:16` at `colorPartitionCount` for odd $n \ge 3$ and any finite graph `H`:
$S(H_{n, r} \oplus_g H, k) = \sum_{i = 0}^{(n - 3) / 2} S(H_{3, 2i + r} \oplus_g H, k)$. -/
theorem colorPartitionCount_tadpoleGraph_sum_of_odd {W : Type*} [Finite W]
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (r : ℕ) (H : SimpleGraph W) (k : ℕ) :
    (tadpoleGraph n r ⊕g H).colorPartitionCount k =
      ∑ i ∈ Finset.range ((n - 3) / 2 + 1),
        (tadpoleGraph 3 (2 * i + r) ⊕g H).colorPartitionCount k := by
  obtain ⟨t, rfl⟩ := hodd
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show (2 * m + 3 - 3) / 2 = m by omega]
  clear hn
  induction m with
  | zero =>
    rw [Finset.sum_range_one,
      colorPartitionCount_tadpoleGraph_congr_left (show 2 * 0 + 3 = 3 by omega),
      colorPartitionCount_tadpoleGraph_congr_right (show 2 * 0 + r = r by omega)]
  | succ m ih =>
    rw [show 2 * (m + 1) + 3 = 2 * m + 5 by omega,
      colorPartitionCount_tadpoleGraph_two_step (n := 2 * m + 5) (by omega) r H k,
      show 2 * m + 5 - 2 = 2 * m + 3 by omega, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [colorPartitionCount_tadpoleGraph_congr_right (show 2 * m + 5 - 3 + r = 2 * (m + 1) + r
      by omega) H k]
    omega

/-- Repaired Lemma `lem:16` at `colorPartitionCount` for even $n \ge 4$ and any finite graph `H`:
$S(H_{n, r} \oplus_g H, k) =
\sum_{i = 0}^{(n - 4) / 2} S(H_{3, 2i + r + 1} \oplus_g H, k) + S(P_{2 + r} \oplus_g H, k)$. -/
theorem colorPartitionCount_tadpoleGraph_sum_of_even {W : Type*} [Finite W]
    {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (r : ℕ) (H : SimpleGraph W) (k : ℕ) :
    (tadpoleGraph n r ⊕g H).colorPartitionCount k =
      (∑ i ∈ Finset.range ((n - 4) / 2 + 1),
        (tadpoleGraph 3 (2 * i + r + 1) ⊕g H).colorPartitionCount k) +
      (SimpleGraph.pathGraph (2 + r) ⊕g H).colorPartitionCount k := by
  obtain ⟨t, rfl⟩ := heven
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  rw [show (m + 2) + (m + 2) = 2 * m + 4 by omega, show (2 * m + 4 - 4) / 2 = m by omega]
  clear hn
  induction m with
  | zero =>
    rw [Finset.sum_range_one,
      colorPartitionCount_tadpoleGraph_congr_left (show 2 * 0 + 4 = 4 by omega),
      colorPartitionCount_tadpoleGraph_four_sum r H k,
      colorPartitionCount_tadpoleGraph_congr_right (show 2 * 0 + r + 1 = r + 1 by omega)]
  | succ m ih =>
    rw [show 2 * (m + 1) + 4 = 2 * m + 6 by omega,
      colorPartitionCount_tadpoleGraph_two_step (n := 2 * m + 6) (by omega) r H k,
      show 2 * m + 6 - 2 = 2 * m + 4 by omega, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [colorPartitionCount_tadpoleGraph_congr_right (show 2 * m + 6 - 3 + r = 2 * (m + 1) + r + 1
      by omega) H k]
    omega

/-- Repaired Lemma `lem:16` for $\mathcal{B}(H_{n, r} \oplus_g p K_1)$ when $n \ge 3$ is odd:
$\mathcal{B}(H_{n, r} \oplus_g p K_1) =
\sum_{i = 0}^{(n - 3) / 2} \mathcal{B}(H_{3, 2i + r} \oplus_g p K_1)$. -/
theorem graphicalBell_tadpoleGraph_sum_bot_of_odd {W : Type*} [Finite W]
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (r : ℕ) :
    (tadpoleGraph n r ⊕g (⊥ : SimpleGraph W)).graphicalBell =
      ∑ i ∈ Finset.range ((n - 3) / 2 + 1),
        (tadpoleGraph 3 (2 * i + r) ⊕g (⊥ : SimpleGraph W)).graphicalBell := by
  rw [graphicalBell_eq_sum_range_of_card_le _ (N := n + r + Nat.card W)
    (by rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin])]
  simp_rw [colorPartitionCount_tadpoleGraph_sum_of_odd hn hodd r (⊥ : SimpleGraph W)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : 2 * i + 3 ≤ n := by
    have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    omega
  rw [graphicalBell_eq_sum_range_of_card_le _ (N := n + r + Nat.card W)
    (by rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega)]

/-- Repaired Lemma `lem:16` for $\mathcal{T}(H_{n, r} \oplus_g p K_1)$ when $n \ge 3$ is odd:
$\mathcal{T}(H_{n, r} \oplus_g p K_1) =
\sum_{i = 0}^{(n - 3) / 2} \mathcal{T}(H_{3, 2i + r} \oplus_g p K_1)$. -/
theorem graphicalTwoBell_tadpoleGraph_sum_bot_of_odd {W : Type*} [Finite W]
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (r : ℕ) :
    (tadpoleGraph n r ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell =
      ∑ i ∈ Finset.range ((n - 3) / 2 + 1),
        (tadpoleGraph 3 (2 * i + r) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell := by
  rw [graphicalTwoBell_eq_sum_range_of_card_le _ (N := n + r + Nat.card W)
    (by rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin])]
  simp_rw [colorPartitionCount_tadpoleGraph_sum_of_odd hn hodd r (⊥ : SimpleGraph W),
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : 2 * i + 3 ≤ n := by
    have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    omega
  rw [graphicalTwoBell_eq_sum_range_of_card_le _ (N := n + r + Nat.card W)
    (by rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega)]

/-- Repaired Lemma `lem:16` for $\mathcal{B}(H_{n, r} \oplus_g p K_1)$ when $n \ge 4$ is even:
$\mathcal{B}(H_{n, r} \oplus_g p K_1) =
\sum_{i = 0}^{(n - 4) / 2} \mathcal{B}(H_{3, 2i + r + 1} \oplus_g p K_1) +
\mathcal{B}(P_{2 + r} \oplus_g p K_1)$. -/
theorem graphicalBell_tadpoleGraph_sum_bot_of_even {W : Type*} [Finite W]
    {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (r : ℕ) :
    (tadpoleGraph n r ⊕g (⊥ : SimpleGraph W)).graphicalBell =
      (∑ i ∈ Finset.range ((n - 4) / 2 + 1),
        (tadpoleGraph 3 (2 * i + r + 1) ⊕g (⊥ : SimpleGraph W)).graphicalBell) +
      (SimpleGraph.pathGraph (2 + r) ⊕g (⊥ : SimpleGraph W)).graphicalBell := by
  rw [graphicalBell_eq_sum_range_of_card_le _ (N := n + r + Nat.card W)
    (by rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin])]
  simp_rw [colorPartitionCount_tadpoleGraph_sum_of_even hn heven r (⊥ : SimpleGraph W)]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : 2 * i + 4 ≤ n := by
      have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      omega
    rw [graphicalBell_eq_sum_range_of_card_le _ (N := n + r + Nat.card W)
      (by rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega)]
  · rw [graphicalBell_eq_sum_range_of_card_le _ (N := n + r + Nat.card W)
      (by rw [Nat.card_sum, Nat.card_fin]; omega)]

/-- Repaired Lemma `lem:16` for $\mathcal{T}(H_{n, r} \oplus_g p K_1)$ when $n \ge 4$ is even:
$\mathcal{T}(H_{n, r} \oplus_g p K_1) =
\sum_{i = 0}^{(n - 4) / 2} \mathcal{T}(H_{3, 2i + r + 1} \oplus_g p K_1) +
\mathcal{T}(P_{2 + r} \oplus_g p K_1)$. -/
theorem graphicalTwoBell_tadpoleGraph_sum_bot_of_even {W : Type*} [Finite W]
    {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (r : ℕ) :
    (tadpoleGraph n r ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell =
      (∑ i ∈ Finset.range ((n - 4) / 2 + 1),
        (tadpoleGraph 3 (2 * i + r + 1) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell) +
      (SimpleGraph.pathGraph (2 + r) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell := by
  rw [graphicalTwoBell_eq_sum_range_of_card_le _ (N := n + r + Nat.card W)
    (by rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin])]
  simp_rw [colorPartitionCount_tadpoleGraph_sum_of_even hn heven r (⊥ : SimpleGraph W),
    mul_add, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : 2 * i + 4 ≤ n := by
      have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      omega
    rw [graphicalTwoBell_eq_sum_range_of_card_le _ (N := n + r + Nat.card W)
      (by rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin]; omega)]
  · rw [graphicalTwoBell_eq_sum_range_of_card_le _ (N := n + r + Nat.card W)
      (by rw [Nat.card_sum, Nat.card_fin]; omega)]

/-- Repaired Lemma `lem:16` (`arXiv:2104.00552`): for $n \ge 3$, $r \ge 0$, and $p \ge 0$,
$\mathcal{B}(H_{n, r} \oplus_g p K_1)$ and $\mathcal{T}(H_{n, r} \oplus_g p K_1)$ expand with
unit coefficients into $H_{3, 2i + r} \oplus_g p K_1$ (odd $n$) and
$H_{3, 2i + r + 1} \oplus_g p K_1$ plus $P_{2 + r} \oplus_g p K_1$ (even $n$). -/
theorem lem_sixteen_repaired {W : Type*} [Finite W] {n : ℕ} (hn : 3 ≤ n) (r : ℕ) :
    (tadpoleGraph n r ⊕g (⊥ : SimpleGraph W)).graphicalBell =
        (if Even n then
          (∑ i ∈ Finset.range ((n - 4) / 2 + 1),
            (tadpoleGraph 3 (2 * i + r + 1) ⊕g (⊥ : SimpleGraph W)).graphicalBell) +
          (SimpleGraph.pathGraph (2 + r) ⊕g (⊥ : SimpleGraph W)).graphicalBell
        else
          ∑ i ∈ Finset.range ((n - 3) / 2 + 1),
            (tadpoleGraph 3 (2 * i + r) ⊕g (⊥ : SimpleGraph W)).graphicalBell) ∧
      (tadpoleGraph n r ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell =
        (if Even n then
          (∑ i ∈ Finset.range ((n - 4) / 2 + 1),
            (tadpoleGraph 3 (2 * i + r + 1) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell) +
          (SimpleGraph.pathGraph (2 + r) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell
        else
          ∑ i ∈ Finset.range ((n - 3) / 2 + 1),
            (tadpoleGraph 3 (2 * i + r) ⊕g (⊥ : SimpleGraph W)).graphicalTwoBell) := by
  split_ifs with heven
  · have hn4 : 4 ≤ n := by
      rcases heven with ⟨k, rfl⟩
      omega
    exact ⟨graphicalBell_tadpoleGraph_sum_bot_of_even hn4 heven r,
      graphicalTwoBell_tadpoleGraph_sum_bot_of_even hn4 heven r⟩
  · have hodd : Odd n := Nat.not_even_iff_odd.1 heven
    exact ⟨graphicalBell_tadpoleGraph_sum_bot_of_odd hn hodd r,
      graphicalTwoBell_tadpoleGraph_sum_bot_of_odd hn hodd r⟩

private def isoMergeBotLast {V : Type*} (G : SimpleGraph V) (v₀ : V) (q : ℕ) :
    (G ⊕g (⊥ : SimpleGraph (Fin (q + 1)))).mergeVertices (.inl v₀) (.inr (Fin.last q)) ≃g
      G ⊕g (⊥ : SimpleGraph (Fin q)) where
  toFun := fun
    | ⟨.inl a, _⟩ => .inl a
    | ⟨.inr j, hj⟩ => .inr ⟨j.val, by
        have hlt : j.val < q + 1 := j.isLt
        have hne : j ≠ Fin.last q := fun h ↦ hj (congrArg Sum.inr h)
        have hv : j.val ≠ q := fun h ↦ hne (Fin.ext (h.trans (Fin.val_last q).symm))
        omega⟩
  invFun := fun
    | .inl a => ⟨.inl a, Sum.inl_ne_inr⟩
    | .inr j => ⟨.inr j.castSucc, fun h ↦ (Fin.castSucc_lt_last j).ne (Sum.inr.inj h)⟩
  left_inv := by
    rintro ⟨a | j, _⟩
    · rfl
    · apply Subtype.ext; apply congrArg Sum.inr; ext; rfl
  right_inv := by
    rintro (a | j)
    · rfl
    · apply congrArg Sum.inr; ext; rfl
  map_rel_iff' {x y} := by
    have hne : (Sum.inl v₀ : V ⊕ Fin (q + 1)) ≠ Sum.inr (Fin.last q) := Sum.inl_ne_inr
    rcases x with ⟨a | i, ha⟩ <;> rcases y with ⟨b | j, hb⟩
    · by_cases hav : a = v₀ <;> by_cases hbv : b = v₀
      · subst hav hbv; simp
      · rw [show (⟨Sum.inl a, ha⟩ : {z // z ≠ Sum.inr (Fin.last q)}) = ⟨Sum.inl v₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hav),
          SimpleGraph.mergeVertices_adj_left hne (fun h ↦ hbv (Sum.inl.inj h))]
        simp
      · rw [show (⟨Sum.inl b, hb⟩ : {z // z ≠ Sum.inr (Fin.last q)}) = ⟨Sum.inl v₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hbv),
          SimpleGraph.mergeVertices_adj_right hne (fun h ↦ hav (Sum.inl.inj h))]
        simp
      · rw [SimpleGraph.mergeVertices_adj_of_ne (fun h ↦ hav (Sum.inl.inj h))
            (fun h ↦ hbv (Sum.inl.inj h))]
        simp
    · by_cases hav : a = v₀
      · rw [show (⟨Sum.inl a, ha⟩ : {z // z ≠ Sum.inr (Fin.last q)}) = ⟨Sum.inl v₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hav),
          SimpleGraph.mergeVertices_adj_left hne Sum.inr_ne_inl]
        simp
      · rw [SimpleGraph.mergeVertices_adj_of_ne (fun h ↦ hav (Sum.inl.inj h)) Sum.inr_ne_inl]
        simp
    · by_cases hbv : b = v₀
      · rw [show (⟨Sum.inl b, hb⟩ : {z // z ≠ Sum.inr (Fin.last q)}) = ⟨Sum.inl v₀, hne⟩ from
            Subtype.ext (congrArg Sum.inl hbv),
          SimpleGraph.mergeVertices_adj_right hne Sum.inr_ne_inl]
        simp
      · rw [SimpleGraph.mergeVertices_adj_of_ne Sum.inr_ne_inl (fun h ↦ hbv (Sum.inl.inj h))]
        simp
    · rw [SimpleGraph.mergeVertices_adj_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]
      simp

private def isoTadpoleAttachZero {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    ((tadpoleGraph n 0 ⊕g (⊥ : SimpleGraph (Fin (q + 1)))) ⊔
        SimpleGraph.edge (.inl (.inl ⟨0, by omega⟩)) (.inr (Fin.last q))) ≃g
      tadpoleGraph n 1 ⊕g (⊥ : SimpleGraph (Fin q)) where
  toFun := fun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr i) => Fin.elim0 i
    | .inr j => if h : j = Fin.last q then .inl (.inr 0)
        else .inr ⟨j.val, by
          have hj := j.isLt
          have hv : j.val ≠ q := fun hv ↦ h (Fin.ext (hv.trans (Fin.val_last q).symm))
          omega⟩
  invFun := fun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr _) => .inr (Fin.last q)
    | .inr k => .inr k.castSucc
  left_inv := by
    rintro ((a | i) | j)
    · rfl
    · exact Fin.elim0 i
    · by_cases h : j = Fin.last q
      · subst h; simp
      · simp [h]
  right_inv := by
    rintro ((a | i) | k)
    · rfl
    · have : i = 0 := Subsingleton.elim i 0
      subst this; simp
    · have hne : k.castSucc ≠ Fin.last q := (Fin.castSucc_lt_last k).ne
      simp [hne]
  map_rel_iff' {x y} := by
    rcases x with (a | i) | j₁
    · rcases y with (b | j) | j₂
      · simp [SimpleGraph.edge_adj]
      · exact Fin.elim0 j
      · by_cases hj : j₂ = Fin.last q
        · subst hj
          simp [SimpleGraph.edge_adj, Fin.ext_iff, eq_comm]
        · simp [hj, SimpleGraph.edge_adj]
    · exact Fin.elim0 i
    · rcases y with (b | j) | j₂
      · by_cases hj : j₁ = Fin.last q
        · subst hj
          simp [SimpleGraph.edge_adj, Fin.ext_iff, eq_comm]
        · simp [hj, SimpleGraph.edge_adj]
      · exact Fin.elim0 j
      · by_cases h1 : j₁ = Fin.last q <;> by_cases h2 : j₂ = Fin.last q
        · subst h1 h2; simp
        · simp [h1, h2, SimpleGraph.edge_adj]
        · simp [h1, h2, SimpleGraph.edge_adj]
        · simp [h1, h2, SimpleGraph.edge_adj]

private def isoTadpoleAttachSucc (n r q : ℕ) :
    ((tadpoleGraph n (r + 1) ⊕g (⊥ : SimpleGraph (Fin (q + 1)))) ⊔
        SimpleGraph.edge (.inl (.inr (Fin.last r))) (.inr (Fin.last q))) ≃g
      tadpoleGraph n (r + 2) ⊕g (⊥ : SimpleGraph (Fin q)) where
  toFun := fun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr i) => .inl (.inr i.castSucc)
    | .inr j => if h : j = Fin.last q then .inl (.inr (Fin.last (r + 1)))
        else .inr ⟨j.val, by
          have hj := j.isLt
          have hv : j.val ≠ q := fun hv ↦ h (Fin.ext (hv.trans (Fin.val_last q).symm))
          omega⟩
  invFun := fun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr i) => if h : i = Fin.last (r + 1) then .inr (Fin.last q)
        else .inl (.inr ⟨i.val, by
          have hi := i.isLt
          have hv : i.val ≠ r + 1 := fun hv ↦ h (Fin.ext (hv.trans (Fin.val_last (r + 1)).symm))
          omega⟩)
    | .inr k => .inr k.castSucc
  left_inv := by
    rintro ((a | i) | j)
    · rfl
    · have hne : i.castSucc ≠ Fin.last (r + 1) := (Fin.castSucc_lt_last i).ne
      simp [hne]
    · by_cases h : j = Fin.last q
      · subst h; simp
      · simp [h]
  right_inv := by
    rintro ((a | i) | k)
    · rfl
    · by_cases h : i = Fin.last (r + 1)
      · subst h; simp
      · simp [h]
    · have hne : k.castSucc ≠ Fin.last q := (Fin.castSucc_lt_last k).ne
      simp [hne]
  map_rel_iff' {x y} := by
    rcases x with (a | i) | j₁ <;> rcases y with (b | j) | j₂
    · simp [SimpleGraph.edge_adj]
    · simp [SimpleGraph.edge_adj]
    · by_cases hj : j₂ = Fin.last q
      · subst hj
        simp [SimpleGraph.edge_adj, Fin.val_last]
      · simp [hj, SimpleGraph.edge_adj]
    · simp [SimpleGraph.edge_adj]
    · simp [SimpleGraph.edge_adj, SimpleGraph.pathGraph_adj]
    · by_cases hj : j₂ = Fin.last q
      · subst hj
        have hi := i.isLt
        simp [SimpleGraph.edge_adj, SimpleGraph.pathGraph_adj, Fin.val_last, Fin.ext_iff]
        omega
      · simp [hj, SimpleGraph.edge_adj]
    · by_cases hj : j₁ = Fin.last q
      · subst hj
        simp [SimpleGraph.edge_adj, Fin.val_last]
      · simp [hj, SimpleGraph.edge_adj]
    · by_cases hj : j₁ = Fin.last q
      · subst hj
        have hjlt := j.isLt
        simp [SimpleGraph.edge_adj, SimpleGraph.pathGraph_adj, Fin.val_last, Fin.ext_iff]
        omega
      · simp [hj, SimpleGraph.edge_adj]
    · by_cases h1 : j₁ = Fin.last q <;> by_cases h2 : j₂ = Fin.last q
      · subst h1 h2; simp
      · simp [h1, h2, SimpleGraph.edge_adj]
      · simp [h1, h2, SimpleGraph.edge_adj]
      · simp [h1, h2, SimpleGraph.edge_adj]

private lemma graphicalBell_tadpoleGraph_zero_step {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    (tadpoleGraph n 0 ⊕g (⊥ : SimpleGraph (Fin (q + 1)))).graphicalBell =
      (tadpoleGraph n 1 ⊕g (⊥ : SimpleGraph (Fin q))).graphicalBell +
        (tadpoleGraph n 0 ⊕g (⊥ : SimpleGraph (Fin q))).graphicalBell := by
  let v₀ : Fin n ⊕ Fin 0 := .inl ⟨0, by omega⟩
  have hrec := graphicalBell_nonedge_deletion_contraction
    (tadpoleGraph n 0 ⊕g (⊥ : SimpleGraph (Fin (q + 1))))
    (u := .inl v₀) (v := .inr (Fin.last q)) Sum.inl_ne_inr (by simp)
  rwa [(isoTadpoleAttachZero hn q).graphicalBell_eq,
    (isoMergeBotLast (tadpoleGraph n 0) v₀ q).graphicalBell_eq] at hrec

private lemma graphicalTwoBell_tadpoleGraph_zero_step {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    (tadpoleGraph n 0 ⊕g (⊥ : SimpleGraph (Fin (q + 1)))).graphicalTwoBell =
      (tadpoleGraph n 1 ⊕g (⊥ : SimpleGraph (Fin q))).graphicalTwoBell +
        (tadpoleGraph n 0 ⊕g (⊥ : SimpleGraph (Fin q))).graphicalTwoBell := by
  let v₀ : Fin n ⊕ Fin 0 := .inl ⟨0, by omega⟩
  have hrec := graphicalTwoBell_nonedge_deletion_contraction
    (tadpoleGraph n 0 ⊕g (⊥ : SimpleGraph (Fin (q + 1))))
    (u := .inl v₀) (v := .inr (Fin.last q)) Sum.inl_ne_inr (by simp)
  rwa [(isoTadpoleAttachZero hn q).graphicalTwoBell_eq,
    (isoMergeBotLast (tadpoleGraph n 0) v₀ q).graphicalTwoBell_eq] at hrec

private lemma graphicalBell_tadpoleGraph_succ_step (n r q : ℕ) :
    (tadpoleGraph n (r + 1) ⊕g (⊥ : SimpleGraph (Fin (q + 1)))).graphicalBell =
      (tadpoleGraph n (r + 2) ⊕g (⊥ : SimpleGraph (Fin q))).graphicalBell +
        (tadpoleGraph n (r + 1) ⊕g (⊥ : SimpleGraph (Fin q))).graphicalBell := by
  let v₀ : Fin n ⊕ Fin (r + 1) := .inr (Fin.last r)
  have hrec := graphicalBell_nonedge_deletion_contraction
    (tadpoleGraph n (r + 1) ⊕g (⊥ : SimpleGraph (Fin (q + 1))))
    (u := .inl v₀) (v := .inr (Fin.last q)) Sum.inl_ne_inr (by simp)
  rwa [(isoTadpoleAttachSucc n r q).graphicalBell_eq,
    (isoMergeBotLast (tadpoleGraph n (r + 1)) v₀ q).graphicalBell_eq] at hrec

private lemma graphicalTwoBell_tadpoleGraph_succ_step (n r q : ℕ) :
    (tadpoleGraph n (r + 1) ⊕g (⊥ : SimpleGraph (Fin (q + 1)))).graphicalTwoBell =
      (tadpoleGraph n (r + 2) ⊕g (⊥ : SimpleGraph (Fin q))).graphicalTwoBell +
        (tadpoleGraph n (r + 1) ⊕g (⊥ : SimpleGraph (Fin q))).graphicalTwoBell := by
  let v₀ : Fin n ⊕ Fin (r + 1) := .inr (Fin.last r)
  have hrec := graphicalTwoBell_nonedge_deletion_contraction
    (tadpoleGraph n (r + 1) ⊕g (⊥ : SimpleGraph (Fin (q + 1))))
    (u := .inl v₀) (v := .inr (Fin.last q)) Sum.inl_ne_inr (by simp)
  rwa [(isoTadpoleAttachSucc n r q).graphicalTwoBell_eq,
    (isoMergeBotLast (tadpoleGraph n (r + 1)) v₀ q).graphicalTwoBell_eq] at hrec

/-- Lemma `lem:15` (`arXiv:2104.00552`): for $n \ge 3$ and $p \ge 0$,
$\mathcal{B}(C_n \oplus_g (p + 2) K_1) =
\mathcal{B}(H_{n, 2} \oplus_g p K_1) + 2\,\mathcal{B}(H_{n, 1} \oplus_g p K_1) +
\mathcal{B}(H_{n, 0} \oplus_g p K_1)$
and similarly for $\mathcal{T}$. -/
theorem lem_fifteen {n : ℕ} (hn : 3 ≤ n) (p : ℕ) :
    (SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin (p + 2)))).graphicalBell =
        (tadpoleGraph n 2 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell +
          2 * (tadpoleGraph n 1 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell +
          (tadpoleGraph n 0 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell ∧
      (SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin (p + 2)))).graphicalTwoBell =
        (tadpoleGraph n 2 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell +
          2 * (tadpoleGraph n 1 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell +
          (tadpoleGraph n 0 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell := by
  have he : (SimpleGraph.cycleGraph n ⊕g (⊥ : SimpleGraph (Fin (p + 2)))) ≃g
      (tadpoleGraph n 0 ⊕g (⊥ : SimpleGraph (Fin (p + 2)))) :=
    isoSumCongr (isoTadpoleZero n).symm SimpleGraph.Iso.refl
  have hB1 := graphicalBell_tadpoleGraph_zero_step (n := n) (by omega) (p + 1)
  have hB2 := graphicalBell_tadpoleGraph_succ_step n 0 p
  have hB3 := graphicalBell_tadpoleGraph_zero_step (n := n) (by omega) p
  have hT1 := graphicalTwoBell_tadpoleGraph_zero_step (n := n) (by omega) (p + 1)
  have hT2 := graphicalTwoBell_tadpoleGraph_succ_step n 0 p
  have hT3 := graphicalTwoBell_tadpoleGraph_zero_step (n := n) (by omega) p
  change (tadpoleGraph n 1 ⊕g (⊥ : SimpleGraph (Fin (p + 1)))).graphicalBell =
      (tadpoleGraph n 2 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell +
        (tadpoleGraph n 1 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalBell at hB2
  change (tadpoleGraph n 1 ⊕g (⊥ : SimpleGraph (Fin (p + 1)))).graphicalTwoBell =
      (tadpoleGraph n 2 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell +
        (tadpoleGraph n 1 ⊕g (⊥ : SimpleGraph (Fin p))).graphicalTwoBell at hT2
  rw [he.graphicalBell_eq, he.graphicalTwoBell_eq]
  refine ⟨?_, ?_⟩ <;> omega

end LemmaSixteenAndFifteen

section MonotonicityHelpers

/-- Strict monotonicity of $\mathcal{A}(H_{3, r} \oplus_g p K_1)$ in $r$: for $r_1 < r_2$,
$\mathcal{A}(H_{3, r_1} \oplus_g p K_1) < \mathcal{A}(H_{3, r_2} \oplus_g p K_1)$. -/
theorem avgColorCount_tadpoleGraph_three_sum_bot_lt {W : Type*} [Finite W]
    {r₁ r₂ : ℕ} (hr : r₁ < r₂) :
    (tadpoleGraph 3 r₁ ⊕g (⊥ : SimpleGraph W)).avgColorCount <
      (tadpoleGraph 3 r₂ ⊕g (⊥ : SimpleGraph W)).avgColorCount := by
  have e₁ : tadpoleGraph 3 r₁ ⊕g (⊥ : SimpleGraph W) ≃g
      SimpleGraph.tailTriangleGraph (3 + r₁) ⊕g (⊥ : SimpleGraph W) :=
    isoSumCongr (isoTadpoleThree r₁) SimpleGraph.Iso.refl
  have e₂ : tadpoleGraph 3 r₂ ⊕g (⊥ : SimpleGraph W) ≃g
      SimpleGraph.tailTriangleGraph (3 + r₂) ⊕g (⊥ : SimpleGraph W) :=
    isoSumCongr (isoTadpoleThree r₂) SimpleGraph.Iso.refl
  rw [e₁.avgColorCount_eq, e₂.avgColorCount_eq]
  exact SimpleGraph.avgColorCount_tailTriangleGraph_sum_bot_lt (by omega) (by omega)

/-- Weak monotonicity of $\mathcal{A}(H_{3, r} \oplus_g p K_1)$ in $r$: for $r_1 \le r_2$,
$\mathcal{A}(H_{3, r_1} \oplus_g p K_1) \le \mathcal{A}(H_{3, r_2} \oplus_g p K_1)$. -/
theorem avgColorCount_tadpoleGraph_three_sum_bot_le {W : Type*} [Finite W]
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    (tadpoleGraph 3 r₁ ⊕g (⊥ : SimpleGraph W)).avgColorCount ≤
      (tadpoleGraph 3 r₂ ⊕g (⊥ : SimpleGraph W)).avgColorCount := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact le_rfl
  · exact (avgColorCount_tadpoleGraph_three_sum_bot_lt hlt).le

/-- Appending a vertex to $P_n \oplus_g H$ strictly increases the average color count:
$\mathcal{A}(P_n \oplus_g H) < \mathcal{A}(P_{n + 1} \oplus_g H)$ for all $n \in \mathbb{N}$
and finite graphs `H`. -/
theorem avgColorCount_pathGraph_sum_lt_succ {W : Type*} [Finite W]
    (n : ℕ) (H : SimpleGraph W) :
    (SimpleGraph.pathGraph n ⊕g H).avgColorCount <
      (SimpleGraph.pathGraph (n + 1) ⊕g H).avgColorCount := by
  let G := SimpleGraph.pathGraph (n + 1) ⊕g H
  let v : Fin (n + 1) ⊕ W := .inl (Fin.last n)
  have hv : G.IsSimplicial v := by
    intro x hx y hy hxy
    rcases x with a | w₁ <;> rcases y with b | w₂
    · simp only [G, v, SimpleGraph.mem_neighborSet, SimpleGraph.sum_adj_inl,
        SimpleGraph.pathGraph_adj, Fin.val_last] at hx hy
      have ha : a.val < n + 1 := a.isLt
      have hb : b.val < n + 1 := b.isLt
      exact False.elim (hxy (congrArg Sum.inl (Fin.ext (by omega))))
    · simp [G, v, SimpleGraph.mem_neighborSet] at hy
    · simp [G, v, SimpleGraph.mem_neighborSet] at hx
    · simp [G, v, SimpleGraph.mem_neighborSet] at hx
  have hlt := prop_six G v hv
  have hiso : G.induce ({v}ᶜ : Set (Fin (n + 1) ⊕ W)) ≃g SimpleGraph.pathGraph n ⊕g H :=
    (isoSumInduceComplLeft (SimpleGraph.pathGraph (n + 1)) H (Fin.last n)).trans
      (isoSumCongr (isoPathInduceComplLast n) SimpleGraph.Iso.refl)
  rwa [hiso.avgColorCount_eq] at hlt

/-- Strict monotonicity of $m \mapsto \mathcal{A}(P_m \oplus_g H)$ for $m < n$ and any
finite graph `H`. -/
theorem avgColorCount_pathGraph_sum_lt {W : Type*} [Finite W]
    {m n : ℕ} (hmn : m < n) (H : SimpleGraph W) :
    (SimpleGraph.pathGraph m ⊕g H).avgColorCount <
      (SimpleGraph.pathGraph n ⊕g H).avgColorCount := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
  induction d with
  | zero =>
    rw [zero_add]
    exact avgColorCount_pathGraph_sum_lt_succ m H
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 := avgColorCount_pathGraph_sum_lt_succ (m + (d + 1)) H
    rw [show m + (d + 1 + 1) = m + (d + 1) + 1 by omega]
    exact h1.trans h2

/-- Deleting a simplicial vertex from $C_3 \oplus_g H$ shows
$\mathcal{A}(P_2 \oplus_g H) < \mathcal{A}(C_3 \oplus_g H)$. -/
theorem avgColorCount_pathGraph_two_sum_lt_cycleGraph_three {W : Type*} [Finite W]
    (H : SimpleGraph W) :
    (SimpleGraph.pathGraph 2 ⊕g H).avgColorCount <
      (SimpleGraph.cycleGraph 3 ⊕g H).avgColorCount := by
  let G := SimpleGraph.cycleGraph 3 ⊕g H
  let v : Fin 3 ⊕ W := .inl (2 : Fin 3)
  have hv : G.IsSimplicial v := by
    intro x hx y hy hxy
    rcases x with a | w₁ <;> rcases y with b | w₂
    · simp only [G, v, SimpleGraph.mem_neighborSet, SimpleGraph.sum_adj_inl] at hx hy ⊢
      have hne : a ≠ b := fun h ↦ hxy (congrArg Sum.inl h)
      fin_cases a <;> fin_cases b
      all_goals
        try exact False.elim (hne rfl)
      all_goals
        simp at hx hy
      all_goals decide
    · simp [G, v, SimpleGraph.mem_neighborSet] at hy
    · simp [G, v, SimpleGraph.mem_neighborSet] at hx
    · simp [G, v, SimpleGraph.mem_neighborSet] at hx
  have hlt := prop_six G v hv
  have hiso : G.induce ({v}ᶜ : Set (Fin 3 ⊕ W)) ≃g SimpleGraph.pathGraph 2 ⊕g H :=
    (isoSumInduceComplLeft (SimpleGraph.cycleGraph 3) H (2 : Fin 3)).trans
      (isoSumCongr isoCycleThreeInduceComplTwo SimpleGraph.Iso.refl)
  rwa [hiso.avgColorCount_eq] at hlt

end MonotonicityHelpers

end Papers.arxiv_2104_00552

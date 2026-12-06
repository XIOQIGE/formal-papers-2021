module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devin C. Jean, Suk J. Seo, "Fault-tolerant
   Identifying Codes in Special Classes of Graphs", arXiv:2112.01685,
   https://arxiv.org/abs/2112.01685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01685.InfiniteCubicTreeBase

import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Infinite Hexagonal Grid $\mathrm{HEX}$ (Theorem 13)

Formalizes **Theorem 13** (`paper.md:272`) of Devin C. Jean and Suk J. Seo, *Fault-tolerant
Identifying Codes in Special Classes of Graphs* (`arXiv:2112.01685`) under standard Lean axioms.

## Main definitions

* `HexVertex`, `hexGrid`: the infinite hexagonal grid $\mathrm{HEX}$ on `ℤ × ℤ × Fin 2`.
* `hexGridCode`: a periodic RED:IC on $\mathrm{HEX}$ of exact density $2/3$.

## Main results

* `isCubic_hexGrid`, `isClosedTwinFree_hexGrid`, `hasSlowGrowth_hexGrid`: structural properties.
* `isRedIC_hexGridCode`, `codeDensity_hexGridCode`: upper bound construction of density $2/3$.
* `minRedIcDensity_hexGrid_bounds`: **Theorem 13**, $4/7 \le \mathrm{RED:IC\%}(\mathrm{HEX})
  \le 2/3$.
-/

public section

open scoped symmDiff

namespace Papers.arxiv_2112_01685

open SimpleGraph Filter Topology

/-! ### 6. The Infinite Hexagonal Grid $\mathrm{HEX}$ (`hexGrid`) and Theorem 13 -/

/-- Vertices of the infinite hexagonal grid $\mathrm{HEX}$, realized as a bipartite honeycomb
lattice on `ℤ × ℤ × Fin 2`. -/
abbrev HexVertex : Type := ℤ × ℤ × Fin 2

/-- The infinite hexagonal grid $\mathrm{HEX}$ (`paper.md:272`): `(x, y, 0)` is adjacent to
`(x, y, 1)`, `(x - 1, y, 1)`, and `(x, y - 1, 1)`. -/
@[expose]
def hexGrid : SimpleGraph HexVertex where
  Adj u v :=
    (u.2.2 = 0 ∧ v.2.2 = 1 ∧
      ((v.1 = u.1 ∧ v.2.1 = u.2.1) ∨
       (v.1 = u.1 - 1 ∧ v.2.1 = u.2.1) ∨
       (v.1 = u.1 ∧ v.2.1 = u.2.1 - 1))) ∨
    (u.2.2 = 1 ∧ v.2.2 = 0 ∧
      ((u.1 = v.1 ∧ u.2.1 = v.2.1) ∨
       (u.1 = v.1 - 1 ∧ u.2.1 = v.2.1) ∨
       (u.1 = v.1 ∧ u.2.1 = v.2.1 - 1)))
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h0, h1, hr⟩ ↦ Or.inr ⟨h1, h0, hr⟩)
    (fun ⟨h0, h1, hr⟩ ↦ Or.inl ⟨h1, h0, hr⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;> simp [h0] at h1⟩

/-- Translation automorphism of `hexGrid`. -/
private def hexShift (dx dy : ℤ) : hexGrid ≃g hexGrid where
  toFun v := (v.1 + dx, v.2.1 + dy, v.2.2)
  invFun v := (v.1 - dx, v.2.1 - dy, v.2.2)
  left_inv v := by ext <;> dsimp <;> omega
  right_inv v := by ext <;> dsimp <;> omega
  map_rel_iff' := by
    rintro ⟨x₁, y₁, c₁⟩ ⟨x₂, y₂, c₂⟩
    simp only [hexGrid]
    fin_cases c₁ <;> fin_cases c₂ <;> simp <;> omega

/-- Central inversion automorphism of `hexGrid` swapping the two color classes. -/
private def hexFlip : hexGrid ≃g hexGrid where
  toFun v := (-v.1, -v.2.1, 1 - v.2.2)
  invFun v := (-v.1, -v.2.1, 1 - v.2.2)
  left_inv v := by
    rcases v with ⟨x, y, c⟩
    fin_cases c <;> simp
  right_inv v := by
    rcases v with ⟨x, y, c⟩
    fin_cases c <;> simp
  map_rel_iff' := by
    rintro ⟨x₁, y₁, c₁⟩ ⟨x₂, y₂, c₂⟩
    simp only [hexGrid]
    fin_cases c₁ <;> fin_cases c₂ <;> simp <;> omega

/-- `hexGrid` is vertex-transitive. -/
private theorem hexGrid_exists_aut (w : HexVertex) :
    ∃ e : hexGrid ≃g hexGrid, e (0, 0, 0) = w := by
  rcases w with ⟨x, y, c⟩
  fin_cases c
  · exact ⟨hexShift x y, by simp [hexShift]⟩
  · exact ⟨hexFlip.trans (hexShift x y), by simp [hexFlip, hexShift]⟩

/-- `hexGrid` is $3$-regular (`IsCubic`). -/
theorem isCubic_hexGrid : IsCubic hexGrid := by
  intro ⟨x, y, c⟩
  fin_cases c
  · have hset : hexGrid.neighborSet (x, y, 0) =
        {(x, y, 1), (x - 1, y, 1), (x, y - 1, 1)} := by
      ext ⟨a, b, d⟩
      simp only [SimpleGraph.mem_neighborSet, hexGrid, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq]
      fin_cases d <;> simp
    change (hexGrid.neighborSet (x, y, 0)).encard = 3
    rw [hset]
    have h12 : ((x, y, (1 : Fin 2)) : HexVertex) ≠ (x - 1, y, 1) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    have h13 : ((x, y, (1 : Fin 2)) : HexVertex) ≠ (x, y - 1, 1) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    have h23 : ((x - 1, y, (1 : Fin 2)) : HexVertex) ≠ (x, y - 1, 1) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    rw [Set.encard_insert_of_notMem (by simp [h12, h13]),
      Set.encard_insert_of_notMem (by simp [h23]), Set.encard_singleton]
    rfl
  · have hset : hexGrid.neighborSet (x, y, 1) =
        {(x, y, 0), (x + 1, y, 0), (x, y + 1, 0)} := by
      ext ⟨a, b, d⟩
      simp only [SimpleGraph.mem_neighborSet, hexGrid, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq]
      fin_cases d <;> simp
      omega
    change (hexGrid.neighborSet (x, y, 1)).encard = 3
    rw [hset]
    have h12 : ((x, y, (0 : Fin 2)) : HexVertex) ≠ (x + 1, y, 0) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    have h13 : ((x, y, (0 : Fin 2)) : HexVertex) ≠ (x, y + 1, 0) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    have h23 : ((x + 1, y, (0 : Fin 2)) : HexVertex) ≠ (x, y + 1, 0) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    rw [Set.encard_insert_of_notMem (by simp [h12, h13]),
      Set.encard_insert_of_notMem (by simp [h23]), Set.encard_singleton]
    rfl

/-- `hexGrid` is closed-twin-free (it is bipartite of degree $3$, so adjacent vertices share no
common neighbors). -/
theorem isClosedTwinFree_hexGrid : IsClosedTwinFree hexGrid := by
  intro u v ⟨huv, heq⟩
  have hvu : v ∈ closedNeighborSet hexGrid u := heq ▸ Or.inl rfl
  have hadj : hexGrid.Adj u v := hvu.resolve_left huv.symm
  -- Since hexGrid is cubic, u has a neighbor w ≠ v; by bipartiteness w ∉ N[v]!
  have hdeg : (hexGrid.neighborSet u).encard = 3 := isCubic_hexGrid u
  have h1lt : 1 < (hexGrid.neighborSet u).encard := by rw [hdeg]; norm_num
  obtain ⟨w₁, w₂, hw₁, hw₂, hw12⟩ := Set.one_lt_encard_iff.mp h1lt
  obtain ⟨w, huw, hwv⟩ : ∃ w, hexGrid.Adj u w ∧ w ≠ v := by
    by_cases h1 : w₁ = v
    · exact ⟨w₂, hw₂, fun h2 ↦ hw12 (h1.trans h2.symm)⟩
    · exact ⟨w₁, hw₁, h1⟩
  have hw_in_v : w ∈ closedNeighborSet hexGrid v := heq ▸ Or.inr huw
  have hvw : hexGrid.Adj v w := hw_in_v.resolve_left hwv
  -- Bipartiteness forbids a triangle u - v - w - u!
  have hcol : ∀ a b : HexVertex, hexGrid.Adj a b → a.2.2 ≠ b.2.2 := by
    intro a b hab
    rcases hab with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;> simp [h0, h1]
  have h1 := hcol u v hadj
  have h2 := hcol u w huw
  have h3 := hcol v w hvw
  generalize hu2 : u.2.2 = cu
  generalize hv2 : v.2.2 = cv
  generalize hw2 : w.2.2 = cw
  rw [hu2, hv2] at h1
  rw [hu2, hw2] at h2
  rw [hv2, hw2] at h3
  fin_cases cu <;> fin_cases cv <;> fin_cases cw <;> simp_all

/-- Exact hexagonal lattice norm $\max(|x|, |y|, |x + y|)$. -/
private def hexNorm (x y : ℤ) : ℕ :=
  max x.natAbs (max y.natAbs (x + y).natAbs)

/-- Exact graph distance from `(0, 0, 0)` in `hexGrid`. -/
private def hexDist : HexVertex → ℕ
  | (x, y, ⟨0, _⟩) => 2 * hexNorm x y
  | (x, y, ⟨1, _⟩) =>
    1 + min (2 * hexNorm x y) (min (2 * hexNorm (x + 1) y) (2 * hexNorm x (y + 1)))

private theorem hexNorm_step_le (x y dx dy : ℤ)
    (h : (dx = 0 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 0) ∨ (dx = -1 ∧ dy = 0) ∨
      (dx = 0 ∧ dy = 1) ∨ (dx = 0 ∧ dy = -1) ∨ (dx = 1 ∧ dy = -1) ∨ (dx = -1 ∧ dy = 1)) :
    hexNorm (x + dx) (y + dy) ≤ hexNorm x y + 1 := by
  unfold hexNorm
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem hexDist_adj_le {u v : HexVertex} (h : hexGrid.Adj u v) :
    hexDist v ≤ hexDist u + 1 := by
  have h01 : ∀ x y x' y' : ℤ,
      ((x' = x ∧ y' = y) ∨ (x' = x - 1 ∧ y' = y) ∨ (x' = x ∧ y' = y - 1)) →
      hexDist (x', y', 1) ≤ hexDist (x, y, 0) + 1 ∧
      hexDist (x, y, 0) ≤ hexDist (x', y', 1) + 1 := by
    intro x y x' y' hrel
    simp only [hexDist]
    constructor
    · rcases hrel with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
      · have := min_le_left (2 * hexNorm x y)
          (min (2 * hexNorm (x + 1) y) (2 * hexNorm x (y + 1)))
        omega
      · have h1 := min_le_right (2 * hexNorm (x - 1) y)
          (min (2 * hexNorm (x - 1 + 1) y) (2 * hexNorm (x - 1) (y + 1)))
        have h2 := min_le_left (2 * hexNorm (x - 1 + 1) y) (2 * hexNorm (x - 1) (y + 1))
        have heq : x - 1 + 1 = x := by omega
        rw [heq] at *
        omega
      · have h1 := min_le_right (2 * hexNorm x (y - 1))
          (min (2 * hexNorm (x + 1) (y - 1)) (2 * hexNorm x (y - 1 + 1)))
        have h2 := min_le_right (2 * hexNorm (x + 1) (y - 1)) (2 * hexNorm x (y - 1 + 1))
        have heq : y - 1 + 1 = y := by omega
        rw [heq] at *
        omega
    · have ha : hexNorm x y ≤ hexNorm x' y' + 1 := by
        rcases hrel with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
        · exact le_add_of_nonneg_right (Nat.zero_le 1)
        · simpa using hexNorm_step_le (x - 1) y 1 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · simpa using hexNorm_step_le x (y - 1) 0 1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      have hb : hexNorm x y ≤ hexNorm (x' + 1) y' + 1 := by
        rcases hrel with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
        · simpa using hexNorm_step_le (x + 1) y (-1) 0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · have : x - 1 + 1 = x := by omega
          rw [this]; exact le_add_of_nonneg_right (Nat.zero_le 1)
        · simpa [show x + 1 + -1 = x by omega, show y - 1 + 1 = y by omega] using
            hexNorm_step_le (x + 1) (y - 1) (-1) 1
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
      have hc : hexNorm x y ≤ hexNorm x' (y' + 1) + 1 := by
        rcases hrel with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
        · simpa using hexNorm_step_le x (y + 1) 0 (-1)
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
        · simpa [show x - 1 + 1 = x by omega, show y + 1 + -1 = y by omega] using
            hexNorm_step_le (x - 1) (y + 1) 1 (-1)
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
        · have : y - 1 + 1 = y := by omega
          rw [this]; exact le_add_of_nonneg_right (Nat.zero_le 1)
      omega
  rcases u with ⟨x₁, y₁, c₁⟩
  rcases v with ⟨x₂, y₂, c₂⟩
  rcases h with ⟨h0, h1, hrel⟩ | ⟨h0, h1, hrel⟩
  · subst h0; subst h1; exact (h01 x₁ y₁ x₂ y₂ hrel).1
  · subst h0; subst h1; exact (h01 x₂ y₂ x₁ y₁ hrel).2

private theorem hexGrid_edist_origin (v : HexVertex) :
    hexGrid.edist (0, 0, 0) v = hexDist v := by
  refine le_antisymm ?_ ?_
  · -- Upper bound by strong induction on hexDist v.
    suffices ∀ n : ℕ, ∀ w : HexVertex, hexDist w = n → hexGrid.edist (0, 0, 0) w ≤ n from
      this (hexDist v) v rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro ⟨x, y, c⟩ hdist
      fin_cases c
      · by_cases h0 : hexNorm x y = 0
        · have hx0 : x = 0 := by unfold hexNorm at h0; omega
          have hy0 : y = 0 := by unfold hexNorm at h0; omega
          subst hx0; subst hy0
          simp
        · -- Take a 2-step move reducing hexNorm x y by 1.
          have hstep2 : ∀ x' y' : ℤ,
              ((x' = x - 1 ∧ y' = y) ∨ (x' = x + 1 ∧ y' = y) ∨
               (x' = x ∧ y' = y - 1) ∨ (x' = x ∧ y' = y + 1) ∨
               (x' = x - 1 ∧ y' = y + 1) ∨ (x' = x + 1 ∧ y' = y - 1)) →
              hexGrid.edist (x', y', 0) (x, y, 0) ≤ 2 := by
            intro x' y' hr
            rcases hr with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ |
              ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy]
            · have h1 : hexGrid.Adj (x - 1, y, 0) (x - 1, y, 1) :=
                Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
              have h2 : hexGrid.Adj (x - 1, y, 1) (x, y, 0) :=
                Or.inr ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
              exact SimpleGraph.edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
            · have h1 : hexGrid.Adj (x + 1, y, 0) (x, y, 1) :=
                Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨by dsimp only; omega, rfl⟩)⟩
              have h2 : hexGrid.Adj (x, y, 1) (x, y, 0) := Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
              exact SimpleGraph.edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
            · have h1 : hexGrid.Adj (x, y - 1, 0) (x, y - 1, 1) :=
                Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
              have h2 : hexGrid.Adj (x, y - 1, 1) (x, y, 0) :=
                Or.inr ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
              exact SimpleGraph.edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
            · have h1 : hexGrid.Adj (x, y + 1, 0) (x, y, 1) :=
                Or.inl ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, by dsimp only; omega⟩)⟩
              have h2 : hexGrid.Adj (x, y, 1) (x, y, 0) := Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
              exact SimpleGraph.edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
            · have h1 : hexGrid.Adj (x - 1, y + 1, 0) (x - 1, y, 1) :=
                Or.inl ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, by dsimp only; omega⟩)⟩
              have h2 : hexGrid.Adj (x - 1, y, 1) (x, y, 0) :=
                Or.inr ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
              exact SimpleGraph.edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
            · have h1 : hexGrid.Adj (x + 1, y - 1, 0) (x, y - 1, 1) :=
                Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨by dsimp only; omega, rfl⟩)⟩
              have h2 : hexGrid.Adj (x, y - 1, 1) (x, y, 0) :=
                Or.inr ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
              exact SimpleGraph.edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
          obtain ⟨x', y', hrel, hlt⟩ : ∃ x' y' : ℤ,
              ((x' = x - 1 ∧ y' = y) ∨ (x' = x + 1 ∧ y' = y) ∨
               (x' = x ∧ y' = y - 1) ∨ (x' = x ∧ y' = y + 1) ∨
               (x' = x - 1 ∧ y' = y + 1) ∨ (x' = x + 1 ∧ y' = y - 1)) ∧
              hexNorm x' y' + 1 = hexNorm x y := by
            by_cases hx : 0 < x
            · by_cases hy : 0 ≤ y
              · exact ⟨x - 1, y, Or.inl ⟨rfl, rfl⟩, by unfold hexNorm at h0 ⊢; omega⟩
              · exact ⟨x - 1, y + 1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
                  by unfold hexNorm at h0 ⊢; omega⟩
            · by_cases hx0 : x < 0
              · by_cases hy : 0 < y
                · exact ⟨x + 1, y - 1, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))),
                    by unfold hexNorm at h0 ⊢; omega⟩
                · exact ⟨x + 1, y, Or.inr (Or.inl ⟨rfl, rfl⟩), by unfold hexNorm at h0 ⊢; omega⟩
              · have hx_eq : x = 0 := by omega
                by_cases hy : 0 < y
                · exact ⟨x, y - 1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
                    by unfold hexNorm at h0 ⊢; omega⟩
                · exact ⟨x, y + 1, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
                    by unfold hexNorm at h0 ⊢; omega⟩
          have hd_eq : hexDist (x', y', 0) + 2 = n := by
            simp only [hexDist] at hdist ⊢; omega
          have h1 := ih (hexDist (x', y', 0)) (by omega) (x', y', 0) rfl
          have h2 := hstep2 x' y' hrel
          calc hexGrid.edist (0, 0, 0) (x, y, 0)
              ≤ hexGrid.edist (0, 0, 0) (x', y', 0) + hexGrid.edist (x', y', 0) (x, y, 0) :=
                hexGrid.edist_triangle
            _ ≤ (hexDist (x', y', 0) : ℕ∞) + 2 := add_le_add h1 h2
            _ = (n : ℕ∞) := by rw [← hd_eq, Nat.cast_add]; rfl
      · -- c = 1: pick a color-0 neighbor attaining the minimum in hexDist.
        simp only [hexDist] at hdist
        obtain ⟨x', y', hadj, hmin⟩ : ∃ x' y' : ℤ,
            hexGrid.Adj (x', y', 0) (x, y, 1) ∧ hexDist (x', y', 0) + 1 = n := by
          by_cases h1 : 2 * hexNorm x y ≤ min (2 * hexNorm (x + 1) y) (2 * hexNorm x (y + 1))
          · exact ⟨x, y, Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩, by simp only [hexDist]; omega⟩
          · by_cases h2 : 2 * hexNorm (x + 1) y ≤ 2 * hexNorm x (y + 1)
            · exact ⟨x + 1, y, Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨by dsimp only; omega, rfl⟩)⟩,
                by simp only [hexDist]; omega⟩
            · exact ⟨x, y + 1, Or.inl ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, by dsimp only; omega⟩)⟩,
                by simp only [hexDist]; omega⟩
        have hrec := ih (hexDist (x', y', 0)) (by omega) (x', y', 0) rfl
        have hed1 : hexGrid.edist (x', y', 0) (x, y, 1) ≤ 1 :=
          (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le
        calc hexGrid.edist (0, 0, 0) (x, y, 1)
            ≤ hexGrid.edist (0, 0, 0) (x', y', 0) + hexGrid.edist (x', y', 0) (x, y, 1) :=
              hexGrid.edist_triangle
          _ ≤ (hexDist (x', y', 0) : ℕ∞) + 1 := add_le_add hrec hed1
          _ = (n : ℕ∞) := by rw [← hmin, Nat.cast_add]; rfl
  · -- Lower bound: every walk step increases hexDist by at most 1.
    rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨p, rfl⟩
    have hwalk : ∀ {a b : HexVertex} (q : hexGrid.Walk a b), hexDist b ≤ hexDist a + q.length := by
      intro a b q
      induction q with
      | nil => simp
      | cons hadj _ ih =>
        have hstep := hexDist_adj_le hadj
        simp only [Walk.length_cons]
        omega
    have h0 : hexDist (0, 0, 0) = 0 := by simp [hexDist, hexNorm]
    have hle := hwalk p
    rw [h0, zero_add] at hle
    dsimp only
    exact_mod_cast hle

/-- `hexGrid` is connected. -/
theorem hexGrid_connected : hexGrid.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h1 : hexGrid.Reachable (0, 0, 0) u :=
    SimpleGraph.edist_ne_top_iff_reachable.mp
      (by rw [hexGrid_edist_origin]; exact ENat.natCast_ne_top _)
  have h2 : hexGrid.Reachable (0, 0, 0) v :=
    SimpleGraph.edist_ne_top_iff_reachable.mp
      (by rw [hexGrid_edist_origin]; exact ENat.natCast_ne_top _)
  exact h1.symm.trans h2

/-- `hexGrid` has slow growth ($|B_{r+1}[w]| / |B_r[w]| \to 1$, quadratic ball growth). -/
theorem hasSlowGrowth_hexGrid : HasSlowGrowth hexGrid := by
  refine ⟨hexGrid_connected, (0, 0, 0), ?_⟩
  have hfin : ∀ r : ℕ, (closedBallSet hexGrid (0, 0, 0) r).Finite :=
    finite_closedBallSet_of_degree_le (Δ := 3) (fun v ↦ by rw [isCubic_hexGrid v]; rfl) (0, 0, 0)
  -- Upper bound on sphere size |B_{r+1} \ B_r| ≤ 24 * (r + 2).
  have hsphere_le : ∀ r : ℕ,
      (closedBallSet hexGrid (0, 0, 0) (r + 1)).ncard -
        (closedBallSet hexGrid (0, 0, 0) r).ncard ≤ 24 * (r + 2) := fun r ↦ by
    have hsub_ball : closedBallSet hexGrid (0, 0, 0) r ⊆
        closedBallSet hexGrid (0, 0, 0) (r + 1) := closedBallSet_mono _ _ (Nat.le_succ r)
    have hdiff_eq : (closedBallSet hexGrid (0, 0, 0) (r + 1)).ncard -
        (closedBallSet hexGrid (0, 0, 0) r).ncard =
        (closedBallSet hexGrid (0, 0, 0) (r + 1) \ closedBallSet hexGrid (0, 0, 0) r).ncard :=
      (Set.ncard_sdiff hsub_ball (hfin r)).symm
    rw [hdiff_eq]
    -- Every v in the shell has hexDist v = r + 1.
    -- Build an explicit finite cover of {v | hexDist v = r + 1} of size ≤ 24 * (r + 2).
    let k : ℤ := (r + 1) / 2
    let I : Finset ℤ := Finset.Icc (-(r + 1 : ℤ)) (r + 1 : ℤ)
    -- Cover of {(x, y) | hexNorm x y = k}: at most 6 lines of length ≤ 2r + 3.
    let shell0 (m : ℕ) : Finset (ℤ × ℤ) :=
      let J : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
      (J.image fun t ↦ ((m : ℤ), t)) ∪ (J.image fun t ↦ (-(m : ℤ), t)) ∪
      (J.image fun t ↦ (t, (m : ℤ))) ∪ (J.image fun t ↦ (t, -(m : ℤ))) ∪
      (J.image fun t ↦ (t, (m : ℤ) - t)) ∪ (J.image fun t ↦ (t, -(m : ℤ) - t))
    have hshell0_mem : ∀ (m : ℕ) (x y : ℤ), hexNorm x y = m → (x, y) ∈ shell0 m := by
      intro m x y hm
      have hx : -(m : ℤ) ≤ x ∧ x ≤ m := by unfold hexNorm at hm; omega
      have hy : -(m : ℤ) ≤ y ∧ y ≤ m := by unfold hexNorm at hm; omega
      have hcases : x = m ∨ x = -(m : ℤ) ∨ y = m ∨ y = -(m : ℤ) ∨
          x + y = m ∨ x + y = -(m : ℤ) := by unfold hexNorm at hm; omega
      simp only [shell0, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
      rcases hcases with rfl | rfl | rfl | rfl | hxy | hxy
      · left; left; left; left; left; exact ⟨y, hy, rfl, rfl⟩
      · left; left; left; left; right; exact ⟨y, hy, rfl, rfl⟩
      · left; left; left; right; exact ⟨x, hx, rfl, rfl⟩
      · left; left; right; exact ⟨x, hx, rfl, rfl⟩
      · left; right; exact ⟨x, hx, rfl, by omega⟩
      · right; exact ⟨x, hx, rfl, by omega⟩
    have hshell0_card : ∀ m : ℕ, (shell0 m).card ≤ 6 * (2 * m + 1) := fun m ↦ by
      have hJ : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by
        rw [Int.card_Icc]; omega
      have hle : ∀ f : ℤ → ℤ × ℤ, ((Finset.Icc (-(m : ℤ)) (m : ℤ)).image f).card ≤ 2 * m + 1 :=
        fun f ↦ Finset.card_image_le.trans hJ.le
      unfold shell0
      calc _ ≤ _ := Finset.card_union_le _ _
        _ ≤ _ := add_le_add (Finset.card_union_le _ _) (hle _)
        _ ≤ _ := add_le_add (add_le_add (Finset.card_union_le _ _) (hle _)) le_rfl
        _ ≤ _ := add_le_add
            (add_le_add (add_le_add (Finset.card_union_le _ _) (hle _)) le_rfl) le_rfl
        _ ≤ _ := add_le_add
            (add_le_add (add_le_add (add_le_add (Finset.card_union_le _ _) (hle _)) le_rfl) le_rfl)
            le_rfl
        _ ≤ _ := by have := hle (fun t ↦ ((m : ℤ), t)); have := hle (fun t ↦ (-(m : ℤ), t)); omega
    let cover : Finset HexVertex :=
      ((shell0 ((r + 1) / 2)).image fun p ↦ (p.1, p.2, (0 : Fin 2))) ∪
      ((shell0 (r / 2)).image fun p ↦ (p.1, p.2, (1 : Fin 2))) ∪
      ((shell0 (r / 2)).image fun p ↦ (p.1 - 1, p.2, (1 : Fin 2))) ∪
      ((shell0 (r / 2)).image fun p ↦ (p.1, p.2 - 1, (1 : Fin 2)))
    have hsub_cov : closedBallSet hexGrid (0, 0, 0) (r + 1) \ closedBallSet hexGrid (0, 0, 0) r ⊆
        (cover : Set HexVertex) := by
      rintro ⟨x, y, c⟩ ⟨h1, h2⟩
      rw [mem_closedBallSet, hexGrid_edist_origin, Nat.cast_le] at h1 h2
      have hd : hexDist (x, y, c) = r + 1 := by omega
      simp only [cover, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
        Prod.mk.injEq]
      fin_cases c
      · simp only [hexDist] at hd
        left; left; left
        exact ⟨(x, y), hshell0_mem _ x y (by omega), rfl, rfl, rfl⟩
      · simp only [hexDist] at hd
        have hmin : 2 * hexNorm x y = r ∨ 2 * hexNorm (x + 1) y = r ∨
          2 * hexNorm x (y + 1) = r := by
          omega
        rcases hmin with h | h | h
        · left; left; right
          exact ⟨(x, y), hshell0_mem _ x y (by omega), rfl, rfl, rfl⟩
        · left; right
          exact ⟨(x + 1, y), hshell0_mem _ (x + 1) y (by omega), by omega, rfl, rfl⟩
        · right
          exact ⟨(x, y + 1), hshell0_mem _ x (y + 1) (by omega), rfl, by omega, rfl⟩
    calc (closedBallSet hexGrid (0, 0, 0) (r + 1) \ closedBallSet hexGrid (0, 0, 0) r).ncard
        ≤ (cover : Set HexVertex).ncard := Set.ncard_le_ncard hsub_cov (Set.toFinite _)
      _ = cover.card := Set.ncard_coe_finset cover
      _ ≤ 6 * (2 * ((r + 1) / 2) + 1) + 3 * (6 * (2 * (r / 2) + 1)) := by
          unfold cover
          have h0 : ((shell0 ((r + 1) / 2)).image
              fun p : ℤ × ℤ ↦ (p.1, p.2, (0 : Fin 2))).card ≤ 6 * (2 * ((r + 1) / 2) + 1) :=
            Finset.card_image_le.trans (hshell0_card ((r + 1) / 2))
          have h1 : ((shell0 (r / 2)).image
              fun p : ℤ × ℤ ↦ (p.1, p.2, (1 : Fin 2))).card ≤ 6 * (2 * (r / 2) + 1) :=
            Finset.card_image_le.trans (hshell0_card (r / 2))
          have h2 : ((shell0 (r / 2)).image
              fun p : ℤ × ℤ ↦ (p.1 - 1, p.2, (1 : Fin 2))).card ≤ 6 * (2 * (r / 2) + 1) :=
            Finset.card_image_le.trans (hshell0_card (r / 2))
          have h3 : ((shell0 (r / 2)).image
              fun p : ℤ × ℤ ↦ (p.1, p.2 - 1, (1 : Fin 2))).card ≤ 6 * (2 * (r / 2) + 1) :=
            Finset.card_image_le.trans (hshell0_card (r / 2))
          have hu1 := Finset.card_union_le
            (((shell0 ((r + 1) / 2)).image fun p : ℤ × ℤ ↦ (p.1, p.2, (0 : Fin 2))) ∪
             ((shell0 (r / 2)).image fun p : ℤ × ℤ ↦ (p.1, p.2, (1 : Fin 2))) ∪
             ((shell0 (r / 2)).image fun p : ℤ × ℤ ↦ (p.1 - 1, p.2, (1 : Fin 2))))
            ((shell0 (r / 2)).image fun p : ℤ × ℤ ↦ (p.1, p.2 - 1, (1 : Fin 2)))
          have hu2 := Finset.card_union_le
            (((shell0 ((r + 1) / 2)).image fun p : ℤ × ℤ ↦ (p.1, p.2, (0 : Fin 2))) ∪
             ((shell0 (r / 2)).image fun p : ℤ × ℤ ↦ (p.1, p.2, (1 : Fin 2))))
            ((shell0 (r / 2)).image fun p : ℤ × ℤ ↦ (p.1 - 1, p.2, (1 : Fin 2)))
          have hu3 := Finset.card_union_le
            ((shell0 ((r + 1) / 2)).image fun p : ℤ × ℤ ↦ (p.1, p.2, (0 : Fin 2)))
            ((shell0 (r / 2)).image fun p : ℤ × ℤ ↦ (p.1, p.2, (1 : Fin 2)))
          omega
      _ ≤ 24 * (r + 2) := by omega
  -- Lower bound on ball size: (r / 4 + 1)^2 ≤ |B_r|.
  have hball_ge : ∀ r : ℕ, (r / 4 + 1) ^ 2 ≤ (closedBallSet hexGrid (0, 0, 0) r).ncard := fun r ↦ by
    let m := r / 4
    let box : Finset HexVertex :=
      ((Finset.range (m + 1)).product (Finset.range (m + 1))).image
        fun p ↦ ((p.1 : ℤ), (p.2 : ℤ), (0 : Fin 2))
    have hsub : (box : Set HexVertex) ⊆ closedBallSet hexGrid (0, 0, 0) r := by
      intro v hv
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      rw [Finset.mem_range] at ha hb
      rw [mem_closedBallSet, hexGrid_edist_origin, Nat.cast_le]
      simp only [hexDist, hexNorm]
      omega
    have hcard_box : box.card = (m + 1) ^ 2 := by
      rw [Finset.card_image_of_injective]
      · simp [sq]
      · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
        simp only [Prod.mk.injEq, Nat.cast_inj] at h
        exact Prod.ext h.1 h.2.1
    rw [← hcard_box, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (hfin r)
  -- Squeeze ratio |B_{r+1}| / |B_r| between 1 and 1 + 24(r+2) / (r/4 + 1)^2 → 1!
  have hlo : ∀ r : ℕ, (1 : ℝ) ≤
      ((closedBallSet hexGrid (0, 0, 0) (r + 1)).ncard : ℝ) /
        ((closedBallSet hexGrid (0, 0, 0) r).ncard : ℝ) := fun r ↦ by
    have hpos : (0 : ℝ) < ((closedBallSet hexGrid (0, 0, 0) r).ncard : ℝ) := by
      have hge := hball_ge r
      have h0 : 0 < (r / 4 + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
      exact Nat.cast_pos.mpr (lt_of_lt_of_le h0 hge)
    rw [one_le_div hpos]
    exact Nat.cast_le.mpr (Set.ncard_le_ncard (closedBallSet_mono _ _ (Nat.le_succ r)) (hfin (r +
      1)))
  have hhi : ∀ r : ℕ,
      ((closedBallSet hexGrid (0, 0, 0) (r + 1)).ncard : ℝ) /
        ((closedBallSet hexGrid (0, 0, 0) r).ncard : ℝ) ≤
      1 + (24 * ((r : ℝ) + 2)) / (((r / 4 : ℕ) : ℝ) + 1) ^ 2 := fun r ↦ by
    have hbr_le : (closedBallSet hexGrid (0, 0, 0) r).ncard ≤
        (closedBallSet hexGrid (0, 0, 0) (r + 1)).ncard :=
      Set.ncard_le_ncard (closedBallSet_mono _ _ (Nat.le_succ r)) (hfin (r + 1))
    have hdiff := hsphere_le r
    have hge := hball_ge r
    have hpos : (0 : ℝ) < ((closedBallSet hexGrid (0, 0, 0) r).ncard : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.pow_pos (Nat.succ_pos _)) hge)
    have hnum_le : ((closedBallSet hexGrid (0, 0, 0) (r + 1)).ncard : ℝ) ≤
        ((closedBallSet hexGrid (0, 0, 0) r).ncard : ℝ) + 24 * ((r : ℝ) + 2) := by
      have : (closedBallSet hexGrid (0, 0, 0) (r + 1)).ncard ≤
          (closedBallSet hexGrid (0, 0, 0) r).ncard + 24 * (r + 2) := by omega
      exact_mod_cast this
    have hden_ge : (((r / 4 : ℕ) : ℝ) + 1) ^ 2 ≤
      ((closedBallSet hexGrid (0, 0, 0) r).ncard : ℝ) := by
      exact_mod_cast hge
    calc ((closedBallSet hexGrid (0, 0, 0) (r + 1)).ncard : ℝ) /
          ((closedBallSet hexGrid (0, 0, 0) r).ncard : ℝ)
        ≤ (((closedBallSet hexGrid (0, 0, 0) r).ncard : ℝ) + 24 * ((r : ℝ) + 2)) /
            ((closedBallSet hexGrid (0, 0, 0) r).ncard : ℝ) :=
          div_le_div_of_nonneg_right hnum_le hpos.le
      _ = 1 + (24 * ((r : ℝ) + 2)) / ((closedBallSet hexGrid (0, 0, 0) r).ncard : ℝ) := by
          field_simp [hpos.ne']
      _ ≤ 1 + (24 * ((r : ℝ) + 2)) / (((r / 4 : ℕ) : ℝ) + 1) ^ 2 := by
          gcongr
  have htend_hi : Tendsto (fun r : ℕ ↦ 1 + (24 * ((r : ℝ) + 2)) / (((r / 4 : ℕ) : ℝ) + 1) ^ 2)
      atTop (𝓝 1) := by
    have hzero : Tendsto (fun r : ℕ ↦ (24 * ((r : ℝ) + 2)) / (((r / 4 : ℕ) : ℝ) + 1) ^ 2)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1600 / ε)
      refine ⟨max N 8, fun r hr ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      have hr8 : 8 ≤ r := le_trans (le_max_right _ _) hr
      have hrN : N ≤ r := le_trans (le_max_left _ _) hr
      have hq : (r : ℝ) / 4 ≤ ((r / 4 : ℕ) : ℝ) + 1 := by
        have : r < 4 * (r / 4 + 1) := by omega
        have : (r : ℝ) < 4 * (((r / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast this
        linarith
      have hden : ((r : ℝ) / 4) ^ 2 ≤ (((r / 4 : ℕ) : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq 2
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hnum : 24 * ((r : ℝ) + 2) ≤ 100 * (r : ℝ) := by
        have : (8 : ℝ) ≤ r := by exact_mod_cast hr8
        linarith
      calc (24 * ((r : ℝ) + 2)) / (((r / 4 : ℕ) : ℝ) + 1) ^ 2
          ≤ (100 * (r : ℝ)) / ((r : ℝ) / 4) ^ 2 :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 1600 / (r : ℝ) := by field_simp [hr_pos.ne']; ring
        _ < ε := by
            rw [div_lt_iff₀ hr_pos]
            have h1 := (div_lt_iff₀ hε).mp hN
            have h2 : (N : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrN
            nlinarith
    simpa using tendsto_const_nhds.add hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_hi hlo hhi

/-- Periodic RED:IC on `hexGrid` of period `(3, 1)` and exact density $4/6 = 2/3$
(`paper.md:272`, Theorem 13): contains both vertices in columns $x \equiv 0 \pmod 3$, the color-$0$
vertex in columns $x \equiv 1 \pmod 3$, and the color-$1$ vertex in columns $x \equiv 2 \pmod 3$. -/
def hexGridCode : Set HexVertex :=
  {v : HexVertex |
    v.1 % 3 = 0 ∨ (v.1 % 3 = 1 ∧ v.2.2 = 0) ∨ (v.1 % 3 = 2 ∧ v.2.2 = 1)}

/-- `hexGridCode` is invariant under horizontal shifts by `3 * k` and any vertical shift `dy`. -/
private theorem hexGridCode_shift (k dy : ℤ) (v : HexVertex) :
    hexShift (3 * k) dy v ∈ hexGridCode ↔ v ∈ hexGridCode := by
  simp only [hexShift, hexGridCode, Set.mem_ofPred_eq]
  have hmod : (v.1 + 3 * k) % 3 = v.1 % 3 := by omega
  simp [hmod]

private theorem hexGridCode_two_dom (w : HexVertex) :
    IsAtLeastKDominated hexGrid hexGridCode 2 w := by
  rcases w with ⟨x, y, c⟩
  rw [isAtLeastKDominated_two_iff]
  let e := hexShift (-(3 * (x / 3))) (-y)
  have hdom_shift : ∀ (r : Fin 3) (d : Fin 2),
      ∃ a ∈ identifyingSet hexGrid hexGridCode ((r.val : ℤ), 0, d),
        ∃ b ∈ identifyingSet hexGrid hexGridCode ((r.val : ℤ), 0, d), a ≠ b := by
    intro r d
    fin_cases r <;> fin_cases d <;> dsimp only
    · exact ⟨(0, 0, 0), ⟨Or.inl rfl, by simp [hexGridCode]⟩,
        (0, 0, 1), ⟨Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩), by simp [hexGridCode]⟩,
        by decide⟩
    · exact ⟨(0, 0, 1), ⟨Or.inl rfl, by simp [hexGridCode]⟩,
        (0, 0, 0), ⟨Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩), by simp [hexGridCode]⟩,
        by decide⟩
    · exact ⟨(1, 0, 0), ⟨Or.inl rfl, by simp [hexGridCode]⟩,
        (0, 0, 1), ⟨Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide, rfl⟩)⟩),
          by simp [hexGridCode]⟩, by decide⟩
    · exact ⟨(1, 0, 0), ⟨Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩), by simp [hexGridCode]⟩,
        (1, 1, 0), ⟨Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, by decide⟩)⟩),
          by simp [hexGridCode]⟩, by decide⟩
    · exact ⟨(2, 0, 1), ⟨Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩), by simp [hexGridCode]⟩,
        (2, -1, 1), ⟨Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, by decide⟩)⟩),
          by simp [hexGridCode]⟩, by decide⟩
    · exact ⟨(2, 0, 1), ⟨Or.inl rfl, by simp [hexGridCode]⟩,
        (3, 0, 0), ⟨Or.inr (Or.inr ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide, rfl⟩)⟩),
          by simp [hexGridCode]⟩, by decide⟩
  let r : Fin 3 := ⟨(x % 3).toNat, by omega⟩
  have hr : (r.val : ℤ) = x % 3 := by simp [r]; omega
  have hev : e (x, y, c) = ((r.val : ℤ), 0, c) :=
    Prod.ext (by dsimp [e, hexShift]; omega) (Prod.ext (by dsimp [e, hexShift]; omega) rfl)
  obtain ⟨a, ha, b, hb, hab⟩ := hdom_shift r c
  have hinv : e.symm '' hexGridCode = hexGridCode := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 : e.symm w = hexShift (3 * (x / 3)) y w :=
        Prod.ext (by dsimp [e, hexShift]; omega) (Prod.ext (by dsimp [e, hexShift]; omega) rfl)
      rw [h1, hexGridCode_shift]; exact hw
    · intro hz
      refine ⟨e z, ?_, e.symm_apply_apply z⟩
      have h1 : e z = hexShift (3 * (-(x / 3))) (-y) z :=
        Prod.ext (by dsimp [e, hexShift]; omega) rfl
      rw [h1, hexGridCode_shift]; exact hz
  have ha' : e.symm a ∈ identifyingSet hexGrid hexGridCode (x, y, c) := by
    have : e.symm a ∈ e.symm '' identifyingSet hexGrid hexGridCode ((r.val : ℤ), 0, c) :=
      ⟨a, ha, rfl⟩
    rw [iso_image_identifyingSet, hinv, ← hev, e.symm_apply_apply] at this
    exact this
  have hb' : e.symm b ∈ identifyingSet hexGrid hexGridCode (x, y, c) := by
    have : e.symm b ∈ e.symm '' identifyingSet hexGrid hexGridCode ((r.val : ℤ), 0, c) :=
      ⟨b, hb, rfl⟩
    rw [iso_image_identifyingSet, hinv, ← hev, e.symm_apply_apply] at this
    exact this
  exact ⟨e.symm a, ha', e.symm b, hb', fun h ↦ hab (e.symm.injective h)⟩

private theorem hexGridCode_adj_dist2 (r : Fin 3) (c : Fin 2) (v : HexVertex)
    (hadj : hexGrid.Adj ((r.val : ℤ), 0, c) v) :
    IsKDistinguished hexGrid hexGridCode 2 ((r.val : ℤ), 0, c) v := by
  rcases v with ⟨vx, vy, vd⟩
  rw [isKDistinguished_two_iff]
  have hcases : (c = 0 ∧ vd = 1 ∧
      ((vx = r.val ∧ vy = 0) ∨ (vx = (r.val : ℤ) - 1 ∧ vy = 0) ∨
       (vx = r.val ∧ vy = -1))) ∨
      (c = 1 ∧ vd = 0 ∧
      ((vx = r.val ∧ vy = 0) ∨ (vx = (r.val : ℤ) + 1 ∧ vy = 0) ∨
       (vx = r.val ∧ vy = 1))) := by
    rcases hadj with ⟨h0, h1, h⟩ | ⟨h0, h1, h⟩
    · left; refine ⟨h0, h1, ?_⟩
      dsimp only at h
      rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> [left; (right; left); (right; right)] <;>
        exact ⟨by omega, by omega⟩
    · right; refine ⟨h0, h1, ?_⟩
      dsimp only at h
      rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> [left; (right; left); (right; right)] <;>
        exact ⟨by omega, by omega⟩
  have hmem_l : ∀ w : HexVertex, hexGrid.Adj ((r.val : ℤ), 0, c) w → w ≠ (vx, vy, vd) →
      w ∈ hexGridCode →
      w ∈ identifyingSet hexGrid hexGridCode ((r.val : ℤ), 0, c) ∆
        identifyingSet hexGrid hexGridCode (vx, vy, vd) := fun w h1 h2 h3 ↦ by
    left; refine ⟨⟨Or.inr h1, h3⟩, fun h ↦ ?_⟩
    rcases h.1 with rfl | h4
    · exact h2 rfl
    · rcases hadj with ⟨hc0, hd1, _⟩ | ⟨hc1, hd0, _⟩ <;>
      rcases h1 with ⟨_, hw1, _⟩ | ⟨_, hw0, _⟩ <;>
      rcases h4 with ⟨_, hw1', _⟩ | ⟨_, hw0', _⟩ <;> simp_all
  have hmem_r : ∀ w : HexVertex, hexGrid.Adj (vx, vy, vd) w → w ≠ ((r.val : ℤ), 0, c) →
      w ∈ hexGridCode →
      w ∈ identifyingSet hexGrid hexGridCode ((r.val : ℤ), 0, c) ∆
        identifyingSet hexGrid hexGridCode (vx, vy, vd) := fun w h1 h2 h3 ↦ by
    right; refine ⟨⟨Or.inr h1, h3⟩, fun h ↦ ?_⟩
    rcases h.1 with rfl | h4
    · exact h2 rfl
    · rcases hadj with ⟨hc0, hd1, _⟩ | ⟨hc1, hd0, _⟩ <;>
      rcases h1 with ⟨_, hw1, _⟩ | ⟨_, hw0, _⟩ <;>
      rcases h4 with ⟨_, hw1', _⟩ | ⟨_, hw0', _⟩ <;> simp_all
  rcases hcases with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
  · fin_cases r <;> dsimp only at h hadj hmem_l hmem_r ⊢ <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(-1, 0, 1), hmem_l _ (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide,
        rfl⟩)⟩) (by decide) (by simp [hexGridCode]),
        (1, 0, 0), hmem_r _ (Or.inr ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide,
          rfl⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(0, 0, 1), hmem_l _ (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl,
        rfl⟩⟩) (by decide) (by simp [hexGridCode]),
        (0, -1, 1), hmem_l _ (Or.inl ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl,
          by decide⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(0, 0, 1), hmem_l _ (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl,
        rfl⟩⟩) (by decide) (by simp [hexGridCode]),
        (-1, 0, 1), hmem_l _ (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide,
          rfl⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(0, 0, 1), hmem_l _ (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide,
        rfl⟩)⟩) (by decide) (by simp [hexGridCode]),
        (1, 1, 0), hmem_r _ (Or.inr ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl,
          by decide⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(0, 0, 0), hmem_r _ (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl,
        rfl⟩⟩) (by decide) (by simp [hexGridCode]),
        (0, 1, 0), hmem_r _ (Or.inr ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl,
          by decide⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(0, 0, 1), hmem_l _ (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide,
        rfl⟩)⟩) (by decide) (by simp [hexGridCode]),
        (1, -1, 0), hmem_r _ (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl,
          rfl⟩⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(2, -1, 1), hmem_l _ (Or.inl ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl,
        by decide⟩)⟩) (by decide) (by simp [hexGridCode]),
        (3, 0, 0), hmem_r _ (Or.inr ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide,
          rfl⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(2, 0, 1), hmem_l _ (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl,
        rfl⟩⟩) (by decide) (by simp [hexGridCode]),
        (2, -1, 1), hmem_l _ (Or.inl ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl,
          by decide⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(2, 0, 1), hmem_l _ (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl,
        rfl⟩⟩) (by decide) (by simp [hexGridCode]),
        (3, -1, 0), hmem_r _ (Or.inr ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide,
          rfl⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
  · fin_cases r <;> dsimp only at h hadj hmem_l hmem_r ⊢ <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(1, 0, 0), hmem_l _ (Or.inr ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide,
        rfl⟩)⟩) (by decide) (by simp [hexGridCode]),
        (-1, 0, 1), hmem_r _ (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide,
          rfl⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(0, 0, 0), hmem_l _ (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl,
        rfl⟩⟩) (by decide) (by simp [hexGridCode]),
        (0, 1, 0), hmem_l _ (Or.inr ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl,
          by decide⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(0, 0, 0), hmem_l _ (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl,
        rfl⟩⟩) (by decide) (by simp [hexGridCode]),
        (1, 0, 0), hmem_l _ (Or.inr ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide,
          rfl⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(1, 1, 0), hmem_l _ (Or.inr ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl,
        by decide⟩)⟩) (by decide) (by simp [hexGridCode]),
        (0, 0, 1), hmem_r _ (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide,
          rfl⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(1, 0, 0), hmem_l _ (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl,
        rfl⟩⟩) (by decide) (by simp [hexGridCode]),
        (1, 1, 0), hmem_l _ (Or.inr ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl,
          by decide⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(1, 0, 0), hmem_l _ (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl,
        rfl⟩⟩) (by decide) (by simp [hexGridCode]),
        (0, 1, 1), hmem_r _ (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide,
          rfl⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(3, 0, 0), hmem_l _ (Or.inr ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide,
        rfl⟩)⟩) (by decide) (by simp [hexGridCode]),
        (2, -1, 1), hmem_r _ (Or.inl ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl,
          by decide⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(3, 0, 1), hmem_r _ (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl,
        rfl⟩⟩) (by decide) (by simp [hexGridCode]),
        (3, -1, 1), hmem_r _ (Or.inl ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl,
          by decide⟩)⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩
    · exact ⟨(3, 0, 0), hmem_l _ (Or.inr ⟨rfl, rfl, Or.inr (Or.inl ⟨by decide,
        rfl⟩)⟩) (by decide) (by simp [hexGridCode]),
        (2, 1, 1), hmem_r _ (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl,
          rfl⟩⟩) (by decide) (by simp [hexGridCode]),
        by decide⟩

/-- `hexGridCode` is a redundant identifying code on `hexGrid`. -/
theorem isRedIC_hexGridCode : IsRedundantIdentifyingCode hexGrid hexGridCode := by
  refine isRedundantIdentifyingCode_of_edist_le_two hexGridCode_two_dom ?_
  intro u v huv _
  rcases u with ⟨x, y, c⟩
  let e := hexShift (-(3 * (x / 3))) (-y)
  have hinv : e '' hexGridCode = hexGridCode := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have h1 : e w = hexShift (3 * (-(x / 3))) (-y) w :=
        Prod.ext (by dsimp [e, hexShift]; omega) rfl
      rw [h1, hexGridCode_shift]; exact hw
    · intro hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      have h1 : e.symm z = hexShift (3 * (x / 3)) y z :=
        Prod.ext (by dsimp [e, hexShift]; omega) (Prod.ext (by dsimp [e, hexShift]; omega) rfl)
      rw [h1, hexGridCode_shift]; exact hz
  suffices hshifted : IsKDistinguished hexGrid hexGridCode 2 (e (x, y, c)) (e v) by
    rw [isKDistinguished_two_iff] at hshifted ⊢
    obtain ⟨a, ha, b, hb, hab⟩ := hshifted
    have hmap : ∀ z, z ∈ identifyingSet hexGrid hexGridCode (e (x, y, c)) ∆
        identifyingSet hexGrid hexGridCode (e v) →
        e.symm z ∈ identifyingSet hexGrid hexGridCode (x, y, c) ∆
          identifyingSet hexGrid hexGridCode v := fun z hz ↦ by
      have h1 : e '' identifyingSet hexGrid hexGridCode (x, y, c) =
          identifyingSet hexGrid hexGridCode (e (x, y, c)) := by
        rw [iso_image_identifyingSet, hinv]
      have h2 : e '' identifyingSet hexGrid hexGridCode v =
          identifyingSet hexGrid hexGridCode (e v) := by
        rw [iso_image_identifyingSet, hinv]
      rw [← h1, ← h2] at hz
      rcases hz with ⟨⟨w, hw, rfl⟩, hnot⟩ | ⟨⟨w, hw, rfl⟩, hnot⟩
      · left; refine ⟨by simpa using hw, fun h ↦ hnot ⟨e.symm (e w), h, e.apply_symm_apply _⟩⟩
      · right; refine ⟨by simpa using hw, fun h ↦ hnot ⟨e.symm (e w), h, e.apply_symm_apply _⟩⟩
    exact ⟨e.symm a, hmap a ha, e.symm b, hmap b hb, fun h ↦ hab (e.symm.injective h)⟩
  have huv' : e (x, y, c) ≠ e v := fun h ↦ huv (e.injective h)
  let r : Fin 3 := ⟨(x % 3).toNat, by omega⟩
  have hr : (r.val : ℤ) = x % 3 := by simp [r]; omega
  have hu' : e (x, y, c) = ((r.val : ℤ), 0, c) :=
    Prod.ext (by dsimp [e, hexShift]; omega) (Prod.ext (by dsimp [e, hexShift]; omega) rfl)
  rw [hu'] at huv' ⊢
  by_cases hadj : hexGrid.Adj ((r.val : ℤ), 0, c) (e v)
  · exact hexGridCode_adj_dist2 r c (e v) hadj
  · -- Non-adjacent distinct vertices in `hexGrid` share at most ONE common neighbor (girth 6)!
    have huniq : ∀ z₁ z₂ : HexVertex,
        z₁ ∈ closedNeighborSet hexGrid ((r.val : ℤ), 0, c) ∩ closedNeighborSet hexGrid (e v) →
        z₂ ∈ closedNeighborSet hexGrid ((r.val : ℤ), 0, c) ∩ closedNeighborSet hexGrid (e v) →
        z₁ = z₂ := by
      intro z₁ z₂ h1 h2
      have hu1 : hexGrid.Adj ((r.val : ℤ), 0, c) z₁ :=
        h1.1.resolve_left fun h ↦ hadj (h ▸ (h1.2.resolve_left (h ▸ huv')).symm)
      have hv1 : hexGrid.Adj (e v) z₁ :=
        h1.2.resolve_left fun h ↦ hadj (h ▸ hu1)
      have hu2 : hexGrid.Adj ((r.val : ℤ), 0, c) z₂ :=
        h2.1.resolve_left fun h ↦ hadj (h ▸ (h2.2.resolve_left (h ▸ huv')).symm)
      have hv2 : hexGrid.Adj (e v) z₂ :=
        h2.2.resolve_left fun h ↦ hadj (h ▸ hu2)
      rcases z₁ with ⟨x₁, y₁, d₁⟩
      rcases z₂ with ⟨x₂, y₂, d₂⟩
      rcases hv_eq : e v with ⟨vx, vy, vc⟩
      rw [hv_eq] at hv1 hv2 huv'
      simp only [hexGrid] at hu1 hv1 hu2 hv2
      have hdiff_inj : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℤ,
          ((a₁ = 0 ∧ a₂ = 0) ∨ (a₁ = -1 ∧ a₂ = 0) ∨ (a₁ = 0 ∧ a₂ = -1)) →
          ((b₁ = 0 ∧ b₂ = 0) ∨ (b₁ = -1 ∧ b₂ = 0) ∨ (b₁ = 0 ∧ b₂ = -1)) →
          ((c₁ = 0 ∧ c₂ = 0) ∨ (c₁ = -1 ∧ c₂ = 0) ∨ (c₁ = 0 ∧ c₂ = -1)) →
          ((d₁ = 0 ∧ d₂ = 0) ∨ (d₁ = -1 ∧ d₂ = 0) ∨ (d₁ = 0 ∧ d₂ = -1)) →
          a₁ - b₁ = c₁ - d₁ → a₂ - b₂ = c₂ - d₂ → ¬(a₁ = b₁ ∧ a₂ = b₂) →
          a₁ = c₁ ∧ a₂ = c₂ := by
        rintro _ _ _ _ _ _ _ _
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
      rcases hu1 with ⟨hc0, hd1, hu1⟩ | ⟨hc1, hd1, hu1⟩
      · rcases hv1 with ⟨hvc0, _, hv1⟩ | ⟨hvc1, hbad, _⟩
        · rcases hu2 with ⟨_, hd2, hu2⟩ | ⟨hbad, _, _⟩
          · rcases hv2 with ⟨_, _, hv2⟩ | ⟨hbad, _, _⟩
            · have hne : ¬((r.val : ℤ) = vx ∧ (0 : ℤ) = vy) := fun ⟨hx, hy⟩ ↦
                huv' (Prod.ext hx (Prod.ext hy (hc0.trans hvc0.symm)))
              have hmem : ∀ a b p q : ℤ,
                  ((a = p ∧ b = q) ∨ (a = p - 1 ∧ b = q) ∨ (a = p ∧ b = q - 1)) →
                  ((a - p = 0 ∧ b - q = 0) ∨ (a - p = -1 ∧ b - q = 0) ∨
                    (a - p = 0 ∧ b - q = -1)) := by
                intro a b p q h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              have ⟨hx, hy⟩ := hdiff_inj (x₁ - r.val) (y₁ - 0) (x₁ - vx) (y₁ - vy)
                (x₂ - r.val) (y₂ - 0) (x₂ - vx) (y₂ - vy)
                (hmem _ _ _ _ hu1) (hmem _ _ _ _ hv1) (hmem _ _ _ _ hu2) (hmem _ _ _ _ hv2)
                (by omega) (by omega) (by omega)
              have hx' : x₁ = x₂ := by omega
              have hy' : y₁ = y₂ := by omega
              exact Prod.ext hx' (Prod.ext hy' (hd1.trans hd2.symm))
            · simp [hvc0] at hbad
          · simp [hc0] at hbad
        · simp [hd1] at hbad
      · rcases hv1 with ⟨_, hbad, _⟩ | ⟨hvc1, _, hv1⟩
        · simp [hd1] at hbad
        · rcases hu2 with ⟨hbad, _, _⟩ | ⟨_, hd2, hu2⟩
          · simp [hc1] at hbad
          · rcases hv2 with ⟨hbad, _, _⟩ | ⟨_, _, hv2⟩
            · simp [hvc1] at hbad
            · have hne : ¬((r.val : ℤ) = vx ∧ (0 : ℤ) = vy) := fun ⟨hx, hy⟩ ↦
                huv' (Prod.ext hx (Prod.ext hy (hc1.trans hvc1.symm)))
              have hmem : ∀ a b p q : ℤ,
                  ((a = p ∧ b = q) ∨ (a = p - 1 ∧ b = q) ∨ (a = p ∧ b = q - 1)) →
                  ((a - p = 0 ∧ b - q = 0) ∨ (a - p = -1 ∧ b - q = 0) ∨
                    (a - p = 0 ∧ b - q = -1)) := by
                intro a b p q h; rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega
              have ⟨hx, hy⟩ := hdiff_inj ((r.val : ℤ) - x₁) (0 - y₁) (vx - x₁) (vy - y₁)
                ((r.val : ℤ) - x₂) (0 - y₂) (vx - x₂) (vy - y₂)
                (hmem _ _ _ _ hu1) (hmem _ _ _ _ hv1) (hmem _ _ _ _ hu2) (hmem _ _ _ _ hv2)
                (by omega) (by omega) (by omega)
              have hx' : x₁ = x₂ := by omega
              have hy' : y₁ = y₂ := by omega
              exact Prod.ext hx' (Prod.ext hy' (hd1.trans hd2.symm))
    rw [isKDistinguished_two_iff]
    obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ :=
      isAtLeastKDominated_two_iff.mp (hexGridCode_two_dom ((r.val : ℤ), 0, c))
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := isAtLeastKDominated_two_iff.mp (hexGridCode_two_dom (e v))
    obtain ⟨a, ha_u, ha_notv⟩ : ∃ a ∈ identifyingSet hexGrid hexGridCode ((r.val : ℤ), 0, c),
        a ∉ closedNeighborSet hexGrid (e v) := by
      by_cases h1 : a₁ ∈ closedNeighborSet hexGrid (e v)
      · exact ⟨a₂, ha₂, fun h2 ↦ ha12 (huniq a₁ a₂ ⟨ha₁.1, h1⟩ ⟨ha₂.1, h2⟩)⟩
      · exact ⟨a₁, ha₁, h1⟩
    obtain ⟨b, hb_v, hb_notu⟩ : ∃ b ∈ identifyingSet hexGrid hexGridCode (e v),
        b ∉ closedNeighborSet hexGrid ((r.val : ℤ), 0, c) := by
      by_cases h1 : b₁ ∈ closedNeighborSet hexGrid ((r.val : ℤ), 0, c)
      · exact ⟨b₂, hb₂, fun h2 ↦ hb12 (huniq b₁ b₂ ⟨h1, hb₁.1⟩ ⟨h2, hb₂.1⟩)⟩
      · exact ⟨b₁, hb₁, h1⟩
    refine ⟨a, Or.inl ⟨ha_u, fun h ↦ ha_notv h.1⟩, b, Or.inr ⟨hb_v, fun h ↦ hb_notu h.1⟩, ?_⟩
    rintro rfl
    exact hb_notu ha_u.1

/-- Exact density of `hexGridCode` on $\mathrm{HEX}$ is $2/3$. -/
theorem codeDensity_hexGridCode : codeDensity hexGrid hexGridCode = (2 : ℝ) / 3 := by
  let tile : ℤ × ℤ → Set HexVertex := fun p ↦
    {(3 * p.1, p.2, 0), (3 * p.1, p.2, 1),
     (3 * p.1 + 1, p.2, 0), (3 * p.1 + 1, p.2, 1),
     (3 * p.1 + 2, p.2, 0), (3 * p.1 + 2, p.2, 1)}
  have hdisj : Pairwise (Function.onFun Disjoint tile) := by
    rintro ⟨k₁, y₁⟩ ⟨k₂, y₂⟩ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro v h1 h2
    simp only [tile, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases h2 with h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;>
      apply hne <;> ext <;> dsimp <;> omega
  have hcov : (⋃ p, tile p) = Set.univ := by
    ext ⟨x, y, c⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨(x / 3, y), ?_⟩
    simp only [tile, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    have hm : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    fin_cases c <;> rcases hm with h | h | h
    · left; simp; omega
    · right; right; left; simp; omega
    · right; right; right; right; left; simp; omega
    · right; left; simp; omega
    · right; right; right; left; simp; omega
    · right; right; right; right; right; simp; omega
  have hdiam : ∀ p, ∀ u ∈ tile p, ∀ v ∈ tile p, hexGrid.dist u v ≤ 10 := by
    rintro ⟨k, y⟩ u hu v hv
    have hshift : hexGrid.dist u v =
        hexGrid.dist (hexShift (-(3 * k)) (-y) u) (hexShift (-(3 * k)) (-y) v) := by
      have hed := iso_edist_eq (hexShift (-(3 * k)) (-y)) u v
      rw [← (hexGrid_connected u v).coe_dist_eq_edist,
        ← (hexGrid_connected _ _).coe_dist_eq_edist] at hed
      exact (Nat.cast_inj.mp hed).symm
    rw [hshift]
    have hdist0 : ∀ w ∈ tile (k, y), hexGrid.dist (0, 0, 0) (hexShift (-(3 * k)) (-y) w) ≤ 5 := by
      intro w hw
      have hed := hexGrid_edist_origin (hexShift (-(3 * k)) (-y) w)
      rw [← (hexGrid_connected _ _).coe_dist_eq_edist] at hed
      have hd : hexGrid.dist (0, 0, 0) (hexShift (-(3 * k)) (-y) w) =
          hexDist (hexShift (-(3 * k)) (-y) w) := Nat.cast_inj.mp hed
      rw [hd]
      have hsh : ∀ (a : ℤ) (c : Fin 2),
          hexShift (-(3 * k)) (-y) (3 * k + a, y, c) = (a, 0, c) := fun a c ↦
        Prod.ext (by dsimp [hexShift]; omega) (Prod.ext (by dsimp [hexShift]; omega) rfl)
      have hsh0 : ∀ (c : Fin 2), hexShift (-(3 * k)) (-y) (3 * k, y, c) = (0, 0, c) := fun c ↦
        Prod.ext (by dsimp [hexShift]; omega) (Prod.ext (by dsimp [hexShift]; omega) rfl)
      simp only [tile, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hsh0 0]; decide
      · rw [hsh0 1]; decide
      · rw [hsh 1 0]; decide
      · rw [hsh 1 1]; decide
      · rw [hsh 2 0]; decide
      · rw [hsh 2 1]; decide
    have htri : hexGrid.dist (hexShift (-(3 * k)) (-y) u) (hexShift (-(3 * k)) (-y) v) ≤
        hexGrid.dist (hexShift (-(3 * k)) (-y) u) (0, 0, 0) +
          hexGrid.dist (0, 0, 0) (hexShift (-(3 * k)) (-y) v) := by
      have h := hexGrid.edist_triangle (u := hexShift (-(3 * k)) (-y) u) (v := (0, 0, 0))
        (w := hexShift (-(3 * k)) (-y) v)
      rw [← (hexGrid_connected _ _).coe_dist_eq_edist, ← (hexGrid_connected _ _).coe_dist_eq_edist,
        ← (hexGrid_connected _ _).coe_dist_eq_edist, ← Nat.cast_add] at h
      exact Nat.cast_le.mp h
    calc hexGrid.dist (hexShift (-(3 * k)) (-y) u) (hexShift (-(3 * k)) (-y) v)
        ≤ hexGrid.dist (hexShift (-(3 * k)) (-y) u) (0, 0, 0) +
            hexGrid.dist (0, 0, 0) (hexShift (-(3 * k)) (-y) v) := htri
      _ = hexGrid.dist (0, 0, 0) (hexShift (-(3 * k)) (-y) u) +
            hexGrid.dist (0, 0, 0) (hexShift (-(3 * k)) (-y) v) := by rw [SimpleGraph.dist_comm]
      _ ≤ 5 + 5 := add_le_add (hdist0 u hu) (hdist0 v hv)
      _ = 10 := rfl
  have hcard : ∀ p, (tile p).Finite ∧ (tile p).ncard = 6 := by
    rintro ⟨k, y⟩
    refine ⟨Set.toFinite _, ?_⟩
    let s : Finset HexVertex :=
      {(3 * k, y, 0), (3 * k, y, 1),
       (3 * k + 1, y, 0), (3 * k + 1, y, 1),
       (3 * k + 2, y, 0), (3 * k + 2, y, 1)}
    have hs : (s : Set HexVertex) = tile (k, y) := by simp [s, tile]
    rw [← hs, Set.ncard_coe_finset]
    simp only [s]
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  have hinter : ∀ p, (hexGridCode ∩ tile p).ncard = 4 := by
    rintro ⟨k, y⟩
    let s : Finset HexVertex :=
      {(3 * k, y, 0), (3 * k, y, 1), (3 * k + 1, y, 0), (3 * k + 2, y, 1)}
    have hs : (s : Set HexVertex) = hexGridCode ∩ tile (k, y) := by
      ext ⟨a, b, c⟩
      simp only [s, tile, hexGridCode, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨Or.inl (by omega), Or.inl ⟨rfl, rfl, rfl⟩⟩
        · exact ⟨Or.inl (by omega), Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
        · exact ⟨Or.inr (Or.inl ⟨by omega, rfl⟩), Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩
        · exact ⟨Or.inr (Or.inr ⟨by omega, rfl⟩),
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩
      · rintro ⟨hc, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        · exfalso; rcases hc with h | ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
        · exfalso; rcases hc with h | ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    rw [← hs, Set.ncard_coe_finset]
    simp only [s]
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  have hres := hasSlowGrowth_hexGrid.codeDensity_eq_of_tile_partition (Δ := 3)
    (fun v ↦ by rw [isCubic_hexGrid v]; exact le_rfl) hdisj hcov (m := 6) (d := 10) (a := 4)
    (by norm_num) hdiam hcard hinter
  rw [hres]
  norm_num

/-- **Theorem 13** (`paper.md:272`): The minimum density of a redundant identifying code on the
infinite hexagonal grid $\mathrm{HEX}$ satisfies $\frac{4}{7} \le \mathrm{RED:IC\%}(\mathrm{HEX})
\le \frac{2}{3}$. -/
theorem minRedIcDensity_hexGrid_bounds :
    (4 : ℝ) / 7 ≤ minRedIcDensity hexGrid ∧ minRedIcDensity hexGrid ≤ (2 : ℝ) / 3 := by
  refine ⟨four_sevenths_le_minRedIcDensity_of_slowGrowth_cubic isCubic_hexGrid
    hasSlowGrowth_hexGrid isClosedTwinFree_hexGrid, ?_⟩
  exact (minRedIcDensity_le_of_isRedIC isRedIC_hexGridCode).trans codeDensity_hexGridCode.le

end Papers.arxiv_2112_01685

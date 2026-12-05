module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cizma, Nati Linial, "Irreducible
   nonmetrizable path systems in graphs", arXiv:2104.08770, https://arxiv.org/abs/2104.08770,
   DOI: https://doi.org/10.1002/jgt.22854. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Linear Inequality Systems and Strong Connectivity

This module formalizes the strongly connected linear-inequality criterion of Cizma and Linial
(`arXiv:2104.08770`, Section 2, `` and ``), parameterized
directly over an arbitrary variable index type `V : Type*` and constraint index type `κ : Type*`:
- `ineqDigraph`: the directed graph on `V` whose arcs connect `lhs m` to `rhs₁ m` and `rhs₂ m`
  for every constraint `m : κ` of the form `a m * x (lhs m) ≤ x (rhs₁ m) + x (rhs₂ m)`.
- `IsIneqFeasible`: strict positivity `0 < x u` for all `u : V` together with every linear
  inequality `a m * x (lhs m) ≤ x (rhs₁ m) + x (rhs₂ m)`.
- `eq_of_isIneqFeasible_of_isStronglyConnected`: when `V` is finite and nonempty, `2 ≤ a m` for
  all `m`, and `ineqDigraph` is strongly connected, any feasible vector `x` is constant.
- `isIneqFeasible_iff_forall_eq_two_of_isStronglyConnected`: under the same hypotheses, the linear
  inequality system is feasible if and only if `a m = 2` for every constraint `m : κ`.
- Base-case and sharpness witnesses on `Fin 2` demonstrating both feasible (`a = 2`) and
  infeasible (`a₁ = 3`) strongly connected systems, as well as a feasible non-strongly-connected
  system with `a₀ = 3`.

## Main declarations

- `Papers.arxiv_2104_08770.ineqDigraph`
- `Papers.arxiv_2104_08770.ineqDigraph_def`
- `Papers.arxiv_2104_08770.ineqDigraph_adj`
- `Papers.arxiv_2104_08770.ineqDigraph_adj_left`
- `Papers.arxiv_2104_08770.ineqDigraph_adj_right`
- `Papers.arxiv_2104_08770.IsIneqFeasible`
- `Papers.arxiv_2104_08770.isIneqFeasible_def`
- `Papers.arxiv_2104_08770.isIneqFeasible_iff`
- `Papers.arxiv_2104_08770.isIneqFeasible_const`
- `Papers.arxiv_2104_08770.eq_of_isIneqFeasible_of_isStronglyConnected`
- `Papers.arxiv_2104_08770.isIneqFeasible_iff_forall_eq_two_of_isStronglyConnected`
- `Papers.arxiv_2104_08770.exists_fin_two_isIneqFeasible_and_not_isIneqFeasible`
- `Papers.arxiv_2104_08770.exists_fin_two_isIneqFeasible_not_isStronglyConnected`

## Source correspondence

- `PaleySystems.tex`:
  - Section 2 (``, lines 209–215): `ineqDigraph`, `IsIneqFeasible`.
  - Section 2 (``, lines 216–222):
    `eq_of_isIneqFeasible_of_isStronglyConnected`,
    `isIneqFeasible_iff_forall_eq_two_of_isStronglyConnected`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_08770

section Definitions

variable {V κ : Type*}

/-- The directed graph on variable indices `V` associated to a family of inequalities
`a m * x (lhs m) ≤ x (rhs₁ m) + x (rhs₂ m)` indexed by `m : κ`, having directed edges from
`lhs m` to `rhs₁ m` and from `lhs m` to `rhs₂ m`. -/
def ineqDigraph (lhs rhs₁ rhs₂ : κ → V) : Digraph V where
  Adj u v := ∃ m : κ, lhs m = u ∧ (rhs₁ m = v ∨ rhs₂ m = v)

/-- Definitional unfolding of `ineqDigraph`. -/
lemma ineqDigraph_def (lhs rhs₁ rhs₂ : κ → V) :
    ineqDigraph lhs rhs₁ rhs₂ =
      ⟨fun u v ↦ ∃ m : κ, lhs m = u ∧ (rhs₁ m = v ∨ rhs₂ m = v)⟩ := by
  rfl

/-- Adjacency characterization for `ineqDigraph`. -/
@[simp, grind =]
lemma ineqDigraph_adj (lhs rhs₁ rhs₂ : κ → V) (u v : V) :
    (ineqDigraph lhs rhs₁ rhs₂).Adj u v ↔
      ∃ m : κ, lhs m = u ∧ (rhs₁ m = v ∨ rhs₂ m = v) := by
  rfl

/-- Every inequality `m` yields a directed arc from `lhs m` to `rhs₁ m` in `ineqDigraph`. -/
lemma ineqDigraph_adj_left (lhs rhs₁ rhs₂ : κ → V) (m : κ) :
    (ineqDigraph lhs rhs₁ rhs₂).Adj (lhs m) (rhs₁ m) :=
  ⟨m, rfl, .inl rfl⟩

/-- Every inequality `m` yields a directed arc from `lhs m` to `rhs₂ m` in `ineqDigraph`. -/
lemma ineqDigraph_adj_right (lhs rhs₁ rhs₂ : κ → V) (m : κ) :
    (ineqDigraph lhs rhs₁ rhs₂).Adj (lhs m) (rhs₂ m) :=
  ⟨m, rfl, .inr rfl⟩

/-- Feasibility predicate for the strictly positive linear inequality system
`0 < x u` (`u : V`) and `a m * x (lhs m) ≤ x (rhs₁ m) + x (rhs₂ m)` (`m : κ`). -/
def IsIneqFeasible (a : κ → ℝ) (lhs rhs₁ rhs₂ : κ → V) (x : V → ℝ) : Prop :=
  (∀ u : V, 0 < x u) ∧ ∀ m : κ, a m * x (lhs m) ≤ x (rhs₁ m) + x (rhs₂ m)

/-- Definitional unfolding of `IsIneqFeasible`. -/
lemma isIneqFeasible_def (a : κ → ℝ) (lhs rhs₁ rhs₂ : κ → V) :
    IsIneqFeasible a lhs rhs₁ rhs₂ =
      fun x ↦ (∀ u : V, 0 < x u) ∧ ∀ m : κ, a m * x (lhs m) ≤ x (rhs₁ m) + x (rhs₂ m) := by
  rfl

/-- Characterization of `IsIneqFeasible`. -/
@[simp]
lemma isIneqFeasible_iff (a : κ → ℝ) (lhs rhs₁ rhs₂ : κ → V) (x : V → ℝ) :
    IsIneqFeasible a lhs rhs₁ rhs₂ x ↔
      (∀ u : V, 0 < x u) ∧ ∀ m : κ, a m * x (lhs m) ≤ x (rhs₁ m) + x (rhs₂ m) := by
  rfl

/-- Positivity of every coordinate of a feasible solution. -/
lemma IsIneqFeasible.pos {a : κ → ℝ} {lhs rhs₁ rhs₂ : κ → V} {x : V → ℝ}
    (hx : IsIneqFeasible a lhs rhs₁ rhs₂ x) (u : V) : 0 < x u :=
  hx.1 u

/-- Each constraint inequality satisfied by a feasible solution. -/
lemma IsIneqFeasible.ineq {a : κ → ℝ} {lhs rhs₁ rhs₂ : κ → V} {x : V → ℝ}
    (hx : IsIneqFeasible a lhs rhs₁ rhs₂ x) (m : κ) :
    a m * x (lhs m) ≤ x (rhs₁ m) + x (rhs₂ m) :=
  hx.2 m

/-- Any positive constant vector is feasible whenever all left-hand coefficients equal `2`. -/
lemma isIneqFeasible_const {a : κ → ℝ} {lhs rhs₁ rhs₂ : κ → V} (ha : ∀ m : κ, a m = 2)
    {c : ℝ} (hc : 0 < c) :
    IsIneqFeasible a lhs rhs₁ rhs₂ (fun _ ↦ c) := by
  refine ⟨fun _ ↦ hc, fun m ↦ ?_⟩
  rw [ha m]
  linarith

end Definitions

section StronglyConnectedLP

private lemma eq_max_of_adj {V κ : Type*} {a : κ → ℝ} {lhs rhs₁ rhs₂ : κ → V}
    {x : V → ℝ} (ha : ∀ m : κ, 2 ≤ a m) (hx : IsIneqFeasible a lhs rhs₁ rhs₂ x)
    {α : V} (hmax : ∀ v : V, x v ≤ x α) {u v : V} (hu : x u = x α)
    (hadj : (ineqDigraph lhs rhs₁ rhs₂).Adj u v) : x v = x α := by
  obtain ⟨m, rfl, hrv⟩ := (ineqDigraph_adj lhs rhs₁ rhs₂ u v).mp hadj
  have hpos : 0 < x α := hu ▸ hx.pos (lhs m)
  have hle : 2 * x α ≤ a m * x α := mul_le_mul_of_nonneg_right (ha m) hpos.le
  have hineq : a m * x α ≤ x (rhs₁ m) + x (rhs₂ m) := by
    simpa only [hu] using hx.ineq m
  have hr1 : x (rhs₁ m) ≤ x α := hmax (rhs₁ m)
  have hr2 : x (rhs₂ m) ≤ x α := hmax (rhs₂ m)
  rcases hrv with rfl | rfl <;> linarith

/-- Every feasible solution to a strongly connected positive linear inequality system with
coefficients `a m ≥ 2` is constant across all vertices. -/
theorem eq_of_isIneqFeasible_of_isStronglyConnected {V κ : Type*} [Finite V] [Nonempty V]
    {a : κ → ℝ} {lhs rhs₁ rhs₂ : κ → V} (ha : ∀ m : κ, 2 ≤ a m)
    (hconn : (ineqDigraph lhs rhs₁ rhs₂).IsStronglyConnected) {x : V → ℝ}
    (hx : IsIneqFeasible a lhs rhs₁ rhs₂ x) :
    ∀ u v : V, x u = x v := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨α, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset V) x Finset.univ_nonempty
  have hmax' : ∀ v : V, x v ≤ x α := fun v ↦ hmax v (Finset.mem_univ v)
  have hreach : ∀ v : V, x v = x α := by
    intro v
    have hpath : Relation.ReflTransGen (ineqDigraph lhs rhs₁ rhs₂).Adj α v := hconn α v
    induction hpath with
    | refl => rfl
    | tail _ hadj ih => exact eq_max_of_adj ha hx hmax' ih hadj
  intro u v
  exact (hreach u).trans (hreach v).symm

/-- A strongly connected positive linear inequality system with coefficients `a m ≥ 2` is
feasible if and only if `a m = 2` for every constraint `m`. -/
theorem isIneqFeasible_iff_forall_eq_two_of_isStronglyConnected {V κ : Type*} [Finite V]
    [Nonempty V] {a : κ → ℝ} {lhs rhs₁ rhs₂ : κ → V} (ha : ∀ m : κ, 2 ≤ a m)
    (hconn : (ineqDigraph lhs rhs₁ rhs₂).IsStronglyConnected) :
    (∃ x : V → ℝ, IsIneqFeasible a lhs rhs₁ rhs₂ x) ↔ ∀ m : κ, a m = 2 := by
  constructor
  · rintro ⟨x, hx⟩ m
    have hconst := eq_of_isIneqFeasible_of_isStronglyConnected ha hconn hx
    have hpos : 0 < x (lhs m) := hx.pos (lhs m)
    have hineq : a m * x (lhs m) ≤ x (rhs₁ m) + x (rhs₂ m) := hx.ineq m
    rw [hconst (rhs₁ m) (lhs m), hconst (rhs₂ m) (lhs m)] at hineq
    have hmul : a m * x (lhs m) ≤ 2 * x (lhs m) := by linarith
    exact le_antisymm (le_of_mul_le_mul_right hmul hpos) (ha m)
  · intro ha2
    exact ⟨fun _ ↦ 1, isIneqFeasible_const ha2 zero_lt_one⟩

end StronglyConnectedLP

section Witnesses

private lemma twoCycle_isStronglyConnected :
    (ineqDigraph (fun i : Fin 2 ↦ i) (fun i : Fin 2 ↦ i + 1)
      (fun i : Fin 2 ↦ i + 1)).IsStronglyConnected := by
  intro u v
  have h01 : (ineqDigraph (fun i : Fin 2 ↦ i) (fun i : Fin 2 ↦ i + 1)
      (fun i : Fin 2 ↦ i + 1)).Adj 0 1 := ⟨0, rfl, .inl rfl⟩
  have h10 : (ineqDigraph (fun i : Fin 2 ↦ i) (fun i : Fin 2 ↦ i + 1)
      (fun i : Fin 2 ↦ i + 1)).Adj 1 0 := ⟨1, rfl, .inl rfl⟩
  match u, v with
  | 0, 0 => exact .refl
  | 0, 1 => exact .single h01
  | 1, 0 => exact .single h10
  | 1, 1 => exact .refl

/-- Nontrivial base-case witnesses on `Fin 2`: the strongly connected 2-cycle system is feasible
when all coefficients equal `2` and infeasible when one coefficient equals `3`. -/
theorem exists_fin_two_isIneqFeasible_and_not_isIneqFeasible :
    ((ineqDigraph (fun i : Fin 2 ↦ i) (fun i : Fin 2 ↦ i + 1)
        (fun i : Fin 2 ↦ i + 1)).IsStronglyConnected ∧
      IsIneqFeasible (fun _ : Fin 2 ↦ (2 : ℝ)) (fun i : Fin 2 ↦ i)
        (fun i : Fin 2 ↦ i + 1) (fun i : Fin 2 ↦ i + 1) (fun _ ↦ 1)) ∧
    ((ineqDigraph (fun i : Fin 2 ↦ i) (fun i : Fin 2 ↦ i + 1)
        (fun i : Fin 2 ↦ i + 1)).IsStronglyConnected ∧
      ¬ ∃ x : Fin 2 → ℝ, IsIneqFeasible (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 3)
        (fun i : Fin 2 ↦ i) (fun i : Fin 2 ↦ i + 1) (fun i : Fin 2 ↦ i + 1) x) := by
  refine ⟨⟨twoCycle_isStronglyConnected, isIneqFeasible_const (fun _ ↦ rfl) zero_lt_one⟩,
    ⟨twoCycle_isStronglyConnected, ?_⟩⟩
  have ha : ∀ m : Fin 2, 2 ≤ (if m = 0 then (2 : ℝ) else 3) := by
    intro m
    match m with
    | 0 => norm_num
    | 1 => norm_num
  rw [isIneqFeasible_iff_forall_eq_two_of_isStronglyConnected ha twoCycle_isStronglyConnected]
  intro h
  have h1 := h 1
  norm_num at h1

/-- Sharpness witness on `Fin 2`: without strong connectivity, a linear inequality system can
remain feasible even when a coefficient strictly exceeds `2` and the solution is non-constant. -/
theorem exists_fin_two_isIneqFeasible_not_isStronglyConnected :
    ¬ (ineqDigraph (fun _ : Fin 1 ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2))
        (fun _ ↦ (1 : Fin 2))).IsStronglyConnected ∧
      IsIneqFeasible (fun _ : Fin 1 ↦ (3 : ℝ)) (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2))
        (fun _ ↦ (1 : Fin 2)) (fun i : Fin 2 ↦ if i = 0 then 1 else 2) := by
  constructor
  · intro hconn
    cases hconn 1 0 with
    | tail _ hadj =>
      obtain ⟨_, _, hrv⟩ := (ineqDigraph_adj _ _ _ _ _).mp hadj
      simp at hrv
  · refine ⟨fun u ↦ ?_, fun _ ↦ ?_⟩
    · match u with
      | 0 => norm_num
      | 1 => norm_num
    · norm_num

end Witnesses

end Papers.arxiv_2104_08770

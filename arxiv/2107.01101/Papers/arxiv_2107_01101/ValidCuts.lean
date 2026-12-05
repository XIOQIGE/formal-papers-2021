module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naga V. C. Gudapati, Enrico Malaguti,
   Michele Monaci, "Network Design with Service Requirements: Scaling-up the Size of Solvable
   Problems", arXiv:2107.01101v1, https://arxiv.org/abs/2107.01101. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01101.ColumnGeneration
public import Papers.arxiv_2107_01101.RelaxationAndFigures

import Mathlib.Tactic.FinCases

/-!
# Valid Inequalities, Cut-Augmented Duality, and Robust Pricing for NDSR

This module formalizes Section 3.3 (valid inequalities `eq:validcut`, `3OR`/`CUT` families,
Figure 2 separation, cut-augmented restricted master duality, and robust pricing) of
`arXiv:2107.01101v1` under standard Lean axioms, together with an explicit counterexample to the
single-cut reduced-cost formula on line 944 (`erratum3_line944_counterexample`).

## Main declarations

* `Papers.arxiv_2107_01101.IsORRel`, `Papers.arxiv_2107_01101.IsIFRel`,
  `Papers.arxiv_2107_01101.IsCUTRel`, `Papers.arxiv_2107_01101.ValidCut`,
  `Papers.arxiv_2107_01101.SatisfiesArcCut`, `Papers.arxiv_2107_01101.SatisfiesPathCut`,
  `Papers.arxiv_2107_01101.validCut_three_commodity_cycle`: arc-pair relationships, valid
  inequalities (`eq:validcut`), and `3OR`/`CUT` validity.
* `Papers.arxiv_2107_01101.fig2Cut`, `Papers.arxiv_2107_01101.fig2_ilp_satisfies_cut`,
  `Papers.arxiv_2107_01101.fig2_fractional_lp_violates_cut`: separation of the Figure 2
  fractional LP solution (`fig:fractional-LP`).
* `Papers.arxiv_2107_01101.rmpCutsMatrix`, `Papers.arxiv_2107_01101.cutRMPMatrix`,
  `Papers.arxiv_2107_01101.cutRMPRhs`, `Papers.arxiv_2107_01101.cutPricingArcCost`,
  `Papers.arxiv_2107_01101.cutReducedCost`,
  `Papers.arxiv_2107_01101.exists_cutRMP_dual_optimal_of_primal_optimal`,
  `Papers.arxiv_2107_01101.cutRMP_stopping_criterion_optimal`: cut-augmented RMP duality and
  robust pricing.
* `Papers.arxiv_2107_01101.paperLine944SingleCutReducedCost`,
  `Papers.arxiv_2107_01101.erratum3_line944_counterexample`: refutation of the literal single-cut
  reduced-cost formula on line 944 vs. line 952.

## Source correspondence

* Section 3.3 (lines 905–961, `eq:validcut`, and Figure 2 `fig:fractional-LP` lines 689–774):
  `IsORRel`, `IsIFRel`, `IsCUTRel`, `ValidCut`, `SatisfiesArcCut`, `SatisfiesPathCut`,
  `satisfiesPathCut_iff_satisfiesArcCut_toArcFlow`, `satisfiesPathCut_of_arcCut_valid`,
  `validCut_three_commodity_cycle`, `fig2Cut`, `fig2_ilp_satisfies_cut`,
  `fig2_fractional_lp_violates_cut`, `rmpCutsMatrix`, `cutRMPMatrix`, `cutRMPRhs`,
  `cutPricingArcCost`, `cutReducedCost`, `cutReducedCost_eq_walkCost_sub`,
  `exists_cutRMP_dual_optimal_of_primal_optimal`, `cutRMP_lower_bound_full_lp`,
  `ineq_cutRMP_normalizes_of_nonneg_flowCost`, `cutRMP_stopping_criterion_optimal`.

## Formalization Notes

* Line 944 vs. line 952 (`erratum3_line944_counterexample`): for a single cut `C`, line 944 adds
  `+ φ^C` once for any path containing at least one arc `(a, k) ∈ C`, rather than adding `φ^C`
  for every arc `a ∈ p` with `(a, k) ∈ C` as in line 952. On a 13-vertex `3OR + IF` network
  with a genuine ILP-valid cut `C` and an optimal cut-augmented RMP solution where a path
  traverses two arcs paired with `k` in `C` and `φ^C = 1 > 0`, line 944 gives `-1/2 < 0` while
  the true reduced cost is `+1/2 > 0`.
-/

@[expose] public section

namespace Papers.arxiv_2107_01101

open Finset
open scoped Matrix

private lemma sum_toFinset_eq_map_sum {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ {l : List α}, l.Nodup → (∑ a ∈ l.toFinset, f a) = (l.map f).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using h.1),
      sum_toFinset_eq_map_sum f h.2, List.map_cons, List.sum_cons]

private lemma list_map_add_sum {α : Type*} (f g : α → ℝ) :
    ∀ l : List α, (l.map fun a ↦ f a + g a).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      list_map_add_sum f g l]; ring

private lemma dag_source_le_target {n : ℕ} {G : Digraph (Fin n)}
    (hlt : ∀ u v : Fin n, G.Adj u v → u < v) :
    ∀ {s t : Fin n}, TauCeti.ArrowWalk G.AdjHom s t → s ≤ t
  | _, _, @Quiver.Path.nil _ .(_) _ => le_rfl
  | _, _, @Quiver.Path.cons _ .(_) _ _ _ w e =>
    (dag_source_le_target hlt w).trans (hlt _ _ e.down).le

private lemma dag_mem_arrows_bounds {n : ℕ} {G : Digraph (Fin n)}
    (hlt : ∀ u v : Fin n, G.Adj u v → u < v) {s t : Fin n}
    (w : TauCeti.ArrowWalk G.AdjHom s t) {a : Σ u v : Fin n, G.AdjHom u v}
    (ha : a ∈ w.arrows) : s ≤ a.1 ∧ a.1 < a.2.1 ∧ a.2.1 ≤ t := by
  induction w with
  | nil => change _ ∈ (TauCeti.ArrowWalk.nil _).arrows at ha; simp at ha
  | @cons y z w e ih =>
    change TauCeti.ArrowWalk G.AdjHom _ y at w; change G.AdjHom y z at e
    change a ∈ (TauCeti.ArrowWalk.cons w e).arrows at ha
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · obtain ⟨hs, h12, h2y⟩ := ih ha; exact ⟨hs, h12, h2y.trans (hlt y z e.down).le⟩
    · exact ⟨dag_source_le_target hlt w, hlt y z e.down, le_rfl⟩

private lemma dag_two_arrows_ordered {n : ℕ} {G : Digraph (Fin n)}
    (hlt : ∀ u v : Fin n, G.Adj u v → u < v) {s t : Fin n}
    (w : TauCeti.ArrowWalk G.AdjHom s t) {a b : Σ u v : Fin n, G.AdjHom u v}
    (ha : a ∈ w.arrows) (hb : b ∈ w.arrows) :
    a = b ∨ a.2.1 ≤ b.1 ∨ b.2.1 ≤ a.1 := by
  induction w with
  | nil => change _ ∈ (TauCeti.ArrowWalk.nil _).arrows at ha; simp at ha
  | @cons y z w e ih =>
    change TauCeti.ArrowWalk G.AdjHom _ y at w; change G.AdjHom y z at e
    change a ∈ (TauCeti.ArrowWalk.cons w e).arrows at ha
    change b ∈ (TauCeti.ArrowWalk.cons w e).arrows at hb
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · exact ih ha hb
    · exact .inr (.inl (dag_mem_arrows_bounds hlt w ha).2.2)
    · exact .inr (.inr (dag_mem_arrows_bounds hlt w hb).2.2)
    · exact .inl rfl

section ValidInequalities

variable {V K M : Type*} (I : NDSRInstance V K M)

/-- `OR` relationship: no feasible path for commodity `k` uses both arcs `a` and `b`. -/
def IsORRel (k : K) (a b : I.Arc) : Prop :=
  ∀ p : I.FeasiblePath k, ¬(a ∈ p.1.1.arrows ∧ b ∈ p.1.1.arrows)
lemma isORRel_def (k : K) (a b : I.Arc) :
    IsORRel I k a b ↔ ∀ p : I.FeasiblePath k, ¬(a ∈ p.1.1.arrows ∧ b ∈ p.1.1.arrows) := Iff.rfl

/-- `IF` relationship: every feasible path for commodity `k` using arc `a` also uses arc `b`. -/
def IsIFRel (k : K) (a b : I.Arc) : Prop :=
  ∀ p : I.FeasiblePath k, a ∈ p.1.1.arrows → b ∈ p.1.1.arrows
lemma isIFRel_def (k : K) (a b : I.Arc) :
    IsIFRel I k a b ↔ ∀ p : I.FeasiblePath k, a ∈ p.1.1.arrows → b ∈ p.1.1.arrows := Iff.rfl

/-- `CUT` relationship: every feasible path for commodity `k` uses arc `a` or arc `b`. -/
def IsCUTRel (k : K) (a b : I.Arc) : Prop :=
  ∀ p : I.FeasiblePath k, a ∈ p.1.1.arrows ∨ b ∈ p.1.1.arrows
lemma isCUTRel_def (k : K) (a b : I.Arc) :
    IsCUTRel I k a b ↔ ∀ p : I.FeasiblePath k, a ∈ p.1.1.arrows ∨ b ∈ p.1.1.arrows := Iff.rfl

private lemma toArcFlow_eq_filter_arc [Finite V] (x : ∀ k, I.FeasiblePath k → ℝ)
    (k : K) (a : I.Arc) : I.toArcFlow x k a.2.2 =
      by classical exact ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ a ∈ p.1.1.arrows), x k p := by
  classical
  exact I.toArcFlow_apply_eq_sum_filter x k a.2.2

lemma IsORRel.toArcFlow_sum_le_one {I : NDSRInstance V K M} [Finite V]
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {x : ∀ k, I.FeasiblePath k → ℝ}
    (hLP : I.IsPathLPFeasible z x) {k : K} {a b : I.Arc} (hOR : IsORRel I k a b) :
    I.toArcFlow x k a.2.2 + I.toArcFlow x k b.2.2 ≤ 1 := by
  classical
  have hLP_u := (I.isPathLPFeasible_def z x).mp hLP
  have hx0 : ∀ p, 0 ≤ x k p := fun p ↦ (hLP_u.2.2.2 k p).1
  rw [toArcFlow_eq_filter_arc I x k a, toArcFlow_eq_filter_arc I x k b]
  have hdisj : Disjoint ((I.feasiblePaths k).filter (fun p ↦ a ∈ p.1.1.arrows))
      ((I.feasiblePaths k).filter (fun p ↦ b ∈ p.1.1.arrows)) :=
    Finset.disjoint_left.mpr fun p ha hb ↦
      hOR p ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
  have halign :
      (by classical exact ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ a ∈ p.1.1.arrows), x k p) +
        (by classical exact ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ b ∈ p.1.1.arrows), x k p) =
        (∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ a ∈ p.1.1.arrows), x k p) +
          ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ b ∈ p.1.1.arrows), x k p := by
    congr 1
  rw [halign, ← Finset.sum_union hdisj]
  calc ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ a ∈ p.1.1.arrows) ∪
          (I.feasiblePaths k).filter (fun p ↦ b ∈ p.1.1.arrows), x k p
      ≤ ∑ p ∈ I.feasiblePaths k, x k p := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          fun p _ _ ↦ hx0 p
    _ = 1 := (I.isPathDemandMet_def x).mp hLP_u.2.1 k

lemma IsORRel.toArcFlow_sum_le_one_of_ilp {I : NDSRInstance V K M} [Finite V]
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {x : ∀ k, I.FeasiblePath k → ℝ}
    (hILP : I.IsPathILPFeasible z x) {k : K} {a b : I.Arc} (hOR : IsORRel I k a b) :
    I.toArcFlow x k a.2.2 + I.toArcFlow x k b.2.2 ≤ 1 :=
  hOR.toArcFlow_sum_le_one hILP.to_isPathLPFeasible

lemma IsIFRel.toArcFlow_le {I : NDSRInstance V K M} [Finite V]
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {x : ∀ k, I.FeasiblePath k → ℝ}
    (hLP : I.IsPathLPFeasible z x) {k : K} {a b : I.Arc} (hIF : IsIFRel I k a b) :
    I.toArcFlow x k a.2.2 ≤ I.toArcFlow x k b.2.2 := by
  classical
  have hx0 : ∀ p, 0 ≤ x k p := fun p ↦ (((I.isPathLPFeasible_def z x).mp hLP).2.2.2 k p).1
  rw [toArcFlow_eq_filter_arc I x k a, toArcFlow_eq_filter_arc I x k b]
  have h1 :
      (by classical exact ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ a ∈ p.1.1.arrows), x k p) =
        ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ a ∈ p.1.1.arrows), x k p :=
    Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl
  have h2 :
      (by classical exact ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ b ∈ p.1.1.arrows), x k p) =
        ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ b ∈ p.1.1.arrows), x k p :=
    Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl
  rw [h1, h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      hIF p (Finset.mem_filter.mp hp).2⟩) fun p _ _ ↦ hx0 p

lemma IsIFRel.toArcFlow_le_of_ilp {I : NDSRInstance V K M} [Finite V]
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {x : ∀ k, I.FeasiblePath k → ℝ}
    (hILP : I.IsPathILPFeasible z x) {k : K} {a b : I.Arc} (hIF : IsIFRel I k a b) :
    I.toArcFlow x k a.2.2 ≤ I.toArcFlow x k b.2.2 :=
  hIF.toArcFlow_le hILP.to_isPathLPFeasible

lemma IsCUTRel.one_le_toArcFlow_sum {I : NDSRInstance V K M} [Finite V]
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {x : ∀ k, I.FeasiblePath k → ℝ}
    (hLP : I.IsPathLPFeasible z x) {k : K} {a b : I.Arc} (hCUT : IsCUTRel I k a b) :
    1 ≤ I.toArcFlow x k a.2.2 + I.toArcFlow x k b.2.2 := by
  classical
  have hLP_u := (I.isPathLPFeasible_def z x).mp hLP
  have hx0 : ∀ p, 0 ≤ x k p := fun p ↦ (hLP_u.2.2.2 k p).1
  rw [toArcFlow_eq_filter_arc I x k a, toArcFlow_eq_filter_arc I x k b]
  let Sa := (I.feasiblePaths k).filter (fun p ↦ a ∈ p.1.1.arrows)
  let Sb := (I.feasiblePaths k).filter (fun p ↦ b ∈ p.1.1.arrows)
  have hsub : I.feasiblePaths k ⊆ Sa ∪ Sb := fun p hp ↦
    Finset.mem_union.mpr ((hCUT p).elim (fun h ↦ .inl (Finset.mem_filter.mpr ⟨hp, h⟩))
      (fun h ↦ .inr (Finset.mem_filter.mpr ⟨hp, h⟩)))
  have hle_union : 1 ≤ ∑ p ∈ Sa ∪ Sb, x k p :=
    ((I.isPathDemandMet_def x).mp hLP_u.2.1 k).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ hx0 p)
  have hinter : 0 ≤ ∑ p ∈ Sa ∩ Sb, x k p := Finset.sum_nonneg fun p _ ↦ hx0 p
  have h1 :
      (by classical exact ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ a ∈ p.1.1.arrows), x k p) =
        ∑ p ∈ Sa, x k p :=
    Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl
  have h2 :
      (by classical exact ∑ p ∈ (I.feasiblePaths k).filter (fun p ↦ b ∈ p.1.1.arrows), x k p) =
        ∑ p ∈ Sb, x k p :=
    Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl
  rw [h1, h2]
  linarith [Finset.sum_union_inter (s₁ := Sa) (s₂ := Sb) (f := fun p ↦ x k p)]

lemma IsCUTRel.one_le_toArcFlow_sum_of_ilp {I : NDSRInstance V K M} [Finite V]
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {x : ∀ k, I.FeasiblePath k → ℝ}
    (hILP : I.IsPathILPFeasible z x) {k : K} {a b : I.Arc} (hCUT : IsCUTRel I k a b) :
    1 ≤ I.toArcFlow x k a.2.2 + I.toArcFlow x k b.2.2 :=
  hCUT.one_le_toArcFlow_sum hILP.to_isPathLPFeasible

/-- A multi-commodity valid inequality specified by a finite set of arc–commodity pairs and a
right-hand side scalar. -/
@[ext] structure ValidCut (I : NDSRInstance V K M) where
  /-- Set of arc–commodity pairs `(a, k) ∈ C`. -/
  pairs : Finset (I.Arc × K)
  /-- Right-hand side scalar `q`. -/
  rhs : ℝ

/-- Arc-flow form `∑_{(a, k) ∈ C} (z_a - y_a^k) ≥ q` of a valid inequality `C`. -/
def SatisfiesArcCut (C : ValidCut I) (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (y : K → TauCeti.Assignment I.graph.AdjHom ℝ) : Prop :=
  C.rhs ≤ (∑ ak ∈ C.pairs, z ak.1.2.2) - ∑ ak ∈ C.pairs, y ak.2 ak.1.2.2
lemma satisfiesArcCut_def (C : ValidCut I) (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (y : K → TauCeti.Assignment I.graph.AdjHom ℝ) : SatisfiesArcCut I C z y ↔
      C.rhs ≤ (∑ ak ∈ C.pairs, z ak.1.2.2) - ∑ ak ∈ C.pairs, y ak.2 ak.1.2.2 := Iff.rfl

/-- Path-based form `∑_{(a, k) ∈ C} z_a - ∑_{(a, k) ∈ C} ∑_{p ∈ P^k : a ∈ p} x_p ≥ q` of a valid
inequality `C`. -/
noncomputable def SatisfiesPathCut [Finite V] (C : ValidCut I)
    (z : TauCeti.Assignment I.graph.AdjHom ℝ) (x : ∀ k, I.FeasiblePath k → ℝ) : Prop := by
  classical exact C.rhs ≤ (∑ ak ∈ C.pairs, z ak.1.2.2) -
    ∑ ak ∈ C.pairs, ∑ p ∈ (I.feasiblePaths ak.2).filter (fun p ↦ ak.1 ∈ p.1.1.arrows), x ak.2 p
lemma satisfiesPathCut_def [Finite V] (C : ValidCut I)
    (z : TauCeti.Assignment I.graph.AdjHom ℝ) (x : ∀ k, I.FeasiblePath k → ℝ) :
    SatisfiesPathCut I C z x ↔ C.rhs ≤ (∑ ak ∈ C.pairs, z ak.1.2.2) - (by classical
      exact ∑ ak ∈ C.pairs,
        ∑ p ∈ (I.feasiblePaths ak.2).filter (fun p ↦ ak.1 ∈ p.1.1.arrows), x ak.2 p) := by
  classical rfl

/-- Equivalence between `SatisfiesPathCut` and `SatisfiesArcCut` on the induced arc flow
`toArcFlow`. -/
theorem satisfiesPathCut_iff_satisfiesArcCut_toArcFlow [Finite V] (C : ValidCut I)
    (z : TauCeti.Assignment I.graph.AdjHom ℝ) (x : ∀ k, I.FeasiblePath k → ℝ) :
    SatisfiesPathCut I C z x ↔ SatisfiesArcCut I C z (I.toArcFlow x) := by
  classical
  rw [satisfiesPathCut_def, satisfiesArcCut_def]
  have hsum :
      (by classical exact ∑ ak ∈ C.pairs,
          ∑ p ∈ (I.feasiblePaths ak.2).filter (fun p ↦ ak.1 ∈ p.1.1.arrows), x ak.2 p) =
        ∑ ak ∈ C.pairs, I.toArcFlow x ak.2 ak.1.2.2 :=
    Finset.sum_congr rfl fun ak _ ↦ (toArcFlow_eq_filter_arc I x ak.2 ak.1).symm
  rw [hsum]

/-- Any cut valid for all arc-flow ILP solutions is valid for all path-based ILP solutions. -/
theorem satisfiesPathCut_of_arcCut_valid [Fintype V] [DecidableEq V] [Finite K]
    [DecidableRel I.graph.Adj] (C : ValidCut I)
    (hvalid : ∀ z y, I.IsArcILPFeasible z y → SatisfiesArcCut I C z y)
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {x : ∀ k, I.FeasiblePath k → ℝ}
    (hILP : I.IsPathILPFeasible z x) : SatisfiesPathCut I C z x := by
  let _ := Fintype.ofFinite K
  exact (satisfiesPathCut_iff_satisfiesArcCut_toArcFlow I C z x).mpr
    (hvalid z (I.toArcFlow x) hILP.to_isArcILPFeasible.1)

/-- **Three-commodity cycle (`3OR`/`CUT`) valid inequality family.** -/
theorem validCut_three_commodity_cycle [Finite V]
    {k₁ k₂ k₃ : K} (hk12 : k₁ ≠ k₂) (hk13 : k₁ ≠ k₃) (hk23 : k₂ ≠ k₃)
    {a₁ a₂ a₃ : I.Arc} (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hOR1 : IsORRel I k₁ a₁ a₃) (hCUT1 : IsCUTRel I k₁ a₁ a₃)
    (hOR2 : IsORRel I k₂ a₁ a₂) (hCUT2 : IsCUTRel I k₂ a₁ a₂)
    (hOR3 : IsORRel I k₃ a₂ a₃) (hCUT3 : IsCUTRel I k₃ a₂ a₃) :
    ∀ z x, I.IsPathILPFeasible z x →
      SatisfiesPathCut I
        { pairs := by classical
            exact {(a₁, k₁), (a₃, k₁), (a₁, k₂), (a₂, k₂), (a₂, k₃), (a₃, k₃)}
          rhs := 1 } z x := by
  classical
  intro z x hILP
  rw [satisfiesPathCut_iff_satisfiesArcCut_toArcFlow, satisfiesArcCut_def]
  have hILP_u := (I.isPathILPFeasible_def z x).mp hILP
  have hlink : ∀ k (a : I.Arc), I.toArcFlow x k a.2.2 ≤ z a.2.2 := fun k a ↦ by
    rw [I.toArcFlow_apply_eq_sum_filter]; exact (I.isPathLinking_def z x).mp hILP_u.1 k a.2.2
  have hcut1 := hCUT1.one_le_toArcFlow_sum_of_ilp hILP
  have hcut2 := hCUT2.one_le_toArcFlow_sum_of_ilp hILP
  have hcut3 := hCUT3.one_le_toArcFlow_sum_of_ilp hILP
  have hor1 := hOR1.toArcFlow_sum_le_one_of_ilp hILP
  have hor2 := hOR2.toArcFlow_sum_le_one_of_ilp hILP
  have hor3 := hOR3.toArcFlow_sum_le_one_of_ilp hILP
  have hz_sum : 2 ≤ z a₁.2.2 + z a₂.2.2 + z a₃.2.2 := by
    have := hlink k₁ a₁; have := hlink k₁ a₃; have := hlink k₂ a₁
    have := hlink k₂ a₂; have := hlink k₃ a₂; have := hlink k₃ a₃
    rcases hILP_u.2.2.1 a₁.2.2 with h1 | h1 <;> rcases hILP_u.2.2.1 a₂.2.2 with h2 | h2 <;>
      rcases hILP_u.2.2.1 a₃.2.2 with h3 | h3 <;> linarith
  have hsum_six : ∀ f : I.Arc × K → ℝ,
      (∑ ak ∈ (by classical
          exact ({(a₁, k₁), (a₃, k₁), (a₁, k₂), (a₂, k₂), (a₂, k₃), (a₃, k₃)} :
            Finset (I.Arc × K))), f ak) =
        f (a₁, k₁) + f (a₃, k₁) + f (a₁, k₂) + f (a₂, k₂) + f (a₂, k₃) + f (a₃, k₃) := by
    intro f
    have hmem : ∀ S : Finset (I.Arc × K), ∀ p : I.Arc × K, p ∉ S →
        (∑ ak ∈ insert p S, f ak) = f p + ∑ ak ∈ S, f ak :=
      fun S p hp ↦ Finset.sum_insert hp
    have heq : (by classical
        exact ({(a₁, k₁), (a₃, k₁), (a₁, k₂), (a₂, k₂), (a₂, k₃), (a₃, k₃)} :
          Finset (I.Arc × K))) =
        insert (a₁, k₁) (insert (a₃, k₁) (insert (a₁, k₂)
          (insert (a₂, k₂) (insert (a₂, k₃) {(a₃, k₃)})))) := by
      ext ak; simp
    rw [heq, Finset.sum_insert (by simp [ha13, hk12, hk13]),
      Finset.sum_insert (by simp [hk12, hk13]), Finset.sum_insert (by simp [ha12, hk23]),
      Finset.sum_insert (by simp [hk23]), Finset.sum_insert (by simp [ha23]),
      Finset.sum_singleton]; ring
  dsimp only; rw [hsum_six (fun ak ↦ z ak.1.2.2), hsum_six (fun ak ↦ I.toArcFlow x ak.2 ak.1.2.2)]
  linarith

section Figure2CutWitness

private lemma fig2_graph_lt : ∀ u v : Fin 12, fig2Instance.graph.Adj u v → u < v := by decide

private lemma fig2_disjoint_arrows {s t : Fin 12}
    (w : TauCeti.ArrowWalk fig2Instance.graph.AdjHom s t)
    {a b : fig2Instance.Arc} (hne : a.1 ≠ b.1) (hab : a.1 < b.2.1) (hba : b.1 < a.2.1)
    (ha : a ∈ w.arrows) (hb : b ∈ w.arrows) : False := by
  rcases dag_two_arrows_ordered fig2_graph_lt w ha hb with rfl | hle | hle
  · exact hne rfl
  · exact not_le_of_gt hba hle
  · exact not_le_of_gt hab hle

/-- The `3OR`/`CUT` valid cut (`rhs = 1`) on `fig2Instance` over its three middle arcs. -/
def fig2Cut : ValidCut fig2Instance where
  pairs := {((⟨3, 6, fig2Arc36⟩ : fig2Instance.Arc), 0),
    ((⟨5, 8, fig2Arc58⟩ : fig2Instance.Arc), 0),
    ((⟨3, 6, fig2Arc36⟩ : fig2Instance.Arc), 1),
    ((⟨4, 7, fig2Arc47⟩ : fig2Instance.Arc), 1),
    ((⟨4, 7, fig2Arc47⟩ : fig2Instance.Arc), 2),
    ((⟨5, 8, fig2Arc58⟩ : fig2Instance.Arc), 2)}
  rhs := 1

/-- Every integer path-based solution of `fig2Instance` satisfies `fig2Cut` (`rhs = 1`) and has
objective cost at least `2`. -/
theorem fig2_ilp_satisfies_cut (z : TauCeti.Assignment fig2Instance.graph.AdjHom ℝ)
    (x : ∀ k, fig2Instance.FeasiblePath k → ℝ) (hILP : fig2Instance.IsPathILPFeasible z x) :
    SatisfiesPathCut fig2Instance fig2Cut z x ∧ 2 ≤ fig2Instance.pathObj z x := by
  classical
  let a36 : fig2Instance.Arc := ⟨3, 6, fig2Arc36⟩
  let a47 : fig2Instance.Arc := ⟨4, 7, fig2Arc47⟩
  let a58 : fig2Instance.Arc := ⟨5, 8, fig2Arc58⟩
  have hne : ∀ a b : fig2Instance.Arc, a.1 ≠ b.1 → a ≠ b :=
    fun _ _ h heq ↦ h (congrArg Sigma.fst heq)
  have hOR0 : IsORRel fig2Instance 0 a36 a58 := fun p ⟨h1, h2⟩ ↦
    fig2_disjoint_arrows p.1.1 (by decide) (by decide) (by decide) h1 h2
  have hOR1 : IsORRel fig2Instance 1 a36 a47 := fun p ⟨h1, h2⟩ ↦
    fig2_disjoint_arrows p.1.1 (by decide) (by decide) (by decide) h1 h2
  have hOR2 : IsORRel fig2Instance 2 a47 a58 := fun p ⟨h1, h2⟩ ↦
    fig2_disjoint_arrows p.1.1 (by decide) (by decide) (by decide) h1 h2
  have hvc := validCut_three_commodity_cycle fig2Instance (by decide) (by decide) (by decide)
    (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
    hOR0 (fun p ↦ fig2_path0_mem_middle p.1)
    hOR1 (fun p ↦ fig2_path1_mem_middle p.1)
    hOR2 (fun p ↦ fig2_path2_mem_middle p.1) z x hILP
  refine ⟨?_, fig2_pathILP_obj_ge hILP⟩
  rw [satisfiesPathCut_iff_satisfiesArcCut_toArcFlow, satisfiesArcCut_def] at hvc ⊢
  dsimp only at hvc
  have hS : ∀ (S : Finset (fig2Instance.Arc × Fin 3)) (f : fig2Instance.Arc × Fin 3 → ℝ),
      (∀ ak, ak ∈ S ↔ ak ∈ fig2Cut.pairs) → (∑ ak ∈ S, f ak) = ∑ ak ∈ fig2Cut.pairs, f ak :=
    fun _ _ h ↦ Finset.sum_congr (Finset.ext h) fun _ _ ↦ rfl
  rw [hS _ (fun ak ↦ z ak.1.2.2) (fun ak ↦ by simp [fig2Cut, a36, a47, a58]),
    hS _ (fun ak ↦ fig2Instance.toArcFlow x ak.2 ak.1.2.2)
      (fun ak ↦ by simp [fig2Cut, a36, a47, a58])] at hvc
  exact hvc

/-- The fractional LP solution `(fig2FracZ, fig2FracX)` of `fig2Instance` is `IsPathLPFeasible`,
has objective `3 / 2`, and strictly violates `fig2Cut` (`0 < 1`). -/
theorem fig2_fractional_lp_violates_cut :
    fig2Instance.IsPathLPFeasible fig2FracZ fig2FracX ∧
      fig2Instance.pathObj fig2FracZ fig2FracX = 3 / 2 ∧
      ¬ SatisfiesPathCut fig2Instance fig2Cut fig2FracZ fig2FracX ∧
      (∑ ak ∈ fig2Cut.pairs, fig2FracZ ak.1.2.2) -
        ∑ ak ∈ fig2Cut.pairs, fig2Instance.toArcFlow fig2FracX ak.2 ak.1.2.2 = 0 := by
  let a36 : fig2Instance.Arc := ⟨3, 6, fig2Arc36⟩
  let a47 : fig2Instance.Arc := ⟨4, 7, fig2Arc47⟩
  let a58 : fig2Instance.Arc := ⟨5, 8, fig2Arc58⟩
  have hflow_half : ∀ {k : Fin 3} {p₁ p₂ : fig2Instance.FeasiblePath k}
      (hf : ∀ p,
        fig2FracX k p = (if p = p₁ then (1 / 2 : ℝ) else 0) + (if p = p₂ then 1 / 2 else 0))
      {a : fig2Instance.Arc}, (a ∈ p₁.1.1.arrows ∧ a ∉ p₂.1.1.arrows) ∨
        (a ∉ p₁.1.1.arrows ∧ a ∈ p₂.1.1.arrows) →
      fig2Instance.toArcFlow fig2FracX k a.2.2 = 1 / 2 := by
    intro k p₁ p₂ hf a hxor
    classical
    rw [fig2Instance.toArcFlow_apply_eq_sum_filter,
      show (⟨a.1, a.2.1, a.2.2⟩ : fig2Instance.Arc) = a from rfl]
    simp_rw [hf]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have hp₁ := fig2Instance.mem_feasiblePaths k p₁
    have hp₂ := fig2Instance.mem_feasiblePaths k p₂
    rcases hxor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hp₁, hp₂, h1, h2]
  have hm01 : a36 ∈ fig2Path0_1.1.1.arrows := by rw [fig2Path0_1_arrows]; simp [a36]
  have hm02 : a58 ∈ fig2Path0_2.1.1.arrows := by rw [fig2Path0_2_arrows]; simp [a58]
  have hm11 : a36 ∈ fig2Path1_1.1.1.arrows := by rw [fig2Path1_1_arrows]; simp [a36]
  have hm12 : a47 ∈ fig2Path1_2.1.1.arrows := by rw [fig2Path1_2_arrows]; simp [a47]
  have hm21 : a47 ∈ fig2Path2_1.1.1.arrows := by rw [fig2Path2_1_arrows]; simp [a47]
  have hm22 : a58 ∈ fig2Path2_2.1.1.arrows := by rw [fig2Path2_2_arrows]; simp [a58]
  have hsum6 : ∀ f : fig2Instance.Arc × Fin 3 → ℝ, (∑ ak ∈ fig2Cut.pairs, f ak) =
      f (a36, 0) + f (a58, 0) + f (a36, 1) + f (a47, 1) + f (a47, 2) + f (a58, 2) := by
    intro f; dsimp [fig2Cut]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]; ring
  have hcut_lhs : (∑ ak ∈ fig2Cut.pairs, fig2FracZ ak.1.2.2) -
      ∑ ak ∈ fig2Cut.pairs, fig2Instance.toArcFlow fig2FracX ak.2 ak.1.2.2 = 0 := by
    rw [hsum6 (fun ak ↦ fig2FracZ ak.1.2.2),
      hsum6 (fun ak ↦ fig2Instance.toArcFlow fig2FracX ak.2 ak.1.2.2),
      hflow_half fig2FracX_apply_0 (.inl ⟨hm01, fun h ↦ fig2_disjoint_arrows _ (by decide)
        (by decide) (by decide) h hm02⟩),
      hflow_half fig2FracX_apply_0 (.inr ⟨fun h ↦ fig2_disjoint_arrows _ (by decide)
        (by decide) (by decide) hm01 h, hm02⟩),
      hflow_half fig2FracX_apply_1 (.inl ⟨hm11, fun h ↦ fig2_disjoint_arrows _ (by decide)
        (by decide) (by decide) h hm12⟩),
      hflow_half fig2FracX_apply_1 (.inr ⟨fun h ↦ fig2_disjoint_arrows _ (by decide)
        (by decide) (by decide) hm11 h, hm12⟩),
      hflow_half fig2FracX_apply_2 (.inl ⟨hm21, fun h ↦ fig2_disjoint_arrows _ (by decide)
        (by decide) (by decide) h hm22⟩),
      hflow_half fig2FracX_apply_2 (.inr ⟨fun h ↦ fig2_disjoint_arrows _ (by decide)
        (by decide) (by decide) hm21 h, hm22⟩)]
    simp only [fig2FracZ_apply]; norm_num
  refine ⟨fig2_frac_feasible, fig2_frac_obj, ?_, hcut_lhs⟩
  rw [satisfiesPathCut_iff_satisfiesArcCut_toArcFlow, satisfiesArcCut_def]
  intro hsat; have hrhs : fig2Cut.rhs = 1 := rfl; linarith

end Figure2CutWitness

end ValidInequalities

section CutAugmentedRMPAndRobustPricing

variable {V K M : Type*} (I : NDSRInstance V K M)

/-- Constraint block appending a family `cuts : ι → ValidCut I` of path-based valid inequalities to
the Restricted Master Problem. -/
noncomputable def rmpCutsMatrix {ι : Type*} (cuts : ι → ValidCut I)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) : Matrix ι (RMPVar I tildeP) ℝ := by
  classical exact Matrix.of fun c j ↦ match j with
    | .inl a => ∑ ak ∈ (cuts c).pairs, if ak.1 = a then (1 : ℝ) else 0
    | .inr kp => -∑ ak ∈ (cuts c).pairs,
        if ak.2 = kp.1 ∧ ak.1 ∈ kp.2.1.1.1.arrows then (1 : ℝ) else 0
@[simp] lemma rmpCutsMatrix_apply_inl {ι : Type*} (cuts : ι → ValidCut I)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (c : ι) (a : I.Arc) :
    rmpCutsMatrix I cuts tildeP c (.inl a) =
      (by classical exact ∑ ak ∈ (cuts c).pairs, if ak.1 = a then (1 : ℝ) else 0) := rfl
@[simp] lemma rmpCutsMatrix_apply_inr {ι : Type*} (cuts : ι → ValidCut I)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (c : ι)
    (kp : Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) :
    rmpCutsMatrix I cuts tildeP c (.inr kp) =
      (by classical exact -∑ ak ∈ (cuts c).pairs,
        if ak.2 = kp.1 ∧ ak.1 ∈ kp.2.1.1.1.arrows then (1 : ℝ) else 0) := rfl
lemma rmpCutsMatrix_apply_inl_eq_card {ι : Type*} (cuts : ι → ValidCut I)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (c : ι) (a : I.Arc) :
    rmpCutsMatrix I cuts tildeP c (.inl a) =
      (by classical exact (((cuts c).pairs.filter (fun ak ↦ ak.1 = a)).card : ℝ)) := by
  classical
  rw [rmpCutsMatrix_apply_inl, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun ak _ ↦ by split_ifs <;> simp

private lemma sum_pairs_eq_sum_toFinset [DecidableEq V] [DecidableEq K] (C : ValidCut I) (k : K)
    (l : List I.Arc) :
    (∑ ak ∈ C.pairs, if ak.2 = k ∧ ak.1 ∈ l then (1 : ℝ) else 0) =
      ∑ a ∈ l.toFinset, if (a, k) ∈ C.pairs then (1 : ℝ) else 0 := by
  have hL : (∑ a ∈ l.toFinset, if (a, k) ∈ C.pairs then (1 : ℝ) else 0) =
      ∑ a ∈ l.toFinset, ∑ ak ∈ C.pairs, if ak = (a, k) then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hmem : (a, k) ∈ C.pairs
    · rw [Finset.sum_eq_single (a, k) (fun ak _ hne ↦ by simp [hne])
        (fun hn ↦ False.elim (hn hmem))]; simp [hmem]
    · rw [ite_eq_right_iff.mpr fun hm ↦ False.elim (hmem hm)]
      exact (Finset.sum_eq_zero fun ak hak ↦ by
        simp [show ak ≠ (a, k) from fun heq ↦ hmem (heq ▸ hak)]).symm
  rw [hL, Finset.sum_comm]; refine Finset.sum_congr rfl fun ak _ ↦ ?_
  by_cases hcond : ak.2 = k ∧ ak.1 ∈ l
  · rw [Finset.sum_eq_single ak.1 (fun a _ ha ↦ by
        simp [show ak ≠ (a, k) from fun heq ↦ ha (congrArg Prod.fst heq).symm])
      (fun hn ↦ False.elim (hn (List.mem_toFinset.mpr hcond.2)))]
    have heq : ak = (ak.1, k) := Prod.ext rfl hcond.1; rw [heq]; simp [hcond.2]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)]
    exact (Finset.sum_eq_zero fun a ha ↦ by
      simp [show ak ≠ (a, k) from fun heq ↦
        hcond ⟨congrArg Prod.snd heq, (congrArg Prod.fst heq).symm ▸ List.mem_toFinset.mp ha⟩]).symm

/-- Constraint matrix of the cut-augmented Restricted Master Problem. -/
noncomputable def cutRMPMatrix [DecidableEq V] [DecidableEq K] {ι : Type*}
    (cuts : ι → ValidCut I) (tildeP : ∀ k, Finset (I.FeasiblePath k)) :
    Matrix (((K × I.Arc) ⊕ (K ⊕ I.Arc)) ⊕ ι) (RMPVar I tildeP) ℝ :=
  Matrix.fromRows (rmpMatrix I tildeP) (rmpCutsMatrix I cuts tildeP)
lemma cutRMPMatrix_def [DecidableEq V] [DecidableEq K] {ι : Type*} (cuts : ι → ValidCut I)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) : cutRMPMatrix I cuts tildeP =
      Matrix.fromRows (rmpMatrix I tildeP) (rmpCutsMatrix I cuts tildeP) := rfl

/-- Right-hand side vector of the cut-augmented Restricted Master Problem. -/
def cutRMPRhs {ι : Type*} (cuts : ι → ValidCut I) : ((K × I.Arc) ⊕ (K ⊕ I.Arc)) ⊕ ι → ℝ :=
  Sum.elim (rmpRhs I) (fun c ↦ (cuts c).rhs)
lemma cutRMPRhs_def {ι : Type*} (cuts : ι → ValidCut I) :
    cutRMPRhs I cuts = Sum.elim (rmpRhs I) (fun c ↦ (cuts c).rhs) := rfl

/-- Modified arc costs `c̃_a^k = c_a^k + γ_a^k + ∑_{C ∈ calC : (a,k) ∈ C} φ^C` for cut-augmented
BCSP pricing. -/
noncomputable def cutPricingArcCost {ι : Type*} [Fintype ι] (cuts : ι → ValidCut I)
    (γ : K → I.Arc → ℝ) (φ : ι → ℝ) (k : K) : TauCeti.Assignment I.graph.AdjHom ℝ := by
  classical exact fun _ _ e ↦ I.flowCost k e + γ k (I.toArc e) +
    ∑ c : ι, if (I.toArc e, k) ∈ (cuts c).pairs then φ c else 0
@[simp] lemma cutPricingArcCost_apply {ι : Type*} [Fintype ι] (cuts : ι → ValidCut I)
    (γ : K → I.Arc → ℝ) (φ : ι → ℝ) (k : K) {u w : V} (e : I.graph.AdjHom u w) :
    cutPricingArcCost I cuts γ φ k e = I.flowCost k e + γ k (I.toArc e) +
      (by classical exact ∑ c : ι, if (I.toArc e, k) ∈ (cuts c).pairs then φ c else 0) := by
  classical rfl

/-- Exact reduced cost of path `p` in the cut-augmented Restricted Master Problem. -/
noncomputable def cutReducedCost [DecidableEq V] [DecidableEq K] {ι : Type*} [Fintype ι]
    (cuts : ι → ValidCut I) (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (φ : ι → ℝ) (k : K)
    (p : I.FeasiblePath k) : ℝ :=
  I.pathFlowCost k p +
    (∑ a ∈ p.1.1.arrows.toFinset,
      (γ k a + ∑ c : ι, if (a, k) ∈ (cuts c).pairs then φ c else 0)) - ρ k
lemma cutReducedCost_def [DecidableEq V] [DecidableEq K] {ι : Type*} [Fintype ι]
    (cuts : ι → ValidCut I) (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (φ : ι → ℝ) (k : K)
    (p : I.FeasiblePath k) :
    cutReducedCost I cuts γ ρ φ k p = I.pathFlowCost k p +
      (∑ a ∈ p.1.1.arrows.toFinset,
        (γ k a + ∑ c : ι, if (a, k) ∈ (cuts c).pairs then φ c else 0)) - ρ k := rfl

/-- **Robust pricing identity.** Cut-augmented reduced cost equals walk cost under
`cutPricingArcCost` minus `ρ^k`. -/
theorem cutReducedCost_eq_walkCost_sub [DecidableEq V] [DecidableEq K] {ι : Type*} [Fintype ι]
    (cuts : ι → ValidCut I) (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (φ : ι → ℝ) (k : K)
    (p : I.FeasiblePath k) :
    cutReducedCost I cuts γ ρ φ k p =
      TauCeti.walkCost (cutPricingArcCost I cuts γ φ k) p.1.1 - ρ k := by
  rw [cutReducedCost_def, TauCeti.walkCost_def, I.pathFlowCost_def, TauCeti.walkCost_def]
  simp only [cutPricingArcCost_apply, show ∀ a : I.Arc, I.toArc a.2.2 = a from fun _ ↦ rfl,
    add_assoc]
  rw [sum_toFinset_eq_map_sum _ p.1.2.nodup_arrows,
    ← list_map_add_sum (fun a : I.Arc ↦ I.flowCost k a.2.2)
      (fun a : I.Arc ↦ γ k a + ∑ c : ι, if (a, k) ∈ (cuts c).pairs then φ c else 0)
      p.1.1.arrows]

/-- Cut-augmented pricing subproblem equivalence. -/
theorem cutReducedCost_lt_zero_iff [DecidableEq V] [DecidableEq K] {ι : Type*} [Fintype ι]
    (cuts : ι → ValidCut I) (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (φ : ι → ℝ) (k : K)
    (p : I.FeasiblePath k) :
    cutReducedCost I cuts γ ρ φ k p < 0 ↔
      TauCeti.walkCost (cutPricingArcCost I cuts γ φ k) p.1.1 < ρ k := by
  rw [cutReducedCost_eq_walkCost_sub, sub_lt_zero]

/-- Nonnegative cut-augmented reduced cost equivalence. -/
theorem cutReducedCost_nonneg_iff [DecidableEq V] [DecidableEq K] {ι : Type*} [Fintype ι]
    (cuts : ι → ValidCut I) (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (φ : ι → ℝ) (k : K)
    (p : I.FeasiblePath k) :
    0 ≤ cutReducedCost I cuts γ ρ φ k p ↔
      ρ k ≤ TauCeti.walkCost (cutPricingArcCost I cuts γ φ k) p.1.1 := by
  rw [cutReducedCost_eq_walkCost_sub, sub_nonneg]

section CutRMPDuality

lemma rmpCutsMatrix_mulVec [Fintype V] [DecidableEq V] [DecidableRel I.graph.Adj] [Fintype K]
    {ι : Type*} (cuts : ι → ValidCut I) {tildeP : ∀ k, Finset (I.FeasiblePath k)}
    (v : RMPVar I tildeP → ℝ) (c : ι) : (rmpCutsMatrix I cuts tildeP *ᵥ v) c =
      (∑ ak ∈ (cuts c).pairs, v (.inl ak.1)) - by classical
        exact ∑ ak ∈ (cuts c).pairs,
          ∑ p ∈ (I.feasiblePaths ak.2).filter (fun p ↦ ak.1 ∈ p.1.1.arrows),
            extendRMPFlow I tildeP (rmpX I tildeP v) ak.2 p := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h1 : (∑ a : I.Arc, rmpCutsMatrix I cuts tildeP c (.inl a) * v (.inl a)) =
      ∑ ak ∈ (cuts c).pairs, v (.inl ak.1) := by
    simp only [rmpCutsMatrix_apply_inl, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ak _ ↦ ?_
    rw [Fintype.sum_eq_single ak.1 (fun a ha ↦ by simp [ha.symm])]; simp
  have h2 :
      (∑ kp : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}),
          rmpCutsMatrix I cuts tildeP c (.inr kp) * v (.inr kp)) =
        -by classical exact ∑ ak ∈ (cuts c).pairs,
          ∑ p ∈ (I.feasiblePaths ak.2).filter (fun p ↦ ak.1 ∈ p.1.1.arrows),
            extendRMPFlow I tildeP (rmpX I tildeP v) ak.2 p := by
    simp only [rmpCutsMatrix_apply_inr, neg_mul, Finset.sum_mul]
    rw [Finset.sum_neg_distrib]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ak _ ↦ ?_
    rw [Fintype.sum_sigma, Fintype.sum_eq_single ak.2
      (fun k hk ↦ Finset.sum_eq_zero fun p _ ↦ by simp [hk.symm])]
    have hsub := sum_subtype_tildeP_eq I tildeP ak.2 (fun p ↦ ak.1 ∈ p.1.1.arrows)
      (fun _ ↦ 1) (rmpX I tildeP v)
    simp only [one_mul, rmpX_apply] at hsub
    rw [Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl, ← hsub]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hm : ak.1 ∈ p.1.1.1.arrows <;> simp [hm]
  rw [h1, h2, sub_eq_add_neg]

lemma rmpCutsMatrix_transpose_mulVec [DecidableEq V] [DecidableEq K] {ι : Type*} [Fintype ι]
    (cuts : ι → ValidCut I) (tildeP : ∀ k, Finset (I.FeasiblePath k)) (φ : ι → ℝ) :
    ((rmpCutsMatrix I cuts tildeP)ᵀ *ᵥ φ) = Sum.elim
      (fun a ↦ ∑ c : ι, (((cuts c).pairs.filter (fun ak ↦ ak.1 = a)).card : ℝ) * φ c)
      (fun kp ↦ -∑ a ∈ kp.2.1.1.1.arrows.toFinset,
        ∑ c : ι, if (a, kp.1) ∈ (cuts c).pairs then φ c else 0) := by
  ext j; rcases j with a | ⟨k, p⟩
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Sum.elim_inl]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [rmpCutsMatrix_apply_inl_eq_card]
    congr 3; ext; simp
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Sum.elim_inr]
    have hterm : ∀ c : ι, rmpCutsMatrix I cuts tildeP c (.inr ⟨k, p⟩) * φ c =
        -((∑ a ∈ p.1.1.1.arrows.toFinset, if (a, k) ∈ (cuts c).pairs then (1 : ℝ) else 0) *
          φ c) := fun c ↦ by
      rw [rmpCutsMatrix_apply_inr, neg_mul]
      refine congrArg Neg.neg (congrArg (· * φ c) ?_)
      rw [← sum_pairs_eq_sum_toFinset I (cuts c) k p.1.1.1.arrows]
      refine Finset.sum_congr rfl fun ak _ ↦ ?_
      dsimp only
      by_cases hc : ak.2 = k ∧ ak.1 ∈ p.1.1.1.arrows <;> simp [hc]
    simp_rw [hterm]
    rw [Finset.sum_neg_distrib]; congr 1; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hmem : (a, k) ∈ (cuts c).pairs
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
        ite_eq_left_iff.mpr fun h ↦ absurd hmem h, one_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem,
        ite_eq_right_iff.mpr fun h ↦ absurd h hmem, zero_mul]

variable [Fintype V] [DecidableEq V] [DecidableRel I.graph.Adj] [Fintype K] [DecidableEq K]
  {ι : Type*} (cuts : ι → ValidCut I) {tildeP : ∀ k, Finset (I.FeasiblePath k)}

/-- Characterization of primal feasibility for the cut-augmented RMP. -/
theorem isIneqPrimalFeasible_cutRMP_iff (v : RMPVar I tildeP → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (cutRMPMatrix I cuts tildeP) (cutRMPRhs I cuts) v ↔
      LinearProgramming.IsIneqPrimalFeasible (rmpMatrix I tildeP) (rmpRhs I) v ∧
      ∀ c : ι, SatisfiesPathCut I (cuts c) (rmpZ I tildeP v)
        (extendRMPFlow I tildeP (rmpX I tildeP v)) := by
  classical
  rw [LinearProgramming.isIneqPrimalFeasible_iff,
    LinearProgramming.isIneqPrimalFeasible_iff, cutRMPMatrix_def, cutRMPRhs_def]
  constructor
  · rintro ⟨hrow, hnonneg⟩; refine ⟨⟨fun i ↦ ?_, hnonneg⟩, fun c ↦ ?_⟩
    · have hi := hrow (.inl i)
      rw [Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inl] at hi; exact hi
    · have hc := hrow (.inr c)
      rw [Matrix.fromRows_mulVec, Sum.elim_inr, Sum.elim_inr, rmpCutsMatrix_mulVec] at hc
      rw [satisfiesPathCut_def]
      convert hc using 3
      · simp only [rmpZ_apply, show ∀ a : I.Arc, I.toArc a.2.2 = a from fun _ ↦ rfl]
      · exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  · rintro ⟨⟨hrmp, hnonneg⟩, hcuts⟩; refine ⟨?_, hnonneg⟩; rintro (i | c)
    · rw [Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inl]; exact hrmp i
    · rw [Matrix.fromRows_mulVec, Sum.elim_inr, Sum.elim_inr, rmpCutsMatrix_mulVec]
      have hc := hcuts c; rw [satisfiesPathCut_def] at hc
      convert hc using 3
      · simp only [rmpZ_apply, show ∀ a : I.Arc, I.toArc a.2.2 = a from fun _ ↦ rfl]
      · exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl

omit [DecidableEq V] [DecidableEq K] in
lemma cutRMPRhs_dotProduct [Fintype ι] (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (θ : I.Arc → ℝ)
    (φ : ι → ℝ) :
    cutRMPRhs I cuts ⬝ᵥ Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) φ =
      ((∑ k : K, ρ k) - ∑ a : I.Arc, θ a) + ∑ c : ι, (cuts c).rhs * φ c := by
  rw [cutRMPRhs_def, sumElim_dotProduct_sumElim, rmpRhs_dotProduct]; rfl

/-- Characterization of dual feasibility for the cut-augmented RMP. -/
theorem isIneqDualFeasible_cutRMP_iff [Fintype ι] (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (θ : I.Arc → ℝ)
    (φ : ι → ℝ) :
    LinearProgramming.IsIneqDualFeasible (cutRMPMatrix I cuts tildeP) (rmpCost I tildeP)
        (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) φ) ↔
      (∀ a : I.Arc, (∑ k : K, γ k a) - θ a +
        (∑ c : ι, (((cuts c).pairs.filter (fun ak ↦ ak.1 = a)).card : ℝ) * φ c) ≤
        I.activationCost a.2.2) ∧
      (∀ k (p : I.FeasiblePath k), p ∈ tildeP k → 0 ≤ cutReducedCost I cuts γ ρ φ k p) ∧
      (∀ k a, 0 ≤ γ k a) ∧ (∀ k, 0 ≤ ρ k) ∧ (∀ a, 0 ≤ θ a) ∧ (∀ c, 0 ≤ φ c) := by
  rw [LinearProgramming.isIneqDualFeasible_iff, cutRMPMatrix_def,
    LinearProgramming.fromRows_transpose_mulVec, rmpMatrix_transpose_mulVec,
    rmpCutsMatrix_transpose_mulVec]; constructor
  · rintro ⟨hle, hnonneg⟩
    refine ⟨fun a ↦ ?_, fun k p hp ↦ ?_, fun k a ↦ hnonneg (.inl (.inl (k, a))),
      fun k ↦ hnonneg (.inl (.inr (.inl k))), fun a ↦ hnonneg (.inl (.inr (.inr a))),
      fun c ↦ hnonneg (.inr c)⟩
    · simpa [rmpCost_inl] using hle (.inl a)
    · have hkp := hle (.inr ⟨k, ⟨p, hp⟩⟩)
      simp only [Pi.add_apply, Sum.elim_inr, rmpCost_inr] at hkp
      rw [cutReducedCost_def]; simp_rw [Finset.sum_add_distrib]; linarith
  · rintro ⟨harc, hrc, hγ, hρ, hθ, hφ⟩; refine ⟨?_, ?_⟩
    · rintro (a | ⟨k, p⟩)
      · simpa [rmpCost_inl] using harc a
      · simp only [Pi.add_apply, Sum.elim_inr, rmpCost_inr]
        have hp := hrc k p.1 p.2; rw [cutReducedCost_def] at hp
        simp_rw [Finset.sum_add_distrib] at hp; linarith
    · rintro ((⟨k, a⟩ | (k | a)) | c) <;> [exact hγ k a; exact hρ k; exact hθ a; exact hφ c]

/-- **Cut-augmented RMP strong LP duality.** Any optimal primal solution to the cut-augmented RMP
admits optimal nonnegative dual multipliers `(γ, ρ, θ, φ)` with zero duality gap and nonnegative
cut-augmented reduced costs on `tildeP`. -/
theorem exists_cutRMP_dual_optimal_of_primal_optimal [Fintype ι] {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalOptimal (cutRMPMatrix I cuts tildeP) (cutRMPRhs I cuts)
      (rmpCost I tildeP) v) :
    ∃ (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (θ : I.Arc → ℝ) (φ : ι → ℝ),
      LinearProgramming.IsIneqDualOptimal (cutRMPMatrix I cuts tildeP) (cutRMPRhs I cuts)
        (rmpCost I tildeP)
        (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) φ) ∧
      (∀ k a, 0 ≤ γ k a) ∧ (∀ k, 0 ≤ ρ k) ∧ (∀ a, 0 ≤ θ a) ∧ (∀ c, 0 ≤ φ c) ∧
      rmpCost I tildeP ⬝ᵥ v =
        ((∑ k : K, ρ k) - ∑ a : I.Arc, θ a) + ∑ c : ι, (cuts c).rhs * φ c ∧
      (∀ a : I.Arc, (∑ k : K, γ k a) - θ a +
        (∑ c : ι, (((cuts c).pairs.filter (fun ak ↦ ak.1 = a)).card : ℝ) * φ c) ≤
        I.activationCost a.2.2) ∧
      (∀ k (p : I.FeasiblePath k), p ∈ tildeP k → 0 ≤ cutReducedCost I cuts γ ρ φ k p) := by
  obtain ⟨y, hy_opt, hgap⟩ := LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal hv
  let γ : K → I.Arc → ℝ := fun k a ↦ y (.inl (.inl (k, a)))
  let ρ : K → ℝ := fun k ↦ y (.inl (.inr (.inl k)))
  let θ : I.Arc → ℝ := fun a ↦ y (.inl (.inr (.inr a)))
  let φ : ι → ℝ := fun c ↦ y (.inr c)
  have hy_eq :
      Sum.elim (Sum.elim (fun ka : K × I.Arc ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) φ = y := by
    ext i; rcases i with (⟨k, a⟩ | (k | a)) | c <;> rfl
  rw [← hy_eq] at hy_opt hgap
  obtain ⟨harc, hrc, hγ, hρ, hθ, hφ⟩ :=
    (isIneqDualFeasible_cutRMP_iff I cuts γ ρ θ φ).mp hy_opt.isIneqDualFeasible
  refine ⟨γ, ρ, θ, φ, hy_opt, hγ, hρ, hθ, hφ, ?_, harc, hrc⟩; rw [← hgap, cutRMPRhs_dotProduct]

/-- **Cut-augmented full-LP lower bound.** -/
theorem cutRMP_lower_bound_full_lp [Fintype ι] {v : RMPVar I tildeP → ℝ}
    {γ : K → I.Arc → ℝ} {ρ : K → ℝ} {θ : I.Arc → ℝ} {φ : ι → ℝ}
    (hdual : LinearProgramming.IsIneqDualFeasible (cutRMPMatrix I cuts tildeP) (rmpCost I tildeP)
      (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) φ))
    (hgap : rmpCost I tildeP ⬝ᵥ v =
      ((∑ k : K, ρ k) - ∑ a : I.Arc, θ a) + ∑ c : ι, (cuts c).rhs * φ c)
    (hrc : ∀ k (p : I.FeasiblePath k), 0 ≤ cutReducedCost I cuts γ ρ φ k p)
    {z' : TauCeti.Assignment I.graph.AdjHom ℝ} {x' : ∀ k, I.FeasiblePath k → ℝ}
    (hLP' : I.IsPathLPFeasible z' x') (hcuts' : ∀ c : ι, SatisfiesPathCut I (cuts c) z' x') :
    rmpCost I tildeP ⬝ᵥ v ≤ I.pathObj z' x' := by
  let fullP : ∀ k, Finset (I.FeasiblePath k) := fun k ↦ I.feasiblePaths k
  let v' : RMPVar I fullP → ℝ := toRMPVec I fullP z' (fun kp ↦ x' kp.1 kp.2.1)
  obtain ⟨hv_rmp, hx_ext, hobj⟩ := fullP_rmp_primal_feasible I hLP'
  have hv' : LinearProgramming.IsIneqPrimalFeasible
      (cutRMPMatrix I cuts (fun k ↦ I.feasiblePaths k)) (cutRMPRhs I cuts) v' :=
    (isIneqPrimalFeasible_cutRMP_iff I cuts v').mpr
      ⟨hv_rmp, fun c ↦ by dsimp only [v']; rw [rmpZ_toRMPVec, hx_ext]; exact hcuts' c⟩
  obtain ⟨harc, _, hγ, hρ, hθ, hφ⟩ := (isIneqDualFeasible_cutRMP_iff I cuts γ ρ θ φ).mp hdual
  have hy_full : LinearProgramming.IsIneqDualFeasible
      (cutRMPMatrix I cuts (fun k ↦ I.feasiblePaths k))
      (rmpCost I (fun k ↦ I.feasiblePaths k))
      (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) φ) :=
    (isIneqDualFeasible_cutRMP_iff I cuts γ ρ θ φ).mpr
      ⟨harc, fun k p _ ↦ hrc k p, hγ, hρ, hθ, hφ⟩
  have hwd := LinearProgramming.ineq_weak_duality hv' hy_full
  rw [cutRMPRhs_dotProduct, ← hgap] at hwd; exact hwd.trans_eq hobj

/-- **Cut-preserving normalization of `≥ 1` cut-augmented RMP solutions.** -/
theorem ineq_cutRMP_normalizes_of_nonneg_flowCost (hc : ∀ k, 0 ≤ I.flowCost k)
    {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalFeasible (cutRMPMatrix I cuts tildeP)
      (cutRMPRhs I cuts) v) :
    ∃ x_norm : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ,
      I.IsPathLPFeasible (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ∧
      (∀ c : ι, SatisfiesPathCut I (cuts c) (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm)) ∧
      I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ≤ rmpCost I tildeP ⬝ᵥ v := by
  classical
  obtain ⟨hv_rmp, hv_cuts⟩ := (isIneqPrimalFeasible_cutRMP_iff I cuts v).mp hv
  obtain ⟨_, hx_le, hLP, hobj⟩ := normalize_rmp_explicit I hc hv_rmp
  refine ⟨_, hLP, fun c ↦ ?_, hobj⟩
  have hcut_v := (satisfiesPathCut_iff_satisfiesArcCut_toArcFlow I (cuts c) _ _).mp (hv_cuts c)
  rw [satisfiesPathCut_iff_satisfiesArcCut_toArcFlow, satisfiesArcCut_def]
  rw [satisfiesArcCut_def] at hcut_v
  have hsum_le :
      (∑ ak ∈ (cuts c).pairs,
        I.toArcFlow (extendRMPFlow I tildeP (fun kp ↦ v (.inr kp) /
          ∑ q : {q : I.FeasiblePath kp.1 // q ∈ tildeP kp.1}, v (.inr ⟨kp.1, q⟩)))
          ak.2 ak.1.2.2) ≤
        ∑ ak ∈ (cuts c).pairs,
          I.toArcFlow (extendRMPFlow I tildeP (rmpX I tildeP v)) ak.2 ak.1.2.2 := by
    refine Finset.sum_le_sum fun ak _ ↦ ?_
    simp_rw [I.toArcFlow_apply_eq_sum_filter]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hp : p ∈ tildeP ak.2
    · simp only [extendRMPFlow_of_mem I tildeP _ ak.2 hp, rmpX_apply]
      exact hx_le ⟨ak.2, ⟨p, hp⟩⟩
    · simp [hp]
  linarith

/-- **Exact stopping criterion for cut-augmented column generation.** Nonnegativity of
`cutReducedCost` across all feasible paths certifies global LP optimality over all path-LP solutions
satisfying `cuts`. -/
theorem cutRMP_stopping_criterion_optimal [Fintype ι] (hc : ∀ k, 0 ≤ I.flowCost k)
    {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalOptimal (cutRMPMatrix I cuts tildeP) (cutRMPRhs I cuts)
      (rmpCost I tildeP) v)
    {γ : K → I.Arc → ℝ} {ρ : K → ℝ} {θ : I.Arc → ℝ} {φ : ι → ℝ}
    (hdual : LinearProgramming.IsIneqDualFeasible (cutRMPMatrix I cuts tildeP) (rmpCost I tildeP)
      (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) φ))
    (hgap : rmpCost I tildeP ⬝ᵥ v =
      ((∑ k : K, ρ k) - ∑ a : I.Arc, θ a) + ∑ c : ι, (cuts c).rhs * φ c)
    (hrc : ∀ k (p : I.FeasiblePath k), 0 ≤ cutReducedCost I cuts γ ρ φ k p) :
    ∃ x_norm : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ,
      I.IsPathLPFeasible (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ∧
      (∀ c : ι, SatisfiesPathCut I (cuts c) (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm)) ∧
      I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) = rmpCost I tildeP ⬝ᵥ v ∧
      ∀ z' x', I.IsPathLPFeasible z' x' → (∀ c : ι, SatisfiesPathCut I (cuts c) z' x') →
        I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ≤ I.pathObj z' x' := by
  obtain ⟨x_norm, hLP, hcuts_n, hobj_le⟩ :=
    ineq_cutRMP_normalizes_of_nonneg_flowCost I cuts hc hv.isIneqPrimalFeasible
  have heq : I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) =
      rmpCost I tildeP ⬝ᵥ v :=
    le_antisymm hobj_le (cutRMP_lower_bound_full_lp I cuts hdual hgap hrc hLP hcuts_n)
  exact ⟨x_norm, hLP, hcuts_n, heq,
    fun z' x' hLP' hcuts' ↦
      heq.le.trans (cutRMP_lower_bound_full_lp I cuts hdual hgap hrc hLP' hcuts')⟩

end CutRMPDuality

end CutAugmentedRMPAndRobustPricing

section Erratum3

variable {V K M : Type*} (I : NDSRInstance V K M)

/-- Single-cut reduced-cost expression adding `φ` at most once whenever `p` traverses at least one
arc paired with `k` in `C`. -/
noncomputable def paperLine944SingleCutReducedCost (γ : K → I.Arc → ℝ) (ρ : K → ℝ)
    (C : ValidCut I) (φ : ℝ) (k : K) (p : I.FeasiblePath k) : ℝ := by
  classical exact I.pathFlowCost k p + (∑ a ∈ p.1.1.arrows.toFinset, γ k a) +
    (if ∃ a ∈ p.1.1.arrows, (a, k) ∈ C.pairs then φ else 0) - ρ k
lemma paperLine944SingleCutReducedCost_def (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (C : ValidCut I)
    (φ : ℝ) (k : K) (p : I.FeasiblePath k) :
    paperLine944SingleCutReducedCost I γ ρ C φ k p =
      (by classical exact I.pathFlowCost k p + (∑ a ∈ p.1.1.arrows.toFinset, γ k a) +
        (if ∃ a ∈ p.1.1.arrows, (a, k) ∈ C.pairs then φ else 0) - ρ k) := rfl

private lemma paperLine944SingleCutReducedCost_eq_sum_map (γ : K → I.Arc → ℝ) (ρ : K → ℝ)
    (C : ValidCut I) (φ : ℝ) (k : K) (p : I.FeasiblePath k)
    (hex : ∃ a ∈ p.1.1.arrows, (a, k) ∈ C.pairs) :
    paperLine944SingleCutReducedCost I γ ρ C φ k p =
      I.pathFlowCost k p + (p.1.1.arrows.map (γ k)).sum + φ - ρ k := by
  classical
  rw [paperLine944SingleCutReducedCost_def, sum_toFinset_eq_map_sum _ p.1.2.nodup_arrows,
    ite_eq_left hex]

private def err3AdjBool (u v : Fin 13) : Bool :=
  match u.1, v.1 with
  | 0, 3 | 0, 5 | 1, 3 | 1, 4 | 2, 4 | 2, 5
  | 3, 6 | 4, 7 | 5, 8 | 8, 9
  | 6, 12 | 6, 10 | 7, 10 | 7, 11 | 9, 11 | 9, 12 => true
  | _, _ => false

private def err3Graph : Digraph (Fin 13) where
  Adj u v := err3AdjBool u v = true

private instance : DecidableRel err3Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (err3AdjBool u v = true))

private lemma err3Graph_lt : ∀ u v : Fin 13, err3Graph.Adj u v → u < v := by decide

private def err3Instance : NDSRInstance (Fin 13) (Fin 3) Unit where
  graph := err3Graph
  source k := match k with | 0 => 0 | 1 => 1 | 2 => 2
  sink k := match k with | 0 => 12 | 1 => 10 | 2 => 11
  activationCost u v _ :=
    if (u = 3 ∧ v = 6) ∨ (u = 4 ∧ v = 7) ∨ (u = 8 ∧ v = 9) then 1
    else if u = 5 ∧ v = 8 then 2 else 0
  flowCost _ := 0
  weight _ _ := 0
  limit _ _ := 0

private instance : DecidableRel err3Instance.graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (err3AdjBool u v = true))

private def err3ArcA : err3Instance.Arc := ⟨3, 6, (⟨rfl⟩ : err3Instance.graph.AdjHom 3 6)⟩
private def err3ArcB : err3Instance.Arc := ⟨4, 7, (⟨rfl⟩ : err3Instance.graph.AdjHom 4 7)⟩
private def err3ArcC1 : err3Instance.Arc := ⟨5, 8, (⟨rfl⟩ : err3Instance.graph.AdjHom 5 8)⟩
private def err3ArcC2 : err3Instance.Arc := ⟨8, 9, (⟨rfl⟩ : err3Instance.graph.AdjHom 8 9)⟩

private lemma err3_arc_ne_of_fst {a b : err3Instance.Arc} (h : a.1 ≠ b.1) : a ≠ b :=
  fun heq ↦ h (congrArg Sigma.fst heq)

private def err3MkPath3 (k : Fin 3) (v₁ v₂ : Fin 13)
    (e₁ : err3Instance.graph.AdjHom (err3Instance.source k) v₁)
    (e₂ : err3Instance.graph.AdjHom v₁ v₂)
    (e₃ : err3Instance.graph.AdjHom v₂ (err3Instance.sink k))
    (hnd : ([err3Instance.source k, v₁, v₂, err3Instance.sink k] : List (Fin 13)).Nodup) :
    err3Instance.FeasiblePath k :=
  ⟨⟨(((TauCeti.ArrowWalk.nil _).cons e₁).cons e₂).cons e₃, by
      rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
        TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
        TauCeti.ArrowWalk.vertices_nil]; exact hnd⟩,
    fun _ ↦ by
      change TauCeti.walkCost (0 : TauCeti.Assignment err3Instance.graph.AdjHom ℝ) _ ≤ 0
      rw [TauCeti.walkCost_zero]⟩

private def err3MkPath4 (k : Fin 3) (v₁ v₂ v₃ : Fin 13)
    (e₁ : err3Instance.graph.AdjHom (err3Instance.source k) v₁)
    (e₂ : err3Instance.graph.AdjHom v₁ v₂)
    (e₃ : err3Instance.graph.AdjHom v₂ v₃)
    (e₄ : err3Instance.graph.AdjHom v₃ (err3Instance.sink k))
    (hnd : ([err3Instance.source k, v₁, v₂, v₃, err3Instance.sink k] : List (Fin 13)).Nodup) :
    err3Instance.FeasiblePath k :=
  ⟨⟨((((TauCeti.ArrowWalk.nil _).cons e₁).cons e₂).cons e₃).cons e₄, by
      rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
        TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
        TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; exact hnd⟩,
    fun _ ↦ by
      change TauCeti.walkCost (0 : TauCeti.Assignment err3Instance.graph.AdjHom ℝ) _ ≤ 0
      rw [TauCeti.walkCost_zero]⟩

private def err3P0A : err3Instance.FeasiblePath 0 :=
  err3MkPath3 0 3 6 ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ (by decide)
private def err3P0B : err3Instance.FeasiblePath 0 :=
  err3MkPath4 0 5 8 9 ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ (by decide)
private def err3P1A : err3Instance.FeasiblePath 1 :=
  err3MkPath3 1 3 6 ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ (by decide)
private def err3P1B : err3Instance.FeasiblePath 1 :=
  err3MkPath3 1 4 7 ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ (by decide)
private def err3P2A : err3Instance.FeasiblePath 2 :=
  err3MkPath3 2 4 7 ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ (by decide)
private def err3P2B : err3Instance.FeasiblePath 2 :=
  err3MkPath4 2 5 8 9 ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ (by decide)

private lemma err3_no_in_sources :
    ∀ s u : Fin 13, s = 0 ∨ s = 1 ∨ s = 2 → ¬err3Instance.graph.Adj u s := by decide

private lemma err3_walk_to_src {s v : Fin 13} (hv : v = 0 ∨ v = 1 ∨ v = 2)
    (w : TauCeti.ArrowWalk err3Instance.graph.AdjHom s v) : s = v := by
  cases w with
  | nil => rfl
  | @cons u _ _ e => exact False.elim (err3_no_in_sources v u hv e.down)

private lemma err3_walk_two_step_unique (s₀ m₁ m₂ : Fin 13)
    (hm₂ : ∀ u, err3Instance.graph.Adj u m₂ → u = m₁)
    (hm₁ : ∀ y, err3Instance.graph.Adj y m₁ → y = 0 ∨ y = 1 ∨ y = 2)
    (hs₀m₁ : s₀ ≠ m₁) (hs₀m₂ : s₀ ≠ m₂)
    (e₁ : err3Instance.graph.AdjHom s₀ m₁) (e₂ : err3Instance.graph.AdjHom m₁ m₂)
    {w : TauCeti.ArrowWalk err3Instance.graph.AdjHom s₀ m₂} (hw : w.IsPath) :
    w = ((TauCeti.ArrowWalk.nil s₀).cons e₁).cons e₂ := by
  cases w with
  | nil => exact False.elim (hs₀m₂ rfl)
  | @cons u _ q f₂ =>
    change TauCeti.ArrowWalk err3Instance.graph.AdjHom s₀ u at q
    change err3Instance.graph.AdjHom u m₂ at f₂
    have hu := hm₂ u f₂.down; subst u
    cases q with
    | nil => exact False.elim (hs₀m₁ rfl)
    | @cons y _ q' f₁ =>
      change TauCeti.ArrowWalk err3Instance.graph.AdjHom s₀ y at q'
      change err3Instance.graph.AdjHom y m₁ at f₁
      have hy := (err3_walk_to_src (hm₁ y f₁.down) q').symm; subst y
      have hnil := congrArg Subtype.val (TauCeti.SimplePath.eq_nil ⟨q', hw.of_cons.of_cons⟩)
      subst hnil
      have hf₁ : f₁ = e₁ := Subsingleton.elim _ _
      have hf₂ : f₂ = e₂ := Subsingleton.elim _ _
      subst hf₁; subst hf₂; rfl

private lemma err3_walk_three_step_unique (s₀ m₁ m₂ m₃ : Fin 13)
    (hm₃ : ∀ u, err3Instance.graph.Adj u m₃ → u = m₂)
    (hm₂ : ∀ y, err3Instance.graph.Adj y m₂ → y = m₁)
    (hm₁ : ∀ z, err3Instance.graph.Adj z m₁ → z = 0 ∨ z = 1 ∨ z = 2)
    (hs₀m₃ : s₀ ≠ m₃) (hs₀m₂ : s₀ ≠ m₂) (hs₀m₁ : s₀ ≠ m₁)
    (e₁ : err3Instance.graph.AdjHom s₀ m₁) (e₂ : err3Instance.graph.AdjHom m₁ m₂)
    (e₃ : err3Instance.graph.AdjHom m₂ m₃)
    {w : TauCeti.ArrowWalk err3Instance.graph.AdjHom s₀ m₃} (hw : w.IsPath) :
    w = (((TauCeti.ArrowWalk.nil s₀).cons e₁).cons e₂).cons e₃ := by
  cases w with
  | nil => exact False.elim (hs₀m₃ rfl)
  | @cons u _ q f₃ =>
    change TauCeti.ArrowWalk err3Instance.graph.AdjHom s₀ u at q
    change err3Instance.graph.AdjHom u m₃ at f₃
    have hu := hm₃ u f₃.down; subst u
    cases q with
    | nil => exact False.elim (hs₀m₂ rfl)
    | @cons y _ q' f₂ =>
      change TauCeti.ArrowWalk err3Instance.graph.AdjHom s₀ y at q'
      change err3Instance.graph.AdjHom y m₂ at f₂
      have hy := hm₂ y f₂.down; subst y
      cases q' with
      | nil => exact False.elim (hs₀m₁ rfl)
      | @cons z _ q'' f₁ =>
        change TauCeti.ArrowWalk err3Instance.graph.AdjHom s₀ z at q''
        change err3Instance.graph.AdjHom z m₁ at f₁
        have hz := (err3_walk_to_src (hm₁ z f₁.down) q'').symm; subst z
        have hnil :=
          congrArg Subtype.val (TauCeti.SimplePath.eq_nil ⟨q'', hw.of_cons.of_cons.of_cons⟩)
        subst hnil
        have hf₁ : f₁ = e₁ := Subsingleton.elim _ _
        have hf₂ : f₂ = e₂ := Subsingleton.elim _ _
        have hf₃ : f₃ = e₃ := Subsingleton.elim _ _
        subst hf₁; subst hf₂; subst hf₃; rfl

private lemma err3_path0_cases (p : err3Instance.FeasiblePath 0) : p = err3P0A ∨ p = err3P0B := by
  obtain ⟨⟨w, hw⟩, _⟩ := p
  cases w with
  | @cons u _ q e =>
    change TauCeti.ArrowWalk err3Instance.graph.AdjHom 0 u at q
    change err3Instance.graph.AdjHom u 12 at e
    rcases (by decide : ∀ u : Fin 13, err3Instance.graph.Adj u 12 → u = 6 ∨ u = 9) u e.down
        with rfl | rfl
    · left; ext1; ext1
      exact congrArg₂ TauCeti.ArrowWalk.cons (err3_walk_two_step_unique 0 3 6 (by decide)
        (by decide) (by decide) (by decide) ⟨rfl⟩ ⟨rfl⟩ hw.of_cons) (Subsingleton.elim _ _)
    · right; ext1; ext1
      exact congrArg₂ TauCeti.ArrowWalk.cons (err3_walk_three_step_unique 0 5 8 9 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ hw.of_cons)
        (Subsingleton.elim _ _)

private lemma err3_path1_cases (p : err3Instance.FeasiblePath 1) : p = err3P1A ∨ p = err3P1B := by
  obtain ⟨⟨w, hw⟩, _⟩ := p
  cases w with
  | @cons u _ q e =>
    change TauCeti.ArrowWalk err3Instance.graph.AdjHom 1 u at q
    change err3Instance.graph.AdjHom u 10 at e
    rcases (by decide : ∀ u : Fin 13, err3Instance.graph.Adj u 10 → u = 6 ∨ u = 7) u e.down
        with rfl | rfl
    · left; ext1; ext1
      exact congrArg₂ TauCeti.ArrowWalk.cons (err3_walk_two_step_unique 1 3 6 (by decide)
        (by decide) (by decide) (by decide) ⟨rfl⟩ ⟨rfl⟩ hw.of_cons) (Subsingleton.elim _ _)
    · right; ext1; ext1
      exact congrArg₂ TauCeti.ArrowWalk.cons (err3_walk_two_step_unique 1 4 7 (by decide)
        (by decide) (by decide) (by decide) ⟨rfl⟩ ⟨rfl⟩ hw.of_cons) (Subsingleton.elim _ _)

private lemma err3_path2_cases (p : err3Instance.FeasiblePath 2) : p = err3P2A ∨ p = err3P2B := by
  obtain ⟨⟨w, hw⟩, _⟩ := p
  cases w with
  | @cons u _ q e =>
    change TauCeti.ArrowWalk err3Instance.graph.AdjHom 2 u at q
    change err3Instance.graph.AdjHom u 11 at e
    rcases (by decide : ∀ u : Fin 13, err3Instance.graph.Adj u 11 → u = 7 ∨ u = 9) u e.down
        with rfl | rfl
    · left; ext1; ext1
      exact congrArg₂ TauCeti.ArrowWalk.cons (err3_walk_two_step_unique 2 4 7 (by decide)
        (by decide) (by decide) (by decide) ⟨rfl⟩ ⟨rfl⟩ hw.of_cons) (Subsingleton.elim _ _)
    · right; ext1; ext1
      exact congrArg₂ TauCeti.ArrowWalk.cons (err3_walk_three_step_unique 2 5 8 9 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) ⟨rfl⟩ ⟨rfl⟩ ⟨rfl⟩ hw.of_cons)
        (Subsingleton.elim _ _)

private lemma err3_activation_cost_sum (z : TauCeti.Assignment err3Instance.graph.AdjHom ℝ) :
    TauCeti.assignmentCost err3Instance.activationCost z =
      z err3ArcA.2.2 + z err3ArcB.2.2 + 2 * z err3ArcC1.2.2 + z err3ArcC2.2.2 := by
  rw [TauCeti.assignmentCost_def]
  have hrow : ∀ (u₀ v₀ : Fin 13) (huv : err3Instance.graph.AdjHom u₀ v₀)
      (honly : ∀ v, err3Instance.graph.Adj u₀ v → v = v₀),
      (∑ v : Fin 13, ∑ e : err3Instance.graph.AdjHom u₀ v,
        z e • err3Instance.activationCost e) = z huv * err3Instance.activationCost huv := by
    intro u₀ v₀ huv honly
    rw [Fintype.sum_eq_single v₀ (fun v hv ↦ Finset.sum_eq_zero fun e _ ↦
      False.elim (hv (honly v e.down))), Fintype.sum_eq_single huv
      (fun e he ↦ False.elim (he (Subsingleton.elim _ _))), smul_eq_mul]
  have hzero : ∀ u : Fin 13, u ∉ ({3, 4, 5, 8} : Finset (Fin 13)) →
      (∑ v : Fin 13, ∑ e : err3Instance.graph.AdjHom u v,
        z e • err3Instance.activationCost e) = 0 := fun u hu ↦
    Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      have ha : err3Instance.activationCost e = 0 := by
        dsimp [err3Instance]; split_ifs with h1 h2
        · rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at hu
        · rcases h2 with ⟨rfl, _⟩; simp at hu
        · rfl
      simp [ha]
  have hS : ({err3ArcA.1, err3ArcB.1, err3ArcC1.1, err3ArcC2.1} : Finset (Fin 13)) =
      {3, 4, 5, 8} := rfl
  have hcA : err3Instance.activationCost err3ArcA.2.2 = 1 := by simp [err3Instance, err3ArcA]
  have hcB : err3Instance.activationCost err3ArcB.2.2 = 1 := by simp [err3Instance, err3ArcB]
  have hcC1 : err3Instance.activationCost err3ArcC1.2.2 = 2 := by simp [err3Instance, err3ArcC1]
  have hcC2 : err3Instance.activationCost err3ArcC2.2.2 = 1 := by simp [err3Instance, err3ArcC2]
  rw [← Finset.sum_subset (Finset.subset_univ
        ({err3ArcA.1, err3ArcB.1, err3ArcC1.1, err3ArcC2.1} : Finset (Fin 13)))
      (fun u _ hu ↦ hzero u (hS ▸ hu)),
    Finset.sum_insert (by dsimp [err3ArcA, err3ArcB, err3ArcC1, err3ArcC2]; decide),
    Finset.sum_insert (by dsimp [err3ArcB, err3ArcC1, err3ArcC2]; decide),
    Finset.sum_insert (by dsimp [err3ArcC1, err3ArcC2]; decide), Finset.sum_singleton,
    hrow err3ArcA.1 err3ArcA.2.1 err3ArcA.2.2 (by dsimp [err3ArcA]; decide),
    hrow err3ArcB.1 err3ArcB.2.1 err3ArcB.2.2 (by dsimp [err3ArcB]; decide),
    hrow err3ArcC1.1 err3ArcC1.2.1 err3ArcC1.2.2 (by dsimp [err3ArcC1]; decide),
    hrow err3ArcC2.1 err3ArcC2.2.1 err3ArcC2.2.2 (by dsimp [err3ArcC2]; decide),
    hcA, hcB, hcC1, hcC2]
  ring

private noncomputable def err3C : ValidCut err3Instance where
  pairs := by
    classical exact {(err3ArcA, 0), (err3ArcC1, 0), (err3ArcC2, 0),
      (err3ArcA, 1), (err3ArcB, 1), (err3ArcB, 2), (err3ArcC1, 2)}
  rhs := 1

private lemma err3C_sum (f : err3Instance.Arc × Fin 3 → ℝ) :
    (∑ ak ∈ err3C.pairs, f ak) =
      f (err3ArcA, 0) + f (err3ArcC1, 0) + f (err3ArcC2, 0) +
      f (err3ArcA, 1) + f (err3ArcB, 1) + f (err3ArcB, 2) + f (err3ArcC1, 2) := by
  classical
  have hAB := err3_arc_ne_of_fst (a := err3ArcA) (b := err3ArcB) (by decide)
  have hAC1 := err3_arc_ne_of_fst (a := err3ArcA) (b := err3ArcC1) (by decide)
  have hAC2 := err3_arc_ne_of_fst (a := err3ArcA) (b := err3ArcC2) (by decide)
  have hBC1 := err3_arc_ne_of_fst (a := err3ArcB) (b := err3ArcC1) (by decide)
  have hC1C2 := err3_arc_ne_of_fst (a := err3ArcC1) (b := err3ArcC2) (by decide)
  have heq : err3C.pairs = insert (err3ArcA, 0) (insert (err3ArcC1, 0)
      (insert (err3ArcC2, 0) (insert (err3ArcA, 1) (insert (err3ArcB, 1)
        (insert (err3ArcB, 2) {(err3ArcC1, 2)}))))) := by ext; simp [err3C]
  rw [heq, Finset.sum_insert (by simp [hAC1, hAC2]),
    Finset.sum_insert (by simp [hC1C2]), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp [hAB]), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp [hBC1]), Finset.sum_singleton]; ring

private lemma err3C_valid_ilp (z : TauCeti.Assignment err3Instance.graph.AdjHom ℝ)
    (x : ∀ k, err3Instance.FeasiblePath k → ℝ) (hILP : err3Instance.IsPathILPFeasible z x) :
    SatisfiesPathCut err3Instance err3C z x := by
  classical
  have hdisj : ∀ {s t : Fin 13} {a b : err3Instance.Arc}
      (w : TauCeti.ArrowWalk err3Instance.graph.AdjHom s t),
      a.1 ≠ b.1 → a.1 < b.2.1 → b.1 < a.2.1 →
      a ∈ w.arrows → b ∈ w.arrows → False := fun w hne hab hba ha hb ↦ by
    rcases dag_two_arrows_ordered err3Graph_lt w ha hb with rfl | hle | hle
    · exact hne rfl
    · exact not_le_of_gt hba hle
    · exact not_le_of_gt hab hle
  have hOR0 : IsORRel err3Instance 0 err3ArcA err3ArcC1 := fun p ⟨h1, h2⟩ ↦
    hdisj p.1.1 (by decide) (by decide) (by decide) h1 h2
  have hCUT0 : IsCUTRel err3Instance 0 err3ArcA err3ArcC1 := fun p ↦ by
    rcases err3_path0_cases p with rfl | rfl
    · left; dsimp [err3P0A, err3MkPath3, err3ArcA]; simp [TauCeti.ArrowWalk.arrows_cons]
    · right; dsimp [err3P0B, err3MkPath4, err3ArcC1]; simp [TauCeti.ArrowWalk.arrows_cons]
  have hOR1 : IsORRel err3Instance 1 err3ArcA err3ArcB := fun p ⟨h1, h2⟩ ↦
    hdisj p.1.1 (by decide) (by decide) (by decide) h1 h2
  have hCUT1 : IsCUTRel err3Instance 1 err3ArcA err3ArcB := fun p ↦ by
    rcases err3_path1_cases p with rfl | rfl
    · left; dsimp [err3P1A, err3MkPath3, err3ArcA]; simp [TauCeti.ArrowWalk.arrows_cons]
    · right; dsimp [err3P1B, err3MkPath3, err3ArcB]; simp [TauCeti.ArrowWalk.arrows_cons]
  have hOR2 : IsORRel err3Instance 2 err3ArcB err3ArcC1 := fun p ⟨h1, h2⟩ ↦
    hdisj p.1.1 (by decide) (by decide) (by decide) h1 h2
  have hCUT2 : IsCUTRel err3Instance 2 err3ArcB err3ArcC1 := fun p ↦ by
    rcases err3_path2_cases p with rfl | rfl
    · left; dsimp [err3P2A, err3MkPath3, err3ArcB]; simp [TauCeti.ArrowWalk.arrows_cons]
    · right; dsimp [err3P2B, err3MkPath4, err3ArcC1]; simp [TauCeti.ArrowWalk.arrows_cons]
  have hcore := validCut_three_commodity_cycle err3Instance (by decide) (by decide) (by decide)
    (err3_arc_ne_of_fst (by decide)) (err3_arc_ne_of_fst (by decide))
    (err3_arc_ne_of_fst (by decide)) hOR0 hCUT0 hOR1 hCUT1 hOR2 hCUT2 z x hILP
  rw [satisfiesPathCut_iff_satisfiesArcCut_toArcFlow, satisfiesArcCut_def] at hcore ⊢
  dsimp only at hcore
  have h6 : ∀ (S : Finset (err3Instance.Arc × Fin 3)) (f : err3Instance.Arc × Fin 3 → ℝ),
      (∀ ak, ak ∈ S ↔ ak = (err3ArcA, 0) ∨ ak = (err3ArcC1, 0) ∨ ak = (err3ArcA, 1) ∨
        ak = (err3ArcB, 1) ∨ ak = (err3ArcB, 2) ∨ ak = (err3ArcC1, 2)) →
      (∑ ak ∈ S, f ak) = f (err3ArcA, 0) + f (err3ArcC1, 0) + f (err3ArcA, 1) +
        f (err3ArcB, 1) + f (err3ArcB, 2) + f (err3ArcC1, 2) := fun S f hmem ↦ by
    have hAB := err3_arc_ne_of_fst (a := err3ArcA) (b := err3ArcB) (by decide)
    have hAC1 := err3_arc_ne_of_fst (a := err3ArcA) (b := err3ArcC1) (by decide)
    have hBC1 := err3_arc_ne_of_fst (a := err3ArcB) (b := err3ArcC1) (by decide)
    have hS6 : S = insert (err3ArcA, 0) (insert (err3ArcC1, 0) (insert (err3ArcA, 1)
        (insert (err3ArcB, 1) (insert (err3ArcB, 2) {(err3ArcC1, 2)})))) :=
      Finset.ext fun ak ↦ by simp [hmem]
    rw [hS6, Finset.sum_insert (by simp [hAC1]), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp [hAB]), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp [hBC1]), Finset.sum_singleton]; ring
  rw [h6 _ (fun ak ↦ z ak.1.2.2) (fun ak ↦ by simp),
    h6 _ (fun ak ↦ err3Instance.toArcFlow x ak.2 ak.1.2.2) (fun ak ↦ by simp)] at hcore
  have hlink : err3Instance.toArcFlow x 0 err3ArcC2.2.2 ≤ z err3ArcC2.2.2 := by
    rw [err3Instance.toArcFlow_apply_eq_sum_filter]
    exact (err3Instance.isPathLinking_def z x).mp
      ((err3Instance.isPathILPFeasible_def z x).mp hILP).1 0 err3ArcC2.2.2
  rw [err3C_sum (fun ak ↦ z ak.1.2.2),
    err3C_sum (fun ak ↦ err3Instance.toArcFlow x ak.2 ak.1.2.2)]
  change (1 : ℝ) ≤ _; linarith

/-- On a 13-vertex, 3-commodity DAG with a genuine `3OR + IF` ILP-valid cut `C` (`rhs = 1`), all
path subsets nonempty, distinct commodity terminals, and zero flow costs and weights, there exist a
primal optimal cut-augmented RMP solution `v` and dual optimal multipliers `(γ, ρ, θ, φ)` with
`φ () = 1 > 0` such that every feasible path across all commodities has nonnegative true reduced
cost (`cutReducedCost`), the excluded path `p = 0 → 5 → 8 → 9 → 12` has `cutReducedCost = +1/2 > 0`
and `γ 0 a = 0` on its arcs, whereas `paperLine944SingleCutReducedCost` evaluates to `-1/2 < 0`. -/
theorem erratum3_line944_counterexample :
    ∃ (I : NDSRInstance (Fin 13) (Fin 3) Unit) (_ : DecidableRel I.graph.Adj)
      (tildeP : ∀ k, Finset (I.FeasiblePath k)) (C : ValidCut I)
      (v : RMPVar I tildeP → ℝ) (γ : Fin 3 → I.Arc → ℝ) (ρ : Fin 3 → ℝ)
      (θ : I.Arc → ℝ) (φ : Unit → ℝ) (k₀ : Fin 3) (p : I.FeasiblePath k₀),
      (∀ k, I.source k ≠ I.sink k) ∧ (∀ k, 0 ≤ I.flowCost k) ∧
      (∀ k m, 0 ≤ I.weight k m) ∧ (∀ k, (I.feasiblePaths k).Nonempty) ∧
      (∀ z x, I.IsPathILPFeasible z x → SatisfiesPathCut I C z x) ∧
      LinearProgramming.IsIneqPrimalOptimal (cutRMPMatrix I (fun _ : Unit ↦ C) tildeP)
        (cutRMPRhs I (fun _ : Unit ↦ C)) (rmpCost I tildeP) v ∧
      LinearProgramming.IsIneqDualOptimal (cutRMPMatrix I (fun _ : Unit ↦ C) tildeP)
        (cutRMPRhs I (fun _ : Unit ↦ C)) (rmpCost I tildeP)
        (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) φ) ∧
      φ () = 1 ∧ ρ k₀ = 3 / 2 ∧ (∀ a ∈ p.1.1.arrows, γ k₀ a = 0) ∧
      (∀ k (q : I.FeasiblePath k), 0 ≤ cutReducedCost I (fun _ : Unit ↦ C) γ ρ φ k q) ∧
      cutReducedCost I (fun _ : Unit ↦ C) γ ρ φ k₀ p = 1 / 2 ∧
      paperLine944SingleCutReducedCost I γ ρ C (φ ()) k₀ p = -(1 / 2) := by
  classical
  let tildeP : ∀ k : Fin 3, Finset (err3Instance.FeasiblePath k) := fun k ↦ match k with
    | 0 => {err3P0A} | 1 => {err3P1A, err3P1B} | 2 => {err3P2A, err3P2B}
  let cuts : Unit → ValidCut err3Instance := fun _ ↦ err3C
  let v : RMPVar err3Instance tildeP → ℝ := fun j ↦ match j with
    | .inl a => if a = err3ArcC1 ∨ a = err3ArcC2 then 0 else 1
    | .inr ⟨0, _⟩ => 1
    | .inr ⟨1, p⟩ => if p.1 = err3P1A then 1 else 0
    | .inr ⟨2, p⟩ => if p.1 = err3P2A then 1 else 0
  let γ : Fin 3 → err3Instance.Arc → ℝ := fun k a ↦
    if k = 0 ∧ a = err3ArcA then 1 / 2 else 0
  let ρ : Fin 3 → ℝ := fun k ↦ match k with | 0 => 3 / 2 | 1 => 1 | 2 => 1
  let θ : err3Instance.Arc → ℝ := fun a ↦
    if a = err3ArcA then 3 / 2 else if a = err3ArcB then 1 else 0
  let φ : Unit → ℝ := fun _ ↦ 1
  let pkA : ∀ k : Fin 3, err3Instance.FeasiblePath k
    | 0 => err3P0A | 1 => err3P1A | 2 => err3P2A
  have hfin3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := fun k ↦ by fin_cases k <;> simp
  have hAB := err3_arc_ne_of_fst (a := err3ArcA) (b := err3ArcB) (by decide)
  have hAC1 := err3_arc_ne_of_fst (a := err3ArcA) (b := err3ArcC1) (by decide)
  have hAC2 := err3_arc_ne_of_fst (a := err3ArcA) (b := err3ArcC2) (by decide)
  have hBC1 := err3_arc_ne_of_fst (a := err3ArcB) (b := err3ArcC1) (by decide)
  have hBC2 := err3_arc_ne_of_fst (a := err3ArcB) (b := err3ArcC2) (by decide)
  have hC1C2 := err3_arc_ne_of_fst (a := err3ArcC1) (b := err3ArcC2) (by decide)
  have hp0A_arr : err3P0A.1.1.arrows = [⟨0, 3, ⟨rfl⟩⟩, err3ArcA, ⟨6, 12, ⟨rfl⟩⟩] := by
    dsimp [err3P0A, err3MkPath3, err3ArcA, err3Instance]; simp [TauCeti.ArrowWalk.arrows_cons]
  have hp0B_arr : err3P0B.1.1.arrows =
      [⟨0, 5, ⟨rfl⟩⟩, err3ArcC1, err3ArcC2, ⟨9, 12, ⟨rfl⟩⟩] := by
    dsimp [err3P0B, err3MkPath4, err3ArcC1, err3ArcC2, err3Instance]
    simp [TauCeti.ArrowWalk.arrows_cons]
  have hp1A_arr : err3P1A.1.1.arrows = [⟨1, 3, ⟨rfl⟩⟩, err3ArcA, ⟨6, 10, ⟨rfl⟩⟩] := by
    dsimp [err3P1A, err3MkPath3, err3ArcA, err3Instance]; simp [TauCeti.ArrowWalk.arrows_cons]
  have hp1B_arr : err3P1B.1.1.arrows = [⟨1, 4, ⟨rfl⟩⟩, err3ArcB, ⟨7, 10, ⟨rfl⟩⟩] := by
    dsimp [err3P1B, err3MkPath3, err3ArcB, err3Instance]; simp [TauCeti.ArrowWalk.arrows_cons]
  have hp2A_arr : err3P2A.1.1.arrows = [⟨2, 4, ⟨rfl⟩⟩, err3ArcB, ⟨7, 11, ⟨rfl⟩⟩] := by
    dsimp [err3P2A, err3MkPath3, err3ArcB, err3Instance]; simp [TauCeti.ArrowWalk.arrows_cons]
  have hp2B_arr : err3P2B.1.1.arrows =
      [⟨2, 5, ⟨rfl⟩⟩, err3ArcC1, err3ArcC2, ⟨9, 11, ⟨rfl⟩⟩] := by
    dsimp [err3P2B, err3MkPath4, err3ArcC1, err3ArcC2, err3Instance]
    simp [TauCeti.ArrowWalk.arrows_cons]
  have hnotmem : ∀ {a : err3Instance.Arc} {l : List err3Instance.Arc},
      a.1 ∉ l.map Sigma.fst → a ∉ l := fun h1 h2 ↦ h1 (List.mem_map_of_mem h2)
  have hpath0 : ∀ (k : Fin 3) (q : err3Instance.FeasiblePath k),
      err3Instance.pathFlowCost k q = 0 := fun k q ↦ by
    rw [err3Instance.pathFlowCost_def, TauCeti.walkCost_def]
    exact List.sum_eq_zero fun y hy ↦ by rw [List.mem_map] at hy; obtain ⟨a, _, rfl⟩ := hy; rfl
  have hv_ext : ∀ (k : Fin 3) (q : err3Instance.FeasiblePath k),
      extendRMPFlow err3Instance tildeP (rmpX err3Instance tildeP v) k q =
        if q = pkA k then 1 else 0 := by
    intro k q; rcases hfin3 k with rfl | rfl | rfl
    · by_cases hq : q = err3P0A
      · subst hq; rw [extendRMPFlow_of_mem _ _ _ 0 (Finset.mem_singleton_self _)]; simp [v, pkA]
      · rw [extendRMPFlow_of_notMem _ _ _ 0 (by simpa [tildeP] using hq),
          ite_eq_right (show q ≠ pkA 0 from hq)]
    · by_cases hm : q ∈ tildeP 1
      · rw [extendRMPFlow_of_mem _ _ _ 1 hm]; simp [v, pkA]
      · rw [extendRMPFlow_of_notMem _ _ _ 1 hm]
        exact (ite_eq_right (show q ≠ pkA 1 from fun h ↦ hm (by rw [h]; simp [pkA, tildeP]))).symm
    · by_cases hm : q ∈ tildeP 2
      · rw [extendRMPFlow_of_mem _ _ _ 2 hm]; simp [v, pkA]
      · rw [extendRMPFlow_of_notMem _ _ _ 2 hm]
        exact (ite_eq_right (show q ≠ pkA 2 from fun h ↦ hm (by rw [h]; simp [pkA, tildeP]))).symm
  have hflow_arc : ∀ (k : Fin 3) (a : err3Instance.Arc),
      err3Instance.toArcFlow (extendRMPFlow err3Instance tildeP (rmpX err3Instance tildeP v))
        k a.2.2 = if a ∈ (pkA k).1.1.arrows then 1 else 0 := by
    intro k a; rw [err3Instance.toArcFlow_apply_eq_sum_filter, Finset.sum_filter]
    rw [Finset.sum_eq_single (pkA k)]
    · rw [hv_ext]; simp
    · intro q _ hq; rw [hv_ext, ite_eq_right hq]; simp
    · intro hm; exact False.elim (hm (err3Instance.mem_feasiblePaths k (pkA k)))
  have hv_feas : LinearProgramming.IsIneqPrimalFeasible (cutRMPMatrix err3Instance cuts tildeP)
      (cutRMPRhs err3Instance cuts) v := by
    refine (isIneqPrimalFeasible_cutRMP_iff err3Instance cuts v).mpr
      ⟨(isIneqPrimalFeasible_rmp_iff err3Instance v).mpr ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro k a
      have hlink_case : ∀ {k : Fin 3} (pk : err3Instance.FeasiblePath k) (hmem : pk ∈ tildeP k)
          (hf_zero : ∀ p : {p : err3Instance.FeasiblePath k // p ∈ tildeP k},
            p ≠ ⟨pk, hmem⟩ → v (.inr ⟨k, p⟩) = 0)
          (hv1 : v (.inr ⟨k, ⟨pk, hmem⟩⟩) = 1)
          (hnoC : err3ArcC1 ∉ pk.1.1.arrows ∧ err3ArcC2 ∉ pk.1.1.arrows),
          (∑ p : {p : err3Instance.FeasiblePath k // p ∈ tildeP k},
            if a ∈ p.1.1.1.arrows then v (.inr ⟨k, p⟩) else 0) ≤ v (.inl a) := by
        intro k pk hmem hf_zero hv1 hnoC
        rw [Fintype.sum_eq_single ⟨pk, hmem⟩ (fun p hp ↦ by simp [hf_zero p hp]), hv1]
        dsimp [v]
        by_cases hc : a = err3ArcC1 ∨ a = err3ArcC2
        · have ha : a ∉ pk.1.1.arrows := fun hm ↦ by rcases hc with rfl | rfl <;> tauto
          simp [ha, hc]
        · split_ifs <;> norm_num
      rcases hfin3 k with rfl | rfl | rfl
      · refine hlink_case err3P0A (Finset.mem_singleton_self _)
          (fun p hp ↦ False.elim (hp (Subsingleton.elim _ _))) rfl ⟨?_, ?_⟩ <;>
          exact hnotmem (by rw [hp0A_arr]; dsimp [err3ArcC1, err3ArcC2, err3ArcA]; decide)
      · refine hlink_case err3P1A (by simp [tildeP]) (fun p hp ↦ by
          have : p.1 ≠ err3P1A := fun h ↦ hp (Subtype.ext h); simp [v, this])
          (by simp [v]) ⟨?_, ?_⟩ <;>
          exact hnotmem (by rw [hp1A_arr]; dsimp [err3ArcC1, err3ArcC2, err3ArcA]; decide)
      · refine hlink_case err3P2A (by simp [tildeP]) (fun p hp ↦ by
          have : p.1 ≠ err3P2A := fun h ↦ hp (Subtype.ext h); simp [v, this])
          (by simp [v]) ⟨?_, ?_⟩ <;>
          exact hnotmem (by rw [hp2A_arr]; dsimp [err3ArcC1, err3ArcC2, err3ArcB]; decide)
    · intro k; rcases hfin3 k with rfl | rfl | rfl
      · rw [Fintype.sum_eq_single ⟨err3P0A, Finset.mem_singleton_self _⟩
          (fun p hp ↦ False.elim (hp (Subsingleton.elim _ _)))]
      · rw [Fintype.sum_eq_single ⟨err3P1A, by simp [tildeP]⟩ (fun p hp ↦ by
          have hne : p.1 ≠ err3P1A := fun h ↦ hp (Subtype.ext h); simp [v, hne])]; simp [v]
      · rw [Fintype.sum_eq_single ⟨err3P2A, by simp [tildeP]⟩ (fun p hp ↦ by
          have hne : p.1 ≠ err3P2A := fun h ↦ hp (Subtype.ext h); simp [v, hne])]; simp [v]
    · intro a; constructor <;> (dsimp [v]; split_ifs <;> norm_num)
    · rintro ⟨k, p⟩; rcases hfin3 k with rfl | rfl | rfl <;> (dsimp [v]; try split_ifs) <;> norm_num
    · intro _; rw [satisfiesPathCut_iff_satisfiesArcCut_toArcFlow, satisfiesArcCut_def]
      dsimp only [cuts]; rw [err3C_sum (fun ak ↦ (rmpZ err3Instance tildeP v) ak.1.2.2),
        err3C_sum (fun ak ↦ err3Instance.toArcFlow
          (extendRMPFlow err3Instance tildeP (rmpX err3Instance tildeP v)) ak.2 ak.1.2.2)]
      simp only [rmpZ_apply, show ∀ a : err3Instance.Arc, err3Instance.toArc a.2.2 = a from
        fun _ ↦ rfl]
      rw [hflow_arc 0 err3ArcA, hflow_arc 0 err3ArcC1, hflow_arc 0 err3ArcC2,
        hflow_arc 1 err3ArcA, hflow_arc 1 err3ArcB, hflow_arc 2 err3ArcB,
        hflow_arc 2 err3ArcC1]
      have hm0A : err3ArcA ∈ (pkA 0).1.1.arrows := by dsimp [pkA]; rw [hp0A_arr]; simp
      have hm1A : err3ArcA ∈ (pkA 1).1.1.arrows := by dsimp [pkA]; rw [hp1A_arr]; simp
      have hm2B : err3ArcB ∈ (pkA 2).1.1.arrows := by dsimp [pkA]; rw [hp2A_arr]; simp
      have hn0C1 : err3ArcC1 ∉ (pkA 0).1.1.arrows :=
        hnotmem (by dsimp [pkA]; rw [hp0A_arr]; dsimp [err3ArcC1, err3ArcA]; decide)
      have hn0C2 : err3ArcC2 ∉ (pkA 0).1.1.arrows :=
        hnotmem (by dsimp [pkA]; rw [hp0A_arr]; dsimp [err3ArcC2, err3ArcA]; decide)
      have hn1B : err3ArcB ∉ (pkA 1).1.1.arrows :=
        hnotmem (by dsimp [pkA]; rw [hp1A_arr]; dsimp [err3ArcB, err3ArcA]; decide)
      have hn2C1 : err3ArcC1 ∉ (pkA 2).1.1.arrows :=
        hnotmem (by dsimp [pkA]; rw [hp2A_arr]; dsimp [err3ArcC1, err3ArcB]; decide)
      simp [v, err3C, hAC1, hAC2, hBC1, hBC2, hm0A, hm1A, hm2B, hn0C1, hn0C2, hn1B, hn2C1]
  have hrc_eval : ∀ {k : Fin 3} (p : err3Instance.FeasiblePath k),
      cutReducedCost err3Instance cuts γ ρ φ k p =
        (p.1.1.arrows.map (fun a ↦
          γ k a + if (a, k) ∈ err3C.pairs then (1 : ℝ) else 0)).sum - ρ k := fun p ↦ by
    rw [cutReducedCost_def, hpath0, zero_add, sum_toFinset_eq_map_sum _ p.1.2.nodup_arrows]
    simp [cuts, φ]
  have hzero_arc : ∀ (k : Fin 3) (u v : Fin 13) {h : err3Instance.graph.AdjHom u v},
      u ≠ 3 → u ≠ 4 → u ≠ 5 → u ≠ 8 →
      γ k ⟨u, v, h⟩ + (if ((⟨u, v, h⟩ : err3Instance.Arc), k) ∈ err3C.pairs then (1 : ℝ) else 0) =
        0 := by
    intro k u v h h3 h4 h5 h8
    have hA : (⟨u, v, h⟩ : err3Instance.Arc) ≠ err3ArcA := fun he ↦ h3 (congrArg Sigma.fst he)
    have hB : (⟨u, v, h⟩ : err3Instance.Arc) ≠ err3ArcB := fun he ↦ h4 (congrArg Sigma.fst he)
    have hC1 : (⟨u, v, h⟩ : err3Instance.Arc) ≠ err3ArcC1 := fun he ↦ h5 (congrArg Sigma.fst he)
    have hC2 : (⟨u, v, h⟩ : err3Instance.Arc) ≠ err3ArcC2 := fun he ↦ h8 (congrArg Sigma.fst he)
    simp [γ, err3C, hA, hB, hC1, hC2]
  have hrc_p0A : cutReducedCost err3Instance cuts γ ρ φ 0 err3P0A = 0 := by
    rw [hrc_eval, hp0A_arr, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      hzero_arc 0 0 3 (by decide) (by decide) (by decide) (by decide),
      hzero_arc 0 6 12 (by decide) (by decide) (by decide) (by decide)]
    simp [γ, err3C, ρ]; norm_num
  have hrc_p0B : cutReducedCost err3Instance cuts γ ρ φ 0 err3P0B = 1 / 2 := by
    rw [hrc_eval, hp0B_arr, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_nil, hzero_arc 0 0 5 (by decide) (by decide) (by decide) (by decide),
      hzero_arc 0 9 12 (by decide) (by decide) (by decide) (by decide)]
    simp [γ, err3C, ρ, hAC1.symm, hAC2.symm]; norm_num
  have hrc_p1A : cutReducedCost err3Instance cuts γ ρ φ 1 err3P1A = 0 := by
    rw [hrc_eval, hp1A_arr, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      hzero_arc 1 1 3 (by decide) (by decide) (by decide) (by decide),
      hzero_arc 1 6 10 (by decide) (by decide) (by decide) (by decide)]
    simp [γ, err3C, ρ]
  have hrc_p1B : cutReducedCost err3Instance cuts γ ρ φ 1 err3P1B = 0 := by
    rw [hrc_eval, hp1B_arr, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      hzero_arc 1 1 4 (by decide) (by decide) (by decide) (by decide),
      hzero_arc 1 7 10 (by decide) (by decide) (by decide) (by decide)]
    simp [γ, err3C, ρ]
  have hrc_p2A : cutReducedCost err3Instance cuts γ ρ φ 2 err3P2A = 0 := by
    rw [hrc_eval, hp2A_arr, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
      hzero_arc 2 2 4 (by decide) (by decide) (by decide) (by decide),
      hzero_arc 2 7 11 (by decide) (by decide) (by decide) (by decide)]
    simp [γ, err3C, ρ]
  have hrc_p2B : cutReducedCost err3Instance cuts γ ρ φ 2 err3P2B = 0 := by
    rw [hrc_eval, hp2B_arr, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
      List.map_nil, hzero_arc 2 2 5 (by decide) (by decide) (by decide) (by decide),
      hzero_arc 2 9 11 (by decide) (by decide) (by decide) (by decide)]
    simp [γ, err3C, ρ, hBC2.symm, hC1C2.symm]
  have hrc_all : ∀ (k : Fin 3) (q : err3Instance.FeasiblePath k),
      0 ≤ cutReducedCost err3Instance cuts γ ρ φ k q := fun k q ↦ by
    rcases hfin3 k with rfl | rfl | rfl
    · rcases err3_path0_cases q with rfl | rfl <;> [rw [hrc_p0A]; (rw [hrc_p0B]; norm_num)]
    · rcases err3_path1_cases q with rfl | rfl <;> [rw [hrc_p1A]; rw [hrc_p1B]]
    · rcases err3_path2_cases q with rfl | rfl <;> [rw [hrc_p2A]; rw [hrc_p2B]]
  let y := Sum.elim (Sum.elim (fun ka : Fin 3 × err3Instance.Arc ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) φ
  have hy_feas : LinearProgramming.IsIneqDualFeasible
      (cutRMPMatrix err3Instance cuts tildeP) (rmpCost err3Instance tildeP) y := by
    refine (isIneqDualFeasible_cutRMP_iff err3Instance cuts γ ρ θ φ).mpr
      ⟨?_, fun k q _ ↦ hrc_all k q, fun k a ↦ by dsimp [γ]; split_ifs <;> norm_num,
        fun k ↦ by rcases hfin3 k with rfl | rfl | rfl <;> norm_num [ρ],
        fun a ↦ by dsimp [θ]; split_ifs <;> norm_num, fun _ ↦ zero_le_one⟩
    intro a; simp only [Fintype.sum_unique, Fin.sum_univ_three, cuts]
    rw [Finset.card_filter, Nat.cast_sum, err3C_sum]
    have hFA : err3Instance.activationCost err3ArcA.2.2 = 1 := by simp [err3Instance, err3ArcA]
    have hFB : err3Instance.activationCost err3ArcB.2.2 = 1 := by simp [err3Instance, err3ArcB]
    have hFC1 : err3Instance.activationCost err3ArcC1.2.2 = 2 := by simp [err3Instance, err3ArcC1]
    have hFC2 : err3Instance.activationCost err3ArcC2.2.2 = 1 := by simp [err3Instance, err3ArcC2]
    by_cases ha : a = err3ArcA
    · subst ha; rw [hFA]; simp [γ, θ, φ, hAB.symm, hAC1.symm, hAC2.symm]; norm_num
    · by_cases hb : a = err3ArcB
      · subst hb; rw [hFB]; simp [γ, θ, φ, hAB, hAB.symm, hBC1.symm, hBC2.symm]
      · by_cases hc1 : a = err3ArcC1
        · subst hc1; rw [hFC1]; simp [γ, θ, φ, hAC1, hAC1.symm, hBC1, hBC1.symm, hC1C2.symm]
          norm_num
        · by_cases hc2 : a = err3ArcC2
          · subst hc2; rw [hFC2]
            simp [γ, θ, φ, hAC2, hAC2.symm, hBC2, hBC2.symm, hC1C2]
          · simp only [γ, θ, ha, hb, Ne.symm ha, Ne.symm hb, Ne.symm hc1, Ne.symm hc2,
              and_false, ↓reduceIte, add_zero, sub_zero, zero_add]
            dsimp [err3Instance]; split_ifs <;> norm_num
  have hgap : rmpCost err3Instance tildeP ⬝ᵥ v = cutRMPRhs err3Instance cuts ⬝ᵥ y := by
    have hθ_sum : (∑ a : err3Instance.Arc, θ a) = 5 / 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({err3ArcA, err3ArcB} :
            Finset err3Instance.Arc)) (fun a _ hm ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm; simp [θ, hm.1, hm.2]),
        Finset.sum_insert (by simp [hAB]), Finset.sum_singleton]
      simp [θ, hAB.symm]; norm_num
    have hdual_val : cutRMPRhs err3Instance cuts ⬝ᵥ y = 2 := by
      dsimp [y]; rw [cutRMPRhs_dotProduct, Fin.sum_univ_three, hθ_sum]
      simp [ρ, φ, cuts, err3C]; norm_num
    have hprimal_val : rmpCost err3Instance tildeP ⬝ᵥ v = 2 := by
      rw [rmpCost_dotProduct_eq_pathObj, err3Instance.pathObj_def]
      have hflow0 : ∑ k : Fin 3, ∑ q ∈ err3Instance.feasiblePaths k,
          err3Instance.pathFlowCost k q * extendRMPFlow err3Instance tildeP
            (rmpX err3Instance tildeP v) k q = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hpath0 _ q]
      rw [hflow0, add_zero, err3_activation_cost_sum]
      simp [v, err3Instance.toArc_def, hAC1, hAC2, hBC1, hBC2]; norm_num
    rw [hprimal_val, hdual_val]
  have hv_opt : LinearProgramming.IsIneqPrimalOptimal (cutRMPMatrix err3Instance cuts tildeP)
      (cutRMPRhs err3Instance cuts) (rmpCost err3Instance tildeP) v :=
    (LinearProgramming.isIneqPrimalOptimal_iff).mpr
      ⟨hv_feas, fun _ hv' ↦ hgap.trans_le (LinearProgramming.ineq_weak_duality hv' hy_feas)⟩
  have hy_opt : LinearProgramming.IsIneqDualOptimal (cutRMPMatrix err3Instance cuts tildeP)
      (cutRMPRhs err3Instance cuts) (rmpCost err3Instance tildeP) y :=
    (LinearProgramming.isIneqDualOptimal_iff).mpr
      ⟨hy_feas, fun _ hy' ↦ (LinearProgramming.ineq_weak_duality hv_feas hy').trans_eq hgap⟩
  have hγ0B : ∀ a ∈ err3P0B.1.1.arrows, γ 0 a = 0 := fun a ha ↦ by
    by_cases hA : a = err3ArcA
    · subst hA
      have ha1 := hp0B_arr ▸ List.mem_map_of_mem (f := Sigma.fst) ha
      dsimp [err3ArcA, err3ArcC1, err3ArcC2] at ha1
      exact False.elim (absurd ha1 (by decide))
    · simp [γ, hA]
  have h944 : paperLine944SingleCutReducedCost err3Instance γ ρ err3C (φ ()) 0 err3P0B =
      -(1 / 2) := by
    have hex : ∃ a ∈ err3P0B.1.1.arrows, (a, (0 : Fin 3)) ∈ err3C.pairs :=
      ⟨err3ArcC1, by rw [hp0B_arr]; simp, by simp [err3C]⟩
    have hsum0 : (err3P0B.1.1.arrows.map (γ 0)).sum = 0 :=
      List.sum_eq_zero fun x hx ↦ by
        rw [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hγ0B a ha
    rw [paperLine944SingleCutReducedCost_eq_sum_map _ _ _ _ _ _ _ hex, hpath0, hsum0]
    simp [φ, ρ]; norm_num
  refine ⟨err3Instance, inferInstance, tildeP, err3C, v, γ, ρ, θ, φ, 0, err3P0B,
    fun k ↦ by rcases hfin3 k with rfl | rfl | rfl <;> decide,
    fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, ?_,
    err3C_valid_ilp, hv_opt, hy_opt, rfl, rfl, hγ0B, hrc_all, hrc_p0B, h944⟩
  · intro k; rcases hfin3 k with rfl | rfl | rfl
    · exact ⟨err3P0A, err3Instance.mem_feasiblePaths 0 err3P0A⟩
    · exact ⟨err3P1A, err3Instance.mem_feasiblePaths 1 err3P1A⟩
    · exact ⟨err3P2A, err3Instance.mem_feasiblePaths 2 err3P2A⟩

end Erratum3

end Papers.arxiv_2107_01101

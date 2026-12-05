module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Yu. Uteshev and Elizaveta A. Semenova,
   "Length of a Full Steiner Tree as a Function of Terminal Coordinates", arXiv:2102.03303 (v1),
   https://arxiv.org/abs/2102.03303 (2021). Original paper copyright (c) 2021 Alexei Yu. Uteshev
   and Elizaveta A. Semenova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_03303.WeberGeometry
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import PaperLib.Geometry.Euclidean.CircleProjection

/-!
# Weber Network Force Equilibrium, Theorem `ThWeberC`, `\label{GFTn}`, and Pick Reduction

Formalizes the variational force-equilibrium theory of Section 5 of Uteshev and Semenova
(`arXiv:2102.03303v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
Fréchet-gradient stationarity (`facility_equilibrium_of_isLocalMin`), optimality-to-equilibrium
bridges (`IsEquilibriumWeberNetwork.of_isLocalMin_facilities`,
`IsEquilibriumWeberNetwork.of_isGlobalMin_facilities`), Theorem `ThWeberC` (`\label{Wcost}`,
`\label{WcostSum}`), weighted affine invariance and positivizing rotation, $n$-terminal unifacility
(`\label{GFTn}`), and Pick cherry reduction (`pick_cherry_reduction`).
-/

public section

namespace Papers.arxiv_2102_03303

open scoped EuclideanGeometry RealInnerProductSpace
open EuclideanGeometry

/-! ### Force Equilibrium, Theorem `ThWeberC`, `\label{GFTn}`, and Pick Reduction -/

/-- Unit direction vector from `pos u` toward `pos v`. -/
noncomputable def weberUnitDir {V : Type*} (pos : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    EuclideanSpace ℝ (Fin 2) := (1 / ‖pos v - pos u‖) • (pos v - pos u)

theorem weberUnitDir_def {V : Type*} (pos : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    weberUnitDir pos u v = (1 / ‖pos v - pos u‖) • (pos v - pos u) := by rfl

theorem weberUnitDir_symm {V : Type*} (pos : V → EuclideanSpace ℝ (Fin 2)) (u v : V) :
    weberUnitDir pos v u = -weberUnitDir pos u v := by
  rw [weberUnitDir_def, weberUnitDir_def, norm_sub_rev (pos u) (pos v),
    show pos u - pos v = -(pos v - pos u) by abel, smul_neg]

theorem norm_weberUnitDir {V : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)} {u v : V}
    (h : pos u ≠ pos v) : ‖weberUnitDir pos u v‖ = 1 := by
  have hpos : 0 < ‖pos v - pos u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)
  rw [weberUnitDir_def, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos),
    one_div_mul_cancel hpos.ne']

/-- Weighted Euclidean edge-length cost of a finite graph network `(T, w, pos)`. -/
noncomputable def networkCost {V : Type*} [Fintype V] (T : SimpleGraph V) (w : Sym2 V → ℝ)
    (pos : V → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let _ := Fintype.ofFinite T.edgeSet
  ∑ e ∈ T.edgeFinset,
    w e * Sym2.lift ⟨fun u v ↦ dist (pos u) (pos v), fun u v ↦ dist_comm (pos u) (pos v)⟩ e

theorem networkCost_def {V : Type*} [Fintype V] (T : SimpleGraph V) [Fintype T.edgeSet]
    (w : Sym2 V → ℝ) (pos : V → EuclideanSpace ℝ (Fin 2)) :
    networkCost T w pos = ∑ e ∈ T.edgeFinset,
      w e * Sym2.lift ⟨fun u v ↦ dist (pos u) (pos v),
          fun u v ↦ dist_comm (pos u) (pos v)⟩ e := by
  rw [networkCost]; exact Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun _ _ ↦ rfl

theorem networkCost_nonneg {V : Type*} [Fintype V] {T : SimpleGraph V} {w : Sym2 V → ℝ}
    {pos : V → EuclideanSpace ℝ (Fin 2)} (hw : ∀ e ∈ T.edgeSet, 0 ≤ w e) :
    0 ≤ networkCost T w pos := by
  classical
  rw [networkCost_def]; refine Finset.sum_nonneg fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    dsimp only [Sym2.lift_mk]
    exact mul_nonneg (hw _ (T.mem_edgeFinset.mp he)) dist_nonneg

private lemma networkCost_update_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (u : V) [Fintype (T.neighborSet u)]
    (w : Sym2 V → ℝ) (pos : V → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    networkCost T w (Function.update pos u x) =
      (∑ v ∈ T.neighborFinset u, w s(u, v) * dist x (pos v)) +
        let _ := Classical.decRel T.Adj
        ∑ e ∈ T.edgeFinset \ T.incidenceFinset u,
          w e * Sym2.lift ⟨fun a b ↦ dist (pos a) (pos b),
            fun a b ↦ dist_comm (pos a) (pos b)⟩ e := by
  classical
  rw [networkCost_def, add_comm, ← Finset.sum_sdiff (T.incidenceFinset_subset u)]
  congr 1
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.mem_sdiff, T.mem_incidenceFinset, T.mem_edgeFinset] at he
    have hnot : u ∉ e := fun hu ↦ he.2 ⟨he.1, hu⟩
    induction e using Sym2.ind with | _ a b =>
      have ha : a ≠ u := fun h ↦ hnot (by rw [← h]; exact Sym2.mem_mk_left a b)
      have hb : b ≠ u := fun h ↦ hnot (by rw [← h]; exact Sym2.mem_mk_right a b)
      simp [Function.update_of_ne ha, Function.update_of_ne hb]
  · refine (Finset.sum_bij (fun v _ ↦ s(u, v))
      (fun v hv ↦ T.mem_incidenceFinset.mpr
        (T.mem_incidence_iff_neighbor.mpr ((T.mem_neighborFinset u v).mp hv)))
      (fun v₁ hv₁ v₂ _ h ↦ (Sym2.eq_iff.mp h).elim And.right
        fun ⟨_, hv1⟩ ↦ (((T.mem_neighborFinset u v₁).mp hv₁).ne' hv1).elim)
      (fun e he ↦ by
        rw [T.mem_incidenceFinset] at he; induction e using Sym2.ind with | _ a b =>
          rcases he with ⟨hadj, hmem⟩; rcases Sym2.mem_iff.mp hmem with rfl | rfl
          · exact ⟨b, (T.mem_neighborFinset u b).mpr hadj, rfl⟩
          · exact ⟨a, (T.mem_neighborFinset u a).mpr hadj.symm, Sym2.eq_swap⟩)
      (fun v hv ↦ by
        have hne := ((T.mem_neighborFinset u v).mp hv).ne'
        simp [Function.update_self, Function.update_of_ne hne])).symm

/-- Fréchet derivative of `x ↦ networkCost T w (Function.update pos u x)` at `pos u`. -/
theorem hasFDerivAt_networkCost_update {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : Sym2 V → ℝ) (pos : V → EuclideanSpace ℝ (Fin 2))
    (u : V) [Fintype (T.neighborSet u)] (hne : ∀ v ∈ T.neighborFinset u, pos u ≠ pos v) :
    HasFDerivAt (fun x ↦ networkCost T w (Function.update pos u x))
      (innerSL ℝ (-∑ v ∈ T.neighborFinset u, w s(u, v) • weberUnitDir pos u v)) (pos u) := by
  rw [funext (networkCost_update_eq T u w pos)]
  have hsum := HasFDerivAt.fun_sum fun v hv ↦
    (EuclideanGeometry.hasFDerivAt_dist_left (hne v hv)).const_mul (w s(u, v))
  convert hsum.add_const _ using 1; ext y
  simp only [sum_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, sum_inner,
    real_inner_smul_left, inner_neg_left, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [weberUnitDir_def, norm_sub_rev (pos u) (pos v),
    show pos u - pos v = -(pos v - pos u) by abel, inner_neg_left, real_inner_smul_left]; ring

/-- Local minimization at facility `s` implies zero-gradient force equilibrium. -/
theorem facility_equilibrium_of_isLocalMin {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : SimpleGraph (Fin n ⊕ ι)) (w : Sym2 (Fin n ⊕ ι) → ℝ)
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) (s : ι)
    [Fintype (T.neighborSet (Sum.inr s))]
    (hmin : IsLocalMin (fun x ↦ networkCost T w (Function.update pos (Sum.inr s) x))
      (pos (Sum.inr s)))
    (hne : ∀ v ∈ T.neighborFinset (Sum.inr s), pos (Sum.inr s) ≠ pos v) :
    ∑ v ∈ T.neighborFinset (Sum.inr s),
      w s(Sum.inr s, v) • weberUnitDir pos (Sum.inr s) v = 0 := by
  have hzero := hmin.hasFDerivAt_eq_zero (hasFDerivAt_networkCost_update T w pos (Sum.inr s) hne)
  set F := ∑ v ∈ T.neighborFinset (Sum.inr s), w s(Sum.inr s, v) • weberUnitDir pos (Sum.inr s) v
  simpa [innerSL_apply_apply, inner_neg_left] using
    congr_arg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ f F) hzero

/-- Equilibrium Weber network predicate (terminal degree 1, positive weights, distinct adjacent
vertices, facility force balance). -/
def IsEquilibriumWeberNetwork {n : ℕ} {ι : Type*} [Fintype ι]
    (T : SimpleGraph (Fin n ⊕ ι)) (w : Sym2 (Fin n ⊕ ι) → ℝ)
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ j : Fin n, ∃! v, T.Adj (Sum.inl j) v) ∧ (∀ ⦃u v⦄, T.Adj u v → 0 < w s(u, v)) ∧
  (∀ ⦃u v⦄, T.Adj u v → pos u ≠ pos v) ∧ (∀ s : ι,
    let _ := Fintype.ofFinite (T.neighborSet (Sum.inr s))
    ∑ v ∈ T.neighborFinset (Sum.inr s), w s(Sum.inr s, v) • weberUnitDir pos (Sum.inr s) v = 0)

theorem isEquilibriumWeberNetwork_def {n : ℕ} {ι : Type*} [Fintype ι]
    (T : SimpleGraph (Fin n ⊕ ι)) (w : Sym2 (Fin n ⊕ ι) → ℝ)
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) :
    IsEquilibriumWeberNetwork T w pos ↔
      (∀ j : Fin n, ∃! v, T.Adj (Sum.inl j) v) ∧ (∀ ⦃u v⦄, T.Adj u v → 0 < w s(u, v)) ∧
      (∀ ⦃u v⦄, T.Adj u v → pos u ≠ pos v) ∧ (∀ s : ι,
        let _ := Fintype.ofFinite (T.neighborSet (Sum.inr s))
        ∑ v ∈ T.neighborFinset (Sum.inr s),
          w s(Sum.inr s, v) • weberUnitDir pos (Sum.inr s) v = 0) := Iff.rfl

@[simp, grind =]
theorem isEquilibriumWeberNetwork_iff {n : ℕ} {ι : Type*} [Fintype ι]
    (T : SimpleGraph (Fin n ⊕ ι)) (w : Sym2 (Fin n ⊕ ι) → ℝ)
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) :
    IsEquilibriumWeberNetwork T w pos ↔
      (∀ j : Fin n, ∃! v, T.Adj (Sum.inl j) v) ∧ (∀ ⦃u v⦄, T.Adj u v → 0 < w s(u, v)) ∧
      (∀ ⦃u v⦄, T.Adj u v → pos u ≠ pos v) ∧ (∀ s : ι,
        let _ := Fintype.ofFinite (T.neighborSet (Sum.inr s))
        ∑ v ∈ T.neighborFinset (Sum.inr s),
          w s(Sum.inr s, v) • weberUnitDir pos (Sum.inr s) v = 0) := Iff.rfl

theorem isEquilibriumWeberNetwork_iff_degree {n : ℕ} {ι : Type*} [Fintype ι]
    (T : SimpleGraph (Fin n ⊕ ι)) [∀ u, Fintype (T.neighborSet u)]
    (w : Sym2 (Fin n ⊕ ι) → ℝ) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)) :
    IsEquilibriumWeberNetwork T w pos ↔
      (∀ j : Fin n, T.degree (Sum.inl j) = 1) ∧ (∀ ⦃u v⦄, T.Adj u v → 0 < w s(u, v)) ∧
      (∀ ⦃u v⦄, T.Adj u v → pos u ≠ pos v) ∧ (∀ s : ι,
        ∑ v ∈ T.neighborFinset (Sum.inr s),
          w s(Sum.inr s, v) • weberUnitDir pos (Sum.inr s) v = 0) := by
  simp only [isEquilibriumWeberNetwork_iff, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun s ↦ ?_
  rw [show @SimpleGraph.neighborFinset _ T (Sum.inr s) (Fintype.ofFinite _) =
    T.neighborFinset (Sum.inr s) from Finset.ext fun _ ↦ by simp]

/-- Coordinatewise local optimality of every facility position implies `IsEquilibriumWeberNetwork`
(Theorem `ThWeberC` hypothesis bridge). -/
theorem IsEquilibriumWeberNetwork.of_isLocalMin_facilities {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] (T : SimpleGraph (Fin n ⊕ ι)) (w : Sym2 (Fin n ⊕ ι) → ℝ)
    (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2))
    (hterm : ∀ j : Fin n, ∃! v, T.Adj (Sum.inl j) v)
    (hw : ∀ ⦃u v⦄, T.Adj u v → 0 < w s(u, v))
    (hne : ∀ ⦃u v⦄, T.Adj u v → pos u ≠ pos v)
    (hmin : ∀ s : ι,
      IsLocalMin (fun x ↦ networkCost T w (Function.update pos (Sum.inr s) x)) (pos (Sum.inr s))) :
    IsEquilibriumWeberNetwork T w pos := by
  classical
  refine (isEquilibriumWeberNetwork_iff_degree T w pos).mpr
    ⟨fun j ↦ SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr (hterm j),
      hw, hne, fun s ↦ facility_equilibrium_of_isLocalMin T w pos s (hmin s) fun v hv ↦ ?_⟩
  exact hne ((T.mem_neighborFinset _ _).mp hv)

/-- Global optimality of facility positions `W : ι → EuclideanSpace ℝ (Fin 2)` for fixed terminals
`P : Fin n → EuclideanSpace ℝ (Fin 2)` implies `IsEquilibriumWeberNetwork`. -/
theorem IsEquilibriumWeberNetwork.of_isGlobalMin_facilities {n : ℕ} {ι : Type*} [Fintype ι]
    (T : SimpleGraph (Fin n ⊕ ι)) (w : Sym2 (Fin n ⊕ ι) → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (W : ι → EuclideanSpace ℝ (Fin 2))
    (hterm : ∀ j : Fin n, ∃! v, T.Adj (Sum.inl j) v)
    (hw : ∀ ⦃u v⦄, T.Adj u v → 0 < w s(u, v))
    (hne : ∀ ⦃u v⦄, T.Adj u v → Sum.elim P W u ≠ Sum.elim P W v)
    (hmin : ∀ W' : ι → EuclideanSpace ℝ (Fin 2),
      networkCost T w (Sum.elim P W) ≤ networkCost T w (Sum.elim P W')) :
    IsEquilibriumWeberNetwork T w (Sum.elim P W) := by
  classical
  refine IsEquilibriumWeberNetwork.of_isLocalMin_facilities T w (Sum.elim P W) hterm hw hne
    fun s ↦ Filter.Eventually.of_forall fun x ↦ ?_
  dsimp only
  rw [Function.update_eq_self, show Function.update (Sum.elim P W) (Sum.inr s) x =
      Sum.elim P (Function.update W s x) by ext u; rcases u with k | r <;> simp]
  exact hmin _

/-- Weight of the unique edge incident to terminal `j`. -/
noncomputable def terminalWeight {n : ℕ} {ι : Type*} [Fintype ι]
    (T : SimpleGraph (Fin n ⊕ ι)) (w : Sym2 (Fin n ⊕ ι) → ℝ) (j : Fin n) : ℝ :=
  let _ := Fintype.ofFinite (T.neighborSet (Sum.inl j))
  ∑ v ∈ T.neighborFinset (Sum.inl j), w s(Sum.inl j, v)

theorem terminalWeight_def {n : ℕ} {ι : Type*} [Fintype ι]
    (T : SimpleGraph (Fin n ⊕ ι)) (w : Sym2 (Fin n ⊕ ι) → ℝ) (j : Fin n)
    [Fintype (T.neighborSet (Sum.inl j))] :
    terminalWeight T w j = ∑ v ∈ T.neighborFinset (Sum.inl j), w s(Sum.inl j, v) := by
  rw [terminalWeight]; exact Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun _ _ ↦ rfl

/-- Unit outward direction of terminal `j` from its unique neighbor. -/
noncomputable def weberTermDir {n : ℕ} {ι : Type*} [Fintype ι]
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2))
    (j : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  let _ := Fintype.ofFinite (T.neighborSet (Sum.inl j))
  ∑ v ∈ T.neighborFinset (Sum.inl j), weberUnitDir pos v (Sum.inl j)

theorem weberTermDir_def {n : ℕ} {ι : Type*} [Fintype ι]
    (T : SimpleGraph (Fin n ⊕ ι)) (pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2))
    (j : Fin n) [Fintype (T.neighborSet (Sum.inl j))] :
    weberTermDir T pos j = ∑ v ∈ T.neighborFinset (Sum.inl j),
        weberUnitDir pos v (Sum.inl j) := by
  rw [weberTermDir]; exact Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun _ _ ↦ rfl

private lemma neighborFinset_eq_singleton_of_existsUnique {V : Type*}
    {T : SimpleGraph V} {u : V} [Fintype (T.neighborSet u)] (hdeg : ∃! v, T.Adj u v) :
    ∃ v, T.Adj u v ∧ T.neighborFinset u = {v} := by
  obtain ⟨v, huv, huniq⟩ := hdeg
  exact ⟨v, huv, Finset.ext fun w ↦ by
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨huniq w, fun hw ↦ hw ▸ huv⟩⟩

private lemma sum_neighborFinset_eq_sum_edgeFinset {V M : Type*} [Fintype V]
    [AddCommMonoid M] (T : SimpleGraph V) [Fintype T.edgeSet] [∀ u, Fintype (T.neighborSet u)]
    (f : V → V → M) :
    (∑ u : V, ∑ v ∈ T.neighborFinset u, f u v) =
      ∑ e ∈ T.edgeFinset, Sym2.lift ⟨fun u v ↦ f u v + f v u, fun _ _ ↦ add_comm _ _⟩ e := by
  classical
  set S : Finset (V × V) := Finset.univ.filter (fun p : V × V ↦ T.Adj p.1 p.2)
  have h1 : (∑ u : V, ∑ v ∈ T.neighborFinset u, f u v) = ∑ p ∈ S, f p.1 p.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
  have hmap : ∀ p ∈ S, s(p.1, p.2) ∈ T.edgeFinset := fun p hp ↦
    T.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V ↦ s(p.1, p.2)) hmap]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
    have huv := T.mem_edgeFinset.mp he
    have hfib : S.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext p; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
      exact ⟨fun ⟨_, h⟩ ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp,
        fun h ↦ by rcases h with rfl | rfl <;> [exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩;
          exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩]⟩
    rw [hfib, Finset.sum_pair (fun h ↦ huv.ne (congr_arg Prod.fst h))]; rfl

private lemma planarToComplex_sub_mul_conj_weberUnitDir {V : Type*}
    {pos : V → EuclideanSpace ℝ (Fin 2)} {u v : V} (hne : pos u ≠ pos v) :
    (planarToComplex (pos v) - planarToComplex (pos u)) *
        starRingEnd ℂ (planarToComplex (weberUnitDir pos u v)) = (dist (pos u) (pos v) : ℂ) := by
  have hd_pos : 0 < ‖pos v - pos u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hvec : pos v - pos u = ‖pos v - pos u‖ • weberUnitDir pos u v := by
    rw [weberUnitDir_def, smul_smul, mul_one_div_cancel hd_pos.ne', one_smul]
  have hconj : planarToComplex (weberUnitDir pos u v) *
      starRingEnd ℂ (planarToComplex (weberUnitDir pos u v)) = 1 := by
    simpa [norm_planarToComplex, norm_weberUnitDir hne] using
      Complex.mul_conj' (planarToComplex (weberUnitDir pos u v))
  rw [← map_sub, hvec, map_smul, Complex.real_smul, mul_assoc, hconj, mul_one, dist_comm,
    dist_eq_norm]

private lemma toCircle_coe_eq_cos_add_I_sin (θ : ℝ) :
    (((θ : Real.Angle).toCircle : Circle) : ℂ) = Real.cos θ + Complex.I * Real.sin θ := by
  rw [Real.Angle.toCircle_coe, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]; ring

section Equilibrium

variable {n : ℕ} {ι : Type*} [Fintype ι] {T : SimpleGraph (Fin n ⊕ ι)}
  {w : Sym2 (Fin n ⊕ ι) → ℝ} {pos : (Fin n ⊕ ι) → EuclideanSpace ℝ (Fin 2)}

theorem IsEquilibriumWeberNetwork.terminalWeight_pos
    (h : IsEquilibriumWeberNetwork T w pos) (j : Fin n) : 0 < terminalWeight T w j := by
  classical
  obtain ⟨v, huv, hsing⟩ := neighborFinset_eq_singleton_of_existsUnique (h.1 j)
  rw [terminalWeight_def, hsing, Finset.sum_singleton]; exact h.2.1 huv

theorem IsEquilibriumWeberNetwork.norm_weberTermDir
    (h : IsEquilibriumWeberNetwork T w pos) (j : Fin n) : ‖weberTermDir T pos j‖ = 1 := by
  classical
  obtain ⟨v, huv, hsing⟩ := neighborFinset_eq_singleton_of_existsUnique (h.1 j)
  rw [weberTermDir_def, hsing, Finset.sum_singleton]; exact norm_weberUnitDir (h.2.2.1 huv.symm)

private lemma equilibrium_complex_identities (h : IsEquilibriumWeberNetwork T w pos)
    {ref : EuclideanSpace ℝ (Fin 2)} (href : ‖ref‖ = 1) :
    (∑ j : Fin n, (terminalWeight T w j : ℂ) *
        ((clockwiseAngle ref (weberTermDir T pos j)).toCircle : ℂ)) = 0 ∧
      (networkCost T w pos : ℂ) * planarToComplex ref =
        ∑ j : Fin n, (terminalWeight T w j : ℂ) * planarToComplex (pos (Sum.inl j)) *
          ((clockwiseAngle ref (weberTermDir T pos j)).toCircle : ℂ) := by
  classical
  set r : ℂ := planarToComplex ref
  set z : (Fin n ⊕ ι) → ℂ := fun u ↦ planarToComplex (pos u)
  set E : (Fin n ⊕ ι) → (Fin n ⊕ ι) → ℂ :=
    fun u v ↦ r * starRingEnd ℂ (planarToComplex (weberUnitDir pos u v))
  have hEsym : ∀ u v, E v u = -E u v := fun u v ↦ by
    dsimp only [E]; rw [weberUnitDir_symm]; simp only [map_neg, mul_neg]
  have hskew : ∀ g : (Fin n ⊕ ι) → (Fin n ⊕ ι) → ℂ, (∀ u v, g v u = -g u v) →
      (∑ u : Fin n ⊕ ι, ∑ v ∈ T.neighborFinset u, g u v) = 0 := fun g hg ↦ by
    rw [sum_neighborFinset_eq_sum_edgeFinset]; refine Finset.sum_eq_zero fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v => simp [hg u v]
  have hnode_fac : ∀ s : ι,
      ∑ v ∈ T.neighborFinset (Sum.inr s), (w s(Sum.inr s, v) : ℂ) * E (Sum.inr s) v = 0 := by
    intro s; have hsum_eq : (∑ v ∈ T.neighborFinset (Sum.inr s),
        (w s(Sum.inr s, v) : ℂ) * E (Sum.inr s) v) =
        r * starRingEnd ℂ (planarToComplex (∑ v ∈ T.neighborFinset (Sum.inr s),
          w s(Sum.inr s, v) • weberUnitDir pos (Sum.inr s) v)) := by
      rw [map_sum, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]; dsimp only [E]; ring
    rw [hsum_eq, ((isEquilibriumWeberNetwork_iff_degree T w pos).mp h).2.2.2 s, map_zero,
      map_zero, mul_zero]
  have hnode_term : ∀ j : Fin n,
      ∑ v ∈ T.neighborFinset (Sum.inl j), (w s(Sum.inl j, v) : ℂ) * E (Sum.inl j) v =
        -(terminalWeight T w j : ℂ) *
          ((clockwiseAngle ref (weberTermDir T pos j)).toCircle : ℂ) := by
    intro j; obtain ⟨v, _, hsing⟩ := neighborFinset_eq_singleton_of_existsUnique (h.1 j)
    have hdir : weberTermDir T pos j = weberUnitDir pos v (Sum.inl j) := by
      rw [weberTermDir_def, hsing, Finset.sum_singleton]
    have hwt : terminalWeight T w j = w s(Sum.inl j, v) := by
      rw [terminalWeight_def, hsing, Finset.sum_singleton]
    rw [hsing, Finset.sum_singleton, hwt, toCircle_clockwiseAngle href (h.norm_weberTermDir j),
      hdir, hEsym v (Sum.inl j)]; dsimp only [E, r]; ring
  have hsum_zero := hskew (fun u v ↦ (w s(u, v) : ℂ) * E u v) fun u v ↦ by
    rw [Sym2.eq_swap, hEsym u v]; ring
  have hw_sum : (∑ j : Fin n, (terminalWeight T w j : ℂ) *
      ((clockwiseAngle ref (weberTermDir T pos j)).toCircle : ℂ)) = 0 := by
    rw [Fintype.sum_sum_type] at hsum_zero
    simp_rw [hnode_fac, Finset.sum_const_zero, add_zero, hnode_term] at hsum_zero
    exact neg_eq_zero.mp (by simpa [Finset.sum_neg_distrib, neg_mul] using hsum_zero)
  have hdiv_symm := hskew (fun u v ↦ (w s(u, v) : ℂ) * z v * E u v +
      (w s(u, v) : ℂ) * z u * E u v) fun u v ↦ by rw [Sym2.eq_swap, hEsym u v]; ring
  have hcost_double : (∑ u : Fin n ⊕ ι, ∑ v ∈ T.neighborFinset u,
      (w s(u, v) : ℂ) * (z v - z u) * E u v) = 2 * (networkCost T w pos : ℂ) * r := by
    rw [sum_neighborFinset_eq_sum_edgeFinset, networkCost_def]
    push_cast; rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      have huv := T.mem_edgeFinset.mp he
      have h1 := planarToComplex_sub_mul_conj_weberUnitDir (h.2.2.1 huv)
      have h2 := planarToComplex_sub_mul_conj_weberUnitDir (h.2.2.1 huv.symm)
      rw [dist_comm (pos v) (pos u)] at h2
      dsimp only [Sym2.lift_mk]; rw [Sym2.eq_swap (a := v) (b := u)]
      linear_combination ((w s(u, v) : ℂ) * r) * h1 + ((w s(u, v) : ℂ) * r) * h2
  have hswap : (∑ u : Fin n ⊕ ι, ∑ v ∈ T.neighborFinset u, (w s(u, v) : ℂ) * z v * E u v) =
      -(∑ u : Fin n ⊕ ι, ∑ v ∈ T.neighborFinset u, (w s(u, v) : ℂ) * z u * E u v) :=
    eq_neg_of_add_eq_zero_left (by simpa only [← Finset.sum_add_distrib] using hdiv_symm)
  have hsplit : (∑ u : Fin n ⊕ ι, ∑ v ∈ T.neighborFinset u,
      (w s(u, v) : ℂ) * (z v - z u) * E u v) =
      -2 * ∑ u : Fin n ⊕ ι, z u * ∑ v ∈ T.neighborFinset u, (w s(u, v) : ℂ) * E u v := by
    calc _ = (∑ u, ∑ v ∈ T.neighborFinset u, (w s(u, v) : ℂ) * z v * E u v) -
            (∑ u, ∑ v ∈ T.neighborFinset u, (w s(u, v) : ℂ) * z u * E u v) := by
          simp only [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
      _ = -2 * ∑ u, ∑ v ∈ T.neighborFinset u, (w s(u, v) : ℂ) * z u * E u v := by
          rw [hswap]; ring
      _ = -2 * ∑ u, z u * ∑ v ∈ T.neighborFinset u, (w s(u, v) : ℂ) * E u v := by
          congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hcost_double, Fintype.sum_sum_type] at hsplit
  simp_rw [hnode_fac, mul_zero, Finset.sum_const_zero, add_zero, hnode_term] at hsplit
  refine ⟨hw_sum, mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) ?_⟩
  rw [show (2 : ℂ) * ((networkCost T w pos : ℂ) * r) = 2 * (networkCost T w pos : ℂ) *
      r by ring,
    hsplit]; simp only [Finset.mul_sum]; dsimp only [z]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Weighted equilibrium direction sum (`\label{WcostSum}`)**: `∑ m_j U_j = 0`. -/
theorem IsEquilibriumWeberNetwork.weighted_dir_sum_eq_zero (h : IsEquilibriumWeberNetwork T w pos)
    {ref : EuclideanSpace ℝ (Fin 2)} (href : ‖ref‖ = 1) :
    ∑ j : Fin n, (terminalWeight T w j : ℂ) *
      ((clockwiseAngle ref (weberTermDir T pos j)).toCircle : ℂ) = 0 :=
  (equilibrium_complex_identities h href).1

theorem IsEquilibriumWeberNetwork.weighted_cos_sin_sum_eq_zero
    (h : IsEquilibriumWeberNetwork T w pos) {ref : EuclideanSpace ℝ (Fin 2)} (href : ‖ref‖ = 1)
    (β : Fin n → ℝ)
    (hβ : ∀ j : Fin n, clockwiseAngle ref (weberTermDir T pos j) = (β j : Real.Angle)) :
    ∑ j : Fin n, (terminalWeight T w j : ℂ) *
      (Real.cos (β j) + Complex.I * Real.sin (β j)) = 0 := by
  refine Eq.trans ?_ (h.weighted_dir_sum_eq_zero href)
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← toCircle_coe_eq_cos_add_I_sin (β j), ← hβ j]

/-- **Theorem `ThWeberC` (`\label{Wcost}`)**: `networkCost T w pos = ‖∑ j, m_j z_j U_j‖`. -/
theorem IsEquilibriumWeberNetwork.cost_eq_norm_sum (h : IsEquilibriumWeberNetwork T w pos)
    {ref : EuclideanSpace ℝ (Fin 2)} (href : ‖ref‖ = 1) :
    networkCost T w pos =
      ‖∑ j : Fin n, (terminalWeight T w j : ℂ) * planarToComplex (pos (Sum.inl j)) *
        ((clockwiseAngle ref (weberTermDir T pos j)).toCircle : ℂ)‖ := by
  have hnonneg : 0 ≤ networkCost T w pos := networkCost_nonneg fun e he ↦ by
    induction e using Sym2.ind with | _ u v => exact (h.2.1 (T.mem_edgeSet.mp he)).le
  have hnorm : ‖(networkCost T w pos : ℂ) * planarToComplex ref‖ = networkCost T w pos := by
    rw [norm_mul, Complex.norm_of_nonneg hnonneg, norm_planarToComplex, href, mul_one]
  rw [← hnorm, (equilibrium_complex_identities h href).2]

theorem IsEquilibriumWeberNetwork.cost_eq_norm_sum_cos_sin
    (h : IsEquilibriumWeberNetwork T w pos) {ref : EuclideanSpace ℝ (Fin 2)} (href : ‖ref‖ = 1)
    (β : Fin n → ℝ)
    (hβ : ∀ j : Fin n, clockwiseAngle ref (weberTermDir T pos j) = (β j : Real.Angle)) :
    networkCost T w pos =
      ‖∑ j : Fin n, (terminalWeight T w j : ℂ) * planarToComplex (pos (Sum.inl j)) *
        (Real.cos (β j) + Complex.I * Real.sin (β j))‖ := by
  rw [h.cost_eq_norm_sum href]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hβ j, toCircle_coe_eq_cos_add_I_sin (β j)]

/-- **Theorem `ThWeberC` (`\label{Wcost}`, `\label{WcostSum}`)** for a globally optimal Weber
network on a full-Steiner tree topology (terminal degree `1`, facility degree `3`), deriving
`Fintype.card ι = n - 2` alongside both the complex cost and weighted direction-sum formulas. -/
theorem thWeberC_of_isGlobalMin_fullTopology [∀ u, Fintype (T.neighborSet u)]
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (W : ι → EuclideanSpace ℝ (Fin 2))
    (hTree : T.IsTree)
    (hterm : ∀ j : Fin n, T.degree (Sum.inl j) = 1)
    (hfac : ∀ s : ι, T.degree (Sum.inr s) = 3)
    (hw : ∀ ⦃u v⦄, T.Adj u v → 0 < w s(u, v))
    (hne : ∀ ⦃u v⦄, T.Adj u v → Sum.elim P W u ≠ Sum.elim P W v)
    (hmin : ∀ W' : ι → EuclideanSpace ℝ (Fin 2),
      networkCost T w (Sum.elim P W) ≤ networkCost T w (Sum.elim P W'))
    {ref : EuclideanSpace ℝ (Fin 2)} (href : ‖ref‖ = 1) (β : Fin n → ℝ)
    (hβ : ∀ j : Fin n,
      clockwiseAngle ref (weberTermDir T (Sum.elim P W) j) = (β j : Real.Angle)) :
    Fintype.card ι = n - 2 ∧
      networkCost T w (Sum.elim P W) =
        ‖∑ j : Fin n, (terminalWeight T w j : ℂ) * planarToComplex (P j) *
          (Real.cos (β j) + Complex.I * Real.sin (β j))‖ ∧
      ∑ j : Fin n, (terminalWeight T w j : ℂ) *
        (Real.cos (β j) + Complex.I * Real.sin (β j)) = 0 := by
  classical
  have hcard : Fintype.card ι = n - 2 := by
    have he := hTree.card_edgeFinset
    have hdeg : (∑ u : Fin n ⊕ ι, T.degree u) = 2 * T.edgeFinset.card := by
      convert T.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type] at hdeg
    simp_rw [hterm, hfac, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hdeg
    rw [Fintype.card_sum, Fintype.card_fin] at he
    omega
  have heq := IsEquilibriumWeberNetwork.of_isGlobalMin_facilities T w P W
    (fun j ↦ SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hterm j))
    hw hne hmin
  exact ⟨hcard, heq.cost_eq_norm_sum_cos_sin href β hβ,
    heq.weighted_cos_sin_sum_eq_zero href β hβ⟩

/-- Rigid complex affine transformations preserve `IsEquilibriumWeberNetwork` and
`networkCost`. -/
theorem IsEquilibriumWeberNetwork.comp_affine (h : IsEquilibriumWeberNetwork T w pos)
    {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) (z₀ : ℂ) :
    let pos' := fun u ↦ planarToComplex.symm (w₀ * planarToComplex (pos u) + z₀)
    IsEquilibriumWeberNetwork T w pos' ∧ networkCost T w pos' = networkCost T w pos := by
  classical
  intro pos'
  have hdist : ∀ u v, dist (pos' u) (pos' v) = dist (pos u) (pos v) := fun u v ↦ by
    rw [← dist_planarToComplex (pos' u) (pos' v), ← dist_planarToComplex (pos u) (pos v),
      planarToComplex.apply_symm_apply, planarToComplex.apply_symm_apply, dist_eq_norm,
      dist_eq_norm, show (w₀ * planarToComplex (pos u) + z₀) -
        (w₀ * planarToComplex (pos v) + z₀) =
        w₀ * (planarToComplex (pos u) - planarToComplex (pos v)) by ring, norm_mul, hw₀,
            one_mul]
  have hdir : ∀ u v, planarToComplex (weberUnitDir pos' u v) =
      w₀ * planarToComplex (weberUnitDir pos u v) := fun u v ↦ by
    rw [weberUnitDir_def, weberUnitDir_def, map_smul, map_smul, Complex.real_smul,
        Complex.real_smul,
      ← dist_eq_norm, ← dist_eq_norm, hdist v u, map_sub, map_sub,
      planarToComplex.apply_symm_apply, planarToComplex.apply_symm_apply]; ring
  refine ⟨(isEquilibriumWeberNetwork_iff_degree T w pos').mpr
      ⟨fun j ↦ by rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]; exact h.1 j,
        h.2.1, fun u v huv h0 ↦ h.2.2.1 huv (dist_eq_zero.mp (by rw [← hdist u v, h0,
            dist_self])),
        fun s ↦ ?_⟩, ?_⟩
  · apply planarToComplex.injective; rw [map_sum, map_zero]
    have hsum : (∑ v ∈ T.neighborFinset (Sum.inr s),
        planarToComplex (w s(Sum.inr s, v) • weberUnitDir pos' (Sum.inr s) v)) =
        w₀ * planarToComplex (∑ v ∈ T.neighborFinset (Sum.inr s),
          w s(Sum.inr s, v) • weberUnitDir pos (Sum.inr s) v) := by
      rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_smul, map_smul, Complex.real_smul, Complex.real_smul, hdir]; ring
    rw [hsum, ((isEquilibriumWeberNetwork_iff_degree T w pos).mp h).2.2.2 s, map_zero, mul_zero]
  · rw [networkCost_def, networkCost_def]; refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v => dsimp only [Sym2.lift_mk]; rw [hdist u v]

/-- Weighted Corollary 2 rotation: if `0 < networkCost T w pos`, some unit complex rotation
`w₀` (`‖w₀‖ = 1`) makes the weighted terminal sum equal `(networkCost T w pos : ℂ)`. -/
theorem IsEquilibriumWeberNetwork.exists_rotation_cost_real (h : IsEquilibriumWeberNetwork T w pos)
    {ref : EuclideanSpace ℝ (Fin 2)} (href : ‖ref‖ = 1) (hpos : 0 < networkCost T w pos) :
    ∃ w₀ : ℂ, ‖w₀‖ = 1 ∧
      ∑ j : Fin n, (terminalWeight T w j : ℂ) * (w₀ * planarToComplex (pos (Sum.inl j))) *
    ((clockwiseAngle ref (weberTermDir T pos j)).toCircle : ℂ) = (networkCost T w pos : ℂ) := by
  set S : ℂ := ∑ j : Fin n, (terminalWeight T w j : ℂ) * planarToComplex (pos (Sum.inl j)) *
    ((clockwiseAngle ref (weberTermDir T pos j)).toCircle : ℂ)
  have hS : 0 < ‖S‖ := (h.cost_eq_norm_sum href).symm ▸ hpos
  refine ⟨starRingEnd ℂ S / ‖S‖, by simp [hS.ne'], ?_⟩
  rw [show (∑ j : Fin n, (terminalWeight T w j : ℂ) *
      ((starRingEnd ℂ S / ‖S‖) * planarToComplex (pos (Sum.inl j))) *
      ((clockwiseAngle ref (weberTermDir T pos j)).toCircle : ℂ)) =
      (starRingEnd ℂ S / ‖S‖) * S by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ S) S, Complex.mul_conj', sq,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hS.ne'), ← h.cost_eq_norm_sum href]

end Equilibrium

/-- Weighted complex affine invariance of `‖∑ m_j z_j U_j‖` when `∑ m_j U_j = 0`. -/
theorem weighted_affine_invariant_norm {n : ℕ} (m : Fin n → ℝ) (z U : Fin n → ℂ)
    (hsum : ∑ j : Fin n, (m j : ℂ) * U j = 0) {w₀ : ℂ} (hw₀ : ‖w₀‖ = 1) (z₀ : ℂ) :
    ‖∑ j : Fin n, (m j : ℂ) * (w₀ * z j + z₀) * U j‖ = ‖∑ j : Fin n,
        (m j : ℂ) * z j * U j‖ := by
  have heq : (∑ j : Fin n, (m j : ℂ) * (w₀ * z j + z₀) * U j) =
      w₀ * (∑ j : Fin n, (m j : ℂ) * z j * U j) + z₀ * (∑ j : Fin n, (m j : ℂ) * U j) := by
    simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, hsum, mul_zero, add_zero, norm_mul, hw₀, one_mul]

/-- Star graph on `Fin n ⊕ Unit` connecting all `n` terminals to facility `()`. -/
def unifacilityStarGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Unit) where
  Adj u v := match u, v with
    | Sum.inl _, Sum.inr () => True
    | Sum.inr (), Sum.inl _ => True
    | _, _ => False
  symm := ⟨fun u v h ↦ by rcases u with _ | ⟨⟩ <;> rcases v with _ | ⟨⟩ <;> simp_all⟩
  loopless := ⟨fun u h ↦ by rcases u with _ | ⟨⟩ <;> simp_all⟩

@[simp, grind =]
theorem unifacilityStarGraph_adj {n : ℕ} (u v : Fin n ⊕ Unit) :
    (unifacilityStarGraph n).Adj u v ↔
      (∃ j, u = Sum.inl j ∧ v = Sum.inr ()) ∨ (∃ j, u = Sum.inr () ∧ v = Sum.inl j) := by
  cases u <;> cases v <;> simp [unifacilityStarGraph]

/-- Local minimization of `unifacilityWeberCost m P` at `W ∉ {P_j}` gives an equilibrium
Weber network on `unifacilityStarGraph n` (`\label{GFTn}`). -/
theorem unifacility_isEquilibriumWeberNetwork_of_isLocalMin {n : ℕ} (m : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (W : EuclideanSpace ℝ (Fin 2))
    (hm : ∀ j, 0 < m j) (hW : ∀ j, W ≠ P j) (hmin : IsLocalMin (unifacilityWeberCost m P) W) :
    let w : Sym2 (Fin n ⊕ Unit) → ℝ := Sym2.lift ⟨fun u v ↦ match u, v with
      | Sum.inl j, Sum.inr () => m j
      | Sum.inr (), Sum.inl j => m j
      | _, _ => 0, fun u v ↦ by cases u <;> cases v <;> rfl⟩
    let pos : (Fin n ⊕ Unit) → EuclideanSpace ℝ (Fin 2) := Sum.elim P (fun _ ↦ W)
    IsEquilibriumWeberNetwork (unifacilityStarGraph n) w pos ∧
      networkCost (unifacilityStarGraph n) w pos = unifacilityWeberCost m P W ∧
      (∀ j, terminalWeight (unifacilityStarGraph n) w j = m j) ∧
      (∀ j, weberTermDir (unifacilityStarGraph n) pos j =
        weberUnitDir (Sum.elim P (fun _ ↦ W)) (Sum.inr ()) (Sum.inl j)) := by
  classical
  intro w pos
  have hnb_inl : ∀ j : Fin n,
      (unifacilityStarGraph n).neighborFinset (Sum.inl j) = {Sum.inr ()} := fun j ↦ by
    ext v; cases v <;> simp
  have hcost_eq : ∀ x,
      networkCost (unifacilityStarGraph n) w (Function.update pos (Sum.inr ()) x) =
      unifacilityWeberCost m P x := fun x ↦ by
    rw [eq_comm, unifacilityWeberCost_def, networkCost_def]
    refine Finset.sum_bij (fun j _ ↦ s(Sum.inl j, Sum.inr ())) (fun j _ ↦ by simp)
      (fun j₁ _ j₂ _ h ↦ (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ Sum.inl.inj h1)
        fun ⟨h1, _⟩ ↦ absurd h1 (by simp))
      (fun e he ↦ by
        rw [SimpleGraph.mem_edgeFinset] at he; induction e using Sym2.ind with | _ u v =>
          rcases (unifacilityStarGraph_adj u v).mp he with ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩
          · exact ⟨j, Finset.mem_univ j, rfl⟩
          · exact ⟨j, Finset.mem_univ j, Sym2.eq_swap⟩)
      (fun j _ ↦ by
        simp only [w, pos, Sym2.lift_mk, Function.update_of_ne Sum.inl_ne_inr,
            Function.update_self,
          Sum.elim_inl, dist_comm])
  have hmin' : IsLocalMin
      (fun x ↦ networkCost (unifacilityStarGraph n) w (Function.update pos (Sum.inr ()) x))
      (pos (Sum.inr ())) := by
    rw [show (fun x ↦ networkCost (unifacilityStarGraph n) w
      (Function.update pos (Sum.inr ()) x)) = unifacilityWeberCost m P from funext hcost_eq]
    exact hmin
  have hne_nbr : ∀ v ∈ (unifacilityStarGraph n).neighborFinset (Sum.inr ()),
      pos (Sum.inr ()) ≠ pos v := fun v hv ↦ by
    rw [SimpleGraph.mem_neighborFinset] at hv
    rcases (unifacilityStarGraph_adj _ _).mp hv with ⟨_, habs, _⟩ | ⟨j, _, rfl⟩
    · cases habs
    · exact hW j
  have heq : IsEquilibriumWeberNetwork (unifacilityStarGraph n) w pos :=
    (isEquilibriumWeberNetwork_iff_degree _ w pos).mpr
      ⟨fun j ↦ by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb_inl j, Finset.card_singleton],
        fun u v huv ↦ by rcases (unifacilityStarGraph_adj u v).mp huv with
          ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ <;> exact hm j,
        fun u v huv ↦ by rcases (unifacilityStarGraph_adj u v).mp huv with
          ⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ <;> [exact (hW j).symm; exact hW j],
        fun ⟨⟩ ↦ facility_equilibrium_of_isLocalMin _ w pos () hmin' hne_nbr⟩
  have hcost0 := hcost_eq W
  change networkCost (unifacilityStarGraph n) w
    (Function.update pos (Sum.inr ()) (pos (Sum.inr ()))) = _ at hcost0
  rw [Function.update_eq_self] at hcost0
  exact ⟨heq, hcost0,
    fun j ↦ by rw [terminalWeight_def, hnb_inl j, Finset.sum_singleton]; simp [w],
    fun j ↦ by rw [weberTermDir_def, hnb_inl j, Finset.sum_singleton]⟩

/-- **Unifacility $n$-terminal extension (`\label{GFTn}`, lines 803–813)**. -/
theorem unifacility_cost_eq_norm_sum {n : ℕ} (m : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) (W : EuclideanSpace ℝ (Fin 2))
    (hm : ∀ j, 0 < m j) (hW : ∀ j, W ≠ P j) (hmin : IsLocalMin (unifacilityWeberCost m P) W)
    {ref : EuclideanSpace ℝ (Fin 2)} (href : ‖ref‖ = 1) :
    let pos := Sum.elim P (fun _ : Unit ↦ W)
    let U : Fin n → ℂ := fun j ↦
      ((clockwiseAngle ref (weberUnitDir pos (Sum.inr ()) (Sum.inl j))).toCircle : ℂ)
    let z : Fin n → ℂ := fun j ↦ planarToComplex (P j)
    let zW : ℂ := planarToComplex W
    (∑ j : Fin n, (m j : ℂ) * U j = 0) ∧
      unifacilityWeberCost m P W = ‖∑ j : Fin n, (m j : ℂ) * z j * U j‖ ∧
      unifacilityWeberCost m P W = ‖∑ j : Fin n, (m j : ℂ) * (z j - zW) * U j‖ ∧
      (ref = planarCoord 1 0 → ∀ j : Fin n, starRingEnd ℂ (U j) = (z j - zW) / ‖z j - zW‖) := by
  intro pos U z zW
  obtain ⟨heq, hcost, hw, hdir⟩ :=
    unifacility_isEquilibriumWeberNetwork_of_isLocalMin m P W hm hW hmin
  have hsum0 : ∑ j : Fin n, (m j : ℂ) * U j = 0 := by
    have h0 := heq.weighted_dir_sum_eq_zero href; simp only [hw, hdir] at h0; exact h0
  have hc1 : unifacilityWeberCost m P W = ‖∑ j : Fin n, (m j : ℂ) * z j * U j‖ := by
    have h1 := heq.cost_eq_norm_sum href; rw [hcost] at h1; simp only [hw, hdir] at h1; exact h1
  have hc2 : unifacilityWeberCost m P W = ‖∑ j : Fin n, (m j : ℂ) * (z j - zW) * U j‖ := by
    rw [hc1]; simpa [sub_eq_add_neg] using
      (weighted_affine_invariant_norm m z U hsum0 (by simp : ‖(1 : ℂ)‖ = 1) (-zW)).symm
  refine ⟨hsum0, hc1, hc2, fun hrefx j ↦ ?_⟩
  have href1 : planarToComplex ref = 1 := by rw [hrefx, planarToComplex_planarCoord]; simp
  dsimp only [U]
  rw [toCircle_clockwiseAngle href (norm_weberUnitDir (hW j)), href1, one_mul, Complex.conj_conj,
    weberUnitDir_def, map_smul, Complex.real_smul, map_sub]
  have hd : ‖pos (Sum.inl j) - pos (Sum.inr ())‖ = ‖z j - zW‖ := by
    rw [← norm_planarToComplex, map_sub]; rfl
  rw [hd]; dsimp only [pos, Sum.elim_inl, Sum.elim_inr, z, zW]
  simp only [Complex.ofReal_inv, one_mul, div_eq_mul_inv]; ring

private lemma equilibrium_unit_dots {m₁ m₂ m₃ : ℝ} (h : IsWeightTriangle m₁ m₂ m₃)
    {e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 2)} (hn1 : ‖e₁‖ = 1) (hn2 : ‖e₂‖ = 1) (hn3 : ‖e₃‖ = 1)
    (heq : m₁ • e₁ + m₂ • e₂ + m₃ • e₃ = 0) :
    ⟪e₁, e₂⟫ = -weightAngleCos m₃ m₁ m₂ ∧ ⟪e₁, e₃⟫ = -weightAngleCos m₂ m₃ m₁ ∧
      ⟪e₂, e₃⟫ = -weightAngleCos m₁ m₂ m₃ := by
  have dot_of : ∀ {a b c : ℝ} {u v w : EuclideanSpace ℝ (Fin 2)},
      0 < a → 0 < b → 0 < c → ‖u‖ = 1 → ‖v‖ = 1 → ‖w‖ = 1 →
      a • u + b • v = -(c • w) → ⟪u, v⟫ = -weightAngleCos c a b := by
    intro a b c u v w ha hb hc hu hv hw hs
    have hsq := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) hs
    rw [norm_add_sq_real, norm_neg, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, Real.norm_of_nonneg hc.le, hu, hv, hw, mul_one, mul_one,
          mul_one,
      real_inner_smul_left, real_inner_smul_right] at hsq
    rw [weightAngleCos_def]; field_simp [ha.ne', hb.ne']; linarith
  obtain ⟨hm1, hm2, hm3, _, _, _⟩ := (isWeightTriangle_iff _ _ _).mp h
  refine ⟨dot_of hm1 hm2 hm3 hn1 hn2 hn3 (eq_neg_of_add_eq_zero_left heq), ?_,
    dot_of hm2 hm3 hm1 hn2 hn3 hn1 (eq_neg_of_add_eq_zero_left (by rw [← heq]; module))⟩
  rw [dot_of hm1 hm3 hm2 hn1 hn3 hn2 (eq_neg_of_add_eq_zero_left (by rw [← heq]; module)),
    weightAngleCos_def, weightAngleCos_def]; ring

private lemma cherry_unit_ratio_of_im_pos {a : ℝ} {u v : ℂ} (ha : a ∈ Set.Ioo 0 Real.pi)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hre : (u * starRingEnd ℂ v).re = Real.cos a)
    (him : 0 < (u * starRingEnd ℂ v).im) :
    u * starRingEnd ℂ v = Real.cos a + Complex.I * Real.sin a := by
  have hsq : (u * starRingEnd ℂ v).re ^ 2 + (u * starRingEnd ℂ v).im ^ 2 = 1 := by
    have := Complex.sq_norm (u * starRingEnd ℂ v)
    rw [norm_mul, Complex.norm_conj, hu, hv, mul_one, one_pow, Complex.normSq_apply] at this
    linarith
  have him_eq : (u * starRingEnd ℂ v).im = Real.sin a := by
    have := Real.cos_sq_add_sin_sq a; rw [hre] at hsq
    nlinarith [Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2,
      sq_nonneg ((u * starRingEnd ℂ v).im - Real.sin a)]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hre, him_eq] <;> ring

private lemma sbtw_lineMap {a b : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hab : a ≠ b) (ht0 : 0 < t)
    (ht1 : t < 1) : Sbtw ℝ a (AffineMap.lineMap a b t) b := by
  refine ⟨⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩, fun h0 ↦ hab ?_, fun h1 ↦ hab ?_⟩
  · have hsm : t • (b - a) = 0 := by
      rw [show t • (b - a) = AffineMap.lineMap a b t - a by
        rw [AffineMap.lineMap_apply_module]; module, h0, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_left ht0.ne')).symm
  · have hsm : (1 - t) • (b - a) = 0 := by
      rw [show (1 - t) • (b - a) = b - AffineMap.lineMap a b t by
        rw [AffineMap.lineMap_apply_module]; module, h1, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_left (sub_pos.mpr ht1).ne')).symm

private lemma planarToComplex_eq_add_dist_mul {V : Type*} {pos : V → EuclideanSpace ℝ (Fin 2)}
    {u v : V} (h : pos u ≠ pos v) : planarToComplex (pos v) = planarToComplex (pos u) +
      (dist (pos u) (pos v) : ℂ) * planarToComplex (weberUnitDir pos u v) := by
  have hv : pos v - pos u = dist (pos u) (pos v) • weberUnitDir pos u v := by
    rw [weberUnitDir_def, smul_smul, dist_comm, dist_eq_norm,
      mul_one_div_cancel (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)).ne', one_smul]
  have hm := congr_arg planarToComplex hv; rw [map_sub, map_smul, Complex.real_smul] at hm
  linear_combination hm

private lemma cos_add_I_sin_mul_sub (θ : ℝ) :
    ((Real.cos θ : ℂ) +
        Complex.I * Real.sin θ) * (Real.cos θ - Complex.I * Real.sin θ) = 1 := by
  have hid := Real.cos_sq_add_sin_sq θ
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.one_re, Complex.one_im] <;> linarith

private lemma re_ofReal_mul_cos_sub_I_sin (r θ : ℝ) :
    ((r : ℂ) * (Real.cos θ - Complex.I * Real.sin θ)).re = r * Real.cos θ := by
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma re_ofReal_mul_cos_add_I_sin (r θ : ℝ) :
    ((r : ℂ) * (Real.cos θ + Complex.I * Real.sin θ)).re = r * Real.cos θ := by
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma im_ofReal_mul_cos_sub_I_sin (r θ : ℝ) :
    ((r : ℂ) * (Real.cos θ - Complex.I * Real.sin θ)).im = -r * Real.sin θ := by
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma im_ofReal_mul_cos_add_I_sin (r θ : ℝ) :
    ((r : ℂ) * (Real.cos θ + Complex.I * Real.sin θ)).im = r * Real.sin θ := by
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

section PickCherry

variable {m₁ m₂ m₃ : ℝ} {P₁ P₂ W W' : EuclideanSpace ℝ (Fin 2)}

/-- Angle relations (`\label{Exft0}`) at any degree-3 equilibrium vertex `(P₁, P₂, W')`. -/
theorem pick_cherry_angles_of_equilibrium (h : IsWeightTriangle m₁ m₂ m₃)
    (h1 : W ≠ P₁) (h2 : W ≠ P₂) (h3 : W ≠ W')
    (heq : m₁ • weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 0 +
      m₂ • weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 1 +
      m₃ • weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 3 = 0) :
    let α := weightAngles m₁ m₂ m₃
    ∠ P₁ W P₂ = Real.pi - α.2.2 ∧ ∠ P₁ W W' = Real.pi - α.2.1 ∧ ∠ P₂ W W' = Real.pi - α.1 := by
  intro α; set pos : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![P₁, P₂, W, W']
  obtain ⟨h12, h13, h23⟩ := equilibrium_unit_dots h
    (norm_weberUnitDir (pos := pos) (u := 2) (v := 0) h1)
    (norm_weberUnitDir (pos := pos) (u := 2) (v := 1) h2)
    (norm_weberUnitDir (pos := pos) (u := 2) (v := 3) h3) heq
  change ⟪(1 / ‖P₁ - W‖) • (P₁ - W),
      (1 / ‖P₂ - W‖) • (P₂ - W)⟫ = -weightAngleCos m₃ m₁ m₂ at h12
  change ⟪(1 / ‖P₁ - W‖) • (P₁ - W),
      (1 / ‖W' - W‖) • (W' - W)⟫ = -weightAngleCos m₂ m₃ m₁ at h13
  change ⟪(1 / ‖P₂ - W‖) • (P₂ - W),
      (1 / ‖W' - W‖) • (W' - W)⟫ = -weightAngleCos m₁ m₂ m₃ at h23
  have hang_eq : ∀ {A B : EuclideanSpace ℝ (Fin 2)} {a : ℝ},
      A ≠ W → B ≠ W → ⟪(1 / ‖A - W‖) • (A - W), (1 / ‖B - W‖) • (B - W)⟫ = -Real.cos a →
      a ∈ Set.Ioo 0 Real.pi → ∠ A W B = Real.pi - a := by
    intro A B a hAW hBW hdot ha
    have hna : 0 < ‖A - W‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAW)
    have hnb : 0 < ‖B - W‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBW)
    rw [angle, InnerProductGeometry.angle, show ⟪A -ᵥ W, B -ᵥ W⟫ / (‖A -ᵥ W‖ * ‖B -ᵥ W‖) =
      Real.cos (Real.pi - a) by rw [Real.cos_pi_sub, ← hdot, real_inner_smul_left,
        real_inner_smul_right]; simp only [vsub_eq_sub]; field_simp [hna.ne', hnb.ne'],
      Real.arccos_cos (by linarith [ha.2]) (by linarith [ha.1])]
  have ha_mem := weightAngles_spec h; have h2tri := isWeightTriangle_cyc h
  dsimp only at ha_mem; dsimp only [α]
  rw [weightAngles_def] at ha_mem ⊢; dsimp only at ha_mem ⊢
  refine ⟨hang_eq h1.symm h2.symm (by rw [h12, cos_weightAngle (isWeightTriangle_cyc h2tri)])
      ha_mem.2.2.1,
    hang_eq h1.symm h3.symm (by rw [h13, cos_weightAngle h2tri]) ha_mem.2.1,
    hang_eq h2.symm h3.symm (by rw [h23, cos_weightAngle h]) ha_mem.1⟩

private lemma pick_cherry_complex_frames (h : IsWeightTriangle m₁ m₂ m₃)
    (h1 : W ≠ P₁) (h2 : W ≠ P₂) (h3 : W ≠ W')
    (heq : m₁ • weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 0 +
      m₂ • weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 1 +
      m₃ • weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 3 = 0)
    (horient : 0 < (planarToComplex (-weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 3) *
      starRingEnd ℂ (planarToComplex
        (weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 0))).im) :
    let pos : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![P₁, P₂, W, W']
    let e₁ := weberUnitDir pos 2 0; let e₂ := weberUnitDir pos 2 1; let e₃ := weberUnitDir pos 2 3
    let α := weightAngles m₁ m₂ m₃
    planarToComplex (-e₃) * starRingEnd ℂ (planarToComplex (-e₃)) = 1 ∧
    planarToComplex e₁ = (Real.cos α.2.1 - Complex.I * Real.sin α.2.1) * planarToComplex (-e₃) ∧
    planarToComplex e₂ = (Real.cos α.1 + Complex.I * Real.sin α.1) * planarToComplex (-e₃) ∧
    clockwiseAngle (-e₃) e₁ = (α.2.1 : Real.Angle) ∧
    clockwiseAngle (-e₃) e₂ = (-α.1 : Real.Angle) := by
  intro pos e₁ e₂ e₃ α; have hn1 := norm_weberUnitDir (pos := pos) (u := 2) (v := 0) h1
  have hn2 := norm_weberUnitDir (pos := pos) (u := 2) (v := 1) h2
  have hn3 := norm_weberUnitDir (pos := pos) (u := 2) (v := 3) h3
  have hn3' : ‖-e₃‖ = 1 := by rwa [norm_neg]
  obtain ⟨_, h13, _⟩ := equilibrium_unit_dots h hn1 hn2 hn3 heq
  have hre1 : (planarToComplex (-e₃) *
      starRingEnd ℂ (planarToComplex e₁)).re = Real.cos α.2.1 := by
    rw [← inner_eq_re_mul_conj_planarToComplex, inner_neg_left, real_inner_comm, h13]
    dsimp only [α]; rw [weightAngles_def]; dsimp only
    rw [cos_weightAngle (isWeightTriangle_cyc h)]; ring
  have hz1_prod := cherry_unit_ratio_of_im_pos (weightAngles_spec h).2.1
    (by rw [norm_planarToComplex]; exact hn3') (by rw [norm_planarToComplex]; exact hn1)
    hre1 horient
  have hn_neg3 : planarToComplex (-e₃) * starRingEnd ℂ (planarToComplex (-e₃)) = 1 := by
    rw [Complex.mul_conj', norm_planarToComplex, hn3']; norm_num
  have hce1 : planarToComplex e₁ =
      (Real.cos α.2.1 - Complex.I * Real.sin α.2.1) * planarToComplex (-e₃) := by
    have hconj := congr_arg (starRingEnd ℂ) hz1_prod
    rw [map_mul, Complex.conj_conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_ofReal] at hconj
    calc planarToComplex e₁ = (starRingEnd ℂ (planarToComplex (-e₃)) * planarToComplex e₁) *
          planarToComplex (-e₃) := by
          rw [mul_assoc, mul_comm (planarToComplex e₁), ← mul_assoc,
            mul_comm _ (planarToComplex (-e₃)), hn_neg3, one_mul]
      _ = _ := by rw [hconj]; ring
  have hce2 : planarToComplex e₂ =
      (Real.cos α.1 + Complex.I * Real.sin α.1) * planarToComplex (-e₃) := by
    have hz_eq := congr_arg planarToComplex (show m₁ • e₁ + m₂ • e₂ = m₃ • (-e₃) by
      rw [smul_neg]; exact eq_neg_of_add_eq_zero_left heq)
    simp only [map_add, map_smul, Complex.real_smul] at hz_eq
    have hconj_sum := congr_arg (starRingEnd ℂ) (launhardt_coeff_sum h)
    simp only [map_add, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I] at hconj_sum
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ((isWeightTriangle_iff _ _ _).mp h).2.1.ne')
    linear_combination hz_eq - (m₁ : ℂ) * hce1 - (planarToComplex (-e₃)) * hconj_sum
  have hclk2 : clockwiseAngle (-e₃) e₂ = (-α.1 : Real.Angle) := by
    refine (planarToComplex_mul_conj_eq_exp_clockwiseAngle hn3' hn2 (-α.1)).mpr ?_
    rw [hce2, map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_ofReal, Real.cos_neg, Real.sin_neg]; simp only [Complex.ofReal_neg]
    linear_combination (Real.cos α.1 - Complex.I * Real.sin α.1) * hn_neg3
  exact ⟨hn_neg3, hce1, hce2,
    (planarToComplex_mul_conj_eq_exp_clockwiseAngle hn3' hn1 α.2.1).mpr hz1_prod, hclk2⟩

private lemma pick_cherry_isConvexPlanarQuad (h : IsWeightTriangle m₁ m₂ m₃)
    {Q₁ : EuclideanSpace ℝ (Fin 2)} {e₃ : EuclideanSpace ℝ (Fin 2)} (h1 : W ≠ P₁) (h2 : W ≠ P₂)
    (hn3' : ‖-e₃‖ = 1) (hn_neg3 : planarToComplex (-e₃) *
        starRingEnd ℂ (planarToComplex (-e₃)) = 1)
    (hce1 : planarToComplex (weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 0) =
      (Real.cos (weightAngles m₁ m₂ m₃).2.1 - Complex.I *
          Real.sin (weightAngles m₁ m₂ m₃).2.1) *
        planarToComplex (-e₃))
    (hce2 : planarToComplex (weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 1) =
      (Real.cos (weightAngles m₁ m₂ m₃).1 + Complex.I * Real.sin (weightAngles m₁ m₂ m₃).1) *
        planarToComplex (-e₃))
    (hQ₁_vec : planarToComplex Q₁ - planarToComplex W =
      (((m₁ * dist W P₁ + m₂ * dist W P₂) / m₃ : ℝ) : ℂ) * planarToComplex (-e₃)) :
    IsConvexPlanarQuad Q₁ P₁ W P₂ := by
  obtain ⟨hm1, hm2, hm3, _, _, h31⟩ := (isWeightTriangle_iff _ _ _).mp h
  set pos : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![P₁, P₂, W, W']
  set α := weightAngles m₁ m₂ m₃; set d₁ := dist W P₁; set d₂ := dist W P₂
  set c : ℝ := (m₁ * d₁ + m₂ * d₂) / m₃
  have hd1_pos : 0 < d₁ := dist_pos.mpr h1; have hd2_pos : 0 < d₂ := dist_pos.mpr h2
  have hc_pos : 0 < c := div_pos (by nlinarith [hm1, hm2]) hm3
  have ha_spec := weightAngles_spec h; have h2tri := isWeightTriangle_cyc h
  have hzP1 : planarToComplex P₁ = planarToComplex W +
      (d₁ : ℂ) * planarToComplex (weberUnitDir pos 2 0) :=
    planarToComplex_eq_add_dist_mul (pos := pos) (u := 2) (v := 0) h1
  have hzP2 : planarToComplex P₂ = planarToComplex W +
      (d₂ : ℂ) * planarToComplex (weberUnitDir pos 2 1) :=
    planarToComplex_eq_add_dist_mul (pos := pos) (u := 2) (v := 1) h2
  have hrot : planarToComplex (-e₃) ≠ 0 :=
    planarToComplex.map_ne_zero_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hn3'; linarith
  have hQW_ne : Q₁ ≠ W := fun h0 ↦ hc_pos.ne' (Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp (by rw [h0, sub_self] at hQ₁_vec; exact hQ₁_vec.symm)).resolve_right hrot))
  set s_area := Real.sqrt (weightHeronK m₁ m₂ m₃) / (2 * m₁ * m₂ * m₃)
  have hs1 : Real.sin α.1 = m₁ * s_area := by
    dsimp only [α]; rw [weightAngles_def]; dsimp only
    rw [sin_weightAngle h, weightAngleSin_def]
    dsimp [s_area]; field_simp [hm1.ne', hm2.ne', hm3.ne']
  have hs2 : Real.sin α.2.1 = m₂ * s_area := by
    dsimp only [α]; rw [weightAngles_def]; dsimp only
    rw [sin_weightAngle h2tri, weightAngleSin_def, ← weightHeronK_cyc m₁ m₂ m₃]
    dsimp [s_area]; field_simp [hm1.ne', hm2.ne', hm3.ne']
  have hden_pos : 0 < d₁ * m₂ + d₂ * m₁ := add_pos (mul_pos hd1_pos hm2) (mul_pos hd2_pos hm1)
  set t_diag := (d₁ * m₂) / (d₁ * m₂ + d₂ * m₁); set x_p := (d₁ * d₂ * m₃) / (d₁ * m₂ + d₂ * m₁)
  have hxp_pos : 0 < x_p := div_pos (mul_pos (mul_pos hd1_pos hd2_pos) hm3) hden_pos
  have hxp_lt_c : x_p < c := by
    rw [div_lt_div_iff₀ hden_pos hm3]
    have h1p : 0 ≤ m₁ * m₂ *
        (d₁ - d₂) ^ 2 := mul_nonneg (mul_nonneg hm1.le hm2.le) (sq_nonneg _)
    have h2p : 0 < (m₁ + m₂ + m₃) * (m₁ + m₂ - m₃) :=
      mul_pos (by linarith [hm1, hm2, hm3]) (by linarith [h31])
    nlinarith [mul_pos hd1_pos hd2_pos]
  set p := AffineMap.lineMap P₁ P₂ t_diag
  have hp_complex : planarToComplex p = planarToComplex W +
      (x_p : ℂ) * planarToComplex (-e₃) := by
    dsimp [p]; rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul,
      Complex.real_smul, Complex.real_smul, hzP1, hzP2, hce1, hce2]
    have hre_id : (1 - t_diag) * d₁ * Real.cos α.2.1 + t_diag * d₂ * Real.cos α.1 = x_p := by
      dsimp [t_diag, x_p]; dsimp only [α]; rw [weightAngles_def]; dsimp only
      rw [cos_weightAngle h, cos_weightAngle h2tri, weightAngleCos_def, weightAngleCos_def]
      field_simp [hden_pos.ne', hm1.ne', hm2.ne', hm3.ne']; ring
    have him_id : -(1 - t_diag) * d₁ * Real.sin α.2.1 + t_diag * d₂ * Real.sin α.1 = 0 := by
      rw [hs1, hs2]; dsimp [t_diag]; field_simp [hden_pos.ne']; ring
    have hcoeff : (((1 - t_diag) * d₁ : ℝ) : ℂ) * (Real.cos α.2.1 - Complex.I *
        Real.sin α.2.1) +
        ((t_diag * d₂ : ℝ) : ℂ) * (Real.cos α.1 + Complex.I * Real.sin α.1) = x_p := by
      apply Complex.ext
      · rw [Complex.add_re, re_ofReal_mul_cos_sub_I_sin, re_ofReal_mul_cos_add_I_sin,
          Complex.ofReal_re]; exact hre_id
      · rw [Complex.add_im, im_ofReal_mul_cos_sub_I_sin, im_ofReal_mul_cos_add_I_sin,
          Complex.ofReal_im]; linarith [him_id]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one] at hcoeff
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination planarToComplex (-e₃) * hcoeff
  have hp_line_QW : AffineMap.lineMap Q₁ W (1 - x_p / c) = p := by
    apply planarToComplex.injective; rw [AffineMap.lineMap_apply_module, map_add, map_smul,
      map_smul, Complex.real_smul, Complex.real_smul, hp_complex, show planarToComplex Q₁ =
        planarToComplex W + (c : ℂ) * planarToComplex (-e₃) by linear_combination hQ₁_vec]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
    field_simp [hc_pos.ne']; ring
  have hP12_ne : P₁ ≠ P₂ := fun h12 ↦ by
    have hm1 := congr_arg (fun z ↦ (z - planarToComplex W) *
      starRingEnd ℂ (planarToComplex (-e₃))) (congr_arg planarToComplex h12)
    rw [hzP1, hzP2, add_sub_cancel_left, add_sub_cancel_left, hce1, hce2] at hm1
    have hm2 : (d₁ : ℂ) * (Real.cos α.2.1 - Complex.I * Real.sin α.2.1) =
        (d₂ : ℂ) * (Real.cos α.1 + Complex.I * Real.sin α.1) := by
      linear_combination hm1 - (d₁ : ℂ) * (Real.cos α.2.1 - Complex.I * Real.sin α.2.1) *
          hn_neg3 +
        (d₂ : ℂ) * (Real.cos α.1 + Complex.I * Real.sin α.1) * hn_neg3
    have him := congr_arg Complex.im hm2
    rw [im_ofReal_mul_cos_sub_I_sin, im_ofReal_mul_cos_add_I_sin] at him
    nlinarith [Real.sin_pos_of_pos_of_lt_pi ha_spec.1.1 ha_spec.1.2,
      Real.sin_pos_of_pos_of_lt_pi ha_spec.2.1.1 ha_spec.2.1.2]
  have hnotcol : ¬ Collinear ℝ ({Q₁, P₁, W} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hcol; rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, v₀, hv₀⟩ := hcol
    obtain ⟨tQ, htQ⟩ := hv₀ Q₁ (by simp); obtain ⟨tP, htP⟩ := hv₀ P₁ (by simp)
    obtain ⟨tW, htW⟩ := hv₀ W (by simp)
    have htQW : tQ - tW ≠ 0 := fun ht0 ↦ hQW_ne (by rw [htQ, htW, sub_eq_zero.mp ht0])
    have hrel : (tQ - tW) • (P₁ - W) = (tP - tW) • (Q₁ - W) := by
      rw [htQ, htP, htW]; simp only [vadd_eq_add]; module
    have hrot_eq := congr_arg
      (fun x ↦ planarToComplex x * starRingEnd ℂ (planarToComplex (-e₃))) hrel
    rw [map_smul, map_smul, Complex.real_smul, Complex.real_smul, map_sub, map_sub, hzP1,
      add_sub_cancel_left, hce1, hQ₁_vec] at hrot_eq
    have hm_c : (((tQ - tW) * d₁ : ℝ) : ℂ) * (Real.cos α.2.1 - Complex.I * Real.sin α.2.1) =
        (((tP - tW) * c : ℝ) : ℂ) := by
      simp only [Complex.ofReal_mul]; linear_combination hrot_eq -
        ((tQ - tW : ℝ) : ℂ) * (d₁ : ℂ) * (Real.cos α.2.1 - Complex.I * Real.sin α.2.1) *
          hn_neg3 + ((tP - tW : ℝ) : ℂ) * (c : ℂ) * hn_neg3
    have him := congr_arg Complex.im hm_c
    rw [im_ofReal_mul_cos_sub_I_sin, Complex.ofReal_im] at him
    exact (mul_eq_zero.mp (by linarith : (tQ - tW) * (d₁ * Real.sin α.2.1) = 0)).elim htQW
      (mul_pos hd1_pos (Real.sin_pos_of_pos_of_lt_pi ha_spec.2.1.1 ha_spec.2.1.2)).ne'
  exact ⟨hnotcol, p, hp_line_QW ▸ sbtw_lineMap hQW_ne
      (sub_pos.mpr ((div_lt_one hc_pos).mpr hxp_lt_c)) (by linarith [div_pos hxp_pos hc_pos]),
    sbtw_lineMap hP12_ne (div_pos (mul_pos hd1_pos hm2) hden_pos)
      ((div_lt_one hden_pos).mpr (by linarith [mul_pos hd2_pos hm1]))⟩

/-- **Pick cherry-reduction step** for a degree-3 equilibrium facility `W` connected to
`(P₁, P₂, W')` with weight triangle `(m₁, m₂, m₃)` (`\label{SimTr}`). -/
theorem pick_cherry_reduction (h : IsWeightTriangle m₁ m₂ m₃)
    (h1 : W ≠ P₁) (h2 : W ≠ P₂) (h3 : W ≠ W')
    (heq : m₁ • weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 0 +
      m₂ • weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 1 +
      m₃ • weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 3 = 0)
    (horient : 0 < (planarToComplex (-weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 3) *
      starRingEnd ℂ (planarToComplex
        (weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 0))).im) :
    let pos : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![P₁, P₂, W, W']
    let e₁ := weberUnitDir pos 2 0; let e₂ := weberUnitDir pos 2 1; let e₃ := weberUnitDir pos 2 3
    let Q₁ := launhardtAuxPoint m₁ m₂ m₃ P₁ P₂
    let α := weightAngles m₁ m₂ m₃
    (clockwiseAngle (-e₃) e₁ = (α.2.1 : Real.Angle) ∧
      clockwiseAngle (-e₃) e₂ = (-α.1 : Real.Angle)) ∧
    Sbtw ℝ Q₁ W W' ∧ m₃ * dist Q₁ W = m₁ * dist W P₁ + m₂ * dist W P₂ ∧
    m₃ * dist Q₁ W' = m₁ * dist W P₁ + m₂ * dist W P₂ + m₃ * dist W W' ∧
    Cospherical ({P₁, P₂, Q₁, W} : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ ref : EuclideanSpace ℝ (Fin 2), ‖ref‖ = 1 →
      (m₁ : ℂ) * planarToComplex P₁ * ((clockwiseAngle ref e₁).toCircle : ℂ) +
        (m₂ : ℂ) * planarToComplex P₂ * ((clockwiseAngle ref e₂).toCircle : ℂ) =
      (m₃ : ℂ) * planarToComplex Q₁ * ((clockwiseAngle ref (-e₃)).toCircle : ℂ)) := by
  intro pos e₁ e₂ e₃ Q₁ α
  obtain ⟨hm1_pos, hm2_pos, hm3_pos, _, _, _⟩ := (isWeightTriangle_iff _ _ _).mp h
  have hn1 := norm_weberUnitDir (pos := pos) (u := 2) (v := 0) h1
  have hn2 := norm_weberUnitDir (pos := pos) (u := 2) (v := 1) h2
  have hn3 := norm_weberUnitDir (pos := pos) (u := 2) (v := 3) h3
  have hn3' : ‖-e₃‖ = 1 := by rwa [norm_neg]
  obtain ⟨hn_neg3, hce1, hce2, hclk1, hclk2⟩ :=
    pick_cherry_complex_frames h h1 h2 h3 heq horient
  set d₁ := dist W P₁; set d₂ := dist W P₂; set d₃ := dist W W'
  have hd3_pos : 0 < d₃ := dist_pos.mpr h3
  have hzP1 : planarToComplex P₁ = planarToComplex W + (d₁ : ℂ) * planarToComplex e₁ :=
    planarToComplex_eq_add_dist_mul (pos := pos) (u := 2) (v := 0) h1
  have hzP2 : planarToComplex P₂ = planarToComplex W + (d₂ : ℂ) * planarToComplex e₂ :=
    planarToComplex_eq_add_dist_mul (pos := pos) (u := 2) (v := 1) h2
  have hzW' : planarToComplex W' = planarToComplex W - (d₃ : ℂ) * planarToComplex (-e₃) := by
    have h0 : planarToComplex W' = planarToComplex W + (d₃ : ℂ) * planarToComplex e₃ :=
      planarToComplex_eq_add_dist_mul (pos := pos) (u := 2) (v := 3) h3
    rw [show e₃ = -(-e₃) by abel, map_neg] at h0; linear_combination h0
  set c : ℝ := (m₁ * d₁ + m₂ * d₂) / m₃
  have hc_pos : 0 < c :=
    div_pos (by nlinarith [hm1_pos, hm2_pos, dist_pos.mpr h1, dist_pos.mpr h2]) hm3_pos
  have hQ₁_vec : planarToComplex Q₁ - planarToComplex W = (c : ℂ) * planarToComplex (-e₃) := by
    have hm3 : (m₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm3_pos.ne'
    apply mul_left_cancel₀ hm3; rw [planarToComplex_launhardtAuxPoint hm3_pos.ne',
      launhardtAuxComplex_eq_trig h, mul_sub, show (m₃ : ℂ) * ((1 / (m₃ : ℂ)) *
        ((m₁ : ℂ) * (Real.cos α.2.1 + Complex.I * Real.sin α.2.1) * planarToComplex P₁ +
          (m₂ : ℂ) * (Real.cos α.1 - Complex.I * Real.sin α.1) * planarToComplex P₂)) =
        (m₁ : ℂ) * (Real.cos α.2.1 + Complex.I * Real.sin α.2.1) * planarToComplex P₁ +
          (m₂ : ℂ) * (Real.cos α.1 - Complex.I * Real.sin α.1) * planarToComplex P₂ by
      field_simp [hm3], hzP1, hzP2, hce1, hce2, show (m₃ : ℂ) * planarToComplex W =
      ((m₁ : ℂ) * (Real.cos α.2.1 + Complex.I * Real.sin α.2.1) +
        (m₂ : ℂ) * (Real.cos α.1 - Complex.I * Real.sin α.1)) * planarToComplex W by
      rw [launhardt_coeff_sum h]]
    dsimp [c]; simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul]
    calc _ = (m₁ : ℂ) * (d₁ : ℂ) * ((Real.cos α.2.1 + Complex.I * Real.sin α.2.1) *
              (Real.cos α.2.1 - Complex.I * Real.sin α.2.1)) * planarToComplex (-e₃) +
            (m₂ : ℂ) * (d₂ : ℂ) * ((Real.cos α.1 + Complex.I * Real.sin α.1) *
              (Real.cos α.1 - Complex.I * Real.sin α.1)) * planarToComplex (-e₃) := by ring
      _ = _ := by rw [cos_add_I_sin_mul_sub, cos_add_I_sin_mul_sub]; field_simp [hm3]
  have hrot : planarToComplex (-e₃) ≠ 0 :=
    planarToComplex.map_ne_zero_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hn3'; linarith
  have hQ₁W'_ne : Q₁ ≠ W' := fun h0 ↦ (add_pos hc_pos hd3_pos).ne' (Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp (show ((c + d₃ : ℝ) : ℂ) * planarToComplex (-e₃) = 0 by
      have h0' : planarToComplex Q₁ - planarToComplex W' = 0 := by rw [h0, sub_self]
      simp only [Complex.ofReal_add]
      linear_combination -hQ₁_vec + hzW' + h0')).resolve_right hrot))
  have hsbtw : Sbtw ℝ Q₁ W W' := by
    have hline : AffineMap.lineMap Q₁ W' (c / (c + d₃)) = W := by
      apply planarToComplex.injective; rw [AffineMap.lineMap_apply_module, map_add, map_smul,
        map_smul, Complex.real_smul, Complex.real_smul, hzW', show planarToComplex Q₁ =
          planarToComplex W + (c : ℂ) * planarToComplex (-e₃) by linear_combination hQ₁_vec]
      have hd_ne : (c + d₃ : ℂ) ≠ 0 := by exact_mod_cast (add_pos hc_pos hd3_pos).ne'
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_add]
      field_simp [hd_ne]; ring
    exact hline ▸ sbtw_lineMap hQ₁W'_ne (div_pos hc_pos (add_pos hc_pos hd3_pos))
      ((div_lt_one (add_pos hc_pos hd3_pos)).mpr (by linarith))
  have hdist_QW : m₃ * dist Q₁ W = m₁ * d₁ + m₂ * d₂ := by
    rw [← dist_planarToComplex, dist_eq_norm, hQ₁_vec, norm_mul,
      Complex.norm_of_nonneg hc_pos.le, norm_planarToComplex, hn3', mul_one]
    dsimp [c]; field_simp [hm3_pos.ne']
  have hquad := pick_cherry_isConvexPlanarQuad h h1 h2 hn3' hn_neg3 hce1 hce2 hQ₁_vec
  refine ⟨⟨hclk1, hclk2⟩, hsbtw, hdist_QW,
    by rw [← dist_add_dist_eq_iff.mpr hsbtw.wbtw, mul_add, hdist_QW],
    (cospherical_iff_weighted_ptolemy h hquad).mpr (by simpa [d₁, d₂,
        dist_comm] using hdist_QW),
    fun ref href ↦ ?_⟩
  rw [toCircle_clockwiseAngle href hn1, toCircle_clockwiseAngle href hn2,
    toCircle_clockwiseAngle href hn3', hce1, hce2, map_mul, map_mul, map_add, map_sub, map_mul,
    map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, planarToComplex_launhardtAuxPoint hm3_pos.ne',
        launhardtAuxComplex_eq_trig h]
  have hm3 : (m₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm3_pos.ne'; field_simp [hm3]; ring

/-- Orientation dichotomy at any degree-3 equilibrium vertex `(P₁, P₂, W')`. -/
theorem pick_cherry_reduction_dichotomy (h : IsWeightTriangle m₁ m₂ m₃)
    (h1 : W ≠ P₁) (h2 : W ≠ P₂) (h3 : W ≠ W')
    (heq : m₁ • weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 0 +
      m₂ • weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 1 +
      m₃ • weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 3 = 0) :
    0 < (planarToComplex (-weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 3) *
      starRingEnd ℂ (planarToComplex
        (weberUnitDir (fun b : Fin 4 ↦ ![P₁, P₂, W, W'] b) 2 0))).im ∨
    0 < (planarToComplex (-weberUnitDir (fun b : Fin 4 ↦ ![P₂, P₁, W, W'] b) 2 3) *
      starRingEnd ℂ (planarToComplex
        (weberUnitDir (fun b : Fin 4 ↦ ![P₂, P₁, W, W'] b) 2 0))).im := by
  set pos : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![P₁, P₂, W, W']
  set e₁ := weberUnitDir pos 2 0; set e₂ := weberUnitDir pos 2 1; set e₃ := weberUnitDir pos 2 3
  have hn1 := norm_weberUnitDir (pos := pos) (u := 2) (v := 0) h1
  have hn2 := norm_weberUnitDir (pos := pos) (u := 2) (v := 1) h2
  have hn3 := norm_weberUnitDir (pos := pos) (u := 2) (v := 3) h3
  have hn3' : ‖-e₃‖ = 1 := by rwa [norm_neg]
  obtain ⟨_, h13, _⟩ := equilibrium_unit_dots h hn1 hn2 hn3 heq
  have ha_spec := weightAngles_spec h
  have hre1 : (planarToComplex (-e₃) * starRingEnd ℂ (planarToComplex e₁)).re =
      Real.cos (weightAngles m₁ m₂ m₃).2.1 := by
    rw [← inner_eq_re_mul_conj_planarToComplex, inner_neg_left, real_inner_comm, h13]
    rw [weightAngles_def]; dsimp only; rw [cos_weightAngle (isWeightTriangle_cyc h)]; ring
  set w₁ := planarToComplex (-e₃) * starRingEnd ℂ (planarToComplex e₁)
  have hsq : w₁.re ^ 2 + w₁.im ^ 2 = 1 := by
    have := Complex.sq_norm w₁
    rw [show ‖w₁‖ = 1 by dsimp [w₁]; rw [norm_mul, Complex.norm_conj, norm_planarToComplex,
      norm_planarToComplex, hn3', hn1, mul_one], one_pow, Complex.normSq_apply] at this
    linarith
  have him_ne : w₁.im ≠ 0 := fun him0 ↦ by
    rw [him0, hre1] at hsq
    nlinarith [sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi ha_spec.2.1.1 ha_spec.2.1.2),
      Real.cos_sq_add_sin_sq (weightAngles m₁ m₂ m₃).2.1]
  rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
  · right; change 0 < (planarToComplex (-e₃) * starRingEnd ℂ (planarToComplex e₂)).im
    have hm := congr_arg planarToComplex (show m₁ • e₁ + m₂ • e₂ = m₃ • (-e₃) by
      rw [smul_neg]; exact eq_neg_of_add_eq_zero_left heq)
    simp only [map_add, map_smul, Complex.real_smul] at hm
    have hnn : starRingEnd ℂ (planarToComplex (-e₃)) * planarToComplex (-e₃) = 1 := by
      rw [Complex.conj_mul', norm_planarToComplex, hn3']; norm_num
    have hmul_eq : (m₁ : ℂ) * (planarToComplex (-e₃) * starRingEnd ℂ (planarToComplex e₁)) +
        (m₂ : ℂ) * (planarToComplex (-e₃) * starRingEnd ℂ (planarToComplex e₂)) = m₃ := by
      calc _ = starRingEnd ℂ ((m₁ : ℂ) * planarToComplex e₁ + (m₂ : ℂ) * planarToComplex e₂) *
              planarToComplex (-e₃) := by
                simp only [map_add, map_mul, Complex.conj_ofReal]; ring
        _ = (m₃ : ℂ) * (starRingEnd ℂ (planarToComplex (-e₃)) * planarToComplex (-e₃)) := by
            rw [hm, map_mul, Complex.conj_ofReal]; ring
        _ = m₃ := by rw [hnn, mul_one]
    have him2 := congr_arg Complex.im hmul_eq
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im] at him2
    obtain ⟨hm1, hm2, _, _, _, _⟩ := (isWeightTriangle_iff _ _ _).mp h
    nlinarith [hm1, hm2]
  · exact Or.inl him_pos

end PickCherry

end Papers.arxiv_2102_03303

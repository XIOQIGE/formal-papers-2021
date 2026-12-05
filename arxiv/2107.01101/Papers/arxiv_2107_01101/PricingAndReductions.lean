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

public import Papers.arxiv_2107_01101.BestPathLabeling
public import Papers.arxiv_2107_01101.BranchingPricing
public import Papers.arxiv_2107_01101.ColumnGeneration
public import Papers.arxiv_2107_01101.Complexity
public import Papers.arxiv_2107_01101.Formulations
public import Papers.arxiv_2107_01101.Labeling
public import Papers.arxiv_2107_01101.RelaxationAndFigures
public import Papers.arxiv_2107_01101.ValidCuts
import Mathlib.Tactic.FinCases

/-!
# Path-Variable Counts, General BCSP Reductions, and End-to-End Pricing Bridges for NDSR

Formalizes path-variable counts (`NDSR_Paper.tex` lines 525–528), arc/path ILP optimality
(§2.1–2.2), objective-preserving `z_a = 0` branching (lines 898–900), general single-commodity
single-metric NDSR-to-BCSP reductions (lines 392–394), Figure 2 arc-ILP bounds (line 685),
Algorithm 1 lookahead pruning (lines 594–599), and end-to-end column-generation bridges (§3.1–3.3).
-/

public section
namespace Papers.arxiv_2107_01101
open Finset
namespace NDSRInstance

section PathVarCounts
variable {V K M : Type*} [Fintype V] [Fintype K] (I : NDSRInstance V K M)
  [DecidableRel I.graph.Adj]

/-- Total number of variables in the path-based formulation (`z_a` and `x_p`). -/
@[expose] noncomputable def pathVarCount : ℕ :=
  Fintype.card (I.Arc ⊕ (Σ k : K, {p : I.FeasiblePath k // p ∈ I.feasiblePaths k}))

/-- Definitional unfolding of `NDSRInstance.pathVarCount`. -/
theorem pathVarCount_def : I.pathVarCount =
    Fintype.card (I.Arc ⊕ (Σ k : K, {p : I.FeasiblePath k // p ∈ I.feasiblePaths k})) := rfl

/-- Exact variable count `|\mathcal{A}| + \sum_{k \in \mathcal{K}} |\mathcal{P}^k|`. -/
theorem pathVarCount_eq :
    I.pathVarCount = Fintype.card I.Arc + ∑ k : K, (I.feasiblePaths k).card := by
  rw [pathVarCount_def, Fintype.card_sum]; congr 1; rw [Fintype.card_sigma]
  exact sum_congr rfl fun k _ ↦ Fintype.card_coe (I.feasiblePaths k)

/-- Upper bound `|\mathcal{A}| + |\mathcal{K}| \cdot 2^{|\mathcal{A}|}` on path variables. -/
theorem pathVarCount_le :
    I.pathVarCount ≤ Fintype.card I.Arc + Fintype.card K * 2 ^ Fintype.card I.Arc := by
  rw [I.pathVarCount_eq]
  exact Nat.add_le_add_left ((sum_le_sum fun k _ ↦
    I.card_feasiblePaths_le_two_pow_card_arc k).trans_eq (by simp)) _
end PathVarCounts

section OptimalILPEquivalence
variable {V K M : Type*} [Fintype V] [DecidableEq V] [Fintype K] (I : NDSRInstance V K M)
  [DecidableRel I.graph.Adj]

/-- Forward ILP optimality equivalence between the path-based and arc-flow models. -/
theorem IsPathILPFeasible.to_optimal_isArcILPFeasible
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {x : ∀ k, I.FeasiblePath k → ℝ}
    (hx : I.IsPathILPFeasible z x) (hc : ∀ k, 0 ≤ I.flowCost k) (hw : ∀ k m, 0 ≤ I.weight k m)
    (hopt : ∀ z' x', I.IsPathILPFeasible z' x' → I.pathObj z x ≤ I.pathObj z' x') :
    I.IsArcILPFeasible z (I.toArcFlow x) ∧ I.arcObj z (I.toArcFlow x) = I.pathObj z x ∧
      ∀ z' y', I.IsArcILPFeasible z' y' → I.arcObj z (I.toArcFlow x) ≤ I.arcObj z' y' := by
  obtain ⟨harc, hobj⟩ := hx.to_isArcILPFeasible
  refine ⟨harc, hobj, fun z' y' hy' ↦ ?_⟩
  obtain ⟨x', hx', hle⟩ := I.exists_isPathILPFeasible_of_isArcILPFeasible hc hw hy'
  exact hobj.le.trans ((hopt z' x' hx').trans hle)

/-- Backward ILP optimality equivalence between the arc-flow and path-based models. -/
theorem exists_optimal_isPathILPFeasible_of_optimal_isArcILPFeasible
    (hc : ∀ k, 0 ≤ I.flowCost k) (hw : ∀ k m, 0 ≤ I.weight k m)
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {y : K → TauCeti.Assignment I.graph.AdjHom ℝ}
    (hy : I.IsArcILPFeasible z y)
    (hopt : ∀ z' y', I.IsArcILPFeasible z' y' → I.arcObj z y ≤ I.arcObj z' y') :
    ∃ x : ∀ k, I.FeasiblePath k → ℝ, I.IsPathILPFeasible z x ∧ I.pathObj z x = I.arcObj z y ∧
      ∀ z' x', I.IsPathILPFeasible z' x' → I.pathObj z x ≤ I.pathObj z' x' := by
  obtain ⟨x, hx, hle⟩ := I.exists_isPathILPFeasible_of_isArcILPFeasible hc hw hy
  obtain ⟨harc, hobj⟩ := hx.to_isArcILPFeasible
  have heq := le_antisymm hle ((hopt z (I.toArcFlow x) harc).trans_eq hobj)
  exact ⟨x, hx, heq, fun z' x' hx' ↦ heq.le.trans
    ((hopt z' (I.toArcFlow x') hx'.to_isArcILPFeasible.1).trans_eq hx'.to_isArcILPFeasible.2)⟩
end OptimalILPEquivalence

section ObjectiveBranchingZero
private def cgLiftAdj {V K M : Type*} (I : NDSRInstance V K M) {a : I.Arc} {u v : V}
    (e : I.graph.AdjHom u v) (he : (⟨u, v, e⟩ : I.Arc) ≠ a) :
    (I.deleteArc a).graph.AdjHom u v := ⟨Digraph.deleteArrows_adj.mpr ⟨e, by simpa using he⟩⟩

private lemma sum_filter_not_mem_eq {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) (h0 : ∀ x ∈ s, ¬P x → f x = 0) : ∑ x ∈ s.filter P, f x = ∑ x ∈ s, f x := by
  rw [← sum_filter_add_sum_filter_not s P,
    sum_eq_zero fun x hx ↦ h0 x (mem_filter.mp hx).1 (mem_filter.mp hx).2, add_zero]

private lemma sum_deleteArc_feasiblePaths {V K M : Type*} [Finite V] (I : NDSRInstance V K M)
    (a : I.Arc) (k : K) [DecidablePred fun q : I.FeasiblePath k ↦ a ∉ q.1.1.arrows]
    (f : I.FeasiblePath k → ℝ) :
    ∑ p ∈ (I.deleteArc a).feasiblePaths k, f (deleteArcFeasiblePathEquiv I a k p).1 =
      ∑ q ∈ (I.feasiblePaths k).filter (fun q ↦ a ∉ q.1.1.arrows), f q := by
  classical
  refine sum_bij (fun p _ ↦ (deleteArcFeasiblePathEquiv I a k p).1)
    (fun p _ ↦ mem_filter.mpr ⟨I.mem_feasiblePaths k _, (deleteArcFeasiblePathEquiv I a k p).2⟩)
    (fun _ _ _ _ h ↦ (deleteArcFeasiblePathEquiv I a k).injective (Subtype.ext h))
    (fun q hq ↦ ⟨(deleteArcFeasiblePathEquiv I a k).symm ⟨q, (mem_filter.mp hq).2⟩,
      (I.deleteArc a).mem_feasiblePaths k _,
      congrArg Subtype.val ((deleteArcFeasiblePathEquiv I a k).apply_symm_apply _)⟩) fun _ _ ↦ rfl

private lemma mem_arrows_cgLowerWalkFromDelete_iff {V K M : Type*} (I : NDSRInstance V K M)
    {a : I.Arc} {s t : V} (p : TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s t)
    {u v : V} (b : (I.deleteArc a).graph.AdjHom u v) :
    (⟨u, v, b⟩ : (I.deleteArc a).Arc) ∈ p.arrows ↔
      (⟨u, v, cgUnliftAdj I b⟩ : I.Arc) ∈ (cgLowerWalkFromDelete I p).arrows := by
  induction p with
  | nil =>
    change (⟨u, v, b⟩ : (I.deleteArc a).Arc) ∈
        (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s s).arrows ↔
      (⟨u, v, cgUnliftAdj I b⟩ : I.Arc) ∈
        (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk I.graph.AdjHom s s).arrows; simp
  | @cons y z p e ih =>
    change _ ∈ (TauCeti.ArrowWalk.cons p e).arrows ↔
      _ ∈ (TauCeti.ArrowWalk.cons (cgLowerWalkFromDelete I p) _).arrows
    rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
      List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton, ih]
    refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
      { obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.mp h
        obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.mp (eq_of_heq he)
        exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))) }

private lemma pathObj_deleteArc_eq {V K M : Type*} [Fintype V] [Fintype K]
    (I : NDSRInstance V K M) [DecidableRel I.graph.Adj] (a : I.Arc)
    [DecidableRel (I.deleteArc a).graph.Adj] {z : TauCeti.Assignment I.graph.AdjHom ℝ}
    {x : ∀ k, I.FeasiblePath k → ℝ} {z' : TauCeti.Assignment (I.deleteArc a).graph.AdjHom ℝ}
    {x' : ∀ k, (I.deleteArc a).FeasiblePath k → ℝ} (hza : z a.2.2 = 0)
    (hagreeZ : ∀ ⦃u v : V⦄ (e : (I.deleteArc a).graph.AdjHom u v), z' e = z (cgUnliftAdj I e))
    (hagreeX : ∀ k (p : (I.deleteArc a).FeasiblePath k),
      x' k p = x k (deleteArcFeasiblePathEquiv I a k p).1)
    (hx0 : ∀ k (q : I.FeasiblePath k), a ∈ q.1.1.arrows → x k q = 0) :
    (I.deleteArc a).pathObj z' x' = I.pathObj z x := by
  classical
  have hact : TauCeti.assignmentCost (I.deleteArc a).activationCost z' =
      TauCeti.assignmentCost I.activationCost z := by
    rw [TauCeti.assignmentCost_def, TauCeti.assignmentCost_def]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : I.graph.Adj u v
    · let e₁ : I.graph.AdjHom u v := ⟨hadj⟩
      rw [Fintype.sum_eq_single e₁ fun e he ↦ absurd (Subsingleton.elim e e₁) he]
      by_cases heq : (⟨u, v, e₁⟩ : I.Arc) = a
      · have hnot : ¬ (I.deleteArc a).graph.Adj u v := fun hd ↦
          (Digraph.deleteArrows_adj.mp hd).elim fun e' he' ↦
            he' (by simpa [Subsingleton.elim e' e₁] using heq)
        rcases a with ⟨_, _, e₀⟩; obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp heq
        obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h)
        rw [sum_eq_zero fun e _ ↦ absurd e.down hnot]; simp [eq_of_heq h' ▸ hza]
      · let e₁' := cgLiftAdj I e₁ heq
        rw [Fintype.sum_eq_single e₁' fun e he ↦ absurd (Subsingleton.elim e e₁') he,
          hagreeZ e₁', Subsingleton.elim (cgUnliftAdj I e₁') e₁]; rfl
    · have hnot : ¬ (I.deleteArc a).graph.Adj u v := fun hd ↦
        hadj (Digraph.deleteArrows_adj.mp hd).choose.down
      rw [sum_eq_zero fun e _ ↦ absurd e.down hnot, sum_eq_zero fun e _ ↦ absurd e.down hadj]
  have hwalk : ∀ k {s t : V} (w : TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s t),
      TauCeti.walkCost ((I.deleteArc a).flowCost k) w =
        TauCeti.walkCost (I.flowCost k) (cgLowerWalkFromDelete I w) := fun k s t w ↦ by
    induction w with
    | nil => rfl
    | cons q e ih =>
      change TauCeti.walkCost _ (TauCeti.ArrowWalk.cons q e) =
        TauCeti.walkCost (I.flowCost k) (TauCeti.ArrowWalk.cons (cgLowerWalkFromDelete I q) _)
      rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, ih]; rfl
  rw [pathObj_def, pathObj_def, hact]
  refine congrArg _ (sum_congr rfl fun k _ ↦ ?_)
  have hcongr : (∑ p ∈ (I.deleteArc a).feasiblePaths k, (I.deleteArc a).pathFlowCost k p * x' k p) =
      ∑ p ∈ (I.deleteArc a).feasiblePaths k, I.pathFlowCost k
        (deleteArcFeasiblePathEquiv I a k p).1 * x k (deleteArcFeasiblePathEquiv I a k p).1 :=
    sum_congr rfl fun p _ ↦ by
      rw [(I.deleteArc a).pathFlowCost_def, I.pathFlowCost_def, hwalk k p.1.1, hagreeX]; rfl
  rw [hcongr, sum_deleteArc_feasiblePaths I a k (fun q ↦ I.pathFlowCost k q * x k q),
    sum_filter_not_mem_eq _ _ _ fun q _ hq ↦ by rw [hx0 k q (not_not.mp hq), mul_zero]]

private lemma restrict_deleteArc_of_pathLP {V K M : Type*} [Fintype V] [Fintype K]
    (I : NDSRInstance V K M) [DecidableRel I.graph.Adj] (a : I.Arc)
    [DecidableRel (I.deleteArc a).graph.Adj] {z : TauCeti.Assignment I.graph.AdjHom ℝ}
    {x : ∀ k, I.FeasiblePath k → ℝ} (hLP : I.IsPathLPFeasible z x) (hza : z a.2.2 = 0) :
    (I.deleteArc a).IsPathLPFeasible (fun _ _ e ↦ z (cgUnliftAdj I e))
        (fun k p ↦ x k (deleteArcFeasiblePathEquiv I a k p).1) ∧
      (I.deleteArc a).pathObj (fun _ _ e ↦ z (cgUnliftAdj I e))
        (fun k p ↦ x k (deleteArcFeasiblePathEquiv I a k p).1) = I.pathObj z x := by
  classical
  have hx0 : ∀ k (p : I.FeasiblePath k), a ∈ p.1.1.arrows → x k p = 0 := fun k p hp ↦ by
    have hle : x k p ≤ ∑ q ∈ (I.feasiblePaths k).filter (fun q ↦ a ∈ q.1.1.arrows), x k q :=
      single_le_sum (fun q _ ↦ (hLP.2.2.2 k q).1) (mem_filter.mpr ⟨I.mem_feasiblePaths k p, hp⟩)
    rcases a with ⟨u, v, e⟩; exact le_antisymm (hle.trans (hza ▸ hLP.1 k e)) (hLP.2.2.2 k p).1
  refine ⟨⟨fun k u v b ↦ ?_, fun k ↦ ?_, fun _ _ e ↦ hLP.2.2.1 _, fun k p ↦ hLP.2.2.2 k _⟩,
    pathObj_deleteArc_eq I a hza (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) hx0⟩
  · let hfun : I.FeasiblePath k → ℝ := fun q ↦
      if (⟨u, v, cgUnliftAdj I b⟩ : I.Arc) ∈ q.1.1.arrows then x k q else 0
    rw [sum_filter, sum_congr rfl fun p _ ↦ show
        (if (⟨u, v, b⟩ : (I.deleteArc a).Arc) ∈ p.1.1.arrows then
          x k (deleteArcFeasiblePathEquiv I a k p).1 else 0) =
        hfun (deleteArcFeasiblePathEquiv I a k p).1 by
        simp only [hfun, mem_arrows_cgLowerWalkFromDelete_iff I p.1.1 b]; rfl,
      sum_deleteArc_feasiblePaths I a k hfun]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ ↦ by
      dsimp only [hfun]; split_ifs <;> [exact (hLP.2.2.2 k q).1; exact le_rfl]).trans
      ((sum_filter _ _).symm.trans_le (hLP.1 k _))
  · rw [sum_deleteArc_feasiblePaths,
      sum_filter_not_mem_eq _ _ _ fun q _ hq ↦ hx0 k q (not_not.mp hq)]; exact hLP.2.1 k

private lemma extend_deleteArc_of_pathLP {V K M : Type*} [Fintype V] [Fintype K]
    (I : NDSRInstance V K M) [DecidableRel I.graph.Adj] (a : I.Arc)
    [DecidableRel (I.deleteArc a).graph.Adj]
    {z' : TauCeti.Assignment (I.deleteArc a).graph.AdjHom ℝ}
    {x' : ∀ k, (I.deleteArc a).FeasiblePath k → ℝ}
    (hLP' : (I.deleteArc a).IsPathLPFeasible z' x') :
    let z : TauCeti.Assignment I.graph.AdjHom ℝ := by
      classical exact fun u v e ↦ if h : (⟨u, v, e⟩ : I.Arc) = a then 0 else z' (cgLiftAdj I e h)
    let x : ∀ k, I.FeasiblePath k → ℝ := by
      classical exact fun k q ↦
        if h : a ∉ q.1.1.arrows then x' k ((deleteArcFeasiblePathEquiv I a k).symm ⟨q, h⟩) else 0
    I.IsPathLPFeasible z x ∧ z a.2.2 = 0 ∧ I.pathObj z x = (I.deleteArc a).pathObj z' x' := by
  classical
  intro z x
  have hx_eq : ∀ k (p : (I.deleteArc a).FeasiblePath k),
      x k (deleteArcFeasiblePathEquiv I a k p).1 = x' k p := fun k p ↦ by
    dsimp only [x]; split_ifs with h
    · exact absurd h (deleteArcFeasiblePathEquiv I a k p).2
    · exact congrArg (x' k) ((deleteArcFeasiblePathEquiv I a k).symm_apply_apply p)
  have hx0 : ∀ k (q : I.FeasiblePath k), a ∈ q.1.1.arrows → x k q = 0 := fun k q hq ↦ by
    dsimp only [x]; simp [hq]
  have hza : z a.2.2 = 0 := by rcases a with ⟨u, v, e⟩; simp [z]
  have hagreeZ : ∀ ⦃u v : V⦄ (e : (I.deleteArc a).graph.AdjHom u v),
      z' e = z (cgUnliftAdj I e) := fun u v e ↦ by
    have hne : (⟨u, v, cgUnliftAdj I e⟩ : I.Arc) ≠ a := fun heq ↦
      cg_lower_walk_avoids_arc I ((TauCeti.ArrowWalk.nil u).cons e) (by
        change a ∈ ((TauCeti.ArrowWalk.nil u).cons (cgUnliftAdj I e)).arrows
        rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]; simp [heq])
    simp [z, hne, Subsingleton.elim (cgLiftAdj I (cgUnliftAdj I e) hne) e]
  refine ⟨⟨fun k u v b ↦ ?_, fun k ↦ ?_, fun u v b ↦ ?_, fun k q ↦ ?_⟩, hza,
    (pathObj_deleteArc_eq I a hza hagreeZ (fun k p ↦ (hx_eq k p).symm) hx0).symm⟩
  · by_cases hb : (⟨u, v, b⟩ : I.Arc) = a
    · rw [sum_eq_zero fun q hq ↦ hx0 k q (hb ▸ (mem_filter.mp hq).2), show z b = 0 by simp [z, hb]]
    · let g : I.FeasiblePath k → ℝ := fun q ↦ if ⟨u, v, b⟩ ∈ q.1.1.arrows then x k q else 0
      have hsub : ∀ p : (I.deleteArc a).FeasiblePath k,
          g (deleteArcFeasiblePathEquiv I a k p).1 =
            if (⟨u, v, cgLiftAdj I b hb⟩ : (I.deleteArc a).Arc) ∈ p.1.1.arrows then x' k p
              else 0 := fun p ↦ by
        have harr : (⟨u, v, cgLiftAdj I b hb⟩ : (I.deleteArc a).Arc) ∈ p.1.1.arrows ↔
            (⟨u, v, b⟩ : I.Arc) ∈ (deleteArcFeasiblePathEquiv I a k p).1.1.1.arrows := by
          change _ ↔ (⟨u, v, b⟩ : I.Arc) ∈ (cgLowerWalkFromDelete I p.1.1).arrows
          rw [mem_arrows_cgLowerWalkFromDelete_iff I p.1.1 (cgLiftAdj I b hb),
            Subsingleton.elim (cgUnliftAdj I (cgLiftAdj I b hb)) b]
        dsimp only [g]; simp only [harr, hx_eq]
      rw [sum_filter, ← sum_filter_not_mem_eq (I.feasiblePaths k) (fun q ↦ a ∉ q.1.1.arrows) g
          fun q _ hq ↦ by simp [g, hx0 k q (not_not.mp hq)],
        ← sum_deleteArc_feasiblePaths I a k g, sum_congr rfl fun p _ ↦ hsub p, ← sum_filter]
      exact (hLP'.1 k (cgLiftAdj I b hb)).trans_eq (by simp [z, hb])
  · rw [← sum_filter_not_mem_eq (I.feasiblePaths k) (fun q ↦ a ∉ q.1.1.arrows) (x k)
        fun q _ hq ↦ hx0 k q (not_not.mp hq),
      ← sum_deleteArc_feasiblePaths, sum_congr rfl fun p _ ↦ hx_eq k p]; exact hLP'.2.1 k
  · by_cases hb : (⟨u, v, b⟩ : I.Arc) = a <;> simp [z, hb, hLP'.2.2.1 _]
  · dsimp only [x]; split_ifs <;> [exact ⟨le_rfl, zero_le_one⟩; exact hLP'.2.2.2 k _]

/-- **Objective-preserving branching rule `z_a = 0` (LP relaxation).** -/
theorem branch_zero_pathObj_iff_deleteArc {V K M : Type*} [Fintype V] [Fintype K]
    (I : NDSRInstance V K M) [DecidableRel I.graph.Adj] (a : I.Arc)
    [DecidableRel (I.deleteArc a).graph.Adj] (B : ℝ) :
    (∃ z x, I.IsPathLPFeasible z x ∧ z a.2.2 = 0 ∧ I.pathObj z x = B) ↔
      ∃ z' x', (I.deleteArc a).IsPathLPFeasible z' x' ∧ (I.deleteArc a).pathObj z' x' = B := by
  refine ⟨fun ⟨z, x, hLP, hza, hobj⟩ ↦ ?_, fun ⟨z', x', hLP', hobj'⟩ ↦ ?_⟩
  · obtain ⟨hLP', hobj'⟩ := restrict_deleteArc_of_pathLP I a hLP hza
    exact ⟨_, _, hLP', hobj'.trans hobj⟩
  · obtain ⟨hLP, hza, hobj⟩ := extend_deleteArc_of_pathLP I a hLP'
    exact ⟨_, _, hLP, hza, hobj.trans hobj'⟩

/-- **Objective-preserving branching rule `z_a = 0` (Path ILP).** -/
theorem branch_zero_ilp_pathObj_iff_deleteArc {V K M : Type*} [Fintype V] [Fintype K]
    (I : NDSRInstance V K M) [DecidableRel I.graph.Adj] (a : I.Arc)
    [DecidableRel (I.deleteArc a).graph.Adj] (B : ℝ) :
    (∃ z x, I.IsPathILPFeasible z x ∧ z a.2.2 = 0 ∧ I.pathObj z x = B) ↔
      ∃ z' x', (I.deleteArc a).IsPathILPFeasible z' x' ∧ (I.deleteArc a).pathObj z' x' = B := by
  classical
  refine ⟨fun ⟨z, x, hILP, hza, hobj⟩ ↦ ?_, fun ⟨z', x', hILP', hobj'⟩ ↦ ?_⟩
  · obtain ⟨hLP', hobj'⟩ := restrict_deleteArc_of_pathLP I a hILP.to_isPathLPFeasible hza
    exact ⟨_, _, ⟨hLP'.1, hLP'.2.1, fun _ _ e ↦ hILP.2.2.1 _, fun k p ↦ hILP.2.2.2 k _⟩,
      hobj'.trans hobj⟩
  · obtain ⟨hLP, hza, hobj⟩ := extend_deleteArc_of_pathLP I a hILP'.to_isPathLPFeasible
    refine ⟨_, _, ⟨hLP.1, hLP.2.1, fun u v b ↦ ?_, fun k q ↦ ?_⟩, hza, hobj.trans hobj'⟩
    · by_cases hb : (⟨u, v, b⟩ : I.Arc) = a <;> simp [hb, hILP'.2.2.1 _]
    · split_ifs <;> [exact Or.inl rfl; exact hILP'.2.2.2 k _]
end ObjectiveBranchingZero
end NDSRInstance

section Erratum1AndGeneralBCSP

/-- For every constant `C : ℝ`, there exist `n ≥ 2` and a valid NDSR instance on `n` vertices
whose total path-based variable count `I.pathVarCount` strictly exceeds `C * 2^n`. -/
theorem erratum1_pathVarCount_exceeds_exp (C : ℝ) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (I : NDSRInstance (Fin n) Unit Unit) (_ : DecidableRel I.graph.Adj),
      I.source () ≠ I.sink () ∧ Nonempty (I.FeasiblePath ()) ∧
      C * (2 : ℝ) ^ n < (I.pathVarCount : ℝ) := by
  classical
  obtain ⟨n, hn, I, hne, hp, hC⟩ := erratum1_complete_digraph_exceeds_exp C
  refine ⟨n, hn, I, inferInstance, hne, hp, hC.trans_le ?_⟩
  rw [I.pathVarCount_eq, Fintype.univ_punit, sum_singleton]; exact_mod_cast Nat.le_add_left _ _

/-- **General single-commodity, single-metric NDSR-to-BCSP reduction (Path ILP).** -/
theorem singleCommodity_pathILP_iff_bcsp {V : Type*} [Fintype V]
    (I : NDSRInstance V Unit Unit) [DecidableRel I.graph.Adj] (hF : 0 ≤ I.activationCost) (B : ℝ) :
    (∃ z x, I.IsPathILPFeasible z x ∧ I.pathObj z x ≤ B) ↔
      ∃ p : I.FeasiblePath (), TauCeti.walkCost (I.activationCost + I.flowCost ()) p.1.1 ≤ B := by
  classical
  constructor
  · rintro ⟨z, x, hILP, hle⟩
    have hx_nn : ∀ p, 0 ≤ x () p := fun p ↦ (hILP.2.2.2 () p).elim (·.ge) (fun h ↦ by linarith)
    obtain ⟨p₀, hp₀_mem, hp₀_one⟩ : ∃ p ∈ I.feasiblePaths (), x () p = 1 := by
      by_contra hnone; push Not at hnone
      linarith [hILP.2.1 (), sum_eq_zero fun p hp ↦ (hILP.2.2.2 () p).resolve_right (hnone p hp)]
    have hx0 : ∀ p ≠ p₀, x () p = 0 := fun p hpne ↦ (hILP.2.2.2 () p).resolve_right fun hp1 ↦ by
      have h2 : (2 : ℝ) = ∑ q ∈ ({p₀, p} : Finset (I.FeasiblePath ())), x () q := by
        rw [Finset.sum_pair hpne.symm, hp₀_one, hp1]; norm_num
      have hle2 : ∑ q ∈ ({p₀, p} : Finset (I.FeasiblePath ())), x () q ≤
          ∑ q ∈ I.feasiblePaths (), x () q :=
        sum_le_sum_of_subset_of_nonneg (fun q _ ↦ I.mem_feasiblePaths () q) fun q _ _ ↦ hx_nn q
      linarith [hILP.2.1 ()]
    have hact_le :
        TauCeti.walkCost I.activationCost p₀.1.1 ≤ TauCeti.assignmentCost I.activationCost z := by
      rw [show TauCeti.walkCost I.activationCost p₀.1.1 =
          TauCeti.assignmentCost I.activationCost (TauCeti.walkAssignment p₀.1.1 (1 : ℝ)) by
          rw [TauCeti.assignmentCost_walkAssignment, one_smul],
        TauCeti.assignmentCost_def, TauCeti.assignmentCost_def]
      refine sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ sum_le_sum fun e _ ↦
        mul_le_mul_of_nonneg_right ?_ (hF u v e)
      by_cases ha : (⟨u, v, e⟩ : I.Arc) ∈ p₀.1.1.arrows
      · rw [TauCeti.walkAssignment_eq_of_mem p₀.1.2.nodup_arrows 1 ha]
        have h1 : (1 : ℝ) ≤ ∑ p ∈ (I.feasiblePaths ()).filter
            (fun p ↦ (⟨u, v, e⟩ : I.Arc) ∈ p.1.1.arrows), x () p := by
          simpa [hp₀_one] using single_le_sum (f := x ())
            (fun p _ ↦ hx_nn p) (mem_filter.mpr ⟨hp₀_mem, ha⟩)
        exact h1.trans ((I.isPathLinking_def z x).mp hILP.1 () e)
      · rw [TauCeti.walkAssignment_eq_zero_of_notMem p₀.1.1 1 ha]
        exact (hILP.2.2.1 e).elim (·.ge) (·.symm ▸ zero_le_one)
    have hflow_eq : (∑ k : Unit, ∑ p ∈ I.feasiblePaths k, I.pathFlowCost k p * x k p) =
        TauCeti.walkCost (I.flowCost ()) p₀.1.1 := by
      rw [Fintype.univ_punit, sum_singleton, sum_eq_single p₀
        (fun p _ hpne ↦ by rw [hx0 p hpne, mul_zero]) (fun h ↦ absurd hp₀_mem h),
        hp₀_one, mul_one, I.pathFlowCost_def]
    exact ⟨p₀, by rw [TauCeti.walkCost_add]; linarith [I.pathObj_def z x]⟩
  · rintro ⟨p₀, hp₀_le⟩
    let z := TauCeti.walkAssignment p₀.1.1 (1 : ℝ)
    let x : ∀ k : Unit, I.FeasiblePath k → ℝ := fun _ p ↦ if p = p₀ then 1 else 0
    have hz_eq : ∀ ⦃u v : V⦄ (a : I.graph.AdjHom u v),
        z a = if (⟨u, v, a⟩ : I.Arc) ∈ p₀.1.1.arrows then 1 else 0 := fun u v a ↦ by
      dsimp only [z]; split_ifs with ha
      · exact TauCeti.walkAssignment_eq_of_mem p₀.1.2.nodup_arrows 1 ha
      · exact TauCeti.walkAssignment_eq_zero_of_notMem p₀.1.1 1 ha
    refine ⟨z, x, ⟨fun k u v a ↦ ?_, fun k ↦ ?_, fun u v a ↦ ?_, fun _ p ↦ ?_⟩, ?_⟩
    · obtain rfl : k = () := Subsingleton.elim k ()
      rw [sum_filter, sum_eq_single p₀]
      · dsimp [x]; rw [hz_eq]; split_ifs <;> simp
      · intro p _ hpne; simp [x, hpne]
      · exact fun h ↦ absurd (I.mem_feasiblePaths () p₀) h
    · obtain rfl : k = () := Subsingleton.elim k ()
      rw [sum_eq_single p₀] <;> simp [x, I.mem_feasiblePaths]
    · rw [hz_eq]; split_ifs <;> simp
    · dsimp [x]; split_ifs <;> simp
    · rw [I.pathObj_def, show TauCeti.assignmentCost I.activationCost z =
          TauCeti.walkCost I.activationCost p₀.1.1 by
          dsimp only [z]; rw [TauCeti.assignmentCost_walkAssignment, one_smul],
        show (∑ k : Unit, ∑ p ∈ I.feasiblePaths k, I.pathFlowCost k p * x k p) =
          TauCeti.walkCost (I.flowCost ()) p₀.1.1 by
          rw [Fintype.univ_punit, sum_singleton, sum_eq_single p₀ (fun p _ hpne ↦ by simp [x, hpne])
            (fun h ↦ absurd (I.mem_feasiblePaths () p₀) h)]; simp [x, I.pathFlowCost_def],
        ← TauCeti.walkCost_add]
      exact hp₀_le

/-- **General single-commodity, single-metric NDSR-to-BCSP reduction (Arc-Flow ILP).** -/
theorem singleCommodity_arcILP_iff_bcsp {V : Type*} [Fintype V] [DecidableEq V]
    (I : NDSRInstance V Unit Unit) [DecidableRel I.graph.Adj]
    (hF : 0 ≤ I.activationCost) (hc : 0 ≤ I.flowCost ()) (hw : 0 ≤ I.weight () ()) (B : ℝ) :
    (∃ z y, I.IsArcILPFeasible z y ∧ I.arcObj z y ≤ B) ↔
      ∃ p : I.FeasiblePath (), TauCeti.walkCost (I.activationCost + I.flowCost ()) p.1.1 ≤ B := by
  refine Iff.trans ⟨fun ⟨z, y, hILP, hle⟩ ↦ ?_, fun ⟨z, x, hILP, hle⟩ ↦ ?_⟩
    (singleCommodity_pathILP_iff_bcsp I hF B)
  · obtain ⟨x, hxILP, hobj⟩ := I.exists_isPathILPFeasible_of_isArcILPFeasible
      (fun k ↦ Subsingleton.elim k () ▸ hc)
      (fun k m ↦ Subsingleton.elim k () ▸ Subsingleton.elim m () ▸ hw) hILP
    exact ⟨z, x, hxILP, hobj.trans hle⟩
  · obtain ⟨harc, hobj⟩ := hILP.to_isArcILPFeasible
    exact ⟨z, I.toArcFlow x, harc, hobj.le.trans hle⟩
end Erratum1AndGeneralBCSP

section Figure2ArcILPAndLookahead

/-- **Figure 2 Arc-ILP lower bound (`NDSR_Paper.tex` line 685).** -/
theorem fig2_arcILP_obj_ge (z : TauCeti.Assignment fig2Instance.graph.AdjHom ℝ)
    (y : Fin 3 → TauCeti.Assignment fig2Instance.graph.AdjHom ℝ)
    (h : fig2Instance.IsArcILPFeasible z y) : (2 : ℝ) ≤ fig2Instance.arcObj z y := by
  obtain ⟨x, hxILP, hobj⟩ := fig2Instance.exists_isPathILPFeasible_of_isArcILPFeasible
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_rfl) h
  exact (fig2_pathILP_obj_ge hxILP).trans hobj

private def lookaheadGraph : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)

private def lookaheadInstance : NDSRInstance (Fin 4) Unit Unit where
  graph := lookaheadGraph; source _ := 0; sink _ := 3; activationCost _ _ _ := 1
  flowCost _ _ _ _ := 1; weight _ _ u v _ := if u = 2 ∧ v = 3 then 2 else 1; limit _ _ := 2

private instance : DecidableRel lookaheadInstance.graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)))

private lemma lookahead_walkCost_ge_two_of_2_3
    (w : TauCeti.ArrowWalk lookaheadInstance.graph.AdjHom 2 3) :
    2 ≤ TauCeti.walkCost (lookaheadInstance.weight () ()) w := by
  cases w with
  | @cons u _ q e =>
    have hu : u = 1 ∨ u = 2 := by fin_cases u <;> first | exact absurd e.down (by decide) | simp
    rcases hu with rfl | rfl
    · cases q with
      | @cons y _ q' e' =>
        have hy : y = 0 := by fin_cases y <;> first | exact absurd e'.down (by decide) | rfl
        subst hy
        cases q' with | @cons z _ _ e'' => exact absurd e''.down (by fin_cases z <;> decide)
    · rw [TauCeti.walkCost_cons]
      have hnn : 0 ≤ TauCeti.walkCost (lookaheadInstance.weight () ()) q :=
        lookaheadInstance.walkCost_nonneg_of_nonneg
          (fun _ _ _ ↦ by dsimp [lookaheadInstance]; split_ifs <;> norm_num) q
      have hw23 : lookaheadInstance.weight () () e = 2 := by dsimp [lookaheadInstance]
      linarith

/-- **Algorithm 1 lookahead witness (`NDSR_Paper.tex` lines 594–599).** -/
theorem allPaths_lookahead_witness :
    ∃ (I : NDSRInstance (Fin 4) Unit Unit) (_ : DecidableRel I.graph.Adj)
      (sTerm : I.AllPathsState ()) (ℓ_pruned : I.PathLabel ()),
      I.source () ≠ I.sink () ∧ (∀ m, 0 ≤ I.weight () m) ∧ Nonempty (I.FeasiblePath ()) ∧
      I.AllPathsReachable true (I.initialAllPathsState ()) sTerm ∧ sTerm.activeNodes = ∅ ∧
      Nonempty ({ℓ : I.PathLabel () // ℓ ∈ (sTerm.marked ∪ sTerm.unmarked).filter
        (fun ℓ ↦ ℓ.vertex = I.sink ())} ≃ I.FeasiblePath ()) ∧
      I.IsLabelFeasible ℓ_pruned ∧ ¬ I.IsLookaheadFeasible ℓ_pruned ∧
      ℓ_pruned ∈ I.allPathsCandidates false {I.initialLabel ()} ∧
      ℓ_pruned ∉ I.allPathsCandidates true {I.initialLabel ()} ∧
      ℓ_pruned ∉ sTerm.marked ∪ sTerm.unmarked := by
  let e01 : lookaheadInstance.graph.AdjHom 0 1 := ⟨by decide⟩
  let e13 : lookaheadInstance.graph.AdjHom 1 3 := ⟨by decide⟩
  let e02 : lookaheadInstance.graph.AdjHom 0 2 := ⟨by decide⟩
  let e23 : lookaheadInstance.graph.AdjHom 2 3 := ⟨by decide⟩
  let w013 : TauCeti.ArrowWalk lookaheadInstance.graph.AdjHom
      (lookaheadInstance.source ()) (lookaheadInstance.sink ()) :=
    ((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons e01).cons e13
  have hw013 : Nonempty (lookaheadInstance.FeasiblePath ()) :=
    ⟨⟨⟨w013, by rw [TauCeti.ArrowWalk.isPath_def]; decide⟩, fun _ ↦ by
      change TauCeti.walkCost (lookaheadInstance.weight () ())
        (((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons e01).cons e13) ≤ 2
      rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_nil]
      dsimp [lookaheadInstance]; norm_num⟩⟩
  let ℓ₀ := lookaheadInstance.initialLabel ()
  have hv02 : (2 : Fin 4) ∉ ℓ₀.path.1.vertices := by change (2 : Fin 4) ∉ [(0 : Fin 4)]; decide
  let ℓ₀₂ := lookaheadInstance.extendLabel ℓ₀ e02 hv02
  have hw : ∀ m : Unit, 0 ≤ lookaheadInstance.weight () m := fun _ _ _ _ ↦ by
    dsimp [lookaheadInstance]; split_ifs <;> norm_num
  have huse02 : lookaheadInstance.labelUsage () ℓ₀₂ () = 1 := by
    erw [NDSRInstance.labelUsage_extendLabel, NDSRInstance.labelUsage_initialLabel]
    dsimp [ℓ₀, lookaheadInstance]; norm_num
  have hfeas02 : lookaheadInstance.IsLabelFeasible ℓ₀₂ := fun _ ↦ by
    rw [huse02]; change (1 : ℝ) ≤ 2; norm_num
  have hnla02 : ¬ lookaheadInstance.IsLookaheadFeasible ℓ₀₂ := fun hla ↦ by
    have h0 := hla ()
    change TauCeti.shortestPathCompletion (lookaheadInstance.weight () ()) 2 3 +
      (lookaheadInstance.labelUsage () ℓ₀₂ () : WithTop ℝ) ≤ ((2 : ℝ) : WithTop ℝ) at h0
    rw [huse02] at h0
    obtain ⟨q, hq⟩ := TauCeti.exists_simplePath_walkCost_eq_shortestPathCompletion (hw ())
      ⟨(TauCeti.ArrowWalk.nil 2).cons e23⟩
    rw [← hq, ← WithTop.coe_add, WithTop.coe_le_coe] at h0
    linarith [lookahead_walkCost_ge_two_of_2_3 q.1]
  obtain ⟨sTerm, hr, hterm, hinv⟩ := lookaheadInstance.exists_terminal_allPathsState true ()
  refine ⟨lookaheadInstance, inferInstance, sTerm, ℓ₀₂, by decide, hw, hw013, hr, hterm,
    ⟨lookaheadInstance.allPaths_sound_and_complete true hw (Or.inl (by decide)) hinv hterm⟩,
    hfeas02, hnla02, ?_, fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · exact (lookaheadInstance.mem_allPathsCandidates_iff false {ℓ₀} ℓ₀₂).mpr
      ⟨ℓ₀, mem_singleton_self _, 2, e02, hv02, rfl, hfeas02, fun h ↦ by cases h⟩
  · obtain ⟨_, _, _, _, _, heq, _, hla⟩ :=
      (lookaheadInstance.mem_allPathsCandidates_iff true {ℓ₀} ℓ₀₂).mp hmem
    exact hnla02 (heq ▸ hla rfl)
  · rcases hinv.sound ℓ₀₂ hmem with h0 | ⟨_, hla⟩
    · have hv20 : (2 : Fin 4) = 0 := congrArg NDSRInstance.PathLabel.vertex h0
      exact absurd hv20 (by decide)
    · exact hnla02 (hla rfl)
end Figure2ArcILPAndLookahead

section EndToEndPricingBridges

/-- **BCSP pricing label-cost identity.** -/
theorem bestPath_pricing_eq_reducedCost {V K M : Type*} [DecidableEq V] (I : NDSRInstance V K M)
    (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (k : K) (ℓ : I.PathLabel k) (ht : ℓ.vertex = I.sink k)
    (hfeas : I.IsPathFeasible k (I.toSimplePath ℓ ht)) :
    I.labelCost (pricingArcCost I γ k) ℓ - ρ k =
      reducedCost I γ ρ k ⟨I.toSimplePath ℓ ht, hfeas⟩ := by
  rw [reducedCost_eq_walkCost_sub, I.labelCost_toSimplePath]

/-- **Column-generation pricing step via repaired Algorithm 2.** -/
theorem bestPath_pricing_step {V K M : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    [DecidableEq K] (I : NDSRInstance V K M) [DecidableRel I.graph.Adj]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (θ : I.Arc → ℝ)
    (hdual : LinearProgramming.IsIneqDualFeasible (rmpMatrix I tildeP) (rmpCost I tildeP)
      (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ))) (k : K) (hc : 0 ≤ I.flowCost k)
    (hw : ∀ m : M, 0 ≤ I.weight k m) (hne : I.source k ≠ I.sink k)
    (hne_path : (I.feasiblePaths k).Nonempty) :
    ∃ (sTerm : I.BestPathState k) (ℓ_opt : I.PathLabel k)
      (hℓ_opt : ℓ_opt ∈ sTerm.unmarked.filter (fun ℓ ↦ ℓ.vertex = I.sink k))
      (hfeas_opt : I.IsPathFeasible k (I.toSimplePath ℓ_opt (mem_filter.mp hℓ_opt).2)),
      I.BestPathReachable (pricingArcCost I γ k) (I.initialBestPathState k) sTerm ∧
      sTerm.activeNodes = ∅ ∧
      (∀ (ℓ : I.PathLabel k) (hℓ : ℓ ∈ sTerm.unmarked.filter (fun ℓ ↦ ℓ.vertex = I.sink k)),
        I.IsPathFeasible k (I.toSimplePath ℓ (mem_filter.mp hℓ).2)) ∧
      (let p : I.FeasiblePath k := ⟨I.toSimplePath ℓ_opt (mem_filter.mp hℓ_opt).2, hfeas_opt⟩
       (reducedCost I γ ρ k p < 0 ∧ p ∉ tildeP k) ∨
       (∀ q : I.FeasiblePath k, 0 ≤ reducedCost I γ ρ k q)) := by
  obtain ⟨_, hrc_tilde, hγ, _, _⟩ := (isIneqDualFeasible_rmp_iff I γ ρ θ).mp hdual
  obtain ⟨sTerm, hr, hterm, hsound, ℓ_opt, hℓ_opt, hfeas_opt, hmin⟩ :=
    I.bestPath_sound_and_optimal (pricingArcCost I γ k)
      (fun u v e ↦ add_nonneg (hc u v e) (hγ k (I.toArc e))) hw hne hne_path
  refine ⟨sTerm, ℓ_opt, hℓ_opt, hfeas_opt, hr, hterm, hsound, ?_⟩
  dsimp only; set p : I.FeasiblePath k := ⟨I.toSimplePath ℓ_opt (mem_filter.mp hℓ_opt).2, hfeas_opt⟩
  rcases lt_or_ge (reducedCost I γ ρ k p) 0 with hlt | hge
  · exact Or.inl ⟨hlt, fun hp_mem ↦ hlt.not_ge (hrc_tilde k p hp_mem)⟩
  · refine Or.inr fun q ↦ ?_
    rw [reducedCost_eq_walkCost_sub] at hge ⊢
    exact hge.trans (sub_le_sub_right (hmin q (I.mem_feasiblePaths k q)) _)

private lemma nonneg_limit_of_rmp {V K M : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] (I : NDSRInstance V K M) [DecidableRel I.graph.Adj]
    {tildeP : ∀ k, Finset (I.FeasiblePath k)} {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalFeasible (rmpMatrix I tildeP) (rmpRhs I) v)
    (hw : ∀ k m, 0 ≤ I.weight k m) (k : K) (m : M) : 0 ≤ I.limit k m := by
  have hdem := ((isIneqPrimalFeasible_rmp_iff I v).mp hv).2.1 k
  by_contra! hlim
  have hempty : IsEmpty {p : I.FeasiblePath k // p ∈ tildeP k} :=
    ⟨fun p ↦ absurd (I.nonneg_limit_of_nonempty_feasiblePath (hw k) ⟨p.1⟩ m) hlim.not_ge⟩
  simp at hdem; linarith

private lemma walkCost_ge_of_bestPath {V K M : Type*} [Fintype V] [DecidableEq V]
    (I : NDSRInstance V K M) [DecidableRel I.graph.Adj] (k : K)
    (arcCost : TauCeti.Assignment I.graph.AdjHom ℝ) (hc : 0 ≤ arcCost)
    (hw : ∀ m : M, 0 ≤ I.weight k m) (hne : I.source k ≠ I.sink k)
    (hlim : ∀ m : M, 0 ≤ I.limit k m) {sTerm : I.BestPathState k}
    (hr : I.BestPathReachable arcCost (I.initialBestPathState k) sTerm)
    (hterm : sTerm.activeNodes = ∅) (r : ℝ)
    (hsink : ∀ ℓ ∈ sTerm.unmarked.filter (fun ℓ ↦ ℓ.vertex = I.sink k),
      r ≤ I.labelCost arcCost ℓ) (q : I.FeasiblePath k) :
    r ≤ TauCeti.walkCost arcCost q.1.1 := by
  obtain ⟨ℓ, hℓ, hcost, _⟩ := I.bestPath_complete_optimal arcCost hc hw hne
    (I.bestPathReachable_preserves_inv arcCost hlim hr) hterm q
  exact (hsink ℓ hℓ).trans hcost

/-- **End-to-end column-generation optimality via repaired Algorithm 2.** -/
theorem columnGeneration_bestPath_optimal {V K M : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] (I : NDSRInstance V K M) [DecidableRel I.graph.Adj]
    (hc : ∀ k, 0 ≤ I.flowCost k) (hw : ∀ k m, 0 ≤ I.weight k m) (hne : ∀ k, I.source k ≠ I.sink k)
    {tildeP : ∀ k, Finset (I.FeasiblePath k)} {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalOptimal (rmpMatrix I tildeP) (rmpRhs I)
      (rmpCost I tildeP) v)
    {γ : K → I.Arc → ℝ} {ρ : K → ℝ} {θ : I.Arc → ℝ}
    (hdual : LinearProgramming.IsIneqDualFeasible (rmpMatrix I tildeP) (rmpCost I tildeP)
      (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)))
    (hgap : rmpCost I tildeP ⬝ᵥ v = (∑ k : K, ρ k) - ∑ a : I.Arc, θ a)
    (sTerm : ∀ k, I.BestPathState k)
    (hr : ∀ k, I.BestPathReachable (pricingArcCost I γ k) (I.initialBestPathState k) (sTerm k))
    (hterm : ∀ k, (sTerm k).activeNodes = ∅)
    (hsink : ∀ k, ∀ ℓ ∈ (sTerm k).unmarked.filter (fun ℓ ↦ ℓ.vertex = I.sink k),
      ρ k ≤ I.labelCost (pricingArcCost I γ k) ℓ) :
    ∃ x_norm : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ,
      I.IsPathLPFeasible (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ∧
      I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) = rmpCost I tildeP ⬝ᵥ v ∧
      ∀ z' x', I.IsPathLPFeasible z' x' →
        I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ≤ I.pathObj z' x' := by
  obtain ⟨_, _, hγ, _, _⟩ := (isIneqDualFeasible_rmp_iff I γ ρ θ).mp hdual
  refine rmp_stopping_criterion_optimal I hc hv hdual hgap fun k q ↦ ?_
  rw [reducedCost_nonneg_iff]
  exact walkCost_ge_of_bestPath I k (pricingArcCost I γ k)
    (fun u v e ↦ add_nonneg (hc k u v e) (hγ k (I.toArc e))) (hw k) (hne k)
    (nonneg_limit_of_rmp I hv.isIneqPrimalFeasible hw k) (hr k) (hterm k) (ρ k) (hsink k) q

/-- **End-to-end cut-augmented column-generation optimality via repaired Algorithm 2.** -/
theorem cutRMP_bestPath_optimal {V K M : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] (I : NDSRInstance V K M) [DecidableRel I.graph.Adj]
    {ι : Type*} [Fintype ι] (cuts : ι → ValidCut I) (hc : ∀ k, 0 ≤ I.flowCost k)
    (hw : ∀ k m, 0 ≤ I.weight k m) (hne : ∀ k, I.source k ≠ I.sink k)
    {tildeP : ∀ k, Finset (I.FeasiblePath k)} {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalOptimal (cutRMPMatrix I cuts tildeP) (cutRMPRhs I cuts)
      (rmpCost I tildeP) v)
    {γ : K → I.Arc → ℝ} {ρ : K → ℝ} {θ : I.Arc → ℝ} {φ : ι → ℝ}
    (hdual : LinearProgramming.IsIneqDualFeasible (cutRMPMatrix I cuts tildeP) (rmpCost I tildeP)
      (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) φ))
    (hgap : rmpCost I tildeP ⬝ᵥ v =
      ((∑ k : K, ρ k) - ∑ a : I.Arc, θ a) + ∑ c : ι, (cuts c).rhs * φ c)
    (sTerm : ∀ k, I.BestPathState k)
    (hr : ∀ k, I.BestPathReachable (cutPricingArcCost I cuts γ φ k)
      (I.initialBestPathState k) (sTerm k)) (hterm : ∀ k, (sTerm k).activeNodes = ∅)
    (hsink : ∀ k, ∀ ℓ ∈ (sTerm k).unmarked.filter (fun ℓ ↦ ℓ.vertex = I.sink k),
      ρ k ≤ I.labelCost (cutPricingArcCost I cuts γ φ k) ℓ) :
    ∃ x_norm : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ,
      I.IsPathLPFeasible (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ∧
      (∀ c : ι, SatisfiesPathCut I (cuts c) (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm)) ∧
      I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) = rmpCost I tildeP ⬝ᵥ v ∧
      ∀ z' x', I.IsPathLPFeasible z' x' → (∀ c : ι, SatisfiesPathCut I (cuts c) z' x') →
        I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ≤ I.pathObj z' x' := by
  obtain ⟨_, _, hγ, _, _, hφ⟩ := (isIneqDualFeasible_cutRMP_iff I cuts γ ρ θ φ).mp hdual
  have hv_rmp := ((isIneqPrimalFeasible_cutRMP_iff I cuts v).mp hv.isIneqPrimalFeasible).1
  refine cutRMP_stopping_criterion_optimal I cuts hc hv hdual hgap fun k q ↦ ?_
  rw [cutReducedCost_nonneg_iff]
  refine walkCost_ge_of_bestPath I k (cutPricingArcCost I cuts γ φ k)
    (fun u v e ↦ ?_) (hw k) (hne k) (nonneg_limit_of_rmp I hv_rmp hw k)
    (hr k) (hterm k) (ρ k) (hsink k) q
  rw [cutPricingArcCost_apply]
  refine add_nonneg (add_nonneg (hc k u v e) (hγ k (I.toArc e))) (sum_nonneg fun c _ ↦ ?_)
  split_ifs <;> [exact hφ c; exact le_rfl]

/-- **End-to-end `z_{a₀} = 0` branched column-generation optimality via repaired Algorithm 2.** -/
theorem branchZeroRMP_deleteArc_bestPath_optimal {V K M : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] (I : NDSRInstance V K M) [DecidableRel I.graph.Adj]
    (hc : ∀ k, 0 ≤ I.flowCost k) (hw : ∀ k m, 0 ≤ I.weight k m)
    (hne : ∀ k, I.source k ≠ I.sink k) (a₀ : I.Arc) [DecidableRel (I.deleteArc a₀).graph.Adj]
    {tildeP : ∀ k, Finset (I.FeasiblePath k)} {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalOptimal (branchZeroRMPMatrix I {a₀} tildeP)
      (branchZeroRMPRhs I {a₀}) (rmpCost I tildeP) v)
    {γ : K → I.Arc → ℝ} {ρ : K → ℝ} {θ : I.Arc → ℝ} {ν : ({a₀} : Finset I.Arc) → ℝ}
    (hdual : LinearProgramming.IsIneqDualFeasible (branchZeroRMPMatrix I {a₀} tildeP)
      (rmpCost I tildeP) (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) ν))
    (hgap : rmpCost I tildeP ⬝ᵥ v = (∑ k : K, ρ k) - ∑ a : I.Arc, θ a)
    (sTerm : ∀ k, (I.deleteArc a₀).BestPathState k)
    (hr : ∀ k, (I.deleteArc a₀).BestPathReachable
      (pricingArcCost (I.deleteArc a₀) (restrictGammaDeleteArc I a₀ γ) k)
      ((I.deleteArc a₀).initialBestPathState k) (sTerm k)) (hterm : ∀ k, (sTerm k).activeNodes = ∅)
    (hsink : ∀ k, ∀ ℓ ∈ (sTerm k).unmarked.filter
      (fun ℓ ↦ ℓ.vertex = (I.deleteArc a₀).sink k),
      ρ k ≤ (I.deleteArc a₀).labelCost
        (pricingArcCost (I.deleteArc a₀) (restrictGammaDeleteArc I a₀ γ) k) ℓ) :
    ∃ x_norm : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ,
      I.IsPathLPFeasible (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ∧
      rmpZ I tildeP v a₀.2.2 = 0 ∧
      I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) = rmpCost I tildeP ⬝ᵥ v ∧
      ∀ z' x', I.IsPathLPFeasible z' x' → z' a₀.2.2 = 0 →
        I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ≤ I.pathObj z' x' := by
  obtain ⟨_, _, hγ, _, _, _⟩ := (isIneqDualFeasible_branchZeroRMP_iff I {a₀} γ ρ θ ν).mp hdual
  have hv_rmp := ((isIneqPrimalFeasible_branchZeroRMP_iff I {a₀} v).mp hv.isIneqPrimalFeasible).1
  refine branchZeroRMP_single_deleteArc_stopping_criterion_optimal
    I hc a₀ hv hdual hgap fun k p' ↦ ?_
  rw [reducedCost_nonneg_iff]
  refine walkCost_ge_of_bestPath (I.deleteArc a₀) k
    (pricingArcCost (I.deleteArc a₀) (restrictGammaDeleteArc I a₀ γ) k)
    (fun u w e ↦ by rw [pricingArcCost_apply]; exact add_nonneg (hc k _ _ _) (hγ k _))
    (fun m u w e ↦ hw k m _ _ _) (hne k)
    (nonneg_limit_of_rmp I hv_rmp hw k) (hr k) (hterm k) (ρ k) (hsink k) p'

/-- **End-to-end `z_a = 1` branched column-generation optimality via repaired Algorithm 2.** -/
theorem branchOneRMP_bestPath_optimal {V K M : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] (I : NDSRInstance V K M) [DecidableRel I.graph.Adj]
    (hc : ∀ k, 0 ≤ I.flowCost k) (hw : ∀ k m, 0 ≤ I.weight k m)
    (hne : ∀ k, I.source k ≠ I.sink k) (S₁ : Finset I.Arc)
    {tildeP : ∀ k, Finset (I.FeasiblePath k)} {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalOptimal (branchOneRMPMatrix I S₁ tildeP)
      (branchOneRMPRhs I S₁) (rmpCost I tildeP) v)
    {γ : K → I.Arc → ℝ} {ρ : K → ℝ} {θ : I.Arc → ℝ} {μ : S₁ → ℝ}
    (hdual : LinearProgramming.IsIneqDualFeasible (branchOneRMPMatrix I S₁ tildeP)
      (rmpCost I tildeP) (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) μ))
    (hgap : rmpCost I tildeP ⬝ᵥ v = ((∑ k : K, ρ k) - ∑ a : I.Arc, θ a) + ∑ a : S₁, μ a)
    (sTerm : ∀ k, I.BestPathState k)
    (hr : ∀ k, I.BestPathReachable (pricingArcCost I γ k) (I.initialBestPathState k) (sTerm k))
    (hterm : ∀ k, (sTerm k).activeNodes = ∅)
    (hsink : ∀ k, ∀ ℓ ∈ (sTerm k).unmarked.filter (fun ℓ ↦ ℓ.vertex = I.sink k),
      ρ k ≤ I.labelCost (pricingArcCost I γ k) ℓ) :
    ∃ x_norm : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ,
      I.IsPathLPFeasible (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ∧
      (∀ a ∈ S₁, rmpZ I tildeP v a.2.2 = 1) ∧
      I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) = rmpCost I tildeP ⬝ᵥ v ∧
      ∀ z' x', I.IsPathLPFeasible z' x' → (∀ a ∈ S₁, z' a.2.2 = 1) →
        I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ≤ I.pathObj z' x' := by
  obtain ⟨_, _, hγ, _, _, _⟩ := (isIneqDualFeasible_branchOneRMP_iff I S₁ γ ρ θ μ).mp hdual
  have hv_rmp := ((isIneqPrimalFeasible_branchOneRMP_iff I S₁ v).mp hv.isIneqPrimalFeasible).1
  refine branchOneRMP_stopping_criterion_optimal I hc S₁ hv hdual hgap fun k q ↦ ?_
  rw [reducedCost_nonneg_iff]
  exact walkCost_ge_of_bestPath I k (pricingArcCost I γ k)
    (fun u w e ↦ add_nonneg (hc k u w e) (hγ k (I.toArc e))) (hw k) (hne k)
    (nonneg_limit_of_rmp I hv_rmp hw k) (hr k) (hterm k) (ρ k) (hsink k) q

end EndToEndPricingBridges
end Papers.arxiv_2107_01101

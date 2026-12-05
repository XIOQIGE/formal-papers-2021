module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Yang, Prasanna Balaprakash, Sven
   Leyffer, "Modeling Design and Control Problems Involving Neural Network Surrogates",
   arXiv:2111.10489, https://arxiv.org/abs/2111.10489. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Papers.arxiv_2111_10489.FeedforwardNet

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Adversarial Attack Generation and Offshore Oil Well Flow Networks

This module formalizes the remaining two surrogate optimization applications from Sections 2.2 and
2.3 of Dominic Yang, Prasanna Balaprakash, and Sven Leyffer, *Modeling Design and Control Problems
Involving Neural Network Surrogates* (`arXiv:2111.10489v1`):

1. **Adversarial classification attacks**: exact linearization of confident softmax ratio
   constraints $\mathrm{softmax}(y)_l / \mathrm{softmax}(y)_i \ge \alpha$ into linear logit
   constraints $y_l \ge y_i + \log \alpha$ ($\alpha > 0$), equivalence of
   `IsAdversarialSoftmaxFeasible` and `IsAdversarialLogitFeasible`, and a concrete feasible
   witness.
2. **Offshore oil well flow networks**: `OilWellPhase`, `OilWellNetwork`, `IsOilWellFeasible`,
   `oilWellTotalOilObjective`, active/inactive switching consequences, and a concrete
   non-degenerate feasible witness with active and inactive discrete pipelines.

## Main declarations

* `Papers.arxiv_2111_10489.softmax_div_ge_iff_exp_sub_ge`,
  `Papers.arxiv_2111_10489.exp_sub_ge_iff_ge_add_log`,
  `Papers.arxiv_2111_10489.softmax_div_ge_iff_ge_add_log`,
  `Papers.arxiv_2111_10489.IsAdversarialSoftmaxFeasible`,
  `Papers.arxiv_2111_10489.IsAdversarialLogitFeasible`,
  `Papers.arxiv_2111_10489.isAdversarialSoftmaxFeasible_iff_logit`,
  `Papers.arxiv_2111_10489.exists_concrete_adversarial_feasible`.
* `Papers.arxiv_2111_10489.OilWellPhase`, `Papers.arxiv_2111_10489.OilWellNetwork`,
  `OilWellNetwork.evalRiserPressure`, `OilWellNetwork.evalWellOilRate`,
  `Papers.arxiv_2111_10489.oilWellTotalOilObjective`,
  `Papers.arxiv_2111_10489.IsOilWellFeasible`,
  `IsOilWellFeasible.deltaP_eq_of_active`, `IsOilWellFeasible.flow_bounds_of_active`,
  `IsOilWellFeasible.flow_eq_zero_of_inactive`,
  `Papers.arxiv_2111_10489.exists_concrete_oilWellNetwork_feasible`.

## Source correspondence

* Section 2.2 (`modeling.tex`, lines 150–181), ``,
  ``: `softmax_div_ge_iff_exp_sub_ge`, `exp_sub_ge_iff_ge_add_log`,
  `softmax_div_ge_iff_ge_add_log`, `IsAdversarialSoftmaxFeasible`,
  `IsAdversarialLogitFeasible`, `isAdversarialSoftmaxFeasible_iff_logit`,
  `exists_concrete_adversarial_feasible`.
* Section 2.3 (`modeling.tex`, lines 187–241), ``,
  ``, ``, ``, ``,
  ``, ``, ``, ``,
  ``, ``: `OilWellPhase`, `OilWellNetwork`, `IsOilWellFeasible`,
  `oilWellTotalOilObjective`, `IsOilWellFeasible.deltaP_eq_of_active`,
  `IsOilWellFeasible.flow_bounds_of_active`, `IsOilWellFeasible.flow_eq_zero_of_inactive`,
  `exists_concrete_oilWellNetwork_feasible`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set

namespace Papers.arxiv_2111_10489

/-! ### 1. Adversarial Attack Generation and Softmax Logit Linearization -/

section AdversarialAttack

/-- Ratio identity for `Finset.univ.softmax`: on `Fin n`, `softmax y l / softmax y i ≥ α` is
equivalent to `Real.exp (y l - y i) ≥ α`. -/
theorem softmax_div_ge_iff_exp_sub_ge {n : ℕ} (y : Fin n → ℝ) (l i : Fin n) {α : ℝ} :
    Finset.univ.softmax y l / Finset.univ.softmax y i ≥ α ↔ Real.exp (y l - y i) ≥ α := by
  by_cases hn : n = 0
  · subst hn; exact Fin.elim0 l
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    have hsum_ne : (∑ j ∈ (Finset.univ : Finset (Fin n)), Real.exp (y j)) ≠ 0 :=
      (Finset.sum_exp_pos hne y).ne'
    rw [Finset.softmax_apply, Finset.softmax_apply, div_div_div_cancel_right₀ hsum_ne,
      Real.exp_sub]

/-- For `0 < α`, `Real.exp (y l - y i) ≥ α` is equivalent to the linear inequality
`y l ≥ y i + Real.log α`. -/
theorem exp_sub_ge_iff_ge_add_log {n : ℕ} (y : Fin n → ℝ) (l i : Fin n) {α : ℝ} (hα : 0 < α) :
    Real.exp (y l - y i) ≥ α ↔ y l ≥ y i + Real.log α := by
  rw [ge_iff_le, ge_iff_le, ← Real.log_le_iff_le_exp hα]
  constructor <;> intro h <;> linarith

/-- Exact linearization of confident softmax classification constraints: for `0 < α`,
`Finset.univ.softmax y l / Finset.univ.softmax y i ≥ α` holds if and only if
`y l ≥ y i + Real.log α`. -/
theorem softmax_div_ge_iff_ge_add_log {n : ℕ} (y : Fin n → ℝ) (l i : Fin n) {α : ℝ} (hα : 0 < α) :
    Finset.univ.softmax y l / Finset.univ.softmax y i ≥ α ↔ y l ≥ y i + Real.log α :=
  (softmax_div_ge_iff_exp_sub_ge y l i).trans (exp_sub_ge_iff_ge_add_log y l i hα)

/-- Feasibility predicate for the confident adversarial attack problem with post-softmax confidence
factor `α` toward target class `l` on normalized image inputs `z ∈ [0, 1]^m`. -/
def IsAdversarialSoftmaxFeasible {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (l : Fin (width (Fin.last L))) (α : ℝ)
    (z : Fin (width 0) → ℝ) : Prop :=
  (∀ k : Fin (width 0), z k ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ i : Fin (width (Fin.last L)), i ≠ l →
      Finset.univ.softmax (net.eval z) l ≥ α * Finset.univ.softmax (net.eval z) i

/-- Definitional unfolding of `IsAdversarialSoftmaxFeasible`. -/
lemma isAdversarialSoftmaxFeasible_def {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (l : Fin (width (Fin.last L))) (α : ℝ)
    (z : Fin (width 0) → ℝ) :
    IsAdversarialSoftmaxFeasible net l α z = ((∀ k : Fin (width 0), z k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i : Fin (width (Fin.last L)), i ≠ l →
        Finset.univ.softmax (net.eval z) l ≥ α * Finset.univ.softmax (net.eval z) i) := rfl

@[simp, grind =]
lemma isAdversarialSoftmaxFeasible_iff {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (l : Fin (width (Fin.last L))) (α : ℝ)
    (z : Fin (width 0) → ℝ) :
    IsAdversarialSoftmaxFeasible net l α z ↔ (∀ k : Fin (width 0), z k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i : Fin (width (Fin.last L)), i ≠ l →
        Finset.univ.softmax (net.eval z) l ≥ α * Finset.univ.softmax (net.eval z) i := Iff.rfl

/-- Feasibility predicate for the logit-linearized confident adversarial attack problem:
`z ∈ [0, 1]^m` coordinatewise and `net.eval z l ≥ net.eval z i + Real.log α` for all `i ≠ l`. -/
def IsAdversarialLogitFeasible {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (l : Fin (width (Fin.last L))) (α : ℝ)
    (z : Fin (width 0) → ℝ) : Prop :=
  (∀ k : Fin (width 0), z k ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ i : Fin (width (Fin.last L)), i ≠ l → net.eval z l ≥ net.eval z i + Real.log α

/-- Definitional unfolding of `IsAdversarialLogitFeasible`. -/
lemma isAdversarialLogitFeasible_def {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (l : Fin (width (Fin.last L))) (α : ℝ)
    (z : Fin (width 0) → ℝ) :
    IsAdversarialLogitFeasible net l α z = ((∀ k : Fin (width 0), z k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i : Fin (width (Fin.last L)), i ≠ l → net.eval z l ≥ net.eval z i + Real.log α) := rfl

@[simp, grind =]
lemma isAdversarialLogitFeasible_iff {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (l : Fin (width (Fin.last L))) (α : ℝ)
    (z : Fin (width 0) → ℝ) :
    IsAdversarialLogitFeasible net l α z ↔ (∀ k : Fin (width 0), z k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ i : Fin (width (Fin.last L)), i ≠ l → net.eval z l ≥ net.eval z i + Real.log α := Iff.rfl

/-- For every confidence threshold `α > 0`, the nonlinear softmax adversarial constraint set
`IsAdversarialSoftmaxFeasible` coincides with the linear logit constraint set
`IsAdversarialLogitFeasible`. -/
theorem isAdversarialSoftmaxFeasible_iff_logit {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (l : Fin (width (Fin.last L))) {α : ℝ} (hα : 0 < α)
    (z : Fin (width 0) → ℝ) :
    IsAdversarialSoftmaxFeasible net l α z ↔ IsAdversarialLogitFeasible net l α z := by
  refine and_congr_right' (forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_)
  have hne : (Finset.univ : Finset (Fin (width (Fin.last L)))).Nonempty := ⟨l, Finset.mem_univ l⟩
  have hpos : 0 < Finset.univ.softmax (net.eval z) i := Finset.softmax_pos hne (net.eval z) i
  rw [ge_iff_le, ← le_div_iff₀ hpos, ← ge_iff_le]
  exact softmax_div_ge_iff_ge_add_log (net.eval z) l i hα

/-- Concrete non-degenerate adversarial attack witness: on a 1-layer ReLU classifier
`![z 0, z 1] ↦ ![Real.relu (z 0), Real.relu (z 1)]`, `z = ![1, 0] ∈ [0, 1]^2` is feasible for
both `IsAdversarialSoftmaxFeasible` and `IsAdversarialLogitFeasible` at confidence factor `α = 2`
toward target class `0` while `![0, 1]` fails both. -/
theorem exists_concrete_adversarial_feasible :
    ∃ (net : FeedforwardNet 1 (fun _ ↦ 2)) (zGood zBad : Fin 2 → ℝ),
      IsAdversarialSoftmaxFeasible net 0 2 zGood ∧
      IsAdversarialLogitFeasible net 0 2 zGood ∧
      ¬ IsAdversarialLogitFeasible net 0 2 zBad := by
  let net : FeedforwardNet 1 (fun _ ↦ 2) := { weight := fun _ ↦ 1, bias := fun _ ↦ 0 }
  let zGood : Fin 2 → ℝ := ![1, 0]
  let zBad : Fin 2 → ℝ := ![0, 1]
  have heval : ∀ z : Fin 2 → ℝ, net.eval z = fun j ↦ Real.relu (z j) := by
    intro z; ext j
    rw [FeedforwardNet.eval_one_layer]
    dsimp only
    rw [FeedforwardNet.layerAffine_apply, dotProduct, Fin.sum_univ_two]
    fin_cases j <;> simp [net, Matrix.one_apply]
  have hgood_logit : IsAdversarialLogitFeasible net 0 2 zGood := by
    refine ⟨fun k ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases k <;> norm_num [zGood]
    · fin_cases i
      · exact (hi rfl).elim
      · change net.eval zGood 0 ≥ net.eval zGood 1 + Real.log 2
        rw [heval]
        simp only [zGood, Matrix.cons_val_zero, Matrix.cons_val_one, Real.relu_zero, zero_add,
          Real.relu_of_nonneg zero_le_one]
        exact (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)).le.trans (by norm_num)
  have hgood_soft : IsAdversarialSoftmaxFeasible net 0 2 zGood :=
    (isAdversarialSoftmaxFeasible_iff_logit net 0 (by norm_num) zGood).mpr hgood_logit
  refine ⟨net, zGood, zBad, hgood_soft, hgood_logit, ?_⟩
  intro hbad
  have h1 : net.eval zBad 0 ≥ net.eval zBad 1 + Real.log 2 := hbad.2 1 (by decide)
  rw [heval] at h1
  simp only [zBad, Matrix.cons_val_zero, Matrix.cons_val_one, Real.relu_zero,
    Real.relu_of_nonneg zero_le_one] at h1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end AdversarialAttack

/-! ### 2. Surrogate Modeling of Offshore Oil Well Networks -/

section OilWell

/-- Three-phase fluid components (`oil`, `gas`, `water`) in the offshore oil well network. -/
inductive OilWellPhase where
  /-- Crude oil phase. -/
  | oil
  /-- Natural gas phase. -/
  | gas
  /-- Water phase. -/
  | water
  deriving DecidableEq, Repr

/-- Architecture and physical parameters of an offshore oil well flow network with well nodes
`Fin nWell`, manifold nodes `Fin nManifold`, separator nodes `Fin nSep`, discrete switchable
well-to-manifold pipelines `Fin nDisc`, and manifold-to-separator riser pipelines `Fin nRiser`. -/
structure OilWellNetwork (nNodes nWell nManifold nSep nEdges nDisc nRiser : ℕ) where
  /-- Embedding of well nodes $N^w \subseteq N$. -/
  wellNode : Fin nWell → Fin nNodes
  /-- Embedding of manifold nodes $N^m \subseteq N$. -/
  manifoldNode : Fin nManifold → Fin nNodes
  /-- Embedding of separator nodes $N^s \subseteq N$. -/
  sepNode : Fin nSep → Fin nNodes
  /-- Embedding of discrete switchable edges $E^d \subseteq E$. -/
  discEdge : Fin nDisc → Fin nEdges
  /-- Embedding of riser edges $E^r \subseteq E$. -/
  riserEdge : Fin nRiser → Fin nEdges
  /-- Source node of each directed edge $e = (i, j) \in E$. -/
  src : Fin nEdges → Fin nNodes
  /-- Destination node of each directed edge $e = (i, j) \in E$. -/
  dst : Fin nEdges → Fin nNodes
  /-- Big-$M$ pressure-coupling constant $M_e$ on discrete pipeline $e \in E^d$. -/
  bigM : Fin nDisc → ℝ
  /-- Lower flow bound $q^L_{e,c}$ on active discrete pipeline $e \in E^d$ for phase $c$. -/
  qLower : Fin nDisc → OilWellPhase → ℝ
  /-- Upper flow bound $q^U_{e,c}$ on active discrete pipeline $e \in E^d$ for phase $c$. -/
  qUpper : Fin nDisc → OilWellPhase → ℝ
  /-- Lower pressure bound $p^L_i$ at node $i \in N$. -/
  pLower : Fin nNodes → ℝ
  /-- Upper pressure bound $p^U_i$ at node $i \in N$. -/
  pUpper : Fin nNodes → ℝ
  /-- Fixed wellhead pressure $p^s_w$ at well $w \in N^w$. -/
  wellPressure : Fin nWell → ℝ
  /-- Gas-to-oil ratio $c_{w,\mathrm{gor}}$ at well $w \in N^w$. -/
  gor : Fin nWell → ℝ
  /-- Water-to-oil ratio $c_{w,\mathrm{wor}}$ at well $w \in N^w$. -/
  wor : Fin nWell → ℝ
  /-- Depth of the riser pressure-prediction neural networks $\mathrm{DNN}_r$. -/
  riserDepth : ℕ
  /-- Layer widths of the riser neural networks (mapping `Fin 4 → ℝ` to `Fin 1 → ℝ`). -/
  riserWidth : Fin (riserDepth + 1) → ℕ
  /-- Riser neural network input width equals `4` (`(q_oil, q_gas, q_water, p_in)`). -/
  riserWidth_zero : riserWidth 0 = 4
  /-- Riser neural network output width equals `1` (`p_out`). -/
  riserWidth_last : riserWidth (Fin.last riserDepth) = 1
  /-- Trained neural network $\mathrm{DNN}_r$ for each riser $r \in E^r$. -/
  riserNet : Fin nRiser → FeedforwardNet riserDepth riserWidth
  /-- Depth of the well oil-rate neural networks $\mathrm{DNN}_w$. -/
  wellDepth : ℕ
  /-- Layer widths of the well neural networks (mapping `Fin 1 → ℝ` to `Fin 1 → ℝ`). -/
  wellWidth : Fin (wellDepth + 1) → ℕ
  /-- Well neural network input width equals `1` (`p_w`). -/
  wellWidth_zero : wellWidth 0 = 1
  /-- Well neural network output width equals `1` (`q_oil`). -/
  wellWidth_last : wellWidth (Fin.last wellDepth) = 1
  /-- Trained neural network $\mathrm{DNN}_w$ for each well $w \in N^w$. -/
  wellNet : Fin nWell → FeedforwardNet wellDepth wellWidth

/-- Evaluate the scalar separator pressure predicted by riser network `r` on
`(q_oil, q_gas, q_water, p_src)`. -/
noncomputable def OilWellNetwork.evalRiserPressure
    {nNodes nWell nManifold nSep nEdges nDisc nRiser : ℕ}
    (G : OilWellNetwork nNodes nWell nManifold nSep nEdges nDisc nRiser)
    (r : Fin nRiser) (qOil qGas qWat pSrc : ℝ) : ℝ :=
  (G.riserNet r).eval (![qOil, qGas, qWat, pSrc] ∘ Fin.cast G.riserWidth_zero)
    (Fin.cast G.riserWidth_last.symm 0)

/-- Evaluate the scalar outgoing oil rate predicted by well network `w` at pressure `pWell`. -/
noncomputable def OilWellNetwork.evalWellOilRate
    {nNodes nWell nManifold nSep nEdges nDisc nRiser : ℕ}
    (G : OilWellNetwork nNodes nWell nManifold nSep nEdges nDisc nRiser)
    (w : Fin nWell) (pWell : ℝ) : ℝ :=
  (G.wellNet w).eval ((fun _ : Fin 1 ↦ pWell) ∘ Fin.cast G.wellWidth_zero)
    (Fin.cast G.wellWidth_last.symm 0)

/-- Total riser oil flow objective $\sum_{r \in E^r} q_{e(r), \mathrm{oil}}$ to be maximized. -/
def oilWellTotalOilObjective {nNodes nWell nManifold nSep nEdges nDisc nRiser : ℕ}
    (G : OilWellNetwork nNodes nWell nManifold nSep nEdges nDisc nRiser)
    (q : Fin nEdges → OilWellPhase → ℝ) : ℝ :=
  ∑ r : Fin nRiser, q (G.riserEdge r) OilWellPhase.oil

/-- Definitional unfolding of `oilWellTotalOilObjective`. -/
lemma oilWellTotalOilObjective_def {nNodes nWell nManifold nSep nEdges nDisc nRiser : ℕ}
    (G : OilWellNetwork nNodes nWell nManifold nSep nEdges nDisc nRiser)
    (q : Fin nEdges → OilWellPhase → ℝ) :
    oilWellTotalOilObjective G q = ∑ r : Fin nRiser, q (G.riserEdge r) OilWellPhase.oil := rfl

/-- Complete mixed-integer surrogate feasibility predicate for the offshore oil well flow network,
encoding manifold phase conservation, riser pressure DNNs, riser pressure drops, discrete pipeline
big-$M$ pressure coupling, single-manifold well routing, switched discrete flow bounds, node
pressure bounds, well oil-production DNNs, gas-oil and water-oil ratios, fixed well pressures, and
binary switching variables `y d ∈ {0, 1}`. -/
def IsOilWellFeasible {nNodes nWell nManifold nSep nEdges nDisc nRiser : ℕ}
    (G : OilWellNetwork nNodes nWell nManifold nSep nEdges nDisc nRiser)
    (y : Fin nDisc → ℝ) (q : Fin nEdges → OilWellPhase → ℝ)
    (p : Fin nNodes → ℝ) (deltaP : Fin nEdges → ℝ) : Prop :=
  (∀ (m : Fin nManifold) (c : OilWellPhase),
    (∑ e : Fin nEdges, if G.dst e = G.manifoldNode m then q e c else 0) =
      ∑ e : Fin nEdges, if G.src e = G.manifoldNode m then q e c else 0) ∧
  (∀ r : Fin nRiser, p (G.dst (G.riserEdge r)) = G.evalRiserPressure r
    (q (G.riserEdge r) OilWellPhase.oil) (q (G.riserEdge r) OilWellPhase.gas)
    (q (G.riserEdge r) OilWellPhase.water) (p (G.src (G.riserEdge r)))) ∧
  (∀ r : Fin nRiser,
    deltaP (G.riserEdge r) = p (G.src (G.riserEdge r)) - p (G.dst (G.riserEdge r))) ∧
  (∀ d : Fin nDisc, -G.bigM d * (1 - y d) ≤
      p (G.src (G.discEdge d)) - p (G.dst (G.discEdge d)) - deltaP (G.discEdge d) ∧
    p (G.src (G.discEdge d)) - p (G.dst (G.discEdge d)) - deltaP (G.discEdge d) ≤
      G.bigM d * (1 - y d)) ∧
  (∀ w : Fin nWell, (∑ d : Fin nDisc, if G.src (G.discEdge d) = G.wellNode w then y d else 0) ≤ 1) ∧
  (∀ (d : Fin nDisc) (c : OilWellPhase),
    y d * G.qLower d c ≤ q (G.discEdge d) c ∧ q (G.discEdge d) c ≤ y d * G.qUpper d c) ∧
  (∀ i : Fin nNodes, G.pLower i ≤ p i ∧ p i ≤ G.pUpper i) ∧
  (∀ w : Fin nWell, (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.oil else 0) =
    G.evalWellOilRate w (p (G.wellNode w))) ∧
  (∀ w : Fin nWell, (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.gas else 0) =
    G.gor w * (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.oil else 0)) ∧
  (∀ w : Fin nWell,
    (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.water else 0) =
      G.wor w * (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.oil else 0)) ∧
  (∀ w : Fin nWell, p (G.wellNode w) = G.wellPressure w) ∧
  (∀ d : Fin nDisc, y d = 0 ∨ y d = 1)

/-- Definitional unfolding of `IsOilWellFeasible`. -/
lemma isOilWellFeasible_def {nNodes nWell nManifold nSep nEdges nDisc nRiser : ℕ}
    (G : OilWellNetwork nNodes nWell nManifold nSep nEdges nDisc nRiser)
    (y : Fin nDisc → ℝ) (q : Fin nEdges → OilWellPhase → ℝ)
    (p : Fin nNodes → ℝ) (deltaP : Fin nEdges → ℝ) :
    IsOilWellFeasible G y q p deltaP =
      ((∀ (m : Fin nManifold) (c : OilWellPhase),
        (∑ e : Fin nEdges, if G.dst e = G.manifoldNode m then q e c else 0) =
          ∑ e : Fin nEdges, if G.src e = G.manifoldNode m then q e c else 0) ∧
      (∀ r : Fin nRiser, p (G.dst (G.riserEdge r)) = G.evalRiserPressure r
        (q (G.riserEdge r) OilWellPhase.oil) (q (G.riserEdge r) OilWellPhase.gas)
        (q (G.riserEdge r) OilWellPhase.water) (p (G.src (G.riserEdge r)))) ∧
      (∀ r : Fin nRiser,
        deltaP (G.riserEdge r) = p (G.src (G.riserEdge r)) - p (G.dst (G.riserEdge r))) ∧
      (∀ d : Fin nDisc, -G.bigM d * (1 - y d) ≤
          p (G.src (G.discEdge d)) - p (G.dst (G.discEdge d)) - deltaP (G.discEdge d) ∧
        p (G.src (G.discEdge d)) - p (G.dst (G.discEdge d)) - deltaP (G.discEdge d) ≤
          G.bigM d * (1 - y d)) ∧
      (∀ w : Fin nWell,
        (∑ d : Fin nDisc, if G.src (G.discEdge d) = G.wellNode w then y d else 0) ≤ 1) ∧
      (∀ (d : Fin nDisc) (c : OilWellPhase),
        y d * G.qLower d c ≤ q (G.discEdge d) c ∧ q (G.discEdge d) c ≤ y d * G.qUpper d c) ∧
      (∀ i : Fin nNodes, G.pLower i ≤ p i ∧ p i ≤ G.pUpper i) ∧
      (∀ w : Fin nWell,
        (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.oil else 0) =
          G.evalWellOilRate w (p (G.wellNode w))) ∧
      (∀ w : Fin nWell,
        (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.gas else 0) =
          G.gor w *
            (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.oil else 0)) ∧
      (∀ w : Fin nWell,
        (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.water else 0) =
          G.wor w *
            (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.oil else 0)) ∧
      (∀ w : Fin nWell, p (G.wellNode w) = G.wellPressure w) ∧
      (∀ d : Fin nDisc, y d = 0 ∨ y d = 1)) := rfl

@[simp, grind =] lemma isOilWellFeasible_iff {nNodes nWell nManifold nSep nEdges nDisc nRiser : ℕ}
    (G : OilWellNetwork nNodes nWell nManifold nSep nEdges nDisc nRiser)
    (y : Fin nDisc → ℝ) (q : Fin nEdges → OilWellPhase → ℝ)
    (p : Fin nNodes → ℝ) (deltaP : Fin nEdges → ℝ) :
    IsOilWellFeasible G y q p deltaP ↔
      (∀ (m : Fin nManifold) (c : OilWellPhase),
        (∑ e : Fin nEdges, if G.dst e = G.manifoldNode m then q e c else 0) =
          ∑ e : Fin nEdges, if G.src e = G.manifoldNode m then q e c else 0) ∧
      (∀ r : Fin nRiser, p (G.dst (G.riserEdge r)) = G.evalRiserPressure r
        (q (G.riserEdge r) OilWellPhase.oil) (q (G.riserEdge r) OilWellPhase.gas)
        (q (G.riserEdge r) OilWellPhase.water) (p (G.src (G.riserEdge r)))) ∧
      (∀ r : Fin nRiser,
        deltaP (G.riserEdge r) = p (G.src (G.riserEdge r)) - p (G.dst (G.riserEdge r))) ∧
      (∀ d : Fin nDisc, -G.bigM d * (1 - y d) ≤
          p (G.src (G.discEdge d)) - p (G.dst (G.discEdge d)) - deltaP (G.discEdge d) ∧
        p (G.src (G.discEdge d)) - p (G.dst (G.discEdge d)) - deltaP (G.discEdge d) ≤
          G.bigM d * (1 - y d)) ∧
      (∀ w : Fin nWell,
        (∑ d : Fin nDisc, if G.src (G.discEdge d) = G.wellNode w then y d else 0) ≤ 1) ∧
      (∀ (d : Fin nDisc) (c : OilWellPhase),
        y d * G.qLower d c ≤ q (G.discEdge d) c ∧ q (G.discEdge d) c ≤ y d * G.qUpper d c) ∧
      (∀ i : Fin nNodes, G.pLower i ≤ p i ∧ p i ≤ G.pUpper i) ∧
      (∀ w : Fin nWell,
        (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.oil else 0) =
          G.evalWellOilRate w (p (G.wellNode w))) ∧
      (∀ w : Fin nWell,
        (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.gas else 0) =
          G.gor w *
            (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.oil else 0)) ∧
      (∀ w : Fin nWell,
        (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.water else 0) =
          G.wor w *
            (∑ e : Fin nEdges, if G.src e = G.wellNode w then q e OilWellPhase.oil else 0)) ∧
      (∀ w : Fin nWell, p (G.wellNode w) = G.wellPressure w) ∧
      (∀ d : Fin nDisc, y d = 0 ∨ y d = 1) := Iff.rfl

/-- On any active discrete pipeline (`y d = 1`), the big-$M$ constraints force the exact pressure
drop `deltaP (G.discEdge d) = p (G.src (G.discEdge d)) - p (G.dst (G.discEdge d))`. -/
theorem IsOilWellFeasible.deltaP_eq_of_active
    {nNodes nWell nManifold nSep nEdges nDisc nRiser : ℕ}
    {G : OilWellNetwork nNodes nWell nManifold nSep nEdges nDisc nRiser}
    {y : Fin nDisc → ℝ} {q : Fin nEdges → OilWellPhase → ℝ}
    {p : Fin nNodes → ℝ} {deltaP : Fin nEdges → ℝ}
    (hfeas : IsOilWellFeasible G y q p deltaP) {d : Fin nDisc} (hyd : y d = 1) :
    deltaP (G.discEdge d) = p (G.src (G.discEdge d)) - p (G.dst (G.discEdge d)) := by
  have hcpl := hfeas.2.2.2.1 d
  rw [hyd, sub_self, mul_zero, mul_zero] at hcpl
  linarith

/-- On any active discrete pipeline (`y d = 1`), the flow of every phase `c` satisfies
`G.qLower d c ≤ q (G.discEdge d) c ≤ G.qUpper d c`. -/
theorem IsOilWellFeasible.flow_bounds_of_active
    {nNodes nWell nManifold nSep nEdges nDisc nRiser : ℕ}
    {G : OilWellNetwork nNodes nWell nManifold nSep nEdges nDisc nRiser}
    {y : Fin nDisc → ℝ} {q : Fin nEdges → OilWellPhase → ℝ}
    {p : Fin nNodes → ℝ} {deltaP : Fin nEdges → ℝ}
    (hfeas : IsOilWellFeasible G y q p deltaP) {d : Fin nDisc} (hyd : y d = 1)
    (c : OilWellPhase) :
    G.qLower d c ≤ q (G.discEdge d) c ∧ q (G.discEdge d) c ≤ G.qUpper d c := by
  simpa [hyd] using hfeas.2.2.2.2.2.1 d c

/-- On any inactive discrete pipeline (`y d = 0`), the flow of every phase `c` vanishes:
`q (G.discEdge d) c = 0`. -/
theorem IsOilWellFeasible.flow_eq_zero_of_inactive
    {nNodes nWell nManifold nSep nEdges nDisc nRiser : ℕ}
    {G : OilWellNetwork nNodes nWell nManifold nSep nEdges nDisc nRiser}
    {y : Fin nDisc → ℝ} {q : Fin nEdges → OilWellPhase → ℝ}
    {p : Fin nNodes → ℝ} {deltaP : Fin nEdges → ℝ}
    (hfeas : IsOilWellFeasible G y q p deltaP) {d : Fin nDisc} (hyd : y d = 0)
    (c : OilWellPhase) :
    q (G.discEdge d) c = 0 := by
  have hbd := hfeas.2.2.2.2.2.1 d c
  rw [hyd, zero_mul, zero_mul] at hbd
  exact le_antisymm hbd.2 hbd.1

/-- Concrete non-degenerate feasible offshore oil well flow network with `2` wells, `1` manifold,
`1` separator (`4` nodes), `2` discrete pipelines (one active `y 0 = 1`, one inactive `y 1 = 0`),
and `1` riser pipeline, achieving strictly positive oil production
`0 < oilWellTotalOilObjective G q`. -/
theorem exists_concrete_oilWellNetwork_feasible :
    ∃ (G : OilWellNetwork 4 2 1 1 3 2 1)
      (y : Fin 2 → ℝ) (q : Fin 3 → OilWellPhase → ℝ)
      (p : Fin 4 → ℝ) (deltaP : Fin 3 → ℝ),
      IsOilWellFeasible G y q p deltaP ∧
      y 0 = 1 ∧ y 1 = 0 ∧ 0 < oilWellTotalOilObjective G q := by
  let rW : Fin 2 → ℕ := fun i ↦ if i.val = 0 then 4 else 1
  let wW : Fin 2 → ℕ := fun _ ↦ 1
  let rNet : FeedforwardNet 1 rW :=
    { weight := fun _ ↦ Matrix.of fun i _ ↦ if i.val = 3 then 1 else 0, bias := fun _ _ ↦ -10 }
  let wNet0 : FeedforwardNet 1 wW :=
    { weight := fun _ ↦ Matrix.of fun _ _ ↦ 1, bias := fun _ _ ↦ -80 }
  let wNet1 : FeedforwardNet 1 wW :=
    { weight := fun _ ↦ Matrix.of fun _ _ ↦ 0, bias := fun _ _ ↦ 0 }
  let G : OilWellNetwork 4 2 1 1 3 2 1 :=
    { wellNode := ![0, 1], manifoldNode := ![2], sepNode := ![3],
      discEdge := ![0, 1], riserEdge := ![2], src := ![0, 1, 2], dst := ![2, 2, 3],
      bigM := ![100, 100], qLower := fun _ _ ↦ 0, qUpper := fun _ _ ↦ 100,
      pLower := fun _ ↦ 0, pUpper := fun _ ↦ 200, wellPressure := ![100, 90],
      gor := ![2, 1], wor := ![0.5, 1],
      riserDepth := 1, riserWidth := rW, riserWidth_zero := rfl, riserWidth_last := rfl,
      riserNet := fun _ ↦ rNet,
      wellDepth := 1, wellWidth := wW, wellWidth_zero := rfl, wellWidth_last := rfl,
      wellNet := ![wNet0, wNet1] }
  let y : Fin 2 → ℝ := ![1, 0]
  let phaseFlow : OilWellPhase → ℝ
    | OilWellPhase.oil => 20
    | OilWellPhase.gas => 40
    | OilWellPhase.water => 10
  let q : Fin 3 → OilWellPhase → ℝ := fun e c ↦ if e = 1 then 0 else phaseFlow c
  let p : Fin 4 → ℝ := ![100, 90, 80, 70]
  let deltaP : Fin 3 → ℝ := ![20, 0, 10]
  refine ⟨G, y, q, p, deltaP, ?_, rfl, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m c; fin_cases m; cases c <;> simp [Fin.sum_univ_three, G, q, phaseFlow]
    · intro r; fin_cases r
      dsimp only [OilWellNetwork.evalRiserPressure]
      change (70 : ℝ) = rNet.eval (![20, 40, 10, 80] ∘ Fin.cast rfl) 0
      rw [FeedforwardNet.eval_one_layer]
      dsimp only
      rw [FeedforwardNet.layerAffine_apply, dotProduct]
      change (70 : ℝ) =
        Real.relu ((∑ i : Fin 4, rNet.weight 0 i 0 * ![20, 40, 10, 80] i) + rNet.bias 0 0)
      rw [Fin.sum_univ_four]
      simp only [rNet, rW, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val]
      norm_num [Real.relu_of_nonneg]
    · intro r; fin_cases r; norm_num [G, deltaP, p]
    · intro d; fin_cases d <;> norm_num [G, y, p, deltaP]
    · intro w; fin_cases w <;> simp [Fin.sum_univ_two, G, y]
    · intro d c; fin_cases d <;> cases c <;> norm_num [G, y, q, phaseFlow]
    · intro i; fin_cases i <;> norm_num [G, p]
    · intro w; fin_cases w
      · change (∑ e : Fin 3, if G.src e = G.wellNode 0 then q e OilWellPhase.oil else 0) =
          G.evalWellOilRate 0 (p (G.wellNode 0))
        have hlhs : (∑ e : Fin 3, if G.src e = G.wellNode 0 then q e OilWellPhase.oil else 0) =
            20 := by simp [Fin.sum_univ_three, G, q, phaseFlow]
        rw [hlhs]
        dsimp only [OilWellNetwork.evalWellOilRate]
        change (20 : ℝ) = wNet0.eval ((fun _ : Fin 1 ↦ (100 : ℝ)) ∘ Fin.cast rfl) 0
        rw [FeedforwardNet.eval_one_layer]
        dsimp only
        rw [FeedforwardNet.layerAffine_apply, dotProduct]
        dsimp only [wW]
        rw [Fin.sum_univ_one]
        norm_num [wNet0, Real.relu_of_nonneg]
      · change (∑ e : Fin 3, if G.src e = G.wellNode 1 then q e OilWellPhase.oil else 0) =
          G.evalWellOilRate 1 (p (G.wellNode 1))
        have hlhs : (∑ e : Fin 3, if G.src e = G.wellNode 1 then q e OilWellPhase.oil else 0) =
            0 := by simp [Fin.sum_univ_three, G, q, phaseFlow]
        rw [hlhs]
        dsimp only [OilWellNetwork.evalWellOilRate]
        change (0 : ℝ) = wNet1.eval ((fun _ : Fin 1 ↦ (90 : ℝ)) ∘ Fin.cast rfl) 0
        rw [FeedforwardNet.eval_one_layer]
        dsimp only
        rw [FeedforwardNet.layerAffine_apply, dotProduct]
        dsimp only [wW]
        rw [Fin.sum_univ_one]
        norm_num [wNet1]
    · intro w; fin_cases w
      · simp [Fin.sum_univ_three, G, q, phaseFlow]; norm_num
      · simp [Fin.sum_univ_three, G, q, phaseFlow]
    · intro w; fin_cases w
      · simp [Fin.sum_univ_three, G, q, phaseFlow]; norm_num
      · simp [Fin.sum_univ_three, G, q, phaseFlow]
    · intro w; fin_cases w <;> rfl
    · intro d; fin_cases d <;> simp [y]
  · simp [oilWellTotalOilObjective_def, G, q, phaseFlow]

end OilWell

end Papers.arxiv_2111_10489

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, "Solving Large Scale Quadratic
   Constrained Basis Pursuit", arXiv:2104.02475, https://arxiv.org/abs/2104.02475. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.Analysis.Matrix.Cholesky

/-!
# Quadratic Constrained Basis Pursuit: Primal Formulations, Conjugates, and Duals

Primal problem, graph-splitting equivalence, Fenchel conjugates, subdifferentials, and Lagrangian
and Fenchel–Rockafellar dual programs for
$\min_x \|x\|_1 \;\mathrm{s.t.}\; \|y - A x\|_2 \le \eta$ over
`x : EuclideanSpace ℝ (Fin d)`, `y : EuclideanSpace ℝ (Fin m)`, `A : Matrix (Fin m) (Fin d) ℝ`,
and `η : ℝ`.

## Main declarations

* `Papers.arxiv_2104_02475.qcbpFeasible`, `Papers.arxiv_2104_02475.qcbpL1Obj`,
  `Papers.arxiv_2104_02475.qcbpBallIndicator`, `Papers.arxiv_2104_02475.IsQCBPOptimal`,
  `Papers.arxiv_2104_02475.qcbpPrimalVal`: primal QCBP and graph-splitting equivalences.
* `Papers.arxiv_2104_02475.qcbpInfBall`, `Papers.arxiv_2104_02475.fenchelConjugate_qcbpL1Obj`,
  `Papers.arxiv_2104_02475.mem_subdifferential_qcbpL1Obj_iff`,
  `Papers.arxiv_2104_02475.fenchelConjugate_qcbpBallIndicator`,
  `Papers.arxiv_2104_02475.mem_subdifferential_qcbpBallIndicator_iff`,
  `Papers.arxiv_2104_02475.erratum_fzConjugate_counterexample`: conjugates, subdifferentials, and
  ball-indicator conjugate counterexample.
* `Papers.arxiv_2104_02475.qcbpLagrangianDual`, `Papers.arxiv_2104_02475.qcbpDualVal`,
  `Papers.arxiv_2104_02475.IsQCBPDualOptimal`,
  `Papers.arxiv_2104_02475.iInf_lagrangian_eq_qcbpLagrangianDual`,
  `Papers.arxiv_2104_02475.qcbpDualVal_eq_fenchelDualVal`: Lagrangian and Fenchel–Rockafellar
  duals.

## Source correspondence

Read against `qcbp_main.tex` (`arXiv:2104.02475v1`, Problem setup
and Section 1, lines 240–285): `\label{Defn:QCBP}`, and the dual program (line 283).

## Formalization Notes

In `qcbp_main.tex` (`\label{Eq:fz_Conjugate}`, line 279), `f^*(v)`
is printed as `y + (\eta / \|v\|_2) v` in `\mathbb{R}^m` rather than
`\langle y, v\rangle + \eta \|v\|_2` achieved there for `\eta \ge 0` (proven in
`Papers.arxiv_2104_02475.erratum_fzConjugate_counterexample`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2104_02475

open Filter Set Topology
open scoped Matrix InnerProductSpace

/-! ### 1. Primal QCBP and Graph Splitting -/

section Primal
variable {m d : ℕ}

/-- The QCBP feasible set `{x : EuclideanSpace ℝ (Fin d) | ‖y - A x‖ ≤ η}`. -/
def qcbpFeasible (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) := {x | ‖y - A.toEuclideanLin x‖ ≤ η}

/-- Unfolding definition for `qcbpFeasible`. -/
lemma qcbpFeasible_def (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    qcbpFeasible A y η = {x | ‖y - A.toEuclideanLin x‖ ≤ η} := rfl

/-- Membership characterization for `qcbpFeasible`. -/
@[simp, grind =] lemma mem_qcbpFeasible_iff {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ qcbpFeasible A y η ↔ ‖y - A.toEuclideanLin x‖ ≤ η := Iff.rfl

/-- Closed-ball characterization of `qcbpFeasible`. -/
lemma mem_qcbpFeasible_iff_mem_closedBall {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ qcbpFeasible A y η ↔ A.toEuclideanLin x ∈ Metric.closedBall y η := by
  rw [mem_qcbpFeasible_iff, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]

/-- Preimage form of `qcbpFeasible`. -/
lemma qcbpFeasible_eq_preimage_closedBall (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    qcbpFeasible A y η = A.toEuclideanLin.toContinuousLinearMap ⁻¹' Metric.closedBall y η :=
  Set.ext fun _ ↦ mem_qcbpFeasible_iff_mem_closedBall

/-- The QCBP feasible set is convex. -/
theorem convex_qcbpFeasible (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (η : ℝ) : Convex ℝ (qcbpFeasible A y η) := by
  rw [qcbpFeasible_eq_preimage_closedBall]; exact (convex_closedBall y η).linear_preimage _

/-- The QCBP feasible set is closed. -/
theorem isClosed_qcbpFeasible (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (η : ℝ) : IsClosed (qcbpFeasible A y η) := by
  rw [qcbpFeasible_eq_preimage_closedBall]
  exact Metric.isClosed_closedBall.preimage A.toEuclideanLin.toContinuousLinearMap.continuous

/-- The extended-real `ℓ₁` norm objective `g(x) = (EuclideanSpace.l1Norm x : EReal)`. -/
def qcbpL1Obj (x : EuclideanSpace ℝ (Fin d)) : EReal := (EuclideanSpace.l1Norm x : EReal)

/-- Unfolding definition for `qcbpL1Obj`. -/
lemma qcbpL1Obj_def (x : EuclideanSpace ℝ (Fin d)) :
    qcbpL1Obj x = (EuclideanSpace.l1Norm x : EReal) := rfl

/-- Evaluation rule for `qcbpL1Obj`. -/
@[simp, grind =] lemma qcbpL1Obj_apply (x : EuclideanSpace ℝ (Fin d)) :
    qcbpL1Obj x = (EuclideanSpace.l1Norm x : EReal) := rfl

/-- `qcbpL1Obj` never takes the value `⊥`. -/
@[grind .] lemma qcbpL1Obj_ne_bot (x : EuclideanSpace ℝ (Fin d)) :
    qcbpL1Obj x ≠ ⊥ := EReal.coe_ne_bot _

/-- `qcbpL1Obj` never takes the value `⊤`. -/
@[grind .] lemma qcbpL1Obj_ne_top (x : EuclideanSpace ℝ (Fin d)) :
    qcbpL1Obj x ≠ ⊤ := EReal.coe_ne_top _

/-- Nonnegativity of `qcbpL1Obj`. -/
lemma qcbpL1Obj_nonneg (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ qcbpL1Obj x := EReal.coe_nonneg.2 (EuclideanSpace.l1Norm_nonneg x)

/-- `qcbpL1Obj` is proper on `EuclideanSpace ℝ (Fin d)`. -/
theorem isProper_qcbpL1Obj : TauCeti.IsProper (qcbpL1Obj (d := d)) :=
  TauCeti.isProper_iff.2 ⟨qcbpL1Obj_ne_bot, 0, qcbpL1Obj_ne_top 0⟩

/-- `EuclideanSpace.l1Norm` is convex on `Set.univ`. -/
theorem convexOn_l1Norm :
    ConvexOn ℝ Set.univ (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin d) → ℝ) :=
  ⟨convex_univ, fun _ _ _ _ _ _ ha hb _ ↦ (EuclideanSpace.l1Norm_add_le _ _).trans_eq (by
    simp [EuclideanSpace.l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb])⟩

/-- The real epigraph of `qcbpL1Obj` is convex. -/
theorem convex_epigraph_qcbpL1Obj :
    Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | qcbpL1Obj p.1 ≤ (p.2 : EReal)} := by
  convert convexOn_iff_convex_epigraph.1 (convexOn_l1Norm (d := d)) using 1; ext p; simp

/-- `qcbpL1Obj` is lower semicontinuous. -/
theorem lowerSemicontinuous_qcbpL1Obj : LowerSemicontinuous (qcbpL1Obj (d := d)) :=
  (continuous_coe_real_ereal.comp
    (EuclideanSpace.continuous_l1Norm (ι := Fin d))).lowerSemicontinuous

/-- The characteristic indicator `f` of `Metric.closedBall y η` in `EuclideanSpace ℝ (Fin m)`. -/
def qcbpBallIndicator (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    EuclideanSpace ℝ (Fin m) → EReal := VariationalAnalysis.charIndicator (Metric.closedBall y η)

/-- Unfolding definition for `qcbpBallIndicator`. -/
lemma qcbpBallIndicator_def (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    qcbpBallIndicator y η = VariationalAnalysis.charIndicator (Metric.closedBall y η) := rfl

/-- Value of `qcbpBallIndicator` on the closed ball. -/
@[simp, grind =] lemma qcbpBallIndicator_of_mem {y z : EuclideanSpace ℝ (Fin m)} {η : ℝ}
    (hz : z ∈ Metric.closedBall y η) : qcbpBallIndicator y η z = 0 :=
  VariationalAnalysis.charIndicator_of_mem hz

/-- Value of `qcbpBallIndicator` outside the closed ball. -/
@[simp, grind =] lemma qcbpBallIndicator_of_notMem {y z : EuclideanSpace ℝ (Fin m)} {η : ℝ}
    (hz : z ∉ Metric.closedBall y η) : qcbpBallIndicator y η z = ⊤ :=
  VariationalAnalysis.charIndicator_of_notMem hz

/-- Zero-level characterization of `qcbpBallIndicator`. -/
@[grind =] lemma qcbpBallIndicator_eq_zero_iff {y z : EuclideanSpace ℝ (Fin m)} {η : ℝ} :
    qcbpBallIndicator y η z = 0 ↔ z ∈ Metric.closedBall y η :=
  VariationalAnalysis.charIndicator_eq_zero_iff

/-- Top-level characterization of `qcbpBallIndicator`. -/
@[grind =] lemma qcbpBallIndicator_eq_top_iff {y z : EuclideanSpace ℝ (Fin m)} {η : ℝ} :
    qcbpBallIndicator y η z = ⊤ ↔ z ∉ Metric.closedBall y η :=
  VariationalAnalysis.charIndicator_eq_top_iff

/-- `qcbpBallIndicator` never takes the value `⊥`. -/
@[simp, grind .] lemma qcbpBallIndicator_ne_bot (y z : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    qcbpBallIndicator y η z ≠ ⊥ := VariationalAnalysis.charIndicator_ne_bot _ _

/-- Nonnegativity of `qcbpBallIndicator`. -/
lemma qcbpBallIndicator_nonneg (y z : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    0 ≤ qcbpBallIndicator y η z := VariationalAnalysis.charIndicator_nonneg _ _

/-- The real epigraph of `qcbpBallIndicator` is convex. -/
theorem convex_epigraph_qcbpBallIndicator (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin m) × ℝ | qcbpBallIndicator y η p.1 ≤ (p.2 : EReal)} :=
  VariationalAnalysis.convex_epigraph_charIndicator_iff.2 (convex_closedBall y η)

/-- `qcbpBallIndicator` is lower semicontinuous. -/
theorem lowerSemicontinuous_qcbpBallIndicator (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    LowerSemicontinuous (qcbpBallIndicator y η) :=
  VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 Metric.isClosed_closedBall

/-- For `0 ≤ η`, `qcbpBallIndicator` is proper. -/
theorem isProper_qcbpBallIndicator (y : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hη : 0 ≤ η) :
    TauCeti.IsProper (qcbpBallIndicator y η) :=
  TauCeti.isProper_iff.2 ⟨fun z ↦ qcbpBallIndicator_ne_bot y z η, y, by
    rw [qcbpBallIndicator_of_mem (Metric.mem_closedBall_self hη)]; exact EReal.coe_ne_top 0⟩

/-- Optimality predicate for the primal QCBP problem. -/
def IsQCBPOptimal (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  x ∈ qcbpFeasible A y η ∧ IsMinOn EuclideanSpace.l1Norm (qcbpFeasible A y η) x

/-- Unfolding equivalence for `IsQCBPOptimal`. -/
lemma isQCBPOptimal_def (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : IsQCBPOptimal A y η x ↔
      x ∈ qcbpFeasible A y η ∧ IsMinOn EuclideanSpace.l1Norm (qcbpFeasible A y η) x := Iff.rfl

/-- Rewriting equivalence for `IsQCBPOptimal`. -/
@[simp, grind =] lemma isQCBPOptimal_iff {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    IsQCBPOptimal A y η x ↔
      x ∈ qcbpFeasible A y η ∧ IsMinOn EuclideanSpace.l1Norm (qcbpFeasible A y η) x := Iff.rfl

/-- Extended-real primal optimal value `⨅ x, qcbpL1Obj x + qcbpBallIndicator y η (A x)`. -/
def qcbpPrimalVal (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) : EReal :=
  ⨅ x : EuclideanSpace ℝ (Fin d), qcbpL1Obj x + qcbpBallIndicator y η (A.toEuclideanLin x)

/-- Unfolding definition for `qcbpPrimalVal`. -/
lemma qcbpPrimalVal_def (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    qcbpPrimalVal A y η = ⨅ x : EuclideanSpace ℝ (Fin d),
      qcbpL1Obj x + qcbpBallIndicator y η (A.toEuclideanLin x) := rfl

/-- Upper bound on `qcbpPrimalVal` at any `x`. -/
lemma qcbpPrimalVal_le (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    qcbpPrimalVal A y η ≤ qcbpL1Obj x + qcbpBallIndicator y η (A.toEuclideanLin x) := iInf_le _ x

/-- Nonnegativity of `qcbpPrimalVal`. -/
lemma qcbpPrimalVal_nonneg (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    0 ≤ qcbpPrimalVal A y η :=
  le_iInf fun x ↦ add_nonneg (qcbpL1Obj_nonneg x) (qcbpBallIndicator_nonneg y _ η)

/-- Identification of `qcbpPrimalVal` with `TauCeti.fenchelPrimalVal`. -/
lemma qcbpPrimalVal_eq_fenchelPrimalVal (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) : qcbpPrimalVal A y η = TauCeti.fenchelPrimalVal
      qcbpL1Obj (qcbpBallIndicator y η) A.toEuclideanLin.toContinuousLinearMap := by
  rw [qcbpPrimalVal_def, TauCeti.fenchelPrimalVal_def]; rfl

private lemma comp_obj_eq_of_mem {A : Matrix (Fin m) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {η : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ qcbpFeasible A y η) :
    qcbpL1Obj x + qcbpBallIndicator y η (A.toEuclideanLin x) = qcbpL1Obj x := by
  rw [qcbpBallIndicator_of_mem (mem_qcbpFeasible_iff_mem_closedBall.1 hx), add_zero]

private lemma comp_obj_eq_top_of_notMem {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ qcbpFeasible A y η) :
    qcbpL1Obj x + qcbpBallIndicator y η (A.toEuclideanLin x) = ⊤ := by
  rw [qcbpBallIndicator_of_notMem (mt mem_qcbpFeasible_iff_mem_closedBall.2 hx),
    EReal.add_top_of_ne_bot (qcbpL1Obj_ne_bot x)]

/-- Infimum-over-feasible-set form of `qcbpPrimalVal`. -/
lemma qcbpPrimalVal_eq_sInf_feasible (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    qcbpPrimalVal A y η = sInf (qcbpL1Obj '' qcbpFeasible A y η) := by
  refine le_antisymm (le_sInf fun _ ⟨x, hx, heq⟩ ↦
      heq ▸ (qcbpPrimalVal_le A y η x).trans_eq (comp_obj_eq_of_mem hx)) (le_iInf fun x ↦ ?_)
  by_cases hx : x ∈ qcbpFeasible A y η
  · rw [comp_obj_eq_of_mem hx]; exact sInf_le ⟨x, hx, rfl⟩
  · rw [comp_obj_eq_top_of_notMem hx]; exact le_top

/-- Attainment of `qcbpPrimalVal` by any `IsQCBPOptimal` point. -/
lemma IsQCBPOptimal.qcbpPrimalVal_eq {A : Matrix (Fin m) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {η : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : IsQCBPOptimal A y η x) :
    qcbpPrimalVal A y η = qcbpL1Obj x := by
  refine le_antisymm ((qcbpPrimalVal_le A y η x).trans_eq (comp_obj_eq_of_mem hx.1))
    (le_iInf fun z ↦ ?_)
  by_cases hz : z ∈ qcbpFeasible A y η
  · rw [comp_obj_eq_of_mem hz, qcbpL1Obj_def, qcbpL1Obj_def, EReal.coe_le_coe_iff]; exact hx.2 hz
  · rw [comp_obj_eq_top_of_notMem hz]; exact le_top

/-- Equivalence between `IsQCBPOptimal` and feasible global minimization of `g + f ∘ A`. -/
theorem isQCBPOptimal_iff_feasible_and_isMinOn_univ {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    IsQCBPOptimal A y η x ↔ x ∈ qcbpFeasible A y η ∧ IsMinOn (fun x' ↦
      qcbpL1Obj x' + qcbpBallIndicator y η (A.toEuclideanLin x')) Set.univ x := by
  refine ⟨fun h ↦ ⟨h.1, isMinOn_univ_iff.2 fun x' ↦ ?_⟩, fun ⟨hx, hmin⟩ ↦ ⟨hx, fun x' hx' ↦ ?_⟩⟩
  · rw [comp_obj_eq_of_mem h.1, ← h.qcbpPrimalVal_eq]; exact qcbpPrimalVal_le A y η x'
  · have hle := hmin (mem_univ x'); dsimp only [Set.mem_ofPred_eq] at hle
    rwa [comp_obj_eq_of_mem hx, comp_obj_eq_of_mem hx', qcbpL1Obj_def, qcbpL1Obj_def,
      EReal.coe_le_coe_iff] at hle

/-- Under nonempty feasibility, `IsQCBPOptimal` equals global minimization of `g + f ∘ A`. -/
theorem isQCBPOptimal_iff_isMinOn_univ {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} (hne : (qcbpFeasible A y η).Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} : IsQCBPOptimal A y η x ↔ IsMinOn (fun x' ↦
      qcbpL1Obj x' + qcbpBallIndicator y η (A.toEuclideanLin x')) Set.univ x := by
  rw [isQCBPOptimal_iff_feasible_and_isMinOn_univ]; refine ⟨fun h ↦ h.2, fun hmin ↦ ⟨?_, hmin⟩⟩
  obtain ⟨x₀, hx₀⟩ := hne; have hle := hmin (mem_univ x₀); dsimp only [Set.mem_ofPred_eq] at hle
  rw [comp_obj_eq_of_mem hx₀] at hle; by_contra hnot
  rw [comp_obj_eq_top_of_notMem hnot, top_le_iff] at hle; exact qcbpL1Obj_ne_top x₀ hle

private lemma isMinOn_univ_iff_isMinOn_graph {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    IsMinOn (fun x' ↦ qcbpL1Obj x' + qcbpBallIndicator y η (A.toEuclideanLin x')) Set.univ x ↔
      IsMinOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
        qcbpL1Obj p.1 + qcbpBallIndicator y η p.2)
        {p | A.toEuclideanLin p.1 = p.2} (x, A.toEuclideanLin x) := by
  refine ⟨fun h p hp ↦ ?_, fun h x' _ ↦
    h (show (x', A.toEuclideanLin x') ∈ {p | A.toEuclideanLin p.1 = p.2} from rfl)⟩
  have hp' : A.toEuclideanLin p.1 = p.2 := hp
  simpa only [Set.mem_ofPred_eq, ← hp'] using h (mem_univ p.1)

/-- Equivalence between `IsQCBPOptimal` and feasible minimization on `{p | A p.1 = p.2}`. -/
theorem isQCBPOptimal_iff_feasible_and_isMinOn_graph {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    IsQCBPOptimal A y η x ↔ x ∈ qcbpFeasible A y η ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
        qcbpL1Obj p.1 + qcbpBallIndicator y η p.2)
        {p | A.toEuclideanLin p.1 = p.2} (x, A.toEuclideanLin x) := by
  rw [isQCBPOptimal_iff_feasible_and_isMinOn_univ, isMinOn_univ_iff_isMinOn_graph]

/-- Under nonempty feasibility, `IsQCBPOptimal` equals minimization on `{p | A p.1 = p.2}`. -/
theorem isQCBPOptimal_iff_isMinOn_graph {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} (hne : (qcbpFeasible A y η).Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} : IsQCBPOptimal A y η x ↔
      IsMinOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) ↦
        qcbpL1Obj p.1 + qcbpBallIndicator y η p.2)
        {p | A.toEuclideanLin p.1 = p.2} (x, A.toEuclideanLin x) := by
  rw [isQCBPOptimal_iff_isMinOn_univ hne, isMinOn_univ_iff_isMinOn_graph]

end Primal

/-! ### 2. Conjugates, Subdifferentials, and Erratum 1 Counterexample -/

section ConjugatesAndSubdifferentials
variable {m d : ℕ}

/-- The dual `ℓ_∞` closed unit ball `{u : EuclideanSpace ℝ (Fin d) | ∀ i, |u i| ≤ 1}`. -/
def qcbpInfBall : Set (EuclideanSpace ℝ (Fin d)) := {u | ∀ i, |u i| ≤ 1}

/-- Unfolding definition for `qcbpInfBall`. -/
lemma qcbpInfBall_def : (qcbpInfBall : Set (EuclideanSpace ℝ (Fin d))) = {u | ∀ i, |u i| ≤ 1} := rfl

/-- Coordinate characterization of `qcbpInfBall`. -/
@[simp, grind =] lemma mem_qcbpInfBall_iff {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ qcbpInfBall ↔ ∀ i, |u i| ≤ 1 := Iff.rfl

/-- Sup-norm closed ball identification of `qcbpInfBall`. -/
lemma setOf_pi_norm_le_one_eq_qcbpInfBall :
    {u : EuclideanSpace ℝ (Fin d) | ‖WithLp.ofLp u‖ ≤ 1} = qcbpInfBall := by
  ext u; simp only [Set.mem_ofPred_eq, mem_qcbpInfBall_iff, pi_norm_le_iff_of_nonneg zero_le_one,
    Real.norm_eq_abs]

/-- `0` lies in `qcbpInfBall`. -/
@[grind .] lemma zero_mem_qcbpInfBall : (0 : EuclideanSpace ℝ (Fin d)) ∈ qcbpInfBall :=
  fun _ ↦ by simp

/-- Symmetry of `qcbpInfBall` under negation. -/
@[grind =] lemma neg_mem_qcbpInfBall_iff {u : EuclideanSpace ℝ (Fin d)} :
    -u ∈ qcbpInfBall ↔ u ∈ qcbpInfBall := by simp [mem_qcbpInfBall_iff]

/-- `qcbpInfBall` is convex. -/
theorem convex_qcbpInfBall : Convex ℝ (qcbpInfBall (d := d)) := by
  intro x hx y hy a b ha hb hab i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have htri : |a * x i + b * y i| ≤ a * |x i| + b * |y i| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  linarith [htri, mul_le_mul_of_nonneg_left (hx i) ha, mul_le_mul_of_nonneg_left (hy i) hb]

/-- `qcbpInfBall` is closed. -/
theorem isClosed_qcbpInfBall : IsClosed (qcbpInfBall (d := d)) := by
  rw [← setOf_pi_norm_le_one_eq_qcbpInfBall]
  exact isClosed_Iic.preimage (continuous_norm.comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)))

/-- Exact Fenchel conjugate of `qcbpL1Obj`: `charIndicator qcbpInfBall`. -/
theorem fenchelConjugate_qcbpL1Obj (μ : EuclideanSpace ℝ (Fin d)) :
    TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj μ =
      VariationalAnalysis.charIndicator qcbpInfBall μ := by
  by_cases hμ : μ ∈ qcbpInfBall
  · rw [VariationalAnalysis.charIndicator_of_mem hμ]
    refine le_antisymm (TauCeti.fenchelConjugate_le _ fun x ↦ ?_)
      (by simpa using TauCeti.sub_le_fenchelConjugate (innerₗ _) qcbpL1Obj 0 μ)
    rw [innerₗ_apply_apply, qcbpL1Obj_def, ← EReal.coe_sub, EReal.coe_nonpos, sub_nonpos,
      PiLp.inner_apply, EuclideanSpace.l1Norm_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_; simp only [RCLike.inner_apply, conj_trivial]
    calc μ i * x i ≤ |μ i| * |x i| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ 1 * |x i| := mul_le_mul_of_nonneg_right (hμ i) (abs_nonneg _)
      _ = |x i| := one_mul _
  · rw [VariationalAnalysis.charIndicator_of_notMem hμ]
    simp only [mem_qcbpInfBall_iff, not_forall, not_le] at hμ; obtain ⟨i₀, hi₀⟩ := hμ
    by_contra hne_top
    obtain ⟨r, hr⟩ : ∃ r : ℝ, TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj μ = r :=
      ⟨_, (EReal.coe_toReal hne_top
        (TauCeti.fenchelConjugate_ne_bot _ (qcbpL1Obj_ne_top 0) μ)).symm⟩
    have hgap : 0 < |μ i₀| - 1 := sub_pos.2 hi₀
    set t : ℝ := (max r 0 + 1) / (|μ i₀| - 1)
    have ht_pos : 0 < t := div_pos (by positivity) hgap
    set x := (t * Real.signOne (μ i₀)) • EuclideanSpace.single i₀ (1 : ℝ)
    have hl1 : EuclideanSpace.l1Norm x = t := by simp [x, Real.abs_signOne, abs_of_pos ht_pos]
    have hinn : ⟪x, μ⟫_ℝ = t * |μ i₀| := by
      rw [real_inner_smul_left, EuclideanSpace.inner_single_left]
      simp [mul_assoc, Real.signOne_mul_self_eq_abs]
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ _) qcbpL1Obj x μ
    rw [innerₗ_apply_apply, qcbpL1Obj_def, hinn, hl1, ← EReal.coe_sub, hr, EReal.coe_le_coe_iff,
      ← mul_sub_one, show t * (|μ i₀| - 1) = max r 0 + 1 from div_mul_cancel₀ _ hgap.ne'] at hsub
    linarith [le_max_left r 0]

/-- Specialization of `fenchelConjugate_qcbpL1Obj` at `-Aᵀ.toEuclideanLin v`. -/
theorem fenchelConjugate_qcbpL1Obj_neg_transpose (A : Matrix (Fin m) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj (-Aᵀ.toEuclideanLin v) =
      VariationalAnalysis.charIndicator qcbpInfBall (-Aᵀ.toEuclideanLin v) :=
  fenchelConjugate_qcbpL1Obj (-Aᵀ.toEuclideanLin v)

/-- Subdifferential characterization of `qcbpL1Obj`. -/
theorem mem_subdifferential_qcbpL1Obj_iff (x μ : EuclideanSpace ℝ (Fin d)) :
    μ ∈ TauCeti.subdifferential (innerₗ _) qcbpL1Obj x ↔
      μ ∈ qcbpInfBall ∧ ⟪μ, x⟫_ℝ = EuclideanSpace.l1Norm x := by
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, fenchelConjugate_qcbpL1Obj,
    innerₗ_apply_apply, real_inner_comm x μ, qcbpL1Obj_def]
  by_cases hμ : μ ∈ qcbpInfBall
  · rw [VariationalAnalysis.charIndicator_of_mem hμ, add_zero, EReal.coe_eq_coe_iff, eq_comm]
    exact ⟨fun h ↦ ⟨hμ, h⟩, fun h ↦ h.2⟩
  · rw [VariationalAnalysis.charIndicator_of_notMem hμ,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; simp [hμ]

/-- Coordinatewise subdifferential characterization of `qcbpL1Obj`. -/
theorem mem_subdifferential_qcbpL1Obj_iff_coord (x μ : EuclideanSpace ℝ (Fin d)) :
    μ ∈ TauCeti.subdifferential (innerₗ _) qcbpL1Obj x ↔
      μ ∈ qcbpInfBall ∧ ∀ i, μ i * x i = |x i| := by
  rw [mem_subdifferential_qcbpL1Obj_iff]; refine and_congr_right fun hμ ↦ ?_
  have hnonneg : ∀ i : Fin d, 0 ≤ |x i| - μ i * x i := fun i ↦ by
    have hle : μ i * x i ≤ |μ i| * |x i| := (le_abs_self _).trans_eq (abs_mul _ _)
    linarith [mul_le_mul_of_nonneg_right (hμ i) (abs_nonneg (x i))]
  have hsum : ∑ i : Fin d, (|x i| - μ i * x i) = EuclideanSpace.l1Norm x - ⟪μ, x⟫_ℝ := by
    rw [Finset.sum_sub_distrib, EuclideanSpace.l1Norm_def, PiLp.inner_apply]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [eq_comm, ← sub_eq_zero, ← hsum, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i]
  exact ⟨fun h i ↦ (sub_eq_zero.1 (h i (Finset.mem_univ i))).symm,
    fun h i _ ↦ sub_eq_zero.2 (h i).symm⟩

/-- Boundary point `y + (η / ‖v‖) • v` belongs to `Metric.closedBall y η` when `0 ≤ η`. -/
lemma add_div_norm_smul_mem_closedBall {η : ℝ} (hη : 0 ≤ η) (y : EuclideanSpace ℝ (Fin m))
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    y + (η / ‖v‖) • v ∈ Metric.closedBall y η := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hη hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']

/-- Inner product of `y + (η / ‖v‖) • v` with nonzero `v` equals `⟪y, v⟫_ℝ + η * ‖v‖`. -/
lemma inner_add_div_norm_smul_eq (y : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    {v : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    ⟪y + (η / ‖v‖) • v, v⟫_ℝ = ⟪y, v⟫_ℝ + η * ‖v‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    div_mul_cancel₀ _ hv_pos.ne']

/-- Exact Fenchel conjugate of `qcbpBallIndicator` for `0 ≤ η`:
`((⟪y, v⟫_ℝ + η * ‖v‖ : ℝ) : EReal)`. -/
theorem fenchelConjugate_qcbpBallIndicator {η : ℝ} (hη : 0 ≤ η)
    (y v : EuclideanSpace ℝ (Fin m)) :
    TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v =
      ((⟪y, v⟫_ℝ + η * ‖v‖ : ℝ) : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun z ↦ ?_) ?_
  · by_cases hz : z ∈ Metric.closedBall y η
    · rw [qcbpBallIndicator_of_mem hz, sub_zero, innerₗ_apply_apply, EReal.coe_le_coe_iff]
      have hdist : ‖z - y‖ ≤ η := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
      have hsplit : ⟪z, v⟫_ℝ = ⟪y, v⟫_ℝ + ⟪z - y, v⟫_ℝ := by rw [← inner_add_left, add_sub_cancel]
      linarith [hsplit, real_inner_le_norm (z - y) v,
        mul_le_mul_of_nonneg_right hdist (norm_nonneg v)]
    · rw [qcbpBallIndicator_of_notMem hz, EReal.sub_top]; exact bot_le
  · by_cases hv : v = 0
    · subst hv; simpa [Metric.mem_closedBall_self hη] using
        TauCeti.sub_le_fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) y 0
    · simpa only [innerₗ_apply_apply, inner_add_div_norm_smul_eq y η hv,
        qcbpBallIndicator_of_mem (add_div_norm_smul_mem_closedBall hη y hv), sub_zero] using
        TauCeti.sub_le_fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) (y + (η / ‖v‖) • v) v

/-- Normal-cone characterization of the subdifferential of `qcbpBallIndicator`. -/
theorem mem_subdifferential_qcbpBallIndicator_iff (y : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (z v : EuclideanSpace ℝ (Fin m)) :
    v ∈ TauCeti.subdifferential (innerₗ _) (qcbpBallIndicator y η) z ↔
      z ∈ Metric.closedBall y η ∧ ∀ w ∈ Metric.closedBall y η, ⟪w - z, v⟫_ℝ ≤ 0 := by
  rw [qcbpBallIndicator_def, VariationalAnalysis.mem_subdifferential_charIndicator_iff]; rfl

/-- Cauchy–Schwarz characterization of the subdifferential of `qcbpBallIndicator` (`0 ≤ η`). -/
theorem mem_subdifferential_qcbpBallIndicator_iff_eq {η : ℝ} (hη : 0 ≤ η)
    (y z v : EuclideanSpace ℝ (Fin m)) :
    v ∈ TauCeti.subdifferential (innerₗ _) (qcbpBallIndicator y η) z ↔
      z ∈ Metric.closedBall y η ∧ ⟪z - y, v⟫_ℝ = η * ‖v‖ := by
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq,
    fenchelConjugate_qcbpBallIndicator hη, innerₗ_apply_apply]
  by_cases hz : z ∈ Metric.closedBall y η
  · rw [qcbpBallIndicator_of_mem hz, zero_add, EReal.coe_eq_coe_iff, inner_sub_left]
    exact ⟨fun h ↦ ⟨hz, by linarith⟩, fun h ↦ by linarith [h.2]⟩
  · rw [qcbpBallIndicator_of_notMem hz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; simp [hz]

/-- For `0 ≤ η` and `v ≠ 0`, `v ∈ ∂(qcbpBallIndicator y η)(y + (η / ‖v‖) • v)`. -/
theorem subdifferential_qcbpBallIndicator_argmax {η : ℝ} (hη : 0 ≤ η)
    (y : EuclideanSpace ℝ (Fin m)) {v : EuclideanSpace ℝ (Fin m)} (hv : v ≠ 0) :
    v ∈ TauCeti.subdifferential (innerₗ _) (qcbpBallIndicator y η) (y + (η / ‖v‖) • v) := by
  rw [mem_subdifferential_qcbpBallIndicator_iff_eq hη]
  refine ⟨add_div_norm_smul_mem_closedBall hη y hv, ?_⟩
  rw [add_sub_cancel_left]; have h := inner_add_div_norm_smul_eq y η hv
  rw [inner_add_left] at h; linarith

/-- Counterexample in dimensions `m = 1 < d = 2` (`η = 1 > 0`, `v ≠ 0`): the printed vector
`y + (η / ‖v‖) • v` has coordinate `2` whereas the true conjugate evaluates to `4`. -/
theorem erratum_fzConjugate_counterexample :
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let η : ℝ := 1
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
    (1 : ℕ) < 2 ∧ 0 < η ∧ v ≠ 0 ∧
      TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v = (4 : EReal) ∧
      y + (η / ‖v‖) • v = WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) ∧
      ((y + (η / ‖v‖) • v) 0 : EReal) ≠
        TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v := by
  intro y η v
  have hv_norm : ‖v‖ = 2 := by
    rw [EuclideanSpace.norm_eq]; simp only [v, Real.norm_eq_abs, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]; norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hconj : TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v = (4 : EReal) := by
    rw [fenchelConjugate_qcbpBallIndicator zero_le_one,
      show ⟪y, v⟫_ℝ = 2 from by rw [PiLp.inner_apply]; simp [y, v], hv_norm]; norm_cast
  have hvec : y + (η / ‖v‖) • v = WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) := by
    ext i; fin_cases i; simp only [y, η, v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv_norm]
    norm_num
  refine ⟨by decide, by norm_num [η], fun h0 ↦ by
    simpa [v] using congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0, hconj, hvec, ?_⟩
  rw [hconj, hvec]; change ((2 : ℝ) : EReal) ≠ ((4 : ℝ) : EReal)
  rw [ne_eq, EReal.coe_eq_coe_iff]; norm_num

end ConjugatesAndSubdifferentials

/-! ### 3. Lagrangian Dual and Fenchel–Rockafellar Bridge -/

section LagrangianAndDual
variable {m d : ℕ}

/-- The QCBP Lagrangian dual function `ℒ(v) = -f*(v) - g*(-Aᵀ v)`. -/
def qcbpLagrangianDual (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : EReal :=
  -TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v -
    TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj (-Aᵀ.toEuclideanLin v)

/-- Unfolding definition for `qcbpLagrangianDual`. -/
lemma qcbpLagrangianDual_def (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (η : ℝ) (v : EuclideanSpace ℝ (Fin m)) : qcbpLagrangianDual A y η v =
      -TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v -
        TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj (-Aᵀ.toEuclideanLin v) := rfl

/-- Negated-sum rewriting of `qcbpLagrangianDual` for `0 ≤ η`. -/
lemma qcbpLagrangianDual_eq_neg_add_of_nonneg (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hη : 0 ≤ η) (v : EuclideanSpace ℝ (Fin m)) :
    qcbpLagrangianDual A y η v =
      -(TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v +
        TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj (-Aᵀ.toEuclideanLin v)) := by
  rw [qcbpLagrangianDual_def, fenchelConjugate_qcbpBallIndicator hη]
  cases TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj (-Aᵀ.toEuclideanLin v) with
  | bot => rw [sub_eq_add_neg, EReal.neg_bot, ← EReal.coe_neg,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.add_bot, EReal.neg_bot]
  | coe r => rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_sub]; ring_nf
  | top => rw [sub_eq_add_neg, EReal.neg_top, EReal.add_bot,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.neg_top]

/-- Explicit real value of `qcbpLagrangianDual` on the dual feasible ball. -/
lemma qcbpLagrangianDual_of_mem_of_nonneg (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hη : 0 ≤ η) {v : EuclideanSpace ℝ (Fin m)}
    (hv : -Aᵀ.toEuclideanLin v ∈ qcbpInfBall) :
    qcbpLagrangianDual A y η v = -((⟪y, v⟫_ℝ + η * ‖v‖ : ℝ) : EReal) := by
  rw [qcbpLagrangianDual_def, fenchelConjugate_qcbpBallIndicator hη, fenchelConjugate_qcbpL1Obj,
    VariationalAnalysis.charIndicator_of_mem hv, sub_zero]

/-- Outside the dual feasible ball, `qcbpLagrangianDual` equals `⊥`. -/
lemma qcbpLagrangianDual_of_notMem_of_nonneg (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hη : 0 ≤ η) {v : EuclideanSpace ℝ (Fin m)}
    (hv : -Aᵀ.toEuclideanLin v ∉ qcbpInfBall) : qcbpLagrangianDual A y η v = ⊥ := by
  rw [qcbpLagrangianDual_def, fenchelConjugate_qcbpBallIndicator hη, fenchelConjugate_qcbpL1Obj,
    VariationalAnalysis.charIndicator_of_notMem hv]; simp [sub_eq_add_neg]

/-- The QCBP dual optimal value `⨆ v, qcbpLagrangianDual A y η v`. -/
def qcbpDualVal (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) : EReal :=
  ⨆ v : EuclideanSpace ℝ (Fin m), qcbpLagrangianDual A y η v

/-- Unfolding definition for `qcbpDualVal`. -/
lemma qcbpDualVal_def (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ) :
    qcbpDualVal A y η = ⨆ v : EuclideanSpace ℝ (Fin m), qcbpLagrangianDual A y η v := rfl

/-- Lower bound on `qcbpDualVal` at any dual variable `v`. -/
lemma le_qcbpDualVal (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : qcbpLagrangianDual A y η v ≤ qcbpDualVal A y η := le_iSup _ v

/-- Optimality predicate for a dual pair `(v, μ)` in the QCBP dual program. -/
def IsQCBPDualOptimal (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (μ : EuclideanSpace ℝ (Fin d)) : Prop :=
  -Aᵀ.toEuclideanLin v = μ ∧ ∀ v' μ', -Aᵀ.toEuclideanLin v' = μ' →
    -(TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v' +
        TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj μ') ≤
      -(TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v +
        TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj μ)

/-- Unfolding equivalence for `IsQCBPDualOptimal`. -/
lemma isQCBPDualOptimal_def (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (μ : EuclideanSpace ℝ (Fin d)) :
    IsQCBPDualOptimal A y η v μ ↔ -Aᵀ.toEuclideanLin v = μ ∧ ∀ v' μ',
      -Aᵀ.toEuclideanLin v' = μ' → -(TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η)
        v' + TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj μ') ≤ -(TauCeti.fenchelConjugate
        (innerₗ _) (qcbpBallIndicator y η) v + TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj μ) :=
  Iff.rfl

/-- Rewriting equivalence for `IsQCBPDualOptimal`. -/
@[simp, grind =] lemma isQCBPDualOptimal_iff {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} {v : EuclideanSpace ℝ (Fin m)}
    {μ : EuclideanSpace ℝ (Fin d)} :
    IsQCBPDualOptimal A y η v μ ↔ -Aᵀ.toEuclideanLin v = μ ∧ ∀ v' μ',
      -Aᵀ.toEuclideanLin v' = μ' → -(TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η)
        v' + TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj μ') ≤ -(TauCeti.fenchelConjugate
        (innerₗ _) (qcbpBallIndicator y η) v + TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj μ) :=
  Iff.rfl

/-- Characterization of `IsQCBPDualOptimal` via `IsMaxOn` on `qcbpLagrangianDual`. -/
lemma isQCBPDualOptimal_iff_isMaxOn_of_nonneg {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} (hη : 0 ≤ η)
    {v : EuclideanSpace ℝ (Fin m)} {μ : EuclideanSpace ℝ (Fin d)} :
    IsQCBPDualOptimal A y η v μ ↔
      -Aᵀ.toEuclideanLin v = μ ∧ IsMaxOn (qcbpLagrangianDual A y η) Set.univ v := by
  rw [isQCBPDualOptimal_iff]; refine and_congr_right ?_; rintro rfl
  simp only [isMaxOn_univ_iff, qcbpLagrangianDual_eq_neg_add_of_nonneg A y hη]
  exact ⟨fun h v' ↦ h v' (-Aᵀ.toEuclideanLin v') rfl, fun h v' _ hμ' ↦ hμ' ▸ h v'⟩

/-- Characterization of `IsQCBPDualOptimal` via attaining `qcbpDualVal`. -/
lemma isQCBPDualOptimal_iff_eq_qcbpDualVal_of_nonneg {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} (hη : 0 ≤ η)
    {v : EuclideanSpace ℝ (Fin m)} {μ : EuclideanSpace ℝ (Fin d)} :
    IsQCBPDualOptimal A y η v μ ↔
      -Aᵀ.toEuclideanLin v = μ ∧ qcbpLagrangianDual A y η v = qcbpDualVal A y η := by
  rw [isQCBPDualOptimal_iff_isMaxOn_of_nonneg hη]; refine and_congr_right fun _ ↦ ?_
  rw [isMaxOn_univ_iff, qcbpDualVal_def]
  exact ⟨fun h ↦ le_antisymm (le_iSup _ v) (iSup_le h), fun h v' ↦ h ▸ le_iSup _ v'⟩

/-- Exact Lagrangian dual identity: for `0 ≤ η`, minimizing the Lagrangian over `(x, z)` yields
`qcbpLagrangianDual A y η v`. -/
theorem iInf_lagrangian_eq_qcbpLagrangianDual (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hη : 0 ≤ η) (v : EuclideanSpace ℝ (Fin m)) :
    ⨅ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m), (qcbpL1Obj p.1 +
      qcbpBallIndicator y η p.2 + (⟪v, A.toEuclideanLin p.1 - p.2⟫_ℝ : EReal)) =
      qcbpLagrangianDual A y η v := by
  let u : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ EuclideanSpace.l1Norm x - ⟪x, -Aᵀ.toEuclideanLin v⟫_ℝ
  let W : EuclideanSpace ℝ (Fin m) → EReal := fun z ↦ qcbpBallIndicator y η z - (⟪z, v⟫_ℝ : EReal)
  have hneg_sub : ∀ (a : ℝ) (b : EReal), b ≠ ⊥ → -((a : EReal) - b) = b - (a : EReal) :=
    fun a b hb ↦ by
      cases b with
      | bot => exact (hb rfl).elim
      | coe r => rw [← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_sub]; ring_nf
      | top => simp
  have hcancel : ∀ (t : ℝ) (a : EReal), a + (t : EReal) + (-t : EReal) = a := fun t a ↦ by
    induction a with
    | bot => simp
    | coe r => rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
    | top => simp
  have hsplit : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m), qcbpL1Obj p.1 +
      qcbpBallIndicator y η p.2 + (⟪v, A.toEuclideanLin p.1 - p.2⟫_ℝ : EReal) =
      (u p.1 : EReal) + W p.2 := fun ⟨x, z⟩ ↦ by
    rw [show ⟪v, A.toEuclideanLin x - z⟫_ℝ = -⟪x, -Aᵀ.toEuclideanLin v⟫_ℝ - ⟪z, v⟫_ℝ by
      rw [inner_sub_right, Matrix.inner_toEuclideanLin_eq_inner_transpose, inner_neg_right,
        real_inner_comm x, real_inner_comm z, neg_neg]]
    by_cases hz : z ∈ Metric.closedBall y η
    · simp only [u, W, qcbpL1Obj_def, qcbpBallIndicator_of_mem hz, add_zero, zero_add,
        sub_eq_add_neg]; norm_cast; ring
    · simp only [u, W, qcbpL1Obj_def, qcbpBallIndicator_of_notMem hz,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_coe, EReal.top_sub_coe]
  have hneg_iSup_d : ∀ g : EuclideanSpace ℝ (Fin d) → EReal, -(⨆ i, g i) = ⨅ i, -g i :=
    fun g ↦ le_antisymm (le_iInf fun i ↦ EReal.neg_le_neg_iff.2 (le_iSup g i)) <| by
      rw [← neg_neg (⨅ i, -g i), EReal.neg_le_neg_iff]
      exact iSup_le fun i ↦ by rw [← neg_neg (g i), EReal.neg_le_neg_iff]; exact iInf_le _ i
  have hneg_iSup_m : ∀ g : EuclideanSpace ℝ (Fin m) → EReal, -(⨆ i, g i) = ⨅ i, -g i :=
    fun g ↦ le_antisymm (le_iInf fun i ↦ EReal.neg_le_neg_iff.2 (le_iSup g i)) <| by
      rw [← neg_neg (⨅ i, -g i), EReal.neg_le_neg_iff]
      exact iSup_le fun i ↦ by rw [← neg_neg (g i), EReal.neg_le_neg_iff]; exact iInf_le _ i
  have hU_eq : (⨅ x, (u x : EReal)) =
      -TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj (-Aᵀ.toEuclideanLin v) := by
    rw [TauCeti.fenchelConjugate_apply, hneg_iSup_d]
    exact iInf_congr fun x ↦ by
      rw [innerₗ_apply_apply, hneg_sub _ _ (qcbpL1Obj_ne_bot x), qcbpL1Obj_def, ← EReal.coe_sub]
  have hW_eq : (⨅ z, W z) = -TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v := by
    rw [TauCeti.fenchelConjugate_apply, hneg_iSup_m]
    exact iInf_congr fun z ↦ by
      rw [innerₗ_apply_apply, hneg_sub _ _ (qcbpBallIndicator_ne_bot y z η)]
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (⨅ z, W z) = r := by
    rw [hW_eq, fenchelConjugate_qcbpBallIndicator hη, ← EReal.coe_neg]; exact ⟨_, rfl⟩
  have hadd_iInf : ∀ s : ℝ, (s : EReal) + ⨅ z, W z = ⨅ z, ((s : EReal) + W z) := fun s ↦ by
    refine le_antisymm (le_iInf fun z ↦ add_le_add le_rfl (iInf_le W z)) ?_
    have hle : (⨅ z, ((s : EReal) + W z)) + (-s : EReal) ≤ ⨅ z, W z := le_iInf fun z ↦
      (add_le_add (iInf_le _ z) le_rfl).trans_eq (by rw [add_comm (s : EReal), hcancel s (W z)])
    calc ⨅ z, ((s : EReal) + W z)
        = (⨅ z, ((s : EReal) + W z)) + (-s : EReal) + (-(-s) : EReal) := (hcancel (-s) _).symm
      _ ≤ (s : EReal) + ⨅ z, W z := by
        rw [neg_neg, add_comm (s : EReal)]; exact add_le_add hle le_rfl
  calc ⨅ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m), (qcbpL1Obj p.1 +
        qcbpBallIndicator y η p.2 + (⟪v, A.toEuclideanLin p.1 - p.2⟫_ℝ : EReal))
      = ⨅ x, ((u x : EReal) + ⨅ z, W z) := by
        rw [iInf_congr hsplit, iInf_prod]; exact iInf_congr fun x ↦ (hadd_iInf (u x)).symm
    _ = (⨅ x, (u x : EReal)) + (⨅ z, W z) := by
        rw [hr, show (⨅ x, ((u x : EReal) + (r : EReal))) =
            ⨅ x, ((u x : EReal) - ((-r : ℝ) : EReal))
          from iInf_congr fun x ↦ by rw [sub_eq_add_neg, EReal.coe_neg, neg_neg],
          show (⨅ x, (u x : EReal)) + (r : EReal) = (⨅ x, (u x : EReal)) - ((-r : ℝ) : EReal)
          from by rw [sub_eq_add_neg, EReal.coe_neg, neg_neg], EReal.iInf_sub_coe]
    _ = qcbpLagrangianDual A y η v := by rw [hU_eq, hW_eq, add_comm, ← sub_eq_add_neg]; rfl

/-- Equivalence between `qcbpDualVal` and the constrained dual supremum over
`{p : _ × _ // -Aᵀ p.1 = p.2}` when `0 ≤ η`. -/
theorem qcbpDualVal_eq_iSup_pair (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m))
    {η : ℝ} (hη : 0 ≤ η) :
    qcbpDualVal A y η = ⨆ p : {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) //
        -Aᵀ.toEuclideanLin p.1 = p.2},
      -(TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) p.1.1 +
        TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj p.1.2) := by
  rw [qcbpDualVal_def]
  refine le_antisymm (iSup_le fun v ↦ ?_) (iSup_le fun ⟨⟨v, μ⟩, hμ⟩ ↦ ?_)
  · rw [qcbpLagrangianDual_eq_neg_add_of_nonneg A y hη v]
    exact le_iSup (fun p : {p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin d) //
        -Aᵀ.toEuclideanLin p.1 = p.2} ↦
      -(TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) p.1.1 +
        TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj p.1.2)) ⟨(v, -Aᵀ.toEuclideanLin v), rfl⟩
  · exact hμ ▸ (qcbpLagrangianDual_eq_neg_add_of_nonneg A y hη v).symm.trans_le
      (le_iSup (fun w ↦ qcbpLagrangianDual A y η w) v)

/-- Equivalence between `qcbpDualVal` and `TauCeti.fenchelDualVal`. -/
theorem qcbpDualVal_eq_fenchelDualVal (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {η : ℝ} (hη : 0 ≤ η) :
    qcbpDualVal A y η = TauCeti.fenchelDualVal qcbpL1Obj (qcbpBallIndicator y η)
      A.toEuclideanLin.toContinuousLinearMap := by
  rw [qcbpDualVal_def, TauCeti.fenchelDualVal_def]
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
  refine le_antisymm (iSup_le fun v ↦ ?_) (iSup_le fun yStar ↦ ?_)
  · rw [qcbpLagrangianDual_eq_neg_add_of_nonneg A y hη v]
    have hle := le_iSup (fun zStar : StrongDual ℝ (EuclideanSpace ℝ (Fin m)) ↦
      -(TauCeti.fenchelConjugate TauCeti.strongDualPairing qcbpL1Obj
          (-zStar.comp A.toEuclideanLin.toContinuousLinearMap) +
        TauCeti.fenchelConjugate TauCeti.strongDualPairing (qcbpBallIndicator y η) zStar)) (e v)
    have h1 : TauCeti.fenchelConjugate TauCeti.strongDualPairing (qcbpBallIndicator y η) (e v) =
        TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) v := by
      rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
      exact iSup_congr fun z ↦ by rw [TauCeti.strongDualPairing_apply,
        InnerProductSpace.toDual_apply_apply, innerₗ_apply_apply, real_inner_comm v]
    have h2 : TauCeti.fenchelConjugate TauCeti.strongDualPairing qcbpL1Obj
        (-(e v).comp A.toEuclideanLin.toContinuousLinearMap) =
        TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj (-Aᵀ.toEuclideanLin v) := by
      rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
      exact iSup_congr fun x ↦ by rw [TauCeti.strongDualPairing_apply, neg_apply,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        InnerProductSpace.toDual_apply_apply, Matrix.inner_toEuclideanLin_eq_inner_transpose,
        innerₗ_apply_apply, inner_neg_right, real_inner_comm x]
    simpa only [h1, h2, add_comm] using hle
  · refine le_trans ?_ (le_iSup (qcbpLagrangianDual A y η) (e.symm yStar))
    have h1 : TauCeti.fenchelConjugate TauCeti.strongDualPairing (qcbpBallIndicator y η)
        (e (e.symm yStar)) =
        TauCeti.fenchelConjugate (innerₗ _) (qcbpBallIndicator y η) (e.symm yStar) := by
      rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
      exact iSup_congr fun z ↦ by rw [TauCeti.strongDualPairing_apply,
        InnerProductSpace.toDual_apply_apply, innerₗ_apply_apply, real_inner_comm (e.symm yStar)]
    have h2 : TauCeti.fenchelConjugate TauCeti.strongDualPairing qcbpL1Obj
        (-(e (e.symm yStar)).comp A.toEuclideanLin.toContinuousLinearMap) =
        TauCeti.fenchelConjugate (innerₗ _) qcbpL1Obj (-Aᵀ.toEuclideanLin (e.symm yStar)) := by
      rw [TauCeti.fenchelConjugate_apply, TauCeti.fenchelConjugate_apply]
      exact iSup_congr fun x ↦ by rw [TauCeti.strongDualPairing_apply, neg_apply,
        ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        InnerProductSpace.toDual_apply_apply, Matrix.inner_toEuclideanLin_eq_inner_transpose,
        innerₗ_apply_apply, inner_neg_right, real_inner_comm x]
    rw [qcbpLagrangianDual_eq_neg_add_of_nonneg A y hη, ← h1, ← h2,
      show e (e.symm yStar) = yStar from e.apply_symm_apply yStar, add_comm]

end LagrangianAndDual

end Papers.arxiv_2104_02475

end

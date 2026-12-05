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

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2111_10489.FeedforwardNet

import Mathlib.Analysis.Convex.Combination

/-!
# Combustion Engine Design, Convex Hull Constraints, and Warmstart Algorithm

This module formalizes the combustion engine design and control surrogate problem, training-data
convex-hull constraints, and the warmstart selection algorithm from Section 2.1 of Dominic Yang,
Prasanna Balaprakash, and Sven Leyffer, *Modeling Design and Control Problems Involving Neural
Network Surrogates* (`arXiv:2111.10489v1`), together with a non-degenerate feasible witness.

## Main declarations

* `Papers.arxiv_2111_10489.EngineControlBounds`, `EngineControlBounds.InBox`,
  `Papers.arxiv_2111_10489.evalEngineOut`,
  `Papers.arxiv_2111_10489.IsEngineDesignFeasible`,
  `Papers.arxiv_2111_10489.IsEngineHullFeasible`,
  `Papers.arxiv_2111_10489.engineEmissionsObj`.
* `Papers.arxiv_2111_10489.warmstartEngineControl`,
  `Papers.arxiv_2111_10489.isEngineHullFeasible_warmstartEngineControl`,
  `Papers.arxiv_2111_10489.isEngineDesignFeasible_warmstartEngineControl`,
  `Papers.arxiv_2111_10489.warmstartEngineControl_step_le`,
  `Papers.arxiv_2111_10489.exists_concrete_engine_warmstart_witness`.

## Source correspondence

* Section 2.1 (`modeling.tex`, lines 31–38, 66–75, 126–139), ``,
  ``: `EngineControlBounds`, `IsEngineDesignFeasible`,
  `IsEngineHullFeasible`, `engineEmissionsObj`, `warmstartEngineControl`,
  `isEngineHullFeasible_warmstartEngineControl`,
  `isEngineDesignFeasible_warmstartEngineControl`, `warmstartEngineControl_step_le`, and
  `exists_concrete_engine_warmstart_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set
open scoped Topology

namespace Papers.arxiv_2111_10489

/-- Control box bounds $[f_{\min}, f_{\max}]$, $[r_{\min}, r_{\max}]$, and $[c_{\min}, c_{\max}]$
for fuel injection rate $f_t$, engine RPM $r_t$, and compression ratio $c$. -/
@[ext]
structure EngineControlBounds where
  /-- Minimum fuel injection (g/s). -/
  fMin : ℝ
  /-- Maximum fuel injection (g/s). -/
  fMax : ℝ
  /-- Minimum engine RPM (/s). -/
  rMin : ℝ
  /-- Maximum engine RPM (/s). -/
  rMax : ℝ
  /-- Minimum compression ratio. -/
  cMin : ℝ
  /-- Maximum compression ratio. -/
  cMax : ℝ

/-- Predicate stating that an input triple $x = (f, r, c) \in \mathbb{R}^3$ lies within the box
`bounds : EngineControlBounds`. -/
def EngineControlBounds.InBox (bounds : EngineControlBounds) (x : Fin 3 → ℝ) : Prop :=
  bounds.fMin ≤ x 0 ∧ x 0 ≤ bounds.fMax ∧
    bounds.rMin ≤ x 1 ∧ x 1 ≤ bounds.rMax ∧
    bounds.cMin ≤ x 2 ∧ x 2 ≤ bounds.cMax

/-- Definitional unfolding of `EngineControlBounds.InBox`. -/
lemma EngineControlBounds.inBox_def (bounds : EngineControlBounds) (x : Fin 3 → ℝ) :
    bounds.InBox x = (bounds.fMin ≤ x 0 ∧ x 0 ≤ bounds.fMax ∧
      bounds.rMin ≤ x 1 ∧ x 1 ≤ bounds.rMax ∧ bounds.cMin ≤ x 2 ∧ x 2 ≤ bounds.cMax) := rfl

@[simp, grind =]
lemma EngineControlBounds.inBox_iff (bounds : EngineControlBounds) (x : Fin 3 → ℝ) :
    bounds.InBox x ↔ bounds.fMin ≤ x 0 ∧ x 0 ≤ bounds.fMax ∧
      bounds.rMin ≤ x 1 ∧ x 1 ≤ bounds.rMax ∧ bounds.cMin ≤ x 2 ∧ x 2 ≤ bounds.cMax := Iff.rfl

/-- Predicted `(NO, CO, Torque)` vector in `Fin 3 → ℝ` evaluated by `net` at `x : Fin 3 → ℝ`. -/
noncomputable def evalEngineOut {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (hw0 : width 0 = 3) (hwL : width (Fin.last L) = 3)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  net.eval (x ∘ Fin.cast hw0) ∘ Fin.cast hwL.symm

/-- Definitional unfolding of `evalEngineOut`. -/
lemma evalEngineOut_def {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (hw0 : width 0 = 3) (hwL : width (Fin.last L) = 3)
    (x : Fin 3 → ℝ) :
    evalEngineOut net hw0 hwL x = net.eval (x ∘ Fin.cast hw0) ∘ Fin.cast hwL.symm := rfl

@[simp, grind =]
lemma evalEngineOut_apply {L : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (hw0 : width 0 = 3) (hwL : width (Fin.last L) = 3)
    (x : Fin 3 → ℝ) (j : Fin 3) :
    evalEngineOut net hw0 hwL x j = net.eval (x ∘ Fin.cast hw0) (Fin.cast hwL.symm j) := rfl

/-- Feasibility predicate for the multi-step combustion engine design and control surrogate
program over horizon `T`, where `net` maps `(f t, r t, c)` to `(NO t, CO t, Torque t)`. -/
def IsEngineDesignFeasible {L T : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (hw0 : width 0 = 3) (hwL : width (Fin.last L) = 3)
    (bounds : EngineControlBounds) (prescribedTorque : Fin T → ℝ)
    (f r : Fin T → ℝ) (c : ℝ) (noOut coOut torque : Fin T → ℝ) : Prop :=
  bounds.cMin ≤ c ∧ c ≤ bounds.cMax ∧
    ∀ t : Fin T,
      bounds.fMin ≤ f t ∧ f t ≤ bounds.fMax ∧ bounds.rMin ≤ r t ∧ r t ≤ bounds.rMax ∧
      noOut t = evalEngineOut net hw0 hwL ![f t, r t, c] 0 ∧
      coOut t = evalEngineOut net hw0 hwL ![f t, r t, c] 1 ∧
      torque t = evalEngineOut net hw0 hwL ![f t, r t, c] 2 ∧ prescribedTorque t ≤ torque t

/-- Definitional unfolding of `IsEngineDesignFeasible`. -/
lemma isEngineDesignFeasible_def {L T : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (hw0 : width 0 = 3) (hwL : width (Fin.last L) = 3)
    (bounds : EngineControlBounds) (prescribedTorque : Fin T → ℝ)
    (f r : Fin T → ℝ) (c : ℝ) (noOut coOut torque : Fin T → ℝ) :
    IsEngineDesignFeasible net hw0 hwL bounds prescribedTorque f r c noOut coOut torque =
      (bounds.cMin ≤ c ∧ c ≤ bounds.cMax ∧ ∀ t : Fin T,
        bounds.fMin ≤ f t ∧ f t ≤ bounds.fMax ∧ bounds.rMin ≤ r t ∧ r t ≤ bounds.rMax ∧
        noOut t = evalEngineOut net hw0 hwL ![f t, r t, c] 0 ∧
        coOut t = evalEngineOut net hw0 hwL ![f t, r t, c] 1 ∧
        torque t = evalEngineOut net hw0 hwL ![f t, r t, c] 2 ∧
        prescribedTorque t ≤ torque t) := rfl

@[simp, grind =]
lemma isEngineDesignFeasible_iff {L T : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (hw0 : width 0 = 3) (hwL : width (Fin.last L) = 3)
    (bounds : EngineControlBounds) (prescribedTorque : Fin T → ℝ)
    (f r : Fin T → ℝ) (c : ℝ) (noOut coOut torque : Fin T → ℝ) :
    IsEngineDesignFeasible net hw0 hwL bounds prescribedTorque f r c noOut coOut torque ↔
      bounds.cMin ≤ c ∧ c ≤ bounds.cMax ∧ ∀ t : Fin T,
        bounds.fMin ≤ f t ∧ f t ≤ bounds.fMax ∧ bounds.rMin ≤ r t ∧ r t ≤ bounds.rMax ∧
        noOut t = evalEngineOut net hw0 hwL ![f t, r t, c] 0 ∧
        coOut t = evalEngineOut net hw0 hwL ![f t, r t, c] 1 ∧
        torque t = evalEngineOut net hw0 hwL ![f t, r t, c] 2 ∧
        prescribedTorque t ≤ torque t := Iff.rfl

/-- Feasibility predicate for the engine design problem augmented with training-data convex hull
constraints `![f t, r t, c] ∈ convexHull ℝ (trainSet : Set (Fin 3 → ℝ))` for every `t : Fin T`. -/
def IsEngineHullFeasible {L T : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (hw0 : width 0 = 3) (hwL : width (Fin.last L) = 3)
    (bounds : EngineControlBounds) (trainSet : Finset (Fin 3 → ℝ)) (prescribedTorque : Fin T → ℝ)
    (f r : Fin T → ℝ) (c : ℝ) (noOut coOut torque : Fin T → ℝ) : Prop :=
  IsEngineDesignFeasible net hw0 hwL bounds prescribedTorque f r c noOut coOut torque ∧
    ∀ t : Fin T, ![f t, r t, c] ∈ convexHull ℝ (trainSet : Set (Fin 3 → ℝ))

/-- Definitional unfolding of `IsEngineHullFeasible`. -/
lemma isEngineHullFeasible_def {L T : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (hw0 : width 0 = 3) (hwL : width (Fin.last L) = 3)
    (bounds : EngineControlBounds) (trainSet : Finset (Fin 3 → ℝ)) (prescribedTorque : Fin T → ℝ)
    (f r : Fin T → ℝ) (c : ℝ) (noOut coOut torque : Fin T → ℝ) :
    IsEngineHullFeasible net hw0 hwL bounds trainSet prescribedTorque f r c noOut coOut torque =
      (IsEngineDesignFeasible net hw0 hwL bounds prescribedTorque f r c noOut coOut torque ∧
        ∀ t : Fin T, ![f t, r t, c] ∈ convexHull ℝ (trainSet : Set (Fin 3 → ℝ))) := rfl

@[simp, grind =]
lemma isEngineHullFeasible_iff {L T : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (hw0 : width 0 = 3) (hwL : width (Fin.last L) = 3)
    (bounds : EngineControlBounds) (trainSet : Finset (Fin 3 → ℝ)) (prescribedTorque : Fin T → ℝ)
    (f r : Fin T → ℝ) (c : ℝ) (noOut coOut torque : Fin T → ℝ) :
    IsEngineHullFeasible net hw0 hwL bounds trainSet prescribedTorque f r c noOut coOut torque ↔
      IsEngineDesignFeasible net hw0 hwL bounds prescribedTorque f r c noOut coOut torque ∧
        ∀ t : Fin T, ![f t, r t, c] ∈ convexHull ℝ (trainSet : Set (Fin 3 → ℝ)) := Iff.rfl

/-- Weighted cumulative emissions objective
$\sum_{t=0}^{T-1} (\mathrm{NO}_t + \lambda \mathrm{CO}_t) \Delta t$. -/
def engineEmissionsObj {T : ℕ} (lam dt : ℝ) (noOut coOut : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, (noOut t + lam * coOut t) * dt

/-- Definitional unfolding of `engineEmissionsObj`. -/
lemma engineEmissionsObj_def {T : ℕ} (lam dt : ℝ) (noOut coOut : Fin T → ℝ) :
    engineEmissionsObj lam dt noOut coOut = ∑ t : Fin T, (noOut t + lam * coOut t) * dt := rfl

/-- Warmstart control selection from training data: for each time step `t : Fin T`, selects a
point in `trainSet` with compression ratio `c₀` and predicted torque meeting `prescribedTorque t`
that minimizes per-step weighted emissions `NO + lam * CO` whenever such a point exists
(defaulting to `0` otherwise). -/
noncomputable def warmstartEngineControl {L T : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (hw0 : width 0 = 3) (hwL : width (Fin.last L) = 3)
    (lam : ℝ) (trainSet : Finset (Fin 3 → ℝ)) (c₀ : ℝ) (prescribedTorque : Fin T → ℝ)
    (t : Fin T) : Fin 3 → ℝ := by
  classical
  exact if h : ∃ x ∈ trainSet, x 2 = c₀ ∧ prescribedTorque t ≤ evalEngineOut net hw0 hwL x 2 then
    let slice := trainSet.filter fun x ↦ x 2 = c₀ ∧
      prescribedTorque t ≤ evalEngineOut net hw0 hwL x 2
    have hne : slice.Nonempty := by
      obtain ⟨x₀, hx₀, hc₀, htq₀⟩ := h
      exact ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hc₀, htq₀⟩⟩
    (Finset.exists_min_image slice
      (fun x ↦ evalEngineOut net hw0 hwL x 0 + lam * evalEngineOut net hw0 hwL x 1) hne).choose
  else 0

private lemma warmstartEngineControl_spec {L T : ℕ} {width : Fin (L + 1) → ℕ}
    {net : FeedforwardNet L width} {hw0 : width 0 = 3} {hwL : width (Fin.last L) = 3}
    (lam : ℝ) {trainSet : Finset (Fin 3 → ℝ)} {c₀ : ℝ} {prescribedTorque : Fin T → ℝ} {t : Fin T}
    (hslice : ∃ x ∈ trainSet, x 2 = c₀ ∧ prescribedTorque t ≤ evalEngineOut net hw0 hwL x 2) :
    let xStar := warmstartEngineControl net hw0 hwL lam trainSet c₀ prescribedTorque t
    xStar ∈ trainSet ∧ xStar 2 = c₀ ∧ prescribedTorque t ≤ evalEngineOut net hw0 hwL xStar 2 ∧
      ∀ x ∈ trainSet, x 2 = c₀ → prescribedTorque t ≤ evalEngineOut net hw0 hwL x 2 →
        evalEngineOut net hw0 hwL xStar 0 + lam * evalEngineOut net hw0 hwL xStar 1 ≤
          evalEngineOut net hw0 hwL x 0 + lam * evalEngineOut net hw0 hwL x 1 := by
  classical
  set slice := trainSet.filter fun x ↦ x 2 = c₀ ∧
    prescribedTorque t ≤ evalEngineOut net hw0 hwL x 2
  set cost : (Fin 3 → ℝ) → ℝ :=
    fun x ↦ evalEngineOut net hw0 hwL x 0 + lam * evalEngineOut net hw0 hwL x 1
  have hne : slice.Nonempty := by
    obtain ⟨x₀, hx₀, hc₀, htq₀⟩ := hslice
    exact ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hc₀, htq₀⟩⟩
  have hws : warmstartEngineControl net hw0 hwL lam trainSet c₀ prescribedTorque t =
      (Finset.exists_min_image slice cost hne).choose := by
    simp only [warmstartEngineControl, hslice, ↓reduceDIte]
  dsimp only; rw [hws]
  obtain ⟨hmem, hmin⟩ := (Finset.exists_min_image slice cost hne).choose_spec
  obtain ⟨hx_in, hxc, hxtq⟩ := Finset.mem_filter.mp hmem
  exact ⟨hx_in, hxc, hxtq, fun x hx hc htq ↦ hmin x (Finset.mem_filter.mpr ⟨hx, hc, htq⟩)⟩

/-- If all points of `trainSet` satisfy `bounds.InBox`, `bounds.cMin ≤ c₀ ≤ bounds.cMax`, and every
time step `t : Fin T` admits a training point with compression ratio `c₀` meeting
`prescribedTorque t`, then `warmstartEngineControl` yields a solution feasible for
`IsEngineHullFeasible` (and hence also `IsEngineDesignFeasible`). -/
theorem isEngineHullFeasible_warmstartEngineControl {L T : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (hw0 : width 0 = 3) (hwL : width (Fin.last L) = 3)
    (lam : ℝ) (bounds : EngineControlBounds) (trainSet : Finset (Fin 3 → ℝ))
    (c₀ : ℝ) (prescribedTorque : Fin T → ℝ) (hcMin : bounds.cMin ≤ c₀) (hcMax : c₀ ≤ bounds.cMax)
    (hbox : ∀ x ∈ trainSet, bounds.InBox x)
    (hfeas : ∀ t : Fin T,
      ∃ x ∈ trainSet, x 2 = c₀ ∧ prescribedTorque t ≤ evalEngineOut net hw0 hwL x 2) :
    let x_ws := warmstartEngineControl net hw0 hwL lam trainSet c₀ prescribedTorque
    IsEngineHullFeasible net hw0 hwL bounds trainSet prescribedTorque
      (fun t ↦ x_ws t 0) (fun t ↦ x_ws t 1) c₀
      (fun t ↦ evalEngineOut net hw0 hwL (x_ws t) 0)
      (fun t ↦ evalEngineOut net hw0 hwL (x_ws t) 1)
      (fun t ↦ evalEngineOut net hw0 hwL (x_ws t) 2) := by
  dsimp only
  refine ⟨⟨hcMin, hcMax, fun t ↦ ?_⟩, fun t ↦ ?_⟩
  · obtain ⟨hmem, hc_eq, htq, _⟩ := warmstartEngineControl_spec lam (hfeas t)
    have hbx := hbox _ hmem
    have hvec : ![warmstartEngineControl net hw0 hwL lam trainSet c₀ prescribedTorque t 0,
        warmstartEngineControl net hw0 hwL lam trainSet c₀ prescribedTorque t 1, c₀] =
        warmstartEngineControl net hw0 hwL lam trainSet c₀ prescribedTorque t := by
      ext i; fin_cases i <;> simp [hc_eq]
    rw [hvec]
    exact ⟨hbx.1, hbx.2.1, hbx.2.2.1, hbx.2.2.2.1, rfl, rfl, rfl, htq⟩
  · obtain ⟨hmem, hc_eq, _, _⟩ := warmstartEngineControl_spec lam (hfeas t)
    have hvec : ![warmstartEngineControl net hw0 hwL lam trainSet c₀ prescribedTorque t 0,
        warmstartEngineControl net hw0 hwL lam trainSet c₀ prescribedTorque t 1, c₀] =
        warmstartEngineControl net hw0 hwL lam trainSet c₀ prescribedTorque t := by
      ext i; fin_cases i <;> simp [hc_eq]
    rw [hvec]
    exact subset_convexHull ℝ (trainSet : Set (Fin 3 → ℝ)) hmem

/-- Under the hypotheses of `isEngineHullFeasible_warmstartEngineControl`, the warmstart controls
satisfy `IsEngineDesignFeasible`. -/
theorem isEngineDesignFeasible_warmstartEngineControl {L T : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (hw0 : width 0 = 3) (hwL : width (Fin.last L) = 3)
    (lam : ℝ) (bounds : EngineControlBounds) (trainSet : Finset (Fin 3 → ℝ))
    (c₀ : ℝ) (prescribedTorque : Fin T → ℝ) (hcMin : bounds.cMin ≤ c₀) (hcMax : c₀ ≤ bounds.cMax)
    (hbox : ∀ x ∈ trainSet, bounds.InBox x)
    (hfeas : ∀ t : Fin T,
      ∃ x ∈ trainSet, x 2 = c₀ ∧ prescribedTorque t ≤ evalEngineOut net hw0 hwL x 2) :
    let x_ws := warmstartEngineControl net hw0 hwL lam trainSet c₀ prescribedTorque
    IsEngineDesignFeasible net hw0 hwL bounds prescribedTorque
      (fun t ↦ x_ws t 0) (fun t ↦ x_ws t 1) c₀
      (fun t ↦ evalEngineOut net hw0 hwL (x_ws t) 0)
      (fun t ↦ evalEngineOut net hw0 hwL (x_ws t) 1)
      (fun t ↦ evalEngineOut net hw0 hwL (x_ws t) 2) :=
  (isEngineHullFeasible_warmstartEngineControl net hw0 hwL lam bounds trainSet c₀ prescribedTorque
    hcMin hcMax hbox hfeas).1

/-- Per-step optimality of `warmstartEngineControl`: at each time step `t`, the selected training
control achieves minimal weighted emissions `NO + lam * CO` among all points in `trainSet` with
compression ratio `c₀` whose predicted torque meets `prescribedTorque t`. -/
theorem warmstartEngineControl_step_le {L T : ℕ} {width : Fin (L + 1) → ℕ}
    (net : FeedforwardNet L width) (hw0 : width 0 = 3) (hwL : width (Fin.last L) = 3)
    (lam : ℝ) (trainSet : Finset (Fin 3 → ℝ)) (c₀ : ℝ) (prescribedTorque : Fin T → ℝ)
    (t : Fin T) {x : Fin 3 → ℝ} (hx : x ∈ trainSet) (hxc : x 2 = c₀)
    (hxtq : prescribedTorque t ≤ evalEngineOut net hw0 hwL x 2) :
    let x_ws := warmstartEngineControl net hw0 hwL lam trainSet c₀ prescribedTorque t
    evalEngineOut net hw0 hwL x_ws 0 + lam * evalEngineOut net hw0 hwL x_ws 1 ≤
      evalEngineOut net hw0 hwL x 0 + lam * evalEngineOut net hw0 hwL x 1 :=
  (warmstartEngineControl_spec lam ⟨x, hx, hxc, hxtq⟩).2.2.2 x hx hxc hxtq

/-- Concrete non-degenerate 1-layer ReLU engine network (`width = fun _ ↦ 3`, horizon `T = 2`,
two training points at fixed compression ratio `c₀ = 10` plus a third training point at `c = 9.5`)
on which `warmstartEngineControl` produces a convex-hull-feasible trajectory selecting distinct
optimal controls across low and high torque demands. -/
theorem exists_concrete_engine_warmstart_witness :
    ∃ (net : FeedforwardNet 1 (fun _ ↦ 3)) (bounds : EngineControlBounds)
      (trainSet : Finset (Fin 3 → ℝ)) (prescribedTorque : Fin 2 → ℝ),
      let x_ws := warmstartEngineControl net rfl rfl 1 trainSet 10 prescribedTorque
      IsEngineHullFeasible net rfl rfl bounds trainSet prescribedTorque
        (fun t ↦ x_ws t 0) (fun t ↦ x_ws t 1) 10
        (fun t ↦ evalEngineOut net rfl rfl (x_ws t) 0)
        (fun t ↦ evalEngineOut net rfl rfl (x_ws t) 1)
        (fun t ↦ evalEngineOut net rfl rfl (x_ws t) 2) ∧
      x_ws 0 ≠ x_ws 1 := by
  classical
  let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 1 else if j.val = 2 then 2 else 0)
    else if i.val = 1 then (if j.val = 1 then 1 else 0) else 0
  let net : FeedforwardNet 1 (fun _ ↦ 3) := { weight := fun _ ↦ W, bias := fun _ ↦ 0 }
  let bounds : EngineControlBounds :=
    { fMin := 8, fMax := 32, rMin := 100, rMax := 300, cMin := 9, cMax := 11 }
  let p1 : Fin 3 → ℝ := ![10, 120, 10]
  let p2 : Fin 3 → ℝ := ![20, 200, 10]
  let p3 : Fin 3 → ℝ := ![15, 150, 9.5]
  let trainSet : Finset (Fin 3 → ℝ) := {p1, p2, p3}
  let prescribedTorque : Fin 2 → ℝ := ![15, 35]
  have heval : ∀ x : Fin 3 → ℝ, 0 ≤ x 0 → 0 ≤ x 1 →
      evalEngineOut net rfl rfl x = ![x 0, x 1, 2 * x 0] := by
    intro x hx0 hx1; ext j
    rw [evalEngineOut_apply, FeedforwardNet.eval_one_layer]
    dsimp only
    rw [FeedforwardNet.layerAffine_apply, dotProduct, Fin.sum_univ_three]
    fin_cases j <;>
      simp only [net, W, Matrix.of_apply, Pi.zero_apply, add_zero, Fin.val_zero, Fin.val_one,
        Fin.val_two, Fin.cast_refl, id_eq, Function.comp_id] <;> norm_num
    · exact Real.relu_of_nonneg hx0
    · exact Real.relu_of_nonneg hx1
    · exact Real.relu_of_nonneg (by linarith)
  have heval_p1 : evalEngineOut net rfl rfl p1 = ![10, 120, 20] := by
    rw [heval p1 (by norm_num [p1]) (by norm_num [p1])]; norm_num [p1]
  have heval_p2 : evalEngineOut net rfl rfl p2 = ![20, 200, 40] := by
    rw [heval p2 (by norm_num [p2]) (by norm_num [p2])]; norm_num [p2]
  have hbox : ∀ x ∈ trainSet, bounds.InBox x := by
    intro x hx; simp only [trainSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [EngineControlBounds.inBox_iff, bounds, p1, p2, p3] <;>
      norm_num
  have hfeas : ∀ t : Fin 2,
      ∃ x ∈ trainSet, x 2 = 10 ∧ prescribedTorque t ≤ evalEngineOut net rfl rfl x 2 := by
    intro t; fin_cases t
    · refine ⟨p1, by simp [trainSet], by simp [p1], ?_⟩; rw [heval_p1]; norm_num [prescribedTorque]
    · refine ⟨p2, by simp [trainSet], by simp [p2], ?_⟩; rw [heval_p2]; norm_num [prescribedTorque]
  refine ⟨net, bounds, trainSet, prescribedTorque,
    isEngineHullFeasible_warmstartEngineControl net rfl rfl 1 bounds trainSet 10 prescribedTorque
      (by norm_num [bounds]) (by norm_num [bounds]) hbox hfeas, ?_⟩
  intro heq
  have h0_le : evalEngineOut net rfl rfl
        (warmstartEngineControl net rfl rfl 1 trainSet 10 prescribedTorque 0) 0 +
      1 * evalEngineOut net rfl rfl
        (warmstartEngineControl net rfl rfl 1 trainSet 10 prescribedTorque 0) 1 ≤
      evalEngineOut net rfl rfl p1 0 + 1 * evalEngineOut net rfl rfl p1 1 :=
    warmstartEngineControl_step_le net rfl rfl 1 trainSet 10 prescribedTorque 0
      (x := p1) (by simp [trainSet]) (by simp [p1]) (by rw [heval_p1]; norm_num [prescribedTorque])
  obtain ⟨hx1_mem, hx1_c, hx1_tq, _⟩ :=
    warmstartEngineControl_spec (net := net) (hw0 := rfl) (hwL := rfl) 1 (hfeas 1)
  simp only [trainSet, Finset.mem_insert, Finset.mem_singleton] at hx1_mem
  rcases hx1_mem with hx1 | hx1 | hx1
  · rw [hx1, heval_p1] at hx1_tq; norm_num [prescribedTorque] at hx1_tq
  · rw [heq, hx1, heval_p2, heval_p1] at h0_le; norm_num at h0_le
  · rw [hx1] at hx1_c; norm_num [p3] at hx1_c

end Papers.arxiv_2111_10489

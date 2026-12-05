module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Beasley, "A discrete optimisation
   approach for target path planning whilst evading sensors", arXiv:2106.08826 (June 2021, rev.
   September 2021), https://arxiv.org/abs/2106.08826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_08826.DetectionProb
public import Papers.arxiv_2106_08826.Knockout

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Sensor Confusion Formulation, Log-Linearisation, and Required PED Cuts

Formalization of sensor confusion variables, time-window activation, combined action cost budget,
excess-agent elimination, Fortet conjunction linearisation (`Optimization.IsConjLinearized`),
logarithmic `PED` linearisation, and required-`PED` valid inequalities from Section 5 of J. E.
Beasley, *A discrete optimisation approach for target path planning
whilst evading sensors* (`arXiv:2106.08826`, June 2021, rev. September 2021).

## Main declarations

- **Variables and constraints**: `Papers.arxiv_2106_08826.IsBinaryConfusionVars`,
  `Papers.arxiv_2106_08826.confusionWindowCount`,
  `Papers.arxiv_2106_08826.SatisfiesConfusionActive`,
  `Papers.arxiv_2106_08826.SatisfiesConfusionWhenActive`,
  `Papers.arxiv_2106_08826.SatisfiesActionBudget`,
  `Papers.arxiv_2106_08826.SatisfiesExcessAgentsAction`,
  `Papers.arxiv_2106_08826.SatisfiesConfusionDelta`,
  `Papers.arxiv_2106_08826.IsConfusionFeasible`.
- **PED & log-linearisation**: `Papers.arxiv_2106_08826.confusionPathPED`,
  `Papers.arxiv_2106_08826.confusionRatioPED`, `Papers.arxiv_2106_08826.confusionDeltaPED`,
  `Papers.arxiv_2106_08826.logConfusionPathPED`,
  `Papers.arxiv_2106_08826.confusionPathPED_eq_confusionRatioPED`,
  `Papers.arxiv_2106_08826.confusionRatioPED_eq_confusionDeltaPED`,
  `Papers.arxiv_2106_08826.log_confusionDeltaPED`,
  `Papers.arxiv_2106_08826.confusionPathPED_eq_exp_log`,
  `Papers.arxiv_2106_08826.pathPED_le_confusionPathPED`.
- **Required PED cuts**: `Papers.arxiv_2106_08826.SatisfiesRequiredPED`,
  `Papers.arxiv_2106_08826.SatisfiesRequiredLogPED`,
  `Papers.arxiv_2106_08826.SatisfiesRequiredConfusionCut`,
  `Papers.arxiv_2106_08826.SatisfiesRequiredZeroCut`,
  `Papers.arxiv_2106_08826.satisfiesRequiredPED_iff_log`,
  `Papers.arxiv_2106_08826.satisfiesRequiredConfusionCut_of_requiredPED`,
  `Papers.arxiv_2106_08826.satisfiesRequiredZeroCut_of_requiredPED`,
  `Papers.arxiv_2106_08826.requiredZeroCut_sharpness_without_conf_ge`,
  `Papers.arxiv_2106_08826.confusion_fin3_witness`.

## Source correspondence

Corresponds to `report.tex` (`arXiv:2106.08826`):
- Section 5: confusion variables,
  Fortet conjunction linearisation, and logarithmic `PED` form.
- Section 5.1: required `PED`
  constraint, log-linearisation, and valid vertex cuts.

## Formalization Notes

None in this module (see `MultiAgentReduction.lean` for `\label{reduction2}` under multi-agent
knockout and confusion).
-/

@[expose] public section

namespace Papers.arxiv_2106_08826

/-! ### Confusion variables and Section 5 linear constraints -/

section ConfusionDefs

variable {V α : Type*} {T : ℕ}

/-- Binary integrality of confusion initiations `β a t`, confusion-active indicators `z t`, and
bilinear conjunction variables `δ a t v`. -/
def IsBinaryConfusionVars (β : α → Fin (T + 1) → ℝ) (z : Fin (T + 1) → ℝ)
    (δ : α → Fin (T + 1) → V → ℝ) : Prop :=
  (∀ a t, Optimization.IsBinary (β a t)) ∧ (∀ t, Optimization.IsBinary (z t)) ∧
    (∀ a t v, Optimization.IsBinary (δ a t v))

lemma isBinaryConfusionVars_def (β : α → Fin (T + 1) → ℝ) (z : Fin (T + 1) → ℝ)
    (δ : α → Fin (T + 1) → V → ℝ) :
    IsBinaryConfusionVars β z δ = ((∀ a t, Optimization.IsBinary (β a t)) ∧
      (∀ t, Optimization.IsBinary (z t)) ∧ (∀ a t v, Optimization.IsBinary (δ a t v))) := rfl

@[simp, grind =]
lemma isBinaryConfusionVars_iff {β : α → Fin (T + 1) → ℝ} {z : Fin (T + 1) → ℝ}
    {δ : α → Fin (T + 1) → V → ℝ} :
    IsBinaryConfusionVars β z δ ↔ (∀ a t, Optimization.IsBinary (β a t)) ∧
      (∀ t, Optimization.IsBinary (z t)) ∧ (∀ a t v, Optimization.IsBinary (δ a t v)) := Iff.rfl

lemma IsBinaryConfusionVars.beta {β : α → Fin (T + 1) → ℝ} {z : Fin (T + 1) → ℝ}
    {δ : α → Fin (T + 1) → V → ℝ} (h : IsBinaryConfusionVars β z δ) :
    ∀ a t, Optimization.IsBinary (β a t) := h.1

lemma IsBinaryConfusionVars.z {β : α → Fin (T + 1) → ℝ} {z : Fin (T + 1) → ℝ}
    {δ : α → Fin (T + 1) → V → ℝ} (h : IsBinaryConfusionVars β z δ) :
    ∀ t, Optimization.IsBinary (z t) := h.2.1

lemma IsBinaryConfusionVars.delta {β : α → Fin (T + 1) → ℝ} {z : Fin (T + 1) → ℝ}
    {δ : α → Fin (T + 1) → V → ℝ} (h : IsBinaryConfusionVars β z δ) :
    ∀ a t v, Optimization.IsBinary (δ a t v) := h.2.2

/-- Total number of confusion actions initiated in the active window `[max 1 (t - Δc a), t]`
summing over all agents `a` (RHS of Equation `\label{c1}`). -/
def confusionWindowCount [Fintype α] (Δc : α → ℕ) (β : α → Fin (T + 1) → ℝ)
    (t : Fin (T + 1)) : ℝ :=
  ∑ a : α, ∑ τ ∈ Finset.univ.filter
    (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δc a) ≤ τ.val ∧ τ.val ≤ t.val), β a τ

lemma confusionWindowCount_def [Fintype α] (Δc : α → ℕ) (β : α → Fin (T + 1) → ℝ)
    (t : Fin (T + 1)) : confusionWindowCount Δc β t =
      ∑ a : α, ∑ τ ∈ Finset.univ.filter
        (fun τ : Fin (T + 1) ↦ max 1 (t.val - Δc a) ≤ τ.val ∧ τ.val ≤ t.val), β a τ := rfl

lemma confusionWindowCount_nonneg [Fintype α] (Δc : α → ℕ) {β : α → Fin (T + 1) → ℝ}
    (hnn : ∀ a τ, 0 ≤ β a τ) (t : Fin (T + 1)) : 0 ≤ confusionWindowCount Δc β t := by
  rw [confusionWindowCount_def]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun τ _ ↦ hnn a τ

@[simp, grind =]
lemma confusionWindowCount_zero [Fintype α] (Δc : α → ℕ) (t : Fin (T + 1)) :
    confusionWindowCount Δc (fun _ _ ↦ (0 : ℝ)) t = 0 := by
  rw [confusionWindowCount_def]; simp

/-- Confusion activation constraint: `z t = confusionWindowCount Δc β t` for
every positive time step `t ≥ 1`. -/
def SatisfiesConfusionActive [Fintype α] (Δc : α → ℕ) (β : α → Fin (T + 1) → ℝ)
    (z : Fin (T + 1) → ℝ) : Prop :=
  ∀ t : Fin (T + 1), 0 < t.val → z t = confusionWindowCount Δc β t

lemma satisfiesConfusionActive_def [Fintype α] (Δc : α → ℕ) (β : α → Fin (T + 1) → ℝ)
    (z : Fin (T + 1) → ℝ) : SatisfiesConfusionActive Δc β z =
      (∀ t : Fin (T + 1), 0 < t.val → z t = confusionWindowCount Δc β t) := rfl

@[simp, grind =]
lemma satisfiesConfusionActive_iff [Fintype α] {Δc : α → ℕ} {β : α → Fin (T + 1) → ℝ}
    {z : Fin (T + 1) → ℝ} : SatisfiesConfusionActive Δc β z ↔
      ∀ t : Fin (T + 1), 0 < t.val → z t = confusionWindowCount Δc β t := Iff.rfl

/-- Active-agent requirement for initiating confusion: `β a t ≤ 1 - x a t none`
for every agent `a` and positive time `t ≥ 1`. -/
def SatisfiesConfusionWhenActive (x : α → Fin (T + 1) → Option V → ℝ)
    (β : α → Fin (T + 1) → ℝ) : Prop :=
  ∀ a (t : Fin (T + 1)), 0 < t.val → β a t ≤ 1 - x a t none

lemma satisfiesConfusionWhenActive_def (x : α → Fin (T + 1) → Option V → ℝ)
    (β : α → Fin (T + 1) → ℝ) : SatisfiesConfusionWhenActive x β =
      (∀ a (t : Fin (T + 1)), 0 < t.val → β a t ≤ 1 - x a t none) := rfl

@[simp, grind =]
lemma satisfiesConfusionWhenActive_iff {x : α → Fin (T + 1) → Option V → ℝ}
    {β : α → Fin (T + 1) → ℝ} : SatisfiesConfusionWhenActive x β ↔
      ∀ a (t : Fin (T + 1)), 0 < t.val → β a t ≤ 1 - x a t none := Iff.rfl

/-- Combined knockout and confusion budget constraint. -/
def SatisfiesActionBudget [Fintype V] [Fintype α] (C Cc : α → ℝ) (B : ℝ)
    (αVar : α → Fin (T + 1) → V → ℝ) (β : α → Fin (T + 1) → ℝ) : Prop :=
  (∑ a : α, ∑ v : V,
    ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), C a * αVar a t v) +
  (∑ a : α,
    ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), Cc a * β a t) ≤ B

lemma satisfiesActionBudget_def [Fintype V] [Fintype α] (C Cc : α → ℝ) (B : ℝ)
    (αVar : α → Fin (T + 1) → V → ℝ) (β : α → Fin (T + 1) → ℝ) :
    SatisfiesActionBudget C Cc B αVar β =
      ((∑ a : α, ∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        C a * αVar a t v) +
      (∑ a : α, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        Cc a * β a t) ≤ B) := rfl

@[simp, grind =]
lemma satisfiesActionBudget_iff [Fintype V] [Fintype α] {C Cc : α → ℝ} {B : ℝ}
    {αVar : α → Fin (T + 1) → V → ℝ} {β : α → Fin (T + 1) → ℝ} :
    SatisfiesActionBudget C Cc B αVar β ↔
      (∑ a : α, ∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        C a * αVar a t v) +
      (∑ a : α, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        Cc a * β a t) ≤ B := Iff.rfl

/-- Excess-agent elimination with knockout and confusion actions. -/
def SatisfiesExcessAgentsAction [Fintype V] (x : α → Fin (T + 1) → Option V → ℝ)
    (αVar : α → Fin (T + 1) → V → ℝ) (β : α → Fin (T + 1) → ℝ) (target : V) : Prop :=
  ∀ a (hT : 0 < T),
    1 - (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some target)) -
      (∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), αVar a t v) -
      (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), β a t) ≤
      x a ⟨1, Nat.succ_lt_succ hT⟩ none

lemma satisfiesExcessAgentsAction_def [Fintype V] (x : α → Fin (T + 1) → Option V → ℝ)
    (αVar : α → Fin (T + 1) → V → ℝ) (β : α → Fin (T + 1) → ℝ) (target : V) :
    SatisfiesExcessAgentsAction x αVar β target = (∀ a (hT : 0 < T),
      1 - (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some target)) -
        (∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), αVar a t v) -
        (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), β a t) ≤
        x a ⟨1, Nat.succ_lt_succ hT⟩ none) := rfl

@[simp, grind =]
lemma satisfiesExcessAgentsAction_iff [Fintype V] {x : α → Fin (T + 1) → Option V → ℝ}
    {αVar : α → Fin (T + 1) → V → ℝ} {β : α → Fin (T + 1) → ℝ} {target : V} :
    SatisfiesExcessAgentsAction x αVar β target ↔ ∀ a (hT : 0 < T),
      1 - (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), x a t (some target)) -
        (∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), αVar a t v) -
        (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), β a t) ≤
        x a ⟨1, Nat.succ_lt_succ hT⟩ none := Iff.rfl

/-- Fortet linearisation of `δ a t v = x a t (some v) * z t` (`\label{c4}` and `\label{c4a}`)
for `t ≥ 1` and `v ≠ target`. -/
def SatisfiesConfusionDelta (target : V) (x : α → Fin (T + 1) → Option V → ℝ)
    (z : Fin (T + 1) → ℝ) (δ : α → Fin (T + 1) → V → ℝ) : Prop :=
  ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target →
    x a t (some v) + z t - 1 ≤ δ a t v ∧ δ a t v ≤ x a t (some v) ∧ δ a t v ≤ z t

lemma satisfiesConfusionDelta_def (target : V) (x : α → Fin (T + 1) → Option V → ℝ)
    (z : Fin (T + 1) → ℝ) (δ : α → Fin (T + 1) → V → ℝ) :
    SatisfiesConfusionDelta target x z δ = (∀ a (t : Fin (T + 1)) (v : V),
      0 < t.val → v ≠ target →
        x a t (some v) + z t - 1 ≤ δ a t v ∧ δ a t v ≤ x a t (some v) ∧ δ a t v ≤ z t) := rfl

@[simp, grind =]
lemma satisfiesConfusionDelta_iff {target : V} {x : α → Fin (T + 1) → Option V → ℝ}
    {z : Fin (T + 1) → ℝ} {δ : α → Fin (T + 1) → V → ℝ} :
    SatisfiesConfusionDelta target x z δ ↔ ∀ a (t : Fin (T + 1)) (v : V),
      0 < t.val → v ≠ target →
        x a t (some v) + z t - 1 ≤ δ a t v ∧ δ a t v ≤ x a t (some v) ∧ δ a t v ≤ z t := Iff.rfl

/-- Combined Section 5 confusion feasibility bundle. -/
def IsConfusionFeasible [Fintype V] [Fintype α] (C Cc : α → ℝ) (B : ℝ) (Δc : α → ℕ)
    (target : V) (x : α → Fin (T + 1) → Option V → ℝ) (αVar : α → Fin (T + 1) → V → ℝ)
    (β : α → Fin (T + 1) → ℝ) (z : Fin (T + 1) → ℝ) (δ : α → Fin (T + 1) → V → ℝ) : Prop :=
  IsBinaryConfusionVars β z δ ∧ SatisfiesConfusionActive Δc β z ∧
    SatisfiesConfusionWhenActive x β ∧ SatisfiesActionBudget C Cc B αVar β ∧
    SatisfiesConfusionDelta target x z δ

lemma isConfusionFeasible_def [Fintype V] [Fintype α] (C Cc : α → ℝ) (B : ℝ) (Δc : α → ℕ)
    (target : V) (x : α → Fin (T + 1) → Option V → ℝ) (αVar : α → Fin (T + 1) → V → ℝ)
    (β : α → Fin (T + 1) → ℝ) (z : Fin (T + 1) → ℝ) (δ : α → Fin (T + 1) → V → ℝ) :
    IsConfusionFeasible C Cc B Δc target x αVar β z δ =
      (IsBinaryConfusionVars β z δ ∧ SatisfiesConfusionActive Δc β z ∧
        SatisfiesConfusionWhenActive x β ∧ SatisfiesActionBudget C Cc B αVar β ∧
        SatisfiesConfusionDelta target x z δ) := rfl

@[simp, grind =]
lemma isConfusionFeasible_iff [Fintype V] [Fintype α] {C Cc : α → ℝ} {B : ℝ} {Δc : α → ℕ}
    {target : V} {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    {β : α → Fin (T + 1) → ℝ} {z : Fin (T + 1) → ℝ} {δ : α → Fin (T + 1) → V → ℝ} :
    IsConfusionFeasible C Cc B Δc target x αVar β z δ ↔
      IsBinaryConfusionVars β z δ ∧ SatisfiesConfusionActive Δc β z ∧
        SatisfiesConfusionWhenActive x β ∧ SatisfiesActionBudget C Cc B αVar β ∧
        SatisfiesConfusionDelta target x z δ := Iff.rfl

section ConfusionProjections
variable [Fintype V] [Fintype α] {C Cc : α → ℝ} {B : ℝ} {Δc : α → ℕ} {target : V}
  {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
  {β : α → Fin (T + 1) → ℝ} {z : Fin (T + 1) → ℝ} {δ : α → Fin (T + 1) → V → ℝ}

lemma IsConfusionFeasible.binary (h : IsConfusionFeasible C Cc B Δc target x αVar β z δ) :
    IsBinaryConfusionVars β z δ := h.1
lemma IsConfusionFeasible.active (h : IsConfusionFeasible C Cc B Δc target x αVar β z δ) :
    SatisfiesConfusionActive Δc β z := h.2.1
lemma IsConfusionFeasible.whenActive (h : IsConfusionFeasible C Cc B Δc target x αVar β z δ) :
    SatisfiesConfusionWhenActive x β := h.2.2.1
lemma IsConfusionFeasible.budget (h : IsConfusionFeasible C Cc B Δc target x αVar β z δ) :
    SatisfiesActionBudget C Cc B αVar β := h.2.2.2.1
lemma IsConfusionFeasible.delta (h : IsConfusionFeasible C Cc B Δc target x αVar β z δ) :
    SatisfiesConfusionDelta target x z δ := h.2.2.2.2

end ConfusionProjections

/-- Confusion-aware `PED`: product of `Q v` over unconfused steps (`z t = 0`)
and `Qc v` over confused steps (`z t = 1`). -/
noncomputable def confusionPathPED [Fintype α] [Fintype V] (Q Qc : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) (z : Fin (T + 1) → ℝ) : ℝ :=
  (∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
      ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 0)
        (Classical.decPred _) Finset.univ, Q v) *
    (∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
      ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
        (Classical.decPred _) Finset.univ, Qc v)

lemma confusionPathPED_def [Fintype α] [Fintype V] (Q Qc : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) (z : Fin (T + 1) → ℝ) :
    confusionPathPED Q Qc target x z =
      (∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
          ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 0)
            (Classical.decPred _) Finset.univ, Q v) *
        (∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
          ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
            (Classical.decPred _) Finset.univ, Qc v) := rfl

/-- Ratio-rewritten `PED`. -/
noncomputable def confusionRatioPED [Fintype α] [Fintype V] (Q Qc : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) (z : Fin (T + 1) → ℝ) : ℝ :=
  pathPED Q target x *
    ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
      ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
        (Classical.decPred _) Finset.univ, (Qc v / Q v)

lemma confusionRatioPED_def [Fintype α] [Fintype V] (Q Qc : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) (z : Fin (T + 1) → ℝ) :
    confusionRatioPED Q Qc target x z = pathPED Q target x *
      ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
        ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
          (Classical.decPred _) Finset.univ, (Qc v / Q v) := rfl

/-- Linearised-product `PED` using conjunction indicators `δ a t v`. -/
noncomputable def confusionDeltaPED [Fintype α] [Fintype V] (Q Qc : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) (δ : α → Fin (T + 1) → V → ℝ) : ℝ :=
  pathPED Q target x *
    ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
      ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ δ a t v = 1)
        (Classical.decPred _) Finset.univ, (Qc v / Q v)

lemma confusionDeltaPED_def [Fintype α] [Fintype V] (Q Qc : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) (δ : α → Fin (T + 1) → V → ℝ) :
    confusionDeltaPED Q Qc target x δ = pathPED Q target x *
      ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
        ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ δ a t v = 1)
          (Classical.decPred _) Finset.univ, (Qc v / Q v) := rfl

/-- Logarithmic confusion `PED` objective. -/
noncomputable def logConfusionPathPED [Fintype α] [Fintype V] (Q Qc : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) (δ : α → Fin (T + 1) → V → ℝ) : ℝ :=
  logPathPED Q target x +
    ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∑ a : α,
      ∑ v ∈ @Finset.filter V (· ≠ target) (Classical.decPred _) Finset.univ,
        Real.log (Qc v / Q v) * δ a t v

lemma logConfusionPathPED_def [Fintype α] [Fintype V] (Q Qc : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) (δ : α → Fin (T + 1) → V → ℝ) :
    logConfusionPathPED Q Qc target x δ = logPathPED Q target x +
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∑ a : α,
        ∑ v ∈ @Finset.filter V (· ≠ target) (Classical.decPred _) Finset.univ,
          Real.log (Qc v / Q v) * δ a t v := rfl

/-- Required `PED` constraint: `qStar ≤ confusionPathPED Q Qc target x z`. -/
def SatisfiesRequiredPED [Fintype α] [Fintype V] (Q Qc : V → ℝ) (target : V) (qStar : ℝ)
    (x : α → Fin (T + 1) → Option V → ℝ) (z : Fin (T + 1) → ℝ) : Prop :=
  qStar ≤ confusionPathPED Q Qc target x z

lemma satisfiesRequiredPED_def [Fintype α] [Fintype V] (Q Qc : V → ℝ) (target : V) (qStar : ℝ)
    (x : α → Fin (T + 1) → Option V → ℝ) (z : Fin (T + 1) → ℝ) :
    SatisfiesRequiredPED Q Qc target qStar x z =
      (qStar ≤ confusionPathPED Q Qc target x z) := rfl

@[simp, grind =]
lemma satisfiesRequiredPED_iff [Fintype α] [Fintype V] {Q Qc : V → ℝ} {target : V} {qStar : ℝ}
    {x : α → Fin (T + 1) → Option V → ℝ} {z : Fin (T + 1) → ℝ} :
    SatisfiesRequiredPED Q Qc target qStar x z ↔
      qStar ≤ confusionPathPED Q Qc target x z := Iff.rfl

/-- Linearised required `PED` constraint. -/
def SatisfiesRequiredLogPED [Fintype α] [Fintype V] (Q Qc : V → ℝ) (target : V) (qStar : ℝ)
    (x : α → Fin (T + 1) → Option V → ℝ) (δ : α → Fin (T + 1) → V → ℝ) : Prop :=
  Real.log qStar ≤ logConfusionPathPED Q Qc target x δ

lemma satisfiesRequiredLogPED_def [Fintype α] [Fintype V] (Q Qc : V → ℝ) (target : V) (qStar : ℝ)
    (x : α → Fin (T + 1) → Option V → ℝ) (δ : α → Fin (T + 1) → V → ℝ) :
    SatisfiesRequiredLogPED Q Qc target qStar x δ =
      (Real.log qStar ≤ logConfusionPathPED Q Qc target x δ) := rfl

@[simp, grind =]
lemma satisfiesRequiredLogPED_iff [Fintype α] [Fintype V] {Q Qc : V → ℝ} {target : V} {qStar : ℝ}
    {x : α → Fin (T + 1) → Option V → ℝ} {δ : α → Fin (T + 1) → V → ℝ} :
    SatisfiesRequiredLogPED Q Qc target qStar x δ ↔
      Real.log qStar ≤ logConfusionPathPED Q Qc target x δ := Iff.rfl

/-- Valid cut: if `Q v < qStar` (`v ≠ target`), occupying `v` requires
confusion to be active (`x a t (some v) ≤ z t`). -/
def SatisfiesRequiredConfusionCut (Q : V → ℝ) (target : V) (qStar : ℝ)
    (x : α → Fin (T + 1) → Option V → ℝ) (z : Fin (T + 1) → ℝ) : Prop :=
  ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target → Q v < qStar → x a t (some v) ≤ z t

lemma satisfiesRequiredConfusionCut_def (Q : V → ℝ) (target : V) (qStar : ℝ)
    (x : α → Fin (T + 1) → Option V → ℝ) (z : Fin (T + 1) → ℝ) :
    SatisfiesRequiredConfusionCut Q target qStar x z = (∀ a (t : Fin (T + 1)) (v : V),
      0 < t.val → v ≠ target → Q v < qStar → x a t (some v) ≤ z t) := rfl

@[simp, grind =]
lemma satisfiesRequiredConfusionCut_iff {Q : V → ℝ} {target : V} {qStar : ℝ}
    {x : α → Fin (T + 1) → Option V → ℝ} {z : Fin (T + 1) → ℝ} :
    SatisfiesRequiredConfusionCut Q target qStar x z ↔ ∀ a (t : Fin (T + 1)) (v : V),
      0 < t.val → v ≠ target → Q v < qStar → x a t (some v) ≤ z t := Iff.rfl

/-- Valid variable elimination: if `Qc v < qStar` (`v ≠ target`),
`x a t (some v) = 0`. -/
def SatisfiesRequiredZeroCut (Qc : V → ℝ) (target : V) (qStar : ℝ)
    (x : α → Fin (T + 1) → Option V → ℝ) : Prop :=
  ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target → Qc v < qStar → x a t (some v) = 0

lemma satisfiesRequiredZeroCut_def (Qc : V → ℝ) (target : V) (qStar : ℝ)
    (x : α → Fin (T + 1) → Option V → ℝ) :
    SatisfiesRequiredZeroCut Qc target qStar x = (∀ a (t : Fin (T + 1)) (v : V),
      0 < t.val → v ≠ target → Qc v < qStar → x a t (some v) = 0) := rfl

@[simp, grind =]
lemma satisfiesRequiredZeroCut_iff {Qc : V → ℝ} {target : V} {qStar : ℝ}
    {x : α → Fin (T + 1) → Option V → ℝ} :
    SatisfiesRequiredZeroCut Qc target qStar x ↔ ∀ a (t : Fin (T + 1)) (v : V),
      0 < t.val → v ≠ target → Qc v < qStar → x a t (some v) = 0 := Iff.rfl

end ConfusionDefs

/-! ### Structural properties: window uniqueness, Fortet conjunction, and excess agents -/

section ConfusionStructure

variable {V α : Type*} {T : ℕ}

/-- Under `\label{c1}` and binary `z`, the RHS `confusionWindowCount Δc β t` is binary and equals
`1` iff some agent initiated confusion in `[max 1 (t - Δc a), t]`. -/
theorem confusionWindowCount_binary_of_active [Fintype α] {Δc : α → ℕ}
    {β : α → Fin (T + 1) → ℝ} {z : Fin (T + 1) → ℝ}
    (hβ : ∀ a τ, Optimization.IsBinary (β a τ)) (hz : ∀ t, Optimization.IsBinary (z t))
    (hc1 : SatisfiesConfusionActive Δc β z) {t : Fin (T + 1)} (ht : 0 < t.val) :
    Optimization.IsBinary (confusionWindowCount Δc β t) ∧
      confusionWindowCount Δc β t ≤ 1 ∧
      (z t = 1 ↔ ∃ a : α, ∃ τ : Fin (T + 1),
        max 1 (t.val - Δc a) ≤ τ.val ∧ τ.val ≤ t.val ∧ β a τ = 1) := by
  have heq := hc1 t ht
  have hbin : Optimization.IsBinary (confusionWindowCount Δc β t) := heq ▸ hz t
  refine ⟨hbin, hbin.le_one, ?_⟩
  rw [heq]; constructor
  · intro h1; by_contra hnone; push Not at hnone
    have hzero : confusionWindowCount Δc β t = 0 := by
      rw [confusionWindowCount_def]
      exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun τ hτ ↦
        (hβ a τ).eq_zero_of_ne_one
          (hnone a τ (Finset.mem_filter.mp hτ).2.1 (Finset.mem_filter.mp hτ).2.2)
    linarith
  · rintro ⟨a, τ, hlo, hhi, h1⟩
    have hτ : β a τ ≤ ∑ τ' ∈ Finset.univ.filter
        (fun τ' : Fin (T + 1) ↦ max 1 (t.val - Δc a) ≤ τ'.val ∧ τ'.val ≤ t.val), β a τ' :=
      Finset.single_le_sum (fun τ' _ ↦ (hβ a τ').nonneg)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hlo, hhi⟩)
    have ha : (∑ τ' ∈ Finset.univ.filter
        (fun τ' : Fin (T + 1) ↦ max 1 (t.val - Δc a) ≤ τ'.val ∧ τ'.val ≤ t.val), β a τ') ≤
        confusionWindowCount Δc β t := by
      rw [confusionWindowCount_def]
      exact Finset.single_le_sum (f := fun a' ↦ ∑ τ' ∈ Finset.univ.filter
          (fun τ' : Fin (T + 1) ↦ max 1 (t.val - Δc a') ≤ τ'.val ∧ τ'.val ≤ t.val), β a' τ')
        (fun a' _ ↦ Finset.sum_nonneg fun τ' _ ↦ (hβ a' τ').nonneg) (Finset.mem_univ a)
    exact le_antisymm hbin.le_one (h1.symm.le.trans (hτ.trans ha))

/-- `SatisfiesExcessAgentsKnockout` implies `SatisfiesExcessAgentsAction` when `β ≥ 0`. -/
lemma satisfiesExcessAgentsAction_of_satisfiesExcessAgentsKnockout [Fintype V]
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    {β : α → Fin (T + 1) → ℝ} {target : V}
    (hnn : ∀ a (t : Fin (T + 1)), 0 < t.val → 0 ≤ β a t)
    (hex : SatisfiesExcessAgentsKnockout x αVar target) :
    SatisfiesExcessAgentsAction x αVar β target := fun a hT ↦ by
  have hβnn : 0 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), β a t :=
    Finset.sum_nonneg fun t ht ↦ hnn a t (Finset.mem_filter.mp ht).2
  linarith [hex a hT]

/-- When `β = 0` at positive times, `SatisfiesExcessAgentsAction` reduces to
`SatisfiesExcessAgentsKnockout`. -/
lemma satisfiesExcessAgentsAction_iff_knockout_of_zero [Fintype V]
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    {β : α → Fin (T + 1) → ℝ} {target : V}
    (hzero : ∀ a (t : Fin (T + 1)), 0 < t.val → β a t = 0) :
    SatisfiesExcessAgentsAction x αVar β target ↔
      SatisfiesExcessAgentsKnockout x αVar target := by
  have hsum : ∀ a : α, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), β a t = 0 :=
    fun a ↦ Finset.sum_eq_zero fun t ht ↦ hzero a t (Finset.mem_filter.mp ht).2
  simp only [satisfiesExcessAgentsAction_iff, satisfiesExcessAgentsKnockout_iff]
  exact forall₂_congr fun a _ ↦ by rw [hsum a, sub_zero]

/-- Under `\label{eqexcess2}` and binary variables, an agent that does not exit to `none` at
`t = 1` must reach `target`, initiate a knockout, or initiate a confusion action at `t ≥ 1`. -/
theorem SatisfiesExcessAgentsAction.target_or_knockout_or_confusion_of_stay [Fintype V]
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    {β : α → Fin (T + 1) → ℝ} {target : V}
    (hex : SatisfiesExcessAgentsAction x αVar β target)
    (hxbin : IsBinaryMovementVars x) (hαbin : ∀ a t v, Optimization.IsBinary (αVar a t v))
    (hβbin : ∀ a t, Optimization.IsBinary (β a t)) {a : α} (hT : 0 < T)
    (hstay : x a ⟨1, Nat.succ_lt_succ hT⟩ none = 0) :
    (∃ t : Fin (T + 1), 0 < t.val ∧ x a t (some target) = 1) ∨
      (∃ (t : Fin (T + 1)) (v : V), 0 < t.val ∧ αVar a t v = 1) ∨
      (∃ t : Fin (T + 1), 0 < t.val ∧ β a t = 1) := by
  by_contra hnone; push Not at hnone
  have hx0 : ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
      x a t (some target) = 0 := Finset.sum_eq_zero fun t ht ↦
    (hxbin a t (some target)).eq_zero_of_ne_one (hnone.1 t (Finset.mem_filter.mp ht).2)
  have hα0 : ∑ v : V, ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
      αVar a t v = 0 := Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun t ht ↦
    (hαbin a t v).eq_zero_of_ne_one (hnone.2.1 t v (Finset.mem_filter.mp ht).2)
  have hβ0 : ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), β a t = 0 :=
    Finset.sum_eq_zero fun t ht ↦
      (hβbin a t).eq_zero_of_ne_one (hnone.2.2 t (Finset.mem_filter.mp ht).2)
  linarith [hex a hT]

/-- Fortet–McCormick conjunction bridge (`Optimization.isConjLinearized_of_fortet`):
`\label{c4}` and `\label{c4a}` imply
`Optimization.IsConjLinearized (x a t (some v)) (z t) (δ a t v)` and hence on binary variables
characterize `δ a t v = x a t (some v) * z t` and
`δ a t v = 1 ↔ x a t (some v) = 1 ∧ z t = 1`. -/
theorem satisfiesConfusionDelta_iff_eq_mul {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {z : Fin (T + 1) → ℝ} {δ : α → Fin (T + 1) → V → ℝ}
    (hxbin : IsBinaryMovementVars x) (hzbin : ∀ t, Optimization.IsBinary (z t))
    (hδbin : ∀ a t v, Optimization.IsBinary (δ a t v)) :
    SatisfiesConfusionDelta target x z δ ↔
      ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target → δ a t v = x a t (some v) * z t := by
  constructor
  · intro h a t v ht hvt
    rcases h a t v ht hvt with ⟨h1, h2, h3⟩
    exact (Optimization.isConjLinearized_of_fortet h1 h2 h3).eq_mul
      (hxbin a t (some v)) (hzbin t) (hδbin a t v)
  · intro h a t v ht hvt
    have heq := h a t v ht hvt
    rw [heq]
    rcases hxbin a t (some v) with hx0 | hx1 <;> rcases hzbin t with hz0 | hz1
    · simp [hx0, hz0]
    · simp [hx0, hz1]
    · simp [hx1, hz0]
    · simp [hx1, hz1]

/-- Equivalence between `\label{c4}`/`\label{c4a}` and `δ a t v = 1 ↔ x a t (some v) = 1 ∧ z t = 1`
on binary variables. -/
theorem satisfiesConfusionDelta_iff_eq_one {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {z : Fin (T + 1) → ℝ} {δ : α → Fin (T + 1) → V → ℝ}
    (hxbin : IsBinaryMovementVars x) (hzbin : ∀ t, Optimization.IsBinary (z t))
    (hδbin : ∀ a t v, Optimization.IsBinary (δ a t v)) :
    SatisfiesConfusionDelta target x z δ ↔
      ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target →
        (δ a t v = 1 ↔ x a t (some v) = 1 ∧ z t = 1) := by
  rw [satisfiesConfusionDelta_iff_eq_mul hxbin hzbin hδbin]
  exact forall₅_congr fun a t v _ _ ↦ by
    have h1 := Optimization.isConjLinearized_iff_eq_mul (hxbin a t (some v)) (hzbin t) (hδbin a t v)
    have h2 := Optimization.isConjLinearized_iff_eq_one (hxbin a t (some v)) (hzbin t) (hδbin a t v)
    exact h1.symm.trans h2

end ConfusionStructure

/-! ### Confusion PED identities, log-linearisation, and monotonicity -/

section ConfusionPED

variable {V α : Type*} {T : ℕ} [Fintype α] [Fintype V]

/-- Nonnegativity of `confusionPathPED` when `0 ≤ Q v` and `0 ≤ Qc v` for `v ≠ target`. -/
theorem confusionPathPED_nonneg {Q Qc : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v) (hQc : ∀ v, v ≠ target → 0 ≤ Qc v)
    (x : α → Fin (T + 1) → Option V → ℝ) (z : Fin (T + 1) → ℝ) :
    0 ≤ confusionPathPED Q Qc target x z := by
  rw [confusionPathPED_def]
  refine mul_nonneg
    (Finset.prod_nonneg fun t _ ↦ Finset.prod_nonneg fun a _ ↦ Finset.prod_nonneg fun v hv ↦
      hQ v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1)
    (Finset.prod_nonneg fun t _ ↦ Finset.prod_nonneg fun a _ ↦ Finset.prod_nonneg fun v hv ↦
      hQc v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1)

/-- Upper bound `confusionPathPED ≤ 1` under `[0, 1]` probability bounds. -/
theorem confusionPathPED_le_one {Q Qc : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v ∧ Q v ≤ 1) (hQc : ∀ v, v ≠ target → 0 ≤ Qc v ∧ Qc v ≤ 1)
    (x : α → Fin (T + 1) → Option V → ℝ) (z : Fin (T + 1) → ℝ) :
    confusionPathPED Q Qc target x z ≤ 1 := by
  rw [confusionPathPED_def]
  have hL : (∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
      ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 0)
        (Classical.decPred _) Finset.univ, Q v) ≤ 1 :=
    Finset.prod_le_one₀
      (fun t _ ↦ Finset.prod_nonneg fun a _ ↦ Finset.prod_nonneg fun v hv ↦
        (hQ v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1).1)
      (fun t _ ↦ Finset.prod_le_one₀
        (fun a _ ↦ Finset.prod_nonneg fun v hv ↦
          (hQ v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1).1)
        (fun a _ ↦ Finset.prod_le_one₀
          (fun v hv ↦
            (hQ v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1).1)
          (fun v hv ↦
            (hQ v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1).2)))
  have hR0 : 0 ≤ ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
      ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
        (Classical.decPred _) Finset.univ, Qc v :=
    Finset.prod_nonneg fun t _ ↦ Finset.prod_nonneg fun a _ ↦ Finset.prod_nonneg fun v hv ↦
      (hQc v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1).1
  have hR1 : (∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
      ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
        (Classical.decPred _) Finset.univ, Qc v) ≤ 1 :=
    Finset.prod_le_one₀
      (fun t _ ↦ Finset.prod_nonneg fun a _ ↦ Finset.prod_nonneg fun v hv ↦
        (hQc v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1).1)
      (fun t _ ↦ Finset.prod_le_one₀
        (fun a _ ↦ Finset.prod_nonneg fun v hv ↦
          (hQc v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1).1)
        (fun a _ ↦ Finset.prod_le_one₀
          (fun v hv ↦
            (hQc v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1).1)
          (fun v hv ↦ (hQc v
            ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1).2)))
  exact (mul_le_of_le_one_left hR0 hL).trans hR1

omit [Fintype α] in
private lemma confusion_step_split {Q Qc : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {z : Fin (T + 1) → ℝ} (a : α) {t : Fin (T + 1)}
    (hz : Optimization.IsBinary (z t))
    (hQnz : ∀ v, v ≠ target → x a t (some v) = 1 → z t = 1 → Q v ≠ 0) :
    (∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 0)
        (Classical.decPred _) Finset.univ, Q v) *
      (∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
        (Classical.decPred _) Finset.univ, Qc v) =
    stepEvasionProb Q target x a t *
      ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
        (Classical.decPred _) Finset.univ, (Qc v / Q v) := by
  classical
  rw [stepEvasionProb_def]
  rcases hz with h0 | h1
  · have hz1 : z t ≠ 1 := by rw [h0]; norm_num
    have he0 : @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 0)
        (Classical.decPred _) Finset.univ =
      @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1)
        (Classical.decPred _) Finset.univ := by ext v; simp [h0]
    have he1 : @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
        (Classical.decPred _) Finset.univ = ∅ := by ext v; simp [hz1]
    simp only [he0, he1, Finset.prod_empty, mul_one]
  · have hz0 : z t ≠ 0 := by rw [h1]; norm_num
    have he0 : @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 0)
        (Classical.decPred _) Finset.univ = ∅ := by ext v; simp [hz0]
    have he1 : @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
        (Classical.decPred _) Finset.univ =
      @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1)
        (Classical.decPred _) Finset.univ := by ext v; simp [h1]
    rw [he0, he1, Finset.prod_empty, one_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hmem := (@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv
    exact (mul_div_cancel₀ (Qc v) (hQnz v hmem.2.1 hmem.2.2 h1)).symm

/-- Exact equivalence `\label{c2} = \label{c3}` (`confusionPathPED = confusionRatioPED`) when
`z` is binary and `Q v ≠ 0` at every confused occupied non-target vertex. -/
theorem confusionPathPED_eq_confusionRatioPED {Q Qc : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {z : Fin (T + 1) → ℝ}
    (hz : ∀ t : Fin (T + 1), 0 < t.val → Optimization.IsBinary (z t))
    (hQnz : ∀ a (t : Fin (T + 1)) v, 0 < t.val → v ≠ target →
      x a t (some v) = 1 → z t = 1 → Q v ≠ 0) :
    confusionPathPED Q Qc target x z = confusionRatioPED Q Qc target x z := by
  rw [confusionPathPED_def, confusionRatioPED_def, pathPED_def, ← Finset.prod_mul_distrib]
  symm; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ (confusion_step_split a
    (hz t (Finset.mem_filter.mp ht).2) (fun v hv hx1 hz1 ↦
      hQnz a t v (Finset.mem_filter.mp ht).2 hv hx1 hz1)).symm

/-- Exact equivalence `\label{c3} = \label{c5}` (`confusionRatioPED = confusionDeltaPED`) under
binary variables and `\label{c4}`–`\label{c4a}` (`SatisfiesConfusionDelta`). -/
theorem confusionRatioPED_eq_confusionDeltaPED {Q Qc : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {z : Fin (T + 1) → ℝ} {δ : α → Fin (T + 1) → V → ℝ}
    (hxbin : IsBinaryMovementVars x) (hzbin : ∀ t, Optimization.IsBinary (z t))
    (hδbin : ∀ a t v, Optimization.IsBinary (δ a t v))
    (hdelta : SatisfiesConfusionDelta target x z δ) :
    confusionRatioPED Q Qc target x z = confusionDeltaPED Q Qc target x δ := by
  have hiff := (satisfiesConfusionDelta_iff_eq_one hxbin hzbin hδbin).mp hdelta
  rw [confusionRatioPED_def, confusionDeltaPED_def]
  congr 1
  refine Finset.prod_congr rfl fun t ht ↦ Finset.prod_congr rfl fun a _ ↦ ?_
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hv, hx1, hz1⟩ ↦ ⟨hv, (hiff a t v (Finset.mem_filter.mp ht).2 hv).mpr ⟨hx1, hz1⟩⟩,
    fun ⟨hv, hδ1⟩ ↦ ⟨hv, (hiff a t v (Finset.mem_filter.mp ht).2 hv).mp hδ1⟩⟩

/-- Exact logarithmic linearisation of `confusionDeltaPED` (`\label{c5}` → `\label{c6}`). -/
theorem log_confusionDeltaPED {Q Qc : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {δ : α → Fin (T + 1) → V → ℝ}
    (hxbin : IsBinaryMovementVars x) (hδbin : ∀ a t v, Optimization.IsBinary (δ a t v))
    (hQpos : ∀ v, v ≠ target → 0 < Q v) (hQcpos : ∀ v, v ≠ target → 0 < Qc v) :
    Real.log (confusionDeltaPED Q Qc target x δ) = logConfusionPathPED Q Qc target x δ := by
  classical
  have hped_pos : 0 < pathPED Q target x := pathPED_pos fun _ _ v _ hvt _ ↦ hQpos v hvt
  have hratio_pos : 0 < ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
      ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ δ a t v = 1)
        (Classical.decPred _) Finset.univ, (Qc v / Q v) :=
    Finset.prod_pos fun t _ ↦ Finset.prod_pos fun a _ ↦ Finset.prod_pos fun v hv ↦
      div_pos (hQcpos v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1)
        (hQpos v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1)
  rw [confusionDeltaPED_def, logConfusionPathPED_def, Real.log_mul hped_pos.ne' hratio_pos.ne',
    log_pathPED_of_binary hxbin (fun _ _ v _ hvt _ ↦ hQpos v hvt)]
  congr 1
  rw [Real.log_prod fun t _ ↦ (Finset.prod_pos fun a _ ↦ Finset.prod_pos fun v hv ↦ div_pos
    (hQcpos v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1)
    (hQpos v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1)).ne']
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Real.log_prod fun a _ ↦ (Finset.prod_pos fun v hv ↦ div_pos
    (hQcpos v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1)
    (hQpos v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1)).ne']
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hs₁ : @Finset.filter V (fun v ↦ v ≠ target ∧ δ a t v = 1) (Classical.decPred _) Finset.univ =
      (Finset.univ.filter (· ≠ target)).filter (fun v ↦ δ a t v = 1) := by
    ext v; rw [@Finset.mem_filter V _ (Classical.decPred _), Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have hs₂ : @Finset.filter V (· ≠ target) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (· ≠ target) := by
    ext v; rw [@Finset.mem_filter V _ (Classical.decPred _), Finset.mem_filter]
  rw [hs₁, hs₂, Real.log_prod fun v hv ↦ (div_pos
    (hQcpos v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2)
    (hQpos v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2)).ne', Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases hδbin a t v with h | h <;> simp [h]

/-- Exponential recovery (`\label{c2}` = `Real.exp`) under binary variables,
`\label{c4}`–`\label{c4a}`, and strictly positive `Q v`, `Qc v` for `v ≠ target`. -/
theorem confusionPathPED_eq_exp_log {Q Qc : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {z : Fin (T + 1) → ℝ} {δ : α → Fin (T + 1) → V → ℝ}
    (hxbin : IsBinaryMovementVars x) (hzbin : ∀ t, Optimization.IsBinary (z t))
    (hδbin : ∀ a t v, Optimization.IsBinary (δ a t v))
    (hdelta : SatisfiesConfusionDelta target x z δ)
    (hQpos : ∀ v, v ≠ target → 0 < Q v) (hQcpos : ∀ v, v ≠ target → 0 < Qc v) :
    confusionPathPED Q Qc target x z = Real.exp (logConfusionPathPED Q Qc target x δ) := by
  rw [confusionPathPED_eq_confusionRatioPED (fun t _ ↦ hzbin t)
      (fun _ _ v _ hvt _ _ ↦ (hQpos v hvt).ne'),
    confusionRatioPED_eq_confusionDeltaPED hxbin hzbin hδbin hdelta,
    ← log_confusionDeltaPED hxbin hδbin hQpos hQcpos, Real.exp_log]
  rw [confusionDeltaPED_def]
  exact mul_pos (pathPED_pos fun _ _ v _ hvt _ ↦ hQpos v hvt)
    (Finset.prod_pos fun t _ ↦ Finset.prod_pos fun a _ ↦ Finset.prod_pos fun v hv ↦ div_pos
      (hQcpos v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1)
      (hQpos v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1))

/-- Confusion monotonicity: when `0 ≤ Q v ≤ Qc v ≤ 1` for `v ≠ target` and `z` is binary,
`pathPED Q target x ≤ confusionPathPED Q Qc target x z`. -/
theorem pathPED_le_confusionPathPED {Q Qc : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v ∧ Q v ≤ 1)
    (hle : ∀ v, v ≠ target → Q v ≤ Qc v)
    (x : α → Fin (T + 1) → Option V → ℝ) {z : Fin (T + 1) → ℝ}
    (hz : ∀ t : Fin (T + 1), 0 < t.val → Optimization.IsBinary (z t)) :
    pathPED Q target x ≤ confusionPathPED Q Qc target x z := by
  have hQ_self : confusionPathPED Q Q target x z = pathPED Q target x := by
    rw [confusionPathPED_def, pathPED_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [stepEvasionProb_def]
    rcases hz t (Finset.mem_filter.mp ht).2 with h0 | h1
    · have hz1 : z t ≠ 1 := by rw [h0]; norm_num
      have he0 : @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 0)
          (Classical.decPred _) Finset.univ =
        @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1)
          (Classical.decPred _) Finset.univ := by ext v; simp [h0]
      have he1 : @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
          (Classical.decPred _) Finset.univ = ∅ := by ext v; simp [hz1]
      rw [he0, he1, Finset.prod_empty, mul_one]
    · have hz0 : z t ≠ 0 := by rw [h1]; norm_num
      have he0 : @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 0)
          (Classical.decPred _) Finset.univ = ∅ := by ext v; simp [hz0]
      have he1 : @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
          (Classical.decPred _) Finset.univ =
        @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1)
          (Classical.decPred _) Finset.univ := by ext v; simp [h1]
      rw [he0, he1, Finset.prod_empty, one_mul]
  rw [← hQ_self, confusionPathPED_def, confusionPathPED_def]
  refine mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀
      (fun t _ ↦ Finset.prod_nonneg fun a _ ↦ Finset.prod_nonneg fun v hv ↦
        (hQ v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1).1)
      fun t _ ↦ Finset.prod_le_prod₀
        (fun a _ ↦ Finset.prod_nonneg fun v hv ↦
          (hQ v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1).1)
        fun a _ ↦ Finset.prod_le_prod₀
          (fun v hv ↦
            (hQ v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1).1)
          fun v hv ↦
            hle v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1)
    (Finset.prod_nonneg fun t _ ↦ Finset.prod_nonneg fun a _ ↦ Finset.prod_nonneg fun v hv ↦
      (hQ v ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv).2.1).1)

end ConfusionPED

/-! ### Required PED equivalence and valid vertex cuts (Section 5.1) -/

section RequiredPED

variable {V α : Type*} {T : ℕ} [Fintype α] [Fintype V]

/-- Exact equivalence `\label{c2a}` ↔ `\label{c6lim}`
(`SatisfiesRequiredPED ↔ SatisfiesRequiredLogPED`) when `0 < qStar` and `0 < Q v`, `0 < Qc v`
(`v ≠ target`). -/
theorem satisfiesRequiredPED_iff_log {Q Qc : V → ℝ} {target : V} {qStar : ℝ}
    (hqStar : 0 < qStar) {x : α → Fin (T + 1) → Option V → ℝ} {z : Fin (T + 1) → ℝ}
    {δ : α → Fin (T + 1) → V → ℝ} (hxbin : IsBinaryMovementVars x)
    (hzbin : ∀ t, Optimization.IsBinary (z t)) (hδbin : ∀ a t v, Optimization.IsBinary (δ a t v))
    (hdelta : SatisfiesConfusionDelta target x z δ)
    (hQpos : ∀ v, v ≠ target → 0 < Q v) (hQcpos : ∀ v, v ≠ target → 0 < Qc v) :
    SatisfiesRequiredPED Q Qc target qStar x z ↔ SatisfiesRequiredLogPED Q Qc target qStar x δ := by
  rw [satisfiesRequiredPED_iff, satisfiesRequiredLogPED_iff,
    confusionPathPED_eq_exp_log hxbin hzbin hδbin hdelta hQpos hQcpos]
  conv_lhs => rw [← Real.exp_log hqStar]
  rw [Real.exp_le_exp]

private lemma prod_filter_le_elem_of_mem {α' : Type*} {s : Finset α'} {f : α' → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) {i₀ : α'} (hi₀ : i₀ ∈ s) :
    ∏ i ∈ s, f i ≤ f i₀ := by
  classical
  rw [← Finset.mul_prod_erase s f hi₀]
  exact mul_le_of_le_one_right (hf i₀ hi₀).1
    (Finset.prod_le_one₀ (fun i hi ↦ (hf i (Finset.mem_erase.mp hi).2).1)
      (fun i hi ↦ (hf i (Finset.mem_erase.mp hi).2).2))

private lemma confusionPathPED_le_Q_of_eq_zero {Q Qc : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v ∧ Q v ≤ 1) (hQc : ∀ v, v ≠ target → 0 ≤ Qc v ∧ Qc v ≤ 1)
    {x : α → Fin (T + 1) → Option V → ℝ} {z : Fin (T + 1) → ℝ} {a : α} {t : Fin (T + 1)} {v : V}
    (ht : 0 < t.val) (hv : v ≠ target) (hx1 : x a t (some v) = 1) (hz0 : z t = 0) :
    confusionPathPED Q Qc target x z ≤ Q v := by
  rw [confusionPathPED_def]
  have hright_nonneg : 0 ≤ ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
      ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
        (Classical.decPred _) Finset.univ, Qc v :=
    Finset.prod_nonneg fun t' _ ↦ Finset.prod_nonneg fun a' _ ↦ Finset.prod_nonneg fun v' hv' ↦
      (hQc v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1
  have hright_le1 : ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a : α,
      ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
        (Classical.decPred _) Finset.univ, Qc v ≤ 1 :=
    Finset.prod_le_one₀
      (fun t' _ ↦ Finset.prod_nonneg fun a' _ ↦ Finset.prod_nonneg fun v' hv' ↦
        (hQc v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1)
      (fun t' _ ↦ Finset.prod_le_one₀
        (fun a' _ ↦ Finset.prod_nonneg fun v' hv' ↦
          (hQc v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1)
        (fun a' _ ↦ Finset.prod_le_one₀
          (fun v' hv' ↦ (hQc v'
            ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1)
          (fun v' hv' ↦ (hQc v'
            ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).2)))
  have hleft_le : ∏ t' ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a' : α,
      ∏ v' ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a' t' (some v) = 1 ∧ z t' = 0)
        (Classical.decPred _) Finset.univ, Q v' ≤ Q v := by
    have ht_le : (∏ t' ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a' : α,
        ∏ v' ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a' t' (some v) = 1 ∧ z t' = 0)
          (Classical.decPred _) Finset.univ, Q v') ≤
        ∏ a' : α, ∏ v' ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a' t (some v) = 1 ∧ z t = 0)
          (Classical.decPred _) Finset.univ, Q v' :=
      prod_filter_le_elem_of_mem (fun t' _ ↦ ⟨
        Finset.prod_nonneg fun a' _ ↦ Finset.prod_nonneg fun v' hv' ↦
          (hQ v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1,
        Finset.prod_le_one₀
          (fun a' _ ↦ Finset.prod_nonneg fun v' hv' ↦
            (hQ v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1)
          (fun a' _ ↦ Finset.prod_le_one₀
            (fun v' hv' ↦ (hQ v'
              ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1)
            (fun v' hv' ↦ (hQ v'
              ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).2))⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
    have ha_le : (∏ a' : α, ∏ v' ∈ @Finset.filter V
          (fun v ↦ v ≠ target ∧ x a' t (some v) = 1 ∧ z t = 0) (Classical.decPred _) Finset.univ,
          Q v') ≤
        ∏ v' ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 0)
          (Classical.decPred _) Finset.univ, Q v' :=
      prod_filter_le_elem_of_mem (fun a' _ ↦ ⟨
        Finset.prod_nonneg fun v' hv' ↦
          (hQ v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1,
        Finset.prod_le_one₀
          (fun v' hv' ↦ (hQ v'
            ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1)
          (fun v' hv' ↦ (hQ v'
            ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).2)⟩)
        (Finset.mem_univ a)
    have hv_le : (∏ v' ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 0)
          (Classical.decPred _) Finset.univ, Q v') ≤ Q v :=
      prod_filter_le_elem_of_mem (fun v' hv' ↦
        hQ v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1)
        ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mpr
          ⟨Finset.mem_univ v, hv, hx1, hz0⟩)
    exact ht_le.trans (ha_le.trans hv_le)
  exact (mul_le_of_le_one_right (Finset.prod_nonneg fun t' _ ↦ Finset.prod_nonneg fun a' _ ↦
    Finset.prod_nonneg fun v' hv' ↦
      (hQ v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1)
    hright_le1).trans hleft_le

private lemma confusionPathPED_le_Qc_of_eq_one {Q Qc : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v ∧ Q v ≤ 1) (hQc : ∀ v, v ≠ target → 0 ≤ Qc v ∧ Qc v ≤ 1)
    {x : α → Fin (T + 1) → Option V → ℝ} {z : Fin (T + 1) → ℝ} {a : α} {t : Fin (T + 1)} {v : V}
    (ht : 0 < t.val) (hv : v ≠ target) (hx1 : x a t (some v) = 1) (hz1 : z t = 1) :
    confusionPathPED Q Qc target x z ≤ Qc v := by
  rw [confusionPathPED_def]
  have hleft_le1 : ∏ t' ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a' : α,
      ∏ v' ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a' t' (some v) = 1 ∧ z t' = 0)
        (Classical.decPred _) Finset.univ, Q v' ≤ 1 :=
    Finset.prod_le_one₀
      (fun t' _ ↦ Finset.prod_nonneg fun a' _ ↦ Finset.prod_nonneg fun v' hv' ↦
        (hQ v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1)
      (fun t' _ ↦ Finset.prod_le_one₀
        (fun a' _ ↦ Finset.prod_nonneg fun v' hv' ↦
          (hQ v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1)
        (fun a' _ ↦ Finset.prod_le_one₀
          (fun v' hv' ↦ (hQ v'
            ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1)
          (fun v' hv' ↦ (hQ v'
            ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).2)))
  have hright_nonneg : 0 ≤ ∏ t' ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a' : α,
      ∏ v' ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a' t' (some v) = 1 ∧ z t' = 1)
        (Classical.decPred _) Finset.univ, Qc v' :=
    Finset.prod_nonneg fun t' _ ↦ Finset.prod_nonneg fun a' _ ↦ Finset.prod_nonneg fun v' hv' ↦
      (hQc v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1
  have hright_le : ∏ t' ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a' : α,
      ∏ v' ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a' t' (some v) = 1 ∧ z t' = 1)
        (Classical.decPred _) Finset.univ, Qc v' ≤ Qc v := by
    have ht_le : (∏ t' ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∏ a' : α,
        ∏ v' ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a' t' (some v) = 1 ∧ z t' = 1)
          (Classical.decPred _) Finset.univ, Qc v') ≤
        ∏ a' : α, ∏ v' ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a' t (some v) = 1 ∧ z t = 1)
          (Classical.decPred _) Finset.univ, Qc v' :=
      prod_filter_le_elem_of_mem (fun t' _ ↦ ⟨
        Finset.prod_nonneg fun a' _ ↦ Finset.prod_nonneg fun v' hv' ↦
          (hQc v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1,
        Finset.prod_le_one₀
          (fun a' _ ↦ Finset.prod_nonneg fun v' hv' ↦
            (hQc v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1)
          (fun a' _ ↦ Finset.prod_le_one₀
            (fun v' hv' ↦ (hQc v'
              ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1)
            (fun v' hv' ↦ (hQc v'
              ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).2))⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
    have ha_le : (∏ a' : α, ∏ v' ∈ @Finset.filter V
          (fun v ↦ v ≠ target ∧ x a' t (some v) = 1 ∧ z t = 1) (Classical.decPred _) Finset.univ,
          Qc v') ≤
        ∏ v' ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
          (Classical.decPred _) Finset.univ, Qc v' :=
      prod_filter_le_elem_of_mem (fun a' _ ↦ ⟨
        Finset.prod_nonneg fun v' hv' ↦
          (hQc v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1,
        Finset.prod_le_one₀
          (fun v' hv' ↦ (hQc v'
            ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).1)
          (fun v' hv' ↦ (hQc v'
            ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1).2)⟩)
        (Finset.mem_univ a)
    have hv_le : (∏ v' ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1 ∧ z t = 1)
          (Classical.decPred _) Finset.univ, Qc v') ≤ Qc v :=
      prod_filter_le_elem_of_mem (fun v' hv' ↦
        hQc v' ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v').mp hv').2.1)
        ((@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mpr
          ⟨Finset.mem_univ v, hv, hx1, hz1⟩)
    exact ht_le.trans (ha_le.trans hv_le)
  exact (mul_le_of_le_one_left hright_nonneg hleft_le1).trans hright_le

/-- Validity of `\label{reqc2}`: `SatisfiesRequiredPED` implies `SatisfiesRequiredConfusionCut`
under `[0, 1]` evasion probabilities and binary variables. -/
theorem satisfiesRequiredConfusionCut_of_requiredPED {Q Qc : V → ℝ} {target : V} {qStar : ℝ}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v ∧ Q v ≤ 1) (hQc : ∀ v, v ≠ target → 0 ≤ Qc v ∧ Qc v ≤ 1)
    {x : α → Fin (T + 1) → Option V → ℝ} {z : Fin (T + 1) → ℝ}
    (hxbin : IsBinaryMovementVars x) (hzbin : ∀ t, Optimization.IsBinary (z t))
    (hreq : SatisfiesRequiredPED Q Qc target qStar x z) :
    SatisfiesRequiredConfusionCut Q target qStar x z := by
  intro a t v ht hvt hlt
  rcases hzbin t with hz0 | hz1
  · have hx0 : x a t (some v) = 0 := (hxbin a t (some v)).eq_zero_of_ne_one fun hx1 ↦ by
      have hle := hreq.trans (confusionPathPED_le_Q_of_eq_zero hQ hQc ht hvt hx1 hz0)
      linarith
    rw [hx0, hz0]
  · rw [hz1]; exact (hxbin a t (some v)).le_one

/-- Validity of `\label{reqc1}`: under `[0, 1]` evasion probabilities, `Q v ≤ Qc v` (`v ≠ target`),
and binary variables, `SatisfiesRequiredPED` implies `SatisfiesRequiredZeroCut`. -/
theorem satisfiesRequiredZeroCut_of_requiredPED {Q Qc : V → ℝ} {target : V} {qStar : ℝ}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v ∧ Q v ≤ 1) (hQc : ∀ v, v ≠ target → 0 ≤ Qc v ∧ Qc v ≤ 1)
    (hle : ∀ v, v ≠ target → Q v ≤ Qc v)
    {x : α → Fin (T + 1) → Option V → ℝ} {z : Fin (T + 1) → ℝ}
    (hxbin : IsBinaryMovementVars x) (hzbin : ∀ t, Optimization.IsBinary (z t))
    (hreq : SatisfiesRequiredPED Q Qc target qStar x z) :
    SatisfiesRequiredZeroCut Qc target qStar x := by
  intro a t v ht hvt hlt
  exact (hxbin a t (some v)).eq_zero_of_ne_one fun hx1 ↦ by
    rcases hzbin t with hz0 | hz1
    · have := hreq.trans ((confusionPathPED_le_Q_of_eq_zero hQ hQc ht hvt hx1 hz0).trans
        (hle v hvt))
      linarith
    · have := hreq.trans (confusionPathPED_le_Qc_of_eq_one hQ hQc ht hvt hx1 hz1)
      linarith

/-- Sharpness of `Q v ≤ Qc v` in `\label{reqc1}`: if confusion actually decreased evasion
probability at vertex `1` (`Q 1 = 1 > 0 = Qc 1`), `qStar = 1/2 ≤ confusionPathPED` can still
hold when `z = 0` and `x () 1 (some 1) = 1`, violating `SatisfiesRequiredZeroCut`. -/
theorem requiredZeroCut_sharpness_without_conf_ge :
    let G := SimpleGraph.pathGraph 3
    let Q : Fin 3 → ℝ := fun _ ↦ 1
    let Qc : Fin 3 → ℝ := fun v ↦ if v = 1 then 0 else 1
    ∃ x : Unit → Fin 3 → Option (Fin 3) → ℝ,
      IsMovementFeasible G (fun _ ↦ (0 : Fin 3)) 2 x ∧
      (∀ v, v ≠ (2 : Fin 3) → 0 ≤ Q v ∧ Q v ≤ 1) ∧
      (∀ v, v ≠ (2 : Fin 3) → 0 ≤ Qc v ∧ Qc v ≤ 1) ∧
      SatisfiesRequiredPED Q Qc (2 : Fin 3) (1 / 2) x (fun _ ↦ 0) ∧
      ¬ SatisfiesRequiredZeroCut Qc (2 : Fin 3) (1 / 2) x := by
  let G := SimpleGraph.pathGraph 3
  let Q : Fin 3 → ℝ := fun _ ↦ 1
  let Qc : Fin 3 → ℝ := fun v ↦ if v = 1 then 0 else 1
  let pos : Unit → Fin 3 → Option (Fin 3) := fun _ t ↦
    match t.val with | 0 => some 0 | 1 => some 1 | _ => some 2
  let x := indicatorOfWalk pos
  have hwalk : IsAbsorbingWalk G (fun _ ↦ (0 : Fin 3)) 2 pos := by
    rw [isAbsorbingWalk_iff]; refine ⟨fun _ ↦ rfl, fun _ t ↦ ?_⟩
    fin_cases t <;> simp [pos, G, SimpleGraph.pathGraph_adj]
  have hped : confusionPathPED Q Qc (2 : Fin 3) x (fun _ ↦ 0) = 1 := by
    rw [confusionPathPED_def]
    have h1 : ∏ t ∈ Finset.univ.filter (fun t : Fin 3 ↦ 0 < t.val), ∏ a : Unit,
        ∏ v ∈ @Finset.filter (Fin 3) (fun v ↦ v ≠ 2 ∧ x a t (some v) = 1 ∧ (0 : ℝ) = 0)
          (Classical.decPred _) Finset.univ, Q v = 1 :=
      Finset.prod_eq_one fun _ _ ↦ Finset.prod_eq_one fun _ _ ↦ Finset.prod_eq_one fun _ _ ↦ rfl
    have hz1 : (0 : ℝ) ≠ 1 := by norm_num
    have h2 : ∏ t ∈ Finset.univ.filter (fun t : Fin 3 ↦ 0 < t.val), ∏ a : Unit,
        ∏ v ∈ @Finset.filter (Fin 3) (fun v ↦ v ≠ 2 ∧ x a t (some v) = 1 ∧ (0 : ℝ) = 1)
          (Classical.decPred _) Finset.univ, Qc v = 1 :=
      Finset.prod_eq_one fun t _ ↦ Finset.prod_eq_one fun a _ ↦ by
        have he : @Finset.filter (Fin 3) (fun v ↦ v ≠ 2 ∧ x a t (some v) = 1 ∧ (0 : ℝ) = 1)
            (Classical.decPred _) Finset.univ = ∅ := by ext v; simp [hz1]
        rw [he, Finset.prod_empty]
    rw [h1, h2, mul_one]
  refine ⟨x, isMovementFeasible_indicatorOfWalk_iff.mpr hwalk,
    fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
    fun v _ ↦ by dsimp only [Qc]; split_ifs <;> norm_num,
    by rw [satisfiesRequiredPED_iff, hped]; norm_num, fun hcut ↦ ?_⟩
  have h0 := hcut () ⟨1, by simp⟩ 1 (by simp) (by decide) (by norm_num [Qc])
  norm_num [x, indicatorOfWalk_apply, pos] at h0

end RequiredPED

/-! ### Concrete Section 5 confusion witness -/

section Witness

/-- Concrete Section 5 witness on `SimpleGraph.pathGraph 3` (`T = 2`, 1 agent, `Q_1 = 2/3`,
`Qc_1 = 11/12`, `Δc = 1`, `C = 1`, `Cc = 1`, `B = 1`): initiating confusion at `t = 1` sets
`z 1 = z 2 = 1`, `δ () 1 1 = 1`, raises `PED` from `2/3` to `11/12`, satisfies `log`
linearisation, and satisfies required-`PED` threshold `qStar = 5/6` plus cuts `\label{reqc2}`
and `\label{reqc1}`. -/
theorem confusion_fin3_witness :
    let G := SimpleGraph.pathGraph 3
    let Q : Fin 3 → ℝ := fun v ↦ if v = 1 then 2 / 3 else 1
    let Qc : Fin 3 → ℝ := fun v ↦ if v = 1 then 11 / 12 else 1
    ∃ (x : Unit → Fin 3 → Option (Fin 3) → ℝ) (αVar : Unit → Fin 3 → Fin 3 → ℝ)
      (β : Unit → Fin 3 → ℝ) (z : Fin 3 → ℝ) (δ : Unit → Fin 3 → Fin 3 → ℝ),
      IsMovementFeasible G (fun _ ↦ (0 : Fin 3)) 2 x ∧
      SatisfiesHorizonTarget x 2 ∧ SatisfiesTargetExit x 2 ∧
      SatisfiesExcessAgentsAction x αVar β 2 ∧
      IsConfusionFeasible (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) 1 (fun _ ↦ 1) 2 x αVar β z δ ∧
      pathPED Q 2 x = 2 / 3 ∧ confusionPathPED Q Qc 2 x z = 11 / 12 ∧
      pathPED Q 2 x < confusionPathPED Q Qc 2 x z ∧
      Real.exp (logConfusionPathPED Q Qc 2 x δ) = confusionPathPED Q Qc 2 x z ∧
      SatisfiesRequiredPED Q Qc 2 (5 / 6) x z ∧
      SatisfiesRequiredLogPED Q Qc 2 (5 / 6) x δ ∧
      SatisfiesRequiredConfusionCut Q 2 (5 / 6) x z ∧
      SatisfiesRequiredZeroCut Qc 2 (5 / 6) x := by
  let G := SimpleGraph.pathGraph 3
  let Q : Fin 3 → ℝ := fun v ↦ if v = 1 then 2 / 3 else 1
  let Qc : Fin 3 → ℝ := fun v ↦ if v = 1 then 11 / 12 else 1
  let pos : Unit → Fin 3 → Option (Fin 3) := fun _ t ↦
    match t.val with | 0 => some 0 | 1 => some 1 | _ => some 2
  let x := indicatorOfWalk pos
  let αVar : Unit → Fin 3 → Fin 3 → ℝ := fun _ _ _ ↦ 0
  let β : Unit → Fin 3 → ℝ := fun _ t ↦ if t.val = 1 then 1 else 0
  let z : Fin 3 → ℝ := fun t ↦ if 0 < t.val then 1 else 0
  let δ : Unit → Fin 3 → Fin 3 → ℝ := fun _ t v ↦ if t.val = 1 ∧ v = 1 then 1 else 0
  have hwalk : IsAbsorbingWalk G (fun _ ↦ (0 : Fin 3)) 2 pos := by
    rw [isAbsorbingWalk_iff]; refine ⟨fun _ ↦ rfl, fun _ t ↦ ?_⟩
    fin_cases t <;> simp [pos, G, SimpleGraph.pathGraph_adj]
  have hxfeas := isMovementFeasible_indicatorOfWalk_iff.mpr hwalk
  have hbin_c : IsBinaryConfusionVars β z δ :=
    ⟨fun _ _ ↦ Optimization.isBinary_ite _, fun _ ↦ Optimization.isBinary_ite _,
      fun _ _ _ ↦ Optimization.isBinary_ite _⟩
  have hc1 : SatisfiesConfusionActive (fun _ ↦ 1) β z := fun t ht ↦ by
    rw [confusionWindowCount_def, Fintype.sum_unique]
    fin_cases t
    · exact absurd ht (by decide)
    · have hfilt : Finset.univ.filter (fun τ : Fin 3 ↦ max 1 (1 - 1) ≤ τ.val ∧ τ.val ≤ 1) =
          {1} := by decide
      rw [hfilt, Finset.sum_singleton]; norm_num [z, β]
    · have hfilt : Finset.univ.filter (fun τ : Fin 3 ↦ max 1 (2 - 1) ≤ τ.val ∧ τ.val ≤ 2) =
          {1, 2} := by decide
      rw [hfilt, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]; norm_num [z, β]
  have hc1a : SatisfiesConfusionWhenActive x β := fun _ t ht ↦ by
    fin_cases t <;> simp_all [β, x, indicatorOfWalk_apply, pos]
  have hcost1 : SatisfiesActionBudget (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) 1 αVar β := by
    rw [satisfiesActionBudget_iff, Fintype.sum_unique]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [αVar, β]
  have hdelta : SatisfiesConfusionDelta 2 x z δ :=
    (satisfiesConfusionDelta_iff_eq_one hxfeas.binary hbin_c.z hbin_c.delta).mpr
      fun _ t v ht hv ↦ by
        fin_cases t <;> fin_cases v <;> first
          | exact absurd ht (by decide)
          | exact absurd rfl hv
          | norm_num [δ, x, indicatorOfWalk_apply, pos, z]
  have hcfeas : IsConfusionFeasible (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) 1 (fun _ ↦ 1) 2
      x αVar β z δ := ⟨hbin_c, hc1, hc1a, hcost1, hdelta⟩
  have htgt : SatisfiesHorizonTarget x 2 := by
    rw [satisfiesHorizonTarget_iff, Fintype.sum_unique]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x, indicatorOfWalk_apply, pos]
  have hexit : SatisfiesTargetExit x 2 := fun _ t ht ↦ by
    fin_cases t
    · exact absurd ht (by decide)
    · norm_num [x, indicatorOfWalk_apply, pos]
  have hexcess : SatisfiesExcessAgentsAction x αVar β 2 := fun _ _ ↦ by
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x, indicatorOfWalk_apply, pos, αVar, β]
  have hpedQ : pathPED Q 2 x = 2 / 3 := by
    rw [pathPED_indicatorOfWalk, pathPEDOfWalk_def, Finset.prod_filter, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero, Fintype.prod_unique,
      Fintype.prod_unique, Fintype.prod_unique]
    norm_num [pos, Q]
  have hpedQc : confusionPathPED Q Qc 2 x z = 11 / 12 := by
    rw [confusionPathPED_def]
    have hL : ∏ t ∈ Finset.univ.filter (fun t : Fin 3 ↦ 0 < t.val), ∏ a : Unit,
        ∏ v ∈ @Finset.filter (Fin 3) (fun v ↦ v ≠ 2 ∧ x a t (some v) = 1 ∧ z t = 0)
          (Classical.decPred _) Finset.univ, Q v = 1 :=
      Finset.prod_eq_one fun t ht ↦ Finset.prod_eq_one fun a _ ↦ by
        have hz1 : z t = 1 := ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp ht).2 h
        have hz0 : z t ≠ 0 := by rw [hz1]; norm_num
        have he : @Finset.filter (Fin 3) (fun v ↦ v ≠ 2 ∧ x a t (some v) = 1 ∧ z t = 0)
            (Classical.decPred _) Finset.univ = ∅ := by ext v; simp [hz0]
        rw [he, Finset.prod_empty]
    have hR : ∏ t ∈ Finset.univ.filter (fun t : Fin 3 ↦ 0 < t.val), ∏ a : Unit,
        ∏ v ∈ @Finset.filter (Fin 3) (fun v ↦ v ≠ 2 ∧ x a t (some v) = 1 ∧ z t = 1)
          (Classical.decPred _) Finset.univ, Qc v = 11 / 12 := by
      have hf : Finset.univ.filter (fun t : Fin 3 ↦ 0 < t.val) = {1, 2} := by decide
      rw [hf, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), Fintype.prod_unique,
        Fintype.prod_unique]
      have hs1 : @Finset.filter (Fin 3) (fun v ↦ v ≠ 2 ∧ x () 1 (some v) = 1 ∧ z 1 = 1)
          (Classical.decPred _) Finset.univ = {1} := by
        ext v; fin_cases v <;> norm_num [x, indicatorOfWalk_apply, pos, z]
      have hs2 : @Finset.filter (Fin 3) (fun v ↦ v ≠ 2 ∧ x () 2 (some v) = 1 ∧ z 2 = 1)
          (Classical.decPred _) Finset.univ = ∅ := by
        ext v; fin_cases v <;> norm_num [x, indicatorOfWalk_apply, pos, z]
      rw [hs1, hs2, Finset.prod_singleton, Finset.prod_empty, mul_one]; norm_num [Qc]
    rw [hL, hR, one_mul]
  have hQpos : ∀ v : Fin 3, v ≠ 2 → 0 < Q v := fun v _ ↦ by dsimp only [Q]; split_ifs <;> norm_num
  have hQcpos : ∀ v : Fin 3, v ≠ 2 → 0 < Qc v := fun v _ ↦ by
    dsimp only [Qc]; split_ifs <;> norm_num
  have hQ_icc : ∀ v : Fin 3, v ≠ 2 → 0 ≤ Q v ∧ Q v ≤ 1 := fun v _ ↦ by
    dsimp only [Q]; split_ifs <;> norm_num
  have hQc_icc : ∀ v : Fin 3, v ≠ 2 → 0 ≤ Qc v ∧ Qc v ≤ 1 := fun v _ ↦ by
    dsimp only [Qc]; split_ifs <;> norm_num
  have hle_Q : ∀ v : Fin 3, v ≠ 2 → Q v ≤ Qc v := fun v _ ↦ by
    dsimp only [Q, Qc]; split_ifs <;> norm_num
  have hexp := (confusionPathPED_eq_exp_log hxfeas.binary hbin_c.z hbin_c.delta hdelta
    hQpos hQcpos).symm
  have hreq : SatisfiesRequiredPED Q Qc 2 (5 / 6) x z := by
    rw [satisfiesRequiredPED_iff, hpedQc]; norm_num
  have hreqLog := (satisfiesRequiredPED_iff_log (by norm_num) hxfeas.binary hbin_c.z hbin_c.delta
    hdelta hQpos hQcpos).mp hreq
  exact ⟨x, αVar, β, z, δ, hxfeas, htgt, hexit, hexcess, hcfeas, hpedQ, hpedQc,
    by rw [hpedQ, hpedQc]; norm_num, hexp, hreq, hreqLog,
    satisfiesRequiredConfusionCut_of_requiredPED hQ_icc hQc_icc hxfeas.binary hbin_c.z hreq,
    satisfiesRequiredZeroCut_of_requiredPED hQ_icc hQc_icc hle_Q hxfeas.binary hbin_c.z hreq⟩

end Witness

end Papers.arxiv_2106_08826

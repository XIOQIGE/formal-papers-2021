/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Xuan Liu, Shangzhi Zeng, Jin
   Zhang, Yixuan Zhang, "Value-Function-based Sequential Minimization for Bi-level
   Optimization", arXiv:2110.04974 (v1), https://arxiv.org/abs/2110.04974. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Order.LowerUpperTopology

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Penalty and Barrier Auxiliary Functions for BVFSM

This module formalizes the extended-real penalty and barrier auxiliary functions from Section 3.1
and Table 1 of Liu, Liu, Zeng, Zhang, and Zhang (`arXiv:2110.04974v1`) (with the truncated log
barrier formalized in `Papers.arxiv_2110_04974.TruncLogBarrier`):

1. **Extended-real lifting (`erealLift`)**: monotone and nonnegativity-preserving extension of
   `P : ℝ → EReal` to `EReal` (`⊥ ↦ sInf (Set.range P)`, `(r : ℝ) ↦ P r`, `⊤ ↦ ⊤`).
2. **Standard barrier, standard penalty, and modified barrier predicates**: `IsStdBarrier`,
   `IsStdPenalty`, `modifiedBarrier`, and `penaltyOrBarrier`, together with nonnegativity and
   lower semicontinuity results.
3. **Table 1 penalty and inverse-barrier functions**:
   - Quadratic penalty `quadPenalty ω σ = (1 / (2 * σ)) * (max ω 0) ^ 2` (`C^1` on `ℝ`),
   - Polynomial penalty `polyPenalty q ω σ = (1 / (q * σ)) * (max ω 0) ^ q` (`q ≥ 2`, `C^1` on
     `ℝ`),
   - Inverse barrier `invBarrier ω σ = -σ / ω` for `ω < 0` and `⊤` for `ω ≥ 0` (`C^2` on
     `(-∞, 0)`).

## Main declarations

- `Papers.arxiv_2110_04974.erealLift`, `Papers.arxiv_2110_04974.erealLift_coe`,
  `Papers.arxiv_2110_04974.erealLift_top`, `Papers.arxiv_2110_04974.erealLift_bot`,
  `Papers.arxiv_2110_04974.erealLift_nonneg`, `Papers.arxiv_2110_04974.erealLift_monotone`.
- `Papers.arxiv_2110_04974.IsStdBarrier`, `Papers.arxiv_2110_04974.IsStdPenalty`,
  `Papers.arxiv_2110_04974.modifiedBarrier`, `Papers.arxiv_2110_04974.penaltyOrBarrier`.
- `Papers.arxiv_2110_04974.quadPenalty`, `Papers.arxiv_2110_04974.isStdPenalty_quadPenalty`,
  `Papers.arxiv_2110_04974.polyPenalty`, `Papers.arxiv_2110_04974.isStdPenalty_polyPenalty`,
  `Papers.arxiv_2110_04974.invBarrier`, `Papers.arxiv_2110_04974.isStdBarrier_invBarrier`.

## Source correspondence (`draft.tex`, `arXiv:2110.04974v1`)

- Section 3.1 (`\label{defi:barrier}`, Eq. `\eqref{eq:\PP}`): `IsStdBarrier`, `IsStdPenalty`,
  `modifiedBarrier`, `penaltyOrBarrier`.
- Table 1: `quadPenalty`, `polyPenalty`, `invBarrier`, and their
  regularity/barrier/penalty proofs.

## Formalization Notes

None in this section.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2110_04974

private lemma tendsto_coe_ereal_atTop_of_tendsto {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l atTop) : Tendsto (fun x ↦ (f x : EReal)) l (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]
  intro M
  filter_upwards [hf.eventually (eventually_gt_atTop M)] with x hx
  exact EReal.coe_lt_coe_iff.2 hx

private lemma tendsto_neg_nhdsLT_zero : Tendsto (fun ω : ℝ ↦ -ω) (𝓝[<] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hlim : Tendsto (fun ω : ℝ ↦ -ω) (𝓝 0) (𝓝 (-0 : ℝ)) := continuous_neg.continuousAt
    rw [neg_zero] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ω hω
    exact neg_pos.2 hω

section ERealLift

/-- Monotone extended-real lifting of `P : ℝ → EReal` to `EReal`, mapping `(r : ℝ)` to `P r`,
`⊤` to `⊤`, and `⊥` to `sInf (Set.range P)`. -/
def erealLift (P : ℝ → EReal) : EReal → EReal
  | ⊥ => sInf (Set.range P)
  | (r : ℝ) => P r
  | ⊤ => ⊤

/-- Definitional unfolding of `erealLift`. -/
theorem erealLift_def (P : ℝ → EReal) (z : EReal) :
    erealLift P z = match z with
      | ⊥ => sInf (Set.range P)
      | (r : ℝ) => P r
      | ⊤ => ⊤ := rfl

@[simp, grind =]
theorem erealLift_coe (P : ℝ → EReal) (r : ℝ) : erealLift P (r : EReal) = P r := rfl

@[simp, grind =]
theorem erealLift_top (P : ℝ → EReal) : erealLift P ⊤ = ⊤ := rfl

@[simp, grind =]
theorem erealLift_bot (P : ℝ → EReal) : erealLift P ⊥ = sInf (Set.range P) := rfl

/-- `erealLift P` is nonnegative whenever `P` is nonnegative on `ℝ`. -/
theorem erealLift_nonneg {P : ℝ → EReal} (hP : ∀ ω : ℝ, 0 ≤ P ω) (z : EReal) :
    0 ≤ erealLift P z := by
  induction z with
  | bot => exact le_sInf fun _ ⟨ω, hω⟩ ↦ hω ▸ hP ω
  | coe r => exact hP r
  | top => exact le_top

/-- `erealLift P` is monotone on `EReal` whenever `P` is monotone on `ℝ`. -/
theorem erealLift_monotone {P : ℝ → EReal} (hP : Monotone P) : Monotone (erealLift P) := by
  intro a b hab
  induction a with
  | bot =>
    induction b with
    | bot => exact le_rfl
    | coe r => exact sInf_le ⟨r, rfl⟩
    | top => exact le_top
  | coe r =>
    induction b with
    | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe r) hab)
    | coe s => exact hP (EReal.coe_le_coe_iff.1 hab)
    | top => exact le_top
  | top =>
    have htop : b = ⊤ := top_le_iff.1 hab
    subst htop
    exact le_rfl

/-- Evaluation of `erealLift P` on the difference of two real numbers coerced to `EReal`. -/
@[simp, grind =]
theorem erealLift_coe_sub_coe (P : ℝ → EReal) (a b : ℝ) :
    erealLift P ((a : EReal) - (b : EReal)) = P (a - b) := by
  rw [← EReal.coe_sub, erealLift_coe]

/-- Evaluation of `erealLift P` when subtracting `⊤` from a real number. -/
theorem erealLift_coe_sub_top (P : ℝ → EReal) (a : ℝ) :
    erealLift P ((a : EReal) - ⊤) = sInf (Set.range P) := by
  have hsub : (a : EReal) - ⊤ = ⊥ := by simp [sub_eq_add_neg]
  rw [hsub, erealLift_bot]

end ERealLift

section BarrierAndPenaltyDefs

/-- A parameterized extended-real function `ρ ω σ` (`ρ(ω; σ)`) is a *standard barrier function*
if for every `σ > 0`, `ρ · σ` is finite, nonnegative, and `C^1` on `(-∞, 0)`, equals `⊤` on
`[0, ∞)`, is non-decreasing on `ℝ`, tends to `0` as `σ → 0⁺` for each `ω < 0`, and tends to `⊤`
as `ω → 0⁻`. -/
def IsStdBarrier (ρ : ℝ → ℝ → EReal) : Prop :=
  ∀ σ : ℝ, 0 < σ →
    (∀ ω < 0, ρ ω σ ≠ ⊤ ∧ ρ ω σ ≠ ⊥) ∧
    ContDiffOn ℝ 1 (fun ω ↦ (ρ ω σ).toReal) (Set.Iio 0) ∧
    (∀ ω : ℝ, 0 ≤ ω → ρ ω σ = ⊤) ∧
    Monotone (fun ω ↦ ρ ω σ) ∧
    (∀ ω < 0, 0 ≤ ρ ω σ) ∧
    (∀ ω < 0, Tendsto (fun s ↦ ρ ω s) (𝓝[>] 0) (𝓝 0)) ∧
    Tendsto (fun ω ↦ ρ ω σ) (𝓝[<] 0) (𝓝 ⊤)

/-- Definitional unfolding of `IsStdBarrier`. -/
theorem isStdBarrier_def (ρ : ℝ → ℝ → EReal) :
    IsStdBarrier ρ =
      (∀ σ : ℝ, 0 < σ →
        (∀ ω < 0, ρ ω σ ≠ ⊤ ∧ ρ ω σ ≠ ⊥) ∧
        ContDiffOn ℝ 1 (fun ω ↦ (ρ ω σ).toReal) (Set.Iio 0) ∧
        (∀ ω : ℝ, 0 ≤ ω → ρ ω σ = ⊤) ∧
        Monotone (fun ω ↦ ρ ω σ) ∧
        (∀ ω < 0, 0 ≤ ρ ω σ) ∧
        (∀ ω < 0, Tendsto (fun s ↦ ρ ω s) (𝓝[>] 0) (𝓝 0)) ∧
        Tendsto (fun ω ↦ ρ ω σ) (𝓝[<] 0) (𝓝 ⊤)) := rfl

/-- Logical characterization of `IsStdBarrier`. -/
@[simp, grind =]
theorem isStdBarrier_iff (ρ : ℝ → ℝ → EReal) :
    IsStdBarrier ρ ↔
      (∀ σ : ℝ, 0 < σ →
        (∀ ω < 0, ρ ω σ ≠ ⊤ ∧ ρ ω σ ≠ ⊥) ∧
        ContDiffOn ℝ 1 (fun ω ↦ (ρ ω σ).toReal) (Set.Iio 0) ∧
        (∀ ω : ℝ, 0 ≤ ω → ρ ω σ = ⊤) ∧
        Monotone (fun ω ↦ ρ ω σ) ∧
        (∀ ω < 0, 0 ≤ ρ ω σ) ∧
        (∀ ω < 0, Tendsto (fun s ↦ ρ ω s) (𝓝[>] 0) (𝓝 0)) ∧
        Tendsto (fun ω ↦ ρ ω σ) (𝓝[<] 0) (𝓝 ⊤)) := Iff.rfl

/-- A parameterized extended-real function `ρ ω σ` (`ρ(ω; σ)`) is a *standard penalty function*
if for every `σ > 0`, `ρ · σ` is finite and `C^1` on `ℝ`, non-decreasing on `ℝ`, vanishes on
`(-∞, 0]`, and is strictly positive on `(0, ∞)` with `ρ(ω; σ) → ⊤` as `σ → 0⁺`. -/
def IsStdPenalty (ρ : ℝ → ℝ → EReal) : Prop :=
  ∀ σ : ℝ, 0 < σ →
    (∀ ω : ℝ, ρ ω σ ≠ ⊤ ∧ ρ ω σ ≠ ⊥) ∧
    ContDiff ℝ 1 (fun ω ↦ (ρ ω σ).toReal) ∧
    Monotone (fun ω ↦ ρ ω σ) ∧
    (∀ ω ≤ 0, ρ ω σ = 0) ∧
    (∀ ω > 0, 0 < ρ ω σ ∧ Tendsto (fun s ↦ ρ ω s) (𝓝[>] 0) (𝓝 ⊤))

/-- Definitional unfolding of `IsStdPenalty`. -/
theorem isStdPenalty_def (ρ : ℝ → ℝ → EReal) :
    IsStdPenalty ρ =
      (∀ σ : ℝ, 0 < σ →
        (∀ ω : ℝ, ρ ω σ ≠ ⊤ ∧ ρ ω σ ≠ ⊥) ∧
        ContDiff ℝ 1 (fun ω ↦ (ρ ω σ).toReal) ∧
        Monotone (fun ω ↦ ρ ω σ) ∧
        (∀ ω ≤ 0, ρ ω σ = 0) ∧
        (∀ ω > 0, 0 < ρ ω σ ∧ Tendsto (fun s ↦ ρ ω s) (𝓝[>] 0) (𝓝 ⊤))) := rfl

/-- Logical characterization of `IsStdPenalty`. -/
@[simp, grind =]
theorem isStdPenalty_iff (ρ : ℝ → ℝ → EReal) :
    IsStdPenalty ρ ↔
      (∀ σ : ℝ, 0 < σ →
        (∀ ω : ℝ, ρ ω σ ≠ ⊤ ∧ ρ ω σ ≠ ⊥) ∧
        ContDiff ℝ 1 (fun ω ↦ (ρ ω σ).toReal) ∧
        Monotone (fun ω ↦ ρ ω σ) ∧
        (∀ ω ≤ 0, ρ ω σ = 0) ∧
        (∀ ω > 0, 0 < ρ ω σ ∧ Tendsto (fun s ↦ ρ ω s) (𝓝[>] 0) (𝓝 ⊤))) := Iff.rfl

/-- Modified barrier function `ρ(ω - η; σ₁)` with shift `η` and barrier parameter `σ₁`. -/
def modifiedBarrier (ρ : ℝ → ℝ → EReal) (η σ₁ ω : ℝ) : EReal :=
  ρ (ω - η) σ₁

/-- Definitional unfolding of `modifiedBarrier`. -/
theorem modifiedBarrier_def (ρ : ℝ → ℝ → EReal) (η σ₁ ω : ℝ) :
    modifiedBarrier ρ η σ₁ ω = ρ (ω - η) σ₁ := rfl

@[simp, grind =]
theorem modifiedBarrier_apply (ρ : ℝ → ℝ → EReal) (η σ₁ ω : ℝ) :
    modifiedBarrier ρ η σ₁ ω = ρ (ω - η) σ₁ := rfl

/-- Unified auxiliary function `P_σ` from Eq. `\eqref{eq:\PP}`: unshifted `ρ(ω; σ)` when
`shift = none` (penalty or standard barrier) and `ρ(ω - η; σ)` when `shift = some η` (modified
barrier). -/
def penaltyOrBarrier (ρ : ℝ → ℝ → EReal) (shift : Option ℝ) (σ ω : ℝ) : EReal :=
  match shift with
  | none => ρ ω σ
  | some η => modifiedBarrier ρ η σ ω

/-- Definitional unfolding of `penaltyOrBarrier`. -/
theorem penaltyOrBarrier_def (ρ : ℝ → ℝ → EReal) (shift : Option ℝ) (σ ω : ℝ) :
    penaltyOrBarrier ρ shift σ ω = match shift with
      | none => ρ ω σ
      | some η => modifiedBarrier ρ η σ ω := rfl

@[simp, grind =]
theorem penaltyOrBarrier_none (ρ : ℝ → ℝ → EReal) (σ ω : ℝ) :
    penaltyOrBarrier ρ none σ ω = ρ ω σ := rfl

@[simp, grind =]
theorem penaltyOrBarrier_some (ρ : ℝ → ℝ → EReal) (η σ ω : ℝ) :
    penaltyOrBarrier ρ (some η) σ ω = modifiedBarrier ρ η σ ω := rfl

/-- Global nonnegativity of a standard barrier function on `ℝ`. -/
theorem IsStdBarrier.nonneg {ρ : ℝ → ℝ → EReal} (hρ : IsStdBarrier ρ)
    {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) : 0 ≤ ρ ω σ := by
  rcases hρ σ hσ with ⟨_, _, htop, _, hnn, _, _⟩
  by_cases hω : ω < 0
  · exact hnn ω hω
  · rw [htop ω (not_lt.1 hω)]
    exact le_top

/-- Global nonnegativity of a standard penalty function on `ℝ`. -/
theorem IsStdPenalty.nonneg {ρ : ℝ → ℝ → EReal} (hρ : IsStdPenalty ρ)
    {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) : 0 ≤ ρ ω σ := by
  rcases hρ σ hσ with ⟨_, _, _, hzero, hpos⟩
  by_cases hω : ω ≤ 0
  · rw [hzero ω hω]
  · exact (hpos ω (not_le.1 hω)).1.le

/-- Monotonicity of a modified barrier function. -/
theorem IsStdBarrier.modifiedBarrier_monotone {ρ : ℝ → ℝ → EReal} (hρ : IsStdBarrier ρ)
    (η : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) : Monotone (modifiedBarrier ρ η σ₁) := by
  intro a b hab
  exact (hρ σ₁ hσ₁).2.2.2.1 (sub_le_sub_right hab η)

/-- Lower semicontinuity of a standard barrier function on `ℝ`. -/
theorem IsStdBarrier.lowerSemicontinuous {ρ : ℝ → ℝ → EReal} (hρ : IsStdBarrier ρ)
    {σ : ℝ} (hσ : 0 < σ) : LowerSemicontinuous (fun ω ↦ ρ ω σ) := by
  rcases hρ σ hσ with ⟨hfin, hcont, htop, _, _, _, hlim⟩
  intro ω₀ c hc
  dsimp only at hc ⊢
  by_cases hω₀ : ω₀ < 0
  · have hcont_real : ContinuousAt (fun ω ↦ (ρ ω σ).toReal) ω₀ :=
      hcont.continuousOn.continuousAt (isOpen_Iio.mem_nhds hω₀)
    have hcont_ereal : ContinuousAt (fun ω ↦ ((ρ ω σ).toReal : EReal)) ω₀ :=
      (continuous_coe_real_ereal.tendsto _).comp hcont_real
    have hcoe₀ : (((ρ ω₀ σ).toReal : ℝ) : EReal) = ρ ω₀ σ :=
      EReal.coe_toReal (hfin ω₀ hω₀).1 (hfin ω₀ hω₀).2
    have hlt_coe : c < (((ρ ω₀ σ).toReal : ℝ) : EReal) := hcoe₀.symm ▸ hc
    filter_upwards [isOpen_Iio.mem_nhds hω₀, hcont_ereal.eventually (Ioi_mem_nhds hlt_coe)] with
      ω hω hlt
    rwa [EReal.coe_toReal (hfin ω hω).1 (hfin ω hω).2] at hlt
  · have hω₀_ge : 0 ≤ ω₀ := not_lt.1 hω₀
    rw [htop ω₀ hω₀_ge] at hc
    induction c with
    | bot => exact Eventually.of_forall fun ω ↦ (EReal.bot_lt_coe 0).trans_le (hρ.nonneg hσ ω)
    | top => exact False.elim (lt_irrefl ⊤ hc)
    | coe r =>
      have hev : ∀ᶠ ω in 𝓝[<] 0, (r : EReal) < ρ ω σ :=
        hlim.eventually (Ioi_mem_nhds (EReal.coe_lt_top r))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδpos, hδ⟩ := hev
      have hlt_neg : -δ < ω₀ := by linarith
      have hmem : Set.Ioi (-δ) ∈ 𝓝 ω₀ := isOpen_Ioi.mem_nhds hlt_neg
      filter_upwards [hmem] with ω hω
      by_cases hneg : ω < 0
      · refine hδ ?_ hneg
        rw [Real.dist_eq, sub_zero, abs_of_neg hneg]
        linarith [mem_Ioi.1 hω]
      · rw [htop ω (not_lt.1 hneg)]
        exact EReal.coe_lt_top r

/-- Lower semicontinuity of a modified barrier function on `ℝ`. -/
theorem IsStdBarrier.modifiedBarrier_lowerSemicontinuous {ρ : ℝ → ℝ → EReal} (hρ : IsStdBarrier ρ)
    (η : ℝ) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) : LowerSemicontinuous (modifiedBarrier ρ η σ₁) :=
  (hρ.lowerSemicontinuous hσ₁).comp (continuous_id.sub continuous_const)

/-- Lower semicontinuity of a standard penalty function on `ℝ`. -/
theorem IsStdPenalty.lowerSemicontinuous {ρ : ℝ → ℝ → EReal} (hρ : IsStdPenalty ρ)
    {σ : ℝ} (hσ : 0 < σ) : LowerSemicontinuous (fun ω ↦ ρ ω σ) := by
  rcases hρ σ hσ with ⟨hfin, hcont, _, _, _⟩
  have heq : (fun ω ↦ ρ ω σ) = fun ω ↦ (((ρ ω σ).toReal : ℝ) : EReal) := by
    ext ω
    exact (EReal.coe_toReal (hfin ω).1 (hfin ω).2).symm
  rw [heq]
  exact (continuous_coe_real_ereal.comp hcont.continuous).lowerSemicontinuous

end BarrierAndPenaltyDefs

section TableOneFunctions

/-- Quadratic penalty function `ρ(ω; σ) = (1 / (2 * σ)) * (max ω 0) ^ 2` from Table 1. -/
def quadPenalty (ω σ : ℝ) : EReal :=
  (((1 / (2 * σ)) * (max ω 0) ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `quadPenalty`. -/
theorem quadPenalty_def (ω σ : ℝ) :
    quadPenalty ω σ = (((1 / (2 * σ)) * (max ω 0) ^ 2 : ℝ) : EReal) := rfl

@[simp, grind =]
theorem quadPenalty_apply (ω σ : ℝ) :
    quadPenalty ω σ = (((1 / (2 * σ)) * (max ω 0) ^ 2 : ℝ) : EReal) := rfl

private lemma hasDerivAt_posPart_pow {q : ℕ} (hq : 2 ≤ q) (ω : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ q) ((q : ℝ) * (max ω 0) ^ (q - 1)) ω := by
  rcases lt_trichotomy ω 0 with hneg | rfl | hpos
  · have hzero : (fun t : ℝ ↦ (max t 0) ^ q) =ᶠ[𝓝 ω] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hneg] with t ht
      have hmax : max t 0 = 0 := max_eq_right (le_of_lt ht)
      rw [hmax, zero_pow (by omega)]
    have hq1 : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hq
    simpa [le_of_lt hneg, hq1] using (hasDerivAt_const ω (0 : ℝ)).congr_of_eventuallyEq hzero
  · have hq1 : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hq
    simp only [le_refl, max_eq_right, zero_pow hq1, mul_zero]
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hc zero_lt_one)] with t ht
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
    have ht1 : |t| < 1 := lt_of_lt_of_le ht (min_le_right _ _)
    have htc : |t| < c := lt_of_lt_of_le ht (min_le_left _ _)
    have hmax_le : max t 0 ≤ |t| := max_le (le_abs_self t) (abs_nonneg t)
    have hpow_le : (max t 0) ^ q ≤ |t| ^ 2 := by
      calc (max t 0) ^ q ≤ |t| ^ q := pow_le_pow_left₀ (le_max_right t 0) hmax_le q
        _ ≤ |t| ^ 2 := pow_le_pow_of_le_one (abs_nonneg t) ht1.le hq
    have hdiff_eq : max t 0 ^ q - max 0 0 ^ q - (t - 0) • (0 : ℝ) = max t 0 ^ q := by
      simp [show q ≠ 0 by omega]
    rw [hdiff_eq, Real.norm_of_nonneg (pow_nonneg (le_max_right t 0) q), sub_zero,
      Real.norm_eq_abs]
    nlinarith [abs_nonneg t]
  · have hid : (fun t : ℝ ↦ (max t 0) ^ q) =ᶠ[𝓝 ω] fun t : ℝ ↦ t ^ q := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      rw [max_eq_left ht.le]
    simpa [max_eq_left hpos.le] using (hasDerivAt_pow q ω).congr_of_eventuallyEq hid

/-- Derivative of the real-valued quadratic penalty function on `ℝ`. -/
theorem hasDerivAt_quadPenalty_toReal (σ ω : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (quadPenalty t σ).toReal) ((1 / σ) * max ω 0) ω := by
  have heq : (fun t : ℝ ↦ (quadPenalty t σ).toReal) =
      fun t : ℝ ↦ (1 / (2 * σ)) * (max t 0) ^ 2 := by
    ext t
    simp only [quadPenalty, EReal.toReal_coe]
  rw [heq]
  have hd := (hasDerivAt_posPart_pow (q := 2) le_rfl ω).const_mul (1 / (2 * σ))
  convert hd using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- The quadratic penalty function from Table 1 is a standard penalty function. -/
theorem isStdPenalty_quadPenalty : IsStdPenalty quadPenalty := by
  intro σ hσ
  refine ⟨fun ω ↦ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_, ?_, ?_, ?_⟩
  · refine contDiff_one_iff_deriv.2 ⟨fun ω ↦ (hasDerivAt_quadPenalty_toReal σ ω).differentiableAt,
      ?_⟩
    have hderiv_eq : deriv (fun t : ℝ ↦ (quadPenalty t σ).toReal) =
        fun ω ↦ (1 / σ) * max ω 0 := by
      ext ω
      exact (hasDerivAt_quadPenalty_toReal σ ω).deriv
    rw [hderiv_eq]
    exact continuous_const.mul (continuous_id.max continuous_const)
  · intro a b hab
    simp only [quadPenalty, EReal.coe_le_coe_iff]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (le_max_right a 0) (max_le_max hab le_rfl) 2
  · intro ω hω
    simp [quadPenalty, hω]
  · intro ω hω
    refine ⟨?_, ?_⟩
    · simp only [quadPenalty, max_eq_left hω.le, EReal.coe_pos]
      positivity
    · have heq : (fun s : ℝ ↦ quadPenalty ω s) =
          fun s : ℝ ↦ (((ω ^ 2 / 2) * s⁻¹ : ℝ) : EReal) := by
        ext s
        simp only [quadPenalty, max_eq_left hω.le, EReal.coe_eq_coe_iff]
        ring
      rw [heq]
      have ht := tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < ω ^ 2 / 2)
      exact tendsto_coe_ereal_atTop_of_tendsto ht

/-- Polynomial penalty function `ρ(ω; σ) = (1 / (q * σ)) * (max ω 0) ^ q` (`q ≥ 2`) from Table 1.
-/
def polyPenalty (q : ℕ) (ω σ : ℝ) : EReal :=
  (((1 / ((q : ℝ) * σ)) * (max ω 0) ^ q : ℝ) : EReal)

/-- Definitional unfolding of `polyPenalty`. -/
theorem polyPenalty_def (q : ℕ) (ω σ : ℝ) :
    polyPenalty q ω σ = (((1 / ((q : ℝ) * σ)) * (max ω 0) ^ q : ℝ) : EReal) := rfl

@[simp, grind =]
theorem polyPenalty_apply (q : ℕ) (ω σ : ℝ) :
    polyPenalty q ω σ = (((1 / ((q : ℝ) * σ)) * (max ω 0) ^ q : ℝ) : EReal) := rfl

/-- Derivative of the real-valued polynomial penalty function (`q ≥ 2`) on `ℝ`. -/
theorem hasDerivAt_polyPenalty_toReal {q : ℕ} (hq : 2 ≤ q) (σ ω : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (polyPenalty q t σ).toReal) ((1 / σ) * (max ω 0) ^ (q - 1)) ω := by
  have heq : (fun t : ℝ ↦ (polyPenalty q t σ).toReal) =
      fun t : ℝ ↦ (1 / ((q : ℝ) * σ)) * (max t 0) ^ q := by
    ext t
    simp only [polyPenalty, EReal.toReal_coe]
  rw [heq]
  have hd := (hasDerivAt_posPart_pow hq ω).const_mul (1 / ((q : ℝ) * σ))
  have hqpos : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  convert hd using 1
  field_simp

/-- For any integer `q ≥ 2`, the polynomial penalty function from Table 1 is a standard penalty
function. -/
theorem isStdPenalty_polyPenalty {q : ℕ} (hq : 2 ≤ q) : IsStdPenalty (polyPenalty q) := by
  intro σ hσ
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.2 (by omega)
  refine ⟨fun ω ↦ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_, ?_, ?_, ?_⟩
  · refine contDiff_one_iff_deriv.2
      ⟨fun ω ↦ (hasDerivAt_polyPenalty_toReal hq σ ω).differentiableAt, ?_⟩
    have hderiv_eq : deriv (fun t : ℝ ↦ (polyPenalty q t σ).toReal) =
        fun ω ↦ (1 / σ) * (max ω 0) ^ (q - 1) := by
      ext ω
      exact (hasDerivAt_polyPenalty_toReal hq σ ω).deriv
    rw [hderiv_eq]
    exact continuous_const.mul ((continuous_id.max continuous_const).pow (q - 1))
  · intro a b hab
    simp only [polyPenalty, EReal.coe_le_coe_iff]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (le_max_right a 0) (max_le_max hab le_rfl) q
  · intro ω hω
    have hq0 : q ≠ 0 := by omega
    simp [polyPenalty, hω, hq0]
  · intro ω hω
    refine ⟨?_, ?_⟩
    · simp only [polyPenalty, max_eq_left hω.le, EReal.coe_pos]
      positivity
    · have heq : (fun s : ℝ ↦ polyPenalty q ω s) =
          fun s : ℝ ↦ (((ω ^ q / (q : ℝ)) * s⁻¹ : ℝ) : EReal) := by
        ext s
        simp only [polyPenalty, max_eq_left hω.le, EReal.coe_eq_coe_iff]
        ring
      rw [heq]
      have ht := tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < ω ^ q / (q : ℝ))
      exact tendsto_coe_ereal_atTop_of_tendsto ht

/-- Inverse barrier function `ρ(ω; σ) = -σ / ω` for `ω < 0` and `⊤` for `ω ≥ 0` from Table 1. -/
def invBarrier (ω σ : ℝ) : EReal := by
  classical exact if ω < 0 then ((-σ / ω : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `invBarrier`. -/
theorem invBarrier_def (ω σ : ℝ) :
    invBarrier ω σ = by classical exact if ω < 0 then ((-σ / ω : ℝ) : EReal) else ⊤ := rfl

@[simp, grind =]
theorem invBarrier_of_neg {ω : ℝ} (hω : ω < 0) (σ : ℝ) :
    invBarrier ω σ = ((-σ / ω : ℝ) : EReal) := by
  classical rw [invBarrier_def, ite_eq_left hω]

@[simp, grind =]
theorem invBarrier_of_nonneg {ω : ℝ} (hω : 0 ≤ ω) (σ : ℝ) :
    invBarrier ω σ = ⊤ := by
  classical rw [invBarrier_def, ite_eq_right (not_lt.2 hω)]

/-- On `(-∞, 0)`, the real-valued inverse barrier function is `C^2` smooth. -/
theorem contDiffOn_invBarrier_toReal (σ : ℝ) :
    ContDiffOn ℝ 2 (fun ω ↦ (invBarrier ω σ).toReal) (Set.Iio 0) := by
  have heq : Set.EqOn (fun ω ↦ (invBarrier ω σ).toReal) (fun ω : ℝ ↦ -σ / ω) (Set.Iio 0) :=
    fun ω hω ↦ by simp [invBarrier_of_neg hω σ]
  refine ContDiffOn.congr ?_ heq
  exact contDiffOn_const.div contDiffOn_id fun ω hω ↦ ne_of_lt hω

/-- The inverse barrier function from Table 1 is a standard barrier function. -/
theorem isStdBarrier_invBarrier : IsStdBarrier invBarrier := by
  intro σ hσ
  refine ⟨fun ω hω ↦ by simp [invBarrier_of_neg hω σ], ?_,
    fun ω hω ↦ invBarrier_of_nonneg hω σ, ?_, ?_, ?_, ?_⟩
  · exact (contDiffOn_invBarrier_toReal σ).of_le (by norm_num)
  · intro a b hab
    dsimp only
    by_cases ha : a < 0 <;> by_cases hb : b < 0
    · rw [invBarrier_of_neg ha σ, invBarrier_of_neg hb σ, EReal.coe_le_coe_iff]
      have hdiv : σ / (-a) ≤ σ / (-b) :=
        div_le_div_of_nonneg_left hσ.le (neg_pos.2 hb) (neg_le_neg hab)
      have h1 : -σ / a = σ / (-a) := by ring
      have h2 : -σ / b = σ / (-b) := by ring
      rw [h1, h2]
      exact hdiv
    · rw [invBarrier_of_nonneg (not_lt.1 hb) σ]
      exact le_top
    · exact False.elim (ha (lt_of_le_of_lt hab hb))
    · rw [invBarrier_of_nonneg (not_lt.1 ha) σ, invBarrier_of_nonneg (not_lt.1 hb) σ]
  · intro ω hω
    rw [invBarrier_of_neg hω σ, EReal.coe_nonneg, neg_div]
    exact neg_nonneg.2 (div_nonpos_of_nonneg_of_nonpos hσ.le hω.le)
  · intro ω hω
    have heq : (fun s : ℝ ↦ invBarrier ω s) = fun s : ℝ ↦ (((-ω⁻¹) * s : ℝ) : EReal) := by
      ext s
      rw [invBarrier_of_neg hω s, EReal.coe_eq_coe_iff]
      ring
    rw [heq]
    have hlim : Tendsto (fun s : ℝ ↦ (-ω⁻¹) * s) (𝓝[>] 0) (𝓝 ((-ω⁻¹) * 0)) :=
      (continuous_const.mul continuous_id).continuousWithinAt
    rw [mul_zero] at hlim
    exact (continuous_coe_real_ereal.tendsto 0).comp hlim
  · have heq : (fun ω : ℝ ↦ invBarrier ω σ) =ᶠ[𝓝[<] 0] fun ω : ℝ ↦ ((σ * (-ω)⁻¹ : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin] with ω hω
      rw [invBarrier_of_neg hω σ, EReal.coe_eq_coe_iff]
      ring
    rw [tendsto_congr' heq]
    exact tendsto_coe_ereal_atTop_of_tendsto
      ((tendsto_inv_nhdsGT_zero.comp tendsto_neg_nhdsLT_zero).const_mul_atTop hσ)

end TableOneFunctions

end Papers.arxiv_2110_04974

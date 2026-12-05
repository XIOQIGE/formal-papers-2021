module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alka Arya, Shubham Singh, "A New Robust
   Network Slack Based Measure Model", arXiv:2110.11042, https://arxiv.org/abs/2110.11042.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Robust.BudgetedUncertainty.Basic
public import PaperLib.Optimization.Fractional.LinearFractional.Basic
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.Robust.RobustCounterpart.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Robust Two-Stage Slack-Based Measure Models

Core problem objects, decision-point structures, uncertainty sets, and deterministic/robust
feasibility, optimality, and efficiency definitions for the two-stage network Slack-Based Measure
(SBM) models of Arya and Singh (`arXiv:2110.11042`).

## Main declarations

- **Preliminaries (§2)**: `BasicSBMVar`, `basicSBMObj`, `basicSBMRecipObj`, `basicSBMCone`,
  `basicSBMConstraintLin`, `basicSBMConstraintRhs`, `basicSBMFeasible`, `undesirableSBMObj`,
  `undesirableSBMFeasible`, `portelaRangeX`, `portelaRangeY`.
- **Uncertainty sets (§2.6 & §3.2)**: `ellipsoidalSet`, `polyhedralSet`, `symmBudgetSet`,
  built on `Optimization.RobustCounterpart.transformedLpBall`, `Matrix.matrixPolyhedron`, and
  `Optimization.budgetPolytope`.
- **Stage 1 deterministic SBM (§3–§3.1)**: `Stage1Point`, `Stage1EpigraphPoint`, `stage1Obj`,
  `stage1EffMod1`, `stage1Eff`, `IsFeasibleMod3`, `IsFeasibleMod1`, `IsFeasibleMod4`,
  `IsFeasibleMod02`, `IsFeasibleMod04`, `IsFeasibleMod004`, `IsOptimalMod1`, `IsOptimalMod3`,
  `IsOptimalMod4`, `IsOptimalMod02`, `IsOptimalMod04`, `IsOptimalMod004`.
- **Stage 2 deterministic SBM (§3–§3.1)**: `Stage2Point`, `Stage2EpigraphPoint`, `stage2Obj`,
  `stage2ObjLiteral`, `stage2EffMod05`, `stage2EffMod05Literal`, `stage2Eff`, `overallEff`,
  `IsFeasibleMod05`, `IsOptimalMod05`, `IsOptimalMod05Literal`, `IsFeasibleMod07`,
  `IsFeasibleMod07Literal`, `IsOptimalMod07`, `IsFeasibleMod09`, `IsFeasibleMod09Literal`,
  `IsOptimalMod09`.
- **Uncertain two-stage SBM (§3.2)**: `IsFeasibleMod113`, `IsOptimalMod113`,
  `IsFeasibleRobustStage2`, `IsOptimalRobustStage2`.

## Source correspondence

Corresponds to `template.tex` Section 2 (Table 1, §2.2–§2.6) and
Section 3 (``–``, ``, ``–``,
``, and Definitions at lines 432–445, 592–597).

## Formalization Notes

Includes both the literal Stage 2 negative-sign / zero-intensity variants (`stage2ObjLiteral`,
`IsOptimalMod05Literal`, `IsFeasibleMod07Literal`, `IsFeasibleMod09Literal`) and the repaired
formulations (`stage2Obj`, `IsFeasibleMod05`, `IsFeasibleMod07`, `IsFeasibleMod09`) required for
Case-1 equivalence and boundedness.
-/

public section

namespace Papers.arxiv_2110_11042

open Matrix PaperLib.Optimization
open scoped BigOperators

/-! ### 1. Preliminaries: Basic SBM, Undesirable SBM, and Negative-Data Directional Ranges -/

section Preliminaries

/-- Decision vector `(λ, s⁻, s⁺)` for Tone's basic SBM model (Table 1). -/
abbrev BasicSBMVar (n m s : ℕ) := (Fin n → ℝ) × (Fin m → ℝ) × (Fin s → ℝ)

/-- Nonnegative orthant cone `{v | λ ≥ 0, s⁻ ≥ 0, s⁺ ≥ 0}` for `BasicSBMVar`. -/
def basicSBMCone (n m s : ℕ) : Set (BasicSBMVar n m s) :=
  {v | (∀ j, 0 ≤ v.1 j) ∧ (∀ i, 0 ≤ v.2.1 i) ∧ (∀ r, 0 ≤ v.2.2 r)}

lemma basicSBMCone_def (n m s : ℕ) :
    basicSBMCone n m s =
      {v | (∀ j, 0 ≤ v.1 j) ∧ (∀ i, 0 ≤ v.2.1 i) ∧ (∀ r, 0 ≤ v.2.2 r)} := by
  rfl

@[simp, grind =]
lemma mem_basicSBMCone_iff {n m s : ℕ} {v : BasicSBMVar n m s} :
    v ∈ basicSBMCone n m s ↔
      (∀ j, 0 ≤ v.1 j) ∧ (∀ i, 0 ≤ v.2.1 i) ∧ (∀ r, 0 ≤ v.2.2 r) := by
  rfl

/-- Positive cone-scaling property for `basicSBMCone`. -/
theorem basicSBMCone_smul_mem {n m s : ℕ} ⦃v : BasicSBMVar n m s⦄
    (hv : v ∈ basicSBMCone n m s) ⦃t : ℝ⦄ (ht : 0 < t) :
    t • v ∈ basicSBMCone n m s := by
  refine ⟨fun j ↦ mul_nonneg ht.le (hv.1 j), fun i ↦ mul_nonneg ht.le (hv.2.1 i),
    fun r ↦ mul_nonneg ht.le (hv.2.2 r)⟩

/-- Linear numerator slack functional `- (1/m) ∑_i s⁻_i / x_{ik}` for basic SBM. -/
noncomputable def basicSBMNumLin {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (k : Fin n) : BasicSBMVar n m s →ₗ[ℝ] ℝ where
  toFun v := -((∑ i : Fin m, v.2.1 i / x i k) / (m : ℝ))
  map_add' u v := by
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, add_div, Finset.sum_add_distrib]
    ring
  map_smul' r v := by
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
      ← Finset.mul_sum, RingHom.id_apply]
    ring

@[simp, grind =]
lemma basicSBMNumLin_apply {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (k : Fin n)
    (v : BasicSBMVar n m s) :
    basicSBMNumLin x k v = -((∑ i : Fin m, v.2.1 i / x i k) / (m : ℝ)) := by
  rfl

/-- Linear denominator slack functional `(1/s) ∑_r s⁺_r / y_{rk}` for basic SBM. -/
noncomputable def basicSBMDenLin {m n s : ℕ} (y : Matrix (Fin s) (Fin n) ℝ)
    (k : Fin n) : BasicSBMVar n m s →ₗ[ℝ] ℝ where
  toFun v := (∑ r : Fin s, v.2.2 r / y r k) / (s : ℝ)
  map_add' u v := by
    simp only [Prod.snd_add, Pi.add_apply, add_div, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum,
      RingHom.id_apply]

@[simp, grind =]
lemma basicSBMDenLin_apply {m n s : ℕ} (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n)
    (v : BasicSBMVar n m s) :
    basicSBMDenLin y k v = (∑ r : Fin s, v.2.2 r / y r k) / (s : ℝ) := by
  rfl

private noncomputable def basicSBMConstraintLinPos {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) :
    (Fin m ⊕ Fin s ⊕ Unit) → BasicSBMVar n m s →ₗ[ℝ] ℝ
  | .inl i =>
    { toFun := fun v ↦ (∑ j : Fin n, x i j * v.1 j) + v.2.1 i
      map_add' := fun u v ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm,
          ← Finset.mul_sum, RingHom.id_apply]
        ring }
  | .inr (.inl r) =>
    { toFun := fun v ↦ (∑ j : Fin n, y r j * v.1 j) - v.2.2 r
      map_add' := fun u v ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm,
          ← Finset.mul_sum, RingHom.id_apply]
        ring }
  | .inr (.inr ()) =>
    { toFun := fun v ↦ ∑ j : Fin n, v.1 j
      map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [← Finset.mul_sum] }

private def basicSBMConstraintRhsPos {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) :
    (Fin m ⊕ Fin s ⊕ Unit) → ℝ
  | .inl i => x i k
  | .inr (.inl r) => y r k
  | .inr (.inr ()) => 1

/-- Constraint linear functionals for Table 1 basic SBM equalities as two-sided inequalities. -/
noncomputable def basicSBMConstraintLin {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) :
    (Fin m ⊕ Fin s ⊕ Unit) ⊕ (Fin m ⊕ Fin s ⊕ Unit) → BasicSBMVar n m s →ₗ[ℝ] ℝ :=
  Sum.elim (basicSBMConstraintLinPos x y) (fun idx ↦ -(basicSBMConstraintLinPos x y idx))

@[simp, grind =]
lemma basicSBMConstraintLin_inl_inl {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (i : Fin m) (v : BasicSBMVar n m s) :
    basicSBMConstraintLin x y (.inl (.inl i)) v = (∑ j : Fin n, x i j * v.1 j) + v.2.1 i := by
  rfl

@[simp, grind =]
lemma basicSBMConstraintLin_inl_inr_inl {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (r : Fin s) (v : BasicSBMVar n m s) :
    basicSBMConstraintLin x y (.inl (.inr (.inl r))) v =
      (∑ j : Fin n, y r j * v.1 j) - v.2.2 r := by
  rfl

@[simp, grind =]
lemma basicSBMConstraintLin_inl_inr_inr {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (v : BasicSBMVar n m s) :
    basicSBMConstraintLin x y (.inl (.inr (.inr ()))) v = ∑ j : Fin n, v.1 j := by
  rfl

@[simp, grind =]
lemma basicSBMConstraintLin_inr {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (idx : Fin m ⊕ Fin s ⊕ Unit) (v : BasicSBMVar n m s) :
    basicSBMConstraintLin x y (.inr idx) v = -(basicSBMConstraintLin x y (.inl idx) v) := by
  rfl

/-- Right-hand side vector for Table 1 basic SBM constraints. -/
def basicSBMConstraintRhs {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) :
    (Fin m ⊕ Fin s ⊕ Unit) ⊕ (Fin m ⊕ Fin s ⊕ Unit) → ℝ :=
  Sum.elim (basicSBMConstraintRhsPos x y k) (fun idx ↦ -(basicSBMConstraintRhsPos x y k idx))

@[simp, grind =]
lemma basicSBMConstraintRhs_inl_inl {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) (i : Fin m) :
    basicSBMConstraintRhs x y k (.inl (.inl i)) = x i k := by
  rfl

@[simp, grind =]
lemma basicSBMConstraintRhs_inl_inr_inl {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) (r : Fin s) :
    basicSBMConstraintRhs x y k (.inl (.inr (.inl r))) = y r k := by
  rfl

@[simp, grind =]
lemma basicSBMConstraintRhs_inl_inr_inr {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) :
    basicSBMConstraintRhs x y k (.inl (.inr (.inr ()))) = 1 := by
  rfl

@[simp, grind =]
lemma basicSBMConstraintRhs_inr {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) (idx : Fin m ⊕ Fin s ⊕ Unit) :
    basicSBMConstraintRhs x y k (.inr idx) = -(basicSBMConstraintRhs x y k (.inl idx)) := by
  rfl

/-- Tone's fractional SBM efficiency objective `P_k` (Table 1, left column), built on
`Optimization.lfpObj`. -/
noncomputable def basicSBMObj {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) (v : BasicSBMVar n m s) : ℝ :=
  lfpObj (basicSBMNumLin x k) (basicSBMDenLin y k) 1 1 v

lemma basicSBMObj_def {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) :
    basicSBMObj x y k = lfpObj (basicSBMNumLin x k) (basicSBMDenLin y k) 1 1 := by
  rfl

/-- Reciprocal fractional SBM objective `1 / P_k` maximized in the output-normalized Charnes–Cooper
LP of Table 1, built on `Optimization.lfpObj`. -/
noncomputable def basicSBMRecipObj {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) (v : BasicSBMVar n m s) : ℝ :=
  lfpObj (basicSBMDenLin y k) (basicSBMNumLin x k) 1 1 v

lemma basicSBMRecipObj_def {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) :
    basicSBMRecipObj x y k = lfpObj (basicSBMDenLin y k) (basicSBMNumLin x k) 1 1 := by
  rfl

/-- Feasible set of the fractional SBM model (Table 1) via `Optimization.lfpFeasible` with positive
input-numerator denominator `0 < 1 - (1/m) ∑ s⁻_i / x_{ik}`. -/
noncomputable def basicSBMFeasible {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) : Set (BasicSBMVar n m s) :=
  lfpFeasible (basicSBMCone n m s) (basicSBMConstraintLin x y)
    (basicSBMConstraintRhs x y k) (basicSBMNumLin x k) 1

lemma basicSBMFeasible_def {m n s : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (y : Matrix (Fin s) (Fin n) ℝ) (k : Fin n) :
    basicSBMFeasible x y k =
      lfpFeasible (basicSBMCone n m s) (basicSBMConstraintLin x y)
        (basicSBMConstraintRhs x y k) (basicSBMNumLin x k) 1 := by
  rfl

/-- Expanded membership characterization for Table 1 basic SBM feasibility. -/
@[simp, grind =]
lemma mem_basicSBMFeasible_iff {m n s : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {y : Matrix (Fin s) (Fin n) ℝ} {k : Fin n} {v : BasicSBMVar n m s} :
    v ∈ basicSBMFeasible x y k ↔
      (∀ j, 0 ≤ v.1 j) ∧ (∀ i, 0 ≤ v.2.1 i) ∧ (∀ r, 0 ≤ v.2.2 r) ∧
      (∀ i, (∑ j : Fin n, x i j * v.1 j) + v.2.1 i = x i k) ∧
      (∀ r, (∑ j : Fin n, y r j * v.1 j) - v.2.2 r = y r k) ∧
      (∑ j : Fin n, v.1 j = 1) ∧
      0 < 1 - (∑ i : Fin m, v.2.1 i / x i k) / (m : ℝ) := by
  rw [basicSBMFeasible_def, mem_lfpFeasible_iff, mem_basicSBMCone_iff, basicSBMNumLin_apply]
  simp only [Sum.forall, Unique.forall_iff, basicSBMConstraintLin_inl_inl,
    basicSBMConstraintRhs_inl_inl, basicSBMConstraintLin_inl_inr_inl,
    basicSBMConstraintRhs_inl_inr_inl, basicSBMConstraintLin_inr,
    basicSBMConstraintRhs_inr, neg_le_neg_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨⟨hi1, hr1, hs1⟩, ⟨hi2, hr2, hs2⟩⟩, hden⟩
    refine ⟨h1, h2, h3, fun i ↦ le_antisymm (hi1 i) (hi2 i),
      fun r ↦ le_antisymm (hr1 r) (hr2 r), le_antisymm hs1 hs2, by linarith⟩
  · rintro ⟨h1, h2, h3, hi, hr, hs, hden⟩
    refine ⟨⟨h1, h2, h3⟩,
      ⟨⟨fun i ↦ (hi i).le, fun r ↦ (hr r).le, hs.le⟩,
       ⟨fun i ↦ (hi i).ge, fun r ↦ (hr r).ge, hs.ge⟩⟩, by linarith⟩

/-- Tone's fractional SBM efficiency with desirable (`yD`) and undesirable (`yU`) outputs (§2.2). -/
noncomputable def undesirableSBMObj {m s₁ s₂ : ℕ} (x : Fin m → ℝ) (yD : Fin s₁ → ℝ)
    (yU : Fin s₂ → ℝ) (sMinus : Fin m → ℝ) (sDes : Fin s₁ → ℝ) (sUndes : Fin s₂ → ℝ) : ℝ :=
  (1 - (∑ i : Fin m, sMinus i / x i) / (m : ℝ)) /
    (1 + ((∑ r₁ : Fin s₁, sDes r₁ / yD r₁) + (∑ r₂ : Fin s₂, sUndes r₂ / yU r₂)) /
      ((s₁ + s₂ : ℕ) : ℝ))

lemma undesirableSBMObj_def {m s₁ s₂ : ℕ} (x : Fin m → ℝ) (yD : Fin s₁ → ℝ)
    (yU : Fin s₂ → ℝ) (sMinus : Fin m → ℝ) (sDes : Fin s₁ → ℝ) (sUndes : Fin s₂ → ℝ) :
    undesirableSBMObj x yD yU sMinus sDes sUndes =
      (1 - (∑ i : Fin m, sMinus i / x i) / (m : ℝ)) /
        (1 + ((∑ r₁ : Fin s₁, sDes r₁ / yD r₁) + (∑ r₂ : Fin s₂, sUndes r₂ / yU r₂)) /
          ((s₁ + s₂ : ℕ) : ℝ)) := by
  rfl

/-- Feasible slacks and weights for Tone's SBM model with undesirable outputs (§2.2). -/
def undesirableSBMFeasible {m s₁ s₂ n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n)
    (lam : Fin n → ℝ) (sMinus : Fin m → ℝ) (sDes : Fin s₁ → ℝ) (sUndes : Fin s₂ → ℝ) : Prop :=
  (∀ j, 0 ≤ lam j) ∧ (∀ i, 0 ≤ sMinus i) ∧ (∀ r₁, 0 ≤ sDes r₁) ∧ (∀ r₂, 0 ≤ sUndes r₂) ∧
  (∀ i, x i k = (∑ j : Fin n, x i j * lam j) + sMinus i) ∧
  (∀ r₁, yD r₁ k = (∑ j : Fin n, yD r₁ j * lam j) - sDes r₁) ∧
  (∀ r₂, yU r₂ k = (∑ j : Fin n, yU r₂ j * lam j) + sUndes r₂)

lemma undesirableSBMFeasible_iff {m s₁ s₂ n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {lam : Fin n → ℝ} {sMinus : Fin m → ℝ} {sDes : Fin s₁ → ℝ} {sUndes : Fin s₂ → ℝ} :
    undesirableSBMFeasible x yD yU k lam sMinus sDes sUndes ↔
      (∀ j, 0 ≤ lam j) ∧ (∀ i, 0 ≤ sMinus i) ∧ (∀ r₁, 0 ≤ sDes r₁) ∧ (∀ r₂, 0 ≤ sUndes r₂) ∧
      (∀ i, x i k = (∑ j : Fin n, x i j * lam j) + sMinus i) ∧
      (∀ r₁, yD r₁ k = (∑ j : Fin n, yD r₁ j * lam j) - sDes r₁) ∧
      (∀ r₂, yU r₂ k = (∑ j : Fin n, yU r₂ j * lam j) + sUndes r₂) := by
  rfl

/-- Portela et al. (2004) input directional range `R^x_{ip} = x_{ip} - min_j x_{ij}` (§2.3). -/
noncomputable def portelaRangeX {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (p : Fin n) : ℝ :=
  x i p - ⨅ j : Fin n, x i j

/-- Portela et al. (2004) output directional range `R^y_{rp} = max_j y_{rj} - y_{rp}` (§2.3). -/
noncomputable def portelaRangeY {s n : ℕ} (y : Matrix (Fin s) (Fin n) ℝ) (r : Fin s)
    (p : Fin n) : ℝ :=
  (⨆ j : Fin n, y r j) - y r p

/-- Nonnegativity of Portela input directional ranges for nonempty DMU sets. -/
lemma portelaRangeX_nonneg {m n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (p : Fin n) : 0 ≤ portelaRangeX x i p :=
  sub_nonneg.mpr (ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) p)

/-- Nonnegativity of Portela output directional ranges for nonempty DMU sets. -/
lemma portelaRangeY_nonneg {s n : ℕ} (y : Matrix (Fin s) (Fin n) ℝ) (r : Fin s)
    (p : Fin n) : 0 ≤ portelaRangeY y r p :=
  sub_nonneg.mpr (le_ciSup (Set.Finite.bddAbove (Set.finite_range _)) p)

end Preliminaries

/-! ### 2. Canonical Uncertainty Sets (§2.6 & §3.2) -/

section UncertaintySets

/-- Ellipsoidal uncertainty set `{ζ : Fin L → ℝ | ‖ζ‖₂ ≤ Ω}` built on
`Optimization.RobustCounterpart.transformedLpBall 2 1 Ω`. -/
def ellipsoidalSet (L : ℕ) (Ω : ℝ) : Set (Fin L → ℝ) :=
  RobustCounterpart.transformedLpBall 2 (1 : Matrix (Fin L) (Fin L) ℝ) Ω

lemma ellipsoidalSet_def (L : ℕ) (Ω : ℝ) :
    ellipsoidalSet L Ω =
      RobustCounterpart.transformedLpBall 2 (1 : Matrix (Fin L) (Fin L) ℝ) Ω := by
  rfl

@[simp, grind =]
lemma mem_ellipsoidalSet_iff {L : ℕ} {Ω : ℝ} {ζ : Fin L → ℝ} :
    ζ ∈ ellipsoidalSet L Ω ↔ √(∑ ℓ : Fin L, ζ ℓ ^ 2) ≤ Ω := by
  have h1 : IsUnit (1 : Matrix (Fin L) (Fin L) ℝ).det := by simp
  rw [ellipsoidalSet_def, RobustCounterpart.transformedLpBall_eq_image h1 Ω]
  have hmul : ∀ u : Fin L → ℝ, (1 : Matrix (Fin L) (Fin L) ℝ) *ᵥ u = u := fun u ↦ by
    ext i
    simp [Matrix.mulVec, Matrix.one_apply, dotProduct]
  simp only [Set.mem_image, Set.mem_ofPred_eq, hmul, exists_eq_right]
  rw [PiLp.norm_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Polyhedral uncertainty set `{ζ : Fin L → ℝ | H *ᵥ ζ + q ≥ 0}` built on
`Matrix.matrixPolyhedron (-H) q`. -/
def polyhedralSet {K L : ℕ} (H : Matrix (Fin K) (Fin L) ℝ) (q : Fin K → ℝ) :
    Set (Fin L → ℝ) :=
  Matrix.matrixPolyhedron (-H) q

lemma polyhedralSet_def {K L : ℕ} (H : Matrix (Fin K) (Fin L) ℝ) (q : Fin K → ℝ) :
    polyhedralSet H q = Matrix.matrixPolyhedron (-H) q := by
  rfl

@[simp, grind =]
lemma mem_polyhedralSet_iff {K L : ℕ} {H : Matrix (Fin K) (Fin L) ℝ} {q : Fin K → ℝ}
    {ζ : Fin L → ℝ} :
    ζ ∈ polyhedralSet H q ↔ ∀ r : Fin K, 0 ≤ (H *ᵥ ζ) r + q r := by
  rw [polyhedralSet_def, Matrix.mem_matrixPolyhedron_iff, Pi.le_def]
  refine forall_congr' fun r ↦ ?_
  simp only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_iff_add_nonneg, add_comm]

/-- Symmetric Bertsimas–Sim budget uncertainty set `{ζ ∈ [-1, 1]^L | ‖ζ‖₁ ≤ Γ}` (§2.6, §3.2). -/
def symmBudgetSet (L : ℕ) (Γ : ℝ) : Set (Fin L → ℝ) :=
  {ζ : Fin L → ℝ | (∀ ℓ : Fin L, |ζ ℓ| ≤ 1) ∧ ∑ ℓ : Fin L, |ζ ℓ| ≤ Γ}

lemma symmBudgetSet_def (L : ℕ) (Γ : ℝ) :
    symmBudgetSet L Γ =
      {ζ : Fin L → ℝ | (∀ ℓ : Fin L, |ζ ℓ| ≤ 1) ∧ ∑ ℓ : Fin L, |ζ ℓ| ≤ Γ} := by
  rfl

@[simp, grind =]
lemma mem_symmBudgetSet_iff {L : ℕ} {Γ : ℝ} {ζ : Fin L → ℝ} :
    ζ ∈ symmBudgetSet L Γ ↔ (∀ ℓ : Fin L, |ζ ℓ| ≤ 1) ∧ ∑ ℓ : Fin L, |ζ ℓ| ≤ Γ := by
  rfl

/-- Coordinatewise absolute values place `ζ ∈ symmBudgetSet L Γ` iff `|ζ| ∈ budgetPolytope`. -/
lemma mem_symmBudgetSet_iff_abs_mem_budgetPolytope {L : ℕ} {Γ : ℝ} {ζ : Fin L → ℝ} :
    ζ ∈ symmBudgetSet L Γ ↔ (fun ℓ ↦ |ζ ℓ|) ∈ budgetPolytope (Fin L) Γ := by
  simp only [mem_symmBudgetSet_iff, mem_budgetPolytope_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun ℓ ↦ ⟨abs_nonneg _, h1 ℓ⟩, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun ℓ ↦ (h1 ℓ).2, h2⟩⟩

end UncertaintySets

/-! ### 3. Stage 1 Deterministic SBM Models (`mod1`, `mod3`, `mod4`, `mod02`, `mod04`, `mod004`) -/

section Stage1Defs

/-- Decision variables `(p₁, λ', S⁻, S_d)` for Stage 1 LP SBM (`mod1`, `mod3`, `mod4`, `mod02`). -/
@[ext]
structure Stage1Point (m D n : ℕ) where
  /-- Charnes–Cooper scaling variable `p₁ > 0`. -/
  p : ℝ
  /-- Intensity weights `λ'_j ≥ 0`. -/
  lam : Fin n → ℝ
  /-- Input excess slacks `S⁻_{ik} ≥ 0`. -/
  sMinus : Fin m → ℝ
  /-- Intermediate shortfall slacks `S_{dk} ≥ 0`. -/
  sInt : Fin D → ℝ

/-- Extended decision variables `(w₁, p₁, λ', S⁻, S_d, a, b)` for `mod004` and robust Stage 1. -/
@[ext]
structure Stage1EpigraphPoint (m D n : ℕ) where
  /-- Epigraph objective variable `w_k^1`. -/
  w : ℝ
  /-- Charnes–Cooper scaling variable `p₁ > 0`. -/
  p : ℝ
  /-- Intensity weights `λ'_j ≥ 0`. -/
  lam : Fin n → ℝ
  /-- Input excess slacks `S⁻_{ik} ≥ 0`. -/
  sMinus : Fin m → ℝ
  /-- Intermediate shortfall slacks `S_{dk} ≥ 0`. -/
  sInt : Fin D → ℝ
  /-- Auxiliary input ratio variables `a_{ik}`. -/
  a : Fin m → ℝ
  /-- Auxiliary intermediate ratio variables `b_{dk}`. -/
  b : Fin D → ℝ

/-- Stage 1 objective `F_k^1 = p₁ + (1/D) ∑_d S_{dk} / z_{dk}` for `mod1`, `mod3`, `mod4`,
`mod02`. -/
noncomputable def stage1Obj {D n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n)
    {m : ℕ} (s : Stage1Point m D n) : ℝ :=
  s.p + (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ)

lemma stage1Obj_def {D n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n)
    {m : ℕ} (s : Stage1Point m D n) :
    stage1Obj z k s = s.p + (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ) := by
  rfl

/-- Stage 1 efficiency `θ_k^1 = 1 / F_k^1` in Model `mod1`. -/
noncomputable def stage1EffMod1 {m D n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n)
    (s : Stage1Point m D n) : ℝ :=
  1 / stage1Obj z k s

lemma stage1EffMod1_def {m D n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n)
    (s : Stage1Point m D n) : stage1EffMod1 z k s = 1 / stage1Obj z k s := by
  rfl

/-- Stage 1 efficiency `Eff_k^1 = 1 / w_k^1` in Model `mod004` (and robust Stage 1 models). -/
noncomputable def stage1Eff {m D n : ℕ} (s : Stage1EpigraphPoint m D n) : ℝ :=
  1 / s.w

lemma stage1Eff_def {m D n : ℕ} (s : Stage1EpigraphPoint m D n) : stage1Eff s = 1 / s.w := by
  rfl

/-- Feasibility for Stage 1 Model `mod3` with right-hand side parameter `t` (`mod1` at `t = 1`). -/
def IsFeasibleMod3 (t : ℝ) {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (s : Stage1Point m D n) : Prop :=
  s.p - (∑ i : Fin m, s.sMinus i / x i k) / (m : ℝ) = t ∧
  (∀ i : Fin m, s.p * x i k = (∑ j : Fin n, x i j * s.lam j) + s.sMinus i) ∧
  (∀ d : Fin D, s.p * z d k = (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
  ∑ j : Fin n, s.lam j = s.p ∧
  0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ i : Fin m, 0 ≤ s.sMinus i) ∧
    (∀ d : Fin D, 0 ≤ s.sInt d)

/-- Feasibility for Stage 1 Model `mod1` (`t = 1` specialization of `IsFeasibleMod3`). -/
def IsFeasibleMod1 {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (s : Stage1Point m D n) : Prop :=
  IsFeasibleMod3 1 x z k s

/-- Feasibility for Stage 1 inequality-normalized Model `mod4` (`≤ t`). -/
def IsFeasibleMod4 (t : ℝ) {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (s : Stage1Point m D n) : Prop :=
  s.p - (∑ i : Fin m, s.sMinus i / x i k) / (m : ℝ) ≤ t ∧
  (∀ i : Fin m, s.p * x i k = (∑ j : Fin n, x i j * s.lam j) + s.sMinus i) ∧
  (∀ d : Fin D, s.p * z d k = (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
  ∑ j : Fin n, s.lam j = s.p ∧
  0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ i : Fin m, 0 ≤ s.sMinus i) ∧
    (∀ d : Fin D, 0 ≤ s.sInt d)

/-- Feasibility for Stage 1 Model `mod02` (`t = 1` with slack inequalities). -/
def IsFeasibleMod02 {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (s : Stage1Point m D n) : Prop :=
  s.p - (∑ i : Fin m, s.sMinus i / x i k) / (m : ℝ) ≤ 1 ∧
  (∀ i : Fin m, 0 ≤ s.p * x i k - (∑ j : Fin n, x i j * s.lam j) - s.sMinus i) ∧
  (∀ d : Fin D, s.p * z d k - (∑ j : Fin n, z d j * s.lam j) + s.sInt d ≤ 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧
  0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ i : Fin m, 0 ≤ s.sMinus i) ∧
    (∀ d : Fin D, 0 ≤ s.sInt d)

/-- Feasibility for Stage 1 epigraph Model `mod04`. -/
def IsFeasibleMod04 {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (w : ℝ) (s : Stage1Point m D n) : Prop :=
  w - s.p - (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ) ≤ 0 ∧ IsFeasibleMod02 x z k s

/-- Feasibility for Stage 1 Model `mod004` with auxiliary ratio variables `a, b`. -/
def IsFeasibleMod004 {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (s : Stage1EpigraphPoint m D n) : Prop :=
  s.w - s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 0 ∧
  s.p - (∑ i : Fin m, s.a i) / (m : ℝ) ≤ 1 ∧
  (∀ i : Fin m, -(s.p * x i k - (∑ j : Fin n, x i j * s.lam j) - s.sMinus i) ≤ 0) ∧
  (∀ d : Fin D, s.p * z d k - (∑ j : Fin n, z d j * s.lam j) + s.sInt d ≤ 0) ∧
  (∀ d : Fin D, z d k * s.b d - s.sInt d ≤ 0) ∧
  (∀ i : Fin m, x i k * s.a i - s.sMinus i ≤ 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧
  0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ i : Fin m, 0 ≤ s.sMinus i) ∧
    (∀ d : Fin D, 0 ≤ s.sInt d)

/-- Optimality predicate for Stage 1 Model `mod1`. -/
def IsOptimalMod1 {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (s : Stage1Point m D n) : Prop :=
  IsFeasibleMod1 x z k s ∧ ∀ s', IsFeasibleMod1 x z k s' → stage1Obj z k s' ≤ stage1Obj z k s

/-- Optimality predicate for Stage 1 Model `mod3`. -/
def IsOptimalMod3 (t : ℝ) {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (s : Stage1Point m D n) : Prop :=
  IsFeasibleMod3 t x z k s ∧
    ∀ s', IsFeasibleMod3 t x z k s' → stage1Obj z k s' ≤ stage1Obj z k s

/-- Optimality predicate for Stage 1 Model `mod4`. -/
def IsOptimalMod4 (t : ℝ) {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (s : Stage1Point m D n) : Prop :=
  IsFeasibleMod4 t x z k s ∧
    ∀ s', IsFeasibleMod4 t x z k s' → stage1Obj z k s' ≤ stage1Obj z k s

/-- Optimality predicate for Stage 1 Model `mod02`. -/
def IsOptimalMod02 {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (s : Stage1Point m D n) : Prop :=
  IsFeasibleMod02 x z k s ∧ ∀ s', IsFeasibleMod02 x z k s' → stage1Obj z k s' ≤ stage1Obj z k s

/-- Optimality predicate for Stage 1 epigraph Model `mod04`. -/
def IsOptimalMod04 {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (w : ℝ) (s : Stage1Point m D n) : Prop :=
  IsFeasibleMod04 x z k w s ∧ ∀ w' s', IsFeasibleMod04 x z k w' s' → w' ≤ w

/-- Optimality predicate for Stage 1 auxiliary Model `mod004`. -/
def IsOptimalMod004 {m D n : ℕ} (x : Matrix (Fin m) (Fin n) ℝ)
    (z : Matrix (Fin D) (Fin n) ℝ) (k : Fin n) (s : Stage1EpigraphPoint m D n) : Prop :=
  IsFeasibleMod004 x z k s ∧ ∀ s', IsFeasibleMod004 x z k s' → s'.w ≤ s.w

@[simp, grind =] lemma isFeasibleMod3_iff {t : ℝ} {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s : Stage1Point m D n} :
    IsFeasibleMod3 t x z k s ↔
      s.p - (∑ i : Fin m, s.sMinus i / x i k) / (m : ℝ) = t ∧
      (∀ i : Fin m, s.p * x i k = (∑ j : Fin n, x i j * s.lam j) + s.sMinus i) ∧
      (∀ d : Fin D, s.p * z d k = (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
      ∑ j : Fin n, s.lam j = s.p ∧ 0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
      (∀ i : Fin m, 0 ≤ s.sMinus i) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) := by
  rfl

@[simp, grind =] lemma isFeasibleMod1_iff {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s : Stage1Point m D n} :
    IsFeasibleMod1 x z k s ↔ IsFeasibleMod3 1 x z k s := by
  rfl

@[simp, grind =] lemma isFeasibleMod4_iff {t : ℝ} {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s : Stage1Point m D n} :
    IsFeasibleMod4 t x z k s ↔
      s.p - (∑ i : Fin m, s.sMinus i / x i k) / (m : ℝ) ≤ t ∧
      (∀ i : Fin m, s.p * x i k = (∑ j : Fin n, x i j * s.lam j) + s.sMinus i) ∧
      (∀ d : Fin D, s.p * z d k = (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
      ∑ j : Fin n, s.lam j = s.p ∧ 0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
      (∀ i : Fin m, 0 ≤ s.sMinus i) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) := by
  rfl

@[simp, grind =] lemma isFeasibleMod02_iff {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s : Stage1Point m D n} :
    IsFeasibleMod02 x z k s ↔
      s.p - (∑ i : Fin m, s.sMinus i / x i k) / (m : ℝ) ≤ 1 ∧
      (∀ i : Fin m, 0 ≤ s.p * x i k - (∑ j : Fin n, x i j * s.lam j) - s.sMinus i) ∧
      (∀ d : Fin D, s.p * z d k - (∑ j : Fin n, z d j * s.lam j) + s.sInt d ≤ 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
      (∀ i : Fin m, 0 ≤ s.sMinus i) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) := by
  rfl

@[simp, grind =] lemma isFeasibleMod04_iff {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {w : ℝ} {s : Stage1Point m D n} :
    IsFeasibleMod04 x z k w s ↔
      w - s.p - (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ) ≤ 0 ∧
      IsFeasibleMod02 x z k s := by
  rfl

@[simp, grind =] lemma isFeasibleMod004_iff {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s : Stage1EpigraphPoint m D n} :
    IsFeasibleMod004 x z k s ↔
      s.w - s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 0 ∧
      s.p - (∑ i : Fin m, s.a i) / (m : ℝ) ≤ 1 ∧
      (∀ i : Fin m, -(s.p * x i k - (∑ j : Fin n, x i j * s.lam j) - s.sMinus i) ≤ 0) ∧
      (∀ d : Fin D, s.p * z d k - (∑ j : Fin n, z d j * s.lam j) + s.sInt d ≤ 0) ∧
      (∀ d : Fin D, z d k * s.b d - s.sInt d ≤ 0) ∧
      (∀ i : Fin m, x i k * s.a i - s.sMinus i ≤ 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
      (∀ i : Fin m, 0 ≤ s.sMinus i) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) := by
  rfl

lemma isOptimalMod1_iff {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s : Stage1Point m D n} :
    IsOptimalMod1 x z k s ↔
      IsFeasibleMod1 x z k s ∧ ∀ s', IsFeasibleMod1 x z k s' → stage1Obj z k s' ≤ stage1Obj z k s :=
  Iff.rfl

lemma isOptimalMod3_iff {t : ℝ} {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s : Stage1Point m D n} :
    IsOptimalMod3 t x z k s ↔
      IsFeasibleMod3 t x z k s ∧
        ∀ s', IsFeasibleMod3 t x z k s' → stage1Obj z k s' ≤ stage1Obj z k s :=
  Iff.rfl

lemma isOptimalMod4_iff {t : ℝ} {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s : Stage1Point m D n} :
    IsOptimalMod4 t x z k s ↔
      IsFeasibleMod4 t x z k s ∧
        ∀ s', IsFeasibleMod4 t x z k s' → stage1Obj z k s' ≤ stage1Obj z k s :=
  Iff.rfl

lemma isOptimalMod02_iff {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s : Stage1Point m D n} :
    IsOptimalMod02 x z k s ↔
      IsFeasibleMod02 x z k s ∧
        ∀ s', IsFeasibleMod02 x z k s' → stage1Obj z k s' ≤ stage1Obj z k s :=
  Iff.rfl

lemma isOptimalMod04_iff {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {w : ℝ} {s : Stage1Point m D n} :
    IsOptimalMod04 x z k w s ↔
      IsFeasibleMod04 x z k w s ∧ ∀ w' s', IsFeasibleMod04 x z k w' s' → w' ≤ w :=
  Iff.rfl

lemma isOptimalMod004_iff {m D n : ℕ} {x : Matrix (Fin m) (Fin n) ℝ}
    {z : Matrix (Fin D) (Fin n) ℝ} {k : Fin n} {s : Stage1EpigraphPoint m D n} :
    IsOptimalMod004 x z k s ↔
      IsFeasibleMod004 x z k s ∧ ∀ s', IsFeasibleMod004 x z k s' → s'.w ≤ s.w :=
  Iff.rfl

end Stage1Defs

/-! ### 4. Stage 2 Deterministic SBM Models (`mod2`, `05`, `07`, `09`) -/

section Stage2Defs

/-- Decision variables `(p₂, λ', S_d, S⁺_D, S⁺_U)` for Stage 2 LP SBM (`mod2`, `05`, `07`). -/
@[ext]
structure Stage2Point (D s₁ s₂ n : ℕ) where
  /-- Charnes–Cooper scaling variable `p₂ > 0`. -/
  p : ℝ
  /-- Intensity weights `λ'_j ≥ 0`. -/
  lam : Fin n → ℝ
  /-- Intermediate excess slacks `S_{dk} ≥ 0`. -/
  sInt : Fin D → ℝ
  /-- Desirable output shortfall slacks `S⁺_{r₁k} ≥ 0`. -/
  sDes : Fin s₁ → ℝ
  /-- Undesirable output excess slacks `S⁺_{r₂k} ≥ 0`. -/
  sUndes : Fin s₂ → ℝ

/-- Extended decision variables for Stage 2 epigraph Model `09` and robust Stage 2 models. -/
@[ext]
structure Stage2EpigraphPoint (D s₁ s₂ n : ℕ) where
  /-- Epigraph objective variable `w_k^2`. -/
  w : ℝ
  /-- Charnes–Cooper scaling variable `p₂ > 0`. -/
  p : ℝ
  /-- Intensity weights `λ'_j ≥ 0`. -/
  lam : Fin n → ℝ
  /-- Intermediate excess slacks `S_{dk} ≥ 0`. -/
  sInt : Fin D → ℝ
  /-- Desirable output shortfall slacks `S⁺_{r₁k} ≥ 0`. -/
  sDes : Fin s₁ → ℝ
  /-- Undesirable output excess slacks `S⁺_{r₂k} ≥ 0`. -/
  sUndes : Fin s₂ → ℝ
  /-- Auxiliary intermediate ratio variables `b_{dk}`. -/
  b : Fin D → ℝ
  /-- Auxiliary desirable output ratio variables `c_{r₁k}`. -/
  cDes : Fin s₁ → ℝ
  /-- Auxiliary undesirable output ratio variables `c_{r₂k}`. -/
  cUndes : Fin s₂ → ℝ

/-- Repaired Stage 2 objective `p₂ + (1/(s₁+s₂))(∑ S⁺_D / y^D + ∑ S⁺_U / y^U)`. -/
noncomputable def stage2Obj {D s₁ s₂ n : ℕ} (yD : Matrix (Fin s₁) (Fin n) ℝ)
    (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) (s : Stage2Point D s₁ s₂ n) : ℝ :=
  s.p + ((∑ r₁ : Fin s₁, s.sDes r₁ / yD r₁ k) + (∑ r₂ : Fin s₂, s.sUndes r₂ / yU r₂ k)) /
    ((s₁ + s₂ : ℕ) : ℝ)

/-- Literal Stage 2 objective from `template.tex` (`mod2`, `05`, `07`) with `-` sign on `y^U`. -/
noncomputable def stage2ObjLiteral {D s₁ s₂ n : ℕ} (yD : Matrix (Fin s₁) (Fin n) ℝ)
    (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) (s : Stage2Point D s₁ s₂ n) : ℝ :=
  s.p + ((∑ r₁ : Fin s₁, s.sDes r₁ / yD r₁ k) - (∑ r₂ : Fin s₂, s.sUndes r₂ / yU r₂ k)) /
    ((s₁ + s₂ : ℕ) : ℝ)

lemma stage2Obj_def {D s₁ s₂ n : ℕ} (yD : Matrix (Fin s₁) (Fin n) ℝ)
    (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) (s : Stage2Point D s₁ s₂ n) :
    stage2Obj yD yU k s =
      s.p + ((∑ r₁ : Fin s₁, s.sDes r₁ / yD r₁ k) +
        (∑ r₂ : Fin s₂, s.sUndes r₂ / yU r₂ k)) / ((s₁ + s₂ : ℕ) : ℝ) := by
  rfl

lemma stage2ObjLiteral_def {D s₁ s₂ n : ℕ} (yD : Matrix (Fin s₁) (Fin n) ℝ)
    (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) (s : Stage2Point D s₁ s₂ n) :
    stage2ObjLiteral yD yU k s =
      s.p + ((∑ r₁ : Fin s₁, s.sDes r₁ / yD r₁ k) -
        (∑ r₂ : Fin s₂, s.sUndes r₂ / yU r₂ k)) / ((s₁ + s₂ : ℕ) : ℝ) := by
  rfl

/-- Repaired Stage 2 efficiency `θ_k^2 = 1 / F_k^2` for Model `mod2` / `05`. -/
noncomputable def stage2EffMod05 {D s₁ s₂ n : ℕ} (yD : Matrix (Fin s₁) (Fin n) ℝ)
    (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) (s : Stage2Point D s₁ s₂ n) : ℝ :=
  1 / stage2Obj yD yU k s

/-- Literal Stage 2 efficiency `1 / F_k^2` with `-` sign on undesirable outputs (`mod2`). -/
noncomputable def stage2EffMod05Literal {D s₁ s₂ n : ℕ} (yD : Matrix (Fin s₁) (Fin n) ℝ)
    (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) (s : Stage2Point D s₁ s₂ n) : ℝ :=
  1 / stage2ObjLiteral yD yU k s

lemma stage2EffMod05_def {D s₁ s₂ n : ℕ} (yD : Matrix (Fin s₁) (Fin n) ℝ)
    (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) (s : Stage2Point D s₁ s₂ n) :
    stage2EffMod05 yD yU k s = 1 / stage2Obj yD yU k s := by
  rfl

lemma stage2EffMod05Literal_def {D s₁ s₂ n : ℕ} (yD : Matrix (Fin s₁) (Fin n) ℝ)
    (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n) (s : Stage2Point D s₁ s₂ n) :
    stage2EffMod05Literal yD yU k s = 1 / stage2ObjLiteral yD yU k s := by
  rfl

/-- Stage 2 efficiency `Eff_k^2 = 1 / w_k^2`. -/
noncomputable def stage2Eff {D s₁ s₂ n : ℕ} (s : Stage2EpigraphPoint D s₁ s₂ n) : ℝ :=
  1 / s.w

/-- Overall two-stage series efficiency `Eff_k^O = Eff_k^1 * Eff_k^2`. -/
noncomputable def overallEff (e1 e2 : ℝ) : ℝ := e1 * e2

lemma stage2Eff_def {D s₁ s₂ n : ℕ} (s : Stage2EpigraphPoint D s₁ s₂ n) :
    stage2Eff s = 1 / s.w := by
  rfl

lemma overallEff_def (e1 e2 : ℝ) : overallEff e1 e2 = e1 * e2 := by
  rfl

/-- Feasibility for Stage 2 Model `mod2` / `05`. -/
def IsFeasibleMod05 {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n)
    (s : Stage2Point D s₁ s₂ n) : Prop :=
  s.p - (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ) = 1 ∧
  (∀ d : Fin D, s.p * z d k - (∑ j : Fin n, z d j * s.lam j) - s.sInt d = 0) ∧
  (∀ r₁ : Fin s₁, s.p * yD r₁ k - (∑ j : Fin n, yD r₁ j * s.lam j) + s.sDes r₁ = 0) ∧
  (∀ r₂ : Fin s₂, -(s.p * yU r₂ k) + (∑ j : Fin n, yU r₂ j * s.lam j) + s.sUndes r₂ = 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧
  0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) ∧
    (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂)

/-- Feasibility for Stage 2 inequality-relaxed Model `07` (with explicit `0 ≤ sInt` repair). -/
def IsFeasibleMod07 {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n)
    (w : ℝ) (s : Stage2Point D s₁ s₂ n) : Prop :=
  w - stage2Obj yD yU k s ≤ 0 ∧
  s.p - (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ) ≤ 1 ∧
  (∀ d : Fin D, 0 ≤ s.p * z d k - (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
  (∀ r₁ : Fin s₁, s.p * yD r₁ k - (∑ j : Fin n, yD r₁ j * s.lam j) + s.sDes r₁ ≤ 0) ∧
  (∀ r₂ : Fin s₂, -(s.p * yU r₂ k) + (∑ j : Fin n, yU r₂ j * s.lam j) + s.sUndes r₂ ≤ 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧
  0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) ∧
    (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂)

/-- Literal Model `07` feasibility (`-` objective sign and missing `0 ≤ sInt` bound). -/
def IsFeasibleMod07Literal {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n)
    (w : ℝ) (s : Stage2Point D s₁ s₂ n) : Prop :=
  w - stage2ObjLiteral yD yU k s ≤ 0 ∧
  s.p - (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ) ≤ 1 ∧
  (∀ d : Fin D, 0 ≤ s.p * z d k - (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
  (∀ r₁ : Fin s₁, s.p * yD r₁ k - (∑ j : Fin n, yD r₁ j * s.lam j) + s.sDes r₁ ≤ 0) ∧
  (∀ r₂ : Fin s₂, -(s.p * yU r₂ k) + (∑ j : Fin n, yU r₂ j * s.lam j) + s.sUndes r₂ ≤ 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧
  0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
    (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂)

/-- Repaired Stage 2 epigraph Model `09` (`+` sign on `cUndes` and `0 ≤ s.lam j`). -/
def IsFeasibleMod09 {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n)
    (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  s.w - s.p - ((∑ r₁ : Fin s₁, s.cDes r₁) + (∑ r₂ : Fin s₂, s.cUndes r₂)) /
    ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧
  s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 1 ∧
  (∀ d : Fin D, 0 ≤ s.p * z d k - (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
  (∀ r₁ : Fin s₁, s.p * yD r₁ k - (∑ j : Fin n, yD r₁ j * s.lam j) + s.sDes r₁ ≤ 0) ∧
  (∀ r₂ : Fin s₂, -(s.p * yU r₂ k) + (∑ j : Fin n, yU r₂ j * s.lam j) + s.sUndes r₂ ≤ 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧
  (∀ r₁ : Fin s₁, yD r₁ k * s.cDes r₁ - s.sDes r₁ ≤ 0) ∧
  (∀ r₂ : Fin s₂, yU r₂ k * s.cUndes r₂ - s.sUndes r₂ ≤ 0) ∧
  (∀ d : Fin D, z d k * s.b d - s.sInt d ≤ 0) ∧
  0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) ∧
    (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂)

/-- Literal Model `09` from `template.tex:583-590` (`-` sign on `cUndes` and `s.lam j = 0`). -/
def IsFeasibleMod09Literal {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n)
    (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  s.w - s.p - ((∑ r₁ : Fin s₁, s.cDes r₁) - (∑ r₂ : Fin s₂, s.cUndes r₂)) /
    ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧
  s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 1 ∧
  (∀ d : Fin D, 0 ≤ s.p * z d k - (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
  (∀ r₁ : Fin s₁, s.p * yD r₁ k - (∑ j : Fin n, yD r₁ j * s.lam j) + s.sDes r₁ ≤ 0) ∧
  (∀ r₂ : Fin s₂, -(s.p * yU r₂ k) + (∑ j : Fin n, yU r₂ j * s.lam j) + s.sUndes r₂ ≤ 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧
  (∀ r₁ : Fin s₁, yD r₁ k * s.cDes r₁ - s.sDes r₁ ≤ 0) ∧
  (∀ r₂ : Fin s₂, yU r₂ k * s.cUndes r₂ - s.sUndes r₂ ≤ 0) ∧
  (∀ d : Fin D, z d k * s.b d - s.sInt d ≤ 0) ∧
  0 < s.p ∧ (∀ j : Fin n, s.lam j = 0) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) ∧
    (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂)

/-- Optimality predicate for repaired Stage 2 Model `mod2` / `05`. -/
def IsOptimalMod05 {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n)
    (s : Stage2Point D s₁ s₂ n) : Prop :=
  IsFeasibleMod05 z yD yU k s ∧
    ∀ s', IsFeasibleMod05 z yD yU k s' → stage2Obj yD yU k s' ≤ stage2Obj yD yU k s

/-- Optimality predicate for literal Stage 2 Model `mod2` / `05` (`-` sign on `y^U`). -/
def IsOptimalMod05Literal {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n)
    (s : Stage2Point D s₁ s₂ n) : Prop :=
  IsFeasibleMod05 z yD yU k s ∧
    ∀ s', IsFeasibleMod05 z yD yU k s' → stage2ObjLiteral yD yU k s' ≤ stage2ObjLiteral yD yU k s

/-- Optimality predicate for repaired Stage 2 Model `07`. -/
def IsOptimalMod07 {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n)
    (w : ℝ) (s : Stage2Point D s₁ s₂ n) : Prop :=
  IsFeasibleMod07 z yD yU k w s ∧ ∀ w' s', IsFeasibleMod07 z yD yU k w' s' → w' ≤ w

/-- Optimality predicate for repaired Stage 2 Model `09`. -/
def IsOptimalMod09 {D s₁ s₂ n : ℕ} (z : Matrix (Fin D) (Fin n) ℝ)
    (yD : Matrix (Fin s₁) (Fin n) ℝ) (yU : Matrix (Fin s₂) (Fin n) ℝ) (k : Fin n)
    (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  IsFeasibleMod09 z yD yU k s ∧ ∀ s', IsFeasibleMod09 z yD yU k s' → s'.w ≤ s.w

@[simp, grind =] lemma isFeasibleMod05_iff {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {s : Stage2Point D s₁ s₂ n} :
    IsFeasibleMod05 z yD yU k s ↔
      s.p - (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ) = 1 ∧
      (∀ d : Fin D, s.p * z d k - (∑ j : Fin n, z d j * s.lam j) - s.sInt d = 0) ∧
      (∀ r₁ : Fin s₁, s.p * yD r₁ k - (∑ j : Fin n, yD r₁ j * s.lam j) + s.sDes r₁ = 0) ∧
      (∀ r₂ : Fin s₂, -(s.p * yU r₂ k) + (∑ j : Fin n, yU r₂ j * s.lam j) + s.sUndes r₂ = 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
      (∀ d : Fin D, 0 ≤ s.sInt d) ∧ (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧
      (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂) := by
  rfl

@[simp, grind =] lemma isFeasibleMod07_iff {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {w : ℝ} {s : Stage2Point D s₁ s₂ n} :
    IsFeasibleMod07 z yD yU k w s ↔
      w - stage2Obj yD yU k s ≤ 0 ∧
      s.p - (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ) ≤ 1 ∧
      (∀ d : Fin D, 0 ≤ s.p * z d k - (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
      (∀ r₁ : Fin s₁, s.p * yD r₁ k - (∑ j : Fin n, yD r₁ j * s.lam j) + s.sDes r₁ ≤ 0) ∧
      (∀ r₂ : Fin s₂, -(s.p * yU r₂ k) + (∑ j : Fin n, yU r₂ j * s.lam j) + s.sUndes r₂ ≤ 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
      (∀ d : Fin D, 0 ≤ s.sInt d) ∧ (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧
      (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂) := by
  rfl

@[simp, grind =] lemma isFeasibleMod07Literal_iff {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {w : ℝ} {s : Stage2Point D s₁ s₂ n} :
    IsFeasibleMod07Literal z yD yU k w s ↔
      w - stage2ObjLiteral yD yU k s ≤ 0 ∧
      s.p - (∑ d : Fin D, s.sInt d / z d k) / (D : ℝ) ≤ 1 ∧
      (∀ d : Fin D, 0 ≤ s.p * z d k - (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
      (∀ r₁ : Fin s₁, s.p * yD r₁ k - (∑ j : Fin n, yD r₁ j * s.lam j) + s.sDes r₁ ≤ 0) ∧
      (∀ r₂ : Fin s₂, -(s.p * yU r₂ k) + (∑ j : Fin n, yU r₂ j * s.lam j) + s.sUndes r₂ ≤ 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
      (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂) := by
  rfl

@[simp, grind =] lemma isFeasibleMod09_iff {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {s : Stage2EpigraphPoint D s₁ s₂ n} :
    IsFeasibleMod09 z yD yU k s ↔
      s.w - s.p - ((∑ r₁ : Fin s₁, s.cDes r₁) + (∑ r₂ : Fin s₂, s.cUndes r₂)) /
        ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧
      s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 1 ∧
      (∀ d : Fin D, 0 ≤ s.p * z d k - (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
      (∀ r₁ : Fin s₁, s.p * yD r₁ k - (∑ j : Fin n, yD r₁ j * s.lam j) + s.sDes r₁ ≤ 0) ∧
      (∀ r₂ : Fin s₂, -(s.p * yU r₂ k) + (∑ j : Fin n, yU r₂ j * s.lam j) + s.sUndes r₂ ≤ 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧
      (∀ r₁ : Fin s₁, yD r₁ k * s.cDes r₁ - s.sDes r₁ ≤ 0) ∧
      (∀ r₂ : Fin s₂, yU r₂ k * s.cUndes r₂ - s.sUndes r₂ ≤ 0) ∧
      (∀ d : Fin D, z d k * s.b d - s.sInt d ≤ 0) ∧
      0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) ∧
      (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂) := by
  rfl

@[simp, grind =] lemma isFeasibleMod09Literal_iff {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {s : Stage2EpigraphPoint D s₁ s₂ n} :
    IsFeasibleMod09Literal z yD yU k s ↔
      s.w - s.p - ((∑ r₁ : Fin s₁, s.cDes r₁) - (∑ r₂ : Fin s₂, s.cUndes r₂)) /
        ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧
      s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 1 ∧
      (∀ d : Fin D, 0 ≤ s.p * z d k - (∑ j : Fin n, z d j * s.lam j) - s.sInt d) ∧
      (∀ r₁ : Fin s₁, s.p * yD r₁ k - (∑ j : Fin n, yD r₁ j * s.lam j) + s.sDes r₁ ≤ 0) ∧
      (∀ r₂ : Fin s₂, -(s.p * yU r₂ k) + (∑ j : Fin n, yU r₂ j * s.lam j) + s.sUndes r₂ ≤ 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧
      (∀ r₁ : Fin s₁, yD r₁ k * s.cDes r₁ - s.sDes r₁ ≤ 0) ∧
      (∀ r₂ : Fin s₂, yU r₂ k * s.cUndes r₂ - s.sUndes r₂ ≤ 0) ∧
      (∀ d : Fin D, z d k * s.b d - s.sInt d ≤ 0) ∧
      0 < s.p ∧ (∀ j : Fin n, s.lam j = 0) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) ∧
      (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂) := by
  rfl

lemma isOptimalMod05_iff {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {s : Stage2Point D s₁ s₂ n} :
    IsOptimalMod05 z yD yU k s ↔
      IsFeasibleMod05 z yD yU k s ∧
        ∀ s', IsFeasibleMod05 z yD yU k s' → stage2Obj yD yU k s' ≤ stage2Obj yD yU k s :=
  Iff.rfl

lemma isOptimalMod05Literal_iff {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {s : Stage2Point D s₁ s₂ n} :
    IsOptimalMod05Literal z yD yU k s ↔
      IsFeasibleMod05 z yD yU k s ∧
        ∀ s', IsFeasibleMod05 z yD yU k s' →
          stage2ObjLiteral yD yU k s' ≤ stage2ObjLiteral yD yU k s :=
  Iff.rfl

lemma isOptimalMod07_iff {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {w : ℝ} {s : Stage2Point D s₁ s₂ n} :
    IsOptimalMod07 z yD yU k w s ↔
      IsFeasibleMod07 z yD yU k w s ∧ ∀ w' s', IsFeasibleMod07 z yD yU k w' s' → w' ≤ w :=
  Iff.rfl

lemma isOptimalMod09_iff {D s₁ s₂ n : ℕ} {z : Matrix (Fin D) (Fin n) ℝ}
    {yD : Matrix (Fin s₁) (Fin n) ℝ} {yU : Matrix (Fin s₂) (Fin n) ℝ} {k : Fin n}
    {s : Stage2EpigraphPoint D s₁ s₂ n} :
    IsOptimalMod09 z yD yU k s ↔
      IsFeasibleMod09 z yD yU k s ∧ ∀ s', IsFeasibleMod09 z yD yU k s' → s'.w ≤ s.w :=
  Iff.rfl

end Stage2Defs

/-! ### 5. Robust Two-Stage SBM Models (`mod1.13` and Robust Stage 2) -/

section RobustStageDefs

/-- Robust Stage 1 feasibility (`mod1.13`) under constraint-wise perturbation sets `U_x i` and
`U_z d` for affine data `x⁰ + xDev ⬝ᵥ ζ` and `z⁰ + zDev ⬝ᵥ ζ`. -/
def IsFeasibleMod113 {m D n L : ℕ}
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (U_x : Fin m → Set (Fin L → ℝ)) (U_z : Fin D → Set (Fin L → ℝ))
    (k : Fin n) (s : Stage1EpigraphPoint m D n) : Prop :=
  s.w - s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 0 ∧
  s.p - (∑ i : Fin m, s.a i) / (m : ℝ) ≤ 1 ∧
  (∀ i : Fin m, ∀ ζ ∈ U_x i,
    -(s.p * (x₀ i k + xDev i k ⬝ᵥ ζ) -
      (∑ j : Fin n, (x₀ i j + xDev i j ⬝ᵥ ζ) * s.lam j) - s.sMinus i) ≤ 0) ∧
  (∀ d : Fin D, ∀ ζ ∈ U_z d,
    s.p * (z₀ d k + zDev d k ⬝ᵥ ζ) -
      (∑ j : Fin n, (z₀ d j + zDev d j ⬝ᵥ ζ) * s.lam j) + s.sInt d ≤ 0) ∧
  (∀ d : Fin D, ∀ ζ ∈ U_z d, (z₀ d k + zDev d k ⬝ᵥ ζ) * s.b d - s.sInt d ≤ 0) ∧
  (∀ i : Fin m, ∀ ζ ∈ U_x i, (x₀ i k + xDev i k ⬝ᵥ ζ) * s.a i - s.sMinus i ≤ 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧
  0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ i : Fin m, 0 ≤ s.sMinus i) ∧
    (∀ d : Fin D, 0 ≤ s.sInt d)

/-- Optimality for robust Stage 1 Model `mod1.13`. -/
def IsOptimalMod113 {m D n L : ℕ}
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (U_x : Fin m → Set (Fin L → ℝ)) (U_z : Fin D → Set (Fin L → ℝ))
    (k : Fin n) (s : Stage1EpigraphPoint m D n) : Prop :=
  IsFeasibleMod113 x₀ xDev z₀ zDev U_x U_z k s ∧
    ∀ s', IsFeasibleMod113 x₀ xDev z₀ zDev U_x U_z k s' → s'.w ≤ s.w

/-- Repaired robust Stage 2 feasibility under constraint-wise sets `U_z`, `U_D`, `U_U`. -/
def IsFeasibleRobustStage2 {D s₁ s₂ n L : ℕ}
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (U_z : Fin D → Set (Fin L → ℝ)) (U_D : Fin s₁ → Set (Fin L → ℝ))
    (U_U : Fin s₂ → Set (Fin L → ℝ))
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  s.w - s.p - ((∑ r₁ : Fin s₁, s.cDes r₁) + (∑ r₂ : Fin s₂, s.cUndes r₂)) /
    ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧
  s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 1 ∧
  (∀ d : Fin D, ∀ ζ ∈ U_z d,
    -(s.p * (z₀ d k + zDev d k ⬝ᵥ ζ)) +
      (∑ j : Fin n, (z₀ d j + zDev d j ⬝ᵥ ζ) * s.lam j) + s.sInt d ≤ 0) ∧
  (∀ r₁ : Fin s₁, ∀ ζ ∈ U_D r₁,
    s.p * (yD₀ r₁ k + yDDev r₁ k ⬝ᵥ ζ) -
      (∑ j : Fin n, (yD₀ r₁ j + yDDev r₁ j ⬝ᵥ ζ) * s.lam j) + s.sDes r₁ ≤ 0) ∧
  (∀ r₂ : Fin s₂, ∀ ζ ∈ U_U r₂,
    -(s.p * (yU₀ r₂ k + yUDev r₂ k ⬝ᵥ ζ)) +
      (∑ j : Fin n, (yU₀ r₂ j + yUDev r₂ j ⬝ᵥ ζ) * s.lam j) + s.sUndes r₂ ≤ 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧
  (∀ r₁ : Fin s₁, ∀ ζ ∈ U_D r₁, (yD₀ r₁ k + yDDev r₁ k ⬝ᵥ ζ) * s.cDes r₁ - s.sDes r₁ ≤ 0) ∧
  (∀ r₂ : Fin s₂, ∀ ζ ∈ U_U r₂, (yU₀ r₂ k + yUDev r₂ k ⬝ᵥ ζ) * s.cUndes r₂ - s.sUndes r₂ ≤ 0) ∧
  (∀ d : Fin D, ∀ ζ ∈ U_z d, (z₀ d k + zDev d k ⬝ᵥ ζ) * s.b d - s.sInt d ≤ 0) ∧
  0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) ∧
    (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂)

/-- Optimality for repaired robust Stage 2 model. -/
def IsOptimalRobustStage2 {D s₁ s₂ n L : ℕ}
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (U_z : Fin D → Set (Fin L → ℝ)) (U_D : Fin s₁ → Set (Fin L → ℝ))
    (U_U : Fin s₂ → Set (Fin L → ℝ))
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  IsFeasibleRobustStage2 z₀ zDev yD₀ yDDev yU₀ yUDev U_z U_D U_U k s ∧
    ∀ s', IsFeasibleRobustStage2 z₀ zDev yD₀ yDDev yU₀ yUDev U_z U_D U_U k s' → s'.w ≤ s.w

@[simp, grind =] lemma isFeasibleMod113_iff {m D n L : ℕ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {U_x : Fin m → Set (Fin L → ℝ)} {U_z : Fin D → Set (Fin L → ℝ)}
    {k : Fin n} {s : Stage1EpigraphPoint m D n} :
    IsFeasibleMod113 x₀ xDev z₀ zDev U_x U_z k s ↔
      s.w - s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 0 ∧
      s.p - (∑ i : Fin m, s.a i) / (m : ℝ) ≤ 1 ∧
      (∀ i : Fin m, ∀ ζ ∈ U_x i,
        -(s.p * (x₀ i k + xDev i k ⬝ᵥ ζ) -
          (∑ j : Fin n, (x₀ i j + xDev i j ⬝ᵥ ζ) * s.lam j) - s.sMinus i) ≤ 0) ∧
      (∀ d : Fin D, ∀ ζ ∈ U_z d,
        s.p * (z₀ d k + zDev d k ⬝ᵥ ζ) -
          (∑ j : Fin n, (z₀ d j + zDev d j ⬝ᵥ ζ) * s.lam j) + s.sInt d ≤ 0) ∧
      (∀ d : Fin D, ∀ ζ ∈ U_z d, (z₀ d k + zDev d k ⬝ᵥ ζ) * s.b d - s.sInt d ≤ 0) ∧
      (∀ i : Fin m, ∀ ζ ∈ U_x i, (x₀ i k + xDev i k ⬝ᵥ ζ) * s.a i - s.sMinus i ≤ 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
      (∀ i : Fin m, 0 ≤ s.sMinus i) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) := by
  rfl

@[simp, grind =] lemma isFeasibleRobustStage2_iff {D s₁ s₂ n L : ℕ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {U_z : Fin D → Set (Fin L → ℝ)} {U_D : Fin s₁ → Set (Fin L → ℝ)}
    {U_U : Fin s₂ → Set (Fin L → ℝ)} {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n} :
    IsFeasibleRobustStage2 z₀ zDev yD₀ yDDev yU₀ yUDev U_z U_D U_U k s ↔
      s.w - s.p - ((∑ r₁ : Fin s₁, s.cDes r₁) + (∑ r₂ : Fin s₂, s.cUndes r₂)) /
        ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧
      s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 1 ∧
      (∀ d : Fin D, ∀ ζ ∈ U_z d,
        -(s.p * (z₀ d k + zDev d k ⬝ᵥ ζ)) +
          (∑ j : Fin n, (z₀ d j + zDev d j ⬝ᵥ ζ) * s.lam j) + s.sInt d ≤ 0) ∧
      (∀ r₁ : Fin s₁, ∀ ζ ∈ U_D r₁,
        s.p * (yD₀ r₁ k + yDDev r₁ k ⬝ᵥ ζ) -
          (∑ j : Fin n, (yD₀ r₁ j + yDDev r₁ j ⬝ᵥ ζ) * s.lam j) + s.sDes r₁ ≤ 0) ∧
      (∀ r₂ : Fin s₂, ∀ ζ ∈ U_U r₂,
        -(s.p * (yU₀ r₂ k + yUDev r₂ k ⬝ᵥ ζ)) +
          (∑ j : Fin n, (yU₀ r₂ j + yUDev r₂ j ⬝ᵥ ζ) * s.lam j) + s.sUndes r₂ ≤ 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧
      (∀ r₁ : Fin s₁, ∀ ζ ∈ U_D r₁, (yD₀ r₁ k + yDDev r₁ k ⬝ᵥ ζ) * s.cDes r₁ - s.sDes r₁ ≤ 0) ∧
      (∀ r₂ : Fin s₂, ∀ ζ ∈ U_U r₂,
        (yU₀ r₂ k + yUDev r₂ k ⬝ᵥ ζ) * s.cUndes r₂ - s.sUndes r₂ ≤ 0) ∧
      (∀ d : Fin D, ∀ ζ ∈ U_z d, (z₀ d k + zDev d k ⬝ᵥ ζ) * s.b d - s.sInt d ≤ 0) ∧
      0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) ∧
      (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂) := by
  rfl

lemma isOptimalMod113_iff {m D n L : ℕ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {U_x : Fin m → Set (Fin L → ℝ)} {U_z : Fin D → Set (Fin L → ℝ)}
    {k : Fin n} {s : Stage1EpigraphPoint m D n} :
    IsOptimalMod113 x₀ xDev z₀ zDev U_x U_z k s ↔
      IsFeasibleMod113 x₀ xDev z₀ zDev U_x U_z k s ∧
        ∀ s', IsFeasibleMod113 x₀ xDev z₀ zDev U_x U_z k s' → s'.w ≤ s.w :=
  Iff.rfl

lemma isOptimalRobustStage2_iff {D s₁ s₂ n L : ℕ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {U_z : Fin D → Set (Fin L → ℝ)} {U_D : Fin s₁ → Set (Fin L → ℝ)}
    {U_U : Fin s₂ → Set (Fin L → ℝ)} {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n} :
    IsOptimalRobustStage2 z₀ zDev yD₀ yDDev yU₀ yUDev U_z U_D U_U k s ↔
      IsFeasibleRobustStage2 z₀ zDev yD₀ yDDev yU₀ yUDev U_z U_D U_U k s ∧
        ∀ s', IsFeasibleRobustStage2 z₀ zDev yD₀ yDDev yU₀ yUDev U_z U_D U_U k s' → s'.w ≤ s.w :=
  Iff.rfl

end RobustStageDefs

end Papers.arxiv_2110_11042

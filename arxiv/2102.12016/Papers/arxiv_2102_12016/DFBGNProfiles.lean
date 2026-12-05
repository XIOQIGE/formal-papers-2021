module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.LogProfile
public import PaperLib.Optimization.MonotoneEquation.DiscreteRate

import Mathlib.Data.Nat.Cast.WithTop

/-!
# DFBGN Numerical Evaluation Metrics and Solver Profiles (`arXiv:2102.12016`, Section 5.1)

Formalization of Section 5.1 (`sec_numerics_framework`, lines 1565–1587) of Coralia Cartis and
Lindon Roberts, *Scalable Subspace Methods for Derivative-Free Nonlinear Least-Squares
Optimization* (`dfbgn.tex`, `arXiv:2102.12016`), built on
`Mathlib` and `PaperLib` carriers in `namespace Papers.arxiv_2102_12016`.

## Main declarations

- **Normalized objective and evaluation threshold counts**:
  - `Papers.arxiv_2102_12016.normalizedObjective`,
    `Papers.arxiv_2102_12016.normalizedObjective_nonneg`,
    `Papers.arxiv_2102_12016.normalizedObjective_le_one`,
    `Papers.arxiv_2102_12016.normalizedObjective_mem_Icc`,
    `Papers.arxiv_2102_12016.le_add_mul_sub_iff_normalizedObjective_le`,
    `Papers.arxiv_2102_12016.evalThresholdCount`,
    `Papers.arxiv_2102_12016.one_le_of_evalThresholdCount_eq_coe`,
    `Papers.arxiv_2102_12016.le_budget_of_evalThresholdCount_eq_coe`,
    `Papers.arxiv_2102_12016.evalThresholdCount_eq_coe_iff`,
    `Papers.arxiv_2102_12016.evalThresholdCount_antitone_tau`,
    `Papers.arxiv_2102_12016.evalThresholdCount_antitone_budget`.
- **DFBGN solve predicate, evaluation cost, data profiles, and performance profiles**:
  - `Papers.arxiv_2102_12016.dfbgnSolves`,
    `Papers.arxiv_2102_12016.dfbgnEvalCost`,
    `Papers.arxiv_2102_12016.one_le_dfbgnEvalCost_of_solves`,
    `Papers.arxiv_2102_12016.dfbgnEvalCost_pos_of_solves`,
    `Papers.arxiv_2102_12016.dfbgnEvalCost_le_budget_of_solves`,
    `Papers.arxiv_2102_12016.dfbgnEvalCost_antitone_tau`,
    `Papers.arxiv_2102_12016.dfbgnDataProfile`,
    `Papers.arxiv_2102_12016.dfbgnDataProfile_nonneg`,
    `Papers.arxiv_2102_12016.dfbgnDataProfile_le_one`,
    `Papers.arxiv_2102_12016.dfbgnDataProfile_mem_Icc`,
    `Papers.arxiv_2102_12016.dfbgnDataProfile_mono`,
    `Papers.arxiv_2102_12016.dfbgnDataProfile_eq_zero_of_lt_zero`,
    `Papers.arxiv_2102_12016.dfbgnDataProfile_mono_tau`,
    `Papers.arxiv_2102_12016.dfbgnDataProfile_eq_successRate_of_budget`,
    `Papers.arxiv_2102_12016.dfbgnPerfProfile`,
    `Papers.arxiv_2102_12016.dfbgnPerfProfile_nonneg`,
    `Papers.arxiv_2102_12016.dfbgnPerfProfile_le_one`,
    `Papers.arxiv_2102_12016.dfbgnPerfProfile_mem_Icc`,
    `Papers.arxiv_2102_12016.dfbgnPerfProfile_mono`,
    `Papers.arxiv_2102_12016.dfbgnPerfProfile_one_eq`,
    `Papers.arxiv_2102_12016.dfbgnPerfProfile_eq_zero_of_lt_one`,
    `Papers.arxiv_2102_12016.dfbgnPerfProfile_eq_one_of_forall`.
- **Non-vacuity witness**:
  - `Papers.arxiv_2102_12016.dfbgnProfiles_fin2_witness`.

## Source correspondence

- Section 5.1 (``, lines 1565–1587):
  - `\eqref{eq_thresh_measure}`: `evalThresholdCount`, `dfbgnSolves`, `dfbgnEvalCost`.
  - Data and performance profiles (lines 1576–1582): `dfbgnDataProfile`, `dfbgnPerfProfile`.
  - Normalized objective value (lines 1584–1586): `normalizedObjective`,
    `le_add_mul_sub_iff_normalizedObjective_le`.
  - Non-vacuity witness: `dfbgnProfiles_fin2_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12016

/-! ### 1. Numerical evaluation metrics, performance profiles, and data profiles -/

section NumericalMetrics

/-- Normalized objective value `(f x - fStar) / (f x₀ - fStar)` (Section 5.1, line 1585). -/
noncomputable def normalizedObjective {X : Type*} (f : X → ℝ) (fStar : ℝ) (x₀ x : X) : ℝ :=
  (f x - fStar) / (f x₀ - fStar)

theorem normalizedObjective_def {X : Type*} (f : X → ℝ) (fStar : ℝ) (x₀ x : X) :
    normalizedObjective f fStar x₀ x = (f x - fStar) / (f x₀ - fStar) := rfl

@[simp, grind =] theorem normalizedObjective_self {X : Type*} {f : X → ℝ} {fStar : ℝ}
    {x₀ : X} (hne : f x₀ ≠ fStar) : normalizedObjective f fStar x₀ x₀ = 1 := by
  rw [normalizedObjective_def, div_self (sub_ne_zero.mpr hne)]

/-- Nonnegativity of `normalizedObjective` when `fStar ≤ f x` and `fStar < f x₀`. -/
theorem normalizedObjective_nonneg {X : Type*} {f : X → ℝ} {fStar : ℝ} {x₀ x : X}
    (hmin : fStar ≤ f x) (hgap : fStar < f x₀) : 0 ≤ normalizedObjective f fStar x₀ x :=
  div_nonneg (sub_nonneg.mpr hmin) (sub_pos.mpr hgap).le

/-- Upper bound `normalizedObjective ≤ 1` when `f x ≤ f x₀` and `fStar < f x₀`. -/
theorem normalizedObjective_le_one {X : Type*} {f : X → ℝ} {fStar : ℝ} {x₀ x : X}
    (hmono : f x ≤ f x₀) (hgap : fStar < f x₀) : normalizedObjective f fStar x₀ x ≤ 1 :=
  (div_le_one (sub_pos.mpr hgap)).mpr (sub_le_sub_right hmono fStar)

/-- Normalization into `[0, 1]` when `fStar ≤ f x ≤ f x₀` and `fStar < f x₀`. -/
theorem normalizedObjective_mem_Icc {X : Type*} {f : X → ℝ} {fStar : ℝ} {x₀ x : X}
    (hmin : fStar ≤ f x) (hmono : f x ≤ f x₀) (hgap : fStar < f x₀) :
    normalizedObjective f fStar x₀ x ∈ Set.Icc 0 1 :=
  ⟨normalizedObjective_nonneg hmin hgap, normalizedObjective_le_one hmono hgap⟩

/-- Equivalence with the threshold condition in `\eqref{eq_thresh_measure}` (lines 1572, 1585–1586):
`f x ≤ fStar + τ * (f x₀ - fStar) ↔ normalizedObjective f fStar x₀ x ≤ τ` when `fStar < f x₀`. -/
theorem le_add_mul_sub_iff_normalizedObjective_le {X : Type*} {f : X → ℝ} {fStar : ℝ}
    {x₀ x : X} (hgap : fStar < f x₀) (τ : ℝ) :
    f x ≤ fStar + τ * (f x₀ - fStar) ↔ normalizedObjective f fStar x₀ x ≤ τ := by
  rw [normalizedObjective_def, div_le_iff₀ (sub_pos.mpr hgap)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Evaluation threshold count `N(S, P, τ)` (`\eqref{eq_thresh_measure}`, lines 1569–1575): the
minimum number of evaluations `k + 1` (with `k < budget`) needed for `vals k` to reach
`fStar + τ * (f₀ - fStar)`, or `⊤` if never achieved within `budget`. -/
noncomputable def evalThresholdCount (vals : ℕ → ℝ) (budget : ℕ)
    (f₀ fStar τ : ℝ) : WithTop ℕ := by
  classical
  exact if h : ∃ k < budget, vals k ≤ fStar + τ * (f₀ - fStar) then
    ((Nat.find h + 1 : ℕ) : WithTop ℕ)
  else ⊤

theorem evalThresholdCount_def (vals : ℕ → ℝ) (budget : ℕ) (f₀ fStar τ : ℝ)
    [Decidable (∃ k < budget, vals k ≤ fStar + τ * (f₀ - fStar))] :
    evalThresholdCount vals budget f₀ fStar τ =
      if h : ∃ k < budget, vals k ≤ fStar + τ * (f₀ - fStar) then
        ((Nat.find h + 1 : ℕ) : WithTop ℕ)
      else ⊤ := by
  classical
  by_cases h : ∃ k < budget, vals k ≤ fStar + τ * (f₀ - fStar) <;>
    simp [evalThresholdCount, h]

@[grind =] theorem evalThresholdCount_ne_top_iff (vals : ℕ → ℝ) (budget : ℕ)
    (f₀ fStar τ : ℝ) :
    evalThresholdCount vals budget f₀ fStar τ ≠ ⊤ ↔
      ∃ k < budget, vals k ≤ fStar + τ * (f₀ - fStar) := by
  classical rw [evalThresholdCount_def]; split_ifs with h <;> simp [h]

@[simp, grind =] theorem evalThresholdCount_eq_top_iff (vals : ℕ → ℝ) (budget : ℕ)
    (f₀ fStar τ : ℝ) :
    evalThresholdCount vals budget f₀ fStar τ = ⊤ ↔
      ∀ k < budget, fStar + τ * (f₀ - fStar) < vals k := by
  rw [← not_iff_not, ← ne_eq, evalThresholdCount_ne_top_iff]; push Not; rfl

@[simp, grind =] theorem evalThresholdCount_zero (vals : ℕ → ℝ) (f₀ fStar τ : ℝ) :
    evalThresholdCount vals 0 f₀ fStar τ = ⊤ := by simp

/-- Any finite `evalThresholdCount` is at least `1`. -/
theorem one_le_of_evalThresholdCount_eq_coe {vals : ℕ → ℝ} {budget : ℕ}
    {f₀ fStar τ : ℝ} {m : ℕ}
    (hm : evalThresholdCount vals budget f₀ fStar τ = (m : WithTop ℕ)) : 1 ≤ m := by
  classical
  rw [evalThresholdCount_def] at hm
  split_ifs at hm with h
  · have hEq : Nat.find h + 1 = m := Nat.cast_inj.mp hm; omega
  · simp at hm

/-- Any finite `evalThresholdCount` does not exceed `budget`. -/
theorem le_budget_of_evalThresholdCount_eq_coe {vals : ℕ → ℝ} {budget : ℕ}
    {f₀ fStar τ : ℝ} {m : ℕ}
    (hm : evalThresholdCount vals budget f₀ fStar τ = (m : WithTop ℕ)) : m ≤ budget := by
  classical
  rw [evalThresholdCount_def] at hm
  split_ifs at hm with h
  · have hEq : Nat.find h + 1 = m := Nat.cast_inj.mp hm
    have hlt : Nat.find h < budget := (Nat.find_spec h).1
    omega
  · simp at hm

/-- Exact hitting-time characterization when `evalThresholdCount vals budget f₀ fStar τ = m`. -/
theorem evalThresholdCount_eq_coe_iff {vals : ℕ → ℝ} {budget : ℕ} {f₀ fStar τ : ℝ} {m : ℕ} :
    evalThresholdCount vals budget f₀ fStar τ = (m : WithTop ℕ) ↔
      ∃ k, m = k + 1 ∧ k < budget ∧ vals k ≤ fStar + τ * (f₀ - fStar) ∧
        ∀ j < k, fStar + τ * (f₀ - fStar) < vals j := by
  classical
  rw [evalThresholdCount_def]
  split_ifs with h
  · rw [Nat.cast_inj]
    refine ⟨fun hm ↦ ⟨Nat.find h, hm.symm, (Nat.find_spec h).1, (Nat.find_spec h).2,
      fun j hj ↦ ?_⟩, ?_⟩
    · by_contra hle; push Not at hle
      exact Nat.find_min h hj ⟨lt_trans hj (Nat.find_spec h).1, hle⟩
    · rintro ⟨k, rfl, hk_lt, hk_le, hmin⟩
      have hfind_le : Nat.find h ≤ k := Nat.find_min' h ⟨hk_lt, hk_le⟩
      have hk_le_find : k ≤ Nat.find h := by
        by_contra hlt; push Not at hlt
        exact not_le_of_gt (hmin (Nat.find h) hlt) (Nat.find_spec h).2
      omega
  · exact ⟨fun htop ↦ by simp at htop, fun ⟨k, _, hk_lt, hk_le, _⟩ ↦ absurd ⟨k, hk_lt, hk_le⟩ h⟩

/-- Antitonicity of `evalThresholdCount` in the accuracy tolerance `τ` when `fStar ≤ f₀`. -/
theorem evalThresholdCount_antitone_tau (vals : ℕ → ℝ) (budget : ℕ)
    {f₀ fStar τ₁ τ₂ : ℝ} (hgap : fStar ≤ f₀) (hτ : τ₁ ≤ τ₂) :
    evalThresholdCount vals budget f₀ fStar τ₂ ≤ evalThresholdCount vals budget f₀ fStar τ₁ := by
  classical
  have hthresh : fStar + τ₁ * (f₀ - fStar) ≤ fStar + τ₂ * (f₀ - fStar) := by
    have hdiff : 0 ≤ f₀ - fStar := sub_nonneg.mpr hgap; nlinarith
  rw [evalThresholdCount_def, evalThresholdCount_def]
  by_cases h₁ : ∃ k < budget, vals k ≤ fStar + τ₁ * (f₀ - fStar)
  · have h₂ : ∃ k < budget, vals k ≤ fStar + τ₂ * (f₀ - fStar) :=
      ⟨(Nat.find_spec h₁).1 |> fun hk ↦ Nat.find h₁, (Nat.find_spec h₁).1,
        le_trans (Nat.find_spec h₁).2 hthresh⟩
    simp only [h₁, h₂, ↓reduceDIte, Nat.cast_le]
    exact Nat.add_le_add_right
      (Nat.find_min' h₂ ⟨(Nat.find_spec h₁).1, le_trans (Nat.find_spec h₁).2 hthresh⟩) 1
  · simp only [h₁, ↓reduceDIte]
    split_ifs <;> exact le_top

/-- Antitonicity of `evalThresholdCount` in the evaluation budget. -/
theorem evalThresholdCount_antitone_budget (vals : ℕ → ℝ) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂)
    (f₀ fStar τ : ℝ) :
    evalThresholdCount vals b₂ f₀ fStar τ ≤ evalThresholdCount vals b₁ f₀ fStar τ := by
  classical
  rw [evalThresholdCount_def, evalThresholdCount_def]
  by_cases h₁ : ∃ k < b₁, vals k ≤ fStar + τ * (f₀ - fStar)
  · have h₂ : ∃ k < b₂, vals k ≤ fStar + τ * (f₀ - fStar) :=
      ⟨Nat.find h₁, lt_of_lt_of_le (Nat.find_spec h₁).1 hb, (Nat.find_spec h₁).2⟩
    simp only [h₁, h₂, ↓reduceDIte, Nat.cast_le]
    exact Nat.add_le_add_right
      (Nat.find_min' h₂ ⟨lt_of_lt_of_le (Nat.find_spec h₁).1 hb, (Nat.find_spec h₁).2⟩) 1
  · simp only [h₁, ↓reduceDIte]
    split_ifs <;> exact le_top

section Profiles

variable {σ ι : Type*} (S : Finset σ) (P : Finset ι)
  (vals : σ → ι → ℕ → ℝ) (budget : ι → ℕ) (f₀ fStar : ι → ℝ) (dim : ι → ℕ)

/-- Solve predicate for `\eqref{eq_thresh_measure}`: solver `s` reaches tolerance `τ` on problem
`p` within `budget p` evaluations. -/
def dfbgnSolves (τ : ℝ) (s : σ) (p : ι) : Prop :=
  evalThresholdCount (vals s p) (budget p) (f₀ p) (fStar p) τ ≠ ⊤

theorem dfbgnSolves_def (τ : ℝ) (s : σ) (p : ι) :
    dfbgnSolves vals budget f₀ fStar τ s p ↔
      evalThresholdCount (vals s p) (budget p) (f₀ p) (fStar p) τ ≠ ⊤ := Iff.rfl

@[simp, grind =] theorem dfbgnSolves_iff (τ : ℝ) (s : σ) (p : ι) :
    dfbgnSolves vals budget f₀ fStar τ s p ↔
      ∃ k < budget p, vals s p k ≤ fStar p + τ * (f₀ p - fStar p) :=
  evalThresholdCount_ne_top_iff _ _ _ _ _

/-- Real-valued threshold evaluation cost `N(s, p, τ)` (`0` when unsolved). -/
noncomputable def dfbgnEvalCost (τ : ℝ) (s : σ) (p : ι) : ℝ :=
  (((evalThresholdCount (vals s p) (budget p) (f₀ p) (fStar p) τ).untopD (0 : ℕ) : ℕ) : ℝ)

theorem dfbgnEvalCost_def (τ : ℝ) (s : σ) (p : ι) :
    dfbgnEvalCost vals budget f₀ fStar τ s p =
      (((evalThresholdCount (vals s p) (budget p) (f₀ p) (fStar p) τ).untopD (0 : ℕ) : ℕ) :
        ℝ) := rfl

/-- On any solved problem, `1 ≤ dfbgnEvalCost`. -/
theorem one_le_dfbgnEvalCost_of_solves {τ : ℝ} {s : σ} {p : ι}
    (hsol : dfbgnSolves vals budget f₀ fStar τ s p) :
    1 ≤ dfbgnEvalCost vals budget f₀ fStar τ s p := by
  rw [dfbgnSolves_def] at hsol
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hsol
  have h1 : 1 ≤ m := one_le_of_evalThresholdCount_eq_coe hm.symm
  rw [dfbgnEvalCost_def, ← hm, WithTop.untopD_coe]
  exact_mod_cast h1

/-- On any solved problem, `0 < dfbgnEvalCost`. -/
theorem dfbgnEvalCost_pos_of_solves {τ : ℝ} {s : σ} {p : ι}
    (hsol : dfbgnSolves vals budget f₀ fStar τ s p) :
    0 < dfbgnEvalCost vals budget f₀ fStar τ s p :=
  lt_of_lt_of_le zero_lt_one (one_le_dfbgnEvalCost_of_solves vals budget f₀ fStar hsol)

/-- On any solved problem, `dfbgnEvalCost ≤ budget p`. -/
theorem dfbgnEvalCost_le_budget_of_solves {τ : ℝ} {s : σ} {p : ι}
    (hsol : dfbgnSolves vals budget f₀ fStar τ s p) :
    dfbgnEvalCost vals budget f₀ fStar τ s p ≤ (budget p : ℝ) := by
  rw [dfbgnSolves_def] at hsol
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hsol
  have hb : m ≤ budget p := le_budget_of_evalThresholdCount_eq_coe hm.symm
  rw [dfbgnEvalCost_def, ← hm, WithTop.untopD_coe]
  exact_mod_cast hb

/-- When `fStar p ≤ f₀ p` and `τ₁ ≤ τ₂`, `dfbgnEvalCost` is antitone in `τ` on solved runs. -/
theorem dfbgnEvalCost_antitone_tau {τ₁ τ₂ : ℝ} {s : σ} {p : ι}
    (hgap : fStar p ≤ f₀ p) (hτ : τ₁ ≤ τ₂)
    (hsol : dfbgnSolves vals budget f₀ fStar τ₁ s p) :
    dfbgnEvalCost vals budget f₀ fStar τ₂ s p ≤ dfbgnEvalCost vals budget f₀ fStar τ₁ s p := by
  have hle := evalThresholdCount_antitone_tau (vals s p) (budget p) hgap hτ
  rw [dfbgnSolves_def] at hsol
  obtain ⟨m₁, hm₁⟩ := WithTop.ne_top_iff_exists.mp hsol
  rw [← hm₁] at hle
  obtain ⟨m₂, hm₂⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  rw [← hm₂, WithTop.coe_le_coe] at hle
  rw [dfbgnEvalCost_def, dfbgnEvalCost_def, ← hm₁, ← hm₂, WithTop.untopD_coe, WithTop.untopD_coe]
  exact_mod_cast hle

/-- DFBGN data profile `d_{s, τ}(α)` (Section 5.1, line 1577), bridged directly to
`Optimization.dataProfile`. -/
noncomputable def dfbgnDataProfile (τ : ℝ) (s : σ) (α : ℝ) : ℝ :=
  Optimization.dataProfile P (dfbgnSolves vals budget f₀ fStar τ)
    (dfbgnEvalCost vals budget f₀ fStar τ) dim s α

theorem dfbgnDataProfile_def (τ : ℝ) (s : σ) (α : ℝ) :
    dfbgnDataProfile P vals budget f₀ fStar dim τ s α =
      Optimization.dataProfile P (dfbgnSolves vals budget f₀ fStar τ)
        (dfbgnEvalCost vals budget f₀ fStar τ) dim s α := rfl

/-- Nonnegativity of `dfbgnDataProfile`. -/
theorem dfbgnDataProfile_nonneg (τ : ℝ) (s : σ) (α : ℝ) :
    0 ≤ dfbgnDataProfile P vals budget f₀ fStar dim τ s α :=
  Optimization.dataProfile_nonneg P _ _ dim s α

/-- Upper bound `dfbgnDataProfile ≤ 1`. -/
theorem dfbgnDataProfile_le_one (τ : ℝ) (s : σ) (α : ℝ) :
    dfbgnDataProfile P vals budget f₀ fStar dim τ s α ≤ 1 :=
  Optimization.dataProfile_le_one P _ _ dim s α

/-- Range bound `dfbgnDataProfile ∈ [0, 1]`. -/
theorem dfbgnDataProfile_mem_Icc (τ : ℝ) (s : σ) (α : ℝ) :
    dfbgnDataProfile P vals budget f₀ fStar dim τ s α ∈ Set.Icc 0 1 :=
  ⟨dfbgnDataProfile_nonneg P vals budget f₀ fStar dim τ s α,
    dfbgnDataProfile_le_one P vals budget f₀ fStar dim τ s α⟩

/-- Monotonicity of `dfbgnDataProfile` in the gradient-equivalent budget `α`. -/
theorem dfbgnDataProfile_mono (τ : ℝ) (s : σ) :
    Monotone (dfbgnDataProfile P vals budget f₀ fStar dim τ s) :=
  Optimization.dataProfile_mono P _ _ dim s

/-- At negative budget `α < 0`, `dfbgnDataProfile` vanishes. -/
theorem dfbgnDataProfile_eq_zero_of_lt_zero (τ : ℝ) (s : σ) {α : ℝ} (hα : α < 0) :
    dfbgnDataProfile P vals budget f₀ fStar dim τ s α = 0 := by
  classical
  rw [dfbgnDataProfile_def, Optimization.dataProfile_def]
  have hzero : P.filter (fun p ↦ Optimization.dataRatio (dfbgnSolves vals budget f₀ fStar τ)
      (dfbgnEvalCost vals budget f₀ fStar τ) dim s p ≤ (α : WithTop ℝ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hle; rw [Optimization.dataRatio_le_coe_iff] at hle
    have hpos : 0 < dfbgnEvalCost vals budget f₀ fStar τ s p / ((dim p : ℝ) + 1) :=
      div_pos (dfbgnEvalCost_pos_of_solves vals budget f₀ fStar hle.1) (by positivity)
    linarith
  simp [hzero]

/-- Monotonicity of `dfbgnDataProfile` in the accuracy level `τ` when `fStar p ≤ f₀ p` on `P`. -/
theorem dfbgnDataProfile_mono_tau {τ₁ τ₂ : ℝ} (s : σ) (α : ℝ)
    (hgap : ∀ p ∈ P, fStar p ≤ f₀ p) (hτ : τ₁ ≤ τ₂) :
    dfbgnDataProfile P vals budget f₀ fStar dim τ₁ s α ≤
      dfbgnDataProfile P vals budget f₀ fStar dim τ₂ s α := by
  classical
  rw [dfbgnDataProfile_def, dfbgnDataProfile_def, Optimization.dataProfile_def,
    Optimization.dataProfile_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun p hp ↦ by
    rw [Finset.mem_filter, Optimization.dataRatio_le_coe_iff] at hp ⊢
    rcases hp with ⟨hpP, hsol₁, hcost₁⟩
    have hsol₂ : dfbgnSolves vals budget f₀ fStar τ₂ s p := by
      rw [dfbgnSolves_def]
      exact ne_top_of_le_ne_top hsol₁
        (evalThresholdCount_antitone_tau (vals s p) (budget p) (hgap p hpP) hτ)
    have hcost₂ := dfbgnEvalCost_antitone_tau vals budget f₀ fStar (hgap p hpP) hτ hsol₁
    exact ⟨hpP, hsol₂, le_trans (div_le_div_of_nonneg_right hcost₂ (by positivity)) hcost₁⟩

/-- When `budget p ≤ 100 * (dim p + 1)` on `P`, at `100 ≤ α` the data profile equals the
fraction of problems solved within budget. -/
theorem dfbgnDataProfile_eq_successRate_of_budget {τ : ℝ} {s : σ} {α : ℝ}
    [DecidablePred (dfbgnSolves vals budget f₀ fStar τ s)]
    (hbud : ∀ p ∈ P, budget p ≤ 100 * (dim p + 1)) (hα : 100 ≤ α) :
    dfbgnDataProfile P vals budget f₀ fStar dim τ s α =
      ((P.filter (dfbgnSolves vals budget f₀ fStar τ s)).card : ℝ) / (P.card : ℝ) := by
  rw [dfbgnDataProfile_def]
  refine Optimization.dataProfile_eq_successRate_of_forall_le P _ _ dim fun p hp hsol ↦ ?_
  have hle : dfbgnEvalCost vals budget f₀ fStar τ s p ≤ 100 * ((dim p : ℝ) + 1) :=
    le_trans (dfbgnEvalCost_le_budget_of_solves vals budget f₀ fStar hsol)
      (by exact_mod_cast hbud p hp)
  exact le_trans ((div_le_iff₀ (by positivity : (0 : ℝ) < (dim p : ℝ) + 1)).mpr hle) hα

/-- DFBGN performance profile `π_{s, τ}(α)` (Section 5.1, line 1579), bridged directly to
`MonotoneEquation.perfProfile`. -/
noncomputable def dfbgnPerfProfile (τ : ℝ) (s : σ) (α : ℝ) : ℝ :=
  MonotoneEquation.perfProfile S P (dfbgnSolves vals budget f₀ fStar τ)
    (dfbgnEvalCost vals budget f₀ fStar τ) s α

theorem dfbgnPerfProfile_def (τ : ℝ) (s : σ) (α : ℝ) :
    dfbgnPerfProfile S P vals budget f₀ fStar τ s α =
      MonotoneEquation.perfProfile S P (dfbgnSolves vals budget f₀ fStar τ)
        (dfbgnEvalCost vals budget f₀ fStar τ) s α := rfl

/-- Nonnegativity of `dfbgnPerfProfile`. -/
theorem dfbgnPerfProfile_nonneg (τ : ℝ) (s : σ) (α : ℝ) :
    0 ≤ dfbgnPerfProfile S P vals budget f₀ fStar τ s α :=
  MonotoneEquation.perfProfile_nonneg S P _ _ s α

/-- Upper bound `dfbgnPerfProfile ≤ 1`. -/
theorem dfbgnPerfProfile_le_one (τ : ℝ) (s : σ) (α : ℝ) :
    dfbgnPerfProfile S P vals budget f₀ fStar τ s α ≤ 1 :=
  MonotoneEquation.perfProfile_le_one S P _ _ s α

/-- Range bound `dfbgnPerfProfile ∈ [0, 1]`. -/
theorem dfbgnPerfProfile_mem_Icc (τ : ℝ) (s : σ) (α : ℝ) :
    dfbgnPerfProfile S P vals budget f₀ fStar τ s α ∈ Set.Icc 0 1 :=
  ⟨dfbgnPerfProfile_nonneg S P vals budget f₀ fStar τ s α,
    dfbgnPerfProfile_le_one S P vals budget f₀ fStar τ s α⟩

/-- Monotonicity of `dfbgnPerfProfile` in the performance ratio `α`. -/
theorem dfbgnPerfProfile_mono (τ : ℝ) (s : σ) :
    Monotone (dfbgnPerfProfile S P vals budget f₀ fStar τ s) :=
  MonotoneEquation.perfProfile_mono S P _ _ s

/-- At `α = 1`, `dfbgnPerfProfile` equals the fraction of problems on which `s ∈ S` attains the
best evaluation count. -/
theorem dfbgnPerfProfile_one_eq {τ : ℝ} {s : σ} (hs : s ∈ S)
    [DecidablePred (fun p ↦ dfbgnSolves vals budget f₀ fStar τ s p ∧
      dfbgnEvalCost vals budget f₀ fStar τ s p =
        MonotoneEquation.minSolverCost S (dfbgnSolves vals budget f₀ fStar τ)
          (dfbgnEvalCost vals budget f₀ fStar τ) p)] :
    dfbgnPerfProfile S P vals budget f₀ fStar τ s 1 =
      ((P.filter fun p ↦ dfbgnSolves vals budget f₀ fStar τ s p ∧
        dfbgnEvalCost vals budget f₀ fStar τ s p =
          MonotoneEquation.minSolverCost S (dfbgnSolves vals budget f₀ fStar τ)
            (dfbgnEvalCost vals budget f₀ fStar τ) p).card : ℝ) / (P.card : ℝ) :=
    MonotoneEquation.perfProfile_one_eq S P _ _ hs fun _ _ _ _ hsol ↦
    dfbgnEvalCost_pos_of_solves vals budget f₀ fStar hsol

/-- For `α < 1` and `s ∈ S`, `dfbgnPerfProfile` vanishes. -/
theorem dfbgnPerfProfile_eq_zero_of_lt_one {τ : ℝ} {s : σ} (hs : s ∈ S) {α : ℝ} (hα : α < 1) :
    dfbgnPerfProfile S P vals budget f₀ fStar τ s α = 0 := by
  classical
  rw [dfbgnPerfProfile_def, MonotoneEquation.perfProfile_def]
  have hzero : P.filter (fun p ↦ MonotoneEquation.perfRatio S
      (dfbgnSolves vals budget f₀ fStar τ) (dfbgnEvalCost vals budget f₀ fStar τ) s p ≤
        (α : WithTop ℝ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hle
    have h1 := MonotoneEquation.one_le_perfRatio S
      (dfbgnSolves vals budget f₀ fStar τ) (dfbgnEvalCost vals budget f₀ fStar τ) (p := p) hs
      (fun _ _ hsol ↦ dfbgnEvalCost_pos_of_solves vals budget f₀ fStar hsol)
    have h1_le_α : (1 : WithTop ℝ) ≤ (α : WithTop ℝ) := le_trans h1 hle
    rw [← WithTop.coe_one, WithTop.coe_le_coe] at h1_le_α; linarith
  simp [hzero]

/-- If `s ∈ S` solves every `p ∈ P` within factor `α` of the minimum evaluation count,
`dfbgnPerfProfile` equals `1` on nonempty `P`. -/
theorem dfbgnPerfProfile_eq_one_of_forall {τ : ℝ} {s : σ} {α : ℝ} (hs : s ∈ S) (hP : P.Nonempty)
    (h : ∀ p ∈ P, dfbgnSolves vals budget f₀ fStar τ s p ∧
      dfbgnEvalCost vals budget f₀ fStar τ s p ≤
        α * MonotoneEquation.minSolverCost S (dfbgnSolves vals budget f₀ fStar τ)
          (dfbgnEvalCost vals budget f₀ fStar τ) p) :
    dfbgnPerfProfile S P vals budget f₀ fStar τ s α = 1 := by
  refine MonotoneEquation.perfProfile_eq_one_of_forall S P _ _ hP fun p hp ↦ ?_
  rcases h p hp with ⟨hsol, hle⟩
  rw [MonotoneEquation.perfRatio_of_solves S _ _ hsol, WithTop.coe_le_coe]
  have hm_pos := MonotoneEquation.minSolverCost_pos S (dfbgnSolves vals budget f₀ fStar τ)
    (dfbgnEvalCost vals budget f₀ fStar τ) ⟨s, hs, hsol⟩
    fun _ _ hsol' ↦ dfbgnEvalCost_pos_of_solves vals budget f₀ fStar hsol'
  exact (div_le_iff₀ hm_pos).mpr hle

end Profiles

end NumericalMetrics

/-! ### 2. Concrete non-degenerate numerical profile witness -/

section ProfileWitnesses

/-- Concrete 2-solver, 2-problem witness (`dim = {2, 3}`, `budget p = 100 * (dim p + 1)`) for
`normalizedObjective`, `evalThresholdCount`, `dfbgnDataProfile`, and `dfbgnPerfProfile`. -/
theorem dfbgnProfiles_fin2_witness :
    let S : Finset (Fin 2) := Finset.univ
    let P : Finset (Fin 2) := Finset.univ
    let dim : Fin 2 → ℕ := fun p ↦ if p = 0 then 2 else 3
    let budget : Fin 2 → ℕ := fun p ↦ 100 * (dim p + 1)
    let f₀ : Fin 2 → ℝ := fun _ ↦ 10
    let fStar : Fin 2 → ℝ := fun _ ↦ 2
    let vals : Fin 2 → Fin 2 → ℕ → ℝ := fun s p k ↦
      if p = 0 then (if s = 0 then (if k < 5 then 10 else 2.5)
        else (if k < 2 then 10 else 2.5))
      else (if s = 0 then (if k < 7 then 10 else 2.5) else 10)
    normalizedObjective (fun x : ℝ ↦ x) 2 10 2.5 = 1 / 16 ∧
      evalThresholdCount (vals 0 0) (budget 0) (f₀ 0) (fStar 0) 0.1 = ((6 : ℕ) : WithTop ℕ) ∧
      evalThresholdCount (vals 1 0) (budget 0) (f₀ 0) (fStar 0) 0.1 = ((3 : ℕ) : WithTop ℕ) ∧
      evalThresholdCount (vals 0 1) (budget 1) (f₀ 1) (fStar 1) 0.1 = ((8 : ℕ) : WithTop ℕ) ∧
      evalThresholdCount (vals 1 1) (budget 1) (f₀ 1) (fStar 1) 0.1 = ⊤ ∧
      dfbgnDataProfile P vals budget f₀ fStar dim 0.1 0 2 = 1 ∧
      dfbgnDataProfile P vals budget f₀ fStar dim 0.1 1 2 = 1 / 2 ∧
      dfbgnPerfProfile S P vals budget f₀ fStar 0.1 0 1 = 1 / 2 ∧
      dfbgnPerfProfile S P vals budget f₀ fStar 0.1 0 2 = 1 ∧
      dfbgnPerfProfile S P vals budget f₀ fStar 0.1 1 2 = 1 / 2 := by
  classical
  intro S P dim budget f₀ fStar vals
  have hnorm : normalizedObjective (fun x : ℝ ↦ x) 2 10 2.5 = 1 / 16 := by
    rw [normalizedObjective_def]; norm_num
  have h00 : evalThresholdCount (vals 0 0) (budget 0) (f₀ 0) (fStar 0) 0.1 =
      ((6 : ℕ) : WithTop ℕ) := by
    rw [evalThresholdCount_eq_coe_iff]
    refine ⟨5, rfl, by norm_num [budget, dim], by norm_num [vals, fStar, f₀], fun j hj ↦ ?_⟩
    dsimp only [vals, fStar, f₀]
    split_ifs <;> first | omega | norm_num
  have h10 : evalThresholdCount (vals 1 0) (budget 0) (f₀ 0) (fStar 0) 0.1 =
      ((3 : ℕ) : WithTop ℕ) := by
    rw [evalThresholdCount_eq_coe_iff]
    refine ⟨2, rfl, by norm_num [budget, dim], by norm_num [vals, fStar, f₀], fun j hj ↦ ?_⟩
    dsimp only [vals, fStar, f₀]
    split_ifs <;> first | omega | norm_num
  have h01 : evalThresholdCount (vals 0 1) (budget 1) (f₀ 1) (fStar 1) 0.1 =
      ((8 : ℕ) : WithTop ℕ) := by
    rw [evalThresholdCount_eq_coe_iff]
    refine ⟨7, rfl, by norm_num [budget, dim], by norm_num [vals, fStar, f₀], fun j hj ↦ ?_⟩
    dsimp only [vals, fStar, f₀]
    split_ifs <;> first | omega | norm_num
  have h11 : evalThresholdCount (vals 1 1) (budget 1) (f₀ 1) (fStar 1) 0.1 = ⊤ := by
    rw [evalThresholdCount_eq_top_iff]; intro k _; norm_num [vals, fStar, f₀]
  have hc00 : dfbgnEvalCost vals budget f₀ fStar 0.1 0 0 = 6 := by
    rw [dfbgnEvalCost_def, h00, Nat.cast_withTop, WithTop.untopD_coe]; norm_num
  have hc10 : dfbgnEvalCost vals budget f₀ fStar 0.1 1 0 = 3 := by
    rw [dfbgnEvalCost_def, h10, Nat.cast_withTop, WithTop.untopD_coe]; norm_num
  have hc01 : dfbgnEvalCost vals budget f₀ fStar 0.1 0 1 = 8 := by
    rw [dfbgnEvalCost_def, h01, Nat.cast_withTop, WithTop.untopD_coe]; norm_num
  have hs00 : dfbgnSolves vals budget f₀ fStar 0.1 0 0 := by rw [dfbgnSolves_def, h00]; simp
  have hs10 : dfbgnSolves vals budget f₀ fStar 0.1 1 0 := by rw [dfbgnSolves_def, h10]; simp
  have hs01 : dfbgnSolves vals budget f₀ fStar 0.1 0 1 := by rw [dfbgnSolves_def, h01]; simp
  have hs11 : ¬ dfbgnSolves vals budget f₀ fStar 0.1 1 1 := by rw [dfbgnSolves_def, h11]; simp
  have hm0 : MonotoneEquation.minSolverCost S (dfbgnSolves vals budget f₀ fStar 0.1)
      (dfbgnEvalCost vals budget f₀ fStar 0.1) 0 = 3 := by
    refine le_antisymm ?_ (MonotoneEquation.le_minSolverCost S _ _ ⟨1, Finset.mem_univ _, hs10⟩
      fun s _ _ ↦ ?_)
    · exact (MonotoneEquation.minSolverCost_le S _ _ (Finset.mem_univ (1 : Fin 2)) hs10).trans_eq
        hc10
    · fin_cases s
      · exact le_of_eq hc00.symm |>.trans' (by norm_num)
      · exact le_of_eq hc10.symm
  have hm1 : MonotoneEquation.minSolverCost S (dfbgnSolves vals budget f₀ fStar 0.1)
      (dfbgnEvalCost vals budget f₀ fStar 0.1) 1 = 8 := by
    refine le_antisymm ?_ (MonotoneEquation.le_minSolverCost S _ _ ⟨0, Finset.mem_univ _, hs01⟩
      fun s _ hs ↦ ?_)
    · exact (MonotoneEquation.minSolverCost_le S _ _ (Finset.mem_univ (0 : Fin 2)) hs01).trans_eq
        hc01
    · fin_cases s
      · exact le_of_eq hc01.symm
      · exact absurd hs hs11
  have hdp0 : dfbgnDataProfile P vals budget f₀ fStar dim 0.1 0 2 = 1 := by
    rw [dfbgnDataProfile_def, Optimization.dataProfile_def,
      Finset.filter_true_of_mem fun p _ ↦ ?_]
    · norm_num [P]
    · rw [Optimization.dataRatio_le_coe_iff]
      fin_cases p
      · dsimp; refine ⟨hs00, ?_⟩; dsimp [dim]; rw [hc00]; norm_num
      · dsimp; refine ⟨hs01, ?_⟩; dsimp [dim]; rw [hc01]; norm_num
  have hdp1 : dfbgnDataProfile P vals budget f₀ fStar dim 0.1 1 2 = 1 / 2 := by
    have hfilt : P.filter (fun p ↦ Optimization.dataRatio (dfbgnSolves vals budget f₀ fStar 0.1)
        (dfbgnEvalCost vals budget f₀ fStar 0.1) dim 1 p ≤ ((2 : ℝ) : WithTop ℝ)) = {0} := by
      ext p; rw [Finset.mem_filter, Finset.mem_singleton, Optimization.dataRatio_le_coe_iff]
      fin_cases p
      · dsimp; refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨Finset.mem_univ _, hs10, ?_⟩⟩
        dsimp [dim]; rw [hc10]; norm_num
      · dsimp; exact ⟨fun h ↦ absurd h.2.1 hs11, fun h ↦ absurd h (by decide)⟩
    rw [dfbgnDataProfile_def, Optimization.dataProfile_def, hfilt]; norm_num [P]
  have hpp0_1 : dfbgnPerfProfile S P vals budget f₀ fStar 0.1 0 1 = 1 / 2 := by
    have hfilt : P.filter (fun p ↦ dfbgnSolves vals budget f₀ fStar 0.1 0 p ∧
        dfbgnEvalCost vals budget f₀ fStar 0.1 0 p =
          MonotoneEquation.minSolverCost S (dfbgnSolves vals budget f₀ fStar 0.1)
            (dfbgnEvalCost vals budget f₀ fStar 0.1) p) = {1} := by
      ext p; rw [Finset.mem_filter, Finset.mem_singleton]
      fin_cases p
      · dsimp; simp [P, hc00, hm0]
      · dsimp; exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨Finset.mem_univ _, hs01, by rw [hc01, hm1]⟩⟩
    rw [dfbgnPerfProfile_one_eq S P vals budget f₀ fStar (Finset.mem_univ (0 : Fin 2)), hfilt]
    norm_num [P]
  have hpp0_2 : dfbgnPerfProfile S P vals budget f₀ fStar 0.1 0 2 = 1 := by
    refine dfbgnPerfProfile_eq_one_of_forall S P vals budget f₀ fStar
      (Finset.mem_univ (0 : Fin 2)) Finset.univ_nonempty fun p _ ↦ ?_
    fin_cases p
    · dsimp; refine ⟨hs00, ?_⟩; rw [hc00, hm0]; norm_num
    · dsimp; refine ⟨hs01, ?_⟩; rw [hc01, hm1]; norm_num
  have hpp1_2 : dfbgnPerfProfile S P vals budget f₀ fStar 0.1 1 2 = 1 / 2 := by
    have hfilt : P.filter (fun p ↦ MonotoneEquation.perfRatio S
        (dfbgnSolves vals budget f₀ fStar 0.1) (dfbgnEvalCost vals budget f₀ fStar 0.1) 1 p ≤
          ((2 : ℝ) : WithTop ℝ)) = {0} := by
      ext p; rw [Finset.mem_filter, Finset.mem_singleton]
      fin_cases p
      · dsimp
        rw [MonotoneEquation.perfRatio_of_solves S _ _ hs10]
        have htwo : (2 : WithTop ℝ) = ((2 : ℝ) : WithTop ℝ) := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, WithTop.coe_add, WithTop.coe_one]; norm_num
        have hle : dfbgnEvalCost vals budget f₀ fStar 0.1 1 0 /
            MonotoneEquation.minSolverCost S (dfbgnSolves vals budget f₀ fStar 0.1)
              (dfbgnEvalCost vals budget f₀ fStar 0.1) 0 ≤ (2 : ℝ) := by rw [hc10, hm0]; norm_num
        exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨Finset.mem_univ _,
          by rw [htwo, WithTop.coe_le_coe]; exact hle⟩⟩
      · dsimp; simp [P, MonotoneEquation.perfRatio_eq_top_of_not_solves S _ _ hs11]
    rw [dfbgnPerfProfile_def, MonotoneEquation.perfProfile_def, hfilt]; norm_num [P]
  exact ⟨hnorm, h00, h10, h01, h11, hdp0, hdp1, hpp0_1, hpp0_2, hpp1_2⟩

end ProfileWitnesses

end Papers.arxiv_2102_12016

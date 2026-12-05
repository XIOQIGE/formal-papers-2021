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

public import Papers.arxiv_2110_11042.Defs
public import Papers.arxiv_2110_11042.RobustDualityBridges

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Budgeted Robust Two-Stage SBM Models and Efficiencies

Stage 1 and Stage 2 symmetric budgeted robust counterparts (`mod1.015` and `mod1.0015`), robust
equivalence theorems, efficiency bounds (`Thm.effi7`, `Thm.effi8`), overall efficiency
characterization, zero-budget collapse to deterministic models (`mod004`, `09`), literal errata
counterexamples, and a non-degenerate `Fin 2` witness for Arya and Singh (`arXiv:2110.11042`).

## Source correspondence & errata

Corresponds to `template.tex` §3.2.3 (``,
``, ``, ``, lines 812–897).
Documents and repairs source typos in `` (omitted `-c_ℓ ≤ κ + μ_ℓ` constraints,
missing `Γ_d`/`Γ_i` multipliers and per-constraint indices on ratio-bound duals) and in
`` (`-cUndes` sign, `λ'_j = 0`, missing `0 ≤ sUndes`, one-sided dual bounds,
`\vartheta_{r_1}^2` typo, spurious `= 0` and `∑ η` inside pointwise constraints, and the line-885
overall efficiency typo).
-/

public section

namespace Papers.arxiv_2110_11042

open Matrix
open scoped BigOperators

private lemma forall_exists₂_iff_exists₂_forall {ι L : Type*}
    {P : ι → ℝ → (L → ℝ) → Prop} :
    (∀ i, ∃ (κ : ℝ) (μ : L → ℝ), P i κ μ) ↔
      ∃ (κ : ι → ℝ) (μ : ι → L → ℝ), ∀ i, P i (κ i) (μ i) := by
  classical
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec.choose,
    fun i ↦ (h i).choose_spec.choose_spec⟩, fun ⟨κ, μ, h⟩ i ↦ ⟨κ i, μ i, h i⟩⟩

private lemma symmBudget_neg_slack_iff {n L : ℕ} {Γ : ℝ} (hΓ : 0 ≤ Γ) (p s : ℝ)
    (a₀ lam : Fin n → ℝ) (aDev : Fin n → Fin L → ℝ) (k : Fin n) :
    (∀ ζ ∈ symmBudgetSet L Γ,
      -(p * (a₀ k + aDev k ⬝ᵥ ζ) - (∑ j, (a₀ j + aDev j ⬝ᵥ ζ) * lam j) - s) ≤ 0) ↔
      ∃ (κ : ℝ) (μ : Fin L → ℝ), 0 ≤ κ ∧ (∀ ℓ, 0 ≤ μ ℓ) ∧
        (∀ ℓ, (∑ j, aDev j ℓ * lam j) - p * aDev k ℓ ≤ κ + μ ℓ ∧
          -((∑ j, aDev j ℓ * lam j) - p * aDev k ℓ) ≤ κ + μ ℓ) ∧
        -p * a₀ k + (∑ j, a₀ j * lam j) + s + Γ * κ + ∑ ℓ, μ ℓ ≤ 0 := by
  simp_rw [affine_neg_slack_constraint_eq]
  exact forall_mem_symmBudgetSet_add_dotProduct_le_iff hΓ _ _

private lemma symmBudget_pos_slack_iff {n L : ℕ} {Γ : ℝ} (hΓ : 0 ≤ Γ) (p s : ℝ)
    (a₀ lam : Fin n → ℝ) (aDev : Fin n → Fin L → ℝ) (k : Fin n) :
    (∀ ζ ∈ symmBudgetSet L Γ,
      p * (a₀ k + aDev k ⬝ᵥ ζ) - (∑ j, (a₀ j + aDev j ⬝ᵥ ζ) * lam j) + s ≤ 0) ↔
      ∃ (κ : ℝ) (μ : Fin L → ℝ), 0 ≤ κ ∧ (∀ ℓ, 0 ≤ μ ℓ) ∧
        (∀ ℓ, p * aDev k ℓ - (∑ j, aDev j ℓ * lam j) ≤ κ + μ ℓ ∧
          -(p * aDev k ℓ - ∑ j, aDev j ℓ * lam j) ≤ κ + μ ℓ) ∧
        p * a₀ k - (∑ j, a₀ j * lam j) + s + Γ * κ + ∑ ℓ, μ ℓ ≤ 0 := by
  simp_rw [affine_pos_slack_constraint_eq]
  exact forall_mem_symmBudgetSet_add_dotProduct_le_iff hΓ _ _

private lemma symmBudget_scalar_mul_sub_iff {L : ℕ} {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (d₀ v s : ℝ) (dDev : Fin L → ℝ) :
    (∀ ζ ∈ symmBudgetSet L Γ, (d₀ + dDev ⬝ᵥ ζ) * v - s ≤ 0) ↔
      ∃ (κ : ℝ) (μ : Fin L → ℝ), 0 ≤ κ ∧ (∀ ℓ, 0 ≤ μ ℓ) ∧
        (∀ ℓ, dDev ℓ * v ≤ κ + μ ℓ ∧ -(dDev ℓ * v) ≤ κ + μ ℓ) ∧
        d₀ * v + Γ * κ + (∑ ℓ, μ ℓ) - s ≤ 0 := by
  simp_rw [affine_scalar_mul_sub_eq]
  rw [forall_mem_symmBudgetSet_add_dotProduct_le_iff hΓ]
  refine exists_congr fun κ ↦ exists_congr fun μ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm v]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma budget2_dual_bounds {κ : ℝ} {μ : Fin 2 → ℝ} (hμ : ∀ ℓ : Fin 2, 0 ≤ μ ℓ)
    {c : Fin 2 → ℝ} (hc : ∀ ℓ : Fin 2, c ℓ ≤ κ + μ ℓ ∧ -c ℓ ≤ κ + μ ℓ) :
    0 ≤ κ + (μ 0 + μ 1) ∧ c 0 ≤ κ + (μ 0 + μ 1) ∧ -c 0 ≤ κ + (μ 0 + μ 1) :=
  ⟨by linarith [(hc 0).1, (hc 0).2, hμ 1], by linarith [(hc 0).1, hμ 1],
    by linarith [(hc 0).2, hμ 1]⟩

/-! ### 1. Stage 1 Symmetric Budget Model (`mod1.015`) and Efficiency (`Thm.effi7`) -/

section Stage1Budget

/-- Repaired feasibility predicate with explicit per-constraint dual variables for the Stage 1
symmetric budgeted model (`mod1.015`). -/
def IsFeasibleMod1015WithDuals {m D n L : ℕ} (Γx : Fin m → ℝ) (Γz : Fin D → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n)
    (κx : Fin m → ℝ) (μx : Fin m → Fin L → ℝ) (κz : Fin D → ℝ) (μz : Fin D → Fin L → ℝ)
    (κb : Fin D → ℝ) (μb : Fin D → Fin L → ℝ) (κa : Fin m → ℝ) (μa : Fin m → Fin L → ℝ) : Prop :=
  s.w - s.p - (∑ d, s.b d) / (D : ℝ) ≤ 0 ∧ s.p - (∑ i, s.a i) / (m : ℝ) ≤ 1 ∧
  (∀ i, -s.p * x₀ i k + (∑ j, x₀ i j * s.lam j) + s.sMinus i + Γx i * κx i +
    ∑ ℓ, μx i ℓ ≤ 0) ∧
  (∀ i ℓ, (∑ j, xDev i j ℓ * s.lam j) - s.p * xDev i k ℓ ≤ κx i + μx i ℓ ∧
    -((∑ j, xDev i j ℓ * s.lam j) - s.p * xDev i k ℓ) ≤ κx i + μx i ℓ) ∧
  (∀ d, s.p * z₀ d k - (∑ j, z₀ d j * s.lam j) + s.sInt d + Γz d * κz d + ∑ ℓ, μz d ℓ ≤ 0) ∧
  (∀ d ℓ, s.p * zDev d k ℓ - (∑ j, zDev d j ℓ * s.lam j) ≤ κz d + μz d ℓ ∧
    -(s.p * zDev d k ℓ - ∑ j, zDev d j ℓ * s.lam j) ≤ κz d + μz d ℓ) ∧
  (∀ d, z₀ d k * s.b d + Γz d * κb d + (∑ ℓ, μb d ℓ) - s.sInt d ≤ 0) ∧
  (∀ d ℓ, zDev d k ℓ * s.b d ≤ κb d + μb d ℓ ∧ -(zDev d k ℓ * s.b d) ≤ κb d + μb d ℓ) ∧
  (∀ i, x₀ i k * s.a i + Γx i * κa i + (∑ ℓ, μa i ℓ) - s.sMinus i ≤ 0) ∧
  (∀ i ℓ, xDev i k ℓ * s.a i ≤ κa i + μa i ℓ ∧ -(xDev i k ℓ * s.a i) ≤ κa i + μa i ℓ) ∧
  s.p - ∑ j, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j, 0 ≤ s.lam j) ∧
  (∀ i, 0 ≤ s.sMinus i) ∧ (∀ d, 0 ≤ s.sInt d) ∧
  (∀ i, 0 ≤ κx i) ∧ (∀ i ℓ, 0 ≤ μx i ℓ) ∧ (∀ d, 0 ≤ κz d) ∧ (∀ d ℓ, 0 ≤ μz d ℓ) ∧
  (∀ d, 0 ≤ κb d) ∧ (∀ d ℓ, 0 ≤ μb d ℓ) ∧ (∀ i, 0 ≤ κa i) ∧ (∀ i ℓ, 0 ≤ μa i ℓ)

/-- Existentially projected feasibility for the repaired Stage 1 budgeted model (`mod1.015`). -/
def IsFeasibleMod1015 {m D n L : ℕ} (Γx : Fin m → ℝ) (Γz : Fin D → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) : Prop :=
  ∃ κx μx κz μz κb μb κa μa,
    IsFeasibleMod1015WithDuals Γx Γz x₀ xDev z₀ zDev k s κx μx κz μz κb μb κa μa

/-- Optimality predicate for the Stage 1 symmetric budgeted model (`mod1.015`). -/
def IsOptimalMod1015 {m D n L : ℕ} (Γx : Fin m → ℝ) (Γz : Fin D → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) : Prop :=
  IsFeasibleMod1015 Γx Γz x₀ xDev z₀ zDev k s ∧
    ∀ s', IsFeasibleMod1015 Γx Γz x₀ xDev z₀ zDev k s' → s'.w ≤ s.w

/-- Optimality predicate with explicit dual variables for Stage 1 Model `mod1.015`. -/
def IsOptimalMod1015WithDuals {m D n L : ℕ} (Γx : Fin m → ℝ) (Γz : Fin D → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n)
    (κx : Fin m → ℝ) (μx : Fin m → Fin L → ℝ) (κz : Fin D → ℝ) (μz : Fin D → Fin L → ℝ)
    (κb : Fin D → ℝ) (μb : Fin D → Fin L → ℝ) (κa : Fin m → ℝ) (μa : Fin m → Fin L → ℝ) : Prop :=
  IsFeasibleMod1015WithDuals Γx Γz x₀ xDev z₀ zDev k s κx μx κz μz κb μb κa μa ∧
    ∀ s', IsFeasibleMod1015 Γx Γz x₀ xDev z₀ zDev k s' → s'.w ≤ s.w

@[grind =] lemma isFeasibleMod1015WithDuals_iff {m D n L : ℕ} {Γx : Fin m → ℝ}
    {Γz : Fin D → ℝ} {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ} {k : Fin n}
    {s : Stage1EpigraphPoint m D n} {κx : Fin m → ℝ} {μx : Fin m → Fin L → ℝ}
    {κz : Fin D → ℝ} {μz : Fin D → Fin L → ℝ} {κb : Fin D → ℝ} {μb : Fin D → Fin L → ℝ}
    {κa : Fin m → ℝ} {μa : Fin m → Fin L → ℝ} :
    IsFeasibleMod1015WithDuals Γx Γz x₀ xDev z₀ zDev k s κx μx κz μz κb μb κa μa ↔
      s.w - s.p - (∑ d, s.b d) / (D : ℝ) ≤ 0 ∧ s.p - (∑ i, s.a i) / (m : ℝ) ≤ 1 ∧
      (∀ i, -s.p * x₀ i k + (∑ j, x₀ i j * s.lam j) + s.sMinus i + Γx i * κx i +
        ∑ ℓ, μx i ℓ ≤ 0) ∧
      (∀ i ℓ, (∑ j, xDev i j ℓ * s.lam j) - s.p * xDev i k ℓ ≤ κx i + μx i ℓ ∧
        -((∑ j, xDev i j ℓ * s.lam j) - s.p * xDev i k ℓ) ≤ κx i + μx i ℓ) ∧
      (∀ d, s.p * z₀ d k - (∑ j, z₀ d j * s.lam j) + s.sInt d + Γz d * κz d +
        ∑ ℓ, μz d ℓ ≤ 0) ∧
      (∀ d ℓ, s.p * zDev d k ℓ - (∑ j, zDev d j ℓ * s.lam j) ≤ κz d + μz d ℓ ∧
        -(s.p * zDev d k ℓ - ∑ j, zDev d j ℓ * s.lam j) ≤ κz d + μz d ℓ) ∧
      (∀ d, z₀ d k * s.b d + Γz d * κb d + (∑ ℓ, μb d ℓ) - s.sInt d ≤ 0) ∧
      (∀ d ℓ, zDev d k ℓ * s.b d ≤ κb d + μb d ℓ ∧ -(zDev d k ℓ * s.b d) ≤ κb d + μb d ℓ) ∧
      (∀ i, x₀ i k * s.a i + Γx i * κa i + (∑ ℓ, μa i ℓ) - s.sMinus i ≤ 0) ∧
      (∀ i ℓ, xDev i k ℓ * s.a i ≤ κa i + μa i ℓ ∧ -(xDev i k ℓ * s.a i) ≤ κa i + μa i ℓ) ∧
      s.p - ∑ j, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j, 0 ≤ s.lam j) ∧
      (∀ i, 0 ≤ s.sMinus i) ∧ (∀ d, 0 ≤ s.sInt d) ∧
      (∀ i, 0 ≤ κx i) ∧ (∀ i ℓ, 0 ≤ μx i ℓ) ∧ (∀ d, 0 ≤ κz d) ∧ (∀ d ℓ, 0 ≤ μz d ℓ) ∧
      (∀ d, 0 ≤ κb d) ∧ (∀ d ℓ, 0 ≤ μb d ℓ) ∧ (∀ i, 0 ≤ κa i) ∧
      (∀ i ℓ, 0 ≤ μa i ℓ) := Iff.rfl

@[simp, grind =] lemma isFeasibleMod1015_iff {m D n L : ℕ} {Γx : Fin m → ℝ} {Γz : Fin D → ℝ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage1EpigraphPoint m D n} :
    IsFeasibleMod1015 Γx Γz x₀ xDev z₀ zDev k s ↔
      ∃ κx μx κz μz κb μb κa μa,
        IsFeasibleMod1015WithDuals Γx Γz x₀ xDev z₀ zDev k s κx μx κz μz κb μb κa μa := Iff.rfl

lemma isOptimalMod1015_iff {m D n L : ℕ} {Γx : Fin m → ℝ} {Γz : Fin D → ℝ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage1EpigraphPoint m D n} :
    IsOptimalMod1015 Γx Γz x₀ xDev z₀ zDev k s ↔
      IsFeasibleMod1015 Γx Γz x₀ xDev z₀ zDev k s ∧
        ∀ s', IsFeasibleMod1015 Γx Γz x₀ xDev z₀ zDev k s' → s'.w ≤ s.w := Iff.rfl

lemma isOptimalMod1015WithDuals_iff {m D n L : ℕ} {Γx : Fin m → ℝ} {Γz : Fin D → ℝ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage1EpigraphPoint m D n}
    {κx : Fin m → ℝ} {μx : Fin m → Fin L → ℝ} {κz : Fin D → ℝ} {μz : Fin D → Fin L → ℝ}
    {κb : Fin D → ℝ} {μb : Fin D → Fin L → ℝ} {κa : Fin m → ℝ} {μa : Fin m → Fin L → ℝ} :
    IsOptimalMod1015WithDuals Γx Γz x₀ xDev z₀ zDev k s κx μx κz μz κb μb κa μa ↔
      IsFeasibleMod1015WithDuals Γx Γz x₀ xDev z₀ zDev k s κx μx κz μz κb μb κa μa ∧
        ∀ s', IsFeasibleMod1015 Γx Γz x₀ xDev z₀ zDev k s' → s'.w ≤ s.w := Iff.rfl

/-- Constraint-by-constraint robust counterpart equivalence between `mod1.13` under symmetric
budgeted uncertainty sets and the repaired linear formulation `mod1.015`. -/
theorem isFeasibleMod113_symmBudget_iff_mod1015 {m D n L : ℕ}
    {Γx : Fin m → ℝ} {Γz : Fin D → ℝ} (hΓx : ∀ i : Fin m, 0 ≤ Γx i)
    (hΓz : ∀ d : Fin D, 0 ≤ Γz d)
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    (k : Fin n) (s : Stage1EpigraphPoint m D n) :
    IsFeasibleMod113 x₀ xDev z₀ zDev (fun i ↦ symmBudgetSet L (Γx i))
      (fun d ↦ symmBudgetSet L (Γz d)) k s ↔
      IsFeasibleMod1015 Γx Γz x₀ xDev z₀ zDev k s := by
  rw [isFeasibleMod113_iff, isFeasibleMod1015_iff]
  constructor
  · rintro ⟨hw, ha, hx, hz, hb, haB, hlamSum, hp, hlam, hsM, hsI⟩
    obtain ⟨κx, μx, hκμx⟩ := forall_exists₂_iff_exists₂_forall.mp fun i ↦
      (symmBudget_neg_slack_iff (hΓx i) s.p (s.sMinus i) (x₀ i) s.lam (xDev i) k).mp (hx i)
    obtain ⟨κz, μz, hκμz⟩ := forall_exists₂_iff_exists₂_forall.mp fun d ↦
      (symmBudget_pos_slack_iff (hΓz d) s.p (s.sInt d) (z₀ d) s.lam (zDev d) k).mp (hz d)
    obtain ⟨κb, μb, hκμb⟩ := forall_exists₂_iff_exists₂_forall.mp fun d ↦
      (symmBudget_scalar_mul_sub_iff (hΓz d) (z₀ d k) (s.b d) (s.sInt d) (zDev d k)).mp (hb d)
    obtain ⟨κa, μa, hκμa⟩ := forall_exists₂_iff_exists₂_forall.mp fun i ↦
      (symmBudget_scalar_mul_sub_iff (hΓx i) (x₀ i k) (s.a i) (s.sMinus i) (xDev i k)).mp (haB i)
    refine ⟨κx, μx, κz, μz, κb, μb, κa, μa, ?_⟩
    rw [isFeasibleMod1015WithDuals_iff]
    exact ⟨hw, ha, fun i ↦ (hκμx i).2.2.2, fun i ℓ ↦ (hκμx i).2.2.1 ℓ,
      fun d ↦ (hκμz d).2.2.2, fun d ℓ ↦ (hκμz d).2.2.1 ℓ,
      fun d ↦ (hκμb d).2.2.2, fun d ℓ ↦ (hκμb d).2.2.1 ℓ,
      fun i ↦ (hκμa i).2.2.2, fun i ℓ ↦ (hκμa i).2.2.1 ℓ,
      hlamSum, hp, hlam, hsM, hsI,
      fun i ↦ (hκμx i).1, fun i ℓ ↦ (hκμx i).2.1 ℓ,
      fun d ↦ (hκμz d).1, fun d ℓ ↦ (hκμz d).2.1 ℓ,
      fun d ↦ (hκμb d).1, fun d ℓ ↦ (hκμb d).2.1 ℓ,
      fun i ↦ (hκμa i).1, fun i ℓ ↦ (hκμa i).2.1 ℓ⟩
  · rintro ⟨κx, μx, κz, μz, κb, μb, κa, μa, h⟩
    rw [isFeasibleMod1015WithDuals_iff] at h
    rcases h with ⟨hw, ha, hx1, hx2, hz1, hz2, hb1, hb2, ha1, ha2, hlamSum, hp, hlam, hsM, hsI,
      hκx, hμx, hκz, hμz, hκb, hμb, hκa, hμa⟩
    exact ⟨hw, ha,
      fun i ↦ (symmBudget_neg_slack_iff (hΓx i) s.p (s.sMinus i) (x₀ i) s.lam (xDev i) k).mpr
        ⟨κx i, μx i, hκx i, hμx i, hx2 i, hx1 i⟩,
      fun d ↦ (symmBudget_pos_slack_iff (hΓz d) s.p (s.sInt d) (z₀ d) s.lam (zDev d) k).mpr
        ⟨κz d, μz d, hκz d, hμz d, hz2 d, hz1 d⟩,
      fun d ↦ (symmBudget_scalar_mul_sub_iff (hΓz d) (z₀ d k) (s.b d) (s.sInt d) (zDev d k)).mpr
        ⟨κb d, μb d, hκb d, hμb d, hb2 d, hb1 d⟩,
      fun i ↦ (symmBudget_scalar_mul_sub_iff (hΓx i) (x₀ i k) (s.a i) (s.sMinus i) (xDev i k)).mpr
        ⟨κa i, μa i, hκa i, hμa i, ha2 i, ha1 i⟩,
      hlamSum, hp, hlam, hsM, hsI⟩

/-- Optimality equivalence between `mod1.13` under symmetric budgeted uncertainty sets and
`mod1.015`. -/
theorem mod1015_optimal_iff {m D n L : ℕ} {Γx : Fin m → ℝ} {Γz : Fin D → ℝ}
    (hΓx : ∀ i : Fin m, 0 ≤ Γx i) (hΓz : ∀ d : Fin D, 0 ≤ Γz d)
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    (k : Fin n) (s : Stage1EpigraphPoint m D n) :
    IsOptimalMod113 x₀ xDev z₀ zDev (fun i ↦ symmBudgetSet L (Γx i))
      (fun d ↦ symmBudgetSet L (Γz d)) k s ↔ IsOptimalMod1015 Γx Γz x₀ xDev z₀ zDev k s := by
  simp only [isOptimalMod113_iff, isOptimalMod1015_iff,
    isFeasibleMod113_symmBudget_iff_mod1015 hΓx hΓz]

/-- Self-evaluation feasibility with zero dual variables for Stage 1 Model `mod1.015`. -/
theorem isFeasibleMod1015WithDuals_selfEval {m D n L : ℕ} (Γx : Fin m → ℝ) (Γz : Fin D → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ) (k : Fin n) :
    IsFeasibleMod1015WithDuals Γx Γz x₀ xDev z₀ zDev k
      ⟨1, 1, fun j ↦ if j = k then 1 else 0, 0, 0, 0, 0⟩ 0 0 0 0 0 0 0 0 := by
  classical
  rw [isFeasibleMod1015WithDuals_iff]; dsimp only
  refine ⟨by simp, by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ ↦ by simp, by simp, zero_lt_one, fun _ ↦ by split_ifs <;> norm_num,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- Self-evaluation feasibility at `w = 1` for Stage 1 Model `mod1.015`. -/
theorem isFeasibleMod1015_selfEval {m D n L : ℕ} (Γx : Fin m → ℝ) (Γz : Fin D → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ) (k : Fin n) :
    IsFeasibleMod1015 Γx Γz x₀ xDev z₀ zDev k
      ⟨1, 1, fun j ↦ if j = k then 1 else 0, 0, 0, 0, 0⟩ :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, isFeasibleMod1015WithDuals_selfEval Γx Γz x₀ xDev z₀ zDev k⟩

/-- Stage 1 budgeted efficiency bound (`Thm.effi7`): every optimal solution of `mod1.015`
satisfies `1 ≤ s.w` and `stage1Eff s ∈ Set.Ioc 0 1`. -/
theorem thm_effi7 {m D n L : ℕ} {Γx : Fin m → ℝ} {Γz : Fin D → ℝ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage1EpigraphPoint m D n}
    (hs : IsOptimalMod1015 Γx Γz x₀ xDev z₀ zDev k s) :
    1 ≤ s.w ∧ stage1Eff s ∈ Set.Ioc 0 1 := by
  have hw : 1 ≤ s.w :=
    (isOptimalMod1015_iff.mp hs).2 _ (isFeasibleMod1015_selfEval Γx Γz x₀ xDev z₀ zDev k)
  rw [stage1Eff_def]
  exact ⟨hw, one_div_pos.mpr (by linarith), div_le_one_of_le₀ hw (by linarith)⟩

/-- Dual-explicit version of `Thm.effi7` for Stage 1 Model `mod1.015`. -/
theorem thm_effi7_withDuals {m D n L : ℕ} {Γx : Fin m → ℝ} {Γz : Fin D → ℝ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage1EpigraphPoint m D n}
    {κx : Fin m → ℝ} {μx : Fin m → Fin L → ℝ} {κz : Fin D → ℝ} {μz : Fin D → Fin L → ℝ}
    {κb : Fin D → ℝ} {μb : Fin D → Fin L → ℝ} {κa : Fin m → ℝ} {μa : Fin m → Fin L → ℝ}
    (hs : IsOptimalMod1015WithDuals Γx Γz x₀ xDev z₀ zDev k s κx μx κz μz κb μb κa μa) :
    1 ≤ s.w ∧ stage1Eff s ∈ Set.Ioc 0 1 := by
  have hw : 1 ≤ s.w :=
    (isOptimalMod1015WithDuals_iff.mp hs).2 _ (isFeasibleMod1015_selfEval Γx Γz x₀ xDev z₀ zDev k)
  rw [stage1Eff_def]
  exact ⟨hw, one_div_pos.mpr (by linarith), div_le_one_of_le₀ hw (by linarith)⟩

/-- At zero budgets `Γx = 0, Γz = 0`, Stage 1 robust feasibility `mod1.015` collapses to
deterministic Model `mod004` (`template.tex:821`). -/
theorem mod1015_zero_budget_iff_mod004 {m D n L : ℕ}
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) :
    IsFeasibleMod1015 0 0 x₀ xDev z₀ zDev k s ↔ IsFeasibleMod004 x₀ z₀ k s := by
  rw [← isFeasibleMod113_symmBudget_iff_mod1015 (Γx := 0) (Γz := 0)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl), isFeasibleMod113_iff, isFeasibleMod004_iff]
  simp only [Pi.zero_apply, symmBudgetSet_zero, Set.mem_singleton_iff, forall_eq, dotProduct_zero,
    add_zero]

/-- At zero budgets `Γx = 0, Γz = 0`, Stage 1 optimality in `mod1.015` collapses to `mod004`. -/
theorem isOptimalMod1015_zero_budget_iff_mod004 {m D n L : ℕ}
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) :
    IsOptimalMod1015 0 0 x₀ xDev z₀ zDev k s ↔ IsOptimalMod004 x₀ z₀ k s := by
  rw [isOptimalMod1015_iff, isOptimalMod004_iff, mod1015_zero_budget_iff_mod004 x₀ xDev z₀ zDev]
  exact and_congr_right fun _ ↦ forall_congr' fun s' ↦
    by rw [mod1015_zero_budget_iff_mod004 x₀ xDev z₀ zDev]

end Stage1Budget

/-! ### 2. Stage 2 Symmetric Budget Model (`mod1.0015`) and Efficiency (`Thm.effi8`) -/

section Stage2Budget

/-- Repaired feasibility predicate with explicit per-constraint dual variables for the Stage 2
symmetric budgeted model (`mod1.0015`). -/
def IsFeasibleMod10015WithDuals {D s₁ s₂ n L : ℕ}
    (Γz : Fin D → ℝ) (ΓD : Fin s₁ → ℝ) (ΓU : Fin s₂ → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n)
    (ϑz : Fin D → ℝ) (ηz : Fin D → Fin L → ℝ) (ϑD : Fin s₁ → ℝ) (ηD : Fin s₁ → Fin L → ℝ)
    (ϑU : Fin s₂ → ℝ) (ηU : Fin s₂ → Fin L → ℝ) (ϑ₁ : Fin s₁ → ℝ) (η₁ : Fin s₁ → Fin L → ℝ)
    (ϑ₂ : Fin s₂ → ℝ) (η₂ : Fin s₂ → Fin L → ℝ) (ϑ₃ : Fin D → ℝ) (η₃ : Fin D → Fin L → ℝ) :
    Prop :=
  s.w - s.p - ((∑ r₁, s.cDes r₁) + (∑ r₂, s.cUndes r₂)) / ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧
  s.p - (∑ d, s.b d) / (D : ℝ) ≤ 1 ∧
  (∀ d, -s.p * z₀ d k + (∑ j, z₀ d j * s.lam j) + s.sInt d + Γz d * ϑz d + ∑ ℓ, ηz d ℓ ≤ 0) ∧
  (∀ d ℓ, (∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ ≤ ϑz d + ηz d ℓ ∧
    -((∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ) ≤ ϑz d + ηz d ℓ) ∧
  (∀ r₁, s.p * yD₀ r₁ k - (∑ j, yD₀ r₁ j * s.lam j) + s.sDes r₁ + ΓD r₁ * ϑD r₁ +
    ∑ ℓ, ηD r₁ ℓ ≤ 0) ∧
  (∀ r₁ ℓ, s.p * yDDev r₁ k ℓ - (∑ j, yDDev r₁ j ℓ * s.lam j) ≤ ϑD r₁ + ηD r₁ ℓ ∧
    -(s.p * yDDev r₁ k ℓ - ∑ j, yDDev r₁ j ℓ * s.lam j) ≤ ϑD r₁ + ηD r₁ ℓ) ∧
  (∀ r₂, -s.p * yU₀ r₂ k + (∑ j, yU₀ r₂ j * s.lam j) + s.sUndes r₂ + ΓU r₂ * ϑU r₂ +
    ∑ ℓ, ηU r₂ ℓ ≤ 0) ∧
  (∀ r₂ ℓ, (∑ j, yUDev r₂ j ℓ * s.lam j) - s.p * yUDev r₂ k ℓ ≤ ϑU r₂ + ηU r₂ ℓ ∧
    -((∑ j, yUDev r₂ j ℓ * s.lam j) - s.p * yUDev r₂ k ℓ) ≤ ϑU r₂ + ηU r₂ ℓ) ∧
  s.p - ∑ j, s.lam j = 0 ∧
  (∀ r₁, yD₀ r₁ k * s.cDes r₁ + ΓD r₁ * ϑ₁ r₁ + (∑ ℓ, η₁ r₁ ℓ) - s.sDes r₁ ≤ 0) ∧
  (∀ r₁ ℓ, yDDev r₁ k ℓ * s.cDes r₁ ≤ ϑ₁ r₁ + η₁ r₁ ℓ ∧
    -(yDDev r₁ k ℓ * s.cDes r₁) ≤ ϑ₁ r₁ + η₁ r₁ ℓ) ∧
  (∀ r₂, yU₀ r₂ k * s.cUndes r₂ + ΓU r₂ * ϑ₂ r₂ + (∑ ℓ, η₂ r₂ ℓ) - s.sUndes r₂ ≤ 0) ∧
  (∀ r₂ ℓ, yUDev r₂ k ℓ * s.cUndes r₂ ≤ ϑ₂ r₂ + η₂ r₂ ℓ ∧
    -(yUDev r₂ k ℓ * s.cUndes r₂) ≤ ϑ₂ r₂ + η₂ r₂ ℓ) ∧
  (∀ d, z₀ d k * s.b d + Γz d * ϑ₃ d + (∑ ℓ, η₃ d ℓ) - s.sInt d ≤ 0) ∧
  (∀ d ℓ, zDev d k ℓ * s.b d ≤ ϑ₃ d + η₃ d ℓ ∧ -(zDev d k ℓ * s.b d) ≤ ϑ₃ d + η₃ d ℓ) ∧
  0 < s.p ∧ (∀ j, 0 ≤ s.lam j) ∧ (∀ d, 0 ≤ s.sInt d) ∧
  (∀ r₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂, 0 ≤ s.sUndes r₂) ∧
  (∀ d, 0 ≤ ϑz d) ∧ (∀ d ℓ, 0 ≤ ηz d ℓ) ∧ (∀ r₁, 0 ≤ ϑD r₁) ∧ (∀ r₁ ℓ, 0 ≤ ηD r₁ ℓ) ∧
  (∀ r₂, 0 ≤ ϑU r₂) ∧ (∀ r₂ ℓ, 0 ≤ ηU r₂ ℓ) ∧ (∀ r₁, 0 ≤ ϑ₁ r₁) ∧ (∀ r₁ ℓ, 0 ≤ η₁ r₁ ℓ) ∧
  (∀ r₂, 0 ≤ ϑ₂ r₂) ∧ (∀ r₂ ℓ, 0 ≤ η₂ r₂ ℓ) ∧ (∀ d, 0 ≤ ϑ₃ d) ∧ (∀ d ℓ, 0 ≤ η₃ d ℓ)

/-- Existentially projected feasibility for the repaired Stage 2 budgeted model (`mod1.0015`). -/
def IsFeasibleMod10015 {D s₁ s₂ n L : ℕ}
    (Γz : Fin D → ℝ) (ΓD : Fin s₁ → ℝ) (ΓU : Fin s₂ → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  ∃ ϑz ηz ϑD ηD ϑU ηU ϑ₁ η₁ ϑ₂ η₂ ϑ₃ η₃,
    IsFeasibleMod10015WithDuals Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s
      ϑz ηz ϑD ηD ϑU ηU ϑ₁ η₁ ϑ₂ η₂ ϑ₃ η₃

/-- Optimality predicate for the repaired Stage 2 budgeted model (`mod1.0015`). -/
def IsOptimalMod10015 {D s₁ s₂ n L : ℕ}
    (Γz : Fin D → ℝ) (ΓD : Fin s₁ → ℝ) (ΓU : Fin s₂ → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  IsFeasibleMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s ∧
    ∀ s', IsFeasibleMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s' → s'.w ≤ s.w

/-- Optimality predicate with explicit dual variables for Stage 2 Model `mod1.0015`. -/
def IsOptimalMod10015WithDuals {D s₁ s₂ n L : ℕ}
    (Γz : Fin D → ℝ) (ΓD : Fin s₁ → ℝ) (ΓU : Fin s₂ → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n)
    (ϑz : Fin D → ℝ) (ηz : Fin D → Fin L → ℝ) (ϑD : Fin s₁ → ℝ) (ηD : Fin s₁ → Fin L → ℝ)
    (ϑU : Fin s₂ → ℝ) (ηU : Fin s₂ → Fin L → ℝ) (ϑ₁ : Fin s₁ → ℝ) (η₁ : Fin s₁ → Fin L → ℝ)
    (ϑ₂ : Fin s₂ → ℝ) (η₂ : Fin s₂ → Fin L → ℝ) (ϑ₃ : Fin D → ℝ) (η₃ : Fin D → Fin L → ℝ) :
    Prop :=
  IsFeasibleMod10015WithDuals Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s
      ϑz ηz ϑD ηD ϑU ηU ϑ₁ η₁ ϑ₂ η₂ ϑ₃ η₃ ∧
    ∀ s', IsFeasibleMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s' → s'.w ≤ s.w

@[grind =] lemma isFeasibleMod10015WithDuals_iff {D s₁ s₂ n L : ℕ}
    {Γz : Fin D → ℝ} {ΓD : Fin s₁ → ℝ} {ΓU : Fin s₂ → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n}
    {ϑz : Fin D → ℝ} {ηz : Fin D → Fin L → ℝ} {ϑD : Fin s₁ → ℝ} {ηD : Fin s₁ → Fin L → ℝ}
    {ϑU : Fin s₂ → ℝ} {ηU : Fin s₂ → Fin L → ℝ} {ϑ₁ : Fin s₁ → ℝ} {η₁ : Fin s₁ → Fin L → ℝ}
    {ϑ₂ : Fin s₂ → ℝ} {η₂ : Fin s₂ → Fin L → ℝ} {ϑ₃ : Fin D → ℝ} {η₃ : Fin D → Fin L → ℝ} :
    IsFeasibleMod10015WithDuals Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s
      ϑz ηz ϑD ηD ϑU ηU ϑ₁ η₁ ϑ₂ η₂ ϑ₃ η₃ ↔
      s.w - s.p - ((∑ r₁, s.cDes r₁) + (∑ r₂, s.cUndes r₂)) / ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧
      s.p - (∑ d, s.b d) / (D : ℝ) ≤ 1 ∧
      (∀ d, -s.p * z₀ d k + (∑ j, z₀ d j * s.lam j) + s.sInt d + Γz d * ϑz d +
        ∑ ℓ, ηz d ℓ ≤ 0) ∧
      (∀ d ℓ, (∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ ≤ ϑz d + ηz d ℓ ∧
        -((∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ) ≤ ϑz d + ηz d ℓ) ∧
      (∀ r₁, s.p * yD₀ r₁ k - (∑ j, yD₀ r₁ j * s.lam j) + s.sDes r₁ + ΓD r₁ * ϑD r₁ +
        ∑ ℓ, ηD r₁ ℓ ≤ 0) ∧
      (∀ r₁ ℓ, s.p * yDDev r₁ k ℓ - (∑ j, yDDev r₁ j ℓ * s.lam j) ≤ ϑD r₁ + ηD r₁ ℓ ∧
        -(s.p * yDDev r₁ k ℓ - ∑ j, yDDev r₁ j ℓ * s.lam j) ≤ ϑD r₁ + ηD r₁ ℓ) ∧
      (∀ r₂, -s.p * yU₀ r₂ k + (∑ j, yU₀ r₂ j * s.lam j) + s.sUndes r₂ + ΓU r₂ * ϑU r₂ +
        ∑ ℓ, ηU r₂ ℓ ≤ 0) ∧
      (∀ r₂ ℓ, (∑ j, yUDev r₂ j ℓ * s.lam j) - s.p * yUDev r₂ k ℓ ≤ ϑU r₂ + ηU r₂ ℓ ∧
        -((∑ j, yUDev r₂ j ℓ * s.lam j) - s.p * yUDev r₂ k ℓ) ≤ ϑU r₂ + ηU r₂ ℓ) ∧
      s.p - ∑ j, s.lam j = 0 ∧
      (∀ r₁, yD₀ r₁ k * s.cDes r₁ + ΓD r₁ * ϑ₁ r₁ + (∑ ℓ, η₁ r₁ ℓ) - s.sDes r₁ ≤ 0) ∧
      (∀ r₁ ℓ, yDDev r₁ k ℓ * s.cDes r₁ ≤ ϑ₁ r₁ + η₁ r₁ ℓ ∧
        -(yDDev r₁ k ℓ * s.cDes r₁) ≤ ϑ₁ r₁ + η₁ r₁ ℓ) ∧
      (∀ r₂, yU₀ r₂ k * s.cUndes r₂ + ΓU r₂ * ϑ₂ r₂ + (∑ ℓ, η₂ r₂ ℓ) - s.sUndes r₂ ≤ 0) ∧
      (∀ r₂ ℓ, yUDev r₂ k ℓ * s.cUndes r₂ ≤ ϑ₂ r₂ + η₂ r₂ ℓ ∧
        -(yUDev r₂ k ℓ * s.cUndes r₂) ≤ ϑ₂ r₂ + η₂ r₂ ℓ) ∧
      (∀ d, z₀ d k * s.b d + Γz d * ϑ₃ d + (∑ ℓ, η₃ d ℓ) - s.sInt d ≤ 0) ∧
      (∀ d ℓ, zDev d k ℓ * s.b d ≤ ϑ₃ d + η₃ d ℓ ∧ -(zDev d k ℓ * s.b d) ≤ ϑ₃ d + η₃ d ℓ) ∧
      0 < s.p ∧ (∀ j, 0 ≤ s.lam j) ∧ (∀ d, 0 ≤ s.sInt d) ∧
      (∀ r₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂, 0 ≤ s.sUndes r₂) ∧
      (∀ d, 0 ≤ ϑz d) ∧ (∀ d ℓ, 0 ≤ ηz d ℓ) ∧ (∀ r₁, 0 ≤ ϑD r₁) ∧ (∀ r₁ ℓ, 0 ≤ ηD r₁ ℓ) ∧
      (∀ r₂, 0 ≤ ϑU r₂) ∧ (∀ r₂ ℓ, 0 ≤ ηU r₂ ℓ) ∧ (∀ r₁, 0 ≤ ϑ₁ r₁) ∧ (∀ r₁ ℓ, 0 ≤ η₁ r₁ ℓ) ∧
      (∀ r₂, 0 ≤ ϑ₂ r₂) ∧ (∀ r₂ ℓ, 0 ≤ η₂ r₂ ℓ) ∧ (∀ d, 0 ≤ ϑ₃ d) ∧
      (∀ d ℓ, 0 ≤ η₃ d ℓ) := Iff.rfl

@[simp, grind =] lemma isFeasibleMod10015_iff {D s₁ s₂ n L : ℕ}
    {Γz : Fin D → ℝ} {ΓD : Fin s₁ → ℝ} {ΓU : Fin s₂ → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n} :
    IsFeasibleMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s ↔
      ∃ ϑz ηz ϑD ηD ϑU ηU ϑ₁ η₁ ϑ₂ η₂ ϑ₃ η₃,
        IsFeasibleMod10015WithDuals Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s
          ϑz ηz ϑD ηD ϑU ηU ϑ₁ η₁ ϑ₂ η₂ ϑ₃ η₃ := Iff.rfl

lemma isOptimalMod10015_iff {D s₁ s₂ n L : ℕ}
    {Γz : Fin D → ℝ} {ΓD : Fin s₁ → ℝ} {ΓU : Fin s₂ → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n} :
    IsOptimalMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s ↔
      IsFeasibleMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s ∧
        ∀ s', IsFeasibleMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s' →
          s'.w ≤ s.w := Iff.rfl

lemma isOptimalMod10015WithDuals_iff {D s₁ s₂ n L : ℕ}
    {Γz : Fin D → ℝ} {ΓD : Fin s₁ → ℝ} {ΓU : Fin s₂ → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n}
    {ϑz : Fin D → ℝ} {ηz : Fin D → Fin L → ℝ} {ϑD : Fin s₁ → ℝ} {ηD : Fin s₁ → Fin L → ℝ}
    {ϑU : Fin s₂ → ℝ} {ηU : Fin s₂ → Fin L → ℝ} {ϑ₁ : Fin s₁ → ℝ} {η₁ : Fin s₁ → Fin L → ℝ}
    {ϑ₂ : Fin s₂ → ℝ} {η₂ : Fin s₂ → Fin L → ℝ} {ϑ₃ : Fin D → ℝ} {η₃ : Fin D → Fin L → ℝ} :
    IsOptimalMod10015WithDuals Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s
      ϑz ηz ϑD ηD ϑU ηU ϑ₁ η₁ ϑ₂ η₂ ϑ₃ η₃ ↔
      IsFeasibleMod10015WithDuals Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s
        ϑz ηz ϑD ηD ϑU ηU ϑ₁ η₁ ϑ₂ η₂ ϑ₃ η₃ ∧
      ∀ s', IsFeasibleMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s' → s'.w ≤ s.w := Iff.rfl

/-- Constraint-by-constraint robust counterpart equivalence between `IsFeasibleRobustStage2`
under symmetric budgeted uncertainty sets and repaired `IsFeasibleMod10015`. -/
theorem isFeasibleRobustStage2_symmBudget_iff_mod10015 {D s₁ s₂ n L : ℕ}
    {Γz : Fin D → ℝ} {ΓD : Fin s₁ → ℝ} {ΓU : Fin s₂ → ℝ}
    (hΓz : ∀ d : Fin D, 0 ≤ Γz d) (hΓD : ∀ r₁ : Fin s₁, 0 ≤ ΓD r₁)
    (hΓU : ∀ r₂ : Fin s₂, 0 ≤ ΓU r₂)
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) :
    IsFeasibleRobustStage2 z₀ zDev yD₀ yDDev yU₀ yUDev
      (fun d ↦ symmBudgetSet L (Γz d)) (fun r₁ ↦ symmBudgetSet L (ΓD r₁))
      (fun r₂ ↦ symmBudgetSet L (ΓU r₂)) k s ↔
      IsFeasibleMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s := by
  have hflip (a₀ : Fin n → ℝ) (aDev : Fin n → Fin L → ℝ) (c : ℝ) (ζ : Fin L → ℝ) :
      -(s.p * (a₀ k + aDev k ⬝ᵥ ζ)) + (∑ j, (a₀ j + aDev j ⬝ᵥ ζ) * s.lam j) + c =
        -(s.p * (a₀ k + aDev k ⬝ᵥ ζ) - (∑ j, (a₀ j + aDev j ⬝ᵥ ζ) * s.lam j) - c) := by ring
  rw [isFeasibleRobustStage2_iff, isFeasibleMod10015_iff]
  constructor
  · rintro ⟨hw, hb, hz, hD, hU, hlamSum, hcD, hcU, hbb, hp, hlam, hsI, hsD, hsU⟩
    obtain ⟨ϑz, ηz, hϑηz⟩ := forall_exists₂_iff_exists₂_forall.mp fun d ↦
      (symmBudget_neg_slack_iff (hΓz d) s.p (s.sInt d) (z₀ d) s.lam (zDev d) k).mp
        (by simpa only [hflip] using hz d)
    obtain ⟨ϑD, ηD, hϑηD⟩ := forall_exists₂_iff_exists₂_forall.mp fun r₁ ↦
      (symmBudget_pos_slack_iff (hΓD r₁) s.p (s.sDes r₁) (yD₀ r₁) s.lam (yDDev r₁) k).mp (hD r₁)
    obtain ⟨ϑU, ηU, hϑηU⟩ := forall_exists₂_iff_exists₂_forall.mp fun r₂ ↦
      (symmBudget_neg_slack_iff (hΓU r₂) s.p (s.sUndes r₂) (yU₀ r₂) s.lam (yUDev r₂) k).mp
        (by simpa only [hflip] using hU r₂)
    obtain ⟨ϑ₁, η₁, hϑη₁⟩ := forall_exists₂_iff_exists₂_forall.mp fun r₁ ↦
      (symmBudget_scalar_mul_sub_iff (hΓD r₁) (yD₀ r₁ k) (s.cDes r₁) (s.sDes r₁)
        (yDDev r₁ k)).mp (hcD r₁)
    obtain ⟨ϑ₂, η₂, hϑη₂⟩ := forall_exists₂_iff_exists₂_forall.mp fun r₂ ↦
      (symmBudget_scalar_mul_sub_iff (hΓU r₂) (yU₀ r₂ k) (s.cUndes r₂) (s.sUndes r₂)
        (yUDev r₂ k)).mp (hcU r₂)
    obtain ⟨ϑ₃, η₃, hϑη₃⟩ := forall_exists₂_iff_exists₂_forall.mp fun d ↦
      (symmBudget_scalar_mul_sub_iff (hΓz d) (z₀ d k) (s.b d) (s.sInt d) (zDev d k)).mp (hbb d)
    refine ⟨ϑz, ηz, ϑD, ηD, ϑU, ηU, ϑ₁, η₁, ϑ₂, η₂, ϑ₃, η₃, ?_⟩
    rw [isFeasibleMod10015WithDuals_iff]
    exact ⟨hw, hb, fun d ↦ (hϑηz d).2.2.2, fun d ℓ ↦ (hϑηz d).2.2.1 ℓ,
      fun r₁ ↦ (hϑηD r₁).2.2.2, fun r₁ ℓ ↦ (hϑηD r₁).2.2.1 ℓ,
      fun r₂ ↦ (hϑηU r₂).2.2.2, fun r₂ ℓ ↦ (hϑηU r₂).2.2.1 ℓ, hlamSum,
      fun r₁ ↦ (hϑη₁ r₁).2.2.2, fun r₁ ℓ ↦ (hϑη₁ r₁).2.2.1 ℓ,
      fun r₂ ↦ (hϑη₂ r₂).2.2.2, fun r₂ ℓ ↦ (hϑη₂ r₂).2.2.1 ℓ,
      fun d ↦ (hϑη₃ d).2.2.2, fun d ℓ ↦ (hϑη₃ d).2.2.1 ℓ, hp, hlam, hsI, hsD, hsU,
      fun d ↦ (hϑηz d).1, fun d ℓ ↦ (hϑηz d).2.1 ℓ,
      fun r₁ ↦ (hϑηD r₁).1, fun r₁ ℓ ↦ (hϑηD r₁).2.1 ℓ,
      fun r₂ ↦ (hϑηU r₂).1, fun r₂ ℓ ↦ (hϑηU r₂).2.1 ℓ,
      fun r₁ ↦ (hϑη₁ r₁).1, fun r₁ ℓ ↦ (hϑη₁ r₁).2.1 ℓ,
      fun r₂ ↦ (hϑη₂ r₂).1, fun r₂ ℓ ↦ (hϑη₂ r₂).2.1 ℓ,
      fun d ↦ (hϑη₃ d).1, fun d ℓ ↦ (hϑη₃ d).2.1 ℓ⟩
  · rintro ⟨ϑz, ηz, ϑD, ηD, ϑU, ηU, ϑ₁, η₁, ϑ₂, η₂, ϑ₃, η₃, h⟩
    rw [isFeasibleMod10015WithDuals_iff] at h
    rcases h with ⟨hw, hb, hz1, hz2, hD1, hD2, hU1, hU2, hlamSum, hcD1, hcD2, hcU1, hcU2,
      hb1, hb2, hp, hlam, hsI, hsD, hsU, hϑz, hηz, hϑD, hηD, hϑU, hηU, hϑ₁, hη₁, hϑ₂, hη₂,
      hϑ₃, hη₃⟩
    exact ⟨hw, hb,
      fun d ↦ by
        simp only [hflip]
        exact (symmBudget_neg_slack_iff (hΓz d) s.p (s.sInt d) (z₀ d) s.lam (zDev d) k).mpr
          ⟨ϑz d, ηz d, hϑz d, hηz d, hz2 d, hz1 d⟩,
      fun r₁ ↦ (symmBudget_pos_slack_iff (hΓD r₁) s.p (s.sDes r₁) (yD₀ r₁) s.lam (yDDev r₁) k).mpr
        ⟨ϑD r₁, ηD r₁, hϑD r₁, hηD r₁, hD2 r₁, hD1 r₁⟩,
      fun r₂ ↦ by
        simp only [hflip]
        exact (symmBudget_neg_slack_iff (hΓU r₂) s.p (s.sUndes r₂) (yU₀ r₂)
          s.lam (yUDev r₂) k).mpr ⟨ϑU r₂, ηU r₂, hϑU r₂, hηU r₂, hU2 r₂, hU1 r₂⟩,
      hlamSum,
      fun r₁ ↦ (symmBudget_scalar_mul_sub_iff (hΓD r₁) (yD₀ r₁ k) (s.cDes r₁) (s.sDes r₁)
        (yDDev r₁ k)).mpr ⟨ϑ₁ r₁, η₁ r₁, hϑ₁ r₁, hη₁ r₁, hcD2 r₁, hcD1 r₁⟩,
      fun r₂ ↦ (symmBudget_scalar_mul_sub_iff (hΓU r₂) (yU₀ r₂ k) (s.cUndes r₂) (s.sUndes r₂)
        (yUDev r₂ k)).mpr ⟨ϑ₂ r₂, η₂ r₂, hϑ₂ r₂, hη₂ r₂, hcU2 r₂, hcU1 r₂⟩,
      fun d ↦ (symmBudget_scalar_mul_sub_iff (hΓz d) (z₀ d k) (s.b d) (s.sInt d) (zDev d k)).mpr
        ⟨ϑ₃ d, η₃ d, hϑ₃ d, hη₃ d, hb2 d, hb1 d⟩,
      hp, hlam, hsI, hsD, hsU⟩

/-- Optimality equivalence between robust Stage 2 under symmetric budgeted uncertainty sets and
repaired `mod1.0015`. -/
theorem mod10015_optimal_iff {D s₁ s₂ n L : ℕ}
    {Γz : Fin D → ℝ} {ΓD : Fin s₁ → ℝ} {ΓU : Fin s₂ → ℝ}
    (hΓz : ∀ d : Fin D, 0 ≤ Γz d) (hΓD : ∀ r₁ : Fin s₁, 0 ≤ ΓD r₁)
    (hΓU : ∀ r₂ : Fin s₂, 0 ≤ ΓU r₂)
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) :
    IsOptimalRobustStage2 z₀ zDev yD₀ yDDev yU₀ yUDev
      (fun d ↦ symmBudgetSet L (Γz d)) (fun r₁ ↦ symmBudgetSet L (ΓD r₁))
      (fun r₂ ↦ symmBudgetSet L (ΓU r₂)) k s ↔
      IsOptimalMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s := by
  simp only [isOptimalRobustStage2_iff, isOptimalMod10015_iff,
    isFeasibleRobustStage2_symmBudget_iff_mod10015 hΓz hΓD hΓU]

/-- Self-evaluation feasibility with zero dual variables for Stage 2 Model `mod1.0015`. -/
theorem isFeasibleMod10015WithDuals_selfEval {D s₁ s₂ n L : ℕ}
    (Γz : Fin D → ℝ) (ΓD : Fin s₁ → ℝ) (ΓU : Fin s₂ → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ) (k : Fin n) :
    IsFeasibleMod10015WithDuals Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k
      ⟨1, 1, fun j ↦ if j = k then 1 else 0, 0, 0, 0, 0, 0, 0⟩
      0 0 0 0 0 0 0 0 0 0 0 0 := by
  classical
  rw [isFeasibleMod10015WithDuals_iff]; dsimp only
  refine ⟨by simp, by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, by simp, fun _ ↦ by simp,
    fun _ _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ ↦ by simp, zero_lt_one, fun _ ↦ by split_ifs <;> norm_num,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl,
    fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩

/-- Self-evaluation feasibility at `w = 1` for Stage 2 Model `mod1.0015`. -/
theorem isFeasibleMod10015_selfEval {D s₁ s₂ n L : ℕ}
    (Γz : Fin D → ℝ) (ΓD : Fin s₁ → ℝ) (ΓU : Fin s₂ → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ) (k : Fin n) :
    IsFeasibleMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k
      ⟨1, 1, fun j ↦ if j = k then 1 else 0, 0, 0, 0, 0, 0, 0⟩ :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    isFeasibleMod10015WithDuals_selfEval Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k⟩

/-- Stage 2 budgeted efficiency bound (`Thm.effi8`): every optimal solution of `mod1.0015`
satisfies `1 ≤ s.w` and `stage2Eff s ∈ Set.Ioc 0 1`. -/
theorem thm_effi8 {D s₁ s₂ n L : ℕ}
    {Γz : Fin D → ℝ} {ΓD : Fin s₁ → ℝ} {ΓU : Fin s₂ → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n}
    (hs : IsOptimalMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s) :
    1 ≤ s.w ∧ stage2Eff s ∈ Set.Ioc 0 1 := by
  have hw : 1 ≤ s.w := (isOptimalMod10015_iff.mp hs).2 _
    (isFeasibleMod10015_selfEval Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k)
  rw [stage2Eff_def]
  exact ⟨hw, one_div_pos.mpr (by linarith), div_le_one_of_le₀ hw (by linarith)⟩

/-- Dual-explicit version of `Thm.effi8` for Stage 2 Model `mod1.0015`. -/
theorem thm_effi8_withDuals {D s₁ s₂ n L : ℕ}
    {Γz : Fin D → ℝ} {ΓD : Fin s₁ → ℝ} {ΓU : Fin s₂ → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n}
    {ϑz : Fin D → ℝ} {ηz : Fin D → Fin L → ℝ} {ϑD : Fin s₁ → ℝ} {ηD : Fin s₁ → Fin L → ℝ}
    {ϑU : Fin s₂ → ℝ} {ηU : Fin s₂ → Fin L → ℝ} {ϑ₁ : Fin s₁ → ℝ} {η₁ : Fin s₁ → Fin L → ℝ}
    {ϑ₂ : Fin s₂ → ℝ} {η₂ : Fin s₂ → Fin L → ℝ} {ϑ₃ : Fin D → ℝ} {η₃ : Fin D → Fin L → ℝ}
    (hs : IsOptimalMod10015WithDuals Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s
      ϑz ηz ϑD ηD ϑU ηU ϑ₁ η₁ ϑ₂ η₂ ϑ₃ η₃) :
    1 ≤ s.w ∧ stage2Eff s ∈ Set.Ioc 0 1 := by
  have hw : 1 ≤ s.w := (isOptimalMod10015WithDuals_iff.mp hs).2 _
    (isFeasibleMod10015_selfEval Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k)
  rw [stage2Eff_def]
  exact ⟨hw, one_div_pos.mpr (by linarith), div_le_one_of_le₀ hw (by linarith)⟩

/-- Overall efficiency in budget perturbation equals `1` if and only if both stage efficiencies
equal `1` (repairing the line-885 typo repeating `E_k^{2*} = 1` twice). -/
theorem budget_overallEff_eq_one_iff {e1 e2 : ℝ}
    (he1 : e1 ∈ Set.Ioc 0 1) (he2 : e2 ∈ Set.Ioc 0 1) :
    overallEff e1 e2 = 1 ↔ e1 = 1 ∧ e2 = 1 := by
  rw [overallEff_def]
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
  have h1 : 1 ≤ e1 := by nlinarith [he1.1, he2.1, he2.2]
  have h2 : 1 ≤ e2 := by nlinarith [he1.1, he1.2, he2.1]
  exact ⟨le_antisymm he1.2 h1, le_antisymm he2.2 h2⟩

/-- At zero budgets `Γz = 0, ΓD = 0, ΓU = 0`, Stage 2 robust feasibility `mod1.0015` collapses to
deterministic Model `09`. -/
theorem mod10015_zero_budget_iff_mod09 {D s₁ s₂ n L : ℕ}
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) :
    IsFeasibleMod10015 0 0 0 z₀ zDev yD₀ yDDev yU₀ yUDev k s ↔
      IsFeasibleMod09 z₀ yD₀ yU₀ k s := by
  rw [← isFeasibleRobustStage2_symmBudget_iff_mod10015 (Γz := 0) (ΓD := 0) (ΓU := 0)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl),
    isFeasibleRobustStage2_iff, isFeasibleMod09_iff]
  simp only [Pi.zero_apply, symmBudgetSet_zero, Set.mem_singleton_iff, forall_eq, dotProduct_zero,
    add_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (forall_congr' fun d ↦ ?_) Iff.rfl
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At zero budgets, Stage 2 optimality in `mod1.0015` collapses to deterministic Model `09`. -/
theorem isOptimalMod10015_zero_budget_iff_mod09 {D s₁ s₂ n L : ℕ}
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) :
    IsOptimalMod10015 0 0 0 z₀ zDev yD₀ yDDev yU₀ yUDev k s ↔ IsOptimalMod09 z₀ yD₀ yU₀ k s := by
  rw [isOptimalMod10015_iff, isOptimalMod09_iff,
    mod10015_zero_budget_iff_mod09 z₀ zDev yD₀ yDDev yU₀ yUDev]
  exact and_congr_right fun _ ↦ forall_congr' fun s' ↦
    by rw [mod10015_zero_budget_iff_mod09 z₀ zDev yD₀ yDDev yU₀ yUDev]

end Stage2Budget

/-! ### 3. Literal Errata Counterexamples and Non-Degenerate `Fin 2` Witness -/

section ErrataAndWitness

/-- One-sided Stage 1 budgeted model omitting `-c_ℓ ≤ κ + μ_ℓ` (`template.tex:829-833`), while
retaining `Γ` multipliers on all dual blocks. -/
def IsFeasibleMod1015OneSided {m D n L : ℕ} (Γx : Fin m → ℝ) (Γz : Fin D → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) : Prop :=
  ∃ (κx : Fin m → ℝ) (μx : Fin m → Fin L → ℝ) (κz : Fin D → ℝ) (μz : Fin D → Fin L → ℝ)
    (κb : Fin D → ℝ) (μb : Fin D → Fin L → ℝ) (κa : Fin m → ℝ) (μa : Fin m → Fin L → ℝ),
    s.w - s.p - (∑ d, s.b d) / (D : ℝ) ≤ 0 ∧ s.p - (∑ i, s.a i) / (m : ℝ) ≤ 1 ∧
    (∀ i, -s.p * x₀ i k + (∑ j, x₀ i j * s.lam j) + s.sMinus i + Γx i * κx i +
      ∑ ℓ, μx i ℓ ≤ 0) ∧
    (∀ i ℓ, (∑ j, xDev i j ℓ * s.lam j) - s.p * xDev i k ℓ ≤ κx i + μx i ℓ) ∧
    (∀ d, s.p * z₀ d k - (∑ j, z₀ d j * s.lam j) + s.sInt d + Γz d * κz d + ∑ ℓ, μz d ℓ ≤ 0) ∧
    (∀ d ℓ, s.p * zDev d k ℓ - (∑ j, zDev d j ℓ * s.lam j) ≤ κz d + μz d ℓ) ∧
    (∀ d, z₀ d k * s.b d + Γz d * κb d + (∑ ℓ, μb d ℓ) - s.sInt d ≤ 0) ∧
    (∀ d ℓ, zDev d k ℓ * s.b d ≤ κb d + μb d ℓ) ∧
    (∀ i, x₀ i k * s.a i + Γx i * κa i + (∑ ℓ, μa i ℓ) - s.sMinus i ≤ 0) ∧
    (∀ i ℓ, xDev i k ℓ * s.a i ≤ κa i + μa i ℓ) ∧
    s.p - ∑ j, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j, 0 ≤ s.lam j) ∧
    (∀ i, 0 ≤ s.sMinus i) ∧ (∀ d, 0 ≤ s.sInt d) ∧
    (∀ i, 0 ≤ κx i) ∧ (∀ i ℓ, 0 ≤ μx i ℓ) ∧ (∀ d, 0 ≤ κz d) ∧ (∀ d ℓ, 0 ≤ μz d ℓ) ∧
    (∀ d, 0 ≤ κb d) ∧ (∀ d ℓ, 0 ≤ μb d ℓ) ∧ (∀ i, 0 ≤ κa i) ∧ (∀ i ℓ, 0 ≤ μa i ℓ)

/-- Omitting the negative-sign dual constraints `-c_ℓ ≤ κ + μ_ℓ` (`template.tex:829-833`)
breaks soundness: positive-data `s` is feasible in `IsFeasibleMod1015OneSided` yet infeasible in
`IsFeasibleMod113`. -/
theorem exists_mod1015_oneSided_unsound :
    ∃ (Γx Γz : Fin 1 → ℝ) (x₀ : Matrix (Fin 1) (Fin 2) ℝ) (xDev : Fin 1 → Fin 2 → Fin 1 → ℝ)
      (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 1 → ℝ)
      (k : Fin 2) (s : Stage1EpigraphPoint 1 1 2),
      (∀ i, 0 ≤ Γx i) ∧ (∀ d, 0 ≤ Γz d) ∧ (∀ i j, 0 < x₀ i j) ∧ (∀ d j, 0 < z₀ d j) ∧
      (∀ i j ℓ, xDev i j ℓ ≠ 0) ∧ (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧
      IsFeasibleMod1015OneSided Γx Γz x₀ xDev z₀ zDev k s ∧
      ¬ IsFeasibleMod113 x₀ xDev z₀ zDev (fun i ↦ symmBudgetSet 1 (Γx i))
        (fun d ↦ symmBudgetSet 1 (Γz d)) k s := by
  let x₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![4, 2]]
  let xDev : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ j _ ↦ if j = 0 then 1 else 1 / 2
  let z₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let zDev : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let s : Stage1EpigraphPoint 1 1 2 := ⟨1, 1, ![0, 1], ![2], ![0], ![0], ![0]⟩
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, x₀, xDev, z₀, zDev, 0, s,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    fun i j ↦ by fin_cases i; fin_cases j <;> norm_num [x₀],
    fun d j ↦ by fin_cases d; fin_cases j <;> norm_num [z₀],
    fun i j ℓ ↦ by fin_cases j <;> simp [xDev],
    fun _ _ _ ↦ by norm_num [zDev], ?_, ?_⟩
  · refine ⟨0, 0, 0, 0, 0, 0, 0, 0, by norm_num [s], by norm_num [s], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, by simp [s], zero_lt_one, fun j ↦ by fin_cases j <;> norm_num [s],
      fun i ↦ by fin_cases i; norm_num [s], fun d ↦ by fin_cases d; norm_num [s],
      fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩ <;>
      simp [s, x₀, xDev, z₀, zDev, Fin.sum_univ_two] <;> norm_num
  · intro hs
    rw [isFeasibleMod113_iff] at hs
    have h0 := hs.2.2.1 0 (fun _ ↦ -1) (by rw [mem_symmBudgetSet_iff]; simp)
    simp [s, x₀, xDev, dotProduct] at h0
    linarith

/-- Two-sided Stage 1 budgeted model reproducing literal `template.tex:830, 833` by omitting
the `Γz` and `Γx` multipliers on the `b` and `a` ratio-bound dual terms. -/
def IsFeasibleMod1015MissingGamma {m D n L : ℕ} (Γx : Fin m → ℝ) (Γz : Fin D → ℝ)
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) : Prop :=
  ∃ (κx : Fin m → ℝ) (μx : Fin m → Fin L → ℝ) (κz : Fin D → ℝ) (μz : Fin D → Fin L → ℝ)
    (κb : Fin D → ℝ) (μb : Fin D → Fin L → ℝ) (κa : Fin m → ℝ) (μa : Fin m → Fin L → ℝ),
    s.w - s.p - (∑ d, s.b d) / (D : ℝ) ≤ 0 ∧ s.p - (∑ i, s.a i) / (m : ℝ) ≤ 1 ∧
    (∀ i, -s.p * x₀ i k + (∑ j, x₀ i j * s.lam j) + s.sMinus i + Γx i * κx i +
      ∑ ℓ, μx i ℓ ≤ 0) ∧
    (∀ i ℓ, (∑ j, xDev i j ℓ * s.lam j) - s.p * xDev i k ℓ ≤ κx i + μx i ℓ ∧
      -((∑ j, xDev i j ℓ * s.lam j) - s.p * xDev i k ℓ) ≤ κx i + μx i ℓ) ∧
    (∀ d, s.p * z₀ d k - (∑ j, z₀ d j * s.lam j) + s.sInt d + Γz d * κz d + ∑ ℓ, μz d ℓ ≤ 0) ∧
    (∀ d ℓ, s.p * zDev d k ℓ - (∑ j, zDev d j ℓ * s.lam j) ≤ κz d + μz d ℓ ∧
      -(s.p * zDev d k ℓ - ∑ j, zDev d j ℓ * s.lam j) ≤ κz d + μz d ℓ) ∧
    (∀ d, z₀ d k * s.b d + κb d + (∑ ℓ, μb d ℓ) - s.sInt d ≤ 0) ∧
    (∀ d ℓ, zDev d k ℓ * s.b d ≤ κb d + μb d ℓ ∧ -(zDev d k ℓ * s.b d) ≤ κb d + μb d ℓ) ∧
    (∀ i, x₀ i k * s.a i + κa i + (∑ ℓ, μa i ℓ) - s.sMinus i ≤ 0) ∧
    (∀ i ℓ, xDev i k ℓ * s.a i ≤ κa i + μa i ℓ ∧ -(xDev i k ℓ * s.a i) ≤ κa i + μa i ℓ) ∧
    s.p - ∑ j, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j, 0 ≤ s.lam j) ∧
    (∀ i, 0 ≤ s.sMinus i) ∧ (∀ d, 0 ≤ s.sInt d) ∧
    (∀ i, 0 ≤ κx i) ∧ (∀ i ℓ, 0 ≤ μx i ℓ) ∧ (∀ d, 0 ≤ κz d) ∧ (∀ d ℓ, 0 ≤ μz d ℓ) ∧
    (∀ d, 0 ≤ κb d) ∧ (∀ d ℓ, 0 ≤ μb d ℓ) ∧ (∀ i, 0 ≤ κa i) ∧ (∀ i ℓ, 0 ≤ μa i ℓ)

/-- Omitting the `Γ` multipliers in `template.tex:830, 833` breaks equivalence with `mod1.13` at
`Γ = 0`: a zero-budget feasible solution of `mod1.13` violates `IsFeasibleMod1015MissingGamma`. -/
theorem exists_mod1015_missing_gamma_breaks_equiv :
    ∃ (x₀ : Matrix (Fin 1) (Fin 2) ℝ) (xDev : Fin 1 → Fin 2 → Fin 1 → ℝ)
      (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 1 → ℝ)
      (k : Fin 2) (s : Stage1EpigraphPoint 1 1 2),
      (∀ i j, 0 < x₀ i j) ∧ (∀ d j, 0 < z₀ d j) ∧
      (∀ i j ℓ, xDev i j ℓ ≠ 0) ∧ (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧
      IsFeasibleMod113 x₀ xDev z₀ zDev (fun _ ↦ symmBudgetSet 1 0)
        (fun _ ↦ symmBudgetSet 1 0) k s ∧
      ¬ IsFeasibleMod1015MissingGamma 0 0 x₀ xDev z₀ zDev k s := by
  let x₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![4, 2]]
  let xDev : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let z₀ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let zDev : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let s : Stage1EpigraphPoint 1 1 2 := ⟨1, 1, ![0, 1], ![2], ![0], ![1 / 2], ![0]⟩
  refine ⟨x₀, xDev, z₀, zDev, 0, s,
    fun i j ↦ by fin_cases i; fin_cases j <;> norm_num [x₀],
    fun d j ↦ by fin_cases d; fin_cases j <;> norm_num [z₀],
    fun _ _ _ ↦ by norm_num [xDev], fun _ _ _ ↦ by norm_num [zDev], ?_, ?_⟩
  · rw [isFeasibleMod113_iff]
    simp only [symmBudgetSet_zero, Set.mem_singleton_iff, forall_eq, dotProduct_zero, add_zero]
    refine ⟨by norm_num [s], by norm_num [s], ?_, ?_, ?_, ?_, by simp [s], zero_lt_one,
      fun j ↦ by fin_cases j <;> norm_num [s], fun i ↦ by fin_cases i; norm_num [s],
      fun d ↦ by fin_cases d; norm_num [s]⟩ <;>
      simp [s, x₀, z₀, Fin.sum_univ_two] <;> norm_num
  · rintro ⟨_, _, _, _, _, _, κa, μa, _, _, _, _, _, _, _, _, ha1, ha2, _, _, _, _, _,
      _, _, _, _, _, _, hκa, hμa⟩
    have h1 := ha1 0; have h2 := (ha2 0 0).1
    have h3 := hκa 0; have h4 := hμa 0 0
    simp [s, x₀, xDev] at h1 h2
    linarith

/-- Literal Stage 2 budgeted model from `template.tex:861, 875` (`-` sign on `cUndes` and
`s.lam j = 0`). -/
def IsFeasibleMod10015Literal {D s₁ s₂ n L : ℕ}
    (Γz : Fin D → ℝ) (ΓD : Fin s₁ → ℝ) (ΓU : Fin s₂ → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  ∃ (ϑz : Fin D → ℝ) (ηz : Fin D → Fin L → ℝ) (ϑD : Fin s₁ → ℝ) (ηD : Fin s₁ → Fin L → ℝ)
    (ϑU : Fin s₂ → ℝ) (ηU : Fin s₂ → Fin L → ℝ) (ϑ₁ : Fin s₁ → ℝ) (η₁ : Fin s₁ → Fin L → ℝ)
    (ϑ₂ : Fin s₂ → ℝ) (η₂ : Fin s₂ → Fin L → ℝ) (ϑ₃ : Fin D → ℝ) (η₃ : Fin D → Fin L → ℝ),
    s.w - s.p - ((∑ r₁, s.cDes r₁) - (∑ r₂, s.cUndes r₂)) / ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧
    s.p - (∑ d, s.b d) / (D : ℝ) ≤ 1 ∧
    (∀ d, -s.p * z₀ d k + (∑ j, z₀ d j * s.lam j) + s.sInt d + Γz d * ϑz d + ∑ ℓ, ηz d ℓ ≤ 0) ∧
    (∀ d ℓ, (∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ ≤ ϑz d + ηz d ℓ ∧
      -((∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ) ≤ ϑz d + ηz d ℓ) ∧
    (∀ r₁, s.p * yD₀ r₁ k - (∑ j, yD₀ r₁ j * s.lam j) + s.sDes r₁ + ΓD r₁ * ϑD r₁ +
      ∑ ℓ, ηD r₁ ℓ ≤ 0) ∧
    (∀ r₁ ℓ, s.p * yDDev r₁ k ℓ - (∑ j, yDDev r₁ j ℓ * s.lam j) ≤ ϑD r₁ + ηD r₁ ℓ ∧
      -(s.p * yDDev r₁ k ℓ - ∑ j, yDDev r₁ j ℓ * s.lam j) ≤ ϑD r₁ + ηD r₁ ℓ) ∧
    (∀ r₂, -s.p * yU₀ r₂ k + (∑ j, yU₀ r₂ j * s.lam j) + s.sUndes r₂ + ΓU r₂ * ϑU r₂ +
      ∑ ℓ, ηU r₂ ℓ ≤ 0) ∧
    (∀ r₂ ℓ, (∑ j, yUDev r₂ j ℓ * s.lam j) - s.p * yUDev r₂ k ℓ ≤ ϑU r₂ + ηU r₂ ℓ ∧
      -((∑ j, yUDev r₂ j ℓ * s.lam j) - s.p * yUDev r₂ k ℓ) ≤ ϑU r₂ + ηU r₂ ℓ) ∧
    s.p - ∑ j, s.lam j = 0 ∧
    (∀ r₁, yD₀ r₁ k * s.cDes r₁ + ΓD r₁ * ϑ₁ r₁ + (∑ ℓ, η₁ r₁ ℓ) - s.sDes r₁ ≤ 0) ∧
    (∀ r₁ ℓ, yDDev r₁ k ℓ * s.cDes r₁ ≤ ϑ₁ r₁ + η₁ r₁ ℓ ∧
      -(yDDev r₁ k ℓ * s.cDes r₁) ≤ ϑ₁ r₁ + η₁ r₁ ℓ) ∧
    (∀ r₂, yU₀ r₂ k * s.cUndes r₂ + ΓU r₂ * ϑ₂ r₂ + (∑ ℓ, η₂ r₂ ℓ) - s.sUndes r₂ ≤ 0) ∧
    (∀ r₂ ℓ, yUDev r₂ k ℓ * s.cUndes r₂ ≤ ϑ₂ r₂ + η₂ r₂ ℓ ∧
      -(yUDev r₂ k ℓ * s.cUndes r₂) ≤ ϑ₂ r₂ + η₂ r₂ ℓ) ∧
    (∀ d, z₀ d k * s.b d + Γz d * ϑ₃ d + (∑ ℓ, η₃ d ℓ) - s.sInt d ≤ 0) ∧
    (∀ d ℓ, zDev d k ℓ * s.b d ≤ ϑ₃ d + η₃ d ℓ ∧ -(zDev d k ℓ * s.b d) ≤ ϑ₃ d + η₃ d ℓ) ∧
    0 < s.p ∧ (∀ j, s.lam j = 0) ∧ (∀ d, 0 ≤ s.sInt d) ∧
    (∀ r₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂, 0 ≤ s.sUndes r₂) ∧
    (∀ d, 0 ≤ ϑz d) ∧ (∀ d ℓ, 0 ≤ ηz d ℓ) ∧ (∀ r₁, 0 ≤ ϑD r₁) ∧ (∀ r₁ ℓ, 0 ≤ ηD r₁ ℓ) ∧
    (∀ r₂, 0 ≤ ϑU r₂) ∧ (∀ r₂ ℓ, 0 ≤ ηU r₂ ℓ) ∧ (∀ r₁, 0 ≤ ϑ₁ r₁) ∧ (∀ r₁ ℓ, 0 ≤ η₁ r₁ ℓ) ∧
    (∀ r₂, 0 ≤ ϑ₂ r₂) ∧ (∀ r₂ ℓ, 0 ≤ η₂ r₂ ℓ) ∧ (∀ d, 0 ≤ ϑ₃ d) ∧ (∀ d ℓ, 0 ≤ η₃ d ℓ)

/-- Stage 2 budgeted model with `0 ≤ s.lam` restored while retaining the literal `-` sign on
`cUndes` (`template.tex:861`). -/
def IsFeasibleMod10015LiteralNegSign {D s₁ s₂ n L : ℕ}
    (Γz : Fin D → ℝ) (ΓD : Fin s₁ → ℝ) (ΓU : Fin s₂ → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  ∃ (ϑz : Fin D → ℝ) (ηz : Fin D → Fin L → ℝ) (ϑD : Fin s₁ → ℝ) (ηD : Fin s₁ → Fin L → ℝ)
    (ϑU : Fin s₂ → ℝ) (ηU : Fin s₂ → Fin L → ℝ) (ϑ₁ : Fin s₁ → ℝ) (η₁ : Fin s₁ → Fin L → ℝ)
    (ϑ₂ : Fin s₂ → ℝ) (η₂ : Fin s₂ → Fin L → ℝ) (ϑ₃ : Fin D → ℝ) (η₃ : Fin D → Fin L → ℝ),
    s.w - s.p - ((∑ r₁, s.cDes r₁) - (∑ r₂, s.cUndes r₂)) / ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧
    s.p - (∑ d, s.b d) / (D : ℝ) ≤ 1 ∧
    (∀ d, -s.p * z₀ d k + (∑ j, z₀ d j * s.lam j) + s.sInt d + Γz d * ϑz d + ∑ ℓ, ηz d ℓ ≤ 0) ∧
    (∀ d ℓ, (∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ ≤ ϑz d + ηz d ℓ ∧
      -((∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ) ≤ ϑz d + ηz d ℓ) ∧
    (∀ r₁, s.p * yD₀ r₁ k - (∑ j, yD₀ r₁ j * s.lam j) + s.sDes r₁ + ΓD r₁ * ϑD r₁ +
      ∑ ℓ, ηD r₁ ℓ ≤ 0) ∧
    (∀ r₁ ℓ, s.p * yDDev r₁ k ℓ - (∑ j, yDDev r₁ j ℓ * s.lam j) ≤ ϑD r₁ + ηD r₁ ℓ ∧
      -(s.p * yDDev r₁ k ℓ - ∑ j, yDDev r₁ j ℓ * s.lam j) ≤ ϑD r₁ + ηD r₁ ℓ) ∧
    (∀ r₂, -s.p * yU₀ r₂ k + (∑ j, yU₀ r₂ j * s.lam j) + s.sUndes r₂ + ΓU r₂ * ϑU r₂ +
      ∑ ℓ, ηU r₂ ℓ ≤ 0) ∧
    (∀ r₂ ℓ, (∑ j, yUDev r₂ j ℓ * s.lam j) - s.p * yUDev r₂ k ℓ ≤ ϑU r₂ + ηU r₂ ℓ ∧
      -((∑ j, yUDev r₂ j ℓ * s.lam j) - s.p * yUDev r₂ k ℓ) ≤ ϑU r₂ + ηU r₂ ℓ) ∧
    s.p - ∑ j, s.lam j = 0 ∧
    (∀ r₁, yD₀ r₁ k * s.cDes r₁ + ΓD r₁ * ϑ₁ r₁ + (∑ ℓ, η₁ r₁ ℓ) - s.sDes r₁ ≤ 0) ∧
    (∀ r₁ ℓ, yDDev r₁ k ℓ * s.cDes r₁ ≤ ϑ₁ r₁ + η₁ r₁ ℓ ∧
      -(yDDev r₁ k ℓ * s.cDes r₁) ≤ ϑ₁ r₁ + η₁ r₁ ℓ) ∧
    (∀ r₂, yU₀ r₂ k * s.cUndes r₂ + ΓU r₂ * ϑ₂ r₂ + (∑ ℓ, η₂ r₂ ℓ) - s.sUndes r₂ ≤ 0) ∧
    (∀ r₂ ℓ, yUDev r₂ k ℓ * s.cUndes r₂ ≤ ϑ₂ r₂ + η₂ r₂ ℓ ∧
      -(yUDev r₂ k ℓ * s.cUndes r₂) ≤ ϑ₂ r₂ + η₂ r₂ ℓ) ∧
    (∀ d, z₀ d k * s.b d + Γz d * ϑ₃ d + (∑ ℓ, η₃ d ℓ) - s.sInt d ≤ 0) ∧
    (∀ d ℓ, zDev d k ℓ * s.b d ≤ ϑ₃ d + η₃ d ℓ ∧ -(zDev d k ℓ * s.b d) ≤ ϑ₃ d + η₃ d ℓ) ∧
    0 < s.p ∧ (∀ j, 0 ≤ s.lam j) ∧ (∀ d, 0 ≤ s.sInt d) ∧
    (∀ r₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂, 0 ≤ s.sUndes r₂) ∧
    (∀ d, 0 ≤ ϑz d) ∧ (∀ d ℓ, 0 ≤ ηz d ℓ) ∧ (∀ r₁, 0 ≤ ϑD r₁) ∧ (∀ r₁ ℓ, 0 ≤ ηD r₁ ℓ) ∧
    (∀ r₂, 0 ≤ ϑU r₂) ∧ (∀ r₂ ℓ, 0 ≤ ηU r₂ ℓ) ∧ (∀ r₁, 0 ≤ ϑ₁ r₁) ∧ (∀ r₁ ℓ, 0 ≤ η₁ r₁ ℓ) ∧
    (∀ r₂, 0 ≤ ϑ₂ r₂) ∧ (∀ r₂ ℓ, 0 ≤ η₂ r₂ ℓ) ∧ (∀ d, 0 ≤ ϑ₃ d) ∧ (∀ d ℓ, 0 ≤ η₃ d ℓ)

/-- The literal Stage 2 budgeted model with `s.lam j = 0` (`template.tex:875`) is infeasible
for all data because `0 < s.p` contradicts `s.p - ∑ j, s.lam j = 0`. -/
theorem not_exists_isFeasibleMod10015Literal {D s₁ s₂ n L : ℕ}
    (Γz : Fin D → ℝ) (ΓD : Fin s₁ → ℝ) (ΓU : Fin s₂ → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) :
    ¬ ∃ s : Stage2EpigraphPoint D s₁ s₂ n,
      IsFeasibleMod10015Literal Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s := by
  rintro ⟨s, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlamSum, _, _, _, _, _,
    _, hpPos, hlamZero, _⟩
  have hsum : ∑ j : Fin n, s.lam j = 0 := Finset.sum_eq_zero fun j _ ↦ hlamZero j
  linarith

private noncomputable def bHalf : Fin 2 → ℝ := fun _ ↦ 1 / 2
private noncomputable def bx0 : Matrix (Fin 1) (Fin 2) ℝ := fun _ j ↦ if j = 0 then 2 else 4
private noncomputable def bz0 : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ 2
private noncomputable def byD0 : Matrix (Fin 1) (Fin 2) ℝ := fun _ j ↦ if j = 0 then 4 else 2
private noncomputable def byU0 : Matrix (Fin 1) (Fin 2) ℝ := fun _ j ↦ if j = 0 then 2 else 4
private noncomputable def bDev12 : Fin 1 → Fin 2 → Fin 2 → ℝ :=
  fun _ j ℓ ↦ (if j = 0 then 1 else 2) * bHalf ℓ
private noncomputable def bDevZ : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ ℓ ↦ bHalf ℓ
private noncomputable def bGamma : Fin 1 → ℝ := fun _ ↦ 1

private lemma bx0_pos : ∀ i j, 0 < bx0 i j := fun _ j ↦ by fin_cases j <;> simp [bx0]
private lemma bz0_pos : ∀ d j, 0 < bz0 d j := fun _ _ ↦ by simp [bz0]
private lemma byD0_pos : ∀ r₁ j, 0 < byD0 r₁ j := fun _ j ↦ by fin_cases j <;> simp [byD0]
private lemma byU0_pos : ∀ r₂ j, 0 < byU0 r₂ j := fun _ j ↦ by fin_cases j <;> simp [byU0]
private lemma bGamma_pos : ∀ i, 0 < bGamma i := fun _ ↦ by simp [bGamma]
private lemma bDevZ_ne : ∀ d j ℓ, bDevZ d j ℓ ≠ 0 :=
  fun _ _ _ ↦ by norm_num [bDevZ, bHalf]
private lemma bDev12_ne : ∀ i j ℓ, bDev12 i j ℓ ≠ 0 :=
  fun _ j _ ↦ by fin_cases j <;> norm_num [bDev12, bHalf]

/-- Non-degenerate `Fin 2` witness showing that the literal `mod1.0015` (`template.tex:875`
`λ' = 0`) has an empty feasible set while repaired `IsFeasibleMod10015` is nonempty. -/
theorem exists_mod10015_literal_empty :
    ∃ (Γz ΓD ΓU : Fin 1 → ℝ) (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yD₀ : Matrix (Fin 1) (Fin 2) ℝ) (yDDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yU₀ : Matrix (Fin 1) (Fin 2) ℝ) (yUDev : Fin 1 → Fin 2 → Fin 2 → ℝ) (k : Fin 2),
      (∀ d, 0 < Γz d) ∧ (∀ r₁, 0 < ΓD r₁) ∧ (∀ r₂, 0 < ΓU r₂) ∧
      (∀ d j, 0 < z₀ d j) ∧ (∀ r₁ j, 0 < yD₀ r₁ j) ∧ (∀ r₂ j, 0 < yU₀ r₂ j) ∧
      (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧ (∀ r₁ j ℓ, yDDev r₁ j ℓ ≠ 0) ∧
      (∀ r₂ j ℓ, yUDev r₂ j ℓ ≠ 0) ∧
      {s : Stage2EpigraphPoint 1 1 1 2 |
        IsFeasibleMod10015Literal Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s} = ∅ ∧
      (∃ s : Stage2EpigraphPoint 1 1 1 2,
        IsFeasibleMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s) := by
  refine ⟨bGamma, bGamma, bGamma, bz0, bDevZ, byD0, bDev12, byU0, bDev12, 0, bGamma_pos,
    bGamma_pos, bGamma_pos, bz0_pos, byD0_pos, byU0_pos, bDevZ_ne, bDev12_ne, bDev12_ne, ?_,
    ⟨_, isFeasibleMod10015_selfEval bGamma bGamma bGamma bz0 bDevZ byD0 bDev12 byU0 bDev12 0⟩⟩
  ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hs
  exact not_exists_isFeasibleMod10015Literal bGamma bGamma bGamma bz0 bDevZ byD0 bDev12 byU0
    bDev12 0 ⟨s, hs⟩

private lemma exBudgetNegSign_feasible (M : ℝ) (hM : 0 ≤ M) :
    IsFeasibleMod10015LiteralNegSign bGamma bGamma bGamma bz0 bDevZ byD0 bDev12 byU0 bDev12 0
      ⟨1 + M / 2, 1, fun j ↦ if j = 0 then 1 else 0, 0, 0, 0, 0, 0, fun _ ↦ -M⟩ := by
  refine ⟨0, 0, 0, 0, 0, 0, 0, 0, fun _ ↦ M / 2, 0, 0, 0, by norm_num, by simp, ?_, ?_, ?_, ?_,
    ?_, ?_, by simp, ?_, ?_, fun _ ↦ by simp [byU0, bGamma]; linarith,
    fun _ _ ↦ by simp [bDev12, bHalf]; constructor <;> linarith, ?_, ?_, zero_lt_one,
    fun j ↦ by fin_cases j <;> simp, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ by linarith, fun _ _ ↦ le_rfl,
    fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩ <;>
    simp [bz0, bDevZ, byD0, bDev12, byU0, bHalf, bGamma]

/-- Non-degenerate `Fin 2` witness showing that even with `0 ≤ s.lam` restored, retaining the
literal `-` sign on `cUndes` (`template.tex:861`) makes `mod1.0015` unbounded above. -/
theorem exists_mod10015_literal_sign_unbounded :
    ∃ (Γz ΓD ΓU : Fin 1 → ℝ) (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yD₀ : Matrix (Fin 1) (Fin 2) ℝ) (yDDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yU₀ : Matrix (Fin 1) (Fin 2) ℝ) (yUDev : Fin 1 → Fin 2 → Fin 2 → ℝ) (k : Fin 2),
      (∀ d, 0 < Γz d) ∧ (∀ r₁, 0 < ΓD r₁) ∧ (∀ r₂, 0 < ΓU r₂) ∧
      (∀ d j, 0 < z₀ d j) ∧ (∀ r₁ j, 0 < yD₀ r₁ j) ∧ (∀ r₂ j, 0 < yU₀ r₂ j) ∧
      (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧ (∀ r₁ j ℓ, yDDev r₁ j ℓ ≠ 0) ∧
      (∀ r₂ j ℓ, yUDev r₂ j ℓ ≠ 0) ∧
      (∀ W : ℝ, ∃ s : Stage2EpigraphPoint 1 1 1 2,
        IsFeasibleMod10015LiteralNegSign Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s ∧ W < s.w) ∧
      (¬ ∃ sStar : Stage2EpigraphPoint 1 1 1 2,
        IsFeasibleMod10015LiteralNegSign Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k sStar ∧
        ∀ s' : Stage2EpigraphPoint 1 1 1 2,
          IsFeasibleMod10015LiteralNegSign Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev k s' →
            s'.w ≤ sStar.w) := by
  refine ⟨bGamma, bGamma, bGamma, bz0, bDevZ, byD0, bDev12, byU0, bDev12, 0, bGamma_pos,
    bGamma_pos, bGamma_pos, bz0_pos, byD0_pos, byU0_pos, bDevZ_ne, bDev12_ne, bDev12_ne,
    fun W ↦ ⟨_, exBudgetNegSign_feasible (max 0 (2 * W)) (le_max_left _ _),
      by dsimp only; linarith [le_max_right (0 : ℝ) (2 * W)]⟩, ?_⟩
  rintro ⟨sStar, _, hmax⟩
  have hle := hmax _ (exBudgetNegSign_feasible (max 0 (2 * sStar.w)) (le_max_left _ _))
  dsimp only at hle; linarith [le_max_right (0 : ℝ) (2 * sStar.w)]

private lemma ex_budget_stage1_k0_opt :
    IsOptimalMod1015 bGamma bGamma bx0 bDev12 bz0 bDevZ 0
      ⟨1, 1, fun j ↦ if j = 0 then 1 else 0, 0, 0, 0, 0⟩ := by
  rw [isOptimalMod1015_iff]
  refine ⟨isFeasibleMod1015_selfEval bGamma bGamma bx0 bDev12 bz0 bDevZ 0, fun s' hs' ↦ ?_⟩
  rcases (isFeasibleMod1015_iff).mp hs' with ⟨κx, μx, κz, μz, κb, μb, κa, μa, hs'⟩
  rw [isFeasibleMod1015WithDuals_iff] at hs'
  rcases hs' with ⟨hw', ha', hx1', hx2', hz1', hz2', hb1', hb2', ha1', ha2', hlamSum', _, hlamN',
    hsM', hsI', _, hμx', _, hμz', _, hμb', _, hμa'⟩
  have hx0 := hx1' 0; have hz0 := hz1' 0; have hb0 := hb1' 0; have ha0 := ha1' 0
  obtain ⟨_, _, hdxN⟩ := budget2_dual_bounds (hμx' 0) (hx2' 0)
  obtain ⟨hdz0, _, _⟩ := budget2_dual_bounds (hμz' 0) (hz2' 0)
  obtain ⟨_, _, hdbN⟩ := budget2_dual_bounds (hμb' 0) (hb2' 0)
  obtain ⟨_, _, hdaN⟩ := budget2_dual_bounds (hμa' 0) (ha2' 0)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.isValue, h10, ↓reduceIte, Fin.sum_univ_one, Fin.sum_univ_two, bx0, bz0, bDev12,
    bDevZ, bHalf, bGamma, Nat.cast_one, div_one, one_mul]
    at hw' ha' hx0 hz0 hb0 ha0 hlamSum' hdxN hdz0 hdbN hdaN
  dsimp only; linarith [hlamN' 1, hsM' 0, hsI' 0]

private lemma ex_budget_stage1_k1_opt :
    IsOptimalMod1015 bGamma bGamma bx0 bDev12 bz0 bDevZ 1
      ⟨10 / 7, 10 / 7, fun j ↦ if j = 0 then 10 / 7 else 0,
        fun _ ↦ 15 / 7, fun _ ↦ 0, fun _ ↦ 3 / 7, fun _ ↦ 0⟩ := by
  rw [isOptimalMod1015_iff]; constructor
  · rw [isFeasibleMod1015_iff]
    refine ⟨fun _ ↦ 5 / 7, 0, 0, 0, 0, 0, fun _ ↦ 3 / 7, 0, ?_⟩
    rw [isFeasibleMod1015WithDuals_iff]; dsimp only
    refine ⟨by norm_num, by norm_num, Fin.forall_fin_one.mpr ?_,
      Fin.forall_fin_one.mpr fun _ ↦ ?_, Fin.forall_fin_one.mpr ?_,
      Fin.forall_fin_one.mpr fun _ ↦ ?_, Fin.forall_fin_one.mpr ?_,
      Fin.forall_fin_one.mpr fun _ ↦ ?_, Fin.forall_fin_one.mpr ?_,
      Fin.forall_fin_one.mpr fun _ ↦ ?_, by simp, by norm_num,
      fun j ↦ by fin_cases j <;> norm_num, fun _ ↦ by norm_num, fun _ ↦ le_rfl,
      fun _ ↦ by norm_num, fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ _ ↦ le_rfl⟩ <;>
      (try constructor) <;>
      simp [bx0, bz0, bDev12, bDevZ, bHalf, bGamma] <;> norm_num
  · intro s' hs'; rcases (isFeasibleMod1015_iff).mp hs' with ⟨κx, μx, κz, μz, κb, μb, κa, μa, hs'⟩
    rw [isFeasibleMod1015WithDuals_iff] at hs'
    rcases hs' with ⟨hw', ha', hx1', hx2', hz1', hz2', hb1', hb2', ha1', ha2', hlamSum', _,
      hlamN', _, hsI', _, hμx', _, hμz', _, hμb', _, hμa'⟩
    have hx0 := hx1' 0; have hz0 := hz1' 0; have hb0 := hb1' 0; have ha0 := ha1' 0
    obtain ⟨_, _, hdxN⟩ := budget2_dual_bounds (hμx' 0) (hx2' 0)
    obtain ⟨hdz0, _, _⟩ := budget2_dual_bounds (hμz' 0) (hz2' 0)
    obtain ⟨_, _, hdbN⟩ := budget2_dual_bounds (hμb' 0) (hb2' 0)
    obtain ⟨_, hdaP, _⟩ := budget2_dual_bounds (hμa' 0) (ha2' 0)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.isValue, h10, ↓reduceIte, Nat.cast_one, div_one, Fin.sum_univ_one,
      Fin.sum_univ_two, bx0, bz0, bDev12, bDevZ, bHalf, bGamma, one_mul]
      at hw' ha' hx0 hz0 hb0 ha0 hlamSum' hdxN hdz0 hdbN hdaP
    dsimp only; linarith [hlamN' 0, hlamN' 1, hsI' 0]

private lemma ex_budget_stage2_k0_opt :
    IsOptimalMod10015 bGamma bGamma bGamma bz0 bDevZ byD0 bDev12 byU0 bDev12 0
      ⟨1, 1, fun j ↦ if j = 0 then 1 else 0, 0, 0, 0, 0, 0, 0⟩ := by
  rw [isOptimalMod10015_iff]
  refine ⟨isFeasibleMod10015_selfEval bGamma bGamma bGamma bz0 bDevZ byD0 bDev12 byU0 bDev12 0,
    fun t' ht' ↦ ?_⟩
  rcases (isFeasibleMod10015_iff).mp ht' with
    ⟨ϑz, ηz, ϑD, ηD, ϑU, ηU, ϑ₁, η₁, ϑ₂, η₂, ϑ₃, η₃, ht'⟩
  rw [isFeasibleMod10015WithDuals_iff] at ht'
  rcases ht' with ⟨hw', hb', hz1', hz2', hD1', hD2', hU1', hU2', hlamSum', hcD1', hcD2',
    hcU1', hcU2', hb1', hb2', _, hlamN', hsI', hsD', hsU', _, hηz', _, hηD', _, hηU',
    _, hη₁', _, hη₂', _, hη₃'⟩
  have hz0 := hz1' 0; have hD0 := hD1' 0; have hU0 := hU1' 0
  have hcD0 := hcD1' 0; have hcU0 := hcU1' 0; have hbb0 := hb1' 0
  obtain ⟨hdz0, _, _⟩ := budget2_dual_bounds (hηz' 0) (hz2' 0)
  obtain ⟨hdD0, _, _⟩ := budget2_dual_bounds (hηD' 0) (hD2' 0)
  obtain ⟨hdU0, _, _⟩ := budget2_dual_bounds (hηU' 0) (hU2' 0)
  obtain ⟨_, _, hd1N⟩ := budget2_dual_bounds (hη₁' 0) (hcD2' 0)
  obtain ⟨_, _, hd2N⟩ := budget2_dual_bounds (hη₂' 0) (hcU2' 0)
  obtain ⟨_, _, hd3N⟩ := budget2_dual_bounds (hη₃' 0) (hb2' 0)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.isValue, h10, ↓reduceIte, Fin.sum_univ_one, Fin.sum_univ_two, bz0, byD0, byU0,
    bDev12, bDevZ, bHalf, bGamma, Nat.cast_one, Nat.cast_add, div_one, one_mul]
    at hw' hb' hz0 hD0 hU0 hcD0 hcU0 hbb0 hlamSum' hdz0 hdD0 hdU0 hd1N hd2N hd3N
  dsimp only; norm_num at hw'; linarith [hlamN' 1, hsI' 0, hsD' 0, hsU' 0]

private lemma ex_budget_stage2_k1_opt :
    IsOptimalMod10015 bGamma bGamma bGamma bz0 bDevZ byD0 bDev12 byU0 bDev12 1
      ⟨7 / 5, 1, fun j ↦ if j = 0 then 1 else 0,
        fun _ ↦ 0, fun _ ↦ 3 / 2, fun _ ↦ 3 / 2, fun _ ↦ 0, fun _ ↦ 1 / 2, fun _ ↦ 3 / 10⟩ := by
  rw [isOptimalMod10015_iff]; constructor
  · rw [isFeasibleMod10015_iff]
    refine ⟨0, 0, fun _ ↦ 1 / 2, 0, fun _ ↦ 1 / 2, 0, fun _ ↦ 1 / 2, 0, fun _ ↦ 3 / 10, 0,
      0, 0, ?_⟩
    rw [isFeasibleMod10015WithDuals_iff]; dsimp only
    refine ⟨by norm_num, by norm_num, Fin.forall_fin_one.mpr ?_,
      Fin.forall_fin_one.mpr fun _ ↦ ?_, Fin.forall_fin_one.mpr ?_,
      Fin.forall_fin_one.mpr fun _ ↦ ?_, Fin.forall_fin_one.mpr ?_,
      Fin.forall_fin_one.mpr fun _ ↦ ?_, by simp, Fin.forall_fin_one.mpr ?_,
      Fin.forall_fin_one.mpr fun _ ↦ ?_, Fin.forall_fin_one.mpr ?_,
      Fin.forall_fin_one.mpr fun _ ↦ ?_, Fin.forall_fin_one.mpr ?_,
      Fin.forall_fin_one.mpr fun _ ↦ ?_, zero_lt_one, fun j ↦ by fin_cases j <;> norm_num,
      fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ _ ↦ le_rfl, fun _ ↦ by norm_num,
      fun _ _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ _ ↦ le_rfl, fun _ ↦ by norm_num,
      fun _ _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩ <;>
      simp [bz0, byD0, byU0, bDev12, bDevZ, bHalf, bGamma] <;> norm_num
  · intro t' ht'
    rcases (isFeasibleMod10015_iff).mp ht' with
      ⟨ϑz, ηz, ϑD, ηD, ϑU, ηU, ϑ₁, η₁, ϑ₂, η₂, ϑ₃, η₃, ht'⟩
    rw [isFeasibleMod10015WithDuals_iff] at ht'
    rcases ht' with ⟨hw', hb', hz1', hz2', hD1', hD2', hU1', hU2', hlamSum', hcD1', hcD2',
      hcU1', hcU2', hb1', hb2', _, hlamN', hsI', _, _, _, hηz', _, hηD', _, hηU', _, hη₁',
      _, hη₂', _, hη₃'⟩
    have hz0 := hz1' 0; have hD0 := hD1' 0; have hU0 := hU1' 0
    have hcD0 := hcD1' 0; have hcU0 := hcU1' 0; have hbb0 := hb1' 0
    obtain ⟨hdz0, _, _⟩ := budget2_dual_bounds (hηz' 0) (hz2' 0)
    obtain ⟨_, hdDP, _⟩ := budget2_dual_bounds (hηD' 0) (hD2' 0)
    obtain ⟨_, _, hdUN⟩ := budget2_dual_bounds (hηU' 0) (hU2' 0)
    obtain ⟨_, hd1P, _⟩ := budget2_dual_bounds (hη₁' 0) (hcD2' 0)
    obtain ⟨_, hd2P, _⟩ := budget2_dual_bounds (hη₂' 0) (hcU2' 0)
    obtain ⟨_, _, hd3N⟩ := budget2_dual_bounds (hη₃' 0) (hb2' 0)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.isValue, h10, ↓reduceIte, Nat.cast_one, Nat.cast_add, div_one,
      Fin.sum_univ_one, Fin.sum_univ_two, bz0, byD0, byU0, bDev12, bDevZ, bHalf, bGamma, one_mul]
      at hw' hb' hz0 hD0 hU0 hcD0 hcU0 hbb0 hlamSum' hdz0 hdDP hdUN hd1P hd2P hd3N
    dsimp only; norm_num at hw'; linarith [hlamN' 0, hlamN' 1, hsI' 0]

/-- Non-degenerate `Fin 2` (`L = 2`, `Γ = 1`) two-stage budgeted witness with positive nominal
data and nonzero deviations, showing an efficient DMU (`k = 0`, `overallEff = 1`) and a strictly
inefficient DMU (`k = 1`, `1 < w`, `overallEff ∈ Set.Ioo 0 1`). -/
theorem exists_nondegenerate_fin2_budget_witness :
    ∃ (x₀ : Matrix (Fin 1) (Fin 2) ℝ) (xDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yD₀ : Matrix (Fin 1) (Fin 2) ℝ) (yDDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yU₀ : Matrix (Fin 1) (Fin 2) ℝ) (yUDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (Γx Γz ΓD ΓU : Fin 1 → ℝ)
      (s₀ s₁ : Stage1EpigraphPoint 1 1 2) (t₀ t₁ : Stage2EpigraphPoint 1 1 1 2),
      (∀ i, Γx i = 1) ∧ (∀ d, Γz d = 1) ∧ (∀ r₁, ΓD r₁ = 1) ∧ (∀ r₂, ΓU r₂ = 1) ∧
      (∀ i j, 0 < x₀ i j) ∧ (∀ d j, 0 < z₀ d j) ∧
      (∀ r₁ j, 0 < yD₀ r₁ j) ∧ (∀ r₂ j, 0 < yU₀ r₂ j) ∧
      (∀ i j ℓ, xDev i j ℓ ≠ 0) ∧ (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧
      (∀ r₁ j ℓ, yDDev r₁ j ℓ ≠ 0) ∧ (∀ r₂ j ℓ, yUDev r₂ j ℓ ≠ 0) ∧
      IsOptimalMod1015 Γx Γz x₀ xDev z₀ zDev 0 s₀ ∧ s₀.w = 1 ∧ stage1Eff s₀ = 1 ∧
      IsOptimalMod1015 Γx Γz x₀ xDev z₀ zDev 1 s₁ ∧
      1 < s₁.w ∧ stage1Eff s₁ ∈ Set.Ioc 0 1 ∧ stage1Eff s₁ < 1 ∧
      IsOptimalMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev 0 t₀ ∧
      t₀.w = 1 ∧ stage2Eff t₀ = 1 ∧
      IsOptimalMod10015 Γz ΓD ΓU z₀ zDev yD₀ yDDev yU₀ yUDev 1 t₁ ∧
      1 < t₁.w ∧ stage2Eff t₁ ∈ Set.Ioc 0 1 ∧ stage2Eff t₁ < 1 ∧
      overallEff (stage1Eff s₀) (stage2Eff t₀) = 1 ∧
      overallEff (stage1Eff s₁) (stage2Eff t₁) ∈ Set.Ioo 0 1 := by
  refine ⟨bx0, bDev12, bz0, bDevZ, byD0, bDev12, byU0, bDev12, bGamma, bGamma, bGamma, bGamma,
    _, _, _, _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    bx0_pos, bz0_pos, byD0_pos, byU0_pos, bDev12_ne, bDevZ_ne, bDev12_ne, bDev12_ne,
    ex_budget_stage1_k0_opt, rfl, by simp [stage1Eff_def],
    ex_budget_stage1_k1_opt, by norm_num, (thm_effi7 ex_budget_stage1_k1_opt).2,
    by simp [stage1Eff_def]; norm_num,
    ex_budget_stage2_k0_opt, rfl, by simp [stage2Eff_def],
    ex_budget_stage2_k1_opt, by norm_num, (thm_effi8 ex_budget_stage2_k1_opt).2,
    by simp [stage2Eff_def]; norm_num,
    by simp [overallEff_def, stage1Eff_def, stage2Eff_def], ?_⟩
  simp only [overallEff_def, stage1Eff_def, stage2Eff_def, Set.mem_Ioo]
  constructor <;> norm_num

end ErrataAndWitness

end Papers.arxiv_2110_11042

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
# Ellipsoidal Robust Two-Stage SBM Models and Efficiencies

Stage 1 and Stage 2 ellipsoidal robust counterparts (`mod1.14` and `Secondstageellip`), robust
equivalence theorems (`Theorem1DEA`, `thm3`), efficiency bounds (`Thm.effi3`, `Thm.effi4`),
overall efficiency characterization, zero-radius collapse to deterministic models (`mod004`, `09`),
and non-degenerate `Fin 2` witnesses for Arya and Singh (`arXiv:2110.11042`, §3.2.1).

## Source correspondence & errata

Corresponds to `template.tex` §3.2.1 (``,
``, ``, ``, ``,
``, lines 670–710). Witnesses literal `` typos at lines
689, 699 (`λ' = 0` infeasibility and `-cUndes` unboundedness) and repairs the line-709 overall
efficiency condition.
-/

public section

namespace Papers.arxiv_2110_11042

open Matrix
open scoped BigOperators

private lemma sum_sq_smul_comm {L : ℕ} (c : ℝ) (v : Fin L → ℝ) :
    (∑ ℓ : Fin L, ((c • v) ℓ) ^ 2) = ∑ ℓ : Fin L, (v ℓ * c) ^ 2 :=
  Finset.sum_congr rfl fun ℓ _ ↦ by simp [Pi.smul_apply, smul_eq_mul, mul_comm]

/-! ### 1. Stage 1 Ellipsoidal Robust Model (`mod1.14`) and Equivalence (`Theorem1DEA`) -/

section Stage1Ellipsoidal

/-- Feasibility for the Stage 1 ellipsoidal second-order cone SBM model (`mod1.14`). -/
def IsFeasibleMod114 {m D n L : ℕ}
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (Ωx : Fin m → ℝ) (Ωz : Fin D → ℝ) (k : Fin n) (s : Stage1EpigraphPoint m D n) : Prop :=
  s.w - s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 0 ∧ s.p - (∑ i : Fin m, s.a i) / (m : ℝ) ≤ 1 ∧
  (∀ i : Fin m, -s.p * x₀ i k + (∑ j : Fin n, x₀ i j * s.lam j) + s.sMinus i +
    Ωx i * √(∑ ℓ : Fin L, ((∑ j : Fin n, xDev i j ℓ * s.lam j) - s.p * xDev i k ℓ) ^ 2) ≤ 0) ∧
  (∀ d : Fin D, s.p * z₀ d k - (∑ j : Fin n, z₀ d j * s.lam j) + s.sInt d +
    Ωz d * √(∑ ℓ : Fin L, (s.p * zDev d k ℓ - ∑ j : Fin n, zDev d j ℓ * s.lam j) ^ 2) ≤ 0) ∧
  (∀ d : Fin D, z₀ d k * s.b d + Ωz d * √(∑ ℓ : Fin L, (zDev d k ℓ * s.b d) ^ 2) - s.sInt d ≤ 0) ∧
  (∀ i : Fin m,
    x₀ i k * s.a i + Ωx i * √(∑ ℓ : Fin L, (xDev i k ℓ * s.a i) ^ 2) - s.sMinus i ≤ 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
  (∀ i : Fin m, 0 ≤ s.sMinus i) ∧ (∀ d : Fin D, 0 ≤ s.sInt d)

/-- Optimality predicate for the Stage 1 ellipsoidal model (`mod1.14`). -/
def IsOptimalMod114 {m D n L : ℕ}
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (Ωx : Fin m → ℝ) (Ωz : Fin D → ℝ) (k : Fin n) (s : Stage1EpigraphPoint m D n) : Prop :=
  IsFeasibleMod114 x₀ xDev z₀ zDev Ωx Ωz k s ∧
    ∀ s', IsFeasibleMod114 x₀ xDev z₀ zDev Ωx Ωz k s' → s'.w ≤ s.w

@[simp, grind =] lemma isFeasibleMod114_iff {m D n L : ℕ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {Ωx : Fin m → ℝ} {Ωz : Fin D → ℝ} {k : Fin n} {s : Stage1EpigraphPoint m D n} :
    IsFeasibleMod114 x₀ xDev z₀ zDev Ωx Ωz k s ↔
      s.w - s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 0 ∧
      s.p - (∑ i : Fin m, s.a i) / (m : ℝ) ≤ 1 ∧
      (∀ i : Fin m, -s.p * x₀ i k + (∑ j : Fin n, x₀ i j * s.lam j) + s.sMinus i +
        Ωx i * √(∑ ℓ, ((∑ j, xDev i j ℓ * s.lam j) - s.p * xDev i k ℓ) ^ 2) ≤ 0) ∧
      (∀ d : Fin D, s.p * z₀ d k - (∑ j : Fin n, z₀ d j * s.lam j) + s.sInt d +
        Ωz d * √(∑ ℓ, (s.p * zDev d k ℓ - ∑ j, zDev d j ℓ * s.lam j) ^ 2) ≤ 0) ∧
      (∀ d : Fin D,
        z₀ d k * s.b d + Ωz d * √(∑ ℓ : Fin L, (zDev d k ℓ * s.b d) ^ 2) - s.sInt d ≤ 0) ∧
      (∀ i : Fin m,
        x₀ i k * s.a i + Ωx i * √(∑ ℓ : Fin L, (xDev i k ℓ * s.a i) ^ 2) - s.sMinus i ≤ 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧ 0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧
      (∀ i : Fin m, 0 ≤ s.sMinus i) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) := Iff.rfl

lemma isOptimalMod114_iff {m D n L : ℕ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {Ωx : Fin m → ℝ} {Ωz : Fin D → ℝ} {k : Fin n} {s : Stage1EpigraphPoint m D n} :
    IsOptimalMod114 x₀ xDev z₀ zDev Ωx Ωz k s ↔
      IsFeasibleMod114 x₀ xDev z₀ zDev Ωx Ωz k s ∧
        ∀ s', IsFeasibleMod114 x₀ xDev z₀ zDev Ωx Ωz k s' → s'.w ≤ s.w := Iff.rfl

/-- Constraint-by-constraint robust counterpart equivalence between `mod1.13` under ellipsoidal
uncertainty sets and the second-order cone model `mod1.14` (`Theorem1DEA`). -/
theorem isFeasibleMod113_ellipsoidal_iff_mod114 {m D n L : ℕ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {Ωx : Fin m → ℝ} {Ωz : Fin D → ℝ}
    (hΩx : ∀ i : Fin m, 0 ≤ Ωx i) (hΩz : ∀ d : Fin D, 0 ≤ Ωz d)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) :
    IsFeasibleMod113 x₀ xDev z₀ zDev (fun i ↦ ellipsoidalSet L (Ωx i))
      (fun d ↦ ellipsoidalSet L (Ωz d)) k s ↔ IsFeasibleMod114 x₀ xDev z₀ zDev Ωx Ωz k s := by
  rw [isFeasibleMod113_iff, isFeasibleMod114_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (forall_congr' fun i ↦ ?_) (and_congr (forall_congr' fun d ↦ ?_)
      (and_congr (forall_congr' fun d ↦ ?_) (and_congr (forall_congr' fun i ↦ ?_) Iff.rfl)))
  · simp_rw [affine_neg_slack_constraint_eq]
    exact forall_mem_ellipsoidalSet_add_dotProduct_le_iff (hΩx i) _ _
  · simp_rw [affine_pos_slack_constraint_eq]
    exact forall_mem_ellipsoidalSet_add_dotProduct_le_iff (hΩz d) _ _
  · simp_rw [affine_scalar_mul_sub_eq]
    rw [forall_mem_ellipsoidalSet_add_dotProduct_le_iff (hΩz d), sum_sq_smul_comm]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · simp_rw [affine_scalar_mul_sub_eq]
    rw [forall_mem_ellipsoidalSet_add_dotProduct_le_iff (hΩx i), sum_sq_smul_comm]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Optimality equivalence for `Theorem1DEA` between `mod1.13` under ellipsoidal sets and
`mod1.14`. -/
theorem theorem1DEA_mod114_optimal_iff {m D n L : ℕ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {Ωx : Fin m → ℝ} {Ωz : Fin D → ℝ}
    (hΩx : ∀ i : Fin m, 0 ≤ Ωx i) (hΩz : ∀ d : Fin D, 0 ≤ Ωz d)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) :
    IsOptimalMod113 x₀ xDev z₀ zDev (fun i ↦ ellipsoidalSet L (Ωx i))
      (fun d ↦ ellipsoidalSet L (Ωz d)) k s ↔ IsOptimalMod114 x₀ xDev z₀ zDev Ωx Ωz k s := by
  simp only [isOptimalMod113_iff, isOptimalMod114_iff,
    isFeasibleMod113_ellipsoidal_iff_mod114 hΩx hΩz]

/-- Self-evaluation feasibility at `w = 1` for Stage 1 ellipsoidal model `mod1.14`. -/
theorem isFeasibleMod114_selfEval {m D n L : ℕ}
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (Ωx : Fin m → ℝ) (Ωz : Fin D → ℝ) (k : Fin n) :
    IsFeasibleMod114 x₀ xDev z₀ zDev Ωx Ωz k
      ⟨1, 1, fun j ↦ if j = k then 1 else 0, 0, 0, 0, 0⟩ := by
  classical
  rw [isFeasibleMod114_iff]; dsimp only
  refine ⟨by simp, by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp,
    fun _ ↦ by simp, by simp, zero_lt_one, fun _ ↦ by split_ifs <;> norm_num,
    fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Stage 1 ellipsoidal efficiency bound (`Thm.effi3`): every optimal solution of `mod1.14`
satisfies `1 ≤ s.w` and `stage1Eff s ∈ Set.Ioc 0 1`. -/
theorem thm_effi3 {m D n L : ℕ}
    {x₀ : Matrix (Fin m) (Fin n) ℝ} {xDev : Fin m → Fin n → Fin L → ℝ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {Ωx : Fin m → ℝ} {Ωz : Fin D → ℝ} {k : Fin n} {s : Stage1EpigraphPoint m D n}
    (hs : IsOptimalMod114 x₀ xDev z₀ zDev Ωx Ωz k s) :
    1 ≤ s.w ∧ stage1Eff s ∈ Set.Ioc 0 1 := by
  have hw : 1 ≤ s.w :=
    (isOptimalMod114_iff.mp hs).2 _ (isFeasibleMod114_selfEval x₀ xDev z₀ zDev Ωx Ωz k)
  rw [stage1Eff_def]
  exact ⟨hw, one_div_pos.mpr (by linarith), div_le_one_of_le₀ hw (by linarith)⟩

end Stage1Ellipsoidal

/-! ### 2. Stage 2 Ellipsoidal Model (`Secondstageellip`), Equivalence (`thm3`), and Efficiency -/

section Stage2Ellipsoidal

/-- Feasibility for the repaired Stage 2 ellipsoidal second-order cone model
(`Secondstageellip` with `+` on `cUndes` and `0 ≤ s.lam`). -/
def IsFeasibleSecondStageEllip {D s₁ s₂ n L : ℕ}
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (Ωz : Fin D → ℝ) (ΩD : Fin s₁ → ℝ) (ΩU : Fin s₂ → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  s.w - s.p - ((∑ r₁ : Fin s₁, s.cDes r₁) + (∑ r₂ : Fin s₂, s.cUndes r₂)) /
    ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧ s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 1 ∧
  (∀ d : Fin D, -s.p * z₀ d k + (∑ j : Fin n, z₀ d j * s.lam j) + s.sInt d +
    Ωz d * √(∑ ℓ : Fin L, ((∑ j : Fin n, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ) ^ 2) ≤ 0) ∧
  (∀ r₁ : Fin s₁, s.p * yD₀ r₁ k - (∑ j : Fin n, yD₀ r₁ j * s.lam j) + s.sDes r₁ +
    ΩD r₁ * √(∑ ℓ : Fin L, (s.p * yDDev r₁ k ℓ - ∑ j : Fin n, yDDev r₁ j ℓ * s.lam j) ^ 2) ≤ 0) ∧
  (∀ r₂ : Fin s₂, -s.p * yU₀ r₂ k + (∑ j : Fin n, yU₀ r₂ j * s.lam j) + s.sUndes r₂ +
    ΩU r₂ * √(∑ ℓ : Fin L, ((∑ j : Fin n, yUDev r₂ j ℓ * s.lam j) - s.p * yUDev r₂ k ℓ) ^ 2) ≤ 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧
  (∀ r₁ : Fin s₁, yD₀ r₁ k * s.cDes r₁ - s.sDes r₁ +
    ΩD r₁ * √(∑ ℓ : Fin L, (yDDev r₁ k ℓ * s.cDes r₁) ^ 2) ≤ 0) ∧
  (∀ r₂ : Fin s₂, yU₀ r₂ k * s.cUndes r₂ - s.sUndes r₂ +
    ΩU r₂ * √(∑ ℓ : Fin L, (yUDev r₂ k ℓ * s.cUndes r₂) ^ 2) ≤ 0) ∧
  (∀ d : Fin D, z₀ d k * s.b d - s.sInt d + Ωz d * √(∑ ℓ : Fin L, (zDev d k ℓ * s.b d) ^ 2) ≤ 0) ∧
  0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) ∧
  (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂)

/-- Optimality predicate for the repaired Stage 2 ellipsoidal model. -/
def IsOptimalSecondStageEllip {D s₁ s₂ n L : ℕ}
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (Ωz : Fin D → ℝ) (ΩD : Fin s₁ → ℝ) (ΩU : Fin s₂ → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  IsFeasibleSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s ∧
    ∀ s', IsFeasibleSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s' → s'.w ≤ s.w

/-- Literal Stage 2 ellipsoidal feasibility (`template.tex:689, 699`) capturing the `-` sign on
`cUndes` and the literal intensity equality `s.lam j = 0`. -/
def IsFeasibleSecondStageEllipLiteral {D s₁ s₂ n L : ℕ}
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (Ωz : Fin D → ℝ) (ΩD : Fin s₁ → ℝ) (ΩU : Fin s₂ → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  s.w - s.p - ((∑ r₁ : Fin s₁, s.cDes r₁) - (∑ r₂ : Fin s₂, s.cUndes r₂)) /
    ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧ s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 1 ∧
  (∀ d : Fin D, -s.p * z₀ d k + (∑ j : Fin n, z₀ d j * s.lam j) + s.sInt d +
    Ωz d * √(∑ ℓ : Fin L, ((∑ j : Fin n, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ) ^ 2) ≤ 0) ∧
  (∀ r₁ : Fin s₁, s.p * yD₀ r₁ k - (∑ j : Fin n, yD₀ r₁ j * s.lam j) + s.sDes r₁ +
    ΩD r₁ * √(∑ ℓ : Fin L, (s.p * yDDev r₁ k ℓ - ∑ j : Fin n, yDDev r₁ j ℓ * s.lam j) ^ 2) ≤ 0) ∧
  (∀ r₂ : Fin s₂, -s.p * yU₀ r₂ k + (∑ j : Fin n, yU₀ r₂ j * s.lam j) + s.sUndes r₂ +
    ΩU r₂ * √(∑ ℓ : Fin L, ((∑ j : Fin n, yUDev r₂ j ℓ * s.lam j) - s.p * yUDev r₂ k ℓ) ^ 2) ≤ 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧
  (∀ r₁ : Fin s₁, yD₀ r₁ k * s.cDes r₁ - s.sDes r₁ +
    ΩD r₁ * √(∑ ℓ : Fin L, (yDDev r₁ k ℓ * s.cDes r₁) ^ 2) ≤ 0) ∧
  (∀ r₂ : Fin s₂, yU₀ r₂ k * s.cUndes r₂ - s.sUndes r₂ +
    ΩU r₂ * √(∑ ℓ : Fin L, (yUDev r₂ k ℓ * s.cUndes r₂) ^ 2) ≤ 0) ∧
  (∀ d : Fin D, z₀ d k * s.b d - s.sInt d + Ωz d * √(∑ ℓ : Fin L, (zDev d k ℓ * s.b d) ^ 2) ≤ 0) ∧
  0 < s.p ∧ (∀ j : Fin n, s.lam j = 0) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) ∧
  (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂)

/-- Stage 2 ellipsoidal feasibility with `0 ≤ s.lam` restored while retaining the literal `-` sign
on `cUndes` from `template.tex:689`. -/
def IsFeasibleSecondStageEllipNegSign {D s₁ s₂ n L : ℕ}
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (Ωz : Fin D → ℝ) (ΩD : Fin s₁ → ℝ) (ΩU : Fin s₂ → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) : Prop :=
  s.w - s.p - ((∑ r₁ : Fin s₁, s.cDes r₁) - (∑ r₂ : Fin s₂, s.cUndes r₂)) /
    ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧ s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 1 ∧
  (∀ d : Fin D, -s.p * z₀ d k + (∑ j : Fin n, z₀ d j * s.lam j) + s.sInt d +
    Ωz d * √(∑ ℓ : Fin L, ((∑ j : Fin n, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ) ^ 2) ≤ 0) ∧
  (∀ r₁ : Fin s₁, s.p * yD₀ r₁ k - (∑ j : Fin n, yD₀ r₁ j * s.lam j) + s.sDes r₁ +
    ΩD r₁ * √(∑ ℓ : Fin L, (s.p * yDDev r₁ k ℓ - ∑ j : Fin n, yDDev r₁ j ℓ * s.lam j) ^ 2) ≤ 0) ∧
  (∀ r₂ : Fin s₂, -s.p * yU₀ r₂ k + (∑ j : Fin n, yU₀ r₂ j * s.lam j) + s.sUndes r₂ +
    ΩU r₂ * √(∑ ℓ : Fin L, ((∑ j : Fin n, yUDev r₂ j ℓ * s.lam j) - s.p * yUDev r₂ k ℓ) ^ 2) ≤ 0) ∧
  s.p - ∑ j : Fin n, s.lam j = 0 ∧
  (∀ r₁ : Fin s₁, yD₀ r₁ k * s.cDes r₁ - s.sDes r₁ +
    ΩD r₁ * √(∑ ℓ : Fin L, (yDDev r₁ k ℓ * s.cDes r₁) ^ 2) ≤ 0) ∧
  (∀ r₂ : Fin s₂, yU₀ r₂ k * s.cUndes r₂ - s.sUndes r₂ +
    ΩU r₂ * √(∑ ℓ : Fin L, (yUDev r₂ k ℓ * s.cUndes r₂) ^ 2) ≤ 0) ∧
  (∀ d : Fin D, z₀ d k * s.b d - s.sInt d + Ωz d * √(∑ ℓ : Fin L, (zDev d k ℓ * s.b d) ^ 2) ≤ 0) ∧
  0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) ∧
  (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂)

@[simp, grind =] lemma isFeasibleSecondStageEllip_iff {D s₁ s₂ n L : ℕ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {Ωz : Fin D → ℝ} {ΩD : Fin s₁ → ℝ} {ΩU : Fin s₂ → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n} :
    IsFeasibleSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s ↔
      s.w - s.p - ((∑ r₁ : Fin s₁, s.cDes r₁) + (∑ r₂ : Fin s₂, s.cUndes r₂)) /
        ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧ s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 1 ∧
      (∀ d : Fin D, -s.p * z₀ d k + (∑ j : Fin n, z₀ d j * s.lam j) + s.sInt d +
        Ωz d * √(∑ ℓ, ((∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ) ^ 2) ≤ 0) ∧
      (∀ r₁ : Fin s₁, s.p * yD₀ r₁ k - (∑ j : Fin n, yD₀ r₁ j * s.lam j) + s.sDes r₁ +
        ΩD r₁ * √(∑ ℓ, (s.p * yDDev r₁ k ℓ - ∑ j, yDDev r₁ j ℓ * s.lam j) ^ 2) ≤ 0) ∧
      (∀ r₂ : Fin s₂, -s.p * yU₀ r₂ k + (∑ j : Fin n, yU₀ r₂ j * s.lam j) + s.sUndes r₂ +
        ΩU r₂ * √(∑ ℓ, ((∑ j, yUDev r₂ j ℓ * s.lam j) - s.p * yUDev r₂ k ℓ) ^ 2) ≤ 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧
      (∀ r₁ : Fin s₁, yD₀ r₁ k * s.cDes r₁ - s.sDes r₁ +
        ΩD r₁ * √(∑ ℓ : Fin L, (yDDev r₁ k ℓ * s.cDes r₁) ^ 2) ≤ 0) ∧
      (∀ r₂ : Fin s₂, yU₀ r₂ k * s.cUndes r₂ - s.sUndes r₂ +
        ΩU r₂ * √(∑ ℓ : Fin L, (yUDev r₂ k ℓ * s.cUndes r₂) ^ 2) ≤ 0) ∧
      (∀ d : Fin D,
        z₀ d k * s.b d - s.sInt d + Ωz d * √(∑ ℓ : Fin L, (zDev d k ℓ * s.b d) ^ 2) ≤ 0) ∧
      0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) ∧
      (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂) := Iff.rfl

lemma isOptimalSecondStageEllip_iff {D s₁ s₂ n L : ℕ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {Ωz : Fin D → ℝ} {ΩD : Fin s₁ → ℝ} {ΩU : Fin s₂ → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n} :
    IsOptimalSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s ↔
      IsFeasibleSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s ∧
        ∀ s', IsFeasibleSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s' →
          s'.w ≤ s.w := Iff.rfl

@[simp, grind =] lemma isFeasibleSecondStageEllipLiteral_iff {D s₁ s₂ n L : ℕ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {Ωz : Fin D → ℝ} {ΩD : Fin s₁ → ℝ} {ΩU : Fin s₂ → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n} :
    IsFeasibleSecondStageEllipLiteral z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s ↔
      s.w - s.p - ((∑ r₁ : Fin s₁, s.cDes r₁) - (∑ r₂ : Fin s₂, s.cUndes r₂)) /
        ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧ s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 1 ∧
      (∀ d : Fin D, -s.p * z₀ d k + (∑ j : Fin n, z₀ d j * s.lam j) + s.sInt d +
        Ωz d * √(∑ ℓ, ((∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ) ^ 2) ≤ 0) ∧
      (∀ r₁ : Fin s₁, s.p * yD₀ r₁ k - (∑ j : Fin n, yD₀ r₁ j * s.lam j) + s.sDes r₁ +
        ΩD r₁ * √(∑ ℓ, (s.p * yDDev r₁ k ℓ - ∑ j, yDDev r₁ j ℓ * s.lam j) ^ 2) ≤ 0) ∧
      (∀ r₂ : Fin s₂, -s.p * yU₀ r₂ k + (∑ j : Fin n, yU₀ r₂ j * s.lam j) + s.sUndes r₂ +
        ΩU r₂ * √(∑ ℓ, ((∑ j, yUDev r₂ j ℓ * s.lam j) - s.p * yUDev r₂ k ℓ) ^ 2) ≤ 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧
      (∀ r₁ : Fin s₁, yD₀ r₁ k * s.cDes r₁ - s.sDes r₁ +
        ΩD r₁ * √(∑ ℓ : Fin L, (yDDev r₁ k ℓ * s.cDes r₁) ^ 2) ≤ 0) ∧
      (∀ r₂ : Fin s₂, yU₀ r₂ k * s.cUndes r₂ - s.sUndes r₂ +
        ΩU r₂ * √(∑ ℓ : Fin L, (yUDev r₂ k ℓ * s.cUndes r₂) ^ 2) ≤ 0) ∧
      (∀ d : Fin D,
        z₀ d k * s.b d - s.sInt d + Ωz d * √(∑ ℓ : Fin L, (zDev d k ℓ * s.b d) ^ 2) ≤ 0) ∧
      0 < s.p ∧ (∀ j : Fin n, s.lam j = 0) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) ∧
      (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂) := Iff.rfl

@[simp, grind =] lemma isFeasibleSecondStageEllipNegSign_iff {D s₁ s₂ n L : ℕ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {Ωz : Fin D → ℝ} {ΩD : Fin s₁ → ℝ} {ΩU : Fin s₂ → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n} :
    IsFeasibleSecondStageEllipNegSign z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s ↔
      s.w - s.p - ((∑ r₁ : Fin s₁, s.cDes r₁) - (∑ r₂ : Fin s₂, s.cUndes r₂)) /
        ((s₁ + s₂ : ℕ) : ℝ) ≤ 0 ∧ s.p - (∑ d : Fin D, s.b d) / (D : ℝ) ≤ 1 ∧
      (∀ d : Fin D, -s.p * z₀ d k + (∑ j : Fin n, z₀ d j * s.lam j) + s.sInt d +
        Ωz d * √(∑ ℓ, ((∑ j, zDev d j ℓ * s.lam j) - s.p * zDev d k ℓ) ^ 2) ≤ 0) ∧
      (∀ r₁ : Fin s₁, s.p * yD₀ r₁ k - (∑ j : Fin n, yD₀ r₁ j * s.lam j) + s.sDes r₁ +
        ΩD r₁ * √(∑ ℓ, (s.p * yDDev r₁ k ℓ - ∑ j, yDDev r₁ j ℓ * s.lam j) ^ 2) ≤ 0) ∧
      (∀ r₂ : Fin s₂, -s.p * yU₀ r₂ k + (∑ j : Fin n, yU₀ r₂ j * s.lam j) + s.sUndes r₂ +
        ΩU r₂ * √(∑ ℓ, ((∑ j, yUDev r₂ j ℓ * s.lam j) - s.p * yUDev r₂ k ℓ) ^ 2) ≤ 0) ∧
      s.p - ∑ j : Fin n, s.lam j = 0 ∧
      (∀ r₁ : Fin s₁, yD₀ r₁ k * s.cDes r₁ - s.sDes r₁ +
        ΩD r₁ * √(∑ ℓ : Fin L, (yDDev r₁ k ℓ * s.cDes r₁) ^ 2) ≤ 0) ∧
      (∀ r₂ : Fin s₂, yU₀ r₂ k * s.cUndes r₂ - s.sUndes r₂ +
        ΩU r₂ * √(∑ ℓ : Fin L, (yUDev r₂ k ℓ * s.cUndes r₂) ^ 2) ≤ 0) ∧
      (∀ d : Fin D,
        z₀ d k * s.b d - s.sInt d + Ωz d * √(∑ ℓ : Fin L, (zDev d k ℓ * s.b d) ^ 2) ≤ 0) ∧
      0 < s.p ∧ (∀ j : Fin n, 0 ≤ s.lam j) ∧ (∀ d : Fin D, 0 ≤ s.sInt d) ∧
      (∀ r₁ : Fin s₁, 0 ≤ s.sDes r₁) ∧ (∀ r₂ : Fin s₂, 0 ≤ s.sUndes r₂) := Iff.rfl

/-- Constraint-by-constraint robust counterpart equivalence between `IsFeasibleRobustStage2`
under ellipsoidal uncertainty sets and `IsFeasibleSecondStageEllip` (`thm3`). -/
theorem isFeasibleRobustStage2_ellipsoidal_iff {D s₁ s₂ n L : ℕ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {Ωz : Fin D → ℝ} {ΩD : Fin s₁ → ℝ} {ΩU : Fin s₂ → ℝ}
    (hΩz : ∀ d : Fin D, 0 ≤ Ωz d) (hΩD : ∀ r₁ : Fin s₁, 0 ≤ ΩD r₁)
    (hΩU : ∀ r₂ : Fin s₂, 0 ≤ ΩU r₂) (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) :
    IsFeasibleRobustStage2 z₀ zDev yD₀ yDDev yU₀ yUDev
      (fun d ↦ ellipsoidalSet L (Ωz d)) (fun r₁ ↦ ellipsoidalSet L (ΩD r₁))
      (fun r₂ ↦ ellipsoidalSet L (ΩU r₂)) k s ↔
      IsFeasibleSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s := by
  have hflip (a₀ : Fin n → ℝ) (aDev : Fin n → Fin L → ℝ) (c : ℝ) (ζ : Fin L → ℝ) :
      -(s.p * (a₀ k + aDev k ⬝ᵥ ζ)) + (∑ j : Fin n, (a₀ j + aDev j ⬝ᵥ ζ) * s.lam j) + c =
        -(s.p * (a₀ k + aDev k ⬝ᵥ ζ) -
          (∑ j : Fin n, (a₀ j + aDev j ⬝ᵥ ζ) * s.lam j) - c) := by ring
  rw [isFeasibleRobustStage2_iff, isFeasibleSecondStageEllip_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (forall_congr' fun d ↦ ?_) (and_congr (forall_congr' fun r₁ ↦ ?_)
      (and_congr (forall_congr' fun r₂ ↦ ?_) (and_congr_right fun _ ↦
        and_congr (forall_congr' fun r₁ ↦ ?_) (and_congr (forall_congr' fun r₂ ↦ ?_)
          (and_congr (forall_congr' fun d ↦ ?_) Iff.rfl)))))
  · simp_rw [hflip, affine_neg_slack_constraint_eq]
    exact forall_mem_ellipsoidalSet_add_dotProduct_le_iff (hΩz d) _ _
  · simp_rw [affine_pos_slack_constraint_eq]
    exact forall_mem_ellipsoidalSet_add_dotProduct_le_iff (hΩD r₁) _ _
  · simp_rw [hflip, affine_neg_slack_constraint_eq]
    exact forall_mem_ellipsoidalSet_add_dotProduct_le_iff (hΩU r₂) _ _
  · simp_rw [affine_scalar_mul_sub_eq]
    rw [forall_mem_ellipsoidalSet_add_dotProduct_le_iff (hΩD r₁), sum_sq_smul_comm]
  · simp_rw [affine_scalar_mul_sub_eq]
    rw [forall_mem_ellipsoidalSet_add_dotProduct_le_iff (hΩU r₂), sum_sq_smul_comm]
  · simp_rw [affine_scalar_mul_sub_eq]
    rw [forall_mem_ellipsoidalSet_add_dotProduct_le_iff (hΩz d), sum_sq_smul_comm]

/-- Optimality equivalence for `thm3` between robust Stage 2 under ellipsoidal sets and the
repaired second-order cone formulation `Secondstageellip`. -/
theorem thm3_secondStageEllip_optimal_iff {D s₁ s₂ n L : ℕ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {Ωz : Fin D → ℝ} {ΩD : Fin s₁ → ℝ} {ΩU : Fin s₂ → ℝ}
    (hΩz : ∀ d : Fin D, 0 ≤ Ωz d) (hΩD : ∀ r₁ : Fin s₁, 0 ≤ ΩD r₁)
    (hΩU : ∀ r₂ : Fin s₂, 0 ≤ ΩU r₂) (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) :
    IsOptimalRobustStage2 z₀ zDev yD₀ yDDev yU₀ yUDev
      (fun d ↦ ellipsoidalSet L (Ωz d)) (fun r₁ ↦ ellipsoidalSet L (ΩD r₁))
      (fun r₂ ↦ ellipsoidalSet L (ΩU r₂)) k s ↔
      IsOptimalSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s := by
  simp only [isOptimalRobustStage2_iff, isOptimalSecondStageEllip_iff,
    isFeasibleRobustStage2_ellipsoidal_iff hΩz hΩD hΩU]

/-- Self-evaluation feasibility at `w = 1` for the repaired Stage 2 ellipsoidal model. -/
theorem isFeasibleSecondStageEllip_selfEval {D s₁ s₂ n L : ℕ}
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (Ωz : Fin D → ℝ) (ΩD : Fin s₁ → ℝ) (ΩU : Fin s₂ → ℝ) (k : Fin n) :
    IsFeasibleSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k
      ⟨1, 1, fun j ↦ if j = k then 1 else 0, 0, 0, 0, 0, 0, 0⟩ := by
  classical
  rw [isFeasibleSecondStageEllip_iff]; dsimp only
  refine ⟨by simp, by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp,
    by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, zero_lt_one,
    fun _ ↦ by split_ifs <;> norm_num, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Stage 2 ellipsoidal efficiency bound (`Thm.effi4`): every optimal solution of the repaired
Stage 2 ellipsoidal model satisfies `1 ≤ s.w` and `stage2Eff s ∈ Set.Ioc 0 1`. -/
theorem thm_effi4 {D s₁ s₂ n L : ℕ}
    {z₀ : Matrix (Fin D) (Fin n) ℝ} {zDev : Fin D → Fin n → Fin L → ℝ}
    {yD₀ : Matrix (Fin s₁) (Fin n) ℝ} {yDDev : Fin s₁ → Fin n → Fin L → ℝ}
    {yU₀ : Matrix (Fin s₂) (Fin n) ℝ} {yUDev : Fin s₂ → Fin n → Fin L → ℝ}
    {Ωz : Fin D → ℝ} {ΩD : Fin s₁ → ℝ} {ΩU : Fin s₂ → ℝ}
    {k : Fin n} {s : Stage2EpigraphPoint D s₁ s₂ n}
    (hs : IsOptimalSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s) :
    1 ≤ s.w ∧ stage2Eff s ∈ Set.Ioc 0 1 := by
  have hw : 1 ≤ s.w :=
    (isOptimalSecondStageEllip_iff.mp hs).2 _
      (isFeasibleSecondStageEllip_selfEval z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k)
  rw [stage2Eff_def]
  exact ⟨hw, one_div_pos.mpr (by linarith), div_le_one_of_le₀ hw (by linarith)⟩

/-- Overall efficiency equals `1` if and only if both Stage 1 and Stage 2 efficiencies equal `1`
(repairing the typo `E_k^{2*} = 1` and `E_k^{2*} = 1` at `template.tex:709`). -/
theorem ellipsoidal_overallEff_eq_one_iff {e1 e2 : ℝ}
    (he1 : e1 ∈ Set.Ioc 0 1) (he2 : e2 ∈ Set.Ioc 0 1) :
    overallEff e1 e2 = 1 ↔ e1 = 1 ∧ e2 = 1 := by
  rw [overallEff_def]
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; norm_num⟩
  have h1 : 1 ≤ e1 := by nlinarith [he1.1, he2.1, he2.2]
  have h2 : 1 ≤ e2 := by nlinarith [he1.1, he1.2, he2.1]
  exact ⟨le_antisymm he1.2 h1, le_antisymm he2.2 h2⟩

end Stage2Ellipsoidal

/-! ### 3. Stage 2 Literal Errata Witnesses, Zero-Radius Collapse, and `Fin 2` Witness -/

section ZeroRadiusAndWitness

private noncomputable def ellipUnitVec : Fin 2 → ℝ :=
  fun ℓ ↦ if ℓ = 0 then (3 : ℝ) / 5 else 4 / 5

private lemma sqrt_sum_sq_mul_ellipUnitVec (a : ℝ) :
    √(∑ ℓ : Fin 2, (a * ellipUnitVec ℓ) ^ 2) = |a| := by
  have hsum : ∑ ℓ : Fin 2, (a * ellipUnitVec ℓ) ^ 2 = a ^ 2 := by
    rw [Fin.sum_univ_two]; simp [ellipUnitVec]; ring
  rw [hsum, Real.sqrt_sq_eq_abs]

private noncomputable def exX0 : Matrix (Fin 1) (Fin 2) ℝ := fun _ j ↦ if j = 0 then 2 else 4
private noncomputable def exZ0 : Matrix (Fin 1) (Fin 2) ℝ := fun _ _ ↦ 2
private noncomputable def exYD0 : Matrix (Fin 1) (Fin 2) ℝ := fun _ j ↦ if j = 0 then 4 else 2
private noncomputable def exYU0 : Matrix (Fin 1) (Fin 2) ℝ := fun _ j ↦ if j = 0 then 2 else 4
private noncomputable def exDev12 : Fin 1 → Fin 2 → Fin 2 → ℝ :=
  fun _ j ℓ ↦ (if j = 0 then 1 else 2) * ellipUnitVec ℓ
private noncomputable def exDevZ : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ _ ℓ ↦ ellipUnitVec ℓ
private noncomputable def exRad : Fin 1 → ℝ := fun _ ↦ 1 / 2

private lemma ex_x0_pos : ∀ i j, 0 < exX0 i j := fun _ j ↦ by fin_cases j <;> simp [exX0]
private lemma ex_z0_pos : ∀ d j, 0 < exZ0 d j := fun _ _ ↦ by simp [exZ0]
private lemma ex_yD0_pos : ∀ r₁ j, 0 < exYD0 r₁ j := fun _ j ↦ by fin_cases j <;> simp [exYD0]
private lemma ex_yU0_pos : ∀ r₂ j, 0 < exYU0 r₂ j := fun _ j ↦ by fin_cases j <;> simp [exYU0]
private lemma ex_rad_pos : ∀ i, 0 < exRad i := fun _ ↦ by simp [exRad]
private lemma ex_devZ_ne : ∀ d j ℓ, exDevZ d j ℓ ≠ 0 :=
  fun _ _ ℓ ↦ by fin_cases ℓ <;> simp [exDevZ, ellipUnitVec]
private lemma ex_dev12_ne : ∀ i j ℓ, exDev12 i j ℓ ≠ 0 :=
  fun _ j ℓ ↦ by fin_cases j <;> fin_cases ℓ <;> simp [exDev12, ellipUnitVec]

private lemma sqrt_exDev12_sum (k : Fin 2) (p : ℝ) (lam : Fin 2 → ℝ) :
    √(∑ ℓ : Fin 2, ((∑ j : Fin 2, exDev12 0 j ℓ * lam j) - p * exDev12 0 k ℓ) ^ 2) =
      |lam 0 + 2 * lam 1 - p * (if k = 0 then 1 else 2)| := by
  have h : ∀ ℓ : Fin 2, (∑ j : Fin 2, exDev12 0 j ℓ * lam j) - p * exDev12 0 k ℓ =
      (lam 0 + 2 * lam 1 - p * (if k = 0 then 1 else 2)) * ellipUnitVec ℓ :=
    fun ℓ ↦ by rw [Fin.sum_univ_two]; fin_cases k <;> simp [exDev12] <;> ring
  simp_rw [h, sqrt_sum_sq_mul_ellipUnitVec]

private lemma sqrt_exDev12_sum_neg (k : Fin 2) (p : ℝ) (lam : Fin 2 → ℝ) :
    √(∑ ℓ : Fin 2, (p * exDev12 0 k ℓ - ∑ j : Fin 2, exDev12 0 j ℓ * lam j) ^ 2) =
      |p * (if k = 0 then 1 else 2) - (lam 0 + 2 * lam 1)| := by
  have h : ∀ ℓ : Fin 2, p * exDev12 0 k ℓ - ∑ j : Fin 2, exDev12 0 j ℓ * lam j =
      (p * (if k = 0 then 1 else 2) - (lam 0 + 2 * lam 1)) * ellipUnitVec ℓ :=
    fun ℓ ↦ by rw [Fin.sum_univ_two]; fin_cases k <;> simp [exDev12] <;> ring
  simp_rw [h, sqrt_sum_sq_mul_ellipUnitVec]

private lemma sqrt_exDev12_scalar (k : Fin 2) (a : ℝ) :
    √(∑ ℓ : Fin 2, (exDev12 0 k ℓ * a) ^ 2) = |(if k = 0 then 1 else 2) * a| := by
  have h : ∀ ℓ : Fin 2, exDev12 0 k ℓ * a = ((if k = 0 then 1 else 2) * a) * ellipUnitVec ℓ :=
    fun ℓ ↦ by fin_cases k <;> simp [exDev12] <;> ring
  simp_rw [h, sqrt_sum_sq_mul_ellipUnitVec]

private lemma sqrt_exDevZ_sum (k : Fin 2) (p : ℝ) (lam : Fin 2 → ℝ) :
    √(∑ ℓ : Fin 2, ((∑ j : Fin 2, exDevZ 0 j ℓ * lam j) - p * exDevZ 0 k ℓ) ^ 2) =
      |lam 0 + lam 1 - p| := by
  have h : ∀ ℓ : Fin 2, (∑ j : Fin 2, exDevZ 0 j ℓ * lam j) - p * exDevZ 0 k ℓ =
      (lam 0 + lam 1 - p) * ellipUnitVec ℓ :=
    fun ℓ ↦ by rw [Fin.sum_univ_two]; simp [exDevZ]; ring
  simp_rw [h, sqrt_sum_sq_mul_ellipUnitVec]

private lemma sqrt_exDevZ_sum_neg (k : Fin 2) (p : ℝ) (lam : Fin 2 → ℝ) :
    √(∑ ℓ : Fin 2, (p * exDevZ 0 k ℓ - ∑ j : Fin 2, exDevZ 0 j ℓ * lam j) ^ 2) =
      |p - (lam 0 + lam 1)| := by
  have h : ∀ ℓ : Fin 2, p * exDevZ 0 k ℓ - ∑ j : Fin 2, exDevZ 0 j ℓ * lam j =
      (p - (lam 0 + lam 1)) * ellipUnitVec ℓ :=
    fun ℓ ↦ by rw [Fin.sum_univ_two]; simp [exDevZ]; ring
  simp_rw [h, sqrt_sum_sq_mul_ellipUnitVec]

private lemma sqrt_exDevZ_scalar (k : Fin 2) (a : ℝ) :
    √(∑ ℓ : Fin 2, (exDevZ 0 k ℓ * a) ^ 2) = |a| := by
  have h : ∀ ℓ : Fin 2, exDevZ 0 k ℓ * a = a * ellipUnitVec ℓ := fun ℓ ↦ by simp [exDevZ]; ring
  simp_rw [h, sqrt_sum_sq_mul_ellipUnitVec]

private lemma exSecondStageNegSign_feasible (M : ℝ) (hM : 0 ≤ M) :
    IsFeasibleSecondStageEllipNegSign exZ0 exDevZ exYD0 exDev12 exYU0 exDev12
      exRad exRad exRad 0
      ⟨1 + M / 2, 1, fun j ↦ if j = 0 then 1 else 0, 0, 0, 0, 0, 0, fun _ ↦ -M⟩ := by
  rw [isFeasibleSecondStageEllipNegSign_iff]; dsimp only
  refine ⟨by norm_num, by simp, Fin.forall_fin_one.mpr (by simp [exZ0, exDevZ]),
      Fin.forall_fin_one.mpr (by simp [exYD0, exDev12]),
      Fin.forall_fin_one.mpr (by simp [exYU0, exDev12]), by simp, Fin.forall_fin_one.mpr (by simp),
      Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr (by simp), zero_lt_one,
      fun j ↦ by fin_cases j <;> simp, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  simp only [Pi.zero_apply, sub_zero, exYU0, ↓reduceIte, exRad]
  rw [sqrt_exDev12_scalar 0 (-M)]
  simp only [↓reduceIte, one_mul, abs_neg, abs_of_nonneg hM]; linarith

/-- The literal Stage 2 ellipsoidal model with `s.lam j = 0` (`template.tex:699`) is infeasible
for all data because `0 < s.p` contradicts `s.p - ∑ j, s.lam j = 0`. -/
theorem secondStageEllip_literal_not_feasible {D s₁ s₂ n L : ℕ}
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (Ωz : Fin D → ℝ) (ΩD : Fin s₁ → ℝ) (ΩU : Fin s₂ → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) :
    ¬ IsFeasibleSecondStageEllipLiteral z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s := by
  intro hs
  rw [isFeasibleSecondStageEllipLiteral_iff] at hs
  rcases hs with ⟨_, _, _, _, _, hlamSum, _, _, _, hpPos, hlamZero, _⟩
  have hsum : ∑ j : Fin n, s.lam j = 0 := Finset.sum_eq_zero fun j _ ↦ hlamZero j
  linarith

/-- Non-degenerate `Fin 2` witness with positive data, positive radii, and nonzero deviations
showing that the literal `Secondstageellip` (`template.tex:699` `λ' = 0`) has an empty feasible
set whereas the repaired formulation `IsFeasibleSecondStageEllip` is nonempty. -/
theorem exists_secondStageEllip_literal_empty :
    ∃ (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yD₀ : Matrix (Fin 1) (Fin 2) ℝ) (yDDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yU₀ : Matrix (Fin 1) (Fin 2) ℝ) (yUDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (Ωz : Fin 1 → ℝ) (ΩD : Fin 1 → ℝ) (ΩU : Fin 1 → ℝ) (k : Fin 2),
      (∀ d j, 0 < z₀ d j) ∧ (∀ r₁ j, 0 < yD₀ r₁ j) ∧ (∀ r₂ j, 0 < yU₀ r₂ j) ∧
      (∀ d, 0 < Ωz d) ∧ (∀ r₁, 0 < ΩD r₁) ∧ (∀ r₂, 0 < ΩU r₂) ∧
      (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧ (∀ r₁ j ℓ, yDDev r₁ j ℓ ≠ 0) ∧
      (∀ r₂ j ℓ, yUDev r₂ j ℓ ≠ 0) ∧
      {s : Stage2EpigraphPoint 1 1 1 2 |
        IsFeasibleSecondStageEllipLiteral z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s} = ∅ ∧
      (∃ s : Stage2EpigraphPoint 1 1 1 2,
        IsFeasibleSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s) := by
  refine ⟨exZ0, exDevZ, exYD0, exDev12, exYU0, exDev12, exRad, exRad, exRad, 0, ex_z0_pos,
    ex_yD0_pos, ex_yU0_pos, ex_rad_pos, ex_rad_pos, ex_rad_pos, ex_devZ_ne, ex_dev12_ne,
    ex_dev12_ne, ?_, ⟨_, isFeasibleSecondStageEllip_selfEval exZ0 exDevZ exYD0 exDev12 exYU0
      exDev12 exRad exRad exRad 0⟩⟩
  ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact secondStageEllip_literal_not_feasible _ _ _ _ _ _ _ _ _ _ _

/-- Non-degenerate `Fin 2` witness showing that even with `0 ≤ s.lam` restored, retaining the
literal `-` sign on `cUndes` (`template.tex:689`) makes `Secondstageellip` unbounded above. -/
theorem exists_secondStageEllip_literal_sign_unbounded :
    ∃ (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yD₀ : Matrix (Fin 1) (Fin 2) ℝ) (yDDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yU₀ : Matrix (Fin 1) (Fin 2) ℝ) (yUDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (Ωz : Fin 1 → ℝ) (ΩD : Fin 1 → ℝ) (ΩU : Fin 1 → ℝ) (k : Fin 2),
      (∀ d j, 0 < z₀ d j) ∧ (∀ r₁ j, 0 < yD₀ r₁ j) ∧ (∀ r₂ j, 0 < yU₀ r₂ j) ∧
      (∀ d, 0 < Ωz d) ∧ (∀ r₁, 0 < ΩD r₁) ∧ (∀ r₂, 0 < ΩU r₂) ∧
      (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧ (∀ r₁ j ℓ, yDDev r₁ j ℓ ≠ 0) ∧
      (∀ r₂ j ℓ, yUDev r₂ j ℓ ≠ 0) ∧
      (∀ W : ℝ, ∃ s : Stage2EpigraphPoint 1 1 1 2,
        IsFeasibleSecondStageEllipNegSign z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s ∧ W < s.w) ∧
      (¬ ∃ sStar : Stage2EpigraphPoint 1 1 1 2,
        IsFeasibleSecondStageEllipNegSign z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k sStar ∧
        ∀ s' : Stage2EpigraphPoint 1 1 1 2,
          IsFeasibleSecondStageEllipNegSign z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU k s' →
            s'.w ≤ sStar.w) := by
  refine ⟨exZ0, exDevZ, exYD0, exDev12, exYU0, exDev12, exRad, exRad, exRad, 0, ex_z0_pos,
    ex_yD0_pos, ex_yU0_pos, ex_rad_pos, ex_rad_pos, ex_rad_pos, ex_devZ_ne, ex_dev12_ne,
    ex_dev12_ne, fun W ↦ ⟨_, exSecondStageNegSign_feasible (max 0 (2 * W)) (le_max_left _ _),
      by dsimp only; linarith [le_max_right (0 : ℝ) (2 * W)]⟩, ?_⟩
  rintro ⟨sStar, _, hmax⟩
  have hle := hmax _ (exSecondStageNegSign_feasible (max 0 (2 * sStar.w)) (le_max_left _ _))
  dsimp only at hle; linarith [le_max_right (0 : ℝ) (2 * sStar.w)]

/-- At zero ellipsoidal radii `Ωx = 0, Ωz = 0`, Stage 1 robust feasibility `mod1.14` reduces
exactly to deterministic Model `mod004`. -/
theorem mod114_zero_radius_iff_mod004 {m D n L : ℕ}
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) :
    IsFeasibleMod114 x₀ xDev z₀ zDev 0 0 k s ↔ IsFeasibleMod004 x₀ z₀ k s := by
  rw [isFeasibleMod114_iff, isFeasibleMod004_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (forall_congr' fun _ ↦ ?_) (and_congr (forall_congr' fun _ ↦ ?_)
      (and_congr (forall_congr' fun _ ↦ ?_) (and_congr (forall_congr' fun _ ↦ ?_) Iff.rfl))) <;>
    simp only [Pi.zero_apply, zero_mul, add_zero]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At zero ellipsoidal radii, Stage 1 optimality in `mod1.14` reduces to `mod004`. -/
theorem isOptimalMod114_zero_radius_iff_mod004 {m D n L : ℕ}
    (x₀ : Matrix (Fin m) (Fin n) ℝ) (xDev : Fin m → Fin n → Fin L → ℝ)
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage1EpigraphPoint m D n) :
    IsOptimalMod114 x₀ xDev z₀ zDev 0 0 k s ↔ IsOptimalMod004 x₀ z₀ k s := by
  rw [isOptimalMod114_iff, isOptimalMod004_iff, mod114_zero_radius_iff_mod004 x₀ xDev z₀ zDev]
  exact and_congr_right fun _ ↦ forall_congr' fun s' ↦
    by rw [mod114_zero_radius_iff_mod004 x₀ xDev z₀ zDev]

/-- At zero ellipsoidal radii `Ωz = 0, ΩD = 0, ΩU = 0`, Stage 2 robust feasibility
`IsFeasibleSecondStageEllip` reduces exactly to deterministic Model `09`. -/
theorem secondStageEllip_zero_radius_iff_mod09 {D s₁ s₂ n L : ℕ}
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) :
    IsFeasibleSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev 0 0 0 k s ↔
      IsFeasibleMod09 z₀ yD₀ yU₀ k s := by
  rw [isFeasibleSecondStageEllip_iff, isFeasibleMod09_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (forall_congr' fun _ ↦ ?_) (and_congr (forall_congr' fun _ ↦ ?_)
      (and_congr (forall_congr' fun _ ↦ ?_) (and_congr_right fun _ ↦
        and_congr (forall_congr' fun _ ↦ ?_) (and_congr (forall_congr' fun _ ↦ ?_)
          (and_congr (forall_congr' fun _ ↦ ?_) Iff.rfl))))) <;>
    simp only [Pi.zero_apply, zero_mul, add_zero]
  · exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At zero ellipsoidal radii, Stage 2 optimality in `Secondstageellip` reduces to Model `09`. -/
theorem isOptimalSecondStageEllip_zero_radius_iff_mod09 {D s₁ s₂ n L : ℕ}
    (z₀ : Matrix (Fin D) (Fin n) ℝ) (zDev : Fin D → Fin n → Fin L → ℝ)
    (yD₀ : Matrix (Fin s₁) (Fin n) ℝ) (yDDev : Fin s₁ → Fin n → Fin L → ℝ)
    (yU₀ : Matrix (Fin s₂) (Fin n) ℝ) (yUDev : Fin s₂ → Fin n → Fin L → ℝ)
    (k : Fin n) (s : Stage2EpigraphPoint D s₁ s₂ n) :
    IsOptimalSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev 0 0 0 k s ↔
      IsOptimalMod09 z₀ yD₀ yU₀ k s := by
  rw [isOptimalSecondStageEllip_iff, isOptimalMod09_iff,
    secondStageEllip_zero_radius_iff_mod09 z₀ zDev yD₀ yDDev yU₀ yUDev]
  exact and_congr_right fun _ ↦ forall_congr' fun s' ↦
    by rw [secondStageEllip_zero_radius_iff_mod09 z₀ zDev yD₀ yDDev yU₀ yUDev]

private lemma ex_stage1_k0_opt :
    IsOptimalMod114 exX0 exDev12 exZ0 exDevZ exRad exRad 0
      ⟨1, 1, fun j ↦ if j = 0 then 1 else 0, 0, 0, 0, 0⟩ := by
  rw [isOptimalMod114_iff]
  refine ⟨isFeasibleMod114_selfEval exX0 exDev12 exZ0 exDevZ exRad exRad 0, fun s' hs' ↦ ?_⟩
  rw [isFeasibleMod114_iff] at hs'
  rcases hs' with ⟨hw', ha', hx', hz', hb', haB', hlamSum', _, hlamN', hsM', hsI'⟩
  have hx0 := hx' 0; have hz0 := hz' 0; have hb0 := hb' 0; have ha0 := haB' 0
  rw [sqrt_exDev12_sum] at hx0; rw [sqrt_exDevZ_sum_neg] at hz0
  rw [sqrt_exDevZ_scalar] at hb0; rw [sqrt_exDev12_scalar] at ha0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.isValue, h10, ↓reduceIte, one_mul, mul_one, Fin.sum_univ_one, Fin.sum_univ_two,
    exX0, exZ0, exRad, Nat.cast_one, div_one] at hw' ha' hx0 hz0 hb0 ha0 hlamSum'
  have h1 : s'.lam 1 = 0 := by
    have hp : s'.lam 0 + 2 * s'.lam 1 - s'.p = s'.lam 1 := by linarith
    have habs : s'.lam 1 ≤ |s'.lam 0 + 2 * s'.lam 1 - s'.p| := by rw [hp]; exact le_abs_self _
    linarith [hlamN' 1, hsM' 0]
  have hsm : s'.sMinus 0 = 0 := by linarith [abs_nonneg (s'.lam 0 + 2 * s'.lam 1 - s'.p), hsM' 0]
  have hsi : s'.sInt 0 = 0 := by linarith [abs_nonneg (s'.p - (s'.lam 0 + s'.lam 1)), hsI' 0]
  have ha_le : s'.a 0 ≤ 0 := by linarith [neg_le_abs (s'.a 0)]
  have hb_le : s'.b 0 ≤ 0 := by linarith [neg_le_abs (s'.b 0)]
  dsimp only; linarith

private lemma ex_stage1_k1_opt :
    IsOptimalMod114 exX0 exDev12 exZ0 exDevZ exRad exRad 1
      ⟨10 / 7, 10 / 7, fun j ↦ if j = 0 then 10 / 7 else 0,
        fun _ ↦ 15 / 7, fun _ ↦ 0, fun _ ↦ 3 / 7, fun _ ↦ 0⟩ := by
  rw [isOptimalMod114_iff]; constructor
  · rw [isFeasibleMod114_iff]; dsimp only
    refine ⟨by norm_num, by norm_num,
      Fin.forall_fin_one.mpr (by rw [sqrt_exDev12_sum]; simp [exX0, exRad]; norm_num),
      Fin.forall_fin_one.mpr (by rw [sqrt_exDevZ_sum_neg]; simp [exZ0, exRad]; norm_num),
      Fin.forall_fin_one.mpr (by simp),
      Fin.forall_fin_one.mpr (by rw [sqrt_exDev12_scalar]; simp [exX0, exRad]; norm_num),
      by simp, by norm_num, fun j ↦ by fin_cases j <;> norm_num, fun _ ↦ by norm_num,
      fun _ ↦ le_rfl⟩
  · intro s' hs'; rw [isFeasibleMod114_iff] at hs'
    rcases hs' with ⟨hw', ha', hx', hz', hb', haB', hlamSum', _, hlamN', _, hsI'⟩
    have hx0 := hx' 0; have hz0 := hz' 0; have hb0 := hb' 0; have ha0 := haB' 0
    rw [sqrt_exDev12_sum] at hx0; rw [sqrt_exDevZ_sum_neg] at hz0
    rw [sqrt_exDevZ_scalar] at hb0; rw [sqrt_exDev12_scalar] at ha0
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.isValue, h10, ↓reduceIte, Nat.cast_one, div_one, Fin.sum_univ_one,
      Fin.sum_univ_two, exX0, exZ0, exRad] at hw' ha' hx0 hz0 hb0 ha0 hlamSum'
    have hsm : s'.sMinus 0 ≤ 3 / 2 * s'.lam 0 := by
      have hn : s'.lam 0 + 2 * s'.lam 1 - s'.p * 2 = -s'.lam 0 := by linarith
      have habs : s'.lam 0 ≤ |s'.lam 0 + 2 * s'.lam 1 - s'.p * 2| := by
        rw [hn, abs_neg]; exact le_abs_self _
      linarith
    have ha_le : 5 * s'.a 0 ≤ 3 / 2 * s'.lam 0 := by
      have habs : 2 * s'.a 0 ≤ |2 * s'.a 0| := le_abs_self _
      by_cases hsign : 0 ≤ s'.a 0 <;> [linarith; (push Not at hsign; linarith [hlamN' 0])]
    have hsi : s'.sInt 0 = 0 := by linarith [abs_nonneg (s'.p - (s'.lam 0 + s'.lam 1)), hsI' 0]
    have hb_le : s'.b 0 ≤ 0 := by linarith [neg_le_abs (s'.b 0)]
    dsimp only; linarith [hlamN' 0, hlamN' 1]

private lemma ex_stage2_k0_opt :
    IsOptimalSecondStageEllip exZ0 exDevZ exYD0 exDev12 exYU0 exDev12 exRad exRad exRad 0
      ⟨1, 1, fun j ↦ if j = 0 then 1 else 0, 0, 0, 0, 0, 0, 0⟩ := by
  rw [isOptimalSecondStageEllip_iff]
  refine ⟨isFeasibleSecondStageEllip_selfEval exZ0 exDevZ exYD0 exDev12 exYU0 exDev12
    exRad exRad exRad 0, fun t' ht' ↦ ?_⟩
  rw [isFeasibleSecondStageEllip_iff] at ht'
  rcases ht' with ⟨hw', hb', hz', hD', hU', hlamSum', hcD', hcU', hbb', _, hlamN',
    hsI', hsD', hsU'⟩
  have hz0 := hz' 0; have hD0 := hD' 0; have hU0 := hU' 0
  have hcD0 := hcD' 0; have hcU0 := hcU' 0; have hbb0 := hbb' 0
  rw [sqrt_exDevZ_sum] at hz0; rw [sqrt_exDev12_sum_neg] at hD0; rw [sqrt_exDev12_sum] at hU0
  rw [sqrt_exDev12_scalar] at hcD0 hcU0; rw [sqrt_exDevZ_scalar] at hbb0
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.isValue, h10, ↓reduceIte, one_mul, mul_one, Fin.sum_univ_one, Fin.sum_univ_two,
    exZ0, exYD0, exYU0, exRad, Nat.cast_one, Nat.cast_add, div_one]
    at hw' hb' hz0 hD0 hU0 hcD0 hcU0 hbb0 hlamSum'
  have hlam1 : t'.lam 1 = 0 := by
    have hp : t'.lam 0 + 2 * t'.lam 1 - t'.p = t'.lam 1 := by linarith
    have habs : t'.lam 1 ≤ |t'.lam 0 + 2 * t'.lam 1 - t'.p| := by rw [hp]; exact le_abs_self _
    linarith [hlamN' 1, hsU' 0]
  have hsi : t'.sInt 0 = 0 := by linarith [abs_nonneg (t'.lam 0 + t'.lam 1 - t'.p), hsI' 0]
  have hsd : t'.sDes 0 = 0 := by linarith [abs_nonneg (t'.p - (t'.lam 0 + 2 * t'.lam 1)), hsD' 0]
  have hsu : t'.sUndes 0 = 0 := by linarith [abs_nonneg (t'.lam 0 + 2 * t'.lam 1 - t'.p), hsU' 0]
  have hcD : t'.cDes 0 ≤ 0 := by linarith [neg_le_abs (t'.cDes 0)]
  have hcU : t'.cUndes 0 ≤ 0 := by linarith [neg_le_abs (t'.cUndes 0)]
  have hb : t'.b 0 ≤ 0 := by linarith [neg_le_abs (t'.b 0)]
  dsimp only; norm_num at hw'; linarith

private lemma ex_stage2_k1_opt :
    IsOptimalSecondStageEllip exZ0 exDevZ exYD0 exDev12 exYU0 exDev12 exRad exRad exRad 1
      ⟨7 / 5, 1, fun j ↦ if j = 0 then 1 else 0,
        fun _ ↦ 0, fun _ ↦ 3 / 2, fun _ ↦ 3 / 2, fun _ ↦ 0, fun _ ↦ 1 / 2, fun _ ↦ 3 / 10⟩ := by
  rw [isOptimalSecondStageEllip_iff]; constructor
  · rw [isFeasibleSecondStageEllip_iff]; dsimp only
    refine ⟨by norm_num, by norm_num, Fin.forall_fin_one.mpr (by simp [exZ0, exDevZ]),
      Fin.forall_fin_one.mpr (by rw [sqrt_exDev12_sum_neg]; simp [exYD0, exRad]; norm_num),
      Fin.forall_fin_one.mpr (by rw [sqrt_exDev12_sum]; simp [exYU0, exRad]; norm_num), by simp,
      Fin.forall_fin_one.mpr (by rw [sqrt_exDev12_scalar]; simp [exYD0, exRad]; norm_num),
      Fin.forall_fin_one.mpr (by rw [sqrt_exDev12_scalar]; simp [exYU0, exRad]; norm_num),
      Fin.forall_fin_one.mpr (by simp), zero_lt_one, fun j ↦ by fin_cases j <;> norm_num,
      fun _ ↦ le_rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  · intro t' ht'; rw [isFeasibleSecondStageEllip_iff] at ht'
    rcases ht' with ⟨hw', hb', hz', hD', hU', hlamSum', hcD', hcU', hbb', _, hlamN', hsI', _, _⟩
    have hz0 := hz' 0; have hD0 := hD' 0; have hU0 := hU' 0
    have hcD0 := hcD' 0; have hcU0 := hcU' 0; have hbb0 := hbb' 0
    rw [sqrt_exDevZ_sum] at hz0; rw [sqrt_exDev12_sum_neg] at hD0; rw [sqrt_exDev12_sum] at hU0
    rw [sqrt_exDev12_scalar] at hcD0 hcU0; rw [sqrt_exDevZ_scalar] at hbb0
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.isValue, h10, ↓reduceIte, Nat.cast_one, Nat.cast_add, div_one,
      Fin.sum_univ_one, Fin.sum_univ_two, exZ0, exYD0, exYU0, exRad]
      at hw' hb' hz0 hD0 hU0 hcD0 hcU0 hbb0 hlamSum'
    have hsi : t'.sInt 0 = 0 := by linarith [abs_nonneg (t'.lam 0 + t'.lam 1 - t'.p), hsI' 0]
    have hb : t'.b 0 ≤ 0 := by linarith [neg_le_abs (t'.b 0)]
    have hsd : t'.sDes 0 ≤ 3 / 2 * t'.lam 0 := by
      have hp : t'.p * 2 - (t'.lam 0 + 2 * t'.lam 1) = t'.lam 0 := by linarith
      have habs : t'.lam 0 ≤ |t'.p * 2 - (t'.lam 0 + 2 * t'.lam 1)| := by
        rw [hp]; exact le_abs_self _
      linarith
    have hsu : t'.sUndes 0 ≤ 3 / 2 * t'.lam 0 := by
      have hn : t'.lam 0 + 2 * t'.lam 1 - t'.p * 2 = -t'.lam 0 := by linarith
      have habs : t'.lam 0 ≤ |t'.lam 0 + 2 * t'.lam 1 - t'.p * 2| := by
        rw [hn, abs_neg]; exact le_abs_self _
      linarith
    have hcD : 3 * t'.cDes 0 ≤ 3 / 2 * t'.lam 0 := by
      have habs : 2 * t'.cDes 0 ≤ |2 * t'.cDes 0| := le_abs_self _
      by_cases hsign : 0 ≤ t'.cDes 0 <;> [linarith; (push Not at hsign; linarith [hlamN' 0])]
    have hcU : 5 * t'.cUndes 0 ≤ 3 / 2 * t'.lam 0 := by
      have habs : 2 * t'.cUndes 0 ≤ |2 * t'.cUndes 0| := le_abs_self _
      by_cases hsign : 0 ≤ t'.cUndes 0 <;> [linarith; (push Not at hsign; linarith [hlamN' 0])]
    dsimp only; norm_num at hw'; linarith [hlamN' 0, hlamN' 1]

/-- Non-degenerate `Fin 2` (`L = 2`) two-stage ellipsoidal witness with positive nominal data,
positive radii, and nonzero deviations, showing both an efficient DMU (`k = 0`, `w* = 1`,
`overallEff = 1`) and an inefficient DMU (`k = 1`, `1 < w*`, `overallEff < 1`). -/
theorem exists_nondegenerate_fin2_ellipsoidal_witness :
    ∃ (x₀ : Matrix (Fin 1) (Fin 2) ℝ) (xDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (z₀ : Matrix (Fin 1) (Fin 2) ℝ) (zDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yD₀ : Matrix (Fin 1) (Fin 2) ℝ) (yDDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (yU₀ : Matrix (Fin 1) (Fin 2) ℝ) (yUDev : Fin 1 → Fin 2 → Fin 2 → ℝ)
      (Ωx Ωz ΩD ΩU : Fin 1 → ℝ)
      (s₀ s₁ : Stage1EpigraphPoint 1 1 2) (t₀ t₁ : Stage2EpigraphPoint 1 1 1 2),
      (∀ i j, 0 < x₀ i j) ∧ (∀ d j, 0 < z₀ d j) ∧
      (∀ r₁ j, 0 < yD₀ r₁ j) ∧ (∀ r₂ j, 0 < yU₀ r₂ j) ∧
      (∀ i, 0 < Ωx i) ∧ (∀ d, 0 < Ωz d) ∧ (∀ r₁, 0 < ΩD r₁) ∧ (∀ r₂, 0 < ΩU r₂) ∧
      (∀ i j ℓ, xDev i j ℓ ≠ 0) ∧ (∀ d j ℓ, zDev d j ℓ ≠ 0) ∧
      (∀ r₁ j ℓ, yDDev r₁ j ℓ ≠ 0) ∧ (∀ r₂ j ℓ, yUDev r₂ j ℓ ≠ 0) ∧
      IsOptimalMod114 x₀ xDev z₀ zDev Ωx Ωz 0 s₀ ∧ s₀.w = 1 ∧ stage1Eff s₀ = 1 ∧
      IsOptimalMod114 x₀ xDev z₀ zDev Ωx Ωz 1 s₁ ∧
      1 < s₁.w ∧ stage1Eff s₁ ∈ Set.Ioc 0 1 ∧ stage1Eff s₁ < 1 ∧
      IsOptimalSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU 0 t₀ ∧
      t₀.w = 1 ∧ stage2Eff t₀ = 1 ∧
      IsOptimalSecondStageEllip z₀ zDev yD₀ yDDev yU₀ yUDev Ωz ΩD ΩU 1 t₁ ∧
      1 < t₁.w ∧ stage2Eff t₁ ∈ Set.Ioc 0 1 ∧ stage2Eff t₁ < 1 ∧
      overallEff (stage1Eff s₀) (stage2Eff t₀) = 1 ∧
      overallEff (stage1Eff s₁) (stage2Eff t₁) < 1 :=
  ⟨exX0, exDev12, exZ0, exDevZ, exYD0, exDev12, exYU0, exDev12, exRad, exRad, exRad, exRad,
    _, _, _, _, ex_x0_pos, ex_z0_pos, ex_yD0_pos, ex_yU0_pos, ex_rad_pos, ex_rad_pos, ex_rad_pos,
    ex_rad_pos, ex_dev12_ne, ex_devZ_ne, ex_dev12_ne, ex_dev12_ne, ex_stage1_k0_opt, rfl,
    by simp [stage1Eff_def], ex_stage1_k1_opt, by norm_num, (thm_effi3 ex_stage1_k1_opt).2,
    by simp [stage1Eff_def]; norm_num, ex_stage2_k0_opt, rfl, by simp [stage2Eff_def],
    ex_stage2_k1_opt, by norm_num, (thm_effi4 ex_stage2_k1_opt).2,
    by simp [stage2Eff_def]; norm_num, by simp [overallEff_def, stage1Eff_def, stage2Eff_def],
    by simp [overallEff_def, stage1Eff_def, stage2Eff_def]; norm_num⟩

end ZeroRadiusAndWitness

end Papers.arxiv_2110_11042

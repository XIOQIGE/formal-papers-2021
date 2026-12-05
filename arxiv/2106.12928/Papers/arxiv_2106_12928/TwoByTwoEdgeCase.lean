module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Leonardos, Georgios Piliouras,
   Kelly Spendlove, "Exploration-Exploitation in Multi-Agent Competition: Convergence with
   Bounded Rationality", arXiv:2106.12928 (v1), https://arxiv.org/abs/2106.12928. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12928.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# One-Player Exploration Edge Case in $2 \times 2$ Bimatrix Games

Formalization of Appendix C.3 (Proposition C.1 and Remark 2) of Leonardos, Piliouras, and
Spendlove (`arXiv:2106.12928v1`), analyzing smooth Q-learning in $2 \times 2$ bimatrix games with
a unique interior Nash equilibrium when only player $y$ explores ($T_x = 0$, $T_y \ge 0$).

## Main declarations

* `Papers.arxiv_2106_12928.twoByTwoGame`, `Papers.arxiv_2106_12928.binProfile`,
  `Papers.arxiv_2106_12928.HasInteriorNash2x2`,
  `Papers.arxiv_2106_12928.isMixedNash_twoByTwoGame_iff`: $2 \times 2$ carrier and unique Nash.
* `Papers.arxiv_2106_12928.twoByTwoField`, `Papers.arxiv_2106_12928.IsTwoByTwoTrajectory`,
  `Papers.arxiv_2106_12928.isTwoByTwoTrajectory_iff_isQLearningTrajectory`,
  `Papers.arxiv_2106_12928.existsUnique_isTwoByTwoTrajectory`: planar ODE reduction and global
  well-posedness on $(0, 1)^2$.
* `Papers.arxiv_2106_12928.critTempUpper`, `Papers.arxiv_2106_12928.critTempLower`,
  `Papers.arxiv_2106_12928.twoByTwoField_eq_zero_iff_of_mem_Ioo`,
  `Papers.arxiv_2106_12928.isQRE_twoByTwoGame_iff`: fixed points, QRE, and critical thresholds.
* `Papers.arxiv_2106_12928.twoByTwo_hamiltonian_conserved`,
  `Papers.arxiv_2106_12928.not_tendsto_of_isTwoByTwoTrajectory_zero`,
  `Papers.arxiv_2106_12928.tendsto_interiorRest_of_lt_critTempUpper`,
  `Papers.arxiv_2106_12928.tendsto_upperBoundary_of_critTempUpper_lt`,
  `Papers.arxiv_2106_12928.tendsto_interiorRest_of_a2_eq_two_a1`,
  `Papers.arxiv_2106_12928.tendsto_interiorRest_of_lt_critTempLower`,
  `Papers.arxiv_2106_12928.tendsto_lowerBoundary_of_critTempLower_lt`: resting points and global
  trajectory convergence across all parameter and exploration-rate regimes.

## Source correspondence and errata

* `appendix_v2.tex` (`arXiv:2106.12928v1`), Appendix C.3:
  `\eqref{eq:interior}`, `\eqref{eq:2by2}`, `\eqref{eq:conditions}`, Proposition C.1, $a_2 = 2
  a_1$ & $2 a_1 < a_2$ regimes, and Remark 2.
* In Proposition C.1 (`appendix_v2.tex:428`, `arXiv:2106.12928v1`), the increasing-$x$ condition is
  written $a_2 > 2 a_1$. Because $a_1 < 0$ under `\eqref{eq:interior}`, $a_2 / a_1 > 2$
  (`appendix_v2.tex:423`) is $a_2 < 2 a_1$ (`a2Param A < 2 * a1Param A`), whereas literal
  $2 a_1 < a_2$ yields `critTempUpper A B < 0` (`critTempUpper_neg_of_literal`) and corresponds to
  the decreasing-$x$ regime hitting $x = 0$ at `critTempLower A B > 0`.
-/

public section

namespace Papers.arxiv_2106_12928

open Filter GameTheory InformationTheory Matrix ProbabilityTheory Set Topology
open scoped BigOperators

/-! ### 1. Canonical $2 \times 2$ bimatrix polymatrix carrier and interior Nash equilibrium -/

/-- Canonical two-player, two-action (`Fin 2`) bimatrix polymatrix game on `⊤` with payoff
matrices `A` (player `0`) and `B` (player `1`). -/
def twoByTwoGame (A B : Matrix (Fin 2) (Fin 2) ℝ) : PolymatrixGame (Fin 2) (fun _ ↦ Fin 2) :=
  ⟨⊤, ![![0, A], ![B, 0]]⟩

@[simp] theorem twoByTwoGame_graph (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (twoByTwoGame A B).graph = ⊤ := by rfl
@[simp] theorem twoByTwoGame_payoffMatrix_zero_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (twoByTwoGame A B).payoffMatrix 0 0 = 0 := by rfl
@[simp] theorem twoByTwoGame_payoffMatrix_zero_one (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (twoByTwoGame A B).payoffMatrix 0 1 = A := by rfl
@[simp] theorem twoByTwoGame_payoffMatrix_one_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (twoByTwoGame A B).payoffMatrix 1 0 = B := by rfl
@[simp] theorem twoByTwoGame_payoffMatrix_one_one (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (twoByTwoGame A B).payoffMatrix 1 1 = 0 := by rfl

@[simp] theorem pureActionReward_twoByTwoGame_zero (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (p : ∀ _ : Fin 2, Fin 2 → ℝ) (i : Fin 2) :
    (twoByTwoGame A B).pureActionReward 0 p i = (A *ᵥ p 1) i := by
  classical rw [PolymatrixGame.pureActionReward_def, Finset.sum_filter]; simp [Fin.sum_univ_two]

@[simp] theorem pureActionReward_twoByTwoGame_one (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (p : ∀ _ : Fin 2, Fin 2 → ℝ) (i : Fin 2) :
    (twoByTwoGame A B).pureActionReward 1 p i = (B *ᵥ p 0) i := by
  classical rw [PolymatrixGame.pureActionReward_def, Finset.sum_filter]; simp [Fin.sum_univ_two]

/-- Joint mixed-strategy profile `((x, 1 - x), (y, 1 - y))` for a $2 \times 2$ game using
`ProbabilityTheory.binaryPrior`. -/
def binProfile (x y : ℝ) : ∀ _ : Fin 2, Fin 2 → ℝ := ![binaryPrior x, binaryPrior y]
@[simp] theorem binProfile_zero (x y : ℝ) : binProfile x y 0 = binaryPrior x := by rfl
@[simp] theorem binProfile_one (x y : ℝ) : binProfile x y 1 = binaryPrior y := by rfl

private lemma isProbDist_binaryPrior_iff {u : ℝ} :
    IsProbDist (binaryPrior u) ↔ u ∈ Icc (0 : ℝ) 1 :=
  ⟨fun hu ↦ ⟨by simpa using hu.nonneg 0, by linarith [hu.nonneg 1, binaryPrior_one u]⟩,
    fun hu ↦ isProbDist_binaryPrior hu.1 hu.2⟩

theorem isInteriorProbDist_binaryPrior_iff {u : ℝ} :
    IsInteriorProbDist (binaryPrior u) ↔ u ∈ Ioo (0 : ℝ) 1 := by
  simp only [isInteriorProbDist_iff, isProbDist_binaryPrior_iff, Fin.forall_fin_two,
    binaryPrior_zero, binaryPrior_one, mem_Icc, mem_Ioo]
  exact ⟨fun ⟨_, h0, _⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨h0.le, h1.le⟩, h0, by linarith⟩⟩

theorem binProfile_mem_profileInterior_iff {x y : ℝ} :
    binProfile x y ∈ profileInterior (fun _ : Fin 2 ↦ Fin 2) ↔
      x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 := by
  simp only [mem_profileInterior_iff, Fin.forall_fin_two, binProfile_zero, binProfile_one,
    isInteriorProbDist_binaryPrior_iff]

private lemma eq_binaryPrior_of_isProbDist {v : Fin 2 → ℝ} (hv : IsProbDist v) :
    v = binaryPrior (v 0) := by
  have hsum : v 0 + v 1 = 1 := by simpa [Fin.sum_univ_two] using hv.sum_eq_one
  ext i; fin_cases i; · simp
  · simp; linarith

/-- Payoff dominance condition ensuring a unique interior mixed Nash equilibrium
(`\eqref{eq:interior}`). -/
def HasInteriorNash2x2 (A B : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  A 1 0 < A 0 0 ∧ A 0 1 < A 1 1 ∧ B 0 0 < B 1 0 ∧ B 1 1 < B 0 1

@[simp] theorem hasInteriorNash2x2_iff {A B : Matrix (Fin 2) (Fin 2) ℝ} :
    HasInteriorNash2x2 A B ↔
      A 1 0 < A 0 0 ∧ A 0 1 < A 1 1 ∧ B 0 0 < B 1 0 ∧ B 1 1 < B 0 1 := Iff.rfl

/-- Payoff parameter $a_1 = a_{12} - a_{22}$ for player `0`. -/
def a1Param (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A 0 1 - A 1 1
/-- Payoff parameter $a_2 = a_{12} + a_{21} - a_{11} - a_{22}$ for player `0`. -/
def a2Param (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := A 0 1 + A 1 0 - A 0 0 - A 1 1
/-- Payoff parameter $b_1 = b_{12} - b_{22}$ for player `1`. -/
def b1Param (B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := B 0 1 - B 1 1
/-- Payoff parameter $b_2 = b_{12} + b_{21} - b_{11} - b_{22}$ for player `1`. -/
def b2Param (B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := B 0 1 + B 1 0 - B 0 0 - B 1 1

theorem a1Param_def (A : Matrix (Fin 2) (Fin 2) ℝ) : a1Param A = A 0 1 - A 1 1 := by rfl
theorem a2Param_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    a2Param A = A 0 1 + A 1 0 - A 0 0 - A 1 1 := by rfl
theorem b1Param_def (B : Matrix (Fin 2) (Fin 2) ℝ) : b1Param B = B 0 1 - B 1 1 := by rfl
theorem b2Param_def (B : Matrix (Fin 2) (Fin 2) ℝ) :
    b2Param B = B 0 1 + B 1 0 - B 0 0 - B 1 1 := by rfl

theorem a1Param_neg {A B : Matrix (Fin 2) (Fin 2) ℝ} (hAB : HasInteriorNash2x2 A B) :
    a1Param A < 0 := by linarith [a1Param_def A, hAB.2.1]
theorem a2Param_lt_a1Param {A B : Matrix (Fin 2) (Fin 2) ℝ} (hAB : HasInteriorNash2x2 A B) :
    a2Param A < a1Param A := by linarith [a1Param_def A, a2Param_def A, hAB.1]
theorem a2Param_neg {A B : Matrix (Fin 2) (Fin 2) ℝ} (hAB : HasInteriorNash2x2 A B) :
    a2Param A < 0 := (a2Param_lt_a1Param hAB).trans (a1Param_neg hAB)
theorem div_a1Param_a2Param_mem_Ioo {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) : a1Param A / a2Param A ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos_of_neg_of_neg (a1Param_neg hAB) (a2Param_neg hAB),
    (div_lt_one_of_neg (a2Param_neg hAB)).mpr (a2Param_lt_a1Param hAB)⟩
theorem b1Param_pos {A B : Matrix (Fin 2) (Fin 2) ℝ} (hAB : HasInteriorNash2x2 A B) :
    0 < b1Param B := by linarith [b1Param_def B, hAB.2.2.2]
theorem b1Param_lt_b2Param {A B : Matrix (Fin 2) (Fin 2) ℝ} (hAB : HasInteriorNash2x2 A B) :
    b1Param B < b2Param B := by linarith [b1Param_def B, b2Param_def B, hAB.2.2.1]
theorem b2Param_pos {A B : Matrix (Fin 2) (Fin 2) ℝ} (hAB : HasInteriorNash2x2 A B) :
    0 < b2Param B := (b1Param_pos hAB).trans (b1Param_lt_b2Param hAB)
theorem div_b1Param_b2Param_mem_Ioo {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) : b1Param B / b2Param B ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos (b1Param_pos hAB) (b2Param_pos hAB),
    (div_lt_one (b2Param_pos hAB)).mpr (b1Param_lt_b2Param hAB)⟩

private lemma mulVec_binaryPrior_sub (M : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    (M *ᵥ binaryPrior u) 0 - (M *ᵥ binaryPrior u) 1 =
      (M 0 1 - M 1 1) - (M 0 1 + M 1 0 - M 0 0 - M 1 1) * u := by
  simp only [mulVec, dotProduct, Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one]; ring

/-- Unique mixed Nash equilibrium of `twoByTwoGame A B` under `HasInteriorNash2x2 A B`. -/
theorem isMixedNash_twoByTwoGame_iff {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) {p : ∀ _ : Fin 2, Fin 2 → ℝ} :
    (twoByTwoGame A B).IsMixedNash p ↔
      p = binProfile (b1Param B / b2Param B) (a1Param A / a2Param A) := by
  rw [PolymatrixGame.isMixedNash_iff_pure]; constructor
  · rintro ⟨hp, hbr⟩
    let x := p 0 0; let y := p 1 0
    have hp0 : p 0 = binaryPrior x := eq_binaryPrior_of_isProbDist (hp 0)
    have hp1 : p 1 = binaryPrior y := eq_binaryPrior_of_isProbDist (hp 1)
    have hx := isProbDist_binaryPrior_iff.mp (hp0 ▸ hp 0)
    have hy := isProbDist_binaryPrior_iff.mp (hp1 ▸ hp 1)
    have hp_eq : p = binProfile x y := by ext k i; fin_cases k <;> simp [hp0, hp1]
    have h00 := hbr 0 0; have h01 := hbr 0 1; have h10 := hbr 1 0; have h11 := hbr 1 1
    simp only [hp_eq, PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward,
      pureActionReward_twoByTwoGame_zero, pureActionReward_twoByTwoGame_one, binProfile_zero,
      binProfile_one, dotProduct, Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one]
      at h00 h01 h10 h11
    have hAd := mulVec_binaryPrior_sub A y; rw [← a1Param_def, ← a2Param_def] at hAd
    have hBd := mulVec_binaryPrior_sub B x; rw [← b1Param_def, ← b2Param_def] at hBd
    have hx0 : (1 - x) * (a1Param A - a2Param A * y) ≤ 0 := by rw [← hAd]; nlinarith
    have hx1 : 0 ≤ x * (a1Param A - a2Param A * y) := by rw [← hAd]; nlinarith
    have hy0 : (1 - y) * (b1Param B - b2Param B * x) ≤ 0 := by rw [← hBd]; nlinarith
    have hy1 : 0 ≤ y * (b1Param B - b2Param B * x) := by rw [← hBd]; nlinarith
    have hay : a1Param A - a2Param A * y = 0 := by
      rcases lt_trichotomy (a1Param A - a2Param A * y) 0 with hlt | heq | hgt
      · have hx_eq : x = 0 := by nlinarith [hx.1]
        have hy_eq : y = 1 := by rw [hx_eq] at hy0; nlinarith [hy.2, b1Param_pos hAB]
        rw [hy_eq] at hlt; linarith [a2Param_lt_a1Param hAB]
      · exact heq
      · have hx_eq : x = 1 := by nlinarith [hx.2]
        have hy_eq : y = 0 := by rw [hx_eq] at hy1; nlinarith [hy.1, b1Param_lt_b2Param hAB]
        rw [hy_eq] at hgt; linarith [a1Param_neg hAB]
    have hy_eq : y = a1Param A / a2Param A := by rw [eq_div_iff (a2Param_neg hAB).ne]; linarith
    have hy_Ioo : y ∈ Ioo (0 : ℝ) 1 := hy_eq ▸ div_a1Param_a2Param_mem_Ioo hAB
    have hx_eq : x = b1Param B / b2Param B := by
      rw [eq_div_iff (b2Param_pos hAB).ne']; nlinarith [hy_Ioo.1, hy_Ioo.2]
    rw [hp_eq, hx_eq, hy_eq]
  · rintro rfl
    have hx_Ioo := div_b1Param_b2Param_mem_Ioo hAB; have hy_Ioo := div_a1Param_a2Param_mem_Ioo hAB
    have hAd := mulVec_binaryPrior_sub A (a1Param A / a2Param A)
    have hBd := mulVec_binaryPrior_sub B (b1Param B / b2Param B)
    rw [← a1Param_def, ← a2Param_def, mul_div_cancel₀ _ (a2Param_neg hAB).ne, sub_self] at hAd
    rw [← b1Param_def, ← b2Param_def, mul_div_cancel₀ _ (b2Param_pos hAB).ne', sub_self] at hBd
    refine ⟨Fin.forall_fin_two.mpr ⟨isProbDist_binaryPrior_iff.mpr (Ioo_subset_Icc_self hx_Ioo),
      isProbDist_binaryPrior_iff.mpr (Ioo_subset_Icc_self hy_Ioo)⟩, ?_⟩
    simp only [Fin.forall_fin_two, PolymatrixGame.mixedPayoff_eq_dotProduct_pureActionReward,
      pureActionReward_twoByTwoGame_zero, pureActionReward_twoByTwoGame_one, binProfile_zero,
      binProfile_one, dotProduct, Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one]
    rw [sub_eq_zero.mp hAd, sub_eq_zero.mp hBd]
    exact ⟨⟨le_of_eq (by ring), le_of_eq (by ring)⟩, ⟨le_of_eq (by ring), le_of_eq (by ring)⟩⟩

/-! ### 2. Planar vector field reduction, binary KL calculus, and global ODE well-posedness -/

/-- Planar smooth Q-learning vector field on $(x, y) \in \mathbb{R}^2$ at $T = (0, T_y)$. -/
noncomputable def twoByTwoField (A B : Matrix (Fin 2) (Fin 2) ℝ) (Ty : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * (1 - z.1) * (a1Param A - a2Param A * z.2),
    z.2 * (1 - z.2) * (b1Param B - b2Param B * z.1 + Ty * Real.log (1 / z.2 - 1)))

@[simp] theorem twoByTwoField_fst (A B : Matrix (Fin 2) (Fin 2) ℝ) (Ty : ℝ) (z : ℝ × ℝ) :
    (twoByTwoField A B Ty z).1 = z.1 * (1 - z.1) * (a1Param A - a2Param A * z.2) := by rfl
@[simp] theorem twoByTwoField_snd (A B : Matrix (Fin 2) (Fin 2) ℝ) (Ty : ℝ) (z : ℝ × ℝ) :
    (twoByTwoField A B Ty z).2 =
      z.2 * (1 - z.2) * (b1Param B - b2Param B * z.1 + Ty * Real.log (1 / z.2 - 1)) := by rfl

private lemma one_div_sub_one_eq {u : ℝ} (hu : u ≠ 0) : 1 / u - 1 = (1 - u) / u := by
  rw [sub_div, div_self hu]

/-- Reduction of `qLearningField` at `T = ![0, Ty]` for player `0`'s first action. -/
theorem qLearningField_twoByTwoGame_fst (A B : Matrix (Fin 2) (Fin 2) ℝ) (x y Ty : ℝ) :
    qLearningField (twoByTwoGame A B) ![0, Ty] (binProfile x y) 0 0 =
      (twoByTwoField A B Ty (x, y)).1 := by
  have hA := mulVec_binaryPrior_sub A y; rw [← a1Param_def, ← a2Param_def] at hA
  simp only [qLearningField_apply, pureActionReward_twoByTwoGame_zero, binProfile_zero,
    binProfile_one, dotProduct, Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one,
    Matrix.cons_val_zero,
    zero_mul, sub_zero, twoByTwoField_fst]
  linear_combination x * (1 - x) * hA

/-- Reduction of `qLearningField` at `T = ![0, Ty]` for player `1`'s first action on `(0, 1)`. -/
theorem qLearningField_twoByTwoGame_snd (A B : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (Ty : ℝ) :
    qLearningField (twoByTwoGame A B) ![0, Ty] (binProfile x y) 1 0 =
      (twoByTwoField A B Ty (x, y)).2 := by
  have hB := mulVec_binaryPrior_sub B x; rw [← b1Param_def, ← b2Param_def] at hB
  have hlog : Real.log (1 / y - 1) = Real.log (1 - y) - Real.log y := by
    rw [one_div_sub_one_eq hy.1.ne', Real.log_div (by linarith [hy.2]) hy.1.ne']
  simp only [qLearningField_apply, pureActionReward_twoByTwoGame_one, binProfile_zero,
    binProfile_one, dotProduct, Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one,
    Matrix.cons_val_one,
    Matrix.cons_val_zero, twoByTwoField_snd, hlog]
  linear_combination y * (1 - y) * hB

/-- Forward interior trajectory of the planar $2 \times 2$ one-player exploration system. -/
def IsTwoByTwoTrajectory (A B : Matrix (Fin 2) (Fin 2) ℝ) (Ty : ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  z 0 ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
    ∀ t ∈ Ici (0 : ℝ), z t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      HasDerivWithinAt z (twoByTwoField A B Ty (z t)) (Ici 0) t

@[simp] theorem isTwoByTwoTrajectory_iff {A B : Matrix (Fin 2) (Fin 2) ℝ} {Ty : ℝ}
    {z : ℝ → ℝ × ℝ} :
    IsTwoByTwoTrajectory A B Ty z ↔ z 0 ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      ∀ t ∈ Ici (0 : ℝ), z t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
        HasDerivWithinAt z (twoByTwoField A B Ty (z t)) (Ici 0) t := Iff.rfl

private lemma hasDerivWithinAt_fst {z : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt z w s t) : HasDerivWithinAt (fun r ↦ (z r).1) w.1 s t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

private lemma hasDerivWithinAt_snd {z : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt z w s t) : HasDerivWithinAt (fun r ↦ (z r).2) w.2 s t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t h

private lemma hasDerivWithinAt_one_sub {u : ℝ → ℝ} {d : ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt u d s t) : HasDerivWithinAt (fun r ↦ 1 - u r) (-d) s t :=
  (h.neg.add_const (1 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp only [Pi.neg_apply]; ring)
    (by simp only [Pi.neg_apply]; ring)

/-- An interior curve `z` on `[0, ∞)` solves `twoByTwoField A B Ty` iff `binProfile (z ·).1 (z ·).2`
satisfies `IsQLearningTrajectory (twoByTwoGame A B) ![0, Ty]`. -/
theorem hasDerivWithinAt_twoByTwoField_iff_isQLearningTrajectory
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (Ty : ℝ) {z : ℝ → ℝ × ℝ}
    (hz0 : z 0 ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hz : ∀ t ∈ Ici (0 : ℝ), z t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (twoByTwoField A B Ty (z t)) (Ici 0) t) ↔
      IsQLearningTrajectory (twoByTwoGame A B) ![0, Ty] (fun t ↦ binProfile (z t).1 (z t).2) := by
  rw [isQLearningTrajectory_iff]
  refine ⟨fun hderiv ↦ ⟨binProfile_mem_profileInterior_iff.mpr hz0, fun t ht ↦ ?_⟩,
    fun ⟨_, hderiv⟩ t ht ↦ ?_⟩
  · have hzt := hz t ht
    have hd1 := hasDerivWithinAt_fst (hderiv t ht); have hd2 := hasDerivWithinAt_snd (hderiv t ht)
    have hsum0 := sum_qLearningField_eq_zero (twoByTwoGame A B) ![0, Ty]
      (x := binProfile (z t).1 (z t).2) (k := 0)
      (by simpa using isProbDist_binaryPrior_iff.mpr (Ioo_subset_Icc_self hzt.1))
    have hsum1 := sum_qLearningField_eq_zero (twoByTwoGame A B) ![0, Ty]
      (x := binProfile (z t).1 (z t).2) (k := 1)
      (by simpa using isProbDist_binaryPrior_iff.mpr (Ioo_subset_Icc_self hzt.2))
    rw [Fin.sum_univ_two, qLearningField_twoByTwoGame_fst] at hsum0
    rw [Fin.sum_univ_two, qLearningField_twoByTwoGame_snd A B (z t).1 hzt.2 Ty] at hsum1
    rw [hasDerivWithinAt_pi, Fin.forall_fin_two, hasDerivWithinAt_pi, hasDerivWithinAt_pi,
      Fin.forall_fin_two, Fin.forall_fin_two]
    have hq01 : qLearningField (twoByTwoGame A B) ![0, Ty] (binProfile (z t).1 (z t).2) 0 1 =
        -(twoByTwoField A B Ty (z t)).1 := by linarith
    have hq11 : qLearningField (twoByTwoGame A B) ![0, Ty] (binProfile (z t).1 (z t).2) 1 1 =
        -(twoByTwoField A B Ty (z t)).2 := by linarith
    exact ⟨⟨by simpa only [binProfile_zero, binaryPrior_zero, qLearningField_twoByTwoGame_fst]
          using hd1,
        by simpa only [binProfile_zero, binaryPrior_one, hq01] using hasDerivWithinAt_one_sub hd1⟩,
      ⟨by simpa only [binProfile_one, binaryPrior_zero,
          qLearningField_twoByTwoGame_snd A B (z t).1 hzt.2 Ty] using hd2,
        by simpa only [binProfile_one, binaryPrior_one, hq11] using hasDerivWithinAt_one_sub hd2⟩⟩
  · have hpi := hasDerivWithinAt_pi.mp (hderiv t ht)
    have hd1 : HasDerivWithinAt (fun r ↦ (z r).1) (twoByTwoField A B Ty (z t)).1 (Ici 0) t := by
      simpa only [binProfile_zero, binaryPrior_zero, qLearningField_twoByTwoGame_fst] using
        (hasDerivWithinAt_pi.mp (hpi 0)) 0
    have hd2 : HasDerivWithinAt (fun r ↦ (z r).2) (twoByTwoField A B Ty (z t)).2 (Ici 0) t := by
      simpa only [binProfile_one, binaryPrior_zero,
        qLearningField_twoByTwoGame_snd A B (z t).1 (hz t ht).2 Ty] using
        (hasDerivWithinAt_pi.mp (hpi 1)) 0
    exact hd1.prodMk hd2

/-- Equivalence between `IsTwoByTwoTrajectory A B Ty z` and `IsQLearningTrajectory` on
`(0, 1)^2`. -/
theorem isTwoByTwoTrajectory_iff_isQLearningTrajectory
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (Ty : ℝ) {z : ℝ → ℝ × ℝ}
    (hz : ∀ t ∈ Ici (0 : ℝ), z t ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    IsTwoByTwoTrajectory A B Ty z ↔
      IsQLearningTrajectory (twoByTwoGame A B) ![0, Ty] (fun t ↦ binProfile (z t).1 (z t).2) := by
  rw [isTwoByTwoTrajectory_iff,
    ← hasDerivWithinAt_twoByTwoField_iff_isQLearningTrajectory A B Ty (hz 0 le_rfl) hz]
  exact ⟨fun ⟨_, h⟩ t ht ↦ (h t ht).2, fun h ↦ ⟨hz 0 le_rfl, fun t ht ↦ ⟨hz t ht, h t ht⟩⟩⟩

private lemma contDiffOn_twoByTwoField (A B : Matrix (Fin 2) (Fin 2) ℝ) (Ty : ℝ) :
    ContDiffOn ℝ 1 (twoByTwoField A B Ty) (univ ×ˢ Ioo (0 : ℝ) 1) := by
  let U : Set (ℝ × ℝ) := univ ×ˢ Ioo (0 : ℝ) 1
  have h1 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ z.1) U := contDiff_fst.contDiffOn
  have h2 : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ z.2) U := contDiff_snd.contDiffOn
  have h_inv : ContDiffOn ℝ 1 (fun z : ℝ × ℝ ↦ 1 / z.2 - 1) U :=
    (contDiffOn_const.div h2 fun _ hz ↦ hz.2.1.ne').sub contDiffOn_const
  have h_ne : ∀ z ∈ U, 1 / z.2 - 1 ≠ 0 := fun z hz ↦
    one_div_sub_one_eq hz.2.1.ne' ▸ (div_pos (by linarith [hz.2.2]) hz.2.1).ne'
  exact ((h1.mul (contDiffOn_const.sub h1)).mul
      (contDiffOn_const.sub (contDiffOn_const.mul h2))).prodMk
    ((h2.mul (contDiffOn_const.sub h2)).mul ((contDiffOn_const.sub (contDiffOn_const.mul h1)).add
      (contDiffOn_const.mul (h_inv.log h_ne))))

private lemma discreteKLDiv_binaryPrior_eq (p u : ℝ) :
    discreteKLDiv (binaryPrior p) (binaryPrior u) =
      p * Real.log (p / u) + (1 - p) * Real.log ((1 - p) / (1 - u)) := by
  simp only [discreteKLDiv_eq_sum, Fin.sum_univ_two, binaryPrior_zero, binaryPrior_one]

private lemma two_mul_sq_le_discreteKLDiv_binaryPrior {p u : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    2 * (p - u) ^ 2 ≤ discreteKLDiv (binaryPrior p) (binaryPrior u) := by
  have hpin := half_mul_l1NormVec_sq_le_discreteKLDiv
    (isProbDist_binaryPrior_iff.mpr (Ioo_subset_Icc_self hp))
    (isInteriorProbDist_binaryPrior_iff.mpr hu)
  have hl1 : l1NormVec (binaryPrior p - binaryPrior u) = 2 * |p - u| := by
    rw [l1NormVec_apply, Fin.sum_univ_two]
    simp only [Pi.sub_apply, binaryPrior_zero, binaryPrior_one,
      show (1 - p) - (1 - u) = -(p - u) by ring,
      abs_neg]; ring
  rw [hl1] at hpin; nlinarith [sq_abs (p - u)]

private lemma discreteKLDiv_binaryPrior_nonneg {p u : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ discreteKLDiv (binaryPrior p) (binaryPrior u) := by
  nlinarith [two_mul_sq_le_discreteKLDiv_binaryPrior hp hu, sq_nonneg (p - u)]

private lemma hasDerivWithinAt_discreteKLDiv_binaryPrior {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {u : ℝ → ℝ} {s : Set ℝ} {t g : ℝ} (hu : u t ∈ Ioo (0 : ℝ) 1)
    (hd : HasDerivWithinAt u (u t * (1 - u t) * g) s t) :
    HasDerivWithinAt (fun r ↦ discreteKLDiv (binaryPrior p) (binaryPrior (u r)))
      ((u t - p) * g) s t := by
  have hx0 := hu.1.ne'; have hx1 := (sub_pos.mpr hu.2).ne'
  have hp0 := hp.1.ne'; have hp1 := (sub_pos.mpr hp.2).ne'
  have h1x : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) (u t) :=
    ((hasDerivAt_id (u t)).neg.add_const (1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp only [Pi.neg_apply, id_eq]; ring)
  have hd_kl : HasDerivAt (fun x ↦ p * Real.log (p / x) + (1 - p) * Real.log ((1 - p) / (1 - x)))
      ((u t - p) / (u t * (1 - u t))) (u t) :=
    (((((hasDerivAt_const (u t) p).div (hasDerivAt_id (u t)) hx0).log
        (div_ne_zero hp0 hx0)).const_mul p).add
      ((((hasDerivAt_const (u t) (1 - p)).div h1x hx1).log
        (div_ne_zero hp1 hx1)).const_mul (1 - p))).congr_deriv
      (by dsimp only [Pi.div_apply, id_eq]; field_simp [hx0, hx1, hp0, hp1]; ring)
  exact ((hd_kl.comp_hasDerivWithinAt t hd).congr (fun r _ ↦ discreteKLDiv_binaryPrior_eq p (u r))
    (discreteKLDiv_binaryPrior_eq p (u t))).congr_deriv (by field_simp [hx0, hx1])

private lemma exists_Icc_of_discreteKLDiv_binaryPrior_le {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (M : ℝ) :
    ∃ δ > 0, Icc δ (1 - δ) ⊆ Ioo (0 : ℝ) 1 ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, discreteKLDiv (binaryPrior p) (binaryPrior u) ≤ M →
        u ∈ Icc δ (1 - δ) := by
  let B : ℝ := M - (p * Real.log p + (1 - p) * Real.log (1 - p))
  let δ : ℝ := min (Real.exp (-(B / p))) (Real.exp (-(B / (1 - p))))
  have hδ : 0 < δ := lt_min (Real.exp_pos _) (Real.exp_pos _)
  refine ⟨δ, hδ, fun _ hu ↦ ⟨lt_of_lt_of_le hδ hu.1, by linarith [hu.2]⟩, fun u hu hkl ↦ ?_⟩
  rw [discreteKLDiv_binaryPrior_eq, Real.log_div hp.1.ne' hu.1.ne',
    Real.log_div (sub_pos.mpr hp.2).ne' (sub_pos.mpr hu.2).ne'] at hkl
  have h1 := mul_pos_of_neg_of_neg (by linarith [hp.2] : -(1 - p) < 0)
    (Real.log_neg (x := 1 - u) (by linarith [hu.2]) (by linarith [hu.1]))
  have h2 := mul_pos_of_neg_of_neg (by linarith [hp.1] : -p < 0) (Real.log_neg hu.1 hu.2)
  have hlu : -Real.log u ≤ B / p := (le_div_iff₀ hp.1).mpr (by dsimp [B]; nlinarith)
  have hl1u : -Real.log (1 - u) ≤ B / (1 - p) :=
    (le_div_iff₀ (sub_pos.mpr hp.2)).mpr (by dsimp [B]; nlinarith)
  have hexp_le : ∀ {v D : ℝ}, 0 < v → -Real.log v ≤ D → Real.exp (-D) ≤ v := fun hv h ↦ by
    rw [← Real.exp_log hv]; exact Real.exp_le_exp.mpr (by linarith)
  have hδ2 : δ ≤ 1 - u := (min_le_right _ _).trans (hexp_le (by linarith [hu.2]) hl1u)
  exact ⟨(min_le_left _ _).trans (hexp_le hu.1 hlu), by linarith⟩

private lemma abs_sub_half_mul_le {u v c d : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) : |(u - 1 / 2) * (c - d * v)| ≤ |c| + |d| := by
  rw [abs_mul]
  refine (mul_le_mul (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩) (abs_sub _ _)
    (abs_nonneg _) zero_le_one).trans ?_
  rw [one_mul, abs_mul, abs_of_pos hv.1]; nlinarith [abs_nonneg d, hv.2]

/-- **Global forward existence and uniqueness** of `IsTwoByTwoTrajectory A B Ty` on `(0, 1)^2`. -/
theorem existsUnique_isTwoByTwoTrajectory (A B : Matrix (Fin 2) (Fin 2) ℝ) {Ty : ℝ}
    (hTy : 0 ≤ Ty) {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ∃ z : ℝ → ℝ × ℝ, z 0 = z₀ ∧ IsTwoByTwoTrajectory A B Ty z ∧
      ∀ w : ℝ → ℝ × ℝ, w 0 = z₀ → IsTwoByTwoTrajectory A B Ty w → EqOn w z (Ici 0) := by
  let U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hv : ContDiffOn ℝ 1 (twoByTwoField A B Ty) U :=
    (contDiffOn_twoByTwoField A B Ty).mono (prod_mono (subset_univ _) Subset.rfl)
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open hU hv hz₀
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let Φ : ℝ × ℝ → ℝ := fun z ↦
    discreteKLDiv (binaryPrior (1 / 2)) (binaryPrior z.1) +
      discreteKLDiv (binaryPrior (1 / 2)) (binaryPrior z.2)
  let C : ℝ := |a1Param A| + |a2Param A| + |b1Param B| + |b2Param B|
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hb_pos : 0 < sSup J :=
        lt_of_lt_of_le (half_pos hε) (hlub.1 (hball ⟨by linarith, by linarith⟩))
      have hIco : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      let M : ℝ := Φ z₀ + C * sSup J
      obtain ⟨δ, _, hδ_sub, hδ_mem⟩ := exists_Icc_of_discreteKLDiv_binaryPrior_le h12 M
      let K : Set (ℝ × ℝ) := Icc δ (1 - δ) ×ˢ Icc δ (1 - δ)
      have hγK : ∀ t ∈ Ico 0 (sSup J), γ t ∈ K := fun t ht ↦ by
        have hsub : Icc 0 t ⊆ J := fun s hs ↦ hIco ⟨hs.1, hs.2.trans_lt ht.2⟩
        let ψ : ℝ → ℝ := fun s ↦ Φ (γ s) - C * s
        let ψ' : ℝ → ℝ := fun s ↦
          ((γ s).1 - 1 / 2) * (a1Param A - a2Param A * (γ s).2) +
            ((γ s).2 - 1 / 2) * (b1Param B - b2Param B * (γ s).1 +
              Ty * Real.log (1 / (γ s).2 - 1)) - C
        have hψ_d : ∀ s ∈ Icc 0 t, HasDerivAt ψ (ψ' s) s := fun s hs ↦ by
          have hsol := hγ_sol s (hsub hs)
          have hd1 := hasDerivWithinAt_discreteKLDiv_binaryPrior h12 hsol.1.1
            (hasDerivWithinAt_fst (hsol.2.hasDerivWithinAt (s := univ)))
          have hd2 := hasDerivWithinAt_discreteKLDiv_binaryPrior h12 hsol.1.2
            (hasDerivWithinAt_snd (hsol.2.hasDerivWithinAt (s := univ)))
          exact hasDerivWithinAt_univ.mp
            ((((hd1.add hd2).sub ((hasDerivWithinAt_id s univ).const_mul C)).congr
              (fun _ _ ↦ by dsimp [ψ, Φ]) (by dsimp [ψ, Φ])).congr_deriv
              (by dsimp [ψ']; ring))
        have hψ_le : ∀ s ∈ Ico 0 t, ψ' s ≤ -0 * ψ s := fun s hs ↦ by
          have hsol := (hγ_sol s (hsub (Ico_subset_Icc_self hs))).1
          have hlog_np : ((γ s).2 - 1 / 2) * Real.log (1 / (γ s).2 - 1) ≤ 0 := by
            rw [one_div_sub_one_eq hsol.2.1.ne']
            rcases le_total (γ s).2 (1 / 2) with hle | hge
            · exact mul_nonpos_of_nonpos_of_nonneg (by linarith)
                (Real.log_nonneg ((one_le_div hsol.2.1).mpr (by linarith)))
            · exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
                (Real.log_nonpos (div_nonneg (by linarith [hsol.2.2]) hsol.2.1.le)
                  ((div_le_one hsol.2.1).mpr (by linarith)))
          have hnp := mul_nonpos_of_nonneg_of_nonpos hTy hlog_np; dsimp only [ψ', C]
          linarith [le_abs_self (((γ s).1 - 1 / 2) * (a1Param A - a2Param A * (γ s).2)),
            le_abs_self (((γ s).2 - 1 / 2) * (b1Param B - b2Param B * (γ s).1)),
            abs_sub_half_mul_le hsol.1 hsol.2 (c := a1Param A) (d := a2Param A),
            abs_sub_half_mul_le hsol.2 hsol.1 (c := b1Param B) (d := b2Param B)]
        have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
          (fun s hs ↦ (hψ_d s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hψ_d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) hψ_le ⟨ht.1, le_rfl⟩
        simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hbound
        have hC_nn : 0 ≤ C := by dsimp [C]; positivity
        have hΦ_le : Φ (γ t) ≤ M := by
          dsimp only [ψ, M] at hbound ⊢; rw [hγ0, mul_zero, sub_zero] at hbound; nlinarith [ht.2]
        have hgt := (hγ_sol t (hIco ht)).1
        have hk1 := discreteKLDiv_binaryPrior_nonneg h12 hgt.1
        have hk2 := discreteKLDiv_binaryPrior_nonneg h12 hgt.2
        exact ⟨hδ_mem _ hgt.1 (by dsimp [Φ] at hΦ_le; linarith),
          hδ_mem _ hgt.2 (by dsimp [Φ] at hΦ_le; linarith)⟩
      obtain ⟨t, ht_Ioo, ht_notK⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos)
        (hescape hbdd K (isCompact_Icc.prod isCompact_Icc) (prod_mono hδ_sub hδ_sub))).exists
      exact ht_notK (hγK t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht; obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  have hγ_traj : IsTwoByTwoTrajectory A B Ty γ :=
    ⟨hγ0 ▸ hz₀, fun t ht ↦ ⟨(hγ_sol t (hIci_sub ht)).1,
      (hγ_sol t (hIci_sub ht)).2.hasDerivWithinAt⟩⟩
  exact ⟨γ, hγ0, hγ_traj, fun w hw0 hw ↦
    ODE.eqOn_Ici_of_contDiffOn_open hU hv hw.2 hγ_traj.2 (hw0.trans hγ0.symm)⟩

/-! ### 3. Boundary and interior fixed points, QRE characterization, and critical thresholds -/

/-- All four pure-strategy corners `{0, 1} × {0, 1}` are stationary points of `twoByTwoField`. -/
theorem twoByTwoField_eq_zero_of_mem_corners (A B : Matrix (Fin 2) (Fin 2) ℝ) (Ty : ℝ)
    {z : ℝ × ℝ} (hz : z ∈ ({0, 1} : Set ℝ) ×ˢ ({0, 1} : Set ℝ)) :
    twoByTwoField A B Ty z = (0, 0) := by
  rcases z with ⟨x, y⟩; simp only [mem_prod, mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with ⟨rfl | rfl, rfl | rfl⟩ <;> ext <;> simp

@[simp] theorem twoByTwoField_zero_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) (Ty : ℝ) :
    twoByTwoField A B Ty (0, 0) = (0, 0) :=
  twoByTwoField_eq_zero_of_mem_corners A B Ty ⟨Or.inl rfl, Or.inl rfl⟩
@[simp] theorem twoByTwoField_zero_one (A B : Matrix (Fin 2) (Fin 2) ℝ) (Ty : ℝ) :
    twoByTwoField A B Ty (0, 1) = (0, 0) :=
  twoByTwoField_eq_zero_of_mem_corners A B Ty ⟨Or.inl rfl, Or.inr rfl⟩
@[simp] theorem twoByTwoField_one_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) (Ty : ℝ) :
    twoByTwoField A B Ty (1, 0) = (0, 0) :=
  twoByTwoField_eq_zero_of_mem_corners A B Ty ⟨Or.inr rfl, Or.inl rfl⟩
@[simp] theorem twoByTwoField_one_one (A B : Matrix (Fin 2) (Fin 2) ℝ) (Ty : ℝ) :
    twoByTwoField A B Ty (1, 1) = (0, 0) :=
  twoByTwoField_eq_zero_of_mem_corners A B Ty ⟨Or.inr rfl, Or.inr rfl⟩

/-- **Interior fixed-point equations** (`\eqref{eq:conditions}`) on `(0, 1) × (0, 1)`. -/
theorem twoByTwoField_eq_zero_iff_of_mem_Ioo {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (Ty : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    twoByTwoField A B Ty z = (0, 0) ↔ z.2 = a1Param A / a2Param A ∧
      z.1 = (b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B := by
  have ha2 := (a2Param_neg hAB).ne; have hb2 := (b2Param_pos hAB).ne'
  rw [Prod.ext_iff, twoByTwoField_fst, twoByTwoField_snd]; dsimp only
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hz.1.1.ne', or_iff_right (sub_pos.mpr hz.1.2).ne',
    mul_eq_zero, mul_eq_zero, or_iff_right hz.2.1.ne', or_iff_right (sub_pos.mpr hz.2.2).ne']
  refine ⟨fun ⟨hay, hbx⟩ ↦ ?_, fun ⟨hz2, hz1⟩ ↦ ⟨by rw [hz2, mul_div_cancel₀ _ ha2, sub_self],
    by rw [hz2, one_div_div, hz1, mul_div_cancel₀ _ hb2]; ring⟩⟩
  have hz2 : z.2 = a1Param A / a2Param A := by rw [eq_div_iff ha2]; linarith
  rw [hz2, one_div_div] at hbx; exact ⟨hz2, by rw [eq_div_iff hb2]; linarith⟩

/-- Characterization of `IsQRE (twoByTwoGame A B) ![0, Ty]` under `HasInteriorNash2x2 A B`. -/
theorem isQRE_twoByTwoGame_iff {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (Ty : ℝ) {p : ∀ _ : Fin 2, Fin 2 → ℝ} :
    IsQRE (twoByTwoGame A B) ![0, Ty] p ↔
      (b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B ∈ Ioo (0 : ℝ) 1 ∧
        p = binProfile ((b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B)
          (a1Param A / a2Param A) := by
  rw [isQRE_iff]; constructor
  · rintro ⟨hp_int, hqre⟩
    let x := p 0 0; let y := p 1 0
    have hp0 : p 0 = binaryPrior x :=
      eq_binaryPrior_of_isProbDist (mem_profileInterior_iff.mp hp_int 0).isProbDist
    have hp1 : p 1 = binaryPrior y :=
      eq_binaryPrior_of_isProbDist (mem_profileInterior_iff.mp hp_int 1).isProbDist
    have hp_eq : p = binProfile x y := by ext k i; fin_cases k <;> simp [hp0, hp1]
    have hxy := binProfile_mem_profileInterior_iff.mp (hp_eq ▸ hp_int)
    have hf0 : (twoByTwoField A B Ty (x, y)).1 = 0 := by
      rw [← qLearningField_twoByTwoGame_fst, ← hp_eq, qLearningField_apply, hqre 0 0]; ring
    have hf1 : (twoByTwoField A B Ty (x, y)).2 = 0 := by
      rw [← qLearningField_twoByTwoGame_snd A B x hxy.2 Ty, ← hp_eq, qLearningField_apply,
        hqre 1 0]; ring
    obtain ⟨hy_eq, hx_eq⟩ := (twoByTwoField_eq_zero_iff_of_mem_Ioo hAB Ty (z := (x, y))
      ⟨hxy.1, hxy.2⟩).mp (Prod.ext hf0 hf1)
    dsimp only at hy_eq hx_eq; exact ⟨hx_eq ▸ hxy.1, by rw [hp_eq, hx_eq, hy_eq]⟩
  · rintro ⟨hx_Ioo, rfl⟩
    set x := (b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B
    set y := a1Param A / a2Param A
    have hy_Ioo := div_a1Param_a2Param_mem_Ioo hAB
    have hzero := (twoByTwoField_eq_zero_iff_of_mem_Ioo hAB Ty (z := (x, y))
      ⟨hx_Ioo, hy_Ioo⟩).mpr ⟨rfl, rfl⟩
    have hf0 := (qLearningField_twoByTwoGame_fst A B x y Ty).trans (congrArg Prod.fst hzero)
    have hf1 := (qLearningField_twoByTwoGame_snd A B x hy_Ioo Ty).trans (congrArg Prod.snd hzero)
    have hsum0 := sum_qLearningField_eq_zero (twoByTwoGame A B) ![0, Ty] (x := binProfile x y)
      (k := 0) (by simpa using isProbDist_binaryPrior_iff.mpr (Ioo_subset_Icc_self hx_Ioo))
    have hsum1 := sum_qLearningField_eq_zero (twoByTwoGame A B) ![0, Ty] (x := binProfile x y)
      (k := 1) (by simpa using isProbDist_binaryPrior_iff.mpr (Ioo_subset_Icc_self hy_Ioo))
    rw [Fin.sum_univ_two, hf0, zero_add] at hsum0; rw [Fin.sum_univ_two, hf1, zero_add] at hsum1
    refine ⟨binProfile_mem_profileInterior_iff.mpr ⟨hx_Ioo, hy_Ioo⟩, ?_⟩
    rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [qLearningField_apply, mul_eq_zero] at hf0 hsum0 hf1 hsum1
    exact ⟨⟨by linarith [hf0.resolve_left hx_Ioo.1.ne'],
        by linarith [hsum0.resolve_left (sub_pos.mpr hx_Ioo.2).ne']⟩,
      ⟨by linarith [hf1.resolve_left hy_Ioo.1.ne'],
        by linarith [hsum1.resolve_left (sub_pos.mpr hy_Ioo.2).ne']⟩⟩

/-- Critical exploration threshold $T_y^{\mathrm{crit}} = (b_2 - b_1) (\ln(a_2 / a_1 - 1))^{-1}$. -/
noncomputable def critTempUpper (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (b2Param B - b1Param B) * (Real.log (a2Param A / a1Param A - 1))⁻¹
theorem critTempUpper_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    critTempUpper A B = (b2Param B - b1Param B) * (Real.log (a2Param A / a1Param A - 1))⁻¹ := by rfl

/-- Symmetric critical threshold $T_y^{\mathrm{crit}} = -b_1 (\ln(a_2 / a_1 - 1))^{-1}$ for
$2 a_1 < a_2$. -/
noncomputable def critTempLower (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  -b1Param B * (Real.log (a2Param A / a1Param A - 1))⁻¹
theorem critTempLower_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    critTempLower A B = -b1Param B * (Real.log (a2Param A / a1Param A - 1))⁻¹ := by rfl

private lemma log_ratio_pos_of_a2_lt_two_a1 {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : a2Param A < 2 * a1Param A) :
    0 < Real.log (a2Param A / a1Param A - 1) := by
  have hgt2 : 2 < a2Param A / a1Param A := by rw [lt_div_iff_of_neg (a1Param_neg hAB)]; linarith
  exact Real.log_pos (by linarith)

private lemma log_ratio_neg_of_two_a1_lt_a2 {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : 2 * a1Param A < a2Param A) :
    Real.log (a2Param A / a1Param A - 1) < 0 := by
  have ha1 := a1Param_neg hAB
  have hgt1 : 1 < a2Param A / a1Param A := (one_lt_div_of_neg ha1).mpr (a2Param_lt_a1Param hAB)
  have hlt2 : a2Param A / a1Param A < 2 := by rw [div_lt_iff_of_neg ha1]; linarith
  exact Real.log_neg (by linarith) (by linarith)

/-- Positivity `0 < critTempUpper A B` in the repaired regime `a2Param A < 2 * a1Param A`. -/
theorem critTempUpper_pos {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : a2Param A < 2 * a1Param A) : 0 < critTempUpper A B :=
  mul_pos (sub_pos.mpr (b1Param_lt_b2Param hAB))
    (inv_pos.mpr (log_ratio_pos_of_a2_lt_two_a1 hAB ha))

/-- Negativity `critTempUpper A B < 0` under literal `2 * a1Param A < a2Param A`. -/
theorem critTempUpper_neg_of_literal {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : 2 * a1Param A < a2Param A) : critTempUpper A B < 0 :=
  mul_neg_of_pos_of_neg (sub_pos.mpr (b1Param_lt_b2Param hAB))
    (inv_lt_zero.mpr (log_ratio_neg_of_two_a1_lt_a2 hAB ha))

/-- Positivity `0 < critTempLower A B` in the symmetric regime `2 * a1Param A < a2Param A`. -/
theorem critTempLower_pos {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : 2 * a1Param A < a2Param A) : 0 < critTempLower A B :=
  mul_pos_of_neg_of_neg (neg_neg_of_pos (b1Param_pos hAB))
    (inv_lt_zero.mpr (log_ratio_neg_of_two_a1_lt_a2 hAB ha))

/-! ### 4. Lyapunov analysis and repaired Proposition C.1 ($a_2 < 2 a_1$) -/

private lemma symKL_binaryPrior_eq {q y : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    discreteKLDiv (binaryPrior q) (binaryPrior y) + discreteKLDiv (binaryPrior y) (binaryPrior q) =
      -(y - q) * (Real.log (1 / y - 1) - Real.log (1 / q - 1)) := by
  rw [discreteKLDiv_add_symm_eq_dotProduct (isInteriorProbDist_binaryPrior_iff.mpr hq)
    (isInteriorProbDist_binaryPrior_iff.mpr hy), one_div_sub_one_eq hy.1.ne',
    one_div_sub_one_eq hq.1.ne', Real.log_div (by linarith [hy.2]) hy.1.ne',
    Real.log_div (by linarith [hq.2]) hq.1.ne']
  simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, binaryPrior_zero, binaryPrior_one]; ring

private lemma tendsto_zero_of_nonneg_le_neg {f ψ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t) (hle : ∀ t ∈ Ici (0 : ℝ), c * f t ≤ -ψ t)
    (hlim : Tendsto ψ atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have hdiv : Tendsto (fun t ↦ -ψ t / c) atTop (𝓝 0) := by
    simpa only [neg_zero, zero_div] using hlim.neg.div_const c
  exact squeeze_zero' (eventually_atTop.mpr ⟨0, hf⟩)
    (eventually_atTop.mpr ⟨0, fun t ht ↦ (le_div_iff₀ hc).mpr (by linarith [hle t ht])⟩) hdiv

private lemma tendsto_of_discreteKLDiv_binaryPrior_tendsto_zero {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {u : ℝ → ℝ} (hu : ∀ t ∈ Ici (0 : ℝ), u t ∈ Ioo (0 : ℝ) 1)
    (hlim : Tendsto (fun t ↦ discreteKLDiv (binaryPrior p) (binaryPrior (u t))) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 p) := by
  have hub : Tendsto (fun t ↦ (1 / 2 : ℝ) * discreteKLDiv (binaryPrior p) (binaryPrior (u t)))
      atTop (𝓝 0) := by simpa only [mul_zero] using hlim.const_mul (1 / 2 : ℝ)
  have hsq : Tendsto (fun t ↦ (u t - p) ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_atTop.mpr ⟨0, fun t ht ↦ by
        nlinarith [two_mul_sq_le_discreteKLDiv_binaryPrior hp (hu t ht)]⟩) hub
  have habs : Tendsto (fun t ↦ |u t - p|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

private lemma antitoneOn_of_hasDerivWithinAt_nonpos_Ici {g g' : ℝ → ℝ}
    (hg_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g (g' t) (Ici 0) t)
    (hg'_np : ∀ t ∈ Ici (0 : ℝ), g' t ≤ 0) : AntitoneOn g (Ici 0) := by
  have hg_cont : ContinuousOn g (Ici 0) := fun t ht ↦ (hg_d t ht).continuousWithinAt
  intro a ha b _ hab
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
    (hg_cont.mono (Ici_subset_Ici.mpr ha))
    (fun s hs ↦ (hg_d s (ha.trans hs)).mono (Ici_subset_Ici.mpr (ha.trans hs)))
    (fun s hs ↦ by simpa using hg'_np s (ha.trans hs)) hab

private lemma tendsto_deriv_zero_of_antitoneOn_nonneg {g g' : ℝ → ℝ}
    (hg_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t) (hg_anti : AntitoneOn g (Ici 0))
    (hg_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g (g' t) (Ici 0) t)
    (hg'_uc : UniformContinuousOn g' (Ici 0)) : Tendsto g' atTop (𝓝 0) := by
  let G : ℝ → ℝ := fun t ↦ g (max t 0)
  have hG_anti : Antitone G := fun s t hst ↦
    hg_anti (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
  have hg_lim : Tendsto g atTop (𝓝 (⨅ t, G t)) :=
    (tendsto_atTop_ciInf hG_anti ⟨0, fun _ ⟨t, ht⟩ ↦ ht ▸ hg_nn _ (le_max_right t 0)⟩).congr'
      (eventually_atTop.mpr ⟨0, fun t ht ↦ by simp [G, max_eq_left ht]⟩)
  exact ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
    (fun t ht ↦ (hg_d t ht).continuousWithinAt) hg_lim
    (fun t ht ↦ (hg_d t ht).mono (Ici_subset_Ici.mpr ht)) hg'_uc

private lemma uniformContinuousOn_comp_traj {F : Type*} [SeminormedAddCommGroup F]
    {A B : Matrix (Fin 2) (Fin 2) ℝ} {Ty : ℝ} {z : ℝ → ℝ × ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKy : ∀ w ∈ K, w.2 ∈ Ioo (0 : ℝ) 1)
    (hzK : ∀ t ∈ Ici (0 : ℝ), z t ∈ K) (hz : IsTwoByTwoTrajectory A B Ty z)
    {φ : ℝ × ℝ → F} (hφ : ContinuousOn φ K) :
    UniformContinuousOn (fun t ↦ φ (z t)) (Ici 0) := by
  have hv_cont : ContinuousOn (twoByTwoField A B Ty) K :=
    (contDiffOn_twoByTwoField A B Ty).continuousOn.mono fun w hw ↦ ⟨trivial, hKy w hw⟩
  obtain ⟨M, hMK⟩ := (hK.image_of_continuousOn hv_cont).isBounded.exists_norm_le
  have hLip : ∀ s ∈ Ici (0 : ℝ), ∀ t ∈ Ici (0 : ℝ), ‖z t - z s‖ ≤ M * |t - s| := fun s hs t ht ↦ by
    simpa only [Real.norm_eq_abs] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ (hz.2 r hr).2) (fun r hr ↦ hMK _ ⟨z r, hzK r hr, rfl⟩) hs ht
  have hz_uc : UniformContinuousOn z (Ici 0) := Metric.uniformContinuousOn_iff.mpr fun ε hε ↦ by
    have hM1 : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    refine ⟨ε / max M 1, div_pos hε hM1, fun s hs t ht hst ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]; rw [Real.dist_eq, abs_sub_comm] at hst
    exact (hLip s hs t ht).trans_lt ((mul_le_mul_of_nonneg_right (le_max_left M 1)
      (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hst hM1).trans_eq (mul_div_cancel₀ ε hM1.ne')))
  exact (hK.uniformContinuousOn_of_continuous hφ).comp hz_uc hzK

private lemma continuousOn_discreteKLDiv_binaryPrior :
    ContinuousOn (fun w : ℝ × ℝ ↦ discreteKLDiv (binaryPrior w.1) (binaryPrior w.2))
      (Ioo 0 1 ×ˢ Ioo 0 1) := by
  let U : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
  have h1 : ContinuousOn (fun w : ℝ × ℝ ↦ w.1) U := continuous_fst.continuousOn
  have h2 : ContinuousOn (fun w : ℝ × ℝ ↦ w.2) U := continuous_snd.continuousOn
  have h1c : ContinuousOn (fun w : ℝ × ℝ ↦ 1 - w.1) U := continuousOn_const.sub h1
  have h2c : ContinuousOn (fun w : ℝ × ℝ ↦ 1 - w.2) U := continuousOn_const.sub h2
  refine ((h1.mul ((h1.div h2 fun _ hw ↦ hw.2.1.ne').log fun _ hw ↦
      div_ne_zero hw.1.1.ne' hw.2.1.ne')).add
    (h1c.mul ((h1c.div h2c fun _ hw ↦ (sub_pos.mpr hw.2.2).ne').log fun _ hw ↦
      div_ne_zero (sub_pos.mpr hw.1.2).ne' (sub_pos.mpr hw.2.2).ne'))).congr
    fun w _ ↦ discreteKLDiv_binaryPrior_eq w.1 w.2

private lemma continuousOn_symKL_binaryPrior {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) {K : Set (ℝ × ℝ)}
    (hKy : ∀ w ∈ K, w.2 ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun w : ℝ × ℝ ↦
      discreteKLDiv (binaryPrior q) (binaryPrior w.2) +
        discreteKLDiv (binaryPrior w.2) (binaryPrior q)) K := by
  have h1 : ContinuousOn (fun w : ℝ × ℝ ↦ (q, w.2)) K :=
    continuousOn_const.prodMk continuous_snd.continuousOn
  have h2 : ContinuousOn (fun w : ℝ × ℝ ↦ (w.2, q)) K :=
    continuous_snd.continuousOn.prodMk continuousOn_const
  have ha : ContinuousOn (fun w : ℝ × ℝ ↦ discreteKLDiv (binaryPrior q) (binaryPrior w.2)) K := by
    simpa only [Function.comp_def] using
      continuousOn_discreteKLDiv_binaryPrior.comp h1 fun w hw ↦ ⟨hq, hKy w hw⟩
  have hb : ContinuousOn (fun w : ℝ × ℝ ↦ discreteKLDiv (binaryPrior w.2) (binaryPrior q)) K := by
    simpa only [Function.comp_def] using
      continuousOn_discreteKLDiv_binaryPrior.comp h2 fun w hw ↦ ⟨hKy w hw, hq⟩
  exact ha.add hb

private noncomputable def interiorLyapunov (A B : Matrix (Fin 2) (Fin 2) ℝ) (Ty : ℝ)
    (z : ℝ × ℝ) : ℝ :=
  b2Param B * discreteKLDiv
      (binaryPrior ((b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B))
      (binaryPrior z.1) +
    (-a2Param A) * discreteKLDiv (binaryPrior (a1Param A / a2Param A)) (binaryPrior z.2)

private lemma hasDerivWithinAt_interiorLyapunov {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) {Ty : ℝ}
    (hp : (b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B ∈ Ioo (0 : ℝ) 1)
    {z : ℝ → ℝ × ℝ} (hz : IsTwoByTwoTrajectory A B Ty z) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun r ↦ interiorLyapunov A B Ty (z r))
      (-(-a2Param A) * Ty *
        (discreteKLDiv (binaryPrior (a1Param A / a2Param A)) (binaryPrior (z t).2) +
        discreteKLDiv (binaryPrior (z t).2) (binaryPrior (a1Param A / a2Param A)))) (Ici 0) t := by
  set p := (b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B
  set q := a1Param A / a2Param A
  have hq := div_a1Param_a2Param_mem_Ioo hAB; have hzt := (hz.2 t ht).1
  have hd1 := (hasDerivWithinAt_discreteKLDiv_binaryPrior hp hzt.1
    (hasDerivWithinAt_fst (hz.2 t ht).2)).const_mul (b2Param B)
  have hd2 := (hasDerivWithinAt_discreteKLDiv_binaryPrior hq hzt.2
    (hasDerivWithinAt_snd (hz.2 t ht).2)).const_mul (-a2Param A)
  have ha_eq : a1Param A - a2Param A * (z t).2 = -a2Param A * ((z t).2 - q) := by
    dsimp [q]; field_simp [(a2Param_neg hAB).ne]; ring
  have hb_eq : b1Param B - b2Param B * (z t).1 + Ty * Real.log (1 / (z t).2 - 1) =
      -b2Param B * ((z t).1 - p) + Ty * (Real.log (1 / (z t).2 - 1) - Real.log (1 / q - 1)) := by
    rw [show 1 / q - 1 = a2Param A / a1Param A - 1 by dsimp [q]; rw [one_div_div]]
    dsimp [p]; field_simp [(b2Param_pos hAB).ne']; ring
  refine (hd1.add hd2).congr_deriv ?_; rw [ha_eq, hb_eq, symKL_binaryPrior_eq hq hzt.2]; ring

private lemma exists_compact_of_interiorLyapunov_le {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) {Ty : ℝ}
    (hp : (b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B ∈ Ioo (0 : ℝ) 1)
    {z : ℝ → ℝ × ℝ} (hz : IsTwoByTwoTrajectory A B Ty z)
    (hle : ∀ t ∈ Ici (0 : ℝ), interiorLyapunov A B Ty (z t) ≤ interiorLyapunov A B Ty (z 0)) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      ∀ t ∈ Ici (0 : ℝ), z t ∈ K := by
  have hq := div_a1Param_a2Param_mem_Ioo hAB
  have hb2 := b2Param_pos hAB; have ha2 := neg_pos.mpr (a2Param_neg hAB)
  let M0 := interiorLyapunov A B Ty (z 0)
  obtain ⟨δ₁, _, hδ₁_sub, hδ₁_mem⟩ := exists_Icc_of_discreteKLDiv_binaryPrior_le hp (M0 / b2Param B)
  obtain ⟨δ₂, _, hδ₂_sub, hδ₂_mem⟩ :=
    exists_Icc_of_discreteKLDiv_binaryPrior_le hq (M0 / (-a2Param A))
  refine ⟨Icc δ₁ (1 - δ₁) ×ˢ Icc δ₂ (1 - δ₂), isCompact_Icc.prod isCompact_Icc,
    prod_mono hδ₁_sub hδ₂_sub, fun t ht ↦ ?_⟩
  have hzt := (hz.2 t ht).1
  have hlt : b2Param B * discreteKLDiv
        (binaryPrior ((b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B))
        (binaryPrior (z t).1) +
      (-a2Param A) * discreteKLDiv (binaryPrior (a1Param A / a2Param A))
        (binaryPrior (z t).2) ≤ M0 :=
    hle t ht
  have hk1 := discreteKLDiv_binaryPrior_nonneg hp hzt.1
  have hk2 := discreteKLDiv_binaryPrior_nonneg hq hzt.2
  exact ⟨hδ₁_mem _ hzt.1 ((le_div_iff₀ hb2).mpr (by nlinarith)),
    hδ₂_mem _ hzt.2 ((le_div_iff₀ ha2).mpr (by nlinarith))⟩

private lemma tendsto_interiorRest_of_mem_Ioo {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) {Ty : ℝ} (hTy : 0 < Ty)
    (hp : (b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B ∈ Ioo (0 : ℝ) 1)
    {z : ℝ → ℝ × ℝ} (hz : IsTwoByTwoTrajectory A B Ty z) :
    Tendsto z atTop (𝓝 ((b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B,
      a1Param A / a2Param A)) := by
  set p := (b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B
  set q := a1Param A / a2Param A
  have hq : q ∈ Ioo (0 : ℝ) 1 := div_a1Param_a2Param_mem_Ioo hAB
  have hb2 := b2Param_pos hAB; have ha2 := neg_pos.mpr (a2Param_neg hAB)
  have hc_kl : 0 < (-a2Param A) * Ty := mul_pos ha2 hTy
  let g : ℝ → ℝ := fun t ↦ interiorLyapunov A B Ty (z t)
  let ψ : ℝ × ℝ → ℝ := fun w ↦ -((-a2Param A) * Ty) *
    (discreteKLDiv (binaryPrior q) (binaryPrior w.2) +
      discreteKLDiv (binaryPrior w.2) (binaryPrior q))
  have hg_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g (ψ (z t)) (Ici 0) t := fun t ht ↦ by
    simpa only [ψ, neg_mul] using hasDerivWithinAt_interiorLyapunov hAB hp hz ht
  have hg_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g t := fun t ht ↦
    add_nonneg (mul_nonneg hb2.le (discreteKLDiv_binaryPrior_nonneg hp (hz.2 t ht).1.1))
      (mul_nonneg ha2.le (discreteKLDiv_binaryPrior_nonneg hq (hz.2 t ht).1.2))
  have hg'_np : ∀ t ∈ Ici (0 : ℝ), ψ (z t) ≤ 0 := fun t ht ↦ by
    have h1 := discreteKLDiv_binaryPrior_nonneg hq (hz.2 t ht).1.2
    have h2 := discreteKLDiv_binaryPrior_nonneg (hz.2 t ht).1.2 hq; dsimp only [ψ]; nlinarith
  have hg_anti := antitoneOn_of_hasDerivWithinAt_nonpos_Ici hg_d hg'_np
  obtain ⟨K, hK, hKU, hzK⟩ := exists_compact_of_interiorLyapunov_le hAB hp hz
    fun t ht ↦ hg_anti le_rfl ht ht
  have hKy : ∀ w ∈ K, w.2 ∈ Ioo (0 : ℝ) 1 := fun _ hw ↦ (hKU hw).2
  have hψ_lim := tendsto_deriv_zero_of_antitoneOn_nonneg hg_nn hg_anti hg_d
    (uniformContinuousOn_comp_traj hK hKy hzK hz
      (continuousOn_const.mul (continuousOn_symKL_binaryPrior hq hKy)))
  have hkl_lim := tendsto_zero_of_nonneg_le_neg hc_kl
    (fun t ht ↦ discreteKLDiv_binaryPrior_nonneg hq (hz.2 t ht).1.2)
    (fun t ht ↦ by
      have h2 := discreteKLDiv_binaryPrior_nonneg (hz.2 t ht).1.2 hq
      dsimp only [ψ]; nlinarith) hψ_lim
  have hy_lim :=
    tendsto_of_discreteKLDiv_binaryPrior_tendsto_zero hq (fun t ht ↦ (hz.2 t ht).1.2) hkl_lim
  have hv_cont : ContinuousOn (twoByTwoField A B Ty) K :=
    (contDiffOn_twoByTwoField A B Ty).continuousOn.mono fun w hw ↦ ⟨trivial, hKy w hw⟩
  have hy'_lim : Tendsto (fun t ↦ (twoByTwoField A B Ty (z t)).2) atTop (𝓝 0) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      (fun t ht ↦ (hasDerivWithinAt_snd (hz.2 t ht).2).continuousWithinAt) hy_lim
      (fun t ht ↦ (hasDerivWithinAt_snd (hz.2 t ht).2).mono (Ici_subset_Ici.mpr ht))
      (uniformContinuousOn_comp_traj hK hKy hzK hz
        (continuous_snd.continuousOn.comp hv_cont (mapsTo_image _ _)))
  have hbrack_lim : Tendsto
      (fun t ↦ b1Param B - b2Param B * (z t).1 + Ty * Real.log (1 / (z t).2 - 1)) atTop (𝓝 0) := by
    have hdiv := hy'_lim.div (hy_lim.mul (tendsto_const_nhds.sub hy_lim))
      (mul_ne_zero hq.1.ne' (sub_pos.mpr hq.2).ne')
    rw [zero_div] at hdiv; refine hdiv.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    dsimp only [Pi.div_apply]; rw [twoByTwoField_snd, mul_div_cancel_left₀ _
      (mul_ne_zero (hz.2 t ht).1.2.1.ne' (sub_pos.mpr (hz.2 t ht).1.2.2).ne')]
  have hlog_lim : Tendsto (fun t ↦ Ty * Real.log (1 / (z t).2 - 1))
      atTop (𝓝 (Ty * Real.log (a2Param A / a1Param A - 1))) := by
    rw [show a2Param A / a1Param A - 1 = 1 / q - 1 by dsimp [q]; rw [one_div_div]]
    have hq_pos : 0 < 1 / q - 1 := one_div_sub_one_eq hq.1.ne' ▸ div_pos (by linarith [hq.2]) hq.1
    exact ((Real.continuousAt_log hq_pos.ne').tendsto.comp
      ((tendsto_const_nhds.div hy_lim hq.1.ne').sub tendsto_const_nhds)).const_mul Ty
  have hx_lim : Tendsto (fun t ↦ (z t).1) atTop (𝓝 p) := by
    have hdiv := (((tendsto_const_nhds (x := b1Param B)).add hlog_lim).sub hbrack_lim).div_const
      (b2Param B)
    rw [sub_zero] at hdiv; exact hdiv.congr fun _ ↦ by field_simp [hb2.ne']; ring
  exact hx_lim.prodMk_nhds hy_lim

private lemma interiorFixedPoints_eq_singleton_of_mem_Ioo {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) {Ty : ℝ}
    (hp : (b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B ∈ Ioo (0 : ℝ) 1) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | twoByTwoField A B Ty z = (0, 0)} =
      {((b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B,
        a1Param A / a2Param A)} := by
  have hmem := mk_mem_prod hp (div_a1Param_a2Param_mem_Ioo hAB)
  ext z; simp only [mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun ⟨hz, hf⟩ ↦ Prod.ext ((twoByTwoField_eq_zero_iff_of_mem_Ioo hAB Ty hz).mp hf).2
    ((twoByTwoField_eq_zero_iff_of_mem_Ioo hAB Ty hz).mp hf).1,
    by rintro rfl; exact ⟨hmem, (twoByTwoField_eq_zero_iff_of_mem_Ioo hAB Ty hmem).mpr ⟨rfl, rfl⟩⟩⟩

/-- **Proposition C.1, Case 1 (conservation)**: when `Ty = 0`, the weighted KL Hamiltonian is
constant along every `IsTwoByTwoTrajectory A B 0 z`. -/
theorem twoByTwo_hamiltonian_conserved {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) {z : ℝ → ℝ × ℝ} (hz : IsTwoByTwoTrajectory A B 0 z)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    b2Param B * discreteKLDiv (binaryPrior (b1Param B / b2Param B)) (binaryPrior (z t).1) +
        (-a2Param A) * discreteKLDiv (binaryPrior (a1Param A / a2Param A)) (binaryPrior (z t).2) =
      b2Param B * discreteKLDiv (binaryPrior (b1Param B / b2Param B)) (binaryPrior (z 0).1) +
        (-a2Param A) * discreteKLDiv (binaryPrior (a1Param A / a2Param A))
          (binaryPrior (z 0).2) := by
  have hp : (b1Param B + 0 * Real.log (a2Param A / a1Param A - 1)) / b2Param B ∈ Ioo (0 : ℝ) 1 := by
    simpa only [zero_mul, add_zero] using div_b1Param_b2Param_mem_Ioo hAB
  have hd : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ interiorLyapunov A B 0 (z r)) 0 (Ici 0) s := fun s hs ↦ by
    simpa only [mul_zero, zero_mul] using hasDerivWithinAt_interiorLyapunov hAB hp hz hs
  have hle1 := antitoneOn_of_hasDerivWithinAt_nonpos_Ici hd (fun _ _ ↦ le_rfl) le_rfl ht ht
  have hle2 := antitoneOn_of_hasDerivWithinAt_nonpos_Ici (fun s hs ↦ (hd s hs).neg)
    (fun _ _ ↦ by simp only [neg_zero, le_rfl]) le_rfl ht ht
  dsimp at hle1 hle2
  have heq : interiorLyapunov A B 0 (z t) = interiorLyapunov A B 0 (z 0) := by linarith
  dsimp only [interiorLyapunov] at heq
  simpa only [zero_mul, add_zero] using heq

/-- **Proposition C.1, Case 1 (non-convergence)**: when `Ty = 0`, no trajectory starting away from
the interior Nash equilibrium converges. -/
theorem not_tendsto_of_isTwoByTwoTrajectory_zero {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) {z : ℝ → ℝ × ℝ} (hz : IsTwoByTwoTrajectory A B 0 z)
    (hne : z 0 ≠ (b1Param B / b2Param B, a1Param A / a2Param A)) :
    ¬ ∃ L : ℝ × ℝ, Tendsto z atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  set p := b1Param B / b2Param B; set q := a1Param A / a2Param A
  have hp := div_b1Param_b2Param_mem_Ioo hAB; have hq := div_a1Param_a2Param_mem_Ioo hAB
  have hb2 := b2Param_pos hAB; have ha2 := neg_pos.mpr (a2Param_neg hAB)
  have hp0 :
      (b1Param B + 0 * Real.log (a2Param A / a1Param A - 1)) / b2Param B ∈ Ioo (0 : ℝ) 1 := by
    simpa using hp
  let H : ℝ × ℝ → ℝ := fun w ↦ b2Param B * discreteKLDiv (binaryPrior p) (binaryPrior w.1) +
    (-a2Param A) * discreteKLDiv (binaryPrior q) (binaryPrior w.2)
  have hH_const : ∀ t ∈ Ici (0 : ℝ), H (z t) = H (z 0) :=
    fun t ht ↦ twoByTwo_hamiltonian_conserved hAB hz ht
  have hH0_pos : 0 < H (z 0) := by
    have hk1 := discreteKLDiv_binaryPrior_nonneg hp hz.1.1
    have hk2 := discreteKLDiv_binaryPrior_nonneg hq hz.1.2
    rcases ne_or_eq (z 0).1 p with hne1 | heq1
    · have hpos := discreteKLDiv_pos_of_ne (isProbDist_binaryPrior_iff.mpr (Ioo_subset_Icc_self hp))
        (isInteriorProbDist_binaryPrior_iff.mpr hz.1.1) fun h ↦ hne1 (congrArg (· 0) h.symm)
      dsimp [H]; nlinarith
    · have hne2 : (z 0).2 ≠ q := fun heq2 ↦ hne (Prod.ext heq1 heq2)
      have hpos := discreteKLDiv_pos_of_ne (isProbDist_binaryPrior_iff.mpr (Ioo_subset_Icc_self hq))
        (isInteriorProbDist_binaryPrior_iff.mpr hz.1.2) fun h ↦ hne2 (congrArg (· 0) h.symm)
      dsimp [H]; nlinarith
  obtain ⟨K, hK, hKU, hzK⟩ := exists_compact_of_interiorLyapunov_le hAB hp0 hz fun t ht ↦ by
    simpa [interiorLyapunov, H] using (hH_const t ht).le
  have hL_Ioo : L ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
    hKU (hK.isClosed.mem_of_tendsto hL (eventually_atTop.mpr ⟨0, hzK⟩))
  have hv_on := (contDiffOn_twoByTwoField A B 0).continuousOn
  have hv_zero : Tendsto (fun t ↦ twoByTwoField A B 0 (z t)) atTop (𝓝 (0, 0)) :=
    ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt
      (fun t ht ↦ (hz.2 t ht).2.continuousWithinAt) hL
      (fun t ht ↦ (hz.2 t ht).2.mono (Ici_subset_Ici.mpr ht))
      (uniformContinuousOn_comp_traj hK (fun _ hw ↦ (hKU hw).2) hzK hz
        (hv_on.mono fun _ hw ↦ ⟨trivial, (hKU hw).2⟩))
  have hv_L := (hv_on.continuousAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hL_Ioo.2⟩)).tendsto.comp hL
  have hfp := (twoByTwoField_eq_zero_iff_of_mem_Ioo hAB 0 hL_Ioo).mp
    (tendsto_nhds_unique hv_L hv_zero)
  have hL_eq : L = (p, q) := Prod.ext (by simpa [p] using hfp.2) hfp.1
  let U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have h1 : ContinuousOn (fun w : ℝ × ℝ ↦ discreteKLDiv (binaryPrior p) (binaryPrior w.1)) U :=
    (continuousOn_discreteKLDiv_binaryPrior.comp (ContinuousOn.prodMk continuousOn_const
      continuous_fst.continuousOn) fun _ (hw : _ ∈ U) ↦ ⟨hp, hw.1⟩).congr
      fun _ _ ↦ rfl
  have h2 : ContinuousOn (fun w : ℝ × ℝ ↦ discreteKLDiv (binaryPrior q) (binaryPrior w.2)) U :=
    (continuousOn_discreteKLDiv_binaryPrior.comp (ContinuousOn.prodMk continuousOn_const
      continuous_snd.continuousOn) fun _ (hw : _ ∈ U) ↦ ⟨hq, hw.2⟩).congr
      fun _ _ ↦ rfl
  have hH_on : ContinuousOn H U :=
    (continuousOn_const.mul h1).add (continuousOn_const.mul h2)
  have hHL_eq : H L = H (z 0) := tendsto_nhds_unique
    ((hH_on.continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hL_Ioo)).tendsto.comp hL)
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (hH_const t ht).symm⟩))
  have hHpq : H (p, q) = 0 := by simp only [H, discreteKLDiv_self, mul_zero, add_zero]
  rw [hL_eq, hHpq] at hHL_eq
  linarith

/-- For `0 < Ty < critTempUpper A B` under `a2Param A < 2 * a1Param A`, the interior resting point
lies in `(0, 1) × (0, 1)`. -/
theorem interiorRest_mem_Ioo_of_lt_critTempUpper {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : a2Param A < 2 * a1Param A) {Ty : ℝ}
    (hTy0 : 0 < Ty) (hTy_lt : Ty < critTempUpper A B) :
    ((b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B,
      a1Param A / a2Param A) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  have hlog := log_ratio_pos_of_a2_lt_two_a1 hAB ha
  have hb1 := b1Param_pos hAB; have hb2 := b2Param_pos hAB
  rw [critTempUpper_def, lt_mul_inv_iff₀ hlog] at hTy_lt
  exact ⟨⟨div_pos (by nlinarith) hb2, (div_lt_one hb2).mpr (by linarith)⟩,
    div_a1Param_a2Param_mem_Ioo hAB⟩

/-- **Proposition C.1, Case 2 (unique interior resting point)** for `0 < Ty < critTempUpper A B`. -/
theorem interiorFixedPoints_eq_singleton_of_lt_critTempUpper {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : a2Param A < 2 * a1Param A) {Ty : ℝ}
    (hTy0 : 0 < Ty) (hTy_lt : Ty < critTempUpper A B) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | twoByTwoField A B Ty z = (0, 0)} =
      {((b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B,
        a1Param A / a2Param A)} :=
  interiorFixedPoints_eq_singleton_of_mem_Ioo hAB
    (interiorRest_mem_Ioo_of_lt_critTempUpper hAB ha hTy0 hTy_lt).1

/-- **Proposition C.1, Case 2 (global convergence)** for `0 < Ty < critTempUpper A B`. -/
theorem tendsto_interiorRest_of_lt_critTempUpper {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : a2Param A < 2 * a1Param A) {Ty : ℝ}
    (hTy0 : 0 < Ty) (hTy_lt : Ty < critTempUpper A B)
    {z : ℝ → ℝ × ℝ} (hz : IsTwoByTwoTrajectory A B Ty z) :
    Tendsto z atTop (𝓝 ((b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B,
      a1Param A / a2Param A)) :=
  tendsto_interiorRest_of_mem_Ioo hAB hTy0
    (interiorRest_mem_Ioo_of_lt_critTempUpper hAB ha hTy0 hTy_lt).1 hz

/-- **Remark 2 monotonicity ($a_2 < 2 a_1$)**: player `0`'s interior equilibrium coordinate
increases strictly in `Ty`. -/
theorem strictMono_interiorRestFst_of_a2_lt_two_a1 {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : a2Param A < 2 * a1Param A) :
    StrictMono (fun Ty : ℝ ↦
      (b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B) := fun _ _ hst ↦ by
  have hlog := log_ratio_pos_of_a2_lt_two_a1 hAB ha
  exact div_lt_div_of_pos_right (by nlinarith) (b2Param_pos hAB)

/-- **Proposition C.1, Case 3 (no interior resting point)** when `critTempUpper A B < Ty`. -/
theorem interiorFixedPoints_eq_empty_of_critTempUpper_lt {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : a2Param A < 2 * a1Param A) {Ty : ℝ}
    (hTy : critTempUpper A B < Ty) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | twoByTwoField A B Ty z = (0, 0)} = ∅ := by
  ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨hz, hf⟩
  have hz1 := ((twoByTwoField_eq_zero_iff_of_mem_Ioo hAB Ty hz).mp hf).2
  rw [critTempUpper_def, mul_inv_lt_iff₀ (log_ratio_pos_of_a2_lt_two_a1 hAB ha)] at hTy
  have hgt1 : 1 < z.1 := by rw [hz1, one_lt_div (b2Param_pos hAB)]; linarith
  linarith [hz.1.2]

/-- Upper-boundary equilibrium coordinate $(1 + \exp((b_2 - b_1) / T_y))^{-1} \in (0, 1)$. -/
theorem upperBoundaryExploreProb_mem_Ioo (B : Matrix (Fin 2) (Fin 2) ℝ) (Ty : ℝ) :
    (1 + Real.exp ((b2Param B - b1Param B) / Ty))⁻¹ ∈ Ioo (0 : ℝ) 1 := by
  have hexp := Real.exp_pos ((b2Param B - b1Param B) / Ty)
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Stationary point `(1, (1 + exp((b2 - b1) / Ty))⁻¹)` at `x = 1` when `0 < Ty`. -/
theorem twoByTwoField_one_upperBoundary_eq_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) {Ty : ℝ}
    (hTy : 0 < Ty) :
    twoByTwoField A B Ty (1, (1 + Real.exp ((b2Param B - b1Param B) / Ty))⁻¹) = (0, 0) := by
  have hinv : 1 / (1 + Real.exp ((b2Param B - b1Param B) / Ty))⁻¹ - 1 =
      Real.exp ((b2Param B - b1Param B) / Ty) := by rw [one_div, inv_inv]; ring
  ext <;> simp only [twoByTwoField_fst, twoByTwoField_snd, sub_self, mul_zero, zero_mul]
  rw [hinv, Real.log_exp, mul_one, mul_div_cancel₀ _ hTy.ne']; ring

/-- **Proposition C.1, Case 3 (high-temperature uniform limit)**: `(1 + exp((b2 - b1) / Ty))⁻¹ →
1 / 2`. -/
theorem tendsto_upperBoundaryExploreProb_atTop (B : Matrix (Fin 2) (Fin 2) ℝ) :
    Tendsto (fun Ty : ℝ ↦ (1 + Real.exp ((b2Param B - b1Param B) / Ty))⁻¹) atTop (𝓝 (1 / 2)) := by
  have hexp : Tendsto (fun Ty : ℝ ↦ 1 + Real.exp ((b2Param B - b1Param B) / Ty))
      atTop (𝓝 (1 + Real.exp 0)) := tendsto_const_nhds.add
    (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_id))
  rw [Real.exp_zero] at hexp
  exact (show ((1 : ℝ) + 1)⁻¹ = 1 / 2 by norm_num) ▸ hexp.inv₀ (by norm_num)

/-- **Proposition C.1, Case 3 (global boundary attraction)** when `critTempUpper A B < Ty`. -/
theorem tendsto_upperBoundary_of_critTempUpper_lt {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : a2Param A < 2 * a1Param A) {Ty : ℝ}
    (hTy : critTempUpper A B < Ty) {z : ℝ → ℝ × ℝ} (hz : IsTwoByTwoTrajectory A B Ty z) :
    Tendsto z atTop (𝓝 (1, (1 + Real.exp ((b2Param B - b1Param B) / Ty))⁻¹)) := by
  have hTy0 : 0 < Ty := (critTempUpper_pos hAB ha).trans hTy
  set qb := (1 + Real.exp ((b2Param B - b1Param B) / Ty))⁻¹; set qn := a1Param A / a2Param A
  have hqb : qb ∈ Ioo (0 : ℝ) 1 := upperBoundaryExploreProb_mem_Ioo B Ty
  have hqn : qn ∈ Ioo (0 : ℝ) 1 := div_a1Param_a2Param_mem_Ioo hAB
  have hb2 := b2Param_pos hAB; have ha2 := neg_pos.mpr (a2Param_neg hAB)
  have hc_kl : 0 < (-a2Param A) * Ty := mul_pos ha2 hTy0
  have hlog_qb : Real.log (1 / qb - 1) = (b2Param B - b1Param B) / Ty := by
    rw [show 1 / qb - 1 = Real.exp ((b2Param B - b1Param B) / Ty) by
      dsimp [qb]; rw [one_div, inv_inv]; ring, Real.log_exp]
  have hqn_lt_qb : qn < qb := by
    have h1 : (b2Param B - b1Param B) / Ty < Real.log (1 / qn - 1) := by
      rw [show 1 / qn - 1 = a2Param A / a1Param A - 1 by dsimp [qn]; rw [one_div_div],
        div_lt_iff₀ hTy0]
      rw [critTempUpper_def, mul_inv_lt_iff₀ (log_ratio_pos_of_a2_lt_two_a1 hAB ha)] at hTy
      linarith
    have hexp := (Real.exp_lt_exp.mpr h1).trans_eq
      (Real.exp_log (one_div_sub_one_eq hqn.1.ne' ▸ div_pos (by linarith [hqn.2]) hqn.1))
    simpa only [qb, inv_inv] using inv_strictAnti₀ (by positivity)
      (show 1 + Real.exp ((b2Param B - b1Param B) / Ty) < qn⁻¹ by rw [one_div] at hexp; linarith)
  have hc_pos : 0 < b2Param B * (-a2Param A) * (qb - qn) :=
    mul_pos (mul_pos hb2 ha2) (sub_pos.mpr hqn_lt_qb)
  let W : ℝ → ℝ := fun t ↦
    -b2Param B * Real.log (z t).1 +
      (-a2Param A) * discreteKLDiv (binaryPrior qb) (binaryPrior (z t).2)
  let ω : ℝ × ℝ → ℝ := fun w ↦ -(b2Param B * (-a2Param A) * (qb - qn)) * (1 - w.1) -
    ((-a2Param A) * Ty) *
      (discreteKLDiv (binaryPrior qb) (binaryPrior w.2) +
        discreteKLDiv (binaryPrior w.2) (binaryPrior qb))
  have hW_d : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt W (ω (z t)) (Ici 0) t := fun t ht ↦ by
    have hzt := (hz.2 t ht).1
    have hd1 := ((hasDerivWithinAt_fst (hz.2 t ht).2).log hzt.1.1.ne').const_mul (-b2Param B)
    have hd2 := (hasDerivWithinAt_discreteKLDiv_binaryPrior hqb hzt.2
      (hasDerivWithinAt_snd (hz.2 t ht).2)).const_mul (-a2Param A)
    have ha_eq : a1Param A - a2Param A * (z t).2 = -a2Param A * ((z t).2 - qn) := by
      dsimp [qn]; field_simp [(a2Param_neg hAB).ne]; ring
    have hb_eq : b1Param B - b2Param B * (z t).1 + Ty * Real.log (1 / (z t).2 - 1) =
        b2Param B * (1 - (z t).1) + Ty * (Real.log (1 / (z t).2 - 1) - Real.log (1 / qb - 1)) := by
      rw [hlog_qb]; field_simp [hTy0.ne']; ring
    refine (hd1.add hd2).congr_deriv ?_
    dsimp only [ω]; rw [twoByTwoField_fst, ha_eq, hb_eq, symKL_binaryPrior_eq hqb hzt.2]
    field_simp [hzt.1.1.ne']; ring
  have hW_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ W t := fun t ht ↦ by
    have hzt := (hz.2 t ht).1; have hl := Real.log_neg hzt.1.1 hzt.1.2
    have hk := discreteKLDiv_binaryPrior_nonneg hqb hzt.2; dsimp [W]; nlinarith
  have hω_np : ∀ t ∈ Ici (0 : ℝ), ω (z t) ≤ 0 := fun t ht ↦ by
    have hzt := (hz.2 t ht).1
    have h1 := mul_nonneg hc_pos.le (by linarith [hzt.1.2] : 0 ≤ 1 - (z t).1)
    have h2 := mul_nonneg hc_kl.le
      (add_nonneg (discreteKLDiv_binaryPrior_nonneg hqb hzt.2)
        (discreteKLDiv_binaryPrior_nonneg hzt.2 hqb))
    dsimp only [ω]; linarith
  have hW_anti := antitoneOn_of_hasDerivWithinAt_nonpos_Ici hW_d hω_np
  obtain ⟨δ₂, _, hδ₂_sub, hδ₂_mem⟩ :=
    exists_Icc_of_discreteKLDiv_binaryPrior_le hqb (W 0 / (-a2Param A))
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc δ₂ (1 - δ₂)
  have hKy : ∀ w ∈ K, w.2 ∈ Ioo (0 : ℝ) 1 := fun _ hw ↦ hδ₂_sub hw.2
  have hzK : ∀ t ∈ Ici (0 : ℝ), z t ∈ K := fun t ht ↦ by
    have hzt := (hz.2 t ht).1; have hle := hW_anti le_rfl ht ht
    have hl := Real.log_neg hzt.1.1 hzt.1.2
    exact ⟨Ioo_subset_Icc_self hzt.1,
      hδ₂_mem _ hzt.2 ((le_div_iff₀ ha2).mpr (by dsimp [W] at hle; nlinarith))⟩
  have hω_lim := tendsto_deriv_zero_of_antitoneOn_nonneg hW_nn hW_anti hW_d
    (uniformContinuousOn_comp_traj (isCompact_Icc.prod isCompact_Icc) hKy hzK hz
      ((continuousOn_const.mul (continuousOn_const.sub continuous_fst.continuousOn)).sub
        (continuousOn_const.mul (continuousOn_symKL_binaryPrior hqb hKy))))
  have h1x_lim := tendsto_zero_of_nonneg_le_neg hc_pos (f := fun t ↦ 1 - (z t).1)
    (fun t ht ↦ by linarith [(hz.2 t ht).1.1.2])
    (fun t ht ↦ by
      have h2 := mul_nonneg hc_kl.le
        (add_nonneg (discreteKLDiv_binaryPrior_nonneg hqb (hz.2 t ht).1.2)
        (discreteKLDiv_binaryPrior_nonneg (hz.2 t ht).1.2 hqb)); dsimp only [ω]; linarith) hω_lim
  have hx_lim : Tendsto (fun t ↦ (z t).1) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1x_lim
  have hkl_lim := tendsto_zero_of_nonneg_le_neg hc_kl
    (f := fun t ↦ discreteKLDiv (binaryPrior qb) (binaryPrior (z t).2))
    (fun t ht ↦ discreteKLDiv_binaryPrior_nonneg hqb (hz.2 t ht).1.2)
    (fun t ht ↦ by
      have h1 := mul_nonneg hc_pos.le (by linarith [(hz.2 t ht).1.1.2] : 0 ≤ 1 - (z t).1)
      have hk2 := discreteKLDiv_binaryPrior_nonneg (hz.2 t ht).1.2 hqb
      dsimp only [ω]; nlinarith) hω_lim
  exact hx_lim.prodMk_nhds
    (tendsto_of_discreteKLDiv_binaryPrior_tendsto_zero hqb (fun t ht ↦ (hz.2 t ht).1.2) hkl_lim)

/-! ### 5. Borderline ($a_2 = 2 a_1$), action-reversal symmetric ($2 a_1 < a_2$), and witnesses -/

/-- **Borderline regime ($a_2 = 2 a_1$)**: `(b1 / b2, 1 / 2)` is the unique interior fixed point. -/
theorem interiorFixedPoints_eq_singleton_of_a2_eq_two_a1 {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : a2Param A = 2 * a1Param A) (Ty : ℝ) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | twoByTwoField A B Ty z = (0, 0)} =
      {(b1Param B / b2Param B, 1 / 2)} := by
  have ha1 := (a1Param_neg hAB).ne
  have hq : a1Param A / a2Param A = 1 / 2 := by rw [ha]; field_simp [ha1]
  have hp : (b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B =
      b1Param B / b2Param B := by rw [ha, mul_div_cancel_right₀ _ ha1]; norm_num
  rw [← hp, ← hq]
  exact interiorFixedPoints_eq_singleton_of_mem_Ioo hAB (hp ▸ div_b1Param_b2Param_mem_Ioo hAB)

/-- **Borderline regime ($a_2 = 2 a_1$, global convergence)** for every `0 < Ty`. -/
theorem tendsto_interiorRest_of_a2_eq_two_a1 {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : a2Param A = 2 * a1Param A) {Ty : ℝ} (hTy : 0 < Ty)
    {z : ℝ → ℝ × ℝ} (hz : IsTwoByTwoTrajectory A B Ty z) :
    Tendsto z atTop (𝓝 (b1Param B / b2Param B, 1 / 2)) := by
  have ha1 := (a1Param_neg hAB).ne
  have hq : a1Param A / a2Param A = 1 / 2 := by rw [ha]; field_simp [ha1]
  have hp : (b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B =
      b1Param B / b2Param B := by rw [ha, mul_div_cancel_right₀ _ ha1]; norm_num
  rw [← hp, ← hq]
  exact tendsto_interiorRest_of_mem_Ioo hAB hTy (hp ▸ div_b1Param_b2Param_mem_Ioo hAB) hz

private def flipMat (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![M 1 1, M 1 0], ![M 0 1, M 0 0]]

private lemma flipMat_params (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    a1Param (flipMat A) = a2Param A - a1Param A ∧ a2Param (flipMat A) = a2Param A ∧
      b1Param (flipMat B) = b2Param B - b1Param B ∧ b2Param (flipMat B) = b2Param B :=
  ⟨by simp [flipMat, a1Param_def, a2Param_def]; ring, by simp [flipMat, a2Param_def]; ring,
    by simp [flipMat, b1Param_def, b2Param_def]; ring, by simp [flipMat, b2Param_def]; ring⟩

private lemma critTempUpper_flipMat {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) : critTempUpper (flipMat A) (flipMat B) = critTempLower A B := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := flipMat_params A B
  have hrat : a2Param A / (a2Param A - a1Param A) - 1 = (a2Param A / a1Param A - 1)⁻¹ := by
    field_simp [(a1Param_neg hAB).ne, (sub_neg.mpr (a2Param_lt_a1Param hAB)).ne]; ring
  rw [critTempUpper_def, critTempLower_def, ha1, ha2, hb1, hb2, hrat, Real.log_inv, inv_neg]; ring

private lemma isTwoByTwoTrajectory_flipMat {A B : Matrix (Fin 2) (Fin 2) ℝ} {Ty : ℝ}
    {z : ℝ → ℝ × ℝ} (hz : IsTwoByTwoTrajectory A B Ty z) :
    IsTwoByTwoTrajectory (flipMat A) (flipMat B) Ty (fun t ↦ (1 - (z t).1, 1 - (z t).2)) := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := flipMat_params A B
  have hmem : ∀ w : ℝ × ℝ, w ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 →
      (1 - w.1, 1 - w.2) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := fun w hw ↦
    ⟨⟨by linarith [hw.1.2], by linarith [hw.1.1]⟩, ⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩⟩
  refine ⟨hmem _ hz.1, fun t ht ↦ ⟨hmem _ (hz.2 t ht).1, ?_⟩⟩
  have hzt := (hz.2 t ht).1
  have hlog : Real.log (1 / (1 - (z t).2) - 1) = -Real.log (1 / (z t).2 - 1) := by
    rw [show 1 / (1 - (z t).2) - 1 = (1 / (z t).2 - 1)⁻¹ by
      field_simp [hzt.2.1.ne', (sub_pos.mpr hzt.2.2).ne']; ring, Real.log_inv]
  refine ((hasDerivWithinAt_one_sub (hasDerivWithinAt_fst (hz.2 t ht).2)).prodMk
    (hasDerivWithinAt_one_sub (hasDerivWithinAt_snd (hz.2 t ht).2))).congr_deriv
      (Prod.ext ?_ ?_) <;>
    simp only [twoByTwoField_fst, twoByTwoField_snd, ha1, ha2, hb1, hb2, hlog] <;> ring

private lemma interiorRestFst_mem_Ioo_of_lt_critTempLower {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : 2 * a1Param A < a2Param A) {Ty : ℝ}
    (hTy0 : 0 < Ty) (hTy_lt : Ty < critTempLower A B) :
    (b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B ∈ Ioo (0 : ℝ) 1 := by
  have hlog := log_ratio_neg_of_two_a1_lt_a2 hAB ha
  rw [critTempLower_def, show -b1Param B * (Real.log (a2Param A / a1Param A - 1))⁻¹ =
    b1Param B * (-Real.log (a2Param A / a1Param A - 1))⁻¹ by rw [inv_neg]; ring,
    lt_mul_inv_iff₀ (neg_pos.mpr hlog)] at hTy_lt
  exact ⟨div_pos (by linarith) (b2Param_pos hAB),
    (div_lt_one (b2Param_pos hAB)).mpr (by nlinarith [b1Param_lt_b2Param hAB])⟩

/-- **Remark 2 monotonicity ($2 a_1 < a_2$)**: player `0`'s interior equilibrium coordinate
decreases strictly in `Ty`. -/
theorem strictAnti_interiorRestFst_of_two_a1_lt_a2 {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : 2 * a1Param A < a2Param A) :
    StrictAnti (fun Ty : ℝ ↦
      (b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B) := fun _ _ hst ↦ by
  have hlog := log_ratio_neg_of_two_a1_lt_a2 hAB ha
  exact div_lt_div_of_pos_right (by nlinarith) (b2Param_pos hAB)

/-- **Symmetric regime ($2 a_1 < a_2$, subcritical unique interior resting point)**. -/
theorem interiorFixedPoints_eq_singleton_of_lt_critTempLower {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : 2 * a1Param A < a2Param A) {Ty : ℝ}
    (hTy0 : 0 < Ty) (hTy_lt : Ty < critTempLower A B) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | twoByTwoField A B Ty z = (0, 0)} =
      {((b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B,
        a1Param A / a2Param A)} :=
  interiorFixedPoints_eq_singleton_of_mem_Ioo hAB
    (interiorRestFst_mem_Ioo_of_lt_critTempLower hAB ha hTy0 hTy_lt)

/-- **Symmetric regime ($2 a_1 < a_2$, subcritical global convergence)**. -/
theorem tendsto_interiorRest_of_lt_critTempLower {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : 2 * a1Param A < a2Param A) {Ty : ℝ}
    (hTy0 : 0 < Ty) (hTy_lt : Ty < critTempLower A B)
    {z : ℝ → ℝ × ℝ} (hz : IsTwoByTwoTrajectory A B Ty z) :
    Tendsto z atTop (𝓝 ((b1Param B + Ty * Real.log (a2Param A / a1Param A - 1)) / b2Param B,
      a1Param A / a2Param A)) :=
  tendsto_interiorRest_of_mem_Ioo hAB hTy0
    (interiorRestFst_mem_Ioo_of_lt_critTempLower hAB ha hTy0 hTy_lt) hz

/-- **Symmetric regime ($2 a_1 < a_2$, supercritical no interior fixed point)**. -/
theorem interiorFixedPoints_eq_empty_of_critTempLower_lt {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : 2 * a1Param A < a2Param A) {Ty : ℝ}
    (hTy : critTempLower A B < Ty) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 | twoByTwoField A B Ty z = (0, 0)} = ∅ := by
  ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨hz, hf⟩
  have hz1 := ((twoByTwoField_eq_zero_iff_of_mem_Ioo hAB Ty hz).mp hf).2
  have hlog := log_ratio_neg_of_two_a1_lt_a2 hAB ha
  rw [critTempLower_def, show -b1Param B * (Real.log (a2Param A / a1Param A - 1))⁻¹ =
    b1Param B * (-Real.log (a2Param A / a1Param A - 1))⁻¹ by rw [inv_neg]; ring,
    mul_inv_lt_iff₀ (neg_pos.mpr hlog)] at hTy
  have hneg : z.1 < 0 := by rw [hz1]; exact div_neg_of_neg_of_pos (by linarith) (b2Param_pos hAB)
  linarith [hz.1.1]

/-- Stationary point `(0, (1 + exp(-b1 / Ty))⁻¹)` at `x = 0` when `0 < Ty`. -/
theorem twoByTwoField_zero_lowerBoundary_eq_zero (A B : Matrix (Fin 2) (Fin 2) ℝ) {Ty : ℝ}
    (hTy : 0 < Ty) :
    twoByTwoField A B Ty (0, (1 + Real.exp (-b1Param B / Ty))⁻¹) = (0, 0) := by
  have hinv : 1 / (1 + Real.exp (-b1Param B / Ty))⁻¹ - 1 = Real.exp (-b1Param B / Ty) := by
    rw [one_div, inv_inv]; ring
  ext <;> simp only [twoByTwoField_fst, twoByTwoField_snd, zero_mul, mul_zero, sub_zero]
  rw [hinv, Real.log_exp, mul_div_cancel₀ _ hTy.ne']; ring

/-- **Symmetric regime ($2 a_1 < a_2$, supercritical lower-boundary attraction)**. -/
theorem tendsto_lowerBoundary_of_critTempLower_lt {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (hAB : HasInteriorNash2x2 A B) (ha : 2 * a1Param A < a2Param A) {Ty : ℝ}
    (hTy : critTempLower A B < Ty) {z : ℝ → ℝ × ℝ} (hz : IsTwoByTwoTrajectory A B Ty z) :
    Tendsto z atTop (𝓝 (0, (1 + Real.exp (-b1Param B / Ty))⁻¹)) := by
  obtain ⟨ha1, ha2, hb1, hb2⟩ := flipMat_params A B
  have hAB' : HasInteriorNash2x2 (flipMat A) (flipMat B) := ⟨hAB.2.1, hAB.1, hAB.2.2.2, hAB.2.2.1⟩
  have hlim := tendsto_upperBoundary_of_critTempUpper_lt hAB' (by linarith)
    ((critTempUpper_flipMat hAB).trans_lt hTy) (isTwoByTwoTrajectory_flipMat hz)
  have hcont : Continuous (fun w : ℝ × ℝ ↦ (1 - w.1, 1 - w.2)) :=
    (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  have hcomp := (hcont.continuousAt.tendsto.comp hlim).congr fun t ↦
    Prod.ext (by dsimp; ring) (by dsimp; ring)
  have hval : (1 - (1 : ℝ),
      1 - (1 + Real.exp ((b2Param (flipMat B) - b1Param (flipMat B)) / Ty))⁻¹) =
      (0, (1 + Real.exp (-b1Param B / Ty))⁻¹) := by
    rw [hb1, hb2, show b2Param B - (b2Param B - b1Param B) = b1Param B by ring, neg_div,
      Real.exp_neg]
    refine Prod.ext (by ring) ?_
    have hexp := (Real.exp_pos (b1Param B / Ty)).ne'
    have h1e : 1 + Real.exp (b1Param B / Ty) ≠ 0 := by positivity
    have h1ei : 1 + (Real.exp (b1Param B / Ty))⁻¹ ≠ 0 := by positivity
    field_simp [hexp, h1e, h1ei]; ring
  rwa [hval] at hcomp

/-- Non-vacuity of all three interior-Nash parameter regimes ($a_2 < 2 a_1$, $a_2 = 2 a_1$, and
$2 a_1 < a_2$) via explicit Asymmetric and Symmetric Matching Pennies payoff matrices. -/
theorem exists_twoByTwo_regimes_nonvacuous :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, HasInteriorNash2x2 A B ∧ a2Param A < 2 * a1Param A) ∧
      (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, HasInteriorNash2x2 A B ∧ a2Param A = 2 * a1Param A) ∧
      (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, HasInteriorNash2x2 A B ∧ 2 * a1Param A < a2Param A) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  refine ⟨⟨Matrix.of ![![2, 0], ![0, 1]], B, ?_⟩, ⟨Matrix.of ![![1, 0], ![0, 1]], B, ?_⟩,
    ⟨Matrix.of ![![1, 0], ![0, 2]], B, ?_⟩⟩ <;>
    simp [HasInteriorNash2x2, a1Param_def, a2Param_def, B] <;> norm_num

end Papers.arxiv_2106_12928

module

/- Source paper attribution (adapted work):
   Adapted from: Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and Guodong Shi,
   "Social Shaping of Competitive Equilibriums for Resilient Multi-Agent Systems",
   arXiv:2103.12911 (v1), https://arxiv.org/abs/2103.12911.
   Copyright (c) 2021 Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and
   Guodong Shi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2103_12911.DynamicEquilibrium
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Positivity

/-!
# Dynamic Equilibrium Counterexamples and Linear-Quadratic Benchmark

This module formalizes the boundary-assumption counterexamples for Section 4 (Assumption 2) and the
concrete three-agent linear-quadratic benchmark from Section 5 (Example 4) of Yijun Chen, Razibul
Islam, Elizabeth Ratnam, Ian R. Petersen, and Guodong Shi, *Social Shaping of Competitive
Equilibriums for Resilient Multi-Agent Systems* (`arXiv:2103.12911v1`), under standard Lean axioms.

## Main declarations

- **Statement-discrepancy counterexamples**:
  `Papers.arxiv_2103_12911.not_exists_dynamicCompetitiveEquilibrium_zero_initial_supply`,
  `Papers.arxiv_2103_12911.not_exists_dynamicCompetitiveEquilibrium_shifted_cost`.
- **Concrete three-agent linear-quadratic benchmark**:
  `Papers.arxiv_2103_12911.example4InitState`,
  `Papers.arxiv_2103_12911.example4Supply`,
  `Papers.arxiv_2103_12911.example4StateMatrix`,
  `Papers.arxiv_2103_12911.example4InputMatrix`,
  `Papers.arxiv_2103_12911.example4StateQuadMatrix`,
  `Papers.arxiv_2103_12911.example4ControlQuadMatrix`,
  `Papers.arxiv_2103_12911.example4StateLinearVec`,
  `Papers.arxiv_2103_12911.example4ControlLinearVec`,
  `Papers.arxiv_2103_12911.example4CostMatrix`,
  `Papers.arxiv_2103_12911.example4StageUtility`,
  `Papers.arxiv_2103_12911.example4TerminalUtility`,
  `Papers.arxiv_2103_12911.example4ResourceCost`,
  `Papers.arxiv_2103_12911.concaveOn_example4TerminalUtility`,
  `Papers.arxiv_2103_12911.concaveOn_example4StageUtility`,
  `Papers.arxiv_2103_12911.nonneg_example4ResourceCost`,
  `Papers.arxiv_2103_12911.convexOn_example4ResourceCost`,
  `Papers.arxiv_2103_12911.sublevel_example4ResourceCost`,
  `Papers.arxiv_2103_12911.sum_example4Supply_pos`,
  `Papers.arxiv_2103_12911.exists_example4_dynamicCompetitiveEquilibrium`.

## Source correspondence

Coverage of Section 4 Assumption 2 boundary counterexamples (`line 482`) and Section 5 Example 4
(``, `lines 650–751`) in `Resilient_Networks.tex` (`arXiv:2103.12911v1`):
- Boundary counterexamples for Assumption 2(iii)–(iv):
  `Papers.arxiv_2103_12911.not_exists_dynamicCompetitiveEquilibrium_zero_initial_supply`,
  `Papers.arxiv_2103_12911.not_exists_dynamicCompetitiveEquilibrium_shifted_cost`.
- Section 5, Example 4 (``, `lines 650–751`):
  `Papers.arxiv_2103_12911.example4StateMatrix`,
  `Papers.arxiv_2103_12911.example4InputMatrix`,
  `Papers.arxiv_2103_12911.example4InitState`,
  `Papers.arxiv_2103_12911.example4StageUtility`,
  `Papers.arxiv_2103_12911.example4TerminalUtility`,
  `Papers.arxiv_2103_12911.example4ResourceCost`,
  `Papers.arxiv_2103_12911.example4Supply`,
  `Papers.arxiv_2103_12911.exists_example4_dynamicCompetitiveEquilibrium`.

## Formalization Notes

Two minor boundary-indexing and nonemptiness statement discrepancies in Assumption 2 (`line 482`)
are documented here with self-contained counterexamples:
1. Assumption 2(iv) writes $\sum_{i=1}^n a_i(t) > 0$ for $t = 1, \dots, T - 1$, omitting step
   $t = 0$ even though controls and trades begin at $t = 0$ (`lines 430, 453, 470`). Requiring
   $\sum_{i=1}^n a_i(t) > 0$ for all $t \in \{0, \dots, T - 1\}$ restores Slater's condition at
   $t = 0$; see
   `Papers.arxiv_2103_12911.not_exists_dynamicCompetitiveEquilibrium_zero_initial_supply`.
2. Assumption 2(iii) requires $\{z \in \mathbb{R}^m \mid h_i(z) < b\}$ to be bounded and open for
   $b > 0$ without explicitly stating that it is nonempty (e.g., $h_i(0) = 0$). Because $\emptyset$
   is bounded and open in $\mathbb{R}^m$, shifted costs such as $h_i(z) = \|z\|^2 + 10$ satisfy the
   literal wording while violating Slater's condition; requiring nonemptiness of
   $\{z \mid h_i(z) < b\}$ for all $b > 0$ resolves this; see
   `Papers.arxiv_2103_12911.not_exists_dynamicCompetitiveEquilibrium_shifted_cost`.
-/

public section

namespace Papers.arxiv_2103_12911

open scoped Matrix

/-! ### Statement-discrepancy counterexamples for boundary indexing and sublevel nonemptiness -/

section Counterexamples

private lemma sq_combo_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (u v : ℝ) :
    (α * u + β * v) ^ 2 ≤ α * u ^ 2 + β * v ^ 2 := by
  have hdiff : α * u ^ 2 + β * v ^ 2 - (α * u + β * v) ^ 2 = α * β * (u - v) ^ 2 := by
    calc α * u ^ 2 + β * v ^ 2 - (α * u + β * v) ^ 2
        = (α + β) * (α * u ^ 2 + β * v ^ 2) - (α * u + β * v) ^ 2 := by rw [hαβ, one_mul]
      _ = α * β * (u - v) ^ 2 := by ring
  have hnn : 0 ≤ α * β * (u - v) ^ 2 := by positivity
  linarith

private lemma convexOn_sq_coord : ConvexOn ℝ Set.univ (fun z : Fin 1 → ℝ ↦ (z 0) ^ 2) :=
  ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ by
    simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using sq_combo_le hα hβ hαβ (x 0) (y 0)⟩

private lemma isBounded_sq_lt {b c : ℝ} (hc : 0 ≤ c) :
    Bornology.IsBounded {z : Fin 1 → ℝ | (z 0) ^ 2 + c < b} := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max b 1, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j; fin_cases j
  rw [Real.norm_eq_abs]
  by_contra! hgt
  have h1 : 1 < |z 0| := lt_of_le_of_lt (le_max_right b 1) hgt
  have hb' : b < |z 0| := lt_of_le_of_lt (le_max_left b 1) hgt
  have hzlt : (z 0) ^ 2 + c < b := hz
  have hlt_sq : |z 0| < |z 0| ^ 2 := by
    rw [sq]; exact lt_mul_of_one_lt_left (lt_trans zero_lt_one h1) h1
  rw [sq_abs] at hlt_sq
  linarith

/-- Two-agent, two-step counterexample showing that requiring $\sum_{i \in V} a_i(t) > 0$ only for
$t \in \{1, \dots, T - 1\}$ (omitting $t = 0$) does not suffice for the existence of a supporting
competitive equilibrium price vector: even with concave utilities and non-negative convex cost
$h_i(z) = z_0^2$ having nonempty bounded open strict sublevel sets for all $b > 0$, when
$a_i(0) = 0$ and $a_i(1) = 1$, $(U^\star, E^\star)$ is a dynamic social welfare equilibrium that
cannot be supported by any finite price vector $\lambda \in \mathbb{R}^2$. -/
theorem not_exists_dynamicCompetitiveEquilibrium_zero_initial_supply :
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := 0
    let y₀ : Fin 2 → Fin 1 → ℝ := 0
    let f : Fin 2 → (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ := fun i p ↦ if i = 0 then p.2 0 else 0
    let Φ : Fin 2 → (Fin 1 → ℝ) → ℝ := 0
    let h : Fin 2 → (Fin 1 → ℝ) → ℝ := fun _ z ↦ (z 0) ^ 2
    let a : Fin 2 → Fin 2 → ℝ := fun _ t ↦ if t = 0 then 0 else 1
    let Ustar : Fin 2 → Fin 2 → Fin 1 → ℝ :=
      fun i t _ ↦ if i = 0 ∧ t = 1 then Real.sqrt 2 else 0
    let Estar : Fin 2 → Fin 2 → ℝ := fun i t ↦ if t = 0 then 0 else if i = 0 then -1 else 1
    (∀ i, ConcaveOn ℝ Set.univ (Φ i)) ∧
    (∀ i, ConcaveOn ℝ Set.univ (f i)) ∧
    (∀ i z, 0 ≤ h i z) ∧
    (∀ i, ConvexOn ℝ Set.univ (h i)) ∧
    (∀ i, ∀ b : ℝ, 0 < b →
      {z : Fin 1 → ℝ | h i z < b}.Nonempty ∧
      Bornology.IsBounded {z : Fin 1 → ℝ | h i z < b} ∧
      IsOpen {z : Fin 1 → ℝ | h i z < b}) ∧
    (∀ t : Fin 2, 1 ≤ t.val → 0 < ∑ i : Fin 2, a i t) ∧
    IsDynamicSocialWelfareEquilibrium A B y₀ f Φ h a Ustar Estar ∧
    ¬ ∃ lam : Fin 2 → ℝ, IsDynamicCompetitiveEquilibrium A B y₀ f Φ h a lam Ustar Estar := by
  intro A B y₀ f Φ h a Ustar Estar
  refine ⟨fun _ ↦ concaveOn_const 0 convex_univ, ?_, fun _ z ↦ sq_nonneg (z 0),
    fun _ ↦ convexOn_sq_coord, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨convex_univ, fun x _ y _ α β _ _ _ ↦ by simp [f]⟩
    · exact concaveOn_const 0 convex_univ
  · intro _ b hb
    refine ⟨⟨0, by simpa [h] using hb⟩, ?_, isOpen_sublevel_of_convexOn convexOn_sq_coord b⟩
    simpa [h] using isBounded_sq_lt (b := b) (c := 0) le_rfl
  · intro t ht; fin_cases t
    · simp at ht
    · norm_num [a, Fin.sum_univ_two]
  · rw [isDynamicSocialWelfareEquilibrium_iff]
    refine ⟨fun i t ↦ ?_,
      fun t ↦ by fin_cases t <;> norm_num [Estar, Fin.sum_univ_two], ?_⟩
    · fin_cases i <;> fin_cases t <;> simp only [Estar, a, h, Ustar] <;> norm_num
    intro U' E' hfeas' hbal'
    have hb0 : E' 0 0 + E' 1 0 = 0 := by simpa [Fin.sum_univ_two] using hbal' 0
    have hb1 : E' 0 1 + E' 1 1 = 0 := by simpa [Fin.sum_univ_two] using hbal' 1
    have hf00 : E' 0 0 ≤ -(U' 0 0 0) ^ 2 := by simpa [a, h] using hfeas' 0 0
    have hf10 : E' 1 0 ≤ -(U' 1 0 0) ^ 2 := by simpa [a, h] using hfeas' 1 0
    have hf01 : E' 0 1 ≤ 1 - (U' 0 1 0) ^ 2 := by simpa [a, h] using hfeas' 0 1
    have hf11 : E' 1 1 ≤ 1 - (U' 1 1 0) ^ 2 := by simpa [a, h] using hfeas' 1 1
    have hu00 : U' 0 0 0 = 0 := by nlinarith [sq_nonneg (U' 0 0 0), sq_nonneg (U' 1 0 0)]
    have hu01_sq : (U' 0 1 0) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (U' 1 1 0)]
    have hu01 : U' 0 1 0 ≤ Real.sqrt 2 := by
      by_contra! hgt
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    simp only [Fin.sum_univ_two, dynamicAgentUtility_apply, Φ, Pi.zero_apply, add_zero, f,
      ↓reduceIte, one_ne_zero, Ustar, zero_ne_one, and_false, and_self]
    linarith
  · rintro ⟨lam, hce⟩
    have hlam0 : 0 ≤ lam 0 := nonneg_price_of_dynamicCompetitiveEquilibrium hce 0
    rw [isDynamicCompetitiveEquilibrium_iff] at hce
    let δ : ℝ := 1 / (2 * (lam 0 + 1))
    have hδ_pos : 0 < δ := div_pos zero_lt_one (by linarith)
    let u0 : Fin 2 → Fin 1 → ℝ := fun t _ ↦ if t = 0 then δ else Real.sqrt 2
    let e0 : Fin 2 → ℝ := fun t ↦ if t = 0 then -δ ^ 2 else -1
    have hfeas0 : ∀ t : Fin 2, e0 t ≤ a 0 t - h 0 (u0 t) := fun t ↦ by
      fin_cases t
      · simp [e0, a, h, u0]
      · simp only [e0, a, h, u0, Fin.mk_one, one_ne_zero, ↓reduceIte]; norm_num
    have hopt := (hce.1 0).2 u0 e0 hfeas0
    simp only [dynamicAgentPayoff_apply, Fin.sum_univ_two, f, ↓reduceIte, Φ, Pi.zero_apply,
      add_zero, u0, zero_ne_one, one_ne_zero, e0, Ustar, and_false, and_self, Estar,
      mul_zero] at hopt
    have hlamδ : lam 0 * δ ≤ 1 / 2 := calc
      lam 0 * δ ≤ (lam 0 + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      _ = 1 / 2 := by dsimp [δ]; field_simp [show lam 0 + 1 ≠ 0 by linarith]
    nlinarith

/-- Two-agent, single-step counterexample showing that if $\{z \in \mathbb{R}^m \mid h_i(z) < b\}$
is only required to be bounded and open for $b > 0$ without requiring nonemptiness, shifted positive
costs such as $h_i(z) = z_0^2 + 10$ satisfy all assumptions (since $\emptyset$ is bounded and open
for $0 < b \le 10$ and $\sum_{i \in V} a_i(0) = 20 > 0$), yet the dynamic social welfare equilibrium
$(U^\star, E^\star) = (0, 0)$ admits no supporting competitive equilibrium price. -/
theorem not_exists_dynamicCompetitiveEquilibrium_shifted_cost :
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := 0
    let y₀ : Fin 2 → Fin 1 → ℝ := 0
    let f : Fin 2 → (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ := fun i p ↦ if i = 0 then p.2 0 else 0
    let Φ : Fin 2 → (Fin 1 → ℝ) → ℝ := 0
    let h : Fin 2 → (Fin 1 → ℝ) → ℝ := fun _ z ↦ (z 0) ^ 2 + 10
    let a : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 10
    (∀ i, ConcaveOn ℝ Set.univ (Φ i)) ∧
    (∀ i, ConcaveOn ℝ Set.univ (f i)) ∧
    (∀ i z, 0 ≤ h i z) ∧
    (∀ i, ConvexOn ℝ Set.univ (h i)) ∧
    (∀ i, ∀ b : ℝ, 0 < b →
      Bornology.IsBounded {z : Fin 1 → ℝ | h i z < b} ∧
      IsOpen {z : Fin 1 → ℝ | h i z < b}) ∧
    (∀ t : Fin 1, 0 < ∑ i : Fin 2, a i t) ∧
    IsDynamicSocialWelfareEquilibrium A B y₀ f Φ h a 0 0 ∧
    ¬ ∃ lam : Fin 1 → ℝ, IsDynamicCompetitiveEquilibrium A B y₀ f Φ h a lam 0 0 := by
  intro A B y₀ f Φ h a
  have hconv : ConvexOn ℝ Set.univ (fun z : Fin 1 → ℝ ↦ (z 0) ^ 2 + 10) :=
    convexOn_sq_coord.add (convexOn_const 10 convex_univ)
  refine ⟨fun _ ↦ concaveOn_const 0 convex_univ, ?_, fun _ z ↦ by dsimp [h]; positivity,
    fun _ ↦ hconv,
    fun _ b _ ↦ ⟨isBounded_sq_lt (b := b) (c := 10) (by norm_num),
      isOpen_sublevel_of_convexOn hconv b⟩,
    fun t ↦ by fin_cases t; norm_num [a, Fin.sum_univ_two], ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨convex_univ, fun x _ y _ α β _ _ _ ↦ by simp [f]⟩
    · exact concaveOn_const 0 convex_univ
  · rw [isDynamicSocialWelfareEquilibrium_iff]
    refine ⟨fun i t ↦ by fin_cases i <;> fin_cases t <;> norm_num [a, h],
      fun t ↦ by fin_cases t; norm_num, ?_⟩
    intro U' E' hfeas' hbal'
    have hb0 : E' 0 0 + E' 1 0 = 0 := by simpa [Fin.sum_univ_two] using hbal' 0
    have hf0 : E' 0 0 ≤ -(U' 0 0 0) ^ 2 := by have := hfeas' 0 0; dsimp [a, h] at this; linarith
    have hf1 : E' 1 0 ≤ -(U' 1 0 0) ^ 2 := by have := hfeas' 1 0; dsimp [a, h] at this; linarith
    have hu0 : U' 0 0 0 = 0 := by nlinarith [sq_nonneg (U' 0 0 0), sq_nonneg (U' 1 0 0)]
    simp [dynamicAgentUtility_apply, Φ, f, hu0]
  · rintro ⟨lam, hce⟩
    have hlam0 : 0 ≤ lam 0 := nonneg_price_of_dynamicCompetitiveEquilibrium hce 0
    rw [isDynamicCompetitiveEquilibrium_iff] at hce
    let δ : ℝ := 1 / (2 * (lam 0 + 1))
    have hδ_pos : 0 < δ := div_pos zero_lt_one (by linarith)
    let u0 : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ δ
    let e0 : Fin 1 → ℝ := fun _ ↦ -δ ^ 2
    have hfeas0 : ∀ t : Fin 1, e0 t ≤ a 0 t - h 0 (u0 t) := fun t ↦ by
      fin_cases t; dsimp [e0, a, h, u0]; linarith
    have hopt := (hce.1 0).2 u0 e0 hfeas0
    simp only [dynamicAgentPayoff_apply, Fin.sum_univ_one, f, ↓reduceIte, Φ, Pi.zero_apply,
      add_zero, u0, e0, mul_zero] at hopt
    have hlamδ : lam 0 * δ ≤ 1 / 2 := calc
      lam 0 * δ ≤ (lam 0 + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      _ = 1 / 2 := by dsimp [δ]; field_simp [show lam 0 + 1 ≠ 0 by linarith]
    nlinarith

end Counterexamples

/-! ### Three-agent linear-quadratic dynamic benchmark (Section 5, Example 4) -/

section Example4

private lemma diagonal_quadForm_eq {m : ℕ} (d z : Fin m → ℝ) :
    z ⬝ᵥ (Matrix.diagonal d *ᵥ z) = ∑ j : Fin m, d j * (z j) ^ 2 := by
  simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]

private lemma nonneg_diagonal_quadForm {m : ℕ} {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j)
    (z : Fin m → ℝ) :
    0 ≤ z ⬝ᵥ (Matrix.diagonal d *ᵥ z) := by
  rw [diagonal_quadForm_eq]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j) (sq_nonneg (z j))

private lemma convexOn_diagonal_quadForm {m : ℕ} {d : Fin m → ℝ} (hd : ∀ j, 0 ≤ d j) :
    ConvexOn ℝ Set.univ (fun z : Fin m → ℝ ↦ z ⬝ᵥ (Matrix.diagonal d *ᵥ z)) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp_rw [diagonal_quadForm_eq]
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hle := mul_le_mul_of_nonneg_left (sq_combo_le hα hβ hαβ (x j) (y j)) (hd j)
  linarith

private lemma concaveOn_diagonal_quadLinear {m : ℕ} {d : Fin m → ℝ} (w : Fin m → ℝ)
    (hd : ∀ j, d j ≤ 0) :
    ConcaveOn ℝ Set.univ (fun y : Fin m → ℝ ↦ y ⬝ᵥ (Matrix.diagonal d *ᵥ y) + w ⬝ᵥ y) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  simp_rw [diagonal_quadForm_eq]
  simp only [dotProduct, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hlin : α * (∑ j : Fin m, w j * x j) + β * (∑ j : Fin m, w j * y j) =
      ∑ j : Fin m, w j * (α * x j + β * y j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad : α * (∑ j : Fin m, d j * (x j) ^ 2) + β * (∑ j : Fin m, d j * (y j) ^ 2) ≤
      ∑ j : Fin m, d j * (α * x j + β * y j) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle := mul_le_mul_of_nonpos_left (sq_combo_le hα hβ hαβ (x j) (y j)) (hd j)
    linarith
  linarith

private lemma sublevel_diagonal_quadForm {d : Fin 2 → ℝ} (hd : ∀ j, 0 < d j)
    {b : ℝ} (hb : 0 < b) :
    {z : Fin 2 → ℝ | z ⬝ᵥ (Matrix.diagonal d *ᵥ z) < b}.Nonempty ∧
      Bornology.IsBounded {z : Fin 2 → ℝ | z ⬝ᵥ (Matrix.diagonal d *ᵥ z) < b} ∧
      IsOpen {z : Fin 2 → ℝ | z ⬝ᵥ (Matrix.diagonal d *ᵥ z) < b} := by
  refine ⟨⟨0, by simpa [diagonal_quadForm_eq] using hb⟩, ?_,
    isOpen_sublevel_of_convexOn (convexOn_diagonal_quadForm fun j ↦ (hd j).le) b⟩
  rw [Metric.isBounded_iff_subset_closedBall 0]
  let R : ℝ := max (max (b / d 0) (b / d 1)) 1
  refine ⟨R, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_right _ 1))]
  have hz' : d 0 * (z 0) ^ 2 + d 1 * (z 1) ^ 2 < b := by
    simpa [diagonal_quadForm_eq, Fin.sum_univ_two] using hz
  intro j; fin_cases j
  · dsimp only
    rw [Real.norm_eq_abs]; by_contra! hgt
    have hR1 : 1 < |z 0| := lt_of_le_of_lt (le_max_right _ 1) hgt
    have hb0 : b < d 0 * |z 0| := (div_lt_iff₀' (hd 0)).mp
      (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ 1)) hgt)
    have hlt_sq : d 0 * |z 0| < d 0 * (z 0) ^ 2 := by
      rw [← sq_abs, sq]
      exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left (lt_trans zero_lt_one hR1) hR1) (hd 0)
    have hnn1 : 0 ≤ d 1 * (z 1) ^ 2 := mul_nonneg (hd 1).le (sq_nonneg (z 1))
    linarith
  · dsimp only
    rw [Real.norm_eq_abs]; by_contra! hgt
    have hR1 : 1 < |z 1| := lt_of_le_of_lt (le_max_right _ 1) hgt
    have hb1 : b < d 1 * |z 1| := (div_lt_iff₀' (hd 1)).mp
      (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ 1)) hgt)
    have hlt_sq : d 1 * |z 1| < d 1 * (z 1) ^ 2 := by
      rw [← sq_abs, sq]
      exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left (lt_trans zero_lt_one hR1) hR1) (hd 1)
    have hnn0 : 0 ≤ d 0 * (z 0) ^ 2 := mul_nonneg (hd 0).le (sq_nonneg (z 0))
    linarith

/-- Initial states $y_1(0) = (1, 4)$, $y_2(0) = (2, 5)$, $y_3(0) = (3, 3)$ for the three-agent
linear-quadratic benchmark. -/
def example4InitState : Fin 3 → Fin 2 → ℝ
  | 0 => ![1, 4] | 1 => ![2, 5] | 2 => ![3, 3]

theorem example4InitState_def (i : Fin 3) :
    example4InitState i = match i with | 0 => ![1, 4] | 1 => ![2, 5] | 2 => ![3, 3] := by rfl

/-- Local per-step resource endowments $a_1(t) = 50$, $a_2(t) = 50$, $a_3(t) = 30$ over horizon
$T = 30$ for the three-agent linear-quadratic benchmark. -/
def example4Supply : Fin 3 → Fin 30 → ℝ
  | 0 => fun _ ↦ 50 | 1 => fun _ ↦ 50 | 2 => fun _ ↦ 30

theorem example4Supply_def (i : Fin 3) :
    example4Supply i = match i with | 0 => fun _ ↦ 50 | 1 => fun _ ↦ 50 | 2 => fun _ ↦ 30 := by rfl

/-- State transition matrices $A_1 = \mathrm{diag}(-3/5, -7/10)$,
$A_2 = \mathrm{diag}(-1/2, -1/5)$, and $A_3 = \mathrm{diag}(-2/5, -4/5)$ for the three-agent
linear-quadratic benchmark. -/
noncomputable def example4StateMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.diagonal ![-3 / 5, -7 / 10]
  | 1 => Matrix.diagonal ![-1 / 2, -1 / 5]
  | 2 => Matrix.diagonal ![-2 / 5, -4 / 5]

theorem example4StateMatrix_def (i : Fin 3) :
    example4StateMatrix i = match i with
      | 0 => Matrix.diagonal ![-3 / 5, -7 / 10]
      | 1 => Matrix.diagonal ![-1 / 2, -1 / 5]
      | 2 => Matrix.diagonal ![-2 / 5, -4 / 5] := by rfl

/-- Control input matrices $B_1 = \mathrm{diag}(2, 7)$, $B_2 = \mathrm{diag}(4, 6)$, and
$B_3 = \mathrm{diag}(9, 3)$ for the three-agent linear-quadratic benchmark. -/
def example4InputMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.diagonal ![2, 7]
  | 1 => Matrix.diagonal ![4, 6]
  | 2 => Matrix.diagonal ![9, 3]

theorem example4InputMatrix_def (i : Fin 3) :
    example4InputMatrix i = match i with
      | 0 => Matrix.diagonal ![2, 7]
      | 1 => Matrix.diagonal ![4, 6]
      | 2 => Matrix.diagonal ![9, 3] := by rfl

/-- Negative-definite quadratic state weight matrices $R_1 = \mathrm{diag}(-5, -8)$,
$R_2 = \mathrm{diag}(-3, -7)$, and $R_3 = \mathrm{diag}(-2, -1)$ for the three-agent
linear-quadratic benchmark. -/
def example4StateQuadMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.diagonal ![-5, -8]
  | 1 => Matrix.diagonal ![-3, -7]
  | 2 => Matrix.diagonal ![-2, -1]

theorem example4StateQuadMatrix_def (i : Fin 3) :
    example4StateQuadMatrix i = match i with
      | 0 => Matrix.diagonal ![-5, -8]
      | 1 => Matrix.diagonal ![-3, -7]
      | 2 => Matrix.diagonal ![-2, -1] := by rfl

/-- Negative-definite quadratic control weight matrices $Q_1 = \mathrm{diag}(-5, -4)$,
$Q_2 = \mathrm{diag}(-1, -6)$, and $Q_3 = \mathrm{diag}(-3, -2)$ for the three-agent
linear-quadratic benchmark. -/
def example4ControlQuadMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.diagonal ![-5, -4]
  | 1 => Matrix.diagonal ![-1, -6]
  | 2 => Matrix.diagonal ![-3, -2]

theorem example4ControlQuadMatrix_def (i : Fin 3) :
    example4ControlQuadMatrix i = match i with
      | 0 => Matrix.diagonal ![-5, -4]
      | 1 => Matrix.diagonal ![-1, -6]
      | 2 => Matrix.diagonal ![-3, -2] := by rfl

/-- Linear state utility vectors $W_1 = (200, 300)$, $W_2 = (200, 400)$, and $W_3 = (450, 300)$
for the three-agent linear-quadratic benchmark. -/
def example4StateLinearVec : Fin 3 → Fin 2 → ℝ
  | 0 => ![200, 300] | 1 => ![200, 400] | 2 => ![450, 300]

theorem example4StateLinearVec_def (i : Fin 3) :
    example4StateLinearVec i = match i with
      | 0 => ![200, 300] | 1 => ![200, 400] | 2 => ![450, 300] := by rfl

/-- Linear control utility vectors $K_1 = (50, 60)$, $K_2 = (50, 20)$, and $K_3 = (80, 20)$ for
the three-agent linear-quadratic benchmark. -/
def example4ControlLinearVec : Fin 3 → Fin 2 → ℝ
  | 0 => ![50, 60] | 1 => ![50, 20] | 2 => ![80, 20]

theorem example4ControlLinearVec_def (i : Fin 3) :
    example4ControlLinearVec i = match i with
      | 0 => ![50, 60] | 1 => ![50, 20] | 2 => ![80, 20] := by rfl

/-- Positive-definite resource cost matrices $H_1 = \mathrm{diag}(5, 8)$,
$H_2 = \mathrm{diag}(3, 7)$, and $H_3 = \mathrm{diag}(2, 1)$ for the three-agent linear-quadratic
benchmark. -/
def example4CostMatrix : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.diagonal ![5, 8]
  | 1 => Matrix.diagonal ![3, 7]
  | 2 => Matrix.diagonal ![2, 1]

theorem example4CostMatrix_def (i : Fin 3) :
    example4CostMatrix i = match i with
      | 0 => Matrix.diagonal ![5, 8]
      | 1 => Matrix.diagonal ![3, 7]
      | 2 => Matrix.diagonal ![2, 1] := by rfl

/-- Quadratic-linear stage utility
$f_i(y, u) = y^\top R_i y + W_i y + u^\top Q_i u + K_i u$ for agent $i \in \mathrm{Fin}\, 3$. -/
def example4StageUtility (i : Fin 3) (yu : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  yu.1 ⬝ᵥ (example4StateQuadMatrix i *ᵥ yu.1) + example4StateLinearVec i ⬝ᵥ yu.1 +
    yu.2 ⬝ᵥ (example4ControlQuadMatrix i *ᵥ yu.2) + example4ControlLinearVec i ⬝ᵥ yu.2

theorem example4StageUtility_def (i : Fin 3) :
    example4StageUtility i = fun yu ↦
      yu.1 ⬝ᵥ (example4StateQuadMatrix i *ᵥ yu.1) + example4StateLinearVec i ⬝ᵥ yu.1 +
        yu.2 ⬝ᵥ (example4ControlQuadMatrix i *ᵥ yu.2) + example4ControlLinearVec i ⬝ᵥ yu.2 := by rfl

@[simp, grind =]
lemma example4StageUtility_apply (i : Fin 3) (yu : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    example4StageUtility i yu =
      yu.1 ⬝ᵥ (example4StateQuadMatrix i *ᵥ yu.1) + example4StateLinearVec i ⬝ᵥ yu.1 +
        yu.2 ⬝ᵥ (example4ControlQuadMatrix i *ᵥ yu.2) + example4ControlLinearVec i ⬝ᵥ yu.2 := by rfl

/-- Quadratic-linear terminal utility $\Phi_i(y) = y^\top R_i y + W_i y$ for agent
$i \in \mathrm{Fin}\, 3$. -/
def example4TerminalUtility (i : Fin 3) (y : Fin 2 → ℝ) : ℝ :=
  y ⬝ᵥ (example4StateQuadMatrix i *ᵥ y) + example4StateLinearVec i ⬝ᵥ y

theorem example4TerminalUtility_def (i : Fin 3) :
    example4TerminalUtility i = fun y ↦
      y ⬝ᵥ (example4StateQuadMatrix i *ᵥ y) + example4StateLinearVec i ⬝ᵥ y := by rfl

@[simp, grind =]
lemma example4TerminalUtility_apply (i : Fin 3) (y : Fin 2 → ℝ) :
    example4TerminalUtility i y =
      y ⬝ᵥ (example4StateQuadMatrix i *ᵥ y) + example4StateLinearVec i ⬝ᵥ y := by rfl

/-- Quadratic control resource cost $h_i(u) = u^\top H_i u$ for agent $i \in \mathrm{Fin}\, 3$. -/
def example4ResourceCost (i : Fin 3) (u : Fin 2 → ℝ) : ℝ :=
  u ⬝ᵥ (example4CostMatrix i *ᵥ u)

theorem example4ResourceCost_def (i : Fin 3) :
    example4ResourceCost i = fun u ↦ u ⬝ᵥ (example4CostMatrix i *ᵥ u) := by rfl

@[simp, grind =]
lemma example4ResourceCost_apply (i : Fin 3) (u : Fin 2 → ℝ) :
    example4ResourceCost i u = u ⬝ᵥ (example4CostMatrix i *ᵥ u) := by rfl

/-- Each terminal utility $\Phi_i$ in the three-agent linear-quadratic benchmark is concave on
$\mathbb{R}^2$. -/
theorem concaveOn_example4TerminalUtility (i : Fin 3) :
    ConcaveOn ℝ Set.univ (example4TerminalUtility i) := by
  rw [example4TerminalUtility_def]
  fin_cases i <;> exact concaveOn_diagonal_quadLinear _ fun j ↦ by fin_cases j <;> norm_num

/-- Each stage utility $f_i$ in the three-agent linear-quadratic benchmark is concave on
$\mathbb{R}^2 \times \mathbb{R}^2$. -/
theorem concaveOn_example4StageUtility (i : Fin 3) :
    ConcaveOn ℝ Set.univ (example4StageUtility i) := by
  have hy : ConcaveOn ℝ Set.univ
      (fun yu : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ example4TerminalUtility i yu.1) :=
    (concaveOn_example4TerminalUtility i).comp_linearMap
      (LinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  have hu_base : ConcaveOn ℝ Set.univ (fun u : Fin 2 → ℝ ↦
      u ⬝ᵥ (example4ControlQuadMatrix i *ᵥ u) + example4ControlLinearVec i ⬝ᵥ u) := by
    fin_cases i <;> exact concaveOn_diagonal_quadLinear _ fun j ↦ by fin_cases j <;> norm_num
  have hu := hu_base.comp_linearMap (LinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  convert hy.add hu using 1
  ext yu; simp [example4StageUtility_apply, example4TerminalUtility_apply, add_assoc]

/-- Each resource cost $h_i(u) = u^\top H_i u$ in the three-agent linear-quadratic benchmark is
non-negative on $\mathbb{R}^2$. -/
theorem nonneg_example4ResourceCost (i : Fin 3) (z : Fin 2 → ℝ) :
    0 ≤ example4ResourceCost i z := by
  rw [example4ResourceCost_apply]
  fin_cases i <;> exact nonneg_diagonal_quadForm (fun j ↦ by fin_cases j <;> norm_num) z

/-- Each resource cost $h_i(u) = u^\top H_i u$ in the three-agent linear-quadratic benchmark is
convex on $\mathbb{R}^2$. -/
theorem convexOn_example4ResourceCost (i : Fin 3) :
    ConvexOn ℝ Set.univ (example4ResourceCost i) := by
  rw [example4ResourceCost_def]
  fin_cases i <;> exact convexOn_diagonal_quadForm fun j ↦ by fin_cases j <;> norm_num

/-- For every agent $i \in \mathrm{Fin}\, 3$ and threshold $b > 0$, the strict sublevel set
$\{z \in \mathbb{R}^2 \mid h_i(z) < b\}$ in the three-agent linear-quadratic benchmark is nonempty,
bounded, and open. -/
theorem sublevel_example4ResourceCost (i : Fin 3) {b : ℝ} (hb : 0 < b) :
    {z : Fin 2 → ℝ | example4ResourceCost i z < b}.Nonempty ∧
      Bornology.IsBounded {z : Fin 2 → ℝ | example4ResourceCost i z < b} ∧
      IsOpen {z : Fin 2 → ℝ | example4ResourceCost i z < b} := by
  fin_cases i <;> exact sublevel_diagonal_quadForm (fun j ↦ by fin_cases j <;> norm_num) hb

/-- Aggregate supply $\sum_{i=1}^3 a_i(t) = 130 > 0$ is strictly positive at every time step
$t \in \mathrm{Fin}\, 30$ in the three-agent linear-quadratic benchmark. -/
theorem sum_example4Supply_pos (t : Fin 30) :
    0 < ∑ i : Fin 3, example4Supply i t := by
  norm_num [Fin.sum_univ_three, example4Supply]

/-- The three-agent, two-dimensional, $T = 30$ linear-quadratic benchmark admits a dynamic social
welfare equilibrium $(U^\star, E^\star)$ and a non-negative price trajectory
$\lambda^\ast : \mathrm{Fin}\, 30 \to \mathbb{R}$ forming a coinciding dynamic competitive
equilibrium $(\lambda^\ast, U^\star, E^\star)$. -/
theorem exists_example4_dynamicCompetitiveEquilibrium :
    ∃ (lam : Fin 30 → ℝ) (U : Fin 3 → Fin 30 → Fin 2 → ℝ) (E : Fin 3 → Fin 30 → ℝ),
      IsDynamicCompetitiveEquilibrium example4StateMatrix example4InputMatrix example4InitState
        example4StageUtility example4TerminalUtility example4ResourceCost example4Supply
        lam U E ∧
      IsDynamicSocialWelfareEquilibrium example4StateMatrix example4InputMatrix example4InitState
        example4StageUtility example4TerminalUtility example4ResourceCost example4Supply
        U E ∧
      (∀ t : Fin 30, 0 ≤ lam t) := by
  obtain ⟨lam, U, E, hce, hswe⟩ := exists_dynamicCompetitiveEquilibrium
    concaveOn_example4TerminalUtility
    concaveOn_example4StageUtility
    nonneg_example4ResourceCost
    convexOn_example4ResourceCost
    (fun i _ hb ↦ (sublevel_example4ResourceCost i hb).1)
    (fun i _ hb ↦ (sublevel_example4ResourceCost i hb).2.1)
    sum_example4Supply_pos
  exact ⟨lam, U, E, hce, hswe, nonneg_price_of_dynamicCompetitiveEquilibrium hce⟩

end Example4

end Papers.arxiv_2103_12911

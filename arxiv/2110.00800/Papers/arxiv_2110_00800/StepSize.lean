module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Hoi-To Wai, "State Dependent
   Performative Prediction with Stochastic Approximation", arXiv:2110.00800,
   https://arxiv.org/abs/2110.00800. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Convergence Constants, Admissible Step-Size Schedules, and Auxiliary Product Bounds

Convergence constants, step-size admissibility conditions, schedule
existence theorems (constant and diminishing $O(1 / k)$ harmonic schedules), exponential transient
contraction bounds, and Lemma 4 for Qiang Li and Hoi-To Wai,
*"State Dependent Performative Prediction with Stochastic Approximation"* (`arXiv:2110.00800v1`).

All declarations rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_00800.effMu`, `Papers.arxiv_2110_00800.prodFactor`,
  `Papers.arxiv_2110_00800.prodFactor_le_exp_neg_sum`.
- `Papers.arxiv_2110_00800.varsigma`, `Papers.arxiv_2110_00800.constC1`,
  `Papers.arxiv_2110_00800.constC2`, `Papers.arxiv_2110_00800.constC3`,
  `Papers.arxiv_2110_00800.paperBarDelta`, `Papers.arxiv_2110_00800.barDelta`,
  `Papers.arxiv_2110_00800.fluctuationConst`.
- `Papers.arxiv_2110_00800.IsAdmissibleStepSize`,
  `Papers.arxiv_2110_00800.isAdmissibleStepSize_iff_le_min`,
  `Papers.arxiv_2110_00800.exists_const_isAdmissibleStepSize`,
  `Papers.arxiv_2110_00800.isAdmissibleStepSize_const`,
  `Papers.arxiv_2110_00800.isAdmissibleStepSize_harmonic`,
  `Papers.arxiv_2110_00800.exists_harmonic_isAdmissibleStepSize`.
- `Papers.arxiv_2110_00800.sum_sq_mul_prodFactor_le` (Lemma 4),
  `Papers.arxiv_2110_00800.prodFactor_mul_first_le`.

## Source correspondence

- `main.tex`:
  - Lines 426–454: `IsAdmissibleStepSize`, `varsigma`,
    `exists_const_isAdmissibleStepSize`, `isAdmissibleStepSize_harmonic`,
    `exists_harmonic_isAdmissibleStepSize`, `prodFactor_le_exp_neg_sum`.
  - Lines 497, 532–535, 560–566: `effMu`, `prodFactor`, `constC1`, `constC2`, `constC3`,
    `paperBarDelta`, `barDelta`, `fluctuationConst`.
  - Lines 1189–1208: `sum_sq_mul_prodFactor_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00800

open Finset
open scoped BigOperators

/-! ### 1. Contraction products and exponential transient bounds -/

/-- Effective strong-monotonicity margin `μ̃ = μ - L * ε` (`main.tex:497`). -/
def effMu (μ L ε : ℝ) : ℝ := μ - L * ε

/-- Unapplied definitional unfolding of `effMu`. -/
theorem effMu_def (μ L ε : ℝ) : effMu μ L ε = μ - L * ε := by rfl

@[simp, grind =]
theorem effMu_apply (μ L ε : ℝ) : effMu μ L ε = μ - L * ε := by rfl

/-- Contraction product `G_{m:n} = ∏ i ∈ Finset.Icc m n, (1 - γ i * a)` (`main.tex:497`, `1159`),
evaluating to `1` when `n < m` and `1 - γ m * a` when `n = m`. -/
def prodFactor (γ : ℕ → ℝ) (a : ℝ) (m n : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc m n, (1 - γ i * a)

/-- Unapplied definitional unfolding of `prodFactor`. -/
theorem prodFactor_def (γ : ℕ → ℝ) (a : ℝ) (m n : ℕ) :
    prodFactor γ a m n = ∏ i ∈ Finset.Icc m n, (1 - γ i * a) := by rfl

/-- Applied definitional unfolding of `prodFactor`. -/
theorem prodFactor_apply (γ : ℕ → ℝ) (a : ℝ) (m n : ℕ) :
    prodFactor γ a m n = ∏ i ∈ Finset.Icc m n, (1 - γ i * a) := by rfl

/-- When `n < m`, `prodFactor γ a m n = 1`. -/
@[simp]
theorem prodFactor_of_lt (γ : ℕ → ℝ) (a : ℝ) {m n : ℕ} (h : n < m) :
    prodFactor γ a m n = 1 := by
  rw [prodFactor_apply, Finset.Icc_eq_empty_of_lt h, Finset.prod_empty]

/-- Diagonal evaluation `prodFactor γ a m m = 1 - γ m * a`. -/
@[simp]
theorem prodFactor_self (γ : ℕ → ℝ) (a : ℝ) (m : ℕ) :
    prodFactor γ a m m = 1 - γ m * a := by
  rw [prodFactor_apply, Finset.Icc_self, Finset.prod_singleton]

/-- Right-endpoint step recursion
`prodFactor γ a m (n + 1) = (1 - γ (n + 1) * a) * prodFactor γ a m n` whenever `m ≤ n + 1`. -/
theorem prodFactor_succ_right (γ : ℕ → ℝ) (a : ℝ) {m n : ℕ} (h : m ≤ n + 1) :
    prodFactor γ a m (n + 1) = (1 - γ (n + 1) * a) * prodFactor γ a m n := by
  rw [prodFactor_apply, prodFactor_apply]
  have hIcc : Finset.Icc m (n + 1) = insert (n + 1) (Finset.Icc m n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc m n := by simp
  rw [hIcc, Finset.prod_insert hnot]

/-- Left-endpoint step recursion
`prodFactor γ a m n = (1 - γ m * a) * prodFactor γ a (m + 1) n` whenever `m ≤ n`. -/
theorem prodFactor_succ_left (γ : ℕ → ℝ) (a : ℝ) {m n : ℕ} (h : m ≤ n) :
    prodFactor γ a m n = (1 - γ m * a) * prodFactor γ a (m + 1) n := by
  rw [prodFactor_apply, prodFactor_apply]
  have hIcc : Finset.Icc m n = insert m (Finset.Icc (m + 1) n) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : m ∉ Finset.Icc (m + 1) n := by simp
  rw [hIcc, Finset.prod_insert hnot]

/-- Nonnegativity of `prodFactor γ a m n` whenever `γ i * a ≤ 1` on `Icc m n`. -/
theorem prodFactor_nonneg {γ : ℕ → ℝ} {a : ℝ} {m n : ℕ}
    (hle : ∀ i ∈ Finset.Icc m n, γ i * a ≤ 1) :
    0 ≤ prodFactor γ a m n := by
  rw [prodFactor_apply]
  exact Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hle i hi)

/-- Upper bound `prodFactor γ a m n ≤ 1` whenever `0 ≤ γ i * a ≤ 1` on `Icc m n`. -/
theorem prodFactor_le_one {γ : ℕ → ℝ} {a : ℝ} {m n : ℕ}
    (h0 : ∀ i ∈ Finset.Icc m n, 0 ≤ γ i * a)
    (hle : ∀ i ∈ Finset.Icc m n, γ i * a ≤ 1) :
    prodFactor γ a m n ≤ 1 := by
  rw [prodFactor_apply]
  calc
    ∏ i ∈ Finset.Icc m n, (1 - γ i * a) ≤ ∏ _i ∈ Finset.Icc m n, (1 : ℝ) := by
      gcongr with i hi
      · intro j hj
        exact sub_nonneg.mpr (hle j hj)
      · exact sub_le_self 1 (h0 i hi)
    _ = 1 := Finset.prod_const_one

/-- **Sub-exponential transient bound** (`main.tex:452`): whenever `γ i * a ≤ 1` on `Icc m n`,
`prodFactor γ a m n ≤ Real.exp (-a * ∑ i ∈ Finset.Icc m n, γ i)`. -/
theorem prodFactor_le_exp_neg_sum {γ : ℕ → ℝ} {a : ℝ} {m n : ℕ}
    (hle : ∀ i ∈ Finset.Icc m n, γ i * a ≤ 1) :
    prodFactor γ a m n ≤ Real.exp (-a * ∑ i ∈ Finset.Icc m n, γ i) := by
  rw [prodFactor_apply]
  calc
    ∏ i ∈ Finset.Icc m n, (1 - γ i * a)
        ≤ ∏ i ∈ Finset.Icc m n, Real.exp (-(γ i * a)) := by
          gcongr with i hi
          · intro j hj
            exact sub_nonneg.mpr (hle j hj)
          · linarith [Real.add_one_le_exp (-(γ i * a))]
    _ = Real.exp (∑ i ∈ Finset.Icc m n, -(γ i * a)) := (Real.exp_sum _ _).symm
    _ = Real.exp (-a * ∑ i ∈ Finset.Icc m n, γ i) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

/-! ### 2. Convergence constants -/

/-- Step-size ratio factor `ς = 1 + γ₁ * μ̃ / 4` (`main.tex:446`). -/
def varsigma (γ₁ μ_t : ℝ) : ℝ := 1 + γ₁ * μ_t / 4

theorem varsigma_def (γ₁ μ_t : ℝ) : varsigma γ₁ μ_t = 1 + γ₁ * μ_t / 4 := by rfl

@[simp, grind =]
theorem varsigma_apply (γ₁ μ_t : ℝ) : varsigma γ₁ μ_t = 1 + γ₁ * μ_t / 4 := by rfl

/-- When `0 ≤ γ₁` and `0 ≤ μ_t`, `1 ≤ varsigma γ₁ μ_t`. -/
theorem one_le_varsigma {γ₁ μ_t : ℝ} (hγ : 0 ≤ γ₁) (hμ : 0 ≤ μ_t) :
    1 ≤ varsigma γ₁ μ_t := by
  rw [varsigma_apply]
  have : 0 ≤ γ₁ * μ_t / 4 := by positivity
  linarith

/-- Constant `𝒞₁ := ς * L_PH * L_bar + 4 * ς * L_bar * L_hat + (1 + μ̃) * ς * L_hat`
(`\label{eq:cone_ctwo_main}`, `main.tex:533`). -/
def constC1 (ς L_PH L_bar L_hat μ_t : ℝ) : ℝ :=
  ς * L_PH * L_bar + 4 * ς * L_bar * L_hat + (1 + μ_t) * ς * L_hat

theorem constC1_def (ς L_PH L_bar L_hat μ_t : ℝ) :
    constC1 ς L_PH L_bar L_hat μ_t =
      ς * L_PH * L_bar + 4 * ς * L_bar * L_hat + (1 + μ_t) * ς * L_hat := by rfl

@[simp, grind =]
theorem constC1_apply (ς L_PH L_bar L_hat μ_t : ℝ) :
    constC1 ς L_PH L_bar L_hat μ_t =
      ς * L_PH * L_bar + 4 * ς * L_bar * L_hat + (1 + μ_t) * ς * L_hat := by rfl

/-- Constant `𝒞₂ := 2 * ς * L_PH * L_bar` (`\label{eq:cone_ctwo_main}`, `main.tex:533`). -/
def constC2 (ς L_PH L_bar : ℝ) : ℝ := 2 * ς * L_PH * L_bar

theorem constC2_def (ς L_PH L_bar : ℝ) :
    constC2 ς L_PH L_bar = 2 * ς * L_PH * L_bar := by rfl

@[simp, grind =]
theorem constC2_apply (ς L_PH L_bar : ℝ) :
    constC2 ς L_PH L_bar = 2 * ς * L_PH * L_bar := by rfl

/-- Constant `𝒞₃ := 𝒞₁ + 2 * (1 + μ̃) * ς * L_hat` (`\label{eq:cone_ctwo_main}`, `main.tex:534`). -/
def constC3 (ς L_PH L_bar L_hat μ_t : ℝ) : ℝ :=
  constC1 ς L_PH L_bar L_hat μ_t + 2 * (1 + μ_t) * ς * L_hat

theorem constC3_def (ς L_PH L_bar L_hat μ_t : ℝ) :
    constC3 ς L_PH L_bar L_hat μ_t =
      constC1 ς L_PH L_bar L_hat μ_t + 2 * (1 + μ_t) * ς * L_hat := by rfl

@[simp, grind =]
theorem constC3_apply (ς L_PH L_bar L_hat μ_t : ℝ) :
    constC3 ς L_PH L_bar L_hat μ_t =
      constC1 ς L_PH L_bar L_hat μ_t + 2 * (1 + μ_t) * ς * L_hat := by rfl

/-- Verbatim uniform-bound expression `\overline{Δ}` printed in `\label{eq:olDelta}`
(`main.tex:561`), retained for exact counterexample comparison in `ErrataCounterexamples.lean`. -/
def paperBarDelta (Δ₀ ς L_hat σ C₁ μ_t : ℝ) : ℝ :=
  3 * Δ₀ + (ς / (9 * L_hat ^ 2)) * (2 * (2 * σ ^ 2 + C₁) + μ_t * L_hat)

theorem paperBarDelta_def (Δ₀ ς L_hat σ C₁ μ_t : ℝ) :
    paperBarDelta Δ₀ ς L_hat σ C₁ μ_t =
      3 * Δ₀ + (ς / (9 * L_hat ^ 2)) * (2 * (2 * σ ^ 2 + C₁) + μ_t * L_hat) := by rfl

@[simp, grind =]
theorem paperBarDelta_apply (Δ₀ ς L_hat σ C₁ μ_t : ℝ) :
    paperBarDelta Δ₀ ς L_hat σ C₁ μ_t =
      3 * Δ₀ + (ς / (9 * L_hat ^ 2)) * (2 * (2 * σ ^ 2 + C₁) + μ_t * L_hat) := by rfl

/-- Repaired closed-form uniform iterate MSE bound `Δ̄` for Lemma 3(i):
`6 * Δ₀ + (14 * ς / (3 * L_hat)) * ((2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat)`. -/
def barDelta (Δ₀ ς L_hat σ C₁ μ_t : ℝ) : ℝ :=
  6 * Δ₀ + (14 * ς / (3 * L_hat)) * ((2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat)

theorem barDelta_def (Δ₀ ς L_hat σ C₁ μ_t : ℝ) :
    barDelta Δ₀ ς L_hat σ C₁ μ_t =
      6 * Δ₀ + (14 * ς / (3 * L_hat)) * ((2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat) := by rfl

@[simp, grind =]
theorem barDelta_apply (Δ₀ ς L_hat σ C₁ μ_t : ℝ) :
    barDelta Δ₀ ς L_hat σ C₁ μ_t =
      6 * Δ₀ + (14 * ς / (3 * L_hat)) * ((2 / μ_t) * (2 * σ ^ 2 + C₁) + L_hat) := by rfl

/-- Fluctuation constant `\mathds{C}` from `main.tex:441-442` and `\label{eq:bdDelta}`
(`main.tex:565`): `3 * L_hat * olΔ + (4 * ς / μ_t) * (2 * (2 * σ ^ 2 + C₁) + μ_t * L_hat +
(C₃ + 3 * μ_t * L_hat) * olΔ)`. -/
def fluctuationConst (ς L_hat σ C₁ C₃ μ_t olΔ : ℝ) : ℝ :=
  3 * L_hat * olΔ + (4 * ς / μ_t) *
    (2 * (2 * σ ^ 2 + C₁) + μ_t * L_hat + (C₃ + 3 * μ_t * L_hat) * olΔ)

theorem fluctuationConst_def (ς L_hat σ C₁ C₃ μ_t olΔ : ℝ) :
    fluctuationConst ς L_hat σ C₁ C₃ μ_t olΔ =
      3 * L_hat * olΔ + (4 * ς / μ_t) *
        (2 * (2 * σ ^ 2 + C₁) + μ_t * L_hat + (C₃ + 3 * μ_t * L_hat) * olΔ) := by rfl

@[simp, grind =]
theorem fluctuationConst_apply (ς L_hat σ C₁ C₃ μ_t olΔ : ℝ) :
    fluctuationConst ς L_hat σ C₁ C₃ μ_t olΔ =
      3 * L_hat * olΔ + (4 * ς / μ_t) *
        (2 * (2 * σ ^ 2 + C₁) + μ_t * L_hat + (C₃ + 3 * μ_t * L_hat) * olΔ) := by rfl

/-! ### 3. Step-size admissibility and schedule existence -/

/-- **Step-size admissibility conditions** (`\label{eq:stepsize_cond}`, `main.tex:427-431`):
positive non-increasing step sizes `(γ_k)_{k ≥ 0}` satisfying for every `k ≥ 1`:
1. `γ_{k-1} / γ_k ≤ 1 + γ_k * μ̃ / 4`,
2. `2 * L ^ 2 * γ_k ≤ μ̃` (i.e. `γ_k ≤ μ̃ / (2 L²)` with `L = 0` guarded),
3. `2 * C₂ * γ_k ≤ μ̃` (i.e. `γ_k ≤ μ̃ / (2 C₂)` with `C₂ = 0` guarded),
4. `(C₃ + 3 * L_hat * μ̃) * γ_k ≤ min (μ̃ / 3) (3 * L_hat)`,
5. `γ_k ≤ 1 / (6 * L_hat)`. -/
structure IsAdmissibleStepSize (μ_t L C₂ C₃ L_hat : ℝ) (γ : ℕ → ℝ) : Prop where
  /-- Positivity of step sizes `0 < γ k` for all `k ≥ 0`. -/
  pos : ∀ k : ℕ, 0 < γ k
  /-- Non-increasing schedule `γ k ≤ γ (k - 1)` (`Antitone γ`). -/
  antitone : Antitone γ
  /-- Slow-decay ratio condition `γ (k - 1) / γ k ≤ 1 + γ k * μ_t / 4` for `k ≥ 1`. -/
  ratio_le : ∀ k : ℕ, 1 ≤ k → γ (k - 1) / γ k ≤ 1 + γ k * μ_t / 4
  /-- Smoothness contraction cap `2 * L ^ 2 * γ k ≤ μ_t` (`γ_k ≤ μ̃ / (2 L²)`). -/
  le_smooth : ∀ k : ℕ, 1 ≤ k → 2 * L ^ 2 * γ k ≤ μ_t
  /-- Poisson-Lipschitz cap `2 * C₂ * γ k ≤ μ_t` (`γ_k ≤ μ̃ / (2 C₂)`). -/
  le_c2 : ∀ k : ℕ, 1 ≤ k → 2 * C₂ * γ k ≤ μ_t
  /-- Coupled lag cap `(C₃ + 3 * L_hat * μ_t) * γ k ≤ min (μ_t / 3) (3 * L_hat)`. -/
  le_c3 : ∀ k : ℕ, 1 ≤ k → (C₃ + 3 * L_hat * μ_t) * γ k ≤ min (μ_t / 3) (3 * L_hat)
  /-- Mixing cap `γ k ≤ 1 / (6 * L_hat)`. -/
  le_six_lhat : ∀ k : ℕ, 1 ≤ k → γ k ≤ 1 / (6 * L_hat)

/-- Under `IsAdmissibleStepSize` with `0 < L_hat` and `0 ≤ C₃`, every `γ k` (`k ≥ 1`)
satisfies `γ k * μ_t ≤ 1`. -/
theorem IsAdmissibleStepSize.mul_effMu_le_one {μ_t L C₂ C₃ L_hat : ℝ} {γ : ℕ → ℝ}
    (hγ : IsAdmissibleStepSize μ_t L C₂ C₃ L_hat γ) (hLh : 0 < L_hat)
    (hC3 : 0 ≤ C₃) {k : ℕ} (hk : 1 ≤ k) :
    γ k * μ_t ≤ 1 := by
  have h1 := (hγ.le_c3 k hk).trans (min_le_right _ _)
  have h2 : 3 * L_hat * (γ k * μ_t) ≤ (C₃ + 3 * L_hat * μ_t) * γ k := by
    nlinarith [hγ.pos k]
  have h3 : 3 * L_hat * (γ k * μ_t) ≤ 3 * L_hat := h2.trans h1
  nlinarith

/-- Under `IsAdmissibleStepSize` with `0 ≤ μ_t`, consecutive step sizes satisfy
`γ (k - 1) ≤ varsigma (γ 1) μ_t * γ k` for all `k ≥ 1`. -/
theorem IsAdmissibleStepSize.prev_le_varsigma_mul {μ_t L C₂ C₃ L_hat : ℝ} {γ : ℕ → ℝ}
    (hγ : IsAdmissibleStepSize μ_t L C₂ C₃ L_hat γ) (hμ : 0 ≤ μ_t) {k : ℕ} (hk : 1 ≤ k) :
    γ (k - 1) ≤ varsigma (γ 1) μ_t * γ k := by
  have hgk_pos := hγ.pos k
  have hrat := hγ.ratio_le k hk
  have hmul : γ (k - 1) ≤ (1 + γ k * μ_t / 4) * γ k := (div_le_iff₀ hgk_pos).mp hrat
  have hmono : γ k ≤ γ 1 := hγ.antitone hk
  have hv : 1 + γ k * μ_t / 4 ≤ varsigma (γ 1) μ_t := by
    rw [varsigma_apply]
    nlinarith
  exact hmul.trans (mul_le_mul_of_nonneg_right hv hgk_pos.le)

/-- Exact equivalence between `IsAdmissibleStepSize` and the minimum-of-four bound in
`\label{eq:stepsize_cond}` (`main.tex:430`) when `0 < L`, `0 < C₂`, `0 < L_hat`, and
`0 < C₃ + 3 * L_hat * μ_t`. -/
theorem isAdmissibleStepSize_iff_le_min {μ_t L C₂ C₃ L_hat : ℝ} {γ : ℕ → ℝ}
    (hL : 0 < L) (hC2 : 0 < C₂) (hC3 : 0 < C₃ + 3 * L_hat * μ_t) :
    IsAdmissibleStepSize μ_t L C₂ C₃ L_hat γ ↔
      (∀ k, 0 < γ k) ∧ Antitone γ ∧
        (∀ k, 1 ≤ k → γ (k - 1) / γ k ≤ 1 + γ k * μ_t / 4) ∧
        ∀ k, 1 ≤ k →
          γ k ≤ min (min (μ_t / (2 * L ^ 2)) (μ_t / (2 * C₂)))
            (min (min (μ_t / 3) (3 * L_hat) / (C₃ + 3 * L_hat * μ_t)) (1 / (6 * L_hat))) := by
  have h2L2 : 0 < 2 * L ^ 2 := by positivity
  have h2C2 : 0 < 2 * C₂ := by positivity
  constructor
  · intro h
    refine ⟨h.pos, h.antitone, h.ratio_le, fun k hk ↦ ?_⟩
    refine le_min (le_min ?_ ?_) (le_min ?_ (h.le_six_lhat k hk))
    · rw [le_div_iff₀ h2L2, mul_comm]
      exact h.le_smooth k hk
    · rw [le_div_iff₀ h2C2, mul_comm]
      exact h.le_c2 k hk
    · rw [le_div_iff₀ hC3, mul_comm]
      exact h.le_c3 k hk
  · rintro ⟨hpos, hanti, hrat, hmin⟩
    refine ⟨hpos, hanti, hrat, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have := ((hmin k hk).trans (min_le_left _ _)).trans (min_le_left _ _)
      linarith [(le_div_iff₀ h2L2).mp this]
    · have := ((hmin k hk).trans (min_le_left _ _)).trans (min_le_right _ _)
      linarith [(le_div_iff₀ h2C2).mp this]
    · have := ((hmin k hk).trans (min_le_right _ _)).trans (min_le_left _ _)
      linarith [(le_div_iff₀ hC3).mp this]
    · exact ((hmin k hk).trans (min_le_right _ _)).trans (min_le_right _ _)

/-- Any fixed constant `γ₀ > 0` satisfying the four step-size upper bounds gives an admissible
constant schedule `fun _ ↦ γ₀`. -/
theorem isAdmissibleStepSize_const {μ_t L C₂ C₃ L_hat γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) (hμ : 0 ≤ μ_t)
    (h1 : 2 * L ^ 2 * γ₀ ≤ μ_t) (h2 : 2 * C₂ * γ₀ ≤ μ_t)
    (h3 : (C₃ + 3 * L_hat * μ_t) * γ₀ ≤ min (μ_t / 3) (3 * L_hat))
    (h4 : γ₀ ≤ 1 / (6 * L_hat)) :
    IsAdmissibleStepSize μ_t L C₂ C₃ L_hat (fun _ ↦ γ₀) := by
  refine ⟨fun _ ↦ hγ₀, antitone_const, fun _ _ ↦ ?_, fun _ _ ↦ h1, fun _ _ ↦ h2,
    fun _ _ ↦ h3, fun _ _ ↦ h4⟩
  rw [div_self hγ₀.ne']
  have : 0 ≤ γ₀ * μ_t / 4 := by positivity
  linarith

/-- **Constant step-size schedule admissibility** (`main.tex:449`): for any problem parameters with
`0 < μ_t`, `0 ≤ L_PH`, `0 ≤ L_bar`, and `0 < L_hat`, there exists a positive constant step size
`γ₀ > 0` such that `fun _ ↦ γ₀` satisfies `IsAdmissibleStepSize`. -/
theorem exists_const_isAdmissibleStepSize {μ_t L L_PH L_bar L_hat : ℝ}
    (hμ : 0 < μ_t) (hL_PH : 0 ≤ L_PH) (hLb : 0 ≤ L_bar) (hLh : 0 < L_hat) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧
      let ς := varsigma γ₀ μ_t
      IsAdmissibleStepSize μ_t L (constC2 ς L_PH L_bar)
        (constC3 ς L_PH L_bar L_hat μ_t) L_hat (fun _ ↦ γ₀) := by
  let ς₂ : ℝ := 1 + μ_t / (24 * L_hat)
  have hς₂_pos : 0 < ς₂ := by positivity
  let C₂_hi : ℝ := constC2 ς₂ L_PH L_bar
  let C₃_hi : ℝ := constC3 ς₂ L_PH L_bar L_hat μ_t
  have hC₂_nn : 0 ≤ C₂_hi := by dsimp [C₂_hi, constC2]; positivity
  have hC₃_nn : 0 ≤ C₃_hi := by dsimp [C₃_hi, constC3, constC1]; positivity
  let γ₀ : ℝ := min (min (μ_t / (2 * L ^ 2 + 1)) (μ_t / (2 * C₂_hi + 1)))
    (min (min (μ_t / 3) (3 * L_hat) / (C₃_hi + 3 * L_hat * μ_t)) (1 / (6 * L_hat)))
  have hdenom3 : 0 < C₃_hi + 3 * L_hat * μ_t := by positivity
  have hγ₀_pos : 0 < γ₀ := by
    refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> positivity
  have hγ₀_six : γ₀ ≤ 1 / (6 * L_hat) := (min_le_right _ _).trans (min_le_right _ _)
  have hς_le : varsigma γ₀ μ_t ≤ ς₂ := by
    rw [varsigma_apply]
    dsimp only [ς₂]
    have hmul : γ₀ * μ_t ≤ (1 / (6 * L_hat)) * μ_t :=
      mul_le_mul_of_nonneg_right hγ₀_six hμ.le
    have hring : (1 / (6 * L_hat)) * μ_t / 4 = μ_t / (24 * L_hat) := by ring
    linarith
  have hC2_le : constC2 (varsigma γ₀ μ_t) L_PH L_bar ≤ C₂_hi := by
    dsimp only [C₂_hi, constC2]
    gcongr
  have hC3_le : constC3 (varsigma γ₀ μ_t) L_PH L_bar L_hat μ_t ≤ C₃_hi := by
    dsimp only [C₃_hi, constC3, constC1]
    gcongr
  refine ⟨γ₀, hγ₀_pos, isAdmissibleStepSize_const hγ₀_pos hμ.le ?_ ?_ ?_ hγ₀_six⟩
  · have hb : γ₀ ≤ μ_t / (2 * L ^ 2 + 1) := (min_le_left _ _).trans (min_le_left _ _)
    have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L ^ 2 + 1)).mp hb
    nlinarith
  · have hb : γ₀ ≤ μ_t / (2 * C₂_hi + 1) := (min_le_left _ _).trans (min_le_right _ _)
    have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂_hi + 1)).mp hb
    nlinarith
  · have hb : γ₀ ≤ min (μ_t / 3) (3 * L_hat) / (C₃_hi + 3 * L_hat * μ_t) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hm := (le_div_iff₀ hdenom3).mp hb
    nlinarith

/-- **Diminishing harmonic step-size schedule admissibility** (`γ_k = a₀ / (a₁ + k) = O(1 / k)`,
`main.tex:449, 453`): whenever `a₀ ≥ 8 / μ_t`, `a₁ ≥ 1`, and the initial step `a₀ / (a₁ + 1)`
satisfies the four upper bounds of `\label{eq:stepsize_cond}`, the diminishing schedule
`fun k ↦ a₀ / (a₁ + k)` satisfies `IsAdmissibleStepSize`. -/
theorem isAdmissibleStepSize_harmonic {μ_t L C₂ C₃ L_hat a₀ a₁ : ℝ}
    (hμ : 0 < μ_t) (ha₀ : 8 / μ_t ≤ a₀) (ha₁ : 1 ≤ a₁) (hC₂ : 0 ≤ C₂)
    (hC3_nn : 0 ≤ C₃ + 3 * L_hat * μ_t)
    (h1 : 2 * L ^ 2 * (a₀ / (a₁ + 1)) ≤ μ_t)
    (h2 : 2 * C₂ * (a₀ / (a₁ + 1)) ≤ μ_t)
    (h3 : (C₃ + 3 * L_hat * μ_t) * (a₀ / (a₁ + 1)) ≤ min (μ_t / 3) (3 * L_hat))
    (h4 : a₀ / (a₁ + 1) ≤ 1 / (6 * L_hat)) :
    IsAdmissibleStepSize μ_t L C₂ C₃ L_hat (fun k : ℕ ↦ a₀ / (a₁ + (k : ℝ))) := by
  have ha₀_pos : 0 < a₀ := lt_of_lt_of_le (by positivity) ha₀
  have hden_pos : ∀ k : ℕ, 0 < a₁ + (k : ℝ) := fun k ↦ by positivity
  have hpos : ∀ k : ℕ, 0 < a₀ / (a₁ + (k : ℝ)) := fun k ↦ div_pos ha₀_pos (hden_pos k)
  have hanti : Antitone (fun k : ℕ ↦ a₀ / (a₁ + (k : ℝ))) := by
    intro m n hmn
    exact div_le_div_of_nonneg_left ha₀_pos.le (hden_pos m) (by gcongr)
  have hle_one : ∀ k : ℕ, 1 ≤ k → a₀ / (a₁ + (k : ℝ)) ≤ a₀ / (a₁ + 1) := by
    intro k hk
    simpa using hanti hk
  refine ⟨hpos, hanti, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_,
    fun k hk ↦ (hle_one k hk).trans h4⟩
  · have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk
    have hden_prev : 0 < a₁ + ((k - 1 : ℕ) : ℝ) := hden_pos (k - 1)
    have hden_curr : 0 < a₁ + (k : ℝ) := hden_pos k
    have hprev_pos : 0 < a₁ + (k : ℝ) - 1 := by linarith [hden_prev, hk_sub]
    have hrat_eq :
        (a₀ / (a₁ + ((k - 1 : ℕ) : ℝ))) / (a₀ / (a₁ + (k : ℝ))) =
          1 + 1 / (a₁ + (k : ℝ) - 1) := by
      rw [hk_sub]
      have hne_prev : a₁ + ((k : ℝ) - 1) ≠ 0 := by rw [← hk_sub]; exact hden_prev.ne'
      field_simp [ha₀_pos.ne', hden_curr.ne', hne_prev, hprev_pos.ne']
      ring
    rw [hrat_eq]
    have hmu_a0 : 8 ≤ a₀ * μ_t := (div_le_iff₀ hμ).mp ha₀
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hbound : 1 / (a₁ + (k : ℝ) - 1) ≤ (a₀ / (a₁ + (k : ℝ))) * μ_t / 4 := by
      have hrhs_eq : (a₀ / (a₁ + (k : ℝ))) * μ_t / 4 = (a₀ * μ_t) / (4 * (a₁ + (k : ℝ))) := by
        field_simp [hden_curr.ne']
      rw [hrhs_eq, div_le_div_iff₀ hprev_pos (by positivity : 0 < 4 * (a₁ + (k : ℝ)))]
      nlinarith
    linarith
  · exact (mul_le_mul_of_nonneg_left (hle_one k hk) (by positivity)).trans h1
  · exact (mul_le_mul_of_nonneg_left (hle_one k hk) (by positivity)).trans h2
  · exact (mul_le_mul_of_nonneg_left (hle_one k hk) hC3_nn).trans h3

/-- **Unconditional existence of diminishing `O(1 / k)` harmonic schedules** (`main.tex:449, 453`):
for any problem parameters with `0 < μ_t`, `0 ≤ L_PH`, `0 ≤ L_bar`, and `0 < L_hat`, there exist
`a₀ ≥ 8 / μ_t` and `a₁ ≥ 1` such that `fun k ↦ a₀ / (a₁ + k)` satisfies `IsAdmissibleStepSize`. -/
theorem exists_harmonic_isAdmissibleStepSize {μ_t L L_PH L_bar L_hat : ℝ}
    (hμ : 0 < μ_t) (hL_PH : 0 ≤ L_PH) (hLb : 0 ≤ L_bar) (hLh : 0 < L_hat) :
    ∃ a₀ a₁ : ℝ, 8 / μ_t ≤ a₀ ∧ 1 ≤ a₁ ∧
      let γ := fun k : ℕ ↦ a₀ / (a₁ + (k : ℝ))
      let ς := varsigma (γ 1) μ_t
      IsAdmissibleStepSize μ_t L (constC2 ς L_PH L_bar)
        (constC3 ς L_PH L_bar L_hat μ_t) L_hat γ := by
  let ς₂ : ℝ := 1 + μ_t / (24 * L_hat)
  have hς₂_pos : 0 < ς₂ := by positivity
  let C₂_hi : ℝ := constC2 ς₂ L_PH L_bar
  let C₃_hi : ℝ := constC3 ς₂ L_PH L_bar L_hat μ_t
  have hC₂_nn : 0 ≤ C₂_hi := by dsimp [C₂_hi, constC2]; positivity
  have hC₃_nn : 0 ≤ C₃_hi := by dsimp [C₃_hi, constC3, constC1]; positivity
  have hdenom3 : 0 < C₃_hi + 3 * L_hat * μ_t := by positivity
  let γ_cap : ℝ := min (min (μ_t / (2 * L ^ 2 + 1)) (μ_t / (2 * C₂_hi + 1)))
    (min (min (μ_t / 3) (3 * L_hat) / (C₃_hi + 3 * L_hat * μ_t)) (1 / (6 * L_hat)))
  have hcap_pos : 0 < γ_cap := by
    refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> positivity
  let a₀ : ℝ := 8 / μ_t
  have ha₀_pos : 0 < a₀ := by positivity
  let a₁ : ℝ := max 1 (a₀ / γ_cap)
  have ha₁_ge : 1 ≤ a₁ := le_max_left _ _
  have ha₁_cap : a₀ / γ_cap ≤ a₁ := le_max_right _ _
  have hstep1_le : a₀ / (a₁ + 1) ≤ γ_cap := by
    have hden : 0 < a₁ + 1 := by linarith
    rw [div_le_iff₀ hden]
    have hmul : a₀ ≤ γ_cap * a₁ := by
      have h := (div_le_iff₀ hcap_pos).mp ha₁_cap
      linarith
    nlinarith
  have hγ1_pos : 0 < a₀ / (a₁ + 1) := div_pos ha₀_pos (by linarith)
  have hγ1_six : a₀ / (a₁ + 1) ≤ 1 / (6 * L_hat) :=
    hstep1_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let ς := varsigma (a₀ / (a₁ + (1 : ℕ))) μ_t
  have hγ1_eq : a₀ / (a₁ + ((1 : ℕ) : ℝ)) = a₀ / (a₁ + 1) := by norm_num
  have hς_nn : 0 ≤ ς := by
    dsimp only [ς]
    rw [hγ1_eq, varsigma_apply]
    positivity
  have hς_le : ς ≤ ς₂ := by
    dsimp only [ς, ς₂]
    rw [hγ1_eq, varsigma_apply]
    have hmul : (a₀ / (a₁ + 1)) * μ_t ≤ (1 / (6 * L_hat)) * μ_t :=
      mul_le_mul_of_nonneg_right hγ1_six hμ.le
    have hring : (1 / (6 * L_hat)) * μ_t / 4 = μ_t / (24 * L_hat) := by ring
    linarith
  have hC2_nn : 0 ≤ constC2 ς L_PH L_bar := by dsimp [constC2]; positivity
  have hC1_nn : 0 ≤ constC1 ς L_PH L_bar L_hat μ_t := by dsimp [constC1]; positivity
  have hC3_nn : 0 ≤ constC3 ς L_PH L_bar L_hat μ_t + 3 * L_hat * μ_t := by
    dsimp [constC3]
    positivity
  have hC2_le : constC2 ς L_PH L_bar ≤ C₂_hi := by
    dsimp only [C₂_hi, constC2]
    gcongr
  have hC3_le : constC3 ς L_PH L_bar L_hat μ_t ≤ C₃_hi := by
    dsimp only [C₃_hi, constC3, constC1]
    gcongr
  refine ⟨a₀, a₁, le_rfl, ha₁_ge,
    isAdmissibleStepSize_harmonic hμ le_rfl ha₁_ge hC2_nn hC3_nn ?_ ?_ ?_ hγ1_six⟩
  · have hb : a₀ / (a₁ + 1) ≤ μ_t / (2 * L ^ 2 + 1) :=
      hstep1_le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L ^ 2 + 1)).mp hb
    nlinarith
  · change 2 * constC2 ς L_PH L_bar * (a₀ / (a₁ + 1)) ≤ μ_t
    have hb : a₀ / (a₁ + 1) ≤ μ_t / (2 * C₂_hi + 1) :=
      hstep1_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hm := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₂_hi + 1)).mp hb
    nlinarith
  · change (constC3 ς L_PH L_bar L_hat μ_t + 3 * L_hat * μ_t) * (a₀ / (a₁ + 1)) ≤
      min (μ_t / 3) (3 * L_hat)
    have hb : a₀ / (a₁ + 1) ≤ min (μ_t / 3) (3 * L_hat) / (C₃_hi + 3 * L_hat * μ_t) :=
      hstep1_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm := (le_div_iff₀ hdenom3).mp hb
    nlinarith

/-! ### 4. Auxiliary product-sum bounds (Lemma 4) -/

private theorem sum_sq_mul_prodFactor_invariant {a : ℝ} {γ : ℕ → ℝ}
    (ha : 0 < a) (hpos : ∀ j : ℕ, 1 ≤ j → 0 < γ j)
    (hanti : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → γ j ≤ γ i)
    (hγ1 : γ 1 ≤ 2 / a)
    (hrat : ∀ ℓ : ℕ, 2 ≤ ℓ → γ (ℓ - 1) / γ ℓ ≤ 1 + (a / 2) * γ ℓ) :
    ∀ k : ℕ, 1 ≤ k →
      let S_k := ∑ j ∈ Finset.Icc 1 k, γ j ^ 2 * prodFactor γ a (j + 1) k
      0 ≤ S_k ∧ S_k ≤ (2 / a) * γ k ∧ (1 ≤ γ k * a → S_k ≤ γ k ^ 2) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    dsimp only
    rw [Finset.Icc_self, Finset.sum_singleton, prodFactor_of_lt γ a (by omega), mul_one]
    have hg1 := hpos 1 le_rfl
    exact ⟨sq_nonneg _, by rw [sq]; exact mul_le_mul_of_nonneg_right hγ1 hg1.le, fun _ ↦ le_rfl⟩
  | succ k hk ih =>
    rcases ih with ⟨hS_nn, hS_le, hS_sq⟩
    let S_k : ℝ := ∑ j ∈ Finset.Icc 1 k, γ j ^ 2 * prodFactor γ a (j + 1) k
    dsimp only
    have hsplit :
        (∑ j ∈ Finset.Icc 1 (k + 1), γ j ^ 2 * prodFactor γ a (j + 1) (k + 1)) =
          (1 - γ (k + 1) * a) * S_k + γ (k + 1) ^ 2 := by
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, prodFactor_of_lt γ a (by omega), mul_one, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j + 1 ≤ k + 1 := by
        have := (Finset.mem_Icc.mp hj).2
        omega
      rw [prodFactor_succ_right γ a hj_le]
      ring
    rw [hsplit]
    have hg_succ : 0 < γ (k + 1) := hpos (k + 1) (by omega)
    have hg_le_2a : γ (k + 1) ≤ 2 / a := (hanti le_rfl (by omega)).trans hγ1
    by_cases h1 : γ (k + 1) * a ≤ 1
    · have h1_nn : 0 ≤ 1 - γ (k + 1) * a := sub_nonneg.mpr h1
      have hgk_le : γ k ≤ (1 + (a / 2) * γ (k + 1)) * γ (k + 1) := by
        simpa using (div_le_iff₀ hg_succ).mp (hrat (k + 1) (by omega))
      have hS_upper : S_k ≤ (2 / a) * ((1 + (a / 2) * γ (k + 1)) * γ (k + 1)) :=
        hS_le.trans (mul_le_mul_of_nonneg_left hgk_le (by positivity))
      have halg :
          (1 - γ (k + 1) * a) * ((2 / a) * ((1 + (a / 2) * γ (k + 1)) * γ (k + 1))) +
              γ (k + 1) ^ 2 =
            (γ (k + 1) / a) * (2 - (γ (k + 1) * a) ^ 2) := by
        field_simp [ha.ne']
        ring
      refine ⟨by positivity, ?_, fun hge1 ↦ ?_⟩
      · calc
          (1 - γ (k + 1) * a) * S_k + γ (k + 1) ^ 2
              ≤ (1 - γ (k + 1) * a) * ((2 / a) * ((1 + (a / 2) * γ (k + 1)) * γ (k + 1))) +
                  γ (k + 1) ^ 2 := by gcongr
          _ = (γ (k + 1) / a) * (2 - (γ (k + 1) * a) ^ 2) := halg
          _ ≤ (γ (k + 1) / a) * 2 := by
                have h2 : 2 - (γ (k + 1) * a) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (γ (k + 1) * a)]
                exact mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (2 / a) * γ (k + 1) := by ring
      · have hzero : 1 - γ (k + 1) * a = 0 := by linarith
        rw [hzero, zero_mul, zero_add]
    · push Not at h1
      have h1_neg : 1 - γ (k + 1) * a ≤ 0 := by linarith
      have hgk_ge1 : 1 ≤ γ k * a := by
        have hm := hanti hk (Nat.le_succ k)
        nlinarith
      have hSk_le_four : S_k ≤ (2 / a) ^ 2 := by
        have hgk_2a : γ k ≤ 2 / a := (hanti le_rfl hk).trans hγ1
        exact (hS_sq hgk_ge1).trans (pow_le_pow_left₀ (hpos k hk).le hgk_2a 2)
      have hident :
          (1 - γ (k + 1) * a) * (2 / a) ^ 2 + γ (k + 1) ^ 2 =
            ((γ (k + 1) * a - 2) / a) ^ 2 := by
        field_simp [ha.ne']
        ring
      have hle_sq : (1 - γ (k + 1) * a) * S_k + γ (k + 1) ^ 2 ≤ γ (k + 1) ^ 2 := by
        linarith [mul_nonpos_of_nonpos_of_nonneg h1_neg hS_nn]
      refine ⟨?_, ?_, fun _ ↦ hle_sq⟩
      · have hmul_le : (1 - γ (k + 1) * a) * (2 / a) ^ 2 ≤ (1 - γ (k + 1) * a) * S_k :=
          mul_le_mul_of_nonpos_left hSk_le_four h1_neg
        have hsq_nn : 0 ≤ ((γ (k + 1) * a - 2) / a) ^ 2 := sq_nonneg _
        linarith
      · refine hle_sq.trans ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right hg_le_2a hg_succ.le

/-- **Lemma 4** (`\label{lem:o_gamma_k}`, `main.tex:1189-1194`): if `0 < a` and `(γ_k)_{k ≥ 1}` is
positive and non-increasing with `γ 1 ≤ 2 / a` and `γ (ℓ - 1) / γ ℓ ≤ 1 + (a / 2) * γ ℓ` for all
`ℓ ≥ 2`, then for every `k ≥ 1`,
`∑ j ∈ Finset.Icc 1 k, γ j ^ 2 * prodFactor γ a (j + 1) k ≤ (2 / a) * γ k`. -/
theorem sum_sq_mul_prodFactor_le {a : ℝ} {γ : ℕ → ℝ}
    (ha : 0 < a) (hpos : ∀ j : ℕ, 1 ≤ j → 0 < γ j)
    (hanti : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → γ j ≤ γ i)
    (hγ1 : γ 1 ≤ 2 / a)
    (hrat : ∀ ℓ : ℕ, 2 ≤ ℓ → γ (ℓ - 1) / γ ℓ ≤ 1 + (a / 2) * γ ℓ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, γ j ^ 2 * prodFactor γ a (j + 1) k ≤ (2 / a) * γ k :=
  (sum_sq_mul_prodFactor_invariant ha hpos hanti hγ1 hrat k hk).2.1

/-- Step-size contraction telescoping: under `0 < a`, `(∀ j, 1 ≤ j → 0 < γ j)`, `Antitone γ`,
`γ 1 * a ≤ 1`, and `γ (ℓ - 1) / γ ℓ ≤ 1 + (a / 2) * γ ℓ` for `ℓ ≥ 2`, one has
`prodFactor γ a 2 k * γ 1 ≤ γ k` for all `k ≥ 1`. -/
theorem prodFactor_mul_first_le {a : ℝ} {γ : ℕ → ℝ}
    (ha : 0 < a) (hpos : ∀ j : ℕ, 1 ≤ j → 0 < γ j)
    (hanti : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → γ j ≤ γ i)
    (hγ1 : γ 1 * a ≤ 1)
    (hrat : ∀ ℓ : ℕ, 2 ≤ ℓ → γ (ℓ - 1) / γ ℓ ≤ 1 + (a / 2) * γ ℓ)
    {k : ℕ} (hk : 1 ≤ k) :
    prodFactor γ a 2 k * γ 1 ≤ γ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [prodFactor_of_lt γ a (by omega), one_mul]
  | succ k hk ih =>
    have hsucc_pos : 0 < γ (k + 1) := hpos (k + 1) (by omega)
    have hle1 : γ (k + 1) * a ≤ 1 := by
      have hm := hanti le_rfl (by omega : 1 ≤ k + 1)
      nlinarith
    have h1_nn : 0 ≤ 1 - γ (k + 1) * a := sub_nonneg.mpr hle1
    have hgk_le : γ k ≤ (1 + (a / 2) * γ (k + 1)) * γ (k + 1) := by
      simpa using (div_le_iff₀ hsucc_pos).mp (hrat (k + 1) (by omega))
    rw [prodFactor_succ_right γ a (by omega : 2 ≤ k + 1), mul_assoc]
    calc
      (1 - γ (k + 1) * a) * (prodFactor γ a 2 k * γ 1)
          ≤ (1 - γ (k + 1) * a) * γ k := mul_le_mul_of_nonneg_left ih h1_nn
      _ ≤ (1 - γ (k + 1) * a) * ((1 + (a / 2) * γ (k + 1)) * γ (k + 1)) :=
            mul_le_mul_of_nonneg_left hgk_le h1_nn
      _ = (1 - (a / 2) * γ (k + 1) - (a ^ 2 / 2) * γ (k + 1) ^ 2) * γ (k + 1) := by ring
      _ ≤ 1 * γ (k + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ hsucc_pos.le
            have hsq : 0 ≤ (a ^ 2 / 2) * γ (k + 1) ^ 2 := by positivity
            have hlin : 0 ≤ (a / 2) * γ (k + 1) := by positivity
            linarith
      _ = γ (k + 1) := one_mul _

end Papers.arxiv_2110_00800
end

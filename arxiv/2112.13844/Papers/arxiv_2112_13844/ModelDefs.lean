module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoliang Li, "Stability analysis of
   heterogeneous oligopoly games of increasing players with quadratic costs", arXiv:2112.13844
   (v1), https://arxiv.org/abs/2112.13844. Original paper copyright (c) 2021 Xiaoliang Li,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Dynamics.Hyperbolic.DiscreteStability
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Topology.Order.IntermediateValue

/-!
# General Assumptions, Primitives, Best-Response Function, and Equilibria

This module formalizes the economic primitives, implicit best-response reaction function,
single-firm update rules, and discrete-time equilibrium predicates for Xiaoliang Li,
*Stability analysis of heterogeneous oligopoly games of increasing players with quadratic costs*,
`arXiv:2112.13844v1`.

## Main declarations

- `isoelasticPrice`, `quadraticCost`, `oligopolyProfit`,
  `oligopolyProfit_eq_isoelasticPrice_sub_quadraticCost`: isoelastic inverse demand
  $p(Q) = 1/Q$, quadratic cost $C_i(q_i) = c q_i^2$, and single-firm profit
  $\Pi_i(q_i, y) = q_i / (q_i + y) - c q_i^2$.
- `lmaExpectedPrice`, `lmaExpectedProfit`: local monopolistic approximation (LMA) conjectured
  price $p^e(q, y, q') = \frac{1}{q + y} - \frac{q' - q}{(q + y)^2}$ and expected profit.
- `bestResponseSpec`, `bestResponsePoly_strictMonoOn`, `existsUnique_bestResponse`,
  `bestResponse`: existence, uniqueness, and evaluation API for the best-response reaction
  function $R_i(y)$ solving $y - 2 c x (x + y)^2 = 0$ for $x > 0$.
- `gradientAdj`, `lmaUpdate`: single-firm output updates for gradient-adjustment and LMA players.
- `IsEquilibrium`, `IsPositiveEquilibrium`: admissible and strictly positive equilibrium
  predicates for $n$-firm discrete-time maps on $\mathbb{R}^n$.

## Canonical stability imports and moved calculus lemmas

- Canonical discrete-time stability notions (`Dynamics.IsDiscreteLocallyAsymptoticallyStable`,
  `Dynamics.IsDiscreteLyapunovStable`, and `Dynamics.IsDiscreteAttractingPt`) are imported from
  `PaperLib.Dynamics.Hyperbolic.DiscreteStability`.
- Derivative and Fréchet-derivative lemmas (`hasStrictDerivAt_oligopolyProfit_left`,
  `hasStrictDerivAt_bestResponse*`, `hasFDerivAt_gradientAdj`, `hasFDerivAt_lmaUpdate`, and
  `isSchurStable_diagonal_iff`) live in `Papers.arxiv_2112_13844.ReactionCalculus`.

## Source correspondence

- `main.tex` lines 38–42 (Section 1, `General Assumptions`):
  `isoelasticPrice`, `quadraticCost`, `oligopolyProfit`.
- `main.tex` lines 155–160 (`\eqref{eq:gb-first-order}`),
  167, 240–242, 475–483, 711–713, 721: `lmaExpectedPrice`, `lmaExpectedProfit`,
  `bestResponseSpec`, `existsUnique_bestResponse`, `bestResponse`, `gradientAdj`, `lmaUpdate`.
- `main.tex` lines 174–192, 258–273, 498–514, 727–744:
  `IsEquilibrium`, `IsPositiveEquilibrium`.

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_13844

/-! ### Economic Primitives (Section 1 and Section 4 LMA) -/

/-- Isoelastic inverse demand function $p(Q) = 1 / Q$ induced by Cobb–Douglas consumer
preferences. -/
@[expose] def isoelasticPrice (Q : ℝ) : ℝ :=
  1 / Q

/-- Definitional unfolding of `isoelasticPrice`. -/
theorem isoelasticPrice_def : isoelasticPrice = fun Q ↦ 1 / Q := rfl

/-- Evaluation lemma for `isoelasticPrice`. -/
@[simp]
theorem isoelasticPrice_apply (Q : ℝ) : isoelasticPrice Q = 1 / Q := rfl

/-- Quadratic production cost function $C(q) = c q^2$ with marginal cost parameter $c > 0$. -/
@[expose] def quadraticCost (c q : ℝ) : ℝ :=
  c * q ^ 2

/-- Definitional unfolding of `quadraticCost`. -/
theorem quadraticCost_def : quadraticCost = fun c q ↦ c * q ^ 2 := rfl

/-- Evaluation lemma for `quadraticCost`. -/
@[simp]
theorem quadraticCost_apply (c q : ℝ) : quadraticCost c q = c * q ^ 2 := rfl

/-- Single-firm profit $\Pi(q, y) = \frac{q}{q + y} - c q^2$ at own output `q` and aggregate
rival output `y`. -/
@[expose] def oligopolyProfit (c q y : ℝ) : ℝ :=
  q / (q + y) - c * q ^ 2

/-- Definitional unfolding of `oligopolyProfit`. -/
theorem oligopolyProfit_def : oligopolyProfit = fun c q y ↦ q / (q + y) - c * q ^ 2 := rfl

/-- Evaluation lemma for `oligopolyProfit`. -/
@[simp]
theorem oligopolyProfit_apply (c q y : ℝ) : oligopolyProfit c q y = q / (q + y) - c * q ^ 2 := rfl

/-- Express `oligopolyProfit` in terms of `isoelasticPrice` and `quadraticCost`. -/
theorem oligopolyProfit_eq_isoelasticPrice_sub_quadraticCost (c q y : ℝ) :
    oligopolyProfit c q y = isoelasticPrice (q + y) * q - quadraticCost c q := by
  simp only [oligopolyProfit_apply, isoelasticPrice_apply, quadraticCost_apply]
  ring

/-- Local monopolistic approximation (LMA) conjectured price
$p^e(q, y, q') = \frac{1}{q + y} - \frac{q' - q}{(q + y)^2}$ given current own output `q`,
aggregate rival output `y`, and candidate next-period own output `q'`. -/
@[expose] def lmaExpectedPrice (q y q' : ℝ) : ℝ :=
  1 / (q + y) - (q' - q) / (q + y) ^ 2

/-- Definitional unfolding of `lmaExpectedPrice`. -/
theorem lmaExpectedPrice_def :
    lmaExpectedPrice = fun q y q' ↦ 1 / (q + y) - (q' - q) / (q + y) ^ 2 := rfl

/-- Evaluation lemma for `lmaExpectedPrice`. -/
@[simp]
theorem lmaExpectedPrice_apply (q y q' : ℝ) :
    lmaExpectedPrice q y q' = 1 / (q + y) - (q' - q) / (q + y) ^ 2 := rfl

/-- Local monopolistic approximation (LMA) expected profit
$\Pi^e(c, q, y, q') = p^e(q, y, q') q' - C(q')$. -/
@[expose] def lmaExpectedProfit (c q y q' : ℝ) : ℝ :=
  lmaExpectedPrice q y q' * q' - quadraticCost c q'

/-- Definitional unfolding of `lmaExpectedProfit`. -/
theorem lmaExpectedProfit_def :
    lmaExpectedProfit = fun c q y q' ↦ lmaExpectedPrice q y q' * q' - quadraticCost c q' := rfl

/-- Evaluation lemma for `lmaExpectedProfit`. -/
@[simp]
theorem lmaExpectedProfit_apply (c q y q' : ℝ) :
    lmaExpectedProfit c q y q' = lmaExpectedPrice q y q' * q' - quadraticCost c q' := rfl

/-! ### Best-Response Reaction Function -/

/-- First-order optimality condition $y - 2 c x (x + y)^2 = 0$ with $x > 0$ defining the best
response $x = R_i(y)$ to aggregate rival output $y$. -/
@[expose] def bestResponseSpec (c y x : ℝ) : Prop :=
  0 < x ∧ y - 2 * c * x * (x + y) ^ 2 = 0

/-- Definitional unfolding of `bestResponseSpec`. -/
theorem bestResponseSpec_def :
    bestResponseSpec = fun c y x ↦ 0 < x ∧ y - 2 * c * x * (x + y) ^ 2 = 0 := rfl

/-- Characterization of `bestResponseSpec`. -/
@[simp]
theorem bestResponseSpec_iff (c y x : ℝ) :
    bestResponseSpec c y x ↔ 0 < x ∧ y - 2 * c * x * (x + y) ^ 2 = 0 := Iff.rfl

/-- Strict monotonicity of the cubic polynomial $x \mapsto 2 c x (x + y)^2$ on $[0, \infty)$ for
`c > 0` and `y ≥ 0`. -/
theorem bestResponsePoly_strictMonoOn {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) :
    StrictMonoOn (fun x : ℝ ↦ 2 * c * x * (x + y) ^ 2) (Set.Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hx₁' : 0 ≤ x₁ := hx₁
  have hx₂' : 0 < x₂ := lt_of_le_of_lt hx₁' hlt
  have hsum_nonneg : 0 ≤ x₁ + y := add_nonneg hx₁' hy
  have hsum_pos : 0 < x₂ + y := add_pos_of_pos_of_nonneg hx₂' hy
  have hsq : (x₁ + y) ^ 2 ≤ (x₂ + y) ^ 2 := by nlinarith
  have hsq_pos : 0 < (x₂ + y) ^ 2 := sq_pos_of_pos hsum_pos
  have h1 : 2 * c * x₁ * (x₁ + y) ^ 2 ≤ 2 * c * x₁ * (x₂ + y) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have h2 : 2 * c * x₁ * (x₂ + y) ^ 2 < 2 * c * x₂ * (x₂ + y) ^ 2 := by
    have : 2 * c * x₁ < 2 * c * x₂ := mul_lt_mul_of_pos_left hlt (by positivity)
    exact mul_lt_mul_of_pos_right this hsq_pos
  exact lt_of_le_of_lt h1 h2

/-- When `c > 0` and `y = 0`, the unique nonnegative solution to
`0 - 2 * c * x * (x + 0) ^ 2 = 0` is `x = 0`. -/
theorem eq_zero_of_bestResponse_eq_zero {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (h : 0 - 2 * c * x * (x + 0) ^ 2 = 0) : x = 0 := by
  by_contra hne
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
  have hpos : 0 < 2 * c * x * (x + 0) ^ 2 := by positivity
  linarith

/-- For every marginal cost `c > 0` and positive aggregate rival output `y > 0`, there exists a
unique positive real `x` solving `y - 2 * c * x * (x + y) ^ 2 = 0`. -/
theorem existsUnique_bestResponse {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    ∃! x, bestResponseSpec c y x := by
  let f : ℝ → ℝ := fun x ↦ 2 * c * x * (x + y) ^ 2
  let b : ℝ := 1 + y / (2 * c * y ^ 2)
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hcont : ContinuousOn f (Set.Icc 0 b) := by fun_prop
  have hf0 : f 0 = 0 := by simp [f]
  have hfb : y ≤ f b := by
    have hby : y ^ 2 ≤ (b + y) ^ 2 := by nlinarith
    have h1 : 2 * c * b * y ^ 2 ≤ 2 * c * b * (b + y) ^ 2 :=
      mul_le_mul_of_nonneg_left hby (by positivity)
    have h2 : 2 * c * b * y ^ 2 = 2 * c * y ^ 2 + y := by
      dsimp [b]
      field_simp [ne_of_gt hc, ne_of_gt hy]
    dsimp [f]
    linarith [show 0 < 2 * c * y ^ 2 by positivity]
  obtain ⟨x, hx_mem, hfx⟩ := intermediate_value_Icc (le_of_lt hb_pos) hcont ⟨by linarith, hfb⟩
  have hx_pos : 0 < x := by
    by_contra hle
    have hx0 : x = 0 := le_antisymm (not_lt.mp hle) hx_mem.1
    rw [hx0, hf0] at hfx
    linarith
  refine ⟨x, ⟨hx_pos, sub_eq_zero.mpr hfx.symm⟩, ?_⟩
  intro x' ⟨hx'_pos, hx'_eq⟩
  have hfx' : f x' = y := by dsimp [f]; linarith
  exact (bestResponsePoly_strictMonoOn hc (le_of_lt hy)).injOn
    (le_of_lt hx'_pos) (le_of_lt hx_pos) (hfx'.trans hfx.symm)

/-- Best-response reaction function $R_i(y)$ returning the unique positive solution $x$ to
$y - 2 c x (x + y)^2 = 0$ for $y > 0$, and $0$ for $y \le 0$. -/
def bestResponse (c y : ℝ) : ℝ :=
  if 0 < y then Classical.epsilon (bestResponseSpec c y) else 0

/-- `bestResponse c y` is strictly positive whenever `c > 0` and `y > 0`. -/
theorem bestResponse_pos {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    0 < bestResponse c y := by
  dsimp [bestResponse]
  simp only [hy, ↓reduceIte]
  exact (Classical.epsilon_spec (existsUnique_bestResponse hc hy).exists).1

/-- `bestResponse c y` satisfies the first-order cubic equation
$y - 2 c R(y) (R(y) + y)^2 = 0$ whenever `c > 0` and `y > 0`. -/
theorem bestResponse_spec {c y : ℝ} (hc : 0 < c) (hy : 0 < y) :
    y - 2 * c * bestResponse c y * (bestResponse c y + y) ^ 2 = 0 := by
  dsimp [bestResponse]
  simp only [hy, ↓reduceIte]
  exact (Classical.epsilon_spec (existsUnique_bestResponse hc hy).exists).2

/-- Any positive solution `x` to `y - 2 * c * x * (x + y) ^ 2 = 0` equals `bestResponse c y`. -/
theorem bestResponse_eq_of_spec {c y x : ℝ} (hc : 0 < c) (hy : 0 < y) (hx : 0 < x)
    (h : y - 2 * c * x * (x + y) ^ 2 = 0) : bestResponse c y = x := by
  obtain ⟨u, _, hu⟩ := existsUnique_bestResponse hc hy
  have h1 : bestResponse c y = u := hu _ ⟨bestResponse_pos hc hy, bestResponse_spec hc hy⟩
  have h2 : x = u := hu _ ⟨hx, h⟩
  exact h1.trans h2.symm

/-- For nonpositive rival output `y ≤ 0`, `bestResponse c y = 0`. -/
@[simp]
theorem bestResponse_of_nonpos {c y : ℝ} (hy : y ≤ 0) : bestResponse c y = 0 := by
  dsimp [bestResponse]
  simp [not_lt.mpr hy]

/-- At zero rival output `y = 0`, `bestResponse c 0 = 0`. -/
theorem bestResponse_zero_left (c : ℝ) : bestResponse c 0 = 0 :=
  bestResponse_of_nonpos le_rfl

/-- At any symmetric $n$-firm output $q > 0$ ($n \ge 2$) satisfying $2 c n^2 q^2 = n - 1$,
each firm's best response to $(n - 1) q$ is $q$. -/
theorem bestResponse_symm_eq {c q : ℝ} {n : ℕ} (hc : 0 < c) (hq : 0 < q) (hn : 2 ≤ n)
    (h : 2 * c * (n : ℝ) ^ 2 * q ^ 2 = (n : ℝ) - 1) :
    bestResponse c (((n : ℝ) - 1) * q) = q := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hy : 0 < ((n : ℝ) - 1) * q := by nlinarith
  refine bestResponse_eq_of_spec hc hy hq ?_
  have hsum : q + ((n : ℝ) - 1) * q = (n : ℝ) * q := by ring
  rw [hsum]
  calc
    ((n : ℝ) - 1) * q - 2 * c * q * ((n : ℝ) * q) ^ 2
        = (2 * c * (n : ℝ) ^ 2 * q ^ 2) * q - 2 * c * q * ((n : ℝ) * q) ^ 2 := by rw [h]
    _ = 0 := by ring

/-! ### Single-Firm Adjustment Maps and Equilibria -/

/-- Gradient-adjustment output update
$q + k q \left(\frac{y}{(q + y)^2} - 2 c q\right)$ for a gradient-adjusting firm with
adjustment speed `k`, cost parameter `c`, own output `q`, and aggregate rival output `y`. -/
@[expose] def gradientAdj (k c q y : ℝ) : ℝ :=
  q + k * q * (y / (q + y) ^ 2 - 2 * c * q)

/-- Definitional unfolding of `gradientAdj`. -/
theorem gradientAdj_def :
    gradientAdj = fun k c q y ↦ q + k * q * (y / (q + y) ^ 2 - 2 * c * q) := rfl

/-- Evaluation lemma for `gradientAdj`. -/
@[simp]
theorem gradientAdj_apply (k c q y : ℝ) :
    gradientAdj k c q y = q + k * q * (y / (q + y) ^ 2 - 2 * c * q) := rfl

/-- Local monopolistic approximation (LMA) output update
$\frac{2 q + y}{2 (1 + c (q + y)^2)}$ at cost parameter `c`, own output `q`, and aggregate rival
output `y`. -/
@[expose] def lmaUpdate (c q y : ℝ) : ℝ :=
  (2 * q + y) / (2 * (1 + c * (q + y) ^ 2))

/-- Definitional unfolding of `lmaUpdate`. -/
theorem lmaUpdate_def :
    lmaUpdate = fun c q y ↦ (2 * q + y) / (2 * (1 + c * (q + y) ^ 2)) := rfl

/-- Evaluation lemma for `lmaUpdate`. -/
@[simp]
theorem lmaUpdate_apply (c q y : ℝ) :
    lmaUpdate c q y = (2 * q + y) / (2 * (1 + c * (q + y) ^ 2)) := rfl

/-- An economically admissible equilibrium of an $n$-firm discrete dynamic system $T$: nonnegative
individual outputs, strictly positive total industry supply $Q = \sum_i q_i > 0$ (so isoelastic
price $1 / Q$ is well-defined), and fixed-point invariance $T(q) = q$. -/
@[expose] def IsEquilibrium {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ)) (q : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ q i) ∧ (0 < ∑ i, q i) ∧ T q = q

/-- Definitional unfolding of `IsEquilibrium`. -/
theorem isEquilibrium_def :
    @IsEquilibrium = fun _ T q ↦ (∀ i, 0 ≤ q i) ∧ (0 < ∑ i, q i) ∧ T q = q := rfl

/-- Characterization of `IsEquilibrium`. -/
@[simp]
theorem isEquilibrium_iff {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ)) (q : Fin n → ℝ) :
    IsEquilibrium T q ↔ (∀ i, 0 ≤ q i) ∧ (0 < ∑ i, q i) ∧ T q = q := Iff.rfl

/-- A strictly positive equilibrium $E$ of an $n$-firm discrete dynamic system $T$. -/
@[expose] def IsPositiveEquilibrium {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ)) (q : Fin n → ℝ) :
    Prop :=
  (∀ i, 0 < q i) ∧ T q = q

/-- Definitional unfolding of `IsPositiveEquilibrium`. -/
theorem isPositiveEquilibrium_def :
    @IsPositiveEquilibrium = fun _ T q ↦ (∀ i, 0 < q i) ∧ T q = q := rfl

/-- Characterization of `IsPositiveEquilibrium`. -/
@[simp]
theorem isPositiveEquilibrium_iff {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ)) (q : Fin n → ℝ) :
    IsPositiveEquilibrium T q ↔ (∀ i, 0 < q i) ∧ T q = q := Iff.rfl

/-- Every positive equilibrium on `Fin n` (`n ≠ 0`) is an economically admissible equilibrium. -/
theorem IsPositiveEquilibrium.isEquilibrium {n : ℕ} [NeZero n]
    {T : (Fin n → ℝ) → (Fin n → ℝ)} {q : Fin n → ℝ} (hq : IsPositiveEquilibrium T q) :
    IsEquilibrium T q :=
  ⟨fun i ↦ le_of_lt (hq.1 i), Finset.sum_pos (fun i _ ↦ hq.1 i) Finset.univ_nonempty, hq.2⟩

end Papers.arxiv_2112_13844

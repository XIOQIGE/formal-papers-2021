module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Kheirfam, "A new search direction for
   full-Newton step infeasible interior-point method in linear optimization", arXiv:2102.07223v1,
   https://arxiv.org/abs/2102.07223. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07223.Algorithm
import Papers.arxiv_2102_07223.OmegaBounds

/-!
# Inductive Invariance and Polynomial Iteration Complexity

This module formalizes Section 4.4 ("Complexity analysis") of B. Kheirfam (`arXiv:2102.07223v1`),
proving inductive well-definedness, central-path neighborhood preservation, geometric residual and
duality-gap decay, and polynomial `O(n log(... / ε))` iteration complexity for the full-Newton step
infeasible interior-point method under standard Lean axioms, together with a concrete non-square
`m = 2, n = 4` infeasible-start linear program witness with strictly nonzero initial primal and
dual residuals.

## Main declarations

- Inductive invariance and geometric decay:
  `Papers.arxiv_2102_07223.algState_invariant`,
  `Papers.arxiv_2102_07223.algState_primalResidual_norm_eq`,
  `Papers.arxiv_2102_07223.algState_dualResidual_norm_eq`,
  `Papers.arxiv_2102_07223.algState_dotProduct_le`,
  `Papers.arxiv_2102_07223.sq_sqrt_add_one_third_le`,
  `Papers.arxiv_2102_07223.sq_sqrt_add_one_third_le_two_mul`.
- Sharp polynomial iteration complexity bounds:
  `Papers.arxiv_2102_07223.repairedIterBound`,
  `Papers.arxiv_2102_07223.repairedIterBound_def`,
  `Papers.arxiv_2102_07223.twoNIterBound`,
  `Papers.arxiv_2102_07223.twoNIterBound_def`,
  `Papers.arxiv_2102_07223.repairedIterBound_le_twoNIterBound`,
  `Papers.arxiv_2102_07223.algState_isEpsSolution_of_ge_ceil`,
  `Papers.arxiv_2102_07223.exists_algState_isEpsSolution_le_ceil`,
  `Papers.arxiv_2102_07223.algState_isEpsSolution_of_ge_ceil_twoN`,
  `Papers.arxiv_2102_07223.algState_isEpsSolution_of_feasible`.
- Algorithm 1 `while`-loop stopping iteration complexity and separation:
  `Papers.arxiv_2102_07223.algStopIter`,
  `Papers.arxiv_2102_07223.algStopIter_def`,
  `Papers.arxiv_2102_07223.algStopIter_le_ceil`,
  `Papers.arxiv_2102_07223.algStopIter_le_ceil_twoN`,
  `Papers.arxiv_2102_07223.algState_algStopIter_isEpsSolution`,
  `Papers.arxiv_2102_07223.algStopIter_gt_paperIterBound_fin4`.
- Non-degenerate infeasible-start witness:
  `Papers.arxiv_2102_07223.exists_infeasible_start_epsSolution_fin2_fin4`.

## Source correspondence

Corresponds to Section 3 (Algorithm 1 stopping rule, `main.tex`, lines 311–318) and Section 4.4
(`main.tex`, lines 495–512) of `arXiv:2102.07223v1`:
- Inductive well-definedness, `δ(v) ≤ τ` neighborhood preservation, and `(1 - θ)` geometric
  reduction of residuals and complementarity (`main.tex`, lines 496–503): `algState_invariant`,
  `algState_primalResidual_norm_eq`, `algState_dualResidual_norm_eq`, `algState_dotProduct_le`.
- Polynomial iteration complexity theorem (Theorem 5, `main.tex:505–512`):
  `repairedIterBound`, `twoNIterBound`, `repairedIterBound_le_twoNIterBound`,
  `algState_isEpsSolution_of_ge_ceil`, `exists_algState_isEpsSolution_le_ceil`,
  `algState_isEpsSolution_of_ge_ceil_twoN`, `algState_isEpsSolution_of_feasible`,
  `algStopIter`, `algStopIter_le_ceil`, `algStopIter_le_ceil_twoN`,
  `algState_algStopIter_isEpsSolution`, `algStopIter_gt_paperIterBound_fin4`.

## Formalization Notes

In Theorem 5 (`main.tex:505–512`, `arXiv:2102.07223v1`), replacing `n ξ²` inside
`max {n ξ², ‖r_b⁰‖, ‖r_c⁰‖}` by the proximity-neighborhood bound `(√n + 1/3)² ξ²` (or `2 n ξ²`,
since `(√n + 1/3)² ≤ (49/36) n ≤ 2 n` for `n ≥ 4`) and rounding up via `Nat.ceil` yields the sharp
`O(n log(... / ε))` polynomial iteration complexity bound proved here, complementing the
`m = 1, n = 4` counterexample to the unadjusted bound in `Algorithm.lean` and
`algStopIter_gt_paperIterBound_fin4`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2102_07223

/-! ### 1. Inductive Well-Definedness, Invariant Preservation, and Geometric Decay -/

section InvariantAndDecay

variable {m n : Type*}

/-- Inductive well-definedness and neighborhood invariance of the full-Newton step infeasible
interior-point iterate sequence: for `n ≥ 4` and `θ = 1 / (22 n)`, every iterate `k : ℕ` remains
strictly feasible for the perturbed problems `(P_{ν_k})` and `(D_{ν_k})`, satisfies
`1 / √2 < v_j` coordinatewise, and stays inside the proximity neighborhood `δ(v) ≤ 1 / 12`. -/
theorem algState_invariant [Fintype m] [Fintype n] (hn : 4 ≤ Fintype.card n)
    {A : Matrix m n ℝ} {b : m → ℝ} {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ} {ξ : ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ)
    (hxStar : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hdStar : IsDualSlackOptimal A b c yStar sStar)
    (hbox : ‖(xStar, sStar)‖ ≤ ξ) (k : ℕ) :
    let θ := 1 / (22 * (Fintype.card n : ℝ))
    let st := algState A b c ξ θ k
    LinearProgramming.IsStrictPrimalFeasible A (perturbedB A b ξ st.ν) st.x ∧
      IsStrictDualSlackFeasible A (perturbedC c ξ st.ν) st.y st.s ∧
      (∀ j, 1 / Real.sqrt 2 < scaledV st.x st.s st.μ j) ∧
      proximity (scaledV st.x st.s st.μ) ≤ 1 / 12 := by
  let θ : ℝ := 1 / (22 * (Fintype.card n : ℝ))
  have hn4 : (4 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hn
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one (by positivity)]
    linarith
  induction k with
  | zero =>
    dsimp only
    rw [algState_zero, initAlgState_x, initAlgState_y, initAlgState_s, initAlgState_mu,
      initAlgState_nu]
    have hv_one : scaledV (initX ξ : n → ℝ) (initS ξ : n → ℝ) (ξ ^ 2) = 1 := by
      ext j
      rw [scaledV_apply, initX_apply, initS_apply, Pi.one_apply]
      have hξne : ξ ≠ 0 := hξ.ne'
      rw [show ξ * ξ / ξ ^ 2 = 1 by field_simp, Real.sqrt_one]
    refine ⟨isStrictPrimalFeasible_initX_perturbed_one A b hξ,
      isStrictDualSlackFeasible_init_perturbed_one A c hξ, fun j ↦ ?_, ?_⟩
    · rw [hv_one, Pi.one_apply, div_lt_one (Real.sqrt_pos.mpr two_pos)]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    · rw [hv_one, proximity_one]
      norm_num
  | succ k ih =>
    dsimp only at ih ⊢
    let st := algState A b c ξ θ k
    have hν0 : 0 < st.ν := algState_nu_pos A b c ξ hθ1 k
    have hν1 : st.ν ≤ 1 := by
      rw [algState_nu]
      exact pow_le_one₀ (sub_nonneg.mpr hθ1.le) (sub_le_self 1 hθ0)
    have hμ : st.μ = st.ν * ξ ^ 2 := algState_mu_eq_nu_mul_sq A b c ξ θ k
    rw [algState_succ, algNextState_x, algNextState_y, algNextState_s, algNextState_mu,
      algNextState_nu]
    exact fullNewtonIterate_preserves_nbhd hn hA hξ hxStar hdStar hbox hν0 hν1 hμ
      ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

/-- Exact geometric decay `‖b - A *ᵥ x^k‖ = (1 - θ)^k ‖r_b⁰‖` of the primal equality residual norm
at iteration `k`. -/
theorem algState_primalResidual_norm_eq [Fintype m] [Fintype n] (hn : 4 ≤ Fintype.card n)
    {A : Matrix m n ℝ} {b : m → ℝ} {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ} {ξ : ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ)
    (hxStar : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hdStar : IsDualSlackOptimal A b c yStar sStar)
    (hbox : ‖(xStar, sStar)‖ ≤ ξ) (k : ℕ) :
    let θ := 1 / (22 * (Fintype.card n : ℝ))
    let st := algState A b c ξ θ k
    Optimization.InteriorPoint.vecNorm (b - A *ᵥ st.x) =
      (1 - θ) ^ k * Optimization.InteriorPoint.vecNorm (rB0 A b ξ) := by
  dsimp only
  let θ : ℝ := 1 / (22 * (Fintype.card n : ℝ))
  have hn4 : (4 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hn
  have hθ1 : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one (by positivity)]
    linarith
  have hinv := algState_invariant hn hA hξ hxStar hdStar hbox k
  have hres : b - A *ᵥ (algState A b c ξ θ k).x = (algState A b c ξ θ k).ν • rB0 A b ξ :=
    mulVec_eq_perturbedB_iff.mp hinv.1.mulVec_eq
  rw [hres, Optimization.InteriorPoint.vecNorm_smul, algState_nu,
    abs_of_pos (pow_pos (sub_pos.mpr hθ1) k)]

/-- Exact geometric decay `‖c - Aᵀ *ᵥ y^k - s^k‖ = (1 - θ)^k ‖r_c⁰‖` of the dual equality residual
norm at iteration `k`. -/
theorem algState_dualResidual_norm_eq [Fintype m] [Fintype n] (hn : 4 ≤ Fintype.card n)
    {A : Matrix m n ℝ} {b : m → ℝ} {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ} {ξ : ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ)
    (hxStar : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hdStar : IsDualSlackOptimal A b c yStar sStar)
    (hbox : ‖(xStar, sStar)‖ ≤ ξ) (k : ℕ) :
    let θ := 1 / (22 * (Fintype.card n : ℝ))
    let st := algState A b c ξ θ k
    Optimization.InteriorPoint.vecNorm (c - Aᵀ *ᵥ st.y - st.s) =
      (1 - θ) ^ k * Optimization.InteriorPoint.vecNorm (rC0 c ξ) := by
  dsimp only
  let θ : ℝ := 1 / (22 * (Fintype.card n : ℝ))
  have hn4 : (4 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hn
  have hθ1 : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one (by positivity)]
    linarith
  have hinv := algState_invariant hn hA hξ hxStar hdStar hbox k
  have hres :
      c - Aᵀ *ᵥ (algState A b c ξ θ k).y - (algState A b c ξ θ k).s =
        (algState A b c ξ θ k).ν • rC0 c ξ :=
    dual_eq_perturbedC_iff.mp hinv.2.1.eq_c
  rw [hres, Optimization.InteriorPoint.vecNorm_smul, algState_nu,
    abs_of_pos (pow_pos (sub_pos.mpr hθ1) k)]

/-- Geometric upper bound `x^k ⬝ᵥ s^k ≤ (1 - θ)^k ((√n + 1/3)² ξ²)` on the complementarity inner
product at iteration `k`. -/
theorem algState_dotProduct_le [Fintype m] [Fintype n] (hn : 4 ≤ Fintype.card n)
    {A : Matrix m n ℝ} {b : m → ℝ} {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ} {ξ : ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ)
    (hxStar : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hdStar : IsDualSlackOptimal A b c yStar sStar)
    (hbox : ‖(xStar, sStar)‖ ≤ ξ) (k : ℕ) :
    let θ := 1 / (22 * (Fintype.card n : ℝ))
    let st := algState A b c ξ θ k
    st.x ⬝ᵥ st.s ≤ (1 - θ) ^ k * ((Real.sqrt (Fintype.card n) + 1 / 3) ^ 2 * ξ ^ 2) := by
  dsimp only
  let θ : ℝ := 1 / (22 * (Fintype.card n : ℝ))
  let st := algState A b c ξ θ k
  have hn4 : (4 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hn
  have hθ1 : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one (by positivity)]
    linarith
  have hinv := algState_invariant hn hA hξ hxStar hdStar hbox k
  have hxPos : ∀ j, 0 < st.x j := hinv.1.pos
  have hsPos : ∀ j, 0 < st.s j := hinv.2.1.pos
  have hv : ∀ j, 1 / Real.sqrt 2 < scaledV st.x st.s st.μ j := hinv.2.2.1
  have hprox : proximity (scaledV st.x st.s st.μ) ≤ 1 / 12 := hinv.2.2.2
  have hμPos : 0 < st.μ := algState_mu_pos A b c hξ hθ1 k
  have hdot_eq : st.x ⬝ᵥ st.s =
      st.μ * Optimization.InteriorPoint.vecNorm (scaledV st.x st.s st.μ) ^ 2 := by
    rw [Optimization.InteriorPoint.vecNorm_sq]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hv_sq := scaledV_sq (hxPos j).le (hsPos j).le hμPos.le
    have hμne : st.μ ≠ 0 := hμPos.ne'
    have hmul : st.μ * scaledV st.x st.s st.μ j ^ 2 = st.x j * st.s j := by
      rw [hv_sq]
      field_simp
    linarith [hmul, sq (scaledV st.x st.s st.μ j)]
  have hv_norm :
      Optimization.InteriorPoint.vecNorm (scaledV st.x st.s st.μ) ≤
        Real.sqrt (Fintype.card n) + 1 / 3 := by
    linarith [vecNorm_le_sqrt_card_add_four_mul_proximity hv]
  have hv_norm_sq :
      Optimization.InteriorPoint.vecNorm (scaledV st.x st.s st.μ) ^ 2 ≤
        (Real.sqrt (Fintype.card n) + 1 / 3) ^ 2 :=
    pow_le_pow_left₀ (Optimization.InteriorPoint.vecNorm_nonneg _) hv_norm 2
  have hmul_le :
      st.μ * Optimization.InteriorPoint.vecNorm (scaledV st.x st.s st.μ) ^ 2 ≤
        st.μ * (Real.sqrt (Fintype.card n) + 1 / 3) ^ 2 :=
    mul_le_mul_of_nonneg_left hv_norm_sq hμPos.le
  have hμ_eq : st.μ = (1 - θ) ^ k * ξ ^ 2 := algState_mu A b c ξ θ k
  rw [hdot_eq]
  exact hmul_le.trans_eq (by rw [hμ_eq]; ring)

/-- Tight linear upper bound `(√n + 1 / 3)² ≤ (49 / 36) n` for all `4 ≤ n`. -/
theorem sq_sqrt_add_one_third_le {n : ℕ} (hn : 4 ≤ n) :
    (Real.sqrt (n : ℝ) + 1 / 3) ^ 2 ≤ (49 / 36 : ℝ) * (n : ℝ) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hlin : Real.sqrt (n : ℝ) + 1 / 3 ≤ (7 / 6 : ℝ) * Real.sqrt (n : ℝ) := by linarith
  have hsq : (Real.sqrt (n : ℝ) + 1 / 3) ^ 2 ≤ ((7 / 6 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlin 2
  have hrhs : ((7 / 6 : ℝ) * Real.sqrt (n : ℝ)) ^ 2 = (49 / 36 : ℝ) * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  exact hsq.trans_eq hrhs

/-- Linear upper bound `(√n + 1 / 3)² ≤ 2 n` for all `4 ≤ n`. -/
theorem sq_sqrt_add_one_third_le_two_mul {n : ℕ} (hn : 4 ≤ n) :
    (Real.sqrt (n : ℝ) + 1 / 3) ^ 2 ≤ 2 * (n : ℝ) := by
  have h49 := sq_sqrt_add_one_third_le hn
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

end InvariantAndDecay

/-! ### 2. Sharp Polynomial Iteration Complexity Bounds -/

section ComplexityBounds

variable {m n : Type*}

/-- Sharp iteration complexity bound formula
`22 n log (max {(√n + 1/3)² ξ², ‖r_b⁰‖, ‖r_c⁰‖} / ε)` incorporating the `τ = 1 / 12`
proximity-neighborhood factor `(√n + 4 τ)² = (√n + 1 / 3)²`. -/
@[expose]
noncomputable def repairedIterBound [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (ξ ε : ℝ) : ℝ :=
  22 * (Fintype.card n : ℝ) *
    Real.log (max ((Real.sqrt (Fintype.card n) + 1 / 3) ^ 2 * ξ ^ 2)
      (max (Optimization.InteriorPoint.vecNorm (rB0 A b ξ))
        (Optimization.InteriorPoint.vecNorm (rC0 c ξ))) / ε)

/-- Definitional unfolding of `repairedIterBound`. -/
theorem repairedIterBound_def [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (ξ ε : ℝ) :
    repairedIterBound A b c ξ ε =
      22 * (Fintype.card n : ℝ) *
        Real.log (max ((Real.sqrt (Fintype.card n) + 1 / 3) ^ 2 * ξ ^ 2)
          (max (Optimization.InteriorPoint.vecNorm (rB0 A b ξ))
            (Optimization.InteriorPoint.vecNorm (rC0 c ξ))) / ε) := rfl

/-- Simplified polynomial iteration complexity bound formula
`22 n log (max {2 n ξ², ‖r_b⁰‖, ‖r_c⁰‖} / ε)` dominating `repairedIterBound` for `n ≥ 4`. -/
@[expose]
noncomputable def twoNIterBound [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (ξ ε : ℝ) : ℝ :=
  22 * (Fintype.card n : ℝ) *
    Real.log (max (2 * (Fintype.card n : ℝ) * ξ ^ 2)
      (max (Optimization.InteriorPoint.vecNorm (rB0 A b ξ))
        (Optimization.InteriorPoint.vecNorm (rC0 c ξ))) / ε)

/-- Definitional unfolding of `twoNIterBound`. -/
theorem twoNIterBound_def [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (ξ ε : ℝ) :
    twoNIterBound A b c ξ ε =
      22 * (Fintype.card n : ℝ) *
        Real.log (max (2 * (Fintype.card n : ℝ) * ξ ^ 2)
          (max (Optimization.InteriorPoint.vecNorm (rB0 A b ξ))
            (Optimization.InteriorPoint.vecNorm (rC0 c ξ))) / ε) := rfl

/-- Comparison `repairedIterBound A b c ξ ε ≤ twoNIterBound A b c ξ ε` whenever `4 ≤ n` and
`0 < ε`. -/
theorem repairedIterBound_le_twoNIterBound [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    (b : m → ℝ) (c : n → ℝ) (ξ : ℝ) {ε : ℝ} (hn : 4 ≤ Fintype.card n) (hε : 0 < ε) :
    repairedIterBound A b c ξ ε ≤ twoNIterBound A b c ξ ε := by
  rw [repairedIterBound_def, twoNIterBound_def]
  rcases eq_or_lt_of_le (sq_nonneg ξ) with hξ0 | hξpos
  · rw [← hξ0, mul_zero, mul_zero]
  · let R := max (Optimization.InteriorPoint.vecNorm (rB0 A b ξ))
      (Optimization.InteriorPoint.vecNorm (rC0 c ξ))
    have hA1_pos : 0 < (Real.sqrt (Fintype.card n) + 1 / 3) ^ 2 * ξ ^ 2 := by positivity
    have hmax_pos : 0 < max ((Real.sqrt (Fintype.card n) + 1 / 3) ^ 2 * ξ ^ 2) R :=
      lt_of_lt_of_le hA1_pos (le_max_left _ _)
    have hmax_le :
        max ((Real.sqrt (Fintype.card n) + 1 / 3) ^ 2 * ξ ^ 2) R ≤
          max (2 * (Fintype.card n : ℝ) * ξ ^ 2) R :=
      max_le_max_right R
        (mul_le_mul_of_nonneg_right (sq_sqrt_add_one_third_le_two_mul hn) hξpos.le)
    have hlog_le :
        Real.log (max ((Real.sqrt (Fintype.card n) + 1 / 3) ^ 2 * ξ ^ 2) R / ε) ≤
          Real.log (max (2 * (Fintype.card n : ℝ) * ξ ^ 2) R / ε) :=
      Real.log_le_log (div_pos hmax_pos hε) (div_le_div_of_nonneg_right hmax_le hε.le)
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)

/-- Polynomial iteration complexity of the full-Newton step infeasible interior-point method:
for `n ≥ 4`, full-row-rank `A`, `0 < ξ`, `0 < ε`, and primal–dual optimal solutions `(xStar, yStar,
sStar)` satisfying `‖(xStar, sStar)‖ ≤ ξ`, every iterate `k ≥ ⌈repairedIterBound A b c ξ ε⌉₊` with
`θ = 1 / (22 n)` has strictly positive `x^k > 0` and `s^k > 0` and is an `ε`-solution of `(P)` and
`(D)`. -/
theorem algState_isEpsSolution_of_ge_ceil [Fintype m] [Fintype n] (hn : 4 ≤ Fintype.card n)
    {A : Matrix m n ℝ} {b : m → ℝ} {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ} {ξ ε : ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ) (hε : 0 < ε)
    (hxStar : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hdStar : IsDualSlackOptimal A b c yStar sStar)
    (hbox : ‖(xStar, sStar)‖ ≤ ξ)
    {k : ℕ} (hk : Nat.ceil (repairedIterBound A b c ξ ε) ≤ k) :
    let θ := 1 / (22 * (Fintype.card n : ℝ))
    let st := algState A b c ξ θ k
    (∀ j, 0 < st.x j) ∧ (∀ j, 0 < st.s j) ∧ IsEpsSolution A b c ε st.x st.y st.s := by
  dsimp only
  let θ : ℝ := 1 / (22 * (Fintype.card n : ℝ))
  let st := algState A b c ξ θ k
  have hn4 : (4 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hn
  have h22n_pos : 0 < 22 * (Fintype.card n : ℝ) := by positivity
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by
    dsimp [θ]
    rw [div_lt_one h22n_pos]
    linarith
  have hinv := algState_invariant hn hA hξ hxStar hdStar hbox k
  have hxPos : ∀ j, 0 < st.x j := hinv.1.pos
  have hsPos : ∀ j, 0 < st.s j := hinv.2.1.pos
  let M₀ : ℝ := max ((Real.sqrt (Fintype.card n) + 1 / 3) ^ 2 * ξ ^ 2)
    (max (Optimization.InteriorPoint.vecNorm (rB0 A b ξ))
      (Optimization.InteriorPoint.vecNorm (rC0 c ξ)))
  have hM₀_pos : 0 < M₀ :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hbound_le_k : 22 * (Fintype.card n : ℝ) * Real.log (M₀ / ε) ≤ (k : ℝ) := by
    have hceil : repairedIterBound A b c ξ ε ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
    rwa [repairedIterBound_def] at hceil
  have hlog_le : Real.log (M₀ / ε) ≤ (k : ℝ) * θ := by
    have hmul := mul_le_mul_of_nonneg_right hbound_le_k hθ_pos.le
    have hcancel : 22 * (Fintype.card n : ℝ) * Real.log (M₀ / ε) * θ = Real.log (M₀ / ε) := by
      dsimp [θ]
      have hne : 22 * (Fintype.card n : ℝ) ≠ 0 := h22n_pos.ne'
      field_simp
    rwa [hcancel] at hmul
  have hneg_log : -(k : ℝ) * θ ≤ Real.log (ε / M₀) := by
    have hinv_log : -Real.log (M₀ / ε) = Real.log (ε / M₀) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hpow_le_exp : (1 - θ) ^ k ≤ Real.exp (-(k : ℝ) * θ) := by
    have h1 : 1 - θ ≤ Real.exp (-θ) := by
      linarith [Real.add_one_le_exp (-θ)]
    have h2 : (1 - θ) ^ k ≤ Real.exp (-θ) ^ k :=
      pow_le_pow_left₀ (sub_nonneg.mpr hθ1.le) h1 k
    have hexp_pow : Real.exp (-θ) ^ k = Real.exp (-(k : ℝ) * θ) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    exact h2.trans_eq hexp_pow
  have hpow_le_div : (1 - θ) ^ k ≤ ε / M₀ :=
    hpow_le_exp.trans
      ((Real.exp_le_exp.mpr hneg_log).trans_eq (Real.exp_log (div_pos hε hM₀_pos)))
  have hdecay_le_eps : (1 - θ) ^ k * M₀ ≤ ε :=
    (le_div_iff₀ hM₀_pos).mp hpow_le_div
  have hpow_nonneg : 0 ≤ (1 - θ) ^ k := pow_nonneg (sub_nonneg.mpr hθ1.le) k
  refine ⟨hxPos, hsPos, ?_⟩
  rw [isEpsSolution_iff, residualGapMax_le_iff]
  refine ⟨fun j ↦ (hxPos j).le, fun j ↦ (hsPos j).le, ?_, ?_, ?_⟩
  · exact (algState_dotProduct_le hn hA hξ hxStar hdStar hbox k).trans
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) hpow_nonneg).trans hdecay_le_eps)
  · rw [algState_primalResidual_norm_eq hn hA hξ hxStar hdStar hbox k]
    have hleM : Optimization.InteriorPoint.vecNorm (rB0 A b ξ) ≤ M₀ :=
      (le_max_left _ _).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left hleM hpow_nonneg).trans hdecay_le_eps
  · rw [algState_dualResidual_norm_eq hn hA hξ hxStar hdStar hbox k]
    have hleM : Optimization.InteriorPoint.vecNorm (rC0 c ξ) ≤ M₀ :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left hleM hpow_nonneg).trans hdecay_le_eps

/-- Existence of an `ε`-solution iterate within at most `⌈repairedIterBound A b c ξ ε⌉₊` main
iterations of the full-Newton step infeasible interior-point method. -/
theorem exists_algState_isEpsSolution_le_ceil [Fintype m] [Fintype n] (hn : 4 ≤ Fintype.card n)
    {A : Matrix m n ℝ} {b : m → ℝ} {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ} {ξ ε : ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ) (hε : 0 < ε)
    (hxStar : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hdStar : IsDualSlackOptimal A b c yStar sStar)
    (hbox : ‖(xStar, sStar)‖ ≤ ξ) :
    let θ := 1 / (22 * (Fintype.card n : ℝ))
    ∃ k ≤ Nat.ceil (repairedIterBound A b c ξ ε),
      IsEpsSolution A b c ε (algState A b c ξ θ k).x (algState A b c ξ θ k).y
        (algState A b c ξ θ k).s :=
  ⟨Nat.ceil (repairedIterBound A b c ξ ε), le_rfl,
    (algState_isEpsSolution_of_ge_ceil hn hA hξ hε hxStar hdStar hbox le_rfl).2.2⟩

/-- Polynomial iteration complexity corollary using the simplified `2 n ξ²` numerator: every
iterate `k ≥ ⌈twoNIterBound A b c ξ ε⌉₊` has strictly positive `x^k > 0` and `s^k > 0` and is an
`ε`-solution of `(P)` and `(D)`. -/
theorem algState_isEpsSolution_of_ge_ceil_twoN [Fintype m] [Fintype n] (hn : 4 ≤ Fintype.card n)
    {A : Matrix m n ℝ} {b : m → ℝ} {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ} {ξ ε : ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ) (hε : 0 < ε)
    (hxStar : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hdStar : IsDualSlackOptimal A b c yStar sStar)
    (hbox : ‖(xStar, sStar)‖ ≤ ξ)
    {k : ℕ} (hk : Nat.ceil (twoNIterBound A b c ξ ε) ≤ k) :
    let θ := 1 / (22 * (Fintype.card n : ℝ))
    let st := algState A b c ξ θ k
    (∀ j, 0 < st.x j) ∧ (∀ j, 0 < st.s j) ∧ IsEpsSolution A b c ε st.x st.y st.s :=
  algState_isEpsSolution_of_ge_ceil hn hA hξ hε hxStar hdStar hbox
    ((Nat.ceil_mono (repairedIterBound_le_twoNIterBound A b c ξ hn hε)).trans hk)

/-- Existential-witness phrasing of the polynomial iteration complexity theorem (Theorem 5,
`main.tex:505–512`): if
`(P)` and `(D)` admit primal–dual optimal solutions `(xStar, yStar, sStar)` with
`‖(xStar, sStar)‖ ≤ ξ`, then every iterate `k ≥ ⌈repairedIterBound A b c ξ ε⌉₊` with
`θ = 1 / (22 n)` is strictly positive and an `ε`-solution. -/
theorem algState_isEpsSolution_of_feasible [Fintype m] [Fintype n] (hn : 4 ≤ Fintype.card n)
    {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {ξ ε : ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ) (hε : 0 < ε)
    (hbox : ∃ xStar yStar sStar,
      LinearProgramming.IsPrimalOptimal A b c xStar ∧
        IsDualSlackOptimal A b c yStar sStar ∧ ‖(xStar, sStar)‖ ≤ ξ)
    {k : ℕ} (hk : Nat.ceil (repairedIterBound A b c ξ ε) ≤ k) :
    let θ := 1 / (22 * (Fintype.card n : ℝ))
    let st := algState A b c ξ θ k
    (∀ j, 0 < st.x j) ∧ (∀ j, 0 < st.s j) ∧ IsEpsSolution A b c ε st.x st.y st.s := by
  obtain ⟨xStar, yStar, sStar, hxStar, hdStar, hnorm⟩ := hbox
  exact algState_isEpsSolution_of_ge_ceil hn hA hξ hε hxStar hdStar hnorm hk

/-- First iteration index `k : ℕ` at which the `while`-loop stopping criterion
`residualGapMax A b c st.x st.y st.s ≤ ε` of Algorithm 1 holds (totalized to `0` when no
such iterate exists). -/
@[expose]
noncomputable def algStopIter [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (ξ θ ε : ℝ) : ℕ :=
  @dite _
    (∃ k : ℕ, residualGapMax A b c (algState A b c ξ θ k).x
      (algState A b c ξ θ k).y (algState A b c ξ θ k).s ≤ ε)
    (Classical.propDecidable _) (fun h ↦ Nat.find h) (fun _ ↦ 0)

/-- Definitional unfolding of `algStopIter`. -/
theorem algStopIter_def [Fintype m] [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (c : n → ℝ) (ξ θ ε : ℝ) :
    algStopIter A b c ξ θ ε =
      @dite _
        (∃ k : ℕ, residualGapMax A b c (algState A b c ξ θ k).x
          (algState A b c ξ θ k).y (algState A b c ξ θ k).s ≤ ε)
        (Classical.propDecidable _) (fun h ↦ Nat.find h) (fun _ ↦ 0) := rfl

/-- Sharp upper bound `algStopIter ≤ ⌈repairedIterBound A b c ξ ε⌉₊` on the Algorithm 1
`while`-loop stopping iteration for `n ≥ 4`. -/
theorem algStopIter_le_ceil [Fintype m] [Fintype n] (hn : 4 ≤ Fintype.card n)
    {A : Matrix m n ℝ} {b : m → ℝ} {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ} {ξ ε : ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ) (hε : 0 < ε)
    (hxStar : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hdStar : IsDualSlackOptimal A b c yStar sStar)
    (hbox : ‖(xStar, sStar)‖ ≤ ξ) :
    algStopIter A b c ξ (1 / (22 * (Fintype.card n : ℝ))) ε ≤
      Nat.ceil (repairedIterBound A b c ξ ε) := by
  obtain ⟨k, hkLe, hkEps⟩ :=
    exists_algState_isEpsSolution_le_ceil hn hA hξ hε hxStar hdStar hbox
  have hkGap :
      residualGapMax A b c
        (algState A b c ξ (1 / (22 * (Fintype.card n : ℝ))) k).x
        (algState A b c ξ (1 / (22 * (Fintype.card n : ℝ))) k).y
        (algState A b c ξ (1 / (22 * (Fintype.card n : ℝ))) k).s ≤ ε :=
    (isEpsSolution_iff.mp hkEps).2.2
  have hex :
      ∃ k : ℕ, residualGapMax A b c
        (algState A b c ξ (1 / (22 * (Fintype.card n : ℝ))) k).x
        (algState A b c ξ (1 / (22 * (Fintype.card n : ℝ))) k).y
        (algState A b c ξ (1 / (22 * (Fintype.card n : ℝ))) k).s ≤ ε := ⟨k, hkGap⟩
  rw [algStopIter_def]
  split_ifs
  exact (Nat.find_min' hex hkGap).trans hkLe

/-- Simplified upper bound `algStopIter ≤ ⌈twoNIterBound A b c ξ ε⌉₊` on the Algorithm 1
`while`-loop stopping iteration for `n ≥ 4`. -/
theorem algStopIter_le_ceil_twoN [Fintype m] [Fintype n] (hn : 4 ≤ Fintype.card n)
    {A : Matrix m n ℝ} {b : m → ℝ} {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ} {ξ ε : ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ) (hε : 0 < ε)
    (hxStar : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hdStar : IsDualSlackOptimal A b c yStar sStar)
    (hbox : ‖(xStar, sStar)‖ ≤ ξ) :
    algStopIter A b c ξ (1 / (22 * (Fintype.card n : ℝ))) ε ≤
      Nat.ceil (twoNIterBound A b c ξ ε) :=
  (algStopIter_le_ceil hn hA hξ hε hxStar hdStar hbox).trans
    (Nat.ceil_mono (repairedIterBound_le_twoNIterBound A b c ξ hn hε))

/-- Soundness at termination of Algorithm 1: at `k = algStopIter A b c ξ θ ε` with
`θ = 1 / (22 n)`, the iterate `st` satisfies `st.x > 0`, `st.s > 0`, and
`IsEpsSolution A b c ε st.x st.y st.s`. -/
theorem algState_algStopIter_isEpsSolution [Fintype m] [Fintype n] (hn : 4 ≤ Fintype.card n)
    {A : Matrix m n ℝ} {b : m → ℝ} {c xStar : n → ℝ} {yStar : m → ℝ} {sStar : n → ℝ} {ξ ε : ℝ}
    (hA : A.HasFullRowRank) (hξ : 0 < ξ) (hε : 0 < ε)
    (hxStar : LinearProgramming.IsPrimalOptimal A b c xStar)
    (hdStar : IsDualSlackOptimal A b c yStar sStar)
    (hbox : ‖(xStar, sStar)‖ ≤ ξ) :
    let θ := 1 / (22 * (Fintype.card n : ℝ))
    let st := algState A b c ξ θ (algStopIter A b c ξ θ ε)
    (∀ j, 0 < st.x j) ∧ (∀ j, 0 < st.s j) ∧ IsEpsSolution A b c ε st.x st.y st.s := by
  dsimp only
  let θ : ℝ := 1 / (22 * (Fintype.card n : ℝ))
  let kStop : ℕ := algStopIter A b c ξ θ ε
  have hinv := algState_invariant hn hA hξ hxStar hdStar hbox kStop
  have hxPos : ∀ j, 0 < (algState A b c ξ θ kStop).x j := hinv.1.pos
  have hsPos : ∀ j, 0 < (algState A b c ξ θ kStop).s j := hinv.2.1.pos
  obtain ⟨k, _, hkEps⟩ :=
    exists_algState_isEpsSolution_le_ceil hn hA hξ hε hxStar hdStar hbox
  have hex :
      ∃ k : ℕ, residualGapMax A b c (algState A b c ξ θ k).x
        (algState A b c ξ θ k).y (algState A b c ξ θ k).s ≤ ε :=
    ⟨k, (isEpsSolution_iff.mp hkEps).2.2⟩
  have hGap :
      residualGapMax A b c (algState A b c ξ θ kStop).x
        (algState A b c ξ θ kStop).y (algState A b c ξ θ kStop).s ≤ ε := by
    dsimp only [kStop]
    rw [algStopIter_def]
    split_ifs
    exact Nat.find_spec hex
  refine ⟨hxPos, hsPos, ?_⟩
  rw [isEpsSolution_iff]
  exact ⟨fun j ↦ (hxPos j).le, fun j ↦ (hsPos j).le, hGap⟩

/-- Concrete separation between the true stopping iteration `algStopIter` and the unadjusted
bound `⌈paperIterBound⌉₊`: on the `m = 1, n = 4` instance of
`counterexample_paperIterBound_fin4_gt_one` (`ε = 7909 / 2000`), Algorithm 1 terminates at a
step strictly exceeding `⌈paperIterBound A b c ξ ε⌉₊ = 2`. -/
theorem algStopIter_gt_paperIterBound_fin4 :
    let A : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let b : Fin 1 → ℝ := fun _ ↦ (4 : ℝ)
    let c : Fin 4 → ℝ := fun _ ↦ (1 : ℝ)
    let ξ : ℝ := (1 : ℝ)
    let ε : ℝ := (7909 / 2000 : ℝ)
    let θ : ℝ := (1 / (22 * (Fintype.card (Fin 4) : ℝ)))
    Nat.ceil (paperIterBound A b c ξ ε) = 2 ∧
      Nat.ceil (paperIterBound A b c ξ ε) < algStopIter A b c ξ θ ε := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let b : Fin 1 → ℝ := fun _ ↦ (4 : ℝ)
  let c : Fin 4 → ℝ := fun _ ↦ (1 : ℝ)
  let ξ : ℝ := (1 : ℝ)
  let ε : ℝ := (7909 / 2000 : ℝ)
  let θ : ℝ := (1 / (22 * (Fintype.card (Fin 4) : ℝ)))
  have hc := counterexample_paperIterBound_fin4_gt_one
  dsimp only at hc
  obtain ⟨hCard, hRank, hξ, hε, _, _, hxOpt, hsOpt, hNorm, _, _, _, hCeil, hFail⟩ := hc
  obtain ⟨k, _, hkEps⟩ :=
    exists_algState_isEpsSolution_le_ceil hCard hRank hξ hε hxOpt hsOpt hNorm
  have hex :
      ∃ k : ℕ, residualGapMax A b c (algState A b c ξ θ k).x
        (algState A b c ξ θ k).y (algState A b c ξ θ k).s ≤ ε :=
    ⟨k, (isEpsSolution_iff.mp hkEps).2.2⟩
  have hStopGap :
      residualGapMax A b c (algState A b c ξ θ (algStopIter A b c ξ θ ε)).x
        (algState A b c ξ θ (algStopIter A b c ξ θ ε)).y
        (algState A b c ξ θ (algStopIter A b c ξ θ ε)).s ≤ ε := by
    rw [algStopIter_def]
    split_ifs
    exact Nat.find_spec hex
  refine ⟨hCeil, ?_⟩
  by_contra hle
  push Not at hle
  have hCast : ((algStopIter A b c ξ θ ε : ℕ) : ℝ) ≤ (Nat.ceil (paperIterBound A b c ξ ε) : ℕ) :=
    Nat.cast_le.mpr hle
  have hDotGt : ε < (algState A b c ξ θ (algStopIter A b c ξ θ ε)).x ⬝ᵥ
      (algState A b c ξ θ (algStopIter A b c ξ θ ε)).s :=
    (hFail (algStopIter A b c ξ θ ε) hCast).1
  have hDotLe : (algState A b c ξ θ (algStopIter A b c ξ θ ε)).x ⬝ᵥ
      (algState A b c ξ θ (algStopIter A b c ξ θ ε)).s ≤ ε :=
    (residualGapMax_le_iff.mp hStopGap).1
  linarith

end ComplexityBounds

/-! ### 3. Non-Degenerate Infeasible-Start Intended-Domain Witness -/

section InfeasibleStartWitness

/-- Concrete non-square `m = 2, n = 4` full-row-rank linear program whose canonical starting point
`(initX ξ, initY, initS ξ)` is genuinely primal and dual infeasible (`rB0 A b ξ ≠ 0` and
`rC0 c ξ ≠ 0`), satisfying all optimality and box-bound assumptions and reaching a strictly
positive `ε`-solution at iterate `k = ⌈repairedIterBound A b c ξ ε⌉₊`. -/
theorem exists_infeasible_start_epsSolution_fin2_fin4 :
    ∃ (A : Matrix (Fin 2) (Fin 4) ℝ) (b : Fin 2 → ℝ) (c xStar : Fin 4 → ℝ)
      (yStar : Fin 2 → ℝ) (sStar : Fin 4 → ℝ) (ξ ε : ℝ),
      A.HasFullRowRank ∧ 0 < ξ ∧ 0 < ε ∧
        rB0 A b ξ ≠ 0 ∧ rC0 c ξ ≠ 0 ∧
        LinearProgramming.IsPrimalOptimal A b c xStar ∧
        IsDualSlackOptimal A b c yStar sStar ∧
        ‖(xStar, sStar)‖ ≤ ξ ∧
        let θ := 1 / (22 * (Fintype.card (Fin 4) : ℝ))
        let k := Nat.ceil (repairedIterBound A b c ξ ε)
        (∀ j, 0 < (algState A b c ξ θ k).x j) ∧
          (∀ j, 0 < (algState A b c ξ θ k).s j) ∧
          IsEpsSolution A b c ε (algState A b c ξ θ k).x (algState A b c ξ θ k).y
            (algState A b c ξ θ k).s := by
  let A : Matrix (Fin 2) (Fin 4) ℝ :=
    Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) % 2 then 1 else 0
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let c : Fin 4 → ℝ := fun j ↦ if (j : ℕ) < 2 then 1 else 3
  let ξ : ℝ := 2
  let ε : ℝ := 1 / 100
  let xStar : Fin 4 → ℝ := fun j ↦ if (j : ℕ) = 0 then 1 else if (j : ℕ) = 1 then 2 else 0
  let yStar : Fin 2 → ℝ := fun _ ↦ 1
  let sStar : Fin 4 → ℝ := fun j ↦ if (j : ℕ) < 2 then 0 else 2
  have hA : A.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro v
    refine ⟨fun j ↦ if (j : ℕ) = 0 then v 0 else if (j : ℕ) = 1 then v 1 else 0, ?_⟩
    ext i
    rcases i with ⟨_ | _ | i, hi⟩
    · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · omega
  have hξ : 0 < ξ := by norm_num [ξ]
  have hε : 0 < ε := by norm_num [ε]
  have hrB0 : rB0 A b ξ ≠ 0 := by
    intro h0
    have hi := congrFun h0 0
    rw [rB0_apply, Pi.zero_apply] at hi
    simp only [A, b, ξ, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
      initX_apply] at hi
    norm_num at hi
  have hrC0 : rC0 c ξ ≠ 0 := by
    intro h0
    have hj := congrFun h0 0
    rw [rC0_apply, Pi.zero_apply] at hj
    norm_num [c, ξ] at hj
  have hxMul : A *ᵥ xStar = b := by
    ext i
    rcases i with ⟨_ | _ | i, hi⟩
    · simp [A, b, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · simp [A, b, xStar, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    · omega
  have hxNonneg : ∀ j : Fin 4, 0 ≤ xStar j := fun j ↦ by
    dsimp [xStar]
    split_ifs <;> norm_num
  have hxFeas : LinearProgramming.IsPrimalFeasible A b xStar :=
    LinearProgramming.isPrimalFeasible_iff.mpr ⟨hxMul, hxNonneg⟩
  have hyMul : Aᵀ *ᵥ yStar = fun _ ↦ 1 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;> norm_num [A, yStar]
    omega
  have hDualSlackEq : sStar = LinearProgramming.dualSlack A c yStar := by
    ext j
    rw [LinearProgramming.dualSlack_apply, hyMul]
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;> norm_num [c, sStar]
  have hsNonneg : ∀ j : Fin 4, 0 ≤ sStar j := fun j ↦ by
    dsimp [sStar]
    split_ifs <;> norm_num
  have hsFeas : IsDualSlackFeasible A c yStar sStar := by
    rw [isDualSlackFeasible_iff_isDualFeasible,
      LinearProgramming.isDualFeasible_iff_dualSlack_nonneg]
    exact ⟨hDualSlackEq, hDualSlackEq ▸ hsNonneg⟩
  have hyFeas : LinearProgramming.IsDualFeasible A c yStar :=
    (isDualSlackFeasible_iff_isDualFeasible.mp hsFeas).2
  have hCS : ∀ j : Fin 4, LinearProgramming.dualSlack A c yStar j * xStar j = 0 := fun j ↦ by
    rw [← hDualSlackEq]
    rcases j with ⟨_ | _ | _ | _ | j, hj⟩ <;> norm_num [sStar, xStar]
  have hxOpt : LinearProgramming.IsPrimalOptimal A b c xStar :=
    LinearProgramming.isPrimalOptimal_of_complementary_slackness hxFeas hyFeas hCS
  have hyOpt : LinearProgramming.IsDualOptimal A b c yStar :=
    LinearProgramming.isDualOptimal_of_complementary_slackness hxFeas hyFeas hCS
  have hdOpt : IsDualSlackOptimal A b c yStar sStar :=
    isDualSlackOptimal_iff_isDualOptimal.mpr ⟨hDualSlackEq, hyOpt⟩
  have hbox : ‖(xStar, sStar)‖ ≤ ξ := by
    rw [norm_pair_le_iff_box hξ.le hxFeas hsFeas]
    refine ⟨fun j ↦ ⟨hxNonneg j, ?_⟩, fun j ↦ ⟨hsNonneg j, ?_⟩⟩
    · dsimp [xStar, ξ]; split_ifs <;> norm_num
    · dsimp [sStar, ξ]; split_ifs <;> norm_num
  have hCard : 4 ≤ Fintype.card (Fin 4) := by simp
  exact ⟨A, b, c, xStar, yStar, sStar, ξ, ε, hA, hξ, hε, hrB0, hrC0, hxOpt, hdOpt, hbox,
    algState_isEpsSolution_of_ge_ceil hCard hA hξ hε hxOpt hdOpt hbox le_rfl⟩

end InfeasibleStartWitness

end Papers.arxiv_2102_07223

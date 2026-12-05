module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Bai, Yuxue Ma, Hao Sun, Miao
   Zhang, "Iteration complexity analysis of a partial LQP-based alternating direction method of
   multipliers", arXiv:2103.16752, https://arxiv.org/abs/2103.16752. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16752.LowerBound
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Positivity

/-!
# Global Convergence and Sublinear Convergence Rates (`arXiv:2103.16752` §3.3)

Establishes the Lyapunov contraction corollary, global convergence of the iterate sequence
`\{\mathbf{w}^k\}` to a saddle point `\mathbf{w}^\infty \in \mathcal{W}^*`, ergodic `O(1/T)`
variational inequality and objective/feasibility convergence rates, and nonergodic `O(1/k)`
primal residual convergence rate for `ADMM-LQP`.

## Main declarations

- `lyapunov_contraction_and_telescoping`: Lyapunov contraction and telescoping variational
  inequalities (`Corollary 3.1`).
- `global_convergence`: residual convergence to zero, optimality of all accumulation points,
  and full-sequence convergence to a solution `\mathbf{w}^\infty \in \mathcal{W}^*`
  (`Theorem 4`).
- `ergodicAvg`, `ergodic_convergence_rate`: `O(1/T)` ergodic variational inequality rate
  (`Theorem 5`).
- `ergodic_obj_feasibility_rate`: `O(1/T)` objective value and feasibility residual bounds
  (`Remark 2`).
- `nonergodic_convergence_rate`: `O(1/k)` nonergodic primal step-size bound
  (`Theorem 6`).

## Source correspondence

- `main.tex` Section 3.3.

## Formalization notes

- Corollary 3.1 and Theorem 5 require
  `k \ge 1` and `\kappa \ge 1` (rather than `k = 0` and `\kappa = 0`) because they invoke
  Theorem 3, which relies on the `y`-subproblem optimality at iteration `k - 1`.
-/

namespace Papers.arxiv_2103_16752

open scoped InnerProductSpace Matrix
open Filter Topology

public section

private lemma inner_toEuclideanLin_transpose_local {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin Mᵀ y) = inner ℝ (Matrix.toEuclideanLin M x) y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (Mᵀ *ᵥ y.ofLp) ⬝ᵥ x.ofLp = y.ofLp ⬝ᵥ (M *ᵥ x.ofLp)
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma inner_toEuclideanLin_transpose_left_local {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (Matrix.toEuclideanLin Mᵀ y) x = inner ℝ y (Matrix.toEuclideanLin M x) := by
  rw [real_inner_comm, inner_toEuclideanLin_transpose_local, real_inner_comm]

private lemma toEuclideanLin_mul_apply_local {n k d : ℕ}
    (M : Matrix (Fin n) (Fin k) ℝ) (N : Matrix (Fin k) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M * N) x = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N x) := by
  ext i
  change ((M * N) *ᵥ x.ofLp) i = (M *ᵥ (N *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_transpose_conv {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin Mᵀ y) = inner ℝ (Matrix.toEuclideanLin M x) y :=
  inner_toEuclideanLin_transpose_local M x y

private lemma continuous_opN {p n d : ℕ} {m : Fin p → ℕ} (r : Fin p → ℝ) (μ : ℝ) :
    Continuous (opN (n := n) (d := d) (m := m) r μ) :=
  (opN (n := n) (d := d) (m := m) r μ).continuous_of_finiteDimensional

private lemma continuous_opQ {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α : ℝ) :
    Continuous (opQ A B r μ β α) :=
  (opQ A B r μ β α).continuous_of_finiteDimensional

private lemma continuous_opH {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) :
    Continuous (opH A B r μ β α τ) :=
  (opH A B r μ β α τ).continuous_of_finiteDimensional

private lemma opH_coercive_of_sub1 {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    (hA_inj : ∀ i : Fin p, Function.Injective (Matrix.toEuclideanLin (A i)))
    (hB_inj : Function.Injective (Matrix.toEuclideanLin B))
    {r : Fin p → ℝ} {μ γ β α τ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr_bound : ∀ i : Fin p,
      γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hα : α < 1) (hat : 0 < α + τ) :
    ∃ cH : ℝ, 0 < cH ∧ ∀ w : VarW p n d m,
      cH * normSqW w ≤ innerW w (opH A B r μ β α τ w) := by
  cases p with
  | zero =>
    have hγ1 : (((0 : ℕ) : ℝ) - 1) / (1 + μ) < (1 : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]
      simp only [Nat.cast_zero]
      linarith
    exact opH_coercive hA_inj hB_inj hμ0 hγ1 hβ (fun i ↦ Fin.elim0 i) hα hat
  | succ m0 =>
    have hγ_H : (((m0 + 1 : ℕ) : ℝ) - 1) / (1 + μ) < γ := by
      refine lt_of_le_of_lt (div_le_div_of_nonneg_left ?_ (by linarith) (by linarith)) hγ
      push_cast
      linarith
    exact opH_coercive hA_inj hB_inj hμ0 hγ_H hβ hr_bound hα hat

/-- Lyapunov contraction and telescoping variational inequalities for `ADMM-LQP`
(`Corollary 3.1`). Holds for `k \ge 1`. -/
theorem lyapunov_contraction_and_telescoping {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ γ β α τ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr_bound : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hK : (α, τ) ∈ stepsizeRegionK)
    (iter : AdmmLqpIterates A B b f g Y r μ β α τ) :
    ∃ ξ₁ ξ₂ ξ₃ : ℝ, 0 < ξ₁ ∧ 0 < ξ₂ ∧ 0 ≤ ξ₃ ∧
      (∀ k : ℕ, 1 ≤ k → ∀ wStar : VarW p n d m, IsVISol A B b f g Y wStar →
        innerW (iter.w (k + 1) - wStar) (opH A B r μ β α τ (iter.w (k + 1) - wStar)) +
          ξ₃ * ‖resE A B b iter.w (k + 1)‖ ^ 2 ≤
        innerW (iter.w k - wStar) (opH A B r μ β α τ (iter.w k - wStar)) +
          ξ₃ * ‖resE A B b iter.w k‖ ^ 2 -
          ξ₁ * (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2) -
          ξ₂ * ‖resE A B b iter.w (k + 1)‖ ^ 2) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ w ∈ feasibleSet m Y,
        (1 / 2 : ℝ) *
            (innerW (w - iter.w (k + 1)) (opH A B r μ β α τ (w - iter.w (k + 1))) +
              ξ₃ * ‖resE A B b iter.w (k + 1)‖ ^ 2) -
          (1 / 2 : ℝ) *
            (innerW (w - iter.w k) (opH A B r μ β α τ (w - iter.w k)) +
              ξ₃ * ‖resE A B b iter.w k‖ ^ 2) ≤
        thetaObj f g w - thetaObj f g (wTilde A B b β iter.w k) +
          innerW (w - wTilde A B b β iter.w k) (viOp A B b w)) := by
  obtain ⟨_, _, hat, _⟩ := mem_stepsizeRegionK_iff.mp hK
  obtain ⟨ξ₁, ξ₂, ξ₃, hξ₁, hξ₂, hξ₃, hG⟩ :=
    quadFormG_lower_bound hμ0 hμ1 hγ hβ hr_bound hK iter
  refine ⟨ξ₁, ξ₂, ξ₃, hξ₁, hξ₂, hξ₃, ?_, ?_⟩
  · intro k hk wStar hwStar
    have hcontr := contraction_ineq hr hμ0 (ne_of_gt hβ) (ne_of_gt hat) iter k hwStar
    have hlb := hG k hk
    linarith
  · intro k hk w hw
    have hdesc := basic_descent_ineq hr hμ0 (ne_of_gt hβ) (ne_of_gt hat) iter k hw
    have hlb := hG k hk
    have hnonneg :
        0 ≤ ξ₁ * (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2) +
          ξ₂ * ‖resE A B b iter.w (k + 1)‖ ^ 2 := by
      have : 0 ≤ ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      positivity
    linarith

/-- Global convergence of `ADMM-LQP` (`Theorem 4`):
(i) consecutive primal differences `A_i(x_i^k - x_i^{k+1})` and primal feasibility residuals
`A\mathbf{x}^{k+1} + By^{k+1} - b` converge to zero;
(ii) every accumulation point of `\{\mathbf{w}^k\}` solves `\mathrm{VI}(\Theta, \mathcal{J},
  \mathcal{W})`;
(iii) the full sequence `\{\mathbf{w}^k\}` converges to a solution `\mathbf{w}^\infty \in
  \mathcal{W}^*`. -/
theorem global_convergence {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    (hA_inj : ∀ i : Fin p, Function.Injective (Matrix.toEuclideanLin (A i)))
    (hB_inj : Function.Injective (Matrix.toEuclideanLin B))
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hY_closed : IsClosed Y)
    (hf_lsc : ∀ i : Fin p, LowerSemicontinuousOn (f i) (nonnegOrthant (m i)))
    (hg_lsc : LowerSemicontinuousOn g Y)
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ γ β α τ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr_bound : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hK : (α, τ) ∈ stepsizeRegionK)
    (hsol_ne : ∃ wStar : VarW p n d m, IsVISol A B b f g Y wStar)
    (iter : AdmmLqpIterates A B b f g Y r μ β α τ) :
    (Tendsto (fun k : ℕ ↦
        ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((iter.w k).1 i - (iter.w (k + 1)).1 i)‖ ^ 2)
      atTop (nhds 0) ∧
      Tendsto (fun k : ℕ ↦
        ‖blockMul A (iter.w (k + 1)).1 + Matrix.toEuclideanLin B (iter.w (k + 1)).2.1 - b‖ ^ 2)
      atTop (nhds 0)) ∧
    (∀ wHat : VarW p n d m, MapClusterPt wHat atTop iter.w → IsVISol A B b f g Y wHat) ∧
    (∃ wInf : VarW p n d m, IsVISol A B b f g Y wInf ∧ Tendsto iter.w atTop (nhds wInf)) := by
  obtain ⟨_, hα_lt, hat, _⟩ := mem_stepsizeRegionK_iff.mp hK
  obtain ⟨cH, hcH_pos, hcH⟩ :=
    opH_coercive_of_sub1 hA_inj hB_inj hμ0 hμ1 hγ hβ hr_bound hα_lt hat
  obtain ⟨ξ₁, ξ₂, ξ₃, hξ₁, hξ₂, hξ₃, hlyap, _⟩ :=
    lyapunov_contraction_and_telescoping hr hμ0 hμ1 hγ hβ hr_bound hK iter
  obtain ⟨wStar0, hwStar0⟩ := hsol_ne
  let lyapFn : VarW p n d m → ℕ → ℝ := fun ws k ↦
    innerW (iter.w k - ws) (opH A B r μ β α τ (iter.w k - ws)) +
      ξ₃ * ‖resE A B b iter.w k‖ ^ 2
  have hlyap_nonneg : ∀ ws k, 0 ≤ lyapFn ws k := fun ws k ↦ by
    dsimp [lyapFn]
    have h1 : 0 ≤ innerW (iter.w k - ws) (opH A B r μ β α τ (iter.w k - ws)) :=
      le_trans (mul_nonneg (le_of_lt hcH_pos) (normSqW_nonneg _)) (hcH _)
    positivity
  let stepDec : ℕ → ℝ := fun k ↦
    ξ₁ * (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2) +
      ξ₂ * ‖resE A B b iter.w (k + 1)‖ ^ 2
  have hstepDec_nonneg : ∀ k, 0 ≤ stepDec k := fun k ↦ by
    dsimp [stepDec]
    have : 0 ≤ ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    positivity
  have hstep_le : ∀ ws, IsVISol A B b f g Y ws → ∀ k, 1 ≤ k →
      lyapFn ws (k + 1) + stepDec k ≤ lyapFn ws k := by
    intro ws hws k hk
    have h := hlyap k hk ws hws
    change (innerW (iter.w (k + 1) - ws) (opH A B r μ β α τ (iter.w (k + 1) - ws)) +
        ξ₃ * ‖resE A B b iter.w (k + 1)‖ ^ 2) +
      (ξ₁ * (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2) +
        ξ₂ * ‖resE A B b iter.w (k + 1)‖ ^ 2) ≤
      innerW (iter.w k - ws) (opH A B r μ β α τ (iter.w k - ws)) +
        ξ₃ * ‖resE A B b iter.w k‖ ^ 2
    linarith
  have h_sum_le : ∀ K : ℕ, ∑ k ∈ Finset.range K, stepDec (k + 1) ≤ lyapFn wStar0 1 := by
    intro K
    induction K with
    | zero => simp [hlyap_nonneg wStar0 1]
    | succ K ih =>
      have hind_strong : ∀ M : ℕ,
          (∑ k ∈ Finset.range M, stepDec (k + 1)) + lyapFn wStar0 (M + 1) ≤ lyapFn wStar0 1 := by
        intro M
        induction M with
        | zero => simp
        | succ M ihM =>
          rw [Finset.sum_range_succ]
          have hm := hstep_le wStar0 hwStar0 (M + 1) (by omega)
          linarith
      have hrec := hind_strong (K + 1)
      linarith [hlyap_nonneg wStar0 (K + 2)]
  have h_summable : Summable (fun k : ℕ ↦ stepDec (k + 1)) :=
    summable_of_sum_range_le (fun k ↦ hstepDec_nonneg (k + 1)) h_sum_le
  have h_stepDec_lim : Tendsto stepDec atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mp h_summable.tendsto_atTop_zero
  have h_part1_A : Tendsto (fun k : ℕ ↦
      ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((iter.w k).1 i - (iter.w (k + 1)).1 i)‖ ^ 2)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using h_stepDec_lim.div_const ξ₁)
      (fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    intro k
    dsimp only
    have hrew : (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((iter.w k).1 i - (iter.w (k +
      1)).1 i)‖ ^ 2) =
        ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : (iter.w k).1 i - (iter.w (k + 1)).1 i = -resExSucc iter.w k i := by
        simp [resExSucc_apply]
      rw [this, map_neg, norm_neg]
    rw [hrew, le_div_iff₀ hξ₁]
    have hnonneg2 : 0 ≤ ξ₂ * ‖resE A B b iter.w (k + 1)‖ ^ 2 := by positivity
    dsimp only [stepDec]
    linarith
  have h_part1_E : Tendsto (fun k : ℕ ↦
      ‖blockMul A (iter.w (k + 1)).1 + Matrix.toEuclideanLin B (iter.w (k + 1)).2.1 - b‖ ^ 2)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_div] using h_stepDec_lim.div_const ξ₂) (fun k ↦ sq_nonneg _) ?_
    intro k
    dsimp only
    rw [le_div_iff₀ hξ₂]
    have hnonneg1 : 0 ≤ ξ₁ * (∑ i : Fin p,
      ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2) := by
      have : 0 ≤ ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      positivity
    rw [← resE_def]
    dsimp only [stepDec]
    linarith
  have h_diff_zero : Tendsto (fun k : ℕ ↦ iter.w k - wTilde A B b β iter.w k) atTop (nhds 0) := by
    choose cA hcA_pos hcA using fun i ↦ injective_rect_coercive (A i) (hA_inj i)
    obtain ⟨cB, hcB_pos, hcB⟩ := injective_rect_coercive B hB_inj
    have hx_diff_zero : Tendsto (fun k : ℕ ↦ (iter.w k).1 -
      (wTilde A B b β iter.w k).1) atTop (nhds 0) := by
      rw [tendsto_pi_nhds]
      intro i
      simp only [Pi.sub_apply, Pi.zero_apply]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h_sq_zero : Tendsto (fun k : ℕ ↦ ‖(iter.w k).1 i - (wTilde A B b β iter.w k).1 i‖ ^ 2)
          atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [zero_div] using h_part1_A.div_const (cA i))
          (fun k ↦ sq_nonneg _) fun k ↦ ?_
        dsimp only
        rw [le_div_iff₀ (hcA_pos i)]
        have h1 := hcA i ((iter.w k).1 i - (iter.w (k + 1)).1 i)
        have h2 : ‖Matrix.toEuclideanLin (A i) ((iter.w k).1 i - (iter.w (k + 1)).1 i)‖ ^ 2 ≤
            ∑ j : Fin p, ‖Matrix.toEuclideanLin (A j) ((iter.w k).1 j - (iter.w (k +
              1)).1 j)‖ ^ 2 :=
          Finset.single_le_sum
            (f := fun j ↦ ‖Matrix.toEuclideanLin (A j) ((iter.w k).1 j - (iter.w (k + 1)).1 j)‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have h3 : (iter.w k).1 i - (wTilde A B b β iter.w k).1 i =
            (iter.w k).1 i - (iter.w (k + 1)).1 i := rfl
        rw [h3]
        linarith
      simpa using (Filter.Tendsto.sqrt h_sq_zero)
    have hE_norm_zero : Tendsto (fun k : ℕ ↦ ‖resE A B b iter.w k‖) atTop (nhds 0) := by
      have hE_succ : Tendsto (fun k : ℕ ↦ ‖resE A B b iter.w (k + 1)‖) atTop (nhds 0) := by
        simpa [resE_def] using Filter.Tendsto.sqrt h_part1_E
      exact (tendsto_add_atTop_iff_nat 1).mp hE_succ
    have hE_zero : Tendsto (fun k : ℕ ↦ resE A B b iter.w k) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hE_norm_zero
    have hlam_zero : Tendsto (fun k : ℕ ↦ (iter.w k).2.2 -
      (wTilde A B b β iter.w k).2.2) atTop (nhds 0) := by
      have heq : (fun k : ℕ ↦ (iter.w k).2.2 - (wTilde A B b β iter.w k).2.2) =
          fun k ↦ β • (resE A B b iter.w k -
            blockMul A ((iter.w k).1 - (wTilde A B b β iter.w k).1)) := by
        ext1 k
        simp only [wTilde_snd_snd, wTilde_fst, resE_def, blockMul_sub]
        module
      rw [heq]
      have hAx : Tendsto (fun k : ℕ ↦ blockMul A ((iter.w k).1 - (wTilde A B b β iter.w k).1))
          atTop (nhds 0) := by
        let blkLin : PrimalX p m →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
          { toFun := blockMul A
            map_add' := blockMul_add A
            map_smul' := fun c x ↦ by simp [blockMul_def, Finset.smul_sum, map_smul] }
        have hlin := blkLin.continuous_of_finiteDimensional.tendsto 0
        rw [map_zero] at hlin
        exact hlin.comp hx_diff_zero
      simpa using (tendsto_const_nhds (x := β)).smul (hE_zero.sub hAx)
    have hy_zero : Tendsto (fun k : ℕ ↦ (iter.w k).2.1 -
      (wTilde A B b β iter.w k).2.1) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hBy_zero : Tendsto (fun k : ℕ ↦ Matrix.toEuclideanLin B ((iter.w k).2.1 -
        (wTilde A B b β iter.w k).2.1))
          atTop (nhds 0) := by
        have heq : (fun k : ℕ ↦
            Matrix.toEuclideanLin B ((iter.w k).2.1 - (wTilde A B b β iter.w k).2.1)) =
            fun k ↦ β⁻¹ • ((iter.w k).2.2 - (wTilde A B b β iter.w k).2.2) -
              resE A B b iter.w (k + 1) := by
          ext1 k
          have h1 : (iter.w k).2.2 - (wTilde A B b β iter.w k).2.2 =
              β • (resE A B b iter.w (k + 1) -
                Matrix.toEuclideanLin B ((iter.w (k + 1)).2.1 - (iter.w k).2.1)) := by
            simp only [wTilde_snd_snd, resE_def, map_sub]
            module
          have h2 : (iter.w k).2.1 - (wTilde A B b β iter.w k).2.1 =
              -((iter.w (k + 1)).2.1 - (iter.w k).2.1) := by
            simp only [wTilde_snd_fst]
            abel
          rw [h1, h2, smul_smul, inv_mul_cancel₀ (ne_of_gt hβ), one_smul, map_neg]
          abel
        rw [heq]
        have hE_succ : Tendsto (fun k : ℕ ↦ resE A B b iter.w (k + 1)) atTop (nhds 0) :=
          hE_zero.comp (tendsto_add_atTop_nat 1)
        simpa using ((tendsto_const_nhds (x := β⁻¹)).smul hlam_zero).sub hE_succ
      have hBy_sq : Tendsto (fun k : ℕ ↦
          ‖Matrix.toEuclideanLin B ((iter.w k).2.1 - (wTilde A B b β iter.w k).2.1)‖ ^ 2)
          atTop (nhds 0) := by
        simpa only [zero_pow (by omega : 2 ≠ 0)] using
          (tendsto_zero_iff_norm_tendsto_zero.mp hBy_zero).pow 2
      have hy_sq : Tendsto (fun k : ℕ ↦ ‖(iter.w k).2.1 - (wTilde A B b β iter.w k).2.1‖ ^ 2)
          atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [zero_div] using hBy_sq.div_const cB)
          (fun k ↦ sq_nonneg _) fun k ↦ ?_
        dsimp only
        rw [le_div_iff₀ hcB_pos, mul_comm]
        exact hcB _
      simpa using Filter.Tendsto.sqrt hy_sq
    exact hx_diff_zero.prodMk_nhds (hy_zero.prodMk_nhds hlam_zero)
  have h_part2 : ∀ wHat : VarW p n d m,
    MapClusterPt wHat atTop iter.w → IsVISol A B b f g Y wHat := by
    intro wHat hcluster
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := subseq_tendsto_of_neBot hcluster
    have htilde_lim : Tendsto (fun j ↦ wTilde A B b β iter.w (φ j)) atTop (nhds wHat) := by
      have heq : (fun j ↦ wTilde A B b β iter.w (φ j)) =
          fun j ↦ iter.w (φ j) - (iter.w (φ j) - wTilde A B b β iter.w (φ j)) := by
        ext1 j; abel
      rw [heq]
      simpa using hφ_lim.sub (h_diff_zero.comp hφ_mono.tendsto_atTop)
    have h_feas_closed : IsClosed (feasibleSet (n := n) m Y) := by
      have h1 : IsClosed {w : VarW p n d m | ∀ i, w.1 i ∈ nonnegOrthant (m i)} := by
        have : {w : VarW p n d m | ∀ i, w.1 i ∈ nonnegOrthant (m i)} =
            ⋂ i : Fin p, {w : VarW p n d m | w.1 i ∈ nonnegOrthant (m i)} := by
          ext w; simp
        rw [this]
        exact isClosed_iInter fun i ↦ (isClosed_nonnegOrthant (m i)).preimage
          ((continuous_apply i : Continuous fun x : PrimalX p m ↦ x i).comp continuous_fst)
      have h2 : IsClosed {w : VarW p n d m | w.2.1 ∈ Y} :=
        hY_closed.preimage (continuous_fst.comp continuous_snd)
      exact h1.inter h2
    have hwHat_mem : wHat ∈ feasibleSet m Y :=
      h_feas_closed.mem_of_tendsto htilde_lim (Filter.Eventually.of_forall fun j ↦
        ⟨fun i ↦ posOrthant_subset_nonnegOrthant _ (iter.x_succ_pos (φ j) i),
          iter.y_succ_mem (φ j)⟩)
    rw [isVISol_iff]
    refine ⟨hwHat_mem, fun w hw ↦ ?_⟩
    have htheta_lsc : LowerSemicontinuousOn (thetaObj (n := n) f g) (feasibleSet m Y) :=
      lowerSemicontinuousOn_thetaObj hf_lsc hg_lsc
    let rhsSeq : ℕ → ℝ := fun j ↦
      thetaObj f g w +
        innerW (w - wTilde A B b β iter.w (φ j))
          (viOp A B b (wTilde A B b β iter.w (φ j)) +
            opQ A B r μ β α (wTilde A B b β iter.w (φ j) - iter.w (φ j))) +
        innerW (iter.w (φ j) - wTilde A B b β iter.w (φ j))
          (opN r μ (iter.w (φ j) - wTilde A B b β iter.w (φ j)))
    have hrhs_lim : Tendsto rhsSeq atTop
        (nhds (thetaObj f g w + innerW (w - wHat) (viOp A B b wHat))) := by
      have hvi_cont : Continuous (viOp A B b) := continuous_viOp A B b
      have hQ_cont : Continuous (opQ A B r μ β α) := continuous_opQ A B r μ β α
      have hN_cont := continuous_opN (n := n) (d := d) (m := m) r μ
      have hdiff_sub : Tendsto (fun j ↦ wTilde A B b β iter.w (φ j) -
        iter.w (φ j)) atTop (nhds 0) := by
        have heq : (fun j ↦ wTilde A B b β iter.w (φ j) - iter.w (φ j)) =
            fun j ↦ -(iter.w (φ j) - wTilde A B b β iter.w (φ j)) := by
          ext1 j; abel
        rw [heq]
        simpa using (h_diff_zero.comp hφ_mono.tendsto_atTop).neg
      have h1 : Tendsto (fun j ↦ innerW (w - wTilde A B b β iter.w (φ j))
          (viOp A B b (wTilde A B b β iter.w (φ j)) +
            opQ A B r μ β α (wTilde A B b β iter.w (φ j) - iter.w (φ j))))
          atTop (nhds (innerW (w - wHat) (viOp A B b wHat))) := by
        have harg1 := (tendsto_const_nhds (x := w)).sub htilde_lim
        have harg2 := (hvi_cont.tendsto wHat).comp htilde_lim |>.add ((hQ_cont.tendsto 0).comp
          hdiff_sub)
        rw [map_zero, add_zero] at harg2
        exact tendsto_innerW harg1 harg2
      have h2 : Tendsto (fun j ↦ innerW (iter.w (φ j) - wTilde A B b β iter.w (φ j))
          (opN r μ (iter.w (φ j) - wTilde A B b β iter.w (φ j))))
          atTop (nhds 0) := by
        have harg1 := h_diff_zero.comp hφ_mono.tendsto_atTop
        have harg2 := (hN_cont.tendsto 0).comp harg1
        rw [map_zero] at harg2
        simpa using tendsto_innerW harg1 harg2
      simpa [rhsSeq] using ((tendsto_const_nhds (x := thetaObj f g w)).add h1).add h2
    have h_theta_le : ∀ j, thetaObj f g (wTilde A B b β iter.w (φ j)) ≤ rhsSeq j := by
      intro j
      have hp := prediction_step_vi hr hμ0 (ne_of_gt hβ) iter (φ j) hw
      dsimp only [rhsSeq]
      linarith
    by_contra hlt
    push Not at hlt
    let L : ℝ := thetaObj f g w + innerW (w - wHat) (viOp A B b wHat)
    have hL_def : L = thetaObj f g w + innerW (w - wHat) (viOp A B b wHat) := rfl
    have hL_lt : L < thetaObj f g wHat := by linarith [hL_def, hlt]
    let mid : ℝ := (L + thetaObj f g wHat) / 2
    have hmid_def : mid = (L + thetaObj f g wHat) / 2 := rfl
    have hmid_gt : L < mid := by linarith [hmid_def, hL_lt]
    have hmid_lt : mid < thetaObj f g wHat := by linarith [hmid_def, hL_lt]
    have hev_le : ∀ᶠ j in atTop, thetaObj f g (wTilde A B b β iter.w (φ j)) ≤ mid := by
      filter_upwards [hrhs_lim.eventually (gt_mem_nhds hmid_gt)] with j hj
      exact le_trans (h_theta_le j) (le_of_lt hj)
    have htilde_within : Tendsto (fun j ↦ wTilde A B b β iter.w (φ j))
        atTop (nhdsWithin wHat (feasibleSet m Y)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htilde_lim
        (Filter.Eventually.of_forall fun j ↦
          ⟨fun i ↦ posOrthant_subset_nonnegOrthant _ (iter.x_succ_pos (φ j) i),
            iter.y_succ_mem (φ j)⟩)
    have hev_gt : ∀ᶠ j in atTop, mid < thetaObj f g (wTilde A B b β iter.w (φ j)) :=
      htilde_within.eventually (htheta_lsc wHat hwHat_mem mid hmid_lt)
    obtain ⟨j, hj1, hj2⟩ := (hev_le.and hev_gt).exists
    linarith
  have h_part3 : ∃ wInf : VarW p n d m, IsVISol A B b f g Y wInf ∧
    Tendsto iter.w atTop (nhds wInf) := by
    let R0 : ℝ := Real.sqrt (lyapFn wStar0 1 / cH) + 1
    have h_in_ball : ∀ k : ℕ, 1 ≤ k → iter.w k ∈ Metric.closedBall wStar0 R0 := by
      intro k hk
      have hlyap_k : lyapFn wStar0 k ≤ lyapFn wStar0 1 := by
        induction k, hk using Nat.le_induction with
        | base => exact le_rfl
        | succ m hm ih =>
          have hstep := hstep_le wStar0 hwStar0 m hm
          linarith [hstepDec_nonneg m]
      have hnorm_sq : cH * ‖iter.w k - wStar0‖ ^ 2 ≤ lyapFn wStar0 1 := by
        have h1 := hcH (iter.w k - wStar0)
        have hnorm_eq := varW_norm_sq_le_normSqW (iter.w k - wStar0)
        dsimp [lyapFn] at hlyap_k
        have : 0 ≤ ξ₃ * ‖resE A B b iter.w k‖ ^ 2 := by positivity
        nlinarith [le_of_lt hcH_pos]
      have hdiv : ‖iter.w k - wStar0‖ ^ 2 ≤ lyapFn wStar0 1 / cH :=
        (le_div_iff₀ hcH_pos).mpr (by linarith)
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsqrt : ‖iter.w k - wStar0‖ ≤ Real.sqrt (lyapFn wStar0 1 / cH) :=
        Real.le_sqrt_of_sq_le hdiv
      dsimp [R0]
      linarith
    have hcomp_ball : IsCompact (Metric.closedBall wStar0 R0) :=
      isCompact_closedBall wStar0 R0
    obtain ⟨wInf, _, φ, hφ_mono, hφ_lim⟩ := hcomp_ball.tendsto_subseq
      (fun j ↦ h_in_ball (j + 1) (by omega))
    have h_shift_lim : Tendsto (fun j ↦ iter.w (φ j + 1)) atTop (nhds wInf) := hφ_lim
    have hwInf_cluster : MapClusterPt wInf atTop iter.w := by
      rw [mapClusterPt_iff_frequently]
      intro s hs
      rw [Filter.frequently_atTop]
      intro N0
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (h_shift_lim hs)
      exact ⟨φ (max N0 J) + 1,
        le_trans (le_max_left N0 J) (Nat.le_succ_of_le (hφ_mono.id_le _)),
        hJ _ (le_max_right N0 J)⟩
    have hwInf_sol : IsVISol A B b f g Y wInf := h_part2 wInf hwInf_cluster
    have hE_norm_zero : Tendsto (fun k : ℕ ↦ ‖resE A B b iter.w k‖) atTop (nhds 0) := by
      have hE_succ : Tendsto (fun k : ℕ ↦ ‖resE A B b iter.w (k + 1)‖) atTop (nhds 0) := by
        simpa [resE_def] using Filter.Tendsto.sqrt h_part1_E
      exact (tendsto_add_atTop_iff_nat 1).mp hE_succ
    have hΨ_sub_zero : Tendsto (fun j ↦ lyapFn wInf (φ j + 1)) atTop (nhds 0) := by
      dsimp [lyapFn]
      have hH_cont : Continuous (opH A B r μ β α τ) := continuous_opH A B r μ β α τ
      have hdiff_lim : Tendsto (fun j ↦ iter.w (φ j + 1) - wInf) atTop (nhds 0) := by
        simpa using h_shift_lim.sub (tendsto_const_nhds (x := wInf))
      have h1 : Tendsto (fun j ↦ innerW (iter.w (φ j + 1) - wInf)
          (opH A B r μ β α τ (iter.w (φ j + 1) - wInf))) atTop (nhds 0) := by
        have harg := (hH_cont.tendsto 0).comp hdiff_lim
        rw [map_zero] at harg
        simpa using tendsto_innerW hdiff_lim harg
      have h2 : Tendsto (fun j ↦ ξ₃ * ‖resE A B b iter.w (φ j + 1)‖ ^ 2) atTop (nhds 0) := by
        have hsq := (hE_norm_zero.comp
          ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)).pow 2
        simpa using (tendsto_const_nhds (x := ξ₃)).mul hsq
      simpa using h1.add h2
    have hΨ_zero : Tendsto (lyapFn wInf) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hΨ_sub_zero) ε hε
      refine ⟨φ J + 1, fun l hl ↦ ?_⟩
      have hmono_l : lyapFn wInf l ≤ lyapFn wInf (φ J + 1) := by
        induction l, hl using Nat.le_induction with
        | base => exact le_rfl
        | succ m hm ih =>
          have hstep := hstep_le wInf hwInf_sol m (by omega)
          linarith [hstepDec_nonneg m]
      have hJ0 := hJ J le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlyap_nonneg wInf (φ J + 1))] at hJ0
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlyap_nonneg wInf l)]
      linarith
    have hw_lim : Tendsto iter.w atTop (nhds wInf) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq_lim : Tendsto (fun k ↦ ‖iter.w k - wInf‖ ^ 2) atTop (nhds 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [zero_div] using hΨ_zero.div_const cH)
          (fun k ↦ sq_nonneg _) fun k ↦ ?_
        dsimp only
        rw [le_div_iff₀ hcH_pos]
        have h1 := hcH (iter.w k - wInf)
        have hnorm_eq := varW_norm_sq_le_normSqW (iter.w k - wInf)
        dsimp [lyapFn]
        have : 0 ≤ ξ₃ * ‖resE A B b iter.w k‖ ^ 2 := by positivity
        nlinarith [le_of_lt hcH_pos]
      simpa using Filter.Tendsto.sqrt hsq_lim
    exact ⟨wInf, hwInf_sol, hw_lim⟩
  exact ⟨⟨h_part1_A, h_part1_E⟩, h_part2, h_part3⟩

/-- Ergodic average iterate `\mathbf{w}_T :=
  \frac{1}{1+T}\sum_{k=\kappa}^{\kappa+T} \tilde{\mathbf{w}}^k`. -/
@[expose]
noncomputable def ergodicAvg {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (w : ℕ → VarW p n d m) (κ T : ℕ) : VarW p n d m :=
  ((1 / (1 + (T : ℝ))) : ℝ) • ∑ k ∈ Finset.Icc κ (κ + T), wTilde A B b β w k

lemma ergodicAvg_def {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (w : ℕ → VarW p n d m) (κ T : ℕ) :
    ergodicAvg A B b β w κ T =
      ((1 / (1 + (T : ℝ))) : ℝ) • ∑ k ∈ Finset.Icc κ (κ + T), wTilde A B b β w k :=
  rfl

lemma ergodicAvg_fst_apply {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (w : ℕ → VarW p n d m) (κ T : ℕ) (i : Fin p) :
    (ergodicAvg A B b β w κ T).1 i =
      ∑ k ∈ Finset.Icc κ (κ + T), (1 + (T : ℝ))⁻¹ • (wTilde A B b β w k).1 i := by
  have hsum : ∀ s : Finset ℕ,
      (∑ k ∈ s, wTilde A B b β w k).1 i = ∑ k ∈ s, (wTilde A B b β w k).1 i := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [ergodicAvg_def, one_div, Prod.smul_fst, Pi.smul_apply, hsum, Finset.smul_sum]

lemma ergodicAvg_snd_fst {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin n))
    (β : ℝ) (w : ℕ → VarW p n d m) (κ T : ℕ) :
    (ergodicAvg A B b β w κ T).2.1 =
      ∑ k ∈ Finset.Icc κ (κ + T), (1 + (T : ℝ))⁻¹ • (wTilde A B b β w k).2.1 := by
  have hsum : ∀ s : Finset ℕ,
      (∑ k ∈ s, wTilde A B b β w k).2.1 = ∑ k ∈ s, (wTilde A B b β w k).2.1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [ergodicAvg_def, one_div, Prod.smul_snd, Prod.smul_fst, hsum, Finset.smul_sum]

/-- Ergodic `O(1/T)` sublinear convergence rate in variational inequality form
(`Theorem 5`). Holds for `\kappa \ge 1`. -/
theorem ergodic_convergence_rate {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ∀ i : Fin p, ConvexOn ℝ (nonnegOrthant (m i)) (f i))
    (hg : ConvexOn ℝ Y g)
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ γ β α τ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr_bound : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hK : (α, τ) ∈ stepsizeRegionK)
    (iter : AdmmLqpIterates A B b f g Y r μ β α τ) :
    ∃ ξ₃ : ℝ, 0 ≤ ξ₃ ∧ ∀ κ T : ℕ, 1 ≤ κ → ∀ w ∈ feasibleSet m Y,
      thetaObj f g (ergodicAvg A B b β iter.w κ T) - thetaObj f g w +
        innerW (ergodicAvg A B b β iter.w κ T - w) (viOp A B b w) ≤
      (1 / (2 * (1 + (T : ℝ)))) *
        (innerW (w - iter.w κ) (opH A B r μ β α τ (w - iter.w κ)) +
          ξ₃ * ‖resE A B b iter.w κ‖ ^ 2) := by
  obtain ⟨_, _, ξ₃, _, _, hξ₃, _, htele⟩ :=
    lyapunov_contraction_and_telescoping hr hμ0 hμ1 hγ hβ hr_bound hK iter
  refine ⟨ξ₃, hξ₃, fun κ T hκ w hw ↦ ?_⟩
  let Φ : ℕ → ℝ := fun k ↦
    innerW (w - iter.w k) (opH A B r μ β α τ (w - iter.w k)) + ξ₃ * ‖resE A B b iter.w k‖ ^ 2
  have hsum_tele :
      (∑ k ∈ Finset.Icc κ (κ + T), (Φ (k + 1) - Φ k)) = Φ (κ + T + 1) - Φ κ :=
    sum_Icc_sub_succ Φ κ T
  have hΦ_nonneg : ∀ k, 0 ≤ Φ k := fun k ↦ by
    dsimp [Φ]
    have hH_nn := opH_quad_nonneg (B := B) hμ0 hμ1 hγ hβ hr_bound hK (w - iter.w k)
    positivity
  have hsum_vi :
      (∑ k ∈ Finset.Icc κ (κ + T),
        (thetaObj f g (wTilde A B b β iter.w k) - thetaObj f g w +
          innerW (wTilde A B b β iter.w k - w) (viOp A B b w))) ≤
      (1 / 2 : ℝ) * Φ κ := by
    have h1 : (∑ k ∈ Finset.Icc κ (κ + T),
        (thetaObj f g (wTilde A B b β iter.w k) - thetaObj f g w +
          innerW (wTilde A B b β iter.w k - w) (viOp A B b w))) ≤
        ∑ k ∈ Finset.Icc κ (κ + T), ((1 / 2 : ℝ) * (Φ k - Φ (k + 1))) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := le_trans hκ (Finset.mem_Icc.mp hk).1
      have ht := htele k hk1 w hw
      have hflip : innerW (wTilde A B b β iter.w k - w) (viOp A B b w) =
          -innerW (w - wTilde A B b β iter.w k) (viOp A B b w) := by
        rw [show wTilde A B b β iter.w k - w = -(w - wTilde A B b β iter.w k) by abel,
          innerW_neg_left]
      have hΦk : Φ k =
          innerW (w - iter.w k) (opH A B r μ β α τ (w - iter.w k)) +
            ξ₃ * ‖resE A B b iter.w k‖ ^ 2 := rfl
      have hΦk1 : Φ (k + 1) =
          innerW (w - iter.w (k + 1)) (opH A B r μ β α τ (w - iter.w (k + 1))) +
            ξ₃ * ‖resE A B b iter.w (k + 1)‖ ^ 2 := rfl
      linarith
    have h2 : (∑ k ∈ Finset.Icc κ (κ + T), ((1 / 2 : ℝ) * (Φ k - Φ (k + 1)))) =
        (1 / 2 : ℝ) * (Φ κ - Φ (κ + T + 1)) := by
      rw [← Finset.mul_sum]
      congr 1
      have hneg : (∑ k ∈ Finset.Icc κ (κ + T), (Φ k - Φ (k + 1))) =
          -(∑ k ∈ Finset.Icc κ (κ + T), (Φ (k + 1) - Φ k)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hneg, hsum_tele]
      ring
    linarith [hΦ_nonneg (κ + T + 1)]
  let N : ℝ := 1 + (T : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hN_ne : N ≠ 0 := ne_of_gt hN_pos
  have hcard : ((Finset.Icc κ (κ + T)).card : ℝ) = N := by
    rw [Nat.card_Icc]
    have hsub : κ + T + 1 - κ = T + 1 := by omega
    rw [hsub]
    push_cast
    dsimp [N]
    ring
  have htheta_conv :
      thetaObj f g (ergodicAvg A B b β iter.w κ T) ≤
        N⁻¹ * ∑ k ∈ Finset.Icc κ (κ + T), thetaObj f g (wTilde A B b β iter.w k) := by
    have hsum_conv :
        thetaObj f g (ergodicAvg A B b β iter.w κ T) ≤
          ∑ k ∈ Finset.Icc κ (κ + T), N⁻¹ * thetaObj f g (wTilde A B b β iter.w k) := by
      have hf_sum :
          (∑ i : Fin p, f i ((ergodicAvg A B b β iter.w κ T).1 i)) ≤
          ∑ i : Fin p, ∑ k ∈ Finset.Icc κ (κ + T),
            N⁻¹ * f i ((wTilde A B b β iter.w k).1 i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [ergodicAvg_fst_apply]
        simpa only [N, smul_eq_mul, wTilde_fst] using
          (hf i).map_sum_le (fun _ _ ↦ inv_nonneg.mpr (le_of_lt hN_pos))
            (by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hN_ne])
            (fun k _ ↦ posOrthant_subset_nonnegOrthant _ (iter.x_succ_pos k i))
      have hg_conv :
          g ((ergodicAvg A B b β iter.w κ T).2.1) ≤
          ∑ k ∈ Finset.Icc κ (κ + T), N⁻¹ * g ((wTilde A B b β iter.w k).2.1) := by
        rw [ergodicAvg_snd_fst]
        simpa only [N, smul_eq_mul, wTilde_snd_fst] using
          hg.map_sum_le (fun _ _ ↦ inv_nonneg.mpr (le_of_lt hN_pos))
            (by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hN_ne])
            (fun k _ ↦ iter.y_succ_mem k)
      simp only [thetaObj_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm] at hf_sum
      linarith
    rwa [← Finset.mul_sum] at hsum_conv
  have hinner_avg :
      innerW (ergodicAvg A B b β iter.w κ T - w) (viOp A B b w) =
        N⁻¹ * ∑ k ∈ Finset.Icc κ (κ + T), innerW (wTilde A B b β iter.w k - w) (viOp A B b w) := by
    have hw_repr : w = N⁻¹ • ∑ _k ∈ Finset.Icc κ (κ + T), w := by
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hcard,
        inv_mul_cancel₀ hN_ne, one_smul]
    have hdiff_repr : ergodicAvg A B b β iter.w κ T - w =
        N⁻¹ • ∑ k ∈ Finset.Icc κ (κ + T), (wTilde A B b β iter.w k - w) := by
      conv_lhs => rw [hw_repr]
      simp only [ergodicAvg, N, one_div, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff_repr, innerW_smul_left]
    congr 1
    induction Finset.Icc κ (κ + T) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, innerW_add_left, ih]
  have htheta_w : thetaObj f g w = N⁻¹ * ∑ _k ∈ Finset.Icc κ (κ + T), thetaObj f g w := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
  have hcomb :
      thetaObj f g (ergodicAvg A B b β iter.w κ T) - thetaObj f g w +
        innerW (ergodicAvg A B b β iter.w κ T - w) (viOp A B b w) ≤
      N⁻¹ * ∑ k ∈ Finset.Icc κ (κ + T),
        (thetaObj f g (wTilde A B b β iter.w k) - thetaObj f g w +
          innerW (wTilde A B b β iter.w k - w) (viOp A B b w)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    linarith
  have hdiv_bound := mul_le_mul_of_nonneg_left hsum_vi (inv_nonneg.mpr (le_of_lt hN_pos))
  have hfinal_rhs : N⁻¹ * ((1 / 2 : ℝ) * Φ κ) = (1 / (2 * (1 + (T : ℝ)))) * Φ κ := by
    dsimp [N]
    field_simp [hN_ne]
  linarith

/-- General `\xi`-weighted objective and feasibility `O(1/T)` error bound for the ergodic iterate
(`Remark 2`, lines 1078–1088), with constant `\delta_\xi` uniform in `T`. -/
theorem ergodic_obj_feasibility_rate_xi {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ∀ i : Fin p, ConvexOn ℝ (nonnegOrthant (m i)) (f i))
    (hg : ConvexOn ℝ Y g)
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ γ β α τ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr_bound : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hK : (α, τ) ∈ stepsizeRegionK)
    (iter : AdmmLqpIterates A B b f g Y r μ β α τ)
    {wStar : VarW p n d m} (hwStar : IsVISol A B b f g Y wStar)
    {κ : ℕ} (hκ : 1 ≤ κ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 ≤ δ ∧ ∀ T : ℕ,
      thetaObj f g (ergodicAvg A B b β iter.w κ T) - thetaObj f g wStar +
        ξ * ‖blockMul A (ergodicAvg A B b β iter.w κ T).1 +
          Matrix.toEuclideanLin B (ergodicAvg A B b β iter.w κ T).2.1 - b‖ ≤
      δ / (2 * (1 + (T : ℝ))) := by
  obtain ⟨ξ₃, _, herg⟩ :=
    ergodic_convergence_rate hf hg hr hμ0 hμ1 hγ hβ hr_bound hK iter
  let embed : EuclideanSpace ℝ (Fin n) → VarW p n d m :=
    fun lam ↦ (wStar.1, wStar.2.1, lam) - iter.w κ
  let φ_lam : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun lam ↦ innerW (embed lam) (opH A B r μ β α τ (embed lam)) +
      ξ₃ * ‖resE A B b iter.w κ‖ ^ 2
  have hembed_cont : Continuous embed :=
    (Continuous.prodMk continuous_const
      (Continuous.prodMk continuous_const continuous_id)).sub continuous_const
  have hφ_cont : Continuous φ_lam :=
    (continuous_innerW hembed_cont ((continuous_opH A B r μ β α τ).comp hembed_cont)).add
      continuous_const
  obtain ⟨lamMax, _, hMax⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ξ).exists_isMaxOn
      ⟨0, by simp [le_of_lt hξ]⟩ hφ_cont.continuousOn
  let δ : ℝ := max (φ_lam lamMax) 0
  have hwStar_feas : blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b = 0 := by
    have hs := isSaddlePoint_iff_isVISol.mpr hwStar
    have h1 := hs.2.1 (wStar.2.2 - (blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b))
    rw [lagrangian_def, lagrangian_def, sub_le_sub_iff_left, inner_sub_left] at h1
    have hnorm : inner ℝ (blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b)
        (blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b) ≤ 0 := by linarith
    exact real_inner_self_nonpos.mp hnorm
  refine ⟨δ, le_max_right _ _, fun T ↦ ?_⟩
  let wT := ergodicAvg A B b β iter.w κ T
  let resT : EuclideanSpace ℝ (Fin n) :=
    blockMul A wT.1 + Matrix.toEuclideanLin B wT.2.1 - b
  let lam_dir : EuclideanSpace ℝ (Fin n) :=
    if h0 : resT = 0 then 0 else (-(ξ / ‖resT‖)) • resT
  have hlam_mem : lam_dir ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ξ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp [lam_dir]
    split_ifs with h0
    · simp [le_of_lt hξ]
    · have hnorm_pos : 0 < ‖resT‖ := norm_pos_iff.mpr h0
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hξ hnorm_pos),
        div_mul_cancel₀ _ (ne_of_gt hnorm_pos)]
  let wTest : VarW p n d m := (wStar.1, wStar.2.1, lam_dir)
  have hwTest_mem : wTest ∈ feasibleSet m Y := hwStar.1
  have hinner_test : innerW (wT - wTest) (viOp A B b wTest) = ξ * ‖resT‖ := by
    simp only [wTest, innerW_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      viOp_fst, viOp_snd_fst, viOp_snd_snd]
    have hx_adj :
        (∑ i : Fin p, inner ℝ (wT.1 i - wStar.1 i) (-(Matrix.toEuclideanLin (A i)ᵀ lam_dir))) =
        -inner ℝ lam_dir (blockMul A wT.1 - blockMul A wStar.1) := by
      simp_rw [inner_neg_right, inner_toEuclideanLin_transpose_conv]
      rw [Finset.sum_neg_distrib, ← sum_inner, real_inner_comm]
      congr 2
      simp only [blockMul_def, ← Finset.sum_sub_distrib, map_sub]
    have hy_adj :
        inner ℝ (wT.2.1 - wStar.2.1) (-(Matrix.toEuclideanLin Bᵀ lam_dir)) =
        -inner ℝ lam_dir (Matrix.toEuclideanLin B wT.2.1 - Matrix.toEuclideanLin B wStar.2.1) := by
      rw [inner_neg_right, inner_toEuclideanLin_transpose_conv, real_inner_comm, map_sub]
    rw [hwStar_feas, inner_zero_right, add_zero, hx_adj, hy_adj]
    have hres_eq : blockMul A wT.1 - blockMul A wStar.1 +
        (Matrix.toEuclideanLin B wT.2.1 - Matrix.toEuclideanLin B wStar.2.1) = resT := by
      have hb_eq : blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 = b :=
        sub_eq_zero.mp hwStar_feas
      dsimp [resT]
      rw [← hb_eq]
      abel
    have hlam_inner : -inner ℝ lam_dir resT = ξ * ‖resT‖ := by
      dsimp [lam_dir]
      split_ifs with h0
      · simp [h0]
      · have hnorm_pos : 0 < ‖resT‖ := norm_pos_iff.mpr h0
        rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
        field_simp [ne_of_gt hnorm_pos]
    have hsum_inner : inner ℝ lam_dir (blockMul A wT.1 - blockMul A wStar.1) +
        inner ℝ lam_dir (Matrix.toEuclideanLin B wT.2.1 - Matrix.toEuclideanLin B wStar.2.1) =
        inner ℝ lam_dir resT := by
      rw [← inner_add_right, hres_eq]
    linarith
  have herg_test := herg κ T hκ wTest hwTest_mem
  have htheta_test : thetaObj f g wTest = thetaObj f g wStar := by
    simp only [thetaObj_apply, wTest]
  have hφ_le_δ : φ_lam lam_dir ≤ δ := le_trans (hMax hlam_mem) (le_max_left _ _)
  have hden_pos : 0 < 2 * (1 + (T : ℝ)) := by positivity
  have h1 : thetaObj f g wT - thetaObj f g wStar + ξ * ‖resT‖ ≤
      (1 / (2 * (1 + (T : ℝ)))) * φ_lam lam_dir := by
    rw [htheta_test, hinner_test] at herg_test
    exact herg_test
  have h2 : (1 / (2 * (1 + (T : ℝ)))) * φ_lam lam_dir ≤ δ / (2 * (1 + (T : ℝ))) := by
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hφ_le_δ (le_of_lt hden_pos)
  exact le_trans h1 h2

/-- Objective value and feasibility residual `O(1/T)` error bounds for the ergodic iterate
(`Remark 2`, lines 1104–1110), with constant `\delta` uniform in `T`. -/
theorem ergodic_obj_feasibility_rate {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ∀ i : Fin p, ConvexOn ℝ (nonnegOrthant (m i)) (f i))
    (hg : ConvexOn ℝ Y g)
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ γ β α τ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr_bound : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hK : (α, τ) ∈ stepsizeRegionK)
    (iter : AdmmLqpIterates A B b f g Y r μ β α τ)
    {wStar : VarW p n d m} (hwStar : IsVISol A B b f g Y wStar)
    {κ : ℕ} (hκ : 1 ≤ κ) :
    ∃ δ : ℝ, 0 ≤ δ ∧ ∀ T : ℕ,
      ‖blockMul A (ergodicAvg A B b β iter.w κ T).1 +
        Matrix.toEuclideanLin B (ergodicAvg A B b β iter.w κ T).2.1 - b‖ ≤
        δ / (2 * (1 + (T : ℝ)) * (‖wStar.2.2‖ + 1)) ∧
      |thetaObj f g (ergodicAvg A B b β iter.w κ T) - thetaObj f g wStar| ≤
        δ / (2 * (1 + (T : ℝ))) := by
  let ξ : ℝ := 2 * ‖wStar.2.2‖ + 1
  have hξ_pos : 0 < ξ := by dsimp [ξ]; positivity
  obtain ⟨δ, hδ_nonneg, hxi_rate⟩ :=
    ergodic_obj_feasibility_rate_xi hf hg hr hμ0 hμ1 hγ hβ hr_bound hK iter hwStar hκ hξ_pos
  have hwStar_feas : blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b = 0 := by
    have hs := isSaddlePoint_iff_isVISol.mpr hwStar
    have h1 := hs.2.1 (wStar.2.2 - (blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b))
    rw [lagrangian_def, lagrangian_def, sub_le_sub_iff_left, inner_sub_left] at h1
    have hnorm : inner ℝ (blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b)
        (blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 - b) ≤ 0 := by linarith
    exact real_inner_self_nonpos.mp hnorm
  refine ⟨δ, hδ_nonneg, fun T ↦ ?_⟩
  let wT := ergodicAvg A B b β iter.w κ T
  let resT : EuclideanSpace ℝ (Fin n) :=
    blockMul A wT.1 + Matrix.toEuclideanLin B wT.2.1 - b
  let N0 : ℝ := 1 + (T : ℝ)
  have hN0_pos : 0 < N0 := by dsimp [N0]; positivity
  have hcard : ((Finset.Icc κ (κ + T)).card : ℝ) = N0 := by
    rw [Nat.card_Icc, show κ + T + 1 - κ = T + 1 by omega]
    push_cast
    dsimp [N0]
    ring
  have hlow_aux : -(‖wStar.2.2‖ * ‖resT‖) ≤ thetaObj f g wT - thetaObj f g wStar := by
    have hvi_star := (isVISol_iff_minty.mp hwStar).2 wT
      ⟨fun i ↦ by
        rw [ergodicAvg_fst_apply]
        exact (convex_nonnegOrthant (m i)).sum_mem
          (fun _ _ ↦ inv_nonneg.mpr (le_of_lt hN0_pos))
          (by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ (ne_of_gt hN0_pos)])
          (fun k _ ↦ posOrthant_subset_nonnegOrthant _ (iter.x_succ_pos k i)),
       by
        rw [ergodicAvg_snd_fst]
        exact hg.1.sum_mem
          (fun _ _ ↦ inv_nonneg.mpr (le_of_lt hN0_pos))
          (by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ (ne_of_gt hN0_pos)])
          (fun k _ ↦ iter.y_succ_mem k)⟩
    have hinner_star : innerW (wT - wStar) (viOp A B b wT) =
        -inner ℝ wStar.2.2 resT := by
      simp only [innerW_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
        viOp_fst, viOp_snd_fst, viOp_snd_snd]
      have hx_adj :
          (∑ i : Fin p, inner ℝ (wT.1 i - wStar.1 i) (-(Matrix.toEuclideanLin (A i)ᵀ wT.2.2))) =
          -inner ℝ wT.2.2 (blockMul A wT.1 - blockMul A wStar.1) := by
        simp_rw [inner_neg_right, inner_toEuclideanLin_transpose_conv]
        rw [Finset.sum_neg_distrib, ← sum_inner, real_inner_comm]
        congr 2
        simp only [blockMul_def, ← Finset.sum_sub_distrib, map_sub]
      have hy_adj :
          inner ℝ (wT.2.1 - wStar.2.1) (-(Matrix.toEuclideanLin Bᵀ wT.2.2)) =
          -inner ℝ wT.2.2 (Matrix.toEuclideanLin B wT.2.1 -
            Matrix.toEuclideanLin B wStar.2.1) := by
        rw [inner_neg_right, inner_toEuclideanLin_transpose_conv, real_inner_comm, map_sub]
      rw [hx_adj, hy_adj]
      have hres_eq : blockMul A wT.1 - blockMul A wStar.1 +
          (Matrix.toEuclideanLin B wT.2.1 - Matrix.toEuclideanLin B wStar.2.1) = resT := by
        have hb_eq : blockMul A wStar.1 + Matrix.toEuclideanLin B wStar.2.1 = b :=
          sub_eq_zero.mp hwStar_feas
        dsimp [resT]
        rw [← hb_eq]
        abel
      have hsum_inner : inner ℝ wT.2.2 (blockMul A wT.1 - blockMul A wStar.1) +
          inner ℝ wT.2.2 (Matrix.toEuclideanLin B wT.2.1 - Matrix.toEuclideanLin B wStar.2.1) =
          inner ℝ wT.2.2 resT := by
        rw [← inner_add_right, hres_eq]
      have hsub_ip : inner ℝ (wT.2.2 - wStar.2.2) resT =
          inner ℝ wT.2.2 resT - inner ℝ wStar.2.2 resT := inner_sub_left _ _ _
      change -inner ℝ wT.2.2 (blockMul A wT.1 - blockMul A wStar.1) +
          -inner ℝ wT.2.2 (Matrix.toEuclideanLin B wT.2.1 - Matrix.toEuclideanLin B wStar.2.1) +
          inner ℝ (wT.2.2 - wStar.2.2) resT = -inner ℝ wStar.2.2 resT
      linarith
    rw [hinner_star] at hvi_star
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm wStar.2.2 resT)
    linarith
  have herg_T := hxi_rate T
  have hxi_def : ξ = 2 * ‖wStar.2.2‖ + 1 := rfl
  have hmain : (‖wStar.2.2‖ + 1) * ‖resT‖ ≤ δ / (2 * (1 + (T : ℝ))) := by
    have herg_T' : thetaObj f g wT - thetaObj f g wStar + (2 * ‖wStar.2.2‖ + 1) * ‖resT‖ ≤
        δ / (2 * (1 + (T : ℝ))) := by
      rw [← hxi_def]; exact herg_T
    linarith
  refine ⟨?_, ?_⟩
  · rw [← div_div, le_div_iff₀ (by positivity), mul_comm]
    exact hmain
  · have hlow2 : -(δ / (2 * (1 + (T : ℝ)))) ≤ thetaObj f g wT - thetaObj f g wStar := by
      have hmul : ‖wStar.2.2‖ * ‖resT‖ ≤ δ / (2 * (1 + (T : ℝ))) := by
        have h1 : ‖wStar.2.2‖ * ((‖wStar.2.2‖ + 1) * ‖resT‖) ≤
            ‖wStar.2.2‖ * (δ / (2 * (1 + (T : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmain (norm_nonneg _)
        nlinarith [norm_nonneg wStar.2.2, norm_nonneg resT,
          show 0 ≤ δ / (2 * (1 + (T : ℝ))) by positivity]
      linarith
    have hhigh : thetaObj f g wT - thetaObj f g wStar ≤ δ / (2 * (1 + (T : ℝ))) := by
      have herg_T' : thetaObj f g wT - thetaObj f g wStar + (2 * ‖wStar.2.2‖ + 1) * ‖resT‖ ≤
          δ / (2 * (1 + (T : ℝ))) := by
        rw [← hxi_def]; exact herg_T
      nlinarith [norm_nonneg wStar.2.2, norm_nonneg resT]
    exact abs_le.mpr ⟨hlow2, hhigh⟩

/-- Nonergodic `O(1/k)` convergence rate for primal step residuals
(`Theorem 6`). -/
theorem nonergodic_convergence_rate {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    (hA_inj : ∀ i : Fin p, Function.Injective (Matrix.toEuclideanLin (A i)))
    (hB_inj : Function.Injective (Matrix.toEuclideanLin B))
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ γ β α τ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr_bound : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hK : (α, τ) ∈ stepsizeRegionK)
    (hsol_ne : ∃ wStar : VarW p n d m, IsVISol A B b f g Y wStar)
    (iter : AdmmLqpIterates A B b f g Y r μ β α τ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∀ k : ℕ, 1 ≤ k →
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧
        (∑ i : Fin p, ‖(iter.w t).1 i - (iter.w (t - 1)).1 i‖ ^ 2) ≤ ϑ / (k : ℝ) ∧
        ‖(iter.w t).2.1 - (iter.w (t - 1)).2.1‖ ^ 2 ≤ ϑ / (k : ℝ) := by
  obtain ⟨ξ₁, ξ₂, ξ₃, hξ₁, hξ₂, hξ₃, hlyap, _⟩ :=
    lyapunov_contraction_and_telescoping hr hμ0 hμ1 hγ hβ hr_bound hK iter
  obtain ⟨wStar0, hwStar0⟩ := hsol_ne
  choose cA hcA_pos hcA using fun i ↦ injective_rect_coercive (A i) (hA_inj i)
  obtain ⟨cB, hcB_pos, hcB⟩ := injective_rect_coercive B hB_inj
  let cAmin : ℝ := by
    by_cases hp0 : p = 0
    · exact 1
    · have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hp0)
      exact Finset.univ.inf' Finset.univ_nonempty cA
  have hcAmin_pos : 0 < cAmin := by
    dsimp [cAmin]
    split_ifs with hp0
    · exact zero_lt_one
    · have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hp0)
      exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hcA_pos i
  let Φ : ℕ → ℝ := fun l ↦
    innerW (iter.w l - wStar0) (opH A B r μ β α τ (iter.w l - wStar0)) +
      ξ₃ * ‖resE A B b iter.w l‖ ^ 2
  have hΦ_nonneg : ∀ l, 0 ≤ Φ l := fun l ↦ by
    obtain ⟨_, hα_lt, hat, _⟩ := mem_stepsizeRegionK_iff.mp hK
    obtain ⟨cH, hcH_pos, hcH⟩ :=
      opH_coercive_of_sub1 hA_inj hB_inj hμ0 hμ1 hγ hβ hr_bound hα_lt hat
    have h1 := hcH (iter.w l - wStar0)
    dsimp [Φ]
    have : 0 ≤ ξ₃ * ‖resE A B b iter.w l‖ ^ 2 := by positivity
    nlinarith [normSqW_nonneg (iter.w l - wStar0)]
  let psi : ℕ → ℝ := fun l ↦
    ξ₁ * (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((iter.w l).1 i - (iter.w (l - 1)).1 i)‖ ^ 2) +
      ξ₂ * ‖resE A B b iter.w l‖ ^ 2
  have hpsi_nonneg : ∀ l, 0 ≤ psi l := fun l ↦ by
    dsimp [psi]
    have : 0 ≤ ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((iter.w l).1 i - (iter.w (l -
      1)).1 i)‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    positivity
  let M1 : ℝ := psi 1 + Φ 1 + 1
  have hM1_pos : 0 < M1 := by
    have := hpsi_nonneg 1
    have := hΦ_nonneg 1
    dsimp [M1]
    linarith
  let M2 : ℝ := 2 * M1 + psi 0
  have hM2_pos : 0 < M2 := by
    have := hpsi_nonneg 0
    dsimp [M2]
    linarith
  let ϑ : ℝ := max (M2 / (ξ₁ * cAmin))
    (3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁)) / cB)
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨ϑ, hϑ_pos, fun k hk ↦ ?_⟩
  have hsum_psi : ∑ l ∈ Finset.Icc 1 k, psi l ≤ M1 := by
    have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail : ∑ l ∈ Finset.Icc 2 k, psi l ≤ Φ 1 := by
      by_cases hk2 : k < 2
      · have hemp : Finset.Icc 2 k = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        exact hΦ_nonneg 1
      · have h2 : 2 ≤ k := not_lt.mp hk2
        have hstep_tail : ∀ l ∈ Finset.Icc 2 k, psi l ≤ Φ (l - 1) - Φ l := by
          intro l hl
          have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
          obtain ⟨l0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
          have hly := hlyap l0 (by omega) wStar0 hwStar0
          simp only [resExSucc_apply] at hly
          change ξ₁ * (∑ i : Fin p,
              ‖Matrix.toEuclideanLin (A i) ((iter.w (l0 + 1)).1 i - (iter.w l0).1 i)‖ ^ 2) +
            ξ₂ * ‖resE A B b iter.w (l0 + 1)‖ ^ 2 ≤
            (innerW (iter.w l0 - wStar0) (opH A B r μ β α τ (iter.w l0 - wStar0)) +
              ξ₃ * ‖resE A B b iter.w l0‖ ^ 2) -
            (innerW (iter.w (l0 + 1) - wStar0) (opH A B r μ β α τ (iter.w (l0 + 1) - wStar0)) +
              ξ₃ * ‖resE A B b iter.w (l0 + 1)‖ ^ 2)
          linarith
        have hsum_le := Finset.sum_le_sum hstep_tail
        have htele_sum : (∑ l ∈ Finset.Icc 2 k, (Φ (l - 1) - Φ l)) = Φ 1 - Φ k := by
          have hreindex : (∑ l ∈ Finset.Icc 2 k, (Φ (l - 1) - Φ l)) =
              ∑ j ∈ Finset.Icc 1 (1 + (k - 2)), (Φ j - Φ (j + 1)) := by
            refine Finset.sum_bij (fun l _ ↦ l - 1) ?_ ?_ ?_ ?_
            · intro l hl
              simp only [Finset.mem_Icc] at hl ⊢
              omega
            · intro l1 hl1 l2 hl2 h
              simp only [Finset.mem_Icc] at hl1 hl2
              omega
            · intro j hj
              simp only [Finset.mem_Icc] at hj
              refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro l hl
              have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
              obtain ⟨l0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
              rfl
          rw [hreindex]
          have hneg : (∑ j ∈ Finset.Icc 1 (1 + (k - 2)), (Φ j - Φ (j + 1))) =
              -(∑ j ∈ Finset.Icc 1 (1 + (k - 2)), (Φ (j + 1) - Φ j)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hneg, sum_Icc_sub_succ Φ 1 (k - 2), show 1 + (k - 2) + 1 = k by omega]
          ring
        linarith [hΦ_nonneg k]
    dsimp [M1]
    linarith
  let chi : ℕ → ℝ := fun l ↦ psi l + psi (l - 1)
  have hsum_chi : ∑ l ∈ Finset.Icc 1 k, chi l ≤ M2 := by
    dsimp [chi]
    rw [Finset.sum_add_distrib]
    have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hshift : ∑ l ∈ Finset.Icc 1 k, psi (l - 1) ≤ psi 0 + ∑ l ∈ Finset.Icc 1 k, psi l := by
      conv_lhs => rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self]
      have hsub_le : ∑ l ∈ Finset.Icc 2 k, psi (l - 1) ≤ ∑ l ∈ Finset.Icc 1 k, psi l := by
        have hreindex : (∑ l ∈ Finset.Icc 2 k, psi (l - 1)) = ∑ j ∈ Finset.Icc 1 (k -
          1), psi j := by
          refine Finset.sum_bij (fun l _ ↦ l - 1) ?_ ?_ ?_ ?_
          · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
          · intro l1 hl1 l2 hl2 h; simp only [Finset.mem_Icc] at hl1 hl2; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hreindex]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
          fun j _ _ ↦ hpsi_nonneg j
      linarith
    dsimp [M2]
    linarith
  obtain ⟨t, ht_mem, ht_min⟩ := Finset.exists_min_image (Finset.Icc 1 k) chi
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  obtain ⟨ht1, htk⟩ := Finset.mem_Icc.mp ht_mem
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hchi_t : chi t ≤ M2 / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have hcard : ((Finset.Icc 1 k).card : ℝ) = (k : ℝ) := by
      rw [Nat.card_Icc, show k + 1 - 1 = k by omega]
    calc
      chi t * (k : ℝ) = ∑ _l ∈ Finset.Icc 1 k, chi t := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
      _ ≤ ∑ l ∈ Finset.Icc 1 k, chi l := Finset.sum_le_sum fun l hl ↦ ht_min l hl
      _ ≤ M2 := hsum_chi
  have hpsi_t : psi t ≤ M2 / (k : ℝ) := by
    dsimp [chi] at hchi_t
    linarith [hpsi_nonneg (t - 1)]
  have hpsi_tm1 : psi (t - 1) ≤ M2 / (k : ℝ) := by
    dsimp [chi] at hchi_t
    linarith [hpsi_nonneg t]
  have hA_sum_t :
      (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((iter.w t).1 i - (iter.w (t - 1)).1 i)‖ ^ 2) ≤
      (M2 / ξ₁) / (k : ℝ) := by
    rw [div_div, mul_comm ξ₁, ← div_div, le_div_iff₀ hξ₁]
    have hnonneg2 : 0 ≤ ξ₂ * ‖resE A B b iter.w t‖ ^ 2 := by positivity
    dsimp [psi] at hpsi_t
    linarith
  have hE_t : ‖resE A B b iter.w t‖ ^ 2 ≤ (M2 / ξ₂) / (k : ℝ) := by
    rw [div_div, mul_comm ξ₂, ← div_div, le_div_iff₀ hξ₂]
    have hnonneg1 : 0 ≤ ξ₁ *
        (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((iter.w t).1 i - (iter.w (t -
          1)).1 i)‖ ^ 2) := by
      have : 0 ≤ ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((iter.w t).1 i - (iter.w (t -
        1)).1 i)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    dsimp [psi] at hpsi_t
    linarith
  have hE_tm1 : ‖resE A B b iter.w (t - 1)‖ ^ 2 ≤ (M2 / ξ₂) / (k : ℝ) := by
    rw [div_div, mul_comm ξ₂, ← div_div, le_div_iff₀ hξ₂]
    have hnonneg1 : 0 ≤ ξ₁ *
        (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((iter.w (t - 1)).1 i - (iter.w (t - 1 -
          1)).1 i)‖ ^ 2) := by
      have : 0 ≤ ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((iter.w (t - 1)).1 i - (iter.w (t -
        1 - 1)).1 i)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    dsimp [psi] at hpsi_tm1
    linarith
  refine ⟨t, ht1, htk, ?_, ?_⟩
  · have hx_sq :
        (∑ i : Fin p, ‖(iter.w t).1 i - (iter.w (t - 1)).1 i‖ ^ 2) ≤
          (M2 / (ξ₁ * cAmin)) / (k : ℝ) := by
      have hc_sum :
          cAmin * (∑ i : Fin p, ‖(iter.w t).1 i - (iter.w (t - 1)).1 i‖ ^ 2) ≤
            ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i)
              ((iter.w t).1 i - (iter.w (t - 1)).1 i)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hci : cAmin ≤ cA i := by
          dsimp [cAmin]
          split_ifs with hp0
          · subst hp0; exact Fin.elim0 i
          · exact Finset.inf'_le cA (Finset.mem_univ i)
        exact le_trans (mul_le_mul_of_nonneg_right hci (sq_nonneg _)) (hcA i _)
      have hdiv_c :
          (∑ i : Fin p, ‖(iter.w t).1 i - (iter.w (t - 1)).1 i‖ ^ 2) ≤
            ((M2 / ξ₁) / (k : ℝ)) / cAmin := by
        rw [le_div_iff₀ hcAmin_pos, mul_comm]
        exact le_trans hc_sum hA_sum_t
      have heq : ((M2 / ξ₁) / (k : ℝ)) / cAmin = (M2 / (ξ₁ * cAmin)) / (k : ℝ) := by
        field_simp [ne_of_gt hξ₁, ne_of_gt hcAmin_pos, ne_of_gt hk_pos]
      rw [← heq]
      exact hdiv_c
    have hϑ1 : M2 / (ξ₁ * cAmin) ≤ ϑ := le_max_left _ _
    exact le_trans hx_sq (div_le_div_of_nonneg_right hϑ1 (le_of_lt hk_pos))
  · have hBy_id :
        Matrix.toEuclideanLin B ((iter.w t).2.1 - (iter.w (t - 1)).2.1) =
          resE A B b iter.w t - resE A B b iter.w (t - 1) -
            ∑ i : Fin p, Matrix.toEuclideanLin (A i) ((iter.w t).1 i - (iter.w (t - 1)).1 i) := by
      simp only [resE_def, blockMul_def, map_sub, Finset.sum_sub_distrib]
      abel
    have hsum_A_norm :
        ‖∑ i : Fin p, Matrix.toEuclideanLin (A i) ((iter.w t).1 i - (iter.w (t - 1)).1 i)‖ ^ 2 ≤
          (p : ℝ) * ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((iter.w t).1 i - (iter.w (t -
            1)).1 i)‖ ^ 2 :=
      norm_finset_sum_sq_le
        (fun i ↦ Matrix.toEuclideanLin (A i) ((iter.w t).1 i - (iter.w (t - 1)).1 i))
    have hBy_sq :
        ‖Matrix.toEuclideanLin B ((iter.w t).2.1 - (iter.w (t - 1)).2.1)‖ ^ 2 ≤
          (3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁))) / (k : ℝ) := by
      rw [hBy_id]
      have h1 := norm_sub_sub_sq_le (resE A B b iter.w t) (resE A B b iter.w (t - 1))
        (∑ i : Fin p, Matrix.toEuclideanLin (A i) ((iter.w t).1 i - (iter.w (t - 1)).1 i))
      have hp_mul :
          (p : ℝ) * ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) ((iter.w t).1 i - (iter.w (t -
            1)).1 i)‖ ^ 2 ≤
          ((p : ℝ) * (M2 / ξ₁)) / (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hA_sum_t (Nat.cast_nonneg p)
        simpa [mul_div_assoc] using this
      have hsum_rhs :
          3 * ((M2 / ξ₂) / (k : ℝ) + (M2 / ξ₂) / (k : ℝ) + ((p : ℝ) * (M2 / ξ₁)) / (k : ℝ)) =
          (3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁))) / (k : ℝ) := by ring
      linarith
    have hy_sq :
        ‖(iter.w t).2.1 - (iter.w (t - 1)).2.1‖ ^ 2 ≤
          (3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁)) / cB) / (k : ℝ) := by
      have h1 := hcB ((iter.w t).2.1 - (iter.w (t - 1)).2.1)
      have hdiv : ‖(iter.w t).2.1 - (iter.w (t - 1)).2.1‖ ^ 2 ≤
          ((3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁))) / (k : ℝ)) / cB := by
        rw [le_div_iff₀ hcB_pos]
        linarith
      have heq : ((3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁))) / (k : ℝ)) / cB =
          (3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁)) / cB) / (k : ℝ) := by
        field_simp [ne_of_gt hcB_pos, ne_of_gt hk_pos]
      linarith
    have hϑ2 : 3 * (M2 / ξ₂ + M2 / ξ₂ + (p : ℝ) * (M2 / ξ₁)) / cB ≤ ϑ := le_max_right _ _
    exact le_trans hy_sq (div_le_div_of_nonneg_right hϑ2 (le_of_lt hk_pos))

end

end Papers.arxiv_2103_16752

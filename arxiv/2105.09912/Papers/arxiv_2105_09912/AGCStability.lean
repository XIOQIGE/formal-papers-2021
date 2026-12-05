module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John W. Simpson-Porco, Nima Monshizadeh,
   "Diagonal Stability of Systems with Rank-1 Interconnections and Application to Automatic
   Generation Control in Power Systems", arXiv:2105.09912v1, https://arxiv.org/abs/2105.09912.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09912.AGCModel

import PaperLib.Analysis.ODE.LocalSingularPerturbation
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Closed-Loop AGC Singular Perturbation Stability and Two-Area Swing Witness

Formalizes Section III-D (Theorem III.5) of Simpson-Porco and Monshizadeh (`arXiv:2105.09912v1`),
together with a concrete two-area, three-state AC swing-equation witness instantiating Theorem
III.5 on heterogeneous, partially saturated generation with mixed overbiasing and underbiasing.

## Main declarations

* `Papers.arxiv_2105_09912.agcClosedLoopSlowField` (`_def`, `_apply`):
  closed-loop slow AGC integrator vector field `η'_k = -τ_k⁻¹ * ACE_k(x, alloc(η), w)`.
* `Papers.arxiv_2105_09912.agc_closedLoop_stability`: Theorem III.5 —
  universal threshold `τStar > 0` such that for all heterogeneous `τ_k ≥ τStar`, the closed-loop
  power system with saturated AGC has a unique locally exponentially stable equilibrium
  `(xBar, ηBar) ∈ X × ℝ^N`, with trajectories staying in `X` and `ACE_k(t) → 0` as `t → ∞`.
* `Papers.arxiv_2105_09912.agc_twoArea_swing_witness`: intended-domain non-vacuity witness on a
  two-area, three-state AC swing-equation system with a non-AGC generator, an actively saturated
  AGC generator at equilibrium, heterogeneous `β_0 = 3 ≠ 4 = β_1`, mixed overbiased/underbiased
  tuning (`b = ![5, 2]`), and nonzero disturbances (`ΔPL = ![5 / 2, -1]`).

## Source correspondence

- Paper: `arXiv:2105.09912v1` (`main.tex`), Section III-D (Theorem III.5, Eqs. (29), (31)–(40)).
-/

public section

namespace Papers.arxiv_2105_09912

open Matrix Filter Topology
open scoped Matrix RealInnerProductSpace

/-! ### 1. Closed-Loop Slow AGC Vector Field and Norm Bounds -/

section SlowFieldAndBounds

/-- Slow AGC integrator vector field `η'_k = -τ_k⁻¹ * ACE_k(x, alloc(η), w)`. -/
noncomputable def agcClosedLoopSlowField {N n nw : ℕ} {m : Fin N → ℕ}
    (agcGen : ∀ k : Fin N, Finset (Fin (m k)))
    (uMin uMax uStar : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)))
    (α : ∀ k : Fin N, Fin (m k) → ℝ) (b τ : Fin N → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
    (w : EuclideanSpace ℝ (Fin nw))
    (x : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun k ↦
    -(τ k)⁻¹ * areaControlError b
      (h x (agcAllocation agcGen uMin uMax uStar α η) w).1
      (h x (agcAllocation agcGen uMin uMax uStar α η) w).2 k

/-- Definitional expansion of `agcClosedLoopSlowField`. -/
theorem agcClosedLoopSlowField_def {N n nw : ℕ} {m : Fin N → ℕ}
    (agcGen : ∀ k : Fin N, Finset (Fin (m k)))
    (uMin uMax uStar : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)))
    (α : ∀ k : Fin N, Fin (m k) → ℝ) (b τ : Fin N → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
    (w : EuclideanSpace ℝ (Fin nw))
    (x : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin N)) :
    agcClosedLoopSlowField agcGen uMin uMax uStar α b τ h w x η =
      WithLp.toLp 2 fun k ↦
        -(τ k)⁻¹ * areaControlError b
          (h x (agcAllocation agcGen uMin uMax uStar α η) w).1
          (h x (agcAllocation agcGen uMin uMax uStar α η) w).2 k := by rfl

/-- Coordinate evaluation of `agcClosedLoopSlowField`. -/
theorem agcClosedLoopSlowField_apply {N n nw : ℕ} {m : Fin N → ℕ}
    (agcGen : ∀ k : Fin N, Finset (Fin (m k)))
    (uMin uMax uStar : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)))
    (α : ∀ k : Fin N, Fin (m k) → ℝ) (b τ : Fin N → ℝ)
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
    (w : EuclideanSpace ℝ (Fin nw))
    (x : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    (agcClosedLoopSlowField agcGen uMin uMax uStar α b τ h w x η).ofLp k =
      -(τ k)⁻¹ * areaControlError b
        (h x (agcAllocation agcGen uMin uMax uStar α η) w).1
        (h x (agcAllocation agcGen uMin uMax uStar α η) w).2 k := by
  simp [agcClosedLoopSlowField_def]

private lemma norm_toLp_inv_mul_le {N : ℕ} {τ : Fin N → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hτ : ∀ k, 0 ≤ (τ k)⁻¹ ∧ (τ k)⁻¹ ≤ ε) (v : Fin N → ℝ) :
    ‖WithLp.toLp 2 fun k ↦ (τ k)⁻¹ * v k‖ ≤ ε * ‖WithLp.toLp 2 v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hτ k).1 (hτ k).2 2) (sq_nonneg _)

private lemma norm_toLp_mulVec_le {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    ‖WithLp.toLp 2 (B *ᵥ v)‖ ≤
      Real.sqrt (∑ i : Fin N, ∑ j : Fin N, (B i j) ^ 2) * ‖WithLp.toLp 2 v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hsum_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (B i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [mul_pow, Real.sq_sqrt hsum_nn, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, mulVec, dotProduct]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ B i j) v

private lemma norm_toLp_agcAreaResponse_sub_le {N : ℕ} {m : Fin N → ℕ}
    (agcGen : ∀ k : Fin N, Finset (Fin (m k)))
    (uMin uMax uStar : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)))
    (α : ∀ k : Fin N, Fin (m k) → ℝ)
    (hα_nn : ∀ k, ∀ i ∈ agcGen k, 0 ≤ α k i) (hα_sum : ∀ k, ∑ i ∈ agcGen k, α k i = 1)
    (η₁ η₂ : EuclideanSpace ℝ (Fin N)) :
    ‖WithLp.toLp 2 fun k ↦ agcAreaResponse agcGen uMin uMax uStar α k (η₁.ofLp k) -
        agcAreaResponse agcGen uMin uMax uStar α k (η₂.ofLp k)‖ ≤ ‖η₁ - η₂‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_agcAreaResponse_sub_le agcGen uMin uMax uStar α k (hα_nn k) (hα_sum k) _ _) 2

private lemma abs_ace_sub_le {N n nw : ℕ} {m : Fin N → ℕ} {b : Fin N → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)}
    {w : EuclideanSpace ℝ (Fin nw)} {u : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k))}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {Lh : ℝ}
    (hb : ∀ k, 0 < b k) (hdiff : ‖h x₁ u w - h x₂ u w‖ ≤ Lh * ‖x₁ - x₂‖) (k : Fin N) :
    |areaControlError b (h x₁ u w).1 (h x₁ u w).2 k -
        areaControlError b (h x₂ u w).1 (h x₂ u w).2 k| ≤ (1 + b k) * Lh * ‖x₁ - x₂‖ := by
  rw [areaControlError_def, areaControlError_def,
    show ((h x₁ u w).2.ofLp k + b k * (h x₁ u w).1.ofLp k) -
        ((h x₂ u w).2.ofLp k + b k * (h x₂ u w).1.ofLp k) =
      (h x₁ u w - h x₂ u w).2.ofLp k + b k * (h x₁ u w - h x₂ u w).1.ofLp k by
      simp only [Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply]; ring]
  have h1 : |(h x₁ u w - h x₂ u w).1.ofLp k| ≤ ‖h x₁ u w - h x₂ u w‖ := by
    have hp := PiLp.norm_apply_le (h x₁ u w - h x₂ u w).1 k
    rw [Real.norm_eq_abs] at hp; exact hp.trans (norm_fst_le _)
  have h2 : |(h x₁ u w - h x₂ u w).2.ofLp k| ≤ ‖h x₁ u w - h x₂ u w‖ := by
    have hp := PiLp.norm_apply_le (h x₁ u w - h x₂ u w).2 k
    rw [Real.norm_eq_abs] at hp; exact hp.trans (norm_snd_le _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (hb k)]
  refine (add_le_add h2 (mul_le_mul_of_nonneg_left h1 (hb k).le)).trans ?_
  rw [show ‖h x₁ u w - h x₂ u w‖ + b k * ‖h x₁ u w - h x₂ u w‖ =
    (1 + b k) * ‖h x₁ u w - h x₂ u w‖ by ring]
  exact (mul_le_mul_of_nonneg_left hdiff (by linarith [hb k])).trans_eq (by ring)

private lemma norm_toLp_ace_sub_le {N n nw : ℕ} {m : Fin N → ℕ} {b : Fin N → ℝ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)}
    {w : EuclideanSpace ℝ (Fin nw)} {u : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k))}
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {Lh : ℝ}
    (hb : ∀ k, 0 < b k) (hLh : 0 ≤ Lh) (hdiff : ‖h x₁ u w - h x₂ u w‖ ≤ Lh * ‖x₁ - x₂‖) :
    ‖WithLp.toLp 2 fun k ↦ areaControlError b (h x₁ u w).1 (h x₁ u w).2 k -
        areaControlError b (h x₂ u w).1 (h x₂ u w).2 k‖ ≤
      Real.sqrt (∑ k : Fin N, (1 + b k) ^ 2) * Lh * ‖x₁ - x₂‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hsum_nn : 0 ≤ ∑ k : Fin N, (1 + b k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [mul_assoc, mul_pow, Real.sq_sqrt hsum_nn, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [Real.norm_eq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (abs_ace_sub_le hb hdiff k) 2).trans_eq (by ring)

end SlowFieldAndBounds

/-! ### 2. Theorem 3.5: Closed-Loop Stability with Saturated AGC -/

section Theorem35

/-- **Closed-loop exponential stability with saturated AGC**:
under power-system regularity, steady-state balance, uniform fast exponential stability, and
strict local regulation feasibility, there exists
a universal time-constant threshold `τStar > 0` such that for any heterogeneous AGC time constants
satisfying `τ_k ≥ τStar` for all areas `k`, the closed-loop power system with decentralized AGC and
saturated allocation possesses a unique locally exponentially stable equilibrium
`(xBar, ηBar) ∈ X × ℝ^N`, trajectories initialized sufficiently close to `(xBar, ηBar)` remain in
`X`, and `ACE_k(t) → 0` as `t → ∞` for every area `k`. -/
theorem agc_closedLoop_stability
    {N n nw : ℕ} [NeZero N] {m : Fin N → ℕ}
    (agcGen : ∀ k : Fin N, Finset (Fin (m k)))
    (uMin uMax uStar : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)))
    (α : ∀ k : Fin N, Fin (m k) → ℝ)
    (D_load : Fin N → ℝ) (R : ∀ k : Fin N, Fin (m k) → ℝ) (ΔPL b : Fin N → ℝ)
    (w : EuclideanSpace ℝ (Fin nw))
    (X : Set (EuclideanSpace ℝ (Fin n)))
    (U_dom : Set (EuclideanSpace ℝ (Σ k : Fin N, Fin (m k))))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) →
      EuclideanSpace ℝ (Fin nw) → EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
    (x_ss : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) → EuclideanSpace ℝ (Fin nw) →
      EuclideanSpace ℝ (Fin n))
    (Jx : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (Dx_ss : EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) →
      (EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (huStar : ∀ p, uMin.ofLp p ≤ uStar.ofLp p ∧ uStar.ofLp p ≤ uMax.ofLp p)
    (hα_pos : ∀ k, ∀ i ∈ agcGen k, 0 < α k i)
    (hα_sum : ∀ k, ∑ i ∈ agcGen k, α k i = 1)
    (hD : ∀ k, 0 < D_load k) (hR : ∀ k i, 0 < R k i) (hb : ∀ k, 0 < b k)
    (hX_open : IsOpen X) (hU_open : IsOpen U_dom)
    (hU_box : ∀ u, (∀ p, uMin.ofLp p ≤ u.ofLp p ∧ u.ofLp p ≤ uMax.ofLp p) → u ∈ U_dom)
    (hh_lip : ∃ Lh ≥ (0 : ℝ), ∀ u ∈ U_dom, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      ‖h x₁ u w - h x₂ u w‖ ≤ Lh * ‖x₁ - x₂‖)
    (hF_deriv : ∀ x ∈ X, ∀ u ∈ U_dom, HasFDerivAt (fun x' ↦ F x' u w) (Jx x u) x)
    (hJx_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Σ k : Fin N, Fin (m k)) ↦ Jx p.1 p.2)
      (X ×ˢ U_dom))
    (hx_ss_mem : ∀ u ∈ U_dom, x_ss u w ∈ X)
    (hx_ss_eq : ∀ u ∈ U_dom, F (x_ss u w) u w = 0)
    (hx_ss_unique : ∀ u ∈ U_dom, ∀ x ∈ X, F x u w = 0 → x = x_ss u w)
    (hx_ss_deriv : ∃ L_ss ≥ (0 : ℝ), ∀ u ∈ U_dom,
      HasFDerivAt (fun u' ↦ x_ss u' w) (Dx_ss u) u ∧ ‖Dx_ss u‖ ≤ L_ss)
    (hfast_exp : ∃ r₀ > (0 : ℝ), ∃ M₀ ≥ (1 : ℝ), ∃ γ₀ > (0 : ℝ),
      ∀ u ∈ U_dom, ∀ y ∈ Metric.ball (x_ss u w) r₀, ∃ x : ℝ → EuclideanSpace ℝ (Fin n),
        ContinuousOn x (Set.Ici 0) ∧ x 0 = y ∧
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F (x t) u w) (Set.Ici 0) t) ∧
        ∀ t ≥ (0 : ℝ), ‖x t - x_ss u w‖ ≤ M₀ * Real.exp (-γ₀ * t) * ‖y - x_ss u w‖)
    (hsync : ∀ u ∈ U_dom, ∀ j k : Fin N,
      (h (x_ss u w) u w).1.ofLp j = (h (x_ss u w) u w).1.ofLp k)
    (hnet : ∀ u ∈ U_dom, ∑ k : Fin N, (h (x_ss u w) u w).2.ofLp k = 0)
    (hbal : ∀ u ∈ U_dom, ∃ (P : ∀ k : Fin N, Fin (m k) → ℝ) (ΔP_FDL : Fin N → ℝ),
      (∀ k, ∑ i : Fin (m k), (P k i - uStar.ofLp ⟨k, i⟩) =
        ΔP_FDL k + ΔPL k + (h (x_ss u w) u w).2.ofLp k) ∧
      (∀ k i, P k i = u.ofLp ⟨k, i⟩ - (R k i)⁻¹ * (h (x_ss u w) u w).1.ofLp k) ∧
      (∀ k, ΔP_FDL k = D_load k * (h (x_ss u w) u w).1.ofLp k))
    (hfeas : ∀ k : Fin N, agcFeasibleLower agcGen uMin uStar k < ΔPL k ∧
      ΔPL k < agcFeasibleUpper agcGen uMax uStar k) :
    ∃ τStar > (0 : ℝ), ∀ τ : Fin N → ℝ, (∀ k, τStar ≤ τ k) →
      ∃ xBar ∈ X, ∃ ηBar : EuclideanSpace ℝ (Fin N),
        (F xBar (agcAllocation agcGen uMin uMax uStar α ηBar) w = 0 ∧
          ∀ k, areaControlError b
            (h xBar (agcAllocation agcGen uMin uMax uStar α ηBar) w).1
            (h xBar (agcAllocation agcGen uMin uMax uStar α ηBar) w).2 k = 0) ∧
        (∀ x ∈ X, ∀ η : EuclideanSpace ℝ (Fin N),
          F x (agcAllocation agcGen uMin uMax uStar α η) w = 0 →
          (∀ k, areaControlError b
            (h x (agcAllocation agcGen uMin uMax uStar α η) w).1
            (h x (agcAllocation agcGen uMin uMax uStar α η) w).2 k = 0) →
          x = xBar ∧ η = ηBar) ∧
        ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ),
          ∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (η : ℝ → EuclideanSpace ℝ (Fin N)),
            ContinuousOn x (Set.Ici 0) → ContinuousOn η (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt x (F (x t) (agcAllocation agcGen uMin uMax uStar α (η t)) w)
                (Set.Ici 0) t) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt η
                (agcClosedLoopSlowField agcGen uMin uMax uStar α b τ h w (x t) (η t))
                (Set.Ici 0) t) →
            ‖x 0 - xBar‖ < δ → ‖η 0 - ηBar‖ < δ →
            (∀ t ≥ (0 : ℝ), x t ∈ X ∧
              ‖x t - xBar‖ + ‖η t - ηBar‖ ≤
                K * Real.exp (-lam * t) * (‖x 0 - xBar‖ + ‖η 0 - ηBar‖)) ∧
            ∀ k : Fin N, Filter.Tendsto
              (fun t ↦ areaControlError b
                (h (x t) (agcAllocation agcGen uMin uMax uStar α (η t)) w).1
                (h (x t) (agcAllocation agcGen uMin uMax uStar α (η t)) w).2 k)
              Filter.atTop (nhds 0) := by
  let alloc := agcAllocation agcGen uMin uMax uStar α
  let φ := agcAreaResponse agcGen uMin uMax uStar α
  let βv := areaFRC D_load R
  let B := agcInterconnectionMatrix βv b
  have hne : ∀ k, (agcGen k).Nonempty := fun k ↦ Finset.nonempty_iff_ne_empty.mpr fun h0 ↦ by
    have hs := hα_sum k; rw [h0, Finset.sum_empty] at hs; norm_num at hs
  have hα_nn : ∀ k, ∀ i ∈ agcGen k, 0 ≤ α k i := fun k i hi ↦ (hα_pos k i hi).le
  obtain ⟨d, hB_stab⟩ := Matrix.isDiagonallyStable_iff.mp
    (isDiagonallyStable_agcInterconnectionMatrix (fun k ↦ areaFRC_pos (hD k) (hR k)) hb)
  have halloc_box : ∀ η p, uMin.ofLp p ≤ (alloc η).ofLp p ∧ (alloc η).ofLp p ≤ uMax.ofLp p :=
    fun η p ↦ agcAllocation_mem_box agcGen uMin uMax uStar α huStar η p
  have halloc_mem : ∀ η, alloc η ∈ U_dom := fun η ↦ hU_box (alloc η) (halloc_box η)
  -- Step 1: Unique closed-loop equilibrium `(xBar, ηBar)` in `X × ℝ^N`.
  have hη_all := fun k ↦ existsUnique_agcAreaResponse_eq agcGen uMin uMax uStar α k
    (hne k) (fun i _ ↦ huStar ⟨k, i⟩) (hα_pos k) (hfeas k)
  choose ηBar_fun hηBar_sol hηBar_uniq using fun k ↦ (hη_all k).1
  let ηBar : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ηBar_fun
  have hφ_eq : ∀ k, φ k (ηBar.ofLp k) = ΔPL k := fun k ↦ hηBar_sol k
  let x_ss_η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n) := fun η ↦ x_ss (alloc η) w
  let xBar : EuclideanSpace ℝ (Fin n) := x_ss_η ηBar
  have hxBar_mem : xBar ∈ X := hx_ss_mem (alloc ηBar) (halloc_mem ηBar)
  have hss_neg_ace : ∀ η k,
      -(areaControlError b (h (x_ss_η η) (alloc η) w).1 (h (x_ss_η η) (alloc η) w).2 k) =
        (B *ᵥ fun j ↦ φ j (η.ofLp j) - ΔPL j) k := fun η k ↦ by
    obtain ⟨P, ΔP_FDL, hb1, hb2, hb3⟩ := hbal (alloc η) (halloc_mem η)
    have hvec := congrFun (steadyState_neg_ace_eq_mulVec (b := b) hD hR
      (hsync (alloc η) (halloc_mem η)) (hnet (alloc η) (halloc_mem η)) hb1 hb2 hb3) k
    dsimp only [x_ss_η, B, βv, φ]
    have hgen : (fun j ↦ areaGenChange (alloc η) uStar j - ΔPL j) =
        fun j ↦ agcAreaResponse agcGen uMin uMax uStar α j (η.ofLp j) - ΔPL j :=
      funext fun j ↦ by rw [areaGenChange_agcAllocation_eq]
    rwa [Pi.neg_apply, hgen] at hvec
  have hss_ace_zero_iff : ∀ η,
      (∀ k, areaControlError b (h (x_ss_η η) (alloc η) w).1 (h (x_ss_η η) (alloc η) w).2 k = 0) ↔
        (∀ k, φ k (η.ofLp k) = ΔPL k) := fun η ↦ by
    obtain ⟨P, ΔP_FDL, hb1, hb2, hb3⟩ := hbal (alloc η) (halloc_mem η)
    have h1 := steadyState_zeroing_ace_iff_freq_interchange hb
      (hsync (alloc η) (halloc_mem η)) (hnet (alloc η) (halloc_mem η))
    have h2 := steadyState_zeroing_ace_iff_gen_balance hD hR
      (hsync (alloc η) (halloc_mem η)) (hnet (alloc η) (halloc_mem η)) hb1 hb2 hb3
    dsimp only [x_ss_η, φ]
    exact h1.symm.trans (h2.symm.trans (forall_congr' fun k ↦ by
      rw [areaGenChange_agcAllocation_eq]))
  have heq_hold : F xBar (alloc ηBar) w = 0 ∧
      ∀ k, areaControlError b (h xBar (alloc ηBar) w).1 (h xBar (alloc ηBar) w).2 k = 0 :=
    ⟨hx_ss_eq (alloc ηBar) (halloc_mem ηBar), (hss_ace_zero_iff ηBar).mpr hφ_eq⟩
  have heq_uniq : ∀ x ∈ X, ∀ η : EuclideanSpace ℝ (Fin N), F x (alloc η) w = 0 →
      (∀ k, areaControlError b (h x (alloc η) w).1 (h x (alloc η) w).2 k = 0) →
      x = xBar ∧ η = ηBar := fun x hx η hFx hACE ↦ by
    have hx_eq : x = x_ss_η η := hx_ss_unique (alloc η) (halloc_mem η) x hx hFx
    rw [hx_eq] at hACE
    have hη_eq : η = ηBar := by
      ext k; exact hηBar_uniq k (η.ofLp k) ((hss_ace_zero_iff η).mp hACE k)
    exact ⟨hx_eq.trans (congrArg x_ss_η hη_eq), hη_eq⟩
  -- Step 2: Uniform sector bounds and `τ`-independent reduced Popov decrease `α₁`.
  choose ℓ_fun hℓ_pos r_fun hr_pos hsec_k using fun k ↦
    exists_sector_bounds_agcAreaResponse agcGen uMin uMax uStar α k (hne k)
      (fun i _ ↦ huStar ⟨k, i⟩) (hα_pos k) (hα_sum k) ((hη_all k).2 (ηBar.ofLp k) (hφ_eq k))
  let ℓ : ℝ := Finset.univ.inf' Finset.univ_nonempty ℓ_fun
  let r_sec : ℝ := Finset.univ.inf' Finset.univ_nonempty r_fun
  have hℓ : 0 < ℓ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hℓ_pos k
  have hr_sec : 0 < r_sec := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hr_pos k
  have hsec_unif : ∀ k, ∀ s ∈ Set.Icc (ηBar.ofLp k - r_sec) (ηBar.ofLp k + r_sec),
      ℓ * (s - ηBar.ofLp k) ^ 2 ≤ (s - ηBar.ofLp k) * (φ k s - φ k (ηBar.ofLp k)) ∧
      (s - ηBar.ofLp k) * (φ k s - φ k (ηBar.ofLp k)) ≤ (s - ηBar.ofLp k) ^ 2 ∧
      ℓ * |s - ηBar.ofLp k| ≤ |φ k s - φ k (ηBar.ofLp k)| := fun k s hs ↦ by
    have hrk : r_sec ≤ r_fun k := Finset.inf'_le r_fun (Finset.mem_univ k)
    have hℓk : ℓ ≤ ℓ_fun k := Finset.inf'_le ℓ_fun (Finset.mem_univ k)
    have hsk := hsec_k k s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ⟨(mul_le_mul_of_nonneg_right hℓk (sq_nonneg _)).trans hsk.1, hsk.2.1,
      (mul_le_mul_of_nonneg_right hℓk (abs_nonneg _)).trans hsk.2.2⟩
  obtain ⟨α₁, hα₁, hPopov_dec⟩ :=
    agcPopovLyapunovDeriv_reduced_le hB_stab hℓ hφ_eq fun k s hs ↦ (hsec_unif k s hs).2.2
  -- Step 3: Global `L_ss`-Lipschitzness and right-derivative chain rule for `x_ss_η`.
  obtain ⟨L_ss, hL_ss, hx_ss_d⟩ := hx_ss_deriv
  let U_box : Set (EuclideanSpace ℝ (Σ k : Fin N, Fin (m k))) :=
    {u | ∀ p, uMin.ofLp p ≤ u.ofLp p ∧ u.ofLp p ≤ uMax.ofLp p}
  have hU_box_conv : Convex ℝ U_box := fun u₁ hu₁ u₂ hu₂ a c ha hc hac p ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨(show uMin.ofLp p = a * uMin.ofLp p + c * uMin.ofLp p by
          rw [← add_mul, hac, one_mul]).trans_le
        (add_le_add (mul_le_mul_of_nonneg_left (hu₁ p).1 ha)
          (mul_le_mul_of_nonneg_left (hu₂ p).1 hc)),
      (add_le_add (mul_le_mul_of_nonneg_left (hu₁ p).2 ha)
        (mul_le_mul_of_nonneg_left (hu₂ p).2 hc)).trans_eq (by rw [← add_mul, hac, one_mul])⟩
  have hx_ss_η_lip : ∀ ζ₁ ζ₂, ‖x_ss_η ζ₁ - x_ss_η ζ₂‖ ≤ L_ss * ‖ζ₁ - ζ₂‖ := fun ζ₁ ζ₂ ↦
    (Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun u hu ↦ (hx_ss_d u (hU_box u hu)).1.hasFDerivWithinAt)
      (fun u hu ↦ (hx_ss_d u (hU_box u hu)).2) hU_box_conv (halloc_box ζ₂) (halloc_box ζ₁)).trans
      (mul_le_mul_of_nonneg_left
        (norm_agcAllocation_sub_le agcGen uMin uMax uStar α hα_nn hα_sum ζ₁ ζ₂) hL_ss)
  have hx_ss_η_rderiv : ∀ (η : ℝ → EuclideanSpace ℝ (Fin N)) (s : ℝ)
      (v : EuclideanSpace ℝ (Fin N)), HasDerivWithinAt η v (Set.Ici s) s →
      ∃ w_x : EuclideanSpace ℝ (Fin n),
        HasDerivWithinAt (fun t ↦ x_ss_η (η t)) w_x (Set.Ici s) s ∧ ‖w_x‖ ≤ L_ss * ‖v‖ := by
    intro η s v hηd
    obtain ⟨w_u, hw_ud, hw_un⟩ :=
      hasDerivWithinAt_agcAllocation_comp agcGen uMin uMax uStar α hα_nn hα_sum hηd
    have hd_u := hx_ss_d (alloc (η s)) (halloc_mem (η s))
    exact ⟨Dx_ss (alloc (η s)) w_u, hd_u.1.comp_hasDerivWithinAt (f := alloc ∘ η) s hw_ud,
      (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right hd_u.2
        (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hw_un hL_ss))⟩
  -- Step 4: Boundary-layer quadratic Lyapunov function via converse Hurwitz stability.
  let F_fast : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin n) := fun x η ↦ F x (alloc η) w
  let J_fast : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := fun x η ↦ Jx x (alloc η)
  have hJ_hurwitz : (J_fast xBar ηBar).IsHurwitzStable := by
    obtain ⟨r₀, hr₀, M₀, hM₀, γ₀, hγ₀, hfe⟩ := hfast_exp
    exact ODE.isHurwitzStable_of_localExpDecay (hx_ss_eq (alloc ηBar) (halloc_mem ηBar))
      (hF_deriv xBar hxBar_mem (alloc ηBar) (halloc_mem ηBar))
      ⟨r₀, hr₀, M₀, hM₀, γ₀, hγ₀, hfe (alloc ηBar) (halloc_mem ηBar)⟩
  have halloc_cont : Continuous alloc :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun η₁ η₂ ↦ by
      simpa [dist_eq_norm] using
        norm_agcAllocation_sub_le agcGen uMin uMax uStar α hα_nn hα_sum η₁ η₂).continuous
  have hx_ss_η_cont : ContinuousAt x_ss_η ηBar :=
    (LipschitzWith.of_dist_le_mul (K := L_ss.toNNReal) fun ζ₁ ζ₂ ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal _ hL_ss] using
        hx_ss_η_lip ζ₁ ζ₂).continuous.continuousAt
  have hF_deriv_ev : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N) in 𝓝 (xBar, ηBar),
      HasFDerivAt (fun x ↦ F_fast x p.2) (J_fast p.1 p.2) p.1 :=
    Filter.eventually_of_mem ((hX_open.prod isOpen_univ).mem_nhds ⟨hxBar_mem, trivial⟩)
      fun p hp ↦ hF_deriv p.1 hp.1 (alloc p.2) (halloc_mem p.2)
  have hJ_cont_at : ContinuousAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N) ↦
      J_fast p.1 p.2) (xBar, ηBar) :=
    (hJx_cont.continuousAt ((hX_open.prod hU_open).mem_nhds ⟨hxBar_mem, halloc_mem ηBar⟩)).comp
      (continuous_fst.prodMk (halloc_cont.comp continuous_snd)).continuousAt
  obtain ⟨r_y0, r_η0, b₁, b₂, b₃, α₂, W, DW, hr_y0, hr_η0, hb₁, hb₂, hb₃, hα₂,
    hW_bounds, hW_deriv, hW_decay⟩ :=
    ODE.exists_boundaryLayer_lyapunov_of_isHurwitzStable (F_fast := F_fast) (x_ss := x_ss_η)
      (xBar := xBar) (ηBar := ηBar) (J := J_fast) rfl hx_ss_η_cont
      (Eventually.of_forall fun η ↦ hx_ss_eq (alloc η) (halloc_mem η))
      hF_deriv_ev hJ_cont_at hJ_hurwitz
  -- Step 5: Shrink radii so `y + x_ss_η η ∈ X` and `η ∈ Metric.ball ηBar r_sec`.
  obtain ⟨ρ_X, hρ_X, hball_X⟩ := Metric.isOpen_iff.mp hX_open xBar hxBar_mem
  let r_y : ℝ := min r_y0 (ρ_X / 2)
  let r_η : ℝ := min r_η0 (min r_sec (ρ_X / (2 * (L_ss + 1))))
  have hr_y : 0 < r_y := lt_min hr_y0 (half_pos hρ_X)
  have hr_η : 0 < r_η := lt_min hr_η0 (lt_min hr_sec (by positivity))
  have hmem_X : ∀ y η, ‖y‖ < r_y → ‖η - ηBar‖ < r_η → y + x_ss_η η ∈ X := fun y η hy hη ↦ by
    apply hball_X; rw [Metric.mem_ball, dist_eq_norm,
      show y + x_ss_η η - xBar = y + (x_ss_η η - x_ss_η ηBar) by abel]
    have h1 : ‖y‖ < ρ_X / 2 := hy.trans_le (min_le_right _ _)
    have h2 : ‖η - ηBar‖ < ρ_X / (2 * (L_ss + 1)) :=
      hη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h3 : L_ss * ‖η - ηBar‖ ≤ ρ_X / 2 := (mul_le_mul_of_nonneg_left h2.le hL_ss).trans
      ((mul_le_mul_of_nonneg_right (by linarith : L_ss ≤ L_ss + 1) (by positivity)).trans_eq
        (by field_simp [(by linarith : (0 : ℝ) < L_ss + 1).ne']))
    exact (norm_add_le _ _).trans_lt (by linarith [hx_ss_η_lip η ηBar])
  -- Step 6: `τ`-independent coupling constants `β₁, L_gred, L_gy` and universal `τStar`.
  obtain ⟨Lh, hLh, hLip_h⟩ := hh_lip
  let dMax : ℝ := Finset.univ.sup' Finset.univ_nonempty d
  have hdMax_nn : 0 ≤ dMax := (hB_stab.pos 0).le.trans (Finset.le_sup' d (Finset.mem_univ 0))
  let C_ace : ℝ := Real.sqrt (∑ k : Fin N, (1 + b k) ^ 2)
  let β₁ : ℝ := dMax * C_ace * Lh
  let L_gred : ℝ := Real.sqrt (∑ i : Fin N, ∑ j : Fin N, (B i j) ^ 2)
  let L_gy : ℝ := C_ace * Lh
  have hβ₁ : 0 ≤ β₁ := by positivity
  have hLgred : 0 ≤ L_gred := by positivity
  have hLgy : 0 ≤ L_gy := by positivity
  let εStar : ℝ := ODE.localSingPertThreshold α₁ β₁ α₂ b₃ L_ss L_gred L_gy
  have hεStar : 0 < εStar := ODE.localSingPertThreshold_pos hα₁ hα₂ hb₃ hL_ss hLgy
  let τStar : ℝ := 2 / εStar
  refine ⟨τStar, by positivity, fun τ hτ_ge ↦ ⟨xBar, hxBar_mem, ηBar, heq_hold, heq_uniq, ?_⟩⟩
  -- Step 7: Apply `exists_threshold_localExpDecay_twoTimescale_of_lyapunov_rightDeriv`.
  let τMin : ℝ := Finset.univ.inf' Finset.univ_nonempty τ
  have hτMin_ge : τStar ≤ τMin := Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ hτ_ge k
  have hτMin_pos : 0 < τMin := lt_of_lt_of_le (by positivity) hτMin_ge
  have hτ_pos : ∀ k, 0 < τ k :=
    fun k ↦ lt_of_lt_of_le hτMin_pos (Finset.inf'_le τ (Finset.mem_univ k))
  let ε : ℝ := τMin⁻¹
  have hε0 : 0 < ε := inv_pos.mpr hτMin_pos
  have hε_lt : ε < εStar := by
    have h1 : ε ≤ τStar⁻¹ := inv_anti₀ (by positivity) hτMin_ge
    have h2 : τStar⁻¹ = εStar / 2 := by dsimp [τStar]; field_simp [hεStar.ne']
    linarith
  have hτ_inv_le : ∀ k, 0 ≤ (τ k)⁻¹ ∧ (τ k)⁻¹ ≤ ε := fun k ↦
    ⟨inv_nonneg.mpr (hτ_pos k).le, inv_anti₀ hτMin_pos (Finset.inf'_le τ (Finset.mem_univ k))⟩
  obtain ⟨hc₁, hc₂, hVs_quad⟩ := agcPopovLyapunov_quadratic_bounds hB_stab.pos hτ_pos hℓ zero_lt_one
    (fun k ↦ continuous_agcAreaResponse agcGen uMin uMax uStar α k)
    (fun k s hs ↦ ⟨(hsec_unif k s hs).1, by simpa using (hsec_unif k s hs).2.1⟩)
  let G_slow := agcClosedLoopSlowField agcGen uMin uMax uStar α b τ h w
  let g_red : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun η ↦
    WithLp.toLp 2 fun k ↦ (τ k)⁻¹ * (B *ᵥ fun j ↦ φ j (η.ofLp j) - ΔPL j) k
  let ΔACE : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) → Fin N → ℝ := fun x η k ↦
    areaControlError b (h x (alloc η) w).1 (h x (alloc η) w).2 k -
      areaControlError b (h (x_ss_η η) (alloc η) w).1 (h (x_ss_η η) (alloc η) w).2 k
  have hG_split : ∀ y η, G_slow (y + x_ss_η η) η =
      g_red η + WithLp.toLp 2 fun k ↦ (τ k)⁻¹ * (-ΔACE (y + x_ss_η η) η k) := fun y η ↦ by
    ext k; simp only [G_slow, agcClosedLoopSlowField_apply, PiLp.add_apply, g_red, ΔACE,
      ← hss_neg_ace η k]; ring
  have hΔACE_norm : ∀ y η, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
      ‖WithLp.toLp 2 fun k ↦ -ΔACE (y + x_ss_η η) η k‖ ≤ C_ace * Lh * ‖y‖ := fun y η hy hη ↦ by
    rw [show (WithLp.toLp 2 fun k ↦ -ΔACE (y + x_ss_η η) η k) =
      -WithLp.toLp 2 (ΔACE (y + x_ss_η η) η) by ext k; simp, norm_neg]
    simpa only [add_sub_cancel_right] using norm_toLp_ace_sub_le hb hLh
      (hLip_h (alloc η) (halloc_mem η) (y + x_ss_η η) (hmem_X y η hy hη)
        (x_ss_η η) (hx_ss_mem (alloc η) (halloc_mem η)))
  have hVs_decay : ∀ y η, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
      agcPopovLyapunovDeriv d τ φ ηBar η (G_slow (y + x_ss_η η) η) ≤
        -α₁ * ‖η - ηBar‖ ^ 2 + β₁ * ‖η - ηBar‖ * ‖y‖ := fun y η hy hη ↦ by
    rw [hG_split y η, map_add]
    have hη_sec : η ∈ Metric.ball ηBar r_sec := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hpert : agcPopovLyapunovDeriv d τ φ ηBar η
        (WithLp.toLp 2 fun k ↦ (τ k)⁻¹ * (-ΔACE (y + x_ss_η η) η k)) ≤
        β₁ * ‖η - ηBar‖ * ‖y‖ := by
      rw [agcPopovLyapunovDeriv_apply_inv_mul (fun k ↦ (hτ_pos k).ne')]
      let v₁ : EuclideanSpace ℝ (Fin N) :=
        WithLp.toLp 2 fun k ↦ d k * (φ k (η.ofLp k) - φ k (ηBar.ofLp k))
      let v₂ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun k ↦ -ΔACE (y + x_ss_η η) η k
      have hinner : ∑ k : Fin N, d k * (φ k (η.ofLp k) - φ k (ηBar.ofLp k)) *
            (-ΔACE (y + x_ss_η η) η k) = ⟪v₁, v₂⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, v₁, v₂]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hv₁ : ‖v₁‖ ≤ dMax * ‖η - ηBar‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simp only [v₁, PiLp.sub_apply, Real.norm_eq_abs]
        have habs : |d k * (φ k (η.ofLp k) - φ k (ηBar.ofLp k))| ≤
            dMax * |η.ofLp k - ηBar.ofLp k| := by
          rw [abs_mul, abs_of_pos (hB_stab.pos k)]
          exact mul_le_mul (Finset.le_sup' d (Finset.mem_univ k))
            (abs_agcAreaResponse_sub_le agcGen uMin uMax uStar α k (hα_nn k) (hα_sum k) _ _)
            (abs_nonneg _) hdMax_nn
        exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (mul_pow _ _ 2)
      rw [hinner]
      exact (le_abs_self _).trans ((abs_real_inner_le_norm v₁ v₂).trans
        ((mul_le_mul hv₁ (hΔACE_norm y η hy hη) (norm_nonneg _) (by positivity)).trans_eq
          (by dsimp [β₁]; ring)))
    exact add_le_add (hPopov_dec τ hτ_pos η hη_sec) hpert
  have hG_speed : ∀ y η, ‖y‖ < r_y → ‖η - ηBar‖ < r_η →
      ‖G_slow (y + x_ss_η η) η‖ ≤ ε * (L_gred * ‖η - ηBar‖ + L_gy * ‖y‖) := fun y η hy hη ↦ by
    rw [hG_split y η]
    have hg1 : ‖g_red η‖ ≤ ε * (L_gred * ‖η - ηBar‖) := by
      refine (norm_toLp_inv_mul_le hε0.le hτ_inv_le _).trans ?_
      rw [show (fun j ↦ φ j (η.ofLp j) - ΔPL j) = fun j ↦ φ j (η.ofLp j) - φ j (ηBar.ofLp j) from
        funext fun j ↦ by rw [hφ_eq j]]
      exact mul_le_mul_of_nonneg_left ((norm_toLp_mulVec_le B _).trans
        (mul_le_mul_of_nonneg_left
          (norm_toLp_agcAreaResponse_sub_le agcGen uMin uMax uStar α hα_nn hα_sum η ηBar)
          hLgred)) hε0.le
    have hg2 : ‖WithLp.toLp 2 fun k ↦ (τ k)⁻¹ * (-ΔACE (y + x_ss_η η) η k)‖ ≤
        ε * (L_gy * ‖y‖) := (norm_toLp_inv_mul_le hε0.le hτ_inv_le _).trans
      (mul_le_mul_of_nonneg_left (hΔACE_norm y η hy hη) hε0.le)
    exact (norm_add_le _ _).trans ((add_le_add hg1 hg2).trans_eq (by ring))
  obtain ⟨δ, hδ, K, hK, lam, hlam, hstab⟩ :=
    ODE.exists_threshold_localExpDecay_twoTimescale_of_lyapunov_rightDeriv
      hr_y hr_η hb₁ hb₂ hb₃ hα₂ hc₁ hc₂ hα₁ hβ₁ hL_ss hLgred hLgy hε0 hε_lt rfl
      (fun ζ₁ _ ζ₂ _ ↦ hx_ss_η_lip ζ₁ ζ₂) (fun η s v _ hηd ↦ hx_ss_η_rderiv η s v hηd)
      hW_bounds hW_deriv
      (fun y η hy hη ↦ hW_decay y η (hy.trans_le (min_le_left _ _)) (hη.trans_le (min_le_left _ _)))
      (fun η hη ↦ hVs_quad η (Metric.ball_subset_ball
        ((min_le_right _ _).trans (min_le_left _ _)) hη))
      (fun η _ ↦ hasFDerivAt_agcPopovLyapunov d τ φ
        (fun k ↦ continuous_agcAreaResponse agcGen uMin uMax uStar α k) ηBar η)
      hVs_decay hG_speed
  refine ⟨δ, hδ, K, hK, lam, hlam, fun x η hx_c hη_c hx_d hη_d hx0 hη0 ↦ ?_⟩
  have hdec := hstab x η hx_c hη_c hx_d hη_d hx0 hη0
  have hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ X := fun t ht ↦ by
    have h1 := hdec t ht
    simpa only [sub_add_cancel] using hmem_X (x t - x_ss_η (η t)) (η t) h1.2.1 h1.1
  refine ⟨fun t ht ↦ ⟨hx_mem t ht, (hdec t ht).2.2⟩, fun k ↦ ?_⟩
  -- Step 8: `ACE_k(t) → 0` by exponential squeeze.
  let C_k : ℝ := (1 + b k) * Lh * (1 + L_ss) + L_gred
  have hC_k : 0 ≤ C_k :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith [hb k]) hLh) (by linarith)) hLgred
  let C_tot : ℝ := C_k * K * (‖x 0 - xBar‖ + ‖η 0 - ηBar‖)
  refine squeeze_zero_norm' ?_ (by
    simpa only [Function.comp_def, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id)).const_mul C_tot)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]
  have hace_split : areaControlError b (h (x t) (alloc (η t)) w).1 (h (x t) (alloc (η t)) w).2 k =
      ΔACE (x t) (η t) k - (B *ᵥ fun j ↦ φ j ((η t).ofLp j) - φ j (ηBar.ofLp j)) k := by
    have hss := hss_neg_ace (η t) k
    rw [show (fun j ↦ φ j ((η t).ofLp j) - ΔPL j) =
      fun j ↦ φ j ((η t).ofLp j) - φ j (ηBar.ofLp j) from funext fun j ↦ by rw [hφ_eq j]] at hss
    dsimp only [ΔACE]; linarith
  have h1 : |ΔACE (x t) (η t) k| ≤ (1 + b k) * Lh * ‖x t - x_ss_η (η t)‖ :=
    abs_ace_sub_le hb (hLip_h (alloc (η t)) (halloc_mem (η t)) (x t) (hx_mem t ht)
      (x_ss_η (η t)) (hx_ss_mem (alloc (η t)) (halloc_mem (η t)))) k
  have h2 : |(B *ᵥ fun j ↦ φ j ((η t).ofLp j) - φ j (ηBar.ofLp j)) k| ≤ L_gred * ‖η t - ηBar‖ := by
    have hk := PiLp.norm_apply_le (WithLp.toLp 2 (B *ᵥ fun j ↦
      φ j ((η t).ofLp j) - φ j (ηBar.ofLp j))) k
    simp only [Real.norm_eq_abs] at hk
    exact hk.trans ((norm_toLp_mulVec_le B _).trans (mul_le_mul_of_nonneg_left
      (norm_toLp_agcAreaResponse_sub_le agcGen uMin uMax uStar α hα_nn hα_sum (η t) ηBar) hLgred))
  have h3 : ‖x t - x_ss_η (η t)‖ ≤ ‖x t - xBar‖ + L_ss * ‖η t - ηBar‖ := by
    rw [show x t - x_ss_η (η t) = (x t - xBar) - (x_ss_η (η t) - x_ss_η ηBar) by abel]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hx_ss_η_lip (η t) ηBar))
  have h4 : |areaControlError b (h (x t) (alloc (η t)) w).1 (h (x t) (alloc (η t)) w).2 k| ≤
      C_k * (‖x t - xBar‖ + ‖η t - ηBar‖) := by
    rw [hace_split]
    have htri := abs_sub (ΔACE (x t) (η t) k)
      ((B *ᵥ fun j ↦ φ j ((η t).ofLp j) - φ j (ηBar.ofLp j)) k)
    have hb_nn : 0 ≤ (1 + b k) * Lh := mul_nonneg (by linarith [hb k]) hLh
    have h13 := mul_le_mul_of_nonneg_left h3 hb_nn
    have hrem : 0 ≤ (1 + b k) * Lh * L_ss * ‖x t - xBar‖ +
        (1 + b k) * Lh * ‖η t - ηBar‖ + L_gred * ‖x t - xBar‖ := by positivity
    dsimp only [C_k]; linarith [htri, h1, h2, h13, hrem]
  exact h4.trans ((mul_le_mul_of_nonneg_left (hdec t ht).2.2 hC_k).trans_eq
    (by dsimp only [C_tot]; ring))
end Theorem35

/-! ### 3. Two-Area AC Swing-Equation Witness with Active Saturation -/

section TwoAreaSwingWitness

private lemma twoAreaSwing_exp_decay
    (A_clm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA0 : ∀ z : EuclideanSpace ℝ (Fin 3), (A_clm z).ofLp 0 = -3 * z.ofLp 0 - z.ofLp 2)
    (hA1 : ∀ z : EuclideanSpace ℝ (Fin 3), (A_clm z).ofLp 1 = -4 * z.ofLp 1 + z.ofLp 2)
    (hA2 : ∀ z : EuclideanSpace ℝ (Fin 3), (A_clm z).ofLp 2 = z.ofLp 0 - z.ofLp 1)
    (y₀ : EuclideanSpace ℝ (Fin 3)) :
    let z : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ NormedSpace.exp (t • A_clm) y₀
    ContinuousOn z (Set.Ici 0) ∧ z 0 = y₀ ∧
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z (A_clm (z t)) (Set.Ici 0) t) ∧
      ∀ t ≥ (0 : ℝ), ‖z t‖ ≤ 2 * Real.exp (-(1 / 12 : ℝ) * t) * ‖y₀‖ := by
  intro z
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (A_clm (z t)) t := fun t ↦ by
    simpa [z] using (hasDerivAt_exp_smul_const' A_clm t).clm_apply (hasDerivAt_const t y₀)
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz_deriv t).continuousAt
  have hz0 : z 0 = y₀ := by simp [z]
  refine ⟨hz_cont.continuousOn, hz0, fun t _ ↦ (hz_deriv t).hasDerivWithinAt, fun t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ 4 * (z s).ofLp 0 ^ 2 + 4 * (z s).ofLp 1 ^ 2 + 4 * (z s).ofLp 2 ^ 2 +
    2 * (z s).ofLp 0 * (z s).ofLp 2 - 2 * (z s).ofLp 1 * (z s).ofLp 2
  let V' : ℝ → ℝ := fun s ↦ -(22 * (z s).ofLp 0 ^ 2 + 30 * (z s).ofLp 1 ^ 2 + 4 * (z s).ofLp 2 ^ 2 +
    4 * (z s).ofLp 0 * (z s).ofLp 1 + 6 * (z s).ofLp 0 * (z s).ofLp 2 -
    8 * (z s).ofLp 1 * (z s).ofLp 2)
  have hzc : ∀ i : Fin 3, ∀ s : ℝ,
      HasDerivAt (fun u ↦ (z u).ofLp i) ((A_clm (z s)).ofLp i) s := fun i s ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s (hz_deriv s)
  have hVd : ∀ s : ℝ, HasDerivAt V (V' s) s := fun s ↦ by
    have hpow (i : Fin 3) : HasDerivAt (fun u ↦ (z u).ofLp i ^ 2)
        (2 * (z s).ofLp i * (A_clm (z s)).ofLp i) s := by
      simpa [mul_comm, mul_assoc] using (hzc i s).fun_pow 2
    refine ((((((hpow 0).const_mul 4).add ((hpow 1).const_mul 4)).add
      ((hpow 2).const_mul 4)).add (((hzc 0 s).const_mul 2).mul (hzc 2 s))).sub
      (((hzc 1 s).const_mul 2).mul (hzc 2 s))).congr_deriv ?_
    dsimp only [V']; rw [hA0 (z s), hA1 (z s), hA2 (z s)]; ring
  have hnorm_sq : ∀ s : ℝ, ‖z s‖ ^ 2 = (z s).ofLp 0 ^ 2 + (z s).ofLp 1 ^ 2 + (z s).ofLp 2 ^ 2 :=
    fun s ↦ by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  have hq := (ODE.quadraticLyapunov_exp_decay (p := z) (V := V) (V' := V') (a := (0 : ℝ))
    (c₁ := (2 : ℝ)) (c₂ := (6 : ℝ)) (c₃ := (1 : ℝ)) (by norm_num) (by norm_num) zero_le_one
    (continuous_iff_continuousAt.mpr fun s ↦ (hVd s).continuousAt).continuousOn
    (fun s _ ↦ (hVd s).hasDerivWithinAt)
    (fun s _ ↦ by
      rw [hnorm_sq s]; dsimp only [V]
      nlinarith [sq_nonneg ((z s).ofLp 0 + (z s).ofLp 2), sq_nonneg ((z s).ofLp 1 - (z s).ofLp 2)])
    (fun s _ ↦ by
      rw [hnorm_sq s]; dsimp only [V]
      nlinarith [sq_nonneg ((z s).ofLp 0 - (z s).ofLp 2), sq_nonneg ((z s).ofLp 1 + (z s).ofLp 2)])
    (fun s _ ↦ by
      rw [hnorm_sq s]; dsimp only [V']
      nlinarith [sq_nonneg (2 * (z s).ofLp 2 + 3 / 2 * (z s).ofLp 0 - 2 * (z s).ofLp 1),
        sq_nonneg (4 * (z s).ofLp 0 + 5 / 2 * (z s).ofLp 1),
        sq_nonneg ((z s).ofLp 0), sq_nonneg ((z s).ofLp 1), sq_nonneg ((z s).ofLp 2)])
    ht).2
  have hsqrt : Real.sqrt (6 / 2 : ℝ) ≤ 2 := by
    rw [show (6 / 2 : ℝ) = 3 by norm_num]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hz0, sub_zero, show (1 / (2 * 6) : ℝ) = 1 / 12 by norm_num] at hq
  exact hq.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)) (Real.exp_nonneg _)).trans_eq (by ring))

/-- **Intended-domain non-vacuity witness for closed-loop AGC stability**: a two-area,
three-state AC
swing-equation power system (`N = 2, n = 3`) with three generators in area `0` (including a
non-AGC fixed generator `(0, 2)` and an actively saturated AGC generator `(0, 0)` at equilibrium),
two AGC generators in area `1`, heterogeneous frequency response characteristics
(`β_0 = 3 ≠ 4 = β_1`), mixed overbiased/underbiased frequency bias tuning (`b = ![5, 2]`), and
nonzero load disturbances (`ΔPL = ![5 / 2, -1]`). Invokes `agc_closedLoop_stability` directly and
certifies active saturation at the unique equilibrium `(0, ![3, -1])`. -/
theorem agc_twoArea_swing_witness :
    let m : Fin 2 → ℕ := ![3, 2]
    let agcGen : ∀ k : Fin 2, Finset (Fin (m k)) := fun k ↦ match k with
      | 0 => {(0 : Fin 3), (1 : Fin 3)} | 1 => Finset.univ
    let uMin : EuclideanSpace ℝ (Σ k : Fin 2, Fin (m k)) := WithLp.toLp 2 fun p ↦ match p with
      | ⟨0, i⟩ => (![-1, -4, 2] : Fin 3 → ℝ) i | ⟨1, i⟩ => (![-2, -3] : Fin 2 → ℝ) i
    let uMax : EuclideanSpace ℝ (Σ k : Fin 2, Fin (m k)) := WithLp.toLp 2 fun p ↦ match p with
      | ⟨0, i⟩ => (![1, 4, 2] : Fin 3 → ℝ) i | ⟨1, i⟩ => (![2, 3] : Fin 2 → ℝ) i
    let uStar : EuclideanSpace ℝ (Σ k : Fin 2, Fin (m k)) := WithLp.toLp 2 fun p ↦ match p with
      | ⟨0, i⟩ => (![0, 0, 2] : Fin 3 → ℝ) i | ⟨1, i⟩ => (![0, 0] : Fin 2 → ℝ) i
    let α : ∀ k : Fin 2, Fin (m k) → ℝ := fun k ↦ match k with
      | 0 => (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) | 1 => (![1 / 3, 2 / 3] : Fin 2 → ℝ)
    let D_load : Fin 2 → ℝ := ![1, 2]
    let R : ∀ k : Fin 2, Fin (m k) → ℝ := fun k ↦ match k with
      | 0 => (![1, 2, 2] : Fin 3 → ℝ) | 1 => (![1, 1] : Fin 2 → ℝ)
    let ΔPL : Fin 2 → ℝ := ![5 / 2, -1]
    let b : Fin 2 → ℝ := ![5, 2]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ΔPL
    let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Σ k : Fin 2, Fin (m k)) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun x u w' ↦
      WithLp.toLp 2 ![-3 * x.ofLp 0 - x.ofLp 2 + (areaGenChange u uStar 0 - w'.ofLp 0),
        -4 * x.ofLp 1 + x.ofLp 2 + (areaGenChange u uStar 1 - w'.ofLp 1), x.ofLp 0 - x.ofLp 1]
    let h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Σ k : Fin 2, Fin (m k)) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun x _ _ ↦ (WithLp.toLp 2 ![x.ofLp 0, x.ofLp 1], WithLp.toLp 2 ![x.ofLp 2, -x.ofLp 2])
    let ηBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, -1]
    areaFRC D_load R 0 = 3 ∧ areaFRC D_load R 1 = 4 ∧ (⟨2, by decide⟩ : Fin (m 0)) ∉ agcGen 0 ∧
      uMax.ofLp ⟨0, (0 : Fin 3)⟩ < uStar.ofLp ⟨0, (0 : Fin 3)⟩ + α 0 (0 : Fin 3) * ηBar.ofLp 0 ∧
      (agcAllocation agcGen uMin uMax uStar α ηBar).ofLp ⟨0, (0 : Fin 3)⟩ =
        uMax.ofLp ⟨0, (0 : Fin 3)⟩ ∧
      ∃ τStar > (0 : ℝ), ∀ τ : Fin 2 → ℝ, (∀ k, τStar ≤ τ k) →
        (F 0 (agcAllocation agcGen uMin uMax uStar α ηBar) w = 0 ∧
          ∀ k, areaControlError b
            (h 0 (agcAllocation agcGen uMin uMax uStar α ηBar) w).1
            (h 0 (agcAllocation agcGen uMin uMax uStar α ηBar) w).2 k = 0) ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), ∀ η : EuclideanSpace ℝ (Fin 2),
          F x (agcAllocation agcGen uMin uMax uStar α η) w = 0 →
          (∀ k, areaControlError b
            (h x (agcAllocation agcGen uMin uMax uStar α η) w).1
            (h x (agcAllocation agcGen uMin uMax uStar α η) w).2 k = 0) → x = 0 ∧ η = ηBar) ∧
        ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ lam > (0 : ℝ),
          ∀ (x : ℝ → EuclideanSpace ℝ (Fin 3)) (η : ℝ → EuclideanSpace ℝ (Fin 2)),
            ContinuousOn x (Set.Ici 0) → ContinuousOn η (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt x (F (x t) (agcAllocation agcGen uMin uMax uStar α (η t)) w)
                (Set.Ici 0) t) →
            (∀ t ∈ Set.Ici (0 : ℝ),
              HasDerivWithinAt η
                (agcClosedLoopSlowField agcGen uMin uMax uStar α b τ h w (x t) (η t))
                (Set.Ici 0) t) →
            ‖x 0‖ < δ → ‖η 0 - ηBar‖ < δ →
            (∀ t ≥ (0 : ℝ),
              ‖x t‖ + ‖η t - ηBar‖ ≤ K * Real.exp (-lam * t) * (‖x 0‖ + ‖η 0 - ηBar‖)) ∧
            ∀ k : Fin 2, Filter.Tendsto
              (fun t ↦ areaControlError b
                (h (x t) (agcAllocation agcGen uMin uMax uStar α (η t)) w).1
                (h (x t) (agcAllocation agcGen uMin uMax uStar α (η t)) w).2 k)
              Filter.atTop (nhds 0) := by
  intro m agcGen uMin uMax uStar α D_load R ΔPL b w F h ηBar
  let A_mat : Matrix (Fin 3) (Fin 3) ℝ := ![![-3, 0, -1], ![0, -4, 1], ![1, -1, 0]]
  let A_clm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (Matrix.toEuclideanLin A_mat).toContinuousLinearMap
  have hA0 : ∀ z : EuclideanSpace ℝ (Fin 3), (A_clm z).ofLp 0 = -3 * z.ofLp 0 - z.ofLp 2 := fun z ↦
    by change (A_mat *ᵥ z.ofLp) 0 = _; simp [A_mat, mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hA1 : ∀ z : EuclideanSpace ℝ (Fin 3), (A_clm z).ofLp 1 = -4 * z.ofLp 1 + z.ofLp 2 := fun z ↦
    by change (A_mat *ᵥ z.ofLp) 1 = _; simp [A_mat, mulVec, dotProduct, Fin.sum_univ_three]
  have hA2 : ∀ z : EuclideanSpace ℝ (Fin 3), (A_clm z).ofLp 2 = z.ofLp 0 - z.ofLp 1 := fun z ↦
    by change (A_mat *ᵥ z.ofLp) 2 = _; simp [A_mat, mulVec, dotProduct, Fin.sum_univ_three]; ring
  let c_in : EuclideanSpace ℝ (Σ k : Fin 2, Fin (m k)) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 3) := fun u w' ↦
    WithLp.toLp 2 ![areaGenChange u uStar 0 - w'.ofLp 0, areaGenChange u uStar 1 - w'.ofLp 1, 0]
  have hF_aff : ∀ x u w', F x u w' = A_clm x + c_in u w' := fun x u w' ↦ by
    ext i; fin_cases i
    · change (F x u w').ofLp 0 = (A_clm x).ofLp 0 + (c_in u w').ofLp 0; rw [hA0 x]; simp [F, c_in]
    · change (F x u w').ofLp 1 = (A_clm x).ofLp 1 + (c_in u w').ofLp 1; rw [hA1 x]; simp [F, c_in]
    · change (F x u w').ofLp 2 = (A_clm x).ofLp 2 + (c_in u w').ofLp 2; rw [hA2 x]; simp [F, c_in]
  let x_ss : EuclideanSpace ℝ (Σ k : Fin 2, Fin (m k)) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 3) := fun u w' ↦
    let d0 := areaGenChange u uStar 0 - w'.ofLp 0; let d1 := areaGenChange u uStar 1 - w'.ofLp 1
    WithLp.toLp 2 ![(d0 + d1) / 7, (d0 + d1) / 7, d0 - 3 * ((d0 + d1) / 7)]
  let L_ss_clm : EuclideanSpace ℝ (Σ k : Fin 2, Fin (m k)) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦
          let s0 := ∑ i : Fin (m 0), u.ofLp ⟨0, i⟩; let s1 := ∑ i : Fin (m 1), u.ofLp ⟨1, i⟩
          WithLp.toLp 2 ![(s0 + s1) / 7, (s0 + s1) / 7, s0 - 3 * ((s0 + s1) / 7)]
        map_add' := fun u v ↦ by
          ext i; fin_cases i <;> simp [PiLp.add_apply, Finset.sum_add_distrib] <;> ring
        map_smul' := fun r u ↦ by
          ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] <;> ring }
  have hx_ss_aff : ∀ u, x_ss u w = L_ss_clm u + x_ss 0 w := fun u ↦ by
    ext i; fin_cases i <;>
      simp [x_ss, L_ss_clm, areaGenChange_def, PiLp.add_apply, Finset.sum_sub_distrib] <;> ring
  have hx_ss_sol : ∀ u, F (x_ss u w) u w = 0 := fun u ↦ by
    ext i; fin_cases i <;> simp [F, x_ss] <;> ring
  have hβ0 : areaFRC D_load R 0 = 3 := by
    rw [areaFRC_def]; change (1 : ℝ) + ∑ i : Fin 3, ((![1, 2, 2] : Fin 3 → ℝ) i)⁻¹ = 3
    rw [Fin.sum_univ_three]; norm_num
  have hβ1 : areaFRC D_load R 1 = 4 := by
    rw [areaFRC_def]; change (2 : ℝ) + ∑ i : Fin 2, ((![1, 1] : Fin 2 → ℝ) i)⁻¹ = 4
    rw [Fin.sum_univ_two]; norm_num
  have hsat_lt : uMax.ofLp ⟨0, (0 : Fin 3)⟩ <
      uStar.ofLp ⟨0, (0 : Fin 3)⟩ + α 0 (0 : Fin 3) * ηBar.ofLp 0 := by
    change (1 : ℝ) < 0 + (1 / 2 : ℝ) * 3; norm_num
  have hsat_eq : (agcAllocation agcGen uMin uMax uStar α ηBar).ofLp ⟨0, (0 : Fin 3)⟩ =
      uMax.ofLp ⟨0, (0 : Fin 3)⟩ :=
    (agcAllocation_apply_of_mem agcGen uMin uMax uStar α ηBar
      (by decide : (⟨0, by decide⟩ : Fin (m 0)) ∈ agcGen 0)).trans
      (sat_eq_hi_of_ge (by change (-1 : ℝ) ≤ 1; norm_num) hsat_lt.le)
  obtain ⟨τStar, hτStar, hτ_all⟩ := agc_closedLoop_stability (N := 2) (n := 3) (nw := 2) (m := m)
    agcGen uMin uMax uStar α D_load R ΔPL b w Set.univ Set.univ F h x_ss
    (fun _ _ ↦ A_clm) (fun _ ↦ L_ss_clm)
    (fun ⟨k, i⟩ ↦ by
      fin_cases k <;> (dsimp [m] at i; fin_cases i <;> simp [uMin, uStar, uMax]))
    (fun k i hi ↦ by
      fin_cases k
      · dsimp [m] at i; fin_cases i
        · change 0 < (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) 0; norm_num
        · change 0 < (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) 1; norm_num
        · change (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) at hi; exact absurd hi (by decide)
      · dsimp [m] at i; fin_cases i <;> simp [α])
    (fun k ↦ by
      fin_cases k
      · change ∑ i ∈ ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)),
          (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) i = 1; simp; norm_num
      · change ∑ i : Fin 2, (![1 / 3, 2 / 3] : Fin 2 → ℝ) i = 1; rw [Fin.sum_univ_two]; norm_num)
    (fun k ↦ by fin_cases k <;> simp [D_load])
    (fun k i ↦ by fin_cases k <;> (dsimp [m] at i; fin_cases i <;> simp [R]))
    (fun k ↦ by fin_cases k <;> simp [b]) isOpen_univ isOpen_univ (fun _ _ ↦ trivial)
    ⟨2, by norm_num, fun _ _ x₁ _ x₂ _ ↦ by
      rw [Prod.norm_def]; refine max_le ?_ ?_ <;> refine le_of_sq_le_sq ?_ (by positivity) <;>
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_three]
      · simp only [h, Prod.fst_sub, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        nlinarith [sq_nonneg (x₁.ofLp 0 - x₂.ofLp 0), sq_nonneg (x₁.ofLp 1 - x₂.ofLp 1),
          sq_nonneg (x₁.ofLp 2 - x₂.ofLp 2)]
      · simp only [h, Prod.snd_sub, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        nlinarith [sq_nonneg (x₁.ofLp 0 - x₂.ofLp 0), sq_nonneg (x₁.ofLp 1 - x₂.ofLp 1),
          sq_nonneg (x₁.ofLp 2 - x₂.ofLp 2)]⟩
    (fun x _ u _ ↦ by
      rw [show (fun x' ↦ F x' u w) = fun x' ↦ A_clm x' + c_in u w from
        funext fun x' ↦ hF_aff x' u w]
      exact A_clm.hasFDerivAt.add_const (c_in u w))
    continuousOn_const (fun _ _ ↦ trivial) (fun u _ ↦ hx_ss_sol u)
    (fun u _ x _ hFx ↦ by
      have h0 : -3 * x.ofLp 0 - x.ofLp 2 + (areaGenChange u uStar 0 - w.ofLp 0) = 0 := by
        simpa [F] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hFx
      have h1 : -4 * x.ofLp 1 + x.ofLp 2 + (areaGenChange u uStar 1 - w.ofLp 1) = 0 := by
        simpa [F] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hFx
      have h2 : x.ofLp 0 - x.ofLp 1 = 0 := by
        simpa [F] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hFx
      ext i; fin_cases i <;> (dsimp [x_ss]; linarith))
    ⟨‖L_ss_clm‖, norm_nonneg _, fun u _ ↦ ⟨by
      rw [show (fun u' ↦ x_ss u' w) = fun u' ↦ L_ss_clm u' + x_ss 0 w from funext hx_ss_aff]
      exact L_ss_clm.hasFDerivAt.add_const (x_ss 0 w), le_rfl⟩⟩
    ⟨1, one_pos, 2, by norm_num, 1 / 12, by norm_num, fun u _ y _ ↦ by
      obtain ⟨hz_c, _, hz_d, hz_dec⟩ := twoAreaSwing_exp_decay A_clm hA0 hA1 hA2 (y - x_ss u w)
      refine ⟨fun t ↦ x_ss u w + NormedSpace.exp (t • A_clm) (y - x_ss u w),
        continuousOn_const.add hz_c, by simp, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · refine ((hz_d t ht).const_add (x_ss u w)).congr_deriv ?_
        have hF0 := hx_ss_sol u; rw [hF_aff] at hF0; dsimp only; rw [hF_aff, map_add]
        calc A_clm (NormedSpace.exp (t • A_clm) (y - x_ss u w))
            = A_clm (NormedSpace.exp (t • A_clm) (y - x_ss u w)) +
                (A_clm (x_ss u w) + c_in u w) := by rw [hF0, add_zero]
          _ = A_clm (x_ss u w) + A_clm (NormedSpace.exp (t • A_clm) (y - x_ss u w)) +
                c_in u w := by abel
      · simpa only [add_sub_cancel_left] using hz_dec t ht⟩
    (fun u _ j k ↦ by fin_cases j <;> fin_cases k <;> simp [h, x_ss])
    (fun u _ ↦ by rw [Fin.sum_univ_two]; simp [h, x_ss])
    (fun u _ ↦ by
      let ω := (areaGenChange u uStar 0 - w.ofLp 0 + (areaGenChange u uStar 1 - w.ofLp 1)) / 7
      refine ⟨fun k i ↦ u.ofLp ⟨k, i⟩ - (R k i)⁻¹ * ω, fun k ↦ D_load k * ω, ?_,
        fun k i ↦ by fin_cases k <;> simp [h, x_ss, ω],
        fun k ↦ by fin_cases k <;> simp [h, x_ss, ω]⟩
      intro k; fin_cases k
      · change ∑ i : Fin (m 0), (u.ofLp ⟨0, i⟩ - (R 0 i)⁻¹ * ω - uStar.ofLp ⟨0, i⟩) =
          D_load 0 * ω + ΔPL 0 + (h (x_ss u w) u w).2.ofLp 0
        have hsum0 : ∑ i : Fin (m 0), (u.ofLp ⟨0, i⟩ - (R 0 i)⁻¹ * ω - uStar.ofLp ⟨0, i⟩) =
            areaGenChange u uStar 0 - 2 * ω := by
          rw [areaGenChange_def]
          change ∑ i : Fin 3, (u.ofLp ⟨0, i⟩ - ((![1, 2, 2] : Fin 3 → ℝ) i)⁻¹ * ω -
            uStar.ofLp ⟨0, i⟩) = (∑ i : Fin 3, (u.ofLp ⟨0, i⟩ - uStar.ofLp ⟨0, i⟩)) - 2 * ω
          rw [Fin.sum_univ_three, Fin.sum_univ_three]; simp; ring
        rw [hsum0]; dsimp [D_load, h, x_ss, ω, w, ΔPL]; ring
      · change ∑ i : Fin (m 1), (u.ofLp ⟨1, i⟩ - (R 1 i)⁻¹ * ω - uStar.ofLp ⟨1, i⟩) =
          D_load 1 * ω + ΔPL 1 + (h (x_ss u w) u w).2.ofLp 1
        have hsum1 : ∑ i : Fin (m 1), (u.ofLp ⟨1, i⟩ - (R 1 i)⁻¹ * ω - uStar.ofLp ⟨1, i⟩) =
            areaGenChange u uStar 1 - 2 * ω := by
          rw [areaGenChange_def]
          change ∑ i : Fin 2, (u.ofLp ⟨1, i⟩ - ((![1, 1] : Fin 2 → ℝ) i)⁻¹ * ω -
            uStar.ofLp ⟨1, i⟩) = (∑ i : Fin 2, (u.ofLp ⟨1, i⟩ - uStar.ofLp ⟨1, i⟩)) - 2 * ω
          rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp; ring
        rw [hsum1]; dsimp [D_load, h, x_ss, ω, w, ΔPL]; ring)
    (fun k ↦ by
      fin_cases k
      · rw [agcFeasibleLower_def, agcFeasibleUpper_def]
        change (∑ i ∈ ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)),
            ((![-1, -4, 2] : Fin 3 → ℝ) i - (![0, 0, 2] : Fin 3 → ℝ) i)) < 5 / 2 ∧
          (5 / 2 : ℝ) < ∑ i ∈ ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)),
            ((![1, 4, 2] : Fin 3 → ℝ) i - (![0, 0, 2] : Fin 3 → ℝ) i); simp; norm_num
      · rw [agcFeasibleLower_def, agcFeasibleUpper_def]
        change (∑ i : Fin 2, ((![-2, -3] : Fin 2 → ℝ) i - (![0, 0] : Fin 2 → ℝ) i)) < -1 ∧
          (-1 : ℝ) < ∑ i : Fin 2, ((![2, 3] : Fin 2 → ℝ) i - (![0, 0] : Fin 2 → ℝ) i)
        rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num)
  have hgen0 : areaGenChange (agcAllocation agcGen uMin uMax uStar α ηBar) uStar 0 = 5 / 2 := by
    rw [areaGenChange_agcAllocation_eq, agcAreaResponse_def]
    change ∑ i ∈ ({(0 : Fin 3), (1 : Fin 3)} : Finset (Fin 3)),
      (sat ((![-1, -4, 2] : Fin 3 → ℝ) i) ((![1, 4, 2] : Fin 3 → ℝ) i)
        ((![0, 0, 2] : Fin 3 → ℝ) i + (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) i * 3) -
        (![0, 0, 2] : Fin 3 → ℝ) i) = 5 / 2
    simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [sat_eq_hi_of_ge (by norm_num) (by norm_num),
      sat_eq_of_mem_Icc (show 0 + 1 / 2 * 3 ∈ Set.Icc (-4 : ℝ) 4 by norm_num)]; norm_num
  have hgen1 : areaGenChange (agcAllocation agcGen uMin uMax uStar α ηBar) uStar 1 = -1 := by
    rw [areaGenChange_agcAllocation_eq, agcAreaResponse_def]
    change ∑ i : Fin 2, (sat ((![-2, -3] : Fin 2 → ℝ) i) ((![2, 3] : Fin 2 → ℝ) i)
        ((![0, 0] : Fin 2 → ℝ) i + (![1 / 3, 2 / 3] : Fin 2 → ℝ) i * (-1)) -
        (![0, 0] : Fin 2 → ℝ) i) = -1
    rw [Fin.sum_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sat_eq_of_mem_Icc (show 0 + 1 / 3 * (-1) ∈ Set.Icc (-2 : ℝ) 2 by norm_num),
      sat_eq_of_mem_Icc (show 0 + 2 / 3 * (-1) ∈ Set.Icc (-3 : ℝ) 3 by norm_num)]; norm_num
  have hF0_eq : F 0 (agcAllocation agcGen uMin uMax uStar α ηBar) w = 0 := by
    ext i; fin_cases i
    · dsimp [F, w, ΔPL]; rw [hgen0]; ring
    · dsimp [F, w, ΔPL]; rw [hgen1]; ring
    · simp [F]
  have hACE0_eq : ∀ k, areaControlError b (h 0 (agcAllocation agcGen uMin uMax uStar α ηBar) w).1
      (h 0 (agcAllocation agcGen uMin uMax uStar α ηBar) w).2 k = 0 :=
    fun k ↦ by fin_cases k <;> simp [areaControlError_def, h]
  refine ⟨hβ0, hβ1, by decide, hsat_lt, hsat_eq, τStar, hτStar, fun τ hτ ↦ ?_⟩
  obtain ⟨xBar', _, ηBar', _, huniq', δ, hδ, K, hK, lam, hlam, hloc⟩ := hτ_all τ hτ
  obtain ⟨hxBar_eq, hηBar_eq⟩ := huniq' 0 trivial ηBar hF0_eq hACE0_eq; subst hxBar_eq hηBar_eq
  refine ⟨⟨hF0_eq, hACE0_eq⟩, fun x η hFx hACE ↦ huniq' x trivial η hFx hACE,
    δ, hδ, K, hK, lam, hlam, fun x η hxc hηc hxd hηd hx0 hη0 ↦ ?_⟩
  have hres := hloc x η hxc hηc hxd hηd (by simpa using hx0) hη0
  exact ⟨fun t ht ↦ by simpa using (hres.1 t ht).2, hres.2⟩
end TwoAreaSwingWitness
end Papers.arxiv_2105_09912

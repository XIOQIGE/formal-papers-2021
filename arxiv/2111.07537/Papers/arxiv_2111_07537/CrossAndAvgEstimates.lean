module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongyong Cai, Jingrun Chen, Cheng Wang,
   Changjian Xie, "Convergence Analysis of A Second-order Accurate, Linear Numerical Scheme for
   The Landau-Lifshitz Equation with Large Damping Parameters", arXiv:2111.07537,
   https://arxiv.org/abs/2111.07537. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07537.Prelims

/-!
# Cross-Product Gradient and Average-Gradient Stability Estimates

Discrete cross-product gradient estimate and centered average-gradient bounds on `[0, 1]^3` for
the convergence analysis of the cell-centered BDF2 linear projection scheme (`arXiv:2111.07537`),
under standard Lean axioms:

1. **Cross-product discrete gradient estimate**: `gridGradNormSq_cross_le` bounds
   `‖∇_h (f × g)‖_2^2` in terms of `‖f‖_∞^2 ‖∇_h g‖_2^2` and `‖g‖_4^2 ‖∇_h f‖_4^2` for any
   `δ > 0`.
2. **Pointwise centered average-gradient bounds**: `avgGradSq_nonneg`, `abs_avgGradDot_le`, and
   `avgGradSq_le_three_mul_gridGradLinfNorm_sq`.
3. **Discrete `ℓ^2` and `ℓ^4` stability of centered average gradients**:
   `sum_avgGradSq_le_gridGradNormSq` and `sum_avgGradSq_sq_le_two_mul_gridGradL4Pow`.
4. **Energy-estimate pairing bounds**: `abs_gridInner_avgGradSq_smul_le` and
   `abs_gridInner_avgGradDot_smul_le`.
5. **Non-vacuity witness**: `lem27_two_nonvacuity_witness` on `Fin 2 × Fin 2 × Fin 2` with
   `h = 1 / 2` and `δ = 1`.

## Source correspondence

* `manuscript_arXiv.tex`:
  * `\label{lem27}`, `\label{lem27_2}`, `\label{est-cross-1-1}`–`\label{est-cross-4}`:
    `gridGradNormSq_cross_le`, `lem27_two_nonvacuity_witness`
  * `\label{I5-1}`, `\label{I5}`: `avgGradSq_le_three_mul_gridGradLinfNorm_sq`,
    `abs_gridInner_avgGradSq_smul_le`
  * `\label{I6}`: `abs_avgGradDot_le`, `sum_avgGradSq_le_gridGradNormSq`,
    `sum_avgGradSq_sq_le_two_mul_gridGradL4Pow`, `abs_gridInner_avgGradDot_smul_le`.

## Formalization Notes

* Under row-wise centered averaging `avgGradSq`, each axis contribution satisfies
  `vecSqNorm (avgGrad_α f p) ≤ gridGradLinfNorm N h f ^ 2`, giving the sharp axis-sum factor `3`
  in `avgGradSq_le_three_mul_gridGradLinfNorm_sq` and `abs_gridInner_avgGradSq_smul_le` and factor
  `2` in `sum_avgGradSq_sq_le_two_mul_gridGradL4Pow` and `abs_gridInner_avgGradDot_smul_le`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_07537

/-! ### 1. Cross-Product Discrete Gradient Estimate -/

section CrossProductGradientEstimate

private lemma young_sq_add_le {x y δ : ℝ} (hδ : 0 < δ) :
    (x + y) ^ 2 ≤ (1 + δ) * x ^ 2 + (1 + 1 / δ) * y ^ 2 := by
  have hdiff : 0 ≤ (δ * x - y) ^ 2 / δ := div_nonneg (sq_nonneg _) hδ.le
  have hid :
      (1 + δ) * x ^ 2 + (1 + 1 / δ) * y ^ 2 - (x + y) ^ 2 = (δ * x - y) ^ 2 / δ := by
    field_simp [hδ.ne']
    ring
  linarith

private lemma gridL2Norm_cross_le_linf_mul_l2 (N : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (u v : GridVec N) :
    gridL2Norm N h (fun p ↦ u p ⨯₃ v p) ≤ gridLinfNorm u * gridL2Norm N h v := by
  have hpt : ∀ p : Fin N × Fin N × Fin N,
      vecSqNorm (u p ⨯₃ v p) ≤ gridLinfNorm u ^ 2 * vecSqNorm (v p) := fun p ↦ by
    rw [← vecNorm_sq, ← vecNorm_sq]
    have hcross : vecNorm (u p ⨯₃ v p) ≤ gridLinfNorm u * vecNorm (v p) :=
      (vecNorm_cross_le (u p) (v p)).trans
        (mul_le_mul_of_nonneg_right (vecNorm_le_gridLinfNorm u p) (vecNorm_nonneg (v p)))
    have hsq := pow_le_pow_left₀ (vecNorm_nonneg _) hcross 2
    rwa [mul_pow] at hsq
  have hnormsq :
      gridNormSq N h (fun p ↦ u p ⨯₃ v p) ≤ gridLinfNorm u ^ 2 * gridNormSq N h v := by
    rw [gridNormSq_apply, gridNormSq_apply]
    calc h ^ 3 * ∑ p, vecSqNorm (u p ⨯₃ v p)
        ≤ h ^ 3 * ∑ p, gridLinfNorm u ^ 2 * vecSqNorm (v p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hpt p) (pow_nonneg hh 3)
      _ = gridLinfNorm u ^ 2 * (h ^ 3 * ∑ p, vecSqNorm (v p)) := by
          rw [← Finset.mul_sum]; ring
  have hsq :
      gridL2Norm N h (fun p ↦ u p ⨯₃ v p) ^ 2 ≤ (gridLinfNorm u * gridL2Norm N h v) ^ 2 := by
    rw [gridL2Norm_sq N hh, mul_pow, gridL2Norm_sq N hh]
    exact hnormsq
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (gridLinfNorm_nonneg u) (gridL2Norm_nonneg N h v)) hsq

private lemma gridL2Norm_cross_active_le_gradL4_mul_l4 (N : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (f g d avg : GridVec N) (active : Fin N × Fin N × Fin N → Prop) [DecidablePred active]
    (hd_zero : ∀ p, ¬ active p → d p = 0)
    (hd_le : ∀ p, vecSqNorm (d p) ≤
      vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p))
    (havg : h ^ 3 * ∑ p : Fin N × Fin N × Fin N,
      (if active p then vecSqNorm (avg p) ^ 2 else 0) ≤ gridL4Pow N h g) :
    gridL2Norm N h (fun p ↦ d p ⨯₃ avg p) ≤ gridGradL4Norm N h f * gridL4Norm N h g := by
  let a : Fin N × Fin N × Fin N → ℝ := fun p ↦ vecSqNorm (d p)
  let b : Fin N × Fin N × Fin N → ℝ := fun p ↦ if active p then vecSqNorm (avg p) else 0
  have hpt : ∀ p : Fin N × Fin N × Fin N, vecSqNorm (d p ⨯₃ avg p) ≤ a p * b p := fun p ↦ by
    by_cases hp : active p
    · simp only [a, b, ite_eq_left hp]
      rw [← vecNorm_sq, ← vecNorm_sq, ← vecNorm_sq, ← mul_pow]
      exact pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_cross_le (d p) (avg p)) 2
    · have hdp : d p = 0 := hd_zero p hp
      have h0 : vecNorm (d p ⨯₃ avg p) ≤ 0 := by
        calc vecNorm (d p ⨯₃ avg p)
            ≤ vecNorm (d p) * vecNorm (avg p) := vecNorm_cross_le (d p) (avg p)
          _ = 0 := by rw [hdp, vecNorm_zero, zero_mul]
      have hle0 : vecNorm (d p ⨯₃ avg p) = 0 := le_antisymm h0 (vecNorm_nonneg _)
      rw [← vecNorm_sq, hle0]
      simp [a, b, hdp, ite_eq_right hp]
  have hsum_ab : gridNormSq N h (fun p ↦ d p ⨯₃ avg p) ≤ h ^ 3 * ∑ p, a p * b p := by
    rw [gridNormSq_apply]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hpt p) (pow_nonneg hh 3)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin N × Fin N × Fin N)) a b
  have ha_sq : h ^ 3 * ∑ p, a p ^ 2 ≤ gridGradL4Pow N h f := by
    rw [gridGradL4Pow_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (pow_nonneg hh 3)
    exact pow_le_pow_left₀ (vecSqNorm_nonneg _) (hd_le p) 2
  have hb_sq : h ^ 3 * ∑ p, b p ^ 2 ≤ gridL4Pow N h g := by
    have hbeq : (∑ p, b p ^ 2) = ∑ p, (if active p then vecSqNorm (avg p) ^ 2 else 0) :=
      Finset.sum_congr rfl fun p _ ↦ by dsimp [b]; split_ifs <;> ring
    rw [hbeq]
    exact havg
  have hnormsq_sq :
      gridNormSq N h (fun p ↦ d p ⨯₃ avg p) ^ 2 ≤
        (gridGradL4Norm N h f ^ 2 * gridL4Norm N h g ^ 2) ^ 2 := by
    calc gridNormSq N h (fun p ↦ d p ⨯₃ avg p) ^ 2
        ≤ (h ^ 3 * ∑ p, a p * b p) ^ 2 :=
          pow_le_pow_left₀ (gridNormSq_nonneg N hh _) hsum_ab 2
      _ = (h ^ 3) ^ 2 * (∑ p, a p * b p) ^ 2 := by ring
      _ ≤ (h ^ 3) ^ 2 * ((∑ p, a p ^ 2) * ∑ p, b p ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (h ^ 3 * ∑ p, a p ^ 2) * (h ^ 3 * ∑ p, b p ^ 2) := by ring
      _ ≤ gridGradL4Pow N h f * gridL4Pow N h g :=
          mul_le_mul ha_sq hb_sq (mul_nonneg (pow_nonneg hh 3)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (gridGradL4Pow_nonneg N hh f)
      _ = (gridGradL4Norm N h f ^ 2 * gridL4Norm N h g ^ 2) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, gridGradL4Norm_pow_four N hh f,
            gridL4Norm_pow_four N hh g]
  have hnormsq :
      gridNormSq N h (fun p ↦ d p ⨯₃ avg p) ≤
        gridGradL4Norm N h f ^ 2 * gridL4Norm N h g ^ 2 :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hnormsq_sq
  have hsq :
      gridL2Norm N h (fun p ↦ d p ⨯₃ avg p) ^ 2 ≤
        (gridGradL4Norm N h f * gridL4Norm N h g) ^ 2 := by
    rw [gridL2Norm_sq N hh, mul_pow]
    exact hnormsq
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (gridGradL4Norm_nonneg N hh f) (gridL4Norm_nonneg N hh g)) hsq

private lemma axis_cross_normSq_le (N : ℕ) {h δ : ℝ} (hh : 0 ≤ h) (hδ : 0 < δ)
    (f g diffCross diffG diffF avgF avgG : GridVec N)
    (active : Fin N × Fin N × Fin N → Prop) [DecidablePred active]
    (hsplit : diffCross = fun p ↦ avgF p ⨯₃ diffG p + diffF p ⨯₃ avgG p)
    (havg_linf : gridLinfNorm avgF ≤ gridLinfNorm f)
    (hdiff_zero : ∀ p, ¬ active p → diffF p = 0)
    (hdiff_le : ∀ p, vecSqNorm (diffF p) ≤
      vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p))
    (havg_l4 : h ^ 3 * ∑ p : Fin N × Fin N × Fin N,
      (if active p then vecSqNorm (avgG p) ^ 2 else 0) ≤ gridL4Pow N h g) :
    gridNormSq N h diffCross ≤
      (1 + δ) * gridLinfNorm f ^ 2 * gridNormSq N h diffG +
        (1 + 1 / δ) * gridL4Norm N h g ^ 2 * gridGradL4Norm N h f ^ 2 := by
  have hl2 : gridL2Norm N h diffCross ≤
      gridLinfNorm f * gridL2Norm N h diffG + gridGradL4Norm N h f * gridL4Norm N h g := by
    rw [hsplit]
    have htri := gridL2Norm_add_le N hh
      (fun p ↦ avgF p ⨯₃ diffG p) (fun p ↦ diffF p ⨯₃ avgG p)
    have h1 := (gridL2Norm_cross_le_linf_mul_l2 N hh avgF diffG).trans
      (mul_le_mul_of_nonneg_right havg_linf (gridL2Norm_nonneg N h diffG))
    have h2 := gridL2Norm_cross_active_le_gradL4_mul_l4 N hh f g diffF avgG active
      hdiff_zero hdiff_le havg_l4
    exact htri.trans (add_le_add h1 h2)
  have hp := pow_le_pow_left₀ (gridL2Norm_nonneg N h diffCross) hl2 2
  rw [gridL2Norm_sq N hh] at hp
  have hy := young_sq_add_le
    (x := gridLinfNorm f * gridL2Norm N h diffG)
    (y := gridGradL4Norm N h f * gridL4Norm N h g) hδ
  rw [mul_pow, mul_pow, gridL2Norm_sq N hh] at hy
  linarith [hp, hy]

/-- Discrete gradient $\ell^2$ estimate for the cross product `f × g`:
for every `δ > 0` and `0 ≤ h`,
`‖∇_h (f × g)‖_2^2 ≤ (1 + δ) ‖f‖_∞^2 ‖∇_h g‖_2^2 + (3 + 9 / δ) ‖g‖_4^2 ‖∇_h f‖_4^2`. -/
theorem gridGradNormSq_cross_le (N : ℕ) {h δ : ℝ} (hh : 0 ≤ h) (hδ : 0 < δ)
    (f g : GridVec N) :
    gridGradNormSq N h (fun p ↦ f p ⨯₃ g p) ≤
      (1 + δ) * gridLinfNorm f ^ 2 * gridGradNormSq N h g +
        (3 + 9 / δ) * gridL4Norm N h g ^ 2 * gridGradL4Norm N h f ^ 2 := by
  have hx_sq := axis_cross_normSq_le N hh hδ f g
    (vecFwdDiffX N h (fun p ↦ f p ⨯₃ g p)) (vecFwdDiffX N h g) (vecFwdDiffX N h f)
    (vecFwdAvgX N f) (vecFwdAvgX N g) (fun p ↦ p.1.1 + 1 < N)
    (vecFwdDiffX_cross N h f g) (gridLinfNorm_vecFwdAvgX_le N f)
    (fun p hp ↦ by ext a; rw [vecFwdDiffX_apply, dite_eq_right hp, Pi.zero_apply])
    (fun p ↦ by
      rw [vecGradSq_apply]
      linarith [vecSqNorm_nonneg (vecFwdDiffY N h f p), vecSqNorm_nonneg (vecFwdDiffZ N h f p)])
    (gridL4Pow_vecFwdAvgX_active_le N hh g)
  have hy_sq := axis_cross_normSq_le N hh hδ f g
    (vecFwdDiffY N h (fun p ↦ f p ⨯₃ g p)) (vecFwdDiffY N h g) (vecFwdDiffY N h f)
    (vecFwdAvgY N f) (vecFwdAvgY N g) (fun p ↦ p.2.1.1 + 1 < N)
    (vecFwdDiffY_cross N h f g) (gridLinfNorm_vecFwdAvgY_le N f)
    (fun p hp ↦ by ext a; rw [vecFwdDiffY_apply, dite_eq_right hp, Pi.zero_apply])
    (fun p ↦ by
      rw [vecGradSq_apply]
      linarith [vecSqNorm_nonneg (vecFwdDiffX N h f p), vecSqNorm_nonneg (vecFwdDiffZ N h f p)])
    (gridL4Pow_vecFwdAvgY_active_le N hh g)
  have hz_sq := axis_cross_normSq_le N hh hδ f g
    (vecFwdDiffZ N h (fun p ↦ f p ⨯₃ g p)) (vecFwdDiffZ N h g) (vecFwdDiffZ N h f)
    (vecFwdAvgZ N f) (vecFwdAvgZ N g) (fun p ↦ p.2.2.1 + 1 < N)
    (vecFwdDiffZ_cross N h f g) (gridLinfNorm_vecFwdAvgZ_le N f)
    (fun p hp ↦ by ext a; rw [vecFwdDiffZ_apply, dite_eq_right hp, Pi.zero_apply])
    (fun p ↦ by
      rw [vecGradSq_apply]
      linarith [vecSqNorm_nonneg (vecFwdDiffX N h f p), vecSqNorm_nonneg (vecFwdDiffY N h f p)])
    (gridL4Pow_vecFwdAvgZ_active_le N hh g)
  have hcoeff : 3 * (1 + 1 / δ) ≤ 3 + 9 / δ := by
    have hdiv : 3 / δ ≤ 9 / δ := div_le_div_of_nonneg_right (by norm_num) hδ.le
    have hrew : 3 * (1 + 1 / δ) = 3 + 3 / δ := by ring
    linarith
  have hprod_nn : 0 ≤ gridL4Norm N h g ^ 2 * gridGradL4Norm N h f ^ 2 := by positivity
  rw [gridGradNormSq_eq_sum_diff, gridGradNormSq_eq_sum_diff]
  calc gridNormSq N h (vecFwdDiffX N h (fun p ↦ f p ⨯₃ g p)) +
        gridNormSq N h (vecFwdDiffY N h (fun p ↦ f p ⨯₃ g p)) +
        gridNormSq N h (vecFwdDiffZ N h (fun p ↦ f p ⨯₃ g p))
      ≤ (1 + δ) * gridLinfNorm f ^ 2 *
          (gridNormSq N h (vecFwdDiffX N h g) + gridNormSq N h (vecFwdDiffY N h g) +
            gridNormSq N h (vecFwdDiffZ N h g)) +
          3 * (1 + 1 / δ) * (gridL4Norm N h g ^ 2 * gridGradL4Norm N h f ^ 2) := by
        linarith
    _ ≤ (1 + δ) * gridLinfNorm f ^ 2 *
          (gridNormSq N h (vecFwdDiffX N h g) + gridNormSq N h (vecFwdDiffY N h g) +
            gridNormSq N h (vecFwdDiffZ N h g)) +
          (3 + 9 / δ) * (gridL4Norm N h g ^ 2 * gridGradL4Norm N h f ^ 2) := by
        gcongr
    _ = (1 + δ) * gridLinfNorm f ^ 2 *
          (gridNormSq N h (vecFwdDiffX N h g) + gridNormSq N h (vecFwdDiffY N h g) +
            gridNormSq N h (vecFwdDiffZ N h g)) +
          (3 + 9 / δ) * gridL4Norm N h g ^ 2 * gridGradL4Norm N h f ^ 2 := by
        ring

end CrossProductGradientEstimate

/-! ### 2. Pointwise Average-Gradient Bounds -/

section PointwiseAvgGrad

private lemma three_term_cauchy_schwarz (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    a₁ * b₁ + a₂ * b₂ + a₃ * b₃ ≤
      Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), sq_nonneg (a₁ * b₃ - a₃ * b₁),
    sq_nonneg (a₂ * b₃ - a₃ * b₂)]

private lemma vecGradSq_le_gridGradLinfNorm_sq (N : ℕ) (h : ℝ) (f : GridVec N)
    (q : Fin N × Fin N × Fin N) :
    vecGradSq (vecFwdDiffX N h f q) (vecFwdDiffY N h f q) (vecFwdDiffZ N h f q) ≤
      gridGradLinfNorm N h f ^ 2 := by
  have hlinf := NumericalAnalysis.abs_apply_le_gridLinftyNorm
    (fun p ↦ Real.sqrt (vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p)
      (vecFwdDiffZ N h f p))) q
  rw [abs_of_nonneg (Real.sqrt_nonneg _), ← gridGradLinfNorm_apply] at hlinf
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlinf 2
  rwa [Real.sq_sqrt (vecGradSq_nonneg _ _ _)] at hsq

private lemma vecSqNorm_diffBwdAvgX_le (N : ℕ) (d : GridVec N) (p : Fin N × Fin N × Fin N) :
    vecSqNorm (diffBwdAvgX N d p) ≤
      (vecSqNorm (d p) +
        if 0 < p.1.1 then vecSqNorm (d (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2)) else 0) / 2 := by
  simp only [vecSqNorm_eq_sum, diffBwdAvgX_apply]
  split_ifs with h0
  · nlinarith [sq_nonneg (d p 0 - d (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2) 0),
      sq_nonneg (d p 1 - d (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2) 1),
      sq_nonneg (d p 2 - d (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2) 2)]
  · nlinarith [sq_nonneg (d p 0), sq_nonneg (d p 1), sq_nonneg (d p 2)]

private lemma vecSqNorm_diffBwdAvgY_le (N : ℕ) (d : GridVec N) (p : Fin N × Fin N × Fin N) :
    vecSqNorm (diffBwdAvgY N d p) ≤
      (vecSqNorm (d p) +
        if 0 < p.2.1.1 then vecSqNorm (d (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2)) else 0) / 2 := by
  simp only [vecSqNorm_eq_sum, diffBwdAvgY_apply]
  split_ifs with h0
  · nlinarith [sq_nonneg (d p 0 - d (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2) 0),
      sq_nonneg (d p 1 - d (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2) 1),
      sq_nonneg (d p 2 - d (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2) 2)]
  · nlinarith [sq_nonneg (d p 0), sq_nonneg (d p 1), sq_nonneg (d p 2)]

private lemma vecSqNorm_diffBwdAvgZ_le (N : ℕ) (d : GridVec N) (p : Fin N × Fin N × Fin N) :
    vecSqNorm (diffBwdAvgZ N d p) ≤
      (vecSqNorm (d p) +
        if 0 < p.2.2.1 then vecSqNorm (d (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩)) else 0) / 2 := by
  simp only [vecSqNorm_eq_sum, diffBwdAvgZ_apply]
  split_ifs with h0
  · nlinarith [sq_nonneg (d p 0 - d (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩) 0),
      sq_nonneg (d p 1 - d (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩) 1),
      sq_nonneg (d p 2 - d (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩) 2)]
  · nlinarith [sq_nonneg (d p 0), sq_nonneg (d p 1), sq_nonneg (d p 2)]

/-- Pointwise nonnegativity of the centered average-gradient squared norm `avgGradSq`. -/
theorem avgGradSq_nonneg (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) : 0 ≤ avgGradSq N h f p := by
  rw [avgGradSq_apply]
  exact vecGradSq_nonneg _ _ _

/-- Pointwise Cauchy–Schwarz bound for the centered average-gradient Frobenius inner product. -/
theorem abs_avgGradDot_le (N : ℕ) (h : ℝ) (f g : GridVec N)
    (p : Fin N × Fin N × Fin N) :
    |avgGradDot N h f g p| ≤
      Real.sqrt (avgGradSq N h f p) * Real.sqrt (avgGradSq N h g p) := by
  rw [avgGradDot_apply]
  have htri : |avgGradX N h f p ⬝ᵥ avgGradX N h g p +
      avgGradY N h f p ⬝ᵥ avgGradY N h g p +
      avgGradZ N h f p ⬝ᵥ avgGradZ N h g p| ≤
      |avgGradX N h f p ⬝ᵥ avgGradX N h g p| +
      |avgGradY N h f p ⬝ᵥ avgGradY N h g p| +
      |avgGradZ N h f p ⬝ᵥ avgGradZ N h g p| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hdot := add_le_add (add_le_add
    (abs_dotProduct_le (avgGradX N h f p) (avgGradX N h g p))
    (abs_dotProduct_le (avgGradY N h f p) (avgGradY N h g p)))
    (abs_dotProduct_le (avgGradZ N h f p) (avgGradZ N h g p))
  have hcs := three_term_cauchy_schwarz
    (vecNorm (avgGradX N h f p)) (vecNorm (avgGradY N h f p)) (vecNorm (avgGradZ N h f p))
    (vecNorm (avgGradX N h g p)) (vecNorm (avgGradY N h g p)) (vecNorm (avgGradZ N h g p))
  rw [vecNorm_sq, vecNorm_sq, vecNorm_sq, vecNorm_sq, vecNorm_sq, vecNorm_sq,
    ← vecGradSq_apply, ← vecGradSq_apply, ← avgGradSq_apply, ← avgGradSq_apply] at hcs
  exact htri.trans (hdot.trans hcs)

/-- Pointwise $\ell^\infty$ bound for the centered average-gradient squared norm:
`|𝒜_h ∇_h f(p)|^2 ≤ 3 ‖∇_h f‖_∞^2`. -/
theorem avgGradSq_le_three_mul_gridGradLinfNorm_sq (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) :
    avgGradSq N h f p ≤ 3 * gridGradLinfNorm N h f ^ 2 := by
  have hpt_x : ∀ q, vecSqNorm (vecFwdDiffX N h f q) ≤ gridGradLinfNorm N h f ^ 2 := fun q ↦ by
    have hg := vecGradSq_le_gridGradLinfNorm_sq N h f q
    rw [vecGradSq_apply] at hg
    linarith [vecSqNorm_nonneg (vecFwdDiffY N h f q), vecSqNorm_nonneg (vecFwdDiffZ N h f q)]
  have hpt_y : ∀ q, vecSqNorm (vecFwdDiffY N h f q) ≤ gridGradLinfNorm N h f ^ 2 := fun q ↦ by
    have hg := vecGradSq_le_gridGradLinfNorm_sq N h f q
    rw [vecGradSq_apply] at hg
    linarith [vecSqNorm_nonneg (vecFwdDiffX N h f q), vecSqNorm_nonneg (vecFwdDiffZ N h f q)]
  have hpt_z : ∀ q, vecSqNorm (vecFwdDiffZ N h f q) ≤ gridGradLinfNorm N h f ^ 2 := fun q ↦ by
    have hg := vecGradSq_le_gridGradLinfNorm_sq N h f q
    rw [vecGradSq_apply] at hg
    linarith [vecSqNorm_nonneg (vecFwdDiffX N h f q), vecSqNorm_nonneg (vecFwdDiffY N h f q)]
  have hx : vecSqNorm (avgGradX N h f p) ≤ gridGradLinfNorm N h f ^ 2 := by
    rw [avgGradX_def]
    refine (vecSqNorm_diffBwdAvgX_le N (vecFwdDiffX N h f) p).trans ?_
    split_ifs <;> linarith [hpt_x p, hpt_x (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2),
      sq_nonneg (gridGradLinfNorm N h f)]
  have hy : vecSqNorm (avgGradY N h f p) ≤ gridGradLinfNorm N h f ^ 2 := by
    rw [avgGradY_def]
    refine (vecSqNorm_diffBwdAvgY_le N (vecFwdDiffY N h f) p).trans ?_
    split_ifs <;> linarith [hpt_y p, hpt_y (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2),
      sq_nonneg (gridGradLinfNorm N h f)]
  have hz : vecSqNorm (avgGradZ N h f p) ≤ gridGradLinfNorm N h f ^ 2 := by
    rw [avgGradZ_def]
    refine (vecSqNorm_diffBwdAvgZ_le N (vecFwdDiffZ N h f) p).trans ?_
    split_ifs <;> linarith [hpt_z p, hpt_z (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩),
      sq_nonneg (gridGradLinfNorm N h f)]
  rw [avgGradSq_apply, vecGradSq_apply]
  linarith

end PointwiseAvgGrad

/-! ### 3. Discrete `ℓ^2` and `ℓ^4` Stability of Centered Average Gradients -/

section AvgGradStability

private lemma sum_fin_bwd_shift_le {N : ℕ} {g : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) :
    (∑ i : Fin N, if 0 < i.1 then g ⟨i.1 - 1, by omega⟩ else 0) ≤ ∑ i : Fin N, g i := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : (if 0 < (0 : Fin (n + 1)).1 then
        g ⟨(0 : Fin (n + 1)).1 - 1, by omega⟩ else 0) = 0 := by simp
    have hrest : (∑ i : Fin n, if 0 < i.succ.1 then
        g ⟨i.succ.1 - 1, by omega⟩ else 0) = ∑ i : Fin n, g i.castSucc := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ite_eq_left (by simp)]
      exact congrArg g (Fin.ext rfl)
    rw [h0, zero_add, hrest]
    exact le_add_of_nonneg_right (hg _)

private lemma sum_bwd_shiftX_le (N : ℕ) (φ : Fin N × Fin N × Fin N → ℝ)
    (hφ : ∀ p, 0 ≤ φ p) :
    (∑ p : Fin N × Fin N × Fin N,
        if 0 < p.1.1 then φ (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2) else 0) ≤
      ∑ p : Fin N × Fin N × Fin N, φ p := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
    (Finset.sum_comm : ∑ i : Fin N, ∑ q : Fin N × Fin N, φ (i, q) = _)]
  exact Finset.sum_le_sum fun q _ ↦ sum_fin_bwd_shift_le fun i ↦ hφ (i, q)

private lemma sum_bwd_shiftY_le (N : ℕ) (φ : Fin N × Fin N × Fin N → ℝ)
    (hφ : ∀ p, 0 ≤ φ p) :
    (∑ p : Fin N × Fin N × Fin N,
        if 0 < p.2.1.1 then φ (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2) else 0) ≤
      ∑ p : Fin N × Fin N × Fin N, φ p := by
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_comm, (Finset.sum_comm : ∑ j : Fin N, ∑ k : Fin N, φ (i, j, k) = _)]
  exact Finset.sum_le_sum fun k _ ↦ sum_fin_bwd_shift_le fun j ↦ hφ (i, j, k)

private lemma sum_bwd_shiftZ_le (N : ℕ) (φ : Fin N × Fin N × Fin N → ℝ)
    (hφ : ∀ p, 0 ≤ φ p) :
    (∑ p : Fin N × Fin N × Fin N,
        if 0 < p.2.2.1 then φ (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩) else 0) ≤
      ∑ p : Fin N × Fin N × Fin N, φ p := by
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  exact sum_fin_bwd_shift_le fun k ↦ hφ (i, j, k)

/-- Discrete `ℓ^2` stability of the centered average gradient:
`h^3 ∑ p, |𝒜_h ∇_h f(p)|^2 ≤ ‖∇_h f‖_2^2`. -/
theorem sum_avgGradSq_le_gridGradNormSq (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    h ^ 3 * ∑ p : Fin N × Fin N × Fin N, avgGradSq N h f p ≤ gridGradNormSq N h f := by
  have hx : ∑ p : Fin N × Fin N × Fin N, vecSqNorm (avgGradX N h f p) ≤
      ∑ p : Fin N × Fin N × Fin N, vecSqNorm (vecFwdDiffX N h f p) := by
    have h1 : ∑ p, vecSqNorm (avgGradX N h f p) ≤
        ∑ p, (vecSqNorm (vecFwdDiffX N h f p) +
          if 0 < p.1.1 then vecSqNorm (vecFwdDiffX N h f (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2))
          else 0) / 2 :=
      Finset.sum_le_sum fun p _ ↦ by
        rw [avgGradX_def]
        exact vecSqNorm_diffBwdAvgX_le N (vecFwdDiffX N h f) p
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib] at h1
    have hshift := sum_bwd_shiftX_le N (fun p ↦ vecSqNorm (vecFwdDiffX N h f p))
      (fun _ ↦ vecSqNorm_nonneg _)
    linarith
  have hy : ∑ p : Fin N × Fin N × Fin N, vecSqNorm (avgGradY N h f p) ≤
      ∑ p : Fin N × Fin N × Fin N, vecSqNorm (vecFwdDiffY N h f p) := by
    have h1 : ∑ p, vecSqNorm (avgGradY N h f p) ≤
        ∑ p, (vecSqNorm (vecFwdDiffY N h f p) +
          if 0 < p.2.1.1 then vecSqNorm (vecFwdDiffY N h f (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2))
          else 0) / 2 :=
      Finset.sum_le_sum fun p _ ↦ by
        rw [avgGradY_def]
        exact vecSqNorm_diffBwdAvgY_le N (vecFwdDiffY N h f) p
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib] at h1
    have hshift := sum_bwd_shiftY_le N (fun p ↦ vecSqNorm (vecFwdDiffY N h f p))
      (fun _ ↦ vecSqNorm_nonneg _)
    linarith
  have hz : ∑ p : Fin N × Fin N × Fin N, vecSqNorm (avgGradZ N h f p) ≤
      ∑ p : Fin N × Fin N × Fin N, vecSqNorm (vecFwdDiffZ N h f p) := by
    have h1 : ∑ p, vecSqNorm (avgGradZ N h f p) ≤
        ∑ p, (vecSqNorm (vecFwdDiffZ N h f p) +
          if 0 < p.2.2.1 then vecSqNorm (vecFwdDiffZ N h f (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩))
          else 0) / 2 :=
      Finset.sum_le_sum fun p _ ↦ by
        rw [avgGradZ_def]
        exact vecSqNorm_diffBwdAvgZ_le N (vecFwdDiffZ N h f) p
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib] at h1
    have hshift := sum_bwd_shiftZ_le N (fun p ↦ vecSqNorm (vecFwdDiffZ N h f p))
      (fun _ ↦ vecSqNorm_nonneg _)
    linarith
  have hsum : ∑ p : Fin N × Fin N × Fin N, avgGradSq N h f p ≤
      ∑ p, vecSqNorm (vecFwdDiffX N h f p) + ∑ p, vecSqNorm (vecFwdDiffY N h f p) +
        ∑ p, vecSqNorm (vecFwdDiffZ N h f p) := by
    simp_rw [avgGradSq_apply, vecGradSq_apply, Finset.sum_add_distrib]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (pow_nonneg hh 3)
  rw [mul_add, mul_add, ← gridNormSq_apply, ← gridNormSq_apply, ← gridNormSq_apply,
    ← gridGradNormSq_eq_sum_diff] at hmul
  exact hmul

/-- Discrete `ℓ^4` stability of the centered average gradient:
`h^3 ∑ p, |𝒜_h ∇_h f(p)|^4 ≤ 2 ‖∇_h f‖_4^4`. -/
theorem sum_avgGradSq_sq_le_two_mul_gridGradL4Pow (N : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (f : GridVec N) :
    h ^ 3 * ∑ p : Fin N × Fin N × Fin N, avgGradSq N h f p ^ 2 ≤ 2 * gridGradL4Pow N h f := by
  let dx : Fin N × Fin N × Fin N → ℝ := fun p ↦ vecSqNorm (vecFwdDiffX N h f p)
  let dy : Fin N × Fin N × Fin N → ℝ := fun p ↦ vecSqNorm (vecFwdDiffY N h f p)
  let dz : Fin N × Fin N × Fin N → ℝ := fun p ↦ vecSqNorm (vecFwdDiffZ N h f p)
  let dx' : Fin N × Fin N × Fin N → ℝ := fun p ↦
    if 0 < p.1.1 then vecSqNorm (vecFwdDiffX N h f (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2)) else 0
  let dy' : Fin N × Fin N × Fin N → ℝ := fun p ↦
    if 0 < p.2.1.1 then vecSqNorm (vecFwdDiffY N h f (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2)) else 0
  let dz' : Fin N × Fin N × Fin N → ℝ := fun p ↦
    if 0 < p.2.2.1 then vecSqNorm (vecFwdDiffZ N h f (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩)) else 0
  let A : Fin N × Fin N × Fin N → ℝ := fun p ↦ dx p + dy p + dz p
  let B : Fin N × Fin N × Fin N → ℝ := fun p ↦ dx' p + dy' p + dz' p
  have hpt_le : ∀ p, avgGradSq N h f p ≤ (A p + B p) / 2 := fun p ↦ by
    rw [avgGradSq_apply, vecGradSq_apply, avgGradX_def, avgGradY_def, avgGradZ_def]
    have hx := vecSqNorm_diffBwdAvgX_le N (vecFwdDiffX N h f) p
    have hy := vecSqNorm_diffBwdAvgY_le N (vecFwdDiffY N h f) p
    have hz := vecSqNorm_diffBwdAvgZ_le N (vecFwdDiffZ N h f) p
    dsimp [A, B, dx, dy, dz, dx', dy', dz']
    linarith
  have hpt_sq : ∀ p, avgGradSq N h f p ^ 2 ≤ (A p ^ 2 + B p ^ 2) / 2 := fun p ↦ by
    have hp1 := pow_le_pow_left₀ (avgGradSq_nonneg N h f p) (hpt_le p) 2
    have hp2 : ((A p + B p) / 2) ^ 2 ≤ (A p ^ 2 + B p ^ 2) / 2 := by
      nlinarith [sq_nonneg (A p - B p)]
    exact hp1.trans hp2
  have hB_sq : ∀ p, B p ^ 2 ≤ 3 * (dx' p ^ 2 + dy' p ^ 2 + dz' p ^ 2) := fun p ↦ by
    dsimp [B]
    nlinarith [sq_nonneg (dx' p - dy' p), sq_nonneg (dx' p - dz' p), sq_nonneg (dy' p - dz' p)]
  have hdx'_sq : ∑ p, dx' p ^ 2 ≤ ∑ p, dx p ^ 2 := by
    have heq : (∑ p : Fin N × Fin N × Fin N, dx' p ^ 2) = ∑ p : Fin N × Fin N × Fin N,
        if 0 < p.1.1 then dx (⟨p.1.1 - 1, by omega⟩, p.2.1, p.2.2) ^ 2 else 0 :=
      Finset.sum_congr rfl fun p _ ↦ by dsimp [dx, dx']; split_ifs <;> ring
    rw [heq]
    exact sum_bwd_shiftX_le N (fun p ↦ dx p ^ 2) (fun _ ↦ sq_nonneg _)
  have hdy'_sq : ∑ p, dy' p ^ 2 ≤ ∑ p, dy p ^ 2 := by
    have heq : (∑ p : Fin N × Fin N × Fin N, dy' p ^ 2) = ∑ p : Fin N × Fin N × Fin N,
        if 0 < p.2.1.1 then dy (p.1, ⟨p.2.1.1 - 1, by omega⟩, p.2.2) ^ 2 else 0 :=
      Finset.sum_congr rfl fun p _ ↦ by dsimp [dy, dy']; split_ifs <;> ring
    rw [heq]
    exact sum_bwd_shiftY_le N (fun p ↦ dy p ^ 2) (fun _ ↦ sq_nonneg _)
  have hdz'_sq : ∑ p, dz' p ^ 2 ≤ ∑ p, dz p ^ 2 := by
    have heq : (∑ p : Fin N × Fin N × Fin N, dz' p ^ 2) = ∑ p : Fin N × Fin N × Fin N,
        if 0 < p.2.2.1 then dz (p.1, p.2.1, ⟨p.2.2.1 - 1, by omega⟩) ^ 2 else 0 :=
      Finset.sum_congr rfl fun p _ ↦ by dsimp [dz, dz']; split_ifs <;> ring
    rw [heq]
    exact sum_bwd_shiftZ_le N (fun p ↦ dz p ^ 2) (fun _ ↦ sq_nonneg _)
  have hsum_xyz : ∀ p, dx p ^ 2 + dy p ^ 2 + dz p ^ 2 ≤ A p ^ 2 := fun p ↦ by
    have hx_nn : 0 ≤ dx p := vecSqNorm_nonneg _
    have hy_nn : 0 ≤ dy p := vecSqNorm_nonneg _
    have hz_nn : 0 ≤ dz p := vecSqNorm_nonneg _
    dsimp [A]
    nlinarith [mul_nonneg hx_nn hy_nn, mul_nonneg hx_nn hz_nn, mul_nonneg hy_nn hz_nn]
  have hsumB : ∑ p, B p ^ 2 ≤ 3 * ∑ p, A p ^ 2 := by
    calc ∑ p, B p ^ 2
        ≤ ∑ p, 3 * (dx' p ^ 2 + dy' p ^ 2 + dz' p ^ 2) :=
          Finset.sum_le_sum fun p _ ↦ hB_sq p
      _ = 3 * (∑ p, dx' p ^ 2 + ∑ p, dy' p ^ 2 + ∑ p, dz' p ^ 2) := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 3 * (∑ p, dx p ^ 2 + ∑ p, dy p ^ 2 + ∑ p, dz p ^ 2) := by
          linarith
      _ = 3 * ∑ p, (dx p ^ 2 + dy p ^ 2 + dz p ^ 2) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ 3 * ∑ p, A p ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hsum_xyz p) (by norm_num)
  have hsum_avg : ∑ p, avgGradSq N h f p ^ 2 ≤ 2 * ∑ p, A p ^ 2 := by
    have h1 : ∑ p, avgGradSq N h f p ^ 2 ≤ ∑ p, (A p ^ 2 + B p ^ 2) / 2 :=
      Finset.sum_le_sum fun p _ ↦ hpt_sq p
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib] at h1
    linarith
  have hA_eq : ∑ p : Fin N × Fin N × Fin N, A p ^ 2 =
      ∑ p, vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p) ^ 2 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [vecGradSq_apply]
  have hmul := mul_le_mul_of_nonneg_left hsum_avg (pow_nonneg hh 3)
  rw [hA_eq] at hmul
  calc h ^ 3 * ∑ p, avgGradSq N h f p ^ 2
      ≤ h ^ 3 * (2 * ∑ p, vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p)
          (vecFwdDiffZ N h f p) ^ 2) := hmul
    _ = 2 * gridGradL4Pow N h f := by rw [gridGradL4Pow_apply]; ring

end AvgGradStability

/-! ### 4. Energy-Estimate Pairing Bounds -/

section EnergyPairingBounds

private lemma sum_scalar_mul_le {N : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (a b : Fin N × Fin N × Fin N → ℝ) :
    h ^ 3 * ∑ p : Fin N × Fin N × Fin N, a p * b p ≤
      Real.sqrt (h ^ 3 * ∑ p : Fin N × Fin N × Fin N, a p ^ 2) *
        Real.sqrt (h ^ 3 * ∑ p : Fin N × Fin N × Fin N, b p ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N × Fin N)) a b
  have hsq : (h ^ 3 * ∑ p : Fin N × Fin N × Fin N, a p * b p) ^ 2 ≤
      (h ^ 3 * ∑ p : Fin N × Fin N × Fin N, a p ^ 2) *
        (h ^ 3 * ∑ p : Fin N × Fin N × Fin N, b p ^ 2) := by
    calc (h ^ 3 * ∑ p, a p * b p) ^ 2
        = (h ^ 3) ^ 2 * (∑ p, a p * b p) ^ 2 := by ring
      _ ≤ (h ^ 3) ^ 2 * ((∑ p, a p ^ 2) * ∑ p, b p ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (h ^ 3 * ∑ p, a p ^ 2) * (h ^ 3 * ∑ p, b p ^ 2) := by ring
  have ha_nn : 0 ≤ h ^ 3 * ∑ p : Fin N × Fin N × Fin N, a p ^ 2 :=
    mul_nonneg (pow_nonneg hh 3) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [← Real.sqrt_mul ha_nn]
  exact Real.le_sqrt_of_sq_le hsq

/-- Energy-estimate pairing bound for `|𝒜_h ∇_h u|^2`:
`|⟨|𝒜_h ∇_h u|^2 v, w⟩| ≤ 3 ‖∇_h u‖_∞^2 ‖v‖_2 ‖w‖_2`. -/
theorem abs_gridInner_avgGradSq_smul_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (u v w : GridVec N) :
    |gridInner N h (fun p ↦ avgGradSq N h u p • v p) w| ≤
      3 * gridGradLinfNorm N h u ^ 2 * gridL2Norm N h v * gridL2Norm N h w := by
  have hcs := gridInner_cauchy_schwarz hh (fun p ↦ avgGradSq N h u p • v p) w
  have hl2 :
      gridL2Norm N h (fun p ↦ avgGradSq N h u p • v p) ≤
        3 * gridGradLinfNorm N h u ^ 2 * gridL2Norm N h v := by
    have hpt : ∀ p, vecSqNorm (avgGradSq N h u p • v p) ≤
        (3 * gridGradLinfNorm N h u ^ 2) ^ 2 * vecSqNorm (v p) := fun p ↦ by
      rw [vecSqNorm_smul]
      have hsq : avgGradSq N h u p ^ 2 ≤ (3 * gridGradLinfNorm N h u ^ 2) ^ 2 :=
        pow_le_pow_left₀ (avgGradSq_nonneg N h u p)
          (avgGradSq_le_three_mul_gridGradLinfNorm_sq N h u p) 2
      exact mul_le_mul_of_nonneg_right hsq (vecSqNorm_nonneg (v p))
    have hnormsq :
        gridNormSq N h (fun p ↦ avgGradSq N h u p • v p) ≤
          (3 * gridGradLinfNorm N h u ^ 2) ^ 2 * gridNormSq N h v := by
      rw [gridNormSq_apply, gridNormSq_apply]
      calc h ^ 3 * ∑ p, vecSqNorm (avgGradSq N h u p • v p)
          ≤ h ^ 3 * ∑ p, (3 * gridGradLinfNorm N h u ^ 2) ^ 2 * vecSqNorm (v p) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hpt p) (pow_nonneg hh 3)
        _ = (3 * gridGradLinfNorm N h u ^ 2) ^ 2 * (h ^ 3 * ∑ p, vecSqNorm (v p)) := by
            rw [← Finset.mul_sum]; ring
    have hsq :
        gridL2Norm N h (fun p ↦ avgGradSq N h u p • v p) ^ 2 ≤
          (3 * gridGradLinfNorm N h u ^ 2 * gridL2Norm N h v) ^ 2 := by
      rw [gridL2Norm_sq N hh, mul_pow, gridL2Norm_sq N hh]
      exact hnormsq
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (by positivity) (gridL2Norm_nonneg N h v)) hsq
  have hmul := mul_le_mul_of_nonneg_right hl2 (gridL2Norm_nonneg N h w)
  exact hcs.trans hmul

/-- Energy-estimate pairing bound for `(𝒜_h ∇_h u : 𝒜_h ∇_h v)`:
`|⟨(𝒜_h ∇_h u : 𝒜_h ∇_h v) w, z⟩| ≤ 2 ‖∇_h u‖_4 ‖∇_h v‖_2 ‖w‖_∞ ‖z‖_4`. -/
theorem abs_gridInner_avgGradDot_smul_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (u v w z : GridVec N) :
    |gridInner N h (fun p ↦ avgGradDot N h u v p • w p) z| ≤
      2 * gridGradL4Norm N h u * gridGradL2Norm N h v * gridLinfNorm w * gridL4Norm N h z := by
  let A : Fin N × Fin N × Fin N → ℝ := fun p ↦ Real.sqrt (avgGradSq N h u p)
  let B : Fin N × Fin N × Fin N → ℝ := fun p ↦ Real.sqrt (avgGradSq N h v p)
  let C : Fin N × Fin N × Fin N → ℝ := fun p ↦ vecNorm (z p)
  have hpt : ∀ p, |(avgGradDot N h u v p • w p) ⬝ᵥ z p| ≤
      gridLinfNorm w * ((A p * C p) * B p) := fun p ↦ by
    rw [smul_dotProduct, smul_eq_mul, abs_mul]
    have hdot : |w p ⬝ᵥ z p| ≤ gridLinfNorm w * C p :=
      (abs_dotProduct_le (w p) (z p)).trans
        (mul_le_mul_of_nonneg_right (vecNorm_le_gridLinfNorm w p) (vecNorm_nonneg (z p)))
    have hmul := mul_le_mul (abs_avgGradDot_le N h u v p) hdot (abs_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc |avgGradDot N h u v p| * |w p ⬝ᵥ z p|
        ≤ (A p * B p) * (gridLinfNorm w * C p) := hmul
      _ = gridLinfNorm w * ((A p * C p) * B p) := by ring
  have hinner : |gridInner N h (fun p ↦ avgGradDot N h u v p • w p) z| ≤
      gridLinfNorm w * (h ^ 3 * ∑ p, (A p * C p) * B p) := by
    rw [gridInner_apply, abs_mul, abs_of_nonneg (pow_nonneg hh 3)]
    calc h ^ 3 * |∑ p, (avgGradDot N h u v p • w p) ⬝ᵥ z p|
        ≤ h ^ 3 * ∑ p, |(avgGradDot N h u v p • w p) ⬝ᵥ z p| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hh 3)
      _ ≤ h ^ 3 * ∑ p, gridLinfNorm w * ((A p * C p) * B p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hpt p) (pow_nonneg hh 3)
      _ = gridLinfNorm w * (h ^ 3 * ∑ p, (A p * C p) * B p) := by
          rw [← Finset.mul_sum]; ring
  have hcs1 := sum_scalar_mul_le hh (fun p ↦ A p * C p) B
  have hB_le : Real.sqrt (h ^ 3 * ∑ p, B p ^ 2) ≤ gridGradL2Norm N h v := by
    have hB_sq : ∀ p, B p ^ 2 = avgGradSq N h v p := fun p ↦
      Real.sq_sqrt (avgGradSq_nonneg N h v p)
    simp_rw [hB_sq]
    rw [gridGradL2Norm_apply]
    exact Real.sqrt_le_sqrt (sum_avgGradSq_le_gridGradNormSq N hh v)
  have hAC_sq : h ^ 3 * ∑ p, (A p * C p) ^ 2 ≤
      (2 * gridGradL4Norm N h u * gridL4Norm N h z) ^ 2 := by
    have heq : (∑ p, (A p * C p) ^ 2) = ∑ p, A p ^ 2 * C p ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ by ring
    rw [heq]
    have hcs2 := sum_scalar_mul_le hh (fun p ↦ A p ^ 2) (fun p ↦ C p ^ 2)
    have hA_sq : Real.sqrt (h ^ 3 * ∑ p, (A p ^ 2) ^ 2) ≤
        (2 * gridGradL4Norm N h u) ^ 2 := by
      have hA4 : ∀ p, (A p ^ 2) ^ 2 = avgGradSq N h u p ^ 2 := fun p ↦ by
        dsimp [A]; rw [Real.sq_sqrt (avgGradSq_nonneg N h u p)]
      simp_rw [hA4]
      have h2le16 : 2 * gridGradL4Pow N h u ≤ ((2 * gridGradL4Norm N h u) ^ 2) ^ 2 := by
        rw [← pow_mul, show 2 * 2 = 4 by rfl, mul_pow, ← gridGradL4Norm_pow_four N hh u]
        have hpow_nn : 0 ≤ gridGradL4Norm N h u ^ 4 := by positivity
        nlinarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 * gridGradL4Norm N h u) ^ 2)]
      exact Real.sqrt_le_sqrt
        ((sum_avgGradSq_sq_le_two_mul_gridGradL4Pow N hh u).trans h2le16)
    have hC_sq : Real.sqrt (h ^ 3 * ∑ p, (C p ^ 2) ^ 2) = gridL4Norm N h z ^ 2 := by
      have hC4 : ∀ p, (C p ^ 2) ^ 2 = vecSqNorm (z p) ^ 2 := fun p ↦ by
        dsimp [C]; rw [vecNorm_sq]
      simp_rw [hC4, ← gridL4Pow_apply, ← gridL4Norm_pow_four N hh z,
        show gridL4Norm N h z ^ 4 = (gridL4Norm N h z ^ 2) ^ 2 by ring]
      exact Real.sqrt_sq (sq_nonneg _)
    calc h ^ 3 * ∑ p, A p ^ 2 * C p ^ 2
        ≤ Real.sqrt (h ^ 3 * ∑ p, (A p ^ 2) ^ 2) * Real.sqrt (h ^ 3 * ∑ p, (C p ^ 2) ^ 2) :=
          hcs2
      _ ≤ (2 * gridGradL4Norm N h u) ^ 2 * gridL4Norm N h z ^ 2 :=
          mul_le_mul hA_sq hC_sq.le (Real.sqrt_nonneg _) (by positivity)
      _ = (2 * gridGradL4Norm N h u * gridL4Norm N h z) ^ 2 := by ring
  have hAC_le : Real.sqrt (h ^ 3 * ∑ p, (A p * C p) ^ 2) ≤
      2 * gridGradL4Norm N h u * gridL4Norm N h z := by
    rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (gridGradL4Norm_nonneg N hh u))
      (gridL4Norm_nonneg N hh z))]
    exact Real.sqrt_le_sqrt hAC_sq
  have hprod : h ^ 3 * ∑ p, (A p * C p) * B p ≤
      (2 * gridGradL4Norm N h u * gridL4Norm N h z) * gridGradL2Norm N h v :=
    hcs1.trans (mul_le_mul hAC_le hB_le (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (gridGradL4Norm_nonneg N hh u))
        (gridL4Norm_nonneg N hh z)))
  calc |gridInner N h (fun p ↦ avgGradDot N h u v p • w p) z|
      ≤ gridLinfNorm w * (h ^ 3 * ∑ p, (A p * C p) * B p) := hinner
    _ ≤ gridLinfNorm w * ((2 * gridGradL4Norm N h u * gridL4Norm N h z) * gridGradL2Norm N h v) :=
        mul_le_mul_of_nonneg_left hprod (gridLinfNorm_nonneg w)
    _ = 2 * gridGradL4Norm N h u * gridGradL2Norm N h v * gridLinfNorm w * gridL4Norm N h z := by
        ring

end EnergyPairingBounds

/-! ### 5. Non-Vacuity Witness -/

section NonVacuityWitness

/-- Explicit non-vacuity witness on `Fin 2 × Fin 2 × Fin 2` with `h = 1 / 2` and `δ = 1`
for non-constant fields `f, g : GridVec 2` satisfying `gridGradNormSq_cross_le` with positive
left-hand side `‖∇_h (f × g)‖_2^2 = 6`. -/
theorem lem27_two_nonvacuity_witness :
    let f : GridVec 2 := fun p ↦ if p.1 = 0 then ![1, 0, 0] else ![0, 1, 0]
    let g : GridVec 2 := fun p ↦ if p.2.1 = 0 then ![0, 0, 1] else ![0, 1, 0]
    f (0, 0, 0) ≠ f (1, 0, 0) ∧
      g (0, 0, 0) ≠ g (0, 1, 0) ∧
      gridGradNormSq 2 (1 / 2) (fun p ↦ f p ⨯₃ g p) = 6 ∧
      gridGradNormSq 2 (1 / 2) (fun p ↦ f p ⨯₃ g p) ≤
        (1 + 1) * gridLinfNorm f ^ 2 * gridGradNormSq 2 (1 / 2) g +
          (3 + 9 / 1) * gridL4Norm 2 (1 / 2) g ^ 2 * gridGradL4Norm 2 (1 / 2) f ^ 2 := by
  intro f g
  refine ⟨?_, ?_, ?_, gridGradNormSq_cross_le 2 (by norm_num) zero_lt_one f g⟩
  · intro h
    have h0 := congrFun h 0
    simp [f] at h0
  · intro h
    have h1 := congrFun h 1
    simp [g] at h1
  · rw [gridGradNormSq_eq_sum_diff]
    simp only [gridNormSq_apply, Fintype.sum_prod_type, Fin.sum_univ_two, vecSqNorm_eq_sum,
      vecFwdDiffX_apply, vecFwdDiffY_apply, vecFwdDiffZ_apply, crossProduct, f, g]
    norm_num

end NonVacuityWitness

end Papers.arxiv_2111_07537

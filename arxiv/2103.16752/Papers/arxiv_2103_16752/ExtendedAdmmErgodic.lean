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

public import Papers.arxiv_2103_16752.ExtendedAdmmLowerBound
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# Lyapunov Contraction and Ergodic Convergence Rates for `eADMM-LQP` (`arXiv:2103.16752` §4)

Establishes Lyapunov contraction and telescoping variational inequalities, the `O(1/T)` ergodic
variational inequality convergence rate, and `O(1/T)` ergodic objective value and feasibility
residual bounds for the linearized proximal extension `eADMM-LQP`, along with continuity and
coercivity helper lemmas for the extended metric operator `H_{\mathrm{ext}}`.

## Main declarations

- `eadmm_lyapunov_contraction_and_telescoping`: Lyapunov contraction and telescoping variational
  inequalities for `eADMM-LQP` (Section 4, lines 1400–1402).
- `eadmm_ergodic_convergence_rate`: `O(1/T)` ergodic variational inequality rate for `eADMM-LQP`.
- `continuous_extOpH`: continuity of the extended metric operator `extOpH`.
- `extOpH_coercive_of_sub1`: coercivity of `extOpH` under `((p : ℝ) - 1) / (1 - \mu) < \gamma`
  with `0 < \mu < 1`.
- `eadmm_ergodic_obj_feasibility_rate`: `O(1/T)` objective value and feasibility residual bounds.

## Source correspondence

- `main.tex` Section 4 (lines 1400–1402), adapting the Section 3.3
  (`Corollary 3.1` `\label{Sec3-54}`, `Theorem 5` `\label{Sec3-61}`, `Remark 2`
  `\label{Sec3-1jbai}`) Lyapunov contraction and ergodic complexity analysis to `eADMM-LQP`.
-/

namespace Papers.arxiv_2103_16752

open scoped InnerProductSpace Matrix
open Filter Topology

public section

/-- Lyapunov contraction and telescoping variational inequalities for `eADMM-LQP`
(Section 4, lines 1400–1402). Holds for `k \ge 1`. -/
theorem eadmm_lyapunov_contraction_and_telescoping {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ConvexOn ℝ Set.univ g)
    (hgrad : ∀ y : EuclideanSpace ℝ (Fin d), HasGradientAt g (gradG y) y)
    {Lg : ℝ} (hLg : 0 ≤ Lg)
    (hlip : ∀ y yBar : EuclideanSpace ℝ (Fin d), ‖gradG y - gradG yBar‖ ≤ Lg * ‖y - yBar‖)
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ γ β α τ σ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr_bound : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hK : (α, τ) ∈ stepsizeRegionK)
    (hσ : β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ + ((3 - α) / (1 + α)) * Lg ≤ σ) :
    let D : Matrix (Fin d) (Fin d) ℝ := σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)
    let Dplus : Matrix (Fin d) (Fin d) ℝ := D + Lg • (1 : Matrix (Fin d) (Fin d) ℝ)
    ∀ (iter : EAdmmLqpIterates A B b f gradG h D r μ β α τ),
    ∃ ξ₁ ξ₂ ξ₃ ξ₄ : ℝ, 0 < ξ₁ ∧ 0 < ξ₂ ∧ 0 ≤ ξ₃ ∧ 0 < ξ₄ ∧
      (∀ k : ℕ, 1 ≤ k → ∀ wStar : VarW p n d m,
        IsVISol A B b f (fun y ↦ g y + h y) Set.univ wStar →
        innerW (iter.w (k + 1) - wStar) (extOpH A B D r μ β α τ (iter.w (k + 1) - wStar)) +
          ξ₃ * ‖resE A B b iter.w (k + 1)‖ ^ 2 +
          ξ₄ * inner ℝ (resEySucc iter.w k) (Matrix.toEuclideanLin Dplus (resEySucc iter.w k)) ≤
        innerW (iter.w k - wStar) (extOpH A B D r μ β α τ (iter.w k - wStar)) +
          ξ₃ * ‖resE A B b iter.w k‖ ^ 2 +
          ξ₄ * inner ℝ (resEySucc iter.w (k - 1))
            (Matrix.toEuclideanLin Dplus (resEySucc iter.w (k - 1))) -
          ξ₁ * (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2) -
          ξ₂ * ‖resE A B b iter.w (k + 1)‖ ^ 2) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ w ∈ feasibleSet m Set.univ,
        (1 / 2 : ℝ) *
            ((innerW (w - iter.w (k + 1)) (extOpH A B D r μ β α τ (w - iter.w (k + 1))) +
                ξ₃ * ‖resE A B b iter.w (k + 1)‖ ^ 2 +
                ξ₄ * inner ℝ (resEySucc iter.w k)
                  (Matrix.toEuclideanLin Dplus (resEySucc iter.w k))) -
              (innerW (w - iter.w k) (extOpH A B D r μ β α τ (w - iter.w k)) +
                ξ₃ * ‖resE A B b iter.w k‖ ^ 2 +
                ξ₄ * inner ℝ (resEySucc iter.w (k - 1))
                  (Matrix.toEuclideanLin Dplus (resEySucc iter.w (k - 1))))) ≤
        thetaObj f (fun y ↦ g y + h y) w -
          thetaObj f (fun y ↦ g y + h y) (wTilde A B b β iter.w k) +
          innerW (w - wTilde A B b β iter.w k) (viOp A B b w)) := by
  intro D Dplus iter
  obtain ⟨_, _, hat, _⟩ := mem_stepsizeRegionK_iff.mp hK
  have hD_symm : D.IsSymm := by
    ext i j
    simp only [D, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.mul_apply, smul_eq_mul, eq_comm]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  obtain ⟨ξ₁, ξ₂, ξ₃, ξ₄, hξ₁, hξ₂, hξ₃, hξ₄, hlb⟩ :=
    eadmm_quadFormG_lower_bound hlip hμ0 hμ1 hγ hβ hr_bound hK hσ iter
  refine ⟨ξ₁, ξ₂, ξ₃, ξ₄, hξ₁, hξ₂, hξ₃, hξ₄, ?_, ?_⟩
  · intro k hk wStar hwStar
    have hcontr := eadmm_contraction_ineq hD_symm hg hgrad hLg hlip hr hμ0
      (ne_of_gt hβ) (ne_of_gt hat) iter hwStar k
    have hlow := hlb k hk
    dsimp only [Dplus, D] at hcontr ⊢
    linarith
  · intro k hk w hw
    have hdesc := eadmm_descent_ineq hD_symm hg hgrad hLg hlip hr hμ0
      (ne_of_gt hβ) (ne_of_gt hat) iter k w hw
    have hlow := hlb k hk
    have hnn1 :
        0 ≤ ξ₁ * (∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2) := by
      have : 0 ≤ ∑ i : Fin p, ‖Matrix.toEuclideanLin (A i) (resExSucc iter.w k i)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      positivity
    have hnn2 : 0 ≤ ξ₂ * ‖resE A B b iter.w (k + 1)‖ ^ 2 := by positivity
    dsimp only [Dplus, D] at hdesc ⊢
    linarith

/-- Ergodic `O(1/T)` sublinear convergence rate in variational inequality form for `eADMM-LQP`
(Section 4, lines 1400–1402). Holds for `\kappa \ge 1`. -/
theorem eadmm_ergodic_convergence_rate {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin p, ConvexOn ℝ (nonnegOrthant (m i)) (f i))
    (hg : ConvexOn ℝ Set.univ g)
    (hh : ConvexOn ℝ Set.univ h)
    (hgrad : ∀ y : EuclideanSpace ℝ (Fin d), HasGradientAt g (gradG y) y)
    {Lg : ℝ} (hLg : 0 ≤ Lg)
    (hlip : ∀ y yBar : EuclideanSpace ℝ (Fin d), ‖gradG y - gradG yBar‖ ≤ Lg * ‖y - yBar‖)
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ γ β α τ σ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr_bound : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hK : (α, τ) ∈ stepsizeRegionK)
    (hσ : β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ + ((3 - α) / (1 + α)) * Lg ≤ σ) :
    let D : Matrix (Fin d) (Fin d) ℝ := σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)
    let Dplus : Matrix (Fin d) (Fin d) ℝ := D + Lg • (1 : Matrix (Fin d) (Fin d) ℝ)
    ∀ (iter : EAdmmLqpIterates A B b f gradG h D r μ β α τ),
    ∃ ξ₃ ξ₄ : ℝ, 0 ≤ ξ₃ ∧ 0 < ξ₄ ∧ ∀ κ T : ℕ, 1 ≤ κ → ∀ w ∈ feasibleSet m Set.univ,
      thetaObj f (fun y ↦ g y + h y) (ergodicAvg A B b β iter.w κ T) -
          thetaObj f (fun y ↦ g y + h y) w +
        innerW (ergodicAvg A B b β iter.w κ T - w) (viOp A B b w) ≤
      (1 / (2 * (1 + (T : ℝ)))) *
        (innerW (w - iter.w κ) (extOpH A B D r μ β α τ (w - iter.w κ)) +
          ξ₃ * ‖resE A B b iter.w κ‖ ^ 2 +
          ξ₄ * inner ℝ (resEySucc iter.w (κ - 1))
            (Matrix.toEuclideanLin Dplus (resEySucc iter.w (κ - 1)))) := by
  intro D Dplus iter
  obtain ⟨_, _, ξ₃, ξ₄, _, _, hξ₃, hξ₄, _, htele⟩ :=
    eadmm_lyapunov_contraction_and_telescoping
      hg hgrad hLg hlip hr hμ0 hμ1 hγ hβ hr_bound hK hσ iter
  obtain ⟨_, hα_lt, hat, _⟩ := mem_stepsizeRegionK_iff.mp hK
  have hσ_base := sigma_base_of_sigma_extc hLg hK hσ
  have hD_psd : ∀ u : EuclideanSpace ℝ (Fin d),
      0 ≤ inner ℝ u (Matrix.toEuclideanLin D u) := by
    intro u
    simpa [D] using dplus_psd_extc B hβ le_rfl hσ_base u
  have hDplus_psd : ∀ u : EuclideanSpace ℝ (Fin d),
      0 ≤ inner ℝ u (Matrix.toEuclideanLin Dplus u) :=
    fun u ↦ dplus_psd_extc B hβ hLg hσ_base u
  refine ⟨ξ₃, ξ₄, hξ₃, hξ₄, fun κ T hκ w hw ↦ ?_⟩
  let Φ : ℕ → ℝ := fun k ↦
    innerW (w - iter.w k) (extOpH A B D r μ β α τ (w - iter.w k)) +
      ξ₃ * ‖resE A B b iter.w k‖ ^ 2 +
      ξ₄ * inner ℝ (resEySucc iter.w (k - 1))
        (Matrix.toEuclideanLin Dplus (resEySucc iter.w (k - 1)))
  have hΦ_nonneg : ∀ k, 0 ≤ Φ k := fun k ↦ by
    dsimp [Φ]
    have hH_nn : 0 ≤ innerW (w - iter.w k) (extOpH A B D r μ β α τ (w - iter.w k)) := by
      have hop := opH_quad_nonneg (B := B) hμ0 hμ1 hγ hβ hr_bound hK (w - iter.w k)
      have hD0 := hD_psd (w - iter.w k).2.1
      have heq : innerW (w - iter.w k) (extOpH A B D r μ β α τ (w - iter.w k)) =
          innerW (w - iter.w k) (opH A B r μ β α τ (w - iter.w k)) +
            inner ℝ (w - iter.w k).2.1 (Matrix.toEuclideanLin D (w - iter.w k).2.1) := by
        simp only [innerW_def, extOpH_apply_fst, extOpH_apply_snd_fst,
          extOpH_apply_snd_snd, inner_add_right]
        ring
      linarith
    have hD0 := hDplus_psd (resEySucc iter.w (k - 1))
    positivity
  have hsum_tele :
      (∑ k ∈ Finset.Icc κ (κ + T), (Φ (k + 1) - Φ k)) = Φ (κ + T + 1) - Φ κ :=
    sum_Icc_sub_succ Φ κ T
  have hsum_vi :
      (∑ k ∈ Finset.Icc κ (κ + T),
        (thetaObj f (fun y ↦ g y + h y) (wTilde A B b β iter.w k) -
          thetaObj f (fun y ↦ g y + h y) w +
          innerW (wTilde A B b β iter.w k - w) (viOp A B b w))) ≤
      (1 / 2 : ℝ) * Φ κ := by
    have h1 : (∑ k ∈ Finset.Icc κ (κ + T),
        (thetaObj f (fun y ↦ g y + h y) (wTilde A B b β iter.w k) -
          thetaObj f (fun y ↦ g y + h y) w +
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
          innerW (w - iter.w k) (extOpH A B D r μ β α τ (w - iter.w k)) +
            ξ₃ * ‖resE A B b iter.w k‖ ^ 2 +
            ξ₄ * inner ℝ (resEySucc iter.w (k - 1))
              (Matrix.toEuclideanLin Dplus (resEySucc iter.w (k - 1))) := rfl
      have hΦk1 : Φ (k + 1) =
          innerW (w - iter.w (k + 1)) (extOpH A B D r μ β α τ (w - iter.w (k + 1))) +
            ξ₃ * ‖resE A B b iter.w (k + 1)‖ ^ 2 +
            ξ₄ * inner ℝ (resEySucc iter.w k)
              (Matrix.toEuclideanLin Dplus (resEySucc iter.w k)) := rfl
      rw [hflip, hΦk, hΦk1]
      dsimp only [Dplus, D]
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
    rw [Nat.card_Icc, show κ + T + 1 - κ = T + 1 by omega]
    push_cast
    dsimp [N]
    ring
  have hgh : ConvexOn ℝ Set.univ (fun y ↦ g y + h y) := hg.add hh
  have htheta_conv :
      thetaObj f (fun y ↦ g y + h y) (ergodicAvg A B b β iter.w κ T) ≤
        N⁻¹ * ∑ k ∈ Finset.Icc κ (κ + T),
          thetaObj f (fun y ↦ g y + h y) (wTilde A B b β iter.w k) := by
    have hsum_conv :
        thetaObj f (fun y ↦ g y + h y) (ergodicAvg A B b β iter.w κ T) ≤
          ∑ k ∈ Finset.Icc κ (κ + T),
            N⁻¹ * thetaObj f (fun y ↦ g y + h y) (wTilde A B b β iter.w k) := by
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
          (g + h) ((ergodicAvg A B b β iter.w κ T).2.1) ≤
          ∑ k ∈ Finset.Icc κ (κ + T), N⁻¹ * (g + h) ((wTilde A B b β iter.w k).2.1) := by
        rw [ergodicAvg_snd_fst]
        simpa only [N, smul_eq_mul, wTilde_snd_fst, Pi.add_apply] using
          hgh.map_sum_le (fun _ _ ↦ inv_nonneg.mpr (le_of_lt hN_pos))
            (by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hN_ne])
            (fun _ _ ↦ Set.mem_univ _)
      simp only [thetaObj_apply, Pi.add_apply, mul_add, Finset.mul_sum,
        Finset.sum_add_distrib] at hg_conv ⊢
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
      simp only [ergodicAvg_def, N, one_div, ← smul_sub, ← Finset.sum_sub_distrib]
    rw [hdiff_repr, innerW_smul_left]
    congr 1
    induction Finset.Icc κ (κ + T) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, innerW_add_left, ih]
  have htheta_w : thetaObj f (fun y ↦ g y + h y) w =
      N⁻¹ * ∑ _k ∈ Finset.Icc κ (κ + T), thetaObj f (fun y ↦ g y + h y) w := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
  have hcomb :
      thetaObj f (fun y ↦ g y + h y) (ergodicAvg A B b β iter.w κ T) -
          thetaObj f (fun y ↦ g y + h y) w +
        innerW (ergodicAvg A B b β iter.w κ T - w) (viOp A B b w) ≤
      N⁻¹ * ∑ k ∈ Finset.Icc κ (κ + T),
        (thetaObj f (fun y ↦ g y + h y) (wTilde A B b β iter.w k) -
          thetaObj f (fun y ↦ g y + h y) w +
          innerW (wTilde A B b β iter.w k - w) (viOp A B b w)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    linarith
  have hdiv_bound := mul_le_mul_of_nonneg_left hsum_vi (inv_nonneg.mpr (le_of_lt hN_pos))
  have hfinal_rhs : N⁻¹ * ((1 / 2 : ℝ) * Φ κ) = (1 / (2 * (1 + (T : ℝ)))) * Φ κ := by
    dsimp [N]
    field_simp [hN_ne]
  linarith

/-- Continuity of the extended metric operator `extOpH A B D r \mu \beta \alpha \tau`. -/
lemma continuous_extOpH {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ) :
    Continuous (extOpH A B D r μ β α τ) :=
  (extOpH A B D r μ β α τ).continuous_of_finiteDimensional

/-- Coercivity of the extended metric operator `extOpH` under the convergence stepsize assumption
`((p : ℝ) - 1) / (1 - \mu) < \gamma` with `0 < \mu < 1`. -/
lemma extOpH_coercive_of_sub1 {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    (hA_inj : ∀ i : Fin p, Function.Injective (Matrix.toEuclideanLin (A i)))
    (hB_inj : Function.Injective (Matrix.toEuclideanLin B))
    {r : Fin p → ℝ} {μ γ β α τ σ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr_bound : ∀ i : Fin p,
      γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hα : α < 1) (hat : 0 < α + τ)
    (hσ : β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ ≤ σ) :
    let D : Matrix (Fin d) (Fin d) ℝ := σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)
    ∃ c : ℝ, 0 < c ∧ ∀ w : VarW p n d m,
      c * normSqW w ≤ innerW w (extOpH A B D r μ β α τ w) := by
  cases p with
  | zero =>
    have hγ1 : (((0 : ℕ) : ℝ) - 1) / (1 + μ) < (1 : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]
      simp only [Nat.cast_zero]
      linarith
    exact extOpH_coercive hA_inj hB_inj hμ0 hγ1 hβ (fun i ↦ Fin.elim0 i) hα hat hσ
  | succ m0 =>
    have hγ_H : (((m0 + 1 : ℕ) : ℝ) - 1) / (1 + μ) < γ := by
      refine lt_of_le_of_lt (div_le_div_of_nonneg_left ?_ (by linarith) (by linarith)) hγ
      push_cast
      linarith
    exact extOpH_coercive hA_inj hB_inj hμ0 hγ_H hβ hr_bound hα hat hσ

/-- Objective value and feasibility residual `O(1/T)` error bounds for `eADMM-LQP`
(Section 4, lines 1400–1402), with constant `\delta` uniform in `T`. -/
theorem eadmm_ergodic_obj_feasibility_rate {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ i : Fin p, ConvexOn ℝ (nonnegOrthant (m i)) (f i))
    (hg : ConvexOn ℝ Set.univ g)
    (hh : ConvexOn ℝ Set.univ h)
    (hgrad : ∀ y : EuclideanSpace ℝ (Fin d), HasGradientAt g (gradG y) y)
    {Lg : ℝ} (hLg : 0 ≤ Lg)
    (hlip : ∀ y yBar : EuclideanSpace ℝ (Fin d), ‖gradG y - gradG yBar‖ ≤ Lg * ‖y - yBar‖)
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ γ β α τ σ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hγ : ((p : ℝ) - 1) / (1 - μ) < γ)
    (hβ : 0 < β)
    (hr_bound : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hK : (α, τ) ∈ stepsizeRegionK)
    (hσ : β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Bᵀ * B)‖ + ((3 - α) / (1 + α)) * Lg ≤ σ) :
    let D : Matrix (Fin d) (Fin d) ℝ := σ • (1 : Matrix (Fin d) (Fin d) ℝ) - β • (Bᵀ * B)
    ∀ (iter : EAdmmLqpIterates A B b f gradG h D r μ β α τ),
    ∀ {wStar : VarW p n d m}, IsVISol A B b f (fun y ↦ g y + h y) Set.univ wStar →
    ∀ {κ : ℕ}, 1 ≤ κ →
    ∃ δ : ℝ, 0 ≤ δ ∧ ∀ T : ℕ,
      ‖blockMul A (ergodicAvg A B b β iter.w κ T).1 +
        Matrix.toEuclideanLin B (ergodicAvg A B b β iter.w κ T).2.1 - b‖ ≤
        δ / (2 * (1 + (T : ℝ)) * (‖wStar.2.2‖ + 1)) ∧
      |thetaObj f (fun y ↦ g y + h y) (ergodicAvg A B b β iter.w κ T) -
        thetaObj f (fun y ↦ g y + h y) wStar| ≤
        δ / (2 * (1 + (T : ℝ))) := by
  intro D iter wStar hwStar κ hκ
  let Dplus : Matrix (Fin d) (Fin d) ℝ := D + Lg • (1 : Matrix (Fin d) (Fin d) ℝ)
  obtain ⟨ξ₃, ξ₄, _, _, herg⟩ :=
    eadmm_ergodic_convergence_rate hf hg hh hgrad hLg hlip hr hμ0 hμ1 hγ hβ hr_bound hK hσ iter
  let ξ : ℝ := 2 * ‖wStar.2.2‖ + 1
  have hξ_pos : 0 < ξ := by dsimp [ξ]; positivity
  let embed : EuclideanSpace ℝ (Fin n) → VarW p n d m :=
    fun lam ↦ (wStar.1, wStar.2.1, lam) - iter.w κ
  let φ_lam : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun lam ↦ innerW (embed lam) (extOpH A B D r μ β α τ (embed lam)) +
      ξ₃ * ‖resE A B b iter.w κ‖ ^ 2 +
      ξ₄ * inner ℝ (resEySucc iter.w (κ - 1))
        (Matrix.toEuclideanLin Dplus (resEySucc iter.w (κ - 1)))
  have hembed_cont : Continuous embed :=
    (Continuous.prodMk continuous_const
      (Continuous.prodMk continuous_const continuous_id)).sub continuous_const
  have hφ_cont : Continuous φ_lam :=
    ((continuous_innerW hembed_cont
      ((continuous_extOpH A B D r μ β α τ).comp hembed_cont)).add
      continuous_const).add continuous_const
  obtain ⟨lamMax, _, hMax⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ξ).exists_isMaxOn
      ⟨0, by simp [le_of_lt hξ_pos]⟩ hφ_cont.continuousOn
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
    · simp [le_of_lt hξ_pos]
    · have hnorm_pos : 0 < ‖resT‖ := norm_pos_iff.mpr h0
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hξ_pos hnorm_pos),
        div_mul_cancel₀ _ (ne_of_gt hnorm_pos)]
  let wTest : VarW p n d m := (wStar.1, wStar.2.1, lam_dir)
  have hinner_test : innerW (wT - wTest) (viOp A B b wTest) = ξ * ‖resT‖ := by
    simp only [wTest, innerW_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      viOp_fst, viOp_snd_fst, viOp_snd_snd]
    have hx_adj :
        (∑ i : Fin p, inner ℝ (wT.1 i - wStar.1 i) (-(Matrix.toEuclideanLin (A i)ᵀ lam_dir))) =
        -inner ℝ lam_dir (blockMul A wT.1 - blockMul A wStar.1) := by
      simp_rw [inner_neg_right, inner_toEuclideanLin_transpose_extc]
      rw [Finset.sum_neg_distrib, ← sum_inner, real_inner_comm]
      congr 2
      simp only [blockMul_def, ← Finset.sum_sub_distrib, map_sub]
    have hy_adj :
        inner ℝ (wT.2.1 - wStar.2.1) (-(Matrix.toEuclideanLin Bᵀ lam_dir)) =
        -inner ℝ lam_dir (Matrix.toEuclideanLin B wT.2.1 - Matrix.toEuclideanLin B wStar.2.1) := by
      rw [inner_neg_right, inner_toEuclideanLin_transpose_extc, real_inner_comm, map_sub]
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
  have herg_test := herg κ T hκ wTest hwStar.1
  have htheta_test : thetaObj f (fun y ↦ g y + h y) wTest =
      thetaObj f (fun y ↦ g y + h y) wStar := by
    simp only [thetaObj_apply, wTest]
  have hφ_le_δ : φ_lam lam_dir ≤ δ := le_trans (hMax hlam_mem) (le_max_left _ _)
  have hden_pos : 0 < 2 * (1 + (T : ℝ)) := by positivity
  have hxi_rate : thetaObj f (fun y ↦ g y + h y) wT -
      thetaObj f (fun y ↦ g y + h y) wStar + ξ * ‖resT‖ ≤ δ / (2 * (1 + (T : ℝ))) := by
    have h1 : thetaObj f (fun y ↦ g y + h y) wT -
        thetaObj f (fun y ↦ g y + h y) wStar + ξ * ‖resT‖ ≤
        (1 / (2 * (1 + (T : ℝ)))) * φ_lam lam_dir := by
      rw [htheta_test, hinner_test] at herg_test
      exact herg_test
    have h2 : (1 / (2 * (1 + (T : ℝ)))) * φ_lam lam_dir ≤ δ / (2 * (1 + (T : ℝ))) := by
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hφ_le_δ (le_of_lt hden_pos)
    exact le_trans h1 h2
  let N0 : ℝ := 1 + (T : ℝ)
  have hN0_pos : 0 < N0 := by dsimp [N0]; positivity
  have hcard : ((Finset.Icc κ (κ + T)).card : ℝ) = N0 := by
    rw [Nat.card_Icc, show κ + T + 1 - κ = T + 1 by omega]
    push_cast
    dsimp [N0]
    ring
  have hlow_aux : -(‖wStar.2.2‖ * ‖resT‖) ≤
      thetaObj f (fun y ↦ g y + h y) wT - thetaObj f (fun y ↦ g y + h y) wStar := by
    have hvi_star := (isVISol_iff_minty.mp hwStar).2 wT
      ⟨fun i ↦ by
        rw [ergodicAvg_fst_apply]
        exact (convex_nonnegOrthant (m i)).sum_mem
          (fun _ _ ↦ inv_nonneg.mpr (le_of_lt hN0_pos))
          (by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ (ne_of_gt hN0_pos)])
          (fun k _ ↦ posOrthant_subset_nonnegOrthant _ (iter.x_succ_pos k i)),
       Set.mem_univ _⟩
    have hinner_star : innerW (wT - wStar) (viOp A B b wT) =
        -inner ℝ wStar.2.2 resT := by
      simp only [innerW_def, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
        viOp_fst, viOp_snd_fst, viOp_snd_snd]
      have hx_adj :
          (∑ i : Fin p, inner ℝ (wT.1 i - wStar.1 i) (-(Matrix.toEuclideanLin (A i)ᵀ wT.2.2))) =
          -inner ℝ wT.2.2 (blockMul A wT.1 - blockMul A wStar.1) := by
        simp_rw [inner_neg_right, inner_toEuclideanLin_transpose_extc]
        rw [Finset.sum_neg_distrib, ← sum_inner, real_inner_comm]
        congr 2
        simp only [blockMul_def, ← Finset.sum_sub_distrib, map_sub]
      have hy_adj :
          inner ℝ (wT.2.1 - wStar.2.1) (-(Matrix.toEuclideanLin Bᵀ wT.2.2)) =
          -inner ℝ wT.2.2 (Matrix.toEuclideanLin B wT.2.1 -
            Matrix.toEuclideanLin B wStar.2.1) := by
        rw [inner_neg_right, inner_toEuclideanLin_transpose_extc, real_inner_comm, map_sub]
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
  have hxi_def : ξ = 2 * ‖wStar.2.2‖ + 1 := rfl
  have hmain : (‖wStar.2.2‖ + 1) * ‖resT‖ ≤ δ / (2 * (1 + (T : ℝ))) := by
    have hxi_rate' : thetaObj f (fun y ↦ g y + h y) wT -
        thetaObj f (fun y ↦ g y + h y) wStar + (2 * ‖wStar.2.2‖ + 1) * ‖resT‖ ≤
        δ / (2 * (1 + (T : ℝ))) := by
      rw [← hxi_def]; exact hxi_rate
    linarith
  refine ⟨?_, ?_⟩
  · rw [← div_div, le_div_iff₀ (by positivity), mul_comm]
    exact hmain
  · have hlow2 : -(δ / (2 * (1 + (T : ℝ)))) ≤
        thetaObj f (fun y ↦ g y + h y) wT - thetaObj f (fun y ↦ g y + h y) wStar := by
      have hmul : ‖wStar.2.2‖ * ‖resT‖ ≤ δ / (2 * (1 + (T : ℝ))) := by
        have h1 := mul_le_mul_of_nonneg_left hmain (norm_nonneg wStar.2.2)
        nlinarith [norm_nonneg wStar.2.2, norm_nonneg resT,
          show 0 ≤ δ / (2 * (1 + (T : ℝ))) by positivity]
      linarith
    have hhigh : thetaObj f (fun y ↦ g y + h y) wT -
        thetaObj f (fun y ↦ g y + h y) wStar ≤ δ / (2 * (1 + (T : ℝ))) := by
      have hxi_rate' : thetaObj f (fun y ↦ g y + h y) wT -
          thetaObj f (fun y ↦ g y + h y) wStar + (2 * ‖wStar.2.2‖ + 1) * ‖resT‖ ≤
          δ / (2 * (1 + (T : ℝ))) := by
        rw [← hxi_def]; exact hxi_rate
      nlinarith [norm_nonneg wStar.2.2, norm_nonneg resT]
    exact abs_le.mpr ⟨hlow2, hhigh⟩

end

end Papers.arxiv_2103_16752

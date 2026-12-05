module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyuan Wei, Bin Gu, Heng Huang, "An
   Accelerated Variance-Reduced Conditional Gradient Sliding Algorithm for First-order and
   Zeroth-order Optimization", arXiv:2109.08858 (v1), https://arxiv.org/abs/2109.08858. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08858.StronglyConvexRegimes

/-!
# Strongly Convex ARCS: Small-Sample Regime and Unified Theorem 7

Formalizes Appendix C `Theorem 15` (``) for `n < ς` and the unified
three-regime `Theorem 7` (``) for first-order and zeroth-order strongly convex
`ARCS` (`arXiv:2109.08858v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_08858.arcs_theorem2c_fo_gamma`,
  `Papers.arxiv_2109_08858.arcs_theorem2c_fo`: exact `Γ_{T_{s₀}}` and
  `(1 + √(nτ/(3L))/2)^(-(S-s0))` first-order accelerated convergence rates
  `𝔼[f(x̃^S) - f(x*)] ≤ ... * (5 * D0 * (log S + 2) / n)` when `s0 < S` and `n < 3 * L / (4 * τ)`
  (`Theorem 15`, ``).
* `Papers.arxiv_2109_08858.arcs_theorem2c_zo_sharp_gamma`,
  `Papers.arxiv_2109_08858.arcs_theorem2c_zo_sharp`,
  `Papers.arxiv_2109_08858.arcs_theorem2c_zo`,
  `Papers.arxiv_2109_08858.arcs_theorem2c_zo_thm2`: exact-`Γ_{T_{s₀}}` and closed-form sharp
  zeroth-order small-sample bounds and both `Theorem 15` and `Theorem 7` (`Δ_2^μ`) corollaries
  under `γ_s = 1 / (5 * L * α_s)`.
* `Papers.arxiv_2109_08858.arcs_theorem2_fo`, `Papers.arxiv_2109_08858.arcs_theorem2_zo`:
  unified three-regime convergence rates (`Theorem 7`, ``).

## Source correspondence

* `main.tex:404-444` (`Theorem 7`, ``): `arcs_theorem2_fo`,
  `arcs_theorem2c_zo_thm2`, `arcs_theorem2_zo`.
* `main.tex:1475-1734` (`Theorem 15`, ``): `arcs_epoch_theta_weighted_descent`,
  `sum_scTheta_ge_mul_gamma`, `arcs_theorem2c_fo_gamma`, `arcs_theorem2c_fo`,
  `arcs_theorem2c_zo_sharp_gamma`, `arcs_theorem2c_zo_sharp`, `arcs_theorem2c_zo`.

## Formalization Notes

* `main.tex:430` (`Theorem 7`, ``, zeroth-order case): writes
  `\gamma_s = 1 / (12 d L α_s)` whereas `Theorem 15` (`main.tex:1485`) and its proof use
  `\gamma_s = 1 / (5 L α_s)`; `arcs_theorem2c_zo`, `arcs_theorem2c_zo_thm2`, and
  `arcs_theorem2_zo` use the repaired `stronglyConvexZOSchedule` with `γ_s = 1 / (5 * L * α_s)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08858

open MeasureTheory NumericalAnalysis Optimization Set TauCeti
open scoped ENNReal RealInnerProductSpace

section Helpers

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, f t = ∑ k ∈ Finset.range T, f (k + 1) := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ T + 1), Finset.sum_range_succ, ih]

/-- Exact `θ`-weighted inner-loop epoch descent inequality over `Fin (sched.T s) → Fin n`,
keeping the residual `(1 - α - p)` weight on `avgF 0` without dropping `(1 - α - p) * Γ_t`. -/
lemma arcs_epoch_theta_weighted_descent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {D τ : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} (hn : 0 < n)
    {f : Fin n → E → ℝ} (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i)) (sched : ArcsSchedule)
    (s : ℕ) (hT : 1 ≤ sched.T s) (hα : 0 ≤ sched.α s) (hp : 0 ≤ sched.p s)
    (h1αp : 0 ≤ 1 - sched.α s - sched.p s)
    (hθ_nn : ∀ t ∈ Finset.Icc 1 (sched.T s), 0 ≤ sched.θ s t)
    (hθ_pos : 0 < ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t) {ηs : ℝ}
    (hη : ∀ t ∈ Finset.Icc 1 (sched.T s), sched.η s t = ηs) (gradComp : Fin n → E → E)
    {xPrevEpoch xTilPrev xStar : E} (hxPrev : xPrevEpoch ∈ C) (hxTil : xTilPrev ∈ C)
    {ρ A err : ℝ} (hρ : 0 ≤ ρ) (hA : 0 ≤ A)
    (hθ_def : ∀ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t =
      if t < sched.T s then (1 + ρ) ^ (t - 1) - (1 - sched.α s - sched.p s) * (1 + ρ) ^ t
      else (1 + ρ) ^ (t - 1))
    (hpw : ∀ {xPrev xBarPrev : E}, xPrev ∈ C → xBarPrev ∈ C →
      A * ((n : ℝ)⁻¹ * ∑ i : Fin n, (finiteSumObj f (arcsInnerStep C D τ (sched.γ s)
        (sched.α s) (sched.p s) ηs gradComp xTilPrev i xPrev xBarPrev).2 - finiteSumObj f xStar))
        + (1 + ρ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖xStar - (arcsInnerStep C D τ (sched.γ s)
          (sched.α s) (sched.p s) ηs gradComp xTilPrev i xPrev xBarPrev).1‖ ^ 2) ≤
        A * (1 - sched.α s - sched.p s) * (finiteSumObj f xBarPrev - finiteSumObj f xStar) +
          A * sched.p s * (finiteSumObj f xTilPrev - finiteSumObj f xStar) +
          1 / 2 * ‖xStar - xPrev‖ ^ 2 + err) :
    let Γ : ℕ → ℝ := fun r ↦ (1 + ρ) ^ r
    let Ww : ℝ := ∑ t ∈ Finset.Icc 1 (sched.T s), Γ (t - 1)
    let Wθ : ℝ := ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t
    A * Wθ * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
        (finiteSumObj f (arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).2 -
          finiteSumObj f xStar)) + (1 / 2) * Γ (sched.T s) * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ *
        ∑ σ : Fin (sched.T s) → Fin n,
          ‖(arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).1 - xStar‖ ^ 2) ≤
      A * (1 - sched.α s - sched.p s + sched.p s * Ww) *
        (finiteSumObj f xTilPrev - finiteSumObj f xStar) +
        (1 / 2) * ‖xPrevEpoch - xStar‖ ^ 2 + Ww * err := by
  dsimp only; let Γ : ℕ → ℝ := fun r ↦ (1 + ρ) ^ r
  let Ww : ℝ := ∑ t ∈ Finset.Icc 1 (sched.T s), Γ (t - 1)
  let Wθ : ℝ := ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t
  let avgF : ℕ → ℝ := fun r ↦ ((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
    (finiteSumObj f (arcsInner C D τ sched s gradComp xPrevEpoch xTilPrev σ r).2 -
      finiteSumObj f xStar)
  let avgX : ℕ → ℝ := fun r ↦ ((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
    ‖xStar - (arcsInner C D τ sched s gradComp xPrevEpoch xTilPrev σ r).1‖ ^ 2
  have hnT_ne : ((n ^ sched.T s : ℕ) : ℝ) ≠ 0 := by positivity
  have hcard : (Fintype.card (Fin (sched.T s) → Fin n) : ℝ) = ((n ^ sched.T s : ℕ) : ℝ) := by simp
  have hweighted : ∀ k ∈ Finset.range (sched.T s),
      A * (Γ k * avgF (k + 1)) + (1 / 2) * (Γ (k + 1) * avgX (k + 1)) ≤
        A * (1 - sched.α s - sched.p s) * (Γ k * avgF k) +
          A * sched.p s * Γ k * (finiteSumObj f xTilPrev - finiteSumObj f xStar) +
          (1 / 2) * (Γ k * avgX k) + Γ k * err := fun k hk ↦ by
    have hk' : k < sched.T s := Finset.mem_range.1 hk
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦
      have hm := arcsInner_mem hC τ sched s hα hp h1αp gradComp hxPrev hxTil σ k
      hpw hm.1 hm.2) (inv_nonneg.2 (Nat.cast_nonneg (n ^ sched.T s)))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcard] at hsum
    have hstep : A * avgF (k + 1) + (1 + ρ) / 2 * avgX (k + 1) ≤
        A * (1 - sched.α s - sched.p s) * avgF k +
          A * sched.p s * (finiteSumObj f xTilPrev - finiteSumObj f xStar) +
          (1 / 2) * avgX k + err := by
      dsimp only [avgF, avgX]
      rw [arcsInner_avg_step_eq C D τ sched s hn gradComp xPrevEpoch xTilPrev hk'
          (fun p ↦ finiteSumObj f p.2 - finiteSumObj f xStar),
        arcsInner_avg_step_eq C D τ sched s hn gradComp xPrevEpoch xTilPrev hk'
          (fun p ↦ ‖xStar - p.1‖ ^ 2), hη (k + 1) (Finset.mem_Icc.2 ⟨by omega, hk'⟩)]
      simp only [← Finset.mul_sum] at hsum ⊢
      refine (le_of_eq (by ring)).trans (hsum.trans (le_of_eq ?_)); field_simp [hnT_ne]
    have hmul := mul_le_mul_of_nonneg_left hstep (by dsimp only [Γ]; positivity : 0 ≤ Γ k)
    have hΓsucc : Γ (k + 1) = Γ k * (1 + ρ) := by dsimp only [Γ]; rw [pow_succ]
    rw [hΓsucc]
    exact (le_of_eq (by ring)).trans (hmul.trans (le_of_eq (by ring)))
  have hsum_range := Finset.sum_le_sum hweighted
  have hIcc_eq : ∑ k ∈ Finset.range (sched.T s), Γ k = Ww := by
    dsimp only [Ww]; rw [sum_Icc_one_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have havgX0 : Γ 0 * avgX 0 = ‖xPrevEpoch - xStar‖ ^ 2 := by
    simp only [Γ, pow_zero, one_mul, avgX, arcsInner_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ hnT_ne, norm_sub_rev]
  have havgF0 : Γ 0 * avgF 0 = finiteSumObj f xTilPrev - finiteSumObj f xStar := by
    simp only [Γ, pow_zero, one_mul, avgF, arcsInner_zero, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard, ← mul_assoc, inv_mul_cancel₀ hnT_ne]
  have hdiff_X : (1 / 2) * (Γ (sched.T s) * avgX (sched.T s)) - (1 / 2) * ‖xPrevEpoch - xStar‖ ^ 2 =
      (1 / 2) * ∑ k ∈ Finset.range (sched.T s), Γ (k + 1) * avgX (k + 1) -
        (1 / 2) * ∑ k ∈ Finset.range (sched.T s), Γ k * avgX k := by
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun k ↦ Γ k * avgX k) (sched.T s), havgX0]
  have hF_tel : (∑ k ∈ Finset.range (sched.T s), Γ k * avgF (k + 1)) -
      (1 - sched.α s - sched.p s) * ∑ k ∈ Finset.range (sched.T s), Γ k * avgF k =
      (∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t * avgF t) -
        (1 - sched.α s - sched.p s) * (finiteSumObj f xTilPrev - finiteSumObj f xStar) := by
    obtain ⟨T1, hT1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : sched.T s ≠ 0)
    have hsum1 : ∑ k ∈ Finset.range (T1 + 1), Γ k * avgF (k + 1) =
        (∑ k ∈ Finset.range T1, Γ k * avgF (k + 1)) + Γ T1 * avgF (T1 + 1) :=
      Finset.sum_range_succ (fun k ↦ Γ k * avgF (k + 1)) T1
    have hsum2 : ∑ k ∈ Finset.range (T1 + 1), Γ k * avgF k =
        Γ 0 * avgF 0 + ∑ k ∈ Finset.range T1, Γ (k + 1) * avgF (k + 1) :=
      (Finset.sum_range_succ' (fun k ↦ Γ k * avgF k) T1).trans (add_comm _ _)
    have hsum3 : ∑ t ∈ Finset.Icc 1 (T1 + 1), sched.θ s t * avgF t =
        (∑ k ∈ Finset.range T1, sched.θ s (k + 1) * avgF (k + 1)) +
          sched.θ s (T1 + 1) * avgF (T1 + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ T1 + 1), sum_Icc_one_eq_sum_range]
    have hθ_top : sched.θ s (T1 + 1) = Γ T1 := by
      have hmem : T1 + 1 ∈ Finset.Icc 1 (sched.T s) := by rw [hT1]; simp
      rw [hθ_def (T1 + 1) hmem, ite_eq_right_iff.2 (fun h ↦ by omega), Nat.add_sub_cancel]
    have hθ_mid : ∀ k ∈ Finset.range T1,
        sched.θ s (k + 1) = Γ k - (1 - sched.α s - sched.p s) * Γ (k + 1) := fun k hk ↦ by
      have hk' := Finset.mem_range.1 hk
      have hmem : k + 1 ∈ Finset.Icc 1 (sched.T s) := by
        rw [hT1]; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      rw [hθ_def (k + 1) hmem, ite_eq_left_iff.2 (fun h ↦ by omega), Nat.add_sub_cancel]
    have hcongr : ∑ k ∈ Finset.range T1, sched.θ s (k + 1) * avgF (k + 1) =
        ∑ k ∈ Finset.range T1, (Γ k * avgF (k + 1) -
          (1 - sched.α s - sched.p s) * (Γ (k + 1) * avgF (k + 1))) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hθ_mid k hk]; ring
    rw [hT1, hsum1, hsum2, hsum3, hθ_top, hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum,
      havgF0]
    ring
  have hjensen : Wθ * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
        (finiteSumObj f (arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).2 -
          finiteSumObj f xStar)) ≤ ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t * avgF t := by
    have hpt : ∀ σ : Fin (sched.T s) → Fin n,
        Wθ * (finiteSumObj f (arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).2 -
            finiteSumObj f xStar) ≤ ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t *
          (finiteSumObj f (arcsInner C D τ sched s gradComp xPrevEpoch xTilPrev σ t).2 -
            finiteSumObj f xStar) := fun σ ↦ by
      have hm := mul_le_mul_of_nonneg_left (finiteSumObj_arcsEpoch_snd_le hconv C D τ sched s
        hθ_nn hθ_pos gradComp xPrevEpoch xTilPrev σ) hθ_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hθ_pos.ne', one_mul] at hm
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; dsimp only [Wθ] at hm ⊢
      linarith
    have hsum_σ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦
      hpt σ) (inv_nonneg.2 (Nat.cast_nonneg (n ^ sched.T s)))
    refine (le_of_eq (by rw [← Finset.mul_sum]; ring)).trans (hsum_σ.trans (le_of_eq ?_))
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp only [avgF]; rw [← Finset.mul_sum, mul_left_comm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_range
  have hB_sum : ∑ k ∈ Finset.range (sched.T s),
      A * sched.p s * Γ k * (finiteSumObj f xTilPrev - finiteSumObj f xStar) =
      A * sched.p s * Ww * (finiteSumObj f xTilPrev - finiteSumObj f xStar) := by
    rw [← Finset.sum_mul]; simp only [mul_assoc, ← Finset.mul_sum, hIcc_eq]
  have hE_sum : ∑ k ∈ Finset.range (sched.T s), Γ k * err = Ww * err := by
    rw [← Finset.sum_mul, hIcc_eq]
  have hA_tel : A * (∑ k ∈ Finset.range (sched.T s), Γ k * avgF (k + 1)) -
      A * (1 - sched.α s - sched.p s) * (∑ k ∈ Finset.range (sched.T s), Γ k * avgF k) =
      A * (∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t * avgF t) -
        A * (1 - sched.α s - sched.p s) * (finiteSumObj f xTilPrev - finiteSumObj f xStar) := by
    rw [mul_assoc A, ← mul_sub, hF_tel]; ring
  have hX_eq : avgX (sched.T s) = ((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
      ‖(arcsEpoch C D τ sched s gradComp xPrevEpoch xTilPrev σ).1 - xStar‖ ^ 2 :=
    congrArg (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun σ _ ↦ by rw [arcsEpoch_fst, norm_sub_rev])
  have hAj := mul_le_mul_of_nonneg_left hjensen hA
  rw [← hX_eq]
  have hring : A * (1 - sched.α s - sched.p s + sched.p s * Ww) *
        (finiteSumObj f xTilPrev - finiteSumObj f xStar) =
      A * (1 - sched.α s - sched.p s) * (finiteSumObj f xTilPrev - finiteSumObj f xStar) +
        A * sched.p s * Ww * (finiteSumObj f xTilPrev - finiteSumObj f xStar) := by ring
  dsimp only [Ww, Wθ, Γ] at *
  linarith [hring]

/-- Lower bound `∑ θ_t ≥ Γ_{T₀} * (1 - α - p + p * ∑ Γ_{t-1})` for `p = 1 / 2`, `0 ≤ ρ`,
`ρ * T₀ ≤ α`, and `ρ * (T₀ - 1) ≤ 1`. -/
lemma sum_scTheta_ge_mul_gamma {α p ρ : ℝ} {T0 : ℕ} (hT0 : 1 ≤ T0) (hp : p = 1 / 2)
    (hρ : 0 ≤ ρ) (hαρ : ρ * (T0 : ℝ) ≤ α) (hαρ1 : ρ * ((T0 - 1 : ℕ) : ℝ) ≤ 1) :
    let Γ : ℕ → ℝ := fun r ↦ (1 + ρ) ^ r
    let Ww : ℝ := ∑ t ∈ Finset.Icc 1 T0, Γ (t - 1)
    let Wθ : ℝ := ∑ t ∈ Finset.Icc 1 T0,
      if t < T0 then Γ (t - 1) - (1 - α - p) * Γ t else Γ (t - 1)
    Γ T0 * (1 - α - p + p * Ww) ≤ Wθ := by
  dsimp only
  let Γ : ℕ → ℝ := fun r ↦ (1 + ρ) ^ r
  let c : ℝ := 1 - α - p
  have hWw_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 T0, Γ (t - 1) :=
    Finset.sum_nonneg fun t _ ↦ pow_nonneg (by linarith) _
  have hWθ_id : (∑ t ∈ Finset.Icc 1 T0,
      if t < T0 then Γ (t - 1) - c * Γ t else Γ (t - 1)) =
      Γ T0 * c + (1 - c * (1 + ρ)) * ∑ t ∈ Finset.Icc 1 T0, Γ (t - 1) := by
    have h1 : (∑ t ∈ Finset.Icc 1 T0,
          if t < T0 then Γ (t - 1) - c * Γ t else Γ (t - 1)) =
        (∑ t ∈ Finset.Icc 1 (T0 - 1), (Γ (t - 1) - c * Γ t)) + Γ (T0 - 1) := by
      have htop : (if T0 < T0 then Γ (T0 - 1) - c * Γ T0 else Γ (T0 - 1)) = Γ (T0 - 1) :=
        ite_eq_right_iff.2 fun h ↦ absurd h (lt_irrefl T0)
      have hT0_eq : T0 = (T0 - 1) + 1 := (Nat.sub_add_cancel hT0).symm
      have hsplit : ∑ t ∈ Finset.Icc 1 T0,
            (if t < T0 then Γ (t - 1) - c * Γ t else Γ (t - 1)) =
          (∑ t ∈ Finset.Icc 1 (T0 - 1),
            (if t < T0 then Γ (t - 1) - c * Γ t else Γ (t - 1))) +
            (if T0 < T0 then Γ (T0 - 1) - c * Γ T0 else Γ (T0 - 1)) := by
        conv_lhs => rw [hT0_eq]
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (T0 - 1) + 1), ← hT0_eq]
      rw [htop] at hsplit; rw [hsplit]; congr 1
      exact Finset.sum_congr rfl fun t ht ↦
        ite_eq_left_iff.2 fun h ↦ absurd (by have := (Finset.mem_Icc.1 ht).2; omega) h
    have h2 : ∑ t ∈ Finset.Icc 1 T0, (Γ (t - 1) - c * Γ t) =
        (∑ t ∈ Finset.Icc 1 (T0 - 1), (Γ (t - 1) - c * Γ t)) + (Γ (T0 - 1) - c * Γ T0) := by
      have hT0_eq : T0 = (T0 - 1) + 1 := (Nat.sub_add_cancel hT0).symm
      conv_lhs => rw [hT0_eq]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ (T0 - 1) + 1), ← hT0_eq]
    have h3 : ∑ t ∈ Finset.Icc 1 T0, (Γ (t - 1) - c * Γ t) =
        (1 - c * (1 + ρ)) * ∑ t ∈ Finset.Icc 1 T0, Γ (t - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
      have hΓt : Γ t = Γ (t - 1) * (1 + ρ) := by
        dsimp only [Γ]; rw [← pow_succ, Nat.sub_add_cancel ht1]
      rw [hΓt]; ring
    linarith
  have hcoef : p * Γ T0 ≤ 1 - c * (1 + ρ) := by
    have hsub_cast : ((T0 - 1 : ℕ) : ℝ) = (T0 : ℝ) - 1 := by rw [Nat.cast_sub hT0, Nat.cast_one]
    have hbin := one_add_pow_le_one_add_two_mul hρ hαρ1
    have hp_mul := mul_le_mul_of_nonneg_left hbin (by positivity : 0 ≤ p * (1 + ρ))
    have hΓ_eq : p * (1 + ρ) * (1 + ρ) ^ (T0 - 1) = p * Γ T0 := by
      dsimp only [Γ]; rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hT0]
    have h12 : p * (1 + ρ) * (1 + 2 * ρ * ((T0 - 1 : ℕ) : ℝ)) ≤
        (1 + ρ) * (α + p - ρ) := by
      rw [hp, hsub_cast]
      have hdiff : (1 + ρ) * (α + (1 / 2 : ℝ) - ρ) -
          (1 / 2 : ℝ) * (1 + ρ) * (1 + 2 * ρ * ((T0 : ℝ) - 1)) =
          (1 + ρ) * (α - ρ * (T0 : ℝ)) := by ring
      have hnn : 0 ≤ (1 + ρ) * (α - ρ * (T0 : ℝ)) := mul_nonneg (by linarith) (by linarith)
      linarith
    have hid : 1 - c * (1 + ρ) = (1 + ρ) * (α + p - ρ) + ρ ^ 2 := by dsimp only [c]; ring
    have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef hWw_nn
  dsimp only [c] at hWθ_id hmul ⊢; linarith

private lemma sc_small_n_lyapunov_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} {D τ : ℝ} (hC : HasBoundedDiam C D) (sched : ArcsSchedule)
    {n S : ℕ} (hn : 0 < n) (hS0 : epochThreshold n < S)
    {k L ρ M ΓT D0 E_init Ezo_in c_eta c_out : ℝ}
    (hk : 0 < k) (hΓ : 1 < ΓT) (hM : 0 < M) (hD0 : 0 ≤ D0)
    (hEzo_nn : 0 ≤ Ezo_in) (hc_eta : 0 ≤ c_eta)
    (hc_out : k + c_eta ≤ c_out) (g : Fin n → E → E) (f : Fin n → E → ℝ) {x0 xTil0 xStar : E}
    (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    (hvalid : ∀ r, 0 ≤ sched.α r ∧ sched.p r = 1 / 2 ∧ 0 ≤ 1 - sched.α r - sched.p r ∧
      (∀ t, 0 ≤ sched.θ r t) ∧ 0 < ∑ t ∈ Finset.Icc 1 (sched.T r), sched.θ r t)
    (hdesc : ∀ s, epochThreshold n < s → s ≤ S → ∀ ωPrev : ArcsTape sched.T n (s - 1),
      let prev := arcsRun C D τ sched g x0 xTil0 (s - 1) ωPrev
      ΓT * M * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
          (finiteSumObj f (arcsEpoch C D τ sched s g prev.1 prev.2 σ).2 - finiteSumObj f xStar)) +
        (1 / 2) * ΓT * (((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
          ‖(arcsEpoch C D τ sched s g prev.1 prev.2 σ).1 - xStar‖ ^ 2) ≤
        M * (finiteSumObj f prev.2 - finiteSumObj f xStar) + (1 / 2) * ‖prev.1 - xStar‖ ^ 2 +
          M * (c_eta * (1 / ΓT) ^ (s - epochThreshold n - 1) * D0 / ((s : ℝ) * (n : ℝ)) +
            Ezo_in))
    (hs0_m : 1 / (2 * M) ≤ 2 * (k * L / (8 * (scArcsT n (epochThreshold n) : ℝ))))
    (hs0_lyap : (∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0
          (epochThreshold n) ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure sched.T n (epochThreshold n)) +
      k * L / (8 * (scArcsT n (epochThreshold n) : ℝ)) *
        (∫ ω, ‖(arcsRun C D τ sched g x0 xTil0 (epochThreshold n) ω).1 - xStar‖ ^ 2
          ∂arcsMeasure sched.T n (epochThreshold n)) ≤
      k * D0 * (Real.log (epochThreshold n) + 2) / 2 ^ (epochThreshold n + 1) + E_init)
    (hρ : 1 + ρ ≤ ΓT) (hρ_pos : 0 < ρ) :
    ∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure sched.T n S ≤
      (1 / ΓT) ^ (S - epochThreshold n) * (c_out * D0 * (Real.log S + 2) / (n : ℝ)) +
        Ezo_in / ρ + (1 / ΓT) ^ (S - epochThreshold n) * (2 * E_init) := by
  set s0 : ℕ := epochThreshold n; have hs0_pos : 1 ≤ s0 := epochThreshold_pos n
  have hS1 : 1 ≤ S := hs0_pos.trans hS0.le; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hΓ_pos : 0 < ΓT := lt_trans zero_lt_one hΓ
  let EF : ℕ → ℝ := fun s ↦ ∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 s ω).2 -
    finiteSumObj f xStar) ∂arcsMeasure sched.T n s
  let EX : ℕ → ℝ := fun s ↦
    ∫ ω, ‖(arcsRun C D τ sched g x0 xTil0 s ω).1 - xStar‖ ^ 2 ∂arcsMeasure sched.T n s
  let Φ : ℕ → ℝ := fun s ↦ EF s + (1 / (2 * M)) * EX s
  have hstep : ∀ s : ℕ, s0 < s → s ≤ S → Φ s ≤ (1 / ΓT) * Φ (s - 1) +
      ((1 / ΓT) ^ (s - s0) * (c_eta * D0 / ((s : ℝ) * (n : ℝ))) + (1 / ΓT) * Ezo_in) := by
    intro s hs_gt hsS; have hs1 : 1 ≤ s := by omega
    have hsucc := integral_arcsRun_lyapunov_succ C D τ sched hn g x0 xTil0 xStar f s hs1
      1 (1 / (2 * M)) (1 / ΓT) (1 / ΓT * (1 / (2 * M)))
      ((1 / ΓT) ^ (s - s0) * (c_eta * D0 / ((s : ℝ) * (n : ℝ))) + (1 / ΓT) * Ezo_in) fun ωPrev ↦ by
      dsimp only
      have hmul := mul_le_mul_of_nonneg_left (hdesc s hs_gt hsS ωPrev)
        (by positivity : 0 ≤ 1 / (ΓT * M))
      have hexp : s - s0 = (s - s0 - 1) + 1 := by omega
      have hpow : (1 / ΓT) ^ (s - s0) = (1 / ΓT) * (1 / ΓT) ^ (s - s0 - 1) := by
        conv_lhs => rw [hexp, pow_succ']
      have hid1 : 1 / (ΓT * M) * (ΓT * M) = 1 := by field_simp [hΓ_pos.ne', hM.ne']
      have hid2 : 1 / (ΓT * M) * ((1 / 2 : ℝ) * ΓT) = (1 / (2 * M)) := by
        field_simp [hΓ_pos.ne', hM.ne']
      have hid3 : 1 / (ΓT * M) * M = 1 / ΓT := by field_simp [hΓ_pos.ne', hM.ne']
      have herr1 : 1 / (ΓT * M) * (M * (c_eta * (1 / ΓT) ^ (s - s0 - 1) * D0 /
            ((s : ℝ) * (n : ℝ)))) =
          (1 / ΓT) ^ (s - s0) * (c_eta * D0 / ((s : ℝ) * (n : ℝ))) := by
        rw [hpow]; field_simp [hΓ_pos.ne', hM.ne']
      have herr2 : 1 / (ΓT * M) * (M * Ezo_in) = (1 / ΓT) * Ezo_in := by
        field_simp [hΓ_pos.ne', hM.ne']
      simp only [mul_add] at hmul
      rw [← mul_assoc (1 / (ΓT * M)) (ΓT * M), hid1,
        ← mul_assoc (1 / (ΓT * M)) ((1 / 2 : ℝ) * ΓT), hid2,
        ← mul_assoc (1 / (ΓT * M)) M, hid3,
        ← mul_assoc (1 / (ΓT * M)) (1 / 2 : ℝ),
        show 1 / (ΓT * M) * (1 / 2 : ℝ) = (1 / ΓT) * (1 / (2 * M)) by
          field_simp [hΓ_pos.ne', hM.ne'],
        herr1, herr2] at hmul
      exact (le_of_eq (by ring)).trans (hmul.trans (le_of_eq (by ring)))
    refine (le_of_eq (by dsimp only [Φ]; ring)).trans
      (hsucc.trans (le_of_eq (by dsimp only [Φ]; ring)))
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le hS0.le
  have htel_ind : ∀ r : ℕ, r ≤ m → Φ (s0 + r) ≤ (1 / ΓT) ^ r * Φ s0 +
      (1 / ΓT) ^ r * (c_eta * D0 / (n : ℝ) * ∑ j ∈ Finset.Icc (s0 + 1) (s0 + r), (j : ℝ)⁻¹) +
      (∑ j ∈ Finset.range r, (1 / ΓT) ^ (j + 1)) * Ezo_in := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr; have hprev := ih (by omega); have hs := hstep (s0 + r + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel, show s0 + r + 1 - s0 = r + 1 by omega] at hs
      have hsplit : ∑ j ∈ Finset.Icc (s0 + 1) (s0 + (r + 1)), (j : ℝ)⁻¹ =
          (∑ j ∈ Finset.Icc (s0 + 1) (s0 + r), (j : ℝ)⁻¹) + ((s0 + (r + 1) : ℕ) : ℝ)⁻¹ := by
        rw [show s0 + (r + 1) = s0 + r + 1 by omega,
          Finset.sum_Icc_succ_top (by omega : s0 + 1 ≤ s0 + r + 1)]
      have hmul := mul_le_mul_of_nonneg_left hprev (by positivity : 0 ≤ 1 / ΓT)
      have hterm : (1 / ΓT) ^ (r + 1) * (c_eta * D0 / (((s0 + (r + 1) : ℕ) : ℝ) * (n : ℝ))) =
          (1 / ΓT) ^ (r + 1) * (c_eta * D0 / (n : ℝ) * ((s0 + (r + 1) : ℕ) : ℝ)⁻¹) := by
        have hne : ((s0 + (r + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hn_pos.ne', hne]
      have hgeo : (1 / ΓT) * ((∑ j ∈ Finset.range r, (1 / ΓT) ^ (j + 1)) * Ezo_in) +
          (1 / ΓT) * Ezo_in = (∑ j ∈ Finset.range (r + 1), (1 / ΓT) ^ (j + 1)) * Ezo_in := by
        have hsum : 1 / ΓT * ∑ j ∈ Finset.range r, (1 / ΓT) ^ (j + 1) =
            ∑ x ∈ Finset.range r, (1 / ΓT) ^ (x + 1 + 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ']; ring
        rw [Finset.sum_range_succ', zero_add, pow_one, add_mul, ← mul_assoc, hsum]
      rw [show s0 + r + 1 = s0 + (r + 1) by omega] at hs; rw [hsplit]; simp only [mul_add] at hmul ⊢
      linarith [show (1 / ΓT) * ((1 / ΓT) ^ r * Φ s0) = (1 / ΓT) ^ (r + 1) * Φ s0 by
          rw [pow_succ']; ring,
        show (1 / ΓT) * ((1 / ΓT) ^ r * (c_eta * D0 / (n : ℝ) *
            ∑ j ∈ Finset.Icc (s0 + 1) (s0 + r), (j : ℝ)⁻¹)) = (1 / ΓT) ^ (r + 1) *
          (c_eta * D0 / (n : ℝ) * ∑ j ∈ Finset.Icc (s0 + 1) (s0 + r), (j : ℝ)⁻¹) by
          rw [pow_succ']; ring]
  have htel := htel_ind m le_rfl; rw [← hm_eq, show m = S - s0 by omega] at htel
  have hEF_s0 : 0 ≤ EF s0 := integral_arcsMeasure_obj_nonneg sched g f hmin s0 fun ω ↦
    (arcsRun_mem hC τ sched g hx0 hxTil0 (fun r _ ↦ (hvalid r).1)
      (fun r _ ↦ by rw [(hvalid r).2.1]; norm_num) (fun r _ ↦ (hvalid r).2.2.1)
      (fun r _ t _ ↦ (hvalid r).2.2.2.1 t) (fun r _ ↦ (hvalid r).2.2.2.2) ω).2
  have hEX_s0 := integral_arcsMeasure_sq_nonneg sched.T n s0
    (fun ω ↦ (arcsRun C D τ sched g x0 xTil0 s0 ω).1 - xStar)
  have hEX_S := integral_arcsMeasure_sq_nonneg sched.T n S
    (fun ω ↦ (arcsRun C D τ sched g x0 xTil0 S ω).1 - xStar)
  have h1 : Φ s0 ≤ 2 * (EF s0 + k * L / (8 * (scArcsT n s0 : ℝ)) * EX s0) := by
    dsimp only [Φ]; linarith [mul_le_mul_of_nonneg_right hs0_m hEX_s0]
  have h2 : Φ s0 ≤ k * D0 * (Real.log s0 + 2) / 2 ^ s0 + 2 * E_init := h1.trans
    ((mul_le_mul_of_nonneg_left hs0_lyap (by norm_num)).trans_eq (by rw [pow_succ]; ring))
  have hls0 : 0 ≤ Real.log s0 := Real.log_nonneg (by exact_mod_cast hs0_pos)
  have hlog_le := Real.log_le_log (Nat.cast_pos.2 hs0_pos) (Nat.cast_le.2 hS0.le)
  have hdiv : k * D0 * (Real.log s0 + 2) / 2 ^ s0 ≤ k * D0 * (Real.log S + 2) / (n : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) hn_pos (by
      simpa [s0] using nat_le_two_pow_epochThreshold n)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hn_pos.le)
  have hharm : c_eta * D0 / (n : ℝ) * ∑ j ∈ Finset.Icc (s0 + 1) S, (j : ℝ)⁻¹ ≤
      c_eta * D0 * (Real.log S + 1) / (n : ℝ) :=
    (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
      simp only [Finset.mem_Icc] at hx ⊢; omega) fun _ _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _)).trans
      (harmonic_sum_Icc_le_log_add_one hS1)) (by positivity : 0 ≤ c_eta * D0 / (n : ℝ))).trans_eq
      (by ring)
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg (by exact_mod_cast hS1)
  have hcoef : k * D0 * (Real.log S + 2) / (n : ℝ) + c_eta * D0 * (Real.log S + 1) / (n : ℝ) ≤
      c_out * D0 * (Real.log S + 2) / (n : ℝ) := by
    have h12 : c_eta * D0 * (Real.log S + 1) / (n : ℝ) ≤
        c_eta * D0 * (Real.log S + 2) / (n : ℝ) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
    linarith [mul_le_mul_of_nonneg_right hc_out (by positivity : 0 ≤ D0 * (Real.log S + 2) / n),
      show k * D0 * (Real.log S + 2) / (n : ℝ) + c_eta * D0 * (Real.log S + 2) / (n : ℝ) =
        (k + c_eta) * (D0 * (Real.log S + 2) / (n : ℝ)) by ring,
      show c_out * D0 * (Real.log S + 2) / (n : ℝ) =
        c_out * (D0 * (Real.log S + 2) / (n : ℝ)) by ring]
  have hmul := mul_le_mul_of_nonneg_left (by linarith : Φ s0 + c_eta * D0 / (n : ℝ) *
      ∑ j ∈ Finset.Icc (s0 + 1) S, (j : ℝ)⁻¹ ≤ c_out * D0 * (Real.log S + 2) / (n : ℝ) + 2 * E_init)
    (by positivity : 0 ≤ (1 / ΓT) ^ (S - s0))
  have hgeo_le : ∑ j ∈ Finset.range (S - s0), (1 / ΓT) ^ (j + 1) ≤ 1 / (ΓT - 1) := by
    have hid : (1 - (1 / ΓT)) * ∑ j ∈ Finset.range (S - s0), (1 / ΓT) ^ (j + 1) =
        (1 / ΓT) * (1 - (1 / ΓT) ^ (S - s0)) := by
      induction (S - s0) with
      | zero => simp
      | succ r ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring
    have hle : (1 - (1 / ΓT)) * ∑ j ∈ Finset.range (S - s0), (1 / ΓT) ^ (j + 1) ≤ 1 / ΓT := by
      rw [hid]
      exact mul_le_of_le_one_right (by positivity)
        (sub_le_self 1 (pow_nonneg (by positivity : 0 ≤ 1 / ΓT) (S - s0)))
    have h1m_pos : 0 < 1 - (1 / ΓT) := by
      have : 1 / ΓT < 1 := (div_lt_one hΓ_pos).2 hΓ; linarith
    refine ((le_div_iff₀' h1m_pos).2 hle).trans_eq ?_
    field_simp [hΓ_pos.ne', (by linarith : ΓT - 1 ≠ 0)]
  have hinv_Γ : 1 / (ΓT - 1) ≤ 1 / ρ :=
    div_le_div_of_nonneg_left zero_le_one hρ_pos (by linarith)
  have hc_out_pos : 0 ≤ c_out := by linarith
  have hgeo_E := mul_le_mul_of_nonneg_right (hgeo_le.trans hinv_Γ) hEzo_nn
  rw [mul_add, mul_add] at hmul
  have hbound : Φ S ≤ (1 / ΓT) ^ (S - s0) * (c_out * D0 * (Real.log S + 2) / (n : ℝ)) +
      Ezo_in / ρ + (1 / ΓT) ^ (S - s0) * (2 * E_init) := by
    have hez : (1 / ρ) * Ezo_in = Ezo_in / ρ := by ring
    linarith
  dsimp only [Φ, EF] at hbound; linarith [mul_nonneg (by positivity : 0 ≤ 1 / (2 * M)) hEX_S]

end Helpers

section FirstOrderMain

/-- Exact `Γ_{T_{s₀}}`-rate small-sample first-order strongly convex convergence bound: for
`epochThreshold n < S` and `n < scVarSigmaFO L τ = 3 * L / (4 * τ)`,
`𝔼[f(x̃^S) - f(x*)] ≤ (1 / Γ_{T_{s₀}}) ^ (S - s0) * (5 * D0 * (log S + 2) / n)`. -/
theorem arcs_theorem2c_fo_gamma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L τ : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) {x0 xTil0 xStar : E}
    (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) {S : ℕ} (hS0 : epochThreshold n < S)
    (hς : (n : ℝ) < scVarSigmaFO L τ) :
    ∫ ω, (finiteSumObj f (arcsRun C D τ (stronglyConvexFOSchedule n L τ
          (scFOD0 f L x0 xTil0 xStar)) g x0 xTil0 S ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure (stronglyConvexFOSchedule n L τ (scFOD0 f L x0 xTil0 xStar)).T n S ≤
      (1 / scGammaSeqFO (1 / (3 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaFO L τ)))) τ
            (2 ^ (epochThreshold n - 1))) ^ (S - epochThreshold n) *
        (5 * scFOD0 f L x0 xTil0 xStar * (Real.log S + 2) / (n : ℝ)) := by
  set s0 : ℕ := epochThreshold n; set D0 : ℝ := scFOD0 f L x0 xTil0 xStar
  set sched : ArcsSchedule := stronglyConvexFOSchedule n L τ D0
  have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have hs0_pos : 1 ≤ s0 := epochThreshold_pos n; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hD0 : 0 ≤ D0 := scFOD0_nonneg hL.le hxTil0 hmin
  set T0 : ℕ := 2 ^ (s0 - 1)
  have hT0_pos : 1 ≤ T0 := Nat.one_le_two_pow
  have hT0_le_n : T0 ≤ n := two_pow_epochThreshold_sub_one_le hn
  have hn2_lt : (n : ℝ) / 2 < (T0 : ℝ) := by
    simpa [T0, s0] using half_lt_two_pow_epochThreshold_sub_one n
  set α : ℝ := Real.sqrt ((n : ℝ) * τ / (3 * L)); set γ : ℝ := 1 / (3 * L * α)
  have hα_pos : 0 < α := Real.sqrt_pos.2 (by positivity)
  have hα_sq : α ^ 2 = (n : ℝ) * τ / (3 * L) := Real.sq_sqrt (by positivity)
  have hα_half : α ≤ 1 / 2 := by
    have hq : (n : ℝ) * τ / (3 * L) ≤ 1 / 4 := by
      have hς' : (n : ℝ) < 3 * L / (4 * τ) := by simpa [scVarSigmaFO_apply] using hς
      have h1 : (n : ℝ) * τ < 3 * L / 4 := by
        have := (lt_div_iff₀ (by positivity : 0 < 4 * τ)).1 hς'; linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc α = Real.sqrt ((n : ℝ) * τ / (3 * L)) := rfl
      _ ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hq
      _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hγ_pos : 0 < γ := by positivity
  have hγα_eq : γ / α = 1 / ((n : ℝ) * τ) := by
    dsimp only [γ]
    calc 1 / (3 * L * α) / α = 1 / (3 * L * α ^ 2) := by field_simp [hL.ne', hα_pos.ne']
      _ = 1 / ((n : ℝ) * τ) := by rw [hα_sq]; field_simp [hL.ne', hτ.ne']
  have hτγ_eq : τ * γ = α / (n : ℝ) := by
    dsimp only [γ]
    calc τ * (1 / (3 * L * α)) = ((n : ℝ) * τ / (3 * L)) / ((n : ℝ) * α) := by
          field_simp [hL.ne', hn_pos.ne', hα_pos.ne']
      _ = α ^ 2 / ((n : ℝ) * α) := by rw [← hα_sq]
      _ = α / (n : ℝ) := by field_simp [hn_pos.ne', hα_pos.ne']
  have hα_var_eq : Real.sqrt ((n : ℝ) / (4 * scVarSigmaFO L τ)) = α := by
    rw [scVarSigmaFO_apply]; congr 1; field_simp [hτ.ne', hL.ne']
  set ΓT : ℝ := (1 + τ * γ) ^ T0
  set Ww : ℝ := ∑ t ∈ Finset.Icc 1 T0, (1 + τ * γ) ^ (t - 1)
  set M : ℝ := (γ / α) * (1 - α - (1 / 2 : ℝ) + (1 / 2 : ℝ) * Ww)
  have hWw_bounds := sum_Icc_one_add_pow_bounds (by positivity : 0 ≤ τ * γ) T0
  have hWw_ge : (T0 : ℝ) ≤ Ww := hWw_bounds.1
  have hM_pos : 0 < M := by
    have h1 : (0 : ℝ) ≤ 1 - α - (1 / 2 : ℝ) := by linarith
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) * Ww := by
      have : (1 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0_pos
      linarith
    exact mul_pos (div_pos hγ_pos hα_pos) (by linarith)
  have hΓ_gt1 : 1 < ΓT := by
    have h1 := one_add_mul_le_pow_self (by positivity : 0 ≤ τ * γ) T0
    have hT0R : (0 : ℝ) < T0 := Nat.cast_pos.2 hT0_pos
    have : 0 < (T0 : ℝ) * (τ * γ) := mul_pos hT0R (mul_pos hτ hγ_pos)
    linarith
  have hρ_le_Γ : 1 + (1 / 2 : ℝ) * α ≤ ΓT := by
    have h1 := one_add_mul_le_pow_self (by positivity : 0 ≤ τ * γ) T0
    have h2 : (1 / 2 : ℝ) * α ≤ (T0 : ℝ) * (τ * γ) := by
      rw [hτγ_eq, show (1 / 2 : ℝ) * α = ((n : ℝ) / 2) * (α / (n : ℝ)) by
        field_simp [hn_pos.ne']]
      exact mul_le_mul_of_nonneg_right hn2_lt.le (by positivity)
    linarith
  have hW_ratio : Ww ≤ 2 * (α / γ) * M := by
    have h1 : (1 / 2 : ℝ) * Ww ≤ 1 - α - (1 / 2 : ℝ) + (1 / 2 : ℝ) * Ww := by linarith
    have h2 : (γ / α) * ((1 / 2 : ℝ) * Ww) ≤ M := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc Ww = 2 * (α / γ) * ((γ / α) * ((1 / 2 : ℝ) * Ww)) := by
          field_simp [hα_pos.ne', hγ_pos.ne']
      _ ≤ 2 * (α / γ) * M := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hnτ_lt : (n : ℝ) * τ < 3 * L / 4 := by
    have hς' : (n : ℝ) < 3 * L / (4 * τ) := by simpa [scVarSigmaFO_apply] using hς
    have := (lt_div_iff₀ (by positivity : 0 < 4 * τ)).1 hς'; linarith
  have hs0_m : 1 / (2 * M) ≤ 2 * (3 * L / (8 * (scArcsT n s0 : ℝ))) := by
    have hTs0 : (scArcsT n s0 : ℝ) = T0 := by rw [scArcsT_of_le le_rfl]
    have hM_ge : (T0 : ℝ) / (2 * (n : ℝ) * τ) ≤ M := by
      have h1 : (1 / 2 : ℝ) * (T0 : ℝ) ≤ 1 - α - (1 / 2 : ℝ) + (1 / 2 : ℝ) * Ww := by linarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ γ / α)).trans_eq' (by
        rw [hγα_eq]; field_simp [hn_pos.ne', hτ.ne'])
    have hT0R : (0 : ℝ) < T0 := Nat.cast_pos.2 hT0_pos
    have hinv := one_div_le_one_div_of_le (by positivity : 0 < (T0 : ℝ) / ((n : ℝ) * τ))
      ((mul_le_mul_of_nonneg_left hM_ge zero_le_two).trans_eq' (by ring))
    rw [one_div_div] at hinv; rw [hTs0]
    calc 1 / (2 * M) ≤ (n : ℝ) * τ / (T0 : ℝ) := hinv
      _ ≤ (3 * L / 4) / (T0 : ℝ) := div_le_div_of_nonneg_right hnτ_lt.le hT0R.le
      _ = 2 * (3 * L / (8 * (T0 : ℝ))) := by ring
  have hvalid := fun r ↦ stronglyConvexFOSchedule_valid hn hL hτ hD0 r
  have htel := sc_small_n_lyapunov_bound (τ := τ) hC sched hn hS0 (k := 3) (ρ := (1 / 2 : ℝ) * α)
    (M := M) (ΓT := ΓT) (E_init := 0) (Ezo_in := 0) (c_eta := 2) (c_out := 5) (by norm_num)
    hΓ_gt1 hM_pos hD0 le_rfl (by norm_num) (by norm_num) g f hx0 hxTil0 hmin
    (fun r ↦ ⟨(hvalid r).2.1.le, (hvalid r).2.2.2.2.1, (hvalid r).2.2.2.2.2.2.1,
      fun t ↦ ((hvalid r).2.2.2.2.2.2.2.2.2.1 t).le, (hvalid r).2.2.2.2.2.2.2.2.2.2⟩)
    (fun s hs_gt _ ωPrev ↦ by
      have hs0_s : epochThreshold n < s := hs_gt
      have hTs : sched.T s = T0 := by rw [stronglyConvexFOSchedule_T, scArcsT_of_gt hs0_s]
      have hα_var' : scArcsAlpha n (scVarSigmaFO L τ) s = α := by
        rw [scArcsAlpha_of_gt_lt hs0_s (by rw [scVarSigmaFO_apply]; positivity) hς, hα_var_eq]
      have hα_s : sched.α s = α := by rw [stronglyConvexFOSchedule_α, hα_var']
      have hγ_s : sched.γ s = γ := by rw [stronglyConvexFOSchedule_γ, hα_var']
      have hp_s : sched.p s = 1 / 2 := stronglyConvexFOSchedule_p n L τ D0 s
      set ηs : ℝ := (1 / ΓT) ^ (s - s0 - 1) * D0 / ((s : ℝ) * (n : ℝ) * L)
      have hη_nn : 0 ≤ ηs := by dsimp only [ηs]; positivity
      have hη : ∀ t ∈ Finset.Icc 1 (sched.T s), sched.η s t = ηs := fun t _ ↦ by
        rw [stronglyConvexFOSchedule_η, scEta_of_gt_lt hs0_s hς]
        have hΓ_eq : scGammaSeqFO (1 / (3 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaFO L τ)))) τ
            (2 ^ (epochThreshold n - 1)) = ΓT := by
          rw [scGammaSeqFO_apply, hα_var_eq]
        rw [hΓ_eq]
      have hTs' : scArcsT n s = T0 := scArcsT_of_gt hs0_s
      have hθ_def : ∀ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t =
          if t < sched.T s then (1 + τ * γ) ^ (t - 1) - (1 - sched.α s - sched.p s) *
            (1 + τ * γ) ^ t else (1 + τ * γ) ^ (t - 1) := fun t _ ↦ by
        rw [stronglyConvexFOSchedule_θ, hTs, hα_s, hp_s, hTs', hα_var', scTheta_def]
        simp only [scGammaSeqFO_apply]; rfl
      have hmem := scFOSchedule_arcsRun_mem hC hn hL hτ hD0 g hx0 hxTil0 (s - 1) ωPrev
      have hpw_fn : ∀ {xPrev xBarPrev : E}, xPrev ∈ C → xBarPrev ∈ C →
          (γ / α) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (finiteSumObj f (arcsInnerStep C D τ (sched.γ s)
            (sched.α s) (sched.p s) ηs g (arcsRun C D τ sched g x0 xTil0 (s - 1) ωPrev).2 i
              xPrev xBarPrev).2 - finiteSumObj f xStar)) +
            (1 + τ * γ) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖xStar - (arcsInnerStep C D τ (sched.γ s)
              (sched.α s) (sched.p s) ηs g (arcsRun C D τ sched g x0 xTil0 (s - 1) ωPrev).2 i
              xPrev xBarPrev).1‖ ^ 2) ≤
            (γ / α) * (1 - sched.α s - sched.p s) * (finiteSumObj f xBarPrev -
              finiteSumObj f xStar) +
            (γ / α) * sched.p s * (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 (s - 1) ωPrev).2 -
              finiteSumObj f xStar) + 1 / 2 * ‖xStar - xPrev‖ ^ 2 + ηs := by
        intro xPrev xBarPrev hxP _
        have hl9 := arcs_lemma9_fo hC hfs (hvalid s).2.1 (by linarith [(hvalid s).2.2.1])
          (hvalid s).2.2.2.1 hη_nn (hvalid s).2.2.2.2.2.1
          (hvalid s).2.2.2.2.2.2.1 (hvalid s).2.2.2.2.2.2.2.1.le xBarPrev
          (arcsRun C D τ sched g x0 xTil0 (s - 1) ωPrev).2 hxP hxStar
        rw [hγ_s, hα_s] at hl9
        refine (le_of_eq (by rw [hγ_s, hα_s])).trans (hl9.trans (le_of_eq ?_))
        rw [hα_s, hp_s]; ring
      have hwd := arcs_epoch_theta_weighted_descent hC hn hfs.convex_comp sched s (hvalid s).1
        (hvalid s).2.1.le (by rw [hp_s]; norm_num) (hvalid s).2.2.2.2.2.2.1
        (fun t _ ↦ ((hvalid s).2.2.2.2.2.2.2.2.2.1 t).le) (hvalid s).2.2.2.2.2.2.2.2.2.2
        hη g hmem.1 hmem.2 (ρ := τ * γ) (A := γ / α) (err := ηs) (by positivity) (by positivity)
        hθ_def hpw_fn
      dsimp only at hwd
      have hαρ : (τ * γ) * (T0 : ℝ) ≤ α := by
        calc (τ * γ) * (T0 : ℝ) = α * ((T0 : ℝ) / (n : ℝ)) := by rw [hτγ_eq]; ring
          _ ≤ α * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one hn_pos).2 (Nat.cast_le.2 hT0_le_n)) hα_pos.le
          _ = α := mul_one α
      have hαρ1 : (τ * γ) * ((T0 - 1 : ℕ) : ℝ) ≤ 1 := by
        have hsub : ((T0 - 1 : ℕ) : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast Nat.sub_le T0 1
        exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans (hαρ.trans (by linarith))
      have hΘ_ge := sum_scTheta_ge_mul_gamma (α := α) (p := 1 / 2) (ρ := τ * γ) hT0_pos rfl
        (by positivity) hαρ hαρ1
      dsimp only at hΘ_ge
      have hWθ_ge : ΓT * M ≤ (γ / α) * ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t := by
        have heq : ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t =
            ∑ t ∈ Finset.Icc 1 T0,
              if t < T0 then (1 + τ * γ) ^ (t - 1) - (1 - α - 1 / 2) * (1 + τ * γ) ^ t
              else (1 + τ * γ) ^ (t - 1) := by
          rw [hTs]; exact Finset.sum_congr rfl fun t ht ↦ by
            rw [hθ_def t (hTs.symm ▸ ht), hα_s, hp_s, hTs]
        rw [heq]; exact (mul_le_mul_of_nonneg_left hΘ_ge (by positivity : 0 ≤ γ / α)).trans_eq'
          (by dsimp only [M]; ring)
      have havg_nn : 0 ≤ ((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
          (finiteSumObj f (arcsEpoch C D τ sched s g (arcsRun C D τ sched g x0 xTil0 (s - 1)
            ωPrev).1 (arcsRun C D τ sched g x0 xTil0 (s - 1) ωPrev).2 σ).2 -
            finiteSumObj f xStar) :=
        mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun σ _ ↦ sub_nonneg.2
          (hmin (arcsEpoch_mem hC τ sched s (hvalid s).2.1.le (by rw [hp_s]; norm_num)
            (hvalid s).2.2.2.2.2.2.1 (fun t _ ↦ ((hvalid s).2.2.2.2.2.2.2.2.2.1 t).le)
            (hvalid s).2.2.2.2.2.2.2.2.2.2 g hmem.1 hmem.2 σ).2))
      have hLHS_le := mul_le_mul_of_nonneg_right hWθ_ge havg_nn
      have hWw_s : ∑ t ∈ Finset.Icc 1 (sched.T s), (1 + τ * γ) ^ (t - 1) = Ww := by rw [hTs]
      have hΓ_s : (1 + τ * γ) ^ sched.T s = ΓT := by rw [hTs]
      have hM_s : (γ / α) * (1 - sched.α s - sched.p s + sched.p s * Ww) = M := by
        rw [hα_s, hp_s]
      have hη_le : Ww * ηs ≤ M * (2 * (1 / ΓT) ^ (s - s0 - 1) * D0 / ((s : ℝ) * (n : ℝ)) + 0) := by
        have h1 : Ww * ηs ≤ (2 * (α / γ) * M) * ηs :=
          mul_le_mul_of_nonneg_right hW_ratio (by dsimp only [ηs]; positivity)
        have h2 : 2 * (α / γ) * M * ηs = M * (2 * ((n : ℝ) * τ / L) *
            ((1 / ΓT) ^ (s - s0 - 1) * D0 / ((s : ℝ) * (n : ℝ)))) := by
          have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.2 (by omega : 0 < s)).ne'
          dsimp only [ηs]; rw [← one_div_div γ α, hγα_eq, one_div_div]
          field_simp [hL.ne', hn_pos.ne', hτ.ne', hs_ne]
        have h3 : 2 * ((n : ℝ) * τ / L) ≤ 2 := by
          have : (n : ℝ) * τ / L ≤ 3 / 4 := (div_le_iff₀ hL).2 (by linarith)
          linarith
        have h4 := mul_le_mul_of_nonneg_right h3
          (by positivity : 0 ≤ (1 / ΓT) ^ (s - s0 - 1) * D0 / ((s : ℝ) * (n : ℝ)))
        have h5 := mul_le_mul_of_nonneg_left h4 hM_pos.le
        rw [add_zero]; linarith [show M * (2 * ((1 / ΓT) ^ (s - s0 - 1) * D0 /
          ((s : ℝ) * (n : ℝ)))) = M * (2 * (1 / ΓT) ^ (s - s0 - 1) * D0 /
          ((s : ℝ) * (n : ℝ))) by ring]
      rw [hWw_s, hΓ_s, hM_s] at hwd
      linarith [hwd, hLHS_le, hη_le, norm_sub_rev (arcsRun C D τ sched g x0 xTil0 (s - 1) ωPrev).1
        xStar])
    hs0_m (by
      have h := arcs_theorem2a_fo_lyapunov hC hfs hx0 hxTil0 hxStar hmin hs0_pos le_rfl
      dsimp only at h; dsimp only [D0, sched, s0] at *; linarith)
    hρ_le_Γ (by positivity)
  have hΓ_eq' : scGammaSeqFO (1 / (3 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaFO L τ)))) τ
      (2 ^ (epochThreshold n - 1)) = ΓT := by rw [scGammaSeqFO_apply, hα_var_eq]
  rw [hΓ_eq']
  dsimp only [s0]; simpa [zero_div, mul_zero, add_zero] using htel

/-- Small-sample accelerated first-order strongly convex geometric convergence bound: for
`epochThreshold n < S` and `n < scVarSigmaFO L τ = 3 * L / (4 * τ)`,
`𝔼[f(x̃^S) - f(x*)] ≤ (1 + (1 / 2) * √(n * τ / (3 * L))) ^ (-((S - s0 : ℕ) : ℤ)) *
(5 * D0 * (Real.log S + 2) / n)`. -/
theorem arcs_theorem2c_fo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L τ : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) {x0 xTil0 xStar : E}
    (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) {S : ℕ} (hS0 : epochThreshold n < S)
    (hς : (n : ℝ) < scVarSigmaFO L τ) :
    let D0 := scFOD0 f L x0 xTil0 xStar
    let sched := stronglyConvexFOSchedule n L τ D0
    ∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure sched.T n S ≤
      (1 + (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * τ / (3 * L))) ^ (-((S - epochThreshold n : ℕ) : ℤ)) *
        (5 * D0 * (Real.log S + 2) / (n : ℝ)) := by
  dsimp only
  have hgam := arcs_theorem2c_fo_gamma hC hfs hx0 hxTil0 hxStar hmin hS0 hς
  have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set α : ℝ := Real.sqrt ((n : ℝ) * τ / (3 * L)); set γ : ℝ := 1 / (3 * L * α)
  have hα_pos : 0 < α := Real.sqrt_pos.2 (by positivity)
  have hα_sq : α ^ 2 = (n : ℝ) * τ / (3 * L) := Real.sq_sqrt (by positivity)
  have hτγ_eq : τ * γ = α / (n : ℝ) := by
    dsimp only [γ]
    calc τ * (1 / (3 * L * α)) = ((n : ℝ) * τ / (3 * L)) / ((n : ℝ) * α) := by
          field_simp [hL.ne', hn_pos.ne', hα_pos.ne']
      _ = α ^ 2 / ((n : ℝ) * α) := by rw [← hα_sq]
      _ = α / (n : ℝ) := by field_simp [hn_pos.ne', hα_pos.ne']
  have hα_var_eq : Real.sqrt ((n : ℝ) / (4 * scVarSigmaFO L τ)) = α := by
    rw [scVarSigmaFO_apply]; congr 1; field_simp [hτ.ne', hL.ne']
  have hΓ_le : 1 + (1 / 2 : ℝ) * α ≤
      scGammaSeqFO (1 / (3 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaFO L τ)))) τ
        (2 ^ (epochThreshold n - 1)) := by
    rw [scGammaSeqFO_apply, hα_var_eq]
    have h1 := one_add_mul_le_pow_self (by positivity : 0 ≤ τ * γ) (2 ^ (epochThreshold n - 1))
    have hn2_lt := half_lt_two_pow_epochThreshold_sub_one n
    have h2 : (1 / 2 : ℝ) * α ≤ ((2 ^ (epochThreshold n - 1) : ℕ) : ℝ) * (τ * γ) := by
      rw [hτγ_eq, show (1 / 2 : ℝ) * α = ((n : ℝ) / 2) * (α / (n : ℝ)) by
        field_simp [hn_pos.ne']]
      exact mul_le_mul_of_nonneg_right (by simpa using hn2_lt.le) (by positivity)
    linarith
  have hpow : (1 / scGammaSeqFO (1 / (3 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaFO L τ)))) τ
        (2 ^ (epochThreshold n - 1))) ^ (S - epochThreshold n) ≤
      (1 + (1 / 2 : ℝ) * α) ^ (-((S - epochThreshold n : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 (by rw [scGammaSeqFO_apply]; positivity))
      (inv_anti₀ (by positivity) hΓ_le) _
  have hD0 := scFOD0_nonneg (x0 := x0) hL.le hxTil0 hmin
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg (by
    exact_mod_cast (epochThreshold_pos n).trans hS0.le)
  exact hgam.trans (mul_le_mul_of_nonneg_right hpow (by positivity))

end FirstOrderMain

section ZerothOrderMain

/-- Exact `Γ_{T_{s₀}}`-rate small-sample convergence bound (zeroth-order case): for
`epochThreshold n < S` and `n < scVarSigmaZO L τ = 5 * L / (4 * τ)`,
`𝔼[f(x̃^S) - f(x*)] ≤ (1 / Γ_{T_{s₀}}) ^ (S - s0) * (8 * D0 * (Real.log S + 2) / n) +
5 / 2 * μ^2 * L^2 * d / τ + μ^2 * L * d * (1 + 2 * √(5 * L / (n * τ)))`. -/
theorem arcs_theorem2c_zo_sharp_gamma {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hμ : 0 < μ)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {S : ℕ} (hS0 : epochThreshold n < S) (hς : (n : ℝ) < scVarSigmaZO L τ) :
    ∫ ω, (finiteSumObj f (arcsRun C D τ (stronglyConvexZOSchedule n L τ
          (scZOD0 f L x0 xTil0 xStar)) (arcsZOGrad f μ) x0 xTil0 S ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure (stronglyConvexZOSchedule n L τ (scZOD0 f L x0 xTil0 xStar)).T n S ≤
      (1 / scGammaSeqZO (1 / (5 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaZO L τ)))) τ
            (2 ^ (epochThreshold n - 1))) ^ (S - epochThreshold n) *
          (8 * scZOD0 f L x0 xTil0 xStar * (Real.log S + 2) / (n : ℝ)) +
        5 / 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ +
        μ ^ 2 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ))) := by
  set s0 : ℕ := epochThreshold n; set D0 : ℝ := scZOD0 f L x0 xTil0 xStar
  set sched : ArcsSchedule := stronglyConvexZOSchedule n L τ D0
  have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have hs0_pos : 1 ≤ s0 := epochThreshold_pos n; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hD0 : 0 ≤ D0 := scZOD0_nonneg hL.le hxTil0 hmin
  set T0 : ℕ := 2 ^ (s0 - 1)
  have hT0_pos : 1 ≤ T0 := Nat.one_le_two_pow
  have hT0_le_n : T0 ≤ n := two_pow_epochThreshold_sub_one_le hn
  have hn2_lt : (n : ℝ) / 2 < (T0 : ℝ) := by
    simpa [T0, s0] using half_lt_two_pow_epochThreshold_sub_one n
  set α : ℝ := Real.sqrt ((n : ℝ) * τ / (5 * L)); set γ : ℝ := 1 / (5 * L * α)
  have hα_pos : 0 < α := Real.sqrt_pos.2 (by positivity)
  have hα_sq : α ^ 2 = (n : ℝ) * τ / (5 * L) := Real.sq_sqrt (by positivity)
  have hα_half : α ≤ 1 / 2 := by
    have hq : (n : ℝ) * τ / (5 * L) ≤ 1 / 4 := by
      have hς' : (n : ℝ) < 5 * L / (4 * τ) := by simpa [scVarSigmaZO_apply] using hς
      have h1 : (n : ℝ) * τ < 5 * L / 4 := by
        have := (lt_div_iff₀ (by positivity : 0 < 4 * τ)).1 hς'; linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc α = Real.sqrt ((n : ℝ) * τ / (5 * L)) := rfl
      _ ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hq
      _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hγ_pos : 0 < γ := by positivity
  have hγα_eq : γ / α = 1 / ((n : ℝ) * τ) := by
    dsimp only [γ]
    calc 1 / (5 * L * α) / α = 1 / (5 * L * α ^ 2) := by field_simp [hL.ne', hα_pos.ne']
      _ = 1 / ((n : ℝ) * τ) := by rw [hα_sq]; field_simp [hL.ne', hτ.ne']
  have hτγ_eq : τ * γ = α / (n : ℝ) := by
    dsimp only [γ]
    calc τ * (1 / (5 * L * α)) = ((n : ℝ) * τ / (5 * L)) / ((n : ℝ) * α) := by
          field_simp [hL.ne', hn_pos.ne', hα_pos.ne']
      _ = α ^ 2 / ((n : ℝ) * α) := by rw [← hα_sq]
      _ = α / (n : ℝ) := by field_simp [hn_pos.ne', hα_pos.ne']
  have hα_var_eq : Real.sqrt ((n : ℝ) / (4 * scVarSigmaZO L τ)) = α := by
    rw [scVarSigmaZO_apply]; congr 1; field_simp [hτ.ne', hL.ne']
  set ρ_step : ℝ := τ * γ / 2
  set ΓT : ℝ := (1 + ρ_step) ^ T0
  set Ww : ℝ := ∑ t ∈ Finset.Icc 1 T0, (1 + ρ_step) ^ (t - 1)
  set M : ℝ := (γ / α) * (1 - α - (1 / 2 : ℝ) + (1 / 2 : ℝ) * Ww)
  have hWw_bounds := sum_Icc_one_add_pow_bounds (by positivity : 0 ≤ ρ_step) T0
  have hWw_ge : (T0 : ℝ) ≤ Ww := hWw_bounds.1
  have hM_pos : 0 < M := by
    have h1 : (0 : ℝ) ≤ 1 - α - (1 / 2 : ℝ) := by linarith
    have h2 : (0 : ℝ) < (1 / 2 : ℝ) * Ww := by
      have : (1 : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast hT0_pos
      linarith
    exact mul_pos (div_pos hγ_pos hα_pos) (by linarith)
  have hΓ_gt1 : 1 < ΓT := by
    have h1 := one_add_mul_le_pow_self (by positivity : 0 ≤ ρ_step) T0
    have hT0R : (0 : ℝ) < T0 := Nat.cast_pos.2 hT0_pos
    have : 0 < (T0 : ℝ) * ρ_step := mul_pos hT0R (by dsimp only [ρ_step]; positivity)
    linarith
  have hρ_le_Γ : 1 + (1 / 4 : ℝ) * α ≤ ΓT := by
    have h1 := one_add_mul_le_pow_self (by positivity : 0 ≤ ρ_step) T0
    have h2 : (1 / 4 : ℝ) * α ≤ (T0 : ℝ) * ρ_step := by
      dsimp only [ρ_step]; rw [hτγ_eq]
      have hid : (1 / 4 : ℝ) * α = ((n : ℝ) / 2) * (α / (n : ℝ) / 2) := by
        field_simp [hn_pos.ne']; ring
      rw [hid]; exact mul_le_mul_of_nonneg_right hn2_lt.le (by positivity)
    linarith
  have hW_ratio : Ww ≤ 2 * (α / γ) * M := by
    have h1 : (1 / 2 : ℝ) * Ww ≤ 1 - α - (1 / 2 : ℝ) + (1 / 2 : ℝ) * Ww := by linarith
    have h2 : (γ / α) * ((1 / 2 : ℝ) * Ww) ≤ M := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc Ww = 2 * (α / γ) * ((γ / α) * ((1 / 2 : ℝ) * Ww)) := by
          field_simp [hα_pos.ne', hγ_pos.ne']
      _ ≤ 2 * (α / γ) * M := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hnτ_lt : (n : ℝ) * τ < 5 * L / 4 := by
    have hς' : (n : ℝ) < 5 * L / (4 * τ) := by simpa [scVarSigmaZO_apply] using hς
    have := (lt_div_iff₀ (by positivity : 0 < 4 * τ)).1 hς'; linarith
  have hs0_m : 1 / (2 * M) ≤ 2 * (5 * L / (8 * (scArcsT n s0 : ℝ))) := by
    have hTs0 : (scArcsT n s0 : ℝ) = T0 := by rw [scArcsT_of_le le_rfl]
    have hM_ge : (T0 : ℝ) / (2 * (n : ℝ) * τ) ≤ M := by
      have h1 : (1 / 2 : ℝ) * (T0 : ℝ) ≤ 1 - α - (1 / 2 : ℝ) + (1 / 2 : ℝ) * Ww := by linarith
      exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ γ / α)).trans_eq' (by
        rw [hγα_eq]; field_simp [hn_pos.ne', hτ.ne'])
    have hT0R : (0 : ℝ) < T0 := Nat.cast_pos.2 hT0_pos
    have hinv := one_div_le_one_div_of_le (by positivity : 0 < (T0 : ℝ) / ((n : ℝ) * τ))
      ((mul_le_mul_of_nonneg_left hM_ge zero_le_two).trans_eq' (by ring))
    rw [one_div_div] at hinv; rw [hTs0]
    calc 1 / (2 * M) ≤ (n : ℝ) * τ / (T0 : ℝ) := hinv
      _ ≤ (5 * L / 4) / (T0 : ℝ) := div_le_div_of_nonneg_right hnτ_lt.le hT0R.le
      _ = 2 * (5 * L / (8 * (T0 : ℝ))) := by ring
  set Ezo_in : ℝ := α * μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * τ) + μ ^ 2 * L * (d : ℝ) / 2
  set E_init : ℝ := μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) + μ ^ 2 * L * (d : ℝ) / 2
  have hvalid := fun r ↦ stronglyConvexZOSchedule_valid hn hL hτ hD0 r
  have htel := sc_small_n_lyapunov_bound (τ := τ) hC sched hn hS0 (k := 5) (ρ := (1 / 4 : ℝ) * α)
    (M := M) (ΓT := ΓT) (E_init := E_init) (Ezo_in := Ezo_in) (c_eta := 3) (c_out := 8)
    (by norm_num) hΓ_gt1 hM_pos hD0 (by dsimp only [Ezo_in]; positivity) (by norm_num)
    (by norm_num) (arcsZOGrad f μ) f hx0 hxTil0 hmin
    (fun r ↦ ⟨(hvalid r).2.1.le, (hvalid r).2.2.2.2.1, (hvalid r).2.2.2.2.2.2.1,
      fun t ↦ ((hvalid r).2.2.2.2.2.2.2.2.2.1 t).le, (hvalid r).2.2.2.2.2.2.2.2.2.2⟩)
    (fun s hs_gt _ ωPrev ↦ by
      have hs0_s : epochThreshold n < s := hs_gt
      have hTs : sched.T s = T0 := by rw [stronglyConvexZOSchedule_T, scArcsT_of_gt hs0_s]
      have hα_var' : scArcsAlpha n (scVarSigmaZO L τ) s = α := by
        rw [scArcsAlpha_of_gt_lt hs0_s (by rw [scVarSigmaZO_apply]; positivity) hς, hα_var_eq]
      have hα_s : sched.α s = α := by rw [stronglyConvexZOSchedule_α, hα_var']
      have hγ_s : sched.γ s = γ := by rw [stronglyConvexZOSchedule_γ, hα_var']
      have hp_s : sched.p s = 1 / 2 := stronglyConvexZOSchedule_p n L τ D0 s
      set ηs : ℝ := (1 / ΓT) ^ (s - s0 - 1) * D0 / ((s : ℝ) * (n : ℝ) * L)
      have hη_nn : 0 ≤ ηs := by dsimp only [ηs]; positivity
      have hη : ∀ t ∈ Finset.Icc 1 (sched.T s), sched.η s t = ηs := fun t _ ↦ by
        rw [stronglyConvexZOSchedule_η, scEta_of_gt_lt hs0_s hς]
        have hΓ_eq : scGammaSeqZO (1 / (5 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaZO L τ)))) τ
            (2 ^ (epochThreshold n - 1)) = ΓT := by
          rw [scGammaSeqZO_apply, hα_var_eq]
        rw [hΓ_eq]
      have hTs' : scArcsT n s = T0 := scArcsT_of_gt hs0_s
      have hθ_def : ∀ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t =
          if t < sched.T s then (1 + ρ_step) ^ (t - 1) - (1 - sched.α s - sched.p s) *
            (1 + ρ_step) ^ t else (1 + ρ_step) ^ (t - 1) := fun t _ ↦ by
        rw [stronglyConvexZOSchedule_θ, hTs, hα_s, hp_s, hTs', hα_var', scTheta_def]
        simp only [scGammaSeqZO_apply, ρ_step]; rfl
      have hmem := scZOSchedule_arcsRun_mem hC hn hL hτ hD0 (arcsZOGrad f μ) hx0 hxTil0 (s - 1)
        ωPrev
      set step_err : ℝ := ηs + (γ * μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) +
        (γ / α) * (μ ^ 2 * L * (d : ℝ) / 4))
      have hpw_fn : ∀ {xPrev xBarPrev : EuclideanSpace ℝ (Fin d)}, xPrev ∈ C → xBarPrev ∈ C →
          (γ / α) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (finiteSumObj f (arcsInnerStep C D τ (sched.γ s)
            (sched.α s) (sched.p s) ηs (arcsZOGrad f μ)
              (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 (s - 1) ωPrev).2 i xPrev
              xBarPrev).2 - finiteSumObj f xStar)) +
            (1 + ρ_step) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖xStar - (arcsInnerStep C D τ (sched.γ s)
              (sched.α s) (sched.p s) ηs (arcsZOGrad f μ)
              (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 (s - 1) ωPrev).2 i xPrev
              xBarPrev).1‖ ^ 2) ≤
            (γ / α) * (1 - sched.α s - sched.p s) * (finiteSumObj f xBarPrev -
              finiteSumObj f xStar) +
            (γ / α) * sched.p s * (finiteSumObj f
              (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 (s - 1) ωPrev).2 -
              finiteSumObj f xStar) + 1 / 2 * ‖xStar - xPrev‖ ^ 2 + step_err := by
        intro xPrev xBarPrev hxP _
        have hl9 := arcs_lemma9_zo_sharp hC hfs (hvalid s).2.1 (by linarith [(hvalid s).2.2.1])
          (hvalid s).2.2.2.1 hη_nn hμ (by norm_num : (0 : ℝ) < 1 / 2)
          (hvalid s).2.2.2.2.2.1 (hvalid s).2.2.2.2.2.2.1 (hvalid s).2.2.2.2.2.2.2.1.le
          xBarPrev (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 (s - 1) ωPrev).2 hxP hxStar
        rw [hγ_s, hα_s] at hl9
        have hden_ge : (4 / 5 : ℝ) ≤ 1 + τ * γ - L * α * γ := by
          have hLαγ : L * α * γ = 1 / 5 := by dsimp only [γ]; field_simp [hL.ne', hα_pos.ne']
          have hτγ_nn : 0 ≤ τ * γ := by positivity
          linarith
        have herr2 : γ ^ 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / (1 + τ * γ - L * α * γ) ≤
            (γ / α) * (μ ^ 2 * L * (d : ℝ) / 4) :=
          (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 4 / 5)
            hden_ge).trans_eq (by
              dsimp only [γ]; field_simp [hL.ne', hα_pos.ne'])
        have herr1 : γ * μ ^ 2 * L ^ 2 * (d : ℝ) / (8 * (1 / 2 : ℝ) * τ) =
            γ * μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) := by ring
        have hrho_eq : (1 + (1 - (1 / 2 : ℝ)) * τ * γ) / 2 = (1 + ρ_step) / 2 := by
          dsimp only [ρ_step]; ring
        rw [hrho_eq, herr1] at hl9
        have hl9' : (γ / α) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (finiteSumObj f (arcsInnerStep C D τ γ α
              (sched.p s) ηs (arcsZOGrad f μ)
                (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 (s - 1) ωPrev).2 i xPrev
                xBarPrev).2 - finiteSumObj f xStar)) +
              (1 + ρ_step) / 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖xStar - (arcsInnerStep C D τ γ α
                (sched.p s) ηs (arcsZOGrad f μ)
                (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 (s - 1) ωPrev).2 i xPrev
                xBarPrev).1‖ ^ 2) ≤
            γ * (1 - α - sched.p s) / α * (finiteSumObj f xBarPrev - finiteSumObj f xStar) +
            γ * sched.p s / α * (finiteSumObj f
              (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 (s - 1) ωPrev).2 -
              finiteSumObj f xStar) + 1 / 2 * ‖xStar - xPrev‖ ^ 2 + step_err := by
          dsimp only [step_err]; linarith
        refine (le_of_eq (by rw [hγ_s, hα_s])).trans (hl9'.trans (le_of_eq ?_))
        rw [hα_s]; ring
      have hwd := arcs_epoch_theta_weighted_descent hC hn hfs.convex_comp sched s (hvalid s).1
        (hvalid s).2.1.le (by rw [hp_s]; norm_num) (hvalid s).2.2.2.2.2.2.1
        (fun t _ ↦ ((hvalid s).2.2.2.2.2.2.2.2.2.1 t).le) (hvalid s).2.2.2.2.2.2.2.2.2.2
        hη (arcsZOGrad f μ) hmem.1 hmem.2 (ρ := ρ_step) (A := γ / α) (err := step_err)
        (by dsimp only [ρ_step]; positivity) (by positivity) hθ_def hpw_fn
      dsimp only at hwd
      have hαρ : ρ_step * (T0 : ℝ) ≤ α := by
        dsimp only [ρ_step]; rw [hτγ_eq]
        have h1 : α / (n : ℝ) / 2 * (T0 : ℝ) ≤ α / (n : ℝ) * (T0 : ℝ) :=
          mul_le_mul_of_nonneg_right (half_le_self (by positivity)) (by positivity)
        have h2 : α / (n : ℝ) * (T0 : ℝ) ≤ α :=
          calc α / (n : ℝ) * (T0 : ℝ) = α * ((T0 : ℝ) / (n : ℝ)) := by ring
            _ ≤ α * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one hn_pos).2 (Nat.cast_le.2 hT0_le_n)) hα_pos.le
            _ = α := mul_one α
        linarith
      have hαρ1 : ρ_step * ((T0 - 1 : ℕ) : ℝ) ≤ 1 := by
        have hsub : ((T0 - 1 : ℕ) : ℝ) ≤ (T0 : ℝ) := by exact_mod_cast Nat.sub_le T0 1
        exact (mul_le_mul_of_nonneg_left hsub (by dsimp only [ρ_step]; positivity)).trans
          (hαρ.trans (by linarith))
      have hΘ_ge := sum_scTheta_ge_mul_gamma (α := α) (p := 1 / 2) (ρ := ρ_step) hT0_pos rfl
        (by dsimp only [ρ_step]; positivity) hαρ hαρ1
      dsimp only at hΘ_ge
      have hWθ_ge : ΓT * M ≤ (γ / α) * ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t := by
        have heq : ∑ t ∈ Finset.Icc 1 (sched.T s), sched.θ s t =
            ∑ t ∈ Finset.Icc 1 T0,
              if t < T0 then (1 + ρ_step) ^ (t - 1) - (1 - α - 1 / 2) * (1 + ρ_step) ^ t
              else (1 + ρ_step) ^ (t - 1) := by
          rw [hTs]; exact Finset.sum_congr rfl fun t ht ↦ by
            rw [hθ_def t (hTs.symm ▸ ht), hα_s, hp_s, hTs]
        rw [heq]; exact (mul_le_mul_of_nonneg_left hΘ_ge (by positivity : 0 ≤ γ / α)).trans_eq'
          (by dsimp only [M]; ring)
      have havg_nn : 0 ≤ ((n ^ sched.T s : ℕ) : ℝ)⁻¹ * ∑ σ : Fin (sched.T s) → Fin n,
          (finiteSumObj f (arcsEpoch C D τ sched s (arcsZOGrad f μ) (arcsRun C D τ sched
            (arcsZOGrad f μ) x0 xTil0 (s - 1) ωPrev).1 (arcsRun C D τ sched (arcsZOGrad f μ) x0
            xTil0 (s - 1) ωPrev).2 σ).2 - finiteSumObj f xStar) :=
        mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun σ _ ↦ sub_nonneg.2
          (hmin (arcsEpoch_mem hC τ sched s (hvalid s).2.1.le (by rw [hp_s]; norm_num)
            (hvalid s).2.2.2.2.2.2.1 (fun t _ ↦ ((hvalid s).2.2.2.2.2.2.2.2.2.1 t).le)
            (hvalid s).2.2.2.2.2.2.2.2.2.2 (arcsZOGrad f μ) hmem.1 hmem.2 σ).2))
      have hLHS_le := mul_le_mul_of_nonneg_right hWθ_ge havg_nn
      have hWw_s : ∑ t ∈ Finset.Icc 1 (sched.T s), (1 + ρ_step) ^ (t - 1) = Ww := by rw [hTs]
      have hΓ_s : (1 + ρ_step) ^ sched.T s = ΓT := by rw [hTs]
      have hM_s : (γ / α) * (1 - sched.α s - sched.p s + sched.p s * Ww) = M := by
        rw [hα_s, hp_s]
      have hη_le : Ww * step_err ≤
          M * (3 * (1 / ΓT) ^ (s - s0 - 1) * D0 / ((s : ℝ) * (n : ℝ)) + Ezo_in) := by
        have h1 : Ww * step_err ≤ (2 * (α / γ) * M) * step_err :=
          mul_le_mul_of_nonneg_right hW_ratio (by dsimp only [step_err, ηs]; positivity)
        have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.2 (by omega : 0 < s)).ne'
        have h2 : 2 * (α / γ) * M * ηs ≤
            M * (3 * (1 / ΓT) ^ (s - s0 - 1) * D0 / ((s : ℝ) * (n : ℝ))) := by
          have heq : 2 * (α / γ) * M * ηs = M * (2 * ((n : ℝ) * τ / L) *
              ((1 / ΓT) ^ (s - s0 - 1) * D0 / ((s : ℝ) * (n : ℝ)))) := by
            dsimp only [ηs]; rw [← one_div_div γ α, hγα_eq, one_div_div]
            field_simp [hL.ne', hn_pos.ne', hτ.ne', hs_ne]
          have h3 : 2 * ((n : ℝ) * τ / L) ≤ 3 := by
            have : (n : ℝ) * τ / L ≤ 5 / 4 := (div_le_iff₀ hL).2 (by linarith)
            linarith
          have h4 := mul_le_mul_of_nonneg_right h3
            (by positivity : 0 ≤ (1 / ΓT) ^ (s - s0 - 1) * D0 / ((s : ℝ) * (n : ℝ)))
          have h5 := mul_le_mul_of_nonneg_left h4 hM_pos.le
          rw [heq]; linarith [show M * (3 * ((1 / ΓT) ^ (s - s0 - 1) * D0 /
            ((s : ℝ) * (n : ℝ)))) = M * (3 * (1 / ΓT) ^ (s - s0 - 1) * D0 /
            ((s : ℝ) * (n : ℝ))) by ring]
        have h3 : 2 * (α / γ) * M * (γ * μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) +
            (γ / α) * (μ ^ 2 * L * (d : ℝ) / 4)) = M * Ezo_in := by
          dsimp only [Ezo_in]; field_simp [hα_pos.ne', hγ_pos.ne', hτ.ne']; ring
        have hsplit : 2 * (α / γ) * M * step_err = 2 * (α / γ) * M * ηs +
            2 * (α / γ) * M * (γ * μ ^ 2 * L ^ 2 * (d : ℝ) / (4 * τ) +
              (γ / α) * (μ ^ 2 * L * (d : ℝ) / 4)) := by dsimp only [step_err]; ring
        linarith
      rw [hWw_s, hΓ_s, hM_s] at hwd
      linarith [hwd, hLHS_le, hη_le, norm_sub_rev (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0
        (s - 1) ωPrev).1 xStar])
    hs0_m (by
      have h := arcs_theorem2a_zo_lyapunov_sharp hC hfs hμ hx0 hxTil0 hxStar hmin hs0_pos le_rfl
      dsimp only at h; dsimp only [D0, sched, s0, E_init] at *; linarith)
    hρ_le_Γ (by positivity)
  have hEzo_div : Ezo_in / ((1 / 4 : ℝ) * α) =
      2 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ)) *
        μ ^ 2 * L * (d : ℝ) := by
    have hinv_α : (α)⁻¹ = Real.sqrt (5 * L / ((n : ℝ) * τ)) := by
      dsimp only [α]
      rw [← Real.sqrt_inv, inv_div]
    calc (α * μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * τ) + μ ^ 2 * L * (d : ℝ) / 2) / ((1 / 4 : ℝ) * α)
        = 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ + 2 * (α)⁻¹ * μ ^ 2 * L * (d : ℝ) := by
            field_simp [hα_pos.ne', hτ.ne']; ring
      _ = 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ)) *
            μ ^ 2 * L * (d : ℝ) := by rw [hinv_α]
  have hpow_le1 : (1 / ΓT) ^ (S - s0) ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (zero_lt_one.trans hΓ_gt1)).2 hΓ_gt1.le)
  have hEinit_bd : (1 / ΓT) ^ (S - s0) * (2 * E_init) ≤
      μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * τ) + μ ^ 2 * L * (d : ℝ) :=
    (mul_le_of_le_one_left (by dsimp only [E_init]; positivity) hpow_le1).trans_eq (by
      dsimp only [E_init]; field_simp [hτ.ne']; ring)
  have hΓ_eq' : scGammaSeqZO (1 / (5 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaZO L τ)))) τ
      (2 ^ (epochThreshold n - 1)) = ΓT := by rw [scGammaSeqZO_apply, hα_var_eq]
  rw [hΓ_eq']
  dsimp only [Ezo_in] at htel hEzo_div
  linarith [htel, hEzo_div, hEinit_bd,
    show 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ + μ ^ 2 * L ^ 2 * (d : ℝ) / (2 * τ) =
      5 / 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ by field_simp [hτ.ne']; ring,
    show μ ^ 2 * L * (d : ℝ) + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ)) * μ ^ 2 * L * (d : ℝ) =
      μ ^ 2 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ))) by ring]

/-- Sharp small-sample accelerated geometric convergence bound (zeroth-order case): for
`epochThreshold n < S` and `n < scVarSigmaZO L τ = 5 * L / (4 * τ)`,
`𝔼[f(x̃^S) - f(x*)] ≤ (1 + (1 / 4) * √(n * τ / (5 * L))) ^ (-((S - s0 : ℕ) : ℤ)) *
(8 * D0 * (Real.log S + 2) / n) + 5 / 2 * μ^2 * L^2 * d / τ +
μ^2 * L * d * (1 + 2 * √(5 * L / (n * τ)))`. -/
theorem arcs_theorem2c_zo_sharp {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hμ : 0 < μ)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {S : ℕ} (hS0 : epochThreshold n < S) (hς : (n : ℝ) < scVarSigmaZO L τ) :
    let D0 := scZOD0 f L x0 xTil0 xStar
    let sched := stronglyConvexZOSchedule n L τ D0
    ∫ ω, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ω).2 -
          finiteSumObj f xStar) ∂arcsMeasure sched.T n S ≤
      (1 + (1 / 4 : ℝ) * Real.sqrt ((n : ℝ) * τ / (5 * L))) ^ (-((S - epochThreshold n : ℕ) : ℤ)) *
          (8 * D0 * (Real.log S + 2) / (n : ℝ)) +
        5 / 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ +
        μ ^ 2 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ))) := by
  dsimp only
  have hgam := arcs_theorem2c_zo_sharp_gamma hC hfs hμ hx0 hxTil0 hxStar hmin hS0 hς
  have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set α : ℝ := Real.sqrt ((n : ℝ) * τ / (5 * L)); set γ : ℝ := 1 / (5 * L * α)
  have hα_pos : 0 < α := Real.sqrt_pos.2 (by positivity)
  have hα_sq : α ^ 2 = (n : ℝ) * τ / (5 * L) := Real.sq_sqrt (by positivity)
  have hτγ_eq : τ * γ = α / (n : ℝ) := by
    dsimp only [γ]
    calc τ * (1 / (5 * L * α)) = ((n : ℝ) * τ / (5 * L)) / ((n : ℝ) * α) := by
          field_simp [hL.ne', hn_pos.ne', hα_pos.ne']
      _ = α ^ 2 / ((n : ℝ) * α) := by rw [← hα_sq]
      _ = α / (n : ℝ) := by field_simp [hn_pos.ne', hα_pos.ne']
  have hα_var_eq : Real.sqrt ((n : ℝ) / (4 * scVarSigmaZO L τ)) = α := by
    rw [scVarSigmaZO_apply]; congr 1; field_simp [hτ.ne', hL.ne']
  have hΓ_le : 1 + (1 / 4 : ℝ) * α ≤
      scGammaSeqZO (1 / (5 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaZO L τ)))) τ
        (2 ^ (epochThreshold n - 1)) := by
    rw [scGammaSeqZO_apply, hα_var_eq]
    have h1 := one_add_mul_le_pow_self (by positivity : 0 ≤ τ * γ / 2)
      (2 ^ (epochThreshold n - 1))
    have hn2_lt := half_lt_two_pow_epochThreshold_sub_one n
    have h2 : (1 / 4 : ℝ) * α ≤ ((2 ^ (epochThreshold n - 1) : ℕ) : ℝ) * (τ * γ / 2) := by
      rw [hτγ_eq, show (1 / 4 : ℝ) * α = ((n : ℝ) / 2) * (α / (n : ℝ) / 2) by
        field_simp [hn_pos.ne']; ring]
      exact mul_le_mul_of_nonneg_right (by simpa using hn2_lt.le) (by positivity)
    linarith
  have hpow : (1 / scGammaSeqZO (1 / (5 * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaZO L τ)))) τ
        (2 ^ (epochThreshold n - 1))) ^ (S - epochThreshold n) ≤
      (1 + (1 / 4 : ℝ) * α) ^ (-((S - epochThreshold n : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 (by rw [scGammaSeqZO_apply]; positivity))
      (inv_anti₀ (by positivity) hΓ_le) _
  have hD0 := scZOD0_nonneg (x0 := x0) hL.le hxTil0 hmin
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg (by
    exact_mod_cast (epochThreshold_pos n).trans hS0.le)
  have hmul := mul_le_mul_of_nonneg_right hpow (by positivity :
    0 ≤ 8 * scZOD0 f L x0 xTil0 xStar * (Real.log S + 2) / (n : ℝ))
  linarith

/-- Small-sample accelerated geometric zeroth-order convergence bound: for `epochThreshold n < S`
and `n < scVarSigmaZO L τ = 5 * L / (4 * τ)`,
`𝔼[f(x̃^S) - f(x*)] ≤ (1 + (1 / 4) * √(n * τ / (5 * L))) ^ (-((S - s0 : ℕ) : ℤ)) *
(8 * D0 * (Real.log S + 2) / n) + (μ^2 * L^2 * d / τ + 6 * μ^2 * L * d) *
(1 + 8 * √(5 * L / (n * τ)))`. -/
theorem arcs_theorem2c_zo {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hμ : 0 < μ)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {S : ℕ} (hS0 : epochThreshold n < S) (hς : (n : ℝ) < scVarSigmaZO L τ) :
    let D0 := scZOD0 f L x0 xTil0 xStar
    let sched := stronglyConvexZOSchedule n L τ D0
    ∫ ω, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ω).2 -
          finiteSumObj f xStar) ∂arcsMeasure sched.T n S ≤
      (1 + (1 / 4 : ℝ) * Real.sqrt ((n : ℝ) * τ / (5 * L))) ^ (-((S - epochThreshold n : ℕ) : ℤ)) *
          (8 * D0 * (Real.log S + 2) / (n : ℝ)) +
        (μ ^ 2 * L ^ 2 * (d : ℝ) / τ + 6 * μ ^ 2 * L * (d : ℝ)) *
          (1 + 8 * Real.sqrt (5 * L / ((n : ℝ) * τ))) := by
  have hs := arcs_theorem2c_zo_sharp hC hfs hμ hx0 hxTil0 hxStar hmin hS0 hς
  dsimp only at hs ⊢; have hL := hfs.L_pos; have hτ := hfs.τ_pos; have hn := hfs.n_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsqrt_gt' : 2 ≤ Real.sqrt (5 * L / ((n : ℝ) * τ)) := by
    have hς' : (n : ℝ) * τ < 5 * L / 4 := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * τ)).1 (by simpa [scVarSigmaZO_apply] using hς)
      linarith
    have hgt4 : 4 ≤ 5 * L / ((n : ℝ) * τ) := (le_div_iff₀ (by positivity)).2 (by linarith)
    calc (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (5 * L / ((n : ℝ) * τ)) := Real.sqrt_le_sqrt hgt4
  have h1 : 5 / 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ ≤
      (μ ^ 2 * L ^ 2 * (d : ℝ) / τ) * (1 + 8 * Real.sqrt (5 * L / ((n : ℝ) * τ))) := by
    have hle : (5 / 2 : ℝ) ≤ 1 + 8 * Real.sqrt (5 * L / ((n : ℝ) * τ)) := by linarith
    exact (mul_le_mul_of_nonneg_left hle
      (by positivity : 0 ≤ μ ^ 2 * L ^ 2 * (d : ℝ) / τ)).trans_eq' (by ring)
  have h2 : μ ^ 2 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ))) ≤
      6 * μ ^ 2 * L * (d : ℝ) * (1 + 8 * Real.sqrt (5 * L / ((n : ℝ) * τ))) := by
    have hle : 1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ)) ≤
        6 * (1 + 8 * Real.sqrt (5 * L / ((n : ℝ) * τ))) := by
      linarith [Real.sqrt_nonneg (5 * L / ((n : ℝ) * τ))]
    exact (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ μ ^ 2 * L * (d : ℝ))).trans_eq
      (by ring)
  linarith [show (μ ^ 2 * L ^ 2 * (d : ℝ) / τ + 6 * μ ^ 2 * L * (d : ℝ)) *
      (1 + 8 * Real.sqrt (5 * L / ((n : ℝ) * τ))) =
    (μ ^ 2 * L ^ 2 * (d : ℝ) / τ) * (1 + 8 * Real.sqrt (5 * L / ((n : ℝ) * τ))) +
      6 * μ ^ 2 * L * (d : ℝ) * (1 + 8 * Real.sqrt (5 * L / ((n : ℝ) * τ))) by ring]

/-- Small-sample zeroth-order convergence bound (quadratic-in-`d` error form): for
`epochThreshold n < S` and `n < scVarSigmaZO L τ`,
`𝔼[f(x̃^S) - f(x*)] ≤ (1 + (1 / 4) * √(n * τ / (5 * L))) ^ (-((S - s0 : ℕ) : ℤ)) *
(8 * D0 * (Real.log S + 2) / n) + 5 * μ^2 * L^2 * d * (d + 4) / τ +
4 * μ^2 * L * d * (1 + 2 * √(5 * L / (n * τ)))`. -/
theorem arcs_theorem2c_zo_thm2 {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hμ : 0 < μ)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar)
    {S : ℕ} (hS0 : epochThreshold n < S) (hς : (n : ℝ) < scVarSigmaZO L τ) :
    ∫ ω, (finiteSumObj f (arcsRun C D τ (stronglyConvexZOSchedule n L τ
          (scZOD0 f L x0 xTil0 xStar)) (arcsZOGrad f μ) x0 xTil0 S ω).2 - finiteSumObj f xStar)
        ∂arcsMeasure (stronglyConvexZOSchedule n L τ (scZOD0 f L x0 xTil0 xStar)).T n S ≤
      (1 + (1 / 4 : ℝ) * Real.sqrt ((n : ℝ) * τ / (5 * L))) ^ (-((S - epochThreshold n : ℕ) : ℤ)) *
          (8 * scZOD0 f L x0 xTil0 xStar * (Real.log S + 2) / (n : ℝ)) +
        5 * μ ^ 2 * L ^ 2 * (d : ℝ) * ((d : ℝ) + 4) / τ +
        4 * μ ^ 2 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ))) := by
  have hs := arcs_theorem2c_zo_sharp hC hfs hμ hx0 hxTil0 hxStar hmin hS0 hς
  dsimp only at hs; have hL := hfs.L_pos; have hτ := hfs.τ_pos
  have h1 : 5 / 2 * μ ^ 2 * L ^ 2 * (d : ℝ) / τ ≤
      5 * μ ^ 2 * L ^ 2 * (d : ℝ) * ((d : ℝ) + 4) / τ := by
    rw [div_le_div_iff₀ hτ hτ]
    have hd_ge : (1 / 2 : ℝ) ≤ (d : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hm := mul_le_mul_of_nonneg_left hd_ge (by positivity : 0 ≤ 5 * μ ^ 2 * L ^ 2 * (d : ℝ) * τ)
    linarith
  have h2 : μ ^ 2 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ))) ≤
      4 * μ ^ 2 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ))) := by
    have hnn : 0 ≤ μ ^ 2 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ))) := by
      positivity
    linarith
  linarith

end ZerothOrderMain

section UnifiedTheorem2

/-- Unified three-regime strongly convex first-order convergence theorem: bounds
`𝔼[f(x̃^S) - f(x*)]` for all `1 ≤ S` across the warm-up regime (`S ≤ s0`), large-sample regime
(`s0 < S` and `ς ≤ n`), and small-sample accelerated regime (`s0 < S` and `n < ς`). -/
theorem arcs_theorem2_fo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {D : ℝ} (hC : HasBoundedDiam C D) {n : ℕ} {L τ : ℝ} {f : Fin n → E → ℝ}
    {g : Fin n → E → E} (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) {x0 xTil0 xStar : E}
    (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C) (hxStar : xStar ∈ C)
    (hmin : IsMinOn (finiteSumObj f) C xStar) (S : ℕ) (hS : 1 ≤ S) :
    let D0 := scFOD0 f L x0 xTil0 xStar
    let sched := stronglyConvexFOSchedule n L τ D0
    let s0 := epochThreshold n
    let ς := scVarSigmaFO L τ
    (S ≤ s0 →
      ∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
          ∂arcsMeasure sched.T n S ≤
        3 * D0 * (Real.log S + 2) / (2 : ℝ) ^ (S + 1)) ∧
    (s0 < S → ς ≤ (n : ℝ) →
      ∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
          ∂arcsMeasure sched.T n S ≤
        (4 / 5 : ℝ) ^ (S - s0) * (5 * D0 * (Real.log S + 2) / (n : ℝ))) ∧
    (s0 < S → (n : ℝ) < ς →
      ∫ ω, (finiteSumObj f (arcsRun C D τ sched g x0 xTil0 S ω).2 - finiteSumObj f xStar)
          ∂arcsMeasure sched.T n S ≤
        (1 + (1 / 2 : ℝ) * Real.sqrt ((n : ℝ) * τ / (3 * L))) ^ (-((S - s0 : ℕ) : ℤ)) *
          (5 * D0 * (Real.log S + 2) / (n : ℝ))) :=
  ⟨fun hle ↦ arcs_theorem2a_fo hC hfs hx0 hxTil0 hxStar hmin hS hle,
   fun hgt hς ↦ arcs_theorem2b_fo hC hfs hx0 hxTil0 hxStar hmin hgt hς,
   fun hgt hς ↦ arcs_theorem2c_fo hC hfs hx0 hxTil0 hxStar hmin hgt hς⟩

/-- Unified three-regime strongly convex zeroth-order convergence theorem (under step size
`γ_s = 1 / (5 * L * α_s)`): bounds `𝔼[f(x̃^S) - f(x*)]` for all `1 ≤ S` across the warm-up,
large-sample, and small-sample regimes. -/
theorem arcs_theorem2_zo {n d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {L τ μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hfs : IsStronglyConvexSmoothFiniteSum L τ f g) (hμ : 0 < μ)
    {x0 xTil0 xStar : EuclideanSpace ℝ (Fin d)} (hx0 : x0 ∈ C) (hxTil0 : xTil0 ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn (finiteSumObj f) C xStar) (S : ℕ) (hS : 1 ≤ S) :
    let D0 := scZOD0 f L x0 xTil0 xStar
    let sched := stronglyConvexZOSchedule n L τ D0
    let s0 := epochThreshold n
    let ς := scVarSigmaZO L τ
    (S ≤ s0 →
      ∫ ω, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ω).2 -
            finiteSumObj f xStar) ∂arcsMeasure sched.T n S ≤
        5 * D0 * (Real.log S + 2) / (2 : ℝ) ^ (S + 1) +
          μ ^ 2 * L ^ 2 * (d : ℝ) * ((d : ℝ) + 4) / (4 * τ) + 2 * μ ^ 2 * L * (d : ℝ)) ∧
    (s0 < S → ς ≤ (n : ℝ) →
      ∫ ω, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ω).2 -
            finiteSumObj f xStar) ∂arcsMeasure sched.T n S ≤
        (4 / 5 : ℝ) ^ (S - s0) * (8 * D0 * (Real.log S + 2) / (n : ℝ)) +
          5 * μ ^ 2 * L ^ 2 * (d : ℝ) * ((d : ℝ) + 4) / τ + 12 * μ ^ 2 * L * (d : ℝ)) ∧
    (s0 < S → (n : ℝ) < ς →
      ∫ ω, (finiteSumObj f (arcsRun C D τ sched (arcsZOGrad f μ) x0 xTil0 S ω).2 -
            finiteSumObj f xStar) ∂arcsMeasure sched.T n S ≤
        (1 + (1 / 4 : ℝ) * Real.sqrt ((n : ℝ) * τ / (5 * L))) ^ (-((S - s0 : ℕ) : ℤ)) *
            (8 * D0 * (Real.log S + 2) / (n : ℝ)) +
          5 * μ ^ 2 * L ^ 2 * (d : ℝ) * ((d : ℝ) + 4) / τ +
          4 * μ ^ 2 * L * (d : ℝ) * (1 + 2 * Real.sqrt (5 * L / ((n : ℝ) * τ)))) :=
  ⟨fun hle ↦ arcs_theorem2a_zo_thm2 hC hfs hμ hx0 hxTil0 hxStar hmin hS hle,
   fun hgt hς ↦ arcs_theorem2b_zo_thm2 hC hfs hμ hx0 hxTil0 hxStar hmin hgt hς,
   fun hgt hς ↦ arcs_theorem2c_zo_thm2 hC hfs hμ hx0 hxTil0 hxStar hmin hgt hς⟩

end UnifiedTheorem2

end Papers.arxiv_2109_08858

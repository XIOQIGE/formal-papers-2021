module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hao Wu, "A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm",
arXiv:2104.00539 (2021-04-01), https://arxiv.org/abs/2104.00539.
Original paper Copyright (c) 2021 Hao Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2104_00539.FeedForwardBackprop
public import Papers.arxiv_2104_00539.AugmentationBounds

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Polynomial Error-Gradient Bounds and Adequate Augmentations for Feed-Forward Networks

Formalization of the repaired polynomial weight-gradient bound for squared Euclidean error
(``, ``) and adequacy of the three sample
radial augmentation families (``) on `l`-hidden-layer feed-forward neural
networks (`FeedForwardNetwork`) from Section 2.2 of Hao Wu, *A Stochastic Gradient Descent Theorem
and the Back-Propagation Algorithm* (`main.tex`, lines 395–494,
`arXiv:2104.00539v1`), under standard Lean axioms.

## Main declarations

- `FeedForwardNetwork.exists_layerSensitivity_and_backpropGrad_squaredError_bound`:
  layerwise inductive bounds on `‖∂E/∂z^i‖` and `‖∂E/∂Λ^i‖` for `squaredError` under
  `IsTwoSidedC1Bounded` (``).
- `Papers.arxiv_2104_00539.FeedForwardNetwork.exists_grad_squaredError_bound`:
  repaired `` proving
  `‖∇_Λ squaredError (net.eval x Λ) (g x)‖ ≤ Θ * (‖Λ‖ ^ (l + 1) + 1)` on `‖x‖ ≤ ρ` for all `l : ℕ`
  and all layer widths `w : Fin (l + 2) → ℕ`.
- `Papers.arxiv_2104_00539.FeedForwardNetwork.isAdequateAugmentation_radialPowerAug`,
  `Papers.arxiv_2104_00539.FeedForwardNetwork.isAdequateAugmentation_hingePowerAug`,
  `Papers.arxiv_2104_00539.FeedForwardNetwork.isAdequateAugmentation_expTaylorAug`:
  repaired `` establishing `IsAdequateAugmentation` for `radialPowerAug`,
  `hingePowerAug`, and `expTaylorAug` with respect to `squaredError` under `IsTwoSidedC1Bounded`
  and `IsLocallyBounded`.
- `Papers.arxiv_2104_00539.FeedForwardNetwork.isAdequateAugmentationOn_radialPowerAug`,
  `Papers.arxiv_2104_00539.FeedForwardNetwork.isAdequateAugmentationOn_hingePowerAug`,
  `Papers.arxiv_2104_00539.FeedForwardNetwork.isAdequateAugmentationOn_expTaylorAug`:
  ball-localized adequacy corollaries (`IsAdequateAugmentationOn ... ρ`) when `g` is bounded on
  `Metric.ball 0 ρ` (``, ``).
- `Papers.arxiv_2104_00539.FeedForwardNetwork.constAct_sin_isTwoSidedC1Bounded`,
  `Papers.arxiv_2104_00539.FeedForwardNetwork.exists_grad_squaredError_bound_witness`,
  `Papers.arxiv_2104_00539.FeedForwardNetwork.exists_sample_aa_witness`:
  concrete nonlinear instantiation of `FeedForwardNetwork.IsTwoSidedC1Bounded` and unconditional
  non-degenerate joint-satisfiability witnesses.

## Source correspondence

- ``, `` (`main.tex`, L395–474):
  `FeedForwardNetwork.exists_layerSensitivity_and_backpropGrad_squaredError_bound`,
  `FeedForwardNetwork.exists_grad_squaredError_bound`.
- `` (`main.tex`, L478–494) & `` (`main.tex`, L503–512):
  `FeedForwardNetwork.isAdequateAugmentation_radialPowerAug`,
  `FeedForwardNetwork.isAdequateAugmentation_hingePowerAug`,
  `FeedForwardNetwork.isAdequateAugmentation_expTaylorAug`,
  `FeedForwardNetwork.isAdequateAugmentationOn_radialPowerAug`,
  `FeedForwardNetwork.isAdequateAugmentationOn_hingePowerAug`,
  `FeedForwardNetwork.isAdequateAugmentationOn_expTaylorAug`.

## Formalization notes

In `main.tex` line 398, `` (and consequently ``)
states uniform `C^1`-boundedness without absolute values (`σ^i_j(t) ≤ M` and `(σ^i_j)'(t) ≤ M`),
whereas lines 429–465 require two-sided bounds `|σ^i_j(t)| ≤ M` and `|(σ^i_j)'(t)| ≤ M`; see
`Papers/arxiv_2104_00539/README.md` (`## Formalization Notes`). Here both results are proved under
`FeedForwardNetwork.IsTwoSidedC1Bounded`, with `+ 1` retained in layerwise constants so `Θ > 0`
holds strictly even when layer widths vanish.
-/

public section

open scoped InnerProductSpace Gradient

namespace Papers.arxiv_2104_00539

namespace FeedForwardNetwork

/-! ### Polynomial weight-gradient bound for squared Euclidean error -/

section ErrorBound

private lemma pow_add_one_mul_le {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    (s ^ (k + 1) + 1) * s ≤ 2 * (s ^ (k + 2) + 1) := by
  have hexp : (s ^ (k + 1) + 1) * s = s ^ (k + 2) + s := by ring
  rw [hexp]
  rcases le_or_gt s 1 with hs1 | hs1
  · have hpow : s ^ (k + 2) ≤ 1 := pow_le_one₀ hs hs1
    have hsk : 0 ≤ s ^ (k + 2) := pow_nonneg hs _
    linarith
  · have hs_le : s ≤ s ^ (k + 2) := by
      simpa only [pow_one] using pow_le_pow_right₀ hs1.le (show 1 ≤ k + 2 by omega)
    linarith

private lemma pow_add_one_le_two_mul {s : ℝ} (hs : 0 ≤ s) {a b : ℕ} (hab : a ≤ b) :
    s ^ a + 1 ≤ 2 * (s ^ b + 1) := by
  rcases le_or_gt s 1 with hs1 | hs1
  · have ha : s ^ a ≤ 1 := pow_le_one₀ hs hs1
    have hb : 0 ≤ s ^ b := pow_nonneg hs _
    linarith
  · have ha : s ^ a ≤ s ^ b := pow_le_pow_right₀ hs1.le hab
    have hb : 0 ≤ s ^ b := pow_nonneg hs _
    linarith

private lemma norm_euclidean_le_sum_abs {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    ‖v‖ ≤ ∑ k : Fin N, |v k| := by
  have hnn : 0 ≤ ∑ k : Fin N, |v k| := Finset.sum_nonneg fun k _ ↦ abs_nonneg (v k)
  have hsq : ‖v‖ ^ 2 ≤ (∑ k : Fin N, |v k|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have heq : (∑ k : Fin N, (v k) ^ 2) = ∑ k : Fin N, |v k| ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ (sq_abs (v k)).symm
    rw [heq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg (v k)
  exact (abs_le_of_sq_le_sq' hsq hnn).2

private lemma sqrt_double_sum_sq_le_sum_abs {a b : ℕ} (f : Fin a → Fin b → ℝ) :
    Real.sqrt (∑ j : Fin a, ∑ j' : Fin b, (f j j') ^ 2) ≤
      ∑ j : Fin a, ∑ j' : Fin b, |f j j'| := by
  have hnn : 0 ≤ ∑ j : Fin a, ∑ j' : Fin b, |f j j'| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : (∑ j : Fin a, ∑ j' : Fin b, (f j j') ^ 2) ≤
      (∑ j : Fin a, ∑ j' : Fin b, |f j j'|) ^ 2 := by
    calc ∑ j : Fin a, ∑ j' : Fin b, (f j j') ^ 2
        = ∑ j : Fin a, ∑ j' : Fin b, |f j j'| ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ (sq_abs _).symm
      _ ≤ ∑ j : Fin a, (∑ j' : Fin b, |f j j'|) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_sq_le_sq_sum_of_nonneg fun j' _ ↦ abs_nonneg _
      _ ≤ (∑ j : Fin a, ∑ j' : Fin b, |f j j'|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg _
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hnn)

private lemma abs_coord_le_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |v j| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j

private lemma abs_layerValue_succ_le {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) {M ρ : ℝ}
    (hbd : ∀ i j t, |net.act i j t| ≤ M ∧ |deriv (net.act i j) t| ≤ M)
    {x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1))))}
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (hx : ‖x‖ ≤ ρ)
    (i : Fin (l + 1)) (j : Fin (w i.succ)) :
    |net.layerValue x Λ i.succ j| ≤ max M (max ρ 1) := by
  revert j; refine Fin.lastCases ?_ ?_ i
  · intro j
    have hv : net.layerValue x Λ (Fin.last l).succ j = x j :=
      congrFun (congrArg WithLp.ofLp (net.layerValue_last x Λ)) j
    rw [hv]
    exact ((abs_coord_le_norm x j).trans hx).trans ((le_max_left ρ 1).trans (le_max_right M _))
  · intro k j
    let j' : Fin (w k.succ.castSucc) := j
    change |net.layerValue x Λ k.succ.castSucc j'| ≤ max M (max ρ 1)
    rw [net.layerValue_hidden_apply x Λ k j']
    exact (hbd k j' _).1.trans (le_max_left M _)

private lemma abs_deriv_layerAct_le {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) {M ρ : ℝ}
    (hbd : ∀ i j t, |net.act i j t| ≤ M ∧ |deriv (net.act i j) t| ≤ M)
    (i : Fin (l + 1)) (j' : Fin (w i.castSucc)) (s : ℝ) :
    |deriv (net.layerAct i j') s| ≤ max M (max ρ 1) := by
  revert j'; refine Fin.cases ?_ ?_ i
  · intro j'
    let j₀ : Fin (w 0) := j'
    change |deriv (net.layerAct 0 j₀) s| ≤ max M (max ρ 1)
    rw [layerAct_zero, deriv_id, abs_one]
    exact (le_max_right ρ 1).trans (le_max_right M _)
  · intro k j'
    rw [layerAct_succ]
    exact (hbd k j' s).2.trans (le_max_left M _)

private lemma abs_layerSensitivity_zero_squaredError_le {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) {M ρ Ω : ℝ}
    (hbd : ∀ i j t, |net.act i j t| ≤ M ∧ |deriv (net.act i j) t| ≤ M)
    {x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1))))}
    (Λ : EuclideanSpace ℝ (Fin (weightCount w))) {y : EuclideanSpace ℝ (Fin (w 0))}
    (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ Ω) (j' : Fin (w 0)) :
    |net.layerSensitivity squaredError x Λ y 0 j'| ≤
      (2 * (w (0 : Fin (l + 1)).succ : ℝ) * max M (max ρ 1) + 2 * Ω) * (‖Λ‖ ^ 1 + 1) := by
  set M' : ℝ := max M (max ρ 1)
  have hM'1 : 1 ≤ M' := (le_max_right ρ 1).trans (le_max_right M _)
  have hsens : net.layerSensitivity squaredError x Λ y 0 j' =
      2 * (net.layerValue x Λ 0 j' - y j') := by
    have h0 := congrFun (congrArg WithLp.ofLp (net.layerSensitivity_zero squaredError x Λ y)) j'
    rw [h0, gradient_squaredError, ← net.layerValue_zero x Λ]
    simp [PiLp.smul_apply, PiLp.sub_apply]
  have hz0 : |net.layerValue x Λ 0 j'| ≤ (w (0 : Fin (l + 1)).succ : ℝ) * M' * ‖Λ‖ := by
    rw [net.layerValue_zero_apply x Λ j']
    calc |∑ p : Fin (w (0 : Fin (l + 1)).succ),
            Λ (weightIndex w 0 p j') * net.layerValue x Λ (0 : Fin (l + 1)).succ p|
        ≤ ∑ p : Fin (w (0 : Fin (l + 1)).succ),
            |Λ (weightIndex w 0 p j') * net.layerValue x Λ (0 : Fin (l + 1)).succ p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (w (0 : Fin (l + 1)).succ), ‖Λ‖ * M' := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (abs_coord_le_norm Λ _)
            (abs_layerValue_succ_le net hbd Λ hx 0 p) (abs_nonneg _) (norm_nonneg Λ)
      _ = (w (0 : Fin (l + 1)).succ : ℝ) * M' * ‖Λ‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hy_j : |y j'| ≤ Ω := (abs_coord_le_norm y j').trans hy
  have hΩ0 : 0 ≤ Ω := (norm_nonneg y).trans hy
  have hw0 : 0 ≤ (w (0 : Fin (l + 1)).succ : ℝ) := Nat.cast_nonneg _
  have hΛ0 : 0 ≤ ‖Λ‖ := norm_nonneg Λ
  rw [hsens, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), pow_one]
  have hsub : |net.layerValue x Λ 0 j' - y j'| ≤
      (w (0 : Fin (l + 1)).succ : ℝ) * M' * ‖Λ‖ + Ω :=
    (abs_sub _ _).trans (add_le_add hz0 hy_j)
  nlinarith

private lemma exists_coord_layerSensitivity_squaredError_bound {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) {M ρ Ω : ℝ} (hΩ : 0 < Ω)
    (hbd : ∀ i j t, |net.act i j t| ≤ M ∧ |deriv (net.act i j) t| ≤ M)
    (k : ℕ) (hk : k ≤ l + 1) :
    ∃ c > 0, ∀ (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
      (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (y : EuclideanSpace ℝ (Fin (w 0))),
      ‖x‖ ≤ ρ → ‖y‖ ≤ Ω → ∀ j : Fin (w ⟨k, Nat.lt_succ_of_le hk⟩),
        |net.layerSensitivity squaredError x Λ y ⟨k, Nat.lt_succ_of_le hk⟩ j| ≤
          c * (‖Λ‖ ^ (k + 1) + 1) := by
  set M' : ℝ := max M (max ρ 1)
  have hM'_pos : 0 < M' := zero_lt_one.trans_le ((le_max_right ρ 1).trans (le_max_right M _))
  induction k with
  | zero =>
    have hw_nn : 0 ≤ (w (0 : Fin (l + 1)).succ : ℝ) := Nat.cast_nonneg _
    refine ⟨2 * (w (0 : Fin (l + 1)).succ : ℝ) * M' + 2 * Ω, by positivity,
      fun x Λ y hx hy j ↦ abs_layerSensitivity_zero_squaredError_le net hbd Λ hx hy j⟩
  | succ k ih =>
    have hk_lt : k < l + 1 := Nat.lt_of_succ_le hk
    obtain ⟨ck, hck_pos, ih_bd⟩ := ih hk_lt.le
    let ik : Fin (l + 1) := ⟨k, hk_lt⟩
    set cNext : ℝ := ((w ik.castSucc : ℝ) + 1) * (2 * ck * M')
    have hcNext_pos : 0 < cNext := by positivity
    refine ⟨cNext, hcNext_pos, fun x Λ y hx hy j ↦ ?_⟩
    have hrec : net.layerSensitivity squaredError x Λ y ⟨k + 1, Nat.lt_succ_of_le hk⟩ j =
        net.layerSensitivity squaredError x Λ y ik.succ j := rfl
    rw [hrec, net.layerSensitivity_succ_apply squaredError x Λ y ik j]
    calc |∑ j' : Fin (w ik.castSucc),
            net.layerSensitivity squaredError x Λ y ik.castSucc j' *
              deriv (net.layerAct ik j')
                (∑ p : Fin (w ik.succ), Λ (weightIndex w ik p j') * net.layerValue x Λ ik.succ p) *
              Λ (weightIndex w ik j j')|
        ≤ ∑ j' : Fin (w ik.castSucc),
            |net.layerSensitivity squaredError x Λ y ik.castSucc j' *
              deriv (net.layerAct ik j')
                (∑ p : Fin (w ik.succ), Λ (weightIndex w ik p j') * net.layerValue x Λ ik.succ p) *
              Λ (weightIndex w ik j j')| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (w ik.castSucc), (ck * (‖Λ‖ ^ (k + 1) + 1)) * M' * ‖Λ‖ := by
          refine Finset.sum_le_sum fun j' _ ↦ ?_
          rw [abs_mul, abs_mul]
          have h1 : |net.layerSensitivity squaredError x Λ y ik.castSucc j'| ≤
              ck * (‖Λ‖ ^ (k + 1) + 1) := ih_bd x Λ y hx hy j'
          have h2 := abs_deriv_layerAct_le (ρ := ρ) net hbd ik j'
            (∑ p : Fin (w ik.succ), Λ (weightIndex w ik p j') * net.layerValue x Λ ik.succ p)
          have h3 : |Λ (weightIndex w ik j j')| ≤ ‖Λ‖ := abs_coord_le_norm Λ _
          exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3
            (abs_nonneg _) (by positivity)
      _ = (w ik.castSucc : ℝ) * ck * M' * ((‖Λ‖ ^ (k + 1) + 1) * ‖Λ‖) := by simp; ring
      _ ≤ (w ik.castSucc : ℝ) * ck * M' * (2 * (‖Λ‖ ^ (k + 2) + 1)) :=
          mul_le_mul_of_nonneg_left (pow_add_one_mul_le (norm_nonneg Λ) k) (by positivity)
      _ ≤ cNext * (‖Λ‖ ^ (k + 2) + 1) := by
          have hle : (w ik.castSucc : ℝ) * ck * M' * 2 ≤ cNext := by
            dsimp only [cNext]; nlinarith [hck_pos, hM'_pos]
          calc (w ik.castSucc : ℝ) * ck * M' * (2 * (‖Λ‖ ^ (k + 2) + 1))
              = ((w ik.castSucc : ℝ) * ck * M' * 2) * (‖Λ‖ ^ (k + 2) + 1) := by ring
            _ ≤ cNext * (‖Λ‖ ^ (k + 2) + 1) :=
                mul_le_mul_of_nonneg_right hle (by positivity)

/-- Layerwise polynomial bounds on the node sensitivity vector `∂E(F(x, Λ), y)/∂z^{i+1}` and the
layer weight-gradient slice `∂E(F(x, Λ), y)/∂Λ^{i+1}` for `squaredError` under two-sided uniform
`C^1`-boundedness of all hidden activations. -/
theorem exists_layerSensitivity_and_backpropGrad_squaredError_bound {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) (hact : net.IsTwoSidedC1Bounded)
    (ρ : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) (i : Fin (l + 1)) :
    ∃ θ > 0, ∀ (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
      (Λ : EuclideanSpace ℝ (Fin (weightCount w))) (y : EuclideanSpace ℝ (Fin (w 0))),
      ‖x‖ ≤ ρ → ‖y‖ ≤ Ω →
        ‖net.layerSensitivity squaredError x Λ y i.succ‖ ≤ θ * (‖Λ‖ ^ (i.1 + 2) + 1) ∧
          Real.sqrt (∑ j : Fin (w i.succ), ∑ j' : Fin (w i.castSucc),
              (net.backpropGrad squaredError x Λ y (weightIndex w i j j')) ^ 2) ≤
            θ * (‖Λ‖ ^ (i.1 + 1) + 1) := by
  obtain ⟨_, M, _, hbd⟩ := (net.isTwoSidedC1Bounded_iff).mp hact
  set M' : ℝ := max M (max ρ 1)
  have hM'_pos : 0 < M' := zero_lt_one.trans_le ((le_max_right ρ 1).trans (le_max_right M _))
  obtain ⟨cLow, hcLow_pos, hLow⟩ :=
    exists_coord_layerSensitivity_squaredError_bound (ρ := ρ) net hΩ hbd i.1 i.isLt.le
  obtain ⟨cUp, hcUp_pos, hUp⟩ :=
    exists_coord_layerSensitivity_squaredError_bound (ρ := ρ) net hΩ hbd (i.1 + 1)
      (Nat.succ_le_of_lt i.isLt)
  set θ₁ : ℝ := ((w i.succ : ℝ) + 1) * cUp
  set θ₂ : ℝ := ((w i.succ : ℝ) + 1) * ((w i.castSucc : ℝ) + 1) * cLow * M' ^ 2
  refine ⟨max θ₁ θ₂, lt_max_of_lt_left (by positivity), fun x Λ y hx hy ↦ ⟨?_, ?_⟩⟩
  · calc ‖net.layerSensitivity squaredError x Λ y i.succ‖
        ≤ ∑ j : Fin (w i.succ), |net.layerSensitivity squaredError x Λ y i.succ j| :=
          norm_euclidean_le_sum_abs _
      _ ≤ ∑ _ : Fin (w i.succ), cUp * (‖Λ‖ ^ (i.1 + 2) + 1) :=
          Finset.sum_le_sum fun j _ ↦ hUp x Λ y hx hy j
      _ = ((w i.succ : ℝ) * cUp) * (‖Λ‖ ^ (i.1 + 2) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ max θ₁ θ₂ * (‖Λ‖ ^ (i.1 + 2) + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (show (w i.succ : ℝ) * cUp ≤ θ₁ by dsimp only [θ₁]; linarith).trans
            (le_max_left θ₁ θ₂)
  · calc Real.sqrt (∑ j : Fin (w i.succ), ∑ j' : Fin (w i.castSucc),
            (net.backpropGrad squaredError x Λ y (weightIndex w i j j')) ^ 2)
        ≤ ∑ j : Fin (w i.succ), ∑ j' : Fin (w i.castSucc),
            |net.backpropGrad squaredError x Λ y (weightIndex w i j j')| :=
          sqrt_double_sum_sq_le_sum_abs _
      _ ≤ ∑ _ : Fin (w i.succ), ∑ _ : Fin (w i.castSucc),
            (cLow * (‖Λ‖ ^ (i.1 + 1) + 1)) * M' * M' := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦ ?_
          rw [net.backpropGrad_weightIndex_apply squaredError x Λ y i j j', abs_mul, abs_mul]
          have h1 : |net.layerSensitivity squaredError x Λ y i.castSucc j'| ≤
              cLow * (‖Λ‖ ^ (i.1 + 1) + 1) := hLow x Λ y hx hy j'
          have h2 := abs_deriv_layerAct_le (ρ := ρ) net hbd i j'
            (∑ p : Fin (w i.succ), Λ (weightIndex w i p j') * net.layerValue x Λ i.succ p)
          have h3 : |net.layerValue x Λ i.succ j| ≤ M' := abs_layerValue_succ_le net hbd Λ hx i j
          exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) h3
            (abs_nonneg _) (by positivity)
      _ = ((w i.succ : ℝ) * (w i.castSucc : ℝ) * cLow * M' ^ 2) * (‖Λ‖ ^ (i.1 + 1) + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ max θ₁ θ₂ * (‖Λ‖ ^ (i.1 + 1) + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : (w i.succ : ℝ) * (w i.castSucc : ℝ) * cLow * M' ^ 2 ≤ θ₂ := by
            dsimp only [θ₂]
            have hw1 : (w i.succ : ℝ) ≤ (w i.succ : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
            have hw2 : (w i.castSucc : ℝ) ≤ (w i.castSucc : ℝ) + 1 :=
              le_add_of_nonneg_right zero_le_one
            have hmul : (w i.succ : ℝ) * (w i.castSucc : ℝ) ≤
                ((w i.succ : ℝ) + 1) * ((w i.castSucc : ℝ) + 1) :=
              mul_le_mul hw1 hw2 (Nat.cast_nonneg _) (by positivity)
            nlinarith [mul_nonneg hcLow_pos.le (sq_nonneg M')]
          exact hle.trans (le_max_right θ₁ θ₂)

/-- Polynomial bound on the weight gradient `∇_Λ squaredError (net.eval x Λ) (g x)` on every input
ball `‖x‖ ≤ ρ` under two-sided uniform `C^1`-boundedness of all hidden activations and local
boundedness of `g`. -/
theorem exists_grad_squaredError_bound {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w) (hact : net.IsTwoSidedC1Bounded)
    {g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0))}
    (hg : IsLocallyBounded g) :
    ∀ ρ > 0, ∃ Θ > 0,
      ∀ (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
        (Λ : EuclideanSpace ℝ (Fin (weightCount w))),
        ‖x‖ ≤ ρ →
          ‖gradient (fun Λ' ↦ squaredError (net.eval x Λ') (g x)) Λ‖ ≤
            Θ * (‖Λ‖ ^ (l + 1) + 1) := by
  intro ρ hρ
  obtain ⟨hdiff, -⟩ := (net.isTwoSidedC1Bounded_iff).mp hact
  obtain ⟨Ω, hΩ, hg_bd⟩ := (isLocallyBounded_iff g).mp hg ρ hρ
  choose θ hθ_pos hθ_bd using fun i : Fin (l + 1) ↦
    net.exists_layerSensitivity_and_backpropGrad_squaredError_bound hact ρ hΩ i
  set Θ : ℝ := 2 * ∑ i : Fin (l + 1), θ i
  have hsum_pos : 0 < ∑ i : Fin (l + 1), θ i :=
    lt_of_lt_of_le (hθ_pos 0)
      (Finset.single_le_sum (fun i _ ↦ (hθ_pos i).le) (Finset.mem_univ (0 : Fin (l + 1))))
  refine ⟨Θ, by positivity, fun x Λ hx ↦ ?_⟩
  have hy : ‖g x‖ ≤ Ω := hg_bd x hx
  have hgrad_eq : gradient (fun Λ' ↦ squaredError (net.eval x Λ') (g x)) Λ =
      net.backpropGrad squaredError x Λ (g x) :=
    net.gradient_eval_error hdiff (hasGradientAt_squaredError _ _).differentiableAt
  rw [hgrad_eq]
  let b : Fin (l + 1) → ℝ := fun i ↦ θ i * (‖Λ‖ ^ (i.1 + 1) + 1)
  have hb_nn : ∀ i : Fin (l + 1), 0 ≤ b i := fun i ↦ mul_nonneg (hθ_pos i).le (by positivity)
  have hnorm_sq : ‖net.backpropGrad squaredError x Λ (g x)‖ ^ 2 ≤ (∑ i : Fin (l + 1), b i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_weightCount]
    calc ∑ i : Fin (l + 1), ∑ j : Fin (w i.succ), ∑ j' : Fin (w i.castSucc),
            (net.backpropGrad squaredError x Λ (g x) (weightIndex w i j j')) ^ 2
        ≤ ∑ i : Fin (l + 1), (b i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hSi_nn : 0 ≤ ∑ j : Fin (w i.succ), ∑ j' : Fin (w i.castSucc),
              (net.backpropGrad squaredError x Λ (g x) (weightIndex w i j j')) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hsqrt := (hθ_bd i x Λ (g x) hx hy).2
          calc ∑ j : Fin (w i.succ), ∑ j' : Fin (w i.castSucc),
                  (net.backpropGrad squaredError x Λ (g x) (weightIndex w i j j')) ^ 2
              = (Real.sqrt (∑ j : Fin (w i.succ), ∑ j' : Fin (w i.castSucc),
                  (net.backpropGrad squaredError x Λ (g x) (weightIndex w i j j')) ^ 2)) ^ 2 :=
                (Real.sq_sqrt hSi_nn).symm
            _ ≤ (b i) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
      _ ≤ (∑ i : Fin (l + 1), b i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hb_nn i
  have hnorm_le : ‖net.backpropGrad squaredError x Λ (g x)‖ ≤ ∑ i : Fin (l + 1), b i :=
    (abs_le_of_sq_le_sq' hnorm_sq (Finset.sum_nonneg fun i _ ↦ hb_nn i)).2
  calc ‖net.backpropGrad squaredError x Λ (g x)‖
      ≤ ∑ i : Fin (l + 1), θ i * (‖Λ‖ ^ (i.1 + 1) + 1) := hnorm_le
    _ ≤ ∑ i : Fin (l + 1), θ i * (2 * (‖Λ‖ ^ (l + 1) + 1)) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hθ_pos i).le
        exact pow_add_one_le_two_mul (norm_nonneg Λ) (Nat.succ_le_of_lt i.isLt)
    _ = Θ * (‖Λ‖ ^ (l + 1) + 1) := by
        dsimp only [Θ]
        rw [← Finset.sum_mul]
        ring

end ErrorBound

/-! ### Adequacy of the three sample radial augmentation families -/

section SampleAdequate

private lemma isAdequateAugmentation_of_dominance {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w)
    {g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0))}
    {α : EuclideanSpace ℝ (Fin (weightCount w)) → ℝ}
    (hact : net.IsTwoSidedC1Bounded) (hg : IsLocallyBounded g)
    (hα_diff : Differentiable ℝ α)
    (hα_lip : ∀ r > 0, ∃ c > 0, ∀ Λ Λ' : EuclideanSpace ℝ (Fin (weightCount w)),
      ‖Λ‖ ≤ r → ‖Λ'‖ ≤ r → ‖gradient α Λ - gradient α Λ'‖ ≤ c * ‖Λ - Λ'‖)
    (hα_dom : ∀ Θ > 0, ∃ R > 0, ∀ Λ : EuclideanSpace ℝ (Fin (weightCount w)),
      R ≤ ‖Λ‖ → Θ * ‖Λ‖ * (‖Λ‖ ^ (l + 1) + 1) ≤ ⟪Λ, gradient α Λ⟫_ℝ) :
    IsAdequateAugmentation squaredError net.eval g α := by
  rw [isAdequateAugmentation_iff]
  obtain ⟨hact_diff, -⟩ := (net.isTwoSidedC1Bounded_iff).mp hact
  refine ⟨hα_diff, hα_lip, fun ρ hρ ↦ ?_⟩
  obtain ⟨Θ, hΘ, hgrad_bd⟩ := net.exists_grad_squaredError_bound hact hg ρ hρ
  obtain ⟨R, hR, hdom⟩ := hα_dom Θ hΘ
  refine ⟨R, hR, fun x Λ hx hΛ ↦ ?_⟩
  let gE := gradient (fun Λ' ↦ squaredError (net.eval x Λ') (g x)) Λ
  have hgE : HasFDerivAt (fun Λ' ↦ squaredError (net.eval x Λ') (g x))
      (InnerProductSpace.toDual ℝ _ gE) Λ :=
    hasGradientAt_iff_hasFDerivAt.mp
      ((net.hasGradientAt_eval_error hact_diff
        (hasGradientAt_squaredError _ _).differentiableAt).differentiableAt.hasGradientAt)
  have hgα : HasFDerivAt α (InnerProductSpace.toDual ℝ _ (gradient α Λ)) Λ :=
    hasGradientAt_iff_hasFDerivAt.mp (hα_diff Λ).hasGradientAt
  have hsum : HasGradientAt (fun Λ' ↦ squaredError (net.eval x Λ') (g x) + α Λ')
      (gE + gradient α Λ) Λ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    exact hgE.add hgα
  rw [hsum.gradient, inner_add_right]
  have hcs : -⟪Λ, gE⟫_ℝ ≤ ‖Λ‖ * ‖gE‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm Λ gE)
  have herr : ‖Λ‖ * ‖gE‖ ≤ Θ * ‖Λ‖ * (‖Λ‖ ^ (l + 1) + 1) := by
    calc ‖Λ‖ * ‖gE‖ ≤ ‖Λ‖ * (Θ * (‖Λ‖ ^ (l + 1) + 1)) :=
          mul_le_mul_of_nonneg_left (hgrad_bd x Λ hx) (norm_nonneg Λ)
      _ = Θ * ‖Λ‖ * (‖Λ‖ ^ (l + 1) + 1) := by ring
  linarith [hdom Λ hΛ]

/-- `radialPowerAug δ t` (`α₁(Λ) = δ * ‖Λ‖ ^ t`) is an adequate augmentation for `squaredError` on
`net` whenever `0 < δ`, `(l : ℝ) + 2 < t`, `net.IsTwoSidedC1Bounded`, and `IsLocallyBounded g`. -/
theorem isAdequateAugmentation_radialPowerAug {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w)
    {g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0))}
    (hact : net.IsTwoSidedC1Bounded) (hg : IsLocallyBounded g)
    {δ t : ℝ} (hδ : 0 < δ) (ht : (l : ℝ) + 2 < t) :
    IsAdequateAugmentation squaredError net.eval g (radialPowerAug δ t) := by
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have ht2 : 2 ≤ t := by linarith
  have ht1 : 1 < t := by linarith
  have hdt : ((l + 1 : ℕ) : ℝ) + 1 < t := by push_cast; linarith
  exact isAdequateAugmentation_of_dominance net hact hg
    (differentiable_radialPowerAug δ ht1)
    (fun _ hr' ↦ exists_lipschitz_closedBall_gradient_radialPowerAug δ (Or.inl ht2) hr')
    (fun _ hΘ ↦ exists_radialDominance_gradient_radialPowerAug hδ (l + 1) hdt hΘ)

/-- `hingePowerAug δ r t` is an adequate augmentation for `squaredError` on `net` whenever `0 < δ`,
`0 < r`, `(l : ℝ) + 2 < t`, `net.IsTwoSidedC1Bounded`, and `IsLocallyBounded g`. -/
theorem isAdequateAugmentation_hingePowerAug {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w)
    {g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0))}
    (hact : net.IsTwoSidedC1Bounded) (hg : IsLocallyBounded g)
    {δ r t : ℝ} (hδ : 0 < δ) (hr : 0 < r) (ht : (l : ℝ) + 2 < t) :
    IsAdequateAugmentation squaredError net.eval g (hingePowerAug δ r t) := by
  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have ht2 : 2 ≤ t := by linarith
  have ht1 : 1 < t := by linarith
  have hdt : ((l + 1 : ℕ) : ℝ) + 1 < t := by push_cast; linarith
  exact isAdequateAugmentation_of_dominance net hact hg
    (differentiable_hingePowerAug δ hr ht1)
    (fun _ hr' ↦ exists_lipschitz_closedBall_gradient_hingePowerAug δ hr (Or.inl ht2) hr')
    (fun _ hΘ ↦ exists_radialDominance_gradient_hingePowerAug hδ hr (l + 1) hdt hΘ)

/-- `expTaylorAug r q` is an adequate augmentation for `squaredError` on `net` whenever `0 < r`,
`1 ≤ q`, `net.IsTwoSidedC1Bounded`, and `IsLocallyBounded g`. -/
theorem isAdequateAugmentation_expTaylorAug {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w)
    {g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0))}
    (hact : net.IsTwoSidedC1Bounded) (hg : IsLocallyBounded g)
    {r : ℝ} {q : ℕ} (hr : 0 < r) (hq : 1 ≤ q) :
    IsAdequateAugmentation squaredError net.eval g (expTaylorAug r q) :=
  isAdequateAugmentation_of_dominance net hact hg
    (differentiable_expTaylorAug hr hq)
    (fun _ hr' ↦ exists_lipschitz_closedBall_gradient_expTaylorAug hr hq hr')
    (fun _ hΘ ↦ exists_radialDominance_gradient_expTaylorAug hr hq (l + 1) hΘ)

/-- Concrete nonlinear witness: every single-width feed-forward network with sinusoidal hidden
activations `constAct l Real.sin` satisfies `IsTwoSidedC1Bounded`. -/
theorem constAct_sin_isTwoSidedC1Bounded (l : ℕ) :
    (constAct l Real.sin).IsTwoSidedC1Bounded := by
  rw [isTwoSidedC1Bounded_iff]
  refine ⟨fun i j ↦ by rw [constAct_act]; exact Real.differentiable_sin,
    1, zero_lt_one, fun _ _ t ↦ ?_⟩
  simp only [constAct_act, Real.deriv_sin]
  exact ⟨Real.abs_sin_le_one t, Real.abs_cos_le_one t⟩

private lemma isAdequateAugmentationOn_of_ball_bound {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w)
    {g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0))}
    {α : EuclideanSpace ℝ (Fin (weightCount w)) → ℝ} {ρ G : ℝ}
    (hg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1))))) ρ, ‖g x‖ ≤ G)
    (haug : ∀ g' : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0)),
      IsLocallyBounded g' → IsAdequateAugmentation squaredError net.eval g' α) :
    IsAdequateAugmentationOn squaredError net.eval g α ρ := by
  classical
  let gTrunc : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0)) :=
    fun x ↦ if x ∈ Metric.ball 0 ρ then g x else 0
  have hgTrunc_bd : IsLocallyBounded gTrunc := by
    rw [isLocallyBounded_iff]
    intro ρ' _
    refine ⟨max G 0 + 1, by positivity, fun x _ ↦ ?_⟩
    dsimp only [gTrunc]
    split_ifs with hx
    · exact ((hg x hx).trans (le_max_left G 0)).trans (by linarith)
    · rw [norm_zero]
      exact (le_max_right G 0).trans (by linarith)
  have hcongr : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1))))) ρ,
      gTrunc x = g x := by
    intro x hx
    dsimp only [gTrunc]
    split_ifs
    rfl
  exact (IsAdequateAugmentationOn.congr_ball hcongr).mp
    ((haug gTrunc hgTrunc_bd).isAdequateAugmentationOn ρ)

/-- Ball-localized adequacy of `radialPowerAug δ t` for `squaredError` on `net` when `g` is
bounded by `G` on `Metric.ball 0 ρ` (``, ``). -/
theorem isAdequateAugmentationOn_radialPowerAug {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w)
    {g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0))}
    (hact : net.IsTwoSidedC1Bounded) (ρ G : ℝ)
    (hg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1))))) ρ, ‖g x‖ ≤ G)
    {δ t : ℝ} (hδ : 0 < δ) (ht : (l : ℝ) + 2 < t) :
    IsAdequateAugmentationOn squaredError net.eval g (radialPowerAug δ t) ρ :=
  isAdequateAugmentationOn_of_ball_bound net hg fun _ hg' ↦
    net.isAdequateAugmentation_radialPowerAug hact hg' hδ ht

/-- Ball-localized adequacy of `hingePowerAug δ r t` for `squaredError` on `net` when `g` is
bounded by `G` on `Metric.ball 0 ρ` (``, ``). -/
theorem isAdequateAugmentationOn_hingePowerAug {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w)
    {g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0))}
    (hact : net.IsTwoSidedC1Bounded) (ρ G : ℝ)
    (hg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1))))) ρ, ‖g x‖ ≤ G)
    {δ r t : ℝ} (hδ : 0 < δ) (hr : 0 < r) (ht : (l : ℝ) + 2 < t) :
    IsAdequateAugmentationOn squaredError net.eval g (hingePowerAug δ r t) ρ :=
  isAdequateAugmentationOn_of_ball_bound net hg fun _ hg' ↦
    net.isAdequateAugmentation_hingePowerAug hact hg' hδ hr ht

/-- Ball-localized adequacy of `expTaylorAug r q` for `squaredError` on `net` when `g` is bounded
by `G` on `Metric.ball 0 ρ` (``, ``). -/
theorem isAdequateAugmentationOn_expTaylorAug {l : ℕ} {w : Fin (l + 2) → ℕ}
    (net : FeedForwardNetwork l w)
    {g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0))}
    (hact : net.IsTwoSidedC1Bounded) (ρ G : ℝ)
    (hg : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1))))) ρ, ‖g x‖ ≤ G)
    {r : ℝ} {q : ℕ} (hr : 0 < r) (hq : 1 ≤ q) :
    IsAdequateAugmentationOn squaredError net.eval g (expTaylorAug r q) ρ :=
  isAdequateAugmentationOn_of_ball_bound net hg fun _ hg' ↦
    net.isAdequateAugmentation_expTaylorAug hact hg' hr hq

/-- Unconditional non-degenerate witness for `exists_grad_squaredError_bound` on a `1`-hidden-layer
sinusoidal feed-forward network `constAct 1 Real.sin` with non-zero identity target `g x = x`. -/
theorem exists_grad_squaredError_bound_witness :
    ∃ (l : ℕ) (w : Fin (l + 2) → ℕ) (net : FeedForwardNetwork l w)
      (g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0))),
      1 ≤ l ∧ (∀ i, 1 ≤ w i) ∧ net.IsTwoSidedC1Bounded ∧ g ≠ 0 ∧ IsLocallyBounded g ∧
        ∀ ρ > 0, ∃ Θ > 0,
          ∀ (x : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))))
            (Λ : EuclideanSpace ℝ (Fin (weightCount w))),
            ‖x‖ ≤ ρ →
              ‖gradient (fun Λ' ↦ squaredError (net.eval x Λ') (g x)) Λ‖ ≤
                Θ * (‖Λ‖ ^ (l + 1) + 1) := by
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x
  have hg_ne : g ≠ 0 := by
    intro h0
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have he : g e 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
      congrFun (congrArg WithLp.ofLp (congrFun h0 e)) 0
    norm_num [g, e] at he
  have hg_loc : IsLocallyBounded g := by
    rw [isLocallyBounded_iff]
    exact fun ρ hρ ↦ ⟨ρ, hρ, fun _ hx ↦ hx⟩
  exact ⟨1, fun _ ↦ 1, constAct 1 Real.sin, g, le_rfl, fun _ ↦ le_rfl,
    constAct_sin_isTwoSidedC1Bounded 1, hg_ne, hg_loc,
    (constAct 1 Real.sin).exists_grad_squaredError_bound
      (constAct_sin_isTwoSidedC1Bounded 1) hg_loc⟩

/-- Unconditional non-degenerate simultaneous witness for `isAdequateAugmentationOn_radialPowerAug`,
`isAdequateAugmentationOn_hingePowerAug`, and `isAdequateAugmentationOn_expTaylorAug` on a
`1`-hidden-layer sinusoidal network and non-zero target `g x = x` with `1 ≤ k`, `2 ≤ m`, `0 < μ`,
`0 < c`, and `0 < ρ`. -/
theorem exists_sample_aa_witness :
    ∃ (l : ℕ) (w : Fin (l + 2) → ℕ) (net : FeedForwardNetwork l w)
      (g : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1)))) → EuclideanSpace ℝ (Fin (w 0)))
      (ρ G μ c m : ℝ) (k : ℕ),
      1 ≤ l ∧ (∀ i, 1 ≤ w i) ∧ net.IsTwoSidedC1Bounded ∧ g ≠ 0 ∧
        0 < ρ ∧ 0 < G ∧
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (w (Fin.last (l + 1))))) ρ, ‖g x‖ ≤ G) ∧
        1 ≤ k ∧ 2 ≤ m ∧ (l : ℝ) + 2 < m ∧ 0 < μ ∧ 0 < c ∧
        IsAdequateAugmentationOn squaredError net.eval g (radialPowerAug μ m) ρ ∧
        IsAdequateAugmentationOn squaredError net.eval g (hingePowerAug μ c m) ρ ∧
        IsAdequateAugmentationOn squaredError net.eval g (expTaylorAug c k) ρ := by
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ x
  have hg_ne : g ≠ 0 := by
    intro h0
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have he : g e 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
      congrFun (congrArg WithLp.ofLp (congrFun h0 e)) 0
    norm_num [g, e] at he
  have hg_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, ‖g x‖ ≤ 1 := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    exact hx.le
  have hact := constAct_sin_isTwoSidedC1Bounded 1
  have hm_lt : ((1 : ℕ) : ℝ) + 2 < (4 : ℝ) := by norm_num
  exact ⟨1, fun _ ↦ 1, constAct 1 Real.sin, g, 1, 1, 1, 1, 4, 1,
    le_rfl, fun _ ↦ le_rfl, hact, hg_ne, zero_lt_one, zero_lt_one, hg_ball,
    le_rfl, by norm_num, hm_lt, zero_lt_one, zero_lt_one,
    (constAct 1 Real.sin).isAdequateAugmentationOn_radialPowerAug hact 1 1 hg_ball
      zero_lt_one hm_lt,
    (constAct 1 Real.sin).isAdequateAugmentationOn_hingePowerAug hact 1 1 hg_ball zero_lt_one
      zero_lt_one hm_lt,
    (constAct 1 Real.sin).isAdequateAugmentationOn_expTaylorAug hact 1 1 hg_ball zero_lt_one le_rfl⟩

end SampleAdequate

end FeedForwardNetwork

end Papers.arxiv_2104_00539

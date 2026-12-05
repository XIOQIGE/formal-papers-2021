module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cutler, Dmitriy Drusvyatskiy, Zaid
   Harchaoui, "Stochastic Optimization under Distributional Drift", arXiv:2108.07356,
   https://arxiv.org/abs/2108.07356. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07356.ValueTracking
public import Papers.arxiv_2108_07356.NormSubgaussianCond
public import Papers.arxiv_2108_07356.Freedman

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Self-Regulation and Noise Martingale Tail Bounds (`arxiv-2108.07356`)

Formalizes the deterministic self-regulation bound for constant-step proximal stochastic gradient
iterates with a static regularizer, sub-exponential tail bounds for geometrically weighted noise
and gradient-drift sums, the `ℱ 0`-measurable random-scale Freedman bridge, and the noise
martingale tail bounds for Cutler, Drusvyatskiy, and Harchaoui, *Stochastic Optimization under
Distributional Drift* (`arXiv:2108.07356`, JMLR 24(147):1–56, 2023), under standard Lean axioms.

## Main declarations

* `self_regulation`, `self_regulation_nat_pow`, `self_regulation_coeff_bounds`: self-regulation
  inequality for squared equilibrium distances and linear-term weight bounds.
* `subexp_mgf_weighted_sum`, `prob_le_of_exp_mgf_le`, `sq_noise_tail`,
  `sq_noise_tail_of_funcGapSubgaussian`, `sq_noise_tail_of_subgaussianDriftNoise`, `func_gap_tail`,
  `initial_drift_sq_tail`: MGF convexity, Markov tails, and weighted remainder tail bounds.
* `freedman_consequence_lintegral_of_measurable_zero`, `noiseMartingaleBeta`,
  `noiseMartingaleBeta_def`, `noise_martingale_tail_bound_of_measurable_zero`,
  `noise_martingale_tail_bound_random_init`, `noise_martingale_tail_bound_six`,
  `noise_martingale_tail_bound`, `noise_martingale_high_prob_random_init`: random-scale Freedman
  bridge and self-regulating noise martingale tail bounds.

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):
* Section 6.4 (`prop:avgrec2`, `sqnoisetail`, `funcgaptail`) and Appendix B.3 (`pf:avgrec2`):
  `self_regulation`, `self_regulation_nat_pow`, `self_regulation_coeff_bounds`, `sq_noise_tail`,
  `func_gap_tail`, and `initial_drift_sq_tail`.
* Section 6.4 (`prop:tailbd1`, `noisetail2`): `noiseMartingaleBeta`,
  `noise_martingale_tail_bound_six`, `noise_martingale_tail_bound`, and
  `noise_martingale_high_prob_random_init`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2108_07356

open VariationalAnalysis (InGamma0)

/-! ### Self-Regulation of Proximal Stochastic Gradient Iterates -/

section SelfRegulation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma geom_sum_le_inv {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 - lam) ^ k ≤ 1 / lam := by
  have htel : lam * ∑ k ∈ Finset.range m, (1 - lam) ^ k = 1 - (1 - lam) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [le_div_iff₀ hlam0, mul_comm]; linarith [pow_nonneg (sub_nonneg.2 hlam1) m]

private lemma one_step_sq_dist_self_reg {μ L γ η lam : ℝ}
    {f : ℕ → H → H → ℝ} {gradf : ℕ → H → H → H} {r₀ : H → EReal} {g x z : ℕ → H}
    (hrun : IsPSGRun (fun _ ↦ r₀) (fun _ ↦ η) g x) {k t : ℕ}
    (hf : ∀ j y, IsSmoothStronglyConvex μ L (f j y) (gradf j y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγμ : γ < μ) (hγ : ∀ j x' y u, ‖gradf j x' u - gradf j y u‖ ≤ γ * ‖x' - y‖)
    (hη : η ≤ 1 / (2 * L)) (hz : z k = gradf k (x k) (x k) - g k)
    (hbdd : IsGradDriftBdd gradf k t) (hlam : lam ≤ (μ - γ) * η) :
    let μBar := μ - γ; let xBar := eqPoint (f t) r₀
    ‖x (k + 1) - xBar‖ ^ 2 ≤ (1 - lam) * ‖x k - xBar‖ ^ 2 + 2 * η * ⟪z k, x k - xBar⟫_ℝ +
      2 * η ^ 2 * ‖z k‖ ^ 2 + (η / μBar) * gradDrift gradf k t ^ 2 := by
  intro μBar xBar
  have hη_pos := hrun.pos_step k; have hL := (hf 0 (x 0)).pos_L
  have hμBar : 0 < μBar := sub_pos.2 hγμ
  have hLη : L * η ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hη hL.le).trans_eq (by field_simp [hL.ne'])
  have hη_lt : η < 1 / L := by rw [lt_div_iff₀ hL]; linarith
  have hstep := eq_one_step_improvement_static_reg hrun (i := k) (t := t) (α := μBar)
    hf hr hγ0 hγμ hγ hη_lt hz hbdd hμBar
  have hxBar_eq : xBar = compMinimizer (f t xBar) r₀ :=
    eqPoint_eq_compMinimizer (hf t) hr hγ0 hγμ (hγ t)
  have hsc := half_mul_norm_sub_compMinimizer_sq_le (hf t xBar) hr (hrun.r_succ_ne_top (t := k) hr)
  rw [← hxBar_eq] at hsc
  have hsc_eta : μ * η * ‖x (k + 1) - xBar‖ ^ 2 ≤
      2 * η * (TauCeti.compositeObj (f t xBar) r₀ (x (k + 1)) - compMinVal (f t xBar) r₀) := by
    linarith [mul_le_mul_of_nonneg_left hsc (by positivity : 0 ≤ 2 * η)]
  have hcoef_z : (η ^ 2 / (1 - L * η)) * ‖z k‖ ^ 2 ≤ 2 * η ^ 2 * ‖z k‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_left (sq_nonneg η) (by norm_num)
      (by linarith : 1 / 2 ≤ 1 - L * η)).trans_eq (by ring)) (sq_nonneg _)
  have hcoef_x : (1 - μBar * η) * ‖x k - xBar‖ ^ 2 ≤ (1 - lam) * ‖x k - xBar‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hlam 1) (sq_nonneg _)
  have hcomb : ‖x (k + 1) - xBar‖ ^ 2 =
      μ * η * ‖x (k + 1) - xBar‖ ^ 2 + (1 - (γ + μBar) * η) * ‖x (k + 1) - xBar‖ ^ 2 := by
    simp only [μBar]; ring
  dsimp only at hstep; linarith

private lemma iter_sq_dist_self_reg [Nontrivial H] {μ L γ η lam : ℝ}
    {f : ℕ → H → H → ℝ} {gradf : ℕ → H → H → H} {r₀ : H → EReal} {g x z : ℕ → H}
    (hrun : IsPSGRun (fun _ ↦ r₀) (fun _ ↦ η) g x) {t : ℕ}
    (hf : ∀ j y, IsSmoothStronglyConvex μ L (f j y) (gradf j y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγμ : γ < μ) (hγ : ∀ j x' y u, ‖gradf j x' u - gradf j y u‖ ≤ γ * ‖x' - y‖)
    (hη : η ≤ 1 / (2 * L)) (hz : ∀ j < t, z j = gradf j (x j) (x j) - g j)
    (hbdd : ∀ j < t, IsGradDriftBdd gradf j t) (hlam0 : 0 < lam) (hlam : lam ≤ (μ - γ) * η) :
    let μBar := μ - γ; let xBar := eqPoint (f t) r₀
    ∀ i ≤ t, ‖x i - xBar‖ ^ 2 ≤ (1 - lam) ^ i * ‖x 0 - xBar‖ ^ 2 +
      2 * η * ∑ j ∈ Finset.range i, ⟪z j, x j - xBar⟫_ℝ * (1 - lam) ^ (i - 1 - j) +
      2 * η ^ 2 * ∑ j ∈ Finset.range i, ‖z j‖ ^ 2 * (1 - lam) ^ (i - 1 - j) +
      (η / μBar) * ∑ j ∈ Finset.range i, gradDrift gradf j t ^ 2 * (1 - lam) ^ (i - 1 - j) := by
  intro μBar xBar i hi
  have hL := (hf 0 (x 0)).pos_L; have hμL := (hf 0 (x 0)).mu_le_L; have hη_pos := hrun.pos_step 0
  have h1lam : 0 ≤ 1 - lam := by
    have h1 : (μ - γ) * η ≤ L * (1 / (2 * L)) := mul_le_mul (by linarith) hη hη_pos.le hL.le
    rw [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL.ne']] at h1; linarith
  have hsum_step (a : ℕ → ℝ) (m : ℕ) :
      (1 - lam) * (∑ j ∈ Finset.range m, a j * (1 - lam) ^ (m - 1 - j)) + a m =
        ∑ j ∈ Finset.range (m + 1), a j * (1 - lam) ^ (m - j) := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
    refine congrArg (· + a m) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hjm := Finset.mem_range.1 hj
    rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ]; ring
  induction i with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < t := Nat.lt_of_succ_le hi
    have hstep := one_step_sq_dist_self_reg hrun hf hr hγ0 hγμ hγ hη (hz m hm_lt) (hbdd m hm_lt)
      hlam
    have hih := mul_le_mul_of_nonneg_left (ih hm_lt.le) h1lam
    simp only [Nat.add_sub_cancel]; rw [pow_succ' (1 - lam) m]; dsimp only at hstep
    linarith [hstep, hih, congrArg (2 * η * ·) (hsum_step (fun j ↦ ⟪z j, x j - xBar⟫_ℝ) m),
      congrArg (2 * η ^ 2 * ·) (hsum_step (fun j ↦ ‖z j‖ ^ 2) m),
      congrArg ((η / μBar) * ·) (hsum_step (fun j ↦ gradDrift gradf j t ^ 2) m)]

private lemma double_sum_self_reg_eq {q : ℝ} (hq : q ≠ 0) (t : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ Finset.range t, (∑ j ∈ Finset.range i, a j * q ^ (i - 1 - j)) * q ^ (2 * (t - 1 - i)) =
      ∑ j ∈ Finset.range (t - 1),
        (∑ i ∈ Finset.Ico (j + 1) t, q ^ ((t : ℤ) - 2 - (i : ℤ))) * a j * q ^ (t - 1 - j) := by
  have hpush : ∑ i ∈ Finset.range t,
        (∑ j ∈ Finset.range i, a j * q ^ (i - 1 - j)) * q ^ (2 * (t - 1 - i)) =
      ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range t,
        if j < i then a j * q ^ (i - 1 - j) * q ^ (2 * (t - 1 - i)) else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Finset.sum_mul, ← Finset.sum_filter, show (Finset.range t).filter (· < i) = Finset.range i
        by ext j; simp only [Finset.mem_filter, Finset.mem_range]
           have := Finset.mem_range.1 hi; omega]
  rw [hpush, Finset.sum_comm]
  have htrim : ∑ x ∈ Finset.range t, ∑ y ∈ Finset.range t,
        (if x < y then a x * q ^ (y - 1 - x) * q ^ (2 * (t - 1 - y)) else 0) =
      ∑ j ∈ Finset.range (t - 1), ∑ y ∈ Finset.range t,
        (if j < y then a j * q ^ (y - 1 - j) * q ^ (2 * (t - 1 - y)) else 0) := by
    cases t with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hlast : ∑ y ∈ Finset.range (m + 1),
          (if m < y then a m * q ^ (y - 1 - m) * q ^ (2 * (m - y)) else 0) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by simp [show ¬ m < y by have := Finset.mem_range.1 hy; omega]
      rw [Finset.sum_range_succ _ m, hlast, add_zero]
  rw [htrim]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjt := Finset.mem_range.1 hj
  rw [← Finset.sum_filter, show (Finset.range t).filter (fun y ↦ j < y) = Finset.Ico (j + 1) t by
    ext y; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega,
    Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiIco := Finset.mem_Ico.1 hi
  have hpow : q ^ (i - 1 - j) * q ^ (2 * (t - 1 - i)) =
      q ^ ((t : ℤ) - 2 - (i : ℤ)) * q ^ (t - 1 - j) := by
    rw [← zpow_natCast q (i - 1 - j), ← zpow_natCast q (2 * (t - 1 - i)),
      ← zpow_natCast q (t - 1 - j), ← zpow_add₀ hq, ← zpow_add₀ hq]; congr 1; omega
  calc a j * q ^ (i - 1 - j) * q ^ (2 * (t - 1 - i))
      = a j * (q ^ ((t : ℤ) - 2 - (i : ℤ)) * q ^ (t - 1 - j)) := by rw [← hpow]; ring
    _ = q ^ ((t : ℤ) - 2 - (i : ℤ)) * a j * q ^ (t - 1 - j) := by ring

private lemma double_sum_self_reg_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (t : ℕ)
    {a : ℕ → ℝ} (ha : ∀ j < t - 1, 0 ≤ a j) :
    ∑ i ∈ Finset.range t,
        (∑ j ∈ Finset.range i, a j * (1 - lam) ^ (i - 1 - j)) * (1 - lam) ^ (2 * (t - 1 - i)) ≤
      (1 / lam) * ∑ j ∈ Finset.range (t - 1), a j * (1 - lam) ^ (t - 2 - j) := by
  have hq_pos : 0 < 1 - lam := sub_pos.2 hlam1
  rw [double_sum_self_reg_eq hq_pos.ne' t a, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjt := Finset.mem_range.1 hj; have haj := ha j hjt
  have hfactor : (∑ i ∈ Finset.Ico (j + 1) t, (1 - lam) ^ ((t : ℤ) - 2 - (i : ℤ))) *
        a j * (1 - lam) ^ (t - 1 - j) =
      a j * (1 - lam) ^ (t - 2 - j) * ∑ i ∈ Finset.Ico (j + 1) t, (1 - lam) ^ (t - 1 - i) := by
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiIco := Finset.mem_Ico.1 hi
    have hpow : (1 - lam) ^ ((t : ℤ) - 2 - (i : ℤ)) * (1 - lam) ^ (t - 1 - j) =
        (1 - lam) ^ (t - 2 - j) * (1 - lam) ^ (t - 1 - i) := by
      rw [← zpow_natCast (1 - lam) (t - 1 - j), ← zpow_natCast (1 - lam) (t - 2 - j),
        ← zpow_natCast (1 - lam) (t - 1 - i), ← zpow_add₀ hq_pos.ne', ← zpow_add₀ hq_pos.ne']
      congr 1; omega
    calc (1 - lam) ^ ((t : ℤ) - 2 - (i : ℤ)) * a j * (1 - lam) ^ (t - 1 - j)
        = a j * ((1 - lam) ^ (t - 2 - j) * (1 - lam) ^ (t - 1 - i)) := by rw [← hpow]; ring
      _ = a j * (1 - lam) ^ (t - 2 - j) * (1 - lam) ^ (t - 1 - i) := by ring
  have hbij : ∑ i ∈ Finset.Ico (j + 1) t, (1 - lam) ^ (t - 1 - i) =
      ∑ k ∈ Finset.range (t - 1 - j), (1 - lam) ^ k :=
    Finset.sum_bij (fun i _ ↦ t - 1 - i)
      (fun i hi ↦ Finset.mem_range.2 (by have := Finset.mem_Ico.1 hi; omega))
      (fun i₁ hi₁ i₂ hi₂ _ ↦ by have := Finset.mem_Ico.1 hi₁; have := Finset.mem_Ico.1 hi₂; omega)
      (fun k hk ↦ ⟨t - 1 - k, Finset.mem_Ico.2 (by have := Finset.mem_range.1 hk; omega),
        by have := Finset.mem_range.1 hk; omega⟩) (fun _ _ ↦ rfl)
  rw [hfactor, hbij]
  exact (mul_le_mul_of_nonneg_left (geom_sum_le_inv hlam0 hlam1.le _)
    (mul_nonneg haj (pow_nonneg hq_pos.le _))).trans_eq (by ring)

/-- Self-regulation bound for constant-step proximal stochastic gradient iterates with static
regularizer `r₀`, step size `η ≤ 1 / (2 * L)`, and contraction parameter `lam ∈ (0, (μ - γ) * η]`,
with natural-number exponents `(t - 2 - j)` on the nonnegative squared-noise and gradient-drift
sums. -/
theorem self_regulation_nat_pow [Nontrivial H] {μ L γ η lam : ℝ}
    {f : ℕ → H → H → ℝ} {gradf : ℕ → H → H → H} {r₀ : H → EReal} {g x z : ℕ → H}
    (hrun : IsPSGRun (fun _ ↦ r₀) (fun _ ↦ η) g x) {t : ℕ}
    (hf : ∀ j y, IsSmoothStronglyConvex μ L (f j y) (gradf j y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγμ : γ < μ) (hγ : ∀ j x' y u, ‖gradf j x' u - gradf j y u‖ ≤ γ * ‖x' - y‖)
    (hη : η ≤ 1 / (2 * L)) (hz : ∀ j < t, z j = gradf j (x j) (x j) - g j)
    (hbdd : ∀ j < t, IsGradDriftBdd gradf j t) (hlam : lam ∈ Set.Ioc 0 ((μ - γ) * η)) :
    let μBar := μ - γ; let xBar := eqPoint (f t) r₀
    ∑ i ∈ Finset.range t, ‖x i - xBar‖ ^ 2 * (1 - lam) ^ (2 * (t - 1 - i)) ≤
      ∑ j ∈ Finset.range (t - 1),
        (2 * η * ∑ i ∈ Finset.Ico (j + 1) t, (1 - lam) ^ ((t : ℤ) - 2 - (i : ℤ))) *
          ⟪z j, x j - xBar⟫_ℝ * (1 - lam) ^ (t - 1 - j) +
      (1 / lam) * (1 - lam) ^ ((t : ℤ) - 1) * ‖x 0 - xBar‖ ^ 2 +
      (2 * η ^ 2 / lam) * ∑ j ∈ Finset.range (t - 1), ‖z j‖ ^ 2 * (1 - lam) ^ (t - 2 - j) +
      (η / (μBar * lam)) *
        ∑ j ∈ Finset.range (t - 1), gradDrift gradf j t ^ 2 * (1 - lam) ^ (t - 2 - j) := by
  intro μBar xBar; rcases hlam with ⟨hlam0, hlam_le⟩
  have hL := (hf 0 (x 0)).pos_L; have hμL := (hf 0 (x 0)).mu_le_L
  have hη_pos := hrun.pos_step 0; have hμBar : 0 < μBar := sub_pos.2 hγμ
  have hlam1 : lam < 1 := by
    have h1 : (μ - γ) * η ≤ L * (1 / (2 * L)) := mul_le_mul (by linarith) hη hη_pos.le hL.le
    rw [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL.ne']] at h1; linarith
  have hq_pos : 0 < 1 - lam := sub_pos.2 hlam1
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_sub, zero_add, mul_zero, add_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg hq_pos.le _)) (sq_nonneg _)
  · have hsum_le : ∑ i ∈ Finset.range t, ‖x i - xBar‖ ^ 2 * (1 - lam) ^ (2 * (t - 1 - i)) ≤
        ∑ i ∈ Finset.range t, (((1 - lam) ^ i * ‖x 0 - xBar‖ ^ 2) * (1 - lam) ^ (2 * (t - 1 - i)) +
          2 * η * ((∑ j ∈ Finset.range i, ⟪z j, x j - xBar⟫_ℝ * (1 - lam) ^ (i - 1 - j)) *
            (1 - lam) ^ (2 * (t - 1 - i))) +
          2 * η ^ 2 * ((∑ j ∈ Finset.range i, ‖z j‖ ^ 2 * (1 - lam) ^ (i - 1 - j)) *
            (1 - lam) ^ (2 * (t - 1 - i))) +
          (η / μBar) * ((∑ j ∈ Finset.range i, gradDrift gradf j t ^ 2 * (1 - lam) ^ (i - 1 - j)) *
            (1 - lam) ^ (2 * (t - 1 - i)))) :=
      Finset.sum_le_sum fun i hi ↦ by
        have hm := mul_le_mul_of_nonneg_right
          (iter_sq_dist_self_reg hrun hf hr hγ0 hγμ hγ hη hz hbdd hlam0 hlam_le i
            (Finset.mem_range.1 hi).le) (pow_nonneg hq_pos.le (2 * (t - 1 - i)))
        dsimp only [μBar, xBar] at hm ⊢; linarith
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have hinit : ∑ i ∈ Finset.range t,
          (1 - lam) ^ i * ‖x 0 - xBar‖ ^ 2 * (1 - lam) ^ (2 * (t - 1 - i)) ≤
        (1 / lam) * (1 - lam) ^ ((t : ℤ) - 1) * ‖x 0 - xBar‖ ^ 2 := by
      have hrw : ∑ i ∈ Finset.range t,
            (1 - lam) ^ i * ‖x 0 - xBar‖ ^ 2 * (1 - lam) ^ (2 * (t - 1 - i)) =
          ‖x 0 - xBar‖ ^ 2 * (1 - lam) ^ (t - 1) * ∑ i ∈ range t, (1 - lam) ^ (t - 1 - i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hit := Finset.mem_range.1 hi
        calc (1 - lam) ^ i * ‖x 0 - xBar‖ ^ 2 * (1 - lam) ^ (2 * (t - 1 - i))
            = ‖x 0 - xBar‖ ^ 2 * (1 - lam) ^ (i + 2 * (t - 1 - i)) := by rw [pow_add]; ring
          _ = ‖x 0 - xBar‖ ^ 2 * (1 - lam) ^ ((t - 1) + (t - 1 - i)) := by
                rw [show i + 2 * (t - 1 - i) = (t - 1) + (t - 1 - i) by omega]
          _ = ‖x 0 - xBar‖ ^ 2 * (1 - lam) ^ (t - 1) * (1 - lam) ^ (t - 1 - i) := by
                rw [pow_add]; ring
      rw [hrw, Finset.sum_range_reflect (fun k ↦ (1 - lam) ^ k) t,
        show (t : ℤ) - 1 = ((t - 1 : ℕ) : ℤ) by omega, zpow_natCast]
      exact (mul_le_mul_of_nonneg_left (geom_sum_le_inv hlam0 hlam1.le t)
        (mul_nonneg (sq_nonneg _) (pow_nonneg hq_pos.le _))).trans_eq (by ring)
    have hlin : 2 * η * ∑ i ∈ Finset.range t,
          (∑ j ∈ Finset.range i, ⟪z j, x j - xBar⟫_ℝ * (1 - lam) ^ (i - 1 - j)) *
            (1 - lam) ^ (2 * (t - 1 - i)) =
        ∑ j ∈ Finset.range (t - 1),
          (2 * η * ∑ i ∈ Finset.Ico (j + 1) t, (1 - lam) ^ ((t : ℤ) - 2 - (i : ℤ))) *
            ⟪z j, x j - xBar⟫_ℝ * (1 - lam) ^ (t - 1 - j) := by
      rw [double_sum_self_reg_eq hq_pos.ne' t (fun j ↦ ⟪z j, x j - xBar⟫_ℝ), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hz_bd := mul_le_mul_of_nonneg_left
      (double_sum_self_reg_le hlam0 hlam1 t (a := fun j ↦ ‖z j‖ ^ 2) (fun _ _ ↦ sq_nonneg _))
      (by positivity : 0 ≤ 2 * η ^ 2)
    have hg_bd := mul_le_mul_of_nonneg_left
      (double_sum_self_reg_le hlam0 hlam1 t (a := fun j ↦ gradDrift gradf j t ^ 2)
        (fun _ _ ↦ sq_nonneg _)) (by positivity : 0 ≤ η / μBar)
    linarith [hsum_le, hinit, hlin, hz_bd, hg_bd,
      show 2 * η ^ 2 * ((1 / lam) * ∑ j ∈ Finset.range (t - 1),
          ‖z j‖ ^ 2 * (1 - lam) ^ (t - 2 - j)) =
        (2 * η ^ 2 / lam) * ∑ j ∈ Finset.range (t - 1), ‖z j‖ ^ 2 * (1 - lam) ^ (t - 2 - j) by ring,
      show (η / μBar) * ((1 / lam) * ∑ j ∈ Finset.range (t - 1),
          gradDrift gradf j t ^ 2 * (1 - lam) ^ (t - 2 - j)) =
        (η / (μBar * lam)) * ∑ j ∈ Finset.range (t - 1),
          gradDrift gradf j t ^ 2 * (1 - lam) ^ (t - 2 - j) by ring]

/-- Self-regulation bound for constant-step proximal stochastic gradient iterates with static
regularizer `r₀`, step size `η ≤ 1 / (2 * L)`, and contraction parameter `lam ∈ (0, (μ - γ) * η]`,
stated with integer `zpow` exponents for all horizons `t : ℕ`. -/
theorem self_regulation [Nontrivial H] {μ L γ η lam : ℝ}
    {f : ℕ → H → H → ℝ} {gradf : ℕ → H → H → H} {r₀ : H → EReal} {g x z : ℕ → H}
    (hrun : IsPSGRun (fun _ ↦ r₀) (fun _ ↦ η) g x) {t : ℕ}
    (hf : ∀ j y, IsSmoothStronglyConvex μ L (f j y) (gradf j y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγμ : γ < μ) (hγ : ∀ j x' y u, ‖gradf j x' u - gradf j y u‖ ≤ γ * ‖x' - y‖)
    (hη : η ≤ 1 / (2 * L)) (hz : ∀ j < t, z j = gradf j (x j) (x j) - g j)
    (hbdd : ∀ j < t, IsGradDriftBdd gradf j t) (hlam : lam ∈ Set.Ioc 0 ((μ - γ) * η)) :
    let μBar := μ - γ; let xBar := eqPoint (f t) r₀
    ∑ i ∈ Finset.range t, ‖x i - xBar‖ ^ 2 * (1 - lam) ^ (2 * (t - 1 - i)) ≤
      ∑ j ∈ Finset.range (t - 1),
        (2 * η * ∑ i ∈ Finset.Ico (j + 1) t, (1 - lam) ^ ((t : ℤ) - 2 - (i : ℤ))) *
          ⟪z j, x j - xBar⟫_ℝ * (1 - lam) ^ (t - 1 - j) +
      (1 / lam) * (1 - lam) ^ ((t : ℤ) - 1) * ‖x 0 - xBar‖ ^ 2 +
      (2 * η ^ 2 / lam) *
        ∑ j ∈ Finset.range (t - 1), ‖z j‖ ^ 2 * (1 - lam) ^ ((t : ℤ) - 2 - (j : ℤ)) +
      (η / (μBar * lam)) * ∑ j ∈ Finset.range (t - 1),
        gradDrift gradf j t ^ 2 * (1 - lam) ^ ((t : ℤ) - 2 - (j : ℤ)) := by
  intro μBar xBar
  have hnat := self_regulation_nat_pow hrun hf hr hγ0 hγμ hγ hη hz hbdd hlam; dsimp only at hnat
  have hcongr (a : ℕ → ℝ) : ∑ j ∈ Finset.range (t - 1), a j * (1 - lam) ^ (t - 2 - j) =
      ∑ j ∈ Finset.range (t - 1), a j * (1 - lam) ^ ((t : ℤ) - 2 - (j : ℤ)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_range.1 hj
      rw [show (t : ℤ) - 2 - (j : ℤ) = ((t - 2 - j : ℕ) : ℤ) by omega, zpow_natCast]
  rwa [hcongr (fun j ↦ ‖z j‖ ^ 2), hcongr (fun j ↦ gradDrift gradf j t ^ 2)] at hnat

/-- Range and linear-coefficient bounds for the averaging parameter
`ρHat = (μ - 2 * γ) * η / (2 - μ * η)` when `0 < μ ≤ L`, `0 ≤ γ < μ / 2`, and
`0 < η ≤ 1 / (2 * L)`: `ρHat ∈ (0, (μ - γ) * η]`, `2 / 3 ≤ 1 - ρHat`, and the self-regulation
martingale weights lie in `[0, 3 * η / ρHat]`. -/
theorem self_regulation_coeff_bounds {μ L γ η : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2) (hη_pos : 0 < η) (hη : η ≤ 1 / (2 * L)) (j t : ℕ) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η)
    ρHat ∈ Set.Ioc 0 ((μ - γ) * η) ∧ 2 / 3 ≤ 1 - ρHat ∧
    0 ≤ 2 * η * ∑ i ∈ Finset.Ico (j + 1) t, (1 - ρHat) ^ ((t : ℤ) - 2 - (i : ℤ)) ∧
    2 * η * ∑ i ∈ Finset.Ico (j + 1) t, (1 - ρHat) ^ ((t : ℤ) - 2 - (i : ℤ)) ≤ 3 * η / ρHat := by
  intro μHat ρHat; have hμHat : 0 < μHat := by dsimp only [μHat]; linarith
  have hLη : L * η ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hη hL.le).trans_eq (by field_simp [hL.ne'])
  have hden_ge : 3 / 2 ≤ 2 - μ * η := by nlinarith
  have hden_pos : 0 < 2 - μ * η := by linarith
  have hρ_pos : 0 < ρHat := div_pos (mul_pos hμHat hη_pos) hden_pos
  have hρ_le_μBar : ρHat ≤ (μ - γ) * η := by
    dsimp only [ρHat]; rw [div_le_iff₀ hden_pos]
    have hm1 : μHat * η ≤ (μ - γ) * η :=
      mul_le_mul_of_nonneg_right (by dsimp only [μHat]; linarith) hη_pos.le
    have hm2 : (μ - γ) * η * 1 ≤ (μ - γ) * η * (2 - μ * η) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hη_pos.le)
    linarith
  have hρ_le_third : ρHat ≤ 1 / 3 := by
    dsimp only [ρHat]; rw [div_le_div_iff₀ hden_pos (by norm_num)]
    have : μHat ≤ L := by dsimp only [μHat]; linarith
    nlinarith
  have h1ρ_ge : 2 / 3 ≤ 1 - ρHat := by linarith
  have h1ρ_pos : 0 < 1 - ρHat := by linarith
  refine ⟨⟨hρ_pos, hρ_le_μBar⟩, h1ρ_ge,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ zpow_nonneg h1ρ_pos.le _), ?_⟩
  by_cases hjt : j + 1 < t
  · have hbij : ∑ i ∈ Finset.Ico (j + 1) t, (1 - ρHat) ^ ((t : ℤ) - 2 - (i : ℤ)) =
        ∑ k ∈ Finset.range (t - 1 - j), (1 - ρHat) ^ ((k : ℤ) - 1) :=
      Finset.sum_bij (fun i _ ↦ t - 1 - i)
        (fun i hi ↦ Finset.mem_range.2 (by have := Finset.mem_Ico.1 hi; omega))
        (fun i₁ hi₁ i₂ hi₂ _ ↦ by have := Finset.mem_Ico.1 hi₁; have := Finset.mem_Ico.1 hi₂; omega)
        (fun k hk ↦ ⟨t - 1 - k, Finset.mem_Ico.2 (by have := Finset.mem_range.1 hk; omega),
          by have := Finset.mem_range.1 hk; omega⟩)
        (fun i hi ↦ by have := Finset.mem_Ico.1 hi; congr 1; omega)
    have hfactor : ∑ i ∈ Finset.Ico (j + 1) t, (1 - ρHat) ^ ((t : ℤ) - 2 - (i : ℤ)) =
        (1 - ρHat)⁻¹ * ∑ k ∈ Finset.range (t - 1 - j), (1 - ρHat) ^ k := by
      rw [hbij, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sub_eq_add_neg (k : ℤ) 1, zpow_add₀ h1ρ_pos.ne', zpow_natCast, zpow_neg_one, mul_comm]
    rw [hfactor]
    have hinv_le : (1 - ρHat)⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ h1ρ_pos (by norm_num)]; linarith
    have hprod := mul_le_mul hinv_le (geom_sum_le_inv hρ_pos (by linarith) (t - 1 - j))
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg h1ρ_pos.le _) (by norm_num)
    exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq (by ring)
  · rw [Finset.Ico_eq_empty hjt, Finset.sum_empty, mul_zero]; positivity

end SelfRegulation

/-! ### Sub-Exponential Weighted Sums and High-Probability Remainder Tails -/

section SubexponentialTails

private lemma one_sub_le_prob_of_compl_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Set Ω} {ε : ℝ} (h : P.real Eᶜ ≤ ε) : 1 - ε ≤ P.real E := by
  have hu : (1 : ℝ) ≤ P.real E + P.real Eᶜ := by
    calc (1 : ℝ) = P.real (E ∪ Eᶜ) := by rw [Set.union_compl_self, probReal_univ]
      _ ≤ P.real E + P.real Eᶜ := measureReal_union_le _ _
  linarith

private lemma prob_compl_ge_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S B : Ω → ℝ} {ε : ℝ} (h : P.real {ω | B ω ≤ S ω} ≤ ε) :
    1 - ε ≤ P.real {ω | S ω < B ω} ∧ 1 - ε ≤ P.real {ω | S ω ≤ B ω} := by
  have hc : {ω | S ω < B ω}ᶜ = {ω | B ω ≤ S ω} := by ext ω; simp [not_lt]
  have hlt := one_sub_le_prob_of_compl_le (E := {ω | S ω < B ω}) (hc ▸ h)
  exact ⟨hlt, hlt.trans (measureReal_mono fun _ (h0 : _ < _) ↦ h0.le)⟩

/-- Convexity moment-generating-function bound: any positive linear combination
`∑ i ∈ s, w i * Y i ω` of random variables `Y i` whose one-sided MGFs satisfy
`∫ ω, exp (u * Y i ω) ∂P ≤ exp (u * ν i)` for `0 ≤ u ≤ (ν i)⁻¹` satisfies the same bound with
combined parameter `W = ∑ i ∈ s, w i * ν i`. -/
theorem subexp_mgf_weighted_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {Y : ι → Ω → ℝ} {w ν : ι → ℝ}
    (hw : ∀ i ∈ s, 0 < w i) (hν : ∀ i ∈ s, 0 < ν i)
    (hmgf : ∀ i ∈ s, ∀ u : ℝ, 0 ≤ u → u ≤ (ν i)⁻¹ →
      Integrable (fun ω ↦ Real.exp (u * Y i ω)) P ∧
        ∫ ω, Real.exp (u * Y i ω) ∂P ≤ Real.exp (u * ν i)) :
    let W := ∑ i ∈ s, w i * ν i
    0 < W ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ W⁻¹ →
      Integrable (fun ω ↦ Real.exp (lam * ∑ i ∈ s, w i * Y i ω)) P ∧
        ∫ ω, Real.exp (lam * ∑ i ∈ s, w i * Y i ω) ∂P ≤ Real.exp (lam * W) := by
  intro W; have hW_pos : 0 < W := Finset.sum_pos (fun i hi ↦ mul_pos (hw i hi) (hν i hi)) hs
  refine ⟨hW_pos, fun lam hlam0 hlamW ↦ ?_⟩
  have hlamW_nn : 0 ≤ lam * W := mul_nonneg hlam0 hW_pos.le
  have hlamW_le1 : lam * W ≤ 1 :=
    (mul_le_mul_of_nonneg_right hlamW hW_pos.le).trans_eq (inv_mul_cancel₀ hW_pos.ne')
  let p : ι → ℝ := fun i ↦ w i * ν i / W; let u : ι → ℝ := fun i ↦ lam * W / ν i
  have hp_nn : ∀ i ∈ s, 0 ≤ p i := fun i hi ↦
    div_nonneg (mul_nonneg (hw i hi).le (hν i hi).le) hW_pos.le
  have hp_sum : ∑ i ∈ s, p i = 1 := by simp only [p, ← Finset.sum_div]; exact div_self hW_pos.ne'
  have hu_nn : ∀ i ∈ s, 0 ≤ u i := fun i hi ↦ div_nonneg hlamW_nn (hν i hi).le
  have hu_le : ∀ i ∈ s, u i ≤ (ν i)⁻¹ := fun i hi ↦ by
    rw [← one_div]; exact div_le_div_of_nonneg_right hlamW_le1 (hν i hi).le
  have hjensen : ∀ ω, Real.exp (lam * ∑ i ∈ s, w i * Y i ω) ≤
      ∑ i ∈ s, p i * Real.exp (u i * Y i ω) := fun ω ↦ by
    have hconv := convexOn_exp.map_sum_le (t := s) (w := p) (p := fun i ↦ u i * Y i ω)
      hp_nn hp_sum (fun _ _ ↦ Set.mem_univ _)
    have harg : ∑ i ∈ s, p i • (u i * Y i ω) = lam * ∑ i ∈ s, w i * Y i ω := by
      simp only [smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      dsimp only [p, u]; field_simp [hW_pos.ne', (hν i hi).ne']
    rw [harg] at hconv; simpa only [smul_eq_mul] using hconv
  have hY_aem : ∀ i ∈ s, AEMeasurable (Y i) P := fun i hi ↦ by
    have hint0 := (hmgf i hi (ν i)⁻¹ (inv_pos.2 (hν i hi)).le le_rfl).1
    rw [show Y i = fun ω ↦ ν i * Real.log (Real.exp ((ν i)⁻¹ * Y i ω)) by
      ext ω; rw [Real.log_exp, ← mul_assoc, mul_inv_cancel₀ (hν i hi).ne', one_mul]]
    exact hint0.aemeasurable.log.const_mul (ν i)
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * ∑ i ∈ s, w i * Y i ω)) P :=
    (((Finset.aemeasurable_fun_sum s fun i hi ↦
      (hY_aem i hi).const_mul (w i)).const_mul lam).exp).aestronglyMeasurable
  have hrhs_int : Integrable (fun ω ↦ ∑ i ∈ s, p i * Real.exp (u i * Y i ω)) P :=
    integrable_finsetSum s fun i hi ↦ (hmgf i hi (u i) (hu_nn i hi) (hu_le i hi)).1.const_mul (p i)
  have hlhs_int : Integrable (fun ω ↦ Real.exp (lam * ∑ i ∈ s, w i * Y i ω)) P :=
    hrhs_int.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hjensen ω)
  refine ⟨hlhs_int, ?_⟩
  calc ∫ ω, Real.exp (lam * ∑ i ∈ s, w i * Y i ω) ∂P
      ≤ ∫ ω, ∑ i ∈ s, p i * Real.exp (u i * Y i ω) ∂P := integral_mono hlhs_int hrhs_int hjensen
    _ = ∑ i ∈ s, p i * ∫ ω, Real.exp (u i * Y i ω) ∂P := by
        rw [integral_finsetSum s fun i hi ↦
          (hmgf i hi (u i) (hu_nn i hi) (hu_le i hi)).1.const_mul (p i)]
        exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    _ ≤ ∑ i ∈ s, p i * Real.exp (u i * ν i) := Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (hmgf i hi (u i) (hu_nn i hi) (hu_le i hi)).2 (hp_nn i hi)
    _ = ∑ i ∈ s, p i * Real.exp (lam * W) := Finset.sum_congr rfl fun i hi ↦ by
        rw [show u i * ν i = lam * W by dsimp only [u]; exact div_mul_cancel₀ _ (hν i hi).ne']
    _ = Real.exp (lam * W) := by rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Exponential Markov tail bound: if `0 < W` and `∫ ω, exp (W⁻¹ * S ω) ∂P ≤ exp 1`, then for all
`δ ∈ (0, 1]`, `P.real {ω | W * log (exp 1 / δ) ≤ S ω} ≤ δ` and
`1 - δ ≤ P.real {ω | S ω < W * log (exp 1 / δ)} ≤ P.real {ω | S ω ≤ W * log (exp 1 / δ)}`. -/
theorem prob_le_of_exp_mgf_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Ω → ℝ} {W : ℝ} (hW : 0 < W)
    (hmgf : Integrable (fun ω ↦ Real.exp (W⁻¹ * S ω)) P ∧
      ∫ ω, Real.exp (W⁻¹ * S ω) ∂P ≤ Real.exp 1)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | W * Real.log (Real.exp 1 / δ) ≤ S ω} ≤ δ ∧
      1 - δ ≤ P.real {ω | S ω < W * Real.log (Real.exp 1 / δ)} ∧
      1 - δ ≤ P.real {ω | S ω ≤ W * Real.log (Real.exp 1 / δ)} := by
  rcases hmgf with ⟨hf_int, hf_bd⟩; rcases hδ with ⟨hδ0, _⟩
  let B := W * Real.log (Real.exp 1 / δ); let c := Real.exp 1 / δ
  have hc_pos : 0 < c := div_pos (Real.exp_pos 1) hδ0
  let f : Ω → ℝ := fun ω ↦ Real.exp (W⁻¹ * S ω); let g : Ω → ℝ := hf_int.aemeasurable.mk f
  have hfg : f =ᵐ[P] g := hf_int.aemeasurable.ae_eq_mk
  let Eg : Set Ω := {ω | c ≤ g ω}
  have hEg_meas : MeasurableSet Eg := measurableSet_Ici.preimage hf_int.aemeasurable.measurable_mk
  have hind_le : Eg.indicator (fun _ ↦ c) ≤ᵐ[P] g := by
    filter_upwards [hfg] with ω hω; by_cases hE : ω ∈ Eg
    · simp only [Set.indicator_of_mem hE]; exact hE
    · simp only [Set.indicator_of_notMem hE]; rw [← hω]; exact (Real.exp_pos _).le
  have hmarkov : c * P.real Eg ≤ Real.exp 1 := by
    have hmono := integral_mono_ae ((integrable_const c).indicator hEg_meas)
      (hf_int.congr hfg) hind_le
    rw [integral_indicator_const c hEg_meas, smul_eq_mul, mul_comm,
      integral_congr_ae hfg.symm] at hmono
    exact hmono.trans hf_bd
  have hEg_le : P.real Eg ≤ δ := by
    have hm := mul_le_mul_of_nonneg_left hmarkov (div_nonneg hδ0.le (Real.exp_pos 1).le)
    linarith [hm, show δ / Real.exp 1 * (c * P.real Eg) = P.real Eg by
      dsimp only [c]; field_simp [hδ0.ne', (Real.exp_pos 1).ne'],
      div_mul_cancel₀ δ (Real.exp_pos 1).ne']
  have hsub : {ω | B ≤ S ω} ⊆ Eg ∪ {ω | f ω ≠ g ω} := fun ω hω ↦ by
    have hexpB : Real.exp (W⁻¹ * B) = c := by
      dsimp only [B, c]; rw [inv_mul_cancel_left₀ hW.ne', Real.exp_log hc_pos]
    have hcf : c ≤ f ω := hexpB ▸ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω (inv_pos.2 hW).le)
    exact if heq : f ω = g ω then Or.inl (show c ≤ g ω from heq ▸ hcf) else Or.inr heq
  have hnull : P.real {ω | f ω ≠ g ω} = 0 := by simp [measureReal_def, ae_iff.1 hfg]
  have htail : P.real {ω | B ≤ S ω} ≤ δ :=
    ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      (by rw [hnull, add_zero]; exact hEg_le)
  exact ⟨htail, prob_compl_ge_of_le (B := fun _ ↦ B) htail⟩

private lemma integral_exp_norm_sq_le_one {Ω H : Type*} {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {X : Ω → H} {σ : ℝ} (hX : AEMeasurable (fun ω ↦ ‖X ω‖) P)
    (h : ProbabilityTheory.HasCondSubWeibullTail m (fun ω ↦ ‖X ω‖) P 2 (σ / Real.sqrt 2) 2)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ (6 * σ ^ 2)⁻¹) :
    Integrable (fun ω ↦ Real.exp (lam * ‖X ω‖ ^ 2)) P ∧
      ∫ ω, Real.exp (lam * ‖X ω‖ ^ 2) ∂P ≤ Real.exp (lam * (6 * σ ^ 2)) := by
  have hint := integrable_exp_norm_sq hm hX h hlam0 hlam1
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    hint.aestronglyMeasurable]
  have hset := setLIntegral_exp_norm_sq_le hm hX h hlam0 hlam1 MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ, mul_one] at hset
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hset).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

private lemma one_le_log_exp_one_div {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ Real.log (Real.exp 1 / δ) := by
  have hge : Real.exp 1 ≤ Real.exp 1 / δ := by
    simpa only [div_one] using div_le_div_of_nonneg_left (Real.exp_pos 1).le hδ0 hδ1
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hge

/-- Sub-exponential tail bound for geometrically weighted squared noise sums
`∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i)` under conditional norm
sub-Gaussian tails with respect to sub-`σ`-algebras `m i ≤ mΩ`. -/
theorem sq_noise_tail {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ → MeasurableSpace Ω} {z : ℕ → Ω → H}
    {σ ρHat : ℝ} {n : ℕ} (hm : ∀ i ≤ n, m i ≤ mΩ)
    (hz : ∀ i ≤ n, Measurable (fun ω ↦ ‖z i ω‖)) (hσ : 0 < σ) (hρ0 : 0 < ρHat) (hρ1 : ρHat < 1)
    (htail : ∀ i ≤ n, ∀ τ : ℝ, 0 < τ → P[{ω | τ ≤ ‖z i ω‖}.indicator (fun _ ↦ (1 : ℝ)) | m i] ≤ᵐ[P]
      fun _ ↦ 2 * Real.exp (-2 * τ ^ 2 / σ ^ 2))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | (6 * σ ^ 2 / ρHat) * Real.log (Real.exp 1 / δ) ≤
        ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i)} ≤ δ ∧
      1 - δ ≤ P.real {ω | ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i) ≤
        (6 * σ ^ 2 / ρHat) * Real.log (Real.exp 1 / δ)} ∧
      P.real {ω | ((6 * σ) ^ 2 / ρHat) * Real.log (Real.exp 1 / δ) ≤
        ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i)} ≤ δ ∧
      1 - δ ≤ P.real {ω | ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i) ≤
        ((6 * σ) ^ 2 / ρHat) * Real.log (Real.exp 1 / δ)} := by
  have h1ρ : 0 < 1 - ρHat := sub_pos.2 hρ1
  rcases subexp_mgf_weighted_sum (P := P) ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩
    (Y := fun i ω ↦ ‖z i ω‖ ^ 2) (w := fun i ↦ (1 - ρHat) ^ (n - i)) (ν := fun _ ↦ 6 * σ ^ 2)
    (fun _ _ ↦ pow_pos h1ρ _) (fun _ _ ↦ by positivity) (fun i hi u hu0 hu1 ↦ by
      have hin := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      exact integral_exp_norm_sq_le_one (hm i hin) (hz i hin).aemeasurable
        (hasCondSubWeibullTail_norm_of_condExp_indicator_le (hm i hin) (hz i hin) hσ (htail i hin))
        hu0 hu1) with ⟨hW_pos, hmgf_W⟩
  set W := ∑ i ∈ Finset.range (n + 1), (1 - ρHat) ^ (n - i) * (6 * σ ^ 2)
  set W₁ := 6 * σ ^ 2 / ρHat; have hW₁_pos : 0 < W₁ := by positivity
  have hW_le : W ≤ W₁ := by
    calc W = (∑ k ∈ Finset.range (n + 1), (1 - ρHat) ^ k) * (6 * σ ^ 2) := by
          dsimp only [W]
          rw [← Finset.sum_mul, ← Finset.sum_range_reflect (fun k ↦ (1 - ρHat) ^ k) (n + 1)]; rfl
      _ ≤ (1 / ρHat) * (6 * σ ^ 2) :=
          mul_le_mul_of_nonneg_right (geom_sum_le_inv hρ0 hρ1.le (n + 1)) (by positivity)
      _ = W₁ := by dsimp only [W₁]; ring
  have hpair := hmgf_W W₁⁻¹ (inv_pos.2 hW₁_pos).le (inv_anti₀ hW_pos hW_le)
  simp_rw [show ∀ ω, (∑ i ∈ Finset.range (n + 1), (1 - ρHat) ^ (n - i) * ‖z i ω‖ ^ 2) =
    ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i) from fun _ ↦
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _] at hpair
  have hexp_le : Real.exp (W₁⁻¹ * W) ≤ Real.exp 1 := Real.exp_le_exp.2
    ((mul_le_mul_of_nonneg_left hW_le (by positivity)).trans_eq (inv_mul_cancel₀ hW₁_pos.ne'))
  have hprob := prob_le_of_exp_mgf_le hW₁_pos ⟨hpair.1, hpair.2.trans hexp_le⟩ hδ
  have hB_le : W₁ * Real.log (Real.exp 1 / δ) ≤ ((6 * σ) ^ 2 / ρHat) * Real.log (Real.exp 1 / δ) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg σ]) hρ0.le)
      (zero_le_one.trans (one_le_log_exp_one_div hδ.1 hδ.2))
  exact ⟨hprob.1, hprob.2.2, (measureReal_mono fun _ h ↦ hB_le.trans h).trans hprob.1,
    hprob.2.2.trans (measureReal_mono fun _ h ↦ h.trans hB_le)⟩

/-- Sub-exponential tail bound for weighted squared noise sums under `HasFuncGapSubgaussian` at
any index `n < t`. -/
theorem sq_noise_tail_of_funcGapSubgaussian {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {gradf : Ω → ℕ → H → H → H}
    {z xBar : ℕ → Ω → H} {μHat ΔBar σ ρHat : ℝ} {n t : ℕ} (hnt : n < t)
    (hxBar_meas : Measurable (xBar t)) (hz : ∀ i ≤ n, Measurable (fun ω ↦ ‖z i ω‖))
    (hgap : HasFuncGapSubgaussian P ℱ gradf z xBar μHat ΔBar σ) (hρ0 : 0 < ρHat) (hρ1 : ρHat < 1)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | (6 * σ ^ 2 / ρHat) * Real.log (Real.exp 1 / δ) ≤
        ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i)} ≤ δ ∧
      1 - δ ≤ P.real {ω | ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i) ≤
        (6 * σ ^ 2 / ρHat) * Real.log (Real.exp 1 / δ)} ∧
      P.real {ω | ((6 * σ) ^ 2 / ρHat) * Real.log (Real.exp 1 / δ) ≤
        ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i)} ≤ δ ∧
      1 - δ ≤ P.real {ω | ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i) ≤
        ((6 * σ) ^ 2 / ρHat) * Real.log (Real.exp 1 / δ)} :=
  sq_noise_tail (m := fun i ↦ futSigma mΩ ℱ xBar i t) (fun _ _ ↦ futSigma_le hxBar_meas) hz
    hgap.2.2.1 hρ0 hρ1 (fun i hi ↦ (hgap.2.2.2.2.2 i t (lt_of_le_of_lt hi hnt)).2.2) hδ

/-- Sub-exponential tail bound for weighted squared noise sums under `HasSubgaussianDriftNoise`
for all `n : ℕ`. -/
theorem sq_noise_tail_of_subgaussianDriftNoise {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {xBar z : ℕ → Ω → H} {ΔBar σ ρHat : ℝ} {n : ℕ} (hz : ∀ i ≤ n, Measurable (fun ω ↦ ‖z i ω‖))
    (hsubg : HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ) (hρ0 : 0 < ρHat) (hρ1 : ρHat < 1)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | (6 * σ ^ 2 / ρHat) * Real.log (Real.exp 1 / δ) ≤
        ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i)} ≤ δ ∧
      1 - δ ≤ P.real {ω | ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i) ≤
        (6 * σ ^ 2 / ρHat) * Real.log (Real.exp 1 / δ)} ∧
      P.real {ω | ((6 * σ) ^ 2 / ρHat) * Real.log (Real.exp 1 / δ) ≤
        ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i)} ≤ δ ∧
      1 - δ ≤ P.real {ω | ∑ i ∈ Finset.range (n + 1), ‖z i ω‖ ^ 2 * (1 - ρHat) ^ (n - i) ≤
        ((6 * σ) ^ 2 / ρHat) * Real.log (Real.exp 1 / δ)} :=
  sq_noise_tail (m := fun i ↦ ℱ i) (fun i _ ↦ ℱ.le i) hz hsubg.2.1 hρ0 hρ1
    (fun i _ ↦ hsubg.2.2.2 i) hδ

private lemma sum_range_sub_sq_mul_one_sub_pow_le' {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (t : ℕ) :
    ∑ i ∈ Finset.range t, ((t : ℝ) - (i : ℝ)) ^ 2 * (1 - r) ^ (t - 1 - i) ≤ (2 - r) / r ^ 3 := by
  have hcongr : ∑ i ∈ Finset.range t, ((t : ℝ) - (i : ℝ)) ^ 2 * (1 - r) ^ (t - 1 - i) =
      ∑ i ∈ Finset.range t, (((t - 1 - i : ℕ) : ℝ) + 1) ^ 2 * (1 - r) ^ (t - 1 - i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hR : ((t - 1 - i : ℕ) : ℝ) + 1 + (i : ℝ) = (t : ℝ) := by
        exact_mod_cast (by have := Finset.mem_range.1 hi; omega : t - 1 - i + 1 + i = t)
      rw [show ((t - 1 - i : ℕ) : ℝ) + 1 = (t : ℝ) - (i : ℝ) by linarith]
  rw [hcongr, Finset.sum_range_reflect (fun k ↦ ((k : ℝ) + 1) ^ 2 * (1 - r) ^ k) t]
  have hid : ∀ n : ℕ, r ^ 3 * (∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2 * (1 - r) ^ k) +
      (1 - r) ^ n * (2 - r + 2 * r * (n : ℝ) + r ^ 2 * (n : ℝ) ^ 2) = 2 - r := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, Nat.cast_succ, pow_succ (1 - r), mul_add]
        linarith [show r ^ 3 * (((n : ℝ) + 1) ^ 2 * (1 - r) ^ n) +
          (1 - r) ^ n * (1 - r) * (2 - r + 2 * r * ((n : ℝ) + 1) + r ^ 2 * ((n : ℝ) + 1) ^ 2) =
          (1 - r) ^ n * (2 - r + 2 * r * (n : ℝ) + r ^ 2 * (n : ℝ) ^ 2) by ring]
  have h2r : 0 ≤ 2 - r := by linarith
  have htail : 0 ≤ (1 - r) ^ t * (2 - r + 2 * r * (t : ℝ) + r ^ 2 * (t : ℝ) ^ 2) :=
    mul_nonneg (pow_nonneg (sub_nonneg.2 hr1) t) (by positivity)
  exact (le_div_iff₀' (pow_pos hr0 3)).2 (by linarith [hid t])

/-- Sub-exponential tail bound for geometrically weighted squared gradient-drift sums
`∑ i ∈ Finset.range (n + 1), gradDrift (gradf ω) i t ^ 2 * (1 - ρHat) ^ (n - i)` for `n < t`. -/
theorem func_gap_tail {Ω H : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    {P : Measure Ω} [IsProbabilityMeasure P] {gradf : Ω → ℕ → H → H → H}
    {μHat ΔBar ρHat : ℝ} {n t : ℕ} (hnt : n < t) (hμHat : 0 < μHat) (hΔ : 0 < ΔBar)
    (hρ0 : 0 < ρHat) (hρ1 : ρHat < 1)
    (hdrift : ∀ i ≤ n, ∀ s : ℝ, 0 ≤ s → s ≤ ((μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * gradDrift (gradf ω) i t ^ 2)) P ∧
        ∫ ω, Real.exp (s * gradDrift (gradf ω) i t ^ 2) ∂P ≤
          Real.exp (s * (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    let B := (2 * (μHat * ΔBar) ^ 2 / (ρHat ^ 3 * (1 - ρHat) ^ (t - 1 - n))) *
      Real.log (Real.exp 1 / δ)
    P.real {ω | B ≤
        ∑ i ∈ Finset.range (n + 1), gradDrift (gradf ω) i t ^ 2 * (1 - ρHat) ^ (n - i)} ≤ δ ∧
      1 - δ ≤ P.real {ω |
        ∑ i ∈ Finset.range (n + 1), gradDrift (gradf ω) i t ^ 2 * (1 - ρHat) ^ (n - i) ≤ B} := by
  intro B; have h1ρ : 0 < 1 - ρHat := sub_pos.2 hρ1
  rcases subexp_mgf_weighted_sum (P := P) ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩
    (Y := fun i ω ↦ gradDrift (gradf ω) i t ^ 2) (w := fun i ↦ (1 - ρHat) ^ (n - i))
    (ν := fun i ↦ (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2) (fun _ _ ↦ pow_pos h1ρ _)
    (fun i hi ↦ by
      have : 0 < (t : ℝ) - (i : ℝ) := sub_pos.2
        (Nat.cast_lt.2 (lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hnt))
      positivity)
    (fun i hi ↦ hdrift i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) with ⟨hW_pos, hmgf_W⟩
  set W := ∑ i ∈ range (n + 1), (1 - ρHat) ^ (n - i) * (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2
  set W₁ := 2 * (μHat * ΔBar) ^ 2 / (ρHat ^ 3 * (1 - ρHat) ^ (t - 1 - n))
  have hW₁_pos : 0 < W₁ := by positivity
  have hW_le : W ≤ W₁ := by
    rw [le_div_iff₀ (mul_pos (pow_pos hρ0 3) (pow_pos h1ρ (t - 1 - n)))]
    have hmul_pow : W * (1 - ρHat) ^ (t - 1 - n) = (μHat * ΔBar) ^ 2 *
        ∑ i ∈ Finset.range (n + 1), ((t : ℝ) - (i : ℝ)) ^ 2 * (1 - ρHat) ^ (t - 1 - i) := by
      simp only [W, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      calc (1 - ρHat) ^ (n - i) * (μHat * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2 * (1 - ρHat) ^ (t - 1 - n)
          = (μHat * ΔBar) ^ 2 * ((t : ℝ) - (i : ℝ)) ^ 2 *
              ((1 - ρHat) ^ ((n - i) + (t - 1 - n))) := by rw [pow_add]; ring
        _ = (μHat * ΔBar) ^ 2 * (((t : ℝ) - (i : ℝ)) ^ 2 * (1 - ρHat) ^ (t - 1 - i)) := by
              rw [show (n - i) + (t - 1 - n) = t - 1 - i by omega]; ring
    have hfull := ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_of_lt hnt))
      fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg h1ρ.le _)).trans
      (sum_range_sub_sq_mul_one_sub_pow_le' hρ0 hρ1.le t)).trans
      (div_le_div_of_nonneg_right (by linarith : 2 - ρHat ≤ 2) (pow_nonneg hρ0.le 3))
    have hm := mul_le_mul_of_nonneg_left hfull (sq_nonneg (μHat * ΔBar)); rw [← hmul_pow] at hm
    have hm2 := mul_le_mul_of_nonneg_right hm (pow_nonneg hρ0.le 3)
    linarith [hm2, show (μHat * ΔBar) ^ 2 * (2 / ρHat ^ 3) * ρHat ^ 3 = 2 * (μHat * ΔBar) ^ 2 by
      field_simp [hρ0.ne'], show W * (1 - ρHat) ^ (t - 1 - n) * ρHat ^ 3 =
        W * (ρHat ^ 3 * (1 - ρHat) ^ (t - 1 - n)) by ring]
  have hpair := hmgf_W W₁⁻¹ (inv_pos.2 hW₁_pos).le (inv_anti₀ hW_pos hW_le)
  simp_rw [show ∀ ω, (∑ i ∈ Finset.range (n + 1),
      (1 - ρHat) ^ (n - i) * gradDrift (gradf ω) i t ^ 2) =
    ∑ i ∈ Finset.range (n + 1), gradDrift (gradf ω) i t ^ 2 * (1 - ρHat) ^ (n - i) from fun _ ↦
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _] at hpair
  have hexp_le : Real.exp (W₁⁻¹ * W) ≤ Real.exp 1 := Real.exp_le_exp.2
    ((mul_le_mul_of_nonneg_left hW_le (by positivity)).trans_eq (inv_mul_cancel₀ hW₁_pos.ne'))
  have hprob := prob_le_of_exp_mgf_le hW₁_pos ⟨hpair.1, hpair.2.trans hexp_le⟩ hδ
  exact ⟨hprob.1, hprob.2.2⟩

/-- High-probability bound on the initial equilibrium shift `‖x₀ ω - xBar t ω‖ ^ 2` for arbitrary
random initial points `x₀, xBar 0` (without assuming `ℱ 0 = ⊥`) and all horizons `t : ℕ`. -/
theorem initial_drift_sq_tail {Ω H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ L γ μHat ΔBar : ℝ} {f : Ω → ℕ → H → H → ℝ}
    {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal} {x₀ : Ω → H} {xBar : ℕ → Ω → H} {t : ℕ}
    (hf : ∀ ω k y, IsSmoothStronglyConvex μ L (f ω k y) (gradf ω k y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγlip : ∀ ω k x' y u, ‖gradf ω k x' u - gradf ω k y u‖ ≤ γ * ‖x' - y‖)
    (hμHat_pos : 0 < μHat) (hμHat_le : μHat ≤ μ - γ) (hΔ : 0 < ΔBar)
    (hxBar0 : ∀ ω, xBar 0 ω = eqPoint (f ω 0) r₀) (hxBart : ∀ ω, xBar t ω = eqPoint (f ω t) r₀)
    (hbdd : 0 < t → ∀ ω, IsGradDriftBdd (gradf ω) 0 t)
    (hdrift : 0 < t → ∀ s : ℝ, 0 ≤ s → s ≤ ((μHat * ΔBar * (t : ℝ)) ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * gradDrift (gradf ω) 0 t ^ 2)) P ∧
        ∫ ω, Real.exp (s * gradDrift (gradf ω) 0 t ^ 2) ∂P ≤
          Real.exp (s * (μHat * ΔBar * (t : ℝ)) ^ 2))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | 2 * (‖x₀ ω - xBar 0 ω‖ ^ 2 + ΔBar ^ 2 * (t : ℝ) ^ 2) *
        Real.log (Real.exp 1 / δ) < ‖x₀ ω - xBar t ω‖ ^ 2} ≤ δ ∧
      1 - δ ≤ P.real {ω | ‖x₀ ω - xBar t ω‖ ^ 2 ≤
        2 * (‖x₀ ω - xBar 0 ω‖ ^ 2 + ΔBar ^ 2 * (t : ℝ) ^ 2) * Real.log (Real.exp 1 / δ)} := by
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / δ) := one_le_log_exp_one_div hδ.1 hδ.2
  let E : Set Ω := {ω | ‖x₀ ω - xBar t ω‖ ^ 2 ≤
    2 * (‖x₀ ω - xBar 0 ω‖ ^ 2 + ΔBar ^ 2 * (t : ℝ) ^ 2) * Real.log (Real.exp 1 / δ)}
  have hEc_le : P.real Eᶜ ≤ δ := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [show Eᶜ = ∅ by
        ext ω; simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_empty_iff_false,
          iff_false, not_lt, Nat.cast_zero, sq (0 : ℝ), mul_zero, add_zero]
        nlinarith [sq_nonneg ‖x₀ ω - xBar 0 ω‖, hlog_ge1], measureReal_empty]
      exact hδ.1.le
    · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 ht
      let W := (μHat * ΔBar * (t : ℝ)) ^ 2; have hW_pos : 0 < W := by positivity
      have hpair := hdrift ht W⁻¹ (inv_pos.2 hW_pos).le le_rfl
      rw [inv_mul_cancel₀ hW_pos.ne'] at hpair
      refine (measureReal_mono fun ω hω ↦ ?_).trans (prob_le_of_exp_mgf_le hW_pos hpair hδ).1
      simp only [E, mem_compl_iff, mem_ofPred_eq, not_le] at hω; simp only [mem_ofPred_eq]
      have hsq_tri : ‖x₀ ω - xBar t ω‖ ^ 2 ≤
          2 * ‖x₀ ω - xBar 0 ω‖ ^ 2 + 2 * ‖xBar 0 ω - xBar t ω‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le_norm_sub_add_norm_sub (x₀ ω) (xBar 0 ω) (xBar t ω)) 2
        nlinarith [sq_nonneg (‖x₀ ω - xBar 0 ω‖ - ‖xBar 0 ω - xBar t ω‖)]
      have hstab : μHat * ‖xBar 0 ω - xBar t ω‖ ≤ gradDrift (gradf ω) 0 t := by
        have h1 := mul_norm_eqPoint_sub_le_gradDrift (hf ω) hr hγ0 hγμ (hγlip ω) (hbdd ht ω)
        rw [← hxBar0 ω, ← hxBart ω] at h1
        exact (mul_le_mul_of_nonneg_right hμHat_le (norm_nonneg _)).trans h1
      have hstab_sq : ‖xBar 0 ω - xBar t ω‖ ^ 2 ≤ gradDrift (gradf ω) 0 t ^ 2 / μHat ^ 2 := by
        simpa only [div_pow] using
          pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀' hμHat_pos).2 hstab) 2
      have hm := mul_lt_mul_of_pos_left
        (by nlinarith [sq_nonneg ‖x₀ ω - xBar 0 ω‖, hlog_ge1] :
          2 * ΔBar ^ 2 * (t : ℝ) ^ 2 * Real.log (Real.exp 1 / δ) <
            2 * (gradDrift (gradf ω) 0 t ^ 2 / μHat ^ 2)) (by positivity : 0 < μHat ^ 2 / 2)
      linarith [hm, show μHat ^ 2 / 2 * (2 * ΔBar ^ 2 * (t : ℝ) ^ 2 * Real.log (Real.exp 1 / δ)) =
        W * Real.log (Real.exp 1 / δ) by dsimp only [W]; ring,
        show μHat ^ 2 / 2 * (2 * (gradDrift (gradf ω) 0 t ^ 2 / μHat ^ 2)) =
          gradDrift (gradf ω) 0 t ^ 2 by field_simp [hμHat_pos.ne']]
  have hEc_eq : Eᶜ = {ω | 2 * (‖x₀ ω - xBar 0 ω‖ ^ 2 + ΔBar ^ 2 * (t : ℝ) ^ 2) *
      Real.log (Real.exp 1 / δ) < ‖x₀ ω - xBar t ω‖ ^ 2} := by ext ω; simp [E, not_le]
  exact ⟨hEc_eq ▸ hEc_le, one_sub_le_prob_of_compl_le hEc_le⟩

end SubexponentialTails

/-! ### Generalized Freedman Tail Bound with `ℱ 0`-Measurable Random Scales -/

section FreedmanRandomScale

/-- Generalized Freedman tail bound allowing `ℱ 0`-measurable random remainder `β` and random
threshold `τ`, together with random `ℱ 0`-measurable conditional-MGF multipliers `u : Ω → ℝ`. -/
theorem freedman_consequence_lintegral_of_measurable_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {D V : ℕ → Ω → ℝ} {α : ℕ → ℝ} {β τ : Ω → ℝ} {δ c₀ : ℝ}
    (hD_meas : ∀ i ≤ n, Measurable[ℱ (i + 1)] (D i))
    (hV_nn : ∀ i ≤ n, ∀ ω, 0 ≤ V i ω) (hV_meas : ∀ i ≤ n, Measurable[ℱ i] (V i))
    (hMGF : ∀ i ≤ n, ∀ u : Ω → ℝ, Measurable[ℱ 0] u → (∀ ω, 0 ≤ u ω) →
      ∀ s : Set Ω, MeasurableSet[ℱ i] s → ∫⁻ ω in s, ENNReal.ofReal (Real.exp (u ω * D i ω)) ∂P ≤
        ∫⁻ ω in s, ENNReal.ofReal (Real.exp (u ω ^ 2 * V i ω / 2)) ∂P)
    (hα_nn : ∀ i ≤ n, 0 ≤ α i) (hβ_meas : Measurable[ℱ 0] β) (hβ_nn : ∀ ω, 0 ≤ β ω)
    (hτ_meas : Measurable[ℱ 0] τ) (hτ_pos : ∀ ω, 0 < τ ω)
    (hE : 1 - δ ≤ P.real
      {ω | ∑ i ∈ Finset.range (n + 1), V i ω ≤ ∑ i ∈ Finset.range (n + 1), α i * D i ω + β ω})
    (hc₀ : ∀ ω, let αMax := (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩ α
      c₀ ≤ τ ω / (4 * αMax + 8 * β ω / τ ω)) :
    P.real {ω | τ ω ≤ ∑ i ∈ Finset.range (n + 1), D i ω} ≤ δ + Real.exp (-c₀) := by
  set αMax := (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩ α
  set A : Set Ω := {ω | τ ω ≤ ∑ i ∈ Finset.range (n + 1), D i ω}
  set E : Set Ω :=
    {ω | ∑ i ∈ Finset.range (n + 1), V i ω ≤ ∑ i ∈ Finset.range (n + 1), α i * D i ω + β ω}
  have hαMax_nn : 0 ≤ αMax :=
    (hα_nn 0 (Nat.zero_le n)).trans (Finset.le_sup' α (Finset.mem_range.2 (Nat.succ_pos n)))
  have hδ_nn : 0 ≤ δ := by linarith [measureReal_le_one (μ := P) (s := E)]
  by_cases hzero : ∃ ω, 4 * αMax + 8 * β ω / τ ω = 0
  · obtain ⟨ω₀, hω₀⟩ := hzero
    have hc₀_le : c₀ ≤ 0 := by have h0 := hc₀ ω₀; dsimp only at h0; rwa [hω₀, div_zero] at h0
    exact measureReal_le_one.trans (by linarith [Real.one_le_exp (by linarith : 0 ≤ -c₀)])
  · push Not at hzero
    have hden_pos : ∀ ω, 0 < 4 * αMax + 8 * β ω / τ ω := fun ω ↦ lt_of_le_of_ne
      (add_nonneg (by positivity) (div_nonneg (mul_nonneg (by norm_num) (hβ_nn ω)) (hτ_pos ω).le))
      (hzero ω).symm
    let M : Ω → ℝ := fun ω ↦ 2 * αMax + 4 * β ω / τ ω
    have hden_eq : ∀ ω, 4 * αMax + 8 * β ω / τ ω = 2 * M ω := fun ω ↦ by dsimp only [M]; ring
    have hM_pos : ∀ ω, 0 < M ω := fun ω ↦ by linarith [hden_pos ω, hden_eq ω]
    let r : Ω → ℝ := fun ω ↦ 1 / M ω; let s : Ω → ℝ := fun ω ↦ 2 * r ω ^ 2
    let lam : ℕ → Ω → ℝ := fun i ω ↦ r ω + s ω * α i
    have hr_pos : ∀ ω, 0 < r ω := fun ω ↦ one_div_pos.2 (hM_pos ω)
    have hs_pos : ∀ ω, 0 < s ω := fun ω ↦ mul_pos two_pos (sq_pos_of_pos (hr_pos ω))
    have hlam_nn : ∀ i ≤ n, ∀ ω, 0 ≤ lam i ω := fun i hi ω ↦
      add_nonneg (hr_pos ω).le (mul_nonneg (hs_pos ω).le (hα_nn i hi))
    have hrs_meas : Measurable[ℱ 0] s ∧ ∀ i, Measurable[ℱ 0] (lam i) := by
      let _ : MeasurableSpace Ω := ℱ 0
      have hM : Measurable M := measurable_const.add ((measurable_const.mul hβ_meas).div hτ_meas)
      have hr : Measurable r := measurable_const.div hM
      have hs : Measurable s := measurable_const.mul (hr.pow_const 2)
      exact ⟨hs, fun _ ↦ hr.add (hs.mul measurable_const)⟩
    have hlam_sq : ∀ i ≤ n, ∀ ω, lam i ω ^ 2 / 2 ≤ s ω := fun i hi ω ↦ by
      have hα_le : α i ≤ αMax := Finset.le_sup' α (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      have h2rα : 2 * r ω * α i ≤ 1 := by
        rw [show 2 * r ω * α i = (2 * α i) / M ω by dsimp only [r]; ring, div_le_one (hM_pos ω)]
        change 2 * α i ≤ 2 * αMax + 4 * β ω / τ ω
        linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hβ_nn ω)) (hτ_pos ω).le]
      have hlam_le : lam i ω ≤ 2 * r ω := by dsimp only [lam, s]; nlinarith [hr_pos ω]
      have hsq := sq_le_sq' (by linarith [hlam_nn i hi ω, hr_pos ω]) hlam_le
      dsimp only [s]; linarith
    let Z : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
      ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range k, (lam i ω * D i ω - s ω * V i ω)))
    have hZ_meas : ∀ k ≤ n + 1, Measurable[ℱ k] (Z k) := fun k _ ↦ by
      let _ : MeasurableSpace Ω := ℱ k
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (Finset.measurable_sum (Finset.range k) fun i hi ↦ ?_))
      have hik := Finset.mem_range.1 hi
      exact (((hrs_meas.2 i).mono (ℱ.mono (Nat.zero_le k)) le_rfl).mul
        ((hD_meas i (by omega)).mono (ℱ.mono (by omega)) le_rfl)).sub
        ((hrs_meas.1.mono (ℱ.mono (Nat.zero_le k)) le_rfl).mul
          ((hV_meas i (by omega)).mono (ℱ.mono (by omega)) le_rfl))
    have hZ_int : ∀ k ≤ n + 1, ∫⁻ ω, Z k ω ∂P ≤ 1 := fun k hk ↦ by
      induction k with
      | zero => simp [Z]
      | succ k ih =>
          have hk_le_n : k ≤ n := Nat.lt_succ_iff.1 hk
          let W : Ω → ℝ≥0∞ := fun ω ↦ Z k ω * ENNReal.ofReal (Real.exp (-s ω * V k ω))
          have hW_meas : Measurable[ℱ k] W := by
            let _ : MeasurableSpace Ω := ℱ k
            exact (hZ_meas k (Nat.le_succ_of_le hk_le_n)).mul (ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp
                ((hrs_meas.1.mono (ℱ.mono (Nat.zero_le k)) le_rfl).neg.mul (hV_meas k hk_le_n))))
          let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (lam k ω * D k ω))
          let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (lam k ω ^ 2 * V k ω / 2))
          have hf_meas : Measurable f := ENNReal.measurable_ofReal.comp
            (Real.continuous_exp.measurable.comp (((hrs_meas.2 k).mono (ℱ.le 0) le_rfl).mul
              ((hD_meas k hk_le_n).mono (ℱ.le (k + 1)) le_rfl)))
          have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp
            (Real.continuous_exp.measurable.comp ((((hrs_meas.2 k).mono (ℱ.le 0) le_rfl).pow_const
              2).mul ((hV_meas k hk_le_n).mono (ℱ.le k) le_rfl) |>.div_const 2))
          have hZ_eq : ∀ ω, Z (k + 1) ω = W ω * f ω := fun ω ↦ by
            simp only [Z, W, f, Finset.sum_range_succ,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
          have hstep : ∫⁻ ω, Z (k + 1) ω ∂P ≤ ∫⁻ ω, W ω * g ω ∂P := by
            simp_rw [hZ_eq]
            exact lintegral_mul_le_of_setLIntegral_le (ℱ.le k) hW_meas hf_meas.aemeasurable
              hg_meas.aemeasurable (hMGF k hk_le_n (lam k) (hrs_meas.2 k) (hlam_nn k hk_le_n))
          have hWg_le : ∀ ω, W ω * g ω ≤ Z k ω := fun ω ↦ by
            simp only [W, g]
            rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            have hexp_le : Real.exp (-s ω * V k ω + lam k ω ^ 2 * V k ω / 2) ≤ 1 :=
              Real.exp_le_one_iff.2 <| by
                linarith [mul_nonpos_of_nonpos_of_nonneg
                  (by linarith [hlam_sq k hk_le_n ω] : -s ω + lam k ω ^ 2 / 2 ≤ 0)
                  (hV_nn k hk_le_n ω)]
            calc Z k ω * ENNReal.ofReal (Real.exp (-s ω * V k ω + lam k ω ^ 2 * V k ω / 2))
                ≤ Z k ω * ENNReal.ofReal 1 := by gcongr
              _ = Z k ω := by simp
          exact hstep.trans ((lintegral_mono hWg_le).trans (ih (Nat.le_succ_of_le hk_le_n)))
    have hA_meas : MeasurableSet A := measurableSet_le (hτ_meas.mono (ℱ.le 0) le_rfl)
      (Finset.measurable_sum _ fun i hi ↦
        (hD_meas i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).mono (ℱ.le (i + 1)) le_rfl)
    have hE_meas : MeasurableSet E := measurableSet_le
      (Finset.measurable_sum _ fun i hi ↦
        (hV_meas i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).mono (ℱ.le i) le_rfl)
      ((Finset.measurable_sum _ fun i hi ↦ measurable_const.mul
        ((hD_meas i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).mono (ℱ.le (i + 1)) le_rfl)).add
        (hβ_meas.mono (ℱ.le 0) le_rfl))
    have hZ_on_AE : ∀ ω ∈ A ∩ E, ENNReal.ofReal (Real.exp c₀) ≤ Z (n + 1) ω := fun ω ⟨hωA, hωE⟩ ↦ by
      simp only [A, Set.mem_ofPred_eq] at hωA; simp only [E, Set.mem_ofPred_eq] at hωE
      have hc_le_ω : c₀ ≤ r ω * τ ω - s ω * β ω := by
        have hc_ω : c₀ ≤ τ ω / (2 * M ω) := by
          have h0 := hc₀ ω; dsimp only at h0; rwa [hden_eq ω] at h0
        have hMτ : M ω * τ ω - 4 * β ω = 2 * αMax * τ ω := by
          dsimp only [M]; field_simp [(hτ_pos ω).ne']; ring
        have hdiff : (r ω * τ ω - s ω * β ω) - τ ω / (2 * M ω) = αMax * τ ω / M ω ^ 2 := by
          dsimp only [r, s]
          have h1 : 1 / M ω * τ ω - 2 * (1 / M ω) ^ 2 * β ω - τ ω / (2 * M ω) =
              (M ω * τ ω - 4 * β ω) / (2 * M ω ^ 2) := by field_simp [(hM_pos ω).ne']; ring
          rw [h1, hMτ]; ring
        linarith [div_nonneg (mul_nonneg hαMax_nn (hτ_pos ω).le) (sq_nonneg (M ω))]
      have hexp_ge : c₀ ≤ ∑ i ∈ Finset.range (n + 1), (lam i ω * D i ω - s ω * V i ω) := by
        have hsum_id : ∑ i ∈ Finset.range (n + 1), (lam i ω * D i ω - s ω * V i ω) =
            r ω * ∑ i ∈ Finset.range (n + 1), D i ω + s ω * (∑ i ∈ Finset.range (n + 1),
              α i * D i ω - ∑ i ∈ Finset.range (n + 1), V i ω) := by
          simp only [lam, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
          have hadd : ∑ i ∈ Finset.range (n + 1), (r ω + s ω * α i) * D i ω =
              ∑ i ∈ Finset.range (n + 1), (r ω * D i ω + s ω * (α i * D i ω)) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hadd, Finset.sum_add_distrib]; ring
        linarith [mul_le_mul_of_nonneg_left hωA (hr_pos ω).le,
          mul_le_mul_of_nonneg_left (by linarith : -β ω ≤ ∑ i ∈ Finset.range (n + 1),
            α i * D i ω - ∑ i ∈ Finset.range (n + 1), V i ω) (hs_pos ω).le]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hexp_ge)
    have hP_AE_enn : ENNReal.ofReal (Real.exp c₀) * P (A ∩ E) ≤ 1 :=
      (setLIntegral_const _ _).symm.trans_le ((setLIntegral_mono' (hA_meas.inter hE_meas)
        hZ_on_AE).trans ((setLIntegral_le_lintegral _ _).trans (hZ_int (n + 1) le_rfl)))
    have hP_AE_real : P.real (A ∩ E) ≤ Real.exp (-c₀) := by
      have hto := ENNReal.toReal_mono ENNReal.one_ne_top hP_AE_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c₀).le, ENNReal.toReal_one] at hto
      change Real.exp c₀ * P.real (A ∩ E) ≤ 1 at hto
      rw [Real.exp_neg, ← inv_mul_cancel_left₀ (Real.exp_pos c₀).ne' (P.real (A ∩ E))]
      exact (mul_le_mul_of_nonneg_left hto (inv_nonneg.2 (Real.exp_pos c₀).le)).trans_eq (mul_one _)
    have hP_Ec : P.real Eᶜ ≤ δ := by rw [measureReal_compl hE_meas, probReal_univ]; linarith
    have hP_A : P.real A ≤ P.real (A ∩ E) + P.real Eᶜ :=
      (measureReal_mono fun ω hω ↦
        if hEω : ω ∈ E then Or.inl ⟨hω, hEω⟩ else Or.inr hEω).trans (measureReal_union_le _ _)
    linarith

end FreedmanRandomScale

/-! ### Self-Regulating Noise Martingale Tail Bounds -/

section NoiseMartingaleTail

/-- Remainder scale `β_t` in the self-regulating noise martingale tail bound:
`β_t = (1 - ρHat)^(t - 1) * (distSq₀ + ΔBar^2 * t^2) * (2 * (c * σ)^2 / ρHat) +
2 * η^2 * (c * σ)^4 / ρHat^2 + 3 * μHat * ΔBar^2 * η * (c * σ)^2 / ρHat^4`. -/
def noiseMartingaleBeta (c σ μHat ΔBar η ρHat : ℝ) (t : ℕ) (distSq₀ : ℝ) : ℝ :=
  (1 - ρHat) ^ ((t : ℤ) - 1) * (distSq₀ + ΔBar ^ 2 * (t : ℝ) ^ 2) * (2 * (c * σ) ^ 2 / ρHat) +
  2 * η ^ 2 * (c * σ) ^ 4 / ρHat ^ 2 + 3 * μHat * ΔBar ^ 2 * η * (c * σ) ^ 2 / ρHat ^ 4

/-- Unfolding identity for `noiseMartingaleBeta`. -/
theorem noiseMartingaleBeta_def (c σ μHat ΔBar η ρHat : ℝ) (t : ℕ) (distSq₀ : ℝ) :
    noiseMartingaleBeta c σ μHat ΔBar η ρHat t distSq₀ =
      (1 - ρHat) ^ ((t : ℤ) - 1) * (distSq₀ + ΔBar ^ 2 * (t : ℝ) ^ 2) * (2 * (c * σ) ^ 2 / ρHat) +
      2 * η ^ 2 * (c * σ) ^ 4 / ρHat ^ 2 +
      3 * μHat * ΔBar ^ 2 * η * (c * σ) ^ 2 / ρHat ^ 4 := by
  rfl

private lemma log_three_mul_exp_one_div_pos {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    0 < Real.log (3 * Real.exp 1 / δ) := by
  have hge1 := one_le_log_exp_one_div (by linarith [hδ.1] : 0 < δ / 3) (by linarith [hδ.2])
  rw [show Real.exp 1 / (δ / 3) = 3 * Real.exp 1 / δ by ring] at hge1; linarith

private lemma two_mul_le_noiseMartingaleBeta {c σ μHat ΔBar η ρHat distSq₀ : ℝ} {t : ℕ}
    (hc : 0 < c) (hσ : 0 < σ) (hμHat : 0 < μHat) (hΔ : 0 < ΔBar) (hη : 0 < η)
    (hρ0 : 0 < ρHat) (h1ρ : 0 ≤ 1 - ρHat) (hd0 : 0 ≤ distSq₀) :
    2 * η ^ 2 * (c * σ) ^ 4 / ρHat ^ 2 ≤ noiseMartingaleBeta c σ μHat ΔBar η ρHat t distSq₀ ∧
      0 < noiseMartingaleBeta c σ μHat ΔBar η ρHat t distSq₀ := by
  rw [noiseMartingaleBeta_def]
  have h1 : 0 ≤ (1 - ρHat) ^ ((t : ℤ) - 1) * (distSq₀ + ΔBar ^ 2 * (t : ℝ) ^ 2) *
      (2 * (c * σ) ^ 2 / ρHat) := by positivity
  have h3 : 0 ≤ 3 * μHat * ΔBar ^ 2 * η * (c * σ) ^ 2 / ρHat ^ 4 := by positivity
  exact ⟨by linarith [h1, h3], by positivity⟩

private lemma nonempty_of_prob {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] : Nonempty Ω :=
  not_isEmpty_iff.1 fun (h : IsEmpty Ω) ↦ (zero_ne_one : (0 : ℝ≥0∞) ≠ 1) <| by
    simpa [Set.univ_eq_empty_iff.2 h] using measure_univ (μ := P)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [Nontrivial H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ}
  {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal} {x g xBar z : ℕ → Ω → H}

omit [BorelSpace H] [SecondCountableTopology H] in
private lemma self_reg_remainder_tail {n : ℕ}
    (hf : ∀ ω k y, IsSmoothStronglyConvex μ L (f ω k y) (gradf ω k y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω k x' y u, ‖gradf ω k x' u - gradf ω k y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ k ω, xBar k ω = eqPoint (f ω k) r₀) (hη_pos : 0 < η) (hη : η ≤ 1 / (2 * L))
    (hxBart_meas : Measurable (xBar (n + 1)))
    (hz_meas : ∀ s < n + 1, StronglyMeasurable[ℱ (s + 1)] (z s))
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hbdd : ∀ ω i, i < n + 1 → IsGradDriftBdd (gradf ω) i (n + 1))
    (hdrift : ∀ i < n + 1, ∀ s : ℝ, 0 ≤ s →
      s ≤ (((μ - 2 * γ) * ΔBar * (((n + 1 : ℕ) : ℝ) - (i : ℝ))) ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * gradDrift (gradf ω) i (n + 1) ^ 2)) P ∧
        ∫ ω, Real.exp (s * gradDrift (gradf ω) i (n + 1) ^ 2) ∂P ≤
          Real.exp (s * ((μ - 2 * γ) * ΔBar * (((n + 1 : ℕ) : ℝ) - (i : ℝ))) ^ 2))
    (hnoise_tail : ∀ i < n + 1, ∀ τ' : ℝ, 0 < τ' →
      P[{ω | τ' ≤ ‖z i ω‖}.indicator (fun _ ↦ (1 : ℝ)) | futSigma mΩ ℱ xBar i (n + 1)] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-2 * τ' ^ 2 / σ ^ 2))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η)
    P.real {ω | noiseMartingaleBeta 6 σ μHat ΔBar η ρHat (n + 1) (‖x 0 ω - xBar 0 ω‖ ^ 2) *
          Real.log (3 * Real.exp 1 / δ) <
        ((6 * σ) ^ 2 / ρHat) * (1 - ρHat) ^ (((n + 1 : ℕ) : ℤ) - 1) * ‖x 0 ω - xBar (n + 1) ω‖ ^ 2 +
          (2 * η ^ 2 * (6 * σ) ^ 2 / ρHat) *
            ∑ j ∈ Finset.range n, ‖z j ω‖ ^ 2 * (1 - ρHat) ^ (n - 1 - j) +
          (η * (6 * σ) ^ 2 / ((μ - γ) * ρHat)) *
            ∑ j ∈ Finset.range n, gradDrift (gradf ω) j (n + 1) ^ 2 * (1 - ρHat) ^ (n - 1 - j)} ≤
      δ := by
  intro μHat ρHat; obtain ⟨ω₀⟩ := nonempty_of_prob P; have hγμ : γ < μ := by linarith
  have hμHat : 0 < μHat := by dsimp only [μHat]; linarith
  have hμBar : 0 < μ - γ := sub_pos.2 hγμ
  obtain ⟨⟨hρ_pos, _⟩, h1ρ_raw, _, _⟩ := self_regulation_coeff_bounds (hf ω₀ 0 0).pos_mu
    (hf ω₀ 0 0).pos_L (hf ω₀ 0 0).mu_le_L hγ0 hγ hη_pos hη 0 (n + 1)
  have h1ρ_pos : 0 < 1 - ρHat := by linarith [h1ρ_raw]
  have hρ_lt1 : ρHat < 1 := by linarith [h1ρ_raw]
  let log3 := Real.log (3 * Real.exp 1 / δ); have hlog3_pos := log_three_mul_exp_one_div_pos hδ
  let βFun : Ω → ℝ := fun ω ↦
    noiseMartingaleBeta 6 σ μHat ΔBar η ρHat (n + 1) (‖x 0 ω - xBar 0 ω‖ ^ 2) * log3
  let R : Ω → ℝ := fun ω ↦
    ((6 * σ) ^ 2 / ρHat) * (1 - ρHat) ^ (((n + 1 : ℕ) : ℤ) - 1) * ‖x 0 ω - xBar (n + 1) ω‖ ^ 2 +
      (2 * η ^ 2 * (6 * σ) ^ 2 / ρHat) *
        ∑ j ∈ Finset.range n, ‖z j ω‖ ^ 2 * (1 - ρHat) ^ (n - 1 - j) +
      (η * (6 * σ) ^ 2 / ((μ - γ) * ρHat)) *
        ∑ j ∈ Finset.range n, gradDrift (gradf ω) j (n + 1) ^ 2 * (1 - ρHat) ^ (n - 1 - j)
  have hδ3 : δ / 3 ∈ Set.Ioc 0 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hlog_rw : Real.log (Real.exp 1 / (δ / 3)) = log3 := by dsimp only [log3]; congr 1; ring
  let G₁ : Set Ω := {ω | ‖x 0 ω - xBar (n + 1) ω‖ ^ 2 ≤
    2 * (‖x 0 ω - xBar 0 ω‖ ^ 2 + ΔBar ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) * log3}
  have hG₁c : P.real G₁ᶜ ≤ δ / 3 := by
    have h0 := (initial_drift_sq_tail (x₀ := x 0) hf hr hγ0 hγμ hγlip hμHat
      (by dsimp only [μHat]; linarith) hΔ (hxBar 0) (hxBar (n + 1))
      (fun _ ω ↦ hbdd ω 0 (Nat.succ_pos n)) (fun _ s hs0 hs1 ↦ by
        simpa only [Nat.cast_zero, sub_zero] using hdrift 0 (Nat.succ_pos n) s hs0
          (by simpa only [Nat.cast_zero, sub_zero] using hs1)) hδ3).1
    rw [hlog_rw] at h0
    rwa [show G₁ᶜ = {ω | 2 * (‖x 0 ω - xBar 0 ω‖ ^ 2 + ΔBar ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) *
      log3 < ‖x 0 ω - xBar (n + 1) ω‖ ^ 2} by ext ω; simp [G₁, not_le]]
  have ht1 : ∀ ω ∈ G₁, ((6 * σ) ^ 2 / ρHat) *
        (1 - ρHat) ^ (((n + 1 : ℕ) : ℤ) - 1) * ‖x 0 ω - xBar (n + 1) ω‖ ^ 2 ≤
      (1 - ρHat) ^ (((n + 1 : ℕ) : ℤ) - 1) *
        (‖x 0 ω - xBar 0 ω‖ ^ 2 + ΔBar ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) *
        (2 * (6 * σ) ^ 2 / ρHat) * log3 := fun ω (h1 : _ ≤ _) ↦
    (mul_le_mul_of_nonneg_left h1 (mul_nonneg (div_nonneg (sq_nonneg (6 * σ)) hρ_pos.le)
      (zpow_nonneg h1ρ_pos.le (((n + 1 : ℕ) : ℤ) - 1)))).trans_eq (by ring)
  change P.real {ω | βFun ω < R ω} ≤ δ
  cases n with
  | zero =>
      have hsub0 : {ω | βFun ω < R ω} ⊆ G₁ᶜ := fun ω hω ↦ by
        by_contra hnot; have h10 := ht1 ω (Set.notMem_compl_iff.1 hnot)
        change βFun ω < R ω at hω; dsimp only [R, βFun] at hω
        rw [noiseMartingaleBeta_def, add_mul, add_mul] at hω
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at hω
        have h2 : 0 ≤ 2 * η ^ 2 * (6 * σ) ^ 4 / ρHat ^ 2 * log3 +
            3 * μHat * ΔBar ^ 2 * η * (6 * σ) ^ 2 / ρHat ^ 4 * log3 := by positivity
        linarith
      exact (measureReal_mono hsub0).trans (hG₁c.trans (by linarith [hδ.1]))
  | succ m =>
      let G₂ : Set Ω := {ω | ∑ j ∈ Finset.range (m + 1),
        ‖z j ω‖ ^ 2 * (1 - ρHat) ^ (m - j) ≤ ((6 * σ) ^ 2 / ρHat) * log3}
      let G₃ : Set Ω := {ω | ∑ j ∈ Finset.range (m + 1),
        gradDrift (gradf ω) j (m + 1 + 1) ^ 2 * (1 - ρHat) ^ (m - j) ≤
        (2 * (μHat * ΔBar) ^ 2 / (ρHat ^ 3 * (1 - ρHat) ^ 1)) * log3}
      have hG₂c : P.real G₂ᶜ ≤ δ / 3 := by
        have h2 := (sq_noise_tail (m := fun j ↦ futSigma mΩ ℱ xBar j (m + 1 + 1)) (n := m)
          (fun _ _ ↦ futSigma_le hxBart_meas)
          (fun j hj ↦ ((hz_meas j (by omega)).mono (ℱ.le (j + 1))).norm.measurable)
          hσ hρ_pos hρ_lt1 (fun j hj ↦ hnoise_tail j (by omega)) hδ3).2.2.1
        rw [hlog_rw] at h2
        exact (measureReal_mono fun ω hω ↦ by
          simp only [G₂, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω; exact hω.le).trans h2
      have hG₃c : P.real G₃ᶜ ≤ δ / 3 := by
        have h3 := (func_gap_tail (n := m) (t := m + 1 + 1) (by omega) hμHat hΔ hρ_pos
          hρ_lt1 (fun j hj ↦ hdrift j (by omega)) hδ3).1
        simp only [show m + 1 + 1 - 1 - m = 1 by omega, hlog_rw] at h3
        exact (measureReal_mono fun ω hω ↦ by
          simp only [G₃, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω; exact hω.le).trans h3
      have hsub : {ω | βFun ω < R ω} ⊆ G₁ᶜ ∪ (G₂ᶜ ∪ G₃ᶜ) := fun ω (hω : βFun ω < R ω) ↦ by
        by_contra hnot
        simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
        rcases hnot with ⟨h1, h2, h3⟩
        have ht1_ω := ht1 ω h1; change _ ≤ _ at h2 h3
        have ht2 : (2 * η ^ 2 * (6 * σ) ^ 2 / ρHat) *
            ∑ j ∈ Finset.range (m + 1), ‖z j ω‖ ^ 2 * (1 - ρHat) ^ (m - j) ≤
            (2 * η ^ 2 * (6 * σ) ^ 4 / ρHat ^ 2) * log3 :=
          (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring_nf)
        have ht3 : (η * (6 * σ) ^ 2 / ((μ - γ) * ρHat)) *
            ∑ j ∈ Finset.range (m + 1),
              gradDrift (gradf ω) j (m + 1 + 1) ^ 2 * (1 - ρHat) ^ (m - j) ≤
            (3 * μHat * ΔBar ^ 2 * η * (6 * σ) ^ 2 / ρHat ^ 4) * log3 := by
          have hm3 := mul_le_mul_of_nonneg_left h3
            (by positivity : 0 ≤ η * (6 * σ) ^ 2 / ((μ - γ) * ρHat))
          have h2_3 : 2 / (1 - ρHat) ≤ 3 := (div_le_iff₀ h1ρ_pos).2 (by linarith)
          have hμ_le1 : μHat / (μ - γ) ≤ 1 := (div_le_one hμBar).2 (by dsimp only [μHat]; linarith)
          have hprod_le3 : (2 / (1 - ρHat)) * (μHat / (μ - γ)) ≤ 3 := by
            nlinarith [div_nonneg zero_le_two h1ρ_pos.le, div_nonneg hμHat.le hμBar.le]
          have halg : (η * (6 * σ) ^ 2 / ((μ - γ) * ρHat)) *
              ((2 * (μHat * ΔBar) ^ 2 / (ρHat ^ 3 * (1 - ρHat) ^ 1)) * log3) =
              ((2 / (1 - ρHat)) * (μHat / (μ - γ))) *
                ((μHat * ΔBar ^ 2 * η * (6 * σ) ^ 2 / ρHat ^ 4) * log3) := by
            rw [pow_one]; field_simp [hμBar.ne', hρ_pos.ne', h1ρ_pos.ne']
          have hcrhs := (mul_le_mul_of_nonneg_right hprod_le3
            (by positivity : 0 ≤ (μHat * ΔBar ^ 2 * η * (6 * σ) ^ 2 / ρHat ^ 4) * log3)).trans_eq
            (by ring : 3 * ((μHat * ΔBar ^ 2 * η * (6 * σ) ^ 2 / ρHat ^ 4) * log3) =
              (3 * μHat * ΔBar ^ 2 * η * (6 * σ) ^ 2 / ρHat ^ 4) * log3)
          linarith [hm3, halg, hcrhs]
        have hRω : R ω ≤ βFun ω := by
          dsimp only [R, βFun]; rw [noiseMartingaleBeta_def, add_mul, add_mul]
          simp only [Nat.add_sub_cancel]; linarith [ht1_ω, ht2, ht3]
        linarith
      calc P.real {ω | βFun ω < R ω} ≤ P.real G₁ᶜ + (P.real G₂ᶜ + P.real G₃ᶜ) :=
            (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
              (add_le_add le_rfl (measureReal_union_le _ _)))
        _ ≤ δ := by linarith

/-- Master horizon-local self-regulating noise martingale tail bound (with `c = 6`) for arbitrary
`ℱ 0`-measurable initial states `x 0, xBar 0` (without assuming `ℱ 0 = ⊥`) and `ℱ 0`-measurable
random threshold `τ : Ω → ℝ`. -/
theorem noise_martingale_tail_bound_of_measurable_zero {t : ℕ}
    (hf : ∀ ω k y, IsSmoothStronglyConvex μ L (f ω k y) (gradf ω k y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω k x' y u, ‖gradf ω k x' u - gradf ω k y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ k ω, xBar k ω = eqPoint (f ω k) r₀)
    (hrun : ∀ ω, IsPSGRun (fun _ ↦ r₀) (fun _ ↦ η) (fun k ↦ g k ω) (fun k ↦ x k ω))
    (hη : η ≤ 1 / (2 * L)) (hx_meas : ∀ s ≤ t, StronglyMeasurable[ℱ s] (x s))
    (hxBar_meas : ∀ s ≤ t, StronglyMeasurable[ℱ s] (xBar s))
    (hz_meas : ∀ s < t, StronglyMeasurable[ℱ (s + 1)] (z s))
    (hz_eq : ∀ s < t, ∀ ω, z s ω = gradf ω s (x s ω) (x s ω) - g s ω)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hbdd : ∀ ω i, i < t → IsGradDriftBdd (gradf ω) i t)
    (hdrift : ∀ i < t, ∀ s : ℝ, 0 ≤ s → s ≤ (((μ - 2 * γ) * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * gradDrift (gradf ω) i t ^ 2)) P ∧
        ∫ ω, Real.exp (s * gradDrift (gradf ω) i t ^ 2) ∂P ≤
          Real.exp (s * ((μ - 2 * γ) * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2))
    (hnoise_ce : ∀ i < t, P[z i | futSigma mΩ ℱ xBar i t] =ᵐ[P] 0)
    (hnoise_tail : ∀ i < t, ∀ τ' : ℝ, 0 < τ' →
      P[{ω | τ' ≤ ‖z i ω‖}.indicator (fun _ ↦ (1 : ℝ)) | futSigma mΩ ℱ xBar i t] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-2 * τ' ^ 2 / σ ^ 2))
    {δ c₀ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) {τ : Ω → ℝ} (hτ_meas : Measurable[ℱ 0] τ)
    (hτ_pos : ∀ ω, 0 < τ ω)
    (hc₀ : ∀ ω, let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η)
      let α := 3 * η * (6 * σ) ^ 2 / ρHat
      let β_t := noiseMartingaleBeta 6 σ μHat ΔBar η ρHat t (‖x 0 ω - xBar 0 ω‖ ^ 2)
      c₀ ≤ τ ω / (4 * α + 8 * β_t * Real.log (3 * Real.exp 1 / δ) / τ ω)) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η)
    P.real {ω | τ ω ≤ ∑ i ∈ Finset.range t, ⟪z i ω, x i ω - xBar t ω⟫_ℝ * (1 - ρHat) ^ (t - 1 - i)}
      ≤ δ + Real.exp (-c₀) := by
  intro μHat ρHat; obtain ⟨ω₀⟩ := nonempty_of_prob P
  have hμ := (hf ω₀ 0 0).pos_mu; have hL := (hf ω₀ 0 0).pos_L; have hμL := (hf ω₀ 0 0).mu_le_L
  have hη_pos := (hrun ω₀).pos_step 0; have hμHat : 0 < μHat := by dsimp only [μHat]; linarith
  obtain ⟨hρ_mem, h1ρ_raw, _, _⟩ := self_regulation_coeff_bounds hμ hL hμL hγ0 hγ hη_pos hη 0 t
  have h1ρ_pos : 0 < 1 - ρHat := by linarith [h1ρ_raw]
  cases t with
  | zero =>
      rw [show {ω | τ ω ≤ ∑ i ∈ Finset.range 0,
          ⟪z i ω, x i ω - xBar 0 ω⟫_ℝ * (1 - ρHat) ^ (0 - 1 - i)} = ∅ by
        ext ω; simp [not_le.2 (hτ_pos ω)], measureReal_empty]
      exact add_nonneg hδ.1.le (Real.exp_pos _).le
  | succ n =>
      have hxBart_meas : Measurable (xBar (n + 1)) :=
        ((hxBar_meas (n + 1) le_rfl).mono (ℱ.le (n + 1))).measurable
      let ℋ : Filtration ℕ mΩ :=
        { seq i := futSigma mΩ ℱ xBar i (n + 1), mono' _ _ hij := futSigma_mono ℱ xBar hij _
          le' _ := futSigma_le hxBart_meas }
      let D : ℕ → Ω → ℝ := fun i ω ↦ ⟪z i ω, x i ω - xBar (n + 1) ω⟫_ℝ * (1 - ρHat) ^ (n - i)
      let V : ℕ → Ω → ℝ := fun i ω ↦
        (6 * σ) ^ 2 * ‖x i ω - xBar (n + 1) ω‖ ^ 2 * (1 - ρHat) ^ (2 * (n - i))
      let αSeq : ℕ → ℝ := fun j ↦ (6 * σ) ^ 2 *
        (2 * η * ∑ i ∈ Finset.Ico (j + 1) (n + 1), (1 - ρHat) ^ (((n + 1 : ℕ) : ℤ) - 2 - (i : ℤ)))
      let α := 3 * η * (6 * σ) ^ 2 / ρHat; let log3 := Real.log (3 * Real.exp 1 / δ)
      let βFun : Ω → ℝ := fun ω ↦
        noiseMartingaleBeta 6 σ μHat ΔBar η ρHat (n + 1) (‖x 0 ω - xBar 0 ω‖ ^ 2) * log3
      let R : Ω → ℝ := fun ω ↦
        ((6 * σ) ^ 2 / ρHat) * (1 - ρHat) ^ (((n + 1 : ℕ) : ℤ) - 1) *
            ‖x 0 ω - xBar (n + 1) ω‖ ^ 2 +
          (2 * η ^ 2 * (6 * σ) ^ 2 / ρHat) *
            ∑ j ∈ Finset.range n, ‖z j ω‖ ^ 2 * (1 - ρHat) ^ (n - 1 - j) +
          (η * (6 * σ) ^ 2 / ((μ - γ) * ρHat)) *
            ∑ j ∈ Finset.range n, gradDrift (gradf ω) j (n + 1) ^ 2 * (1 - ρHat) ^ (n - 1 - j)
      have hlog3_pos : 0 < log3 := log_three_mul_exp_one_div_pos hδ
      have hD_meas : ∀ i ≤ n, Measurable[ℋ (i + 1)] (D i) := fun i hi ↦ by
        let _ : MeasurableSpace Ω := ℋ (i + 1)
        exact ((stronglyMeasurable_futSigma_left (hz_meas i (Nat.lt_succ_of_le hi))).inner
          ((stronglyMeasurable_futSigma_left ((hx_meas i (Nat.le_succ_of_le hi)).mono
            (ℱ.mono (Nat.le_succ i)))).sub
            (stronglyMeasurable_xBar_futSigma ℱ xBar (i + 1) (n + 1)))).measurable.mul
          measurable_const
      have hV_nn : ∀ i ≤ n, ∀ ω, 0 ≤ V i ω := fun _ _ _ ↦ by dsimp only [V]; positivity
      have hV_meas : ∀ i ≤ n, Measurable[ℋ i] (V i) := fun i hi ↦ by
        let _ : MeasurableSpace Ω := ℋ i
        exact (measurable_const.mul ((((stronglyMeasurable_futSigma_left
          (hx_meas i (Nat.le_succ_of_le hi))).sub
          (stronglyMeasurable_xBar_futSigma ℱ xBar i (n + 1))).norm.pow 2).measurable)).mul
          measurable_const
      have hMGF : ∀ i ≤ n, ∀ u : Ω → ℝ, Measurable[ℋ 0] u → (∀ ω, 0 ≤ u ω) →
          ∀ s : Set Ω, MeasurableSet[ℋ i] s →
            ∫⁻ ω in s, ENNReal.ofReal (Real.exp (u ω * D i ω)) ∂P ≤
              ∫⁻ ω in s, ENNReal.ofReal (Real.exp (u ω ^ 2 * V i ω / 2)) ∂P := by
        intro i hi u hu_m _ s hs; have hi_lt : i < n + 1 := Nat.lt_succ_of_le hi
        have hz_sm : StronglyMeasurable (z i) := (hz_meas i hi_lt).mono (ℱ.le (i + 1))
        have hz_tail := hasCondSubWeibullTail_norm_of_condExp_indicator_le (ℋ.le i)
          hz_sm.norm.measurable hσ (hnoise_tail i hi_lt)
        let w : Ω → H := fun ω ↦ (u ω * (1 - ρHat) ^ (n - i)) • (x i ω - xBar (n + 1) ω)
        have hw : StronglyMeasurable[ℋ i] w := by
          let _ : MeasurableSpace Ω := ℋ i
          exact ((hu_m.mono (ℋ.mono (Nat.zero_le i)) le_rfl).mul
            measurable_const).stronglyMeasurable.smul
            ((stronglyMeasurable_futSigma_left (hx_meas i (Nat.le_succ_of_le hi))).sub
              (stronglyMeasurable_xBar_futSigma ℱ xBar i (n + 1)))
        have hbase := setLIntegral_exp_inner_le (ℋ.le i) hz_sm (hnoise_ce i hi_lt) hz_tail hw hs
        have hlhs : ∫⁻ ω in s, ENNReal.ofReal (Real.exp (u ω * D i ω)) ∂P =
            ∫⁻ ω in s, ENNReal.ofReal (Real.exp ⟪z i ω, w ω⟫_ℝ) ∂P :=
          setLIntegral_congr_fun (ℋ.le i s hs) fun ω _ ↦ by
            congr 2; dsimp only [D, w]; rw [inner_smul_right]; ring
        have hrhs : ∫⁻ ω in s, ENNReal.ofReal (Real.exp ((6 * σ) ^ 2 * ‖w ω‖ ^ 2 / 2)) ∂P =
            ∫⁻ ω in s, ENNReal.ofReal (Real.exp (u ω ^ 2 * V i ω / 2)) ∂P :=
          setLIntegral_congr_fun (ℋ.le i s hs) fun ω _ ↦ by
            congr 2; dsimp only [V, w]; rw [norm_smul, Real.norm_eq_abs]
            simp only [mul_pow, sq_abs, ← pow_mul, Nat.mul_comm (n - i) 2]; ring
        rwa [hlhs, ← hrhs]
      have hα_bd : ∀ j, 0 ≤ αSeq j ∧ αSeq j ≤ α := fun j ↦ by
        have hc := self_regulation_coeff_bounds hμ hL hμL hγ0 hγ hη_pos hη j (n + 1)
        exact ⟨mul_nonneg (sq_nonneg _) hc.2.2.1,
          (mul_le_mul_of_nonneg_left hc.2.2.2 (sq_nonneg _)).trans_eq (by dsimp only [α]; ring)⟩
      have hβ_pos : ∀ ω, 0 < βFun ω := fun ω ↦
        mul_pos (two_mul_le_noiseMartingaleBeta (by norm_num) hσ hμHat hΔ hη_pos hρ_mem.1
          h1ρ_pos.le (sq_nonneg _)).2 hlog3_pos
      have hβ_meas : Measurable[ℋ 0] βFun := by
        have hd0_H : Measurable[ℋ 0] (fun ω ↦ ‖x 0 ω - xBar 0 ω‖ ^ 2) :=
          ((((hx_meas 0 (Nat.zero_le _)).sub
            (hxBar_meas 0 (Nat.zero_le _))).norm.pow 2).measurable).mono le_sup_left le_rfl
        let _ : MeasurableSpace Ω := ℋ 0; simp only [βFun, noiseMartingaleBeta_def]
        exact ((((measurable_const.mul (hd0_H.add measurable_const)).mul measurable_const).add
          measurable_const).add measurable_const).mul measurable_const
      have hpt_sr : ∀ ω, ∑ i ∈ Finset.range (n + 1), V i ω ≤
          ∑ j ∈ Finset.range (n + 1), αSeq j * D j ω + R ω := fun ω ↦ by
        have hsr := self_regulation_nat_pow (hrun ω) (t := n + 1) (lam := ρHat) (hf ω) hr hγ0
          (by linarith) (hγlip ω) hη (fun j hj ↦ hz_eq j hj ω) (fun j hj ↦ hbdd ω j hj) hρ_mem
        simp only [← hxBar (n + 1) ω, Nat.add_sub_cancel] at hsr
        have hm := mul_le_mul_of_nonneg_left hsr (sq_nonneg (6 * σ))
        have hlhs : (6 * σ) ^ 2 * ∑ i ∈ Finset.range (n + 1),
            ‖x i ω - xBar (n + 1) ω‖ ^ 2 * (1 - ρHat) ^ (2 * (n - i)) =
            ∑ i ∈ Finset.range (n + 1), V i ω := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [V]; ring
        have hlin : (6 * σ) ^ 2 * ∑ j ∈ Finset.range n,
            (2 * η * ∑ i ∈ Finset.Ico (j + 1) (n + 1),
              (1 - ρHat) ^ (((n + 1 : ℕ) : ℤ) - 2 - (i : ℤ))) *
              ⟪z j ω, x j ω - xBar (n + 1) ω⟫_ℝ * (1 - ρHat) ^ (n - j) =
            ∑ j ∈ Finset.range (n + 1), αSeq j * D j ω := by
          rw [Finset.sum_range_succ, show αSeq n = 0 by simp [αSeq], zero_mul, add_zero,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [αSeq, D]; ring
        rw [hlhs, mul_add, mul_add, mul_add, hlin] at hm; exact hm.trans_eq (by
          dsimp only [R]; simp only [show ∀ j, n + 1 - 2 - j = n - 1 - j from fun _ ↦ rfl]; ring)
      have hE : 1 - δ ≤ P.real {ω | ∑ i ∈ Finset.range (n + 1), V i ω ≤
          ∑ i ∈ Finset.range (n + 1), αSeq i * D i ω + βFun ω} := by
        refine one_sub_le_prob_of_compl_le ((measureReal_mono fun ω hω ↦ ?_).trans
          (self_reg_remainder_tail hf hr hγ0 hγ hγlip hxBar hη_pos hη hxBart_meas hz_meas hΔ hσ
            hbdd hdrift hnoise_tail hδ))
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
        change βFun ω < R ω; linarith [hpt_sr ω]
      have hc₀_H : ∀ ω,
          let αMax := (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩ αSeq
          c₀ ≤ τ ω / (4 * αMax + 8 * βFun ω / τ ω) := fun ω ↦ by
        intro αMax
        have hαMax_nn : 0 ≤ αMax :=
          (hα_bd 0).1.trans (Finset.le_sup' αSeq (Finset.mem_range.2 (Nat.succ_pos n)))
        have hαMax_le : αMax ≤ α := Finset.sup'_le _ _ fun j _ ↦ (hα_bd j).2
        have hden_pos : 0 < 4 * αMax + 8 * βFun ω / τ ω := add_pos_of_nonneg_of_pos
          (by positivity) (div_pos (mul_pos (by norm_num) (hβ_pos ω)) (hτ_pos ω))
        have h0 := hc₀ ω; dsimp only at h0
        have hden_le : 4 * αMax + 8 * βFun ω / τ ω ≤
            4 * (3 * η * (6 * σ) ^ 2 / ((μ - 2 * γ) * η / (2 - μ * η))) +
              8 * noiseMartingaleBeta 6 σ (μ - 2 * γ) ΔBar η
                ((μ - 2 * γ) * η / (2 - μ * η)) (n + 1) (‖x 0 ω - xBar 0 ω‖ ^ 2) *
                Real.log (3 * Real.exp 1 / δ) / τ ω := by
          dsimp only [α, βFun, log3, μHat, ρHat] at hαMax_le ⊢; rw [← mul_assoc]; linarith
        exact h0.trans (div_le_div_of_nonneg_left (hτ_pos ω).le hden_pos hden_le)
      simpa only [D, Nat.add_sub_cancel] using
        freedman_consequence_lintegral_of_measurable_zero (ℱ := ℋ) hD_meas hV_nn hV_meas hMGF
          (fun i _ ↦ (hα_bd i).1) hβ_meas (fun ω ↦ (hβ_pos ω).le)
          (hτ_meas.mono le_sup_left le_rfl) hτ_pos hE hc₀_H

/-- Noise martingale tail bound (with `c = 6`) for `ℱ 0`-measurable initial states bounded by a
deterministic constant `distSq₀` (`∀ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ≤ distSq₀`) and deterministic
threshold `τ > 0`. -/
theorem noise_martingale_tail_bound_random_init {distSq₀ : ℝ} {t : ℕ}
    (hf : ∀ ω k y, IsSmoothStronglyConvex μ L (f ω k y) (gradf ω k y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω k x' y u, ‖gradf ω k x' u - gradf ω k y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ k ω, xBar k ω = eqPoint (f ω k) r₀)
    (hrun : ∀ ω, IsPSGRun (fun _ ↦ r₀) (fun _ ↦ η) (fun k ↦ g k ω) (fun k ↦ x k ω))
    (hη : η ≤ 1 / (2 * L)) (hx_meas : ∀ s ≤ t, StronglyMeasurable[ℱ s] (x s))
    (hxBar_meas : ∀ s ≤ t, StronglyMeasurable[ℱ s] (xBar s))
    (hz_meas : ∀ s < t, StronglyMeasurable[ℱ (s + 1)] (z s))
    (hz_eq : ∀ s < t, ∀ ω, z s ω = gradf ω s (x s ω) (x s ω) - g s ω)
    (hinit : ∀ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ≤ distSq₀) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hbdd : ∀ ω i, i < t → IsGradDriftBdd (gradf ω) i t)
    (hdrift : ∀ i < t, ∀ s : ℝ, 0 ≤ s → s ≤ (((μ - 2 * γ) * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * gradDrift (gradf ω) i t ^ 2)) P ∧
        ∫ ω, Real.exp (s * gradDrift (gradf ω) i t ^ 2) ∂P ≤
          Real.exp (s * ((μ - 2 * γ) * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2))
    (hnoise_ce : ∀ i < t, P[z i | futSigma mΩ ℱ xBar i t] =ᵐ[P] 0)
    (hnoise_tail : ∀ i < t, ∀ τ' : ℝ, 0 < τ' →
      P[{ω | τ' ≤ ‖z i ω‖}.indicator (fun _ ↦ (1 : ℝ)) | futSigma mΩ ℱ xBar i t] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-2 * τ' ^ 2 / σ ^ 2))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) {τ : ℝ} (hτ : 0 < τ) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η); let α := 3 * η * (6 * σ) ^ 2 / ρHat
    let β_t := noiseMartingaleBeta 6 σ μHat ΔBar η ρHat t distSq₀
    P.real {ω | τ ≤ ∑ i ∈ Finset.range t, ⟪z i ω, x i ω - xBar t ω⟫_ℝ * (1 - ρHat) ^ (t - 1 - i)} ≤
      δ + Real.exp (-(τ / (4 * α + 8 * β_t * Real.log (3 * Real.exp 1 / δ) / τ))) := by
  intro μHat ρHat α β_t; obtain ⟨ω₀⟩ := nonempty_of_prob P
  have hη_pos := (hrun ω₀).pos_step 0; have hμHat : 0 < μHat := by dsimp only [μHat]; linarith
  obtain ⟨⟨hρ_pos, _⟩, h1ρ_raw, _, _⟩ := self_regulation_coeff_bounds (hf ω₀ 0 0).pos_mu
    (hf ω₀ 0 0).pos_L (hf ω₀ 0 0).mu_le_L hγ0 hγ hη_pos hη 0 t
  have hlog3_pos := log_three_mul_exp_one_div_pos hδ; have h1ρ_pos : 0 < 1 - ρHat := by linarith
  exact noise_martingale_tail_bound_of_measurable_zero hf hr hγ0 hγ hγlip hxBar hrun hη hx_meas
    hxBar_meas hz_meas hz_eq hΔ hσ hbdd hdrift hnoise_ce hnoise_tail hδ
    (by let _ : MeasurableSpace Ω := ℱ 0; exact measurable_const) (fun _ ↦ hτ) fun ω ↦ by
      have hβ_le : noiseMartingaleBeta 6 σ μHat ΔBar η ρHat t (‖x 0 ω - xBar 0 ω‖ ^ 2) ≤ β_t := by
        dsimp only [β_t]; simp only [noiseMartingaleBeta_def]
        linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add_right (hinit ω) (ΔBar ^ 2 * (t : ℝ) ^ 2))
          (zpow_nonneg h1ρ_pos.le ((t : ℤ) - 1))) (by positivity : 0 ≤ 2 * (6 * σ) ^ 2 / ρHat)]
      have hβ_pos := (two_mul_le_noiseMartingaleBeta (c := 6) (t := t) (by norm_num) hσ hμHat hΔ
        hη_pos hρ_pos h1ρ_pos.le (sq_nonneg ‖x 0 ω - xBar 0 ω‖)).2
      exact div_le_div_of_nonneg_left hτ.le (add_pos (by change 0 < 4 * α; dsimp [α]; positivity)
        (div_pos (by positivity) hτ)) (add_le_add le_rfl (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_le (by norm_num)) hlog3_pos.le)
        hτ.le))

/-- **Noise martingale tail bound with explicit constant `c = 6`** under `IsStochasticFramework`
(`ℱ 0 = ⊥`), `HasFuncGapSubgaussian`, static regularizer `r₀`, `0 ≤ γ < μ / 2`, and step size
`η ≤ 1 / (2 * L)`. -/
theorem noise_martingale_tail_bound_six
    (hf : ∀ ω k y, IsSmoothStronglyConvex μ L (f ω k y) (gradf ω k y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω k x' y u, ‖gradf ω k x' u - gradf ω k y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ k ω, xBar k ω = eqPoint (f ω k) r₀)
    (hrun : ∀ ω, IsPSGRun (fun _ ↦ r₀) (fun _ ↦ η) (fun k ↦ g k ω) (fun k ↦ x k ω))
    (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ k ω, z k ω = gradf ω k (x k ω) (x k ω) - g k ω)
    (hgap : HasFuncGapSubgaussian P ℱ gradf z xBar (μ - 2 * γ) ΔBar σ) (hη : η ≤ 1 / (2 * L))
    (t : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) {τ : ℝ} (hτ : 0 < τ) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η); let α := 3 * η * (6 * σ) ^ 2 / ρHat
    let β_t := noiseMartingaleBeta 6 σ μHat ΔBar η ρHat t (∫ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ∂P)
    P.real {ω | τ ≤ ∑ i ∈ Finset.range t, ⟪z i ω, x i ω - xBar t ω⟫_ℝ * (1 - ρHat) ^ (t - 1 - i)} ≤
      δ + Real.exp (-(τ / (4 * α + 8 * β_t * Real.log (3 * Real.exp 1 / δ) / τ))) := by
  have hx0_bot := hsf.stronglyMeasurable_x 0; have hxBar0_bot := hsf.stronglyMeasurable_xBar 0
  rw [hsf.filtration_zero] at hx0_bot hxBar0_bot
  obtain ⟨c₁, hc₁⟩ := stronglyMeasurable_bot_iff.1 hx0_bot
  obtain ⟨c₂, hc₂⟩ := stronglyMeasurable_bot_iff.1 hxBar0_bot
  have hconst : ∀ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 = ∫ ω', ‖x 0 ω' - xBar 0 ω'‖ ^ 2 ∂P := fun ω ↦ by
    rw [show (fun ω' ↦ ‖x 0 ω' - xBar 0 ω'‖ ^ 2) = fun _ ↦ ‖c₁ - c₂‖ ^ 2 by ext ω'; simp [hc₁, hc₂],
      integral_const, probReal_univ, one_smul]; simp [hc₁, hc₂]
  exact noise_martingale_tail_bound_random_init hf hr hγ0 hγ hγlip hxBar hrun hη
    (fun s _ ↦ hsf.stronglyMeasurable_x s) (fun s _ ↦ hsf.stronglyMeasurable_xBar s)
    (fun s _ ↦ hsf.isMartingaleDifference.stronglyMeasurable_succ s)
    (fun s _ ω ↦ hz_eq s ω) (fun ω ↦ (hconst ω).le) hgap.2.1 hgap.2.2.1
    (fun ω i hit ↦ hgap.2.2.2.1 ω i t hit) (fun i hit ↦ hgap.2.2.2.2.1 i t hit)
    (fun i hit ↦ (hgap.2.2.2.2.2 i t hit).2.1) (fun i hit ↦ (hgap.2.2.2.2.2 i t hit).2.2) hδ hτ

/-- High-probability self-regulating noise martingale bound (with `c = 6`) for arbitrary
`ℱ 0`-measurable initial states `x 0, xBar 0` (without assuming `ℱ 0 = ⊥`) and all `δ ∈ (0, 1]`. -/
theorem noise_martingale_high_prob_random_init {t : ℕ}
    (hf : ∀ ω k y, IsSmoothStronglyConvex μ L (f ω k y) (gradf ω k y)) (hr : InGamma0 r₀)
    (hγ0 : 0 ≤ γ) (hγ : γ < μ / 2)
    (hγlip : ∀ ω k x' y u, ‖gradf ω k x' u - gradf ω k y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ k ω, xBar k ω = eqPoint (f ω k) r₀)
    (hrun : ∀ ω, IsPSGRun (fun _ ↦ r₀) (fun _ ↦ η) (fun k ↦ g k ω) (fun k ↦ x k ω))
    (hη : η ≤ 1 / (2 * L)) (hx_meas : ∀ s ≤ t, StronglyMeasurable[ℱ s] (x s))
    (hxBar_meas : ∀ s ≤ t, StronglyMeasurable[ℱ s] (xBar s))
    (hz_meas : ∀ s < t, StronglyMeasurable[ℱ (s + 1)] (z s))
    (hz_eq : ∀ s < t, ∀ ω, z s ω = gradf ω s (x s ω) (x s ω) - g s ω)
    (hΔ : 0 < ΔBar) (hσ : 0 < σ) (hbdd : ∀ ω i, i < t → IsGradDriftBdd (gradf ω) i t)
    (hdrift : ∀ i < t, ∀ s : ℝ, 0 ≤ s → s ≤ (((μ - 2 * γ) * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2)⁻¹ →
      Integrable (fun ω ↦ Real.exp (s * gradDrift (gradf ω) i t ^ 2)) P ∧
        ∫ ω, Real.exp (s * gradDrift (gradf ω) i t ^ 2) ∂P ≤
          Real.exp (s * ((μ - 2 * γ) * ΔBar * ((t : ℝ) - (i : ℝ))) ^ 2))
    (hnoise_ce : ∀ i < t, P[z i | futSigma mΩ ℱ xBar i t] =ᵐ[P] 0)
    (hnoise_tail : ∀ i < t, ∀ τ' : ℝ, 0 < τ' →
      P[{ω | τ' ≤ ‖z i ω‖}.indicator (fun _ ↦ (1 : ℝ)) | futSigma mΩ ℱ xBar i t] ≤ᵐ[P]
        fun _ ↦ 2 * Real.exp (-2 * τ' ^ 2 / σ ^ 2))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η)
    let β_t : Ω → ℝ := fun ω ↦ noiseMartingaleBeta 6 σ μHat ΔBar η ρHat t (‖x 0 ω - xBar 0 ω‖ ^ 2)
    P.real {ω | 5 * Real.sqrt (8 * β_t ω) * Real.log (Real.exp 1 / δ) ≤
        ∑ i ∈ Finset.range t, ⟪z i ω, x i ω - xBar t ω⟫_ℝ * (1 - ρHat) ^ (t - 1 - i)} ≤ 2 * δ ∧
      1 - 2 * δ ≤ P.real {ω |
        ∑ i ∈ Finset.range t, ⟪z i ω, x i ω - xBar t ω⟫_ℝ * (1 - ρHat) ^ (t - 1 - i) <
          5 * Real.sqrt (8 * β_t ω) * Real.log (Real.exp 1 / δ)} ∧
      1 - 2 * δ ≤ P.real {ω |
        ∑ i ∈ Finset.range t, ⟪z i ω, x i ω - xBar t ω⟫_ℝ * (1 - ρHat) ^ (t - 1 - i) ≤
          5 * Real.sqrt (8 * β_t ω) * Real.log (Real.exp 1 / δ)} := by
  intro μHat ρHat β_t; obtain ⟨ω₀⟩ := nonempty_of_prob P
  have hη_pos := (hrun ω₀).pos_step 0; have hμHat : 0 < μHat := by dsimp only [μHat]; linarith
  obtain ⟨⟨hρ_pos, _⟩, h1ρ_raw, _, _⟩ := self_regulation_coeff_bounds (hf ω₀ 0 0).pos_mu
    (hf ω₀ 0 0).pos_L (hf ω₀ 0 0).mu_le_L hγ0 hγ hη_pos hη 0 t
  have h1ρ_pos : 0 < 1 - ρHat := by linarith [h1ρ_raw]
  let c₀ := Real.log (Real.exp 1 / δ); have hc₀_ge1 : 1 ≤ c₀ := one_le_log_exp_one_div hδ.1 hδ.2
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le zero_lt_one hc₀_ge1
  let τ : Ω → ℝ := fun ω ↦ 5 * Real.sqrt (8 * β_t ω) * c₀
  have hβ_pair := fun ω ↦ two_mul_le_noiseMartingaleBeta (c := 6) (t := t) (by norm_num) hσ hμHat
    hΔ hη_pos hρ_pos h1ρ_pos.le (sq_nonneg ‖x 0 ω - xBar 0 ω‖)
  have hτ_pos : ∀ ω, 0 < τ ω := fun ω ↦
    mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos (by norm_num) (hβ_pair ω).2))) hc₀_pos
  have hτ_meas : Measurable[ℱ 0] τ := by
    have hd0 : Measurable[ℱ 0] (fun ω ↦ ‖x 0 ω - xBar 0 ω‖ ^ 2) :=
      (((hx_meas 0 (Nat.zero_le _)).sub (hxBar_meas 0 (Nat.zero_le _))).norm.pow 2).measurable
    let _ : MeasurableSpace Ω := ℱ 0
    have hβm : Measurable[ℱ 0] β_t := by
      simp only [β_t, noiseMartingaleBeta_def]
      exact (((measurable_const.mul (hd0.add measurable_const)).mul measurable_const).add
        measurable_const).add measurable_const
    exact (measurable_const.mul (Real.continuous_sqrt.measurable.comp
      (measurable_const.mul hβm))).mul measurable_const
  have hlog3_le : Real.log (3 * Real.exp 1 / δ) ≤ 3 * c₀ := by
    have hlog3_le2 : Real.log 3 ≤ 2 := (Real.log_le_iff_le_exp (by norm_num)).2 <| by
      have hsq := pow_le_pow_left₀ zero_le_two
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1) 2
      rw [sq (Real.exp 1), ← Real.exp_add] at hsq; norm_num at hsq; linarith
    rw [show 3 * Real.exp 1 / δ = 3 * (Real.exp 1 / δ) by ring,
      Real.log_mul (by norm_num) (div_pos (Real.exp_pos 1) hδ.1).ne']
    change Real.log 3 + c₀ ≤ 3 * c₀; linarith
  have hlog3_pos := log_three_mul_exp_one_div_pos hδ
  have htail_c0 := noise_martingale_tail_bound_of_measurable_zero (c₀ := c₀) hf hr hγ0 hγ hγlip
    hxBar hrun hη hx_meas hxBar_meas hz_meas hz_eq hΔ hσ hbdd hdrift hnoise_ce hnoise_tail hδ
    hτ_meas hτ_pos fun ω ↦ by
      have hβω : 0 < β_t ω := (hβ_pair ω).2
      let α := 3 * η * (6 * σ) ^ 2 / ρHat; let sβ := Real.sqrt (8 * β_t ω)
      have hsβ_pos : 0 < sβ := Real.sqrt_pos.2 (by positivity)
      have h4α_le : 4 * α ≤ 3 * sβ := by
        have hsq : (4 * η * (6 * σ) ^ 2 / ρHat) ^ 2 ≤ 8 * β_t ω := by
          have hm := mul_le_mul_of_nonneg_left (hβ_pair ω).1 (by norm_num : (0 : ℝ) ≤ 8)
          linarith [hm, show (4 * η * (6 * σ) ^ 2 / ρHat) ^ 2 =
            8 * (2 * η ^ 2 * (6 * σ) ^ 4 / ρHat ^ 2) by ring_nf]
        linarith [Real.le_sqrt_of_sq_le hsq,
          show 4 * α = 3 * (4 * η * (6 * σ) ^ 2 / ρHat) by dsimp only [α]; ring]
      have h8β_le : 8 * β_t ω * Real.log (3 * Real.exp 1 / δ) / τ ω ≤ 2 * sβ := by
        have hm := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog3_le (by positivity : 0 ≤ 8 * β_t ω)) (hτ_pos ω).le
        have hsq_sβ : sβ ^ 2 = 8 * β_t ω := Real.sq_sqrt (by positivity)
        have heq : 8 * β_t ω * (3 * c₀) / τ ω = (3 / 5) * sβ := by
          change 8 * β_t ω * (3 * c₀) / (5 * sβ * c₀) = (3 / 5) * sβ
          rw [← hsq_sβ]; field_simp [hsβ_pos.ne', hc₀_pos.ne']
        linarith
      have hden_pos : 0 < 4 * α + 8 * β_t ω * Real.log (3 * Real.exp 1 / δ) / τ ω :=
        add_pos (by dsimp only [α]; positivity)
          (div_pos (mul_pos (by positivity) hlog3_pos) (hτ_pos ω))
      calc c₀ = (5 * sβ * c₀) / (5 * sβ) := by field_simp [hsβ_pos.ne']
        _ ≤ τ ω / (4 * α + 8 * β_t ω * Real.log (3 * Real.exp 1 / δ) / τ ω) :=
            div_le_div_of_nonneg_left (hτ_pos ω).le hden_pos (by linarith)
  have hexp_le : Real.exp (-c₀) ≤ δ := by
    rw [Real.exp_neg, Real.exp_log (div_pos (Real.exp_pos 1) hδ.1), inv_div]
    exact div_le_self hδ.1.le (Real.one_le_exp zero_le_one)
  have htail : P.real {ω | τ ω ≤
      ∑ i ∈ Finset.range t, ⟪z i ω, x i ω - xBar t ω⟫_ℝ * (1 - ρHat) ^ (t - 1 - i)} ≤ 2 * δ := by
    linarith [htail_c0, hexp_le]
  exact ⟨htail, prob_compl_ge_of_le htail⟩

end NoiseMartingaleTail

universe u v

/-- **Noise martingale tail bound (`prop:tailbd1`)**: there exists an absolute constant `c > 0`
(`c = 6`) independent of all spaces, measures, and problem parameters such that under
`IsStochasticFramework`, `HasFuncGapSubgaussian`, static regularizer `r₀`, `0 ≤ γ < μ / 2`, and
step size `η ≤ 1 / (2 * L)`, the noise martingale sum satisfies the generalized Freedman tail bound
for all `t : ℕ`, `δ ∈ (0, 1)`, and `τ > 0`. -/
theorem noise_martingale_tail_bound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
        [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
        {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ η : ℝ}
        {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H} {r₀ : H → EReal}
        {x g xBar z : ℕ → Ω → H},
        (∀ ω k y, IsSmoothStronglyConvex μ L (f ω k y) (gradf ω k y)) →
        InGamma0 r₀ → 0 ≤ γ → γ < μ / 2 →
        (∀ ω k x' y u, ‖gradf ω k x' u - gradf ω k y u‖ ≤ γ * ‖x' - y‖) →
        (∀ k ω, xBar k ω = eqPoint (f ω k) r₀) →
        (∀ ω, IsPSGRun (fun _ ↦ r₀) (fun _ ↦ η) (fun k ↦ g k ω) (fun k ↦ x k ω)) →
        IsStochasticFramework P ℱ x xBar z →
        (∀ k ω, z k ω = gradf ω k (x k ω) (x k ω) - g k ω) →
        HasFuncGapSubgaussian P ℱ gradf z xBar (μ - 2 * γ) ΔBar σ →
        η ≤ 1 / (2 * L) →
        ∀ (t : ℕ) {δ : ℝ}, δ ∈ Set.Ioo 0 1 → ∀ {τ : ℝ}, 0 < τ →
          let μHat := μ - 2 * γ; let ρHat := μHat * η / (2 - μ * η)
          let α := 3 * η * (c * σ) ^ 2 / ρHat
          let β_t := noiseMartingaleBeta c σ μHat ΔBar η ρHat t
            (∫ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ∂P)
          P.real {ω | τ ≤
              ∑ i ∈ Finset.range t, ⟪z i ω, x i ω - xBar t ω⟫_ℝ * (1 - ρHat) ^ (t - 1 - i)} ≤
            δ + Real.exp (-(τ / (4 * α + 8 * β_t * Real.log (3 * Real.exp 1 / δ) / τ))) := by
  refine ⟨6, by norm_num, ?_⟩
  intro H _ _ _ _ _ _ _ Ω mΩ P _ ℱ μ L γ ΔBar σ η f gradf r₀ x g xBar z
    hf hr hγ0 hγ hγlip hxBar hrun hsf hz_eq hgap hη t δ hδ τ hτ
  exact noise_martingale_tail_bound_six hf hr hγ0 hγ hγlip hxBar hrun hsf hz_eq hgap hη t
    ⟨hδ.1, hδ.2.le⟩ hτ

end Papers.arxiv_2108_07356

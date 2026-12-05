module

public import Papers.arxiv_2110_11643.Defs

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Fractional Moments: Main Integration-by-Parts Identity and Furdui Zeta Series

This module formalizes Lemma 1 (`\label{Lem:main}`) of Óscar Ciaurri, *Fractional moments*
(`arXiv:2110.11643`), expressing $I_k f$ via $k + 2$ integrations by parts in terms of the
boundary derivatives $f^{(j)}(0)$, $f^{(j)}(1)$, the sequence $\alpha_{k-j}$, and
$\int_0^1 f^{(k+2)}(x)\log\Gamma(x + 1)\,dx$, together with the Section 1 Furdui zeta-series
and closed-form evaluations for monomial fractional moments $f(x) = x^m$.

## Main declarations

- `Papers.«arxiv-2110.11643».fractionalMoment_eq_of_differentiableOn`,
  `Papers.«arxiv-2110.11643».fractionalMoment_eq_of_contDiffOn`,
  `Papers.«arxiv-2110.11643».fractionalMoment_eq_of_contDiff`: main integration-by-parts
  identity for $I_k f$ under sharp differentiability/integrability hypotheses on $[0, 1]$,
  $C^{k+2}([0, 1])$ regularity, and global $C^{k+2}(\mathbb{R})$ regularity.
- `Papers.«arxiv-2110.11643».hasSum_fractionalMoment_pow`,
  `Papers.«arxiv-2110.11643».fractionalMoment_pow_eq_tsum`,
  `Papers.«arxiv-2110.11643».fractionalMoment_id_eq`,
  `Papers.«arxiv-2110.11643».hasSum_zeta_sub_one_div`,
  `Papers.«arxiv-2110.11643».tsum_zeta_sub_one_div`,
  `Papers.«arxiv-2110.11643».fractionalMoment_pow_succ_eq`: Furdui zeta-series representation of
  $\int_0^1 x^k \{1/x\}^m\,dx$ for all $k, m \in \mathbb{N}$, the shifted zeta series
  $\sum_{j=1}^\infty (\zeta(j + 1) - 1)/(j + 1) = 1 - \gamma$, and the closed form for
  $m = k + 1$.

## Source correspondence

- `main.tex`, Section 1 (lines 47–84):
  - `\eqref{eq:Furdui-zetas}` (line 59): `hasSum_fractionalMoment_pow`,
    `fractionalMoment_pow_eq_tsum`.
  - Display on line 63: `fractionalMoment_id_eq`, `hasSum_zeta_sub_one_div`,
    `tsum_zeta_sub_one_div`.
  - Display on line 67: `fractionalMoment_pow_succ_eq`.
- `main.tex`, Section 2 (`\label{sec:main}`, lines 86–134):
  - `\label{Lem:main}` (lines 90–98): `fractionalMoment_eq_of_differentiableOn`,
    `fractionalMoment_eq_of_contDiffOn`, `fractionalMoment_eq_of_contDiff`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Nat Topology

namespace Papers.arxiv_2110_11643

/-! ### Section 2: Main integration-by-parts lemma -/

private lemma polygamma_one_arg_eq_alphaSeq (m : ℕ) :
    Real.polygamma m 1 = (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) * alphaSeq m := by
  rcases eq_or_ne m 0 with rfl | hm
  · have h := polygamma_zero_nat_eq (n := 1) le_rfl
    simp only [Nat.cast_one, Nat.sub_self] at h
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero] at h
    simp [h]
  · rw [alphaSeq_eq_of_ne_zero hm]
    have h := polygamma_nat_eq_zeta_sub (Nat.one_le_iff_ne_zero.mpr hm) (n := 1) le_rfl
    simp only [Nat.cast_one, Nat.sub_self] at h
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_zero] at h
    exact h

private lemma polygamma_two_arg_eq_alphaSeq (m : ℕ) :
    Real.polygamma m 2 = (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) * (alphaSeq m - 1) := by
  rcases eq_or_ne m 0 with rfl | hm
  · have h := polygamma_zero_nat_eq (n := 2) (by omega)
    norm_num at h
    simp [h]; ring
  · rw [alphaSeq_eq_of_ne_zero hm]
    have h := polygamma_nat_eq_zeta_sub (Nat.one_le_iff_ne_zero.mpr hm) (n := 2) (by omega)
    simp only [Nat.cast_ofNat, Finset.Icc_self, Finset.sum_singleton,
      Nat.cast_one, one_pow, div_one] at h
    exact h

private lemma fractionalMoment_eq_polygamma_integral (k : ℕ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    fractionalMoment k f =
      ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
        ∫ s in (0 : ℝ)..1, f s * Real.polygamma (k + 1) (s + 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hC_nn : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0 ⟨le_rfl, zero_le_one⟩)
  let F : ℕ → ℝ → ℝ := fun n s ↦ f s / ((n : ℝ) + 1 + s) ^ (k + 2)
  let bound : ℕ → ℝ → ℝ := fun n _ ↦ C / ((n : ℝ) + 1) ^ (k + 2)
  have hb_sum : Summable fun n : ℕ ↦ C / ((n : ℝ) + 1) ^ (k + 2) := by
    have hs := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k + 2))
    exact (hs.mul_left C).congr fun n ↦ by push_cast; ring
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    have hcont : ContinuousOn (F n) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      refine hf.div ((continuousOn_const.add continuousOn_id).pow (k + 2)) fun s hs ↦ ?_
      exact pow_ne_zero (k + 2) (by linarith [hs.1])
    exact (intervalIntegrable_iff.mp (hcont.intervalIntegrable (μ := volume))).aestronglyMeasurable
  have hdct := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0 : ℝ)) (b := 1)
    (f := fun s ↦ ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
      (f s * Real.polygamma (k + 1) (s + 1)))
    bound hF_meas
    (fun n ↦ ae_of_all _ fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      dsimp [F, bound]
      have hden_nn : 0 ≤ ((n : ℝ) + 1 + s) ^ (k + 2) :=
        pow_nonneg (by linarith [hs.1, Nat.cast_nonneg (α := ℝ) n]) (k + 2)
      rw [abs_div, abs_of_nonneg hden_nn]
      have hden : ((n : ℝ) + 1) ^ (k + 2) ≤ ((n : ℝ) + 1 + s) ^ (k + 2) :=
        pow_le_pow_left₀ (by positivity) (by linarith [hs.1]) (k + 2)
      exact div_le_div₀ hC_nn (by simpa [Real.norm_eq_abs] using hC s ⟨hs.1.le, hs.2⟩)
        (by positivity) hden)
    (ae_of_all _ fun _ _ ↦ hb_sum)
    (intervalIntegrable_const (c := ∑' n : ℕ, C / ((n : ℝ) + 1) ^ (k + 2)))
    (ae_of_all _ fun s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hs
      have hp := (Real.hasSum_polygamma_of_pos (m := k + 1) (by omega)
        (by linarith [hs.1] : 0 < s + 1)).mul_left
        (((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) * f s)
      rw [mul_assoc] at hp
      refine hp.congr_fun fun n ↦ ?_
      dsimp [F]
      have hfac : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 2) = 1 := by
        rw [← pow_add, show k + (k + 2) = 2 * (k + 1) by ring, pow_mul]; norm_num
      rw [show s + 1 + (n : ℝ) = (n : ℝ) + 1 + s by ring]
      exact (calc
        (-1 : ℝ) ^ k / ((k + 1).factorial : ℝ) * f s *
            ((-1 : ℝ) ^ (k + 2) * ((k + 1).factorial : ℝ) / ((n : ℝ) + 1 + s) ^ (k + 2))
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 2)) *
              (((k + 1).factorial : ℝ) / ((k + 1).factorial : ℝ)) *
              (f s / ((n : ℝ) + 1 + s) ^ (k + 2)) := by ring
        _ = f s / ((n : ℝ) + 1 + s) ^ (k + 2) := by
            rw [hsign, div_self hfac, one_mul, one_mul]).symm)
  rw [intervalIntegral.integral_const_mul] at hdct
  exact (hasSum_subinterval_fractionalMoment k hf).unique hdct

/-- **Main integration-by-parts identity for fractional moments** (sharp differentiability form):
if the iterated derivatives $f^{(j)}$ within $[0, 1]$ are differentiable on $[0, 1]$ for all
$j \le k + 1$ and $f^{(k + 2)}$ within $[0, 1]$ is interval-integrable on $[0, 1]$, then
$$I_k f = \frac{1}{(k + 1)!}\left(\sum_{j=0}^k (k - j)!\bigl(f^{(j)}(0)\alpha_{k - j} -
f^{(j)}(1)(\alpha_{k - j} - 1)\bigr) + \int_0^1 f^{(k + 2)}(x)\log\Gamma(x + 1)\,dx\right).$$ -/
theorem fractionalMoment_eq_of_differentiableOn (k : ℕ) {f : ℝ → ℝ}
    (hf : ∀ j ≤ k + 1, DifferentiableOn ℝ (iteratedDerivWithin j f (Icc 0 1)) (Icc 0 1))
    (hf_int : IntervalIntegrable (iteratedDerivWithin (k + 2) f (Icc 0 1)) volume 0 1) :
    fractionalMoment k f =
      ((k + 1).factorial : ℝ)⁻¹ *
        (∑ j ∈ Finset.range (k + 1),
            ((k - j).factorial : ℝ) *
              (iteratedDerivWithin j f (Icc 0 1) 0 * alphaSeq (k - j) -
                iteratedDerivWithin j f (Icc 0 1) 1 * (alphaSeq (k - j) - 1)) +
          ∫ x in (0 : ℝ)..1,
            iteratedDerivWithin (k + 2) f (Icc 0 1) x * Real.log (Real.Gamma (x + 1))) := by
  let u : ℕ → ℝ → ℝ := fun j ↦ iteratedDerivWithin j f (Icc 0 1)
  have hu0 : u 0 = f := iteratedDerivWithin_zero
  have hf0_cont : ContinuousOn f (Icc 0 1) := by
    rw [← hu0]; exact (hf 0 (Nat.zero_le _)).continuousOn
  have hu_deriv {j : ℕ} (hj : j ≤ k + 1) :
      ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivWithinAt (u j) (u (j + 1) x) (uIcc (0 : ℝ) 1) x := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    dsimp [u]
    rw [iteratedDerivWithin_succ]
    exact (hf j hj x hx).hasDerivWithinAt
  have hu_int {j : ℕ} (hj : j ≤ k) : IntervalIntegrable (u (j + 1)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (hf (j + 1) (by omega)).continuousOn
  have hψ_deriv (m : ℕ) : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ Real.polygamma m (s + 1))
        (Real.polygamma (m + 1) (x + 1)) (uIcc (0 : ℝ) 1) x := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have hreg : ∀ n : ℕ, x + 1 + n ≠ 0 := fun n ↦ by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hd := ((Real.differentiableAt_polygamma m hreg).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const (1 : ℝ))).congr_deriv (by rw [← Real.polygamma_succ, mul_one])
    exact hd.hasDerivWithinAt
  have hψ_int (m : ℕ) :
      IntervalIntegrable (fun s ↦ Real.polygamma m (s + 1)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (Real.contDiffOn_polygamma_Ioi m).continuousOn.comp
      (continuousOn_id.add continuousOn_const) fun s hs ↦ mem_Ioi.mpr (by linarith [hs.1])
  have hibp_loop : ∀ r ≤ k + 1,
      (∫ s in (0 : ℝ)..1, f s * Real.polygamma (k + 1) (s + 1)) =
        (∑ j ∈ Finset.range r,
          (-1 : ℝ) ^ j * (u j 1 * Real.polygamma (k - j) 2 - u j 0 * Real.polygamma (k - j) 1)) +
          (-1 : ℝ) ^ r * ∫ s in (0 : ℝ)..1, u r s * Real.polygamma (k + 1 - r) (s + 1) := by
    intro r hr
    induction r with
    | zero => simp [hu0]
    | succ r ih =>
      rw [ih (by omega)]
      have hksub : k + 1 - r = (k - r) + 1 := by omega
      have hstep := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
        (hu_deriv (j := r) (by omega)) (hψ_deriv (k - r)) (hu_int (by omega)) (hψ_int ((k - r) + 1))
      rw [hksub, hstep, show (1 : ℝ) + 1 = 2 by norm_num, zero_add, Finset.sum_range_succ,
        show k + 1 - (r + 1) = k - r by omega, pow_succ]
      ring
  have hibp_k1 := hibp_loop (k + 1) le_rfl
  rw [Nat.sub_self] at hibp_k1
  have hlog_deriv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ Real.log (Real.Gamma (s + 1)))
        (Real.polygamma 0 (x + 1)) (uIcc (0 : ℝ) 1) x := by
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have hreg : ∀ m : ℕ, x + 1 ≠ -(m : ℝ) := fun m ↦ by
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]
    have h1 := Real.hasDerivAt_log_Gamma hreg
    have h2 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 x := (hasDerivAt_id' x).add_const (1 : ℝ)
    have hcomp := h1.comp x h2
    have hd : HasDerivAt (fun s ↦ Real.log (Real.Gamma (s + 1))) (Real.polygamma 0 (x + 1)) x :=
      hcomp.congr_deriv (by rw [← Real.polygamma_zero, mul_one])
    exact hd.hasDerivWithinAt
  have hfinal := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (hu_deriv (j := k + 1) le_rfl) hlog_deriv hf_int (hψ_int 0)
  have hΓ2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hΓ2, zero_add, Real.Gamma_one, Real.log_one] at hfinal
  simp only [mul_zero, sub_zero, zero_sub] at hfinal
  rw [fractionalMoment_eq_polygamma_integral k hf0_cont, hibp_k1, hfinal]
  have hsum_eq : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ k *
      ((-1 : ℝ) ^ j * (u j 1 * Real.polygamma (k - j) 2 - u j 0 * Real.polygamma (k - j) 1)) =
      ∑ j ∈ Finset.range (k + 1), ((k - j).factorial : ℝ) *
        (u j 0 * alphaSeq (k - j) - u j 1 * (alphaSeq (k - j) - 1)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [polygamma_one_arg_eq_alphaSeq (k - j), polygamma_two_arg_eq_alphaSeq (k - j)]
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j + 1) = -1 := by
      rw [← pow_add, ← pow_add, show k + j + (k - j + 1) = 2 * k + 1 by omega, pow_succ, pow_mul]
      norm_num
    calc
      (-1 : ℝ) ^ k * ((-1 : ℝ) ^ j *
          (u j 1 * ((-1 : ℝ) ^ (k - j + 1) * ((k - j).factorial : ℝ) * (alphaSeq (k - j) - 1)) -
            u j 0 * ((-1 : ℝ) ^ (k - j + 1) * ((k - j).factorial : ℝ) * alphaSeq (k - j))))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j + 1)) * ((k - j).factorial : ℝ) *
            (u j 1 * (alphaSeq (k - j) - 1) - u j 0 * alphaSeq (k - j)) := by ring
      _ = ((k - j).factorial : ℝ) *
            (u j 0 * alphaSeq (k - j) - u j 1 * (alphaSeq (k - j) - 1)) := by rw [hsign]; ring
  have hint_sign : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (k + 1) *
      -(∫ x in (0 : ℝ)..1, u (k + 2) x * Real.log (Real.Gamma (x + 1)))) =
      ∫ x in (0 : ℝ)..1, u (k + 2) x * Real.log (Real.Gamma (x + 1)) := by
    have hs : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by
      rw [← pow_add, show k + (k + 1) = 2 * k + 1 by ring, pow_succ, pow_mul]; norm_num
    calc
      (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (k + 1) *
          -(∫ x in (0 : ℝ)..1, u (k + 2) x * Real.log (Real.Gamma (x + 1))))
        = -((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1)) *
            ∫ x in (0 : ℝ)..1, u (k + 2) x * Real.log (Real.Gamma (x + 1)) := by ring
      _ = ∫ x in (0 : ℝ)..1, u (k + 2) x * Real.log (Real.Gamma (x + 1)) := by rw [hs]; ring
  rw [div_eq_mul_inv, mul_comm ((-1 : ℝ) ^ k), mul_assoc, mul_add, Finset.mul_sum, hsum_eq,
    hint_sign]

/-- **$C^{k+2}([0, 1])$ specialization of the main fractional-moment identity**: if
$f \in C^{k + 2}([0, 1])$, then $I_k f$ is given by the boundary zeta/Euler–Mascheroni sum and
the $\log \Gamma(x + 1)$ integral without any separate integrability hypothesis. -/
theorem fractionalMoment_eq_of_contDiffOn (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (k + 2) f (Icc 0 1)) :
    fractionalMoment k f =
      ((k + 1).factorial : ℝ)⁻¹ *
        (∑ j ∈ Finset.range (k + 1),
            ((k - j).factorial : ℝ) *
              (iteratedDerivWithin j f (Icc 0 1) 0 * alphaSeq (k - j) -
                iteratedDerivWithin j f (Icc 0 1) 1 * (alphaSeq (k - j) - 1)) +
          ∫ x in (0 : ℝ)..1,
            iteratedDerivWithin (k + 2) f (Icc 0 1) x * Real.log (Real.Gamma (x + 1))) := by
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  refine fractionalMoment_eq_of_differentiableOn k (fun j hj ↦ ?_) ?_
  · exact hf.differentiableOn_iteratedDerivWithin
      (show (j : ℕ∞ω) < (k : ℕ∞ω) + 2 by exact_mod_cast (by omega : j < k + 2)) hs
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hf.continuousOn_iteratedDerivWithin
      (show ((k + 2 : ℕ) : ℕ∞ω) ≤ (k : ℕ∞ω) + 2 by exact_mod_cast le_rfl) hs

/-- **Global $C^{k+2}(\mathbb{R})$ specialization of the main fractional-moment identity**: if
$f \in C^{k + 2}(\mathbb{R})$, then $I_k f$ is expressed directly in terms of `iteratedDeriv`. -/
theorem fractionalMoment_eq_of_contDiff (k : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (k + 2) f) :
    fractionalMoment k f =
      ((k + 1).factorial : ℝ)⁻¹ *
        (∑ j ∈ Finset.range (k + 1),
            ((k - j).factorial : ℝ) *
              (iteratedDeriv j f 0 * alphaSeq (k - j) -
                iteratedDeriv j f 1 * (alphaSeq (k - j) - 1)) +
          ∫ x in (0 : ℝ)..1,
            iteratedDeriv (k + 2) f x * Real.log (Real.Gamma (x + 1))) := by
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hwithin {j : ℕ} (hj : j ≤ k + 2) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
      iteratedDerivWithin j f (Icc 0 1) x = iteratedDeriv j f x :=
    iteratedDerivWithin_eq_iteratedDeriv hs
      (hf.contDiffAt.of_le (show (j : ℕ∞ω) ≤ (k : ℕ∞ω) + 2 by exact_mod_cast hj)) hx
  rw [fractionalMoment_eq_of_contDiffOn k hf.contDiffOn]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [hwithin (by omega) ⟨le_rfl, zero_le_one⟩, hwithin (by omega) ⟨zero_le_one, le_rfl⟩]
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [hwithin le_rfl hx]

/-! ### Section 1: Monomial fractional moments and shifted zeta-series identities -/

private lemma integral_pow_mul_one_sub_pow (m j : ℕ) :
    (∫ s in (0 : ℝ)..1, s ^ m * (1 - s) ^ j) =
      (m.factorial : ℝ) * (j.factorial : ℝ) / ((m + j + 1).factorial : ℝ) := by
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (a := (m : ℝ) + 1) (b := (j : ℝ) + 1)
    (by positivity) (by positivity)
  have hcongr : (∫ s in (0 : ℝ)..1, s ^ m * (1 - s) ^ j) =
      ∫ s in (0 : ℝ)..1, s ^ (((m : ℝ) + 1) - 1) * (1 - s) ^ (((j : ℝ) + 1) - 1) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [add_sub_cancel_right, add_sub_cancel_right, Real.rpow_natCast, Real.rpow_natCast]
  rw [hcongr, hbeta, ProbabilityTheory.beta,
    show ((m : ℝ) + 1) + ((j : ℝ) + 1) = ((m + j + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

private lemma hasSum_one_div_nat_add_two_pow {r : ℕ} (hr : 1 ≤ r) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ (r + 1)) ((riemannZeta ((r : ℂ) + 1)).re - 1) := by
  have hs : (1 : ℝ) < (r : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hr
  have hz := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hs
  rw [show (((r : ℝ) + 1 : ℝ) : ℂ) = (r : ℂ) + 1 by push_cast; rfl] at hz
  have h1 : HasSum (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ (r + 1)) (riemannZeta ((r : ℂ) + 1)).re := by
    refine hz.congr_fun fun k ↦ ?_
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [Real.rpow_neg hk.le, show (r : ℝ) + 1 = ((r + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast, one_div]
  have h := (hasSum_nat_add_iff' 1).mpr h1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, div_one] at h
  exact h.congr_fun fun n ↦ by congr 2; push_cast; ring

/-- **Furdui zeta-series representation for monomial fractional moments**: for all
$k, m \in \mathbb{N}$,
$$\int_0^1 x^k \{1/x\}^m\,dx = \sum_{j=0}^\infty \frac{m!}{(k + 1)!}
  \frac{(k + j + 1)!}{(m + j + 1)!}\bigl(\mathrm{Re}\,\zeta(k + j + 2) - 1\bigr).$$ -/
theorem hasSum_fractionalMoment_pow (k m : ℕ) :
    HasSum
      (fun j : ℕ ↦
        (m.factorial : ℝ) / ((k + 1).factorial : ℝ) *
          (((k + j + 1).factorial : ℝ) / ((m + j + 1).factorial : ℝ) *
            ((riemannZeta ((k : ℂ) + (j : ℂ) + 2)).re - 1)))
      (fractionalMoment k (fun x ↦ x ^ m)) := by
  let c : ℕ → ℕ → ℝ := fun n j ↦
    (m.factorial : ℝ) / ((k + 1).factorial : ℝ) *
      (((k + j + 1).factorial : ℝ) / ((m + j + 1).factorial : ℝ) *
        (1 / ((n : ℝ) + 2) ^ (k + j + 2)))
  have hc_nn (n j : ℕ) : 0 ≤ c n j := by dsimp [c]; positivity
  let I : ℕ → ℝ := fun n ↦ ∫ s in (0 : ℝ)..1, s ^ m / ((n : ℝ) + 1 + s) ^ (k + 2)
  have hI_nn (n : ℕ) : 0 ≤ I n := by
    dsimp [I]
    refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
    have hden : 0 < (n : ℝ) + 1 + s := by linarith [hs.1]
    exact div_nonneg (pow_nonneg hs.1 m) (pow_nonneg hden.le (k + 2))
  have hrow (n : ℕ) : HasSum (fun j ↦ c n j) (I n) := by
    let F : ℕ → ℝ → ℝ := fun j s ↦
      (((k + j + 1).choose (k + 1) : ℝ) / ((n : ℝ) + 2) ^ (k + j + 2)) * (s ^ m * (1 - s) ^ j)
    let bound : ℕ → ℝ → ℝ := fun j _ ↦ ((j + (k + 1)).choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ j
    have hb_sum : Summable fun j : ℕ ↦ ((j + (k + 1)).choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ j :=
      (hasSum_choose_mul_geometric_of_norm_lt_one (k + 1)
        (r := (1 / 2 : ℝ)) (by norm_num)).summable
    have hF_meas (j : ℕ) : AEStronglyMeasurable (F j) (volume.restrict (uIoc (0 : ℝ) 1)) :=
      (by fun_prop : Measurable (F j)).aestronglyMeasurable
    have hdct := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
      (a := (0 : ℝ)) (b := 1)
      (f := fun s ↦ s ^ m / ((n : ℝ) + 1 + s) ^ (k + 2))
      bound hF_meas
      (fun j ↦ ae_of_all _ fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        have hs0 : 0 ≤ s := hs.1.le
        have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
        have hratio : (1 - s) / ((n : ℝ) + 2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        have hF_nn : 0 ≤ F j s := by dsimp [F]; positivity
        rw [Real.norm_of_nonneg hF_nn]
        dsimp [F, bound]
        have hpow_le : (1 - s) ^ j / ((n : ℝ) + 2) ^ j ≤ (1 / 2 : ℝ) ^ j := by
          rw [← div_pow]
          exact pow_le_pow_left₀ (by positivity) hratio j
        have hsm_le : s ^ m ≤ 1 := pow_le_one₀ hs0 hs.2
        have hn2_ge : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ (k + 2) :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hfac_eq : k + j + 1 = j + (k + 1) := by ring
        rw [hfac_eq, show k + j + 2 = (k + 2) + j by ring, pow_add]
        calc
          (((j + (k + 1)).choose (k + 1) : ℝ) / (((n : ℝ) + 2) ^ (k + 2) * ((n : ℝ) + 2) ^ j)) *
              (s ^ m * (1 - s) ^ j)
            = (((j + (k + 1)).choose (k + 1) : ℝ) * ((1 - s) ^ j / ((n : ℝ) + 2) ^ j)) *
                (s ^ m / ((n : ℝ) + 2) ^ (k + 2)) := by
              have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
              field_simp [hn2]
          _ ≤ (((j + (k + 1)).choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ j) * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity)) ?_
                (by positivity) (by positivity)
              exact div_le_one_of_le₀ (hsm_le.trans hn2_ge) (by positivity)
          _ = ((j + (k + 1)).choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ j := mul_one _)
      (ae_of_all _ fun _ _ ↦ hb_sum)
      (intervalIntegrable_const
        (c := ∑' j : ℕ, ((j + (k + 1)).choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ j))
      (ae_of_all _ fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        let r : ℝ := (1 - s) / ((n : ℝ) + 2)
        have hr_nn : 0 ≤ r := div_nonneg (sub_nonneg.mpr hs.2) (by positivity)
        have hr_lt : ‖r‖ < 1 := by
          rw [Real.norm_of_nonneg hr_nn, div_lt_one (by positivity)]
          linarith [hs.1]
        have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one (k + 1) hr_lt).mul_left
          (s ^ m / ((n : ℝ) + 2) ^ (k + 2))
        have hrhs : s ^ m / ((n : ℝ) + 2) ^ (k + 2) * (1 / (1 - r) ^ (k + 2)) =
            s ^ m / ((n : ℝ) + 1 + s) ^ (k + 2) := by
          have h1r : ((n : ℝ) + 2) * (1 - r) = (n : ℝ) + 1 + s := by
            dsimp [r]; field_simp [show ((n : ℝ) + 2) ≠ 0 by positivity]; ring
          rw [mul_one_div, div_div, ← mul_pow, h1r]
        rw [hrhs] at hgeom
        refine hgeom.congr_fun fun j ↦ ?_
        dsimp [F, r]
        rw [div_pow, show j + (k + 1) = k + j + 1 by ring,
          show k + j + 2 = (k + 2) + j by ring, pow_add]
        have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hn2])
    refine hdct.congr_fun fun j ↦ ?_
    dsimp [F, c]
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow]
    have hchoose : ((k + j + 1).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) *
        (j.factorial : ℝ) = ((k + j + 1).factorial : ℝ) := by
      have hc_nat := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ k + j + 1)
      rw [show k + j + 1 - (k + 1) = j by omega] at hc_nat
      exact_mod_cast hc_nat
    have hk1_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmj1_ne : ((m + j + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn_ne : ((n : ℝ) + 2) ^ (k + j + 2) ≠ 0 := by positivity
    field_simp [hk1_ne, hmj1_ne, hn_ne]
    rw [← hchoose]
    ring
  let T : ℕ → ℝ := fun j ↦
    (m.factorial : ℝ) / ((k + 1).factorial : ℝ) *
      (((k + j + 1).factorial : ℝ) / ((m + j + 1).factorial : ℝ) *
        ((riemannZeta ((k : ℂ) + (j : ℂ) + 2)).re - 1))
  have hcol (j : ℕ) : HasSum (fun n ↦ c n j) (T j) := by
    have hz := (hasSum_one_div_nat_add_two_pow (r := k + j + 1) (by omega)).mul_left
      ((m.factorial : ℝ) / ((k + 1).factorial : ℝ) *
        (((k + j + 1).factorial : ℝ) / ((m + j + 1).factorial : ℝ)))
    rw [show ((k + j + 1 : ℕ) : ℂ) + 1 = (k : ℂ) + (j : ℂ) + 2 by push_cast; ring,
      mul_assoc] at hz
    exact hz.congr_fun fun n ↦ by dsimp [c]; ring
  have hT_nn (j : ℕ) : 0 ≤ T j := by
    rw [← (hcol j).tsum_eq]
    exact tsum_nonneg fun n ↦ hc_nn n j
  have hI_sum : HasSum I (fractionalMoment k (fun x ↦ x ^ m)) :=
    hasSum_subinterval_fractionalMoment k (continuousOn_id.pow m)
  have hmom_nn : 0 ≤ fractionalMoment k (fun x ↦ x ^ m) := by
    rw [← hI_sum.tsum_eq]
    exact tsum_nonneg hI_nn
  have henn : ∑' j : ℕ, ENNReal.ofReal (T j) =
      ENNReal.ofReal (fractionalMoment k (fun x ↦ x ^ m)) := by
    have h1 : ∀ j, ENNReal.ofReal (T j) = ∑' n : ℕ, ENNReal.ofReal (c n j) := fun j ↦ by
      rw [← (hcol j).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hc_nn n j) (hcol j).summable]
    have h2 : ∀ n, ∑' j : ℕ, ENNReal.ofReal (c n j) = ENNReal.ofReal (I n) := fun n ↦ by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hc_nn n j) (hrow n).summable, (hrow n).tsum_eq]
    simp_rw [h1]
    rw [tsum_comm]
    simp_rw [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg hI_nn hI_sum.summable, hI_sum.tsum_eq]
  have hT_summable : Summable T := by
    refine summable_of_sum_le hT_nn (c := fractionalMoment k (fun x ↦ x ^ m)) fun s ↦ ?_
    have hle : ∑ j ∈ s, ENNReal.ofReal (T j) ≤ ∑' j : ℕ, ENNReal.ofReal (T j) :=
      sum_le_tsum s
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hT_nn j, henn] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hmom_nn).mp hle
  have htsum_eq : ∑' j : ℕ, T j = fractionalMoment k (fun x ↦ x ^ m) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hT_nn hT_summable] at henn
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hT_nn) hmom_nn).mp henn
  rw [← htsum_eq]
  exact hT_summable.hasSum

/-- `tsum` form of the Furdui zeta-series identity for monomial fractional moments
($k, m \in \mathbb{N}$). -/
theorem fractionalMoment_pow_eq_tsum (k m : ℕ) :
    fractionalMoment k (fun x ↦ x ^ m) =
      (m.factorial : ℝ) / ((k + 1).factorial : ℝ) *
        ∑' j : ℕ,
          ((k + j + 1).factorial : ℝ) / ((m + j + 1).factorial : ℝ) *
            ((riemannZeta ((k : ℂ) + (j : ℂ) + 2)).re - 1) := by
  rw [← tsum_mul_left, (hasSum_fractionalMoment_pow k m).tsum_eq]

/-- Concrete evaluation $\int_0^1 \{1/x\}\,dx = 1 - \gamma$. -/
theorem fractionalMoment_id_eq :
    fractionalMoment 0 id = 1 - Real.eulerMascheroniConstant := by
  rw [fractionalMoment_eq_of_contDiff 0 contDiff_id]
  have hid2 : iteratedDeriv 2 (id : ℝ → ℝ) = 0 := by
    ext x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, funext deriv_id,
      deriv_const]
    rfl
  simp [hid2]

/-- Series identity $\sum_{j=0}^\infty \frac{\mathrm{Re}\,\zeta(j + 2) - 1}{j + 2} = 1 - \gamma$
(equivalently $\sum_{j=1}^\infty \frac{\zeta(j + 1) - 1}{j + 1} = 1 - \gamma$). -/
theorem hasSum_zeta_sub_one_div :
    HasSum (fun j : ℕ ↦ ((riemannZeta ((j : ℂ) + 2)).re - 1) / ((j : ℝ) + 2))
      (1 - Real.eulerMascheroniConstant) := by
  have h := hasSum_fractionalMoment_pow 0 1
  have hpow1 : (fun x : ℝ ↦ x ^ 1) = id := funext pow_one
  rw [hpow1, fractionalMoment_id_eq] at h
  refine h.congr_fun fun j ↦ ?_
  simp only [Nat.factorial_one, Nat.cast_one, div_self one_ne_zero, one_mul,
    zero_add, Nat.cast_zero]
  rw [show 1 + j + 1 = (j + 1) + 1 by ring, Nat.factorial_succ (j + 1), Nat.cast_mul]
  have hfac : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj2 : (((j + 1 + 1 : ℕ) : ℝ)) = (j : ℝ) + 2 := by push_cast; ring
  rw [hj2]
  field_simp [hfac, show (j : ℝ) + 2 ≠ 0 by positivity]

/-- `tsum` form of
$\sum_{j=0}^\infty \frac{\mathrm{Re}\,\zeta(j + 2) - 1}{j + 2} = 1 - \gamma$. -/
theorem tsum_zeta_sub_one_div :
    (∑' j : ℕ, ((riemannZeta ((j : ℂ) + 2)).re - 1) / ((j : ℝ) + 2)) =
      1 - Real.eulerMascheroniConstant :=
  hasSum_zeta_sub_one_div.tsum_eq

/-- Closed-form evaluation of $\int_0^1 x^k \{1/x\}^{k+1}\,dx$:
$$I_k(x \mapsto x^{k + 1}) = H_{k + 1} - \gamma - \sum_{j=2}^{k+1}
  \frac{\mathrm{Re}\,\zeta(j)}{j}.$$ -/
theorem fractionalMoment_pow_succ_eq (k : ℕ) :
    fractionalMoment k (fun x ↦ x ^ (k + 1)) =
      (harmonic (k + 1) : ℝ) - Real.eulerMascheroniConstant -
        ∑ j ∈ Finset.Icc 2 (k + 1), (riemannZeta (j : ℂ)).re / (j : ℝ) := by
  have hp := hasSum_fractionalMoment_pow k (k + 1)
  have hshift := (hasSum_nat_add_iff' k).mpr hasSum_zeta_sub_one_div
  have hterm_eq : (fun j : ℕ ↦ ((k + 1).factorial : ℝ) / ((k + 1).factorial : ℝ) *
      (((k + j + 1).factorial : ℝ) / ((k + 1 + j + 1).factorial : ℝ) *
        ((riemannZeta ((k : ℂ) + (j : ℂ) + 2)).re - 1))) =
      fun j : ℕ ↦ ((riemannZeta (((j + k : ℕ) : ℂ) + 2)).re - 1) / (((j + k : ℕ) : ℝ) + 2) := by
    ext j
    have hk1_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkj1_ne : ((k + j + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_self hk1_ne, one_mul, show k + 1 + j + 1 = (k + j + 1) + 1 by ring,
      Nat.factorial_succ (k + j + 1), Nat.cast_mul]
    have hden_eq : (((k + j + 1 + 1 : ℕ) : ℝ)) = (((j + k : ℕ) : ℝ) + 2) := by push_cast; ring
    have harg_eq : (k : ℂ) + (j : ℂ) + 2 = ((j + k : ℕ) : ℂ) + 2 := by push_cast; ring
    rw [hden_eq, harg_eq]
    field_simp [hkj1_ne, show (((j + k : ℕ) : ℝ) + 2) ≠ 0 by positivity]
  rw [hterm_eq] at hp
  rw [hp.unique hshift]
  have hbij : ∑ r ∈ Finset.range k, (((riemannZeta ((r : ℂ) + 2)).re - 1) / ((r : ℝ) + 2)) =
      ∑ j ∈ Finset.Icc 2 (k + 1), ((riemannZeta (j : ℂ)).re - 1) / (j : ℝ) := by
    refine Finset.sum_bij (fun r _ ↦ r + 2) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r _; push_cast; rfl
  have hharm : (harmonic (k + 1) : ℝ) = 1 + ∑ j ∈ Finset.Icc 2 (k + 1), 1 / (j : ℝ) := by
    rw [harmonic, Finset.sum_range_succ', Rat.cast_add, Rat.cast_sum]
    simp only [zero_add, Nat.cast_one, inv_one, Rat.cast_one, add_comm _ (1 : ℝ)]
    congr 1
    refine Finset.sum_bij (fun r _ ↦ r + 2) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h; omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j - 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r _
      push_cast
      rw [one_div]
      congr 1
      ring
  have hsplit_sum : ∑ j ∈ Finset.Icc 2 (k + 1), ((riemannZeta (j : ℂ)).re - 1) / (j : ℝ) =
      (∑ j ∈ Finset.Icc 2 (k + 1), (riemannZeta (j : ℂ)).re / (j : ℝ)) -
        ∑ j ∈ Finset.Icc 2 (k + 1), 1 / (j : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ sub_div _ _ _
  rw [hbij, hsplit_sum, hharm]
  ring

end Papers.arxiv_2110_11643

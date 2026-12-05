module

/- Source paper attribution (adapted work):
   Adapted from: Labib Haddad, "Des critères de transcendance inspirés par un texte de
   Kolberg daté de 1962", arXiv:2103.13307 (v1), https://arxiv.org/abs/2103.13307.
   Copyright (c) 2021 Labib Haddad, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2103_13307.Opus2

/-!
# Single-Generator Seriality Characterization ($y \ge 0$)

This module formalizes under standard Lean axioms the single-generator seriality characterization
from Labib Haddad, *"Des critères de transcendance inspirés par un texte de Kolberg daté de
1962"* (`arXiv:2103.13307v1`, `Une classe très particulière de quatuors`, line 451): for any
quatuor $(F, G, H, K)$ of parameter $y \ge 0$, if a single member $H_{k_0}$ or $G_{k_0}$ admits
a convergent power series representation on $[0, \delta)$, then the entire quatuor is serial.

## Main declarations

* `Real.IsQuatuorOn.isSerialQuatuor_of_hasSum_H_nonneg`: single-generator seriality from a power
  series for one $H_{k_0}$ on $[0, \delta)$.
* `Real.IsQuatuorOn.isSerialQuatuor_of_hasSum_G_nonneg`: single-generator seriality from a power
  series for one $G_{k_0}$ on $[0, \delta)$, proved by composing with $t = f_1^\vee(x)$.

## Source correspondence

* `main.tex` (`arXiv:2103.13307v1`, line 451):
  `Real.IsQuatuorOn.isSerialQuatuor_of_hasSum_H_nonneg`,
  `Real.IsQuatuorOn.isSerialQuatuor_of_hasSum_G_nonneg`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_13307

open Filter
open scoped Topology

namespace Real

private lemma hasSum_of_hasFPowerSeriesOnBall_Ico {R : ℝ} {a : ℕ → ℝ} {f : ℝ → ℝ} (hR : 0 < R)
    (hf : ∀ x ∈ Set.Ico 0 R, HasSum (fun n : ℕ ↦ a n * x ^ n / (n.factorial : ℝ)) (f x)) :
    Summable (fun n : ℕ ↦ |a n| * (R / 4) ^ n / (n.factorial : ℝ)) ∧
      ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ Set.EqOn f g (Set.Ico 0 (R / 4)) := by
  have hr0 : 0 < R / 2 := by linarith
  have hr1 : 0 < R / 4 := by linarith
  have hsum_r0 : Summable (fun n : ℕ ↦ a n * (R / 2) ^ n / (n.factorial : ℝ)) :=
    (hf (R / 2) ⟨hr0.le, by linarith⟩).summable
  have hev1 : ∀ᶠ n : ℕ in atTop, ‖a n * (R / 2) ^ n / (n.factorial : ℝ)‖ ≤ 1 := by
    filter_upwards [hsum_r0.tendsto_atTop_zero (Metric.closedBall_mem_nhds 0 zero_lt_one)]
      with n hn
    simpa [Metric.mem_closedBall, dist_zero_right] using hn
  have hsum_abs : ∀ r : ℝ, 0 ≤ r → r ≤ R / 4 →
      Summable (fun n : ℕ ↦ |a n| * r ^ n / (n.factorial : ℝ)) := by
    intro r hr_nn hr_le
    refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
    filter_upwards [hev1] with n hn
    have hnonneg : 0 ≤ |a n| * r ^ n / (n.factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hnorm : ‖a n * (R / 2) ^ n / (n.factorial : ℝ)‖ =
        |a n| * (R / 2) ^ n / (n.factorial : ℝ) := by
      have hfac : |(n.factorial : ℝ)| = (n.factorial : ℝ) := abs_of_pos (by positivity)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hr0, hfac]
    rw [hnorm] at hn
    have hpow : r ^ n ≤ ((1 / 2 : ℝ) * (R / 2)) ^ n := pow_le_pow_left₀ hr_nn (by linarith) n
    calc |a n| * r ^ n / (n.factorial : ℝ)
        ≤ |a n| * ((1 / 2 : ℝ) * (R / 2)) ^ n / (n.factorial : ℝ) := by gcongr
      _ = (|a n| * (R / 2) ^ n / (n.factorial : ℝ)) * (1 / 2 : ℝ) ^ n := by rw [mul_pow]; ring
      _ ≤ 1 * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = (1 / 2 : ℝ) ^ n := one_mul _
  refine ⟨hsum_abs (R / 4) hr1.le le_rfl, ?_⟩
  let c : ℕ → ℝ := fun n ↦ a n / (n.factorial : ℝ)
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  let r1_nn : NNReal := ⟨R / 4, hr1.le⟩
  have hrad : (r1_nn : ENNReal) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρ_lt : (ρ : ℝ) < R / 4 := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hρ)
    refine p.le_radius_of_summable ?_
    refine (hsum_abs (ρ : ℝ) ρ.coe_nonneg hρ_lt.le).congr fun n ↦ ?_
    have hfac : |(n.factorial : ℝ)| = (n.factorial : ℝ) := abs_of_nonneg (by positivity)
    simp only [p, c, FormalMultilinearSeries.ofScalars_norm, norm_div, Real.norm_eq_abs, hfac]
    ring
  have hr1_enn : (0 : ENNReal) < (r1_nn : ENNReal) := ENNReal.coe_pos.mpr hr1
  have hp_ball := (p.hasFPowerSeriesOnBall (hr1_enn.trans_le hrad)).mono hr1_enn hrad
  refine ⟨p.sum, hp_ball.analyticAt, fun x hx ↦ ?_⟩
  have hsum_x := (hf x ⟨hx.1, hx.2.trans (by linarith)⟩).tsum_eq
  change f x = FormalMultilinearSeries.ofScalarsSum c x
  rw [FormalMultilinearSeries.ofScalars_sum_eq, ← hsum_x]
  refine tsum_congr fun n ↦ ?_
  simp only [c, smul_eq_mul]
  ring

/-- **Single-generator seriality from $H_{k_0}$ ($y \ge 0$, line 451)**: if $(F, G, H, K)$ is a
quatuor of parameter $y \ge 0$ and a single member $H_{k_0}$ agrees with a convergent power series
on $[0, \delta)$, then $(F, G, H, K)$ is a serial quatuor. -/
theorem IsQuatuorOn.isSerialQuatuor_of_hasSum_H_nonneg {y ε η : ℝ} {F G H K : ℤ → ℝ → ℝ}
    (h : IsQuatuorOn y ε η F G H K) (hy : 0 ≤ y) {k₀ : ℤ} {δ : ℝ} (hδ : 0 < δ) {a : ℕ → ℝ}
    (hH₀ : ∀ x ∈ Set.Ico 0 δ,
      HasSum (fun n : ℕ ↦ a n * x ^ n / (n.factorial : ℝ)) (H k₀ x)) :
    IsSerialQuatuor y F G H K := by
  set ε₁ : ℝ := min ε δ
  have hε₁ : 0 < ε₁ := lt_min h.eps_pos hδ
  have hH₀' : ∀ x ∈ Set.Ico 0 ε₁,
      HasSum (fun n : ℕ ↦ a n * x ^ n / (n.factorial : ℝ)) (H k₀ x) :=
    fun x hx ↦ hH₀ x ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
  obtain ⟨hsum_a, _⟩ := hasSum_of_hasFPowerSeriesOnBall_Ico hε₁ hH₀'
  let u : ℤ → ℕ → ℝ := fun k n ↦
    if n = 0 ∧ y = 0 then 0 else ((n : ℝ) + y) ^ (k₀ - k) * a n
  have ha0_of_y0 : y = 0 → a 0 = 0 := by
    intro hy0
    have h0 := hH₀' 0 ⟨le_rfl, hε₁⟩
    have h0' : HasSum (fun n : ℕ ↦ a n * (0 : ℝ) ^ n / (n.factorial : ℝ)) (a 0) := by
      have hsingle : (fun n : ℕ ↦ a n * (0 : ℝ) ^ n / (n.factorial : ℝ)) =
          Pi.single 0 (a 0) := by
        ext n; cases n <;> simp
      rw [hsingle]
      exact hasSum_single 0 fun n hn ↦ Pi.single_eq_of_ne hn _
    rw [h0'.unique h0, (h.H_zero_of_zero hy0 k₀).1]
  have hu_k0 : ∀ n : ℕ, u k₀ n = a n := by
    intro n
    dsimp [u]
    split_ifs with h0
    · rw [h0.1, (ha0_of_y0 h0.2).symm]
    · simp
  have hu_rec : ∀ (k : ℤ) (n : ℕ), ((n : ℝ) + y) * u (k + 1) n = u k n := by
    intro k n
    dsimp [u]
    split_ifs with h0
    · simp [h0.1, h0.2]
    · have hny : (n : ℝ) + y ≠ 0 := by
        rcases eq_or_lt_of_le hy with rfl | hy_pos
        · have hn0 : n ≠ 0 := fun hn ↦ h0 ⟨hn, rfl⟩
          positivity
        · positivity
      rw [← mul_assoc, ← zpow_one_add₀ hny]
      congr 2
      omega
  set r₀ : ℝ := ε₁ / 4
  have hr₀ : 0 < r₀ := div_pos hε₁ (by norm_num)
  have hsum_u : ∀ (k : ℤ) (r : ℝ), 0 ≤ r → r < r₀ →
      Summable (fun n : ℕ ↦ |u k n| * r ^ n / (n.factorial : ℝ)) := by
    intro k r hr_nn hr_lt
    have hq : r / r₀ < 1 := (div_lt_one hr₀).mpr hr_lt
    let M : ℕ := (k₀ - k).toNat
    have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + y) ^ M * (r / r₀) ^ n) atTop (𝓝 0) := by
      let C : ℝ := max 1 y
      have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 y)
      have hdom : Tendsto (fun n : ℕ ↦ ((2 * C) ^ M * ((n : ℝ) ^ M * (r / r₀) ^ n)))
          atTop (𝓝 0) := by
        simpa using (tendsto_pow_const_mul_const_pow_of_lt_one M
          (div_nonneg hr_nn hr₀.le) hq).const_mul ((2 * C) ^ M)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hny_nn : 0 ≤ (n : ℝ) + y := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hle : (n : ℝ) + y ≤ 2 * C * (n : ℝ) := by
        have h1 : (n : ℝ) ≤ C * (n : ℝ) := le_mul_of_one_le_left (by linarith) (le_max_left 1 y)
        have h2 : y ≤ C * (n : ℝ) :=
          (le_max_right 1 y).trans (le_mul_of_one_le_right hC.le hn1)
        linarith
      calc ((n : ℝ) + y) ^ M * (r / r₀) ^ n
          ≤ (2 * C * (n : ℝ)) ^ M * (r / r₀) ^ n := by gcongr
        _ = (2 * C) ^ M * ((n : ℝ) ^ M * (r / r₀) ^ n) := by rw [mul_pow]; ring
    have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + y) ^ (k₀ - k) * (r / r₀) ^ n ≤ 1 := by
      filter_upwards [ht0 (Iio_mem_nhds zero_lt_one), eventually_ge_atTop (1 : ℕ)]
        with n hn hn1
      have hny1 : (1 : ℝ) ≤ (n : ℝ) + y := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        linarith
      have hpow : ((n : ℝ) + y) ^ (k₀ - k) ≤ ((n : ℝ) + y) ^ M := by
        rw [← zpow_natCast]
        exact zpow_le_zpow_right₀ hny1 (by omega)
      exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans hn.le
    refine Summable.of_norm_bounded_eventually_nat hsum_a ?_
    filter_upwards [hev] with n hn
    have hnonneg : 0 ≤ |u k n| * r ^ n / (n.factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    dsimp [u]
    split_ifs with h0
    · simp only [abs_zero, zero_mul, zero_div]
      positivity
    · have hny_nn : 0 ≤ (n : ℝ) + y := by positivity
      rw [abs_mul, abs_zpow, abs_of_nonneg hny_nn]
      have hpow_r : r ^ n = (r / r₀) ^ n * r₀ ^ n := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hr₀.ne')]
      calc ((n : ℝ) + y) ^ (k₀ - k) * |a n| * r ^ n / (n.factorial : ℝ)
          = (|a n| * r₀ ^ n / (n.factorial : ℝ)) *
              (((n : ℝ) + y) ^ (k₀ - k) * (r / r₀) ^ n) := by rw [hpow_r]; ring
        _ ≤ (|a n| * r₀ ^ n / (n.factorial : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hn (by positivity)
        _ = |a n| * r₀ ^ n / (n.factorial : ℝ) := mul_one _
  let H' : ℤ → ℝ → ℝ := fun k x ↦ ∑' n : ℕ, u k n * x ^ n / (n.factorial : ℝ)
  let K' : ℤ → ℝ → ℝ := fun k x ↦ if y = 0 then H' k x else x ^ y * H' k x
  let G' : ℤ → ℝ → ℝ := fun k t ↦ H' k (t * Real.exp (-t))
  let F' : ℤ → ℝ → ℝ := fun k t ↦ K' k (t * Real.exp (-t))
  set ε' : ℝ := r₀ / 2
  have hε' : 0 < ε' := half_pos hr₀
  have hε'_r0 : ε' < r₀ := half_lt_self hr₀
  have hr₀_e1 : r₀ < ε₁ := by dsimp [r₀]; linarith
  have hε'_le : ε' ≤ ε := (hε'_r0.trans hr₀_e1).le.trans (min_le_left _ _)
  set η' : ℝ := min (min η (1 / 2)) (ε' / 3)
  have hη' : 0 < η' := lt_min (lt_min h.eta_pos (by norm_num)) (div_pos hε' (by norm_num))
  have hη'_le : η' ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hη'_1 : η' < 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  have hmap' : ∀ t ∈ Set.Ico 0 η', t * Real.exp (-t) < ε' := by
    intro t ht
    have ht_lt : t < ε' / 3 := ht.2.trans_le (min_le_right _ _)
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    calc t * Real.exp (-t) ≤ t * 1 := mul_le_mul_of_nonneg_left hexp ht.1
      _ = t := mul_one t
      _ < ε' := by linarith
  have hH'_diff_and_3k : ∀ (k : ℤ), ∀ x ∈ Set.Ico 0 ε',
      HasDerivAt (H' (k + 1)) (∑' n : ℕ, u (k + 1) (n + 1) * x ^ n / (n.factorial : ℝ)) x ∧
        x * deriv (H' (k + 1)) x + y * H' (k + 1) x = H' k x := by
    intro k x hx
    have hxC : ‖(x : ℂ)‖ < r₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2.trans hε'_r0
    have haC : ∀ r : ℝ, 0 ≤ r → r < r₀ →
        Summable (fun n : ℕ ↦ ‖(u (k + 1) n : ℂ)‖ * r ^ n / (n.factorial : ℝ)) := by
      intro r hr_nn hr_lt
      simpa [Complex.norm_real, Real.norm_eq_abs] using hsum_u (k + 1) r hr_nn hr_lt
    obtain ⟨hdC, hmulC⟩ := mul_deriv_expSeries_complex haC hxC
    have hcast_f : ∀ w : ℝ,
        (∑' n : ℕ, (u (k + 1) n : ℂ) * (w : ℂ) ^ n / (n.factorial : ℂ)) =
          (H' (k + 1) w : ℂ) := by
      intro w
      dsimp [H']
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      push_cast
      rfl
    have hcast_d : ((∑' n : ℕ, u (k + 1) (n + 1) * x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) =
        ∑' n : ℕ, (u (k + 1) (n + 1) : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ) := by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_; push_cast; rfl
    obtain ⟨hdR0, hderiv_cast⟩ := real_hasDerivAt_of_complex hdC.differentiableAt hcast_f
    have hre : (deriv (fun w : ℂ ↦
        ∑' n : ℕ, (u (k + 1) n : ℂ) * w ^ n / (n.factorial : ℂ)) (x : ℂ)).re =
        ∑' n : ℕ, u (k + 1) (n + 1) * x ^ n / (n.factorial : ℝ) := by
      rw [hdC.deriv, ← hcast_d, Complex.ofReal_re]
    have hdR : HasDerivAt (H' (k + 1))
        (∑' n : ℕ, u (k + 1) (n + 1) * x ^ n / (n.factorial : ℝ)) x := by
      simpa only [hre] using hdR0
    refine ⟨hdR, ?_⟩
    apply Complex.ofReal_injective
    have hdC_eq : deriv (fun w : ℂ ↦
        ∑' n : ℕ, (u (k + 1) n : ℂ) * w ^ n / (n.factorial : ℂ)) (x : ℂ) =
        ((deriv (H' (k + 1)) x : ℝ) : ℂ) := by
      rw [hdR0.deriv, hderiv_cast]
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, ← hdC_eq, hmulC]
    have hxr0 : |x| < r₀ := by rw [abs_of_nonneg hx.1]; exact hx.2.trans hε'_r0
    have hsum1 : Summable (fun n : ℕ ↦ (n : ℂ) * (u (k + 1) n : ℂ) * (x : ℂ) ^ n /
        (n.factorial : ℂ)) := by
      rw [← summable_nat_add_iff 1]
      have hsh := summable_shift_expSeries (r := (|x| + r₀) / 2)
        (by linarith [abs_nonneg x, hr₀]) (by linarith) haC
      refine Summable.of_norm_bounded (hsh.mul_left |x|) fun m ↦ ?_
      simp only [Nat.factorial_succ, Nat.cast_mul, pow_succ, norm_div, norm_mul, norm_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hle : |x| ^ m ≤ ((|x| + r₀) / 2) ^ m :=
        pow_le_pow_left₀ (abs_nonneg x) (by linarith) m
      have hrewrite :
          ((m + 1 : ℕ) : ℝ) * |u (k + 1) (m + 1)| * (|x| ^ m * |x|) /
              (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) =
            |x| * (|u (k + 1) (m + 1)| * |x| ^ m / (m.factorial : ℝ)) := by
        field_simp [hm1, hmf]
      rw [hrewrite]
      gcongr
    have hsum2 : Summable (fun n : ℕ ↦ (y : ℂ) * ((u (k + 1) n : ℂ) * (x : ℂ) ^ n /
        (n.factorial : ℂ))) := by
      refine Summable.mul_left (y : ℂ) (Summable.of_norm ?_)
      refine (haC |x| (abs_nonneg x) hxr0).congr fun n ↦ ?_
      simp [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hH'_cast : ∀ j : ℤ, (H' j x : ℂ) =
        ∑' n : ℕ, (u j n : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ) := by
      intro j; dsimp [H']; rw [Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_; push_cast; rfl
    rw [hH'_cast (k + 1), hH'_cast k, ← tsum_mul_left, ← hsum1.tsum_add hsum2]
    refine tsum_congr fun n ↦ ?_
    have hrecC : ((n : ℂ) + (y : ℂ)) * (u (k + 1) n : ℂ) = (u k n : ℂ) := by
      exact_mod_cast hu_rec k n
    calc (n : ℂ) * (u (k + 1) n : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ) +
          (y : ℂ) * ((u (k + 1) n : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ))
        = (((n : ℂ) + (y : ℂ)) * (u (k + 1) n : ℂ)) * (x : ℂ) ^ n /
            (n.factorial : ℂ) := by ring
      _ = (u k n : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ) := by rw [hrecC]
  have hQ' : IsQuatuorOn y ε' η' F' G' H' K' := by
    refine IsQuatuorOn.of_derivWithin_H hε' hη' hη'_1 hmap'
      (fun k x hx ↦ by
        simpa only [sub_add_cancel] using
          (hH'_diff_and_3k (k - 1) x hx).1.differentiableAt.differentiableWithinAt)
      (fun k x hx ↦ by dsimp [K']; split_ifs with hy0 <;> simp [hy0])
      (fun hy0 k x _ ↦ by simp [K', hy0])
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) ?_
    intro k x hx
    rw [(hH'_diff_and_3k k x hx).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico 0 ε' x hx),
      ← (hH'_diff_and_3k k x hx).1.deriv]
    exact (hH'_diff_and_3k k x hx).2
  have h_mono : IsQuatuorOn y ε' η' F G H K := h.mono hε' hε'_le hη' hη'_le hmap'
  have hgen : Set.EqOn (K k₀) (K' k₀) (Set.Ioo 0 ε') := by
    intro x hx
    rw [h_mono.K_eq_rpow_mul_H k₀ hx, hQ'.K_eq_rpow_mul_H k₀ hx]
    congr 1
    have hsum_x := hH₀' x ⟨hx.1.le, (hx.2.trans hε'_r0).trans hr₀_e1⟩
    dsimp [H']
    rw [← hsum_x.tsum_eq]
    exact tsum_congr fun n ↦ by rw [hu_k0 n]
  have hagree := fun k ↦ h_mono.eqOn_of_eqOn_gen_nonneg hy hQ' hgen k
  refine Real.isSerialQuatuor_iff.mpr
    ⟨ε', η', u, fun k ↦ PowerSeries.assocForwardCoeff (u k), ?_⟩
  rw [Real.IsSerialQuatuorWith_def]
  refine ⟨h_mono, ?_, ?_⟩
  · intro k x hx
    rw [(hagree k).2.1 hx]
    have hsum : Summable (fun n : ℕ ↦ u k n * x ^ n / (n.factorial : ℝ)) := by
      refine Summable.of_norm ?_
      refine (hsum_u k x hx.1 (hx.2.trans hε'_r0)).congr fun n ↦ ?_
      have hfac : |(n.factorial : ℝ)| = (n.factorial : ℝ) := abs_of_pos (by positivity)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg hx.1, hfac]
    exact hsum.hasSum
  · intro k t ht
    rw [(hagree k).2.2.1 ht]
    have hte : |t| * Real.exp |t| < r₀ := by
      rw [abs_of_nonneg ht.1]
      have ht_half : t ≤ 1 / 2 := (ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
      have ht_eps : t < ε' / 3 := ht.2.trans_le (min_le_right _ _)
      have hexp : Real.exp t < 3 :=
        (Real.exp_le_exp.mpr (ht_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))).trans_lt
          (by linarith [Real.exp_one_lt_d9])
      calc t * Real.exp t ≤ t * 3 := mul_le_mul_of_nonneg_left hexp.le ht.1
        _ < (ε' / 3) * 3 := by linarith
        _ = ε' := by ring
        _ < r₀ := hε'_r0
    exact (Real.hasSum_assocForwardCoeff_of_summable_mul_exp
      (hsum_u k (|t| * Real.exp |t|) (by positivity) hte)).2

/-- **Single-generator seriality from $G_{k_0}$ ($y \ge 0$, line 451)**: if $(F, G, H, K)$ is a
quatuor of parameter $y \ge 0$ and a single member $G_{k_0}$ agrees with a convergent power series
on $[0, \delta)$, then $(F, G, H, K)$ is a serial quatuor (deduced by composing with
$t = f_1^\vee(x)$ and applying `Real.IsQuatuorOn.isSerialQuatuor_of_hasSum_H_nonneg`). -/
theorem IsQuatuorOn.isSerialQuatuor_of_hasSum_G_nonneg {y ε η : ℝ} {F G H K : ℤ → ℝ → ℝ}
    (h : IsQuatuorOn y ε η F G H K) (hy : 0 ≤ y) {k₀ : ℤ} {δ : ℝ} (hδ : 0 < δ) {b : ℕ → ℝ}
    (hG₀ : ∀ t ∈ Set.Ico 0 δ,
      HasSum (fun n : ℕ ↦ b n * t ^ n / (n.factorial : ℝ)) (G k₀ t)) :
    IsSerialQuatuor y F G H K := by
  set η₁ : ℝ := min η δ
  have hη₁ : 0 < η₁ := lt_min h.eta_pos hδ
  have hG₀' : ∀ t ∈ Set.Ico 0 η₁,
      HasSum (fun n : ℕ ↦ b n * t ^ n / (n.factorial : ℝ)) (G k₀ t) :=
    fun t ht ↦ hG₀ t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  obtain ⟨_, g, hg_an, hg_eq⟩ := hasSum_of_hasFPowerSeriesOnBall_Ico hη₁ hG₀'
  have hf1_an : AnalyticAt ℝ (kolbergOpus2 1) 0 := by
    have h0 : Complex.ofRealCLM (0 : ℝ) ∈ Metric.ball (0 : ℂ) (Real.exp 1)⁻¹ := by
      rw [map_zero]; exact Metric.mem_ball_self (inv_pos.mpr (Real.exp_pos 1))
    have hc : AnalyticAt ℝ (kolbergOpus2Complex 1 ∘ Complex.ofRealCLM) (0 : ℝ) :=
      ((analyticOnNhd_kolbergOpus2Complex 1 (Complex.ofRealCLM (0 : ℝ)) h0).restrictScalars
        (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt (0 : ℝ))
    have hre : AnalyticAt ℝ (Complex.reCLM ∘ (kolbergOpus2Complex 1 ∘ Complex.ofRealCLM))
        (0 : ℝ) :=
      (Complex.reCLM.analyticAt _).comp hc
    have heq : (Complex.reCLM ∘ (kolbergOpus2Complex 1 ∘ Complex.ofRealCLM)) = kolbergOpus2 1 := by
      ext x; simp [kolbergOpus2Complex_ofReal]
    rwa [heq] at hre
  have hcomp_an : AnalyticAt ℝ (fun x : ℝ ↦ g (kolbergOpus2 1 x)) 0 := by
    have hg0 : AnalyticAt ℝ g (kolbergOpus2 1 0) := by simpa using hg_an
    exact hg0.comp hf1_an
  obtain ⟨q, r, hq⟩ := hcomp_an
  obtain ⟨r_nn, hr_pos, hr_le⟩ : ∃ r_nn : NNReal, 0 < r_nn ∧ (r_nn : ENNReal) ≤ r := by
    obtain ⟨r_nn, hr0, hrl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hq.r_pos
    exact ⟨r_nn, ENNReal.coe_pos.mp hr0, hrl.le⟩
  have hf1_cont : ContinuousAt (kolbergOpus2 1) 0 := hf1_an.continuousAt
  have hev_lt : ∀ᶠ x : ℝ in 𝓝 0, kolbergOpus2 1 x < η₁ / 4 := by
    have h0 : kolbergOpus2 1 0 < η₁ / 4 := by simp; linarith
    exact hf1_cont.eventually (gt_mem_nhds h0)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hev_lt
  set ρ : ℝ := min (min δ₀ (r_nn : ℝ)) (min ε (Real.exp 1)⁻¹)
  have hρ : 0 < ρ :=
    lt_min (lt_min hδ₀_pos (NNReal.coe_pos.mpr hr_pos))
      (lt_min h.eps_pos (inv_pos.mpr (Real.exp_pos 1)))
  refine h.isSerialQuatuor_of_hasSum_H_nonneg hy (k₀ := k₀) hρ
    (a := fun n ↦ q.coeff n * (n.factorial : ℝ)) fun x hx ↦ ?_
  have hx_exp : |x| < (Real.exp 1)⁻¹ := by
    rw [abs_of_nonneg hx.1]
    exact hx.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have ht_nn : 0 ≤ kolbergOpus2 1 x := by
    rw [kolbergOpus2_def]
    refine tsum_nonneg fun n ↦ ?_
    have : 0 ≤ x := hx.1
    positivity
  have ht_lt : kolbergOpus2 1 x < η₁ / 4 := by
    have hx_δ₀ : dist x 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact hx.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    exact hδ₀ hx_δ₀
  have hval : g (kolbergOpus2 1 x) = H k₀ x := by
    have ht_eta : kolbergOpus2 1 x ∈ Set.Ico 0 η :=
      ⟨ht_nn, ht_lt.trans (by linarith [min_le_left η δ])⟩
    rw [← hg_eq ⟨ht_nn, ht_lt⟩, h.G_eq_H_comp k₀ ht_eta, kolbergOpus2_one_mul_exp_neg hx_exp]
  have hx_eball : x ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    refine lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr ?_) hr_le
    change |x| < (r_nn : ℝ)
    rw [abs_of_nonneg hx.1]
    exact hx.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hsum := hq.hasSum hx_eball
  rw [zero_add, hval] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]

end Real

end Papers.arxiv_2103_13307

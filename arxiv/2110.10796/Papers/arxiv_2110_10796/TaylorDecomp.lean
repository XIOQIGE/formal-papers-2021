module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import Papers.arxiv_2110_10796.CircleDefs
public import Papers.arxiv_2110_10796.Counting

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Taylor Decomposition of the Cygan–Korányi Lattice Count (`Lemma 3`)

Establishes summability and exact evaluation of the Taylor-circle coefficient series
$2 \sum_{n=0}^\infty c_n = \pi^2 / 2$ together with the exact lattice-point decomposition
identity `cyganKoranyiCount_one_eq` (`Lemma 3`, ``):
$$N_1(x) = 2 \sum_{n=0}^\infty S_n(x^2) - 2 T(x^2).$$

## Main declarations

* `Papers.arxiv_2110_10796.summable_taylorCircleCoeff`: summability of `taylorCircleCoeff`.
* `Papers.arxiv_2110_10796.two_mul_tsum_taylorCircleCoeff`: $2 \sum_{n=0}^\infty c_n = \pi^2 / 2$.
* `Papers.arxiv_2110_10796.summable_taylorCircleSum`: summability of `taylorCircleSum n (x^2)`.
* `Papers.arxiv_2110_10796.cyganKoranyiCount_one_eq`: Section 2 `Lemma 3` (``).

## Source correspondence

Formalizes Section 2 (`Lemma 3`, ``–``) and the coefficient identity
$2 \sum c_n = \pi^2/2 = \mathrm{vol}(\mathcal{B})$ from `main.tex`
(`arXiv:2110.10796v1`, lines 644–743).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2110_10796

/-- Summability of the Taylor-circle coefficient series `∑' n, taylorCircleCoeff n`. -/
theorem summable_taylorCircleCoeff : Summable taylorCircleCoeff := by
  have hbound : ∀ n : ℕ, ‖taylorCircleCoeff n‖ ≤ (Real.pi * Real.sqrt 2) * (1 / 2 : ℝ) ^ n := by
    intro n
    rw [Real.norm_eq_abs, taylorCircleCoeff_eq_choose, abs_div, abs_mul, abs_mul,
      abs_of_pos Real.pi_pos, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ ((1 / 2 : ℝ) - n)),
      abs_of_pos (by positivity : 0 < (n : ℝ) + 3 / 2)]
    have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ) - n) = Real.sqrt 2 * (1 / 2 : ℝ) ^ n := by
      rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, ← Real.sqrt_eq_rpow,
        Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
    rw [h2]
    have hdiv : 1 ≤ (n : ℝ) + 3 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle1 : Real.pi * |(-1 : ℝ) ^ n * Ring.choose (1 / 2 : ℝ) n| *
        (Real.sqrt 2 * (1 / 2 : ℝ) ^ n) ≤ Real.pi * 1 * (Real.sqrt 2 * (1 / 2 : ℝ) ^ n) := by
      gcongr
      exact abs_neg_one_pow_mul_ringChoose_half_le n
    calc Real.pi * |(-1 : ℝ) ^ n * Ring.choose (1 / 2 : ℝ) n| *
          (Real.sqrt 2 * (1 / 2 : ℝ) ^ n) / ((n : ℝ) + 3 / 2)
        ≤ Real.pi * 1 * (Real.sqrt 2 * (1 / 2 : ℝ) ^ n) / 1 :=
          div_le_div₀ (by positivity) hle1 zero_lt_one hdiv
      _ = (Real.pi * Real.sqrt 2) * (1 / 2 : ℝ) ^ n := by ring
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _)
    hbound

/-- Closed-form evaluation of the sum of Taylor-circle coefficients:
$2 \sum_{n=0}^{\infty} c_n = \pi^2 / 2$. -/
theorem two_mul_tsum_taylorCircleCoeff :
    2 * (∑' n : ℕ, taylorCircleCoeff n) = Real.pi ^ 2 / 2 := by
  let F : ℕ → ℝ → ℝ := fun n u ↦
    Real.pi * ((-1 : ℝ) ^ n * Ring.choose (1 / 2 : ℝ) n) * (2 : ℝ) ^ ((1 / 2 : ℝ) - n) *
      u ^ ((n : ℝ) + 1 / 2)
  let bound : ℕ → ℝ → ℝ := fun n _ ↦ Real.pi * Real.sqrt 2 * (1 / 2 : ℝ) ^ n
  have hF_int : ∀ n : ℕ, ∫ u in (0 : ℝ)..1, F n u = taylorCircleCoeff n := by
    intro n
    simp only [F, intervalIntegral.integral_const_mul]
    have hr : (-1 : ℝ) < (n : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [integral_rpow (Or.inl hr), Real.zero_rpow (by positivity), sub_zero, Real.one_rpow,
      taylorCircleCoeff_eq_choose]
    ring
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (uIoc 0 1)) := by
    intro n
    have hcont : Continuous (F n) :=
      continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity))
    exact hcont.aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ u ∂volume, u ∈ uIoc 0 1 → ‖F n u‖ ≤ bound n u := by
    intro n
    refine ae_of_all _ fun u hu ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1.le
    have hu1 : u ≤ 1 := hu.2
    have hurpow : u ^ ((n : ℝ) + 1 / 2) ≤ 1 := Real.rpow_le_one hu0 hu1 (by positivity)
    have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ) - n) = Real.sqrt 2 * (1 / 2 : ℝ) ^ n := by
      rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, ← Real.sqrt_eq_rpow,
        Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, inv_pow]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by positivity : 0 < (2 : ℝ) ^ ((1 / 2 : ℝ) - n)),
      abs_of_nonneg (Real.rpow_nonneg hu0 _), h2]
    calc Real.pi * |(-1 : ℝ) ^ n * Ring.choose (1 / 2 : ℝ) n| *
          (Real.sqrt 2 * (1 / 2 : ℝ) ^ n) * u ^ ((n : ℝ) + 1 / 2)
        ≤ Real.pi * 1 * (Real.sqrt 2 * (1 / 2 : ℝ) ^ n) * 1 := by
          gcongr
          exact abs_neg_one_pow_mul_ringChoose_half_le n
      _ = bound n u := by dsimp [bound]; ring
  have h_sum_bound : ∀ᵐ u ∂volume, u ∈ uIoc 0 1 → Summable fun n ↦ bound n u :=
    ae_of_all _ fun _ _ ↦
      (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  have h_int_bound : IntervalIntegrable (fun u ↦ ∑' n, bound n u) volume 0 1 := by
    change IntervalIntegrable (fun _ : ℝ ↦ ∑' n : ℕ, Real.pi * Real.sqrt 2 * (1 / 2 : ℝ) ^ n)
      volume 0 1
    exact intervalIntegrable_const
  let f : ℝ → ℝ := fun u ↦ Real.pi * Real.sqrt (1 - (u - 1) ^ 2)
  have h_lim : ∀ᵐ u ∂volume, u ∈ uIoc 0 1 → HasSum (fun n ↦ F n u) (f u) := by
    refine ae_of_all _ fun u hu ↦ ?_
    rw [uIoc_of_le zero_le_one] at hu
    have hu_pos : 0 < u := hu.1
    have hu_le : u ≤ 1 := hu.2
    have ht_ball : (-u / 2 : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
        Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hu_pos, abs_of_pos zero_lt_two]
      linarith
    have hbin := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum ht_ball
    simp only [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate,
      zero_add] at hbin
    have hF_eq : (fun n : ℕ ↦ F n u) = fun n : ℕ ↦
        (Real.pi * Real.sqrt 2 * u ^ (1 / 2 : ℝ)) *
          (Ring.choose (1 / 2 : ℝ) n * (-u / 2) ^ n) := by
      ext n
      have hu_pow : u ^ ((n : ℝ) + 1 / 2) = u ^ (1 / 2 : ℝ) * u ^ n := by
        rw [add_comm, Real.rpow_add hu_pos, Real.rpow_natCast]
      have h2_pow : (2 : ℝ) ^ ((1 / 2 : ℝ) - n) = Real.sqrt 2 * (2 : ℝ)⁻¹ ^ n := by
        rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, ← Real.sqrt_eq_rpow,
          Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_pow]
      simp only [F, hu_pow, h2_pow]
      rw [show (-u / 2 : ℝ) ^ n = (-1 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n * u ^ n by
        rw [div_eq_mul_inv, show -u = (-1 : ℝ) * u by ring, mul_pow, mul_pow]; ring]
      ring
    rw [hF_eq]
    have hsum := hbin.mul_left (Real.pi * Real.sqrt 2 * u ^ (1 / 2 : ℝ))
    have hval_eq : Real.pi * Real.sqrt 2 * u ^ (1 / 2 : ℝ) *
        (1 + -u / 2) ^ (1 / 2 : ℝ) = f u := by
      have h1u : 0 ≤ 1 + -u / 2 := by rw [neg_div]; linarith
      rw [← Real.sqrt_eq_rpow u, ← Real.sqrt_eq_rpow (1 + -u / 2),
        mul_assoc (Real.pi * Real.sqrt 2), ← Real.sqrt_mul hu_pos.le,
        mul_assoc Real.pi, ← Real.sqrt_mul zero_le_two]
      congr 2
      ring
    rwa [hval_eq] at hsum
  have hhasSum := intervalIntegral.hasSum_integral_of_dominated_convergence
    bound hF_meas h_bound h_sum_bound h_int_bound h_lim
  simp_rw [hF_int] at hhasSum
  have htsum : ∑' n : ℕ, taylorCircleCoeff n = ∫ u in (0 : ℝ)..1, f u := hhasSum.tsum_eq
  have hint_f : ∫ u in (0 : ℝ)..1, f u = Real.pi ^ 2 / 4 := by
    have hsub : ∫ u in (0 : ℝ)..1, Real.sqrt (1 - (u - 1) ^ 2) =
        ∫ s in (-1 : ℝ)..0, Real.sqrt (1 - s ^ 2) := by
      simpa using intervalIntegral.integral_comp_sub_right
        (fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)) (1 : ℝ) (a := 0) (b := 1)
    have heven : ∫ s in (-1 : ℝ)..0, Real.sqrt (1 - s ^ 2) =
        ∫ s in (0 : ℝ)..1, Real.sqrt (1 - s ^ 2) := by
      have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0)
        (f := fun s : ℝ ↦ Real.sqrt (1 - s ^ 2))
      simpa using h
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (b := (0 : ℝ)) (a := (-1 : ℝ)) (c := 1) (μ := volume)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)).intervalIntegrable
        (μ := volume) (-1) 0)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (1 - s ^ 2)).intervalIntegrable
        (μ := volume) 0 1)
    rw [heven, integral_sqrt_one_sub_sq] at hsplit
    have hhalf : ∫ u in (0 : ℝ)..1, Real.sqrt (1 - (u - 1) ^ 2) = Real.pi / 4 := by
      rw [hsub, heven]
      linarith
    simp only [f, intervalIntegral.integral_const_mul, hhalf]
    ring
  rw [htsum, hint_f]
  ring

private theorem rpow_half_mul_natCast_eq (y : ℝ) (hy : 0 ≤ y) (n : ℕ) :
    y ^ (1 / 2 : ℝ) * y ^ n = y ^ ((n : ℝ) + 1 / 2) := by
  rcases hy.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow (by positivity), zero_mul, Real.zero_rpow (by positivity)]
  · rw [add_comm, Real.rpow_add hpos, Real.rpow_natCast]

private theorem hasSum_taylorCircle_term {x : ℝ} (hx : 0 < x) (m : ℕ)
    (hm : m ∈ Finset.Icc 0 ⌊x ^ 2⌋₊) :
    HasSum
      (fun n : ℕ ↦
        ((-1 : ℝ) ^ n / (Nat.factorial n : ℝ)) * iteratedDeriv n Real.sqrt (2 * x ^ 2) *
          ((sumTwoSquares m : ℝ) * (x ^ 2 - (m : ℝ)) ^ ((n : ℝ) + 1 / 2)))
      ((sumTwoSquares m : ℝ) * Real.sqrt (x ^ 4 - (m : ℝ) ^ 2)) := by
  let Y := x ^ 2
  have hY : 0 < Y := sq_pos_of_pos hx
  have hm_le : (m : ℝ) ≤ Y := (Nat.le_floor_iff hY.le).mp (Finset.mem_Icc.mp hm).2
  have hYm_nn : 0 ≤ Y - (m : ℝ) := sub_nonneg.mpr hm_le
  have ht_ball : (-(Y - (m : ℝ)) / (2 * Y) : ℝ) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
      Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hYm_nn,
      abs_of_pos (by positivity : 0 < 2 * Y)]
    have hYm_le : Y - (m : ℝ) ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) m]
    linarith [div_le_div_of_nonneg_right hYm_le (by positivity : 0 ≤ 2 * Y),
      show Y / (2 * Y) = 1 / 2 by field_simp]
  have hbin := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum ht_ball
  simp only [binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate,
    zero_add] at hbin
  have hsum :=
    hbin.mul_left ((sumTwoSquares m : ℝ) * (Y - (m : ℝ)) ^ (1 / 2 : ℝ) * (2 * Y) ^ (1 / 2 : ℝ))
  have hlim_eq :
      (sumTwoSquares m : ℝ) * (Y - (m : ℝ)) ^ (1 / 2 : ℝ) * (2 * Y) ^ (1 / 2 : ℝ) *
          (1 + -(Y - (m : ℝ)) / (2 * Y)) ^ (1 / 2 : ℝ) =
        (sumTwoSquares m : ℝ) * Real.sqrt (x ^ 4 - (m : ℝ) ^ 2) := by
    have h1 : 0 ≤ 1 + -(Y - (m : ℝ)) / (2 * Y) := by
      rw [neg_div]
      have : (Y - (m : ℝ)) / (2 * Y) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      linarith
    rw [← Real.sqrt_eq_rpow (Y - m), ← Real.sqrt_eq_rpow (2 * Y),
      ← Real.sqrt_eq_rpow (1 + -(Y - m) / (2 * Y)),
      mul_assoc ((sumTwoSquares m : ℝ) * Real.sqrt (Y - m)),
      ← Real.sqrt_mul (by positivity : 0 ≤ 2 * Y),
      mul_assoc (sumTwoSquares m : ℝ),
      ← Real.sqrt_mul hYm_nn]
    congr 2
    have hY2 : x ^ 4 = Y ^ 2 := by dsimp [Y]; ring
    rw [hY2]
    field_simp
    ring
  rw [hlim_eq] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [neg_one_pow_div_factorial_mul_iteratedDeriv_sqrt n hY]
  have h2Y : (2 * Y) ^ ((1 / 2 : ℝ) - n) = (2 * Y) ^ (1 / 2 : ℝ) * (2 * Y) ^ (-(n : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add (by positivity)]
  have ht_pow : (-(Y - (m : ℝ)) / (2 * Y)) ^ n =
      (-1 : ℝ) ^ n * (Y - (m : ℝ)) ^ n * (2 * Y) ^ (-(n : ℝ)) := by
    rw [div_eq_mul_inv, show -(Y - (m : ℝ)) = (-1 : ℝ) * (Y - (m : ℝ)) by ring,
      mul_pow, mul_pow, inv_pow, ← Real.rpow_natCast (2 * Y) n,
      ← Real.rpow_neg (by positivity : 0 ≤ 2 * Y)]
  rw [h2Y, ht_pow, ← rpow_half_mul_natCast_eq (Y - m) hYm_nn n]
  dsimp [Y]
  ring

/-- Summability of the Taylor-circle series `∑' n, taylorCircleSum n (x ^ 2)` for $x > 0$. -/
theorem summable_taylorCircleSum {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ ↦ taylorCircleSum n (x ^ 2)) := by
  have hsum := hasSum_sum fun m hm ↦ hasSum_taylorCircle_term hx m hm
  refine hsum.summable.congr fun n ↦ ?_
  rw [taylorCircleSum_def, Finset.mul_sum]

/-- **Lattice-point decomposition identity** (`main.tex`, Lemma 3): for every $x > 0$,
$N_1(x) = 2 \sum_{n=0}^\infty S_n(x^2) - 2 T(x^2)$. -/
theorem cyganKoranyiCount_one_eq {x : ℝ} (hx : 0 < x) :
    (cyganKoranyiCount 1 x : ℝ) =
      2 * (∑' n : ℕ, taylorCircleSum n (x ^ 2)) - 2 * sawtoothCircleSum (x ^ 2) := by
  let Y := x ^ 2
  have hY : 0 < Y := sq_pos_of_pos hx
  have hcard :
      cyganKoranyiCount 1 x =
        ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊,
          sumTwoSquares m * (Finset.Icc (-⌊Real.sqrt (x ^ 4 - (m : ℝ) ^ 2)⌋)
            ⌊Real.sqrt (x ^ 4 - (m : ℝ) ^ 2)⌋).card := by
    rw [cyganKoranyiCount_eq_card_filter, cyganBox_def]
    let box3 : Finset (Fin 3 → ℤ) := Fintype.piFinset fun i : Fin 3 ↦
      if i.val < 2 then Finset.Icc (-⌊x⌋) ⌊x⌋ else Finset.Icc (-⌊x ^ 2⌋) ⌊x ^ 2⌋
    let S3 := box3.filter (fun z ↦ cyganKoranyiNorm 1 (cyganLatticePoint 1 z) ≤ x)
    let T3 : Finset (Σ m : ℕ, (ℤ × ℤ) × ℤ) :=
      (Finset.Icc 0 ⌊Y⌋₊).sigma fun m ↦
        (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprShell m ×ˢ
          Finset.Icc (-⌊Real.sqrt (x ^ 4 - (m : ℝ) ^ 2)⌋)
            ⌊Real.sqrt (x ^ 4 - (m : ℝ) ^ 2)⌋
    have hbox_eq :
        (Fintype.piFinset fun i : Fin (2 * 1 + 1) ↦
          if i.val < 2 * 1 then Finset.Icc (-⌊x⌋) ⌊x⌋
          else Finset.Icc (-⌊x ^ 2⌋) ⌊x ^ 2⌋) = box3 := rfl
    rw [hbox_eq]
    have hbij : S3.card = T3.card := by
      refine Finset.card_bij
        (fun z _ ↦ ⟨(z 0).natAbs ^ 2 + (z 1).natAbs ^ 2, ((z 0, z 1), z 2)⟩)
        ?_ ?_ ?_
      · intro z hz
        have hnorm : cyganKoranyiNorm 1 (cyganLatticePoint 1 z) ≤ x :=
          (Finset.mem_filter.mp hz).2
        have h4 : ((z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2) ^ 2 + (z 2 : ℝ) ^ 2 ≤ x ^ 4 := by
          have hpow := pow_le_pow_left₀ (cyganKoranyiNorm_nonneg 1 _) hnorm 4
          rw [cyganKoranyiNorm_pow_four, Fin.sum_univ_two] at hpow
          simpa [cyganLatticePoint_apply] using hpow
        let m : ℕ := (z 0).natAbs ^ 2 + (z 1).natAbs ^ 2
        have hm_cast : (m : ℤ) = z 0 ^ 2 + z 1 ^ 2 := by
          dsimp [m]; push_cast; simp [sq_abs]
        have hm_real : (m : ℝ) = (z 0 : ℝ) ^ 2 + (z 1 : ℝ) ^ 2 := by
          exact_mod_cast hm_cast
        have hm_le_Y : (m : ℝ) ≤ Y := by
          have hm2 : (m : ℝ) ^ 2 ≤ Y ^ 2 := by
            rw [hm_real, show Y ^ 2 = x ^ 4 by dsimp [Y]; ring]
            nlinarith [sq_nonneg (z 2 : ℝ)]
          exact le_of_pow_le_pow_left₀ two_ne_zero hY.le hm2
        have hm_mem : m ∈ Finset.Icc 0 ⌊Y⌋₊ :=
          Finset.mem_Icc.mpr ⟨Nat.zero_le m, (Nat.le_floor_iff hY.le).mpr hm_le_Y⟩
        have hz01 : (z 0, z 1) ∈ (⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprShell m :=
          mem_reprShell_sumTwoSquares_iff.mpr hm_cast.symm
        have hxm_nn : 0 ≤ x ^ 4 - (m : ℝ) ^ 2 := by
          rw [hm_real]; linarith [sq_nonneg (z 2 : ℝ)]
        have hz2_sq : (z 2 : ℝ) ^ 2 ≤ Real.sqrt (x ^ 4 - (m : ℝ) ^ 2) ^ 2 := by
          rw [Real.sq_sqrt hxm_nn, hm_real]; linarith
        have hz2_abs := abs_le_of_sq_le_sq' hz2_sq (Real.sqrt_nonneg _)
        have hz2_mem : z 2 ∈ Finset.Icc (-⌊Real.sqrt (x ^ 4 - (m : ℝ) ^ 2)⌋)
            ⌊Real.sqrt (x ^ 4 - (m : ℝ) ^ 2)⌋ := by
          rw [Finset.mem_Icc]
          have hneg : -z 2 ≤ ⌊Real.sqrt (x ^ 4 - (m : ℝ) ^ 2)⌋ :=
            Int.le_floor.mpr (by push_cast; linarith)
          exact ⟨by omega, Int.le_floor.mpr hz2_abs.2⟩
        exact Finset.mem_sigma.mpr ⟨hm_mem, Finset.mem_product.mpr ⟨hz01, hz2_mem⟩⟩
      · intro z₁ _ z₂ _ h
        have hp : ((z₁ 0, z₁ 1), z₁ 2) = ((z₂ 0, z₂ 1), z₂ 2) := by
          have := Sigma.ext_iff.mp h
          simpa using eq_of_heq this.2
        ext i
        fin_cases i
        · exact congrArg (fun p : (ℤ × ℤ) × ℤ ↦ p.1.1) hp
        · exact congrArg (fun p : (ℤ × ℤ) × ℤ ↦ p.1.2) hp
        · exact congrArg (fun p : (ℤ × ℤ) × ℤ ↦ p.2) hp
      · rintro ⟨m, ⟨⟨a, b⟩, c⟩⟩ hmem
        obtain ⟨hm_mem, hprod⟩ := Finset.mem_sigma.mp hmem
        obtain ⟨hab, hc⟩ := Finset.mem_product.mp hprod
        have hab_eq : a ^ 2 + b ^ 2 = (m : ℤ) := mem_reprShell_sumTwoSquares_iff.mp hab
        have hm_le_Y : (m : ℝ) ≤ Y := (Nat.le_floor_iff hY.le).mp (Finset.mem_Icc.mp hm_mem).2
        have hxm_nn : 0 ≤ x ^ 4 - (m : ℝ) ^ 2 := by
          have hm2 : (m : ℝ) ^ 2 ≤ Y ^ 2 := by
            gcongr
          rw [show Y ^ 2 = x ^ 4 by dsimp [Y]; ring] at hm2
          linarith
        rw [Finset.mem_Icc] at hc
        have hc_abs : |(c : ℝ)| ≤ Real.sqrt (x ^ 4 - (m : ℝ) ^ 2) := by
          rw [abs_le]
          have h1 : (c : ℝ) ≤ ⌊Real.sqrt (x ^ 4 - (m : ℝ) ^ 2)⌋ := by exact_mod_cast hc.2
          have h2 : (-⌊Real.sqrt (x ^ 4 - (m : ℝ) ^ 2)⌋ : ℝ) ≤ c := by exact_mod_cast hc.1
          have hfl := Int.floor_le (Real.sqrt (x ^ 4 - (m : ℝ) ^ 2))
          exact ⟨by linarith, by linarith⟩
        have hc_sq : (c : ℝ) ^ 2 ≤ x ^ 4 - (m : ℝ) ^ 2 := by
          calc (c : ℝ) ^ 2 = |(c : ℝ)| ^ 2 := (sq_abs _).symm
            _ ≤ Real.sqrt (x ^ 4 - (m : ℝ) ^ 2) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hc_abs 2
            _ = x ^ 4 - (m : ℝ) ^ 2 := Real.sq_sqrt hxm_nn
        let z : Fin 3 → ℤ := ![a, b, c]
        have hz_norm : cyganKoranyiNorm 1 (cyganLatticePoint 1 z) ≤ x := by
          have h4 : cyganKoranyiNorm 1 (cyganLatticePoint 1 z) ^ 4 ≤ x ^ 4 := by
            rw [cyganKoranyiNorm_pow_four, Fin.sum_univ_two]
            have hm_r : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (m : ℝ) := by exact_mod_cast hab_eq
            have hz0 : cyganLatticePoint 1 z (Fin.castLE (by omega) (0 : Fin (2 * 1))) =
                (a : ℝ) := by simp [cyganLatticePoint_apply, z]
            have hz1 : cyganLatticePoint 1 z (Fin.castLE (by omega) (1 : Fin (2 * 1))) =
                (b : ℝ) := by simp [cyganLatticePoint_apply, z]
            have hz2 : cyganLatticePoint 1 z (Fin.last 2) = (c : ℝ) := by
              simp [cyganLatticePoint_apply, z]
            rw [hz0, hz1, hz2, hm_r]
            linarith
          exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hx.le h4
        have hmem_box : z ∈ box3 := by
          have hbox := mem_cyganBox_of_norm_le hz_norm
          simpa [box3, cyganBox_def] using hbox
        have hz_mem : z ∈ S3 := Finset.mem_filter.mpr ⟨hmem_box, hz_norm⟩
        refine ⟨z, hz_mem, ?_⟩
        have hm_eq : (z 0).natAbs ^ 2 + (z 1).natAbs ^ 2 = m := by
          have hz_int : ((z 0).natAbs ^ 2 + (z 1).natAbs ^ 2 : ℤ) = m := by
            change (a.natAbs : ℤ) ^ 2 + (b.natAbs : ℤ) ^ 2 = m
            rw [Int.natAbs_sq, Int.natAbs_sq]
            exact hab_eq
          exact_mod_cast hz_int
        refine Sigma.ext hm_eq ?_
        subst hm_eq
        rfl
    rw [hbij, Finset.card_sigma]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.card_product, ← TauCeti.BinaryQuadraticForm.reprCount_def, ← sumTwoSquares_def]
  have hcast :
      (cyganKoranyiCount 1 x : ℝ) =
        2 * (∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * Real.sqrt (x ^ 4 - (m : ℝ) ^ 2)) -
          2 * sawtoothCircleSum Y := by
    rw [hcard, Nat.cast_sum]
    have hterm : ∀ m ∈ Finset.Icc 0 ⌊Y⌋₊,
        ((sumTwoSquares m *
          (Finset.Icc (-⌊Real.sqrt (x ^ 4 - (m : ℝ) ^ 2)⌋)
            ⌊Real.sqrt (x ^ 4 - (m : ℝ) ^ 2)⌋).card : ℕ) : ℝ) =
          (sumTwoSquares m : ℝ) * (2 * Real.sqrt (x ^ 4 - (m : ℝ) ^ 2) -
            2 * sawtoothPsi (Real.sqrt (x ^ 4 - (m : ℝ) ^ 2))) := by
      intro m _
      set u := Real.sqrt (x ^ 4 - (m : ℝ) ^ 2)
      have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
      have hfl_nn : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu_nn
      have hcard_Icc : (Finset.Icc (-⌊u⌋) ⌊u⌋).card = (2 * ⌊u⌋ + 1).toNat := by
        rw [Int.card_Icc]
        congr 1
        ring
      rw [Nat.cast_mul, hcard_Icc,
        show ((2 * ⌊u⌋ + 1).toNat : ℝ) = ((2 * ⌊u⌋ + 1 : ℤ) : ℝ) by
          exact_mod_cast Int.toNat_of_nonneg (by omega),
        Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
        two_mul_sub_two_mul_sawtoothPsi]
    rw [Finset.sum_congr rfl hterm, sawtoothCircleSum_def, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show Y ^ 2 - (m : ℝ) ^ 2 = x ^ 4 - (m : ℝ) ^ 2 by dsimp [Y]; ring]
    ring
  have hsum_tsum := (hasSum_sum fun m hm ↦ hasSum_taylorCircle_term hx m hm).tsum_eq
  have htsum_eq :
      (∑' n : ℕ, taylorCircleSum n Y) =
        ∑ m ∈ Finset.Icc 0 ⌊Y⌋₊, (sumTwoSquares m : ℝ) * Real.sqrt (x ^ 4 - (m : ℝ) ^ 2) := by
    rw [← hsum_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [taylorCircleSum_def, Finset.mul_sum]
  rw [hcast, htsum_eq]

end Papers.arxiv_2110_10796

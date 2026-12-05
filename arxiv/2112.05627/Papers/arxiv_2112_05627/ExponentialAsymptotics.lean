module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan,
   "Law of Large Numbers for Permanents of Random Constrained Matrices",
   arXiv:2112.05627 (2021-12-10), https://arxiv.org/abs/2112.05627. Original paper
   copyright (c) 2021 Ghurumuruhan Ganesan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exponential-Product Asymptotics for Constrained Matrix Moments

This module proves the real-analytic exponential-product asymptotics used in Section 2 (line 435)
and Section 3 (`\label{alp_eval}`, lines 541--572) of
`arXiv:2112.05627`:
1. Convergence $(n / (n - 1))^n \to e$ as $n \to \infty$.
2. The quadratic exponential expansion
   $\exp\bigl(\frac{u_n r_n}{r_n - 1}\bigr)\bigl(1 - \frac{1}{r_n}\bigr) - 1 = o(1/n)$ under
   $u_n = o(n^{-1/2})$ and $u_n - 1/r_n = o(1/n)$ with $u_n \ge 1/r_n$, together with
   $(1 + \varepsilon_n)^n \to 1$.
3. The constant-$r$ exponential growth factor $\theta = (1 - 1/r) e^{1/(r-1)} > 1$ for $r \ge 2$
   and the corresponding asymptotic ratio limit.

## Main declarations

* `Papers.arxiv_2112_05627.tendsto_div_sub_one_pow_exp`: $(n / (n - 1))^n \to e$.
* `Papers.arxiv_2112_05627.isLittleO_exp_mul_one_sub_sub_one`,
  `Papers.arxiv_2112_05627.tendsto_one_add_mul_exp_sub_one_pow_one`: Section 3 quadratic
  exponential expansion and $L^2$-convergence core.
* `Papers.arxiv_2112_05627.one_lt_one_sub_inv_mul_exp`,
  `Papers.arxiv_2112_05627.tendsto_const_rowCount_secondMoment_ratio`: constant-$r$ exponential
  growth factor $\theta > 1$ and asymptotic ratio limit.

## Source correspondence

* `perm_bd_fin.tex`:
  - Section 2 (line 435): `one_lt_one_sub_inv_mul_exp`,
    `tendsto_const_rowCount_secondMoment_ratio`.
  - Section 3 (`\label{alp_eval}`, lines 541--572):
    `tendsto_div_sub_one_pow_exp`, `tendsto_one_add_pow_of_isLittleO`,
    `isLittleO_exp_mul_one_sub_sub_one`, `tendsto_one_add_mul_exp_sub_one_pow_one`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2112_05627

open Asymptotics Filter Real
open scoped Topology

section ExponentialAsymptotics

/-- Convergence $(n / (n - 1))^n \to e$ as $n \to \infty$ (Section 3, line 541). -/
theorem tendsto_div_sub_one_pow_exp :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - 1)) ^ n) atTop (𝓝 (Real.exp 1)) := by
  have h1 : Tendsto (fun m : ℕ ↦ (1 + (1 : ℝ) / (m : ℝ)) ^ m) atTop (𝓝 (Real.exp 1)) :=
    Real.tendsto_one_add_div_pow_exp 1
  have hshift : Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1))
      atTop (𝓝 (Real.exp 1)) :=
    h1.comp (tendsto_sub_atTop_nat 1)
  have hfac : Tendsto (fun n : ℕ ↦ (1 + (1 : ℝ) / ((n - 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_sub_atTop_nat 1)
    simpa using tendsto_const_nhds.add h0
  have hprod : Tendsto (fun n : ℕ ↦
      (1 + (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) * (1 + (1 : ℝ) / ((n - 1 : ℕ) : ℝ)))
      atTop (𝓝 (Real.exp 1 * 1)) :=
    hshift.mul hfac
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (n - 1 : ℕ) + 1 = n := Nat.sub_add_cancel (by omega)
  have hbase : (n : ℝ) / ((n : ℝ) - 1) = 1 + 1 / ((n - 1 : ℕ) : ℝ) := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [hcast]
    field_simp
    ring
  rw [hbase, ← pow_succ, hn1]

/-- If $\varepsilon_n = o(1/n)$, then $(1 + \varepsilon_n)^n \to 1$ as $n \to \infty$. -/
theorem tendsto_one_add_pow_of_isLittleO {ε : ℕ → ℝ}
    (hε : ε =o[atTop] fun n : ℕ ↦ 1 / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (1 + ε n) ^ n) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let c : ℝ := min (min (δ / 2) (Real.log (1 + δ / 2))) (1 / 2)
  have hc_pos : 0 < c := by
    refine lt_min (lt_min (by positivity) ?_) (by norm_num)
    exact Real.log_pos (by linarith)
  have hbd := hε.bound hc_pos
  filter_upwards [hbd, eventually_ge_atTop 2] with n hn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnorm : |ε n| ≤ c / (n : ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_pos hn_pos, div_eq_mul_inv] using hn
  have hle_half : |ε n| ≤ 1 / 2 := by
    have hc12 : c ≤ 1 / 2 := min_le_right _ _
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc |ε n| ≤ c / (n : ℝ) := hnorm
      _ ≤ (1 / 2 : ℝ) / 1 := by gcongr
      _ = 1 / 2 := div_one _
  have hge_neg2 : (-2 : ℝ) ≤ ε n := by linarith [(abs_le.mp hle_half).1]
  have hbernoulli : 1 - c ≤ (1 + ε n) ^ n := by
    have hnε : -c ≤ (n : ℝ) * ε n := by
      have h1 := (abs_le.mp hnorm).1
      calc -c = (n : ℝ) * (-(c / (n : ℝ))) := by field_simp
        _ ≤ (n : ℝ) * ε n := by gcongr
    have hb := one_add_mul_le_pow hge_neg2 n
    linarith
  have hexp_ub : (1 + ε n) ^ n ≤ Real.exp c := by
    have h0 : 0 ≤ 1 + ε n := by linarith [(abs_le.mp hle_half).1]
    have h1 : 1 + ε n ≤ Real.exp (ε n) := by linarith [Real.add_one_le_exp (ε n)]
    have h2 : (1 + ε n) ^ n ≤ (Real.exp (ε n)) ^ n := pow_le_pow_left₀ h0 h1 n
    have h3 : (n : ℝ) * ε n ≤ c := by
      have := (abs_le.mp hnorm).2
      calc (n : ℝ) * ε n ≤ (n : ℝ) * (c / (n : ℝ)) := by gcongr
        _ = c := by field_simp
    calc (1 + ε n) ^ n ≤ Real.exp ((n : ℝ) * ε n) := by
          simpa [← Real.exp_nat_mul] using h2
      _ ≤ Real.exp c := Real.exp_le_exp.mpr h3
  have hc_le1 : c ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hc_le2 : Real.exp c ≤ 1 + δ / 2 := by
    calc Real.exp c ≤ Real.exp (Real.log (1 + δ / 2)) :=
          Real.exp_le_exp.mpr ((min_le_left _ _).trans (min_le_right _ _))
      _ = 1 + δ / 2 := Real.exp_log (by linarith)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Section 3 quadratic exponential expansion (`\label{plug_b}` and `\label{plug_a}`)**:
if `r_up n ≥ 2` eventually, `1 / r_up n ≤ u n` eventually, `u =o(1/√n)`, and
`u n - 1 / r_up n =o(1/n)`, then
$\exp\bigl(\frac{u_n r_n}{r_n - 1}\bigr)\bigl(1 - \frac{1}{r_n}\bigr) - 1 =
o\bigl(\frac{1}{n}\bigr)$. -/
theorem isLittleO_exp_mul_one_sub_sub_one {u r_up : ℕ → ℝ}
    (hr2 : ∀ᶠ n in atTop, 2 ≤ r_up n)
    (hle : ∀ᶠ n in atTop, 1 / r_up n ≤ u n)
    (hu : u =o[atTop] fun n : ℕ ↦ 1 / Real.sqrt n)
    (hdiff : (fun n ↦ u n - 1 / r_up n) =o[atTop] fun n : ℕ ↦ 1 / (n : ℝ)) :
    (fun n ↦ Real.exp (u n * r_up n / (r_up n - 1)) * (1 - 1 / r_up n) - 1) =o[atTop]
      fun n : ℕ ↦ 1 / (n : ℝ) := by
  have hu2_o : (fun n : ℕ ↦ (u n) ^ 2) =o[atTop] fun n : ℕ ↦ 1 / (n : ℝ) := by
    have hsq := hu.mul hu
    have hbound : (fun n : ℕ ↦ (1 / Real.sqrt n) * (1 / Real.sqrt n)) =ᶠ[atTop]
        fun n : ℕ ↦ 1 / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [one_div_mul_one_div, ← sq, Real.sq_sqrt hn0]
    exact (hsq.congr' EventuallyEq.rfl hbound).congr_left (fun n ↦ (sq (u n)).symm)
  have hu_le_half : ∀ᶠ n in atTop, |u n| ≤ 1 / 4 := by
    have hu0 : Tendsto u atTop (𝓝 0) := by
      have hsqrt0 : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      exact hu.tendsto_zero_of_tendsto hsqrt0
    have hev := hu0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [hev] with n hn
    simpa [Metric.mem_ball, Real.dist_eq] using hn.le
  have hbig : (fun n ↦ Real.exp (u n * r_up n / (r_up n - 1)) * (1 - 1 / r_up n) - 1 -
      (u n - 1 / r_up n)) =O[atTop] fun n : ℕ ↦ (u n) ^ 2 := by
    refine IsBigO.of_bound 11 ?_
    filter_upwards [hr2, hle, hu_le_half] with n h_r2 h_le h_u
    have hr_pos : 0 < r_up n := by linarith
    have hr1_pos : 0 < r_up n - 1 := by linarith
    have hu_nn : 0 ≤ u n := le_trans (by positivity) h_le
    let x : ℝ := u n * r_up n / (r_up n - 1)
    have hx_split : x = u n + u n / (r_up n - 1) := by
      dsimp [x]; field_simp; ring
    have hxu : x - u n = u n / (r_up n - 1) := by rw [hx_split]; ring
    have hx_le : |x| ≤ 2 * u n := by
      have hx_nn : 0 ≤ x := by dsimp [x]; positivity
      have hrr : r_up n / (r_up n - 1) ≤ 2 := by
        rw [div_le_iff₀ hr1_pos]
        linarith
      rw [abs_of_nonneg hx_nn]
      calc x = u n * (r_up n / (r_up n - 1)) := by dsimp [x]; ring
        _ ≤ u n * 2 := by gcongr
        _ = 2 * u n := by ring
    have hx_le_one : |x| ≤ 1 := by
      have hu_pos_le : u n ≤ 1 / 4 := (abs_le.mp h_u).2
      linarith
    have hexp_sq : |Real.exp x - 1 - x| ≤ x ^ 2 := Real.abs_exp_sub_one_sub_id_le hx_le_one
    have hux_sq : x ^ 2 ≤ 4 * (u n) ^ 2 := by
      have h1 : x ^ 2 ≤ (2 * u n) ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg x) hx_le 2
      linarith
    have hu_div_r : u n / (r_up n - 1) ≤ 2 * (u n) ^ 2 := by
      have h1 : 1 / (r_up n - 1) ≤ 2 / r_up n := by
        rw [div_le_div_iff₀ hr1_pos hr_pos]
        linarith
      calc u n / (r_up n - 1) = u n * (1 / (r_up n - 1)) := by ring
        _ ≤ u n * (2 / r_up n) := by gcongr
        _ = 2 * u n * (1 / r_up n) := by ring
        _ ≤ 2 * u n * u n := by gcongr
        _ = 2 * (u n) ^ 2 := by ring
    have hdiv_nn : 0 ≤ u n / (r_up n - 1) := by positivity
    have hrem : |Real.exp x - 1 - u n| ≤ 6 * (u n) ^ 2 := by
      calc |Real.exp x - 1 - u n| = |(Real.exp x - 1 - x) + (x - u n)| := by ring_nf
        _ ≤ |Real.exp x - 1 - x| + |x - u n| := abs_add_le _ _
        _ = |Real.exp x - 1 - x| + |u n / (r_up n - 1)| := by rw [hxu]
        _ ≤ x ^ 2 + u n / (r_up n - 1) := by rw [abs_of_nonneg hdiv_nn]; gcongr
        _ ≤ 4 * (u n) ^ 2 + 2 * (u n) ^ 2 := add_le_add hux_sq hu_div_r
        _ = 6 * (u n) ^ 2 := by ring
    have hsplit_prod : Real.exp x * (1 - 1 / r_up n) - 1 - (u n - 1 / r_up n) =
        (Real.exp x - 1 - u n) * (1 - 1 / r_up n) - u n / r_up n := by ring
    rw [Real.norm_eq_abs, hsplit_prod, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u n))]
    have h1r : |1 - 1 / r_up n| ≤ 1 := by
      have : 0 ≤ 1 - 1 / r_up n := by
        have : 1 / r_up n ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      rw [abs_of_nonneg this]
      have : 0 ≤ 1 / r_up n := by positivity
      linarith
    have hur : |u n / r_up n| ≤ (u n) ^ 2 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ u n / r_up n), div_eq_mul_one_div]
      calc u n * (1 / r_up n) ≤ u n * u n := by gcongr
        _ = (u n) ^ 2 := by ring
    calc |(Real.exp x - 1 - u n) * (1 - 1 / r_up n) - u n / r_up n|
        ≤ |(Real.exp x - 1 - u n) * (1 - 1 / r_up n)| + |u n / r_up n| := abs_sub _ _
      _ = |Real.exp x - 1 - u n| * |1 - 1 / r_up n| + |u n / r_up n| := by rw [abs_mul]
      _ ≤ (6 * (u n) ^ 2) * 1 + (u n) ^ 2 := by gcongr
      _ ≤ 11 * (u n) ^ 2 := by linarith [sq_nonneg (u n)]
  have ho_err : (fun n ↦ Real.exp (u n * r_up n / (r_up n - 1)) * (1 - 1 / r_up n) - 1 -
      (u n - 1 / r_up n)) =o[atTop] fun n : ℕ ↦ 1 / (n : ℝ) :=
    hbig.trans_isLittleO hu2_o
  simpa using ho_err.add hdiff

/-- **Section 3 main asymptotic step (`\label{alp_eval}` to Eq. 571)**:
under the hypotheses of `isLittleO_exp_mul_one_sub_sub_one`, the upper-bound product converges to
`1` as $n \to \infty$. -/
theorem tendsto_one_add_mul_exp_sub_one_pow_one {u r_up : ℕ → ℝ}
    (hr2 : ∀ᶠ n in atTop, 2 ≤ r_up n)
    (hle : ∀ᶠ n in atTop, 1 / r_up n ≤ u n)
    (hu : u =o[atTop] fun n : ℕ ↦ 1 / Real.sqrt n)
    (hdiff : (fun n ↦ u n - 1 / r_up n) =o[atTop] fun n : ℕ ↦ 1 / (n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) / ((n : ℝ) - 1)) ^ n * Real.exp (-1) *
        (Real.exp (u n * r_up n / (r_up n - 1)) * (1 - 1 / r_up n)) ^ n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - 1)) ^ n * Real.exp (-1)) atTop
      (𝓝 (Real.exp 1 * Real.exp (-1))) :=
    tendsto_div_sub_one_pow_exp.mul tendsto_const_nhds
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  have h2 := tendsto_one_add_pow_of_isLittleO (isLittleO_exp_mul_one_sub_sub_one hr2 hle hu hdiff)
  have h2' : Tendsto (fun n : ℕ ↦
      (Real.exp (u n * r_up n / (r_up n - 1)) * (1 - 1 / r_up n)) ^ n) atTop (𝓝 1) := by
    simpa [add_sub_cancel] using h2
  simpa using h1.mul h2'

/-- Constant-$r$ exponential growth factor $\theta = (1 - 1/r) e^{1/(r-1)} > 1$ for every
integer $r \ge 2$ (Section 2, line 435). -/
theorem one_lt_one_sub_inv_mul_exp {r : ℕ} (hr : 2 ≤ r) :
    1 < (1 - 1 / (r : ℝ)) * Real.exp (1 / ((r : ℝ) - 1)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hx_ne : 1 / ((r : ℝ) - 1) ≠ 0 := by positivity
  have hexp := Real.add_one_lt_exp hx_ne
  have hid : (1 - 1 / (r : ℝ)) * (1 / ((r : ℝ) - 1) + 1) = 1 := by
    field_simp
    ring
  calc (1 : ℝ) = (1 - 1 / (r : ℝ)) * (1 / ((r : ℝ) - 1) + 1) := hid.symm
    _ < (1 - 1 / (r : ℝ)) * Real.exp (1 / ((r : ℝ) - 1)) := by
        refine mul_lt_mul_of_pos_left hexp ?_
        have : 1 / (r : ℝ) < 1 := by
          rw [div_lt_one hr_pos]
          have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          linarith
        linarith

/-- Constant-$r$ asymptotic identity for the homogeneous second-moment ratio factor (Section 2,
line 435): for constant $r \ge 2$,
\[
  \frac{\bigl(\frac{n(r-1)}{r(n-1)}\bigr)^n e^{\frac{n-1}{r-1} - 1}}
       {e^{-\frac{1}{r-1}} \bigl((1 - \frac{1}{r}) e^{\frac{1}{r-1}}\bigr)^n}
  \longrightarrow 1 \qquad (n \to \infty).
\] -/
theorem tendsto_const_rowCount_secondMoment_ratio {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ ↦
      (((n : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) * ((n : ℝ) - 1))) ^ n *
        Real.exp (((n : ℝ) - 1) / ((r : ℝ) - 1) - 1)) /
      (Real.exp (-(1 / ((r : ℝ) - 1))) *
        ((1 - 1 / (r : ℝ)) * Real.exp (1 / ((r : ℝ) - 1))) ^ n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) - 1)) ^ n * Real.exp (-1)) atTop (𝓝 1) := by
    have h := tendsto_div_sub_one_pow_exp.mul (tendsto_const_nhds (x := Real.exp (-1)))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr1_ne : (r : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have h1r : 1 - 1 / (r : ℝ) = ((r : ℝ) - 1) / (r : ℝ) := by field_simp
  have h1r_ne : 1 - 1 / (r : ℝ) ≠ 0 := by rw [h1r]; positivity
  have hpow_fac : ((n : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) * ((n : ℝ) - 1))) ^ n =
      ((n : ℝ) / ((n : ℝ) - 1)) ^ n * (1 - 1 / (r : ℝ)) ^ n := by
    rw [h1r, ← mul_pow]
    congr 1
    field_simp [hr_pos.ne', hr1_ne, hn_pos.ne', hn1_ne]
  have hexp_split : Real.exp (((n : ℝ) - 1) / ((r : ℝ) - 1) - 1) =
      Real.exp (-1) * Real.exp (-(1 / ((r : ℝ) - 1))) * (Real.exp (1 / ((r : ℝ) - 1))) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hpow_fac, hexp_split, mul_pow]
  have hpow1 : (1 - 1 / (r : ℝ)) ^ n ≠ 0 := pow_ne_zero _ h1r_ne
  have hpow2 : (Real.exp (1 / ((r : ℝ) - 1))) ^ n ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)
  have hexp3 : Real.exp (-(1 / ((r : ℝ) - 1))) ≠ 0 := Real.exp_ne_zero _
  field_simp

end ExponentialAsymptotics

end Papers.arxiv_2112_05627

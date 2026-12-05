module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gayfulin, "On the derivative of the
   Minkowski question-mark function", arXiv:2107.00461, https://arxiv.org/abs/2107.00461, DOI:
   https://doi.org/10.1070/im9039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.MinkowskiQuestionMark
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Range
public import Papers.arxiv_2107_00461.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Rat.Cast.Order
import Papers.arxiv_2107_00461.BlocksStructure
import Papers.arxiv_2107_00461.CombinatorialKeyLemmas
import Papers.arxiv_2107_00461.DigitElimination
import Papers.arxiv_2107_00461.IncrementLemmas

/-!
# Lower Bounds for the Deviation of Partial-Quotient Sums (Section 6)

This module formalizes Section 6 (*Proof of Theorem 1 and the first statement of Theorem 2*) of
Dmitry Gayfulin, *On the derivative of the Minkowski question-mark function* (`arXiv:2107.00461`),
together with the `HasDerivAt`-form corollaries of Lemmas 3.5, 3.8, and 3.9 obtained by composing
the vanishing continuant-ratio forms with Lemma 3.3 (`lemma_derlemsym`):

- `Papers.«arxiv-2107.00461».lemma_greaterzero` (Lemma 3.5): eventual strict positivity of
  $\varphi^{(1)}_x(t)$ whenever $?'(x) = 0$.
- `Papers.«arxiv-2107.00461».lemma_no2345` (Lemma 3.8): reduction of any irrational $x \in (0, 1)$
  with $?'(x) = 0$ to an irrational $y \in (0, 1)$ with $?'(y) = 0$, partial quotients in
  $\{1\} \cup [12, \infty)$, and $\varphi^{(1)}_y(i) \le \varphi^{(1)}_x(i)$ for all $i \ge 1$.
- `Papers.«arxiv-2107.00461».lemma_aquxfoll` (Lemma 3.9): $3 w(A_t) < \varphi^{(1)}_x(t)$ for
  all sufficiently large $t$ when $?'(x) = 0$ and all partial quotients lie in
  $\{1\} \cup [12, \infty)$.
- `Papers.«arxiv-2107.00461».theorem_1` (Theorem 1, `\label{maintheor1}`): for every irrational
  $x \in (0, 1)$ with $?'(x) = 0$ and every $\varepsilon > 0$, infinitely many $t$ satisfy
  $\varphi^{(1)}_x(t) \ge (2\sqrt{2} - \varepsilon)\kappa_4\sqrt{t\log t}$.
- `Papers.«arxiv-2107.00461».theorem_2_i` and `Papers.«arxiv-2107.00461».theorem_2_i_max`
  (Theorem 2(i), `\label{maintheor2}`): for every irrational $x \in (0, 1)$ with $?'(x) = 0$ and
  every $\varepsilon > 0$, all sufficiently large $t$ satisfy
  $\max_{u \le t} \varphi^{(1)}_x(u) \ge (\sqrt{2} - \varepsilon)\kappa_4\sqrt{t\log t}$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2107.00461».lemma_greaterzero`
- `Papers.«arxiv-2107.00461».lemma_no2345`
- `Papers.«arxiv-2107.00461».lemma_aquxfoll`
- `Papers.«arxiv-2107.00461».theorem_1`
- `Papers.«arxiv-2107.00461».theorem_2_i`
- `Papers.«arxiv-2107.00461».theorem_2_i_max`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.00461`), Section 3.2
(Lemma 3.5 `\label{greaterzero}`), Section 3.3 (Lemma 3.8 `\label{no2345}`, Lemma 3.9
`\label{aquxfoll}`), and Section 6 (`Theorem \ref{maintheor1}`, `\label{mainineqth1}`,
`Theorem \ref{maintheor2}` part (i), `\label{mainineqth21}`). The proofs of Theorems 1 and 2(i)
incorporate the three-way dichotomy (non-uniformity, small block coefficient, and guarded block
estimate) documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2107_00461

open Real GenContFract Finset Filter

/-! ### `HasDerivAt`-Form Corollaries of Lemmas 3.5, 3.8, and 3.9 -/

/-- **Lemma 3.5** (`\label{greaterzero}`): if `x ∈ (0, 1)` is irrational and `?'(x) = 0`, then
`0 < φ⁽¹⁾_x(t)` for all sufficiently large `t`. -/
theorem lemma_greaterzero {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hderiv : HasDerivAt Real.minkowskiQuestionMark 0 x) :
    ∃ T : ℕ, ∀ t ≥ T, 0 < phi1 x t :=
  lemma_greaterzero_of_tendsto hx0 hx1 hirr ((lemma_derlemsym hx0 hx1 hirr).mp hderiv)

/-- **Lemma 3.8** (`\label{no2345}`): if `x ∈ (0, 1)` is irrational and `?'(x) = 0`, then there
exists an irrational `y ∈ (0, 1)` with `?'(y) = 0`, all partial quotients equal to `1` or at
least `12`, and `φ⁽¹⁾_y(i) ≤ φ⁽¹⁾_x(i)` for all `i ≥ 1`. -/
theorem lemma_no2345 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hderiv : HasDerivAt Real.minkowskiQuestionMark 0 x) :
    ∃ y : ℝ, 0 < y ∧ y < 1 ∧ Irrational y ∧ HasDerivAt Real.minkowskiQuestionMark 0 y ∧
      (∀ i, 1 ≤ i → GenContFract.cfDigit y i = 1 ∨ 12 ≤ GenContFract.cfDigit y i) ∧
      (∀ i, 1 ≤ i → phi1 y i ≤ phi1 x i) := by
  obtain ⟨y, hy0, hy1, hy_irr, hy_lim, hy12, hy_le⟩ :=
    lemma_no2345_of_tendsto hx0 hx1 hirr ((lemma_derlemsym hx0 hx1 hirr).mp hderiv)
  exact ⟨y, hy0, hy1, hy_irr, (lemma_derlemsym hy0 hy1 hy_irr).mpr hy_lim, hy12, hy_le⟩

/-- **Lemma 3.9** (`\label{aquxfoll}`): if `x ∈ (0, 1)` is irrational, `?'(x) = 0`, and every
partial quotient of `x` equals `1` or is at least `12`, then `3 w(A_t) < φ⁽¹⁾_x(t)` for all
sufficiently large `t`. -/
theorem lemma_aquxfoll {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hderiv : HasDerivAt Real.minkowskiQuestionMark 0 x)
    (h12 : ∀ n, 1 ≤ n → GenContFract.cfDigit x n = 1 ∨ 12 ≤ GenContFract.cfDigit x n) :
    ∃ T : ℕ, ∀ t > T, 3 * (countGtOne (cfPrefix x t) : ℝ) < phi1 x t :=
  lemma_aquxfoll_of_tendsto hx0 hx1 hirr ((lemma_derlemsym hx0 hx1 hirr).mp hderiv) h12

/-! ### Private Helpers for Section 6 Lower Bounds -/

private lemma eventually_const_mul_sqrt_mul_log_le_rpow {C : ℝ} (hC : 0 < C) :
    ∃ T : ℕ, ∀ n ≥ T, C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) ^ ((9 : ℝ) / 10) := by
  have hev : ∀ᶠ y : ℝ in Filter.atTop, Real.log y ≤ (1 / C ^ 2) * y ^ ((4 : ℝ) / 5) := by
    filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).def
        (by positivity : 0 < 1 / C ^ 2),
      Filter.eventually_gt_atTop (0 : ℝ)] with y hy hy0
    exact (le_abs_self _).trans (hy.trans (by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨max 1 T, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsq_le : C ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) ≤ ((n : ℝ) ^ ((9 : ℝ) / 10)) ^ 2 := by
    have hrpow_sq : ((n : ℝ) ^ ((9 : ℝ) / 10)) ^ 2 = (n : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 5) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((9 : ℝ) / 10)) 2, ← Real.rpow_mul hn_pos.le,
        show (9 : ℝ) / 10 * ((2 : ℕ) : ℝ) = 1 + 4 / 5 by norm_num,
        Real.rpow_add hn_pos, Real.rpow_one]
    rw [hrpow_sq]
    have hmul := mul_le_mul_of_nonneg_left (hT n (by omega)) (by positivity : 0 ≤ C ^ 2 * (n : ℝ))
    have hlhs : C ^ 2 * (n : ℝ) * ((1 / C ^ 2) * (n : ℝ) ^ ((4 : ℝ) / 5)) =
        (n : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 5) := by
      field_simp [hC.ne']
    linarith
  have hlhs_eq : Real.sqrt (C ^ 2 * ((n : ℝ) * Real.log (n : ℝ))) =
      C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le]
  rw [← hlhs_eq]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _))

private lemma sqrt_mul_log_mono {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    Real.sqrt ((u : ℝ) * Real.log (u : ℝ)) ≤ Real.sqrt ((v : ℝ) * Real.log (v : ℝ)) := by
  have hu_r : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have huv_r : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
  exact Real.sqrt_le_sqrt (mul_le_mul huv_r (Real.log_le_log (by linarith) huv_r)
    (Real.log_nonneg hu_r) (Nat.cast_nonneg v))

private lemma exists_eps_b {delta : ℝ} (hdelta : 0 < delta) :
    ∃ eps : ℝ, 0 < eps ∧ 15 * eps ^ 5 < delta ∧ kappa1 * eps ^ 5 < kappa1 - 1 := by
  have hk1 : 0 < kappa1 := kappa1_pos
  have hk1s : 0 < kappa1 - 1 := kappa1_sub_one_pos
  set eps : ℝ := min (min (1 / 2) (delta / 30)) ((kappa1 - 1) / (2 * kappa1))
  have heps_pos : 0 < eps := by positivity
  have heps_le_half : eps ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have heps_le_d : eps ≤ delta / 30 := (min_le_left _ _).trans (min_le_right _ _)
  have heps_le_k : eps ≤ (kappa1 - 1) / (2 * kappa1) := min_le_right _ _
  have hpow_le : eps ^ 5 ≤ eps := by
    have h4 : eps ^ 4 ≤ 1 := pow_le_one₀ heps_pos.le (by linarith)
    calc eps ^ 5 = eps ^ 4 * eps := by ring
      _ ≤ 1 * eps := mul_le_mul_of_nonneg_right h4 heps_pos.le
      _ = eps := one_mul eps
  refine ⟨eps, heps_pos, by linarith, ?_⟩
  have h1 : kappa1 * eps ≤ (kappa1 - 1) / 2 := by
    have := mul_le_mul_of_nonneg_left heps_le_k hk1.le
    rwa [mul_div_cancel₀ _ (by linarith : (2 : ℝ) * kappa1 ≠ 0) |> fun _ ↦
      show kappa1 * ((kappa1 - 1) / (2 * kappa1)) = (kappa1 - 1) / 2 by field_simp [hk1.ne']]
      at this
  nlinarith

private lemma blockTime_N_ge_of_mul_le {lam : ℚ} (hlam0 : 0 < lam) {N t₀ K : ℕ}
    (h : lam.den ^ N * K ≤ t₀) : K ≤ blockTime lam N t₀ N := by
  simp only [blockTime_def, Nat.lt_irrefl, ↓reduceIte]
  have hden_pos : 0 < lam.den ^ N := pow_pos (Nat.pos_of_ne_zero lam.den_nz) N
  have hdiv : K ≤ t₀ / lam.den ^ N := (Nat.le_div_iff_mul_le hden_pos).mpr (by linarith)
  have hnum_pos : 0 < lam.num := by
    have hr : (0 : ℝ) < (lam : ℝ) := Rat.cast_pos.mpr hlam0
    have hd : (0 : ℝ) < lam.den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero lam.den_nz)
    rw [Rat.cast_def, div_pos_iff_of_pos_right hd] at hr
    exact_mod_cast hr
  have hnum_nat : 0 < lam.num.toNat := by omega
  exact hdiv.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow N _ hnum_nat))

private lemma kappa4_sq_mul_combPhi_eq (lam : ℝ) (N : ℕ) (c : ℕ → ℝ) (i : ℕ) :
    kappa4 ^ 2 * combPhi lam (1 / kappa4 ^ 2) N c i =
      ((kappa1 - 1) * (1 - lam) / Real.log 2) *
          (∑ k ∈ Icc (i + 1) N, (Real.sqrt lam) ^ (k - i) / c k) +
        c i := by
  rw [combPhi_def, mul_add, ← mul_assoc (kappa4 ^ 2) (1 / kappa4 ^ 2),
    mul_one_div_cancel (pow_ne_zero 2 kappa4_pos.ne'), one_mul, kappa4_sq]
  ring

private lemma kappa4_sq_mul_sqrt_eight_inv :
    kappa4 ^ 2 * Real.sqrt (8 * (1 / kappa4 ^ 2)) = 2 * Real.sqrt 2 * kappa4 := by
  have hk4 : 0 < kappa4 := kappa4_pos
  have hsq : 8 * (1 / kappa4 ^ 2) = (2 * Real.sqrt 2 / kappa4) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  field_simp [hk4.ne']

private lemma kappa4_sq_mul_sqrt_two_inv :
    kappa4 ^ 2 * Real.sqrt (2 * (1 / kappa4 ^ 2)) = Real.sqrt 2 * kappa4 := by
  have hk4 : 0 < kappa4 := kappa4_pos
  have hsq : 2 * (1 / kappa4 ^ 2) = (Real.sqrt 2 / kappa4) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]
  field_simp [hk4.ne']

private lemma sqrt_blockTime_log_eq {lam : ℚ} (hlam0 : 0 < lam) {N t₀ i : ℕ}
    (hdvd : lam.den ^ N ∣ t₀) (hi : i ∈ Icc 1 N) :
    Real.sqrt ((blockTime lam N t₀ (i - 1) : ℝ) * Real.log (t₀ : ℝ)) =
      (Real.sqrt (lam : ℝ)) ^ (i - 1) * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) := by
  simp only [mem_Icc] at hi
  have hlam_r : (0 : ℝ) ≤ (lam : ℝ) := (Rat.cast_pos.mpr hlam0).le
  have hsqrt_pow : ∀ k : ℕ, Real.sqrt ((lam : ℝ) ^ k) = (Real.sqrt (lam : ℝ)) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hlam_r k), ih]
  rw [blockTime_cast_real hlam0 hdvd (by omega), mul_assoc,
    Real.sqrt_mul (pow_nonneg hlam_r _), hsqrt_pow]

private lemma exists_nat_pow_le {r a : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ha : 0 < a) :
    ∃ N : ℕ, 2 ≤ N ∧ r ^ N ≤ a := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ha hr1
  exact ⟨max 2 n, le_max_left _ _,
    (pow_le_pow_of_le_one hr0.le hr1.le (le_max_right 2 n)).trans hn.le⟩

private lemma eventually_round_down_sqrt_mul_log {D : ℕ} (hD : 1 ≤ D) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ T : ℕ, ∀ t ≥ T,
      let t₀ := (t / D) * D
      3 ≤ t₀ ∧
        (1 - δ) * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) ≤
          Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) := by
  obtain ⟨T_lin, hT_lin⟩ := exists_nat_gt ((D : ℝ) / δ)
  obtain ⟨T_log, hT_log⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      ((-Real.log (1 - δ)) / δ))
  refine ⟨max (max 3 (4 * D)) (max T_lin T_log), fun t ht ↦ ?_⟩
  dsimp only
  set t₀ := (t / D) * D
  have ht0_ge : 3 ≤ t₀ := by
    have h4 : 4 ≤ t / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hmul : 4 * D ≤ t₀ := Nat.mul_le_mul_right D h4
    omega
  refine ⟨ht0_ge, ?_⟩
  have hmod : t % D < D := Nat.mod_lt t (by omega)
  have hdiv_mod : t = t₀ + t % D := by
    dsimp [t₀]
    have := Nat.div_add_mod t D
    linarith
  have ht0_sub : (t : ℝ) - (D : ℝ) ≤ (t₀ : ℝ) := by
    have hnat : t ≤ t₀ + D := by omega
    have hcast : (t : ℝ) ≤ (t₀ : ℝ) + (D : ℝ) := by exact_mod_cast hnat
    linarith
  have hD_le : (D : ℝ) ≤ δ * (t : ℝ) := by
    have hT_le : (D : ℝ) / δ < (t : ℝ) :=
      hT_lin.trans_le (by exact_mod_cast (by omega : T_lin ≤ t))
    linarith [(div_lt_iff₀ hδ0).mp hT_le]
  have ht0_lin : (1 - δ) * (t : ℝ) ≤ (t₀ : ℝ) := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1d_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  have hlog_ge : (-Real.log (1 - δ)) / δ ≤ Real.log (t : ℝ) := by
    simpa only [Function.comp_apply] using hT_log t (by omega)
  have hlog_step : (1 - δ) * Real.log (t : ℝ) ≤ Real.log (t₀ : ℝ) := by
    have h1 : -Real.log (1 - δ) ≤ δ * Real.log (t : ℝ) := by
      linarith [(div_le_iff₀ hδ0).mp hlog_ge]
    have h2 : Real.log ((1 - δ) * (t : ℝ)) ≤ Real.log (t₀ : ℝ) :=
      Real.log_le_log (mul_pos h1d_pos ht_pos) ht0_lin
    rw [Real.log_mul h1d_pos.ne' ht_pos.ne'] at h2
    linarith
  have hlogt_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ t))
  have hprod : (1 - δ) ^ 2 * ((t : ℝ) * Real.log (t : ℝ)) ≤ (t₀ : ℝ) * Real.log (t₀ : ℝ) := by
    calc (1 - δ) ^ 2 * ((t : ℝ) * Real.log (t : ℝ))
        = ((1 - δ) * (t : ℝ)) * ((1 - δ) * Real.log (t : ℝ)) := by ring
      _ ≤ (t₀ : ℝ) * Real.log (t₀ : ℝ) :=
          mul_le_mul ht0_lin hlog_step (mul_nonneg h1d_pos.le hlogt_nn) (Nat.cast_nonneg t₀)
  have hlhs : Real.sqrt ((1 - δ) ^ 2 * ((t : ℝ) * Real.log (t : ℝ))) =
      (1 - δ) * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) := by
    rw [Real.sqrt_mul (sq_nonneg (1 - δ)), Real.sqrt_sq h1d_pos.le]
  rw [← hlhs]
  exact Real.sqrt_le_sqrt hprod

/-! ### Theorem 1 (`\label{maintheor1}`) -/

private theorem theorem_1_of_tendsto {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hlim : Filter.Tendsto
      (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t))
      Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
      (2 * Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) ≤ phi1 x t := by
  obtain ⟨y, hy0, hy1, hy_irr, hy_lim, hy12, hy_le⟩ :=
    lemma_no2345_of_tendsto hx0 hx1 hirr hlim
  set ε₀ : ℝ := min ε (1 / 4)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le14 : ε₀ ≤ 1 / 4 := min_le_right _ _
  set δ : ℝ := ε₀ / 12
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hlow_lt1 : max (1 / 2 : ℝ) ((1 - δ / 8) ^ 2) < 1 := by
    refine max_lt (by norm_num) ?_
    have : 0 < 1 - δ / 8 := by linarith
    have : 1 - δ / 8 < 1 := by linarith
    nlinarith
  obtain ⟨lam, hlam_lo, hlam_hi⟩ := exists_rat_btwn hlow_lt1
  have hlam0_r : (0 : ℝ) < (lam : ℝ) :=
    lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hlam_lo.le)
  have hlam0 : (0 : ℚ) < lam := Rat.cast_pos.mp hlam0_r
  have hlam1 : lam < 1 := by exact_mod_cast hlam_hi
  have hlam_sq : (1 - δ / 8) ^ 2 < (lam : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlam_lo
  obtain ⟨M, P, hM, hsumlem⟩ := lemma_sumlem_asymptotic hδ0 hδ1 hlam_sq hlam_hi
  set N : ℕ := max 2 (M * (P + 1))
  have hN_MP : M * (P + 1) ≤ N := le_max_right _ _
  obtain ⟨eps_b, heps_b0, heps_b_d, heps_b_k⟩ := exists_eps_b hδ0
  obtain ⟨T_unif, hT_unif⟩ := lemma_uniformlem hy0 hy1 hy_irr hy_lim heps_b0 hlam0 hlam1 N
  obtain ⟨T_low, hT_low⟩ := lemma_mainlowest_guarded hy0 hy1 hy_irr hy_lim hy12 hδ0 hδ1 heps_b0
    heps_b_d hlam0 hlam1 N
  obtain ⟨T_small, hT_small⟩ := blocks_small_coeff_dichotomy hy0 hy1 hy_irr hy_lim hy12 heps_b0
    heps_b_k hlam0 hlam1 N
  obtain ⟨T_rpow, hT_rpow⟩ := eventually_const_mul_sqrt_mul_log_le_rpow
    (C := 2 * Real.sqrt 2 * kappa4) (by have := kappa4_pos; positivity)
  have hsq2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcoef_le : 2 * Real.sqrt 2 - ε ≤ 2 * Real.sqrt 2 * (1 - δ) ^ 2 := by
    have hδ_eq : 12 * δ = ε₀ := by dsimp [δ]; ring
    have : 2 * Real.sqrt 2 * (1 - δ) ^ 2 =
        2 * Real.sqrt 2 - 4 * Real.sqrt 2 * δ + 2 * Real.sqrt 2 * δ ^ 2 := by ring
    nlinarith [sq_nonneg δ, Real.sqrt_nonneg 2]
  intro T
  set D : ℕ := lam.den ^ N
  have hD_pos : 1 ≤ D := Nat.one_le_pow N _ (Nat.pos_of_ne_zero lam.den_nz)
  set K : ℕ := max (max T 3) (max T_unif (max T_low (max T_small T_rpow)))
  set t₀ : ℕ := D * K
  have hdvd : lam.den ^ N ∣ t₀ := dvd_mul_right D K
  have hK_le_t0 : K ≤ t₀ := Nat.le_mul_of_pos_left K hD_pos
  set bt := blockTime lam N t₀
  have htN_ge : max T 3 ≤ bt N :=
    blockTime_N_ge_of_mul_le hlam0 (Nat.mul_le_mul_left D (le_max_left _ _))
  by_cases hnonunif : ∃ k ∈ Icc 1 (N + 1),
      kappa1 * ((bt (k - 1) - bt k : ℕ) : ℝ) * eps_b ^ 5 ≤
        |phi1List (cfBlock y (bt k) (bt (k - 1)))|
  · obtain ⟨u, hu_mem, hu_rpow⟩ := hT_unif t₀ (by omega) hdvd hnonunif
    simp only [mem_Icc] at hu_mem
    have hu_lo : bt N ≤ u := hu_mem.1
    have hu_ge1 : 1 ≤ u := by omega
    have hsqrt_le := sqrt_mul_log_mono hu_ge1 hu_mem.2
    have hrpow_ge := hT_rpow t₀ (by omega)
    have h1 : (2 * Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((u : ℝ) * Real.log (u : ℝ)) ≤
        2 * Real.sqrt 2 * kappa4 * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) := by
      have hk4 : 0 < kappa4 := kappa4_pos
      have hsq_nn : 0 ≤ Real.sqrt ((u : ℝ) * Real.log (u : ℝ)) := Real.sqrt_nonneg _
      calc (2 * Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((u : ℝ) * Real.log (u : ℝ))
          ≤ 2 * Real.sqrt 2 * kappa4 * Real.sqrt ((u : ℝ) * Real.log (u : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hk4.le) hsq_nn
        _ ≤ 2 * Real.sqrt 2 * kappa4 * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    exact ⟨u, by omega, h1.trans (hrpow_ge.trans (hu_rpow.trans (hy_le u hu_ge1)))⟩
  · push Not at hnonunif
    have hunif : ∀ k ∈ Icc 1 (N + 1),
        |phi1List (cfBlock y (bt k) (bt (k - 1)))| <
          kappa1 * ((cfBlock y (bt k) (bt (k - 1))).length : ℝ) * eps_b ^ 5 := by
      intro k hk
      rw [cfBlock_length]
      exact hnonunif k hk
    by_cases hsmall : ∃ k ∈ Icc 1 N, blockCoeff y lam N t₀ k < (t₀ : ℝ) ^ (-eps_b ^ 5)
    · have hbig := hT_small t₀ (by omega) hdvd hunif hsmall
      have ht0_ge_tN : bt N ≤ t₀ := blockTime_le_top hlam0 hlam1 hdvd N
      have ht0_ge1 : 1 ≤ t₀ := by omega
      have hk4 : 0 < kappa4 := kappa4_pos
      have hsq_nn : 0 ≤ Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) := Real.sqrt_nonneg _
      have h1 : (2 * Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) ≤
          10 * kappa4 * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hk4.le) hsq_nn
      exact ⟨t₀, by omega, h1.trans (hbig.trans (hy_le t₀ ht0_ge1))⟩
    · push Not at hsmall
      have hc_pos : ∀ k ∈ Icc 1 N, 0 < blockCoeff y lam N t₀ k := fun k hk ↦
        blockCoeff_pos hy0.le hy1 hy_irr hlam0 hlam1 (by omega) hdvd
          (Icc_subset_Icc_right (Nat.le_succ N) hk)
      obtain ⟨i, hi, hcomb⟩ := hsumlem hN_MP (eta := 1 / kappa4 ^ 2)
        (by have := kappa4_pos; positivity) hc_pos
      have hmain := hT_low t₀ (by omega) hdvd hunif hsmall i hi
      rw [← kappa4_sq_mul_combPhi_eq] at hmain
      set m := blockMaxIdx y (bt i) (bt (i - 1))
      have hi' := mem_Icc.mp hi
      have hti_lt : bt i < bt (i - 1) :=
        blockTime_strictAnti hlam0 hlam1 (by omega) hdvd (mem_Icc.mpr ⟨hi'.1, by omega⟩)
      have hm_gt : bt i < m := blockMaxIdx_gt hti_lt
      have hm_le : m ≤ bt (i - 1) := blockMaxIdx_le hti_lt
      have htN_le_ti : bt N ≤ bt i := blockTime_N_le hlam0 hlam1 hdvd hi'.2
      have hti1_le_t0 : bt (i - 1) ≤ t₀ := blockTime_le_top hlam0 hlam1 hdvd (i - 1)
      have hm_ge1 : 1 ≤ m := by omega
      have hsqrt_m_le : Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) ≤
          Real.sqrt ((bt (i - 1) : ℝ) * Real.log (t₀ : ℝ)) := by
        have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
        exact Real.sqrt_le_sqrt (mul_le_mul (by exact_mod_cast hm_le)
          (Real.log_le_log (by linarith) (by exact_mod_cast hm_le.trans hti1_le_t0))
          (Real.log_nonneg hm_r) (Nat.cast_nonneg _))
      have h1 : 2 * Real.sqrt 2 * kappa4 * (1 - δ) ≤
          kappa4 ^ 2 * combPhi (lam : ℝ) (1 / kappa4 ^ 2) N (blockCoeff y lam N t₀) i := by
        have := mul_le_mul_of_nonneg_left hcomb (sq_nonneg kappa4)
        rw [← mul_assoc, kappa4_sq_mul_sqrt_eight_inv] at this
        exact this
      have h2 : 2 * Real.sqrt 2 * kappa4 * (1 - δ) ^ 2 *
            Real.sqrt ((bt (i - 1) : ℝ) * Real.log (t₀ : ℝ)) ≤ phi1 y m := by
        have hstep := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1
            (Real.sqrt_nonneg ((bt (i - 1) : ℝ) * Real.log (t₀ : ℝ))))
          (by linarith : 0 ≤ 1 - δ)
        linarith [show 2 * Real.sqrt 2 * kappa4 * (1 - δ) *
            Real.sqrt ((bt (i - 1) : ℝ) * Real.log (t₀ : ℝ)) * (1 - δ) =
          2 * Real.sqrt 2 * kappa4 * (1 - δ) ^ 2 *
            Real.sqrt ((bt (i - 1) : ℝ) * Real.log (t₀ : ℝ)) by ring]
      have h3 : (2 * Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) ≤
          2 * Real.sqrt 2 * kappa4 * (1 - δ) ^ 2 *
            Real.sqrt ((bt (i - 1) : ℝ) * Real.log (t₀ : ℝ)) := by
        have hk4 : 0 < kappa4 := kappa4_pos
        calc (2 * Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((m : ℝ) * Real.log (m : ℝ))
            ≤ (2 * Real.sqrt 2 * (1 - δ) ^ 2) * kappa4 *
                Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le hk4.le)
                (Real.sqrt_nonneg _)
          _ = 2 * Real.sqrt 2 * kappa4 * (1 - δ) ^ 2 *
                Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) := by ring
          _ ≤ 2 * Real.sqrt 2 * kappa4 * (1 - δ) ^ 2 *
                Real.sqrt ((bt (i - 1) : ℝ) * Real.log (t₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_m_le (by positivity)
      exact ⟨m, by omega, h3.trans (h2.trans (hy_le m hm_ge1))⟩

/-- **Theorem 1** (`\label{maintheor1}`, `\label{mainineqth1}`): for every irrational `x ∈ (0, 1)`
with `?'(x) = 0` and every `ε > 0`, there exist arbitrarily large `t : ℕ` satisfying
`(2 * √2 - ε) * κ₄ * √(t * log t) ≤ φ⁽¹⁾_x(t)`. -/
theorem theorem_1 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hderiv : HasDerivAt Real.minkowskiQuestionMark 0 x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
      (2 * Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) ≤ phi1 x t :=
  theorem_1_of_tendsto hx0 hx1 hirr ((lemma_derlemsym hx0 hx1 hirr).mp hderiv) hε

/-! ### Theorem 2(i) (`\label{maintheor2}`) -/

private theorem theorem_2_i_of_tendsto {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hlim : Filter.Tendsto
      (fun t : ℕ ↦ ((GenContFract.continuant (cfPrefix x t) : ℕ) : ℝ) /
        (Real.sqrt 2) ^ (partialQuotSum x t))
      Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, ∃ u ≤ t,
      (Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) ≤ phi1 x u := by
  obtain ⟨y, hy0, hy1, hy_irr, hy_lim, hy12, hy_le⟩ :=
    lemma_no2345_of_tendsto hx0 hx1 hirr hlim
  set ε₀ : ℝ := min ε (1 / 4)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le14 : ε₀ ≤ 1 / 4 := min_le_right _ _
  set δ : ℝ := ε₀ / 12
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hlow_lt1 : max (1 / 2 : ℝ) (1 - δ ^ 2 / 16) < 1 :=
    max_lt (by norm_num) (by nlinarith)
  obtain ⟨lam, hlam_lo, hlam_hi⟩ := exists_rat_btwn hlow_lt1
  have hlam0_r : (0 : ℝ) < (lam : ℝ) :=
    lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hlam_lo.le)
  have hlam0 : (0 : ℚ) < lam := Rat.cast_pos.mp hlam0_r
  have hlam1 : lam < 1 := by exact_mod_cast hlam_hi
  have hlam_sq : 1 - δ ^ 2 / 16 < (lam : ℝ) := lt_of_le_of_lt (le_max_right _ _) hlam_lo
  obtain ⟨N, hN2, hlamN⟩ := exists_nat_pow_le hlam0_r hlam_hi (by positivity : 0 < δ / 4)
  have hN1 : 1 ≤ N := by omega
  obtain ⟨eps_b, heps_b0, heps_b_d, heps_b_k⟩ := exists_eps_b hδ0
  obtain ⟨T_unif, hT_unif⟩ := lemma_uniformlem hy0 hy1 hy_irr hy_lim heps_b0 hlam0 hlam1 N
  obtain ⟨T_low, hT_low⟩ := lemma_mainlowest_guarded hy0 hy1 hy_irr hy_lim hy12 hδ0 hδ1 heps_b0
    heps_b_d hlam0 hlam1 N
  obtain ⟨T_small, hT_small⟩ := blocks_small_coeff_dichotomy hy0 hy1 hy_irr hy_lim hy12 heps_b0
    heps_b_k hlam0 hlam1 N
  obtain ⟨T_rpow, hT_rpow⟩ := eventually_const_mul_sqrt_mul_log_le_rpow
    (C := Real.sqrt 2 * kappa4) (by have := kappa4_pos; positivity)
  set D : ℕ := lam.den ^ N
  have hD_pos : 1 ≤ D := Nat.one_le_pow N _ (Nat.pos_of_ne_zero lam.den_nz)
  obtain ⟨T_rnd, hT_rnd⟩ := eventually_round_down_sqrt_mul_log hD_pos hδ0 hδ1
  have hsq2_lt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcoef3 : Real.sqrt 2 - ε ≤ Real.sqrt 2 * (1 - δ) ^ 3 := by
    have hδ_eq : 12 * δ = ε₀ := by dsimp [δ]; ring
    have hcube : 1 - 3 * δ ≤ (1 - δ) ^ 3 := by
      have : (1 - δ) ^ 3 - (1 - 3 * δ) = δ ^ 2 * (3 - δ) := by ring
      nlinarith [sq_nonneg δ]
    nlinarith [Real.sqrt_nonneg 2]
  set T_base : ℕ := max (max D 3) (max T_unif (max T_low (max T_small T_rpow)))
  refine ⟨max T_rnd (T_base + D), fun t ht ↦ ?_⟩
  set t₀ : ℕ := (t / D) * D
  have hdvd : lam.den ^ N ∣ t₀ := dvd_mul_left D (t / D)
  have ht0_le_t : t₀ ≤ t := Nat.div_mul_le_self t D
  have ht0_ge_base : T_base ≤ t₀ := by
    have hmod : t % D < D := Nat.mod_lt t (by omega)
    have hdiv_mod : t = t₀ + t % D := by
      dsimp [t₀]
      have := Nat.div_add_mod t D
      linarith
    omega
  obtain ⟨ht0_ge3, hround⟩ := hT_rnd t (by omega)
  set bt := blockTime lam N t₀
  have htN_ge1 : 1 ≤ bt N :=
    blockTime_N_ge_of_mul_le hlam0 (by simpa [D] using (by omega : D ≤ t₀))
  have h1d_le1 : 1 - δ ≤ 1 := by linarith
  have h1d_pos : 0 < 1 - δ := by linarith
  have hcube_le_lin : (1 - δ) ^ 3 ≤ 1 - δ := by
    have hsq : (1 - δ) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  by_cases hnonunif : ∃ k ∈ Icc 1 (N + 1),
      kappa1 * ((bt (k - 1) - bt k : ℕ) : ℝ) * eps_b ^ 5 ≤
        |phi1List (cfBlock y (bt k) (bt (k - 1)))|
  · obtain ⟨u, hu_mem, hu_rpow⟩ := hT_unif t₀ (by omega) hdvd hnonunif
    simp only [mem_Icc] at hu_mem
    have hu_lo : bt N ≤ u := hu_mem.1
    have hu_ge1 : 1 ≤ u := by omega
    have hrpow_ge := hT_rpow t₀ (by omega)
    have hk4 : 0 < kappa4 := kappa4_pos
    have h1 : (Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) ≤
        Real.sqrt 2 * kappa4 * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) := by
      calc (Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ))
          ≤ Real.sqrt 2 * (1 - δ) ^ 3 * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef3 hk4.le)
              (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt 2 * (1 - δ) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hcube_le_lin (Real.sqrt_nonneg 2)) hk4.le)
              (Real.sqrt_nonneg _)
        _ = Real.sqrt 2 * kappa4 * ((1 - δ) * Real.sqrt ((t : ℝ) * Real.log (t : ℝ))) := by ring
        _ ≤ Real.sqrt 2 * kappa4 * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left hround (by positivity)
    exact ⟨u, hu_mem.2.trans ht0_le_t, h1.trans (hrpow_ge.trans (hu_rpow.trans (hy_le u hu_ge1)))⟩
  · push Not at hnonunif
    have hunif : ∀ k ∈ Icc 1 (N + 1),
        |phi1List (cfBlock y (bt k) (bt (k - 1)))| <
          kappa1 * ((cfBlock y (bt k) (bt (k - 1))).length : ℝ) * eps_b ^ 5 := by
      intro k hk
      rw [cfBlock_length]
      exact hnonunif k hk
    by_cases hsmall : ∃ k ∈ Icc 1 N, blockCoeff y lam N t₀ k < (t₀ : ℝ) ^ (-eps_b ^ 5)
    · have hbig := hT_small t₀ (by omega) hdvd hunif hsmall
      have ht0_ge1 : 1 ≤ t₀ := by omega
      have hk4 : 0 < kappa4 := kappa4_pos
      have h1 : (Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) ≤
          10 * kappa4 * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) := by
        calc (Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ))
            ≤ Real.sqrt 2 * (1 - δ) ^ 3 * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef3 hk4.le)
                (Real.sqrt_nonneg _)
          _ ≤ Real.sqrt 2 * (1 - δ) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hcube_le_lin (Real.sqrt_nonneg 2)) hk4.le)
                (Real.sqrt_nonneg _)
          _ = Real.sqrt 2 * kappa4 * ((1 - δ) * Real.sqrt ((t : ℝ) * Real.log (t : ℝ))) := by ring
          _ ≤ Real.sqrt 2 * kappa4 * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left hround (by positivity)
          _ ≤ 10 * kappa4 * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hk4.le)
                (Real.sqrt_nonneg _)
      exact ⟨t₀, ht0_le_t, h1.trans (hbig.trans (hy_le t₀ ht0_ge1))⟩
    · push Not at hsmall
      have hc_pos : ∀ k ∈ Icc 1 N, 0 < blockCoeff y lam N t₀ k := fun k hk ↦
        blockCoeff_pos hy0.le hy1 hy_irr hlam0 hlam1 (by omega) hdvd
          (Icc_subset_Icc_right (Nat.le_succ N) hk)
      obtain ⟨i, hi, hcombP⟩ := lemma_sumlemprime_asymptotic hδ0 hδ1 hlam_sq hlam_hi
        (eta := 1 / kappa4 ^ 2) (by have := kappa4_pos; positivity) hN2 hlamN
        (hc_pos 1 (mem_Icc.mpr ⟨le_rfl, hN1⟩)).le
        (fun k hk ↦ hc_pos k (Icc_subset_Icc_left (by omega) hk))
      have hmain := hT_low t₀ (by omega) hdvd hunif hsmall i hi
      rw [← kappa4_sq_mul_combPhi_eq, sqrt_blockTime_log_eq hlam0 hdvd hi] at hmain
      set m := blockMaxIdx y (bt i) (bt (i - 1))
      have hi' := mem_Icc.mp hi
      have hti_lt : bt i < bt (i - 1) :=
        blockTime_strictAnti hlam0 hlam1 (by omega) hdvd (mem_Icc.mpr ⟨hi'.1, by omega⟩)
      have hm_gt : bt i < m := blockMaxIdx_gt hti_lt
      have hm_le : m ≤ bt (i - 1) := blockMaxIdx_le hti_lt
      have htN_le_ti : bt N ≤ bt i := blockTime_N_le hlam0 hlam1 hdvd hi'.2
      have hti1_le_t0 : bt (i - 1) ≤ t₀ := blockTime_le_top hlam0 hlam1 hdvd (i - 1)
      have hm_ge1 : 1 ≤ m := by omega
      have hcomb_nn : 0 ≤ combPhi (lam : ℝ) (1 / kappa4 ^ 2) N (blockCoeff y lam N t₀) i := by
        have := eta_mul_le_combPhi (lam := (lam : ℝ)) (eta := 1 / kappa4 ^ 2) hlam_hi.le
          (N := N) (i := i) (fun k hk ↦ hc_pos k (Icc_subset_Icc_left (by omega) hk))
        have hci : 0 ≤ blockCoeff y lam N t₀ i := (hc_pos i hi).le
        have : 0 ≤ (1 / kappa4 ^ 2) * blockCoeff y lam N t₀ i := by positivity
        linarith
      have hpow_ge : (Real.sqrt (lam : ℝ)) ^ i ≤ (Real.sqrt (lam : ℝ)) ^ (i - 1) :=
        pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hlam_hi.le) (by omega)
      have hphi_ge_prime :
          combPhiPrime (lam : ℝ) (1 / kappa4 ^ 2) N (blockCoeff y lam N t₀) i ≤
            combPhi (lam : ℝ) (1 / kappa4 ^ 2) N (blockCoeff y lam N t₀) i *
              (Real.sqrt (lam : ℝ)) ^ (i - 1) := by
        rw [combPhiPrime_def, mul_comm]
        exact mul_le_mul_of_nonneg_left hpow_ge hcomb_nn
      have h1 : Real.sqrt 2 * kappa4 * (1 - δ) ≤
          kappa4 ^ 2 *
            (combPhi (lam : ℝ) (1 / kappa4 ^ 2) N (blockCoeff y lam N t₀) i *
              (Real.sqrt (lam : ℝ)) ^ (i - 1)) := by
        have := mul_le_mul_of_nonneg_left (hcombP.trans hphi_ge_prime) (sq_nonneg kappa4)
        rw [← mul_assoc, kappa4_sq_mul_sqrt_two_inv] at this
        exact this
      have h2 : Real.sqrt 2 * kappa4 * (1 - δ) ^ 2 *
            Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) ≤ phi1 y m := by
        have hstep := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg ((t₀ : ℝ) * Real.log (t₀ : ℝ))))
          h1d_pos.le
        have hrhs : kappa4 ^ 2 *
              (combPhi (lam : ℝ) (1 / kappa4 ^ 2) N (blockCoeff y lam N t₀) i *
                (Real.sqrt (lam : ℝ)) ^ (i - 1)) *
              Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) * (1 - δ) =
            kappa4 ^ 2 * combPhi (lam : ℝ) (1 / kappa4 ^ 2) N (blockCoeff y lam N t₀) i *
              ((Real.sqrt (lam : ℝ)) ^ (i - 1) * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ))) *
              (1 - δ) := by ring
        linarith [show Real.sqrt 2 * kappa4 * (1 - δ) *
            Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) * (1 - δ) =
          Real.sqrt 2 * kappa4 * (1 - δ) ^ 2 *
            Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) by ring]
      have h3 : (Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) ≤
          Real.sqrt 2 * kappa4 * (1 - δ) ^ 2 * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) := by
        have hk4 : 0 < kappa4 := kappa4_pos
        calc (Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ))
            ≤ Real.sqrt 2 * (1 - δ) ^ 3 * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef3 hk4.le)
                (Real.sqrt_nonneg _)
          _ = Real.sqrt 2 * kappa4 * (1 - δ) ^ 2 *
                ((1 - δ) * Real.sqrt ((t : ℝ) * Real.log (t : ℝ))) := by ring
          _ ≤ Real.sqrt 2 * kappa4 * (1 - δ) ^ 2 * Real.sqrt ((t₀ : ℝ) * Real.log (t₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left hround (by positivity)
      exact ⟨m, hm_le.trans (hti1_le_t0.trans ht0_le_t), h3.trans (h2.trans (hy_le m hm_ge1))⟩

/-- **Theorem 2(i)** (`\label{maintheor2}`, `\label{mainineqth21}`): for every irrational
`x ∈ (0, 1)` with `?'(x) = 0` and every `ε > 0`, for all sufficiently large `t : ℕ` there exists
`u ≤ t` satisfying `(√2 - ε) * κ₄ * √(t * log t) ≤ φ⁽¹⁾_x(u)`. -/
theorem theorem_2_i {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hderiv : HasDerivAt Real.minkowskiQuestionMark 0 x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, ∃ u ≤ t,
      (Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) ≤ phi1 x u :=
  theorem_2_i_of_tendsto hx0 hx1 hirr ((lemma_derlemsym hx0 hx1 hirr).mp hderiv) hε

/-- Maximum (`Finset.sup'`) formulation of **Theorem 2(i)** (`\label{mainineqth21}`): for every
irrational `x ∈ (0, 1)` with `?'(x) = 0` and every `ε > 0`, all sufficiently large `t : ℕ`
satisfy `(√2 - ε) * κ₄ * √(t * log t) ≤ (Finset.range (t + 1)).sup' _ (phi1 x)`. -/
theorem theorem_2_i_max {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x)
    (hderiv : HasDerivAt Real.minkowskiQuestionMark 0 x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T,
      (Real.sqrt 2 - ε) * kappa4 * Real.sqrt ((t : ℝ) * Real.log (t : ℝ)) ≤
        (Finset.range (t + 1)).sup' Finset.nonempty_range_add_one (phi1 x) := by
  obtain ⟨T, hT⟩ := theorem_2_i hx0 hx1 hirr hderiv hε
  refine ⟨T, fun t ht ↦ ?_⟩
  obtain ⟨u, hut, hphi⟩ := hT t ht
  exact hphi.trans (Finset.le_sup' (phi1 x) (Finset.mem_range.mpr (by omega)))

end Papers.arxiv_2107_00461

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "A Family of Bounded and
   Analytic Hyper-Operators", arXiv:2106.03935, https://arxiv.org/abs/2106.03935. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03935.Defs
public import PaperLib.Dynamics.Complex.KoenigsLinearization
public import PaperLib.Analysis.Complex.IsolatedSingularity
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Positive-Coefficient Koenigs Inverse Series (`arXiv:2106.03935v1`, Section 4)

This module constructs the positive-coefficient inverse Koenigs power series
$S_\alpha(v) = \sum_{n=1}^\infty a_n v^n$ for $\alpha \in (1, \eta)$ (`etaThreshold = e^{1/e}`),
matches it near $0$ with the local Koenigs inverse linearization from
`Dynamics.exists_koenigs_inverse_ball`, and establishes via an analytic radius bootstrap the
unique positive initial coordinate $v_1 = \mathrm{tetInitCoord}(\alpha)$ satisfying
$S_\alpha(v_1) = \omega_\alpha - 1$ with $v_1 / \lambda_\alpha < R_K$.

## Main declarations

* `tetInvSeriesCoeff`: positive-coefficient Koenigs inverse series coefficients $a_n$ with
  $a_0 = 0$, $a_1 = 1$, and $a_n > 0$ for $n \ge 1$.
* `tetInvSeries`, `tetInvSum`, `tetInvRealSum`: the complex and real Koenigs inverse series
  and analyticity/positivity API on the disk of convergence.
* `existsUnique_tetInitCoord`, `tetInitCoord`, `tetInitCoord_div_lt_radius`: existence and
  uniqueness of $v_1 > 0$ solving $S_\alpha(v_1) = \omega_\alpha - 1$ strictly inside the
  scaled disk $v_1 / \lambda_\alpha < R_K$.

## Source correspondence

* `arXiv:2106.03935v1`, Section 4 (`main.tex` lines 450–486, 548–568).
-/

public section

open Filter Function Metric Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2106_03935

/-! ### 1. Positive-coefficient Koenigs inverse series -/

private noncomputable def seriesPowCoeff {R : Type*} [CommRing R] (a : ℕ → R) : ℕ → ℕ → R
  | 0, n => if n = 0 then 1 else 0
  | k + 1, n => ∑ x ∈ Finset.antidiagonal n, a x.1 * seriesPowCoeff a k x.2

private lemma seriesPowCoeff_eq_coeff_pow {R : Type*} [CommRing R] (a : ℕ → R) (k n : ℕ) :
    seriesPowCoeff a k n = PowerSeries.coeff n (PowerSeries.mk a ^ k) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    rfl
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul, seriesPowCoeff]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [PowerSeries.coeff_mk, ih]

private lemma seriesPowCoeff_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : ℕ → R) (k n : ℕ) :
    seriesPowCoeff (fun m ↦ f (a m)) k n = f (seriesPowCoeff a k n) := by
  induction k generalizing n with
  | zero =>
    rw [seriesPowCoeff, seriesPowCoeff]
    split_ifs <;> simp
  | succ k ih =>
    rw [seriesPowCoeff, seriesPowCoeff, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, ih]

private lemma seriesPowCoeff_scale {R : Type*} [CommRing R] (c : R) (a : ℕ → R) (k n : ℕ) :
    seriesPowCoeff (fun m ↦ c ^ m * a m) k n = c ^ n * seriesPowCoeff a k n := by
  induction k generalizing n with
  | zero =>
    rw [seriesPowCoeff, seriesPowCoeff]
    split_ifs with hn <;> simp [hn]
  | succ k ih =>
    rw [seriesPowCoeff, seriesPowCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [ih, ← hx, pow_add]
    ring

private lemma seriesPowCoeff_const_mul {R : Type*} [CommRing R] (c : R) (b : ℕ → R)
    (j r : ℕ) :
    seriesPowCoeff (fun t ↦ c * b t) j r = c ^ j * seriesPowCoeff b j r := by
  induction j generalizing r with
  | zero => rw [seriesPowCoeff, seriesPowCoeff, pow_zero, one_mul]
  | succ j ih =>
    rw [seriesPowCoeff, seriesPowCoeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ih, pow_succ]
    ring

private lemma seriesPowCoeff_eq_zero_of_lt {R : Type*} [CommRing R] {a : ℕ → R} (ha0 : a 0 = 0)
    {k n : ℕ} (hkn : n < k) : seriesPowCoeff a k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [seriesPowCoeff]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rcases eq_or_ne x.1 0 with h0 | h0
    · simp [h0, ha0]
    · have hx2 : x.2 < k := by omega
      simp [ih hx2]

private lemma seriesPowCoeff_nonneg {a : ℕ → ℝ} (ha : ∀ m, 0 ≤ a m) (k n : ℕ) :
    0 ≤ seriesPowCoeff a k n := by
  induction k generalizing n with
  | zero =>
    rw [seriesPowCoeff]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [seriesPowCoeff]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (ha x.1) (ih x.2)

private lemma seriesPowCoeff_congr_lt {R : Type*} [CommRing R] {a b : ℕ → R}
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) {k n : ℕ} (hk : 2 ≤ k) (h : ∀ m < n, a m = b m) :
    seriesPowCoeff a k n = seriesPowCoeff b k n := by
  have hle : ∀ j r, r < n → seriesPowCoeff a j r = seriesPowCoeff b j r := by
    intro j
    induction j with
    | zero => intro r _; rfl
    | succ j ih =>
      intro r hr
      rw [seriesPowCoeff, seriesPowCoeff]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [h x.1 (by omega), ih x.2 (by omega)]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rw [seriesPowCoeff, seriesPowCoeff]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  rcases eq_or_ne x.1 0 with h0 | h0
  · simp [h0, ha0, hb0]
  · rcases eq_or_ne x.2 0 with h2 | h2
    · have hk1 : 0 < k' + 1 := Nat.succ_pos k'
      rw [h2, seriesPowCoeff_eq_zero_of_lt ha0 hk1, seriesPowCoeff_eq_zero_of_lt hb0 hk1,
        mul_zero, mul_zero]
    · rw [h x.1 (by omega), hle (k' + 1) x.2 (by omega)]

private noncomputable def tetInvSeriesCoeffAux (ω lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let a : ℕ → ℝ := fun m ↦ if _ : m < n + 2 then tetInvSeriesCoeffAux ω lam m else 0
    (1 - lam ^ (n + 1))⁻¹ * (lam⁻¹ *
      ∑ k ∈ Finset.Icc 2 (n + 2),
        (lam ^ (n + 2) / ((k : ℝ) * ω ^ (k - 1))) * seriesPowCoeff a k (n + 2))
termination_by n => n

/-- The coefficients $a_n$ of the inverse Koenigs power series $S(v) = \sum_{n=1}^\infty a_n v^n$
solving $\omega_\alpha - S(v) = \psi(-v)$ around $0$. -/
noncomputable def tetInvSeriesCoeff (α : ℝ) (n : ℕ) : ℝ :=
  tetInvSeriesCoeffAux (tetFixedPt α) (tetMultiplier α) n

/-- Constant coefficient `tetInvSeriesCoeff α 0 = 0`. -/
@[simp]
theorem tetInvSeriesCoeff_zero (α : ℝ) : tetInvSeriesCoeff α 0 = 0 := by
  simp [tetInvSeriesCoeff, tetInvSeriesCoeffAux.eq_1]

/-- Linear coefficient `tetInvSeriesCoeff α 1 = 1`. -/
@[simp]
theorem tetInvSeriesCoeff_one (α : ℝ) : tetInvSeriesCoeff α 1 = 1 := by
  simp [tetInvSeriesCoeff, tetInvSeriesCoeffAux.eq_2]

/-- Recurrence relation for `tetInvSeriesCoeff α n` when `n ≥ 2`. -/
theorem tetInvSeriesCoeff_rec {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {n : ℕ} (hn : 2 ≤ n) :
    (1 - tetMultiplier α ^ (n - 1)) * tetInvSeriesCoeff α n =
      (tetMultiplier α)⁻¹ * ∑ k ∈ Finset.Icc 2 n,
        (tetMultiplier α ^ n / ((k : ℝ) * tetFixedPt α ^ (k - 1))) *
          PowerSeries.coeff n (PowerSeries.mk (tetInvSeriesCoeff α) ^ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
  have hlam_lt : tetMultiplier α < 1 := tetMultiplier_lt_one hα1 hαη
  have hdenom : 1 - tetMultiplier α ^ (m + 1) ≠ 0 := by
    have hpow : tetMultiplier α ^ (m + 1) < 1 :=
      pow_lt_one₀ hlam_pos.le hlam_lt (Nat.succ_ne_zero m)
    linarith
  have haux : tetInvSeriesCoeff α (m + 2) =
      (1 - tetMultiplier α ^ (m + 1))⁻¹ * ((tetMultiplier α)⁻¹ *
        ∑ k ∈ Finset.Icc 2 (m + 2),
          (tetMultiplier α ^ (m + 2) / ((k : ℝ) * tetFixedPt α ^ (k - 1))) *
            seriesPowCoeff (fun r ↦ if r < m + 2 then tetInvSeriesCoeff α r else 0)
              k (m + 2)) := by
    simp only [tetInvSeriesCoeff, tetInvSeriesCoeffAux.eq_3]
    rfl
  rw [haux, show m + 2 - 1 = m + 1 by omega, ← mul_assoc, mul_inv_cancel₀ hdenom, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [← seriesPowCoeff_eq_coeff_pow]
  congr 1
  refine seriesPowCoeff_congr_lt (by simp) (tetInvSeriesCoeff_zero α) hk.1 fun r hr ↦ ?_
  simp [hr]

/-- Every coefficient `tetInvSeriesCoeff α n` for `n ≥ 1` is strictly positive. -/
theorem tetInvSeriesCoeff_pos {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    ∀ {n : ℕ}, 1 ≤ n → 0 < tetInvSeriesCoeff α n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [tetInvSeriesCoeff_one]
      exact zero_lt_one
    · have hrec := tetInvSeriesCoeff_rec hα1 hαη hn2
      have hω1 : 1 < tetFixedPt α := one_lt_tetFixedPt hα1 hαη
      have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
      have hlam_lt : tetMultiplier α < 1 := tetMultiplier_lt_one hα1 hαη
      have hdenom : 0 < 1 - tetMultiplier α ^ (n - 1) := by
        have hpow : tetMultiplier α ^ (n - 1) < 1 :=
          pow_lt_one₀ hlam_pos.le hlam_lt (by omega)
        linarith
      have hnonneg : ∀ m < n, 0 ≤ tetInvSeriesCoeff α m := by
        intro m hm
        rcases m with _ | m
        · simp
        · exact (ih (m + 1) hm (Nat.succ_pos m)).le
      let b : ℕ → ℝ := fun m ↦ if m < n then tetInvSeriesCoeff α m else 0
      have hb_nn : ∀ m, 0 ≤ b m := fun m ↦ by
        dsimp [b]
        split_ifs with hm
        · exact hnonneg m hm
        · exact le_rfl
      have hb_eq : ∀ k ∈ Finset.Icc 2 n,
          PowerSeries.coeff n (PowerSeries.mk (tetInvSeriesCoeff α) ^ k) =
            seriesPowCoeff b k n := by
        intro k hk
        rw [← seriesPowCoeff_eq_coeff_pow]
        refine seriesPowCoeff_congr_lt (tetInvSeriesCoeff_zero α) (by simp [b])
          (Finset.mem_Icc.mp hk).1 fun m hm ↦ ?_
        simp [b, hm]
      have hterm_nn : ∀ k ∈ Finset.Icc 2 n,
          0 ≤ (tetMultiplier α ^ n / ((k : ℝ) * tetFixedPt α ^ (k - 1))) *
            PowerSeries.coeff n (PowerSeries.mk (tetInvSeriesCoeff α) ^ k) := by
        intro k hk
        rw [hb_eq k hk]
        have hk_pos : (0 : ℝ) < k := by
          exact_mod_cast (lt_of_lt_of_le (by norm_num) (Finset.mem_Icc.mp hk).1)
        exact mul_nonneg (div_nonneg (pow_nonneg hlam_pos.le _)
          (mul_nonneg hk_pos.le (pow_nonneg (by linarith) _))) (seriesPowCoeff_nonneg hb_nn k n)
      have h2_mem : 2 ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨le_rfl, hn2⟩
      have h2_pos : 0 < seriesPowCoeff b 2 n := by
        rw [seriesPowCoeff]
        have h1_mem : (1, n - 1) ∈ Finset.antidiagonal n :=
          Finset.mem_antidiagonal.mpr (by omega)
        have h1_pos : 0 < b 1 * seriesPowCoeff b 1 (n - 1) := by
          have hb1 : b 1 = 1 := by simp [b, show 1 < n by omega]
          have hs1 : seriesPowCoeff b 1 (n - 1) = b (n - 1) := by
            rw [seriesPowCoeff]
            refine (Finset.sum_eq_single (n - 1, 0) ?_ ?_).trans ?_
            · intro x hx hne
              rw [Finset.mem_antidiagonal] at hx
              have hx2 : x.2 ≠ 0 := by
                intro hx0
                apply hne
                ext <;> omega
              simp [seriesPowCoeff, hx2]
            · intro hmem
              exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
            · simp [seriesPowCoeff]
          rw [hb1, one_mul, hs1]
          dsimp [b]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
          exact ih (n - 1) (by omega) (by omega)
        exact Finset.sum_pos' (fun x _ ↦ mul_nonneg (hb_nn x.1) (seriesPowCoeff_nonneg hb_nn 1 x.2))
          ⟨(1, n - 1), h1_mem, h1_pos⟩
      have h2_term_pos :
          0 < (tetMultiplier α ^ n / ((2 : ℝ) * tetFixedPt α ^ (2 - 1))) *
            PowerSeries.coeff n (PowerSeries.mk (tetInvSeriesCoeff α) ^ 2) := by
        rw [hb_eq 2 h2_mem]
        exact mul_pos (div_pos (pow_pos hlam_pos _) (by norm_num; linarith)) h2_pos
      have hsum_pos : 0 < ∑ k ∈ Finset.Icc 2 n,
          (tetMultiplier α ^ n / ((k : ℝ) * tetFixedPt α ^ (k - 1))) *
            PowerSeries.coeff n (PowerSeries.mk (tetInvSeriesCoeff α) ^ k) :=
        Finset.sum_pos' hterm_nn ⟨2, h2_mem, h2_term_pos⟩
      have hrhs : 0 < (1 - tetMultiplier α ^ (n - 1)) * tetInvSeriesCoeff α n := by
        rw [hrec]
        exact mul_pos (inv_pos.mpr hlam_pos) hsum_pos
      exact pos_of_mul_pos_right hrhs hdenom.le

/-- Every coefficient `tetInvSeriesCoeff α n` is nonnegative. -/
theorem tetInvSeriesCoeff_nonneg {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) (n : ℕ) :
    0 ≤ tetInvSeriesCoeff α n := by
  rcases n with _ | n
  · simp
  · exact (tetInvSeriesCoeff_pos hα1 hαη (Nat.succ_pos n)).le

/-! ### 2. Matching Koenigs linearization and positive radius of convergence -/

private noncomputable def phiExp (α : ℝ) (ξ : ℂ) : ℂ :=
  Complex.exp (ξ * (Real.log α : ℂ))

private lemma analyticOnNhd_phiExp (α : ℝ) : AnalyticOnNhd ℂ (phiExp α) Set.univ := fun _ _ ↦
  (analyticAt_id.mul analyticAt_const).cexp

private lemma isFixedPt_phiExp {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    IsFixedPt (phiExp α) (tetFixedPt α : ℂ) := by
  rw [IsFixedPt, phiExp, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    exp_tetFixedPt_mul_log hα1 hαη]

private lemma deriv_phiExp_fixedPt {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    deriv (phiExp α) (tetFixedPt α : ℂ) = (tetMultiplier α : ℂ) := by
  have h1 : HasDerivAt (fun ξ : ℂ ↦ ξ * (Real.log α : ℂ)) (Real.log α : ℂ)
      (tetFixedPt α : ℂ) := by
    simpa using (hasDerivAt_id (tetFixedPt α : ℂ)).mul_const (Real.log α : ℂ)
  have h2 : HasDerivAt (phiExp α)
      (phiExp α (tetFixedPt α : ℂ) * (Real.log α : ℂ)) (tetFixedPt α : ℂ) := h1.cexp
  rw [h2.deriv, (isFixedPt_phiExp hα1 hαη).eq, ← Complex.ofReal_mul,
    tetFixedPt_mul_log_eq_tetMultiplier hα1 hαη]

private lemma coeff_taylorSeries_comp_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries (fun v ↦ f (c * v)) 0) =
      c ^ n * PowerSeries.coeff n (TauCeti.taylorSeries f 0) := by
  obtain ⟨p, _, hp⟩ := hf
  let L : ℂ →L[ℂ] ℂ := c • ContinuousLinearMap.id ℂ ℂ
  have hp_at : HasFPowerSeriesAt f p (L 0) := by simpa using hp.hasFPowerSeriesAt
  have hcomp : HasFPowerSeriesAt (fun v ↦ f (c * v)) (p.compContinuousLinearMap L) 0 := by
    simpa [L, smul_eq_mul, Function.comp_def] using hp_at.compContinuousLinearMap
  have hp_at0 : HasFPowerSeriesAt f p 0 := by simpa using hp_at
  rw [hcomp.coeff_taylorSeries, hp_at0.coeff_taylorSeries, FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.coeff, FormalMultilinearSeries.compContinuousLinearMap_apply]
  have hL1 : (⇑L ∘ (1 : Fin n → ℂ)) = fun _ ↦ c := by
    ext
    simp [L]
  rw [hL1]
  have hsmul : p n (fun _ : Fin n ↦ c) = c ^ n • p n (fun _ : Fin n ↦ 1) := by
    simp
  rw [hsmul, smul_eq_mul]
  rfl

private lemma taylorSeries_coeff_eq_zero_of_mul_pow {Q : ℂ → ℂ} (hQ : AnalyticAt ℂ Q 0)
    {m n : ℕ} (hnm : n < m) :
    PowerSeries.coeff n (TauCeti.taylorSeries (fun v ↦ v ^ m * Q v) 0) = 0 := by
  have hid : AnalyticAt ℂ (fun v : ℂ ↦ v) 0 := analyticAt_id
  have hpow : AnalyticAt ℂ (fun v : ℂ ↦ v ^ m) 0 := hid.fun_pow m
  have heq : (fun v : ℂ ↦ v ^ m * Q v) = (fun v : ℂ ↦ v ^ m) * Q := rfl
  have hsub : (fun v : ℂ ↦ v - (0 : ℂ)) = (fun v : ℂ ↦ v) := funext fun v ↦ sub_zero v
  have hpow_ts : TauCeti.taylorSeries (fun v : ℂ ↦ v ^ m) 0 =
      (TauCeti.taylorSeries (fun v : ℂ ↦ v - 0) 0) ^ m := by
    rw [hsub]
    exact TauCeti.taylorSeries_pow hid m
  rw [heq, TauCeti.taylorSeries_mul hpow hQ, hpow_ts, TauCeti.taylorSeries_sub_const,
    PowerSeries.coeff_X_pow_mul']
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private lemma hasFPowerSeriesOnBall_ball {F : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R : ℝ} (hR : 0 < R) (hF : AnalyticOnNhd ℂ F (Metric.ball 0 R))
    (hp : HasFPowerSeriesAt F p 0) :
    HasFPowerSeriesOnBall F p 0 (ENNReal.ofReal R) := by
  have hcauchy : ∀ {r : ℝ≥0}, 0 < r → (r : ℝ) < R → HasFPowerSeriesOnBall F p 0 r :=
    fun hr hrR ↦ by
      have hc :=
        (hF.differentiableOn.mono (Metric.closedBall_subset_ball hrR)).hasFPowerSeriesOnBall hr
      rwa [← hp.eq_formalMultilinearSeries hc.hasFPowerSeriesAt] at hc
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_, ENNReal.ofReal_pos.mpr hR, fun {v} hv ↦ ?_⟩
  · by_cases hr0 : r = 0
    · simp [hr0]
    · rw [← ENNReal.ofReal_coe_nnreal] at hr
      exact (hcauchy (pos_iff_ne_zero.mpr hr0) ((ENNReal.ofReal_lt_ofReal_iff hR).mp hr)).r_le
  · rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hv
    obtain ⟨r, hvr, hrR⟩ := exists_between ((ENNReal.ofReal_lt_ofReal_iff hR).mp hv)
    let rnn : ℝ≥0 := ⟨r, (norm_nonneg v).trans hvr.le⟩
    refine (hcauchy (r := rnn) (by exact_mod_cast (norm_nonneg v).trans_lt hvr) hrR).hasSum ?_
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
    exact NNReal.coe_lt_coe.mp hvr

private lemma exists_koenigs_matching_ball {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    ∃ (r₀ : ℝ) (ψ : ℂ → ℂ),
      0 < r₀ ∧ AnalyticOnNhd ℂ ψ (Metric.ball (0 : ℂ) r₀) ∧
      InjOn ψ (Metric.ball (0 : ℂ) r₀) ∧ ψ 0 = (tetFixedPt α : ℂ) ∧
      (∀ u ∈ Metric.ball (0 : ℂ) r₀, phiExp α (ψ u) = ψ ((tetMultiplier α : ℂ) * u)) ∧
      HasFPowerSeriesOnBall (fun v ↦ (tetFixedPt α : ℂ) - ψ (-v))
        (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (tetInvSeriesCoeff α n : ℂ))
        0 (ENNReal.ofReal r₀) ∧
      (∀ᶠ v in 𝓝 (0 : ℂ), (tetFixedPt α : ℂ) - ψ (-v) =
        -((tetFixedPt α / tetMultiplier α : ℝ) : ℂ) *
          Complex.log (1 - ((tetFixedPt α : ℂ) - ψ (-((tetMultiplier α : ℂ) * v))) /
            (tetFixedPt α : ℂ))) := by
  have hω1 : 1 < tetFixedPt α := one_lt_tetFixedPt hα1 hαη
  have hω_pos : 0 < tetFixedPt α := by linarith
  have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
  have hlam_lt : tetMultiplier α < 1 := tetMultiplier_lt_one hα1 hαη
  have hd_eq : deriv (phiExp α) (tetFixedPt α : ℂ) = (tetMultiplier α : ℂ) :=
    deriv_phiExp_fixedPt hα1 hαη
  have hd_norm : ‖deriv (phiExp α) (tetFixedPt α : ℂ)‖ = tetMultiplier α := by
    rw [hd_eq, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
  have h0 : 0 < ‖deriv (phiExp α) (tetFixedPt α : ℂ)‖ := by linarith
  have h1 : ‖deriv (phiExp α) (tetFixedPt α : ℂ)‖ < 1 := by linarith
  obtain ⟨r₀, ψ, hr₀, hψ_an, hψ_inj, hψ0, hψ_deriv, hψ_conj, -, -⟩ :=
    Dynamics.exists_koenigs_inverse_ball (analyticOnNhd_phiExp α _ (Set.mem_univ _))
      (isFixedPt_phiExp hα1 hαη) h0 h1
  rw [hd_eq] at hψ_conj
  let g : ℂ → ℂ := fun v ↦ (tetFixedPt α : ℂ) - ψ (-v)
  have hg_an : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) r₀) := by
    intro v hv
    have hnv : -v ∈ Metric.ball (0 : ℂ) r₀ := by
      simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hv
    exact analyticAt_const.sub ((hψ_an (-v) hnv).comp analyticAt_id.neg)
  have hg_an0 : AnalyticAt ℂ g 0 := hg_an 0 (Metric.mem_ball_self hr₀)
  have hg0 : g 0 = 0 := by simp [g, hψ0]
  have hg_deriv : deriv g 0 = 1 := by
    have hψ_at : HasDerivAt ψ 1 (-0) := by
      simpa using hψ_deriv ▸ (hψ_an 0 (Metric.mem_ball_self hr₀)).differentiableAt.hasDerivAt
    have hneg : HasDerivAt (fun v : ℂ ↦ -v) (-1) 0 := (hasDerivAt_id (0 : ℂ)).neg
    have hcomp : HasDerivAt (fun v : ℂ ↦ ψ (-v)) (-1) 0 := by
      have hc := hψ_at.comp (0 : ℂ) hneg
      simpa only [Function.comp_def, one_mul] using hc
    have hg_at : HasDerivAt g (0 - (-1)) 0 := (hasDerivAt_const 0 (tetFixedPt α : ℂ)).sub hcomp
    simpa using hg_at.deriv
  have hg_log_ev : ∀ᶠ v in 𝓝 (0 : ℂ),
      g v = -((tetFixedPt α / tetMultiplier α : ℝ) : ℂ) *
        Complex.log (1 - g ((tetMultiplier α : ℂ) * v) / (tetFixedPt α : ℂ)) := by
    have hcont0 : ContinuousAt g 0 := hg_an0.continuousAt
    have hmul_cont : ContinuousAt (fun v : ℂ ↦ g ((tetMultiplier α : ℂ) * v)) 0 :=
      (hg_an0.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)).continuousAt
    have harg1 : ∀ᶠ v in 𝓝 (0 : ℂ),
        ‖-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * g v‖ < Real.pi := by
      have ht : Tendsto (fun v : ℂ ↦ ‖-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * g v‖)
          (𝓝 0) (𝓝 0) := by
        have h' : Tendsto (fun v : ℂ ↦ ‖-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ)‖ * ‖g v‖)
            (𝓝 0) (𝓝 0) := by
          simpa [hg0] using (tendsto_const_nhds.mul hcont0.norm.tendsto)
        simpa only [norm_mul] using h'
      exact ht.eventually (gt_mem_nhds Real.pi_pos)
    have harg2 : ∀ᶠ v in 𝓝 (0 : ℂ),
        ‖g ((tetMultiplier α : ℂ) * v) / (tetFixedPt α : ℂ)‖ < 1 := by
      have ht : Tendsto (fun v : ℂ ↦ ‖g ((tetMultiplier α : ℂ) * v) / (tetFixedPt α : ℂ)‖)
          (𝓝 0) (𝓝 0) := by
        simpa [hg0] using ((hmul_cont.div_const (tetFixedPt α : ℂ)).norm).tendsto
      exact ht.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [Metric.ball_mem_nhds 0 hr₀, harg1, harg2] with v hv hpi _
    have hnv : -v ∈ Metric.ball (0 : ℂ) r₀ := by
      simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hv
    have hconj_v := hψ_conj (-v) hnv
    have hψ_sub : ψ (-v) = (tetFixedPt α : ℂ) - g v := by simp [g]
    have hψ_sub_mul : ψ ((tetMultiplier α : ℂ) * -v) =
        (tetFixedPt α : ℂ) - g ((tetMultiplier α : ℂ) * v) := by
      simp [g, mul_neg]
    have hlogα : (Real.log α : ℂ) = ((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) := by
      apply Complex.ofReal_inj.mpr
      have hml := tetFixedPt_mul_log_eq_tetMultiplier hα1 hαη
      field_simp [hω_pos.ne']
      linarith
    have hexp_lam : Complex.exp (tetMultiplier α : ℂ) = (tetFixedPt α : ℂ) := by
      rw [tetMultiplier_def, ← Complex.ofReal_exp, Real.exp_log hω_pos]
    have hφ_eq : Complex.exp (((tetFixedPt α : ℂ) - g v) * (Real.log α : ℂ)) =
        (tetFixedPt α : ℂ) - g ((tetMultiplier α : ℂ) * v) := by
      rw [← hψ_sub, ← hψ_sub_mul]
      exact hconj_v
    have hsplit : ((tetFixedPt α : ℂ) - g v) * (Real.log α : ℂ) =
        (tetMultiplier α : ℂ) + (-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * g v) := by
      rw [sub_mul, ← Complex.ofReal_mul, tetFixedPt_mul_log_eq_tetMultiplier hα1 hαη, hlogα]
      ring
    rw [hsplit, Complex.exp_add, hexp_lam] at hφ_eq
    have hexp_eq : Complex.exp (-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * g v) =
        1 - g ((tetMultiplier α : ℂ) * v) / (tetFixedPt α : ℂ) := by
      have hωc : (tetFixedPt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
      apply mul_left_cancel₀ hωc
      calc
        (tetFixedPt α : ℂ) * Complex.exp (-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * g v) =
            (tetFixedPt α : ℂ) - g ((tetMultiplier α : ℂ) * v) := hφ_eq
        _ = (tetFixedPt α : ℂ) * (1 - g ((tetMultiplier α : ℂ) * v) / (tetFixedPt α : ℂ)) := by
            rw [mul_sub, mul_one, mul_div_cancel₀ _ hωc]
    have him_le : |(-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * g v).im| < Real.pi :=
      (Complex.abs_im_le_norm _).trans_lt hpi
    have hlog_eq := congrArg Complex.log hexp_eq
    rw [Complex.log_exp (abs_lt.mp him_le).1 (abs_lt.mp him_le).2.le] at hlog_eq
    calc
      g v = -(((tetFixedPt α / tetMultiplier α : ℝ) : ℂ) *
            (-((tetMultiplier α / tetFixedPt α : ℝ) : ℂ) * g v)) := by
          push_cast
          field_simp [Complex.ofReal_ne_zero.mpr hω_pos.ne',
            Complex.ofReal_ne_zero.mpr hlam_pos.ne']
      _ = -((tetFixedPt α / tetMultiplier α : ℝ) : ℂ) *
            Complex.log (1 - g ((tetMultiplier α : ℂ) * v) / (tetFixedPt α : ℂ)) := by
          rw [← hlog_eq]
          ring
  have hcoeff : ∀ n : ℕ,
      PowerSeries.coeff n (TauCeti.taylorSeries g 0) = (tetInvSeriesCoeff α n : ℂ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | m
      · simp [hg0]
      · have h1 : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ
            (fun k ↦ PowerSeries.coeff k (TauCeti.taylorSeries g 0))) 0 := by
          obtain ⟨p, hp⟩ := hg_an0
          have hp_eq : p = FormalMultilinearSeries.ofScalars ℂ
              (fun k ↦ PowerSeries.coeff k (TauCeti.taylorSeries g 0)) := by
            ext k
            change p.coeff k = (FormalMultilinearSeries.ofScalars ℂ
              (fun k ↦ PowerSeries.coeff k (TauCeti.taylorSeries g 0))).coeff k
            rw [← hp.coeff_taylorSeries k, FormalMultilinearSeries.coeff_ofScalars]
          rwa [← hp_eq]
        have hd1 : deriv g 0 = PowerSeries.coeff 1 (TauCeti.taylorSeries g 0) := by
          simp
        rw [← hd1, hg_deriv, tetInvSeriesCoeff_one]
        simp
      · let h : ℂ → ℂ := fun v ↦ g ((tetMultiplier α : ℂ) * v) / (tetFixedPt α : ℂ)
        have hh_an : AnalyticAt ℂ h 0 :=
          (hg_an0.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)).div
            analyticAt_const (Complex.ofReal_ne_zero.mpr hω_pos.ne')
        have hh0 : h 0 = 0 := by simp [h, hg0]
        let Q : ℂ → ℂ := fun w ↦ ∑' k : ℕ, w ^ k / ((k + (m + 3) : ℕ) : ℂ)
        have hQ_rad : (1 : ℝ≥0∞) ≤
            (FormalMultilinearSeries.ofScalars ℂ
              fun k ↦ (((k + (m + 3) : ℕ) : ℂ)⁻¹)).radius := by
          refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun k ↦ ?_
          simp only [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one,
            norm_inv, Complex.norm_natCast]
          exact inv_le_one_of_one_le₀ (by norm_cast; omega)
        have hQ_ps : HasFPowerSeriesOnBall Q
            (FormalMultilinearSeries.ofScalars ℂ fun k ↦ (((k + (m + 3) : ℕ) : ℂ)⁻¹)) 0 1 := by
          have hs := (FormalMultilinearSeries.ofScalars ℂ
            fun k ↦ (((k + (m + 3) : ℕ) : ℂ)⁻¹)).hasFPowerSeriesOnBall
            (zero_lt_one.trans_le hQ_rad)
          refine (hs.mono zero_lt_one hQ_rad).congr fun w ↦ ?_
          simp [Q, FormalMultilinearSeries.sum, div_eq_mul_inv]
        have hQ_an0 : AnalyticAt ℂ Q 0 := hQ_ps.analyticOnNhd 0 (Metric.mem_eball_self zero_lt_one)
        let tail : ℂ → ℂ := fun v ↦ (h v) ^ (m + 3) * Q (h v)
        have htail_eq : tail =ᶠ[𝓝 (0 : ℂ)]
            fun v ↦ v ^ (m + 3) * ((dslope h 0 v) ^ (m + 3) * Q (h v)) := by
          filter_upwards with v
          have hd : v * dslope h 0 v = h v := by
            simpa [hh0] using sub_smul_dslope h 0 v
          dsimp only [tail]
          conv_lhs => arg 1; rw [← hd]
          rw [mul_pow]
          ring
        have htail_an : AnalyticAt ℂ (fun v ↦ (dslope h 0 v) ^ (m + 3) * Q (h v)) 0 :=
          ((hh_an.dslope 0).pow (m + 3)).mul (hQ_an0.comp_of_eq hh_an hh0)
        have htail_coeff : PowerSeries.coeff (m + 2) (TauCeti.taylorSeries tail 0) = 0 := by
          rw [TauCeti.taylorSeries_congr htail_eq]
          exact taylorSeries_coeff_eq_zero_of_mul_pow htail_an (by omega)
        have hh_lt1 : ∀ᶠ v in 𝓝 (0 : ℂ), ‖h v‖ < 1 := by
          have ht : Tendsto (fun v ↦ ‖h v‖) (𝓝 0) (𝓝 0) := by
            simpa [hh0] using hh_an.continuousAt.norm.tendsto
          exact ht.eventually (gt_mem_nhds zero_lt_one)
        have hg_split : g =ᶠ[𝓝 (0 : ℂ)] fun v ↦
            ((tetFixedPt α / tetMultiplier α : ℝ) : ℂ) *
              ((∑ k ∈ Finset.range (m + 2), (h v) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) + tail v) := by
          filter_upwards [hg_log_ev, hh_lt1] with v hv hv1
          rw [hv, neg_mul, ← mul_neg]
          congr 1
          have hlog := Complex.hasSum_taylorSeries_neg_log' hv1
          rw [← hlog.tsum_eq]
          have hsum_split := hlog.summable.sum_add_tsum_nat_add (m + 2)
          push_cast at hsum_split
          rw [← hsum_split]
          have hfin_eq :
              ∑ i ∈ Finset.range (m + 2), h v ^ (i + 1) / ((i : ℂ) + 1) =
                ∑ k ∈ Finset.range (m + 2), h v ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            push_cast
            ring
          have htail_sum :
              (∑' k : ℕ, h v ^ (k + (m + 2) + 1) / ((k : ℂ) + ((m : ℂ) + 2) + 1)) = tail v := by
            have hpow_eq : ∀ k : ℕ,
                h v ^ (k + (m + 2) + 1) / ((k : ℂ) + ((m : ℂ) + 2) + 1) =
                  h v ^ (m + 3) * (h v ^ k / ((k + (m + 3) : ℕ) : ℂ)) := by
              intro k
              rw [show k + (m + 2) + 1 = (m + 3) + k by omega, pow_add, mul_div_assoc]
              have hden : (k : ℂ) + ((m : ℂ) + 2) + 1 = ((k + (m + 3) : ℕ) : ℂ) := by
                push_cast
                ring
              rw [hden]
            simp_rw [hpow_eq, tsum_mul_left]
            rfl
          rw [hfin_eq, htail_sum]
        have htail_an0 : AnalyticAt ℂ tail 0 :=
          (hh_an.pow (m + 3)).mul (hQ_an0.comp_of_eq hh_an hh0)
        have hfin_an_aux : ∀ N : ℕ, AnalyticAt ℂ
            (fun v ↦ ∑ k ∈ Finset.range N, (h v) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) 0 := by
          intro N
          induction N with
          | zero => simpa using analyticAt_const
          | succ N ihN =>
            simp_rw [Finset.sum_range_succ]
            exact ihN.add ((hh_an.pow (N + 1)).div analyticAt_const (by norm_cast))
        have hfin_an0 := hfin_an_aux (m + 2)
        have hts_eq := TauCeti.taylorSeries_congr hg_split
        have hfin_ts : TauCeti.taylorSeries
            (fun v ↦ ∑ k ∈ Finset.range (m + 2), (h v) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) 0 =
            ∑ k ∈ Finset.range (m + 2),
              PowerSeries.C (((k + 1 : ℕ) : ℂ)⁻¹) * (TauCeti.taylorSeries h 0) ^ (k + 1) := by
          clear hts_eq hg_split hh_lt1 hfin_an0
          induction (m + 2) with
          | zero => simp
          | succ N ihN =>
            simp_rw [Finset.sum_range_succ]
            have hN2 : AnalyticAt ℂ (fun v ↦ (h v) ^ (N + 1) / ((N + 1 : ℕ) : ℂ)) 0 :=
              (hh_an.pow (N + 1)).div analyticAt_const (by norm_cast)
            change TauCeti.taylorSeries ((fun v ↦ ∑ k ∈ Finset.range N,
              (h v) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) + _) 0 = _
            rw [TauCeti.taylorSeries_add (hfin_an_aux N) hN2, ihN]
            have hmul : (fun v ↦ (h v) ^ (N + 1) / ((N + 1 : ℕ) : ℂ)) =
                (fun _ : ℂ ↦ (((N + 1 : ℕ) : ℂ)⁻¹)) * (h ^ (N + 1)) := by
              ext v; simp [div_eq_mul_inv, mul_comm]
            rw [hmul, TauCeti.taylorSeries_mul analyticAt_const (hh_an.pow (N + 1)),
              TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hh_an (N + 1)]
        have hts_mul : TauCeti.taylorSeries (fun v ↦ ((tetFixedPt α / tetMultiplier α : ℝ) : ℂ) *
              ((∑ k ∈ Finset.range (m + 2), (h v) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) + tail v)) 0 =
            PowerSeries.C ((tetFixedPt α / tetMultiplier α : ℝ) : ℂ) *
              ((∑ k ∈ Finset.range (m + 2), PowerSeries.C (((k + 1 : ℕ) : ℂ)⁻¹) *
                (TauCeti.taylorSeries h 0) ^ (k + 1)) + TauCeti.taylorSeries tail 0) := by
          change TauCeti.taylorSeries ((fun _ : ℂ ↦ _) * (_ + tail)) 0 = _
          rw [TauCeti.taylorSeries_mul analyticAt_const (hfin_an0.add htail_an0),
            TauCeti.taylorSeries_const, TauCeti.taylorSeries_add hfin_an0 htail_an0, hfin_ts]
        have hcoeff_m2 := congrArg (PowerSeries.coeff (m + 2)) (hts_eq.trans hts_mul)
        rw [PowerSeries.coeff_C_mul, map_add, htail_coeff, add_zero, map_sum] at hcoeff_m2
        have h_coeff_h : ∀ r : ℕ, PowerSeries.coeff r (TauCeti.taylorSeries h 0) =
            ((tetMultiplier α : ℂ) ^ r / (tetFixedPt α : ℂ)) *
              PowerSeries.coeff r (TauCeti.taylorSeries g 0) := by
          intro r
          have hdiv : h = (fun _ : ℂ ↦ (tetFixedPt α : ℂ)⁻¹) *
              (fun v ↦ g ((tetMultiplier α : ℂ) * v)) := by
            ext v; simp [h, div_eq_mul_inv, mul_comm]
          have hca : AnalyticAt ℂ (fun v ↦ g ((tetMultiplier α : ℂ) * v)) 0 :=
            hg_an0.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)
          rw [hdiv, TauCeti.taylorSeries_mul analyticAt_const hca, TauCeti.taylorSeries_const,
            PowerSeries.coeff_C_mul, coeff_taylorSeries_comp_mul hg_an0]
          ring
        have hk0_term : PowerSeries.coeff (m + 2)
            (PowerSeries.C (((0 + 1 : ℕ) : ℂ)⁻¹) * (TauCeti.taylorSeries h 0) ^ (0 + 1)) =
            ((tetMultiplier α : ℂ) ^ (m + 2) / (tetFixedPt α : ℂ)) *
              PowerSeries.coeff (m + 2) (TauCeti.taylorSeries g 0) := by
          simp [h_coeff_h (m + 2)]
        have hk_ge_term : ∀ k ∈ Finset.Ico 1 (m + 2),
            PowerSeries.coeff (m + 2)
              (PowerSeries.C (((k + 1 : ℕ) : ℂ)⁻¹) * (TauCeti.taylorSeries h 0) ^ (k + 1)) =
              (((k + 1 : ℕ) : ℂ)⁻¹) * ((tetMultiplier α : ℂ) ^ (m + 2) /
                (tetFixedPt α : ℂ) ^ (k + 1)) *
                ((PowerSeries.coeff (m + 2)
                  (PowerSeries.mk (tetInvSeriesCoeff α) ^ (k + 1)) : ℝ) : ℂ) := by
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          rw [PowerSeries.coeff_C_mul]
          have hmk : (fun r ↦ PowerSeries.coeff r (TauCeti.taylorSeries h 0)) =
              fun r ↦ (tetMultiplier α : ℂ) ^ r *
                ((tetFixedPt α : ℂ)⁻¹ * PowerSeries.coeff r (TauCeti.taylorSeries g 0)) := by
            ext r; rw [h_coeff_h r]; ring
          rw [show PowerSeries.coeff (m + 2) ((TauCeti.taylorSeries h 0) ^ (k + 1)) =
              seriesPowCoeff (fun r ↦ PowerSeries.coeff r (TauCeti.taylorSeries h 0))
                (k + 1) (m + 2) by
            rw [seriesPowCoeff_eq_coeff_pow]; congr 2; ext r; simp]
          rw [hmk, seriesPowCoeff_scale, seriesPowCoeff_const_mul]
          have hcongr : seriesPowCoeff (fun r ↦ PowerSeries.coeff r (TauCeti.taylorSeries g 0))
              (k + 1) (m + 2) =
              seriesPowCoeff (fun r ↦ (tetInvSeriesCoeff α r : ℂ)) (k + 1) (m + 2) :=
            seriesPowCoeff_congr_lt (by simp [hg0]) (by simp [tetInvSeriesCoeff_zero])
              (by omega) fun r hr ↦ ih r hr
          have hmap : (fun r ↦ (tetInvSeriesCoeff α r : ℂ)) =
              fun r ↦ Complex.ofRealHom (tetInvSeriesCoeff α r) := rfl
          rw [hcongr, hmap, seriesPowCoeff_map, seriesPowCoeff_eq_coeff_pow (tetInvSeriesCoeff α)]
          ring_nf; rfl
        have hrange_split : ∑ k ∈ Finset.range (m + 2),
              PowerSeries.coeff (m + 2)
                (PowerSeries.C (((k + 1 : ℕ) : ℂ)⁻¹) * (TauCeti.taylorSeries h 0) ^ (k + 1)) =
            PowerSeries.coeff (m + 2)
              (PowerSeries.C (((0 + 1 : ℕ) : ℂ)⁻¹) * (TauCeti.taylorSeries h 0) ^ (0 + 1)) +
            ∑ k ∈ Finset.Ico 1 (m + 2), PowerSeries.coeff (m + 2)
              (PowerSeries.C (((k + 1 : ℕ) : ℂ)⁻¹) * (TauCeti.taylorSeries h 0) ^ (k + 1)) := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
        rw [hrange_split, hk0_term, Finset.sum_congr rfl hk_ge_term] at hcoeff_m2
        have hrec_c := congrArg (Complex.ofReal : ℝ → ℂ)
          (tetInvSeriesCoeff_rec hα1 hαη (by omega : 2 ≤ m + 2))
        push_cast at hrec_c
        have hωc : (tetFixedPt α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
        have hlamc : (tetMultiplier α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
        have hreindex :
            ∑ k ∈ Finset.Ico 1 (m + 2), (((k + 1 : ℕ) : ℂ)⁻¹) *
                ((tetMultiplier α : ℂ) ^ (m + 2) / (tetFixedPt α : ℂ) ^ (k + 1)) *
                ((PowerSeries.coeff (m + 2)
                  (PowerSeries.mk (tetInvSeriesCoeff α) ^ (k + 1)) : ℝ) : ℂ) =
              ((tetFixedPt α : ℂ)⁻¹) * ∑ j ∈ Finset.Icc 2 (m + 2),
                ((tetMultiplier α : ℂ) ^ (m + 2) / ((j : ℂ) * (tetFixedPt α : ℂ) ^ (j - 1))) *
                ((PowerSeries.coeff (m + 2)
                  (PowerSeries.mk (tetInvSeriesCoeff α) ^ j) : ℝ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun k _ ↦ k + 1)
            (fun k hk ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Ico] at hk; omega,
              by rw [Finset.mem_Ico] at hk; omega⟩)
            (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - 1, Finset.mem_Ico.mpr ⟨by rw [Finset.mem_Icc] at hj; omega,
              by rw [Finset.mem_Icc] at hj; omega⟩, by rw [Finset.mem_Icc] at hj; omega⟩)
            (fun k _ ↦ by simp only [Nat.add_sub_cancel]; rw [pow_succ]; field_simp [hωc]; ring)
        rw [hreindex] at hcoeff_m2
        have hlin : (1 - (tetMultiplier α : ℂ) ^ (m + 1)) *
            PowerSeries.coeff (m + 2) (TauCeti.taylorSeries g 0) =
            (tetMultiplier α : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 2 (m + 2),
              ((tetMultiplier α : ℂ) ^ (m + 2) / ((j : ℂ) * (tetFixedPt α : ℂ) ^ (j - 1))) *
              ((PowerSeries.coeff (m + 2)
                (PowerSeries.mk (tetInvSeriesCoeff α) ^ j) : ℝ) : ℂ) := by
          have h1' := hcoeff_m2
          rw [mul_add] at h1'
          have hfirst : ((tetFixedPt α / tetMultiplier α : ℝ) : ℂ) *
              ((tetMultiplier α : ℂ) ^ (m + 2) / (tetFixedPt α : ℂ) *
                PowerSeries.coeff (m + 2) (TauCeti.taylorSeries g 0)) =
              (tetMultiplier α : ℂ) ^ (m + 1) *
                PowerSeries.coeff (m + 2) (TauCeti.taylorSeries g 0) := by
            push_cast; rw [pow_succ]; field_simp [hωc, hlamc]
          have hsecond : ((tetFixedPt α / tetMultiplier α : ℝ) : ℂ) * ((tetFixedPt α : ℂ)⁻¹ *
              ∑ j ∈ Finset.Icc 2 (m + 2),
                ((tetMultiplier α : ℂ) ^ (m + 2) / ((j : ℂ) * (tetFixedPt α : ℂ) ^ (j - 1))) *
                ((PowerSeries.coeff (m + 2)
                  (PowerSeries.mk (tetInvSeriesCoeff α) ^ j) : ℝ) : ℂ)) =
              (tetMultiplier α : ℂ)⁻¹ * ∑ j ∈ Finset.Icc 2 (m + 2),
                ((tetMultiplier α : ℂ) ^ (m + 2) / ((j : ℂ) * (tetFixedPt α : ℂ) ^ (j - 1))) *
                ((PowerSeries.coeff (m + 2)
                  (PowerSeries.mk (tetInvSeriesCoeff α) ^ j) : ℝ) : ℂ) := by
            push_cast; field_simp [hωc, hlamc]
          rw [hfirst, hsecond] at h1'
          linear_combination h1'
        have hdenom_c : 1 - (tetMultiplier α : ℂ) ^ (m + 1) ≠ 0 := by
          have hpow : tetMultiplier α ^ (m + 1) < 1 :=
            pow_lt_one₀ hlam_pos.le hlam_lt (Nat.succ_ne_zero m)
          exact_mod_cast show (1 - tetMultiplier α ^ (m + 1) : ℝ) ≠ 0 by linarith
        exact mul_left_cancel₀ hdenom_c (hlin.trans hrec_c.symm)
  have hg_fps_at : HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (tetInvSeriesCoeff α n : ℂ)) 0 := by
    obtain ⟨p, hp⟩ := hg_an0
    have hp_eq : p =
        FormalMultilinearSeries.ofScalars ℂ fun n ↦ (tetInvSeriesCoeff α n : ℂ) := by
      ext n
      change p.coeff n =
        (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (tetInvSeriesCoeff α n : ℂ))).coeff n
      rw [← hp.coeff_taylorSeries n, hcoeff n, FormalMultilinearSeries.coeff_ofScalars]
    rwa [← hp_eq]
  exact ⟨r₀, ψ, hr₀, hψ_an, hψ_inj, hψ0, hψ_conj,
    hasFPowerSeriesOnBall_ball hr₀ hg_an hg_fps_at, hg_log_ev⟩

/-! ### 3. Analytic radius bootstrap and unique initial coordinate `tetInitCoord` -/

/-- The formal multilinear series associated with `tetInvSeriesCoeff α`. -/
noncomputable def tetInvSeries (α : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun n ↦ (tetInvSeriesCoeff α n : ℂ)

/-- Definitional unfolding of `tetInvSeries`. -/
theorem tetInvSeries_def (α : ℝ) :
    tetInvSeries α = FormalMultilinearSeries.ofScalars ℂ fun n ↦ (tetInvSeriesCoeff α n : ℂ) :=
  by rfl

/-- Complex Koenigs inverse series sum $S_\alpha(v) = \sum_{n=0}^\infty a_n v^n$. -/
noncomputable def tetInvSum (α : ℝ) (v : ℂ) : ℂ :=
  ∑' n : ℕ, (tetInvSeriesCoeff α n : ℂ) * v ^ n

/-- Definitional unfolding of `tetInvSum`. -/
theorem tetInvSum_def (α : ℝ) (v : ℂ) :
    tetInvSum α v = ∑' n : ℕ, (tetInvSeriesCoeff α n : ℂ) * v ^ n := by rfl

/-- Real Koenigs inverse series sum $\sum_{n=0}^\infty a_n r^n$. -/
noncomputable def tetInvRealSum (α : ℝ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, tetInvSeriesCoeff α n * r ^ n

/-- Definitional unfolding of `tetInvRealSum`. -/
theorem tetInvRealSum_def (α : ℝ) (r : ℝ) :
    tetInvRealSum α r = ∑' n : ℕ, tetInvSeriesCoeff α n * r ^ n := by rfl

/-- The Koenigs inverse series has strictly positive radius of convergence. -/
theorem tetInvRadius_pos {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    0 < (tetInvSeries α).radius := by
  obtain ⟨r₀, _, hr₀, _, _, _, _, hfps, _⟩ := exists_koenigs_matching_ball hα1 hαη
  exact (ENNReal.ofReal_pos.mpr hr₀).trans_le hfps.r_le

/-- `tetInvSum α` has power series `tetInvSeries α` on its convergence disk. -/
theorem hasFPowerSeriesOnBall_tetInvSum {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    HasFPowerSeriesOnBall (tetInvSum α) (tetInvSeries α) 0 (tetInvSeries α).radius := by
  refine ((tetInvSeries α).hasFPowerSeriesOnBall (tetInvRadius_pos hα1 hαη)).congr fun v ↦ ?_
  simp [tetInvSum_def, tetInvSeries_def, FormalMultilinearSeries.sum, mul_comm]

/-- Complex summability of the Koenigs inverse series on its convergence disk. -/
theorem summable_tetInvSum {α : ℝ} {v : ℂ} (hv : v ∈ Metric.eball 0 (tetInvSeries α).radius) :
    Summable fun n : ℕ ↦ (tetInvSeriesCoeff α n : ℂ) * v ^ n := by
  simpa [tetInvSeries_def, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using
    (tetInvSeries α).summable hv

/-- Real summability of the Koenigs inverse series inside its convergence radius. -/
theorem summable_tetInvReal_of_lt {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {x : ℝ} (hx : ENNReal.ofReal |x| < (tetInvSeries α).radius) :
    Summable fun n : ℕ ↦ tetInvSeriesCoeff α n * x ^ n := by
  obtain ⟨r, hxr, hr_rad⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx
  have hr_pos : 0 < (r : ℝ) := by
    have h0 : (0 : ℝ≥0∞) < r := lt_of_le_of_lt (zero_le (α := ℝ≥0∞)) hxr
    exact_mod_cast h0
  have hxr_lt : |x| < r := by
    rw [← ENNReal.ofReal_coe_nnreal] at hxr
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hxr
  have hr_mem : (r : ℂ) ∈ Metric.eball (0 : ℂ) (tetInvSeries α).radius := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (NNReal.coe_nonneg r), ENNReal.ofReal_coe_nnreal]
    exact hr_rad
  have hsum_c := summable_tetInvSum hr_mem
  have hsum_r : Summable fun n : ℕ ↦ tetInvSeriesCoeff α n * (r : ℝ) ^ n := by
    simpa [← Complex.ofReal_pow] using Complex.reCLM.summable hsum_c
  refine hsum_r.of_norm_bounded fun n ↦ ?_
  have han : 0 ≤ tetInvSeriesCoeff α n := tetInvSeriesCoeff_nonneg hα1 hαη n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg han, abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hxr_lt.le n) han

/-- Evaluation of `tetInvSum α` on real arguments inside the convergence radius. -/
theorem tetInvSum_ofReal {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {x : ℝ} (hx : ENNReal.ofReal |x| < (tetInvSeries α).radius) :
    tetInvSum α (x : ℂ) = (tetInvRealSum α x : ℂ) := by
  have hs := summable_tetInvReal_of_lt hα1 hαη hx
  have h := (Complex.ofRealCLM.hasSum hs.hasSum).tsum_eq
  simpa [tetInvSum_def, tetInvRealSum_def] using h

/-- Norm comparison between `tetInvSum α v` and `tetInvRealSum α r` for `‖v‖ ≤ r`. -/
theorem norm_tetInvSum_le_tetInvRealSum {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {v : ℂ} {r : ℝ} (hv : ‖v‖ ≤ r) (hr : ENNReal.ofReal r < (tetInvSeries α).radius) :
    ‖tetInvSum α v‖ ≤ tetInvRealSum α r := by
  have hr0 : 0 ≤ r := (norm_nonneg v).trans hv
  have hr_abs : ENNReal.ofReal |r| < (tetInvSeries α).radius := by rwa [abs_of_nonneg hr0]
  have hsum_r := summable_tetInvReal_of_lt hα1 hαη hr_abs
  have hbound : ∀ n : ℕ,
      ‖(tetInvSeriesCoeff α n : ℂ) * v ^ n‖ ≤ tetInvSeriesCoeff α n * r ^ n := by
    intro n
    rw [norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (tetInvSeriesCoeff_nonneg hα1 hαη n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv n)
      (tetInvSeriesCoeff_nonneg hα1 hαη n)
  have hsum_n : Summable fun n : ℕ ↦ ‖(tetInvSeriesCoeff α n : ℂ) * v ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum_r
  exact (norm_tsum_le_tsum_norm hsum_n).trans (hsum_n.tsum_le_tsum hbound hsum_r)

private lemma continuousAt_tetInvRealSum {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {x : ℝ} (hx : ENNReal.ofReal |x| < (tetInvSeries α).radius) :
    ContinuousAt (tetInvRealSum α) x := by
  have han := (hasFPowerSeriesOnBall_tetInvSum hα1 hαη).analyticOnNhd
  have hx_mem : (x : ℂ) ∈ Metric.eball (0 : ℂ) (tetInvSeries α).radius := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  have hcont : ContinuousAt (fun y : ℝ ↦ (tetInvSum α (y : ℂ)).re) x :=
    (Complex.continuous_re.continuousAt.comp ((han (x : ℂ) hx_mem).continuousAt.comp
      Complex.continuous_ofReal.continuousAt))
  refine hcont.congr ?_
  have hev : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ Metric.eball (0 : ℂ) (tetInvSeries α).radius :=
    (Metric.isOpen_eball.preimage Complex.continuous_ofReal).mem_nhds hx_mem
  filter_upwards [hev] with y hy
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
    Real.norm_eq_abs] at hy
  rw [tetInvSum_ofReal hα1 hαη hy, Complex.ofReal_re]

/-- Strict monotonicity of `tetInvRealSum α` on `[0, R]` inside the convergence radius. -/
theorem strictMonoOn_tetInvRealSum {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {R : ℝ} (hR : ENNReal.ofReal R < (tetInvSeries α).radius) :
    StrictMonoOn (tetInvRealSum α) (Set.Icc 0 R) := by
  intro x hx y hy hxy
  have hy_abs : ENNReal.ofReal |y| < (tetInvSeries α).radius := by
    rw [abs_of_nonneg hy.1]
    exact (ENNReal.ofReal_le_ofReal hy.2).trans_lt hR
  have hx_abs : ENNReal.ofReal |x| < (tetInvSeries α).radius := by
    rw [abs_of_nonneg hx.1]
    exact (ENNReal.ofReal_le_ofReal hx.2).trans_lt hR
  have hsx := summable_tetInvReal_of_lt hα1 hαη hx_abs
  have hsy := summable_tetInvReal_of_lt hα1 hαη hy_abs
  refine hsx.tsum_lt_tsum (i := 1) (fun n ↦ ?_) ?_ hsy
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hxy.le n)
      (tetInvSeriesCoeff_nonneg hα1 hαη n)
  · simp [hxy]

/-- Eventual logarithmic functional equation for `tetInvSum α` near `0`. -/
theorem tetInvSum_log_ev {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    ∀ᶠ v in 𝓝 (0 : ℂ), tetInvSum α v =
      -((tetFixedPt α / tetMultiplier α : ℝ) : ℂ) *
        Complex.log (1 - tetInvSum α ((tetMultiplier α : ℂ) * v) / (tetFixedPt α : ℂ)) := by
  obtain ⟨r₀, ψ, hr₀, _, _, _, _, hfps, hlog⟩ := exists_koenigs_matching_ball hα1 hαη
  have hball_sub : Metric.ball (0 : ℂ) r₀ ⊆ Metric.eball (0 : ℂ) (tetInvSeries α).radius := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact ((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hv).trans_le hfps.r_le
  have hsum_eq : ∀ v ∈ Metric.ball (0 : ℂ) r₀,
      tetInvSum α v = (tetFixedPt α : ℂ) - ψ (-v) := by
    intro v hv
    have hv_e : v ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r₀) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      rw [Metric.mem_ball, dist_zero_right] at hv
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hv
    have hs1 := ((hasFPowerSeriesOnBall_tetInvSum hα1 hαη).hasSum (hball_sub hv))
    have hs2 := hfps.hasSum hv_e
    simp only [tetInvSeries_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      zero_add] at hs1 hs2
    exact hs1.unique hs2
  have hev1 : ∀ᶠ v in 𝓝 (0 : ℂ), tetInvSum α v = (tetFixedPt α : ℂ) - ψ (-v) := by
    filter_upwards [Metric.ball_mem_nhds 0 hr₀] with v hv
    exact hsum_eq v hv
  have hev2 : ∀ᶠ v in 𝓝 (0 : ℂ),
      tetInvSum α ((tetMultiplier α : ℂ) * v) =
        (tetFixedPt α : ℂ) - ψ (-((tetMultiplier α : ℂ) * v)) := by
    have hcont : ContinuousAt (fun v : ℂ ↦ (tetMultiplier α : ℂ) * v) 0 :=
      continuousAt_const.mul continuousAt_id
    have hball0 : Metric.ball (0 : ℂ) r₀ ∈ 𝓝 ((tetMultiplier α : ℂ) * 0) := by
      rw [mul_zero]
      exact Metric.ball_mem_nhds 0 hr₀
    have hmem : ∀ᶠ v in 𝓝 (0 : ℂ), (tetMultiplier α : ℂ) * v ∈ Metric.ball (0 : ℂ) r₀ :=
      hcont.tendsto.eventually hball0
    filter_upwards [hmem] with v hv
    exact hsum_eq _ hv
  filter_upwards [hev1, hev2, hlog] with v hv1 hv2 hlv
  rw [hv1, hv2, hlv]

/-- Local injectivity of `tetInvSum α` on a small open disk around `0`. -/
theorem exists_ball_injOn_tetInvSum {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ InjOn (tetInvSum α) (Metric.ball (0 : ℂ) r₀) := by
  obtain ⟨r₀, ψ, hr₀, _, hψ_inj, _, _, hfps, _⟩ := exists_koenigs_matching_ball hα1 hαη
  refine ⟨r₀, hr₀, fun v₁ hv₁ v₂ hv₂ heq ↦ ?_⟩
  have hsum_eq : ∀ v ∈ Metric.ball (0 : ℂ) r₀,
      tetInvSum α v = (tetFixedPt α : ℂ) - ψ (-v) := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hv_e : v ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r₀) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₀).mpr hv
    have hs1 := (hasFPowerSeriesOnBall_tetInvSum hα1 hαη).hasSum (hv_e.trans_le hfps.r_le)
    have hs2 := hfps.hasSum hv_e
    simp only [tetInvSeries_def, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      zero_add] at hs1 hs2
    exact hs1.unique hs2
  rw [hsum_eq v₁ hv₁, hsum_eq v₂ hv₂] at heq
  have hψ_eq : ψ (-v₁) = ψ (-v₂) := by linear_combination -heq
  have hnv₁ : -v₁ ∈ Metric.ball (0 : ℂ) r₀ := by
    simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hv₁
  have hnv₂ : -v₂ ∈ Metric.ball (0 : ℂ) r₀ := by
    simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hv₂
  exact neg_inj.mp (hψ_inj hnv₁ hnv₂ hψ_eq)

private lemma radius_ge_div_of_tetInvRealSum_lt {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {r : ℝ} (hr0 : 0 < r) (hr_rad : ENNReal.ofReal r < (tetInvSeries α).radius)
    (hr_lt : tetInvRealSum α r < tetFixedPt α) :
    ENNReal.ofReal (r / tetMultiplier α) ≤ (tetInvSeries α).radius := by
  have hω1 : 1 < tetFixedPt α := one_lt_tetFixedPt hα1 hαη
  have hω_pos : 0 < tetFixedPt α := by linarith
  have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
  let Φ : ℂ → ℂ := fun v ↦
    -((tetFixedPt α / tetMultiplier α : ℝ) : ℂ) *
      Complex.log (1 - tetInvSum α ((tetMultiplier α : ℂ) * v) / (tetFixedPt α : ℂ))
  have hanS := (hasFPowerSeriesOnBall_tetInvSum hα1 hαη).analyticOnNhd
  have hΦ_an : AnalyticOnNhd ℂ Φ (Metric.ball (0 : ℂ) (r / tetMultiplier α)) := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hmul_lt : ‖(tetMultiplier α : ℂ) * v‖ < r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
      calc tetMultiplier α * ‖v‖ < tetMultiplier α * (r / tetMultiplier α) :=
            mul_lt_mul_of_pos_left hv hlam_pos
        _ = r := mul_div_cancel₀ r hlam_pos.ne'
    have hmul_mem : (tetMultiplier α : ℂ) * v ∈ Metric.eball (0 : ℂ) (tetInvSeries α).radius := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff hr0).mpr hmul_lt |>.trans hr_rad
    have hS_an : AnalyticAt ℂ (fun w ↦ tetInvSum α ((tetMultiplier α : ℂ) * w)) v :=
      (hanS _ hmul_mem).comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
    have harg_an : AnalyticAt ℂ
        (fun w ↦ 1 - tetInvSum α ((tetMultiplier α : ℂ) * w) / (tetFixedPt α : ℂ)) v :=
      analyticAt_const.sub (hS_an.div analyticAt_const (Complex.ofReal_ne_zero.mpr hω_pos.ne'))
    have hnorm_S : ‖tetInvSum α ((tetMultiplier α : ℂ) * v)‖ ≤ tetInvRealSum α r :=
      norm_tetInvSum_le_tetInvRealSum hα1 hαη hmul_lt.le hr_rad
    have hnorm_div : ‖tetInvSum α ((tetMultiplier α : ℂ) * v) / (tetFixedPt α : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hω_pos.le, div_lt_one hω_pos]
      exact hnorm_S.trans_lt hr_lt
    have hslit : 1 - tetInvSum α ((tetMultiplier α : ℂ) * v) / (tetFixedPt α : ℂ) ∈
        Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      have hre := (Complex.re_le_norm
        (tetInvSum α ((tetMultiplier α : ℂ) * v) / (tetFixedPt α : ℂ))).trans_lt hnorm_div
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact analyticAt_const.mul (harg_an.clog hslit)
  have hΦ_eq : tetInvSum α =ᶠ[𝓝 (0 : ℂ)] Φ := tetInvSum_log_ev hα1 hαη
  have hΦ_fps : HasFPowerSeriesAt Φ (tetInvSeries α) 0 :=
    (hasFPowerSeriesOnBall_tetInvSum hα1 hαη).hasFPowerSeriesAt.congr hΦ_eq
  exact (hasFPowerSeriesOnBall_ball (div_pos hr0 hlam_pos) hΦ_an hΦ_fps).r_le

private lemma div_lt_radius_of_tetInvRealSum_lt {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold)
    {r : ℝ} (hr0 : 0 < r) (hr_rad : ENNReal.ofReal r < (tetInvSeries α).radius)
    (hr_lt : tetInvRealSum α r < tetFixedPt α) :
    ENNReal.ofReal (r / tetMultiplier α) < (tetInvSeries α).radius := by
  have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
  have hr_abs : ENNReal.ofReal |r| < (tetInvSeries α).radius := by rwa [abs_of_nonneg hr0.le]
  have hcont := continuousAt_tetInvRealSum hα1 hαη hr_abs
  have hev_lt : ∀ᶠ x in 𝓝 r, tetInvRealSum α x < tetFixedPt α :=
    hcont.eventually (gt_mem_nhds hr_lt)
  have hev_rad : ∀ᶠ x : ℝ in 𝓝 r, (x : ℂ) ∈ Metric.eball (0 : ℂ) (tetInvSeries α).radius := by
    have hr_mem : r ∈ Complex.ofReal ⁻¹' Metric.eball (0 : ℂ) (tetInvSeries α).radius := by
      rw [Set.mem_preimage, Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg hr0.le]
      exact hr_rad
    exact (Metric.isOpen_eball.preimage Complex.continuous_ofReal).mem_nhds hr_mem
  have hnhds : {x : ℝ | tetInvRealSum α x < tetFixedPt α ∧
      (x : ℂ) ∈ Metric.eball (0 : ℂ) (tetInvSeries α).radius} ∈ 𝓝 r :=
    hev_lt.and hev_rad
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let r' : ℝ := r + ε / 2
  have hr'_gt : r < r' := by dsimp [r']; linarith
  have hr'_pos : 0 < r' := hr0.trans hr'_gt
  have hr'_mem : r' ∈ Metric.ball r ε := by
    dsimp [r']
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
    linarith
  have hr'_spec := hball hr'_mem
  have hr'_rad : ENNReal.ofReal r' < (tetInvSeries α).radius := by
    have hmem := hr'_spec.2
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hr'_pos.le] at hmem
    exact hmem
  have hge := radius_ge_div_of_tetInvRealSum_lt hα1 hαη hr'_pos hr'_rad hr'_spec.1
  have hdiv_lt : r / tetMultiplier α < r' / tetMultiplier α :=
    div_lt_div_of_pos_right hr'_gt hlam_pos
  exact ((ENNReal.ofReal_lt_ofReal_iff (div_pos hr'_pos hlam_pos)).mpr hdiv_lt).trans_le hge

/-- Existence and uniqueness of the positive initial coordinate $v_1$ solving
$\sum_{n=0}^\infty a_n v_1^n = \omega_\alpha - 1$. -/
theorem existsUnique_tetInitCoord {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    ∃! v₁ : ℝ, 0 < v₁ ∧
      HasSum (fun n : ℕ ↦ tetInvSeriesCoeff α n * v₁ ^ n) (tetFixedPt α - 1) := by
  have hω1 : 1 < tetFixedPt α := one_lt_tetFixedPt hα1 hαη
  have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
  have hlam_lt : tetMultiplier α < 1 := tetMultiplier_lt_one hα1 hαη
  have hrad_pos : 0 < (tetInvSeries α).radius := tetInvRadius_pos hα1 hαη
  have hex_ge : ∃ r₁ : ℝ, 0 < r₁ ∧ ENNReal.ofReal r₁ < (tetInvSeries α).radius ∧
      tetFixedPt α ≤ tetInvRealSum α r₁ := by
    by_cases htop : (tetInvSeries α).radius = ⊤
    · refine ⟨tetFixedPt α, by linarith, ?_, ?_⟩
      · simp [htop]
      · have hω_rad : ENNReal.ofReal |tetFixedPt α| < (tetInvSeries α).radius := by simp [htop]
        have hsum := summable_tetInvReal_of_lt hα1 hαη hω_rad
        have hle : tetInvSeriesCoeff α 1 * tetFixedPt α ^ 1 +
            tetInvSeriesCoeff α 2 * tetFixedPt α ^ 2 ≤ tetInvRealSum α (tetFixedPt α) := by
          rw [tetInvRealSum_def]
          have hfin := hsum.sum_le_tsum ({1, 2} : Finset ℕ) (fun n _ ↦
            mul_nonneg (tetInvSeriesCoeff_nonneg hα1 hαη n) (pow_nonneg (by linarith) n))
          simpa using hfin
        have ha2 : 0 < tetInvSeriesCoeff α 2 * tetFixedPt α ^ 2 :=
          mul_pos (tetInvSeriesCoeff_pos hα1 hαη (by omega)) (pow_pos (by linarith) 2)
        rw [tetInvSeriesCoeff_one, one_mul, pow_one] at hle
        linarith
    · have hR_pos : 0 < (tetInvSeries α).radius.toReal :=
        ENNReal.toReal_pos hrad_pos.ne' htop
      let R : ℝ := (tetInvSeries α).radius.toReal
      let r₁ : ℝ := ((tetMultiplier α + 1) / 2) * R
      have hr₁_pos : 0 < r₁ := mul_pos (by linarith) hR_pos
      have hr₁_lt : r₁ < R := by
        have hhalf : (tetMultiplier α + 1) / 2 < 1 := by linarith
        simpa [r₁] using mul_lt_mul_of_pos_right hhalf hR_pos
      have hr₁_rad : ENNReal.ofReal r₁ < (tetInvSeries α).radius := by
        have hof : ENNReal.ofReal R = (tetInvSeries α).radius := ENNReal.ofReal_toReal htop
        rw [← hof]
        exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr hr₁_lt
      refine ⟨r₁, hr₁_pos, hr₁_rad, ?_⟩
      by_contra hlt
      push Not at hlt
      have hge := radius_ge_div_of_tetInvRealSum_lt hα1 hαη hr₁_pos hr₁_rad hlt
      have hof : ENNReal.ofReal R = (tetInvSeries α).radius := ENNReal.ofReal_toReal htop
      rw [← hof] at hge
      have hdiv_le : r₁ / tetMultiplier α ≤ R :=
        (ENNReal.ofReal_le_ofReal_iff hR_pos.le).mp hge
      have hdiv_gt : R < r₁ / tetMultiplier α := by
        rw [lt_div_iff₀ hlam_pos]
        have hhalf : tetMultiplier α < (tetMultiplier α + 1) / 2 := by linarith
        simpa [r₁, mul_comm] using mul_lt_mul_of_pos_right hhalf hR_pos
      linarith
  obtain ⟨r₁, hr₁_pos, hr₁_rad, hr₁_ge⟩ := hex_ge
  have hcont : ContinuousOn (tetInvRealSum α) (Set.Icc 0 r₁) := by
    intro x hx
    have hx_rad : ENNReal.ofReal |x| < (tetInvSeries α).radius := by
      rw [abs_of_nonneg hx.1]
      exact (ENNReal.ofReal_le_ofReal hx.2).trans_lt hr₁_rad
    exact (continuousAt_tetInvRealSum hα1 hαη hx_rad).continuousWithinAt
  have hivt := intermediate_value_Icc hr₁_pos.le hcont
  have h0_sum : tetInvRealSum α 0 = 0 := by
    rw [tetInvRealSum_def]
    have hz : ∀ n : ℕ, tetInvSeriesCoeff α n * (0 : ℝ) ^ n = 0 := fun n ↦ by
      rcases n with _ | n <;> simp
    simp_rw [hz, tsum_zero]
  have hmem : tetFixedPt α - 1 ∈ Set.Icc (tetInvRealSum α 0) (tetInvRealSum α r₁) := by
    rw [h0_sum]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨v₁, hv₁_mem, hv₁_eq⟩ := hivt hmem
  have hv₁_ne0 : v₁ ≠ 0 := by
    intro h0
    rw [h0, h0_sum] at hv₁_eq
    linarith
  have hv₁_pos : 0 < v₁ := lt_of_le_of_ne hv₁_mem.1 hv₁_ne0.symm
  have hv₁_abs : ENNReal.ofReal |v₁| < (tetInvSeries α).radius := by
    rw [abs_of_nonneg hv₁_pos.le]
    exact (ENNReal.ofReal_le_ofReal hv₁_mem.2).trans_lt hr₁_rad
  have hhas : HasSum (fun n : ℕ ↦ tetInvSeriesCoeff α n * v₁ ^ n) (tetFixedPt α - 1) := by
    rw [← hv₁_eq]
    exact (summable_tetInvReal_of_lt hα1 hαη hv₁_abs).hasSum
  refine ⟨v₁, ⟨hv₁_pos, hhas⟩, fun v₂ ⟨hv₂_pos, hhas₂⟩ ↦ ?_⟩
  rcases lt_trichotomy v₁ v₂ with h12 | rfl | h21
  · have hbound : ∀ n : ℕ,
        tetInvSeriesCoeff α n * v₁ ^ n ≤ tetInvSeriesCoeff α n * v₂ ^ n := fun n ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₁_pos.le h12.le n)
        (tetInvSeriesCoeff_nonneg hα1 hαη n)
    have hlt := hhas.summable.tsum_lt_tsum (i := 1) hbound (by simp [h12]) hhas₂.summable
    rw [hhas.tsum_eq, hhas₂.tsum_eq] at hlt
    exact absurd hlt (lt_irrefl _)
  · rfl
  · have hbound : ∀ n : ℕ,
        tetInvSeriesCoeff α n * v₂ ^ n ≤ tetInvSeriesCoeff α n * v₁ ^ n := fun n ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv₂_pos.le h21.le n)
        (tetInvSeriesCoeff_nonneg hα1 hαη n)
    have hlt := hhas₂.summable.tsum_lt_tsum (i := 1) hbound (by simp [h21]) hhas.summable
    rw [hhas.tsum_eq, hhas₂.tsum_eq] at hlt
    exact absurd hlt (lt_irrefl _)

/-- The unique positive initial coordinate $v_1$ satisfying
$\sum_{n=0}^\infty a_n v_1^n = \omega_\alpha - 1$ for $\alpha \in (1, \eta)$. -/
noncomputable def tetInitCoord (α : ℝ) : ℝ :=
  if h : 1 < α ∧ α < etaThreshold then
    Classical.choose (existsUnique_tetInitCoord h.1 h.2).exists
  else 1

/-- Definitional unfolding of `tetInitCoord`. -/
theorem tetInitCoord_def (α : ℝ) :
    tetInitCoord α = if h : 1 < α ∧ α < etaThreshold then
      Classical.choose (existsUnique_tetInitCoord h.1 h.2).exists
    else 1 := by rfl

/-- `0 < tetInitCoord α` for $\alpha \in (1, \eta)$. -/
theorem tetInitCoord_pos {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    0 < tetInitCoord α := by
  rw [tetInitCoord_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_tetInitCoord h.1 h.2).exists).1
  · exact absurd ⟨hα1, hαη⟩ h

/-- The Koenigs inverse series evaluated at `tetInitCoord α` sums to `tetFixedPt α - 1`. -/
theorem hasSum_tetInitCoord {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    HasSum (fun n : ℕ ↦ tetInvSeriesCoeff α n * tetInitCoord α ^ n) (tetFixedPt α - 1) := by
  rw [tetInitCoord_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_tetInitCoord h.1 h.2).exists).2
  · exact absurd ⟨hα1, hαη⟩ h

/-- `tetInitCoord α / tetMultiplier α` lies strictly inside the radius of convergence of the
Koenigs inverse power series. -/
theorem tetInitCoord_div_lt_radius {α : ℝ} (hα1 : 1 < α) (hαη : α < etaThreshold) :
    ENNReal.ofReal (tetInitCoord α / tetMultiplier α) <
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (tetInvSeriesCoeff α n : ℂ)).radius := by
  have hω1 : 1 < tetFixedPt α := one_lt_tetFixedPt hα1 hαη
  have hlam_pos : 0 < tetMultiplier α := tetMultiplier_pos hα1 hαη
  have hlam_lt : tetMultiplier α < 1 := tetMultiplier_lt_one hα1 hαη
  have hrad_pos : 0 < (tetInvSeries α).radius := tetInvRadius_pos hα1 hαη
  have hv_pos : 0 < tetInitCoord α := tetInitCoord_pos hα1 hαη
  have hv_has := hasSum_tetInitCoord hα1 hαη
  have hv_rad : ENNReal.ofReal (tetInitCoord α) < (tetInvSeries α).radius := by
    have hcoeff_norm : ∀ n : ℕ, ‖(tetInvSeries α) n‖ = tetInvSeriesCoeff α n := by
      intro n
      simp [tetInvSeries_def, Real.norm_of_nonneg (tetInvSeriesCoeff_nonneg hα1 hαη n)]
    let vnn : ℝ≥0 := ⟨tetInitCoord α, hv_pos.le⟩
    have hvnn_en : (vnn : ℝ≥0∞) = ENNReal.ofReal (tetInitCoord α) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    have hvnn_coe : (vnn : ℝ) = tetInitCoord α := rfl
    have hv_le : (vnn : ℝ≥0∞) ≤ (tetInvSeries α).radius := by
      refine (tetInvSeries α).le_radius_of_summable ?_
      simpa [hcoeff_norm, hvnn_coe] using hv_has.summable
    rcases hv_le.lt_or_eq with hlt | heq
    · rwa [← hvnn_en]
    · exfalso
      have hlam_v_lt : tetMultiplier α * tetInitCoord α < tetInitCoord α :=
        mul_lt_of_lt_one_left hv_pos hlam_lt
      have hlam_v_pos : 0 < tetMultiplier α * tetInitCoord α := mul_pos hlam_pos hv_pos
      have hlam_v_rad : ENNReal.ofReal (tetMultiplier α * tetInitCoord α) <
          (tetInvSeries α).radius := by
        rw [← heq, hvnn_en]
        exact (ENNReal.ofReal_lt_ofReal_iff hv_pos).mpr hlam_v_lt
      have hlam_v_sum : tetInvRealSum α (tetMultiplier α * tetInitCoord α) < tetFixedPt α := by
        have hsum_le : tetInvRealSum α (tetMultiplier α * tetInitCoord α) ≤
            tetFixedPt α - 1 := by
          rw [← hv_has.tsum_eq, tetInvRealSum_def]
          have hlam_abs : ENNReal.ofReal |tetMultiplier α * tetInitCoord α| <
              (tetInvSeries α).radius := by
            rwa [abs_of_nonneg hlam_v_pos.le]
          refine (summable_tetInvReal_of_lt hα1 hαη hlam_abs).tsum_le_tsum (fun n ↦ ?_)
            hv_has.summable
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlam_v_pos.le hlam_v_lt.le n)
            (tetInvSeriesCoeff_nonneg hα1 hαη n)
        linarith
      have hboot := div_lt_radius_of_tetInvRealSum_lt hα1 hαη hlam_v_pos hlam_v_rad hlam_v_sum
      have hmul_div : (tetMultiplier α * tetInitCoord α) / tetMultiplier α = tetInitCoord α := by
        field_simp [hlam_pos.ne']
      rw [hmul_div] at hboot
      exact hboot.ne (hvnn_en.symm.trans heq)
  have hv_sum_lt : tetInvRealSum α (tetInitCoord α) < tetFixedPt α := by
    rw [tetInvRealSum_def, hv_has.tsum_eq]
    linarith
  exact div_lt_radius_of_tetInvRealSum_lt hα1 hαη hv_pos hv_rad hv_sum_lt

end Papers.arxiv_2106_03935

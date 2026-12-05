module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pinaki Prasad Kar, Priyabrat Gochhayat,
   "Zeros of quasi-orthogonal q-Laguerre polynomials", arXiv:2108.07517,
   https://arxiv.org/abs/2108.07517, DOI: https://doi.org/10.1016/j.jmaa.2021.125605. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import Papers.arxiv_2108_07517.Defs
public import Papers.arxiv_2108_07517.Polynomials
public import Papers.arxiv_2108_07517.Zeros

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Bounds for the Negative Zero of Quasi-Orthogonal $q$-Laguerre Polynomials and $q \to 1^-$ Limits

Sharp inner and outer bounds for the unique negative zero $z_{1, n}$ of the order-$1$
quasi-orthogonal monic $q$-Laguerre polynomial $\tilde{L}_n^{(\delta)}(z; q)$ for $n \ge 2$,
$\delta \in (-2, -1)$, and $0 < q < 1$, together with parity-aware $z \to -\infty$ asymptotics,
the $q \to 1^-$ recovery of the Driver--Muldoon bounds and classical generalized Laguerre
polynomials `Polynomial.genLaguerre`, and all twelve parameter instantiations of Table 1. All
theorems are proved under standard Lean axioms.

## Main declarations

- `monicQLaguerreZero_lt_succ`, `eval_monicQLaguerre_pred_sign_at_neg_zero`: strict increase of
  the negative zero $z_{1, m} < z_{1, m + 1}$ with degree and the exact alternating sign of
  $\tilde{L}_{n - 1}^{(\delta)}(z_{1, n}; q)$.
- `tendsto_eval_monicQLaguerre_atBot_of_even`, `tendsto_eval_monicQLaguerre_atBot_of_odd`,
  `not_tendsto_eval_monicQLaguerre_atBot_atTop_odd`,
  `not_tendsto_eval_monicQLaguerre_atBot_atTop_on_regime`: parity-sensitive $z \to -\infty$
  asymptotics and counterexamples to the universal $+\infty$ limit claim for odd degree.
- `monicQLaguerre_s4t1`: Theorem 10 (``), establishing
  $-c_{n - 1} < B_n < z_{1, n} < A_n < 0$ for all $2 \le n$, $-2 < \delta < -1$, and $0 < q < 1$.
- `monicQLaguerre_s4r1_rescaled`, `tendsto_neg_paramC_div_one_sub`, `tendsto_boundB_div_one_sub`,
  `tendsto_boundA_div_one_sub`, `driverMuldoon_bounds_lt`,
  `tendsto_eval_monicQLaguerre_div_one_sub_pow`, `exists_root_genLaguerre_mem_Icc_driverMuldoon`:
  Remark 3 (``), establishing the rescaled finite-$q$ bounds, exact $q \to 1^-$
  limits, strict Driver--Muldoon inequalities, polynomial convergence to `Polynomial.genLaguerre`,
  and existence of a negative Laguerre zero in the limiting interval.
- `monicQLaguerre_s4t1_table1`, `monicQLaguerre_table1`: exact instantiations of Theorem 10 for
  all twelve `(q, n, δ)` parameter triples in Table 1.

## Source correspondence

- `main.tex` (`arXiv:2108.07517v1`, ``):
  - ``, `\eqref{s4t1e1}`, `main.tex:611-657`: `monicQLaguerreZero_lt_succ`,
    `eval_monicQLaguerre_pred_sign_at_neg_zero`, `monicQLaguerre_s4t1`.
  - `\eqref{s4t1e3}`, `main.tex:627-630`: `tendsto_eval_monicQLaguerre_atBot_of_even`,
    `tendsto_eval_monicQLaguerre_atBot_of_odd`,
    `not_tendsto_eval_monicQLaguerre_atBot_atTop_odd`,
    `not_tendsto_eval_monicQLaguerre_atBot_atTop_on_regime`.
  - ``, `main.tex:658-662`: `monicQLaguerre_s4r1_rescaled`,
    `tendsto_neg_paramC_div_one_sub`, `tendsto_boundB_div_one_sub`,
    `tendsto_boundA_div_one_sub`, `driverMuldoon_bounds_lt`,
    `tendsto_eval_monicQLaguerre_div_one_sub_pow`,
    `exists_root_genLaguerre_mem_Icc_driverMuldoon`.
  - ``, `main.tex:666-697`: `monicQLaguerre_s4t1_table1`, `monicQLaguerre_table1`.

## Formalization Notes

- In `main.tex:627-630` (`arXiv:2108.07517v1`), display
  `\eqref{s4t1e3}` states that $\lim_{z \to -\infty} \tilde{L}_n^{(\delta)}(z; q) = \infty$ for
  all $n$ and $\delta$. Since $\tilde{L}_n^{(\delta)}(z; q)$ is monic of degree $n$, this limit is
  $+\infty$ when $n$ is even and positive (`tendsto_eval_monicQLaguerre_atBot_of_even`) but
  $-\infty$ when $n$ is odd (`tendsto_eval_monicQLaguerre_atBot_of_odd`, refuted by
  `not_tendsto_eval_monicQLaguerre_atBot_atTop_odd` and
  `not_tendsto_eval_monicQLaguerre_atBot_atTop_on_regime`). Theorem 10 itself holds for all
  $2 \le n$ because the factors $\tilde{L}_{n - 2}^{(\delta + 4)}(z_{1, n}; q)$,
  $\tilde{L}_{n - 2}^{(\delta + 3)}(z_{1, n}; q)$, and $\tilde{L}_{n - 1}^{(\delta)}(z_{1, n}; q)$
  all share the common sign $(-1)^{n - 2}$, which cancels on both sides of `\eqref{s4t1e2a}` and
  `\eqref{s4t1e4a}`.
-/

public section

namespace Papers.arxiv_2108_07517

open Polynomial Filter Topology
open scoped Nat

/-! ### Negative zero monotonicity and sign of `L̃_{n-1}^{(δ)}(z_{1,n}; q)` -/

/-- For `1 ≤ m`, `-2 < δ < -1`, and `0 < q < 1`, the unique negative zero `z_{1, m}` of
`monicQLaguerre m δ q` is strictly smaller than the unique negative zero `z_{1, m + 1}` of
`monicQLaguerre (m + 1) δ q`. -/
theorem monicQLaguerreZero_lt_succ {m : ℕ} {δ q : ℝ} (hm : 1 ≤ m)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    monicQLaguerreZero m δ q ⟨0, hm⟩ < monicQLaguerreZero (m + 1) δ q ⟨0, by omega⟩ := by
  set z_m := monicQLaguerreZero m δ q ⟨0, hm⟩
  set z_s := monicQLaguerreZero (m + 1) δ q ⟨0, by omega⟩
  have hzm_neg : z_m < 0 := monicQLaguerreZero_zero_lt_zero hm hδ₀ hδ₁ hq₀ hq₁
  have hsu := congrArg (eval z_m) (monicQLaguerre_succ_eq m δ hq₀)
  simp only [eval_add, eval_mul, eval_neg, eval_C, eval_X, z_m,
    eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ ⟨0, hm⟩, mul_zero, zero_add] at hsu
  have hshift_sign : 0 < (-1 : ℝ) ^ m * (monicQLaguerre m (δ + 1) q).eval z_m :=
    eval_monicQLaguerre_sign_of_gt_neg_one_of_lt_zero m (by linarith) hq₀ hq₁ hzm_neg
  have hsucc_sign : 0 < (-1 : ℝ) ^ (m + 1) * (monicQLaguerre (m + 1) δ q).eval z_m := by
    rw [hsu, pow_succ]
    have hrew : (-1 : ℝ) ^ m * -1 * (z_m * (monicQLaguerre m (δ + 1) q).eval z_m) =
        (-z_m) * ((-1 : ℝ) ^ m * (monicQLaguerre m (δ + 1) q).eval z_m) := by ring
    rw [hrew]
    exact mul_pos (neg_pos.mpr hzm_neg) hshift_sign
  by_contra hnot
  rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hlt
  · have hz_eval : (monicQLaguerre (m + 1) δ q).eval z_m = 0 := by
      rw [← heq]; exact eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ ⟨0, by omega⟩
    rw [hz_eval, mul_zero] at hsucc_sign
    exact lt_irrefl 0 hsucc_sign
  · have hne : ∀ i : Fin (m + 1), z_m ≠ monicQLaguerreZero (m + 1) δ q i := fun i ↦ by
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq]; exact hlt.ne'
      · exact (hzm_neg.trans (monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁
          (Nat.pos_of_ne_zero hi0))).ne
    have hsign := eval_sign_of_monic_splits_nodup (monic_monicQLaguerre (m + 1) δ q)
      (splits_monicQLaguerre_of_mem_Ioo (m + 1) hδ₀ hδ₁ hq₀ hq₁)
      (nodup_roots_monicQLaguerre_of_mem_Ioo (m + 1) hδ₀ hδ₁ hq₀ hq₁)
      (strictMono_monicQLaguerreZero_of_mem_Ioo (m + 1) hδ₀ hδ₁ hq₀ hq₁)
      (fun _ ↦ mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁) hne
    have hfilt : (Finset.univ.filter fun i : Fin (m + 1) ↦
        z_m < monicQLaguerreZero (m + 1) δ q i) =
        Finset.univ.filter fun i : Fin (m + 1) ↦ i ≠ ⟨0, by omega⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      refine ⟨fun h hi ↦ by subst hi; exact not_lt.mpr hlt.le h, fun hi ↦ ?_⟩
      have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
      exact hzm_neg.trans (monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁ hi_pos)
    have hcard : (Finset.univ.filter fun i : Fin (m + 1) ↦
        z_m < monicQLaguerreZero (m + 1) δ q i).card = m := by
      rw [hfilt, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
        Nat.add_sub_cancel]
    rw [hcard] at hsign
    rw [pow_succ] at hsucc_sign
    linarith

/-- For `2 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, the polynomial `monicQLaguerre (n - 1) δ q`
evaluated at the negative zero `z_{1, n}` of `monicQLaguerre n δ q` has exact sign
`0 < (-1) ^ (n - 2) * (monicQLaguerre (n - 1) δ q).eval z_{1, n}`. -/
theorem eval_monicQLaguerre_pred_sign_at_neg_zero {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 < (-1 : ℝ) ^ (n - 2) *
      (monicQLaguerre (n - 1) δ q).eval (monicQLaguerreZero n δ q ⟨0, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  simp only [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega]
  set z_s := monicQLaguerreZero (m + 1) δ q ⟨0, by omega⟩
  have hz_lt : monicQLaguerreZero m δ q ⟨0, hm⟩ < z_s :=
    monicQLaguerreZero_lt_succ hm hδ₀ hδ₁ hq₀ hq₁
  have hzs_neg : z_s < 0 := monicQLaguerreZero_zero_lt_zero (by omega) hδ₀ hδ₁ hq₀ hq₁
  have hne : ∀ i : Fin m, z_s ≠ monicQLaguerreZero m δ q i := fun i ↦ by
    by_cases hi0 : i.val = 0
    · have hi_eq : i = ⟨0, hm⟩ := Fin.ext hi0
      rw [hi_eq]; exact hz_lt.ne'
    · exact (hzs_neg.trans (monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁
        (Nat.pos_of_ne_zero hi0))).ne
  have hsign := eval_sign_of_monic_splits_nodup (monic_monicQLaguerre m δ q)
    (splits_monicQLaguerre_of_mem_Ioo m hδ₀ hδ₁ hq₀ hq₁)
    (nodup_roots_monicQLaguerre_of_mem_Ioo m hδ₀ hδ₁ hq₀ hq₁)
    (strictMono_monicQLaguerreZero_of_mem_Ioo m hδ₀ hδ₁ hq₀ hq₁)
    (fun _ ↦ mem_roots_monicQLaguerre_iff_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁) hne
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ z_s < monicQLaguerreZero m δ q i) =
      Finset.univ.filter fun i : Fin m ↦ i ≠ ⟨0, hm⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    refine ⟨fun h hi ↦ by subst hi; exact not_lt.mpr hz_lt.le h, fun hi ↦ ?_⟩
    have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
    exact hzs_neg.trans (monicQLaguerreZero_pos_of_pos_idx hδ₀ hδ₁ hq₀ hq₁ hi_pos)
  have hcard : (Finset.univ.filter fun i : Fin m ↦ z_s < monicQLaguerreZero m δ q i).card =
      m - 1 := by
    rw [hfilt, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  rwa [hcard] at hsign

/-! ### Sharp $z \to -\infty$ asymptotics and parity erratum for `\eqref{s4t1e3}` -/

/-- For every positive even degree `n`, `(monicQLaguerre n δ q).eval z → +∞` as `z → -∞`. -/
theorem tendsto_eval_monicQLaguerre_atBot_of_even {n : ℕ} (hn : 0 < n) (heven : Even n)
    (δ q : ℝ) : Tendsto (fun z ↦ (monicQLaguerre n δ q).eval z) atBot atTop := by
  let g : ℝ[X] := (monicQLaguerre n δ q).comp (-X)
  have hg_lc : g.leadingCoeff = 1 := by
    simp [g, comp_neg_X_leadingCoeff_eq, heven.neg_one_pow]
  have hg_deg : 0 < g.degree := by
    have hg_ne : g ≠ 0 := fun h ↦ by simp [h] at hg_lc
    rw [degree_eq_natDegree hg_ne]
    have hnd : g.natDegree = n := by simp [g, natDegree_comp]
    rw [hnd]; exact WithBot.coe_pos.mpr hn
  have htend : Tendsto (fun t ↦ g.eval t) atTop atTop :=
    g.tendsto_atTop_of_leadingCoeff_nonneg hg_deg (by rw [hg_lc]; exact zero_le_one)
  have hcomp := htend.comp tendsto_neg_atBot_atTop
  refine hcomp.congr fun z ↦ ?_
  simp [g]

/-- For every odd degree `n`, `(monicQLaguerre n δ q).eval z → -∞` as `z → -∞`. -/
theorem tendsto_eval_monicQLaguerre_atBot_of_odd {n : ℕ} (hodd : Odd n) (δ q : ℝ) :
    Tendsto (fun z ↦ (monicQLaguerre n δ q).eval z) atBot atBot := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Nat.not_odd_zero hodd
  let g : ℝ[X] := -((monicQLaguerre n δ q).comp (-X))
  have hg_lc : g.leadingCoeff = 1 := by
    simp [g, leadingCoeff_neg, comp_neg_X_leadingCoeff_eq, hodd.neg_one_pow]
  have hg_deg : 0 < g.degree := by
    have hg_ne : g ≠ 0 := fun h ↦ by simp [h] at hg_lc
    rw [degree_eq_natDegree hg_ne]
    have hnd : g.natDegree = n := by simp [g, natDegree_comp]
    rw [hnd]; exact WithBot.coe_pos.mpr hn
  have htend : Tendsto (fun t ↦ g.eval t) atTop atTop :=
    g.tendsto_atTop_of_leadingCoeff_nonneg hg_deg (by rw [hg_lc]; exact zero_le_one)
  have hcomp := (tendsto_neg_atTop_atBot.comp htend).comp tendsto_neg_atBot_atTop
  refine hcomp.congr fun z ↦ ?_
  simp [g]

/-- Disproof of the universal limit claim `lim_{z → -∞} L̃_n^{(δ)}(z; q) = +∞` for all `n` and
`δ`, witnessed at odd degree `n = 1`. -/
theorem not_tendsto_eval_monicQLaguerre_atBot_atTop_odd :
    ¬ (∀ (n : ℕ) (δ q : ℝ), Tendsto (fun z ↦ (monicQLaguerre n δ q).eval z) atBot atTop) := by
  intro hall
  have htop := hall 1 (-3 / 2) (1 / 2)
  have hbot := tendsto_eval_monicQLaguerre_atBot_of_odd (n := 1) ⟨0, rfl⟩ (-3 / 2) (1 / 2)
  rcases ((htop.eventually_gt_atTop 0).and (hbot.eventually_lt_atBot 0)).exists with
    ⟨z, hpos, hneg⟩
  linarith

/-- Disproof of the universal limit claim `lim_{z → -∞} L̃_n^{(δ)}(z; q) = +∞` even when
restricted to `2 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, witnessed at `n = 3`, `δ = -3 / 2`, and
`q = 1 / 2`. -/
theorem not_tendsto_eval_monicQLaguerre_atBot_atTop_on_regime :
    ¬ (∀ (n : ℕ) (δ q : ℝ), 2 ≤ n → -2 < δ → δ < -1 → 0 < q → q < 1 →
      Tendsto (fun z ↦ (monicQLaguerre n δ q).eval z) atBot atTop) := by
  intro hall
  have htop := hall 3 (-3 / 2) (1 / 2) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hbot := tendsto_eval_monicQLaguerre_atBot_of_odd (n := 3) ⟨1, rfl⟩ (-3 / 2) (1 / 2)
  rcases ((htop.eventually_gt_atTop 0).and (hbot.eventually_lt_atBot 0)).exists with
    ⟨z, hpos, hneg⟩
  linarith

/-! ### Inner and outer bounds for the negative zero `z_{1, n}` -/

private lemma one_sub_pow_pos_of_ge_one {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 - q ^ k :=
  sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by omega))

private lemma one_sub_rpow_pos_of_pos {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {x : ℝ} (hx : 0 < x) :
    0 < 1 - q ^ x :=
  sub_pos.mpr (Real.rpow_lt_one hq₀.le hq₁ hx)

private lemma one_sub_rpow_neg_of_neg {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) {x : ℝ} (hx : x < 0) :
    1 - q ^ x < 0 := by
  rw [sub_neg, show x = -(-x) by ring, Real.rpow_neg hq₀.le]
  exact (one_lt_inv₀ (Real.rpow_pos_of_pos hq₀ _)).mpr
    (Real.rpow_lt_one hq₀.le hq₁ (neg_pos.mpr hx))

/-- For `2 ≤ n`, `-2 < δ < -1`, and `0 < q < 1`, the unique negative zero `z_{1, n}` of
`monicQLaguerre n δ q` satisfies `-c_{n - 1} < B_n < z_{1, n} < A_n < 0`. -/
theorem monicQLaguerre_s4t1 {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n) (hδ₀ : -2 < δ) (hδ₁ : δ < -1)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    -qLaguerreParamC (n - 1) δ q < qLaguerreBoundB n δ q ∧
      qLaguerreBoundB n δ q < monicQLaguerreZero n δ q ⟨0, by omega⟩ ∧
      monicQLaguerreZero n δ q ⟨0, by omega⟩ < qLaguerreBoundA (n : ℝ) δ q ∧
      qLaguerreBoundA (n : ℝ) δ q < 0 := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  set z₁ := monicQLaguerreZero n δ q ⟨0, by omega⟩
  have hz₁_neg : z₁ < 0 := monicQLaguerreZero_zero_lt_zero (by omega) hδ₀ hδ₁ hq₀ hq₁
  have heval_n : (monicQLaguerre n δ q).eval z₁ = 0 :=
    eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ hq₀ hq₁ ⟨0, by omega⟩
  have hsign_pred : 0 < (-1 : ℝ) ^ (n - 2) * (monicQLaguerre (n - 1) δ q).eval z₁ :=
    eval_monicQLaguerre_pred_sign_at_neg_zero hn hδ₀ hδ₁ hq₀ hq₁
  have hB_lt_z₁ : qLaguerreBoundB n δ q < z₁ := by
    have heq := congrArg (eval z₁) (monicQLaguerre_contiguous_s4e2 hn hδ₀ hδ₁ hq₀ hq₁)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, heval_n, mul_zero,
      add_zero] at heq
    set K := qLaguerreBoundA ((n : ℝ) - δ - 2) δ q * qLaguerreParamB n δ q *
      ((1 - q ^ n) + q * (1 - q ^ (δ + (n : ℝ) + 1))) / (q ^ n * (1 - q ^ (δ + 1)))
    have hK_pos : 0 < K := by
      refine div_pos_of_neg_of_neg ?_ ?_
      · exact mul_neg_of_neg_of_pos
          (mul_neg_of_neg_of_pos (qLaguerreBoundA_sub_lt_zero hn hδ₀ hδ₁ hq₀ hq₁)
            (qLaguerreParamB_pos hn hδ₀ hq₀ hq₁))
          (add_pos (one_sub_pow_pos_of_ge_one hq₀ hq₁ (by omega))
            (mul_pos hq₀ (one_sub_rpow_pos_of_pos hq₀ hq₁ (by linarith))))
      · exact mul_neg_of_pos_of_neg (pow_pos hq₀ n)
          (one_sub_rpow_neg_of_neg hq₀ hq₁ (by linarith))
    have hlhs_pos : 0 < (-1 : ℝ) ^ (n - 2) *
        (z₁ ^ 4 * (monicQLaguerre (n - 2) (δ + 4) q).eval z₁) := by
      have hz4_pos : 0 < z₁ ^ 4 := by
        rw [show z₁ ^ 4 = (z₁ ^ 2) ^ 2 by ring]
        exact sq_pos_of_pos (sq_pos_of_neg hz₁_neg)
      have hsign4 := eval_monicQLaguerre_sign_of_gt_neg_one_of_lt_zero (n - 2) (α := δ + 4)
        (by linarith) hq₀ hq₁ hz₁_neg
      have hrew : (-1 : ℝ) ^ (n - 2) * (z₁ ^ 4 * (monicQLaguerre (n - 2) (δ + 4) q).eval z₁) =
          z₁ ^ 4 * ((-1 : ℝ) ^ (n - 2) * (monicQLaguerre (n - 2) (δ + 4) q).eval z₁) := by ring
      rw [hrew]; exact mul_pos hz4_pos hsign4
    have hrhs_pos : 0 < (z₁ - qLaguerreBoundB n δ q) *
        (K * ((-1 : ℝ) ^ (n - 2) * (monicQLaguerre (n - 1) δ q).eval z₁)) := by
      have hrew : (z₁ - qLaguerreBoundB n δ q) *
          (K * ((-1 : ℝ) ^ (n - 2) * (monicQLaguerre (n - 1) δ q).eval z₁)) =
          (-1 : ℝ) ^ (n - 2) * (K * (z₁ - qLaguerreBoundB n δ q) *
            (monicQLaguerre (n - 1) δ q).eval z₁) := by ring
      rw [hrew, ← heq]; exact hlhs_pos
    have hsub_pos : 0 < z₁ - qLaguerreBoundB n δ q :=
      pos_of_mul_pos_left hrhs_pos (mul_pos hK_pos hsign_pred).le
    linarith
  have hz₁_lt_A : z₁ < qLaguerreBoundA (n : ℝ) δ q := by
    have heq := congrArg (eval z₁) (monicQLaguerre_contiguous_s4e1 hn hδ₀ hq₀ hq₁)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, heval_n, mul_zero,
      add_zero] at heq
    set K' := (1 - q ^ (δ + (n : ℝ) + 1)) / (1 - q ^ (n - 1)) * qLaguerreParamB n δ q
    have hK'_pos : 0 < K' :=
      mul_pos (div_pos (one_sub_rpow_pos_of_pos hq₀ hq₁ (by linarith))
        (one_sub_pow_pos_of_ge_one hq₀ hq₁ (by omega)))
        (qLaguerreParamB_pos hn hδ₀ hq₀ hq₁)
    have hlhs_neg : (-1 : ℝ) ^ (n - 2) *
        (z₁ ^ 3 * (monicQLaguerre (n - 2) (δ + 3) q).eval z₁) < 0 := by
      have hz3_neg : z₁ ^ 3 < 0 := by
        rw [show z₁ ^ 3 = z₁ * z₁ ^ 2 by ring]
        exact mul_neg_of_neg_of_pos hz₁_neg (sq_pos_of_neg hz₁_neg)
      have hsign3 := eval_monicQLaguerre_sign_of_gt_neg_one_of_lt_zero (n - 2) (α := δ + 3)
        (by linarith) hq₀ hq₁ hz₁_neg
      have hrew : (-1 : ℝ) ^ (n - 2) * (z₁ ^ 3 * (monicQLaguerre (n - 2) (δ + 3) q).eval z₁) =
          z₁ ^ 3 * ((-1 : ℝ) ^ (n - 2) * (monicQLaguerre (n - 2) (δ + 3) q).eval z₁) := by ring
      rw [hrew]; exact mul_neg_of_neg_of_pos hz3_neg hsign3
    have hrhs_neg : (z₁ - qLaguerreBoundA (n : ℝ) δ q) *
        (K' * ((-1 : ℝ) ^ (n - 2) * (monicQLaguerre (n - 1) δ q).eval z₁)) < 0 := by
      have hrew : (z₁ - qLaguerreBoundA (n : ℝ) δ q) *
          (K' * ((-1 : ℝ) ^ (n - 2) * (monicQLaguerre (n - 1) δ q).eval z₁)) =
          (-1 : ℝ) ^ (n - 2) * (K' * (z₁ - qLaguerreBoundA (n : ℝ) δ q) *
            (monicQLaguerre (n - 1) δ q).eval z₁) := by ring
      rw [hrew, ← heq]; exact hlhs_neg
    have hsub_neg : z₁ - qLaguerreBoundA (n : ℝ) δ q < 0 :=
      neg_of_mul_neg_left hrhs_neg (mul_pos hK'_pos hsign_pred).le
    linarith
  exact ⟨neg_qLaguerreParamC_lt_qLaguerreBoundB hn hδ₀ hδ₁ hq₀ hq₁, hB_lt_z₁, hz₁_lt_A,
    qLaguerreBoundA_lt_zero (by omega) hδ₀ hδ₁ hq₀ hq₁⟩

/-! ### Rescaled bounds, $q \to 1^-$ limits, and generalized Laguerre recovery -/

/-- Rescaled finite-$q$ bounds for the negative zero `z_{1, n}` obtained by dividing
`-c_{n - 1} < B_n < z_{1, n} < A_n < 0` by `1 - q > 0`. -/
theorem monicQLaguerre_s4r1_rescaled {n : ℕ} {δ q : ℝ} (hn : 2 ≤ n) (hδ₀ : -2 < δ) (hδ₁ : δ < -1)
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    -qLaguerreParamC (n - 1) δ q / (1 - q) < qLaguerreBoundB n δ q / (1 - q) ∧
      qLaguerreBoundB n δ q / (1 - q) < monicQLaguerreZero n δ q ⟨0, by omega⟩ / (1 - q) ∧
      monicQLaguerreZero n δ q ⟨0, by omega⟩ / (1 - q) < qLaguerreBoundA (n : ℝ) δ q / (1 - q) ∧
      qLaguerreBoundA (n : ℝ) δ q / (1 - q) < 0 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  rcases monicQLaguerre_s4t1 hn hδ₀ hδ₁ hq₀ hq₁ with ⟨h1, h2, h3, h4⟩
  exact ⟨div_lt_div_of_pos_right h1 h1q, div_lt_div_of_pos_right h2 h1q,
    div_lt_div_of_pos_right h3 h1q, div_neg_of_neg_of_pos h4 h1q⟩

section Limits

private lemma tendsto_rpow_const_nhdsLT_one (a : ℝ) :
    Tendsto (fun q : ℝ ↦ q ^ a) (𝓝[<] 1) (𝓝 1) := by
  have hcont : ContinuousAt (fun q : ℝ ↦ q ^ a) 1 :=
    Real.continuousAt_rpow_const 1 a (Or.inl one_ne_zero)
  simpa [Real.one_rpow] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_rpow_div_one_sub (a : ℝ) :
    Tendsto (fun q : ℝ ↦ (1 - q ^ a) / (1 - q)) (𝓝[<] 1) (𝓝 a) := by
  have hderiv : HasDerivAt (fun q : ℝ ↦ q ^ a) a 1 := by
    simpa [Real.one_rpow] using
      Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := a) (Or.inl one_ne_zero)
  have hslope : Tendsto (slope (fun q : ℝ ↦ q ^ a) 1) (𝓝[<] 1) (𝓝 a) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsLT_le_nhdsNE (1 : ℝ))
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hq1 : q ≠ 1 := ne_of_lt hq
  rw [slope_def_field, Real.one_rpow]
  have hsub1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hsub2 : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  field_simp
  ring

private lemma tendsto_one_sub_pow_div_one_sub (k : ℕ) :
    Tendsto (fun q : ℝ ↦ (1 - q ^ k) / (1 - q)) (𝓝[<] 1) (𝓝 (k : ℝ)) := by
  simpa only [Real.rpow_natCast] using tendsto_one_sub_rpow_div_one_sub (k : ℝ)

/-- Limiting value of the rescaled lower outer bound `-c_{n - 1} / (1 - q)` as `q → 1⁻`. -/
theorem tendsto_neg_paramC_div_one_sub (n : ℕ) (δ : ℝ) :
    Tendsto (fun q : ℝ ↦ -qLaguerreParamC (n - 1) δ q / (1 - q)) (𝓝[<] 1) (𝓝 (δ + 1)) := by
  have hlim : Tendsto (fun q : ℝ ↦
      ((1 - q ^ (δ + 1)) / (1 - q)) / q ^ (δ + ((n - 1 : ℕ) : ℝ) + 1))
      (𝓝[<] 1) (𝓝 ((δ + 1) / 1)) :=
    (tendsto_one_sub_rpow_div_one_sub (δ + 1)).div
      (tendsto_rpow_const_nhdsLT_one (δ + ((n - 1 : ℕ) : ℝ) + 1)) one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q _
  rw [qLaguerreParamC_def]
  ring

/-- Limiting value of the rescaled lower inner bound `B_n / (1 - q)` as `q → 1⁻`. -/
theorem tendsto_boundB_div_one_sub {n : ℕ} {δ : ℝ} (hden : 2 * (n : ℝ) + δ + 1 ≠ 0) :
    Tendsto (fun q : ℝ ↦ qLaguerreBoundB n δ q / (1 - q)) (𝓝[<] 1)
      (𝓝 ((δ + 1) * (δ + 3) / (2 * (n : ℝ) + δ + 1))) := by
  have hnum : Tendsto (fun q : ℝ ↦
      ((1 - q ^ (δ + 1)) / (1 - q)) * ((1 - q ^ (δ + 3)) / (1 - q)))
      (𝓝[<] 1) (𝓝 ((δ + 1) * (δ + 3))) :=
    (tendsto_one_sub_rpow_div_one_sub (δ + 1)).mul (tendsto_one_sub_rpow_div_one_sub (δ + 3))
  have hq_id : Tendsto (fun q : ℝ ↦ q) (𝓝[<] 1) (𝓝 1) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden_lim : Tendsto (fun q : ℝ ↦
      q ^ (δ + 1) * ((1 - q ^ n) / (1 - q) + q * ((1 - q ^ (δ + (n : ℝ) + 1)) / (1 - q))))
      (𝓝[<] 1) (𝓝 (2 * (n : ℝ) + δ + 1)) := by
    have h1 := (tendsto_rpow_const_nhdsLT_one (δ + 1)).mul
      ((tendsto_one_sub_pow_div_one_sub n).add
        (hq_id.mul (tendsto_one_sub_rpow_div_one_sub (δ + (n : ℝ) + 1))))
    convert h1 using 2
    ring
  refine (hnum.div hden_lim hden).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq)
  dsimp only [Pi.div_apply]
  rw [qLaguerreBoundB_def]
  field_simp [h1q]

/-- Limiting value of the rescaled upper bound `A_n / (1 - q)` as `q → 1⁻`. -/
theorem tendsto_boundA_div_one_sub {n : ℕ} {δ : ℝ} (hden : (n : ℝ) + δ + 1 ≠ 0) :
    Tendsto (fun q : ℝ ↦ qLaguerreBoundA (n : ℝ) δ q / (1 - q)) (𝓝[<] 1)
      (𝓝 ((δ + 1) * (δ + 2) / ((n : ℝ) + δ + 1))) := by
  have hnum : Tendsto (fun q : ℝ ↦
      ((1 - q ^ (δ + 1)) / (1 - q)) * ((1 - q ^ (δ + 2)) / (1 - q)))
      (𝓝[<] 1) (𝓝 ((δ + 1) * (δ + 2))) :=
    (tendsto_one_sub_rpow_div_one_sub (δ + 1)).mul (tendsto_one_sub_rpow_div_one_sub (δ + 2))
  have hden_lim : Tendsto (fun q : ℝ ↦
      q ^ (δ + 1) * ((1 - q ^ (δ + (n : ℝ) + 1)) / (1 - q)))
      (𝓝[<] 1) (𝓝 ((n : ℝ) + δ + 1)) := by
    have h1 := (tendsto_rpow_const_nhdsLT_one (δ + 1)).mul
      (tendsto_one_sub_rpow_div_one_sub (δ + (n : ℝ) + 1))
    convert h1 using 2
    ring
  refine (hnum.div hden_lim hden).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq)
  dsimp only [Pi.div_apply]
  rw [qLaguerreBoundA_def]
  field_simp [h1q]

/-- Strict ordering of the limiting Driver--Muldoon bounds for `2 ≤ n` and `-2 < δ < -1`:
`δ + 1 < (δ + 1)(δ + 3) / (2n + δ + 1) < (δ + 1)(δ + 2) / (n + δ + 1) < 0`. -/
theorem driverMuldoon_bounds_lt {n : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hδ₀ : -2 < δ) (hδ₁ : δ < -1) :
    δ + 1 < (δ + 1) * (δ + 3) / (2 * (n : ℝ) + δ + 1) ∧
      (δ + 1) * (δ + 3) / (2 * (n : ℝ) + δ + 1) < (δ + 1) * (δ + 2) / ((n : ℝ) + δ + 1) ∧
      (δ + 1) * (δ + 2) / ((n : ℝ) + δ + 1) < 0 := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hden1 : 0 < 2 * (n : ℝ) + δ + 1 := by linarith
  have hden2 : 0 < (n : ℝ) + δ + 1 := by linarith
  have hd1_neg : δ + 1 < 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden1]
    nlinarith
  · rw [div_lt_div_iff₀ hden1 hden2]
    have hdiff : (δ + 1) * (δ + 2) * (2 * (n : ℝ) + δ + 1) -
        (δ + 1) * (δ + 3) * ((n : ℝ) + δ + 1) =
        (-(δ + 1)) ^ 2 * ((n : ℝ) - 1) := by ring
    have hpos : 0 < (-(δ + 1)) ^ 2 * ((n : ℝ) - 1) :=
      mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
    linarith
  · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hd1_neg (by linarith)) hden2

private lemma tendsto_qLaguerreRecA_div_one_sub (m : ℕ) (δ : ℝ) :
    Tendsto (fun q : ℝ ↦ qLaguerreRecA (m + 2) δ q / (1 - q)) (𝓝[<] 1)
      (𝓝 (2 * (m : ℝ) + δ + 3)) := by
  have hq_id : Tendsto (fun q : ℝ ↦ q) (𝓝[<] 1) (𝓝 1) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun q : ℝ ↦
      (1 - q ^ (m + 2)) / (1 - q) +
        q * ((1 - q ^ (δ + ((m + 2 : ℕ) : ℝ) - 1)) / (1 - q)))
      (𝓝[<] 1) (𝓝 (2 * (m : ℝ) + δ + 3)) := by
    have h1 := (tendsto_one_sub_pow_div_one_sub (m + 2)).add
      (hq_id.mul (tendsto_one_sub_rpow_div_one_sub (δ + ((m + 2 : ℕ) : ℝ) - 1)))
    convert h1 using 2
    push_cast; ring
  have hlim := hnum.div
    (tendsto_rpow_const_nhdsLT_one (δ + 2 * ((m + 2 : ℕ) : ℝ) - 1)) one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq)
  dsimp only [Pi.div_apply]
  rw [qLaguerreRecA_def]
  field_simp [h1q]

private lemma tendsto_qLaguerreRecB_div_one_sub_sq (m : ℕ) (δ : ℝ) :
    Tendsto (fun q : ℝ ↦ qLaguerreRecB (m + 2) δ q / (1 - q) ^ 2) (𝓝[<] 1)
      (𝓝 (((m : ℝ) + 1) * ((m : ℝ) + δ + 1))) := by
  have hnum : Tendsto (fun q : ℝ ↦
      ((1 - q ^ (m + 1)) / (1 - q)) * ((1 - q ^ (δ + ((m + 2 : ℕ) : ℝ) - 1)) / (1 - q)))
      (𝓝[<] 1) (𝓝 (((m : ℝ) + 1) * ((m : ℝ) + δ + 1))) := by
    have h1 := (tendsto_one_sub_pow_div_one_sub (m + 1)).mul
      (tendsto_one_sub_rpow_div_one_sub (δ + ((m + 2 : ℕ) : ℝ) - 1))
    convert h1 using 2
    push_cast; ring
  have hlim := hnum.div
    (tendsto_rpow_const_nhdsLT_one (2 * δ + 4 * ((m + 2 : ℕ) : ℝ) - 5)) one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq)
  dsimp only [Pi.div_apply]
  rw [qLaguerreRecB_def, show m + 2 - 1 = m + 1 by omega]
  field_simp [h1q]

private theorem tendsto_eval_monicQLaguerre_div_one_sub_pow_prod (n : ℕ) (δ x₀ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦
        (monicQLaguerre n δ p.1).eval ((1 - p.1) * p.2) / (1 - p.1) ^ n)
      ((𝓝[<] 1) ×ˢ 𝓝 x₀)
      (𝓝 ((-1 : ℝ) ^ n * (n ! : ℝ) * (Polynomial.genLaguerre ℝ δ n).eval x₀)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [Polynomial.genLaguerre_zero]
  | one =>
    have hlim : Tendsto (fun p : ℝ × ℝ ↦
        p.2 - ((1 - p.1 ^ (δ + 1)) / (1 - p.1)) / p.1 ^ (δ + 1))
        ((𝓝[<] 1) ×ˢ 𝓝 x₀) (𝓝 (x₀ - (δ + 1) / 1)) :=
      tendsto_snd.sub (((tendsto_one_sub_rpow_div_one_sub (δ + 1)).div
        (tendsto_rpow_const_nhdsLT_one (δ + 1)) one_ne_zero).comp tendsto_fst)
    have htarget : x₀ - (δ + 1) / 1 =
        (-1 : ℝ) ^ 1 * ((1 ! : ℕ) : ℝ) * (Polynomial.genLaguerre ℝ δ 1).eval x₀ := by
      rw [Polynomial.genLaguerre_one, eval_sub, eval_C, eval_X]
      simp
    rw [htarget] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem] with p hp
    have h1q : 1 - p.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp.1)
    simp only [monicQLaguerre_one, eval_sub, eval_X, eval_C, pow_one]
    field_simp [h1q]
  | more m ih0 ih1 =>
    have hrec_lim : Tendsto (fun p : ℝ × ℝ ↦
        (p.2 - qLaguerreRecA (m + 2) δ p.1 / (1 - p.1)) *
            ((monicQLaguerre (m + 1) δ p.1).eval ((1 - p.1) * p.2) / (1 - p.1) ^ (m + 1)) -
          (qLaguerreRecB (m + 2) δ p.1 / (1 - p.1) ^ 2) *
            ((monicQLaguerre m δ p.1).eval ((1 - p.1) * p.2) / (1 - p.1) ^ m))
        ((𝓝[<] 1) ×ˢ 𝓝 x₀)
        (𝓝 ((x₀ - (2 * (m : ℝ) + δ + 3)) *
              ((-1 : ℝ) ^ (m + 1) * ((m + 1)! : ℝ) *
                (Polynomial.genLaguerre ℝ δ (m + 1)).eval x₀) -
            (((m : ℝ) + 1) * ((m : ℝ) + δ + 1)) *
              ((-1 : ℝ) ^ m * (m ! : ℝ) * (Polynomial.genLaguerre ℝ δ m).eval x₀))) :=
      ((tendsto_snd.sub ((tendsto_qLaguerreRecA_div_one_sub m δ).comp tendsto_fst)).mul ih1).sub
        (((tendsto_qLaguerreRecB_div_one_sub_sq m δ).comp tendsto_fst).mul ih0)
    have htarget :
        (x₀ - (2 * (m : ℝ) + δ + 3)) *
            ((-1 : ℝ) ^ (m + 1) * ((m + 1)! : ℝ) *
              (Polynomial.genLaguerre ℝ δ (m + 1)).eval x₀) -
          (((m : ℝ) + 1) * ((m : ℝ) + δ + 1)) *
            ((-1 : ℝ) ^ m * (m ! : ℝ) * (Polynomial.genLaguerre ℝ δ m).eval x₀) =
        (-1 : ℝ) ^ (m + 2) * ((m + 2)! : ℝ) * (Polynomial.genLaguerre ℝ δ (m + 2)).eval x₀ := by
      have hlag := congrArg (eval x₀) (Polynomial.genLaguerre_mul_add_two ℝ δ m)
      simp only [eval_sub, eval_mul, eval_C, eval_X] at hlag
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m, pow_succ (-1 : ℝ) (m + 1),
        pow_succ (-1 : ℝ) m]
      push_cast
      linear_combination -((-1 : ℝ) ^ m * (m ! : ℝ) * ((m : ℝ) + 1)) * hlag
    rw [htarget] at hrec_lim
    refine hrec_lim.congr' ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem] with p hp
    have h1q : 1 - p.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp.1)
    simp only [monicQLaguerre_add_two, eval_sub, eval_mul, eval_X, eval_C,
      pow_succ (1 - p.1) (m + 1), pow_succ (1 - p.1) m]
    field_simp [h1q]

/-- Convergence of the rescaled monic $q$-Laguerre polynomial to the monicized generalized
Laguerre polynomial `(-1)^n * n! * Polynomial.genLaguerre ℝ δ n` as `q → 1⁻`. -/
theorem tendsto_eval_monicQLaguerre_div_one_sub_pow (n : ℕ) (δ x : ℝ) :
    Tendsto (fun q : ℝ ↦ (monicQLaguerre n δ q).eval ((1 - q) * x) / (1 - q) ^ n)
      (𝓝[<] 1) (𝓝 ((-1 : ℝ) ^ n * (n ! : ℝ) * (Polynomial.genLaguerre ℝ δ n).eval x)) :=
  (tendsto_eval_monicQLaguerre_div_one_sub_pow_prod n δ x).comp
    (tendsto_id.prodMk tendsto_const_nhds)

/-- Taking `q → 1⁻` in the rescaled negative-zero bounds recovers a negative zero of
`Polynomial.genLaguerre ℝ δ n` lying in the Driver--Muldoon interval
`[(δ + 1)(δ + 3) / (2n + δ + 1), (δ + 1)(δ + 2) / (n + δ + 1)]`. -/
theorem exists_root_genLaguerre_mem_Icc_driverMuldoon {n : ℕ} {δ : ℝ} (hn : 2 ≤ n)
    (hδ₀ : -2 < δ) (hδ₁ : δ < -1) :
    ∃ z ∈ Set.Icc ((δ + 1) * (δ + 3) / (2 * (n : ℝ) + δ + 1))
        ((δ + 1) * (δ + 2) / ((n : ℝ) + δ + 1)),
      (Polynomial.genLaguerre ℝ δ n).eval z = 0 := by
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hdenB : 2 * (n : ℝ) + δ + 1 ≠ 0 := by linarith
  have hdenA : (n : ℝ) + δ + 1 ≠ 0 := by linarith
  let qSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hqSeq_pos : ∀ k : ℕ, 0 < qSeq k := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlt : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    dsimp [qSeq]; linarith
  have hqSeq_lt : ∀ k : ℕ, qSeq k < 1 := fun k ↦ by
    have hpos : 0 < 1 / ((k : ℝ) + 2) :=
      div_pos one_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    dsimp [qSeq]; linarith
  have hqSeq_tend : Tendsto qSeq atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hqSeq_lt)
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [qSeq] using tendsto_const_nhds.sub hinv
  let rSeq : ℕ → ℝ := fun k ↦ monicQLaguerreZero n δ (qSeq k) ⟨0, by omega⟩ / (1 - qSeq k)
  let B_lim : ℝ := (δ + 1) * (δ + 3) / (2 * (n : ℝ) + δ + 1)
  let A_lim : ℝ := (δ + 1) * (δ + 2) / ((n : ℝ) + δ + 1)
  have hB_tend : Tendsto (fun k ↦ qLaguerreBoundB n δ (qSeq k) / (1 - qSeq k))
      atTop (𝓝 B_lim) := (tendsto_boundB_div_one_sub hdenB).comp hqSeq_tend
  have hA_tend : Tendsto (fun k ↦ qLaguerreBoundA (n : ℝ) δ (qSeq k) / (1 - qSeq k))
      atTop (𝓝 A_lim) := (tendsto_boundA_div_one_sub hdenA).comp hqSeq_tend
  have hev_lo : ∀ᶠ k in atTop, B_lim - 1 < qLaguerreBoundB n δ (qSeq k) / (1 - qSeq k) :=
    hB_tend.eventually (Ioi_mem_nhds (by linarith))
  rcases eventually_atTop.mp hev_lo with ⟨K₀, hK₀⟩
  have hmem : ∀ k : ℕ, rSeq (k + K₀) ∈ Set.Icc (B_lim - 1) 0 := fun k ↦ by
    have hres := monicQLaguerre_s4r1_rescaled hn hδ₀ hδ₁ (hqSeq_pos (k + K₀)) (hqSeq_lt (k + K₀))
    have hlo := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    exact ⟨(hlo.trans hres.2.1).le, (hres.2.2.1.trans hres.2.2.2).le⟩
  rcases isCompact_Icc.tendsto_subseq hmem with ⟨z₀, _, σ, hσ_mono, hr_tend⟩
  have hshift_tend : Tendsto (fun k ↦ σ k + K₀) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right (σ k) K₀) hσ_mono.tendsto_atTop
  have hq_sub : Tendsto (fun k ↦ qSeq (σ k + K₀)) atTop (𝓝[<] 1) :=
    hqSeq_tend.comp hshift_tend
  have hB_le : B_lim ≤ z₀ :=
    le_of_tendsto_of_tendsto (hB_tend.comp hshift_tend) hr_tend
      (Eventually.of_forall fun k ↦
        (monicQLaguerre_s4r1_rescaled hn hδ₀ hδ₁ (hqSeq_pos (σ k + K₀))
          (hqSeq_lt (σ k + K₀))).2.1.le)
  have hz_le_A : z₀ ≤ A_lim :=
    le_of_tendsto_of_tendsto hr_tend (hA_tend.comp hshift_tend)
      (Eventually.of_forall fun k ↦
        (monicQLaguerre_s4r1_rescaled hn hδ₀ hδ₁ (hqSeq_pos (σ k + K₀))
          (hqSeq_lt (σ k + K₀))).2.2.1.le)
  have heval_tend : Tendsto (fun k ↦
      (monicQLaguerre n δ (qSeq (σ k + K₀))).eval
        ((1 - qSeq (σ k + K₀)) * rSeq (σ k + K₀)) / (1 - qSeq (σ k + K₀)) ^ n)
      atTop (𝓝 ((-1 : ℝ) ^ n * (n ! : ℝ) * (Polynomial.genLaguerre ℝ δ n).eval z₀)) :=
    (tendsto_eval_monicQLaguerre_div_one_sub_pow_prod n δ z₀).comp (hq_sub.prodMk hr_tend)
  have heval_zero : ∀ k : ℕ,
      (monicQLaguerre n δ (qSeq (σ k + K₀))).eval
        ((1 - qSeq (σ k + K₀)) * rSeq (σ k + K₀)) / (1 - qSeq (σ k + K₀)) ^ n = 0 := fun k ↦ by
    have h1q : 1 - qSeq (σ k + K₀) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (hqSeq_lt (σ k + K₀)))
    have harg : (1 - qSeq (σ k + K₀)) * rSeq (σ k + K₀) =
        monicQLaguerreZero n δ (qSeq (σ k + K₀)) ⟨0, by omega⟩ := by
      dsimp [rSeq]; exact mul_div_cancel₀ _ h1q
    rw [harg, eval_monicQLaguerreZero_of_mem_Ioo hδ₀ hδ₁ (hqSeq_pos _) (hqSeq_lt _), zero_div]
  have hprod_eq : (-1 : ℝ) ^ n * (n ! : ℝ) * (Polynomial.genLaguerre ℝ δ n).eval z₀ = 0 :=
    tendsto_nhds_unique heval_tend (by simpa only [heval_zero] using tendsto_const_nhds)
  have hcoeff_ne : (-1 : ℝ) ^ n * (n ! : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  exact ⟨z₀, ⟨hB_le, hz_le_A⟩, (mul_eq_zero.mp hprod_eq).resolve_left hcoeff_ne⟩

end Limits

/-! ### Tabulated numerical parameter instantiations -/

/-- Parameterized negative-zero bound across all twelve tabulated `(q, n, δ)` triples
(`q ∈ {23/100, 89/100}`, `n ∈ {2, 7, 12}`, `δ ∈ {-11/10, -181/100}`). -/
theorem monicQLaguerre_s4t1_table1 {q δ : ℝ} {n : ℕ}
    (hq : q = 23 / 100 ∨ q = 89 / 100)
    (hn : n = 2 ∨ n = 7 ∨ n = 12)
    (hδ : δ = -11 / 10 ∨ δ = -181 / 100) :
    -qLaguerreParamC (n - 1) δ q < qLaguerreBoundB n δ q ∧
      qLaguerreBoundB n δ q < monicQLaguerreZero n δ q ⟨0, by omega⟩ ∧
      monicQLaguerreZero n δ q ⟨0, by omega⟩ < qLaguerreBoundA (n : ℝ) δ q ∧
      qLaguerreBoundA (n : ℝ) δ q < 0 := by
  have hn2 : 2 ≤ n := by omega
  have hδ₀ : -2 < δ := by rcases hδ with rfl | rfl <;> norm_num
  have hδ₁ : δ < -1 := by rcases hδ with rfl | rfl <;> norm_num
  have hq₀ : 0 < q := by rcases hq with rfl | rfl <;> norm_num
  have hq₁ : q < 1 := by rcases hq with rfl | rfl <;> norm_num
  exact monicQLaguerre_s4t1 hn2 hδ₀ hδ₁ hq₀ hq₁

/-- Explicit twelve-row conjunction of `-c_{n - 1} < B_n < z_{1, n} < A_n < 0` across all twelve
tabulated `(q, n, δ)` parameter triples. -/
theorem monicQLaguerre_table1 :
    (-qLaguerreParamC 1 (-11 / 10) (23 / 100) < qLaguerreBoundB 2 (-11 / 10) (23 / 100) ∧
      qLaguerreBoundB 2 (-11 / 10) (23 / 100) <
        monicQLaguerreZero 2 (-11 / 10) (23 / 100) ⟨0, by omega⟩ ∧
      monicQLaguerreZero 2 (-11 / 10) (23 / 100) ⟨0, by omega⟩ <
        qLaguerreBoundA 2 (-11 / 10) (23 / 100) ∧
      qLaguerreBoundA 2 (-11 / 10) (23 / 100) < 0) ∧
    (-qLaguerreParamC 1 (-181 / 100) (23 / 100) < qLaguerreBoundB 2 (-181 / 100) (23 / 100) ∧
      qLaguerreBoundB 2 (-181 / 100) (23 / 100) <
        monicQLaguerreZero 2 (-181 / 100) (23 / 100) ⟨0, by omega⟩ ∧
      monicQLaguerreZero 2 (-181 / 100) (23 / 100) ⟨0, by omega⟩ <
        qLaguerreBoundA 2 (-181 / 100) (23 / 100) ∧
      qLaguerreBoundA 2 (-181 / 100) (23 / 100) < 0) ∧
    (-qLaguerreParamC 6 (-11 / 10) (23 / 100) < qLaguerreBoundB 7 (-11 / 10) (23 / 100) ∧
      qLaguerreBoundB 7 (-11 / 10) (23 / 100) <
        monicQLaguerreZero 7 (-11 / 10) (23 / 100) ⟨0, by omega⟩ ∧
      monicQLaguerreZero 7 (-11 / 10) (23 / 100) ⟨0, by omega⟩ <
        qLaguerreBoundA 7 (-11 / 10) (23 / 100) ∧
      qLaguerreBoundA 7 (-11 / 10) (23 / 100) < 0) ∧
    (-qLaguerreParamC 6 (-181 / 100) (23 / 100) < qLaguerreBoundB 7 (-181 / 100) (23 / 100) ∧
      qLaguerreBoundB 7 (-181 / 100) (23 / 100) <
        monicQLaguerreZero 7 (-181 / 100) (23 / 100) ⟨0, by omega⟩ ∧
      monicQLaguerreZero 7 (-181 / 100) (23 / 100) ⟨0, by omega⟩ <
        qLaguerreBoundA 7 (-181 / 100) (23 / 100) ∧
      qLaguerreBoundA 7 (-181 / 100) (23 / 100) < 0) ∧
    (-qLaguerreParamC 11 (-11 / 10) (23 / 100) < qLaguerreBoundB 12 (-11 / 10) (23 / 100) ∧
      qLaguerreBoundB 12 (-11 / 10) (23 / 100) <
        monicQLaguerreZero 12 (-11 / 10) (23 / 100) ⟨0, by omega⟩ ∧
      monicQLaguerreZero 12 (-11 / 10) (23 / 100) ⟨0, by omega⟩ <
        qLaguerreBoundA 12 (-11 / 10) (23 / 100) ∧
      qLaguerreBoundA 12 (-11 / 10) (23 / 100) < 0) ∧
    (-qLaguerreParamC 11 (-181 / 100) (23 / 100) < qLaguerreBoundB 12 (-181 / 100) (23 / 100) ∧
      qLaguerreBoundB 12 (-181 / 100) (23 / 100) <
        monicQLaguerreZero 12 (-181 / 100) (23 / 100) ⟨0, by omega⟩ ∧
      monicQLaguerreZero 12 (-181 / 100) (23 / 100) ⟨0, by omega⟩ <
        qLaguerreBoundA 12 (-181 / 100) (23 / 100) ∧
      qLaguerreBoundA 12 (-181 / 100) (23 / 100) < 0) ∧
    (-qLaguerreParamC 1 (-11 / 10) (89 / 100) < qLaguerreBoundB 2 (-11 / 10) (89 / 100) ∧
      qLaguerreBoundB 2 (-11 / 10) (89 / 100) <
        monicQLaguerreZero 2 (-11 / 10) (89 / 100) ⟨0, by omega⟩ ∧
      monicQLaguerreZero 2 (-11 / 10) (89 / 100) ⟨0, by omega⟩ <
        qLaguerreBoundA 2 (-11 / 10) (89 / 100) ∧
      qLaguerreBoundA 2 (-11 / 10) (89 / 100) < 0) ∧
    (-qLaguerreParamC 1 (-181 / 100) (89 / 100) < qLaguerreBoundB 2 (-181 / 100) (89 / 100) ∧
      qLaguerreBoundB 2 (-181 / 100) (89 / 100) <
        monicQLaguerreZero 2 (-181 / 100) (89 / 100) ⟨0, by omega⟩ ∧
      monicQLaguerreZero 2 (-181 / 100) (89 / 100) ⟨0, by omega⟩ <
        qLaguerreBoundA 2 (-181 / 100) (89 / 100) ∧
      qLaguerreBoundA 2 (-181 / 100) (89 / 100) < 0) ∧
    (-qLaguerreParamC 6 (-11 / 10) (89 / 100) < qLaguerreBoundB 7 (-11 / 10) (89 / 100) ∧
      qLaguerreBoundB 7 (-11 / 10) (89 / 100) <
        monicQLaguerreZero 7 (-11 / 10) (89 / 100) ⟨0, by omega⟩ ∧
      monicQLaguerreZero 7 (-11 / 10) (89 / 100) ⟨0, by omega⟩ <
        qLaguerreBoundA 7 (-11 / 10) (89 / 100) ∧
      qLaguerreBoundA 7 (-11 / 10) (89 / 100) < 0) ∧
    (-qLaguerreParamC 6 (-181 / 100) (89 / 100) < qLaguerreBoundB 7 (-181 / 100) (89 / 100) ∧
      qLaguerreBoundB 7 (-181 / 100) (89 / 100) <
        monicQLaguerreZero 7 (-181 / 100) (89 / 100) ⟨0, by omega⟩ ∧
      monicQLaguerreZero 7 (-181 / 100) (89 / 100) ⟨0, by omega⟩ <
        qLaguerreBoundA 7 (-181 / 100) (89 / 100) ∧
      qLaguerreBoundA 7 (-181 / 100) (89 / 100) < 0) ∧
    (-qLaguerreParamC 11 (-11 / 10) (89 / 100) < qLaguerreBoundB 12 (-11 / 10) (89 / 100) ∧
      qLaguerreBoundB 12 (-11 / 10) (89 / 100) <
        monicQLaguerreZero 12 (-11 / 10) (89 / 100) ⟨0, by omega⟩ ∧
      monicQLaguerreZero 12 (-11 / 10) (89 / 100) ⟨0, by omega⟩ <
        qLaguerreBoundA 12 (-11 / 10) (89 / 100) ∧
      qLaguerreBoundA 12 (-11 / 10) (89 / 100) < 0) ∧
    (-qLaguerreParamC 11 (-181 / 100) (89 / 100) < qLaguerreBoundB 12 (-181 / 100) (89 / 100) ∧
      qLaguerreBoundB 12 (-181 / 100) (89 / 100) <
        monicQLaguerreZero 12 (-181 / 100) (89 / 100) ⟨0, by omega⟩ ∧
      monicQLaguerreZero 12 (-181 / 100) (89 / 100) ⟨0, by omega⟩ <
        qLaguerreBoundA 12 (-181 / 100) (89 / 100) ∧
      qLaguerreBoundA 12 (-181 / 100) (89 / 100) < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using monicQLaguerre_s4t1_table1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  · simpa using monicQLaguerre_s4t1_table1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
  · simpa using monicQLaguerre_s4t1_table1 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl)
  · simpa using monicQLaguerre_s4t1_table1 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr rfl)
  · simpa using monicQLaguerre_s4t1_table1 (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inl rfl)
  · simpa using monicQLaguerre_s4t1_table1 (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr rfl)
  · simpa using monicQLaguerre_s4t1_table1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
  · simpa using monicQLaguerre_s4t1_table1 (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
  · simpa using monicQLaguerre_s4t1_table1 (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl)
  · simpa using monicQLaguerre_s4t1_table1 (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inr rfl)
  · simpa using monicQLaguerre_s4t1_table1 (Or.inr rfl) (Or.inr (Or.inr rfl)) (Or.inl rfl)
  · simpa using monicQLaguerre_s4t1_table1 (Or.inr rfl) (Or.inr (Or.inr rfl)) (Or.inr rfl)

end Papers.arxiv_2108_07517

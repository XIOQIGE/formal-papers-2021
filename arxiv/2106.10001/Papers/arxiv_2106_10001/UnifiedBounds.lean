module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li and Lu Yan,
"The reciprocals of tails of the alternating Riemann zeta function",
arXiv:2106.10001v1, https://arxiv.org/abs/2106.10001. Original paper copyright
(c) 2021 Zhonghua Li and Lu Yan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.NumberTheory.LSeries.DirichletEta.Tail
public import Papers.arxiv_2106_10001.Defs

import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2106_10001.PolyBounds
import Papers.arxiv_2106_10001.Inequalities

/-!
# Unified Telescoping Polynomial Bounds and Threshold Analysis for Dirichlet Eta Tails

Formalization of the real-axis reciprocal compatibility (`main.tex` lines 114–115) and
Theorem 3.1 (``, ``, ``, lines 405–451) of
Zhonghua Li and Lu Yan, *The reciprocals of tails of the alternating Riemann zeta function*
(`arXiv:2106.10001v1`, `main.tex`), under standard Lean axioms.

## Main declarations

- **Complex-to-real reciprocal compatibility**:
  - `Papers.arxiv_2106_10001.inv_dirichletEtaTail_ofReal_re`,
    `Papers.arxiv_2106_10001.inv_dirichletEtaTail_ofReal_im`.
- **Automatic denominator sign, signed divergence, and unified polynomial tail enclosure**:
  - `Papers.arxiv_2106_10001.even_poly_lt_neg_one_of_telescoping`,
    `Papers.arxiv_2106_10001.tendsto_even_poly_atBot_of_telescoping`,
    `Papers.arxiv_2106_10001.not_tendsto_atTop_of_even_telescoping`,
  - `Papers.arxiv_2106_10001.odd_poly_pos_of_telescoping`,
    `Papers.arxiv_2106_10001.tendsto_odd_poly_atTop_of_telescoping`,
  - `Papers.arxiv_2106_10001.dirichletEtaRealTail_even_bounds_of_poly`,
    `Papers.arxiv_2106_10001.dirichletEtaRealTail_odd_bounds_of_poly`,
    `Papers.arxiv_2106_10001.dirichletEtaRealTail_bounds_of_poly`,
    `Papers.arxiv_2106_10001.dirichletEtaRealTail_bounds_of_poly_signed`,
    `Papers.arxiv_2106_10001.dirichletEtaRealTail_bounds_of_poly_nonvacuous`.
- **Threshold discrepancy witness for Theorem 3.1(iii)**:
  - `Papers.arxiv_2106_10001.one_div_thirty_eight_lt_dirichletEtaRealTail_three_three`,
    `Papers.arxiv_2106_10001.counterexample_bounds_of_poly_k_even_typo`,
    `Papers.arxiv_2106_10001.not_forall_odd_bounds_of_k_even_threshold`.
-/

public section

open Complex Filter Finset PaperLib.DirichletEta Polynomial
open scoped Polynomial Topology

namespace Papers.arxiv_2106_10001

/-! ### Complex-to-real reciprocal compatibility along $(0, \infty)$ -/

/-- For every integer $n \ge 1$ and positive real number $s > 0$, the real part of the reciprocal
of the complex tail `dirichletEtaTail n s` equals `(dirichletEtaRealTail n s)⁻¹`. -/
theorem inv_dirichletEtaTail_ofReal_re {n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hs : 0 < s) :
    ((dirichletEtaTail n (s : ℂ))⁻¹).re = (dirichletEtaRealTail n s)⁻¹ := by
  rw [dirichletEtaTail_ofReal hn hs, ← Complex.ofReal_inv, Complex.ofReal_re]

/-- For every integer $n \ge 1$ and positive real number $s > 0$, the imaginary part of the
reciprocal of the complex tail `dirichletEtaTail n s` vanishes. -/
theorem inv_dirichletEtaTail_ofReal_im {n : ℕ} {s : ℝ} (hn : 1 ≤ n) (hs : 0 < s) :
    ((dirichletEtaTail n (s : ℂ))⁻¹).im = 0 := by
  rw [dirichletEtaTail_ofReal hn hs, ← Complex.ofReal_inv, Complex.ofReal_im]

/-! ### Automatic denominator signs, signed divergence, and unified polynomial tail bounds -/

private lemma tendsto_one_div_add_zero_of_tendsto_abs_atTop {F : ℕ → ℝ}
    (hF : Tendsto (fun k : ℕ ↦ |F k|) atTop atTop) (c : ℝ) :
    Tendsto (fun k : ℕ ↦ 1 / (F k + c)) atTop (𝓝 0) := by
  have habs_add : Tendsto (fun k : ℕ ↦ |F k + c|) atTop atTop := by
    refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) (tendsto_atTop_add_const_right atTop (-|c|) hF)
    have htri := abs_sub_abs_le_abs_sub (F k) (-c)
    simpa [sub_neg_eq_add] using htri
  have hinv : Tendsto (fun k : ℕ ↦ |F k + c|⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp habs_add
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine hinv.congr fun k ↦ ?_
  rw [Real.norm_eq_abs, one_div, abs_inv]

private lemma tendsto_one_div_zero_of_tendsto_abs_atTop {F : ℕ → ℝ}
    (hF : Tendsto (fun k : ℕ ↦ |F k|) atTop atTop) :
    Tendsto (fun k : ℕ ↦ 1 / F k) atTop (𝓝 0) := by
  simpa only [add_zero] using tendsto_one_div_add_zero_of_tendsto_abs_atTop hF 0

private lemma even_pair_pow_neg {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s < 0 := by
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbase : 0 < 2 * (k : ℝ) := by linarith
  have hlt : (2 * (k : ℝ)) ^ s < (2 * (k : ℝ) + 1) ^ s :=
    pow_lt_pow_left₀ (by linarith) hbase.le (by omega)
  have hdiv : 1 / (2 * (k : ℝ) + 1) ^ s < 1 / (2 * (k : ℝ)) ^ s :=
    one_div_lt_one_div_of_lt (pow_pos hbase s) hlt
  rw [neg_div]
  linarith

private lemma odd_pair_pow_pos {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) :
    0 < 1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s := by
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hbase : 0 < 2 * (k : ℝ) - 1 := by linarith
  have hlt : (2 * (k : ℝ) - 1) ^ s < (2 * (k : ℝ)) ^ s :=
    pow_lt_pow_left₀ (by linarith) hbase.le (by omega)
  have hdiv : 1 / (2 * (k : ℝ)) ^ s < 1 / (2 * (k : ℝ) - 1) ^ s :=
    one_div_lt_one_div_of_lt (pow_pos hbase s) hlt
  linarith

/-- If $s \ge 1$, $k_{\mathrm{even}} \ge 1$, $f_s \in \mathbb{Q}[X]$ satisfies
$|f_s(k)| \to \infty$ as $k \to \infty$, and
$\frac{1}{f_s(k)+1} - \frac{1}{f_s(k+1)+1} < -\frac{1}{(2k)^s} + \frac{1}{(2k+1)^s}$ holds for
every $k \ge k_{\mathrm{even}}$, then $f_s(k) < -1$ for every $k \ge k_{\mathrm{even}}$ (so
neither $f_s(k)$ nor $f_s(k) + 1$ vanishes). -/
theorem even_poly_lt_neg_one_of_telescoping {s : ℕ} (hs : 1 ≤ s) {f_s : ℚ[X]}
    {k_even : ℕ} (hk_even : 1 ≤ k_even)
    (hf_lim : Tendsto (fun k : ℕ ↦ |(↑(f_s.eval (k : ℚ)) : ℝ)|) atTop atTop)
    (hf_lo : ∀ k : ℕ, k_even ≤ k →
      1 / ((↑(f_s.eval (k : ℚ)) : ℝ) + 1) -
          1 / ((↑(f_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
        -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s)
    {k : ℕ} (hk : k_even ≤ k) :
    (↑(f_s.eval (k : ℚ)) : ℝ) < -1 := by
  let u : ℕ → ℝ := fun j ↦ 1 / ((↑(f_s.eval (j : ℚ)) : ℝ) + 1)
  have hu_zero : Tendsto u atTop (𝓝 0) :=
    tendsto_one_div_add_zero_of_tendsto_abs_atTop hf_lim 1
  have hu_step : ∀ j : ℕ, k_even ≤ j → u j < u (j + 1) := by
    intro j hj
    have h1 := hf_lo j hj
    have h2 := even_pair_pow_neg hs (hk_even.trans hj)
    change u j - u (j + 1) < _ at h1
    linarith
  have hu_mono : ∀ m : ℕ, u (k + 1) ≤ u (m + (k + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_add]
      exact ih.trans (hu_step (m + (k + 1)) (by omega)).le
  have hu_le_zero : u (k + 1) ≤ 0 :=
    ge_of_tendsto (hu_zero.comp (tendsto_add_atTop_nat (k + 1))) (Eventually.of_forall hu_mono)
  have hu_neg : u k < 0 := (hu_step k hk).trans_le hu_le_zero
  rw [show u k = ((↑(f_s.eval (k : ℚ)) : ℝ) + 1)⁻¹ from one_div _, inv_lt_zero] at hu_neg
  linarith

/-- Under the hypotheses of `even_poly_lt_neg_one_of_telescoping`, the polynomial sequence
$k \mapsto f_s(k)$ diverges to $-\infty$ as $k \to \infty$. -/
theorem tendsto_even_poly_atBot_of_telescoping {s : ℕ} (hs : 1 ≤ s) {f_s : ℚ[X]}
    {k_even : ℕ} (hk_even : 1 ≤ k_even)
    (hf_lim : Tendsto (fun k : ℕ ↦ |(↑(f_s.eval (k : ℚ)) : ℝ)|) atTop atTop)
    (hf_lo : ∀ k : ℕ, k_even ≤ k →
      1 / ((↑(f_s.eval (k : ℚ)) : ℝ) + 1) -
          1 / ((↑(f_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
        -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s) :
    Tendsto (fun k : ℕ ↦ (↑(f_s.eval (k : ℚ)) : ℝ)) atTop atBot := by
  have hneg_top : Tendsto (fun k : ℕ ↦ -(↑(f_s.eval (k : ℚ)) : ℝ)) atTop atTop := by
    refine hf_lim.congr' ?_
    filter_upwards [eventually_ge_atTop k_even] with k hk
    have hlt := even_poly_lt_neg_one_of_telescoping hs hk_even hf_lim hf_lo hk
    exact abs_of_neg (by linarith)
  exact (tendsto_neg_atTop_atBot.comp hneg_top).congr fun _ ↦ neg_neg _

/-- No rational polynomial $f_s \in \mathbb{Q}[X]$ can simultaneously diverge to $+\infty$ along
$\mathbb{N}$ and satisfy the even-pair telescoping bounds for $s \ge 1$ and
$k \ge k_{\mathrm{even}} \ge 1$. -/
theorem not_tendsto_atTop_of_even_telescoping {s : ℕ} (hs : 1 ≤ s) {f_s : ℚ[X]}
    {k_even : ℕ} (hk_even : 1 ≤ k_even)
    (hf_step : ∀ k : ℕ, k_even ≤ k →
      1 / ((↑(f_s.eval (k : ℚ)) : ℝ) + 1) -
          1 / ((↑(f_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
        -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s ∧
      -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s <
        1 / (↑(f_s.eval (k : ℚ)) : ℝ) - 1 / (↑(f_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) :
    ¬ Tendsto (fun k : ℕ ↦ (↑(f_s.eval (k : ℚ)) : ℝ)) atTop atTop := by
  intro hf_top
  have hf_abs : Tendsto (fun k : ℕ ↦ |(↑(f_s.eval (k : ℚ)) : ℝ)|) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_abs_self _) hf_top
  obtain ⟨k, hk, hk_pos⟩ :=
    ((eventually_ge_atTop k_even).and (hf_top.eventually_gt_atTop 0)).exists
  have hk_neg := even_poly_lt_neg_one_of_telescoping hs hk_even hf_abs
    (fun j hj ↦ (hf_step j hj).1) hk
  linarith

/-- If $s \ge 1$, $k_{\mathrm{odd}} \ge 1$, $g_s \in \mathbb{Q}[X]$ satisfies
$|g_s(k)| \to \infty$ as $k \to \infty$, and
$\frac{1}{(2k-1)^s} - \frac{1}{(2k)^s} < \frac{1}{g_s(k)} - \frac{1}{g_s(k+1)}$ holds for every
$k \ge k_{\mathrm{odd}}$, then $0 < g_s(k)$ for every $k \ge k_{\mathrm{odd}}$ (so neither
$g_s(k)$ nor $g_s(k) + 1$ vanishes). -/
theorem odd_poly_pos_of_telescoping {s : ℕ} (hs : 1 ≤ s) {g_s : ℚ[X]}
    {k_odd : ℕ} (hk_odd : 1 ≤ k_odd)
    (hg_lim : Tendsto (fun k : ℕ ↦ |(↑(g_s.eval (k : ℚ)) : ℝ)|) atTop atTop)
    (hg_hi : ∀ k : ℕ, k_odd ≤ k →
      1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s <
        1 / (↑(g_s.eval (k : ℚ)) : ℝ) - 1 / (↑(g_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ))
    {k : ℕ} (hk : k_odd ≤ k) :
    0 < (↑(g_s.eval (k : ℚ)) : ℝ) := by
  let v : ℕ → ℝ := fun j ↦ 1 / (↑(g_s.eval (j : ℚ)) : ℝ)
  have hv_zero : Tendsto v atTop (𝓝 0) :=
    tendsto_one_div_zero_of_tendsto_abs_atTop hg_lim
  have hv_step : ∀ j : ℕ, k_odd ≤ j → v (j + 1) < v j := by
    intro j hj
    have h1 := hg_hi j hj
    have h2 := odd_pair_pow_pos hs (hk_odd.trans hj)
    change _ < v j - v (j + 1) at h1
    linarith
  have hv_anti : ∀ m : ℕ, v (m + (k + 1)) ≤ v (k + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_add]
      exact (hv_step (m + (k + 1)) (by omega)).le.trans ih
  have hv_nonneg : 0 ≤ v (k + 1) :=
    le_of_tendsto (hv_zero.comp (tendsto_add_atTop_nat (k + 1))) (Eventually.of_forall hv_anti)
  have hv_pos : 0 < v k := hv_nonneg.trans_lt (hv_step k hk)
  rwa [show v k = ((↑(g_s.eval (k : ℚ)) : ℝ))⁻¹ from one_div _, inv_pos] at hv_pos

/-- Under the hypotheses of `odd_poly_pos_of_telescoping`, the polynomial sequence
$k \mapsto g_s(k)$ diverges to $+\infty$ as $k \to \infty$. -/
theorem tendsto_odd_poly_atTop_of_telescoping {s : ℕ} (hs : 1 ≤ s) {g_s : ℚ[X]}
    {k_odd : ℕ} (hk_odd : 1 ≤ k_odd)
    (hg_lim : Tendsto (fun k : ℕ ↦ |(↑(g_s.eval (k : ℚ)) : ℝ)|) atTop atTop)
    (hg_hi : ∀ k : ℕ, k_odd ≤ k →
      1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s <
        1 / (↑(g_s.eval (k : ℚ)) : ℝ) - 1 / (↑(g_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) :
    Tendsto (fun k : ℕ ↦ (↑(g_s.eval (k : ℚ)) : ℝ)) atTop atTop := by
  refine hg_lim.congr' ?_
  filter_upwards [eventually_ge_atTop k_odd] with k hk
  exact abs_of_pos (odd_poly_pos_of_telescoping hs hk_odd hg_lim hg_hi hk)

/-- Even-index rational polynomial enclosure for `dirichletEtaRealTail`: if $s \ge 1$,
$k_{\mathrm{even}} \ge 1$, $|f_s(k)| \to \infty$, and $f_s$ satisfies the even-pair telescoping
double inequality for all $k \ge k_{\mathrm{even}}$, then every even $n \ge 2k_{\mathrm{even}}$
satisfies $\frac{1}{f_s(n/2) + 1} < \eta_n(s) < \frac{1}{f_s(n/2)}$. -/
theorem dirichletEtaRealTail_even_bounds_of_poly {s : ℕ} (hs : 1 ≤ s) {f_s : ℚ[X]}
    {k_even : ℕ} (hk_even : 1 ≤ k_even)
    (hf_lim : Tendsto (fun k : ℕ ↦ |(↑(f_s.eval (k : ℚ)) : ℝ)|) atTop atTop)
    (hf_step : ∀ k : ℕ, k_even ≤ k →
      1 / ((↑(f_s.eval (k : ℚ)) : ℝ) + 1) -
          1 / ((↑(f_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
        -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s ∧
      -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s <
        1 / (↑(f_s.eval (k : ℚ)) : ℝ) - 1 / (↑(f_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ))
    {n : ℕ} (heven : Even n) (hn : 2 * k_even ≤ n) :
    1 / ((↑(f_s.eval ((n : ℚ) / 2)) : ℝ) + 1) < dirichletEtaRealTail n (s : ℝ) ∧
      dirichletEtaRealTail n (s : ℝ) < 1 / (↑(f_s.eval ((n : ℚ) / 2)) : ℝ) := by
  obtain ⟨m, rfl⟩ := heven
  rw [← two_mul] at hn ⊢
  have hm_ge : k_even ≤ m := by omega
  have hm : 1 ≤ m := hk_even.trans hm_ge
  have hdiv : ((2 * m : ℕ) : ℚ) / 2 = (m : ℚ) := by push_cast; ring
  rw [hdiv, dirichletEtaRealTail_two_mul_natCast_eq_tsum hm hs]
  have hsum := summable_evenPair_nat_dirichletEtaRealTail hm hs
  have hshift : Tendsto (fun j : ℕ ↦ m + j) atTop atTop :=
    (tendsto_add_atTop_nat m).congr fun j ↦ add_comm j m
  have hlo_zero :
      Tendsto (fun j : ℕ ↦ 1 / ((↑(f_s.eval ((m + j : ℕ) : ℚ)) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_zero_of_tendsto_abs_atTop hf_lim 1).comp hshift
  have hhi_zero :
      Tendsto (fun j : ℕ ↦ 1 / (↑(f_s.eval ((m + j : ℕ) : ℚ)) : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_zero_of_tendsto_abs_atTop hf_lim).comp hshift
  refine ⟨?_, ?_⟩
  · simpa only [Nat.add_zero] using
      lt_tsum_of_tendsto_zero_of_sub_lt hsum hlo_zero fun j ↦ by
        have h := (hf_step (m + j) (by omega)).1
        rw [neg_div] at h
        simpa only [show m + (j + 1) = m + j + 1 by omega] using h
  · simpa only [Nat.add_zero] using
      tsum_lt_of_tendsto_zero_of_lt_sub hsum hhi_zero fun j ↦ by
        have h := (hf_step (m + j) (by omega)).2
        rw [neg_div] at h
        simpa only [show m + (j + 1) = m + j + 1 by omega] using h

/-- Odd-index rational polynomial enclosure for `dirichletEtaRealTail`: if $s \ge 1$,
$k_{\mathrm{odd}} \ge 1$, $|g_s(k)| \to \infty$, and $g_s$ satisfies the odd-pair telescoping
double inequality for all $k \ge k_{\mathrm{odd}}$, then every odd $n \ge 2k_{\mathrm{odd}} - 1$
satisfies $\frac{1}{g_s((n+1)/2) + 1} < \eta_n(s) < \frac{1}{g_s((n+1)/2)}$. -/
theorem dirichletEtaRealTail_odd_bounds_of_poly {s : ℕ} (hs : 1 ≤ s) {g_s : ℚ[X]}
    {k_odd : ℕ} (hk_odd : 1 ≤ k_odd)
    (hg_lim : Tendsto (fun k : ℕ ↦ |(↑(g_s.eval (k : ℚ)) : ℝ)|) atTop atTop)
    (hg_step : ∀ k : ℕ, k_odd ≤ k →
      1 / ((↑(g_s.eval (k : ℚ)) : ℝ) + 1) -
          1 / ((↑(g_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
        1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s ∧
      1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s <
        1 / (↑(g_s.eval (k : ℚ)) : ℝ) - 1 / (↑(g_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ))
    {n : ℕ} (hodd : Odd n) (hn : 2 * k_odd - 1 ≤ n) :
    1 / ((↑(g_s.eval (((n : ℚ) + 1) / 2)) : ℝ) + 1) < dirichletEtaRealTail n (s : ℝ) ∧
      dirichletEtaRealTail n (s : ℝ) < 1 / (↑(g_s.eval (((n : ℚ) + 1) / 2)) : ℝ) := by
  obtain ⟨r, rfl⟩ := hodd
  let m : ℕ := r + 1
  have hm_ge : k_odd ≤ m := by omega
  have hm : 1 ≤ m := hk_odd.trans hm_ge
  have hn_eq : 2 * r + 1 = 2 * m - 1 := by omega
  have hdiv : (((2 * r + 1 : ℕ) : ℚ) + 1) / 2 = (m : ℚ) := by simp only [m]; push_cast; ring
  rw [hdiv, hn_eq, dirichletEtaRealTail_two_mul_sub_one_natCast_eq_tsum hm hs]
  have hsum := summable_oddPair_nat_dirichletEtaRealTail hm hs
  have hshift : Tendsto (fun j : ℕ ↦ m + j) atTop atTop :=
    (tendsto_add_atTop_nat m).congr fun j ↦ add_comm j m
  have hlo_zero :
      Tendsto (fun j : ℕ ↦ 1 / ((↑(g_s.eval ((m + j : ℕ) : ℚ)) : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_zero_of_tendsto_abs_atTop hg_lim 1).comp hshift
  have hhi_zero :
      Tendsto (fun j : ℕ ↦ 1 / (↑(g_s.eval ((m + j : ℕ) : ℚ)) : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_zero_of_tendsto_abs_atTop hg_lim).comp hshift
  refine ⟨?_, ?_⟩
  · simpa only [Nat.add_zero] using
      lt_tsum_of_tendsto_zero_of_sub_lt hsum hlo_zero fun j ↦ by
        simpa only [show m + (j + 1) = m + j + 1 by omega] using (hg_step (m + j) (by omega)).1
  · simpa only [Nat.add_zero] using
      tsum_lt_of_tendsto_zero_of_lt_sub hsum hhi_zero fun j ↦ by
        simpa only [show m + (j + 1) = m + j + 1 by omega] using (hg_step (m + j) (by omega)).2

/-- Unified rational polynomial enclosure for `dirichletEtaRealTail` (Theorem 3.1,
``, repaired with threshold `k_odd ≤ k`): for any integer $s \ge 1$,
polynomials $f_s, g_s \in \mathbb{Q}[X]$ with $|f_s(k)| \to \infty$ and $|g_s(k)| \to \infty$, and
thresholds $k_{\mathrm{even}}, k_{\mathrm{odd}} \ge 1$ on which $f_s$ and $g_s$ satisfy the even-
and odd-pair telescoping double inequalities respectively, one has
$\frac{1}{f_s(n/2) + 1} < \eta_n(s) < \frac{1}{f_s(n/2)}$ for every even $n \ge 2k_{\mathrm{even}}$
and $\frac{1}{g_s((n+1)/2) + 1} < \eta_n(s) < \frac{1}{g_s((n+1)/2)}$ for every odd
$n \ge 2k_{\mathrm{odd}} - 1$. -/
theorem dirichletEtaRealTail_bounds_of_poly {s : ℕ} (hs : 1 ≤ s) {f_s g_s : ℚ[X]}
    {k_even k_odd : ℕ} (hk_even : 1 ≤ k_even) (hk_odd : 1 ≤ k_odd)
    (hf_lim : Tendsto (fun k : ℕ ↦ |(↑(f_s.eval (k : ℚ)) : ℝ)|) atTop atTop)
    (hg_lim : Tendsto (fun k : ℕ ↦ |(↑(g_s.eval (k : ℚ)) : ℝ)|) atTop atTop)
    (hf_step : ∀ k : ℕ, k_even ≤ k →
      1 / ((↑(f_s.eval (k : ℚ)) : ℝ) + 1) -
          1 / ((↑(f_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
        -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s ∧
      -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s <
        1 / (↑(f_s.eval (k : ℚ)) : ℝ) - 1 / (↑(f_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ))
    (hg_step : ∀ k : ℕ, k_odd ≤ k →
      1 / ((↑(g_s.eval (k : ℚ)) : ℝ) + 1) -
          1 / ((↑(g_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
        1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s ∧
      1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s <
        1 / (↑(g_s.eval (k : ℚ)) : ℝ) - 1 / (↑(g_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) :
    (∀ n : ℕ, Even n → 2 * k_even ≤ n →
      1 / ((↑(f_s.eval ((n : ℚ) / 2)) : ℝ) + 1) < dirichletEtaRealTail n (s : ℝ) ∧
        dirichletEtaRealTail n (s : ℝ) < 1 / (↑(f_s.eval ((n : ℚ) / 2)) : ℝ)) ∧
    (∀ n : ℕ, Odd n → 2 * k_odd - 1 ≤ n →
      1 / ((↑(g_s.eval (((n : ℚ) + 1) / 2)) : ℝ) + 1) < dirichletEtaRealTail n (s : ℝ) ∧
        dirichletEtaRealTail n (s : ℝ) < 1 / (↑(g_s.eval (((n : ℚ) + 1) / 2)) : ℝ)) :=
  ⟨fun _ heven hn ↦ dirichletEtaRealTail_even_bounds_of_poly hs hk_even hf_lim hf_step heven hn,
    fun _ hodd hn ↦ dirichletEtaRealTail_odd_bounds_of_poly hs hk_odd hg_lim hg_step hodd hn⟩

/-- Signed-limit variant of `dirichletEtaRealTail_bounds_of_poly`, taking $f_s(k) \to -\infty$ and
$g_s(k) \to +\infty$ directly. -/
theorem dirichletEtaRealTail_bounds_of_poly_signed {s : ℕ} (hs : 1 ≤ s) {f_s g_s : ℚ[X]}
    {k_even k_odd : ℕ} (hk_even : 1 ≤ k_even) (hk_odd : 1 ≤ k_odd)
    (hf_lim : Tendsto (fun k : ℕ ↦ (↑(f_s.eval (k : ℚ)) : ℝ)) atTop atBot)
    (hg_lim : Tendsto (fun k : ℕ ↦ (↑(g_s.eval (k : ℚ)) : ℝ)) atTop atTop)
    (hf_step : ∀ k : ℕ, k_even ≤ k →
      1 / ((↑(f_s.eval (k : ℚ)) : ℝ) + 1) -
          1 / ((↑(f_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
        -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s ∧
      -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s <
        1 / (↑(f_s.eval (k : ℚ)) : ℝ) - 1 / (↑(f_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ))
    (hg_step : ∀ k : ℕ, k_odd ≤ k →
      1 / ((↑(g_s.eval (k : ℚ)) : ℝ) + 1) -
          1 / ((↑(g_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
        1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s ∧
      1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s <
        1 / (↑(g_s.eval (k : ℚ)) : ℝ) - 1 / (↑(g_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) :
    (∀ n : ℕ, Even n → 2 * k_even ≤ n →
      1 / ((↑(f_s.eval ((n : ℚ) / 2)) : ℝ) + 1) < dirichletEtaRealTail n (s : ℝ) ∧
        dirichletEtaRealTail n (s : ℝ) < 1 / (↑(f_s.eval ((n : ℚ) / 2)) : ℝ)) ∧
    (∀ n : ℕ, Odd n → 2 * k_odd - 1 ≤ n →
      1 / ((↑(g_s.eval (((n : ℚ) + 1) / 2)) : ℝ) + 1) < dirichletEtaRealTail n (s : ℝ) ∧
        dirichletEtaRealTail n (s : ℝ) < 1 / (↑(g_s.eval (((n : ℚ) + 1) / 2)) : ℝ)) :=
  dirichletEtaRealTail_bounds_of_poly hs hk_even hk_odd
    (tendsto_atTop_mono (fun _ ↦ neg_le_abs _) (tendsto_neg_atBot_atTop.comp hf_lim))
    (tendsto_atTop_mono (fun _ ↦ le_abs_self _) hg_lim)
    hf_step hg_step

/-- Non-vacuity witness for `dirichletEtaRealTail_bounds_of_poly`: at $s = 3$, the cubic
polynomials `evenBoundPoly3` ($k_{\mathrm{even}} = 11$) and `oddBoundPoly3`
($k_{\mathrm{odd}} = 4$) satisfy every hypothesis of `dirichletEtaRealTail_bounds_of_poly`,
yielding the concrete rational enclosures $-\frac{1}{19941} < \eta_{22}(3) < -\frac{1}{19942}$
and $\frac{1}{569} < \eta_7(3) < \frac{1}{568}$. -/
theorem dirichletEtaRealTail_bounds_of_poly_nonvacuous :
    1 ≤ (3 : ℕ) ∧ 1 ≤ (11 : ℕ) ∧ 1 ≤ (4 : ℕ) ∧
    Tendsto (fun k : ℕ ↦ |(↑(evenBoundPoly3.eval (k : ℚ)) : ℝ)|) atTop atTop ∧
    Tendsto (fun k : ℕ ↦ |(↑(oddBoundPoly3.eval (k : ℚ)) : ℝ)|) atTop atTop ∧
    (∀ k : ℕ, 11 ≤ k →
      1 / ((↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) + 1) -
          1 / ((↑(evenBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
        -1 / (2 * (k : ℝ)) ^ 3 + 1 / (2 * (k : ℝ) + 1) ^ 3 ∧
      -1 / (2 * (k : ℝ)) ^ 3 + 1 / (2 * (k : ℝ) + 1) ^ 3 <
        1 / (↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) -
          1 / (↑(evenBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) ∧
    (∀ k : ℕ, 4 ≤ k →
      1 / ((↑(oddBoundPoly3.eval (k : ℚ)) : ℝ) + 1) -
          1 / ((↑(oddBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
        1 / (2 * (k : ℝ) - 1) ^ 3 - 1 / (2 * (k : ℝ)) ^ 3 ∧
      1 / (2 * (k : ℝ) - 1) ^ 3 - 1 / (2 * (k : ℝ)) ^ 3 <
        1 / (↑(oddBoundPoly3.eval (k : ℚ)) : ℝ) -
          1 / (↑(oddBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) ∧
    (-(1 : ℝ) / 19941 < dirichletEtaRealTail 22 3 ∧
      dirichletEtaRealTail 22 3 < -(1 : ℝ) / 19942) ∧
    ((1 : ℝ) / 569 < dirichletEtaRealTail 7 3 ∧
      dirichletEtaRealTail 7 3 < (1 : ℝ) / 568) := by
  have hmain := dirichletEtaRealTail_bounds_of_poly (s := 3) (by decide)
    (f_s := evenBoundPoly3) (g_s := oddBoundPoly3) (by decide) (by decide)
    tendsto_abs_evenBoundPoly3_atTop tendsto_abs_oddBoundPoly3_atTop
    (fun _ hk ↦ evenBoundPoly3_telescoping_bounds hk)
    (fun _ hk ↦ oddBoundPoly3_telescoping_bounds hk)
  refine ⟨by decide, by decide, by decide,
    tendsto_abs_evenBoundPoly3_atTop, tendsto_abs_oddBoundPoly3_atTop,
    fun _ hk ↦ evenBoundPoly3_telescoping_bounds hk,
    fun _ hk ↦ oddBoundPoly3_telescoping_bounds hk, ?_, ?_⟩
  · have h22 := hmain.1 22 ⟨11, rfl⟩ (by decide)
    have hlo : 1 / ((↑(evenBoundPoly3.eval ((22 : ℚ) / 2)) : ℝ) + 1) = -(1 : ℝ) / 19941 := by
      norm_num [evenBoundPoly3_eval]
    have hhi : 1 / (↑(evenBoundPoly3.eval ((22 : ℚ) / 2)) : ℝ) = -(1 : ℝ) / 19942 := by
      norm_num [evenBoundPoly3_eval]
    simpa only [Nat.cast_ofNat, hlo, hhi] using h22
  · have h7 := hmain.2 7 ⟨3, rfl⟩ (by decide)
    have hlo : 1 / ((↑(oddBoundPoly3.eval (((7 : ℚ) + 1) / 2)) : ℝ) + 1) = (1 : ℝ) / 569 := by
      norm_num [oddBoundPoly3_eval]
    have hhi : 1 / (↑(oddBoundPoly3.eval (((7 : ℚ) + 1) / 2)) : ℝ) = (1 : ℝ) / 568 := by
      norm_num [oddBoundPoly3_eval]
    simpa only [Nat.cast_ofNat, hlo, hhi] using h7

/-! ### Counterexample to the literal $k \ge k_{\mathrm{even}}$ threshold in the odd-pair step -/

/-- Explicit lower bound $\frac{1}{38} < \eta_3(3)$ obtained from the first six positive paired
terms of the odd-index series representation at $m = 2, s = 3$. -/
theorem one_div_thirty_eight_lt_dirichletEtaRealTail_three_three :
    (1 : ℝ) / 38 < dirichletEtaRealTail 3 3 := by
  have hm : 1 ≤ (2 : ℕ) := by decide
  have hs : 1 ≤ (3 : ℕ) := by decide
  have htsum := dirichletEtaRealTail_two_mul_sub_one_natCast_eq_tsum hm hs
  rw [show (2 : ℕ) * 2 - 1 = 3 by decide, show ((3 : ℕ) : ℝ) = 3 by norm_num] at htsum
  have hsum := summable_oddPair_nat_dirichletEtaRealTail hm hs
  have hsplit := hsum.sum_add_tsum_nat_add 6
  have htail_nonneg : 0 ≤ ∑' j : ℕ,
      (1 / (2 * ((2 + (j + 6) : ℕ) : ℝ) - 1) ^ 3 -
        1 / (2 * ((2 + (j + 6) : ℕ) : ℝ)) ^ 3) :=
    tsum_nonneg fun j ↦ (odd_pair_pow_pos hs (by omega : 1 ≤ 2 + (j + 6))).le
  have hfin : (1 : ℝ) / 38 < ∑ j ∈ Finset.range 6,
      (1 / (2 * ((2 + j : ℕ) : ℝ) - 1) ^ 3 - 1 / (2 * ((2 + j : ℕ) : ℝ)) ^ 3) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [htsum, ← hsplit]
  linarith

/-- Explicit counterexample showing that if the odd-pair telescoping hypothesis is only required
for $k \ge k_{\mathrm{even}}$ rather than $k \ge k_{\mathrm{odd}}$, then taking $s = 3$,
$f_3 = \text{evenBoundPoly3}$, $g_3 = \text{oddBoundPoly3}$, $k_{\mathrm{even}} = 11$, and
$k_{\mathrm{odd}} = 2$ satisfies all hypotheses with strictly nonzero denominators, yet fails the
upper bound $\eta_3(3) < \frac{1}{g_3((3+1)/2)} = \frac{1}{38}$ at the odd index $n = 3$. -/
theorem counterexample_bounds_of_poly_k_even_typo :
    1 ≤ (3 : ℕ) ∧ 1 ≤ (11 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧
    Tendsto (fun k : ℕ ↦ |(↑(evenBoundPoly3.eval (k : ℚ)) : ℝ)|) atTop atTop ∧
    Tendsto (fun k : ℕ ↦ |(↑(oddBoundPoly3.eval (k : ℚ)) : ℝ)|) atTop atTop ∧
    (∀ k : ℕ, 11 ≤ k →
      (↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) ≠ 0 ∧
        (↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) + 1 ≠ 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      (↑(oddBoundPoly3.eval (k : ℚ)) : ℝ) ≠ 0 ∧
        (↑(oddBoundPoly3.eval (k : ℚ)) : ℝ) + 1 ≠ 0) ∧
    (∀ k : ℕ, 11 ≤ k →
      1 / ((↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) + 1) -
          1 / ((↑(evenBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
        -1 / (2 * (k : ℝ)) ^ 3 + 1 / (2 * (k : ℝ) + 1) ^ 3 ∧
      -1 / (2 * (k : ℝ)) ^ 3 + 1 / (2 * (k : ℝ) + 1) ^ 3 <
        1 / (↑(evenBoundPoly3.eval (k : ℚ)) : ℝ) -
          1 / (↑(evenBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) ∧
    (∀ k : ℕ, 11 ≤ k →
      1 / ((↑(oddBoundPoly3.eval (k : ℚ)) : ℝ) + 1) -
          1 / ((↑(oddBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
        1 / (2 * (k : ℝ) - 1) ^ 3 - 1 / (2 * (k : ℝ)) ^ 3 ∧
      1 / (2 * (k : ℝ) - 1) ^ 3 - 1 / (2 * (k : ℝ)) ^ 3 <
        1 / (↑(oddBoundPoly3.eval (k : ℚ)) : ℝ) -
          1 / (↑(oddBoundPoly3.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) ∧
    Odd (3 : ℕ) ∧ 2 * 2 - 1 ≤ (3 : ℕ) ∧
    ¬ (dirichletEtaRealTail 3 (3 : ℝ) <
        1 / (↑(oddBoundPoly3.eval (((3 : ℚ) + 1) / 2)) : ℝ)) := by
  refine ⟨by decide, by decide, by decide,
    tendsto_abs_evenBoundPoly3_atTop, tendsto_abs_oddBoundPoly3_atTop, ?_, ?_,
    fun _ hk ↦ evenBoundPoly3_telescoping_bounds hk,
    fun _ hk ↦ oddBoundPoly3_telescoping_bounds (by omega),
    ⟨1, rfl⟩, by decide, ?_⟩
  · intro k hk
    have hlt := evenBoundPoly3_lt_neg_one hk
    exact ⟨by linarith, by linarith⟩
  · intro k hk
    have hpos := oddBoundPoly3_pos hk
    exact ⟨by linarith, by linarith⟩
  · have h38 : 1 / (↑(oddBoundPoly3.eval (((3 : ℚ) + 1) / 2)) : ℝ) = (1 : ℝ) / 38 := by
      norm_num [oddBoundPoly3_eval]
    rw [h38]
    exact not_lt_of_gt one_div_thirty_eight_lt_dirichletEtaRealTail_three_three

/-- Refutation of the universal polynomial enclosure implication when the odd-pair telescoping
condition is stated with threshold `k_even ≤ k` instead of `k_odd ≤ k`. -/
theorem not_forall_odd_bounds_of_k_even_threshold :
    ¬ (∀ (s : ℕ), 1 ≤ s → ∀ (f_s g_s : ℚ[X]) (k_even k_odd : ℕ),
      1 ≤ k_even → 1 ≤ k_odd →
      Tendsto (fun k : ℕ ↦ |(↑(f_s.eval (k : ℚ)) : ℝ)|) atTop atTop →
      Tendsto (fun k : ℕ ↦ |(↑(g_s.eval (k : ℚ)) : ℝ)|) atTop atTop →
      (∀ k : ℕ, k_even ≤ k →
        1 / ((↑(f_s.eval (k : ℚ)) : ℝ) + 1) -
            1 / ((↑(f_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
          -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s ∧
        -1 / (2 * (k : ℝ)) ^ s + 1 / (2 * (k : ℝ) + 1) ^ s <
          1 / (↑(f_s.eval (k : ℚ)) : ℝ) -
            1 / (↑(f_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) →
      (∀ k : ℕ, k_even ≤ k →
        1 / ((↑(g_s.eval (k : ℚ)) : ℝ) + 1) -
            1 / ((↑(g_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ) + 1) <
          1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s ∧
        1 / (2 * (k : ℝ) - 1) ^ s - 1 / (2 * (k : ℝ)) ^ s <
          1 / (↑(g_s.eval (k : ℚ)) : ℝ) -
            1 / (↑(g_s.eval ((k + 1 : ℕ) : ℚ)) : ℝ)) →
      (∀ n : ℕ, Even n → 2 * k_even ≤ n →
        1 / ((↑(f_s.eval ((n : ℚ) / 2)) : ℝ) + 1) < dirichletEtaRealTail n (s : ℝ) ∧
          dirichletEtaRealTail n (s : ℝ) < 1 / (↑(f_s.eval ((n : ℚ) / 2)) : ℝ)) ∧
      (∀ n : ℕ, Odd n → 2 * k_odd - 1 ≤ n →
        1 / ((↑(g_s.eval (((n : ℚ) + 1) / 2)) : ℝ) + 1) < dirichletEtaRealTail n (s : ℝ) ∧
          dirichletEtaRealTail n (s : ℝ) < 1 / (↑(g_s.eval (((n : ℚ) + 1) / 2)) : ℝ))) := by
  intro hall
  obtain ⟨hs, hk_even, hk_odd, hf_lim, hg_lim, _, _, hf_step, hg_step, hodd3, hn3, hnot⟩ :=
    counterexample_bounds_of_poly_k_even_typo
  exact hnot ((hall 3 hs evenBoundPoly3 oddBoundPoly3 11 2 hk_even hk_odd hf_lim hg_lim
    hf_step hg_step).2 3 hodd3 hn3).2

end Papers.arxiv_2106_10001

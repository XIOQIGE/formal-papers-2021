module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Brindle, "Proving dualities for
   qMZVs with connected sums", arXiv:2111.00058, https://arxiv.org/abs/2111.00058. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.NumberTheory.MultipleZeta.QMultipleZeta

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Connected Sums for $q$-Multiple Zeta Values

This module formalizes Section 3 (Definition of the connected sum, Remark `cs-rem`, and
Proposition `Boundary conditions`) of Benjamin Brindle's paper *Proving dualities for $q$MZVs with
connected sums* (`arXiv:2111.00058`):

1. **Connected sum** (`connectedSum`, `connectedSumTerm`, `connectedSumENNReal`):
   $$Z_q(\mathbf{k}; \boldsymbol{\ell}; x) =
     \sum_{\substack{m_1 > \dots > m_r > 0 \\ n_1 > \dots > n_s > 0}}
     \prod_{i=1}^r \frac{q^{m_i k_i}}{(1 - q^{m_i} x)(1 - q^{m_i})^{k_i}}
     \prod_{j=1}^s \frac{q^{n_j \ell_j}}{(1 - q^{n_j} x)(1 - q^{n_j})^{\ell_j}}
     \frac{q^{m_1 n_1} f_q(m_1; x) f_q(n_1; x)}{f_q(m_1 + n_1; x)},$$
   using `TauCeti.qPochhammer (q * x) q m` for $f_q(m; x) = \prod_{h=1}^m (1 - q^h x)$ and setting
   $m_1 = 0$ (resp. $n_1 = 0$) when $\mathbf{k} = \varnothing$ (resp. $\boldsymbol{\ell} =
   \varnothing$).
2. **Remark `cs-rem`**: symmetry in $\mathbf{k}, \boldsymbol{\ell}$, positivity and extended-real
   dichotomy (`connectedSumENNReal` in $(0, \infty]$), evaluation $Z_q(\mathbf{k}; \varnothing; 0) =
   \zeta_q^{\mathrm{SZ}}(\mathbf{k})$, and the limit $\lim_{x \to 1^-}
   Z_q(\mathbf{k}; \varnothing; x) = \zeta_q^{\mathrm{BZ}}(\mathbf{k} + \mathbf{1})$.
3. **Boundary conditions and joint summability**: summability of `connectedSumTerm q k [] x`
   for SZ-admissible $\mathbf{k}$, as well as summability whenever both $\mathbf{k}$ and
   $\boldsymbol{\ell}$ are nonempty (needed for the transport relations).

## Main declarations

- `Papers.arxiv_2111_00058.strictAntiHead`
- `Papers.arxiv_2111_00058.connectedSumTerm`, `Papers.arxiv_2111_00058.connectedSum`,
  `Papers.arxiv_2111_00058.connectedSumENNReal`
- `Papers.arxiv_2111_00058.connectedSum_comm`,
  `Papers.arxiv_2111_00058.connectedSumENNReal_pos`,
  `Papers.arxiv_2111_00058.connectedSumENNReal_lt_top_iff_summable`,
  `Papers.arxiv_2111_00058.connectedSum_nil_right_zero`,
  `Papers.arxiv_2111_00058.tendsto_connectedSum_nil_right_one`
- `Papers.arxiv_2111_00058.summable_connectedSumTerm_nil_right`,
  `Papers.arxiv_2111_00058.summable_connectedSumTerm_of_nonempty`,
  `Papers.arxiv_2111_00058.summable_connectedSumTerm`
-/

public section

namespace Papers.arxiv_2111_00058

open Filter Finset MultipleZeta TauCeti
open scoped Topology ENNReal

/-! ### Leading Index and Connected Sum Definitions -/

/-- Leading index $m_1$ of a strictly decreasing tuple $m_1 > \dots > m_r > m_{r+1} = 0$,
taking the boundary value `0` when $r = 0$. -/
def strictAntiHead : {r : ℕ} → {m : Fin r → ℕ // StrictAnti m} → ℕ
  | 0, _ => 0
  | _ + 1, m => m.1 0 + 1

/-- At length `0`, `strictAntiHead` takes the boundary value `0`. -/
@[simp]
theorem strictAntiHead_zero (m : {m : Fin 0 → ℕ // StrictAnti m}) :
    strictAntiHead m = 0 := by
  unfold strictAntiHead
  rfl

/-- At positive length `r + 1`, `strictAntiHead` returns $m_0 + 1 \ge 1$. -/
@[simp]
theorem strictAntiHead_succ {r : ℕ} (m : {m : Fin (r + 1) → ℕ // StrictAnti m}) :
    strictAntiHead m = m.1 0 + 1 := by
  unfold strictAntiHead
  rfl

/-- For positive length `r + 1`, `strictAntiHead` is at least `1`. -/
theorem one_le_strictAntiHead {r : ℕ} (m : {m : Fin (r + 1) → ℕ // StrictAnti m}) :
    1 ≤ strictAntiHead m := by
  rw [strictAntiHead_succ]
  omega

/-- The canonical nonempty witness in `{m : Fin r → ℕ // StrictAnti m}` given by
$i \mapsto r - 1 - i$. -/
def strictAntiWitness (r : ℕ) : {m : Fin r → ℕ // StrictAnti m} :=
  ⟨fun i ↦ r - 1 - (i : ℕ), fun i j hij ↦ by
    dsimp only
    have hlt : (i : ℕ) < (j : ℕ) := hij
    have hj : (j : ℕ) < r := j.isLt
    omega⟩

/-- Equivalence removing a trivial length-`0` second factor from a pair of strictly antitone
tuples. -/
def strictAntiProdZeroEquiv (r : ℕ) :
    {m : Fin r → ℕ // StrictAnti m} × {n : Fin 0 → ℕ // StrictAnti n} ≃
      {m : Fin r → ℕ // StrictAnti m} :=
  (Equiv.prodCongr (Equiv.refl _) strictAntiFinZeroEquiv).trans (Equiv.prodPUnit _)

/-- Forward evaluation of `strictAntiProdZeroEquiv` projects to the first component. -/
@[simp]
theorem strictAntiProdZeroEquiv_apply (r : ℕ)
    (p : {m : Fin r → ℕ // StrictAnti m} × {n : Fin 0 → ℕ // StrictAnti n}) :
    strictAntiProdZeroEquiv r p = p.1 := by
  unfold strictAntiProdZeroEquiv
  rfl

/-- Inverse evaluation of `strictAntiProdZeroEquiv` pairs `m` with the unique empty tuple. -/
@[simp]
theorem strictAntiProdZeroEquiv_symm_apply (r : ℕ) (m : {m : Fin r → ℕ // StrictAnti m}) :
    (strictAntiProdZeroEquiv r).symm m = (m, strictAntiFinZeroEquiv.symm ()) := by
  unfold strictAntiProdZeroEquiv
  rfl

/-- Individual summand of the connected sum $Z_q(\mathbf{k}; \boldsymbol{\ell}; x)$ over pairs
of strictly decreasing tuples $(m, n)$. Here $f_q(m; x) = \prod_{h=1}^m (1 - q^h x)$ is realized
as `TauCeti.qPochhammer (q * x) q m`. -/
noncomputable def connectedSumTerm (q : ℝ) (k l : List ℕ) (x : ℝ)
    (p : {m : Fin k.length → ℕ // StrictAnti m} ×
         {n : Fin l.length → ℕ // StrictAnti n}) : ℝ :=
  (∏ i : Fin k.length,
      q ^ ((p.1.1 i + 1) * k[i]) /
        ((1 - q ^ (p.1.1 i + 1) * x) * (1 - q ^ (p.1.1 i + 1)) ^ k[i])) *
    (∏ j : Fin l.length,
      q ^ ((p.2.1 j + 1) * l[j]) /
        ((1 - q ^ (p.2.1 j + 1) * x) * (1 - q ^ (p.2.1 j + 1)) ^ l[j])) *
    (q ^ (strictAntiHead p.1 * strictAntiHead p.2) *
      qPochhammer (q * x) q (strictAntiHead p.1) *
      qPochhammer (q * x) q (strictAntiHead p.2) /
      qPochhammer (q * x) q (strictAntiHead p.1 + strictAntiHead p.2))

/-- Definitional expansion of `connectedSumTerm`. -/
theorem connectedSumTerm_def (q : ℝ) (k l : List ℕ) (x : ℝ)
    (p : {m : Fin k.length → ℕ // StrictAnti m} ×
         {n : Fin l.length → ℕ // StrictAnti n}) :
    connectedSumTerm q k l x p =
      (∏ i : Fin k.length,
          q ^ ((p.1.1 i + 1) * k[i]) /
            ((1 - q ^ (p.1.1 i + 1) * x) * (1 - q ^ (p.1.1 i + 1)) ^ k[i])) *
        (∏ j : Fin l.length,
          q ^ ((p.2.1 j + 1) * l[j]) /
            ((1 - q ^ (p.2.1 j + 1) * x) * (1 - q ^ (p.2.1 j + 1)) ^ l[j])) *
        (q ^ (strictAntiHead p.1 * strictAntiHead p.2) *
          qPochhammer (q * x) q (strictAntiHead p.1) *
          qPochhammer (q * x) q (strictAntiHead p.2) /
          qPochhammer (q * x) q (strictAntiHead p.1 + strictAntiHead p.2)) := by
  unfold connectedSumTerm
  rfl

/-- The connected sum $Z_q(\mathbf{k}; \boldsymbol{\ell}; x)$ as a real infinite series. -/
noncomputable def connectedSum (q : ℝ) (k l : List ℕ) (x : ℝ) : ℝ :=
  ∑' p : {m : Fin k.length → ℕ // StrictAnti m} ×
         {n : Fin l.length → ℕ // StrictAnti n},
    connectedSumTerm q k l x p

/-- Definitional expansion of `connectedSum`. -/
theorem connectedSum_def (q : ℝ) (k l : List ℕ) (x : ℝ) :
    connectedSum q k l x =
      ∑' p : {m : Fin k.length → ℕ // StrictAnti m} ×
             {n : Fin l.length → ℕ // StrictAnti n},
        connectedSumTerm q k l x p := by
  unfold connectedSum
  rfl

/-- Extended nonnegative real version of the connected sum in $[0, \infty]$ (`ℝ≥0∞`), matching
Remark `cs-rem` (ii) (taking a finite positive value when summable and `∞` when divergent). -/
noncomputable def connectedSumENNReal (q : ℝ) (k l : List ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑' p : {m : Fin k.length → ℕ // StrictAnti m} ×
         {n : Fin l.length → ℕ // StrictAnti n},
    ENNReal.ofReal (connectedSumTerm q k l x p)

/-- Definitional expansion of `connectedSumENNReal`. -/
theorem connectedSumENNReal_def (q : ℝ) (k l : List ℕ) (x : ℝ) :
    connectedSumENNReal q k l x =
      ∑' p : {m : Fin k.length → ℕ // StrictAnti m} ×
             {n : Fin l.length → ℕ // StrictAnti n},
        ENNReal.ofReal (connectedSumTerm q k l x p) := by
  unfold connectedSumENNReal
  rfl

/-! ### Elementary Bounds and Positivity for $f_q(m; x)$ and Summands -/

/-- Positivity of `qPochhammer (q * x) q m` when `0 < q < 1` and `|x| < 1`. -/
theorem qPochhammer_mul_pos {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1) (m : ℕ) :
    0 < qPochhammer (q * x) q m := by
  have hx1 : x < 1 := (abs_lt.mp hx).2
  have hqx : q * x < 1 := by
    by_cases hx0 : 0 ≤ x
    · exact (mul_le_of_le_one_right hq0.le hx1.le).trans_lt hq1
    · exact (mul_neg_of_pos_of_neg hq0 (not_le.mp hx0)).trans zero_lt_one
  exact qPochhammer_pos hqx hq0.le hq1.le m

/-- Positivity of $1 - q^m x$ via $1 - q|x| \le 1 - q^m x$ for $m \ge 1$ and $0 < q < 1$. -/
theorem one_sub_q_abs_lt_one_sub_pow_mul {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    1 - q * |x| ≤ 1 - q ^ m * x := by
  have hqm : q ^ m ≤ q := pow_le_of_le_one hq0.le hq1.le (by omega)
  have h1 : q ^ m * x ≤ q * |x| := by
    calc
      q ^ m * x ≤ q ^ m * |x| :=
        mul_le_mul_of_nonneg_left (le_abs_self x) (pow_nonneg hq0.le m)
      _ ≤ q * |x| := mul_le_mul_of_nonneg_right hqm (abs_nonneg x)
  linarith

/-- Strict positivity of `1 - q * |x|` when `0 < q < 1` and `|x| < 1`. -/
theorem one_sub_mul_abs_pos {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1) :
    0 < 1 - q * |x| := by
  have hx1 : |x| < 1 := hx
  have hq : q * |x| ≤ q * 1 := mul_le_mul_of_nonneg_left hx1.le hq0.le
  linarith

/-- Strict positivity of every summand `connectedSumTerm q k l x p` for `0 < q < 1` and
`|x| < 1`. -/
theorem connectedSumTerm_pos {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    (k l : List ℕ) (p : {m : Fin k.length → ℕ // StrictAnti m} ×
      {n : Fin l.length → ℕ // StrictAnti n}) :
    0 < connectedSumTerm q k l x p := by
  rw [connectedSumTerm_def]
  have h1qx : 0 < 1 - q * |x| := one_sub_mul_abs_pos hq0 hq1 hx
  have hprod1 : 0 < ∏ i : Fin k.length, q ^ ((p.1.1 i + 1) * k[i]) /
      ((1 - q ^ (p.1.1 i + 1) * x) * (1 - q ^ (p.1.1 i + 1)) ^ k[i]) := by
    refine Finset.prod_pos fun i _ ↦ div_pos (pow_pos hq0 _) (mul_pos ?_ ?_)
    · exact h1qx.trans_le (one_sub_q_abs_lt_one_sub_pow_mul hq0 hq1 (Nat.succ_pos _))
    · exact pow_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero _))) _
  have hprod2 : 0 < ∏ j : Fin l.length, q ^ ((p.2.1 j + 1) * l[j]) /
      ((1 - q ^ (p.2.1 j + 1) * x) * (1 - q ^ (p.2.1 j + 1)) ^ l[j]) := by
    refine Finset.prod_pos fun j _ ↦ div_pos (pow_pos hq0 _) (mul_pos ?_ ?_)
    · exact h1qx.trans_le (one_sub_q_abs_lt_one_sub_pow_mul hq0 hq1 (Nat.succ_pos _))
    · exact pow_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero _))) _
  have hconn : 0 < q ^ (strictAntiHead p.1 * strictAntiHead p.2) *
      qPochhammer (q * x) q (strictAntiHead p.1) *
      qPochhammer (q * x) q (strictAntiHead p.2) /
      qPochhammer (q * x) q (strictAntiHead p.1 + strictAntiHead p.2) :=
    div_pos (mul_pos (mul_pos (pow_pos hq0 _) (qPochhammer_mul_pos hq0 hq1 hx _))
      (qPochhammer_mul_pos hq0 hq1 hx _)) (qPochhammer_mul_pos hq0 hq1 hx _)
  exact mul_pos (mul_pos hprod1 hprod2) hconn

/-- Nonnegativity of `connectedSumTerm` for `0 < q < 1` and `|x| < 1`. -/
theorem connectedSumTerm_nonneg {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    (k l : List ℕ) (p : {m : Fin k.length → ℕ // StrictAnti m} ×
      {n : Fin l.length → ℕ // StrictAnti n}) :
    0 ≤ connectedSumTerm q k l x p :=
  (connectedSumTerm_pos hq0 hq1 hx k l p).le

/-- Nonnegativity of `connectedSum` for `0 < q < 1` and `|x| < 1`. -/
theorem connectedSum_nonneg {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    (k l : List ℕ) : 0 ≤ connectedSum q k l x := by
  rw [connectedSum_def]
  exact tsum_nonneg fun p ↦ connectedSumTerm_nonneg hq0 hq1 hx k l p

/-- Uniform upper bound $\frac{f_q(m; x) f_q(n; x)}{f_q(m + n; x)} \le \exp\left(\frac{q}{1 - q}
\right)$ for all $m, n \in \mathbb{N}$, $0 < q < 1$, and $|x| < 1$. -/
theorem qPochhammer_conn_ratio_le {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    (m n : ℕ) :
    qPochhammer (q * x) q m * qPochhammer (q * x) q n / qPochhammer (q * x) q (m + n) ≤
      Real.exp (q / (1 - q)) := by
  have hm_pos : 0 < qPochhammer (q * x) q m := qPochhammer_mul_pos hq0 hq1 hx m
  rw [qPochhammer_add, mul_div_mul_left _ _ hm_pos.ne', qPochhammer_def, qPochhammer_def,
    ← Finset.prod_div_distrib]
  have hfac_le : ∀ k ∈ Finset.range n,
      (1 - q * x * q ^ k) / (1 - q * x * q ^ m * q ^ k) ≤ Real.exp (q ^ (k + 1)) := by
    intro k _
    have hden_pos : 0 < 1 - q ^ (m + k + 1) * x :=
      (one_sub_mul_abs_pos hq0 hq1 hx).trans_le
        (one_sub_q_abs_lt_one_sub_pow_mul hq0 hq1 (by omega))
    have hden_eq : 1 - q * x * q ^ m * q ^ k = 1 - q ^ (m + k + 1) * x := by
      rw [pow_add, pow_add, pow_one]; ring
    have hnum_eq : 1 - q * x * q ^ k = 1 - q ^ (k + 1) * x := by
      rw [pow_succ]; ring
    rw [hden_eq, hnum_eq]
    by_cases hx0 : 0 ≤ x
    · have hpow : q ^ (m + k + 1) ≤ q ^ (k + 1) :=
        pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      have hrat : (1 - q ^ (k + 1) * x) / (1 - q ^ (m + k + 1) * x) ≤ 1 := by
        rw [div_le_one hden_pos]
        nlinarith [mul_le_mul_of_nonneg_right hpow hx0]
      exact hrat.trans (Real.one_le_exp (pow_nonneg hq0.le _))
    · have hxneg : x < 0 := not_le.mp hx0
      have hden_ge : 1 ≤ 1 - q ^ (m + k + 1) * x := by
        have hnonpos : q ^ (m + k + 1) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (pow_nonneg hq0.le _) hxneg.le
        linarith
      have hnum_pos : 0 < 1 - q ^ (k + 1) * x := by
        have hnonpos : q ^ (k + 1) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (pow_nonneg hq0.le _) hxneg.le
        linarith
      have hx_neg_lt : -x < 1 := (abs_lt.mp hx).1 |> neg_lt.mp |> fun h ↦ by linarith
      have hnum_le : 1 - q ^ (k + 1) * x ≤ 1 + q ^ (k + 1) := by
        have hqx : -(q ^ (k + 1) * x) ≤ q ^ (k + 1) * 1 := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left hx_neg_lt.le (pow_nonneg hq0.le _)
        linarith
      calc
        (1 - q ^ (k + 1) * x) / (1 - q ^ (m + k + 1) * x)
            ≤ 1 - q ^ (k + 1) * x := div_le_self hnum_pos.le hden_ge
        _ ≤ 1 + q ^ (k + 1) := hnum_le
        _ = q ^ (k + 1) + 1 := add_comm 1 _
        _ ≤ Real.exp (q ^ (k + 1)) := Real.add_one_le_exp _
  have hprod_le : (∏ k ∈ Finset.range n, (1 - q * x * q ^ k) / (1 - q * x * q ^ m * q ^ k)) ≤
      ∏ k ∈ Finset.range n, Real.exp (q ^ (k + 1)) := by
    refine Finset.prod_le_prod₀ (fun k _ ↦ div_nonneg ?_ ?_) hfac_le
    · rw [show 1 - q * x * q ^ k = 1 - q ^ (k + 1) * x by rw [pow_succ]; ring]
      exact ((one_sub_mul_abs_pos hq0 hq1 hx).trans_le
        (one_sub_q_abs_lt_one_sub_pow_mul hq0 hq1 (Nat.succ_pos _))).le
    · rw [show 1 - q * x * q ^ m * q ^ k = 1 - q ^ (m + k + 1) * x by
        rw [pow_add, pow_add, pow_one]; ring]
      exact ((one_sub_mul_abs_pos hq0 hq1 hx).trans_le
        (one_sub_q_abs_lt_one_sub_pow_mul hq0 hq1 (by omega))).le
  refine hprod_le.trans ?_
  rw [← Real.exp_sum, Real.exp_le_exp]
  have hsum_eq : (∑ k ∈ Finset.range n, q ^ (k + 1)) = q * ((1 - q ^ n) / (1 - q)) := by
    have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
    have hgeom : (∑ k ∈ Finset.range n, q ^ k) * (1 - q) = 1 - q ^ n := geom_sum_mul_neg q n
    calc
      ∑ k ∈ Finset.range n, q ^ (k + 1) = q * ∑ k ∈ Finset.range n, q ^ k := by
        simp_rw [pow_succ', ← Finset.mul_sum]
      _ = q * ((1 - q ^ n) / (1 - q)) := by
        congr 1
        exact eq_div_of_mul_eq h1q hgeom
  rw [hsum_eq]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hq_nonneg : 0 ≤ q ^ n := pow_nonneg hq0.le n
  calc
    q * ((1 - q ^ n) / (1 - q)) ≤ q * (1 / (1 - q)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) h1q.le) hq0.le
    _ = q / (1 - q) := by ring

/-! ### Remark `cs-rem` and Proposition `Boundary conditions` -/

/-- Evaluation at empty indices: $Z_q(\varnothing; \varnothing; x) = 1$. -/
@[simp]
theorem connectedSum_nil_nil (q x : ℝ) : connectedSum q [] [] x = 1 := by
  rw [connectedSum_def]
  dsimp only [List.length_nil]
  let e : {m : Fin 0 → ℕ // StrictAnti m} × {n : Fin 0 → ℕ // StrictAnti n} ≃ Unit :=
    (Equiv.prodCongr strictAntiFinZeroEquiv strictAntiFinZeroEquiv).trans (Equiv.prodPUnit _)
  rw [← e.symm.tsum_eq, tsum_fintype]
  simp [connectedSumTerm_def]

private lemma connectedSumTerm_swap (q : ℝ) (k l : List ℕ) (x : ℝ)
    (p : {m : Fin l.length → ℕ // StrictAnti m} × {n : Fin k.length → ℕ // StrictAnti n}) :
    connectedSumTerm q k l x p.swap = connectedSumTerm q l k x p := by
  rw [connectedSumTerm_def, connectedSumTerm_def]
  simp only [Prod.fst_swap, Prod.snd_swap]
  congr 1
  · exact mul_comm _ _
  · rw [mul_comm (strictAntiHead p.2) (strictAntiHead p.1),
      add_comm (strictAntiHead p.2) (strictAntiHead p.1),
      mul_right_comm (q ^ (strictAntiHead p.1 * strictAntiHead p.2))]

/-- **Remark `cs-rem` (i)**: symmetry $Z_q(\mathbf{k}; \boldsymbol{\ell}; x) =
Z_q(\boldsymbol{\ell}; \mathbf{k}; x)$. -/
theorem connectedSum_comm (q : ℝ) (k l : List ℕ) (x : ℝ) :
    connectedSum q k l x = connectedSum q l k x := by
  rw [connectedSum_def, connectedSum_def, ← (Equiv.prodComm _ _).tsum_eq]
  exact tsum_congr (connectedSumTerm_swap q k l x)

/-- **Remark `cs-rem` (ii)**: `connectedSumENNReal` is strictly positive for all `0 < q < 1`,
`|x| < 1`, and all index lists `k, l : List ℕ`. -/
theorem connectedSumENNReal_pos {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    (k l : List ℕ) :
    0 < connectedSumENNReal q k l x := by
  rw [connectedSumENNReal_def]
  let p₀ := (strictAntiWitness k.length, strictAntiWitness l.length)
  have hp₀ : 0 < ENNReal.ofReal (connectedSumTerm q k l x p₀) :=
    ENNReal.ofReal_pos.mpr (connectedSumTerm_pos hq0 hq1 hx k l p₀)
  exact hp₀.trans_le (le_tsum (fun p ↦ ENNReal.ofReal (connectedSumTerm q k l x p)) p₀)

/-- **Remark `cs-rem` (ii)**: when `connectedSumTerm q k l x` is summable, `connectedSumENNReal`
agrees with `ENNReal.ofReal (connectedSum q k l x)` and is finite. -/
theorem connectedSumENNReal_eq_ofReal {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    {k l : List ℕ} (hsum : Summable (connectedSumTerm q k l x)) :
    connectedSumENNReal q k l x = ENNReal.ofReal (connectedSum q k l x) := by
  rw [connectedSumENNReal_def, connectedSum_def,
    ENNReal.ofReal_tsum_of_nonneg (connectedSumTerm_nonneg hq0 hq1 hx k l) hsum]

/-- **Remark `cs-rem` (ii)**: `connectedSumENNReal` is finite if and only if
`connectedSumTerm q k l x` is summable. -/
theorem connectedSumENNReal_lt_top_iff_summable {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : |x| < 1) (k l : List ℕ) :
    connectedSumENNReal q k l x < ⊤ ↔ Summable (connectedSumTerm q k l x) := by
  rw [connectedSumENNReal_def, lt_top_iff_ne_top]
  constructor
  · intro hne
    have hnn : ∀ p, 0 ≤ connectedSumTerm q k l x p := connectedSumTerm_nonneg hq0 hq1 hx k l
    have hcoe : (∑' p, ((connectedSumTerm q k l x p).toNNReal : ℝ≥0∞)) ≠ ⊤ := by
      simpa only [ENNReal.ofReal] using hne
    rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe] at hcoe
    refine hcoe.congr fun p ↦ ?_
    exact Real.coe_toNNReal _ (hnn p)
  · exact fun h ↦ h.tsum_ofReal_ne_top

/-- **Remark `cs-rem` (ii)**: `connectedSumENNReal` equals `+∞` if and only if
`connectedSumTerm q k l x` fails to be summable. -/
theorem connectedSumENNReal_eq_top_iff_not_summable {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : |x| < 1) (k l : List ℕ) :
    connectedSumENNReal q k l x = ⊤ ↔ ¬ Summable (connectedSumTerm q k l x) := by
  rw [← connectedSumENNReal_lt_top_iff_summable hq0 hq1 hx k l, not_lt, top_le_iff]

/-- Whenever `connectedSumTerm q k l x` is summable for `0 < q < 1` and `|x| < 1`, the real
connected sum `connectedSum q k l x` is strictly positive. -/
theorem connectedSum_pos_of_summable {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    {k l : List ℕ} (hsum : Summable (connectedSumTerm q k l x)) :
    0 < connectedSum q k l x := by
  rw [connectedSum_def]
  let p₀ := (strictAntiWitness k.length, strictAntiWitness l.length)
  exact lt_of_lt_of_le (connectedSumTerm_pos hq0 hq1 hx k l p₀)
    (hsum.le_tsum p₀ fun p _ ↦ connectedSumTerm_nonneg hq0 hq1 hx k l p)

/-- Simplification of `connectedSumTerm q k [] x` when the second index is empty. -/
theorem connectedSumTerm_nil_right {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    (k : List ℕ) (m : {m : Fin k.length → ℕ // StrictAnti m})
    (n : {n : Fin 0 → ℕ // StrictAnti n}) :
    connectedSumTerm q k [] x (m, n) =
      ∏ i : Fin k.length, q ^ ((m.1 i + 1) * k[i]) /
        ((1 - q ^ (m.1 i + 1) * x) * (1 - q ^ (m.1 i + 1)) ^ k[i]) := by
  rw [connectedSumTerm_def]
  have hm_pos : qPochhammer (q * x) q (strictAntiHead m) ≠ 0 :=
    (qPochhammer_mul_pos hq0 hq1 hx _).ne'
  simp [strictAntiHead_zero, qPochhammer_zero, div_self hm_pos]

/-- **Remark `cs-rem` (iii)**: $Z_q(\mathbf{k}; \varnothing; 0) = \zeta_q^{\mathrm{SZ}}(\mathbf{k})$
(in particular for all SZ-admissible $\mathbf{k}$, i.e., $k_1 \ge 1$). -/
theorem connectedSum_nil_right_zero (q : ℝ) (k : List ℕ) :
    connectedSum q k [] 0 = schlesingerZudilinQMZV q k := by
  rw [connectedSum_def, schlesingerZudilinQMZV_def, ← (strictAntiProdZeroEquiv k.length).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  rw [connectedSumTerm_def, schlesingerZudilinTerm_def, strictAntiProdZeroEquiv_apply]
  simp [strictAntiHead_zero, qPochhammer_zero_left]

/-- **Proposition `Boundary conditions`**: for every SZ-admissible index $\mathbf{k}$ (including
$k_1 \ge 1$ when nonempty), `0 < q < 1`, and $|x| < 1$, the series defining
$Z_q(\mathbf{k}; \varnothing; x)$ is summable. -/
theorem summable_connectedSumTerm_nil_right {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : |x| < 1) {k : List ℕ} (hk : IsSZAdmissible k) :
    Summable (connectedSumTerm q k [] x) := by
  dsimp only [List.length_nil]
  rw [← (strictAntiProdZeroEquiv k.length).symm.summable_iff]
  let C : ℝ := (1 - q * |x|)⁻¹ ^ k.length
  refine Summable.of_nonneg_of_le
    (fun m ↦ connectedSumTerm_nonneg hq0 hq1 hx k [] ((strictAntiProdZeroEquiv k.length).symm m))
    (fun m ↦ ?_) ((summable_schlesingerZudilinTerm hq0 hq1 hk).mul_left C)
  dsimp only [Function.comp_apply, strictAntiProdZeroEquiv_symm_apply]
  rw [strictAntiProdZeroEquiv_symm_apply, connectedSumTerm_nil_right hq0 hq1 hx k m _,
    schlesingerZudilinTerm_def]
  have hcard : C = ∏ _ : Fin k.length, (1 - q * |x|)⁻¹ := by simp [C]
  rw [hcard, ← Finset.prod_mul_distrib]
  have h1qx : 0 < 1 - q * |x| := one_sub_mul_abs_pos hq0 hq1 hx
  refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (pow_nonneg hq0.le _)
    (mul_nonneg (h1qx.trans_le (one_sub_q_abs_lt_one_sub_pow_mul hq0 hq1
      (Nat.succ_pos _))).le (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _)))
    fun i _ ↦ ?_
  have hsub : 1 - q * |x| ≤ 1 - q ^ (m.1 i + 1) * x :=
    one_sub_q_abs_lt_one_sub_pow_mul hq0 hq1 (Nat.succ_pos _)
  have hinv : (1 - q ^ (m.1 i + 1) * x)⁻¹ ≤ (1 - q * |x|)⁻¹ := inv_anti₀ h1qx hsub
  have hsz_nn : 0 ≤ q ^ ((m.1 i + 1) * k[i]) / (1 - q ^ (m.1 i + 1)) ^ k[i] :=
    div_nonneg (pow_nonneg hq0.le _) (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _)
  calc
    q ^ ((m.1 i + 1) * k[i]) / ((1 - q ^ (m.1 i + 1) * x) * (1 - q ^ (m.1 i + 1)) ^ k[i])
        = (1 - q ^ (m.1 i + 1) * x)⁻¹ *
            (q ^ ((m.1 i + 1) * k[i]) / (1 - q ^ (m.1 i + 1)) ^ k[i]) := by
          rw [inv_mul_eq_div, div_div, mul_comm (1 - q ^ (m.1 i + 1) * x)]
    _ ≤ (1 - q * |x|)⁻¹ * (q ^ ((m.1 i + 1) * k[i]) / (1 - q ^ (m.1 i + 1)) ^ k[i]) :=
      mul_le_mul_of_nonneg_right hinv hsz_nn

/-- For SZ-admissible $\mathbf{k}$, `0 < q < 1`, and $|x| < 1$, $Z_q(\mathbf{k}; \varnothing; x)$
is a well-defined strictly positive finite real value (also finite in `ℝ≥0∞`). -/
theorem connectedSum_nil_right_pos {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    {k : List ℕ} (hk : IsSZAdmissible k) :
    0 < connectedSum q k [] x ∧ connectedSumENNReal q k [] x < ⊤ :=
  ⟨connectedSum_pos_of_summable hq0 hq1 hx (summable_connectedSumTerm_nil_right hq0 hq1 hx hk),
    (connectedSumENNReal_lt_top_iff_summable hq0 hq1 hx k []).mpr
      (summable_connectedSumTerm_nil_right hq0 hq1 hx hk)⟩

private lemma summable_headPow_strictAnti {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (r : ℕ) :
    Summable fun m : {m : Fin (r + 1) → ℕ // StrictAnti m} ↦ q ^ (m.1 0 + 1) := by
  let k : List ℕ := 1 :: List.replicate r 0
  have hk : IsSZAdmissible k := (isSZAdmissible_cons 1 _).mpr le_rfl
  have hlen : k.length = r + 1 := by simp [k]
  let g : {m : Fin (r + 1) → ℕ // StrictAnti m} → {m : Fin k.length → ℕ // StrictAnti m} :=
    fun m ↦ ⟨fun i ↦ m.1 (Fin.cast hlen i),
      fun _ _ hab ↦ m.2 (Fin.cast_strictMono hlen hab)⟩
  have hg_inj : Function.Injective g := by
    intro m₁ m₂ h
    ext i
    exact congrArg (fun x ↦ x.1 (Fin.cast hlen.symm i)) h
  have hsum := (summable_schlesingerZudilinTerm hq0 hq1 hk).comp_injective hg_inj
  refine Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg hq0.le _) (fun m ↦ ?_) hsum
  dsimp only [Function.comp_apply]
  rw [schlesingerZudilinTerm_def]
  have hprod : (∏ i : Fin k.length, q ^ (((g m).1 i + 1) * k[i]) /
      (1 - q ^ ((g m).1 i + 1)) ^ k[i]) =
      q ^ (m.1 0 + 1) / (1 - q ^ (m.1 0 + 1)) := by
    rw [Fintype.prod_equiv (finCongr hlen) _ (fun i : Fin (r + 1) ↦
        q ^ ((m.1 i + 1) * k[(i : ℕ)]) / (1 - q ^ (m.1 i + 1)) ^ k[(i : ℕ)]) (fun i ↦ ?_)]
    · rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, List.getElem_cons_zero, mul_one, pow_one, k]
      have htail : (∏ i : Fin r, q ^ ((m.1 i.succ + 1) * (1 :: List.replicate r 0)[i.succ.val]) /
          (1 - q ^ (m.1 i.succ + 1)) ^ (1 :: List.replicate r 0)[i.succ.val]) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp
      rw [htail, mul_one]
    · simp [g, Fin.cast]
  rw [hprod]
  have hden_pos : 0 < 1 - q ^ (m.1 0 + 1) :=
    sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero _))
  have hden_le : 1 - q ^ (m.1 0 + 1) ≤ 1 := sub_le_self _ (pow_nonneg hq0.le _)
  exact le_div_self (pow_nonneg hq0.le _) hden_pos hden_le

private lemma summable_prod_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) (hf : Summable f) (hg : Summable g) :
    Summable fun p : α × β ↦ f p.1 * g p.2 := by
  rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2))]
  refine ⟨fun a ↦ hg.mul_left (f a), ?_⟩
  simp_rw [tsum_mul_left]
  exact hf.mul_right (∑' b, g b)

/-- Joint summability of `connectedSumTerm q k l x` whenever both $\mathbf{k}$ and
$\boldsymbol{\ell}$ are nonempty, for `0 < q < 1` and `|x| < 1`. -/
theorem summable_connectedSumTerm_of_nonempty {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hx : |x| < 1) {k l : List ℕ} (hk : k ≠ []) (hl : l ≠ []) :
    Summable (connectedSumTerm q k l x) := by
  rcases List.exists_cons_of_ne_nil hk with ⟨k₁, ks, rfl⟩
  rcases List.exists_cons_of_ne_nil hl with ⟨l₁, ls, rfl⟩
  let h1qx : ℝ := 1 - q * |x|
  have hh1qx : 0 < h1qx := one_sub_mul_abs_pos hq0 hq1 hx
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let Ck : ℝ := ∏ i : Fin (k₁ :: ks).length, h1qx⁻¹ * (1 - q)⁻¹ ^ (k₁ :: ks)[i]
  let Cl : ℝ := ∏ j : Fin (l₁ :: ls).length, h1qx⁻¹ * (1 - q)⁻¹ ^ (l₁ :: ls)[j]
  let C : ℝ := Ck * Cl * q⁻¹ * Real.exp (q / (1 - q))
  have hsum_dom : Summable fun p : {m : Fin (ks.length + 1) → ℕ // StrictAnti m} ×
      {n : Fin (ls.length + 1) → ℕ // StrictAnti n} ↦
      C * (q ^ (p.1.1 0 + 1) * q ^ (p.2.1 0 + 1)) :=
    (summable_prod_mul (fun _ ↦ pow_nonneg hq0.le _) (fun _ ↦ pow_nonneg hq0.le _)
      (summable_headPow_strictAnti hq0 hq1 ks.length)
      (summable_headPow_strictAnti hq0 hq1 ls.length)).mul_left C
  refine Summable.of_nonneg_of_le (connectedSumTerm_nonneg hq0 hq1 hx _ _) (fun p ↦ ?_) hsum_dom
  rw [connectedSumTerm_def]
  have hprod_bound : ∀ (w : List ℕ) (m : {m : Fin w.length → ℕ // StrictAnti m}),
      (∏ i : Fin w.length, q ^ ((m.1 i + 1) * w[i]) /
        ((1 - q ^ (m.1 i + 1) * x) * (1 - q ^ (m.1 i + 1)) ^ w[i])) ≤
      ∏ i : Fin w.length, h1qx⁻¹ * (1 - q)⁻¹ ^ w[i] := fun w m ↦ by
    refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (pow_nonneg hq0.le _)
      (mul_nonneg (hh1qx.trans_le (one_sub_q_abs_lt_one_sub_pow_mul hq0 hq1
        (Nat.succ_pos _))).le (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _)))
      fun i _ ↦ ?_
    have hnum : q ^ ((m.1 i + 1) * w[i]) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have hsub1 : h1qx ≤ 1 - q ^ (m.1 i + 1) * x :=
      one_sub_q_abs_lt_one_sub_pow_mul hq0 hq1 (Nat.succ_pos _)
    have hsub2 : 1 - q ≤ 1 - q ^ (m.1 i + 1) :=
      sub_le_sub_left (pow_le_of_le_one hq0.le hq1.le (Nat.succ_ne_zero _)) 1
    have hpow2 : (1 - q) ^ w[i] ≤ (1 - q ^ (m.1 i + 1)) ^ w[i] :=
      pow_le_pow_left₀ h1q.le hsub2 _
    have hmul_den : h1qx * (1 - q) ^ w[i] ≤
        (1 - q ^ (m.1 i + 1) * x) * (1 - q ^ (m.1 i + 1)) ^ w[i] :=
      mul_le_mul hsub1 hpow2 (pow_nonneg h1q.le _) (hh1qx.trans_le hsub1).le
    calc
      q ^ ((m.1 i + 1) * w[i]) / ((1 - q ^ (m.1 i + 1) * x) * (1 - q ^ (m.1 i + 1)) ^ w[i])
          ≤ 1 / (h1qx * (1 - q) ^ w[i]) :=
        div_le_div₀ zero_le_one hnum (mul_pos hh1qx (pow_pos h1q _)) hmul_den
      _ = h1qx⁻¹ * (1 - q)⁻¹ ^ w[i] := by rw [one_div, mul_inv, inv_pow]
  have h1 := hprod_bound (k₁ :: ks) p.1
  have h2 := hprod_bound (l₁ :: ls) p.2
  have hhead : q ^ (strictAntiHead p.1 * strictAntiHead p.2) ≤
      q⁻¹ * (q ^ (p.1.1 0 + 1) * q ^ (p.2.1 0 + 1)) := by
    have hm1 : 1 ≤ strictAntiHead p.1 := one_le_strictAntiHead p.1
    have hn1 : 1 ≤ strictAntiHead p.2 := one_le_strictAntiHead p.2
    have hmul_ge : strictAntiHead p.1 + strictAntiHead p.2 ≤
        strictAntiHead p.1 * strictAntiHead p.2 + 1 := by
      nlinarith
    have hq_le : q ^ (strictAntiHead p.1 * strictAntiHead p.2 + 1) ≤
        q ^ (strictAntiHead p.1 + strictAntiHead p.2) :=
      pow_le_pow_of_le_one hq0.le hq1.le hmul_ge
    rw [pow_succ', pow_add, strictAntiHead_succ, strictAntiHead_succ] at hq_le
    calc
      q ^ (strictAntiHead p.1 * strictAntiHead p.2)
          = q⁻¹ * (q * q ^ (strictAntiHead p.1 * strictAntiHead p.2)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hq0.ne', one_mul]
      _ ≤ q⁻¹ * (q ^ (p.1.1 0 + 1) * q ^ (p.2.1 0 + 1)) :=
        mul_le_mul_of_nonneg_left hq_le (inv_nonneg.mpr hq0.le)
  have hconn : q ^ (strictAntiHead p.1 * strictAntiHead p.2) *
      qPochhammer (q * x) q (strictAntiHead p.1) *
      qPochhammer (q * x) q (strictAntiHead p.2) /
      qPochhammer (q * x) q (strictAntiHead p.1 + strictAntiHead p.2) ≤
      (q⁻¹ * (q ^ (p.1.1 0 + 1) * q ^ (p.2.1 0 + 1))) * Real.exp (q / (1 - q)) := by
    rw [mul_assoc (q ^ (strictAntiHead p.1 * strictAntiHead p.2)), mul_div_assoc]
    exact mul_le_mul hhead (qPochhammer_conn_ratio_le hq0 hq1 hx _ _)
      (div_nonneg (mul_nonneg (qPochhammer_mul_pos hq0 hq1 hx _).le
        (qPochhammer_mul_pos hq0 hq1 hx _).le)
        (qPochhammer_mul_pos hq0 hq1 hx _).le) (by positivity)
  have h12 : (∏ i : Fin (k₁ :: ks).length, q ^ ((p.1.1 i + 1) * (k₁ :: ks)[i]) /
      ((1 - q ^ (p.1.1 i + 1) * x) * (1 - q ^ (p.1.1 i + 1)) ^ (k₁ :: ks)[i])) *
      (∏ j : Fin (l₁ :: ls).length, q ^ ((p.2.1 j + 1) * (l₁ :: ls)[j]) /
      ((1 - q ^ (p.2.1 j + 1) * x) * (1 - q ^ (p.2.1 j + 1)) ^ (l₁ :: ls)[j])) ≤
      Ck * Cl :=
    mul_le_mul h1 h2 (Finset.prod_nonneg fun j _ ↦ div_nonneg (pow_nonneg hq0.le _)
      (mul_nonneg (hh1qx.trans_le (one_sub_q_abs_lt_one_sub_pow_mul hq0 hq1
        (Nat.succ_pos _))).le (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _)))
      (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hfull := mul_le_mul h12 hconn
    (div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hq0.le _)
      (qPochhammer_mul_pos hq0 hq1 hx _).le) (qPochhammer_mul_pos hq0 hq1 hx _).le)
      (qPochhammer_mul_pos hq0 hq1 hx _).le) (by positivity)
  refine hfull.trans_eq ?_
  dsimp only [C]
  ring

/-- Unified summability criterion for `connectedSumTerm q k l x`: summable whenever either
both `k` and `l` are nonempty, or one is empty and the other is SZ-admissible. -/
theorem summable_connectedSumTerm {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : |x| < 1)
    {k l : List ℕ}
    (h : (k ≠ [] ∧ l ≠ []) ∨ (l = [] ∧ IsSZAdmissible k) ∨ (k = [] ∧ IsSZAdmissible l)) :
    Summable (connectedSumTerm q k l x) := by
  rcases h with ⟨hk, hl⟩ | ⟨rfl, hk⟩ | ⟨rfl, hl⟩
  · exact summable_connectedSumTerm_of_nonempty hq0 hq1 hx hk hl
  · exact summable_connectedSumTerm_nil_right hq0 hq1 hx hk
  · dsimp only [List.length_nil]
    rw [← (Equiv.prodComm {m : Fin l.length → ℕ // StrictAnti m}
      {n : Fin 0 → ℕ // StrictAnti n}).summable_iff]
    refine (summable_connectedSumTerm_nil_right hq0 hq1 hx hl).congr fun p ↦ ?_
    exact (connectedSumTerm_swap q [] l x p).symm

/-- **Remark `cs-rem` (iv)**: for every SZ-admissible index $\mathbf{k}$ and $0 < q < 1$,
$\lim_{x \to 1^-} Z_q(\mathbf{k}; \varnothing; x) = \zeta_q^{\mathrm{BZ}}(\mathbf{k} +
\mathbf{1})$. -/
theorem tendsto_connectedSum_nil_right_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k : List ℕ} (hk : IsSZAdmissible k) :
    Tendsto (fun x : ℝ ↦ connectedSum q k [] x) (𝓝[<] 1)
      (𝓝 (bradleyZhaoQMZV q (k.map (· + 1)))) := by
  let castM : {m : Fin k.length → ℕ // StrictAnti m} ≃
      {m : Fin (k.map (· + 1)).length → ℕ // StrictAnti m} :=
    { toFun := fun m ↦ ⟨fun i ↦ m.1 (Fin.cast (List.length_map _) i),
        fun _ _ hab ↦ m.2 (Fin.cast_strictMono (List.length_map _) hab)⟩
      invFun := fun m ↦ ⟨fun i ↦ m.1 (Fin.cast (List.length_map _).symm i),
        fun _ _ hab ↦ m.2 (Fin.cast_strictMono (List.length_map _).symm hab)⟩
      left_inv := fun m ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun m ↦ Subtype.ext (funext fun _ ↦ rfl) }
  let F : ℝ → {m : Fin k.length → ℕ // StrictAnti m} → ℝ := fun x m ↦
    connectedSumTerm q k [] x (m, strictAntiFinZeroEquiv.symm ())
  have hrew : ∀ x : ℝ, connectedSum q k [] x = ∑' m, F x m := fun x ↦ by
    rw [connectedSum_def]
    dsimp only [List.length_nil]
    rw [← (strictAntiProdZeroEquiv k.length).symm.tsum_eq]
    rfl
  simp_rw [hrew]
  let bound : {m : Fin k.length → ℕ // StrictAnti m} → ℝ := fun m ↦
    bradleyZhaoTerm q (k.map (· + 1)) (castM m)
  have hbound_adm : IsAdmissible (k.map (· + 1)) := (isAdmissible_map_succ_iff k).mpr hk
  have hbound_sum : Summable bound :=
    (summable_bradleyZhaoTerm hq0 hq1 hbound_adm).comp_injective castM.injective
  have hbound_eq' : ∀ m, bound m = ∏ i : Fin k.length,
      q ^ ((m.1 i + 1) * k[i]) / (1 - q ^ (m.1 i + 1)) ^ (k[i] + 1) := fun m ↦ by
    dsimp only [bound]
    rw [bradleyZhaoTerm_def]
    refine (Fintype.prod_equiv (finCongr (List.length_map (· + 1))).symm
      (fun i : Fin k.length ↦ q ^ ((m.1 i + 1) * k[(i : ℕ)]) /
        (1 - q ^ (m.1 i + 1)) ^ (k[(i : ℕ)] + 1))
      (fun i : Fin (k.map (· + 1)).length ↦
        q ^ (((castM m).1 i + 1) * ((k.map (· + 1))[i] - 1)) /
          (1 - q ^ ((castM m).1 i + 1)) ^ (k.map (· + 1))[i])
      (fun i ↦ by simp [castM, Fin.cast])).symm
  have h_ev : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Set.Ico (0 : ℝ) 1 := by
    have h1 : ∀ᶠ x in 𝓝[<] (1 : ℝ), (0 : ℝ) ≤ x :=
      Filter.Eventually.mono (nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)) fun _ hx ↦ hx.le
    have h2 : ∀ᶠ x in 𝓝[<] (1 : ℝ), x < 1 := eventually_nhdsWithin_of_forall fun _ hx ↦ hx
    exact h1.and h2
  have hnorm : ∀ᶠ x in 𝓝[<] (1 : ℝ), ∀ m, ‖F x m‖ ≤ bound m := by
    refine h_ev.mono fun x ⟨hx0, hx1⟩ m ↦ ?_
    have hx_abs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
    rw [Real.norm_of_nonneg (connectedSumTerm_nonneg hq0 hq1 hx_abs k [] _),
      connectedSumTerm_nil_right hq0 hq1 hx_abs k m _, hbound_eq' m]
    refine Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (pow_nonneg hq0.le _)
      (mul_nonneg ((one_sub_mul_abs_pos hq0 hq1 hx_abs).trans_le
        (one_sub_q_abs_lt_one_sub_pow_mul hq0 hq1 (Nat.succ_pos _))).le
        (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)) _))) fun i _ ↦ ?_
    have h1qm : 0 < 1 - q ^ (m.1 i + 1) :=
      sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero _))
    have hle_den : 1 - q ^ (m.1 i + 1) ≤ 1 - q ^ (m.1 i + 1) * x := by
      have : q ^ (m.1 i + 1) * x ≤ q ^ (m.1 i + 1) :=
        mul_le_of_le_one_right (pow_nonneg hq0.le _) hx1.le
      linarith
    have hmul_den : (1 - q ^ (m.1 i + 1)) ^ (k[i] + 1) ≤
        (1 - q ^ (m.1 i + 1) * x) * (1 - q ^ (m.1 i + 1)) ^ k[i] := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hle_den (pow_nonneg h1qm.le _)
    exact div_le_div_of_nonneg_left (pow_nonneg hq0.le _) (pow_pos h1qm _) hmul_den
  have hlim : ∀ m, Tendsto (fun x : ℝ ↦ F x m) (𝓝[<] 1) (𝓝 (bound m)) := fun m ↦ by
    have hcongr : (fun x : ℝ ↦ F x m) =ᶠ[𝓝[<] (1 : ℝ)]
        fun x : ℝ ↦ ∏ i : Fin k.length, q ^ ((m.1 i + 1) * k[i]) /
          ((1 - q ^ (m.1 i + 1) * x) * (1 - q ^ (m.1 i + 1)) ^ k[i]) := by
      refine h_ev.mono fun x ⟨hx0, hx1⟩ ↦ ?_
      exact connectedSumTerm_nil_right hq0 hq1 (abs_lt.mpr ⟨by linarith, hx1⟩) k m _
    refine Tendsto.congr' hcongr.symm ?_
    rw [hbound_eq' m]
    refine tendsto_finsetProd Finset.univ fun i _ ↦ ?_
    have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) :=
      (continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds
    have hden_lim : Tendsto (fun x : ℝ ↦
        (1 - q ^ (m.1 i + 1) * x) * (1 - q ^ (m.1 i + 1)) ^ k[i])
        (𝓝[<] 1) (𝓝 ((1 - q ^ (m.1 i + 1)) ^ (k[i] + 1))) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 - q ^ (m.1 i + 1) * x) (𝓝[<] 1)
          (𝓝 (1 - q ^ (m.1 i + 1))) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := q ^ (m.1 i + 1))).mul hid)
      simpa [pow_succ'] using h1.mul tendsto_const_nhds
    have hden_ne : (1 - q ^ (m.1 i + 1)) ^ (k[i] + 1) ≠ 0 :=
      (pow_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero _))) _).ne'
    exact tendsto_const_nhds.div hden_lim hden_ne
  rw [bradleyZhaoQMZV_def, ← castM.tsum_eq]
  exact tendsto_tsum_of_dominated_convergence hbound_sum hlim hnorm

/-- Variant of `tendsto_connectedSum_nil_right_one` with limit restricted to `Set.Ioo (-1) 1`. -/
theorem tendsto_connectedSum_nil_right_one_Ioo {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {k : List ℕ} (hk : IsSZAdmissible k) :
    Tendsto (fun x : ℝ ↦ connectedSum q k [] x) (𝓝[Set.Ioo (-1) 1] 1)
      (𝓝 (bradleyZhaoQMZV q (k.map (· + 1)))) :=
  (tendsto_connectedSum_nil_right_one hq0 hq1 hk).mono_left
    (nhdsWithin_mono 1 Set.Ioo_subset_Iio_self)

end Papers.arxiv_2111_00058

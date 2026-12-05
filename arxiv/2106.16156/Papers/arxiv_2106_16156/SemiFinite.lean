module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Ming Zhu, "A semi-finite proof of
   Jacobi's triple product identity", arXiv:2106.16156 (v1), https://arxiv.org/abs/2106.16156.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QGauss

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Semi-Finite $q$-Series Identity via Euler's $q$-Exponential

Formalization of the definitions, Euler $q$-exponential specialization, and semi-finite identity
from Section 1 and Section 2 of Jun-Ming Zhu,
*A semi-finite proof of Jacobi's triple product identity*, `arXiv:2106.16156v1`.

All $q$-Pochhammer symbols reuse the canonical upstream definitions `TauCeti.qPochhammer`,
`TauCeti.qPochhammerInf`, and `QCalculus.complexQPochhammer`. Euler's $q$-exponential identities
are obtained from `QCalculus.hasSum_euler_qPochhammerInf` and
`QCalculus.hasSum_inv_qPochhammer_mul_pow`.

## Main declarations

* `Papers.arxiv_2106_16156.tprod_one_sub_mul_pow_eq_qPochhammerInf`,
  `Papers.arxiv_2106_16156.complexQPochhammer_intCast_eq_div`: infinite-product and
  integer-order $q$-Pochhammer identities $(a; q)_\infty = \prod_{n=0}^\infty (1 - a q^n)$ and
  $(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$.
* `Papers.arxiv_2106_16156.complexQPochhammer_qPow_succ_ne_zero`: nonvanishing of
  $(q^{m + 1}; q)_n$ for $0 < \lVert q \rVert < 1$ and $n \ge -m$.
* `Papers.arxiv_2106_16156.inv_complexQPochhammer_qPow_succ_neg_of_le`,
  `Papers.arxiv_2106_16156.qPochhammer_qPow_succ_sub_eq_zero_of_lt`,
  `Papers.arxiv_2106_16156.inv_complexQPochhammer_qPow_succ_neg_of_lt`: evaluation of
  $1 / (q^{m + 1}; q)_{-n} = (q^{m + 1 - n}; q)_n$ for $n \le m$ and vanishing for $n > m$.
* `Papers.arxiv_2106_16156.summable_euler_pos`, `Papers.arxiv_2106_16156.hasSum_euler_pos`,
  `Papers.arxiv_2106_16156.tsum_euler_pos`: Euler's first $q$-exponential identity
  $(-z; q)_\infty = \sum_{n=0}^\infty q^{n(n-1)/2} z^n / (q; q)_n$.
* `Papers.arxiv_2106_16156.hasSum_euler_neg`, `Papers.arxiv_2106_16156.tsum_euler_neg`: Euler's
  second $q$-exponential identity $1 / (-z; q)_\infty = \sum_{n=0}^\infty (-1)^n z^n / (q; q)_n$
  for $\lVert z \rVert < 1$.
* `Papers.arxiv_2106_16156.semiFinite_tsum_shift`,
  `Papers.arxiv_2106_16156.semiFinite_tsum_factor`,
  `Papers.arxiv_2106_16156.semiFinite_identity`,
  `Papers.arxiv_2106_16156.summable_semiFinite`,
  `Papers.arxiv_2106_16156.hasSum_semiFinite_identity`: Zhu's semi-finite identity relating
  $\sum_{n=-m}^\infty q^{n(n-1)/2} z^n / (q^{m+1}; q)_n$ to $(q; q)_m (-q/z; q)_m (-z; q)_\infty$.
* `Papers.arxiv_2106_16156.semiFinite_split`: decomposition of the semi-finite bilateral sum
  into nonnegative and negative index sums.

## Source correspondence

* `main.tex` (Section 1, unnumbered $q$-Pochhammer definitions):
  `tprod_one_sub_mul_pow_eq_qPochhammerInf`, `complexQPochhammer_intCast_eq_div`.
* `main.tex` (Section 1, eq. (1.2)):
  `summable_euler_pos`, `hasSum_euler_pos`, `tsum_euler_pos`.
* `main.tex` (Section 1, unnumbered second $q$-exponential display):
  `hasSum_euler_neg`, `tsum_euler_neg`.
* `main.tex` (Section 2, eq. (2.1)):
  `semiFinite_tsum_shift`, `semiFinite_tsum_factor`, `semiFinite_identity`,
  `summable_semiFinite`, `hasSum_semiFinite_identity`.
* `main.tex` (Section 2, unnumbered branch decomposition):
  `inv_complexQPochhammer_qPow_succ_neg_of_le`, `qPochhammer_qPow_succ_sub_eq_zero_of_lt`,
  `inv_complexQPochhammer_qPow_succ_neg_of_lt`, `semiFinite_split`.
-/

public section

namespace Papers.arxiv_2106_16156

open Filter

/-! ### Integer-order $q$-Pochhammer properties -/

section QPochhammerInt

/-- Infinite product form $(a; q)_\infty = \prod_{n=0}^\infty (1 - a q^n)$ for
$\lVert q \rVert < 1$. -/
theorem tprod_one_sub_mul_pow_eq_qPochhammerInf {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    (∏' n : ℕ, (1 - a * q ^ n)) = TauCeti.qPochhammerInf a q := by
  have hm := (TauCeti.multipliable_one_sub_pow_mul hq a).hasProd.zero_mul
    (f := fun n : ℕ ↦ 1 - q ^ n * a)
  rw [pow_zero, one_mul, ← TauCeti.qPochhammerInf_def] at hm
  have hp : HasProd (fun n : ℕ ↦ 1 - a * q ^ n) (TauCeti.qPochhammerInf a q) := by
    refine hm.congr fun s ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp only
    rw [mul_comm]
  exact hp.tprod_eq

/-- Integer-order $q$-Pochhammer formula $(a; q)_n = (a; q)_\infty / (a q^n; q)_\infty$ for
$n \in \mathbb{Z}$. -/
theorem complexQPochhammer_intCast_eq_div (a q : ℂ) (n : ℤ) :
    QCalculus.complexQPochhammer a q (n : ℂ) =
      TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ n) q := by
  rw [QCalculus.complexQPochhammer_def, Complex.cpow_intCast]

private lemma qPochhammerInf_qPow_pos_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {r : ℕ} (hr : 0 < r) :
    TauCeti.qPochhammerInf (q ^ r) q ≠ 0 :=
  TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq
    (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hr.ne')

/-- For $0 < \lVert q \rVert < 1$, $m \in \mathbb{N}$, and $n \in \mathbb{Z}$ with $n \ge -m$,
the integer-order $q$-Pochhammer symbol $(q^{m + 1}; q)_n$ is nonzero. -/
theorem complexQPochhammer_qPow_succ_ne_zero {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℕ)
    {n : ℤ} (hn : -(m : ℤ) ≤ n) :
    QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ) ≠ 0 := by
  rw [complexQPochhammer_intCast_eq_div]
  have hnum : TauCeti.qPochhammerInf (q ^ (m + 1)) q ≠ 0 :=
    qPochhammerInf_qPow_pos_ne_zero hq (Nat.succ_pos m)
  let r : ℕ := ((m + 1 : ℤ) + n).toNat
  have hr_pos : 0 < r := by omega
  have hr_cast : (r : ℤ) = (m + 1 : ℤ) + n := by omega
  have hpow : q ^ (m + 1) * q ^ n = q ^ r := by
    rw [← zpow_natCast q (m + 1), ← zpow_add₀ hq0, Nat.cast_add, Nat.cast_one, ← hr_cast,
      zpow_natCast]
  rw [hpow]
  exact div_ne_zero hnum (qPochhammerInf_qPow_pos_ne_zero hq hr_pos)

/-- For $0 < \lVert q \rVert < 1$ and $k \le m$,
$(q^{m + 1}; q)_{-k} = (q^{m + 1 - k}; q)_k^{-1}$. -/
theorem complexQPochhammer_qPow_succ_neg_eq_inv_qPochhammer {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {m k : ℕ} (hk : k ≤ m) :
    QCalculus.complexQPochhammer (q ^ (m + 1)) q ((-(k : ℤ) : ℤ) : ℂ) =
      (TauCeti.qPochhammer (q ^ (m + 1 - k)) q k)⁻¹ := by
  rw [complexQPochhammer_intCast_eq_div]
  have hpow : q ^ (m + 1) * q ^ (-(k : ℤ)) = q ^ (m + 1 - k) := by
    rw [← zpow_natCast q (m + 1), ← zpow_add₀ hq0,
      show ((m + 1 : ℕ) : ℤ) + -(k : ℤ) = ((m + 1 - k : ℕ) : ℤ) by omega, zpow_natCast]
  have hmul : q ^ (m + 1 - k) * q ^ k = q ^ (m + 1) := by
    rw [← pow_add, show m + 1 - k + k = m + 1 by omega]
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q ^ (m + 1 - k)) k
  rw [hmul] at hfac
  have hne : TauCeti.qPochhammerInf (q ^ (m + 1)) q ≠ 0 :=
    qPochhammerInf_qPow_pos_ne_zero hq (Nat.succ_pos m)
  have hpk_ne : TauCeti.qPochhammer (q ^ (m + 1 - k)) q k ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hfac
    exact qPochhammerInf_qPow_pos_ne_zero hq (by omega : 0 < m + 1 - k) hfac
  rw [hpow, hfac]
  field_simp [hne, hpk_ne]

/-- For $0 < \lVert q \rVert < 1$ and $k \le m$,
$(q^{m + 1}; q)_{-k}^{-1} = (q^{m + 1 - k}; q)_k$. -/
theorem inv_complexQPochhammer_qPow_succ_neg_of_le {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {m k : ℕ} (hk : k ≤ m) :
    (QCalculus.complexQPochhammer (q ^ (m + 1)) q ((-(k : ℤ) : ℤ) : ℂ))⁻¹ =
      TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - k)) q k := by
  rw [complexQPochhammer_qPow_succ_neg_eq_inv_qPochhammer hq hq0 hk, inv_inv,
    show ((m + 1 : ℤ) - k) = ((m + 1 - k : ℕ) : ℤ) by omega, zpow_natCast]

/-- For $q \ne 0$ and $k > m$, the finite $q$-Pochhammer symbol $(q^{m + 1 - k}; q)_k$ vanishes.
-/
theorem qPochhammer_qPow_succ_sub_eq_zero_of_lt {q : ℂ} (hq0 : q ≠ 0) {m k : ℕ} (hk : m < k) :
    TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - k)) q k = 0 := by
  have hexp : (m + 1 : ℤ) - k = -((k - (m + 1) : ℕ) : ℤ) := by omega
  rw [hexp]
  exact QCalculus.qPochhammer_zpow_neg_eq_zero_of_lt hq0 (by omega)

/-- For $\lVert q \rVert < 1$, $q \ne 0$, and $k > m$, $(q^{m + 1}; q)_{-k}^{-1} = 0$. -/
theorem inv_complexQPochhammer_qPow_succ_neg_of_lt {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    {m k : ℕ} (hk : m < k) :
    (QCalculus.complexQPochhammer (q ^ (m + 1)) q ((-(k : ℤ) : ℤ) : ℂ))⁻¹ = 0 := by
  rw [complexQPochhammer_intCast_eq_div]
  have hpow : q ^ (m + 1) * q ^ (-(k : ℤ)) = q ^ ((m + 1 : ℤ) - k) := by
    rw [← zpow_natCast q (m + 1), ← zpow_add₀ hq0, Nat.cast_add, Nat.cast_one, sub_eq_add_neg]
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q ^ ((m + 1 : ℤ) - k)) k
  rw [qPochhammer_qPow_succ_sub_eq_zero_of_lt hq0 hk, zero_mul] at hfac
  rw [hpow, hfac, div_zero, inv_zero]

/-- Multiplicative shift identity $(q^{m + 1}; q)_{n - m} = (q^{m + 1}; q)_{-m} (q; q)_n$ for
$0 < \lVert q \rVert < 1$ and $m, n \in \mathbb{N}$. -/
theorem complexQPochhammer_qPow_succ_sub_eq_mul {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m n : ℕ) :
    QCalculus.complexQPochhammer (q ^ (m + 1)) q (((n : ℤ) - m : ℤ) : ℂ) =
      QCalculus.complexQPochhammer (q ^ (m + 1)) q ((-(m : ℤ) : ℤ) : ℂ) *
        TauCeti.qPochhammer q q n := by
  rw [complexQPochhammer_intCast_eq_div, complexQPochhammer_intCast_eq_div]
  have hpow1 : q ^ (m + 1) * q ^ ((n : ℤ) - m) = q ^ (n + 1) := by
    rw [← zpow_natCast q (m + 1), ← zpow_add₀ hq0,
      show ((m + 1 : ℕ) : ℤ) + ((n : ℤ) - m) = ((n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
  have hpow2 : q ^ (m + 1) * q ^ (-(m : ℤ)) = q := by
    rw [← zpow_natCast q (m + 1), ← zpow_add₀ hq0,
      show ((m + 1 : ℕ) : ℤ) + -(m : ℤ) = 1 by omega, zpow_one]
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q n
  rw [show q * q ^ n = q ^ (n + 1) by rw [← pow_succ']] at hfac
  have hq1 : TauCeti.qPochhammerInf q q ≠ 0 := by
    simpa only [pow_one] using qPochhammerInf_qPow_pos_ne_zero hq zero_lt_one
  have hqn1 : TauCeti.qPochhammerInf (q ^ (n + 1)) q ≠ 0 :=
    qPochhammerInf_qPow_pos_ne_zero hq (Nat.succ_pos n)
  have hqqn : TauCeti.qPochhammer q q n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  rw [hpow1, hpow2, hfac]
  field_simp [hq1, hqn1, hqqn]

end QPochhammerInt

/-! ### Euler's $q$-exponential identity and Zhu's semi-finite identity -/

section SemiFinite

private lemma nat_mul_pred_div_two_eq_choose_two (n : ℕ) : n * (n - 1) / 2 = n.choose 2 :=
  (Nat.choose_two_right n).symm

/-- Summability of Euler's $q$-exponential series
$\sum_{n=0}^\infty q^{n(n-1)/2} z^n / (q; q)_n$ for $\lVert q \rVert < 1$ and $z \in \mathbb{C}$.
-/
theorem summable_euler_pos {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable fun n : ℕ ↦ q ^ (n * (n - 1) / 2) * z ^ n / TauCeti.qPochhammer q q n := by
  refine (QCalculus.summable_norm_euler_qPochhammerInf hq (-z)).of_norm.congr fun n ↦ ?_
  rw [nat_mul_pred_div_two_eq_choose_two, neg_eq_neg_one_mul z, mul_pow, mul_assoc,
    mul_left_comm (q ^ n.choose 2), ← mul_assoc ((-1 : ℂ) ^ n), ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]

/-- Euler's $q$-exponential identity (`HasSum` form): for $\lVert q \rVert < 1$ and
$z \in \mathbb{C}$,
$\sum_{n=0}^\infty \frac{q^{n(n-1)/2} z^n}{(q; q)_n} = (-z; q)_\infty$. -/
theorem hasSum_euler_pos {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    HasSum (fun n : ℕ ↦ q ^ (n * (n - 1) / 2) * z ^ n / TauCeti.qPochhammer q q n)
      (TauCeti.qPochhammerInf (-z) q) := by
  refine (QCalculus.hasSum_euler_qPochhammerInf hq (-z)).congr_fun fun n ↦ ?_
  rw [nat_mul_pred_div_two_eq_choose_two, neg_eq_neg_one_mul z, mul_pow, mul_assoc,
    mul_left_comm (q ^ n.choose 2), ← mul_assoc ((-1 : ℂ) ^ n), ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]

/-- Euler's $q$-exponential identity (`tsum` form): for $\lVert q \rVert < 1$ and
$z \in \mathbb{C}$,
$(-z; q)_\infty = \sum_{n=0}^\infty \frac{q^{n(n-1)/2} z^n}{(q; q)_n}$. -/
theorem tsum_euler_pos {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    TauCeti.qPochhammerInf (-z) q =
      ∑' n : ℕ, q ^ (n * (n - 1) / 2) * z ^ n / TauCeti.qPochhammer q q n :=
  (hasSum_euler_pos hq z).tsum_eq.symm

/-- Euler's second $q$-exponential identity (`HasSum` form): for $\lVert q \rVert < 1$ and
$\lVert z \rVert < 1$,
$\sum_{n=0}^\infty \frac{(-1)^n z^n}{(q; q)_n} = \frac{1}{(-z; q)_\infty}$. -/
theorem hasSum_euler_neg {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * z ^ n / TauCeti.qPochhammer q q n)
      (1 / TauCeti.qPochhammerInf (-z) q) := by
  have hneg : ‖-z‖ < 1 := by rwa [norm_neg]
  refine (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hneg).congr_fun fun n ↦ ?_
  rw [neg_eq_neg_one_mul z, mul_pow]

/-- Euler's second $q$-exponential identity (`tsum` form): for $\lVert q \rVert < 1$ and
$\lVert z \rVert < 1$,
$\frac{1}{(-z; q)_\infty} = \sum_{n=0}^\infty \frac{(-1)^n z^n}{(q; q)_n}$. -/
theorem tsum_euler_neg {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    1 / TauCeti.qPochhammerInf (-z) q =
      ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n / TauCeti.qPochhammer q q n :=
  (hasSum_euler_neg hq hz).tsum_eq.symm

private lemma int_sub_mul_pred_div_two (m n : ℕ) :
    ((n : ℤ) - m) * ((n : ℤ) - m - 1) / 2 =
      ((m * (m + 1) / 2 : ℕ) : ℤ) + ((n * (n - 1) / 2 : ℕ) : ℤ) - (m : ℤ) * n := by
  have hm : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
    have hev : Even (m * (m + 1)) := by
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (r + r + 1), by ring⟩
      · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
    exact Nat.mul_div_cancel' hev.two_dvd
  have hn : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hk : 2 * (((n : ℤ) - m) * ((n : ℤ) - m - 1) / 2) = ((n : ℤ) - m) * ((n : ℤ) - m - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self ((n : ℤ) - m)).two_dvd
  have hnat : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    cases n with
    | zero => simp
    | succ n => push_cast; ring
  have h2 : 2 * (((n : ℤ) - m) * ((n : ℤ) - m - 1) / 2) =
      2 * (((m * (m + 1) / 2 : ℕ) : ℤ) + ((n * (n - 1) / 2 : ℕ) : ℤ) - (m : ℤ) * n) := by
    have hm' : 2 * ((m * (m + 1) / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by exact_mod_cast hm
    have hn' : 2 * ((n * (n - 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
      rw [← hnat]; exact_mod_cast hn
    calc 2 * (((n : ℤ) - m) * ((n : ℤ) - m - 1) / 2)
        = ((n : ℤ) - m) * ((n : ℤ) - m - 1) := hk
      _ = (m : ℤ) * ((m : ℤ) + 1) + (n : ℤ) * ((n : ℤ) - 1) - 2 * ((m : ℤ) * n) := by ring
      _ = 2 * ((m * (m + 1) / 2 : ℕ) : ℤ) + 2 * ((n * (n - 1) / 2 : ℕ) : ℤ) -
            2 * ((m : ℤ) * n) := by rw [hm', hn']
      _ = 2 * (((m * (m + 1) / 2 : ℕ) : ℤ) + ((n * (n - 1) / 2 : ℕ) : ℤ) - (m : ℤ) * n) := by
            ring
  exact Int.eq_of_mul_eq_mul_left (by norm_num : (2 : ℤ) ≠ 0) h2

private def iciNegEquiv (m : ℕ) : ℕ ≃ {n : ℤ // -(m : ℤ) ≤ n} where
  toFun n := ⟨(n : ℤ) - m, by omega⟩
  invFun k := (k.1 + m).toNat
  left_inv n := by dsimp only; omega
  right_inv k := by apply Subtype.ext; dsimp only; omega

/-- Index-shift step in Zhu's semi-finite identity for $q, z \in \mathbb{C}$ and $m \in \mathbb{N}$:
$\sum_{n=-m}^\infty \frac{q^{n(n-1)/2} z^n}{(q^{m+1}; q)_n} =
\sum_{n=0}^\infty \frac{q^{(n-m)(n-m-1)/2} z^{n-m}}{(q^{m+1}; q)_{n-m}}$. -/
theorem semiFinite_tsum_shift (q z : ℂ) (m : ℕ) :
    (∑' n : {n : ℤ // -(m : ℤ) ≤ n},
        q ^ (n.1 * (n.1 - 1) / 2) * z ^ n.1 /
          QCalculus.complexQPochhammer (q ^ (m + 1)) q (n.1 : ℂ)) =
      ∑' n : ℕ,
        q ^ (((n : ℤ) - m) * ((n : ℤ) - m - 1) / 2) * z ^ ((n : ℤ) - m) /
          QCalculus.complexQPochhammer (q ^ (m + 1)) q (((n : ℤ) - m : ℤ) : ℂ) :=
  (iciNegEquiv m).tsum_eq
    (fun k : {n : ℤ // -(m : ℤ) ≤ n} ↦
      q ^ (k.1 * (k.1 - 1) / 2) * z ^ k.1 /
        QCalculus.complexQPochhammer (q ^ (m + 1)) q (k.1 : ℂ)) |>.symm

private lemma semiFinite_shifted_term_eq {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0)
    (m n : ℕ) :
    q ^ (((n : ℤ) - m) * ((n : ℤ) - m - 1) / 2) * z ^ ((n : ℤ) - m) /
        QCalculus.complexQPochhammer (q ^ (m + 1)) q (((n : ℤ) - m : ℤ) : ℂ) =
      (q ^ (m * (m + 1) / 2) * z ^ (-(m : ℤ)) /
          QCalculus.complexQPochhammer (q ^ (m + 1)) q ((-(m : ℤ) : ℤ) : ℂ)) *
        (q ^ (n * (n - 1) / 2) * (z * q ^ (-(m : ℤ))) ^ n / TauCeti.qPochhammer q q n) := by
  have hqpow : q ^ (((n : ℤ) - m) * ((n : ℤ) - m - 1) / 2) =
      q ^ (m * (m + 1) / 2) * q ^ (n * (n - 1) / 2) * (q ^ (-(m : ℤ))) ^ n := by
    rw [int_sub_mul_pred_div_two m n, sub_eq_add_neg, zpow_add₀ hq0, zpow_add₀ hq0, zpow_natCast,
      zpow_natCast, ← zpow_natCast (q ^ (-(m : ℤ))) n, ← zpow_mul]
    congr 1
    rw [neg_mul]
  have hzpow : z ^ ((n : ℤ) - m) = z ^ (-(m : ℤ)) * z ^ n := by
    rw [sub_eq_add_neg, add_comm, zpow_add₀ hz, zpow_natCast]
  have hpoch := complexQPochhammer_qPow_succ_sub_eq_mul hq hq0 m n
  have hden1 : QCalculus.complexQPochhammer (q ^ (m + 1)) q ((-(m : ℤ) : ℤ) : ℂ) ≠ 0 :=
    complexQPochhammer_qPow_succ_ne_zero hq hq0 m le_rfl
  have hden2 : TauCeti.qPochhammer q q n ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  rw [hqpow, hzpow, hpoch, mul_pow]
  field_simp [hden1, hden2]

/-- Factorization step in Zhu's semi-finite identity for $0 < \lVert q \rVert < 1$, $z \ne 0$,
and $m \in \mathbb{N}$: pulling out $q^{m(m+1)/2} z^{-m} / (q^{m+1}; q)_{-m}$ reduces the shifted
sum to Euler's $q$-exponential series at $z q^{-m}$. -/
theorem semiFinite_tsum_factor {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) (m : ℕ) :
    (∑' n : ℕ,
        q ^ (((n : ℤ) - m) * ((n : ℤ) - m - 1) / 2) * z ^ ((n : ℤ) - m) /
          QCalculus.complexQPochhammer (q ^ (m + 1)) q (((n : ℤ) - m : ℤ) : ℂ)) =
      (q ^ (m * (m + 1) / 2) * z ^ (-(m : ℤ)) /
          QCalculus.complexQPochhammer (q ^ (m + 1)) q ((-(m : ℤ) : ℤ) : ℂ)) *
        ∑' n : ℕ, q ^ (n * (n - 1) / 2) * (z * q ^ (-(m : ℤ))) ^ n / TauCeti.qPochhammer q q n := by
  rw [← tsum_mul_left]
  exact tsum_congr fun n ↦ semiFinite_shifted_term_eq hq hq0 hz m n

/-- Zhu's semi-finite identity: for $0 < \lVert q \rVert < 1$, $z \ne 0$, and $m \in \mathbb{N}$,
$$\sum_{n = -m}^{\infty} \frac{q^{n(n-1)/2} z^n}{(q^{m+1}; q)_n} =
(q; q)_m (-q/z; q)_m (-z; q)_\infty.$$ -/
theorem semiFinite_identity {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) (m : ℕ) :
    (∑' n : {n : ℤ // -(m : ℤ) ≤ n},
        q ^ (n.1 * (n.1 - 1) / 2) * z ^ n.1 /
          QCalculus.complexQPochhammer (q ^ (m + 1)) q (n.1 : ℂ)) =
      TauCeti.qPochhammer q q m * TauCeti.qPochhammer (-q / z) q m *
        TauCeti.qPochhammerInf (-z) q := by
  rw [semiFinite_tsum_shift, semiFinite_tsum_factor hq hq0 hz m,
    ← tsum_euler_pos hq (z * q ^ (-(m : ℤ)))]
  have hinv :
      (QCalculus.complexQPochhammer (q ^ (m + 1)) q ((-(m : ℤ) : ℤ) : ℂ))⁻¹ =
        TauCeti.qPochhammer q q m := by
    simpa [Nat.sub_self, pow_one] using inv_complexQPochhammer_qPow_succ_neg_of_le hq hq0 le_rfl
  have hpoch_shift : TauCeti.qPochhammerInf (-(z * q ^ (-(m : ℤ)))) q =
      TauCeti.qPochhammer (-z * q ^ (-(m : ℤ))) q m * TauCeti.qPochhammerInf (-z) q := by
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-z * q ^ (-(m : ℤ))) m
    have harg : -z * q ^ (-(m : ℤ)) * q ^ m = -z := by
      rw [mul_assoc, ← zpow_natCast q m, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]
    rw [harg] at hfac
    simpa only [neg_mul] using hfac
  have hrev := QCalculus.qPochhammer_mul_inv_pow_eq hq0 (neg_ne_zero.mpr hz) m
  have hrev' : q ^ (m * (m + 1) / 2) * z ^ (-(m : ℤ)) *
      TauCeti.qPochhammer (-z * q ^ (-(m : ℤ))) q m =
      TauCeti.qPochhammer (-q / z) q m := by
    simp only [zpow_neg, zpow_natCast, neg_mul]
    rw [show (m + 1).choose 2 = m * (m + 1) / 2 by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]] at hrev
    rw [show -z * (q ^ m)⁻¹ = -(z * (q ^ m)⁻¹) by ring, show (-z) ^ m = (-1 : ℂ) ^ m * z ^ m by
      rw [neg_eq_neg_one_mul z, mul_pow], show q / (-z) = -q / z by ring] at hrev
    rw [hrev]
    have hqm : q ^ (m * (m + 1) / 2) ≠ 0 := pow_ne_zero _ hq0
    have hzm : z ^ m ≠ 0 := pow_ne_zero _ hz
    have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc q ^ (m * (m + 1) / 2) * (z ^ m)⁻¹ *
          ((-1 : ℂ) ^ m * ((-1 : ℂ) ^ m * z ^ m) * (q ^ (m * (m + 1) / 2))⁻¹ *
            TauCeti.qPochhammer (-q / z) q m)
        = (q ^ (m * (m + 1) / 2) * (q ^ (m * (m + 1) / 2))⁻¹) *
            ((z ^ m)⁻¹ * z ^ m) * ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
            TauCeti.qPochhammer (-q / z) q m := by ring
      _ = TauCeti.qPochhammer (-q / z) q m := by
            rw [mul_inv_cancel₀ hqm, inv_mul_cancel₀ hzm, hsq, one_mul, one_mul, one_mul]
  rw [div_eq_mul_inv, hinv, hpoch_shift]
  calc (q ^ (m * (m + 1) / 2) * z ^ (-(m : ℤ)) * TauCeti.qPochhammer q q m) *
        (TauCeti.qPochhammer (-z * q ^ (-(m : ℤ))) q m * TauCeti.qPochhammerInf (-z) q)
      = TauCeti.qPochhammer q q m *
          (q ^ (m * (m + 1) / 2) * z ^ (-(m : ℤ)) *
            TauCeti.qPochhammer (-z * q ^ (-(m : ℤ))) q m) *
          TauCeti.qPochhammerInf (-z) q := by ring
    _ = TauCeti.qPochhammer q q m * TauCeti.qPochhammer (-q / z) q m *
          TauCeti.qPochhammerInf (-z) q := by rw [hrev']

/-- Summability of Zhu's semi-finite series
$\sum_{n = -m}^{\infty} \frac{q^{n(n-1)/2} z^n}{(q^{m+1}; q)_n}$ for $0 < \lVert q \rVert < 1$,
$z \ne 0$, and $m \in \mathbb{N}$. -/
theorem summable_semiFinite {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) (m : ℕ) :
    Summable fun n : {n : ℤ // -(m : ℤ) ≤ n} ↦
      q ^ (n.1 * (n.1 - 1) / 2) * z ^ n.1 /
        QCalculus.complexQPochhammer (q ^ (m + 1)) q (n.1 : ℂ) := by
  refine (iciNegEquiv m).summable_iff.mp ?_
  have hshift := (summable_euler_pos hq (z * q ^ (-(m : ℤ)))).mul_left
    (q ^ (m * (m + 1) / 2) * z ^ (-(m : ℤ)) /
      QCalculus.complexQPochhammer (q ^ (m + 1)) q ((-(m : ℤ) : ℤ) : ℂ))
  refine hshift.congr fun n ↦ ?_
  dsimp only [Function.comp_apply, iciNegEquiv, Equiv.coe_fn_mk]
  exact (semiFinite_shifted_term_eq hq hq0 hz m n).symm

/-- Zhu's semi-finite identity (`HasSum` form): for $0 < \lVert q \rVert < 1$, $z \ne 0$, and
$m \in \mathbb{N}$,
$$\sum_{n = -m}^{\infty} \frac{q^{n(n-1)/2} z^n}{(q^{m+1}; q)_n} =
(q; q)_m (-q/z; q)_m (-z; q)_\infty.$$ -/
theorem hasSum_semiFinite_identity {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) (m : ℕ) :
    HasSum
      (fun n : {n : ℤ // -(m : ℤ) ≤ n} ↦
        q ^ (n.1 * (n.1 - 1) / 2) * z ^ n.1 /
          QCalculus.complexQPochhammer (q ^ (m + 1)) q (n.1 : ℂ))
      (TauCeti.qPochhammer q q m * TauCeti.qPochhammer (-q / z) q m *
        TauCeti.qPochhammerInf (-z) q) := by
  rw [← semiFinite_identity hq hq0 hz m]
  exact (summable_semiFinite hq hq0 hz m).hasSum

private lemma int_neg_succ_mul_pred_div_two (n : ℕ) :
    (-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) - 1) / 2 = (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) := by
  have hev : Even ((n + 1) * (n + 2)) := by
    rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨(2 * r + 1) * (r + 1), by ring⟩
    · exact ⟨(r + 1) * (2 * r + 3), by ring⟩
  have h2nat : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) := Nat.mul_div_cancel' hev.two_dvd
  have h2int : 2 * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) =
      (-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) - 1) := by
    have h' : 2 * (((n + 1) * (n + 2) / 2 : ℕ) : ℤ) = (((n + 1) * (n + 2) : ℕ) : ℤ) := by
      exact_mod_cast h2nat
    rw [h']
    push_cast
    ring
  have hdiv : 2 * ((-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) - 1) / 2) =
      (-((n + 1 : ℕ) : ℤ)) * (-((n + 1 : ℕ) : ℤ) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self (-((n + 1 : ℕ) : ℤ))).two_dvd
  exact Int.eq_of_mul_eq_mul_left (by norm_num : (2 : ℤ) ≠ 0) (hdiv.trans h2int.symm)

private lemma nat_mul_pred_div_two_zpow (q : ℂ) (n : ℕ) :
    q ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) = q ^ (n * (n - 1) / 2) := by
  have hnat : ((n * (n - 1) : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    cases n with
    | zero => simp
    | succ n => push_cast; ring
  have h2nat : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have h2int : 2 * ((n : ℤ) * ((n : ℤ) - 1) / 2) = (n : ℤ) * ((n : ℤ) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self (n : ℤ)).two_dvd
  have hexp : (n : ℤ) * ((n : ℤ) - 1) / 2 = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
    refine Int.eq_of_mul_eq_mul_left (by norm_num : (2 : ℤ) ≠ 0) ?_
    rw [h2int, ← hnat]
    exact_mod_cast h2nat.symm
  rw [hexp, zpow_natCast]

private def iciSplitEquiv (m : ℕ) : {n : ℤ // -(m : ℤ) ≤ n} ≃ ℕ ⊕ Fin m where
  toFun k :=
    if hk : 0 ≤ k.1 then Sum.inl k.1.toNat
    else Sum.inr ⟨(-k.1).toNat - 1, by have := k.2; omega⟩
  invFun
    | Sum.inl n => ⟨(n : ℤ), by omega⟩
    | Sum.inr j => ⟨-((j.1 + 1 : ℕ) : ℤ), by omega⟩
  left_inv k := by
    by_cases hk : 0 ≤ k.1
    · simp only [hk, ↓reduceDIte]
      refine Subtype.ext ?_
      dsimp only
      omega
    · simp only [hk, ↓reduceDIte]
      refine Subtype.ext ?_
      have := k.2
      dsimp only
      omega
  right_inv x := by
    rcases x with n | j
    · simp only [Nat.cast_nonneg, ↓reduceDIte, Int.toNat_natCast]
    · have hnot : ¬ (0 : ℤ) ≤ -((j.1 + 1 : ℕ) : ℤ) := by omega
      simp only [hnot, ↓reduceDIte]
      refine congrArg Sum.inr (Fin.ext ?_)
      dsimp only
      omega

/-- Summability of the nonnegative tail
$\sum_{n=0}^\infty q^{n(n-1)/2} z^n / (q^{m+1}; q)_n$ for $0 < \lVert q \rVert < 1$, $z \ne 0$,
and $m \in \mathbb{N}$. -/
theorem summable_semiFinite_pos {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) (m : ℕ) :
    Summable fun n : ℕ ↦
      q ^ (n * (n - 1) / 2) * z ^ n /
        QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ) := by
  have hshift := (summable_euler_pos hq (z * q ^ (-(m : ℤ)))).mul_left
    (q ^ (m * (m + 1) / 2) * z ^ (-(m : ℤ)) /
      QCalculus.complexQPochhammer (q ^ (m + 1)) q ((-(m : ℤ) : ℤ) : ℂ))
  have hfull : Summable fun n : ℕ ↦
      q ^ (((n : ℤ) - m) * ((n : ℤ) - m - 1) / 2) * z ^ ((n : ℤ) - m) /
        QCalculus.complexQPochhammer (q ^ (m + 1)) q (((n : ℤ) - m : ℤ) : ℂ) :=
    hshift.congr fun n ↦ (semiFinite_shifted_term_eq hq hq0 hz m n).symm
  have hcomp : Summable fun n : ℕ ↦
      q ^ (((n + m : ℕ) : ℤ) - m |> fun k ↦ k * (k - 1) / 2) *
        z ^ (((n + m : ℕ) : ℤ) - m) /
        QCalculus.complexQPochhammer (q ^ (m + 1)) q ((((n + m : ℕ) : ℤ) - m : ℤ) : ℂ) :=
    hfull.comp_injective (add_left_injective m)
  refine hcomp.congr fun n ↦ ?_
  have hsub : ((n + m : ℕ) : ℤ) - m = (n : ℤ) := by omega
  simp only [hsub, nat_mul_pred_div_two_zpow, zpow_natCast, Int.cast_natCast]

/-- Decomposition of the semi-finite sum into its nonnegative and negative index branches for
$0 < \lVert q \rVert < 1$, $z \ne 0$, and $m \in \mathbb{N}$:
$$\sum_{n = -m}^{\infty} \frac{q^{n(n-1)/2} z^n}{(q^{m+1}; q)_n} =
\sum_{n = 0}^{\infty} \frac{q^{n(n-1)/2} z^n}{(q^{m+1}; q)_n} +
\sum_{n = 1}^{\infty} (q^{m + 1 - n}; q)_n q^{n(n+1)/2} z^{-n}.$$ -/
theorem semiFinite_split {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) (m : ℕ) :
    (∑' n : {n : ℤ // -(m : ℤ) ≤ n},
        q ^ (n.1 * (n.1 - 1) / 2) * z ^ n.1 /
          QCalculus.complexQPochhammer (q ^ (m + 1)) q (n.1 : ℂ)) =
      (∑' n : ℕ,
          q ^ (n * (n - 1) / 2) * z ^ n /
            QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ)) +
        ∑' n : ℕ,
          TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1) *
            q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ)) := by
  let f : {n : ℤ // -(m : ℤ) ≤ n} → ℂ := fun n ↦
    q ^ (n.1 * (n.1 - 1) / 2) * z ^ n.1 / QCalculus.complexQPochhammer (q ^ (m + 1)) q (n.1 : ℂ)
  have hpos : Summable fun n : ℕ ↦ f ((iciSplitEquiv m).symm (Sum.inl n)) := by
    refine (summable_semiFinite_pos hq hq0 hz m).congr fun n ↦ ?_
    dsimp only [f, iciSplitEquiv, Equiv.coe_fn_symm_mk]
    rw [nat_mul_pred_div_two_zpow, zpow_natCast, Int.cast_natCast]
  have hneg : Summable fun j : Fin m ↦ f ((iciSplitEquiv m).symm (Sum.inr j)) :=
    Summable.of_finite
  have hsum_split : (∑' k : {n : ℤ // -(m : ℤ) ≤ n}, f k) =
      (∑' n : ℕ, f ((iciSplitEquiv m).symm (Sum.inl n))) +
        ∑ j : Fin m, f ((iciSplitEquiv m).symm (Sum.inr j)) := by
    have hfin : (∑' j : Fin m, f ((iciSplitEquiv m).symm (Sum.inr j))) =
        ∑ j : Fin m, f ((iciSplitEquiv m).symm (Sum.inr j)) := tsum_fintype _
    rw [← (iciSplitEquiv m).symm.tsum_eq f, Summable.tsum_sum hpos hneg, hfin]
  have hpos_eq : (∑' n : ℕ, f ((iciSplitEquiv m).symm (Sum.inl n))) =
      ∑' n : ℕ,
        q ^ (n * (n - 1) / 2) * z ^ n /
          QCalculus.complexQPochhammer (q ^ (m + 1)) q (n : ℂ) := by
    refine tsum_congr fun n ↦ ?_
    dsimp only [f, iciSplitEquiv, Equiv.coe_fn_symm_mk]
    rw [nat_mul_pred_div_two_zpow, zpow_natCast, Int.cast_natCast]
  have hneg_eq : (∑ j : Fin m, f ((iciSplitEquiv m).symm (Sum.inr j))) =
      ∑' n : ℕ,
        TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1) *
          q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ)) := by
    have hfin : (∑ j : Fin m, f ((iciSplitEquiv m).symm (Sum.inr j))) =
        ∑ n ∈ Finset.range m,
          TauCeti.qPochhammer (q ^ ((m + 1 : ℤ) - ((n + 1 : ℕ) : ℤ))) q (n + 1) *
            q ^ ((n + 1) * (n + 2) / 2) * z ^ (-((n + 1 : ℕ) : ℤ)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [f, iciSplitEquiv, Equiv.coe_fn_symm_mk]
      have hle : j.1 + 1 ≤ m := j.2
      rw [div_eq_mul_inv, inv_complexQPochhammer_qPow_succ_neg_of_le hq hq0 hle,
        int_neg_succ_mul_pred_div_two, zpow_natCast]
      ring
    rw [hfin]
    refine (tsum_eq_sum fun n hn ↦ ?_).symm
    rw [Finset.mem_range, not_lt] at hn
    rw [qPochhammer_qPow_succ_sub_eq_zero_of_lt hq0 (Nat.lt_succ_of_le hn), zero_mul, zero_mul]
  rw [hsum_split, hpos_eq, hneg_eq]

end SemiFinite

end Papers.arxiv_2106_16156

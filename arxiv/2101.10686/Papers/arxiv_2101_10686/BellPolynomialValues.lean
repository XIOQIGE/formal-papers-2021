module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bai-Ni Guo, Dongkyu Lim, and Feng Qi, "Maclaurin's series expansions for positive integer powers
of inverse (hyperbolic) sine and related functions, specific values of partial Bell polynomials,
and two applications", arXiv:2101.10686 (v8), https://arxiv.org/abs/2101.10686v8,
DOI: 10.2298/AADM210401017G. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import Papers.arxiv_2101_10686.InverseSineSeries
public import Papers.arxiv_2101_10686.InverseTangentSeries

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Specific Values of Partial Bell Polynomials

This module defines the real exponential partial Bell polynomial `expBellPoly` on top of
`ordBellPoly` (`PaperLib.Combinatorics.Enumerative.BellPolynomial`) and proves the partial Bell
polynomial identities and closed-form evaluations of Bai-Ni Guo, Dongkyu Lim, and Feng Qi
(`arXiv:2101.10686v8`). All declarations reside in `namespace Papers.«arxiv-2101.10686»`:

1. **Scaling and linear-quadratic evaluations** (`expBellPoly_scale_mul`,
   `expBellPoly_linear_quad`):
   $$B_{n, k}(a b x_1, a b^2 x_2, \dots) = a^k b^n B_{n, k}(x_1, x_2, \dots), \qquad
     B_{n, k}(x, 1, 0, \dots) = \frac{1}{2^{n - k}} \frac{n!}{k!} \binom{k}{n - k} x^{2k - n}.$$
2. **Comtet's shift identity** (`expBellPoly_div_succ`):
   $$B_{n, k}\!\left(\frac{x_2}{2}, \frac{x_3}{3}, \dots\right)
     = \frac{n!}{(n + k)!} B_{n + k, k}(0, x_2, x_3, \dots).$$
3. **Oertel's inverse-sine sequence** (`expBellPoly_oertel_arcsin`): for $k, n \ge 1$ with
   $k \le 2n$,
   $$B_{2n, k}\!\left(0, \frac{1}{3}, 0, \frac{9}{5}, \dots,
       \frac{1 + (-1)^{k+1}}{2} \frac{[(2n - k)!!]^2}{2n - k + 2}\right)
     = (-1)^{n + k} \frac{(4n)!!}{(2n + k)!}
         \sum_{q = 1}^{k} (-1)^q \binom{2n + k}{k - q} Q(q, 2n; 2).$$
4. **Alternating and unsigned even-factorial sequences** (`expBellPoly_arctan_even`,
   `expBellPoly_arctan_odd`, `expBellPoly_artanh_even`, `expBellPoly_artanh_odd`): closed-form
   values of $B_{m + n, n}$ on $(0!, 0, \mp 2!, 0, 4!, 0, \mp 6!, \dots)$, with the factor
   $(2k + n - 1)!$ restored in the even-offset formulas, together with the counterexamples
   `expBellPoly_arctan_paper_false` and `expBellPoly_artanh_paper_false` at $n = 1, k = 1$.

## Source correspondence

All references are to `main.tex` (`arXiv:2101.10686v8`):
- `\label{Bell2nd-Dfn-Eq}` (lines 101–104): `expBellPoly`, `expBellPoly_def`.
- `\label{Bell-Oertel-closed-thm}`, `\label{Bell-Oertel-closed-Eq}` (lines 343–350):
  `oertelSeq`, `oertelSeq_def`, `oertelSeq_last_entry`, `expBellPoly_oertel_arcsin`.
- `\label{Bell(n-k)}`, `\label{Bell-x-1-0-eq}` (lines 964–972): `expBellPoly_scale_mul`,
  `expBellPoly_linear_quad`.
- `\label{Bell-Arctan-2k}`, `\label{Bell-Arctan-2k-1}` (lines 978–986):
  `arctanDerivSeq`, `arctanDerivSeq_def`, `expBellPoly_arctan_even`, `expBellPoly_arctan_odd`,
  `expBellPoly_arctan_paper_false`.
- `\label{Bell-Arctanh-2k}`, `\label{Bell-Arctanh-2k-1}` (lines 1026–1034):
  `artanhDerivSeq`, `artanhDerivSeq_def`, `expBellPoly_artanh_even`, `expBellPoly_artanh_odd`,
  `expBellPoly_artanh_paper_false`.

## Formalization notes

In `\label{Bell-Arctan-2k}` and `\label{Bell-Arctanh-2k}`, equating coefficients of $t^{k+n}$
between $B_{k+n, n} t^{k+n} / (k + n)!$ and $c(n, k / 2) t^{k+n} / (k + n)$ introduces a factor of
$(k + n)! / (k + n) = (k + n - 1)!$, which becomes $(2k + n - 1)!$ after substituting $k \mapsto
2k$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2101_10686

open Finset Polynomial Real
open scoped Nat

/-! ### Exponential partial Bell polynomials over $\mathbb{R}$ -/

/-- The exponential partial Bell polynomial
$$B_{n, k}(x_1, x_2, \dots) = \frac{n!}{k!} \widehat{B}_{n, k}\!\left(\frac{x_1}{1!},
  \frac{x_2}{2!}, \dots\right)$$
over $\mathbb{R}$, evaluated on a $1$-indexed sequence `x : ℕ → ℝ` (`x 0` unused). -/
noncomputable def expBellPoly (n k : ℕ) (x : ℕ → ℝ) : ℝ :=
  (n ! : ℝ) / (k ! : ℝ) * ordBellPoly n k (fun j ↦ x j / (j ! : ℝ))

/-- Definitional unfolding of `expBellPoly`. -/
theorem expBellPoly_def (n k : ℕ) (x : ℕ → ℝ) :
    expBellPoly n k x = (n ! : ℝ) / (k ! : ℝ) * ordBellPoly n k (fun j ↦ x j / (j ! : ℝ)) := by
  rfl

/-- Combined variable-and-weight homogeneity of `expBellPoly`:
for all $n, k \in \mathbb{N}$ and $a, b \in \mathbb{R}$,
$$B_{n, k}(a b x_1, a b^2 x_2, \dots, a b^{n - k + 1} x_{n - k + 1})
  = a^k b^n B_{n, k}(x_1, x_2, \dots, x_{n - k + 1}).$$ -/
theorem expBellPoly_scale_mul (n k : ℕ) (a b : ℝ) (x : ℕ → ℝ) :
    expBellPoly n k (fun j ↦ a * b ^ j * x j) = a ^ k * b ^ n * expBellPoly n k x := by
  rw [expBellPoly_def, expBellPoly_def]
  have hrew : (fun j : ℕ ↦ a * b ^ j * x j / (j ! : ℝ)) =
      fun j : ℕ ↦ a * (b ^ j * (x j / (j ! : ℝ))) := by
    ext j; ring
  rw [hrew, ordBellPoly_smul, ordBellPoly_pow_mul]
  ring

/-- Closed-form evaluation of $B_{n, k}(c, 1, 0, 0, \dots)$ for all $n, k \in \mathbb{N}$ with
$k \le n$ and all $c \in \mathbb{R}$:
$$B_{n, k}(c, 1, 0, \dots, 0)
  = \frac{1}{2^{n - k}} \frac{n!}{k!} \binom{k}{n - k} c^{2k - n}.$$ -/
theorem expBellPoly_linear_quad {n k : ℕ} (hkn : k ≤ n) (c : ℝ) :
    expBellPoly n k (fun j ↦ if j = 1 then c else if j = 2 then 1 else 0) =
      (1 / (2 : ℝ) ^ (n - k)) * ((n ! : ℝ) / (k ! : ℝ)) *
        ((k.choose (n - k) : ℕ) : ℝ) * c ^ (2 * k - n) := by
  let y : ℕ → ℝ := fun j ↦ (if j = 1 then c else if j = 2 then 1 else 0) / (j ! : ℝ)
  have hpoly : ordBellPoly n k y =
      ((C c * X + C (1 / 2 : ℝ) * X ^ 2) ^ k).coeff n := by
    have hsum_eq : (∑ m ∈ Finset.Icc 1 (max n 2), C (y m) * X ^ m) =
        C c * X + C (1 / 2 : ℝ) * X ^ 2 := by
      have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 (max n 2) := fun m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rw [Finset.mem_Icc]; omega
      rw [← Finset.sum_subset hsub]
      · simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
          Finset.sum_singleton, y, ↓reduceIte, OfNat.ofNat_ne_one, Nat.factorial_one,
          Nat.cast_one, div_one, pow_one]
        norm_num [Nat.factorial]
      · intro m _ hm_not
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm_not
        simp [y, hm_not.1, hm_not.2]
    rw [← hsum_eq, Polynomial.coeff_pow_sum_Icc_of_le y (le_max_left n 2) k]
  rw [expBellPoly_def, show (fun j ↦ (if j = 1 then c else if j = 2 then 1 else 0) / (j ! : ℝ)) =
      y from rfl, hpoly]
  have hfactor : (C c * X + C (1 / 2 : ℝ) * X ^ 2 : ℝ[X]) =
      X * (C (1 / 2 : ℝ) * X + C c) := by ring
  rw [hfactor, mul_pow]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  rw [add_comm k d, Polynomial.coeff_X_pow_mul, add_comm d k, Nat.add_sub_cancel_left]
  rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hdk : d ≤ k
  · rw [Finset.sum_eq_single d]
    · have hterm :
          ((C (1 / 2 : ℝ) * X) ^ d * C c ^ (k - d) * ((k.choose d : ℕ) : ℝ[X])).coeff d =
            (1 / (2 : ℝ) ^ d) * c ^ (k - d) * ((k.choose d : ℕ) : ℝ) := by
        rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast,
          show C ((1 / 2 : ℝ) ^ d) * X ^ d * C (c ^ (k - d)) * C ((k.choose d : ℕ) : ℝ) =
            C (((1 / 2 : ℝ) ^ d) * c ^ (k - d) * ((k.choose d : ℕ) : ℝ)) * X ^ d by
              simp only [map_mul]; ring,
          Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, one_div_pow]
      rw [hterm, show 2 * k - (k + d) = k - d by omega]
      ring
    · intro j _ hjd
      rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast,
        show C ((1 / 2 : ℝ) ^ j) * X ^ j * C (c ^ (k - j)) * C ((k.choose j : ℕ) : ℝ) =
          C (((1 / 2 : ℝ) ^ j) * c ^ (k - j) * ((k.choose j : ℕ) : ℝ)) * X ^ j by
            simp only [map_mul]; ring,
        Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hjd)]
    · intro hd_not
      exact absurd (Finset.mem_range.mpr (by omega)) hd_not
  · have hk_lt_d : k < d := by omega
    rw [Finset.sum_eq_zero, mul_zero, Nat.choose_eq_zero_of_lt hk_lt_d, Nat.cast_zero]
    · ring
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [mul_pow, ← map_pow, ← map_pow, ← C_eq_natCast,
        show C ((1 / 2 : ℝ) ^ j) * X ^ j * C (c ^ (k - j)) * C ((k.choose j : ℕ) : ℝ) =
          C (((1 / 2 : ℝ) ^ j) * c ^ (k - j) * ((k.choose j : ℕ) : ℝ)) * X ^ j by
            simp only [map_mul]; ring,
        Polynomial.coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- Support congruence: $B_{n, k}(x)$ depends only on $x_1, \dots, x_{n - k + 1}$. -/
theorem expBellPoly_congr {n k : ℕ} {x y : ℕ → ℝ}
    (h : ∀ j, 1 ≤ j → j ≤ n - k + 1 → x j = y j) :
    expBellPoly n k x = expBellPoly n k y := by
  by_cases hnk : n < k
  · rw [expBellPoly_def, expBellPoly_def, ordBellPoly_eq_zero_of_lt hnk,
      ordBellPoly_eq_zero_of_lt hnk]
  · by_cases hk0 : k = 0
    · subst hk0
      cases n with
      | zero => simp [expBellPoly_def]
      | succ n => simp [expBellPoly_def]
    · rw [expBellPoly_def, expBellPoly_def]
      congr 1
      rw [ordBellPoly_eq_sum_tuples, ordBellPoly_eq_sum_tuples]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hc
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi1 : 1 ≤ c i := (Finset.mem_Icc.mp (hc.1 i)).1
      have hrest : k - 1 ≤ ∑ j ∈ Finset.univ.erase i, c j := by
        calc
          k - 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
              smul_eq_mul, mul_one]
          _ ≤ ∑ j ∈ Finset.univ.erase i, c j :=
            Finset.sum_le_sum fun j _ ↦ (Finset.mem_Icc.mp (hc.1 j)).1
      have hsum_split : c i + ∑ j ∈ Finset.univ.erase i, c j = n := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hc.2]
      have hile : c i ≤ n - k + 1 := by omega
      rw [h (c i) hi1 hile]

/-- Comtet's shift identity (Comtet, *Advanced Combinatorics*, p. 136):
$$B_{n, k}\!\left(\frac{x_2}{2}, \frac{x_3}{3}, \dots\right)
  = \frac{n!}{(n + k)!} B_{n + k, k}(0, x_2, x_3, \dots).$$ -/
theorem expBellPoly_div_succ (n k : ℕ) (x : ℕ → ℝ) :
    expBellPoly n k (fun j ↦ x (j + 1) / ((j + 1 : ℕ) : ℝ)) =
      (n ! : ℝ) / (((n + k)! : ℕ) : ℝ) *
        expBellPoly (n + k) k (fun m ↦ if m = 1 then 0 else x m) := by
  let f : PowerSeries ℝ := PowerSeries.mk fun j ↦
    if j = 0 then 0 else x (j + 1) / (((j + 1)! : ℕ) : ℝ)
  have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
  have h1 : ordBellPoly n k (fun j ↦ (x (j + 1) / ((j + 1 : ℕ) : ℝ)) / (j ! : ℝ)) =
      PowerSeries.coeff n (f ^ k) := by
    rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hf0]
    refine ordBellPoly_congr fun j hj1 _ ↦ ?_
    have hj0 : j ≠ 0 := by omega
    simp only [PowerSeries.coeff_mk, ite_eq_right hj0, f]
    rw [Nat.factorial_succ, div_div]
    push_cast; ring
  let g : PowerSeries ℝ := PowerSeries.X * f
  have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
  have h2 : ordBellPoly (n + k) k (fun m ↦ (if m = 1 then 0 else x m) / (m ! : ℝ)) =
      PowerSeries.coeff (n + k) (g ^ k) := by
    rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hg0]
    refine ordBellPoly_congr fun m hm1 _ ↦ ?_
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    simp only [g, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, f]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  have hg_pow : PowerSeries.coeff (n + k) (g ^ k) = PowerSeries.coeff n (f ^ k) := by
    dsimp only [g]
    rw [mul_pow, PowerSeries.coeff_X_pow_mul]
  rw [expBellPoly_def, expBellPoly_def, h1, h2, hg_pow]
  have hn_k_fac : (((n + k)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk_fac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hn_k_fac, hk_fac]

/-- Power-series generating identity for `expBellPoly` (Comtet, *Advanced Combinatorics*,
p. 133): if $a_0 = 0$ and $\sum_{m=0}^{\infty} a_m t^m = F(t)$ for all $|t| < 1$, then for every
$k \in \mathbb{N}$ and $|t| < 1$,
$$\sum_{n = 0}^{\infty} \frac{k!}{n!} B_{n, k}(1! a_1, 2! a_2, \dots) t^n = F(t)^k.$$ -/
theorem hasSum_pow_of_hasSum_zero {a : ℕ → ℝ} {F : ℝ → ℝ} (ha0 : a 0 = 0)
    (hsum : ∀ t : ℝ, |t| < 1 → HasSum (fun m ↦ a m * t ^ m) (F t))
    (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦
      (k ! : ℝ) * expBellPoly n k (fun m ↦ (m ! : ℝ) * a m) / (n ! : ℝ) * t ^ n)
      (F t ^ k) := by
  have hord : ∀ n : ℕ,
      (k ! : ℝ) * expBellPoly n k (fun m ↦ (m ! : ℝ) * a m) / (n ! : ℝ) =
        ordBellPoly n k a := fun n ↦ by
    rw [expBellPoly_def]
    have hcongr : ordBellPoly n k (fun j ↦ (j ! : ℝ) * a j / (j ! : ℝ)) = ordBellPoly n k a :=
      ordBellPoly_congr fun j _ _ ↦ by
        have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        field_simp [hjf]
    rw [hcongr]
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hnf, hkf]
  simp_rw [hord]
  clear hord
  have ha_abs : Summable fun m : ℕ ↦ ‖a m * t ^ m‖ := by
    let r : ℝ := (|t| + 1) / 2
    have htr : |t| < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hrpos : 0 < r := lt_of_le_of_lt (abs_nonneg t) htr
    have hsr := (hsum r (by rw [abs_of_pos hrpos]; exact hr1)).summable
    have htend := hsr.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
    let C : ℝ := 1 + ∑ j ∈ Finset.range N, |a j| * r ^ j
    have hCle : ∀ m : ℕ, |a m| * r ^ m ≤ C := fun m ↦ by
      by_cases hm : m < N
      · have h1 := Finset.single_le_sum (f := fun j ↦ |a j| * r ^ j)
          (fun j _ ↦ by positivity) (Finset.mem_range.mpr hm)
        linarith
      · have h1 := (hN m (by omega)).le
        rw [Real.dist_eq, sub_zero, abs_mul, abs_pow, abs_of_pos hrpos] at h1
        have h2 : 0 ≤ ∑ j ∈ Finset.range N, |a j| * r ^ j :=
          Finset.sum_nonneg fun j _ ↦ by positivity
        linarith
    have hgeom : Summable fun m : ℕ ↦ C * (|t| / r) ^ m :=
      (summable_geometric_of_lt_one (by positivity) ((div_lt_one hrpos).mpr htr)).mul_left C
    refine hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hpow : |t| ^ m = r ^ m * (|t| / r) ^ m := by
      rw [← mul_pow, mul_div_cancel₀ _ hrpos.ne']
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hCle m) (by positivity)
  suffices hboth :
      HasSum (fun n : ℕ ↦ ordBellPoly n k a * t ^ n) (F t ^ k) ∧
      Summable (fun n : ℕ ↦ ‖ordBellPoly n k a * t ^ n‖) from hboth.1
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · have h0 : F t ^ 0 = ordBellPoly 0 0 a * t ^ 0 := by simp
      rw [h0]
      refine hasSum_single 0 fun n hn ↦ ?_
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      simp only [Finset.mem_singleton] at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp
  | succ k ih =>
    obtain ⟨h_hasSum, h_norm⟩ := ih
    have hcauchy := hasSum_sum_range_mul_of_summable_norm ha_abs h_norm
    rw [(hsum t ht).tsum_eq, h_hasSum.tsum_eq, ← pow_succ'] at hcauchy
    have hterm_eq : ∀ n : ℕ,
        ∑ j ∈ Finset.range (n + 1), (a j * t ^ j) * (ordBellPoly (n - j) k a * t ^ (n - j)) =
          ordBellPoly n (k + 1) a * t ^ n := fun n ↦ by
      cases n with
      | zero => simp [ha0]
      | succ n =>
        rw [Finset.sum_range_succ']
        simp only [ha0, pow_zero, mul_one, zero_mul, add_zero, ordBellPoly_succ_succ,
          Finset.sum_mul]
        refine Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j, by rw [Finset.mem_range] at hj; omega⟩)
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
            by rw [Finset.mem_Icc] at hj; omega⟩)
          (fun j hj ↦ ?_)
        rw [Finset.mem_range] at hj
        have hpow : t ^ (j + 1) * t ^ (n + 1 - (j + 1)) = t ^ (n + 1) := by
          rw [← pow_add, show j + 1 + (n + 1 - (j + 1)) = n + 1 by omega]
        calc
          a (j + 1) * t ^ (j + 1) * (ordBellPoly (n + 1 - (j + 1)) k a *
              t ^ (n + 1 - (j + 1)))
              = a (j + 1) * ordBellPoly (n + 1 - (j + 1)) k a *
                  (t ^ (j + 1) * t ^ (n + 1 - (j + 1))) := by ring
          _ = a (j + 1) * ordBellPoly (n + 1 - (j + 1)) k a * t ^ (n + 1) := by rw [hpow]
    have hnorm_next := summable_norm_sum_mul_range_of_summable_norm ha_abs h_norm
    simp_rw [hterm_eq] at hcauchy hnorm_next
    exact ⟨hcauchy, hnorm_next⟩

/-! ### Closed-Form Partial Bell Polynomial Values on Oertel's Sequence -/

/-- Classical double-factorial Maclaurin series of $\arcsin t$: for $|t| < 1$,
$$\arcsin t = \sum_{\ell = 0}^{\infty} [(2 \ell - 1)!!]^2 \frac{t^{2 \ell + 1}}{(2 \ell + 1)!},$$
where $(-1)!! = 1$ (`(2 * 0 - 1)‼ = 0‼ = 1`). -/
theorem hasSum_arcsin_doubleFactorial {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun l : ℕ ↦ (((((2 * l - 1)‼ : ℕ) : ℝ) ^ 2) / (((2 * l + 1)! : ℕ) : ℝ)) * t ^ (2 * l + 1))
      (arcsin t) := by
  have h1 := hasSum_arcsin_div_self_binom ht
  by_cases ht0 : t = 0
  · subst ht0
    simp only [arcsin_zero]
    refine hasSum_zero.congr_fun fun l ↦ ?_
    simp [zero_pow (Nat.succ_ne_zero (2 * l))]
  · rw [ite_eq_right ht0] at h1
    have hmul := h1.mul_left t
    rw [mul_div_cancel₀ _ ht0] at hmul
    refine hmul.congr_fun fun l ↦ ?_
    have hbinom_df :
        (-1 : ℝ) ^ l * Ring.choose (((2 * (l : ℝ) - 1) / 2)) (2 * l) * (2 : ℝ) ^ (2 * l) =
          ((((2 * l - 1)‼ : ℕ) : ℝ) ^ 2) / (((2 * l)! : ℕ) : ℝ) := by
      have hq := stirlingQ_one_left (2 * l) 2
      have harg : ((1 + ((2 * l : ℕ) : ℝ) - 2) / 2) = (2 * (l : ℝ) - 1) / 2 := by
        push_cast; ring
      rw [harg] at hq
      have hcoeff := coeff_arcsinhCoeffPoly (m := 1) le_rfl (2 * l)
      rw [show 1 + 2 * l = 2 * l + 1 by omega, arcsinhCoeffPoly_two_mul_add_one l] at hcoeff
      have hprod_c0 :
          (C 2 * X * ∏ j ∈ Finset.range l,
              (C 4 * X ^ 2 - C (((2 * j + 1 : ℕ) : ℝ) ^ 2))).coeff 1 =
            2 * (-1 : ℝ) ^ l * ((((2 * l - 1)‼ : ℕ) : ℝ) ^ 2) := by
        set P : ℝ[X] := ∏ j ∈ Finset.range l, (C 4 * X ^ 2 - C (((2 * j + 1 : ℕ) : ℝ) ^ 2))
        have hc1 : (C 2 * X * P).coeff 1 = 2 * P.eval 0 := by
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
            Polynomial.coeff_zero_eq_eval_zero]
        rw [hc1, Polynomial.eval_prod]
        have heval : ∀ r : ℕ,
            ∏ j ∈ Finset.range r,
                (C 4 * X ^ 2 - C (((2 * j + 1 : ℕ) : ℝ) ^ 2)).eval 0 =
              (-1 : ℝ) ^ r * ((((2 * r - 1)‼ : ℕ) : ℝ) ^ 2) := fun r ↦ by
          induction r with
          | zero => simp
          | succ r ihr =>
            rw [Finset.prod_range_succ, ihr]
            simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X, ne_eq, OfNat.ofNat_ne_zero,
              not_false_eq_true, zero_pow, mul_zero, zero_sub]
            have hdf : (2 * (r + 1) - 1)‼ = (2 * r + 1) * (2 * r - 1)‼ := by
              cases r with
              | zero => simp
              | succ r' =>
                rw [show 2 * (r' + 1 + 1) - 1 = (2 * r' + 1) + 2 by omega,
                  show 2 * (r' + 1) - 1 = 2 * r' + 1 by omega,
                  Nat.doubleFactorial_add_two]
                ring
            rw [hdf, Nat.cast_mul, pow_succ (-1 : ℝ) r]
            ring
        rw [heval l]
        ring
      rw [hprod_c0, hq] at hcoeff
      have h2_pow : (2 : ℝ) ^ (2 * l + 1) = 2 * (2 : ℝ) ^ (2 * l) := by rw [pow_succ]; ring
      rw [h2_pow] at hcoeff
      have hfac_ne : (((2 * l)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hneg_sq : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
      have hlhs_eq :
          (-1 : ℝ) ^ l * Ring.choose ((2 * (l : ℝ) - 1) / 2) (2 * l) * (2 : ℝ) ^ (2 * l) *
            (2 * (((2 * l)! : ℕ) : ℝ)) =
          (-1 : ℝ) ^ l * (2 * (2 : ℝ) ^ (2 * l) *
            ((((2 * l)! : ℕ) : ℝ) * Ring.choose ((2 * (l : ℝ) - 1) / 2) (2 * l))) := by ring
      have h1_eq : (-1 : ℝ) ^ l *
          (2 * (-1 : ℝ) ^ l * ((((2 * l - 1)‼ : ℕ) : ℝ) ^ 2)) =
          (-1 : ℝ) ^ l *
            (2 * (2 : ℝ) ^ (2 * l) *
              ((((2 * l)! : ℕ) : ℝ) * Ring.choose ((2 * (l : ℝ) - 1) / 2) (2 * l))) :=
        congrArg ((-1 : ℝ) ^ l * ·) hcoeff
      rw [← hlhs_eq] at h1_eq
      have hrhs_eq :
          (-1 : ℝ) ^ l * (2 * (-1 : ℝ) ^ l * ((((2 * l - 1)‼ : ℕ) : ℝ) ^ 2)) =
            2 * ((((2 * l - 1)‼ : ℕ) : ℝ) ^ 2) := by
        calc
          (-1 : ℝ) ^ l * (2 * (-1 : ℝ) ^ l * ((((2 * l - 1)‼ : ℕ) : ℝ) ^ 2))
              = 2 * ((-1 : ℝ) ^ l * (-1 : ℝ) ^ l) * ((((2 * l - 1)‼ : ℕ) : ℝ) ^ 2) := by ring
          _ = 2 * ((((2 * l - 1)‼ : ℕ) : ℝ) ^ 2) := by rw [hneg_sq, mul_one]
      rw [hrhs_eq] at h1_eq
      field_simp [hfac_ne]
      linarith
    by_cases hl : l = 0
    · subst hl
      simp [Nat.factorial]
    · rw [ite_eq_right hl, mul_pow 2 t (2 * l), pow_succ t (2 * l)]
      have hfac_succ : (((2 * l + 1)! : ℕ) : ℝ) =
          (2 * (l : ℝ) + 1) * (((2 * l)! : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfac_ne : (((2 * l)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2l1_ne : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
      rw [hfac_succ]
      have hrhs_b :
          (-1 : ℝ) ^ l * Ring.choose ((2 * (l : ℝ) - 1) / 2) (2 * l) *
            ((2 : ℝ) ^ (2 * l) * t ^ (2 * l)) =
          (((((2 * l - 1)‼ : ℕ) : ℝ) ^ 2) / (((2 * l)! : ℕ) : ℝ)) * t ^ (2 * l) := by
        rw [← hbinom_df]; ring
      rw [hrhs_b]
      field_simp [hfac_ne, h2l1_ne]

/-- The Oertel input sequence `oertelSeq : ℕ → ℝ`:
$$x_j = \frac{1 + (-1)^j}{2} \frac{[(j - 1)!!]^2}{j + 1},$$
starting $x_1 = 0$, $x_2 = 1 / 3$, $x_3 = 0$, $x_4 = 9 / 5$, $x_5 = 0$, $x_6 = 225 / 7, \dots$. -/
noncomputable def oertelSeq (j : ℕ) : ℝ :=
  ((1 + (-1 : ℝ) ^ j) / 2) * ((((j - 1)‼ : ℕ) : ℝ) ^ 2) / ((j : ℝ) + 1)

/-- Definitional unfolding of `oertelSeq`. -/
theorem oertelSeq_def (j : ℕ) :
    oertelSeq j = ((1 + (-1 : ℝ) ^ j) / 2) * ((((j - 1)‼ : ℕ) : ℝ) ^ 2) / ((j : ℝ) + 1) := by
  rfl

/-- Explicit evaluation of `oertelSeq` at the final Bell polynomial index $j = 2n - k + 1$ (for
$k \le 2n$):
`oertelSeq (2 * n - k + 1)` equals $\frac{1 + (-1)^{k + 1}}{2} \frac{[(2n - k)!!]^2}{2n - k + 2}$.
-/
theorem oertelSeq_last_entry {n k : ℕ} (hk : k ≤ 2 * n) :
    oertelSeq (2 * n - k + 1) =
      ((1 + (-1 : ℝ) ^ (k + 1)) / 2) * ((((2 * n - k)‼ : ℕ) : ℝ) ^ 2) /
        (((2 * n - k + 2 : ℕ) : ℝ)) := by
  dsimp only [oertelSeq]
  have hsign : (-1 : ℝ) ^ (2 * n - k + 1) = (-1 : ℝ) ^ (k + 1) := by
    have hsum : (2 * n - k + 1) + (k + 1) = 2 * (n + 1) := by omega
    have hev : (-1 : ℝ) ^ ((2 * n - k + 1) + (k + 1)) = 1 := by
      rw [hsum, pow_mul]; norm_num
    rw [pow_add] at hev
    have hsq : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    linear_combination hev * (-1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (2 * n - k + 1) * hsq
  rw [hsign, Nat.add_sub_cancel]
  congr 1
  push_cast; ring

/-- Power-series coefficients of $(\arcsin t - t)^k$ expanded via the binomial theorem and
`hasSum_arcsin_pow`. -/
private noncomputable def arcsinSubSelfPowCoeff (k m : ℕ) : ℝ :=
  if m = k then
    ∑ q ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ)
  else if k < m ∧ Even (m - k) then
    ∑ q ∈ Finset.Icc 1 k,
      (-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ) *
        ((-1 : ℝ) ^ ((m - k) / 2) *
          (stirlingQ q (2 * ((m - k) / 2)) 2 /
            (((q + 2 * ((m - k) / 2)).choose q : ℕ) : ℝ)) *
          (2 : ℝ) ^ (2 * ((m - k) / 2)) / (((2 * ((m - k) / 2))! : ℕ) : ℝ))
  else 0

/-- Power-series identity $(\arcsin t - t)^k = \sum_{m=0}^\infty d_{k, m} t^m$ for $|t| < 1$. -/
private lemma hasSum_arcsinSubSelfPowCoeff (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun m : ℕ ↦ arcsinSubSelfPowCoeff k m * t ^ m) ((arcsin t - t) ^ k) := by
  have hbinom_exp :
      (arcsin t - t) ^ k =
        (-t) ^ k + ∑ q ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ) * t ^ (k - q) * (arcsin t) ^ q := by
    rw [sub_eq_add_neg, add_pow]
    have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [neg_eq_neg_one_mul t, mul_pow]
    ring
  have hq_sum : ∀ q ∈ Finset.Icc 1 k,
      HasSum (fun m : ℕ ↦
        (if m = k then (-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ)
         else if k < m ∧ Even (m - k) then
           (-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ) *
             ((-1 : ℝ) ^ ((m - k) / 2) *
               (stirlingQ q (2 * ((m - k) / 2)) 2 /
                 (((q + 2 * ((m - k) / 2)).choose q : ℕ) : ℝ)) *
               (2 : ℝ) ^ (2 * ((m - k) / 2)) / (((2 * ((m - k) / 2))! : ℕ) : ℝ))
         else 0) * t ^ m)
        ((-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ) * t ^ (k - q) * (arcsin t) ^ q) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqk : q ≤ k := (Finset.mem_Icc.mp hq).2
    have hpow_q := (hasSum_arcsin_pow hq1 ht).mul_left
      ((-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ) * t ^ (k - q))
    let idx_k : ℕ → ℕ := fun r ↦ k + 2 * r
    have hidx_inj : Function.Injective idx_k := fun x y hxy ↦ by dsimp only [idx_k] at hxy; omega
    let fq : ℕ → ℝ := fun m ↦
      (if m = k then (-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ)
       else if k < m ∧ Even (m - k) then
         (-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ) *
           ((-1 : ℝ) ^ ((m - k) / 2) *
             (stirlingQ q (2 * ((m - k) / 2)) 2 /
               (((q + 2 * ((m - k) / 2)).choose q : ℕ) : ℝ)) *
             (2 : ℝ) ^ (2 * ((m - k) / 2)) / (((2 * ((m - k) / 2))! : ℕ) : ℝ))
       else 0) * t ^ m
    have hfq_out : ∀ m ∉ Set.range idx_k, fq m = 0 := fun m hm ↦ by
      dsimp only [fq]
      by_cases hmk : m = k
      · exfalso; exact hm ⟨0, by dsimp only [idx_k]; omega⟩
      · rw [ite_eq_right hmk]
        by_cases hcond : k < m ∧ Even (m - k)
        · obtain ⟨r, hr⟩ := hcond.2
          exfalso; exact hm ⟨r, by dsimp only [idx_k]; omega⟩
        · rw [ite_eq_right hcond, zero_mul]
    have hfq_comp : ∀ r : ℕ,
        (fq ∘ idx_k) r =
          (-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ) * t ^ (k - q) *
            (t ^ q * ((-1 : ℝ) ^ r *
              (stirlingQ q (2 * r) 2 / (((q + 2 * r).choose q : ℕ) : ℝ)) *
              (2 * t) ^ (2 * r) / (((2 * r)! : ℕ) : ℝ))) := fun r ↦ by
      dsimp only [Function.comp_def, fq, idx_k]
      by_cases hr0 : r = 0
      · subst hr0
        simp only [mul_zero, Nat.add_zero, ↓reduceIte, pow_zero, stirlingQ_zero_right,
          Nat.choose_self, Nat.cast_one, div_one, mul_one, Nat.factorial_zero]
        rw [mul_assoc _ (t ^ (k - q)), ← pow_add, Nat.sub_add_cancel hqk]
      · have hne : k + 2 * r ≠ k := by omega
        have hcond : k < k + 2 * r ∧ Even (k + 2 * r - k) := ⟨by omega, ⟨r, by omega⟩⟩
        rw [ite_eq_right hne, ite_eq_left hcond,
          show (k + 2 * r - k) / 2 = r by omega, mul_pow 2 t (2 * r)]
        have ht_pow : t ^ (k + 2 * r) = t ^ (k - q) * t ^ q * t ^ (2 * r) := by
          rw [← pow_add, ← pow_add, Nat.sub_add_cancel hqk]
        rw [ht_pow]
        ring
    have hcomp_sum : HasSum (fq ∘ idx_k)
        ((-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ) * t ^ (k - q) * (arcsin t) ^ q) :=
      hpow_q.congr_fun hfq_comp
    exact (hidx_inj.hasSum_iff hfq_out).mp hcomp_sum
  have hq0_sum : HasSum (fun m : ℕ ↦ (if m = k then (-1 : ℝ) ^ k else 0) * t ^ m) ((-t) ^ k) := by
    have h1 : (-t) ^ k = (if k = k then (-1 : ℝ) ^ k else 0) * t ^ k := by
      rw [ite_eq_left rfl, neg_eq_neg_one_mul t, mul_pow]
    rw [h1]
    refine hasSum_single k fun m hm ↦ ?_
    rw [ite_eq_right hm, zero_mul]
  rw [hbinom_exp]
  refine (hq0_sum.add (hasSum_sum hq_sum)).congr_fun fun m ↦ ?_
  dsimp only [arcsinSubSelfPowCoeff]
  by_cases hmk : m = k
  · rw [ite_eq_left hmk]
    have hsum_mk :
        ∑ q ∈ Finset.Icc 1 k,
            (if m = k then (-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ)
             else if k < m ∧ Even (m - k) then
               (-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ) *
                 ((-1 : ℝ) ^ ((m - k) / 2) *
                   (stirlingQ q (2 * ((m - k) / 2)) 2 /
                     (((q + 2 * ((m - k) / 2)).choose q : ℕ) : ℝ)) *
                   (2 : ℝ) ^ (2 * ((m - k) / 2)) / (((2 * ((m - k) / 2))! : ℕ) : ℝ))
             else 0) * t ^ m =
          (∑ q ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ)) * t ^ m := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [ite_eq_left hmk]
    rw [ite_eq_left hmk, hsum_mk, ← add_mul]
    congr 1
    have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp
  · rw [ite_eq_right hmk, ite_eq_right hmk, zero_mul, zero_add]
    by_cases hcond : k < m ∧ Even (m - k)
    · rw [ite_eq_left hcond, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [ite_eq_right hmk, ite_eq_left hcond]
    · rw [ite_eq_right hcond, zero_mul]
      exact (Finset.sum_eq_zero fun q _ ↦ by
        rw [ite_eq_right hmk, ite_eq_right hcond, zero_mul]).symm

/-- Binomial-factorial reorganization used in the closed form of `expBellPoly_oertel_arcsin`. -/
private lemma oertel_binom_factorial_id {k q : ℕ} (hqk : q ≤ k) (n : ℕ) :
    ((k.choose q : ℕ) : ℝ) * (((2 * n + k)! : ℕ) : ℝ) =
      (k ! : ℝ) * (((q + 2 * n).choose q : ℕ) : ℝ) * (((2 * n)! : ℕ) : ℝ) *
        (((2 * n + k).choose (k - q) : ℕ) : ℝ) := by
  have hc1 := Nat.choose_mul_factorial_mul_factorial hqk
  have hc2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right q (2 * n))
  rw [Nat.add_sub_cancel_left] at hc2
  have hc3 := Nat.choose_mul_factorial_mul_factorial (show k - q ≤ 2 * n + k by omega)
  rw [show 2 * n + k - (k - q) = q + 2 * n by omega] at hc3
  have hc1R : ((k.choose q : ℕ) : ℝ) * (q ! : ℝ) * (((k - q)! : ℕ) : ℝ) = (k ! : ℝ) := by
    exact_mod_cast hc1
  have hc2R : (((q + 2 * n).choose q : ℕ) : ℝ) * (q ! : ℝ) * (((2 * n)! : ℕ) : ℝ) =
      (((q + 2 * n)! : ℕ) : ℝ) := by exact_mod_cast hc2
  have hc3R : (((2 * n + k).choose (k - q) : ℕ) : ℝ) * (((k - q)! : ℕ) : ℝ) *
      (((q + 2 * n)! : ℕ) : ℝ) = (((2 * n + k)! : ℕ) : ℝ) := by exact_mod_cast hc3
  have hq_fac_ne : (q ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hkq_fac_ne : (((k - q)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply mul_right_cancel₀ (mul_ne_zero hq_fac_ne hkq_fac_ne)
  calc
    ((k.choose q : ℕ) : ℝ) * (((2 * n + k)! : ℕ) : ℝ) * ((q ! : ℝ) * (((k - q)! : ℕ) : ℝ))
        = (((k.choose q : ℕ) : ℝ) * (q ! : ℝ) * (((k - q)! : ℕ) : ℝ)) *
            (((2 * n + k)! : ℕ) : ℝ) := by ring
    _ = (k ! : ℝ) *
          ((((2 * n + k).choose (k - q) : ℕ) : ℝ) * (((k - q)! : ℕ) : ℝ) *
            ((((q + 2 * n).choose q : ℕ) : ℝ) * (q ! : ℝ) * (((2 * n)! : ℕ) : ℝ))) := by
          rw [hc1R, ← hc3R, ← hc2R]
    _ = (k ! : ℝ) * (((q + 2 * n).choose q : ℕ) : ℝ) * (((2 * n)! : ℕ) : ℝ) *
          (((2 * n + k).choose (k - q) : ℕ) : ℝ) *
          ((q ! : ℝ) * (((k - q)! : ℕ) : ℝ)) := by ring

/-- Power series of $\arcsin t - t$ indexed by all $m \in \mathbb{N}$. -/
private lemma hasSum_arcsin_sub_self_seq {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun m : ℕ ↦
        (if m ≤ 1 ∨ Even m then (0 : ℝ) else ((((m - 2)‼ : ℕ) : ℝ) ^ 2) / (m ! : ℝ)) * t ^ m)
      (arcsin t - t) := by
  let a' : ℕ → ℝ := fun m ↦
    if m ≤ 1 ∨ Even m then 0 else ((((m - 2)‼ : ℕ) : ℝ) ^ 2) / (m ! : ℝ)
  have hdf := (hasSum_nat_add_iff' 1).mpr (hasSum_arcsin_doubleFactorial ht)
  rw [Finset.sum_range_one] at hdf
  simp only [mul_zero, Nat.zero_sub, Nat.doubleFactorial, one_pow, zero_add, Nat.factorial_one,
    Nat.cast_one, div_one, pow_one, one_mul] at hdf
  let idx : ℕ → ℕ := fun l ↦ 2 * (l + 1) + 1
  have hidx_inj : Function.Injective idx := fun x y hxy ↦ by dsimp only [idx] at hxy; omega
  have houtside : ∀ m ∉ Set.range idx, a' m * t ^ m = 0 := fun m hm ↦ by
    dsimp only [a']
    by_cases hc : m ≤ 1 ∨ Even m
    · rw [ite_eq_left hc, zero_mul]
    · rcases Nat.even_or_odd m with hev | ⟨r, rfl⟩
      · exact absurd (Or.inr hev) hc
      · exfalso; apply hm
        have hm_gt1 : ¬ (2 * r + 1 ≤ 1) := fun hle ↦ hc (Or.inl hle)
        exact ⟨r - 1, by dsimp only [idx]; omega⟩
  have hcomp : ((fun m ↦ a' m * t ^ m) ∘ idx) =
      fun l ↦ (((((2 * (l + 1) - 1)‼ : ℕ) : ℝ) ^ 2) / (((2 * (l + 1) + 1)! : ℕ) : ℝ)) *
        t ^ (2 * (l + 1) + 1) := by
    ext l
    dsimp only [Function.comp_def, a', idx]
    have hc : ¬ (2 * (l + 1) + 1 ≤ 1 ∨ Even (2 * (l + 1) + 1)) := by
      rintro (h1 | ⟨s, hs⟩) <;> omega
    rw [ite_eq_right hc, show 2 * (l + 1) + 1 - 2 = 2 * (l + 1) - 1 by omega]
  rw [← hcomp] at hdf
  exact (hidx_inj.hasSum_iff houtside).mp hdf

/-- Closed-form evaluation of `expBellPoly` on Oertel's inverse-sine sequence:
for all $k \in \mathbb{N}$ and $n \ge 1$ (including $1 \le k \le 2n$),
$$B_{2n, k}\!\left(0, \frac{1}{3}, 0, \frac{9}{5}, 0, \frac{225}{7}, \dots,
    \frac{1 + (-1)^{k+1}}{2} \frac{[(2n - k)!!]^2}{2n - k + 2}\right)
  = (-1)^{n + k} \frac{(4n)!!}{(2n + k)!}
      \sum_{q = 1}^{k} (-1)^q \binom{2n + k}{k - q} Q(q, 2n; 2).$$ -/
theorem expBellPoly_oertel_arcsin (k : ℕ) {n : ℕ} (hn1 : 1 ≤ n) :
    expBellPoly (2 * n) k oertelSeq =
      (-1 : ℝ) ^ (n + k) * (((4 * n)‼ : ℝ) / (((2 * n + k)! : ℕ) : ℝ)) *
        ∑ q ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ q * (((2 * n + k).choose (k - q) : ℕ) : ℝ) * stirlingQ q (2 * n) 2 := by
  let a' : ℕ → ℝ := fun m ↦
    if m ≤ 1 ∨ Even m then 0
    else ((((m - 2)‼ : ℕ) : ℝ) ^ 2) / (m ! : ℝ)
  have ha'0 : a' 0 = 0 := by simp [a']
  have hoertel_eq : ∀ j : ℕ, 1 ≤ j →
      oertelSeq j = ((j + 1)! : ℝ) * a' (j + 1) / ((j + 1 : ℕ) : ℝ) := fun j hj1 ↦ by
    dsimp only [oertelSeq, a']
    have hj1_lt : ¬ (j + 1 ≤ 1) := by omega
    rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have hodd_succ : ¬ Even (r + r + 1) := by rintro ⟨s, hs⟩; omega
      have hcond : ¬ (r + r + 1 ≤ 1 ∨ Even (r + r + 1)) := by tauto
      rw [ite_eq_right hcond, show r + r = 2 * r by omega,
        Even.neg_one_pow ⟨r, by omega⟩]
      have hsub : 2 * r + 1 - 2 = 2 * r - 1 := by omega
      rw [hsub]
      have hfac : (((2 * r + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast at hfac ⊢
      field_simp [hfac]
      ring
    · have hev_succ : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
      have hcond : 2 * r + 1 + 1 ≤ 1 ∨ Even (2 * r + 1 + 1) := Or.inr hev_succ
      rw [ite_eq_left hcond, Odd.neg_one_pow ⟨r, rfl⟩]
      ring
  have hshift_bell :
      expBellPoly (2 * n) k oertelSeq =
        (((2 * n)! : ℕ) : ℝ) / (((2 * n + k)! : ℕ) : ℝ) *
          expBellPoly (2 * n + k) k (fun m ↦ (m ! : ℝ) * a' m) := by
    have hcongr1 : expBellPoly (2 * n) k oertelSeq =
        expBellPoly (2 * n) k (fun j ↦ ((j + 1)! : ℝ) * a' (j + 1) / ((j + 1 : ℕ) : ℝ)) :=
      expBellPoly_congr fun j hj1 _ ↦ hoertel_eq j hj1
    rw [hcongr1, expBellPoly_div_succ (2 * n) k (fun m ↦ (m ! : ℝ) * a' m)]
    congr 1
    refine expBellPoly_congr fun m hm1 _ ↦ ?_
    by_cases hm : m = 1
    · subst hm; simp [a']
    · rw [ite_eq_right hm]
  rw [hshift_bell]
  have hsum_a' : ∀ t : ℝ, |t| < 1 → HasSum (fun m ↦ a' m * t ^ m) (arcsin t - t) :=
    fun _ ht ↦ hasSum_arcsin_sub_self_seq ht
  have hc_eq_d := powerSeries_coeff_eq
    (c := fun m ↦ (k ! : ℝ) * expBellPoly m k (fun j ↦ (j ! : ℝ) * a' j) / (m ! : ℝ))
    (d := arcsinSubSelfPowCoeff k)
    (fun t ht ↦ (hasSum_pow_of_hasSum_zero ha'0 hsum_a' k ht).summable)
    (fun t ht ↦ (hasSum_arcsinSubSelfPowCoeff k ht).summable)
    (fun t ht ↦ by
      rw [(hasSum_pow_of_hasSum_zero ha'0 hsum_a' k ht).tsum_eq,
        (hasSum_arcsinSubSelfPowCoeff k ht).tsum_eq])
    (2 * n + k)
  dsimp only [arcsinSubSelfPowCoeff] at hc_eq_d
  have h2nk_ne : 2 * n + k ≠ k := by omega
  have h2nk_cond : k < 2 * n + k ∧ Even (2 * n + k - k) := ⟨by omega, ⟨n, by omega⟩⟩
  rw [ite_eq_right h2nk_ne, ite_eq_left h2nk_cond] at hc_eq_d
  simp only [Nat.add_sub_cancel, show (2 * n) / 2 = n by omega] at hc_eq_d
  have hk_fac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2nk_fac_ne : (((2 * n + k)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hbell_val :
      expBellPoly (2 * n + k) k (fun j ↦ (j ! : ℝ) * a' j) =
        (((2 * n + k)! : ℕ) : ℝ) / (k ! : ℝ) *
          ∑ q ∈ Finset.Icc 1 k,
            (-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ) *
              ((-1 : ℝ) ^ n * (stirlingQ q (2 * n) 2 / (((q + 2 * n).choose q : ℕ) : ℝ)) *
                (2 : ℝ) ^ (2 * n) / (((2 * n)! : ℕ) : ℝ)) := by
    rw [div_eq_iff h2nk_fac_ne] at hc_eq_d
    apply mul_left_cancel₀ hk_fac_ne
    rw [hc_eq_d]
    field_simp [hk_fac_ne]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hbell_val]
  have hdf_4n : (((4 * n)‼ : ℕ) : ℝ) = (2 : ℝ) ^ (2 * n) * (((2 * n)! : ℕ) : ℝ) := by
    have h1 := Nat.doubleFactorial_two_mul (2 * n)
    rw [show 2 * (2 * n) = 4 * n by omega] at h1
    exact_mod_cast h1
  rw [hdf_4n]
  have h2n_fac_ne : (((2 * n)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpull :
      (((2 * n)! : ℕ) : ℝ) / (((2 * n + k)! : ℕ) : ℝ) *
        ((((2 * n + k)! : ℕ) : ℝ) / (k ! : ℝ) *
          ∑ q ∈ Finset.Icc 1 k,
            (-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ) *
              ((-1 : ℝ) ^ n * (stirlingQ q (2 * n) 2 / (((q + 2 * n).choose q : ℕ) : ℝ)) *
                (2 : ℝ) ^ (2 * n) / (((2 * n)! : ℕ) : ℝ))) =
      ∑ q ∈ Finset.Icc 1 k,
        (((2 * n)! : ℕ) : ℝ) / (k ! : ℝ) *
          ((-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ) *
            ((-1 : ℝ) ^ n * (stirlingQ q (2 * n) 2 / (((q + 2 * n).choose q : ℕ) : ℝ)) *
              (2 : ℝ) ^ (2 * n) / (((2 * n)! : ℕ) : ℝ))) := by
    have h1 : (((2 * n)! : ℕ) : ℝ) / (((2 * n + k)! : ℕ) : ℝ) *
        ((((2 * n + k)! : ℕ) : ℝ) / (k ! : ℝ)) =
        (((2 * n)! : ℕ) : ℝ) / (k ! : ℝ) := by field_simp [h2nk_fac_ne]
    rw [← mul_assoc, h1, Finset.mul_sum]
  rw [hpull, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqk : q ≤ k := (Finset.mem_Icc.mp hq).2
  have hbinom_id := oertel_binom_factorial_id hqk n
  have hsign_q : (-1 : ℝ) ^ (k - q) * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n + k) * (-1 : ℝ) ^ q := by
    have h1 : (-1 : ℝ) ^ (k - q) * (-1 : ℝ) ^ q = (-1 : ℝ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hqk]
    have hsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by rw [← mul_pow]; norm_num
    rw [pow_add (-1 : ℝ) n k]
    calc
      (-1 : ℝ) ^ (k - q) * (-1 : ℝ) ^ n
          = (-1 : ℝ) ^ (k - q) * (-1 : ℝ) ^ n * ((-1 : ℝ) ^ q * (-1 : ℝ) ^ q) := by
            rw [hsq, mul_one]
      _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (k - q) * (-1 : ℝ) ^ q) * (-1 : ℝ) ^ q := by ring
      _ = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * (-1 : ℝ) ^ q := by rw [h1]
  have hch_q_ne : (((q + 2 * n).choose q : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right q (2 * n))).ne'
  field_simp [hk_fac_ne, h2n_fac_ne, h2nk_fac_ne, hch_q_ne]
  calc
    (-1 : ℝ) ^ (k - q) * ((k.choose q : ℕ) : ℝ) * (-1 : ℝ) ^ n * stirlingQ q (2 * n) 2 *
        (((2 * n + k)! : ℕ) : ℝ)
        = ((-1 : ℝ) ^ (k - q) * (-1 : ℝ) ^ n) *
            (((k.choose q : ℕ) : ℝ) * (((2 * n + k)! : ℕ) : ℝ)) *
            stirlingQ q (2 * n) 2 := by ring
    _ = ((-1 : ℝ) ^ (n + k) * (-1 : ℝ) ^ q) *
          ((k ! : ℝ) * (((q + 2 * n).choose q : ℕ) : ℝ) * (((2 * n)! : ℕ) : ℝ) *
            (((2 * n + k).choose (k - q) : ℕ) : ℝ)) *
          stirlingQ q (2 * n) 2 := by rw [hsign_q, hbinom_id]
    _ = (((2 * n)! : ℕ) : ℝ) * (k ! : ℝ) * stirlingQ q (2 * n) 2 *
          (((q + 2 * n).choose q : ℕ) : ℝ) * (-1 : ℝ) ^ (n + k) * (-1 : ℝ) ^ q *
          (((2 * n + k).choose (k - q) : ℕ) : ℝ) := by ring

/-! ### Partial Bell Polynomials on Factorial Sequences ($\arctan$, $\mathrm{arctanh}$) -/

/-- The alternating even-factorial sequence $x_j$:
$x_{2p + 1} = (-1)^p (2p)!$ ($0!, -2!, 4!, -6!, \dots$) and $x_{2p} = 0$. -/
noncomputable def arctanDerivSeq (j : ℕ) : ℝ :=
  if Odd j then (-1 : ℝ) ^ ((j - 1) / 2) * (((j - 1)! : ℕ) : ℝ) else 0

/-- Unfolding lemma for `arctanDerivSeq`. -/
theorem arctanDerivSeq_def (j : ℕ) :
    arctanDerivSeq j =
      if Odd j then (-1 : ℝ) ^ ((j - 1) / 2) * (((j - 1)! : ℕ) : ℝ) else 0 := by
  rfl

/-- The unsigned even-factorial sequence $x_j$:
$x_{2p + 1} = (2p)!$ ($0!, 2!, 4!, 6!, \dots$) and $x_{2p} = 0$. -/
noncomputable def artanhDerivSeq (j : ℕ) : ℝ :=
  if Odd j then (((j - 1)! : ℕ) : ℝ) else 0

/-- Unfolding lemma for `artanhDerivSeq`. -/
theorem artanhDerivSeq_def (j : ℕ) :
    artanhDerivSeq j = if Odd j then (((j - 1)! : ℕ) : ℝ) else 0 := by
  rfl

private lemma hasSum_arctan_bell_series (n : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun m : ℕ ↦ expBellPoly m n arctanDerivSeq / (m ! : ℝ) * t ^ m)
      ((arctan t) ^ n / (n ! : ℝ)) := by
  let a : ℕ → ℝ := fun j ↦
    if Odd j then (-1 : ℝ) ^ ((j - 1) / 2) / (j : ℝ) else 0
  have ha0 : a 0 = 0 := by simp [a]
  have ha_sum : ∀ x : ℝ, |x| < 1 → HasSum (fun j ↦ a j * x ^ j) (arctan x) := by
    intro x hx
    have h1 := Real.hasSum_arctan (show ‖x‖ < 1 by rwa [Real.norm_eq_abs])
    let idx : ℕ → ℕ := fun k ↦ 2 * k + 1
    have hinj : Function.Injective idx := fun u v huv ↦ by dsimp only [idx] at huv; omega
    have hout : ∀ j ∉ Set.range idx, a j * x ^ j = 0 := fun j hj ↦ by
      dsimp only [a]
      by_cases ho : Odd j
      · obtain ⟨k, rfl⟩ := ho
        exfalso; exact hj ⟨k, rfl⟩
      · rw [ite_eq_right ho, zero_mul]
    have hcomp : ∀ k : ℕ,
        ((fun j ↦ a j * x ^ j) ∘ idx) k =
          (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ)) := by
      intro k
      dsimp only [Function.comp_def, a, idx]
      rw [ite_eq_left ⟨k, rfl⟩, show (2 * k + 1 - 1) / 2 = k by omega]
      push_cast; ring
    have hcomp_sum : HasSum ((fun j ↦ a j * x ^ j) ∘ idx) (arctan x) := h1.congr_fun hcomp
    exact (hinj.hasSum_iff hout).mp hcomp_sum
  have hpow := (hasSum_pow_of_hasSum_zero ha0 ha_sum n ht).mul_left ((n ! : ℝ)⁻¹)
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [inv_mul_eq_div] at hpow
  refine hpow.congr_fun fun m ↦ ?_
  have hseq_eq : expBellPoly m n (fun j ↦ (j ! : ℝ) * a j) = expBellPoly m n arctanDerivSeq := by
    refine expBellPoly_congr fun j _ _ ↦ ?_
    dsimp only [a, arctanDerivSeq]
    by_cases ho : Odd j
    · rw [ite_eq_left ho, ite_eq_left ho]
      obtain ⟨p, rfl⟩ := ho
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      have hp : (((2 * p + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      push_cast; field_simp [hp]
    · simp [ho]
  rw [hseq_eq]
  field_simp [hnf]

private lemma hasSum_artanh_bell_series (n : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun m : ℕ ↦ expBellPoly m n artanhDerivSeq / (m ! : ℝ) * t ^ m)
      ((artanh t) ^ n / (n ! : ℝ)) := by
  let a : ℕ → ℝ := fun j ↦ if Odd j then 1 / (j : ℝ) else 0
  have ha0 : a 0 = 0 := by simp [a]
  have ha_sum : ∀ x : ℝ, |x| < 1 → HasSum (fun j ↦ a j * x ^ j) (artanh x) := by
    intro x hx
    have h1 := hasSum_artanh hx
    let idx : ℕ → ℕ := fun k ↦ 2 * k + 1
    have hinj : Function.Injective idx := fun u v huv ↦ by dsimp only [idx] at huv; omega
    have hout : ∀ j ∉ Set.range idx, a j * x ^ j = 0 := fun j hj ↦ by
      dsimp only [a]
      by_cases ho : Odd j
      · obtain ⟨k, rfl⟩ := ho
        exfalso; exact hj ⟨k, rfl⟩
      · rw [ite_eq_right ho, zero_mul]
    have hcomp : ∀ k : ℕ,
        ((fun j ↦ a j * x ^ j) ∘ idx) k = x ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
      intro k
      dsimp only [Function.comp_def, a, idx]
      rw [ite_eq_left ⟨k, rfl⟩]
      push_cast; ring
    have hcomp_sum : HasSum ((fun j ↦ a j * x ^ j) ∘ idx) (artanh x) := h1.congr_fun hcomp
    exact (hinj.hasSum_iff hout).mp hcomp_sum
  have hpow := (hasSum_pow_of_hasSum_zero ha0 ha_sum n ht).mul_left ((n ! : ℝ)⁻¹)
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [inv_mul_eq_div] at hpow
  refine hpow.congr_fun fun m ↦ ?_
  have hseq_eq : expBellPoly m n (fun j ↦ (j ! : ℝ) * a j) = expBellPoly m n artanhDerivSeq := by
    refine expBellPoly_congr fun j _ _ ↦ ?_
    dsimp only [a, artanhDerivSeq]
    by_cases ho : Odd j
    · rw [ite_eq_left ho, ite_eq_left ho]
      obtain ⟨p, rfl⟩ := ho
      rw [Nat.factorial_succ, Nat.add_sub_cancel]
      have hp : (((2 * p + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
      push_cast; field_simp [hp]
    · simp [ho]
  rw [hseq_eq]
  field_simp [hnf]

/-- Helper identifying the $m$-th Maclaurin coefficient of `hasSum_arctan_bell_series` with
`hasSum_arctan_pow_div_factorial`. -/
private lemma expBellPoly_arctan_coeff_eq {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    expBellPoly m n arctanDerivSeq / (m ! : ℝ) =
      if n ≤ m ∧ Even (m - n) then
        (-1 : ℝ) ^ ((m - n) / 2) * arctanPowerCoeff n ((m - n) / 2) / (m : ℝ)
      else 0 := by
  let d : ℕ → ℝ := fun r ↦
    if n ≤ r ∧ Even (r - n) then
      (-1 : ℝ) ^ ((r - n) / 2) * arctanPowerCoeff n ((r - n) / 2) / (r : ℝ)
    else 0
  have hd_sum : ∀ t : ℝ, |t| < 1 → HasSum (fun r ↦ d r * t ^ r) ((arctan t) ^ n / (n ! : ℝ)) := by
    intro t ht
    have h1 := hasSum_arctan_pow_div_factorial hn ht
    let idx : ℕ → ℕ := fun r ↦ 2 * r + n
    have hinj : Function.Injective idx := fun u v huv ↦ by dsimp only [idx] at huv; omega
    have hout : ∀ s ∉ Set.range idx, d s * t ^ s = 0 := fun s hs ↦ by
      dsimp only [d]
      by_cases hc : n ≤ s ∧ Even (s - n)
      · obtain ⟨r, hr⟩ := hc.2
        exfalso; exact hs ⟨r, by dsimp only [idx]; omega⟩
      · rw [ite_eq_right hc, zero_mul]
    have hcomp : ∀ r : ℕ,
        ((fun s ↦ d s * t ^ s) ∘ idx) r =
          (-1 : ℝ) ^ r * arctanPowerCoeff n r * (t ^ (2 * r + n) / (2 * (r : ℝ) + (n : ℝ))) := by
      intro r
      dsimp only [Function.comp_def, d, idx]
      have hc : n ≤ 2 * r + n ∧ Even (2 * r + n - n) := ⟨by omega, ⟨r, by omega⟩⟩
      rw [ite_eq_left hc, show (2 * r + n - n) / 2 = r by omega]
      push_cast; ring
    have hcomp_sum : HasSum ((fun s ↦ d s * t ^ s) ∘ idx) ((arctan t) ^ n / (n ! : ℝ)) :=
      h1.congr_fun hcomp
    exact (hinj.hasSum_iff hout).mp hcomp_sum
  exact powerSeries_coeff_eq
    (c := fun r ↦ expBellPoly r n arctanDerivSeq / (r ! : ℝ))
    (d := d)
    (fun t ht ↦ (hasSum_arctan_bell_series n ht).summable)
    (fun t ht ↦ (hd_sum t ht).summable)
    (fun t ht ↦ by rw [(hasSum_arctan_bell_series n ht).tsum_eq, (hd_sum t ht).tsum_eq])
    m

/-- Helper identifying the $m$-th Maclaurin coefficient of `hasSum_artanh_bell_series` with
`hasSum_artanh_pow_div_factorial`. -/
private lemma expBellPoly_artanh_coeff_eq {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    expBellPoly m n artanhDerivSeq / (m ! : ℝ) =
      if n ≤ m ∧ Even (m - n) then
        arctanPowerCoeff n ((m - n) / 2) / (m : ℝ)
      else 0 := by
  let d : ℕ → ℝ := fun r ↦
    if n ≤ r ∧ Even (r - n) then
      arctanPowerCoeff n ((r - n) / 2) / (r : ℝ)
    else 0
  have hd_sum : ∀ t : ℝ, |t| < 1 → HasSum (fun r ↦ d r * t ^ r) ((artanh t) ^ n / (n ! : ℝ)) := by
    intro t ht
    have h1 := hasSum_artanh_pow_div_factorial hn ht
    let idx : ℕ → ℕ := fun r ↦ 2 * r + n
    have hinj : Function.Injective idx := fun u v huv ↦ by dsimp only [idx] at huv; omega
    have hout : ∀ s ∉ Set.range idx, d s * t ^ s = 0 := fun s hs ↦ by
      dsimp only [d]
      by_cases hc : n ≤ s ∧ Even (s - n)
      · obtain ⟨r, hr⟩ := hc.2
        exfalso; exact hs ⟨r, by dsimp only [idx]; omega⟩
      · rw [ite_eq_right hc, zero_mul]
    have hcomp : ∀ r : ℕ,
        ((fun s ↦ d s * t ^ s) ∘ idx) r =
          arctanPowerCoeff n r * (t ^ (2 * r + n) / (2 * (r : ℝ) + (n : ℝ))) := by
      intro r
      dsimp only [Function.comp_def, d, idx]
      have hc : n ≤ 2 * r + n ∧ Even (2 * r + n - n) := ⟨by omega, ⟨r, by omega⟩⟩
      rw [ite_eq_left hc, show (2 * r + n - n) / 2 = r by omega]
      push_cast; ring
    have hcomp_sum : HasSum ((fun s ↦ d s * t ^ s) ∘ idx) ((artanh t) ^ n / (n ! : ℝ)) :=
      h1.congr_fun hcomp
    exact (hinj.hasSum_iff hout).mp hcomp_sum
  exact powerSeries_coeff_eq
    (c := fun r ↦ expBellPoly r n artanhDerivSeq / (r ! : ℝ))
    (d := d)
    (fun t ht ↦ (hasSum_artanh_bell_series n ht).summable)
    (fun t ht ↦ (hd_sum t ht).summable)
    (fun t ht ↦ by rw [(hasSum_artanh_bell_series n ht).tsum_eq, (hd_sum t ht).tsum_eq])
    m

/-- Even-offset evaluation of `expBellPoly` on `arctanDerivSeq` (including the
factorial factor $(2k + n - 1)!$):
for all $n \ge 1$ and $k \in \mathbb{N}$,
$$B_{2k + n, n}(0!, 0, -2!, 0, 4!, 0, \dots, (-1)^k (2k)!)
  = (-1)^k (2k + n - 1)! \, c(n, k),$$
where $c(n, k) = \mathrm{arctanPowerCoeff}\; n\; k$. -/
theorem expBellPoly_arctan_even {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    expBellPoly (2 * k + n) n arctanDerivSeq =
      (-1 : ℝ) ^ k * (((2 * k + n - 1)! : ℕ) : ℝ) * arctanPowerCoeff n k := by
  have heq := expBellPoly_arctan_coeff_eq hn (2 * k + n)
  have hc : n ≤ 2 * k + n ∧ Even (2 * k + n - n) := ⟨by omega, ⟨k, by omega⟩⟩
  rw [ite_eq_left hc, show (2 * k + n - n) / 2 = k by omega] at heq
  have hfac_split : (((2 * k + n)! : ℕ) : ℝ) =
      (((2 * k + n : ℕ) : ℝ)) * (((2 * k + n - 1)! : ℕ) : ℝ) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * k + n = r + 1 := ⟨2 * k + n - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
  have hpos : (((2 * k + n : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (((2 * k + n - 1)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac_split] at heq
  field_simp [hpos, hfac_ne] at heq
  linarith

/-- Odd-offset vanishing of `expBellPoly` on `arctanDerivSeq`:
for all $n \ge 1$ and $k \ge 1$,
$$B_{2k + n - 1, n}(0!, 0, -2!, 0, \dots, (-1)^{k-1} (2k - 2)!, 0) = 0.$$ -/
theorem expBellPoly_arctan_odd {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    expBellPoly (2 * k + n - 1) n arctanDerivSeq = 0 := by
  have heq := expBellPoly_arctan_coeff_eq hn (2 * k + n - 1)
  have hnc : ¬ (n ≤ 2 * k + n - 1 ∧ Even (2 * k + n - 1 - n)) := by
    rintro ⟨_, ⟨r, hr⟩⟩; omega
  rw [ite_eq_right hnc] at heq
  have hfac_ne : (((2 * k + n - 1)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact (div_eq_zero_iff.mp heq).resolve_right hfac_ne

/-- Even-offset evaluation of `expBellPoly` on `artanhDerivSeq` (including the
factorial factor $(2k + n - 1)!$):
for all $n \ge 1$ and $k \in \mathbb{N}$,
$$B_{2k + n, n}(0!, 0, 2!, 0, 4!, 0, \dots, (2k)!) = (2k + n - 1)! \, c(n, k).$$ -/
theorem expBellPoly_artanh_even {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    expBellPoly (2 * k + n) n artanhDerivSeq =
      (((2 * k + n - 1)! : ℕ) : ℝ) * arctanPowerCoeff n k := by
  have heq := expBellPoly_artanh_coeff_eq hn (2 * k + n)
  have hc : n ≤ 2 * k + n ∧ Even (2 * k + n - n) := ⟨by omega, ⟨k, by omega⟩⟩
  rw [ite_eq_left hc, show (2 * k + n - n) / 2 = k by omega] at heq
  have hfac_split : (((2 * k + n)! : ℕ) : ℝ) =
      (((2 * k + n : ℕ) : ℝ)) * (((2 * k + n - 1)! : ℕ) : ℝ) := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * k + n = r + 1 := ⟨2 * k + n - 1, by omega⟩
    rw [hr, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
  have hpos : (((2 * k + n : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (((2 * k + n - 1)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac_split] at heq
  field_simp [hpos, hfac_ne] at heq
  linarith

/-- Odd-offset vanishing of `expBellPoly` on `artanhDerivSeq`:
for all $n \ge 1$ and $k \ge 1$,
$$B_{2k + n - 1, n}(0!, 0, 2!, 0, \dots, (2k - 2)!, 0) = 0.$$ -/
theorem expBellPoly_artanh_odd {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    expBellPoly (2 * k + n - 1) n artanhDerivSeq = 0 := by
  have heq := expBellPoly_artanh_coeff_eq hn (2 * k + n - 1)
  have hnc : ¬ (n ≤ 2 * k + n - 1 ∧ Even (2 * k + n - 1 - n)) := by
    rintro ⟨_, ⟨r, hr⟩⟩; omega
  rw [ite_eq_right hnc] at heq
  have hfac_ne : (((2 * k + n - 1)! : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact (div_eq_zero_iff.mp heq).resolve_right hfac_ne

/-! ### Counterexamples Omitting the Factor $(2k + n - 1)!$ -/

/-- Counterexample when $(2k + n - 1)!$ is omitted on `arctanDerivSeq`:
at $n = 1, k = 1$, $B_{3, 1}(0!, 0, -2!) = -2$, whereas $(-1)^1 c(1, 1) = -1$. -/
theorem expBellPoly_arctan_paper_false :
    expBellPoly (2 * 1 + 1) 1 arctanDerivSeq ≠ (-1 : ℝ) ^ 1 * arctanPowerCoeff 1 1 := by
  rw [expBellPoly_arctan_even le_rfl 1]
  norm_num [Nat.factorial]

/-- Counterexample when $(2k + n - 1)!$ is omitted on `artanhDerivSeq`:
at $n = 1, k = 1$, $B_{3, 1}(0!, 0, 2!) = 2$, whereas $c(1, 1) = 1$. -/
theorem expBellPoly_artanh_paper_false :
    expBellPoly (2 * 1 + 1) 1 artanhDerivSeq ≠ arctanPowerCoeff 1 1 := by
  rw [expBellPoly_artanh_even le_rfl 1]
  norm_num [Nat.factorial]

end Papers.arxiv_2101_10686

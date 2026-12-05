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

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Maclaurin Series for Positive Integer Powers of $\arctan$ and $\mathrm{arctanh}$

This module formalizes Section 6 of Guo–Lim–Qi (`arXiv:2101.10686v8`), establishing the nested
harmonic-sum Maclaurin series expansions of $\frac{(\arctan t)^n}{n!}$ and
$\frac{(\mathrm{arctanh} t)^n}{n!}$ for all $n \ge 1$ and $|t| < 1$, together with the
equivalent Schwatt (1916) indexing and the concrete low-order instances $n = 1, 2, 3, 4, 5, 6$.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2101.10686»`:

- `arctanPowerCoeff`, `arctanPowerCoeff_def`, `arctanPowerCoeff_one`, `arctanPowerCoeff_succ`: the
  nested harmonic coefficient
  $$c(n, k) = \sum_{\ell_{n-1}=0}^{k} \frac{1}{2\ell_{n-1} + n - 1}
    \sum_{\ell_{n-2}=0}^{\ell_{n-1}} \frac{1}{2\ell_{n-2} + n - 2} \dotsm
    \sum_{\ell_1=0}^{\ell_2} \frac{1}{2\ell_1 + 1}$$
  for $n \ge 1$ and $k \in \mathbb{N}$ (with $c(1, k) = 1$).
- `arctanPowerCoeff_nonneg`, `arctanPowerCoeff_le`: nonnegativity and polynomial growth bound
  $c(n, k) \le (k + 1)^{n - 1}$.
- `hasSum_artanh_pow_div_factorial`: for $n \ge 1$ and $|t| < 1$,
  $$\frac{(\mathrm{arctanh} t)^n}{n!} =
    \sum_{k=0}^{\infty} c(n, k) \frac{t^{2k + n}}{2k + n}.$$
- `hasSum_arctan_pow_div_factorial`: for $n \ge 1$ and $|t| < 1$,
  $$\frac{(\arctan t)^n}{n!} =
    \sum_{k=0}^{\infty} (-1)^k c(n, k) \frac{t^{2k + n}}{2k + n}.$$
- `hasSum_arctan_pow_schwatt`: the $1$-indexed Schwatt (1916) form of $(\arctan x)^p$.
- `hasSum_arctan_sq_div_two`, `hasSum_arctan_cube_div_six`, `hasSum_artanh`,
  `hasSum_artanh_sq_div_two`, `hasSum_artanh_cube_div_six`: explicit low-order specializations
  matching Section 6.

## Source correspondence

All references are to `main.tex` (`arXiv:2101.10686v8`):
- `\label{arctan-power-series-expansion-gen}`, `\label{Schwatt-Phil.Mag.1916-series}`
  (lines 687–726): `arctanPowerCoeff`, `hasSum_arctan_pow_div_factorial`,
  `hasSum_arctan_pow_schwatt`, `hasSum_arctan_sq_div_two`, `hasSum_arctan_cube_div_six`.
- `\label{arctanh-power-series-expansion-gen}` (lines 728–783):
  `hasSum_artanh_pow_div_factorial`, `hasSum_artanh`, `hasSum_artanh_sq_div_two`,
  `hasSum_artanh_cube_div_six`.
-/

public section

namespace Papers.arxiv_2101_10686

open Filter Finset MeasureTheory Real Set
open scoped Nat Topology

/-! ### Nested harmonic coefficients for $(\arctan t)^n$ and $(\mathrm{arctanh} t)^n$ -/

/-- The nested harmonic sum coefficient $c(n, k)$ appearing in the Maclaurin series of
$(\arctan t)^n / n!$ and $(\mathrm{arctanh} t)^n / n!$:
- $c(0, k) = 0$ (unused dummy for $n = 0$),
- $c(1, k) = 1$,
- $c(n + 1, k) = \sum_{\ell = 0}^{k} \frac{c(n, \ell)}{2 \ell + n}$ for $n \ge 1$.
For $n \ge 1$, this equals
$\sum_{\ell_{n-1}=0}^k \frac{1}{2\ell_{n-1}+n-1} \dotsm
\sum_{\ell_1=0}^{\ell_2} \frac{1}{2\ell_1+1}$.
-/
noncomputable def arctanPowerCoeff : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, k =>
    ∑ l ∈ Finset.range (k + 1), arctanPowerCoeff (n + 1) l / (2 * (l : ℝ) + (n + 1 : ℝ))

/-- Definitional unfolding of `arctanPowerCoeff`. -/
theorem arctanPowerCoeff_def (n k : ℕ) :
    arctanPowerCoeff n k =
      match n with
      | 0 => 0
      | 1 => 1
      | m + 2 =>
        ∑ l ∈ Finset.range (k + 1), arctanPowerCoeff (m + 1) l / (2 * (l : ℝ) + (m + 1 : ℝ)) := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Base value $c(1, k) = 1$. -/
@[simp, grind =]
theorem arctanPowerCoeff_one (k : ℕ) : arctanPowerCoeff 1 k = 1 := by rfl

/-- Recursive step for $n \ge 1$:
$c(n + 1, k) = \sum_{\ell=0}^k \frac{c(n, \ell)}{2\ell + n}$. -/
theorem arctanPowerCoeff_succ {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    arctanPowerCoeff (n + 1) k =
      ∑ l ∈ Finset.range (k + 1), arctanPowerCoeff n l / (2 * (l : ℝ) + (n : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [arctanPowerCoeff_def]
  simp only [Nat.cast_add, Nat.cast_one]

/-- Explicit value at $n = 2$: $c(2, k) = \sum_{\ell=0}^k \frac{1}{2\ell + 1}$. -/
theorem arctanPowerCoeff_two (k : ℕ) :
    arctanPowerCoeff 2 k = ∑ l ∈ Finset.range (k + 1), (1 : ℝ) / (2 * (l : ℝ) + 1) := by
  rw [arctanPowerCoeff_succ (by omega)]
  simp

/-- Explicit value at $n = 3$:
$c(3, k) = \sum_{\ell_2=0}^k \frac{1}{2\ell_2 + 2}
\sum_{\ell_1=0}^{\ell_2} \frac{1}{2\ell_1 + 1}$. -/
theorem arctanPowerCoeff_three (k : ℕ) :
    arctanPowerCoeff 3 k =
      ∑ l₂ ∈ Finset.range (k + 1),
        (1 : ℝ) / (2 * (l₂ : ℝ) + 2) *
          ∑ l₁ ∈ Finset.range (l₂ + 1), (1 : ℝ) / (2 * (l₁ : ℝ) + 1) := by
  rw [arctanPowerCoeff_succ (by omega)]
  refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
  rw [arctanPowerCoeff_two]
  push_cast
  ring

/-- Nonnegativity of `arctanPowerCoeff`. -/
theorem arctanPowerCoeff_nonneg (n k : ℕ) : 0 ≤ arctanPowerCoeff n k := by
  induction n generalizing k with
  | zero => simp [arctanPowerCoeff_def]
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [arctanPowerCoeff_succ (Nat.succ_pos m)]
      refine Finset.sum_nonneg fun l _ ↦ div_nonneg (ih l) (by positivity)

/-- Polynomial growth bound: for every $n \ge 1$ and $k \in \mathbb{N}$,
$c(n, k) \le (k + 1)^{n - 1}$. -/
theorem arctanPowerCoeff_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    arctanPowerCoeff n k ≤ ((k + 1 : ℝ)) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [arctanPowerCoeff_succ (Nat.succ_pos m)]
    calc
      ∑ l ∈ Finset.range (k + 1),
          arctanPowerCoeff (m + 1) l / (2 * (l : ℝ) + ((m + 1 : ℕ) : ℝ))
          ≤ ∑ _l ∈ Finset.range (k + 1), ((k + 1 : ℝ)) ^ m := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hden : (1 : ℝ) ≤ 2 * (l : ℝ) + ((m + 1 : ℕ) : ℝ) := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) m]
        have hle1 : arctanPowerCoeff (m + 1) l / (2 * (l : ℝ) + ((m + 1 : ℕ) : ℝ)) ≤
            arctanPowerCoeff (m + 1) l :=
          div_le_self (arctanPowerCoeff_nonneg _ _) hden
        have hle2 : ((l + 1 : ℝ)) ^ m ≤ ((k + 1 : ℝ)) ^ m := by
          gcongr
        exact hle1.trans ((ih l (Nat.succ_pos m)).trans hle2)
      _ = ((k + 1 : ℝ)) ^ (m + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ']
        push_cast
        ring

/-! ### Auxiliary summability and term-by-term integration lemmas -/

/-- Summability of $k \mapsto (k + 1)^m r^k$ for $|r| < 1$. -/
private lemma summable_pow_mul_geometric {m : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ((k + 1 : ℝ)) ^ m * r ^ k := by
  have h0 : Summable fun k : ℕ ↦ ((k : ℝ)) ^ m * r ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one m (by rwa [Real.norm_of_nonneg hr0])
  have hshift : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ m * r ^ (k + 1) :=
    (summable_nat_add_iff 1).mpr h0
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    rw [zero_pow hk, mul_zero]
  · have hdiv := hshift.mul_right r⁻¹
    refine hdiv.congr fun k ↦ ?_
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hrpos.ne']

/-- Uniform domination bound for the $n$-th Maclaurin series of $\mathrm{arctanh}^n / n!$ and
$\arctan^n / n!$ on $[-R, R]$ for any $0 \le R < 1$. -/
private lemma summable_arctanPowerCoeff_bound {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    (hR0 : 0 ≤ R) (hR1 : R < 1) :
    Summable fun k : ℕ ↦ arctanPowerCoeff n k * (R ^ (2 * k + n) / (2 * (k : ℝ) + (n : ℝ))) := by
  have hR2 : R ^ 2 < 1 := by nlinarith
  have hgeom : Summable fun k : ℕ ↦ ((k + 1 : ℝ)) ^ (n - 1) * (R ^ 2) ^ k :=
    summable_pow_mul_geometric (sq_nonneg R) hR2
  refine (hgeom.mul_left (R ^ n)).of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · exact mul_nonneg (arctanPowerCoeff_nonneg n k) (div_nonneg (pow_nonneg hR0 _) (by positivity))
  · have hden : (1 : ℝ) ≤ 2 * (k : ℝ) + (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : R ^ (2 * k + n) / (2 * (k : ℝ) + (n : ℝ)) ≤ R ^ (2 * k + n) :=
      div_le_self (pow_nonneg hR0 _) hden
    have hpow : R ^ (2 * k + n) = R ^ n * (R ^ 2) ^ k := by
      rw [pow_add, pow_mul]; ring
    calc
      arctanPowerCoeff n k * (R ^ (2 * k + n) / (2 * (k : ℝ) + (n : ℝ)))
          ≤ ((k + 1 : ℝ)) ^ (n - 1) * R ^ (2 * k + n) :=
        mul_le_mul (arctanPowerCoeff_le hn k) hdiv (by positivity) (by positivity)
      _ = R ^ n * (((k + 1 : ℝ)) ^ (n - 1) * (R ^ 2) ^ k) := by rw [hpow]; ring

/-- Cauchy product helper: if $\sum_k a_k t^{2k+n}$ converges absolutely with $|t| < 1$,
then multiplying by $(1 - t^2)^{-1} = \sum_j t^{2j}$ produces
$\sum_k (\sum_{j=0}^k a_j) t^{2k+n}$. -/
private lemma hasSum_cauchy_mul_inv_one_sub_sq {a : ℕ → ℝ} {n : ℕ} {x S : ℝ}
    (hx : |x| < 1) (ha : HasSum (fun k ↦ a k * x ^ (2 * k + n)) S)
    (habs : Summable fun k ↦ |a k * x ^ (2 * k + n)|) :
    HasSum (fun k ↦ (∑ j ∈ Finset.range (k + 1), a j) * x ^ (2 * k + n))
      (S / (1 - x ^ 2)) := by
  have hx2 : |x ^ 2| < 1 := by rw [abs_pow]; nlinarith [abs_nonneg x]
  have hgeom : HasSum (fun j : ℕ ↦ (x ^ 2) ^ j) (1 - x ^ 2)⁻¹ :=
    hasSum_geometric_of_abs_lt_one hx2
  have hgeom_abs : Summable fun j : ℕ ↦ |(x ^ 2) ^ j| := by
    simpa [abs_pow] using summable_geometric_of_abs_lt_one hx2
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (f := fun k ↦ a k * x ^ (2 * k + n)) (g := fun j ↦ (x ^ 2) ^ j)
    (by simpa [Real.norm_eq_abs] using habs) (by simpa [Real.norm_eq_abs] using hgeom_abs)
  rw [ha.tsum_eq, hgeom.tsum_eq, ← div_eq_mul_inv] at hprod
  refine hprod.congr_fun fun k ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : 2 * j + n + 2 * (k - j) = 2 * k + n := by omega
  rw [← pow_mul, mul_assoc, ← pow_add, hexp]

/-- Alternating Cauchy product helper for $(1 + x^2)^{-1} = \sum_j (-1)^j x^{2j}$:
if $\sum_k (-1)^k a_k x^{2k+n} = S$ absolutely and $|x| < 1$, then multiplying by
$(1 + x^2)^{-1}$ yields $\sum_k (-1)^k (\sum_{j=0}^k a_j) x^{2k+n} = S / (1 + x^2)$. -/
private lemma hasSum_cauchy_mul_inv_one_add_sq {a : ℕ → ℝ} {n : ℕ} {x S : ℝ}
    (hx : |x| < 1) (ha : HasSum (fun k ↦ (-1 : ℝ) ^ k * a k * x ^ (2 * k + n)) S)
    (habs : Summable fun k ↦ |(-1 : ℝ) ^ k * a k * x ^ (2 * k + n)|) :
    HasSum (fun k ↦ (-1 : ℝ) ^ k * (∑ j ∈ Finset.range (k + 1), a j) * x ^ (2 * k + n))
      (S / (1 + x ^ 2)) := by
  have hx2 : |-(x ^ 2)| < 1 := by rw [abs_neg, abs_pow]; nlinarith [abs_nonneg x]
  have hgeom : HasSum (fun j : ℕ ↦ (-(x ^ 2)) ^ j) (1 + x ^ 2)⁻¹ := by
    simpa [sub_neg_eq_add] using hasSum_geometric_of_abs_lt_one hx2
  have hgeom_abs : Summable fun j : ℕ ↦ |(-(x ^ 2)) ^ j| := by
    simpa [abs_pow] using summable_geometric_of_abs_lt_one hx2
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (f := fun k ↦ (-1 : ℝ) ^ k * a k * x ^ (2 * k + n))
    (g := fun j ↦ (-(x ^ 2)) ^ j) (by simpa [Real.norm_eq_abs] using habs)
    (by simpa [Real.norm_eq_abs] using hgeom_abs)
  rw [ha.tsum_eq, hgeom.tsum_eq, ← div_eq_mul_inv] at hprod
  refine hprod.congr_fun fun k ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : 2 * j + n + 2 * (k - j) = 2 * k + n := by omega
  have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j) = (-1 : ℝ) ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hjk]
  have hneg : (-(x ^ 2)) ^ (k - j) = (-1 : ℝ) ^ (k - j) * x ^ (2 * (k - j)) := by
    rw [neg_pow, ← pow_mul]
  rw [hneg]
  calc
    (-1 : ℝ) ^ k * a j * x ^ (2 * k + n)
        = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j)) * a j * (x ^ (2 * j + n) * x ^ (2 * (k - j))) := by
      rw [hsign, ← pow_add, hexp]
    _ = (-1 : ℝ) ^ j * a j * x ^ (2 * j + n) * ((-1 : ℝ) ^ (k - j) * x ^ (2 * (k - j))) := by
      ring

/-- Term-by-term interval integration of a power series $\sum_k b_k x^{2k+n}$ dominated by
$\sum_k |b_k| R^{2k+n}$ on $[0, t]$ with $|t| \le R$. -/
private lemma hasSum_integral_odd_power_series {b : ℕ → ℝ} {n : ℕ} {t : ℝ} {F : ℝ → ℝ}
    (hb : Summable fun k : ℕ ↦ |b k| * |t| ^ (2 * k + n))
    (hsum : ∀ x ∈ uIcc (0 : ℝ) t, HasSum (fun k : ℕ ↦ b k * x ^ (2 * k + n)) (F x)) :
    HasSum (fun k : ℕ ↦ b k * (t ^ (2 * k + n + 1) / (2 * (k : ℝ) + (n : ℝ) + 1)))
      (∫ x in (0 : ℝ)..t, F x) := by
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (fun x : ℝ ↦ b k * x ^ (2 * k + n))
      (volume.restrict (uIoc 0 t)) := fun k ↦ (by fun_prop : Continuous _).aestronglyMeasurable
  have hbound : ∀ k : ℕ, ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) t →
      ‖b k * x ^ (2 * k + n)‖ ≤ |b k| * |t| ^ (2 * k + n) := fun k ↦
    ae_of_all _ fun x hx ↦ by
      have hx_le : |x| ≤ |t| := by
        rw [Set.uIoc_eq_union] at hx
        rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · rw [abs_of_pos hx1, abs_of_pos (hx1.trans_le hx2)]; exact hx2
        · rw [abs_of_nonpos hx2, abs_of_neg (hx1.trans_le hx2)]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx_le _) (abs_nonneg _)
  have hlim : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) t →
      HasSum (fun k : ℕ ↦ b k * x ^ (2 * k + n)) (F x) :=
    ae_of_all _ fun x hx ↦ hsum x (Set.uIoc_subset_uIcc hx)
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun k _ ↦ |b k| * |t| ^ (2 * k + n)) hmeas hbound
    (ae_of_all _ fun _ _ ↦ hb) intervalIntegrable_const hlim
  refine hint.congr_fun fun k ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  push_cast
  ring

/-! ### Maclaurin series of $(\mathrm{arctanh} t)^n / n!$ -/

/-- Maclaurin series expansion of $(\mathrm{arctanh} t)^n / n!$:
for every $n \ge 1$ and every real $t$ with $|t| < 1$,
$$\frac{(\mathrm{arctanh} t)^n}{n!} =
  \sum_{k=0}^{\infty} c(n, k) \frac{t^{2k + n}}{2k + n},$$
where $c(n, k) = \mathrm{arctanPowerCoeff}\; n\; k$. -/
theorem hasSum_artanh_pow_div_factorial {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦ arctanPowerCoeff n k * (t ^ (2 * k + n) / (2 * (k : ℝ) + (n : ℝ))))
      ((artanh t) ^ n / (n ! : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m generalizing t with
  | zero =>
    have hmem : t ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp ht
    have hint : ∫ x in (0 : ℝ)..t, (1 - x ^ 2)⁻¹ = artanh t :=
      Real.integral_one_sub_sq_inv_eq_artanh hmem
    have hsum_geom : ∀ x ∈ uIcc (0 : ℝ) t,
        HasSum (fun k : ℕ ↦ (1 : ℝ) * x ^ (2 * k + 0)) (1 - x ^ 2)⁻¹ := fun x hx ↦ by
      have hx_mem : x ∈ Ioo (-1 : ℝ) 1 :=
        Set.ordConnected_Ioo.uIcc_subset (by norm_num) hmem hx
      have hx2 : |x ^ 2| < 1 := by
        rw [abs_pow]
        have hax : |x| < 1 := abs_lt.mpr hx_mem
        nlinarith [abs_nonneg x]
      simpa [pow_mul] using hasSum_geometric_of_abs_lt_one hx2
    have habs : Summable fun k : ℕ ↦ |(1 : ℝ)| * |t| ^ (2 * k + 0) := by
      have ht2 : |t| ^ 2 < 1 := by nlinarith [abs_nonneg t]
      simpa [pow_mul] using summable_geometric_of_lt_one (sq_nonneg |t|) ht2
    have hres := hasSum_integral_odd_power_series (b := fun _ ↦ (1 : ℝ)) (n := 0) habs hsum_geom
    rw [hint] at hres
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, pow_one, div_one]
    refine hres.congr_fun fun k ↦ ?_
    simp only [arctanPowerCoeff_one, Nat.cast_zero, add_zero]
  | succ m ih =>
    have hmem : t ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp ht
    have hsub : uIcc (0 : ℝ) t ⊆ Ioo (-1 : ℝ) 1 :=
      Set.ordConnected_Ioo.uIcc_subset (by norm_num) hmem
    have hftc :
        ∫ x in (0 : ℝ)..t, ((artanh x) ^ (m + 1) / ((m + 1)! : ℝ)) / (1 - x ^ 2) =
          (artanh t) ^ (m + 2) / ((m + 2)! : ℝ) := by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun y : ℝ ↦ (artanh y) ^ (m + 2) / ((m + 2)! : ℝ))
            (((artanh x) ^ (m + 1) / ((m + 1)! : ℝ)) / (1 - x ^ 2)) x := fun x hx ↦ by
        have h1 := ((Real.hasDerivAt_artanh (hsub hx)).pow (m + 2)).div_const (((m + 2)! : ℝ))
        refine h1.congr_deriv ?_
        rw [show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ (m + 1)]
        have hfac : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hfac, hm2]
        ring
      have hcont : ContinuousOn
          (fun x : ℝ ↦ ((artanh x) ^ (m + 1) / ((m + 1)! : ℝ)) / (1 - x ^ 2)) (uIcc 0 t) := by
        refine ((Real.continuousOn_artanh.mono hsub).pow (m + 1) |>.div_const _).div
          (by fun_prop) fun x hx ↦ ?_
        have hxm := hsub hx
        nlinarith [hxm.1, hxm.2]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
        Real.artanh_zero, zero_pow (Nat.succ_ne_zero _), zero_div, sub_zero]
    let b : ℕ → ℝ := fun k ↦
      ∑ j ∈ Finset.range (k + 1), arctanPowerCoeff (m + 1) j / (2 * (j : ℝ) + ((m + 1 : ℕ) : ℝ))
    have hb_eq : ∀ k : ℕ, b k = arctanPowerCoeff (m + 2) k := fun k ↦
      (arctanPowerCoeff_succ (Nat.succ_pos m) k).symm
    have hsum_x : ∀ x ∈ uIcc (0 : ℝ) t,
        HasSum (fun k : ℕ ↦ b k * x ^ (2 * k + (m + 1)))
          (((artanh x) ^ (m + 1) / ((m + 1)! : ℝ)) / (1 - x ^ 2)) := fun x hx ↦ by
      have hxabs : |x| < 1 := abs_lt.mpr (hsub hx)
      have hih := ih hxabs
      have habs_x : Summable fun k : ℕ ↦
          |arctanPowerCoeff (m + 1) k / (2 * (k : ℝ) + ((m + 1 : ℕ) : ℝ)) *
            x ^ (2 * k + (m + 1))| := by
        have hbd := summable_arctanPowerCoeff_bound (n := m + 1) (Nat.succ_pos m)
          (abs_nonneg x) hxabs
        refine hbd.congr fun k ↦ ?_
        rw [abs_mul, abs_div, abs_pow, abs_of_nonneg (arctanPowerCoeff_nonneg _ _),
          abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + ((m + 1 : ℕ) : ℝ))]
        ring
      have hih' : HasSum
          (fun k : ℕ ↦ arctanPowerCoeff (m + 1) k / (2 * (k : ℝ) + ((m + 1 : ℕ) : ℝ)) *
            x ^ (2 * k + (m + 1)))
          ((artanh x) ^ (m + 1) / ((m + 1)! : ℝ)) :=
        hih.congr_fun fun k ↦ by push_cast; ring
      exact hasSum_cauchy_mul_inv_one_sub_sq hxabs hih' habs_x
    have habs_b : Summable fun k : ℕ ↦ |b k| * |t| ^ (2 * k + (m + 1)) := by
      have h2 : |t| ^ 2 < 1 := by nlinarith [abs_nonneg t]
      have hgeom := summable_pow_mul_geometric (m := m + 1) (sq_nonneg |t|) h2
      refine (hgeom.mul_left (|t| ^ (m + 1))).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      rw [hb_eq, abs_of_nonneg (arctanPowerCoeff_nonneg _ _)]
      have hle := arctanPowerCoeff_le (n := m + 2) (by omega) k
      simp only [show m + 2 - 1 = m + 1 by omega] at hle
      have hpow : |t| ^ (2 * k + (m + 1)) = |t| ^ (m + 1) * (|t| ^ 2) ^ k := by
        rw [pow_add, pow_mul]; ring
      rw [hpow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hle (pow_nonneg (sq_nonneg |t|) k))
        (pow_nonneg (abs_nonneg t) (m + 1))
    have hres := hasSum_integral_odd_power_series habs_b hsum_x
    rw [hftc] at hres
    refine hres.congr_fun fun k ↦ ?_
    rw [hb_eq]
    have hexp : 2 * k + (m + 1) + 1 = 2 * k + (m + 2) := by omega
    rw [hexp]
    push_cast
    ring

/-! ### Maclaurin series of $(\arctan t)^n / n!$ -/

/-- Maclaurin series expansion of $(\arctan t)^n / n!$:
for every $n \ge 1$ and every real $t$ with $|t| < 1$,
$$\frac{(\arctan t)^n}{n!} =
  \sum_{k=0}^{\infty} (-1)^k c(n, k) \frac{t^{2k + n}}{2k + n},$$
where $c(n, k) = \mathrm{arctanPowerCoeff}\; n\; k$. -/
theorem hasSum_arctan_pow_div_factorial {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦
        (-1 : ℝ) ^ k * arctanPowerCoeff n k * (t ^ (2 * k + n) / (2 * (k : ℝ) + (n : ℝ))))
      ((arctan t) ^ n / (n ! : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m generalizing t with
  | zero =>
    have h := Real.hasSum_arctan (x := t) (by rwa [Real.norm_eq_abs])
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, pow_one, div_one]
    refine h.congr_fun fun k ↦ ?_
    simp only [arctanPowerCoeff_one, mul_one]
    push_cast
    ring
  | succ m ih =>
    have hmem : t ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp ht
    have hsub : uIcc (0 : ℝ) t ⊆ Ioo (-1 : ℝ) 1 :=
      Set.ordConnected_Ioo.uIcc_subset (by norm_num) hmem
    have hftc :
        ∫ x in (0 : ℝ)..t, ((arctan x) ^ (m + 1) / ((m + 1)! : ℝ)) / (1 + x ^ 2) =
          (arctan t) ^ (m + 2) / ((m + 2)! : ℝ) := by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun y : ℝ ↦ (arctan y) ^ (m + 2) / ((m + 2)! : ℝ))
            (((arctan x) ^ (m + 1) / ((m + 1)! : ℝ)) / (1 + x ^ 2)) x := fun x _ ↦ by
        have h1 := ((Real.hasDerivAt_arctan x).pow (m + 2)).div_const (((m + 2)! : ℝ))
        refine h1.congr_deriv ?_
        rw [show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ (m + 1)]
        have hfac : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
        push_cast
        field_simp [hfac, hm2, hpos.ne']
        ring
      have hcont : ContinuousOn
          (fun x : ℝ ↦ ((arctan x) ^ (m + 1) / ((m + 1)! : ℝ)) / (1 + x ^ 2)) (uIcc 0 t) := by
        refine (((Real.continuous_arctan.pow (m + 1)).div_const _).continuousOn).div
          (by fun_prop) fun x _ ↦ by positivity
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
        Real.arctan_zero, zero_pow (Nat.succ_ne_zero _), zero_div, sub_zero]
    let b : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * arctanPowerCoeff (m + 2) k
    have hsum_x : ∀ x ∈ uIcc (0 : ℝ) t,
        HasSum (fun k : ℕ ↦ b k * x ^ (2 * k + (m + 1)))
          (((arctan x) ^ (m + 1) / ((m + 1)! : ℝ)) / (1 + x ^ 2)) := fun x hx ↦ by
      have hxabs : |x| < 1 := abs_lt.mpr (hsub hx)
      have hih := ih hxabs
      have habs_x : Summable fun k : ℕ ↦
          |(-1 : ℝ) ^ k * (arctanPowerCoeff (m + 1) k / (2 * (k : ℝ) + ((m + 1 : ℕ) : ℝ))) *
            x ^ (2 * k + (m + 1))| := by
        have hbd := summable_arctanPowerCoeff_bound (n := m + 1) (Nat.succ_pos m)
          (abs_nonneg x) hxabs
        refine hbd.congr fun k ↦ ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div, abs_pow,
          abs_of_nonneg (arctanPowerCoeff_nonneg _ _),
          abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ) + ((m + 1 : ℕ) : ℝ))]
        ring
      have hih' : HasSum
          (fun k : ℕ ↦
            (-1 : ℝ) ^ k * (arctanPowerCoeff (m + 1) k / (2 * (k : ℝ) + ((m + 1 : ℕ) : ℝ))) *
              x ^ (2 * k + (m + 1)))
          ((arctan x) ^ (m + 1) / ((m + 1)! : ℝ)) :=
        hih.congr_fun fun k ↦ by push_cast; ring
      have hcauchy := hasSum_cauchy_mul_inv_one_add_sq hxabs hih' habs_x
      refine hcauchy.congr_fun fun k ↦ ?_
      dsimp only [b]
      rw [arctanPowerCoeff_succ (Nat.succ_pos m) k]
    have habs_b : Summable fun k : ℕ ↦ |b k| * |t| ^ (2 * k + (m + 1)) := by
      have h2 : |t| ^ 2 < 1 := by nlinarith [abs_nonneg t]
      have hgeom := summable_pow_mul_geometric (m := m + 1) (sq_nonneg |t|) h2
      refine (hgeom.mul_left (|t| ^ (m + 1))).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      dsimp only [b]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (arctanPowerCoeff_nonneg _ _)]
      have hle := arctanPowerCoeff_le (n := m + 2) (by omega) k
      simp only [show m + 2 - 1 = m + 1 by omega] at hle
      have hpow : |t| ^ (2 * k + (m + 1)) = |t| ^ (m + 1) * (|t| ^ 2) ^ k := by
        rw [pow_add, pow_mul]; ring
      rw [hpow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hle (pow_nonneg (sq_nonneg |t|) k))
        (pow_nonneg (abs_nonneg t) (m + 1))
    have hres := hasSum_integral_odd_power_series habs_b hsum_x
    rw [hftc] at hres
    refine hres.congr_fun fun k ↦ ?_
    dsimp only [b]
    have hexp : 2 * k + (m + 1) + 1 = 2 * k + (m + 2) := by omega
    rw [hexp]
    push_cast
    ring

/-- Schwatt's (1916) form of the Maclaurin series for $(\arctan x)^p$:
for $p \ge 1$ and $|x| < 1$,
$$(\arctan x)^p = p! \sum_{k=0}^{\infty} (-1)^k c(p, k) \frac{x^{2k + p}}{2k + p}.$$ -/
theorem hasSum_arctan_pow_schwatt {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun k : ℕ ↦
        (p ! : ℝ) * ((-1 : ℝ) ^ k * arctanPowerCoeff p k * (x ^ (2 * k + p) / (2 * (k : ℝ) + p))))
      ((arctan x) ^ p) := by
  have h := (hasSum_arctan_pow_div_factorial hp hx).mul_left (p ! : ℝ)
  have hfac : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  rwa [mul_div_cancel₀ _ hfac] at h

/-! ### Low-order explicit specializations -/

/-- Maclaurin series of $\mathrm{arctanh} t$ for $|t| < 1$:
$\mathrm{arctanh} t = \sum_{k=0}^{\infty} \frac{t^{2k+1}}{2k+1}$. -/
theorem hasSum_artanh {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) (artanh t) := by
  have h := hasSum_artanh_pow_div_factorial (n := 1) (by omega) ht
  simpa using h

/-- Maclaurin series of $(\arctan t)^2 / 2!$ for $|t| < 1$ (Jolley (820)):
$\frac{(\arctan t)^2}{2} = \sum_{k=0}^{\infty} (-1)^k
  \left(\sum_{\ell=0}^k \frac{1}{2\ell + 1}\right) \frac{t^{2k+2}}{2k+2}$. -/
theorem hasSum_arctan_sq_div_two {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦
        (-1 : ℝ) ^ k * (∑ l ∈ Finset.range (k + 1), (1 : ℝ) / (2 * (l : ℝ) + 1)) *
          (t ^ (2 * k + 2) / (2 * (k : ℝ) + 2)))
      ((arctan t) ^ 2 / 2) := by
  have h := hasSum_arctan_pow_div_factorial (n := 2) (by omega) ht
  simpa [arctanPowerCoeff_two] using h

/-- Maclaurin series of $(\arctan t)^3 / 3!$ for $|t| < 1$ (Jolley (821)). -/
theorem hasSum_arctan_cube_div_six {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦
        (-1 : ℝ) ^ k *
          (∑ l₂ ∈ Finset.range (k + 1),
            (1 : ℝ) / (2 * (l₂ : ℝ) + 2) *
              ∑ l₁ ∈ Finset.range (l₂ + 1), (1 : ℝ) / (2 * (l₁ : ℝ) + 1)) *
          (t ^ (2 * k + 3) / (2 * (k : ℝ) + 3)))
      ((arctan t) ^ 3 / 6) := by
  have h := hasSum_arctan_pow_div_factorial (n := 3) (by omega) ht
  have h6 : ((3 ! : ℕ) : ℝ) = 6 := by norm_num
  rw [h6] at h
  simpa [arctanPowerCoeff_three] using h

/-- Maclaurin series of $(\mathrm{arctanh} t)^2 / 2!$ for $|t| < 1$. -/
theorem hasSum_artanh_sq_div_two {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦
        (∑ l ∈ Finset.range (k + 1), (1 : ℝ) / (2 * (l : ℝ) + 1)) *
          (t ^ (2 * k + 2) / (2 * (k : ℝ) + 2)))
      ((artanh t) ^ 2 / 2) := by
  have h := hasSum_artanh_pow_div_factorial (n := 2) (by omega) ht
  simpa [arctanPowerCoeff_two] using h

/-- Maclaurin series of $(\mathrm{arctanh} t)^3 / 3!$ for $|t| < 1$. -/
theorem hasSum_artanh_cube_div_six {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦
        (∑ l₂ ∈ Finset.range (k + 1),
          (1 : ℝ) / (2 * (l₂ : ℝ) + 2) *
            ∑ l₁ ∈ Finset.range (l₂ + 1), (1 : ℝ) / (2 * (l₁ : ℝ) + 1)) *
          (t ^ (2 * k + 3) / (2 * (k : ℝ) + 3)))
      ((artanh t) ^ 3 / 6) := by
  have h := hasSum_artanh_pow_div_factorial (n := 3) (by omega) ht
  have h6 : ((3 ! : ℕ) : ℝ) = 6 := by norm_num
  rw [h6] at h
  simpa [arctanPowerCoeff_three] using h

end Papers.arxiv_2101_10686

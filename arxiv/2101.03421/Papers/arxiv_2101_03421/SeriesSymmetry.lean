module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaowei Wang, "On Some Integral Representation Of \zeta(n) Involving Nielsen's Generalized
Polylogarithms And The Related Partition Problem", arXiv:2101.03421,
https://arxiv.org/abs/2101.03421. Original paper copyright (c) 2021 Xiaowei Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import PaperLib.NumberTheory.MultipleZeta.Duality
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Composition-Harmonic Sums and Series Duality (`arXiv:2101.03421`)

This module formalizes the composition-harmonic sums $S_n^{(k)}$, their generating formal power
series $(-\log(1 - X))^k$, their exact bridge to repeated-unit multiple harmonic numbers
$H_{n-1}^{[k-1]}$ (`MultipleZeta.multipleHarmonicUnit`), the real convergent power series
expansion for $(-\log(1 - t))^b$ on $|t| < 1$, the evaluation in terms of Nielsen multiple zeta
values $\zeta(b + 1, \{1\}^{a - 1})$, and the symmetry of series representation together with its
Riemann zeta corollary.

## Main declarations

- `Papers.«arxiv-2101.03421».compHarmonicSum`: composition-harmonic sum
  $S_n^{(k)} = \sum_{m_1 + \cdots + m_k = n} \prod_{j=1}^k m_j^{-1}$ over positive summands
  $m_j \ge 1$.
- `Papers.«arxiv-2101.03421».compHarmonicSum_def`,
  `Papers.«arxiv-2101.03421».compHarmonicSum_zero_left`,
  `Papers.«arxiv-2101.03421».compHarmonicSum_zero_right`,
  `Papers.«arxiv-2101.03421».compHarmonicSum_eq_zero_of_lt`,
  `Papers.«arxiv-2101.03421».compHarmonicSum_nonneg`,
  `Papers.«arxiv-2101.03421».compHarmonicSum_one_left`,
  `Papers.«arxiv-2101.03421».compHarmonicSum_two_left`,
  `Papers.«arxiv-2101.03421».compHarmonicSum_succ_left`: basic
  evaluations, boundary vanishing, nonnegativity, the $k = 1, 2$ closed forms, and convolution
  recurrence.
- `Papers.«arxiv-2101.03421».logOneSubSeries`,
  `Papers.«arxiv-2101.03421».coeff_logOneSubSeries_pow`: formal power series
  $\sum_{m=1}^\infty \frac{X^m}{m}$ and coefficient identity
  $[X^n]\,(\mathrm{logOneSubSeries})^k = S_n^{(k)}$.
- `Papers.«arxiv-2101.03421».compHarmonicSum_div_factorial_eq_multipleHarmonicUnit`: exact bridge
  $S_n^{(k)} / k! = H_{n-1}^{[k-1]} / n$ for $k \ge 1$ and $n \ge 1$.
- `Papers.«arxiv-2101.03421».hasSum_compHarmonicSum_mul_pow`,
  `Papers.«arxiv-2101.03421».hasSum_compHarmonicSum_two_mul_pow`: real power series convergence
  $\sum_{n=0}^\infty S_{n+b}^{(b)} t^{n+b} = (-\log(1 - t))^b$ for $|t| < 1$ and $b \ge 1$, and
  the $b = 2$ division form.
- `Papers.«arxiv-2101.03421».summable_compHarmonicSum_div_pow`,
  `Papers.«arxiv-2101.03421».tsum_compHarmonicSum_div_factorial_eq_multipleZeta`: summability and
  Nielsen MZV
  identification
  $\frac{1}{a!} \sum_{n=0}^\infty \frac{S_{n+a}^{(a)}}{(n + a)^b} = \zeta(b + 1, \{1\}^{a-1})$.
- `Papers.«arxiv-2101.03421».symmetry_series_representation`,
  `Papers.«arxiv-2101.03421».zeta_succ_eq_compHarmonicSum`,
  `Papers.«arxiv-2101.03421».tsum_compHarmonicSum_two_div_two_eq_multipleZeta_two_one`: series
  symmetry
  identity, Riemann zeta corollary $\zeta(a + 1) = \frac{1}{a!} \sum_{n=a}^\infty S_n^{(a)} / n$,
  and Euler's $a = 2, b = 1$ specialization.

## Source correspondence

Corresponds to `Integral_Representation_zeta.tex`
(Section 4, `arXiv:2101.03421`, lines 501–572):
- Example 9 (lines 502–527): `Papers.«arxiv-2101.03421».compHarmonicSum_two_left`,
  `Papers.«arxiv-2101.03421».hasSum_compHarmonicSum_two_mul_pow`,
  `Papers.«arxiv-2101.03421».tsum_compHarmonicSum_two_div_two_eq_multipleZeta_two_one`.
- Theorem 10 (`Symmetry of Series Representation`, lines 532–568):
  `Papers.«arxiv-2101.03421».compHarmonicSum`, `Papers.«arxiv-2101.03421».compHarmonicSum_one_left`,
  `Papers.«arxiv-2101.03421».summable_compHarmonicSum_div_pow`,
  `Papers.«arxiv-2101.03421».tsum_compHarmonicSum_div_factorial_eq_multipleZeta`,
  `Papers.«arxiv-2101.03421».symmetry_series_representation`.
- Corollary (lines 569–572): `Papers.«arxiv-2101.03421».zeta_succ_eq_compHarmonicSum`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_03421

open Finset

section CompositionHarmonicSums

/-- Composition-harmonic sum
$S_n^{(k)} = \sum_{m_1 + \cdots + m_k = n} \prod_{j=1}^k \frac{1}{m_j}$ over tuples of
positive integers $m_j = (m_j' : \mathbb{N}) + 1$ with $m_j' \in \mathrm{Fin}\,n$. -/
noncomputable def compHarmonicSum (k n : ℕ) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin k → Fin n ↦ ∑ j, ((m j : ℕ) + 1) = n),
    ∏ j : Fin k, ((m j : ℝ) + 1)⁻¹

/-- Explicit sum-of-products definition of `compHarmonicSum`. -/
theorem compHarmonicSum_def (k n : ℕ) :
    compHarmonicSum k n =
      ∑ m ∈ Finset.univ.filter (fun m : Fin k → Fin n ↦ ∑ j, ((m j : ℕ) + 1) = n),
        ∏ j : Fin k, ((m j : ℝ) + 1)⁻¹ :=
  rfl

/-- At $k = 0$, $S_0^{(0)} = 1$ and $S_n^{(0)} = 0$ for $n > 0$. -/
@[simp, grind =]
theorem compHarmonicSum_zero_left (n : ℕ) :
    compHarmonicSum 0 n = if n = 0 then 1 else 0 := by
  rw [compHarmonicSum_def]
  split_ifs with hn
  · subst hn
    have hsub : Finset.univ.filter
        (fun m : Fin 0 → Fin 0 ↦ ∑ j : Fin 0, ((m j : ℕ) + 1) = 0) = Finset.univ := by
      ext m
      simp
    rw [hsub]
    simp
  · have hemp : Finset.univ.filter
        (fun m : Fin 0 → Fin n ↦ ∑ j : Fin 0, ((m j : ℕ) + 1) = n) = ∅ := by
      ext m
      simp [Ne.symm hn]
    rw [hemp, Finset.sum_empty]

/-- When $n < k$, there are no $k$-part positive compositions of $n$, so $S_n^{(k)} = 0$. -/
theorem compHarmonicSum_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    compHarmonicSum k n = 0 := by
  rw [compHarmonicSum_def]
  have hemp : Finset.univ.filter
      (fun m : Fin k → Fin n ↦ ∑ j : Fin k, ((m j : ℕ) + 1) = n) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro m _ hm
    have hge : k ≤ ∑ j : Fin k, ((m j : ℕ) + 1) := by
      calc
        k = ∑ _j : Fin k, 1 := by simp
        _ ≤ ∑ j : Fin k, ((m j : ℕ) + 1) :=
          Finset.sum_le_sum fun _ _ ↦ Nat.le_add_left 1 _
    omega
  rw [hemp, Finset.sum_empty]

/-- For $k \ge 1$, $S_0^{(k)} = 0$. -/
theorem compHarmonicSum_zero_right {k : ℕ} (hk : 1 ≤ k) : compHarmonicSum k 0 = 0 :=
  compHarmonicSum_eq_zero_of_lt hk

/-- For all $k, n \in \mathbb{N}$, $0 \le S_n^{(k)}$. -/
theorem compHarmonicSum_nonneg (k n : ℕ) : 0 ≤ compHarmonicSum k n := by
  rw [compHarmonicSum_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity

/-- For $n \ge 1$, $S_n^{(1)} = n^{-1}$. -/
theorem compHarmonicSum_one_left {n : ℕ} (hn : 1 ≤ n) :
    compHarmonicSum 1 n = (n : ℝ)⁻¹ := by
  rw [compHarmonicSum_def]
  let m₀ : Fin 1 → Fin n := fun _ ↦ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hfilt : Finset.univ.filter
      (fun m : Fin 1 → Fin n ↦ ∑ j, ((m j : ℕ) + 1) = n) = {m₀} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.sum_univ_one]
    constructor
    · intro hm
      ext j
      rw [Fin.eq_zero j]
      simp only [m₀]
      omega
    · rintro rfl
      simp only [m₀]
      omega
  rw [hfilt, Finset.sum_singleton, Fin.prod_univ_one]
  simp only [m₀]
  rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]

/-- For $n \ge 2$, $S_n^{(2)} = \frac{2}{n} \sum_{k=1}^{n-1} \frac{1}{k}$. -/
theorem compHarmonicSum_two_left {n : ℕ} (hn : 2 ≤ n) :
    compHarmonicSum 2 n = 2 / (n : ℝ) * ∑ k ∈ Finset.Ico 1 n, (k : ℝ)⁻¹ := by
  rw [compHarmonicSum_def]
  have hbij :
      (∑ k ∈ Finset.Ico 1 n, (k : ℝ)⁻¹ * ((n - k : ℕ) : ℝ)⁻¹) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin 2 → Fin n ↦ ∑ j, ((m j : ℕ) + 1) = n),
          ∏ j : Fin 2, ((m j : ℝ) + 1)⁻¹ := by
    refine Finset.sum_bij'
      (fun k hk ↦ fun j : Fin 2 ↦
        if j.val = 0 then ⟨k - 1, by have h := Finset.mem_Ico.mp hk; omega⟩
        else ⟨n - k - 1, by have h := Finset.mem_Ico.mp hk; omega⟩)
      (fun m _ ↦ (m 0 : ℕ) + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have h := Finset.mem_Ico.mp hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two, Fin.isValue,
        Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two] at hm
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro k hk
      have h := Finset.mem_Ico.mp hk
      simp only [Fin.isValue, Fin.val_zero, ↓reduceIte]
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_two] at hm
      ext j
      fin_cases j <;> simp
      omega
    · intro k hk
      have h := Finset.mem_Ico.mp hk
      rw [Fin.prod_univ_two]
      simp only [Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, Nat.one_ne_zero]
      rw [Nat.cast_sub h.1, Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_one, sub_add_cancel,
        sub_add_cancel]
  rw [← hbij]
  have hterm : ∀ k ∈ Finset.Ico 1 n,
      (k : ℝ)⁻¹ * ((n - k : ℕ) : ℝ)⁻¹ =
        (n : ℝ)⁻¹ * ((k : ℝ)⁻¹ + ((n - k : ℕ) : ℝ)⁻¹) := fun k hk ↦ by
    have h := Finset.mem_Ico.mp hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnk0 : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub h.2.le] at hnk0 ⊢
    field_simp [hk0, hnk0, hn0]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have href :
      ∑ k ∈ Finset.Ico 1 n, ((n - k : ℕ) : ℝ)⁻¹ = ∑ k ∈ Finset.Ico 1 n, (k : ℝ)⁻¹ := by
    refine Finset.sum_bij' (fun k _ ↦ n - k) (fun k _ ↦ n - k)
      (fun k hk ↦ by have h := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun k hk ↦ by have h := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun k hk ↦ by have h := Finset.mem_Ico.mp hk; omega)
      (fun k hk ↦ by have h := Finset.mem_Ico.mp hk; omega)
      (fun _ _ ↦ rfl)
  rw [href]
  ring

/-- Convolution recurrence for `Papers.«arxiv-2101.03421».compHarmonicSum` in the composition
length:
$S_n^{(k + 1)} = \sum_{b=0}^{n-1} \frac{1}{b + 1} S_{n - (b + 1)}^{(k)}$. -/
theorem compHarmonicSum_succ_left (k n : ℕ) :
    compHarmonicSum (k + 1) n =
      ∑ b : Fin n, ((b : ℝ) + 1)⁻¹ * compHarmonicSum k (n - ((b : ℕ) + 1)) := by
  rw [compHarmonicSum_def]
  have hbij :
      (∑ m ∈ Finset.univ.filter (fun m : Fin (k + 1) → Fin n ↦ ∑ j, ((m j : ℕ) + 1) = n),
        ∏ j : Fin (k + 1), ((m j : ℝ) + 1)⁻¹) =
      ∑ p ∈ (Finset.univ : Finset (Fin n)).sigma (fun b ↦ Finset.univ.filter
          (fun m' : Fin k → Fin (n - ((b : ℕ) + 1)) ↦
            ∑ j, ((m' j : ℕ) + 1) = n - ((b : ℕ) + 1))),
        ((p.1 : ℝ) + 1)⁻¹ * ∏ j : Fin k, ((p.2 j : ℝ) + 1)⁻¹ := by
    refine Finset.sum_bij'
      (fun m hm ↦ ⟨m 0, fun j ↦ ⟨(m j.succ : ℕ), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_succ] at hm
        have hle : (m j.succ : ℕ) + 1 ≤ ∑ i : Fin k, ((m i.succ : ℕ) + 1) :=
          Finset.single_le_sum (f := fun i : Fin k ↦ (m i.succ : ℕ) + 1)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega⟩⟩)
      (fun p _ ↦ Fin.cons p.1 (fun j ↦ Fin.castLE (Nat.sub_le n _) (p.2 j)))
      ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_succ] at hm
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, Fin.val_castLE]
      have hb : (p.1 : ℕ) + 1 ≤ n := p.1.isLt
      omega
    · intro m _
      ext j
      refine Fin.cases rfl (fun _ ↦ rfl) j
    · intro p _
      rcases p with ⟨b, m'⟩
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext j
      rfl
    · intro m _
      rw [Fin.prod_univ_succ]
  have hsigma :
      (∑ p ∈ (Finset.univ : Finset (Fin n)).sigma (fun b ↦ Finset.univ.filter
          (fun m' : Fin k → Fin (n - ((b : ℕ) + 1)) ↦
            ∑ j, ((m' j : ℕ) + 1) = n - ((b : ℕ) + 1))),
        ((p.1 : ℝ) + 1)⁻¹ * ∏ j : Fin k, ((p.2 j : ℝ) + 1)⁻¹) =
      ∑ b : Fin n, ∑ m' ∈ Finset.univ.filter
          (fun m' : Fin k → Fin (n - ((b : ℕ) + 1)) ↦
            ∑ j, ((m' j : ℕ) + 1) = n - ((b : ℕ) + 1)),
        ((b : ℝ) + 1)⁻¹ * ∏ j : Fin k, ((m' j : ℝ) + 1)⁻¹ := by
    rw [← Finset.sum_sigma (Finset.univ : Finset (Fin n))
      (fun b ↦ Finset.univ.filter
        (fun m' : Fin k → Fin (n - ((b : ℕ) + 1)) ↦
          ∑ j, ((m' j : ℕ) + 1) = n - ((b : ℕ) + 1)))
      (fun p ↦ ((p.1 : ℝ) + 1)⁻¹ * ∏ j : Fin k, ((p.2 j : ℝ) + 1)⁻¹)]
  rw [hbij, hsigma]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.mul_sum, compHarmonicSum_def]

end CompositionHarmonicSums

section PowerSeriesBridge

/-- Formal power series $-\log(1 - X) = \sum_{m=1}^{\infty} \frac{X^m}{m}$ over $\mathbb{R}$. -/
noncomputable def logOneSubSeries : PowerSeries ℝ :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else (m : ℝ)⁻¹

/-- Explicit `PowerSeries.mk` definition of `logOneSubSeries`. -/
theorem logOneSubSeries_def :
    logOneSubSeries = PowerSeries.mk fun m ↦ if m = 0 then 0 else (m : ℝ)⁻¹ :=
  rfl

/-- The $m$-th coefficient of `Papers.«arxiv-2101.03421».logOneSubSeries` is $0$ at $m = 0$ and
$m^{-1}$ for
$m \ge 1$. -/
@[simp, grind =]
theorem coeff_logOneSubSeries (m : ℕ) :
    PowerSeries.coeff m logOneSubSeries = if m = 0 then 0 else (m : ℝ)⁻¹ :=
  PowerSeries.coeff_mk m _

/-- The constant coefficient of `logOneSubSeries` is $0$. -/
@[simp, grind =]
theorem constantCoeff_logOneSubSeries :
    PowerSeries.constantCoeff logOneSubSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_logOneSubSeries]
  simp

/-- The formal derivative of `Papers.«arxiv-2101.03421».logOneSubSeries` is the geometric series
$\sum_{n=0}^{\infty} X^n$. -/
theorem derivative_logOneSubSeries :
    PowerSeries.derivative logOneSubSeries = PowerSeries.mk (1 : ℕ → ℝ) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_logOneSubSeries, ite_eq_right (Nat.succ_ne_zero n),
    PowerSeries.coeff_mk, Pi.one_apply]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  exact inv_mul_cancel₀ hn1

/-- Differential equation $(1 - X) \frac{d}{dX} \mathrm{logOneSubSeries} = 1$ in
`PowerSeries ℝ`. -/
theorem one_sub_X_mul_derivative_logOneSubSeries :
    (1 - PowerSeries.X) * PowerSeries.derivative logOneSubSeries = 1 := by
  rw [derivative_logOneSubSeries, mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one]

/-- Generating power series identity: for all $k, n \in \mathbb{N}$, the $n$-th coefficient of
`logOneSubSeries ^ k` is `compHarmonicSum k n`. -/
theorem coeff_logOneSubSeries_pow (k n : ℕ) :
    PowerSeries.coeff n (logOneSubSeries ^ k) = compHarmonicSum k n := by
  induction k generalizing n with
  | zero => rw [pow_zero, PowerSeries.coeff_one, compHarmonicSum_zero_left]
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hrewrite :
        (∑ m ∈ Finset.range (n + 1),
          PowerSeries.coeff m logOneSubSeries * PowerSeries.coeff (n - m) (logOneSubSeries ^ k)) =
        ∑ m ∈ Finset.range (n + 1),
          (if m = 0 then 0 else (m : ℝ)⁻¹) * compHarmonicSum k (n - m) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [coeff_logOneSubSeries, ih (n - m)]
    rw [hrewrite, Finset.sum_range_succ', ite_eq_left rfl, zero_mul, add_zero,
      ← Fin.sum_univ_eq_sum_range, compHarmonicSum_succ_left]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [ite_eq_right (Nat.succ_ne_zero b)]
    push_cast
    rfl

private lemma succ_mul_coeff_logOneSubSeries_pow (k n : ℕ) :
    (n + 1 : ℝ) * PowerSeries.coeff (n + 1) (logOneSubSeries ^ (k + 1)) =
      ((k + 1 : ℕ) : ℝ) *
        ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j (logOneSubSeries ^ k) := by
  have hderiv : PowerSeries.derivative (logOneSubSeries ^ (k + 1)) =
      PowerSeries.C ((k + 1 : ℕ) : ℝ) * (logOneSubSeries ^ k * PowerSeries.mk (1 : ℕ → ℝ)) := by
    rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, derivative_logOneSubSeries,
      map_natCast, mul_assoc]
  have hcoeff := congrArg (PowerSeries.coeff n) hderiv
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hsum :
      (∑ p ∈ Finset.range (n + 1),
        PowerSeries.coeff p (logOneSubSeries ^ k) * PowerSeries.coeff (n - p) (PowerSeries.mk 1)) =
      ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff j (logOneSubSeries ^ k) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [PowerSeries.coeff_mk, Pi.one_apply, mul_one]
  rw [hsum] at hcoeff
  simpa only [mul_comm _ (n + 1 : ℝ), Nat.cast_add, Nat.cast_one] using hcoeff

private lemma compHarmonicSum_succ_div_factorial (k n : ℕ) :
    compHarmonicSum (k + 1) (n + 1) / ((k + 1).factorial : ℝ) =
      MultipleZeta.multipleHarmonicUnit n k / (n + 1 : ℝ) := by
  induction k generalizing n with
  | zero =>
    rw [compHarmonicSum_one_left (Nat.succ_pos n), Nat.factorial_one, Nat.cast_one, div_one,
      MultipleZeta.multipleHarmonicUnit_zero_right, one_div, Nat.cast_succ]
  | succ k ih =>
    have hrec := succ_mul_coeff_logOneSubSeries_pow (k + 1) n
    simp_rw [coeff_logOneSubSeries_pow] at hrec
    rw [Finset.sum_range_succ', compHarmonicSum_zero_right (Nat.succ_pos k), add_zero] at hrec
    have hfac1 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hfac2 : ((k + 2).factorial : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [MultipleZeta.multipleHarmonicUnit_succ_eq_sum_range]
    have hsum : (∑ j ∈ Finset.range n, MultipleZeta.multipleHarmonicUnit j k / (j + 1 : ℝ)) =
        ∑ j ∈ Finset.range n, compHarmonicSum (k + 1) (j + 1) / ((k + 1).factorial : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ (ih j).symm
    rw [hsum, ← Finset.sum_div, hfac2]
    have hrec_cast :
        (n + 1 : ℝ) * compHarmonicSum (k + 2) (n + 1) =
          ((k + 2 : ℕ) : ℝ) * ∑ j ∈ Finset.range n, compHarmonicSum (k + 1) (j + 1) := by
      exact_mod_cast hrec
    field_simp [hfac1, hk2, hn1]
    linarith

/-- Exact bridge relating `Papers.«arxiv-2101.03421».compHarmonicSum` to
`MultipleZeta.multipleHarmonicUnit`: for all $k \ge 1$ and $n \ge 1$,
$S_n^{(k)} / k! = H_{n-1}^{[k-1]} / n$. -/
theorem compHarmonicSum_div_factorial_eq_multipleHarmonicUnit {k n : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    compHarmonicSum k n / (k.factorial : ℝ) =
      MultipleZeta.multipleHarmonicUnit (n - 1) (k - 1) / (n : ℝ) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
    compHarmonicSum_succ_div_factorial k' n'

/-- Real convergent power series: for $b \ge 1$ and $|t| < 1$,
$\sum_{n=0}^{\infty} S_{n + b}^{(b)} t^{n + b} = (-\log(1 - t))^b$. -/
theorem hasSum_compHarmonicSum_mul_pow {b : ℕ} (hb : 1 ≤ b) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ compHarmonicSum b (n + b) * t ^ (n + b))
      ((-Real.log (1 - t)) ^ b) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have hz : ‖(t : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hpoly := MultipleZeta.multiplePolylog_replicate_one (r + 1) hz
  rw [List.replicate_succ,
    MultipleZeta.multiplePolylog_cons_replicate_one (Or.inr ⟨le_rfl, hz⟩) r] at hpoly
  have hsumC : Summable (fun m : ℕ ↦
      (MultipleZeta.multipleHarmonicUnit m r : ℂ) * (t : ℂ) ^ (m + 1) / ((m + 1 : ℂ) ^ 1)) :=
    MultipleZeta.summable_multipleHarmonicUnit_mul_pow_div_pow (Or.inr ⟨le_rfl, hz⟩) r
  have hlog : Complex.log (1 - (t : ℂ)) = (Real.log (1 - t) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_log (by linarith [abs_lt.mp ht])]
  rw [hlog] at hpoly
  have hhasC : HasSum (fun m : ℕ ↦
      ((MultipleZeta.multipleHarmonicUnit m r / (m + 1 : ℝ) * t ^ (m + 1) : ℝ) : ℂ))
      (((-Real.log (1 - t)) ^ (r + 1) / ((r + 1).factorial : ℝ) : ℝ) : ℂ) := by
    convert hsumC.hasSum using 1
    · ext m
      push_cast
      rw [pow_one]
      ring
    · push_cast
      rw [← hpoly]
  have hhasR : HasSum (fun m : ℕ ↦
      compHarmonicSum (r + 1) (m + 1) / ((r + 1).factorial : ℝ) * t ^ (m + 1))
      ((-Real.log (1 - t)) ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
    have hre := Complex.reCLM.hasSum hhasC
    simpa only [Complex.reCLM_apply, Complex.ofReal_re,
      compHarmonicSum_succ_div_factorial r] using hre
  have hfac : ((r + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmul : HasSum (fun m : ℕ ↦ compHarmonicSum (r + 1) (m + 1) * t ^ (m + 1))
      ((-Real.log (1 - t)) ^ (r + 1)) := by
    convert hhasR.mul_left ((r + 1).factorial : ℝ) using 1
    · ext m
      field_simp [hfac]
    · field_simp [hfac]
  have hshift := (hasSum_nat_add_iff' r).mpr hmul
  have hzero : (∑ i ∈ Finset.range r, compHarmonicSum (r + 1) (i + 1) * t ^ (i + 1)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [compHarmonicSum_eq_zero_of_lt (by have := Finset.mem_range.mp hi; omega), zero_mul]
  rw [hzero, sub_zero] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  rw [show n + r + 1 = n + (r + 1) by omega]

/-- For $|t| < 1$ and $t \ne 0$,
$\sum_{n=0}^{\infty} S_{n + 2}^{(2)} t^{n + 1} = \frac{\log^2(1 - t)}{t}$. -/
theorem hasSum_compHarmonicSum_two_mul_pow {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) :
    HasSum (fun n : ℕ ↦ compHarmonicSum 2 (n + 2) * t ^ (n + 1))
      ((-Real.log (1 - t)) ^ 2 / t) := by
  have h := (hasSum_compHarmonicSum_mul_pow (b := 2) (by omega) ht).div_const t
  refine h.congr_fun fun n ↦ ?_
  rw [pow_succ t (n + 1), ← mul_assoc, mul_div_cancel_right₀ _ ht0]

end PowerSeriesBridge

section SeriesSymmetry

private lemma summable_compHarmonicSum_div_pow_from_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Summable (fun m : ℕ ↦ compHarmonicSum a (m + 1) / ((m + 1 : ℕ) : ℝ) ^ b) := by
  have hbase := MultipleZeta.summable_multipleHarmonicUnit_div_pow (k := b + 1) (by omega) (a - 1)
  have hmul := hbase.mul_left (a.factorial : ℝ)
  refine hmul.congr fun m ↦ ?_
  have hbridge := compHarmonicSum_div_factorial_eq_multipleHarmonicUnit ha (by omega : 1 ≤ m + 1)
  rw [Nat.add_sub_cancel] at hbridge
  have hfac : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  push_cast at hbridge ⊢
  rw [pow_succ', ← div_div, ← hbridge]
  field_simp [hfac]

/-- For positive integers $a, b \ge 1$, the series
$\sum_{n=0}^{\infty} \frac{S_{n + a}^{(a)}}{(n + a)^b}$ is summable. -/
theorem summable_compHarmonicSum_div_pow {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Summable (fun n : ℕ ↦ compHarmonicSum a (n + a) / ((n + a : ℕ) : ℝ) ^ b) := by
  have h := (summable_compHarmonicSum_div_pow_from_one ha hb).comp_injective
    (add_left_injective (a - 1))
  refine h.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [show n + (a - 1) + 1 = n + a by omega]

/-- For positive integers $a, b \ge 1$,
$\frac{1}{a!} \sum_{n=0}^{\infty} \frac{S_{n + a}^{(a)}}{(n + a)^b} =
  \zeta(b + 1, \{1\}^{a - 1})$. -/
theorem tsum_compHarmonicSum_div_factorial_eq_multipleZeta {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a.factorial : ℝ)⁻¹ *
        ∑' n : ℕ, compHarmonicSum a (n + a) / ((n + a : ℕ) : ℝ) ^ b =
      MultipleZeta.multipleZeta ((b + 1) :: List.replicate (a - 1) 1) := by
  let f : ℕ → ℝ := fun m ↦ compHarmonicSum a (m + 1) / ((m + 1 : ℕ) : ℝ) ^ b
  have hf_sum : Summable f := summable_compHarmonicSum_div_pow_from_one ha hb
  have hsplit := hf_sum.sum_add_tsum_nat_add (a - 1)
  have hzero : (∑ i ∈ Finset.range (a - 1), f i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      dsimp only [f]
      rw [compHarmonicSum_eq_zero_of_lt (by have := Finset.mem_range.mp hi; omega), zero_div]
  rw [hzero, zero_add] at hsplit
  have hshift :
      (∑' n : ℕ, compHarmonicSum a (n + a) / ((n + a : ℕ) : ℝ) ^ b) = ∑' m : ℕ, f m := by
    rw [← hsplit]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]
    rw [show n + (a - 1) + 1 = n + a by omega]
  rw [hshift, ← tsum_mul_left]
  have heq_mhu :
      (∑' m : ℕ, (a.factorial : ℝ)⁻¹ * f m) =
        ∑' m : ℕ, MultipleZeta.multipleHarmonicUnit m (a - 1) / ((m + 1 : ℝ) ^ (b + 1)) := by
    refine tsum_congr fun m ↦ ?_
    dsimp only [f]
    have hbridge := compHarmonicSum_div_factorial_eq_multipleHarmonicUnit ha (by omega : 1 ≤ m + 1)
    rw [Nat.add_sub_cancel] at hbridge
    push_cast at hbridge ⊢
    rw [inv_mul_eq_div, div_div, mul_comm _ (a.factorial : ℝ), ← div_div, hbridge, pow_succ',
      ← div_div]
  rw [heq_mhu]
  apply Complex.ofReal_injective
  rw [← MultipleZeta.multiplePolylog_one,
    MultipleZeta.multiplePolylog_cons_replicate_one (Or.inl ⟨by omega, by simp⟩) (a - 1),
    Complex.ofReal_tsum]
  refine tsum_congr fun m ↦ ?_
  simp

/-- Symmetry of series representation: for all positive integers $a, b \ge 1$,
$\frac{1}{a!} \sum_{n=0}^{\infty} \frac{S_{n + a}^{(a)}}{(n + a)^b} =
  \frac{1}{b!} \sum_{n=0}^{\infty} \frac{S_{n + b}^{(b)}}{(n + b)^a}$. -/
theorem symmetry_series_representation {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a.factorial : ℝ)⁻¹ *
        ∑' n : ℕ, compHarmonicSum a (n + a) / ((n + a : ℕ) : ℝ) ^ b =
      (b.factorial : ℝ)⁻¹ *
        ∑' n : ℕ, compHarmonicSum b (n + b) / ((n + b : ℕ) : ℝ) ^ a := by
  rw [tsum_compHarmonicSum_div_factorial_eq_multipleZeta ha hb,
    tsum_compHarmonicSum_div_factorial_eq_multipleZeta hb ha,
    show b + 1 = (b - 1) + 2 by omega, show a + 1 = (a - 1) + 2 by omega]
  exact MultipleZeta.multipleZeta_cons_replicate_one_duality (b - 1) (a - 1)

/-- For every integer $a \ge 1$,
$\mathrm{Re}\,\zeta(a + 1) = \frac{1}{a!} \sum_{n=0}^{\infty} \frac{S_{n + a}^{(a)}}{n + a}$. -/
theorem zeta_succ_eq_compHarmonicSum {a : ℕ} (ha : 1 ≤ a) :
    (riemannZeta ((a + 1 : ℕ) : ℂ)).re =
      (a.factorial : ℝ)⁻¹ * ∑' n : ℕ, compHarmonicSum a (n + a) / ((n + a : ℕ) : ℝ) := by
  have hpow :
      (a.factorial : ℝ)⁻¹ * ∑' n : ℕ, compHarmonicSum a (n + a) / ((n + a : ℕ) : ℝ) =
        (a.factorial : ℝ)⁻¹ * ∑' n : ℕ, compHarmonicSum a (n + a) / ((n + a : ℕ) : ℝ) ^ 1 := by
    simp_rw [pow_one]
  rw [hpow, symmetry_series_representation ha le_rfl,
    tsum_compHarmonicSum_div_factorial_eq_multipleZeta le_rfl ha]
  simp only [Nat.sub_self, List.replicate_zero]
  rw [← Complex.ofReal_re (MultipleZeta.multipleZeta [a + 1]),
    MultipleZeta.multipleZeta_singleton_eq_riemannZeta (by omega)]

/-- Euler's depth-$2$ specialization:
$\frac{1}{2} \sum_{n=0}^{\infty} \frac{S_{n + 2}^{(2)}}{n + 2} = \zeta(2, 1) =
  \mathrm{Re}\,\zeta(3)$. -/
theorem tsum_compHarmonicSum_two_div_two_eq_multipleZeta_two_one :
    (2 : ℝ)⁻¹ * ∑' n : ℕ, compHarmonicSum 2 (n + 2) / ((n + 2 : ℕ) : ℝ) =
        MultipleZeta.multipleZeta [2, 1] ∧
      MultipleZeta.multipleZeta [2, 1] = (riemannZeta (3 : ℂ)).re := by
  have h1 :
      (2 : ℝ)⁻¹ * ∑' n : ℕ, compHarmonicSum 2 (n + 2) / ((n + 2 : ℕ) : ℝ) =
        MultipleZeta.multipleZeta [2, 1] := by
    have h := tsum_compHarmonicSum_div_factorial_eq_multipleZeta (a := 2) (b := 1) (by omega) le_rfl
    simpa only [Nat.factorial_two, Nat.cast_ofNat, pow_one, Nat.reduceAdd, Nat.reduceSub,
      List.replicate_one] using h
  refine ⟨h1, ?_⟩
  rw [MultipleZeta.multipleZeta_two_one_eq_three,
    ← Complex.ofReal_re (MultipleZeta.multipleZeta [3]),
    MultipleZeta.multipleZeta_singleton_eq_riemannZeta (by omega)]
  norm_num

end SeriesSymmetry

end Papers.arxiv_2101_03421

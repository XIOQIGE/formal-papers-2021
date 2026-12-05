module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marc Deshouillers, Mehdi Hassani,
   Mohammad Nasiri-Zare, "On a question of Luca and Schinzel over Segal-Piatetski-Shapiro
   sequences", arXiv:2104.11701, https://arxiv.org/abs/2104.11701, DOI:
   https://doi.org/10.1007/s11139-022-00684-z. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.EulerProduct.MertensProduct

/-!
# Taylor Expansion of Real Powers, Large-Prime Totient Bounds, and Fractional-Part Preliminaries

This module formalizes the analytic and arithmetic preliminaries from Sections 2.1, 2.4, and 2.5
of Deshouillers, Hassani, and Nasiri-Zare (`main.tex`), together
with Euler totient ratio and modulo-$1$ density equivalences used in Sections 1 and 4:
* generalized binomial coefficients `Papers.arxiv_2104_11701.gammaCoeff` $\gamma_c(\ell)$
  and the truncated Taylor remainder `Papers.arxiv_2104_11701.taylorRem` $r_c(m, h)$ for
  $(m + h)^c$ with sharp two-sided remainder inequalities (Equation (2));
* asymptotic lower bounds on $\prod_{p \mid n,\, p \ge (\log n)^\alpha} (1 - 1 / p)$ via Mertens'
  product theorem (Lemma 4);
* integral-part and fractional-part inequalities and congruence relations (Equations (9)–(11) and
  Lemma 5);
* the prime-factor product formula for $\varphi(n) / n$ and modulo-$1$ density criteria on
  `UnitAddCircle`.

## Main declarations

- `Papers.arxiv_2104_11701.gammaCoeff`, `Papers.arxiv_2104_11701.gammaCoeff_def`,
  `Papers.arxiv_2104_11701.gammaCoeff_zero`, `Papers.arxiv_2104_11701.gammaCoeff_succ`,
  `Papers.arxiv_2104_11701.gammaCoeff_one`,
  `Papers.arxiv_2104_11701.one_le_gammaCoeff_of_le_floor`,
  `Papers.arxiv_2104_11701.gammaCoeff_pos_of_le_floor`,
  `Papers.arxiv_2104_11701.gammaCoeff_floor_succ_nonneg`,
  `Papers.arxiv_2104_11701.gammaCoeff_floor_succ_le_one`
- `Papers.arxiv_2104_11701.taylorRem`, `Papers.arxiv_2104_11701.taylorRem_def`,
  `Papers.arxiv_2104_11701.taylorRem_zero_right`,
  `Papers.arxiv_2104_11701.add_rpow_eq_sum_gammaCoeff_add_taylorRem`,
  `Papers.arxiv_2104_11701.taylorRem_bounds`,
  `Papers.arxiv_2104_11701.taylorRem_nonneg`,
  `Papers.arxiv_2104_11701.taylorRem_le_gammaCoeff_mul`,
  `Papers.arxiv_2104_11701.taylorRem_le`
- `Papers.arxiv_2104_11701.exists_prod_primeFactors_ge_log_rpow_ge`
- `Papers.arxiv_2104_11701.natCast_mul_floor_le_floor_mul`,
  `Papers.arxiv_2104_11701.fract_natCast_mul_le`,
  `Papers.arxiv_2104_11701.floor_sum_eq_sum_floor_of_sum_fract_lt_one`,
  `Papers.arxiv_2104_11701.floor_sum_fin_eq_sum_floor_of_sum_fract_lt_one`,
  `Papers.arxiv_2104_11701.floor_natCast_mul_eq_of_mul_fract_lt_one`,
  `Papers.arxiv_2104_11701.floor_modEq_and_fract_lt_of_fract_div_mem_Ico`
- `Papers.arxiv_2104_11701.totient_div_self_eq_prod_primeFactors`,
  `Papers.arxiv_2104_11701.dense_addCircle_image_Ici_iff_forall_Ico`,
  `Papers.arxiv_2104_11701.subset_closure_fract_image_Ici_iff_dense_addCircle`,
  `Papers.arxiv_2104_11701.dense_addCircle_partialSum_of_forall_pos_exists_block`

## Source correspondence

`main.tex`:
- Subsection 2.1, Equation (2): `Papers.arxiv_2104_11701.gammaCoeff`,
  `Papers.arxiv_2104_11701.taylorRem`,
  `Papers.arxiv_2104_11701.add_rpow_eq_sum_gammaCoeff_add_taylorRem`,
  `Papers.arxiv_2104_11701.taylorRem_bounds`,
  `Papers.arxiv_2104_11701.taylorRem_nonneg`,
  `Papers.arxiv_2104_11701.taylorRem_le_gammaCoeff_mul`,
  `Papers.arxiv_2104_11701.taylorRem_le`.
- Subsection 2.4, Lemma 4:
  `Papers.arxiv_2104_11701.exists_prod_primeFactors_ge_log_rpow_ge`.
- Subsection 2.5, Equation (9):
  `Papers.arxiv_2104_11701.natCast_mul_floor_le_floor_mul`,
  `Papers.arxiv_2104_11701.fract_natCast_mul_le`.
- Subsection 2.5, Equation (10):
  `Papers.arxiv_2104_11701.floor_sum_eq_sum_floor_of_sum_fract_lt_one`,
  `Papers.arxiv_2104_11701.floor_sum_fin_eq_sum_floor_of_sum_fract_lt_one`.
- Subsection 2.5, Equation (11):
  `Papers.arxiv_2104_11701.floor_natCast_mul_eq_of_mul_fract_lt_one`.
- Subsection 2.5, Lemma 5:
  `Papers.arxiv_2104_11701.floor_modEq_and_fract_lt_of_fract_div_mem_Ico`.
- Sections 1 and 4, totient ratio and modulo-$1$ density preliminaries:
  `Papers.arxiv_2104_11701.totient_div_self_eq_prod_primeFactors`,
  `Papers.arxiv_2104_11701.dense_addCircle_image_Ici_iff_forall_Ico`,
  `Papers.arxiv_2104_11701.subset_closure_fract_image_Ici_iff_dense_addCircle`,
  `Papers.arxiv_2104_11701.dense_addCircle_partialSum_of_forall_pos_exists_block`.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2104_11701

/-! ### Subsection 2.1: Generalized Binomial Coefficients and Taylor Expansion -/

section TaylorExpansion

/-- For $c \in \mathbb{R}$ and $\ell \in \mathbb{N}$, the generalized binomial coefficient
$\gamma_c(\ell) = \frac{1}{\ell!} \prod_{j=0}^{\ell - 1} (c - j)$, with $\gamma_c(0) = 1$. -/
noncomputable def gammaCoeff (c : ℝ) (ℓ : ℕ) : ℝ :=
  (∏ j ∈ Finset.range ℓ, (c - (j : ℝ))) / (ℓ.factorial : ℝ)

/-- Defining equation for `Papers.arxiv_2104_11701.gammaCoeff`. -/
lemma gammaCoeff_def (c : ℝ) (ℓ : ℕ) :
    gammaCoeff c ℓ = (∏ j ∈ Finset.range ℓ, (c - (j : ℝ))) / (ℓ.factorial : ℝ) := rfl

@[simp, grind =]
lemma gammaCoeff_zero (c : ℝ) : gammaCoeff c 0 = 1 := by
  simp [gammaCoeff_def]

@[simp]
lemma gammaCoeff_succ (c : ℝ) (ℓ : ℕ) :
    gammaCoeff c (ℓ + 1) = gammaCoeff c ℓ * (c - (ℓ : ℝ)) / ((ℓ : ℝ) + 1) := by
  rw [gammaCoeff_def, gammaCoeff_def, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hfac : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  have hsucc : (ℓ : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- First generalized binomial coefficient $\gamma_c(1) = c$. -/
lemma gammaCoeff_one (c : ℝ) : gammaCoeff c 1 = c := by
  simp

private lemma mul_gammaCoeff_succ (c : ℝ) (ℓ : ℕ) :
    ((ℓ : ℝ) + 1) * gammaCoeff c (ℓ + 1) = c * gammaCoeff (c - 1) ℓ := by
  rw [gammaCoeff_def, gammaCoeff_def, Finset.prod_range_succ', Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hprod : (∏ j ∈ Finset.range ℓ, (c - ((j + 1 : ℕ) : ℝ))) =
      ∏ j ∈ Finset.range ℓ, (c - 1 - (j : ℝ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [hprod]
  have hfac : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  have hsucc : (ℓ : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  simp only [Nat.cast_zero, sub_zero]
  ring

private lemma prod_range_sub_eq_factorial (m : ℕ) :
    (∏ j ∈ Finset.range m, ((m : ℝ) - (j : ℝ))) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ', Nat.factorial_succ]
    have hprod : (∏ j ∈ Finset.range m, (((m + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ))) =
        ∏ j ∈ Finset.range m, ((m : ℝ) - (j : ℝ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      ring
    rw [hprod, ih]
    push_cast
    ring

/-- For $c > 0$ and $0 \le \ell \le \lfloor c \rfloor$, the generalized binomial coefficient
satisfies $1 \le \gamma_c(\ell)$. -/
theorem one_le_gammaCoeff_of_le_floor {c : ℝ} {ℓ : ℕ} (hc : 0 < c) (hℓ : ℓ ≤ ⌊c⌋₊) :
    1 ≤ gammaCoeff c ℓ := by
  rw [gammaCoeff_def, one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos ℓ)),
    ← prod_range_sub_eq_factorial ℓ]
  have hℓc : (ℓ : ℝ) ≤ c := (Nat.cast_le.mpr hℓ).trans (Nat.floor_le hc.le)
  refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j _ ↦ ?_)
  · have hj' : (j : ℝ) < (ℓ : ℝ) := Nat.cast_lt.mpr (Finset.mem_range.mp hj)
    linarith
  · linarith

/-- For $c > 0$ and $0 \le \ell \le \lfloor c \rfloor$, the generalized binomial coefficient
$\gamma_c(\ell)$ is strictly positive. -/
theorem gammaCoeff_pos_of_le_floor {c : ℝ} {ℓ : ℕ} (hc : 0 < c) (hℓ : ℓ ≤ ⌊c⌋₊) :
    0 < gammaCoeff c ℓ :=
  zero_lt_one.trans_le (one_le_gammaCoeff_of_le_floor hc hℓ)

/-- For $c > 0$, the coefficient $\gamma_c(\lfloor c \rfloor + 1)$ is nonnegative. -/
theorem gammaCoeff_floor_succ_nonneg {c : ℝ} (hc : 0 < c) :
    0 ≤ gammaCoeff c (⌊c⌋₊ + 1) := by
  rw [gammaCoeff_def]
  refine div_nonneg (Finset.prod_nonneg fun j hj ↦ ?_) (Nat.cast_nonneg _)
  have hjle : j ≤ ⌊c⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjc : (j : ℝ) ≤ c := (Nat.cast_le.mpr hjle).trans (Nat.floor_le hc.le)
  linarith

/-- For $c > 0$, the coefficient $\gamma_c(\lfloor c \rfloor + 1)$ is at most $1$. -/
theorem gammaCoeff_floor_succ_le_one {c : ℝ} (hc : 0 < c) :
    gammaCoeff c (⌊c⌋₊ + 1) ≤ 1 := by
  set m := ⌊c⌋₊ + 1
  rw [gammaCoeff_def, div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos m)),
    ← prod_range_sub_eq_factorial m]
  have hcm : c < (m : ℝ) := by simpa [m] using Nat.lt_floor_add_one c
  refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j _ ↦ ?_)
  · have hjle : j ≤ ⌊c⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjc : (j : ℝ) ≤ c := (Nat.cast_le.mpr hjle).trans (Nat.floor_le hc.le)
    linarith
  · linarith

/-- Remainder
$r_c(m, h) = (m + h)^c - \sum_{\ell=0}^{\lfloor c \rfloor} \gamma_c(\ell) h^\ell m^{c - \ell}$
in the truncated Taylor expansion of $(m + h)^c$ around $m$. -/
noncomputable def taylorRem (c m h : ℝ) : ℝ :=
  (m + h) ^ c - ∑ ℓ ∈ Finset.range (⌊c⌋₊ + 1), gammaCoeff c ℓ * h ^ ℓ * m ^ (c - (ℓ : ℝ))

/-- Defining equation for `Papers.arxiv_2104_11701.taylorRem`. -/
lemma taylorRem_def (c m h : ℝ) :
    taylorRem c m h =
      (m + h) ^ c - ∑ ℓ ∈ Finset.range (⌊c⌋₊ + 1), gammaCoeff c ℓ * h ^ ℓ * m ^ (c - (ℓ : ℝ)) :=
  rfl

@[simp, grind =]
lemma taylorRem_zero_right (c m : ℝ) : taylorRem c m 0 = 0 := by
  rw [taylorRem_def, add_zero, Finset.sum_range_succ']
  have hsum : ∑ k ∈ Finset.range ⌊c⌋₊,
      gammaCoeff c (k + 1) * (0 : ℝ) ^ (k + 1) * m ^ (c - ((k + 1 : ℕ) : ℝ)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp
  rw [hsum, zero_add]
  simp

/-- Truncated Taylor expansion $(m + h)^c = \sum_{\ell=0}^{\lfloor c \rfloor} \gamma_c(\ell) h^\ell
m^{c - \ell} + r_c(m, h)$. -/
theorem add_rpow_eq_sum_gammaCoeff_add_taylorRem (c m h : ℝ) :
    (m + h) ^ c =
      (∑ ℓ ∈ Finset.range (⌊c⌋₊ + 1), gammaCoeff c ℓ * h ^ ℓ * m ^ (c - (ℓ : ℝ))) +
        taylorRem c m h := by
  rw [taylorRem_def]
  ring

private lemma nonneg_of_hasDerivAt_nonneg_Ici {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ f h := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hnonneg t (interior_subset ht))
  have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
  have hmem : h ∈ Set.Ici (0 : ℝ) := hh
  simpa [hf0] using hmono h0mem hmem hh

private lemma hasDerivAt_add_rpow_right {m c t : ℝ} (hmt : 0 < m + t) :
    HasDerivAt (fun x : ℝ ↦ (m + x) ^ c) (c * (m + t) ^ (c - 1)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ m + x) 1 t := by
    simpa using (hasDerivAt_id t).const_add m
  exact (h1.rpow_const (Or.inl hmt.ne')).congr_deriv (by ring)

private lemma hasDerivAt_taylorRem_of_one_lt {c m t : ℝ} (hc1 : 1 < c) (hm : 0 < m)
    (ht : 0 ≤ t) :
    HasDerivAt (taylorRem c m) (c * taylorRem (c - 1) m t) t := by
  set k₀ := ⌊c - 1⌋₊
  have hc_sub_nn : 0 ≤ c - 1 := by linarith
  have hfloor : ⌊c⌋₊ = k₀ + 1 := by
    have h := Nat.floor_add_one hc_sub_nn
    simpa [k₀] using h
  have hfun : taylorRem c m = fun x : ℝ ↦
      (m + x) ^ c - m ^ c -
        ∑ j ∈ Finset.range (k₀ + 1),
          (gammaCoeff c (j + 1) * m ^ (c - 1 - (j : ℝ))) * x ^ (j + 1) := by
    ext x
    rw [taylorRem_def, hfloor, Finset.sum_range_succ']
    have hsum : ∑ j ∈ Finset.range (k₀ + 1),
        gammaCoeff c (j + 1) * x ^ (j + 1) * m ^ (c - ((j + 1 : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range (k₀ + 1),
        (gammaCoeff c (j + 1) * m ^ (c - 1 - (j : ℝ))) * x ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : c - ((j + 1 : ℕ) : ℝ) = c - 1 - (j : ℝ) := by push_cast; ring
      rw [hexp]
      ring
    rw [hsum]
    simp only [gammaCoeff_zero, pow_zero, Nat.cast_zero, sub_zero, one_mul]
    ring
  rw [hfun]
  have hd_main : HasDerivAt (fun x : ℝ ↦ (m + x) ^ c - m ^ c) (c * (m + t) ^ (c - 1)) t := by
    simpa using (hasDerivAt_add_rpow_right (by linarith : 0 < m + t)).sub_const (m ^ c)
  have hd_sum : HasDerivAt
      (fun x : ℝ ↦ ∑ j ∈ Finset.range (k₀ + 1),
        (gammaCoeff c (j + 1) * m ^ (c - 1 - (j : ℝ))) * x ^ (j + 1))
      (∑ j ∈ Finset.range (k₀ + 1),
        c * (gammaCoeff (c - 1) j * t ^ j * m ^ (c - 1 - (j : ℝ)))) t := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hp := (hasDerivAt_pow (j + 1) t).const_mul
      (gammaCoeff c (j + 1) * m ^ (c - 1 - (j : ℝ)))
    refine hp.congr_deriv ?_
    have hrec := mul_gammaCoeff_succ c j
    push_cast
    calc (gammaCoeff c (j + 1) * m ^ (c - 1 - (j : ℝ))) * (((j : ℝ) + 1) * t ^ j)
        = (((j : ℝ) + 1) * gammaCoeff c (j + 1)) * t ^ j * m ^ (c - 1 - (j : ℝ)) := by ring
      _ = (c * gammaCoeff (c - 1) j) * t ^ j * m ^ (c - 1 - (j : ℝ)) := by rw [hrec]
      _ = c * (gammaCoeff (c - 1) j * t ^ j * m ^ (c - 1 - (j : ℝ))) := by ring
  refine (hd_main.sub hd_sum).congr_deriv ?_
  rw [← Finset.mul_sum, taylorRem_def]
  ring

private lemma taylorRem_nonneg_and_le_aux :
    ∀ (k : ℕ) {c m : ℝ}, 0 < c → ⌊c⌋₊ = k → 0 < m →
      ∀ {h : ℝ}, 0 ≤ h →
        0 ≤ taylorRem c m h ∧
          taylorRem c m h ≤ gammaCoeff c (k + 1) * h ^ (k + 1) * m ^ (Int.fract c - 1)
  | 0, c, m, hc, hk, hm, h, hh => by
    have hc1 : c < 1 := Nat.floor_eq_zero.mp hk
    have hfract : Int.fract c = c := Int.fract_eq_self.mpr ⟨hc.le, hc1⟩
    have hfun : taylorRem c m = fun x : ℝ ↦ (m + x) ^ c - m ^ c := by
      ext x
      simp [taylorRem_def, hk]
    have hderiv : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (taylorRem c m) (c * (m + t) ^ (c - 1)) t := by
      intro t ht
      rw [hfun]
      simpa using (hasDerivAt_add_rpow_right (by linarith : 0 < m + t)).sub_const (m ^ c)
    constructor
    · refine nonneg_of_hasDerivAt_nonneg_Ici (taylorRem_zero_right c m) hderiv (fun t ht ↦ ?_) hh
      exact mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
    · rw [gammaCoeff_one, pow_one, hfract]
      suffices hdiff : 0 ≤ c * h * m ^ (c - 1) - taylorRem c m h by linarith
      refine nonneg_of_hasDerivAt_nonneg_Ici
        (f := fun x ↦ c * x * m ^ (c - 1) - taylorRem c m x)
        (f' := fun t ↦ c * m ^ (c - 1) - c * (m + t) ^ (c - 1))
        (by simp) (fun t ht ↦ ?_) (fun t ht ↦ ?_) hh
      · have hd1 : HasDerivAt (fun x : ℝ ↦ c * x * m ^ (c - 1)) (c * m ^ (c - 1)) t := by
          have hlin : (fun x : ℝ ↦ c * x * m ^ (c - 1)) = fun x : ℝ ↦ (c * m ^ (c - 1)) * x := by
            ext x; ring
          rw [hlin]
          simpa using (hasDerivAt_id t).const_mul (c * m ^ (c - 1))
        exact hd1.sub (hderiv t ht)
      · have hrpow : (m + t) ^ (c - 1) ≤ m ^ (c - 1) :=
          Real.rpow_le_rpow_of_nonpos hm (by linarith) (by linarith)
        have hmul : c * (m + t) ^ (c - 1) ≤ c * m ^ (c - 1) :=
          mul_le_mul_of_nonneg_left hrpow hc.le
        linarith
  | k₀ + 1, c, m, hc, hk, hm, h, hh => by
    have hc1 : 1 ≤ c := by
      have hcast : (1 : ℝ) ≤ (⌊c⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊c⌋₊)
      exact hcast.trans (Nat.floor_le hc.le)
    rcases eq_or_lt_of_le hc1 with rfl | hc_gt
    · have hk0 : k₀ = 0 := by
        have hfl : ⌊(1 : ℝ)⌋₊ = 1 := Nat.floor_one
        omega
      subst hk0
      have hrem : taylorRem 1 m h = 0 := by
        rw [taylorRem_def, Nat.floor_one, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [gammaCoeff_zero, pow_zero, Nat.cast_zero, sub_zero, Real.rpow_one, one_mul,
          gammaCoeff_one, pow_one, Nat.cast_one, sub_self, Real.rpow_zero, mul_one]
      have hg2 : gammaCoeff 1 2 = 0 := by
        simp [gammaCoeff_def]
      rw [hrem, hg2]
      simp
    · have hc_sub_pos : 0 < c - 1 := sub_pos.mpr hc_gt
      have hfloor_sub : ⌊c - 1⌋₊ = k₀ := by
        have h := Nat.floor_add_one hc_sub_pos.le
        have h' : ⌊c - 1⌋₊ + 1 = ⌊c⌋₊ := by simpa using h.symm
        omega
      have hfract_sub : Int.fract (c - 1) = Int.fract c := by
        simp
      have hderiv_rem : ∀ t : ℝ, 0 ≤ t →
          HasDerivAt (taylorRem c m) (c * taylorRem (c - 1) m t) t :=
        fun t ht ↦ hasDerivAt_taylorRem_of_one_lt hc_gt hm ht
      constructor
      · refine nonneg_of_hasDerivAt_nonneg_Ici (taylorRem_zero_right c m) hderiv_rem
          (fun t ht ↦ ?_) hh
        have hih := (taylorRem_nonneg_and_le_aux k₀ hc_sub_pos hfloor_sub hm ht).1
        exact mul_nonneg hc.le hih
      · suffices hdiff : 0 ≤
            gammaCoeff c (k₀ + 2) * h ^ (k₀ + 2) * m ^ (Int.fract c - 1) - taylorRem c m h by
          linarith
        refine nonneg_of_hasDerivAt_nonneg_Ici
          (f := fun x ↦
            gammaCoeff c (k₀ + 2) * x ^ (k₀ + 2) * m ^ (Int.fract c - 1) - taylorRem c m x)
          (f' := fun t ↦
            c * (gammaCoeff (c - 1) (k₀ + 1) * t ^ (k₀ + 1) * m ^ (Int.fract c - 1)) -
              c * taylorRem (c - 1) m t)
          (by simp) (fun t ht ↦ ?_) (fun t ht ↦ ?_) hh
        · have hd_lead : HasDerivAt
              (fun x : ℝ ↦ gammaCoeff c (k₀ + 2) * x ^ (k₀ + 2) * m ^ (Int.fract c - 1))
              (c * (gammaCoeff (c - 1) (k₀ + 1) * t ^ (k₀ + 1) * m ^ (Int.fract c - 1))) t := by
            have hlin : (fun x : ℝ ↦
                gammaCoeff c (k₀ + 2) * x ^ (k₀ + 2) * m ^ (Int.fract c - 1)) =
              fun x : ℝ ↦ (gammaCoeff c (k₀ + 2) * m ^ (Int.fract c - 1)) * x ^ (k₀ + 2) := by
              ext x; ring
            rw [hlin]
            have hp := (hasDerivAt_pow (k₀ + 2) t).const_mul
              (gammaCoeff c (k₀ + 2) * m ^ (Int.fract c - 1))
            refine hp.congr_deriv ?_
            have hrec := mul_gammaCoeff_succ c (k₀ + 1)
            push_cast
            calc (gammaCoeff c (k₀ + 2) * m ^ (Int.fract c - 1)) *
                  (((k₀ : ℝ) + 2) * t ^ (k₀ + 1))
                = (((k₀ + 1 : ℕ) : ℝ) + 1) * gammaCoeff c (k₀ + 2) * t ^ (k₀ + 1) *
                    m ^ (Int.fract c - 1) := by push_cast; ring
              _ = (c * gammaCoeff (c - 1) (k₀ + 1)) * t ^ (k₀ + 1) *
                    m ^ (Int.fract c - 1) := by rw [hrec]
              _ = c * (gammaCoeff (c - 1) (k₀ + 1) * t ^ (k₀ + 1) *
                    m ^ (Int.fract c - 1)) := by ring
          exact hd_lead.sub (hderiv_rem t ht)
        · have hih := (taylorRem_nonneg_and_le_aux k₀ hc_sub_pos hfloor_sub hm ht).2
          rw [hfract_sub] at hih
          have hmul : c * taylorRem (c - 1) m t ≤
              c * (gammaCoeff (c - 1) (k₀ + 1) * t ^ (k₀ + 1) * m ^ (Int.fract c - 1)) :=
            mul_le_mul_of_nonneg_left hih hc.le
          linarith

/-- For $c > 0$, $m > 0$, and $h \ge 0$, the Taylor remainder $r_c(m, h)$ is nonnegative. -/
theorem taylorRem_nonneg {c m h : ℝ} (hc : 0 < c) (hm : 0 < m) (hh : 0 ≤ h) :
    0 ≤ taylorRem c m h :=
  (taylorRem_nonneg_and_le_aux ⌊c⌋₊ hc rfl hm hh).1

/-- For $c > 0$, $m > 0$, and $h \ge 0$, the Taylor remainder satisfies
$r_c(m, h) \le \gamma_c(\lfloor c \rfloor + 1) h^{\lfloor c \rfloor + 1} m^{\{c\} - 1}$. -/
theorem taylorRem_le_gammaCoeff_mul {c m h : ℝ} (hc : 0 < c) (hm : 0 < m) (hh : 0 ≤ h) :
    taylorRem c m h ≤ gammaCoeff c (⌊c⌋₊ + 1) * h ^ (⌊c⌋₊ + 1) * m ^ (Int.fract c - 1) :=
  (taylorRem_nonneg_and_le_aux ⌊c⌋₊ hc rfl hm hh).2

/-- For $c > 0$, $m > 0$, and $h \ge 0$, the Taylor remainder satisfies
$r_c(m, h) \le h^{\lfloor c \rfloor + 1} m^{\{c\} - 1}$. -/
theorem taylorRem_le {c m h : ℝ} (hc : 0 < c) (hm : 0 < m) (hh : 0 ≤ h) :
    taylorRem c m h ≤ h ^ (⌊c⌋₊ + 1) * m ^ (Int.fract c - 1) := by
  refine (taylorRem_le_gammaCoeff_mul hc hm hh).trans ?_
  have h1 := gammaCoeff_floor_succ_le_one hc
  have h2 : 0 ≤ h ^ (⌊c⌋₊ + 1) * m ^ (Int.fract c - 1) :=
    mul_nonneg (pow_nonneg hh _) (Real.rpow_nonneg hm.le _)
  calc gammaCoeff c (⌊c⌋₊ + 1) * h ^ (⌊c⌋₊ + 1) * m ^ (Int.fract c - 1)
      = gammaCoeff c (⌊c⌋₊ + 1) * (h ^ (⌊c⌋₊ + 1) * m ^ (Int.fract c - 1)) := by ring
    _ ≤ 1 * (h ^ (⌊c⌋₊ + 1) * m ^ (Int.fract c - 1)) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = h ^ (⌊c⌋₊ + 1) * m ^ (Int.fract c - 1) := one_mul _

/-- Combined Taylor remainder bounds: for $c > 0$, $m > 0$, and $h \ge 0$,
$0 \le r_c(m, h) \le \gamma_c(\lfloor c \rfloor + 1) h^{\lfloor c \rfloor + 1} m^{\{c\} - 1}
\le h^{\lfloor c \rfloor + 1} m^{\{c\} - 1}$. -/
theorem taylorRem_bounds {c m h : ℝ} (hc : 0 < c) (hm : 0 < m) (hh : 0 ≤ h) :
    0 ≤ taylorRem c m h ∧
      taylorRem c m h ≤ gammaCoeff c (⌊c⌋₊ + 1) * h ^ (⌊c⌋₊ + 1) * m ^ (Int.fract c - 1) ∧
      taylorRem c m h ≤ h ^ (⌊c⌋₊ + 1) * m ^ (Int.fract c - 1) :=
  ⟨taylorRem_nonneg hc hm hh, taylorRem_le_gammaCoeff_mul hc hm hh, taylorRem_le hc hm hh⟩

end TaylorExpansion

/-! ### Subsection 2.4: Contribution of Large Primes to $\varphi(n) / n$ -/

section LargePrimes

private lemma prod_le_prod_of_subset_of_le_one {ι : Type*} {s t : Finset ι}
    {f : ι → ℝ} (hst : s ⊆ t) (hf0 : ∀ i ∈ t, 0 ≤ f i) (hf1 : ∀ i ∈ t, f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hs_nn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ hf0 i (hst hi)
  have hdiff_le : ∏ i ∈ t \ s, f i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi ↦ hf0 i (Finset.sdiff_subset hi))
      (fun i hi ↦ hf1 i (Finset.sdiff_subset hi))
  calc (∏ i ∈ t \ s, f i) * (∏ i ∈ s, f i)
      ≤ 1 * (∏ i ∈ s, f i) := mul_le_mul_of_nonneg_right hdiff_le hs_nn
    _ = ∏ i ∈ s, f i := one_mul _

private lemma tendsto_mertensRatio_log_rpow {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦
        EulerProduct.mertensGenProd 1 (2 * Real.log (n : ℝ)) /
          EulerProduct.mertensGenProd 1 ((Real.log (n : ℝ)) ^ α / 2))
      atTop (𝓝 α) := by
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_nat
  have hy_top : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ α / 2) atTop atTop :=
    ((tendsto_rpow_atTop hα).comp hlog_nat).atTop_div_const zero_lt_two
  have hz_top : Tendsto (fun n : ℕ ↦ 2 * Real.log (n : ℝ)) atTop atTop :=
    hlog_nat.const_mul_atTop zero_lt_two
  have hM : Tendsto (fun x : ℝ ↦ EulerProduct.mertensGenProd 1 x * Real.log x)
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) :=
    EulerProduct.tendsto_prod_prime_one_sub_one_div_mul_log.congr fun x ↦ by
      rw [EulerProduct.mertensGenProd_one_eq_prod_prime]
  have hMz := hM.comp hz_top
  have hMy := hM.comp hy_top
  have hexp_ne : Real.exp (-Real.eulerMascheroniConstant) ≠ 0 := Real.exp_ne_zero _
  have hquot1 : Tendsto (fun n : ℕ ↦
      (EulerProduct.mertensGenProd 1 (2 * Real.log (n : ℝ)) *
          Real.log (2 * Real.log (n : ℝ))) /
        (EulerProduct.mertensGenProd 1 ((Real.log (n : ℝ)) ^ α / 2) *
          Real.log ((Real.log (n : ℝ)) ^ α / 2)))
      atTop (𝓝 1) := by
    have hdiv := hMz.div hMy hexp_ne
    rwa [div_self hexp_ne] at hdiv
  have hinv_ll : Tendsto (fun n : ℕ ↦ Real.log 2 / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hloglog
  have hquot2_aux : Tendsto (fun n : ℕ ↦
      (α - Real.log 2 / Real.log (Real.log (n : ℝ))) /
        (1 + Real.log 2 / Real.log (Real.log (n : ℝ))))
      atTop (𝓝 α) := by
    have hnum : Tendsto (fun n : ℕ ↦ α - Real.log 2 / Real.log (Real.log (n : ℝ)))
        atTop (𝓝 (α - 0)) := tendsto_const_nhds.sub hinv_ll
    have hden : Tendsto (fun n : ℕ ↦ 1 + Real.log 2 / Real.log (Real.log (n : ℝ)))
        atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hinv_ll
    have hdiv := hnum.div hden (by norm_num)
    rwa [sub_zero, add_zero, div_one] at hdiv
  have hquot2 : Tendsto (fun n : ℕ ↦
      Real.log ((Real.log (n : ℝ)) ^ α / 2) / Real.log (2 * Real.log (n : ℝ)))
      atTop (𝓝 α) := by
    refine hquot2_aux.congr' ?_
    filter_upwards [hlog_nat.eventually_gt_atTop 1] with n hn
    have hln_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hn
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hn
    have hll_ne : Real.log (Real.log (n : ℝ)) ≠ 0 := hll_pos.ne'
    have hrpow_pos : 0 < (Real.log (n : ℝ)) ^ α := Real.rpow_pos_of_pos hln_pos α
    rw [Real.log_div hrpow_pos.ne' two_ne_zero, Real.log_rpow hln_pos,
      Real.log_mul two_ne_zero hln_pos.ne']
    field_simp
    ring
  have hprod := hquot1.mul hquot2
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hy_top.eventually_gt_atTop 1, hz_top.eventually_gt_atTop 1] with n hny hnz
  have hly_ne : Real.log ((Real.log (n : ℝ)) ^ α / 2) ≠ 0 := (Real.log_pos hny).ne'
  have hlz_ne : Real.log (2 * Real.log (n : ℝ)) ≠ 0 := (Real.log_pos hnz).ne'
  have hMy_ne : EulerProduct.mertensGenProd 1 ((Real.log (n : ℝ)) ^ α / 2) ≠ 0 :=
    EulerProduct.mertensGenProd_ne_zero _ _
  field_simp

private lemma prod_primeFactors_gt_two_log_lower {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hn1 : 1 ≤ n) (hln2 : 2 ≤ Real.log (n : ℝ)) :
    1 - 1 / (2 * Real.log (2 * Real.log (n : ℝ))) ≤
      ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ P p ∧ 2 * Real.log (n : ℝ) < (p : ℝ)),
        (1 - 1 / (p : ℝ)) := by
  set S₂ := n.primeFactors.filter (fun p : ℕ ↦ P p ∧ 2 * Real.log (n : ℝ) < (p : ℝ))
  have hsub : S₂ ⊆ n.primeFactors := Finset.filter_subset _ _
  have hdvd : (∏ p ∈ S₂, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset S₂ n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)
  have hprod_le_nat : (∏ p ∈ S₂, p) ≤ n := Nat.le_of_dvd hn1 hdvd
  have hprod_le : (∏ p ∈ S₂, (p : ℝ)) ≤ (n : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr hprod_le_nat
  have h2ln_ge4 : 4 ≤ 2 * Real.log (n : ℝ) := by linarith
  have h2ln_pos : 0 < 2 * Real.log (n : ℝ) := by linarith
  have hl2ln_pos : 0 < Real.log (2 * Real.log (n : ℝ)) := Real.log_pos (by linarith)
  have hpow_le : (2 * Real.log (n : ℝ)) ^ S₂.card ≤ (n : ℝ) := by
    refine (?_ : (2 * Real.log (n : ℝ)) ^ S₂.card ≤ ∏ p ∈ S₂, (p : ℝ)).trans hprod_le
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ h2ln_pos.le)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2.2.le)
  have hcard_le : (S₂.card : ℝ) ≤ Real.log (n : ℝ) / Real.log (2 * Real.log (n : ℝ)) := by
    rw [le_div_iff₀ hl2ln_pos]
    have hlog_pow := Real.log_le_log (pow_pos h2ln_pos S₂.card) hpow_le
    rwa [Real.log_pow] at hlog_pow
  have hprod_ge_pow :
      (1 - 1 / (2 * Real.log (n : ℝ))) ^ S₂.card ≤ ∏ p ∈ S₂, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ ?_) (fun p hp ↦ ?_)
    · have hinv : 1 / (2 * Real.log (n : ℝ)) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) h2ln_pos.le
      linarith
    · have hp_gt : 2 * Real.log (n : ℝ) < (p : ℝ) := (Finset.mem_filter.mp hp).2.2
      have hdiv : 1 / (p : ℝ) ≤ 1 / (2 * Real.log (n : ℝ)) :=
        one_div_le_one_div_of_le h2ln_pos hp_gt.le
      linarith
  have hbern : 1 - (S₂.card : ℝ) * (1 / (2 * Real.log (n : ℝ))) ≤
      (1 - 1 / (2 * Real.log (n : ℝ))) ^ S₂.card := by
    have ha : -2 ≤ -(1 / (2 * Real.log (n : ℝ))) := by
      have hinv1 : 1 / (2 * Real.log (n : ℝ)) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) h2ln_pos.le
      linarith
    have hb := one_add_mul_le_pow ha S₂.card
    simpa [sub_eq_add_neg, mul_neg] using hb
  have hstep : (S₂.card : ℝ) * (1 / (2 * Real.log (n : ℝ))) ≤
      1 / (2 * Real.log (2 * Real.log (n : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_right hcard_le
      (by positivity : 0 ≤ 1 / (2 * Real.log (n : ℝ)))
    have hln_ne : Real.log (n : ℝ) ≠ 0 := (by linarith : 0 < Real.log (n : ℝ)).ne'
    have hl2ln_ne : Real.log (2 * Real.log (n : ℝ)) ≠ 0 := hl2ln_pos.ne'
    have hcancel : (Real.log (n : ℝ) / Real.log (2 * Real.log (n : ℝ))) *
        (1 / (2 * Real.log (n : ℝ))) = 1 / (2 * Real.log (2 * Real.log (n : ℝ))) := by
      field_simp
    rwa [hcancel] at hmul
  linarith

private lemma exists_prod_primeFactors_ge_log_rpow_ge_of_lt_one {α C : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hCα : C < α) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      C ≤ ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (Real.log (n : ℝ)) ^ α ≤ (p : ℝ)),
        (1 - 1 / (p : ℝ)) := by
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL1 := tendsto_mertensRatio_log_rpow hα0
  have hL2 : Tendsto (fun n : ℕ ↦ 1 - 1 / (2 * Real.log (2 * Real.log (n : ℝ))))
      atTop (𝓝 1) := by
    have h2log : Tendsto (fun n : ℕ ↦ 2 * Real.log (2 * Real.log (n : ℝ))) atTop atTop :=
      (Real.tendsto_log_atTop.comp (hlog_nat.const_mul_atTop zero_lt_two)).const_mul_atTop
        zero_lt_two
    have hdiv : Tendsto (fun n : ℕ ↦ 1 / (2 * Real.log (2 * Real.log (n : ℝ)))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop h2log
    simpa using tendsto_const_nhds.sub hdiv
  have hprod_lim : Tendsto (fun n : ℕ ↦
      (EulerProduct.mertensGenProd 1 (2 * Real.log (n : ℝ)) /
          EulerProduct.mertensGenProd 1 ((Real.log (n : ℝ)) ^ α / 2)) *
        (1 - 1 / (2 * Real.log (2 * Real.log (n : ℝ)))))
      atTop (𝓝 α) := by
    simpa using hL1.mul hL2
  have hev : ∀ᶠ n : ℕ in atTop,
      2 ≤ Real.log (n : ℝ) ∧
        0 ≤ 1 - 1 / (2 * Real.log (2 * Real.log (n : ℝ))) ∧
        C ≤ (EulerProduct.mertensGenProd 1 (2 * Real.log (n : ℝ)) /
            EulerProduct.mertensGenProd 1 ((Real.log (n : ℝ)) ^ α / 2)) *
          (1 - 1 / (2 * Real.log (2 * Real.log (n : ℝ)))) := by
    filter_upwards [hlog_nat.eventually_ge_atTop 2,
      hL2.eventually (Ioi_mem_nhds zero_lt_one),
      hprod_lim.eventually (Ioi_mem_nhds hCα)] with n hn1 hn2 hn3
    exact ⟨hn1, le_of_lt hn2, le_of_lt hn3⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hln2, hL2_nn, hC_le⟩ := hN₀ n hnN₀
  set S := n.primeFactors.filter (fun p : ℕ ↦ (Real.log (n : ℝ)) ^ α ≤ (p : ℝ))
  set S₁ := S.filter (fun p : ℕ ↦ (p : ℝ) ≤ 2 * Real.log (n : ℝ))
  set S₂ := S.filter (fun p : ℕ ↦ ¬ ((p : ℝ) ≤ 2 * Real.log (n : ℝ)))
  have hsplit : (∏ p ∈ S, (1 - 1 / (p : ℝ))) =
      (∏ p ∈ S₁, (1 - 1 / (p : ℝ))) * (∏ p ∈ S₂, (1 - 1 / (p : ℝ))) :=
    (Finset.prod_filter_mul_prod_filter_not S (fun p : ℕ ↦ (p : ℝ) ≤ 2 * Real.log (n : ℝ)) _).symm
  have hS1_ge : EulerProduct.mertensGenProd 1 (2 * Real.log (n : ℝ)) /
      EulerProduct.mertensGenProd 1 ((Real.log (n : ℝ)) ^ α / 2) ≤
        ∏ p ∈ S₁, (1 - 1 / (p : ℝ)) := by
    set Py := (Finset.Icc 1 ⌊(Real.log (n : ℝ)) ^ α / 2⌋₊).filter Nat.Prime
    set Pz := (Finset.Icc 1 ⌊2 * Real.log (n : ℝ)⌋₊).filter Nat.Prime
    rw [div_le_iff₀ (EulerProduct.mertensGenProd_pos 1 _),
      EulerProduct.mertensGenProd_one_eq_prod_prime,
      EulerProduct.mertensGenProd_one_eq_prod_prime]
    have hdisj : Disjoint S₁ Py := by
      rw [Finset.disjoint_left]
      intro p hp1 hpy
      have hp_ge : (Real.log (n : ℝ)) ^ α ≤ (p : ℝ) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2
      have hln_pos : 0 < Real.log (n : ℝ) := by linarith
      have hrpow_pos : 0 < (Real.log (n : ℝ)) ^ α := Real.rpow_pos_of_pos hln_pos α
      have hp_le_fl : p ≤ ⌊(Real.log (n : ℝ)) ^ α / 2⌋₊ :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hpy).1).2
      have hp_le : (p : ℝ) ≤ (Real.log (n : ℝ)) ^ α / 2 :=
        (Nat.cast_le.mpr hp_le_fl).trans (Nat.floor_le (by positivity))
      linarith
    have hunion_sub : S₁ ∪ Py ⊆ Pz := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hpy
      · have hp_pf : p ∈ n.primeFactors :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).1
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
        have hp_le : (p : ℝ) ≤ 2 * Real.log (n : ℝ) := (Finset.mem_filter.mp hp1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, ?_⟩, hp_prime⟩
        exact (Nat.le_floor_iff (by linarith)).mpr hp_le
      · rcases Finset.mem_filter.mp hpy with ⟨hpIcc, hp_prime⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpIcc).1, ?_⟩,
          hp_prime⟩
        have hln_ge1 : 1 ≤ Real.log (n : ℝ) := by linarith
        have hrpow_le : (Real.log (n : ℝ)) ^ α ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hln_ge1 hα1.le
        rw [Real.rpow_one] at hrpow_le
        have hyz : (Real.log (n : ℝ)) ^ α / 2 ≤ 2 * Real.log (n : ℝ) := by linarith
        exact (Finset.mem_Icc.mp hpIcc).2.trans (Nat.floor_mono hyz)
    rw [← Finset.prod_union hdisj]
    exact prod_le_prod_of_subset_of_le_one hunion_sub
      (fun p hp ↦ by
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
        have hdiv : 1 / (p : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le) hp_pos.le
        linarith)
      (fun p _ ↦ sub_le_self _ (by positivity))
  have hS2_eq : S₂ = n.primeFactors.filter
      (fun p : ℕ ↦ ((Real.log (n : ℝ)) ^ α ≤ (p : ℝ)) ∧ 2 * Real.log (n : ℝ) < (p : ℝ)) := by
    ext p
    simp only [S₂, S, Finset.mem_filter, not_le]
    tauto
  have hS2_ge : 1 - 1 / (2 * Real.log (2 * Real.log (n : ℝ))) ≤ ∏ p ∈ S₂, (1 - 1 / (p : ℝ)) := by
    rw [hS2_eq]
    exact prod_primeFactors_gt_two_log_lower hn1 hln2
  have hL1_nn : 0 ≤ EulerProduct.mertensGenProd 1 (2 * Real.log (n : ℝ)) /
      EulerProduct.mertensGenProd 1 ((Real.log (n : ℝ)) ^ α / 2) :=
    div_nonneg (EulerProduct.mertensGenProd_pos 1 _).le (EulerProduct.mertensGenProd_pos 1 _).le
  rw [hsplit]
  exact hC_le.trans (mul_le_mul hS1_ge hS2_ge hL2_nn (hL1_nn.trans hS1_ge))

/-- For any $\alpha > 0$ and $C \in (0, \min(\alpha, 1))$, for all sufficiently large
$n \in \mathbb{N}$ one has $\prod_{p \mid n,\, p \ge (\log n)^\alpha} (1 - 1 / p) \ge C$. -/
theorem exists_prod_primeFactors_ge_log_rpow_ge {α C : ℝ} (hα : 0 < α) (hC0 : 0 < C)
    (hC1 : C < min α 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      C ≤ ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (Real.log (n : ℝ)) ^ α ≤ (p : ℝ)),
        (1 - 1 / (p : ℝ)) := by
  set α' : ℝ := (min α 1 + C) / 2
  have hmin_pos : 0 < min α 1 := lt_min hα zero_lt_one
  have hα'0 : 0 < α' := half_pos (add_pos hmin_pos hC0)
  have hα'1 : α' < 1 := by
    have hm : min α 1 ≤ 1 := min_le_right α 1
    have hC_lt_one : C < 1 := lt_min_iff.mp hC1 |>.2
    dsimp [α']; linarith
  have hCα' : C < α' := by dsimp [α']; linarith
  have hα'_le : α' ≤ α := by
    have hm : min α 1 ≤ α := min_le_left α 1
    dsimp [α']; linarith
  obtain ⟨N₀, hN₀⟩ :=
    exists_prod_primeFactors_ge_log_rpow_ge_of_lt_one hα'0 hα'1 hCα'
  refine ⟨max N₀ 3, fun n hn ↦ ?_⟩
  have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  refine (hN₀ n hnN₀).trans ?_
  have hexp_lt3 : Real.exp 1 < (n : ℝ) := by
    have he : Real.exp 1 < 3 := by
      linarith [Real.exp_one_lt_d9]
    have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    exact he.trans_le hn3'
  have hln_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp_lt3
    simpa using h.le
  have hrpow_le : (Real.log (n : ℝ)) ^ α' ≤ (Real.log (n : ℝ)) ^ α :=
    Real.rpow_le_rpow_of_exponent_le hln_ge1 hα'_le
  refine prod_le_prod_of_subset_of_le_one ?_ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
  · intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hrpow_le.trans hp.2⟩
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hdiv : 1 / (p : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast hp_prime.one_le) hp_pos.le
    linarith
  · exact sub_le_self _ (by positivity)

end LargePrimes

/-! ### Subsection 2.5: Elementary Relations on Integral and Fractional Parts -/

section FloorAndFract

/-- For any $\ell \in \mathbb{N}$ and $x \in \mathbb{R}$, one has
$\ell \lfloor x \rfloor \le \lfloor \ell x \rfloor$. -/
theorem natCast_mul_floor_le_floor_mul (ℓ : ℕ) (x : ℝ) :
    (ℓ : ℤ) * ⌊x⌋ ≤ ⌊(ℓ : ℝ) * x⌋ := by
  rw [Int.le_floor]
  push_cast
  exact mul_le_mul_of_nonneg_left (Int.floor_le x) (Nat.cast_nonneg ℓ)

/-- For any $\ell \in \mathbb{N}$ and $x \in \mathbb{R}$, one has
$\{\ell x\} \le \ell \{x\}$. -/
theorem fract_natCast_mul_le (ℓ : ℕ) (x : ℝ) :
    Int.fract ((ℓ : ℝ) * x) ≤ (ℓ : ℝ) * Int.fract x := by
  have hfl : (((ℓ : ℤ) * ⌊x⌋ : ℤ) : ℝ) ≤ (⌊(ℓ : ℝ) * x⌋ : ℝ) := by
    exact_mod_cast natCast_mul_floor_le_floor_mul ℓ x
  push_cast at hfl
  rw [Int.fract, Int.fract]
  linarith

/-- If the fractional parts of a finite family $(x_i)_{i \in s}$ sum to strictly less than $1$,
then $\lfloor \sum_{i \in s} x_i \rfloor = \sum_{i \in s} \lfloor x_i \rfloor$. -/
theorem floor_sum_eq_sum_floor_of_sum_fract_lt_one {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (h : ∑ i ∈ s, Int.fract (x i) < 1) :
    ⌊∑ i ∈ s, x i⌋ = ∑ i ∈ s, ⌊x i⌋ := by
  rw [Int.floor_eq_iff]
  have hdecomp : ∑ i ∈ s, x i =
      ((∑ i ∈ s, ⌊x i⌋ : ℤ) : ℝ) + ∑ i ∈ s, Int.fract (x i) := by
    push_cast
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Int.floor_add_fract (x i)).symm
  have hnn : 0 ≤ ∑ i ∈ s, Int.fract (x i) :=
    Finset.sum_nonneg fun i _ ↦ Int.fract_nonneg (x i)
  rw [hdecomp]
  exact ⟨by linarith, by linarith⟩

/-- Specialization of `floor_sum_eq_sum_floor_of_sum_fract_lt_one` to an $\ell$-tuple
$x : \mathrm{Fin}\,\ell \to \mathbb{R}$: if $\sum_{i} \{x_i\} < 1$, then
$\lfloor \sum_{i} x_i \rfloor = \sum_{i} \lfloor x_i \rfloor$. -/
theorem floor_sum_fin_eq_sum_floor_of_sum_fract_lt_one {ℓ : ℕ} (x : Fin ℓ → ℝ)
    (h : ∑ i : Fin ℓ, Int.fract (x i) < 1) :
    ⌊∑ i : Fin ℓ, x i⌋ = ∑ i : Fin ℓ, ⌊x i⌋ :=
  floor_sum_eq_sum_floor_of_sum_fract_lt_one Finset.univ x h

/-- For $\ell \in \mathbb{N}$ and $x \in \mathbb{R}$, if $\ell \{x\} < 1$, then
$\lfloor \ell x \rfloor = \ell \lfloor x \rfloor$. -/
theorem floor_natCast_mul_eq_of_mul_fract_lt_one {ℓ : ℕ} {x : ℝ}
    (h : (ℓ : ℝ) * Int.fract x < 1) :
    ⌊(ℓ : ℝ) * x⌋ = (ℓ : ℤ) * ⌊x⌋ := by
  have hfin := floor_sum_fin_eq_sum_floor_of_sum_fract_lt_one (fun _ : Fin ℓ ↦ x)
    (by simpa [nsmul_eq_mul] using h)
  simpa [nsmul_eq_mul] using hfin

/-- For integers $0 \le r < R$, a real number $u \in [0, 1]$, and $x \in \mathbb{R}$ satisfying
$\{x / R\} \in [r / R, (r + u) / R)$, one has $\lfloor x \rfloor \equiv r \pmod{R}$ and
$\{x\} < u$. -/
theorem floor_modEq_and_fract_lt_of_fract_div_mem_Ico {R r : ℤ} (hr0 : 0 ≤ r) (hrR : r < R)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) {x : ℝ}
    (hx : Int.fract (x / (R : ℝ)) ∈ Set.Ico ((r : ℝ) / (R : ℝ)) (((r : ℝ) + u) / (R : ℝ))) :
    ⌊x⌋ ≡ r [ZMOD R] ∧ Int.fract x < u := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (hr0.trans_lt hrR)
  set t : ℤ := ⌊x / (R : ℝ)⌋
  have hfr : Int.fract (x / (R : ℝ)) = x / (R : ℝ) - (t : ℝ) := rfl
  rcases hx with ⟨hx_lo, hx_hi⟩
  rw [hfr, div_le_iff₀ hR_pos, sub_mul, div_mul_cancel₀ _ hR_pos.ne'] at hx_lo
  rw [hfr, lt_div_iff₀ hR_pos, sub_mul, div_mul_cancel₀ _ hR_pos.ne'] at hx_hi
  have hfl_eq : ⌊x⌋ = t * R + r := by
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨by linarith, by linarith [hu.2]⟩
  refine ⟨?_, ?_⟩
  · rw [hfl_eq, Int.modEq_iff_dvd]
    exact ⟨-t, by ring⟩
  · rw [Int.fract, hfl_eq]
    push_cast
    linarith

end FloorAndFract

/-! ### Shared Totient Ratio and Modulo-$1$ Density Infrastructure -/

section TotientAndModOneDensity

/-- For every integer $n \ge 1$, the totient ratio satisfies
$\varphi(n) / n = \prod_{p \in \mathrm{primeFactors}(n)} (1 - 1 / p)$. -/
theorem totient_div_self_eq_prod_primeFactors {n : ℕ} (hn : 1 ≤ n) :
    (Nat.totient n : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hq := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  push_cast at hq
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_eq_iff hn_ne, hq, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun p _ ↦ by rw [one_div]

private lemma coe_fract_eq_coe_unitAddCircle (x : ℝ) :
    ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  rw [Int.fract, AddCircle.coe_sub]
  have hzero : (((⌊x⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨⌊x⌋, by simp⟩
  rw [hzero, sub_zero]

/-- Characterization of density of $(s(n) \bmod 1)_{n \ge 1}$ in `UnitAddCircle`:
the image in `UnitAddCircle` is dense if and only if `[0, 1)` is contained in the closure of
$\{\{s(n)\} : n \ge 1\}$ in $\mathbb{R}$. -/
theorem subset_closure_fract_image_Ici_iff_dense_addCircle (s : ℕ → ℝ) :
    Set.Ico (0 : ℝ) 1 ⊆ closure ((fun n : ℕ ↦ Int.fract (s n)) '' Set.Ici 1) ↔
      Dense ((fun n : ℕ ↦ (s n : UnitAddCircle)) '' Set.Ici 1) := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set F : Set ℝ := (fun n : ℕ ↦ Int.fract (s n)) '' Set.Ici 1
  set A : Set UnitAddCircle := (fun n : ℕ ↦ (s n : UnitAddCircle)) '' Set.Ici 1
  constructor
  · intro hsub
    rw [dense_iff_inter_open]
    intro U hU_open ⟨u, hu⟩
    obtain ⟨x, hxIco, rfl⟩ := AddCircle.eq_coe_Ico u
    have hV_open : IsOpen (((↑) : ℝ → UnitAddCircle) ⁻¹' U) :=
      hU_open.preimage (AddCircle.continuous_mk' 1)
    have hx_cl : x ∈ closure F := hsub hxIco
    obtain ⟨y, hyU, n, hn, rfl⟩ := (mem_closure_iff.mp hx_cl) _ hV_open hu
    refine ⟨(s n : UnitAddCircle), ?_, ⟨n, hn, rfl⟩⟩
    simpa [coe_fract_eq_coe_unitAddCircle] using hyU
  · intro hdense x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    set b : ℝ := min (x + ε) 1
    have hxb : x < b := lt_min (by linarith) hx.2
    have hJ_open : IsOpen (((↑) : ℝ → UnitAddCircle) '' Set.Ioo x b) :=
      QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    have hJ_ne : (((↑) : ℝ → UnitAddCircle) '' Set.Ioo x b).Nonempty :=
      (Set.nonempty_Ioo.mpr hxb).image _
    obtain ⟨_, ⟨z, hzJ, hzeq⟩, ⟨n, hn, rfl⟩⟩ := hdense.inter_open_nonempty _ hJ_open hJ_ne
    have hz_mem : z ∈ Set.Ico (0 : ℝ) (0 + 1) :=
      ⟨hx.1.trans hzJ.1.le, by simpa using hzJ.2.trans_le (min_le_right _ _)⟩
    have hfr_mem : Int.fract (s n) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
      ⟨Int.fract_nonneg (s n), by simpa using Int.fract_lt_one (s n)⟩
    have hz_eq_fr : z = Int.fract (s n) := by
      apply (AddCircle.coe_eq_coe_iff_of_mem_Ico hz_mem hfr_mem).mp
      exact hzeq.trans (coe_fract_eq_coe_unitAddCircle (s n)).symm
    refine ⟨Int.fract (s n), ⟨n, hn, rfl⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hz_lt_xe : z < x + ε := hzJ.2.trans_le (min_le_left _ _)
    exact ⟨by linarith [hzJ.1], by linarith [hzJ.1]⟩

/-- Metric $\varepsilon$-approximation criterion for density of $(s(n) \bmod 1)_{n \ge 1}$ in
`UnitAddCircle`. -/
theorem dense_addCircle_image_Ici_iff_forall_Ico (s : ℕ → ℝ) :
    Dense ((fun n : ℕ ↦ (s n : UnitAddCircle)) '' Set.Ici 1) ↔
      ∀ α ∈ Set.Ico (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε →
        ∃ n : ℕ, 1 ≤ n ∧ |Int.fract (s n) - α| < ε := by
  rw [← subset_closure_fract_image_Ici_iff_dense_addCircle]
  constructor
  · intro h α hα ε hε
    obtain ⟨y, ⟨n, hn, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (h hα) ε hε
    refine ⟨n, hn, ?_⟩
    rwa [Real.dist_eq, abs_sub_comm] at hdist
  · intro h α hα
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn, habs⟩ := h α hα ε hε
    refine ⟨Int.fract (s n), ⟨n, hn, rfl⟩, ?_⟩
    rwa [Real.dist_eq, abs_sub_comm]

private lemma sum_Icc_one_add (a : ℕ → ℝ) (m h : ℕ) :
    (∑ k ∈ Finset.Icc 1 (m + h), a k) =
      (∑ k ∈ Finset.Icc 1 m, a k) + ∑ j ∈ Finset.Icc 1 h, a (m + j) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hm1 : 1 ≤ m + h + 1 := by omega
    have hh1 : 1 ≤ h + 1 := by omega
    rw [show m + (h + 1) = m + h + 1 by omega, Finset.sum_Icc_succ_top hm1, ih,
      Finset.sum_Icc_succ_top hh1, show m + (h + 1) = m + h + 1 by omega]
    ring

/-- Small-increment block stepping criterion for modulo-$1$ density of partial sums:
if for every $\varepsilon > 0$ there exists a block of $H \ge 1$ consecutive terms
$a(m + 1), \dots, a(m + H)$ with $m \ge 1$, $0 \le a(m + h) < \varepsilon$, and
$\sum_{h=1}^H a(m + h) \ge 1$, then $(\sum_{m=1}^n a(m) \bmod 1)_{n \ge 1}$ is dense in
`UnitAddCircle`. -/
theorem dense_addCircle_partialSum_of_forall_pos_exists_block {a : ℕ → ℝ}
    (hblock : ∀ ε : ℝ, 0 < ε → ∃ m H : ℕ, 1 ≤ m ∧ 1 ≤ H ∧
      (∀ h ∈ Finset.Icc 1 H, 0 ≤ a (m + h) ∧ a (m + h) < ε) ∧
      1 ≤ ∑ h ∈ Finset.Icc 1 H, a (m + h)) :
    Dense ((fun n : ℕ ↦ ((∑ m ∈ Finset.Icc 1 n, a m) : UnitAddCircle)) '' Set.Ici 1) := by
  classical
  set S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k
  have hcast : (fun n : ℕ ↦ ((∑ m ∈ Finset.Icc 1 n, a m) : UnitAddCircle)) =
      fun n : ℕ ↦ (S n : UnitAddCircle) := by
    ext n
    simp [S]
  rw [hcast, dense_addCircle_image_Ici_iff_forall_Ico]
  intro α hα ε hε
  set ε' : ℝ := min ε (1 - α)
  have hε' : 0 < ε' := lt_min hε (sub_pos.mpr hα.2)
  obtain ⟨m, H, hm1, _, hstep, hsum⟩ := hblock ε' hε'
  set t : ℤ := ⌊S m - α⌋ + 1
  have hSm_lt : S m < (t : ℝ) + α := by
    have hlt := Int.lt_floor_add_one (S m - α)
    have ht_cast : (t : ℝ) = (⌊S m - α⌋ : ℝ) + 1 := by push_cast [t]; ring
    linarith
  have ht_le_Sm1 : (t : ℝ) + α ≤ S m + 1 := by
    have hle := Int.floor_le (S m - α)
    have ht_cast : (t : ℝ) = (⌊S m - α⌋ : ℝ) + 1 := by push_cast [t]; ring
    linarith
  have hSH : (t : ℝ) + α ≤ S (m + H) := by
    have hsplit : S (m + H) = S m + ∑ h ∈ Finset.Icc 1 H, a (m + h) :=
      sum_Icc_one_add a m H
    linarith
  have hex : ∃ h : ℕ, h ≤ H ∧ (t : ℝ) + α ≤ S (m + h) := ⟨H, le_rfl, hSH⟩
  set h₀ : ℕ := Nat.find hex
  obtain ⟨hh₀_le, hh₀_ge⟩ : h₀ ≤ H ∧ (t : ℝ) + α ≤ S (m + h₀) := Nat.find_spec hex
  have hh₀_pos : 1 ≤ h₀ := by
    by_contra hnot
    have hz : h₀ = 0 := by omega
    rw [hz, add_zero] at hh₀_ge
    linarith
  set h₁ : ℕ := h₀ - 1
  have hh₁_lt : h₁ < h₀ := by omega
  have hh₁_le : h₁ ≤ H := by omega
  have hprev_lt : S (m + h₁) < (t : ℝ) + α := by
    have hmin := Nat.find_min hex hh₁_lt
    push Not at hmin
    exact hmin hh₁_le
  have hstep_eq : S (m + h₀) = S (m + h₁) + a (m + h₀) := by
    have heq : m + h₀ = m + h₁ + 1 := by omega
    dsimp only [S]
    rw [heq, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + h₁ + 1)]
  have ha_lt : a (m + h₀) < ε' := (hstep h₀ (Finset.mem_Icc.mpr ⟨hh₀_pos, hh₀_le⟩)).2
  have hSh₀_lt : S (m + h₀) < (t : ℝ) + α + ε' := by linarith
  have hfl : ⌊S (m + h₀)⌋ = t := by
    rw [Int.floor_eq_iff]
    exact ⟨by linarith [hα.1], by linarith [min_le_right ε (1 - α)]⟩
  have hfr : Int.fract (S (m + h₀)) = S (m + h₀) - (t : ℝ) := by
    rw [Int.fract, hfl]
  refine ⟨m + h₀, by omega, ?_⟩
  rw [hfr, abs_lt]
  exact ⟨by linarith, by linarith [min_le_left ε (1 - α)]⟩

end TotientAndModOneDensity

end Papers.arxiv_2104_11701

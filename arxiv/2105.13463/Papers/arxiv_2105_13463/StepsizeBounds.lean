module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lampariello, Gianluca Priori,
   Simone Sagratella, "On the solution of monotone nested variational inequalities",
   arXiv:2105.13463, https://arxiv.org/abs/2105.13463. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Polynomial Stepsize Bounds for the Projected Averaging Tikhonov Algorithm

Formalization of the polynomial stepsize sequence $\gamma^k = \min\{1, a / k^\alpha\}$, the
integral-comparison sum and squared-sum bounds (Lemma `th:boundsforgamma`), the dual inner-loop
specialization for $a = \alpha = 1/2$, and the Robbins–Monro summability ratio limits
(Proposition `th: sequence complies with theorem`) from Lampariello, Priori, and Sagratella,
*On the solution of monotone nested variational inequalities* (`arXiv:2105.13463`).

## Main declarations

- `Papers.«arxiv-2105.13463».polyStepsize`: polynomial stepsize sequence
  $\gamma^k = \min\{1, a / k^\alpha\}$ (with $\gamma^0 = 1$).
- `Papers.«arxiv-2105.13463».sum_polyStepsize_ge_of_ne_one` and
  `Papers.«arxiv-2105.13463».sum_polyStepsize_ge_of_eq_one`: lower bounds on
  $\sum_{k=0}^K \gamma^k$ for $\alpha \neq 1$ and $\alpha = 1$.
- `Papers.«arxiv-2105.13463».sum_polyStepsize_sq_le_of_ne_half` and
  `Papers.«arxiv-2105.13463».sum_polyStepsize_sq_le_of_eq_half`: upper bounds on
  $\sum_{k=0}^K (\gamma^k)^2$ for $\alpha \neq 1/2$ and $\alpha = 1/2$.
- `Papers.«arxiv-2105.13463».sum_polyStepsize_half_ge` and
  `Papers.«arxiv-2105.13463».sum_polyStepsize_half_sq_le`: dual subproblem stepsize bounds for
  $a = 1/2$, $\alpha = 1/2$.
- `Papers.«arxiv-2105.13463».tendsto_sum_polyStepsize_atTop` and
  `Papers.«arxiv-2105.13463».tendsto_sum_sq_div_sum_polyStepsize_zero`: divergence of
  $\sum_{k=0}^K \gamma^k$ to $+\infty$ and convergence of
  $(\sum_{k=0}^K (\gamma^k)^2) / (\sum_{k=0}^K \gamma^k)$ to $0$.

## Source correspondence

- Lemma `th:boundsforgamma` (`(i)`–`(iv)`): `sum_polyStepsize_ge_of_ne_one`,
  `sum_polyStepsize_ge_of_eq_one`, `sum_polyStepsize_sq_le_of_ne_half`,
  `sum_polyStepsize_sq_le_of_eq_half`.
- Inner-loop dual specialization (`eq: dual error inner`): `sum_polyStepsize_half_ge`,
  `sum_polyStepsize_half_sq_le`.
- Proposition `th: sequence complies with theorem` (`(i)`–`(ii)`):
  `tendsto_sum_polyStepsize_atTop`, `tendsto_sum_sq_div_sum_polyStepsize_zero`.

## Formalization notes

None in this module.
-/

namespace Papers.arxiv_2105_13463

open Filter Topology

public section

section StepsizeDef

/-- Polynomial stepsize sequence $\gamma^k = \min\{1, a / k^\alpha\}$ for $k \ge 1$, with
$\gamma^0 = 1$. -/
@[expose]
noncomputable def polyStepsize (a α : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else min 1 (a / (k : ℝ) ^ α)

/-- Definitional unfolding of `polyStepsize`. -/
theorem polyStepsize_def (a α : ℝ) (k : ℕ) :
    polyStepsize a α k = if k = 0 then 1 else min 1 (a / (k : ℝ) ^ α) :=
  rfl

/-- At `k = 0`, `polyStepsize a α 0` equals `1`. -/
@[simp]
theorem polyStepsize_zero (a α : ℝ) : polyStepsize a α 0 = 1 :=
  rfl

/-- At `k + 1`, `polyStepsize a α (k + 1)` equals `min 1 (a / ((k + 1 : ℕ) : ℝ) ^ α)`. -/
theorem polyStepsize_succ (a α : ℝ) (k : ℕ) :
    polyStepsize a α (k + 1) = min 1 (a / ((k + 1 : ℕ) : ℝ) ^ α) :=
  rfl

/-- Every term of `polyStepsize a α` is strictly positive when `0 < a`. -/
theorem polyStepsize_pos {a α : ℝ} (ha : 0 < a) (k : ℕ) : 0 < polyStepsize a α k := by
  rw [polyStepsize_def]
  split_ifs with hk
  · exact zero_lt_one
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    exact lt_min zero_lt_one (div_pos ha (Real.rpow_pos_of_pos hkpos α))

/-- Every term of `polyStepsize a α` is at most `1`. -/
theorem polyStepsize_le_one (a α : ℝ) (k : ℕ) : polyStepsize a α k ≤ 1 := by
  rw [polyStepsize_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- For `k < ⌈a ^ α⁻¹⌉₊`, `polyStepsize a α k` equals `1`. -/
theorem polyStepsize_eq_one_of_lt {a α : ℝ} (ha : 0 < a) (hα : 0 < α) {k : ℕ}
    (hk : k < ⌈a ^ α⁻¹⌉₊) : polyStepsize a α k = 1 := by
  rw [polyStepsize_def]
  split_ifs with hk0
  · rfl
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hlt : (k : ℝ) < a ^ α⁻¹ := Nat.lt_ceil.mp hk
    have hpow : (k : ℝ) ^ α ≤ a := by
      calc
        (k : ℝ) ^ α ≤ (a ^ α⁻¹) ^ α := Real.rpow_le_rpow hkpos.le hlt.le hα.le
        _ = a ^ (α⁻¹ * α) := (Real.rpow_mul ha.le _ _).symm
        _ = a := by rw [inv_mul_cancel₀ hα.ne', Real.rpow_one]
    exact min_eq_left ((one_le_div (Real.rpow_pos_of_pos hkpos α)).mpr hpow)

/-- For `⌈a ^ α⁻¹⌉₊ ≤ k` and `1 ≤ k`, `polyStepsize a α k` equals `a / (k : ℝ) ^ α`. -/
theorem polyStepsize_eq_div_of_ge {a α : ℝ} (ha : 0 < a) (hα : 0 < α) {k : ℕ}
    (hkN : ⌈a ^ α⁻¹⌉₊ ≤ k) (hk1 : 1 ≤ k) : polyStepsize a α k = a / (k : ℝ) ^ α := by
  rw [polyStepsize_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : a ^ α⁻¹ ≤ (k : ℝ) := Nat.ceil_le.mp hkN
  have hpow : a ≤ (k : ℝ) ^ α := by
    calc
      a = a ^ (α⁻¹ * α) := by rw [inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ = (a ^ α⁻¹) ^ α := Real.rpow_mul ha.le _ _
      _ ≤ (k : ℝ) ^ α := Real.rpow_le_rpow (Real.rpow_nonneg ha.le _) hle hα.le
  exact min_eq_right ((div_le_one (Real.rpow_pos_of_pos hkpos α)).mpr hpow)

end StepsizeDef

section IntegralComparison

private lemma one_le_ceil_rpow_inv {a α : ℝ} (ha : 0 < a) : 1 ≤ ⌈a ^ α⁻¹⌉₊ :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos ha _)

private lemma integral_le_sum_Icc_of_antitoneOn {f : ℝ → ℝ} {A B : ℕ} (hAB : A ≤ B)
    (hf : AntitoneOn f (Set.Icc (A : ℝ) ((B + 1 : ℕ) : ℝ))) :
    (∫ t in (A : ℝ)..((B + 1 : ℕ) : ℝ), f t) ≤ ∑ k ∈ Finset.Icc A B, f k := by
  have hint : ∀ k ∈ Set.Ico A (B + 1),
      IntervalIntegrable f MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    rw [Set.mem_Ico] at hk
    refine (hf.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)]
    exact Set.Icc_subset_Icc (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
  have hIcc : Finset.Icc A B = Finset.Ico A (B + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, ← intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.le_succ_of_le hAB) hint]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hmono : (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t) ≤
      ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), f k := by
    refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ k)
      (hint k (Set.mem_Ico.mpr hk)) intervalIntegrable_const fun t ht ↦ ?_
    refine hf ?_ ?_ ht.1
    · exact ⟨by exact_mod_cast hk.1, by exact_mod_cast le_trans (Nat.le_succ k) hk.2⟩
    · exact ⟨le_trans (by exact_mod_cast hk.1) ht.1,
        le_trans ht.2 (by exact_mod_cast hk.2)⟩
  have hconst : (∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), f k) = f k := by
    push_cast
    exact integral_const_on_unit_interval
  exact hmono.trans_eq hconst

private lemma sum_Icc_succ_le_integral_of_antitoneOn {f : ℝ → ℝ} {A B : ℕ} (hAB : A ≤ B)
    (hf : AntitoneOn f (Set.Icc (A : ℝ) (B : ℝ))) :
    (∑ k ∈ Finset.Icc (A + 1) B, f k) ≤ ∫ t in (A : ℝ)..(B : ℝ), f t := by
  have hint : ∀ k ∈ Set.Ico A B,
      IntervalIntegrable f MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    rw [Set.mem_Ico] at hk
    refine (hf.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)]
    exact Set.Icc_subset_Icc (by exact_mod_cast hk.1) (by exact_mod_cast hk.2)
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico hAB hint]
  have hsum : (∑ k ∈ Finset.Icc (A + 1) B, f k) = ∑ k ∈ Finset.Ico A B, f (k + 1 : ℕ) := by
    have himg : Finset.Icc (A + 1) B = (Finset.Ico A B).image (· + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨hm1, hm2⟩
        refine ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
  rw [hsum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hconst : f (k + 1 : ℕ) = ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), f (k + 1 : ℕ) := by
    push_cast
    exact integral_const_on_unit_interval.symm
  rw [hconst]
  refine intervalIntegral.integral_mono_on (by exact_mod_cast Nat.le_succ k)
    intervalIntegrable_const (hint k (Set.mem_Ico.mpr hk)) fun t ht ↦ ?_
  refine hf ?_ ?_ ht.2
  · exact ⟨le_trans (by exact_mod_cast hk.1) ht.1,
      le_trans ht.2 (by exact_mod_cast hk.2)⟩
  · exact ⟨by exact_mod_cast le_trans hk.1 (Nat.le_succ k), by exact_mod_cast hk.2⟩

private lemma antitoneOn_const_mul_rpow_neg {c p : ℝ} (hc : 0 ≤ c) (hp : 0 < p) :
    AntitoneOn (fun t : ℝ ↦ c * t ^ (-p)) (Set.Ioi 0) := by
  intro x hx y hy hxy
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) hc

private lemma integral_const_mul_rpow_neg_of_ne_one {c p x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hp : p ≠ 1) :
    (∫ t in x..y, c * t ^ (-p)) = (c / (1 - p)) * (y ^ (1 - p) - x ^ (1 - p)) := by
  rw [intervalIntegral.integral_const_mul]
  have h0 : (0 : ℝ) ∉ Set.uIcc x y := by
    rw [Set.uIcc_of_le hxy]
    exact fun h ↦ not_lt_of_ge h.1 hx
  rw [integral_rpow (Or.inr ⟨fun h ↦ hp (neg_inj.mp h), h0⟩)]
  have h1p : -p + 1 = 1 - p := by ring
  rw [h1p]
  ring

private lemma integral_const_mul_rpow_neg_one {c x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∫ t in x..y, c * t ^ (-(1 : ℝ))) = c * Real.log (y / x) := by
  rw [intervalIntegral.integral_const_mul]
  have hfun : (fun t : ℝ ↦ t ^ (-(1 : ℝ))) = fun t : ℝ ↦ t⁻¹ := by
    ext t
    exact Real.rpow_neg_one t
  rw [hfun, integral_inv_of_pos hx hy]

private lemma sum_polyStepsize_split {a α : ℝ} (ha : 0 < a) (hα : 0 < α) {K : ℕ}
    (hK : ⌈a ^ α⁻¹⌉₊ ≤ K) :
    (∑ k ∈ Finset.range (K + 1), polyStepsize a α k) =
      (⌈a ^ α⁻¹⌉₊ : ℝ) + ∑ k ∈ Finset.Icc ⌈a ^ α⁻¹⌉₊ K, a * (k : ℝ) ^ (-α) := by
  set N := ⌈a ^ α⁻¹⌉₊
  have hN1 : 1 ≤ N := one_le_ceil_rpow_inv ha
  have hrange : Finset.range (K + 1) = Finset.range N ∪ Finset.Icc N K := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range N) (Finset.Icc N K) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2
    omega
  rw [hrange, Finset.sum_union hdisj]
  have hleft : (∑ k ∈ Finset.range N, polyStepsize a α k) = (N : ℝ) := by
    have h1 : ∀ k ∈ Finset.range N, polyStepsize a α k = 1 :=
      fun k hk ↦ polyStepsize_eq_one_of_lt ha hα (Finset.mem_range.mp hk)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hright : (∑ k ∈ Finset.Icc N K, polyStepsize a α k) =
      ∑ k ∈ Finset.Icc N K, a * (k : ℝ) ^ (-α) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [polyStepsize_eq_div_of_ge ha hα hk.1 (le_trans hN1 hk.1), div_eq_mul_inv,
      Real.rpow_neg (Nat.cast_nonneg k)]
  rw [hleft, hright]

private lemma sum_polyStepsize_sq_split {a α : ℝ} (ha : 0 < a) (hα : 0 < α) {K : ℕ}
    (hK : ⌈a ^ α⁻¹⌉₊ ≤ K) :
    (∑ k ∈ Finset.range (K + 1), (polyStepsize a α k) ^ 2) =
      (⌈a ^ α⁻¹⌉₊ : ℝ) + a ^ 2 / (⌈a ^ α⁻¹⌉₊ : ℝ) ^ (2 * α) +
        ∑ k ∈ Finset.Icc (⌈a ^ α⁻¹⌉₊ + 1) K, a ^ 2 * (k : ℝ) ^ (-(2 * α)) := by
  set N := ⌈a ^ α⁻¹⌉₊
  have hN1 : 1 ≤ N := one_le_ceil_rpow_inv ha
  have hrange : Finset.range (K + 1) = Finset.range N ∪ Finset.Icc N K := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range N) (Finset.Icc N K) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2
    omega
  rw [hrange, Finset.sum_union hdisj]
  have hleft : (∑ k ∈ Finset.range N, (polyStepsize a α k) ^ 2) = (N : ℝ) := by
    have h1 : ∀ k ∈ Finset.range N, (polyStepsize a α k) ^ 2 = 1 := by
      intro k hk
      rw [polyStepsize_eq_one_of_lt ha hα (Finset.mem_range.mp hk), one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hIcc : Finset.Icc N K = insert N (Finset.Icc (N + 1) K) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : N ∉ Finset.Icc (N + 1) K := by
    simp only [Finset.mem_Icc]
    omega
  rw [hleft, hIcc, Finset.sum_insert hnotmem]
  have hNterm : (polyStepsize a α N) ^ 2 = a ^ 2 / (N : ℝ) ^ (2 * α) := by
    rw [polyStepsize_eq_div_of_ge ha hα le_rfl hN1, div_pow, ← Real.rpow_natCast ((N : ℝ) ^ α) 2,
      ← Real.rpow_mul (Nat.cast_nonneg N)]
    push_cast
    rw [mul_comm α 2]
  have htail : (∑ k ∈ Finset.Icc (N + 1) K, (polyStepsize a α k) ^ 2) =
      ∑ k ∈ Finset.Icc (N + 1) K, a ^ 2 * (k : ℝ) ^ (-(2 * α)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [polyStepsize_eq_div_of_ge ha hα (by omega) (by omega), div_pow, div_eq_mul_inv,
      ← Real.rpow_natCast ((k : ℝ) ^ α) 2, ← Real.rpow_mul (Nat.cast_nonneg k),
      ← Real.rpow_neg (Nat.cast_nonneg k)]
    push_cast
    rw [mul_comm α 2]
  rw [hNterm, htail]
  ring

end IntegralComparison

section Lemma1

/-- Lemma `th:boundsforgamma` `(i)`: lower bound on $\sum_{k=0}^K \gamma^k$ when $\alpha \ne 1$. -/
theorem sum_polyStepsize_ge_of_ne_one {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα1 : α ≠ 1)
    {K : ℕ} (hK : ⌈a ^ α⁻¹⌉₊ ≤ K) :
    (⌈a ^ α⁻¹⌉₊ : ℝ) + (a / (1 - α)) *
      (((K + 1 : ℕ) : ℝ) ^ (1 - α) - (⌈a ^ α⁻¹⌉₊ : ℝ) ^ (1 - α)) ≤
      ∑ k ∈ Finset.range (K + 1), polyStepsize a α k := by
  set N := ⌈a ^ α⁻¹⌉₊
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (one_le_ceil_rpow_inv ha)
  have hanti : AntitoneOn (fun t : ℝ ↦ a * t ^ (-α))
      (Set.Icc (N : ℝ) ((K + 1 : ℕ) : ℝ)) :=
    (antitoneOn_const_mul_rpow_neg ha.le hα0).mono (fun _ ht ↦ lt_of_lt_of_le hNpos ht.1)
  have hint : (∫ t in (N : ℝ)..((K + 1 : ℕ) : ℝ), a * t ^ (-α)) =
      (a / (1 - α)) * (((K + 1 : ℕ) : ℝ) ^ (1 - α) - (N : ℝ) ^ (1 - α)) :=
    integral_const_mul_rpow_neg_of_ne_one hNpos (by exact_mod_cast Nat.le_succ_of_le hK) hα1
  rw [sum_polyStepsize_split ha hα0 hK]
  linarith [integral_le_sum_Icc_of_antitoneOn hK hanti]

/-- Lemma `th:boundsforgamma` `(ii)`: lower bound on $\sum_{k=0}^K \gamma^k$ when $\alpha = 1$. -/
theorem sum_polyStepsize_ge_of_eq_one {a : ℝ} (ha : 0 < a) {K : ℕ} (hK : ⌈a⌉₊ ≤ K) :
    (⌈a⌉₊ : ℝ) + Real.log ((((K + 1 : ℕ) : ℝ) / (⌈a⌉₊ : ℝ)) ^ a) ≤
      ∑ k ∈ Finset.range (K + 1), polyStepsize a 1 k := by
  have hK' : ⌈a ^ (1 : ℝ)⁻¹⌉₊ ≤ K := by simpa using hK
  set N := ⌈a⌉₊
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr ha)
  have hK1pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  have hanti : AntitoneOn (fun t : ℝ ↦ a * t ^ (-(1 : ℝ)))
      (Set.Icc (N : ℝ) ((K + 1 : ℕ) : ℝ)) :=
    (antitoneOn_const_mul_rpow_neg ha.le zero_lt_one).mono (fun _ ht ↦ lt_of_lt_of_le hNpos ht.1)
  have hint : (∫ t in (N : ℝ)..((K + 1 : ℕ) : ℝ), a * t ^ (-(1 : ℝ))) =
      Real.log ((((K + 1 : ℕ) : ℝ) / (N : ℝ)) ^ a) := by
    rw [integral_const_mul_rpow_neg_one hNpos hK1pos, Real.log_rpow (div_pos hK1pos hNpos)]
  have hsplit : (∑ k ∈ Finset.range (K + 1), polyStepsize a 1 k) =
      (N : ℝ) + ∑ k ∈ Finset.Icc N K, a * (k : ℝ) ^ (-(1 : ℝ)) := by
    simpa [N] using sum_polyStepsize_split ha zero_lt_one hK'
  rw [hsplit]
  linarith [integral_le_sum_Icc_of_antitoneOn hK hanti]

/-- Lemma `th:boundsforgamma` `(iii)`: upper bound on $\sum_{k=0}^K (\gamma^k)^2$ when
$\alpha \ne 1/2$. -/
theorem sum_polyStepsize_sq_le_of_ne_half {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α)
    (hαh : α ≠ 1 / 2) {K : ℕ} (hK : ⌈a ^ α⁻¹⌉₊ ≤ K) :
    (∑ k ∈ Finset.range (K + 1), (polyStepsize a α k) ^ 2) ≤
      (⌈a ^ α⁻¹⌉₊ : ℝ) + a ^ 2 / (⌈a ^ α⁻¹⌉₊ : ℝ) ^ (2 * α) +
        (a ^ 2 / (1 - 2 * α)) * ((K : ℝ) ^ (1 - 2 * α) - (⌈a ^ α⁻¹⌉₊ : ℝ) ^ (1 - 2 * α)) := by
  set N := ⌈a ^ α⁻¹⌉₊
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (one_le_ceil_rpow_inv ha)
  have hanti : AntitoneOn (fun t : ℝ ↦ a ^ 2 * t ^ (-(2 * α)))
      (Set.Icc (N : ℝ) (K : ℝ)) :=
    (antitoneOn_const_mul_rpow_neg (sq_nonneg a) (by linarith)).mono
      (fun _ ht ↦ lt_of_lt_of_le hNpos ht.1)
  have hint : (∫ t in (N : ℝ)..(K : ℝ), a ^ 2 * t ^ (-(2 * α))) =
      (a ^ 2 / (1 - 2 * α)) * ((K : ℝ) ^ (1 - 2 * α) - (N : ℝ) ^ (1 - 2 * α)) :=
    integral_const_mul_rpow_neg_of_ne_one hNpos (by exact_mod_cast hK)
      (fun h ↦ hαh (by linarith))
  rw [sum_polyStepsize_sq_split ha hα0 hK]
  linarith [sum_Icc_succ_le_integral_of_antitoneOn hK hanti]

/-- Lemma `th:boundsforgamma` `(iv)`: upper bound on $\sum_{k=0}^K (\gamma^k)^2$ when
$\alpha = 1/2$. -/
theorem sum_polyStepsize_sq_le_of_eq_half {a : ℝ} (ha : 0 < a) {K : ℕ} (hK : ⌈a ^ (2 : ℝ)⌉₊ ≤ K) :
    (∑ k ∈ Finset.range (K + 1), (polyStepsize a (1 / 2) k) ^ 2) ≤
      (⌈a ^ (2 : ℝ)⌉₊ : ℝ) + a ^ 2 / (⌈a ^ (2 : ℝ)⌉₊ : ℝ) +
        a ^ 2 * Real.log ((K : ℝ) / (⌈a ^ (2 : ℝ)⌉₊ : ℝ)) := by
  have hinv2 : ((1 / 2 : ℝ))⁻¹ = (2 : ℝ) := by norm_num
  have hK' : ⌈a ^ ((1 / 2 : ℝ))⁻¹⌉₊ ≤ K := by rwa [hinv2]
  set N := ⌈a ^ (2 : ℝ)⌉₊
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos ha 2))
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le hNpos (by exact_mod_cast hK)
  have hanti : AntitoneOn (fun t : ℝ ↦ a ^ 2 * t ^ (-(1 : ℝ)))
      (Set.Icc (N : ℝ) (K : ℝ)) :=
    (antitoneOn_const_mul_rpow_neg (sq_nonneg a) zero_lt_one).mono
      (fun _ ht ↦ lt_of_lt_of_le hNpos ht.1)
  have hint : (∫ t in (N : ℝ)..(K : ℝ), a ^ 2 * t ^ (-(1 : ℝ))) =
      a ^ 2 * Real.log ((K : ℝ) / (N : ℝ)) :=
    integral_const_mul_rpow_neg_one hNpos hKpos
  have hsplit : (∑ k ∈ Finset.range (K + 1), (polyStepsize a (1 / 2) k) ^ 2) =
      (N : ℝ) + a ^ 2 / (N : ℝ) +
        ∑ k ∈ Finset.Icc (N + 1) K, a ^ 2 * (k : ℝ) ^ (-(1 : ℝ)) := by
    have hs := sum_polyStepsize_sq_split ha (by norm_num : (0 : ℝ) < 1 / 2) hK'
    have h2h : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
    rw [hinv2, h2h, Real.rpow_one] at hs
    exact hs
  rw [hsplit]
  linarith [sum_Icc_succ_le_integral_of_antitoneOn hK hanti]

end Lemma1

section DualHalfSpecialization

private lemma ceil_half_inv_half : ⌈((1 / 2 : ℝ) ^ ((1 / 2 : ℝ))⁻¹)⌉₊ = 1 := by
  have hval : (1 / 2 : ℝ) ^ ((1 / 2 : ℝ))⁻¹ = 1 / 4 := by
    have hinv : ((1 / 2 : ℝ))⁻¹ = (2 : ℝ) := by norm_num
    rw [hinv]
    norm_num
  rw [hval, Nat.ceil_eq_iff (by norm_num)]
  norm_num

private lemma ceil_half_sq : ⌈((1 / 2 : ℝ) ^ (2 : ℝ))⌉₊ = 1 := by
  have hval : (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 := by norm_num
  rw [hval, Nat.ceil_eq_iff (by norm_num)]
  norm_num

/-- Dual subproblem inner-loop lower bound (`eq: dual error inner`) for $a = 1/2$, $\alpha = 1/2$:
$\sum_{j=0}^k \gamma^j \ge k^{1/2}$ for $k \ge 1$. -/
theorem sum_polyStepsize_half_ge {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ ((1 : ℝ) / 2) ≤ ∑ j ∈ Finset.range (k + 1), polyStepsize (1 / 2) (1 / 2) j := by
  have hkN : ⌈((1 / 2 : ℝ) ^ ((1 / 2 : ℝ))⁻¹)⌉₊ ≤ k := by rwa [ceil_half_inv_half]
  have h := sum_polyStepsize_ge_of_ne_one (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≠ 1) hkN
  rw [ceil_half_inv_half] at h
  norm_num at h
  have hmono : (k : ℝ) ^ ((1 : ℝ) / 2) ≤ ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) (by norm_num)
  linarith

/-- Dual subproblem inner-loop upper bound (`eq: dual error inner`) for $a = 1/2$, $\alpha = 1/2$:
$\sum_{j=0}^k (\gamma^j)^2 \le \frac{5}{4} + \frac{1}{4\eta} k^\eta$ for $k \ge 1$ and $\eta > 0$.
-/
theorem sum_polyStepsize_half_sq_le {k : ℕ} (hk : 1 ≤ k) {η : ℝ} (hη : 0 < η) :
    (∑ j ∈ Finset.range (k + 1), (polyStepsize (1 / 2) (1 / 2) j) ^ 2) ≤
      5 / 4 + (1 / (4 * η)) * (k : ℝ) ^ η := by
  have hkN : ⌈((1 / 2 : ℝ) ^ (2 : ℝ))⌉₊ ≤ k := by rwa [ceil_half_sq]
  have h := sum_polyStepsize_sq_le_of_eq_half (by norm_num : (0 : ℝ) < 1 / 2) hkN
  rw [ceil_half_sq] at h
  norm_num at h
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog : Real.log (k : ℝ) ≤ (1 / η) * (k : ℝ) ^ η := by
    have h1 : η * Real.log (k : ℝ) = Real.log ((k : ℝ) ^ η) :=
      (Real.log_rpow hkpos η).symm
    have h2 : Real.log ((k : ℝ) ^ η) ≤ (k : ℝ) ^ η - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hkpos η)
    have h3 : η * Real.log (k : ℝ) ≤ (k : ℝ) ^ η := by linarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hη]
    exact h3
  have hmul : (1 / 4 : ℝ) * Real.log (k : ℝ) ≤ (1 / (4 * η)) * (k : ℝ) ^ η := by
    calc
      (1 / 4 : ℝ) * Real.log (k : ℝ) ≤ (1 / 4 : ℝ) * ((1 / η) * (k : ℝ) ^ η) := by
        gcongr
      _ = (1 / (4 * η)) * (k : ℝ) ^ η := by ring
  linarith

end DualHalfSpecialization

section Proposition4

private lemma tendsto_natCast_add_one_atTop :
    Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

private lemma tendsto_natCast_rpow_neg_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (-p)) atTop (nhds 0) := by
  have h1 : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun K : ℕ ↦ ((K : ℝ) ^ p)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp h1
  refine h2.congr fun K ↦ ?_
  exact (Real.rpow_neg (Nat.cast_nonneg K) p).symm

/-- Proposition `th: sequence complies with theorem` `(i)`: for $a > 0$ and $\alpha \in (0, 1]$,
$\sum_{k=0}^K \gamma^k \to +\infty$ as $K \to +\infty$. -/
theorem tendsto_sum_polyStepsize_atTop {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (fun K ↦ ∑ k ∈ Finset.range (K + 1), polyStepsize a α k) atTop atTop := by
  rcases eq_or_lt_of_le hα1 with rfl | hαlt
  · set N := ⌈a⌉₊
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr ha)
    have hlim : Tendsto (fun K : ℕ ↦
        (N : ℝ) + Real.log ((((K + 1 : ℕ) : ℝ) / (N : ℝ)) ^ a)) atTop atTop := by
      have hdiv : Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) / (N : ℝ)) atTop atTop :=
        Tendsto.atTop_div_const hNpos tendsto_natCast_add_one_atTop
      have hpow : Tendsto (fun K : ℕ ↦ (((K + 1 : ℕ) : ℝ) / (N : ℝ)) ^ a) atTop atTop :=
        (tendsto_rpow_atTop ha).comp hdiv
      exact tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.comp hpow)
    refine tendsto_atTop_mono' atTop ?_ hlim
    filter_upwards [eventually_ge_atTop N] with K hK
    exact sum_polyStepsize_ge_of_eq_one ha hK
  · set N := ⌈a ^ α⁻¹⌉₊
    have h1α : 0 < 1 - α := sub_pos.mpr hαlt
    have hcpos : 0 < a / (1 - α) := div_pos ha h1α
    have hlim : Tendsto (fun K : ℕ ↦ (N : ℝ) + (a / (1 - α)) *
        (((K + 1 : ℕ) : ℝ) ^ (1 - α) - (N : ℝ) ^ (1 - α))) atTop atTop := by
      have hpow : Tendsto (fun K : ℕ ↦ ((K + 1 : ℕ) : ℝ) ^ (1 - α)) atTop atTop :=
        (tendsto_rpow_atTop h1α).comp tendsto_natCast_add_one_atTop
      have hsub : Tendsto (fun K : ℕ ↦
          ((K + 1 : ℕ) : ℝ) ^ (1 - α) - (N : ℝ) ^ (1 - α)) atTop atTop :=
        hpow.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.add_atTop (hsub.const_mul_atTop hcpos)
    refine tendsto_atTop_mono' atTop ?_ hlim
    filter_upwards [eventually_ge_atTop N] with K hK
    exact sum_polyStepsize_ge_of_ne_one ha hα0 hαlt.ne hK

/-- Proposition `th: sequence complies with theorem` `(ii)`: for $a > 0$ and $\alpha \in (0, 1]$,
$(\sum_{k=0}^K (\gamma^k)^2) / (\sum_{k=0}^K \gamma^k) \to 0$ as $K \to +\infty$. -/
theorem tendsto_sum_sq_div_sum_polyStepsize_zero {a α : ℝ} (ha : 0 < a) (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    Tendsto (fun K ↦ (∑ k ∈ Finset.range (K + 1), (polyStepsize a α k) ^ 2) /
      (∑ k ∈ Finset.range (K + 1), polyStepsize a α k)) atTop (nhds 0) := by
  have hnonneg : ∀ K : ℕ, 0 ≤ (∑ k ∈ Finset.range (K + 1), (polyStepsize a α k) ^ 2) /
      (∑ k ∈ Finset.range (K + 1), polyStepsize a α k) := by
    intro K
    refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    exact Finset.sum_nonneg fun k _ ↦ (polyStepsize_pos ha k).le
  rcases lt_trichotomy α (1 / 2) with hαlt | rfl | hαgt
  · set N := ⌈a ^ α⁻¹⌉₊
    have h1α : 0 < 1 - α := by linarith
    have h12α : 0 < 1 - 2 * α := by linarith
    set c₁ : ℝ := a / (1 - α)
    have hc₁ : 0 < c₁ := div_pos ha h1α
    set C₀ : ℝ := (N : ℝ) + a ^ 2 / (N : ℝ) ^ (2 * α) -
      (a ^ 2 / (1 - 2 * α)) * (N : ℝ) ^ (1 - 2 * α)
    set C₁ : ℝ := a ^ 2 / (1 - 2 * α)
    have hC₁ : 0 ≤ C₁ := div_nonneg (sq_nonneg a) h12α.le
    have hK₀ : ∃ K₀ : ℕ, N ≤ K₀ ∧ ∀ K ≥ K₀,
        (c₁ / 2) * (K : ℝ) ^ (1 - α) ≤
          (N : ℝ) + c₁ * (((K + 1 : ℕ) : ℝ) ^ (1 - α) - (N : ℝ) ^ (1 - α)) := by
      have hpow : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (1 - α)) atTop atTop :=
        (tendsto_rpow_atTop h1α).comp tendsto_natCast_atTop_atTop
      obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
        (hpow.eventually_ge_atTop (2 * (N : ℝ) ^ (1 - α)))
      refine ⟨max N K₁, le_max_left _ _, fun K hK ↦ ?_⟩
      have h1 : 2 * (N : ℝ) ^ (1 - α) ≤ (K : ℝ) ^ (1 - α) := hK₁ K (le_of_max_le_right hK)
      have h2 : (K : ℝ) ^ (1 - α) ≤ ((K + 1 : ℕ) : ℝ) ^ (1 - α) :=
        Real.rpow_le_rpow (Nat.cast_nonneg K) (by push_cast; linarith) h1α.le
      have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    obtain ⟨K₀, hNK₀, hSlower⟩ := hK₀
    have hupper : Tendsto (fun K : ℕ ↦
        (C₀ / (c₁ / 2)) * (K : ℝ) ^ (-(1 - α)) + (C₁ / (c₁ / 2)) * (K : ℝ) ^ (-α))
        atTop (nhds 0) := by
      have hlim1 : Tendsto (fun K : ℕ ↦ (C₀ / (c₁ / 2)) * (K : ℝ) ^ (-(1 - α)))
          atTop (nhds 0) := by
        simpa using (tendsto_natCast_rpow_neg_zero h1α).const_mul (C₀ / (c₁ / 2))
      have hlim2 : Tendsto (fun K : ℕ ↦ (C₁ / (c₁ / 2)) * (K : ℝ) ^ (-α))
          atTop (nhds 0) := by
        simpa using (tendsto_natCast_rpow_neg_zero hα0).const_mul (C₁ / (c₁ / 2))
      simpa using hlim1.add hlim2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall hnonneg) ?_
    filter_upwards [eventually_ge_atTop (max K₀ 1)] with K hK
    have hK_K₀ : K₀ ≤ K := le_of_max_le_left hK
    have hK_1 : 1 ≤ K := le_of_max_le_right hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_1
    have hNK : N ≤ K := le_trans hNK₀ hK_K₀
    have hQ : (∑ k ∈ Finset.range (K + 1), (polyStepsize a α k) ^ 2) ≤
        C₀ + C₁ * (K : ℝ) ^ (1 - 2 * α) := by
      have h := sum_polyStepsize_sq_le_of_ne_half ha hα0 hαlt.ne hNK
      dsimp only [C₀, C₁, N] at h ⊢
      linarith
    have hS : (c₁ / 2) * (K : ℝ) ^ (1 - α) ≤
        ∑ k ∈ Finset.range (K + 1), polyStepsize a α k :=
      (hSlower K hK_K₀).trans (sum_polyStepsize_ge_of_ne_one ha hα0 (by linarith) hNK)
    have hdenpos : 0 < (c₁ / 2) * (K : ℝ) ^ (1 - α) :=
      mul_pos (half_pos hc₁) (Real.rpow_pos_of_pos hKpos _)
    have hnum0 : 0 ≤ C₀ + C₁ * (K : ℝ) ^ (1 - 2 * α) :=
      le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hQ
    have hdiv : (∑ k ∈ Finset.range (K + 1), (polyStepsize a α k) ^ 2) /
        (∑ k ∈ Finset.range (K + 1), polyStepsize a α k) ≤
        (C₀ + C₁ * (K : ℝ) ^ (1 - 2 * α)) / ((c₁ / 2) * (K : ℝ) ^ (1 - α)) :=
      div_le_div₀ hnum0 hQ hdenpos hS
    refine hdiv.trans_eq ?_
    have h1 : ((K : ℝ) ^ (1 - α))⁻¹ = (K : ℝ) ^ (-(1 - α)) :=
      (Real.rpow_neg hKpos.le _).symm
    have h2 : (K : ℝ) ^ (1 - 2 * α) * ((K : ℝ) ^ (1 - α))⁻¹ = (K : ℝ) ^ (-α) := by
      rw [h1, ← Real.rpow_add hKpos]
      congr 1
      ring
    calc
      (C₀ + C₁ * (K : ℝ) ^ (1 - 2 * α)) / ((c₁ / 2) * (K : ℝ) ^ (1 - α)) =
          (C₀ / (c₁ / 2)) * ((K : ℝ) ^ (1 - α))⁻¹ +
            (C₁ / (c₁ / 2)) * ((K : ℝ) ^ (1 - 2 * α) * ((K : ℝ) ^ (1 - α))⁻¹) := by
        field_simp
      _ = (C₀ / (c₁ / 2)) * (K : ℝ) ^ (-(1 - α)) + (C₁ / (c₁ / 2)) * (K : ℝ) ^ (-α) := by
        rw [h2, h1]
  · set N := ⌈a ^ (2 : ℝ)⌉₊
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr
      (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos ha 2))
    set C₀ : ℝ := (N : ℝ) + a ^ 2 / (N : ℝ)
    set C₁ : ℝ := 4 * a ^ 2 / (N : ℝ) ^ ((1 : ℝ) / 4)
    have hK₀ : ∃ K₀ : ℕ, N ≤ K₀ ∧ ∀ K ≥ K₀,
        a * (K : ℝ) ^ ((1 : ℝ) / 2) ≤
          (N : ℝ) + (a / (1 - (1 / 2 : ℝ))) *
            (((K + 1 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) - (N : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
      have hpow : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ ((1 : ℝ) / 2)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp
        (hpow.eventually_ge_atTop (2 * (N : ℝ) ^ ((1 : ℝ) / 2)))
      refine ⟨max N K₁, le_max_left _ _, fun K hK ↦ ?_⟩
      have h1 : 2 * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (K : ℝ) ^ ((1 : ℝ) / 2) :=
        hK₁ K (le_of_max_le_right hK)
      have h2 : (K : ℝ) ^ ((1 : ℝ) / 2) ≤ ((K + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg K) (by push_cast; linarith) (by norm_num)
      have h1h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h1h]
      have hdiv : a / ((1 : ℝ) / 2) = 2 * a := by ring
      rw [hdiv]
      nlinarith
    obtain ⟨K₀, hNK₀, hSlower⟩ := hK₀
    have hupper : Tendsto (fun K : ℕ ↦
        (C₀ / a) * (K : ℝ) ^ (-((1 : ℝ) / 2)) + (C₁ / a) * (K : ℝ) ^ (-((1 : ℝ) / 4)))
        atTop (nhds 0) := by
      have hlim1 : Tendsto (fun K : ℕ ↦ (C₀ / a) * (K : ℝ) ^ (-((1 : ℝ) / 2)))
          atTop (nhds 0) := by
        simpa using (tendsto_natCast_rpow_neg_zero (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
          (C₀ / a)
      have hlim2 : Tendsto (fun K : ℕ ↦ (C₁ / a) * (K : ℝ) ^ (-((1 : ℝ) / 4)))
          atTop (nhds 0) := by
        simpa using (tendsto_natCast_rpow_neg_zero (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
          (C₁ / a)
      simpa using hlim1.add hlim2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall hnonneg) ?_
    filter_upwards [eventually_ge_atTop (max K₀ 1)] with K hK
    have hK_K₀ : K₀ ≤ K := le_of_max_le_left hK
    have hK_1 : 1 ≤ K := le_of_max_le_right hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_1
    have hNK : N ≤ K := le_trans hNK₀ hK_K₀
    have hinv2 : ((1 / 2 : ℝ))⁻¹ = (2 : ℝ) := by norm_num
    have hNK' : ⌈a ^ ((1 / 2 : ℝ))⁻¹⌉₊ ≤ K := by rwa [hinv2]
    have hlog : Real.log ((K : ℝ) / (N : ℝ)) ≤
        4 * ((K : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) ^ ((1 : ℝ) / 4)) := by
      have hqpos : 0 < (K : ℝ) / (N : ℝ) := div_pos hKpos hNpos
      have h1 : ((1 : ℝ) / 4) * Real.log ((K : ℝ) / (N : ℝ)) =
          Real.log (((K : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / 4)) :=
        (Real.log_rpow hqpos _).symm
      have h2 : Real.log (((K : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / 4)) ≤
          ((K : ℝ) / (N : ℝ)) ^ ((1 : ℝ) / 4) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hqpos _)
      rw [Real.div_rpow hKpos.le hNpos.le] at h1 h2
      linarith
    have hQ : (∑ k ∈ Finset.range (K + 1), (polyStepsize a (1 / 2) k) ^ 2) ≤
        C₀ + C₁ * (K : ℝ) ^ ((1 : ℝ) / 4) := by
      have h := sum_polyStepsize_sq_le_of_eq_half ha hNK
      have hsq : a ^ 2 * Real.log ((K : ℝ) / (N : ℝ)) ≤
          C₁ * (K : ℝ) ^ ((1 : ℝ) / 4) := by
        calc
          a ^ 2 * Real.log ((K : ℝ) / (N : ℝ)) ≤
              a ^ 2 * (4 * ((K : ℝ) ^ ((1 : ℝ) / 4) / (N : ℝ) ^ ((1 : ℝ) / 4))) := by
            gcongr
          _ = C₁ * (K : ℝ) ^ ((1 : ℝ) / 4) := by
            dsimp only [C₁]
            ring
      dsimp only [C₀, N] at h ⊢
      linarith
    have hS : a * (K : ℝ) ^ ((1 : ℝ) / 2) ≤
        ∑ k ∈ Finset.range (K + 1), polyStepsize a (1 / 2) k := by
      have h := sum_polyStepsize_ge_of_ne_one ha (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≠ 1) hNK'
      rw [hinv2] at h
      exact (hSlower K hK_K₀).trans h
    have hdenpos : 0 < a * (K : ℝ) ^ ((1 : ℝ) / 2) :=
      mul_pos ha (Real.rpow_pos_of_pos hKpos _)
    have hnum0 : 0 ≤ C₀ + C₁ * (K : ℝ) ^ ((1 : ℝ) / 4) :=
      le_trans (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hQ
    have hdiv : (∑ k ∈ Finset.range (K + 1), (polyStepsize a (1 / 2) k) ^ 2) /
        (∑ k ∈ Finset.range (K + 1), polyStepsize a (1 / 2) k) ≤
        (C₀ + C₁ * (K : ℝ) ^ ((1 : ℝ) / 4)) / (a * (K : ℝ) ^ ((1 : ℝ) / 2)) :=
      div_le_div₀ hnum0 hQ hdenpos hS
    refine hdiv.trans_eq ?_
    have h1 : ((K : ℝ) ^ ((1 : ℝ) / 2))⁻¹ = (K : ℝ) ^ (-((1 : ℝ) / 2)) :=
      (Real.rpow_neg hKpos.le _).symm
    have h2 : (K : ℝ) ^ ((1 : ℝ) / 4) * ((K : ℝ) ^ ((1 : ℝ) / 2))⁻¹ =
        (K : ℝ) ^ (-((1 : ℝ) / 4)) := by
      rw [h1, ← Real.rpow_add hKpos]
      congr 1
      norm_num
    calc
      (C₀ + C₁ * (K : ℝ) ^ ((1 : ℝ) / 4)) / (a * (K : ℝ) ^ ((1 : ℝ) / 2)) =
          (C₀ / a) * ((K : ℝ) ^ ((1 : ℝ) / 2))⁻¹ +
            (C₁ / a) * ((K : ℝ) ^ ((1 : ℝ) / 4) * ((K : ℝ) ^ ((1 : ℝ) / 2))⁻¹) := by
        field_simp
      _ = (C₀ / a) * (K : ℝ) ^ (-((1 : ℝ) / 2)) + (C₁ / a) * (K : ℝ) ^ (-((1 : ℝ) / 4)) := by
        rw [h2, h1]
  · set N := ⌈a ^ α⁻¹⌉₊
    have h12α : 1 - 2 * α < 0 := by linarith
    set C : ℝ := (N : ℝ) + a ^ 2 / (N : ℝ) ^ (2 * α) -
      (a ^ 2 / (1 - 2 * α)) * (N : ℝ) ^ (1 - 2 * α)
    have hupper : Tendsto (fun K : ℕ ↦
        C / (∑ k ∈ Finset.range (K + 1), polyStepsize a α k)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sum_polyStepsize_atTop ha hα0 hα1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall hnonneg) ?_
    filter_upwards [eventually_ge_atTop N] with K hK
    have hQ : (∑ k ∈ Finset.range (K + 1), (polyStepsize a α k) ^ 2) ≤ C := by
      have h := sum_polyStepsize_sq_le_of_ne_half ha hα0 hαgt.ne' hK
      have hneg : a ^ 2 / (1 - 2 * α) < 0 := div_neg_of_pos_of_neg (sq_pos_of_pos ha) h12α
      have hpow0 : 0 ≤ (K : ℝ) ^ (1 - 2 * α) := Real.rpow_nonneg (Nat.cast_nonneg K) _
      have hterm : (a ^ 2 / (1 - 2 * α)) * (K : ℝ) ^ (1 - 2 * α) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg.le hpow0
      dsimp only [C, N] at h ⊢
      linarith
    have hSpos : 0 < ∑ k ∈ Finset.range (K + 1), polyStepsize a α k :=
      Finset.sum_pos (fun k _ ↦ polyStepsize_pos ha k) Finset.nonempty_range_add_one
    exact div_le_div_of_nonneg_right hQ hSpos.le

end Proposition4

end

end Papers.arxiv_2105_13463

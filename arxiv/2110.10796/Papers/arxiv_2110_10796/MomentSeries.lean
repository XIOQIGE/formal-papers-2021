module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yoav A. Gath, "Distribution and Moments of the Error Term in the Lattice Point Counting Problem
for 3-Dimensional Cygan-Korányi Balls", arXiv:2110.10796 (v1), https://arxiv.org/abs/2110.10796.
Original paper copyright (c) 2021 Yoav A. Gath, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2110_10796/README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
public import Papers.arxiv_2110_10796.CircleArithmeticTails

import PaperLib.NumberTheory.Real.Besicovitch
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Moment Kernel $\Xi(m, \ell)$, Odd-Moment Negativity, and Squarefree Partition Identity

Formalizes the moment kernel $\Xi(m, \ell)$ (``), its truncation $\Xi(m, \ell; y)$
(``), and the closed-form moment series (``, ``) from
Sections 1, 5, and 6 of `arXiv:2110.10796v1`.

## Main declarations

* `Papers.arxiv_2110_10796.signTuples`, `momentXi`, `truncatedMomentXi`, `posCompositions`,
  `momentSeriesValue`: moment kernel $\Xi(m, \ell)$, truncated kernel $\Xi(m, \ell; y)$, and
  closed-form $j$-th moment series (``, ``, ``,
  ``).
* `Papers.arxiv_2110_10796.momentXi_one`, `exists_abs_momentXi_le`,
  `summable_norm_momentSeries`, `momentSeriesValue_one`, `momentSeriesValue_two`: vanishing at
  $\ell = 1$, upper bound, absolute convergence, and $j = 1, 2$ values (``).
* `Papers.arxiv_2110_10796.neg_one_pow_mul_momentXi_nonneg`, `momentXi_one_lt_zero_of_odd`,
  `momentSeriesValue_lt_zero_of_odd`: sign alternation and strict negativity for odd $j \ge 3$
  (`Theorem 2`, ``).
* `Papers.arxiv_2110_10796.exists_abs_truncatedMomentXi_sub_le`,
  `Papers.arxiv_2110_10796.exists_zeroSum_sqrt_momentSeries_approx`: truncation bound
  (``) and squarefree partition asymptotic (``–``).

## Source correspondence

Formalizes ``–``, ``, ``,
``–``, and `` of
`main.tex` (`arXiv:2110.10796v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_10796

/-! ### 1. Sign Tuples, Compositions, Moment Kernel $\Xi(m, \ell)$, and Moment Series -/

/-- Finite set of sign tuples $e \in \{-1, 1\}^\ell$. -/
def signTuples (ℓ : ℕ) : Finset (Fin ℓ → ℤ) :=
  Fintype.piFinset fun _ : Fin ℓ ↦ ({-1, 1} : Finset ℤ)

/-- Definitional unfolding of `signTuples`. -/
theorem signTuples_def (ℓ : ℕ) :
    signTuples ℓ = Fintype.piFinset fun _ : Fin ℓ ↦ ({-1, 1} : Finset ℤ) := by rfl

/-- Membership characterization for `signTuples ℓ`. -/
@[simp] theorem mem_signTuples_iff {ℓ : ℕ} {e : Fin ℓ → ℤ} :
    e ∈ signTuples ℓ ↔ ∀ i : Fin ℓ, e i = -1 ∨ e i = 1 := by simp [signTuples_def]

/-- The arithmetic moment kernel $\Xi(m, \ell)$ (``). -/
noncomputable def momentXi (m ℓ : ℕ) : ℝ :=
  (-1 : ℝ) ^ ℓ * (1 / (Real.sqrt 2 * Real.pi)) ^ ℓ *
    ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ) ^ ℓ) *
    ∑ e ∈ signTuples ℓ, ∑' k : Fin ℓ → ℕ,
      if ∑ i : Fin ℓ, e i * ((k i + 1 : ℕ) : ℤ) = 0 then
        ∏ i : Fin ℓ, (sumTwoSquares (m * (k i + 1) ^ 2) : ℝ) / ((k i + 1 : ℕ) : ℝ) ^ 2 else 0

/-- Definitional unfolding of `momentXi`. -/
theorem momentXi_def (m ℓ : ℕ) : momentXi m ℓ = (-1 : ℝ) ^ ℓ * (1 / (Real.sqrt 2 * Real.pi)) ^ ℓ *
    ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ) ^ ℓ) * ∑ e ∈ signTuples ℓ, ∑' k : Fin ℓ → ℕ,
      if ∑ i : Fin ℓ, e i * ((k i + 1 : ℕ) : ℤ) = 0 then
        ∏ i : Fin ℓ, (sumTwoSquares (m * (k i + 1) ^ 2) : ℝ) / ((k i + 1 : ℕ) : ℝ) ^ 2
      else 0 := by rfl

/-- The truncated moment kernel $\Xi(m, \ell; y)$ (``). -/
noncomputable def truncatedMomentXi (m ℓ : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ) ^ ℓ * (1 / (Real.sqrt 2 * Real.pi)) ^ ℓ *
    ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ) ^ ℓ) *
    ∑ e ∈ signTuples ℓ, ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.Icc 1 ⌊y⌋₊),
      if ∑ i : Fin ℓ, e i * (k i : ℤ) = 0 then
        ∏ i : Fin ℓ, (sumTwoSquares (m * k i ^ 2) : ℝ) / (k i : ℝ) ^ 2 else 0

/-- Definitional unfolding of `truncatedMomentXi`. -/
theorem truncatedMomentXi_def (m ℓ : ℕ) (y : ℝ) :
    truncatedMomentXi m ℓ y = (-1 : ℝ) ^ ℓ * (1 / (Real.sqrt 2 * Real.pi)) ^ ℓ *
      ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ) ^ ℓ) *
      ∑ e ∈ signTuples ℓ, ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.Icc 1 ⌊y⌋₊),
        if ∑ i : Fin ℓ, e i * (k i : ℤ) = 0 then
          ∏ i : Fin ℓ, (sumTwoSquares (m * k i ^ 2) : ℝ) / (k i : ℝ) ^ 2 else 0 := by rfl

/-- Positive compositions $(\ell_1, \dots, \ell_s) \in \mathbb{N}_{\ge 1}^s$ summing to $j$. -/
def posCompositions (j s : ℕ) : Finset (Fin s → ℕ) :=
  (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 j).filter (fun ℓ ↦ ∑ i : Fin s, ℓ i = j)

/-- Definitional unfolding of `posCompositions`. -/
theorem posCompositions_def (j s : ℕ) : posCompositions j s =
    (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 j).filter (fun ℓ ↦ ∑ i : Fin s, ℓ i = j) := by
  rfl

/-- Membership characterization for `posCompositions j s`. -/
@[simp] theorem mem_posCompositions_iff {j s : ℕ} {ℓ : Fin s → ℕ} :
    ℓ ∈ posCompositions j s ↔ (∀ i, 1 ≤ ℓ i) ∧ ∑ i, ℓ i = j := by
  simp only [posCompositions_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (h1 i).1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ ⟨h1 i, h2 ▸
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)⟩, h2⟩⟩

/-- Closed-form series value for the $j$-th moment (RHS of ``/``). -/
noncomputable def momentSeriesValue (j : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc 1 j, ∑ ℓ ∈ posCompositions j s,
    ((Nat.factorial j : ℝ) / ∏ i : Fin s, (Nat.factorial (ℓ i) : ℝ)) *
      ∑' m : Fin s → ℕ, if StrictMono m then ∏ i : Fin s, momentXi (m i + 1) (ℓ i) else 0

/-- Definitional unfolding of `momentSeriesValue`. -/
theorem momentSeriesValue_def (j : ℕ) :
    momentSeriesValue j = ∑ s ∈ Finset.Icc 1 j, ∑ ℓ ∈ posCompositions j s,
      ((Nat.factorial j : ℝ) / ∏ i : Fin s, (Nat.factorial (ℓ i) : ℝ)) *
        ∑' m : Fin s → ℕ,
          if StrictMono m then ∏ i : Fin s, momentXi (m i + 1) (ℓ i) else 0 := by rfl

/-! ### 2. Basic Properties, Convergence, $j = 1, 2$ Values, and Odd-$j$ Negativity -/

/-- Vanishing of `momentXi 0 ℓ` for $\ell \ge 1$. -/
theorem momentXi_zero_left (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : momentXi 0 ℓ = 0 := by
  simp [momentXi_def, zero_pow (Nat.ne_of_gt hℓ)]

/-- Vanishing of `momentXi m ℓ` when $m$ is not squarefree. -/
theorem momentXi_of_not_squarefree {m : ℕ} (hm : ¬ Squarefree m) (ℓ : ℕ) : momentXi m ℓ = 0 := by
  rw [momentXi_def, ArithmeticFunction.moebiusSq_apply_of_not_squarefree hm]; simp

private lemma truncatedMomentXi_of_not_squarefree {m : ℕ} (hm : ¬ Squarefree m) (ℓ : ℕ) (y : ℝ) :
    truncatedMomentXi m ℓ y = 0 := by
  rw [truncatedMomentXi_def, ArithmeticFunction.moebiusSq_apply_of_not_squarefree hm]; simp

/-- Vanishing of $\Xi(m, 1) = 0$. -/
theorem momentXi_one (m : ℕ) : momentXi m 1 = 0 := by
  rw [momentXi_def, Finset.sum_eq_zero (fun e he ↦ ?_), mul_zero]
  simp only [show ∀ k : Fin 1 → ℕ, ∑ i : Fin 1, e i * ((k i + 1 : ℕ) : ℤ) ≠ 0 from fun k ↦ by
    rw [Fin.sum_univ_one]; rcases mem_signTuples_iff.mp he 0 with h | h <;> rw [h] <;> omega,
    ↓reduceIte, tsum_zero]

/-- Vanishing of the truncated kernel $\Xi(m, 1; y) = 0$. -/
theorem truncatedMomentXi_one (m : ℕ) (y : ℝ) : truncatedMomentXi m 1 y = 0 := by
  rw [truncatedMomentXi_def, Finset.sum_eq_zero (fun e he ↦ Finset.sum_eq_zero fun k hk ↦ ?_),
    mul_zero]
  have hk0 : 1 ≤ k 0 := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk 0)).1
  simp only [show ∑ i : Fin 1, e i * (k i : ℤ) ≠ 0 by
    rw [Fin.sum_univ_one]; rcases mem_signTuples_iff.mp he 0 with h | h <;> rw [h] <;> omega,
    ↓reduceIte]

private lemma card_signTuples (ℓ : ℕ) : (signTuples ℓ).card = 2 ^ ℓ := by
  rw [signTuples_def, Fintype.card_piFinset_const]; rfl

private lemma summable_and_tsum_prod_pi {ℓ : ℕ} {f : Fin ℓ → ℕ → ℝ} (hf_nn : ∀ i n, 0 ≤ f i n)
    (hf_sum : ∀ i, Summable (f i)) : Summable (fun k : Fin ℓ → ℕ ↦ ∏ i : Fin ℓ, f i (k i)) ∧
      (∑' k : Fin ℓ → ℕ, ∏ i : Fin ℓ, f i (k i)) = ∏ i : Fin ℓ, ∑' n : ℕ, f i n := by
  induction ℓ with
  | zero => exact ⟨(hasSum_fintype _).summable, by rw [tsum_fintype]; simp⟩
  | succ ℓ ih =>
    obtain ⟨hs, ht⟩ := ih (fun i ↦ hf_nn i.succ) (fun i ↦ hf_sum i.succ)
    let e := Fin.consEquiv (fun _ : Fin (ℓ + 1) ↦ ℕ)
    have hc : ((fun k ↦ ∏ i, f i (k i)) ∘ e) = fun p ↦ f 0 p.1 * ∏ i, f i.succ (p.2 i) := by
      ext ⟨n, k⟩; simp [e, Fin.prod_univ_succ]
    refine ⟨e.summable_iff.mp (hc ▸ summable_mul_of_summable_norm (hf_sum 0).norm hs.norm), ?_⟩
    rw [← e.tsum_eq, show (fun p ↦ ∏ i, f i (e p i)) = _ from hc,
      ← tsum_mul_tsum_of_summable_norm (hf_sum 0).norm hs.norm, ht, Fin.prod_univ_succ]

private lemma moebiusSq_le_one (m : ℕ) : (ArithmeticFunction.moebiusSq m : ℝ) ≤ 1 := by
  rw [ArithmeticFunction.moebiusSq_apply]; split_ifs <;> norm_num

private lemma r2_div_pow_le_sq_div_sq {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : 1 ≤ m) :
    ((sumTwoSquares m : ℝ) / (m : ℝ)) ^ ℓ ≤ 9 ^ (ℓ - 2) * ((sumTwoSquares m : ℝ) ^ 2 / m ^ 2) := by
  have h9 : (sumTwoSquares m : ℝ) / (m : ℝ) ≤ 9 := (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr <|
    (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
      rw [Nat.floor_natCast]⟩)).trans ((sum_sumTwoSquares_le (by exact_mod_cast hm)).trans_eq
        (mul_comm _ _)) |>.trans_eq (mul_comm _ _)
  rw [show ((sumTwoSquares m : ℝ) / (m : ℝ)) ^ ℓ = ((sumTwoSquares m : ℝ) / (m : ℝ)) ^ (ℓ - 2) *
    ((sumTwoSquares m : ℝ) ^ 2 / (m : ℝ) ^ 2) by rw [← div_pow, ← pow_add, Nat.sub_add_cancel hℓ]]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h9 _) (by positivity)

private lemma truncated_sum_eq_range_sum (m ℓ : ℕ) (y : ℝ) (e : Fin ℓ → ℤ) :
    (∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.Icc 1 ⌊y⌋₊),
      if ∑ i : Fin ℓ, e i * (k i : ℤ) = 0 then
        ∏ i : Fin ℓ, (sumTwoSquares (m * k i ^ 2) : ℝ) / (k i : ℝ) ^ 2 else 0) =
    ∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.range ⌊y⌋₊),
      if ∑ i : Fin ℓ, e i * ((k i + 1 : ℕ) : ℤ) = 0 then ∏ i : Fin ℓ,
        (sumTwoSquares (m * (k i + 1) ^ 2) : ℝ) / ((k i + 1 : ℕ) : ℝ) ^ 2 else 0 := by
  symm; exact Finset.sum_nbij' (fun k i ↦ k i + 1) (fun k i ↦ k i - 1)
    (fun _ hk ↦ Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _,
      Finset.mem_range.mp (Fintype.mem_piFinset.mp hk i)⟩) (fun _ hk ↦ Fintype.mem_piFinset.mpr
      fun i ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk i)
                                       omega)) (fun _ _ ↦ funext fun _ ↦ Nat.add_sub_cancel _ 1)
    (fun _ hk ↦ funext fun i ↦ Nat.sub_add_cancel (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hk
      i)).1) fun _ _ ↦ rfl

private lemma abs_xi_and_trunc_le (ℓ : ℕ) : ∃ C > 0, ∀ (m : ℕ) (y : ℝ), 1 ≤ m →
    |momentXi m ℓ| ≤ C * (ArithmeticFunction.moebiusSq m : ℝ) *
      ((sumTwoSquares m : ℝ) / (m : ℝ)) ^ ℓ ∧ |truncatedMomentXi m ℓ y| ≤ C *
      (ArithmeticFunction.moebiusSq m : ℝ) * ((sumTwoSquares m : ℝ) / (m : ℝ)) ^ ℓ := by
  obtain ⟨C₁, _, htsum⟩ := exists_tsum_sumTwoSquares_mul_sq_div_sq
  refine ⟨(2 * C₁ / (Real.sqrt 2 * Real.pi)) ^ ℓ, by positivity, fun m y hm ↦ ?_⟩
  let P : (Fin ℓ → ℕ) → ℝ := fun k ↦
    ∏ i : Fin ℓ, (sumTwoSquares (m * (k i + 1) ^ 2) : ℝ) / ((k i + 1 : ℕ) : ℝ) ^ 2
  have hP_nn : ∀ k, 0 ≤ P k := fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  obtain ⟨hsum, hprod⟩ := summable_and_tsum_prod_pi (ℓ := ℓ)
    (f := fun _ n ↦ (sumTwoSquares (m * (n + 1) ^ 2) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)
    (fun _ _ ↦ by positivity) (fun _ ↦ summable_sumTwoSquares_mul_sq_div_sq hm)
  have hbd : (∑' k, P k) ≤ (C₁ * (sumTwoSquares m : ℝ)) ^ ℓ := by
    rw [show (∑' k, P k) = ∏ i : Fin ℓ, _ from hprod, Finset.prod_const, Finset.card_fin]
    exact pow_le_pow_left₀ (tsum_nonneg fun _ ↦ by positivity) (htsum m hm) ℓ
  have hite : ∀ (Q : Prop) [Decidable Q] (k : Fin ℓ → ℕ),
      0 ≤ (if Q then P k else 0) ∧ (if Q then P k else 0) ≤ P k := fun Q _ k ↦ by
    split_ifs <;> [exact ⟨hP_nn k, le_rfl⟩; exact ⟨le_rfl, hP_nn k⟩]
  have hkern : ∀ {T : (Fin ℓ → ℤ) → ℝ},
      (∀ e ∈ signTuples ℓ, 0 ≤ T e ∧ T e ≤ (C₁ * (sumTwoSquares m : ℝ)) ^ ℓ) →
      |(-1 : ℝ) ^ ℓ * (1 / (Real.sqrt 2 * Real.pi)) ^ ℓ *
        ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ) ^ ℓ) * ∑ e ∈ signTuples ℓ, T e| ≤
        (2 * C₁ / (Real.sqrt 2 * Real.pi)) ^ ℓ * (ArithmeticFunction.moebiusSq m : ℝ) *
          ((sumTwoSquares m : ℝ) / (m : ℝ)) ^ ℓ := fun {T} hT ↦ by
    have hle : ∑ e ∈ signTuples ℓ, T e ≤ 2 ^ ℓ * (C₁ * (sumTwoSquares m : ℝ)) ^ ℓ :=
      (Finset.sum_le_sum fun e he ↦ (hT e he).2).trans_eq
        (by simp [card_signTuples, Finset.sum_const, nsmul_eq_mul])
    rw [abs_mul, abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), abs_of_nonneg (Finset.sum_nonneg fun e he ↦ (hT e he).1)]
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
      (by rw [mul_pow, div_pow, div_pow]; ring)
  refine ⟨hkern fun e _ ↦ ⟨tsum_nonneg fun k ↦ (hite _ k).1, ((hsum.of_nonneg_of_le (fun k ↦
      (hite _ k).1) (fun k ↦ (hite _ k).2)).tsum_le_tsum (fun k ↦ (hite _ k).2) hsum).trans hbd⟩,
    hkern fun e _ ↦ ⟨Finset.sum_nonneg fun k _ ↦ by positivity, ?_⟩⟩
  rw [truncated_sum_eq_range_sum]
  exact ((Finset.sum_le_sum fun k _ ↦ (hite _ k).2).trans
    (hsum.sum_le_tsum _ fun k _ ↦ hP_nn k)).trans hbd

/-- Upper bound $|\Xi(m, \ell)| \le C_\ell \mu^2(m) (r_2(m) / m)^\ell$ for $\ell \ge 1$ and
$m \ge 1$. -/
theorem exists_abs_momentXi_le (ℓ : ℕ) (_hℓ : 1 ≤ ℓ) : ∃ C > 0, ∀ m : ℕ, 1 ≤ m →
    |momentXi m ℓ| ≤ C * (ArithmeticFunction.moebiusSq m : ℝ) *
      ((sumTwoSquares m : ℝ) / (m : ℝ)) ^ ℓ :=
  let ⟨C, hC, h⟩ := abs_xi_and_trunc_le ℓ; ⟨C, hC, fun m hm ↦ (h m 0 hm).1⟩

/-- Absolute convergence of the $j$-th moment series (``, ``). -/
theorem summable_norm_momentSeries (j : ℕ) {s : ℕ} (_hs : s ∈ Finset.Icc 1 j)
    {ℓ : Fin s → ℕ} (hℓ : ℓ ∈ posCompositions j s) : Summable fun m : Fin s → ℕ ↦
      ‖if StrictMono m then ∏ i : Fin s, momentXi (m i + 1) (ℓ i) else 0‖ := by
  obtain ⟨hℓ_pos, _⟩ := mem_posCompositions_iff.mp hℓ
  by_cases h1 : ∃ i : Fin s, ℓ i = 1
  · obtain ⟨i₀, hi₀⟩ := h1
    simp only [show ∀ m : Fin s → ℕ, ∏ i : Fin s, momentXi (m i + 1) (ℓ i) = 0 from fun m ↦
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, momentXi_one]), ite_self, norm_zero,
      summable_zero]
  · push Not at h1; have hℓ2 : ∀ i, 2 ≤ ℓ i := fun i ↦ by have := hℓ_pos i; have := h1 i; omega
    choose C hC hC_bd using fun i : Fin s ↦ exists_abs_momentXi_le (ℓ i) (hℓ_pos i)
    obtain ⟨_, _, hsq_sum, _⟩ := exists_tsum_tail_sumTwoSquares_sq_div_sq
    let g : Fin s → ℕ → ℝ := fun i n ↦
      C i * 9 ^ (ℓ i - 2) * ((sumTwoSquares (n + 1) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2)
    refine (summable_and_tsum_prod_pi (f := g) (fun i _ ↦ by have := hC i; positivity)
      fun i ↦ hsq_sum.mul_left _).1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    split_ifs
    · rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ (hC_bd i (m i + 1)
        (Nat.succ_pos _)).trans ((mul_le_mul (mul_le_of_le_one_right (hC i).le (moebiusSq_le_one _))
        (r2_div_pow_le_sq_div_sq (hℓ2 i) (Nat.succ_pos _)) (by positivity) (hC i).le).trans_eq
        (by dsimp [g]; ring))
    · rw [norm_zero]; exact Finset.prod_nonneg fun i _ ↦ by have := hC i; positivity

/-- Vanishing of the first moment series value (`j = 1`). -/
theorem momentSeriesValue_one : momentSeriesValue 1 = 0 := by
  rw [momentSeriesValue_def]; refine Finset.sum_eq_zero fun s hs ↦ Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
  have hs1 : s = 1 := by rw [Finset.mem_Icc] at hs; omega
  subst hs1; simp [show ℓ 0 = 1 by simpa using (mem_posCompositions_iff.mp hℓ).2, momentXi_one]

private lemma momentXi_two_eq (m : ℕ) : momentXi (m + 1) 2 = (1 / Real.pi ^ 2) * ∑' k : ℕ,
    (ArithmeticFunction.moebiusSq (m + 1) : ℝ) * (sumTwoSquares ((m + 1) * (k + 1) ^ 2) : ℝ) ^ 2 /
      (((m + 1) * (k + 1) ^ 2 : ℕ) : ℝ) ^ 2 := by
  let g : ℕ → ℝ := fun n ↦ (sumTwoSquares ((m + 1) * (n + 1) ^ 2) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2
  have hdiag : ∀ e ∈ signTuples 2, (∑' k : Fin 2 → ℕ,
      if ∑ i : Fin 2, e i * ((k i + 1 : ℕ) : ℤ) = 0 then ∏ i : Fin 2, g (k i) else 0) =
      if e 0 = -e 1 then ∑' n : ℕ, g n ^ 2 else 0 := fun e he ↦ by
    have he0 := mem_signTuples_iff.mp he 0; have he1 := mem_signTuples_iff.mp he 1
    by_cases hopp : e 0 = -e 1
    · have hc : ∀ k : Fin 2 → ℕ, (∑ i, e i * ((k i + 1 : ℕ) : ℤ) = 0) ↔ k 0 = k 1 := fun k ↦ by
        rw [Fin.sum_univ_two, hopp]; rcases he1 with h1 | h1 <;> rw [h1] <;> omega
      let d : ℕ → Fin 2 → ℕ := fun n _ ↦ n
      have hsupp : Function.support (fun k : Fin 2 → ℕ ↦ if ∑ i, e i * ((k i + 1 : ℕ) : ℤ) = 0
          then ∏ i, g (k i) else 0) ⊆ Set.range d := fun k hk ↦ ⟨k 0, funext fun i ↦ by
        have hk01 : k 0 = k 1 := by_contra fun hne ↦
          Function.mem_support.mp hk (by simp only [(hc k).not.mpr hne, ↓reduceIte])
        fin_cases i <;> simp [d, hk01]⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hopp h),
        ← Function.Injective.tsum_eq (fun _ _ h ↦ congrFun h 0 : Function.Injective d) hsupp]
      exact tsum_congr fun n ↦ by simp only [(hc (d n)).mpr rfl, ↓reduceIte,
        Fin.prod_univ_two, d, sq]
    · simp only [hopp, ↓reduceIte, show ∀ k : Fin 2 → ℕ, ∑ i : Fin 2, e i * ((k i + 1 : ℕ) : ℤ) ≠
        0 from fun k ↦ by rw [Fin.sum_univ_two]; rcases he0 with h0 | h0 <;>
          rcases he1 with h1 | h1 <;> rw [h0, h1] at hopp ⊢ <;> omega, tsum_zero]
  have hcard : ((signTuples 2).filter (fun e : Fin 2 → ℤ ↦ e 0 = -e 1)).card = 2 := by decide
  rw [momentXi_def, Finset.sum_congr rfl hdiag, ← Finset.sum_filter, Finset.sum_const, hcard,
    nsmul_eq_mul, Nat.cast_ofNat, show (-1 : ℝ) ^ 2 * (1 / (Real.sqrt 2 * Real.pi)) ^ 2 *
      ((ArithmeticFunction.moebiusSq (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) * (2 * ∑' n, g n ^ 2) =
      (1 / Real.pi ^ 2) * (((ArithmeticFunction.moebiusSq (m + 1) : ℝ) /
        ((m + 1 : ℕ) : ℝ) ^ 2) * ∑' n, g n ^ 2) from by
    have hpi := Real.pi_ne_zero; have hsq2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; rw [Real.sq_sqrt zero_le_two]; ring, ← tsum_mul_left]
  exact congrArg _ (tsum_congr fun k ↦ by
    dsimp only [g]; rw [div_pow, div_mul_div_comm, Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul])

/-- Closed-form evaluation of the second moment series (``, $j = 2$):
`momentSeriesValue 2 = π⁻² ∑_{m=1}^∞ r_2(m)² / m²`. -/
theorem momentSeriesValue_two : momentSeriesValue 2 =
    Real.pi ^ (-2 : ℝ) * ∑' m : ℕ, (sumTwoSquares (m + 1) : ℝ) ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  rw [momentSeriesValue_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by decide)]
  have hs2 : (∑ ℓ ∈ posCompositions 2 2, ((Nat.factorial 2 : ℝ) /
      ∏ i : Fin 2, (Nat.factorial (ℓ i) : ℝ)) * ∑' m : Fin 2 → ℕ,
        if StrictMono m then ∏ i : Fin 2, momentXi (m i + 1) (ℓ i) else 0) = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ ↦ by
      obtain ⟨hp, hs⟩ := mem_posCompositions_iff.mp hℓ; rw [Fin.sum_univ_two] at hs
      have h0 : ℓ 0 = 1 := by have := hp 0; have := hp 1; omega
      simp [Fin.prod_univ_two, h0, momentXi_one]
  have hc1 : posCompositions 2 1 = {fun _ : Fin 1 ↦ 2} := by
    ext ℓ; simp only [mem_posCompositions_iff, Fin.sum_univ_one, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ by subst h; simp⟩
  have hsm : ∀ m : Fin 1 → ℕ, StrictMono m := fun _ a b h ↦
    absurd h (Subsingleton.elim a b ▸ lt_irrefl a)
  rw [hs2, add_zero, hc1, Finset.sum_singleton, Fin.prod_univ_one,
    div_self (by positivity : (Nat.factorial 2 : ℝ) ≠ 0), one_mul]
  simp only [hsm, ↓reduceIte, Fin.prod_univ_one]; rw [← (Equiv.funUnique (Fin 1) ℕ).symm.tsum_eq]
  simp_rw [show ∀ m : ℕ, (Equiv.funUnique (Fin 1) ℕ).symm m 0 = m from fun _ ↦ rfl,
    momentXi_two_eq, tsum_mul_left, show (1 : ℝ) / Real.pi ^ 2 = Real.pi ^ (-2 : ℝ) by
      rw [Real.rpow_neg Real.pi_pos.le, Real.rpow_ofNat, one_div]]; congr 1
  let F : ℕ × ℕ → ℝ := fun p ↦ (ArithmeticFunction.moebiusSq (p.1 + 1) : ℝ) *
    (sumTwoSquares ((p.1 + 1) * (p.2 + 1) ^ 2) : ℝ) ^ 2 / (((p.1 + 1) * (p.2 + 1) ^ 2 : ℕ) : ℝ) ^ 2
  let ι : ℕ → ℕ × ℕ := fun n ↦
    (PaperLib.Nat.sqfreeCore (n + 1) - 1, PaperLib.Nat.sqfreeRoot (n + 1) - 1)
  have hι : Function.Injective ι := fun a b hab ↦ by
    have hc : PaperLib.Nat.sqfreeCore (a + 1) = PaperLib.Nat.sqfreeCore (b + 1) := by
      have := congrArg Prod.fst hab; dsimp [ι] at this
      have := PaperLib.Nat.sqfreeCore_pos (a + 1)
      have := PaperLib.Nat.sqfreeCore_pos (b + 1); omega
    have hr : PaperLib.Nat.sqfreeRoot (a + 1) = PaperLib.Nat.sqfreeRoot (b + 1) := by
      have := congrArg Prod.snd hab; dsimp [ι] at this
      have := PaperLib.Nat.sqfreeRoot_pos (show 0 < a + 1 by omega)
      have := PaperLib.Nat.sqfreeRoot_pos (show 0 < b + 1 by omega); omega
    have hmul : a + 1 = b + 1 := by
      rw [← PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore (a + 1),
        ← PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore (b + 1), hc, hr]
    omega
  have hsupp : Function.support F ⊆ Set.range ι := fun ⟨m, k⟩ hmk ↦ by
    have hsq : Squarefree (m + 1) := by_contra fun h ↦ Function.mem_support.mp hmk (by
      dsimp [F]; rw [ArithmeticFunction.moebiusSq_apply_of_not_squarefree h]; simp)
    refine ⟨(m + 1) * (k + 1) ^ 2 - 1, ?_⟩
    have hn : (m + 1) * (k + 1) ^ 2 - 1 + 1 = (k + 1) ^ 2 * (m + 1) := by
      rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos m) (by positivity)), mul_comm]
    ext <;> dsimp [ι] <;> rw [hn]
    · rw [PaperLib.Nat.sqfreeCore_sq_mul_of_squarefree hsq (Nat.succ_pos k)]; omega
    · rw [PaperLib.Nat.sqfreeRoot_sq_mul_of_squarefree (k + 1) hsq]; omega
  have hFc : (F ∘ ι) = fun n ↦ (sumTwoSquares (n + 1) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    funext fun n ↦ by
      dsimp [F, ι]
      rw [Nat.sub_add_cancel (PaperLib.Nat.sqfreeCore_pos _),
        Nat.sub_add_cancel (PaperLib.Nat.sqfreeRoot_pos (Nat.succ_pos n)),
        mul_comm (PaperLib.Nat.sqfreeCore (n + 1)), PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore,
        ArithmeticFunction.moebiusSq_apply_of_squarefree
          (PaperLib.Nat.squarefree_sqfreeCore _)]; simp
  obtain ⟨_, _, hsum_rhs, _⟩ := exists_tsum_tail_sumTwoSquares_sq_div_sq
  have hFs : Summable F := ((hι.hasSum_iff (Function.support_subset_iff'.mp hsupp)).mp
    (hFc.symm ▸ hsum_rhs.hasSum)).summable
  rw [← hFs.tsum_prod, ← hι.tsum_eq hsupp]; exact tsum_congr (congrFun hFc)

/-- Sign alternation property $(-1)^\ell \Xi(m, \ell) \ge 0$ for all $m, \ell \in \mathbb{N}$. -/
theorem neg_one_pow_mul_momentXi_nonneg (m ℓ : ℕ) : 0 ≤ (-1 : ℝ) ^ ℓ * momentXi m ℓ := by
  rw [momentXi_def, ← mul_assoc, show (-1 : ℝ) ^ ℓ * ((-1 : ℝ) ^ ℓ *
      (1 / (Real.sqrt 2 * Real.pi)) ^ ℓ * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ) ^ ℓ)) =
      (1 / (Real.sqrt 2 * Real.pi)) ^ ℓ * ((ArithmeticFunction.moebiusSq m : ℝ) / (m : ℝ) ^ ℓ) from
    by rw [← mul_assoc, ← mul_assoc, ← mul_pow]; norm_num]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ by split_ifs <;> positivity)

/-- Strict negativity $\Xi(1, j) < 0$ for every odd integer $j \ge 3$. -/
theorem momentXi_one_lt_zero_of_odd {j : ℕ} (hj : 3 ≤ j) (hodd : Odd j) : momentXi 1 j < 0 := by
  have hwit : ∀ r : ℕ, ∑ n ∈ Finset.range (2 * r + 3), (if n = 0 then (1 : ℤ) else
      if n = 1 ∨ n = 2 then -1 else if n % 2 = 1 then 1 else -1) *
      (((if n = 0 then 1 else 0) + 1 : ℕ) : ℤ) = 0 := fun r ↦ by
    induction r with | zero => decide | succ r ih =>
      rw [show 2 * (r + 1) + 3 = (2 * r + 3) + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      simp [show 2 * r + 3 ≠ 1 by omega, show 2 * r + 3 ≠ 2 by omega,
        show 2 * r + 3 + 1 ≠ 1 by omega, show 2 * r + 3 + 1 ≠ 2 by omega,
        show (2 * r + 3) % 2 = 1 by omega, show (2 * r + 3 + 1) % 2 = 0 by omega]
  let g : ℕ → ℝ := fun n ↦ (sumTwoSquares (1 * (n + 1) ^ 2) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2
  obtain ⟨hprod_sum, _⟩ := summable_and_tsum_prod_pi (ℓ := j) (f := fun _ ↦ g)
    (fun _ _ ↦ by positivity) (fun _ ↦ summable_sumTwoSquares_mul_sq_div_sq le_rfl)
  let e₀ : Fin j → ℤ := fun i ↦
    if i.1 = 0 then 1 else if i.1 = 1 ∨ i.1 = 2 then -1 else if i.1 % 2 = 1 then 1 else -1
  let k₀ : Fin j → ℕ := fun i ↦ if i.1 = 0 then 1 else 0
  have hzero : ∑ i : Fin j, e₀ i * ((k₀ i + 1 : ℕ) : ℤ) = 0 := by
    obtain ⟨t, _⟩ := hodd
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ (if n = 0 then (1 : ℤ) else if n = 1 ∨ n = 2 then -1
      else if n % 2 = 1 then 1 else -1) * (((if n = 0 then 1 else 0) + 1 : ℕ) : ℤ)),
      show j = 2 * (t - 1) + 3 by omega]; exact hwit (t - 1)
  have hpos_k₀ : 0 < ∏ i : Fin j, g (k₀ i) := Finset.prod_pos fun i _ ↦ div_pos (by
    have := one_mul ((k₀ i + 1) ^ 2) ▸ sumTwoSquares_pos_sq (Nat.succ_pos (k₀ i))
    exact_mod_cast (by omega : 0 < _)) (by positivity)
  have hnn : ∀ (e : Fin j → ℤ) (k : Fin j → ℕ),
      0 ≤ if ∑ i : Fin j, e i * ((k i + 1 : ℕ) : ℤ) = 0 then ∏ i : Fin j, g (k i) else 0 :=
    fun _ _ ↦ by split_ifs <;> positivity
  have hsum_pos : 0 < ∑ e ∈ signTuples j, ∑' k : Fin j → ℕ,
      if ∑ i : Fin j, e i * ((k i + 1 : ℕ) : ℤ) = 0 then ∏ i : Fin j, g (k i) else 0 :=
    lt_of_lt_of_le (lt_of_lt_of_le (by simp only [hzero, ↓reduceIte]; exact hpos_k₀)
        ((hprod_sum.of_nonneg_of_le (hnn e₀) fun k ↦ by
          split_ifs <;> [exact le_rfl; positivity]).le_tsum k₀ fun k _ ↦ hnn e₀ k))
      (Finset.single_le_sum (fun e _ ↦ tsum_nonneg (hnn e))
        (mem_signTuples_iff.mpr fun i ↦ by dsimp [e₀]; split_ifs <;> simp))
  rw [momentXi_def, hodd.neg_one_pow,
    ArithmeticFunction.moebiusSq_apply_of_squarefree squarefree_one]
  simp only [Nat.cast_one, one_pow, div_one, mul_one]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) hsum_pos

/-- Strict negativity of the $j$-th moment series value for every odd integer $j \ge 3$
(`Theorem 2`, ``). -/
theorem momentSeriesValue_lt_zero_of_odd {j : ℕ} (hj : 3 ≤ j) (hodd : Odd j) :
    momentSeriesValue j < 0 := by
  have hprod_np : ∀ {s : ℕ} {ℓ : Fin s → ℕ} (_hℓ : ℓ ∈ posCompositions j s) (m : Fin s → ℕ),
      ∏ i : Fin s, momentXi (m i + 1) (ℓ i) ≤ 0 := fun {s ℓ} hℓ m ↦ by
    have hnn := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) ↦
      neg_one_pow_mul_momentXi_nonneg (m i + 1) (ℓ i)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, (mem_posCompositions_iff.mp hℓ).2,
      hodd.neg_one_pow] at hnn; linarith
  have hterm_np : ∀ s ∈ Finset.Icc 1 j, ∀ ℓ ∈ posCompositions j s,
      ((Nat.factorial j : ℝ) / ∏ i : Fin s, (Nat.factorial (ℓ i) : ℝ)) * (∑' m : Fin s → ℕ,
        if StrictMono m then ∏ i : Fin s, momentXi (m i + 1) (ℓ i) else 0) ≤ 0 :=
    fun s _ ℓ hℓ ↦ mul_nonpos_of_nonneg_of_nonpos (by positivity) <| by
      have hneg : 0 ≤ ∑' m : Fin s → ℕ,
          -(if StrictMono m then ∏ i : Fin s, momentXi (m i + 1) (ℓ i) else 0) :=
        tsum_nonneg fun m ↦ by split_ifs <;> linarith [hprod_np hℓ m]
      rwa [tsum_neg, Left.nonneg_neg_iff] at hneg
  let ℓ₀ : Fin 1 → ℕ := fun _ ↦ j
  have hs1 : 1 ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hℓ₀ : ℓ₀ ∈ posCompositions j 1 :=
    mem_posCompositions_iff.mpr ⟨fun _ ↦ by dsimp [ℓ₀]; omega, by simp [ℓ₀]⟩
  have h1_lt : ((Nat.factorial j : ℝ) / ∏ i : Fin 1, (Nat.factorial (ℓ₀ i) : ℝ)) *
      (∑' m : Fin 1 → ℕ, if StrictMono m then ∏ i : Fin 1, momentXi (m i + 1) (ℓ₀ i) else 0) <
      0 := by
    rw [Fin.prod_univ_one, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_mul]
    let m₀ : Fin 1 → ℕ := fun _ ↦ 0
    have hm₀_sm : StrictMono m₀ := fun a b h ↦ absurd h (Subsingleton.elim a b ▸ lt_irrefl a)
    have htp : 0 < ∑' m : Fin 1 → ℕ,
        -(if StrictMono m then ∏ i : Fin 1, momentXi (m i + 1) (ℓ₀ i) else 0) :=
      lt_of_lt_of_le (by simp [hm₀_sm, m₀, ℓ₀]; linarith [momentXi_one_lt_zero_of_odd hj hodd])
        ((summable_norm_momentSeries j hs1 hℓ₀).of_norm.neg.le_tsum m₀ fun m _ ↦ by
          split_ifs <;> linarith [hprod_np hℓ₀ m])
    rw [tsum_neg] at htp; linarith
  rw [momentSeriesValue_def, ← Finset.add_sum_erase _ _ hs1]
  refine add_lt_of_lt_of_nonpos ?_ (Finset.sum_nonpos fun s hs ↦
    Finset.sum_nonpos fun ℓ hℓ ↦ hterm_np s (Finset.mem_of_mem_erase hs) ℓ hℓ)
  rw [← Finset.add_sum_erase _ _ hℓ₀]; exact add_lt_of_lt_of_nonpos h1_lt
    (Finset.sum_nonpos fun ℓ hℓ ↦ hterm_np 1 hs1 ℓ (Finset.mem_of_mem_erase hℓ))

/-! ### 3. Truncation Bound and Squarefree Partition Identity -/

private lemma single_replace_summable_and_tsum {s : ℕ} (u w : Fin s → ℕ → ℝ)
    (hun : ∀ r n, 0 ≤ u r n) (hus : ∀ r, Summable (u r))
    (hwn : ∀ r n, 0 ≤ w r n) (hws : ∀ r, Summable (w r)) :
    Summable (fun m : Fin s → ℕ ↦ ∑ r₀, ∏ r, if r = r₀ then w r₀ (m r) else u r (m r)) ∧
    (∑' m : Fin s → ℕ, ∑ r₀, ∏ r, if r = r₀ then w r₀ (m r) else u r (m r)) =
      ∑ r₀, (∑' n, w r₀ n) * ∏ r ∈ Finset.univ.erase r₀, ∑' n, u r n := by
  let f : Fin s → Fin s → ℕ → ℝ := fun r₀ r n ↦ if r = r₀ then w r₀ n else u r n
  have hpi : ∀ r₀, Summable (fun m : Fin s → ℕ ↦ ∏ r, f r₀ r (m r)) ∧ (∑' m : Fin s → ℕ,
      ∏ r, f r₀ r (m r)) = ∏ r, ∑' n, f r₀ r n := fun r₀ ↦ summable_and_tsum_prod_pi
    (fun r n ↦ by dsimp [f]; split_ifs <;> [exact hwn _ _; exact hun _ _])
    (fun r ↦ by by_cases h : r = r₀ <;> simp [f, h, hws, hus])
  refine ⟨summable_sum fun r₀ _ ↦ (hpi r₀).1, ?_⟩
  rw [Summable.tsum_finsetSum fun r₀ _ ↦ (hpi r₀).1]; refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
  rw [(hpi r₀).2, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
  exact congrArg₂ (· * ·) (by simp [f])
    (Finset.prod_congr rfl fun r hr ↦ by simp [f, (Finset.mem_erase.mp hr).1])

private lemma abs_sum_piFinset_range_sub_tsum_le {s : ℕ} {f : (Fin s → ℕ) → ℝ}
    {g : Fin s → ℕ → ℝ} (hgn : ∀ r n, 0 ≤ g r n) (hgs : ∀ r, Summable (g r))
    (hfg : ∀ k, |f k| ≤ ∏ r : Fin s, g r (k r)) (M : ℕ) :
    |∑ k ∈ Fintype.piFinset (fun _ : Fin s ↦ Finset.range M), f k - ∑' k, f k| ≤
      ∑ r₀ : Fin s, (∑' n : ℕ, if M ≤ n then g r₀ n else 0) *
        ∏ r ∈ Finset.univ.erase r₀, ∑' n : ℕ, g r n := by
  have hfn : Summable (‖f ·‖) := (summable_and_tsum_prod_pi hgn hgs).1.of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ (Real.norm_eq_abs _).trans_le (hfg k)
  let B := Fintype.piFinset (fun _ : Fin s ↦ Finset.range M)
  let U : Set (Fin s → ℕ) := (B : Set _)ᶜ
  have hadd := hfn.of_norm.sum_add_tsum_compl (s := B); rw [tsum_subtype U f] at hadd
  have hind : Summable (‖U.indicator f ·‖) := (hfn.indicator U).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ by by_cases hk : k ∈ U <;> simp [hk]
  let w : Fin s → ℕ → ℝ := fun r n ↦ if M ≤ n then g r n else 0
  have hwn : ∀ r n, 0 ≤ w r n := fun r n ↦ by dsimp [w]; split_ifs <;> [exact hgn r n; rfl]
  obtain ⟨hbs, hbt⟩ := single_replace_summable_and_tsum g w hgn hgs hwn fun r ↦
    (hgs r).of_nonneg_of_le (hwn r) fun n ↦ by dsimp [w]; split_ifs <;> [rfl; exact hgn r n]
  have hbx : ∀ r₁ (k : Fin s → ℕ), 0 ≤ ∏ r, if r = r₁ then w r₁ (k r) else g r (k r) :=
    fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> [exact hwn _ _; exact hgn _ _]
  have hpt : ∀ k, ‖U.indicator f k‖ ≤ ∑ r₀, ∏ r, if r = r₀ then w r₀ (k r) else g r (k r) := fun k ↦
    if hk : k ∈ U then by
      have hkB : k ∉ B := by simpa [U] using hk
      simp only [B, Fintype.mem_piFinset, Finset.mem_range, not_forall, not_lt] at hkB
      obtain ⟨r₀, hr₀⟩ := hkB
      have heq : (∏ r, if r = r₀ then w r₀ (k r) else g r (k r)) = ∏ r, g r (k r) :=
        Finset.prod_congr rfl fun r _ ↦ by split_ifs with h <;> [subst h; rfl]; simp [w, hr₀]
      rw [Set.indicator_of_mem hk, Real.norm_eq_abs]
      exact (hfg k).trans (heq ▸ Finset.single_le_sum (fun r₁ _ ↦ hbx r₁ k) (Finset.mem_univ r₀))
    else by rw [Set.indicator_of_notMem hk, norm_zero]; exact Finset.sum_nonneg fun r₁ _ ↦ hbx r₁ k
  rw [show (∑ k ∈ B, f k) - ∑' k, f k = -(∑' k, U.indicator f k) by linarith, abs_neg,
    ← Real.norm_eq_abs]
  exact ((norm_tsum_le_tsum_norm hind).trans (hind.tsum_le_tsum hpt hbs)).trans_eq hbt

/-- Truncation error bound (``): for $\ell \ge 2$, $m \ge 1$, and $y \ge 1$,
$|\Xi(m, \ell; y) - \Xi(m, \ell)| \le C_\ell \mu^2(m)(r_2(m)/m)^\ell y^{-1} (\log(2y))^3$. -/
theorem exists_abs_truncatedMomentXi_sub_le (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∃ C > 0, ∀ (m : ℕ) (y : ℝ), 1 ≤ m → 1 ≤ y →
      |truncatedMomentXi m ℓ y - momentXi m ℓ| ≤ C * (ArithmeticFunction.moebiusSq m : ℝ) *
        ((sumTwoSquares m : ℝ) / (m : ℝ)) ^ ℓ * y⁻¹ * (Real.log (2 * y)) ^ 3 := by
  obtain ⟨Ct, _, htail⟩ := exists_tsum_tail_sumTwoSquares_mul_sq_div_sq
  obtain ⟨Cf, _, hfull⟩ := exists_tsum_sumTwoSquares_mul_sq_div_sq
  refine ⟨(2 / (Real.sqrt 2 * Real.pi)) ^ ℓ * (ℓ : ℝ) * Ct * Cf ^ (ℓ - 1),
    by positivity, fun m y hm hy ↦ ?_⟩
  let g : ℕ → ℝ := fun n ↦ (sumTwoSquares (m * (n + 1) ^ 2) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2
  have hgn : ∀ n, 0 ≤ g n := fun _ ↦ by positivity
  have hte : (∑' n, if ⌊y⌋₊ ≤ n then g n else 0) = ∑' n, if y < (n + 1 : ℕ) then g n else 0 :=
    tsum_congr fun n ↦ if_congr (by rw [← not_le (a := ((n + 1 : ℕ) : ℝ)),
      ← Nat.le_floor_iff (by linarith : 0 ≤ y)]; omega) rfl rfl
  have hebd : ∀ e ∈ signTuples ℓ, |(∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.Icc 1 ⌊y⌋₊),
          if ∑ i : Fin ℓ, e i * (k i : ℤ) = 0 then
            ∏ i : Fin ℓ, (sumTwoSquares (m * k i ^ 2) : ℝ) / (k i : ℝ) ^ 2 else 0) -
        ∑' k : Fin ℓ → ℕ, if ∑ i : Fin ℓ, e i * ((k i + 1 : ℕ) : ℤ) = 0 then ∏ i, g (k i) else 0| ≤
      (ℓ : ℝ) * Ct * Cf ^ (ℓ - 1) * (sumTwoSquares m : ℝ) ^ ℓ * y⁻¹ * (Real.log (2 * y)) ^ 3 :=
    fun e _ ↦ by
      rw [truncated_sum_eq_range_sum]; have hlnn := Real.log_nonneg (by linarith : 1 ≤ 2 * y)
      have hpbd : ∀ i₀ : Fin ℓ, (∏ _i ∈ Finset.univ.erase i₀, ∑' n, g n) ≤
          (Cf * (sumTwoSquares m : ℝ)) ^ (ℓ - 1) := fun i₀ ↦ by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
        exact pow_le_pow_left₀ (tsum_nonneg hgn) (hfull m hm) (ℓ - 1)
      have hpw : (sumTwoSquares m : ℝ) * (sumTwoSquares m : ℝ) ^ (ℓ - 1) =
          (sumTwoSquares m : ℝ) ^ ℓ := mul_pow_sub_one (by omega : ℓ ≠ 0) _
      refine (abs_sum_piFinset_range_sub_tsum_le (fun _ ↦ hgn)
        (fun _ ↦ summable_sumTwoSquares_mul_sq_div_sq hm) (fun k ↦ by
          split_ifs <;> [exact (abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ hgn _)).le;
            exact abs_zero.trans_le (Finset.prod_nonneg fun _ _ ↦ hgn _)]) ⌊y⌋₊).trans
        ((Finset.sum_le_sum fun i₀ _ ↦ mul_le_mul (hte ▸ (htail m y hm hy).2) (hpbd i₀)
          (Finset.prod_nonneg fun _ _ ↦ tsum_nonneg hgn) (by positivity)).trans_eq (by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow]
          linear_combination (ℓ : ℝ) * Ct * Cf ^ (ℓ - 1) * y⁻¹ * Real.log (2 * y) ^ 3 * hpw))
  rw [truncatedMomentXi_def, momentXi_def, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_mul,
    abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hsa : |∑ e ∈ signTuples ℓ, ((∑ k ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ Finset.Icc 1 ⌊y⌋₊),
        if ∑ i : Fin ℓ, e i * (k i : ℤ) = 0 then ∏ i : Fin ℓ, (sumTwoSquares (m * k i ^ 2) : ℝ) /
          (k i : ℝ) ^ 2 else 0) - ∑' k : Fin ℓ → ℕ, if ∑ i : Fin ℓ, e i * ((k i + 1 : ℕ) : ℤ) = 0
        then ∏ i : Fin ℓ, g (k i) else 0)| ≤ 2 ^ ℓ * ((ℓ : ℝ) * Ct * Cf ^ (ℓ - 1) *
      (sumTwoSquares m : ℝ) ^ ℓ * y⁻¹ * (Real.log (2 * y)) ^ 3) :=
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hebd)).trans_eq
      (by simp [card_signTuples, Finset.sum_const, nsmul_eq_mul])
  exact (mul_le_mul_of_nonneg_left hsa (by positivity)).trans_eq (by rw [div_pow, div_pow]; ring)

private lemma mem_Icc_floor_sqrt_div_iff {Y : ℝ} (hY : 0 ≤ Y) {v k : ℕ} (hv : 1 ≤ v) :
    k ∈ Finset.Icc 1 ⌊Real.sqrt (Y / (v : ℝ))⌋₊ ↔ 1 ≤ k ∧ v * k ^ 2 ≤ ⌊Y⌋₊ := by
  have hvp : (0 : ℝ) < v := Nat.cast_pos.mpr hv
  rw [Finset.mem_Icc, Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (Nat.cast_nonneg k)
    (div_nonneg hY hvp.le), le_div_iff₀ hvp, ← Nat.cast_pow, mul_comm ((k ^ 2 : ℕ) : ℝ),
    ← Nat.cast_mul, ← Nat.le_floor_iff hY]

private lemma zeroSum_sqrt_eq_sqfree_sum (j : ℕ) {Y : ℝ} (hY : 0 ≤ Y) (e : Fin j → ℤ) :
    (∑ m ∈ Fintype.piFinset (fun _ : Fin j ↦ Finset.Icc 1 ⌊Y⌋₊),
      if ∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ) = 0 then
        ∏ i : Fin j, (sumTwoSquares (m i) : ℝ) / (m i : ℝ) else 0) =
    ∑ a ∈ Fintype.piFinset (fun _ : Fin j ↦ (Finset.Icc 1 ⌊Y⌋₊).filter Squarefree),
      (∏ i : Fin j, (1 : ℝ) / (a i : ℝ)) *
        ∑ k ∈ Fintype.piFinset (fun i : Fin j ↦ Finset.Icc 1 ⌊Real.sqrt (Y / (a i : ℝ))⌋₊),
          if ∑ i : Fin j, (e i : ℝ) * (k i : ℝ) * Real.sqrt (a i : ℝ) = 0 then
            ∏ i : Fin j, (sumTwoSquares (a i * k i ^ 2) : ℝ) / (k i : ℝ) ^ 2 else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun m i ↦ PaperLib.Nat.sqfreeCore (m i))
    (t := Fintype.piFinset fun _ : Fin j ↦ (Finset.Icc 1 ⌊Y⌋₊).filter Squarefree) (fun m hm ↦
      Fintype.mem_piFinset.mpr fun i ↦ let ⟨h1, h2⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp
        hm i); Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨PaperLib.Nat.sqfreeCore_pos _,
          (PaperLib.Nat.sqfreeCore_le h1).trans h2⟩, PaperLib.Nat.squarefree_sqfreeCore _⟩)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [Finset.mul_sum]
  have ham := fun i ↦ Finset.mem_filter.mp (Fintype.mem_piFinset.mp ha i)
  refine Finset.sum_nbij' (fun m i ↦ PaperLib.Nat.sqfreeRoot (m i)) (fun k i ↦ a i * k i ^ 2)
    (fun m hm ↦ Fintype.mem_piFinset.mpr fun i ↦ by
      have ⟨hmp, hme⟩ := Finset.mem_filter.mp hm
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hmp i)
      rw [mem_Icc_floor_sqrt_div_iff hY (congrFun hme i ▸ PaperLib.Nat.sqfreeCore_pos _),
        ← congrFun hme i, mul_comm, PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore]
      exact ⟨PaperLib.Nat.sqfreeRoot_pos h1, h2⟩)
    (fun k hk ↦ Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        let hki := (mem_Icc_floor_sqrt_div_iff hY (Finset.mem_Icc.mp (ham i).1).1).mp
          (Fintype.mem_piFinset.mp hk i)
        Finset.mem_Icc.mpr ⟨Nat.mul_pos (Finset.mem_Icc.mp (ham i).1).1 (sq_pos_of_pos hki.1),
          hki.2⟩, funext fun i ↦ by
        dsimp only; rw [mul_comm, PaperLib.Nat.sqfreeCore_sq_mul_of_squarefree (ham i).2
          ((mem_Icc_floor_sqrt_div_iff hY (Finset.mem_Icc.mp (ham i).1).1).mp
            (Fintype.mem_piFinset.mp hk i)).1]⟩)
    (fun m hm ↦ funext fun i ↦ by
      rw [← congrFun (Finset.mem_filter.mp hm).2 i, mul_comm,
        PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore])
    (fun k _ ↦ funext fun i ↦ by
      dsimp only; rw [mul_comm, PaperLib.Nat.sqfreeRoot_sq_mul_of_squarefree _ (ham i).2])
    fun m hm ↦ by
      have hme := (Finset.mem_filter.mp hm).2
      rw [show (∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ)) = ∑ i : Fin j,
          (e i : ℝ) * (PaperLib.Nat.sqfreeRoot (m i) : ℝ) * Real.sqrt (a i : ℝ) from
          Finset.sum_congr rfl fun i _ ↦ by
          rw [PaperLib.Real.sqrt_natCast_eq_sqfreeRoot_mul_sqrt_sqfreeCore, congrFun hme i,
            mul_assoc],
        show (∏ i : Fin j, (sumTwoSquares (m i) : ℝ) / (m i : ℝ)) = (∏ i : Fin j,
          (1 : ℝ) / a i) * ∏ i : Fin j,
          (sumTwoSquares (a i * PaperLib.Nat.sqfreeRoot (m i) ^ 2) : ℝ) /
          (PaperLib.Nat.sqfreeRoot (m i) : ℝ) ^ 2 from by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← congrFun hme i, div_mul_div_comm, one_mul, ← Nat.cast_pow, ← Nat.cast_mul,
            mul_comm (PaperLib.Nat.sqfreeCore (m i)), PaperLib.Nat.sqfreeRoot_sq_mul_sqfreeCore]]
      dsimp only; split_ifs <;> ring

private lemma card_maps_with_fiber_cards {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {s : ℕ} (ℓ : Fin s → ℕ), ∑ r : Fin s, ℓ r = Fintype.card α → ((Finset.univ :
      Finset (α → Fin s)).filter (fun π ↦ ∀ r : Fin s, (Finset.univ.filter (fun x : α ↦
      π x = r)).card = ℓ r)).card = Nat.multinomial Finset.univ ℓ
  | 0, ℓ, hs => by
    have he : IsEmpty α := Fintype.card_eq_zero_iff.mp (by simpa using hs.symm)
    rw [show (Finset.univ : Finset (α → Fin 0)).filter _ = {he.elim} from by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext he.elim, fun _ r ↦ r.elim0⟩, Finset.card_singleton,
      Finset.univ_eq_empty, Nat.multinomial_empty]
  | s + 1, ℓ, hs => by
    rw [Fin.sum_univ_succ] at hs
    let F := (Finset.univ : Finset (α → Fin (s + 1))).filter
      (fun π ↦ ∀ r : Fin (s + 1), (Finset.univ.filter (fun x : α ↦ π x = r)).card = ℓ r)
    change F.card = _; rw [Finset.card_eq_sum_card_fiberwise (s := F)
      (f := fun π ↦ Finset.univ.filter fun x ↦ π x = 0)
      (t := (Finset.univ : Finset α).powersetCard (ℓ 0)) fun π hπ ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hπ).2 0⟩]
    have hS : ∀ S ∈ (Finset.univ : Finset α).powersetCard (ℓ 0),
        (F.filter (fun π ↦ Finset.univ.filter (fun x ↦ π x = 0) = S)).card =
        Nat.multinomial Finset.univ (fun r : Fin s ↦ ℓ r.succ) := fun S hS ↦ by
      let β := {x : α // x ∉ S}
      have hβ : ∑ r : Fin s, ℓ r.succ = Fintype.card β := by
        have := (Finset.mem_powersetCard.mp hS).2; rw [Fintype.card_subtype_compl, Fintype.card_coe]
        omega
      have hsc : ∀ (π : α → Fin (s + 1)) (τ : β → Fin s), (∀ x ∈ S, π x = 0) →
          (∀ y : β, π y.1 = (τ y).succ) → ∀ r : Fin s, (Finset.univ.filter
          (fun x : α ↦ π x = r.succ)).card = (Finset.univ.filter (fun y : β ↦ τ y = r)).card :=
        fun π τ h0 hτ r ↦ Finset.card_bij' (fun x hx ↦ ⟨x, fun h ↦ Fin.succ_ne_zero r
            ((Finset.mem_filter.mp hx).2.symm.trans (h0 x h))⟩) (fun y _ ↦ y.1)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_inj.mp
            ((hτ _).symm.trans (Finset.mem_filter.mp hx).2)⟩) (fun y hy ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hτ y).trans (congrArg Fin.succ (Finset.mem_filter.mp hy).2)⟩)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      rw [← card_maps_with_fiber_cards (fun r : Fin s ↦ ℓ r.succ) hβ]
      refine Finset.card_bij (fun π hπ (y : β) ↦ (π y.1).pred fun h0 ↦ y.2 <|
          (Finset.ext_iff.mp (Finset.mem_filter.mp hπ).2 y.1).mp
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
        (fun π hπ ↦ let ⟨hπF, hπ0⟩ := Finset.mem_filter.mp hπ
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ by
            rw [← (Finset.mem_filter.mp hπF).2 r.succ, hsc π _ (fun x hx ↦
              (Finset.mem_filter.mp ((Finset.ext_iff.mp hπ0 x).mpr hx)).2)
              (fun y ↦ (Fin.succ_pred _ _).symm) r]⟩)
        (fun π₁ hπ₁ π₂ hπ₂ heq ↦ funext fun x ↦ by
          by_cases hx : x ∈ S
          · rw [(Finset.mem_filter.mp ((Finset.ext_iff.mp (Finset.mem_filter.mp hπ₁).2 x).mpr
              hx)).2, (Finset.mem_filter.mp ((Finset.ext_iff.mp
              (Finset.mem_filter.mp hπ₂).2 x).mpr hx)).2]
          · have hy := congrArg Fin.succ (congrFun heq ⟨x, hx⟩)
            rwa [Fin.succ_pred, Fin.succ_pred] at hy)
        fun τ hτ ↦ by
          let π : α → Fin (s + 1) := fun x ↦ if hx : x ∈ S then 0 else (τ ⟨x, hx⟩).succ
          have hπ0 : Finset.univ.filter (fun x : α ↦ π x = 0) = S := by
            ext x; by_cases hx : x ∈ S <;> simp [π, hx, Fin.succ_ne_zero]
          exact ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦
            Fin.cases (hπ0 ▸ (Finset.mem_powersetCard.mp hS).2) (fun r' ↦ by
              rw [hsc π τ (fun x hx ↦ by simp [π, hx]) (fun y ↦ by simp [π, y.2]) r',
                (Finset.mem_filter.mp hτ).2 r']) r⟩, hπ0⟩, by funext y; simp [π, y.2]⟩
    have hms : Nat.multinomial Finset.univ ℓ = (ℓ 0 + ∑ r : Fin s, ℓ r.succ).choose (ℓ 0) *
        Nat.multinomial Finset.univ (fun r : Fin s ↦ ℓ r.succ) := by
      rw [Fin.univ_succ, Nat.multinomial_cons, Finset.sum_map]; congr 1
      unfold Nat.multinomial; rw [Finset.sum_map, Finset.prod_map]; rfl
    rw [Finset.sum_congr rfl hS, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, ← hs,
      smul_eq_mul, hms]

private lemma fiber_sum_eq_prod_truncatedMomentXi {j s : ℕ} {ℓ : Fin s → ℕ}
    (hℓ : ℓ ∈ posCompositions j s) {v : Fin s → ℕ} (hv_sm : StrictMono v)
    (hv_sq : ∀ r, Squarefree (v r)) {Y : ℝ} {π : Fin j → Fin s}
    (hπ : ∀ r : Fin s, (Finset.univ.filter (fun i : Fin j ↦ π i = r)).card = ℓ r) :
    (-1 / (Real.sqrt 2 * Real.pi)) ^ j * (∏ i : Fin j, (1 : ℝ) / (v (π i) : ℝ)) *
        ∑ e ∈ signTuples j, ∑ k ∈ Fintype.piFinset (fun i : Fin j ↦
              Finset.Icc 1 ⌊Real.sqrt (Y / (v (π i) : ℝ))⌋₊),
            (if ∑ i : Fin j, (e i : ℝ) * (k i : ℝ) * Real.sqrt (v (π i) : ℝ) = 0 then
              ∏ i : Fin j, (sumTwoSquares (v (π i) * k i ^ 2) : ℝ) / (k i : ℝ) ^ 2 else 0) =
      ∏ r : Fin s, truncatedMomentXi (v r) (ℓ r) (Real.sqrt (Y / (v r : ℝ))) := by
  let ef : ∀ r : Fin s, Fin (ℓ r) ≃ {i : Fin j // π i = r} :=
    fun r ↦ (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, hπ r])).symm
  let Φ : (Σ r : Fin s, Fin (ℓ r)) ≃ Fin j :=
    (Equiv.sigmaCongrRight ef).trans (Equiv.sigmaFiberEquiv π)
  have hΦ : ∀ p : Σ r : Fin s, Fin (ℓ r), π (Φ p) = p.1 := fun p ↦ (ef p.1 p.2).2
  let ψ (α : Type) : (∀ r : Fin s, Fin (ℓ r) → α) ≃ (Fin j → α) :=
    ⟨fun h i ↦ h (Φ.symm i).1 (Φ.symm i).2, fun g r u ↦ g (Φ ⟨r, u⟩),
      fun _ ↦ funext fun r ↦ funext fun u ↦ by dsimp only; rw [Φ.symm_apply_apply ⟨r, u⟩],
      fun _ ↦ funext fun i ↦ by dsimp only; rw [Sigma.eta, Φ.apply_symm_apply]⟩
  have hψ : ∀ (α : Type) (h : ∀ r : Fin s, Fin (ℓ r) → α) r u, ψ α h (Φ ⟨r, u⟩) = h r u :=
    fun _ h r u ↦ by dsimp [ψ]; rw [Φ.symm_apply_apply ⟨r, u⟩]
  have hli := Real.linearIndependent_sqrt_of_squarefree hv_sm.injective hv_sq
  have hbe : ∀ e' k', (∑ i : Fin j, (ψ ℤ e' i : ℝ) * (ψ ℕ k' i : ℝ) * Real.sqrt (v (π i) : ℝ) = 0) ↔
      ∀ r : Fin s, ∑ u : Fin (ℓ r), e' r u * (k' r u : ℤ) = 0 := fun e' k' ↦ by
    have hr : (∑ i : Fin j, (ψ ℤ e' i : ℝ) * (ψ ℕ k' i : ℝ) * Real.sqrt (v (π i) : ℝ)) =
        ∑ r : Fin s, ((∑ u : Fin (ℓ r), e' r u * (k' r u : ℤ) : ℤ) : ℝ) * Real.sqrt (v r : ℝ) := by
      rw [← Φ.sum_comp, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Int.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ ↦ by simp [hψ ℤ e', hψ ℕ k', hΦ ⟨r, u⟩]
    rw [hr]; refine ⟨fun h0 r ↦ ?_, fun hall ↦ by simp [hall]⟩
    have hq : ∑ r' : Fin s, ((∑ u : Fin (ℓ r'), e' r' u * (k' r' u : ℤ) : ℤ) : ℚ) •
        Real.sqrt (v r' : ℝ) = 0 := by simpa only [Rat.smul_def, Rat.cast_intCast] using h0
    exact Int.cast_injective (α := ℚ) (Fintype.linearIndependent_iff.mp hli _ hq r)
  have he_sum : (∑ e ∈ signTuples j,
      ∑ k ∈ Fintype.piFinset (fun i : Fin j ↦ Finset.Icc 1 ⌊Real.sqrt (Y / (v (π i) : ℝ))⌋₊),
        if ∑ i : Fin j, (e i : ℝ) * (k i : ℝ) * Real.sqrt (v (π i) : ℝ) = 0 then
          ∏ i : Fin j, (sumTwoSquares (v (π i) * k i ^ 2) : ℝ) / (k i : ℝ) ^ 2 else 0) =
      ∏ r : Fin s, ∑ er ∈ signTuples (ℓ r), ∑ kr ∈ Fintype.piFinset (fun _ : Fin (ℓ r) ↦
            Finset.Icc 1 ⌊Real.sqrt (Y / (v r : ℝ))⌋₊),
          if ∑ u : Fin (ℓ r), er u * (kr u : ℤ) = 0 then
            ∏ u : Fin (ℓ r), (sumTwoSquares (v r * kr u ^ 2) : ℝ) / (kr u : ℝ) ^ 2 else 0 := by
    symm; rw [Finset.prod_univ_sum]
    refine Finset.sum_nbij' (ψ ℤ) (ψ ℤ).symm (fun e' he' ↦ mem_signTuples_iff.mpr fun i ↦
        (mem_signTuples_iff.mp (Fintype.mem_piFinset.mp he' (Φ.symm i).1)) (Φ.symm i).2)
      (fun e he ↦ Fintype.mem_piFinset.mpr fun r ↦ mem_signTuples_iff.mpr fun u ↦
        (mem_signTuples_iff.mp he) (Φ ⟨r, u⟩))
      (fun _ _ ↦ (ψ ℤ).left_inv _) (fun _ _ ↦ (ψ ℤ).right_inv _) fun e' _ ↦ ?_
    rw [Finset.prod_univ_sum]
    refine Finset.sum_nbij' (ψ ℕ) (ψ ℕ).symm (fun k' hk' ↦ Fintype.mem_piFinset.mpr fun i ↦ by
        have hπi : π i = (Φ.symm i).1 := by conv_lhs => rw [← Φ.apply_symm_apply i]; exact hΦ _
        simpa [ψ, hπi] using Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hk'
          (Φ.symm i).1) (Φ.symm i).2) (fun k hk ↦ Fintype.mem_piFinset.mpr fun r ↦
        Fintype.mem_piFinset.mpr fun u ↦ by
        simpa [ψ, hΦ ⟨r, u⟩] using Fintype.mem_piFinset.mp hk (Φ ⟨r, u⟩))
      (fun _ _ ↦ (ψ ℕ).left_inv _) (fun _ _ ↦ (ψ ℕ).right_inv _) fun k' _ ↦ by
        by_cases hall : ∀ r : Fin s, ∑ u : Fin (ℓ r), e' r u * (k' r u : ℤ) = 0
        · simp only [(hbe e' k').mpr hall, ↓reduceIte]; rw [← Φ.prod_comp, Fintype.prod_sigma]
          exact Finset.prod_congr rfl fun r _ ↦ by
            simp only [hall r, ↓reduceIte]
            exact Finset.prod_congr rfl fun u _ ↦ by simp [hψ ℕ k', hΦ ⟨r, u⟩]
        · simp only [mt (hbe e' k').mp hall, ↓reduceIte]; push Not at hall; obtain ⟨r₀, hr₀⟩ := hall
          exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp only [hr₀, ↓reduceIte])
  rw [he_sum, show (-1 / (Real.sqrt 2 * Real.pi)) ^ j = ∏ r : Fin s, ((-1 : ℝ) ^ (ℓ r) *
      (1 / (Real.sqrt 2 * Real.pi)) ^ (ℓ r)) from (by
      rw [← (mem_posCompositions_iff.mp hℓ).2, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [← mul_pow]; congr 1; ring),
    show (∏ i : Fin j, (1 : ℝ) / (v (π i) : ℝ)) = ∏ r : Fin s,
      ((ArithmeticFunction.moebiusSq (v r) : ℝ) / (v r : ℝ) ^ (ℓ r)) from (by
      rw [← Φ.prod_comp, Fintype.prod_sigma]; exact Finset.prod_congr rfl fun r _ ↦ by
        simp [hΦ, ArithmeticFunction.moebiusSq_apply_of_squarefree (hv_sq r), Finset.prod_const]),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun r _ ↦ (truncatedMomentXi_def _ _ _).symm

private lemma zeroSum_sqrt_eq_sum_truncatedMomentXi (j : ℕ) (hj : 1 ≤ j) {Y : ℝ} (hY : 0 ≤ Y) :
    (-1 / (Real.sqrt 2 * Real.pi)) ^ j *
        ∑ e ∈ signTuples j, ∑ m ∈ Fintype.piFinset (fun _ : Fin j ↦ Finset.Icc 1 ⌊Y⌋₊),
          (if ∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ) = 0 then
            ∏ i : Fin j, (sumTwoSquares (m i) : ℝ) / (m i : ℝ) else 0) =
      ∑ s ∈ Finset.Icc 1 j, ∑ ℓ ∈ posCompositions j s,
        ((Nat.factorial j : ℝ) / ∏ r : Fin s, (Nat.factorial (ℓ r) : ℝ)) *
          ∑ v ∈ (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊Y⌋₊).filter StrictMono,
            ∏ r : Fin s, truncatedMomentXi (v r) (ℓ r) (Real.sqrt (Y / (v r : ℝ))) := by
  let S_sq := (Finset.Icc 1 ⌊Y⌋₊).filter Squarefree
  let B := (Finset.Icc 1 j).sigma fun s ↦ (posCompositions j s).sigma fun ℓ ↦
    ((Fintype.piFinset fun _ : Fin s ↦ S_sq).filter StrictMono).sigma fun _ ↦
      (Finset.univ : Finset (Fin j → Fin s)).filter
        (fun π ↦ ∀ r : Fin s, (Finset.univ.filter (fun i : Fin j ↦ π i = r)).card = ℓ r)
  let term : (Fin j → ℕ) → ℝ := fun a ↦ (-1 / (Real.sqrt 2 * Real.pi)) ^ j *
    (∏ i : Fin j, (1 : ℝ) / (a i : ℝ)) * ∑ e ∈ signTuples j, ∑ k ∈ Fintype.piFinset (fun i ↦
      Finset.Icc 1 ⌊Real.sqrt (Y / (a i : ℝ))⌋₊), if ∑ i, (e i : ℝ) * (k i : ℝ) *
        Real.sqrt (a i : ℝ) = 0 then ∏ i, (sumTwoSquares (a i * k i ^ 2) : ℝ) / (k i : ℝ) ^ 2 else 0
  have hpart : ∑ a ∈ Fintype.piFinset (fun _ : Fin j ↦ S_sq), term a = ∑ q ∈ B,
      term (fun i ↦ q.2.2.1 (q.2.2.2 i)) := by
    symm; refine Finset.sum_bij (fun q _ i ↦ q.2.2.1 (q.2.2.2 i)) (fun q hq ↦ by
      simp only [B, Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset] at hq
      exact Fintype.mem_piFinset.mpr fun i ↦ hq.2.2.1.1 _) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
      (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
    · rcases q₁ with ⟨s₁, ℓ₁, v₁, π₁⟩; rcases q₂ with ⟨s₂, ℓ₂, v₂, π₂⟩
      simp only [B, Finset.mem_sigma, Finset.mem_Icc, mem_posCompositions_iff, Finset.mem_filter,
        Fintype.mem_piFinset, Finset.mem_univ, true_and] at hq₁ hq₂
      have himg : Finset.image v₁ Finset.univ = Finset.image v₂ Finset.univ := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨r, _⟩ ↦ let ⟨i, hi⟩ := Finset.card_pos.mp (hq₁.2.2.2 r ▸ hq₁.2.1.1 r)
            ⟨π₂ i, (congrFun heq i).symm.trans (by dsimp only; rwa [(Finset.mem_filter.mp hi).2])⟩,
          fun ⟨r, _⟩ ↦ let ⟨i, hi⟩ := Finset.card_pos.mp (hq₂.2.2.2 r ▸ hq₂.2.1.1 r)
            ⟨π₁ i, (congrFun heq i).trans (by dsimp only; rwa [(Finset.mem_filter.mp hi).2])⟩⟩
      have hs : s₁ = s₂ := by rw [← Finset.card_fin s₁, ← Finset.card_image_of_injective Finset.univ
        hq₁.2.2.1.2.injective, himg, Finset.card_image_of_injective Finset.univ
        hq₂.2.2.1.2.injective, Finset.card_fin]
      subst hs
      have hv : v₁ = v₂ := (Finset.orderEmbOfFin_unique (by
          rw [Finset.card_image_of_injective _ hq₁.2.2.1.2.injective, Finset.card_fin])
        (fun r ↦ Finset.mem_image_of_mem _ (Finset.mem_univ r)) hq₁.2.2.1.2).trans
        (Finset.orderEmbOfFin_unique _ (fun r ↦
          himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)) hq₂.2.2.1.2).symm
      subst hv; have hπ : π₁ = π₂ := funext fun i ↦ hq₁.2.2.1.2.injective (congrFun heq i)
      subst hπ; have hℓ : ℓ₁ = ℓ₂ := funext fun r ↦ (hq₁.2.2.2 r).symm.trans (hq₂.2.2.2 r)
      subst hℓ; rfl
    · let I := Finset.image a Finset.univ; let v : Fin I.card → ℕ := I.orderEmbOfFin rfl
      have hm : ∀ i : Fin j, a i ∈ Set.range v := fun i ↦ by
        rw [show Set.range v = (I : Set ℕ) from Finset.range_orderEmbOfFin I rfl]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.mem_univ i))
      let π : Fin j → Fin I.card := fun i ↦ (hm i).choose
      have hπ_eq : ∀ i, v (π i) = a i := fun i ↦ (hm i).choose_spec
      refine ⟨⟨I.card, fun r ↦ (Finset.univ.filter fun i : Fin j ↦ π i = r).card, v, π⟩, ?_,
        funext hπ_eq⟩
      simp only [B, Finset.mem_sigma, Finset.mem_Icc, mem_posCompositions_iff, Finset.mem_filter,
        Fintype.mem_piFinset, Finset.mem_univ, true_and]
      refine ⟨⟨Finset.card_pos.mpr ⟨a ⟨0, hj⟩, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩,
          Finset.card_image_le.trans (by simp)⟩, ⟨fun r ↦ by
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem I rfl r)
            exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (I.orderEmbOfFin rfl).injective (by dsimp [v] at hπ_eq; rw [hπ_eq, hi])⟩⟩,
          by simpa using (Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ)
            (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm⟩,
        ⟨fun r ↦ by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem I rfl r)
                    dsimp [v]; rw [← hi]; exact Fintype.mem_piFinset.mp ha i,
          (I.orderEmbOfFin rfl).strictMono⟩, fun _ ↦ trivial⟩
  rw [show (-1 / (Real.sqrt 2 * Real.pi)) ^ j * ∑ e ∈ signTuples j,
      ∑ m ∈ Fintype.piFinset (fun _ : Fin j ↦ Finset.Icc 1 ⌊Y⌋₊),
        (if ∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ) = 0 then
          ∏ i : Fin j, (sumTwoSquares (m i) : ℝ) / (m i : ℝ) else 0) =
      ∑ a ∈ Fintype.piFinset (fun _ : Fin j ↦ S_sq), term a from (by
      simp_rw [zeroSum_sqrt_eq_sqfree_sum j hY]; rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by dsimp [term]; rw [← Finset.mul_sum, mul_assoc]),
    hpart, show ∑ q ∈ B, term (fun i ↦ q.2.2.1 (q.2.2.2 i)) = ∑ s ∈ Finset.Icc 1 j,
      ∑ ℓ ∈ posCompositions j s, ∑ v ∈ (Fintype.piFinset fun _ : Fin s ↦ S_sq).filter StrictMono,
        ∑ π ∈ (Finset.univ : Finset (Fin j → Fin s)).filter (fun π ↦ ∀ r : Fin s,
            (Finset.univ.filter (fun i : Fin j ↦ π i = r)).card = ℓ r),
          term (fun i ↦ v (π i)) from by simp only [B, Finset.sum_sigma']]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hmult : (((Finset.univ : Finset (Fin j → Fin s)).filter (fun π ↦ ∀ r : Fin s,
        (Finset.univ.filter (fun i : Fin j ↦ π i = r)).card = ℓ r)).card : ℝ) =
      (Nat.factorial j : ℝ) / ∏ r : Fin s, (Nat.factorial (ℓ r) : ℝ) := by
    rw [card_maps_with_fiber_cards ℓ (by rw [Fintype.card_fin, (mem_posCompositions_iff.mp hℓ).2])]
    have hsp := Nat.multinomial_spec Finset.univ ℓ; rw [(mem_posCompositions_iff.mp hℓ).2] at hsp
    rw [eq_div_iff (Finset.prod_ne_zero_iff.mpr fun r _ ↦
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (ℓ r))), mul_comm]; exact_mod_cast hsp
  rw [Finset.sum_congr rfl fun v hv ↦ by
      obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hv
      rw [Finset.sum_congr rfl fun π hπ ↦ fiber_sum_eq_prod_truncatedMomentXi hℓ hs
          (fun r ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp r)).2)
          (Finset.mem_filter.mp hπ).2, Finset.sum_const, nsmul_eq_mul, hmult], ← Finset.mul_sum]
  congr 1; refine Finset.sum_subset (fun v hv ↦ let ⟨hp, hs⟩ := Finset.mem_filter.mp hv
    Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp r)).1, hs⟩) fun v hv hnot ↦ by
    obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hv
    obtain ⟨r₀, hr₀⟩ : ∃ r : Fin s, ¬ Squarefree (v r) := by_contra fun hall ↦ hnot <| by
      push Not at hall; exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hp r, hall r⟩, hs⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (truncatedMomentXi_of_not_squarefree hr₀ _ _)

private lemma abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (x z U : ι → ℝ)
    (hx : ∀ i ∈ S, |x i| ≤ U i) (hz : ∀ i ∈ S, |z i| ≤ U i) :
    |∏ i ∈ S, x i - ∏ i ∈ S, z i| ≤ ∑ i₀ ∈ S, |x i₀ - z i₀| * ∏ i ∈ S.erase i₀, U i := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, show x a * ∏ i ∈ S, x i - z a * ∏ i ∈ S, z i =
      (x a - z a) * (∏ i ∈ S, x i) + z a * (∏ i ∈ S, x i - ∏ i ∈ S, z i) by ring]
    have h1 : |(x a - z a) * ∏ i ∈ S, x i| ≤ |x a - z a| * ∏ i ∈ S, U i := by
      rw [abs_mul, Finset.abs_prod]; exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun _ _ ↦ abs_nonneg _) fun i hi ↦ hx i (Finset.mem_insert_of_mem hi)) (abs_nonneg _)
    have h2 : |z a * (∏ i ∈ S, x i - ∏ i ∈ S, z i)| ≤
        U a * ∑ i₀ ∈ S, |x i₀ - z i₀| * ∏ i ∈ S.erase i₀, U i := by
      rw [abs_mul]; exact mul_le_mul (hz a (Finset.mem_insert_self a S))
        (ih (fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)))
        (abs_nonneg _) ((abs_nonneg _).trans (hz a (Finset.mem_insert_self a S)))
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i₀ hi₀ ↦ ?_
    rw [Finset.erase_insert_of_ne (fun h ↦ ha (by subst h; exact hi₀)),
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]; ring

private lemma exists_term_momentSeries_approx (j : ℕ) {s : ℕ} (_hs : s ∈ Finset.Icc 1 j)
    {ℓ : Fin s → ℕ} (hℓ : ℓ ∈ posCompositions j s) : ∃ K > 0, ∀ Y : ℝ, 2 ≤ Y →
      |(∑ v ∈ (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊Y⌋₊).filter StrictMono,
          ∏ r : Fin s, truncatedMomentXi (v r) (ℓ r) (Real.sqrt (Y / (v r : ℝ)))) -
        ∑' m : Fin s → ℕ, if StrictMono m then ∏ r, momentXi (m r + 1) (ℓ r) else 0| ≤
        K * Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3 := by
  obtain ⟨hℓ_pos, _⟩ := mem_posCompositions_iff.mp hℓ
  by_cases h1 : ∃ r : Fin s, ℓ r = 1
  · obtain ⟨r₀, hr₀⟩ := h1; refine ⟨1, one_pos, fun Y hY ↦ ?_⟩
    rw [Finset.sum_eq_zero fun _ _ ↦ Finset.prod_eq_zero (Finset.mem_univ r₀)
        (by rw [hr₀, truncatedMomentXi_one])]
    simp only [show ∀ m : Fin s → ℕ, ∏ r : Fin s, momentXi (m r + 1) (ℓ r) = 0 from fun m ↦
      Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [hr₀, momentXi_one]),
      ite_self, tsum_zero, sub_self, abs_zero]
    have : 0 ≤ Real.log Y := Real.log_nonneg (by linarith); positivity
  · push Not at h1; have hℓ2 : ∀ r, 2 ≤ ℓ r := fun r ↦ by have := hℓ_pos r; have := h1 r; omega
    choose C_tr hC_tr hbd_xt using fun r : Fin s ↦ abs_xi_and_trunc_le (ℓ r)
    choose C_df hC_df hbd_df using fun r : Fin s ↦ exists_abs_truncatedMomentXi_sub_le (ℓ r) (hℓ2 r)
    obtain ⟨_, _, hsum_32, _⟩ := exists_tsum_tail_sumTwoSquares_sq_div_three_halves
    obtain ⟨C_22, hC_22, hsum_22, htail_22⟩ := exists_tsum_tail_sumTwoSquares_sq_div_sq
    let S_32 := ∑' n : ℕ, (sumTwoSquares (n + 1) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)
    let S_22 := ∑' n : ℕ, (sumTwoSquares (n + 1) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2
    have hS32 : 0 ≤ S_32 := tsum_nonneg fun _ ↦ by positivity
    have hS22 : 0 ≤ S_22 := tsum_nonneg fun _ ↦ by positivity
    let B : Fin s → ℝ := fun r ↦ C_tr r * 9 ^ (ℓ r - 2)
    have hBp : ∀ r, 0 < B r := fun r ↦ by dsimp [B]; have := hC_tr r; positivity
    let K₁ := ∑ r₀ : Fin s,
      8 * C_df r₀ * 9 ^ (ℓ r₀ - 2) * S_32 * ∏ r ∈ Finset.univ.erase r₀, (B r * S_22)
    let K₂ := ∑ r₀ : Fin s, 32 * B r₀ * C_22 * ∏ r ∈ Finset.univ.erase r₀, (B r * S_22)
    have hK₁ : 0 ≤ K₁ := Finset.sum_nonneg fun r₀ _ ↦ mul_nonneg (by have := hC_df r₀; positivity)
      (Finset.prod_nonneg fun r _ ↦ mul_nonneg (hBp r).le hS22)
    have hK₂ : 0 ≤ K₂ := Finset.sum_nonneg fun r₀ _ ↦ mul_nonneg (by have := hBp r₀; positivity)
      (Finset.prod_nonneg fun r _ ↦ mul_nonneg (hBp r).le hS22)
    refine ⟨1 + K₁ + K₂, by linarith, fun Y hY ↦ ?_⟩; have hYp : 0 < Y := by linarith
    have hlYp : 0 < Real.log Y :=
      (Real.log_pos (by norm_num)).trans_le (Real.log_le_log (by norm_num) hY)
    have hpt : 0 ≤ Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3 := by positivity
    let M_Y := Fintype.piFinset (fun _ : Fin s ↦ Finset.range ⌊Y⌋₊)
    rw [show (∑ v ∈ (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊Y⌋₊).filter StrictMono,
          ∏ r, truncatedMomentXi (v r) (ℓ r) (Real.sqrt (Y / (v r : ℝ)))) = ∑ m ∈ M_Y,
        if StrictMono m then ∏ r, truncatedMomentXi (m r + 1) (ℓ r)
          (Real.sqrt (Y / ((m r + 1 : ℕ) : ℝ))) else 0 from by
      rw [← Finset.sum_filter]; symm; refine Finset.sum_nbij' (fun m r ↦ m r + 1)
        (fun v r ↦ v r - 1) (fun m hm ↦ let ⟨hp, hs⟩ := Finset.mem_filter.mp hm
          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_Icc.mpr
            ⟨Nat.succ_pos _, Finset.mem_range.mp (Fintype.mem_piFinset.mp hp r)⟩,
            fun _ _ h ↦ Nat.add_lt_add_right (hs h) 1⟩)
        (fun v hv ↦ let ⟨hp, hs⟩ := Finset.mem_filter.mp hv; Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun r ↦ Finset.mem_range.mpr
            (by have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp r); omega),
          fun a b h ↦ Nat.sub_lt_sub_right
            (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hp a)).1 (hs h)⟩)
        (fun _ _ ↦ funext fun _ ↦ Nat.add_sub_cancel _ 1) (fun v hv ↦ funext fun r ↦
          Nat.sub_add_cancel (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp
            (Finset.mem_filter.mp hv).1 r)).1) fun _ _ ↦ rfl]
    let u : Fin s → ℕ → ℝ := fun r n ↦
      B r * ((sumTwoSquares (n + 1) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2)
    have hun : ∀ r n, 0 ≤ u r n := fun r _ ↦ by dsimp [u]; have := hBp r; positivity
    have hsc : ∀ r n c, c ≤ C_tr r * (ArithmeticFunction.moebiusSq (n + 1) : ℝ) *
        ((sumTwoSquares (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ℓ r → c ≤ u r n := fun r n _ hc ↦
      hc.trans ((mul_le_mul (mul_le_of_le_one_right (hC_tr r).le (moebiusSq_le_one _))
        (r2_div_pow_le_sq_div_sq (hℓ2 r) (Nat.succ_pos n)) (by positivity) (hC_tr r).le).trans_eq
        (by dsimp [u, B]; ring))
    let w : Fin s → ℕ → ℝ := fun r₀ n ↦ 8 * C_df r₀ * 9 ^ (ℓ r₀ - 2) *
      ((sumTwoSquares (n + 1) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))
    have hwn : ∀ r₀ n, 0 ≤ w r₀ n := fun r₀ _ ↦ by dsimp [w]; have := hC_df r₀; positivity
    obtain ⟨hbs, hbt⟩ := single_replace_summable_and_tsum u w hun
      (fun r ↦ hsum_22.mul_left _) hwn fun r₀ ↦ hsum_32.mul_left _
    have hdiff : ∀ (r₀ : Fin s) {n : ℕ}, n < ⌊Y⌋₊ →
        |truncatedMomentXi (n + 1) (ℓ r₀) (Real.sqrt (Y / ((n + 1 : ℕ) : ℝ))) -
          momentXi (n + 1) (ℓ r₀)| ≤ Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3 * w r₀ n :=
      fun r₀ {n} hn ↦ by
        have hnp : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hC_df_r := hC_df r₀; let y₀ := Real.sqrt (Y / ((n + 1 : ℕ) : ℝ))
        have hy1 : 1 ≤ y₀ := by
          rw [Real.le_sqrt zero_le_one (div_nonneg hYp.le hnp.le), one_pow, one_le_div hnp]
          exact (Nat.cast_le.mpr (Nat.succ_le_of_lt hn)).trans (Nat.floor_le hYp.le)
        have hyY : y₀ ≤ Y := (Real.sqrt_le_sqrt (div_le_self hYp.le
          (by exact_mod_cast (Nat.succ_pos n : 1 ≤ n + 1)))).trans
          ((Real.sqrt_le_sqrt (by nlinarith : Y ≤ Y ^ 2)).trans_eq (Real.sqrt_sq hYp.le))
        have hinv : y₀⁻¹ = ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * Y ^ (-(1 / 2 : ℝ)) := by
          dsimp [y₀]; rw [Real.sqrt_eq_rpow, Real.div_rpow hYp.le hnp.le, inv_div, div_eq_mul_inv,
            ← Real.rpow_neg hYp.le]
        have hrp : (((sumTwoSquares (n + 1) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) *
            ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) =
            (sumTwoSquares (n + 1) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
          rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity), mul_assoc,
            ← Real.rpow_ofNat ((n + 1 : ℕ) : ℝ) 2, ← Real.rpow_add hnp]; norm_num
        have hlg : (Real.log (2 * y₀)) ^ 3 ≤ 8 * (Real.log Y) ^ 3 := (pow_le_pow_left₀
          (Real.log_nonneg (by linarith)) ((Real.log_le_log (by positivity) (by nlinarith : 2 * y₀ ≤
            Y ^ 2)).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])) 3).trans_eq (by ring)
        refine (hbd_df r₀ (n + 1) y₀ (Nat.succ_pos _) hy1).trans ?_; rw [hinv]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
            (moebiusSq_le_one (n + 1)) hC_df_r.le) (r2_div_pow_le_sq_div_sq (hℓ2 r₀)
            (Nat.succ_pos n)) (by positivity) (by positivity)) (by positivity)) hlg
          (pow_nonneg (Real.log_nonneg (by linarith)) 3) (by positivity)).trans_eq
          (by dsimp [w]; rw [← hrp]; ring)
    have hAB : |(∑ m ∈ M_Y, if StrictMono m then ∏ r, truncatedMomentXi (m r + 1) (ℓ r)
          (Real.sqrt (Y / ((m r + 1 : ℕ) : ℝ))) else 0) -
        ∑ m ∈ M_Y, if StrictMono m then ∏ r, momentXi (m r + 1) (ℓ r) else 0| ≤
        K₁ * Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3 := by
      rw [← Finset.sum_sub_distrib]
      have hd : ∀ m ∈ M_Y, |(if StrictMono m then ∏ r, truncatedMomentXi (m r + 1) (ℓ r)
              (Real.sqrt (Y / ((m r + 1 : ℕ) : ℝ))) else 0) -
            (if StrictMono m then ∏ r, momentXi (m r + 1) (ℓ r) else 0)| ≤
          Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3 *
            ∑ r₀ : Fin s, ∏ r : Fin s, if r = r₀ then w r₀ (m r) else u r (m r) := fun m hm ↦ by
        split_ifs
        · rw [Finset.mul_sum]
          refine (abs_prod_sub_prod_le Finset.univ _ _ (fun r ↦ u r (m r))
            (fun r _ ↦ hsc r _ _ (hbd_xt r (m r + 1) _ (Nat.succ_pos _)).2)
            (fun r _ ↦ hsc r _ _ (hbd_xt r (m r + 1) 0 (Nat.succ_pos _)).1)).trans
            (Finset.sum_le_sum fun r₀ _ ↦ ?_)
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), ite_eq_left_iff.mpr
              (fun h ↦ absurd rfl h), Finset.prod_congr rfl fun r hr ↦
              ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp hr).1), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hdiff r₀ (Finset.mem_range.mp
            (Fintype.mem_piFinset.mp hm r₀))) (Finset.prod_nonneg fun r _ ↦ hun r (m r))
        · rw [sub_self, abs_zero]; exact mul_nonneg hpt (Finset.sum_nonneg fun r₀ _ ↦
            Finset.prod_nonneg fun r _ ↦ by split_ifs <;> [exact hwn _ _; exact hun _ _])
      exact (((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hd)).trans_eq
        (Finset.mul_sum _ _ _).symm).trans ((mul_le_mul_of_nonneg_left ((hbs.sum_le_tsum M_Y
          fun m _ ↦ Finset.sum_nonneg fun r₀ _ ↦ Finset.prod_nonneg fun r _ ↦ by
            split_ifs <;> [exact hwn _ _; exact hun _ _]).trans_eq (hbt.trans
          (Finset.sum_congr rfl fun _ _ ↦ congrArg₂ (· * ·) tsum_mul_left
            (Finset.prod_congr rfl fun _ _ ↦ tsum_mul_left)))) hpt).trans_eq (by ring))
    have hfl_bd : (∑' n : ℕ, if ⌊Y⌋₊ ≤ n then (sumTwoSquares (n + 1) : ℝ) ^ 2 /
        ((n + 1 : ℕ) : ℝ) ^ 2 else 0) ≤ 32 * C_22 * Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3 := by
      have h12 : 1 ≤ 2 * Real.log Y :=
        by linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hY]
      have hfl : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hY2 : Y ≤ 2 * (⌊Y⌋₊ : ℝ) := by
        have : (2 : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast Nat.le_floor (by norm_num; linarith)
        linarith [Nat.lt_floor_add_one Y]
      have hinv2 : (⌊Y⌋₊ : ℝ)⁻¹ ≤ 2 * Y ^ (-(1 / 2 : ℝ)) :=
        ((inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr hfl)).mpr <| by
          calc (1 : ℝ) = Y⁻¹ * Y := (inv_mul_cancel₀ hYp.ne').symm
            _ ≤ Y⁻¹ * (2 * (⌊Y⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left hY2 (by positivity)
            _ = 2 * Y⁻¹ * (⌊Y⌋₊ : ℝ) := by ring).trans <| by
          rw [show (2 : ℝ) * Y⁻¹ = 2 * Y ^ (-1 : ℝ) by rw [Real.rpow_neg_one]]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) zero_le_two
      have hly : Real.log (2 * (⌊Y⌋₊ : ℝ)) ≤ 2 * Real.log Y := (Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.floor_le hYp.le) zero_le_two)).trans ((Real.log_mul
        two_ne_zero hYp.ne').trans_le (by linarith [Real.log_le_log (by norm_num) hY]))
      have hlg : 1 + Real.log (2 * (⌊Y⌋₊ : ℝ)) ≤ 16 * (Real.log Y) ^ 3 := by
        have hsq1 : 1 ≤ 4 * (Real.log Y) ^ 2 := by nlinarith [h12]
        nlinarith [h12, hly, mul_le_mul_of_nonneg_left hsq1 hlYp.le]
      rw [show (fun n : ℕ ↦ if ⌊Y⌋₊ ≤ n then (sumTwoSquares (n + 1) : ℝ) ^ 2 /
          ((n + 1 : ℕ) : ℝ) ^ 2 else 0) = fun n : ℕ ↦ if ⌊Y⌋₊ < n + 1 then
          (sumTwoSquares (n + 1) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 else 0 from funext fun n ↦ by
        simp only [Nat.lt_succ_iff]]
      exact (htail_22 ⌊Y⌋₊ hfl).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hinv2 hC_22.le) hlg
        (by linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * ⌊Y⌋₊) :
          (1 : ℝ) ≤ 2 * (⌊Y⌋₊ : ℝ))]) (by positivity)).trans_eq (by ring))
    have hBT : |(∑ m ∈ M_Y, if StrictMono m then ∏ r, momentXi (m r + 1) (ℓ r) else 0) -
        ∑' m : Fin s → ℕ, if StrictMono m then ∏ r, momentXi (m r + 1) (ℓ r) else 0| ≤
        K₂ * Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3 := by
      refine (abs_sum_piFinset_range_sub_tsum_le hun (fun r ↦ hsum_22.mul_left _) (fun m ↦ by
        split_ifs
        · rw [Finset.abs_prod]; exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
            fun r _ ↦ hsc r _ _ (hbd_xt r (m r + 1) 0 (Nat.succ_pos _)).1
        · rw [abs_zero]; exact Finset.prod_nonneg fun r _ ↦ hun r (m r)) ⌊Y⌋₊).trans ?_
      refine (Finset.sum_le_sum (f := fun r₀ ↦ (∑' n : ℕ, if ⌊Y⌋₊ ≤ n then u r₀ n else 0) *
          ∏ r ∈ Finset.univ.erase r₀, ∑' n : ℕ, u r n) (g := fun r₀ ↦
          (32 * B r₀ * C_22 * Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3) *
          ∏ r ∈ Finset.univ.erase r₀, (B r * S_22)) fun r₀ _ ↦ ?_).trans_eq (by
        dsimp only [K₂]; rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r₀ _ ↦ by ring)
      rw [Finset.prod_congr rfl (fun r _ ↦ (tsum_mul_left : (∑' n, u r n) = B r * S_22)),
        show (∑' n : ℕ, if ⌊Y⌋₊ ≤ n then u r₀ n else 0) = B r₀ * ∑' n : ℕ,
          if ⌊Y⌋₊ ≤ n then (sumTwoSquares (n + 1) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 else 0 by
          simp only [u, ← tsum_mul_left, mul_ite, mul_zero]]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfl_bd (hBp r₀).le)
        (Finset.prod_nonneg fun r _ ↦ mul_nonneg (hBp r).le hS22)).trans_eq (by ring)
    exact (abs_sub_le _ _ _).trans ((add_le_add hAB hBT).trans (by nlinarith))

private lemma exists_finset_sum_approx {α : Type*} (S : Finset α) (F G : α → ℝ → ℝ)
    (hbd : ∀ a ∈ S, ∃ C > 0, ∀ Y : ℝ, 2 ≤ Y →
      |F a Y - G a Y| ≤ C * Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3) : ∃ C > 0, ∀ Y : ℝ, 2 ≤ Y →
      |∑ a ∈ S, F a Y - ∑ a ∈ S, G a Y| ≤ C * Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3 := by
  choose C hCp hCb using fun q : {a // a ∈ S} ↦ hbd q.1 q.2
  have hsnn : 0 ≤ ∑ q ∈ S.attach, C q := Finset.sum_nonneg fun q _ ↦ (hCp q).le
  refine ⟨1 + ∑ q ∈ S.attach, C q, by linarith, fun Y hY ↦ ?_⟩
  rw [← Finset.sum_sub_distrib, ← Finset.sum_attach]
  have hnn : 0 ≤ Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3 := by
    have : 0 ≤ Real.log Y := Real.log_nonneg (by linarith); positivity
  exact (((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦
    (hCb q Y hY).trans_eq (mul_assoc _ _ _))).trans_eq (Finset.sum_mul _ _ _).symm).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hnn)

/-- Squarefree partition identity and $O(Y^{-1/2} (\log Y)^3)$ asymptotic (``,
``, ``): for every $j \ge 1$ and $Y \ge 2$, the zero-sum square-root
diagonal sum approximates `momentSeriesValue j` within $C_j Y^{-1/2} (\log Y)^3$. -/
theorem exists_zeroSum_sqrt_momentSeries_approx (j : ℕ) (hj : 1 ≤ j) :
    ∃ C > 0, ∀ Y : ℝ, 2 ≤ Y →
      |((-1 / (Real.sqrt 2 * Real.pi)) ^ j *
          ∑ e ∈ signTuples j,
            ∑ m ∈ Fintype.piFinset (fun _ : Fin j ↦ Finset.Icc 1 ⌊Y⌋₊),
              if ∑ i : Fin j, (e i : ℝ) * Real.sqrt (m i : ℝ) = 0 then
                ∏ i : Fin j, (sumTwoSquares (m i) : ℝ) / (m i : ℝ)
              else 0) -
        momentSeriesValue j| ≤ C * Y ^ (-(1 / 2 : ℝ)) * (Real.log Y) ^ 3 := by
  let F : (s : ℕ) → (Fin s → ℕ) → ℝ := fun s ℓ ↦
    (Nat.factorial j : ℝ) / ∏ r : Fin s, (Nat.factorial (ℓ r) : ℝ)
  obtain ⟨C, hC, hC_bd⟩ := exists_finset_sum_approx (Finset.Icc 1 j)
    (fun s Y ↦ ∑ ℓ ∈ posCompositions j s, F s ℓ *
      ∑ v ∈ (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊Y⌋₊).filter StrictMono,
        ∏ r : Fin s, truncatedMomentXi (v r) (ℓ r) (Real.sqrt (Y / (v r : ℝ))))
    (fun s _ ↦ ∑ ℓ ∈ posCompositions j s, F s ℓ *
      ∑' m : Fin s → ℕ, if StrictMono m then ∏ r : Fin s, momentXi (m r + 1) (ℓ r) else 0)
    fun s hs ↦ exists_finset_sum_approx (posCompositions j s)
      (fun ℓ Y ↦ F s ℓ * ∑ v ∈ (Fintype.piFinset fun _ : Fin s ↦ Finset.Icc 1 ⌊Y⌋₊).filter
        StrictMono, ∏ r : Fin s, truncatedMomentXi (v r) (ℓ r) (Real.sqrt (Y / (v r : ℝ))))
      (fun ℓ _ ↦ F s ℓ * ∑' m : Fin s → ℕ, if StrictMono m then
        ∏ r : Fin s, momentXi (m r + 1) (ℓ r) else 0)
      fun ℓ hℓ ↦ by
        obtain ⟨K, hK, hK_bd⟩ := exists_term_momentSeries_approx j hs hℓ
        have hF : 0 < F s ℓ := by dsimp [F]; positivity
        refine ⟨F s ℓ * K, mul_pos hF hK, fun Y hY ↦ ?_⟩
        rw [← mul_sub, abs_mul, abs_of_nonneg hF.le]
        exact (mul_le_mul_of_nonneg_left (hK_bd Y hY) hF.le).trans_eq (by ring)
  exact ⟨C, hC, fun Y hY ↦ by
    rw [zeroSum_sqrt_eq_sum_truncatedMomentXi j hj (by linarith), momentSeriesValue_def]
    exact hC_bd Y hY⟩

end Papers.arxiv_2110_10796

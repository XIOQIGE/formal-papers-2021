module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "Exact
   Limit Theorems for Restricted Integer Partitions", arXiv:2104.02692,
   https://arxiv.org/abs/2104.02692. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02692.DensityTransfer

import PaperLib.NumberTheory.Diophantine.FrobeniusThreshold
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Boundedness Guards, Frobenius Positivity, and Abel Summation Comparison

This module develops the unconditional `Filter.atTop` boundedness/coboundedness guards, Frobenius
eventual positivity ($1 \le p_A(n)$ when $\gcd(A) = 1$), Abel summation-by-parts bounds against
one-based prefix cardinalities $|A \cap \{1, \dots, k\}|$, and Boltzmann log-series estimates for
*Exact Limit Theorems for Restricted Integer Partitions* (`arXiv:2104.02692v1`) by Asaf Cohen and
Asaf Shapira.

## Main declarations

- **Boundedness guards and Frobenius eventual positivity**:
  `Papers.arxiv_2104_02692.log_restrictedCount_nonneg`,
  `Papers.arxiv_2104_02692.log_restrictedCount_le_log_partition`,
  `Papers.arxiv_2104_02692.log_restrictedCount_div_sqrt_nonneg`,
  `Papers.arxiv_2104_02692.log_restrictedCount_div_sqrt_le`,
  `Papers.arxiv_2104_02692.isBoundedUnder_le_log_restrictedCount_div_sqrt`,
  `Papers.arxiv_2104_02692.isCoboundedUnder_le_log_restrictedCount_div_sqrt`,
  `Papers.arxiv_2104_02692.isBoundedUnder_ge_log_restrictedCount_div_sqrt`,
  `Papers.arxiv_2104_02692.isCoboundedUnder_ge_log_restrictedCount_div_sqrt`,
  `Papers.arxiv_2104_02692.isBoundedUnder_le_log_restrictedCount_div_floor`,
  `Papers.arxiv_2104_02692.isCoboundedUnder_le_log_restrictedCount_div_floor`,
  `Papers.arxiv_2104_02692.isBoundedUnder_ge_log_restrictedCount_div_floor`,
  `Papers.arxiv_2104_02692.isCoboundedUnder_ge_log_restrictedCount_div_floor`,
  `Papers.arxiv_2104_02692.exists_forall_ge_one_le_restrictedCount`,
  `Papers.arxiv_2104_02692.eventually_one_le_restrictedCount_of_setGcd_eq_one`.
- **Abel summation and Boltzmann log-series estimates**:
  `Papers.arxiv_2104_02692.sum_ite_mem_le_of_prefixCardIcc_le`,
  `Papers.arxiv_2104_02692.le_sum_ite_mem_of_le_prefixCardIcc`,
  `Papers.arxiv_2104_02692.log_pos_le_two_mul_sqrt`,
  `Papers.arxiv_2104_02692.log_le_four_mul_sqrt_sqrt`,
  `Papers.arxiv_2104_02692.neg_log_one_sub_exp_neg_le`,
  `Papers.arxiv_2104_02692.summable_neg_log_boltzmann`,
  `Papers.arxiv_2104_02692.neg_log_boltzmann_nonneg`,
  `Papers.arxiv_2104_02692.antitone_neg_log_boltzmann`,
  `Papers.arxiv_2104_02692.log_boltzmannZ_le`,
  `Papers.arxiv_2104_02692.two_mul_pi_div_sqrt_six`.

## Source correspondence

- `main.tex` (``):
  Frobenius coprime representability and prefix-density Abel comparison underlying the restricted
  Boltzmann bounds in Section 1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_02692

open Nat.Partition Filter
open scoped BigOperators

/-! ### 1. Unconditional Boundedness Guards and Eventual Positivity -/

section GuardsAndFrobenius

/-- Pointwise nonnegativity $\log p_A(n) \ge 0$ in $\mathbb{R}$. -/
theorem log_restrictedCount_nonneg (A : Set ℕ) (n : ℕ) :
    0 ≤ Real.log (restrictedCount A n : ℝ) := by
  rcases Nat.eq_zero_or_pos (restrictedCount A n) with h0 | hpos
  · simp [h0]
  · exact Real.log_nonneg (by exact_mod_cast hpos)

/-- For every $A \subseteq \mathbb{N}$ and $n \in \mathbb{N}$, $\log p_A(n) \le \log p(n)$. -/
theorem log_restrictedCount_le_log_partition (A : Set ℕ) (n : ℕ) :
    Real.log (restrictedCount A n : ℝ) ≤ Real.log (Fintype.card (Nat.Partition n) : ℝ) := by
  rcases Nat.eq_zero_or_pos (restrictedCount A n) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := Nat.Partition n))
  · exact Real.log_le_log (Nat.cast_pos.mpr hpos)
      (Nat.cast_le.mpr (restrictedCount_le_card_partition A n))

/-- For every $A \subseteq \mathbb{N}$ and $n \in \mathbb{N}$, $0 \le \log p_A(n) / \sqrt{n}$. -/
theorem log_restrictedCount_div_sqrt_nonneg (A : Set ℕ) (n : ℕ) :
    0 ≤ Real.log (restrictedCount A n : ℝ) / Real.sqrt n :=
  div_nonneg (log_restrictedCount_nonneg A n) (Real.sqrt_nonneg n)

/-- Universal pointwise upper bound $\log p_A(n) / \sqrt{n} \le \pi \sqrt{2 / 3}$. -/
theorem log_restrictedCount_div_sqrt_le (A : Set ℕ) (n : ℕ) :
    Real.log (restrictedCount A n : ℝ) / Real.sqrt n ≤ Real.pi * Real.sqrt (2 / 3) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, Real.sqrt_zero, div_zero]; positivity
  · have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    calc Real.log (restrictedCount A n : ℝ) / Real.sqrt n
        ≤ (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) / Real.sqrt n :=
          div_le_div_of_nonneg_right
            ((log_restrictedCount_le_log_partition A n).trans (log_card_partition_le n)) hsn.le
      _ = Real.pi * Real.sqrt (2 / 3) := by
          rw [show 2 * (n : ℝ) / 3 = (2 / 3) * (n : ℝ) by ring, Real.sqrt_mul (by norm_num)]
          field_simp [hsn.ne']

/-- The sequence $n \mapsto \log p_A(n) / \sqrt{n}$ is bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_le_log_restrictedCount_div_sqrt (A : Set ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) / Real.sqrt n) :=
  isBoundedUnder_of ⟨Real.pi * Real.sqrt (2 / 3), log_restrictedCount_div_sqrt_le A⟩

/-- The sequence $n \mapsto \log p_A(n) / \sqrt{n}$ is cobounded above along `Filter.atTop`. -/
theorem isCoboundedUnder_le_log_restrictedCount_div_sqrt (A : Set ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) / Real.sqrt n) :=
  isCoboundedUnder_le_of_le atTop (log_restrictedCount_div_sqrt_nonneg A)

/-- The sequence $n \mapsto \log p_A(n) / \sqrt{n}$ is bounded below along `Filter.atTop`. -/
theorem isBoundedUnder_ge_log_restrictedCount_div_sqrt (A : Set ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) / Real.sqrt n) :=
  isBoundedUnder_of ⟨0, log_restrictedCount_div_sqrt_nonneg A⟩

/-- The sequence $n \mapsto \log p_A(n) / \sqrt{n}$ is cobounded below along `Filter.atTop`. -/
theorem isCoboundedUnder_ge_log_restrictedCount_div_sqrt (A : Set ℕ) :
    IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) / Real.sqrt n) :=
  isCoboundedUnder_ge_of_le atTop (log_restrictedCount_div_sqrt_le A)

/-- For $c > 0$, $\log p_A(n) / \log p(\lfloor c n \rfloor)$ is bounded above along `atTop`. -/
theorem isBoundedUnder_le_log_restrictedCount_div_floor (A : Set ℕ) {c : ℝ} (hc : 0 < c) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
      Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ)) :=
  isBoundedUnder_le_div_log_card_partition_floor hc
    (Eventually.of_forall (log_restrictedCount_le_log_partition A))

/-- For $c > 0$, $\log p_A(n) / \log p(\lfloor c n \rfloor)$ is cobounded above along `atTop`. -/
theorem isCoboundedUnder_le_log_restrictedCount_div_floor (A : Set ℕ) {c : ℝ} (hc : 0 < c) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
      Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ)) :=
  isCoboundedUnder_le_div_log_card_partition_floor hc
    (Eventually.of_forall (log_restrictedCount_nonneg A))

/-- For $c > 0$, $\log p_A(n) / \log p(\lfloor c n \rfloor)$ is bounded below along `atTop`. -/
theorem isBoundedUnder_ge_log_restrictedCount_div_floor (A : Set ℕ) {c : ℝ} (hc : 0 < c) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
      Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ)) :=
  isBoundedUnder_ge_div_log_card_partition_floor hc
    (Eventually.of_forall (log_restrictedCount_nonneg A))

/-- For $c > 0$, $\log p_A(n) / \log p(\lfloor c n \rfloor)$ is cobounded below along `atTop`. -/
theorem isCoboundedUnder_ge_log_restrictedCount_div_floor (A : Set ℕ) {c : ℝ} (hc : 0 < c) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ Real.log (restrictedCount A n : ℝ) /
      Real.log (Fintype.card (Nat.Partition ⌊c * (n : ℝ)⌋₊) : ℝ)) :=
  isCoboundedUnder_ge_div_log_card_partition_floor hc
    (Eventually.of_forall (log_restrictedCount_le_log_partition A))

/-- Frobenius threshold for restricted partitions: if $\gcd(A) = 1$, there exists $C \in \mathbb{N}$
such that $1 \le p_A(n)$ for every $n \ge C$. -/
theorem exists_forall_ge_one_le_restrictedCount {A : Set ℕ} (hA : Nat.setGcd A = 1) :
    ∃ C : ℕ, ∀ n ≥ C, 1 ≤ restrictedCount A n := by
  obtain ⟨F, hFA, hFgcd⟩ := exists_finset_subset_diff_zero_gcd_eq_one hA
  refine ⟨Nat.frobeniusConductor F, fun n hn ↦ one_le_restrictedCount_iff.mpr ?_⟩
  obtain ⟨c, hc⟩ := Nat.exists_sum_mul_of_ge_frobeniusConductor_of_gcd_eq_one hFgcd hn
  let parts : Multiset ℕ := ∑ s ∈ F, Multiset.replicate (c s) s
  have hpos : ∀ a ∈ parts, 0 < a := fun a ha ↦ by
    obtain ⟨s, hsF, has⟩ := Multiset.mem_sum.mp ha
    exact (Multiset.eq_of_mem_replicate has) ▸ Nat.pos_of_ne_zero (hFA (Finset.mem_coe.mpr hsF)).2
  have hsum : parts.sum = n := by
    dsimp only [parts]; rw [Multiset.sum_sum]
    simpa only [Multiset.sum_replicate, smul_eq_mul] using hc
  refine ⟨⟨parts, fun {a} ha ↦ hpos a ha, hsum⟩, fun a ha ↦ ?_⟩
  obtain ⟨s, hsF, has⟩ := Multiset.mem_sum.mp ha
  exact (Multiset.eq_of_mem_replicate has) ▸ (hFA (Finset.mem_coe.mpr hsF)).1

/-- If $\gcd(A) = 1$, then $1 \le p_A(n)$ eventually along `Filter.atTop`. -/
theorem eventually_one_le_restrictedCount_of_setGcd_eq_one {A : Set ℕ} (hA : Nat.setGcd A = 1) :
    ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ restrictedCount A n := by
  obtain ⟨C, hC⟩ := exists_forall_ge_one_le_restrictedCount hA
  exact Filter.eventually_atTop.mpr ⟨C, hC⟩

end GuardsAndFrobenius

/-! ### 2. Abel Summation and Boltzmann Log-Series Estimates -/

section AbelComparison

private lemma restrictedBoltzmann_sum_range_sub_mul_eq {C h : ℕ → ℝ} (hC0 : C 0 = 0) (n : ℕ) :
    ∑ j ∈ Finset.range n, (C (j + 1) - C j) * h j =
      C n * h n + ∑ j ∈ Finset.range n, C (j + 1) * (h j - h (j + 1)) := by
  induction n with
  | zero => simp [hC0]
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

private lemma restrictedBoltzmann_sum_diff_mul_le_of_antitone {C D h : ℕ → ℝ}
    (hC0 : C 0 = 0) (hD0 : D 0 = 0) {n : ℕ} (hh_nn : ∀ j, 0 ≤ h j) (hh_anti : Antitone h)
    (hle : ∀ k, 1 ≤ k → k ≤ n → C k ≤ D k) :
    ∑ j ∈ Finset.range n, (C (j + 1) - C j) * h j ≤
      ∑ j ∈ Finset.range n, (D (j + 1) - D j) * h j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [restrictedBoltzmann_sum_range_sub_mul_eq hC0 n,
      restrictedBoltzmann_sum_range_sub_mul_eq hD0 n]
    refine _root_.add_le_add (by nlinarith [hle n hn le_rfl, hh_nn n])
      (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_lt : j < n := Finset.mem_range.mp hj
    nlinarith [hle (j + 1) (by omega) (by omega), sub_nonneg.mpr (hh_anti (Nat.le_succ j))]

private lemma prefixCardIcc_succ_sub_cast (A : Set ℕ) [DecidablePred (· ∈ A)] (j : ℕ) :
    (Dynamics.prefixCardIcc A (j + 1) : ℝ) - (Dynamics.prefixCardIcc A j : ℝ) =
      if j + 1 ∈ A then 1 else 0 := by
  rw [Dynamics.prefixCardIcc_eq_card_filter, Dynamics.prefixCardIcc_eq_card_filter]
  have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : j + 1 ∉ Finset.Icc 1 j := by simp
  rw [hIcc, Finset.filter_insert]
  split_ifs with hmem
  · rw [Finset.card_insert_of_notMem (fun h ↦ hnot (Finset.mem_of_mem_filter _ h)), Nat.cast_add,
      Nat.cast_one, add_sub_cancel_left]
  · rw [sub_self]

private lemma sum_ite_mem_eq_sum_prefixCardIcc_diff (A : Set ℕ) [DecidablePred (· ∈ A)]
    (h : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, if j + 1 ∈ A then h j else 0) =
      ∑ j ∈ Finset.range n,
        ((Dynamics.prefixCardIcc A (j + 1) : ℝ) - (Dynamics.prefixCardIcc A j : ℝ)) * h j := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [prefixCardIcc_succ_sub_cast A j]; split_ifs <;> ring

/-- Abel summation upper bound: if $h : \mathbb{N} \to \mathbb{R}$ is nonnegative and antitone and
$|A \cap \{1, \dots, k\}| \le \gamma k$ for all $k \ge N_0$ ($\gamma \ge 0$), then
$\sum_{j < n,\, j + 1 \in A} h(j) \le N_0 h(0) + \gamma \sum_{j < n} h(j)$. -/
theorem sum_ite_mem_le_of_prefixCardIcc_le {A : Set ℕ} [DecidablePred (· ∈ A)]
    {h : ℕ → ℝ} {γ : ℝ} {N₀ : ℕ} (hγ : 0 ≤ γ) (hh_nn : ∀ j, 0 ≤ h j) (hh_anti : Antitone h)
    (hN₀ : ∀ k ≥ N₀, (Dynamics.prefixCardIcc A k : ℝ) ≤ γ * (k : ℝ)) (n : ℕ) :
    (∑ j ∈ Finset.range n, if j + 1 ∈ A then h j else 0) ≤
      (N₀ : ℝ) * h 0 + γ * ∑ j ∈ Finset.range n, h j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    exact mul_nonneg (Nat.cast_nonneg N₀) (hh_nn 0)
  · let C : ℕ → ℝ := fun k ↦ (Dynamics.prefixCardIcc A k : ℝ)
    let D : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (N₀ : ℝ) + γ * (k : ℝ)
    have hCD : ∀ k, 1 ≤ k → k ≤ n → C k ≤ D k := fun k hk1 _ ↦ by
      have hk0 : k ≠ 0 := by omega
      simp only [C, D, hk0, ↓reduceIte]
      by_cases hkN : N₀ ≤ k
      · linarith [hN₀ k hkN, Nat.cast_nonneg (α := ℝ) N₀]
      · have hle_k : (Dynamics.prefixCardIcc A k : ℝ) ≤ (N₀ : ℝ) := by
          exact_mod_cast (Dynamics.prefixCardIcc_le A k).trans (by omega : k ≤ N₀)
        linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) k)]
    have hab := restrictedBoltzmann_sum_diff_mul_le_of_antitone (by simp [C]) rfl hh_nn hh_anti hCD
    rw [← sum_ite_mem_eq_sum_prefixCardIcc_diff A h n] at hab
    refine hab.trans_eq ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hD_step : ∀ j : ℕ, D (j + 1 + 1) - D (j + 1) = γ := fun j ↦ by
      simp only [D, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
    rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ' _ m,
      show D (0 + 1) - D 0 = (N₀ : ℝ) + γ by simp [D],
      Finset.sum_congr rfl fun j _ ↦ by rw [hD_step j], ← Finset.mul_sum]; ring

/-- Abel summation lower bound: if $h : \mathbb{N} \to \mathbb{R}$ is nonnegative and antitone and
$\delta k \le |A \cap \{1, \dots, k\}|$ for all $k \ge N_0$ ($\delta \ge 0$), then for $n \ge 1$,
$\delta \sum_{j < n} h(j) - \delta N_0 h(0) \le \sum_{j < n,\, j + 1 \in A} h(j)$. -/
theorem le_sum_ite_mem_of_le_prefixCardIcc {A : Set ℕ} [DecidablePred (· ∈ A)]
    {h : ℕ → ℝ} {δ : ℝ} {N₀ : ℕ} (hδ : 0 ≤ δ) (hh_nn : ∀ j, 0 ≤ h j) (hh_anti : Antitone h)
    (hN₀ : ∀ k ≥ N₀, δ * (k : ℝ) ≤ (Dynamics.prefixCardIcc A k : ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    δ * (∑ j ∈ Finset.range n, h j) - δ * (N₀ : ℝ) * h 0 ≤
      ∑ j ∈ Finset.range n, if j + 1 ∈ A then h j else 0 := by
  let C : ℕ → ℝ := fun k ↦ if k = 0 then 0 else δ * (k : ℝ) - δ * (N₀ : ℝ)
  let D : ℕ → ℝ := fun k ↦ (Dynamics.prefixCardIcc A k : ℝ)
  have hCD : ∀ k, 1 ≤ k → k ≤ n → C k ≤ D k := fun k hk1 _ ↦ by
    have hk0 : k ≠ 0 := by omega
    simp only [C, D, hk0, ↓reduceIte]
    by_cases hkN : N₀ ≤ k
    · linarith [hN₀ k hkN, mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) N₀)]
    · have hk_le : (k : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (by omega)
      exact (by nlinarith : δ * (k : ℝ) - δ * (N₀ : ℝ) ≤ 0).trans (Nat.cast_nonneg _)
  have hab := restrictedBoltzmann_sum_diff_mul_le_of_antitone rfl (by simp [D]) hh_nn hh_anti hCD
  rw [← sum_ite_mem_eq_sum_prefixCardIcc_diff A h n] at hab
  refine le_trans ?_ hab
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hC_step : ∀ j : ℕ, C (j + 1 + 1) - C (j + 1) = δ := fun j ↦ by
    simp only [C, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
  have hrhs : ∑ j ∈ Finset.range (m + 1), (C (j + 1) - C j) * h j =
      δ * (∑ j ∈ Finset.range (m + 1), h j) - δ * (N₀ : ℝ) * h 0 := by
    rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ' _ m,
      show C (0 + 1) - C 0 = δ - δ * (N₀ : ℝ) by simp [C],
      Finset.sum_congr rfl fun j _ ↦ by rw [hC_step j], ← Finset.mul_sum]
    ring
  exact hrhs.symm.le

/-- Square-root upper bound $\log y \le 2 \sqrt{y}$ for every $y > 0$. -/
theorem log_pos_le_two_mul_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y :=
    (Real.log_le_sub_one_of_pos hs_pos).trans (by linarith)
  linarith [Real.log_sqrt hy.le]

/-- Fourth-root upper bound $\log y \le 4 \sqrt{\sqrt{y}}$ for every $y > 0$. -/
theorem log_le_four_mul_sqrt_sqrt {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * Real.sqrt (Real.sqrt y) := by
  have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 := log_pos_le_two_mul_sqrt hs_pos
  linarith [Real.log_sqrt hy.le]

/-- For every $t \in (0, 1]$, $-\log(1 - e^{-t}) \le 2 \sqrt{2 / t}$. -/
theorem neg_log_one_sub_exp_neg_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    -Real.log (1 - Real.exp (-t)) ≤ 2 * Real.sqrt (2 / t) := by
  have hgap : t / 2 ≤ 1 - Real.exp (-t) := by
    have hmul : (1 + t) * Real.exp (-t) ≤ 1 := by
      calc (1 + t) * Real.exp (-t)
          ≤ Real.exp t * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_le : Real.exp (-t) ≤ 1 / (1 + t) :=
      (le_div_iff₀ (by linarith)).mpr (by rwa [mul_comm])
    have h1t_pos : 0 < 1 + t := by linarith
    have hfrac : t / 2 ≤ 1 - 1 / (1 + t) := by
      rw [show 1 - 1 / (1 + t) = t / (1 + t) by field_simp [h1t_pos.ne']; ring]
      exact div_le_div_of_nonneg_left ht0.le h1t_pos (by linarith)
    linarith
  calc -Real.log (1 - Real.exp (-t))
      ≤ -Real.log (t / 2) := neg_le_neg (Real.log_le_log (by positivity) hgap)
    _ = Real.log (2 / t) := by rw [← Real.log_inv, inv_div]
    _ ≤ 2 * Real.sqrt (2 / t) := log_pos_le_two_mul_sqrt (by positivity)

/-- For $t > 0$, $j \mapsto -\log(1 - e^{-t(j + 1)})$ is summable over $\mathbb{N}$. -/
theorem summable_neg_log_boltzmann {t : ℝ} (ht : 0 < t) :
    Summable (fun j : ℕ ↦ -Real.log (1 - Real.exp (-t * (j + 1)))) :=
  (Real.summable_log_one_add_of_summable (summable_exp_neg_mul_succ ht).neg).neg

/-- For $t > 0$ and every $j \in \mathbb{N}$, $0 \le -\log(1 - e^{-t(j + 1)})$. -/
theorem neg_log_boltzmann_nonneg {t : ℝ} (ht : 0 < t) (j : ℕ) :
    0 ≤ -Real.log (1 - Real.exp (-t * (j + 1))) :=
  neg_nonneg.mpr <| Real.log_nonpos
    (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).le)
    (by linarith [Real.exp_pos (-t * (j + 1))])

/-- For $t > 0$, the sequence $j \mapsto -\log(1 - e^{-t(j + 1)})$ is antitone on $\mathbb{N}$. -/
theorem antitone_neg_log_boltzmann {t : ℝ} (ht : 0 < t) :
    Antitone (fun j : ℕ ↦ -Real.log (1 - Real.exp (-t * (j + 1)))) := fun i j hij ↦ by
  have hij_r : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  refine neg_le_neg (Real.log_le_log ?_ (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1))
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))

/-- Upper bound $\log Z(t) \le \pi^2 / (6 t)$ on Euler's partition generating function ($t > 0$). -/
theorem log_boltzmannZ_le {t : ℝ} (ht : 0 < t) :
    Real.log (boltzmannZ t) ≤ Real.pi ^ 2 / (6 * t) := by
  rw [le_div_iff₀ (by positivity)]
  calc Real.log (boltzmannZ t) * (6 * t) = 6 * (t * Real.log (boltzmannZ t)) := by ring
    _ ≤ 6 * (Real.pi ^ 2 / 6) := mul_le_mul_of_nonneg_left (mul_log_boltzmannZ_le ht) (by norm_num)
    _ = Real.pi ^ 2 := by ring

/-- Algebraic normalization $2 (\pi / \sqrt{6}) = \pi \sqrt{2 / 3}$. -/
theorem two_mul_pi_div_sqrt_six : 2 * (Real.pi / Real.sqrt 6) = Real.pi * Real.sqrt (2 / 3) := by
  have hs6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
    rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hs6, Real.sqrt_div (by norm_num) 3]; field_simp [hs2_ne, hs3_ne]; nlinarith [hs2]

end AbelComparison

end Papers.arxiv_2104_02692

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Verma, Mark Lewis, "Variable Reduction
   For Quadratic Unconstrained Binary Optimization", arXiv:2105.07032,
   https://arxiv.org/abs/2105.07032. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07032.Defs

/-!
# Binary Slack Variable Encoding and Augmented QUBO Formulation

This module formalizes the binary slack-variable reformulation of linear inequality constraints in
Quadratic Unconstrained Binary Optimization (`arXiv:2105.07032v1`, Section 1, lines 131–136, and
Section 2, lines 152–163):

1. **Sign-reversal complement substitution (`complementNegCoeffs`)**: For an inequality
   $a^\top x \le b$ with arbitrary integer coefficients $a_i \in \mathbb{Z}$, substituting
   $y_i = 1 - x_i$ whenever $a_i < 0$ produces an equivalent binary linear inequality
   $|a|^\top y \le b - \sum_{a_i < 0} a_i$ with non-negative integer coefficients.
2. **Naive one-hot slack variable coverage (`naiveSlackVal`, `exists_oneHot_naiveSlackVal_eq`)**:
   Using $b + 1$ binary slack variables with weights $0, 1, \dots, b$ and the one-hot constraint
   $\sum_{k=0}^b s_k = 1$ covers every integer slack value in $[0, b]$.
3. **Binary power-of-two slack range coverage and constant padding (`sum_two_pow_fin`,
   `exists_isBinaryVec_binaryAncillaVal_eq_nat`, `binaryAncillaVal_injective_on_isBinaryVec`,
   `le_iff_exists_padded_binaryAncilla`)**: $m$ binary slack variables $s \in \{0,1\}^m$ with
   $D s = \sum_{j=0}^{m-1} 2^j s_j$ bijectively represent every integer in $[0, 2^m - 1]$.
   For a general right-hand side $b \in \mathbb{N}$ with $m = \lceil \log_2(b + 1) \rceil$ and
   constant offset $c = (2^m - 1) - b \ge 0$, $v \le b$ holds if and only if $v + c = D s$ for a
   unique binary slack vector $s \in \{0,1\}^m$.
4. **Augmented $(n + m) \times (n + m)$ QUBO matrix (`augmentedQuboMatrix`)**: Using binary
   idempotence $z_k^2 = z_k$ for $z_k \in \{0, 1\}$, the penalized objective
   $x^\top Q x + M (a^\top x + c - D s)^2$ equals $(x, s)^\top \tilde{Q} (x, s) + M c^2$ for an
   explicit $(n + m) \times (n + m)$ matrix $\tilde{Q}$ (`quboObj_augmentedQuboMatrix`).

## Main declarations

- `Papers.arxiv_2105_07032.complementNegCoeffs`,
  `Papers.arxiv_2105_07032.mem_baseFeasibleSet_iff_complementNegCoeffs`: complement substitution
  converting arbitrary integer linear constraints to non-negative coefficients.
- `Papers.arxiv_2105_07032.naiveSlackVal`,
  `Papers.arxiv_2105_07032.exists_oneHot_naiveSlackVal_eq`,
  `Papers.arxiv_2105_07032.eq_nat_of_oneHot_naiveSlackVal`,
  `Papers.arxiv_2105_07032.le_iff_exists_oneHot_naiveSlackVal_eq`,
  `Papers.arxiv_2105_07032.example_section1_knapsack15`: naive $O(b + 1)$ one-hot slack
  encoding and Section 1 knapsack example.
- `Papers.arxiv_2105_07032.sum_two_pow_fin`,
  `Papers.arxiv_2105_07032.binaryAncillaVal_le_of_isBinaryVec`,
  `Papers.arxiv_2105_07032.exists_isBinaryVec_binaryAncillaVal_eq_nat`,
  `Papers.arxiv_2105_07032.binaryAncillaVal_injective_on_isBinaryVec`,
  `Papers.arxiv_2105_07032.le_iff_exists_padded_binaryAncilla`: logarithmic binary slack coverage
  and constant padding characterization.
- `Papers.arxiv_2105_07032.augmentedRealQuboMatrix`,
  `Papers.arxiv_2105_07032.quboObj_augmentedRealQuboMatrix`,
  `Papers.arxiv_2105_07032.isSymm_augmentedRealQuboMatrix`,
  `Papers.arxiv_2105_07032.augmentedQuboMatrix`,
  `Papers.arxiv_2105_07032.quboObj_augmentedQuboMatrix`,
  `Papers.arxiv_2105_07032.augmentedTransformedQuboMatrix`,
  `Papers.arxiv_2105_07032.quboObj_augmentedTransformedQuboMatrix`,
  `Papers.arxiv_2105_07032.addedQuadraticPairs`: explicit $(n + m) \times (n + m)$ augmented
  QUBO matrix identities, symmetry preservation, and quadratic interaction count.
-/

public section

open Set Finset PaperLib
open scoped Matrix

namespace Papers.arxiv_2105_07032

/-! ### Complement Variable Substitution for Negative Coefficients -/

section ComplementPointwise

variable {n : Type*}

/-- Complement substitution $y_i = 1 - x_i$ on indices where $a_i < 0$, and $y_i = x_i$ where
$0 \le a_i$ (`ReducedSlacksv8.tex`, lines 131 and 152). -/
@[expose] def complementNegCoeffs (a : n → ℤ) (x : n → ℝ) : n → ℝ :=
  fun i ↦ if a i < 0 then 1 - x i else x i

lemma complementNegCoeffs_def (a : n → ℤ) (x : n → ℝ) :
    complementNegCoeffs a x = fun i ↦ if a i < 0 then 1 - x i else x i :=
  rfl

@[simp, grind =]
lemma complementNegCoeffs_apply (a : n → ℤ) (x : n → ℝ) (i : n) :
    complementNegCoeffs a x i = if a i < 0 then 1 - x i else x i :=
  rfl

/-- The complement substitution preserves membership in `{0, 1}^n`. -/
theorem isBinaryVec_complementNegCoeffs (a : n → ℤ) {x : n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    UnitCommitment.IsBinaryVec (complementNegCoeffs a x) := by
  rw [UnitCommitment.isBinaryVec_iff] at hx ⊢
  intro i
  simp only [complementNegCoeffs_apply]
  split_ifs
  · rcases hx i with h | h
    · right; simp [h]
    · left; simp [h]
  · exact hx i

/-- Applying the complement substitution twice recovers the original vector. -/
theorem complementNegCoeffs_involutive (a : n → ℤ) :
    Function.Involutive (complementNegCoeffs a) := by
  intro x
  ext i
  simp only [complementNegCoeffs_apply]
  split_ifs <;> ring

/-- Entrywise absolute value $|a_i| \ge 0$ of linear constraint coefficients. -/
@[expose] def absCoeffs (a : n → ℤ) : n → ℤ :=
  fun i ↦ |a i|

lemma absCoeffs_def (a : n → ℤ) : absCoeffs a = fun i ↦ |a i| :=
  rfl

@[simp, grind =]
lemma absCoeffs_apply (a : n → ℤ) (i : n) : absCoeffs a i = |a i| :=
  rfl

lemma absCoeffs_nonneg (a : n → ℤ) (i : n) : 0 ≤ absCoeffs a i :=
  abs_nonneg (a i)

end ComplementPointwise

section ComplementFinite

variable {n : Type*} [Fintype n]

/-- Adjusted right-hand side $b - \sum_{a_i < 0} a_i$ under the complement substitution
$y_i = 1 - x_i$. -/
@[expose] def shiftNegBound (a : n → ℤ) (b : ℤ) : ℤ :=
  b - ∑ i : n, if a i < 0 then a i else 0

lemma shiftNegBound_def (a : n → ℤ) (b : ℤ) :
    shiftNegBound a b = b - ∑ i : n, if a i < 0 then a i else 0 :=
  rfl

/-- Algebraic identity for complement substitution:
$|a|^\top y = a^\top x - \sum_{a_i < 0} a_i$. -/
theorem intLinForm_complementNegCoeffs (a : n → ℤ) (x : n → ℝ) :
    intLinForm (absCoeffs a) (complementNegCoeffs a x) =
      intLinForm a x - (∑ i : n, if a i < 0 then (a i : ℝ) else 0) := by
  simp only [intLinForm_apply, absCoeffs_apply, complementNegCoeffs_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : a i < 0
  · simp only [hi, ↓reduceIte, Int.cast_abs, abs_of_neg (Int.cast_lt_zero.mpr hi)]
    ring
  · have hge : (0 : ℝ) ≤ (a i : ℝ) := Int.cast_nonneg (le_of_not_gt hi)
    simp only [hi, ↓reduceIte, Int.cast_abs, abs_of_nonneg hge]
    ring

/-- Equivalence of feasibility under complement substitution `y_i = 1 - x_i`: every integer linear
inequality `aᵀ x ≤ b` is equivalent to `|a|ᵀ y ≤ shiftNegBound a b` with non-negative
coefficients. -/
theorem mem_baseFeasibleSet_iff_complementNegCoeffs (a : n → ℤ) (b : ℤ) (x : n → ℝ) :
    x ∈ baseFeasibleSet a b ↔
      complementNegCoeffs a x ∈ baseFeasibleSet (absCoeffs a) (shiftNegBound a b) := by
  simp only [mem_baseFeasibleSet_iff, intLinForm_complementNegCoeffs, shiftNegBound_def,
    Int.cast_sub, Int.cast_sum, Int.cast_ite, Int.cast_zero]
  constructor
  · rintro ⟨hx, hle⟩
    exact ⟨isBinaryVec_complementNegCoeffs a hx, by linarith⟩
  · rintro ⟨hy, hle⟩
    have hx : UnitCommitment.IsBinaryVec x :=
      complementNegCoeffs_involutive a x ▸ isBinaryVec_complementNegCoeffs a hy
    exact ⟨hx, by linarith⟩

end ComplementFinite

/-! ### Naive One-Hot Slack Variable Coverage -/

section NaiveOneHotSlack

/-- Naive one-hot slack value $\sum_{k=0}^b k \, s_k$ using $b + 1$ binary slack variables
(`ReducedSlacksv8.tex`, line 133). -/
@[expose] def naiveSlackVal {b : ℕ} (s : Fin (b + 1) → ℝ) : ℝ :=
  ∑ k : Fin (b + 1), (k : ℝ) * s k

lemma naiveSlackVal_def {b : ℕ} (s : Fin (b + 1) → ℝ) :
    naiveSlackVal s = ∑ k : Fin (b + 1), (k : ℝ) * s k :=
  rfl

@[simp, grind =]
lemma naiveSlackVal_apply {b : ℕ} (s : Fin (b + 1) → ℝ) :
    naiveSlackVal s = ∑ k : Fin (b + 1), (k : ℝ) * s k :=
  rfl

/-- Every integer `v ≤ b` is realized by a one-hot binary vector `s : Fin (b + 1) → ℝ`
(`ReducedSlacksv8.tex`, line 133). -/
theorem exists_oneHot_naiveSlackVal_eq {v b : ℕ} (hv : v ≤ b) :
    ∃ s : Fin (b + 1) → ℝ,
      UnitCommitment.IsBinaryVec s ∧ (∑ k : Fin (b + 1), s k = 1) ∧ naiveSlackVal s = (v : ℝ) := by
  let k₀ : Fin (b + 1) := ⟨v, Nat.lt_succ_of_le hv⟩
  refine ⟨fun k ↦ if k = k₀ then 1 else 0, ?_, ?_, ?_⟩
  · rw [UnitCommitment.isBinaryVec_iff]
    intro k
    split_ifs <;> simp
  · simp [Finset.sum_ite_eq']
  · simp [naiveSlackVal_apply, k₀]

/-- Any one-hot binary vector `s : Fin (b + 1) → ℝ` with `∑ k, s k = 1` evaluates under
`naiveSlackVal` to an integer `v ≤ b` (`ReducedSlacksv8.tex`, line 133). -/
theorem eq_nat_of_oneHot_naiveSlackVal {b : ℕ} {s : Fin (b + 1) → ℝ}
    (hs : UnitCommitment.IsBinaryVec s) (hsum : ∑ k : Fin (b + 1), s k = 1) :
    ∃ v : ℕ, v ≤ b ∧ naiveSlackVal s = (v : ℝ) := by
  have hex : ∃ k₀ : Fin (b + 1), s k₀ = 1 := by
    by_contra hnone
    simp only [not_exists] at hnone
    have hzero : ∀ k : Fin (b + 1), s k = 0 := fun k ↦
      ((UnitCommitment.isBinaryVec_iff s).mp hs k).resolve_right (hnone k)
    have hsum0 : ∑ k : Fin (b + 1), s k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hzero k
    linarith
  obtain ⟨k₀, hk₀⟩ := hex
  have hother : ∀ k : Fin (b + 1), k ≠ k₀ → s k = 0 := by
    have herase : s k₀ + ∑ k ∈ Finset.univ.erase k₀, s k = ∑ k : Fin (b + 1), s k :=
      Finset.add_sum_erase Finset.univ s (Finset.mem_univ k₀)
    have herase_zero : ∑ k ∈ Finset.univ.erase k₀, s k = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hs.nonneg k).mp herase_zero
    intro k hk
    exact hall k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  refine ⟨(k₀ : ℕ), Nat.lt_succ_iff.mp k₀.isLt, ?_⟩
  rw [naiveSlackVal_apply,
    ← Finset.add_sum_erase Finset.univ (fun k : Fin (b + 1) ↦ (k : ℝ) * s k)
      (Finset.mem_univ k₀)]
  have herase_val : ∑ k ∈ Finset.univ.erase k₀, (k : ℝ) * s k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [hother k (Finset.mem_erase.mp hk).1, mul_zero]
  rw [hk₀, mul_one, herase_val, add_zero]

/-- Exact characterization of the naive one-hot slack encoding (`ReducedSlacksv8.tex`, line 133):
`v ≤ b` holds if and only if `v` is realized by a one-hot binary vector
`s : Fin (b + 1) → ℝ`. -/
theorem le_iff_exists_oneHot_naiveSlackVal_eq (v b : ℕ) :
    v ≤ b ↔ ∃ s : Fin (b + 1) → ℝ,
      UnitCommitment.IsBinaryVec s ∧ (∑ k : Fin (b + 1), s k = 1) ∧ naiveSlackVal s = (v : ℝ) := by
  refine ⟨exists_oneHot_naiveSlackVal_eq, ?_⟩
  rintro ⟨s, hs, hsum, hval⟩
  obtain ⟨w, hw_le, hw_eq⟩ := eq_nat_of_oneHot_naiveSlackVal hs hsum
  have hcast : (v : ℝ) = (w : ℝ) := by linarith
  exact (Nat.cast_injective hcast) ▸ hw_le

/-- Worked Section 1 knapsack constraint (`ReducedSlacksv8.tex`, line 133):
for $x_1 + 2 x_2 + 6 x_3 + 10 x_4 \le 15$ ($b = 15$), the logarithmic binary slack encoding
requires `minSlackVars 15 = 4` binary slack variables with `slackPadding 15 = 0` covering
$[0, 2^4 - 1] = [0, 15]$ (versus $15 + 1 = 16$ variables for the naive one-hot encoding), and both
$(1, 1, 1, 0)$ and $(0, 1, 0, 1)$ lie in `baseFeasibleSet`. -/
theorem example_section1_knapsack15 :
    let a : Fin 4 → ℤ := ![1, 2, 6, 10]
    let b : ℕ := 15
    minSlackVars b = 4 ∧
      slackPadding b = 0 ∧
      2 ^ 4 - 1 = 15 ∧
      b + 1 = 16 ∧
      (![1, 1, 1, 0] : Fin 4 → ℝ) ∈ baseFeasibleSet a (b : ℤ) ∧
      (![0, 1, 0, 1] : Fin 4 → ℝ) ∈ baseFeasibleSet a (b : ℤ) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · refine mem_baseFeasibleSet_iff.mpr ⟨?_, ?_⟩
    · rw [UnitCommitment.isBinaryVec_iff]
      intro i
      fin_cases i <;> simp
    · simp only [intLinForm_apply, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Int.cast_ofNat, Int.cast_one]
      norm_num
  · refine mem_baseFeasibleSet_iff.mpr ⟨?_, ?_⟩
    · rw [UnitCommitment.isBinaryVec_iff]
      intro i
      fin_cases i <;> simp
    · simp only [intLinForm_apply, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Int.cast_ofNat, Int.cast_one]
      norm_num

end NaiveOneHotSlack

/-! ### Binary Power-of-Two Slack Range Coverage and Constant Padding -/

section BinarySlackCoverage

private lemma exists_nat_binaryAncillaVal {m : ℕ} {s : Fin m → ℝ}
    (hs : UnitCommitment.IsBinaryVec s) :
    ∃ N : ℕ, Optimization.Qubo.binaryAncillaVal s = (N : ℝ) := by
  refine ⟨∑ k : Fin m, 2 ^ (k : ℕ) * if s k = 1 then 1 else 0, ?_⟩
  rw [Optimization.Qubo.binaryAncillaVal_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases (UnitCommitment.isBinaryVec_iff s).mp hs k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Geometric sum identity $\sum_{j=0}^{m-1} 2^j = 2^m - 1$ (`ReducedSlacksv8.tex`, line 133). -/
theorem sum_two_pow_fin (m : ℕ) : ∑ j : Fin m, (2 : ℝ) ^ (j : ℕ) = (2 : ℝ) ^ m - 1 := by
  simpa [Optimization.Qubo.binaryAncillaVal_apply] using Optimization.Qubo.binaryAncillaVal_one m

/-- Upper bound `binaryAncillaVal s ≤ 2^m - 1` for every `m`-bit binary slack vector `s`. -/
theorem binaryAncillaVal_le_of_isBinaryVec {m : ℕ} {s : Fin m → ℝ}
    (hs : UnitCommitment.IsBinaryVec s) :
    Optimization.Qubo.binaryAncillaVal s ≤ (2 : ℝ) ^ m - 1 :=
  Optimization.Qubo.binaryAncillaVal_le hs.le_one

/-- Every natural number `k ≤ 2^m - 1` is realized by some binary slack vector
`s : Fin m → ℝ`. -/
theorem exists_isBinaryVec_binaryAncillaVal_eq_nat {k m : ℕ} (hk : k ≤ 2 ^ m - 1) :
    ∃ s : Fin m → ℝ,
      UnitCommitment.IsBinaryVec s ∧ Optimization.Qubo.binaryAncillaVal s = (k : ℝ) := by
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  exact Optimization.Qubo.exists_isBinaryVec_binaryAncillaVal_eq_iff.mpr (by omega)

/-- Uniqueness of the binary slack encoding: `binaryAncillaVal` is injective on
`UnitCommitment.IsBinaryVec`. -/
theorem binaryAncillaVal_injective_on_isBinaryVec {m : ℕ} {s₁ s₂ : Fin m → ℝ}
    (hs₁ : UnitCommitment.IsBinaryVec s₁) (hs₂ : UnitCommitment.IsBinaryVec s₂)
    (heq : Optimization.Qubo.binaryAncillaVal s₁ = Optimization.Qubo.binaryAncillaVal s₂) :
    s₁ = s₂ := by
  induction m with
  | zero =>
    ext j
    exact Fin.elim0 j
  | succ m ih =>
    let t₁ : Fin m → ℝ := fun j ↦ s₁ j.succ
    let t₂ : Fin m → ℝ := fun j ↦ s₂ j.succ
    have ht₁ : UnitCommitment.IsBinaryVec t₁ := fun j ↦ (UnitCommitment.isBinaryVec_iff s₁).mp hs₁ _
    have ht₂ : UnitCommitment.IsBinaryVec t₂ := fun j ↦ (UnitCommitment.isBinaryVec_iff s₂).mp hs₂ _
    obtain ⟨N₁, hN₁⟩ := exists_nat_binaryAncillaVal ht₁
    obtain ⟨N₂, hN₂⟩ := exists_nat_binaryAncillaVal ht₂
    have hsplit₁ :
        Optimization.Qubo.binaryAncillaVal s₁ =
          s₁ 0 + 2 * Optimization.Qubo.binaryAncillaVal t₁ := by
      rw [Optimization.Qubo.binaryAncillaVal_apply, Optimization.Qubo.binaryAncillaVal_apply,
        Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, t₁, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hsplit₂ :
        Optimization.Qubo.binaryAncillaVal s₂ =
          s₂ 0 + 2 * Optimization.Qubo.binaryAncillaVal t₂ := by
      rw [Optimization.Qubo.binaryAncillaVal_apply, Optimization.Qubo.binaryAncillaVal_apply,
        Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, t₂, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have h0_eq : s₁ 0 = s₂ 0 := by
      rcases (UnitCommitment.isBinaryVec_iff s₁).mp hs₁ 0 with h₁ | h₁ <;>
        rcases (UnitCommitment.isBinaryVec_iff s₂).mp hs₂ 0 with h₂ | h₂
      · rw [h₁, h₂]
      · exfalso
        have hcast : 2 * (N₁ : ℝ) = 1 + 2 * (N₂ : ℝ) := by linarith
        have hnat : 2 * N₁ = 1 + 2 * N₂ := by exact_mod_cast hcast
        omega
      · exfalso
        have hcast : 1 + 2 * (N₁ : ℝ) = 2 * (N₂ : ℝ) := by linarith
        have hnat : 1 + 2 * N₁ = 2 * N₂ := by exact_mod_cast hcast
        omega
      · rw [h₁, h₂]
    have ht_eq : Optimization.Qubo.binaryAncillaVal t₁ = Optimization.Qubo.binaryAncillaVal t₂ := by
      linarith
    have ht_vec : t₁ = t₂ := ih ht₁ ht₂ ht_eq
    ext j
    refine Fin.cases h0_eq (fun k ↦ congr_fun ht_vec k) j

/-- The minimum slack variable count `m = minSlackVars b` satisfies `b ≤ 2^m - 1`. -/
theorem b_le_two_pow_minSlackVars_sub_one (b : ℕ) :
    b ≤ 2 ^ minSlackVars b - 1 := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (b + 1)
  rw [← minSlackVars_def] at h
  omega

/-- When `b = 2^m - 1`, the minimum slack variable count `minSlackVars (2^m - 1)` is exact: `m`
variables suffice without padding (`ReducedSlacksv8.tex`, line 133). -/
theorem minSlackVars_two_pow_sub_one (m : ℕ) :
    minSlackVars (2 ^ m - 1) = m := by
  cases m with
  | zero => simp
  | succ m =>
    have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hadd : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := by omega
    rw [minSlackVars_def, hadd, Nat.clog_pow 2 (m + 1) (by decide : 1 < 2)]

/-- Constant-offset inequality-to-equality equivalence (`ReducedSlacksv8.tex`, line 133):
for any `v b : ℕ`, `v ≤ b` holds if and only if `v + slackPadding b = binaryAncillaVal s` for some
binary slack vector `s : Fin (minSlackVars b) → ℝ`. -/
theorem le_iff_exists_padded_binaryAncilla (v b : ℕ) :
    v ≤ b ↔ ∃ s : Fin (minSlackVars b) → ℝ,
      UnitCommitment.IsBinaryVec s ∧
        (v : ℝ) + (slackPadding b : ℝ) = Optimization.Qubo.binaryAncillaVal s := by
  have hb := b_le_two_pow_minSlackVars_sub_one b
  have hp : 1 ≤ 2 ^ minSlackVars b := Nat.one_le_two_pow
  constructor
  · intro hv
    have hle : v + slackPadding b ≤ 2 ^ minSlackVars b - 1 := by
      rw [slackPadding_def]
      omega
    obtain ⟨s, hs, hval⟩ := exists_isBinaryVec_binaryAncillaVal_eq_nat hle
    refine ⟨s, hs, ?_⟩
    rw [hval, Nat.cast_add]
  · rintro ⟨s, hs, heq⟩
    have hsle := binaryAncillaVal_le_of_isBinaryVec hs
    have hcast : ((v + slackPadding b : ℕ) : ℝ) ≤ ((2 ^ minSlackVars b - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      linarith
    have hnat : v + slackPadding b ≤ 2 ^ minSlackVars b - 1 := Nat.cast_le.mp hcast
    rw [slackPadding_def] at hnat
    omega

end BinarySlackCoverage

/-! ### Augmented QUBO Matrix and Quadratic Interaction Count -/

section AugmentedQuboMatrix

variable {n : Type*} [DecidableEq n]

/-- Explicit augmented `(n ⊕ Fin m) × (n ⊕ Fin m)` QUBO matrix with real constraint weights `w`
representing $x^\top Q x + M (w^\top x + c - D s)^2$ via binary idempotence $z_k^2 = z_k$
(`ReducedSlacksv8.tex`, lines 136 and 163). -/
@[expose] def augmentedRealQuboMatrix (Q : Matrix n n ℝ) (w : n → ℝ) (c M : ℝ) (m : ℕ) :
    Matrix (n ⊕ Fin m) (n ⊕ Fin m) ℝ :=
  Matrix.of fun r₁ r₂ ↦
    match r₁, r₂ with
    | Sum.inl i, Sum.inl i' =>
      Q i i' + M * w i * w i' + (if i = i' then 2 * M * c * w i else 0)
    | Sum.inl i, Sum.inr j =>
      -M * w i * ((2 ^ (j : ℕ) : ℕ) : ℝ)
    | Sum.inr j, Sum.inl i =>
      -M * ((2 ^ (j : ℕ) : ℕ) : ℝ) * w i
    | Sum.inr j, Sum.inr j' =>
      M * ((2 ^ (j : ℕ) : ℕ) : ℝ) * ((2 ^ (j' : ℕ) : ℕ) : ℝ) +
        (if j = j' then -2 * M * c * ((2 ^ (j : ℕ) : ℕ) : ℝ) else 0)

lemma augmentedRealQuboMatrix_def (Q : Matrix n n ℝ) (w : n → ℝ) (c M : ℝ) (m : ℕ) :
    augmentedRealQuboMatrix Q w c M m =
      Matrix.of fun r₁ r₂ ↦
        match r₁, r₂ with
        | Sum.inl i, Sum.inl i' =>
          Q i i' + M * w i * w i' + (if i = i' then 2 * M * c * w i else 0)
        | Sum.inl i, Sum.inr j =>
          -M * w i * ((2 ^ (j : ℕ) : ℕ) : ℝ)
        | Sum.inr j, Sum.inl i =>
          -M * ((2 ^ (j : ℕ) : ℕ) : ℝ) * w i
        | Sum.inr j, Sum.inr j' =>
          M * ((2 ^ (j : ℕ) : ℕ) : ℝ) * ((2 ^ (j' : ℕ) : ℕ) : ℝ) +
            (if j = j' then -2 * M * c * ((2 ^ (j : ℕ) : ℕ) : ℝ) else 0) :=
  rfl

@[simp, grind =]
lemma augmentedRealQuboMatrix_inl_inl (Q : Matrix n n ℝ) (w : n → ℝ) (c M : ℝ) (m : ℕ)
    (i i' : n) :
    augmentedRealQuboMatrix Q w c M m (Sum.inl i) (Sum.inl i') =
      Q i i' + M * w i * w i' + (if i = i' then 2 * M * c * w i else 0) :=
  rfl

@[simp, grind =]
lemma augmentedRealQuboMatrix_inl_inr (Q : Matrix n n ℝ) (w : n → ℝ) (c M : ℝ) (m : ℕ)
    (i : n) (j : Fin m) :
    augmentedRealQuboMatrix Q w c M m (Sum.inl i) (Sum.inr j) =
      -M * w i * ((2 ^ (j : ℕ) : ℕ) : ℝ) :=
  rfl

@[simp, grind =]
lemma augmentedRealQuboMatrix_inr_inl (Q : Matrix n n ℝ) (w : n → ℝ) (c M : ℝ) (m : ℕ)
    (j : Fin m) (i : n) :
    augmentedRealQuboMatrix Q w c M m (Sum.inr j) (Sum.inl i) =
      -M * ((2 ^ (j : ℕ) : ℕ) : ℝ) * w i :=
  rfl

@[simp, grind =]
lemma augmentedRealQuboMatrix_inr_inr (Q : Matrix n n ℝ) (w : n → ℝ) (c M : ℝ) (m : ℕ)
    (j j' : Fin m) :
    augmentedRealQuboMatrix Q w c M m (Sum.inr j) (Sum.inr j') =
      M * ((2 ^ (j : ℕ) : ℕ) : ℝ) * ((2 ^ (j' : ℕ) : ℕ) : ℝ) +
        (if j = j' then -2 * M * c * ((2 ^ (j : ℕ) : ℕ) : ℝ) else 0) :=
  rfl

/-- Symmetry preservation: if `Q` is symmetric, then `augmentedRealQuboMatrix Q w c M m` is
symmetric. -/
theorem isSymm_augmentedRealQuboMatrix {Q : Matrix n n ℝ} {w : n → ℝ} {c M : ℝ} {m : ℕ}
    (hQ : Q.IsSymm) : (augmentedRealQuboMatrix Q w c M m).IsSymm := by
  ext r₁ r₂
  rcases r₁ with i | j <;> rcases r₂ with i' | j'
  · simp only [Matrix.transpose_apply, augmentedRealQuboMatrix_inl_inl]
    have hij : Q i' i = Q i i' := hQ.apply i i'
    by_cases h : i = i'
    · subst h; simp
    · have h' : i' ≠ i := Ne.symm h
      simp only [h, ↓reduceIte, h', hij]
      ring
  · simp only [Matrix.transpose_apply, augmentedRealQuboMatrix_inl_inr,
      augmentedRealQuboMatrix_inr_inl]
    ring
  · simp only [Matrix.transpose_apply, augmentedRealQuboMatrix_inr_inl,
      augmentedRealQuboMatrix_inl_inr]
    ring
  · simp only [Matrix.transpose_apply, augmentedRealQuboMatrix_inr_inr]
    by_cases h : j = j'
    · subst h; simp
    · have h' : j' ≠ j := Ne.symm h
      simp only [h, ↓reduceIte, h']
      ring

/-- Explicit augmented `(n ⊕ Fin m) × (n ⊕ Fin m)` QUBO matrix representing
$x^\top Q x + M (a^\top x + c - D s)^2$ via binary idempotence $z_k^2 = z_k$
(`ReducedSlacksv8.tex`, line 136). -/
@[expose] def augmentedQuboMatrix (Q : Matrix n n ℝ) (a : n → ℤ) (c : ℤ) (M : ℝ) (m : ℕ) :
    Matrix (n ⊕ Fin m) (n ⊕ Fin m) ℝ :=
  augmentedRealQuboMatrix Q (realCoeffs a) (c : ℝ) M m

lemma augmentedQuboMatrix_def (Q : Matrix n n ℝ) (a : n → ℤ) (c : ℤ) (M : ℝ) (m : ℕ) :
    augmentedQuboMatrix Q a c M m =
      Matrix.of fun r₁ r₂ ↦
        match r₁, r₂ with
        | Sum.inl i, Sum.inl i' =>
          Q i i' + M * (a i : ℝ) * (a i' : ℝ) +
            (if i = i' then 2 * M * (c : ℝ) * (a i : ℝ) else 0)
        | Sum.inl i, Sum.inr j =>
          -M * (a i : ℝ) * ((2 ^ (j : ℕ) : ℕ) : ℝ)
        | Sum.inr j, Sum.inl i =>
          -M * ((2 ^ (j : ℕ) : ℕ) : ℝ) * (a i : ℝ)
        | Sum.inr j, Sum.inr j' =>
          M * ((2 ^ (j : ℕ) : ℕ) : ℝ) * ((2 ^ (j' : ℕ) : ℕ) : ℝ) +
            (if j = j' then -2 * M * (c : ℝ) * ((2 ^ (j : ℕ) : ℕ) : ℝ) else 0) :=
  rfl

@[simp, grind =]
lemma augmentedQuboMatrix_inl_inl (Q : Matrix n n ℝ) (a : n → ℤ) (c : ℤ) (M : ℝ) (m : ℕ)
    (i i' : n) :
    augmentedQuboMatrix Q a c M m (Sum.inl i) (Sum.inl i') =
      Q i i' + M * (a i : ℝ) * (a i' : ℝ) +
        (if i = i' then 2 * M * (c : ℝ) * (a i : ℝ) else 0) :=
  rfl

@[simp, grind =]
lemma augmentedQuboMatrix_inl_inr (Q : Matrix n n ℝ) (a : n → ℤ) (c : ℤ) (M : ℝ) (m : ℕ)
    (i : n) (j : Fin m) :
    augmentedQuboMatrix Q a c M m (Sum.inl i) (Sum.inr j) =
      -M * (a i : ℝ) * ((2 ^ (j : ℕ) : ℕ) : ℝ) :=
  rfl

@[simp, grind =]
lemma augmentedQuboMatrix_inr_inl (Q : Matrix n n ℝ) (a : n → ℤ) (c : ℤ) (M : ℝ) (m : ℕ)
    (j : Fin m) (i : n) :
    augmentedQuboMatrix Q a c M m (Sum.inr j) (Sum.inl i) =
      -M * ((2 ^ (j : ℕ) : ℕ) : ℝ) * (a i : ℝ) :=
  rfl

@[simp, grind =]
lemma augmentedQuboMatrix_inr_inr (Q : Matrix n n ℝ) (a : n → ℤ) (c : ℤ) (M : ℝ) (m : ℕ)
    (j j' : Fin m) :
    augmentedQuboMatrix Q a c M m (Sum.inr j) (Sum.inr j') =
      M * ((2 ^ (j : ℕ) : ℕ) : ℝ) * ((2 ^ (j' : ℕ) : ℕ) : ℝ) +
        (if j = j' then -2 * M * (c : ℝ) * ((2 ^ (j : ℕ) : ℕ) : ℝ) else 0) :=
  rfl

/-- Symmetry preservation: if `Q` is symmetric, then `augmentedQuboMatrix Q a c M m` is
symmetric. -/
theorem isSymm_augmentedQuboMatrix {Q : Matrix n n ℝ} {a : n → ℤ} {c : ℤ} {M : ℝ} {m : ℕ}
    (hQ : Q.IsSymm) : (augmentedQuboMatrix Q a c M m).IsSymm :=
  isSymm_augmentedRealQuboMatrix hQ

/-- Explicit augmented `(n ⊕ Fin (minSlackVars (b / ρ))) × (n ⊕ Fin (minSlackVars (b / ρ)))`
QUBO matrix for the $\rho$-scaled and padded penalized objective `paddedPenalizedTransformedQubo`
(`ReducedSlacksv8.tex`, lines 163 and 179). -/
@[expose] noncomputable def augmentedTransformedQuboMatrix (Q : Matrix n n ℝ) (a : n → ℤ) (b ρ : ℕ)
    (M : ℝ) :
    Matrix (n ⊕ Fin (minSlackVars (b / ρ))) (n ⊕ Fin (minSlackVars (b / ρ))) ℝ :=
  augmentedRealQuboMatrix Q (fun i ↦ (a i : ℝ) / (ρ : ℝ)) (slackPadding (b / ρ) : ℝ)
    (transformedPenaltyWeight ρ M) (minSlackVars (b / ρ))

lemma augmentedTransformedQuboMatrix_def (Q : Matrix n n ℝ) (a : n → ℤ) (b ρ : ℕ) (M : ℝ) :
    augmentedTransformedQuboMatrix Q a b ρ M =
      augmentedRealQuboMatrix Q (fun i ↦ (a i : ℝ) / (ρ : ℝ)) (slackPadding (b / ρ) : ℝ)
        (transformedPenaltyWeight ρ M) (minSlackVars (b / ρ)) :=
  rfl

/-- Symmetry preservation: if `Q` is symmetric, then `augmentedTransformedQuboMatrix Q a b ρ M`
is symmetric. -/
theorem isSymm_augmentedTransformedQuboMatrix {Q : Matrix n n ℝ} {a : n → ℤ} {b ρ : ℕ} {M : ℝ}
    (hQ : Q.IsSymm) : (augmentedTransformedQuboMatrix Q a b ρ M).IsSymm :=
  isSymm_augmentedRealQuboMatrix hQ

end AugmentedQuboMatrix

section AugmentedQuboObj

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exact quadratic identity for the real-weighted augmented `(n + m) × (n + m)` QUBO matrix:
for all binary vectors `x : n → ℝ` and `s : Fin m → ℝ`,
$$(x, s)^\top \tilde{Q} (x, s) + M c^2 = x^\top Q x + M (w^\top x + c - D s)^2.$$ -/
theorem quboObj_augmentedRealQuboMatrix (Q : Matrix n n ℝ) (w : n → ℝ) (c M : ℝ) (m : ℕ)
    {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x) {s : Fin m → ℝ}
    (hs : UnitCommitment.IsBinaryVec s) :
    Optimization.Qubo.quboObj (augmentedRealQuboMatrix Q w c M m) 0 (M * c ^ 2) (Sum.elim x s) =
      Optimization.Qubo.quboObj Q 0 0 x +
        M * (w ⬝ᵥ x + c - Optimization.Qubo.binaryAncillaVal s) ^ 2 := by
  let L : ℝ := ∑ i : n, w i * x i
  let S : ℝ := ∑ j : Fin m, (2 : ℝ) ^ (j : ℕ) * s j
  have hL : w ⬝ᵥ x = L := rfl
  have hS : Optimization.Qubo.binaryAncillaVal s = S := Optimization.Qubo.binaryAncillaVal_apply s
  rw [hL, hS, Optimization.Qubo.quboObj_eq_sum, Optimization.Qubo.quboObj_eq_sum]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type,
    augmentedRealQuboMatrix_inl_inl, augmentedRealQuboMatrix_inl_inr,
    augmentedRealQuboMatrix_inr_inl, augmentedRealQuboMatrix_inr_inr, Sum.elim_inl, Sum.elim_inr,
    Nat.cast_pow, Nat.cast_ofNat]
  have h_ll :
      (∑ i : n, ∑ i' : n,
        (Q i i' + M * w i * w i' + (if i = i' then 2 * M * c * w i else 0)) * x i * x i') =
      (∑ i : n, ∑ i' : n, Q i i' * x i * x i') + M * L ^ 2 + 2 * M * c * L := by
    have hsplit :
        (∑ i : n, ∑ i' : n,
          (Q i i' + M * w i * w i' + (if i = i' then 2 * M * c * w i else 0)) * x i * x i') =
        (∑ i : n, ∑ i' : n, Q i i' * x i * x i') +
        (∑ i : n, ∑ i' : n, M * w i * w i' * x i * x i') +
        (∑ i : n, ∑ i' : n, (if i = i' then 2 * M * c * w i else 0) * x i * x i') := by
      simp only [add_mul, Finset.sum_add_distrib]
    have hquad :
        (∑ i : n, ∑ i' : n, M * w i * w i' * x i * x i') = M * L ^ 2 := by
      simp only [L, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
      ring
    have hdiag :
        (∑ i : n, ∑ i' : n, (if i = i' then 2 * M * c * w i else 0) * x i * x i') =
        2 * M * c * L := by
      simp only [L, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hxsq := hx.sq_eq i
      calc
        2 * M * c * w i * x i * x i = 2 * M * c * w i * x i ^ 2 := by ring
        _ = 2 * M * c * (w i * x i) := by rw [hxsq]; ring
    rw [hsplit, hquad, hdiag]
  have h_lr :
      (∑ i : n, ∑ j : Fin m, (-M * w i * (2 : ℝ) ^ (j : ℕ)) * x i * s j) = -M * L * S := by
    calc
      (∑ i : n, ∑ j : Fin m, (-M * w i * (2 : ℝ) ^ (j : ℕ)) * x i * s j) =
        ∑ i : n, ∑ j : Fin m, (-M * (w i * x i)) * ((2 : ℝ) ^ (j : ℕ) * s j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      _ = -M * L * S := by
        simp only [L, S, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm
  have h_rl :
      (∑ j : Fin m, ∑ i : n, (-M * (2 : ℝ) ^ (j : ℕ) * w i) * s j * x i) = -M * S * L := by
    calc
      (∑ j : Fin m, ∑ i : n, (-M * (2 : ℝ) ^ (j : ℕ) * w i) * s j * x i) =
        ∑ j : Fin m, ∑ i : n, (-M * ((2 : ℝ) ^ (j : ℕ) * s j)) * (w i * x i) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      _ = -M * S * L := by
        simp only [L, S, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_comm
  have h_rr :
      (∑ j : Fin m, ∑ j' : Fin m,
        (M * (2 : ℝ) ^ (j : ℕ) * (2 : ℝ) ^ (j' : ℕ) +
          (if j = j' then -2 * M * c * (2 : ℝ) ^ (j : ℕ) else 0)) * s j * s j') =
      M * S ^ 2 - 2 * M * c * S := by
    have hsplit :
        (∑ j : Fin m, ∑ j' : Fin m,
          (M * (2 : ℝ) ^ (j : ℕ) * (2 : ℝ) ^ (j' : ℕ) +
            (if j = j' then -2 * M * c * (2 : ℝ) ^ (j : ℕ) else 0)) * s j * s j') =
        (∑ j : Fin m, ∑ j' : Fin m,
          M * (2 : ℝ) ^ (j : ℕ) * (2 : ℝ) ^ (j' : ℕ) * s j * s j') +
        (∑ j : Fin m, ∑ j' : Fin m,
          (if j = j' then -2 * M * c * (2 : ℝ) ^ (j : ℕ) else 0) * s j * s j') := by
      simp only [add_mul, Finset.sum_add_distrib]
    have hquad :
        (∑ j : Fin m, ∑ j' : Fin m, M * (2 : ℝ) ^ (j : ℕ) * (2 : ℝ) ^ (j' : ℕ) * s j * s j') =
        M * S ^ 2 := by
      simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      ring
    have hdiag :
        (∑ j : Fin m, ∑ j' : Fin m,
          (if j = j' then -2 * M * c * (2 : ℝ) ^ (j : ℕ) else 0) * s j * s j') =
        -2 * M * c * S := by
      simp only [S, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hssq := hs.sq_eq j
      calc
        -2 * M * c * (2 : ℝ) ^ (j : ℕ) * s j * s j =
            -2 * M * c * (2 : ℝ) ^ (j : ℕ) * s j ^ 2 := by ring
        _ = -2 * M * c * ((2 : ℝ) ^ (j : ℕ) * s j) := by rw [hssq]; ring
    rw [hsplit, hquad, hdiag]
    ring
  simp only [Finset.sum_add_distrib]
  rw [h_ll, h_lr, h_rl, h_rr]
  ring

/-- Exact quadratic identity for the augmented `(n + m) × (n + m)` QUBO matrix:
for all binary vectors `x : n → ℝ` and `s : Fin m → ℝ`,
$$(x, s)^\top \tilde{Q} (x, s) + M c^2 = x^\top Q x + M (a^\top x + c - D s)^2.$$ -/
theorem quboObj_augmentedQuboMatrix (Q : Matrix n n ℝ) (a : n → ℤ) (c : ℤ) (M : ℝ) (m : ℕ)
    {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x) {s : Fin m → ℝ}
    (hs : UnitCommitment.IsBinaryVec s) :
    Optimization.Qubo.quboObj (augmentedQuboMatrix Q a c M m) 0 (M * (c : ℝ) ^ 2) (Sum.elim x s) =
      Optimization.Qubo.quboObj Q 0 0 x +
        M * (intLinForm a x + (c : ℝ) - Optimization.Qubo.binaryAncillaVal s) ^ 2 :=
  quboObj_augmentedRealQuboMatrix Q (realCoeffs a) (c : ℝ) M m hx hs

/-- Exact quadratic identity for the $\rho$-scaled and padded augmented QUBO matrix
(`ReducedSlacksv8.tex`, lines 163 and 179): for all binary vectors `x : n → ℝ` and
`s' : Fin (minSlackVars (b / ρ)) → ℝ`,
$$(x, s')^\top \tilde{Q}_{\rho} (x, s') + M' c_{\rho}^2 =
  \mathrm{paddedPenalizedTransformedQubo}(Q, a, b, \rho, M, x, s').$$ -/
theorem quboObj_augmentedTransformedQuboMatrix (Q : Matrix n n ℝ) (a : n → ℤ) (b ρ : ℕ) (M : ℝ)
    {x : n → ℝ} (hx : UnitCommitment.IsBinaryVec x)
    {s' : Fin (minSlackVars (b / ρ)) → ℝ} (hs' : UnitCommitment.IsBinaryVec s') :
    Optimization.Qubo.quboObj (augmentedTransformedQuboMatrix Q a b ρ M) 0
        (transformedPenaltyWeight ρ M * (slackPadding (b / ρ) : ℝ) ^ 2) (Sum.elim x s') =
      paddedPenalizedTransformedQubo Q a b ρ M x s' := by
  have hdot : (fun i ↦ (a i : ℝ) / (ρ : ℝ)) ⬝ᵥ x = intLinForm a x / (ρ : ℝ) := by
    simp [dotProduct, intLinForm_apply, Finset.sum_div, div_mul_eq_mul_div]
  rw [paddedPenalizedTransformedQubo_apply, ← hdot]
  exact quboObj_augmentedRealQuboMatrix Q (fun i ↦ (a i : ℝ) / (ρ : ℝ))
    (slackPadding (b / ρ) : ℝ) (transformedPenaltyWeight ρ M) (minSlackVars (b / ρ)) hx hs'

end AugmentedQuboObj

section QuadraticInteractionCount

/-- Number of off-diagonal quadratic interaction pairs $n m + \binom{m}{2}$ added when
augmenting an $n$-variable QUBO with $m$ binary slack variables
(`ReducedSlacksv8.tex`, lines 136 and 163). -/
@[expose] def addedQuadraticPairs (n m : ℕ) : ℕ :=
  n * m + m * (m - 1) / 2

lemma addedQuadraticPairs_def (n m : ℕ) :
    addedQuadraticPairs n m = n * m + m * (m - 1) / 2 :=
  rfl

@[simp, grind =]
lemma addedQuadraticPairs_apply (n m : ℕ) :
    addedQuadraticPairs n m = n * m + m * (m - 1) / 2 :=
  rfl

/-- Worked Section 2 quadratic interaction reduction (`ReducedSlacksv8.tex`, lines 152 and 163):
reducing from $m = 3$ slack variables to $m' = 1$ slack variable on $n = 3$ decision variables
eliminates $(3 \cdot 3 + \binom{3}{2}) - (3 \cdot 1 + \binom{1}{2}) = 12 - 3 = 9$ off-diagonal
quadratic interaction pairs (and $2$ diagonal slack terms, i.e., $11$ upper-triangular entries or
$20$ directed matrix entries; `ReducedSlacksv8.tex`, line 163, informally writes "ten new quadratic
terms"). -/
theorem example_section2_quadratic_pair_reduction :
    addedQuadraticPairs 3 3 - addedQuadraticPairs 3 1 = 9 := by
  simp only [addedQuadraticPairs_apply]

end QuadraticInteractionCount

end Papers.arxiv_2105_07032

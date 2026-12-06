module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emanuele Dolera and Stefano Favaro, "A compound Poisson perspective of Ewens-Pitman sampling
model", arXiv:2111.02731, https://arxiv.org/abs/2111.02731. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Generalized Factorial Coefficients and Partition Frequency Sums

This module develops Charalambides's generalized factorial coefficients $\mathscr{C}(n, j; \alpha)$
and the combinatorial, Stirling, incomplete-Gamma, and partition-frequency summation identities
underlying the negative binomial compound Poisson sampling model (NB-CPSM) and the Ewens–Pitman
sampling model (EP-SM).

## Main declarations

- `Papers.arxiv_2111_02731.genFactCoeff`, `Papers.arxiv_2111_02731.genFactCoeff_def`:
  Charalambides's generalized factorial coefficient $\mathscr{C}(n, j; \alpha)$.
- `Papers.arxiv_2111_02731.genFactCoeff_zero_zero`,
  `Papers.arxiv_2111_02731.genFactCoeff_succ_zero`,
  `Papers.arxiv_2111_02731.genFactCoeff_zero_succ`,
  `Papers.arxiv_2111_02731.genFactCoeff_succ_succ`,
  `Papers.arxiv_2111_02731.genFactCoeff_eq_zero_of_lt`,
  `Papers.arxiv_2111_02731.genFactCoeff_self`,
  `Papers.arxiv_2111_02731.genFactCoeff_one_right`: boundary values, triangular recurrence,
  diagonal and first-column evaluations.
- `Papers.arxiv_2111_02731.genFactCoeff_pos_of_mem_Ioo`,
  `Papers.arxiv_2111_02731.genFactCoeff_nonneg_of_mem_Ioo`,
  `Papers.arxiv_2111_02731.neg_one_pow_mul_genFactCoeff_neg_pos`,
  `Papers.arxiv_2111_02731.genFactCoeff_mul_pow_pos_of_neg`,
  `Papers.arxiv_2111_02731.genFactCoeff_mul_pow_nonneg_of_neg`: strict positivity and
  nonnegativity across $\alpha \in (0, 1)$ and $\alpha < 0$.
- `Papers.arxiv_2111_02731.sum_genFactCoeff_mul_ascPochhammer`,
  `Papers.arxiv_2111_02731.sum_Icc_genFactCoeff_mul_ascPochhammer`: the Ewens–Pitman normalization
  identity $\sum_{j=0}^{n} \mathscr{C}(n, j; \alpha) (\theta / \alpha)_{(j)} = (\theta)_{(n)}$.
- `Papers.arxiv_2111_02731.sum_genFactCoeff_mul_pow_eq_sum_regularizedUpperGamma`: expansion of
  $\sum_{j=1}^{n} \mathscr{C}(n, j; \alpha) z^j$ in terms of `Real.regularizedUpperGamma`.
- `Papers.arxiv_2111_02731.sum_genFactCoeff_neg_eq_stirling`,
  `Papers.arxiv_2111_02731.hasSum_genFactCoeff_neg_poisson`,
  `Papers.arxiv_2111_02731.sum_genFactCoeff_neg_eq_tsum_poisson`: Stirling double-sum and Poisson
  series representations for $\sum_{j=0}^{n} \mathscr{C}(n, j; -\sigma) (-\zeta)^j$.

## Source correspondence

- `main.tex` (`arXiv:2111.02731v1`):
  generalized factorial coefficients, incomplete-Gamma and Stirling expansions.

## Formalization Notes

None.
-/

public section

open scoped Nat
open Finset Polynomial

namespace Papers.arxiv_2111_02731

/-! ### Core definition and boundary values -/

/-- Charalambides's generalized factorial coefficient
`C(n, j; α) = (1 / j!) * ∑ i ∈ range (j + 1), C(j, i) * (-1)^i * (-i * α)_(n)`,
where `(x)_(n) = (ascPochhammer ℝ n).eval x` is the ascending factorial. -/
@[expose, nolint defsWithUnderscore] noncomputable def genFactCoeff (n j : ℕ) (α : ℝ) : ℝ :=
  ((j ! : ℝ)⁻¹) * ∑ i ∈ Finset.range (j + 1),
    (Nat.choose j i : ℝ) * (-1 : ℝ) ^ i * (ascPochhammer ℝ n).eval (-(i : ℝ) * α)

/-- Unfolding identity for `genFactCoeff`. -/
theorem genFactCoeff_def (n j : ℕ) (α : ℝ) :
    genFactCoeff n j α =
      ((j ! : ℝ)⁻¹) * ∑ i ∈ Finset.range (j + 1),
        (Nat.choose j i : ℝ) * (-1 : ℝ) ^ i *
          (ascPochhammer ℝ n).eval (-(i : ℝ) * α) :=
  rfl

/-- Base value `genFactCoeff 0 0 α = 1`. -/
theorem genFactCoeff_zero_zero (α : ℝ) : genFactCoeff 0 0 α = 1 := by
  simp [genFactCoeff_def]

/-- Boundary vanishing `genFactCoeff (n + 1) 0 α = 0`. -/
@[simp, grind =]
theorem genFactCoeff_succ_zero (n : ℕ) (α : ℝ) : genFactCoeff (n + 1) 0 α = 0 := by
  simp [genFactCoeff_def, ascPochhammer_ne_zero_eval_zero ℝ (Nat.succ_ne_zero n)]

/-- Boundary vanishing `genFactCoeff 0 (j + 1) α = 0`. -/
@[simp, grind =]
theorem genFactCoeff_zero_succ (j : ℕ) (α : ℝ) : genFactCoeff 0 (j + 1) α = 0 := by
  rw [genFactCoeff_def]
  have hsum :
      ∑ i ∈ Finset.range (j + 2),
          (Nat.choose (j + 1) i : ℝ) * (-1 : ℝ) ^ i *
            (ascPochhammer ℝ 0).eval (-(i : ℝ) * α) =
        ((-1 : ℝ) + 1) ^ (j + 1) := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hsum]
  ring

/-! ### Triangular recurrence, diagonal values, and parameter sign regimes -/

private lemma sub_mul_choose_succ_eq (j i : ℕ) (hi : i ≤ j + 1) :
    ((j + 1 - i : ℕ) : ℝ) * (Nat.choose (j + 1) i : ℝ) =
      ((j + 1 : ℕ) : ℝ) * (Nat.choose j i : ℝ) := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [Nat.sub_self, Nat.cast_zero, zero_mul, Nat.choose_eq_zero_of_lt j.lt_succ_self,
      Nat.cast_zero, mul_zero]
  · have hij : i ≤ j := Nat.lt_succ_iff.mp hlt
    have hnat : (j + 1 - i) * Nat.choose (j + 1) i = (j + 1) * Nat.choose j i := by
      have hpos : 0 < i ! * (j + 1 - i)! := Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos _)
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hij)
      have h2 := Nat.choose_mul_factorial_mul_factorial hij
      have hsub : j + 1 - i = (j - i) + 1 := by omega
      calc
        (j + 1 - i) * Nat.choose (j + 1) i * (i ! * (j + 1 - i)!)
          = (j + 1 - i) * (Nat.choose (j + 1) i * i ! * (j + 1 - i)!) := by ring
        _ = (j + 1 - i) * (j + 1)! := by rw [h1]
        _ = (j + 1) * ((j + 1 - i) * j !) := by rw [Nat.factorial_succ]; ring
        _ = (j + 1) * (((j - i) + 1) * j !) := by rw [hsub]
        _ = (j + 1) * (((j - i) + 1) * (Nat.choose j i * i ! * (j - i)!)) := by rw [h2]
        _ = (j + 1) * Nat.choose j i * (i ! * (((j - i) + 1) * (j - i)!)) := by ring
        _ = (j + 1) * Nat.choose j i * (i ! * (j + 1 - i)!) := by
            rw [← Nat.factorial_succ, ← hsub]
    exact_mod_cast hnat

/-- Triangular recurrence for generalized factorial coefficients:
`C(n + 1, j + 1; α) = α * C(n, j; α) + (n - (j + 1) * α) * C(n, j + 1; α)`. -/
theorem genFactCoeff_succ_succ (n j : ℕ) (α : ℝ) :
    genFactCoeff (n + 1) (j + 1) α =
      α * genFactCoeff n j α + ((n : ℝ) - ((j + 1 : ℕ) : ℝ) * α) * genFactCoeff n (j + 1) α := by
  have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfac_ne : (j ! : ℝ) ≠ 0 := by positivity
  have hfac_succ : (((j + 1) ! : ℝ))⁻¹ = (((j + 1 : ℕ) : ℝ))⁻¹ * ((j ! : ℝ))⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  rw [genFactCoeff_def (n + 1) (j + 1) α, genFactCoeff_def n j α, genFactCoeff_def n (j + 1) α]
  have hterm :
      ∀ i ∈ Finset.range (j + 2),
        (Nat.choose (j + 1) i : ℝ) * (-1 : ℝ) ^ i *
            (ascPochhammer ℝ (n + 1)).eval (-(i : ℝ) * α) =
          ((n : ℝ) - ((j + 1 : ℕ) : ℝ) * α) *
              ((Nat.choose (j + 1) i : ℝ) * (-1 : ℝ) ^ i *
                (ascPochhammer ℝ n).eval (-(i : ℝ) * α)) +
            α * ((j + 1 : ℕ) : ℝ) *
              ((Nat.choose j i : ℝ) * (-1 : ℝ) ^ i *
                (ascPochhammer ℝ n).eval (-(i : ℝ) * α)) := by
    intro i hi
    have hij : i ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have habs := sub_mul_choose_succ_eq j i hij
    have hsub : (((j + 1 - i : ℕ) : ℝ)) = ((j + 1 : ℕ) : ℝ) - (i : ℝ) := Nat.cast_sub hij
    rw [hsub] at habs
    rw [ascPochhammer_succ_eval]
    calc
      (Nat.choose (j + 1) i : ℝ) * (-1 : ℝ) ^ i *
          ((ascPochhammer ℝ n).eval (-(i : ℝ) * α) * (-(i : ℝ) * α + (n : ℝ)))
        = ((n : ℝ) - ((j + 1 : ℕ) : ℝ) * α) *
            ((Nat.choose (j + 1) i : ℝ) * (-1 : ℝ) ^ i *
              (ascPochhammer ℝ n).eval (-(i : ℝ) * α)) +
          α * ((((j + 1 : ℕ) : ℝ) - (i : ℝ)) * (Nat.choose (j + 1) i : ℝ)) *
            ((-1 : ℝ) ^ i * (ascPochhammer ℝ n).eval (-(i : ℝ) * α)) := by ring
      _ = ((n : ℝ) - ((j + 1 : ℕ) : ℝ) * α) *
            ((Nat.choose (j + 1) i : ℝ) * (-1 : ℝ) ^ i *
              (ascPochhammer ℝ n).eval (-(i : ℝ) * α)) +
          α * ((j + 1 : ℕ) : ℝ) *
            ((Nat.choose j i : ℝ) * (-1 : ℝ) ^ i *
              (ascPochhammer ℝ n).eval (-(i : ℝ) * α)) := by
        rw [habs]
        ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have htop :
      ∑ i ∈ Finset.range (j + 2),
          (Nat.choose j i : ℝ) * (-1 : ℝ) ^ i * (ascPochhammer ℝ n).eval (-(i : ℝ) * α) =
        ∑ i ∈ Finset.range (j + 1),
          (Nat.choose j i : ℝ) * (-1 : ℝ) ^ i * (ascPochhammer ℝ n).eval (-(i : ℝ) * α) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt j.lt_succ_self]
    simp
  rw [htop, hfac_succ]
  field_simp [hj1_ne, hfac_ne]
  ring

/-- Generalized factorial coefficients vanish strictly above the main diagonal (`n < j`). -/
theorem genFactCoeff_eq_zero_of_lt {n j : ℕ} (h : n < j) (α : ℝ) :
    genFactCoeff n j α = 0 := by
  induction n generalizing j with
  | zero =>
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_lt h
    simp
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [genFactCoeff_succ_succ, ih (Nat.lt_of_succ_lt_succ h), ih (Nat.lt_of_succ_lt h)]
      ring

/-- Main-diagonal evaluation `genFactCoeff n n α = α ^ n`. -/
@[simp, grind =]
theorem genFactCoeff_self (n : ℕ) (α : ℝ) : genFactCoeff n n α = α ^ n := by
  induction n with
  | zero => exact genFactCoeff_zero_zero α
  | succ n ih =>
    rw [genFactCoeff_succ_succ, ih, genFactCoeff_eq_zero_of_lt n.lt_succ_self, mul_zero, add_zero,
      pow_succ']

/-- First-column evaluation `genFactCoeff n 1 α = α * (1 - α)_(n - 1)` for `1 ≤ n`. -/
theorem genFactCoeff_one_right {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    genFactCoeff n 1 α = α * (ascPochhammer ℝ (n - 1)).eval (1 - α) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    rw [genFactCoeff_self 1 α]
    simp
  | succ m ih =>
    rw [genFactCoeff_succ_succ (m + 1) 0 α, genFactCoeff_succ_zero, mul_zero, zero_add,
      ih (by omega), ascPochhammer_succ_eval]
    push_cast
    ring

/-- Strict positivity of `genFactCoeff n j α` for `0 < α < 1` and `1 ≤ j ≤ n`. -/
theorem genFactCoeff_pos_of_mem_Ioo {n j : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) : 0 < genFactCoeff n j α := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rcases eq_or_lt_of_le hjn with h_eq | hlt
    · have hkn : k = n := by omega
      subst hkn
      rw [genFactCoeff_self]
      exact pow_pos hα0 _
    · have hkn1 : k + 1 ≤ n := Nat.lt_succ_iff.mp hlt
      rw [genFactCoeff_succ_succ]
      have hterm2_pos :
          0 < ((n : ℝ) - ((k + 1 : ℕ) : ℝ) * α) * genFactCoeff n (k + 1) α := by
        have hcoef_pos : 0 < (n : ℝ) - ((k + 1 : ℕ) : ℝ) * α := by
          have hle_cast : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn1
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          nlinarith
        exact mul_pos hcoef_pos (ih (by omega) hkn1)
      cases k with
      | zero =>
        obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hkn1
        rw [genFactCoeff_succ_zero, mul_zero, zero_add]
        exact hterm2_pos
      | succ k' =>
        have hterm1_pos : 0 < α * genFactCoeff n (k' + 1) α :=
          mul_pos hα0 (ih (by omega) (by omega))
        linarith

/-- Nonnegativity of `genFactCoeff n j α` for `0 ≤ α ≤ 1` across all `n, j : ℕ`. -/
theorem genFactCoeff_nonneg_of_mem_Ioo (n j : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ genFactCoeff n j α := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      rcases lt_or_ge n j with hlt | hle
      · rw [genFactCoeff_eq_zero_of_lt (Nat.succ_lt_succ hlt)]
      · rcases eq_or_lt_of_le hle with rfl | hlt'
        · rw [genFactCoeff_self]
          exact pow_nonneg hα0 _
        · rw [genFactCoeff_succ_succ]
          have hcoef_nn : 0 ≤ (n : ℝ) - ((j + 1 : ℕ) : ℝ) * α := by
            have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt'
            have hjpos : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
            nlinarith
          exact add_nonneg (mul_nonneg hα0 (ih j)) (mul_nonneg hcoef_nn (ih (j + 1)))

/-- For `σ > 0` and `1 ≤ j ≤ n`, `(-1) ^ j * genFactCoeff n j (-σ)` is strictly positive. -/
theorem neg_one_pow_mul_genFactCoeff_neg_pos {n j : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) : 0 < (-1 : ℝ) ^ j * genFactCoeff n j (-σ) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rcases eq_or_lt_of_le hjn with h_eq | hlt
    · have hkn : k = n := by omega
      subst hkn
      rw [genFactCoeff_self, ← mul_pow]
      have hpos : 0 < (-1 : ℝ) * (-σ) := by linarith
      exact pow_pos hpos _
    · have hkn1 : k + 1 ≤ n := Nat.lt_succ_iff.mp hlt
      have hrec :
          (-1 : ℝ) ^ (k + 1) * genFactCoeff (n + 1) (k + 1) (-σ) =
            σ * ((-1 : ℝ) ^ k * genFactCoeff n k (-σ)) +
              ((n : ℝ) + ((k + 1 : ℕ) : ℝ) * σ) *
                ((-1 : ℝ) ^ (k + 1) * genFactCoeff n (k + 1) (-σ)) := by
        rw [genFactCoeff_succ_succ, pow_succ]
        ring
      rw [hrec]
      have hterm2_pos :
          0 < ((n : ℝ) + ((k + 1 : ℕ) : ℝ) * σ) *
              ((-1 : ℝ) ^ (k + 1) * genFactCoeff n (k + 1) (-σ)) := by
        have hcoef_pos : 0 < (n : ℝ) + ((k + 1 : ℕ) : ℝ) * σ := by positivity
        exact mul_pos hcoef_pos (ih (by omega) hkn1)
      cases k with
      | zero =>
        obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hkn1
        rw [genFactCoeff_succ_zero]
        linarith
      | succ k' =>
        have hterm1_pos : 0 < σ * ((-1 : ℝ) ^ (k' + 1) * genFactCoeff n (k' + 1) (-σ)) :=
          mul_pos hσ (ih (by omega) (by omega))
        linarith

private lemma neg_one_pow_mul_genFactCoeff_neg_nonneg (n j : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ (-1 : ℝ) ^ j * genFactCoeff n j (-σ) := by
  induction n generalizing j with
  | zero =>
    cases j <;> simp
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hrec :
          (-1 : ℝ) ^ (j + 1) * genFactCoeff (n + 1) (j + 1) (-σ) =
            σ * ((-1 : ℝ) ^ j * genFactCoeff n j (-σ)) +
              ((n : ℝ) + ((j + 1 : ℕ) : ℝ) * σ) *
                ((-1 : ℝ) ^ (j + 1) * genFactCoeff n (j + 1) (-σ)) := by
        rw [genFactCoeff_succ_succ, pow_succ]
        ring
      rw [hrec]
      exact add_nonneg (mul_nonneg hσ (ih j)) (mul_nonneg (by positivity) (ih (j + 1)))

/-- For `α < 0`, `z < 0`, and `1 ≤ j ≤ n`, `genFactCoeff n j α * z ^ j` is strictly positive. -/
theorem genFactCoeff_mul_pow_pos_of_neg {n j : ℕ} {α z : ℝ} (hα : α < 0) (hz : z < 0)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) : 0 < genFactCoeff n j α * z ^ j := by
  have h1 : 0 < (-1 : ℝ) ^ j * genFactCoeff n j (-(-α)) :=
    neg_one_pow_mul_genFactCoeff_neg_pos (neg_pos.mpr hα) hj1 hjn
  rw [neg_neg] at h1
  have hz_eq : z ^ j = (-1 : ℝ) ^ j * (-z) ^ j := by
    rw [← mul_pow]
    ring_nf
  rw [hz_eq]
  have hrew : genFactCoeff n j α * ((-1 : ℝ) ^ j * (-z) ^ j) =
      ((-1 : ℝ) ^ j * genFactCoeff n j α) * (-z) ^ j := by ring
  rw [hrew]
  exact mul_pos h1 (pow_pos (neg_pos.mpr hz) j)

/-- For `α ≤ 0` and `z ≤ 0`, `genFactCoeff n j α * z ^ j` is nonnegative for all `n, j : ℕ`. -/
theorem genFactCoeff_mul_pow_nonneg_of_neg (n j : ℕ) {α z : ℝ} (hα : α ≤ 0) (hz : z ≤ 0) :
    0 ≤ genFactCoeff n j α * z ^ j := by
  have h1 : 0 ≤ (-1 : ℝ) ^ j * genFactCoeff n j (-(-α)) :=
    neg_one_pow_mul_genFactCoeff_neg_nonneg n j (neg_nonneg.mpr hα)
  rw [neg_neg] at h1
  have hz_eq : z ^ j = (-1 : ℝ) ^ j * (-z) ^ j := by
    rw [← mul_pow]
    ring_nf
  rw [hz_eq]
  have hrew : genFactCoeff n j α * ((-1 : ℝ) ^ j * (-z) ^ j) =
      ((-1 : ℝ) ^ j * genFactCoeff n j α) * (-z) ^ j := by ring
  rw [hrew]
  exact mul_nonneg h1 (pow_nonneg (neg_nonneg.mpr hz) j)

/-! ### Ewens–Pitman normalization, incomplete-Gamma, and Stirling identities -/

/-- Ewens–Pitman normalization identity: for `α ≠ 0`,
`∑ j ∈ range (n + 1), genFactCoeff n j α * (θ / α)_(j) = (θ)_(n)`. -/
theorem sum_genFactCoeff_mul_ascPochhammer (n : ℕ) {α : ℝ} (hα : α ≠ 0) (θ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), genFactCoeff n j α * (ascPochhammer ℝ j).eval (θ / α) =
      (ascPochhammer ℝ n).eval θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift_top :
        genFactCoeff n (n + 1) α * ((n : ℝ) - ((n + 1 : ℕ) : ℝ) * α) *
            (ascPochhammer ℝ (n + 1)).eval (θ / α) = 0 := by
      rw [genFactCoeff_eq_zero_of_lt n.lt_succ_self]
      ring
    have hstep_poch :
        ∀ j : ℕ, α * (ascPochhammer ℝ (j + 1)).eval (θ / α) =
          (θ + (j : ℝ) * α) * (ascPochhammer ℝ j).eval (θ / α) := by
      intro j
      rw [ascPochhammer_succ_eval]
      calc
        α * ((ascPochhammer ℝ j).eval (θ / α) * (θ / α + (j : ℝ)))
          = (α * (θ / α) + (j : ℝ) * α) * (ascPochhammer ℝ j).eval (θ / α) := by ring
        _ = (θ + (j : ℝ) * α) * (ascPochhammer ℝ j).eval (θ / α) := by
          rw [mul_div_cancel₀ θ hα]
    rw [Finset.sum_range_succ' _ (n + 1), genFactCoeff_succ_zero, zero_mul, add_zero]
    have hrec_sum :
        ∑ j ∈ Finset.range (n + 1),
            genFactCoeff (n + 1) (j + 1) α * (ascPochhammer ℝ (j + 1)).eval (θ / α) =
          ∑ j ∈ Finset.range (n + 1),
              genFactCoeff n j α * (α * (ascPochhammer ℝ (j + 1)).eval (θ / α)) +
            ∑ j ∈ Finset.range (n + 1),
              ((n : ℝ) - ((j + 1 : ℕ) : ℝ) * α) * genFactCoeff n (j + 1) α *
                (ascPochhammer ℝ (j + 1)).eval (θ / α) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [genFactCoeff_succ_succ]
      ring
    rw [hrec_sum]
    have hsecond :
        ∑ j ∈ Finset.range (n + 1),
            ((n : ℝ) - ((j + 1 : ℕ) : ℝ) * α) * genFactCoeff n (j + 1) α *
              (ascPochhammer ℝ (j + 1)).eval (θ / α) =
          ∑ j ∈ Finset.range (n + 1),
            ((n : ℝ) - (j : ℝ) * α) * genFactCoeff n j α *
              (ascPochhammer ℝ j).eval (θ / α) := by
      have h0 :
          ((n : ℝ) - ((0 : ℕ) : ℝ) * α) * genFactCoeff n 0 α *
              (ascPochhammer ℝ 0).eval (θ / α) = 0 := by
        cases n <;> simp
      have hn1 :
          ((n : ℝ) - ((n + 1 : ℕ) : ℝ) * α) * genFactCoeff n (n + 1) α *
              (ascPochhammer ℝ (n + 1)).eval (θ / α) = 0 := by
        rw [genFactCoeff_eq_zero_of_lt n.lt_succ_self]
        ring
      have hsplit := Finset.sum_range_succ
        (fun j ↦ ((n : ℝ) - (j : ℝ) * α) * genFactCoeff n j α *
          (ascPochhammer ℝ j).eval (θ / α)) (n + 1)
      rw [Finset.sum_range_succ' _ (n + 1), h0, add_zero] at hsplit
      rw [hn1, add_zero] at hsplit
      exact hsplit
    rw [hsecond, ← Finset.sum_add_distrib]
    have hcomb :
        ∑ j ∈ Finset.range (n + 1),
            (genFactCoeff n j α * (α * (ascPochhammer ℝ (j + 1)).eval (θ / α)) +
              ((n : ℝ) - (j : ℝ) * α) * genFactCoeff n j α *
                (ascPochhammer ℝ j).eval (θ / α)) =
          (θ + (n : ℝ)) *
            ∑ j ∈ Finset.range (n + 1), genFactCoeff n j α * (ascPochhammer ℝ j).eval (θ / α) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hstep_poch j]
      ring
    rw [hcomb, ih, ascPochhammer_succ_eval]
    ring

/-- Positive-index Ewens–Pitman normalization identity for `1 ≤ n` and `α ≠ 0`:
`∑ j ∈ Icc 1 n, genFactCoeff n j α * (θ / α)_(j) = (θ)_(n)`. -/
theorem sum_Icc_genFactCoeff_mul_ascPochhammer {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α ≠ 0)
    (θ : ℝ) :
    ∑ j ∈ Finset.Icc 1 n, genFactCoeff n j α * (ascPochhammer ℝ j).eval (θ / α) =
      (ascPochhammer ℝ n).eval θ := by
  rw [← sum_genFactCoeff_mul_ascPochhammer n hα θ]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 2),
    genFactCoeff_succ_zero, zero_mul, zero_add, ← Finset.Ico_succ_right_eq_Icc]
  rfl

/-- Upper incomplete-Gamma expansion of the NB-CPSM normalizing polynomial for `1 ≤ n` and
`0 ≤ z`. -/
theorem sum_genFactCoeff_mul_pow_eq_sum_regularizedUpperGamma {n : ℕ} (hn : 1 ≤ n) (α z : ℝ)
    (hz : 0 ≤ z) :
    ∑ j ∈ Finset.Icc 1 n, genFactCoeff n j α * z ^ j =
      ∑ i ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ i * (ascPochhammer ℝ n).eval (-(i : ℝ) * α) *
          Real.exp z * (z ^ i / (i ! : ℝ)) *
          Real.regularizedUpperGamma (n - i + 1 : ℕ) z := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
  have h0_vanish : (ascPochhammer ℝ n).eval (-(0 : ℝ) * α) = 0 := by
    rw [hm, neg_zero, zero_mul]
    exact ascPochhammer_ne_zero_eval_zero ℝ (Nat.succ_ne_zero m)
  have hlhs :
      ∑ j ∈ Finset.Icc 1 n, genFactCoeff n j α * z ^ j =
        ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 j,
          ((j ! : ℝ))⁻¹ * (Nat.choose j i : ℝ) * (-1 : ℝ) ^ i *
            (ascPochhammer ℝ n).eval (-(i : ℝ) * α) * z ^ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [genFactCoeff_def, Finset.mul_sum, Finset.sum_mul, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos j), ← Finset.Ico_succ_right_eq_Icc]
    simp only [Nat.cast_zero, h0_vanish, mul_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hlhs]
  have hswap :
      ∑ j ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc 1 j,
          ((j ! : ℝ))⁻¹ * (Nat.choose j i : ℝ) * (-1 : ℝ) ^ i *
            (ascPochhammer ℝ n).eval (-(i : ℝ) * α) * z ^ j =
        ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc i n,
          ((j ! : ℝ))⁻¹ * (Nat.choose j i : ℝ) * (-1 : ℝ) ^ i *
            (ascPochhammer ℝ n).eval (-(i : ℝ) * α) * z ^ j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.2.1, le_trans hp.2.2 hp.1.2⟩, ⟨hp.2.2, hp.1.2⟩⟩
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      simp only [Sigma.mk.inj_iff] at h
      rw [h.1, eq_of_heq h.2]
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨le_trans hq.1.1 hq.2.1, hq.2.2⟩, ⟨hq.1.1, hq.2.1⟩⟩
    · intro _ _; rfl
  rw [hswap]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_mem := Finset.mem_Icc.mp hi
  have hinner :
      ∑ j ∈ Finset.Icc i n,
          ((j ! : ℝ))⁻¹ * (Nat.choose j i : ℝ) * (-1 : ℝ) ^ i *
            (ascPochhammer ℝ n).eval (-(i : ℝ) * α) * z ^ j =
        (-1 : ℝ) ^ i * (ascPochhammer ℝ n).eval (-(i : ℝ) * α) * (z ^ i / (i ! : ℝ)) *
          ∑ k ∈ Finset.range (n - i + 1), z ^ k / (k ! : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ j - i) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ hsub
      have h1 := (Finset.mem_Icc.mp hj₁).1
      have h2 := (Finset.mem_Icc.mp hj₂).1
      omega
    · intro k hk
      have hk' := Finset.mem_range.mp hk
      exact ⟨i + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      have hfac_choose :
          (Nat.choose j i : ℝ) * (i ! : ℝ) * ((j - i) ! : ℝ) = (j ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'.1
      have hj_fac_ne : (j ! : ℝ) ≠ 0 := by positivity
      have hi_fac_ne : (i ! : ℝ) ≠ 0 := by positivity
      have hji_fac_ne : (((j - i) ! : ℝ)) ≠ 0 := by positivity
      have hpow_split : z ^ j = z ^ i * z ^ (j - i) := by
        rw [← pow_add, Nat.add_sub_of_le hj'.1]
      rw [hpow_split]
      field_simp [hj_fac_ne, hi_fac_ne, hji_fac_ne]
      rw [← hfac_choose]
      ring
  rw [hinner, Real.regularizedUpperGamma_natCast (by omega : n - i + 1 ≠ 0) hz]
  have hexp : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    (-1 : ℝ) ^ i * (ascPochhammer ℝ n).eval (-(i : ℝ) * α) * (z ^ i / (i ! : ℝ)) *
        ∑ k ∈ Finset.range (n - i + 1), z ^ k / (k ! : ℝ)
      = (-1 : ℝ) ^ i * (ascPochhammer ℝ n).eval (-(i : ℝ) * α) *
          (Real.exp z * Real.exp (-z)) * (z ^ i / (i ! : ℝ)) *
          ∑ k ∈ Finset.range (n - i + 1), z ^ k / (k ! : ℝ) := by
        rw [hexp]
        ring
    _ = (-1 : ℝ) ^ i * (ascPochhammer ℝ n).eval (-(i : ℝ) * α) *
          Real.exp z * (z ^ i / (i ! : ℝ)) *
          (Real.exp (-z) * ∑ k ∈ Finset.range (n - i + 1), z ^ k / (k ! : ℝ)) := by ring

private lemma sum_choose_neg_one_pow_mul_pow_eq_stirlingSecond (v j : ℕ) :
    ((j ! : ℝ))⁻¹ * ∑ i ∈ Finset.range (j + 1),
        (Nat.choose j i : ℝ) * (-1 : ℝ) ^ (j - i) * (i : ℝ) ^ v =
      (Nat.stirlingSecond v j : ℝ) := by
  have heval_pow := fun m : ℕ ↦
    congrArg (Polynomial.eval (m : ℝ)) (X_pow_eq_sum_stirlingSecond_descPochhammer ℝ v)
  have hbin : ∀ k i : ℕ,
      (descPochhammer ℝ k).eval (i : ℝ) = (k ! : ℝ) * (Nat.choose i k : ℝ) := by
    intro k i
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    rfl
  have hsum :
      ∑ i ∈ Finset.range (j + 1),
          (Nat.choose j i : ℝ) * (-1 : ℝ) ^ (j - i) * (i : ℝ) ^ v =
        ∑ k ∈ Finset.range (v + 1),
          (Nat.stirlingSecond v k : ℝ) * (k ! : ℝ) *
            ∑ i ∈ Finset.range (j + 1),
              (Nat.choose j i : ℝ) * (-1 : ℝ) ^ (j - i) * (Nat.choose i k : ℝ) := by
    trans ∑ i ∈ Finset.range (j + 1), ∑ k ∈ Finset.range (v + 1),
      (Nat.choose j i : ℝ) * (-1 : ℝ) ^ (j - i) *
        ((Nat.stirlingSecond v k : ℝ) * ((k ! : ℝ) * (Nat.choose i k : ℝ)))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := heval_pow i
      rw [eval_pow, eval_X, eval_finsetSum] at hi
      simp_rw [smul_eq_C_mul, eval_mul, eval_C, hbin] at hi
      rw [hi, Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
  have horth : ∀ k : ℕ,
      ∑ i ∈ Finset.range (j + 1),
          (Nat.choose j i : ℝ) * (-1 : ℝ) ^ (j - i) * (Nat.choose i k : ℝ) =
        if k = j then 1 else 0 := by
    intro k
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · refine (Finset.sum_eq_zero fun i hi ↦ ?_).trans ?_
      · have hij : i < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hjk
        rw [Nat.choose_eq_zero_of_lt hij, Nat.cast_zero, mul_zero]
      · simp [hjk.ne']
    · rw [ite_eq_left rfl, Finset.sum_range_succ,
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, mul_zero]]
      simp
    · rw [ite_eq_right hkj.ne]
      have hsub :
          ∑ i ∈ Finset.range (j + 1),
              (Nat.choose j i : ℝ) * (-1 : ℝ) ^ (j - i) * (Nat.choose i k : ℝ) =
            ∑ m ∈ Finset.range (j - k + 1),
              (Nat.choose j k : ℝ) * (Nat.choose (j - k) m : ℝ) * (-1 : ℝ) ^ (j - k - m) := by
        rw [Finset.range_eq_Ico]
        have hsplit :
            ∑ i ∈ Finset.Ico 0 (j + 1),
                (Nat.choose j i : ℝ) * (-1 : ℝ) ^ (j - i) * (Nat.choose i k : ℝ) =
              ∑ i ∈ Finset.Ico 0 k,
                  (Nat.choose j i : ℝ) * (-1 : ℝ) ^ (j - i) * (Nat.choose i k : ℝ) +
                ∑ i ∈ Finset.Ico k (j + 1),
                  (Nat.choose j i : ℝ) * (-1 : ℝ) ^ (j - i) * (Nat.choose i k : ℝ) :=
          (Finset.sum_Ico_consecutive _ (Nat.zero_le k) (by omega)).symm
        rw [hsplit]
        have hlow :
            ∑ i ∈ Finset.Ico 0 k,
                (Nat.choose j i : ℝ) * (-1 : ℝ) ^ (j - i) * (Nat.choose i k : ℝ) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hi).2, Nat.cast_zero, mul_zero]
        rw [hlow, zero_add]
        refine Finset.sum_bij (fun i _ ↦ i - k) ?_ ?_ ?_ ?_
        · intro i hi
          have hi' := Finset.mem_Ico.mp hi
          exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := (Finset.mem_Ico.mp hi₁).1
          have h2 := (Finset.mem_Ico.mp hi₂).1
          omega
        · intro m hm
          have hm' := Finset.mem_range.mp hm
          exact ⟨k + m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          have hi' := Finset.mem_Ico.mp hi
          have hchoose : Nat.choose j i * Nat.choose i k =
              Nat.choose j k * Nat.choose (j - k) (i - k) :=
            Nat.choose_mul (n := j) (k := i) (s := k) (by omega)
          have hcast :
              (Nat.choose j i : ℝ) * (Nat.choose i k : ℝ) =
                (Nat.choose j k : ℝ) * (Nat.choose (j - k) (i - k) : ℝ) := by
            exact_mod_cast hchoose
          have hexp_eq : j - i = j - k - (i - k) := by omega
          rw [hexp_eq]
          calc
            (Nat.choose j i : ℝ) * (-1 : ℝ) ^ (j - k - (i - k)) * (Nat.choose i k : ℝ)
              = ((Nat.choose j i : ℝ) * (Nat.choose i k : ℝ)) *
                  (-1 : ℝ) ^ (j - k - (i - k)) := by ring
            _ = (Nat.choose j k : ℝ) * (Nat.choose (j - k) (i - k) : ℝ) *
                  (-1 : ℝ) ^ (j - k - (i - k)) := by rw [hcast]
      rw [hsub]
      have hbin_zero :
          ∑ m ∈ Finset.range (j - k + 1),
              (Nat.choose (j - k) m : ℝ) * (-1 : ℝ) ^ (j - k - m) =
            ((1 : ℝ) + (-1 : ℝ)) ^ (j - k) := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      have hpull :
          ∑ m ∈ Finset.range (j - k + 1),
              (Nat.choose j k : ℝ) * (Nat.choose (j - k) m : ℝ) * (-1 : ℝ) ^ (j - k - m) =
            (Nat.choose j k : ℝ) *
              ∑ m ∈ Finset.range (j - k + 1),
                (Nat.choose (j - k) m : ℝ) * (-1 : ℝ) ^ (j - k - m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      rw [hpull, hbin_zero, add_neg_cancel, zero_pow (by omega : j - k ≠ 0), mul_zero]
  rw [hsum]
  simp_rw [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  have hj_ne : (j ! : ℝ) ≠ 0 := by positivity
  split_ifs with hjv
  · field_simp [hj_ne]
  · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : v < j)]

/-- Stirling double-sum identity for generalized factorial coefficients with negative parameters:
`∑ j ∈ range (n + 1), genFactCoeff n j (-σ) * (-ζ) ^ j =
  ∑ v ∈ range (n + 1), stirlingFirst n v * σ ^ v * ∑ j ∈ range (v + 1), ζ ^ j * stirlingSecond v j`.
-/
theorem sum_genFactCoeff_neg_eq_stirling (n : ℕ) (σ ζ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), genFactCoeff n j (-σ) * (-ζ) ^ j =
      ∑ v ∈ Finset.range (n + 1), (Nat.stirlingFirst n v : ℝ) * σ ^ v *
        ∑ j ∈ Finset.range (v + 1), ζ ^ j * (Nat.stirlingSecond v j : ℝ) := by
  have hpoc : ∀ i : ℕ,
      (ascPochhammer ℝ n).eval (-(i : ℝ) * (-σ)) =
        ∑ v ∈ Finset.range (n + 1), (Nat.stirlingFirst n v : ℝ) * σ ^ v * (i : ℝ) ^ v := by
    intro i
    have h := congrArg (Polynomial.eval ((i : ℝ) * σ)) (ascPochhammer_eq_sum_stirlingFirst ℝ n)
    have harg : -(i : ℝ) * (-σ) = (i : ℝ) * σ := by ring
    rw [harg, h, eval_finsetSum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [smul_eq_C_mul, eval_mul, eval_C, eval_pow, eval_X, mul_pow]
    ring
  have hstep1 :
      ∑ j ∈ Finset.range (n + 1), genFactCoeff n j (-σ) * (-ζ) ^ j =
        ∑ j ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1),
          (Nat.stirlingFirst n v : ℝ) * σ ^ v * ζ ^ j *
            (((j ! : ℝ))⁻¹ * ∑ i ∈ Finset.range (j + 1),
              (Nat.choose j i : ℝ) * (-1 : ℝ) ^ (j - i) * (i : ℝ) ^ v) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [genFactCoeff_def]
    have hneg_pow : ∀ i ∈ Finset.range (j + 1),
        (-1 : ℝ) ^ i * (-ζ) ^ j = (-1 : ℝ) ^ (j - i) * ζ ^ j := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 : (-ζ) ^ j = (-1 : ℝ) ^ j * ζ ^ j := by
        rw [← mul_pow]
        ring_nf
      have h2 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (j - i) := by
        have hj_eq : j = (j - i) + i := (Nat.sub_add_cancel hij).symm
        conv_lhs => rw [hj_eq, pow_add]
        calc
          (-1 : ℝ) ^ i * ((-1 : ℝ) ^ (j - i) * (-1 : ℝ) ^ i)
            = (-1 : ℝ) ^ (j - i) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) := by ring
          _ = (-1 : ℝ) ^ (j - i) := by rw [← mul_pow]; simp
      rw [h1]
      calc
        (-1 : ℝ) ^ i * ((-1 : ℝ) ^ j * ζ ^ j)
          = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ j) * ζ ^ j := by ring
        _ = (-1 : ℝ) ^ (j - i) * ζ ^ j := by rw [h2]
    calc
      (((j ! : ℝ))⁻¹ * ∑ i ∈ Finset.range (j + 1),
          (Nat.choose j i : ℝ) * (-1 : ℝ) ^ i * (ascPochhammer ℝ n).eval (-(i : ℝ) * (-σ))) *
          (-ζ) ^ j
        = ∑ i ∈ Finset.range (j + 1),
            ((j ! : ℝ))⁻¹ * (Nat.choose j i : ℝ) * ((-1 : ℝ) ^ i * (-ζ) ^ j) *
              (ascPochhammer ℝ n).eval (-(i : ℝ) * (-σ)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = ∑ i ∈ Finset.range (j + 1), ∑ v ∈ Finset.range (n + 1),
            (Nat.stirlingFirst n v : ℝ) * σ ^ v * ζ ^ j *
              (((j ! : ℝ))⁻¹ * ((Nat.choose j i : ℝ) * (-1 : ℝ) ^ (j - i) * (i : ℝ) ^ v)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hneg_pow i hi, hpoc i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          ring
      _ = ∑ v ∈ Finset.range (n + 1),
            (Nat.stirlingFirst n v : ℝ) * σ ^ v * ζ ^ j *
              (((j ! : ℝ))⁻¹ * ∑ i ∈ Finset.range (j + 1),
                (Nat.choose j i : ℝ) * (-1 : ℝ) ^ (j - i) * (i : ℝ) ^ v) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvn : v ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  simp_rw [sum_choose_neg_one_pow_mul_pow_eq_stirlingSecond]
  rw [Finset.mul_sum]
  have htrunc :
      ∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingFirst n v : ℝ) * σ ^ v * ζ ^ j * (Nat.stirlingSecond v j : ℝ) =
        ∑ j ∈ Finset.range (v + 1),
          (Nat.stirlingFirst n v : ℝ) * σ ^ v * (ζ ^ j * (Nat.stirlingSecond v j : ℝ)) := by
    have hsplit : Finset.range (n + 1) =
        Finset.range (v + 1) ∪ Finset.Ico (v + 1) (n + 1) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.succ_le_succ hvn)).symm
    have hdisj : Disjoint (Finset.range (v + 1)) (Finset.Ico (v + 1) (n + 1)) := by
      rw [Finset.range_eq_Ico]
      exact Finset.Ico_disjoint_Ico_consecutive 0 (v + 1) (n + 1)
    rw [hsplit, Finset.sum_union hdisj]
    have htail :
        ∑ j ∈ Finset.Ico (v + 1) (n + 1),
            (Nat.stirlingFirst n v : ℝ) * σ ^ v * ζ ^ j * (Nat.stirlingSecond v j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hvj : v < j := (Finset.mem_Ico.mp hj).1
        rw [Nat.stirlingSecond_eq_zero_of_lt hvj, Nat.cast_zero, mul_zero]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact htrunc

private lemma hasSum_poisson_descFactorial (ζ : ℝ) (j : ℕ) :
    HasSum (fun m : ℕ ↦ Real.exp (-ζ) * (ζ ^ m / (m ! : ℝ)) * (m.descFactorial j : ℝ))
      (ζ ^ j) := by
  rw [← hasSum_nat_add_iff' j]
  have hlow :
      ∑ m ∈ Finset.range j,
          Real.exp (-ζ) * (ζ ^ m / (m ! : ℝ)) * (m.descFactorial j : ℝ) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hm)]
      simp
  rw [hlow, sub_zero]
  have hexp : HasSum (fun k : ℕ ↦ Real.exp (-ζ) * (ζ ^ k / (k ! : ℝ))) 1 := by
    convert (NormedSpace.expSeries_div_hasSum_exp ζ).mul_left (Real.exp (-ζ)) using 1
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  convert hexp.mul_left (ζ ^ j) using 1
  · ext k
    have hfac : ((k + j) ! : ℝ) = (k ! : ℝ) * ((k + j).descFactorial j : ℝ) := by
      rw [← Nat.factorial_mul_descFactorial (Nat.le_add_left j k), Nat.add_sub_cancel]
      push_cast
      ring
    have hk_ne : (k ! : ℝ) ≠ 0 := by positivity
    have hd_ne : (((k + j).descFactorial j : ℝ)) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega))
    rw [hfac, pow_add]
    field_simp [hk_ne, hd_ne]
  · ring

private lemma hasSum_poisson_pow_eq_stirlingSecond (ζ : ℝ) (v : ℕ) :
    HasSum (fun m : ℕ ↦ Real.exp (-ζ) * (ζ ^ m / (m ! : ℝ)) * (m : ℝ) ^ v)
      (∑ j ∈ Finset.range (v + 1), ζ ^ j * (Nat.stirlingSecond v j : ℝ)) := by
  have hterm :
      (fun m : ℕ ↦ Real.exp (-ζ) * (ζ ^ m / (m ! : ℝ)) * (m : ℝ) ^ v) =
        fun m : ℕ ↦ ∑ j ∈ Finset.range (v + 1),
          (Nat.stirlingSecond v j : ℝ) *
            (Real.exp (-ζ) * (ζ ^ m / (m ! : ℝ)) * (m.descFactorial j : ℝ)) := by
    ext m
    have hm := congrArg (Polynomial.eval (m : ℝ))
      (X_pow_eq_sum_stirlingSecond_descPochhammer ℝ v)
    rw [eval_pow, eval_X, eval_finsetSum] at hm
    simp_rw [smul_eq_C_mul, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial] at hm
    rw [hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hterm]
  have hsum := hasSum_sum (s := Finset.range (v + 1)) fun j _ ↦
    (hasSum_poisson_descFactorial ζ j).mul_left (Nat.stirlingSecond v j : ℝ)
  convert hsum using 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Poisson series identity for generalized factorial coefficients with negative parameters:
`∑_{m ≥ 0} e^{-ζ} (ζ^m / m!) (m σ)_(n) = ∑_{j = 0}^n genFactCoeff n j (-σ) (-ζ)^j` across all
`σ, ζ : ℝ`. -/
theorem hasSum_genFactCoeff_neg_poisson (n : ℕ) (σ ζ : ℝ) :
    HasSum (fun m : ℕ ↦ Real.exp (-ζ) * (ζ ^ m / (m ! : ℝ)) *
        (ascPochhammer ℝ n).eval ((m : ℝ) * σ))
      (∑ j ∈ Finset.range (n + 1), genFactCoeff n j (-σ) * (-ζ) ^ j) := by
  rw [sum_genFactCoeff_neg_eq_stirling]
  have hterm :
      (fun m : ℕ ↦ Real.exp (-ζ) * (ζ ^ m / (m ! : ℝ)) *
          (ascPochhammer ℝ n).eval ((m : ℝ) * σ)) =
        fun m : ℕ ↦ ∑ v ∈ Finset.range (n + 1),
          ((Nat.stirlingFirst n v : ℝ) * σ ^ v) *
            (Real.exp (-ζ) * (ζ ^ m / (m ! : ℝ)) * (m : ℝ) ^ v) := by
    ext m
    have hm := congrArg (Polynomial.eval ((m : ℝ) * σ)) (ascPochhammer_eq_sum_stirlingFirst ℝ n)
    rw [eval_finsetSum] at hm
    simp_rw [smul_eq_C_mul, eval_mul, eval_C, eval_pow, eval_X, mul_pow] at hm
    rw [hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  rw [hterm]
  exact hasSum_sum fun v _ ↦
    (hasSum_poisson_pow_eq_stirlingSecond ζ v).mul_left ((Nat.stirlingFirst n v : ℝ) * σ ^ v)

/-- `tsum` formulation of the Poisson series identity for `genFactCoeff n j (-σ)`. -/
theorem sum_genFactCoeff_neg_eq_tsum_poisson (n : ℕ) (σ ζ : ℝ) :
    ∑ j ∈ Finset.range (n + 1), genFactCoeff n j (-σ) * (-ζ) ^ j =
      ∑' m : ℕ, Real.exp (-ζ) * (ζ ^ m / (m ! : ℝ)) *
        (ascPochhammer ℝ n).eval ((m : ℝ) * σ) :=
  (hasSum_genFactCoeff_neg_poisson n σ ζ).tsum_eq.symm

end Papers.arxiv_2111_02731

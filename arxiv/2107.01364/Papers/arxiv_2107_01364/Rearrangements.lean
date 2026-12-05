module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim Gilula,
   "A Class of Simple Rearrangements of the Alternating Harmonic Series", arXiv:2107.01364 (v1),
   https://arxiv.org/abs/2107.01364, Amer. Math. Monthly 125 (2018), no. 3, 245-256,
   doi:10.1080/00029890.2017.1409571. Original paper copyright (c) 2018 Maxim Gilula, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
   See README.md.
-/

public import Papers.arxiv_2107_01364.Density
public import Papers.arxiv_2107_01364.Permutations

import PaperLib.Analysis.SpecialFunctions.DigammaMultiplication
import Mathlib.Analysis.PSeries

/-!
# Explicit Involution Rearrangements of the Alternating Harmonic Series

This module proves the main theorem and corollaries on two-class involution rearrangements of the
alternating harmonic series from Maxim Gilula,
*A Class of Simple Rearrangements of the Alternating Harmonic Series* (`arXiv:2107.01364v1`).

## Main declarations

- `Papers.arxiv_2107_01364.altHarmonicTerm`, `Papers.arxiv_2107_01364.altHarmonicTerm_def`,
  `abs_altHarmonicTerm`, `tendsto_altHarmonicTerm_perm`,
  `Papers.arxiv_2107_01364.tendsto_sum_range_altHarmonic`,
  `Papers.arxiv_2107_01364.tendsto_sum_Icc_altHarmonic`,
  `Papers.arxiv_2107_01364.not_summable_abs_altHarmonicTerm`:
  terms of the alternating harmonic series, termwise convergence to `0` under any permutation of
  `ℕ+`, convergence of partial sums to `Real.log 2`, and divergence of the series of absolute
  values (conditional convergence).
- `Papers.arxiv_2107_01364.tendsto_sum_range_altHarmonic_residueSwapPerm`,
  `Papers.arxiv_2107_01364.tendsto_altHarmonic_residueSwapPerm`,
  `Papers.arxiv_2107_01364.tendsto_altHarmonic_residueSwapPerm_of_admissible`:
  explicit limit evaluation for admissible two-class involution rearrangements via the `2 * a * c`
  block decomposition, balanced rational-block summation, and Gauss' digamma multiplication
  formula.
- `Papers.arxiv_2107_01364.isAdmissibleQuadruple_three_one_six_two`,
  `Papers.arxiv_2107_01364.involutionRearrangementValue_three_one_six_two`,
  `Papers.arxiv_2107_01364.tendsto_altHarmonic_three_one_six_two`:
  explicit asymmetric witness `(3, 1, 6, 2)` evaluating to `5 * Real.log 2 / 6`.
- `Papers.arxiv_2107_01364.tendsto_altHarmonic_introSwapPerm`,
  `Papers.arxiv_2107_01364.tendsto_sum_range_altHarmonic_introSwapPerm`:
  convergence of the introductory `(2, 1, 4, 2)` rearrangement to `Real.log 2 / 4`.
- `Papers.arxiv_2107_01364.abs_sum_range_neg_one_pow_mul_le`,
  `Papers.arxiv_2107_01364.tendsto_sum_Icc_sub_residueSwapPerm_of_odd`,
  `Papers.arxiv_2107_01364.tendsto_altHarmonic_residueSwapPerm_of_odd`:
  elementary alternating-monotone sum bound and direct partial-sum difference proof showing that
  when `a` and `c` are both odd, the rearranged series converges to `Real.log 2`.
- `Papers.arxiv_2107_01364.dense_rearrangedAltHarmonic_limits`,
  `Papers.arxiv_2107_01364.rearrangedAltHarmonic_limit_ne_zero`:
  density in `ℝ` and non-vanishing of the set of limits realized by admissible involution
  rearrangements.

## Source correspondence

Corresponds to `main.tex`:
- Introduction conditional convergence & `(2, 1, 4, 2)` example (`lines 62, 73, 76-90`):
  `Papers.arxiv_2107_01364.tendsto_sum_Icc_altHarmonic`,
  `Papers.arxiv_2107_01364.not_summable_abs_altHarmonicTerm`,
  `Papers.arxiv_2107_01364.tendsto_altHarmonic_introSwapPerm`,
  `Papers.arxiv_2107_01364.tendsto_sum_range_altHarmonic_introSwapPerm`.
- Main Theorem (`lines 111-127, 258-322`):
  `Papers.arxiv_2107_01364.tendsto_sum_range_altHarmonic_residueSwapPerm`,
  `Papers.arxiv_2107_01364.tendsto_altHarmonic_residueSwapPerm`,
  `Papers.arxiv_2107_01364.tendsto_altHarmonic_residueSwapPerm_of_admissible`.
- Section 2.2(A) direct equation (1) proof for odd `a, c` (`lines 207-215`):
  `Papers.arxiv_2107_01364.abs_sum_range_neg_one_pow_mul_le`,
  `Papers.arxiv_2107_01364.tendsto_sum_Icc_sub_residueSwapPerm_of_odd`,
  `Papers.arxiv_2107_01364.tendsto_altHarmonic_residueSwapPerm_of_odd`.
- Section 2.2(B) & (C) series-limit corollaries (`lines 217-225`):
  `Papers.arxiv_2107_01364.dense_rearrangedAltHarmonic_limits`,
  `Papers.arxiv_2107_01364.rearrangedAltHarmonic_limit_ne_zero`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2107_01364

open Filter Topology

/-! ### 1. Alternating Harmonic Term and Conditional Convergence -/

/-- The `n`-th term `(-1) ^ (n + 1) / n` of the alternating harmonic series for `n : ℕ+`. -/
def altHarmonicTerm (n : ℕ+) : ℝ :=
  (-1 : ℝ) ^ ((n : ℕ) + 1) / (n : ℝ)

/-- Definitional unfolding lemma for `altHarmonicTerm`. -/
theorem altHarmonicTerm_def (n : ℕ+) :
    altHarmonicTerm n = (-1 : ℝ) ^ ((n : ℕ) + 1) / (n : ℝ) :=
  rfl

private lemma altHarmonicTerm_mk (n : ℕ) (hn : 0 < n) :
    altHarmonicTerm (⟨n, hn⟩ : ℕ+) = (-1 : ℝ) ^ (n + 1) / (n : ℝ) :=
  rfl

/-- Absolute value of `altHarmonicTerm n`. -/
@[simp]
theorem abs_altHarmonicTerm (n : ℕ+) :
    |altHarmonicTerm n| = ((n : ℕ) : ℝ)⁻¹ := by
  rw [altHarmonicTerm_def, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (Nat.cast_pos.mpr n.pos), one_div]

/-- For any permutation `φ` of `ℕ+`, the rearranged terms `altHarmonicTerm (φ (n + 1))`
converge to `0` as `n → ∞`. -/
theorem tendsto_altHarmonicTerm_perm (φ : Equiv.Perm ℕ+) :
    Tendsto (fun n : ℕ ↦ altHarmonicTerm (φ n.succPNat)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have habs : (abs ∘ fun n : ℕ ↦ altHarmonicTerm (φ n.succPNat)) =
      fun n : ℕ ↦ ((φ n.succPNat : ℕ) : ℝ)⁻¹ := by
    ext n
    exact abs_altHarmonicTerm (φ n.succPNat)
  rw [habs]
  have hinj : Function.Injective (fun n : ℕ ↦ (φ n.succPNat : ℕ)) :=
    fun m n h ↦ Nat.succPNat_injective (φ.injective (PNat.eq h))
  have htend : Tendsto (fun n : ℕ ↦ (φ n.succPNat : ℕ)) atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using hinj.tendsto_cofinite
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp htend)

/-- The `0`-indexed partial sums of `altHarmonicTerm` converge to `Real.log 2`. -/
theorem tendsto_sum_range_altHarmonic :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, altHarmonicTerm n.succPNat)
      atTop (𝓝 (Real.log 2)) := by
  refine Real.tendsto_sum_range_alternatingHarmonic.congr fun N ↦ ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [altHarmonicTerm_def, Nat.succPNat_coe, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
    add_assoc n 1 1, pow_add, show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, mul_one]

/-- The `1`-indexed partial sums of `altHarmonicTerm` converge to `Real.log 2`. -/
theorem tendsto_sum_Icc_altHarmonic :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, altHarmonicTerm n.toPNat')
      atTop (𝓝 (Real.log 2)) := by
  refine Real.tendsto_sum_Icc_alternatingHarmonic.congr fun N ↦ ?_
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [altHarmonicTerm_def, PNat.toPNat'_coe hn_pos]

/-- The alternating harmonic series is not absolutely summable, so it converges conditionally. -/
theorem not_summable_abs_altHarmonicTerm :
    ¬ Summable (fun n : ℕ+ ↦ |altHarmonicTerm n|) := by
  intro hsum
  have hinj : Function.Injective Nat.succPNat := Nat.succPNat_injective
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    have hcomp := hsum.comp_injective hinj
    refine hcomp.congr fun n ↦ ?_
    simp only [Function.comp_apply, abs_altHarmonicTerm, Nat.succPNat_coe, one_div]
  rw [summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1] at hnat
  exact Real.not_summable_one_div_natCast hnat

/-! ### 2. Main Theorem: Two-Class Involution Rearrangements -/

private lemma sum_range_two_mul_neg_one_pow_mul (a M : ℕ) (ha : Odd a) :
    ∑ n ∈ Finset.range (2 * M), (-1 : ℝ) ^ (a * n) = 0 := by
  rw [mul_comm 2 M, Finset.sum_range_mul_eq_sum_sum_digamma_multiplication]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hev : Even (a * (2 * k + 0)) := Even.mul_left ⟨k, by omega⟩ a
  have hodd : (-1 : ℝ) ^ (a * (2 * k + 1)) = -1 := by
    rw [mul_add, mul_one, pow_add, (Even.mul_left ⟨k, by omega⟩ a).neg_one_pow,
      ha.neg_one_pow, one_mul]
  rw [hev.neg_one_pow, hodd]
  ring

private def ratBlockDiff (a b c : ℕ+) (k : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (2 * (a : ℕ)),
    altHarmonicTerm ⟨2 * (a : ℕ) ^ 2 * k + (a : ℕ) * n + b, Nat.add_pos_right _ b.pos⟩ -
  ∑ n ∈ Finset.range (2 * (c : ℕ)),
    altHarmonicTerm ⟨2 * (a : ℕ) * c * k + (a : ℕ) * n + b, Nat.add_pos_right _ b.pos⟩

private lemma hasSum_ratBlockDiff (a b c : ℕ+) :
    HasSum (ratBlockDiff a b c)
      (Real.log ((c : ℝ) / a) * (((-1 : ℝ) ^ (b : ℕ) + (-1 : ℝ) ^ ((a : ℕ) + b)) / (2 * a))) := by
  let ι := Fin (2 * (a : ℕ)) ⊕ Fin (2 * (c : ℕ))
  let aa : ι → ℝ := Sum.elim (fun _ ↦ 2 * ((a : ℕ) : ℝ) ^ 2) (fun _ ↦ 2 * ((a : ℕ) : ℝ) * c)
  let bb : ι → ℝ :=
    Sum.elim (fun n ↦ ((a : ℕ) : ℝ) * n + b) (fun n ↦ ((a : ℕ) : ℝ) * n + b)
  let cc : ι → ℝ :=
    Sum.elim (fun n ↦ (-1 : ℝ) ^ ((a : ℕ) * n.val + (b : ℕ) + 1))
      (fun n ↦ (-1 : ℝ) ^ ((a : ℕ) * n.val + (b : ℕ)))
  have haa : ∀ i : ι, 0 < aa i := by
    rintro (n | n) <;> dsimp [aa] <;> positivity
  have hbb : ∀ i : ι, 0 < bb i := by
    rintro (n | n) <;> dsimp [bb] <;> positivity
  have hcc : ∑ i : ι, cc i / aa i = 0 := by
    rw [Fintype.sum_sum_type]
    dsimp [aa, cc]
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ) + 1) /
      (2 * ((a : ℕ) : ℝ) ^ 2)),
      Fin.sum_univ_eq_sum_range (fun n ↦ (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ)) /
      (2 * ((a : ℕ) : ℝ) * c))]
    rcases Nat.even_or_odd (a : ℕ) with ha | ha
    · have h1 : ∑ n ∈ Finset.range (2 * (a : ℕ)),
          (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ) + 1) / (2 * ((a : ℕ) : ℝ) ^ 2) =
          (2 * ((a : ℕ) : ℝ)) * ((-1 : ℝ) ^ ((b : ℕ) + 1) / (2 * ((a : ℕ) : ℝ) ^ 2)) := by
        have hterm : ∀ n ∈ Finset.range (2 * (a : ℕ)),
            (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ) + 1) / (2 * ((a : ℕ) : ℝ) ^ 2) =
            (-1 : ℝ) ^ ((b : ℕ) + 1) / (2 * ((a : ℕ) : ℝ) ^ 2) := by
          intro n _
          rw [add_assoc, pow_add, (ha.mul_right n).neg_one_pow, one_mul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
      have h2 : ∑ n ∈ Finset.range (2 * (c : ℕ)),
          (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ)) / (2 * ((a : ℕ) : ℝ) * c) =
          (2 * ((c : ℕ) : ℝ)) * ((-1 : ℝ) ^ (b : ℕ) / (2 * ((a : ℕ) : ℝ) * c)) := by
        have hterm : ∀ n ∈ Finset.range (2 * (c : ℕ)),
            (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ)) / (2 * ((a : ℕ) : ℝ) * c) =
            (-1 : ℝ) ^ (b : ℕ) / (2 * ((a : ℕ) : ℝ) * c) := by
          intro n _
          rw [pow_add, (ha.mul_right n).neg_one_pow, one_mul]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
      rw [h1, h2, pow_succ]
      have ha_ne : ((a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
      have hc_ne : ((c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr c.pos.ne'
      field_simp
      ring
    · have h1 : ∑ n ∈ Finset.range (2 * (a : ℕ)),
          (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ) + 1) / (2 * ((a : ℕ) : ℝ) ^ 2) = 0 := by
        have hfactor : ∀ n : ℕ, (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ) + 1) /
            (2 * ((a : ℕ) : ℝ) ^ 2) =
            ((-1 : ℝ) ^ ((b : ℕ) + 1) / (2 * ((a : ℕ) : ℝ) ^ 2)) * (-1 : ℝ) ^ ((a : ℕ) * n) := by
          intro n
          rw [add_assoc, pow_add]
          ring
        simp_rw [hfactor, ← Finset.mul_sum, sum_range_two_mul_neg_one_pow_mul (a : ℕ) (a : ℕ) ha,
          mul_zero]
      have h2 : ∑ n ∈ Finset.range (2 * (c : ℕ)),
          (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ)) / (2 * ((a : ℕ) : ℝ) * c) = 0 := by
        have hfactor : ∀ n : ℕ, (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ)) /
            (2 * ((a : ℕ) : ℝ) * c) =
            ((-1 : ℝ) ^ (b : ℕ) / (2 * ((a : ℕ) : ℝ) * c)) * (-1 : ℝ) ^ ((a : ℕ) * n) := by
          intro n
          rw [pow_add]
          ring
        simp_rw [hfactor, ← Finset.mul_sum, sum_range_two_mul_neg_one_pow_mul (a : ℕ) (c : ℕ) ha,
          mul_zero]
      rw [h1, h2, add_zero]
  have heq : ∀ k : ℕ, ratBlockDiff a b c k = ∑ i : ι, cc i / (aa i * k + bb i) := by
    intro k
    rw [Fintype.sum_sum_type]
    dsimp [ratBlockDiff, aa, bb, cc]
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ) + 1) /
        (2 * ((a : ℕ) : ℝ) ^ 2 * k + (((a : ℕ) : ℝ) * n + b))),
      Fin.sum_univ_eq_sum_range (fun n ↦ (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ)) /
        (2 * ((a : ℕ) : ℝ) * c * k + (((a : ℕ) : ℝ) * n + b)))]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [altHarmonicTerm_mk]
      have hp : (-1 : ℝ) ^ (2 * (a : ℕ) ^ 2 * k + (a : ℕ) * n + (b : ℕ) + 1) =
          (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ) + 1) := by
        rw [add_assoc (2 * (a : ℕ) ^ 2 * k), add_assoc (2 * (a : ℕ) ^ 2 * k), pow_add, pow_mul]
        norm_num
      rw [hp]
      push_cast
      ring_nf
    · refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [altHarmonicTerm_mk]
      have hp : -(-1 : ℝ) ^ (2 * (a : ℕ) * c * k + (a : ℕ) * n + (b : ℕ) + 1) =
          (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ)) := by
        rw [add_assoc (2 * (a : ℕ) * c * k), add_assoc (2 * (a : ℕ) * c * k), pow_add,
          show 2 * (a : ℕ) * (c : ℕ) * k = 2 * ((a : ℕ) * c * k) by ring,
          pow_mul (-1 : ℝ) 2, neg_one_sq, one_pow, one_mul, pow_succ]
        norm_num
      rw [← neg_div, hp]
      push_cast
      ring_nf
  have hseries := Real.hasSum_ratBlock_series haa hbb hcc
  have hseries' : HasSum (ratBlockDiff a b c)
      (-∑ i : ι, (cc i / aa i) * Real.digamma (bb i / aa i)) :=
    hseries.congr_fun (fun k ↦ heq k)
  have hval : -∑ i : ι, (cc i / aa i) * Real.digamma (bb i / aa i) =
      Real.log ((c : ℝ) / a) * (((-1 : ℝ) ^ (b : ℕ) + (-1 : ℝ) ^ ((a : ℕ) + b)) / (2 * a)) := by
    rw [Fintype.sum_sum_type]
    dsimp [aa, bb, cc]
    rw [Fin.sum_univ_eq_sum_range (fun n ↦
        (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ) + 1) / (2 * ((a : ℕ) : ℝ) ^ 2) *
          Real.digamma ((((a : ℕ) : ℝ) * n + b) / (2 * ((a : ℕ) : ℝ) ^ 2))),
      Fin.sum_univ_eq_sum_range (fun n ↦
        (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ)) / (2 * ((a : ℕ) : ℝ) * c) *
          Real.digamma ((((a : ℕ) : ℝ) * n + b) / (2 * ((a : ℕ) : ℝ) * c)))]
    have ha_pos : (0 : ℝ) < (a : ℕ) := Nat.cast_pos.mpr a.pos
    have hb_pos : (0 : ℝ) < (b : ℕ) := Nat.cast_pos.mpr b.pos
    have hc_pos : (0 : ℝ) < (c : ℕ) := Nat.cast_pos.mpr c.pos
    have ha_ne : ((a : ℕ) : ℝ) ≠ 0 := ha_pos.ne'
    have hc_ne : ((c : ℕ) : ℝ) ≠ 0 := hc_pos.ne'
    have hsum1 : -∑ n ∈ Finset.range (2 * (a : ℕ)),
        (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ) + 1) / (2 * ((a : ℕ) : ℝ) ^ 2) *
          Real.digamma ((((a : ℕ) : ℝ) * n + b) / (2 * ((a : ℕ) : ℝ) ^ 2)) =
        ((-1 : ℝ) ^ (b : ℕ) / (2 * ((a : ℕ) : ℝ) ^ 2)) *
          ∑ n ∈ Finset.range (2 * (a : ℕ)), (-1 : ℝ) ^ (n * (a : ℕ)) *
            Real.digamma (((n : ℝ) + (b : ℝ) / a) / (2 * (a : ℕ))) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [add_assoc, pow_add, pow_succ, mul_comm (a : ℕ) n]
      have harg : (((a : ℕ) : ℝ) * n + b) / (2 * ((a : ℕ) : ℝ) ^ 2) =
          ((n : ℝ) + (b : ℝ) / a) / (2 * (a : ℕ)) := by
        field_simp
      rw [harg]
      ring
    have hsum2 : -∑ n ∈ Finset.range (2 * (c : ℕ)),
        (-1 : ℝ) ^ ((a : ℕ) * n + (b : ℕ)) / (2 * ((a : ℕ) : ℝ) * c) *
          Real.digamma ((((a : ℕ) : ℝ) * n + b) / (2 * ((a : ℕ) : ℝ) * c)) =
        - (((-1 : ℝ) ^ (b : ℕ) / (2 * ((a : ℕ) : ℝ) * c)) *
          ∑ n ∈ Finset.range (2 * (c : ℕ)), (-1 : ℝ) ^ (n * (a : ℕ)) *
            Real.digamma (((n : ℝ) + (b : ℝ) / a) / (2 * (c : ℕ)))) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [pow_add, mul_comm (a : ℕ) n]
      have harg : (((a : ℕ) : ℝ) * n + b) / (2 * ((a : ℕ) : ℝ) * c) =
          ((n : ℝ) + (b : ℝ) / a) / (2 * (c : ℕ)) := by
        field_simp
      rw [harg]
      ring
    rw [neg_add, hsum1, hsum2,
      Real.sum_range_two_mul_alternating_digamma a.pos (a : ℕ) (div_pos hb_pos ha_pos),
      Real.sum_range_two_mul_alternating_digamma c.pos (a : ℕ) (div_pos hb_pos ha_pos),
      Real.log_div hc_pos.ne' ha_pos.ne', pow_add]
    field_simp
    ring
  rwa [hval] at hseries'

/-- **Theorem 1** (`0`-indexed `Finset.range` form): for an admissible quadruple `(a, b, c, d)`
(`b < a`, `d < c`, `gcd a c ∤ d - b`), the rearranged alternating harmonic series induced by
`residueSwapPerm a b c d hb hd hndvd` converges to `involutionRearrangementValue a b c d`. -/
theorem tendsto_sum_range_altHarmonic_residueSwapPerm (a b c d : ℕ+) (hb : b < a) (hd : d < c)
    (hndvd : ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b)) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.range N, altHarmonicTerm (residueSwapPerm a b c d hb hd hndvd n.succPNat))
      atTop (𝓝 (involutionRearrangementValue a b c d)) := by
  let φ := residueSwapPerm a b c d hb hd hndvd
  have hM : 0 < 2 * (a : ℕ) * c := by positivity
  rw [Filter.tendsto_sum_range_iff_tendsto_sum_range_blocks (tendsto_altHarmonicTerm_perm φ) hM]
  have hmul : Tendsto (fun K : ℕ ↦ K * (2 * (a : ℕ) * c)) atTop atTop :=
    tendsto_atTop_mono (fun K ↦ Nat.le_mul_of_pos_right K hM) tendsto_id
  have hAH : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range (2 * (a : ℕ) * c),
      altHarmonicTerm (Nat.succPNat (2 * (a : ℕ) * c * k + j))) atTop (𝓝 (Real.log 2)) := by
    refine (tendsto_sum_range_altHarmonic.comp hmul).congr fun K ↦ ?_
    rw [Function.comp_apply, Finset.sum_range_mul_eq_sum_sum_digamma_multiplication]
  have hB1 : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ratBlockDiff a b c k) atTop
      (𝓝 (Real.log ((c : ℝ) / a) *
        (((-1 : ℝ) ^ (b : ℕ) + (-1 : ℝ) ^ ((a : ℕ) + b)) / (2 * a)))) :=
    (hasSum_ratBlockDiff a b c).tendsto_sum_nat
  have hB2 : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ratBlockDiff c d a k) atTop
      (𝓝 (Real.log ((a : ℝ) / c) *
        (((-1 : ℝ) ^ (d : ℕ) + (-1 : ℝ) ^ ((c : ℕ) + d)) / (2 * c)))) :=
    (hasSum_ratBlockDiff c d a).tendsto_sum_nat
  have hcomb := (hAH.add hB1).add hB2
  rw [add_assoc, ← involutionRearrangementShift_def, ← involutionRearrangementValue_def] at hcomb
  refine hcomb.congr fun K ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hblock := sum_block_residueSwapPerm a b c d hb hd hndvd altHarmonicTerm k
  have hB1eq :
      ratBlockDiff a b c k =
        ∑ n ∈ Finset.range (2 * (a : ℕ)),
          altHarmonicTerm ⟨2 * (a : ℕ) ^ 2 * k + (a : ℕ) * n + b, Nat.add_pos_right _ b.pos⟩ -
        ∑ n ∈ Finset.range (2 * (c : ℕ)),
          altHarmonicTerm ⟨2 * (a : ℕ) * c * k + (a : ℕ) * n + b, Nat.add_pos_right _ b.pos⟩ :=
    rfl
  have hB2eq :
      ratBlockDiff c d a k =
        ∑ n ∈ Finset.range (2 * (c : ℕ)),
          altHarmonicTerm ⟨2 * (c : ℕ) ^ 2 * k + (c : ℕ) * n + d, Nat.add_pos_right _ d.pos⟩ -
        ∑ n ∈ Finset.range (2 * (a : ℕ)),
          altHarmonicTerm ⟨2 * (a : ℕ) * c * k + (c : ℕ) * n + d, Nat.add_pos_right _ d.pos⟩ := by
    dsimp [ratBlockDiff]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ congrArg altHarmonicTerm (PNat.eq ?_)
    simp only [PNat.mk_coe]
    ring
  rw [hB1eq, hB2eq, ← hblock]

/-- **Theorem 1** (`1`-indexed `Finset.Icc 1 N` form): for an admissible quadruple `(a, b, c, d)`,
the `1`-indexed partial sums of `altHarmonicTerm` rearranged by `residueSwapPerm` converge to
`involutionRearrangementValue a b c d`. -/
theorem tendsto_altHarmonic_residueSwapPerm (a b c d : ℕ+) (hb : b < a) (hd : d < c)
    (hndvd : ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b)) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.Icc 1 N, altHarmonicTerm (residueSwapPerm a b c d hb hd hndvd n.toPNat'))
      atTop (𝓝 (involutionRearrangementValue a b c d)) := by
  rw [Filter.tendsto_sum_Icc_one_iff_tendsto_sum_range]
  refine (tendsto_sum_range_altHarmonic_residueSwapPerm a b c d hb hd hndvd).congr fun N ↦ ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hpn : (n + 1).toPNat' = n.succPNat := PNat.eq (PNat.toPNat'_coe (Nat.succ_pos n))
  rw [hpn]

/-- **Theorem 1** packaged with `IsAdmissibleQuadruple a b c d`. -/
theorem tendsto_altHarmonic_residueSwapPerm_of_admissible {a b c d : ℕ+}
    (hadm : IsAdmissibleQuadruple a b c d) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        altHarmonicTerm (residueSwapPerm a b c d
          ((isAdmissibleQuadruple_iff a b c d).mp hadm).1
          ((isAdmissibleQuadruple_iff a b c d).mp hadm).2.1
          ((isAdmissibleQuadruple_iff a b c d).mp hadm).2.2 n.toPNat'))
      atTop (𝓝 (involutionRearrangementValue a b c d)) :=
  tendsto_altHarmonic_residueSwapPerm a b c d _ _ _

/-- The asymmetric quadruple `(3, 1, 6, 2)` is admissible. -/
theorem isAdmissibleQuadruple_three_one_six_two : IsAdmissibleQuadruple 3 1 6 2 := by
  rw [isAdmissibleQuadruple_iff]
  decide

/-- For the asymmetric witness `(3, 1, 6, 2)`, the target rearrangement value is
`5 * Real.log 2 / 6`. -/
theorem involutionRearrangementValue_three_one_six_two :
    involutionRearrangementValue 3 1 6 2 = 5 * Real.log 2 / 6 := by
  rw [involutionRearrangementValue_def, involutionRearrangementShift_def]
  have h63 : ((6 : ℕ+) : ℝ) / ((3 : ℕ+) : ℝ) = 2 := by norm_num
  have h36 : ((3 : ℕ+) : ℝ) / ((6 : ℕ+) : ℝ) = 2⁻¹ := by norm_num
  rw [h63, h36, Real.log_inv]
  norm_num [PNat.val_ofNat]
  ring

/-- The rearranged alternating harmonic series for the asymmetric witness `(3, 1, 6, 2)`
converges to `5 * Real.log 2 / 6`. -/
theorem tendsto_altHarmonic_three_one_six_two :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N,
        altHarmonicTerm (residueSwapPerm 3 1 6 2 (by decide) (by decide) (by decide) n.toPNat'))
      atTop (𝓝 (5 * Real.log 2 / 6)) := by
  rw [← involutionRearrangementValue_three_one_six_two]
  exact tendsto_altHarmonic_residueSwapPerm 3 1 6 2 (by decide) (by decide) (by decide)

/-! ### 3. Introductory `(2, 1, 4, 2)` Example -/

/-- The introductory `(2, 1, 4, 2)` involution rearrangement (`introSwapPerm`) converges to
`Real.log 2 / 4` (`1`-indexed `Finset.Icc 1 N` partial sums). -/
theorem tendsto_altHarmonic_introSwapPerm :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, altHarmonicTerm (introSwapPerm n.toPNat'))
      atTop (𝓝 (Real.log 2 / 4)) := by
  rw [introSwapPerm_def, ← involutionRearrangementValue_two_one_four_two]
  exact tendsto_altHarmonic_residueSwapPerm 2 1 4 2 (by decide) (by decide) (by decide)

/-- The introductory `(2, 1, 4, 2)` involution rearrangement (`introSwapPerm`) converges to
`Real.log 2 / 4` (`0`-indexed `Finset.range N` partial sums). -/
theorem tendsto_sum_range_altHarmonic_introSwapPerm :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, altHarmonicTerm (introSwapPerm n.succPNat))
      atTop (𝓝 (Real.log 2 / 4)) := by
  rw [introSwapPerm_def, ← involutionRearrangementValue_two_one_four_two]
  exact tendsto_sum_range_altHarmonic_residueSwapPerm 2 1 4 2 (by decide) (by decide) (by decide)

/-! ### 4. Direct Equation (1) Proof for Odd `a` and `c` -/

/-- Elementary alternating-monotone sum bound: if `g : ℕ → ℝ` is antitone and everywhere
nonnegative, then `|∑ i < m, (-1) ^ i * g (k0 + i)| ≤ g k0`. -/
theorem abs_sum_range_neg_one_pow_mul_le {g : ℕ → ℝ} (hg_anti : Antitone g)
    (hg_nonneg : ∀ k : ℕ, 0 ≤ g k) (k0 m : ℕ) :
    |∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * g (k0 + i)| ≤ g k0 := by
  have hbounds : ∀ m k0 : ℕ,
      0 ≤ ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * g (k0 + i) ∧
        ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * g (k0 + i) ≤ g k0 := by
    intro m
    induction m with
    | zero =>
      intro k
      simpa only [Finset.range_zero, Finset.sum_empty, le_refl, true_and] using hg_nonneg k
    | succ m ih =>
      intro k
      obtain ⟨ih_lo, ih_hi⟩ := ih (k + 1)
      have hsplit : ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i * g (k + i) =
          g k - ∑ i ∈ Finset.range m, (-1 : ℝ) ^ i * g (k + 1 + i) := by
        rw [Finset.sum_range_succ', pow_zero, one_mul, add_zero, add_comm _ (g k),
          sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ', add_assoc k 1 i, add_comm 1 i]
        ring
      have hstep : g (k + 1) ≤ g k := hg_anti (Nat.le_succ k)
      rw [hsplit]
      exact ⟨sub_nonneg.mpr (ih_hi.trans hstep), sub_le_self _ ih_lo⟩
  obtain ⟨hlo, hhi⟩ := hbounds m k0
  rwa [abs_of_nonneg hlo]

private lemma tendsto_sum_filter_modEq_lt_zero (a b c d : ℕ+) (hb : b < a)
    (ha : Odd (a : ℕ)) (hc : Odd (c : ℕ)) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ (Finset.Icc 1 N).filter
          (fun n ↦ n ≡ (b : ℕ) [MOD (a : ℕ)] ∧ N < (c : ℕ) * ((n - b) / a) + d),
          (altHarmonicTerm n.toPNat' -
            altHarmonicTerm ⟨(c : ℕ) * ((n - b) / a) + d, Nat.add_pos_right _ d.pos⟩))
      atTop (𝓝 0) := by
  let bound : ℕ → ℝ := fun N ↦
    ((c : ℝ) / ((a : ℝ) * ((N + 1 - (d : ℕ) : ℕ) : ℝ))) + 1 / ((N : ℝ) + 1)
  have hbound_lim : Tendsto bound atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ ((N + 1 - (d : ℕ) : ℕ) : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      refine ⟨Nat.ceil M + (d : ℕ), fun N hN ↦ ?_⟩
      have hge : (d : ℕ) ≤ N + 1 := by omega
      rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_one]
      have hM : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
      have hNd : (Nat.ceil M : ℝ) ≤ (N : ℝ) + 1 - (d : ℝ) := by
        have : (Nat.ceil M : ℝ) + (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      linarith
    have h2' : Tendsto (fun N : ℕ ↦ (c : ℝ) * ((a : ℝ) * ((N + 1 - (d : ℕ) : ℕ) : ℝ))⁻¹)
        atTop (𝓝 ((c : ℝ) * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp (h1.const_mul_atTop (Nat.cast_pos.mpr a.pos)))
    rw [mul_zero] at h2'
    have h2 : Tendsto (fun N : ℕ ↦ (c : ℝ) / ((a : ℝ) * ((N + 1 - (d : ℕ) : ℕ) : ℝ)))
        atTop (𝓝 0) :=
      h2'.congr fun N ↦ (div_eq_mul_inv _ _).symm
    have h3' : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have h3 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
      h3'.congr fun N ↦ (one_div _).symm
    have hsum := h2.add h3
    rwa [add_zero] at hsum
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hbound_lim
  filter_upwards [eventually_ge_atTop (d : ℕ)] with N hNd
  dsimp only [Function.comp_def]
  let F := (Finset.Icc 1 N).filter
    (fun n ↦ n ≡ (b : ℕ) [MOD (a : ℕ)] ∧ N < (c : ℕ) * ((n - b) / a) + d)
  let Q := (Finset.range (N + 1)).filter
    (fun q ↦ (a : ℕ) * q + b ≤ N ∧ N < (c : ℕ) * q + d)
  have hFQ :
      ∑ n ∈ F, (altHarmonicTerm n.toPNat' -
          altHarmonicTerm ⟨(c : ℕ) * ((n - b) / a) + d, Nat.add_pos_right _ d.pos⟩) =
        ∑ q ∈ Q, (altHarmonicTerm ⟨(a : ℕ) * q + b, Nat.add_pos_right _ b.pos⟩ -
          altHarmonicTerm ⟨(c : ℕ) * q + d, Nat.add_pos_right _ d.pos⟩) := by
    refine Finset.sum_bij (fun n _ ↦ (n - b) / a) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hmod := hn.2.1
      have hle_b : (b : ℕ) ≤ n := by
        calc
          (b : ℕ) = n % a := (Eq.trans hmod (Nat.mod_eq_of_lt hb)).symm
          _ ≤ n := Nat.mod_le n a
      have hdvd : (a : ℕ) ∣ n - b := (Nat.modEq_iff_dvd' hle_b).mp hmod.symm
      have hmul : (a : ℕ) * ((n - b) / a) + b = n := by
        rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hle_b]
      have hq_lt : (n - b) / a < N + 1 := by
        have ha1 : 1 ≤ (a : ℕ) := a.pos
        have := Nat.le_mul_of_pos_left ((n - b) / a) ha1
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hmul.le.trans hn.1.2, hn.2.2⟩
    · intro n1 hn1 n2 hn2 heq
      rw [Finset.mem_filter] at hn1 hn2
      have h1 : (a : ℕ) * ((n1 - b) / a) + b = n1 := by
        have hle : (b : ℕ) ≤ n1 :=
          (Eq.trans hn1.2.1 (Nat.mod_eq_of_lt hb)).symm ▸ Nat.mod_le n1 a
        rw [Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hle).mp hn1.2.1.symm),
          Nat.sub_add_cancel hle]
      have h2 : (a : ℕ) * ((n2 - b) / a) + b = n2 := by
        have hle : (b : ℕ) ≤ n2 :=
          (Eq.trans hn2.2.1 (Nat.mod_eq_of_lt hb)).symm ▸ Nat.mod_le n2 a
        rw [Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hle).mp hn2.2.1.symm),
          Nat.sub_add_cancel hle]
      rw [← h1, ← h2, heq]
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨(a : ℕ) * q + b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hq.2.1⟩, ?_, ?_⟩, ?_⟩
      · exact le_trans b.pos (Nat.le_add_left _ _)
      · exact Nat.ModEq.modulus_mul_add
      · rw [Nat.add_sub_cancel, Nat.mul_div_right q a.pos]
        exact hq.2.2
      · rw [Nat.add_sub_cancel, Nat.mul_div_right q a.pos]
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hle : (b : ℕ) ≤ n :=
        (Eq.trans hn.2.1 (Nat.mod_eq_of_lt hb)).symm ▸ Nat.mod_le n a
      have hmul : (a : ℕ) * ((n - b) / a) + b = n := by
        rw [Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hle).mp hn.2.1.symm),
          Nat.sub_add_cancel hle]
      have hpn1 : n.toPNat' = ⟨(a : ℕ) * ((n - b) / a) + b, Nat.add_pos_right _ b.pos⟩ :=
        PNat.eq ((PNat.toPNat'_coe hn.1.1).trans hmul.symm)
      rw [hpn1]
  change |∑ n ∈ F, (altHarmonicTerm n.toPNat' -
      altHarmonicTerm ⟨(c : ℕ) * ((n - b) / a) + d, Nat.add_pos_right _ d.pos⟩)| ≤ bound N
  rw [hFQ]
  by_cases hQ : Q.Nonempty
  · let q0 := Q.min' hQ
    let q1 := Q.max' hQ
    have hq0_mem : q0 ∈ Q := Q.min'_mem hQ
    have hq1_mem : q1 ∈ Q := Q.max'_mem hQ
    have hq01 : q0 ≤ q1 := Q.min'_le q1 hq1_mem
    have hQ_eq : Q = Finset.Icc q0 q1 := by
      ext q
      rw [Finset.mem_Icc]
      constructor
      · intro hq
        exact ⟨Q.min'_le q hq, Q.le_max' q hq⟩
      · rintro ⟨hlo, hhi⟩
        have hq0_spec := (Finset.mem_filter.mp hq0_mem).2
        have hq1_spec := (Finset.mem_filter.mp hq1_mem).2
        have hleN : (a : ℕ) * q + b ≤ N :=
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ hhi) _).trans hq1_spec.1
        have hgtN : N < (c : ℕ) * q + d :=
          lt_of_lt_of_le hq0_spec.2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlo) _)
        have hlt_N1 : q < N + 1 := by
          have ha1 : 1 ≤ (a : ℕ) := a.pos
          have := Nat.le_mul_of_pos_left q ha1
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_N1, hleN, hgtN⟩
    rw [hQ_eq, Finset.sum_sub_distrib, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    have hbound1 : |∑ i ∈ Finset.range (q1 + 1 - q0),
        altHarmonicTerm ⟨(a : ℕ) * (q0 + i) + b, Nat.add_pos_right _ b.pos⟩| ≤
        ((a : ℝ) * q0 + b)⁻¹ := by
      let g : ℕ → ℝ := fun q ↦ ((a : ℝ) * q + b)⁻¹
      have hg_anti : Antitone g := by
        intro x y hxy
        dsimp [g]
        gcongr
      have hg_nn : ∀ q : ℕ, 0 ≤ g q := fun q ↦ by dsimp [g]; positivity
      have hrewrite :
          ∑ i ∈ Finset.range (q1 + 1 - q0),
            altHarmonicTerm ⟨(a : ℕ) * (q0 + i) + b, Nat.add_pos_right _ b.pos⟩ =
          (-1 : ℝ) ^ ((a : ℕ) * q0 + (b : ℕ) + 1) *
            ∑ i ∈ Finset.range (q1 + 1 - q0), (-1 : ℝ) ^ i * g (q0 + i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [altHarmonicTerm_mk]
        have hp : (-1 : ℝ) ^ ((a : ℕ) * (q0 + i) + (b : ℕ) + 1) =
            (-1 : ℝ) ^ ((a : ℕ) * q0 + (b : ℕ) + 1) * (-1 : ℝ) ^ i := by
          rw [mul_add, add_right_comm ((a : ℕ) * q0) ((a : ℕ) * i),
            add_right_comm ((a : ℕ) * q0 + (b : ℕ)) ((a : ℕ) * i), pow_add,
            pow_mul (-1 : ℝ) (a : ℕ) i, ha.neg_one_pow]
        rw [hp]
        dsimp [g]
        push_cast
        ring
      rw [hrewrite, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_sum_range_neg_one_pow_mul_le hg_anti hg_nn q0 (q1 + 1 - q0)
    have hbound2 : |∑ i ∈ Finset.range (q1 + 1 - q0),
        altHarmonicTerm ⟨(c : ℕ) * (q0 + i) + d, Nat.add_pos_right _ d.pos⟩| ≤
        ((c : ℝ) * q0 + d)⁻¹ := by
      let g : ℕ → ℝ := fun q ↦ ((c : ℝ) * q + d)⁻¹
      have hg_anti : Antitone g := by
        intro x y hxy
        dsimp [g]
        gcongr
      have hg_nn : ∀ q : ℕ, 0 ≤ g q := fun q ↦ by dsimp [g]; positivity
      have hrewrite :
          ∑ i ∈ Finset.range (q1 + 1 - q0),
            altHarmonicTerm ⟨(c : ℕ) * (q0 + i) + d, Nat.add_pos_right _ d.pos⟩ =
          (-1 : ℝ) ^ ((c : ℕ) * q0 + (d : ℕ) + 1) *
            ∑ i ∈ Finset.range (q1 + 1 - q0), (-1 : ℝ) ^ i * g (q0 + i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [altHarmonicTerm_mk]
        have hp : (-1 : ℝ) ^ ((c : ℕ) * (q0 + i) + (d : ℕ) + 1) =
            (-1 : ℝ) ^ ((c : ℕ) * q0 + (d : ℕ) + 1) * (-1 : ℝ) ^ i := by
          rw [mul_add, add_right_comm ((c : ℕ) * q0) ((c : ℕ) * i),
            add_right_comm ((c : ℕ) * q0 + (d : ℕ)) ((c : ℕ) * i), pow_add,
            pow_mul (-1 : ℝ) (c : ℕ) i, hc.neg_one_pow]
        rw [hp]
        dsimp [g]
        push_cast
        ring
      rw [hrewrite, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact abs_sum_range_neg_one_pow_mul_le hg_anti hg_nn q0 (q1 + 1 - q0)
    have hq0_gt : N + 1 ≤ (c : ℕ) * q0 + d := (Finset.mem_filter.mp hq0_mem).2.2
    have hinv2 : ((c : ℝ) * q0 + d)⁻¹ ≤ 1 / ((N : ℝ) + 1) := by
      rw [one_div]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast hq0_gt
    have hinv1 : ((a : ℝ) * q0 + b)⁻¹ ≤
        (c : ℝ) / ((a : ℝ) * ((N + 1 - (d : ℕ) : ℕ) : ℝ)) := by
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr a.pos
      have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr c.pos
      have hsub_le : N + 1 - (d : ℕ) ≤ (c : ℕ) * q0 := by omega
      have hsub_pos : 0 < N + 1 - (d : ℕ) := by omega
      have hmul_le : ((a : ℝ) * ((N + 1 - (d : ℕ) : ℕ) : ℝ)) / c ≤ (a : ℝ) * q0 + b := by
        rw [div_le_iff₀ hc_pos]
        have h1 : (a : ℝ) * ((N + 1 - (d : ℕ) : ℕ) : ℝ) ≤ (a : ℝ) * ((c : ℝ) * q0) := by
          gcongr
          exact_mod_cast hsub_le
        have h2 : (0 : ℝ) ≤ (b : ℝ) * c := by positivity
        linarith
      calc
        ((a : ℝ) * q0 + b)⁻¹ ≤ (((a : ℝ) * ((N + 1 - (d : ℕ) : ℕ) : ℝ)) / c)⁻¹ := by
          gcongr
        _ = (c : ℝ) / ((a : ℝ) * ((N + 1 - (d : ℕ) : ℕ) : ℝ)) := inv_div _ _
    exact (abs_sub _ _).trans (add_le_add (hbound1.trans hinv1) (hbound2.trans hinv2))
  · rw [Finset.not_nonempty_iff_eq_empty] at hQ
    rw [hQ, Finset.sum_empty, abs_zero]
    dsimp [bound]
    positivity

/-- **Section 2.2(A) direct equation (1) partial-sum convergence**: when both `a` and `c` are
odd, the difference between the unpermuted and `residueSwapPerm`-rearranged partial sums converges
to `0` (proved directly from `sum_Icc_nat_sub_sum_Icc_nat_perm_eq_sum_filter_lt` without using
the digamma function). -/
theorem tendsto_sum_Icc_sub_residueSwapPerm_of_odd (a b c d : ℕ+) (hb : b < a) (hd : d < c)
    (hndvd : ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b)) (ha : Odd (a : ℕ)) (hc : Odd (c : ℕ)) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.Icc 1 N, altHarmonicTerm n.toPNat' -
          ∑ n ∈ Finset.Icc 1 N,
            altHarmonicTerm (residueSwapPerm a b c d hb hd hndvd n.toPNat'))
      atTop (𝓝 0) := by
  let φ := residueSwapPerm a b c d hb hd hndvd
  have h1 := tendsto_sum_filter_modEq_lt_zero a b c d hb ha hc
  have h2 := tendsto_sum_filter_modEq_lt_zero c d a b hd hc ha
  have hcomb := h1.add h2
  rw [add_zero] at hcomb
  refine hcomb.congr fun N ↦ ?_
  rw [sum_Icc_nat_sub_sum_Icc_nat_perm_eq_sum_filter_lt
    (residueSwapPerm_involutive a b c d hb hd hndvd) altHarmonicTerm N]
  let S := (Finset.Icc 1 N).filter (fun n ↦ N < (φ n.toPNat' : ℕ))
  let S1 := (Finset.Icc 1 N).filter
    (fun n ↦ n ≡ (b : ℕ) [MOD (a : ℕ)] ∧ N < (c : ℕ) * ((n - b) / a) + d)
  let S2 := (Finset.Icc 1 N).filter
    (fun n ↦ n ≡ (d : ℕ) [MOD (c : ℕ)] ∧ N < (a : ℕ) * ((n - d) / c) + b)
  have hdisj_mod : ∀ n : ℕ+,
      ¬ ((n : ℕ) ≡ (b : ℕ) [MOD (a : ℕ)] ∧ (n : ℕ) ≡ (d : ℕ) [MOD (c : ℕ)]) := by
    intro n hn
    exact hndvd ((modEq_and_modEq_iff_gcd_dvd a b c d).mp ⟨n, hn⟩)
  have hS1_eq : S1 = S.filter (fun n ↦ n ≡ (b : ℕ) [MOD (a : ℕ)]) := by
    ext n
    simp only [S1, S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hmod, hlt⟩
      refine ⟨⟨⟨hn1, hnN⟩, ?_⟩, hmod⟩
      have hnp : (n.toPNat' : ℕ) = n := PNat.toPNat'_coe hn1
      have hphi : φ n.toPNat' =
          ⟨(c : ℕ) * ((n - b) / a) + d, Nat.add_pos_right _ d.pos⟩ := by
        rw [show φ n.toPNat' = residueSwapMap a b c d n.toPNat' from
          residueSwapPerm_apply a b c d hb hd hndvd n.toPNat',
          residueSwapMap_of_modEq_left (by simpa [hnp] using hmod), hnp]
      simpa [hphi] using hlt
    · rintro ⟨⟨⟨hn1, hnN⟩, hlt⟩, hmod⟩
      refine ⟨⟨hn1, hnN⟩, hmod, ?_⟩
      have hnp : (n.toPNat' : ℕ) = n := PNat.toPNat'_coe hn1
      have hphi : φ n.toPNat' =
          ⟨(c : ℕ) * ((n - b) / a) + d, Nat.add_pos_right _ d.pos⟩ := by
        rw [show φ n.toPNat' = residueSwapMap a b c d n.toPNat' from
          residueSwapPerm_apply a b c d hb hd hndvd n.toPNat',
          residueSwapMap_of_modEq_left (by simpa [hnp] using hmod), hnp]
      simpa [hphi] using hlt
  have hS2_eq : S2 = S.filter (fun n ↦ ¬ n ≡ (b : ℕ) [MOD (a : ℕ)]) := by
    ext n
    simp only [S2, S, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hmod, hlt⟩
      have hnp : (n.toPNat' : ℕ) = n := PNat.toPNat'_coe hn1
      have hnot1 : ¬ n ≡ (b : ℕ) [MOD (a : ℕ)] := fun hb' ↦
        hdisj_mod n.toPNat' ⟨by simpa [hnp] using hb', by simpa [hnp] using hmod⟩
      have hphi : φ n.toPNat' =
          ⟨(a : ℕ) * ((n - d) / c) + b, Nat.add_pos_right _ b.pos⟩ := by
        rw [show φ n.toPNat' = residueSwapMap a b c d n.toPNat' from
          residueSwapPerm_apply a b c d hb hd hndvd n.toPNat',
          residueSwapMap_of_modEq_right (by simpa [hnp] using hnot1)
            (by simpa [hnp] using hmod), hnp]
      exact ⟨⟨⟨hn1, hnN⟩, by simpa [hphi] using hlt⟩, hnot1⟩
    · rintro ⟨⟨⟨hn1, hnN⟩, hlt⟩, hnot1⟩
      have hnp : (n.toPNat' : ℕ) = n := PNat.toPNat'_coe hn1
      by_cases hmod2 : n ≡ (d : ℕ) [MOD (c : ℕ)]
      · have hphi : φ n.toPNat' =
            ⟨(a : ℕ) * ((n - d) / c) + b, Nat.add_pos_right _ b.pos⟩ := by
          rw [show φ n.toPNat' = residueSwapMap a b c d n.toPNat' from
            residueSwapPerm_apply a b c d hb hd hndvd n.toPNat',
            residueSwapMap_of_modEq_right (by simpa [hnp] using hnot1)
              (by simpa [hnp] using hmod2), hnp]
        exact ⟨⟨hn1, hnN⟩, hmod2, by simpa [hphi] using hlt⟩
      · have hphi : φ n.toPNat' = n.toPNat' := by
          rw [show φ n.toPNat' = residueSwapMap a b c d n.toPNat' from
            residueSwapPerm_apply a b c d hb hd hndvd n.toPNat',
            residueSwapMap_of_not_modEq (by simpa [hnp] using hnot1)
              (by simpa [hnp] using hmod2)]
        rw [hphi, hnp] at hlt
        omega
  have hsum1 :
      ∑ n ∈ S1, (altHarmonicTerm n.toPNat' -
          altHarmonicTerm ⟨(c : ℕ) * ((n - b) / a) + d, Nat.add_pos_right _ d.pos⟩) =
        ∑ n ∈ S.filter (fun n ↦ n ≡ (b : ℕ) [MOD (a : ℕ)]),
          (altHarmonicTerm n.toPNat' - altHarmonicTerm (φ n.toPNat')) := by
    rw [hS1_eq]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
    have hnp : (n.toPNat' : ℕ) = n := PNat.toPNat'_coe hn.1.1.1
    have hphi : φ n.toPNat' =
        ⟨(c : ℕ) * ((n - b) / a) + d, Nat.add_pos_right _ d.pos⟩ := by
      rw [show φ n.toPNat' = residueSwapMap a b c d n.toPNat' from
        residueSwapPerm_apply a b c d hb hd hndvd n.toPNat',
        residueSwapMap_of_modEq_left (by simpa [hnp] using hn.2), hnp]
    rw [hphi]
  have hsum2 :
      ∑ n ∈ S2, (altHarmonicTerm n.toPNat' -
          altHarmonicTerm ⟨(a : ℕ) * ((n - d) / c) + b, Nat.add_pos_right _ b.pos⟩) =
        ∑ n ∈ S.filter (fun n ↦ ¬ n ≡ (b : ℕ) [MOD (a : ℕ)]),
          (altHarmonicTerm n.toPNat' - altHarmonicTerm (φ n.toPNat')) := by
    rw [hS2_eq]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn2 := (Finset.mem_filter.mp (hS2_eq ▸ hn)).2
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
    have hnp : (n.toPNat' : ℕ) = n := PNat.toPNat'_coe hn.1.1.1
    have hphi : φ n.toPNat' =
        ⟨(a : ℕ) * ((n - d) / c) + b, Nat.add_pos_right _ b.pos⟩ := by
      rw [show φ n.toPNat' = residueSwapMap a b c d n.toPNat' from
        residueSwapPerm_apply a b c d hb hd hndvd n.toPNat',
        residueSwapMap_of_modEq_right (by simpa [hnp] using hn.2)
          (by simpa [hnp] using hn2.1), hnp]
    rw [hphi]
  rw [hsum1, hsum2, Finset.sum_filter_add_sum_filter_not]

/-- **Section 2.2(A)**: when both `a` and `c` are odd, the rearranged alternating harmonic series
induced by `residueSwapPerm a b c d hb hd hndvd` converges to `Real.log 2`. -/
theorem tendsto_altHarmonic_residueSwapPerm_of_odd (a b c d : ℕ+) (hb : b < a) (hd : d < c)
    (hndvd : ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b)) (ha : Odd (a : ℕ)) (hc : Odd (c : ℕ)) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ Finset.Icc 1 N, altHarmonicTerm (residueSwapPerm a b c d hb hd hndvd n.toPNat'))
      atTop (𝓝 (Real.log 2)) := by
  have h := tendsto_sum_Icc_altHarmonic.sub
    (tendsto_sum_Icc_sub_residueSwapPerm_of_odd a b c d hb hd hndvd ha hc)
  rw [sub_zero] at h
  refine h.congr fun N ↦ ?_
  ring

/-! ### 5. Series-Limit Density and Non-Vanishing Corollaries (Section 2.2(B) & (C)) -/

/-- **Section 2.2(B)**: the set of converged sums of rearranged alternating harmonic series induced
by admissible two-class involution permutations `residueSwapPerm` is dense in `ℝ`. -/
theorem dense_rearrangedAltHarmonic_limits :
    Dense {L : ℝ | ∃ (a b c d : ℕ+) (hb : b < a) (hd : d < c)
      (hndvd : ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b)),
      Tendsto (fun N : ℕ ↦
          ∑ n ∈ Finset.Icc 1 N, altHarmonicTerm (residueSwapPerm a b c d hb hd hndvd n.toPNat'))
        atTop (𝓝 L)} := by
  refine dense_involutionRearrangementValue.mono ?_
  rintro L ⟨a, b, c, d, hadm, rfl⟩
  have hadm' := (isAdmissibleQuadruple_iff a b c d).mp hadm
  exact ⟨a, b, c, d, hadm'.1, hadm'.2.1, hadm'.2.2,
    tendsto_altHarmonic_residueSwapPerm a b c d hadm'.1 hadm'.2.1 hadm'.2.2⟩

/-- **Section 2.2(C)**: no admissible two-class involution rearrangement `residueSwapPerm` of the
alternating harmonic series converges to `0`. -/
theorem rearrangedAltHarmonic_limit_ne_zero :
    ∀ (a b c d : ℕ+) (hb : b < a) (hd : d < c)
      (hndvd : ¬ ((Nat.gcd a c : ℤ) ∣ (d : ℤ) - b)),
      ¬ Tendsto (fun N : ℕ ↦
          ∑ n ∈ Finset.Icc 1 N, altHarmonicTerm (residueSwapPerm a b c d hb hd hndvd n.toPNat'))
        atTop (𝓝 0) := by
  intro a b c d hb hd hndvd hzero
  exact involutionRearrangementValue_ne_zero a b c d
    (tendsto_nhds_unique (tendsto_altHarmonic_residueSwapPerm a b c d hb hd hndvd) hzero)

end Papers.arxiv_2107_01364

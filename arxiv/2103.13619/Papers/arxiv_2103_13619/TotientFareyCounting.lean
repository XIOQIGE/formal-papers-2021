module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, "Asymptotic formula for balanced
words", arXiv:2103.13619, https://arxiv.org/abs/2103.13619 (Journal of Number Theory, 2022,
https://doi.org/10.1016/j.jnt.2021.07.014). Original paper copyright (c) 2021-2022 Shigeki Akiyama,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author or licensor is implied. See README.md. -/

public import PaperLib.NumberTheory.Farey.Sequence
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.Farey.Discrepancy
import PaperLib.NumberTheory.Farey.TotientAsymptotics
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Totient Summatory Formula, Farey Prefix Counting, and Möbius Fractional-Part Sums

This module formalizes the arithmetic counting identities, Farey prefix bridges, and Möbius
fractional-part expansions used in the asymptotic study of balanced words:

- **Totient summatory function and Farey indexing**: `Papers.arxiv_2103_13619.totientSummatory`
  ($\Phi(m) = \sum_{k=1}^m \varphi(k)$), Mertens's formula
  `Papers.arxiv_2103_13619.exists_abs_totientSummatory_sub_le` and
  `Papers.arxiv_2103_13619.totientSummatory_sub_isBigO`, the cumulative triangular identity
  `Papers.arxiv_2103_13619.one_add_sum_totientSummatory`, and the bridge to
  `Rat.fareyHalfOpenFinset`
  (`Papers.arxiv_2103_13619.card_fareyHalfOpenFinset_eq_totientSummatory` and
  `Papers.arxiv_2103_13619.card_fareyHalfOpenFinset_filter_le`).
- **Coprime lattice counting and Möbius inversion**: `Papers.arxiv_2103_13619.coprimeFracSum`,
  positive-index splitting identities (`Papers.arxiv_2103_13619.coprimeFracSum_eq_one_add_Ico`,
  `Papers.arxiv_2103_13619.one_add_sum_coprimeFracSum_eq`,
  `Papers.arxiv_2103_13619.one_add_sum_coprimeFracSum_eq_of_lt_one`,
  `Papers.arxiv_2103_13619.one_add_sum_coprimeFracSum_one`), and the fractional-part Möbius
  sums `Papers.arxiv_2103_13619.moebiusFractSingle` and
  `Papers.arxiv_2103_13619.moebiusFractCumul` satisfying the exact single-level and cumulative
  identities (`Papers.arxiv_2103_13619.coprimeFracSum_one_eq_of_lt_one`,
  `Papers.arxiv_2103_13619.one_add_sum_coprimeFracSum_one_eq_of_lt_one`).
- **Mertens summatory function and dilation swap**: `Papers.arxiv_2103_13619.moebiusSum`
  ($M(x) = \sum_{1 \le k \le \lfloor x \rfloor} \mu(k)$) and the double-sum reordering identity
  `Papers.arxiv_2103_13619.moebiusFractSingle_eq_sum_moebiusSum` expressing
  `moebiusFractSingle m t` as a weighted sum of `moebiusSum (m / b)`.

## Main declarations

- `Papers.arxiv_2103_13619.totientSummatory`,
  `Papers.arxiv_2103_13619.exists_abs_totientSummatory_sub_le`,
  `Papers.arxiv_2103_13619.totientSummatory_sub_isBigO`,
  `Papers.arxiv_2103_13619.one_add_sum_totientSummatory`
- `Papers.arxiv_2103_13619.card_fareyHalfOpenFinset_eq_totientSummatory`,
  `Papers.arxiv_2103_13619.card_fareyHalfOpenFinset_filter_le`
- `Papers.arxiv_2103_13619.coprimeFracSum`,
  `Papers.arxiv_2103_13619.coprimeFracSum_eq_one_add_Ico`,
  `Papers.arxiv_2103_13619.one_add_sum_coprimeFracSum_eq`,
  `Papers.arxiv_2103_13619.one_add_sum_coprimeFracSum_eq_of_lt_one`,
  `Papers.arxiv_2103_13619.one_add_sum_coprimeFracSum_one`
- `Papers.arxiv_2103_13619.moebiusFractSingle`,
  `Papers.arxiv_2103_13619.moebiusFractCumul`,
  `Papers.arxiv_2103_13619.coprimeFracSum_one_eq_of_lt_one`,
  `Papers.arxiv_2103_13619.one_add_sum_coprimeFracSum_one_eq_of_lt_one`
- `Papers.arxiv_2103_13619.moebiusSum`,
  `Papers.arxiv_2103_13619.moebiusFractSingle_eq_sum_moebiusSum`

## Source correspondence

- `BalancedWords4.tex`, Section 1 (lines 156–161) and Section 3
  (lines 366–383, 422–475):
  - Farey series and $\Phi(m)$ (Section 1, lines 156–161):
    `Papers.arxiv_2103_13619.totientSummatory`,
    `Papers.arxiv_2103_13619.card_fareyHalfOpenFinset_eq_totientSummatory`,
    `Papers.arxiv_2103_13619.card_fareyHalfOpenFinset_filter_le`.
  - Cumulative identity Eq. (6) (`BalancedWords4.tex:366-375`) and Mertens's formula
    (`BalancedWords4.tex:382`): `Papers.arxiv_2103_13619.one_add_sum_totientSummatory`,
    `Papers.arxiv_2103_13619.exists_abs_totientSummatory_sub_le`,
    `Papers.arxiv_2103_13619.totientSummatory_sub_isBigO`.
  - Coprime fraction sum $A(m, t, u)$, positive-index splitting (`BalancedWords4.tex:422-441`),
    and Möbius identities Eq. (9) and Eq. (10) (`BalancedWords4.tex:443-462`):
    `Papers.arxiv_2103_13619.coprimeFracSum`,
    `Papers.arxiv_2103_13619.coprimeFracSum_eq_one_add_Ico`,
    `Papers.arxiv_2103_13619.one_add_sum_coprimeFracSum_eq`,
    `Papers.arxiv_2103_13619.one_add_sum_coprimeFracSum_eq_of_lt_one`,
    `Papers.arxiv_2103_13619.one_add_sum_coprimeFracSum_one`,
    `Papers.arxiv_2103_13619.moebiusFractSingle`,
    `Papers.arxiv_2103_13619.moebiusFractCumul`,
    `Papers.arxiv_2103_13619.coprimeFracSum_one_eq_of_lt_one`,
    `Papers.arxiv_2103_13619.one_add_sum_coprimeFracSum_one_eq_of_lt_one`.
  - Mertens summatory function $M(x)$ and dilation swap (lines 465–475):
    `Papers.arxiv_2103_13619.moebiusSum`,
    `Papers.arxiv_2103_13619.moebiusFractSingle_eq_sum_moebiusSum`.

## Formalization Notes

None.
-/

public section

open scoped ArithmeticFunction.Moebius

namespace Papers.arxiv_2103_13619

/-! ### Section 1: Totient Summatory Function, Mertens's Formula, and Farey Indexing -/

/-- The summatory Euler totient function $\Phi(m) = \sum_{k=1}^m \varphi(k)$. -/
@[expose, nolint defsWithUnderscore]
def totientSummatory (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 m, Nat.totient k

/-- Definitional unfolding of `Papers.arxiv_2103_13619.totientSummatory`. -/
lemma totientSummatory_def (m : ℕ) :
    totientSummatory m = ∑ k ∈ Finset.Icc 1 m, Nat.totient k := rfl

/-- At `m = 0`, `Papers.arxiv_2103_13619.totientSummatory 0 = 0`. -/
@[simp, grind =]
theorem totientSummatory_zero : totientSummatory 0 = 0 := by
  simp [totientSummatory_def]

/-- At `m = 1`, `Papers.arxiv_2103_13619.totientSummatory 1 = 1`. -/
@[simp, grind =]
theorem totientSummatory_one : totientSummatory 1 = 1 := by
  simp [totientSummatory_def]

/-- Quantitative Mertens totient summatory formula: there exists `C > 0` such that for all `n ≥ 2`,
`|Φ(n) - 3 n^2 / π^2| ≤ C * n * log n`. -/
theorem exists_abs_totientSummatory_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |(totientSummatory n : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2| ≤
        C * (n : ℝ) * Real.log (n : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨2 + 4 / Real.log 2, by positivity, fun n hn ↦ ?_⟩
  have h1 : 1 ≤ n := by omega
  have hbound := Nat.abs_sum_totient_Ioc_sub_le h1 le_rfl zero_le_one le_rfl
  simp only [zero_mul, Nat.floor_zero, one_mul, Nat.floor_natCast,
    ← Finset.Icc_add_one_left_eq_Ioc, zero_add, one_pow, zero_pow (by decide : 2 ≠ 0),
    sub_zero, mul_one] at hbound
  have hcast : (totientSummatory n : ℝ) = ∑ q ∈ Finset.Icc 1 n, (q.totient : ℝ) := by
    rw [totientSummatory_def, Nat.cast_sum]
  have hrew : 3 * (n : ℝ) ^ 2 / Real.pi ^ 2 = 3 / Real.pi ^ 2 * (n : ℝ) ^ 2 := by ring
  rw [hcast, hrew]
  have hlogn : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log two_pos (by exact_mod_cast hn)
  have h4 : (4 : ℝ) ≤ (4 / Real.log 2) * Real.log (n : ℝ) := by
    calc (4 : ℝ) = (4 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
      _ ≤ (4 / Real.log 2) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlogn (by positivity)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc |∑ q ∈ Finset.Icc 1 n, (q.totient : ℝ) - 3 / Real.pi ^ 2 * (n : ℝ) ^ 2|
      ≤ (n : ℝ) * (2 * (Real.log (n : ℝ) + 1) + 2) := hbound
    _ = (n : ℝ) * (2 * Real.log (n : ℝ) + 4) := by ring
    _ ≤ (n : ℝ) * (2 * Real.log (n : ℝ) + (4 / Real.log 2) * Real.log (n : ℝ)) := by gcongr
    _ = (2 + 4 / Real.log 2) * (n : ℝ) * Real.log (n : ℝ) := by ring

/-- Asymptotic Mertens formula: `Φ(n) - 3 n^2 / π^2 = O(n log n)` as `n → ∞`. -/
theorem totientSummatory_sub_isBigO :
    (fun n : ℕ ↦ (totientSummatory n : ℝ) - 3 * (n : ℝ) ^ 2 / Real.pi ^ 2)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_totientSummatory_sub_le
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hnn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn, ← mul_assoc]
  exact hbd n hn

/-- Cumulative triangular identity for the totient summatory function:
`1 + ∑ m ∈ Icc 1 n, Φ(m) = 1 + ∑ j ∈ Icc 1 n, (n + 1 - j) * φ(j)`. -/
theorem one_add_sum_totientSummatory (n : ℕ) :
    1 + ∑ m ∈ Finset.Icc 1 n, totientSummatory m =
      1 + ∑ j ∈ Finset.Icc 1 n, (n + 1 - j) * Nat.totient j := by
  congr 1
  simp_rw [totientSummatory_def]
  have hswap :
      ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, Nat.totient j =
        ∑ j ∈ Finset.Icc 1 n, ∑ _m ∈ Finset.Icc j n, Nat.totient j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨m, j⟩ hp ↦ ?_)
      (fun ⟨m₁, j₁⟩ _ ⟨m₂, j₂⟩ _ h ↦ ?_) (fun ⟨j, m⟩ hq ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.2.1, hp.2.2.trans hp.1.2⟩, ⟨hp.2.2, hp.1.2⟩⟩
    · injection h with h2 h1
      exact Sigma.ext h1 (heq_of_eq h2)
    · simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      exact ⟨⟨m, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hq.1.1.trans hq.2.1, hq.2.2⟩,
        Finset.mem_Icc.mpr ⟨hq.1.1, hq.2.1⟩⟩, rfl⟩
  rw [hswap]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]

/-- The cardinality of the half-open Farey sequence `Rat.fareyHalfOpenFinset m` equals
`Papers.arxiv_2103_13619.totientSummatory m`. -/
theorem card_fareyHalfOpenFinset_eq_totientSummatory (m : ℕ) :
    (Rat.fareyHalfOpenFinset m).card = totientSummatory m :=
  Rat.card_fareyHalfOpenFinset m

/-- Exact prefix count identity for the half-open Farey sequence of order `m`:
the number of Farey fractions `r ∈ Rat.fareyHalfOpenFinset m` with `(r : ℝ) ≤ t` equals
`∑ j ∈ Icc 1 m, ((range j).filter (fun i ↦ Coprime i j ∧ i / j ≤ t)).card`. -/
theorem card_fareyHalfOpenFinset_filter_le (m : ℕ) (t : ℝ) :
    ((Rat.fareyHalfOpenFinset m).filter (fun r : ℚ ↦ (r : ℝ) ≤ t)).card =
      ∑ j ∈ Finset.Icc 1 m,
        ((Finset.range j).filter (fun i ↦ Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t)).card := by
  have hbij :
      (Rat.fareyHalfOpenFinset m).filter (fun r : ℚ ↦ (r : ℝ) ≤ t) =
        (Finset.Icc 1 m).biUnion fun j ↦
          ((Finset.range j).filter (fun i ↦ Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t)).image
            fun i : ℕ ↦ (i : ℚ) / (j : ℚ) := by
    ext r
    simp only [Finset.mem_filter, Rat.mem_fareyHalfOpenFinset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hr0, hr1⟩, hden⟩, hrt⟩
      have hZ : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr0)
      have hcastQ : ((r.num.natAbs : ℕ) : ℚ) = (r.num : ℚ) := by rw [← Int.cast_natCast, hZ]
      have hreq : ((r.num.natAbs : ℕ) : ℚ) / (r.den : ℚ) = r := by rw [hcastQ, Rat.num_div_den]
      have hltQ : (r.num : ℚ) / (r.den : ℚ) < 1 := by rwa [Rat.num_div_den]
      have hlt : r.num < (r.den : ℤ) := by
        exact_mod_cast (div_lt_one (by exact_mod_cast r.pos)).mp hltQ
      refine ⟨r.den, ⟨r.pos, hden⟩, r.num.natAbs, ⟨by omega, r.reduced, ?_⟩, hreq⟩
      have hcastR : ((r.num.natAbs : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
        calc ((r.num.natAbs : ℝ) / (r.den : ℝ))
            = (((r.num.natAbs : ℚ) / (r.den : ℚ) : ℚ) : ℝ) := by push_cast; rfl
          _ = (r : ℝ) := by rw [hreq]
      linarith
    · rintro ⟨j, ⟨hj1, hjm⟩, i, ⟨hij, hcop, hle⟩, rfl⟩
      have hjQ : (0 : ℚ) < (j : ℚ) := by exact_mod_cast hj1
      have hden_eq : ((i : ℚ) / (j : ℚ)).den = j := by
        have hdenZ : (((i : ℤ) / (j : ℤ) : ℚ).den : ℤ) = (j : ℤ) :=
          Rat.den_div_eq_of_coprime (by exact_mod_cast hj1) (by simpa using hcop)
        exact Int.ofNat_inj.mp (by simpa using hdenZ)
      refine ⟨⟨⟨by positivity, (div_lt_one hjQ).mpr (by exact_mod_cast hij)⟩,
        by rw [hden_eq]; exact hjm⟩, ?_⟩
      simpa using hle
  rw [hbij, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Finset.mem_Icc.mp hj).1
    refine Finset.card_image_of_injOn fun i₁ _ i₂ _ heq ↦ ?_
    have hmul : (i₁ : ℚ) = (i₂ : ℚ) := by
      simpa [div_mul_cancel₀ _ hj0] using congrArg (· * (j : ℚ)) heq
    exact_mod_cast hmul
  · intro j₁ hj₁ j₂ hj₂ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro r hr₁ hr₂
    rcases Finset.mem_image.mp hr₁ with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨i₂, hi₂, heq⟩
    have hd₁ : ((i₁ : ℚ) / (j₁ : ℚ)).den = j₁ := by
      have h : (((i₁ : ℤ) / (j₁ : ℤ) : ℚ).den : ℤ) = (j₁ : ℤ) :=
        Rat.den_div_eq_of_coprime (by exact_mod_cast (Finset.mem_Icc.mp hj₁).1)
          (by simpa using (Finset.mem_filter.mp hi₁).2.1)
      exact Int.ofNat_inj.mp (by simpa using h)
    have hd₂ : ((i₂ : ℚ) / (j₂ : ℚ)).den = j₂ := by
      have h : (((i₂ : ℤ) / (j₂ : ℤ) : ℚ).den : ℤ) = (j₂ : ℤ) :=
        Rat.den_div_eq_of_coprime (by exact_mod_cast (Finset.mem_Icc.mp hj₂).1)
          (by simpa using (Finset.mem_filter.mp hi₂).2.1)
      exact Int.ofNat_inj.mp (by simpa using h)
    have hdeq : ((i₂ : ℚ) / (j₂ : ℚ)).den = ((i₁ : ℚ) / (j₁ : ℚ)).den := congrArg Rat.den heq
    exact hne (by omega)

/-! ### Section 2: Coprime Lattice Counting and Möbius Inversion Identities -/

/-- The coprime fraction counting sum $A(m, t, u)$ over $0 \le i < j \le m$ with $\gcd(i, j) = 1$,
$i / j \le t$, and $\{m i / j\} < u$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def coprimeFracSum (m : ℕ) (t u : ℝ) : ℕ :=
  ∑ j ∈ Finset.Icc 1 m,
    ((Finset.range j).filter fun i ↦
      Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t ∧ Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card

/-- Definitional unfolding of `Papers.arxiv_2103_13619.coprimeFracSum`. -/
lemma coprimeFracSum_def (m : ℕ) (t u : ℝ) :
    coprimeFracSum m t u =
      ∑ j ∈ Finset.Icc 1 m,
        ((Finset.range j).filter fun i ↦
          Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t ∧
            Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card := rfl

/-- At `m = 0`, `Papers.arxiv_2103_13619.coprimeFracSum 0 t u = 0`. -/
@[simp, grind =]
theorem coprimeFracSum_zero (t u : ℝ) : coprimeFracSum 0 t u = 0 := by
  simp [coprimeFracSum_def]

/-- When `u = 1`, the condition `Int.fract (m * i / j) < 1` holds automatically, so
`coprimeFracSum m t 1` equals the Farey prefix count `#((fareyHalfOpenFinset m).filter (· ≤ t))`.
-/
theorem coprimeFracSum_one_eq_card_fareyHalfOpenFinset_filter (m : ℕ) (t : ℝ) :
    coprimeFracSum m t 1 =
      ((Rat.fareyHalfOpenFinset m).filter (fun r : ℚ ↦ (r : ℝ) ≤ t)).card := by
  rw [coprimeFracSum_def, card_fareyHalfOpenFinset_filter_le]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg Finset.card ?_
  ext i
  simp [Int.fract_lt_one]

/-- At `t = 1` and `u = 1`, `coprimeFracSum m 1 1 = totientSummatory m`. -/
@[simp, grind =]
theorem coprimeFracSum_one_one (m : ℕ) : coprimeFracSum m 1 1 = totientSummatory m := by
  rw [coprimeFracSum_one_eq_card_fareyHalfOpenFinset_filter,
    ← card_fareyHalfOpenFinset_eq_totientSummatory]
  congr 1
  rw [Finset.filter_eq_self]
  intro r hr
  have hr1 : r < 1 := (Rat.mem_fareyHalfOpenFinset.mp hr).1.2
  exact_mod_cast hr1.le

/-- Splitting off the unique `i = 0, j = 1` term from `coprimeFracSum m t u` for `1 ≤ m`, `0 ≤ t`,
`0 < u`. -/
theorem coprimeFracSum_eq_one_add_Ico {m : ℕ} (hm : 1 ≤ m) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) :
    coprimeFracSum m t u =
      1 + ∑ j ∈ Finset.Icc 1 m,
        ((Finset.Ico 1 j).filter fun i ↦
          Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t ∧
            Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card := by
  rw [coprimeFracSum_def]
  have hsplit : ∀ j ∈ Finset.Icc 1 m,
      ((Finset.range j).filter fun i ↦
        Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t ∧
          Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card =
      (if j = 1 then 1 else 0) +
        ((Finset.Ico 1 j).filter fun i ↦
          Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t ∧
            Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hrange : Finset.range j = insert 0 (Finset.Ico 1 j) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0not : 0 ∉ Finset.Ico 1 j := by simp
    rw [hrange, Finset.filter_insert]
    have hcond : (Nat.Coprime 0 j ∧ ((0 : ℕ) : ℝ) / (j : ℝ) ≤ t ∧
        Int.fract ((m : ℝ) * ((0 : ℕ) : ℝ) / (j : ℝ)) < u) ↔ j = 1 := by
      simp [ht, hu]
    by_cases hj : j = 1
    · subst hj
      simp [ht, hu]
    · have hneg : ¬ (Nat.Coprime 0 j ∧ ((0 : ℕ) : ℝ) / (j : ℝ) ≤ t ∧
          Int.fract ((m : ℝ) * ((0 : ℕ) : ℝ) / (j : ℝ)) < u) := mt hcond.mp hj
      simp only [hneg, ↓reduceIte]
      simp only [hj, ↓reduceIte, zero_add]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq']
  simp [hm]

/-- Cumulative positive-index splitting: for `0 ≤ t` and `0 < u`,
`1 + ∑ m ∈ Icc 1 n, A(m, t, u) = 1 + n + ∑ m ∈ Icc 1 n, ∑ j ∈ Icc 1 m, #{1 ≤ i < j : ...}`. -/
theorem one_add_sum_coprimeFracSum_eq (n : ℕ) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) :
    1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u =
      1 + n + ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m,
        ((Finset.Ico 1 j).filter fun i ↦
          Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t ∧
            Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card := by
  have hsum :
      ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u =
        ∑ m ∈ Finset.Icc 1 n, (1 + ∑ j ∈ Finset.Icc 1 m,
          ((Finset.Ico 1 j).filter fun i ↦
            Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t ∧
              Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card) :=
    Finset.sum_congr rfl fun m hm ↦
      coprimeFracSum_eq_one_add_Ico (Finset.mem_Icc.mp hm).1 ht hu
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

/-- When `0 ≤ t < 1` and `0 < u`, `i / j ≤ t` for positive `i, j ≤ m` automatically implies `i < j`,
so the range `Ico 1 j` widens to `Icc 1 m`. -/
theorem one_add_sum_coprimeFracSum_eq_of_lt_one (n : ℕ) {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hu : 0 < u) :
    1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m t u =
      1 + n + ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m,
        ((Finset.Icc 1 m).filter fun i ↦
          Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ t ∧
            Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card := by
  rw [one_add_sum_coprimeFracSum_eq n ht0 hu]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j hj ↦ congrArg Finset.card ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  refine ⟨fun ⟨⟨hi1, hij⟩, h⟩ ↦ ⟨⟨hi1, hij.le.trans hjm⟩, h⟩,
    fun ⟨⟨hi1, _⟩, hcop, hdiv, hfr⟩ ↦ ⟨⟨hi1, ?_⟩, hcop, hdiv, hfr⟩⟩
  have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hltR : (i : ℝ) < (j : ℝ) := (div_lt_one hjpos).mp (hdiv.trans_lt ht1)
  exact_mod_cast hltR

/-- At `t = 1` and `0 < u`, the unique `i = j` coprime pair `(1, 1)` absorbs the `+ n` term:
`1 + ∑ m ∈ Icc 1 n, A(m, 1, u) = 1 + ∑ m ∈ Icc 1 n, ∑ j ∈ Icc 1 m, #{1 ≤ i ≤ m : i ≤ j, ...}`. -/
theorem one_add_sum_coprimeFracSum_one (n : ℕ) {u : ℝ} (hu : 0 < u) :
    1 + ∑ m ∈ Finset.Icc 1 n, coprimeFracSum m 1 u =
      1 + ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m,
        ((Finset.Icc 1 m).filter fun i ↦
          Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ 1 ∧
            Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card := by
  rw [one_add_sum_coprimeFracSum_eq n zero_le_one hu]
  have hstep : ∀ m ∈ Finset.Icc 1 n,
      1 + ∑ j ∈ Finset.Icc 1 m,
        ((Finset.Ico 1 j).filter fun i ↦
          Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ 1 ∧
            Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card =
      ∑ j ∈ Finset.Icc 1 m,
        ((Finset.Icc 1 m).filter fun i ↦
          Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ 1 ∧
            Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hsplit : ∀ j ∈ Finset.Icc 1 m,
        ((Finset.Icc 1 m).filter fun i ↦
          Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ 1 ∧
            Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card =
        (if j = 1 then 1 else 0) +
          ((Finset.Ico 1 j).filter fun i ↦
            Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ 1 ∧
              Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
      have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
      have hfilt :
          (Finset.Icc 1 m).filter (fun i ↦
            Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ 1 ∧
              Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u) =
          (Finset.Icc 1 j).filter (fun i ↦
            Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ 1 ∧
              Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨⟨hi1, _⟩, hcop, hdiv, hfr⟩ ↦ ⟨⟨hi1, ?_⟩, hcop, hdiv, hfr⟩,
          fun ⟨⟨hi1, hij⟩, h⟩ ↦ ⟨⟨hi1, hij.trans hjm⟩, h⟩⟩
        have : (i : ℝ) ≤ (j : ℝ) := (div_le_one hjpos).mp hdiv
        exact_mod_cast this
      rw [hfilt]
      have hIcc : Finset.Icc 1 j = insert j (Finset.Ico 1 j) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      have hjnot : j ∉ Finset.Ico 1 j := by simp
      rw [hIcc, Finset.filter_insert]
      have hcond : (Nat.Coprime j j ∧ (j : ℝ) / (j : ℝ) ≤ 1 ∧
          Int.fract ((m : ℝ) * (j : ℝ) / (j : ℝ)) < u) ↔ j = 1 := by
        rw [div_self hjpos.ne', mul_div_cancel_right₀ _ hjpos.ne', Int.fract_natCast]
        simp [hu]
      by_cases hj : j = 1
      · subst hj
        simp [hu]
      · have hneg : ¬ (Nat.Coprime j j ∧ (j : ℝ) / (j : ℝ) ≤ 1 ∧
            Int.fract ((m : ℝ) * (j : ℝ) / (j : ℝ)) < u) := mt hcond.mp hj
        simp only [hneg, ↓reduceIte]
        simp only [hj, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp [hm1]
  have htot :
      n + ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m,
          ((Finset.Ico 1 j).filter fun i ↦
            Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ 1 ∧
              Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card =
        ∑ m ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m,
          ((Finset.Icc 1 m).filter fun i ↦
            Nat.Coprime i j ∧ (i : ℝ) / (j : ℝ) ≤ 1 ∧
              Int.fract ((m : ℝ) * (i : ℝ) / (j : ℝ)) < u).card := by
    calc n + ∑ m ∈ Finset.Icc 1 n, _
        = ∑ _m ∈ Finset.Icc 1 n, 1 + ∑ m ∈ Finset.Icc 1 n, _ := by simp [Nat.card_Icc]
      _ = ∑ m ∈ Finset.Icc 1 n, (1 + _) := (Finset.sum_add_distrib).symm
      _ = _ := Finset.sum_congr rfl hstep
  omega

/-- Single-level Möbius fractional-part sum $\sum_{k=1}^m \mu(k) \sum_{b=1}^{\lfloor m/k \rfloor}
\{b t\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def moebiusFractSingle (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (μ k : ℝ) * ∑ b ∈ Finset.Icc 1 (m / k), Int.fract ((b : ℝ) * t)

/-- Definitional unfolding of `Papers.arxiv_2103_13619.moebiusFractSingle`. -/
lemma moebiusFractSingle_def (m : ℕ) (t : ℝ) :
    moebiusFractSingle m t =
      ∑ k ∈ Finset.Icc 1 m, (μ k : ℝ) * ∑ b ∈ Finset.Icc 1 (m / k), Int.fract ((b : ℝ) * t) := rfl

/-- At `m = 0`, `Papers.arxiv_2103_13619.moebiusFractSingle 0 t = 0`. -/
@[simp, grind =]
theorem moebiusFractSingle_zero (t : ℝ) : moebiusFractSingle 0 t = 0 := by
  simp [moebiusFractSingle_def]

/-- At `t = 0`, `Papers.arxiv_2103_13619.moebiusFractSingle m 0 = 0`. -/
@[simp, grind =]
theorem moebiusFractSingle_zero_right (m : ℕ) : moebiusFractSingle m 0 = 0 := by
  simp [moebiusFractSingle_def]

/-- At `t = 1`, `Papers.arxiv_2103_13619.moebiusFractSingle m 1 = 0`. -/
@[simp, grind =]
theorem moebiusFractSingle_one_right (m : ℕ) : moebiusFractSingle m 1 = 0 := by
  simp [moebiusFractSingle_def, Int.fract_natCast]

/-- Cumulative Möbius fractional-part sum $\sum_{m=1}^n \sum_{k b \le m} \mu(k) \{b t\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def moebiusFractCumul (n : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n, moebiusFractSingle m t

/-- Definitional unfolding of `Papers.arxiv_2103_13619.moebiusFractCumul`. -/
lemma moebiusFractCumul_def (n : ℕ) (t : ℝ) :
    moebiusFractCumul n t = ∑ m ∈ Finset.Icc 1 n, moebiusFractSingle m t := rfl

/-- At `n = 0`, `Papers.arxiv_2103_13619.moebiusFractCumul 0 t = 0`. -/
@[simp, grind =]
theorem moebiusFractCumul_zero (t : ℝ) : moebiusFractCumul 0 t = 0 := by
  simp [moebiusFractCumul_def]

/-- At `t = 0`, `Papers.arxiv_2103_13619.moebiusFractCumul n 0 = 0`. -/
@[simp, grind =]
theorem moebiusFractCumul_zero_right (n : ℕ) : moebiusFractCumul n 0 = 0 := by
  simp [moebiusFractCumul_def]

/-- At `t = 1`, `Papers.arxiv_2103_13619.moebiusFractCumul n 1 = 0`. -/
@[simp, grind =]
theorem moebiusFractCumul_one_right (n : ℕ) : moebiusFractCumul n 1 = 0 := by
  simp [moebiusFractCumul_def]

/-- Alternative product-level expansion of `Papers.arxiv_2103_13619.moebiusFractCumul`:
`moebiusFractCumul n t = ∑ m ∈ Icc 1 n, ∑ k ∈ Icc 1 m, ∑ b ∈ Icc 1 (m / k), μ(k) * {b t}`. -/
theorem moebiusFractCumul_eq_triple_sum (n : ℕ) (t : ℝ) :
    moebiusFractCumul n t =
      ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 (m / k),
        (μ k : ℝ) * Int.fract ((b : ℝ) * t) := by
  rw [moebiusFractCumul_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [moebiusFractSingle_def]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum ..

/-- Exact single-level Möbius fractional-part identity for `1 ≤ m` and `0 ≤ t < 1`:
`A(m, t, 1) = 1 + t * Φ(m) - ∑_{k=1}^m μ(k) ∑_{b=1}^{⌊m/k⌋} {b t}`. -/
theorem coprimeFracSum_one_eq_of_lt_one {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (coprimeFracSum m t 1 : ℝ) =
      1 + t * (totientSummatory m : ℝ) - moebiusFractSingle m t := by
  have hfarey_eq : coprimeFracSum m t 1 = 1 + Rat.fareyCount m t := by
    rw [coprimeFracSum_one_eq_card_fareyHalfOpenFinset_filter, Rat.fareyCount_def]
    have hset :
        (Rat.fareyHalfOpenFinset m).filter (fun r : ℚ ↦ (r : ℝ) ≤ t) =
          insert (0 : ℚ) ((Rat.fareyFinset m).filter fun r : ℚ ↦ 0 < r ∧ (r : ℝ) ≤ t) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_insert, Rat.mem_fareyHalfOpenFinset,
        Rat.mem_fareyFinset]
      constructor
      · rintro ⟨⟨⟨hr0, hr1⟩, hden⟩, hrt⟩
        rcases eq_or_lt_of_le hr0 with rfl | hrpos
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨⟨hr0, hr1.le⟩, hden⟩, hrpos, hrt⟩
      · rintro (rfl | ⟨⟨⟨hr0, _⟩, hden⟩, _, hrt⟩)
        · exact ⟨⟨⟨le_rfl, zero_lt_one⟩, by simpa using hm⟩, by simpa using ht0⟩
        · have hrlt : r < 1 := by
            have : (r : ℝ) < (1 : ℝ) := hrt.trans_lt ht1
            exact_mod_cast this
          exact ⟨⟨⟨hr0, hrlt⟩, hden⟩, hrt⟩
    rw [hset, Finset.card_insert_of_notMem (by simp), add_comm]
  have hdisc := Rat.fareyDiscrepancy_eq_neg_sum_moebius_fract m ht0 ht1.le
  rw [Rat.fareyDiscrepancy_def, Rat.fareyCount_one] at hdisc
  have htot : (∑ q ∈ Finset.Icc 1 m, q.totient : ℕ) = totientSummatory m := rfl
  rw [htot] at hdisc
  have hcast : (coprimeFracSum m t 1 : ℝ) = 1 + (Rat.fareyCount m t : ℝ) := by
    exact_mod_cast hfarey_eq
  rw [hcast, moebiusFractSingle_def]
  linarith

/-- Exact cumulative Möbius fractional-part identity for `0 ≤ t < 1`:
`1 + ∑_{m=1}^n A(m, t, 1) = 1 - t + n + t * (1 + ∑_{m=1}^n Φ(m)) - moebiusFractCumul n t`. -/
theorem one_add_sum_coprimeFracSum_one_eq_of_lt_one (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1 + ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t 1 : ℝ) =
      1 - t + (n : ℝ) + t * (1 + ∑ m ∈ Finset.Icc 1 n, (totientSummatory m : ℝ)) -
        moebiusFractCumul n t := by
  have hsum :
      ∑ m ∈ Finset.Icc 1 n, (coprimeFracSum m t 1 : ℝ) =
        ∑ m ∈ Finset.Icc 1 n, (1 + t * (totientSummatory m : ℝ) - moebiusFractSingle m t) :=
    Finset.sum_congr rfl fun m hm ↦
      coprimeFracSum_one_eq_of_lt_one (Finset.mem_Icc.mp hm).1 ht0 ht1
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← moebiusFractCumul_def]
  have hn : ((n + 1 - 1 : ℕ) : ℝ) = (n : ℝ) := by simp
  rw [hn]
  ring

/-! ### Section 3: Mertens Summatory Function and Dilation Swap -/

/-- The Mertens summatory function $M(x) = \sum_{1 \le k \le \lfloor x \rfloor} \mu(k)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def moebiusSum (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2103_13619.moebiusSum`. -/
lemma moebiusSum_def (x : ℝ) :
    moebiusSum x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (μ k : ℝ) := rfl

/-- For `x < 1`, `Papers.arxiv_2103_13619.moebiusSum x = 0`. -/
@[simp]
theorem moebiusSum_of_lt_one {x : ℝ} (hx : x < 1) : moebiusSum x = 0 := by
  rw [moebiusSum_def, Nat.floor_eq_zero.mpr hx]
  simp

/-- At `x = 1`, `Papers.arxiv_2103_13619.moebiusSum 1 = 1`. -/
@[simp, grind =]
theorem moebiusSum_one : moebiusSum 1 = 1 := by
  simp [moebiusSum_def]

/-- Swapping `k` and `b` in `moebiusFractSingle m t` expresses it as a weighted sum of
`Papers.arxiv_2103_13619.moebiusSum ((m : ℝ) / b)`. -/
theorem moebiusFractSingle_eq_sum_moebiusSum (m : ℕ) (t : ℝ) :
    moebiusFractSingle m t =
      ∑ b ∈ Finset.Icc 1 m, Int.fract ((b : ℝ) * t) * moebiusSum ((m : ℝ) / (b : ℝ)) := by
  rw [moebiusFractSingle_def]
  simp_rw [Finset.mul_sum, moebiusSum_def, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun ⟨k, b⟩ hp ↦ ?_)
    (fun ⟨k₁, b₁⟩ _ ⟨k₂, b₂⟩ _ h ↦ ?_) (fun ⟨b, k⟩ hq ↦ ?_) (fun ⟨k, b⟩ _ ↦ mul_comm _ _)
  · simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
    have hkb : k * b ≤ m := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.1.1).mp hp.2.2
    have hbm : b ≤ m := (Nat.le_mul_of_pos_left b hp.1.1).trans hkb
    have hfl : ⌊(m : ℝ) / (b : ℝ)⌋₊ = m / b := Nat.floor_div_eq_div m b
    rw [hfl]
    exact ⟨⟨hp.2.1, hbm⟩, ⟨hp.1.1, (Nat.le_div_iff_mul_le hp.2.1).mpr hkb⟩⟩
  · injection h with h2 h1
    exact Sigma.ext h1 (heq_of_eq h2)
  · simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    have hfl : ⌊(m : ℝ) / (b : ℝ)⌋₊ = m / b := Nat.floor_div_eq_div m b
    rw [hfl] at hq
    have hkb : k * b ≤ m := (Nat.le_div_iff_mul_le hq.1.1).mp hq.2.2
    have hkm : k ≤ m := (Nat.le_mul_of_pos_right k hq.1.1).trans hkb
    exact ⟨⟨k, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hq.2.1, hkm⟩,
      Finset.mem_Icc.mpr ⟨hq.1.1, (Nat.le_div_iff_mul_le hq.2.1).mpr (mul_comm k b ▸ hkb)⟩⟩, rfl⟩

end Papers.arxiv_2103_13619

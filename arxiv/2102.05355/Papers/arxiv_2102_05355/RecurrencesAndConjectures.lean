module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Ulas, "Some observations and
   speculations on partitions into $d$-th powers", arXiv:2102.05355,
   https://arxiv.org/abs/2102.05355, DOI: https://doi.org/10.1017/S0004972721000034. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05355.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Generating Functions, Recurrences, and Open Conjectures for $d$-th Power Partitions

Formalization of the generating-function identities, divisor-sum and truncated recurrences
(including counterexamples and sharp repairs for minor formula and boundary discrepancies),
computational cutoff bounds, small-index witnesses, and open conjectures/questions for the $d$-th
power partition function $p_d(n)$ from Section 3 of Maciej Ulas's paper on partitions into
$d$-th powers.

## Main declarations

- Power partition generating series and logarithmic derivative:
  `Papers.arxiv_2102_05355.powPartitionSeries`,
  `Papers.arxiv_2102_05355.powPartitionSeries_def`,
  `Papers.arxiv_2102_05355.coeff_powPartitionSeries`,
  `Papers.arxiv_2102_05355.constantCoeff_powPartitionSeries`,
  `Papers.arxiv_2102_05355.powPartitionSeries_eq_weightedPartitionSeries`,
  `Papers.arxiv_2102_05355.powPartitionSeries_eq_tprod`,
  `Papers.arxiv_2102_05355.isUnit_powPartitionSeries`,
  `Papers.arxiv_2102_05355.logOf_powPartitionSeries`,
  `Papers.arxiv_2102_05355.derivative_powPartitionSeries`,
  `Papers.arxiv_2102_05355.X_mul_derivative_powPartitionSeries_mul_inv`,
  `Papers.arxiv_2102_05355.hasSum_powDivisorTerm_eq_sigmaPowSeries`,
  `Papers.arxiv_2102_05355.tsum_powDivisorTerm_eq_sigmaPowSeries`,
  `Papers.arxiv_2102_05355.X_mul_derivative_powPartitionSeries_mul_inv_eq_tsum`.
- Divisor-sum recurrence (formula discrepancy & repair):
  `Papers.arxiv_2102_05355.erratum_powPartitionCount_recurrence_counterexample`,
  `Papers.arxiv_2102_05355.mul_powPartitionCount_eq_sum_Icc`,
  `Papers.arxiv_2102_05355.mul_powPartitionCount_eq_sum_range`.
- Truncated power partition series and recurrences (boundary discrepancy & repair):
  `Papers.arxiv_2102_05355.powPartitionTruncSeries`,
  `Papers.arxiv_2102_05355.powPartitionTruncSeries_def`,
  `Papers.arxiv_2102_05355.coeff_powPartitionTruncSeries`,
  `Papers.arxiv_2102_05355.powPartitionTruncSeries_eq_prod`,
  `Papers.arxiv_2102_05355.X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries`,
  `Papers.arxiv_2102_05355.powPartitionTruncCount_eq_powPartitionCount_of_lt`,
  `Papers.arxiv_2102_05355.powPartitionTruncCount_eq_powPartitionCount_of_le`,
  `Papers.arxiv_2102_05355.powPartitionTruncCount_eq_powPartitionCount_of_le_ten_pow_five`,
  `Papers.arxiv_2102_05355.powPartitionTruncCount_one_left`,
  `Papers.arxiv_2102_05355.erratum_powPartitionTruncCount_boundary_counterexample`,
  `Papers.arxiv_2102_05355.powPartitionTruncCount_eq_of_lt`,
  `Papers.arxiv_2102_05355.powPartitionTruncCount_eq_add_of_ge`.
- Computational cutoff bounds ($10^5$ and $10^6$):
  `Papers.arxiv_2102_05355.computational_cutoff_bounds`,
  `Papers.arxiv_2102_05355.powPartitionTruncCount_two_317_eq_of_le`,
  `Papers.arxiv_2102_05355.powPartitionTruncCount_three_100_eq_of_le`,
  `Papers.arxiv_2102_05355.powPartitionTruncCount_four_32_eq_of_le`,
  `Papers.arxiv_2102_05355.powPartitionTruncCount_five_16_eq_of_le`,
  `Papers.arxiv_2102_05355.X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_two_317`,
  `Papers.arxiv_2102_05355.X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_three_47`,
  `Papers.arxiv_2102_05355.X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_four_18`,
  `Papers.arxiv_2102_05355.X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_five_10`,
  `Papers.arxiv_2102_05355.X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_three_100`,
  `Papers.arxiv_2102_05355.X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_four_32`,
  `Papers.arxiv_2102_05355.X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_five_16`.
- Open conjectures and questions: `Papers.arxiv_2102_05355.InfinitelyManyModConjecture`,
  `Papers.arxiv_2102_05355.EquidistributedModQuestion`,
  `Papers.arxiv_2102_05355.HasArithProgCongruence`,
  `Papers.arxiv_2102_05355.ArithProgCongruenceQuestion`,
  `Papers.arxiv_2102_05355.StrictConvexityConjecture`,
  `Papers.arxiv_2102_05355.strictConvexityConjecture_iff_exists_two_le`,
  `Papers.arxiv_2102_05355.eventual_convex_of_strictConvexityConjecture`,
  `Papers.arxiv_2102_05355.StrictLogConcavityConjecture`,
  `Papers.arxiv_2102_05355.strictLogConcavityConjecture_iff_exists_two_le`,
  `Papers.arxiv_2102_05355.eventual_logConcave_of_strictLogConcavityConjecture`,
  `Papers.arxiv_2102_05355.eventual_neg_log_convex_of_strictLogConcavityConjecture`.
- Small-index residue and threshold-positivity witnesses:
  `Papers.arxiv_2102_05355.powPartitionCount_two_residue_counts_ten`,
  `Papers.arxiv_2102_05355.powPartitionCount_two_exists_mod_le_four`,
  `Papers.arxiv_2102_05355.powPartitionCount_two_not_convex_at_four`,
  `Papers.arxiv_2102_05355.powPartitionCount_two_not_logConcave_at_three`,
  `Papers.arxiv_2102_05355.powPartitionCount_two_not_strictLogConcave_at_two`,
  `Papers.arxiv_2102_05355.strictConvexityConjecture_threshold_two_ge_five`,
  `Papers.arxiv_2102_05355.strictLogConcavityConjecture_threshold_two_ge_four`.

## Source correspondence

Source file: `main.tex` (``, lines 162–374):
- Generating series & logarithmic derivative (lines 167–178): `powPartitionSeries`,
  `powPartitionSeries_eq_tprod`, `isUnit_powPartitionSeries`, `logOf_powPartitionSeries`,
  `derivative_powPartitionSeries`, `X_mul_derivative_powPartitionSeries_mul_inv`,
  `hasSum_powDivisorTerm_eq_sigmaPowSeries`, `tsum_powDivisorTerm_eq_sigmaPowSeries`,
  `X_mul_derivative_powPartitionSeries_mul_inv_eq_tsum`.
- Divisor-sum recurrence (line 181):
  `erratum_powPartitionCount_recurrence_counterexample`, `mul_powPartitionCount_eq_sum_Icc`,
  `mul_powPartitionCount_eq_sum_range`.
- Truncated generating series & recurrences (lines 186–196):
  `powPartitionTruncSeries`, `powPartitionTruncSeries_eq_prod`,
  `X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries`,
  `powPartitionTruncCount_eq_powPartitionCount_of_lt`,
  `powPartitionTruncCount_eq_powPartitionCount_of_le`, `powPartitionTruncCount_one_left`,
  `erratum_powPartitionTruncCount_boundary_counterexample`, `powPartitionTruncCount_eq_of_lt`,
  `powPartitionTruncCount_eq_add_of_ge`.
- Cutoff bounds (lines 187, 198): `computational_cutoff_bounds`,
  `X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_two_317`,
  `X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_three_47`,
  `X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_four_18`,
  `X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_five_10`,
  `X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_three_100`,
  `X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_four_32`,
  `X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_five_16`.
- `` (lines 204–206): `InfinitelyManyModConjecture`.
- `` (lines 210–216): `EquidistributedModQuestion`.
- Arithmetic-progression congruence question (line 315): `HasArithProgCongruence`,
  `ArithProgCongruenceQuestion`.
- Strict convexity conjecture (line 326): `StrictConvexityConjecture`,
  `strictConvexityConjecture_iff_exists_two_le`, `eventual_convex_of_strictConvexityConjecture`.
- Strict log-concavity conjecture (lines 348–356): `StrictLogConcavityConjecture`,
  `strictLogConcavityConjecture_iff_exists_two_le`,
  `eventual_logConcave_of_strictLogConcavityConjecture`,
  `eventual_neg_log_convex_of_strictLogConcavityConjecture`.

## Formalization notes

Two minor formula and boundary discrepancies in Section 3 are formalized with counterexamples
and sharp repairs (see `Papers/arxiv_2102_05355/README.md` `## Formalization Notes`):

1. Line 181 writes $n\, p_d(n) = \sum_{i=0}^{n-1} \sigma^{(d)}(i)\, p_d(n - i)$, which fails at
   $n = 1$ ($1 = 0$) because $\sigma^{(d)}(0) = 0$ and the $i = n$ term $\sigma^{(d)}(n)\, p_d(0)$
   is omitted; repaired in `mul_powPartitionCount_eq_sum_Icc` and
   `mul_powPartitionCount_eq_sum_range`.
2. Line 195 writes $p_{d,k}(n) = p_{d,k-1}(n)$ for $n \le k^d$, which fails at $n = k^d$
   ($p_{2,2}(4) = 2 \ne 1 = p_{2,1}(4)$); the sharp boundary is $n < k^d$, repaired in
   `powPartitionTruncCount_eq_of_lt`.
-/

@[expose] public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology
open Combinatorics

namespace Papers.arxiv_2102_05355

/-! ### Generating function $P_d(X)$ and logarithmic derivative -/

/-- The formal generating series
$P_d(X) = \sum_{n=0}^{\infty} p_d(n) X^n \in R\llbracket X \rrbracket$
for partitions into $d$-th powers of positive integers over a semiring $R$. -/
noncomputable def powPartitionSeries (R : Type*) [Semiring R] (d : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (powPartitionCount d n : R)

/-- Definitional unfolding of `powPartitionSeries`. -/
theorem powPartitionSeries_def (R : Type*) [Semiring R] (d : ℕ) :
    powPartitionSeries R d = PowerSeries.mk fun n ↦ (powPartitionCount d n : R) := rfl

/-- The `n`-th coefficient of `powPartitionSeries R d` is `(powPartitionCount d n : R)`. -/
@[simp, grind =]
theorem coeff_powPartitionSeries (R : Type*) [Semiring R] (d n : ℕ) :
    PowerSeries.coeff n (powPartitionSeries R d) = (powPartitionCount d n : R) :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `powPartitionSeries R d` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_powPartitionSeries (R : Type*) [Semiring R] (d : ℕ) :
    PowerSeries.constantCoeff (powPartitionSeries R d) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_powPartitionSeries,
    powPartitionCount_zero, Nat.cast_one]

/-- Bridge from `powPartitionSeries R d` to `PowerSeries.weightedPartitionSeries` with weight
`{m | IsPowPart d m}.indicator (fun _ ↦ 1)`. -/
theorem powPartitionSeries_eq_weightedPartitionSeries (R : Type*) [Semiring R] (d : ℕ) :
    powPartitionSeries R d =
      PowerSeries.weightedPartitionSeries R ({m | IsPowPart d m}.indicator (fun _ ↦ 1)) := by
  ext n
  rw [coeff_powPartitionSeries, PowerSeries.coeff_weightedPartitionSeries,
    powPartitionCount_eq_weightedPartitionCountOn, weightedPartitionCountOn_def]

/-- **Euler infinite product for $P_d(X)$**: for `1 ≤ d` and any Hausdorff topological commutative
ring `R`,
$$P_d(X) = \prod_{k=0}^{\infty} \bigl(1 - X^{(k+1)^d}\bigr)^{-1}.$$ -/
theorem powPartitionSeries_eq_tprod (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    {d : ℕ} (hd : 1 ≤ d) :
    powPartitionSeries R d =
      ∏' k : ℕ,
        (((PowerSeries.oneSubXPowUnit R ((k + 1) ^ d)
          (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  classical
  let α : ℕ → ℕ := {m | IsPowPart d m}.indicator (fun _ ↦ 1)
  let f : ℕ → R⟦X⟧ := fun m ↦
    (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ α (m + 1) : R⟦X⟧ˣ) : R⟦X⟧)
  let e : ℕ → ℕ := fun k ↦ (k + 1) ^ d - 1
  have he_succ (k : ℕ) : e k + 1 = (k + 1) ^ d :=
    Nat.sub_add_cancel (Nat.one_le_pow d (k + 1) (Nat.succ_pos k))
  have he_inj : Function.Injective e := by
    intro a b hab
    have hpow : (a + 1) ^ d = (b + 1) ^ d := by rw [← he_succ a, ← he_succ b, hab]
    have hab1 : a + 1 = b + 1 := (Nat.pow_left_strictMono (by omega)).injective hpow
    omega
  have hf_out : ∀ m, m ∉ Set.range e → f m = 1 := by
    intro m hm
    have hnot : ¬ IsPowPart d (m + 1) := by
      rintro ⟨j, hj, hjm⟩
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact hm ⟨k, by dsimp [e]; omega⟩
    have hα : α (m + 1) = 0 := Set.indicator_of_notMem hnot _
    simp [f, hα]
  have hcomp :
      f ∘ e = fun k : ℕ ↦
        (((PowerSeries.oneSubXPowUnit R ((k + 1) ^ d)
          (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
    funext k
    dsimp [Function.comp, f]
    have hpow_mem : IsPowPart d (e k + 1) := by
      rw [he_succ k]
      exact isPowPart_pow (Nat.succ_pos k)
    have hα : α (e k + 1) = 1 := Set.indicator_of_mem hpow_mem _
    rw [hα, pow_one]
    congr 2
    exact he_succ k
  have hprod_f : HasProd f (powPartitionSeries R d) := by
    rw [powPartitionSeries_eq_weightedPartitionSeries]
    exact PowerSeries.hasProd_weightedPartitionSeries (R := R) α
  have hprod_e : HasProd (f ∘ e) (powPartitionSeries R d) :=
    (he_inj.hasProd_iff hf_out).mpr hprod_f
  rw [hcomp] at hprod_e
  exact hprod_e.tprod_eq.symm

/-- **Formal logarithm of $P_d(X)$**: for `1 ≤ d` and any commutative $\mathbb{Q}$-algebra `A`,
$$\log P_d(X) = \sum_{m=1}^{\infty} \frac{\sigma^{(d)}(m)}{m} X^m.$$ -/
theorem logOf_powPartitionSeries (A : Type*) [CommRing A] [Algebra ℚ A] {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.logOf (powPartitionSeries A d) =
      PowerSeries.mk fun m ↦ (m : ℚ)⁻¹ • (sigmaPow d m : A) := by
  rw [powPartitionSeries_eq_weightedPartitionSeries, PowerSeries.logOf_weightedPartitionSeries]
  ext m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, sigmaPow_eq_weightedDivisorSum hd m]

/-- **Formal logarithmic-derivative identity for $P_d(X)$**: for `1 ≤ d` and any commutative
ring `R`,
$$\frac{d}{dX} P_d(X) = \Bigl(\sum_{m=0}^{\infty} \sigma^{(d)}(m + 1) X^m\Bigr) P_d(X).$$ -/
theorem derivative_powPartitionSeries (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.derivative (powPartitionSeries R d) =
      (PowerSeries.mk fun m ↦ (sigmaPow d (m + 1) : R)) * powPartitionSeries R d := by
  rw [powPartitionSeries_eq_weightedPartitionSeries,
    PowerSeries.derivative_weightedPartitionSeries]
  congr 1
  ext m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, sigmaPow_eq_weightedDivisorSum hd (m + 1)]

/-- `powPartitionSeries R d` is a unit in `R⟦X⟧` (its constant coefficient is `1`). -/
theorem isUnit_powPartitionSeries (R : Type*) [CommRing R] (d : ℕ) :
    IsUnit (powPartitionSeries R d) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [constantCoeff_powPartitionSeries])

/-- **Formal logarithmic derivative of $P_d(X)$**: for `1 ≤ d` and any commutative ring `R`,
$$X \frac{P_d'(X)}{P_d(X)} = \sum_{n=0}^{\infty} \sigma^{(d)}(n)\, X^n.$$ -/
theorem X_mul_derivative_powPartitionSeries_mul_inv (R : Type*) [CommRing R]
    {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.X * PowerSeries.derivative (powPartitionSeries R d) *
        (((isUnit_powPartitionSeries R d).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      PowerSeries.mk fun n ↦ (sigmaPow d n : R) := by
  rw [derivative_powPartitionSeries R hd, mul_assoc, mul_assoc]
  have hinv :
      powPartitionSeries R d *
          (((isUnit_powPartitionSeries R d).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
    simp
  rw [hinv, mul_one]
  ext n
  rcases n with _ | n
  · simp [PowerSeries.coeff_zero_X_mul]
  · simp [PowerSeries.coeff_succ_X_mul]

private lemma coeff_X_pow_mul_oneSubXPowUnit_inv (R : Type*) [CommRing R] {m : ℕ}
    (hm : m ≠ 0) (n : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.X : R⟦X⟧) ^ m *
          (((PowerSeries.oneSubXPowUnit R m hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) =
      if 0 < n ∧ m ∣ n then 1 else 0 := by
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.val_inv_oneSubXPowUnit]
  by_cases hmn : m ≤ n
  · rw [ite_eq_left hmn, PowerSeries.coeff_expand, PowerSeries.coeff_mk]
    by_cases hdvd : m ∣ n - m
    · rw [ite_eq_left hdvd, ite_eq_left]
      · exact Pi.one_apply _
      · refine ⟨Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hm) hmn, ?_⟩
        simpa [Nat.sub_add_cancel hmn] using Nat.dvd_add hdvd (dvd_refl m)
    · rw [ite_eq_right hdvd, ite_eq_right]
      rintro ⟨_, hdn⟩
      exact hdvd (Nat.dvd_sub hdn (dvd_refl m))
  · rw [ite_eq_right hmn, ite_eq_right]
    rintro ⟨hnpos, hdn⟩
    exact hmn (Nat.le_of_dvd hnpos hdn)

/-- **Infinite divisor-series expansion in `PowerSeries.WithPiTopology`**: for `1 ≤ d` and any
topological commutative ring `R`,
$$\sum_{k=0}^{\infty} \frac{(k + 1)^d X^{(k + 1)^d}}{1 - X^{(k + 1)^d}} =
  \sum_{n=0}^{\infty} \sigma^{(d)}(n)\, X^n.$$ -/
theorem hasSum_powDivisorTerm_eq_sigmaPowSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    {d : ℕ} (hd : 1 ≤ d) :
    HasSum
      (fun k : ℕ ↦
        ((k + 1 : R) ^ d) •
          ((PowerSeries.X : R⟦X⟧) ^ ((k + 1) ^ d) *
            (((PowerSeries.oneSubXPowUnit R ((k + 1) ^ d)
              (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)))
      (PowerSeries.mk fun n ↦ (sigmaPow d n : R)) := by
  rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  rw [PowerSeries.coeff_mk]
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨Finset.range n, fun s hs ↦ ?_⟩)
  dsimp only
  rw [map_sum]
  have hzero :
      ∀ k ∈ s, k ∉ Finset.range n →
        PowerSeries.coeff n
          (((k + 1 : R) ^ d) •
            ((PowerSeries.X : R⟦X⟧) ^ ((k + 1) ^ d) *
              (((PowerSeries.oneSubXPowUnit R ((k + 1) ^ d)
                (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) = 0 := by
    intro k _ hk
    rw [Finset.mem_range, not_lt] at hk
    rw [PowerSeries.coeff_smul, coeff_X_pow_mul_oneSubXPowUnit_inv R _, ite_eq_right, smul_zero]
    rintro ⟨hnpos, hdvd⟩
    have hle1 : k + 1 ≤ (k + 1) ^ d := Nat.le_self_pow (by omega) (k + 1)
    have hle2 : (k + 1) ^ d ≤ n := Nat.le_of_dvd hnpos hdvd
    omega
  rw [← Finset.sum_subset hs hzero]
  symm
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp_rw [PowerSeries.coeff_smul, coeff_X_pow_mul_oneSubXPowUnit_inv, smul_eq_mul,
      ite_and, mul_ite, mul_one, mul_zero, ite_eq_left hn, ← Finset.sum_filter]
    rw [sigmaPow_def, ite_eq_right hn.ne', Nat.cast_sum]
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      have hle1 : k + 1 ≤ (k + 1) ^ d := Nat.le_self_pow (by omega) (k + 1)
      have hle2 : (k + 1) ^ d ≤ n := Nat.le_of_dvd hn hk.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hle1.trans hle2⟩, hk.2⟩
    · intro a _ b _ hab
      omega
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      refine ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      simpa [Nat.sub_add_cancel hj.1.1] using hj.2
    · intro k _
      push_cast
      rfl

/-- **Series identity for the divisor-sum term expansion**: over any Hausdorff topological
commutative ring `R`, for `1 ≤ d`,
$$\sum_{k=0}^{\infty} \frac{(k + 1)^d X^{(k + 1)^d}}{1 - X^{(k + 1)^d}} =
  \sum_{n=0}^{\infty} \sigma^{(d)}(n)\, X^n.$$ -/
theorem tsum_powDivisorTerm_eq_sigmaPowSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] {d : ℕ} (hd : 1 ≤ d) :
    (∑' k : ℕ,
      ((k + 1 : R) ^ d) •
        ((PowerSeries.X : R⟦X⟧) ^ ((k + 1) ^ d) *
          (((PowerSeries.oneSubXPowUnit R ((k + 1) ^ d)
            (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))) =
      PowerSeries.mk fun n ↦ (sigmaPow d n : R) :=
  (hasSum_powDivisorTerm_eq_sigmaPowSeries R hd).tsum_eq

/-- **Logarithmic derivative equals the infinite divisor-term series**: for `1 ≤ d` and any
Hausdorff topological commutative ring `R`,
$$X \frac{P_d'(X)}{P_d(X)} =
  \sum_{k=0}^{\infty} \frac{(k + 1)^d X^{(k + 1)^d}}{1 - X^{(k + 1)^d}}.$$ -/
theorem X_mul_derivative_powPartitionSeries_mul_inv_eq_tsum (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.X * PowerSeries.derivative (powPartitionSeries R d) *
        (((isUnit_powPartitionSeries R d).unit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) =
      ∑' k : ℕ,
        ((k + 1 : R) ^ d) •
          ((PowerSeries.X : R⟦X⟧) ^ ((k + 1) ^ d) *
            (((PowerSeries.oneSubXPowUnit R ((k + 1) ^ d)
              (pow_ne_zero d (Nat.succ_ne_zero k)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) :=
  (X_mul_derivative_powPartitionSeries_mul_inv R hd).trans
    (tsum_powDivisorTerm_eq_sigmaPowSeries R hd).symm

/-! ### Divisor-sum recurrence for $p_d(n)$: literal formula discrepancy and repair -/

/-- **Literal recurrence discrepancy counterexample**: at `d = 2` and `n = 1`, the literal source
formula `n * p_d(n) = ∑_{i=0}^{n-1} σ^{(d)}(i) p_d(n - i)` fails because $\sigma^{(2)}(0) = 0$
and the `i = n` term $\sigma^{(2)}(1) p_2(0) = 1$ is omitted. -/
theorem erratum_powPartitionCount_recurrence_counterexample :
    1 * powPartitionCount 2 1 ≠
      ∑ i ∈ Finset.range 1, sigmaPow 2 i * powPartitionCount 2 (1 - i) := by
  simp

/-- **Repaired divisor-sum recurrence (`Finset.Icc 1 n` form)**: for `1 ≤ d` and every `n : ℕ`,
$$n\, p_d(n) = \sum_{i = 1}^{n} \sigma^{(d)}(i)\, p_d(n - i).$$ -/
theorem mul_powPartitionCount_eq_sum_Icc {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    n * powPartitionCount d n =
      ∑ i ∈ Finset.Icc 1 n, sigmaPow d i * powPartitionCount d (n - i) := by
  simp_rw [powPartitionCount_eq_weightedPartitionCountOn, weightedPartitionCountOn_def,
    sigmaPow_eq_weightedDivisorSum hd]
  exact mul_weightedPartitionCount_eq_sum_Icc ({m | IsPowPart d m}.indicator (fun _ ↦ 1)) n

/-- **Repaired divisor-sum recurrence (`Finset.range n` form)**: for `1 ≤ d` and every `n : ℕ`,
$$n\, p_d(n) = \sum_{i = 0}^{n - 1} \sigma^{(d)}(n - i)\, p_d(i).$$ -/
theorem mul_powPartitionCount_eq_sum_range {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    n * powPartitionCount d n =
      ∑ i ∈ Finset.range n, sigmaPow d (n - i) * powPartitionCount d i := by
  rw [mul_powPartitionCount_eq_sum_Icc hd n]
  refine Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ (fun i hi ↦ ?_)
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    rw [Finset.mem_Icc] at ha hb
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · rw [Nat.sub_sub_self (Finset.mem_Icc.mp hi).2]

/-! ### Truncated generating function $P_{d,k}(X)$ and recurrences -/

/-- The truncated generating series
$P_{d,k}(X) = \sum_{n=0}^{\infty} p_{d,k}(n) X^n \in R\llbracket X \rrbracket$
for partitions into $d$-th powers $i^d$ with $1 \le i \le k$ over a semiring $R$. -/
noncomputable def powPartitionTruncSeries (R : Type*) [Semiring R] (d k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (powPartitionTruncCount d k n : R)

/-- Definitional unfolding of `powPartitionTruncSeries`. -/
theorem powPartitionTruncSeries_def (R : Type*) [Semiring R] (d k : ℕ) :
    powPartitionTruncSeries R d k = PowerSeries.mk fun n ↦ (powPartitionTruncCount d k n : R) :=
  rfl

/-- The `n`-th coefficient of `powPartitionTruncSeries R d k` is
`(powPartitionTruncCount d k n : R)`. -/
@[simp, grind =]
theorem coeff_powPartitionTruncSeries (R : Type*) [Semiring R] (d k n : ℕ) :
    PowerSeries.coeff n (powPartitionTruncSeries R d k) = (powPartitionTruncCount d k n : R) :=
  PowerSeries.coeff_mk n _

/-- Finite Euler product representation
$P_{d,k}(X) = \prod_{i=0}^{k-1} (1 - X^{(i+1)^d})^{-1}$ in $R\llbracket X \rrbracket$ for
`1 ≤ d` and any commutative ring `R`. -/
theorem powPartitionTruncSeries_eq_prod (R : Type*) [CommRing R] {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    powPartitionTruncSeries R d k =
      ∏ i ∈ Finset.range k,
        (((PowerSeries.oneSubXPowUnit R ((i + 1) ^ d)
          (pow_ne_zero d (Nat.succ_ne_zero i)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  classical
  ext n
  rw [coeff_powPartitionTruncSeries, powPartitionTruncCount_eq_weightedPartitionCountOn,
    weightedPartitionCountOn_def]
  let α : ℕ → ℕ := {m | IsTruncPowPart d k m}.indicator (fun _ ↦ 1)
  let N : ℕ := max n (k ^ d)
  rw [← PowerSeries.coeff_weightedPartitionSeries R α n,
    PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod α (le_max_left n (k ^ d))]
  congr 1
  refine (Finset.prod_bij_ne_one (fun i _ _ ↦ (i + 1) ^ d - 1) ?_ ?_ ?_ ?_).symm
  · intro i hi _
    rw [Finset.mem_range] at hi ⊢
    have hpos : 1 ≤ (i + 1) ^ d := Nat.one_le_pow d (i + 1) (Nat.succ_pos i)
    have hle : (i + 1) ^ d ≤ k ^ d := Nat.pow_le_pow_left (by omega) d
    have hmax : k ^ d ≤ N := le_max_right n (k ^ d)
    omega
  · intro a _ _ b _ _ hab
    have ha1 : 1 ≤ (a + 1) ^ d := Nat.one_le_pow d (a + 1) (Nat.succ_pos a)
    have hb1 : 1 ≤ (b + 1) ^ d := Nat.one_le_pow d (b + 1) (Nat.succ_pos b)
    have hpow : (a + 1) ^ d = (b + 1) ^ d := by omega
    have hab1 : a + 1 = b + 1 := (Nat.pow_left_strictMono (by omega)).injective hpow
    omega
  · intro m hm hne
    have htr : IsTruncPowPart d k (m + 1) := by
      by_contra hnot
      have hα : α (m + 1) = 0 := Set.indicator_of_notMem hnot _
      apply hne
      simp [α, hα]
    obtain ⟨j, hj1, hjk, hjm⟩ := htr
    have hj_eq : (j - 1 + 1) ^ d = m + 1 := by rw [Nat.sub_add_cancel hj1, hjm]
    refine ⟨j - 1, Finset.mem_range.mpr (by omega), fun h1 ↦ ?_, by omega⟩
    simp only [hj_eq] at h1
    apply hne
    rw [Units.val_pow_eq_pow_val, h1, one_pow]
  · intro i hi _
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hpos : 1 ≤ (i + 1) ^ d := Nat.one_le_pow d (i + 1) (Nat.succ_pos i)
    have hsucc : (i + 1) ^ d - 1 + 1 = (i + 1) ^ d := Nat.sub_add_cancel hpos
    have htr : IsTruncPowPart d k ((i + 1) ^ d - 1 + 1) := by
      rw [hsucc]
      exact ⟨i + 1, Nat.succ_pos i, by omega, rfl⟩
    have hα : α ((i + 1) ^ d - 1 + 1) = 1 := Set.indicator_of_mem htr _
    rw [hα, pow_one]
    simp only [hsucc]

/-- Stabilization of truncated power partitions below `(k + 1) ^ d`: for `n < (k + 1) ^ d`,
`powPartitionTruncCount d k n = powPartitionCount d n`. -/
theorem powPartitionTruncCount_eq_powPartitionCount_of_lt {d k n : ℕ}
    (hn : n < (k + 1) ^ d) :
    powPartitionTruncCount d k n = powPartitionCount d n := by
  rw [powPartitionTruncCount_eq_weightedPartitionCountOn,
    powPartitionCount_eq_weightedPartitionCountOn]
  refine weightedPartitionCountOn_congr (fun m _ hmn ↦ ?_) (fun _ _ _ _ ↦ rfl)
  exact isTruncPowPart_iff_isPowPart_of_lt (lt_of_le_of_lt hmn hn)

/-- Truncation divisibility $P_d(X) - \prod_{i=0}^{k-1} (1 - X^{(i+1)^d})^{-1} = O(X^{N+1})$
whenever $1 \le d$ and $N < (k + 1)^d$. -/
theorem X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries (R : Type*) [CommRing R]
    {d k N : ℕ} (hd : 1 ≤ d) (hN : N < (k + 1) ^ d) :
    (PowerSeries.X : R⟦X⟧) ^ (N + 1) ∣
      powPartitionSeries R d -
        ∏ i ∈ Finset.range k,
          (((PowerSeries.oneSubXPowUnit R ((i + 1) ^ d)
            (pow_ne_zero d (Nat.succ_ne_zero i)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
  rw [← powPartitionTruncSeries_eq_prod R hd k, PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, coeff_powPartitionSeries, coeff_powPartitionTruncSeries,
    powPartitionTruncCount_eq_powPartitionCount_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp hm) hN),
    sub_self]

/-- Stabilization of truncated power partitions for `1 ≤ d` and `n ≤ k ^ d`:
`powPartitionTruncCount d k n = powPartitionCount d n`. -/
theorem powPartitionTruncCount_eq_powPartitionCount_of_le {d k n : ℕ} (hd : 1 ≤ d)
    (hn : n ≤ k ^ d) :
    powPartitionTruncCount d k n = powPartitionCount d n :=
  powPartitionTruncCount_eq_powPartitionCount_of_lt
    (lt_of_le_of_lt hn (Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by omega)))

/-- Cutoff stabilization up to `10 ^ 5`: whenever `10 ^ 5 < (k + 1) ^ d` and `n ≤ 10 ^ 5`,
`powPartitionTruncCount d k n = powPartitionCount d n`. -/
theorem powPartitionTruncCount_eq_powPartitionCount_of_le_ten_pow_five {d k n : ℕ}
    (hk : 10 ^ 5 < (k + 1) ^ d) (hn : n ≤ 10 ^ 5) :
    powPartitionTruncCount d k n = powPartitionCount d n :=
  powPartitionTruncCount_eq_powPartitionCount_of_lt (lt_of_le_of_lt hn hk)

/-- Base case `k = 1`: for every `d` and `n`, `powPartitionTruncCount d 1 n = 1`. -/
theorem powPartitionTruncCount_one_left (d n : ℕ) :
    powPartitionTruncCount d 1 n = 1 := by
  rw [powPartitionTruncCount_eq_weightedPartitionCountOn]
  have hcongr :
      weightedPartitionCountOn {m | IsTruncPowPart d 1 m} (fun _ ↦ 1) n =
        weightedPartitionCountOn {1} (fun _ ↦ 1) n := by
    refine weightedPartitionCountOn_congr (fun m _ _ ↦ ?_) (fun _ _ _ _ ↦ rfl)
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isTruncPowPart_def]
    constructor
    · rintro ⟨i, hi1, hi2, rfl⟩
      obtain rfl : i = 1 := by omega
      exact one_pow d
    · rintro rfl
      exact ⟨1, le_rfl, le_rfl, one_pow d⟩
  rw [hcongr, weightedPartitionCountOn_singleton_one le_rfl n, Nat.add_sub_cancel_left,
    Nat.choose_self]

/-- **Literal boundary discrepancy counterexample**: at `d = 2, k = 2, n = 4` (`4 ≤ 2 ^ 2`), the
literal source boundary `n ≤ k ^ d` for `p_{d,k}(n) = p_{d,k-1}(n)` fails because
`p_{2,2}(4) = 2 ≠ 1 = p_{2,1}(4)`. -/
theorem erratum_powPartitionTruncCount_boundary_counterexample :
    powPartitionTruncCount 2 2 4 ≠ powPartitionTruncCount 2 1 4 := by
  rw [powPartitionTruncCount_eq_compute, powPartitionTruncCount_eq_compute]
  decide

private lemma one_sub_X_pow_mul_powPartitionTruncSeries {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    (1 - PowerSeries.X ^ (k ^ d) : ℤ⟦X⟧) * powPartitionTruncSeries ℤ d k =
      powPartitionTruncSeries ℤ d (k - 1) := by
  rw [powPartitionTruncSeries_eq_prod ℤ hd k, powPartitionTruncSeries_eq_prod ℤ hd (k - 1)]
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  conv_lhs => arg 2; rw [← hk_eq, Finset.prod_range_succ]
  let u : ℤ⟦X⟧ˣ := PowerSeries.oneSubXPowUnit ℤ (k ^ d) (pow_ne_zero d (by omega))
  have hfac :
      (((PowerSeries.oneSubXPowUnit ℤ ((k - 1 + 1) ^ d)
        (pow_ne_zero d (Nat.succ_ne_zero (k - 1))))⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
        ((u⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    simp only [hk_eq, u]
  have hu : (1 - PowerSeries.X ^ (k ^ d) : ℤ⟦X⟧) = (u : ℤ⟦X⟧) := by
    simp [u]
  rw [hfac, hu, mul_comm _ ((u⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧), ← mul_assoc, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, one_mul]

/-- **Repaired truncated recurrence (below $k^d$)**: for `1 ≤ d`, `2 ≤ k`, and `n < k ^ d`,
$$p_{d,k}(n) = p_{d,k-1}(n).$$ -/
theorem powPartitionTruncCount_eq_of_lt {d k n : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) (hn : n < k ^ d) :
    powPartitionTruncCount d k n = powPartitionTruncCount d (k - 1) n := by
  refine Nat.cast_injective (R := ℤ) ?_
  have hcoeff := congrArg (PowerSeries.coeff n) (one_sub_X_pow_mul_powPartitionTruncSeries hd hk)
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right (Nat.not_le.mpr hn),
    sub_zero, coeff_powPartitionTruncSeries, coeff_powPartitionTruncSeries] at hcoeff
  exact hcoeff

/-- **Repaired truncated recurrence (at or above $k^d$)**: for `1 ≤ d`, `2 ≤ k`, and `k ^ d ≤ n`,
$$p_{d,k}(n) = p_{d,k-1}(n) + p_{d,k}(n - k^d).$$ -/
theorem powPartitionTruncCount_eq_add_of_ge {d k n : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) (hn : k ^ d ≤ n) :
    powPartitionTruncCount d k n =
      powPartitionTruncCount d (k - 1) n + powPartitionTruncCount d k (n - k ^ d) := by
  refine Nat.cast_injective (R := ℤ) ?_
  have hcoeff := congrArg (PowerSeries.coeff n) (one_sub_X_pow_mul_powPartitionTruncSeries hd hk)
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_left hn,
    coeff_powPartitionTruncSeries, coeff_powPartitionTruncSeries,
    coeff_powPartitionTruncSeries] at hcoeff
  push_cast
  omega

/-! ### Computational cutoff bounds for $d \in \{2, 3, 4, 5\}$ -/

/-- Exact integer cutoff inequalities for computing $p_d(n)$ up to $10^5$ ($d = 2$) and $10^6$
($d \in \{3, 4, 5\}$): $k = 317, 100, 32, 16$. -/
theorem computational_cutoff_bounds :
    (316 ^ 2 < 10 ^ 5 ∧ 10 ^ 5 ≤ 317 ^ 2) ∧
      (100 ^ 3 = 10 ^ 6) ∧
      (31 ^ 4 < 10 ^ 6 ∧ 10 ^ 6 ≤ 32 ^ 4) ∧
      (15 ^ 5 < 10 ^ 6 ∧ 10 ^ 6 ≤ 16 ^ 5) := by
  norm_num

/-- Truncation stabilization at `d = 2, k = 317` for all `n ≤ 10 ^ 5`. -/
theorem powPartitionTruncCount_two_317_eq_of_le {n : ℕ} (hn : n ≤ 10 ^ 5) :
    powPartitionTruncCount 2 317 n = powPartitionCount 2 n :=
  powPartitionTruncCount_eq_powPartitionCount_of_le_ten_pow_five (by norm_num) hn

/-- Truncation stabilization at `d = 3, k = 100` for all `n ≤ 10 ^ 6`. -/
theorem powPartitionTruncCount_three_100_eq_of_le {n : ℕ} (hn : n ≤ 10 ^ 6) :
    powPartitionTruncCount 3 100 n = powPartitionCount 3 n :=
  powPartitionTruncCount_eq_powPartitionCount_of_le (by omega) (le_trans hn (by norm_num))

/-- Truncation stabilization at `d = 4, k = 32` for all `n ≤ 10 ^ 6`. -/
theorem powPartitionTruncCount_four_32_eq_of_le {n : ℕ} (hn : n ≤ 10 ^ 6) :
    powPartitionTruncCount 4 32 n = powPartitionCount 4 n :=
  powPartitionTruncCount_eq_powPartitionCount_of_le (by omega) (le_trans hn (by norm_num))

/-- Truncation stabilization at `d = 5, k = 16` for all `n ≤ 10 ^ 6`. -/
theorem powPartitionTruncCount_five_16_eq_of_le {n : ℕ} (hn : n ≤ 10 ^ 6) :
    powPartitionTruncCount 5 16 n = powPartitionCount 5 n :=
  powPartitionTruncCount_eq_powPartitionCount_of_le (by omega) (le_trans hn (by norm_num))

/-- Truncation error $P_2(X) - \prod_{i=1}^{317} (1 - X^{i^2})^{-1} = O(X^{10^5 + 1})$
(`main.tex:187`). -/
theorem X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_two_317
    (R : Type*) [CommRing R] :
    (PowerSeries.X : R⟦X⟧) ^ (10 ^ 5 + 1) ∣
      powPartitionSeries R 2 -
        ∏ i ∈ Finset.range 317,
          (((PowerSeries.oneSubXPowUnit R ((i + 1) ^ 2)
            (pow_ne_zero 2 (Nat.succ_ne_zero i)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries R (by omega) (by norm_num)

/-- Truncation error $P_3(X) - \prod_{i=1}^{47} (1 - X^{i^3})^{-1} = O(X^{10^5 + 1})$
(`main.tex:187`). -/
theorem X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_three_47
    (R : Type*) [CommRing R] :
    (PowerSeries.X : R⟦X⟧) ^ (10 ^ 5 + 1) ∣
      powPartitionSeries R 3 -
        ∏ i ∈ Finset.range 47,
          (((PowerSeries.oneSubXPowUnit R ((i + 1) ^ 3)
            (pow_ne_zero 3 (Nat.succ_ne_zero i)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries R (by omega) (by norm_num)

/-- Truncation error $P_4(X) - \prod_{i=1}^{18} (1 - X^{i^4})^{-1} = O(X^{10^5 + 1})$
(`main.tex:187`). -/
theorem X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_four_18
    (R : Type*) [CommRing R] :
    (PowerSeries.X : R⟦X⟧) ^ (10 ^ 5 + 1) ∣
      powPartitionSeries R 4 -
        ∏ i ∈ Finset.range 18,
          (((PowerSeries.oneSubXPowUnit R ((i + 1) ^ 4)
            (pow_ne_zero 4 (Nat.succ_ne_zero i)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries R (by omega) (by norm_num)

/-- Truncation error $P_5(X) - \prod_{i=1}^{10} (1 - X^{i^5})^{-1} = O(X^{10^5 + 1})$
(`main.tex:187`). -/
theorem X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_five_10
    (R : Type*) [CommRing R] :
    (PowerSeries.X : R⟦X⟧) ^ (10 ^ 5 + 1) ∣
      powPartitionSeries R 5 -
        ∏ i ∈ Finset.range 10,
          (((PowerSeries.oneSubXPowUnit R ((i + 1) ^ 5)
            (pow_ne_zero 5 (Nat.succ_ne_zero i)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries R (by omega) (by norm_num)

/-- Truncation error $P_3(X) - \prod_{i=1}^{100} (1 - X^{i^3})^{-1} = O(X^{10^6 + 1})$
(`main.tex:198`). -/
theorem X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_three_100
    (R : Type*) [CommRing R] :
    (PowerSeries.X : R⟦X⟧) ^ (10 ^ 6 + 1) ∣
      powPartitionSeries R 3 -
        ∏ i ∈ Finset.range 100,
          (((PowerSeries.oneSubXPowUnit R ((i + 1) ^ 3)
            (pow_ne_zero 3 (Nat.succ_ne_zero i)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries R (by omega) (by norm_num)

/-- Truncation error $P_4(X) - \prod_{i=1}^{32} (1 - X^{i^4})^{-1} = O(X^{10^6 + 1})$
(`main.tex:198`). -/
theorem X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_four_32
    (R : Type*) [CommRing R] :
    (PowerSeries.X : R⟦X⟧) ^ (10 ^ 6 + 1) ∣
      powPartitionSeries R 4 -
        ∏ i ∈ Finset.range 32,
          (((PowerSeries.oneSubXPowUnit R ((i + 1) ^ 4)
            (pow_ne_zero 4 (Nat.succ_ne_zero i)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries R (by omega) (by norm_num)

/-- Truncation error $P_5(X) - \prod_{i=1}^{16} (1 - X^{i^5})^{-1} = O(X^{10^6 + 1})$
(`main.tex:198`). -/
theorem X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries_five_16
    (R : Type*) [CommRing R] :
    (PowerSeries.X : R⟦X⟧) ^ (10 ^ 6 + 1) ∣
      powPartitionSeries R 5 -
        ∏ i ∈ Finset.range 16,
          (((PowerSeries.oneSubXPowUnit R ((i + 1) ^ 5)
            (pow_ne_zero 5 (Nat.succ_ne_zero i)))⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  X_pow_dvd_powPartitionSeries_sub_powPartitionTruncSeries R (by omega) (by norm_num)

/-! ### Open conjectures and questions on $(p_d(n))_{n \in \mathbb{N}}$ -/

/-- **Ulas's equidistribution-support conjecture**: for every $d \ge 2$, every modulus $m \ge 2$,
and every residue $r < m$, there exist infinitely many $n \in \mathbb{N}$ such that
$p_d(n) \equiv r \pmod{m}$. -/
def InfinitelyManyModConjecture : Prop :=
  ∀ d ≥ 2, ∀ m ≥ 2, ∀ r < m, {n : ℕ | powPartitionCount d n % m = r}.Infinite

/-- **Ulas's asymptotic equidistribution question**: for every $d \ge 2$, every modulus $m \ge 2$,
and every residue $r < m$, does
$$\limsup_{N \to \infty} \frac{\#\{0 \le n \le N : p_d(n) \equiv r \pmod{m}\}}{N} = \frac{1}{m}$$
hold? -/
def EquidistributedModQuestion : Prop :=
  ∀ d ≥ 2, ∀ m ≥ 2, ∀ r < m,
    Filter.limsup
      (fun N : ℕ ↦ (((Finset.Icc 0 N).filter (fun n ↦ powPartitionCount d n % m = r)).card : ℝ) /
        (N : ℝ))
      Filter.atTop = 1 / (m : ℝ)

/-- Existence of a Ramanujan-type arithmetic-progression congruence
$p_d(a n + b) \equiv r \pmod{m}$ ($m \ge 2$, $r < m$, $a \ge 1$, $b \ge 1$) for a fixed
exponent $d$. -/
def HasArithProgCongruence (d : ℕ) : Prop :=
  ∃ m ≥ 2, ∃ r < m, ∃ a ≥ 1, ∃ b ≥ 1, ∀ n : ℕ, powPartitionCount d (a * n + b) % m = r

/-- **Ulas's arithmetic-progression congruence question**: does there exist $d \ge 2$ admitting
a congruence $p_d(a n + b) \equiv r \pmod{m}$ with $m \ge 2$, $r < m$, and $a, b \ge 1$ for all
$n \in \mathbb{N}$? -/
def ArithProgCongruenceQuestion : Prop :=
  ∃ d ≥ 2, HasArithProgCongruence d

/-- **Ulas's strict eventual convexity conjecture**: for every $d \ge 2$, there exists
$N_d \in \mathbb{N}$ such that for all $n \ge \max(N_d, 2)$,
$$2 p_d(n) \le \bigl(p_d(n - 1) + p_d(n + 1)\bigr)\left(1 - \frac{1}{n^d}\right).$$ -/
def StrictConvexityConjecture : Prop :=
  ∀ d ≥ 2, ∃ N_d : ℕ, ∀ n ≥ N_d, 2 ≤ n →
    (2 * (powPartitionCount d n : ℝ)) ≤
      ((powPartitionCount d (n - 1) : ℝ) + (powPartitionCount d (n + 1) : ℝ)) *
        (1 - 1 / (n : ℝ) ^ d)

/-- Equivalent threshold formulation of `StrictConvexityConjecture` requiring `N_d ≥ 2`. -/
theorem strictConvexityConjecture_iff_exists_two_le :
    StrictConvexityConjecture ↔
      ∀ d ≥ 2, ∃ N_d ≥ 2, ∀ n ≥ N_d,
        (2 * (powPartitionCount d n : ℝ)) ≤
          ((powPartitionCount d (n - 1) : ℝ) + (powPartitionCount d (n + 1) : ℝ)) *
            (1 - 1 / (n : ℝ) ^ d) := by
  constructor
  · intro h d hd
    obtain ⟨N_d, hN⟩ := h d hd
    exact ⟨max N_d 2, le_max_right _ _, fun n hn ↦
      hN n (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)⟩
  · intro h d hd
    obtain ⟨N_d, _, hN⟩ := h d hd
    exact ⟨N_d, fun n hn _ ↦ hN n hn⟩

/-- **Eventual convexity from strict eventual convexity**: assuming `StrictConvexityConjecture`,
for every $d \ge 2$ there exists $N_d \in \mathbb{N}$ such that $(p_d(n))_{n \ge N_d}$ is convex:
$2 p_d(n) \le p_d(n - 1) + p_d(n + 1)$ for all $n \ge \max(N_d, 1)$. -/
theorem eventual_convex_of_strictConvexityConjecture (h : StrictConvexityConjecture) :
    ∀ d ≥ 2, ∃ N_d : ℕ, ∀ n ≥ N_d, 1 ≤ n →
      2 * powPartitionCount d n ≤ powPartitionCount d (n - 1) + powPartitionCount d (n + 1) := by
  intro d hd
  obtain ⟨N_d, hN⟩ := h d hd
  refine ⟨max N_d 2, fun n hn _ ↦ ?_⟩
  have hnN : N_d ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hstrict := hN n hnN hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos (by exact_mod_cast (by omega : 0 < n)) d
  have hfac : 1 - 1 / (n : ℝ) ^ d ≤ 1 := by
    have : 0 ≤ 1 / (n : ℝ) ^ d := div_nonneg zero_le_one hn_pos.le
    linarith
  have hsum_nonneg :
      (0 : ℝ) ≤ (powPartitionCount d (n - 1) : ℝ) + (powPartitionCount d (n + 1) : ℝ) := by
    positivity
  have hle :
      (2 * (powPartitionCount d n : ℝ)) ≤
        (powPartitionCount d (n - 1) : ℝ) + (powPartitionCount d (n + 1) : ℝ) :=
    hstrict.trans (mul_le_of_le_one_right hsum_nonneg hfac)
  exact_mod_cast hle

/-- **Ulas's strict eventual log-concavity conjecture**: for every $d \ge 2$, there exists
$M_d \in \mathbb{N}$ such that for all $n \ge \max(M_d, 2)$,
$$p_d(n)^2 \ge p_d(n - 1)\, p_d(n + 1)\left(1 + \frac{1}{n^d}\right).$$ -/
def StrictLogConcavityConjecture : Prop :=
  ∀ d ≥ 2, ∃ M_d : ℕ, ∀ n ≥ M_d, 2 ≤ n →
    ((powPartitionCount d n : ℝ) ^ 2) ≥
      ((powPartitionCount d (n - 1) : ℝ) * (powPartitionCount d (n + 1) : ℝ)) *
        (1 + 1 / (n : ℝ) ^ d)

/-- Equivalent threshold formulation of `StrictLogConcavityConjecture` requiring `M_d ≥ 2`. -/
theorem strictLogConcavityConjecture_iff_exists_two_le :
    StrictLogConcavityConjecture ↔
      ∀ d ≥ 2, ∃ M_d ≥ 2, ∀ n ≥ M_d,
        ((powPartitionCount d n : ℝ) ^ 2) ≥
          ((powPartitionCount d (n - 1) : ℝ) * (powPartitionCount d (n + 1) : ℝ)) *
            (1 + 1 / (n : ℝ) ^ d) := by
  constructor
  · intro h d hd
    obtain ⟨M_d, hM⟩ := h d hd
    exact ⟨max M_d 2, le_max_right _ _, fun n hn ↦
      hM n (le_trans (le_max_left _ _) hn) (le_trans (le_max_right _ _) hn)⟩
  · intro h d hd
    obtain ⟨M_d, _, hM⟩ := h d hd
    exact ⟨M_d, fun n hn _ ↦ hM n hn⟩

/-- **Eventual log-concavity from strict eventual log-concavity**: assuming
`StrictLogConcavityConjecture`, for every $d \ge 2$ there exists $M_d \in \mathbb{N}$ such that
$(p_d(n))_{n \ge M_d}$ is log-concave: $p_d(n - 1)\, p_d(n + 1) \le p_d(n)^2$ for all
$n \ge \max(M_d, 1)$. -/
theorem eventual_logConcave_of_strictLogConcavityConjecture (h : StrictLogConcavityConjecture) :
    ∀ d ≥ 2, ∃ M_d : ℕ, ∀ n ≥ M_d, 1 ≤ n →
      powPartitionCount d (n - 1) * powPartitionCount d (n + 1) ≤ powPartitionCount d n ^ 2 := by
  intro d hd
  obtain ⟨M_d, hM⟩ := h d hd
  refine ⟨max M_d 2, fun n hn _ ↦ ?_⟩
  have hnM : M_d ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hstrict := hM n hnM hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos (by exact_mod_cast (by omega : 0 < n)) d
  have hfac : 1 ≤ 1 + 1 / (n : ℝ) ^ d := by
    have : 0 ≤ 1 / (n : ℝ) ^ d := div_nonneg zero_le_one hn_pos.le
    linarith
  have hprod_nonneg :
      (0 : ℝ) ≤ (powPartitionCount d (n - 1) : ℝ) * (powPartitionCount d (n + 1) : ℝ) := by
    positivity
  have hle :
      (powPartitionCount d (n - 1) : ℝ) * (powPartitionCount d (n + 1) : ℝ) ≤
        (powPartitionCount d n : ℝ) ^ 2 :=
    (le_mul_of_one_le_right hprod_nonneg hfac).trans hstrict
  exact_mod_cast hle

/-- **Eventual convexity of $-\log p_d(n)$ from strict eventual log-concavity**: assuming
`StrictLogConcavityConjecture`, for every $d \ge 2$ there exists $M_d \in \mathbb{N}$ such that
$$2\bigl(-\log p_d(n)\bigr) \le -\log p_d(n - 1) + -\log p_d(n + 1)$$
for all $n \ge M_d$ with $1 \le n$. -/
theorem eventual_neg_log_convex_of_strictLogConcavityConjecture
    (h : StrictLogConcavityConjecture) :
    ∀ d ≥ 2, ∃ M_d : ℕ, ∀ n ≥ M_d, 1 ≤ n →
      2 * (-Real.log (powPartitionCount d n : ℝ)) ≤
        -Real.log (powPartitionCount d (n - 1) : ℝ) +
          -Real.log (powPartitionCount d (n + 1) : ℝ) := by
  intro d hd
  obtain ⟨M_d, hM⟩ := eventual_logConcave_of_strictLogConcavityConjecture h d hd
  refine ⟨M_d, fun n hn hn1 ↦ ?_⟩
  have hle :
      (powPartitionCount d (n - 1) : ℝ) * (powPartitionCount d (n + 1) : ℝ) ≤
        (powPartitionCount d n : ℝ) ^ 2 := by
    exact_mod_cast hM n hn hn1
  have hpos_sub : (0 : ℝ) < (powPartitionCount d (n - 1) : ℝ) :=
    Nat.cast_pos.mpr (powPartitionCount_pos d (n - 1))
  have hpos_cur : (0 : ℝ) < (powPartitionCount d n : ℝ) :=
    Nat.cast_pos.mpr (powPartitionCount_pos d n)
  have hpos_add : (0 : ℝ) < (powPartitionCount d (n + 1) : ℝ) :=
    Nat.cast_pos.mpr (powPartitionCount_pos d (n + 1))
  have hlog := Real.log_le_log (mul_pos hpos_sub hpos_add) hle
  rw [Real.log_mul hpos_sub.ne' hpos_add.ne', Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-! ### Small-index residue and threshold-positivity witnesses -/

/-- Exact residue counts of $p_2(n)$ on $0 \le n \le 10$ modulo $2$ and $3$:
- modulo $2$: $6$ even values and $5$ odd values;
- modulo $3$: $1$ value $\equiv 0$, $6$ values $\equiv 1$, and $4$ values $\equiv 2$. -/
theorem powPartitionCount_two_residue_counts_ten :
    ((Finset.Icc 0 10).filter (fun n ↦ powPartitionCount 2 n % 2 = 0)).card = 6 ∧
      ((Finset.Icc 0 10).filter (fun n ↦ powPartitionCount 2 n % 2 = 1)).card = 5 ∧
      ((Finset.Icc 0 10).filter (fun n ↦ powPartitionCount 2 n % 3 = 0)).card = 1 ∧
      ((Finset.Icc 0 10).filter (fun n ↦ powPartitionCount 2 n % 3 = 1)).card = 6 ∧
      ((Finset.Icc 0 10).filter (fun n ↦ powPartitionCount 2 n % 3 = 2)).card = 4 := by
  simp_rw [powPartitionCount_eq_compute]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Every residue modulo $m \in \{2, 3, 4\}$ is already attained by $p_2(n)$ for some
$n \le 9$. -/
theorem powPartitionCount_two_exists_mod_le_four {m r : ℕ} (hm2 : 2 ≤ m) (hm4 : m ≤ 4)
    (hr : r < m) :
    ∃ n ≤ 9, powPartitionCount 2 n % m = r := by
  have hvals :
      powPartitionCount 2 0 = 1 ∧ powPartitionCount 2 4 = 2 ∧
        powPartitionCount 2 8 = 3 ∧ powPartitionCount 2 9 = 4 := by
    simp_rw [powPartitionCount_eq_compute]
    exact ⟨by decide, by decide, by decide, by decide⟩
  rcases hvals with ⟨h0, h4, h8, h9⟩
  interval_cases m
  · interval_cases r
    · exact ⟨4, by omega, by simp [h4]⟩
    · exact ⟨0, by omega, by simp [h0]⟩
  · interval_cases r
    · exact ⟨8, by omega, by simp [h8]⟩
    · exact ⟨0, by omega, by simp [h0]⟩
    · exact ⟨4, by omega, by simp [h4]⟩
  · interval_cases r
    · exact ⟨9, by omega, by simp [h9]⟩
    · exact ⟨0, by omega, by simp [h0]⟩
    · exact ⟨4, by omega, by simp [h4]⟩
    · exact ⟨8, by omega, by simp [h8]⟩

/-- Small-index failure of convexity for $d = 2$ at $n = 4$:
$2 p_2(4) = 4 > 3 = p_2(3) + p_2(5)$, whereas local log-concavity holds at $n = 4$
($p_2(4)^2 = 4 \ge 2 = p_2(3)\, p_2(5)$). -/
theorem powPartitionCount_two_not_convex_at_four :
    ¬ (2 * powPartitionCount 2 4 ≤ powPartitionCount 2 3 + powPartitionCount 2 5) ∧
      powPartitionCount 2 3 * powPartitionCount 2 5 ≤ powPartitionCount 2 4 ^ 2 := by
  obtain ⟨_, h3, h4, h5, _⟩ := powPartitionCount_two_small_values
  rw [h3, h4, h5]
  decide

/-- Small-index failure of log-concavity for $d = 2$ at $n = 3$:
$p_2(3)^2 = 1 < 2 = p_2(2)\, p_2(4)$. -/
theorem powPartitionCount_two_not_logConcave_at_three :
    ¬ (powPartitionCount 2 2 * powPartitionCount 2 4 ≤ powPartitionCount 2 3 ^ 2) := by
  obtain ⟨h2, h3, h4, _⟩ := powPartitionCount_two_small_values
  rw [h2, h3, h4]
  decide

/-- Small-index failure of strict log-concavity for $d = 2$ at $n = 2$:
$p_2(2)^2 = 1 < \frac{5}{4} = p_2(1)\, p_2(3)\left(1 + \frac{1}{2^2}\right)$. -/
theorem powPartitionCount_two_not_strictLogConcave_at_two :
    ¬ (((powPartitionCount 2 2 : ℝ) ^ 2) ≥
      ((powPartitionCount 2 1 : ℝ) * (powPartitionCount 2 3 : ℝ)) *
        (1 + 1 / (2 : ℝ) ^ 2)) := by
  obtain ⟨h2, h3, _⟩ := powPartitionCount_two_small_values
  rw [powPartitionCount_one, h2, h3]
  norm_num

/-- Any threshold $N_2$ witnessing `StrictConvexityConjecture` at $d = 2$ must satisfy
$5 \le N_2$ (in particular $0 < N_2$), since convexity already fails at $n = 4$. -/
theorem strictConvexityConjecture_threshold_two_ge_five {N₂ : ℕ}
    (hN : ∀ n ≥ N₂, 2 ≤ n →
      (2 * (powPartitionCount 2 n : ℝ)) ≤
        ((powPartitionCount 2 (n - 1) : ℝ) + (powPartitionCount 2 (n + 1) : ℝ)) *
          (1 - 1 / (n : ℝ) ^ 2)) :
    5 ≤ N₂ := by
  by_contra! hlt
  have h4 := hN 4 (by omega) (by omega)
  obtain ⟨_, h3, hp4, h5, _⟩ := powPartitionCount_two_small_values
  rw [show 4 - 1 = 3 by decide, show 4 + 1 = 5 by decide, h3, hp4, h5] at h4
  norm_num at h4

/-- Any threshold $M_2$ witnessing `StrictLogConcavityConjecture` at $d = 2$ must satisfy
$4 \le M_2$ (in particular $0 < M_2$), since log-concavity already fails at $n = 3$. -/
theorem strictLogConcavityConjecture_threshold_two_ge_four {M₂ : ℕ}
    (hM : ∀ n ≥ M₂, 2 ≤ n →
      ((powPartitionCount 2 n : ℝ) ^ 2) ≥
        ((powPartitionCount 2 (n - 1) : ℝ) * (powPartitionCount 2 (n + 1) : ℝ)) *
          (1 + 1 / (n : ℝ) ^ 2)) :
    4 ≤ M₂ := by
  by_contra! hlt
  have h3 := hM 3 (by omega) (by omega)
  obtain ⟨h2, hp3, h4, _⟩ := powPartitionCount_two_small_values
  rw [show 3 - 1 = 2 by decide, show 3 + 1 = 4 by decide, h2, hp3, h4] at h3
  norm_num at h3

end Papers.arxiv_2102_05355

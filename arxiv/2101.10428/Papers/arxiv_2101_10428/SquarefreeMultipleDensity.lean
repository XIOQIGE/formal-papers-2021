module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonathan L. Merzel, "A Linear Division-Based Recursion with Number Theoretic Applications",
arXiv:2101.10428 (v1, 2021-01-25), https://arxiv.org/abs/2101.10428. Original paper copyright (c)
2021 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Squarefree
public import Papers.arxiv_2101_10428.NaturalDensityAndOddDivisibility

import PaperLib.NumberTheory.Farey.TotientAsymptotics
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_10428.DivisionRecursion

/-!
# Natural Density of Squarefree Multiples and Ron Brown's Theorem

Formalizes Section 2 Application 2 of Jonathan L. Merzel, *A Linear Division-Based Recursion with
Number Theoretic Applications* (`arXiv:2101.10428v1`), together with an unconditional proof under
standard Lean axioms that the natural density of squarefree positive integers is $6 / \pi^2$:

- **Application 2 (Squarefree multiples and Ron Brown's theorem)**: for a prime $p \nmid t$,
  $F(\lfloor N / p \rfloor) = G(\lfloor N / p \rfloor) + G(N)$, where $F$ and $G$ count squarefree
  multiples of $t$ and $pt$. Hence if squarefree multiples of $t$ have natural density $D$, then
  squarefree multiples of $pt$ have natural density $D / (p + 1)$. Combining this with the
  unconditional $6 / \pi^2$ natural density of all squarefree integers gives the natural density
  $\frac{6}{\pi^2} \prod_{i=1}^k \frac{1}{p_i + 1}$ for squarefree multiples of distinct primes
  $p_1, \dots, p_k$, as well as the general coprime $(a, b)$ density formula.

## Main declarations

- `Papers.«arxiv-2101.10428».squarefreeMultipleCount`: counting function for squarefree multiples
  of `t` in `{1, ..., n}`.
- `Papers.«arxiv-2101.10428».squarefreeMultipleCount_div_eq_add`: recursion
  $F(\lfloor N / p \rfloor) = G(\lfloor N / p \rfloor) + G(N)$ for $p \nmid t$.
- `Papers.«arxiv-2101.10428».hasNaturalDensity_squarefree_mul_prime`: density scaling
  $D \mapsto D / (p + 1)$ upon multiplying by a prime $p \nmid t$.
- `Papers.«arxiv-2101.10428».hasNaturalDensity_squarefree`: unconditional $6 / \pi^2$ natural
  density of squarefree positive integers.
- `Papers.«arxiv-2101.10428».hasNaturalDensity_squarefree_dvd_primes`: natural density of
  squarefree integers divisible by a finite set of primes.
- `Papers.«arxiv-2101.10428».hasNaturalDensity_squarefree_dvd_coprime`: general form of Ron
  Brown's theorem for coprime squarefree positive integers `a` and `b`.

## Source correspondence

- Section 2 Application 2 (`main.tex` lines 204–221):
  `Papers.«arxiv-2101.10428».squarefreeMultipleCount_div_eq_add`,
  `Papers.«arxiv-2101.10428».hasNaturalDensity_squarefree_mul_prime`,
  `Papers.«arxiv-2101.10428».hasNaturalDensity_squarefree`,
  `Papers.«arxiv-2101.10428».hasNaturalDensity_squarefree_dvd_primes`,
  `Papers.«arxiv-2101.10428».hasNaturalDensity_squarefree_dvd_coprime`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_10428

open Filter

open scoped Topology ArithmeticFunction.Moebius

/-! ### Application 2: Squarefree Numbers Divisible by Given Primes (Brown's Theorem) -/

/-- Counting function for squarefree integers `1 ≤ r ≤ n` divisible by `t`. -/
def squarefreeMultipleCount (t n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun r ↦ Squarefree r ∧ t ∣ r)).card

/-- Definitional unfolding of `Papers.«arxiv-2101.10428».squarefreeMultipleCount`. -/
lemma squarefreeMultipleCount_def (t n : ℕ) :
    squarefreeMultipleCount t n =
      ((Finset.Icc 1 n).filter (fun r ↦ Squarefree r ∧ t ∣ r)).card := by
  rw [squarefreeMultipleCount]

/-- `squarefreeMultipleCount t 0 = 0`. -/
@[simp]
theorem squarefreeMultipleCount_zero (t : ℕ) : squarefreeMultipleCount t 0 = 0 := by
  simp [squarefreeMultipleCount]

/-- Counting identity `F(⌊N / p⌋) = G(⌊N / p⌋) + G(N)`, where `p` is a prime not dividing `t`,
`F(n)` counts squarefree multiples of `t` up to `n`, and `G(n)` counts squarefree multiples of
`p * t` up to `n`. -/
theorem squarefreeMultipleCount_div_eq_add {t p : ℕ} (hp : p.Prime) (hpt : ¬ p ∣ t) (N : ℕ) :
    squarefreeMultipleCount t (N / p) =
      squarefreeMultipleCount (p * t) (N / p) + squarefreeMultipleCount (p * t) N := by
  have hcop : p.Coprime t := hp.coprime_iff_not_dvd.mpr hpt
  let Fset := (Finset.Icc 1 (N / p)).filter (fun r ↦ Squarefree r ∧ t ∣ r)
  let Gdiv := Fset.filter (fun r ↦ p ∣ r)
  let Gnot := Fset.filter (fun r ↦ ¬ p ∣ r)
  have hpart : Fset.card = Gdiv.card + Gnot.card :=
    (Fset.card_filter_add_card_filter_not (fun r ↦ p ∣ r)).symm
  have hGdiv : Gdiv = (Finset.Icc 1 (N / p)).filter (fun r ↦ Squarefree r ∧ p * t ∣ r) := by
    ext r
    simp only [Gdiv, Fset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hr_icc, hsf, htr⟩, hpr⟩
      exact ⟨hr_icc, hsf, hcop.mul_dvd_of_dvd_of_dvd hpr htr⟩
    · rintro ⟨hr_icc, hsf, hptr⟩
      exact ⟨⟨hr_icc, hsf, dvd_trans (dvd_mul_left t p) hptr⟩,
        dvd_trans (dvd_mul_right p t) hptr⟩
  have hGnot : Gnot.card = squarefreeMultipleCount (p * t) N := by
    refine Finset.card_bij (fun r _ ↦ p * r) ?_ ?_ ?_
    · intro r hr
      simp only [Gnot, Fset, Finset.mem_filter, Finset.mem_Icc] at hr
      obtain ⟨⟨⟨hr1, hrN⟩, hsf, htr⟩, hnpr⟩ := hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · exact Nat.mul_pos hp.pos hr1
      · exact le_trans (Nat.mul_le_mul_left p hrN) (Nat.mul_div_le N p)
      · rw [Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hnpr)]
        exact ⟨hp.squarefree, hsf⟩
      · exact Nat.mul_dvd_mul_left p htr
    · intro r₁ _ r₂ _ heq
      exact mul_left_cancel₀ hp.ne_zero heq
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hnN⟩, hsf, hptr⟩ := hn
      obtain ⟨r, rfl⟩ : p ∣ n := dvd_trans (dvd_mul_right p t) hptr
      have htr : t ∣ r := (Nat.mul_dvd_mul_iff_left hp.pos).mp hptr
      have hsf_r : Squarefree r := hsf.of_mul_right
      have hnpr : ¬ p ∣ r := by
        intro hpr
        have hpsq : p * p ∣ p * r := Nat.mul_dvd_mul_left p hpr
        exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hpsq))
      refine ⟨r, ?_, rfl⟩
      simp only [Gnot, Fset, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨?_, ?_⟩, hsf_r, htr⟩, hnpr⟩
      · by_contra hr0
        have hrz : r = 0 := by omega
        rw [hrz, mul_zero] at hn1
        omega
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rwa [mul_comm])
  change Fset.card = squarefreeMultipleCount (p * t) (N / p) + squarefreeMultipleCount (p * t) N
  rw [hpart, hGdiv, hGnot]
  rfl

/-- If `p` is a prime not dividing `t` and the set of squarefree multiples of `t` has natural
density `D`, then the set of squarefree multiples of `p * t` has natural density
`D / (p + 1)`. -/
theorem hasNaturalDensity_squarefree_mul_prime {t p : ℕ} (hp : p.Prime) (hpt : ¬ p ∣ t)
    {D : ℝ} (hD : HasNaturalDensity {r : ℕ | Squarefree r ∧ t ∣ r} D) :
    HasNaturalDensity {r : ℕ | Squarefree r ∧ (p * t) ∣ r} (D / ((p : ℝ) + 1)) := by
  have hF : Tendsto (fun N : ℕ ↦ (squarefreeMultipleCount t N : ℝ) / (N : ℝ)) atTop (𝓝 D) :=
    (hasNaturalDensity_iff_tendsto_filter_card _ D).mp hD
  have hrec : ∀ N : ℕ, (squarefreeMultipleCount (p * t) N : ℝ) =
      1 * (squarefreeMultipleCount t (N / p) : ℝ) +
        (-1 : ℝ) * (squarefreeMultipleCount (p * t) (N / p) : ℝ) := by
    intro N
    have hnat := squarefreeMultipleCount_div_eq_add hp hpt N
    have hreal := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at hreal
    linarith
  have hβ : |(-1 : ℝ)| < (p : ℝ) := by
    rw [abs_neg, abs_one]
    exact_mod_cast hp.one_lt
  have hG := tendsto_div_self_of_linearDivisionRecursion_real hp.one_lt hF hβ hrec
    (by simp) (by simp)
  rw [mul_one, sub_neg_eq_add] at hG
  exact (hasNaturalDensity_iff_tendsto_filter_card _ (D / ((p : ℝ) + 1))).mpr hG

private lemma sq_dvd_iff_dvd_of_sq_mul_squarefree {b a n d : ℕ} (hn : 0 < n)
    (hba : b ^ 2 * a = n) (hsf : Squarefree a) : d ^ 2 ∣ n ↔ d ∣ b := by
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul] at hba
    omega
  have ha0 : a ≠ 0 := hsf.ne_zero
  constructor
  · intro hd
    rcases eq_or_ne d 0 with rfl | hd0
    · rw [zero_pow (by decide : 2 ≠ 0), zero_dvd_iff] at hd
      omega
    refine (Nat.factorization_le_iff_dvd hd0 hb0).mp fun p ↦ ?_
    by_cases hp : p.Prime
    · have hd2 : (d ^ 2).factorization p ≤ n.factorization p :=
        (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0) hn.ne').mpr hd p
      rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← hba,
        Nat.factorization_mul (pow_ne_zero 2 hb0) ha0, Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hd2
      have ha1 : a.factorization p ≤ 1 := hsf.natFactorization_le_one p
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro hdb
    exact dvd_trans (pow_dvd_pow_of_dvd hdb 2) ⟨a, hba.symm⟩

private lemma card_squarefree_Icc_eq_sum_moebius (N : ℕ) :
    (((Finset.Icc 1 N).filter Squarefree).card : ℤ) =
      ∑ d ∈ Finset.Icc 1 (Nat.sqrt N), (μ d : ℤ) * ((N / d ^ 2 : ℕ) : ℤ) := by
  let M := Nat.sqrt N
  have hswap : ∑ d ∈ Finset.Icc 1 M, (μ d : ℤ) * ((N / d ^ 2 : ℕ) : ℤ) =
      ∑ d ∈ Finset.Icc 1 M,
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ 2 ∣ n), (μ d : ℤ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hcard : ((Finset.Icc 1 N).filter (fun n ↦ d ^ 2 ∣ n)).card = N / d ^ 2 := by
      have hcard_icc : (Finset.Icc 1 (N / d ^ 2)).card = N / d ^ 2 := by simp
      rw [← hcard_icc]
      refine Finset.card_bij (fun n _ ↦ n / d ^ 2) ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        obtain ⟨⟨hn1, hnN⟩, hdvd⟩ := hn
        exact ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdvd) (pow_pos hd1 2), Nat.div_le_div_right hnN⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_filter] at hn₁ hn₂
        have h1 : d ^ 2 * (n₁ / d ^ 2) = n₁ := Nat.mul_div_cancel' hn₁.2
        have h2 : d ^ 2 * (n₂ / d ^ 2) = n₂ := Nat.mul_div_cancel' hn₂.2
        rw [← h1, ← h2, heq]
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        refine ⟨d ^ 2 * k, ?_, Nat.mul_div_cancel_left k (pow_pos hd1 2)⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos (pow_pos hd1 2) hk.1,
          le_trans (Nat.mul_le_mul_left (d ^ 2) hk.2) (Nat.mul_div_le N (d ^ 2))⟩,
          dvd_mul_right _ _⟩
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
  have hcomm : ∑ d ∈ Finset.Icc 1 M,
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ 2 ∣ n), (μ d : ℤ) =
      ∑ n ∈ Finset.Icc 1 N,
        ∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ d ^ 2 ∣ n), (μ d : ℤ) := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap, hcomm]
  have hinner : ∑ n ∈ Finset.Icc 1 N,
        ∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ d ^ 2 ∣ n), (μ d : ℤ) =
      ∑ n ∈ Finset.Icc 1 N, if Squarefree n then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    obtain ⟨b, a, hba, hsf⟩ := _root_.exists_sq_mul_squarefree n
    have hb_pos : 0 < b := by
      by_contra h0
      have hbz : b = 0 := by omega
      rw [hbz, zero_pow (by decide : 2 ≠ 0), zero_mul] at hba
      omega
    have hb_le : b ≤ M := by
      rw [Nat.le_sqrt]
      calc b * b = b ^ 2 := (sq b).symm
        _ ≤ b ^ 2 * a := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hsf.ne_zero)
        _ = n := hba
        _ ≤ N := hnN
    have hfilt : (Finset.Icc 1 M).filter (fun d ↦ d ^ 2 ∣ n) = b.divisors := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, ne_eq, hb_pos.ne',
        not_false_eq_true, and_true]
      constructor
      · rintro ⟨_, hdvd⟩
        exact (sq_dvd_iff_dvd_of_sq_mul_squarefree hn1 hba hsf).mp hdvd
      · intro hdb
        refine ⟨⟨Nat.pos_of_dvd_of_pos hdb hb_pos, le_trans (Nat.le_of_dvd hb_pos hdb) hb_le⟩,
          (sq_dvd_iff_dvd_of_sq_mul_squarefree hn1 hba hsf).mpr hdb⟩
    rw [hfilt]
    have hmob' : ∑ d ∈ b.divisors, (μ d : ℤ) = if b = 1 then 1 else 0 := by
      have hm := congrArg (fun f : ArithmeticFunction ℤ ↦ f b)
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply] at hm
      simpa [ArithmeticFunction.one_apply] using hm
    have hsf_iff : b = 1 ↔ Squarefree n := by
      constructor
      · rintro rfl
        simpa [← hba] using hsf
      · intro hsn
        by_contra hb1
        exact hb1 (Nat.isUnit_iff.mp (hsn b ⟨a, by rw [← hba, sq, mul_assoc]⟩))
    simp_rw [hmob', hsf_iff]
  rw [hinner]
  simp [Finset.sum_boole]

/-- **Unconditional squarefree natural density**: the natural density of the set of squarefree
positive integers is `6 / π²`. -/
theorem hasNaturalDensity_squarefree :
    HasNaturalDensity {r : ℕ | Squarefree r} (6 / Real.pi ^ 2) := by
  rw [hasNaturalDensity_iff_tendsto_filter_card]
  have herr_tendsto : Tendsto (fun N : ℕ ↦
      ((Nat.sqrt N : ℝ) / (N : ℝ)) + 1 / (Nat.sqrt N : ℝ)) atTop (𝓝 0) := by
    have hsqrt_atTop : Tendsto (fun N : ℕ ↦ (Nat.sqrt N : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨k, hk⟩ := exists_nat_ge b
      refine ⟨k ^ 2, fun N hN ↦
        le_trans hk (Nat.cast_le.mpr (Nat.le_sqrt.mpr (by simpa [sq] using hN)))⟩
    have h1 : Tendsto (fun N : ℕ ↦ (Nat.sqrt N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_)
        (tendsto_inv_atTop_zero.comp hsqrt_atTop)
      rcases eq_or_ne N 0 with rfl | hN
      · simp
      · have hsq_le : (Nat.sqrt N : ℝ) ^ 2 ≤ (N : ℝ) := by
          exact_mod_cast (by simpa [sq] using Nat.sqrt_le N)
        have hsqrt_pos : (0 : ℝ) < (Nat.sqrt N : ℝ) :=
          Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hN))
        calc (Nat.sqrt N : ℝ) / (N : ℝ)
            ≤ (Nat.sqrt N : ℝ) / (Nat.sqrt N : ℝ) ^ 2 :=
              div_le_div_of_nonneg_left hsqrt_pos.le (sq_pos_of_pos hsqrt_pos) hsq_le
          _ = (Nat.sqrt N : ℝ)⁻¹ := by
              rw [sq, div_mul_cancel_left₀ hsqrt_pos.ne']
    have h2 : Tendsto (fun N : ℕ ↦ 1 / (Nat.sqrt N : ℝ)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hsqrt_atTop
    simpa only [add_zero] using h1.add h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr_tendsto
  filter_upwards [eventually_ge_atTop 1] with N hN
  set M := Nat.sqrt N
  have hM1 : 1 ≤ M := Nat.sqrt_pos.mpr hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcast : (((Finset.Icc 1 N).filter Squarefree).card : ℝ) =
      ∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) := by
    have hz := congrArg (Int.cast (R := ℝ)) (card_squarefree_Icc_eq_sum_moebius N)
    push_cast at hz
    exact hz
  have hsplit : (((Finset.Icc 1 N).filter Squarefree).card : ℝ) / (N : ℝ) - 6 / Real.pi ^ 2 =
      (∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2)) /
        (N : ℝ) +
        (∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2) := by
    rw [hcast]
    have hsum_eq : ∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) * ((N / d ^ 2 : ℕ) : ℝ) =
        (∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2)) +
          (N : ℝ) * ∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) / (d : ℝ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hsum_eq, add_div, mul_div_cancel_left₀ _ hNpos.ne']
    ring
  rw [Real.norm_eq_abs, hsplit]
  refine (abs_add_le _ _).trans (_root_.add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hNpos]
    refine div_le_div_of_nonneg_right ?_ hNpos.le
    calc |∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2)|
        ≤ ∑ d ∈ Finset.Icc 1 M, |(μ d : ℝ) * (((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 M, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hfl : N / d ^ 2 = ⌊(N : ℝ) / (d : ℝ) ^ 2⌋₊ := by
            have h := Nat.floor_div_natCast (K := ℝ) (N : ℝ) (d ^ 2)
            rw [Nat.floor_natCast] at h
            exact_mod_cast h.symm
          have herr_fl : |((N / d ^ 2 : ℕ) : ℝ) - (N : ℝ) / (d : ℝ) ^ 2| ≤ 1 := by
            rw [hfl, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity)))]
            linarith [Nat.lt_floor_add_one ((N : ℝ) / (d : ℝ) ^ 2)]
          rw [abs_mul]
          exact (mul_le_mul hmu herr_fl (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ = (M : ℝ) := by simp
  · exact ArithmeticFunction.abs_sum_Icc_moebius_div_sq_sub_le hM1

private lemma prod_dvd_iff_forall_prime_dvd {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {r : ℕ} :
    (∏ p ∈ Q, p) ∣ r ↔ ∀ p ∈ Q, p ∣ r := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q hpQ ih =>
    have hp : p.Prime := hQ p (Finset.mem_insert_self p Q)
    have hQ' : ∀ q ∈ Q, q.Prime := fun q hq ↦ hQ q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ Q, q) := by
      refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      obtain ⟨q, hqQ, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
      exact hpQ (((hQ' q hqQ).dvd_iff_eq hp.ne_one).mp hpq ▸ hqQ)
    rw [Finset.prod_insert hpQ]
    constructor
    · intro hdvd q hq
      rcases Finset.mem_insert.mp hq with rfl | hqQ
      · exact dvd_trans (dvd_mul_right _ _) hdvd
      · exact (ih hQ').mp (dvd_trans (dvd_mul_left _ _) hdvd) q hqQ
    · intro hall
      exact hcop.mul_dvd_of_dvd_of_dvd (hall p (Finset.mem_insert_self p Q))
        ((ih hQ').mpr fun q hqQ ↦ hall q (Finset.mem_insert_of_mem hqQ))

/-- For any finite set `P` of primes, the natural density of squarefree numbers divisible by every
prime in `P` is `(6 / π²) * ∏ p ∈ P, 1 / (p + 1)`. -/
theorem hasNaturalDensity_squarefree_dvd_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    HasNaturalDensity {r : ℕ | Squarefree r ∧ ∀ p ∈ P, p ∣ r}
      (6 / Real.pi ^ 2 * ∏ p ∈ P, (1 / ((p : ℝ) + 1))) := by
  classical
  have hprod : ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) →
      HasNaturalDensity {r : ℕ | Squarefree r ∧ (∏ p ∈ Q, p) ∣ r}
        (6 / Real.pi ^ 2 * ∏ p ∈ Q, (1 / ((p : ℝ) + 1))) := by
    intro Q
    induction Q using Finset.induction_on with
    | empty =>
      intro _
      simpa using hasNaturalDensity_squarefree
    | @insert p Q hpQ ih =>
      intro hPQ
      have hp : p.Prime := hPQ p (Finset.mem_insert_self p Q)
      have hQ : ∀ q ∈ Q, q.Prime := fun q hq ↦ hPQ q (Finset.mem_insert_of_mem hq)
      have hp_not_dvd : ¬ p ∣ ∏ q ∈ Q, q := by
        intro hdvd
        obtain ⟨q, hqQ, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
        have hq : q.Prime := hQ q hqQ
        exact hpQ (((hq.dvd_iff_eq hp.ne_one).mp hpq).symm ▸ hqQ)
      have ih_res := hasNaturalDensity_squarefree_mul_prime hp hp_not_dvd (ih hQ)
      have hdens_eq :
          (6 / Real.pi ^ 2 * ∏ q ∈ Q, (1 / ((q : ℝ) + 1))) / ((p : ℝ) + 1) =
            6 / Real.pi ^ 2 * ∏ q ∈ insert p Q, (1 / ((q : ℝ) + 1)) := by
        rw [Finset.prod_insert hpQ]
        ring
      rw [Finset.prod_insert hpQ, ← hdens_eq]
      exact ih_res
  have hset : {r : ℕ | Squarefree r ∧ ∀ p ∈ P, p ∣ r} =
      {r : ℕ | Squarefree r ∧ (∏ p ∈ P, p) ∣ r} := by
    ext r
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _
    exact (prod_dvd_iff_forall_prime_dvd hP).symm
  rw [hset]
  exact hprod P hP

private lemma squarefree_coprime_insert_rec {a q : ℕ} {Q : Finset ℕ} (hq : q.Prime)
    (hqQ : q ∉ Q) (hQ : ∀ p ∈ Q, p.Prime) (hqa : ¬ q ∣ a) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun r ↦ Squarefree r ∧ a ∣ r ∧ ∀ p ∈ insert q Q, ¬ p ∣ r)).card +
      ((Finset.Icc 1 (N / q)).filter
        (fun r ↦ Squarefree r ∧ a ∣ r ∧ ∀ p ∈ insert q Q, ¬ p ∣ r)).card =
      ((Finset.Icc 1 N).filter (fun r ↦ Squarefree r ∧ a ∣ r ∧ ∀ p ∈ Q, ¬ p ∣ r)).card := by
  classical
  let S_Q := (Finset.Icc 1 N).filter (fun r ↦ Squarefree r ∧ a ∣ r ∧ ∀ p ∈ Q, ¬ p ∣ r)
  have hpart := S_Q.card_filter_add_card_filter_not (fun r ↦ ¬ q ∣ r)
  have h1 : S_Q.filter (fun r ↦ ¬ q ∣ r) =
      (Finset.Icc 1 N).filter
        (fun r ↦ Squarefree r ∧ a ∣ r ∧ ∀ p ∈ insert q Q, ¬ p ∣ r) := by
    ext r
    simp only [S_Q, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    aesop
  have h2 : (S_Q.filter (fun r ↦ ¬¬ q ∣ r)).card =
      ((Finset.Icc 1 (N / q)).filter
        (fun r ↦ Squarefree r ∧ a ∣ r ∧ ∀ p ∈ insert q Q, ¬ p ∣ r)).card := by
    refine Finset.card_bij (fun r _ ↦ r / q) ?_ ?_ ?_
    · intro r hr
      simp only [S_Q, Finset.mem_filter, Finset.mem_Icc, not_not] at hr
      obtain ⟨⟨⟨hr1, hrN⟩, hsf, har, hQr⟩, hqr⟩ := hr
      obtain ⟨s, rfl⟩ := hqr
      rw [Nat.mul_div_cancel_left s hq.pos]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hsf.of_mul_right, ?_, ?_⟩
      · by_contra hs0
        have hsz : s = 0 := by omega
        rw [hsz, mul_zero] at hr1
        omega
      · exact (Nat.le_div_iff_mul_le hq.pos).mpr (by rwa [mul_comm])
      · exact (hq.coprime_iff_not_dvd.mpr hqa).symm.dvd_of_dvd_mul_left har
      · intro p hp
        rcases Finset.mem_insert.mp hp with hpq | hpQ
        · intro hps
          rw [hpq] at hps
          exact hq.ne_one (Nat.isUnit_iff.mp (hsf q (Nat.mul_dvd_mul_left q hps)))
        · intro hps
          exact hQr p hpQ (dvd_trans hps (dvd_mul_left s q))
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_filter, not_not] at hr₁ hr₂
      rw [← Nat.mul_div_cancel' hr₁.2, ← Nat.mul_div_cancel' hr₂.2, heq]
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs
      obtain ⟨⟨hs1, hsN⟩, hsf, has, hQins⟩ := hs
      have hnqs : ¬ q ∣ s := hQins q (Finset.mem_insert_self q Q)
      refine ⟨q * s, ?_, Nat.mul_div_cancel_left s hq.pos⟩
      simp only [S_Q, Finset.mem_filter, Finset.mem_Icc, not_not]
      refine ⟨⟨⟨Nat.mul_pos hq.pos hs1,
        le_trans (Nat.mul_le_mul_left q hsN) (Nat.mul_div_le N q)⟩,
        (Nat.squarefree_mul (hq.coprime_iff_not_dvd.mpr hnqs)).mpr ⟨hq.squarefree, hsf⟩,
        dvd_trans has (dvd_mul_left s q), ?_⟩, dvd_mul_right q s⟩
      intro p hpQ hqsp
      have hp_prime := hQ p hpQ
      rcases hp_prime.dvd_mul.mp hqsp with hpq | hps
      · exact hqQ (((hq.dvd_iff_eq hp_prime.ne_one).mp hpq) ▸ hpQ)
      · exact hQins p (Finset.mem_insert_of_mem hpQ) hps
  rw [h1, h2] at hpart
  exact hpart

private lemma hasNaturalDensity_squarefree_dvd_not_dvd {a : ℕ} (ha : Squarefree a)
    (Q : Finset ℕ) (hQp : ∀ q ∈ Q, q.Prime) (hQa : ∀ q ∈ Q, ¬ q ∣ a) :
    HasNaturalDensity {r : ℕ | Squarefree r ∧ a ∣ r ∧ ∀ q ∈ Q, ¬ q ∣ r}
      (6 / Real.pi ^ 2 *
        (∏ p ∈ a.primeFactors, (1 / ((p : ℝ) + 1))) *
        (∏ q ∈ Q, ((q : ℝ) / ((q : ℝ) + 1)))) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    have ha_eq : {r : ℕ | Squarefree r ∧ a ∣ r ∧ ∀ q ∈ (∅ : Finset ℕ), ¬ q ∣ r} =
        {r : ℕ | Squarefree r ∧ ∀ p ∈ a.primeFactors, p ∣ r} := by
      ext r
      simp only [Finset.notMem_empty, false_implies, implies_true, and_true,
        Set.mem_ofPred_eq, and_congr_right_iff]
      intro _
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree ha]
      exact prod_dvd_iff_forall_prime_dvd fun p hp ↦ Nat.prime_of_mem_primeFactors hp
    rw [ha_eq]
    simpa using hasNaturalDensity_squarefree_dvd_primes a.primeFactors
      (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
  | @insert q Q hqQ ih =>
    have hq : q.Prime := hQp q (Finset.mem_insert_self q Q)
    have hQ' : ∀ p ∈ Q, p.Prime := fun p hp ↦ hQp p (Finset.mem_insert_of_mem hp)
    have hQa' : ∀ p ∈ Q, ¬ p ∣ a := fun p hp ↦ hQa p (Finset.mem_insert_of_mem hp)
    have hqa : ¬ q ∣ a := hQa q (Finset.mem_insert_self q Q)
    let C_Q : ℕ → ℕ := fun N ↦
      ((Finset.Icc 1 N).filter (fun r ↦ Squarefree r ∧ a ∣ r ∧ ∀ p ∈ Q, ¬ p ∣ r)).card
    let C_ins : ℕ → ℕ := fun N ↦
      ((Finset.Icc 1 N).filter (fun r ↦ Squarefree r ∧ a ∣ r ∧ ∀ p ∈ insert q Q, ¬ p ∣ r)).card
    have hrec_nat : ∀ N : ℕ, C_ins N + C_ins (N / q) = C_Q N :=
      squarefree_coprime_insert_rec hq hqQ hQ' hqa
    let G' : ℕ → ℕ := fun N ↦ C_Q N - C_ins N
    have hG'_le : ∀ N : ℕ, C_ins N ≤ C_Q N := fun N ↦ by have h := hrec_nat N; omega
    have hG'_eq : ∀ N : ℕ, G' N = C_ins (N / q) := fun N ↦ by
      have h := hrec_nat N; dsimp only [G']; omega
    have hG'_rec : ∀ N : ℕ, (G' N : ℝ) =
        1 * (C_Q (N / q) : ℝ) + (-1 : ℝ) * (G' (N / q) : ℝ) := fun N ↦ by
      have hnat : G' N + G' (N / q) = C_Q (N / q) := by
        have h1 := hG'_eq N; have h2 := hrec_nat (N / q); have h3 := hG'_eq (N / q); omega
      have hreal := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at hreal
      linarith
    have hCQ_tendsto : Tendsto (fun N : ℕ ↦ (C_Q N : ℝ) / (N : ℝ)) atTop
        (𝓝 (6 / Real.pi ^ 2 * (∏ p ∈ a.primeFactors, (1 / ((p : ℝ) + 1))) *
          (∏ p ∈ Q, ((p : ℝ) / ((p : ℝ) + 1))))) :=
      (hasNaturalDensity_iff_tendsto_filter_card _ _).mp (ih hQ' hQa')
    have hβ : |(-1 : ℝ)| < (q : ℝ) := by rw [abs_neg, abs_one]; exact_mod_cast hq.one_lt
    have hG'_tendsto := tendsto_div_self_of_linearDivisionRecursion_real hq.one_lt hCQ_tendsto hβ
      hG'_rec (by simp [C_Q]) (by simp [G', C_Q])
    rw [mul_one, sub_neg_eq_add] at hG'_tendsto
    have hCins_tendsto : Tendsto (fun N : ℕ ↦ (C_ins N : ℝ) / (N : ℝ)) atTop
        (𝓝 (6 / Real.pi ^ 2 * (∏ p ∈ a.primeFactors, (1 / ((p : ℝ) + 1))) *
          (∏ p ∈ insert q Q, ((p : ℝ) / ((p : ℝ) + 1))))) := by
      have hsub : ∀ N : ℕ, (C_ins N : ℝ) / (N : ℝ) =
          (C_Q N : ℝ) / (N : ℝ) - (G' N : ℝ) / (N : ℝ) := fun N ↦ by
        have hnat : C_ins N = C_Q N - G' N := by have hle := hG'_le N; dsimp only [G']; omega
        have hr := congrArg (Nat.cast (R := ℝ)) hnat
        rw [Nat.cast_sub (by dsimp only [G']; omega)] at hr
        rw [hr, sub_div]
      simp_rw [hsub]
      have hlim := hCQ_tendsto.sub hG'_tendsto
      have hlim_eq :
          6 / Real.pi ^ 2 * (∏ p ∈ a.primeFactors, 1 / ((p : ℝ) + 1)) *
              (∏ p ∈ Q, (p : ℝ) / ((p : ℝ) + 1)) -
            6 / Real.pi ^ 2 * (∏ p ∈ a.primeFactors, 1 / ((p : ℝ) + 1)) *
              (∏ p ∈ Q, (p : ℝ) / ((p : ℝ) + 1)) / ((q : ℝ) + 1) =
            6 / Real.pi ^ 2 * (∏ p ∈ a.primeFactors, 1 / ((p : ℝ) + 1)) *
              (∏ p ∈ insert q Q, (p : ℝ) / ((p : ℝ) + 1)) := by
        rw [Finset.prod_insert hqQ]
        have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hq1]
        ring
      rwa [hlim_eq] at hlim
    exact (hasNaturalDensity_iff_tendsto_filter_card _ _).mpr hCins_tendsto

/-- General form of Ron Brown's theorem: for coprime squarefree positive integers `a` and `b`,
the natural density of squarefree numbers divisible by `a` and coprime to `b` is
`(6 / π²) * (∏ p ∈ a.primeFactors, 1 / (p + 1)) * ∏ q ∈ b.primeFactors, q / (q + 1)`. -/
theorem hasNaturalDensity_squarefree_dvd_coprime {a b : ℕ}
    (ha : Squarefree a) (hb : Squarefree b) (hab : a.Coprime b) :
    HasNaturalDensity {r : ℕ | Squarefree r ∧ a ∣ r ∧ Nat.Coprime b r}
      (6 / Real.pi ^ 2 *
        (∏ p ∈ a.primeFactors, (1 / ((p : ℝ) + 1))) *
        (∏ q ∈ b.primeFactors, ((q : ℝ) / ((q : ℝ) + 1)))) := by
  have hQ_prime : ∀ q ∈ b.primeFactors, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  have hQ_not_dvd : ∀ q ∈ b.primeFactors, ¬ q ∣ a := by
    intro q hq hqa
    have hqb := Nat.dvd_of_mem_primeFactors hq
    exact (Nat.prime_of_mem_primeFactors hq).ne_one
      (Nat.dvd_one.mp (hab.symm ▸ Nat.dvd_gcd hqb hqa))
  have hres := hasNaturalDensity_squarefree_dvd_not_dvd ha b.primeFactors hQ_prime hQ_not_dvd
  have hset : {r : ℕ | Squarefree r ∧ a ∣ r ∧ Nat.Coprime b r} =
      {r : ℕ | Squarefree r ∧ a ∣ r ∧ ∀ q ∈ b.primeFactors, ¬ q ∣ r} := by
    ext r
    simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    intro _ _
    constructor
    · intro hbr q hq hqr
      exact (Nat.prime_of_mem_primeFactors hq).ne_one
        (Nat.dvd_one.mp (hbr ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hqr))
    · intro hforall
      rw [← Nat.prod_primeFactors_of_squarefree hb]
      exact Nat.Coprime.prod_left fun q hq ↦
        (Nat.prime_of_mem_primeFactors hq).coprime_iff_not_dvd.mpr (hforall q hq)
  rw [hset]
  exact hres

end Papers.arxiv_2101_10428

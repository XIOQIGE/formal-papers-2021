module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonathan L. Merzel, "A Linear Division-Based Recursion with Number Theoretic Applications",
arXiv:2101.10428 (v1, 2021-01-25), https://arxiv.org/abs/2101.10428. Original paper copyright (c)
2021 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient

import PaperLib.NumberTheory.Farey.TotientAsymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_10428.DivisionRecursion

/-!
# Euler Totient Averages over Multiples of an Integer

Formalizes Section 3 of Jonathan L. Merzel, *A Linear Division-Based Recursion with Number Theoretic
Applications* (`arXiv:2101.10428v1`):

- **Classical Erdős–Shapiro theorem (`main.tex` lines 226–228)**: derived from the quantitative
  weighted totient bound `Nat.abs_sum_totient_div_Ioc_sub_le` in
  `PaperLib.NumberTheory.Farey.TotientAsymptotics`, showing
  $\lim_{N \to \infty} \frac{1}{N} \sum_{n=1}^N \frac{\varphi(n)}{n} = \frac{6}{\pi^2}$.
- **Prime-power divisor decomposition and Section 3 Claim (`main.tex` lines 260–322)**: for a prime
  $p \nmid t$ and $j \ge 1$,
  $$\sum_{p^j t \mid n \le N} \frac{\varphi(n)}{n}
    = \frac{p - 1}{p} \sum_{t \mid i \le \lfloor N / p^j \rfloor} \frac{\varphi(i)}{i}
      + \frac{1}{p} \sum_{pt \mid i \le \lfloor N / p^j \rfloor} \frac{\varphi(i)}{i}.$$
  Applying `Papers.«arxiv-2101.10428».tendsto_div_self_of_linearDivisionRecursion_real` at $j = 1$
  yields the limit $L / (p + 1)$, and substituting into the general decomposition gives
  $L / (p^{j - 1} (p + 1))$.
- **Section 3 Proposition (`main.tex` lines 233–241)**: for every positive integer $m$ with
  distinct prime divisors $p_1, \dots, p_k$,
  $$\lim_{N \to \infty} \frac{1}{N} \sum_{m \mid n \le N} \frac{\varphi(n)}{n}
    = \frac{6}{\pi^2 m} \prod_{j=1}^k \frac{p_j}{1 + p_j},$$
  together with the exact limiting values for the paper's numerical test cases $m = 5$, $m = 200$,
  and $m = 12348$.

## Main declarations

- `Papers.«arxiv-2101.10428».totientDivSum`: $\sum_{t \mid n \le N} \varphi(n) / n$.
- `Papers.«arxiv-2101.10428».tendsto_sum_totient_div_self`: Erdős–Shapiro asymptotic for $t = 1$.
- `Papers.«arxiv-2101.10428».totientDivSum_prime_pow_mul`: decomposition of
  `totientDivSum (p ^ j * t) N`.
- `Papers.«arxiv-2101.10428».tendsto_totientDivSum_mul_prime_pow`: Section 3 Claim.
- `Papers.«arxiv-2101.10428».tendsto_totientDivSum_div`: Section 3 Proposition.
- `Papers.«arxiv-2101.10428».prop_limit_five`, `Papers.«arxiv-2101.10428».prop_limit_200`,
  `Papers.«arxiv-2101.10428».prop_limit_12348`: concrete evaluations for the numerical examples in
  Section 3.
- `Papers.«arxiv-2101.10428».section3_proof_weight_swap_counterexample`: counterexample to the
  swapped $A_1 / A_2$ weights in `main.tex` lines 301–304.

## Source correspondence

- Section 3 Erdős–Shapiro citation (`main.tex` lines 226–228):
  `Papers.«arxiv-2101.10428».tendsto_sum_totient_div_self`,
  `Papers.«arxiv-2101.10428».tendsto_totientDivSum_one`.
- Section 3 Claim (`main.tex` lines 260–322):
  `Papers.«arxiv-2101.10428».totientDivSum_prime_pow_mul`,
  `Papers.«arxiv-2101.10428».tendsto_totientDivSum_mul_prime_pow`.
- Section 3 Proposition (`main.tex` lines 233–241):
  `Papers.«arxiv-2101.10428».tendsto_totientDivSum_div`.
- Section 3 numerical examples (`main.tex` lines 243–256):
  `Papers.«arxiv-2101.10428».prop_limit_five`, `Papers.«arxiv-2101.10428».prop_limit_200`,
  `Papers.«arxiv-2101.10428».prop_limit_12348`.

## Formalization notes

- In the proof of the Section 3 Claim (`main.tex` lines 301–304), the intermediate display
  applies the weight $\frac{p-1}{p}$ to the sum over $A_1$ (multiples of $p$) and $1$ to $A_2$
  (non-multiples of $p$), reversing the true weights ($1$ on $A_1$ and $\frac{p-1}{p}$ on $A_2$);
  see `Papers.«arxiv-2101.10428».section3_proof_weight_swap_counterexample`, the repaired identity
  `Papers.«arxiv-2101.10428».totientDivSum_prime_pow_mul`, and
  `Papers/arxiv-2101.10428/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_10428

open Filter

open scoped Topology

/-- Weighted Euler-totient sum over multiples of `t` up to `N`:
`totientDivSum t N = ∑_{1 ≤ n ≤ N, t ∣ n} φ(n) / n`. -/
noncomputable def totientDivSum (t N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ t ∣ n), (n.totient : ℝ) / (n : ℝ)

/-- Definitional unfolding of `Papers.«arxiv-2101.10428».totientDivSum`. -/
lemma totientDivSum_def (t N : ℕ) :
    totientDivSum t N =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ t ∣ n), (n.totient : ℝ) / (n : ℝ) := by
  rw [totientDivSum]

/-- `totientDivSum t 0 = 0`. -/
@[simp]
theorem totientDivSum_zero (t : ℕ) : totientDivSum t 0 = 0 := by
  simp [totientDivSum]

/-- `totientDivSum 0 N = 0`. -/
@[simp]
theorem totientDivSum_zero_left (N : ℕ) : totientDivSum 0 N = 0 := by
  simp only [totientDivSum, zero_dvd_iff]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn
  omega

/-- `totientDivSum 1 N` equals the full sum `∑ n ∈ Finset.Icc 1 N, φ(n) / n`. -/
theorem totientDivSum_one (N : ℕ) :
    totientDivSum 1 N = ∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) := by
  simp [totientDivSum]

/-- **Classical Erdős–Shapiro theorem**:
`lim_{N → ∞} (∑_{n=1}^N φ(n) / n) / N = 6 / π²`. -/
theorem tendsto_sum_totient_div_self :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ)) / (N : ℝ))
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hbound : Tendsto (fun N : ℕ ↦
      2 * (Real.log (N : ℝ) / (N : ℝ)) + 3 * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (hlog.const_mul 2).add (hinv.const_mul 3)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsub := Nat.abs_sum_totient_div_Ioc_sub_le hN le_rfl zero_le_one le_rfl
  simp only [zero_mul, Nat.floor_zero, one_mul, Nat.floor_natCast,
    ← Finset.Icc_add_one_left_eq_Ioc, zero_add, sub_zero, mul_one] at hsub
  rw [Real.norm_eq_abs]
  calc |(∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ)) / (N : ℝ) - 6 / Real.pi ^ 2|
      = |∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) - 6 / Real.pi ^ 2 * (N : ℝ)| /
          (N : ℝ) := by
        rw [show (∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ)) / (N : ℝ) - 6 / Real.pi ^ 2 =
            (∑ n ∈ Finset.Icc 1 N, (n.totient : ℝ) / (n : ℝ) - 6 / Real.pi ^ 2 * (N : ℝ)) /
              (N : ℝ) from by field_simp, abs_div, abs_of_pos hNpos]
    _ ≤ (2 * (Real.log (N : ℝ) + 1) + 1) / (N : ℝ) :=
        div_le_div_of_nonneg_right hsub hNpos.le
    _ = 2 * (Real.log (N : ℝ) / (N : ℝ)) + 3 * (N : ℝ)⁻¹ := by
        field_simp
        ring

/-- `totientDivSum 1 N / N → 6 / π²` as `N → ∞`. -/
theorem tendsto_totientDivSum_one :
    Tendsto (fun N : ℕ ↦ totientDivSum 1 N / (N : ℝ)) atTop (𝓝 (6 / Real.pi ^ 2)) := by
  simpa only [totientDivSum_one] using tendsto_sum_totient_div_self

private lemma totient_div_prime_pow_mul_of_dvd {p j i : ℕ} (hp : p.Prime)
    (hpi : p ∣ i) :
    ((p ^ j * i).totient : ℝ) / ((p ^ j * i : ℕ) : ℝ) = (i.totient : ℝ) / (i : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp_dvd : p ∣ p ^ j * i := dvd_mul_of_dvd_right hpi _
    have hmul : p ^ (j + 1) * i = p * (p ^ j * i) := by ring
    rw [hmul, Nat.totient_mul_of_dvd hp_dvd]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast at ih ⊢
    rw [mul_div_mul_left _ _ hp_ne, ih]

private lemma totient_div_prime_pow_mul_of_not_dvd {p j i : ℕ} (hp : p.Prime)
    (hj : 0 < j) (hi : i ≠ 0) (hnpi : ¬ p ∣ i) :
    ((p ^ j * i).totient : ℝ) / ((p ^ j * i : ℕ) : ℝ) =
      (((p : ℝ) - 1) / (p : ℝ)) * ((i.totient : ℝ) / (i : ℝ)) := by
  have hcop : (p ^ j).Coprime i := (hp.coprime_iff_not_dvd.mpr hnpi).pow_left j
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp hj]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
  have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hpj : (p : ℝ) ^ j = (p : ℝ) ^ (j - 1) * (p : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hj]
  push_cast
  rw [hp1, hpj]
  have hpjm1_ne : (p : ℝ) ^ (j - 1) ≠ 0 := pow_ne_zero _ hp_ne
  field_simp [hp_ne, hi_ne, hpjm1_ne]

/-- Exact divisor-splitting identity for `totientDivSum (p ^ j * t) N` (`p` prime, `j ≥ 1`,
`¬ p ∣ t`):
`totientDivSum (p ^ j * t) N = ((p - 1) / p) * totientDivSum t (N / p ^ j) + (1 / p) *
totientDivSum (p * t) (N / p ^ j)`. -/
theorem totientDivSum_prime_pow_mul {p j t : ℕ} (hp : p.Prime) (hj : 0 < j)
    (hpt : ¬ p ∣ t) (N : ℕ) :
    totientDivSum (p ^ j * t) N =
      (((p : ℝ) - 1) / (p : ℝ)) * totientDivSum t (N / p ^ j) +
        (1 / (p : ℝ)) * totientDivSum (p * t) (N / p ^ j) := by
  classical
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have hcop_pt : p.Coprime t := hp.coprime_iff_not_dvd.mpr hpt
  let A := (Finset.Icc 1 (N / p ^ j)).filter (fun i ↦ t ∣ i)
  let A₁ := A.filter (fun i ↦ p ∣ i)
  let A₂ := A.filter (fun i ↦ ¬ p ∣ i)
  have hbij : totientDivSum (p ^ j * t) N =
      ∑ i ∈ A, ((p ^ j * i).totient : ℝ) / ((p ^ j * i : ℕ) : ℝ) := by
    rw [totientDivSum_def]
    refine Finset.sum_bij (fun n _ ↦ n / p ^ j) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hnN⟩, hptn⟩ := hn
      obtain ⟨i, rfl⟩ : p ^ j ∣ n := dvd_trans (dvd_mul_right (p ^ j) t) hptn
      have hti : t ∣ i := (Nat.mul_dvd_mul_iff_left hpj_pos).mp hptn
      rw [Nat.mul_div_cancel_left i hpj_pos]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hti⟩
      · by_contra hi0
        have hiz : i = 0 := by omega
        rw [hiz, mul_zero] at hn1
        omega
      · exact (Nat.le_div_iff_mul_le hpj_pos).mpr (by rwa [mul_comm])
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter] at hn₁ hn₂
      have hd1 : p ^ j ∣ n₁ := dvd_trans (dvd_mul_right (p ^ j) t) hn₁.2
      have hd2 : p ^ j ∣ n₂ := dvd_trans (dvd_mul_right (p ^ j) t) hn₂.2
      rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
    · intro i hi
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hi
      obtain ⟨⟨hi1, hiN⟩, hti⟩ := hi
      refine ⟨p ^ j * i, ?_, Nat.mul_div_cancel_left i hpj_pos⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hpj_pos hi1,
        le_trans (Nat.mul_le_mul_left (p ^ j) hiN) (Nat.mul_div_le N (p ^ j))⟩,
        Nat.mul_dvd_mul_left (p ^ j) hti⟩
    · intro n hn
      simp only [Finset.mem_filter] at hn
      have hd : p ^ j ∣ n := dvd_trans (dvd_mul_right (p ^ j) t) hn.2
      rw [Nat.mul_div_cancel' hd]
  have hsplit_sum :
      ∑ i ∈ A, ((p ^ j * i).totient : ℝ) / ((p ^ j * i : ℕ) : ℝ) =
        (∑ i ∈ A₁, ((p ^ j * i).totient : ℝ) / ((p ^ j * i : ℕ) : ℝ)) +
          (∑ i ∈ A₂, ((p ^ j * i).totient : ℝ) / ((p ^ j * i : ℕ) : ℝ)) := by
    simpa only [A₁, A₂] using (Finset.sum_filter_add_sum_filter_not A (fun i ↦ p ∣ i)
      (fun i ↦ ((p ^ j * i).totient : ℝ) / ((p ^ j * i : ℕ) : ℝ))).symm
  have hA₁_sum :
      ∑ i ∈ A₁, ((p ^ j * i).totient : ℝ) / ((p ^ j * i : ℕ) : ℝ) =
        ∑ i ∈ A₁, (i.totient : ℝ) / (i : ℝ) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [A₁, A, Finset.mem_filter, Finset.mem_Icc] at hi
    exact totient_div_prime_pow_mul_of_dvd hp hi.2
  have hA₂_sum :
      ∑ i ∈ A₂, ((p ^ j * i).totient : ℝ) / ((p ^ j * i : ℕ) : ℝ) =
        (((p : ℝ) - 1) / (p : ℝ)) * ∑ i ∈ A₂, (i.totient : ℝ) / (i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [A₂, A, Finset.mem_filter, Finset.mem_Icc] at hi
    exact totient_div_prime_pow_mul_of_not_dvd hp hj (by omega) hi.2
  have hA_split : ∑ i ∈ A, (i.totient : ℝ) / (i : ℝ) =
      (∑ i ∈ A₁, (i.totient : ℝ) / (i : ℝ)) + (∑ i ∈ A₂, (i.totient : ℝ) / (i : ℝ)) := by
    simpa only [A₁, A₂] using (Finset.sum_filter_add_sum_filter_not A (fun i ↦ p ∣ i)
      (fun i ↦ (i.totient : ℝ) / (i : ℝ))).symm
  have hA₁_eq : A₁ = (Finset.Icc 1 (N / p ^ j)).filter (fun i ↦ (p * t) ∣ i) := by
    ext i
    simp only [A₁, A, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hi_icc, hti⟩, hpi⟩
      exact ⟨hi_icc, hcop_pt.mul_dvd_of_dvd_of_dvd hpi hti⟩
    · rintro ⟨hi_icc, hpti⟩
      exact ⟨⟨hi_icc, dvd_trans (dvd_mul_left t p) hpti⟩,
        dvd_trans (dvd_mul_right p t) hpti⟩
  have hA_def : ∑ i ∈ A, (i.totient : ℝ) / (i : ℝ) = totientDivSum t (N / p ^ j) := rfl
  have hA₁_def : ∑ i ∈ A₁, (i.totient : ℝ) / (i : ℝ) =
      totientDivSum (p * t) (N / p ^ j) := by
    rw [hA₁_eq]
    rfl
  rw [hbij, hsplit_sum, hA₁_sum, hA₂_sum]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hA₂_eq : ∑ i ∈ A₂, (i.totient : ℝ) / (i : ℝ) =
      totientDivSum t (N / p ^ j) - totientDivSum (p * t) (N / p ^ j) := by
    linarith [hA_split, hA_def, hA₁_def]
  rw [hA₁_def, hA₂_eq]
  field_simp [hp_ne]
  ring

private lemma tendsto_totientDivSum_mul_prime {p t : ℕ} {L : ℝ} (hp : p.Prime) (hpt : ¬ p ∣ t)
    (hL : Tendsto (fun N : ℕ ↦ totientDivSum t N / (N : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ totientDivSum (p * t) N / (N : ℝ)) atTop (𝓝 (L / ((p : ℝ) + 1))) := by
  have hrec : ∀ N : ℕ, totientDivSum (p * t) N =
      (((p : ℝ) - 1) / (p : ℝ)) * totientDivSum t (N / p) +
        (1 / (p : ℝ)) * totientDivSum (p * t) (N / p) := by
    intro N
    simpa using totientDivSum_prime_pow_mul hp one_pos hpt N
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hβ : |(1 / (p : ℝ))| < (p : ℝ) := by
    rw [abs_of_pos (one_div_pos.mpr hp_pos), div_lt_iff₀ hp_pos]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    nlinarith
  have hG := tendsto_div_self_of_linearDivisionRecursion_real hp.one_lt hL hβ hrec
    (totientDivSum_zero t) (totientDivSum_zero (p * t))
  have hlim : L * (((p : ℝ) - 1) / (p : ℝ)) / ((p : ℝ) - 1 / (p : ℝ)) = L / ((p : ℝ) + 1) := by
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
    have hp_sub : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    rw [show (p : ℝ) - 1 / (p : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) + 1) / (p : ℝ) by
      field_simp [hp_ne]; ring]
    field_simp [hp_ne, hp1_ne, hp_sub]
  rwa [hlim] at hG

private lemma tendsto_div_nat_pow_div {q : ℕ} (hq : 0 < q) {g : ℕ → ℝ} {M : ℝ}
    (hg : Tendsto (fun N : ℕ ↦ g N / (N : ℝ)) atTop (𝓝 M)) :
    Tendsto (fun N : ℕ ↦ g (N / q) / (N : ℝ)) atTop (𝓝 (M / (q : ℝ))) := by
  have hdiv_atTop : Tendsto (fun N : ℕ ↦ N / q) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b * q, fun N hN ↦ (Nat.le_div_iff_mul_le hq).mpr hN⟩
  have hg_comp : Tendsto (fun N : ℕ ↦ g (N / q) / ((N / q : ℕ) : ℝ)) atTop (𝓝 M) :=
    hg.comp hdiv_atTop
  have hratio : Tendsto (fun N : ℕ ↦ ((N / q : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (q : ℝ))) := by
    have hrew : ∀ᶠ N : ℕ in atTop,
        ((N / q : ℕ) : ℝ) / (N : ℝ) = 1 / (q : ℝ) - ((N % q : ℕ) : ℝ) / ((q : ℝ) * (N : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv_mod : ((q * (N / q) + N % q : ℕ) : ℝ) = (N : ℝ) := by
        rw [Nat.div_add_mod]
      push_cast at hdiv_mod
      field_simp [hq_ne, hN_ne]
      linarith
    have hrem : Tendsto (fun N : ℕ ↦ ((N % q : ℕ) : ℝ) / ((q : ℝ) * (N : ℝ)))
        atTop (𝓝 0) := by
      have hlim0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_) hlim0
      rcases eq_or_ne N 0 with rfl | hN
      · simp
      · have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hmod : ((N % q : ℕ) : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast (Nat.mod_lt N hq).le
        calc ((N % q : ℕ) : ℝ) / ((q : ℝ) * (N : ℝ))
            ≤ (q : ℝ) / ((q : ℝ) * (N : ℝ)) :=
              div_le_div_of_nonneg_right hmod (by positivity)
          _ = (N : ℝ)⁻¹ := by
              rw [← mul_one (q : ℝ), mul_assoc, one_mul,
                mul_div_mul_left _ _ hq_pos.ne', one_div]
    have hsub := (tendsto_const_nhds (x := 1 / (q : ℝ))).sub hrem
    rw [sub_zero] at hsub
    exact hsub.congr' (hrew.mono fun _ h ↦ h.symm)
  have hprod := hg_comp.mul hratio
  rw [show M * (1 / (q : ℝ)) = M / (q : ℝ) by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop q] with N hN
  have hdiv_pos : 0 < N / q := Nat.div_pos hN hq
  have hdiv_ne : ((N / q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdiv_pos.ne'
  field_simp [hdiv_ne]

/-- Let `p` be a prime, `j` a positive integer, and `t` an integer not divisible by `p`. If
`lim_{N → ∞} (∑_{t ∣ n ≤ N} φ(n) / n) / N = L`, then
`lim_{N → ∞} (∑_{t * p ^ j ∣ n ≤ N} φ(n) / n) / N = L / (p ^ (j - 1) * (p + 1))`. -/
theorem tendsto_totientDivSum_mul_prime_pow {p j t : ℕ} {L : ℝ}
    (hp : p.Prime) (hj : 0 < j) (hpt : ¬ p ∣ t)
    (hL : Tendsto (fun N : ℕ ↦ totientDivSum t N / (N : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ totientDivSum (t * p ^ j) N / (N : ℝ)) atTop
      (𝓝 (L / ((p : ℝ) ^ (j - 1) * ((p : ℝ) + 1)))) := by
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have h1 := tendsto_div_nat_pow_div hpj_pos hL
  have h2 := tendsto_div_nat_pow_div hpj_pos (tendsto_totientDivSum_mul_prime hp hpt hL)
  have hcomb := (h1.const_mul (((p : ℝ) - 1) / (p : ℝ))).add (h2.const_mul (1 / (p : ℝ)))
  have hlim : (((p : ℝ) - 1) / (p : ℝ)) * (L / ((p ^ j : ℕ) : ℝ)) +
      (1 / (p : ℝ)) * ((L / ((p : ℝ) + 1)) / ((p ^ j : ℕ) : ℝ)) =
      L / ((p : ℝ) ^ (j - 1) * ((p : ℝ) + 1)) := by
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
    have hpj_eq : ((p ^ j : ℕ) : ℝ) = (p : ℝ) ^ (j - 1) * (p : ℝ) := by
      push_cast
      rw [← pow_succ, Nat.sub_add_cancel hj]
    have hpjm1_ne : (p : ℝ) ^ (j - 1) ≠ 0 := pow_ne_zero _ hp_ne
    rw [hpj_eq]
    field_simp [hp_ne, hp1_ne, hpjm1_ne]
    ring
  rw [hlim] at hcomb
  refine hcomb.congr' (Eventually.of_forall fun N ↦ ?_)
  simp only [mul_comm t (p ^ j), totientDivSum_prime_pow_mul hp hj hpt]
  ring

/-- For every positive integer `m` with distinct prime divisors `m.primeFactors`,
`lim_{N → ∞} (∑_{m ∣ n ≤ N} φ(n) / n) / N = (6 / (π² * m)) * ∏ p ∈ m.primeFactors, p / (1 + p)`. -/
theorem tendsto_totientDivSum_div {m : ℕ} (hm : 0 < m) :
    Tendsto (fun N : ℕ ↦ totientDivSum m N / (N : ℝ)) atTop
      (𝓝 (6 / (Real.pi ^ 2 * (m : ℝ)) * ∏ p ∈ m.primeFactors, (p : ℝ) / (1 + (p : ℝ)))) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm1
    · simpa using tendsto_totientDivSum_one
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      let j := m.factorization p
      have hj : 0 < j := (hp.dvd_iff_one_le_factorization hm.ne').mp hpm
      let t := m / p ^ j
      have hpj_dvd : p ^ j ∣ m := Nat.ordProj_dvd m p
      have hmt : m = t * p ^ j := (Nat.div_mul_cancel hpj_dvd).symm
      have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd hm hpj_dvd) (pow_pos hp.pos j)
      have hpt : ¬ p ∣ t := Nat.not_dvd_ordCompl hp hm.ne'
      have ht_lt : t < m := by
        have hpj1 : 1 < p ^ j := one_lt_pow₀ hp.one_lt hj.ne'
        calc t < t * p ^ j := lt_mul_of_one_lt_right ht_pos hpj1
          _ = m := hmt.symm
      have ih_t := ih t ht_lt ht_pos
      have hclaim := tendsto_totientDivSum_mul_prime_pow hp hj hpt ih_t
      have hpf : m.primeFactors = insert p t.primeFactors := by
        ext q
        simp only [Nat.mem_primeFactors, ne_eq, hm.ne', not_false_eq_true, and_true,
          Finset.mem_insert, ht_pos.ne']
        constructor
        · rintro ⟨hq, hqm⟩
          rw [hmt] at hqm
          rcases hq.dvd_mul.mp hqm with hqt | hqpj
          · exact Or.inr ⟨hq, hqt⟩
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpj))
        · rintro (rfl | ⟨hq, hqt⟩)
          · exact ⟨hp, hpm⟩
          · exact ⟨hq, hmt ▸ dvd_mul_of_dvd_left hqt _⟩
      have hp_not_mem : p ∉ t.primeFactors := by
        intro hmem
        exact hpt (Nat.dvd_of_mem_primeFactors hmem)
      have hlim_eq :
          (6 / (Real.pi ^ 2 * (t : ℝ)) *
              ∏ q ∈ t.primeFactors, (q : ℝ) / (1 + (q : ℝ))) /
            ((p : ℝ) ^ (j - 1) * ((p : ℝ) + 1)) =
            6 / (Real.pi ^ 2 * (m : ℝ)) *
              ∏ q ∈ m.primeFactors, (q : ℝ) / (1 + (q : ℝ)) := by
        rw [hpf, Finset.prod_insert hp_not_mem]
        have hm_r : (m : ℝ) = (t : ℝ) * (p : ℝ) ^ j := by exact_mod_cast hmt
        have hp_r : (p : ℝ) ^ j = (p : ℝ) ^ (j - 1) * (p : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel hj]
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
        have hpjm1_ne : (p : ℝ) ^ (j - 1) ≠ 0 := pow_ne_zero _ hp_ne
        rw [hm_r, hp_r]
        field_simp [hpi_ne, ht_ne, hp_ne, hp1_ne, hpjm1_ne]
        ring
      rw [← hmt, hlim_eq] at hclaim
      exact hclaim

/-- Asymptotic totient average for `m = 5`:
`lim_{N → ∞} totientDivSum 5 N / N = 1 / π²`. -/
theorem prop_limit_five :
    Tendsto (fun N : ℕ ↦ totientDivSum 5 N / (N : ℝ)) atTop (𝓝 (1 / Real.pi ^ 2)) := by
  have h := tendsto_totientDivSum_div (m := 5) (by decide)
  have hpf : (5 : ℕ).primeFactors = {5} := (by decide : Nat.Prime 5).primeFactors
  rw [hpf, Finset.prod_singleton] at h
  push_cast at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlim : 6 / (Real.pi ^ 2 * (5 : ℝ)) * ((5 : ℝ) / (1 + (5 : ℝ))) = 1 / Real.pi ^ 2 := by
    field_simp [hpi]
    ring
  rwa [hlim] at h

/-- Asymptotic totient average for `m = 200`:
`lim_{N → ∞} totientDivSum 200 N / N = 1 / (60 * π²)`. -/
theorem prop_limit_200 :
    Tendsto (fun N : ℕ ↦ totientDivSum 200 N / (N : ℝ)) atTop (𝓝 (1 / (60 * Real.pi ^ 2))) := by
  have h := tendsto_totientDivSum_div (m := 200) (by decide)
  have hpf : (200 : ℕ).primeFactors = {2, 5} := by
    rw [show (200 : ℕ) = 2 ^ 3 * 5 ^ 2 by norm_num,
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_pow _ (by decide), Nat.primeFactors_pow _ (by decide),
      (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 5).primeFactors]
    ext x
    simp
  rw [hpf, Finset.prod_insert (by decide), Finset.prod_singleton] at h
  push_cast at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlim : 6 / (Real.pi ^ 2 * (200 : ℝ)) *
      ((2 : ℝ) / (1 + (2 : ℝ)) * ((5 : ℝ) / (1 + (5 : ℝ)))) = 1 / (60 * Real.pi ^ 2) := by
    field_simp [hpi]
    ring
  rwa [hlim] at h

/-- Asymptotic totient average for `m = 12348`:
`lim_{N → ∞} totientDivSum 12348 N / N = 7 / (32928 * π²)`. -/
theorem prop_limit_12348 :
    Tendsto (fun N : ℕ ↦ totientDivSum 12348 N / (N : ℝ)) atTop
      (𝓝 (7 / (32928 * Real.pi ^ 2))) := by
  have h := tendsto_totientDivSum_div (m := 12348) (by decide)
  have hpf : (12348 : ℕ).primeFactors = {2, 3, 7} := by
    rw [show (12348 : ℕ) = 2 ^ 2 * (3 ^ 2 * 7 ^ 3) by norm_num,
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_pow _ (by decide), Nat.primeFactors_pow _ (by decide),
      Nat.primeFactors_pow _ (by decide), (by decide : Nat.Prime 2).primeFactors,
      (by decide : Nat.Prime 3).primeFactors, (by decide : Nat.Prime 7).primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  rw [hpf, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton] at h
  push_cast at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlim : 6 / (Real.pi ^ 2 * (12348 : ℝ)) *
      ((2 : ℝ) / (1 + (2 : ℝ)) *
        ((3 : ℝ) / (1 + (3 : ℝ)) * ((7 : ℝ) / (1 + (7 : ℝ))))) =
      7 / (32928 * Real.pi ^ 2) := by
    field_simp [hpi]
    ring
  rwa [hlim] at h

/-- Counterexample showing that reversing the weights `(p - 1) / p` and `1` on `A₁` (multiples of
`p`) and `A₂` (non-multiples of `p`) in the prime-power decomposition of `totientDivSum` fails
under all standing hypotheses (`p = 2`, `j = 1`, `t = 1`, `N = 4`). -/
theorem section3_proof_weight_swap_counterexample :
    ∃ (p j t N : ℕ),
      p.Prime ∧
        0 < j ∧
        0 < t ∧
        ¬ p ∣ t ∧
        let A := (Finset.Icc 1 (N / p ^ j)).filter (fun i ↦ t ∣ i)
        let A₁ := A.filter (fun i ↦ p ∣ i)
        let A₂ := A.filter (fun i ↦ ¬ p ∣ i)
        totientDivSum (p ^ j * t) N ≠
          (((p : ℝ) - 1) / (p : ℝ)) * ∑ i ∈ A₁, (i.totient : ℝ) / (i : ℝ) +
            ∑ i ∈ A₂, (i.totient : ℝ) / (i : ℝ) := by
  refine ⟨2, 1, 1, 4, by decide, by decide, by decide, by decide, ?_⟩
  dsimp only
  rw [totientDivSum_def]
  have hset_lhs : (Finset.Icc 1 4).filter (fun n ↦ 2 ^ 1 * 1 ∣ n) = {2, 4} := by decide
  have hset_a1 : (((Finset.Icc 1 (4 / 2 ^ 1)).filter (fun i ↦ 1 ∣ i)).filter
      (fun i ↦ 2 ∣ i)) = {2} := by decide
  have hset_a2 : (((Finset.Icc 1 (4 / 2 ^ 1)).filter (fun i ↦ 1 ∣ i)).filter
      (fun i ↦ ¬ 2 ∣ i)) = {1} := by decide
  rw [hset_lhs, hset_a1, hset_a2]
  have htot1 : (1 : ℕ).totient = 1 := by decide
  have htot2 : (2 : ℕ).totient = 1 := by decide
  have htot4 : (4 : ℕ).totient = 2 := by decide
  simp [htot1, htot2, htot4]
  norm_num

end Papers.arxiv_2101_10428

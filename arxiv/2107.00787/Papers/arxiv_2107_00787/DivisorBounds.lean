module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Sums of
   triangular numbers and sums of squares", arXiv:2107.00787, https://arxiv.org/abs/2107.00787,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126580. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00787.DivisorIdentities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Divisor Sum Lower Bounds and Growth Estimates for `α_{8n+a+3b}`

This module formalizes Section 6 of Akbary and Aygin (`arXiv:2107.00787`) under standard Lean
axioms, establishing uniform lower bounds for twisted divisor sums (`lem_10`), super-polynomial
lower bounds for the main divisor terms (`lem_11`), the counterexample at `(a, b) = (2, 2)` to the
printed statement of Lemma 6.3 (`lem4_1`), and the sharp repaired asymptotic and nonvanishing
results for `α_{8n+a+3b}`.

## Main declarations

* `Papers.arxiv_2107_00787.omegaCount`,
  `Papers.arxiv_2107_00787.norm_sigmaTwisted_ge_of_coprime`,
  `Papers.arxiv_2107_00787.lemma_lem_10`: uniform lower bound `|σ_k(ε, ψ; n)| ≥ n^k (3/5)^ω(n)`.
* `Papers.arxiv_2107_00787.five_thirds_pow_omegaCount_le_card_divisors`,
  `Papers.arxiv_2107_00787.lemma_lem_11`, `Papers.arxiv_2107_00787.lemma_lem_11_strong`:
  divisor growth bounds relative to `n^((a+b-1)/4)` and `n^((a+b)/4)`.
* `Papers.arxiv_2107_00787.alpha_two_two_eight_mul_three_pow`,
  `Papers.arxiv_2107_00787.lem4_1_counterexample`: counterexample showing `α_{8·3^r} = 1`
  for `(a, b) = (2, 2)`.
* `Papers.arxiv_2107_00787.alpha_case1_est_rat`, `alpha_case2_est_rat`,
  `alpha_case3_est_rat`, `alpha_case4_est_rat`: factored `2`-adic and `3`-adic evaluations of
  `α_{8n+a+3b}`.
* `Papers.arxiv_2107_00787.alpha_eight_mul_add_ne_zero`,
  `Papers.arxiv_2107_00787.tendsto_rpow_div_alpha_zero`,
  `Papers.arxiv_2107_00787.tendsto_rpow_div_alpha_zero_of_six_le`: nonzeroness and sharp
  growth bounds for `α_{8n+a+3b}`.

## Source correspondence

* Section 6 (`lem_10`, `lem_11`, `lem4_1`, and identities `est1`–`est8`).

## Formalization notes

* `lem4_1`: the printed statement omits `(a, b) ≠ (2, 2)`, where `α_{8·3^r} = 1` along
  `n = 3^r - 1` (`lem4_1_counterexample`; repaired in `tendsto_rpow_div_alpha_zero`).
-/

public section

open Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2107_00787

/-! ### Prime-factor count and Lemma 6.1 (`lem_10`) -/

/-- Number of distinct prime divisors `ω(n)` of `n`. -/
def omegaCount (n : ℕ) : ℕ :=
  n.primeFactors.card

/-- Unfolding lemma for `omegaCount`. -/
theorem omegaCount_def (n : ℕ) : omegaCount n = n.primeFactors.card := by
  rw [omegaCount]

@[simp]
theorem omegaCount_zero : omegaCount 0 = 0 := by
  rw [omegaCount_def, Nat.primeFactors_zero, Finset.card_empty]

@[simp]
theorem omegaCount_one : omegaCount 1 = 0 := by
  rw [omegaCount_def, Nat.primeFactors_one, Finset.card_empty]

private lemma prime_ge_five_of_coprime_six {n p : ℕ} (hn6 : n.Coprime 6)
    (hp : p ∈ n.primeFactors) : 5 ≤ p := by
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hpdvd
    exact Nat.Prime.not_dvd_one Nat.prime_two
      ((hn6.coprime_dvd_left hpdvd).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl 2) (by decide : 2 ∣ 6))
  have hp3 : p ≠ 3 := by
    intro h
    rw [h] at hpdvd
    exact Nat.Prime.not_dvd_one Nat.prime_three
      ((hn6.coprime_dvd_left hpdvd).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl 3) (by decide : 3 ∣ 6))
  have hp2le : 2 ≤ p := hprime.two_le
  have hp4 : p ≠ 4 := fun h ↦ by rw [h] at hprime; exact absurd hprime (by decide)
  omega

private lemma norm_dirichletChar_eq_one_of_coprime {u p : ℕ} (χ : DirichletCharacter ℂ u)
    (hpu : p.Coprime u) : ‖χ p‖ = 1 := by
  have hu : IsUnit (p : ZMod u) := (ZMod.isUnit_iff_coprime p u).mpr hpu
  rw [← hu.unit_spec]
  exact χ.unit_norm_eq_one hu.unit

private lemma norm_sigmaTwisted_prime_pow_ge {u v k e p : ℕ}
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hk : 1 ≤ k) (hp5 : 5 ≤ p) (hp : p.Prime) (hpu : p.Coprime u) (hpv : p.Coprime v) :
    (p : ℝ) ^ (e * k) * (3 / 5 : ℝ) ≤ ‖sigmaTwisted k ε ψ (p ^ e)‖ := by
  rw [sigmaTwisted_prime_pow ε ψ hp, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
  have hε1 : ‖ε p‖ = 1 := norm_dirichletChar_eq_one_of_coprime ε hpu
  have hψ1 : ‖ψ p‖ = 1 := norm_dirichletChar_eq_one_of_coprime ψ hpv
  set S : ℂ := ∑ j ∈ Finset.range e, ε p ^ (e - j) * ψ p ^ j * (p : ℂ) ^ (j * k)
  set T : ℂ := ψ p ^ e * (p : ℂ) ^ (e * k)
  have hT : ‖T‖ = (p : ℝ) ^ (e * k) := by
    simp only [T, norm_mul, norm_pow, hψ1, one_pow, one_mul, Complex.norm_natCast]
  have hS : ‖S‖ ≤ ∑ j ∈ Finset.range e, (p : ℝ) ^ (j * k) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    simp only [norm_mul, norm_pow, hε1, hψ1, one_pow, one_mul, Complex.norm_natCast, le_refl]
  have hrev : ‖T‖ - ‖S‖ ≤ ‖S + T‖ := by
    have h := norm_sub_le (S + T) S
    rw [add_sub_cancel_left] at h
    linarith
  set x : ℝ := (p : ℝ) ^ k
  have hp_real : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hx5 : 5 ≤ x := by
    calc (5 : ℝ) = (5 : ℝ) ^ 1 := (pow_one 5).symm
      _ ≤ (p : ℝ) ^ 1 := by gcongr
      _ ≤ (p : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hsum_eq : ∑ j ∈ Finset.range e, (p : ℝ) ^ (j * k) = ∑ j ∈ Finset.range e, x ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm j k, pow_mul]
  have hgeom : (∑ j ∈ Finset.range e, x ^ j) * (x - 1) = x ^ e - 1 := geom_sum_mul x e
  have hxe : (p : ℝ) ^ (e * k) = x ^ e := by rw [mul_comm e k, pow_mul]
  have hx1_pos : 0 < x - 1 := by linarith
  have hmul : (∑ j ∈ Finset.range e, x ^ j + x ^ e * (3 / 5 : ℝ)) * (x - 1) ≤
      x ^ e * (x - 1) := by
    have hgap : 0 ≤ x ^ e * (2 * x - 7) := mul_nonneg (by positivity) (by linarith)
    nlinarith [hgeom]
  have hbound : x ^ e * (3 / 5 : ℝ) ≤ x ^ e - ∑ j ∈ Finset.range e, x ^ j := by
    rw [le_sub_iff_add_le, add_comm]
    exact le_of_mul_le_mul_right hmul hx1_pos
  rw [← hxe] at hbound
  linarith [hS, hT, hsum_eq]

/-- General Lemma 6.1 (`lem_10`): for any Dirichlet characters `ε` and `ψ` of moduli coprime to
`n`, `k ≥ 1`, and `n.Coprime 6`, `|σ_k(ε, ψ; n)| ≥ n^k (3/5)^ω(n)`. -/
theorem norm_sigmaTwisted_ge_of_coprime {u v k n : ℕ}
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hk : 1 ≤ k) (hnu : n.Coprime u) (hnv : n.Coprime v) (hn6 : n.Coprime 6) :
    (n : ℝ) ^ k * (3 / 5 : ℝ) ^ omegaCount n ≤ ‖sigmaTwisted k ε ψ n‖ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hk0 : k ≠ 0 := by omega
    simp [hk0]
  have hmult : sigmaTwisted k ε ψ n =
      ∏ p ∈ n.primeFactors, sigmaTwisted k ε ψ (p ^ n.factorization p) := by
    have hf := Nat.multiplicative_factorization (sigmaTwisted k ε ψ)
      (fun _ _ hxy ↦ sigmaTwisted_mul_of_coprime ε ψ hxy) (sigmaTwisted_one k ε ψ) hn0
    rwa [Nat.prod_factorization_eq_prod_primeFactors] at hf
  have hn_prod : (n : ℝ) ^ k =
      ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p * k) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
    push_cast
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ ↦ by rw [← pow_mul]
  have hw_prod : (3 / 5 : ℝ) ^ omegaCount n = ∏ _p ∈ n.primeFactors, (3 / 5 : ℝ) := by
    rw [omegaCount_def, Finset.prod_const]
  rw [hmult, norm_prod, hn_prod, hw_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp5 : 5 ≤ p := prime_ge_five_of_coprime_six hn6 hp
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  exact norm_sigmaTwisted_prime_pow_ge ε ψ hk hp5 hprime
    (hnu.coprime_dvd_left hpdvd) (hnv.coprime_dvd_left hpdvd)

/-- Lemma 6.1 (`lem_10`): for `ε, ψ` of levels dividing `12`, `k ≥ 1`, and `n.Coprime 6`,
`|σ_k(ε, ψ; n)| ≥ n^k (3/5)^ω(n)`. -/
theorem lemma_lem_10 {u v k n : ℕ}
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hu : u ∣ 12) (hv : v ∣ 12) (hk : 1 ≤ k) (hn6 : n.Coprime 6) :
    (n : ℝ) ^ k * (3 / 5 : ℝ) ^ omegaCount n ≤ ‖sigmaTwisted k ε ψ n‖ := by
  have hn12 : n.Coprime 12 := by
    have hn2 : n.Coprime 2 := hn6.coprime_dvd_right (by decide : 2 ∣ 6)
    have hn3 : n.Coprime 3 := hn6.coprime_dvd_right (by decide : 3 ∣ 6)
    rw [show (12 : ℕ) = 2 ^ 2 * 3 by decide]
    exact (hn2.pow_right 2).mul_right hn3
  exact norm_sigmaTwisted_ge_of_coprime ε ψ hk
    (hn12.coprime_dvd_right hu) (hn12.coprime_dvd_right hv) hn6

/-- Rational-valued variant of Lemma 6.1 (`lem_10`). -/
theorem abs_sigmaTwistedRat_ge_of_dvd_twelve {u v k n : ℕ}
    (ε : DirichletCharacter ℚ u) (ψ : DirichletCharacter ℚ v)
    (hu : u ∣ 12) (hv : v ∣ 12) (hk : 1 ≤ k) (hn6 : n.Coprime 6) :
    (n : ℝ) ^ k * (3 / 5 : ℝ) ^ omegaCount n ≤ |(sigmaTwistedRat k ε ψ n : ℝ)| := by
  have hnorm : |(sigmaTwistedRat k ε ψ n : ℝ)| =
      ‖sigmaTwisted k (ε.ringHomComp (algebraMap ℚ ℂ))
        (ψ.ringHomComp (algebraMap ℚ ℂ)) n‖ := by
    rw [← coe_sigmaTwistedRat k ε ψ n, Complex.norm_ratCast]
  rw [hnorm]
  exact lemma_lem_10 _ _ hu hv hk hn6

/-! ### Divisor-count bound and Lemma 6.2 (`lem_11`) -/

/-- Upper bound `(5/3)^ω(n) ≤ d(n)` for nonzero `n`. -/
theorem five_thirds_pow_omegaCount_le_card_divisors {n : ℕ} (hn : n ≠ 0) :
    (5 / 3 : ℝ) ^ omegaCount n ≤ (n.divisors.card : ℝ) := by
  have h2 : (5 / 3 : ℝ) ^ omegaCount n ≤ (2 : ℝ) ^ n.primeFactors.card := by
    rw [omegaCount_def]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hcard : (2 : ℝ) ^ n.primeFactors.card ≤ (n.divisors.card : ℝ) := by
    rw [Nat.card_divisors hn, Nat.cast_prod]
    have hpow : (2 : ℝ) ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, (2 : ℝ) := by
      rw [Finset.prod_const]
    rw [hpow]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    have hpos : 1 ≤ n.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp)
    exact_mod_cast (by omega : 2 ≤ n.factorization p + 1)
  exact h2.trans hcard

/-- For any `ε > 0`, `(5/3)^ω(n) ≤ C n^ε` with `C > 0` independent of `n ≠ 0`. -/
theorem exists_pos_five_thirds_pow_omegaCount_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, n ≠ 0 → (5 / 3 : ℝ) ^ omegaCount n ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, hbound⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε
  exact ⟨C, hC, fun {n} hn ↦ (five_thirds_pow_omegaCount_le_card_divisors hn).trans (hbound n)⟩

/-- `2`-adic valuation `e₂` of `8n + a + 3b`. -/
def dyadicExp (a b n : ℕ) : ℕ :=
  (8 * n + a + 3 * b).factorization 2

/-- Unfolding lemma for `dyadicExp`. -/
theorem dyadicExp_def (a b n : ℕ) :
    dyadicExp a b n = (8 * n + a + 3 * b).factorization 2 := by
  rw [dyadicExp]

/-- `3`-adic valuation `e₃` of `8n + a + 3b`. -/
def triadicExp (a b n : ℕ) : ℕ :=
  (8 * n + a + 3 * b).factorization 3

/-- Unfolding lemma for `triadicExp`. -/
theorem triadicExp_def (a b n : ℕ) :
    triadicExp a b n = (8 * n + a + 3 * b).factorization 3 := by
  rw [triadicExp]

/-- Part `n_{2,3}` of `8n + a + 3b` coprime to `6`. -/
def coprimeSixPart (a b n : ℕ) : ℕ :=
  ordCompl[3] (ordCompl[2] (8 * n + a + 3 * b))

/-- Unfolding lemma for `coprimeSixPart`. -/
theorem coprimeSixPart_def (a b n : ℕ) :
    coprimeSixPart a b n = ordCompl[3] (ordCompl[2] (8 * n + a + 3 * b)) := by
  rw [coprimeSixPart]

private lemma mul_eq_dyadic_ordCompl_two (a b n : ℕ) :
    8 * n + a + 3 * b = 2 ^ dyadicExp a b n * ordCompl[2] (8 * n + a + 3 * b) := by
  rw [dyadicExp_def]
  exact (Nat.ordProj_mul_ordCompl_eq_self (8 * n + a + 3 * b) 2).symm

private lemma ordCompl_two_eq_three_pow_mul (a b n : ℕ) :
    ordCompl[2] (8 * n + a + 3 * b) = 3 ^ triadicExp a b n * coprimeSixPart a b n := by
  have he3 : (ordCompl[2] (8 * n + a + 3 * b)).factorization 3 = triadicExp a b n := by
    rw [triadicExp_def, Nat.factorization_ordCompl]
    simp
  rw [← he3, coprimeSixPart_def]
  exact (Nat.ordProj_mul_ordCompl_eq_self (ordCompl[2] (8 * n + a + 3 * b)) 3).symm

/-- Decomposition `8n + a + 3b = 2^{e₂} 3^{e₃} n_{2,3}`. -/
theorem eight_mul_add_eq_factor_six (a b n : ℕ) :
    8 * n + a + 3 * b = 2 ^ dyadicExp a b n * 3 ^ triadicExp a b n * coprimeSixPart a b n := by
  calc
    8 * n + a + 3 * b = 2 ^ dyadicExp a b n * ordCompl[2] (8 * n + a + 3 * b) :=
      mul_eq_dyadic_ordCompl_two a b n
    _ = 2 ^ dyadicExp a b n * (3 ^ triadicExp a b n * coprimeSixPart a b n) := by
      rw [ordCompl_two_eq_three_pow_mul]
    _ = 2 ^ dyadicExp a b n * 3 ^ triadicExp a b n * coprimeSixPart a b n := by ring

/-- Coprimality `(n_{2,3}, 6) = 1` whenever `4 ≤ a + b`. -/
theorem coprimeSixPart_coprime_six {a b : ℕ} (hab4 : 4 ≤ a + b) (n : ℕ) :
    (coprimeSixPart a b n).Coprime 6 := by
  have hm0 : 8 * n + a + 3 * b ≠ 0 := eight_mul_add_ne_zero hab4 n
  have hn20 : ordCompl[2] (8 * n + a + 3 * b) ≠ 0 := (Nat.ordCompl_pos 2 hm0).ne'
  have h2 : ¬ 2 ∣ coprimeSixPart a b n := by
    intro hd
    exact Nat.not_dvd_ordCompl Nat.prime_two hm0 (hd.trans (Nat.ordCompl_dvd _ 3))
  have h3 : ¬ 3 ∣ coprimeSixPart a b n := by
    rw [coprimeSixPart_def]
    exact Nat.not_dvd_ordCompl Nat.prime_three hn20
  rw [show (6 : ℕ) = 2 * 3 by decide]
  exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.mul_right
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm

private lemma not_two_dvd_ordCompl_two {a b : ℕ} (hab4 : 4 ≤ a + b) (n : ℕ) :
    ¬ 2 ∣ ordCompl[2] (8 * n + a + 3 * b) :=
  Nat.not_dvd_ordCompl Nat.prime_two (eight_mul_add_ne_zero hab4 n)

private lemma not_three_dvd_coprimeSixPart {a b : ℕ} (hab4 : 4 ≤ a + b) (n : ℕ) :
    ¬ 3 ∣ coprimeSixPart a b n := by
  have h6 := coprimeSixPart_coprime_six hab4 n
  intro hd
  exact Nat.Prime.not_dvd_one Nat.prime_three
    ((h6.coprime_dvd_right (by decide : 3 ∣ 6)).gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_refl 3))

private lemma coprime_three_pow_coprimeSixPart {a b : ℕ} (hab4 : 4 ≤ a + b) (e n : ℕ) :
    (3 ^ e).Coprime (coprimeSixPart a b n) :=
  (Nat.prime_three.coprime_iff_not_dvd.mpr (not_three_dvd_coprimeSixPart hab4 n)).pow_left e

/-- Positivity `0 < n_{2,3}` whenever `4 ≤ a + b`. -/
theorem coprimeSixPart_pos {a b : ℕ} (hab4 : 4 ≤ a + b) (n : ℕ) :
    0 < coprimeSixPart a b n := by
  have hm0 : 8 * n + a + 3 * b ≠ 0 := eight_mul_add_ne_zero hab4 n
  have hn20 : ordCompl[2] (8 * n + a + 3 * b) ≠ 0 := (Nat.ordCompl_pos 2 hm0).ne'
  rw [coprimeSixPart_def]
  exact Nat.ordCompl_pos 3 hn20

/-- Parameterized super-polynomial growth for `2^{e₂ k'} 3^{e₃ k'} σ_{k'}(ε, ψ; n_{2,3}) / n^p`
whenever `p < (a + b - 2) / 2`. -/
theorem tendsto_dyadic_triadic_sigmaTwisted_div_rpow {a b u v : ℕ}
    (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hu : u ∣ 12) (hv : v ∣ 12) {p : ℝ} (hp : p < ((a + b : ℝ) - 2) / 2) :
    Tendsto
      (fun n : ℕ ↦
        ‖(2 : ℂ) ^ (dyadicExp a b n * ((a + b - 2) / 2)) *
            (3 : ℂ) ^ (triadicExp a b n * ((a + b - 2) / 2)) *
            sigmaTwisted ((a + b - 2) / 2) ε ψ (coprimeSixPart a b n)‖ /
          (n : ℝ) ^ p)
      atTop atTop := by
  set k' : ℕ := (a + b - 2) / 2
  have hk'_ge : 1 ≤ k' := by obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab; omega
  have hk'_real : (k' : ℝ) = ((a + b : ℝ) - 2) / 2 := by
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab
    have hnat : a + b = 2 * k' + 2 := by omega
    have hcast : ((a + b : ℕ) : ℝ) = ((2 * k' + 2 : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast at hcast
    linarith
  set δ : ℝ := min (1 / 2) ((k' : ℝ) - p) / 2
  have hδ_pos : 0 < δ := by
    have h1 : 0 < (k' : ℝ) - p := by linarith [hk'_real]
    dsimp [δ]
    positivity
  have hδ_half : δ ≤ 1 / 2 := by
    dsimp [δ]; linarith [min_le_left (1 / 2) ((k' : ℝ) - p)]
  have hδ_gap : δ < (k' : ℝ) - p := by
    dsimp [δ]
    have h1 : 0 < (k' : ℝ) - p := by linarith [hk'_real]
    have h2 : min (1 / 2) ((k' : ℝ) - p) ≤ (k' : ℝ) - p := min_le_right _ _
    have hpos : 0 < min (1 / 2) ((k' : ℝ) - p) := lt_min (by norm_num) h1
    linarith
  obtain ⟨C, hC, homega⟩ := exists_pos_five_thirds_pow_omegaCount_le_rpow hδ_pos
  have hlower : ∀ᶠ n : ℕ in atTop,
      C⁻¹ * (n : ℝ) ^ ((k' : ℝ) - δ - p) ≤
        ‖(2 : ℂ) ^ (dyadicExp a b n * k') * (3 : ℂ) ^ (triadicExp a b n * k') *
          sigmaTwisted k' ε ψ (coprimeSixPart a b n)‖ / (n : ℝ) ^ p := by
    refine eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩
    set m := 8 * n + a + 3 * b
    set n₂₃ := coprimeSixPart a b n
    have hn23_pos : 0 < n₂₃ := coprimeSixPart_pos hab4 n
    have hn23_ne : n₂₃ ≠ 0 := hn23_pos.ne'
    have hn23_6 : n₂₃.Coprime 6 := coprimeSixPart_coprime_six hab4 n
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (eight_mul_add_ne_zero hab4 n)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hlem10 := lemma_lem_10 ε ψ hu hv hk'_ge hn23_6
    have hnorm_eq :
        ‖(2 : ℂ) ^ (dyadicExp a b n * k') * (3 : ℂ) ^ (triadicExp a b n * k') *
            sigmaTwisted k' ε ψ n₂₃‖ =
          ((2 : ℝ) ^ dyadicExp a b n) ^ k' * ((3 : ℝ) ^ triadicExp a b n) ^ k' *
            ‖sigmaTwisted k' ε ψ n₂₃‖ := by
      simp only [norm_mul, norm_pow, Complex.norm_ofNat, pow_mul]
    have hm_real : (m : ℝ) ^ k' =
        ((2 : ℝ) ^ dyadicExp a b n) ^ k' * ((3 : ℝ) ^ triadicExp a b n) ^ k' *
          (n₂₃ : ℝ) ^ k' := by
      have hm_nat : (m : ℝ) = ((2 ^ dyadicExp a b n * 3 ^ triadicExp a b n * n₂₃ : ℕ) : ℝ) := by
        exact_mod_cast eight_mul_add_eq_factor_six a b n
      rw [hm_nat]
      push_cast
      ring
    have h_step1 : (m : ℝ) ^ k' * (3 / 5 : ℝ) ^ omegaCount n₂₃ ≤
        ‖(2 : ℂ) ^ (dyadicExp a b n * k') * (3 : ℂ) ^ (triadicExp a b n * k') *
          sigmaTwisted k' ε ψ n₂₃‖ := by
      rw [hnorm_eq, hm_real, mul_assoc]; gcongr
    have hn23_le_m : (n₂₃ : ℝ) ≤ m := by
      have h1 : 0 < 2 ^ dyadicExp a b n * 3 ^ triadicExp a b n := by positivity
      exact_mod_cast (Nat.le_mul_of_pos_left n₂₃ h1).trans_eq
        (eight_mul_add_eq_factor_six a b n).symm
    have h53_bound : (5 / 3 : ℝ) ^ omegaCount n₂₃ ≤ C * (m : ℝ) ^ δ :=
      (homega hn23_ne).trans (by gcongr)
    have h35_bound : (C * (m : ℝ) ^ δ)⁻¹ ≤ (3 / 5 : ℝ) ^ omegaCount n₂₃ := by
      have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (5 / 3 : ℝ) ^ omegaCount n₂₃) h53_bound
      rwa [← inv_pow, inv_div] at hinv
    have hm_ge_n : (n : ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
    have hk'_sub_nn : 0 ≤ (k' : ℝ) - δ := by
      have : (1 : ℝ) ≤ k' := by exact_mod_cast hk'_ge
      linarith
    have h_step2 : C⁻¹ * (m : ℝ) ^ ((k' : ℝ) - δ) ≤
        (m : ℝ) ^ k' * (3 / 5 : ℝ) ^ omegaCount n₂₃ := by
      have hm_pos_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
      have h_eq : C⁻¹ * (m : ℝ) ^ ((k' : ℝ) - δ) = (m : ℝ) ^ k' * (C * (m : ℝ) ^ δ)⁻¹ := by
        rw [Real.rpow_sub hm_pos_r, Real.rpow_natCast, mul_inv, div_eq_mul_inv]
        ring
      rw [h_eq]
      gcongr
    have h_step3 : C⁻¹ * (n : ℝ) ^ ((k' : ℝ) - δ) ≤
        ‖(2 : ℂ) ^ (dyadicExp a b n * k') * (3 : ℂ) ^ (triadicExp a b n * k') *
          sigmaTwisted k' ε ψ n₂₃‖ :=
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn_pos.le hm_ge_n hk'_sub_nn)
        (inv_nonneg.mpr hC.le)).trans h_step2).trans h_step1
    have h_div : C⁻¹ * (n : ℝ) ^ ((k' : ℝ) - δ - p) =
        (C⁻¹ * (n : ℝ) ^ ((k' : ℝ) - δ)) / (n : ℝ) ^ p := by
      rw [Real.rpow_sub hn_pos, mul_div_assoc]
    rw [h_div]
    exact div_le_div_of_nonneg_right h_step3 (Real.rpow_nonneg hn_pos.le p)
  have hlim : Tendsto (fun n : ℕ ↦ C⁻¹ * (n : ℝ) ^ ((k' : ℝ) - δ - p)) atTop atTop :=
    Tendsto.const_mul_atTop (inv_pos.mpr hC)
      ((tendsto_rpow_atTop (by linarith [hδ_gap] : 0 < (k' : ℝ) - δ - p)).comp
        tendsto_natCast_atTop_atTop)
  exact tendsto_atTop_mono' atTop hlower hlim

/-- Lemma 6.2 (`lem_11`): `|2^{e₂ k'} 3^{e₃ k'} σ_{k'}(ε, ψ; n_{2,3})| / n^((a+b-1)/4) → ∞`
for `4 ≤ a + b` even. -/
theorem lemma_lem_11 {a b u v : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hu : u ∣ 12) (hv : v ∣ 12) :
    Tendsto
      (fun n : ℕ ↦
        ‖(2 : ℂ) ^ (dyadicExp a b n * ((a + b - 2) / 2)) *
            (3 : ℂ) ^ (triadicExp a b n * ((a + b - 2) / 2)) *
            sigmaTwisted ((a + b - 2) / 2) ε ψ (coprimeSixPart a b n)‖ /
          (n : ℝ) ^ (((a + b : ℝ) - 1) / 4))
      atTop atTop := by
  have hp : ((a + b : ℝ) - 1) / 4 < ((a + b : ℝ) - 2) / 2 := by
    have h4 : (4 : ℝ) ≤ (a + b : ℝ) := by exact_mod_cast hab4
    linarith
  exact tendsto_dyadic_triadic_sigmaTwisted_div_rpow hab4 hab ε ψ hu hv hp

/-- Strengthened Lemma 6.2 (`lem_11`) against `n^((a+b)/4)` when `6 ≤ a + b` is even. -/
theorem lemma_lem_11_strong {a b u v : ℕ} (hab6 : 6 ≤ a + b) (hab : Even (a + b))
    (ε : DirichletCharacter ℂ u) (ψ : DirichletCharacter ℂ v)
    (hu : u ∣ 12) (hv : v ∣ 12) :
    Tendsto
      (fun n : ℕ ↦
        ‖(2 : ℂ) ^ (dyadicExp a b n * ((a + b - 2) / 2)) *
            (3 : ℂ) ^ (triadicExp a b n * ((a + b - 2) / 2)) *
            sigmaTwisted ((a + b - 2) / 2) ε ψ (coprimeSixPart a b n)‖ /
          (n : ℝ) ^ ((a + b : ℝ) / 4))
      atTop atTop := by
  have hp : (a + b : ℝ) / 4 < ((a + b : ℝ) - 2) / 2 := by
    have h6 : (6 : ℝ) ≤ (a + b : ℝ) := by exact_mod_cast hab6
    linarith
  exact tendsto_dyadic_triadic_sigmaTwisted_div_rpow (by omega) hab ε ψ hu hv hp

/-! ### Factored `2`-adic and `3`-adic evaluations (`est1`–`est8`) -/

private lemma four_dvd_add_three_mul_of_even_four_dvd {a b : ℕ} (ha : Even a) (h4 : 4 ∣ a + b) :
    4 ∣ a + 3 * b := by
  obtain ⟨r, hr⟩ := even_iff_two_dvd.mp ha
  obtain ⟨q, hq⟩ := h4
  obtain ⟨s, hs⟩ := (⟨2 * q - r, by omega⟩ : 2 ∣ b)
  rw [show a + 3 * b = (a + b) + 2 * b by ring, hq, hs]
  exact ⟨q + s, by ring⟩

private lemma four_dvd_add_three_mul_of_odd_not_four_dvd {a b : ℕ} (hab : Even (a + b))
    (ha : Odd a) (h4 : ¬ 4 ∣ a + b) : 4 ∣ a + 3 * b := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hab
  obtain ⟨t, ht⟩ := (by rw [Nat.odd_iff]; omega : Odd b)
  omega

private lemma not_four_dvd_add_three_mul_of_even_not_four_dvd {a b : ℕ} (ha : Even a)
    (h4 : ¬ 4 ∣ a + b) : ¬ 4 ∣ a + 3 * b := by
  intro h43
  obtain ⟨r, hr⟩ := even_iff_two_dvd.mp ha
  obtain ⟨q, hq⟩ := h43
  obtain ⟨s, hs⟩ := (⟨2 * q - r, by omega⟩ : 2 ∣ b)
  exact h4 ⟨q - s, by omega⟩

private lemma not_four_dvd_add_three_mul_of_odd_four_dvd {a b : ℕ} (ha : Odd a)
    (h4 : 4 ∣ a + b) : ¬ 4 ∣ a + 3 * b := by
  intro h43
  obtain ⟨r, hr⟩ := ha
  obtain ⟨q, hq⟩ := h4
  obtain ⟨t, ht⟩ := (by rw [Nat.odd_iff]; omega : Odd b)
  omega

private lemma neg_one_pow_div_four_ite {a b : ℕ} (hab4 : 4 ≤ a + b) (h4 : 4 ∣ a + 3 * b)
    (n : ℕ) :
    (-1 : ℚ) ^ ((a + 3 * b) / 4) = if dyadicExp a b n = 2 then -1 else 1 := by
  have hs_iff := neg_one_pow_div_four_eq_one_iff hab4 h4 n
  rw [← dyadicExp_def] at hs_iff
  have he2 : 2 ≤ dyadicExp a b n := two_le_factorization_two_of_four_dvd hab4 h4 n
  by_cases h3 : 3 ≤ dyadicExp a b n
  · rw [hs_iff.mpr h3, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  · have heq : dyadicExp a b n = 2 := by omega
    have hm1 : (-1 : ℚ) ^ ((a + 3 * b) / 4) = -1 :=
      (neg_one_pow_eq_or ℚ ((a + 3 * b) / 4)).resolve_left fun h ↦ h3 (hs_iff.mp h)
    rw [hm1, ite_eq_left_iff.mpr fun h ↦ absurd heq h]

private lemma chiNeg4Rat_ordCompl_two {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h4 : ¬ 4 ∣ a + 3 * b) (n : ℕ) :
    chiNeg4Rat ((ordCompl[2] (8 * n + a + 3 * b) : ℕ) : ZMod 4) =
      (-1 : ℚ) ^ ((a + 3 * b - 2) / 4) := by
  have he1 : dyadicExp a b n = 1 := by
    rw [dyadicExp_def]
    exact factorization_two_eq_one_of_not_four_dvd hab4 hab h4 n
  have hm_eq : 8 * n + a + 3 * b = 2 * ordCompl[2] (8 * n + a + 3 * b) := by
    have h := mul_eq_dyadic_ordCompl_two a b n
    rwa [he1, pow_one] at h
  have h2 : 2 ∣ a + 3 * b := by
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab
    rw [show a + 3 * b = a + b + 2 * b by ring, ht]
    exact ⟨t + b, by ring⟩
  have hn2_eq : ordCompl[2] (8 * n + a + 3 * b) = 4 * n + (a + 3 * b) / 2 := by omega
  set q := (a + 3 * b - 2) / 4
  have h4m : (a + 3 * b) % 4 ≠ 0 := mt Nat.dvd_of_mod_eq_zero h4
  have hdiv2 : (a + 3 * b) / 2 = 2 * q + 1 := by omega
  rw [hn2_eq, hdiv2]
  rcases Nat.even_or_odd q with ⟨r, hqr⟩ | ⟨r, hqr⟩
  · rw [hqr]
    have hz : ((4 * n + (2 * (r + r) + 1) : ℕ) : ZMod 4) = 1 := by
      rw [show 4 * n + (2 * (r + r) + 1) = 4 * (n + r) + 1 by ring, Nat.cast_add,
        Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 by decide]
      simp
    rw [hz, map_one, show r + r = 2 * r by ring, pow_mul]
    norm_num
  · rw [hqr]
    have hz : ((4 * n + (2 * (2 * r + 1) + 1) : ℕ) : ZMod 4) = 3 := by
      rw [show 4 * n + (2 * (2 * r + 1) + 1) = 4 * (n + r) + 3 by ring, Nat.cast_add,
        Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 by decide]
      simp
    rw [hz, chiNeg4Rat_three, pow_add, pow_mul, pow_one]
    norm_num

private lemma sigmaTwistedRat_chi1_chi1_three_pow (k e : ℕ) :
    sigmaTwistedRat k chi1Rat chi1Rat (3 ^ e) = ∑ j ∈ Finset.range (e + 1), ((3 : ℚ) ^ k) ^ j := by
  rw [sigmaTwistedRat_prime_pow _ _ Nat.prime_three]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [← pow_mul, mul_comm]

private lemma sigmaTwistedRat_chi1_chiNeg4_three_pow (k e : ℕ) :
    sigmaTwistedRat k chi1Rat chiNeg4Rat (3 ^ e) =
      ∑ j ∈ Finset.range (e + 1), (-((3 : ℚ) ^ k)) ^ j := by
  rw [sigmaTwistedRat_prime_pow _ _ Nat.prime_three]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Subsingleton.elim ((3 : ℕ) : ZMod 1) 0, chi1Rat_apply, one_pow, one_mul,
    Nat.cast_ofNat, chiNeg4Rat_three, ← neg_one_mul ((3 : ℚ) ^ k), mul_pow, mul_comm j k,
    pow_mul]
  ring

private lemma sigmaTwistedRat_chi1_chiNeg3_three_pow (k e : ℕ) :
    sigmaTwistedRat k chi1Rat chiNeg3Rat (3 ^ e) = 1 := by
  rw [sigmaTwistedRat_def, ← DirichletCharacter.twistedDivisorSum_apply,
    DirichletCharacter.twistedDivisorSum_apply_prime_pow_of_dvd_right_level _ _ _ _
      Nat.prime_three (dvd_refl 3), Subsingleton.elim ((3 : ℕ) : ZMod 1) 0, chi1Rat_apply, one_pow]

private lemma sigmaTwistedRat_chiNeg3_chi1_three_pow (k e : ℕ) :
    sigmaTwistedRat k chiNeg3Rat chi1Rat (3 ^ e) = (3 : ℚ) ^ (k * e) := by
  rw [sigmaTwistedRat_def, ← DirichletCharacter.twistedDivisorSum_apply,
    DirichletCharacter.twistedDivisorSum_apply_prime_pow_of_dvd_left_level _ _ _ _
      Nat.prime_three (dvd_refl 3), Subsingleton.elim ((3 : ℕ) : ZMod 1) 0, chi1Rat_apply,
    one_pow, one_mul, Nat.cast_ofNat, mul_comm e k]

private lemma sigmaTwistedRat_chi1_chi12_three_pow (k e : ℕ) :
    sigmaTwistedRat k chi1Rat chi12Rat (3 ^ e) = 1 := by
  rw [sigmaTwistedRat_def, ← DirichletCharacter.twistedDivisorSum_apply,
    DirichletCharacter.twistedDivisorSum_apply_prime_pow_of_dvd_right_level _ _ _ _
      Nat.prime_three (by decide : 3 ∣ 12), Subsingleton.elim ((3 : ℕ) : ZMod 1) 0,
    chi1Rat_apply, one_pow]

private lemma sigmaTwistedRat_chiNeg3_chiNeg4_three_pow (k e : ℕ) :
    sigmaTwistedRat k chiNeg3Rat chiNeg4Rat (3 ^ e) = (-1 : ℚ) ^ e * (3 : ℚ) ^ (k * e) := by
  rw [sigmaTwistedRat_def, ← DirichletCharacter.twistedDivisorSum_apply,
    DirichletCharacter.twistedDivisorSum_apply_prime_pow_of_dvd_left_level _ _ _ _
      Nat.prime_three (dvd_refl 3), Nat.cast_ofNat, chiNeg4Rat_three, mul_comm e k]
  norm_num

/-- Case 1 factored identity (`est1`–`est2`): `a, b` even, `4 ∣ a + b`, `4 ≤ a + b`. -/
theorem alpha_case1_est_rat {a b : ℕ} (hab4 : 4 ≤ a + b) (ha : Even a) (h4 : 4 ∣ a + b)
    (n : ℕ) :
    let k := (a + b) / 4
    let e₂ := dyadicExp a b n
    let e₃ := triadicExp a b n
    let n₂₃ := coprimeSixPart a b n
    let c : ℚ := (-(4 * k : ℚ)) / chi1Rat.generalizedBernoulli (2 * k)
    let t : ℚ := (-3 : ℚ) ^ (a / 2)
    let s₂ : ℚ := if e₂ = 2 then -1 else 1
    let den : ℚ := (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1) * (3 ^ (2 * k - 1) - 1)
    let num : ℚ :=
      t * (3 ^ (2 * k - 1) - 1) + 2 * 3 ^ (2 * k - 1) -
        (3 ^ (2 * k) - 1) / (3 : ℚ) ^ ((2 * k - 1) * e₃)
    alpha a b (8 * n + a + 3 * b) =
      c * s₂ * num / (2 ^ (8 * k - 3) * den) *
        ((2 : ℚ) ^ ((2 * k - 1) * e₂) * (3 : ℚ) ^ ((2 * k - 1) * e₃) *
          sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat n₂₃) := by
  dsimp only
  set e₂ := dyadicExp a b n
  set e₃ := triadicExp a b n
  set n₂₃ := coprimeSixPart a b n
  set n₂ := ordCompl[2] (8 * n + a + 3 * b)
  set k := (a + b) / 4
  have hk : 1 ≤ k := by omega
  have h43 : 4 ∣ a + 3 * b := four_dvd_add_three_mul_of_even_four_dvd ha h4
  have he₂ : 2 ≤ e₂ := two_le_factorization_two_of_four_dvd hab4 h43 n
  have hfac := alpha_case1_factored hab4 ha h4 he₂ (not_two_dvd_ordCompl_two hab4 n)
    (neg_one_pow_div_four_ite hab4 h43 n)
  dsimp only at hfac
  rw [mul_eq_dyadic_ordCompl_two a b n, hfac]
  set q : ℚ := (3 : ℚ) ^ (2 * k - 1)
  set t : ℚ := (-3 : ℚ) ^ (a / 2)
  set S : ℚ := sigmaTwistedRat (2 * k - 1) chi1Rat chi1Rat n₂₃
  have h3k : (3 : ℚ) ^ (2 * k) = 3 * q := by
    rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ']
  have hq1_ne : q - 1 ≠ 0 := by
    have h3 : (3 : ℚ) ≤ q := by
      dsimp [q]; exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ 2 * k - 1)
    linarith
  have hq_ne : q ≠ 0 := by positivity
  have hn2_eq : n₂ = 3 ^ e₃ * n₂₃ := ordCompl_two_eq_three_pow_mul a b n
  have hodd : oddFactor1 k t n₂ =
      (t * (q - 1) + 2 * q - (3 ^ (2 * k) - 1) / q ^ e₃) / (q - 1) * q ^ e₃ * S := by
    rw [oddFactor1_def, hn2_eq]
    rcases eq_or_lt_of_le (Nat.zero_le e₃) with he30 | he3_pos
    · rw [← he30]; simp only [pow_zero, one_mul, div_one, mul_one]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_three_dvd_coprimeSixPart hab4 n),
        mul_zero, add_zero, h3k]
      field_simp; ring
    · have he31 : 1 ≤ e₃ := he3_pos
      have hdvd3 : 3 ∣ 3 ^ e₃ * n₂₃ := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) n₂₃
      have hdiv3 : (3 ^ e₃ * n₂₃) / 3 = 3 ^ (e₃ - 1) * n₂₃ := by
        rw [show 3 ^ e₃ * n₂₃ = 3 * (3 ^ (e₃ - 1) * n₂₃) by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel he31], Nat.mul_div_right _ (by decide)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd3 h, hdiv3,
        sigmaTwistedRat_mul_of_coprime _ _ (coprime_three_pow_coprimeSixPart hab4 e₃ n),
        sigmaTwistedRat_mul_of_coprime _ _ (coprime_three_pow_coprimeSixPart hab4 (e₃ - 1) n),
        sigmaTwistedRat_chi1_chi1_three_pow, sigmaTwistedRat_chi1_chi1_three_pow,
        Nat.sub_add_cancel he31, Finset.sum_range_succ]
      set G : ℚ := ∑ j ∈ Finset.range e₃, q ^ j
      have hgeom : G * (q - 1) = q ^ e₃ - 1 := geom_sum_mul q e₃
      have hq3_ne : q ^ e₃ ≠ 0 := pow_ne_zero e₃ hq_ne
      rw [h3k]; field_simp; linear_combination (3 * q - 1) * S * hgeom
  have h2pow :
      (if e₂ = 2 then (-2 : ℚ) / (2 ^ (4 * k) * ((2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1)))
        else 2 ^ (2 * k) * ((2 : ℚ) ^ (2 * k - 1)) ^ (e₂ - 3) /
          (2 ^ (4 * k) * ((2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1)))) =
        (if e₂ = 2 then (-1 : ℚ) else 1) /
          (2 ^ (8 * k - 3) * ((2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1))) *
            (2 : ℚ) ^ ((2 * k - 1) * e₂) := by
    have hden_ne : ((2 : ℚ) ^ (2 * k) - 1) * (3 ^ (2 * k) - 1) ≠ 0 := by
      have h2k : (1 : ℚ) < 2 ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
      have h3k' : (1 : ℚ) < 3 ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
      exact mul_ne_zero (by linarith) (by linarith)
    rcases eq_or_lt_of_le he₂ with he2 | he3
    · rw [← he2]; simp only [↓reduceIte]
      have h1 : (2 : ℚ) ^ ((2 * k - 1) * 2) = 2 ^ (4 * k - 2) := by congr 1; omega
      have h2 : (2 : ℚ) ^ (8 * k - 3) = 2 ^ (4 * k - 1) * 2 ^ (4 * k - 2) := by
        rw [← pow_add]; congr 1; omega
      have h3 : (2 : ℚ) ^ (4 * k) = 2 * 2 ^ (4 * k - 1) := by rw [← pow_succ']; congr 1; omega
      rw [h1, h2, h3]
      have hp1 : (2 : ℚ) ^ (4 * k - 1) ≠ 0 := by positivity
      have hp2 : (2 : ℚ) ^ (4 * k - 2) ≠ 0 := by positivity
      field_simp
    · have hne2 : e₂ ≠ 2 := by omega
      simp only [hne2, ↓reduceIte]
      have h1 : (2 : ℚ) ^ ((2 * k - 1) * e₂) =
          ((2 : ℚ) ^ (2 * k - 1)) ^ (e₂ - 3) * (2 : ℚ) ^ (3 * (2 * k - 1)) := by
        rw [← pow_mul, ← pow_add, show (2 * k - 1) * (e₂ - 3) + 3 * (2 * k - 1) =
          (2 * k - 1) * e₂ by
            rw [mul_comm 3 (2 * k - 1), ← Nat.mul_add, Nat.sub_add_cancel (by omega)]]
      have h2 : (2 : ℚ) ^ (8 * k - 3) = (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (3 * (2 * k - 1)) := by
        rw [← pow_add]; congr 1; omega
      have h3 : (2 : ℚ) ^ (4 * k) = (2 : ℚ) ^ (2 * k) * (2 : ℚ) ^ (2 * k) := by
        rw [← pow_add]; congr 1; omega
      rw [h1, h2, h3]
      have hp1 : (2 : ℚ) ^ (2 * k) ≠ 0 := by positivity
      have hp2 : (2 : ℚ) ^ (3 * (2 * k - 1)) ≠ 0 := by positivity
      field_simp
  have hden_ne : (2 : ℚ) ^ (8 * k - 3) *
      ((2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1) * (3 ^ (2 * k - 1) - 1)) ≠ 0 := by
    have h2k : (1 : ℚ) < 2 ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
    have h3k' : (1 : ℚ) < 3 ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
    have h3k'' : (1 : ℚ) < 3 ^ (2 * k - 1) := one_lt_pow₀ (by norm_num) (by omega)
    positivity
  have hden1_ne : (2 : ℚ) ^ (8 * k - 3) * ((2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1)) ≠ 0 := by
    have h2k : (1 : ℚ) < 2 ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
    have h3k' : (1 : ℚ) < 3 ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
    positivity
  rw [hodd, h2pow, show q ^ e₃ = (3 : ℚ) ^ ((2 * k - 1) * e₃) by rw [← pow_mul]]
  change _ * (_ * ((_ / (q - 1)) * _ * _)) = _
  field_simp; ring

/-- Case 2 factored identity (`est4`–`est6`): `a, b` odd, `¬ 4 ∣ a + b`, `4 ≤ a + b`. -/
theorem alpha_case2_est_rat {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) (ha : Odd a)
    (h4 : ¬ 4 ∣ a + b) (n : ℕ) :
    let k := (a + b - 2) / 4
    let e₂ := dyadicExp a b n
    let e₃ := triadicExp a b n
    let n₂₃ := coprimeSixPart a b n
    let c : ℚ := (-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1)
    let t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2)
    let s₂ : ℚ := if e₂ = 2 then 1 else (-1 : ℚ) ^ (e₂ + 1)
    let den : ℚ := 2 ^ (8 * k + 1) * (2 ^ (2 * k + 1) + 1)
    let num : ℚ := 1 / (3 : ℚ) ^ (2 * k * e₃) + t * chiNeg3Rat ((2 ^ e₂ * n₂₃ : ℕ) : ZMod 3)
    alpha a b (8 * n + a + 3 * b) =
      c * s₂ * num / den *
        ((2 : ℚ) ^ (2 * k * e₂) * (3 : ℚ) ^ (2 * k * e₃) *
          sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat n₂₃) := by
  dsimp only
  set e₂ := dyadicExp a b n
  set e₃ := triadicExp a b n
  set n₂₃ := coprimeSixPart a b n
  set n₂ := ordCompl[2] (8 * n + a + 3 * b)
  set k := (a + b - 2) / 4
  have hk : 1 ≤ k := by obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hab; omega
  have h43 : 4 ∣ a + 3 * b := four_dvd_add_three_mul_of_odd_not_four_dvd hab ha h4
  have he₂ : 2 ≤ e₂ := two_le_factorization_two_of_four_dvd hab4 h43 n
  have hfac := alpha_case3_factored hab4 hab ha h4 he₂ (not_two_dvd_ordCompl_two hab4 n)
    (neg_one_pow_div_four_ite hab4 h43 n)
  dsimp only at hfac
  rw [mul_eq_dyadic_ordCompl_two a b n, hfac]
  have hcop3 := coprime_three_pow_coprimeSixPart hab4 e₃ n
  have hn2_eq : n₂ = 3 ^ e₃ * n₂₃ := ordCompl_two_eq_three_pow_mul a b n
  set S : ℚ := sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat n₂₃
  set t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2)
  have hS1 : sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat n₂ = S := by
    rw [hn2_eq, sigmaTwistedRat_mul_of_coprime _ _ hcop3,
      sigmaTwistedRat_chi1_chiNeg3_three_pow, one_mul]
  have hT1 : sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat n₂ =
      (3 : ℚ) ^ (2 * k * e₃) * chiNeg3Rat n₂₃ * S := by
    rw [hn2_eq, sigmaTwistedRat_mul_of_coprime _ _ hcop3,
      sigmaTwistedRat_chiNeg3_chi1_three_pow,
      sigmaTwistedRat_chiNeg3_chi1 (not_three_dvd_coprimeSixPart hab4 n)]
    ring
  have hchi2 : chiNeg3Rat ((2 ^ e₂ * n₂₃ : ℕ) : ZMod 3) = (-1 : ℚ) ^ e₂ * chiNeg3Rat n₂₃ := by
    rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, Nat.cast_ofNat, chiNeg3Rat_two]
  rw [hS1, hT1, hchi2]
  have h3pow_ne : (3 : ℚ) ^ (2 * k * e₃) ≠ 0 := by positivity
  have hden_ne : (2 : ℚ) ^ (2 * k + 1) + 1 ≠ 0 := by positivity
  rcases eq_or_lt_of_le he₂ with he2 | he3
  · rw [← he2]; simp only [↓reduceIte]
    have h2_1 : (2 : ℚ) ^ (4 * k + 2) = 2 * 2 ^ (4 * k + 1) := by rw [← pow_succ']
    have h2_2 : (2 : ℚ) ^ (8 * k + 1) = 2 ^ (4 * k + 1) * 2 ^ (2 * k * 2) := by
      rw [← pow_add]; congr 1; omega
    rw [h2_1, h2_2]
    have hp1 : (2 : ℚ) ^ (4 * k + 1) ≠ 0 := by positivity
    have hp2 : (2 : ℚ) ^ (2 * k * 2) ≠ 0 := by positivity
    field_simp; norm_num; ring
  · have hne2 : e₂ ≠ 2 := by omega
    simp only [hne2, ↓reduceIte]
    set p : ℚ := (2 : ℚ) ^ (2 * k)
    have hp_ne : p ≠ 0 := by dsimp [p]; positivity
    have hu2 : (-1 : ℚ) ^ e₂ * (-1 : ℚ) ^ e₂ = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hneg_sub : (-1 : ℚ) ^ (e₂ - 3) = -(-1 : ℚ) ^ e₂ := by
      conv_rhs => rw [show e₂ = (e₂ - 3) + 3 by omega]
      rw [pow_add, show (-1 : ℚ) ^ 3 = -1 by norm_num]; ring
    have hneg_add : (-1 : ℚ) ^ (e₂ + 1) = -(-1 : ℚ) ^ e₂ := by rw [pow_succ]; ring
    have hrhs_simp : (-(-1 : ℚ) ^ e₂) * (1 / (3 : ℚ) ^ (2 * k * e₃) +
        t * ((-1 : ℚ) ^ e₂ * chiNeg3Rat n₂₃)) =
        -(-1 : ℚ) ^ e₂ / (3 : ℚ) ^ (2 * k * e₃) - t * chiNeg3Rat n₂₃ := by
      linear_combination -t * chiNeg3Rat n₂₃ * hu2
    have h2_2 : (2 : ℚ) ^ (4 * k + 2) = 2 ^ (2 * k + 1) * 2 ^ (2 * k + 1) := by
      rw [← pow_add]; congr 1; omega
    have h2_3 : (2 : ℚ) ^ (2 * k * e₂) = p ^ (e₂ - 3) * (2 : ℚ) ^ (6 * k) := by
      dsimp [p]
      rw [← pow_mul, ← pow_add, show 2 * k * (e₂ - 3) + 6 * k = 2 * k * e₂ by
        rw [show 6 * k = 2 * k * 3 by ring, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]]
    have h2_4 : (2 : ℚ) ^ (8 * k + 1) = (2 : ℚ) ^ (2 * k + 1) * (2 : ℚ) ^ (6 * k) := by
      rw [← pow_add]; congr 1; omega
    have hinner :
        (2 : ℚ) ^ (2 * k + 1) / (2 ^ (4 * k + 2) * (2 ^ (2 * k + 1) + 1)) *
          ((-p) ^ (e₂ - 3) * S -
            p ^ (e₂ - 3) * (t * ((3 : ℚ) ^ (2 * k * e₃) * chiNeg3Rat n₂₃ * S))) =
        (-1 : ℚ) ^ (e₂ + 1) * (1 / (3 : ℚ) ^ (2 * k * e₃) +
          t * ((-1 : ℚ) ^ e₂ * chiNeg3Rat n₂₃)) / (2 ^ (8 * k + 1) * (2 ^ (2 * k + 1) + 1)) *
          ((2 : ℚ) ^ (2 * k * e₂) * (3 : ℚ) ^ (2 * k * e₃) * S) := by
      rw [neg_pow p (e₂ - 3), hneg_sub, hneg_add, hrhs_simp, h2_2, h2_3, h2_4]
      have hp21 : (2 : ℚ) ^ (2 * k + 1) ≠ 0 := by positivity
      have hp6k : (2 : ℚ) ^ (6 * k) ≠ 0 := by positivity
      field_simp
    rw [hinner, show (a + b - 2) / 4 = k by rfl]; ring

/-- Case 3 factored identity (`est7`): `a, b` even, `¬ 4 ∣ a + b`, `4 ≤ a + b`. -/
theorem alpha_case3_est_rat {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) (ha : Even a)
    (h4 : ¬ 4 ∣ a + b) (n : ℕ) :
    let k := (a + b - 2) / 4
    let e₂ := dyadicExp a b n
    let e₃ := triadicExp a b n
    let n₂₃ := coprimeSixPart a b n
    let c : ℚ := (-(4 * k + 2 : ℚ)) / chiNeg4Rat.generalizedBernoulli (2 * k + 1)
    let t : ℚ := (-3 : ℚ) ^ (a / 2)
    let den : ℚ := 2 ^ (6 * k + 1) * (3 ^ (2 * k) + 1) * (3 ^ (2 * k + 1) + 1)
    let num : ℚ :=
      (-1 : ℚ) ^ e₃ * (-3 ^ (2 * k) * (t + 2) - t) +
        (3 ^ (2 * k + 1) + 1) / (3 : ℚ) ^ (2 * k * e₃)
    alpha a b (8 * n + a + 3 * b) =
      c * num / den *
        ((2 : ℚ) ^ (2 * k * e₂) * (3 : ℚ) ^ (2 * k * e₃) *
          sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat n₂₃) := by
  dsimp only
  set e₂ := dyadicExp a b n
  set e₃ := triadicExp a b n
  set n₂₃ := coprimeSixPart a b n
  set n₂ := ordCompl[2] (8 * n + a + 3 * b)
  set k := (a + b - 2) / 4
  have hk : 1 ≤ k := by obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hab; omega
  have hm0 : 8 * n + a + 3 * b ≠ 0 := eight_mul_add_ne_zero hab4 n
  have h43 : ¬ 4 ∣ a + 3 * b := not_four_dvd_add_three_mul_of_even_not_four_dvd ha h4
  have he₂ : e₂ = 1 := factorization_two_eq_one_of_not_four_dvd hab4 hab h43 n
  have hn2_2 : ¬ 2 ∣ n₂ := not_two_dvd_ordCompl_two hab4 n
  have hm_eq : 8 * n + a + 3 * b = 2 ^ 1 * n₂ := by
    have h : 8 * n + a + 3 * b = 2 ^ e₂ * n₂ := mul_eq_dyadic_ordCompl_two a b n
    rwa [he₂] at h
  rw [alpha_of_even_not_four_dvd hab4 hab ha h4 hm0, hm_eq]
  dsimp only
  rw [sigmaDivRat_two_pow_one (2 * k) 1 1 2 (by decide) hn2_2 chi1Rat chiNeg4Rat,
    sigmaDivRat_two_pow_one (2 * k) 1 2 4 (by decide) hn2_2 chi1Rat chiNeg4Rat,
    sigmaDivRat_two_pow_one (2 * k) 1 1 2 (by decide) hn2_2 chiNeg4Rat chi1Rat,
    sigmaDivRat_two_pow_one (2 * k) 1 2 4 (by decide) hn2_2 chiNeg4Rat chi1Rat,
    sigmaDivRat_two_pow_three (2 * k) 1 1 6 (by decide) hn2_2 chi1Rat chiNeg4Rat,
    sigmaDivRat_two_pow_three (2 * k) 1 2 12 (by decide) hn2_2 chi1Rat chiNeg4Rat,
    sigmaDivRat_two_pow_three (2 * k) 1 1 6 (by decide) hn2_2 chiNeg4Rat chi1Rat,
    sigmaDivRat_two_pow_three (2 * k) 1 2 12 (by decide) hn2_2 chiNeg4Rat chi1Rat]
  simp only [le_refl, show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte, Nat.sub_self, pow_zero,
    sigmaTwistedRat_one, one_mul, zero_mul, mul_zero, sub_self, add_zero]
  have hchi : chiNeg4Rat (n₂ : ZMod 4) = (-1 : ℚ) ^ ((a + 3 * b - 2) / 4) :=
    chiNeg4Rat_ordCompl_two hab4 hab h43 n
  have hchi3 : 3 ∣ n₂ → chiNeg4Rat ((n₂ / 3 : ℕ) : ZMod 4) = -(-1 : ℚ) ^ ((a + 3 * b - 2) / 4) := by
    intro h3
    have hmul : chiNeg4Rat (n₂ : ZMod 4) =
        chiNeg4Rat 3 * chiNeg4Rat ((n₂ / 3 : ℕ) : ZMod 4) := by
      conv_lhs => rw [← Nat.mul_div_cancel' h3, Nat.cast_mul, map_mul, Nat.cast_ofNat]
    rw [chiNeg4Rat_three, hchi] at hmul; linarith
  have hdiv3 : (if 3 ∣ n₂ then sigmaTwistedRat (2 * k) chiNeg4Rat chi1Rat (n₂ / 3) else 0) =
      -(-1 : ℚ) ^ ((a + 3 * b - 2) / 4) *
        (if 3 ∣ n₂ then sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat (n₂ / 3) else 0) := by
    split_ifs with h3n
    · have hn3 : ¬ 2 ∣ n₂ / 3 := fun h ↦ hn2_2 (h.trans (Nat.div_dvd_of_dvd h3n))
      rw [sigmaTwistedRat_chiNeg4_chi1 hn3, hchi3 h3n]
    · simp
  rw [sigmaTwistedRat_chiNeg4_chi1 hn2_2, hchi, hdiv3]
  set s : ℚ := (-1 : ℚ) ^ ((a + 3 * b - 2) / 4)
  set t : ℚ := (-3 : ℚ) ^ (a / 2)
  have hs2 : s * s = 1 := by
    rcases neg_one_pow_eq_or ℚ ((a + 3 * b - 2) / 4) with hs1 | hs1 <;>
      { change s = _ at hs1; rw [hs1]; norm_num }
  have hfold :
      (-(t - 1) / (2 ^ (4 * k + 2) * (3 ^ (2 * k + 1) + 1)) *
          (sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat n₂ +
            s * (s * sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat n₂)) +
        (3 ^ (2 * k + 1) + t) / (2 ^ (4 * k + 2) * (3 ^ (2 * k + 1) + 1)) *
          ((if 3 ∣ n₂ then sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat (n₂ / 3) else 0) -
            s * (-s *
              (if 3 ∣ n₂ then sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat (n₂ / 3) else 0)))) =
      (2 / (2 ^ (4 * k + 2) * (3 ^ (2 * k + 1) + 1))) *
        (-(t - 1) * sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat n₂ +
          (3 ^ (2 * k + 1) + t) *
            (if 3 ∣ n₂ then sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat (n₂ / 3) else 0)) := by
    linear_combination
      (-(t - 1) / (2 ^ (4 * k + 2) * (3 ^ (2 * k + 1) + 1)) *
        sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat n₂ +
      (3 ^ (2 * k + 1) + t) / (2 ^ (4 * k + 2) * (3 ^ (2 * k + 1) + 1)) *
        (if 3 ∣ n₂ then sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat (n₂ / 3) else 0)) * hs2
  set q : ℚ := (3 : ℚ) ^ (2 * k)
  set S : ℚ := sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat n₂₃
  have h3k : (3 : ℚ) ^ (2 * k + 1) = 3 * q := by rw [pow_succ']
  have hq1_ne : q + 1 ≠ 0 := by positivity
  have hq_ne : q ≠ 0 := by positivity
  have hn2_eq : n₂ = 3 ^ e₃ * n₂₃ := ordCompl_two_eq_three_pow_mul a b n
  have hcomb :
      (-(t - 1) * sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat n₂ +
        (3 ^ (2 * k + 1) + t) *
          (if 3 ∣ n₂ then sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat (n₂ / 3) else 0)) =
        ((-1 : ℚ) ^ e₃ * (-q * (t + 2) - t) + (3 ^ (2 * k + 1) + 1) / q ^ e₃) /
          (q + 1) * q ^ e₃ * S := by
    rw [hn2_eq]
    rcases eq_or_lt_of_le (Nat.zero_le e₃) with he30 | he3_pos
    · rw [← he30]; simp only [pow_zero, one_mul, div_one, mul_one]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_three_dvd_coprimeSixPart hab4 n),
        mul_zero, add_zero, h3k]
      field_simp; ring
    · have he31 : 1 ≤ e₃ := he3_pos
      have hdvd3 : 3 ∣ 3 ^ e₃ * n₂₃ := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) n₂₃
      have hdiv3 : (3 ^ e₃ * n₂₃) / 3 = 3 ^ (e₃ - 1) * n₂₃ := by
        rw [show 3 ^ e₃ * n₂₃ = 3 * (3 ^ (e₃ - 1) * n₂₃) by
          rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel he31], Nat.mul_div_right _ (by decide)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd3 h, hdiv3,
        sigmaTwistedRat_mul_of_coprime _ _ (coprime_three_pow_coprimeSixPart hab4 e₃ n),
        sigmaTwistedRat_mul_of_coprime _ _ (coprime_three_pow_coprimeSixPart hab4 (e₃ - 1) n),
        sigmaTwistedRat_chi1_chiNeg4_three_pow, sigmaTwistedRat_chi1_chiNeg4_three_pow,
        Nat.sub_add_cancel he31, Finset.sum_range_succ]
      set G : ℚ := ∑ j ∈ Finset.range e₃, (-q) ^ j
      have hgeom : G * (q + 1) = 1 - (-q) ^ e₃ := by linarith [geom_sum_mul (-q) e₃]
      have hq3_ne : q ^ e₃ ≠ 0 := pow_ne_zero e₃ hq_ne
      rw [h3k, neg_pow q e₃]; field_simp
      linear_combination (3 * q + 1) * S * hgeom
  rw [hfold, hcomb]
  have h2e2 : (2 : ℚ) ^ (2 * k * e₂) = (2 : ℚ) ^ (2 * k) := by rw [he₂, mul_one]
  have h2_4k2 : (2 : ℚ) ^ (4 * k + 2) = 2 * (2 : ℚ) ^ (4 * k + 1) := by rw [← pow_succ']
  have h2_6k1 : (2 : ℚ) ^ (6 * k + 1) = (2 : ℚ) ^ (4 * k + 1) * (2 : ℚ) ^ (2 * k) := by
    rw [← pow_add]; congr 1; omega
  rw [h2e2, h2_4k2, h2_6k1, show q ^ e₃ = (3 : ℚ) ^ (2 * k * e₃) by rw [← pow_mul]]
  have hp1 : (2 : ℚ) ^ (4 * k + 1) ≠ 0 := by positivity
  have hp2 : (3 : ℚ) ^ (2 * k + 1) + 1 ≠ 0 := by positivity
  have hp3 : (3 : ℚ) ^ (2 * k) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Case 4 factored identity (`est8`): `a, b` odd, `4 ∣ a + b`, `4 ≤ a + b`. -/
theorem alpha_case4_est_rat {a b : ℕ} (hab4 : 4 ≤ a + b) (ha : Odd a) (h4 : 4 ∣ a + b)
    (n : ℕ) :
    let k := (a + b) / 4
    let e₂ := dyadicExp a b n
    let e₃ := triadicExp a b n
    let n₂₃ := coprimeSixPart a b n
    let c : ℚ := (-(4 * k : ℚ)) / chi12Rat.generalizedBernoulli (2 * k)
    let t : ℚ := (-3 : ℚ) ^ ((a - 1) / 2)
    let num : ℚ := 1 / (3 : ℚ) ^ ((2 * k - 1) * e₃) - (-1 : ℚ) ^ e₃ * t * chiNeg3Rat n₂₃
    alpha a b (8 * n + a + 3 * b) =
      c * num / 2 ^ (6 * k - 2) *
        ((2 : ℚ) ^ ((2 * k - 1) * e₂) * (3 : ℚ) ^ ((2 * k - 1) * e₃) *
          sigmaTwistedRat (2 * k - 1) chi1Rat chi12Rat n₂₃) := by
  dsimp only
  set e₂ := dyadicExp a b n
  set e₃ := triadicExp a b n
  set n₂₃ := coprimeSixPart a b n
  set n₂ := ordCompl[2] (8 * n + a + 3 * b)
  set k := (a + b) / 4
  have hk : 1 ≤ k := by omega
  have hab : Even (a + b) := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4)
  have hm0 : 8 * n + a + 3 * b ≠ 0 := eight_mul_add_ne_zero hab4 n
  have h43 : ¬ 4 ∣ a + 3 * b := not_four_dvd_add_three_mul_of_odd_four_dvd ha h4
  have he₂ : e₂ = 1 := factorization_two_eq_one_of_not_four_dvd hab4 hab h43 n
  have hn2_2 : ¬ 2 ∣ n₂ := not_two_dvd_ordCompl_two hab4 n
  have hm_eq : 8 * n + a + 3 * b = 2 ^ 1 * n₂ := by
    have h : 8 * n + a + 3 * b = 2 ^ e₂ * n₂ := mul_eq_dyadic_ordCompl_two a b n
    rwa [he₂] at h
  rw [alpha_of_odd_four_dvd hab4 ha h4 hm0, hm_eq]
  dsimp only
  rw [sigmaDivRat_two_pow_one (2 * k - 1) 1 1 2 (by decide) hn2_2 chi1Rat chi12Rat,
    sigmaDivRat_two_pow_one (2 * k - 1) 1 1 2 (by decide) hn2_2 chiNeg3Rat chiNeg4Rat,
    sigmaDivRat_two_pow_one (2 * k - 1) 1 1 2 (by decide) hn2_2 chiNeg4Rat chiNeg3Rat,
    sigmaDivRat_two_pow_one (2 * k - 1) 1 1 2 (by decide) hn2_2 chi12Rat chi1Rat,
    sigmaDivRat_two_pow_one (2 * k - 1) 1 2 4 (by decide) hn2_2 chi1Rat chi12Rat,
    sigmaDivRat_two_pow_one (2 * k - 1) 1 2 4 (by decide) hn2_2 chiNeg3Rat chiNeg4Rat,
    sigmaDivRat_two_pow_one (2 * k - 1) 1 2 4 (by decide) hn2_2 chiNeg4Rat chiNeg3Rat,
    sigmaDivRat_two_pow_one (2 * k - 1) 1 2 4 (by decide) hn2_2 chi12Rat chi1Rat]
  simp only [le_refl, show ¬ (2 : ℕ) ≤ 1 by decide, ↓reduceIte, Nat.sub_self, pow_zero,
    sigmaTwistedRat_one, one_mul, zero_mul, mul_zero, add_zero]
  have hchi : chiNeg4Rat (n₂ : ZMod 4) = (-1 : ℚ) ^ ((a + 3 * b - 2) / 4) :=
    chiNeg4Rat_ordCompl_two hab4 hab h43 n
  rw [sigmaTwistedRat_chiNeg4_chiNeg3 hn2_2, sigmaTwistedRat_chi12_chi1 hn2_2, hchi]
  set s : ℚ := (-1 : ℚ) ^ ((a + 3 * b - 2) / 4)
  have hs2 : s * s = 1 := by
    rcases neg_one_pow_eq_or ℚ ((a + 3 * b - 2) / 4) with hs1 | hs1 <;>
      { change s = _ at hs1; rw [hs1]; norm_num }
  have hfold :
      (1 / 2 ^ (4 * k) *
          (sigmaTwistedRat (2 * k - 1) chi1Rat chi12Rat n₂ -
            (-3) ^ ((a - 1) / 2) * sigmaTwistedRat (2 * k - 1) chiNeg3Rat chiNeg4Rat n₂) +
        s / 2 ^ (4 * k) *
          (s * sigmaTwistedRat (2 * k - 1) chi1Rat chi12Rat n₂ -
            (-3) ^ ((a - 1) / 2) * (s * sigmaTwistedRat (2 * k - 1) chiNeg3Rat chiNeg4Rat n₂))) =
      (1 / 2 ^ (4 * k - 1)) *
        (sigmaTwistedRat (2 * k - 1) chi1Rat chi12Rat n₂ -
          (-3) ^ ((a - 1) / 2) * sigmaTwistedRat (2 * k - 1) chiNeg3Rat chiNeg4Rat n₂) := by
    have h4k : (2 : ℚ) ^ (4 * k) = 2 * (2 : ℚ) ^ (4 * k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h4k]
    have hp_ne : (2 : ℚ) ^ (4 * k - 1) ≠ 0 := by positivity
    linear_combination
      (1 / (2 * (2 : ℚ) ^ (4 * k - 1)) *
        (sigmaTwistedRat (2 * k - 1) chi1Rat chi12Rat n₂ -
          (-3 : ℚ) ^ ((a - 1) / 2) * sigmaTwistedRat (2 * k - 1) chiNeg3Rat chiNeg4Rat n₂)) *
        hs2
  have hcop3 := coprime_three_pow_coprimeSixPart hab4 e₃ n
  have hn2_eq : n₂ = 3 ^ e₃ * n₂₃ := ordCompl_two_eq_three_pow_mul a b n
  have hS1 : sigmaTwistedRat (2 * k - 1) chi1Rat chi12Rat n₂ =
      sigmaTwistedRat (2 * k - 1) chi1Rat chi12Rat n₂₃ := by
    rw [hn2_eq, sigmaTwistedRat_mul_of_coprime _ _ hcop3,
      sigmaTwistedRat_chi1_chi12_three_pow, one_mul]
  have hS2 : sigmaTwistedRat (2 * k - 1) chiNeg3Rat chiNeg4Rat n₂ =
      (-1 : ℚ) ^ e₃ * (3 : ℚ) ^ ((2 * k - 1) * e₃) * chiNeg3Rat n₂₃ *
        sigmaTwistedRat (2 * k - 1) chi1Rat chi12Rat n₂₃ := by
    rw [hn2_eq, sigmaTwistedRat_mul_of_coprime _ _ hcop3,
      sigmaTwistedRat_chiNeg3_chiNeg4_three_pow,
      sigmaTwistedRat_chiNeg3_chiNeg4 (not_three_dvd_coprimeSixPart hab4 n)]
    ring
  rw [hfold, hS1, hS2]
  have h2e2 : (2 : ℚ) ^ ((2 * k - 1) * e₂) = (2 : ℚ) ^ (2 * k - 1) := by rw [he₂, mul_one]
  have h2_6k2 : (2 : ℚ) ^ (6 * k - 2) = (2 : ℚ) ^ (4 * k - 1) * (2 : ℚ) ^ (2 * k - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [h2e2, h2_6k2]
  have hp1 : (2 : ℚ) ^ (4 * k - 1) ≠ 0 := by positivity
  have hp2 : (2 : ℚ) ^ (2 * k - 1) ≠ 0 := by positivity
  have hp3 : (3 : ℚ) ^ ((2 * k - 1) * e₃) ≠ 0 := by positivity
  field_simp; ring

/-! ### Exception at `(a, b) = (2, 2)` and sharp Lemma 6.3 (`lem4_1`) -/

/-- For `(a, b) = (2, 2)` and `m = 8 * 3^r`, `α_{8 · 3^r} = 1` for every `r : ℕ`. -/
theorem alpha_two_two_eight_mul_three_pow (r : ℕ) : alpha 2 2 (8 * 3 ^ r) = 1 := by
  have hn_eq : 8 * (3 ^ r - 1) + 2 + 3 * 2 = 8 * 3 ^ r := by
    have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
    omega
  have hfact :=
    alpha_case1_est_rat (a := 2) (b := 2) (by decide) (by decide) (by decide) (3 ^ r - 1)
  dsimp only at hfact
  rw [hn_eq] at hfact
  have he2 : dyadicExp 2 2 (3 ^ r - 1) = 3 := by
    rw [dyadicExp_def, hn_eq, show (8 : ℕ) = 2 ^ 3 by decide,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
    simp
  have he3 : triadicExp 2 2 (3 ^ r - 1) = r := by
    rw [triadicExp_def, hn_eq, show (8 : ℕ) = 2 ^ 3 by decide,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three]
    simp
  have hn23 : coprimeSixPart 2 2 (3 ^ r - 1) = 1 := by
    rw [coprimeSixPart_def, hn_eq, show (8 : ℕ) = 2 ^ 3 by decide,
      Nat.ordCompl_pow_mul_of_not_dvd 3 Nat.prime_two
        (fun h ↦ absurd (Nat.prime_two.dvd_of_dvd_pow h) (by decide)),
      Nat.ordCompl_self_pow Nat.prime_three]
  rw [hfact, he2, he3, hn23, chi1Rat_generalizedBernoulli_two]
  norm_num [sigmaTwistedRat_one]
  have h3r : (3 : ℚ) ^ r ≠ 0 := by positivity
  field_simp; norm_num

/-- Counterexample showing the printed statement of Lemma 6.3 (`lem4_1`) fails at
`(a, b) = (2, 2)`, where `a = 2 > 1` and `a + b = 4 ≥ 4` even. -/
theorem lem4_1_counterexample :
    ¬ Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((2 + 2 : ℝ) - 1) / 4) / (alpha 2 2 (8 * n + 2 + 3 * 2) : ℝ))
      atTop (𝓝 0) := by
  intro htend
  have hgrow (r : ℕ) : r + 1 ≤ 3 ^ (r + 1) := by
    induction r with
    | zero => decide
    | succ r ih =>
      have h1 : 1 ≤ 3 ^ (r + 1) := Nat.one_le_pow _ 3 (by decide)
      have h3 : 3 ^ (r + 1 + 1) = 3 * 3 ^ (r + 1) := by rw [pow_succ, mul_comm]
      omega
  have hsub : Tendsto (fun r : ℕ ↦ 3 ^ (r + 1) - 1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun r hr ↦ ?_⟩
    have := hgrow r
    omega
  have hcomp := htend.comp hsub
  have heq : (fun r : ℕ ↦
      ((3 ^ (r + 1) - 1 : ℕ) : ℝ) ^ (((2 + 2 : ℝ) - 1) / 4) /
        (alpha 2 2 (8 * (3 ^ (r + 1) - 1) + 2 + 3 * 2) : ℝ)) =
      fun r : ℕ ↦ ((3 ^ (r + 1) - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
    funext r
    have hn_eq : 8 * (3 ^ (r + 1) - 1) + 2 + 3 * 2 = 8 * 3 ^ (r + 1) := by
      have h1 : 1 ≤ 3 ^ (r + 1) := Nat.one_le_pow _ 3 (by decide)
      omega
    rw [hn_eq, alpha_two_two_eight_mul_three_pow, Rat.cast_one, div_one]
    norm_num
  have hto_top : Tendsto (fun r : ℕ ↦ ((3 ^ (r + 1) - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      tendsto_natCast_atTop_atTop).comp hsub
  have hconv : Tendsto (fun r : ℕ ↦ ((3 ^ (r + 1) - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, heq] using hcomp
  exact not_tendsto_nhds_of_tendsto_atTop hto_top 0 hconv

private lemma abs_alpha_ge_of_factored {u : ℕ} {ψR : DirichletCharacter ℚ u}
    {ψC : DirichletCharacter ℂ u} (hψ : ψR.ringHomComp (algebraMap ℚ ℂ) = ψC)
    {a b k' n : ℕ} {C₀ sgn num M : ℚ} (hsgn : |sgn| = 1) (hM : M ≤ |num|)
    (hfac : alpha a b (8 * n + a + 3 * b) =
      C₀ * sgn * num * ((2 : ℚ) ^ (k' * dyadicExp a b n) *
        (3 : ℚ) ^ (k' * triadicExp a b n) *
        sigmaTwistedRat k' chi1Rat ψR (coprimeSixPart a b n))) :
    |(C₀ : ℝ)| * (M : ℝ) *
      ‖(2 : ℂ) ^ (dyadicExp a b n * k') * (3 : ℂ) ^ (triadicExp a b n * k') *
        sigmaTwisted k' chi1 ψC (coprimeSixPart a b n)‖ ≤
      |(alpha a b (8 * n + a + 3 * b) : ℝ)| := by
  have hcast := congrArg ((↑) : ℚ → ℝ) hfac
  push_cast at hcast
  have hsgnR : |(sgn : ℝ)| = 1 := by exact_mod_cast hsgn
  have hMR : (M : ℝ) ≤ |(num : ℝ)| := by exact_mod_cast hM
  have hsigma_eq :
      |(sigmaTwistedRat k' chi1Rat ψR (coprimeSixPart a b n) : ℝ)| =
        ‖sigmaTwisted k' chi1 ψC (coprimeSixPart a b n)‖ := by
    rw [← Complex.norm_ratCast, coe_sigmaTwistedRat, chi1Rat_ringHomComp, hψ]
  have hnorm_prod :
      |((2 : ℝ) ^ (k' * dyadicExp a b n) * (3 : ℝ) ^ (k' * triadicExp a b n) *
          (sigmaTwistedRat k' chi1Rat ψR (coprimeSixPart a b n) : ℝ))| =
        ‖(2 : ℂ) ^ (dyadicExp a b n * k') * (3 : ℂ) ^ (triadicExp a b n * k') *
          sigmaTwisted k' chi1 ψC (coprimeSixPart a b n)‖ := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity), hsigma_eq]
    simp only [norm_mul, norm_pow, Complex.norm_ofNat, mul_comm k']
  rw [hcast, abs_mul, abs_mul, abs_mul, hsgnR, mul_one, hnorm_prod]
  gcongr

private lemma abs_chiNeg3Rat_eq_one_of_not_dvd {m : ℕ} (hm : ¬ 3 ∣ m) :
    |chiNeg3Rat (m : ZMod 3)| = 1 := by
  have hu : IsUnit (m : ZMod 3) :=
    (ZMod.isUnit_iff_coprime m 3).mpr (Nat.prime_three.coprime_iff_not_dvd.mpr hm).symm
  have hsq : (chiNeg3Rat ^ 2) (m : ZMod 3) = 1 := by
    rw [chiNeg3Rat_isQuadratic.sq_eq_one, MulChar.one_apply hu]
  rw [MulChar.pow_apply' _ (by decide : (2 : ℕ) ≠ 0), sq] at hsq
  rcases mul_self_eq_one_iff.mp hsq with h | h <;> rw [h] <;> norm_num

private def AlphaLowerBound (a b : ℕ) : Prop :=
  ∃ (v : ℕ) (ψ : DirichletCharacter ℂ v) (_ : v ∣ 12) (c₀ : ℝ), 0 < c₀ ∧
    ∀ n : ℕ, c₀ *
      ‖(2 : ℂ) ^ (dyadicExp a b n * ((a + b - 2) / 2)) *
        (3 : ℂ) ^ (triadicExp a b n * ((a + b - 2) / 2)) *
        sigmaTwisted ((a + b - 2) / 2) chi1 ψ (coprimeSixPart a b n)‖ ≤
      |(alpha a b (8 * n + a + 3 * b) : ℝ)|

private lemma alpha_lower_bound_case1 {a b : ℕ} (ha1 : 1 < a) (hab4 : 4 ≤ a + b)
    (ha_even : Even a) (h4 : 4 ∣ a + b) (h22 : (a, b) ≠ (2, 2)) : AlphaLowerBound a b := by
  set k' := (a + b - 2) / 2
  set k := (a + b) / 4
  have hk : 1 ≤ k := by omega
  have hk'_eq : 2 * k - 1 = k' := by omega
  set C₀ : ℚ := (-(4 * k : ℚ)) / chi1Rat.generalizedBernoulli (2 * k) /
    ((2 : ℚ) ^ (8 * k - 3) * ((2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1) * (3 ^ (2 * k - 1) - 1)))
  have hC₀_ne : C₀ ≠ 0 := by
    have hB := chi1Rat_generalizedBernoulli_ne_zero hk
    have h2k : 0 < (2 : ℚ) ^ (2 * k) - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    have h3k : 0 < (3 : ℚ) ^ (2 * k) - 1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    have h3k1 : 0 < (3 : ℚ) ^ (2 * k - 1) - 1 :=
      sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    have h4k : (-(4 * k : ℚ)) ≠ 0 := neg_ne_zero.mpr (by positivity)
    exact div_ne_zero (div_ne_zero h4k hB) (by positivity)
  refine ⟨1, chi1, by decide, |(C₀ : ℝ)| * 12,
    mul_pos (abs_pos.mpr (by exact_mod_cast hC₀_ne)) (by norm_num), fun n ↦ ?_⟩
  set e₃ := triadicExp a b n
  set num : ℚ := (-3 : ℚ) ^ (a / 2) * (3 ^ (2 * k - 1) - 1) + 2 * 3 ^ (2 * k - 1) -
    (3 ^ (2 * k) - 1) / (3 : ℚ) ^ ((2 * k - 1) * e₃)
  have hnum_ge : (12 : ℚ) ≤ |num| := by
    have hB_pos : 0 < (3 ^ (2 * k) - 1) / (3 : ℚ) ^ ((2 * k - 1) * e₃) :=
      div_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))) (by positivity)
    have hB_le : (3 ^ (2 * k) - 1) / (3 : ℚ) ^ ((2 * k - 1) * e₃) ≤ 3 ^ (2 * k) - 1 :=
      div_le_self (by have : (1 : ℚ) ≤ 3 ^ (2 * k) := one_le_pow₀ (by norm_num); linarith)
        (one_le_pow₀ (by norm_num))
    have h3k_eq : (3 : ℚ) ^ (2 * k) = 3 * (3 : ℚ) ^ (2 * k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)]
    have hq3 : (3 : ℚ) ≤ 3 ^ (2 * k - 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ 2 * k - 1)
    by_cases ha2 : a = 2
    · have hk2 : 2 ≤ k := by by_contra hlt; exact h22 (Prod.ext ha2 (by omega))
      have h27 : (27 : ℚ) ≤ 3 ^ (2 * k - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 3 ≤ 2 * k - 1)
      have hnum_neg : num ≤ -24 := by
        dsimp [num]; rw [ha2, show (2 : ℕ) / 2 = 1 by decide, pow_one]; linarith
      have : 24 ≤ |num| := le_abs.mpr (Or.inr (by linarith))
      linarith
    · have ha4 : 4 ≤ a := by obtain ⟨r, hr⟩ := even_iff_two_dvd.mp ha_even; omega
      have ht9 : (9 : ℚ) ≤ |(-3 : ℚ) ^ (a / 2)| := by
        rw [abs_pow, abs_neg, abs_of_nonneg (by norm_num)]
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 2 ≤ a / 2)
      set T : ℚ := (-3 : ℚ) ^ (a / 2) * (3 ^ (2 * k - 1) - 1)
      set R : ℚ := 2 * 3 ^ (2 * k - 1) - (3 ^ (2 * k) - 1) / (3 : ℚ) ^ ((2 * k - 1) * e₃)
      have hT : 9 * ((3 : ℚ) ^ (2 * k - 1) - 1) ≤ |T| := by
        dsimp [T]
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (3 : ℚ) ^ (2 * k - 1) - 1 by linarith)]
        exact mul_le_mul_of_nonneg_right ht9 (by linarith)
      have hR : |R| ≤ 2 * (3 : ℚ) ^ (2 * k - 1) := by
        dsimp [R]; rw [abs_le]; constructor <;> linarith
      have hrev := abs_sub_abs_le_abs_sub T (-R)
      rw [sub_neg_eq_add, abs_neg, show T + R = num by dsimp [num, T, R]; ring] at hrev
      linarith
  have hfact := alpha_case1_est_rat hab4 ha_even h4 n; dsimp only at hfact
  have hfact' : alpha a b (8 * n + a + 3 * b) =
      C₀ * (if dyadicExp a b n = 2 then -1 else 1) * num *
        ((2 : ℚ) ^ (k' * dyadicExp a b n) * (3 : ℚ) ^ (k' * triadicExp a b n) *
          sigmaTwistedRat k' chi1Rat chi1Rat (coprimeSixPart a b n)) := by
    rw [hfact, ← hk'_eq]; dsimp [C₀, num]; ring
  have hsgn : |(if dyadicExp a b n = 2 then (-1 : ℚ) else 1)| = 1 := by split_ifs <;> norm_num
  simpa [Nat.cast_ofNat] using abs_alpha_ge_of_factored chi1Rat_ringHomComp hsgn hnum_ge hfact'

private lemma alpha_lower_bound_case2 {a b : ℕ} (ha1 : 1 < a) (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (ha_odd : Odd a) (h4 : ¬ 4 ∣ a + b) : AlphaLowerBound a b := by
  set k' := (a + b - 2) / 2
  set k := (a + b - 2) / 4
  have h4m : (a + b) % 4 ≠ 0 := mt Nat.dvd_of_mod_eq_zero h4
  have hk : 1 ≤ k := by obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hab; omega
  have hk'_eq : 2 * k = k' := by obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hab; omega
  have ha3 : 3 ≤ a := by obtain ⟨r, hr⟩ := ha_odd; omega
  set C₀ : ℚ := (-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1) /
    (2 ^ (8 * k + 1) * (2 ^ (2 * k + 1) + 1))
  have hC₀_ne : C₀ ≠ 0 := by
    have hB := chiNeg3Rat_generalizedBernoulli_ne_zero k
    have hneg : (-(4 * k + 2 : ℚ)) ≠ 0 := neg_ne_zero.mpr (by positivity)
    exact div_ne_zero (div_ne_zero hneg hB) (by positivity)
  refine ⟨3, chiNeg3, by decide, |(C₀ : ℝ)| * 2,
    mul_pos (abs_pos.mpr (by exact_mod_cast hC₀_ne)) (by norm_num), fun n ↦ ?_⟩
  set e₂ := dyadicExp a b n
  set e₃ := triadicExp a b n
  set n₂₃ := coprimeSixPart a b n
  set num : ℚ := 1 / (3 : ℚ) ^ (2 * k * e₃) +
    (-3 : ℚ) ^ ((a - 1) / 2) * chiNeg3Rat ((2 ^ e₂ * n₂₃ : ℕ) : ZMod 3)
  have hnum_ge : (2 : ℚ) ≤ |num| := by
    have h3ndvd : ¬ 3 ∣ 2 ^ e₂ * n₂₃ := fun h ↦ by
      rcases Nat.prime_three.dvd_mul.mp h with h2 | h3
      · exact absurd (Nat.prime_three.dvd_of_dvd_pow h2) (by decide)
      · exact not_three_dvd_coprimeSixPart hab4 n h3
    have hchi_abs := abs_chiNeg3Rat_eq_one_of_not_dvd h3ndvd
    have ht3 : (3 : ℚ) ≤ |(-3 : ℚ) ^ ((a - 1) / 2)| := by
      rw [abs_pow, abs_neg, abs_of_nonneg (by norm_num)]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ (a - 1) / 2)
    have hA_pos : 0 < 1 / (3 : ℚ) ^ (2 * k * e₃) := by positivity
    have hA_le : 1 / (3 : ℚ) ^ (2 * k * e₃) ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    have hB_abs : 3 ≤ |(-3 : ℚ) ^ ((a - 1) / 2) * chiNeg3Rat ((2 ^ e₂ * n₂₃ : ℕ) : ZMod 3)| := by
      rw [abs_mul, hchi_abs, mul_one]; exact ht3
    have hrev := abs_sub_abs_le_abs_sub
      ((-3 : ℚ) ^ ((a - 1) / 2) * chiNeg3Rat ((2 ^ e₂ * n₂₃ : ℕ) : ZMod 3))
      (-(1 / (3 : ℚ) ^ (2 * k * e₃)))
    rw [sub_neg_eq_add, abs_neg, abs_of_pos hA_pos, add_comm] at hrev
    exact (show (2 : ℚ) ≤ _ by linarith).trans hrev
  have hfact := alpha_case2_est_rat hab4 hab ha_odd h4 n; dsimp only at hfact
  have hfact' : alpha a b (8 * n + a + 3 * b) =
      C₀ * (if e₂ = 2 then 1 else (-1 : ℚ) ^ (e₂ + 1)) * num *
        ((2 : ℚ) ^ (k' * e₂) * (3 : ℚ) ^ (k' * e₃) *
          sigmaTwistedRat k' chi1Rat chiNeg3Rat n₂₃) := by
    rw [hfact, ← hk'_eq]; dsimp [C₀, num]; ring
  have hsgn : |(if e₂ = 2 then (1 : ℚ) else (-1 : ℚ) ^ (e₂ + 1))| = 1 := by
    split_ifs <;> simp [abs_pow]
  simpa [Nat.cast_ofNat] using abs_alpha_ge_of_factored chiNeg3Rat_ringHomComp hsgn hnum_ge hfact'

private lemma alpha_lower_bound_case3 {a b : ℕ} (ha1 : 1 < a) (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (ha_even : Even a) (h4 : ¬ 4 ∣ a + b) : AlphaLowerBound a b := by
  set k' := (a + b - 2) / 2
  set k := (a + b - 2) / 4
  have h4m : (a + b) % 4 ≠ 0 := mt Nat.dvd_of_mod_eq_zero h4
  have hk : 1 ≤ k := by obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hab; omega
  have hk'_eq : 2 * k = k' := by obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hab; omega
  set C₀ : ℚ := (-(4 * k + 2 : ℚ)) / chiNeg4Rat.generalizedBernoulli (2 * k + 1) /
    (2 ^ (6 * k + 1) * (3 ^ (2 * k) + 1) * (3 ^ (2 * k + 1) + 1))
  have hC₀_ne : C₀ ≠ 0 := by
    have hB := chiNeg4Rat_generalizedBernoulli_ne_zero k
    have hneg : (-(4 * k + 2 : ℚ)) ≠ 0 := neg_ne_zero.mpr (by positivity)
    exact div_ne_zero (div_ne_zero hneg hB) (by positivity)
  refine ⟨4, chiNeg4, by decide, |(C₀ : ℝ)| * 8,
    mul_pos (abs_pos.mpr (by exact_mod_cast hC₀_ne)) (by norm_num), fun n ↦ ?_⟩
  set e₃ := triadicExp a b n
  set t : ℚ := (-3 : ℚ) ^ (a / 2)
  set num : ℚ := (-1 : ℚ) ^ e₃ * (-3 ^ (2 * k) * (t + 2) - t) +
    (3 ^ (2 * k + 1) + 1) / (3 : ℚ) ^ (2 * k * e₃)
  have hnum_ge : (8 : ℚ) ≤ |num| := by
    have hq9 : (9 : ℚ) ≤ 3 ^ (2 * k) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 2 ≤ 2 * k)
    have h3k1 : (3 : ℚ) ^ (2 * k + 1) = 3 * 3 ^ (2 * k) := by rw [pow_succ']
    have hB_pos : 0 < (3 ^ (2 * k + 1) + 1) / (3 : ℚ) ^ (2 * k * e₃) := by positivity
    by_cases ha2 : a = 2
    · have ht3 : t = -3 := by dsimp [t]; rw [ha2]; norm_num
      have hC_eq : -(3 : ℚ) ^ (2 * k) * (t + 2) - t = 3 ^ (2 * k) + 3 := by rw [ht3]; ring
      rcases eq_or_lt_of_le (Nat.zero_le e₃) with he30 | he3_pos
      · have hnum_eq : num = 4 * (3 : ℚ) ^ (2 * k) + 4 := by
          dsimp [num]
          rw [← he30, pow_zero, mul_zero, pow_zero, one_mul, div_one, hC_eq, h3k1]; ring
        rw [hnum_eq, abs_of_pos (by positivity)]; linarith
      · have he3_ge : (3 : ℚ) ^ (2 * k) ≤ (3 : ℚ) ^ (2 * k * e₃) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3)
            (Nat.le_mul_of_pos_right (2 * k) he3_pos)
        have hB_le4 : (3 ^ (2 * k + 1) + 1) / (3 : ℚ) ^ (2 * k * e₃) ≤ 4 := by
          have hle1 : (3 ^ (2 * k + 1) + 1) / (3 : ℚ) ^ (2 * k * e₃) ≤
              (3 * 3 ^ (2 * k) + 1) / 3 ^ (2 * k) := by
            rw [h3k1]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) he3_ge
          have hle2 : (3 * (3 : ℚ) ^ (2 * k) + 1) / 3 ^ (2 * k) ≤ 4 := by
            rw [div_le_iff₀ (by positivity)]; linarith
          exact hle1.trans hle2
        have hC_ge : (12 : ℚ) ≤ |(-1 : ℚ) ^ e₃ * (-3 ^ (2 * k) * (t + 2) - t)| := by
          rw [hC_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (by positivity)]
          linarith
        have hrev := abs_sub_abs_le_abs_sub ((-1 : ℚ) ^ e₃ * (-3 ^ (2 * k) * (t + 2) - t))
          (-((3 ^ (2 * k + 1) + 1) / (3 : ℚ) ^ (2 * k * e₃)))
        rw [sub_neg_eq_add, abs_neg, abs_of_pos hB_pos] at hrev
        rw [show (-1 : ℚ) ^ e₃ * (-3 ^ (2 * k) * (t + 2) - t) +
          (3 ^ (2 * k + 1) + 1) / (3 : ℚ) ^ (2 * k * e₃) = num by rfl] at hrev
        linarith
    · have ha4 : 4 ≤ a := by obtain ⟨r, hr⟩ := even_iff_two_dvd.mp ha_even; omega
      have ht9 : (9 : ℚ) ≤ |t| := by
        dsimp [t]; rw [abs_pow, abs_neg, abs_of_nonneg (by norm_num)]
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 2 ≤ a / 2)
      have hC_eq : -3 ^ (2 * k) * (t + 2) - t = -(t * (3 ^ (2 * k) + 1) + 2 * 3 ^ (2 * k)) := by
        ring
      have hC_ge : 7 * (3 : ℚ) ^ (2 * k) + 9 ≤ |(-1 : ℚ) ^ e₃ * (-3 ^ (2 * k) * (t + 2) - t)| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hC_eq, abs_neg]
        have hrev := abs_sub_abs_le_abs_sub (t * (3 ^ (2 * k) + 1)) (-(2 * (3 : ℚ) ^ (2 * k)))
        rw [sub_neg_eq_add, abs_neg, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ (3 : ℚ) ^ (2 * k) + 1),
          abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2),
          abs_of_nonneg (by positivity : 0 ≤ (3 : ℚ) ^ (2 * k))] at hrev
        have h1 : 9 * ((3 : ℚ) ^ (2 * k) + 1) ≤ |t| * (3 ^ (2 * k) + 1) :=
          mul_le_mul_of_nonneg_right ht9 (by positivity)
        linarith
      have hB_le : (3 ^ (2 * k + 1) + 1) / (3 : ℚ) ^ (2 * k * e₃) ≤ 3 * 3 ^ (2 * k) + 1 := by
        rw [← h3k1]; exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      have hrev := abs_sub_abs_le_abs_sub ((-1 : ℚ) ^ e₃ * (-3 ^ (2 * k) * (t + 2) - t))
        (-((3 ^ (2 * k + 1) + 1) / (3 : ℚ) ^ (2 * k * e₃)))
      rw [sub_neg_eq_add, abs_neg, abs_of_pos hB_pos] at hrev
      rw [show (-1 : ℚ) ^ e₃ * (-3 ^ (2 * k) * (t + 2) - t) +
        (3 ^ (2 * k + 1) + 1) / (3 : ℚ) ^ (2 * k * e₃) = num by rfl] at hrev
      linarith
  have hfact := alpha_case3_est_rat hab4 hab ha_even h4 n; dsimp only at hfact
  have hfact' : alpha a b (8 * n + a + 3 * b) =
      C₀ * 1 * num * ((2 : ℚ) ^ (k' * dyadicExp a b n) *
        (3 : ℚ) ^ (k' * e₃) * sigmaTwistedRat k' chi1Rat chiNeg4Rat (coprimeSixPart a b n)) := by
    rw [hfact, ← hk'_eq]; dsimp [C₀, num]; ring
  simpa [Nat.cast_ofNat] using
    abs_alpha_ge_of_factored chiNeg4Rat_ringHomComp (abs_one (α := ℚ)) hnum_ge hfact'

private lemma alpha_lower_bound_case4 {a b : ℕ} (ha1 : 1 < a) (hab4 : 4 ≤ a + b)
    (ha_odd : Odd a) (h4 : 4 ∣ a + b) : AlphaLowerBound a b := by
  set k' := (a + b - 2) / 2
  set k := (a + b) / 4
  have hk : 1 ≤ k := by omega
  have hk'_eq : 2 * k - 1 = k' := by omega
  have ha3 : 3 ≤ a := by obtain ⟨r, hr⟩ := ha_odd; omega
  set C₀ : ℚ := (-(4 * k : ℚ)) / chi12Rat.generalizedBernoulli (2 * k) / 2 ^ (6 * k - 2)
  have hC₀_ne : C₀ ≠ 0 := by
    have hB := chi12Rat_generalizedBernoulli_ne_zero hk
    have hneg : (-(4 * k : ℚ)) ≠ 0 := neg_ne_zero.mpr (by positivity)
    exact div_ne_zero (div_ne_zero hneg hB) (by positivity)
  refine ⟨12, chi12, by decide, |(C₀ : ℝ)| * 2,
    mul_pos (abs_pos.mpr (by exact_mod_cast hC₀_ne)) (by norm_num), fun n ↦ ?_⟩
  set e₃ := triadicExp a b n
  set n₂₃ := coprimeSixPart a b n
  set num : ℚ := 1 / (3 : ℚ) ^ ((2 * k - 1) * e₃) -
    (-1 : ℚ) ^ e₃ * (-3 : ℚ) ^ ((a - 1) / 2) * chiNeg3Rat n₂₃
  have hnum_ge : (2 : ℚ) ≤ |num| := by
    have hchi_abs := abs_chiNeg3Rat_eq_one_of_not_dvd (not_three_dvd_coprimeSixPart hab4 n)
    have ht3 : (3 : ℚ) ≤ |(-3 : ℚ) ^ ((a - 1) / 2)| := by
      rw [abs_pow, abs_neg, abs_of_nonneg (by norm_num)]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : 1 ≤ (a - 1) / 2)
    have hA_pos : 0 < 1 / (3 : ℚ) ^ ((2 * k - 1) * e₃) := by positivity
    have hA_le : 1 / (3 : ℚ) ^ ((2 * k - 1) * e₃) ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    have hB_abs : 3 ≤ |(-1 : ℚ) ^ e₃ * (-3 : ℚ) ^ ((a - 1) / 2) * chiNeg3Rat n₂₃| := by
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hchi_abs, mul_one]
      exact ht3
    have hrev := abs_sub_abs_le_abs_sub
      ((-1 : ℚ) ^ e₃ * (-3 : ℚ) ^ ((a - 1) / 2) * chiNeg3Rat n₂₃)
      (1 / (3 : ℚ) ^ ((2 * k - 1) * e₃))
    rw [abs_of_pos hA_pos, abs_sub_comm] at hrev
    rw [show 1 / (3 : ℚ) ^ ((2 * k - 1) * e₃) -
      (-1 : ℚ) ^ e₃ * (-3 : ℚ) ^ ((a - 1) / 2) * chiNeg3Rat n₂₃ = num by rfl] at hrev
    linarith
  have hfact := alpha_case4_est_rat hab4 ha_odd h4 n; dsimp only at hfact
  have hfact' : alpha a b (8 * n + a + 3 * b) =
      C₀ * 1 * num * ((2 : ℚ) ^ (k' * dyadicExp a b n) *
        (3 : ℚ) ^ (k' * e₃) * sigmaTwistedRat k' chi1Rat chi12Rat n₂₃) := by
    rw [hfact, ← hk'_eq]; dsimp [C₀, num]; ring
  simpa [Nat.cast_ofNat] using
    abs_alpha_ge_of_factored chi12Rat_ringHomComp (abs_one (α := ℚ)) hnum_ge hfact'

private lemma alpha_lower_bound_of_params {a b : ℕ} (ha : 1 < a) (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (h22 : (a, b) ≠ (2, 2)) : AlphaLowerBound a b := by
  rcases Nat.even_or_odd a with ha_even | ha_odd
  · by_cases h4 : 4 ∣ a + b
    · exact alpha_lower_bound_case1 ha hab4 ha_even h4 h22
    · exact alpha_lower_bound_case3 ha hab4 hab ha_even h4
  · by_cases h4 : 4 ∣ a + b
    · exact alpha_lower_bound_case4 ha hab4 ha_odd h4
    · exact alpha_lower_bound_case2 ha hab4 hab ha_odd h4

private lemma norm_dyadic_triadic_sigmaTwisted_pos {a b v : ℕ} (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (ψ : DirichletCharacter ℂ v) (hv : v ∣ 12) (n : ℕ) :
    0 < ‖(2 : ℂ) ^ (dyadicExp a b n * ((a + b - 2) / 2)) *
      (3 : ℂ) ^ (triadicExp a b n * ((a + b - 2) / 2)) *
      sigmaTwisted ((a + b - 2) / 2) chi1 ψ (coprimeSixPart a b n)‖ := by
  have hk'_ge : 1 ≤ (a + b - 2) / 2 := by obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab; omega
  have hn23_pos : 0 < coprimeSixPart a b n := coprimeSixPart_pos hab4 n
  have hlem10 := lemma_lem_10 chi1 ψ (by decide : 1 ∣ 12) hv hk'_ge
    (coprimeSixPart_coprime_six hab4 n)
  have hpos_sig : 0 < ‖sigmaTwisted ((a + b - 2) / 2) chi1 ψ (coprimeSixPart a b n)‖ := by
    have h1 : (0 : ℝ) < (coprimeSixPart a b n : ℝ) ^ ((a + b - 2) / 2) *
        (3 / 5 : ℝ) ^ omegaCount (coprimeSixPart a b n) := by
      have : (0 : ℝ) < coprimeSixPart a b n := by exact_mod_cast hn23_pos
      positivity
    exact h1.trans_le hlem10
  simp only [norm_mul, norm_pow, Complex.norm_ofNat]
  positivity

/-- Nonvanishing `α_{8n+a+3b} ≠ 0` for all `n : ℕ`, `1 < a`, `4 ≤ a + b`, and `Even (a + b)`
(including `(a, b) = (2, 2)`). -/
theorem alpha_eight_mul_add_ne_zero {a b : ℕ} (ha : 1 < a) (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (n : ℕ) : alpha a b (8 * n + a + 3 * b) ≠ 0 := by
  by_cases h22 : (a, b) = (2, 2)
  · rcases Prod.mk.inj h22 with ⟨rfl, rfl⟩
    have hfact := alpha_case1_est_rat (a := 2) (b := 2) hab4 (by decide) (by decide) n
    dsimp only at hfact
    rw [show (2 + 2) / 4 = 1 by decide, chi1Rat_generalizedBernoulli_two] at hfact
    have hsig_ne : sigmaTwistedRat 1 chi1Rat chi1Rat (coprimeSixPart 2 2 n) ≠ 0 := by
      have hpos := norm_dyadic_triadic_sigmaTwisted_pos (a := 2) (b := 2) (by decide) (by decide)
        chi1 (by decide) n
      intro hz
      have hc : (sigmaTwistedRat 1 chi1Rat chi1Rat (coprimeSixPart 2 2 n) : ℂ) = 0 := by
        rw [hz, Rat.cast_zero]
      rw [coe_sigmaTwistedRat, chi1Rat_ringHomComp] at hc
      rw [show (2 + 2 - 2) / 2 = 1 by decide] at hpos
      rw [hc, mul_zero, norm_zero] at hpos
      exact lt_irrefl 0 hpos
    have hnum_ne : ((-3 : ℚ) ^ (2 / 2) * (3 ^ (2 * 1 - 1) - 1) + 2 * 3 ^ (2 * 1 - 1) -
        (3 ^ (2 * 1) - 1) / (3 : ℚ) ^ ((2 * 1 - 1) * triadicExp 2 2 n)) ≠ 0 := by
      have hpos : 0 < (3 ^ (2 * 1) - 1) / (3 : ℚ) ^ ((2 * 1 - 1) * triadicExp 2 2 n) := by
        positivity
      norm_num at hpos ⊢
    have hs2_ne : (if dyadicExp 2 2 n = 2 then (-1 : ℚ) else 1) ≠ 0 := by split_ifs <;> norm_num
    have hc_ne : -(4 * (1 : ℚ)) / (1 / 6) ≠ 0 := by norm_num
    have hden_ne : (2 : ℚ) ^ (8 * 1 - 3) * ((2 ^ (2 * 1) - 1) * (3 ^ (2 * 1) - 1) *
        (3 ^ (2 * 1 - 1) - 1)) ≠ 0 := by norm_num
    have hp1 : (2 : ℚ) ^ ((2 * 1 - 1) * dyadicExp 2 2 n) ≠ 0 := by positivity
    have hp2 : (3 : ℚ) ^ ((2 * 1 - 1) * triadicExp 2 2 n) ≠ 0 := by positivity
    rw [hfact]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero hc_ne hs2_ne) hnum_ne) hden_ne)
      (mul_ne_zero (mul_ne_zero hp1 hp2) hsig_ne)
  · obtain ⟨v, ψ, hv, c₀, hc₀, hbound⟩ := alpha_lower_bound_of_params ha hab4 hab h22
    have hpos := mul_pos hc₀ (norm_dyadic_triadic_sigmaTwisted_pos hab4 hab ψ hv n)
    have habs_pos : 0 < |(alpha a b (8 * n + a + 3 * b) : ℝ)| := hpos.trans_le (hbound n)
    intro hz
    rw [hz, Rat.cast_zero, abs_zero] at habs_pos
    exact lt_irrefl 0 habs_pos

/-- Strict positivity `0 < |α_{8n+a+3b}|` for all `n : ℕ`, `1 < a`, `4 ≤ a + b`,
and `Even (a + b)`. -/
theorem abs_alpha_eight_mul_add_pos {a b : ℕ} (ha : 1 < a) (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (n : ℕ) : 0 < |(alpha a b (8 * n + a + 3 * b) : ℝ)| :=
  abs_pos.mpr (by exact_mod_cast alpha_eight_mul_add_ne_zero ha hab4 hab n)

private theorem tendsto_rpow_div_alpha_zero_of_lt {a b : ℕ} (ha : 1 < a) (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (h22 : (a, b) ≠ (2, 2)) {p : ℝ} (hp : p < ((a + b : ℝ) - 2) / 2) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p / (alpha a b (8 * n + a + 3 * b) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨v, ψ, hv, c₀, hc₀, hbound⟩ := alpha_lower_bound_of_params ha hab4 hab h22
  have h11 :=
    tendsto_dyadic_triadic_sigmaTwisted_div_rpow hab4 hab chi1 ψ (by decide : 1 ∣ 12) hv hp
  have h11_scaled : Tendsto
      (fun n : ℕ ↦ c₀ * (‖(2 : ℂ) ^ (dyadicExp a b n * ((a + b - 2) / 2)) *
          (3 : ℂ) ^ (triadicExp a b n * ((a + b - 2) / 2)) *
          sigmaTwisted ((a + b - 2) / 2) chi1 ψ (coprimeSixPart a b n)‖ / (n : ℝ) ^ p))
      atTop atTop := Tendsto.const_mul_atTop hc₀ h11
  have hinv := h11_scaled.inv_tendsto_atTop
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv
  refine eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnp_pos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hn_pos p
  have hs_pos : 0 < c₀ * ‖(2 : ℂ) ^ (dyadicExp a b n * ((a + b - 2) / 2)) *
      (3 : ℂ) ^ (triadicExp a b n * ((a + b - 2) / 2)) *
      sigmaTwisted ((a + b - 2) / 2) chi1 ψ (coprimeSixPart a b n)‖ :=
    mul_pos hc₀ (norm_dyadic_triadic_sigmaTwisted_pos hab4 hab ψ hv n)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hnp_pos]
  calc
    (n : ℝ) ^ p / |(alpha a b (8 * n + a + 3 * b) : ℝ)|
        ≤ (n : ℝ) ^ p / (c₀ * ‖(2 : ℂ) ^ (dyadicExp a b n * ((a + b - 2) / 2)) *
            (3 : ℂ) ^ (triadicExp a b n * ((a + b - 2) / 2)) *
            sigmaTwisted ((a + b - 2) / 2) chi1 ψ (coprimeSixPart a b n)‖) :=
          div_le_div_of_nonneg_left hnp_pos.le hs_pos (hbound n)
    _ = (c₀ * (‖(2 : ℂ) ^ (dyadicExp a b n * ((a + b - 2) / 2)) *
            (3 : ℂ) ^ (triadicExp a b n * ((a + b - 2) / 2)) *
            sigmaTwisted ((a + b - 2) / 2) chi1 ψ (coprimeSixPart a b n)‖ / (n : ℝ) ^ p))⁻¹ := by
          field_simp

/-- Sharp repaired Lemma 6.3 (`lem4_1`): `n^((a+b-1)/4) / α_{8n+a+3b} → 0` for `1 < a`,
`4 ≤ a + b` even, and `(a, b) ≠ (2, 2)`. -/
theorem tendsto_rpow_div_alpha_zero {a b : ℕ} (ha : 1 < a) (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (h22 : (a, b) ≠ (2, 2)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (((a + b : ℝ) - 1) / 4) / (alpha a b (8 * n + a + 3 * b) : ℝ))
      atTop (𝓝 0) := by
  have hp : ((a + b : ℝ) - 1) / 4 < ((a + b : ℝ) - 2) / 2 := by
    have h4 : (4 : ℝ) ≤ (a + b : ℝ) := by exact_mod_cast hab4
    linarith
  exact tendsto_rpow_div_alpha_zero_of_lt ha hab4 hab h22 hp

/-- Strengthened Lemma 6.3 (`lem4_1`): `n^((a+b)/4) / α_{8n+a+3b} → 0` for `1 < a` and
`6 ≤ a + b` even. -/
theorem tendsto_rpow_div_alpha_zero_of_six_le {a b : ℕ} (ha : 1 < a) (hab6 : 6 ≤ a + b)
    (hab : Even (a + b)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((a + b : ℝ) / 4) / (alpha a b (8 * n + a + 3 * b) : ℝ))
      atTop (𝓝 0) := by
  have h22 : (a, b) ≠ (2, 2) := fun h ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega
  have hp : (a + b : ℝ) / 4 < ((a + b : ℝ) - 2) / 2 := by
    have h6 : (6 : ℝ) ≤ (a + b : ℝ) := by exact_mod_cast hab6
    linarith
  exact tendsto_rpow_div_alpha_zero_of_lt ha (by omega) hab h22 hp

end Papers.arxiv_2107_00787
